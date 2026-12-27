//! M8 Lossless Source-Level `.mn` CST Patcher (`mneme patch` on `.mn` -> `.mn`).
//!
//! Performs deterministic structural edits directly on the `rowan` CST of a `.mn` source file
//! (preserving untouched declarations and top-level comments), validates each replacement snippet
//! against its declared syntax kind & target identity, overwrites ALL duplicate `retain_*` nodes,
//! formats canonically (`format_mneme`), computes real IR-level `semantic_diff`, and enforces
//! full compilation + `Program::static_validate()` + operation postconditions before returning.

use crate::ir::Program;
use crate::syntax::kinds::{SyntaxKind, SyntaxNode, SyntaxToken};
use crate::syntax::lexer::decode_string_literal;
use crate::syntax::{compile_mneme, format_mneme, parse};
use schemars::JsonSchema;
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
#[serde(tag = "op", rename_all = "snake_case")]
pub enum SourcePatchOp {
    SetArtifact {
        artifact_id: String,
    },
    SetFuel {
        fuel: u64,
    },
    SetRetainQueries {
        queries: Vec<String>,
    },
    SetRetainEvidence {
        keys: Vec<String>,
    },
    SetRetainAggregate {
        retain: bool,
    },
    ReplaceEffect {
        effect_id: String,
        decl_source: String,
    },
    RemoveEffect {
        effect_id: String,
    },
    ReplacePureFn {
        name: String,
        fn_source: String,
    },
    ReplaceWorkflow {
        workflow_source: String,
    },
    ReplaceHandler {
        /// `"on_late_event"` or `"on_unknown_recovery"`
        kind: String,
        handler_source: String,
    },
    AppendVowRule {
        /// e.g. `commitment cancel_specific("billing.charge", "billing.refund", ["ord-3"]);`
        rule_source: String,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
pub struct SourcePatchSpec {
    pub operations: Vec<SourcePatchOp>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
pub struct SourcePatchReceipt {
    pub schema_version: String,
    pub old_source_blake3: String,
    pub new_source_blake3: String,
    pub old_ir_content_hash: String,
    pub new_ir_content_hash: String,
    pub ops_applied: usize,
    pub semantic_diff: Vec<String>,
    pub validated: bool,
}

fn non_trivia_tokens(node: &SyntaxNode) -> Vec<SyntaxToken> {
    node.children_with_tokens()
        .filter_map(|el| el.into_token())
        .filter(|t| !t.kind().is_trivia())
        .collect()
}

fn first_string_value(node: &SyntaxNode) -> Option<String> {
    let tok = non_trivia_tokens(node)
        .into_iter()
        .find(|t| t.kind() == SyntaxKind::STRING)?;
    decode_string_literal(tok.text()).ok()
}

fn first_ident_value(node: &SyntaxNode) -> Option<String> {
    non_trivia_tokens(node)
        .into_iter()
        .find(|t| t.kind() == SyntaxKind::IDENT)
        .map(|t| t.text().to_string())
}

fn quote_str(s: &str) -> String {
    serde_json::to_string(s).unwrap_or_else(|_| format!("\"{s}\""))
}

fn format_str_list(items: &[String]) -> String {
    let inner: Vec<String> = items.iter().map(|s| quote_str(s)).collect();
    format!("[{}]", inner.join(", "))
}

fn replace_range(src: &str, range: rowan::TextRange, replacement: &str) -> String {
    let start: usize = range.start().into();
    let end: usize = range.end().into();
    let mut out = String::with_capacity(src.len() + replacement.len());
    out.push_str(&src[..start]);
    out.push_str(replacement);
    out.push_str(&src[end..]);
    out
}

/// Replace the first matching node with `replacement` and delete ALL subsequent matching nodes
/// in reverse byte-offset order so multi-declaration `retain_*` unions are overwritten cleanly (closes C-P1-01!).
fn replace_first_and_remove_rest(
    src: &str,
    nodes: &[SyntaxNode],
    replacement: &str,
) -> String {
    let mut cur = src.to_string();
    for (idx, node) in nodes.iter().enumerate().rev() {
        let rep = if idx == 0 { replacement } else { "" };
        cur = replace_range(&cur, node.text_range(), rep);
    }
    cur
}

fn find_header(root: &SyntaxNode, kw: SyntaxKind) -> Option<SyntaxNode> {
    root.children()
        .filter(|n| n.kind() == SyntaxKind::HEADER_ITEM)
        .find(|n| non_trivia_tokens(n).first().map(SyntaxToken::kind) == Some(kw))
}

fn find_all_retains(root: &SyntaxNode, kw: SyntaxKind) -> Vec<SyntaxNode> {
    root.children()
        .filter(|n| n.kind() == SyntaxKind::RETAIN_DECL)
        .filter(|n| non_trivia_tokens(n).first().map(SyntaxToken::kind) == Some(kw))
        .collect()
}

fn find_effect(root: &SyntaxNode, effect_id: &str) -> Option<SyntaxNode> {
    root.children()
        .filter(|n| n.kind() == SyntaxKind::EFFECT_DECL)
        .find(|n| first_string_value(n).as_deref() == Some(effect_id))
}

fn find_pure_fn(root: &SyntaxNode, name: &str) -> Option<SyntaxNode> {
    root.children()
        .filter(|n| n.kind() == SyntaxKind::PURE_FN_DECL)
        .find(|n| first_ident_value(n).as_deref() == Some(name))
}

fn find_handler(root: &SyntaxNode, kw: SyntaxKind) -> Option<SyntaxNode> {
    root.children()
        .filter(|n| n.kind() == SyntaxKind::HANDLER_DECL)
        .find(|n| non_trivia_tokens(n).first().map(SyntaxToken::kind) == Some(kw))
}

/// Validate that a replacement snippet parses cleanly as EXACTLY ONE top-level node of `expected_kind`
/// with no stray trailing tokens or injected extra declarations (closes C-P1-02!).
fn validate_single_top_level_snippet(
    snippet: &str,
    expected_kind: SyntaxKind,
    label: &str,
) -> Result<SyntaxNode, String> {
    let parsed = parse(snippet);
    if !parsed.errors.is_empty() {
        return Err(format!(
            "PATCH_SNIPPET_INVALID ({label}): parse error: {}",
            parsed
                .errors
                .iter()
                .map(|d| format!("{}:{}: {}", d.line, d.col, d.message))
                .collect::<Vec<_>>()
                .join("; ")
        ));
    }
    let stray_toks = non_trivia_tokens(&parsed.root);
    if !stray_toks.is_empty() {
        return Err(format!(
            "PATCH_SNIPPET_INVALID ({label}): unexpected top-level tokens outside declaration"
        ));
    }
    let children: Vec<SyntaxNode> = parsed.root.children().collect();
    if children.len() != 1 || children[0].kind() != expected_kind {
        return Err(format!(
            "PATCH_SNIPPET_INVALID ({label}): snippet must contain exactly 1 `{expected_kind:?}` declaration (found {})",
            children.len()
        ));
    }
    Ok(children.into_iter().next().expect("checked len == 1"))
}

/// Insert a new top-level declaration right after the last node matching `anchor_kinds`, or at end.
fn insert_after_last(
    src: &str,
    root: &SyntaxNode,
    anchor_kinds: &[SyntaxKind],
    snippet: &str,
) -> String {
    if let Some(last) = root
        .children()
        .filter(|n| anchor_kinds.contains(&n.kind()))
        .last()
    {
        let pos: usize = last.text_range().end().into();
        let mut out = String::with_capacity(src.len() + snippet.len() + 4);
        out.push_str(&src[..pos]);
        out.push('\n');
        out.push_str(snippet.trim());
        out.push_str(&src[pos..]);
        out
    } else {
        let mut out = src.trim_end().to_string();
        if !out.is_empty() {
            out.push_str("\n\n");
        }
        out.push_str(snippet.trim());
        out.push('\n');
        out
    }
}

fn apply_single_op(src: &str, op: &SourcePatchOp) -> Result<String, String> {
    let parsed = parse(src);
    if !parsed.errors.is_empty() {
        return Err(format!(
            "source parse error before patch: {}",
            parsed
                .errors
                .iter()
                .map(|d| format!("{}:{}: {}", d.line, d.col, d.message))
                .collect::<Vec<_>>()
                .join("; ")
        ));
    }
    let root = &parsed.root;
    match op {
        SourcePatchOp::SetArtifact { artifact_id } => {
            let line = format!("artifact {};", quote_str(artifact_id));
            let next = if let Some(node) = find_header(root, SyntaxKind::KW_ARTIFACT) {
                replace_range(src, node.text_range(), &line)
            } else {
                format!("{line}\n{src}")
            };
            Ok(next)
        }
        SourcePatchOp::SetFuel { fuel } => {
            let line = format!("fuel {fuel};");
            let next = if let Some(node) = find_header(root, SyntaxKind::KW_FUEL) {
                replace_range(src, node.text_range(), &line)
            } else {
                insert_after_last(src, root, &[SyntaxKind::HEADER_ITEM], &line)
            };
            Ok(next)
        }
        SourcePatchOp::SetRetainQueries { queries } => {
            let line = format!("retain_queries {};", format_str_list(queries));
            let nodes = find_all_retains(root, SyntaxKind::KW_RETAIN_QUERIES);
            let next = if !nodes.is_empty() {
                replace_first_and_remove_rest(src, &nodes, &line)
            } else {
                insert_after_last(
                    src,
                    root,
                    &[
                        SyntaxKind::RETAIN_DECL,
                        SyntaxKind::EFFECT_DECL,
                        SyntaxKind::HEADER_ITEM,
                    ],
                    &line,
                )
            };
            Ok(next)
        }
        SourcePatchOp::SetRetainEvidence { keys } => {
            let line = format!("retain_evidence {};", format_str_list(keys));
            let nodes = find_all_retains(root, SyntaxKind::KW_RETAIN_EVIDENCE);
            let next = if !nodes.is_empty() {
                replace_first_and_remove_rest(src, &nodes, &line)
            } else {
                insert_after_last(
                    src,
                    root,
                    &[
                        SyntaxKind::RETAIN_DECL,
                        SyntaxKind::EFFECT_DECL,
                        SyntaxKind::HEADER_ITEM,
                    ],
                    &line,
                )
            };
            Ok(next)
        }
        SourcePatchOp::SetRetainAggregate { retain } => {
            let line = format!("retain_aggregate {retain};");
            let nodes = find_all_retains(root, SyntaxKind::KW_RETAIN_AGGREGATE);
            let next = if !nodes.is_empty() {
                replace_first_and_remove_rest(src, &nodes, &line)
            } else {
                insert_after_last(
                    src,
                    root,
                    &[
                        SyntaxKind::RETAIN_DECL,
                        SyntaxKind::EFFECT_DECL,
                        SyntaxKind::HEADER_ITEM,
                    ],
                    &line,
                )
            };
            Ok(next)
        }
        SourcePatchOp::ReplaceEffect {
            effect_id,
            decl_source,
        } => {
            let snippet_node =
                validate_single_top_level_snippet(decl_source, SyntaxKind::EFFECT_DECL, "replace_effect")?;
            let declared_id = first_string_value(&snippet_node).ok_or_else(|| {
                "PATCH_SNIPPET_INVALID (replace_effect): missing effect string id".to_string()
            })?;
            if declared_id != *effect_id {
                return Err(format!(
                    "PATCH_IDENTITY_MISMATCH (replace_effect): target effect_id `{effect_id}` != snippet effect `{declared_id}`"
                ));
            }
            let next = if let Some(node) = find_effect(root, effect_id) {
                replace_range(src, node.text_range(), decl_source.trim())
            } else {
                insert_after_last(
                    src,
                    root,
                    &[SyntaxKind::EFFECT_DECL, SyntaxKind::HEADER_ITEM],
                    decl_source,
                )
            };
            Ok(next)
        }
        SourcePatchOp::RemoveEffect { effect_id } => {
            let Some(node) = find_effect(root, effect_id) else {
                return Err(format!("effect `{effect_id}` not found in source"));
            };
            Ok(replace_range(src, node.text_range(), ""))
        }
        SourcePatchOp::ReplacePureFn { name, fn_source } => {
            let snippet_node =
                validate_single_top_level_snippet(fn_source, SyntaxKind::PURE_FN_DECL, "replace_pure_fn")?;
            let declared_name = first_ident_value(&snippet_node).ok_or_else(|| {
                "PATCH_SNIPPET_INVALID (replace_pure_fn): missing function name".to_string()
            })?;
            if declared_name != *name {
                return Err(format!(
                    "PATCH_IDENTITY_MISMATCH (replace_pure_fn): target name `{name}` != snippet fn `{declared_name}`"
                ));
            }
            let next = if let Some(node) = find_pure_fn(root, name) {
                replace_range(src, node.text_range(), fn_source.trim())
            } else {
                insert_after_last(
                    src,
                    root,
                    &[
                        SyntaxKind::PURE_FN_DECL,
                        SyntaxKind::RETAIN_DECL,
                        SyntaxKind::EFFECT_DECL,
                    ],
                    fn_source,
                )
            };
            Ok(next)
        }
        SourcePatchOp::ReplaceWorkflow { workflow_source } => {
            validate_single_top_level_snippet(
                workflow_source,
                SyntaxKind::WORKFLOW_DECL,
                "replace_workflow",
            )?;
            let next = if let Some(node) = root
                .children()
                .find(|n| n.kind() == SyntaxKind::WORKFLOW_DECL)
            {
                replace_range(src, node.text_range(), workflow_source.trim())
            } else {
                insert_after_last(
                    src,
                    root,
                    &[
                        SyntaxKind::PURE_FN_DECL,
                        SyntaxKind::RETAIN_DECL,
                        SyntaxKind::EFFECT_DECL,
                    ],
                    workflow_source,
                )
            };
            Ok(next)
        }
        SourcePatchOp::ReplaceHandler {
            kind,
            handler_source,
        } => {
            let kw = match kind.as_str() {
                "on_late_event" => SyntaxKind::KW_ON_LATE_EVENT,
                "on_unknown_recovery" => SyntaxKind::KW_ON_UNKNOWN_RECOVERY,
                other => {
                    return Err(format!(
                        "invalid handler kind `{other}` (expected `on_late_event` or `on_unknown_recovery`)"
                    ));
                }
            };
            let snippet_node = validate_single_top_level_snippet(
                handler_source,
                SyntaxKind::HANDLER_DECL,
                "replace_handler",
            )?;
            let actual_kw = non_trivia_tokens(&snippet_node)
                .first()
                .map(SyntaxToken::kind);
            if actual_kw != Some(kw) {
                return Err(format!(
                    "PATCH_IDENTITY_MISMATCH (replace_handler): target kind `{kind}` != snippet handler `{actual_kw:?}`"
                ));
            }
            let next = if let Some(node) = find_handler(root, kw) {
                replace_range(src, node.text_range(), handler_source.trim())
            } else {
                insert_after_last(
                    src,
                    root,
                    &[SyntaxKind::HANDLER_DECL, SyntaxKind::WORKFLOW_DECL],
                    handler_source,
                )
            };
            Ok(next)
        }
        SourcePatchOp::AppendVowRule { rule_source } => {
            let rule = rule_source.trim();
            // Validate rule snippet parses as EXACTLY ONE VOW_RULE inside a wrapper vow block!
            let probe = format!("frozen_vow \"__probe\" {{\n    {rule}\n}}");
            let vow_node =
                validate_single_top_level_snippet(&probe, SyntaxKind::VOW_DECL, "append_vow_rule")?;
            let rules: Vec<SyntaxNode> = vow_node
                .children()
                .filter(|c| c.kind() == SyntaxKind::VOW_RULE)
                .collect();
            if rules.len() != 1 {
                return Err(format!(
                    "PATCH_SNIPPET_INVALID (append_vow_rule): expected exactly 1 vow rule, found {}",
                    rules.len()
                ));
            }
            let next = if let Some(vow_node) = root
                .children()
                .filter(|n| n.kind() == SyntaxKind::VOW_DECL)
                .last()
            {
                let Some(rbrace) = non_trivia_tokens(&vow_node)
                    .into_iter()
                    .rev()
                    .find(|t| t.kind() == SyntaxKind::R_BRACE)
                else {
                    return Err("malformed frozen_vow block missing `}`".to_string());
                };
                let pos: usize = rbrace.text_range().start().into();
                let mut out = String::with_capacity(src.len() + rule.len() + 8);
                out.push_str(&src[..pos]);
                out.push_str("    ");
                out.push_str(rule);
                out.push('\n');
                out.push_str(&src[pos..]);
                out
            } else {
                let block = format!("frozen_vow \"vow:patched\" {{\n    {rule}\n}}");
                insert_after_last(
                    src,
                    root,
                    &[SyntaxKind::HANDLER_DECL, SyntaxKind::WORKFLOW_DECL],
                    &block,
                )
            };
            Ok(next)
        }
    }
}

/// Compute real structural before/after IR semantic diff (closes C-P1-02!).
fn compute_ir_semantic_diff(old: &Program, new: &Program) -> Vec<String> {
    let mut diffs = Vec::new();
    if old.artifact_id != new.artifact_id {
        diffs.push(format!(
            "artifact_id: `{}` -> `{}`",
            old.artifact_id.0, new.artifact_id.0
        ));
    }
    if old.fuel_limit != new.fuel_limit {
        diffs.push(format!("fuel_limit: {} -> {}", old.fuel_limit, new.fuel_limit));
    }
    if old.retained_queries != new.retained_queries {
        diffs.push(format!(
            "retained_queries: {:?} -> {:?}",
            old.retained_queries.iter().map(|e| &e.0).collect::<Vec<_>>(),
            new.retained_queries.iter().map(|e| &e.0).collect::<Vec<_>>()
        ));
    }
    if old.retained_evidence_keys != new.retained_evidence_keys {
        diffs.push(format!(
            "retained_evidence_keys: {:?} -> {:?}",
            old.retained_evidence_keys, new.retained_evidence_keys
        ));
    }
    if old.retains_aggregate_summary != new.retains_aggregate_summary {
        diffs.push(format!(
            "retains_aggregate_summary: {} -> {}",
            old.retains_aggregate_summary, new.retains_aggregate_summary
        ));
    }
    for (id, old_c) in &old.contracts {
        match new.contracts.get(id) {
            None => diffs.push(format!("effect `{}` removed", id.0)),
            Some(new_c) if new_c != old_c => diffs.push(format!("effect `{}` modified", id.0)),
            _ => {}
        }
    }
    for id in new.contracts.keys() {
        if !old.contracts.contains_key(id) {
            diffs.push(format!("effect `{}` added", id.0));
        }
    }
    for (name, old_fn) in &old.pure_fns {
        match new.pure_fns.get(name) {
            None => diffs.push(format!("pure fn `{name}` removed")),
            Some(new_fn) if new_fn != old_fn => diffs.push(format!("pure fn `{name}` modified")),
            _ => {}
        }
    }
    for name in new.pure_fns.keys() {
        if !old.pure_fns.contains_key(name) {
            diffs.push(format!("pure fn `{name}` added"));
        }
    }
    if old.workflow.body != new.workflow.body || old.workflow.params != new.workflow.params {
        diffs.push(format!("workflow `{}` modified", new.workflow.name));
    }
    if old.workflow.on_late_event != new.workflow.on_late_event {
        diffs.push("handler `on_late_event` modified".to_string());
    }
    if old.workflow.on_unknown_recovery != new.workflow.on_unknown_recovery {
        diffs.push("handler `on_unknown_recovery` modified".to_string());
    }
    if old.frozen_vow != new.frozen_vow {
        diffs.push(format!(
            "frozen_vow rules: {} safety / {} commitment -> {} safety / {} commitment",
            old.frozen_vow.safety_templates.len(),
            old.frozen_vow.future_commitments.len(),
            new.frozen_vow.safety_templates.len(),
            new.frozen_vow.future_commitments.len()
        ));
    }
    diffs
}

/// Verify final compiled IR satisfies postconditions of the final set-style operations (closes C-P1-01!).
fn verify_postconditions(spec: &SourcePatchSpec, new_prog: &Program) -> Result<(), Vec<String>> {
    let mut errs = Vec::new();
    let mut final_queries: Option<&[String]> = None;
    let mut final_evidence: Option<&[String]> = None;
    let mut final_agg: Option<bool> = None;
    let mut final_artifact: Option<&str> = None;
    let mut final_fuel: Option<u64> = None;
    for op in &spec.operations {
        match op {
            SourcePatchOp::SetRetainQueries { queries } => final_queries = Some(queries),
            SourcePatchOp::SetRetainEvidence { keys } => final_evidence = Some(keys),
            SourcePatchOp::SetRetainAggregate { retain } => final_agg = Some(*retain),
            SourcePatchOp::SetArtifact { artifact_id } => final_artifact = Some(artifact_id),
            SourcePatchOp::SetFuel { fuel } => final_fuel = Some(*fuel),
            _ => {}
        }
    }
    if let Some(expected) = final_queries {
        let exp_set: BTreeSet<&str> = expected.iter().map(String::as_str).collect();
        let act_set: BTreeSet<&str> = new_prog.retained_queries.iter().map(|e| e.0.as_str()).collect();
        if exp_set != act_set {
            errs.push(format!(
                "POSTCONDITION_FAILED: retained_queries expected {exp_set:?}, got {act_set:?}"
            ));
        }
    }
    if let Some(expected) = final_evidence {
        let exp_set: BTreeSet<&str> = expected.iter().map(String::as_str).collect();
        let act_set: BTreeSet<&str> = new_prog
            .retained_evidence_keys
            .iter()
            .map(String::as_str)
            .collect();
        if exp_set != act_set {
            errs.push(format!(
                "POSTCONDITION_FAILED: retained_evidence_keys expected {exp_set:?}, got {act_set:?}"
            ));
        }
    }
    if let Some(exp) = final_agg
        && new_prog.retains_aggregate_summary != exp
    {
        errs.push(format!(
            "POSTCONDITION_FAILED: retains_aggregate_summary expected {exp}, got {}",
            new_prog.retains_aggregate_summary
        ));
    }
    if let Some(exp) = final_artifact
        && new_prog.artifact_id.0 != exp
    {
        errs.push(format!(
            "POSTCONDITION_FAILED: artifact_id expected `{exp}`, got `{}`",
            new_prog.artifact_id.0
        ));
    }
    if let Some(exp) = final_fuel
        && new_prog.fuel_limit != exp
    {
        errs.push(format!(
            "POSTCONDITION_FAILED: fuel_limit expected {exp}, got {}",
            new_prog.fuel_limit
        ));
    }
    if errs.is_empty() { Ok(()) } else { Err(errs) }
}

/// Apply an atomic lossless `.mn` CST source patch, format canonically, validate via full
/// compilation + `Program::static_validate()` + operation postconditions, and return `(formatted_source, receipt)`.
pub fn apply_source_patch(
    old_src: &str,
    spec: &SourcePatchSpec,
) -> Result<(String, SourcePatchReceipt), Vec<String>> {
    let old_prog = compile_mneme(old_src).map_err(|rep| {
        let mut errs: Vec<String> = rep
            .diagnostics
            .iter()
            .map(|d| format!("old source {}:{}: {}", d.line, d.col, d.message))
            .collect();
        errs.extend(rep.static_validation_errors);
        errs
    })?;
    let old_ir_hash = old_prog.content_hash();
    let old_src_blake3 = blake3::hash(old_src.as_bytes()).to_hex().to_string();

    let mut cur = old_src.to_string();
    for op in &spec.operations {
        cur = apply_single_op(&cur, op).map_err(|e| vec![e])?;
    }

    let formatted = format_mneme(&cur).map_err(|diags| {
        diags
            .into_iter()
            .map(|d| format!("patched format {}:{}: {}", d.line, d.col, d.message))
            .collect::<Vec<_>>()
    })?;

    let new_prog = compile_mneme(&formatted).map_err(|rep| {
        let mut errs: Vec<String> = rep
            .diagnostics
            .iter()
            .map(|d| format!("patched {}:{}: {}", d.line, d.col, d.message))
            .collect();
        errs.extend(rep.static_validation_errors);
        errs
    })?;

    verify_postconditions(spec, &new_prog)?;
    let semantic_diff = compute_ir_semantic_diff(&old_prog, &new_prog);

    let receipt = SourcePatchReceipt {
        schema_version: "mneme.source_patch.v1".to_string(),
        old_source_blake3: old_src_blake3,
        new_source_blake3: blake3::hash(formatted.as_bytes()).to_hex().to_string(),
        old_ir_content_hash: old_ir_hash,
        new_ir_content_hash: new_prog.content_hash(),
        ops_applied: spec.operations.len(),
        semantic_diff,
        validated: true,
    };
    Ok((formatted, receipt))
}
