//! M8 Lossless Source-Level `.mn` CST Patcher (`mneme patch` on `.mn` -> `.mn`).
//!
//! Performs deterministic, comment-preserving structural edits directly on the `rowan` CST of a
//! `.mn` source file, formats canonically (`format_mneme`), and enforces full compilation +
//! `Program::static_validate()` before returning the patched `.mn` source and BLAKE3 receipt.

use crate::syntax::kinds::{SyntaxKind, SyntaxNode, SyntaxToken};
use crate::syntax::lexer::decode_string_literal;
use crate::syntax::{compile_mneme, format_mneme, parse};
use schemars::JsonSchema;
use serde::{Deserialize, Serialize};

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

fn find_header(root: &SyntaxNode, kw: SyntaxKind) -> Option<SyntaxNode> {
    root.children()
        .filter(|n| n.kind() == SyntaxKind::HEADER_ITEM)
        .find(|n| non_trivia_tokens(n).first().map(SyntaxToken::kind) == Some(kw))
}

fn find_retain(root: &SyntaxNode, kw: SyntaxKind) -> Option<SyntaxNode> {
    root.children()
        .filter(|n| n.kind() == SyntaxKind::RETAIN_DECL)
        .find(|n| non_trivia_tokens(n).first().map(SyntaxToken::kind) == Some(kw))
}

fn find_effect(root: &SyntaxNode, effect_id: &str) -> Option<SyntaxNode> {
    root.children()
        .filter(|n| n.kind() == SyntaxKind::EFFECT_DECL)
        .find(|n| first_string_value(n).as_deref() == Some(effect_id))
}

fn find_pure_fn(root: &SyntaxNode, name: &str) -> Option<SyntaxNode> {
    root.children()
        .filter(|n| n.kind() == SyntaxKind::PURE_FN_DECL)
        .find(|n| {
            non_trivia_tokens(n)
                .into_iter()
                .find(|t| t.kind() == SyntaxKind::IDENT)
                .is_some_and(|t| t.text() == name)
        })
}

fn find_handler(root: &SyntaxNode, kw: SyntaxKind) -> Option<SyntaxNode> {
    root.children()
        .filter(|n| n.kind() == SyntaxKind::HANDLER_DECL)
        .find(|n| non_trivia_tokens(n).first().map(SyntaxToken::kind) == Some(kw))
}

/// Insert a new top-level declaration right after the last node matching `anchor_kinds`, or at end.
fn insert_after_last(src: &str, root: &SyntaxNode, anchor_kinds: &[SyntaxKind], snippet: &str) -> String {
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

fn apply_single_op(src: &str, op: &SourcePatchOp) -> Result<(String, String), String> {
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
            Ok((next, format!("set artifact = \"{artifact_id}\"")))
        }
        SourcePatchOp::SetFuel { fuel } => {
            let line = format!("fuel {fuel};");
            let next = if let Some(node) = find_header(root, SyntaxKind::KW_FUEL) {
                replace_range(src, node.text_range(), &line)
            } else {
                insert_after_last(src, root, &[SyntaxKind::HEADER_ITEM], &line)
            };
            Ok((next, format!("set fuel = {fuel}")))
        }
        SourcePatchOp::SetRetainQueries { queries } => {
            let line = format!("retain_queries {};", format_str_list(queries));
            let next = if let Some(node) = find_retain(root, SyntaxKind::KW_RETAIN_QUERIES) {
                replace_range(src, node.text_range(), &line)
            } else {
                insert_after_last(
                    src,
                    root,
                    &[SyntaxKind::RETAIN_DECL, SyntaxKind::EFFECT_DECL, SyntaxKind::HEADER_ITEM],
                    &line,
                )
            };
            Ok((next, format!("set retain_queries = {queries:?}")))
        }
        SourcePatchOp::SetRetainEvidence { keys } => {
            let line = format!("retain_evidence {};", format_str_list(keys));
            let next = if let Some(node) = find_retain(root, SyntaxKind::KW_RETAIN_EVIDENCE) {
                replace_range(src, node.text_range(), &line)
            } else {
                insert_after_last(
                    src,
                    root,
                    &[SyntaxKind::RETAIN_DECL, SyntaxKind::EFFECT_DECL, SyntaxKind::HEADER_ITEM],
                    &line,
                )
            };
            Ok((next, format!("set retain_evidence = {keys:?}")))
        }
        SourcePatchOp::SetRetainAggregate { retain } => {
            let line = format!("retain_aggregate {retain};");
            let next = if let Some(node) = find_retain(root, SyntaxKind::KW_RETAIN_AGGREGATE) {
                replace_range(src, node.text_range(), &line)
            } else {
                insert_after_last(
                    src,
                    root,
                    &[SyntaxKind::RETAIN_DECL, SyntaxKind::EFFECT_DECL, SyntaxKind::HEADER_ITEM],
                    &line,
                )
            };
            Ok((next, format!("set retain_aggregate = {retain}")))
        }
        SourcePatchOp::ReplaceEffect {
            effect_id,
            decl_source,
        } => {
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
            Ok((next, format!("upsert effect \"{effect_id}\"")))
        }
        SourcePatchOp::RemoveEffect { effect_id } => {
            let Some(node) = find_effect(root, effect_id) else {
                return Err(format!("effect `{effect_id}` not found in source"));
            };
            let next = replace_range(src, node.text_range(), "");
            Ok((next, format!("remove effect \"{effect_id}\"")))
        }
        SourcePatchOp::ReplacePureFn { name, fn_source } => {
            let next = if let Some(node) = find_pure_fn(root, name) {
                replace_range(src, node.text_range(), fn_source.trim())
            } else {
                insert_after_last(
                    src,
                    root,
                    &[SyntaxKind::PURE_FN_DECL, SyntaxKind::RETAIN_DECL, SyntaxKind::EFFECT_DECL],
                    fn_source,
                )
            };
            Ok((next, format!("upsert pure fn `{name}`")))
        }
        SourcePatchOp::ReplaceWorkflow { workflow_source } => {
            let next = if let Some(node) = root
                .children()
                .find(|n| n.kind() == SyntaxKind::WORKFLOW_DECL)
            {
                replace_range(src, node.text_range(), workflow_source.trim())
            } else {
                insert_after_last(
                    src,
                    root,
                    &[SyntaxKind::PURE_FN_DECL, SyntaxKind::RETAIN_DECL, SyntaxKind::EFFECT_DECL],
                    workflow_source,
                )
            };
            Ok((next, "replace workflow".to_string()))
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
            Ok((next, format!("upsert handler `{kind}`")))
        }
        SourcePatchOp::AppendVowRule { rule_source } => {
            let rule = rule_source.trim();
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
            Ok((next, format!("append vow rule `{rule}`")))
        }
    }
}

/// Apply an atomic lossless `.mn` CST source patch, format canonically, and validate via full
/// compilation + `Program::static_validate()` before returning `(formatted_source, receipt)`.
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
    let mut diffs = Vec::with_capacity(spec.operations.len());
    for op in &spec.operations {
        let (next, desc) = apply_single_op(&cur, op).map_err(|e| vec![e])?;
        cur = next;
        diffs.push(desc);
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

    let receipt = SourcePatchReceipt {
        schema_version: "mneme.source_patch.v1".to_string(),
        old_source_blake3: old_src_blake3,
        new_source_blake3: blake3::hash(formatted.as_bytes()).to_hex().to_string(),
        old_ir_content_hash: old_ir_hash,
        new_ir_content_hash: new_prog.content_hash(),
        ops_applied: spec.operations.len(),
        semantic_diff: diffs,
        validated: true,
    };
    Ok((formatted, receipt))
}
