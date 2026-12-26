//! Stateless CST-backed LSP analysis providers:
//! diagnostics, canonical formatting, document symbols, CST-role-aware hover & go-to-definition,
//! and verified Outcome QuickFixes with client-capability & kind filtering.

use crate::ir::{EffectKind, Program};
use crate::lsp::proto::{
    CodeAction, Diagnostic, DocumentSymbol, Hover, Location, MarkupContent, Position, Range,
    SymbolInformation, TextEdit, Utf16LineIndex, WorkspaceEdit,
};
use crate::syntax::fmt::format_mneme;
use crate::syntax::kinds::{SyntaxKind, SyntaxNode, SyntaxToken};
use crate::syntax::lexer::decode_string_literal;
use crate::syntax::lower::lower_source_file;
use crate::syntax::parser::{ParseOutput, parse};
use rowan::{TextSize, TokenAtOffset};
use std::collections::{BTreeMap, BTreeSet};

/// Cached per-document LSP analysis (built once per document change; reused across
/// hover, go-to-definition, documentSymbol, and codeAction with zero reparsing!).
pub struct CachedDocAnalysis {
    pub line_index: Utf16LineIndex,
    pub parsed: ParseOutput,
    pub lowered: Option<Program>,
    pub diagnostics: Vec<Diagnostic>,
}

impl CachedDocAnalysis {
    pub fn build(src: &str) -> Self {
        let line_index = Utf16LineIndex::new(src);
        let parsed = parse(src);
        let mut diagnostics = Vec::new();
        let mut lowered = None;

        for d in &parsed.errors {
            diagnostics.push(Diagnostic {
                range: line_index.range_from_bytes(src, d.start, d.end.max(d.start + 1)),
                severity: 1,
                source: "mneme.parse".to_string(),
                message: d.message.clone(),
                code: Some("MN-PARSE".to_string()),
            });
        }

        if diagnostics.is_empty() {
            match lower_source_file(src, &parsed.root) {
                Ok(prog) => {
                    let ext_write_effects: BTreeSet<String> = prog
                        .contracts
                        .values()
                        .filter(|c| c.kind == EffectKind::ExternalWrite)
                        .map(|c| c.id.0.clone())
                        .collect();

                    if let Err(static_errs) = prog.static_validate() {
                        let mut used_match_starts: BTreeSet<usize> = BTreeSet::new();
                        let mut used_return_starts: BTreeSet<usize> = BTreeSet::new();
                        for msg in static_errs {
                            let (s, e) = locate_static_error_span(
                                &parsed.root,
                                &msg,
                                &ext_write_effects,
                                &mut used_match_starts,
                                &mut used_return_starts,
                            );
                            diagnostics.push(Diagnostic {
                                range: line_index.range_from_bytes(src, s, e),
                                severity: 1,
                                source: "mneme.static".to_string(),
                                message: msg,
                                code: Some("MN-STATIC".to_string()),
                            });
                        }
                    }
                    lowered = Some(prog);
                }
                Err(errs) => {
                    for d in errs {
                        diagnostics.push(Diagnostic {
                            range: line_index.range_from_bytes(
                                src,
                                d.start,
                                d.end.max(d.start + 1),
                            ),
                            severity: 1,
                            source: "mneme.lower".to_string(),
                            message: d.message,
                            code: Some("MN-LOWER".to_string()),
                        });
                    }
                }
            }
        }

        Self {
            line_index,
            parsed,
            lowered,
            diagnostics,
        }
    }
}

/// Compute full parse + lowering + static-validation LSP diagnostics with exact UTF-16 ranges.
pub fn compute_diagnostics(src: &str) -> Vec<Diagnostic> {
    CachedDocAnalysis::build(src).diagnostics
}

pub fn format_document(src: &str) -> Option<Vec<TextEdit>> {
    let formatted = format_mneme(src).ok()?;
    if formatted == src {
        return Some(Vec::new());
    }
    let idx = Utf16LineIndex::new(src);
    Some(vec![TextEdit {
        range: idx.full_document_range(src),
        new_text: formatted,
    }])
}

pub fn document_symbols(src: &str) -> Vec<DocumentSymbol> {
    let idx = Utf16LineIndex::new(src);
    let parsed = parse(src);
    document_symbols_with(&parsed.root, &idx, src)
}

pub fn document_symbols_cached(src: &str, doc: &CachedDocAnalysis) -> Vec<DocumentSymbol> {
    document_symbols_with(&doc.parsed.root, &doc.line_index, src)
}

fn document_symbols_with(
    root: &SyntaxNode,
    idx: &Utf16LineIndex,
    src: &str,
) -> Vec<DocumentSymbol> {
    let mut syms = Vec::new();

    for child in root.children() {
        let range = node_range(idx, src, &child);
        match child.kind() {
            SyntaxKind::EFFECT_DECL => {
                if let Some(tok) = first_token(&child, SyntaxKind::STRING) {
                    let name = decode_string_literal(tok.text())
                        .unwrap_or_else(|_| tok.text().to_string());
                    let kind_detail = if first_token(&child, SyntaxKind::KW_READ_ONLY).is_some() {
                        "read_only"
                    } else {
                        "external_write"
                    };
                    syms.push(DocumentSymbol {
                        name: format!("effect \"{name}\""),
                        detail: Some(kind_detail.to_string()),
                        kind: 11, // Interface
                        range,
                        selection_range: token_range(idx, src, &tok),
                    });
                }
            }
            SyntaxKind::PURE_FN_DECL => {
                if let Some(tok) = first_token(&child, SyntaxKind::IDENT) {
                    syms.push(DocumentSymbol {
                        name: tok.text().to_string(),
                        detail: Some("pure fn".to_string()),
                        kind: 12, // Function
                        range,
                        selection_range: token_range(idx, src, &tok),
                    });
                }
            }
            SyntaxKind::WORKFLOW_DECL => {
                if let Some(tok) = first_token(&child, SyntaxKind::IDENT) {
                    syms.push(DocumentSymbol {
                        name: tok.text().to_string(),
                        detail: Some("workflow".to_string()),
                        kind: 6, // Method
                        range,
                        selection_range: token_range(idx, src, &tok),
                    });
                }
            }
            SyntaxKind::HANDLER_DECL => {
                if let Some(tok) = first_non_trivia_token(&child) {
                    syms.push(DocumentSymbol {
                        name: tok.text().to_string(),
                        detail: Some("handler".to_string()),
                        kind: 24, // Event
                        range,
                        selection_range: token_range(idx, src, &tok),
                    });
                }
            }
            SyntaxKind::VOW_DECL => {
                if let Some(tok) = first_token(&child, SyntaxKind::STRING) {
                    let id = decode_string_literal(tok.text())
                        .unwrap_or_else(|_| tok.text().to_string());
                    syms.push(DocumentSymbol {
                        name: format!("frozen_vow \"{id}\""),
                        detail: Some("epistemic & safety vow".to_string()),
                        kind: 23, // Struct
                        range,
                        selection_range: token_range(idx, src, &tok),
                    });
                }
            }
            _ => {}
        }
    }
    syms
}

pub fn symbol_information(uri: &str, src: &str) -> Vec<SymbolInformation> {
    document_symbols(src)
        .into_iter()
        .map(|s| SymbolInformation {
            name: s.name,
            kind: s.kind,
            location: Location {
                uri: uri.to_string(),
                range: s.range,
            },
        })
        .collect()
}

pub fn symbol_information_cached(
    uri: &str,
    src: &str,
    doc: &CachedDocAnalysis,
) -> Vec<SymbolInformation> {
    document_symbols_cached(src, doc)
        .into_iter()
        .map(|s| SymbolInformation {
            name: s.name,
            kind: s.kind,
            location: Location {
                uri: uri.to_string(),
                range: s.range,
            },
        })
        .collect()
}

pub fn hover_at(src: &str, pos: Position) -> Option<Hover> {
    hover_at_with_format(src, pos, true)
}

pub fn hover_at_with_format(src: &str, pos: Position, prefer_markdown: bool) -> Option<Hover> {
    let idx = Utf16LineIndex::new(src);
    let parsed = parse(src);
    let lowered = lower_source_file(src, &parsed.root).ok();
    hover_at_with(&parsed.root, &idx, lowered.as_ref(), src, pos, prefer_markdown)
}

pub fn hover_at_cached(
    src: &str,
    doc: &CachedDocAnalysis,
    pos: Position,
    prefer_markdown: bool,
) -> Option<Hover> {
    hover_at_with(
        &doc.parsed.root,
        &doc.line_index,
        doc.lowered.as_ref(),
        src,
        pos,
        prefer_markdown,
    )
}

fn hover_at_with(
    root: &SyntaxNode,
    idx: &Utf16LineIndex,
    lowered: Option<&Program>,
    src: &str,
    pos: Position,
    prefer_markdown: bool,
) -> Option<Hover> {
    let offset = idx.position_to_offset(src, pos);
    let tok = token_at_byte_offset(root, offset)?;
    let range = token_range(idx, src, &tok);
    let mk = |md: String, plain: String| Hover {
        contents: MarkupContent {
            kind: if prefer_markdown {
                "markdown".to_string()
            } else {
                "plaintext".to_string()
            },
            value: if prefer_markdown { md } else { plain },
        },
        range: Some(range),
    };

    // 1. Effect string hover — ONLY in effect-bearing CST roles (P1-03!)
    if tok.kind() == SyntaxKind::STRING
        && is_effect_reference_token(&tok)
        && let Ok(name) = decode_string_literal(tok.text())
        && let Some(prog) = lowered
        && let Some(c) = prog.contracts.get(&crate::ir::EffectId(name))
    {
        let md = format!(
            "```mneme\neffect \"{}\" {:?} (v{})\n```\n- **delivery**: `{:?}`\n- **dedup**: `{:?}`\n- **reconcile**: `{:?}`\n- **compensate**: `{:?}`",
            c.id.0, c.kind, c.version, c.delivery, c.dedup, c.reconcile, c.compensate
        );
        let plain = format!(
            "effect \"{}\" {:?} (v{}) | delivery={:?} | dedup={:?} | reconcile={:?} | compensate={:?}",
            c.id.0, c.kind, c.version, c.delivery, c.dedup, c.reconcile, c.compensate
        );
        return Some(mk(md, plain));
    }

    // 2. Pure fn (decl or call callee only) or workflow decl hover — NEVER shadowed local vars (P1-03!)
    if tok.kind() == SyntaxKind::IDENT
        && let Some(prog) = lowered
    {
        let name = tok.text();
        if is_pure_fn_reference_token(&tok)
            && let Some(pfn) = prog.pure_fns.get(name)
        {
            let md = format!(
                "```mneme\npure fn {}({})\n```\nDeterministic side-effect-free helper function.",
                pfn.name,
                pfn.params.join(", ")
            );
            let plain = format!(
                "pure fn {}({}) - Deterministic side-effect-free helper function.",
                pfn.name,
                pfn.params.join(", ")
            );
            return Some(mk(md, plain));
        }
        if is_workflow_decl_name(&tok) && prog.workflow.name == name {
            let md = format!(
                "```mneme\nworkflow {}({})\n```\nDurable workflow entry point (fuel limit: `{}`).",
                prog.workflow.name,
                prog.workflow.params.join(", "),
                prog.fuel_limit
            );
            let plain = format!(
                "workflow {}({}) - Durable workflow entry point (fuel limit: {}).",
                prog.workflow.name,
                prog.workflow.params.join(", "),
                prog.fuel_limit
            );
            return Some(mk(md, plain));
        }
    }

    // 3. Keyword hover docs
    let doc = match tok.kind() {
        SyntaxKind::KW_PERFORM => Some((
            "**`perform @site \"effect\"(key, input) -> bind;`**\n\nExecutes a durable interaction pinned by `(instance_id, effect, key)`. For `external_write` effects, returns an `Outcome` (`Committed | Failed | Unknown`) that MUST be exhaustively matched.",
            "perform @site \"effect\"(key, input) -> bind; - Executes a durable interaction pinned by (instance_id, effect, key).",
        )),
        SyntaxKind::KW_OBLIGATION => Some((
            "**`obligation @site <settle|reconcile|compensate|escalate>(...) -> bind;`**\n\nPerforms an atomic, ledger-checked transition on an unsettled external obligation handle (`OpRef`).",
            "obligation @site <settle|reconcile|compensate|escalate>(...) -> bind; - Atomic transition on an unsettled obligation handle.",
        )),
        SyntaxKind::KW_FROZEN_VOW => Some((
            "**`frozen_vow \"id\" { ... }`**\n\nDeclares immutable safety templates (checked by L3 DST) and future commitments (checked by L4 Epistemic Fulfillment Conservation).",
            "frozen_vow \"id\" { ... } - Declares immutable safety templates (L3) and future commitments (L4).",
        )),
        SyntaxKind::KW_RACE => Some((
            "**`race @site { left } | { right } -> (winner, pending_refs);`**\n\nStructured deterministic race capturing winner value and unsettled loser `OpRef` handles for replay & cleanup.",
            "race @site { left } | { right } -> (winner, pending_refs); - Structured deterministic race.",
        )),
        SyntaxKind::KW_TRY => Some((
            "**`try bind = expr;`**\n\nEarly-returns on `Err(e)` for binary `Result`. Statically forbidden on `ExternalWrite` `Outcome` so `Unknown` can never be swallowed.",
            "try bind = expr; - Early-returns on Err(e) for Result (forbidden on ExternalWrite Outcome).",
        )),
        SyntaxKind::KW_UNKNOWN => Some((
            "**`Unknown(op_ref)`**\n\nExternal outcome is indeterminate (e.g. crash or lost receipt after commit). Carries an authoritative `OpRef` handle for `obligation reconcile/compensate/escalate`.",
            "Unknown(op_ref) - External outcome is indeterminate; carries an OpRef handle.",
        )),
        _ => None,
    };

    doc.map(|(md, plain)| mk(md.to_string(), plain.to_string()))
}

pub fn goto_definition(uri: &str, src: &str, pos: Position) -> Option<Location> {
    let idx = Utf16LineIndex::new(src);
    let parsed = parse(src);
    goto_definition_with(uri, &parsed.root, &idx, src, pos)
}

pub fn goto_definition_cached(
    uri: &str,
    src: &str,
    doc: &CachedDocAnalysis,
    pos: Position,
) -> Option<Location> {
    goto_definition_with(uri, &doc.parsed.root, &doc.line_index, src, pos)
}

fn goto_definition_with(
    uri: &str,
    root: &SyntaxNode,
    idx: &Utf16LineIndex,
    src: &str,
    pos: Position,
) -> Option<Location> {
    let offset = idx.position_to_offset(src, pos);
    let tok = token_at_byte_offset(root, offset)?;

    // Jump from effect-role string ONLY -> `effect "..."` declaration (P1-03!)
    if tok.kind() == SyntaxKind::STRING
        && is_effect_reference_token(&tok)
        && let Ok(target_eff) = decode_string_literal(tok.text())
    {
        for child in root.children() {
            if child.kind() == SyntaxKind::EFFECT_DECL
                && let Some(nt) = first_token(&child, SyntaxKind::STRING)
                && decode_string_literal(nt.text()).ok().as_deref() == Some(target_eff.as_str())
            {
                return Some(Location {
                    uri: uri.to_string(),
                    range: token_range(idx, src, &nt),
                });
            }
        }
    }

    // Jump from pure fn call callee / decl ONLY -> `pure fn <name>` declaration (P1-03!)
    if tok.kind() == SyntaxKind::IDENT && is_pure_fn_reference_token(&tok) {
        let name = tok.text();
        for child in root.children() {
            if child.kind() == SyntaxKind::PURE_FN_DECL
                && let Some(nt) = first_token(&child, SyntaxKind::IDENT)
                && nt.text() == name
            {
                return Some(Location {
                    uri: uri.to_string(),
                    range: token_range(idx, src, &nt),
                });
            }
        }
    }

    None
}

/// Generate LSP CodeActions filtered by LSP 3.17 `context.only` kinds and client literal support.
pub fn code_actions(uri: &str, src: &str, req_range: Range) -> Vec<CodeAction> {
    code_actions_filtered(uri, src, req_range, None, true)
}

pub fn code_actions_filtered(
    uri: &str,
    src: &str,
    req_range: Range,
    only_kinds: Option<&[String]>,
    literal_support: bool,
) -> Vec<CodeAction> {
    if !literal_support {
        return Vec::new();
    }
    let doc = CachedDocAnalysis::build(src);
    code_actions_cached(uri, src, &doc, req_range, only_kinds, literal_support)
}

pub fn code_actions_cached(
    uri: &str,
    src: &str,
    doc: &CachedDocAnalysis,
    req_range: Range,
    only_kinds: Option<&[String]>,
    literal_support: bool,
) -> Vec<CodeAction> {
    if !literal_support {
        return Vec::new();
    }
    let idx = &doc.line_index;
    let root = &doc.parsed.root;
    let orig_diag_count = doc.diagnostics.len();
    let mut actions = Vec::new();

    if kind_allowed("quickfix", only_kinds) {
        let ext_write_effects = collect_external_write_effects(root);
        let outcome_vars = collect_outcome_binding_names(root, &ext_write_effects);
        let mut stack = vec![root.clone()];
        while let Some(node) = stack.pop() {
            if node.kind() == SyntaxKind::MATCH_EXPR {
                let mrange = node_range(idx, src, &node);
                if ranges_overlap(mrange, req_range)
                    && let Some(action) = outcome_quickfix_for_match(
                        uri,
                        src,
                        idx,
                        &node,
                        &outcome_vars,
                        orig_diag_count,
                    )
                {
                    actions.push(action);
                }
            }
            for c in node.children() {
                stack.push(c);
            }
        }
    }

    if kind_allowed("source.fixAll", only_kinds)
        && let Ok(formatted) = format_mneme(src)
        && formatted != src
    {
        let mut changes = BTreeMap::new();
        changes.insert(
            uri.to_string(),
            vec![TextEdit {
                range: idx.full_document_range(src),
                new_text: formatted,
            }],
        );
        actions.push(CodeAction {
            title: "Format Mneme document (mneme fmt)".to_string(),
            kind: Some("source.fixAll".to_string()),
            is_preferred: Some(false),
            edit: Some(WorkspaceEdit { changes }),
        });
    }

    actions
}

fn kind_allowed(action_kind: &str, only_kinds: Option<&[String]>) -> bool {
    let Some(only) = only_kinds else {
        return true;
    };
    if only.is_empty() {
        return true;
    }
    only.iter().any(|req| {
        action_kind == req
            || action_kind
                .strip_prefix(req.as_str())
                .is_some_and(|rest| rest.starts_with('.'))
    })
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ArmKind {
    Committed,
    Failed,
    Unknown,
    Catchall,
    Other,
}

fn classify_match_arm(arm: &SyntaxNode) -> ArmKind {
    let Some(pat) = arm.children().find(|c| c.kind() == SyntaxKind::PAT) else {
        return ArmKind::Other;
    };
    let tokens: Vec<SyntaxToken> = pat
        .children_with_tokens()
        .filter_map(|e| e.into_token())
        .filter(|t| !t.kind().is_trivia())
        .collect();
    let Some(first) = tokens.first() else {
        return ArmKind::Other;
    };
    match first.kind() {
        SyntaxKind::KW_COMMITTED => ArmKind::Committed,
        SyntaxKind::KW_FAILED => ArmKind::Failed,
        SyntaxKind::KW_UNKNOWN => ArmKind::Unknown,
        SyntaxKind::UNDERSCORE => ArmKind::Catchall,
        // Bare identifier (e.g. `other => ...`) is a variable catchall in Mneme lowering (P1-01!)
        SyntaxKind::IDENT if tokens.len() == 1 => ArmKind::Catchall,
        _ => ArmKind::Other,
    }
}

fn match_scrutinee_ident(match_node: &SyntaxNode) -> Option<String> {
    // `match <expr> { ... }` -> unwrap arbitrary balanced parentheses (e.g. `match ((x)) { ... }`; closes P1-02!).
    let mut non_trivia = Vec::new();
    for el in match_node.children_with_tokens() {
        match el {
            rowan::NodeOrToken::Token(t) if t.kind() == SyntaxKind::KW_MATCH => continue,
            rowan::NodeOrToken::Token(t) if t.kind() == SyntaxKind::L_BRACE => break,
            rowan::NodeOrToken::Token(t) if !t.kind().is_trivia() => non_trivia.push(t),
            rowan::NodeOrToken::Node(n) => {
                for tok in n.descendants_with_tokens().filter_map(|x| x.into_token()) {
                    if !tok.kind().is_trivia() {
                        non_trivia.push(tok);
                    }
                }
            }
            _ => {}
        }
    }
    let mut slice = non_trivia.as_slice();
    while slice.len() >= 2
        && slice.first().is_some_and(|t| t.kind() == SyntaxKind::L_PAREN)
        && slice.last().is_some_and(|t| t.kind() == SyntaxKind::R_PAREN)
    {
        slice = &slice[1..slice.len() - 1];
    }
    if slice.len() == 1 && slice[0].kind() == SyntaxKind::IDENT {
        Some(slice[0].text().to_string())
    } else {
        None
    }
}

fn outcome_quickfix_for_match(
    uri: &str,
    src: &str,
    idx: &Utf16LineIndex,
    match_node: &SyntaxNode,
    outcome_vars: &BTreeSet<String>,
    orig_diag_count: usize,
) -> Option<CodeAction> {
    let mut has_committed = false;
    let mut has_failed = false;
    let mut has_unknown = false;
    let mut first_catchall_start: Option<usize> = None;
    let mut first_arm_start: Option<usize> = None;

    for arm in match_node
        .children()
        .filter(|c| c.kind() == SyntaxKind::MATCH_ARM)
    {
        if first_arm_start.is_none() {
            first_arm_start = Some(arm.text_range().start().into());
        }
        match classify_match_arm(&arm) {
            ArmKind::Committed => has_committed = true,
            ArmKind::Failed => has_failed = true,
            ArmKind::Unknown => has_unknown = true,
            ArmKind::Catchall if first_catchall_start.is_none() => {
                first_catchall_start = Some(arm.text_range().start().into());
            }
            _ => {}
        }
    }

    let scrutinee_is_outcome = match_scrutinee_ident(match_node)
        .is_some_and(|name| outcome_vars.contains(&name));
    let touches_outcome = has_committed || has_failed || has_unknown || scrutinee_is_outcome;
    if !touches_outcome || (has_committed && has_failed && has_unknown) {
        return None;
    }

    let nl = if src.contains("\r\n") { "\r\n" } else { "\n" };
    let match_text = match_node.text().to_string();
    let is_single_line = !match_text.contains('\n') && !match_text.contains('\r');

    let mut missing = Vec::new();
    let mut arm_lines = Vec::new();
    if !has_committed {
        missing.push("Committed");
        arm_lines.push("Committed(v) => return Ok(v);");
    }
    if !has_failed {
        missing.push("Failed");
        arm_lines.push("Failed(e) => return Err(e);");
    }
    if !has_unknown {
        missing.push("Unknown");
        arm_lines.push("Unknown(op_ref) => return Err(\"unknown_pending\");");
    }

    // Insert BEFORE earliest catchall (`_` or bare var) or before `}` preserving source indentation.
    // Never jump before non-whitespace tokens on mixed-line blocks like `match x { other => ...\n}` (P1-01, P2-02!).
    let (insert_byte, snippet) = if let Some(cs) = first_catchall_start {
        let line_start = line_start_byte(src, cs);
        let starts_own_line = src[line_start..cs]
            .bytes()
            .all(|b| b == b' ' || b == b'\t');
        if is_single_line || !starts_own_line {
            let mut s = String::new();
            for line in &arm_lines {
                s.push_str(line);
                s.push(' ');
            }
            (cs, s)
        } else {
            let indent = leading_indent(src, line_start);
            let mut s = String::new();
            for line in &arm_lines {
                s.push_str(indent);
                s.push_str(line);
                s.push_str(nl);
            }
            (line_start, s)
        }
    } else {
        let rbrace = match_node
            .children_with_tokens()
            .filter_map(|e| e.into_token())
            .filter(|t| t.kind() == SyntaxKind::R_BRACE)
            .last()?;
        let rbrace_byte: usize = rbrace.text_range().start().into();
        let rbrace_line_start = line_start_byte(src, rbrace_byte);
        let rbrace_own_line = src[rbrace_line_start..rbrace_byte]
            .bytes()
            .all(|b| b == b' ' || b == b'\t');
        if is_single_line || !rbrace_own_line {
            let mut s = String::new();
            for line in &arm_lines {
                s.push(' ');
                s.push_str(line);
            }
            s.push(' ');
            (rbrace_byte, s)
        } else {
            let rbrace_indent = leading_indent(src, rbrace_line_start);
            let arm_indent = first_arm_start
                .filter(|&a| {
                    let ls = line_start_byte(src, a);
                    src[ls..a].bytes().all(|b| b == b' ' || b == b'\t')
                })
                .map(|a| leading_indent(src, line_start_byte(src, a)).to_string())
                .unwrap_or_else(|| format!("{rbrace_indent}    "));
            let mut s = String::new();
            for line in &arm_lines {
                s.push_str(&arm_indent);
                s.push_str(line);
                s.push_str(nl);
            }
            (rbrace_line_start, s)
        }
    };

    let insert_pos = idx.offset_to_position(src, insert_byte);
    let edit = TextEdit {
        range: Range {
            start: insert_pos,
            end: insert_pos,
        },
        new_text: snippet,
    };

    // Validate patched source before marking `isPreferred: true` (P1-01).
    let patched = idx.apply_text_edit(src, &edit);
    let is_preferred = compute_diagnostics(&patched).len() < orig_diag_count;

    let mut changes = BTreeMap::new();
    changes.insert(uri.to_string(), vec![edit]);

    Some(CodeAction {
        title: format!("Add missing Outcome arm(s): {}", missing.join(", ")),
        kind: Some("quickfix".to_string()),
        is_preferred: Some(is_preferred),
        edit: Some(WorkspaceEdit { changes }),
    })
}

fn line_start_byte(src: &str, byte_offset: usize) -> usize {
    let clamped = byte_offset.min(src.len());
    src[..clamped]
        .rfind(['\n', '\r'])
        .map(|i| i + 1)
        .unwrap_or(0)
}

fn leading_indent(src: &str, line_start: usize) -> &str {
    let rest = &src[line_start..];
    let len = rest
        .bytes()
        .take_while(|&b| b == b' ' || b == b'\t')
        .count();
    &rest[..len]
}

fn collect_external_write_effects(root: &SyntaxNode) -> BTreeSet<String> {
    let mut set = BTreeSet::new();
    for child in root.children() {
        if child.kind() == SyntaxKind::EFFECT_DECL
            && first_token(&child, SyntaxKind::KW_EXTERNAL_WRITE).is_some()
            && let Some(st) = first_token(&child, SyntaxKind::STRING)
            && let Ok(name) = decode_string_literal(st.text())
        {
            set.insert(name);
        }
    }
    set
}

fn collect_outcome_binding_names(
    root: &SyntaxNode,
    ext_write_effects: &BTreeSet<String>,
) -> BTreeSet<String> {
    collect_outcome_binding_positions(root, ext_write_effects)
        .into_iter()
        .map(|(name, _)| name)
        .collect()
}

fn collect_outcome_binding_positions(
    root: &SyntaxNode,
    ext_write_effects: &BTreeSet<String>,
) -> Vec<(String, usize)> {
    collect_outcome_perform_nodes(root, ext_write_effects)
        .into_iter()
        .map(|(name, n)| (name, n.text_range().start().into()))
        .collect()
}

fn collect_outcome_perform_nodes(
    root: &SyntaxNode,
    ext_write_effects: &BTreeSet<String>,
) -> Vec<(String, SyntaxNode)> {
    let mut vars = Vec::new();
    let mut stack = vec![root.clone()];
    while let Some(n) = stack.pop() {
        if n.kind() == SyntaxKind::PERFORM_STMT
            && let Some(st) = first_token(&n, SyntaxKind::STRING)
            && let Ok(eff) = decode_string_literal(st.text())
            && ext_write_effects.contains(&eff)
        {
            let mut saw_arrow = false;
            for el in n.children_with_tokens() {
                if let rowan::NodeOrToken::Token(t) = el {
                    if t.kind() == SyntaxKind::ARROW {
                        saw_arrow = true;
                    } else if saw_arrow && t.kind() == SyntaxKind::IDENT {
                        vars.push((t.text().to_string(), n.clone()));
                        break;
                    }
                }
            }
        }
        let mut kids: Vec<_> = n.children().collect();
        kids.reverse();
        stack.extend(kids);
    }
    vars
}

fn try_stmt_rhs_idents(try_node: &SyntaxNode) -> Vec<String> {
    let mut out = Vec::new();
    let mut saw_eq = false;
    for el in try_node.children_with_tokens() {
        match el {
            rowan::NodeOrToken::Token(t) if t.kind() == SyntaxKind::EQ => saw_eq = true,
            rowan::NodeOrToken::Token(t) if saw_eq && t.kind() == SyntaxKind::IDENT => {
                out.push(t.text().to_string());
            }
            rowan::NodeOrToken::Node(n) if saw_eq => {
                for tok in n.descendants_with_tokens().filter_map(|x| x.into_token()) {
                    if tok.kind() == SyntaxKind::IDENT {
                        out.push(tok.text().to_string());
                    }
                }
            }
            _ => {}
        }
    }
    out
}

fn is_effect_reference_token(tok: &SyntaxToken) -> bool {
    let Some(parent) = tok.parent() else {
        return false;
    };
    match parent.kind() {
        SyntaxKind::EFFECT_DECL => {
            first_token(&parent, SyntaxKind::STRING).is_some_and(|t| t == *tok)
        }
        SyntaxKind::PERFORM_STMT => {
            first_token(&parent, SyntaxKind::STRING).is_some_and(|t| t == *tok)
        }
        SyntaxKind::OBLIGATION_STMT => {
            // ONLY `reconcile(op, "effect")` and `compensate(op, "effect", ...)` name an effect;
            // `escalate(op, "queue", reason)` names a human escalation queue, NOT an effect (closes P1-03!).
            (first_token(&parent, SyntaxKind::KW_RECONCILE).is_some()
                || first_token(&parent, SyntaxKind::KW_COMPENSATE).is_some())
                && first_token(&parent, SyntaxKind::STRING).is_some_and(|t| t == *tok)
        }
        SyntaxKind::EFFECT_FIELD => {
            first_token(&parent, SyntaxKind::KW_RECONCILE).is_some()
                || first_token(&parent, SyntaxKind::KW_COMPENSATE).is_some()
        }
        SyntaxKind::RETAIN_DECL => first_token(&parent, SyntaxKind::KW_RETAIN_QUERIES).is_some(),
        SyntaxKind::LIST_EXPR => parent
            .parent()
            .is_some_and(|gp| {
                gp.kind() == SyntaxKind::RETAIN_DECL
                    && first_token(&gp, SyntaxKind::KW_RETAIN_QUERIES).is_some()
            }),
        SyntaxKind::VOW_RULE => true,
        _ => false,
    }
}

fn is_pure_fn_reference_token(tok: &SyntaxToken) -> bool {
    let Some(parent) = tok.parent() else {
        return false;
    };
    match parent.kind() {
        SyntaxKind::PURE_FN_DECL => {
            first_token(&parent, SyntaxKind::IDENT).is_some_and(|t| t == *tok)
        }
        SyntaxKind::CALL_EXPR => first_token(&parent, SyntaxKind::IDENT).is_some_and(|t| t == *tok),
        _ => false,
    }
}

fn is_workflow_decl_name(tok: &SyntaxToken) -> bool {
    tok.parent().is_some_and(|p| {
        p.kind() == SyntaxKind::WORKFLOW_DECL
            && first_token(&p, SyntaxKind::IDENT).is_some_and(|t| t == *tok)
    })
}

fn is_match_broken_for_outcome(
    node: &SyntaxNode,
    outcome_vars: &BTreeSet<String>,
    want_catchall_error: bool,
) -> bool {
    let mut has_c = false;
    let mut has_f = false;
    let mut has_u = false;
    let mut catchall_before_complete = false;
    let mut touches = match_scrutinee_ident(node).is_some_and(|v| outcome_vars.contains(&v));

    for arm in node.children().filter(|c| c.kind() == SyntaxKind::MATCH_ARM) {
        match classify_match_arm(&arm) {
            ArmKind::Committed => {
                touches = true;
                has_c = true;
            }
            ArmKind::Failed => {
                touches = true;
                has_f = true;
            }
            ArmKind::Unknown => {
                touches = true;
                has_u = true;
            }
            ArmKind::Catchall => {
                if touches && !(has_c && has_f && has_u) {
                    catchall_before_complete = true;
                }
            }
            ArmKind::Other => {}
        }
    }
    if !touches {
        return false;
    }
    if want_catchall_error {
        catchall_before_complete
    } else {
        !(has_c && has_f && has_u)
    }
}

fn locate_static_error_span(
    root: &SyntaxNode,
    msg: &str,
    ext_write_effects: &BTreeSet<String>,
    used_match_starts: &mut BTreeSet<usize>,
    used_return_starts: &mut BTreeSet<usize>,
) -> (usize, usize) {
    // 1. Site-referenced error: `Site \`foo\` ...` -> locate `@foo` token
    if let Some(rest) = msg.strip_prefix("Site `")
        && let Some(site_name) = rest.split('`').next()
    {
        let want = format!("@{site_name}");
        if let Some(tok) = find_token(root, |t| {
            t.kind() == SyntaxKind::SITE_TAG && t.text() == want
        }) {
            return (tok.text_range().start().into(), tok.text_range().end().into());
        }
    }

    // 2. TryResult error -> locate the ACTUAL offending TRY_STMT (not just the first one! Closes P1-02!)
    if msg.contains("TryResult") {
        let outcome_binds = collect_outcome_binding_positions(root, ext_write_effects);
        let outcome_vars: BTreeSet<String> = outcome_binds.iter().map(|(v, _)| v.clone()).collect();
        let tries = collect_nodes(root, SyntaxKind::TRY_STMT);
        let matched = if let Some(rest) = msg.strip_prefix("TryResult binding `")
            && let Some(bind_name) = rest.split('`').next()
        {
            tries.iter().find(|t| {
                let ts: usize = t.text_range().start().into();
                first_token(t, SyntaxKind::IDENT).is_some_and(|id| id.text() == bind_name)
                    && outcome_binds.iter().any(|(v, pos)| v == bind_name && *pos < ts)
            })
        } else if msg.contains("cannot operate on or wrap an external Outcome") {
            tries.iter().find(|t| {
                let ts: usize = t.text_range().start().into();
                try_stmt_rhs_idents(t)
                    .iter()
                    .any(|id| outcome_vars.contains(id) && outcome_binds.iter().any(|(v, pos)| v == id && *pos < ts))
            })
        } else {
            // `early-return edge would drop unhandled Outcome variable(s): {"x"}`
            let mentioned: Vec<&str> = outcome_binds
                .iter()
                .filter_map(|(v, _)| msg.contains(&format!("\"{v}\"")).then_some(v.as_str()))
                .collect();
            tries.iter().find(|t| {
                let ts: usize = t.text_range().start().into();
                if mentioned.is_empty() {
                    outcome_binds.iter().any(|(_, pos)| *pos < ts)
                } else {
                    mentioned
                        .iter()
                        .any(|mv| outcome_binds.iter().any(|(v, pos)| v == mv && *pos < ts))
                }
            })
        };
        if let Some(n) = matched.or_else(|| tries.first()) {
            let r = n.text_range();
            return (r.start().into(), r.end().into());
        }
    }

    // 3. Undeclared pure fn call -> locate CALL_EXPR calling that name
    if let Some(idx_pos) = msg.find("undeclared pure fn `") {
        let rest = &msg[idx_pos + "undeclared pure fn `".len()..];
        if let Some(fn_name) = rest.split('`').next()
            && let Some(n) = find_node_matching(root, |node| {
                node.kind() == SyntaxKind::CALL_EXPR
                    && first_token(node, SyntaxKind::IDENT).is_some_and(|t| t.text() == fn_name)
            })
        {
            let r = n.text_range();
            return (r.start().into(), r.end().into());
        }
    }

    // 4. Match / Outcome errors -> locate the ACTUAL offending MATCH_EXPR (P1-02!)
    if msg.contains("Non-exhaustive Outcome match")
        || msg.contains("Wildcard/Var arm precedes complete 3-way Outcome match")
    {
        let outcome_vars = collect_outcome_binding_names(root, ext_write_effects);
        let want_catchall = msg.contains("Wildcard/Var arm precedes");
        let matches = collect_nodes(root, SyntaxKind::MATCH_EXPR);
        // Prefer an unused broken match matching the exact defect; fallback to any broken match.
        for pass in 0..2 {
            for m in &matches {
                let start: usize = m.text_range().start().into();
                if pass == 0 && used_match_starts.contains(&start) {
                    continue;
                }
                if is_match_broken_for_outcome(m, &outcome_vars, want_catchall) {
                    if !want_catchall {
                        used_match_starts.insert(start);
                    }
                    let r = m.text_range();
                    return (r.start().into(), r.end().into());
                }
            }
        }
    }

    if msg.contains("Match expression must have at least one arm")
        && let Some(n) = find_node_matching(root, |node| {
            node.kind() == SyntaxKind::MATCH_EXPR
                && !node.children().any(|c| c.kind() == SyntaxKind::MATCH_ARM)
        })
    {
        let r = n.text_range();
        return (r.start().into(), r.end().into());
    }

    // 5. Variable shadowing error -> locate the offending `let <name> =` AFTER the perform binding (P1-02)
    if let Some(rest) = msg.strip_prefix("Variable `")
        && let Some(var_name) = rest.split('`').next()
    {
        let outcome_binds = collect_outcome_binding_positions(root, ext_write_effects);
        let lets = collect_nodes(root, SyntaxKind::LET_STMT);
        if let Some(n) = lets
            .iter()
            .find(|node| {
                let ns: usize = node.text_range().start().into();
                first_token(node, SyntaxKind::IDENT).is_some_and(|t| t.text() == var_name)
                    && outcome_binds.iter().any(|(v, pos)| v == var_name && *pos < ns)
            })
            .or_else(|| {
                lets.iter().find(|node| {
                    first_token(node, SyntaxKind::IDENT).is_some_and(|t| t.text() == var_name)
                })
            })
        {
            let r = n.text_range();
            return (r.start().into(), r.end().into());
        }
    }

    // 6. Unhandled Outcome dropped at Return -> lexically-scoped CST Outcome tracker distinguishes
    //    reused binding names across discharged/nested branches (closes P1-02!).
    if msg.contains("Unhandled external Outcome") {
        let unhandled_returns = collect_unhandled_outcome_returns(root, ext_write_effects);
        for (vars, rnode) in &unhandled_returns {
            let rstart: usize = rnode.text_range().start().into();
            if used_return_starts.contains(&rstart) {
                continue;
            }
            let vars_match = vars.iter().all(|v| msg.contains(&format!("\"{v}\"")));
            if vars_match {
                used_return_starts.insert(rstart);
                let r = rnode.text_range();
                return (r.start().into(), r.end().into());
            }
        }
        if let Some((_, rnode)) = unhandled_returns.first() {
            let r = rnode.text_range();
            return (r.start().into(), r.end().into());
        }
        if let Some(n) = find_node(root, SyntaxKind::RETURN_STMT) {
            let r = n.text_range();
            return (r.start().into(), r.end().into());
        }
    }

    // 7. Fallback: workflow header or start of file
    if let Some(wf) = find_node(root, SyntaxKind::WORKFLOW_DECL)
        && let Some(tok) = first_non_trivia_token(&wf)
    {
        return (tok.text_range().start().into(), tok.text_range().end().into());
    }
    (0, root.text_range().end().min(TextSize::from(1)).into())
}

fn token_at_byte_offset(root: &SyntaxNode, offset: usize) -> Option<SyntaxToken> {
    let ts = TextSize::try_from(offset).ok()?;
    match root.token_at_offset(ts) {
        TokenAtOffset::None => None,
        TokenAtOffset::Single(t) => Some(t),
        TokenAtOffset::Between(left, right) => {
            if !right.kind().is_trivia() {
                Some(right)
            } else {
                Some(left)
            }
        }
    }
}

fn first_token(node: &SyntaxNode, kind: SyntaxKind) -> Option<SyntaxToken> {
    node.children_with_tokens()
        .filter_map(|e| e.into_token())
        .find(|t| t.kind() == kind)
}

fn first_non_trivia_token(node: &SyntaxNode) -> Option<SyntaxToken> {
    node.children_with_tokens()
        .filter_map(|e| e.into_token())
        .find(|t| !t.kind().is_trivia())
}

fn collect_nodes(root: &SyntaxNode, kind: SyntaxKind) -> Vec<SyntaxNode> {
    let mut out = Vec::new();
    let mut stack = vec![root.clone()];
    while let Some(n) = stack.pop() {
        if n.kind() == kind {
            out.push(n.clone());
        }
        let mut kids: Vec<_> = n.children().collect();
        kids.reverse();
        stack.extend(kids);
    }
    out
}

fn find_node(root: &SyntaxNode, kind: SyntaxKind) -> Option<SyntaxNode> {
    find_node_matching(root, |n| n.kind() == kind)
}

fn find_node_matching<F: Fn(&SyntaxNode) -> bool>(root: &SyntaxNode, pred: F) -> Option<SyntaxNode> {
    let mut stack = vec![root.clone()];
    while let Some(n) = stack.pop() {
        if pred(&n) {
            return Some(n);
        }
        let mut kids: Vec<_> = n.children().collect();
        kids.reverse();
        stack.extend(kids);
    }
    None
}

fn find_token<F: Fn(&SyntaxToken) -> bool>(root: &SyntaxNode, pred: F) -> Option<SyntaxToken> {
    let mut stack = vec![root.clone()];
    while let Some(n) = stack.pop() {
        let mut child_nodes = Vec::new();
        for el in n.children_with_tokens() {
            match el {
                rowan::NodeOrToken::Token(t) if pred(&t) => return Some(t),
                rowan::NodeOrToken::Node(c) => child_nodes.push(c),
                _ => {}
            }
        }
        child_nodes.reverse();
        stack.extend(child_nodes);
    }
    None
}

fn node_range(idx: &Utf16LineIndex, src: &str, node: &SyntaxNode) -> Range {
    let r = node.text_range();
    idx.range_from_bytes(src, r.start().into(), r.end().into())
}

fn token_range(idx: &Utf16LineIndex, src: &str, tok: &SyntaxToken) -> Range {
    let r = tok.text_range();
    idx.range_from_bytes(src, r.start().into(), r.end().into())
}

fn collect_unhandled_outcome_returns(
    root: &SyntaxNode,
    ext_write_effects: &BTreeSet<String>,
) -> Vec<(BTreeSet<String>, SyntaxNode)> {
    let mut out = Vec::new();
    let mut next_oid = 0usize;
    for child in root.children() {
        if matches!(
            child.kind(),
            SyntaxKind::WORKFLOW_DECL | SyntaxKind::HANDLER_DECL
        ) && let Some(blk) = child.children().find(|c| c.kind() == SyntaxKind::BLOCK)
        {
            let mut var_to_id: BTreeMap<String, usize> = BTreeMap::new();
            let mut live_ids: BTreeSet<usize> = BTreeSet::new();
            walk_cst_outcome_returns(
                &blk,
                ext_write_effects,
                &mut var_to_id,
                &mut live_ids,
                &mut next_oid,
                &mut out,
            );
        }
    }
    out
}

fn walk_cst_outcome_returns(
    node: &SyntaxNode,
    ext_write_effects: &BTreeSet<String>,
    var_to_id: &mut BTreeMap<String, usize>,
    live_ids: &mut BTreeSet<usize>,
    next_oid: &mut usize,
    out: &mut Vec<(BTreeSet<String>, SyntaxNode)>,
) {
    match node.kind() {
        SyntaxKind::BLOCK => {
            let mut cur_vars = var_to_id.clone();
            let mut cur_live = live_ids.clone();
            for child in node.children() {
                walk_cst_outcome_returns(
                    &child,
                    ext_write_effects,
                    &mut cur_vars,
                    &mut cur_live,
                    next_oid,
                    out,
                );
            }
        }
        SyntaxKind::PERFORM_STMT => {
            if let Some(st) = first_token(node, SyntaxKind::STRING)
                && let Ok(eff) = decode_string_literal(st.text())
                && ext_write_effects.contains(&eff)
            {
                let mut saw_arrow = false;
                for el in node.children_with_tokens() {
                    if let rowan::NodeOrToken::Token(t) = el {
                        if t.kind() == SyntaxKind::ARROW {
                            saw_arrow = true;
                        } else if saw_arrow && t.kind() == SyntaxKind::IDENT {
                            let oid = *next_oid;
                            *next_oid += 1;
                            live_ids.insert(oid);
                            var_to_id.insert(t.text().to_string(), oid);
                            break;
                        }
                    }
                }
            }
        }
        SyntaxKind::LET_STMT => {
            if let Some(name_tok) = first_token(node, SyntaxKind::IDENT) {
                let name = name_tok.text().to_string();
                let rhs = try_stmt_rhs_idents(node);
                if rhs.len() == 1
                    && let Some(&oid) = var_to_id.get(&rhs[0])
                    && !var_to_id.contains_key(&name)
                {
                    var_to_id.insert(name, oid);
                }
            }
        }
        SyntaxKind::IF_EXPR => {
            for child in node.children() {
                if child.kind() == SyntaxKind::BLOCK || child.kind() == SyntaxKind::IF_EXPR {
                    let mut bv = var_to_id.clone();
                    let mut bl = live_ids.clone();
                    walk_cst_outcome_returns(
                        &child,
                        ext_write_effects,
                        &mut bv,
                        &mut bl,
                        next_oid,
                        out,
                    );
                }
            }
        }
        SyntaxKind::RACE_STMT => {
            for child in node.children() {
                if child.kind() == SyntaxKind::BLOCK {
                    let mut bv = var_to_id.clone();
                    let mut bl = live_ids.clone();
                    walk_cst_outcome_returns(
                        &child,
                        ext_write_effects,
                        &mut bv,
                        &mut bl,
                        next_oid,
                        out,
                    );
                }
            }
        }
        SyntaxKind::MATCH_EXPR => {
            let mut has_c = false;
            let mut has_f = false;
            let mut has_u = false;
            let mut catchall_before = false;
            let scr_oid = match_scrutinee_ident(node).and_then(|v| var_to_id.get(&v).copied());
            let mut touches = scr_oid.is_some();
            for arm in node.children().filter(|c| c.kind() == SyntaxKind::MATCH_ARM) {
                match classify_match_arm(&arm) {
                    ArmKind::Committed => {
                        touches = true;
                        has_c = true;
                    }
                    ArmKind::Failed => {
                        touches = true;
                        has_f = true;
                    }
                    ArmKind::Unknown => {
                        touches = true;
                        has_u = true;
                    }
                    ArmKind::Catchall if touches && !(has_c && has_f && has_u) => {
                        catchall_before = true;
                    }
                    _ => {}
                }
            }
            let mut arm_vars = var_to_id.clone();
            let mut arm_live = live_ids.clone();
            if let Some(oid) = scr_oid
                && has_c
                && has_f
                && has_u
                && !catchall_before
            {
                arm_live.remove(&oid);
                arm_vars.retain(|_, id| *id != oid);
            }
            for arm in node.children().filter(|c| c.kind() == SyntaxKind::MATCH_ARM) {
                let mut av = arm_vars.clone();
                let mut al = arm_live.clone();
                for child in arm.children() {
                    if child.kind() != SyntaxKind::PAT {
                        walk_cst_outcome_returns(
                            &child,
                            ext_write_effects,
                            &mut av,
                            &mut al,
                            next_oid,
                            out,
                        );
                    }
                }
            }
        }
        SyntaxKind::RETURN_STMT if !live_ids.is_empty() => {
            let vars: BTreeSet<String> = var_to_id.keys().cloned().collect();
            out.push((vars, node.clone()));
        }
        _ => {}
    }
}

/// Half-open range overlap with explicit cursor (empty-range) handling (P2-02).
fn ranges_overlap(a: Range, b: Range) -> bool {
    let a_empty = a.start == a.end;
    let b_empty = b.start == b.end;
    match (a_empty, b_empty) {
        (true, true) => a.start == b.start,
        (true, false) => b.start <= a.start && a.start <= b.end,
        (false, true) => a.start <= b.start && b.start <= a.end,
        (false, false) => a.start < b.end && b.start < a.end,
    }
}
