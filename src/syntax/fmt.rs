//! Canonical deterministic formatter (`mneme fmt`) operating over the lossless `rowan 0.17` CST.
//! Preserves 100% of comments across every CST construct, enforces a built-in comment-sequence
//! post-condition invariant, and guarantees strict idempotence (`fmt(fmt(s)) == fmt(s)`).

use crate::syntax::kinds::{SyntaxKind, SyntaxNode, SyntaxToken};
use crate::syntax::lower::lower_source_file;
use crate::syntax::parser::{MAX_PARSE_DEPTH, SyntaxDiagnostic, parse};
use rowan::NodeOrToken;

const MAX_FMT_DEPTH: usize = MAX_PARSE_DEPTH + 16;

pub fn format_mneme(src: &str) -> Result<String, Vec<SyntaxDiagnostic>> {
    let parsed = parse(src);
    if !parsed.errors.is_empty() {
        return Err(parsed.errors);
    }
    let orig_comments = collect_comments(&parsed.root);
    let mut w = FmtWriter {
        out: String::with_capacity(src.len() + 64),
        at_line_start: true,
    };
    fmt_source_file(&parsed.root, &mut w);

    // Hard post-condition invariant (closes P1-01!):
    // Re-parse formatted output and verify zero parse errors AND identical ordered comment sequence.
    let reparsed = parse(&w.out);
    if !reparsed.errors.is_empty() {
        return Err(vec![SyntaxDiagnostic {
            phase: "fmt".to_string(),
            message: format!(
                "formatter internal invariant violated: formatted output failed to re-parse ({} error(s))",
                reparsed.errors.len()
            ),
            start: 0,
            end: 0,
            line: 1,
            col: 1,
        }]);
    }
    let new_comments = collect_comments(&reparsed.root);
    if new_comments != orig_comments {
        return Err(vec![SyntaxDiagnostic {
            phase: "fmt".to_string(),
            message: format!(
                "formatter internal invariant violated: comment sequence changed ({} -> {})",
                orig_comments.len(),
                new_comments.len()
            ),
            start: 0,
            end: 0,
            line: 1,
            col: 1,
        }]);
    }
    // Hard semantic preservation post-condition: if the source lowers cleanly, formatted output MUST
    // lower to the exact same semantic Program content_hash! (Makes silent AST corruption impossible!)
    if let Ok(orig_prog) = lower_source_file(src, &parsed.root) {
        match lower_source_file(&w.out, &reparsed.root) {
            Ok(fmt_prog) if fmt_prog.content_hash() == orig_prog.content_hash() => {}
            Ok(_) => {
                return Err(vec![SyntaxDiagnostic {
                    phase: "fmt".to_string(),
                    message:
                        "formatter internal invariant violated: semantic Program content_hash diverged"
                            .to_string(),
                    start: 0,
                    end: 0,
                    line: 1,
                    col: 1,
                }]);
            }
            Err(errs) => {
                return Err(vec![SyntaxDiagnostic {
                    phase: "fmt".to_string(),
                    message: format!(
                        "formatter internal invariant violated: formatted output failed lowering ({} error(s))",
                        errs.len()
                    ),
                    start: 0,
                    end: 0,
                    line: 1,
                    col: 1,
                }]);
            }
        }
    }

    Ok(w.out)
}

/// Extract the exact ordered sequence of all `COMMENT` tokens (right-trimmed) in a CST.
pub fn collect_comments(root: &SyntaxNode) -> Vec<String> {
    let mut out = Vec::new();
    let mut stack: Vec<NodeOrToken<SyntaxNode, SyntaxToken>> =
        root.children_with_tokens().collect();
    stack.reverse();
    while let Some(el) = stack.pop() {
        match el {
            NodeOrToken::Token(tok) if tok.kind() == SyntaxKind::COMMENT => {
                out.push(tok.text().trim_end().to_string());
            }
            NodeOrToken::Node(node) => {
                let mut kids: Vec<_> = node.children_with_tokens().collect();
                kids.reverse();
                stack.extend(kids);
            }
            _ => {}
        }
    }
    out
}

fn has_comments(node: &SyntaxNode) -> bool {
    let mut stack: Vec<NodeOrToken<SyntaxNode, SyntaxToken>> =
        node.children_with_tokens().collect();
    while let Some(el) = stack.pop() {
        match el {
            NodeOrToken::Token(tok) if tok.kind() == SyntaxKind::COMMENT => return true,
            NodeOrToken::Node(n) => stack.extend(n.children_with_tokens()),
            _ => {}
        }
    }
    false
}

struct FmtWriter {
    out: String,
    at_line_start: bool,
}

impl FmtWriter {
    fn write_indent(&mut self, level: usize) {
        for _ in 0..level {
            self.out.push_str("    ");
        }
    }

    fn write(&mut self, level: usize, s: &str) {
        if s.is_empty() {
            return;
        }
        if self.at_line_start {
            self.write_indent(level);
            self.at_line_start = false;
        }
        self.out.push_str(s);
    }

    fn space(&mut self) {
        if !self.at_line_start && !self.out.ends_with(' ') {
            self.out.push(' ');
        }
    }

    fn newline(&mut self) {
        while self.out.ends_with(' ') {
            self.out.pop();
        }
        self.out.push('\n');
        self.at_line_start = true;
    }

    fn blank_line(&mut self) {
        if !self.at_line_start {
            self.newline();
        }
        if !self.out.is_empty() && !self.out.ends_with("\n\n") {
            self.out.push('\n');
        }
    }

    fn write_comment(&mut self, level: usize, raw: &str, trailing_same_line: bool) {
        let trimmed = raw.trim_end();
        if !self.at_line_start && trailing_same_line {
            self.space();
            self.out.push_str(trimmed);
            self.newline();
        } else {
            if !self.at_line_start {
                self.newline();
            }
            self.write(level, trimmed);
            self.newline();
        }
    }
}

fn ws_has_newline(text: &str) -> bool {
    text.contains('\n') || text.contains('\r')
}

fn fmt_source_file(root: &SyntaxNode, w: &mut FmtWriter) {
    let mut prev_was_block_decl = false;
    let mut prev_was_header = false;
    let mut saw_nl_since_item = true;

    for el in root.children_with_tokens() {
        match el {
            NodeOrToken::Token(tok) if tok.kind() == SyntaxKind::WHITESPACE => {
                if ws_has_newline(tok.text()) {
                    saw_nl_since_item = true;
                }
            }
            NodeOrToken::Token(tok) if tok.kind() == SyntaxKind::COMMENT => {
                if !saw_nl_since_item && !w.at_line_start {
                    w.write_comment(0, tok.text(), true);
                } else {
                    if prev_was_block_decl {
                        w.blank_line();
                    }
                    w.write_comment(0, tok.text(), false);
                    prev_was_block_decl = false;
                }
                saw_nl_since_item = true;
            }
            NodeOrToken::Node(node) => {
                let is_header = matches!(
                    node.kind(),
                    SyntaxKind::HEADER_ITEM | SyntaxKind::RETAIN_DECL
                );
                let is_block_decl = !is_header;
                if !w.at_line_start {
                    w.newline();
                }
                if !w.out.is_empty() && (prev_was_block_decl || (is_block_decl && prev_was_header))
                {
                    w.blank_line();
                }
                fmt_node(&node, w, 0, 0);
                prev_was_block_decl = is_block_decl;
                prev_was_header = is_header;
                saw_nl_since_item = false;
            }
            _ => {}
        }
    }
    if !w.at_line_start {
        w.newline();
    }
}

fn fmt_node(node: &SyntaxNode, w: &mut FmtWriter, level: usize, depth: usize) {
    if depth > MAX_FMT_DEPTH {
        w.write(level, node.text().to_string().trim());
        return;
    }
    match node.kind() {
        SyntaxKind::EFFECT_DECL => fmt_braced_decl(node, w, level, depth, true),
        SyntaxKind::VOW_DECL => fmt_braced_decl(node, w, level, depth, false),
        SyntaxKind::PURE_FN_DECL => fmt_pure_fn_decl(node, w, level, depth),
        SyntaxKind::BLOCK => fmt_block(node, w, level, depth),
        SyntaxKind::MATCH_EXPR => fmt_match_expr(node, w, level, depth),
        SyntaxKind::RECORD_EXPR => fmt_delimited_list(node, w, level, depth, "{", "}", true),
        SyntaxKind::LIST_EXPR => fmt_delimited_list(node, w, level, depth, "[", "]", false),
        SyntaxKind::PARAM_LIST | SyntaxKind::ARG_LIST => {
            fmt_delimited_list(node, w, level, depth, "(", ")", false)
        }
        SyntaxKind::WORKFLOW_DECL | SyntaxKind::HANDLER_DECL => {
            fmt_inline_node(node, w, level, depth)
        }
        _ => fmt_inline_node(node, w, level, depth),
    }
}

/// Format `effect "x" external_write { ... }` or `frozen_vow "v" { ... }` preserving ALL comments
/// both in the header and inside the `{ ... }` body.
fn fmt_braced_decl(
    node: &SyntaxNode,
    w: &mut FmtWriter,
    level: usize,
    depth: usize,
    comma_items: bool,
) {
    let mut in_body = false;
    let mut saw_nl = true;
    let mut prev_tok: Option<SyntaxKind> = None;

    for el in node.children_with_tokens() {
        match el {
            NodeOrToken::Token(tok) if tok.kind() == SyntaxKind::WHITESPACE => {
                if ws_has_newline(tok.text()) {
                    saw_nl = true;
                }
            }
            NodeOrToken::Token(tok) if tok.kind() == SyntaxKind::COMMENT => {
                w.write_comment(level + 1, tok.text(), !saw_nl && !w.at_line_start);
                saw_nl = true;
                prev_tok = None;
            }
            NodeOrToken::Token(tok) if tok.kind() == SyntaxKind::L_BRACE => {
                if prev_tok.is_some() {
                    w.space();
                }
                w.write(level, "{");
                w.newline();
                in_body = true;
                saw_nl = true;
                prev_tok = None;
            }
            NodeOrToken::Token(tok) if tok.kind() == SyntaxKind::R_BRACE => {
                if !w.at_line_start {
                    w.newline();
                }
                w.write(level, "}");
                in_body = false;
                saw_nl = false;
                prev_tok = Some(SyntaxKind::R_BRACE);
            }
            NodeOrToken::Token(tok) if in_body && matches!(tok.kind(), SyntaxKind::COMMA | SyntaxKind::SEMI) => {
                // Canonical comma/semi already emitted right after each item node
                let _ = tok;
            }
            NodeOrToken::Token(tok) => {
                let k = tok.kind();
                if let Some(pk) = prev_tok
                    && needs_space(pk, k, node.kind())
                {
                    w.space();
                }
                let t_lvl = if in_body { level + 1 } else { level };
                w.write(t_lvl, tok.text());
                prev_tok = Some(k);
                saw_nl = false;
            }
            NodeOrToken::Node(child) => {
                if !w.at_line_start {
                    w.newline();
                }
                fmt_node(&child, w, level + 1, depth + 1);
                if comma_items {
                    w.write(level + 1, ",");
                }
                saw_nl = false;
                prev_tok = None;
            }
        }
    }
}

fn fmt_pure_fn_decl(node: &SyntaxNode, w: &mut FmtWriter, level: usize, depth: usize) {
    let mut in_body = false;
    let mut saw_nl = true;
    let mut prev_tok: Option<SyntaxKind> = None;

    for el in node.children_with_tokens() {
        match el {
            NodeOrToken::Token(tok) if tok.kind() == SyntaxKind::WHITESPACE => {
                if ws_has_newline(tok.text()) {
                    saw_nl = true;
                }
            }
            NodeOrToken::Token(tok) if tok.kind() == SyntaxKind::COMMENT => {
                w.write_comment(level + 1, tok.text(), !saw_nl && !w.at_line_start);
                saw_nl = true;
                prev_tok = None;
            }
            NodeOrToken::Token(tok) if tok.kind() == SyntaxKind::L_BRACE => {
                w.space();
                w.write(level, "{");
                w.newline();
                in_body = true;
                saw_nl = true;
                prev_tok = None;
            }
            NodeOrToken::Token(tok) if tok.kind() == SyntaxKind::R_BRACE => {
                if !w.at_line_start {
                    w.newline();
                }
                w.write(level, "}");
                in_body = false;
                saw_nl = false;
                prev_tok = Some(SyntaxKind::R_BRACE);
            }
            NodeOrToken::Token(tok) => {
                let k = tok.kind();
                if let Some(pk) = prev_tok
                    && needs_space(pk, k, SyntaxKind::PURE_FN_DECL)
                {
                    w.space();
                }
                w.write(if in_body { level + 1 } else { level }, tok.text());
                prev_tok = Some(k);
                saw_nl = false;
            }
            NodeOrToken::Node(child) => {
                if child.kind() == SyntaxKind::PARAM_LIST {
                    fmt_node(&child, w, level, depth + 1);
                    prev_tok = Some(SyntaxKind::R_PAREN);
                    saw_nl = false;
                } else {
                    if !w.at_line_start {
                        w.newline();
                    }
                    fmt_node(&child, w, level + 1, depth + 1);
                    prev_tok = None;
                    saw_nl = false;
                }
            }
        }
    }
}

fn fmt_block(block: &SyntaxNode, w: &mut FmtWriter, level: usize, depth: usize) {
    let mut saw_nl = true;
    let mut inside = false;
    for el in block.children_with_tokens() {
        match el {
            NodeOrToken::Token(tok) if tok.kind() == SyntaxKind::WHITESPACE => {
                if ws_has_newline(tok.text()) {
                    saw_nl = true;
                }
            }
            NodeOrToken::Token(tok) if tok.kind() == SyntaxKind::L_BRACE => {
                w.write(level, "{");
                w.newline();
                inside = true;
                saw_nl = true;
            }
            NodeOrToken::Token(tok) if tok.kind() == SyntaxKind::R_BRACE => {
                if !w.at_line_start {
                    w.newline();
                }
                w.write(level, "}");
                inside = false;
                saw_nl = false;
            }
            NodeOrToken::Token(tok) if tok.kind() == SyntaxKind::COMMENT => {
                let c_lvl = if inside { level + 1 } else { level };
                w.write_comment(c_lvl, tok.text(), !saw_nl && !w.at_line_start);
                saw_nl = true;
            }
            NodeOrToken::Node(stmt) => {
                if !w.at_line_start {
                    w.newline();
                }
                fmt_node(&stmt, w, level + 1, depth + 1);
                saw_nl = false;
            }
            _ => {}
        }
    }
}

fn fmt_match_expr(node: &SyntaxNode, w: &mut FmtWriter, level: usize, depth: usize) {
    let mut in_arms = false;
    let mut saw_nl = true;
    let mut prev_tok: Option<SyntaxKind> = None;

    for el in node.children_with_tokens() {
        match el {
            NodeOrToken::Token(tok) if tok.kind() == SyntaxKind::WHITESPACE => {
                if ws_has_newline(tok.text()) {
                    saw_nl = true;
                }
            }
            NodeOrToken::Token(tok) if tok.kind() == SyntaxKind::COMMENT => {
                w.write_comment(level + 1, tok.text(), !saw_nl && !w.at_line_start);
                saw_nl = true;
                prev_tok = None;
            }
            NodeOrToken::Token(tok) if tok.kind() == SyntaxKind::L_BRACE => {
                w.space();
                w.write(level, "{");
                w.newline();
                in_arms = true;
                saw_nl = true;
                prev_tok = None;
            }
            NodeOrToken::Token(tok) if tok.kind() == SyntaxKind::R_BRACE => {
                if !w.at_line_start {
                    w.newline();
                }
                w.write(level, "}");
                in_arms = false;
                saw_nl = false;
                prev_tok = Some(SyntaxKind::R_BRACE);
            }
            NodeOrToken::Token(tok) => {
                let k = tok.kind();
                if let Some(pk) = prev_tok
                    && needs_space(pk, k, SyntaxKind::MATCH_EXPR)
                {
                    w.space();
                }
                w.write(if in_arms { level + 1 } else { level }, tok.text());
                prev_tok = Some(k);
                saw_nl = false;
            }
            NodeOrToken::Node(child) => {
                if child.kind() == SyntaxKind::MATCH_ARM {
                    if !w.at_line_start {
                        w.newline();
                    }
                    fmt_node(&child, w, level + 1, depth + 1);
                    saw_nl = false;
                    prev_tok = None;
                } else {
                    if prev_tok.is_some() {
                        w.space();
                    }
                    fmt_node(&child, w, level, depth + 1);
                    prev_tok = Some(SyntaxKind::IDENT);
                    saw_nl = false;
                }
            }
        }
    }
}

/// Format `{ ... }`, `[ ... ]`, or `( ... )`:
/// - Compact single-line when the subtree contains NO comments.
/// - Clean multi-line preserving every leading/inline/trailing comment when comments are present!
fn fmt_delimited_list(
    node: &SyntaxNode,
    w: &mut FmtWriter,
    level: usize,
    depth: usize,
    open: &str,
    close: &str,
    pad_spaces: bool,
) {
    let multiline = has_comments(node);
    if !multiline {
        let mut items: Vec<NodeOrToken<SyntaxNode, SyntaxToken>> = Vec::new();
        for el in node.children_with_tokens() {
            match &el {
                NodeOrToken::Token(t)
                    if matches!(
                        t.kind(),
                        SyntaxKind::WHITESPACE
                            | SyntaxKind::L_BRACE
                            | SyntaxKind::R_BRACE
                            | SyntaxKind::L_BRACKET
                            | SyntaxKind::R_BRACKET
                            | SyntaxKind::L_PAREN
                            | SyntaxKind::R_PAREN
                            | SyntaxKind::COMMA
                    ) => {}
                _ => items.push(el),
            }
        }
        if items.is_empty() {
            w.write(level, open);
            w.write(level, close);
            return;
        }
        w.write(level, open);
        if pad_spaces {
            w.space();
        }
        for (i, item) in items.iter().enumerate() {
            if i > 0 {
                w.write(level, ", ");
            }
            match item {
                NodeOrToken::Node(n) => fmt_node(n, w, level, depth + 1),
                NodeOrToken::Token(t) => w.write(level, t.text()),
            }
        }
        if pad_spaces {
            w.space();
        }
        w.write(level, close);
        return;
    }

    // Multi-line comment-preserving mode
    let mut saw_nl = true;
    let mut in_items = false;

    for el in node.children_with_tokens() {
        match el {
            NodeOrToken::Token(tok) if tok.kind() == SyntaxKind::WHITESPACE => {
                if ws_has_newline(tok.text()) {
                    saw_nl = true;
                }
            }
            NodeOrToken::Token(tok)
                if matches!(
                    tok.kind(),
                    SyntaxKind::L_BRACE | SyntaxKind::L_BRACKET | SyntaxKind::L_PAREN
                ) =>
            {
                w.write(level, open);
                w.newline();
                in_items = true;
                saw_nl = true;
            }
            NodeOrToken::Token(tok)
                if matches!(
                    tok.kind(),
                    SyntaxKind::R_BRACE | SyntaxKind::R_BRACKET | SyntaxKind::R_PAREN
                ) =>
            {
                if !w.at_line_start {
                    w.newline();
                }
                w.write(level, close);
                in_items = false;
                saw_nl = false;
            }
            NodeOrToken::Token(tok) if tok.kind() == SyntaxKind::COMMA => {
                // ALWAYS emit the comma token — even if preceded by a comment! (Closes `[1 // C\n, -2]`!)
                w.write(level + 1, ",");
                saw_nl = false;
            }
            NodeOrToken::Token(tok) if tok.kind() == SyntaxKind::COMMENT => {
                let c_lvl = if in_items { level + 1 } else { level };
                w.write_comment(c_lvl, tok.text(), !saw_nl && !w.at_line_start);
                saw_nl = true;
            }
            NodeOrToken::Token(tok) => {
                if !w.at_line_start {
                    w.newline();
                }
                w.write(level + 1, tok.text());
                saw_nl = false;
            }
            NodeOrToken::Node(child) => {
                if !w.at_line_start {
                    w.newline();
                }
                fmt_node(&child, w, level + 1, depth + 1);
                saw_nl = false;
            }
        }
    }
}

/// Unified trivia-aware formatter for all inline nodes (statements, expressions, headers, fields,
/// vow rules, match arms, patterns). Walks `children_with_tokens()` in exact CST order so ZERO
/// comments can ever be lost!
fn fmt_inline_node(node: &SyntaxNode, w: &mut FmtWriter, level: usize, depth: usize) {
    let parent_kind = node.kind();
    let mut prev: Option<SyntaxKind> = None;
    let mut saw_nl = false;
    let mut first_emitted = false;

    for el in node.children_with_tokens() {
        match el {
            NodeOrToken::Token(tok) if tok.kind() == SyntaxKind::WHITESPACE => {
                if ws_has_newline(tok.text()) {
                    saw_nl = true;
                }
            }
            NodeOrToken::Token(tok) if tok.kind() == SyntaxKind::COMMENT => {
                let cont_level = if first_emitted { level + 1 } else { level };
                w.write_comment(cont_level, tok.text(), !saw_nl && !w.at_line_start);
                saw_nl = true;
                prev = None;
            }
            NodeOrToken::Token(tok) => {
                let k = tok.kind();
                // Omit optional trailing comma after a match arm body (canonical style)
                if parent_kind == SyntaxKind::MATCH_ARM && k == SyntaxKind::COMMA {
                    continue;
                }
                let emit_lvl = if first_emitted && w.at_line_start {
                    level + 1
                } else {
                    level
                };
                if let Some(pk) = prev
                    && needs_space(pk, k, parent_kind)
                {
                    w.space();
                }
                w.write(emit_lvl, tok.text());
                prev = Some(k);
                saw_nl = false;
                first_emitted = true;
            }
            NodeOrToken::Node(child) => {
                let ck = child.kind();
                let emit_lvl = if first_emitted && w.at_line_start {
                    // Blocks on a fresh line keep statement indent; continuation exprs get +1
                    if ck == SyntaxKind::BLOCK {
                        level
                    } else {
                        level + 1
                    }
                } else {
                    level
                };
                if let Some(pk) = prev
                    && needs_space_before_node(pk, ck, parent_kind)
                {
                    w.space();
                }
                fmt_node(&child, w, emit_lvl, depth + 1);
                prev = Some(node_trailing_kind(ck));
                saw_nl = false;
                first_emitted = true;
            }
        }
    }
}

fn node_trailing_kind(kind: SyntaxKind) -> SyntaxKind {
    match kind {
        SyntaxKind::BLOCK | SyntaxKind::RECORD_EXPR | SyntaxKind::MATCH_EXPR => SyntaxKind::R_BRACE,
        SyntaxKind::LIST_EXPR => SyntaxKind::R_BRACKET,
        SyntaxKind::PARAM_LIST | SyntaxKind::ARG_LIST | SyntaxKind::PAREN_EXPR => {
            SyntaxKind::R_PAREN
        }
        _ => SyntaxKind::IDENT,
    }
}

fn needs_space_before_node(
    prev: SyntaxKind,
    next_node: SyntaxKind,
    parent: SyntaxKind,
) -> bool {
    if matches!(next_node, SyntaxKind::PARAM_LIST | SyntaxKind::ARG_LIST) {
        return false;
    }
    if next_node == SyntaxKind::BLOCK {
        return true;
    }
    if matches!(
        prev,
        SyntaxKind::L_PAREN | SyntaxKind::L_BRACKET | SyntaxKind::DOT
    ) {
        return false;
    }
    if parent == SyntaxKind::UNARY_EXPR && matches!(prev, SyntaxKind::BANG | SyntaxKind::MINUS) {
        return false;
    }
    true
}

fn needs_space(prev: SyntaxKind, cur: SyntaxKind, parent: SyntaxKind) -> bool {
    // Punctuation that NEVER takes a leading space
    if matches!(
        cur,
        SyntaxKind::SEMI
            | SyntaxKind::COMMA
            | SyntaxKind::COLON
            | SyntaxKind::R_PAREN
            | SyntaxKind::R_BRACKET
            | SyntaxKind::DOT
    ) {
        return false;
    }
    // Punctuation that NEVER takes a trailing space
    if matches!(
        prev,
        SyntaxKind::L_PAREN | SyntaxKind::L_BRACKET | SyntaxKind::DOT
    ) {
        return false;
    }
    // Opening `(` attaches directly to call/variant/keyword names, EXCEPT after `->` in `race ... -> (w, p)`
    if cur == SyntaxKind::L_PAREN {
        return matches!(
            prev,
            SyntaxKind::ARROW
                | SyntaxKind::FAT_ARROW
                | SyntaxKind::EQ
                | SyntaxKind::COMMA
                | SyntaxKind::COLON
                | SyntaxKind::KW_RETURN
                | SyntaxKind::KW_IF
                | SyntaxKind::KW_MATCH
                | SyntaxKind::PLUS
                | SyntaxKind::MINUS
                | SyntaxKind::EQ_EQ
                | SyntaxKind::BANG_EQ
                | SyntaxKind::GT
                | SyntaxKind::LT
                | SyntaxKind::AMP_AMP
                | SyntaxKind::PIPE_PIPE
        );
    }
    // Unary `-` or `!` attaches directly to operand (including negative literals in PAT)
    if matches!(parent, SyntaxKind::UNARY_EXPR | SyntaxKind::PAT)
        && matches!(prev, SyntaxKind::MINUS | SyntaxKind::BANG)
    {
        return false;
    }
    // `|` in race stmt always gets spaces on both sides
    if cur == SyntaxKind::PIPE || prev == SyntaxKind::PIPE {
        return true;
    }
    true
}
