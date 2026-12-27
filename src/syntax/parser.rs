//! Hand-written Recursive Descent + Pratt Expression Parser producing a lossless `rowan 0.17` CST
//! with structured span diagnostics and error recovery (zero panics on arbitrary malformed input!).

use crate::syntax::kinds::{MnemeLang, SyntaxKind, SyntaxNode};
use crate::syntax::lexer::{Token, decode_string_literal, lex};
use rowan::GreenNodeBuilder;
use schemars::JsonSchema;
use serde::{Deserialize, Serialize};

/// Shared parser nesting & expression-chain depth caps (matching `crate::ir::MAX_IR_DEPTH` & `MAX_PURE_DEPTH`).
/// Guarantees O(1)-bounded CST height & zero stack overflows on arbitrary input (closes P0-01 & P1-03!).
pub const MAX_PARSE_DEPTH: usize = crate::ir::MAX_PURE_DEPTH;
pub const MAX_CORE_PARSE_DEPTH: usize = crate::ir::MAX_IR_DEPTH;

/// Cap collected diagnostics per parse/lower pass to prevent memory blowup on pathological input (closes P1-02!).
pub const MAX_DIAGNOSTICS: usize = 256;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
pub struct SyntaxDiagnostic {
    pub phase: String,
    pub message: String,
    pub start: usize,
    pub end: usize,
    pub line: usize,
    pub col: usize,
}

#[derive(Debug, Clone)]
pub struct ParseOutput {
    pub root: SyntaxNode,
    pub errors: Vec<SyntaxDiagnostic>,
}

/// Precomputed O(N) line-start index providing O(log L) `byte_offset -> (line, col)` lookup,
/// recognizing LF (`\n`), CRLF (`\r\n`), and standalone CR (`\r`) consistently (closes P1-02 & P2-02!).
#[derive(Debug, Clone)]
pub struct LineIndex {
    line_starts: Vec<usize>,
}

impl LineIndex {
    pub fn new(src: &str) -> Self {
        let mut line_starts = vec![0usize];
        let bytes = src.as_bytes();
        let mut i = 0usize;
        while i < bytes.len() {
            match bytes[i] {
                b'\n' => {
                    i += 1;
                    line_starts.push(i);
                }
                b'\r' => {
                    if i + 1 < bytes.len() && bytes[i + 1] == b'\n' {
                        i += 2;
                    } else {
                        i += 1;
                    }
                    line_starts.push(i);
                }
                _ => {
                    i += 1;
                }
            }
        }
        Self { line_starts }
    }

    pub fn line_col(&self, src: &str, offset: usize) -> (usize, usize) {
        let clamped = offset.min(src.len());
        let line_idx = self
            .line_starts
            .partition_point(|&start| start <= clamped)
            .saturating_sub(1);
        let line_start = self.line_starts[line_idx];
        // Snap end to a UTF-8 char boundary safely
        let mut end = clamped;
        while end > line_start && !src.is_char_boundary(end) {
            end -= 1;
        }
        let col = src[line_start..end].chars().count() + 1;
        (line_idx + 1, col)
    }
}

pub fn byte_offset_to_line_col(src: &str, offset: usize) -> (usize, usize) {
    LineIndex::new(src).line_col(src, offset)
}

pub fn parse(src: &str) -> ParseOutput {
    let tokens = lex(src);
    let line_index = LineIndex::new(src);
    let mut p = Parser {
        src,
        line_index,
        tokens,
        pos: 0,
        depth: 0,
        depth_error_emitted: false,
        builder: GreenNodeBuilder::new(),
        errors: Vec::new(),
    };
    p.parse_source_file();
    let green = p.builder.finish();
    ParseOutput {
        root: SyntaxNode::new_root(green),
        errors: p.errors,
    }
}

struct Parser<'a> {
    src: &'a str,
    line_index: LineIndex,
    tokens: Vec<Token<'a>>,
    pos: usize,
    depth: usize,
    depth_error_emitted: bool,
    builder: GreenNodeBuilder<'static>,
    errors: Vec<SyntaxDiagnostic>,
}

impl<'a> Parser<'a> {
    fn skip_trivia(&mut self) {
        while let Some(t) = self.tokens.get(self.pos) {
            if t.kind.is_trivia() {
                self.builder.token(t.kind.into(), t.text);
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    fn peek_non_trivia(&self) -> Option<SyntaxKind> {
        self.peek_nth_non_trivia(0)
    }

    fn peek_nth_non_trivia(&self, n: usize) -> Option<SyntaxKind> {
        let mut seen = 0usize;
        for t in &self.tokens[self.pos..] {
            if !t.kind.is_trivia() {
                if seen == n {
                    return Some(t.kind);
                }
                seen += 1;
            }
        }
        None
    }

    fn current_offset(&self) -> (usize, usize) {
        for t in &self.tokens[self.pos..] {
            if !t.kind.is_trivia() {
                return (t.start, t.end);
            }
        }
        (self.src.len(), self.src.len())
    }

    fn error(&mut self, msg: impl Into<String>) {
        if self.errors.len() >= MAX_DIAGNOSTICS {
            return;
        }
        let (start, end) = self.current_offset();
        let (line, col) = self.line_index.line_col(self.src, start);
        let message = if self.errors.len() + 1 == MAX_DIAGNOSTICS {
            format!(
                "{} (diagnostic cap of {MAX_DIAGNOSTICS} reached; further parse errors suppressed)",
                msg.into()
            )
        } else {
            msg.into()
        };
        self.errors.push(SyntaxDiagnostic {
            phase: "parse".to_string(),
            message,
            start,
            end,
            line,
            col,
        });
    }

    fn enter_core_depth(&mut self) -> bool {
        if self.depth >= MAX_CORE_PARSE_DEPTH {
            if !self.depth_error_emitted {
                self.depth_error_emitted = true;
                self.error(format!(
                    "maximum core nesting depth ({MAX_CORE_PARSE_DEPTH}) exceeded"
                ));
            }
            return false;
        }
        self.depth += 1;
        true
    }

    fn enter_depth(&mut self) -> bool {
        if self.depth >= MAX_PARSE_DEPTH {
            if !self.depth_error_emitted {
                self.depth_error_emitted = true;
                self.error(format!(
                    "maximum nesting depth ({MAX_PARSE_DEPTH}) exceeded"
                ));
            }
            return false;
        }
        self.depth += 1;
        true
    }

    fn bump_one_on_depth_overflow(&mut self) {
        self.skip_trivia();
        if let Some(t) = self.tokens.get(self.pos).copied() {
            self.builder.start_node(SyntaxKind::ERROR.into());
            self.builder.token(t.kind.into(), t.text);
            self.pos += 1;
            self.builder.finish_node();
        }
    }

    fn bump(&mut self) -> Option<SyntaxKind> {
        self.skip_trivia();
        let t = *self.tokens.get(self.pos)?;
        if t.kind == SyntaxKind::ERROR {
            self.error(format!("unexpected token `{}`", t.text));
        } else if t.kind == SyntaxKind::STRING
            && let Err(msg) = decode_string_literal(t.text)
        {
            self.error(msg);
        }
        self.builder.token(t.kind.into(), t.text);
        self.pos += 1;
        Some(t.kind)
    }

    fn at(&self, kind: SyntaxKind) -> bool {
        self.peek_non_trivia() == Some(kind)
    }

    fn eat(&mut self, kind: SyntaxKind) -> bool {
        if self.at(kind) {
            self.bump();
            true
        } else {
            false
        }
    }

    fn expect(&mut self, kind: SyntaxKind, what: &str) -> bool {
        if self.eat(kind) {
            true
        } else {
            self.error(format!("expected {what}"));
            false
        }
    }

    fn bump_error_token(&mut self, msg: impl Into<String>) {
        self.error(msg);
        self.skip_trivia();
        if let Some(t) = self.tokens.get(self.pos).copied() {
            self.builder.start_node(SyntaxKind::ERROR.into());
            self.builder.token(t.kind.into(), t.text);
            self.pos += 1;
            self.builder.finish_node();
        }
    }

    fn parse_source_file(&mut self) {
        self.builder.start_node(SyntaxKind::SOURCE_FILE.into());
        while let Some(k) = self.peek_non_trivia() {
            match k {
                SyntaxKind::KW_ARTIFACT | SyntaxKind::KW_SEMANTICS | SyntaxKind::KW_FUEL => {
                    self.parse_header_item();
                }
                SyntaxKind::KW_EFFECT => self.parse_effect_decl(),
                SyntaxKind::KW_RETAIN_QUERIES
                | SyntaxKind::KW_RETAIN_EVIDENCE
                | SyntaxKind::KW_RETAIN_AGGREGATE => self.parse_retain_decl(),
                SyntaxKind::KW_PURE => self.parse_pure_fn_decl(),
                SyntaxKind::KW_WORKFLOW => self.parse_workflow_decl(),
                SyntaxKind::KW_ON_LATE_EVENT | SyntaxKind::KW_ON_UNKNOWN_RECOVERY => {
                    self.parse_handler_decl();
                }
                SyntaxKind::KW_FROZEN_VOW => self.parse_vow_decl(),
                _ => {
                    self.bump_error_token(format!("unexpected top-level token `{k:?}`"));
                }
            }
        }
        self.skip_trivia();
        self.builder.finish_node();
    }

    fn parse_header_item(&mut self) {
        self.skip_trivia();
        self.builder.start_node(SyntaxKind::HEADER_ITEM.into());
        let kw = self.bump();
        match kw {
            Some(SyntaxKind::KW_ARTIFACT) => {
                self.expect(SyntaxKind::STRING, "artifact string literal");
            }
            Some(SyntaxKind::KW_SEMANTICS | SyntaxKind::KW_FUEL) => {
                self.expect(SyntaxKind::INT, "integer literal");
            }
            _ => {}
        }
        self.expect(SyntaxKind::SEMI, "`;`");
        self.builder.finish_node();
    }

    fn parse_effect_decl(&mut self) {
        self.skip_trivia();
        self.builder.start_node(SyntaxKind::EFFECT_DECL.into());
        self.bump(); // `effect`
        self.expect(SyntaxKind::STRING, "effect name string literal");
        if !self.eat(SyntaxKind::KW_READ_ONLY) && !self.eat(SyntaxKind::KW_EXTERNAL_WRITE) {
            self.error("expected `read_only` or `external_write`");
        }
        if self.expect(SyntaxKind::L_BRACE, "`{`") {
            while let Some(k) = self.peek_non_trivia() {
                if k == SyntaxKind::R_BRACE {
                    break;
                }
                self.parse_effect_field();
                let _ = self.eat(SyntaxKind::COMMA) || self.eat(SyntaxKind::SEMI);
            }
            self.expect(SyntaxKind::R_BRACE, "`}`");
        }
        self.builder.finish_node();
    }

    fn parse_effect_field(&mut self) {
        self.skip_trivia();
        self.builder.start_node(SyntaxKind::EFFECT_FIELD.into());
        match self.peek_non_trivia() {
            Some(
                SyntaxKind::KW_VERSION
                | SyntaxKind::KW_DELIVERY
                | SyntaxKind::KW_DEDUP
                | SyntaxKind::KW_RECONCILE
                | SyntaxKind::KW_COMPENSATE,
            ) => {
                let field_kw = self.bump();
                self.expect(SyntaxKind::COLON, "`:`");
                match field_kw {
                    Some(SyntaxKind::KW_VERSION) => {
                        self.expect(SyntaxKind::INT, "contract version integer");
                    }
                    Some(SyntaxKind::KW_DELIVERY) => {
                        if self.eat(SyntaxKind::KW_NO_AUTO_RETRY) {
                        } else if self.eat(SyntaxKind::KW_AUTO_RETRY) {
                            self.expect(SyntaxKind::L_PAREN, "`(`");
                            self.expect(SyntaxKind::INT, "max_attempts integer");
                            self.expect(SyntaxKind::COMMA, "`,`");
                            self.expect(SyntaxKind::INT, "backoff_ms integer");
                            self.expect(SyntaxKind::R_PAREN, "`)`");
                        } else {
                            self.error("expected `no_auto_retry` or `auto_retry(max, backoff_ms)`");
                        }
                    }
                    Some(SyntaxKind::KW_DEDUP) => {
                        if self.eat(SyntaxKind::KW_NONE) {
                        } else if self.eat(SyntaxKind::KW_IDEMPOTENT_BY) {
                            self.expect(SyntaxKind::L_PAREN, "`(`");
                            self.expect(SyntaxKind::STRING, "key_field string");
                            self.expect(SyntaxKind::COMMA, "`,`");
                            self.expect(SyntaxKind::INT, "ttl_ms integer");
                            self.expect(SyntaxKind::R_PAREN, "`)`");
                        } else if self.eat(SyntaxKind::KW_TRANSACTIONAL) {
                            self.expect(SyntaxKind::L_PAREN, "`(`");
                            self.expect(SyntaxKind::STRING, "domain string");
                            self.expect(SyntaxKind::R_PAREN, "`)`");
                        } else {
                            self.error("expected `none`, `idempotent_by(...)`, or `transactional(...)`");
                        }
                    }
                    Some(SyntaxKind::KW_RECONCILE | SyntaxKind::KW_COMPENSATE) => {
                        self.expect(SyntaxKind::STRING, "effect id string");
                    }
                    _ => {}
                }
            }
            _ => {
                self.bump_error_token("expected effect field (`version`, `delivery`, `dedup`, `reconcile`, or `compensate`)");
            }
        }
        self.builder.finish_node();
    }

    fn parse_retain_decl(&mut self) {
        self.skip_trivia();
        self.builder.start_node(SyntaxKind::RETAIN_DECL.into());
        let kw = self.bump();
        match kw {
            Some(SyntaxKind::KW_RETAIN_QUERIES | SyntaxKind::KW_RETAIN_EVIDENCE) => {
                self.parse_string_list();
            }
            Some(SyntaxKind::KW_RETAIN_AGGREGATE) => {
                if !self.eat(SyntaxKind::KW_TRUE) && !self.eat(SyntaxKind::KW_FALSE) {
                    self.error("expected `true` or `false`");
                }
            }
            _ => {}
        }
        self.expect(SyntaxKind::SEMI, "`;`");
        self.builder.finish_node();
    }

    fn parse_string_list(&mut self) {
        self.skip_trivia();
        self.builder.start_node(SyntaxKind::LIST_EXPR.into());
        if self.expect(SyntaxKind::L_BRACKET, "`[`") {
            while let Some(k) = self.peek_non_trivia() {
                if k == SyntaxKind::R_BRACKET {
                    break;
                }
                if !self.eat(SyntaxKind::STRING) {
                    self.bump_error_token("expected string literal in list");
                }
                if !self.eat(SyntaxKind::COMMA) {
                    break;
                }
            }
            self.expect(SyntaxKind::R_BRACKET, "`]`");
        }
        self.builder.finish_node();
    }

    fn parse_param_list(&mut self) {
        self.skip_trivia();
        self.builder.start_node(SyntaxKind::PARAM_LIST.into());
        if self.expect(SyntaxKind::L_PAREN, "`(`") {
            while let Some(k) = self.peek_non_trivia() {
                if k == SyntaxKind::R_PAREN {
                    break;
                }
                if !self.eat(SyntaxKind::IDENT) {
                    self.bump_error_token("expected parameter identifier");
                }
                if !self.eat(SyntaxKind::COMMA) {
                    break;
                }
            }
            self.expect(SyntaxKind::R_PAREN, "`)`");
        }
        self.builder.finish_node();
    }

    fn parse_pure_fn_decl(&mut self) {
        self.skip_trivia();
        self.builder.start_node(SyntaxKind::PURE_FN_DECL.into());
        self.bump(); // `pure`
        self.expect(SyntaxKind::KW_FN, "`fn`");
        self.expect(SyntaxKind::IDENT, "pure function name");
        self.parse_param_list();
        if self.expect(SyntaxKind::L_BRACE, "`{`") {
            self.parse_pure_expr();
            self.expect(SyntaxKind::R_BRACE, "`}`");
        }
        self.builder.finish_node();
    }

    fn parse_workflow_decl(&mut self) {
        self.skip_trivia();
        self.builder.start_node(SyntaxKind::WORKFLOW_DECL.into());
        self.bump(); // `workflow`
        self.expect(SyntaxKind::IDENT, "workflow name");
        self.parse_param_list();
        self.parse_block();
        self.builder.finish_node();
    }

    fn parse_handler_decl(&mut self) {
        self.skip_trivia();
        self.builder.start_node(SyntaxKind::HANDLER_DECL.into());
        self.bump(); // `on_late_event` or `on_unknown_recovery`
        self.parse_param_list();
        self.parse_block();
        self.builder.finish_node();
    }

    fn parse_vow_decl(&mut self) {
        self.skip_trivia();
        self.builder.start_node(SyntaxKind::VOW_DECL.into());
        self.bump(); // `frozen_vow`
        self.expect(SyntaxKind::STRING, "vow id string");
        if self.expect(SyntaxKind::L_BRACE, "`{`") {
            while let Some(k) = self.peek_non_trivia() {
                if k == SyntaxKind::R_BRACE {
                    break;
                }
                self.parse_vow_rule();
            }
            self.expect(SyntaxKind::R_BRACE, "`}`");
        }
        self.builder.finish_node();
    }

    fn parse_vow_rule(&mut self) {
        self.skip_trivia();
        self.builder.start_node(SyntaxKind::VOW_RULE.into());
        match self.peek_non_trivia() {
            Some(SyntaxKind::KW_SAFETY) => {
                self.bump();
                match self.peek_non_trivia() {
                    Some(
                        SyntaxKind::KW_AT_MOST_ONCE
                        | SyntaxKind::KW_REFUND_AT_MOST_ONCE
                        | SyntaxKind::KW_NO_BLIND_RETRY_AFTER_EXPIRY,
                    ) => {
                        self.bump();
                        self.expect(SyntaxKind::L_PAREN, "`(`");
                        self.expect(SyntaxKind::STRING, "effect string");
                        self.expect(SyntaxKind::R_PAREN, "`)`");
                    }
                    Some(SyntaxKind::KW_NO_UNSETTLED_AFTER_CANCEL) => {
                        self.bump();
                        self.expect(SyntaxKind::L_PAREN, "`(`");
                        self.expect(SyntaxKind::STRING, "charge effect string");
                        self.expect(SyntaxKind::COMMA, "`,`");
                        self.expect(SyntaxKind::STRING, "refund effect string");
                        self.expect(SyntaxKind::R_PAREN, "`)`");
                    }
                    _ => self.bump_error_token("expected safety template keyword"),
                }
                self.expect(SyntaxKind::SEMI, "`;`");
            }
            Some(SyntaxKind::KW_COMMITMENT) => {
                self.bump();
                match self.peek_non_trivia() {
                    Some(SyntaxKind::KW_CANCEL_ANY | SyntaxKind::KW_CANCEL_SPECIFIC) => {
                        self.bump();
                        self.expect(SyntaxKind::L_PAREN, "`(`");
                        self.expect(SyntaxKind::STRING, "charge effect string");
                        self.expect(SyntaxKind::COMMA, "`,`");
                        self.expect(SyntaxKind::STRING, "refund effect string");
                        self.expect(SyntaxKind::COMMA, "`,`");
                        self.parse_string_list();
                        self.expect(SyntaxKind::R_PAREN, "`)`");
                    }
                    Some(SyntaxKind::KW_AGGREGATE_ONLY) => {
                        self.bump();
                        self.expect(SyntaxKind::L_PAREN, "`(`");
                        self.expect(SyntaxKind::STRING, "charge effect string");
                        self.expect(SyntaxKind::R_PAREN, "`)`");
                    }
                    Some(SyntaxKind::KW_STATE_MACHINE) => {
                        self.bump();
                        self.expect(SyntaxKind::L_PAREN, "`(`");
                        self.expect(SyntaxKind::STRING, "target effect string");
                        self.expect(SyntaxKind::COMMA, "`,`");
                        self.parse_string_list();
                        self.expect(SyntaxKind::COMMA, "`,`");
                        self.parse_string_list();
                        self.expect(SyntaxKind::R_PAREN, "`)`");
                    }
                    Some(SyntaxKind::KW_COUPLED_INVARIANT) => {
                        self.bump();
                        self.expect(SyntaxKind::L_PAREN, "`(`");
                        self.expect(SyntaxKind::STRING, "lhs effect string");
                        self.expect(SyntaxKind::COMMA, "`,`");
                        self.expect(SyntaxKind::STRING, "lhs state string");
                        self.expect(SyntaxKind::COMMA, "`,`");
                        self.expect(SyntaxKind::STRING, "rhs effect string");
                        self.expect(SyntaxKind::COMMA, "`,`");
                        self.expect(SyntaxKind::STRING, "rhs state string");
                        self.expect(SyntaxKind::COMMA, "`,`");
                        self.parse_string_list();
                        self.expect(SyntaxKind::R_PAREN, "`)`");
                    }
                    _ => self.bump_error_token("expected commitment keyword"),
                }
                self.expect(SyntaxKind::SEMI, "`;`");
            }
            _ => self.bump_error_token("expected `safety` or `commitment` rule"),
        }
        self.builder.finish_node();
    }

    fn parse_block(&mut self) {
        if !self.enter_core_depth() {
            self.bump_one_on_depth_overflow();
            return;
        }
        self.skip_trivia();
        self.builder.start_node(SyntaxKind::BLOCK.into());
        if self.expect(SyntaxKind::L_BRACE, "`{`") {
            while let Some(k) = self.peek_non_trivia() {
                if k == SyntaxKind::R_BRACE {
                    break;
                }
                self.parse_core_stmt();
            }
            self.expect(SyntaxKind::R_BRACE, "`}`");
        }
        self.builder.finish_node();
        self.depth -= 1;
    }

    fn parse_core_stmt(&mut self) {
        match self.peek_non_trivia() {
            Some(SyntaxKind::KW_LET) => self.parse_let_stmt(),
            Some(SyntaxKind::KW_TRY) => self.parse_try_stmt(),
            Some(SyntaxKind::KW_PERFORM) => self.parse_perform_stmt(),
            Some(SyntaxKind::KW_OBLIGATION) => self.parse_obligation_stmt(),
            Some(SyntaxKind::KW_RACE) => self.parse_race_stmt(),
            Some(SyntaxKind::KW_IF) => self.parse_if_expr(),
            Some(SyntaxKind::KW_MATCH) => self.parse_match_expr(),
            Some(SyntaxKind::KW_RETURN) => self.parse_return_stmt(),
            Some(SyntaxKind::L_BRACE) => self.parse_block(),
            _ => self.bump_error_token("expected core statement (`let`, `try`, `perform`, `obligation`, `race`, `if`, `match`, or `return`)"),
        }
    }

    fn parse_bind_ident(&mut self) {
        if !self.eat(SyntaxKind::IDENT) && !self.eat(SyntaxKind::UNDERSCORE) {
            self.error("expected binding identifier or `_`");
        }
    }

    fn parse_let_stmt(&mut self) {
        self.skip_trivia();
        self.builder.start_node(SyntaxKind::LET_STMT.into());
        self.bump(); // `let`
        self.parse_bind_ident();
        self.expect(SyntaxKind::EQ, "`=`");
        self.parse_pure_expr();
        self.expect(SyntaxKind::SEMI, "`;`");
        self.builder.finish_node();
    }

    fn parse_try_stmt(&mut self) {
        self.skip_trivia();
        self.builder.start_node(SyntaxKind::TRY_STMT.into());
        self.bump(); // `try`
        self.parse_bind_ident();
        self.expect(SyntaxKind::EQ, "`=`");
        self.parse_pure_expr();
        self.expect(SyntaxKind::SEMI, "`;`");
        self.builder.finish_node();
    }

    fn parse_perform_stmt(&mut self) {
        self.skip_trivia();
        self.builder.start_node(SyntaxKind::PERFORM_STMT.into());
        self.bump(); // `perform`
        self.expect(SyntaxKind::SITE_TAG, "`@site_id`");
        self.expect(SyntaxKind::STRING, "effect string");
        self.expect(SyntaxKind::L_PAREN, "`(`");
        self.parse_pure_expr(); // business_key
        self.expect(SyntaxKind::COMMA, "`,`");
        self.parse_pure_expr(); // input
        self.expect(SyntaxKind::R_PAREN, "`)`");
        self.expect(SyntaxKind::ARROW, "`->`");
        self.parse_bind_ident();
        self.expect(SyntaxKind::SEMI, "`;`");
        self.builder.finish_node();
    }

    fn parse_obligation_stmt(&mut self) {
        self.skip_trivia();
        self.builder.start_node(SyntaxKind::OBLIGATION_STMT.into());
        self.bump(); // `obligation`
        self.expect(SyntaxKind::SITE_TAG, "`@site_id`");
        match self.peek_non_trivia() {
            Some(SyntaxKind::KW_SETTLE) => {
                self.bump();
                self.expect(SyntaxKind::L_PAREN, "`(`");
                self.parse_pure_expr(); // target_ref
                self.expect(SyntaxKind::R_PAREN, "`)`");
            }
            Some(SyntaxKind::KW_ESCALATE) => {
                self.bump();
                self.expect(SyntaxKind::L_PAREN, "`(`");
                self.parse_pure_expr(); // target_ref
                self.expect(SyntaxKind::COMMA, "`,`");
                self.expect(SyntaxKind::STRING, "queue string");
                self.expect(SyntaxKind::COMMA, "`,`");
                self.parse_pure_expr(); // reason
                self.expect(SyntaxKind::R_PAREN, "`)`");
            }
            Some(SyntaxKind::KW_RECONCILE) => {
                self.bump();
                self.expect(SyntaxKind::L_PAREN, "`(`");
                self.parse_pure_expr(); // target_ref
                self.expect(SyntaxKind::COMMA, "`,`");
                self.expect(SyntaxKind::STRING, "query effect string");
                self.expect(SyntaxKind::R_PAREN, "`)`");
            }
            Some(SyntaxKind::KW_COMPENSATE) => {
                self.bump();
                self.expect(SyntaxKind::L_PAREN, "`(`");
                self.parse_pure_expr(); // target_ref
                self.expect(SyntaxKind::COMMA, "`,`");
                self.expect(SyntaxKind::STRING, "comp effect string");
                self.expect(SyntaxKind::COMMA, "`,`");
                self.parse_pure_expr(); // comp_key
                self.expect(SyntaxKind::COMMA, "`,`");
                self.parse_pure_expr(); // comp_input
                self.expect(SyntaxKind::R_PAREN, "`)`");
            }
            _ => self.bump_error_token("expected `settle`, `escalate`, `reconcile`, or `compensate`"),
        }
        self.expect(SyntaxKind::ARROW, "`->`");
        self.parse_bind_ident();
        self.expect(SyntaxKind::SEMI, "`;`");
        self.builder.finish_node();
    }

    fn parse_race_stmt(&mut self) {
        self.skip_trivia();
        self.builder.start_node(SyntaxKind::RACE_STMT.into());
        self.bump(); // `race`
        self.expect(SyntaxKind::SITE_TAG, "`@site_id`");
        self.parse_block();
        self.expect(SyntaxKind::PIPE, "`|`");
        self.parse_block();
        self.expect(SyntaxKind::ARROW, "`->`");
        self.expect(SyntaxKind::L_PAREN, "`(`");
        self.parse_bind_ident();
        self.expect(SyntaxKind::COMMA, "`,`");
        self.parse_bind_ident();
        self.expect(SyntaxKind::R_PAREN, "`)`");
        self.expect(SyntaxKind::SEMI, "`;`");
        self.builder.finish_node();
    }

    fn parse_if_expr(&mut self) {
        if !self.enter_core_depth() {
            self.bump_one_on_depth_overflow();
            return;
        }
        self.skip_trivia();
        self.builder.start_node(SyntaxKind::IF_EXPR.into());
        self.bump(); // `if`
        self.parse_pure_expr();
        self.parse_block();
        self.expect(SyntaxKind::KW_ELSE, "`else`");
        if self.at(SyntaxKind::KW_IF) {
            self.parse_if_expr();
        } else {
            self.parse_block();
        }
        self.builder.finish_node();
        self.depth -= 1;
    }

    fn parse_match_expr(&mut self) {
        if !self.enter_core_depth() {
            self.bump_one_on_depth_overflow();
            return;
        }
        self.skip_trivia();
        self.builder.start_node(SyntaxKind::MATCH_EXPR.into());
        self.bump(); // `match`
        self.parse_pure_expr();
        if self.expect(SyntaxKind::L_BRACE, "`{`") {
            while let Some(k) = self.peek_non_trivia() {
                if k == SyntaxKind::R_BRACE {
                    break;
                }
                self.parse_match_arm();
            }
            self.expect(SyntaxKind::R_BRACE, "`}`");
        }
        self.builder.finish_node();
        self.depth -= 1;
    }

    fn parse_match_arm(&mut self) {
        self.skip_trivia();
        self.builder.start_node(SyntaxKind::MATCH_ARM.into());
        self.parse_pat();
        self.expect(SyntaxKind::FAT_ARROW, "`=>`");
        self.parse_core_stmt();
        let _ = self.eat(SyntaxKind::COMMA);
        self.builder.finish_node();
    }

    fn parse_pat(&mut self) {
        self.skip_trivia();
        self.builder.start_node(SyntaxKind::PAT.into());
        match self.peek_non_trivia() {
            Some(SyntaxKind::UNDERSCORE) => {
                self.bump();
            }
            Some(
                SyntaxKind::KW_TRUE
                | SyntaxKind::KW_FALSE
                | SyntaxKind::KW_UNIT
                | SyntaxKind::INT
                | SyntaxKind::STRING,
            ) => {
                self.bump();
            }
            Some(SyntaxKind::MINUS) => {
                self.bump();
                self.expect(SyntaxKind::INT, "integer literal after `-`");
            }
            Some(
                SyntaxKind::KW_OK
                | SyntaxKind::KW_ERR
                | SyntaxKind::KW_COMMITTED
                | SyntaxKind::KW_FAILED
                | SyntaxKind::KW_UNKNOWN,
            ) => {
                self.bump();
                self.expect(SyntaxKind::L_PAREN, "`(`");
                self.parse_bind_ident();
                self.expect(SyntaxKind::R_PAREN, "`)`");
            }
            Some(SyntaxKind::IDENT) => {
                self.bump();
                if self.eat(SyntaxKind::L_PAREN) {
                    self.parse_bind_ident();
                    self.expect(SyntaxKind::R_PAREN, "`)`");
                }
            }
            _ => self.bump_error_token("expected pattern"),
        }
        self.builder.finish_node();
    }

    fn parse_return_stmt(&mut self) {
        self.skip_trivia();
        self.builder.start_node(SyntaxKind::RETURN_STMT.into());
        self.bump(); // `return`
        self.parse_pure_expr();
        self.expect(SyntaxKind::SEMI, "`;`");
        self.builder.finish_node();
    }

    // =========================================================================
    // Pratt Pure Expression Parser
    // =========================================================================

    fn parse_pure_expr(&mut self) {
        self.parse_pratt(0);
    }

    fn parse_pratt(&mut self, min_bp: u8) {
        if !self.enter_depth() {
            self.bump_one_on_depth_overflow();
            return;
        }
        self.skip_trivia();
        let checkpoint = self.builder.checkpoint();
        self.parse_prefix_or_atom();

        let mut chain_len = 0usize;
        loop {
            // Postfix `.field`
            if self.at(SyntaxKind::DOT) {
                if self.depth + chain_len >= MAX_PARSE_DEPTH {
                    if !self.depth_error_emitted {
                        self.depth_error_emitted = true;
                        self.error(format!(
                            "maximum expression depth ({MAX_PARSE_DEPTH}) exceeded"
                        ));
                    }
                    break;
                }
                chain_len += 1;
                self.builder
                    .start_node_at(checkpoint, SyntaxKind::FIELD_EXPR.into());
                self.bump(); // `.`
                self.expect(SyntaxKind::IDENT, "field name after `.`");
                self.builder.finish_node();
                continue;
            }

            let Some(op) = self.peek_non_trivia() else {
                break;
            };
            let Some((l_bp, r_bp)) = infix_bp(op) else {
                break;
            };
            if l_bp < min_bp {
                break;
            }
            if self.depth + chain_len >= MAX_PARSE_DEPTH {
                if !self.depth_error_emitted {
                    self.depth_error_emitted = true;
                    self.error(format!(
                        "maximum expression depth ({MAX_PARSE_DEPTH}) exceeded"
                    ));
                }
                break;
            }
            chain_len += 1;
            self.builder
                .start_node_at(checkpoint, SyntaxKind::BINARY_EXPR.into());
            self.bump(); // operator
            self.parse_pratt(r_bp);
            self.builder.finish_node();
        }
        self.depth -= 1;
    }

    fn parse_prefix_or_atom(&mut self) {
        if !self.enter_depth() {
            self.bump_one_on_depth_overflow();
            return;
        }
        self.skip_trivia();
        match self.peek_non_trivia() {
            Some(SyntaxKind::BANG | SyntaxKind::MINUS) => {
                self.builder.start_node(SyntaxKind::UNARY_EXPR.into());
                self.bump();
                self.parse_pratt(9);
                self.builder.finish_node();
            }
            Some(SyntaxKind::L_PAREN) => {
                self.builder.start_node(SyntaxKind::PAREN_EXPR.into());
                self.bump();
                self.parse_pure_expr();
                self.expect(SyntaxKind::R_PAREN, "`)`");
                self.builder.finish_node();
            }
            Some(SyntaxKind::L_BRACE) => self.parse_record_expr(),
            Some(SyntaxKind::L_BRACKET) => self.parse_list_expr(),
            Some(SyntaxKind::KW_OK | SyntaxKind::KW_ERR) => {
                self.builder.start_node(SyntaxKind::CALL_EXPR.into());
                self.bump();
                self.parse_arg_list();
                self.builder.finish_node();
            }
            Some(SyntaxKind::IDENT) => {
                let next_is_lparen = self.peek_nth_non_trivia(1) == Some(SyntaxKind::L_PAREN);
                if next_is_lparen {
                    let text = self.next_non_trivia_text().unwrap_or("");
                    let is_variant = text.chars().next().is_some_and(char::is_uppercase);
                    let node_kind = if is_variant {
                        SyntaxKind::VARIANT_EXPR
                    } else {
                        SyntaxKind::CALL_EXPR
                    };
                    self.builder.start_node(node_kind.into());
                    self.bump();
                    self.parse_arg_list();
                    self.builder.finish_node();
                } else {
                    self.builder.start_node(SyntaxKind::PURE_EXPR.into());
                    self.bump();
                    self.builder.finish_node();
                }
            }
            Some(
                SyntaxKind::INT
                | SyntaxKind::STRING
                | SyntaxKind::KW_TRUE
                | SyntaxKind::KW_FALSE
                | SyntaxKind::KW_UNIT,
            ) => {
                self.builder.start_node(SyntaxKind::PURE_EXPR.into());
                self.bump();
                self.builder.finish_node();
            }
            _ => {
                self.bump_error_token("expected pure expression");
            }
        }
        self.depth -= 1;
    }

    fn next_non_trivia_text(&self) -> Option<&'a str> {
        for t in &self.tokens[self.pos..] {
            if !t.kind.is_trivia() {
                return Some(t.text);
            }
        }
        None
    }

    fn parse_arg_list(&mut self) {
        self.skip_trivia();
        self.builder.start_node(SyntaxKind::ARG_LIST.into());
        if self.expect(SyntaxKind::L_PAREN, "`(`") {
            while let Some(k) = self.peek_non_trivia() {
                if k == SyntaxKind::R_PAREN {
                    break;
                }
                self.parse_pure_expr();
                if !self.eat(SyntaxKind::COMMA) {
                    break;
                }
            }
            self.expect(SyntaxKind::R_PAREN, "`)`");
        }
        self.builder.finish_node();
    }

    fn parse_record_expr(&mut self) {
        self.skip_trivia();
        self.builder.start_node(SyntaxKind::RECORD_EXPR.into());
        self.bump(); // `{`
        while let Some(k) = self.peek_non_trivia() {
            if k == SyntaxKind::R_BRACE {
                break;
            }
            self.skip_trivia();
            self.builder.start_node(SyntaxKind::RECORD_FIELD.into());
            if !self.eat(SyntaxKind::IDENT) && !self.eat(SyntaxKind::STRING) {
                self.bump_error_token("expected record field name");
            }
            self.expect(SyntaxKind::COLON, "`:`");
            self.parse_pure_expr();
            self.builder.finish_node();
            if !self.eat(SyntaxKind::COMMA) {
                break;
            }
        }
        self.expect(SyntaxKind::R_BRACE, "`}`");
        self.builder.finish_node();
    }

    fn parse_list_expr(&mut self) {
        self.skip_trivia();
        self.builder.start_node(SyntaxKind::LIST_EXPR.into());
        self.bump(); // `[`
        while let Some(k) = self.peek_non_trivia() {
            if k == SyntaxKind::R_BRACKET {
                break;
            }
            self.parse_pure_expr();
            if !self.eat(SyntaxKind::COMMA) {
                break;
            }
        }
        self.expect(SyntaxKind::R_BRACKET, "`]`");
        self.builder.finish_node();
    }
}

fn infix_bp(op: SyntaxKind) -> Option<(u8, u8)> {
    match op {
        SyntaxKind::PIPE_PIPE => Some((1, 2)),
        SyntaxKind::AMP_AMP => Some((3, 4)),
        SyntaxKind::EQ_EQ | SyntaxKind::BANG_EQ | SyntaxKind::GT | SyntaxKind::LT => Some((5, 6)),
        SyntaxKind::PLUS | SyntaxKind::MINUS => Some((7, 8)),
        _ => None,
    }
}

pub type MnemeSyntaxNode = rowan::SyntaxNode<MnemeLang>;
