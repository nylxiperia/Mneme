//! Zero-allocation lossless lexer for Mneme `.mn` source files.
//! Every single byte of input is covered by a `Token` (preserving whitespace, comments, and errors).

use crate::syntax::kinds::SyntaxKind;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Token<'a> {
    pub kind: SyntaxKind,
    pub text: &'a str,
    pub start: usize,
    pub end: usize,
}

pub fn lex(src: &str) -> Vec<Token<'_>> {
    let mut out = Vec::new();
    let bytes = src.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;

    while i < len {
        let start = i;
        let b = bytes[i];

        // Whitespace
        if b.is_ascii_whitespace() {
            while i < len && bytes[i].is_ascii_whitespace() {
                i += 1;
            }
            out.push(Token {
                kind: SyntaxKind::WHITESPACE,
                text: &src[start..i],
                start,
                end: i,
            });
            continue;
        }

        // Line comment `// ...` (does NOT consume trailing newline)
        if b == b'/' && i + 1 < len && bytes[i + 1] == b'/' {
            i += 2;
            while i < len && bytes[i] != b'\n' && bytes[i] != b'\r' {
                i += 1;
            }
            out.push(Token {
                kind: SyntaxKind::COMMENT,
                text: &src[start..i],
                start,
                end: i,
            });
            continue;
        }

        // Site tag `@ident`
        if b == b'@' {
            i += 1;
            while i < len && is_ident_continue(bytes[i]) {
                i += 1;
            }
            let kind = if i > start + 1 {
                SyntaxKind::SITE_TAG
            } else {
                SyntaxKind::ERROR
            };
            out.push(Token {
                kind,
                text: &src[start..i],
                start,
                end: i,
            });
            continue;
        }

        // String literal `"..."` with strict escape & physical newline handling (closes P2-02!)
        if b == b'"' {
            i += 1;
            let mut closed = false;
            while i < len {
                let c = bytes[i];
                if c == b'\\' {
                    if i + 1 < len && bytes[i + 1] != b'\n' && bytes[i + 1] != b'\r' {
                        i += 2;
                    } else {
                        // Dangling backslash or backslash before physical CR/LF -> unterminated
                        break;
                    }
                } else if c == b'"' {
                    i += 1;
                    closed = true;
                    break;
                } else if c == b'\n' || c == b'\r' {
                    break;
                } else {
                    i += 1;
                }
            }
            out.push(Token {
                kind: if closed {
                    SyntaxKind::STRING
                } else {
                    SyntaxKind::ERROR
                },
                text: &src[start..i],
                start,
                end: i,
            });
            continue;
        }

        // Integer literal
        if b.is_ascii_digit() {
            while i < len && (bytes[i].is_ascii_digit() || bytes[i] == b'_') {
                i += 1;
            }
            out.push(Token {
                kind: SyntaxKind::INT,
                text: &src[start..i],
                start,
                end: i,
            });
            continue;
        }

        // Identifier or keyword (or standalone `_`)
        if is_ident_start(b) {
            while i < len && is_ident_continue(bytes[i]) {
                i += 1;
            }
            let text = &src[start..i];
            let kind = keyword_kind(text);
            out.push(Token {
                kind,
                text,
                start,
                end: i,
            });
            continue;
        }

        // Two-character operators
        if i + 1 < len {
            let pair = &bytes[i..i + 2];
            let two = match pair {
                b"->" => Some(SyntaxKind::ARROW),
                b"=>" => Some(SyntaxKind::FAT_ARROW),
                b"==" => Some(SyntaxKind::EQ_EQ),
                b"!=" => Some(SyntaxKind::BANG_EQ),
                b"&&" => Some(SyntaxKind::AMP_AMP),
                b"||" => Some(SyntaxKind::PIPE_PIPE),
                _ => None,
            };
            if let Some(kind) = two {
                i += 2;
                out.push(Token {
                    kind,
                    text: &src[start..i],
                    start,
                    end: i,
                });
                continue;
            }
        }

        // Single-character punctuation / operators
        let single = match b {
            b'{' => Some(SyntaxKind::L_BRACE),
            b'}' => Some(SyntaxKind::R_BRACE),
            b'(' => Some(SyntaxKind::L_PAREN),
            b')' => Some(SyntaxKind::R_PAREN),
            b'[' => Some(SyntaxKind::L_BRACKET),
            b']' => Some(SyntaxKind::R_BRACKET),
            b',' => Some(SyntaxKind::COMMA),
            b':' => Some(SyntaxKind::COLON),
            b';' => Some(SyntaxKind::SEMI),
            b'.' => Some(SyntaxKind::DOT),
            b'|' => Some(SyntaxKind::PIPE),
            b'=' => Some(SyntaxKind::EQ),
            b'!' => Some(SyntaxKind::BANG),
            b'>' => Some(SyntaxKind::GT),
            b'<' => Some(SyntaxKind::LT),
            b'+' => Some(SyntaxKind::PLUS),
            b'-' => Some(SyntaxKind::MINUS),
            _ => None,
        };
        if let Some(kind) = single {
            i += 1;
            out.push(Token {
                kind,
                text: &src[start..i],
                start,
                end: i,
            });
            continue;
        }

        // Consume one full UTF-8 character as ERROR so byte offsets stay char-boundary safe
        let ch_len = src[i..].chars().next().map_or(1, char::len_utf8);
        i += ch_len;
        out.push(Token {
            kind: SyntaxKind::ERROR,
            text: &src[start..i],
            start,
            end: i,
        });
    }

    out
}

/// Shared single-source-of-truth string literal decoder & escape validator used by BOTH parser (`fmt`/`check`)
/// and lowerer so escape/CR/LF validation is 100% consistent across all phases (closes P2-02!).
pub fn decode_string_literal(raw: &str) -> Result<String, String> {
    if raw.len() < 2 || !raw.starts_with('"') || !raw.ends_with('"') {
        return Err(format!("invalid string literal `{raw}`"));
    }
    let inner = &raw[1..raw.len() - 1];
    let mut out = String::with_capacity(inner.len());
    let mut chars = inner.chars();
    while let Some(c) = chars.next() {
        if c == '\n' || c == '\r' {
            return Err("unescaped newline or carriage return in string literal".to_string());
        }
        if c == '\\' {
            match chars.next() {
                Some('n') => out.push('\n'),
                Some('r') => out.push('\r'),
                Some('t') => out.push('\t'),
                Some('\\') => out.push('\\'),
                Some('"') => out.push('"'),
                Some(other) => {
                    return Err(format!("unsupported escape `\\{other}`"));
                }
                None => return Err("dangling backslash in string".to_string()),
            }
        } else {
            out.push(c);
        }
    }
    Ok(out)
}

fn is_ident_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_'
}

fn is_ident_continue(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn keyword_kind(text: &str) -> SyntaxKind {
    match text {
        "_" => SyntaxKind::UNDERSCORE,
        "artifact" => SyntaxKind::KW_ARTIFACT,
        "semantics" => SyntaxKind::KW_SEMANTICS,
        "fuel" => SyntaxKind::KW_FUEL,
        "effect" => SyntaxKind::KW_EFFECT,
        "read_only" => SyntaxKind::KW_READ_ONLY,
        "external_write" => SyntaxKind::KW_EXTERNAL_WRITE,
        "version" => SyntaxKind::KW_VERSION,
        "delivery" => SyntaxKind::KW_DELIVERY,
        "no_auto_retry" => SyntaxKind::KW_NO_AUTO_RETRY,
        "auto_retry" => SyntaxKind::KW_AUTO_RETRY,
        "dedup" => SyntaxKind::KW_DEDUP,
        "none" => SyntaxKind::KW_NONE,
        "idempotent_by" => SyntaxKind::KW_IDEMPOTENT_BY,
        "transactional" => SyntaxKind::KW_TRANSACTIONAL,
        "reconcile" => SyntaxKind::KW_RECONCILE,
        "compensate" => SyntaxKind::KW_COMPENSATE,
        "retain_queries" => SyntaxKind::KW_RETAIN_QUERIES,
        "retain_evidence" => SyntaxKind::KW_RETAIN_EVIDENCE,
        "retain_aggregate" => SyntaxKind::KW_RETAIN_AGGREGATE,
        "pure" => SyntaxKind::KW_PURE,
        "fn" => SyntaxKind::KW_FN,
        "workflow" => SyntaxKind::KW_WORKFLOW,
        "on_late_event" => SyntaxKind::KW_ON_LATE_EVENT,
        "on_unknown_recovery" => SyntaxKind::KW_ON_UNKNOWN_RECOVERY,
        "frozen_vow" => SyntaxKind::KW_FROZEN_VOW,
        "safety" => SyntaxKind::KW_SAFETY,
        "commitment" => SyntaxKind::KW_COMMITMENT,
        "at_most_once" => SyntaxKind::KW_AT_MOST_ONCE,
        "no_unsettled_after_cancel" => SyntaxKind::KW_NO_UNSETTLED_AFTER_CANCEL,
        "refund_at_most_once" => SyntaxKind::KW_REFUND_AT_MOST_ONCE,
        "no_blind_retry_after_expiry" => SyntaxKind::KW_NO_BLIND_RETRY_AFTER_EXPIRY,
        "cancel_any" => SyntaxKind::KW_CANCEL_ANY,
        "cancel_specific" => SyntaxKind::KW_CANCEL_SPECIFIC,
        "aggregate_only" => SyntaxKind::KW_AGGREGATE_ONLY,
        "state_machine" => SyntaxKind::KW_STATE_MACHINE,
        "coupled_invariant" => SyntaxKind::KW_COUPLED_INVARIANT,
        "let" => SyntaxKind::KW_LET,
        "try" => SyntaxKind::KW_TRY,
        "if" => SyntaxKind::KW_IF,
        "else" => SyntaxKind::KW_ELSE,
        "match" => SyntaxKind::KW_MATCH,
        "perform" => SyntaxKind::KW_PERFORM,
        "obligation" => SyntaxKind::KW_OBLIGATION,
        "settle" => SyntaxKind::KW_SETTLE,
        "escalate" => SyntaxKind::KW_ESCALATE,
        "race" => SyntaxKind::KW_RACE,
        "return" => SyntaxKind::KW_RETURN,
        "true" => SyntaxKind::KW_TRUE,
        "false" => SyntaxKind::KW_FALSE,
        "unit" => SyntaxKind::KW_UNIT,
        "Ok" => SyntaxKind::KW_OK,
        "Err" => SyntaxKind::KW_ERR,
        "Committed" => SyntaxKind::KW_COMMITTED,
        "Failed" => SyntaxKind::KW_FAILED,
        "Unknown" => SyntaxKind::KW_UNKNOWN,
        _ => SyntaxKind::IDENT,
    }
}
