//! Minimal, zero-bloat LSP 3.17 protocol serde types & exact UTF-16 position conversions.
//! Paired with `lsp-server 0.10` (avoiding unmaintained `lsp-types 0.97`).

use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::BTreeMap;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct Position {
    pub line: u32,
    pub character: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct Range {
    pub start: Position,
    pub end: Position,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Location {
    pub uri: String,
    pub range: Range,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Diagnostic {
    pub range: Range,
    pub severity: u32, // 1=Error, 2=Warning, 3=Info, 4=Hint
    pub source: String,
    pub message: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub code: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PublishDiagnosticsParams {
    pub uri: String,
    pub diagnostics: Vec<Diagnostic>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct TextEdit {
    pub range: Range,
    pub new_text: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WorkspaceEdit {
    pub changes: BTreeMap<String, Vec<TextEdit>>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct CodeAction {
    pub title: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub kind: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub is_preferred: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub edit: Option<WorkspaceEdit>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MarkupContent {
    pub kind: String,
    pub value: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Hover {
    pub contents: MarkupContent,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub range: Option<Range>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct DocumentSymbol {
    pub name: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub detail: Option<String>,
    pub kind: u32,
    pub range: Range,
    pub selection_range: Range,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct SymbolInformation {
    pub name: String,
    pub kind: u32,
    pub location: Location,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TextDocumentIdentifier {
    pub uri: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TextDocumentItem {
    pub uri: String,
    #[serde(rename = "languageId")]
    pub language_id: String,
    pub version: i32,
    pub text: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VersionedTextDocumentIdentifier {
    pub uri: String,
    pub version: i32,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TextDocumentContentChangeEvent {
    #[serde(default)]
    pub range: Option<Range>,
    pub text: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct DidOpenTextDocumentParams {
    pub text_document: TextDocumentItem,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct DidChangeTextDocumentParams {
    pub text_document: VersionedTextDocumentIdentifier,
    pub content_changes: Vec<TextDocumentContentChangeEvent>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct DidSaveTextDocumentParams {
    pub text_document: TextDocumentIdentifier,
    #[serde(default)]
    pub text: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct DidCloseTextDocumentParams {
    pub text_document: TextDocumentIdentifier,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct TextDocumentPositionParams {
    pub text_document: TextDocumentIdentifier,
    pub position: Position,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct DocumentFormattingParams {
    pub text_document: TextDocumentIdentifier,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct DocumentSymbolParams {
    pub text_document: TextDocumentIdentifier,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct CodeActionContext {
    #[serde(default)]
    pub diagnostics: Vec<Diagnostic>,
    #[serde(default)]
    pub only: Option<Vec<String>>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct CodeActionParams {
    pub text_document: TextDocumentIdentifier,
    pub range: Range,
    #[serde(default)]
    pub context: Option<CodeActionContext>,
}

/// Negotiated client capabilities extracted from `initialize` params (P1-04).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct NegotiatedClientCaps {
    pub hover_markdown: bool,
    pub code_action_literal_support: bool,
    pub hierarchical_document_symbol: bool,
}

impl Default for NegotiatedClientCaps {
    /// Strict LSP 3.17 defaults: do NOT assume rich markdown hover, literal code actions, or
    /// hierarchical document symbols unless advertised by the client in `initialize` (closes P1-04!).
    fn default() -> Self {
        Self {
            hover_markdown: false,
            code_action_literal_support: false,
            hierarchical_document_symbol: false,
        }
    }
}

impl NegotiatedClientCaps {
    pub fn from_initialize_params(params: &Value) -> Self {
        let mut caps = Self::default();
        let Some(td) = params.get("capabilities").and_then(|c| c.get("textDocument")) else {
            return caps;
        };
        if let Some(hover) = td.get("hover")
            && let Some(formats) = hover.get("contentFormat").and_then(Value::as_array)
        {
            caps.hover_markdown = formats.iter().any(|f| f.as_str() == Some("markdown"));
        }
        if let Some(ca) = td.get("codeAction") {
            caps.code_action_literal_support = ca
                .get("codeActionLiteralSupport")
                .is_some_and(|v| !v.is_null() && v.as_bool() != Some(false));
        }
        if let Some(ds) = td.get("documentSymbol")
            && let Some(h) = ds
                .get("hierarchicalDocumentSymbolSupport")
                .and_then(Value::as_bool)
        {
            caps.hierarchical_document_symbol = h;
        }
        caps
    }
}

/// Custom Mneme LSP request `mneme/verifyTakeover` returning full L1-L4 verification & witness data.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct VerifyTakeoverParams {
    pub old_path: String,
    pub new_path: String,
    pub ledger_path: String,
    pub instance_id: String,
    #[serde(default)]
    pub target_effect: Option<String>,
    #[serde(default)]
    pub query_effect: Option<String>,
    #[serde(default)]
    pub items: Vec<String>,
    #[serde(default)]
    pub args: Vec<crate::ir::Val>,
}

/// Exact LSP 3.17 UTF-16 code-unit position mapper supporting LF, CRLF, and standalone CR.
pub struct Utf16LineIndex {
    line_starts: Vec<usize>,
}

impl Utf16LineIndex {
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
                _ => i += 1,
            }
        }
        Self { line_starts }
    }

    pub fn offset_to_position(&self, src: &str, offset: usize) -> Position {
        let mut clamped = offset.min(src.len());
        // Never land in the middle of a `\r\n` terminator (P2-01): normalize to `\r`.
        let bytes = src.as_bytes();
        if clamped > 0 && clamped < bytes.len() && bytes[clamped] == b'\n' && bytes[clamped - 1] == b'\r' {
            clamped -= 1;
        }
        let line_idx = self
            .line_starts
            .partition_point(|&start| start <= clamped)
            .saturating_sub(1);
        let line_start = self.line_starts[line_idx];
        let mut end = clamped;
        while end > line_start && !src.is_char_boundary(end) {
            end -= 1;
        }
        let utf16_col: usize = src[line_start..end].chars().map(char::len_utf16).sum();
        Position {
            line: line_idx as u32,
            character: utf16_col as u32,
        }
    }

    pub fn range_from_bytes(&self, src: &str, start: usize, end: usize) -> Range {
        let s = self.offset_to_position(src, start);
        let e = self.offset_to_position(src, end.max(start));
        Range { start: s, end: e }
    }

    pub fn position_to_offset(&self, src: &str, pos: Position) -> usize {
        // Out-of-range line maps cleanly to document EOF, never back to start of last line (P2-01).
        if (pos.line as usize) >= self.line_starts.len() {
            return src.len();
        }
        let line_idx = pos.line as usize;
        let line_start = self.line_starts[line_idx];
        let line_end = self
            .line_starts
            .get(line_idx + 1)
            .copied()
            .unwrap_or(src.len());
        let mut utf16 = 0u32;
        for (rel, ch) in src[line_start..line_end].char_indices() {
            if ch == '\n' || ch == '\r' {
                return line_start + rel;
            }
            if utf16 >= pos.character {
                return line_start + rel;
            }
            let step = ch.len_utf16() as u32;
            // Position landing inside a UTF-16 surrogate pair clamps to character start (P2-01).
            if utf16 + step > pos.character {
                return line_start + rel;
            }
            utf16 += step;
        }
        line_end
    }

    pub fn full_document_range(&self, src: &str) -> Range {
        Range {
            start: Position {
                line: 0,
                character: 0,
            },
            end: self.offset_to_position(src, src.len()),
        }
    }

    /// Apply a single UTF-16 LSP `TextEdit` cleanly to `src` (useful for self-validation & tests).
    pub fn apply_text_edit(&self, src: &str, edit: &TextEdit) -> String {
        let start = self.position_to_offset(src, edit.range.start);
        let end = self.position_to_offset(src, edit.range.end).max(start);
        let mut out = String::with_capacity(src.len() + edit.new_text.len());
        out.push_str(&src[..start]);
        out.push_str(&edit.new_text);
        out.push_str(&src[end..]);
        out
    }
}
