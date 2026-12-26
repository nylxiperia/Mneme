//! Pure Synchronous LSP Server (`mneme lsp`) built on `lsp-server 0.10` + `rowan 0.17` CST.
//! Zero `tokio`, zero `unsafe`, zero `println!()` stdout contamination.
//! Supports both real stdio (`run_lsp_stdio`) and deterministic in-memory testing (`serve_connection`).

pub mod analysis;
pub mod proto;

use crate::ir::EffectId;
use crate::ledger::Ledger;
use crate::lsp::analysis::{
    CachedDocAnalysis, code_actions_cached, document_symbols_cached, format_document,
    goto_definition_cached, hover_at_cached, symbol_information_cached,
};
use crate::lsp::proto::{
    CodeActionParams, DidChangeTextDocumentParams, DidCloseTextDocumentParams,
    DidOpenTextDocumentParams, DidSaveTextDocumentParams, DocumentFormattingParams,
    DocumentSymbolParams, NegotiatedClientCaps, PublishDiagnosticsParams,
    TextDocumentPositionParams, VerifyTakeoverParams,
};
use crate::syntax::load_program_auto;
use crate::verify::{EpistemicContext, verify_takeover};
use lsp_server::{Connection, ErrorCode, Message, Notification, Request, Response};
use serde_json::json;
use std::collections::BTreeMap;
use std::path::PathBuf;

struct OpenDoc {
    version: i32,
    text: String,
    analysis: CachedDocAnalysis,
}

impl OpenDoc {
    fn new(version: i32, text: String) -> Self {
        let analysis = CachedDocAnalysis::build(&text);
        Self {
            version,
            text,
            analysis,
        }
    }
}

/// Run the synchronous Mneme LSP server over standard I/O.
/// Returns LSP 3.17 process exit code (`0` after orderly `shutdown`+`exit`, `1` on premature exit/EOF).
pub fn run_lsp_stdio() -> Result<i32, String> {
    let (connection, io_threads) = Connection::stdio();
    let res = serve_connection(&connection);
    // Drop `connection` BEFORE joining `io_threads` so the writer thread's channel closes
    // and exits cleanly instead of deadlocking forever on `shutdown`/`exit`!
    drop(connection);
    let join_res = io_threads
        .join()
        .map_err(|e| format!("lsp io thread join failed: {e}"));
    let exit_code = res?;
    join_res?;
    Ok(exit_code)
}

/// Serve a single LSP session over any `lsp_server::Connection` (stdio or `Connection::memory()`).
/// Returns LSP 3.17 exit code: `0` iff `shutdown` preceded exit, else `1` (P1-05).
pub fn serve_connection(connection: &Connection) -> Result<i32, String> {
    let capabilities = json!({
        "textDocumentSync": {
            "openClose": true,
            "change": 1,
            "save": { "includeText": true }
        },
        "hoverProvider": true,
        "definitionProvider": true,
        "documentSymbolProvider": true,
        "documentFormattingProvider": true,
        "codeActionProvider": {
            "codeActionKinds": ["quickfix", "source.fixAll"]
        }
    });

    let init_params = connection
        .initialize(capabilities)
        .map_err(|e| format!("lsp initialize failed: {e}"))?;
    let client_caps = NegotiatedClientCaps::from_initialize_params(&init_params);

    let mut docs: BTreeMap<String, OpenDoc> = BTreeMap::new();

    for msg in &connection.receiver {
        match msg {
            Message::Request(req) => {
                if connection
                    .handle_shutdown(&req)
                    .map_err(|e| format!("lsp shutdown error: {e}"))?
                {
                    return Ok(0);
                }
                let resp = dispatch_request(&docs, client_caps, req);
                connection
                    .sender
                    .send(Message::Response(resp))
                    .map_err(|e| format!("lsp send response failed: {e}"))?;
            }
            Message::Notification(not) => {
                // LSP 3.17: `exit` without preceding `shutdown` MUST return exit code 1 (P1-05).
                if not.method == "exit" {
                    return Ok(1);
                }
                handle_notification(connection, &mut docs, not)?;
            }
            Message::Response(_) => {}
        }
    }
    // Premature EOF without `shutdown` request MUST return exit code 1 (P1-05).
    Ok(1)
}

fn handle_notification(
    connection: &Connection,
    docs: &mut BTreeMap<String, OpenDoc>,
    not: Notification,
) -> Result<(), String> {
    match not.method.as_str() {
        "textDocument/didOpen" => {
            if let Ok(p) = serde_json::from_value::<DidOpenTextDocumentParams>(not.params) {
                let uri = p.text_document.uri;
                let doc = OpenDoc::new(p.text_document.version, p.text_document.text);
                let diags = doc.analysis.diagnostics.clone();
                docs.insert(uri.clone(), doc);
                publish_diagnostics(connection, uri, diags)?;
            }
        }
        "textDocument/didChange" => {
            if let Ok(p) = serde_json::from_value::<DidChangeTextDocumentParams>(not.params) {
                let uri = p.text_document.uri;
                let incoming_ver = p.text_document.version;
                // Reject stale document versions so old edits never overwrite newer text (P1-06).
                if let Some(existing) = docs.get(&uri)
                    && incoming_ver <= existing.version
                {
                    return Ok(());
                }
                // Server advertises Full sync (`change: 1`): reject ranged partial fragments (P1-06).
                if p.content_changes.iter().any(|c| c.range.is_some()) {
                    return Ok(());
                }
                if let Some(last) = p.content_changes.into_iter().last() {
                    let doc = OpenDoc::new(incoming_ver, last.text);
                    let diags = doc.analysis.diagnostics.clone();
                    docs.insert(uri.clone(), doc);
                    publish_diagnostics(connection, uri, diags)?;
                }
            }
        }
        "textDocument/didSave" => {
            if let Ok(p) = serde_json::from_value::<DidSaveTextDocumentParams>(not.params) {
                let uri = p.text_document.uri;
                if let Some(text) = p.text {
                    if let Some(existing) = docs.get(&uri)
                        && existing.text == text
                    {
                        publish_diagnostics(connection, uri, existing.analysis.diagnostics.clone())?;
                    } else {
                        let ver = docs.get(&uri).map(|d| d.version).unwrap_or(0);
                        let doc = OpenDoc::new(ver, text);
                        let diags = doc.analysis.diagnostics.clone();
                        docs.insert(uri.clone(), doc);
                        publish_diagnostics(connection, uri, diags)?;
                    }
                } else if let Some(doc) = docs.get(&uri) {
                    publish_diagnostics(connection, uri, doc.analysis.diagnostics.clone())?;
                }
            }
        }
        "textDocument/didClose" => {
            if let Ok(p) = serde_json::from_value::<DidCloseTextDocumentParams>(not.params) {
                let uri = p.text_document.uri;
                docs.remove(&uri);
                publish_diagnostics(connection, uri, Vec::new())?;
            }
        }
        _ => {}
    }
    Ok(())
}

fn publish_diagnostics(
    connection: &Connection,
    uri: String,
    diagnostics: Vec<proto::Diagnostic>,
) -> Result<(), String> {
    let params = serde_json::to_value(PublishDiagnosticsParams { uri, diagnostics })
        .map_err(|e| format!("serialize diagnostics: {e}"))?;
    connection
        .sender
        .send(Message::Notification(Notification {
            method: "textDocument/publishDiagnostics".to_string(),
            params,
        }))
        .map_err(|e| format!("send diagnostics: {e}"))
}

fn dispatch_request(
    docs: &BTreeMap<String, OpenDoc>,
    caps: NegotiatedClientCaps,
    req: Request,
) -> Response {
    match req.method.as_str() {
        "textDocument/hover" => match serde_json::from_value::<TextDocumentPositionParams>(req.params) {
            Ok(p) => {
                let res = docs.get(&p.text_document.uri).and_then(|doc| {
                    hover_at_cached(&doc.text, &doc.analysis, p.position, caps.hover_markdown)
                });
                ok_response(req.id, res)
            }
            Err(e) => err_response(req.id, ErrorCode::InvalidParams, e.to_string()),
        },
        "textDocument/definition" => match serde_json::from_value::<TextDocumentPositionParams>(req.params) {
            Ok(p) => {
                let res = docs.get(&p.text_document.uri).and_then(|doc| {
                    goto_definition_cached(&p.text_document.uri, &doc.text, &doc.analysis, p.position)
                });
                ok_response(req.id, res)
            }
            Err(e) => err_response(req.id, ErrorCode::InvalidParams, e.to_string()),
        },
        "textDocument/documentSymbol" => match serde_json::from_value::<DocumentSymbolParams>(req.params) {
            Ok(p) => {
                if caps.hierarchical_document_symbol {
                    let res = docs
                        .get(&p.text_document.uri)
                        .map(|doc| document_symbols_cached(&doc.text, &doc.analysis))
                        .unwrap_or_default();
                    ok_response(req.id, res)
                } else {
                    let res = docs
                        .get(&p.text_document.uri)
                        .map(|doc| {
                            symbol_information_cached(&p.text_document.uri, &doc.text, &doc.analysis)
                        })
                        .unwrap_or_default();
                    ok_response(req.id, res)
                }
            }
            Err(e) => err_response(req.id, ErrorCode::InvalidParams, e.to_string()),
        },
        "textDocument/formatting" => match serde_json::from_value::<DocumentFormattingParams>(req.params) {
            Ok(p) => {
                let res = docs
                    .get(&p.text_document.uri)
                    .and_then(|doc| format_document(&doc.text));
                ok_response(req.id, res)
            }
            Err(e) => err_response(req.id, ErrorCode::InvalidParams, e.to_string()),
        },
        "textDocument/codeAction" => match serde_json::from_value::<CodeActionParams>(req.params) {
            Ok(p) => {
                let only = p.context.as_ref().and_then(|c| c.only.as_deref());
                let res = docs
                    .get(&p.text_document.uri)
                    .map(|doc| {
                        code_actions_cached(
                            &p.text_document.uri,
                            &doc.text,
                            &doc.analysis,
                            p.range,
                            only,
                            caps.code_action_literal_support,
                        )
                    })
                    .unwrap_or_default();
                ok_response(req.id, res)
            }
            Err(e) => err_response(req.id, ErrorCode::InvalidParams, e.to_string()),
        },
        "mneme/verifyTakeover" => match serde_json::from_value::<VerifyTakeoverParams>(req.params) {
            Ok(p) => handle_verify_takeover(req.id, p),
            Err(e) => err_response(req.id, ErrorCode::InvalidParams, e.to_string()),
        },
        _ => err_response(
            req.id,
            ErrorCode::MethodNotFound,
            format!("unsupported method `{}`", req.method),
        ),
    }
}

fn handle_verify_takeover(id: lsp_server::RequestId, p: VerifyTakeoverParams) -> Response {
    let old_prog = match load_program_auto(&p.old_path) {
        Ok(v) => v,
        Err(e) => return err_response(id, ErrorCode::InvalidParams, format!("load old: {e}")),
    };
    let new_prog = match load_program_auto(&p.new_path) {
        Ok(v) => v,
        Err(e) => return err_response(id, ErrorCode::InvalidParams, format!("load new: {e}")),
    };
    // Strict read-only open: NEVER creates files, changes WAL mode, or modifies tables (P0-09!).
    let mut ledger = match Ledger::open_existing_read_only(&PathBuf::from(&p.ledger_path)) {
        Ok(v) => v,
        Err(e) => return err_response(id, ErrorCode::InvalidParams, format!("open ledger: {e:?}")),
    };
    let epistemic_ctx = match (p.target_effect, p.query_effect) {
        (Some(te), Some(qe)) => Some(EpistemicContext::for_snapshot(
            EffectId(te),
            EffectId(qe),
            p.items,
        )),
        (None, None) => None,
        _ => {
            return err_response(
                id,
                ErrorCode::InvalidParams,
                "`target_effect` and `query_effect` must be provided together".to_string(),
            );
        }
    };
    let report = verify_takeover(
        &old_prog,
        &new_prog,
        &p.args,
        &mut ledger,
        &p.instance_id,
        epistemic_ctx.as_ref(),
    );
    ok_response(id, report)
}

fn ok_response<T: serde::Serialize>(id: lsp_server::RequestId, val: T) -> Response {
    match serde_json::to_value(val) {
        Ok(result) => Response::new_ok(id, result),
        Err(e) => err_response(id, ErrorCode::InternalError, e.to_string()),
    }
}

fn err_response(id: lsp_server::RequestId, code: ErrorCode, message: String) -> Response {
    Response::new_err(id, code as i32, message)
}
