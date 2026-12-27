//! M8 Zero-Dependency Pure-Sync Stdio MCP Server (`mneme mcp`).
//!
//! Speaks Model Context Protocol 2025-03-26 (JSON-RPC 2.0 over newline-delimited JSON on stdio,
//! including JSON-RPC batch arrays, strict `jsonrpc: "2.0"` & non-null request `id` validation,
//! and standard `-32602` protocol vs `isError: true` tool error separation) with ZERO extra crates.

use crate::cli_m3::{run_blame, run_explain_slice, run_simulate_cli};
use crate::ir::{EffectId, Val};
use crate::ledger::Ledger;
use crate::sim::FaultSchedule;
use crate::syntax::{
    SourcePatchSpec, apply_source_patch, check_mneme, compile_mneme, format_mneme,
    load_program_auto,
};
use crate::verify::{EpistemicContext, verify_takeover};
use serde_json::{Value, json};
use std::io::{self, BufRead, BufReader, BufWriter, Write};
use std::path::PathBuf;

pub const MCP_PROTOCOL_VERSION: &str = "2025-03-26";
pub const MAX_MCP_LINE_BYTES: usize = 2 * 1024 * 1024;

/// Serve MCP JSON-RPC 2.0 NDJSON over stdio until EOF.
pub fn run_mcp_stdio() -> Result<(), String> {
    let stdin = io::stdin();
    let stdout = io::stdout();
    serve_mcp_io(BufReader::new(stdin.lock()), BufWriter::new(stdout.lock()))
}

/// Testable generic MCP JSON-RPC 2.0 loop over arbitrary `BufRead` / `Write`.
pub fn serve_mcp_io<R: BufRead, W: Write>(mut reader: R, mut writer: W) -> Result<(), String> {
    let mut buf: Vec<u8> = Vec::with_capacity(4096);
    loop {
        buf.clear();
        let mut exceeded = false;
        let mut eof = false;
        loop {
            let slice = reader
                .fill_buf()
                .map_err(|e| format!("mcp read stdin: {e}"))?;
            if slice.is_empty() {
                eof = true;
                break;
            }
            if let Some(pos) = slice.iter().position(|&b| b == b'\n') {
                let take = pos + 1;
                if buf.len() + take > MAX_MCP_LINE_BYTES {
                    exceeded = true;
                } else {
                    buf.extend_from_slice(&slice[..take]);
                }
                reader.consume(take);
                break;
            } else {
                let len = slice.len();
                if buf.len() + len > MAX_MCP_LINE_BYTES {
                    exceeded = true;
                } else {
                    buf.extend_from_slice(slice);
                }
                reader.consume(len);
            }
        }
        if eof && buf.is_empty() {
            return Ok(());
        }
        if exceeded {
            write_rpc_line(
                &mut writer,
                &rpc_error(
                    Value::Null,
                    -32600,
                    format!("MCP frame exceeds {MAX_MCP_LINE_BYTES} bytes"),
                ),
            )?;
            continue;
        }
        let line = match std::str::from_utf8(&buf) {
            Ok(s) => s.trim(),
            Err(e) => {
                write_rpc_line(
                    &mut writer,
                    &rpc_error(Value::Null, -32700, format!("invalid UTF-8: {e}")),
                )?;
                continue;
            }
        };
        if line.is_empty() {
            continue;
        }
        let req: Value = match serde_json::from_str(line) {
            Ok(v) => v,
            Err(e) => {
                write_rpc_line(
                    &mut writer,
                    &rpc_error(Value::Null, -32700, format!("parse error: {e}")),
                )?;
                continue;
            }
        };
        if let Some(resp) = handle_rpc_message(&req) {
            write_rpc_line(&mut writer, &resp)?;
        }
    }
}

fn write_rpc_line<W: Write>(writer: &mut W, val: &Value) -> Result<(), String> {
    let s = serde_json::to_string(val).map_err(|e| format!("mcp serialize: {e}"))?;
    writeln!(writer, "{s}").map_err(|e| format!("mcp write: {e}"))?;
    writer.flush().map_err(|e| format!("mcp flush: {e}"))
}

fn rpc_ok(id: Value, result: Value) -> Value {
    json!({
        "jsonrpc": "2.0",
        "id": id,
        "result": result,
    })
}

fn rpc_error(id: Value, code: i64, message: impl Into<String>) -> Value {
    json!({
        "jsonrpc": "2.0",
        "id": id,
        "error": {
            "code": code,
            "message": message.into(),
        }
    })
}

/// Handle either a single JSON-RPC 2.0 object or a JSON-RPC 2.0 batch array (closes C-P1-03!).
fn handle_rpc_message(msg: &Value) -> Option<Value> {
    match msg {
        Value::Array(items) => {
            if items.is_empty() {
                return Some(rpc_error(Value::Null, -32600, "Invalid Request: empty batch"));
            }
            let mut responses = Vec::new();
            for item in items {
                if let Some(r) = handle_rpc_request(item) {
                    responses.push(r);
                }
            }
            if responses.is_empty() {
                None
            } else {
                Some(Value::Array(responses))
            }
        }
        Value::Object(_) => handle_rpc_request(msg),
        _ => Some(rpc_error(
            Value::Null,
            -32600,
            "Invalid Request: expected JSON object or batch array",
        )),
    }
}

enum ToolError {
    /// Invalid tool name or argument schema mismatch -> JSON-RPC `-32602 Invalid params` (closes C-P2-03!).
    InvalidParams(String),
    /// Runtime tool execution failure -> MCP tool result `{ isError: true }`.
    Execution(String),
}

fn handle_rpc_request(req: &Value) -> Option<Value> {
    let Some(obj) = req.as_object() else {
        return Some(rpc_error(
            Value::Null,
            -32600,
            "Invalid Request: batch element must be a JSON object",
        ));
    };

    // Enforce strict JSON-RPC 2.0 version and MCP non-null `id` rules (closes C-P2-02!).
    let has_id = obj.contains_key("id");
    let raw_id = obj.get("id").cloned();

    if obj.get("jsonrpc").and_then(Value::as_str) != Some("2.0") {
        let err_id = raw_id
            .filter(|v| v.is_string() || v.is_number())
            .unwrap_or(Value::Null);
        return Some(rpc_error(
            err_id,
            -32600,
            "Invalid Request: `jsonrpc` must be \"2.0\"",
        ));
    }

    let id = if has_id {
        match raw_id {
            Some(v) if v.is_string() || v.is_number() => v,
            _ => {
                return Some(rpc_error(
                    Value::Null,
                    -32600,
                    "Invalid Request: MCP request `id` must be a string or number (null forbidden)",
                ));
            }
        }
    } else {
        // Notification (no `id` key) receives no response
        return None;
    };

    let Some(method) = obj.get("method").and_then(Value::as_str) else {
        return Some(rpc_error(id, -32600, "Invalid Request: missing string `method`"));
    };
    let params = obj.get("params").cloned().unwrap_or(Value::Null);

    match method {
        "initialize" => Some(rpc_ok(
            id,
            json!({
                "protocolVersion": MCP_PROTOCOL_VERSION,
                "capabilities": {
                    "tools": { "listChanged": false }
                },
                "serverInfo": {
                    "name": "mneme",
                    "version": env!("CARGO_PKG_VERSION"),
                }
            }),
        )),
        "ping" => Some(rpc_ok(id, json!({}))),
        "tools/list" => Some(rpc_ok(id, json!({ "tools": mcp_tool_definitions() }))),
        "tools/call" => {
            let Some(p_obj) = params.as_object() else {
                return Some(rpc_error(
                    id,
                    -32602,
                    "Invalid params: `tools/call` params must be an object",
                ));
            };
            let Some(name) = p_obj.get("name").and_then(Value::as_str) else {
                return Some(rpc_error(
                    id,
                    -32602,
                    "Invalid params: `tools/call` requires string `name`",
                ));
            };
            let args = match p_obj.get("arguments") {
                None | Some(Value::Null) => json!({}),
                Some(v @ Value::Object(_)) => v.clone(),
                Some(_) => {
                    return Some(rpc_error(
                        id,
                        -32602,
                        "Invalid params: `arguments` must be a JSON object",
                    ));
                }
            };
            match dispatch_tool(name, &args) {
                Ok(v) => {
                    let text = serde_json::to_string_pretty(&v)
                        .unwrap_or_else(|e| format!("{{\"error\":\"serialize failed: {e}\"}}"));
                    Some(rpc_ok(
                        id,
                        json!({
                            "content": [{ "type": "text", "text": text }],
                            "isError": false,
                        }),
                    ))
                }
                Err(ToolError::InvalidParams(msg)) => Some(rpc_error(id, -32602, msg)),
                Err(ToolError::Execution(msg)) => {
                    let text = serde_json::to_string_pretty(&json!({ "error": msg }))
                        .unwrap_or_else(|_| format!("{{\"error\":\"{msg}\"}}"));
                    Some(rpc_ok(
                        id,
                        json!({
                            "content": [{ "type": "text", "text": text }],
                            "isError": true,
                        }),
                    ))
                }
            }
        }
        other => Some(rpc_error(id, -32601, format!("method not found: `{other}`"))),
    }
}

fn req_str<'a>(args: &'a Value, field: &str, tool: &str) -> Result<&'a str, ToolError> {
    args.get(field)
        .and_then(Value::as_str)
        .ok_or_else(|| ToolError::InvalidParams(format!("`{tool}` requires string `{field}`")))
}

fn opt_str<'a>(args: &'a Value, field: &str, tool: &str) -> Result<Option<&'a str>, ToolError> {
    match args.get(field) {
        None | Some(Value::Null) => Ok(None),
        Some(Value::String(s)) => Ok(Some(s.as_str())),
        Some(_) => Err(ToolError::InvalidParams(format!(
            "`{tool}` field `{field}` must be a string"
        ))),
    }
}

fn opt_bool(args: &Value, field: &str, tool: &str) -> Result<bool, ToolError> {
    match args.get(field) {
        None | Some(Value::Null) => Ok(false),
        Some(Value::Bool(b)) => Ok(*b),
        Some(_) => Err(ToolError::InvalidParams(format!(
            "`{tool}` field `{field}` must be a boolean"
        ))),
    }
}

pub fn mcp_tool_definitions() -> Value {
    json!([
        {
            "name": "mneme_check",
            "description": "Parse, lower, and statically validate a Mneme `.mn` source string or file path (enforcing exhaustive 3-way Outcome<T, E> handling).",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "source": { "type": "string", "description": "Inline `.mn` source code" },
                    "path": { "type": "string", "description": "Path to a `.mn` file" }
                }
            }
        },
        {
            "name": "mneme_fmt",
            "description": "Format a Mneme `.mn` source string canonically and idempotently while preserving comments.",
            "inputSchema": {
                "type": "object",
                "required": ["source"],
                "properties": {
                    "source": { "type": "string" }
                }
            }
        },
        {
            "name": "mneme_explain",
            "description": "Produce a token-budgeted semantic slice and optional retirement radar for a `.mn`/IR program against a read-only SQLite ledger.",
            "inputSchema": {
                "type": "object",
                "required": ["program"],
                "properties": {
                    "program": { "type": "string", "description": "Path to `.mn` or IR JSON file" },
                    "ledger": { "type": "string", "description": "Optional read-only SQLite ledger path" },
                    "instance": { "type": "string", "description": "Instance ID (required with ledger)" },
                    "retirement": { "type": "string", "description": "Optional effect ID to evaluate for retirement" }
                }
            }
        },
        {
            "name": "mneme_verify",
            "description": "Run L0-L4 cross-version takeover verification (read-only snapshot) with automatic L4 domain derivation from cumulative frozen vows.",
            "inputSchema": {
                "type": "object",
                "required": ["old", "new", "ledger", "instance"],
                "properties": {
                    "old": { "type": "string", "description": "Path to old `.mn` or IR JSON" },
                    "new": { "type": "string", "description": "Path to new `.mn` or IR JSON" },
                    "ledger": { "type": "string", "description": "Path to existing SQLite ledger (opened read-only)" },
                    "instance": { "type": "string" },
                    "args": { "type": "array", "description": "Optional workflow Val arguments" },
                    "target_effect": { "type": "string" },
                    "query_effect": { "type": "string" },
                    "items": { "type": "array", "items": { "type": "string" } }
                }
            }
        },
        {
            "name": "mneme_blame",
            "description": "Produce causal journal attribution for unsettled or conflicted obligations (read-only SQLite ledger).",
            "inputSchema": {
                "type": "object",
                "required": ["ledger", "instance"],
                "properties": {
                    "ledger": { "type": "string" },
                    "instance": { "type": "string" },
                    "op_key": { "type": "string" }
                }
            }
        },
        {
            "name": "mneme_patch_source",
            "description": "Apply structural `rowan` CST source surgery directly on `.mn` text, returning formatted source and validated BLAKE3 receipt (pure in-memory).",
            "inputSchema": {
                "type": "object",
                "required": ["source", "operations"],
                "properties": {
                    "source": { "type": "string" },
                    "operations": { "type": "array", "description": "Array of SourcePatchOp objects" }
                }
            }
        },
        {
            "name": "mneme_simulate",
            "description": "Run deterministic DST fault-injection simulation in an isolated in-memory clone (never mutates on-disk ledgers).",
            "inputSchema": {
                "type": "object",
                "required": ["program", "instance"],
                "properties": {
                    "program": { "type": "string", "description": "Path to `.mn` or IR JSON, or inline `.mn` when `inline` is true" },
                    "inline": { "type": "boolean" },
                    "ledger": { "type": "string", "description": "Optional existing ledger path cloned into :memory:" },
                    "instance": { "type": "string" },
                    "args": { "type": "array" },
                    "faults": { "type": "object" }
                }
            }
        }
    ])
}

fn dispatch_tool(name: &str, args: &Value) -> Result<Value, ToolError> {
    match name {
        "mneme_check" => {
            let source = opt_str(args, "source", "mneme_check")?;
            let path = opt_str(args, "path", "mneme_check")?;
            let src = match (source, path) {
                (Some(s), None) => s.to_string(),
                (None, Some(p)) => std::fs::read_to_string(p)
                    .map_err(|e| ToolError::Execution(format!("read `{p}`: {e}")))?,
                _ => {
                    return Err(ToolError::InvalidParams(
                        "`mneme_check` requires exactly one of `source` or `path`".to_string(),
                    ));
                }
            };
            let report = check_mneme(&src);
            serde_json::to_value(&report).map_err(|e| ToolError::Execution(e.to_string()))
        }
        "mneme_fmt" => {
            let src = req_str(args, "source", "mneme_fmt")?;
            match format_mneme(src) {
                Ok(formatted) => Ok(json!({ "ok": true, "formatted": formatted })),
                Err(diagnostics) => Ok(json!({ "ok": false, "diagnostics": diagnostics })),
            }
        }
        "mneme_explain" => {
            let prog_path = req_str(args, "program", "mneme_explain")?;
            let ledger_p = opt_str(args, "ledger", "mneme_explain")?;
            let inst = opt_str(args, "instance", "mneme_explain")?;
            let ret = opt_str(args, "retirement", "mneme_explain")?.map(|s| EffectId(s.to_string()));
            let prog = load_program_auto(prog_path).map_err(ToolError::Execution)?;
            let ledger_opt = match ledger_p {
                Some(p) => Some(
                    Ledger::open_existing_read_only(&PathBuf::from(p))
                        .map_err(|e| ToolError::Execution(format!("open ledger `{p}`: {e}")))?,
                ),
                None => None,
            };
            let rep = run_explain_slice(&prog, ledger_opt.as_ref(), inst, ret.as_ref())
                .map_err(|e| ToolError::Execution(format!("explain failed: {e}")))?;
            serde_json::to_value(&rep).map_err(|e| ToolError::Execution(e.to_string()))
        }
        "mneme_verify" => {
            let old_p = req_str(args, "old", "mneme_verify")?;
            let new_p = req_str(args, "new", "mneme_verify")?;
            let ledger_p = req_str(args, "ledger", "mneme_verify")?;
            let instance = req_str(args, "instance", "mneme_verify")?;
            let te = opt_str(args, "target_effect", "mneme_verify")?;
            let qe = opt_str(args, "query_effect", "mneme_verify")?;
            let items: Option<Vec<String>> = match args.get("items") {
                None | Some(Value::Null) => None,
                Some(v) => Some(
                    serde_json::from_value(v.clone())
                        .map_err(|e| ToolError::InvalidParams(format!("invalid `items`: {e}")))?,
                ),
            };
            if (te.is_some() || qe.is_some() || items.is_some())
                && (te.is_none() || qe.is_none() || items.is_none())
            {
                return Err(ToolError::InvalidParams(
                    "`target_effect`, `query_effect`, and `items` must be provided together"
                        .to_string(),
                ));
            }
            let wf_args: Vec<Val> = match args.get("args") {
                None | Some(Value::Null) => Vec::new(),
                Some(v) => serde_json::from_value(v.clone())
                    .map_err(|e| ToolError::InvalidParams(format!("invalid `args`: {e}")))?,
            };
            let old_prog = load_program_auto(old_p).map_err(ToolError::Execution)?;
            let new_prog = load_program_auto(new_p).map_err(ToolError::Execution)?;
            let mut db = Ledger::open_existing_read_only(&PathBuf::from(ledger_p))
                .map_err(|e| ToolError::Execution(format!("open ledger `{ledger_p}`: {e}")))?;
            let epi = match (te, qe, items) {
                (Some(t), Some(q), Some(ks)) => Some(EpistemicContext::for_snapshot(
                    EffectId(t.to_string()),
                    EffectId(q.to_string()),
                    ks,
                )),
                _ => None,
            };
            let rep = verify_takeover(&old_prog, &new_prog, &wf_args, &mut db, instance, epi.as_ref());
            serde_json::to_value(&rep).map_err(|e| ToolError::Execution(e.to_string()))
        }
        "mneme_blame" => {
            let ledger_p = req_str(args, "ledger", "mneme_blame")?;
            let instance = req_str(args, "instance", "mneme_blame")?;
            let op_key = opt_str(args, "op_key", "mneme_blame")?;
            let mut db = Ledger::open_existing_read_only(&PathBuf::from(ledger_p))
                .map_err(|e| ToolError::Execution(format!("open ledger `{ledger_p}`: {e}")))?;
            let rep = run_blame(&mut db, instance, op_key)
                .map_err(|e| ToolError::Execution(format!("blame failed: {e}")))?;
            serde_json::to_value(&rep).map_err(|e| ToolError::Execution(e.to_string()))
        }
        "mneme_patch_source" => {
            let src = req_str(args, "source", "mneme_patch_source")?;
            let ops_val = args.get("operations").ok_or_else(|| {
                ToolError::InvalidParams(
                    "`mneme_patch_source` requires array `operations`".to_string(),
                )
            })?;
            let spec = SourcePatchSpec {
                operations: serde_json::from_value(ops_val.clone()).map_err(|e| {
                    ToolError::InvalidParams(format!("invalid `operations`: {e}"))
                })?,
            };
            match apply_source_patch(src, &spec) {
                Ok((patched_source, receipt)) => Ok(json!({
                    "ok": true,
                    "patched_source": patched_source,
                    "receipt": receipt,
                })),
                Err(errors) => Err(ToolError::Execution(errors.join("; "))),
            }
        }
        "mneme_simulate" => {
            let prog_str = req_str(args, "program", "mneme_simulate")?;
            let instance = req_str(args, "instance", "mneme_simulate")?;
            let inline = opt_bool(args, "inline", "mneme_simulate")?;
            let ledger_p = opt_str(args, "ledger", "mneme_simulate")?;
            let wf_args: Vec<Val> = match args.get("args") {
                None | Some(Value::Null) => Vec::new(),
                Some(v) => serde_json::from_value(v.clone())
                    .map_err(|e| ToolError::InvalidParams(format!("invalid `args`: {e}")))?,
            };
            let faults: FaultSchedule = match args.get("faults") {
                None | Some(Value::Null) => FaultSchedule::default(),
                Some(v) => serde_json::from_value(v.clone())
                    .map_err(|e| ToolError::InvalidParams(format!("invalid `faults`: {e}")))?,
            };
            let prog = if inline {
                compile_mneme(prog_str).map_err(|rep| {
                    ToolError::Execution(
                        serde_json::to_string_pretty(&rep).unwrap_or_else(|_| format!("{rep:?}")),
                    )
                })?
            } else {
                load_program_auto(prog_str).map_err(ToolError::Execution)?
            };
            // Always simulate in an isolated in-memory clone so MCP never mutates disk ledgers!
            let mut mem_db = match ledger_p {
                Some(p) => {
                    let mut ro = Ledger::open_existing_read_only(&PathBuf::from(p))
                        .map_err(|e| ToolError::Execution(format!("open ledger `{p}`: {e}")))?;
                    let bundle = ro
                        .capture_verification_snapshot(instance)
                        .map_err(|e| ToolError::Execution(format!("snapshot `{instance}`: {e}")))?;
                    Ledger::clone_from_snapshot_bundle(&bundle).map_err(|e| {
                        ToolError::Execution(format!("clone snapshot to memory: {e}"))
                    })?
                }
                None => Ledger::open_in_memory()
                    .map_err(|e| ToolError::Execution(format!("open memory db: {e}")))?,
            };
            let rep = run_simulate_cli(&prog, &mut mem_db, instance, wf_args, faults, 100)
                .map_err(ToolError::Execution)?;
            serde_json::to_value(&rep).map_err(|e| ToolError::Execution(e.to_string()))
        }
        other => Err(ToolError::InvalidParams(format!(
            "unknown MCP tool `{other}`"
        ))),
    }
}
