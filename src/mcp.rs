//! M8 Zero-Dependency Pure-Sync Stdio MCP Server (`mneme mcp`).
//!
//! Speaks standard Model Context Protocol (JSON-RPC 2.0 over newline-delimited JSON on stdio)
//! with ZERO additional crates (no tokio, no async runtime). Exposes Mneme's deterministic
//! verification, explanation, blame, lossless `.mn` source patching, and non-destructive simulation
//! tools directly to AI coding agents.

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
        if let Some(resp) = handle_rpc_request(&req) {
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

fn handle_rpc_request(req: &Value) -> Option<Value> {
    let id = req.get("id").cloned();
    let method = req.get("method").and_then(Value::as_str).unwrap_or("");
    let params = req.get("params").cloned().unwrap_or(Value::Null);

    // Notifications (no `id`) receive no JSON-RPC response
    let id = id?;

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
            let name = params.get("name").and_then(Value::as_str).unwrap_or("");
            let args = params
                .get("arguments")
                .cloned()
                .unwrap_or_else(|| json!({}));
            let (payload, is_error) = match dispatch_tool(name, &args) {
                Ok(v) => (v, false),
                Err(msg) => (json!({ "error": msg }), true),
            };
            let text = serde_json::to_string_pretty(&payload)
                .unwrap_or_else(|e| format!("{{\"error\":\"serialize failed: {e}\"}}"));
            Some(rpc_ok(
                id,
                json!({
                    "content": [{ "type": "text", "text": text }],
                    "isError": is_error,
                }),
            ))
        }
        other => Some(rpc_error(id, -32601, format!("method not found: `{other}`"))),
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
            "description": "Apply lossless `rowan` CST source surgery directly on `.mn` text, returning formatted source and validated BLAKE3 receipt (pure in-memory).",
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

fn dispatch_tool(name: &str, args: &Value) -> Result<Value, String> {
    match name {
        "mneme_check" => {
            let src = if let Some(s) = args.get("source").and_then(Value::as_str) {
                s.to_string()
            } else if let Some(p) = args.get("path").and_then(Value::as_str) {
                std::fs::read_to_string(p).map_err(|e| format!("read `{p}`: {e}"))?
            } else {
                return Err("`mneme_check` requires either `source` or `path`".to_string());
            };
            let report = check_mneme(&src);
            serde_json::to_value(&report).map_err(|e| e.to_string())
        }
        "mneme_fmt" => {
            let src = args
                .get("source")
                .and_then(Value::as_str)
                .ok_or_else(|| "`mneme_fmt` requires string `source`".to_string())?;
            match format_mneme(src) {
                Ok(formatted) => Ok(json!({ "ok": true, "formatted": formatted })),
                Err(diagnostics) => Ok(json!({ "ok": false, "diagnostics": diagnostics })),
            }
        }
        "mneme_explain" => {
            let prog_path = args
                .get("program")
                .and_then(Value::as_str)
                .ok_or_else(|| "`mneme_explain` requires `program`".to_string())?;
            let prog = load_program_auto(prog_path)?;
            let ledger_opt = match args.get("ledger").and_then(Value::as_str) {
                Some(p) => Some(
                    Ledger::open_existing_read_only(&PathBuf::from(p))
                        .map_err(|e| format!("open ledger `{p}`: {e}"))?,
                ),
                None => None,
            };
            let inst = args.get("instance").and_then(Value::as_str);
            let ret = args
                .get("retirement")
                .and_then(Value::as_str)
                .map(|s| EffectId(s.to_string()));
            let rep = run_explain_slice(&prog, ledger_opt.as_ref(), inst, ret.as_ref())
                .map_err(|e| format!("explain failed: {e}"))?;
            serde_json::to_value(&rep).map_err(|e| e.to_string())
        }
        "mneme_verify" => {
            let old_p = args
                .get("old")
                .and_then(Value::as_str)
                .ok_or_else(|| "`mneme_verify` requires `old`".to_string())?;
            let new_p = args
                .get("new")
                .and_then(Value::as_str)
                .ok_or_else(|| "`mneme_verify` requires `new`".to_string())?;
            let ledger_p = args
                .get("ledger")
                .and_then(Value::as_str)
                .ok_or_else(|| "`mneme_verify` requires `ledger`".to_string())?;
            let instance = args
                .get("instance")
                .and_then(Value::as_str)
                .ok_or_else(|| "`mneme_verify` requires `instance`".to_string())?;
            let old_prog = load_program_auto(old_p)?;
            let new_prog = load_program_auto(new_p)?;
            let wf_args: Vec<Val> = match args.get("args") {
                Some(v) => serde_json::from_value(v.clone())
                    .map_err(|e| format!("invalid `args`: {e}"))?,
                None => Vec::new(),
            };
            let mut db = Ledger::open_existing_read_only(&PathBuf::from(ledger_p))
                .map_err(|e| format!("open ledger `{ledger_p}`: {e}"))?;
            let te = args.get("target_effect").and_then(Value::as_str);
            let qe = args.get("query_effect").and_then(Value::as_str);
            let items: Option<Vec<String>> = match args.get("items") {
                Some(v) => Some(
                    serde_json::from_value(v.clone())
                        .map_err(|e| format!("invalid `items`: {e}"))?,
                ),
                None => None,
            };
            if (te.is_some() || qe.is_some() || items.is_some())
                && (te.is_none() || qe.is_none() || items.is_none())
            {
                return Err(
                    "`target_effect`, `query_effect`, and `items` must be provided together"
                        .to_string(),
                );
            }
            let epi = match (te, qe, items) {
                (Some(t), Some(q), Some(ks)) => Some(EpistemicContext::for_snapshot(
                    EffectId(t.to_string()),
                    EffectId(q.to_string()),
                    ks,
                )),
                _ => None,
            };
            let rep = verify_takeover(&old_prog, &new_prog, &wf_args, &mut db, instance, epi.as_ref());
            serde_json::to_value(&rep).map_err(|e| e.to_string())
        }
        "mneme_blame" => {
            let ledger_p = args
                .get("ledger")
                .and_then(Value::as_str)
                .ok_or_else(|| "`mneme_blame` requires `ledger`".to_string())?;
            let instance = args
                .get("instance")
                .and_then(Value::as_str)
                .ok_or_else(|| "`mneme_blame` requires `instance`".to_string())?;
            let op_key = args.get("op_key").and_then(Value::as_str);
            let mut db = Ledger::open_existing_read_only(&PathBuf::from(ledger_p))
                .map_err(|e| format!("open ledger `{ledger_p}`: {e}"))?;
            let rep = run_blame(&mut db, instance, op_key)
                .map_err(|e| format!("blame failed: {e}"))?;
            serde_json::to_value(&rep).map_err(|e| e.to_string())
        }
        "mneme_patch_source" => {
            let src = args
                .get("source")
                .and_then(Value::as_str)
                .ok_or_else(|| "`mneme_patch_source` requires string `source`".to_string())?;
            let ops_val = args
                .get("operations")
                .ok_or_else(|| "`mneme_patch_source` requires array `operations`".to_string())?;
            let spec = SourcePatchSpec {
                operations: serde_json::from_value(ops_val.clone())
                    .map_err(|e| format!("invalid `operations`: {e}"))?,
            };
            match apply_source_patch(src, &spec) {
                Ok((patched_source, receipt)) => Ok(json!({
                    "ok": true,
                    "patched_source": patched_source,
                    "receipt": receipt,
                })),
                Err(errors) => Err(errors.join("; ")),
            }
        }
        "mneme_simulate" => {
            let prog_str = args
                .get("program")
                .and_then(Value::as_str)
                .ok_or_else(|| "`mneme_simulate` requires `program`".to_string())?;
            let instance = args
                .get("instance")
                .and_then(Value::as_str)
                .ok_or_else(|| "`mneme_simulate` requires `instance`".to_string())?;
            let inline = args.get("inline").and_then(Value::as_bool).unwrap_or(false);
            let prog = if inline {
                compile_mneme(prog_str).map_err(|rep| {
                    serde_json::to_string_pretty(&rep).unwrap_or_else(|_| format!("{rep:?}"))
                })?
            } else {
                load_program_auto(prog_str)?
            };
            let wf_args: Vec<Val> = match args.get("args") {
                Some(v) => serde_json::from_value(v.clone())
                    .map_err(|e| format!("invalid `args`: {e}"))?,
                None => Vec::new(),
            };
            let faults: FaultSchedule = match args.get("faults") {
                Some(v) => serde_json::from_value(v.clone())
                    .map_err(|e| format!("invalid `faults`: {e}"))?,
                None => FaultSchedule::default(),
            };
            // Always simulate in an isolated in-memory clone so MCP never mutates disk ledgers!
            let mut mem_db = match args.get("ledger").and_then(Value::as_str) {
                Some(p) => {
                    let mut ro = Ledger::open_existing_read_only(&PathBuf::from(p))
                        .map_err(|e| format!("open ledger `{p}`: {e}"))?;
                    let bundle = ro
                        .capture_verification_snapshot(instance)
                        .map_err(|e| format!("snapshot `{instance}`: {e}"))?;
                    Ledger::clone_from_snapshot_bundle(&bundle)
                        .map_err(|e| format!("clone snapshot to memory: {e}"))?
                }
                None => Ledger::open_in_memory().map_err(|e| format!("open memory db: {e}"))?,
            };
            let rep = run_simulate_cli(&prog, &mut mem_db, instance, wf_args, faults, 100)?;
            serde_json::to_value(&rep).map_err(|e| e.to_string())
        }
        other => Err(format!("unknown MCP tool `{other}`")),
    }
}
