//! Minimal pure-sync MCP JSON-RPC 2.0 stdio client & mock tool server transport for Gate-0.
//!
//! Uses `process-wrap` (`JobObject` on Windows / `ProcessGroup` on Unix + `KillOnDrop`) so
//! spawned upstream MCP tool processes are always reaped cleanly without async runtime bloat.

use crate::gate0::oracle::{ExternalTruthOracle, WireOutcome};
use process_wrap::std::{ChildWrapper, CommandWrap, KillOnDrop};
use serde_json::{Value, json};
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::process::{Command, Stdio};

pub const GATE0_MCP_PROTOCOL_VERSION: &str = "2025-03-26";
pub const GATE0_MAX_LINE_BYTES: usize = 2 * 1024 * 1024;

/// Synchronous stdio MCP Client connected to a spawned upstream MCP server child process.
pub struct StdioMcpClient {
    _child: Box<dyn ChildWrapper>,
    writer: BufWriter<std::process::ChildStdin>,
    reader: BufReader<std::process::ChildStdout>,
    next_id: u64,
}

impl StdioMcpClient {
    /// Spawn an upstream stdio MCP tool server process with OS process-group/job reaping
    /// and perform the standard MCP `initialize` + `notifications/initialized` handshake.
    pub fn spawn(program: &str, args: &[&str]) -> Result<Self, String> {
        let mut cmd = Command::new(program);
        cmd.args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null());

        let mut wrap = CommandWrap::from(cmd);
        #[cfg(windows)]
        {
            use process_wrap::std::JobObject;
            wrap.wrap(JobObject);
        }
        #[cfg(unix)]
        {
            use process_wrap::std::ProcessGroup;
            wrap.wrap(ProcessGroup::leader());
        }
        wrap.wrap(KillOnDrop);

        let mut child = wrap
            .spawn()
            .map_err(|e| format!("spawn upstream MCP `{program}`: {e}"))?;
        let stdin = child
            .stdin()
            .take()
            .ok_or_else(|| "upstream MCP child missing stdin".to_string())?;
        let stdout = child
            .stdout()
            .take()
            .ok_or_else(|| "upstream MCP child missing stdout".to_string())?;

        let mut client = Self {
            _child: child,
            writer: BufWriter::new(stdin),
            reader: BufReader::new(stdout),
            next_id: 1,
        };
        client.handshake()?;
        Ok(client)
    }

    fn handshake(&mut self) -> Result<(), String> {
        let _init = self.send_request(
            "initialize",
            json!({
                "protocolVersion": GATE0_MCP_PROTOCOL_VERSION,
                "capabilities": {},
                "clientInfo": { "name": "mneme-gate0-proxy", "version": "0.1.0" }
            }),
        )?;
        self.send_notification("notifications/initialized", json!({}))?;
        Ok(())
    }

    pub fn list_tools(&mut self) -> Result<Value, String> {
        self.send_request("tools/list", json!({}))
    }

    pub fn call_tool(&mut self, name: &str, arguments: &Value) -> Result<Value, String> {
        self.send_request(
            "tools/call",
            json!({
                "name": name,
                "arguments": arguments,
            }),
        )
    }

    fn send_notification(&mut self, method: &str, params: Value) -> Result<(), String> {
        let msg = json!({
            "jsonrpc": "2.0",
            "method": method,
            "params": params,
        });
        write_ndjson_line(&mut self.writer, &msg)
    }

    fn send_request(&mut self, method: &str, params: Value) -> Result<Value, String> {
        let id = self.next_id;
        self.next_id += 1;
        let req = json!({
            "jsonrpc": "2.0",
            "id": id,
            "method": method,
            "params": params,
        });
        write_ndjson_line(&mut self.writer, &req)?;

        let resp = read_ndjson_line(&mut self.reader)?
            .ok_or_else(|| format!("upstream MCP closed stdout while waiting for `{method}`"))?;
        if let Some(err) = resp.get("error") {
            return Err(format!("upstream MCP error on `{method}`: {err}"));
        }
        resp.get("result")
            .cloned()
            .ok_or_else(|| format!("upstream MCP response missing `result`: {resp}"))
    }
}

/// Serve a local stdio MCP mock server backed by `ExternalTruthOracle`.
/// Used by `examples/gate0_mcp_tool.rs` and in-process wire tests.
pub fn serve_oracle_mcp_io<R: BufRead, W: Write>(
    mut reader: R,
    mut writer: W,
    oracle: &mut ExternalTruthOracle,
) -> Result<(), String> {
    while let Some(req) = read_ndjson_line(&mut reader)? {
        let Some(obj) = req.as_object() else {
            continue;
        };
        let Some(id) = obj.get("id").cloned() else {
            // Notification (no response)
            continue;
        };
        let method = obj.get("method").and_then(Value::as_str).unwrap_or("");
        let params = obj.get("params").cloned().unwrap_or(Value::Null);

        let resp = match method {
            "initialize" => json!({
                "jsonrpc": "2.0",
                "id": id,
                "result": {
                    "protocolVersion": GATE0_MCP_PROTOCOL_VERSION,
                    "capabilities": { "tools": { "listChanged": false } },
                    "serverInfo": { "name": "gate0-oracle-mcp", "version": "0.1.0" }
                }
            }),
            "ping" => json!({ "jsonrpc": "2.0", "id": id, "result": {} }),
            "tools/list" => json!({
                "jsonrpc": "2.0",
                "id": id,
                "result": {
                    "tools": [
                        { "name": "pay.charge", "description": "Charge customer payment" },
                        { "name": "pay.query", "description": "Query payment state" },
                        { "name": "pay.refund", "description": "Refund captured payment" },
                        { "name": "pay.void", "description": "Void authorized payment" },
                        { "name": "inv.reserve", "description": "Reserve SKU inventory" },
                        { "name": "inv.release", "description": "Release SKU inventory" },
                        { "name": "inv.query", "description": "Query inventory state" },
                        { "name": "notify.send", "description": "Send irreversible order notification" }
                    ]
                }
            }),
            "tools/call" => {
                let name = params.get("name").and_then(Value::as_str).unwrap_or("");
                let args = params.get("arguments").cloned().unwrap_or_else(|| json!({}));
                match oracle.call_tool(name, &args) {
                    WireOutcome::Ok(v) => json!({
                        "jsonrpc": "2.0",
                        "id": id,
                        "result": {
                            "content": [{ "type": "text", "text": v.to_string() }],
                            "isError": false
                        }
                    }),
                    WireOutcome::TransportLostAck(msg) => json!({
                        "jsonrpc": "2.0",
                        "id": id,
                        "error": { "code": -32001, "message": format!("TRANSPORT_LOST_ACK: {msg}") }
                    }),
                    WireOutcome::UpstreamError { code, message } => json!({
                        "jsonrpc": "2.0",
                        "id": id,
                        "result": {
                            "content": [{ "type": "text", "text": json!({ "code": code, "message": message }).to_string() }],
                            "isError": true
                        }
                    }),
                }
            }
            other => json!({
                "jsonrpc": "2.0",
                "id": id,
                "error": { "code": -32601, "message": format!("method not found: `{other}`") }
            }),
        };
        write_ndjson_line(&mut writer, &resp)?;
    }
    Ok(())
}

pub fn write_ndjson_line<W: Write>(writer: &mut W, value: &Value) -> Result<(), String> {
    let line = serde_json::to_string(value).map_err(|e| format!("serialize JSON-RPC: {e}"))?;
    writeln!(writer, "{line}").map_err(|e| format!("write JSON-RPC: {e}"))?;
    writer.flush().map_err(|e| format!("flush JSON-RPC: {e}"))
}

pub fn read_ndjson_line<R: BufRead>(reader: &mut R) -> Result<Option<Value>, String> {
    let mut buf = Vec::with_capacity(512);
    loop {
        let chunk = reader
            .fill_buf()
            .map_err(|e| format!("read JSON-RPC line: {e}"))?;
        if chunk.is_empty() {
            if buf.is_empty() {
                return Ok(None);
            }
            break;
        }
        if let Some(pos) = chunk.iter().position(|&b| b == b'\n') {
            let take = pos + 1;
            if buf.len() + take > GATE0_MAX_LINE_BYTES {
                return Err(format!("JSON-RPC frame exceeds {GATE0_MAX_LINE_BYTES} bytes"));
            }
            buf.extend_from_slice(&chunk[..take]);
            reader.consume(take);
            break;
        } else {
            let len = chunk.len();
            if buf.len() + len > GATE0_MAX_LINE_BYTES {
                return Err(format!("JSON-RPC frame exceeds {GATE0_MAX_LINE_BYTES} bytes"));
            }
            buf.extend_from_slice(chunk);
            reader.consume(len);
        }
    }
    let s = std::str::from_utf8(&buf)
        .map_err(|e| format!("invalid UTF-8 JSON-RPC frame: {e}"))?
        .trim();
    if s.is_empty() {
        return Ok(None);
    }
    let v: Value =
        serde_json::from_str(s).map_err(|e| format!("parse JSON-RPC frame `{s}`: {e}"))?;
    Ok(Some(v))
}
