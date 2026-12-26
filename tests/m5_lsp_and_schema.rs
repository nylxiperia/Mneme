//! M5 Integration Suite Part 1:
//! - Synchronous LSP Server over `lsp_server::Connection::memory()` (full lifecycle + diagnostics +
//!   Outcome QuickFix + formatting + hover + go-to-definition + documentSymbol + `mneme/verifyTakeover`)
//! - Real subprocess `mneme lsp` binary stdio Content-Length framing verification on Windows
//! - Draft 2020-12 JSON Schema export (`mneme schema`) & `lexopt` strict CLI flag validation

use lsp_server::{Connection, Message, Notification, Request, RequestId};
use mneme::ir::Val;
use mneme::ledger::Ledger;
use mneme::lsp::proto::{TextEdit, Utf16LineIndex};
use mneme::lsp::serve_connection;
use mneme::sim::{FaultSchedule, FaultTarget, SimHandler, SimWorld};
use mneme::syntax::{compile_mneme, format_mneme};
use serde_json::{Value, json};
use std::io::{BufRead, BufReader, Write};
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::thread;

fn mneme_exe() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_mneme"))
}

const INCOMPLETE_OUTCOME_MN: &str = r#"artifact "lsp-demo";
effect "billing.charge" external_write {
version: 2,
dedup: idempotent_by("key", 60000),
}
pure fn make_key(id) { concat("k-", id) }
workflow main(id) {
let k = make_key(id);
perform @s_charge "billing.charge"(id, { key: k }) -> out;
match out {
Committed(v) => return Ok(v);
Failed(e) => return Err(e);
}
}
frozen_vow "vow:lsp" {
safety at_most_once("billing.charge");
}
"#;

fn send_req(client: &Connection, id: i32, method: &str, params: Value) -> Value {
    client
        .sender
        .send(Message::Request(Request {
            id: RequestId::from(id),
            method: method.to_string(),
            params,
        }))
        .expect("send req");
    loop {
        match client.receiver.recv().expect("recv resp") {
            Message::Response(resp) => {
                assert_eq!(resp.id, RequestId::from(id));
                return resp.response_result.expect("unexpected LSP error");
            }
            Message::Notification(_) => continue,
            Message::Request(r) => panic!("unexpected server request: {r:?}"),
        }
    }
}

fn recv_diagnostics(client: &Connection) -> Value {
    loop {
        match client.receiver.recv().expect("recv diag") {
            Message::Notification(n) if n.method == "textDocument/publishDiagnostics" => {
                return n.params;
            }
            _ => continue,
        }
    }
}

#[test]
fn m5_lsp_in_memory_full_lifecycle_diagnostics_quickfix_fmt_hover_def_symbols_and_verify() {
    let (server_conn, client_conn) = Connection::memory();
    let server_thread = thread::spawn(move || serve_connection(&server_conn));

    // 1. Initialize handshake advertising full LSP 3.17 client capabilities
    let init_res = send_req(
        &client_conn,
        1,
        "initialize",
        json!({
            "capabilities": {
                "textDocument": {
                    "hover": { "contentFormat": ["markdown", "plaintext"] },
                    "documentSymbol": { "hierarchicalDocumentSymbolSupport": true },
                    "codeAction": {
                        "codeActionLiteralSupport": {
                            "codeActionKind": { "valueSet": ["quickfix", "source.fixAll"] }
                        }
                    }
                }
            }
        }),
    );
    assert_eq!(init_res["capabilities"]["hoverProvider"], true);
    assert_eq!(init_res["capabilities"]["documentFormattingProvider"], true);
    assert_eq!(init_res["capabilities"]["definitionProvider"], true);
    client_conn
        .sender
        .send(Message::Notification(Notification {
            method: "initialized".to_string(),
            params: json!({}),
        }))
        .expect("send initialized");

    // 2. didOpen with incomplete Outcome match -> MUST publish MN-STATIC diagnostic!
    let uri = "file:///demo.mn";
    client_conn
        .sender
        .send(Message::Notification(Notification {
            method: "textDocument/didOpen".to_string(),
            params: json!({
                "textDocument": {
                    "uri": uri,
                    "languageId": "mneme",
                    "version": 1,
                    "text": INCOMPLETE_OUTCOME_MN,
                }
            }),
        }))
        .expect("didOpen");

    let diag1 = recv_diagnostics(&client_conn);
    let dlist = diag1["diagnostics"].as_array().expect("diag array");
    assert!(
        dlist.iter().any(|d| d["code"] == "MN-STATIC"
            && d["message"].as_str().unwrap_or("").contains("Unknown")),
        "missing Unknown arm must be diagnosed: {diag1}"
    );

    // 3. codeAction -> MUST offer Outcome QuickFix inserting missing `Unknown(op_ref)` arm!
    let actions = send_req(
        &client_conn,
        2,
        "textDocument/codeAction",
        json!({
            "textDocument": { "uri": uri },
            "range": {
                "start": { "line": 9, "character": 0 },
                "end": { "line": 13, "character": 1 }
            }
        }),
    );
    let qf = actions
        .as_array()
        .expect("actions array")
        .iter()
        .find(|a| {
            a["title"]
                .as_str()
                .unwrap_or("")
                .contains("Add missing Outcome arm(s): Unknown")
        })
        .expect("Outcome QuickFix must be offered");
    let edits = qf["edit"]["changes"][uri].as_array().expect("qf edits");
    assert_eq!(edits.len(), 1);
    let insert_text = edits[0]["newText"].as_str().expect("newText");
    assert!(insert_text.contains("Unknown(op_ref)"));

    // Apply actual UTF-16 TextEdit -> didChange -> MUST drop to 0 diagnostics! (P2-02!)
    let edit_obj: TextEdit = serde_json::from_value(edits[0].clone()).expect("TextEdit");
    let fixed_src = Utf16LineIndex::new(INCOMPLETE_OUTCOME_MN)
        .apply_text_edit(INCOMPLETE_OUTCOME_MN, &edit_obj);

    client_conn
        .sender
        .send(Message::Notification(Notification {
            method: "textDocument/didChange".to_string(),
            params: json!({
                "textDocument": { "uri": uri, "version": 2 },
                "contentChanges": [{ "text": fixed_src }]
            }),
        }))
        .expect("didChange");
    let diag2 = recv_diagnostics(&client_conn);
    assert_eq!(
        diag2["diagnostics"].as_array().expect("diags").len(),
        0,
        "QuickFix MUST yield 0 diagnostics! got: {diag2}"
    );

    // 4. textDocument/formatting -> matches canonical `format_mneme`
    let fmt_edits = send_req(
        &client_conn,
        3,
        "textDocument/formatting",
        json!({ "textDocument": { "uri": uri } }),
    );
    let formatted_text = fmt_edits.as_array().expect("edits")[0]["newText"]
        .as_str()
        .expect("text");
    assert_eq!(formatted_text, format_mneme(&fixed_src).expect("fmt"));

    // 5. textDocument/documentSymbol -> lists effect, pure fn, workflow, frozen_vow
    let syms = send_req(
        &client_conn,
        4,
        "textDocument/documentSymbol",
        json!({ "textDocument": { "uri": uri } }),
    );
    let sym_names: Vec<&str> = syms
        .as_array()
        .expect("syms")
        .iter()
        .filter_map(|s| s["name"].as_str())
        .collect();
    assert!(sym_names.contains(&"effect \"billing.charge\""), "got {sym_names:?}");
    assert!(sym_names.contains(&"make_key"), "got {sym_names:?}");
    assert!(sym_names.contains(&"main"), "got {sym_names:?}");
    assert!(sym_names.contains(&"frozen_vow \"vow:lsp\""), "got {sym_names:?}");

    // 6. textDocument/hover on `"billing.charge"` inside `perform` (line 8)
    let hover = send_req(
        &client_conn,
        5,
        "textDocument/hover",
        json!({
            "textDocument": { "uri": uri },
            "position": { "line": 8, "character": 20 }
        }),
    );
    let md = hover["contents"]["value"].as_str().expect("hover md");
    assert!(md.contains("billing.charge") && md.contains("IdempotentBy"), "hover: {md}");

    // 7. textDocument/definition from `"billing.charge"` inside `perform` -> jumps to line 1 `effect`!
    let def = send_req(
        &client_conn,
        6,
        "textDocument/definition",
        json!({
            "textDocument": { "uri": uri },
            "position": { "line": 8, "character": 20 }
        }),
    );
    assert_eq!(def["uri"], uri);
    assert_eq!(def["range"]["start"]["line"], 1);

    // 8. Custom `mneme/verifyTakeover` request against a real SQLite WAL ledger!
    let dir = std::env::temp_dir().join(format!("mneme_m5_lsp_verify_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("mkdir");
    let v1_path = dir.join("v1.mn");
    let v2_safe_path = dir.join("v2_safe.mn");
    let db_path = dir.join("ledger.db");

    let v1_src = r#"artifact "lsp-v1";
effect "billing.query" read_only { version: 1 }
effect "billing.charge" external_write { version: 1, reconcile: "billing.query", compensate: "billing.refund" }
effect "billing.refund" external_write { version: 1, dedup: transactional("rf") }
retain_queries ["billing.query"];
retain_evidence ["o1"];
workflow main(id) {
    perform @s "billing.charge"(id, { order_id: id }) -> out;
    match out {
        Committed(v) => return Ok(v);
        Failed(e) => return Err(e);
        Unknown(_) => return Err("pending");
    }
}
on_late_event(ev, op) {
    obligation @r reconcile(op, "billing.query") -> q;
    match q {
        Ok(committed) => if committed {
            perform @rf "billing.refund"("o1", { order_id: "o1" }) -> r;
            match r {
                Committed(_) => { obligation @st settle(op) -> _; return Ok("refunded"); }
                Failed(e) => return Err(e);
                Unknown(_) => return Err("rf_unknown");
            }
        } else {
            obligation @st2 settle(op) -> _;
            return Ok("no_charge");
        }
        Err(e) => return Err(e);
    }
}
"#;
    let v2_safe_src = v1_src.replace("\"lsp-v1\"", "\"lsp-v2\"");
    std::fs::write(&v1_path, v1_src).expect("w v1");
    std::fs::write(&v2_safe_path, &v2_safe_src).expect("w v2");

    let v1_prog = compile_mneme(v1_src).expect("c v1");
    let mut ledger = Ledger::open_file(&db_path).expect("db");
    ledger
        .create_instance_for_program("inst-lsp", &v1_prog, 100)
        .expect("create");
    let mut world = SimWorld::new(100);
    let mut faults = FaultSchedule::default();
    faults
        .drop_receipt_after_commit
        .insert(FaultTarget::new("billing.charge", "o1", 1));
    world.faults = faults;
    {
        let mut h = SimHandler::new("inst-lsp", 1, &mut ledger, &mut world);
        let mut m = mneme::machine::Machine::new(&v1_prog, &mut h);
        let _ = m.run_workflow(vec![Val::Str("o1".to_string())]);
    }
    drop(ledger);

    let ver = send_req(
        &client_conn,
        7,
        "mneme/verifyTakeover",
        json!({
            "oldPath": v1_path.to_str().expect("p"),
            "newPath": v2_safe_path.to_str().expect("p"),
            "ledgerPath": db_path.to_str().expect("p"),
            "instanceId": "inst-lsp",
            "args": [{ "Str": "o1" }]
        }),
    );
    assert_eq!(ver["decision"], "Upgrade", "got {ver}");

    // 9. Clean shutdown + exit
    let _ = send_req(&client_conn, 8, "shutdown", Value::Null);
    client_conn
        .sender
        .send(Message::Notification(Notification {
            method: "exit".to_string(),
            params: Value::Null,
        }))
        .expect("exit");
    let exit_code = server_thread.join().expect("join").expect("server ok");
    assert_eq!(exit_code, 0, "orderly shutdown+exit must yield exit code 0");
    let _ = std::fs::remove_dir_all(&dir);
}

fn write_lsp_frame(w: &mut impl Write, payload: &Value) {
    let body = serde_json::to_vec(payload).expect("ser");
    write!(w, "Content-Length: {}\r\n\r\n", body.len()).expect("hdr");
    w.write_all(&body).expect("body");
    w.flush().expect("flush");
}

fn read_lsp_frame(r: &mut impl BufRead) -> Value {
    let mut content_len = 0usize;
    loop {
        let mut line = String::new();
        r.read_line(&mut line).expect("read hdr");
        if line == "\r\n" || line == "\n" {
            break;
        }
        if let Some(rest) = line.strip_prefix("Content-Length:") {
            content_len = rest.trim().parse().expect("len");
        }
    }
    assert!(content_len > 0, "expected non-zero Content-Length");
    let mut buf = vec![0u8; content_len];
    r.read_exact(&mut buf).expect("read body");
    serde_json::from_slice(&buf).expect("parse json")
}

#[test]
fn m5_lsp_real_subprocess_stdio_binary_framing_on_windows() {
    let mut child = Command::new(mneme_exe())
        .arg("lsp")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn mneme lsp");
    let mut stdin = child.stdin.take().expect("stdin");
    let mut stdout = BufReader::new(child.stdout.take().expect("stdout"));

    write_lsp_frame(
        &mut stdin,
        &json!({ "jsonrpc": "2.0", "id": 1, "method": "initialize", "params": { "capabilities": {} } }),
    );
    let init = read_lsp_frame(&mut stdout);
    assert_eq!(init["id"], 1);
    assert_eq!(init["result"]["capabilities"]["hoverProvider"], true);

    write_lsp_frame(
        &mut stdin,
        &json!({ "jsonrpc": "2.0", "method": "initialized", "params": {} }),
    );
    write_lsp_frame(
        &mut stdin,
        &json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": {
                "textDocument": {
                    "uri": "file:///bad.mn",
                    "languageId": "mneme",
                    "version": 1,
                    "text": "artifact \"a\"; workflow w() { let = 1; }"
                }
            }
        }),
    );
    let diag = read_lsp_frame(&mut stdout);
    assert_eq!(diag["method"], "textDocument/publishDiagnostics");
    assert!(!diag["params"]["diagnostics"].as_array().expect("d").is_empty());

    write_lsp_frame(
        &mut stdin,
        &json!({ "jsonrpc": "2.0", "id": 2, "method": "shutdown", "params": null }),
    );
    let shut = read_lsp_frame(&mut stdout);
    assert_eq!(shut["id"], 2);
    write_lsp_frame(
        &mut stdin,
        &json!({ "jsonrpc": "2.0", "method": "exit", "params": null }),
    );
    drop(stdin);

    let status = child.wait().expect("wait");
    assert!(status.success(), "mneme lsp exited with {status}");
}

#[test]
fn m5_schema_export_draft_2020_12_and_strict_lexopt_cli() {
    let exe = mneme_exe();

    // 1. `mneme schema --target all` produces deterministic Draft 2020-12 JSON Schema
    let out1 = Command::new(&exe)
        .args(["schema", "--target", "all"])
        .output()
        .expect("schema 1");
    assert!(out1.status.success(), "stderr: {}", String::from_utf8_lossy(&out1.stderr));
    let out2 = Command::new(&exe)
        .args(["schema", "--target=all"])
        .output()
        .expect("schema 2");
    assert!(out2.status.success());
    assert_eq!(out1.stdout, out2.stdout, "schema export MUST be 100% deterministic");

    let doc: Value = serde_json::from_slice(&out1.stdout).expect("schema json");
    assert_eq!(doc["schema_version"], "mneme.schema.v1");
    assert_eq!(doc["draft"], "https://json-schema.org/draft/2020-12/schema");
    assert!(doc["program"]["properties"]["workflow"].is_object());
    assert!(doc["worker_message"]["oneOf"].is_array() || doc["worker_message"]["anyOf"].is_array());
    assert!(doc["cli_contracts"]["mneme.verify.v1"].is_object());
    assert!(doc["cli_contracts"]["mneme.eval_bench.v1"].is_object());
    assert!(doc["surface_grammar"]["lsp_methods"].is_array());

    // 2. Strict `lexopt` rejects unknown flags and missing values across older commands too!
    for bad_args in [
        vec!["schema", "--target", "bogus"],
        vec!["blame", "--ledger", "x.db", "--instance", "i", "--bogus"],
        vec!["explain", "--slice"],
        vec!["lsp", "--extra"],
    ] {
        let r = Command::new(&exe).args(&bad_args).output().expect("bad");
        assert_eq!(
            r.status.code(),
            Some(1),
            "bad CLI args `{bad_args:?}` MUST exit 1"
        );
    }
}
