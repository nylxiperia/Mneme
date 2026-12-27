//! M8 Integration Suite:
//! - Lossless `rowan` CST source-level `.mn` patching (`apply_source_patch` & `mneme patch *.mn -> *.mn`)
//!   preserving comments, enforcing full static validation, and rejecting unsafe Outcome-swallowing patches
//! - Pure-sync zero-dependency stdio MCP server (`serve_mcp_io` & live `mneme mcp` subprocess)
//!   testing `initialize`, `tools/list`, `mneme_check`, `mneme_fmt`, `mneme_patch_source`,
//!   `mneme_verify` (zero-flag M7 auto-L4!), `mneme_explain`, `mneme_blame`, and non-destructive `mneme_simulate`.

use mneme::ir::{EffectId, Val};
use mneme::ledger::{Ledger, PublicFactKind};
use mneme::mcp::{MCP_PROTOCOL_VERSION, serve_mcp_io};
use mneme::syntax::{SourcePatchOp, SourcePatchSpec, apply_source_patch, compile_mneme};
use serde_json::{Value, json};
use std::io::Cursor;

const BASE_MN: &str = r#"// Keep this top-level billing header comment!
artifact "m8-billing-v1";
semantics 1;
fuel 10000;

effect "billing.query" read_only { version: 1 }

effect "billing.charge" external_write {
    version: 1,
    delivery: no_auto_retry,
    dedup: idempotent_by("idemp_key", 86400000),
    reconcile: "billing.query",
    compensate: "billing.refund",
}

effect "billing.refund" external_write {
    version: 1,
    delivery: no_auto_retry,
    dedup: idempotent_by("idemp_key", 86400000),
}

retain_queries ["billing.query"];
retain_aggregate true;

pure fn make_key(order_id) {
    concat("chg:", order_id)
}

workflow checkout(order_id) {
    let k = make_key(order_id);
    perform @s_chg "billing.charge"(order_id, {
        order_id: order_id,
        idemp_key: k,
    }) -> out;
    match out {
        Committed(v) => return Ok(v);
        Failed(e) => return Err(e);
        Unknown(_op) => return Err("unknown");
    }
}

on_late_event(ev, op_ref) {
    obligation @s_settle settle(op_ref) -> _;
    return unit;
}

frozen_vow "vow:m8-v1" {
    commitment cancel_any("billing.charge", "billing.refund", ["ord-1", "ord-2"]);
}
"#;

#[test]
fn m8_lossless_cst_source_patch_preserves_comments_and_blocks_invalid_outcome() {
    let spec = SourcePatchSpec {
        operations: vec![
            SourcePatchOp::SetArtifact {
                artifact_id: "m8-billing-v2".to_string(),
            },
            SourcePatchOp::SetFuel { fuel: 25_000 },
            SourcePatchOp::SetRetainQueries { queries: vec![] },
            SourcePatchOp::SetRetainEvidence {
                keys: vec!["ord-1".to_string(), "ord-2".to_string()],
            },
            SourcePatchOp::ReplacePureFn {
                name: "make_key".to_string(),
                fn_source: r#"pure fn make_key(order_id) { concat("chg:", order_id) }"#.to_string(),
            },
            SourcePatchOp::AppendVowRule {
                rule_source: r#"safety at_most_once("billing.charge");"#.to_string(),
            },
        ],
    };

    let (patched, receipt) = apply_source_patch(BASE_MN, &spec).expect("valid source patch");
    assert_eq!(receipt.schema_version, "mneme.source_patch.v1");
    assert!(receipt.validated);
    assert_eq!(receipt.ops_applied, 6);
    assert_ne!(receipt.old_source_blake3, receipt.new_source_blake3);
    assert_ne!(receipt.old_ir_content_hash, receipt.new_ir_content_hash);
    assert!(
        patched.contains("// Keep this top-level billing header comment!"),
        "CST source patch MUST preserve top-level comments:\n{patched}"
    );
    assert!(patched.contains("artifact \"m8-billing-v2\";"));
    assert!(patched.contains("fuel 25000;"));
    assert!(patched.contains("retain_evidence [\"ord-1\", \"ord-2\"];"));
    assert!(patched.contains("safety at_most_once(\"billing.charge\");"));

    // Reject a patch that drops the `Unknown` match arm (must fail static validation atomically!)
    let bad_spec = SourcePatchSpec {
        operations: vec![SourcePatchOp::ReplaceWorkflow {
            workflow_source: r#"workflow checkout(order_id) {
                perform @s_chg "billing.charge"(order_id, { order_id: order_id, idemp_key: "k" }) -> out;
                match out {
                    Committed(v) => return Ok(v);
                    Failed(e) => return Err(e);
                }
            }"#
            .to_string(),
        }],
    };
    let bad_err = apply_source_patch(BASE_MN, &bad_spec)
        .expect_err("non-exhaustive Outcome patch must be rejected");
    assert!(
        bad_err.iter().any(|e| e.contains("Unknown")),
        "expected Outcome Unknown exhaustiveness error, got {bad_err:?}"
    );
}

#[test]
fn m8_mcp_stdio_protocol_tools_end_to_end() {
    let dir = std::env::temp_dir().join(format!("mneme_m8_mcp_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("mkdir");
    let v1_path = dir.join("v1.mn");
    let v2_path = dir.join("v2.mn");
    let db_path = dir.join("ledger.db");
    std::fs::write(&v1_path, BASE_MN).expect("write v1");

    // Create v2 retiring query via lossless source patch
    let (v2_src, _) = apply_source_patch(
        BASE_MN,
        &SourcePatchSpec {
            operations: vec![
                SourcePatchOp::SetArtifact {
                    artifact_id: "m8-billing-v2-amnesic".to_string(),
                },
                SourcePatchOp::SetRetainQueries { queries: vec![] },
            ],
        },
    )
    .expect("patch v2");
    std::fs::write(&v2_path, &v2_src).expect("write v2");

    // Seed read-only ledger for MCP verify / explain / blame / non-destructive simulate
    let v1_prog = compile_mneme(BASE_MN).expect("compile v1");
    {
        let mut ledger = Ledger::open_file(&db_path).expect("db");
        ledger
            .create_instance_for_program("inst-mcp", &v1_prog, 100)
            .expect("create");
        ledger
            .record_public_fact(
                "inst-mcp",
                1,
                None,
                Some(&EffectId("billing.charge".to_string())),
                PublicFactKind::AggregateObservation,
                &Val::record([
                    ("succeeded_count", Val::Int(1)),
                    ("total_items", Val::Int(2)),
                ]),
                110,
            )
            .expect("agg");
    }

    let requests = vec![
        json!({ "jsonrpc": "2.0", "id": 1, "method": "initialize", "params": { "protocolVersion": MCP_PROTOCOL_VERSION, "capabilities": {}, "clientInfo": { "name": "test", "version": "1" } } }),
        json!({ "jsonrpc": "2.0", "method": "notifications/initialized" }),
        json!({ "jsonrpc": "2.0", "id": 2, "method": "tools/list" }),
        json!({ "jsonrpc": "2.0", "id": 3, "method": "tools/call", "params": { "name": "mneme_check", "arguments": { "source": BASE_MN } } }),
        json!({ "jsonrpc": "2.0", "id": 4, "method": "tools/call", "params": { "name": "mneme_patch_source", "arguments": { "source": BASE_MN, "operations": [{ "op": "set_fuel", "fuel": 42000 }] } } }),
        json!({ "jsonrpc": "2.0", "id": 5, "method": "tools/call", "params": { "name": "mneme_verify", "arguments": { "old": v1_path.to_str().expect("p"), "new": v2_path.to_str().expect("p"), "ledger": db_path.to_str().expect("db"), "instance": "inst-mcp", "args": [{"Str": "ord-1"}] } } }),
        json!({ "jsonrpc": "2.0", "id": 6, "method": "tools/call", "params": { "name": "mneme_explain", "arguments": { "program": v1_path.to_str().expect("p"), "ledger": db_path.to_str().expect("db"), "instance": "inst-mcp", "retirement": "billing.query" } } }),
        json!({ "jsonrpc": "2.0", "id": 7, "method": "tools/call", "params": { "name": "mneme_blame", "arguments": { "ledger": db_path.to_str().expect("db"), "instance": "inst-mcp" } } }),
        json!({ "jsonrpc": "2.0", "id": 8, "method": "tools/call", "params": { "name": "mneme_simulate", "arguments": { "program": BASE_MN, "inline": true, "instance": "inst-sim", "args": [{"Str": "ord-1"}] } } }),
    ];
    let mut input_lines = String::new();
    for r in &requests {
        input_lines.push_str(&serde_json::to_string(r).expect("ser"));
        input_lines.push('\n');
    }

    let mut out_bytes: Vec<u8> = Vec::new();
    serve_mcp_io(Cursor::new(input_lines.as_bytes()), &mut out_bytes).expect("serve_mcp_io");
    let out_str = String::from_utf8(out_bytes).expect("utf8");
    let responses: Vec<Value> = out_str
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).expect("resp json"))
        .collect();

    // 8 requests with IDs (1 notification has no response)
    assert_eq!(responses.len(), 8, "expected 8 responses, got:\n{out_str}");
    assert_eq!(responses[0]["result"]["protocolVersion"], MCP_PROTOCOL_VERSION);
    assert_eq!(
        responses[1]["result"]["tools"].as_array().expect("tools").len(),
        7
    );

    let parse_tool_text = |resp: &Value| -> Value {
        assert_eq!(resp["result"]["isError"], false, "tool error: {resp:?}");
        let txt = resp["result"]["content"][0]["text"]
            .as_str()
            .expect("text");
        serde_json::from_str(txt).expect("tool json")
    };

    // id=3: mneme_check
    assert_eq!(parse_tool_text(&responses[2])["ok"], true);
    // id=4: mneme_patch_source
    let patched_out = parse_tool_text(&responses[3]);
    assert!(
        patched_out["patched_source"]
            .as_str()
            .expect("src")
            .contains("fuel 42000;")
    );
    // id=5: mneme_verify (zero-flag M7 auto-L4 catches amnesic v2 REJECT!)
    let ver_out = parse_tool_text(&responses[4]);
    assert!(
        ver_out["decision"]["Reject"].is_object(),
        "MCP zero-flag verify must REJECT amnesic v2, got: {ver_out:?}"
    );
    // id=6: mneme_explain
    let exp_out = parse_tool_text(&responses[5]);
    assert_eq!(
        exp_out["retirement_radar"]["safe_to_retire_without_migration"],
        false
    );
    // id=7: mneme_blame
    assert_eq!(parse_tool_text(&responses[6])["instance_id"], "inst-mcp");
    // id=8: mneme_simulate (non-destructive in-memory)
    assert_eq!(parse_tool_text(&responses[7])["instance_id"], "inst-sim");

    let _ = std::fs::remove_dir_all(&dir);
}

#[cfg(feature = "cli")]
#[test]
fn m8_cli_source_patch_mn_to_mn_and_mcp_subprocess() {
    use std::io::Write;
    use std::process::{Command, Stdio};

    let exe = env!("CARGO_BIN_EXE_mneme");
    let dir = std::env::temp_dir().join(format!("mneme_m8_cli_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("mkdir");
    let in_mn = dir.join("in.mn");
    let out_mn = dir.join("out.mn");
    let spec_json = dir.join("spec.json");
    std::fs::write(&in_mn, BASE_MN).expect("write in.mn");
    std::fs::write(
        &spec_json,
        serde_json::to_string_pretty(&SourcePatchSpec {
            operations: vec![SourcePatchOp::SetArtifact {
                artifact_id: "m8-cli-patched".to_string(),
            }],
        })
        .expect("ser"),
    )
    .expect("write spec");

    let p_out = Command::new(exe)
        .args([
            "patch",
            "--program",
            in_mn.to_str().expect("p"),
            "--spec",
            spec_json.to_str().expect("s"),
            "--out",
            out_mn.to_str().expect("o"),
        ])
        .output()
        .expect("mneme patch .mn");
    assert!(
        p_out.status.success(),
        "cli source patch failed: {}",
        String::from_utf8_lossy(&p_out.stderr)
    );
    let receipt: Value = serde_json::from_slice(&p_out.stdout).expect("receipt");
    assert_eq!(receipt["schema_version"], "mneme.source_patch.v1");
    let out_src = std::fs::read_to_string(&out_mn).expect("read out.mn");
    assert!(out_src.contains("artifact \"m8-cli-patched\";"));
    assert!(out_src.contains("// Keep this top-level billing header comment!"));

    // Live `mneme mcp` subprocess initialize + ping round-trip
    let mut child = Command::new(exe)
        .arg("mcp")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn mneme mcp");
    {
        let stdin = child.stdin.as_mut().expect("stdin");
        writeln!(
            stdin,
            r#"{{"jsonrpc":"2.0","id":1,"method":"initialize","params":{{}}}}"#
        )
        .expect("write init");
        writeln!(stdin, r#"{{"jsonrpc":"2.0","id":2,"method":"ping"}}"#).expect("write ping");
    }
    let mcp_out = child.wait_with_output().expect("wait mcp");
    assert!(mcp_out.status.success());
    let lines: Vec<Value> = String::from_utf8_lossy(&mcp_out.stdout)
        .lines()
        .map(|l| serde_json::from_str(l).expect("json"))
        .collect();
    assert_eq!(lines.len(), 2);
    assert_eq!(lines[0]["result"]["serverInfo"]["name"], "mneme");
    assert_eq!(lines[1]["id"], 2);

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn m8_audit_duplicate_retains_snippet_validation_and_real_ir_diff() {
    // C-P1-01: Duplicate retain_queries & retain_evidence declarations must ALL be cleaned and verified!
    let dup_src = BASE_MN.replace(
        "retain_queries [\"billing.query\"];",
        "retain_queries [\"billing.query\"];\nretain_queries [\"billing.query\"];\nretain_evidence [\"ord-1\"];\nretain_evidence [\"ord-2\"];",
    );
    let (patched, receipt) = apply_source_patch(
        &dup_src,
        &SourcePatchSpec {
            operations: vec![
                SourcePatchOp::SetRetainQueries { queries: vec![] },
                SourcePatchOp::SetRetainEvidence {
                    keys: vec!["ord-1".to_string()],
                },
            ],
        },
    )
    .expect("patch duplicate retains");
    let prog = compile_mneme(&patched).expect("compile patched");
    assert!(prog.retained_queries.is_empty());
    assert_eq!(prog.retained_evidence_keys.len(), 1);
    assert!(prog.retained_evidence_keys.contains("ord-1"));
    assert!(
        receipt
            .semantic_diff
            .iter()
            .any(|d| d.contains("retained_queries")),
        "expected IR diff for retained_queries, got {:?}",
        receipt.semantic_diff
    );
    assert!(
        receipt
            .semantic_diff
            .iter()
            .any(|d| d.contains("retained_evidence_keys")),
        "expected IR diff for retained_evidence_keys, got {:?}",
        receipt.semantic_diff
    );

    // C-P1-02: No-op patch yields empty semantic_diff
    let (_, noop_receipt) = apply_source_patch(
        BASE_MN,
        &SourcePatchSpec {
            operations: vec![SourcePatchOp::SetFuel { fuel: 10000 }],
        },
    )
    .expect("noop patch");
    assert!(
        noop_receipt.semantic_diff.is_empty(),
        "no-op patch should have empty IR semantic_diff, got {:?}",
        noop_receipt.semantic_diff
    );

    // C-P1-02: Mismatched pure fn identity is rejected
    let mismatch_err = apply_source_patch(
        BASE_MN,
        &SourcePatchSpec {
            operations: vec![SourcePatchOp::ReplacePureFn {
                name: "make_key".to_string(),
                fn_source: "pure fn other_name(x) { x }".to_string(),
            }],
        },
    )
    .expect_err("mismatched pure fn name must fail");
    assert!(
        mismatch_err
            .iter()
            .any(|e| e.contains("PATCH_IDENTITY_MISMATCH")),
        "expected PATCH_IDENTITY_MISMATCH, got {mismatch_err:?}"
    );

    // C-P1-02: Multi-item snippet injection is rejected
    let inject_err = apply_source_patch(
        BASE_MN,
        &SourcePatchSpec {
            operations: vec![SourcePatchOp::ReplacePureFn {
                name: "make_key".to_string(),
                fn_source: "pure fn make_key(x) { x }\nfuel 999999;".to_string(),
            }],
        },
    )
    .expect_err("multi-item snippet injection must fail");
    assert!(
        inject_err
            .iter()
            .any(|e| e.contains("PATCH_SNIPPET_INVALID")),
        "expected PATCH_SNIPPET_INVALID, got {inject_err:?}"
    );
}

#[test]
fn m8_audit_mcp_jsonrpc_batch_header_validation_and_invalid_params() {
    let inputs = [
        // C-P1-03: JSON-RPC 2.0 batch array
        json!([
            { "jsonrpc": "2.0", "id": 10, "method": "ping" },
            { "jsonrpc": "2.0", "method": "notifications/initialized" },
            { "jsonrpc": "2.0", "id": 11, "method": "ping" }
        ]),
        // C-P2-02: null id must be rejected with -32600
        json!({ "jsonrpc": "2.0", "id": null, "method": "ping" }),
        // C-P2-02: wrong jsonrpc version must be rejected with -32600
        json!({ "jsonrpc": "1.0", "id": 12, "method": "ping" }),
        // C-P2-03: unknown tool returns JSON-RPC -32602 (not isError: true)
        json!({ "jsonrpc": "2.0", "id": 13, "method": "tools/call", "params": { "name": "no_such_tool", "arguments": {} } }),
        // C-P2-03: wrong argument type (`inline: "yes"` instead of bool) returns JSON-RPC -32602
        json!({ "jsonrpc": "2.0", "id": 14, "method": "tools/call", "params": { "name": "mneme_simulate", "arguments": { "program": BASE_MN, "inline": "yes", "instance": "i", "args": [] } } }),
    ];

    let mut wire = String::new();
    for msg in &inputs {
        wire.push_str(&serde_json::to_string(msg).expect("ser"));
        wire.push('\n');
    }
    let mut out_bytes = Vec::new();
    serve_mcp_io(Cursor::new(wire.as_bytes()), &mut out_bytes).expect("serve_mcp_io");
    let out_str = String::from_utf8(out_bytes).expect("utf8");
    let lines: Vec<Value> = out_str
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).expect("parse resp"))
        .collect();
    assert_eq!(lines.len(), 5, "expected 5 wire responses, got:\n{out_str}");

    // Batch response is a 2-element array (notification omitted)
    let batch = lines[0].as_array().expect("batch response array");
    assert_eq!(batch.len(), 2);
    assert_eq!(batch[0]["id"], 10);
    assert_eq!(batch[1]["id"], 11);

    // null id -> -32600
    assert_eq!(lines[1]["error"]["code"], -32600);
    // wrong jsonrpc -> -32600
    assert_eq!(lines[2]["error"]["code"], -32600);
    // unknown tool -> -32602
    assert_eq!(lines[3]["error"]["code"], -32602);
    // wrong param type -> -32602
    assert_eq!(lines[4]["error"]["code"], -32602);
}
