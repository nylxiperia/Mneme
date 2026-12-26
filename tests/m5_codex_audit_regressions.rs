//! Permanent M5 Independent Codex Audit Regression Suite.
//! Covers ALL 9 P0s, ALL 16 P1s, and P2s across all 8 release-gate regression groups:
//! 1. Truthful worker receipts (P0-01)
//! 2. Exact 64-bit wire values & strict validation in Python & TS (P0-02, P0-05, P1-11)
//! 3. Omitted dedup keys, concurrent promise dedup, injective cache keys & cancellation (P0-03, P0-04, P1-07, P1-08, P1-09, P1-10, P1-12)
//! 4. Verifier L2 obligation target soundness & real L2 takeover (P0-06, P0-08)
//! 5. LSP read-only ledger, UTF-16, QuickFix var catchall, accurate spans, CST-role hover/def, capability/kind filter, premature exit=1, version & ranged didChange (P0-09, P1-01..06, P2-01..02)
//! 6. JSON Schema exact int64/uint64 bounds & `mneme.patch_error.v1` parity (P1-13, P1-14)
//! 7. Strict `lexopt` CLI duplicate flags, swallowed flags, attached `--out=-x`, `bench-wal` overflow cap, `demo-m1 --compact` (P1-15, P1-16, P2-03)
//! 8. Eval harness typed per-probe checks & positive controls (P0-07, P0-08, P2-05)

use lsp_server::{Connection, Message, Notification, Request, RequestId};
use mneme::ir::{ArtifactId, AttemptId, EffectId, OperationId, Program, Val};
use mneme::ledger::Ledger;
use mneme::lsp::analysis::{
    code_actions_filtered, compute_diagnostics, goto_definition, hover_at_with_format,
};
use mneme::lsp::proto::{Position, Range, Utf16LineIndex};
use mneme::lsp::serve_connection;
use mneme::schema::{SchemaTarget, export_schema};
use mneme::sim::{FaultTarget, SimHandler, SimWorld};
use mneme::syntax::compile_mneme;
use mneme::verify::{EvidenceLevel, RolloutDecision, verify_takeover};
use mneme::worker::{
    MAX_NDJSON_LINE_BYTES, StdioWorkerClient, WorkerError, WorkerMessage,
    verify_worker_idempotency_conformance,
};
use serde_json::{Value, json};
use std::io::{BufRead, BufReader, Write};
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::thread;

fn mneme_exe() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_mneme"))
}

fn manifest_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn send_lsp_req(client: &Connection, id: i32, method: &str, params: Value) -> lsp_server::Response {
    client
        .sender
        .send(Message::Request(Request {
            id: RequestId::from(id),
            method: method.to_string(),
            params,
        }))
        .expect("send req");
    loop {
        match client.receiver.recv().expect("recv") {
            Message::Response(resp) if resp.id == RequestId::from(id) => return resp,
            _ => continue,
        }
    }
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
    let mut body = vec![0u8; content_len];
    std::io::Read::read_exact(r, &mut body).expect("read body");
    serde_json::from_slice(&body).expect("json")
}

// -------------------------------------------------------------------------
// 1. Verifier Soundness (P0-06) + Read-Only Ledger (P0-09)
// -------------------------------------------------------------------------

#[test]
fn codex_m5_p0_06_invalid_obligation_target_rejected_statically_and_at_l2() {
    // 1. Static validation MUST reject `settle(unit)` AND aliased non-OpRef `let bad = 42; settle(bad);`!
    let bad_lit = r#"artifact "bad-lit";
effect "e" external_write {}
workflow w() { return unit; }
on_late_event(ev, op) {
    obligation @s settle(unit) -> _;
    return unit;
}
"#;
    let err1 = compile_mneme(bad_lit).expect_err("settle(unit) must fail static validation");
    assert!(
        err1.static_validation_errors
            .iter()
            .any(|e| e.contains("statically not an OpRef")),
        "got {err1:?}"
    );

    let bad_let = r#"artifact "bad-let";
effect "e" external_write {}
workflow w() { return unit; }
on_late_event(ev, op) {
    let fake = 42;
    obligation @s settle(fake) -> _;
    return unit;
}
"#;
    let err2 = compile_mneme(bad_let).expect_err("settle(42) must fail static validation");
    assert!(
        err2.static_validation_errors
            .iter()
            .any(|e| e.contains("statically not an OpRef")),
        "got {err2:?}"
    );

    // 2. Full L2 takeover: persisted unsettled obligation + candidate whose on_late_event ONLY
    //    performs an unrelated external write or targets shadowed `op` MUST fail L2!
    let v1_src = r#"artifact "p0-06-v1";
effect "e" external_write { version: 1, dedup: transactional("e") }
effect "other" external_write { version: 1, dedup: transactional("o") }
workflow w(k) {
    perform @s "e"(k, { k: k }) -> out;
    match out {
        Committed(v) => return Ok(v);
        Failed(e) => return Err(e);
        Unknown(_) => return Err("pending");
    }
}
on_late_event(ev, op) {
    let alias = op;
    obligation @st settle(alias) -> _;
    return Ok("ok");
}
"#;
    let v2_unrelated_write = r#"artifact "p0-06-v2-unrelated";
effect "e" external_write { version: 1, dedup: transactional("e") }
effect "other" external_write { version: 1, dedup: transactional("o") }
workflow w(k) {
    perform @s "e"(k, { k: k }) -> out;
    match out {
        Committed(v) => return Ok(v);
        Failed(e) => return Err(e);
        Unknown(_) => return Err("pending");
    }
}
on_late_event(ev, op) {
    perform @u "other"("k", unit) -> r;
    match r {
        Committed(_) => return Ok("ignored_op");
        Failed(e) => return Err(e);
        Unknown(_) => return Err("u");
    }
}
"#;
    let v1 = compile_mneme(v1_src).expect("v1");
    let v2_bad = compile_mneme(v2_unrelated_write).expect("v2 bad");
    let mut ledger = Ledger::open_in_memory().expect("mem");
    ledger.create_instance_for_program("inst-p06", &v1, 100).expect("c");
    let mut world = SimWorld::new(100);
    world
        .faults
        .drop_receipt_after_commit
        .insert(FaultTarget::new("e", "k1", 1));
    {
        let mut h = SimHandler::new("inst-p06", 1, &mut ledger, &mut world);
        let mut m = mneme::machine::Machine::new(&v1, &mut h);
        m.run_workflow(vec![Val::Str("k1".to_string())]).expect("run v1");
    }
    let rep_bad = verify_takeover(&v1, &v2_bad, &[Val::Str("k1".to_string())], &mut ledger, "inst-p06", None);
    assert!(matches!(rep_bad.decision, RolloutDecision::Reject { .. }), "got {rep_bad:?}");
    assert!(
        rep_bad.layers.iter().any(|l| l.layer == "L2_ObligationConservation"
            && matches!(&l.evidence, EvidenceLevel::Incompatible { reason } if reason.contains("L2_NOOP_OR_MISSING_LATE_HANDLER"))),
        "unrelated write must fail L2: {rep_bad:?}"
    );
    // Valid alias `let alias = op; settle(alias)` MUST still pass!
    let v2_ok = compile_mneme(&v1_src.replace("p0-06-v1", "p0-06-v2-ok")).expect("v2 ok");
    let rep_ok = verify_takeover(&v1, &v2_ok, &[Val::Str("k1".to_string())], &mut ledger, "inst-p06", None);
    assert!(matches!(rep_ok.decision, RolloutDecision::Upgrade), "valid alias must pass: {rep_ok:?}");
}

#[test]
fn codex_m5_p0_09_lsp_verify_takeover_never_creates_or_modifies_ledger() {
    let dir = std::env::temp_dir().join(format!("mneme_m5_ro_ledger_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("mkdir");
    let prog_path = dir.join("p.mn");
    let missing_db = dir.join("nonexistent.db");
    std::fs::write(&prog_path, r#"artifact "a"; workflow w() { return unit; }"#).expect("w");

    let (server_conn, client_conn) = Connection::memory();
    let th = thread::spawn(move || serve_connection(&server_conn));
    let _ = send_lsp_req(&client_conn, 1, "initialize", json!({ "capabilities": {} }));
    client_conn
        .sender
        .send(Message::Notification(Notification {
            method: "initialized".to_string(),
            params: json!({}),
        }))
        .expect("init");

    let resp = send_lsp_req(
        &client_conn,
        2,
        "mneme/verifyTakeover",
        json!({
            "oldPath": prog_path.to_str().expect("ok"),
            "newPath": prog_path.to_str().expect("ok"),
            "ledgerPath": missing_db.to_str().expect("ok"),
            "instanceId": "missing"
        }),
    );
    assert!(resp.response_result.is_err(), "missing ledger must return error");
    assert!(
        !missing_db.exists(),
        "P0-09: mneme/verifyTakeover MUST NEVER create a missing ledger file!"
    );

    let _ = send_lsp_req(&client_conn, 3, "shutdown", Value::Null);
    client_conn
        .sender
        .send(Message::Notification(Notification {
            method: "exit".to_string(),
            params: Value::Null,
        }))
        .expect("exit");
    assert_eq!(th.join().expect("join").expect("ok"), 0);
    let _ = std::fs::remove_dir_all(&dir);
}

// -------------------------------------------------------------------------
// 2. Python & TypeScript SDK Truthful Receipts, Exact 64-bit Ints, Dedup,
//    Cancellation, Malformed Envelopes & Monotonic Events
// -------------------------------------------------------------------------

#[test]
fn codex_m5_python_sdk_truthful_receipts_validation_cancel_and_monotonic_events() {
    let py = manifest_dir().join("sdk").join("python");
    let script = format!(
        r#"
import io, json, sys, threading, time
sys.path.insert(0, {py_dir:?})
import mneme_worker as mw

# 1. P0-05: non-string dict keys rejected; bool/float/out-of-i64 rejected
for bad in [
    lambda: mw.to_val({{1: 1, "1": 2}}),
    lambda: mw.to_val(2**63),
    lambda: mw.val_int(True),
    lambda: mw.val_int(1.9),
    lambda: mw.val_int(-(2**63) - 1),
]:
    try:
        bad()
        raise AssertionError("expected rejection")
    except (TypeError, ValueError):
        pass

# Valid i64 extremes round-trip cleanly
assert mw.val_int(2**63 - 1) == {{"Int": 2**63 - 1}}
assert mw.val_int(-(2**63)) == {{"Int": -(2**63)}}

# P1-11: OpRef & Outcome round-trip via TaggedVal without turning into Record
op_v = mw.val_op_ref("i1", "e1", "k1")
assert mw.to_val(mw.from_val(op_v)) == op_v
out_v = mw.val_outcome_committed(mw.val_int(7))
assert mw.to_val(mw.from_val(out_v)) == out_v

# 2. Live worker loop: P0-01 (oversize & unexpected exception -> Unknown), P1-07 (pre-cancel -> Failed CANCELLED),
#    P1-08 (`null` malformed envelope survives!), P1-09 (default monotonic seq 0, 1)
worker = mw.MnemeWorker()
@worker.effect("oversize")
def h_over(ctx):
    return mw.val_str("A" * (mw.MAX_NDJSON_LINE_BYTES + 16))

@worker.effect("boom")
def h_boom(ctx):
    raise RuntimeError("post-commit crash")

@worker.effect("ok_events")
def h_ok(ctx):
    ctx.emit_event(mw.val_str("e0"))
    ctx.emit_event(mw.val_str("e1"), is_final=True)
    return mw.val_int(ctx.fencing_epoch - 9007199254740990)

@worker.effect("def_fail")
def h_fail(ctx):
    raise mw.WorkerFailedError(mw.val_str("CARD_DECLINED"))

lines = [
    "null\n",
    json.dumps({{"msg_type": "CancelRequested", "attempt_id": "pre-c", "instance_id": "i", "emitter_epoch": 1}}) + "\n",
    json.dumps({{"msg_type": "Invoke", "attempt_id": "pre-c", "instance_id": "i", "op_id": {{"instance_id": "i", "namespace": "ok_events", "business_key": "k"}}, "effect_id": "ok_events", "contract_ver": 1, "fencing_epoch": 1, "deadline_ms": 1000, "input": "Unit"}}) + "\n",
    json.dumps({{"msg_type": "Invoke", "attempt_id": "a-over", "instance_id": "i", "op_id": {{"instance_id": "i", "namespace": "oversize", "business_key": "k"}}, "effect_id": "oversize", "contract_ver": 1, "fencing_epoch": 1, "deadline_ms": 1000, "input": "Unit"}}) + "\n",
    json.dumps({{"msg_type": "Invoke", "attempt_id": "a-boom", "instance_id": "i", "op_id": {{"instance_id": "i", "namespace": "boom", "business_key": "k"}}, "effect_id": "boom", "contract_ver": 1, "fencing_epoch": 1, "deadline_ms": 1000, "input": "Unit"}}) + "\n",
    json.dumps({{"msg_type": "Invoke", "attempt_id": "a-fail", "instance_id": "i", "op_id": {{"instance_id": "i", "namespace": "def_fail", "business_key": "k"}}, "effect_id": "def_fail", "contract_ver": 1, "fencing_epoch": 1, "deadline_ms": 1000, "input": "Unit"}}) + "\n",
    json.dumps({{"msg_type": "Invoke", "attempt_id": "a-ok", "instance_id": "i", "op_id": {{"instance_id": "i", "namespace": "ok_events", "business_key": "k"}}, "effect_id": "ok_events", "contract_ver": 1, "fencing_epoch": 9007199254740993, "deadline_ms": 1000, "input": "Unit"}}) + "\n",
]

class FakeBuf:
    def __init__(self, raw: bytes):
        self.buffer = io.BytesIO(raw)

out_buf = FakeBuf(b"")
orig_in, orig_out = sys.stdin, sys.stdout
sys.stdin = FakeBuf("".join(lines).encode("utf-8"))
sys.stdout = out_buf
try:
    worker.serve_forever()
finally:
    sys.stdin, sys.stdout = orig_in, orig_out

msgs = [json.loads(l) for l in out_buf.buffer.getvalue().decode("utf-8").splitlines() if l.strip()]
by_att = {{m.get("attempt_id"): m for m in msgs if "attempt_id" in m}}
assert by_att["pre-c"]["msg_type"] == "Failed" and by_att["pre-c"]["error"] == {{"Str": "CANCELLED"}}, by_att
assert by_att["a-over"]["msg_type"] == "Unknown", by_att
assert by_att["a-boom"]["msg_type"] == "Unknown", by_att
assert by_att["a-fail"]["msg_type"] == "Failed" and by_att["a-fail"]["error"] == {{"Str": "CARD_DECLINED"}}, by_att
assert by_att["a-ok"]["msg_type"] == "Completed" and by_att["a-ok"]["emitter_epoch"] == 9007199254740993 and by_att["a-ok"]["output"] == {{"Int": 3}}, by_att
evs = [m for m in msgs if m["msg_type"] == "Event"]
assert [e["chunk_seq"] for e in evs] == [0, 1], evs
print("PY_AUDIT_OK")
"#,
        py_dir = py.to_str().expect("ok")
    );

    let out = Command::new("python")
        .args(["-c", &script])
        .output()
        .expect("run python audit");
    assert!(
        out.status.success() && String::from_utf8_lossy(&out.stdout).contains("PY_AUDIT_OK"),
        "python audit failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn codex_m5_typescript_sdk_exact_int64_dedup_concurrency_cancel_and_truthful_receipts() {
    let ts_mod = manifest_dir()
        .join("sdk")
        .join("typescript")
        .join("mneme_worker.ts");
    let ts_url = ts_mod.to_str().expect("ok").replace('\\', "/");
    let script = format!(
        r#"
import {{
  MnemeWorker, InvokeContext, WorkerFailedError,
  parseLosslessJson, stringifyLosslessJson,
  valInt, valStr, valOpRef, valOutcomeCommitted,
  I64_MIN, I64_MAX, U64_MAX, MAX_NDJSON_LINE_BYTES
}} from "{ts_url}";

// 1. P0-02: Lossless 64-bit integer roundtrip at 2^53+1, i64::MIN, i64::MAX, u64::MAX!
const raw = '{{"epoch":9007199254740993,"min":-9223372036854775808,"max":9223372036854775807,"u64":18446744073709551615}}';
const parsed = parseLosslessJson(raw) as Record<string, bigint>;
if (parsed.epoch !== 9007199254740993n) throw new Error("epoch lost precision");
if (parsed.min !== I64_MIN || parsed.max !== I64_MAX || parsed.u64 !== U64_MAX) throw new Error("bounds lost");
if (stringifyLosslessJson(parsed) !== raw) throw new Error("reserialize mismatch");

// Reject NaN, Infinity, float 1.9, >i64::MAX
for (const bad of [() => valInt(NaN), () => valInt(Infinity), () => valInt(1.9), () => valInt(I64_MAX + 1n)]) {{
  let threw = false;
  try {{ bad(); }} catch {{ threw = true; }}
  if (!threw) throw new Error("expected valInt rejection");
}}

// P1-11: OpRef & Outcome constructors
const _op = valOpRef({{ instance_id: "i", namespace: "e", business_key: "k" }});
const _out = valOutcomeCommitted(valInt(9007199254740993n));
if (!stringifyLosslessJson(_out).includes("9007199254740993")) throw new Error("outcome int precision");

// 2. P0-03 & P0-04: Omitted dedup_key MUST NOT collapse; concurrent calls MUST dedup; tuple keys MUST NOT collide!
const w = new MnemeWorker();
let n1 = 0;
const mkCtx = (eff: string, dk: string | null) => new InvokeContext({{
  attempt_id: "a", instance_id: "i", op_id: {{ instance_id: "i", namespace: eff, business_key: "k" }},
  effect_id: eff, contract_ver: 1n, fencing_epoch: 1n, dedup_key: dk, deadline_ms: 1000n, input: "Unit", blob_refs: []
}}, () => {{}});

// Omitted (null) dedup_key runs independently every time
const r1 = await w.idempotentGetOrRun(mkCtx("pay", null), () => valInt(++n1));
const r2 = await w.idempotentGetOrRun(mkCtx("pay", null), () => valInt(++n1));
if ((r1 as any).Int !== 1n || (r2 as any).Int !== 2n) throw new Error("null dedup collapsed");

// Concurrent identical dedup_key executes ONCE!
let conc = 0;
const cCtx = mkCtx("pay", "dk-conc");
const [c1, c2] = await Promise.all([
  w.idempotentGetOrRun(cCtx, async () => {{ await new Promise(r => setTimeout(r, 15)); return valInt(++conc); }}),
  w.idempotentGetOrRun(cCtx, async () => {{ await new Promise(r => setTimeout(r, 15)); return valInt(++conc); }}),
]);
if (conc !== 1 || (c1 as any).Int !== 1n || (c2 as any).Int !== 1n) throw new Error("concurrent dedup ran twice");

// Delimiter collision pairs ("a", "b\u0000c") vs ("a\u0000b", "c") MUST NOT collide!
let col = 0;
const k1 = await w.idempotentGetOrRun(mkCtx("a", "b\u0000c"), () => valInt(++col));
const k2 = await w.idempotentGetOrRun(mkCtx("a\u0000b", "c"), () => valInt(++col));
if ((k1 as any).Int === (k2 as any).Int) throw new Error("tuple key collided");

console.log("TS_UNIT_OK");
"#
    );

    let ts_runtimes: Vec<&str> = ["bun", "node"]
        .into_iter()
        .filter(|rt| {
            Command::new(rt)
                .args(["-e", "const x: number = 1; if (x !== 1) process.exit(1);"])
                .output()
                .is_ok_and(|o| o.status.success())
        })
        .collect();
    assert!(!ts_runtimes.is_empty(), "Bun or Node 22.18+ required");

    for rt in &ts_runtimes {
        let out = Command::new(rt)
            .args(["-e", &script])
            .output()
            .expect("run ts unit audit");
        assert!(
            out.status.success() && String::from_utf8_lossy(&out.stdout).contains("TS_UNIT_OK"),
            "TS ({rt}) unit audit failed:\nstdout={}\nstderr={}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }

    // 3. Live TS subprocess test across every discovered runtime (P0-01, P0-02, P1-07, P1-08, P1-09, P2-04)
    let live_script = format!(
        r#"
import {{ MnemeWorker, WorkerFailedError, valStr, valInt, MAX_NDJSON_LINE_BYTES }} from "{ts_url}";
const w = new MnemeWorker();
w.register("oversize", () => valStr("A".repeat(MAX_NDJSON_LINE_BYTES + 16)));
w.register("boom", () => {{ throw new Error("post-commit error"); }});
w.register("def_fail", () => {{ throw new WorkerFailedError(valStr("DECLINED")); }});
w.register("ok", (ctx) => {{
  ctx.emitEvent(valStr("e0"));
  ctx.emitEvent(valStr("e1"), {{ isFinal: true }});
  return valInt(ctx.fencingEpoch - 9007199254740990n);
}});
await w.serveForever();
"#
    );
    let mut child = Command::new(ts_runtimes[0])
        .args(["-e", &live_script])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn ts live");
    {
        let mut stdin = child.stdin.take().expect("ok");
        let frames = [
            "null\n".to_string(),
            r#"{"msg_type":"CancelRequested","attempt_id":"pre-c","instance_id":"i","emitter_epoch":1}"#.to_string() + "\n",
            r#"{"msg_type":"Invoke","attempt_id":"pre-c","instance_id":"i","op_id":{"instance_id":"i","namespace":"ok","business_key":"k"},"effect_id":"ok","contract_ver":1,"fencing_epoch":1,"deadline_ms":1000,"input":"Unit"}"#.to_string() + "\n",
            r#"{"msg_type":"Invoke","attempt_id":"a-over","instance_id":"i","op_id":{"instance_id":"i","namespace":"oversize","business_key":"k"},"effect_id":"oversize","contract_ver":1,"fencing_epoch":1,"deadline_ms":1000,"input":"Unit"}"#.to_string() + "\n",
            r#"{"msg_type":"Invoke","attempt_id":"a-boom","instance_id":"i","op_id":{"instance_id":"i","namespace":"boom","business_key":"k"},"effect_id":"boom","contract_ver":1,"fencing_epoch":1,"deadline_ms":1000,"input":"Unit"}"#.to_string() + "\n",
            r#"{"msg_type":"Invoke","attempt_id":"a-fail","instance_id":"i","op_id":{"instance_id":"i","namespace":"def_fail","business_key":"k"},"effect_id":"def_fail","contract_ver":1,"fencing_epoch":1,"deadline_ms":1000,"input":"Unit"}"#.to_string() + "\n",
            r#"{"msg_type":"Invoke","attempt_id":"a-ok","instance_id":"i","op_id":{"instance_id":"i","namespace":"ok","business_key":"k"},"effect_id":"ok","contract_ver":1,"fencing_epoch":9007199254740993,"deadline_ms":1000,"input":"Unit"}"#.to_string() + "\n",
        ];
        for f in frames {
            stdin.write_all(f.as_bytes()).expect("ok");
        }
        stdin.flush().expect("ok");
    }
    let output = child.wait_with_output().expect("wait bun");
    assert!(
        output.status.success(),
        "bun live worker crashed: stderr={}",
        String::from_utf8_lossy(&output.stderr)
    );
    let stdout_s = String::from_utf8(output.stdout).expect("utf8");
    let msgs: Vec<WorkerMessage> = stdout_s
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str::<WorkerMessage>(l).expect("valid Rust WorkerMessage"))
        .collect();
    assert!(msgs.iter().any(|m| matches!(m, WorkerMessage::Failed { attempt_id, error, .. } if attempt_id.0 == "pre-c" && *error == Val::Str("CANCELLED".to_string()))), "{msgs:?}");
    assert!(msgs.iter().any(|m| matches!(m, WorkerMessage::Unknown { attempt_id, .. } if attempt_id.0 == "a-over")), "{msgs:?}");
    assert!(msgs.iter().any(|m| matches!(m, WorkerMessage::Unknown { attempt_id, .. } if attempt_id.0 == "a-boom")), "{msgs:?}");
    assert!(msgs.iter().any(|m| matches!(m, WorkerMessage::Failed { attempt_id, error, .. } if attempt_id.0 == "a-fail" && *error == Val::Str("DECLINED".to_string()))), "{msgs:?}");
    assert!(msgs.iter().any(|m| matches!(m, WorkerMessage::Completed { attempt_id, emitter_epoch, output, .. } if attempt_id.0 == "a-ok" && *emitter_epoch == 9007199254740993 && *output == Val::Int(3))), "{msgs:?}");
    let seqs: Vec<u64> = msgs
        .iter()
        .filter_map(|m| match m {
            WorkerMessage::Event { chunk_seq, .. } => Some(*chunk_seq),
            _ => None,
        })
        .collect();
    assert_eq!(seqs, vec![0, 1], "default monotonic chunk_seq must be [0, 1]");
}

#[test]
fn codex_m5_p1_10_and_p1_12_rust_outbound_cap_and_conformance_identity_check() {
    // P1-10: Rust `StdioWorkerClient::send` MUST reject outbound frames > MAX_NDJSON_LINE_BYTES!
    let mut client =
        StdioWorkerClient::spawn(mneme_exe().to_str().expect("ok"), &["worker-mock"]).expect("spawn");
    let huge = WorkerMessage::Invoke {
        attempt_id: AttemptId("a1".to_string()),
        instance_id: "i1".to_string(),
        op_id: OperationId::new("i1", "e", "k"),
        effect_id: EffectId("e".to_string()),
        contract_ver: 1,
        fencing_epoch: 1,
        dedup_key: Some("k".to_string()),
        deadline_ms: 1000,
        input: Val::Str("X".repeat(MAX_NDJSON_LINE_BYTES)),
        blob_refs: Vec::new(),
    };
    let err = client.send(&huge).expect_err("oversize send must fail");
    assert!(matches!(err, WorkerError::Protocol(ref m) if m.contains("NDJSON_LINE_TOO_LONG")), "got {err:?}");
    let _ = client.shutdown();

    // P1-12: Worker conformance verifier MUST reject spoofed `instance_id` / `emitter_epoch`!
    let spoof_py = r#"
import json, sys
for line in sys.stdin:
    m = json.loads(line)
    if m.get("msg_type") == "Invoke":
        print(json.dumps({
            "msg_type": "Completed",
            "attempt_id": m["attempt_id"],
            "instance_id": "wrong-instance",
            "emitter_epoch": 999,
            "output": "Unit",
            "blob_refs": []
        }), flush=True)
"#;
    let mut spoof_client = StdioWorkerClient::spawn("python", &["-c", spoof_py]).expect("spawn");
    let conf_err = verify_worker_idempotency_conformance(
        &mut spoof_client,
        &EffectId("e".to_string()),
        "dk",
        &Val::Unit,
    )
    .expect_err("spoofed identity must fail conformance");
    assert!(
        matches!(conf_err, WorkerError::Protocol(ref s) if s.contains("identity mismatch")),
        "got {conf_err:?}"
    );
    let _ = spoof_client.shutdown();
}

// -------------------------------------------------------------------------
// 3. LSP Correctness (P1-01..06, P2-01..02)
// -------------------------------------------------------------------------

#[test]
fn codex_m5_lsp_p1_01_to_06_and_p2_01_02_regressions() {
    // P2-01: UTF-16 CRLF & emoji surrogate pair & out-of-range line
    let crlf = "a\r\n😀b";
    let idx = Utf16LineIndex::new(crlf);
    assert_eq!(idx.offset_to_position(crlf, 2), Position { line: 0, character: 1 });
    assert_eq!(idx.position_to_offset(crlf, Position { line: 99, character: 0 }), crlf.len());
    // Emoji is 4 UTF-8 bytes, 2 UTF-16 units; column 1 (mid-surrogate) clamps to emoji start (byte 3)
    assert_eq!(idx.position_to_offset(crlf, Position { line: 1, character: 1 }), 3);
    assert_eq!(idx.position_to_offset(crlf, Position { line: 1, character: 2 }), 7);

    // P1-01: QuickFix inserts missing arms BEFORE variable catchall (`other => ...`) AND passes `compute_diagnostics`!
    let var_catchall_src = "artifact \"a\";\neffect \"e\" external_write {}\nworkflow w() {\n    perform @s \"e\"(\"k\", unit) -> x;\n    match x {\n        Committed(v) => return v;\n        other => return unit;\n    }\n}\n";
    let actions = code_actions_filtered(
        "file:///vc.mn",
        var_catchall_src,
        Range {
            start: Position { line: 4, character: 4 },
            end: Position { line: 7, character: 5 },
        },
        Some(&["quickfix".to_string()]),
        true,
    );
    assert_eq!(actions.len(), 1, "only quickfix must be returned when filtered: {actions:?}");
    assert_eq!(actions[0].is_preferred, Some(true));
    let edit = &actions[0].edit.as_ref().expect("ok").changes["file:///vc.mn"][0];
    let patched = Utf16LineIndex::new(var_catchall_src).apply_text_edit(var_catchall_src, edit);
    assert_eq!(compute_diagnostics(&patched), vec![], "patched must have 0 diagnostics:\n{patched}");

    // P1-04: `context.only: ["source.organizeImports"]` MUST return empty list!
    let empty_actions = code_actions_filtered(
        "file:///vc.mn",
        var_catchall_src,
        Range {
            start: Position { line: 4, character: 0 },
            end: Position { line: 8, character: 0 },
        },
        Some(&["source.organizeImports".to_string()]),
        true,
    );
    assert!(empty_actions.is_empty(), "unrelated kind filter must return []: {empty_actions:?}");

    // P1-02: Diagnostic MUST attach to the SECOND (broken) match, NOT the first valid boolean match!
    let two_match_src = "artifact \"a\";\neffect \"e\" external_write {}\nworkflow w() {\n    if true {\n        match true { _ => return unit; }\n    } else {\n        perform @s \"e\"(\"k\", unit) -> x;\n        match x { Committed(v) => return v; }\n    }\n}\n";
    let diags = compute_diagnostics(two_match_src);
    assert!(!diags.is_empty());
    let outcome_diag = diags
        .iter()
        .find(|d| d.message.contains("Non-exhaustive Outcome match"))
        .expect("outcome diag");
    assert_eq!(
        outcome_diag.range.start.line, 7,
        "diagnostic must point to line 7 (broken match), NOT line 4: {outcome_diag:?}"
    );

    // P1-03: Hover & Definition MUST NOT resolve unrelated string literal `"e"` or shadowed param `f`!
    let shadow_src = "artifact \"a\";\neffect \"e\" read_only {}\npure fn f(x) { x }\nworkflow w(f) {\n    return [f, \"e\"];\n}\n";
    // Line 4: `    return [f, "e"];` -> `f` at col 12, `"e"` at col 16
    assert!(
        hover_at_with_format(shadow_src, Position { line: 4, character: 12 }, true).is_none(),
        "shadowed local param `f` must not hover as pure fn"
    );
    assert!(
        goto_definition("file:///s.mn", shadow_src, Position { line: 4, character: 12 }).is_none(),
        "shadowed local param `f` must not jump to pure fn"
    );
    assert!(
        hover_at_with_format(shadow_src, Position { line: 4, character: 16 }, true).is_none(),
        "ordinary string literal \"e\" must not hover as effect"
    );
    assert!(
        goto_definition("file:///s.mn", shadow_src, Position { line: 4, character: 16 }).is_none(),
        "ordinary string literal \"e\" must not jump to effect"
    );

    // P1-06: Stale version & ranged partial change MUST NOT overwrite valid open doc!
    let (server_conn, client_conn) = Connection::memory();
    let th = thread::spawn(move || serve_connection(&server_conn));
    let _ = send_lsp_req(&client_conn, 1, "initialize", json!({ "capabilities": {} }));
    client_conn
        .sender
        .send(Message::Notification(Notification {
            method: "initialized".to_string(),
            params: json!({}),
        }))
        .expect("ok");
    let uri = "file:///ver.mn";
    let valid_v5 = "artifact \"v5\";\nworkflow w() { return unit; }\n";
    client_conn
        .sender
        .send(Message::Notification(Notification {
            method: "textDocument/didOpen".to_string(),
            params: json!({ "textDocument": { "uri": uri, "languageId": "mneme", "version": 5, "text": valid_v5 } }),
        }))
        .expect("ok");
    // Stale v4 with broken syntax -> MUST be ignored!
    client_conn
        .sender
        .send(Message::Notification(Notification {
            method: "textDocument/didChange".to_string(),
            params: json!({ "textDocument": { "uri": uri, "version": 4 }, "contentChanges": [{ "text": "BROKEN!!!" }] }),
        }))
        .expect("ok");
    // Ranged partial fragment with v6 -> MUST be ignored while advertising Full sync!
    client_conn
        .sender
        .send(Message::Notification(Notification {
            method: "textDocument/didChange".to_string(),
            params: json!({
                "textDocument": { "uri": uri, "version": 6 },
                "contentChanges": [{
                    "range": { "start": { "line": 0, "character": 0 }, "end": { "line": 0, "character": 1 } },
                    "text": "X"
                }]
            }),
        }))
        .expect("ok");
    // Formatting still sees intact v5!
    let fmt_resp = send_lsp_req(&client_conn, 2, "textDocument/formatting", json!({ "textDocument": { "uri": uri } }));
    assert!(fmt_resp.response_result.is_ok(), "v5 document must remain intact: {fmt_resp:?}");

    // P1-05: Premature `exit` without `shutdown` MUST return exit code 1!
    client_conn
        .sender
        .send(Message::Notification(Notification {
            method: "exit".to_string(),
            params: Value::Null,
        }))
        .expect("ok");
    let code = th.join().expect("join").expect("ok");
    assert_eq!(code, 1, "premature exit without shutdown must return exit code 1");

    // Also verify real subprocess `mneme lsp` premature exit returns OS exit code 1!
    let mut child = Command::new(mneme_exe())
        .arg("lsp")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("spawn lsp");
    let mut stdin = child.stdin.take().expect("ok");
    let mut stdout = BufReader::new(child.stdout.take().expect("ok"));
    write_lsp_frame(&mut stdin, &json!({ "jsonrpc": "2.0", "id": 1, "method": "initialize", "params": { "capabilities": {} } }));
    let _ = read_lsp_frame(&mut stdout);
    write_lsp_frame(&mut stdin, &json!({ "jsonrpc": "2.0", "method": "exit", "params": null }));
    drop(stdin);
    let status = child.wait().expect("wait");
    assert_eq!(status.code(), Some(1), "real `mneme lsp` premature exit must exit with 1");
}

// -------------------------------------------------------------------------
// 4. JSON Schema Numeric Bounds (P1-13), Patch Error Schema (P1-14),
//    Strict CLI (P1-15, P1-16, P2-03)
// -------------------------------------------------------------------------

#[test]
fn codex_m5_schema_bounds_patch_error_version_and_strict_cli() {
    // P1-13: Program & WorkerMessage schemas MUST carry exact int64/uint64/uint32 bounds!
    let prog_schema = export_schema(SchemaTarget::Program);
    let prog_str = serde_json::to_string(&prog_schema).expect("ok");
    assert!(prog_str.contains("-9223372036854775808"), "missing i64::MIN bound");
    assert!(prog_str.contains("9223372036854775807"), "missing i64::MAX bound");
    assert!(prog_str.contains("18446744073709551615"), "missing u64::MAX bound");
    assert!(prog_str.contains("4294967295"), "missing u32::MAX bound");

    // Differential Serde boundary check: 2^63 MUST be rejected by Rust Program/Val deserializer
    assert!(serde_json::from_str::<Val>(r#"{"Int":9223372036854775808}"#).is_err());
    assert!(serde_json::from_str::<Val>(r#"{"Int":9223372036854775807}"#).is_ok());
    assert!(serde_json::from_str::<Val>(r#"{"Int":-9223372036854775808}"#).is_ok());

    // P1-14: Patch static validation error MUST emit `schema_version: "mneme.patch_error.v1"`!
    let dir = std::env::temp_dir().join(format!("mneme_m5_cli_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("mkdir");
    let prog_mn = dir.join("base.mn");
    let bad_patch = dir.join("bad_patch.json");
    let out_json = dir.join("out.json");
    std::fs::write(&prog_mn, r#"artifact "p1"; effect "e" external_write {} workflow w() { return unit; }"#).expect("ok");
    // Retain undeclared query -> fails static validation!
    std::fs::write(&bad_patch, r#"{"add_retained_queries":["undeclared_q"]}"#).expect("ok");
    let patch_res = Command::new(mneme_exe())
        .args([
            "patch",
            "--program",
            prog_mn.to_str().expect("ok"),
            "--spec",
            bad_patch.to_str().expect("ok"),
            "--out",
            out_json.to_str().expect("ok"),
        ])
        .output()
        .expect("patch");
    assert_eq!(patch_res.status.code(), Some(2));
    let patch_err: Value = serde_json::from_slice(&patch_res.stdout).expect("patch err json");
    assert_eq!(patch_err["schema_version"], "mneme.patch_error.v1", "got {patch_err}");
    assert_eq!(patch_err["validated"], false);

    // P1-15: Duplicate flags & swallowed `--out --bogus` MUST be rejected; attached `--out=-x` accepted!
    for bad_args in [
        &["eval-bench", "--json", "--json"][..],
        &["bench-wal", "--tasks", "10", "--tasks", "20"][..],
        &["worker-mock", "--blob-dir", "a", "--blob-dir", "b"][..],
        &["schema", "--out", "--bogus"][..],
        &["bench-wal", "--tasks", "18446744073709551615"][..],
        &["bench-wal", "--tasks", "0"][..],
    ] {
        let r = Command::new(mneme_exe()).args(bad_args).output().expect("cli");
        assert!(
            !r.status.success(),
            "CLI MUST reject {bad_args:?}, stdout={}, stderr={}",
            String::from_utf8_lossy(&r.stdout),
            String::from_utf8_lossy(&r.stderr)
        );
    }

    // Explicitly attached `--out=-dash.json` inside temp dir MUST succeed!
    let dash_out = Command::new(mneme_exe())
        .current_dir(&dir)
        .args(["emit-ir", prog_mn.to_str().expect("ok"), "--out=-dash.json"])
        .output()
        .expect("emit-ir attached dash");
    assert!(
        dash_out.status.success(),
        "attached --out=-dash.json must work: {}",
        String::from_utf8_lossy(&dash_out.stderr)
    );
    let parsed_dash: Program =
        serde_json::from_slice(&std::fs::read(dir.join("-dash.json")).expect("read -dash"))
            .expect("valid Program JSON");
    assert_eq!(parsed_dash.artifact_id, ArtifactId("p1".to_string()));

    // P2-03: Documented `demo-m1 --compact` MUST succeed!
    let compact = Command::new(mneme_exe())
        .args(["demo-m1", "--compact"])
        .output()
        .expect("demo-m1 --compact");
    assert!(compact.status.success(), "demo-m1 --compact must succeed");

    // P1-15 re-check: `--args --bogus` MUST be rejected at CLI parse stage (NOT reach program load!)
    let bad_args_flag = Command::new(mneme_exe())
        .args([
            "simulate",
            "--program",
            "missing.mn",
            "--ledger",
            "ignored.db",
            "--instance",
            "i",
            "--args",
            "--bogus",
        ])
        .output()
        .expect("simulate bad args");
    assert!(!bad_args_flag.status.success());
    let bad_stderr = String::from_utf8_lossy(&bad_args_flag.stderr);
    assert!(
        bad_stderr.contains("missing value") && bad_stderr.contains("--args"),
        "expected CLI parse rejection for `--args --bogus`, got: {bad_stderr}"
    );

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn codex_m5_final_recheck_all_remaining_p0_and_p1_counterexamples() {
    // 1. P0-06 re-check: `match op { unit => settle(op) }` rejected by L2 & `try b = Ok(42); settle(b);` rejected statically!
    let try_non_opref = r#"artifact "a"; effect "e" external_write {} workflow w() { try b = Ok(42); obligation @st settle(b) -> _; return unit; }"#;
    let try_err = compile_mneme(try_non_opref).expect_err("try b = Ok(42); settle(b) must fail");
    assert!(
        try_err
            .static_validation_errors
            .iter()
            .any(|e| e.contains("statically not an OpRef")),
        "got {try_err:?}"
    );

    let impossible_match_l2 = r#"artifact "a";
effect "e" external_write {}
workflow w() { return unit; }
on_late_event(ev, op) {
    match op {
        unit => { obligation @st settle(op) -> _; return unit; }
        _ => return unit;
    }
}
"#;
    let imp_prog = compile_mneme(impossible_match_l2).expect("compiles");
    assert!(
        !imp_prog
            .workflow
            .on_late_event
            .as_ref()
            .expect("late")
            .has_reachable_actionable_disposition(&imp_prog.contracts),
        "P0-06: impossible `match op {{ unit => settle(op) }}` MUST NOT satisfy L2!"
    );

    // 2. P0-09 re-check: Cleanly closed WAL-mode ledger opened via `open_existing_read_only` creates ZERO -wal/-shm sidecars!
    let dir = std::env::temp_dir().join(format!("mneme_m5_ro_nowal_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("mkdir");
    let db_path = dir.join("clean_wal.db");
    {
        let mut l = Ledger::open_file(&db_path).expect("open");
        l.create_instance("i1", &ArtifactId("a1".to_string()), 100)
            .expect("inst");
        l.checkpoint_truncate().expect("ckpt");
    }
    let wal_path = PathBuf::from(format!("{}-wal", db_path.display()));
    let shm_path = PathBuf::from(format!("{}-shm", db_path.display()));
    assert!(!wal_path.exists() && !shm_path.exists(), "closed DB should have no sidecars");
    {
        let ro = Ledger::open_existing_read_only(&db_path).expect("ro open");
        assert!(!ro.ledger_id().is_empty());
        assert!(!wal_path.exists(), "P0-09: read-only open MUST NOT create -wal!");
        assert!(!shm_path.exists(), "P0-09: read-only open MUST NOT create -shm!");
    }

    // 3. P1-01/P2-02 mixed-line QuickFix, P1-02 multi-TryResult span, P1-03 escalate queue string, P1-04 strict empty capabilities
    let mixed_src = "artifact \"a\";\neffect \"e\" external_write {}\nworkflow w() {\n    perform @s \"e\"(\"k\", unit) -> x;\n    match x { other => return unit;\n    }\n}\n";
    let qfs = code_actions_filtered(
        "file:///mix.mn",
        mixed_src,
        Range {
            start: Position { line: 4, character: 4 },
            end: Position { line: 5, character: 5 },
        },
        Some(&["quickfix".to_string()]),
        true,
    );
    assert_eq!(qfs.len(), 1);
    let mix_edit = &qfs[0].edit.as_ref().expect("e").changes["file:///mix.mn"][0];
    let mix_fixed = Utf16LineIndex::new(mixed_src).apply_text_edit(mixed_src, mix_edit);
    assert_eq!(compute_diagnostics(&mix_fixed), vec![], "mixed-line fix must yield 0 diags:\n{mix_fixed}");

    let multi_try_src = "artifact \"a\";\neffect \"e\" external_write {}\nworkflow w() {\n    try a = Ok(1);\n    perform @s \"e\"(\"k\", unit) -> x;\n    try b = x;\n    return b;\n}\n";
    let try_diags = compute_diagnostics(multi_try_src);
    assert!(
        try_diags
            .iter()
            .filter(|d| d.message.contains("TryResult"))
            .all(|d| d.range.start.line == 5),
        "P1-02: all TryResult diagnostics must point to line 5 (`try b = x`), got {try_diags:?}"
    );

    let esc_src = "artifact \"a\";\neffect \"e\" external_write {}\nworkflow w() { return unit; }\non_late_event(ev, op) {\n    obligation @s escalate(op, \"e\", unit) -> _;\n    return unit;\n}\n";
    assert!(
        goto_definition("file:///esc.mn", esc_src, Position { line: 4, character: 32 }).is_none(),
        "P1-03: escalate queue string \"e\" MUST NOT resolve to effect \"e\""
    );

    // P1-04: `capabilities: {}` MUST NOT emit markdown hover, hierarchical DocumentSymbol, or literal CodeActions!
    let (sc, cc) = Connection::memory();
    let th = thread::spawn(move || serve_connection(&sc));
    let _ = send_lsp_req(&cc, 1, "initialize", json!({ "capabilities": {} }));
    cc.sender
        .send(Message::Notification(Notification {
            method: "initialized".to_string(),
            params: json!({}),
        }))
        .expect("init");
    let min_src = "artifact \"a\";\neffect \"e\" external_write {}\nworkflow w() { perform @s \"e\"(\"k\", unit) -> x; match x { Committed(v) => return v; } }\n";
    cc.sender
        .send(Message::Notification(Notification {
            method: "textDocument/didOpen".to_string(),
            params: json!({ "textDocument": { "uri": "file:///cap.mn", "languageId": "mneme", "version": 1, "text": min_src } }),
        }))
        .expect("open");
    let hov = send_lsp_req(
        &cc,
        2,
        "textDocument/hover",
        json!({ "textDocument": { "uri": "file:///cap.mn" }, "position": { "line": 2, "character": 27 } }),
    )
    .response_result
    .expect("hov");
    assert_eq!(hov["contents"]["kind"], "plaintext", "empty caps must get plaintext hover: {hov}");
    let syms = send_lsp_req(
        &cc,
        3,
        "textDocument/documentSymbol",
        json!({ "textDocument": { "uri": "file:///cap.mn" } }),
    )
    .response_result
    .expect("syms");
    assert!(syms[0].get("location").is_some(), "empty caps must get flat SymbolInformation: {syms}");
    let acts = send_lsp_req(
        &cc,
        4,
        "textDocument/codeAction",
        json!({ "textDocument": { "uri": "file:///cap.mn" }, "range": { "start": { "line": 2, "character": 0 }, "end": { "line": 2, "character": 80 } } }),
    )
    .response_result
    .expect("acts");
    assert_eq!(acts.as_array().expect("arr").len(), 0, "empty caps must not emit literal CodeActions: {acts}");
    let _ = send_lsp_req(&cc, 5, "shutdown", Value::Null);
    cc.sender
        .send(Message::Notification(Notification {
            method: "exit".to_string(),
            params: Value::Null,
        }))
        .expect("exit");
    assert_eq!(th.join().expect("join").expect("ok"), 0);

    // 4. Python & TS SDK re-checks: P0-01 huge attempt_id fallback, P0-02 JsonFloat, P1-07 4097 cancels,
    //    P1-08 5000-digit int, P1-09 u64::MAX seq overflow, P1-11 BLAKE3 cryptographic verification!
    let expected_hashes: Vec<(usize, String)> = [0usize, 5, 1024, 1025, 5000]
        .into_iter()
        .map(|len| {
            let data: Vec<u8> = (0..len).map(|i| ((i * 31 + 7) & 0xff) as u8).collect();
            (len, blake3::hash(&data).to_hex().to_string())
        })
        .collect();
    let hashes_json = serde_json::to_string(&expected_hashes).expect("ser");
    let py_dir = manifest_dir().join("sdk").join("python");
    let py_script = format!(
        r#"
import io, json, sys, tempfile
from pathlib import Path
sys.path.insert(0, {py_dir:?})
import mneme_worker as mw

# P1-11: BLAKE3 exact parity with Rust blake3::hash across 0, 5, 1024, 1025, 5000 bytes!
for n, want in json.loads({hashes_json:?}):
    data = bytes(((i * 31 + 7) & 0xff) for i in range(n))
    got = mw.blake3_hex(data)
    assert got == want, f"BLAKE3 mismatch for len={{n}}: got={{got}} want={{want}}"

# Same-length corrupted blob MUST be rejected by read_blob!
with tempfile.TemporaryDirectory() as td:
    good = b"hello world"
    h = mw.blake3_hex(good)
    (Path(td) / f"{{h}}.blob").write_bytes(b"HELLO WORLD") # same len, wrong content
    ctx = mw.InvokeContext("a","i",{{"instance_id":"i","namespace":"e","business_key":"k"}},"e",1,1,None,1000,"Unit",[],lambda m: None, mw.threading.Event())
    try:
        ctx.read_blob(td, {{"blake3": h, "len_bytes": len(good), "encoding": "raw", "retention_ms": 1}})
        raise AssertionError("corrupted same-len blob must fail BLAKE3 check")
    except ValueError as e:
        assert "BLAKE3 integrity mismatch" in str(e)

    # P1-09: u64::MAX seq followed by auto seq MUST raise ValueError!
    ctx.emit_event(mw.val_unit(), chunk_seq=mw.U64_MAX)
    try:
        ctx.emit_event(mw.val_unit())
        raise AssertionError("u64::MAX auto-increment must fail")
    except ValueError as e:
        assert "STREAM_SEQ_OVERFLOW" in str(e)

# P0-01 huge attempt_id + 600-char exception, P1-07 4097 pre-cancels, P1-08 5000-digit JSON int!
w = mw.MnemeWorker()
@w.effect("boom")
def h_boom(ctx):
    raise RuntimeError("X" * 600)
@w.effect("ok")
def h_ok(ctx):
    return mw.val_int(1)

lines = []
for i in range(4097):
    lines.append(json.dumps({{"msg_type":"CancelRequested","attempt_id":f"c-{{i}}","instance_id":"i","emitter_epoch":1}}) + "\n")
lines.append(json.dumps({{"msg_type":"Invoke","attempt_id":"c-0","instance_id":"i","op_id":{{"instance_id":"i","namespace":"ok","business_key":"k"}},"effect_id":"ok","contract_ver":1,"fencing_epoch":1,"deadline_ms":1000,"input":"Unit"}}) + "\n")
lines.append('{{"x":' + ('9' * 5000) + '}}\n')
big_aid = "A" * (mw.MAX_NDJSON_LINE_BYTES - 300)
lines.append(json.dumps({{"msg_type":"Invoke","attempt_id":big_aid,"instance_id":"i","op_id":{{"instance_id":"i","namespace":"boom","business_key":"k"}},"effect_id":"boom","contract_ver":1,"fencing_epoch":1,"deadline_ms":1000,"input":"Unit"}}) + "\n")
lines.append(json.dumps({{"msg_type":"Invoke","attempt_id":"after-5k","instance_id":"i","op_id":{{"instance_id":"i","namespace":"ok","business_key":"k"}},"effect_id":"ok","contract_ver":1,"fencing_epoch":1,"deadline_ms":1000,"input":"Unit"}}) + "\n")

class FakeBuf:
    def __init__(self, b: bytes): self.buffer = io.BytesIO(b)
out_b = FakeBuf(b"")
oi, oo = sys.stdin, sys.stdout
sys.stdin, sys.stdout = FakeBuf("".join(lines).encode("utf-8")), out_b
try:
    w.serve_forever()
finally:
    sys.stdin, sys.stdout = oi, oo
raw_lines = [l for l in out_b.buffer.getvalue().splitlines() if l.strip()]
for rl in raw_lines:
    assert len(rl) + 1 <= mw.MAX_NDJSON_LINE_BYTES
msgs = {{json.loads(rl)["attempt_id"]: json.loads(rl) for rl in raw_lines}}
assert msgs["c-0"]["msg_type"] == "Failed" and msgs["c-0"]["error"] == {{"Str": "CANCELLED"}}
assert msgs[big_aid]["msg_type"] == "Unknown"
assert msgs["after-5k"]["msg_type"] == "Completed"
print("PY_RECHECK_OK")
"#,
        py_dir = py_dir.to_str().expect("py"),
        hashes_json = hashes_json,
    );
    let py_out = Command::new("python").args(["-c", &py_script]).output().expect("py recheck");
    assert!(
        py_out.status.success() && String::from_utf8_lossy(&py_out.stdout).contains("PY_RECHECK_OK"),
        "py recheck failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&py_out.stdout),
        String::from_utf8_lossy(&py_out.stderr)
    );

    // TypeScript re-checks on every discovered TS runtime (P2-04: Bun and/or Node 22.18+)
    let ts_mod = manifest_dir()
        .join("sdk")
        .join("typescript")
        .join("mneme_worker.ts");
    let ts_url = ts_mod.to_str().expect("ts").replace('\\', "/");
    let ts_runtimes: Vec<&str> = ["bun", "node"]
        .into_iter()
        .filter(|rt| {
            Command::new(rt)
                .args(["-e", "const x: number = 1; if (x !== 1) process.exit(1);"])
                .output()
                .is_ok_and(|o| o.status.success())
        })
        .collect();
    assert!(!ts_runtimes.is_empty(), "need Bun or Node 22.18+");
    for rt in &ts_runtimes {
        let ts_script = format!(
            r#"
import * as fs from "node:fs";
import * as path from "node:path";
import {{
  MnemeWorker, InvokeContext, parseLosslessJson, validateVal, blake3Hex,
  valUnit, valInt, U64_MAX, MAX_NDJSON_LINE_BYTES
}} from "{ts_url}";

// P0-02: Fractional JSON number MUST NOT round into an accepted integer!
let fracThrew = false;
try {{ validateVal(parseLosslessJson('{{"Int":1.00000000000000001}}')); }} catch {{ fracThrew = true; }}
if (!fracThrew) throw new Error("fractional JSON number was accepted as Val::Int");

// P1-11: BLAKE3 exact parity with Rust across 0, 5, 1024, 1025, 5000 bytes!
const expected: [number, string][] = JSON.parse({hashes_json:?});
for (const [n, want] of expected) {{
  const data = new Uint8Array(n);
  for (let i = 0; i < n; i++) data[i] = (i * 31 + 7) & 0xff;
  const got = blake3Hex(data);
  if (got !== want) throw new Error(`TS BLAKE3 mismatch len=${{n}}: got=${{got}} want=${{want}}`);
}}

// P1-11: Same-length corrupted blob MUST fail readBlob!
const tmpDir = {blob_dir:?};
const good = new Uint8Array([104, 101, 108, 108, 111]);
const h = blake3Hex(good);
fs.writeFileSync(path.join(tmpDir, `${{h}}.blob`), new Uint8Array([72, 69, 76, 76, 79]));
const ctx = new InvokeContext({{
  attempt_id: "a", instance_id: "i", op_id: {{ instance_id: "i", namespace: "e", business_key: "k" }},
  effect_id: "e", contract_ver: 1n, fencing_epoch: 1n, dedup_key: null, deadline_ms: 1000n, input: "Unit", blob_refs: []
}}, () => {{}});
let corruptThrew = false;
try {{ ctx.readBlob(tmpDir, {{ blake3: h, len_bytes: 5n, encoding: "raw", retention_ms: 1n }}); }} catch (e) {{
  corruptThrew = String(e).includes("BLAKE3 integrity mismatch");
}}
if (!corruptThrew) throw new Error("corrupted same-len blob passed TS readBlob");

// P1-09: u64::MAX followed by auto seq MUST throw!
ctx.emitEvent(valUnit(), {{ chunkSeq: U64_MAX }});
let ovfThrew = false;
try {{ ctx.emitEvent(valUnit()); }} catch (e) {{ ovfThrew = String(e).includes("STREAM_SEQ_OVERFLOW"); }}
if (!ovfThrew) throw new Error("TS u64::MAX auto-increment did not throw");

console.log("TS_RECHECK_OK");
"#,
            ts_url = ts_url,
            hashes_json = hashes_json,
            blob_dir = dir.to_str().expect("dir"),
        );
        let ts_out = Command::new(rt).args(["-e", &ts_script]).output().expect("ts recheck");
        assert!(
            ts_out.status.success() && String::from_utf8_lossy(&ts_out.stdout).contains("TS_RECHECK_OK"),
            "ts ({rt}) recheck failed:\nstdout={}\nstderr={}",
            String::from_utf8_lossy(&ts_out.stdout),
            String::from_utf8_lossy(&ts_out.stderr)
        );

        // Live TS subprocess test for P0-01 (huge attempt_id fallback) & P1-07 (4097 pre-cancels)!
        let live_ts = format!(
            r#"
import {{ MnemeWorker, valInt }} from "{ts_url}";
const w = new MnemeWorker();
w.register("boom", () => {{ throw new Error("X".repeat(600)); }});
w.register("ok", () => valInt(1));
await w.serveForever();
"#
        );
        let mut child = Command::new(rt)
            .args(["-e", &live_ts])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn ts live");
        let big_aid = "A".repeat(MAX_NDJSON_LINE_BYTES - 300);
        {
            let mut stdin = child.stdin.take().expect("stdin");
            for i in 0..4097 {
                writeln!(
                    stdin,
                    r#"{{"msg_type":"CancelRequested","attempt_id":"c-{i}","instance_id":"i","emitter_epoch":1}}"#
                )
                .expect("w");
            }
            writeln!(
                stdin,
                r#"{{"msg_type":"Invoke","attempt_id":"c-0","instance_id":"i","op_id":{{"instance_id":"i","namespace":"ok","business_key":"k"}},"effect_id":"ok","contract_ver":1,"fencing_epoch":1,"deadline_ms":1000,"input":"Unit"}}"#
            )
            .expect("w");
            writeln!(
                stdin,
                r#"{{"msg_type":"Invoke","attempt_id":"{big_aid}","instance_id":"i","op_id":{{"instance_id":"i","namespace":"boom","business_key":"k"}},"effect_id":"boom","contract_ver":1,"fencing_epoch":1,"deadline_ms":1000,"input":"Unit"}}"#
            )
            .expect("w");
            stdin.flush().expect("flush");
        }
        let out = child.wait_with_output().expect("wait ts live");
        assert!(out.status.success(), "TS live crashed: {}", String::from_utf8_lossy(&out.stderr));
        let lines: Vec<String> = String::from_utf8(out.stdout)
            .expect("utf8")
            .lines()
            .filter(|l| !l.trim().is_empty())
            .map(str::to_string)
            .collect();
        for l in &lines {
            assert!(l.len() < MAX_NDJSON_LINE_BYTES, "TS emitted oversized line: {}", l.len());
        }
        let msgs: Vec<WorkerMessage> = lines
            .iter()
            .map(|l| serde_json::from_str::<WorkerMessage>(l).expect("valid WorkerMessage"))
            .collect();
        assert!(msgs.iter().any(|m| matches!(m, WorkerMessage::Failed { attempt_id, error, .. } if attempt_id.0 == "c-0" && *error == Val::Str("CANCELLED".to_string()))));
        assert!(msgs.iter().any(|m| matches!(m, WorkerMessage::Unknown { attempt_id, .. } if attempt_id.0 == big_aid)));
    }

    // 5. P1-17: Oversized Invoke frame MUST NOT claim outbox attempt in ledger!
    let mut ledger = Ledger::open_in_memory().expect("mem");
    let mut blobs = mneme::blob::BlobStore::in_memory();
    ledger
        .create_instance("inst-p17", &ArtifactId("a".to_string()), 100)
        .expect("inst");
    let big_dk = "D".repeat(MAX_NDJSON_LINE_BYTES);
    let op = OperationId::new("inst-p17", "e", "k1");
    let (_seq, att) = ledger
        .record_initial_intent(
            "inst-p17",
            1,
            &op,
            &EffectId("e".to_string()),
            1,
            None,
            &Val::Unit,
            Some(&big_dk),
            None,
            101,
        )
        .expect("intent");
    let mut client =
        StdioWorkerClient::spawn(mneme_exe().to_str().expect("exe"), &["worker-mock"]).expect("spawn");
    let invoke = WorkerMessage::Invoke {
        attempt_id: att.clone(),
        instance_id: "inst-p17".to_string(),
        op_id: op.clone(),
        effect_id: EffectId("e".to_string()),
        contract_ver: 1,
        fencing_epoch: 1,
        dedup_key: Some(big_dk),
        deadline_ms: 1000,
        input: Val::Unit,
        blob_refs: Vec::new(),
    };
    let err = client
        .invoke_and_ingest(&mut ledger, &mut blobs, invoke, 1024, 102)
        .expect_err("oversized metadata Invoke must fail");
    assert!(matches!(err, WorkerError::Protocol(ref s) if s.contains("NDJSON_LINE_TOO_LONG")));
    // Outbox attempt MUST remain unclaimed (`DISPATCHED`, NOT `CLAIMED`)!
    let outbox = ledger.list_outbox("inst-p17").expect("outbox");
    assert_eq!(outbox.len(), 1);
    assert_eq!(outbox[0].status, "DISPATCHED", "P1-17: oversized Invoke must NOT claim outbox!");
    let _ = client.shutdown();

    // 6. Round-2 & Round-3 counterexamples:
    // (a) P0-06 recursive Result-mediated aliases: nested `Ok(Ok(42))` & `Ok(Ok(op))`
    let nested_non_op = r#"artifact "a"; workflow w() { let r = Ok(Ok(42)); try t = r; try b = t; obligation @st settle(b) -> _; return unit; }"#;
    let nested_err = compile_mneme(nested_non_op).expect_err("nested Ok(Ok(42)) -> settle(b) must fail");
    assert!(nested_err.static_validation_errors.iter().any(|e| e.contains("statically not an OpRef")), "{nested_err:?}");

    let nested_ok_op_match_unit = r#"artifact "a";
workflow w() { return unit; }
on_late_event(ev, op) {
    let r = Ok(Ok(op));
    try t = r;
    try b = t;
    match b {
        unit => { obligation @st settle(op) -> _; return unit; }
        _ => return unit;
    }
}
"#;
    let nested_op_prog = compile_mneme(nested_ok_op_match_unit).expect("compiles");
    assert!(
        !nested_op_prog.workflow.on_late_event.as_ref().expect("late").has_reachable_actionable_disposition(&nested_op_prog.contracts),
        "P0-06: nested `Ok(Ok(op))` -> `match b {{ unit => settle(op) }}` MUST NOT satisfy L2!"
    );

    let unreachable_wild_after_ok = r#"artifact "a";
workflow w() { return unit; }
on_late_event(ev, op) {
    let r = Ok(Ok(op));
    try t = r;
    match t {
        Ok(b) => return unit;
        _ => { obligation @st settle(op) -> _; return unit; }
    }
}
"#;
    let uw_prog = compile_mneme(unreachable_wild_after_ok).expect("compiles");
    assert!(
        !uw_prog.workflow.on_late_event.as_ref().expect("late").has_reachable_actionable_disposition(&uw_prog.contracts),
        "P0-06: unreachable `_` after exhaustive `Ok(b)` on known-Ok `t` MUST NOT satisfy L2!"
    );

    let try_on_opref = r#"artifact "a";
effect "e" external_write {}
workflow w() { return unit; }
on_late_event(ev, op) {
    try b = op;
    obligation @st settle(op) -> _;
    return unit;
}
"#;
    let try_op_err = compile_mneme(try_on_opref).expect_err("try b = op must fail static validation");
    assert!(
        try_op_err
            .static_validation_errors
            .iter()
            .any(|e| e.contains("statically not a Result")),
        "got {try_op_err:?}"
    );

    // P0-06 Round-6: `settle` returns Bool (not Result), `escalate` returns OpRef (not Result) -> `try` on either MUST fail!
    let try_on_settle = r#"artifact "a";
effect "e" external_write {}
workflow w() { return unit; }
on_late_event(ev, op) {
    obligation @st settle(op) -> r;
    try b = r;
    return b;
}
"#;
    let try_settle_err = compile_mneme(try_on_settle).expect_err("try on settle bool must fail");
    assert!(
        try_settle_err
            .static_validation_errors
            .iter()
            .any(|e| e.contains("statically not a Result")),
        "got {try_settle_err:?}"
    );
    let try_on_escalate = r#"artifact "a";
effect "e" external_write {}
workflow w() { return unit; }
on_late_event(ev, op) {
    obligation @es escalate(op, "ops", "reason") -> r;
    try b = r;
    return b;
}
"#;
    let try_esc_err = compile_mneme(try_on_escalate).expect_err("try on escalate OpRef must fail");
    assert!(
        try_esc_err
            .static_validation_errors
            .iter()
            .any(|e| e.contains("statically not a Result")),
        "got {try_esc_err:?}"
    );

    let let_try_non_op = r#"artifact "a"; workflow w() { let r = Ok(42); try b = r; obligation @st settle(b) -> _; return unit; }"#;
    let let_try_err = compile_mneme(let_try_non_op).expect_err("let r = Ok(42); try b = r; settle(b) must fail");
    assert!(let_try_err.static_validation_errors.iter().any(|e| e.contains("statically not an OpRef")), "{let_try_err:?}");

    let try_ok_op_match_unit = r#"artifact "a";
workflow w() { return unit; }
on_late_event(ev, op) {
    try b = Ok(op);
    match b {
        unit => { obligation @st settle(op) -> _; return unit; }
        _ => return unit;
    }
}
"#;
    let try_op_prog = compile_mneme(try_ok_op_match_unit).expect("compiles");
    assert!(
        !try_op_prog.workflow.on_late_event.as_ref().expect("late").has_reachable_actionable_disposition(&try_op_prog.contracts),
        "P0-06: Result-mediated `try b = Ok(op); match b {{ unit => settle(op) }}` MUST NOT satisfy L2!"
    );

    // Round-7 P0-06: Reconcile returns `Result<Bool, Str>` -> both `try` and `match` payloads are `NonOpRef`!
    for bad_reconcile in [
        r#"artifact "a";
effect "billing.query" read_only {}
workflow w() { return unit; }
on_late_event(ev, op) {
    obligation @r reconcile(op, "billing.query") -> q;
    try b = q;
    obligation @st settle(b) -> _;
    return unit;
}
"#,
        r#"artifact "a";
effect "billing.query" read_only {}
workflow w() { return unit; }
on_late_event(ev, op) {
    obligation @r reconcile(op, "billing.query") -> q;
    match q {
        Ok(b) => { obligation @st settle(b) -> _; return unit; }
        Err(e) => return unit;
    }
}
"#,
        r#"artifact "a";
effect "billing.query" read_only {}
workflow w() { return unit; }
on_late_event(ev, op) {
    obligation @r reconcile(op, "billing.query") -> q;
    match q {
        Ok(b) => return unit;
        Err(e) => { obligation @st settle(e) -> _; return unit; }
    }
}
"#,
    ] {
        let err = compile_mneme(bad_reconcile)
            .expect_err("P0-06: unwrapped reconcile Bool/Str payload MUST be rejected as settle target!");
        assert!(
            err.static_validation_errors
                .iter()
                .any(|e| e.contains("statically not an OpRef")),
            "got {err:?}"
        );
    }
    // Round-8 P1: Static ResultOf pattern compatibility, exhaustion & unreachable-arm checks!
    let bad_incompat = r#"artifact "a";
effect "billing.query" read_only {}
workflow w() { return unit; }
on_late_event(ev, op) {
    obligation @r reconcile(op, "billing.query") -> q;
    match q {
        unit => { obligation @st settle(op) -> _; return unit; }
        _ => return unit;
    }
}
"#;
    let err_inc = compile_mneme(bad_incompat).expect_err("incompatible pattern on ResultOf must fail");
    assert!(
        err_inc.static_validation_errors.iter().any(|e| e.contains("incompatible with Result")),
        "got {err_inc:?}"
    );

    let bad_unreach = r#"artifact "a";
effect "billing.query" read_only {}
workflow w() { return unit; }
on_late_event(ev, op) {
    obligation @r reconcile(op, "billing.query") -> q;
    match q {
        Ok(b) => return unit;
        Err(e) => return unit;
        _ => { obligation @st settle(op) -> _; return unit; }
    }
}
"#;
    let err_unr = compile_mneme(bad_unreach).expect_err("unreachable arm after Ok+Err must fail");
    assert!(
        err_unr.static_validation_errors.iter().any(|e| e.contains("Unreachable match arm")),
        "got {err_unr:?}"
    );

    let bad_incomp = r#"artifact "a";
effect "billing.query" read_only {}
workflow w() { return unit; }
on_late_event(ev, op) {
    obligation @r reconcile(op, "billing.query") -> q;
    match q {
        Ok(b) => return unit;
    }
}
"#;
    let err_nonexh = compile_mneme(bad_incomp).expect_err("non-exhaustive ResultOf match must fail");
    assert!(
        err_nonexh.static_validation_errors.iter().any(|e| e.contains("Non-exhaustive Result match")),
        "got {err_nonexh:?}"
    );
    // And valid reconcile -> try -> branch -> settle(op) MUST still compile and pass L2!
    let good_reconcile = r#"artifact "a";
effect "billing.query" read_only {}
workflow w() { return unit; }
on_late_event(ev, op) {
    obligation @r reconcile(op, "billing.query") -> q;
    try b = q;
    if b {
        obligation @st settle(op) -> _;
        return Ok("settled");
    } else {
        return Ok("not_settled");
    }
}
"#;
    let good_rec_prog = compile_mneme(good_reconcile).expect("valid reconcile->try->settle(op) must compile");
    assert!(
        good_rec_prog
            .workflow
            .on_late_event
            .as_ref()
            .expect("late")
            .has_reachable_actionable_disposition(&good_rec_prog.contracts),
        "valid reconcile->try->settle(op) must satisfy L2"
    );

    // (b) P0-09 non-ASCII UTF-8 path (e.g. CJK `数据`) opens cleanly read-only with ZERO sidecars!
    let cjk_dir = dir.join("数据");
    std::fs::create_dir_all(&cjk_dir).expect("mkdir cjk");
    let cjk_db = cjk_dir.join("ledger.db");
    {
        let mut l = Ledger::open_file(&cjk_db).expect("open cjk");
        l.create_instance("icjk", &ArtifactId("a1".to_string()), 100).expect("inst");
        l.checkpoint_truncate().expect("ckpt");
    }
    let ro_cjk = Ledger::open_existing_read_only(&cjk_db).expect("ro open CJK path");
    assert!(!ro_cjk.ledger_id().is_empty());
    assert!(!PathBuf::from(format!("{}-wal", cjk_db.display())).exists());
    assert!(!PathBuf::from(format!("{}-shm", cjk_db.display())).exists());

    // Live WAL uncheckpointed-frame read-only visibility test (P0-09 Round-6):
    // Keep a writer open with uncheckpointed WAL frames and verify `open_existing_read_only`
    // sees the newly committed instance without mutating the ledger directory!
    let live_wal_db = dir.join("live_wal.db");
    let mut live_writer = Ledger::open_file(&live_wal_db).expect("open live wal");
    live_writer
        .create_instance("inst-uncheckpointed", &ArtifactId("a-live".to_string()), 500)
        .expect("create live inst");
    let live_wal_sidecar = PathBuf::from(format!("{}-wal", live_wal_db.display()));
    assert!(
        live_wal_sidecar.metadata().map(|m| m.len() > 0).unwrap_or(false),
        "live writer should have uncheckpointed WAL frames"
    );
    let ro_live = Ledger::open_existing_read_only(&live_wal_db).expect("ro live wal");
    let snap = ro_live
        .get_instance("inst-uncheckpointed")
        .expect("must see uncheckpointed WAL instance!");
    assert_eq!(snap.artifact_id.0, "a-live");
    drop(live_writer);

    // (c) P1-02 Return diagnostic points to line 9 (`Unknown(u)` branch) even when reusing `x` AND parenthesizing `match (x)`!
    for (scrutinee, inner_name) in [("x", "y"), ("x", "x"), ("(x)", "x"), ("((x))", "x")] {
        let branch_ret_src = format!(
            "artifact \"a\";\neffect \"e\" external_write {{}}\nworkflow w() {{\n    perform @s \"e\"(\"k\", unit) -> x;\n    match {scrutinee} {{\n        Committed(v) => return v;\n        Failed(f) => return f;\n        Unknown(u) => {{\n            perform @t \"e\"(\"k2\", unit) -> {inner_name};\n            return unit;\n        }}\n    }}\n}}\n"
        );
        let br_diags = compute_diagnostics(&branch_ret_src);
        let unhandled = br_diags
            .iter()
            .find(|d| {
                d.message.contains("Unhandled external Outcome")
                    && d.message.contains(&format!("\"{inner_name}\""))
            })
            .expect("unhandled diag");
        assert_eq!(
            unhandled.range.start.line, 9,
            "P1-02: Unhandled Outcome `{inner_name}` under `match {scrutinee}` must highlight line 9, got {unhandled:?}"
        );
    }

    // (d) P0-01 Python lone surrogate exception (`"\ud800"`) & TS `throw Object.create(null)` emit Unknown and survive!
    let py_surr = format!(
        r#"
import io, json, sys
sys.path.insert(0, {py_dir:?})
import mneme_worker as mw
w = mw.MnemeWorker()
@w.effect("boom")
def h_boom(ctx): raise RuntimeError("\ud800")
@w.effect("ok")
def h_ok(ctx): return mw.val_int(9)
big = "B" * (mw.MAX_NDJSON_LINE_BYTES - 300)
lines = [
    json.dumps({{"msg_type":"Invoke","attempt_id":big,"instance_id":"i","op_id":{{"instance_id":"i","namespace":"boom","business_key":"k"}},"effect_id":"boom","contract_ver":1,"fencing_epoch":1,"deadline_ms":1000,"input":"Unit"}}) + "\n",
    json.dumps({{"msg_type":"Invoke","attempt_id":"after-surr","instance_id":"i","op_id":{{"instance_id":"i","namespace":"ok","business_key":"k"}},"effect_id":"ok","contract_ver":1,"fencing_epoch":1,"deadline_ms":1000,"input":"Unit"}}) + "\n",
]
class FakeBuf:
    def __init__(self, b: bytes): self.buffer = io.BytesIO(b)
out_b = FakeBuf(b"")
oi, oo = sys.stdin, sys.stdout
sys.stdin, sys.stdout = FakeBuf("".join(lines).encode("utf-8")), out_b
try: w.serve_forever()
finally: sys.stdin, sys.stdout = oi, oo
msgs = {{json.loads(l)["attempt_id"]: json.loads(l) for l in out_b.buffer.getvalue().splitlines() if l.strip()}}
assert msgs[big]["msg_type"] == "Unknown" and msgs["after-surr"]["msg_type"] == "Completed"
print("PY_SURR_OK")
"#,
        py_dir = py_dir.to_str().expect("py")
    );
    let py_s_out = Command::new("python").args(["-c", &py_surr]).output().expect("py surr");
    assert!(
        py_s_out.status.success() && String::from_utf8_lossy(&py_s_out.stdout).contains("PY_SURR_OK"),
        "py lone surrogate failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&py_s_out.stdout),
        String::from_utf8_lossy(&py_s_out.stderr)
    );

    let ts_null_proto = format!(
        r#"
import {{ MnemeWorker, WorkerUnknownError, WorkerFailedError, valInt }} from "{ts_url}";
const w = new MnemeWorker();
w.register("boom", () => {{ throw Object.create(null); }});
w.register("proxy_boom", () => {{ const r = Proxy.revocable({{}}, {{}}); r.revoke(); throw r.proxy; }});
w.register("bad_unk_proto", () => {{ throw Object.create(WorkerUnknownError.prototype); }});
w.register("bad_fail_proto", () => {{ throw Object.create(WorkerFailedError.prototype); }});
w.register("surr_fail", () => {{ throw new WorkerFailedError({{ Str: "\ud800" }}); }});
w.register("ok", () => valInt(7));
await w.serveForever();
"#
    );
    let mut ts_c = Command::new(ts_runtimes[0])
        .args(["-e", &ts_null_proto])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn ts null proto");
    {
        let mut stdin = ts_c.stdin.take().expect("stdin");
        writeln!(stdin, r#"{{"msg_type":"Invoke","attempt_id":"a1","instance_id":"i","op_id":{{"instance_id":"i","namespace":"boom","business_key":"k"}},"effect_id":"boom","contract_ver":1,"fencing_epoch":1,"deadline_ms":1000,"input":"Unit"}}"#).expect("w");
        writeln!(stdin, r#"{{"msg_type":"Invoke","attempt_id":"a1p","instance_id":"i","op_id":{{"instance_id":"i","namespace":"proxy_boom","business_key":"k"}},"effect_id":"proxy_boom","contract_ver":1,"fencing_epoch":1,"deadline_ms":1000,"input":"Unit"}}"#).expect("w");
        writeln!(stdin, r#"{{"msg_type":"Invoke","attempt_id":"a1u","instance_id":"i","op_id":{{"instance_id":"i","namespace":"bad_unk_proto","business_key":"k"}},"effect_id":"bad_unk_proto","contract_ver":1,"fencing_epoch":1,"deadline_ms":1000,"input":"Unit"}}"#).expect("w");
        writeln!(stdin, r#"{{"msg_type":"Invoke","attempt_id":"a1f","instance_id":"i","op_id":{{"instance_id":"i","namespace":"bad_fail_proto","business_key":"k"}},"effect_id":"bad_fail_proto","contract_ver":1,"fencing_epoch":1,"deadline_ms":1000,"input":"Unit"}}"#).expect("w");
        writeln!(stdin, r#"{{"msg_type":"Invoke","attempt_id":"a1s","instance_id":"i","op_id":{{"instance_id":"i","namespace":"surr_fail","business_key":"k"}},"effect_id":"surr_fail","contract_ver":1,"fencing_epoch":1,"deadline_ms":1000,"input":"Unit"}}"#).expect("w");
        writeln!(stdin, r#"{{"msg_type":"Invoke","attempt_id":"a2","instance_id":"i","op_id":{{"instance_id":"i","namespace":"ok","business_key":"k"}},"effect_id":"ok","contract_ver":1,"fencing_epoch":1,"deadline_ms":1000,"input":"Unit"}}"#).expect("w");
        stdin.flush().expect("f");
    }
    let ts_np_out = ts_c.wait_with_output().expect("wait");
    assert!(ts_np_out.status.success(), "TS null-proto/proxy/malformed crashed: {}", String::from_utf8_lossy(&ts_np_out.stderr));
    let np_msgs: Vec<WorkerMessage> = String::from_utf8(ts_np_out.stdout)
        .expect("utf8")
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str::<WorkerMessage>(l).expect("msg"))
        .collect();
    assert!(np_msgs.iter().any(|m| matches!(m, WorkerMessage::Unknown { attempt_id, .. } if attempt_id.0 == "a1")));
    assert!(np_msgs.iter().any(|m| matches!(m, WorkerMessage::Unknown { attempt_id, .. } if attempt_id.0 == "a1p")));
    assert!(np_msgs.iter().any(|m| matches!(m, WorkerMessage::Unknown { attempt_id, .. } if attempt_id.0 == "a1u")));
    assert!(np_msgs.iter().any(|m| matches!(m, WorkerMessage::Unknown { attempt_id, .. } if attempt_id.0 == "a1f")));
    assert!(np_msgs.iter().any(|m| matches!(m, WorkerMessage::Unknown { attempt_id, .. } if attempt_id.0 == "a1s")));
    assert!(np_msgs.iter().any(|m| matches!(m, WorkerMessage::Completed { attempt_id, output, .. } if attempt_id.0 == "a2" && *output == Val::Int(7))));

    let _ = std::fs::remove_dir_all(&dir);
}
