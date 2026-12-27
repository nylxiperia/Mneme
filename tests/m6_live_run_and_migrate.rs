//! M6 Integration Suite: Live Execution Closure (`mneme run`) & Automated L4 Pre-Fetch Migration (`mneme migrate`).
//! Exercises real Python (`sdk/python/mneme_worker.py`) AND TypeScript (`sdk/typescript/mneme_worker.ts`)
//! subprocess workers end-to-end through the `mneme` CLI against persistent SQLite WAL ledgers.

mod common;

use common::{probe_python_runtime, probe_ts_runtimes};
use mneme::ir::{EffectId, OperationId, Val};
use mneme::ledger::{Ledger, ObligationState, PublicFactKind};
use mneme::syntax::compile_mneme;
use serde_json::Value;
use std::path::PathBuf;
use std::process::Command;

fn mneme_exe() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_mneme"))
}

fn manifest_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

const LIVE_BILLING_V1: &str = r#"// Live Billing Release v1 (retains per-item query_charge)
artifact "live-billing-v1";
semantics 1;
fuel 10000;

effect "billing.query_charge" read_only { version: 1 }

effect "billing.charge" external_write {
    version: 1,
    delivery: no_auto_retry,
    dedup: idempotent_by("idemp_key", 86400000),
    reconcile: "billing.query_charge",
    compensate: "billing.refund",
}

effect "billing.refund" external_write {
    version: 1,
    delivery: auto_retry(2, 100),
    dedup: idempotent_by("idemp_key", 86400000),
}

retain_queries ["billing.query_charge"];
retain_aggregate true;

workflow checkout(order_id) {
    perform @s_charge "billing.charge"(order_id, {
        order_id: order_id,
        amount: 100,
        idemp_key: concat("chg:", order_id),
    }) -> out;
    match out {
        Committed(v) => return Ok(v);
        Failed(e) => return Err(e);
        Unknown(_op_ref) => return Err("unknown_pending");
    }
}

on_late_event(ev, op_ref) {
    match ev {
        LateChargeSucceeded(payload) => {
            if payload.cancelled {
                perform @s_refund "billing.refund"(payload.order_id, {
                    order_id: payload.order_id,
                    idemp_key: concat("ref:", payload.order_id),
                }) -> ref_out;
                match ref_out {
                    Committed(_) => {
                        obligation @s_settle_ref settle(op_ref) -> _;
                        return Ok("refunded_and_settled");
                    }
                    Failed(_) => {
                        obligation @s_esc escalate(op_ref, "refund-ops", "failed") -> _;
                        return Err("escalated");
                    }
                    Unknown(_) => return Err("refund_unknown");
                }
            } else {
                obligation @s_settle_ok settle(op_ref) -> _;
                return Ok("settled");
            }
        }
        _ => return Ok("ignored");
    }
}

on_unknown_recovery(ev, op_ref) {
    obligation @s_rec reconcile(op_ref, "billing.query_charge") -> rec_res;
    match rec_res {
        Ok(committed) => {
            if committed {
                obligation @s_settle_rec settle(op_ref) -> _;
                return Ok("reconciled_committed");
            } else {
                obligation @s_settle_neg settle(op_ref) -> _;
                return Ok("reconciled_not_committed");
            }
        }
        Err(_) => {
            obligation @s_esc_rec escalate(op_ref, "ops", "query_failed") -> _;
            return Err("escalated");
        }
    }
}

frozen_vow "vow:live-billing-v1" {
    commitment cancel_specific("billing.charge", "billing.refund", ["ord-3"]);
}
"#;

const LIVE_BILLING_V2_RETIRE_QUERY: &str = r#"// Live Billing Release v2 (retires per-item billing.query_charge!)
artifact "live-billing-v2-retire-query";
semantics 1;
fuel 10000;

effect "billing.charge" external_write {
    version: 1,
    delivery: no_auto_retry,
    dedup: idempotent_by("idemp_key", 86400000),
    compensate: "billing.refund",
}

effect "billing.refund" external_write {
    version: 1,
    delivery: auto_retry(2, 100),
    dedup: idempotent_by("idemp_key", 86400000),
}

retain_queries [];
retain_evidence ["ord-3"];
retain_aggregate true;

workflow checkout(order_id) {
    perform @s_charge "billing.charge"(order_id, {
        order_id: order_id,
        amount: 100,
        idemp_key: concat("chg:", order_id),
    }) -> out;
    match out {
        Committed(v) => return Ok(v);
        Failed(e) => return Err(e);
        Unknown(_op_ref) => return Err("unknown_pending");
    }
}

on_late_event(ev, op_ref) {
    match ev {
        LateChargeSucceeded(payload) => {
            if payload.cancelled {
                perform @s_refund "billing.refund"(payload.order_id, {
                    order_id: payload.order_id,
                    idemp_key: concat("ref:", payload.order_id),
                }) -> ref_out;
                match ref_out {
                    Committed(_) => {
                        obligation @s_settle_ref settle(op_ref) -> _;
                        return Ok("refunded_and_settled");
                    }
                    Failed(_) => {
                        obligation @s_esc escalate(op_ref, "refund-ops", "failed") -> _;
                        return Err("escalated");
                    }
                    Unknown(_) => return Err("refund_unknown");
                }
            } else {
                obligation @s_settle_ok settle(op_ref) -> _;
                return Ok("settled");
            }
        }
        _ => return Ok("ignored");
    }
}

frozen_vow "vow:live-billing-v2" {
    commitment cancel_specific("billing.charge", "billing.refund", ["ord-3"]);
}
"#;

const LIVE_BILLING_V1_CANCEL_ANY: &str = r#"
artifact "live-billing-v1-any";
semantics 1;
fuel 10000;

effect "billing.query_charge" read_only { version: 1 }

effect "billing.charge" external_write {
    version: 1,
    delivery: no_auto_retry,
    dedup: idempotent_by("idemp_key", 86400000),
    reconcile: "billing.query_charge",
    compensate: "billing.refund",
}

effect "billing.refund" external_write {
    version: 1,
    delivery: auto_retry(2, 100),
    dedup: idempotent_by("idemp_key", 86400000),
}

retain_queries ["billing.query_charge"];
retain_aggregate true;

workflow checkout(order_id) {
    perform @s_charge "billing.charge"(order_id, {
        order_id: order_id,
        amount: 100,
        idemp_key: concat("chg:", order_id),
    }) -> out;
    match out {
        Committed(v) => return Ok(v);
        Failed(e) => return Err(e);
        Unknown(_op_ref) => return Err("unknown_pending");
    }
}

on_late_event(ev, op_ref) {
    obligation @s_settle settle(op_ref) -> _;
    return Ok("settled");
}

frozen_vow "vow:live-billing-v1-any" {
    commitment cancel_any("billing.charge", "billing.refund", ["ord-1", "ord-2", "ord-3", "ord-4", "ord-5", "ord-6", "ord-7", "ord-8"]);
}
"#;

fn run_live_end_to_end_for_worker(lang: &str, worker_bin: &str, worker_base_args: &[&str]) {
    let dir = std::env::temp_dir().join(format!("mneme_m6_live_{lang}_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("mkdir");

    let v1_path = dir.join("v1.mn");
    let v2_path = dir.join("v2.mn");
    let db_path = dir.join("ledger.db");
    let blob_dir = dir.join("blobs");
    std::fs::write(&v1_path, LIVE_BILLING_V1).expect("write v1");
    std::fs::write(&v2_path, LIVE_BILLING_V2_RETIRE_QUERY).expect("write v2");

    // 1. Live `mneme run`: creates instance, invokes real polyglot worker, persists stream + receipt!
    let mut cmd1 = Command::new(mneme_exe());
    cmd1.args([
        "run",
        "--program",
        v1_path.to_str().expect("p"),
        "--ledger",
        db_path.to_str().expect("db"),
        "--instance",
        "inst-live",
        "--worker",
        worker_bin,
        "--blob-dir",
        blob_dir.to_str().expect("b"),
        "--args",
        r#"[{"Str":"ord-1"}]"#,
        "--now-ms",
        "1000",
    ]);
    for a in worker_base_args {
        cmd1.args(["--worker-arg", a]);
    }
    let out1 = cmd1.output().expect("mneme run 1");
    assert!(
        out1.status.success(),
        "{lang} mneme run 1 failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&out1.stdout),
        String::from_utf8_lossy(&out1.stderr)
    );
    let rep1: Value = serde_json::from_slice(&out1.stdout).expect("rep1 json");
    assert_eq!(rep1["schema_version"], "mneme.run.v1");
    assert_eq!(rep1["resumed_existing_instance"], false);
    assert_eq!(rep1["live_dispatches"], 1);
    assert_eq!(rep1["replayed_hits"], 0);
    assert_eq!(rep1["persisted_stream_chunks"], 1);
    assert_eq!(rep1["discarded_stream_chunks"], 1);
    assert_eq!(rep1["unsettled_obligations"], 1);
    assert_eq!(rep1["value"]["ResultOk"]["Record"]["lang"]["Str"], lang);

    // 2. Resume `mneme run` on same instance: replays journal with ZERO duplicate external dispatch!
    let mut cmd2 = Command::new(mneme_exe());
    cmd2.args([
        "run",
        "--program",
        v1_path.to_str().expect("p"),
        "--ledger",
        db_path.to_str().expect("db"),
        "--instance",
        "inst-live",
        "--worker",
        worker_bin,
        "--blob-dir",
        blob_dir.to_str().expect("b"),
        "--args",
        r#"[{"Str":"ord-1"}]"#,
        "--now-ms",
        "1010",
    ]);
    for a in worker_base_args {
        cmd2.args(["--worker-arg", a]);
    }
    let out2 = cmd2.output().expect("mneme run 2");
    assert!(out2.status.success(), "{lang} resume failed");
    let rep2: Value = serde_json::from_slice(&out2.stdout).expect("rep2 json");
    assert_eq!(rep2["resumed_existing_instance"], true);
    assert_eq!(rep2["live_dispatches"], 0);
    assert_eq!(rep2["replayed_hits"], 1);
    assert_eq!(rep2["trace_hash"], rep1["trace_hash"]);

    // 3. Unverified run with v2 artifact MUST be refused (`ARTIFACT_MISMATCH`)!
    let mut cmd_bad = Command::new(mneme_exe());
    cmd_bad.args([
        "run",
        "--program",
        v2_path.to_str().expect("p"),
        "--ledger",
        db_path.to_str().expect("db"),
        "--instance",
        "inst-live",
        "--worker",
        worker_bin,
        "--args",
        r#"[{"Str":"ord-1"}]"#,
    ]);
    for a in worker_base_args {
        cmd_bad.args(["--worker-arg", a]);
    }
    let out_bad = cmd_bad.output().expect("mneme run mismatch");
    assert!(!out_bad.status.success());
    assert!(
        String::from_utf8_lossy(&out_bad.stderr).contains("ARTIFACT_MISMATCH"),
        "expected ARTIFACT_MISMATCH, got: {}",
        String::from_utf8_lossy(&out_bad.stderr)
    );

    // 4. Record AggregateObservation(succeeded_count=4, total_items=8) to create a live Case #9
    //    L4 epistemic retirement scenario (only `ord-3` can still be cancelled -> 1-bit minimal pre-fetch!).
    {
        let mut ledger = Ledger::open_file(&db_path).expect("open db");
        ledger
            .record_public_fact(
                "inst-live",
                1,
                None,
                Some(&EffectId("billing.charge".to_string())),
                PublicFactKind::AggregateObservation,
                &Val::record([
                    ("succeeded_count", Val::Int(4)),
                    ("total_items", Val::Int(8)),
                ]),
                1050,
            )
            .expect("agg obs");
    }

    let items_csv = "ord-1,ord-2,ord-3,ord-4,ord-5,ord-6,ord-7,ord-8";

    // 5. `mneme migrate --dry-run` (strictly read-only): outputs exact 1-query plan for `ord-3`!
    let out_dry = Command::new(mneme_exe())
        .args([
            "migrate",
            "--old",
            v1_path.to_str().expect("p"),
            "--new",
            v2_path.to_str().expect("p"),
            "--ledger",
            db_path.to_str().expect("db"),
            "--instance",
            "inst-live",
            "--args",
            r#"[{"Str":"ord-1"}]"#,
            "--target-effect",
            "billing.charge",
            "--query-effect",
            "billing.query_charge",
            "--items",
            items_csv,
            "--dry-run",
        ])
        .output()
        .expect("migrate dry-run");
    assert!(
        out_dry.status.success(),
        "{lang} migrate dry-run failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&out_dry.stdout),
        String::from_utf8_lossy(&out_dry.stderr)
    );
    let dry_rep: Value = serde_json::from_slice(&out_dry.stdout).expect("dry json");
    assert_eq!(dry_rep["schema_version"], "mneme.migrate.v1");
    assert_eq!(dry_rep["outcome"], "DRY_RUN_MIGRATE_PLAN");
    assert_eq!(dry_rep["planned_pre_fetches"].as_array().expect("arr").len(), 1);
    assert_eq!(dry_rep["planned_pre_fetches"][0]["item_key"], "ord-3");

    // 6. Live `mneme migrate`: spawns real old-release Python/TS worker, runs EXACTLY 1 query (`ord-3`),
    //    persists PreFetchedEvidence, re-verifies Upgrade, and commits Fencing CAS (epoch 1 -> 2)!
    let mut cmd_mig = Command::new(mneme_exe());
    cmd_mig.args([
        "migrate",
        "--old",
        v1_path.to_str().expect("p"),
        "--new",
        v2_path.to_str().expect("p"),
        "--ledger",
        db_path.to_str().expect("db"),
        "--instance",
        "inst-live",
        "--worker",
        worker_bin,
        "--blob-dir",
        blob_dir.to_str().expect("b"),
        "--args",
        r#"[{"Str":"ord-1"}]"#,
        "--target-effect",
        "billing.charge",
        "--query-effect",
        "billing.query_charge",
        "--items",
        items_csv,
        "--now-ms",
        "1200",
    ]);
    for a in worker_base_args {
        cmd_mig.args(["--worker-arg", a]);
    }
    cmd_mig.args(["--worker-arg", "--committed-items=ord-1,ord-3,ord-5,ord-7"]);
    let out_mig = cmd_mig.output().expect("mneme migrate live");
    assert!(
        out_mig.status.success(),
        "{lang} live migrate failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&out_mig.stdout),
        String::from_utf8_lossy(&out_mig.stderr)
    );
    let mig_rep: Value = serde_json::from_slice(&out_mig.stdout).expect("mig json");
    assert_eq!(mig_rep["outcome"], "MIGRATED_AND_UPGRADED");
    assert_eq!(mig_rep["previous_epoch"], 1);
    assert_eq!(mig_rep["new_epoch"], 2);
    assert_eq!(mig_rep["executed_pre_fetches"].as_array().expect("arr").len(), 1);
    assert_eq!(mig_rep["executed_pre_fetches"][0]["item_key"], "ord-3");
    assert_eq!(mig_rep["executed_pre_fetches"][0]["committed"], true);

    // 7. After atomic CAS, `mneme run` with v2 SUCCEEDS at epoch 2, and `--late-event` runs live refund!
    let mut cmd_late = Command::new(mneme_exe());
    cmd_late.args([
        "run",
        "--program",
        v2_path.to_str().expect("p"),
        "--ledger",
        db_path.to_str().expect("db"),
        "--instance",
        "inst-live",
        "--worker",
        worker_bin,
        "--late-event",
        r#"{"Variant":{"tag":"LateChargeSucceeded","payload":{"Record":{"cancelled":{"Bool":true},"order_id":{"Str":"ord-1"}}}}}"#,
        "--target-effect",
        "billing.charge",
        "--target-key",
        "ord-1",
        "--now-ms",
        "1300",
    ]);
    for a in worker_base_args {
        cmd_late.args(["--worker-arg", a]);
    }
    let out_late = cmd_late.output().expect("mneme run late-event");
    assert!(
        out_late.status.success(),
        "{lang} live late-event failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&out_late.stdout),
        String::from_utf8_lossy(&out_late.stderr)
    );
    let late_rep: Value = serde_json::from_slice(&out_late.stdout).expect("late json");
    assert_eq!(late_rep["fencing_epoch"], 2);
    assert_eq!(late_rep["value"]["ResultOk"]["Str"], "refunded_and_settled");
    assert_eq!(late_rep["live_dispatches"], 1);

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn m6_live_run_and_migrate_end_to_end_python_and_typescript() {
    let py = probe_python_runtime().expect("Python 3.10+ required");
    let py_script = manifest_dir().join("sdk").join("python").join("mneme_worker.py");
    run_live_end_to_end_for_worker(
        "python",
        &py,
        &[py_script.to_str().expect("utf8"), "--example-billing"],
    );

    let runtimes = probe_ts_runtimes();
    assert!(!runtimes.is_empty(), "Bun or Node 22.18+ required");
    let ts_script = manifest_dir()
        .join("sdk")
        .join("typescript")
        .join("mneme_worker.ts");
    let ts_s = ts_script.to_str().expect("utf8");
    let rt = &runtimes[0];
    let args: Vec<&str> = if rt == "bun" {
        vec!["run", ts_s, "--example-billing"]
    } else {
        vec![ts_s, "--example-billing"]
    };
    run_live_end_to_end_for_worker("typescript", rt, &args);
}

#[test]
fn m6_live_migrate_rejects_amnesic_case7_without_mutation_and_reconciles_unknown() {
    let dir = std::env::temp_dir().join(format!("mneme_m6_neg_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("mkdir");

    let v1_any_path = dir.join("v1_any.mn");
    let v1_path = dir.join("v1.mn");
    let v2_path = dir.join("v2.mn");
    let db_path = dir.join("ledger.db");
    std::fs::write(&v1_any_path, LIVE_BILLING_V1_CANCEL_ANY).expect("write v1_any");
    std::fs::write(&v1_path, LIVE_BILLING_V1).expect("write v1");
    std::fs::write(&v2_path, LIVE_BILLING_V2_RETIRE_QUERY).expect("write v2");

    // A. Case #7: CancelAnyItem + retiring query_charge -> REJECTED (exit 2), ZERO DB mutation!
    let prog_any = compile_mneme(LIVE_BILLING_V1_CANCEL_ANY).expect("compile v1_any");
    {
        let mut ledger = Ledger::open_file(&db_path).expect("open db");
        ledger
            .create_instance_for_program("inst-c7", &prog_any, 100)
            .expect("create");
        ledger
            .record_public_fact(
                "inst-c7",
                1,
                None,
                Some(&EffectId("billing.charge".to_string())),
                PublicFactKind::AggregateObservation,
                &Val::record([
                    ("succeeded_count", Val::Int(4)),
                    ("total_items", Val::Int(8)),
                ]),
                110,
            )
            .expect("agg");
    }
    let out_c7 = Command::new(mneme_exe())
        .args([
            "migrate",
            "--old",
            v1_any_path.to_str().expect("p"),
            "--new",
            v2_path.to_str().expect("p"),
            "--ledger",
            db_path.to_str().expect("db"),
            "--instance",
            "inst-c7",
            "--args",
            r#"[{"Str":"ord-1"}]"#,
            "--target-effect",
            "billing.charge",
            "--query-effect",
            "billing.query_charge",
            "--items",
            "ord-1,ord-2,ord-3,ord-4,ord-5,ord-6,ord-7,ord-8",
        ])
        .output()
        .expect("migrate c7");
    assert_eq!(out_c7.status.code(), Some(2), "Case #7 migrate must exit 2");
    let rep_c7: Value = serde_json::from_slice(&out_c7.stdout).expect("c7 json");
    assert_eq!(rep_c7["outcome"], "REJECTED");
    assert!(
        rep_c7["initial_verification"]["epistemic_witness"].is_object(),
        "must report L4 2-world witness"
    );
    {
        let ledger = Ledger::open_existing_read_only(&db_path).expect("ro");
        assert_eq!(ledger.get_instance("inst-c7").expect("inst").fencing_epoch, 1);
    }

    // B. Live `mneme run --recover-unknown`: invokes real Python worker `billing.query_charge`
    //    inside `obligation reconcile(...)` and settles an Unknown obligation!
    let prog_v1 = compile_mneme(LIVE_BILLING_V1).expect("compile v1");
    {
        let mut ledger = Ledger::open_file(&db_path).expect("open db");
        ledger
            .create_instance_for_program("inst-unk", &prog_v1, 200)
            .expect("create unk");
        let op = OperationId::new("inst-unk", "billing.charge", "ord-u1");
        ledger
            .record_initial_intent(
                "inst-unk",
                1,
                &op,
                &EffectId("billing.charge".to_string()),
                1,
                None,
                &Val::record([
                    ("order_id", Val::Str("ord-u1".to_string())),
                    ("idemp_key", Val::Str("chg:ord-u1".to_string())),
                ]),
                Some("chg:ord-u1"),
                Some(86_400_200),
                210,
            )
            .expect("intent");
        ledger
            .transition_obligation(
                "inst-unk",
                1,
                &op,
                ObligationState::Unknown,
                &Val::Str("crash_window".to_string()),
                220,
            )
            .expect("mark unknown");
    }
    let py = probe_python_runtime().expect("Python 3.10+ required");
    let py_script = manifest_dir().join("sdk").join("python").join("mneme_worker.py");
    let out_rec = Command::new(mneme_exe())
        .args([
            "run",
            "--program",
            v1_path.to_str().expect("p"),
            "--ledger",
            db_path.to_str().expect("db"),
            "--instance",
            "inst-unk",
            "--worker",
            &py,
            "--worker-arg",
            py_script.to_str().expect("utf8"),
            "--worker-arg",
            "--example-billing",
            "--worker-arg",
            "--committed-items=ord-u1",
            "--recover-unknown",
            r#"{"Record":{"order_id":{"Str":"ord-u1"}}}"#,
            "--target-effect",
            "billing.charge",
            "--target-key",
            "ord-u1",
            "--now-ms",
            "250",
        ])
        .output()
        .expect("recover-unknown");
    assert!(
        out_rec.status.success(),
        "recover-unknown failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&out_rec.stdout),
        String::from_utf8_lossy(&out_rec.stderr)
    );
    let rec_rep: Value = serde_json::from_slice(&out_rec.stdout).expect("rec json");
    assert_eq!(rec_rep["value"]["ResultOk"]["Str"], "reconciled_committed");
    assert_eq!(rec_rep["unsettled_obligations"], 0);

    // C. `mneme schema --target cli` exports `mneme.run.v1` and `mneme.migrate.v1`
    let out_schema = Command::new(mneme_exe())
        .args(["schema", "--target", "cli"])
        .output()
        .expect("schema cli");
    assert!(out_schema.status.success());
    let sch: Value = serde_json::from_slice(&out_schema.stdout).expect("schema json");
    assert!(sch["contracts"]["mneme.run.v1"].is_object());
    assert!(sch["contracts"]["mneme.migrate.v1"].is_object());

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn m6_audit_compensate_dispatch_blob_resume_symmetry_dryrun_and_query_identity() {
    use mneme::live::extract_query_fact;

    // 1. P1-07: extract_query_fact rejects spoofed/mismatched item_key
    assert_eq!(extract_query_fact(&Val::Bool(true), "ord-3"), Ok(true));
    assert_eq!(
        extract_query_fact(
            &Val::record([
                ("item_key", Val::Str("ord-3".to_string())),
                ("committed", Val::Bool(false)),
            ]),
            "ord-3",
        ),
        Ok(false)
    );
    let mismatch = extract_query_fact(
        &Val::record([
            ("item_key", Val::Str("ord-999".to_string())),
            ("committed", Val::Bool(true)),
        ]),
        "ord-3",
    );
    assert!(
        matches!(mismatch, Err(ref m) if m.contains("QUERY_ITEM_KEY_MISMATCH")),
        "mismatched item_key must be rejected"
    );

    let dir = std::env::temp_dir().join(format!("mneme_m6_audit_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("mkdir");
    let db_path = dir.join("ledger.db");
    let py = probe_python_runtime().expect("Python 3.10+ required");
    let py_script = manifest_dir().join("sdk").join("python").join("mneme_worker.py");
    let py_script_s = py_script.to_str().expect("utf8");

    // 2. P1-01 + P1-03 + P1-04: real `obligation compensate(...)` dispatches child worker AND
    //    spilled BlobRef (`--max-inline-bytes 16`) produces IDENTICAL value & trace_hash on resume!
    const COMP_WF: &str = r#"
artifact "live-comp-v1";
semantics 1;
fuel 10000;

effect "billing.charge" external_write {
    version: 1,
    delivery: no_auto_retry,
    dedup: idempotent_by("idemp_key", 86400000),
    compensate: "billing.refund",
}

effect "billing.refund" external_write {
    version: 1,
    delivery: auto_retry(2, 100),
    dedup: idempotent_by("idemp_key", 86400000),
}

workflow checkout_and_compensate(order_id) {
    perform @s_chg "billing.charge"(order_id, {
        order_id: order_id,
        idemp_key: concat("chg:", order_id),
    }) -> out;
    match out {
        Committed(v) => return Ok(v);
        Failed(e) => return Err(e);
        Unknown(op_ref) => {
            obligation @s_comp compensate(op_ref, "billing.refund", concat("ref:", order_id), {
                order_id: order_id,
                idemp_key: concat("ref:", order_id),
            }) -> child_ref;
            return Ok(child_ref);
        }
    }
}

on_late_event(ev, op_ref) {
    obligation @s_comp_late compensate(op_ref, "billing.refund", concat("ref:", ev.order_id), {
        order_id: ev.order_id,
        idemp_key: concat("ref:", ev.order_id),
    }) -> child_ref;
    return Ok(child_ref);
}
"#;
    let comp_path = dir.join("comp.mn");
    std::fs::write(&comp_path, COMP_WF).expect("write comp");

    // Run 1 with tiny `--max-inline-bytes 16` forcing BlobRef spill to default `<ledger>.blobs`!
    let r1 = Command::new(mneme_exe())
        .args([
            "run",
            "--program",
            comp_path.to_str().expect("p"),
            "--ledger",
            db_path.to_str().expect("db"),
            "--instance",
            "inst-blob-comp",
            "--worker",
            &py,
            "--worker-arg",
            py_script_s,
            "--worker-arg",
            "--example-billing",
            "--args",
            r#"[{"Str":"ord-blob"}]"#,
            "--max-inline-bytes",
            "16",
            "--now-ms",
            "1000",
        ])
        .output()
        .expect("run 1");
    assert!(
        r1.status.success(),
        "run 1 failed: {}",
        String::from_utf8_lossy(&r1.stderr)
    );
    let rep1: Value = serde_json::from_slice(&r1.stdout).expect("rep1");

    // Run 2 (cross-process resume): MUST resolve spilled BlobRef & match exact value + trace_hash!
    let r2 = Command::new(mneme_exe())
        .args([
            "run",
            "--program",
            comp_path.to_str().expect("p"),
            "--ledger",
            db_path.to_str().expect("db"),
            "--instance",
            "inst-blob-comp",
            "--worker",
            &py,
            "--worker-arg",
            py_script_s,
            "--worker-arg",
            "--example-billing",
            "--args",
            r#"[{"Str":"ord-blob"}]"#,
            "--max-inline-bytes",
            "16",
            "--now-ms",
            "1010",
        ])
        .output()
        .expect("run 2");
    assert!(
        r2.status.success(),
        "run 2 resume failed: {}",
        String::from_utf8_lossy(&r2.stderr)
    );
    let rep2: Value = serde_json::from_slice(&r2.stdout).expect("rep2");
    assert_eq!(rep2["live_dispatches"], 0);
    assert_eq!(rep2["replayed_hits"], 1);
    assert_eq!(rep2["value"], rep1["value"], "spilled BlobRef replay must return identical Val");
    assert_eq!(rep2["trace_hash"], rep1["trace_hash"], "spilled BlobRef replay must preserve trace_hash");

    // 3. P2-02: `mneme migrate --dry-run --blob-dir <missing>` MUST succeed AND NOT create --blob-dir!
    let dry_blob_dir = dir.join("should_not_be_created");
    let out_dry = Command::new(mneme_exe())
        .args([
            "migrate",
            "--old",
            comp_path.to_str().expect("p"),
            "--new",
            comp_path.to_str().expect("p"),
            "--ledger",
            db_path.to_str().expect("db"),
            "--instance",
            "inst-blob-comp",
            "--args",
            r#"[{"Str":"ord-blob"}]"#,
            "--blob-dir",
            dry_blob_dir.to_str().expect("d"),
            "--dry-run",
        ])
        .output()
        .expect("dry run");
    assert!(
        out_dry.status.success(),
        "dry run failed: stdout={} stderr={}",
        String::from_utf8_lossy(&out_dry.stdout),
        String::from_utf8_lossy(&out_dry.stderr)
    );
    assert!(
        !dry_blob_dir.exists(),
        "migrate --dry-run MUST NOT create --blob-dir on disk!"
    );

    // 4. Trigger real `obligation compensate(...)` via `--late-event`: child obligation MUST be dispatched & committed!
    let r_comp = Command::new(mneme_exe())
        .args([
            "run",
            "--program",
            comp_path.to_str().expect("p"),
            "--ledger",
            db_path.to_str().expect("db"),
            "--instance",
            "inst-blob-comp",
            "--worker",
            &py,
            "--worker-arg",
            py_script_s,
            "--worker-arg",
            "--example-billing",
            "--late-event",
            r#"{"Record":{"order_id":{"Str":"ord-blob"}}}"#,
            "--target-effect",
            "billing.charge",
            "--target-key",
            "ord-blob",
            "--now-ms",
            "1020",
        ])
        .output()
        .expect("run comp");
    assert!(
        r_comp.status.success(),
        "compensate late-event failed: {}",
        String::from_utf8_lossy(&r_comp.stderr)
    );
    let comp_rep: Value = serde_json::from_slice(&r_comp.stdout).expect("comp_rep");
    assert_eq!(
        comp_rep["live_dispatches"], 1,
        "obligation compensate MUST actually dispatch the child refund worker!"
    );
    {
        let ledger = Ledger::open_existing_read_only(&db_path).expect("ro");
        let obls = ledger.list_obligations("inst-blob-comp").expect("obls");
        let child = obls
            .iter()
            .find(|o| o.effect_id.0 == "billing.refund")
            .expect("child refund obligation must exist");
        assert_eq!(
            child.state,
            ObligationState::CommittedUnconsumed,
            "dispatched compensation child must reach CommittedUnconsumed (not stuck in Requested!)"
        );
    }

    let _ = std::fs::remove_dir_all(&dir);
}
