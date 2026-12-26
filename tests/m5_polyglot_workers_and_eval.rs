//! M5 Integration Suite Part 2:
//! - Live polyglot subprocess tests running BOTH Python (`sdk/python/mneme_worker.py`) AND
//!   TypeScript (`sdk/typescript/mneme_worker.ts` via Bun/Node) through Rust `StdioWorkerClient`,
//!   SQLite WAL `Ledger`, `BlobStore`, and `verify_worker_idempotency_conformance`!
//! - Empirical Agent-Oriented Language Eval Harness (`mneme eval-bench`) verification.

use mneme::blob::BlobStore;
use mneme::ir::{ArtifactId, EffectId, OperationId, Val};
use mneme::ledger::Ledger;
use mneme::worker::{StdioWorkerClient, WorkerMessage, verify_worker_idempotency_conformance};
use serde_json::Value;
use std::path::PathBuf;
use std::process::Command;

fn mneme_exe() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_mneme"))
}

fn manifest_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn probe_ts_runtimes() -> Vec<String> {
    let mut found = Vec::new();
    for rt in ["bun", "node"] {
        if Command::new(rt)
            .args(["-e", "const x: number = 1; if (x !== 1) process.exit(1);"])
            .output()
            .is_ok_and(|o| o.status.success())
        {
            found.push(rt.to_string());
        }
    }
    found
}

fn probe_python_runtime() -> Option<String> {
    for c in ["python", "python3"] {
        if Command::new(c)
            .arg("--version")
            .output()
            .is_ok_and(|o| o.status.success())
        {
            return Some(c.to_string());
        }
    }
    None
}

fn run_polyglot_worker_suite(
    lang: &str,
    program: &str,
    honest_args: &[&str],
    lying_args: &[&str],
) {
    let dir = std::env::temp_dir().join(format!("mneme_m5_sdk_{lang}_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("mkdir");
    let db_path = dir.join("ledger.db");
    let blob_dir = dir.join("blobs");

    // 1. Live subprocess execution with SQLite WAL Ledger + streaming Event ingestion!
    let mut ledger = Ledger::open_file(&db_path).expect("open db");
    let mut blobs = BlobStore::open_dir(&blob_dir).expect("open blobs");
    ledger
        .create_instance("inst-poly", &ArtifactId(format!("poly-{lang}")), 1000)
        .expect("create inst");

    let op = OperationId::new("inst-poly", "billing.charge", "ord-poly-1");
    let eff = EffectId("billing.charge".to_string());
    let input = Val::record([
        ("order_id", Val::Str("ord-poly-1".to_string())),
        ("amount", Val::Int(250)),
    ]);
    let (_, att) = ledger
        .record_initial_intent(
            "inst-poly",
            1,
            &op,
            &eff,
            1,
            None,
            &input,
            Some("dk-poly-1"),
            Some(999_999),
            1001,
        )
        .expect("intent");

    let mut client = StdioWorkerClient::spawn(program, honest_args)
        .unwrap_or_else(|e| panic!("spawn {lang} worker failed: {e:?}"));

    let invoke = WorkerMessage::Invoke {
        attempt_id: att.clone(),
        instance_id: "inst-poly".to_string(),
        op_id: op.clone(),
        effect_id: eff.clone(),
        contract_ver: 1,
        fencing_epoch: 1,
        dedup_key: Some("dk-poly-1".to_string()),
        deadline_ms: 10_000,
        input: input.clone(),
        blob_refs: Vec::new(),
    };
    let (reply, persisted_chunks, discarded_chunks) = client
        .invoke_and_ingest(&mut ledger, &mut blobs, invoke, 4096, 1002)
        .unwrap_or_else(|e| panic!("{lang} worker invoke_and_ingest failed: {e:?}"));

    assert_eq!(persisted_chunks, 1, "{lang}: decision-bearing chunk must persist");
    assert_eq!(discarded_chunks, 1, "{lang}: display-only chunk must NOT bloat journal");
    match reply {
        WorkerMessage::Completed { output, .. } => {
            assert_eq!(output.get_field("charged"), Some(&Val::Bool(true)));
            assert_eq!(output.get_field("lang"), Some(&Val::Str(lang.to_string())));
            assert_eq!(output.get_field("charge_seq"), Some(&Val::Int(1)));
        }
        other => panic!("{lang}: expected Completed, got {other:?}"),
    }

    // 2. Active idempotency conformance test against HONEST worker -> MUST PASS!
    let conf_ok = verify_worker_idempotency_conformance(&mut client, &eff, "dk-conf-1", &input)
        .unwrap_or_else(|e| panic!("{lang} conformance failed: {e:?}"));
    assert!(
        conf_ok.idempotency_honored,
        "{lang} honest worker MUST pass idempotency conformance: {conf_ok:?}"
    );
    client.shutdown().expect("shutdown honest");

    // 3. Active idempotency conformance test against LYING worker -> MUST CATCH IT!
    let mut lying = StdioWorkerClient::spawn(program, lying_args)
        .unwrap_or_else(|e| panic!("spawn lying {lang} worker failed: {e:?}"));
    let conf_bad = verify_worker_idempotency_conformance(&mut lying, &eff, "dk-conf-2", &input)
        .unwrap_or_else(|e| panic!("{lang} lying conformance failed: {e:?}"));
    assert!(
        !conf_bad.idempotency_honored,
        "{lang} lying non-idempotent worker MUST be caught: {conf_bad:?}"
    );
    lying.shutdown().expect("shutdown lying");

    drop(ledger);
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn m5_real_python_worker_sdk_streaming_and_idempotency_conformance() {
    let py = probe_python_runtime()
        .expect("Python 3.10+ must be available to test sdk/python/mneme_worker.py");
    let script = manifest_dir().join("sdk").join("python").join("mneme_worker.py");
    let script_s = script.to_str().expect("utf8 path");
    run_polyglot_worker_suite(
        "python",
        &py,
        &[script_s, "--example-billing"],
        &[script_s, "--example-billing-lying"],
    );
}

#[test]
fn m5_real_typescript_worker_sdk_streaming_and_idempotency_conformance() {
    let runtimes = probe_ts_runtimes();
    assert!(
        !runtimes.is_empty(),
        "Bun or Node 22.18+ with TypeScript execution must be available to test sdk/typescript/mneme_worker.ts"
    );
    let script = manifest_dir()
        .join("sdk")
        .join("typescript")
        .join("mneme_worker.ts");
    let script_s = script.to_str().expect("utf8 path");
    for runtime in runtimes {
        let honest_args: Vec<&str> = if runtime == "bun" {
            vec!["run", script_s, "--example-billing"]
        } else {
            vec![script_s, "--example-billing"]
        };
        let lying_args: Vec<&str> = if runtime == "bun" {
            vec!["run", script_s, "--example-billing-lying"]
        } else {
            vec![script_s, "--example-billing-lying"]
        };
        run_polyglot_worker_suite("typescript", &runtime, &honest_args, &lying_args);
    }
}

#[test]
fn m5_eval_bench_token_efficiency_and_100pct_defect_interception() {
    let out = Command::new(mneme_exe())
        .args(["eval-bench", "--json"])
        .output()
        .expect("eval-bench");
    assert!(
        out.status.success(),
        "eval-bench failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let doc: Value = serde_json::from_slice(&out.stdout).expect("eval json");
    assert_eq!(doc["schema_version"], "mneme.eval_bench.v1");
    assert_eq!(doc["all_fmt_idempotent_and_hash_invariant"], true);
    assert_eq!(doc["defect_probes_total"], 12);
    assert_eq!(doc["defect_probes_intercepted"], 12);
    assert_eq!(doc["positive_controls_total"], 12);
    assert_eq!(doc["positive_controls_passed"], 12);
    let reduction = doc["overall_byte_reduction_pct"].as_u64().expect("pct");
    let compact_reduction = doc["overall_compact_byte_reduction_pct"]
        .as_u64()
        .expect("compact pct");
    assert!(
        reduction >= 60,
        "expected >=60% byte compression over pretty CoreIR JSON, got {reduction}%"
    );
    assert!(
        compact_reduction >= 40,
        "expected >=40% byte compression over compact CoreIR JSON, got {compact_reduction}%"
    );
}
