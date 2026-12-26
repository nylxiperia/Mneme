//! Core library smoke & invariant tests that compile and pass under `--no-default-features`
//! (zero optional dependencies: no `oxidd`, no `process-wrap`, no `lsp-server`, no `lexopt`, no `demos`).

use mneme::blob::{BlobRef, BlobStore};
use mneme::ir::{EffectId, OperationId, Val};
use mneme::ledger::{Ledger, PublicFactKind};
use mneme::machine::Machine;
use mneme::schema::{SchemaTarget, export_schema};
use mneme::sim::{SimHandler, SimWorld};
use mneme::syntax::{check_mneme, compile_mneme, format_mneme};
use mneme::verify::{EpistemicContext, RolloutDecision, verify_takeover};
use mneme::worker::{BoundedFanOutConfig, FanOutTask, execute_bounded_fanout};

const SAMPLE_V1: &str = r#"
artifact "core-minimal-v1";
semantics 1;
fuel 10000;

effect "pay.query" read_only { version: 1 }

effect "pay.charge" external_write {
    version: 1,
    delivery: no_auto_retry,
    dedup: idempotent_by("idemp_key", 60000),
    reconcile: "pay.query",
    compensate: "pay.refund",
}

effect "pay.refund" external_write {
    version: 1,
    delivery: auto_retry(2, 100),
    dedup: idempotent_by("refund_key", 60000),
}

retain_queries ["pay.query"];
retain_aggregate true;

frozen_vow "vow:core-minimal-v1" {
    commitment cancel_any("pay.charge", "pay.refund", ["ord-1", "ord-2"]);
}

workflow checkout(order_id) {
    perform @s_charge "pay.charge"(order_id, {
        order_id: order_id,
        idemp_key: concat("k-", order_id)
    }) -> out;
    match out {
        Committed(v) => return Ok(v);
        Failed(e) => return Err(e);
        Unknown(op_ref) => return Err("unknown");
    }
}

on_late_event(ev, op_ref) {
    obligation @s_settle settle(op_ref) -> _;
    return unit;
}
"#;

#[test]
fn minimal_core_syntax_machine_ledger_blob_verifier_and_fanout() {
    // 1. Surface syntax check, idempotent format, lowering & static validation
    let report = check_mneme(SAMPLE_V1);
    assert!(report.ok, "sample must check cleanly: {report:?}");
    let formatted = format_mneme(SAMPLE_V1).expect("fmt");
    assert_eq!(format_mneme(&formatted).expect("fmt2"), formatted);
    let prog = compile_mneme(&formatted).expect("compile");
    assert_eq!(
        prog.content_hash(),
        compile_mneme(SAMPLE_V1).expect("c").content_hash()
    );

    // 2. Deterministic Machine + SQLite WAL Ledger + SimWorld execution
    let mut ledger = Ledger::open_in_memory().expect("in-memory ledger");
    ledger
        .create_instance_for_program("inst-core", &prog, 1000)
        .expect("create");
    let mut world = SimWorld::new(1000);
    let mut handler = SimHandler::new("inst-core", 1, &mut ledger, &mut world);
    let mut machine = Machine::new(&prog, &mut handler);
    let res = machine
        .run_workflow(vec![Val::Str("ord-1".to_string())])
        .expect("workflow run");
    assert!(matches!(res.value, Val::ResultOk(_)));

    // 3. Bitmask L4 verification on self-upgrade (exact, without oxidd!)
    let target_eff = EffectId("pay.charge".to_string());
    let query_eff = EffectId("pay.query".to_string());
    let op_ord2 = OperationId::new("inst-core", "pay.charge", "ord-2");
    ledger
        .record_public_fact(
            "inst-core",
            1,
            Some(&op_ord2),
            None,
            PublicFactKind::PreFetchedEvidence,
            &Val::record([("committed", Val::Bool(false))]),
            1100,
        )
        .expect("normalized prefetched fact");

    let ctx = EpistemicContext::for_snapshot(
        target_eff,
        query_eff,
        vec!["ord-1".to_string(), "ord-2".to_string()],
    );
    let vrep = verify_takeover(
        &prog,
        &prog,
        &[Val::Str("ord-1".to_string())],
        &mut ledger,
        "inst-core",
        Some(&ctx),
    );
    assert_eq!(vrep.decision, RolloutDecision::Upgrade);

    // 4. Content-addressed BlobStore (in-memory)
    let mut blobs = BlobStore::in_memory();
    let val = Val::Str("x".repeat(256));
    let (spilled_val, bref_opt) = blobs
        .spill_and_pin_if_large(&val, 64, 10_000, "inst-core:pay.charge:ord-1")
        .expect("spill");
    let bref = bref_opt.expect("spilled");
    assert_eq!(BlobRef::from_val(&spilled_val).expect("parse"), bref);
    let raw = blobs.get(&bref).expect("get");
    let loaded: Val = serde_json::from_slice(&raw).expect("decode");
    assert_eq!(loaded, val);

    // 5. Unconditional bounded fan-out coordinator & JSON Schema exporter
    let mut fan_ledger = Ledger::open_in_memory().expect("fan ledger");
    fan_ledger
        .create_instance("inst-fan", &prog.artifact_id, 2000)
        .expect("fan inst");
    let fan_eff = EffectId("fan.task".to_string());
    let tasks: Vec<FanOutTask> = (0..6)
        .map(|i| FanOutTask {
            business_key: format!("t-{i}"),
            input: Val::Int(i as i64),
        })
        .collect();
    let fanout = execute_bounded_fanout(
        &mut fan_ledger,
        "inst-fan",
        1,
        &fan_eff,
        tasks,
        &BoundedFanOutConfig {
            max_concurrency: 2,
            queue_capacity: 6,
            cancel_after_completions: None,
        },
        |t, _| Ok(t.input.clone()),
    )
    .expect("fanout");
    assert_eq!(fanout.completed, 6);
    assert!(export_schema(SchemaTarget::Grammar).is_object());
}
