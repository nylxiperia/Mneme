//! M2 Integration Suite:
//! 1. Deterministic Race & ObligationOp persistence + exact ordered replay (closes P1-05)
//! 2. Real OS subprocess Typed Worker NDJSON stdio + LLM streaming boundary (display discarded, decision persisted)
//! 3. External Worker idempotency contract conformance probe (honest vs lying worker)
//! 4. Content-addressed BlobStore integrity + obligation-pinned retirement guard
//! 5. Long-lived human approval subscriptions across DB reopen (idempotent callback + expiry)
//! 6. Bounded 100-way fan-out with backpressure & cooperative cancellation propagation

use mneme::bench::{bench_multi_conn_wal_writers, bench_serialized_wal_writer};
use mneme::blob::{BlobError, BlobStore};
use mneme::ir::{
    ArtifactId, CoreExpr, DedupGuarantee, DeliveryPolicy, EffectContract, EffectId, EffectKind,
    FrozenVow, MatchArm, ObligationAction, OperationId, Pat, PayloadMode, Program, PureExpr,
    SiteId, Val, WorkflowDef,
};
use mneme::ledger::{
    ApprovalResolveOutcome, JournalEventType, Ledger, LedgerError, ObligationState,
};
use mneme::machine::{Machine, MachineError, ReplayHandler};
use mneme::scenarios::{charge_eff, cleanup_wal_files, query_eff, temp_wal_path};
use mneme::sim::{FaultTarget, SimHandler, SimWorld};
use mneme::worker::{
    BoundedFanOutConfig, FanOutTask, StdioWorkerClient, WorkerError, WorkerMessage,
    execute_bounded_fanout, verify_worker_idempotency_conformance,
    verify_worker_idempotency_with_side_effect_oracle,
};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::atomic::Ordering;

fn mneme_exe() -> String {
    env!("CARGO_BIN_EXE_mneme").to_string()
}

/// 1. Deterministic Race & ObligationOp persistence + ordered Replay reproduces IDENTICAL result & trace_hash!
#[test]
fn m2_race_and_obligation_op_deterministic_replay() {
    let mut contracts = BTreeMap::new();
    contracts.insert(
        charge_eff(),
        EffectContract {
            id: charge_eff(),
            version: 1,
            kind: EffectKind::ExternalWrite,
            delivery: DeliveryPolicy::NoAutoRetry,
            dedup: DedupGuarantee::IdempotentBy {
                key_field: "idemp_key".to_string(),
                ttl_ms: 86_400_000,
            },
            reconcile: Some(query_eff()),
            compensate: None,
            payload_mode: PayloadMode::InlineJson,
        },
    );
    contracts.insert(
        query_eff(),
        EffectContract {
            id: query_eff(),
            version: 1,
            kind: EffectKind::ReadOnly,
            delivery: DeliveryPolicy::NoAutoRetry,
            dedup: DedupGuarantee::None,
            reconcile: None,
            compensate: None,
            payload_mode: PayloadMode::InlineJson,
        },
    );

    // Race between left = Timeout (winner) and right = Perform(billing.charge) (loser -> Unknown pending op!)
    // Winner continuation inspects pending_refs and runs ObligationOp::Reconcile on the charge!
    let prog = Program {
        artifact_id: ArtifactId("race-v1".to_string()),
        core_semantics_ver: 1,
        contracts,
        retained_queries: [query_eff()].into_iter().collect(),
        retained_evidence_keys: BTreeSet::new(),
        retains_aggregate_summary: true,
        pure_fns: BTreeMap::new(),
        workflow: WorkflowDef {
            name: "race_checkout".to_string(),
            params: vec!["order_id".to_string()],
            body: CoreExpr::Race {
                site_id: SiteId("race_timeout_vs_charge".to_string()),
                left: Box::new(CoreExpr::Return(PureExpr::Lit(Val::Str("TIMED_OUT".to_string())))),
                right: Box::new(CoreExpr::Perform {
                    site_id: SiteId("site_race_charge".to_string()),
                    effect: charge_eff(),
                    business_key: PureExpr::Var("order_id".to_string()),
                    input: PureExpr::MakeRecord(vec![
                        ("order_id".to_string(), PureExpr::Var("order_id".to_string())),
                        ("idemp_key".to_string(), PureExpr::Var("order_id".to_string())),
                    ]),
                    bind: "out".to_string(),
                    next: Box::new(CoreExpr::Match {
                        scrutinee: PureExpr::Var("out".to_string()),
                        arms: vec![
                            MatchArm {
                                pat: Pat::OutcomeCommitted("v".to_string()),
                                body: CoreExpr::Return(PureExpr::Var("v".to_string())),
                            },
                            MatchArm {
                                pat: Pat::OutcomeFailed("e".to_string()),
                                body: CoreExpr::Return(PureExpr::Var("e".to_string())),
                            },
                            MatchArm {
                                pat: Pat::OutcomeUnknown("t".to_string()),
                                body: CoreExpr::ObligationOp {
                                    site_id: SiteId("site_reconcile_loser".to_string()),
                                    target_ref: PureExpr::Var("t".to_string()),
                                    action: ObligationAction::Reconcile {
                                        query_effect: query_eff(),
                                    },
                                    bind: "rec".to_string(),
                                    next: Box::new(CoreExpr::Return(PureExpr::Var("rec".to_string()))),
                                },
                            },
                        ],
                    }),
                }),
                bind_winner: "w".to_string(),
                bind_pending_refs: "pending".to_string(),
                next: Box::new(CoreExpr::Return(PureExpr::MakeRecord(vec![
                    ("winner".to_string(), PureExpr::Var("w".to_string())),
                    (
                        "pending_count".to_string(),
                        PureExpr::ListLen(Box::new(PureExpr::Var("pending".to_string()))),
                    ),
                ]))),
            },
            on_late_event: None,
            on_unknown_recovery: None,
        },
        frozen_vow: FrozenVow {
            vow_id: "v-race".to_string(),
            safety_templates: vec![],
            future_commitments: vec![],
        },
        fuel_limit: 5_000,
    };

    let mut ledger = Ledger::open_in_memory().expect("sqlite");
    ledger
        .create_instance("inst-race-1", &prog.artifact_id, 10)
        .expect("inst");
    let mut world = SimWorld::new(10);
    world.queryable_effects.insert(query_eff());
    world
        .faults
        .drop_receipt_after_commit
        .insert(FaultTarget::new(charge_eff().0, "ord-r1", 1));

    let live_res = {
        let mut sim = SimHandler::new("inst-race-1", 1, &mut ledger, &mut world);
        sim.race_left_wins = true;
        let mut m = Machine::new(&prog, &mut sim);
        m.run_workflow(vec![Val::Str("ord-r1".to_string())])
            .expect("live race run")
    };
    assert_eq!(live_res.value.get_field("winner"), Some(&Val::Str("TIMED_OUT".to_string())));
    assert_eq!(live_res.value.get_field("pending_count"), Some(&Val::Int(1)));

    // Now replay from persisted SQLite events (ZERO live calls) and verify byte-exact parity!
    let events = ledger.list_events("inst-race-1").expect("events");
    assert!(events.iter().any(|e| e.event_type == JournalEventType::RaceResolved));
    assert!(events.iter().any(|e| e.event_type == JournalEventType::ObligationOpRecorded));

    let mut replay = ReplayHandler::from_events("inst-race-1", &events, false);
    let mut m2 = Machine::new(&prog, &mut replay);
    let replay_res = m2
        .run_workflow(vec![Val::Str("ord-r1".to_string())])
        .expect("replay race run");
    replay.verify_all_consumed().expect("all consumed");

    assert_eq!(replay_res.value, live_res.value);
    assert_eq!(replay_res.trace_hash, live_res.trace_hash);
}

/// 2. Real OS subprocess NDJSON Typed Worker + LLM streaming boundary + large payload BlobRef spill!
#[test]
fn m2_subprocess_stdio_worker_streaming_and_blob_spill() {
    let exe = mneme_exe();
    let blob_dir = std::env::temp_dir().join(format!("mneme_wblobs_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&blob_dir);
    let mut blobs = BlobStore::open_dir(&blob_dir).expect("open blob dir");
    let dir_flag = format!("--blob-dir={}", blob_dir.display());
    let mut client =
        StdioWorkerClient::spawn(&exe, &["worker-mock", &dir_flag]).expect("spawn worker-mock");
    let mut ledger = Ledger::open_in_memory().expect("sqlite");
    ledger
        .create_instance("inst-w1", &ArtifactId("w-v1".to_string()), 0)
        .expect("inst");

    let llm_eff = EffectId("llm.generate".to_string());
    let op = OperationId::new("inst-w1", llm_eff.0.clone(), "prompt-1");
    let big_prompt = Val::Str("A".repeat(8192)); // > 1024 bytes -> triggers BlobRef spill!
    let (_, att) = ledger
        .record_initial_intent("inst-w1", 1, &op, &llm_eff, 1, None, &big_prompt, Some("p1"), None, 10)
        .expect("intent");

    let invoke = WorkerMessage::Invoke {
        attempt_id: att.clone(),
        instance_id: "inst-w1".to_string(),
        op_id: op,
        effect_id: llm_eff,
        contract_ver: 1,
        fencing_epoch: 1,
        dedup_key: Some("p1".to_string()),
        deadline_ms: 30_000,
        input: big_prompt,
        blob_refs: Vec::new(),
    };

    let (reply, persisted_chunks, discarded_chunks) = client
        .invoke_and_ingest(&mut ledger, &mut blobs, invoke, 1024, 20)
        .expect("invoke_and_ingest");

    // Verify large 8KB input was spilled to BlobRef AND actually read & BLAKE3-verified by Worker (P1-2!)
    match &reply {
        WorkerMessage::Completed { output, .. } => {
            assert_eq!(
                output.get_field("input_blob_refs"),
                Some(&Val::Int(1)),
                "Worker must receive spilled input BlobRef"
            );
            assert!(
                output
                    .get_field("consumed_blob_bytes")
                    .and_then(Val::as_int)
                    .unwrap_or(0)
                    > 8000,
                "Worker must actually read and verify spilled input blob bytes: {output:?}"
            );
        }
        other => panic!("expected Completed, got {other:?}"),
    }
    assert_eq!(persisted_chunks, 1, "only decision-bearing chunk persisted");
    assert_eq!(discarded_chunks, 2, "display-only chunks discarded");

    let events = ledger.list_events("inst-w1").expect("events");
    let stream_ev_count = events
        .iter()
        .filter(|e| e.event_type == JournalEventType::StreamChunkCommitted)
        .count();
    assert_eq!(stream_ev_count, 1);

    client.shutdown().expect("shutdown");
    let _ = std::fs::remove_dir_all(&blob_dir);
}

/// 3. External Worker idempotency contract conformance probe catches lying workers!
#[test]
fn m2_worker_idempotency_conformance_catches_lying_worker() {
    let exe = mneme_exe();

    // Honest worker honors dedup_key
    let mut honest = StdioWorkerClient::spawn(&exe, &["worker-mock"]).expect("spawn honest");
    let r_ok = verify_worker_idempotency_conformance(
        &mut honest,
        &charge_eff(),
        "idemp-probe-1",
        &Val::Int(100),
    )
    .expect("probe honest");
    assert!(r_ok.idempotency_honored, "honest worker failed: {r_ok:?}");
    honest.shutdown().expect("shutdown");

    // Lying worker ignores dedup_key and returns incrementing exec_num
    let mut lying = StdioWorkerClient::spawn(&exe, &["worker-mock", "--break-idempotency"])
        .expect("spawn lying");
    let r_bad = verify_worker_idempotency_conformance(
        &mut lying,
        &charge_eff(),
        "idemp-probe-2",
        &Val::Int(100),
    )
    .expect("probe lying");
    assert!(
        !r_bad.idempotency_honored,
        "conformance probe MUST catch lying worker: {r_bad:?}"
    );
    lying.shutdown().expect("shutdown");
}

/// 4. BlobStore BLAKE3 integrity & obligation-pinned retirement protection!
#[test]
fn m2_blob_store_integrity_and_obligation_pinning() {
    let dir = std::env::temp_dir().join(format!("mneme_blobs_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let mut store = BlobStore::open_dir(&dir).expect("open blob dir");

    let big_val = Val::Str("Z".repeat(8192));
    let (spilled_val, bref_opt) = store.spill_if_large(&big_val, 512, 86_400_000).expect("spill");
    let bref = bref_opt.expect("must spill large val");
    assert_eq!(mneme::blob::BlobRef::from_val(&spilled_val), Some(bref.clone()));

    let raw = store.get(&bref).expect("get verified blob");
    let decoded: Val = serde_json::from_slice(&raw).expect("decode");
    assert_eq!(decoded, big_val);

    // P0-9 Regression: Two concurrent BlobStore handles on the same directory:
    // Handle B opened BEFORE A pins -> A pins -> B MUST reload pins.json and refuse delete!
    let mut store_b = BlobStore::open_dir(&dir).expect("open concurrent store B");
    store
        .pin_to_obligation(&bref.blake3, "op-unsettled-1")
        .expect("pin on A");
    assert!(
        matches!(
            store_b.try_delete(&bref.blake3),
            Err(BlobError::PinnedByObligations(_))
        ),
        "concurrent store B must observe A's persisted pin before deleting"
    );
    drop(store_b);

    let del_err = store
        .try_delete(&bref.blake3)
        .expect_err("pinned blob must not be deleted");
    assert!(matches!(del_err, BlobError::PinnedByObligations(_)));

    // P0-9 Regression: Path traversal hash MUST be rejected BEFORE any filesystem access!
    assert!(matches!(
        store.try_delete("../escape"),
        Err(BlobError::InvalidHash(_))
    ));
    assert!(matches!(
        store.pin_to_obligation("../../evil", "op-1"),
        Err(BlobError::InvalidHash(_))
    ));

    // P0-9 Regression: Reopening BlobStore from disk MUST preserve persisted pins!
    drop(store);
    let mut reopened_store = BlobStore::open_dir(&dir).expect("reopen blob dir");
    assert!(
        matches!(
            reopened_store.try_delete(&bref.blake3),
            Err(BlobError::PinnedByObligations(_))
        ),
        "persisted pin must survive BlobStore reopen"
    );

    // Tamper file on disk -> integrity check MUST fail!
    let blob_file = dir.join(format!("{}.blob", bref.blake3));
    std::fs::write(&blob_file, b"CORRUPTED").expect("tamper");
    let corrupt_err = reopened_store
        .get(&bref)
        .expect_err("tampered blob must fail blake3 check");
    assert!(matches!(corrupt_err, BlobError::IntegrityMismatch { .. }));

    // Unpin and delete cleanly
    reopened_store
        .unpin_obligation(&bref.blake3, "op-unsettled-1")
        .expect("unpin");
    assert!(reopened_store.try_delete(&bref.blake3).expect("delete unpinned"));
    let _ = std::fs::remove_dir_all(&dir);
}

/// 5. Long-lived human approval subscriptions survive process restarts / DB reopen,
///    enforce obligation FK + scoped PK + idempotent registration + conflict rejection + state linkage!
#[test]
fn m2_human_approval_subscription_across_wal_reopen() {
    let db_path = temp_wal_path("m2_approval");
    let op1 = OperationId::new("inst-ap", charge_eff().0, "op-1");
    let op2 = OperationId::new("inst-ap", charge_eff().0, "op-2");
    {
        let mut ledger = Ledger::open_file(&db_path).expect("wal");
        ledger
            .create_instance("inst-ap", &ArtifactId("ap-v1".to_string()), 0)
            .expect("inst");
        // Registering approval for non-existent obligation MUST fail (P1-4!)
        assert!(matches!(
            ledger.register_approval_subscription("inst-ap", 1, "corr-missing", "nonexistent", 10_000),
            Err(LedgerError::NotFound(_))
        ));

        ledger
            .record_initial_intent("inst-ap", 1, &op1, &charge_eff(), 1, None, &Val::Int(1), None, None, 1)
            .expect("op1");
        ledger
            .transition_obligation(
                "inst-ap",
                1,
                &op1,
                ObligationState::Escalated {
                    queue: "cfo".to_string(),
                },
                &Val::Unit,
                2,
            )
            .expect("escalate op1");
        ledger
            .record_initial_intent("inst-ap", 1, &op2, &charge_eff(), 1, None, &Val::Int(2), None, None, 3)
            .expect("op2");
        let op3 = OperationId::new("inst-ap", charge_eff().0, "op-3");
        ledger
            .record_initial_intent("inst-ap", 1, &op3, &charge_eff(), 1, None, &Val::Int(3), None, None, 4)
            .expect("op3");
        ledger
            .transition_obligation("inst-ap", 1, &op3, ObligationState::Unknown, &Val::Unit, 5)
            .expect("op3 unknown");
        ledger
            .register_approval_subscription("inst-ap", 1, "corr-approve-1", &op1.canonical_key(), 10_000)
            .expect("sub 1");
        // Idempotent duplicate registration succeeds!
        ledger
            .register_approval_subscription("inst-ap", 1, "corr-approve-1", &op1.canonical_key(), 10_000)
            .expect("idempotent sub 1");
        ledger
            .register_approval_subscription("inst-ap", 1, "corr-expire-2", &op2.canonical_key(), 5_000)
            .expect("sub 2");
        ledger
            .register_approval_subscription("inst-ap", 1, "corr-reject-3", &op3.canonical_key(), 10_000)
            .expect("sub 3");
    } // process exits / DB closed!

    {
        let mut reopened = Ledger::open_file(&db_path).expect("reopen wal");
        let approved_by_cfo = Val::record([
            ("approved", Val::Bool(true)),
            ("actor", Val::Str("CFO".to_string())),
        ]);
        let r1 = reopened
            .resolve_approval("inst-ap", "corr-approve-1", &approved_by_cfo, 6_000)
            .expect("resolve 1");
        let r2 = reopened
            .resolve_approval("inst-ap", "corr-approve-1", &approved_by_cfo, 6_050)
            .expect("resolve 1 dup");
        assert_eq!(r1, ApprovalResolveOutcome::Resolved);
        assert_eq!(r2, ApprovalResolveOutcome::DuplicateIgnored);

        // Conflicting second callback MUST be rejected (P1-4!)
        assert!(matches!(
            reopened.resolve_approval("inst-ap", "corr-approve-1", &Val::Str("REJECTED".to_string()), 6_060),
            Err(LedgerError::InvalidTransition(_))
        ));

        // P1-4 Regression: REJECTED callback on Unknown op-3 MUST NOT settle it (escalates to approval-rejected!)
        let r_rej = reopened
            .resolve_approval("inst-ap", "corr-reject-3", &Val::Str("REJECTED".to_string()), 6_070)
            .expect("resolve 3 rejected");
        assert_eq!(r_rej, ApprovalResolveOutcome::Resolved);

        let expired_cnt = reopened
            .expire_pending_approvals("inst-ap", 6_000)
            .expect("expire");
        assert_eq!(expired_cnt, 1);

        let r3 = reopened
            .resolve_approval("inst-ap", "corr-expire-2", &Val::Str("TOO_LATE".to_string()), 7_000)
            .expect("late on expired");
        assert_eq!(r3, ApprovalResolveOutcome::AlreadyExpired);

        let rows = reopened.list_approvals("inst-ap").expect("list");
        assert_eq!(rows.len(), 3);

        let obls = reopened.list_obligations("inst-ap").expect("obls");
        let o1 = obls.iter().find(|o| o.operation_id == op1).expect("o1");
        let o2 = obls.iter().find(|o| o.operation_id == op2).expect("o2");
        let op3 = OperationId::new("inst-ap", charge_eff().0, "op-3");
        let o3 = obls.iter().find(|o| o.operation_id == op3).expect("o3");
        assert_eq!(o1.state, ObligationState::Settled);
        assert!(matches!(o2.state, ObligationState::Escalated { .. }));
        assert_eq!(
            o3.state,
            ObligationState::Escalated {
                queue: "approval-rejected".to_string()
            }
        );
    }
    cleanup_wal_files(&db_path);
}

/// 6. Bounded 100-way fan-out with fixed pool, strict max_concurrency, queue_capacity backpressure,
///    zero-concurrency rejection, and cooperative in-flight + queued cancellation propagation!
#[test]
fn m2_bounded_fanout_backpressure_and_cancellation() {
    let mut ledger = Ledger::open_in_memory().expect("sqlite");
    ledger
        .create_instance("inst-fan", &ArtifactId("fan-v1".to_string()), 0)
        .expect("inst");

    // max_concurrency == 0 MUST fail immediately (never hang!)
    let zero_err = execute_bounded_fanout(
        &mut ledger,
        "inst-fan",
        1,
        &EffectId("subtask.run".to_string()),
        vec![],
        &BoundedFanOutConfig {
            max_concurrency: 0,
            queue_capacity: 10,
            cancel_after_completions: None,
        },
        |_t, _c| Ok(Val::Unit),
    )
    .expect_err("max_concurrency=0 must error");
    assert!(matches!(zero_err, WorkerError::Protocol(_)));

    let tasks: Vec<FanOutTask> = (0..120)
        .map(|i| FanOutTask {
            business_key: format!("subtask_{i:03}"),
            input: Val::Int(i),
        })
        .collect();

    let cfg = BoundedFanOutConfig {
        max_concurrency: 4,
        queue_capacity: 100,
        cancel_after_completions: Some(15),
    };
    let summary = execute_bounded_fanout(
        &mut ledger,
        "inst-fan",
        1,
        &EffectId("subtask.run".to_string()),
        tasks,
        &cfg,
        |task, cancel_flag| {
            for _ in 0..5 {
                if cancel_flag.load(Ordering::Acquire) {
                    return Err(Val::Str("CANCELLED".to_string()));
                }
                std::thread::sleep(std::time::Duration::from_millis(2));
            }
            Ok(Val::record([("done", task.input.clone())]))
        },
    )
    .expect("fanout");

    assert_eq!(summary.submitted, 120);
    assert_eq!(summary.backpressure_rejections, 20);
    assert!(summary.peak_in_flight <= 4);
    assert!(summary.completed >= 15);
    assert_eq!(summary.completed + summary.cancelled, 100);
    assert!(summary.cancelled > 0, "cooperative cancellation must stop queued/in-flight work");
    assert_eq!(summary.completion_order.len(), summary.completed);

    let obls = ledger.list_obligations("inst-fan").expect("obls");
    assert_eq!(obls.len(), 100);
    let committed_obls = obls
        .iter()
        .filter(|o| o.state == ObligationState::CommittedUnconsumed)
        .count();
    assert_eq!(committed_obls, summary.completed);
}

/// 7. Smoke test on fair empirical 25-way WAL benchmark (BOTH Mode A & Mode B).
#[test]
fn m2_wal_benchmark_smoke() {
    let m_a = bench_serialized_wal_writer(25, 4);
    assert_eq!(m_a.total_commits, 50);
    assert_eq!(m_a.busy_conflicts, 0);
    assert!(m_a.pre_checkpoint_wal_only_bytes > 0);
    assert!(m_a.db_plus_wal_bytes > 0);

    let m_b = bench_multi_conn_wal_writers(25, 4);
    assert_eq!(m_b.total_commits, 50);
    assert!(m_b.pre_checkpoint_wal_only_bytes > 0);
    assert!(m_b.db_plus_wal_bytes > 0);
}

/// 8. Audit2 P0-2 & P0-3: Unified replay catches ObligationOp omission/substitution,
///    replays read-only Race loser faithfully, and avoids nested Race double-attribution!
#[test]
fn m2_audit2_p0_02_03_unified_replay_and_readonly_nested_race() {
    let mut contracts = BTreeMap::new();
    contracts.insert(
        charge_eff(),
        EffectContract {
            id: charge_eff(),
            version: 1,
            kind: EffectKind::ExternalWrite,
            delivery: DeliveryPolicy::NoAutoRetry,
            dedup: DedupGuarantee::IdempotentBy {
                key_field: "idemp_key".to_string(),
                ttl_ms: 86_400_000,
            },
            reconcile: Some(query_eff()),
            compensate: None,
            payload_mode: PayloadMode::InlineJson,
        },
    );
    contracts.insert(
        query_eff(),
        EffectContract {
            id: query_eff(),
            version: 1,
            kind: EffectKind::ReadOnly,
            delivery: DeliveryPolicy::NoAutoRetry,
            dedup: DedupGuarantee::None,
            reconcile: None,
            compensate: None,
            payload_mode: PayloadMode::InlineJson,
        },
    );

    // Part A: Read-only loser branch (pending_loser_ops is EMPTY, yet loser ran ReadOnly query!)
    let prog_ro_race = Program {
        artifact_id: ArtifactId("ro-race-v1".to_string()),
        core_semantics_ver: 1,
        contracts: contracts.clone(),
        retained_queries: [query_eff()].into_iter().collect(),
        retained_evidence_keys: BTreeSet::new(),
        retains_aggregate_summary: true,
        pure_fns: BTreeMap::new(),
        workflow: WorkflowDef {
            name: "ro_race".to_string(),
            params: vec!["k".to_string()],
            body: CoreExpr::Race {
                site_id: SiteId("race_ro".to_string()),
                left: Box::new(CoreExpr::Return(PureExpr::Lit(Val::Str("WIN".to_string())))),
                right: Box::new(CoreExpr::Perform {
                    site_id: SiteId("site_ro_loser".to_string()),
                    effect: query_eff(),
                    business_key: PureExpr::Var("k".to_string()),
                    input: PureExpr::MakeRecord(vec![("key".to_string(), PureExpr::Var("k".to_string()))]),
                    bind: "q".to_string(),
                    next: Box::new(CoreExpr::Return(PureExpr::Var("q".to_string()))),
                }),
                bind_winner: "w".to_string(),
                bind_pending_refs: "p".to_string(),
                next: Box::new(CoreExpr::Return(PureExpr::Var("w".to_string()))),
            },
            on_late_event: None,
            on_unknown_recovery: None,
        },
        frozen_vow: FrozenVow::empty(),
        fuel_limit: 5_000,
    };

    let mut ledger = Ledger::open_in_memory().expect("sqlite");
    ledger
        .create_instance("inst-ro", &prog_ro_race.artifact_id, 0)
        .expect("inst");
    let mut world = SimWorld::new(0);
    world.queryable_effects.insert(query_eff());
    let live_ro = {
        let mut sim = SimHandler::new("inst-ro", 1, &mut ledger, &mut world);
        sim.race_left_wins = true;
        let mut m = Machine::new(&prog_ro_race, &mut sim);
        m.run_workflow(vec![Val::Str("k1".to_string())]).expect("live ro")
    };
    let evs = ledger.list_events("inst-ro").expect("evs");
    let mut rep_ro = ReplayHandler::from_events("inst-ro", &evs, false);
    let mut m_ro = Machine::new(&prog_ro_race, &mut rep_ro);
    let replay_ro = m_ro.run_workflow(vec![Val::Str("k1".to_string())]).expect("replay ro");
    rep_ro.verify_all_consumed().expect("ro race all consumed");
    assert_eq!(replay_ro.trace_hash, live_ro.trace_hash);

    // Part B: Deleting or substituting ObligationOp (Reconcile -> Escalate) MUST fail Replay!
    let make_obl_prog = |action_opt: Option<ObligationAction>| Program {
        artifact_id: ArtifactId("obl-v1".to_string()),
        core_semantics_ver: 1,
        contracts: contracts.clone(),
        retained_queries: [query_eff()].into_iter().collect(),
        retained_evidence_keys: BTreeSet::new(),
        retains_aggregate_summary: true,
        pure_fns: BTreeMap::new(),
        workflow: WorkflowDef {
            name: "obl_test".to_string(),
            params: vec!["k".to_string()],
            body: CoreExpr::Perform {
                site_id: SiteId("s_chg".to_string()),
                effect: charge_eff(),
                business_key: PureExpr::Var("k".to_string()),
                input: PureExpr::MakeRecord(vec![
                    ("order_id".to_string(), PureExpr::Var("k".to_string())),
                    ("idemp_key".to_string(), PureExpr::Var("k".to_string())),
                ]),
                bind: "out".to_string(),
                next: Box::new(CoreExpr::Match {
                    scrutinee: PureExpr::Var("out".to_string()),
                    arms: vec![
                        MatchArm {
                            pat: Pat::OutcomeCommitted("v".to_string()),
                            body: CoreExpr::Return(PureExpr::Var("v".to_string())),
                        },
                        MatchArm {
                            pat: Pat::OutcomeFailed("e".to_string()),
                            body: CoreExpr::Return(PureExpr::Var("e".to_string())),
                        },
                        MatchArm {
                            pat: Pat::OutcomeUnknown("t".to_string()),
                            body: match action_opt {
                                Some(act) => CoreExpr::ObligationOp {
                                    site_id: SiteId("s_obl".to_string()),
                                    target_ref: PureExpr::Var("t".to_string()),
                                    action: act,
                                    bind: "r".to_string(),
                                    next: Box::new(CoreExpr::Return(PureExpr::Var("r".to_string()))),
                                },
                                None => CoreExpr::Return(PureExpr::Lit(Val::Unit)),
                            },
                        },
                    ],
                }),
            },
            on_late_event: None,
            on_unknown_recovery: None,
        },
        frozen_vow: FrozenVow::empty(),
        fuel_limit: 5_000,
    };

    let p_reconcile = make_obl_prog(Some(ObligationAction::Reconcile {
        query_effect: query_eff(),
    }));
    let p_deleted = make_obl_prog(None);
    let p_substituted = make_obl_prog(Some(ObligationAction::Escalate {
        queue: "ops".to_string(),
        reason: PureExpr::Lit(Val::Str("swap".to_string())),
    }));

    let mut l_obl = Ledger::open_in_memory().expect("sqlite");
    l_obl.create_instance("inst-obl", &p_reconcile.artifact_id, 0).expect("inst");
    let mut w_obl = SimWorld::new(0);
    w_obl.queryable_effects.insert(query_eff());
    w_obl
        .faults
        .drop_receipt_after_commit
        .insert(FaultTarget::new(charge_eff().0, "ok1", 1));
    {
        let mut sim = SimHandler::new("inst-obl", 1, &mut l_obl, &mut w_obl);
        let mut m = Machine::new(&p_reconcile, &mut sim);
        m.run_workflow(vec![Val::Str("ok1".to_string())]).expect("live obl");
    }
    let obl_evs = l_obl.list_events("inst-obl").expect("evs");

    // Deleted ObligationOp -> verify_all_consumed MUST catch omitted ObligationOp!
    let mut rep_del = ReplayHandler::from_events("inst-obl", &obl_evs, true);
    let mut m_del = Machine::new(&p_deleted, &mut rep_del);
    m_del.run_workflow(vec![Val::Str("ok1".to_string())]).expect("run del");
    assert!(
        matches!(rep_del.verify_all_consumed(), Err(MachineError::ReplayIncompleteHistory { .. })),
        "deleting historical ObligationOp MUST fail verify_all_consumed"
    );

    // Substituted Reconcile -> Escalate -> MUST fail ReplayInputDivergence (action_digest mismatch)!
    let mut rep_sub = ReplayHandler::from_events("inst-obl", &obl_evs, true);
    let mut m_sub = Machine::new(&p_substituted, &mut rep_sub);
    let sub_err = m_sub
        .run_workflow(vec![Val::Str("ok1".to_string())])
        .expect_err("substituting Reconcile with Escalate must fail");
    assert!(matches!(sub_err, MachineError::ReplayInputDivergence { .. }));
}

/// 9. Audit2 P0-8 & P1-1/2: Worker spoofing rejected, Unknown persisted to ledger,
///    post-final stream chunk rejected, deadline timeout cancels & Drop kills hanging worker,
///    and silent double-side-effect lying worker caught by side-effect oracle!
#[test]
fn m2_audit2_p0_08_and_p1_worker_security_and_conformance() {
    let exe = mneme_exe();
    let mut ledger = Ledger::open_in_memory().expect("sqlite");
    ledger
        .create_instance("inst-sec", &ArtifactId("sec-v1".to_string()), 0)
        .expect("inst");
    let mut blobs = BlobStore::in_memory();

    // A. Cross-attempt spoofing MUST be rejected (and MUST NOT mark attempt B committed!)
    let op_a = OperationId::new("inst-sec", charge_eff().0, "a");
    let op_b = OperationId::new("inst-sec", charge_eff().0, "b");
    let (_, att_a) = ledger
        .record_initial_intent("inst-sec", 1, &op_a, &charge_eff(), 1, None, &Val::Int(1), Some("a"), None, 10)
        .expect("a");
    let (_, att_b) = ledger
        .record_initial_intent("inst-sec", 1, &op_b, &charge_eff(), 1, None, &Val::Int(2), Some("b"), None, 11)
        .expect("b");

    let spoof_flag = format!("--spoof-attempt={}", att_b.0);
    let mut spoofer = StdioWorkerClient::spawn(&exe, &["worker-mock", &spoof_flag]).expect("spawn spoofer");
    let inv_a = WorkerMessage::Invoke {
        attempt_id: att_a,
        instance_id: "inst-sec".to_string(),
        op_id: op_a,
        effect_id: charge_eff(),
        contract_ver: 1,
        fencing_epoch: 1,
        dedup_key: Some("a".to_string()),
        deadline_ms: 5_000,
        input: Val::Int(1),
        blob_refs: Vec::new(),
    };
    let spoof_err = spoofer
        .invoke_and_ingest(&mut ledger, &mut blobs, inv_a, 1024, 15)
        .expect_err("spoofed attempt_id reply must be rejected");
    assert!(matches!(spoof_err, WorkerError::Protocol(_)));
    let ob_b = ledger
        .list_obligations("inst-sec")
        .expect("obls")
        .into_iter()
        .find(|o| o.operation_id == op_b)
        .expect("op_b");
    assert_eq!(ob_b.state, ObligationState::Requested, "spoofed reply must NEVER commit B");
    spoofer.shutdown().expect("shutdown spoofer");

    // B. WorkerMessage::Unknown MUST persist ObligationState::Unknown in ledger!
    let op_u = OperationId::new("inst-sec", charge_eff().0, "u");
    let (_, att_u) = ledger
        .record_initial_intent("inst-sec", 1, &op_u, &charge_eff(), 1, None, &Val::Int(3), Some("u"), None, 20)
        .expect("u");
    let mut unk_worker = StdioWorkerClient::spawn(&exe, &["worker-mock", "--emit-unknown"]).expect("spawn unk");
    let inv_u = WorkerMessage::Invoke {
        attempt_id: att_u,
        instance_id: "inst-sec".to_string(),
        op_id: op_u.clone(),
        effect_id: charge_eff(),
        contract_ver: 1,
        fencing_epoch: 1,
        dedup_key: Some("u".to_string()),
        deadline_ms: 5_000,
        input: Val::Int(3),
        blob_refs: Vec::new(),
    };
    let (reply_u, _, _) = unk_worker
        .invoke_and_ingest(&mut ledger, &mut blobs, inv_u, 1024, 25)
        .expect("unk invoke");
    assert!(matches!(reply_u, WorkerMessage::Unknown { .. }));
    let ob_u = ledger
        .list_obligations("inst-sec")
        .expect("obls")
        .into_iter()
        .find(|o| o.operation_id == op_u)
        .expect("op_u");
    assert_eq!(ob_u.state, ObligationState::Unknown);
    unk_worker.shutdown().expect("shutdown unk");

    // C. Post-final stream chunk MUST be rejected by stream state machine!
    let llm_eff = EffectId("llm.generate".to_string());
    let op_s = OperationId::new("inst-sec", llm_eff.0.clone(), "s");
    let (_, att_s) = ledger
        .record_initial_intent("inst-sec", 1, &op_s, &llm_eff, 1, None, &Val::Str("hi".to_string()), Some("s"), None, 30)
        .expect("s");
    let mut bad_stream = StdioWorkerClient::spawn(&exe, &["worker-mock", "--emit-post-final-chunk"]).expect("spawn bad stream");
    let inv_s = WorkerMessage::Invoke {
        attempt_id: att_s,
        instance_id: "inst-sec".to_string(),
        op_id: op_s,
        effect_id: llm_eff,
        contract_ver: 1,
        fencing_epoch: 1,
        dedup_key: Some("s".to_string()),
        deadline_ms: 5_000,
        input: Val::Str("hi".to_string()),
        blob_refs: Vec::new(),
    };
    let stream_err = bad_stream
        .invoke_and_ingest(&mut ledger, &mut blobs, inv_s, 1024, 35)
        .expect_err("post-final stream chunk must fail");
    assert!(matches!(stream_err, WorkerError::Ledger(_)));
    bad_stream.shutdown().expect("shutdown bad stream");

    // D. Hanging worker hits deadline Timeout (never blocks forever!) & Drop kills process cleanly!
    let op_h = OperationId::new("inst-sec", charge_eff().0, "h");
    let (_, att_h) = ledger
        .record_initial_intent("inst-sec", 1, &op_h, &charge_eff(), 1, None, &Val::Int(4), Some("h"), None, 40)
        .expect("h");
    {
        let mut hanger = StdioWorkerClient::spawn(&exe, &["worker-mock", "--hang"]).expect("spawn hang");
        let inv_h = WorkerMessage::Invoke {
            attempt_id: att_h,
            instance_id: "inst-sec".to_string(),
            op_id: op_h,
            effect_id: charge_eff(),
            contract_ver: 1,
            fencing_epoch: 1,
            dedup_key: Some("h".to_string()),
            deadline_ms: 150, // 150ms deadline!
            input: Val::Int(4),
            blob_refs: Vec::new(),
        };
        let timeout_err = hanger
            .invoke_and_ingest(&mut ledger, &mut blobs, inv_h, 1024, 45)
            .expect_err("hanging worker must hit deadline timeout");
        assert_eq!(timeout_err, WorkerError::Timeout);
        // `hanger` is dropped here -> Drop kills + waits child cleanly!
    }

    // E. Silent lying worker (returns static "STATIC_OK" yet commits 2 external side effects!)
    // MUST be caught by `verify_worker_idempotency_with_side_effect_oracle`!
    let log_path = std::env::temp_dir().join(format!("mneme_side_effects_{}.log", std::process::id()));
    let _ = std::fs::remove_file(&log_path);
    let log_flag = format!("--silent-side-effect-log={}", log_path.display());
    let mut silent_liar = StdioWorkerClient::spawn(&exe, &["worker-mock", &log_flag]).expect("spawn silent liar");
    let lp_clone = log_path.clone();
    let conf = verify_worker_idempotency_with_side_effect_oracle(
        &mut silent_liar,
        &charge_eff(),
        "dup-static-ok",
        &Val::Int(100),
        Some(move || {
            std::fs::read_to_string(&lp_clone)
                .map(|s| s.lines().count())
                .unwrap_or(0)
        }),
    )
    .expect("conformance probe");
    assert_eq!(conf.first_output, conf.second_output);
    assert_eq!(conf.observed_side_effects, Some(2));
    assert!(
        !conf.idempotency_honored,
        "silent double-commit worker returning static OK MUST fail side-effect conformance: {conf:?}"
    );
    silent_liar.shutdown().expect("shutdown silent liar");
    let _ = std::fs::remove_file(&log_path);

    // F. Audit3 P0-8: Mismatched (attempt_a, op_b) in Invoke MUST be rejected BEFORE dispatch!
    let op_m1 = OperationId::new("inst-sec", charge_eff().0, "m1");
    let op_m2 = OperationId::new("inst-sec", charge_eff().0, "m2");
    let (_, att_m1) = ledger
        .record_initial_intent("inst-sec", 1, &op_m1, &charge_eff(), 1, None, &Val::Int(1), Some("m1"), None, 50)
        .expect("m1");
    let (_, _att_m2) = ledger
        .record_initial_intent("inst-sec", 1, &op_m2, &charge_eff(), 1, None, &Val::Int(2), Some("m2"), None, 51)
        .expect("m2");
    let mut ok_worker = StdioWorkerClient::spawn(&exe, &["worker-mock"]).expect("spawn ok");
    let bad_combo = WorkerMessage::Invoke {
        attempt_id: att_m1,
        instance_id: "inst-sec".to_string(),
        op_id: op_m2, // WRONG op_id for att_m1!
        effect_id: charge_eff(),
        contract_ver: 1,
        fencing_epoch: 1,
        dedup_key: Some("m1".to_string()),
        deadline_ms: 5_000,
        input: Val::Int(1),
        blob_refs: Vec::new(),
    };
    assert!(matches!(
        ok_worker.invoke_and_ingest(&mut ledger, &mut blobs, bad_combo, 1024, 52),
        Err(WorkerError::Ledger(_))
    ));
    ok_worker.shutdown().expect("shutdown ok");

    // G. Audit3 P0-8: Signed u64::MAX stream chunk_seq overflow MUST be rejected!
    assert!(matches!(
        ledger.record_stream_chunk("inst-sec", 1, "c-ovf", "s-ovf", u64::MAX, true, false, false, &Val::Unit, 60),
        Err(LedgerError::InvalidTransition(_))
    ));
}

/// 10. Audit3 P0-2 & P0-3 & P1-3: Legitimate Compensate self-replays cleanly,
///     nested Race avoids double-attribution, and in-flight fan-out cancel marks Unknown (not Failed)!
#[test]
fn m2_audit3_compensate_replay_nested_race_and_inflight_cancel_unknown() {
    let mut contracts = BTreeMap::new();
    contracts.insert(
        charge_eff(),
        EffectContract {
            id: charge_eff(),
            version: 1,
            kind: EffectKind::ExternalWrite,
            delivery: DeliveryPolicy::NoAutoRetry,
            dedup: DedupGuarantee::IdempotentBy {
                key_field: "idemp_key".to_string(),
                ttl_ms: 86_400_000,
            },
            reconcile: Some(query_eff()),
            compensate: Some(mneme::scenarios::refund_eff()),
            payload_mode: PayloadMode::InlineJson,
        },
    );
    contracts.insert(
        mneme::scenarios::refund_eff(),
        EffectContract {
            id: mneme::scenarios::refund_eff(),
            version: 1,
            kind: EffectKind::ExternalWrite,
            delivery: DeliveryPolicy::NoAutoRetry,
            dedup: DedupGuarantee::None,
            reconcile: None,
            compensate: None,
            payload_mode: PayloadMode::InlineJson,
        },
    );
    contracts.insert(
        query_eff(),
        EffectContract {
            id: query_eff(),
            version: 1,
            kind: EffectKind::ReadOnly,
            delivery: DeliveryPolicy::NoAutoRetry,
            dedup: DedupGuarantee::None,
            reconcile: None,
            compensate: None,
            payload_mode: PayloadMode::InlineJson,
        },
    );

    // A. Legitimate Compensate self-replays identically without phantom Perform mismatch (P0-2!)
    let prog_comp = Program {
        artifact_id: ArtifactId("comp-replay-v1".to_string()),
        core_semantics_ver: 1,
        contracts: contracts.clone(),
        retained_queries: [query_eff()].into_iter().collect(),
        retained_evidence_keys: BTreeSet::new(),
        retains_aggregate_summary: true,
        pure_fns: BTreeMap::new(),
        workflow: WorkflowDef {
            name: "comp_replay".to_string(),
            params: vec!["k".to_string()],
            body: CoreExpr::Perform {
                site_id: SiteId("s_c".to_string()),
                effect: charge_eff(),
                business_key: PureExpr::Var("k".to_string()),
                input: PureExpr::MakeRecord(vec![
                    ("order_id".to_string(), PureExpr::Var("k".to_string())),
                    ("idemp_key".to_string(), PureExpr::Var("k".to_string())),
                ]),
                bind: "out".to_string(),
                next: Box::new(CoreExpr::Match {
                    scrutinee: PureExpr::Var("out".to_string()),
                    arms: vec![
                        MatchArm {
                            pat: Pat::OutcomeCommitted("v".to_string()),
                            body: CoreExpr::Return(PureExpr::Var("v".to_string())),
                        },
                        MatchArm {
                            pat: Pat::OutcomeFailed("e".to_string()),
                            body: CoreExpr::Return(PureExpr::Var("e".to_string())),
                        },
                        MatchArm {
                            pat: Pat::OutcomeUnknown("t".to_string()),
                            body: CoreExpr::ObligationOp {
                                site_id: SiteId("s_comp".to_string()),
                                target_ref: PureExpr::Var("t".to_string()),
                                action: ObligationAction::Compensate {
                                    comp_effect: mneme::scenarios::refund_eff(),
                                    comp_business_key: PureExpr::Var("k".to_string()),
                                    comp_input: PureExpr::MakeRecord(vec![(
                                        "order_id".to_string(),
                                        PureExpr::Var("k".to_string()),
                                    )]),
                                },
                                bind: "child".to_string(),
                                next: Box::new(CoreExpr::Return(PureExpr::Var("child".to_string()))),
                            },
                        },
                    ],
                }),
            },
            on_late_event: None,
            on_unknown_recovery: None,
        },
        frozen_vow: FrozenVow::empty(),
        fuel_limit: 5_000,
    };

    let mut l_comp = Ledger::open_in_memory().expect("sqlite");
    l_comp.create_instance_for_program("inst-comp", &prog_comp, 0).expect("inst");
    let mut w_comp = SimWorld::new(0);
    w_comp
        .faults
        .drop_receipt_after_commit
        .insert(FaultTarget::new(charge_eff().0, "ord-c1", 1));
    let live_comp = {
        let mut sim = SimHandler::new("inst-comp", 1, &mut l_comp, &mut w_comp);
        let mut m = Machine::new(&prog_comp, &mut sim);
        m.run_workflow(vec![Val::Str("ord-c1".to_string())]).expect("live comp")
    };
    let evs_comp = l_comp.list_events("inst-comp").expect("evs");
    let mut rep_comp = ReplayHandler::from_events("inst-comp", &evs_comp, false);
    let mut m_comp = Machine::new(&prog_comp, &mut rep_comp);
    let replay_comp = m_comp
        .run_workflow(vec![Val::Str("ord-c1".to_string())])
        .expect("Compensate must self-replay cleanly!");
    rep_comp.verify_all_consumed().expect("all consumed");
    assert_eq!(replay_comp.value, live_comp.value);

    // B. Nested Race: inner Race claims inner loser op; outer Race does NOT double-attribute it (P0-3!)
    let prog_nested = Program {
        artifact_id: ArtifactId("nested-race-v1".to_string()),
        core_semantics_ver: 1,
        contracts,
        retained_queries: [query_eff()].into_iter().collect(),
        retained_evidence_keys: BTreeSet::new(),
        retains_aggregate_summary: true,
        pure_fns: BTreeMap::new(),
        workflow: WorkflowDef {
            name: "nested_race".to_string(),
            params: vec!["k".to_string()],
            body: CoreExpr::Race {
                site_id: SiteId("outer_race".to_string()),
                left: Box::new(CoreExpr::Return(PureExpr::Lit(Val::Str("OUTER_WIN".to_string())))),
                right: Box::new(CoreExpr::Race {
                    site_id: SiteId("inner_race".to_string()),
                    left: Box::new(CoreExpr::Return(PureExpr::Lit(Val::Str("INNER_WIN".to_string())))),
                    right: Box::new(CoreExpr::Perform {
                        site_id: SiteId("inner_charge".to_string()),
                        effect: charge_eff(),
                        business_key: PureExpr::Var("k".to_string()),
                        input: PureExpr::MakeRecord(vec![
                            ("order_id".to_string(), PureExpr::Var("k".to_string())),
                            ("idemp_key".to_string(), PureExpr::Var("k".to_string())),
                        ]),
                        bind: "o".to_string(),
                        next: Box::new(CoreExpr::Match {
                            scrutinee: PureExpr::Var("o".to_string()),
                            arms: vec![
                                MatchArm {
                                    pat: Pat::OutcomeCommitted("v".to_string()),
                                    body: CoreExpr::Return(PureExpr::Var("v".to_string())),
                                },
                                MatchArm {
                                    pat: Pat::OutcomeFailed("e".to_string()),
                                    body: CoreExpr::Return(PureExpr::Var("e".to_string())),
                                },
                                MatchArm {
                                    pat: Pat::OutcomeUnknown("u".to_string()),
                                    body: CoreExpr::Return(PureExpr::Var("u".to_string())),
                                },
                            ],
                        }),
                    }),
                    bind_winner: "iw".to_string(),
                    bind_pending_refs: "ip".to_string(),
                    next: Box::new(CoreExpr::Return(PureExpr::ListLen(Box::new(PureExpr::Var("ip".to_string()))))),
                }),
                bind_winner: "ow".to_string(),
                bind_pending_refs: "op".to_string(),
                next: Box::new(CoreExpr::Return(PureExpr::MakeRecord(vec![
                    ("outer_pending".to_string(), PureExpr::ListLen(Box::new(PureExpr::Var("op".to_string())))),
                ]))),
            },
            on_late_event: None,
            on_unknown_recovery: None,
        },
        frozen_vow: FrozenVow::empty(),
        fuel_limit: 5_000,
    };
    let mut l_nest = Ledger::open_in_memory().expect("sqlite");
    l_nest.create_instance_for_program("inst-nest", &prog_nested, 0).expect("inst");
    let mut w_nest = SimWorld::new(0);
    w_nest
        .faults
        .drop_receipt_after_commit
        .insert(FaultTarget::new(charge_eff().0, "ord-n1", 1));
    let live_nest = {
        let mut sim = SimHandler::new("inst-nest", 1, &mut l_nest, &mut w_nest);
        sim.race_left_wins = true;
        let mut m = Machine::new(&prog_nested, &mut sim);
        m.run_workflow(vec![Val::Str("ord-n1".to_string())]).expect("live nested")
    };
    // Inner race claimed `ord-n1`; outer pending MUST be 0 (zero double-attribution!)
    assert_eq!(live_nest.value.get_field("outer_pending"), Some(&Val::Int(0)));
    let evs_nest = l_nest.list_events("inst-nest").expect("evs");
    let mut rep_nest = ReplayHandler::from_events("inst-nest", &evs_nest, false);
    let mut m_nest = Machine::new(&prog_nested, &mut rep_nest);
    let replay_nest = m_nest.run_workflow(vec![Val::Str("ord-n1".to_string())]).expect("replay nested");
    rep_nest.verify_all_consumed().expect("nested all consumed");
    assert_eq!(replay_nest.value, live_nest.value);

    // C. In-flight fan-out cancel MUST trigger `in_flight_cancelled > 0` AND mark obligation `Unknown` (P1-3!)
    let mut l_if = Ledger::open_in_memory().expect("sqlite");
    l_if.create_instance("inst-if", &ArtifactId("if-v1".to_string()), 0).expect("inst");
    let tasks: Vec<FanOutTask> = (0..8)
        .map(|i| FanOutTask {
            business_key: format!("t_{i}"),
            input: Val::Int(i),
        })
        .collect();
    let peer_in_flight = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
    let peer_flag = std::sync::Arc::clone(&peer_in_flight);
    let sum = execute_bounded_fanout(
        &mut l_if,
        "inst-if",
        1,
        &EffectId("slow.task".to_string()),
        tasks,
        &BoundedFanOutConfig {
            max_concurrency: 4,
            queue_capacity: 8,
            cancel_after_completions: Some(1),
        },
        move |task, cancel_flag| {
            // Task 0 waits deterministically until at least one peer is genuinely in-flight,
            // then completes quickly to trigger cooperative in-flight cancellation (zero CI flake!).
            if task.input == Val::Int(0) {
                for _ in 0..200 {
                    if peer_flag.load(Ordering::Acquire) {
                        break;
                    }
                    std::thread::sleep(std::time::Duration::from_millis(2));
                }
                return Ok(Val::Str("fast_ok".to_string()));
            }
            peer_flag.store(true, Ordering::Release);
            for _ in 0..80 {
                if cancel_flag.load(Ordering::Acquire) {
                    return Err(Val::Str("CANCELLED".to_string()));
                }
                std::thread::sleep(std::time::Duration::from_millis(5));
            }
            Ok(Val::Str("slow_ok".to_string()))
        },
    )
    .expect("in-flight fanout");
    assert!(
        sum.in_flight_cancelled > 0,
        "must observe in-flight cooperative cancellation: {sum:?}"
    );
    let unknown_cnt = l_if
        .list_obligations("inst-if")
        .expect("obls")
        .iter()
        .filter(|o| o.state == ObligationState::Unknown)
        .count();
    assert_eq!(
        unknown_cnt, sum.in_flight_cancelled,
        "in-flight cancelled tasks must be recorded as Unknown (never falsely Failed)"
    );
}
