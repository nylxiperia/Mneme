use mneme::ir::{
    ArtifactId, CoreExpr, DedupGuarantee, DeliveryPolicy, EffectContract, EffectKind,
    FrozenVow, FutureCommitment, LateEventHandler, MatchArm, OperationId, Pat, PayloadMode,
    Program, PureExpr, SiteId, Val, WorkflowDef,
};
use mneme::ledger::{
    CasOutcome, ExternalFactStatus, JournalEventType, Ledger, LedgerError, ObligationState,
    PublicFactKind, ReceiptOutcome,
};
use mneme::machine::{MachineError, ReplayHandler};
use mneme::scenarios::{
    build_checkout_program, charge_eff, cleanup_wal_files, query_eff, refund_eff,
    run_all_m1_scenarios, safe_late_refund_handler, safe_reconcile_first_recovery_handler,
    scenario_1_missed_refund, scenario_2_duplicate_refund,
    scenario_3_out_of_order_and_duplicate_receipts, scenario_4_expired_idempotency_ttl,
    scenario_5_zombie_worker_fencing, scenario_6_silent_input_mutation,
    scenario_7_epistemic_loss_8_choose_4, scenario_8_safe_pure_refactor,
    scenario_9_minimal_witness_retirement, temp_wal_path,
};
use mneme::sim::{ExternalActionLog, SimWorld, check_fencing_oracle};
use mneme::verify::{
    EpistemicContext, HittingSetOutcome, RolloutDecision, solve_minimal_prefetch_hitting_set,
    verify_takeover,
};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, Barrier};

// =========================================================================
// Core 9 M1 Scenarios (asserting concrete decisions, coverage & witnesses!)
// =========================================================================

#[test]
fn m1_case_1_missed_refund_rejected() {
    let res = scenario_1_missed_refund();
    assert!(res.passed, "Case #1 failed: {:?}", res.report);
    assert_eq!(res.report.l1_replayed_ops, 1);
    assert_eq!(res.report.l2_unsettled_obligations, 1);
}

#[test]
fn m1_case_2_duplicate_refund_rejected() {
    let res = scenario_2_duplicate_refund();
    assert!(res.passed, "Case #2 failed: {:?}", res.report);
    assert!(res.report.l3_fault_scenarios_run >= 2);
}

#[test]
fn m1_case_3_out_of_order_duplicate_receipts_upgrade() {
    let res = scenario_3_out_of_order_and_duplicate_receipts();
    assert!(res.passed, "Case #3 failed: {:?}", res.report);
    assert!(res.oracle_passed);
}

#[test]
fn m1_case_4_expired_idempotency_ttl_rejected_via_real_clock_jump() {
    let res = scenario_4_expired_idempotency_ttl();
    assert!(res.passed, "Case #4 failed: {:?}", res.report);
    assert!(res.report.l3_fault_scenarios_run >= 1);
}

#[test]
fn m1_case_5_zombie_worker_fencing_and_late_fact() {
    let res = scenario_5_zombie_worker_fencing();
    assert!(res.passed, "Case #5 failed: {:?}", res.report);
    assert!(res.oracle_passed);
}

#[test]
fn m1_case_6_silent_input_mutation_rejected() {
    let res = scenario_6_silent_input_mutation();
    assert!(res.passed, "Case #6 failed: {:?}", res.report);
}

#[test]
fn m1_case_7_epistemic_loss_8_choose_4_full_stack_rejected() {
    let res = scenario_7_epistemic_loss_8_choose_4();
    assert!(res.passed, "Case #7 failed: {:?}", res.report);
    assert_eq!(res.report.l1_replayed_ops, 8);
    assert_eq!(res.report.l2_unsettled_obligations, 8);
    let w = res.report.epistemic_witness.expect("2-world witness");
    assert_eq!(w.indistinguishable_world_count, 70);
    assert_eq!(w.additional_bits_required, 7);
    assert_eq!(w.total_bits_required, 7);
}

#[test]
fn m1_case_8_safe_pure_refactor_upgrades() {
    let res = scenario_8_safe_pure_refactor();
    assert!(res.passed, "Case #8 failed: {:?}", res.report);
}

#[test]
fn m1_case_9_minimal_witness_retirement_wal_reopen_cas() {
    let res = scenario_9_minimal_witness_retirement();
    assert!(res.passed, "Case #9 failed: {:?}", res.report);
    assert_eq!(res.report.l1_replayed_ops, 8);
    assert_eq!(res.report.l2_unsettled_obligations, 8);
}

#[test]
fn m1_full_suite_metrics_non_vacuous() {
    let summary = run_all_m1_scenarios();
    assert_eq!(summary.total, 9);
    assert_eq!(summary.passed, 9);
    assert_eq!(summary.false_accepts, 0);
    assert_eq!(summary.safe_upgrades_passed, summary.safe_upgrades_total);
    assert_eq!(summary.migrations_synthesized, 1);
    assert_eq!(summary.pin_count, 0);
}

// =========================================================================
// Post-Audit P0/P1 Hardening Regressions (Every Codex Finding Tested!)
// =========================================================================

/// P0-01 Bidirectional check: safe reconcile-first recovery with AutoRetry + 24h TTL MUST PASS L3!
#[test]
fn audit_p0_01_safe_reconcile_first_passes_ttl_expiry() {
    let old_prog = build_checkout_program(
        "rel-ttl-1",
        100,
        true,
        false,
        true,
        false,
        Some(safe_late_refund_handler(false)),
        Some(safe_reconcile_first_recovery_handler()),
        vec![],
        BTreeSet::new(),
    );
    let new_prog = build_checkout_program(
        "rel-ttl-2",
        100,
        true,
        true, // AutoRetry enabled, BUT recovery calls Reconcile FIRST!
        true,
        false,
        Some(safe_late_refund_handler(false)),
        Some(safe_reconcile_first_recovery_handler()),
        vec![],
        BTreeSet::new(),
    );
    let mut ledger = Ledger::open_in_memory().expect("sqlite");
    ledger
        .create_instance_for_program("inst-ttl-ok", &old_prog, 100)
        .expect("inst");
    let op = OperationId::new("inst-ttl-ok", charge_eff().0, "ord-ok");
    let input = Val::record([
        ("order_id", Val::Str("ord-ok".to_string())),
        ("amount", Val::Int(100)),
        ("idemp_key", Val::Str("chg:ord-ok".to_string())),
    ]);
    let _ = ledger
        .record_initial_intent(
            "inst-ttl-ok",
            1,
            &op,
            &charge_eff(),
            1,
            None,
            &input,
            Some("chg:ord-ok"),
            Some(86_400_100),
            100,
        )
        .expect("intent");
    ledger
        .transition_obligation(
            "inst-ttl-ok",
            1,
            &op,
            ObligationState::Unknown,
            &Val::Str("lost".to_string()),
            110,
        )
        .expect("unknown");
    let rep = verify_takeover(
        &old_prog,
        &new_prog,
        &[Val::Str("ord-ok".to_string())],
        &mut ledger,
        "inst-ttl-ok",
        None,
    );
    assert_eq!(rep.decision, RolloutDecision::Upgrade, "safe reconcile-first should upgrade: {rep:?}");
}

/// P0-02 & P0-03: L4 n=21 -> PIN; 8-choose-9 -> REJECT; truncated without collision -> PIN;
/// epistemic_ctx=None with frozen commitment -> PIN; missing commitment key -> PIN.
#[test]
fn audit_p0_02_03_l4_sound_boundaries_never_false_upgrade() {
    let old_21 = build_checkout_program(
        "old-21",
        100,
        true,
        false,
        true,
        false,
        Some(safe_late_refund_handler(false)),
        None,
        vec![FutureCommitment::CancelSpecificItems {
            allowed_keys: vec!["i1".to_string()],
            charge_effect: charge_eff(),
            refund_effect: refund_eff(),
        }],
        BTreeSet::new(),
    );
    let new_21 = build_checkout_program(
        "new-21",
        100,
        true,
        false,
        false,
        false,
        Some(safe_late_refund_handler(false)),
        None,
        vec![],
        BTreeSet::new(),
    );
    let mut ledger = Ledger::open_in_memory().expect("sqlite");
    ledger
        .create_instance_for_program("inst-l4b", &old_21, 0)
        .expect("inst");

    // 1. epistemic_ctx = None with frozen future_commitments => NEVER bypass L4 to Upgrade!
    //    With M7 zero-flag auto-derivation, Mneme derives the domain from the vow and REJECTS (or PINs if incomplete).
    let rep_none = verify_takeover(
        &old_21,
        &new_21,
        &[Val::Str("x".to_string())],
        &mut ledger,
        "inst-l4b",
        None,
    );
    assert!(
        matches!(
            rep_none.decision,
            RolloutDecision::Reject { .. } | RolloutDecision::Pin { .. }
        ),
        "epistemic_ctx=None must block unsafe upgrade (Reject or Pin), got: {:?}",
        rep_none.decision
    );
    assert!(rep_none.takeover_ticket.is_none());

    // 2. n = 257 > MAX_SYMBOLIC_ITEMS (256) => PIN (NEVER empty-set UPGRADE!)
    let items257: Vec<String> = (1..=257).map(|i| format!("i{i}")).collect();
    let ctx257 = EpistemicContext {
        target_effect: charge_eff(),
        query_effect: query_eff(),
        item_keys: items257,
        exact_committed_count: None,
        ledger_item_facts: BTreeMap::new(),
        max_exact_worlds: 65_536,
    };
    let rep_257 = verify_takeover(
        &old_21,
        &new_21,
        &[Val::Str("x".to_string())],
        &mut ledger,
        "inst-l4b",
        Some(&ctx257),
    );
    assert!(matches!(rep_257.decision, RolloutDecision::Pin { .. }));

    // 3. Contradictory count 8-choose-9 (even if persisted in ledger) => REJECT!
    ledger
        .record_public_fact(
            "inst-l4b",
            1,
            None,
            Some(&charge_eff()),
            PublicFactKind::AggregateObservation,
            &Val::record([
                ("total_items", Val::Int(8)),
                ("succeeded_count", Val::Int(9)),
            ]),
            5,
        )
        .expect("agg");
    let items8: Vec<String> = (1..=8).map(|i| format!("i{i}")).collect();
    let ctx_bad = EpistemicContext {
        target_effect: charge_eff(),
        query_effect: query_eff(),
        item_keys: items8,
        exact_committed_count: Some(9),
        ledger_item_facts: BTreeMap::new(),
        max_exact_worlds: 65_536,
    };
    let rep_bad = verify_takeover(
        &old_21,
        &new_21,
        &[Val::Str("x".to_string())],
        &mut ledger,
        "inst-l4b",
        Some(&ctx_bad),
    );
    assert!(matches!(rep_bad.decision, RolloutDecision::Reject { .. }));

    // 4. Truncated bitmask enumeration (16 items, cancel i16, budget=32768 -> first 32768 masks have bit15==0!)
    // MUST return PIN, NEVER UPGRADE!
    let items16: Vec<String> = (1..=16).map(|i| format!("i{i}")).collect();
    let old_16 = build_checkout_program(
        "old-16",
        100,
        true,
        false,
        true,
        false,
        Some(safe_late_refund_handler(false)),
        None,
        vec![FutureCommitment::CancelSpecificItems {
            allowed_keys: vec!["i16".to_string()],
            charge_effect: charge_eff(),
            refund_effect: refund_eff(),
        }],
        BTreeSet::new(),
    );
    let mut ledger16 = Ledger::open_in_memory().expect("sqlite");
    ledger16
        .create_instance_for_program("inst-16", &old_16, 0)
        .expect("inst");
    let ctx16 = EpistemicContext {
        target_effect: charge_eff(),
        query_effect: query_eff(),
        item_keys: items16,
        exact_committed_count: None,
        ledger_item_facts: BTreeMap::new(),
        max_exact_worlds: 32_768,
    };
    let rep_trunc = verify_takeover(
        &old_16,
        &new_21,
        &[Val::Str("x".to_string())],
        &mut ledger16,
        "inst-16",
        Some(&ctx16),
    );
    assert!(
        matches!(rep_trunc.decision, RolloutDecision::Pin { .. }),
        "truncated L4 search must PIN, never UPGRADE: {rep_trunc:?}"
    );
}

/// P0-04 Regression: Old ledger knows A=true, B=false (count=1), but new_prog drops per-item evidence
/// (`retained_evidence_keys = {}`) and retires query -> MUST STILL REJECT (amnesia)!
#[test]
fn audit_p0_04_dropped_old_facts_still_caught_as_epistemic_loss() {
    let old_p = build_checkout_program(
        "old-p04",
        100,
        true,
        false,
        true,
        false,
        Some(safe_late_refund_handler(false)),
        None,
        vec![FutureCommitment::CancelSpecificItems {
            allowed_keys: vec!["A".to_string()],
            charge_effect: charge_eff(),
            refund_effect: refund_eff(),
        }],
        ["A".to_string(), "B".to_string()].into_iter().collect(),
    );
    let new_p = build_checkout_program(
        "new-p04-amnesic",
        100,
        true,
        false,
        false, // query retired
        false,
        Some(safe_late_refund_handler(false)),
        None,
        vec![],
        BTreeSet::new(), // DROPPED A and B evidence keys!
    );
    let mut ledger = Ledger::open_in_memory().expect("sqlite");
    ledger
        .create_instance_for_program("inst-p04", &old_p, 0)
        .expect("inst");
    // Persist the real old facts & aggregate count in SQLite ledger!
    ledger
        .record_public_fact(
            "inst-p04",
            1,
            None,
            Some(&charge_eff()),
            PublicFactKind::PreFetchedEvidence,
            &Val::record([("item_key", Val::Str("A".to_string())), ("committed", Val::Bool(true))]),
            1,
        )
        .expect("fact A");
    ledger
        .record_public_fact(
            "inst-p04",
            1,
            None,
            Some(&charge_eff()),
            PublicFactKind::PreFetchedEvidence,
            &Val::record([("item_key", Val::Str("B".to_string())), ("committed", Val::Bool(false))]),
            2,
        )
        .expect("fact B");
    ledger
        .record_public_fact(
            "inst-p04",
            1,
            None,
            Some(&charge_eff()),
            PublicFactKind::AggregateObservation,
            &Val::record([("total_items", Val::Int(2)), ("succeeded_count", Val::Int(1))]),
            3,
        )
        .expect("agg");
    let ctx = EpistemicContext::from_ledger(
        &ledger,
        "inst-p04",
        charge_eff(),
        query_eff(),
        vec!["A".to_string(), "B".to_string()],
    )
    .expect("from_ledger");
    let rep = verify_takeover(
        &old_p,
        &new_p,
        &[Val::Str("x".to_string())],
        &mut ledger,
        "inst-p04",
        Some(&ctx),
    );
    assert!(
        matches!(rep.decision, RolloutDecision::Reject { .. }),
        "dropping previously known per-item facts must REJECT: {rep:?}"
    );
}

/// P1-01 Regression: Codex's exact 17-item / 1-succeeded / cancel item_1 counterexample!
/// Naive order-deletion greedy picked 16 queries; our exact Branch-and-Bound solver MUST find 1 query (`i1`)!
#[test]
fn audit_p1_01_17_item_hitting_set_finds_optimal_1_query() {
    let items: Vec<String> = (1..=17).map(|i| format!("i{i}")).collect();
    let worlds: Vec<u64> = (0..17).map(|i| 1u64 << i).collect(); // exactly 1 of 17 succeeded (17 worlds)
    let ctx = EpistemicContext {
        target_effect: charge_eff(),
        query_effect: query_eff(),
        item_keys: items,
        exact_committed_count: Some(1),
        ledger_item_facts: BTreeMap::new(),
        max_exact_worlds: 65_536,
    };
    let comms = vec![FutureCommitment::CancelSpecificItems {
        allowed_keys: vec!["i1".to_string()],
        charge_effect: charge_eff(),
        refund_effect: refund_eff(),
    }];
    let candidates: Vec<usize> = (0..17).collect();
    let res = solve_minimal_prefetch_hitting_set(&worlds, &ctx, &comms, &[], &candidates, true);
    assert_eq!(
        res,
        HittingSetOutcome::Solved {
            chosen: vec![0],
            is_minimal: true,
        },
        "must pick optimal 1 query [i1], NOT greedy 16!"
    );

    // P1-6 Regression: Empty separator candidates MUST explicitly return Unsolvable!
    let unsolv = solve_minimal_prefetch_hitting_set(&worlds, &ctx, &comms, &[], &[], true);
    assert_eq!(unsolv, HittingSetOutcome::Unsolvable);
}

/// P0-05 Regression: Ordered Replay rejects reordering (B -> A) and omission (A only)!
#[test]
fn audit_p0_05_ordered_replay_rejects_reordering_and_omission() {
    let mut ledger = Ledger::open_in_memory().expect("sqlite");
    ledger
        .create_instance("inst-ord", &ArtifactId("v1".to_string()), 0)
        .expect("inst");
    let op_a = OperationId::new("inst-ord", charge_eff().0, "A");
    let op_b = OperationId::new("inst-ord", charge_eff().0, "B");
    let _ = ledger
        .record_initial_intent("inst-ord", 1, &op_a, &charge_eff(), 1, None, &Val::Int(1), None, None, 10)
        .expect("a");
    let _ = ledger
        .record_initial_intent("inst-ord", 1, &op_b, &charge_eff(), 1, None, &Val::Int(2), None, None, 20)
        .expect("b");
    let events = ledger.list_events("inst-ord").expect("events");

    // Reorder: attempt B first -> ReplayOrderDivergence!
    let mut rep_reorder = ReplayHandler::from_events("inst-ord", &events, true);
    let c = EffectContract {
        id: charge_eff(),
        version: 1,
        kind: EffectKind::ExternalWrite,
        delivery: DeliveryPolicy::NoAutoRetry,
        dedup: DedupGuarantee::None,
        reconcile: None,
        compensate: None,
        payload_mode: PayloadMode::InlineJson,
    };
    let err = mneme::machine::InteractionHandler::on_perform(
        &mut rep_reorder,
        &SiteId("s1".to_string()),
        &c,
        &op_b,
        &Val::Int(2),
    )
    .expect_err("reordering must fail");
    assert!(matches!(err, MachineError::ReplayOrderDivergence { .. }));

    // Omission: consume only A -> verify_all_consumed must fail!
    let mut rep_omit = ReplayHandler::from_events("inst-ord", &events, true);
    let _ = mneme::machine::InteractionHandler::on_perform(
        &mut rep_omit,
        &SiteId("s1".to_string()),
        &c,
        &op_a,
        &Val::Int(1),
    )
    .expect("a ok");
    let omit_err = rep_omit
        .verify_all_consumed()
        .expect_err("omitting B must fail");
    assert!(matches!(
        omit_err,
        MachineError::ReplayIncompleteHistory {
            consumed: 1,
            total_recorded: 2,
            ..
        }
    ));
}

/// P0-09 + P2 Regression: Real Barrier-synchronized dual-connection SQLite WAL concurrent CAS race!
#[test]
fn audit_p0_09_dual_connection_wal_cas_race() {
    let db_path = temp_wal_path("dual_cas");
    let old_prog = build_checkout_program(
        "v1",
        100,
        true,
        false,
        true,
        false,
        Some(safe_late_refund_handler(false)),
        None,
        vec![],
        BTreeSet::new(),
    );
    let v2a = build_checkout_program(
        "v2-a",
        100,
        true,
        false,
        true,
        true,
        Some(safe_late_refund_handler(false)),
        None,
        vec![],
        BTreeSet::new(),
    );
    let v2b = build_checkout_program(
        "v2-b",
        100,
        true,
        false,
        true,
        true,
        Some(safe_late_refund_handler(false)),
        None,
        vec![],
        BTreeSet::new(),
    );

    let (ticket1, ticket2) = {
        let mut conn1 = Ledger::open_file(&db_path).expect("conn1");
        conn1
            .create_instance_for_program("inst-race", &old_prog, 0)
            .expect("create");
        let rep1 = verify_takeover(
            &old_prog,
            &v2a,
            &[Val::Str("o1".to_string())],
            &mut conn1,
            "inst-race",
            None,
        );
        let mut conn2 = Ledger::open_file(&db_path).expect("conn2");
        let rep2 = verify_takeover(
            &old_prog,
            &v2b,
            &[Val::Str("o1".to_string())],
            &mut conn2,
            "inst-race",
            None,
        );
        (
            rep1.takeover_ticket.expect("ticket1"),
            rep2.takeover_ticket.expect("ticket2"),
        )
    };

    // Race BOTH connections simultaneously across a Barrier!
    let barrier = Arc::new(Barrier::new(2));
    let (r1, r2) = std::thread::scope(|s| {
        let b1 = Arc::clone(&barrier);
        let p1 = db_path.clone();
        let h1 = s.spawn(move || {
            let mut c = Ledger::open_file(&p1).expect("c1");
            b1.wait();
            c.try_upgrade_cas_authorized(&ticket1, 100).expect("cas1")
        });
        let b2 = Arc::clone(&barrier);
        let p2 = db_path.clone();
        let h2 = s.spawn(move || {
            let mut c = Ledger::open_file(&p2).expect("c2");
            b2.wait();
            c.try_upgrade_cas_authorized(&ticket2, 101).expect("cas2")
        });
        (h1.join().expect("j1"), h2.join().expect("j2"))
    });

    let upgraded_cnt = [&r1, &r2]
        .iter()
        .filter(|r| matches!(r, CasOutcome::Upgraded { new_epoch: 2, .. }))
        .count();
    let conflict_cnt = [&r1, &r2]
        .iter()
        .filter(|r| matches!(r, CasOutcome::Conflict { actual_epoch: 2, .. }))
        .count();
    assert_eq!(upgraded_cnt, 1, "exactly 1 concurrent CAS must win: {r1:?} vs {r2:?}");
    assert_eq!(conflict_cnt, 1, "the losing concurrent CAS must see Conflict: {r1:?} vs {r2:?}");
    cleanup_wal_files(&db_path);
}

/// P0-07, P0-08, P0-13 Regression: Ledger state machine rejects illegal Unknown->Settled,
/// rejects future epochs, prevents late Failed from overwriting ConfirmedCommitted/Settled,
/// escalates conflicting receipts on same attempt, and ensures injective canonical keys!
#[test]
fn audit_p0_07_08_13_ledger_state_machine_and_injective_keys() {
    // Injective canonical_key (no "::" delimiter collision!)
    let k1 = OperationId::new("i", "a::b", "c").canonical_key();
    let k2 = OperationId::new("i", "a", "b::c").canonical_key();
    assert_ne!(k1, k2);

    let mut ledger = Ledger::open_in_memory().expect("sqlite");
    ledger
        .create_instance("inst-sm", &ArtifactId("v1".to_string()), 0)
        .expect("inst");
    let op = OperationId::new("inst-sm", charge_eff().0, "k1");

    // Future epoch=99 MUST be rejected!
    let fut_err = ledger
        .record_initial_intent("inst-sm", 99, &op, &charge_eff(), 1, None, &Val::Int(1), None, None, 10)
        .expect_err("future epoch rejected");
    assert!(matches!(fut_err, LedgerError::FencingRejected { .. }));

    let (_, att1) = ledger
        .record_initial_intent("inst-sm", 1, &op, &charge_eff(), 1, None, &Val::Int(1), None, None, 10)
        .expect("init");
    ledger
        .transition_obligation("inst-sm", 1, &op, ObligationState::Unknown, &Val::Unit, 15)
        .expect("unknown");

    // Illegal direct Unknown -> Settled MUST be rejected!
    let ill = ledger
        .transition_obligation("inst-sm", 1, &op, ObligationState::Settled, &Val::Unit, 20)
        .expect_err("Unknown -> Settled forbidden");
    assert!(matches!(ill, LedgerError::InvalidTransition(_)));

    // Conflicting receipt on SAME attempt escalates to Reconciling + Conflict!
    assert_eq!(
        ledger
            .ingest_attempt_receipt("inst-sm", &att1, 1, true, &Val::Str("ok".to_string()), 25)
            .expect("ok"),
        ReceiptOutcome::Applied
    );
    assert_eq!(
        ledger
            .ingest_attempt_receipt("inst-sm", &att1, 1, false, &Val::Str("fail".to_string()), 26)
            .expect("conflict"),
        ReceiptOutcome::ConflictEscalatedToReconciling
    );
    let ob = &ledger.list_obligations("inst-sm").expect("list")[0];
    assert_eq!(ob.state, ObligationState::Reconciling);
    assert_eq!(ob.external_status, ExternalFactStatus::Conflict);

    // P0-7 Regression: Reconciling -> Settled WITHOUT reconciliation evidence MUST fail!
    let no_ev_err = ledger
        .transition_obligation("inst-sm", 1, &op, ObligationState::Settled, &Val::Unit, 29)
        .expect_err("Reconciling -> Settled without evidence forbidden");
    assert!(matches!(no_ev_err, LedgerError::InvalidTransition(_)));

    // Record real reconciliation evidence -> THEN Reconciling -> Settled succeeds!
    ledger
        .record_public_fact(
            "inst-sm",
            1,
            Some(&op),
            Some(&charge_eff()),
            PublicFactKind::PreFetchedEvidence,
            &Val::record([
                ("item_key", Val::Str("k1".to_string())),
                ("committed", Val::Bool(true)),
            ]),
            30,
        )
        .expect("reconcile evidence");
    ledger
        .transition_obligation("inst-sm", 1, &op, ObligationState::Settled, &Val::Unit, 31)
        .expect("settle after reconcile evidence");
    let retry_settled = ledger
        .record_retry_attempt("inst-sm", 1, &op, &Val::Int(1), None, 35)
        .expect_err("retry on settled forbidden");
    assert!(matches!(retry_settled, LedgerError::InvalidTransition(_)));

    // P0-7 Regression: Monotonic recorded_outcomes() NEVER lets late ReceiptFailed overwrite ReceiptCommitted,
    // retry forbids dedup_key change and post-TTL blind retry, and compensation forbids duplicate child!
    let op2 = OperationId::new("inst-sm", charge_eff().0, "k2");
    let (_, a2_1) = ledger
        .record_initial_intent(
            "inst-sm",
            1,
            &op2,
            &charge_eff(),
            1,
            None,
            &Val::Int(2),
            Some("dk-k2"),
            Some(1_000),
            100,
        )
        .expect("op2 init");
    // Changing dedup_key on retry -> rejected!
    assert!(matches!(
        ledger.record_retry_attempt("inst-sm", 1, &op2, &Val::Int(2), Some("dk-other"), 200),
        Err(LedgerError::InvalidTransition(_))
    ));
    // Blind retry after dedup_expires_ms (1_000) -> rejected!
    assert!(matches!(
        ledger.record_retry_attempt("inst-sm", 1, &op2, &Val::Int(2), Some("dk-k2"), 2_000),
        Err(LedgerError::InvalidTransition(_))
    ));
    // Pre-TTL retry with same dedup_key -> allowed!
    let (_, a2_2) = ledger
        .record_retry_attempt("inst-sm", 1, &op2, &Val::Int(2), Some("dk-k2"), 500)
        .expect("pre-ttl retry ok");
    ledger
        .ingest_attempt_receipt("inst-sm", &a2_2, 1, true, &Val::Str("win".to_string()), 510)
        .expect("a2_2 committed");
    ledger
        .ingest_attempt_receipt("inst-sm", &a2_1, 1, false, &Val::Str("late_fail".to_string()), 520)
        .expect("a2_1 late fail");
    let outcomes = ledger.recorded_outcomes("inst-sm").expect("outcomes");
    assert_eq!(
        outcomes.get(&op2.canonical_key()).map(|(et, _)| et),
        Some(&JournalEventType::ReceiptCommitted),
        "recorded_outcomes must be monotonic and never downgrade ConfirmedCommitted to ReceiptFailed"
    );

    // Duplicate compensation child on already-Compensating parent AND after Escalated MUST be rejected!
    let c1 = OperationId::new("inst-sm", refund_eff().0, "comp-1");
    let c2 = OperationId::new("inst-sm", refund_eff().0, "comp-2");
    ledger
        .spawn_compensation_child("inst-sm", 1, &op2, &c1, &refund_eff(), 1, &Val::Int(2), None, None, 600)
        .expect("first comp child ok");
    assert!(matches!(
        ledger.spawn_compensation_child("inst-sm", 1, &op2, &c2, &refund_eff(), 1, &Val::Int(2), None, None, 601),
        Err(LedgerError::InvalidTransition(_))
    ));
    ledger
        .transition_obligation(
            "inst-sm",
            1,
            &op2,
            ObligationState::Escalated {
                queue: "ops".to_string(),
            },
            &Val::Unit,
            602,
        )
        .expect("escalate");
    assert!(matches!(
        ledger.spawn_compensation_child("inst-sm", 1, &op2, &c2, &refund_eff(), 1, &Val::Int(2), None, None, 603),
        Err(LedgerError::InvalidTransition(_))
    ));
    // Unknown -> Escalated -> Settled without evidence MUST be rejected!
    assert!(matches!(
        ledger.transition_obligation("inst-sm", 1, &op2, ObligationState::Settled, &Val::Unit, 604),
        Err(LedgerError::InvalidTransition(_))
    ));
}

/// P0-12 Regression: Flow-sensitive `static_validate()` blocks ALL 4 Outcome bypass patterns
/// and forged `Val::OpRef` literals!
#[test]
fn audit_p0_12_static_validate_blocks_all_outcome_bypasses() {
    let make_prog = |body: CoreExpr| Program {
        artifact_id: ArtifactId("p12".to_string()),
        core_semantics_ver: 1,
        contracts: {
            let mut m = BTreeMap::new();
            m.insert(
                charge_eff(),
                EffectContract {
                    id: charge_eff(),
                    version: 1,
                    kind: EffectKind::ExternalWrite,
                    delivery: DeliveryPolicy::NoAutoRetry,
                    dedup: DedupGuarantee::None,
                    reconcile: None,
                    compensate: None,
                    payload_mode: PayloadMode::InlineJson,
                },
            );
            m
        },
        retained_queries: BTreeSet::new(),
        retained_evidence_keys: BTreeSet::new(),
        retains_aggregate_summary: true,
        pure_fns: BTreeMap::new(),
        workflow: WorkflowDef {
            name: "w".to_string(),
            params: vec![],
            body,
            on_late_event: None,
            on_unknown_recovery: None,
        },
        frozen_vow: FrozenVow {
            vow_id: "v0".to_string(),
            safety_templates: vec![],
            future_commitments: vec![],
        },
        fuel_limit: 100,
    };

    let perform_wrap = |next: CoreExpr| CoreExpr::Perform {
        site_id: SiteId("s".to_string()),
        effect: charge_eff(),
        business_key: PureExpr::Lit(Val::Str("k".to_string())),
        input: PureExpr::Lit(Val::Int(1)),
        bind: "out".to_string(),
        next: Box::new(next),
    };

    // Bypass 1: Perform(write) -> Return(Unit) (drops Outcome!)
    assert!(make_prog(perform_wrap(CoreExpr::Return(PureExpr::Lit(Val::Unit)))).static_validate().is_err());

    // Bypass 2: Match(out, [_ => Unit])
    assert!(
        make_prog(perform_wrap(CoreExpr::Match {
            scrutinee: PureExpr::Var("out".to_string()),
            arms: vec![MatchArm {
                pat: Pat::Wild,
                body: CoreExpr::Return(PureExpr::Lit(Val::Unit)),
            }],
        }))
        .static_validate()
        .is_err()
    );

    // Bypass 3: Wildcard BEFORE Committed/Failed/Unknown
    assert!(
        make_prog(perform_wrap(CoreExpr::Match {
            scrutinee: PureExpr::Var("out".to_string()),
            arms: vec![
                MatchArm {
                    pat: Pat::Wild,
                    body: CoreExpr::Return(PureExpr::Lit(Val::Unit)),
                },
                MatchArm {
                    pat: Pat::OutcomeCommitted("_".to_string()),
                    body: CoreExpr::Return(PureExpr::Lit(Val::Unit)),
                },
                MatchArm {
                    pat: Pat::OutcomeFailed("_".to_string()),
                    body: CoreExpr::Return(PureExpr::Lit(Val::Unit)),
                },
                MatchArm {
                    pat: Pat::OutcomeUnknown("_".to_string()),
                    body: CoreExpr::Return(PureExpr::Lit(Val::Unit)),
                },
            ],
        }))
        .static_validate()
        .is_err()
    );

    // Bypass 4: TryResult(MakeOk(out))
    assert!(
        make_prog(perform_wrap(CoreExpr::TryResult {
            expr: PureExpr::MakeOk(Box::new(PureExpr::Var("out".to_string()))),
            bind_ok: "x".to_string(),
            next: Box::new(CoreExpr::Return(PureExpr::Lit(Val::Unit))),
        }))
        .static_validate()
        .is_err()
    );

    // Bypass 5: Forged OpRef literal
    assert!(
        make_prog(CoreExpr::Return(PureExpr::Lit(Val::OpRef(Box::new(
            OperationId::new("i", "n", "k")
        )))))
        .static_validate()
        .is_err()
    );
}

/// P0-11 Negative test: Verify `check_fencing_oracle` ACTUALLY catches a stale-epoch external write!
#[test]
fn audit_p0_11_fencing_oracle_catches_stale_epoch_write() {
    let mut world = SimWorld::new(0);
    world.next_seq = 1;
    world.mark_fencing_barrier(2); // upgrade barrier at seq=1, min_epoch=2
    world.next_seq = 2;
    world.external_log.push(ExternalActionLog {
        seq: 2,
        timestamp_ms: 10,
        effect_id: charge_eff(),
        entity_key: "ord-z".to_string(),
        dedup_key: None,
        attempt_id: mneme::ir::AttemptId("att:z".to_string()),
        emitter_epoch: 1, // STALE epoch after barrier!
        payload: Val::Unit,
        deduplicated: false,
    });
    let rep = check_fencing_oracle(&world);
    assert!(!rep.passed);
    assert_eq!(rep.violations[0].code, "ZOMBIE_ACTION_AFTER_FENCING");
}

// =========================================================================
// Second-Audit P0/P1 Regressions (Codex M1+M2 Red-Team Findings)
// =========================================================================

/// Audit2 P0-1: Rejected verification NEVER mints a TakeoverTicket, AND chained upgrades (v1 -> v2(empty vow) -> v3)
/// preserve v1's cumulative frozen vow inside SQLite so v3 cannot silently drop v1's obligations!
#[test]
fn audit2_p0_01_ticket_unforgeable_and_chained_upgrade_preserves_cumulative_vow() {
    let res1 = scenario_1_missed_refund();
    assert!(matches!(res1.report.decision, RolloutDecision::Reject { .. }));
    assert!(
        res1.report.takeover_ticket.is_none(),
        "Reject verdict MUST NOT mint a TakeoverTicket"
    );

    // Chained upgrade: v1 has CancelAnyItem([A]), v2 has EMPTY frozen_vow (and keeps query),
    // v3 drops query -> v2 -> v3 MUST STILL enforce v1's CancelAnyItem([A])!
    let v1 = build_checkout_program(
        "chain-v1",
        100,
        true,
        false,
        true,
        false,
        Some(safe_late_refund_handler(false)),
        None,
        vec![FutureCommitment::CancelSpecificItems {
            allowed_keys: vec!["A".to_string()],
            charge_effect: charge_eff(),
            refund_effect: refund_eff(),
        }],
        ["A".to_string()].into_iter().collect(),
    );
    let mut v2 = build_checkout_program(
        "chain-v2-empty-vow",
        100,
        true,
        false,
        true,
        true,
        Some(safe_late_refund_handler(false)),
        None,
        vec![],
        ["A".to_string()].into_iter().collect(),
    );
    v2.frozen_vow = FrozenVow::empty();

    let mut v3_drop_query = build_checkout_program(
        "chain-v3-drops-query",
        100,
        true,
        false,
        false, // retires query!
        true,
        Some(safe_late_refund_handler(false)),
        None,
        vec![],
        BTreeSet::new(), // drops evidence slot!
    );
    v3_drop_query.frozen_vow = FrozenVow::empty();

    let mut ledger = Ledger::open_in_memory().expect("sqlite");
    ledger
        .create_instance_for_program("inst-chain", &v1, 0)
        .expect("create");
    let ctx = EpistemicContext {
        target_effect: charge_eff(),
        query_effect: query_eff(),
        item_keys: vec!["A".to_string()],
        exact_committed_count: None,
        ledger_item_facts: BTreeMap::new(),
        max_exact_worlds: 65_536,
    };

    // Upgrade v1 -> v2 (safe because v2 retains query)
    let r12 = verify_takeover(&v1, &v2, &[Val::Str("A".to_string())], &mut ledger, "inst-chain", Some(&ctx));
    assert_eq!(r12.decision, RolloutDecision::Upgrade);
    let ticket12 = r12.takeover_ticket.expect("ticket 1->2");
    assert!(matches!(
        ledger.try_upgrade_cas_authorized(&ticket12, 10).expect("cas 1->2"),
        CasOutcome::Upgraded { new_epoch: 2, .. }
    ));

    // Attempt v2 -> v3 WITHOUT passing epistemic_ctx: because v1's cumulative vow persisted in SQLite,
    // L4 MUST NOT be bypassed (with M7 auto-derivation, catches exact L4 Reject without even needing CLI flags!).
    let r23_no_ctx = verify_takeover(
        &v2,
        &v3_drop_query,
        &[Val::Str("A".to_string())],
        &mut ledger,
        "inst-chain",
        None,
    );
    assert!(
        matches!(
            r23_no_ctx.decision,
            RolloutDecision::Reject { .. } | RolloutDecision::Pin { .. }
        ),
        "cumulative vow from v1 must block v2->v3 bypass: {r23_no_ctx:?}"
    );
    assert!(r23_no_ctx.takeover_ticket.is_none());

    // Attempt v2 -> v3 WITH epistemic_ctx -> MUST REJECT (L4 epistemic loss on v1's commitment)!
    let r23 = verify_takeover(
        &v2,
        &v3_drop_query,
        &[Val::Str("A".to_string())],
        &mut ledger,
        "inst-chain",
        Some(&ctx),
    );
    assert!(
        matches!(r23.decision, RolloutDecision::Reject { .. }),
        "v3 dropping query must REJECT under v1's persisted cumulative vow: {r23:?}"
    );
    assert!(r23.takeover_ticket.is_none());
}

/// Audit2 P0-4: Dead `if false { Perform } else { Return }` rejected by L2, AND `TryResult` early-return
/// dropping an unhandled `Outcome` rejected by `static_validate()`!
#[test]
fn audit2_p0_04_dead_branch_l2_and_try_result_early_exit_rejected() {
    // 1. Dead branch in on_late_event
    let old_p = build_checkout_program(
        "old-p04b",
        100,
        true,
        false,
        true,
        false,
        Some(safe_late_refund_handler(false)),
        None,
        vec![],
        BTreeSet::new(),
    );
    let dead_late = LateEventHandler {
        event_param: "ev".to_string(),
        op_ref_param: "op_ref".to_string(),
        body: CoreExpr::If {
            cond: PureExpr::Lit(Val::Bool(false)),
            then_branch: Box::new(CoreExpr::ObligationOp {
                site_id: SiteId("dead_settle".to_string()),
                target_ref: PureExpr::Var("op_ref".to_string()),
                action: mneme::ir::ObligationAction::Settle,
                bind: "_s".to_string(),
                next: Box::new(CoreExpr::Return(PureExpr::Lit(Val::Unit))),
            }),
            else_branch: Box::new(CoreExpr::Return(PureExpr::Lit(Val::Unit))),
        },
    };
    let new_dead = build_checkout_program(
        "new-p04b-dead",
        100,
        true,
        false,
        true,
        false,
        Some(dead_late),
        None,
        vec![],
        BTreeSet::new(),
    );
    let mut ledger = Ledger::open_in_memory().expect("sqlite");
    ledger
        .create_instance_for_program("inst-dead", &old_p, 0)
        .expect("inst");
    let op = OperationId::new("inst-dead", charge_eff().0, "ord-dead");
    let inp = Val::record([
        ("order_id", Val::Str("ord-dead".to_string())),
        ("amount", Val::Int(100)),
        ("idemp_key", Val::Str("chg:ord-dead".to_string())),
    ]);
    ledger
        .record_initial_intent("inst-dead", 1, &op, &charge_eff(), 1, None, &inp, Some("chg:ord-dead"), Some(86_400_000), 10)
        .expect("intent");
    let rep = verify_takeover(&old_p, &new_dead, &[Val::Str("ord-dead".to_string())], &mut ledger, "inst-dead", None);
    assert!(
        rep.counterexample_trace
            .iter()
            .any(|s| s.contains("L2_NOOP_OR_MISSING_LATE_HANDLER")),
        "dead if-false handler must fail L2: {rep:?}"
    );

    // 2. Unrelated TryResult early-return while an Outcome variable is still unhandled!
    let mut prog_early = old_p;
    prog_early.workflow.body = CoreExpr::Perform {
        site_id: SiteId("s_w".to_string()),
        effect: charge_eff(),
        business_key: PureExpr::Lit(Val::Str("k".to_string())),
        input: PureExpr::Lit(Val::Int(1)),
        bind: "out".to_string(),
        next: Box::new(CoreExpr::TryResult {
            expr: PureExpr::MakeErr(Box::new(PureExpr::Lit(Val::Str("unrelated_err".to_string())))),
            bind_ok: "_ok".to_string(),
            next: Box::new(CoreExpr::Match {
                scrutinee: PureExpr::Var("out".to_string()),
                arms: vec![
                    MatchArm {
                        pat: Pat::OutcomeCommitted("_".to_string()),
                        body: CoreExpr::Return(PureExpr::Lit(Val::Unit)),
                    },
                    MatchArm {
                        pat: Pat::OutcomeFailed("_".to_string()),
                        body: CoreExpr::Return(PureExpr::Lit(Val::Unit)),
                    },
                    MatchArm {
                        pat: Pat::OutcomeUnknown("_".to_string()),
                        body: CoreExpr::Return(PureExpr::Lit(Val::Unit)),
                    },
                ],
            }),
        }),
    };
    assert!(
        prog_early.static_validate().is_err(),
        "TryResult early exit while Outcome is unhandled MUST fail static_validate"
    );
}

/// Audit2 P0-5: Downgrading charge dedup to `DedupGuarantee::None` while enabling `AutoRetry` MUST be caught by L3!
#[test]
fn audit2_p0_05_dedup_none_with_autoretry_caught_by_l3() {
    let old_p = build_checkout_program(
        "old-dnone",
        100,
        true,
        false,
        true,
        false,
        Some(safe_late_refund_handler(false)),
        None,
        vec![],
        BTreeSet::new(),
    );
    let mut new_p = build_checkout_program(
        "new-dnone-autoretry",
        100,
        true,
        true, // AutoRetry!
        true,
        false,
        Some(safe_late_refund_handler(false)),
        None,
        vec![],
        BTreeSet::new(),
    );
    new_p
        .contracts
        .get_mut(&charge_eff())
        .expect("charge contract")
        .dedup = DedupGuarantee::None;

    let mut ledger = Ledger::open_in_memory().expect("sqlite");
    ledger
        .create_instance_for_program("inst-dn", &old_p, 0)
        .expect("inst");
    let op = OperationId::new("inst-dn", charge_eff().0, "ord-dn");
    let inp = Val::record([
        ("order_id", Val::Str("ord-dn".to_string())),
        ("amount", Val::Int(100)),
        ("idemp_key", Val::Str("chg:ord-dn".to_string())),
    ]);
    ledger
        .record_initial_intent("inst-dn", 1, &op, &charge_eff(), 1, None, &inp, Some("chg:ord-dn"), Some(86_400_000), 10)
        .expect("intent");
    let rep = verify_takeover(&old_p, &new_p, &[Val::Str("ord-dn".to_string())], &mut ledger, "inst-dn", None);
    assert!(
        matches!(rep.decision, RolloutDecision::Reject { .. }),
        "DedupGuarantee::None + AutoRetry must be REJECTED by L3: {rep:?}"
    );
}

/// Audit2 P0-6: Forged shrunk `item_keys` ([A] when ledger has [A, B]) rejected by L4;
/// AggregateOnly dropped produces a real TwoWorldWitness!
#[test]
fn audit2_p0_06_l4_hidden_ledger_obligation_and_aggregate_only_witness() {
    let old_p = build_checkout_program(
        "old-hide",
        100,
        true,
        false,
        true,
        false,
        Some(safe_late_refund_handler(false)),
        None,
        vec![FutureCommitment::CancelSpecificItems {
            allowed_keys: vec!["A".to_string()],
            charge_effect: charge_eff(),
            refund_effect: refund_eff(),
        }],
        ["A".to_string(), "B".to_string()].into_iter().collect(),
    );
    let new_p = build_checkout_program(
        "new-hide",
        100,
        true,
        false,
        false,
        false,
        Some(safe_late_refund_handler(false)),
        None,
        vec![],
        BTreeSet::new(),
    );
    let mut ledger = Ledger::open_in_memory().expect("sqlite");
    ledger
        .create_instance_for_program("inst-hide", &old_p, 0)
        .expect("inst");
    let op_a = OperationId::new("inst-hide", charge_eff().0, "A");
    let op_b = OperationId::new("inst-hide", charge_eff().0, "B");
    let _ = ledger.record_initial_intent("inst-hide", 1, &op_a, &charge_eff(), 1, None, &Val::Int(1), Some("a"), None, 10);
    let _ = ledger.record_initial_intent("inst-hide", 1, &op_b, &charge_eff(), 1, None, &Val::Int(2), Some("b"), None, 11);

    // Caller tries to shrink domain to ["A"] only with count=1!
    let forged_ctx = EpistemicContext {
        target_effect: charge_eff(),
        query_effect: query_eff(),
        item_keys: vec!["A".to_string()],
        exact_committed_count: Some(1),
        ledger_item_facts: BTreeMap::new(),
        max_exact_worlds: 65_536,
    };
    let rep = verify_takeover(&old_p, &new_p, &[Val::Str("A".to_string())], &mut ledger, "inst-hide", Some(&forged_ctx));
    assert!(
        rep.counterexample_trace
            .iter()
            .any(|s| s.contains("L4_HIDDEN_LEDGER_OBLIGATION")),
        "hiding ledger obligation B must fail L4: {rep:?}"
    );

    // AggregateOnly dropped (retains_aggregate_summary = false & query retired) -> MUST produce TwoWorldWitness!
    let old_agg = build_checkout_program(
        "old-agg",
        100,
        true,
        false,
        true,
        false,
        Some(safe_late_refund_handler(false)),
        None,
        vec![FutureCommitment::AggregateOnly {
            charge_effect: charge_eff(),
        }],
        BTreeSet::new(),
    );
    let mut new_agg_lost = build_checkout_program(
        "new-agg-lost",
        100,
        true,
        false,
        false,
        false,
        Some(safe_late_refund_handler(false)),
        None,
        vec![],
        BTreeSet::new(),
    );
    new_agg_lost.retains_aggregate_summary = false;

    let mut ledger_agg = Ledger::open_in_memory().expect("sqlite");
    ledger_agg
        .create_instance_for_program("inst-agg", &old_agg, 0)
        .expect("inst");
    let ctx_agg = EpistemicContext {
        target_effect: charge_eff(),
        query_effect: query_eff(),
        item_keys: vec!["A".to_string(), "B".to_string()],
        exact_committed_count: None,
        ledger_item_facts: BTreeMap::new(),
        max_exact_worlds: 65_536,
    };
    let rep_agg = verify_takeover(
        &old_agg,
        &new_agg_lost,
        &[Val::Str("A".to_string())],
        &mut ledger_agg,
        "inst-agg",
        Some(&ctx_agg),
    );
    assert!(matches!(rep_agg.decision, RolloutDecision::Reject { .. }));
    assert!(
        rep_agg.epistemic_witness.is_some(),
        "dropping AggregateOnly observability must emit a concrete TwoWorldWitness"
    );

    // Audit3 P0-6: Caller injecting UNPERSISTED aggregate count (0) or UNPERSISTED fact (A=true) MUST be rejected!
    let mut forged_facts = BTreeMap::new();
    forged_facts.insert("A".to_string(), true);
    let ctx_forged_agg = EpistemicContext {
        target_effect: charge_eff(),
        query_effect: query_eff(),
        item_keys: vec!["A".to_string(), "B".to_string()],
        exact_committed_count: Some(0), // NOT persisted in ledger_agg!
        ledger_item_facts: BTreeMap::new(),
        max_exact_worlds: 65_536,
    };
    let rep_fagg = verify_takeover(&old_agg, &new_agg_lost, &[Val::Str("A".to_string())], &mut ledger_agg, "inst-agg", Some(&ctx_forged_agg));
    assert!(
        rep_fagg.counterexample_trace.iter().any(|s| s.contains("L4_UNPERSISTED_OR_MISMATCHED_AGGREGATE")),
        "unpersisted caller aggregate count must be rejected: {rep_fagg:?}"
    );
    let ctx_forged_fact = EpistemicContext {
        target_effect: charge_eff(),
        query_effect: query_eff(),
        item_keys: vec!["A".to_string(), "B".to_string()],
        exact_committed_count: None,
        ledger_item_facts: forged_facts, // NOT persisted in ledger_agg!
        max_exact_worlds: 65_536,
    };
    let rep_ffact = verify_takeover(&old_agg, &new_agg_lost, &[Val::Str("A".to_string())], &mut ledger_agg, "inst-agg", Some(&ctx_forged_fact));
    assert!(
        rep_ffact.counterexample_trace.iter().any(|s| s.contains("L4_UNPERSISTED_ITEM_FACT")),
        "unpersisted caller item fact must be rejected: {rep_ffact:?}"
    );
}

/// Audit3 P0-1 & P0-4: Cross-ledger ticket replay MUST fail `TICKET_LEDGER_MISMATCH`,
/// AND `let x = false; if x { Settle }` / `TryResult(Err) -> Settle` MUST fail L2!
#[test]
fn audit3_cross_ledger_ticket_rejected_and_const_folded_l2_rejected() {
    let v1 = build_checkout_program(
        "cl-v1",
        100,
        true,
        false,
        true,
        false,
        Some(safe_late_refund_handler(false)),
        None,
        vec![],
        BTreeSet::new(),
    );
    let v2 = build_checkout_program(
        "cl-v2",
        100,
        true,
        false,
        true,
        true,
        Some(safe_late_refund_handler(false)),
        None,
        vec![],
        BTreeSet::new(),
    );
    let mut ledger_a = Ledger::open_in_memory().expect("a");
    let mut ledger_b = Ledger::open_in_memory().expect("b");
    ledger_a.create_instance_for_program("inst-x", &v1, 0).expect("a");
    ledger_b.create_instance_for_program("inst-x", &v1, 0).expect("b");

    let rep_a = verify_takeover(&v1, &v2, &[Val::Str("o".to_string())], &mut ledger_a, "inst-x", None);
    let ticket_a = rep_a.takeover_ticket.expect("ticket on ledger_a");
    // Applying ledger_a's ticket on ledger_b MUST fail SnapshotConflict (TICKET_LEDGER_MISMATCH)!
    assert!(matches!(
        ledger_b.try_upgrade_cas_authorized(&ticket_a, 10),
        Err(LedgerError::SnapshotConflict(_))
    ));

    // Constant-folded dead `let x = false; if x { Settle } else { Return }` & `TryResult(Err) -> Settle`
    let let_dead = CoreExpr::Let {
        name: "x".to_string(),
        expr: PureExpr::Lit(Val::Bool(false)),
        next: Box::new(CoreExpr::If {
            cond: PureExpr::Var("x".to_string()),
            then_branch: Box::new(CoreExpr::ObligationOp {
                site_id: SiteId("s".to_string()),
                target_ref: PureExpr::Var("op_ref".to_string()),
                action: mneme::ir::ObligationAction::Settle,
                bind: "_".to_string(),
                next: Box::new(CoreExpr::Return(PureExpr::Lit(Val::Unit))),
            }),
            else_branch: Box::new(CoreExpr::Return(PureExpr::Lit(Val::Unit))),
        }),
    };
    assert!(!let_dead.has_reachable_actionable_disposition());

    let try_err_dead = CoreExpr::TryResult {
        expr: PureExpr::MakeErr(Box::new(PureExpr::Lit(Val::Str("boom".to_string())))),
        bind_ok: "_ok".to_string(),
        next: Box::new(CoreExpr::ObligationOp {
            site_id: SiteId("s".to_string()),
            target_ref: PureExpr::Var("op_ref".to_string()),
            action: mneme::ir::ObligationAction::Settle,
            bind: "_".to_string(),
            next: Box::new(CoreExpr::Return(PureExpr::Lit(Val::Unit))),
        }),
    };
    assert!(!try_err_dead.has_reachable_actionable_disposition());
}
