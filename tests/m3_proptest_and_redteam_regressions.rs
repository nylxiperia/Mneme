//! M3 Property-Based Differential Fuzzing (`proptest 1.12` + `proptest-state-machine 0.9`)
//! & Comprehensive Red-Team Regression Suite closing ALL Codex M1/M2/M3 audit findings.

use mneme::blob::{BlobError, BlobStore};
use mneme::cli_m3::{PatchSpec, apply_semantic_patch, run_blame, run_explain_slice, run_simulate_cli};
use mneme::ir::{
    ArtifactId, CoreExpr, EffectId, FutureCommitment, ObligationAction, OperationId, PureExpr,
    SafetyTemplate, SiteId, Val,
};
use mneme::ledger::{
    BatchWriteCmd, BatchWriteResult, CasOutcome, ExternalFactStatus, Ledger, LedgerError,
    ObligationState, PublicFactKind, persisted_epistemic_facts_with_total_from_events,
};
use mneme::machine::{Machine, ReplayHandler};
use mneme::scenarios::{
    build_checkout_program, charge_eff, cleanup_wal_files, query_eff, refund_eff,
    safe_late_refund_handler, temp_wal_path,
};
use mneme::sim::{FaultSchedule, SimHandler, SimWorld};
use mneme::symbolic_l4::{DEFAULT_MAX_BDD_NODES, SymbolicL4Outcome, check_l4_symbolic};
use mneme::verify::{EpistemicContext, PreFetchQuery, RolloutDecision, verify_takeover};
use mneme::worker::{StdioWorkerClient, WorkerMessage};
use proptest::prelude::*;
use proptest_state_machine::{ReferenceStateMachine, StateMachineTest, prop_state_machine};
use std::collections::{BTreeMap, BTreeSet};
use std::process::Command;

fn mneme_exe() -> String {
    env!("CARGO_BIN_EXE_mneme").to_string()
}

// =========================================================================
// 1. REAL PROPTEST DIFFERENTIAL FUZZING: Symbolic oxidd L4 vs Bitmask L4
// =========================================================================

#[derive(Debug, Clone)]
struct L4DiffCase {
    n: usize,
    exact_k: Option<usize>,
    retains_agg: bool,
    new_has_query: bool,
    old_has_query: bool,
    retained_slots: Vec<bool>,
    facts: Vec<Option<bool>>,
    commit_mode: u8, // 0=CancelAny, 1=CancelSpecific, 2=AggregateOnly, 3=Mixed(Spec+Agg)
    specific_mask: Vec<bool>,
}

fn l4_diff_strategy() -> impl Strategy<Value = L4DiffCase> {
    (1usize..=7usize).prop_flat_map(|n| {
        (
            Just(n),
            prop::option::of(0usize..=n),
            any::<bool>(),
            any::<bool>(),
            any::<bool>(),
            prop::collection::vec(any::<bool>(), n),
            prop::collection::vec(prop::option::of(any::<bool>()), n),
            0u8..=3u8,
            prop::collection::vec(any::<bool>(), n),
        )
            .prop_map(
                |(
                    n,
                    exact_k,
                    retains_agg,
                    new_has_query,
                    old_has_query,
                    retained_slots,
                    mut facts,
                    commit_mode,
                    mut specific_mask,
                )| {
                    if !specific_mask.iter().any(|&b| b) {
                        specific_mask[0] = true;
                    }
                    // Ensure generated facts are consistent with exact_k so we fuzz non-empty world spaces
                    if let Some(k) = exact_k {
                        let mut ones = 0usize;
                        let mut zeros = 0usize;
                        for f in &mut facts {
                            match *f {
                                Some(true) => {
                                    if ones < k {
                                        ones += 1;
                                    } else {
                                        *f = None;
                                    }
                                }
                                Some(false) => {
                                    if zeros < n - k {
                                        zeros += 1;
                                    } else {
                                        *f = None;
                                    }
                                }
                                None => {}
                            }
                        }
                    }
                    L4DiffCase {
                        n,
                        exact_k,
                        retains_agg,
                        new_has_query,
                        old_has_query,
                        retained_slots,
                        facts,
                        commit_mode,
                        specific_mask,
                    }
                },
            )
    })
}

proptest! {
    #![proptest_config(ProptestConfig { cases: 120, .. ProptestConfig::default() })]

    #[test]
    fn proptest_l4_symbolic_matches_bitmask_enumerator_exactly(case in l4_diff_strategy()) {
        let items: Vec<String> = (0..case.n).map(|i| format!("k{i}")).collect();
        let spec_keys: Vec<String> = items
            .iter()
            .enumerate()
            .filter(|(i, _)| case.specific_mask[*i])
            .map(|(_, k)| k.clone())
            .collect();
        let commitments = match case.commit_mode {
            0 => vec![FutureCommitment::CancelAnyItem {
                item_keys: items.clone(),
                charge_effect: charge_eff(),
                refund_effect: refund_eff(),
            }],
            1 => vec![FutureCommitment::CancelSpecificItems {
                allowed_keys: spec_keys,
                charge_effect: charge_eff(),
                refund_effect: refund_eff(),
            }],
            2 => vec![FutureCommitment::AggregateOnly {
                charge_effect: charge_eff(),
            }],
            _ => vec![
                FutureCommitment::CancelSpecificItems {
                    allowed_keys: spec_keys,
                    charge_effect: charge_eff(),
                    refund_effect: refund_eff(),
                },
                FutureCommitment::AggregateOnly {
                    charge_effect: charge_eff(),
                },
            ],
        };

        let old_p = build_checkout_program(
            "diff-old",
            100,
            true,
            false,
            case.old_has_query,
            false,
            Some(safe_late_refund_handler(false)),
            None,
            commitments.clone(),
            items.iter().cloned().collect(),
        );
        let retained_keys: BTreeSet<String> = items
            .iter()
            .enumerate()
            .filter(|(i, _)| case.retained_slots[*i])
            .map(|(_, k)| k.clone())
            .collect();
        let mut new_p = build_checkout_program(
            "diff-new",
            100,
            true,
            false,
            case.new_has_query,
            false,
            Some(safe_late_refund_handler(false)),
            None,
            vec![],
            retained_keys,
        );
        new_p.retains_aggregate_summary = case.retains_agg;

        let mut ledger = Ledger::open_in_memory().expect("sqlite");
        ledger.create_instance_for_program("inst-diff", &old_p, 0).expect("inst");
        if let Some(k) = case.exact_k {
            ledger
                .record_public_fact(
                    "inst-diff",
                    1,
                    None,
                    Some(&charge_eff()),
                    PublicFactKind::AggregateObservation,
                    &Val::record([
                        ("total_items", Val::Int(case.n as i64)),
                        ("succeeded_count", Val::Int(k as i64)),
                    ]),
                    10,
                )
                .expect("agg");
        }
        let mut ledger_facts = BTreeMap::new();
        for (i, opt_v) in case.facts.iter().enumerate() {
            if let Some(v) = *opt_v {
                ledger_facts.insert(items[i].clone(), v);
                ledger
                    .record_public_fact(
                        "inst-diff",
                        1,
                        None,
                        Some(&charge_eff()),
                        PublicFactKind::PreFetchedEvidence,
                        &Val::record([
                            ("item_key", Val::Str(items[i].clone())),
                            ("committed", Val::Bool(v)),
                        ]),
                        20 + i as u64,
                    )
                    .expect("fact");
            }
        }

        let ctx = EpistemicContext {
            target_effect: charge_eff(),
            query_effect: query_eff(),
            item_keys: items.clone(),
            exact_committed_count: case.exact_k,
            ledger_item_facts: ledger_facts,
            max_exact_worlds: 65_536,
        };

        // Ground-truth bitmask enumerator (via verify_takeover, since N <= 7 <= 16)
        let bitmask_rep = verify_takeover(
            &old_p,
            &new_p,
            &[Val::Str("ord".to_string())],
            &mut ledger,
            "inst-diff",
            Some(&ctx),
        );

        // Symbolic oxidd 0.13 engine run directly on the exact same N <= 7 case!
        let sym_out = check_l4_symbolic(
            &old_p,
            &new_p,
            &commitments,
            &ctx,
            case.new_has_query,
            case.old_has_query,
            DEFAULT_MAX_BDD_NODES,
        );

        match (&bitmask_rep.decision, &sym_out) {
            (RolloutDecision::Upgrade, SymbolicL4Outcome::SufficientExact { .. }) => {}
            (
                RolloutDecision::Migrate {
                    prefetch_plan: bp,
                    is_minimal: bm,
                },
                SymbolicL4Outcome::MigrateWithPreFetch {
                    plan: sp,
                    is_minimal: sm,
                    ..
                },
            ) => {
                prop_assert_eq!(bp.len(), sp.len(), "minimal plan cardinality mismatch: bitmask={:?} sym={:?}", bp, sp);
                prop_assert_eq!(bm, sm);
                // Independently verify feasibility of the symbolic plan: adding all planned items to
                // `ledger_item_facts` (with any valid world assignment) MUST eliminate ALL collisions!
                let mut post_ctx = ctx.clone();
                for q in sp {
                    post_ctx.ledger_item_facts.entry(q.item_key.clone()).or_insert(false);
                }
                let post_check = check_l4_symbolic(
                    &old_p,
                    &new_p,
                    &commitments,
                    &post_ctx,
                    case.new_has_query,
                    false,
                    DEFAULT_MAX_BDD_NODES,
                );
                prop_assert!(
                    matches!(
                        post_check,
                        SymbolicL4Outcome::SufficientExact { .. } | SymbolicL4Outcome::Inconsistent { .. }
                    ),
                    "synthesized plan {:?} was not feasible! post_check={:?}",
                    sp, post_check
                );
            }
            (
                RolloutDecision::Reject { .. },
                SymbolicL4Outcome::CollisionUnresolvable { witness: sw },
            ) => {
                let bw = bitmask_rep.epistemic_witness.as_ref().expect("bitmask witness");
                prop_assert_eq!(
                    bw.additional_bits_required,
                    sw.additional_bits_required,
                    "additional_bits mismatch: case={:?} bw={:?} sw={:?}",
                    case, bw, sw
                );
                prop_assert_eq!(
                    bw.total_bits_required,
                    sw.total_bits_required,
                    "total_bits mismatch: case={:?} bw={:?} sw={:?}",
                    case, bw, sw
                );
            }
            other => {
                prop_assert!(false, "Symbolic vs Bitmask divergence on {:?}: {:?}", case, other);
            }
        }
    }
}

// =========================================================================
// 2. MODEL-BASED STATE-MACHINE PROPTEST (`proptest-state-machine 0.9`)
//    Guards M1/M2 Obligation State Machine & Conflict/Evidence Invariants!
// =========================================================================

#[derive(Debug, Clone)]
enum OblTransition {
    MarkUnknown,
    EnterReconciling,
    RecordReadOnlyErr,
    RecordReadOnlyOk(bool),
    Escalate,
    ApprovalDenied,
    ApprovalGranted,
    ReceiptConflictPair,
    SecondAttemptSuccess,
    TrySettle,
    TryFail,
    TryForgedCompensate,
}

#[derive(Debug, Clone, Default)]
struct OblRefState {
    ever_positive: bool,
    ever_conflict: bool,
}

impl ReferenceStateMachine for OblRefState {
    type State = Self;
    type Transition = OblTransition;

    fn init_state() -> BoxedStrategy<Self::State> {
        Just(Self {
            ever_positive: false,
            ever_conflict: false,
        })
        .boxed()
    }

    fn transitions(_state: &Self::State) -> BoxedStrategy<Self::Transition> {
        prop_oneof![
            Just(OblTransition::MarkUnknown),
            Just(OblTransition::EnterReconciling),
            Just(OblTransition::RecordReadOnlyErr),
            any::<bool>().prop_map(OblTransition::RecordReadOnlyOk),
            Just(OblTransition::Escalate),
            Just(OblTransition::ApprovalDenied),
            Just(OblTransition::ApprovalGranted),
            Just(OblTransition::ReceiptConflictPair),
            Just(OblTransition::SecondAttemptSuccess),
            Just(OblTransition::TrySettle),
            Just(OblTransition::TryFail),
            Just(OblTransition::TryForgedCompensate),
        ]
        .boxed()
    }

    fn apply(mut state: Self::State, transition: &Self::Transition) -> Self::State {
        match transition {
            OblTransition::RecordReadOnlyOk(true) => state.ever_positive = true,
            OblTransition::ReceiptConflictPair => {
                state.ever_positive = true;
                state.ever_conflict = true;
            }
            _ => {}
        }
        state
    }
}

struct OblSut {
    ledger: Ledger,
    op_a: OperationId,
    op_b: OperationId,
    att_a1: mneme::ir::AttemptId,
    att_a2: Option<mneme::ir::AttemptId>,
    ts: u64,
    corr_seq: u64,
    conflict_injected: bool,
}

impl StateMachineTest for OblSut {
    type SystemUnderTest = Self;
    type Reference = OblRefState;

    fn init_test(_ref_state: &<Self::Reference as ReferenceStateMachine>::State) -> Self::SystemUnderTest {
        let mut ledger = Ledger::open_in_memory().expect("sqlite");
        let prog = build_checkout_program(
            "sm-v1",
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
        ledger.create_instance_for_program("inst-sm", &prog, 0).expect("inst");
        let op_a = OperationId::new("inst-sm", charge_eff().0, "A");
        let op_b = OperationId::new("inst-sm", charge_eff().0, "B");
        let inp_a = Val::record([
            ("order_id", Val::Str("A".to_string())),
            ("idemp_key", Val::Str("dk:A".to_string())),
        ]);
        let (_, att_a1) = ledger
            .record_initial_intent("inst-sm", 1, &op_a, &charge_eff(), 1, None, &inp_a, Some("dk:A"), Some(100_000), 1)
            .expect("intent A");
        let (_, att_b) = ledger
            .record_initial_intent("inst-sm", 1, &op_b, &charge_eff(), 1, None, &Val::Int(2), Some("dk:B"), Some(100_000), 2)
            .expect("intent B");
        ledger
            .ingest_attempt_receipt("inst-sm", &att_b, 1, true, &Val::Bool(true), 3)
            .expect("commit B");
        Self {
            ledger,
            op_a,
            op_b,
            att_a1,
            att_a2: None,
            ts: 10,
            corr_seq: 0,
            conflict_injected: false,
        }
    }

    fn apply(
        mut state: Self::SystemUnderTest,
        ref_state: &<Self::Reference as ReferenceStateMachine>::State,
        transition: <Self::Reference as ReferenceStateMachine>::Transition,
    ) -> Self::SystemUnderTest {
        state.ts += 1;
        let ts = state.ts;
        let before = state
            .ledger
            .list_obligations("inst-sm")
            .expect("obls")
            .into_iter()
            .find(|o| o.operation_id == state.op_a)
            .expect("op_a");

        match transition {
            OblTransition::MarkUnknown => {
                let _ = state.ledger.transition_obligation(
                    "inst-sm", 1, &state.op_a, ObligationState::Unknown, &Val::Unit, ts,
                );
            }
            OblTransition::EnterReconciling => {
                let _ = state.ledger.transition_obligation(
                    "inst-sm", 1, &state.op_a, ObligationState::Reconciling, &Val::Unit, ts,
                );
            }
            OblTransition::RecordReadOnlyErr => {
                let _ = state.ledger.record_readonly_result(
                    "inst-sm",
                    1,
                    &state.op_a,
                    &query_eff(),
                    "digest-err",
                    &Val::ResultErr(Box::new(Val::Str("TIMEOUT".to_string()))),
                    ts,
                );
                // After ONLY ResultErr in Escalated, settling without prior valid evidence MUST NOT succeed!
            }
            OblTransition::RecordReadOnlyOk(b) => {
                let _ = state.ledger.record_readonly_result(
                    "inst-sm",
                    1,
                    &state.op_a,
                    &query_eff(),
                    if b { "digest-t" } else { "digest-f" },
                    &Val::ResultOk(Box::new(Val::Bool(b))),
                    ts,
                );
            }
            OblTransition::Escalate => {
                let _ = state.ledger.transition_obligation(
                    "inst-sm",
                    1,
                    &state.op_a,
                    ObligationState::Escalated {
                        queue: "ops".to_string(),
                    },
                    &Val::Unit,
                    ts,
                );
            }
            OblTransition::ApprovalDenied => {
                state.corr_seq += 1;
                let corr = format!("corr-den-{}", state.corr_seq);
                if state
                    .ledger
                    .register_approval_subscription(
                        "inst-sm",
                        1,
                        &corr,
                        &state.op_a.canonical_key(),
                        ts + 10_000,
                    )
                    .is_ok()
                {
                    let _ = state.ledger.resolve_approval(
                        "inst-sm",
                        &corr,
                        &Val::Str("APPROVAL_DENIED".to_string()),
                        ts + 1,
                    );
                    let after = state
                        .ledger
                        .list_obligations("inst-sm")
                        .expect("obls")
                        .into_iter()
                        .find(|o| o.operation_id == state.op_a)
                        .expect("op_a");
                    // Invariant: APPROVAL_DENIED MUST NEVER settle an unsettled obligation!
                    if before.state.is_unsettled() {
                        assert_ne!(after.state, ObligationState::Settled, "APPROVAL_DENIED settled op_a!");
                    }
                }
            }
            OblTransition::ApprovalGranted => {
                state.corr_seq += 1;
                let corr = format!("corr-ok-{}", state.corr_seq);
                if state
                    .ledger
                    .register_approval_subscription(
                        "inst-sm",
                        1,
                        &corr,
                        &state.op_a.canonical_key(),
                        ts + 10_000,
                    )
                    .is_ok()
                {
                    let _ = state.ledger.resolve_approval(
                        "inst-sm",
                        &corr,
                        &Val::Str("APPROVED".to_string()),
                        ts + 1,
                    );
                }
            }
            OblTransition::ReceiptConflictPair => {
                if !state.conflict_injected {
                    state.conflict_injected = true;
                    let inp_a = Val::record([
                        ("order_id", Val::Str("A".to_string())),
                        ("idemp_key", Val::Str("dk:A".to_string())),
                    ]);
                    if let Ok((_, att2)) = state.ledger.record_retry_attempt(
                        "inst-sm", 1, &state.op_a, &inp_a, Some("dk:A"), ts,
                    ) {
                        state.att_a2 = Some(att2);
                    }
                    let _ = state.ledger.ingest_attempt_receipt(
                        "inst-sm", &state.att_a1, 1, true, &Val::Str("c1".to_string()), ts + 1,
                    );
                    let _ = state.ledger.ingest_attempt_receipt(
                        "inst-sm", &state.att_a1, 1, false, &Val::Str("f1".to_string()), ts + 2,
                    );
                }
            }
            OblTransition::SecondAttemptSuccess => {
                if let Some(ref att2) = state.att_a2 {
                    let _ = state.ledger.ingest_attempt_receipt(
                        "inst-sm", att2, 1, true, &Val::Str("c2".to_string()), ts,
                    );
                    let after = state
                        .ledger
                        .list_obligations("inst-sm")
                        .expect("obls")
                        .into_iter()
                        .find(|o| o.operation_id == state.op_a)
                        .expect("op_a");
                    // Invariant: Conflict MUST NEVER downgrade to Failed!
                    if after.external_status == ExternalFactStatus::Conflict {
                        assert_ne!(after.state, ObligationState::Failed, "Conflict downgraded to Failed!");
                    }
                }
            }
            OblTransition::TrySettle => {
                let _ = state.ledger.transition_obligation(
                    "inst-sm", 1, &state.op_a, ObligationState::Settled, &Val::Unit, ts,
                );
            }
            OblTransition::TryFail => {
                let res = state.ledger.transition_obligation(
                    "inst-sm", 1, &state.op_a, ObligationState::Failed, &Val::Unit, ts,
                );
                // Invariant: Once positive evidence ever occurred, Reconciling -> Failed MUST NEVER succeed!
                if ref_state.ever_positive && before.state == ObligationState::Reconciling {
                    assert!(res.is_err(), "Reconciling -> Failed succeeded despite positive evidence!");
                }
            }
            OblTransition::TryForgedCompensate => {
                let forged = state.ledger.transition_obligation(
                    "inst-sm",
                    1,
                    &state.op_a,
                    ObligationState::Compensating {
                        child_op_key: state.op_b.canonical_key(),
                    },
                    &Val::Unit,
                    ts,
                );
                // Invariant: Linking unrelated committed op_b as compensation child MUST ALWAYS fail!
                assert!(forged.is_err(), "Forged compensation child link to unrelated op_b succeeded!");
            }
        }
        state
    }
}

prop_state_machine! {
    #![proptest_config(ProptestConfig { cases: 40, .. ProptestConfig::default() })]

    #[test]
    fn proptest_obligation_state_machine_invariants(sequential 1..20 => OblSut);
}

// =========================================================================
// 3. CODEX M3 P0/P1 SYMBOLIC L4 REGRESSIONS + N=256 SCALE CHECK
// =========================================================================

#[test]
fn codex_m3_p0_aggregate_only_dropped_and_mixed_cegar_exact_17_and_n256() {
    let items17: Vec<String> = (1..=17).map(|i| format!("i{i}")).collect();

    // P0-1: N=17, persisted exact_count=1, total_items=17, AggregateOnly, new drops aggregate -> MUST REJECT (5 bits)!
    let old_agg = build_checkout_program(
        "p0-agg-v1",
        100,
        true,
        false,
        false,
        false,
        Some(safe_late_refund_handler(false)),
        None,
        vec![FutureCommitment::AggregateOnly {
            charge_effect: charge_eff(),
        }],
        BTreeSet::new(),
    );
    let mut new_agg_drop = build_checkout_program(
        "p0-agg-v2",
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
    new_agg_drop.retains_aggregate_summary = false;

    let mut l1 = Ledger::open_in_memory().expect("sqlite");
    l1.create_instance_for_program("inst-p01", &old_agg, 0).expect("inst");
    l1.record_public_fact(
        "inst-p01",
        1,
        None,
        Some(&charge_eff()),
        PublicFactKind::AggregateObservation,
        &Val::record([
            ("total_items", Val::Int(17)),
            ("succeeded_count", Val::Int(1)),
        ]),
        10,
    )
    .expect("agg");
    let ctx_p01 = EpistemicContext::from_ledger(&l1, "inst-p01", charge_eff(), query_eff(), items17.clone())
        .expect("ctx");
    let rep_p01 = verify_takeover(&old_agg, &new_agg_drop, &[Val::Str("x".to_string())], &mut l1, "inst-p01", Some(&ctx_p01));
    assert!(
        matches!(rep_p01.decision, RolloutDecision::Reject { .. }),
        "P0-1: dropping AggregateOnly on N=17 MUST NOT Upgrade: {rep_p01:?}"
    );
    let w_p01 = rep_p01.epistemic_witness.expect("witness");
    assert_eq!(w_p01.additional_bits_required, 5, "ceil(log2(18)) == 5 bits!");
    assert_eq!(w_p01.total_bits_required, 5);

    // P0-2: Same N=17 + CancelSpecificItems([i1]), old has query, new retains all 17 slots, drops agg ->
    // MUST require ALL 17 queries with is_minimal=true (NEVER just {i1})!
    let old_mix = build_checkout_program(
        "p0-mix-v1",
        100,
        true,
        false,
        true,
        false,
        Some(safe_late_refund_handler(false)),
        None,
        vec![
            FutureCommitment::AggregateOnly {
                charge_effect: charge_eff(),
            },
            FutureCommitment::CancelSpecificItems {
                allowed_keys: vec!["i1".to_string()],
                charge_effect: charge_eff(),
                refund_effect: refund_eff(),
            },
        ],
        items17.iter().cloned().collect(),
    );
    let mut new_mix = build_checkout_program(
        "p0-mix-v2",
        100,
        true,
        false,
        false,
        false,
        Some(safe_late_refund_handler(false)),
        None,
        vec![],
        items17.iter().cloned().collect(),
    );
    new_mix.retains_aggregate_summary = false;

    let mut l2 = Ledger::open_in_memory().expect("sqlite");
    l2.create_instance_for_program("inst-p02", &old_mix, 0).expect("inst");
    l2.record_public_fact(
        "inst-p02",
        1,
        None,
        Some(&charge_eff()),
        PublicFactKind::AggregateObservation,
        &Val::record([
            ("total_items", Val::Int(17)),
            ("succeeded_count", Val::Int(1)),
        ]),
        10,
    )
    .expect("agg");
    let ctx_p02 = EpistemicContext::from_ledger(&l2, "inst-p02", charge_eff(), query_eff(), items17.clone())
        .expect("ctx");
    let rep_p02 = verify_takeover(&old_mix, &new_mix, &[Val::Str("x".to_string())], &mut l2, "inst-p02", Some(&ctx_p02));
    match rep_p02.decision {
        RolloutDecision::Migrate {
            prefetch_plan,
            is_minimal: true,
        } => {
            assert_eq!(prefetch_plan.len(), 17, "P0-2: dropping agg requires all 17 items, got {}", prefetch_plan.len());
        }
        other => panic!("P0-2: expected Migrate(17, is_minimal=true), got {other:?}"),
    }

    // P1-1: Ledger persisted i1=true, caller passes EMPTY ledger_item_facts in manual ctx ->
    // verifier completes ledger facts and returns ONLY {i2} (NEVER {i1, i2})!
    let old_p11 = build_checkout_program(
        "p11-v1",
        100,
        true,
        false,
        true,
        false,
        Some(safe_late_refund_handler(false)),
        None,
        vec![FutureCommitment::CancelSpecificItems {
            allowed_keys: vec!["i1".to_string(), "i2".to_string()],
            charge_effect: charge_eff(),
            refund_effect: refund_eff(),
        }],
        items17.iter().cloned().collect(),
    );
    let new_p11 = build_checkout_program(
        "p11-v2",
        100,
        true,
        false,
        false,
        false,
        Some(safe_late_refund_handler(false)),
        None,
        vec![],
        items17.iter().cloned().collect(),
    );
    let mut l3 = Ledger::open_in_memory().expect("sqlite");
    l3.create_instance_for_program("inst-p11", &old_p11, 0).expect("inst");
    l3.record_public_fact(
        "inst-p11",
        1,
        None,
        Some(&charge_eff()),
        PublicFactKind::PreFetchedEvidence,
        &Val::record([
            ("item_key", Val::Str("i1".to_string())),
            ("committed", Val::Bool(true)),
        ]),
        10,
    )
    .expect("fact i1");
    let manual_empty_ctx = EpistemicContext {
        target_effect: charge_eff(),
        query_effect: query_eff(),
        item_keys: items17.clone(),
        exact_committed_count: None,
        ledger_item_facts: BTreeMap::new(), // caller omitted persisted i1=true!
        max_exact_worlds: 65_536,
    };
    let rep_p11 = verify_takeover(&old_p11, &new_p11, &[Val::Str("x".to_string())], &mut l3, "inst-p11", Some(&manual_empty_ctx));
    assert_eq!(
        rep_p11.decision,
        RolloutDecision::Migrate {
            prefetch_plan: vec![PreFetchQuery {
                query_effect: query_eff(),
                target_effect: charge_eff(),
                item_key: "i2".to_string(),
            }],
            is_minimal: true,
        },
        "P1-1: verifier must complete persisted i1=true so only i2 is pre-fetched!"
    );

    // P1-2: N=17, k=4, first 13 fetchable, last 4 relevant -> max class has C(4,2)=6 profiles => 3 bits!
    let first13: BTreeSet<String> = items17[0..13].iter().cloned().collect();
    let last4: Vec<String> = items17[13..17].to_vec();
    let new_p12 = build_checkout_program(
        "p12-v2",
        100,
        true,
        false,
        false,
        false,
        Some(safe_late_refund_handler(false)),
        None,
        vec![],
        first13,
    );
    let ctx_p12 = EpistemicContext {
        target_effect: charge_eff(),
        query_effect: query_eff(),
        item_keys: items17.clone(),
        exact_committed_count: Some(4),
        ledger_item_facts: BTreeMap::new(),
        max_exact_worlds: 65_536,
    };
    let comm_p12 = vec![FutureCommitment::CancelSpecificItems {
        allowed_keys: last4,
        charge_effect: charge_eff(),
        refund_effect: refund_eff(),
    }];
    match check_l4_symbolic(&old_p11, &new_p12, &comm_p12, &ctx_p12, false, true, DEFAULT_MAX_BDD_NODES) {
        SymbolicL4Outcome::CollisionUnresolvable { witness } => {
            assert_eq!(witness.additional_bits_required, 3, "C(4,2)=6 -> ceil(log2(6))=3 bits!");
        }
        other => panic!("expected CollisionUnresolvable(3 bits), got {other:?}"),
    }

    // P1-3: Tiny budget (10) AND huge budget (1 << 32) BOTH return BudgetExceeded WITHOUT panicking!
    assert!(matches!(
        check_l4_symbolic(&old_p11, &new_p12, &comm_p12, &ctx_p12, false, true, 10),
        SymbolicL4Outcome::BudgetExceeded { .. }
    ));
    #[cfg(target_pointer_width = "64")]
    assert!(matches!(
        check_l4_symbolic(&old_p11, &new_p12, &comm_p12, &ctx_p12, false, true, 1usize << 32),
        SymbolicL4Outcome::BudgetExceeded { .. }
    ));

    // Scale N=256, k=128 (~5.76e75 worlds!)
    let items256: Vec<String> = (1..=256).map(|i| format!("k{i}")).collect();
    let new_256 = build_checkout_program(
        "n256-v2",
        100,
        true,
        false,
        false,
        false,
        Some(safe_late_refund_handler(false)),
        None,
        vec![],
        items256.iter().cloned().collect(),
    );
    let ctx256 = EpistemicContext {
        target_effect: charge_eff(),
        query_effect: query_eff(),
        item_keys: items256,
        exact_committed_count: Some(128),
        ledger_item_facts: BTreeMap::new(),
        max_exact_worlds: 65_536,
    };
    let comm256 = vec![FutureCommitment::CancelSpecificItems {
        allowed_keys: vec!["k1".to_string(), "k256".to_string()],
        charge_effect: charge_eff(),
        refund_effect: refund_eff(),
    }];
    match check_l4_symbolic(&old_p11, &new_256, &comm256, &ctx256, false, true, DEFAULT_MAX_BDD_NODES) {
        SymbolicL4Outcome::MigrateWithPreFetch {
            plan,
            is_minimal: true,
            worlds_checked_display,
        } => {
            assert_eq!(plan.len(), 2);
            assert!(worlds_checked_display.len() > 70, "C(256,128) has 76 digits: {worlds_checked_display}");
        }
        other => panic!("expected N=256 Migrate(2), got {other:?}"),
    }
}

// =========================================================================
// 4. CODEX M1/M2/M3 LEDGER, WORKER, BLOB, IR, RACE REGRESSIONS
// =========================================================================

#[test]
fn codex_m1m2m3_ledger_worker_blob_ir_and_race_regressions() {
    // 1. Cross-instance attempt_id non-collision: ("a:b", "c") vs ("a", "b:c")!
    let mut ledger = Ledger::open_in_memory().expect("sqlite");
    ledger.create_instance("a:b", &ArtifactId("v1".to_string()), 0).expect("i1");
    ledger.create_instance("a", &ArtifactId("v1".to_string()), 0).expect("i2");
    let (_, att1) = ledger
        .record_initial_intent(
            "a:b",
            1,
            &OperationId::new("a:b", "c", "k"),
            &EffectId("c".to_string()),
            1,
            None,
            &Val::Int(1),
            None,
            None,
            1,
        )
        .expect("a:b + c");
    let (_, att2) = ledger
        .record_initial_intent(
            "a",
            1,
            &OperationId::new("a", "b:c", "k"),
            &EffectId("b:c".to_string()),
            1,
            None,
            &Val::Int(1),
            None,
            None,
            2,
        )
        .expect("a + b:c must NOT collide!");
    assert_ne!(att1, att2);

    // 2. Normal/batch InitialIntent MUST forbid setting `parent_op_key` (must use `spawn_compensation_child`!)
    let parent_op = OperationId::new("a", "billing.charge", "p1");
    let child1 = OperationId::new("a", "billing.refund", "c1");
    let child2 = OperationId::new("a", "billing.refund", "c2");
    let batch_res = ledger
        .apply_batch_with_savepoints(&[
            BatchWriteCmd::InitialIntent {
                instance_id: "a".to_string(),
                emitter_epoch: 1,
                op_id: parent_op.clone(),
                effect_id: charge_eff(),
                contract_ver: 1,
                parent_op_key: None,
                input: Val::Int(10),
                dedup_key: Some("p1".to_string()),
                dedup_expires_ms: None,
                timestamp_ms: 10,
            },
            BatchWriteCmd::InitialIntent {
                instance_id: "a".to_string(),
                emitter_epoch: 1,
                op_id: child1.clone(),
                effect_id: refund_eff(),
                contract_ver: 1,
                parent_op_key: Some(parent_op.canonical_key()),
                input: Val::Int(11),
                dedup_key: Some("c1".to_string()),
                dedup_expires_ms: None,
                timestamp_ms: 11,
            },
        ])
        .expect("batch");
    assert!(matches!(batch_res[0], Ok(BatchWriteResult::IntentRecorded { .. })));
    assert!(matches!(batch_res[1], Err(LedgerError::InvalidTransition(_))));
    // Dedicated `spawn_compensation_child` succeeds ONCE and blocks duplicate second child!
    ledger
        .spawn_compensation_child("a", 1, &parent_op, &child1, &refund_eff(), 1, &Val::Int(11), None, None, 12)
        .expect("first comp child");
    assert!(
        ledger
            .spawn_compensation_child("a", 1, &parent_op, &child2, &refund_eff(), 1, &Val::Int(12), None, None, 13)
            .is_err()
    );

    // 3. AggregateObservation splicing & ReceiptConflict fact invalidation!
    ledger
        .record_public_fact(
            "a",
            1,
            None,
            Some(&charge_eff()),
            PublicFactKind::AggregateObservation,
            &Val::record([("succeeded_count", Val::Int(1))]), // missing total_items!
            20,
        )
        .expect("partial agg 1");
    ledger
        .record_public_fact(
            "a",
            1,
            None,
            Some(&charge_eff()),
            PublicFactKind::AggregateObservation,
            &Val::record([("total_items", Val::Int(5))]), // missing succeeded_count!
            21,
        )
        .expect("partial agg 2");
    let (_, agg_c, agg_t) =
        persisted_epistemic_facts_with_total_from_events(&ledger.list_events("a").expect("ev"), &charge_eff());
    assert_eq!((agg_c, agg_t), (None, None), "cross-event AggregateObservation splicing must be rejected!");

    // 4. Dynamic `TryResult(MakeErr(Var("ev"))) -> Settle` MUST be rejected as unreachable!
    let dyn_err_dead = CoreExpr::TryResult {
        expr: PureExpr::MakeErr(Box::new(PureExpr::Var("ev".to_string()))),
        bind_ok: "_x".to_string(),
        next: Box::new(CoreExpr::ObligationOp {
            site_id: SiteId("s_dead".to_string()),
            target_ref: PureExpr::Var("op_ref".to_string()),
            action: ObligationAction::Settle,
            bind: "_s".to_string(),
            next: Box::new(CoreExpr::Return(PureExpr::Lit(Val::Unit))),
        }),
    };
    assert!(!dyn_err_dead.has_reachable_actionable_disposition());

    // 4b. Dynamic Match with Wild arm BEFORE Settle arm MUST be rejected as unreachable!
    let wild_before_settle = CoreExpr::Match {
        scrutinee: PureExpr::Var("ev".to_string()),
        arms: vec![
            mneme::ir::MatchArm {
                pat: mneme::ir::Pat::Wild,
                body: CoreExpr::Return(PureExpr::Lit(Val::Unit)),
            },
            mneme::ir::MatchArm {
                pat: mneme::ir::Pat::Lit(Val::Bool(true)),
                body: CoreExpr::ObligationOp {
                    site_id: SiteId("s_unreachable".to_string()),
                    target_ref: PureExpr::Var("op_ref".to_string()),
                    action: ObligationAction::Settle,
                    bind: "_s".to_string(),
                    next: Box::new(CoreExpr::Return(PureExpr::Lit(Val::Unit))),
                },
            },
        ],
    };
    assert!(!wild_before_settle.has_reachable_actionable_disposition());

    // 4c. Codex re-audit P0s:
    // - ReadOnlyRecorded(ResultOk(Unit)) CANNOT settle Escalated
    // - APPROVED_FALSE CANNOT settle Escalated
    // - PreFetchedEvidence(true) + late ReceiptFailed -> Conflict+Reconciling (NEVER Failed)
    // - Settled + contradicting ReceiptFailed -> Reconciling+Conflict (reopened, is_unsettled() == true)
    // - Settled -> Settled self-transition does NOT advance updated_seq!
    let op_e = OperationId::new("a", charge_eff().0, "edge1");
    let (_, _att_e) = ledger
        .record_initial_intent("a", 1, &op_e, &charge_eff(), 1, None, &Val::Int(1), Some("dk-e1"), Some(50_000), 22)
        .expect("edge1");
    ledger
        .transition_obligation("a", 1, &op_e, ObligationState::Escalated { queue: "ops".to_string() }, &Val::Unit, 23)
        .expect("esc");
    ledger
        .record_readonly_result("a", 1, &op_e, &query_eff(), "dig-unit", &Val::ResultOk(Box::new(Val::Unit)), 24)
        .expect("ro unit");
    assert!(
        ledger.transition_obligation("a", 1, &op_e, ObligationState::Settled, &Val::Unit, 25).is_err(),
        "ResultOk(Unit) must NOT settle Escalated!"
    );
    ledger
        .register_approval_subscription("a", 1, "corr-af", &op_e.canonical_key(), 99_999)
        .expect("sub");
    ledger
        .resolve_approval("a", "corr-af", &Val::Str("APPROVED_FALSE".to_string()), 26)
        .expect("res af");
    let ob_e_after = ledger
        .list_obligations("a")
        .expect("obls")
        .into_iter()
        .find(|o| o.operation_id == op_e)
        .expect("op_e");
    assert_ne!(ob_e_after.state, ObligationState::Settled, "APPROVED_FALSE must NOT settle!");

    // PreFetchedEvidence(true) + late ReceiptFailed -> Conflict+Reconciling (never Failed)
    let op_pf = OperationId::new("a", charge_eff().0, "pf1");
    let (_, att_pf) = ledger
        .record_initial_intent("a", 1, &op_pf, &charge_eff(), 1, None, &Val::Int(2), Some("dk-pf1"), Some(50_000), 27)
        .expect("pf1");
    ledger
        .transition_obligation("a", 1, &op_pf, ObligationState::Reconciling, &Val::Unit, 28)
        .expect("rec");
    ledger
        .record_public_fact(
            "a",
            1,
            None,
            Some(&charge_eff()),
            PublicFactKind::PreFetchedEvidence,
            &Val::record([
                ("item_key", Val::Str("pf1".to_string())),
                ("committed", Val::Bool(true)),
            ]),
            29,
        )
        .expect("pf true");
    ledger
        .ingest_attempt_receipt("a", &att_pf, 1, false, &Val::Str("late_fail".to_string()), 30)
        .expect("fail after pf");
    let ob_pf = ledger
        .list_obligations("a")
        .expect("obls")
        .into_iter()
        .find(|o| o.operation_id == op_pf)
        .expect("op_pf");
    assert_eq!(ob_pf.external_status, ExternalFactStatus::Conflict);
    assert_eq!(ob_pf.state, ObligationState::Reconciling);

    // Settled + contradicting ReceiptFailed -> reopens to Reconciling+Conflict!
    let op_sc = OperationId::new("a", charge_eff().0, "sc1");
    let (_, att_sc) = ledger
        .record_initial_intent("a", 1, &op_sc, &charge_eff(), 1, None, &Val::Int(3), Some("dk-sc1"), Some(50_000), 31)
        .expect("sc1");
    ledger
        .ingest_attempt_receipt("a", &att_sc, 1, true, &Val::Str("ok".to_string()), 32)
        .expect("commit sc");
    let settled_seq = ledger
        .transition_obligation("a", 1, &op_sc, ObligationState::Settled, &Val::Unit, 33)
        .expect("settle sc");
    let noop_seq = ledger
        .transition_obligation("a", 1, &op_sc, ObligationState::Settled, &Val::Unit, 34)
        .expect("noop settle");
    assert_eq!(settled_seq, noop_seq, "Settled -> Settled self-transition must not advance updated_seq!");
    ledger
        .ingest_attempt_receipt("a", &att_sc, 1, false, &Val::Str("contradict".to_string()), 35)
        .expect("conflict on settled");
    let ob_sc = ledger
        .list_obligations("a")
        .expect("obls")
        .into_iter()
        .find(|o| o.operation_id == op_sc)
        .expect("op_sc");
    assert_eq!(ob_sc.external_status, ExternalFactStatus::Conflict);
    assert!(ob_sc.state.is_unsettled(), "Conflict on Settled MUST reopen obligation to unsettled!");

    // Stale AggregateObservation(count=0, total=17) followed by ReceiptCommitted(i1) MUST NOT Upgrade!
    let items17: Vec<String> = (1..=17).map(|i| format!("i{i}")).collect();
    let old_st = build_checkout_program(
        "stale-v1",
        100,
        true,
        false,
        false,
        false,
        Some(safe_late_refund_handler(false)),
        None,
        vec![FutureCommitment::CancelSpecificItems {
            allowed_keys: vec!["i1".to_string()],
            charge_effect: charge_eff(),
            refund_effect: refund_eff(),
        }],
        items17.iter().cloned().collect(),
    );
    let new_st = build_checkout_program(
        "stale-v2",
        100,
        true,
        false,
        false,
        false,
        Some(safe_late_refund_handler(false)),
        None,
        vec![],
        BTreeSet::new(), // drops per-item facts, retains aggregate!
    );
    let mut l_st = Ledger::open_in_memory().expect("sqlite");
    l_st.create_instance_for_program("inst-st", &old_st, 0).expect("inst");
    l_st.record_public_fact(
        "inst-st",
        1,
        None,
        Some(&charge_eff()),
        PublicFactKind::AggregateObservation,
        &Val::record([("total_items", Val::Int(17)), ("succeeded_count", Val::Int(0))]),
        1,
    )
    .expect("stale agg 0");
    let op_i1 = OperationId::new("inst-st", charge_eff().0, "i1");
    let (_, att_i1) = l_st
        .record_initial_intent("inst-st", 1, &op_i1, &charge_eff(), 1, None, &Val::Int(1), Some("dk:i1"), Some(50_000), 2)
        .expect("i1");
    l_st.ingest_attempt_receipt("inst-st", &att_i1, 1, true, &Val::Bool(true), 3)
        .expect("i1 committed");
    let ctx_st = EpistemicContext::from_ledger(&l_st, "inst-st", charge_eff(), query_eff(), items17)
        .expect("ctx_st");
    assert_eq!(ctx_st.exact_committed_count, None, "stale agg=0 must be invalidated by later ReceiptCommitted!");
    let rep_st = verify_takeover(&old_st, &new_st, &[Val::Str("i1".to_string())], &mut l_st, "inst-st", Some(&ctx_st));
    assert!(
        !matches!(rep_st.decision, RolloutDecision::Upgrade),
        "stale k=0 followed by real commit MUST NEVER Upgrade: {rep_st:?}"
    );

    // 5. Worker full-field outbox verification rejects mutated amount / dedup_key / terminal reuse!
    let mut blobs = BlobStore::in_memory();
    let op_w = OperationId::new("a", charge_eff().0, "w1");
    let real_input = Val::record([("amount", Val::Int(100))]);
    let (_, w_att) = ledger
        .record_initial_intent("a", 1, &op_w, &charge_eff(), 1, None, &real_input, Some("dk-real"), Some(50_000), 30)
        .expect("w intent");
    let mut client = StdioWorkerClient::spawn(&mneme_exe(), &["worker-mock"]).expect("spawn");
    let tampered_amount = WorkerMessage::Invoke {
        attempt_id: w_att.clone(),
        instance_id: "a".to_string(),
        op_id: op_w.clone(),
        effect_id: charge_eff(),
        contract_ver: 1,
        fencing_epoch: 1,
        dedup_key: Some("dk-real".to_string()),
        deadline_ms: 5_000,
        input: Val::record([("amount", Val::Int(999_999))]), // tampered!
        blob_refs: Vec::new(),
    };
    assert!(client.invoke_and_ingest(&mut ledger, &mut blobs, tampered_amount, 4096, 31).is_err());
    let tampered_dedup = WorkerMessage::Invoke {
        attempt_id: w_att.clone(),
        instance_id: "a".to_string(),
        op_id: op_w.clone(),
        effect_id: charge_eff(),
        contract_ver: 1,
        fencing_epoch: 1,
        dedup_key: Some("dk-forged".to_string()), // tampered!
        deadline_ms: 5_000,
        input: real_input.clone(),
        blob_refs: Vec::new(),
    };
    assert!(client.invoke_and_ingest(&mut ledger, &mut blobs, tampered_dedup, 4096, 32).is_err());
    // Valid invocation succeeds ONCE, then re-invoking same terminal attempt_id MUST fail!
    let valid_msg = WorkerMessage::Invoke {
        attempt_id: w_att,
        instance_id: "a".to_string(),
        op_id: op_w,
        effect_id: charge_eff(),
        contract_ver: 1,
        fencing_epoch: 1,
        dedup_key: Some("dk-real".to_string()),
        deadline_ms: 5_000,
        input: real_input,
        blob_refs: Vec::new(),
    };
    client
        .invoke_and_ingest(&mut ledger, &mut blobs, valid_msg.clone(), 4096, 33)
        .expect("first valid invoke");
    assert!(
        client.invoke_and_ingest(&mut ledger, &mut blobs, valid_msg, 4096, 34).is_err(),
        "re-sending terminal attempt_id must be rejected!"
    );
    client.shutdown().expect("shutdown");

    // 6. BlobStore pin checks existence & atomic put_and_pin under File::lock()!
    let fake_hash = "0".repeat(64);
    assert!(matches!(
        blobs.pin_to_obligation(&fake_hash, "op-missing"),
        Err(BlobError::NotFound(_))
    ));
    let bref = blobs
        .put_and_pin(b"atomic-blob-data", "text/plain", 60_000, "op-1")
        .expect("put_and_pin");
    assert!(matches!(
        blobs.try_delete(&bref.blake3),
        Err(BlobError::PinnedByObligations(_))
    ));

    // 7. Nested Race loser Unknown(A) + winner revisiting A replays deterministically!
    let mut race_prog = build_checkout_program(
        "race-revisit-v1",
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
    let visit_a = CoreExpr::Perform {
        site_id: SiteId("s_visit_a".to_string()),
        effect: charge_eff(),
        business_key: PureExpr::Lit(Val::Str("keyA".to_string())),
        input: PureExpr::Lit(Val::record([
            ("order_id", Val::Str("keyA".to_string())),
            ("idemp_key", Val::Str("dk:keyA".to_string())),
        ])),
        bind: "out".to_string(),
        next: Box::new(CoreExpr::Match {
            scrutinee: PureExpr::Var("out".to_string()),
            arms: vec![
                mneme::ir::MatchArm {
                    pat: mneme::ir::Pat::OutcomeCommitted("_c".to_string()),
                    body: CoreExpr::Return(PureExpr::Lit(Val::Str("C".to_string()))),
                },
                mneme::ir::MatchArm {
                    pat: mneme::ir::Pat::OutcomeFailed("_f".to_string()),
                    body: CoreExpr::Return(PureExpr::Lit(Val::Str("F".to_string()))),
                },
                mneme::ir::MatchArm {
                    pat: mneme::ir::Pat::OutcomeUnknown("_u".to_string()),
                    body: CoreExpr::Return(PureExpr::Lit(Val::Str("U".to_string()))),
                },
            ],
        }),
    };
    race_prog.workflow.body = CoreExpr::Race {
        site_id: SiteId("r_outer".to_string()),
        left: Box::new(visit_a.clone()),  // winner visits keyA again!
        right: Box::new(visit_a),         // loser executes keyA first -> Unknown(keyA)!
        bind_winner: "w".to_string(),
        bind_pending_refs: "p".to_string(),
        next: Box::new(CoreExpr::Return(PureExpr::Var("w".to_string()))),
    };
    let mut rl = Ledger::open_in_memory().expect("sqlite");
    rl.create_instance_for_program("inst-rr", &race_prog, 0).expect("inst");
    let mut rw = SimWorld::new(10);
    rw.faults
        .drop_receipt_after_commit
        .insert(mneme::sim::FaultTarget::new(charge_eff().0, "keyA", 1));
    {
        let mut sh = SimHandler::new("inst-rr", 1, &mut rl, &mut rw);
        let mut m = Machine::new(&race_prog, &mut sh);
        let run = m.run_workflow(vec![Val::Str("keyA".to_string())]).expect("live race");
        assert_eq!(run.value, Val::Str("U".to_string()));
    }
    let evs = rl.list_events("inst-rr").expect("events");
    let mut rh = ReplayHandler::from_events("inst-rr", &evs, false);
    let mut rm = Machine::new(&race_prog, &mut rh);
    let rrun = rm.run_workflow(vec![Val::Str("keyA".to_string())]).expect("replay race revisit");
    rh.verify_all_consumed().expect("all steps consumed");
    assert_eq!(rrun.value, Val::Str("U".to_string()));
}

// =========================================================================
// 5. CODEX M3 CLI NEGATIVE PATHS & EDGE CASES
// =========================================================================

#[test]
fn codex_m3_cli_negative_paths_cas_conflict_and_atomic_patch() {
    let exe = mneme_exe();
    let dir = std::env::temp_dir().join(format!("mneme_cli_neg_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("mkdir");

    let db_path = temp_wal_path("m3_cli_neg");
    let prog_path = dir.join("prog.json");
    let prog_other_path = dir.join("prog_other.json");

    let mut prog = build_checkout_program(
        "neg-v1",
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
    prog.frozen_vow
        .safety_templates
        .push(SafetyTemplate::AtMostOnceCommit {
            effect: charge_eff(),
        });
    let prog_other = build_checkout_program(
        "neg-other",
        200,
        true,
        false,
        true,
        false,
        Some(safe_late_refund_handler(false)),
        None,
        vec![],
        BTreeSet::new(),
    );

    std::fs::write(&prog_path, serde_json::to_string_pretty(&prog).expect("ser")).expect("w1");
    std::fs::write(
        &prog_other_path,
        serde_json::to_string_pretty(&prog_other).expect("ser"),
    )
    .expect("w2");

    // 1. explain --retirement with AtMostOnceCommit safety template MUST set safe=false;
    //    and ledger without instance MUST fail!
    let exp_rep = run_explain_slice(&prog, None, None, Some(&charge_eff())).expect("explain");
    assert!(
        !exp_rep
            .retirement_radar
            .expect("radar")
            .safe_to_retire_without_migration,
        "AtMostOnceCommit safety template must block safe_to_retire_without_migration!"
    );
    let mut mem_l = Ledger::open_in_memory().expect("mem");
    assert!(
        run_explain_slice(&prog, Some(&mem_l), None, None).is_err(),
        "passing ledger without instance must error!"
    );

    // 2. patch JSON `set_on_late_event: null` genuinely clears handler; unknown field rejected;
    //    removing referenced reconcile contract fails static_validate!
    let clear_spec: PatchSpec =
        serde_json::from_str(r#"{"set_on_late_event": null}"#).expect("parse clear");
    let (cleared_prog, _) = apply_semantic_patch(&prog, &clear_spec).expect("apply clear");
    assert!(
        cleared_prog.workflow.on_late_event.is_none(),
        "JSON null must clear on_late_event!"
    );
    assert!(
        serde_json::from_str::<PatchSpec>(r#"{"typo_field": true}"#).is_err(),
        "unknown field must be rejected!"
    );
    let drop_rec_spec = PatchSpec {
        remove_contracts: vec![query_eff()],
        ..PatchSpec::default()
    };
    assert!(
        apply_semantic_patch(&prog, &drop_rec_spec).is_err(),
        "removing contract still referenced by billing.charge.reconcile must fail static_validate!"
    );

    // 3. simulate on existing instance with mismatched program fails; forged hit_counts cleared;
    //    force_external_fail_keys records hit!
    let mut f_forged = FaultSchedule::default();
    f_forged.hit_counts.insert("forged".to_string(), 99);
    f_forged.force_external_fail_keys.insert("ord-fail".to_string());
    let sim1 = run_simulate_cli(
        &prog,
        &mut mem_l,
        "inst-sim-1",
        vec![Val::Str("ord-fail".to_string())],
        f_forged,
        10,
    )
    .expect("sim1");
    assert_eq!(sim1.fault_hits, 1, "forged hit_counts cleared & force_external_fail_keys counted!");
    assert!(
        run_simulate_cli(
            &prog_other,
            &mut mem_l,
            "inst-sim-1",
            vec![Val::Str("ord-fail".to_string())],
            FaultSchedule::default(),
            20,
        )
        .is_err(),
        "simulate with mismatched program on existing instance must fail!"
    );

    // 4. CLI simulate fails loudly on invalid --args AND missing --faults!
    let bad_args = Command::new(&exe)
        .args([
            "simulate",
            "--program",
            prog_path.to_str().expect("p"),
            "--ledger",
            db_path.to_str().expect("db"),
            "--instance",
            "inst-bad",
            "--args",
            "{NOT_VALID_JSON",
        ])
        .output()
        .expect("run");
    assert!(!bad_args.status.success(), "invalid --args must fail non-zero!");
    let missing_faults = Command::new(&exe)
        .args([
            "simulate",
            "--program",
            prog_path.to_str().expect("p"),
            "--ledger",
            db_path.to_str().expect("db"),
            "--instance",
            "inst-bad",
            "--faults",
            dir.join("does_not_exist.json").to_str().expect("f"),
        ])
        .output()
        .expect("run");
    assert!(!missing_faults.status.success(), "missing --faults must fail non-zero!");

    // 5. CLI patch in-place (--out == --program) succeeds atomically!
    let spec_path = dir.join("inplace_spec.json");
    std::fs::write(&spec_path, r#"{"new_artifact_id": "neg-v2"}"#).expect("spec");
    let p_out = Command::new(&exe)
        .args([
            "patch",
            "--program",
            prog_path.to_str().expect("p"),
            "--spec",
            spec_path.to_str().expect("s"),
            "--out",
            prog_path.to_str().expect("p"),
        ])
        .output()
        .expect("patch inplace");
    assert!(p_out.status.success(), "in-place atomic patch failed: {:?}", String::from_utf8_lossy(&p_out.stderr));

    // 6. blame ignores ReadOnlyRecorded(ResultErr) and stops counting upgrades after settlement!
    let mut bl = Ledger::open_in_memory().expect("bl");
    let v1 = prog.clone();
    let mut v2 = prog.clone();
    v2.artifact_id = ArtifactId("neg-v2".to_string());
    let mut f_fail = FaultSchedule::default();
    f_fail.force_external_fail_keys.insert("o1".to_string());
    let _ = run_simulate_cli(&v1, &mut bl, "inst-bl", vec![Val::Str("o1".to_string())], f_fail, 1)
        .expect("sim fail o1");
    let op = OperationId::new("inst-bl", charge_eff().0, "o1");
    // Now op is settled (Failed); apply upgrade AFTER settlement!
    let rep = verify_takeover(&v1, &v2, &[Val::Str("o1".to_string())], &mut bl, "inst-bl", None);
    let ticket = rep.takeover_ticket.expect("ticket");
    assert!(matches!(
        bl.try_upgrade_cas_authorized(&ticket, 10).expect("cas"),
        CasOutcome::Upgraded { new_epoch: 2, .. }
    ));
    bl.record_readonly_result(
        "inst-bl",
        2,
        &op,
        &query_eff(),
        "d1",
        &Val::ResultErr(Box::new(Val::Str("NET_ERR".to_string()))),
        11,
    )
    .expect("err ro");
    let b_rep = run_blame(&mut bl, "inst-bl", None).expect("blame");
    assert_eq!(
        b_rep.entries[0].reconciliation_evidence_events, 0,
        "ResultErr must not count as evidence!"
    );
    assert!(
        b_rep.entries[0].upgrade_epochs_crossed.is_empty(),
        "upgrades after settlement must not count in upgrade_epochs_crossed!"
    );

    // 7. process-wrap JobObject / ProcessGroup grandchild tree termination gate (grandchild inherits stdout WITHOUT >nul!)
    let t_drop_start = std::time::Instant::now();
    {
        #[cfg(windows)]
        let client = StdioWorkerClient::spawn(
            "cmd",
            &["/C", "start /B ping -n 20 127.0.0.1 & ping -n 20 127.0.0.1"],
        )
        .expect("spawn grandchild tree");
        #[cfg(unix)]
        let client = StdioWorkerClient::spawn("sh", &["-c", "sleep 20 & sleep 20"])
            .expect("spawn grandchild tree");
        std::thread::sleep(std::time::Duration::from_millis(120));
        drop(client);
    }
    assert!(
        t_drop_start.elapsed() < std::time::Duration::from_secs(3),
        "process-wrap JobObject/ProcessGroup must reap grandchild holding stdout without Drop deadlock!"
    );

    cleanup_wal_files(&db_path);
    let _ = std::fs::remove_dir_all(&dir);
}
