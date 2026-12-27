//! M7 Integration Suite:
//! - Zero-flag L4 auto-derivation from `.mn` `frozen_vow` + SQLite WAL ledger (single & multi-effect)
//! - Fail-closed soundness guard when AggregateObservation declares more items than auto-derived keys
//! - Multi-valued 4-state lifecycle (`NotApplied / Authorized / Captured / Refunded`) 2-bit L4 verification
//! - Cross-effect coupled invariant deductive pruning (`shipping.ship == Shipped => billing.charge == Captured`)
//! - `.mn` surface syntax & idempotent formatting for `state_machine(...)` and `coupled_invariant(...)`
//! - Symbolic `oxidd` BCDD fallback for large multi-valued state spaces (`4^10 = 1,048,576` worlds)

use mneme::ir::{EffectId, OperationId, Val};
use mneme::ledger::{Ledger, PublicFactKind};
use mneme::syntax::{check_mneme, compile_mneme, format_mneme};
use mneme::verify::{
    DEFAULT_MAX_MULTIVALUED_WORLDS, DomainConstraint, MultiValuedFutureEvent, MultiValuedL4Outcome,
    RolloutDecision, StateVarSpec, check_l4_multivalued, verify_takeover,
};

const AUTO_V1: &str = r#"
artifact "m7-auto-v1";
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

workflow w(order_id) {
    return Ok(order_id);
}

on_late_event(ev, op_ref) {
    obligation @s_set settle(op_ref) -> _;
    return unit;
}

frozen_vow "vow:m7-auto-v1" {
    commitment cancel_any("billing.charge", "billing.refund", ["ord-1", "ord-2", "ord-3", "ord-4"]);
}
"#;

const AUTO_V2_RETIRE: &str = r#"
artifact "m7-auto-v2-retire";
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
    delivery: no_auto_retry,
    dedup: idempotent_by("idemp_key", 86400000),
}

retain_queries [];
retain_aggregate true;

workflow w(order_id) {
    return Ok(order_id);
}

on_late_event(ev, op_ref) {
    obligation @s_set settle(op_ref) -> _;
    return unit;
}

frozen_vow "vow:m7-auto-v2" {
    commitment cancel_any("billing.charge", "billing.refund", ["ord-1", "ord-2", "ord-3", "ord-4"]);
}
"#;

#[test]
fn m7_zero_flag_auto_derivation_rejects_amnesic_and_fails_closed_on_incomplete_aggregate() {
    let v1 = compile_mneme(AUTO_V1).expect("compile v1");
    let v2 = compile_mneme(AUTO_V2_RETIRE).expect("compile v2");

    // 1. Zero-flag `verify_takeover(..., None)` auto-derives target_effect, query_effect, and 4 keys -> REJECT!
    let mut ledger = Ledger::open_in_memory().expect("mem");
    ledger
        .create_instance_for_program("inst-auto-1", &v1, 100)
        .expect("create");
    ledger
        .record_public_fact(
            "inst-auto-1",
            1,
            None,
            Some(&EffectId("billing.charge".to_string())),
            PublicFactKind::AggregateObservation,
            &Val::record([
                ("succeeded_count", Val::Int(2)),
                ("total_items", Val::Int(4)),
            ]),
            110,
        )
        .expect("agg");
    let rep = verify_takeover(
        &v1,
        &v2,
        &[Val::Str("ord-1".to_string())],
        &mut ledger,
        "inst-auto-1",
        None,
    );
    assert!(
        matches!(rep.decision, RolloutDecision::Reject { .. }),
        "zero-flag L4 auto-derivation must REJECT amnesic query retirement, got: {:?}",
        rep.decision
    );
    assert!(rep.epistemic_witness.is_some());

    // 2. Soundness fail-closed check: if AggregateObservation declares total_items=8 while vow only names 4 keys,
    //    auto-derivation MUST PIN (`L4_AUTO_CONTEXT_INCOMPLETE`) instead of silently under-approximating!
    ledger
        .create_instance_for_program("inst-auto-2", &v1, 200)
        .expect("create 2");
    ledger
        .record_public_fact(
            "inst-auto-2",
            1,
            None,
            Some(&EffectId("billing.charge".to_string())),
            PublicFactKind::AggregateObservation,
            &Val::record([
                ("succeeded_count", Val::Int(4)),
                ("total_items", Val::Int(8)),
            ]),
            210,
        )
        .expect("agg 8");
    let rep2 = verify_takeover(
        &v1,
        &v2,
        &[Val::Str("ord-1".to_string())],
        &mut ledger,
        "inst-auto-2",
        None,
    );
    assert!(
        matches!(rep2.decision, RolloutDecision::Pin { ref reason } if reason.contains("L4_AUTO_CONTEXT_INCOMPLETE")),
        "incomplete auto-derived aggregate domain must fail closed to PIN, got: {:?}",
        rep2.decision
    );
}

#[test]
fn m7_multivalued_4state_payment_and_cross_effect_coupled_deductive_pruning() {
    let pay_states = vec![
        "NotApplied".to_string(),
        "Authorized".to_string(),
        "Captured".to_string(),
        "Refunded".to_string(),
    ];
    let ship_states = vec!["NotShipped".to_string(), "Shipped".to_string()];

    // Var 0: payment[ord-1] in 4 states; Var 1: shipment[ord-1] in 2 states
    let vars = vec![
        StateVarSpec {
            effect: EffectId("billing.charge".to_string()),
            item_key: "ord-1".to_string(),
            states: pay_states,
            query_effect: Some(EffectId("billing.query".to_string())),
        },
        StateVarSpec {
            effect: EffectId("shipping.ship".to_string()),
            item_key: "ord-1".to_string(),
            states: ship_states,
            query_effect: Some(EffectId("shipping.query".to_string())),
        },
    ];
    let events = vec![MultiValuedFutureEvent::PerVarAction {
        event_name: "cancel(ord-1)".to_string(),
        var_idx: 0,
        action_by_state: vec![
            "NO_OP".to_string(),
            "VOID_AUTH".to_string(),
            "REFUND".to_string(),
            "ALREADY_REFUNDED".to_string(),
        ],
    }];

    // A. No observation, no old query -> CollisionUnresolvable requiring 2 bits (4 distinct actions!)
    let out_a = check_l4_multivalued(&vars, &[], &events, &[], &[], DEFAULT_MAX_MULTIVALUED_WORLDS);
    match out_a {
        MultiValuedL4Outcome::CollisionUnresolvable { witness } => {
            assert_eq!(witness.additional_bits_required, 2);
            assert_eq!(witness.total_bits_required, 2);
            assert_ne!(witness.required_action_w1, witness.required_action_w2);
        }
        other => panic!("expected CollisionUnresolvable (2 bits), got {other:?}"),
    }

    // B. Old release can query payment (var 0) -> synthesizes minimal 1-query pre-fetch plan!
    let out_b = check_l4_multivalued(&vars, &[], &events, &[], &[0, 1], DEFAULT_MAX_MULTIVALUED_WORLDS);
    match out_b {
        MultiValuedL4Outcome::MigrateWithPreFetch {
            plan, is_minimal, ..
        } => {
            assert!(is_minimal);
            assert_eq!(plan.len(), 1);
            assert_eq!(plan[0].query_effect.0, "billing.query");
            assert_eq!(plan[0].item_key, "ord-1");
        }
        other => panic!("expected 1-query MigrateWithPreFetch, got {other:?}"),
    }

    // C. Cross-effect coupled invariant: `shipment[ord-1] == Shipped => payment[ord-1] == Captured`!
    //    When `shipment[ord-1] == Shipped` is KNOWN in ledger, payment state is deductively pinned to
    //    `Captured` -> ZERO pre-fetch queries needed even when `billing.query` is retired!
    let constraints_c = vec![
        DomainConstraint::ImpliesState {
            lhs_var: 1,
            lhs_state: 1, // Shipped
            rhs_var: 0,
            rhs_state: 2, // Captured
        },
        DomainConstraint::FixedState {
            var_idx: 1,
            state_idx: 1, // Shipped persisted in ledger!
        },
    ];
    let out_c = check_l4_multivalued(
        &vars,
        &constraints_c,
        &events,
        &[1], // Only shipment is observed; payment query is completely retired!
        &[],
        DEFAULT_MAX_MULTIVALUED_WORLDS,
    );
    assert!(
        matches!(out_c, MultiValuedL4Outcome::SufficientExact { worlds_checked: 1, .. }),
        "coupled invariant must deductively prove payment==Captured with 0 queries, got {out_c:?}"
    );
}

#[test]
fn m7_surface_syntax_state_machine_and_coupled_invariant_end_to_end() {
    const V1_MV: &str = r#"
artifact "m7-mv-v1";
semantics 1;
fuel 10000;

effect "billing.query" read_only { version: 1 }
effect "shipping.query" read_only { version: 1 }

effect "billing.charge" external_write {
    version: 1,
    delivery: no_auto_retry,
    dedup: idempotent_by("idemp_key", 86400000),
    reconcile: "billing.query",
}

effect "shipping.ship" external_write {
    version: 1,
    delivery: no_auto_retry,
    dedup: idempotent_by("ship_key", 86400000),
    reconcile: "shipping.query",
}

retain_queries ["billing.query", "shipping.query"];
retain_evidence ["ord-1"];

workflow run(order_id) {
    return Ok(order_id);
}

frozen_vow "vow:m7-mv-v1" {
    commitment state_machine("billing.charge", ["NotApplied", "Authorized", "Captured", "Refunded"], ["ord-1"]);
    commitment coupled_invariant("shipping.ship", "Shipped", "billing.charge", "Captured", ["ord-1"]);
}
"#;

    const V2_MV_RETIRE_BILLING_QUERY: &str = r#"
artifact "m7-mv-v2";
semantics 1;
fuel 10000;

effect "shipping.query" read_only { version: 1 }

effect "billing.charge" external_write {
    version: 1,
    delivery: no_auto_retry,
    dedup: idempotent_by("idemp_key", 86400000),
}

effect "shipping.ship" external_write {
    version: 1,
    delivery: no_auto_retry,
    dedup: idempotent_by("ship_key", 86400000),
    reconcile: "shipping.query",
}

retain_queries ["shipping.query"];
retain_evidence ["ord-1"];

workflow run(order_id) {
    return Ok(order_id);
}

frozen_vow "vow:m7-mv-v2" {
    commitment state_machine("billing.charge", ["NotApplied", "Authorized", "Captured", "Refunded"], ["ord-1"]);
    commitment coupled_invariant("shipping.ship", "Shipped", "billing.charge", "Captured", ["ord-1"]);
}
"#;

    // 1. Check & idempotent fmt on `.mn` with `state_machine` + `coupled_invariant`
    let chk = check_mneme(V1_MV);
    assert!(chk.ok, "V1_MV must check cleanly: {chk:?}");
    let fmt1 = format_mneme(V1_MV).expect("fmt1");
    assert_eq!(format_mneme(&fmt1).expect("fmt2"), fmt1, "fmt must be idempotent");

    let v1 = compile_mneme(V1_MV).expect("compile v1");
    let v2 = compile_mneme(V2_MV_RETIRE_BILLING_QUERY).expect("compile v2");

    // 2. Without shipment fact, retiring `billing.query` requires MIGRATE pre-fetching `billing.query(ord-1)`!
    let mut ledger = Ledger::open_in_memory().expect("mem");
    ledger
        .create_instance_for_program("inst-mv-1", &v1, 100)
        .expect("create");
    let rep_mig = verify_takeover(
        &v1,
        &v2,
        &[Val::Str("ord-1".to_string())],
        &mut ledger,
        "inst-mv-1",
        None,
    );
    match rep_mig.decision {
        RolloutDecision::Migrate {
            ref prefetch_plan,
            is_minimal,
        } => {
            assert!(is_minimal);
            assert_eq!(prefetch_plan.len(), 1);
            assert_eq!(prefetch_plan[0].query_effect.0, "billing.query");
            assert_eq!(prefetch_plan[0].item_key, "ord-1");
        }
        other => panic!("expected Migrate(billing.query ord-1), got {other:?}"),
    }

    // 3. Once `shipping.ship[ord-1] == Shipped` is recorded in ledger, coupled_invariant deductively
    //    proves `billing.charge[ord-1] == Captured` -> direct UPGRADE with 0 pre-fetches!
    let ship_op = OperationId::new("inst-mv-1", "shipping.ship", "ord-1");
    ledger
        .record_public_fact(
            "inst-mv-1",
            1,
            Some(&ship_op),
            Some(&EffectId("shipping.ship".to_string())),
            PublicFactKind::PreFetchedEvidence,
            &Val::record([
                ("item_key", Val::Str("ord-1".to_string())),
                ("state", Val::Str("Shipped".to_string())),
            ]),
            120,
        )
        .expect("record Shipped state");
    let rep_up = verify_takeover(
        &v1,
        &v2,
        &[Val::Str("ord-1".to_string())],
        &mut ledger,
        "inst-mv-1",
        None,
    );
    assert_eq!(
        rep_up.decision,
        RolloutDecision::Upgrade,
        "coupled Shipped fact must deductively allow direct UPGRADE: {rep_up:?}"
    );
}

#[cfg(feature = "symbolic-l4")]
#[test]
fn m7_multivalued_symbolic_oxidd_bcdd_handles_1m_world_4state_space() {
    // 10 items x 4 states = 4^10 = 1,048,576 worlds (> 65,536 explicit cap) -> routes to `multivalued-oxidd-bcdd`!
    let states = vec![
        "NotApplied".to_string(),
        "Authorized".to_string(),
        "Captured".to_string(),
        "Refunded".to_string(),
    ];
    let vars: Vec<StateVarSpec> = (0..10)
        .map(|i| StateVarSpec {
            effect: EffectId("billing.charge".to_string()),
            item_key: format!("ord-{i}"),
            states: states.clone(),
            query_effect: Some(EffectId("billing.query".to_string())),
        })
        .collect();
    let events = vec![MultiValuedFutureEvent::PerVarAction {
        event_name: "cancel(ord-3)".to_string(),
        var_idx: 3,
        action_by_state: vec![
            "NO_OP".to_string(),
            "VOID_AUTH".to_string(),
            "REFUND".to_string(),
            "ALREADY_REFUNDED".to_string(),
        ],
    }];

    // A. If ord-3 is retained (observed), symbolic BCDD proves 0 collisions across all 1,048,576 worlds!
    let ok_out = check_l4_multivalued(&vars, &[], &events, &[3], &[], 1_024);
    assert!(
        matches!(
            ok_out,
            MultiValuedL4Outcome::SufficientExact {
                worlds_checked: 1_048_576,
                engine: "multivalued-oxidd-bcdd",
            }
        ),
        "expected symbolic BCDD SufficientExact with exact worlds_checked=4^10, got {ok_out:?}"
    );

    // B. If ord-3 is NOT observed and no old query exists, symbolic BCDD extracts concrete 2-world witness
    //    with exact #SAT counts (3 observed -> 7 unobserved vars -> 4^7 = 16,384 indistinguishable worlds, 2 bits)!
    let col_out = check_l4_multivalued(&vars, &[], &events, &[0, 1, 2], &[], 1_024);
    match col_out {
        MultiValuedL4Outcome::CollisionUnresolvable { witness } => {
            assert_eq!(witness.future_event, "cancel(ord-3)");
            assert_ne!(witness.required_action_w1, witness.required_action_w2);
            assert_eq!(witness.indistinguishable_world_count, 16_384);
            assert_eq!(witness.additional_bits_required, 2);
            assert_eq!(witness.total_bits_required, 2);
        }
        other => panic!("expected symbolic CollisionUnresolvable witness, got {other:?}"),
    }
}

#[test]
fn m7_audit_persisted_fact_dropped_from_retain_evidence_and_unbound_query_must_reject() {
    const V1_WITH_QUERIES: &str = r#"
artifact "m7-audit-v1";
semantics 1;
fuel 10000;

effect "billing.query" read_only { version: 1 }
effect "shipping.query" read_only { version: 1 }
effect "audit.ping" read_only { version: 1 }

effect "billing.charge" external_write {
    version: 1,
    delivery: no_auto_retry,
    dedup: idempotent_by("idemp_key", 86400000),
    reconcile: "billing.query",
}

effect "shipping.ship" external_write {
    version: 1,
    delivery: no_auto_retry,
    dedup: idempotent_by("ship_key", 86400000),
    reconcile: "shipping.query",
}

retain_queries ["billing.query", "shipping.query", "audit.ping"];
retain_evidence ["ord-1"];

workflow run(order_id) {
    return Ok(order_id);
}

frozen_vow "vow:m7-audit-v1" {
    commitment state_machine("billing.charge", ["NotApplied", "Authorized", "Captured", "Refunded"], ["ord-1"]);
    commitment coupled_invariant("shipping.ship", "Shipped", "billing.charge", "Captured", ["ord-1"]);
}
"#;

    // B-P0-01: Drops `ord-1` from `retain_evidence` AND retires `billing.query` + `shipping.query`.
    // B-P0-02: Retains unrelated `audit.ping` read-only query AND keeps `billing.query` in `retain_queries`
    //          WITHOUT binding `reconcile: "billing.query"` on `billing.charge`!
    const V2_DROP_EVIDENCE_AND_UNBOUND_QUERY: &str = r#"
artifact "m7-audit-v2";
semantics 1;
fuel 10000;

effect "billing.query" read_only { version: 1 }
effect "audit.ping" read_only { version: 1 }

effect "billing.charge" external_write {
    version: 1,
    delivery: no_auto_retry,
    dedup: idempotent_by("idemp_key", 86400000),
}

effect "shipping.ship" external_write {
    version: 1,
    delivery: no_auto_retry,
    dedup: idempotent_by("ship_key", 86400000),
}

retain_queries ["billing.query", "audit.ping"];
retain_evidence [];

workflow run(order_id) {
    return Ok(order_id);
}

frozen_vow "vow:m7-audit-v2" {
    commitment state_machine("billing.charge", ["NotApplied", "Authorized", "Captured", "Refunded"], ["ord-1"]);
    commitment coupled_invariant("shipping.ship", "Shipped", "billing.charge", "Captured", ["ord-1"]);
}
"#;

    let v1 = compile_mneme(V1_WITH_QUERIES).expect("compile v1");
    let v2 = compile_mneme(V2_DROP_EVIDENCE_AND_UNBOUND_QUERY).expect("compile v2");

    let mut ledger = Ledger::open_in_memory().expect("mem");
    ledger
        .create_instance_for_program("inst-audit-p0", &v1, 100)
        .expect("create");
    // Record both Shipped and Captured in ledger; v2 does NOT retain `ord-1` evidence and unbinds `billing.query`.
    let ship_op = OperationId::new("inst-audit-p0", "shipping.ship", "ord-1");
    ledger
        .record_public_fact(
            "inst-audit-p0",
            1,
            Some(&ship_op),
            Some(&EffectId("shipping.ship".to_string())),
            PublicFactKind::PreFetchedEvidence,
            &Val::record([
                ("item_key", Val::Str("ord-1".to_string())),
                ("state", Val::Str("Shipped".to_string())),
            ]),
            110,
        )
        .expect("record Shipped");
    let pay_op = OperationId::new("inst-audit-p0", "billing.charge", "ord-1");
    ledger
        .record_public_fact(
            "inst-audit-p0",
            1,
            Some(&pay_op),
            Some(&EffectId("billing.charge".to_string())),
            PublicFactKind::PreFetchedEvidence,
            &Val::record([
                ("item_key", Val::Str("ord-1".to_string())),
                ("state", Val::Str("Captured".to_string())),
            ]),
            115,
        )
        .expect("record Captured");

    let rep = verify_takeover(
        &v1,
        &v2,
        &[Val::Str("ord-1".to_string())],
        &mut ledger,
        "inst-audit-p0",
        None,
    );
    assert!(
        matches!(rep.decision, RolloutDecision::Reject { .. }),
        "dropped retain_evidence + unbound query MUST REJECT even with persisted ledger facts, got: {:?}",
        rep.decision
    );
    assert!(rep.takeover_ticket.is_none());
}

#[test]
fn m7_audit_receipt_conflict_invalidates_prior_committed_multistate_fact() {
    const V1_SM: &str = r#"
artifact "m7-conflict-v1";
semantics 1;
fuel 10000;

effect "billing.query" read_only { version: 1 }
effect "billing.charge" external_write {
    version: 1,
    delivery: no_auto_retry,
    dedup: idempotent_by("idemp_key", 86400000),
    reconcile: "billing.query",
}

retain_queries ["billing.query"];
retain_evidence ["ord-1"];

workflow run(order_id) {
    perform @s_chg "billing.charge"(order_id, {
        item_key: order_id,
        idemp_key: "k-ord-1",
    }) -> out;
    match out {
        Committed(v) => return Ok(v);
        Failed(e) => return Err(e);
        Unknown(_op) => return Err("unknown");
    }
}

on_late_event(ev, op_ref) {
    obligation @s_set settle(op_ref) -> _;
    return unit;
}

frozen_vow "vow:m7-conflict-v1" {
    commitment state_machine("billing.charge", ["NotApplied", "Authorized", "Captured", "Refunded"], ["ord-1"]);
}
"#;

    const V2_SM_RETIRE: &str = r#"
artifact "m7-conflict-v2";
semantics 1;
fuel 10000;

effect "billing.charge" external_write {
    version: 1,
    delivery: no_auto_retry,
    dedup: idempotent_by("idemp_key", 86400000),
}

retain_queries [];
retain_evidence ["ord-1"];

workflow run(order_id) {
    perform @s_chg "billing.charge"(order_id, {
        item_key: order_id,
        idemp_key: "k-ord-1",
    }) -> out;
    match out {
        Committed(v) => return Ok(v);
        Failed(e) => return Err(e);
        Unknown(_op) => return Err("unknown");
    }
}

on_late_event(ev, op_ref) {
    obligation @s_set settle(op_ref) -> _;
    return unit;
}

frozen_vow "vow:m7-conflict-v2" {
    commitment state_machine("billing.charge", ["NotApplied", "Authorized", "Captured", "Refunded"], ["ord-1"]);
}
"#;

    let v1 = compile_mneme(V1_SM).expect("compile v1");
    let v2 = compile_mneme(V2_SM_RETIRE).expect("compile v2");
    let mut ledger = Ledger::open_in_memory().expect("mem");
    ledger
        .create_instance_for_program("inst-conflict", &v1, 100)
        .expect("create");
    let pay_op = OperationId::new("inst-conflict", "billing.charge", "ord-1");
    let (_, att) = ledger
        .record_initial_intent(
            "inst-conflict",
            1,
            &pay_op,
            &EffectId("billing.charge".to_string()),
            1,
            None,
            &Val::record([
                ("item_key", Val::Str("ord-1".to_string())),
                ("idemp_key", Val::Str("k-ord-1".to_string())),
            ]),
            Some("k-ord-1"),
            Some(86_400_000),
            105,
        )
        .expect("intent");
    // 1. Committed receipt asserts state="Captured"
    ledger
        .ingest_attempt_receipt(
            "inst-conflict",
            &att,
            1,
            true,
            &Val::record([
                ("item_key", Val::Str("ord-1".to_string())),
                ("state", Val::Str("Captured".to_string())),
            ]),
            110,
        )
        .expect("commit receipt");
    // 2. Conflicting receipt (committed=false on same attempt_id) emits ReceiptConflict and invalidates Captured!
    ledger
        .ingest_attempt_receipt(
            "inst-conflict",
            &att,
            1,
            false,
            &Val::Str("conflicting worker receipt".to_string()),
            120,
        )
        .expect("conflict receipt");

    let rep_after_conflict = verify_takeover(
        &v1,
        &v2,
        &[Val::Str("ord-1".to_string())],
        &mut ledger,
        "inst-conflict",
        None,
    );
    assert!(
        matches!(rep_after_conflict.decision, RolloutDecision::Migrate { .. }),
        "ReceiptConflict must invalidate prior committed state and require Migrate, got: {:?}",
        rep_after_conflict.decision
    );

    // 3. Explicit post-conflict PreFetchedEvidence restores certainty -> Upgrade!
    ledger
        .record_public_fact(
            "inst-conflict",
            1,
            Some(&pay_op),
            Some(&EffectId("billing.charge".to_string())),
            PublicFactKind::PreFetchedEvidence,
            &Val::record([
                ("item_key", Val::Str("ord-1".to_string())),
                ("state", Val::Str("Captured".to_string())),
            ]),
            130,
        )
        .expect("record reconciled evidence");
    let rep_resolved = verify_takeover(
        &v1,
        &v2,
        &[Val::Str("ord-1".to_string())],
        &mut ledger,
        "inst-conflict",
        None,
    );
    assert_eq!(rep_resolved.decision, RolloutDecision::Upgrade);
}

#[test]
fn m7_audit_rejects_duplicate_states_conflicting_domains_and_oob_var_indices() {
    // Duplicate state names in `state_machine`
    const DUP_STATES: &str = r#"
artifact "m7-dup-states";
semantics 1;
fuel 10000;
effect "billing.charge" external_write {
    version: 1,
    delivery: no_auto_retry,
    dedup: idempotent_by("idemp_key", 86400000),
}
workflow run(x) { return Ok(x); }
frozen_vow "vow:dup" {
    commitment state_machine("billing.charge", ["A", "A"], ["ord-1"]);
}
"#;
    let chk_dup = check_mneme(DUP_STATES);
    assert!(!chk_dup.ok, "duplicate state names must fail static check");

    // Conflicting domains for the same effect
    const CONFLICT_DOMAINS: &str = r#"
artifact "m7-conflict-domains";
semantics 1;
fuel 10000;
effect "billing.charge" external_write {
    version: 1,
    delivery: no_auto_retry,
    dedup: idempotent_by("idemp_key", 86400000),
}
workflow run(x) { return Ok(x); }
frozen_vow "vow:conflict" {
    commitment state_machine("billing.charge", ["A", "B"], ["ord-1"]);
    commitment state_machine("billing.charge", ["A", "C"], ["ord-2"]);
}
"#;
    let chk_conf = check_mneme(CONFLICT_DOMAINS);
    assert!(!chk_conf.ok, "conflicting state_machine domains must fail static check");

    // B-P2-03: Out-of-bounds retained_obs_vars / old_queryable_vars return Inconsistent (no panic)
    let vars = vec![StateVarSpec {
        effect: EffectId("billing.charge".to_string()),
        item_key: "ord-1".to_string(),
        states: vec!["NotApplied".to_string(), "Captured".to_string()],
        query_effect: None,
    }];
    let events = vec![MultiValuedFutureEvent::PerVarAction {
        event_name: "cancel".to_string(),
        var_idx: 0,
        action_by_state: vec!["NO_OP".to_string(), "REFUND".to_string()],
    }];
    assert!(matches!(
        check_l4_multivalued(&vars, &[], &events, &[99], &[], DEFAULT_MAX_MULTIVALUED_WORLDS),
        MultiValuedL4Outcome::Inconsistent { .. }
    ));
    assert!(matches!(
        check_l4_multivalued(&vars, &[], &events, &[], &[99], DEFAULT_MAX_MULTIVALUED_WORLDS),
        MultiValuedL4Outcome::Inconsistent { .. }
    ));
}

#[cfg(feature = "worker-process")]
#[test]
fn m7_audit_extract_query_fact_typed_supports_multistate_and_rejects_mismatched_key() {
    use mneme::live::{ExtractedQueryFact, extract_query_fact_typed};

    let state_rec = Val::record([
        ("item_key", Val::Str("ord-1".to_string())),
        ("state", Val::Str("Captured".to_string())),
    ]);
    assert_eq!(
        extract_query_fact_typed(&state_rec, "ord-1"),
        Ok(ExtractedQueryFact::State("Captured".to_string()))
    );

    let bin_rec = Val::record([
        ("order_id", Val::Str("ord-1".to_string())),
        ("committed", Val::Bool(true)),
    ]);
    assert_eq!(
        extract_query_fact_typed(&bin_rec, "ord-1"),
        Ok(ExtractedQueryFact::Binary(true))
    );

    let mismatch = Val::record([
        ("item_key", Val::Str("ord-999".to_string())),
        ("state", Val::Str("Captured".to_string())),
    ]);
    assert!(
        extract_query_fact_typed(&mismatch, "ord-1")
            .expect_err("mismatched item_key must fail")
            .contains("QUERY_ITEM_KEY_MISMATCH")
    );
}
