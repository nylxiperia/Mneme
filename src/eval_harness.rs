//! Empirical Agent-Oriented Language Evaluation Harness (`mneme eval-bench`).
//! Measures concrete, reproducible metrics on real `.mn` workflows vs raw CoreIR JSON:
//! 1. Byte compression vs BOTH pretty-printed AND compact CoreIR JSON (plus byte/4 token proxy)
//! 2. Lossless CST + idempotent `fmt` + semantic `content_hash()` invariance
//! 3. Typed defect interception across ALL 6 layers (Syntax/Lower, L0, L1, L2, L3, L4) WITH
//!    explicit prerequisite checks and positive controls for every probe (closes P0-07, P0-08, P2-05).

use crate::ir::{EffectId, Val};
use crate::ledger::{Ledger, PublicFactKind};
use crate::machine::{Machine, MachineError};
use crate::sim::{FaultSchedule, FaultTarget, SimHandler, SimWorld};
use crate::syntax::{check_mneme, compile_mneme, format_mneme, parse};
use crate::verify::{EpistemicContext, EvidenceLevel, RolloutDecision, verify_takeover};
use schemars::JsonSchema;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::time::Instant;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
pub struct TokenEfficiencyEntry {
    pub name: String,
    pub mn_bytes: usize,
    pub ir_json_bytes: usize,
    pub ir_json_compact_bytes: usize,
    /// Deterministic byte-based token proxy (`bytes / 4`, rounded up).
    pub mn_est_tokens: usize,
    /// Deterministic byte-based token proxy for pretty CoreIR JSON (`bytes / 4`, rounded up).
    pub ir_json_est_tokens: usize,
    /// Percentage reduction vs pretty CoreIR JSON.
    pub byte_reduction_pct: u32,
    /// Percentage reduction vs compact (whitespace-free) CoreIR JSON.
    pub compact_byte_reduction_pct: u32,
    pub fmt_idempotent: bool,
    pub hash_invariant: bool,
    pub compile_us: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
pub struct DefectProbeEntry {
    pub id: String,
    pub expected_layer: String,
    pub intercepted: bool,
    pub positive_control_passed: bool,
    pub diagnostic_excerpt: String,
    pub latency_us: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
pub struct EvalBenchReport {
    pub schema_version: String,
    pub workflows_tested: usize,
    pub total_mn_bytes: usize,
    pub total_ir_json_bytes: usize,
    pub total_ir_json_compact_bytes: usize,
    pub overall_byte_reduction_pct: u32,
    pub overall_compact_byte_reduction_pct: u32,
    pub all_fmt_idempotent_and_hash_invariant: bool,
    pub defect_probes_total: usize,
    pub defect_probes_intercepted: usize,
    pub positive_controls_total: usize,
    pub positive_controls_passed: usize,
    pub token_efficiency: Vec<TokenEfficiencyEntry>,
    pub defect_probes: Vec<DefectProbeEntry>,
}

/// Deterministic byte-based token proxy (`bytes / 4`, rounded up; not a model-specific BPE tokenizer).
fn byte_token_proxy(s: &str) -> usize {
    s.len().div_ceil(4)
}

fn pct_reduction(baseline: usize, actual: usize) -> u32 {
    if baseline > actual {
        ((baseline - actual) * 100 / baseline) as u32
    } else {
        0
    }
}

const WF_CHECKOUT_V1: &str = r#"// Mneme Checkout Release v1
artifact "eval-checkout-v1";
semantics 1;
fuel 10000;

effect "billing.query_charge" read_only { version: 1 }

effect "billing.charge" external_write {
    version: 1,
    delivery: no_auto_retry,
    dedup: idempotent_by("idempotency_key", 86400000),
    reconcile: "billing.query_charge",
    compensate: "billing.refund",
}

effect "billing.refund" external_write {
    version: 1,
    delivery: auto_retry(3, 500),
    dedup: idempotent_by("refund_key", 86400000),
}

retain_queries ["billing.query_charge"];
retain_evidence ["ord-1"];
retain_aggregate true;

pure fn charge_key(order_id) { concat("chg-", order_id) }
pure fn refund_key(order_id) { concat("ref-", order_id) }

workflow checkout(order_id) {
    let key = charge_key(order_id);
    perform @s_charge "billing.charge"(order_id, {
        order_id: order_id,
        amount: 100,
        idempotency_key: key
    }) -> out;
    match out {
        Committed(v) => return Ok(v);
        Failed(e) => return Err(e);
        Unknown(op_ref) => return Err("unknown_pending");
    }
}

on_late_event(ev, op_ref) {
    match ev {
        LateChargeSucceeded(payload) => if payload.cancelled {
            let rk = refund_key(payload.order_id);
            perform @s_refund "billing.refund"(payload.order_id, {
                order_id: payload.order_id,
                refund_key: rk
            }) -> r;
            match r {
                Committed(_) => {
                    obligation @s_settle settle(op_ref) -> _;
                    return Ok("refunded");
                }
                Failed(e) => return Err(e);
                Unknown(_) => return Err("refund_unknown");
            }
        } else {
            return Ok("kept");
        }
        _ => return Ok("ignored");
    }
}

frozen_vow "vow:eval-checkout" {
    safety at_most_once("billing.charge");
    safety no_unsettled_after_cancel("billing.charge", "billing.refund");
    safety refund_at_most_once("billing.refund");
}
"#;

const WF_CHECKOUT_V2_BROKEN_MISSED_REFUND: &str = r#"artifact "eval-checkout-v2-broken";
semantics 1;
fuel 10000;

effect "billing.query_charge" read_only { version: 1 }
effect "billing.charge" external_write {
    version: 1,
    delivery: no_auto_retry,
    dedup: idempotent_by("idempotency_key", 86400000),
    reconcile: "billing.query_charge",
    compensate: "billing.refund",
}
effect "billing.refund" external_write {
    version: 1,
    delivery: auto_retry(3, 500),
    dedup: idempotent_by("refund_key", 86400000),
}
retain_queries ["billing.query_charge"];
retain_evidence ["ord-1"];
retain_aggregate true;

pure fn charge_key(order_id) { concat("chg-", order_id) }

workflow checkout(order_id) {
    let key = charge_key(order_id);
    perform @s_charge "billing.charge"(order_id, {
        order_id: order_id,
        amount: 100,
        idempotency_key: key
    }) -> out;
    match out {
        Committed(v) => return Ok(v);
        Failed(e) => return Err(e);
        Unknown(op_ref) => return Err("unknown_pending");
    }
}

on_late_event(ev, op_ref) {
    // BUG: settles directly without reconciling or refunding!
    obligation @bad_settle settle(op_ref) -> _;
    return Ok("skipped_refund");
}

frozen_vow "vow:eval-checkout" {
    safety no_unsettled_after_cancel("billing.charge", "billing.refund");
}
"#;

const WF_RACE_COMPENSATION: &str = r#"artifact "eval-race";
semantics 1;
fuel 10000;

effect "provider.a" external_write { version: 1, dedup: transactional("a") }
effect "provider.b" external_write { version: 1, dedup: transactional("b") }

workflow dual_quote(req_id) {
    race @s_race {
        perform @s_a "provider.a"(req_id, { id: req_id }) -> ra;
        match ra {
            Committed(v) => return Ok(v);
            Failed(e) => return Err(e);
            Unknown(_) => return Err("a_unknown");
        }
    } | {
        perform @s_b "provider.b"(req_id, { id: req_id }) -> rb;
        match rb {
            Committed(v) => return Ok(v);
            Failed(e) => return Err(e);
            Unknown(_) => return Err("b_unknown");
        }
    } -> (winner, pending_refs);
    return { winner: winner, pending: len(pending_refs) };
}
"#;

const WF_BATCH_EPISTEMIC_V1: &str = r#"artifact "eval-batch-v1";
semantics 1;
fuel 10000;

effect "billing.query" read_only { version: 1 }
effect "billing.charge" external_write {
    version: 1,
    reconcile: "billing.query",
    compensate: "billing.refund",
}
effect "billing.refund" external_write { version: 1 }

retain_queries ["billing.query"];
retain_evidence [];
retain_aggregate true;

workflow batch() { return unit; }

frozen_vow "vow:batch-cancel-any" {
    commitment cancel_any("billing.charge", "billing.refund", ["i1", "i2", "i3", "i4", "i5", "i6", "i7", "i8"]);
}
"#;

const WF_BATCH_EPISTEMIC_V2_RETIRED: &str = r#"artifact "eval-batch-v2-retired";
semantics 1;
fuel 10000;

effect "billing.query" read_only { version: 1 }
effect "billing.charge" external_write {
    version: 1,
    reconcile: "billing.query",
    compensate: "billing.refund",
}
effect "billing.refund" external_write { version: 1 }

// Retires `billing.query` without migrating per-item evidence!
retain_queries [];
retain_evidence [];
retain_aggregate true;

workflow batch() { return unit; }

frozen_vow "vow:batch-cancel-any" {
    commitment cancel_any("billing.charge", "billing.refund", ["i1", "i2", "i3", "i4", "i5", "i6", "i7", "i8"]);
}
"#;

struct StaticProbeSpec {
    id: &'static str,
    layer: &'static str,
    expect_lower_diag: bool,
    expected_substr: &'static str,
    broken_src: &'static str,
    control_src: &'static str,
}

fn layer_incompatible(report: &crate::verify::VerificationReport, layer: &str) -> Option<String> {
    report.layers.iter().find_map(|l| {
        if l.layer == layer
            && let EvidenceLevel::Incompatible { reason } = &l.evidence
        {
            Some(reason.clone())
        } else {
            None
        }
    })
}

fn layer_compatible(report: &crate::verify::VerificationReport, layer: &str) -> bool {
    report.layers.iter().any(|l| {
        l.layer == layer
            && matches!(
                l.evidence,
                EvidenceLevel::Proved
                    | EvidenceLevel::Bounded { .. }
                    | EvidenceLevel::Replayed { .. }
            )
    })
}

pub fn run_eval_benchmark() -> EvalBenchReport {
    let workflows = [
        ("checkout_v1", WF_CHECKOUT_V1),
        ("race_compensation", WF_RACE_COMPENSATION),
        ("batch_epistemic_v1", WF_BATCH_EPISTEMIC_V1),
        ("batch_epistemic_v2", WF_BATCH_EPISTEMIC_V2_RETIRED),
    ];

    let mut token_efficiency = Vec::new();
    let mut total_mn_bytes = 0usize;
    let mut total_ir_json_bytes = 0usize;
    let mut total_ir_json_compact_bytes = 0usize;
    let mut all_fmt_ok = true;

    for (name, src) in workflows {
        let t0 = Instant::now();
        let prog = compile_mneme(src).expect("benchmark workflow must compile");
        let compile_us = t0.elapsed().as_micros() as u64;

        let ir_json = serde_json::to_string_pretty(&prog).unwrap_or_default();
        let ir_json_compact = serde_json::to_string(&prog).unwrap_or_default();
        let parsed = parse(src);
        let lossless = parsed.root.text() == src;
        let fmt1 = format_mneme(src).unwrap_or_default();
        let fmt2 = format_mneme(&fmt1).unwrap_or_default();
        let fmt_idempotent = lossless && !fmt1.is_empty() && fmt1 == fmt2;
        let hash_invariant = compile_mneme(&fmt1)
            .map(|p2| p2.content_hash() == prog.content_hash())
            .unwrap_or(false);
        if !fmt_idempotent || !hash_invariant {
            all_fmt_ok = false;
        }

        let mn_bytes = src.len();
        let ir_json_bytes = ir_json.len();
        let ir_json_compact_bytes = ir_json_compact.len();
        total_mn_bytes += mn_bytes;
        total_ir_json_bytes += ir_json_bytes;
        total_ir_json_compact_bytes += ir_json_compact_bytes;

        token_efficiency.push(TokenEfficiencyEntry {
            name: name.to_string(),
            mn_bytes,
            ir_json_bytes,
            ir_json_compact_bytes,
            mn_est_tokens: byte_token_proxy(src),
            ir_json_est_tokens: byte_token_proxy(&ir_json),
            byte_reduction_pct: pct_reduction(ir_json_bytes, mn_bytes),
            compact_byte_reduction_pct: pct_reduction(ir_json_compact_bytes, mn_bytes),
            fmt_idempotent,
            hash_invariant,
            compile_us,
        });
    }

    let mut defect_probes = Vec::new();

    // Static / Syntax / Lower probes (1..8) — each verified for EXACT layer, exact error substring,
    // AND passing minimal positive control (P0-07!).
    let static_specs = [
        StaticProbeSpec {
            id: "dropped_unknown_arm",
            layer: "Static/L0",
            expect_lower_diag: false,
            expected_substr: "Wildcard/Var arm precedes complete 3-way Outcome match",
            broken_src: r#"artifact "a"; effect "e" external_write {} workflow w() { perform @s "e"("k", unit) -> x; match x { Committed(v) => return v; _ => return unit; } }"#,
            control_src: r#"artifact "a"; effect "e" external_write {} workflow w() { perform @s "e"("k", unit) -> x; match x { Committed(v) => return v; Failed(e) => return e; Unknown(_) => return unit; } }"#,
        },
        StaticProbeSpec {
            id: "outcome_self_shadow_bool",
            layer: "Static/L0",
            expect_lower_diag: false,
            expected_substr: "shadows an unhandled Outcome without matching it",
            broken_src: r#"artifact "a"; effect "e" external_write {} workflow w() { perform @s "e"("k", unit) -> x; let x = x == x; match x { Committed(_) => return 1; Failed(_) => return 2; Unknown(_) => return 3; _ => return 4; } }"#,
            control_src: r#"artifact "a"; effect "e" external_write {} workflow w() { perform @s "e"("k", unit) -> x; match x { Committed(_) => return 1; Failed(_) => return 2; Unknown(_) => return 3; } }"#,
        },
        StaticProbeSpec {
            id: "try_swallows_outcome",
            layer: "Static/L0",
            expect_lower_diag: false,
            expected_substr: "TryResult (`?`) cannot operate on or wrap an external Outcome",
            broken_src: r#"artifact "a"; effect "e" external_write {} workflow w() { perform @s "e"("k", unit) -> x; try y = x; return y; }"#,
            control_src: r#"artifact "a"; effect "e" external_write {} workflow w() { perform @s "e"("k", unit) -> x; match x { Committed(v) => return v; Failed(e) => return e; Unknown(_) => return unit; } }"#,
        },
        StaticProbeSpec {
            id: "u32_contract_version_truncation",
            layer: "Syntax/Lower",
            expect_lower_diag: true,
            expected_substr: "exceeds u32::MAX",
            broken_src: r#"artifact "a"; effect "e" read_only { version: 4294967298 } workflow w() { return unit; }"#,
            control_src: r#"artifact "a"; effect "e" read_only { version: 2 } workflow w() { return unit; }"#,
        },
        StaticProbeSpec {
            id: "duplicate_dedup_override",
            layer: "Syntax/Lower",
            expect_lower_diag: true,
            expected_substr: "duplicate `dedup` field",
            broken_src: r#"artifact "a"; effect "e" external_write { dedup: transactional("pay"), dedup: none } workflow w() { return unit; }"#,
            control_src: r#"artifact "a"; effect "e" external_write { dedup: transactional("pay") } workflow w() { return unit; }"#,
        },
        StaticProbeSpec {
            id: "constructor_arity_mismatch",
            layer: "Syntax/Lower",
            expect_lower_diag: true,
            expected_substr: "`Ok(...)` requires exactly 1 argument",
            broken_src: r#"artifact "a"; workflow w() { return Ok(1, 2); }"#,
            control_src: r#"artifact "a"; workflow w() { return Ok(1); }"#,
        },
        StaticProbeSpec {
            id: "readonly_used_as_compensate",
            layer: "Static/L0",
            expect_lower_diag: false,
            expected_substr: "Compensate effect `q` must be an ExternalWrite contract",
            broken_src: r#"artifact "a"; effect "q" read_only {} workflow w() { return unit; } on_late_event(ev, op) { obligation @c compensate(op, "q", "k", unit) -> _; return unit; }"#,
            control_src: r#"artifact "a"; effect "q" external_write {} workflow w() { return unit; } on_late_event(ev, op) { obligation @c compensate(op, "q", "k", unit) -> _; return unit; }"#,
        },
        StaticProbeSpec {
            id: "unresolved_pure_fn_hallucination",
            layer: "Static/L0",
            expect_lower_diag: false,
            expected_substr: "calls undeclared pure fn `hallucinated_helper`",
            broken_src: r#"artifact "a"; workflow w() { return hallucinated_helper(42); }"#,
            control_src: r#"artifact "a"; pure fn hallucinated_helper(x) { x } workflow w() { return hallucinated_helper(42); }"#,
        },
    ];

    for spec in static_specs {
        let t0 = Instant::now();
        let rep = check_mneme(spec.broken_src);
        let ctrl = check_mneme(spec.control_src);
        let (intercepted, excerpt) = if spec.expect_lower_diag {
            let hit = rep
                .diagnostics
                .iter()
                .find(|d| d.phase == "lower" && d.message.contains(spec.expected_substr));
            (
                !rep.ok && hit.is_some(),
                hit.map(|d| d.message.clone()).unwrap_or_default(),
            )
        } else {
            let hit = rep
                .static_validation_errors
                .iter()
                .find(|m| m.contains(spec.expected_substr));
            (
                !rep.ok && rep.diagnostics.is_empty() && hit.is_some(),
                hit.cloned().unwrap_or_default(),
            )
        };
        defect_probes.push(DefectProbeEntry {
            id: spec.id.to_string(),
            expected_layer: spec.layer.to_string(),
            intercepted,
            positive_control_passed: ctrl.ok,
            diagnostic_excerpt: excerpt,
            latency_us: t0.elapsed().as_micros() as u64,
        });
    }

    // Probe 9: Replay/L1 — silent read-only input mutation on reused key (+ distinct-key positive control)
    {
        let t0 = Instant::now();
        let broken_src = r#"artifact "a"; effect "e" external_write {} effect "q" read_only {} retain_queries ["q"]; workflow w() { perform @s "e"("A", unit) -> x; match x { Committed(_) => { perform @a "q"("K", { target_effect: "e", key: "A" }) -> a; perform @b "q"("K", { target_effect: "e", key: "B" }) -> b; return [a, b]; } Failed(_) => return 2; Unknown(_) => return 3; } }"#;
        let ctrl_src = broken_src.replace(r#"perform @b "q"("K""#, r#"perform @b "q"("K2""#);
        let prog = compile_mneme(broken_src).expect("compile ro probe");
        let mut ledger = Ledger::open_in_memory().expect("mem");
        ledger.create_instance_for_program("eval-ro", &prog, 1000).expect("c");
        let mut world = SimWorld::new(1000);
        let res = {
            let mut h = SimHandler::new("eval-ro", 1, &mut ledger, &mut world);
            let mut m = Machine::new(&prog, &mut h);
            m.run_workflow(vec![])
        };
        let intercepted = matches!(res, Err(MachineError::ReplayInputDivergence { .. }));

        let ctrl_prog = compile_mneme(&ctrl_src).expect("compile ro ctrl");
        let mut ctrl_ledger = Ledger::open_in_memory().expect("mem ctrl");
        ctrl_ledger
            .create_instance_for_program("eval-ro-ctrl", &ctrl_prog, 1000)
            .expect("c");
        let mut ctrl_world = SimWorld::new(1000);
        let ctrl_ok = {
            let mut h = SimHandler::new("eval-ro-ctrl", 1, &mut ctrl_ledger, &mut ctrl_world);
            let mut m = Machine::new(&ctrl_prog, &mut h);
            m.run_workflow(vec![]).is_ok()
        };
        defect_probes.push(DefectProbeEntry {
            id: "readonly_key_reuse_divergence".to_string(),
            expected_layer: "Replay/L1".to_string(),
            intercepted,
            positive_control_passed: ctrl_ok,
            diagnostic_excerpt: format!("{res:?}"),
            latency_us: t0.elapsed().as_micros() as u64,
        });
    }

    // Probe 10: DST/L3 — missed refund on broken `.mn` v2 takeover (+ safe v2 positive control, P0-07!)
    {
        let t0 = Instant::now();
        let v1 = compile_mneme(WF_CHECKOUT_V1).expect("v1");
        let v2_broken = compile_mneme(WF_CHECKOUT_V2_BROKEN_MISSED_REFUND).expect("v2");
        let v2_safe =
            compile_mneme(&WF_CHECKOUT_V1.replace("eval-checkout-v1", "eval-checkout-v2-safe"))
                .expect("v2 safe");
        let mut ledger = Ledger::open_in_memory().expect("mem");
        ledger.create_instance_for_program("eval-l3", &v1, 1000).expect("c");
        let mut world = SimWorld::new(1000);
        let mut faults = FaultSchedule::default();
        faults
            .drop_receipt_after_commit
            .insert(FaultTarget::new("billing.charge", "ord-1", 1));
        world.faults = faults;
        let run_ok = {
            let mut h = SimHandler::new("eval-l3", 1, &mut ledger, &mut world);
            let mut m = Machine::new(&v1, &mut h);
            m.run_workflow(vec![Val::Str("ord-1".to_string())]).is_ok()
        };
        let report = verify_takeover(
            &v1,
            &v2_broken,
            &[Val::Str("ord-1".to_string())],
            &mut ledger,
            "eval-l3",
            None,
        );
        let l3_reason = layer_incompatible(&report, "L3_FrozenSafety");
        let intercepted = run_ok
            && layer_compatible(&report, "L1_Replay")
            && layer_compatible(&report, "L2_ObligationConservation")
            && report.l2_unsettled_obligations >= 1
            && report.l3_fault_scenarios_run > 0
            && l3_reason
                .as_deref()
                .is_some_and(|r| r.contains("MISSED_REFUND"))
            && matches!(report.decision, RolloutDecision::Reject { .. });

        let ctrl_report = verify_takeover(
            &v1,
            &v2_safe,
            &[Val::Str("ord-1".to_string())],
            &mut ledger,
            "eval-l3",
            None,
        );
        let ctrl_ok = matches!(ctrl_report.decision, RolloutDecision::Upgrade);
        defect_probes.push(DefectProbeEntry {
            id: "missed_refund_takeover_l3".to_string(),
            expected_layer: "DST/L3".to_string(),
            intercepted,
            positive_control_passed: ctrl_ok,
            diagnostic_excerpt: l3_reason.unwrap_or_else(|| format!("{:?}", report.decision)),
            latency_us: t0.elapsed().as_micros() as u64,
        });
    }

    // Probe 11: Epistemic/L4 — 8-choose-4 query retirement epistemic loss (+ retained-query positive control)
    {
        let t0 = Instant::now();
        let v1 = compile_mneme(WF_BATCH_EPISTEMIC_V1).expect("b1");
        let v2_retired = compile_mneme(WF_BATCH_EPISTEMIC_V2_RETIRED).expect("b2");
        let v2_kept = compile_mneme(&WF_BATCH_EPISTEMIC_V1.replace("eval-batch-v1", "eval-batch-v2-kept"))
            .expect("b2 kept");
        let mut ledger = Ledger::open_in_memory().expect("mem");
        ledger.create_instance_for_program("eval-l4", &v1, 1000).expect("c");
        ledger
            .record_public_fact(
                "eval-l4",
                1,
                None,
                Some(&EffectId("billing.charge".to_string())),
                PublicFactKind::AggregateObservation,
                &Val::record([("succeeded_count", Val::Int(4)), ("total_items", Val::Int(8))]),
                1001,
            )
            .expect("agg");
        let ctx = EpistemicContext {
            target_effect: EffectId("billing.charge".to_string()),
            query_effect: EffectId("billing.query".to_string()),
            item_keys: (1..=8).map(|i| format!("i{i}")).collect(),
            exact_committed_count: Some(4),
            ledger_item_facts: BTreeMap::new(),
            max_exact_worlds: 4_096,
        };
        let report = verify_takeover(&v1, &v2_retired, &[], &mut ledger, "eval-l4", Some(&ctx));
        let witness_ok = report.epistemic_witness.as_ref().is_some_and(|w| {
            w.future_event == "cancel(i1)"
                && w.indistinguishable_world_count == 70
                && w.additional_bits_required == 7
        });
        let l4_reason = layer_incompatible(&report, "L4_EpistemicConservation");
        let intercepted = layer_compatible(&report, "L1_Replay")
            && layer_compatible(&report, "L2_ObligationConservation")
            && layer_compatible(&report, "L3_FrozenSafety")
            && l4_reason
                .as_deref()
                .is_some_and(|r| r.contains("L4_EPISTEMIC_LOSS"))
            && matches!(
                report.decision,
                RolloutDecision::Reject { .. } | RolloutDecision::Migrate { .. }
            )
            && witness_ok;

        let ctrl_report = verify_takeover(&v1, &v2_kept, &[], &mut ledger, "eval-l4", Some(&ctx));
        let ctrl_ok = matches!(ctrl_report.decision, RolloutDecision::Upgrade);
        let excerpt = report
            .epistemic_witness
            .as_ref()
            .map(|w| {
                format!(
                    "event={} worlds={} bits={}",
                    w.future_event, w.indistinguishable_world_count, w.additional_bits_required
                )
            })
            .unwrap_or_else(|| format!("{:?}", report.decision));
        defect_probes.push(DefectProbeEntry {
            id: "epistemic_retirement_loss_8c4_l4".to_string(),
            expected_layer: "Epistemic/L4".to_string(),
            intercepted,
            positive_control_passed: ctrl_ok,
            diagnostic_excerpt: excerpt,
            latency_us: t0.elapsed().as_micros() as u64,
        });
    }

    // Probe 12: Obligation/L2 — REAL end-to-end `verify_takeover` catching dead duplicate arm in `on_late_event` (P0-08!)
    {
        let t0 = Instant::now();
        let v1_src = r#"artifact "eval-l2-v1";
effect "e" external_write { version: 1, dedup: transactional("e") }
workflow w(k) {
    perform @s "e"(k, { key: k }) -> out;
    match out {
        Committed(v) => return Ok(v);
        Failed(e) => return Err(e);
        Unknown(_) => return Err("pending");
    }
}
on_late_event(ev, op) {
    obligation @st settle(op) -> _;
    return Ok("settled");
}
"#;
        let v2_broken_src = r#"artifact "eval-l2-v2-dead-arm";
effect "e" external_write { version: 1, dedup: transactional("e") }
workflow w(k) {
    perform @s "e"(k, { key: k }) -> out;
    match out {
        Committed(v) => return Ok(v);
        Failed(e) => return Err(e);
        Unknown(_) => return Err("pending");
    }
}
on_late_event(ev, op) {
    match ev {
        Committed(_) => return unit;
        Committed(_) => { obligation @st settle(op) -> x; return x; }
        Failed(_) => return unit;
        Unknown(_) => return unit;
        _ => return unit;
    }
}
"#;
        let v2_safe_src = v1_src.replace("eval-l2-v1", "eval-l2-v2-safe");

        let v1 = compile_mneme(v1_src).expect("l2 v1");
        let v2_broken = compile_mneme(v2_broken_src).expect("l2 v2 broken");
        let v2_safe = compile_mneme(&v2_safe_src).expect("l2 v2 safe");

        let mut ledger = Ledger::open_in_memory().expect("mem");
        ledger.create_instance_for_program("eval-l2", &v1, 1000).expect("c");
        let mut world = SimWorld::new(1000);
        world
            .faults
            .drop_receipt_after_commit
            .insert(FaultTarget::new("e", "k1", 1));
        let run_ok = {
            let mut h = SimHandler::new("eval-l2", 1, &mut ledger, &mut world);
            let mut m = Machine::new(&v1, &mut h);
            m.run_workflow(vec![Val::Str("k1".to_string())]).is_ok()
        };

        let report = verify_takeover(
            &v1,
            &v2_broken,
            &[Val::Str("k1".to_string())],
            &mut ledger,
            "eval-l2",
            None,
        );
        let l2_reason = layer_incompatible(&report, "L2_ObligationConservation");
        let intercepted = run_ok
            && layer_compatible(&report, "L1_Replay")
            && report.l1_replayed_ops >= 1
            && report.l2_unsettled_obligations >= 1
            && l2_reason
                .as_deref()
                .is_some_and(|r| r.contains("L2_NOOP_OR_MISSING_LATE_HANDLER"))
            && matches!(report.decision, RolloutDecision::Reject { .. });

        let ctrl_report = verify_takeover(
            &v1,
            &v2_safe,
            &[Val::Str("k1".to_string())],
            &mut ledger,
            "eval-l2",
            None,
        );
        let ctrl_ok = matches!(ctrl_report.decision, RolloutDecision::Upgrade);
        defect_probes.push(DefectProbeEntry {
            id: "shadowed_outcome_arm_l2".to_string(),
            expected_layer: "Obligation/L2".to_string(),
            intercepted,
            positive_control_passed: ctrl_ok,
            diagnostic_excerpt: l2_reason.unwrap_or_else(|| format!("{:?}", report.decision)),
            latency_us: t0.elapsed().as_micros() as u64,
        });
    }

    let defect_probes_total = defect_probes.len();
    let defect_probes_intercepted = defect_probes.iter().filter(|p| p.intercepted).count();
    let positive_controls_total = defect_probes.len();
    let positive_controls_passed = defect_probes
        .iter()
        .filter(|p| p.positive_control_passed)
        .count();

    EvalBenchReport {
        schema_version: "mneme.eval_bench.v1".to_string(),
        workflows_tested: token_efficiency.len(),
        total_mn_bytes,
        total_ir_json_bytes,
        total_ir_json_compact_bytes,
        overall_byte_reduction_pct: pct_reduction(total_ir_json_bytes, total_mn_bytes),
        overall_compact_byte_reduction_pct: pct_reduction(
            total_ir_json_compact_bytes,
            total_mn_bytes,
        ),
        all_fmt_idempotent_and_hash_invariant: all_fmt_ok,
        defect_probes_total,
        defect_probes_intercepted,
        positive_controls_total,
        positive_controls_passed,
        token_efficiency,
        defect_probes,
    }
}
