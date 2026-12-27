//! M3 5-Entry Deterministic Agent Protocol & JSON Schema Surface:
//! 1. `explain --slice [--retirement <effect_id>]` — token-budgeted semantic slice & retirement radar
//! 2. `patch` — atomic AST/contract semantic patch with `semantic_diff` + BLAKE3 `receipts` + static guard
//! 3. `verify` — L0–L4 cross-version takeover verification (with symbolic `oxidd` L4 up to N=256!)
//! 4. `simulate` — deterministic DST fault injection against SQLite WAL + SimWorld
//! 5. `blame` — causal journal attribution linking unsettled/conflicted obligations to epochs & attempts

use crate::ir::{
    ArtifactId, EffectContract, EffectId, FrozenVow, FutureCommitment, LateEventHandler, Program,
    SafetyTemplate, Val,
};
use crate::ledger::{
    ExternalFactStatus, JournalEventType, Ledger, LedgerError, ObligationState,
};
use crate::machine::Machine;
use crate::sim::{FaultSchedule, SimHandler, SimWorld};
use schemars::JsonSchema;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

// =========================================================================
// 1. `mneme explain --slice [--retirement <effect_id>]`
// =========================================================================

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
pub struct ObligationSlice {
    pub op_key: String,
    pub effect_id: String,
    pub state: ObligationState,
    pub external_status: ExternalFactStatus,
    pub contract_ver: u32,
    pub dedup_expires_ms: Option<u64>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
pub struct RetirementRadar {
    pub target_effect: String,
    pub direct_unsettled_obligations: Vec<String>,
    pub reconcile_dependent_obligations: Vec<String>,
    pub compensate_dependent_obligations: Vec<String>,
    pub dependent_safety_templates: Vec<String>,
    pub dependent_future_commitments: Vec<String>,
    pub safe_to_retire_without_migration: bool,
    pub recommended_action: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
pub struct ExplainSliceReport {
    pub schema_version: String,
    pub artifact_id: String,
    pub artifact_content_hash: String,
    pub core_semantics_ver: u32,
    pub workflow_name: String,
    pub workflow_params: Vec<String>,
    pub contracts: Vec<EffectContract>,
    pub retained_queries: Vec<String>,
    pub retained_evidence_keys: Vec<String>,
    pub retains_aggregate_summary: bool,
    pub late_handler_reachable_disposition: bool,
    pub unknown_recovery_reachable_disposition: bool,
    pub static_validation_errors: Vec<String>,
    pub unsettled_obligations: Vec<ObligationSlice>,
    pub retirement_radar: Option<RetirementRadar>,
}

pub fn run_explain_slice(
    prog: &Program,
    ledger: Option<&Ledger>,
    instance_id: Option<&str>,
    retirement_effect: Option<&EffectId>,
) -> Result<ExplainSliceReport, LedgerError> {
    let static_validation_errors = prog.static_validate().err().unwrap_or_default();

    let (obligations, effective_vow) = match (ledger, instance_id) {
        (Some(l), Some(inst)) => {
            let inst_row = l.get_instance(inst)?;
            let persisted_vow: FrozenVow = serde_json::from_str(&inst_row.cumulative_vow_json)?;
            let obls = l.list_obligations(inst)?;
            (obls, persisted_vow.merge(&prog.frozen_vow))
        }
        (None, None) => (Vec::new(), prog.frozen_vow.clone()),
        _ => {
            return Err(LedgerError::InvalidTransition(
                "EXPLAIN_ARG_MISMATCH: --ledger and --instance must be provided together".to_string(),
            ));
        }
    };

    let unsettled_obligations: Vec<ObligationSlice> = obligations
        .iter()
        .filter(|o| o.state.is_unsettled())
        .map(|o| ObligationSlice {
            op_key: o.operation_id.canonical_key(),
            effect_id: o.effect_id.0.clone(),
            state: o.state.clone(),
            external_status: o.external_status.clone(),
            contract_ver: o.contract_ver,
            dedup_expires_ms: o.dedup_expires_ms,
        })
        .collect();

    let retirement_radar = retirement_effect.map(|target| {
        let mut direct = Vec::new();
        let mut reconcile_dep = Vec::new();
        let mut compensate_dep = Vec::new();

        for o in obligations.iter().filter(|o| o.state.is_unsettled()) {
            let key = o.operation_id.canonical_key();
            if o.effect_id == *target {
                direct.push(key.clone());
            }
            if let Some(c) = prog.contracts.get(&o.effect_id) {
                if c.reconcile.as_ref() == Some(target) {
                    reconcile_dep.push(key.clone());
                }
                if c.compensate.as_ref() == Some(target) {
                    compensate_dep.push(key);
                }
            }
        }

        let mut dep_safety = Vec::new();
        for s in &effective_vow.safety_templates {
            let matches = match s {
                SafetyTemplate::AtMostOnceCommit { effect }
                | SafetyTemplate::NoBlindRetryAfterDedupExpiry { effect } => effect == target,
                SafetyTemplate::NoUnsettledChargeAfterCancel {
                    charge_effect,
                    refund_effect,
                } => charge_effect == target || refund_effect == target,
                SafetyTemplate::RefundAtMostOncePerCharge { refund_effect } => {
                    refund_effect == target
                }
            };
            if matches {
                dep_safety.push(format!("{s:?}"));
            }
        }

        let mut dep_future = Vec::new();
        for f in &effective_vow.future_commitments {
            let matches = match f {
                FutureCommitment::CancelAnyItem {
                    charge_effect,
                    refund_effect,
                    ..
                }
                | FutureCommitment::CancelSpecificItems {
                    charge_effect,
                    refund_effect,
                    ..
                } => {
                    charge_effect == target
                        || refund_effect == target
                        || prog
                            .contracts
                            .get(charge_effect)
                            .and_then(|c| c.reconcile.as_ref())
                            == Some(target)
                }
                FutureCommitment::AggregateOnly { charge_effect } => {
                    charge_effect == target
                        || prog
                            .contracts
                            .get(charge_effect)
                            .and_then(|c| c.reconcile.as_ref())
                            == Some(target)
                }
                FutureCommitment::MultiStateLifecycle { effect, .. } => {
                    effect == target
                        || prog
                            .contracts
                            .get(effect)
                            .and_then(|c| c.reconcile.as_ref())
                            == Some(target)
                }
                FutureCommitment::CrossEffectCoupled {
                    lhs_effect,
                    rhs_effect,
                    ..
                } => {
                    lhs_effect == target
                        || rhs_effect == target
                        || prog
                            .contracts
                            .get(lhs_effect)
                            .and_then(|c| c.reconcile.as_ref())
                            == Some(target)
                        || prog
                            .contracts
                            .get(rhs_effect)
                            .and_then(|c| c.reconcile.as_ref())
                            == Some(target)
                }
            };
            if matches {
                dep_future.push(format!("{f:?}"));
            }
        }

        let safe = direct.is_empty()
            && reconcile_dep.is_empty()
            && compensate_dep.is_empty()
            && dep_safety.is_empty()
            && dep_future.is_empty();
        let recommended_action = if safe {
            format!("SAFE_TO_RETIRE: no unsettled obligations, safety templates, or future commitments depend on `{}`", target.0)
        } else if !reconcile_dep.is_empty() || !dep_future.is_empty() {
            format!(
                "RUN_VERIFY_FOR_PREFETCH_MIGRATION: `{}` backs active reconciliation/epistemic commitments; run `mneme verify` to synthesize minimal pre-fetch plan before retiring",
                target.0
            )
        } else if !dep_safety.is_empty() && direct.is_empty() && compensate_dep.is_empty() {
            format!(
                "BLOCK_RETIREMENT: {} cumulative frozen safety template(s) still reference `{}`; preserve contract or prove vacuous retirement",
                dep_safety.len(),
                target.0
            )
        } else {
            format!(
                "BLOCK_RETIREMENT: settle/compensate {} direct/compensation unsettled obligation(s) referencing `{}` first",
                direct.len() + compensate_dep.len(),
                target.0
            )
        };

        RetirementRadar {
            target_effect: target.0.clone(),
            direct_unsettled_obligations: direct,
            reconcile_dependent_obligations: reconcile_dep,
            compensate_dependent_obligations: compensate_dep,
            dependent_safety_templates: dep_safety,
            dependent_future_commitments: dep_future,
            safe_to_retire_without_migration: safe,
            recommended_action,
        }
    });

    Ok(ExplainSliceReport {
        schema_version: "mneme.explain.v1".to_string(),
        artifact_id: prog.artifact_id.0.clone(),
        artifact_content_hash: prog.content_hash(),
        core_semantics_ver: prog.core_semantics_ver,
        workflow_name: prog.workflow.name.clone(),
        workflow_params: prog.workflow.params.clone(),
        contracts: prog.contracts.values().cloned().collect(),
        retained_queries: prog.retained_queries.iter().map(|e| e.0.clone()).collect(),
        retained_evidence_keys: prog.retained_evidence_keys.iter().cloned().collect(),
        retains_aggregate_summary: prog.retains_aggregate_summary,
        late_handler_reachable_disposition: prog
            .workflow
            .on_late_event
            .as_ref()
            .is_some_and(|h| h.has_reachable_actionable_disposition(&prog.contracts)),
        unknown_recovery_reachable_disposition: prog
            .workflow
            .on_unknown_recovery
            .as_ref()
            .is_some_and(|h| h.has_reachable_actionable_disposition(&prog.contracts)),
        static_validation_errors,
        unsettled_obligations,
        retirement_radar,
    })
}

// =========================================================================
// 2. `mneme patch` (Atomic Semantic Patch with Diff + BLAKE3 Receipt)
// =========================================================================

fn deserialize_patch_opt<'de, T, D>(deserializer: D) -> Result<Option<Option<T>>, D::Error>
where
    T: Deserialize<'de>,
    D: serde::Deserializer<'de>,
{
    Option::<T>::deserialize(deserializer).map(Some)
}

#[derive(Debug, Clone, Default, Serialize, Deserialize, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct PatchSpec {
    #[serde(default)]
    pub new_artifact_id: Option<String>,
    #[serde(default)]
    pub add_retained_queries: Vec<EffectId>,
    #[serde(default)]
    pub remove_retained_queries: Vec<EffectId>,
    #[serde(default)]
    pub add_retained_evidence_keys: Vec<String>,
    #[serde(default)]
    pub remove_retained_evidence_keys: Vec<String>,
    #[serde(default)]
    pub set_retains_aggregate_summary: Option<bool>,
    #[serde(default)]
    pub upsert_contracts: Vec<EffectContract>,
    #[serde(default)]
    pub remove_contracts: Vec<EffectId>,
    #[serde(default, skip_serializing_if = "Option::is_none", deserialize_with = "deserialize_patch_opt")]
    #[schemars(with = "Option<LateEventHandler>")]
    pub set_on_late_event: Option<Option<LateEventHandler>>,
    #[serde(default, skip_serializing_if = "Option::is_none", deserialize_with = "deserialize_patch_opt")]
    #[schemars(with = "Option<LateEventHandler>")]
    pub set_on_unknown_recovery: Option<Option<LateEventHandler>>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
pub struct PatchReceipt {
    pub schema_version: String,
    pub before_artifact_id: String,
    pub after_artifact_id: String,
    pub before_content_hash: String,
    pub after_content_hash: String,
    pub semantic_diff: Vec<String>,
    pub validated: bool,
}

pub fn apply_semantic_patch(
    prog: &Program,
    spec: &PatchSpec,
) -> Result<(Program, PatchReceipt), Vec<String>> {
    let before_artifact_id = prog.artifact_id.0.clone();
    let before_content_hash = prog.content_hash();
    let mut next = prog.clone();
    let mut diff = Vec::new();

    if let Some(ref new_id) = spec.new_artifact_id {
        diff.push(format!("artifact_id: `{}` -> `{new_id}`", next.artifact_id.0));
        next.artifact_id = ArtifactId(new_id.clone());
    }
    for q in &spec.add_retained_queries {
        if next.retained_queries.insert(q.clone()) {
            diff.push(format!("+retained_query `{}`", q.0));
        }
    }
    for q in &spec.remove_retained_queries {
        if next.retained_queries.remove(q) {
            diff.push(format!("-retained_query `{}`", q.0));
        }
    }
    for k in &spec.add_retained_evidence_keys {
        if next.retained_evidence_keys.insert(k.clone()) {
            diff.push(format!("+retained_evidence_key `{k}`"));
        }
    }
    for k in &spec.remove_retained_evidence_keys {
        if next.retained_evidence_keys.remove(k) {
            diff.push(format!("-retained_evidence_key `{k}`"));
        }
    }
    if let Some(b) = spec.set_retains_aggregate_summary
        && next.retains_aggregate_summary != b
    {
        diff.push(format!(
            "retains_aggregate_summary: {} -> {b}",
            next.retains_aggregate_summary
        ));
        next.retains_aggregate_summary = b;
    }
    for c in &spec.upsert_contracts {
        let existed = next.contracts.insert(c.id.clone(), c.clone()).is_some();
        let verb = if existed { "update" } else { "add" };
        diff.push(format!("{verb}_contract `{}` v{}", c.id.0, c.version));
    }
    for id in &spec.remove_contracts {
        if next.contracts.remove(id).is_some() {
            diff.push(format!("-contract `{}`", id.0));
        }
    }
    if let Some(ref lh) = spec.set_on_late_event {
        next.workflow.on_late_event = lh.clone();
        diff.push(format!("set_on_late_event: some={}", lh.is_some()));
    }
    if let Some(ref ur) = spec.set_on_unknown_recovery {
        next.workflow.on_unknown_recovery = ur.clone();
        diff.push(format!("set_on_unknown_recovery: some={}", ur.is_some()));
    }

    // Atomic validation guard: refuse to emit invalid Program!
    next.static_validate()?;

    let receipt = PatchReceipt {
        schema_version: "mneme.patch.v1".to_string(),
        before_artifact_id,
        after_artifact_id: next.artifact_id.0.clone(),
        before_content_hash,
        after_content_hash: next.content_hash(),
        semantic_diff: diff,
        validated: true,
    };
    Ok((next, receipt))
}

// =========================================================================
// 4. `mneme simulate` (Deterministic DST Run into SQLite WAL)
// =========================================================================

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
pub struct SimulateReport {
    pub schema_version: String,
    pub instance_id: String,
    pub artifact_id: String,
    pub value: Val,
    pub trace_hash: String,
    pub fuel_used: u64,
    pub fault_hits: usize,
    pub external_commits: BTreeMap<String, u32>,
    pub unsettled_obligations: usize,
}

pub fn run_simulate_cli(
    prog: &Program,
    ledger: &mut Ledger,
    instance_id: &str,
    args: Vec<Val>,
    mut faults: FaultSchedule,
    now_ms: u64,
) -> Result<SimulateReport, String> {
    // Prevent caller-forged fault hit telemetry (closes M3 Severe P1!)
    faults.hit_counts.clear();

    // Read & verify instance ONCE so concurrent CAS upgrade cannot create a TOCTOU mismatch
    // between validated V1 program and V2 fencing_epoch (closes P0!).
    let (inst, existed) = match ledger.get_instance(instance_id) {
        Ok(existing) => {
            let expected_hash = prog.content_hash();
            if existing.artifact_id != prog.artifact_id
                || existing.artifact_content_hash.is_empty()
                || existing.artifact_content_hash != expected_hash
            {
                return Err(format!(
                    "SIMULATE_ARTIFACT_MISMATCH: existing instance `{instance_id}` is bound to `{}` (hash={}), refusing to simulate `{}` (hash={expected_hash})",
                    existing.artifact_id.0, existing.artifact_content_hash, prog.artifact_id.0
                ));
            }
            (existing, true)
        }
        Err(LedgerError::NotFound(_)) => {
            let created = ledger
                .create_instance_for_program(instance_id, prog, now_ms)
                .map_err(|e| format!("create_instance error: {e:?}"))?;
            (created, false)
        }
        Err(e) => {
            return Err(format!("get_instance error: {e:?}"));
        }
    };

    let mut world = SimWorld::new(now_ms);
    for q in &prog.retained_queries {
        world.queryable_effects.insert(q.clone());
    }
    if existed {
        // Rehydrate external world state from ledger so resuming an existing instance never writes
        // false-negative reconciliation evidence (closes M3 P0!).
        world
            .rehydrate_worst_case_from_ledger(ledger, instance_id)
            .map_err(|e| format!("rehydrate_from_ledger error: {e:?}"))?;
    }
    world.faults = faults;

    let run = {
        let mut sim = SimHandler::new(instance_id, inst.fencing_epoch, ledger, &mut world);
        let mut machine = Machine::new(prog, &mut sim);
        machine
            .run_workflow(args)
            .map_err(|e| format!("simulate execution error: {e:?}"))?
    };

    let obls = ledger
        .list_obligations(instance_id)
        .map_err(|e| format!("list_obligations error: {e:?}"))?;
    let unsettled_obligations = obls.iter().filter(|o| o.state.is_unsettled()).count();
    let external_commits = world
        .committed_counts
        .into_iter()
        .map(|((eff, key), c)| (format!("{eff}:{key}"), c))
        .collect();

    Ok(SimulateReport {
        schema_version: "mneme.simulate.v1".to_string(),
        instance_id: instance_id.to_string(),
        artifact_id: prog.artifact_id.0.clone(),
        value: run.value,
        trace_hash: run.trace_hash,
        fuel_used: run.fuel_used,
        fault_hits: world.faults.total_hits(),
        external_commits,
        unsettled_obligations,
    })
}

// =========================================================================
// 5. `mneme blame` (Deterministic Causal Journal Attribution)
// =========================================================================

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
pub struct BlameEntry {
    pub op_key: String,
    pub effect_id: String,
    pub state: ObligationState,
    pub external_status: ExternalFactStatus,
    pub attempt_count: usize,
    pub attempts: Vec<String>,
    pub upgrade_epochs_crossed: Vec<u64>,
    pub reconciliation_evidence_events: usize,
    pub conflict_events: usize,
    pub last_event_seq: u64,
    pub root_cause_summary: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
pub struct BlameReport {
    pub schema_version: String,
    pub instance_id: String,
    pub current_artifact_id: String,
    pub current_fencing_epoch: u64,
    pub total_events: usize,
    pub total_obligations: usize,
    pub entries: Vec<BlameEntry>,
}

pub fn run_blame(
    ledger: &mut Ledger,
    instance_id: &str,
    filter_op_key: Option<&str>,
) -> Result<BlameReport, LedgerError> {
    // Capture ONE atomic snapshot across instance, events, obligations, and outbox (closes M3 P1!)
    let bundle = ledger.capture_verification_snapshot(instance_id)?;
    let inst = bundle.instance;
    let events = bundle.events;
    let obligations = bundle.obligations;
    let outbox = bundle.outbox;

    let upgrade_epochs: Vec<(u64, u64)> = events
        .iter()
        .filter(|e| e.event_type == JournalEventType::UpgradeApplied)
        .map(|e| (e.seq, e.emitter_epoch))
        .collect();

    // Pre-index outbox rows & per-operation event summaries in O(E + A) instead of O(O * (E + A))
    let mut outbox_by_op: BTreeMap<&str, Vec<String>> = BTreeMap::new();
    for r in &outbox {
        outbox_by_op
            .entry(r.op_key.as_str())
            .or_default()
            .push(format!(
                "{} (epoch={}, status={})",
                r.attempt_id.0, r.fencing_epoch, r.status
            ));
    }

    #[derive(Default)]
    struct EvStats {
        reconcile_cnt: usize,
        conflict_cnt: usize,
        first_seq: u64,
        last_seq: u64,
    }
    let mut stats_by_op: BTreeMap<String, EvStats> = BTreeMap::new();
    let mut prefetch_by_eff_item: BTreeMap<(&str, &str), (usize, u64, u64)> = BTreeMap::new();

    for ev in &events {
        if let Some(op) = &ev.operation_id {
            let key = op.canonical_key();
            let st = stats_by_op.entry(key).or_insert(EvStats {
                reconcile_cnt: 0,
                conflict_cnt: 0,
                first_seq: u64::MAX,
                last_seq: 0,
            });
            st.first_seq = st.first_seq.min(ev.seq);
            st.last_seq = st.last_seq.max(ev.seq);
            match ev.event_type {
                JournalEventType::PreFetchedEvidence => st.reconcile_cnt += 1,
                JournalEventType::ReadOnlyRecorded if matches!(ev.payload, Val::ResultOk(_)) => {
                    st.reconcile_cnt += 1;
                }
                JournalEventType::ReceiptConflict => st.conflict_cnt += 1,
                _ => {}
            }
        } else if ev.event_type == JournalEventType::PreFetchedEvidence
            && let (Some(eff), Some(item_key)) = (
                ev.effect_id.as_ref(),
                ev.payload.get_field("item_key").and_then(Val::as_str),
            )
        {
            let entry = prefetch_by_eff_item
                .entry((eff.0.as_str(), item_key))
                .or_insert((0, u64::MAX, 0));
            entry.0 += 1;
            entry.1 = entry.1.min(ev.seq);
            entry.2 = entry.2.max(ev.seq);
        }
    }

    let mut entries = Vec::new();
    for ob in &obligations {
        let key = ob.operation_id.canonical_key();
        if let Some(f) = filter_op_key
            && f != key
            && f != ob.operation_id.business_key
        {
            continue;
        }
        let op_attempts = outbox_by_op
            .get(key.as_str())
            .cloned()
            .unwrap_or_default();

        let mut reconcile_cnt = 0usize;
        let mut conflict_cnt = 0usize;
        let mut first_seq = u64::MAX;
        let mut last_seq = ob.updated_seq;
        if let Some(st) = stats_by_op.get(&key) {
            reconcile_cnt += st.reconcile_cnt;
            conflict_cnt += st.conflict_cnt;
            first_seq = first_seq.min(st.first_seq);
            last_seq = last_seq.max(st.last_seq);
        }
        if let Some(&(pf_cnt, pf_first, pf_last)) =
            prefetch_by_eff_item.get(&(ob.effect_id.0.as_str(), ob.operation_id.business_key.as_str()))
        {
            reconcile_cnt += pf_cnt;
            first_seq = first_seq.min(pf_first);
            last_seq = last_seq.max(pf_last);
        }

        // Only count upgrades that occurred while the obligation was still unsettled (stop at settlement seq!)
        let settled_cutoff = if ob.state.is_unsettled() {
            u64::MAX
        } else {
            ob.updated_seq
        };
        let crossed: Vec<u64> = upgrade_epochs
            .iter()
            .filter(|&&(useq, _)| first_seq != u64::MAX && useq >= first_seq && useq <= settled_cutoff)
            .map(|&(_, ep)| ep)
            .collect();

        let root_cause_summary = match (&ob.state, &ob.external_status) {
            (_, ExternalFactStatus::Conflict) => format!(
                "CONFLICT: conflicting receipts observed ({conflict_cnt} conflict event(s)); requires reconciliation evidence before settlement"
            ),
            (ObligationState::Unknown, _) => format!(
                "UNKNOWN_COMMIT: {} attempt(s) dispatched without confirmed receipt (crossed upgrades: {:?})",
                op_attempts.len(),
                crossed
            ),
            (ObligationState::CommittedUnconsumed, _) => {
                "UNCONSUMED_COMMIT: external side effect confirmed committed, awaiting continuation/compensation settlement".to_string()
            }
            (ObligationState::Escalated { queue }, _) => {
                format!("ESCALATED: routed to human/ops queue `{queue}`")
            }
            (ObligationState::Compensating { child_op_key }, _) => {
                format!("COMPENSATING: waiting for child compensation `{child_op_key}` to settle")
            }
            (ObligationState::Reconciling, _) => format!(
                "RECONCILING: external state under investigation ({reconcile_cnt} evidence record(s))"
            ),
            (ObligationState::Settled, _) => "SETTLED: obligation cleanly resolved".to_string(),
            (ObligationState::Failed, _) => "FAILED: confirmed non-committed failure".to_string(),
            (ObligationState::Requested | ObligationState::InFlight, _) => {
                "IN_FLIGHT: intent recorded in outbox, receipt pending".to_string()
            }
        };

        entries.push(BlameEntry {
            op_key: key,
            effect_id: ob.effect_id.0.clone(),
            state: ob.state.clone(),
            external_status: ob.external_status.clone(),
            attempt_count: op_attempts.len(),
            attempts: op_attempts,
            upgrade_epochs_crossed: crossed,
            reconciliation_evidence_events: reconcile_cnt,
            conflict_events: conflict_cnt,
            last_event_seq: last_seq,
            root_cause_summary,
        });
    }

    Ok(BlameReport {
        schema_version: "mneme.blame.v1".to_string(),
        instance_id: inst.instance_id,
        current_artifact_id: inst.artifact_id.0,
        current_fencing_epoch: inst.fencing_epoch,
        total_events: events.len(),
        total_obligations: obligations.len(),
        entries,
    })
}
