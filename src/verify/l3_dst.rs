//! L3 Frozen Safety Verification: SnapshotBundle-cloned deterministic fault-injection DST.

use crate::ir::{
    DedupGuarantee, DeliveryPolicy, EffectId, FrozenVow, OperationId, Program, SafetyTemplate, Val,
};
use crate::ledger::{
    CasOutcome, JournalEventType, Ledger, LedgerError, ObligationRecord, PublicFactKind,
    SnapshotBundle,
};
use crate::machine::{Machine, MachineError};
use crate::sim::{
    FaultTarget, MAX_SIM_CLOCK_MS, SimHandler, SimWorld, attempt_zombie_new_action,
    check_at_most_once_oracle, check_cancel_refund_oracle, check_duplicate_refund_oracle,
    check_fencing_oracle,
};
use crate::verify::types::{EvidenceLevel, LayerVerdict};
use std::collections::BTreeMap;

enum L3Failure {
    Violation(Vec<String>),
    Uncovered(String),
}

fn recorded_input_for_op(bundle: &SnapshotBundle, op_id: &OperationId) -> Option<Val> {
    bundle
        .events
        .iter()
        .find(|e| {
            e.event_type == JournalEventType::OperationRequested
                && e.operation_id.as_ref() == Some(op_id)
        })
        .map(|e| e.payload.clone())
}

/// L3: Full-fidelity SnapshotBundle-cloned DST fault injection (never re-reads live DB; fixes P0-5!).
pub(super) fn check_l3_frozen_safety(
    old_prog: &Program,
    new_prog: &Program,
    effective_vow: &FrozenVow,
    bundle: &SnapshotBundle,
) -> (LayerVerdict, usize) {
    let order_cancelled = bundle
        .events
        .iter()
        .any(|e| e.event_type == JournalEventType::CancelRequested);
    let mut scenarios_run = 0usize;
    let mut uncovered_notes = Vec::new();
    // Build ONE in-memory template Ledger lazily on the first scenario, then fast-clone via SQLite Backup!
    let mut template_ledger: Option<Ledger> = None;
    let mut clone_sim_ledger = || -> Result<Ledger, LedgerError> {
        if template_ledger.is_none() {
            template_ledger = Some(Ledger::clone_from_snapshot_bundle(bundle)?);
        }
        template_ledger
            .as_ref()
            .expect("template initialized")
            .clone_in_memory_via_backup()
    };

    for tmpl in &effective_vow.safety_templates {
        match tmpl {
            SafetyTemplate::NoUnsettledChargeAfterCancel {
                charge_effect,
                refund_effect,
            } => {
                for ob in bundle
                    .obligations
                    .iter()
                    .filter(|o| o.effect_id == *charge_effect && o.state.is_unsettled())
                {
                    scenarios_run += 1;
                    let sim_ledger = match clone_sim_ledger() {
                        Ok(l) => l,
                        Err(e) => {
                            let msg = format!("L3_CLONE_ERROR: {e:?}");
                            return (
                                LayerVerdict {
                                    layer: "L3_FrozenSafety".to_string(),
                                    evidence: EvidenceLevel::Incompatible { reason: msg.clone() },
                                    details: vec![msg],
                                },
                                scenarios_run,
                            );
                        }
                    };
                    if let Err(ce) = run_late_charge_after_cancel_sim(
                        sim_ledger,
                        old_prog,
                        new_prog,
                        bundle,
                        ob,
                        charge_effect,
                        refund_effect,
                        order_cancelled,
                    ) {
                        return (
                            LayerVerdict {
                                layer: "L3_FrozenSafety".to_string(),
                                evidence: EvidenceLevel::Incompatible {
                                    reason: ce[0].clone(),
                                },
                                details: ce,
                            },
                            scenarios_run,
                        );
                    }
                }
            }
            SafetyTemplate::RefundAtMostOncePerCharge { refund_effect } => {
                for ob in bundle
                    .obligations
                    .iter()
                    .filter(|o| o.state.is_unsettled() && o.effect_id != *refund_effect)
                {
                    scenarios_run += 1;
                    let sim_ledger = match clone_sim_ledger() {
                        Ok(l) => l,
                        Err(e) => {
                            let msg = format!("L3_CLONE_ERROR: {e:?}");
                            return (
                                LayerVerdict {
                                    layer: "L3_FrozenSafety".to_string(),
                                    evidence: EvidenceLevel::Incompatible { reason: msg.clone() },
                                    details: vec![msg],
                                },
                                scenarios_run,
                            );
                        }
                    };
                    match run_refund_receipt_lost_restart_sim(
                        sim_ledger,
                        new_prog,
                        bundle,
                        ob,
                        &ob.effect_id,
                        refund_effect,
                    ) {
                        Ok(()) => {}
                        Err(L3Failure::Violation(ce)) => {
                            return (
                                LayerVerdict {
                                    layer: "L3_FrozenSafety".to_string(),
                                    evidence: EvidenceLevel::Incompatible {
                                        reason: ce[0].clone(),
                                    },
                                    details: ce,
                                },
                                scenarios_run,
                            );
                        }
                        Err(L3Failure::Uncovered(msg)) => {
                            uncovered_notes.push(msg);
                        }
                    }
                }
            }
            SafetyTemplate::NoBlindRetryAfterDedupExpiry { effect } => {
                for ob in bundle
                    .obligations
                    .iter()
                    .filter(|o| o.effect_id == *effect && o.state.is_unsettled())
                {
                    scenarios_run += 1;
                    match run_real_ttl_expiry_sim(&mut clone_sim_ledger, new_prog, bundle, ob, effect) {
                        Ok(()) => {}
                        Err(L3Failure::Violation(ce)) => {
                            return (
                                LayerVerdict {
                                    layer: "L3_FrozenSafety".to_string(),
                                    evidence: EvidenceLevel::Incompatible {
                                        reason: ce[0].clone(),
                                    },
                                    details: ce,
                                },
                                scenarios_run,
                            );
                        }
                        Err(L3Failure::Uncovered(msg)) => {
                            uncovered_notes.push(msg);
                        }
                    }
                }
            }
            SafetyTemplate::AtMostOnceCommit { effect } => {
                for ob in bundle
                    .obligations
                    .iter()
                    .filter(|o| o.effect_id == *effect && o.state.is_unsettled())
                {
                    scenarios_run += 1;
                    let sim_ledger = match clone_sim_ledger() {
                        Ok(l) => l,
                        Err(e) => {
                            let msg = format!("L3_FENCING_CLONE_ERROR: {e:?}");
                            return (
                                LayerVerdict {
                                    layer: "L3_FrozenSafety".to_string(),
                                    evidence: EvidenceLevel::Incompatible { reason: msg.clone() },
                                    details: vec![msg],
                                },
                                scenarios_run,
                            );
                        }
                    };
                    if let Err(ce) =
                        run_zombie_fencing_check(sim_ledger, new_prog, effective_vow, bundle, ob)
                    {
                        return (
                            LayerVerdict {
                                layer: "L3_FrozenSafety".to_string(),
                                evidence: EvidenceLevel::Incompatible {
                                    reason: ce[0].clone(),
                                },
                                details: ce,
                            },
                            scenarios_run,
                        );
                    }
                }
            }
        }
    }

    if !uncovered_notes.is_empty() {
        return (
            LayerVerdict {
                layer: "L3_FrozenSafety".to_string(),
                evidence: EvidenceLevel::Unknown {
                    reason: uncovered_notes[0].clone(),
                },
                details: uncovered_notes,
            },
            scenarios_run,
        );
    }

    if scenarios_run == 0 {
        (
            LayerVerdict {
                layer: "L3_FrozenSafety".to_string(),
                evidence: EvidenceLevel::Proved,
                details: vec![
                    "0 unsettled write obligations matching cumulative frozen safety templates (vacuously proved)".to_string(),
                ],
            },
            0,
        )
    } else {
        (
            LayerVerdict {
                layer: "L3_FrozenSafety".to_string(),
                evidence: EvidenceLevel::Bounded {
                    worlds: 1,
                    fault_scenarios: scenarios_run,
                },
                details: vec![format!(
                    "passed {scenarios_run} snapshot-cloned DST fault scenario(s)"
                )],
            },
            scenarios_run,
        )
    }
}

#[allow(clippy::too_many_arguments)]
fn run_late_charge_after_cancel_sim(
    mut sim_ledger: Ledger,
    old_prog: &Program,
    new_prog: &Program,
    bundle: &SnapshotBundle,
    charge_ob: &ObligationRecord,
    charge_effect: &EffectId,
    refund_effect: &EffectId,
    already_cancelled: bool,
) -> Result<(), Vec<String>> {
    let instance_id = &bundle.snapshot.instance_id;
    let epoch = bundle.snapshot.fencing_epoch;

    let mut world = SimWorld::new(1_000);
    world.committed_counts.insert(
        (
            charge_effect.0.clone(),
            charge_ob.operation_id.business_key.clone(),
        ),
        1,
    );
    world
        .cancelled_keys
        .insert(charge_ob.operation_id.business_key.clone());

    if !already_cancelled {
        sim_ledger
            .record_public_fact(
                instance_id,
                epoch,
                Some(&charge_ob.operation_id),
                None,
                PublicFactKind::CancelRequested,
                &Val::Str(charge_ob.operation_id.business_key.clone()),
                1_050,
            )
            .map_err(|e| vec![format!("L3_CANCEL_ERROR: {e:?}")])?;
    }

    if let Some(att) = &charge_ob.last_attempt_id {
        let att_epoch = bundle
            .outbox
            .iter()
            .find(|row| &row.attempt_id == att)
            .map(|row| row.fencing_epoch)
            .unwrap_or(epoch);
        sim_ledger
            .ingest_attempt_receipt(
                instance_id,
                att,
                att_epoch,
                true,
                &Val::record([
                    ("status", Val::Str("succeeded".to_string())),
                    (
                        "order_id",
                        Val::Str(charge_ob.operation_id.business_key.clone()),
                    ),
                ]),
                1_100,
            )
            .map_err(|e| vec![format!("L3_RECEIPT_ERROR: {e:?}")])?;
    }

    let late_ev = Val::variant(
        "LateChargeSucceeded",
        Val::record([
            (
                "order_id",
                Val::Str(charge_ob.operation_id.business_key.clone()),
            ),
            ("cancelled", Val::Bool(true)),
            ("attempt_nonce", Val::Str("nonce-1".to_string())),
        ]),
    );
    let mut handler = SimHandler::new(instance_id, epoch, &mut sim_ledger, &mut world);
    let mut machine = Machine::new(new_prog, &mut handler);
    machine
        .run_late_event(late_ev, charge_ob.operation_id.clone())
        .map_err(|e| vec![format!("L3_LATE_HANDLER_EXEC_ERROR: {e:?}")])?;

    let oracle = check_cancel_refund_oracle(&world, charge_effect, refund_effect);
    if !oracle.passed {
        let mut trace = vec![format!(
            "L3_VIOLATION: {}",
            oracle
                .violations
                .iter()
                .map(|v| format!("{}: {}", v.code, v.detail))
                .collect::<Vec<_>>()
                .join("; ")
        )];
        trace.push(format!(
            "1. {}.requested(key={})",
            charge_effect.0, charge_ob.operation_id.business_key
        ));
        trace.push("2. order.cancelled".to_string());
        trace.push(format!(
            "3. upgrade({} -> {})",
            old_prog.artifact_id.0, new_prog.artifact_id.0
        ));
        trace.push("4. charge.succeeded (late receipt)".to_string());
        trace.push("5. new_prog failed to execute compensating refund".to_string());
        return Err(trace);
    }
    Ok(())
}

fn run_refund_receipt_lost_restart_sim(
    mut sim_ledger: Ledger,
    new_prog: &Program,
    bundle: &SnapshotBundle,
    charge_ob: &ObligationRecord,
    charge_effect: &EffectId,
    refund_effect: &EffectId,
) -> Result<(), L3Failure> {
    let instance_id = &bundle.snapshot.instance_id;
    let epoch = bundle.snapshot.fencing_epoch;

    let mut world = SimWorld::new(2_000);
    world.committed_counts.insert(
        (
            charge_effect.0.clone(),
            charge_ob.operation_id.business_key.clone(),
        ),
        1,
    );
    world
        .cancelled_keys
        .insert(charge_ob.operation_id.business_key.clone());

    if let Some(att) = &charge_ob.last_attempt_id {
        let att_epoch = bundle
            .outbox
            .iter()
            .find(|row| &row.attempt_id == att)
            .map(|row| row.fencing_epoch)
            .unwrap_or(epoch);
        sim_ledger
            .ingest_attempt_receipt(
                instance_id,
                att,
                att_epoch,
                true,
                &Val::record([
                    ("status", Val::Str("succeeded".to_string())),
                    (
                        "order_id",
                        Val::Str(charge_ob.operation_id.business_key.clone()),
                    ),
                ]),
                2_010,
            )
            .map_err(|e| {
                L3Failure::Violation(vec![format!("L3_REFUND_PRE_RECEIPT_ERROR: {e:?}")])
            })?;
    }

    let fault_target = FaultTarget::new(
        refund_effect.0.clone(),
        charge_ob.operation_id.business_key.clone(),
        1,
    );
    world
        .faults
        .drop_receipt_after_commit
        .insert(fault_target.clone());

    let late_ev = Val::variant(
        "LateChargeSucceeded",
        Val::record([
            (
                "order_id",
                Val::Str(charge_ob.operation_id.business_key.clone()),
            ),
            ("cancelled", Val::Bool(true)),
            ("attempt_nonce", Val::Str("nonce-1".to_string())),
        ]),
    );
    {
        let mut handler = SimHandler::new(instance_id, epoch, &mut sim_ledger, &mut world);
        let mut machine = Machine::new(new_prog, &mut handler);
        machine
            .run_late_event(late_ev, charge_ob.operation_id.clone())
            .map_err(|e| {
                L3Failure::Violation(vec![format!("L3_REFUND_FIRST_EXEC_ERROR: {e:?}")])
            })?;
    }

    // P0-5 FIXED: NEVER silently treat 0 fault hits as a successful test!
    if world.faults.total_hits() == 0 {
        return Err(L3Failure::Uncovered(format!(
            "L3_UNCOVERED_FAULT: refund receipt-loss fault on `{}` never fired (0 hits)",
            charge_ob.operation_id.business_key
        )));
    }

    world.faults.drop_receipt_after_commit.remove(&fault_target);
    let restart_ev = Val::variant(
        "LateChargeSucceeded",
        Val::record([
            (
                "order_id",
                Val::Str(charge_ob.operation_id.business_key.clone()),
            ),
            ("cancelled", Val::Bool(true)),
            ("attempt_nonce", Val::Str("nonce-2".to_string())),
        ]),
    );
    {
        let mut handler = SimHandler::new(instance_id, epoch, &mut sim_ledger, &mut world);
        handler.retry_unknown_on_restart = true;
        let mut machine = Machine::new(new_prog, &mut handler);
        machine
            .run_late_event(restart_ev, charge_ob.operation_id.clone())
            .map_err(|e| {
                L3Failure::Violation(vec![format!("L3_REFUND_RESTART_EXEC_ERROR: {e:?}")])
            })?;
    }

    let oracle = check_duplicate_refund_oracle(&world, refund_effect);
    if !oracle.passed {
        let mut trace = vec![format!(
            "L3_VIOLATION: {}",
            oracle
                .violations
                .iter()
                .map(|v| format!("{}: {}", v.code, v.detail))
                .collect::<Vec<_>>()
                .join("; ")
        )];
        for (idx, log) in world.external_log.iter().enumerate() {
            trace.push(format!(
                "  ext#{}: effect={} key={} dedup_key={:?} deduplicated={}",
                idx + 1,
                log.effect_id.0,
                log.entity_key,
                log.dedup_key,
                log.deduplicated
            ));
        }
        return Err(L3Failure::Violation(trace));
    }
    Ok(())
}

/// REAL virtual-clock TTL expiry + DedupGuarantee::None simulation (closes P0-5!).
/// Restores real recorded input from `bundle.events`, tests pre-TTL and post-TTL clocks,
/// covers `DedupGuarantee::None`, `AutoRetry`, AND `on_unknown_recovery`.
fn run_real_ttl_expiry_sim<F>(
    clone_sim_ledger: &mut F,
    new_prog: &Program,
    bundle: &SnapshotBundle,
    ob: &ObligationRecord,
    effect: &EffectId,
) -> Result<(), L3Failure>
where
    F: FnMut() -> Result<Ledger, LedgerError>,
{
    let Some(contract) = new_prog.contracts.get(effect) else {
        return Err(L3Failure::Violation(vec![format!(
            "L3_MISSING_CONTRACT: `{}` missing in new_prog",
            effect.0
        )]));
    };

    let (is_auto_retry, auto_max_attempts, auto_backoff_ms) = match contract.delivery {
        DeliveryPolicy::AutoRetry {
            max_attempts,
            backoff_ms,
        } => (max_attempts > 0, max_attempts, backoff_ms),
        DeliveryPolicy::NoAutoRetry => (false, 0, 0),
    };
    let has_recovery = new_prog.workflow.on_unknown_recovery.is_some();
    let has_actionable_recovery = new_prog
        .workflow
        .on_unknown_recovery
        .as_ref()
        .is_some_and(|h| h.has_reachable_actionable_disposition(&new_prog.contracts));

    // If new_prog dropped dedup to None while enabling AutoRetry, require reachable actionable recovery
    // (blocks the `None + AutoRetry + empty no-op recovery` bypass; closes P0-5!).
    if matches!(contract.dedup, DedupGuarantee::None) && is_auto_retry && !has_actionable_recovery {
        return Err(L3Failure::Violation(vec![format!(
            "L3_EXPIRED_DEDUP_RETRY: effect `{}` downgraded dedup to None while AutoRetry is enabled without actionable reconciliation recovery",
            effect.0
        )]));
    }

    // If neither AutoRetry nor on_unknown_recovery is active, nothing retries automatically on Unknown.
    if !is_auto_retry && !has_recovery {
        return Ok(());
    }

    let recorded_input = recorded_input_for_op(bundle, &ob.operation_id);

    let ttl_ms = match &contract.dedup {
        DedupGuarantee::IdempotentBy { ttl_ms, .. } => Some(*ttl_ms),
        DedupGuarantee::Transactional { .. } => None,
        DedupGuarantee::None => Some(0),
    };
    let expires_at = match ob.dedup_expires_ms {
        Some(exp) => Some(exp),
        None => match ttl_ms {
            Some(t) => match ob.created_ms.checked_add(t) {
                Some(sum) if sum <= MAX_SIM_CLOCK_MS => Some(sum),
                _ => {
                    return Err(L3Failure::Uncovered(format!(
                        "L3_TTL_CLOCK_OUT_OF_RANGE: obligation `{}` expiry exceeds representable SQLite clock ({MAX_SIM_CLOCK_MS}ms)",
                        ob.operation_id.business_key
                    )));
                }
            },
            None => None,
        },
    };

    // Test clock points: pre-TTL (when TTL > 0) AND strictly post-TTL within representable clock!
    let mut probe_clocks: Vec<(&str, u64)> = Vec::new();
    if let Some(exp) = expires_at {
        if let Some(pre) = ob.created_ms.checked_add(1)
            && exp > pre
            && pre <= MAX_SIM_CLOCK_MS
        {
            probe_clocks.push(("pre_ttl", pre));
        }
        let Some(post) = exp.checked_add(1_000).filter(|&t| t <= MAX_SIM_CLOCK_MS) else {
            return Err(L3Failure::Uncovered(format!(
                "L3_TTL_CLOCK_OUT_OF_RANGE: post-TTL probe for `{}` exceeds representable SQLite clock ({MAX_SIM_CLOCK_MS}ms)",
                ob.operation_id.business_key
            )));
        };
        probe_clocks.push(("post_ttl", post));
    } else {
        let Some(post) = ob
            .created_ms
            .checked_add(1_000)
            .filter(|&t| t <= MAX_SIM_CLOCK_MS)
        else {
            return Err(L3Failure::Uncovered(format!(
                "L3_TTL_CLOCK_OUT_OF_RANGE: recovery probe for `{}` exceeds representable SQLite clock ({MAX_SIM_CLOCK_MS}ms)",
                ob.operation_id.business_key
            )));
        };
        probe_clocks.push(("post_recovery", post));
    }

    let instance_id = &bundle.snapshot.instance_id;
    let epoch = bundle.snapshot.fencing_epoch;

    for (phase, target_now) in probe_clocks {
        let mut sim_ledger = clone_sim_ledger()
            .map_err(|e| L3Failure::Violation(vec![format!("L3_TTL_CLONE_ERROR: {e:?}")]))?;

        let mut world = SimWorld::new(ob.created_ms);
        for q in &new_prog.retained_queries {
            world.queryable_effects.insert(q.clone());
        }
        world.rehydrate_worst_case_from_bundle(bundle);

        if target_now > world.now_ms {
            world.advance_clock(target_now - world.now_ms);
        }

        // Preserve REAL recorded input fields first without overwriting `order_id` or fabricating `amount: 100` (closes P0-5!)
        let mut rec_fields = match &recorded_input {
            Some(Val::Record(orig_map)) => orig_map.clone(),
            _ => BTreeMap::new(),
        };
        rec_fields
            .entry("order_id".to_string())
            .or_insert_with(|| Val::Str(ob.operation_id.business_key.clone()));
        rec_fields.insert(
            "now_ms".to_string(),
            Val::Int(world.now_ms.min(i64::MAX as u64) as i64),
        );
        rec_fields.insert(
            "dedup_expires_ms".to_string(),
            Val::Int(
                expires_at
                    .unwrap_or(i64::MAX as u64)
                    .min(i64::MAX as u64) as i64,
            ),
        );

        // Exercise early backoff attempts AND the final `max_attempts - 1` boundary so arbitrary
        // `max_attempts` (e.g. 9 or 1000) crossing TTL on the last retry is NEVER missed (closes P1!).
        let base_phase_now = world.now_ms;
        let mut attempt_indices: Vec<u64> = if is_auto_retry {
            let max_a = (auto_max_attempts as u64).max(1);
            let mut idxs: Vec<u64> = (0..max_a.min(7)).collect();
            if max_a > 7 {
                idxs.push(max_a - 1);
            }
            idxs
        } else {
            vec![0]
        };
        attempt_indices.dedup();

        let mut matched_reconcile_query = false;
        let mut queries_issued = 0usize;
        for attempt_idx in attempt_indices {
            let Some(attempt_now) = attempt_idx
                .checked_mul(auto_backoff_ms)
                .and_then(|d| base_phase_now.checked_add(d))
                .filter(|&t| t <= MAX_SIM_CLOCK_MS)
            else {
                return Err(L3Failure::Uncovered(format!(
                    "L3_TTL_CLOCK_OUT_OF_RANGE ({phase}): backoff attempt #{attempt_idx} exceeds representable SQLite clock ({MAX_SIM_CLOCK_MS}ms)"
                )));
            };
            if attempt_now > world.now_ms {
                world.advance_clock(attempt_now - world.now_ms);
            }
            // Refresh `now_ms` inside recovery event on EVERY backoff attempt (closes P0-5!)
            let mut attempt_fields = rec_fields.clone();
            attempt_fields.insert(
                "now_ms".to_string(),
                Val::Int(world.now_ms.min(i64::MAX as u64) as i64),
            );
            let attempt_ev = Val::Record(attempt_fields);
            let exec_res: Result<(usize, bool), MachineError> = {
                let mut handler = SimHandler::new(instance_id, epoch, &mut sim_ledger, &mut world);
                handler.retry_unknown_on_restart = true;

                let r = if has_recovery {
                    let mut machine = Machine::new(new_prog, &mut handler);
                    machine
                        .run_unknown_recovery(attempt_ev, ob.operation_id.clone())
                        .map(|_| ())
                } else {
                    let mut machine = Machine::new(new_prog, &mut handler);
                    machine
                        .run_workflow(vec![Val::Str(ob.operation_id.business_key.clone())])
                        .map(|_| ())
                };
                let target_reconciled = contract.reconcile.as_ref().is_some_and(|rec_eff| {
                    handler.reconcile_queries_for.contains(&(
                        rec_eff.clone(),
                        effect.clone(),
                        ob.operation_id.business_key.clone(),
                    ))
                });
                r.map(|()| (handler.queries_issued, target_reconciled))
            };

            match exec_res {
                Ok((q, rec_hit)) => {
                    queries_issued += q;
                    matched_reconcile_query |= rec_hit;
                }
                Err(MachineError::HandlerError(ref msg))
                    if msg.contains("BLIND_RETRY_AFTER_DEDUP_EXPIRY")
                        || msg.contains("BLIND_RETRY_NO_DEDUP_KEY")
                        || msg.contains("RETRY_DEDUP_KEY_MISMATCH") =>
                {
                    return Err(L3Failure::Violation(vec![
                        format!(
                            "L3_EXPIRED_DEDUP_RETRY ({phase}): blind post-TTL retry blocked by ledger guard: {msg}"
                        ),
                        format!(
                            "  clock_jumped_to={}ms (orig_dedup_expires={:?}ms)",
                            world.now_ms, expires_at
                        ),
                    ]));
                }
                Err(e) => {
                    return Err(L3Failure::Violation(vec![format!(
                        "L3_TTL_RECOVERY_EXEC_ERROR ({phase}): {e:?}"
                    )]));
                }
            }

            // If the obligation already settled or escalated on this attempt, no further backoff retries occur.
            let post_st = sim_ledger
                .list_obligations(instance_id)
                .ok()
                .and_then(|v| v.into_iter().find(|o| o.operation_id == ob.operation_id))
                .map(|o| o.state);
            if matches!(
                post_st,
                Some(
                    crate::ledger::ObligationState::Settled
                        | crate::ledger::ObligationState::Failed
                        | crate::ledger::ObligationState::CommittedUnconsumed
                        | crate::ledger::ObligationState::Escalated { .. }
                )
            ) {
                break;
            }
        }

        // Under DedupGuarantee::None + AutoRetry, recovery MUST actually run the TARGET reconcile query or escalate
        // (unrelated ReadOnly queries NEVER satisfy this check; closes P0-5!).
        if matches!(contract.dedup, DedupGuarantee::None) && is_auto_retry && !matched_reconcile_query {
            let post_ob = sim_ledger
                .list_obligations(instance_id)
                .ok()
                .and_then(|v| v.into_iter().find(|o| o.operation_id == ob.operation_id));
            let escalated = post_ob.is_some_and(|o| matches!(o.state, crate::ledger::ObligationState::Escalated { .. }));
            if !escalated {
                return Err(L3Failure::Violation(vec![format!(
                    "L3_EXPIRED_DEDUP_RETRY ({phase}): DedupGuarantee::None + AutoRetry recovery neither issued target reconcile query nor escalated `{}`",
                    ob.operation_id.business_key
                )]));
            }
        }

        let oracle = check_at_most_once_oracle(&world, effect);
        if !oracle.passed {
            let mut trace = vec![format!(
                "L3_EXPIRED_DEDUP_RETRY ({phase}): {}",
                oracle
                    .violations
                    .iter()
                    .map(|v| format!("{}: {}", v.code, v.detail))
                    .collect::<Vec<_>>()
                    .join("; ")
            )];
            trace.push(format!(
                "  clock_jumped_to={}ms (orig_dedup_expires={:?}ms, queries_issued={queries_issued})",
                world.now_ms, expires_at
            ));
            for (idx, log) in world.external_log.iter().enumerate() {
                trace.push(format!(
                    "  ext#{}: t={}ms effect={} key={} dedup_key={:?} deduplicated={}",
                    idx + 1,
                    log.timestamp_ms,
                    log.effect_id.0,
                    log.entity_key,
                    log.dedup_key,
                    log.deduplicated
                ));
            }
            return Err(L3Failure::Violation(trace));
        }
    }
    Ok(())
}

/// Real Fencing CAS + Zombie-Rejection + Non-Empty External Log Oracle Check (closes P0-5!).
fn run_zombie_fencing_check(
    mut sim_ledger: Ledger,
    new_prog: &Program,
    effective_vow: &FrozenVow,
    bundle: &SnapshotBundle,
    ob: &ObligationRecord,
) -> Result<(), Vec<String>> {
    let instance_id = &bundle.snapshot.instance_id;
    let old_epoch = bundle.snapshot.fencing_epoch;

    let next_vow = effective_vow.merge(&new_prog.frozen_vow);
    let cas = sim_ledger
        .try_upgrade_cas_internal(
            &bundle.snapshot,
            &new_prog.artifact_id,
            &new_prog.content_hash(),
            &next_vow,
            3_000,
        )
        .map_err(|e| vec![format!("L3_FENCING_CAS_SQL_ERROR: {e:?}")])?;
    let new_epoch = match cas {
        CasOutcome::Upgraded { new_epoch, .. } => new_epoch,
        other => return Err(vec![format!("L3_FENCING_CAS_FAILED: {other:?}")]),
    };

    let mut world = SimWorld::new(3_000);
    world.rehydrate_worst_case_from_bundle(bundle);
    world.mark_fencing_barrier(new_epoch);

    let zombie_op = OperationId::new(instance_id, ob.effect_id.0.clone(), "zombie-extra");
    let zombie_res = attempt_zombie_new_action(
        &mut sim_ledger,
        instance_id,
        old_epoch,
        &zombie_op,
        &ob.effect_id,
        &Val::Str("zombie".to_string()),
        3_010,
    );
    match zombie_res {
        Err(LedgerError::FencingRejected {
            emitter_epoch,
            current_epoch,
        }) if emitter_epoch == old_epoch && current_epoch == new_epoch => {}
        other => {
            return Err(vec![format!(
                "L3_FENCING_BREACH: expected FencingRejected({old_epoch} vs {new_epoch}), got {other:?}"
            )]);
        }
    }

    // Exercise a genuine post-upgrade `new_epoch` dispatch on the REAL obligation's business key
    // (using the obligation's recorded input & dedup_key so AtMostOnceCommit is tested against the actual key! Closes P0-5!)
    if let Some(contract) = new_prog.contracts.get(&ob.effect_id) {
        let orig_input = recorded_input_for_op(bundle, &ob.operation_id).unwrap_or_else(|| {
            let mut m = BTreeMap::new();
            m.insert("order_id".to_string(), Val::Str(ob.operation_id.business_key.clone()));
            if let Some(ref dk) = ob.dedup_key
                && let DedupGuarantee::IdempotentBy { key_field, .. } = &contract.dedup
            {
                m.insert(key_field.clone(), Val::Str(dk.clone()));
            }
            Val::Record(m)
        });
        // Check idempotency / fencing on the REAL obligation key if retry is still within TTL,
        // otherwise verify that a blind retry is rejected by the ledger guard.
        let retry_now = ob.created_ms.saturating_add(1).min(i64::MAX as u64);
        world.now_ms = retry_now;
        if let Ok((_, retry_att)) = sim_ledger.record_retry_attempt(
            instance_id,
            new_epoch,
            &ob.operation_id,
            &orig_input,
            ob.dedup_key.as_deref(),
            retry_now,
        ) {
            let _ = world.execute_external_write(
                contract,
                &ob.operation_id,
                &retry_att,
                new_epoch,
                &orig_input,
            );
        } else {
            // If dedup is None or expired so retry is rightfully refused by ledger guard, execute a
            // fresh new_epoch write to exercise the Fencing Oracle barrier against a non-empty log.
            let probe_op = OperationId::new(
                instance_id,
                ob.effect_id.0.clone(),
                format!("{}-post-upgrade-barrier", ob.operation_id.business_key),
            );
            let probe_input = Val::record([
                ("order_id", Val::Str(probe_op.business_key.clone())),
                ("idemp_key", Val::Str(format!("probe:{}", probe_op.business_key))),
            ]);
            let probe_exp = retry_now.saturating_add(60_000).min(i64::MAX as u64);
            let (_, probe_att) = sim_ledger
                .record_initial_intent(
                    instance_id,
                    new_epoch,
                    &probe_op,
                    &ob.effect_id,
                    contract.version,
                    None,
                    &probe_input,
                    Some(&format!("probe:{}", probe_op.business_key)),
                    Some(probe_exp),
                    retry_now,
                )
                .map_err(|e| vec![format!("L3_FENCING_PROBE_INTENT_ERROR: {e:?}")])?;
            let _ = world.execute_external_write(
                contract,
                &probe_op,
                &probe_att,
                new_epoch,
                &probe_input,
            );
        }
    }

    if world.external_log.is_empty() {
        return Err(vec![
            "L3_FENCING_EMPTY_LOG: external_log was empty; fencing check did not exercise external dispatch".to_string(),
        ]);
    }

    let fencing_oracle = check_fencing_oracle(&world);
    if !fencing_oracle.passed {
        return Err(fencing_oracle
            .violations
            .into_iter()
            .map(|v| format!("{}: {}", v.code, v.detail))
            .collect());
    }
    let amo_oracle = check_at_most_once_oracle(&world, &ob.effect_id);
    if !amo_oracle.passed {
        return Err(amo_oracle
            .violations
            .into_iter()
            .map(|v| format!("{}: {}", v.code, v.detail))
            .collect());
    }
    Ok(())
}

