//! L0–L4 Cross-Version Takeover Verifier (Modularized):
//! - `types`: public reports, decisions, epistemic context, and witnesses
//! - `l3_dst`: SnapshotBundle-cloned DST fault-injection safety checks
//! - `l4_bitmask`: L4 exact bitmask enumerator + dual-engine routing to `symbolic_l4`
//! - `l4_multivalue`: M7 generalized finite multi-valued & cross-effect L4 verifier

pub(crate) mod hitting_set;
mod l3_dst;
mod l4_bitmask;
pub mod l4_multivalue;
mod types;

pub use l4_bitmask::{HittingSetOutcome, solve_minimal_prefetch_hitting_set};
pub use l4_multivalue::{
    DEFAULT_MAX_MULTIVALUED_WORLDS, DomainConstraint, MultiValuedFutureEvent,
    MultiValuedL4Outcome, MultiValuedWitness, StateVarSpec, check_l4_multivalued,
};
pub use types::{
    EpistemicContext, EvidenceLevel, LayerVerdict, PreFetchQuery, RolloutDecision,
    TrustBoundaryReport, TwoWorldWitness, VerificationReport,
};

use crate::ir::{DedupGuarantee, EffectId, FrozenVow, FutureCommitment, Program, Val};
use crate::ledger::{
    Ledger, ObligationRecord, SnapshotBundle, TakeoverTicket,
    persisted_epistemic_facts_with_total_from_events,
};
use crate::machine::{Machine, MachineError, ReplayHandler};
use l3_dst::check_l3_frozen_safety;
use l4_bitmask::{L4Outcome, check_l4_epistemic};
use l4_multivalue::verify_multivalued_from_vow;
use std::collections::{BTreeMap, BTreeSet};

/// Run complete L0–L4 cross-version takeover verification bound to a single atomic ledger snapshot.
pub fn verify_takeover(
    old_prog: &Program,
    new_prog: &Program,
    workflow_args: &[Val],
    ledger: &mut Ledger,
    instance_id: &str,
    epistemic_ctx: Option<&EpistemicContext>,
) -> VerificationReport {
    let mut layers = Vec::new();
    let mut violations = Vec::new();
    let mut pin_reasons = Vec::new();
    let mut counterexample_trace = Vec::new();
    let mut epistemic_witness = None;
    let mut multivalued_witness = None;
    let mut synthesized_plan: Option<(Vec<PreFetchQuery>, bool)> = None;

    let mut trust = TrustBoundaryReport {
        proved: Vec::new(),
        bounded: Vec::new(),
        replayed: Vec::new(),
        assumed: collect_external_assumptions(new_prog),
        out_of_model: vec![
            "Byzantine external services violating declared idempotency or query contracts"
                .to_string(),
            "Arbitrary unbounded recursion without stable business keys (defaults to PIN)"
                .to_string(),
            "Liveness / network reachability / human queue SLA timing".to_string(),
        ],
    };

    // ---------------------------------------------------------------------
    // Atomic Read Snapshot + Cumulative Frozen Vow Binding (closes P0-1!)
    // ---------------------------------------------------------------------
    let bundle = match ledger.capture_verification_snapshot(instance_id) {
        Ok(b) => b,
        Err(e) => {
            let msg = format!("LEDGER_SNAPSHOT_ERROR: {e:?}");
            layers.push(LayerVerdict {
                layer: "L0_Snapshot".to_string(),
                evidence: EvidenceLevel::Unknown {
                    reason: msg.clone(),
                },
                details: vec![msg.clone()],
            });
            return VerificationReport {
                snapshot: None,
                takeover_ticket: None,
                old_artifact: old_prog.artifact_id.0.clone(),
                new_artifact: new_prog.artifact_id.0.clone(),
                instance_id: instance_id.to_string(),
                decision: RolloutDecision::Pin { reason: msg },
                layers,
                counterexample_trace,
                epistemic_witness,
                multivalued_witness,
                l1_replayed_ops: 0,
                l2_unsettled_obligations: 0,
                l3_fault_scenarios_run: 0,
                trust_report: trust,
            };
        }
    };
    let snapshot = bundle.snapshot.clone();
    let events = &bundle.events;
    let obligations = &bundle.obligations;

    // Reconstruct persisted cumulative vow and merge monotonically with `old_prog.frozen_vow`!
    // Prevents chained upgrades from silently dropping an earlier release's vows (fixes P0-1!).
    let persisted_vow: FrozenVow = match serde_json::from_str(&bundle.instance.cumulative_vow_json) {
        Ok(v) => v,
        Err(e) => {
            let msg = format!("L0_CORRUPT_CUMULATIVE_VOW: {e}");
            layers.push(LayerVerdict {
                layer: "L0_Snapshot".to_string(),
                evidence: EvidenceLevel::Unknown {
                    reason: msg.clone(),
                },
                details: vec![msg.clone()],
            });
            return VerificationReport {
                snapshot: Some(snapshot),
                takeover_ticket: None,
                old_artifact: old_prog.artifact_id.0.clone(),
                new_artifact: new_prog.artifact_id.0.clone(),
                instance_id: instance_id.to_string(),
                decision: RolloutDecision::Pin { reason: msg },
                layers,
                counterexample_trace,
                epistemic_witness,
                multivalued_witness,
                l1_replayed_ops: 0,
                l2_unsettled_obligations: 0,
                l3_fault_scenarios_run: 0,
                trust_report: trust,
            };
        }
    };
    // Verify persisted cumulative vow JSON matches its stored BLAKE3 hash (closes P0-1 tampering!)
    if persisted_vow.content_hash() != bundle.instance.cumulative_vow_hash {
        let msg = format!(
            "L0_CUMULATIVE_VOW_HASH_MISMATCH: stored={}, recomputed={}",
            bundle.instance.cumulative_vow_hash,
            persisted_vow.content_hash()
        );
        layers.push(LayerVerdict {
            layer: "L0_Snapshot".to_string(),
            evidence: EvidenceLevel::Incompatible {
                reason: msg.clone(),
            },
            details: vec![msg.clone()],
        });
        return VerificationReport {
            snapshot: Some(snapshot),
            takeover_ticket: None,
            old_artifact: old_prog.artifact_id.0.clone(),
            new_artifact: new_prog.artifact_id.0.clone(),
            instance_id: instance_id.to_string(),
            decision: RolloutDecision::Reject {
                violations: vec![msg],
            },
            layers,
            counterexample_trace,
            epistemic_witness,
            multivalued_witness,
            l1_replayed_ops: 0,
            l2_unsettled_obligations: 0,
            l3_fault_scenarios_run: 0,
            trust_report: trust,
        };
    }
    let effective_vow = persisted_vow.merge(&old_prog.frozen_vow);

    if snapshot.artifact_id != old_prog.artifact_id
        || snapshot.artifact_content_hash.is_empty()
        || snapshot.artifact_content_hash != old_prog.content_hash()
    {
        let msg = format!(
            "L0_ARTIFACT_MISMATCH: instance `{instance_id}` runs `{}` (hash={}), but old_prog is `{}` (hash={})",
            snapshot.artifact_id.0,
            snapshot.artifact_content_hash,
            old_prog.artifact_id.0,
            old_prog.content_hash()
        );
        violations.push(msg.clone());
        layers.push(LayerVerdict {
            layer: "L0_Static".to_string(),
            evidence: EvidenceLevel::Incompatible {
                reason: msg.clone(),
            },
            details: vec![msg],
        });
        return VerificationReport {
            snapshot: Some(snapshot),
            takeover_ticket: None,
            old_artifact: old_prog.artifact_id.0.clone(),
            new_artifact: new_prog.artifact_id.0.clone(),
            instance_id: instance_id.to_string(),
            decision: RolloutDecision::Reject { violations },
            layers,
            counterexample_trace,
            epistemic_witness,
            multivalued_witness,
            l1_replayed_ops: 0,
            l2_unsettled_obligations: 0,
            l3_fault_scenarios_run: 0,
            trust_report: trust,
        };
    }

    if old_prog.core_semantics_ver != new_prog.core_semantics_ver {
        let msg = format!(
            "L0_SEMANTICS_VERSION_MISMATCH: old={} new={}",
            old_prog.core_semantics_ver, new_prog.core_semantics_ver
        );
        pin_reasons.push(msg.clone());
        layers.push(LayerVerdict {
            layer: "L0_Static".to_string(),
            evidence: EvidenceLevel::Unknown {
                reason: msg.clone(),
            },
            details: vec![msg],
        });
    }

    if let Err(errs) = new_prog.static_validate() {
        violations.extend(errs.clone());
        layers.push(LayerVerdict {
            layer: "L0_Static".to_string(),
            evidence: EvidenceLevel::Incompatible {
                reason: errs.join("; "),
            },
            details: errs,
        });
        return VerificationReport {
            snapshot: Some(snapshot),
            takeover_ticket: None,
            old_artifact: old_prog.artifact_id.0.clone(),
            new_artifact: new_prog.artifact_id.0.clone(),
            instance_id: instance_id.to_string(),
            decision: RolloutDecision::Reject { violations },
            layers,
            counterexample_trace,
            epistemic_witness,
            multivalued_witness,
            l1_replayed_ops: 0,
            l2_unsettled_obligations: 0,
            l3_fault_scenarios_run: 0,
            trust_report: trust,
        };
    }

    // ---------------------------------------------------------------------
    // L1: Unified Causal Cursor Replay Compatibility & Input Digest Guard
    // ---------------------------------------------------------------------
    let mut replay_handler = ReplayHandler::from_events(instance_id, events, true);
    let mut replayed_ops = BTreeSet::new();
    let total_recorded = replay_handler.total_recorded();
    {
        let mut machine = Machine::new(new_prog, &mut replay_handler);
        match machine.run_workflow_validated(workflow_args.to_vec()) {
            Ok(run) => match replay_handler.verify_all_consumed() {
                Ok(()) => {
                    replayed_ops = replay_handler.replayed_ops.clone();
                    if run.has_unpinned_write {
                        pin_reasons.push(
                            "new version contains external write without stable business_key"
                                .to_string(),
                        );
                    }
                    trust.replayed.push(format!(
                        "L1: unified causal replay matched all {}/{} recorded operation(s) and {} total step(s) (trace_hash={})",
                        replayed_ops.len(),
                        total_recorded,
                        replay_handler.total_recorded_steps(),
                        &run.trace_hash[..12]
                    ));
                    layers.push(LayerVerdict {
                        layer: "L1_Replay".to_string(),
                        evidence: EvidenceLevel::Replayed { histories: 1 },
                        details: vec![format!(
                            "replayed {}/{} ordered op(s), {} total causal steps, fuel_used={}",
                            replayed_ops.len(),
                            total_recorded,
                            replay_handler.total_recorded_steps(),
                            run.fuel_used
                        )],
                    });
                }
                Err(MachineError::ReplayIncompleteHistory {
                    consumed,
                    total_recorded,
                    first_omitted_op_key,
                }) => {
                    let msg = format!(
                        "L1_OMITTED_HISTORY: consumed {consumed}/{total_recorded}, omitted `{first_omitted_op_key}`"
                    );
                    violations.push(msg.clone());
                    counterexample_trace.push(msg.clone());
                    layers.push(LayerVerdict {
                        layer: "L1_Replay".to_string(),
                        evidence: EvidenceLevel::Incompatible {
                            reason: msg.clone(),
                        },
                        details: vec![msg],
                    });
                }
                Err(e) => {
                    let msg = format!("L1_REPLAY_ERROR: {e:?}");
                    violations.push(msg.clone());
                    layers.push(LayerVerdict {
                        layer: "L1_Replay".to_string(),
                        evidence: EvidenceLevel::Incompatible {
                            reason: msg.clone(),
                        },
                        details: vec![msg],
                    });
                }
            },
            Err(MachineError::ReplayInputDivergence {
                op_key,
                recorded_digest,
                attempted_digest,
            }) => {
                let rec_short: String = recorded_digest.chars().take(12).collect();
                let att_short: String = attempted_digest.chars().take(12).collect();
                let msg = format!(
                    "L1_INPUT_DIGEST_DIVERGENCE on `{op_key}`: recorded={rec_short} attempted={att_short}"
                );
                violations.push(msg.clone());
                counterexample_trace.push(msg.clone());
                layers.push(LayerVerdict {
                    layer: "L1_Replay".to_string(),
                    evidence: EvidenceLevel::Incompatible {
                        reason: msg.clone(),
                    },
                    details: vec![msg],
                });
            }
            Err(MachineError::ReplayOrderDivergence {
                cursor,
                expected_op_key,
                attempted_op_key,
            }) => {
                let msg = format!(
                    "L1_ORDER_DIVERGENCE at cursor={cursor}: expected `{expected_op_key}`, got `{attempted_op_key}`"
                );
                violations.push(msg.clone());
                counterexample_trace.push(msg.clone());
                layers.push(LayerVerdict {
                    layer: "L1_Replay".to_string(),
                    evidence: EvidenceLevel::Incompatible {
                        reason: msg.clone(),
                    },
                    details: vec![msg],
                });
            }
            Err(MachineError::OutOfModel(reason)) => {
                pin_reasons.push(reason.clone());
                layers.push(LayerVerdict {
                    layer: "L1_Replay".to_string(),
                    evidence: EvidenceLevel::Unknown {
                        reason: reason.clone(),
                    },
                    details: vec![reason],
                });
            }
            Err(e) => {
                let msg = format!("L1_REPLAY_ERROR: {e:?}");
                violations.push(msg.clone());
                counterexample_trace.push(msg.clone());
                layers.push(LayerVerdict {
                    layer: "L1_Replay".to_string(),
                    evidence: EvidenceLevel::Incompatible {
                        reason: msg.clone(),
                    },
                    details: vec![msg],
                });
            }
        }
    }

    // ---------------------------------------------------------------------
    // L2: Reachable Actionable Persistent Obligation Conservation (closes P0-4!)
    // ---------------------------------------------------------------------
    let unsettled: Vec<&ObligationRecord> = obligations
        .iter()
        .filter(|o| o.state.is_unsettled())
        .collect();
    let has_reachable_late_handler = new_prog
        .workflow
        .on_late_event
        .as_ref()
        .is_some_and(|h| h.has_reachable_actionable_disposition(&new_prog.contracts));

    let mut l2_issues = Vec::new();
    for ob in &unsettled {
        let op_key = ob.operation_id.canonical_key();
        let Some(new_contract) = new_prog.contracts.get(&ob.effect_id) else {
            l2_issues.push(format!(
                "L2_DROPPED_CONTRACT: unsettled obligation `{op_key}` ({:?}) references missing effect `{}`",
                ob.state, ob.effect_id.0
            ));
            continue;
        };
        if new_contract.version < ob.contract_ver {
            l2_issues.push(format!(
                "L2_CONTRACT_DOWNGRADE: obligation `{op_key}` requires contract v{}, new has v{}",
                ob.contract_ver, new_contract.version
            ));
            continue;
        }
        // Check that any declared compensation effect on the old contract still exists in new_prog!
        if let Some(old_contract) = old_prog.contracts.get(&ob.effect_id)
            && let Some(comp_eff) = &old_contract.compensate
            && !new_prog.contracts.contains_key(comp_eff)
        {
            l2_issues.push(format!(
                "L2_DROPPED_COMPENSATION_CONTRACT: unsettled obligation `{op_key}` requires compensation effect `{}` missing in new release",
                comp_eff.0
            ));
        }
        let replayed = replayed_ops.contains(&op_key);
        if !replayed {
            l2_issues.push(format!(
                "L2_UNREPLAYED_OBLIGATION: unsettled obligation `{op_key}` ({:?}) was not traversed in ordered replay",
                ob.state
            ));
        }
        if !has_reachable_late_handler {
            l2_issues.push(format!(
                "L2_NOOP_OR_MISSING_LATE_HANDLER: unsettled obligation `{op_key}` ({:?}) has no reachable actionable late-event disposition in new release",
                ob.state
            ));
        }
    }
    if l2_issues.is_empty() {
        trust.proved.push(format!(
            "L2: all {} unsettled ledger obligation(s) replayed with compatible contracts & reachable disposition handler",
            unsettled.len()
        ));
        layers.push(LayerVerdict {
            layer: "L2_ObligationConservation".to_string(),
            evidence: EvidenceLevel::Proved,
            details: vec![format!("{} unsettled obligation(s) conserved", unsettled.len())],
        });
    } else {
        violations.extend(l2_issues.clone());
        counterexample_trace.extend(l2_issues.clone());
        layers.push(LayerVerdict {
            layer: "L2_ObligationConservation".to_string(),
            evidence: EvidenceLevel::Incompatible {
                reason: l2_issues[0].clone(),
            },
            details: l2_issues,
        });
    }

    // ---------------------------------------------------------------------
    // L3: Frozen Safety Properties under SnapshotBundle-Cloned DST (closes P0-5!)
    // ---------------------------------------------------------------------
    let (l3, l3_scenarios_run) =
        check_l3_frozen_safety(old_prog, new_prog, &effective_vow, &bundle);
    match &l3.evidence {
        EvidenceLevel::Incompatible { reason } => {
            violations.push(reason.clone());
            counterexample_trace.extend(l3.details.clone());
        }
        EvidenceLevel::Bounded {
            fault_scenarios, ..
        } => {
            trust.bounded.push(format!(
                "L3: passed {fault_scenarios} bounded DST fault-injection scenario(s) under cumulative frozen vows"
            ));
        }
        EvidenceLevel::Unknown { reason } => {
            pin_reasons.push(reason.clone());
        }
        _ => {}
    }
    layers.push(l3);

    // ---------------------------------------------------------------------
    // L4: Epistemic Fulfillment Conservation & Minimal Pre-Fetch Synthesis
    // Supports:
    //   1. Explicit `epistemic_ctx` (caller-provided)
    //   2. Zero-flag auto-derivation from `effective_vow` + `old_prog` contracts + `bundle` (M7!)
    //   3. Generalized Multi-Valued & Cross-Effect commitments (`state_machine` / `coupled_invariant`, M7!)
    // ---------------------------------------------------------------------
    if !effective_vow.future_commitments.is_empty() {
        let mut combined_plan: Vec<PreFetchQuery> = Vec::new();
        let mut combined_minimal = true;
        let mut subplans_count = 0usize;

        // 4A. Binary L4 commitments (`CancelAnyItem`, `CancelSpecificItems`, `AggregateOnly`)
        let has_binary_commitments = effective_vow.future_commitments.iter().any(|c| {
            matches!(
                c,
                FutureCommitment::CancelAnyItem { .. }
                    | FutureCommitment::CancelSpecificItems { .. }
                    | FutureCommitment::AggregateOnly { .. }
            )
        });
        if has_binary_commitments {
            let derived_ctxs: Result<Vec<(EpistemicContext, FrozenVow)>, String> =
                match epistemic_ctx {
                    Some(ctx) => Ok(vec![(ctx.clone(), effective_vow.clone())]),
                    None => auto_derive_binary_l4_contexts(
                        old_prog,
                        new_prog,
                        &effective_vow,
                        &bundle,
                    ),
                };
            match derived_ctxs {
                Err(msg) => {
                    pin_reasons.push(msg.clone());
                    layers.push(LayerVerdict {
                        layer: "L4_EpistemicConservation".to_string(),
                        evidence: EvidenceLevel::Unknown {
                            reason: msg.clone(),
                        },
                        details: vec![msg],
                    });
                }
                Ok(ctxs) => {
                    for (ctx, scoped_vow) in ctxs {
                        let l4 = check_l4_epistemic(old_prog, new_prog, &scoped_vow, &bundle, &ctx);
                        match l4 {
                            L4Outcome::SufficientExact { worlds_checked } => {
                                trust.proved.push(format!(
                                    "L4 ({}): epistemic fulfillment conservation PROVED across all {worlds_checked} exact candidate worlds",
                                    ctx.target_effect.0
                                ));
                                layers.push(LayerVerdict {
                                    layer: "L4_EpistemicConservation".to_string(),
                                    evidence: EvidenceLevel::Proved,
                                    details: vec![format!(
                                        "0 collisions across all {worlds_checked} exact worlds for `{}`",
                                        ctx.target_effect.0
                                    )],
                                });
                            }
                            L4Outcome::TruncatedNoCollision { worlds_checked } => {
                                let msg = format!(
                                    "L4_TRUNCATED_SEARCH: checked {worlds_checked} worlds without finding collision, but domain was truncated -> PIN"
                                );
                                pin_reasons.push(msg.clone());
                                trust.bounded.push(msg.clone());
                                layers.push(LayerVerdict {
                                    layer: "L4_EpistemicConservation".to_string(),
                                    evidence: EvidenceLevel::Bounded {
                                        worlds: worlds_checked,
                                        fault_scenarios: 0,
                                    },
                                    details: vec![msg],
                                });
                            }
                            L4Outcome::MigrateWithPreFetch {
                                plan,
                                is_minimal,
                                worlds_checked,
                            } => {
                                let min_tag = if is_minimal { "minimal" } else { "approximate" };
                                let desc = format!(
                                    "L4 ({}): synthesized {min_tag} {}-query pre-fetch plan resolving all collisions across all {worlds_checked} exact worlds",
                                    ctx.target_effect.0,
                                    plan.len()
                                );
                                combined_plan.extend(plan);
                                combined_minimal &= is_minimal;
                                subplans_count += 1;
                                trust.proved.push(desc.clone());
                                layers.push(LayerVerdict {
                                    layer: "L4_EpistemicConservation".to_string(),
                                    evidence: EvidenceLevel::Proved,
                                    details: vec![desc],
                                });
                            }
                            L4Outcome::CollisionUnresolvable { witness } => {
                                let msg = format!(
                                    "L4_EPISTEMIC_LOSS: {} indistinguishable worlds for `{}` (additional_bits={}, total_bits={}): w1=`{}` vs w2=`{}`",
                                    witness.indistinguishable_world_count,
                                    witness.future_event,
                                    witness.additional_bits_required,
                                    witness.total_bits_required,
                                    witness.required_action_w1,
                                    witness.required_action_w2
                                );
                                violations.push(msg.clone());
                                counterexample_trace.push(msg.clone());
                                if epistemic_witness.is_none() {
                                    epistemic_witness = Some(witness);
                                }
                                layers.push(LayerVerdict {
                                    layer: "L4_EpistemicConservation".to_string(),
                                    evidence: EvidenceLevel::Incompatible {
                                        reason: msg.clone(),
                                    },
                                    details: vec![msg],
                                });
                            }
                            L4Outcome::InconsistentContext { reason } => {
                                violations.push(reason.clone());
                                counterexample_trace.push(reason.clone());
                                layers.push(LayerVerdict {
                                    layer: "L4_EpistemicConservation".to_string(),
                                    evidence: EvidenceLevel::Incompatible {
                                        reason: reason.clone(),
                                    },
                                    details: vec![reason],
                                });
                            }
                            L4Outcome::UnknownDomain { reason } => {
                                pin_reasons.push(reason.clone());
                                layers.push(LayerVerdict {
                                    layer: "L4_EpistemicConservation".to_string(),
                                    evidence: EvidenceLevel::Unknown {
                                        reason: reason.clone(),
                                    },
                                    details: vec![reason],
                                });
                            }
                        }
                    }
                }
            }
        }

        // 4B. Generalized Multi-Valued & Cross-Effect L4 (`state_machine` / `coupled_invariant`, M7!)
        if let Some(mv_out) =
            verify_multivalued_from_vow(old_prog, new_prog, &effective_vow, &bundle)
        {
            match mv_out {
                MultiValuedL4Outcome::SufficientExact {
                    worlds_checked,
                    engine,
                } => {
                    let desc = format!(
                        "L4_MultiValued ({engine}): epistemic conservation PROVED across {worlds_checked} multi-state/cross-effect candidate worlds"
                    );
                    trust.proved.push(desc.clone());
                    layers.push(LayerVerdict {
                        layer: "L4_MultiValuedEpistemic".to_string(),
                        evidence: EvidenceLevel::Proved,
                        details: vec![desc],
                    });
                }
                MultiValuedL4Outcome::MigrateWithPreFetch {
                    plan,
                    is_minimal,
                    worlds_checked,
                    engine,
                } => {
                    let min_tag = if is_minimal { "minimal" } else { "approximate" };
                    let desc = format!(
                        "L4_MultiValued ({engine}): synthesized {min_tag} {}-query multi-state pre-fetch plan across {worlds_checked} exact worlds",
                        plan.len()
                    );
                    combined_plan.extend(plan);
                    combined_minimal &= is_minimal;
                    subplans_count += 1;
                    trust.proved.push(desc.clone());
                    layers.push(LayerVerdict {
                        layer: "L4_MultiValuedEpistemic".to_string(),
                        evidence: EvidenceLevel::Proved,
                        details: vec![desc],
                    });
                }
                MultiValuedL4Outcome::CollisionUnresolvable { witness } => {
                    let msg = format!(
                        "L4_MV_EPISTEMIC_LOSS: {} indistinguishable multi-state worlds for `{}` (additional_bits={}, total_bits={}): w1=`{}` vs w2=`{}`",
                        witness.indistinguishable_world_count,
                        witness.future_event,
                        witness.additional_bits_required,
                        witness.total_bits_required,
                        witness.required_action_w1,
                        witness.required_action_w2
                    );
                    violations.push(msg.clone());
                    counterexample_trace.push(msg.clone());
                    multivalued_witness = Some(witness);
                    layers.push(LayerVerdict {
                        layer: "L4_MultiValuedEpistemic".to_string(),
                        evidence: EvidenceLevel::Incompatible {
                            reason: msg.clone(),
                        },
                        details: vec![msg],
                    });
                }
                MultiValuedL4Outcome::Inconsistent { reason } => {
                    violations.push(reason.clone());
                    counterexample_trace.push(reason.clone());
                    layers.push(LayerVerdict {
                        layer: "L4_MultiValuedEpistemic".to_string(),
                        evidence: EvidenceLevel::Incompatible {
                            reason: reason.clone(),
                        },
                        details: vec![reason],
                    });
                }
                MultiValuedL4Outcome::BudgetExceeded { reason } => {
                    pin_reasons.push(reason.clone());
                    layers.push(LayerVerdict {
                        layer: "L4_MultiValuedEpistemic".to_string(),
                        evidence: EvidenceLevel::Unknown {
                            reason: reason.clone(),
                        },
                        details: vec![reason],
                    });
                }
            }
        }

        if !combined_plan.is_empty() {
            combined_plan.sort();
            combined_plan.dedup();
            // B-P1-04 FIXED: Union of separately-minimal subplans is NOT provably globally minimal!
            let globally_minimal = combined_minimal && subplans_count == 1;
            synthesized_plan = Some((combined_plan, globally_minimal));
        }
    }

    let decision = if !violations.is_empty() {
        RolloutDecision::Reject { violations }
    } else if !pin_reasons.is_empty() {
        RolloutDecision::Pin {
            reason: pin_reasons.join("; "),
        }
    } else if let Some((prefetch_plan, is_minimal)) = synthesized_plan {
        RolloutDecision::Migrate {
            prefetch_plan,
            is_minimal,
        }
    } else {
        RolloutDecision::Upgrade
    };

    // Mint unforgeable TakeoverTicket ONLY on Upgrade (bound to ledger_id + target Program::content_hash()!)
    let mut takeover_ticket = None;
    let decision = if decision == RolloutDecision::Upgrade {
        let next_cumulative_vow = effective_vow.merge(&new_prog.frozen_vow);
        match TakeoverTicket::mint(
            snapshot.clone(),
            new_prog.artifact_id.clone(),
            new_prog.content_hash(),
            &next_cumulative_vow,
        ) {
            Ok(ticket) => {
                takeover_ticket = Some(ticket);
                RolloutDecision::Upgrade
            }
            Err(e) => RolloutDecision::Pin {
                reason: format!("TAKEOVER_TICKET_MINT_ERROR: {e:?}"),
            },
        }
    } else {
        decision
    };

    VerificationReport {
        snapshot: Some(snapshot),
        takeover_ticket,
        old_artifact: old_prog.artifact_id.0.clone(),
        new_artifact: new_prog.artifact_id.0.clone(),
        instance_id: instance_id.to_string(),
        decision,
        layers,
        counterexample_trace,
        epistemic_witness,
        multivalued_witness,
        l1_replayed_ops: replayed_ops.len(),
        l2_unsettled_obligations: unsettled.len(),
        l3_fault_scenarios_run: l3_scenarios_run,
        trust_report: trust,
    }
}

/// Fail-closed zero-flag auto-derivation of per-effect binary L4 `EpistemicContext`s from
/// `effective_vow` + `old_prog`/`new_prog` contracts + `bundle` obligations & events (M7!).
fn auto_derive_binary_l4_contexts(
    old_prog: &Program,
    new_prog: &Program,
    effective_vow: &FrozenVow,
    bundle: &SnapshotBundle,
) -> Result<Vec<(EpistemicContext, FrozenVow)>, String> {
    let mut by_effect: BTreeMap<EffectId, Vec<FutureCommitment>> = BTreeMap::new();
    for c in &effective_vow.future_commitments {
        match c {
            FutureCommitment::CancelAnyItem { charge_effect, .. }
            | FutureCommitment::CancelSpecificItems { charge_effect, .. }
            | FutureCommitment::AggregateOnly { charge_effect } => {
                by_effect
                    .entry(charge_effect.clone())
                    .or_default()
                    .push(c.clone());
            }
            FutureCommitment::MultiStateLifecycle { .. }
            | FutureCommitment::CrossEffectCoupled { .. } => {}
        }
    }

    let mut out = Vec::with_capacity(by_effect.len());
    for (target_eff, comms) in by_effect {
        let Some(query_eff) = old_prog
            .contracts
            .get(&target_eff)
            .and_then(|c| c.reconcile.clone())
            .or_else(|| {
                new_prog
                    .contracts
                    .get(&target_eff)
                    .and_then(|c| c.reconcile.clone())
            })
        else {
            return Err(format!(
                "L4_MISSING_CONTEXT: cannot auto-derive reconcile query_effect for `{}`; pass --query-effect explicitly",
                target_eff.0
            ));
        };

        let mut keys = BTreeSet::new();
        for c in &comms {
            match c {
                FutureCommitment::CancelAnyItem { item_keys, .. } => {
                    keys.extend(item_keys.iter().cloned());
                }
                FutureCommitment::CancelSpecificItems { allowed_keys, .. } => {
                    keys.extend(allowed_keys.iter().cloned());
                }
                _ => {}
            }
        }
        for ob in &bundle.obligations {
            if ob.effect_id == target_eff {
                keys.insert(ob.operation_id.business_key.clone());
            }
        }
        let (persisted_facts, _agg_count, total_items) =
            persisted_epistemic_facts_with_total_from_events(&bundle.events, &target_eff);
        for k in persisted_facts.keys() {
            keys.insert(k.clone());
        }
        if keys.is_empty() {
            return Err(format!(
                "L4_MISSING_CONTEXT: cannot auto-derive item_keys for `{}` (vow & ledger contain 0 keys); pass --items explicitly",
                target_eff.0
            ));
        }
        if let Some(total) = total_items
            && keys.len() < total
        {
            return Err(format!(
                "L4_AUTO_CONTEXT_INCOMPLETE: AggregateObservation for `{}` declares {total} total items, but vow/ledger only name {} key(s); pass full --items explicitly",
                target_eff.0,
                keys.len()
            ));
        }

        let ctx = EpistemicContext::for_snapshot(
            target_eff,
            query_eff,
            keys.into_iter().collect(),
        );
        let scoped_vow = FrozenVow {
            vow_id: effective_vow.vow_id.clone(),
            safety_templates: effective_vow.safety_templates.clone(),
            future_commitments: comms,
        };
        out.push((ctx, scoped_vow));
    }
    Ok(out)
}

fn collect_external_assumptions(prog: &Program) -> Vec<String> {
    let mut out = Vec::new();
    for contract in prog.contracts.values() {
        match &contract.dedup {
            DedupGuarantee::IdempotentBy { key_field, ttl_ms } => {
                out.push(format!(
                    "Assumes `{}` honors idempotency key `{key_field}` for at least {} ms",
                    contract.id.0, ttl_ms
                ));
            }
            DedupGuarantee::Transactional { domain } => {
                out.push(format!(
                    "Assumes `{}` commits atomically inside transactional domain `{domain}`",
                    contract.id.0
                ));
            }
            DedupGuarantee::None => {}
        }
    }
    out
}
