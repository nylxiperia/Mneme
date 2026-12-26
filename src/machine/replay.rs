//! Strictly ordered unified causal Replay Cursor (`ReplayHandler`).

use crate::ir::{
    CoreExpr, EffectContract, EffectId, EffectKind, OperationId, OutcomeVal, SiteId, Val,
};
use crate::ledger::{JournalEvent, JournalEventType};
use crate::machine::{InteractionHandler, MachineError, RaceResolution};
use std::collections::{BTreeMap, BTreeSet};

/// Single unified causal replay entry reconstructed in exact `seq ASC` journal order (closes P0-2 & P0-3!).
#[derive(Debug, Clone)]
enum RecordedStep {
    Perform {
        op_key: String,
        op_id: OperationId,
        effect_id: EffectId,
        input_digest: Option<String>,
        historical_outcome: Option<(JournalEventType, Val)>,
    },
    RaceStart {
        site_id: String,
        winner_is_left: bool,
        loser_executed: bool,
    },
    RaceFinish {
        site_id: String,
        winner_is_left: bool,
        pending_loser_ops: Vec<OperationId>,
    },
    ObligationOp {
        site_id: String,
        op_key: String,
        action_digest: String,
        result: Val,
    },
}

impl RecordedStep {
    fn describe(&self) -> String {
        match self {
            RecordedStep::Perform { op_key, .. } => format!("perform:{op_key}"),
            RecordedStep::RaceStart { site_id, .. } => format!("race_start:{site_id}"),
            RecordedStep::RaceFinish { site_id, .. } => format!("race_finish:{site_id}"),
            RecordedStep::ObligationOp {
                site_id, op_key, ..
            } => format!("obl:{site_id}:{op_key}"),
        }
    }
}

/// Strictly Ordered Unified-Cursor Replay Handler (closes P0-2 & P0-3 completely!).
/// Enforces exact cross-event causal ordering across Perform, RaceStart, RaceFinish, and ObligationOp,
/// validates full `action_digest` on ObligationOp, and checks ALL recorded steps on `verify_all_consumed`.
pub struct ReplayHandler {
    instance_id: String,
    steps: Vec<RecordedStep>,
    cursor: usize,
    recorded_perform_count: usize,
    replayed_cache: BTreeMap<String, (EffectId, Option<String>, Val)>,
    pub replayed_ops: BTreeSet<String>,
    pub allow_unrecorded_tail: bool,
}

impl ReplayHandler {
    pub fn from_events(
        instance_id: &str,
        events: &[JournalEvent],
        allow_unrecorded_tail: bool,
    ) -> Self {
        let mut steps: Vec<RecordedStep> = Vec::new();
        let mut idx_by_op: BTreeMap<String, usize> = BTreeMap::new();
        let mut recorded_perform_count = 0usize;

        for ev in events {
            match ev.event_type {
                JournalEventType::OperationRequested => {
                    if let (Some(op), Some(eff)) = (&ev.operation_id, &ev.effect_id) {
                        let key = op.canonical_key();
                        if !idx_by_op.contains_key(&key) {
                            idx_by_op.insert(key.clone(), steps.len());
                            recorded_perform_count += 1;
                            steps.push(RecordedStep::Perform {
                                op_key: key,
                                op_id: op.clone(),
                                effect_id: eff.clone(),
                                input_digest: ev.input_digest.clone(),
                                historical_outcome: None,
                            });
                        }
                    }
                }
                JournalEventType::ReadOnlyRecorded => {
                    if let (Some(op), Some(eff)) = (&ev.operation_id, &ev.effect_id) {
                        let key = op.canonical_key();
                        recorded_perform_count += 1;
                        steps.push(RecordedStep::Perform {
                            op_key: key,
                            op_id: op.clone(),
                            effect_id: eff.clone(),
                            input_digest: ev.input_digest.clone(),
                            historical_outcome: Some((
                                JournalEventType::ReadOnlyRecorded,
                                ev.payload.clone(),
                            )),
                        });
                    }
                }
                JournalEventType::ReceiptCommitted
                | JournalEventType::ReceiptFailed
                | JournalEventType::MarkedUnknown => {
                    if let Some(op) = &ev.operation_id {
                        let key = op.canonical_key();
                        if let Some(&idx) = idx_by_op.get(&key)
                            && let RecordedStep::Perform {
                                historical_outcome, ..
                            } = &mut steps[idx]
                            && historical_outcome.is_none()
                        {
                            *historical_outcome = Some((ev.event_type.clone(), ev.payload.clone()));
                        }
                    }
                }
                JournalEventType::RaceStarted => {
                    if let (Some(site), Some(winner)) = (
                        ev.payload.get_field("site_id").and_then(Val::as_str),
                        ev.payload.get_field("winner_is_left").and_then(Val::as_bool),
                    ) {
                        let loser_executed = ev
                            .payload
                            .get_field("loser_executed")
                            .and_then(Val::as_bool)
                            .unwrap_or(true);
                        steps.push(RecordedStep::RaceStart {
                            site_id: site.to_string(),
                            winner_is_left: winner,
                            loser_executed,
                        });
                    }
                }
                JournalEventType::RaceResolved => {
                    if let (Some(site), Some(winner)) = (
                        ev.payload.get_field("site_id").and_then(Val::as_str),
                        ev.payload.get_field("winner_is_left").and_then(Val::as_bool),
                    ) {
                        let mut pending = Vec::new();
                        if let Some(Val::List(items)) = ev.payload.get_field("pending_loser_ops") {
                            for it in items {
                                if let (Some(i), Some(ns), Some(k)) = (
                                    it.get_field("instance_id").and_then(Val::as_str),
                                    it.get_field("namespace").and_then(Val::as_str),
                                    it.get_field("business_key").and_then(Val::as_str),
                                ) {
                                    pending.push(OperationId::new(i, ns, k));
                                }
                            }
                        }
                        steps.push(RecordedStep::RaceFinish {
                            site_id: site.to_string(),
                            winner_is_left: winner,
                            pending_loser_ops: pending,
                        });
                    }
                }
                JournalEventType::ObligationOpRecorded => {
                    if let (Some(op), Some(site), Some(res)) = (
                        &ev.operation_id,
                        ev.payload.get_field("site_id").and_then(Val::as_str),
                        ev.payload.get_field("result"),
                    ) {
                        let action_digest = ev
                            .payload
                            .get_field("action_digest")
                            .and_then(Val::as_str)
                            .unwrap_or("")
                            .to_string();
                        steps.push(RecordedStep::ObligationOp {
                            site_id: site.to_string(),
                            op_key: op.canonical_key(),
                            action_digest,
                            result: res.clone(),
                        });
                    }
                }
                _ => {}
            }
        }

        Self {
            instance_id: instance_id.to_string(),
            steps,
            cursor: 0,
            recorded_perform_count,
            replayed_cache: BTreeMap::new(),
            replayed_ops: BTreeSet::new(),
            allow_unrecorded_tail,
        }
    }

    /// Must be called after `run_workflow`: ensures EVERY recorded step (Perform, RaceStart, RaceFinish, ObligationOp) was consumed!
    pub fn verify_all_consumed(&self) -> Result<(), MachineError> {
        if self.cursor < self.steps.len() {
            return Err(MachineError::ReplayIncompleteHistory {
                consumed: self.cursor,
                total_recorded: self.steps.len(),
                first_omitted_op_key: self.steps[self.cursor].describe(),
            });
        }
        Ok(())
    }

    pub fn total_recorded(&self) -> usize {
        self.recorded_perform_count
    }

    pub fn total_recorded_steps(&self) -> usize {
        self.steps.len()
    }
}

impl InteractionHandler for ReplayHandler {
    fn instance_id(&self) -> &str {
        &self.instance_id
    }

    fn on_perform(
        &mut self,
        site_id: &SiteId,
        contract: &EffectContract,
        op_id: &OperationId,
        input: &Val,
    ) -> Result<Val, MachineError> {
        let op_key = op_id.canonical_key();
        let attempted_digest = input.canonical_digest();

        if self.cursor < self.steps.len() {
            let matches_next = matches!(
                &self.steps[self.cursor],
                RecordedStep::Perform { op_key: expected_key, .. } if expected_key == &op_key
            );
            if !matches_next
                && let Some((cached_eff, cached_digest, cached_val)) = self.replayed_cache.get(&op_key)
            {
                if *cached_eff != contract.id {
                    return Err(MachineError::HandlerError(format!(
                        "effect mismatch on cached `{op_key}`: recorded `{}`, attempted `{}`",
                        cached_eff.0, contract.id.0
                    )));
                }
                if let Some(rec_digest) = cached_digest
                    && rec_digest != &attempted_digest
                {
                    return Err(MachineError::ReplayInputDivergence {
                        op_key,
                        recorded_digest: rec_digest.clone(),
                        attempted_digest,
                    });
                }
                return Ok(cached_val.clone());
            }

            let step = self.steps[self.cursor].clone();
            let RecordedStep::Perform {
                op_key: expected_key,
                op_id: expected_op_id,
                effect_id: expected_eff,
                input_digest: expected_digest,
                historical_outcome,
            } = step
            else {
                return Err(MachineError::ReplayOrderDivergence {
                    cursor: self.cursor,
                    expected_op_key: step.describe(),
                    attempted_op_key: format!("perform:{op_key}"),
                });
            };
            if expected_key != op_key {
                return Err(MachineError::ReplayOrderDivergence {
                    cursor: self.cursor,
                    expected_op_key: expected_key,
                    attempted_op_key: op_key,
                });
            }
            if expected_eff != contract.id {
                return Err(MachineError::HandlerError(format!(
                    "effect mismatch on `{op_key}`: recorded `{}`, attempted `{}`",
                    expected_eff.0, contract.id.0
                )));
            }
            if let Some(rec_digest) = &expected_digest
                && rec_digest != &attempted_digest
            {
                return Err(MachineError::ReplayInputDivergence {
                    op_key,
                    recorded_digest: rec_digest.clone(),
                    attempted_digest,
                });
            }

            let out_val = match (&contract.kind, &historical_outcome) {
                (EffectKind::ExternalWrite, Some((JournalEventType::ReceiptCommitted, p))) => {
                    Val::Outcome(OutcomeVal::Committed(Box::new(p.clone())))
                }
                (EffectKind::ExternalWrite, Some((JournalEventType::ReceiptFailed, p))) => {
                    Val::Outcome(OutcomeVal::Failed(Box::new(p.clone())))
                }
                (EffectKind::ExternalWrite, Some((JournalEventType::ReceiptConflict, _)))
                | (EffectKind::ExternalWrite, Some((JournalEventType::MarkedUnknown, _)))
                | (EffectKind::ExternalWrite, None) => {
                    Val::Outcome(OutcomeVal::Unknown(Box::new(expected_op_id)))
                }
                (_, Some((_, p))) => p.clone(),
                (_, None) => Val::Variant {
                    tag: "Pending".to_string(),
                    payload: Box::new(Val::OpRef(Box::new(expected_op_id))),
                },
            };

            self.replayed_cache.insert(
                op_key.clone(),
                (expected_eff, expected_digest.or(Some(attempted_digest)), out_val.clone()),
            );
            self.replayed_ops.insert(op_key);
            self.cursor += 1;
            return Ok(out_val);
        }

        if let Some((cached_eff, cached_digest, cached_val)) = self.replayed_cache.get(&op_key) {
            if *cached_eff != contract.id {
                return Err(MachineError::HandlerError(format!(
                    "effect mismatch on cached `{op_key}`: recorded `{}`, attempted `{}`",
                    cached_eff.0, contract.id.0
                )));
            }
            if let Some(rec_digest) = cached_digest
                && rec_digest != &attempted_digest
            {
                return Err(MachineError::ReplayInputDivergence {
                    op_key,
                    recorded_digest: rec_digest.clone(),
                    attempted_digest,
                });
            }
            return Ok(cached_val.clone());
        }

        if self.allow_unrecorded_tail {
            return if contract.kind == EffectKind::ExternalWrite {
                Ok(Val::Outcome(OutcomeVal::Unknown(Box::new(op_id.clone()))))
            } else {
                Ok(Val::Unit)
            };
        }

        Err(MachineError::ReplayUnrecordedOp {
            op_key,
            site_id: site_id.0.clone(),
        })
    }

    fn on_race_start(
        &mut self,
        site_id: &SiteId,
        _left: &CoreExpr,
        _right: &CoreExpr,
    ) -> Result<RaceResolution, MachineError> {
        if self.cursor < self.steps.len() {
            let step = self.steps[self.cursor].clone();
            let RecordedStep::RaceStart {
                site_id: expected_site,
                winner_is_left,
                loser_executed,
            } = step
            else {
                return Err(MachineError::ReplayOrderDivergence {
                    cursor: self.cursor,
                    expected_op_key: step.describe(),
                    attempted_op_key: format!("race_start:{}", site_id.0),
                });
            };
            if expected_site != site_id.0 {
                return Err(MachineError::ReplayOrderDivergence {
                    cursor: self.cursor,
                    expected_op_key: format!("race_start:{expected_site}"),
                    attempted_op_key: format!("race_start:{}", site_id.0),
                });
            }
            self.cursor += 1;
            return Ok(RaceResolution {
                winner_is_left,
                execute_loser_for_pending: loser_executed,
            });
        }
        if self.allow_unrecorded_tail {
            return Ok(RaceResolution {
                winner_is_left: true,
                execute_loser_for_pending: false,
            });
        }
        Err(MachineError::ReplayUnrecordedOp {
            op_key: format!("race_start:{}", site_id.0),
            site_id: site_id.0.clone(),
        })
    }

    fn on_race_finish(
        &mut self,
        site_id: &SiteId,
        winner_is_left: bool,
        _loser_executed: bool,
        loser_touched_ops: &[OperationId],
    ) -> Result<Vec<OperationId>, MachineError> {
        if self.cursor < self.steps.len() {
            let step = self.steps[self.cursor].clone();
            let RecordedStep::RaceFinish {
                site_id: expected_site,
                winner_is_left: expected_winner,
                pending_loser_ops,
            } = step
            else {
                return Err(MachineError::ReplayOrderDivergence {
                    cursor: self.cursor,
                    expected_op_key: step.describe(),
                    attempted_op_key: format!("race_finish:{}", site_id.0),
                });
            };
            if expected_site != site_id.0 || expected_winner != winner_is_left {
                return Err(MachineError::ReplayOrderDivergence {
                    cursor: self.cursor,
                    expected_op_key: format!("race_finish:{expected_site}:{expected_winner}"),
                    attempted_op_key: format!("race_finish:{}:{winner_is_left}", site_id.0),
                });
            }
            // Verify every persisted pending loser op was actually touched during replayed loser execution (closes P0-3!)
            let touched_keys: BTreeSet<String> = loser_touched_ops
                .iter()
                .map(OperationId::canonical_key)
                .collect();
            for p in &pending_loser_ops {
                if !touched_keys.contains(&p.canonical_key()) {
                    return Err(MachineError::ReplayOrderDivergence {
                        cursor: self.cursor,
                        expected_op_key: format!("race_pending:{}", p.canonical_key()),
                        attempted_op_key: format!("race_finish:{}:missing_pending", site_id.0),
                    });
                }
            }
            self.cursor += 1;
            return Ok(pending_loser_ops);
        }
        if self.allow_unrecorded_tail {
            return Ok(Vec::new());
        }
        Err(MachineError::ReplayUnrecordedOp {
            op_key: format!("race_finish:{}", site_id.0),
            site_id: site_id.0.clone(),
        })
    }

    fn on_obligation_op(
        &mut self,
        site_id: &SiteId,
        target_ref: &OperationId,
        action: &crate::ir::ObligationAction,
        _comp_contract: Option<&EffectContract>,
        evaluated_comp_key: Option<String>,
        evaluated_payload: Option<Val>,
    ) -> Result<Val, MachineError> {
        let op_key = target_ref.canonical_key();
        let attempted_digest =
            action.canonical_digest(evaluated_comp_key.as_deref(), evaluated_payload.as_ref());

        if self.cursor < self.steps.len() {
            let step = self.steps[self.cursor].clone();
            let RecordedStep::ObligationOp {
                site_id: expected_site,
                op_key: expected_op_key,
                action_digest: expected_digest,
                result,
            } = step
            else {
                return Err(MachineError::ReplayOrderDivergence {
                    cursor: self.cursor,
                    expected_op_key: step.describe(),
                    attempted_op_key: format!("obl:{}:{op_key}", site_id.0),
                });
            };
            if expected_site != site_id.0 || expected_op_key != op_key {
                return Err(MachineError::ReplayOrderDivergence {
                    cursor: self.cursor,
                    expected_op_key: format!("obl:{expected_site}:{expected_op_key}"),
                    attempted_op_key: format!("obl:{}:{op_key}", site_id.0),
                });
            }
            if expected_digest != attempted_digest {
                return Err(MachineError::ReplayInputDivergence {
                    op_key: format!("obl:{}:{op_key}", site_id.0),
                    recorded_digest: expected_digest,
                    attempted_digest,
                });
            }
            // Record compensation child op into `replayed_ops` so L2 verifies child obligations too (closes P0-2!)
            if matches!(action, crate::ir::ObligationAction::Compensate { .. }) {
                match &result {
                    Val::OpRef(child_op) | Val::Outcome(OutcomeVal::Unknown(child_op)) => {
                        self.replayed_ops.insert(child_op.canonical_key());
                    }
                    _ => {}
                }
            }
            self.cursor += 1;
            return Ok(result);
        }
        if self.allow_unrecorded_tail {
            return Ok(Val::OpRef(Box::new(target_ref.clone())));
        }
        Err(MachineError::ReplayUnrecordedOp {
            op_key: format!("obl:{}:{op_key}", site_id.0),
            site_id: site_id.0.clone(),
        })
    }
}
