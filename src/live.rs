//! M6 Live Worker Execution Engine (`mneme run`) & Automated L4 Pre-Fetch Migration Executor (`mneme migrate`).
//!
//! Closes the end-to-end production loop with unified causal replay:
//! - `LiveWorkerHandler`: implements `InteractionHandler` against real `Ledger` + `BlobStore` + `StdioWorkerClient`.
//!   For workflow entrypoints, consumes recorded `Perform`, `RaceStart`, `RaceFinish`, and `ObligationOp`
//!   steps in exact causal order before transitioning to live worker dispatch; dispatches spawned
//!   compensation child outbox attempts (`obligation compensate(...)`) and resolves spilled `BlobRef`
//!   payloads symmetrically across first run and cross-process resume.
//! - `run_live_workflow`: creates or resumes a durable instance on SQLite WAL and runs workflows,
//!   late-event handlers, or unknown-recovery handlers against real polyglot workers.
//! - `execute_live_migration`: verifies a cross-version takeover, executes any L4-synthesized
//!   `PreFetchQuery` plan against the old-release worker (verifying response item identity),
//!   persists canonical `PreFetchedEvidence`, re-verifies for an unforgeable `TakeoverTicket`,
//!   and atomically commits Fencing CAS.

use crate::blob::{BlobRef, BlobStore};
use crate::ir::{
    AttemptId, CoreExpr, DedupGuarantee, EffectContract, EffectId, EffectKind, ObligationAction,
    OperationId, OutcomeVal, Program, SiteId, Val,
};
use crate::ledger::{
    CasOutcome, JournalEvent, JournalEventType, Ledger, LedgerError, LedgerObligationOp,
    ObligationState, PublicFactKind,
};
use crate::machine::{InteractionHandler, Machine, MachineError, RaceResolution};
use crate::sim::MAX_SIM_CLOCK_MS;
use crate::verify::{
    EpistemicContext, PreFetchQuery, RolloutDecision, VerificationReport, verify_takeover,
};
use crate::worker::{StdioWorkerClient, WorkerError, WorkerMessage};
use schemars::JsonSchema;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

/// Configuration for live workflow execution against a real subprocess worker.
#[derive(Debug, Clone)]
pub struct LiveRunConfig {
    pub now_ms: u64,
    pub max_inline_bytes: usize,
    pub deadline_ms: u64,
    pub retry_unknown_on_restart: bool,
}

impl Default for LiveRunConfig {
    fn default() -> Self {
        Self {
            now_ms: current_unix_ms(),
            max_inline_bytes: 4096,
            deadline_ms: 10_000,
            retry_unknown_on_restart: false,
        }
    }
}

/// Which entrypoint of a Mneme program to execute live.
#[derive(Debug, Clone)]
pub enum LiveRunMode {
    Workflow(Vec<Val>),
    LateEvent { event: Val, target_op: OperationId },
    UnknownRecovery { event: Val, target_op: OperationId },
}

/// Structured report emitted by `mneme run`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
pub struct LiveRunReport {
    pub schema_version: String,
    pub instance_id: String,
    pub artifact_id: String,
    pub artifact_content_hash: String,
    pub fencing_epoch: u64,
    pub resumed_existing_instance: bool,
    pub value: Val,
    pub fuel_used: u64,
    pub trace_hash: String,
    pub live_dispatches: usize,
    pub replayed_hits: usize,
    pub persisted_stream_chunks: usize,
    pub discarded_stream_chunks: usize,
    pub unsettled_obligations: usize,
}

#[derive(Debug, Clone)]
enum LiveRecordedStep {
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
        pending_loser_ops: Vec<OperationId>,
    },
    ObligationOp {
        site_id: String,
        op_key: String,
        action_digest: String,
        result: Val,
    },
}

impl LiveRecordedStep {
    fn describe(&self) -> String {
        match self {
            LiveRecordedStep::Perform { op_key, .. } => format!("perform:{op_key}"),
            LiveRecordedStep::RaceStart { site_id, .. } => format!("race_start:{site_id}"),
            LiveRecordedStep::RaceFinish { site_id, .. } => format!("race_finish:{site_id}"),
            LiveRecordedStep::ObligationOp {
                site_id, op_key, ..
            } => format!("obl:{site_id}:{op_key}"),
        }
    }
}

fn build_live_replay_steps(events: &[JournalEvent]) -> Vec<LiveRecordedStep> {
    let mut steps: Vec<LiveRecordedStep> = Vec::new();
    let mut idx_by_op: BTreeMap<String, usize> = BTreeMap::new();
    for ev in events {
        match ev.event_type {
            JournalEventType::OperationRequested => {
                if let (Some(op), Some(eff)) = (&ev.operation_id, &ev.effect_id) {
                    let key = op.canonical_key();
                    if !idx_by_op.contains_key(&key) {
                        idx_by_op.insert(key.clone(), steps.len());
                        steps.push(LiveRecordedStep::Perform {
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
                    steps.push(LiveRecordedStep::Perform {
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
            | JournalEventType::ReceiptConflict
            | JournalEventType::MarkedUnknown => {
                if let Some(op) = &ev.operation_id {
                    let key = op.canonical_key();
                    if let Some(&idx) = idx_by_op.get(&key)
                        && let LiveRecordedStep::Perform {
                            historical_outcome, ..
                        } = &mut steps[idx]
                    {
                        // Conflict/terminal receipts refine prior outcome accurately
                        let should_update = historical_outcome.is_none()
                            || matches!(
                                ev.event_type,
                                JournalEventType::ReceiptConflict
                                    | JournalEventType::ReceiptCommitted
                                    | JournalEventType::ReceiptFailed
                            );
                        if should_update {
                            *historical_outcome = Some((ev.event_type.clone(), ev.payload.clone()));
                        }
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
                    steps.push(LiveRecordedStep::RaceStart {
                        site_id: site.to_string(),
                        winner_is_left: winner,
                        loser_executed,
                    });
                }
            }
            JournalEventType::RaceResolved => {
                if let Some(site) = ev.payload.get_field("site_id").and_then(Val::as_str) {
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
                    steps.push(LiveRecordedStep::RaceFinish {
                        site_id: site.to_string(),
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
                    steps.push(LiveRecordedStep::ObligationOp {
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
    steps
}

/// Real live `InteractionHandler` bridging `Machine` to SQLite WAL `Ledger`, `BlobStore`,
/// and a real polyglot `StdioWorkerClient` subprocess with unified causal history replay.
pub struct LiveWorkerHandler<'a> {
    pub instance_id: String,
    pub epoch: u64,
    pub ledger: &'a mut Ledger,
    pub blobs: &'a mut BlobStore,
    pub worker: &'a mut StdioWorkerClient,
    contracts: BTreeMap<EffectId, EffectContract>,
    replay_steps: Vec<LiveRecordedStep>,
    replay_cursor: usize,
    pub now_ms: u64,
    pub max_inline_bytes: usize,
    pub deadline_ms: u64,
    pub retry_unknown_on_restart: bool,
    readonly_seq: u64,
    pub live_dispatches: usize,
    pub replayed_hits: usize,
    pub persisted_stream_chunks: usize,
    pub discarded_stream_chunks: usize,
}

impl<'a> LiveWorkerHandler<'a> {
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        instance_id: impl Into<String>,
        epoch: u64,
        contracts: BTreeMap<EffectId, EffectContract>,
        existing_events_for_replay: Option<&[JournalEvent]>,
        ledger: &'a mut Ledger,
        blobs: &'a mut BlobStore,
        worker: &'a mut StdioWorkerClient,
        cfg: &LiveRunConfig,
    ) -> Self {
        let replay_steps = existing_events_for_replay
            .map(build_live_replay_steps)
            .unwrap_or_default();
        Self {
            instance_id: instance_id.into(),
            epoch,
            ledger,
            blobs,
            worker,
            contracts,
            replay_steps,
            replay_cursor: 0,
            now_ms: cfg.now_ms.min(MAX_SIM_CLOCK_MS),
            max_inline_bytes: cfg.max_inline_bytes,
            deadline_ms: cfg.deadline_ms,
            retry_unknown_on_restart: cfg.retry_unknown_on_restart,
            readonly_seq: 0,
            live_dispatches: 0,
            replayed_hits: 0,
            persisted_stream_chunks: 0,
            discarded_stream_chunks: 0,
        }
    }

    fn next_readonly_attempt(&mut self, effect: &EffectId) -> AttemptId {
        self.readonly_seq += 1;
        AttemptId(format!(
            "ro:{}:{}:{}:{}:{}",
            self.instance_id.len(),
            self.instance_id,
            effect.0.len(),
            effect.0,
            self.readonly_seq
        ))
    }

    /// Resolve a spilled `application/json+mneme-val` BlobRef back into the original `Val` so
    /// first run and cross-process replay always observe identical `Val` and `trace_hash` (closes P1-04!).
    fn resolve_if_blob(&self, val: Val) -> Result<Val, MachineError> {
        let Some(bref) = BlobRef::from_val(&val) else {
            return Ok(val);
        };
        if bref.encoding != "application/json+mneme-val" {
            return Ok(val);
        }
        let raw = self.blobs.get(&bref).map_err(|e| {
            MachineError::HandlerError(format!(
                "BLOB_RESOLVE_ERROR: failed to load spilled payload `{}` from BlobStore (pass `--blob-dir` matching original run): {e}",
                bref.blake3
            ))
        })?;
        if raw.len() as u64 != bref.len_bytes {
            return Err(MachineError::HandlerError(format!(
                "BLOB_RESOLVE_ERROR: spilled payload `{}` length mismatch (claimed {}, actual {})",
                bref.blake3,
                bref.len_bytes,
                raw.len()
            )));
        }
        serde_json::from_slice::<Val>(&raw).map_err(|e| {
            MachineError::HandlerError(format!(
                "BLOB_RESOLVE_ERROR: failed to decode spilled Val `{}`: {e}",
                bref.blake3
            ))
        })
    }

    fn dispatch_outbox_attempt(
        &mut self,
        attempt_id: AttemptId,
        contract: &EffectContract,
        op_id: &OperationId,
        input: &Val,
        dedup_key: Option<String>,
    ) -> Result<Val, MachineError> {
        let invoke = WorkerMessage::Invoke {
            attempt_id,
            instance_id: self.instance_id.clone(),
            op_id: op_id.clone(),
            effect_id: contract.id.clone(),
            contract_ver: contract.version,
            fencing_epoch: self.epoch,
            dedup_key,
            deadline_ms: self.deadline_ms,
            input: input.clone(),
            blob_refs: Vec::new(),
        };
        match self.worker.invoke_and_ingest(
            self.ledger,
            self.blobs,
            invoke,
            self.max_inline_bytes,
            self.now_ms,
        ) {
            Ok((reply, pc, dc)) => {
                self.live_dispatches += 1;
                self.persisted_stream_chunks += pc;
                self.discarded_stream_chunks += dc;
                match reply {
                    WorkerMessage::Completed { output, .. } => {
                        Ok(Val::Outcome(OutcomeVal::Committed(Box::new(output))))
                    }
                    WorkerMessage::Failed { error, .. } => {
                        Ok(Val::Outcome(OutcomeVal::Failed(Box::new(error))))
                    }
                    WorkerMessage::Unknown { .. } => {
                        Ok(Val::Outcome(OutcomeVal::Unknown(Box::new(op_id.clone()))))
                    }
                    other => Err(MachineError::HandlerError(format!(
                        "unexpected worker terminal reply: {other:?}"
                    ))),
                }
            }
            // If persisting `Unknown` ITSELF failed, propagate fatal error loudly (closes P1-05!).
            Err(WorkerError::Ledger(ref msg)) if msg.starts_with("failed to persist Unknown") => {
                Err(MachineError::HandlerError(format!(
                    "live worker failed to persist Unknown: {msg}"
                )))
            }
            Err(err) => {
                // For ANY post-claim error (timeout, stream-chunk ledger rejection, worker crash,
                // protocol fault) where `invoke_and_ingest` already converged the obligation to
                // `ObligationState::Unknown`, deterministically surface `Outcome::Unknown(op_ref)`
                // so the workflow's mandatory `Unknown` branch runs identically on live & resume!
                let is_unknown = self
                    .ledger
                    .list_obligations(&self.instance_id)?
                    .into_iter()
                    .find(|o| o.operation_id == *op_id)
                    .is_some_and(|o| o.state == ObligationState::Unknown);
                if is_unknown {
                    self.live_dispatches += 1;
                    Ok(Val::Outcome(OutcomeVal::Unknown(Box::new(op_id.clone()))))
                } else {
                    Err(MachineError::HandlerError(format!(
                        "live worker pre-claim failure: {err}"
                    )))
                }
            }
        }
    }

    /// Dispatch any unclaimed (`status == "DISPATCHED"`) outbox attempt for a spawned compensation
    /// child obligation so `obligation compensate(...)` genuinely invokes the worker (closes P1-01!).
    fn dispatch_pending_compensation_child(
        &mut self,
        child_op: &OperationId,
        comp_contract: Option<&EffectContract>,
        comp_input: Option<&Val>,
    ) -> Result<(), MachineError> {
        let child_key = child_op.canonical_key();
        let pending_row = self
            .ledger
            .list_outbox(&self.instance_id)?
            .into_iter()
            .rev()
            .find(|r| r.op_key == child_key && r.status == "DISPATCHED");
        let Some(row) = pending_row else {
            return Ok(());
        };
        let eff = EffectId(child_op.namespace.clone());
        let contract = comp_contract
            .cloned()
            .or_else(|| self.contracts.get(&eff).cloned())
            .unwrap_or(EffectContract {
                id: eff,
                version: 1,
                kind: EffectKind::ExternalWrite,
                delivery: crate::ir::DeliveryPolicy::NoAutoRetry,
                dedup: DedupGuarantee::None,
                reconcile: None,
                compensate: None,
                payload_mode: crate::ir::PayloadMode::InlineJson,
            });
        let wire_input = match comp_input {
            Some(v) => v.clone(),
            None => row.payload,
        };
        let dedup_key = row.dedup_key;
        let _ = self.dispatch_outbox_attempt(
            row.attempt_id,
            &contract,
            child_op,
            &wire_input,
            dedup_key,
        )?;
        Ok(())
    }
}

impl InteractionHandler for LiveWorkerHandler<'_> {
    fn instance_id(&self) -> &str {
        &self.instance_id
    }

    fn on_perform(
        &mut self,
        _site_id: &SiteId,
        contract: &EffectContract,
        op_id: &OperationId,
        input: &Val,
    ) -> Result<Val, MachineError> {
        let mut is_retry = false;
        let op_key = op_id.canonical_key();
        let attempted_digest = input.canonical_digest();

        // 1. Unified causal prefix replay when resuming an existing workflow history (closes P1-02/P1-03!)
        if self.replay_cursor < self.replay_steps.len() {
            let step = self.replay_steps[self.replay_cursor].clone();
            let LiveRecordedStep::Perform {
                op_key: expected_key,
                op_id: expected_op_id,
                effect_id: expected_eff,
                input_digest: expected_digest,
                historical_outcome,
            } = step
            else {
                return Err(MachineError::ReplayOrderDivergence {
                    cursor: self.replay_cursor,
                    expected_op_key: step.describe(),
                    attempted_op_key: format!("perform:{op_key}"),
                });
            };
            if expected_key != op_key {
                return Err(MachineError::ReplayOrderDivergence {
                    cursor: self.replay_cursor,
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
            if let Some(rec_digest) = &expected_digest {
                if rec_digest != &attempted_digest {
                    return Err(MachineError::ReplayInputDivergence {
                        op_key,
                        recorded_digest: rec_digest.clone(),
                        attempted_digest,
                    });
                }
            } else if contract.kind == EffectKind::ReadOnly {
                return Err(MachineError::ReplayInputDivergence {
                    op_key,
                    recorded_digest: "<missing_readonly_input_digest>".to_string(),
                    attempted_digest,
                });
            }

            self.replay_cursor += 1;
            match (&contract.kind, historical_outcome) {
                (EffectKind::ExternalWrite, Some((JournalEventType::ReceiptCommitted, p))) => {
                    self.replayed_hits += 1;
                    let resolved = self.resolve_if_blob(p)?;
                    return Ok(Val::Outcome(OutcomeVal::Committed(Box::new(resolved))));
                }
                (EffectKind::ExternalWrite, Some((JournalEventType::ReceiptFailed, p))) => {
                    self.replayed_hits += 1;
                    let resolved = self.resolve_if_blob(p)?;
                    return Ok(Val::Outcome(OutcomeVal::Failed(Box::new(resolved))));
                }
                (EffectKind::ExternalWrite, Some((JournalEventType::ReceiptConflict, _))) => {
                    self.replayed_hits += 1;
                    return Ok(Val::Outcome(OutcomeVal::Unknown(Box::new(expected_op_id))));
                }
                (EffectKind::ExternalWrite, Some((JournalEventType::MarkedUnknown, _)))
                | (EffectKind::ExternalWrite, None) => {
                    if !self.retry_unknown_on_restart {
                        self.replayed_hits += 1;
                        return Ok(Val::Outcome(OutcomeVal::Unknown(Box::new(expected_op_id))));
                    }
                    is_retry = true;
                }
                (EffectKind::ReadOnly, Some((_, p))) => {
                    self.replayed_hits += 1;
                    let resolved = self.resolve_if_blob(p)?;
                    return Ok(resolved);
                }
                (_, Some((_, p))) => {
                    self.replayed_hits += 1;
                    let resolved = self.resolve_if_blob(p)?;
                    return Ok(resolved);
                }
                (_, None) => {
                    return Ok(Val::Outcome(OutcomeVal::Unknown(Box::new(expected_op_id))));
                }
            }
        } else if let Some((et, payload, rec_ro_digest)) = self
            .ledger
            .get_recorded_outcome_for_op(&self.instance_id, op_id)?
        {
            // Tail/event-handler idempotent lookup against already-recorded ledger state
            if contract.kind == EffectKind::ReadOnly {
                match rec_ro_digest {
                    Some(rec_digest) if rec_digest == attempted_digest => {}
                    Some(rec_digest) => {
                        return Err(MachineError::ReplayInputDivergence {
                            op_key,
                            recorded_digest: rec_digest,
                            attempted_digest,
                        });
                    }
                    None => {
                        return Err(MachineError::ReplayInputDivergence {
                            op_key,
                            recorded_digest: "<missing_readonly_input_digest>".to_string(),
                            attempted_digest,
                        });
                    }
                }
            } else if let Some(rec_digest) = self
                .ledger
                .get_obligation_input_digest(&self.instance_id, &op_key)?
                && rec_digest != attempted_digest
            {
                return Err(MachineError::ReplayInputDivergence {
                    op_key,
                    recorded_digest: rec_digest,
                    attempted_digest,
                });
            }

            match (contract.kind.clone(), &et) {
                (EffectKind::ExternalWrite, JournalEventType::ReceiptConflict) => {
                    self.replayed_hits += 1;
                    return Ok(Val::Outcome(OutcomeVal::Unknown(Box::new(op_id.clone()))));
                }
                (EffectKind::ExternalWrite, JournalEventType::ReceiptCommitted) => {
                    self.replayed_hits += 1;
                    let resolved = self.resolve_if_blob(payload)?;
                    return Ok(Val::Outcome(OutcomeVal::Committed(Box::new(resolved))));
                }
                (EffectKind::ExternalWrite, JournalEventType::ReceiptFailed) => {
                    self.replayed_hits += 1;
                    let resolved = self.resolve_if_blob(payload)?;
                    return Ok(Val::Outcome(OutcomeVal::Failed(Box::new(resolved))));
                }
                (EffectKind::ExternalWrite, JournalEventType::MarkedUnknown) => {
                    if !self.retry_unknown_on_restart {
                        self.replayed_hits += 1;
                        return Ok(Val::Outcome(OutcomeVal::Unknown(Box::new(op_id.clone()))));
                    }
                    is_retry = true;
                }
                _ => {
                    self.replayed_hits += 1;
                    let resolved = self.resolve_if_blob(payload)?;
                    return Ok(resolved);
                }
            }
        }

        // 2. Live ReadOnly dispatch
        if contract.kind == EffectKind::ReadOnly {
            let att = self.next_readonly_attempt(&contract.id);
            let reply = self
                .worker
                .invoke_readonly(
                    &self.instance_id,
                    self.epoch,
                    att,
                    op_id,
                    &contract.id,
                    contract.version,
                    self.deadline_ms,
                    input,
                    self.blobs,
                    self.max_inline_bytes,
                )
                .map_err(|e| MachineError::HandlerError(format!("readonly worker error: {e}")))?;
            self.live_dispatches += 1;
            let res = match reply {
                WorkerMessage::Completed { output, .. } => Val::ResultOk(Box::new(output)),
                WorkerMessage::Failed { error, .. } => Val::ResultErr(Box::new(error)),
                WorkerMessage::Unknown { reason, .. } => {
                    Val::ResultErr(Box::new(Val::Str(reason)))
                }
                other => {
                    return Err(MachineError::HandlerError(format!(
                        "unexpected readonly worker reply: {other:?}"
                    )));
                }
            };
            self.ledger.record_readonly_result(
                &self.instance_id,
                self.epoch,
                op_id,
                &contract.id,
                &attempted_digest,
                &res,
                self.now_ms,
            )?;
            return Ok(res);
        }

        // 3. Live ExternalWrite / ExternalWait / Streamed dispatch (intent persisted BEFORE wire send!)
        let (dedup_key, dedup_exp) = match &contract.dedup {
            DedupGuarantee::IdempotentBy { key_field, ttl_ms } => (
                input
                    .get_field(key_field)
                    .and_then(Val::as_str)
                    .map(str::to_string),
                Some(self.now_ms.saturating_add(*ttl_ms).min(MAX_SIM_CLOCK_MS)),
            ),
            DedupGuarantee::Transactional { .. } => (Some(op_id.business_key.clone()), None),
            DedupGuarantee::None => (None, None),
        };

        let (_, attempt_id) = if is_retry {
            self.ledger.record_retry_attempt(
                &self.instance_id,
                self.epoch,
                op_id,
                input,
                dedup_key.as_deref(),
                self.now_ms,
            )?
        } else {
            match self.ledger.record_initial_intent(
                &self.instance_id,
                self.epoch,
                op_id,
                &contract.id,
                contract.version,
                None,
                input,
                dedup_key.as_deref(),
                dedup_exp,
                self.now_ms,
            ) {
                Ok(v) => v,
                Err(LedgerError::AlreadyExists(_)) if self.retry_unknown_on_restart => {
                    self.ledger.record_retry_attempt(
                        &self.instance_id,
                        self.epoch,
                        op_id,
                        input,
                        dedup_key.as_deref(),
                        self.now_ms,
                    )?
                }
                Err(e) => return Err(e.into()),
            }
        };

        self.dispatch_outbox_attempt(attempt_id, contract, op_id, input, dedup_key)
    }

    fn on_race_start(
        &mut self,
        site_id: &SiteId,
        _left: &CoreExpr,
        _right: &CoreExpr,
    ) -> Result<RaceResolution, MachineError> {
        // Consume recorded RaceStarted during replay WITHOUT duplicating journal entries (closes P1-02!).
        if self.replay_cursor < self.replay_steps.len() {
            let step = self.replay_steps[self.replay_cursor].clone();
            let LiveRecordedStep::RaceStart {
                site_id: expected_site,
                winner_is_left,
                loser_executed,
            } = step
            else {
                return Err(MachineError::ReplayOrderDivergence {
                    cursor: self.replay_cursor,
                    expected_op_key: step.describe(),
                    attempted_op_key: format!("race_start:{}", site_id.0),
                });
            };
            if expected_site != site_id.0 {
                return Err(MachineError::ReplayOrderDivergence {
                    cursor: self.replay_cursor,
                    expected_op_key: format!("race_start:{expected_site}"),
                    attempted_op_key: format!("race_start:{}", site_id.0),
                });
            }
            self.replay_cursor += 1;
            self.replayed_hits += 1;
            return Ok(RaceResolution {
                winner_is_left,
                execute_loser_for_pending: loser_executed,
            });
        }

        self.ledger.record_race_started(
            &self.instance_id,
            self.epoch,
            &site_id.0,
            true,
            true,
            self.now_ms,
        )?;
        Ok(RaceResolution {
            winner_is_left: true,
            execute_loser_for_pending: true,
        })
    }

    fn on_race_finish(
        &mut self,
        site_id: &SiteId,
        winner_is_left: bool,
        loser_executed: bool,
        loser_touched_ops: &[OperationId],
    ) -> Result<Vec<OperationId>, MachineError> {
        // Consume recorded RaceResolved during replay WITHOUT duplicating journal entries (closes P1-02!).
        if self.replay_cursor < self.replay_steps.len() {
            let step = self.replay_steps[self.replay_cursor].clone();
            let LiveRecordedStep::RaceFinish {
                site_id: expected_site,
                pending_loser_ops,
            } = step
            else {
                return Err(MachineError::ReplayOrderDivergence {
                    cursor: self.replay_cursor,
                    expected_op_key: step.describe(),
                    attempted_op_key: format!("race_finish:{}", site_id.0),
                });
            };
            if expected_site != site_id.0 {
                return Err(MachineError::ReplayOrderDivergence {
                    cursor: self.replay_cursor,
                    expected_op_key: format!("race_finish:{expected_site}"),
                    attempted_op_key: format!("race_finish:{}", site_id.0),
                });
            }
            self.replay_cursor += 1;
            self.replayed_hits += 1;
            return Ok(pending_loser_ops);
        }

        let obls = self.ledger.list_obligations(&self.instance_id)?;
        let unsettled_keys: BTreeSet<String> = obls
            .into_iter()
            .filter(|o| o.state.is_unsettled())
            .map(|o| o.operation_id.canonical_key())
            .collect();
        let pending: Vec<OperationId> = loser_touched_ops
            .iter()
            .filter(|op| unsettled_keys.contains(&op.canonical_key()))
            .cloned()
            .collect();
        self.ledger.record_race_resolution(
            &self.instance_id,
            self.epoch,
            &site_id.0,
            winner_is_left,
            loser_executed,
            &pending,
            self.now_ms,
        )?;
        Ok(pending)
    }

    fn on_obligation_op(
        &mut self,
        site_id: &SiteId,
        target_ref: &OperationId,
        action: &ObligationAction,
        comp_contract: Option<&EffectContract>,
        evaluated_comp_key: Option<String>,
        evaluated_payload: Option<Val>,
    ) -> Result<Val, MachineError> {
        let action_digest =
            action.canonical_digest(evaluated_comp_key.as_deref(), evaluated_payload.as_ref());
        let target_key = target_ref.canonical_key();

        // Consume recorded ObligationOpRecorded during replay WITHOUT re-querying worker or duplicating rows (closes P1-03!).
        if self.replay_cursor < self.replay_steps.len() {
            let step = self.replay_steps[self.replay_cursor].clone();
            let LiveRecordedStep::ObligationOp {
                site_id: expected_site,
                op_key: expected_op_key,
                action_digest: expected_digest,
                result,
            } = step
            else {
                return Err(MachineError::ReplayOrderDivergence {
                    cursor: self.replay_cursor,
                    expected_op_key: step.describe(),
                    attempted_op_key: format!("obl:{}:{target_key}", site_id.0),
                });
            };
            if expected_site != site_id.0 || expected_op_key != target_key {
                return Err(MachineError::ReplayOrderDivergence {
                    cursor: self.replay_cursor,
                    expected_op_key: format!("obl:{expected_site}:{expected_op_key}"),
                    attempted_op_key: format!("obl:{}:{target_key}", site_id.0),
                });
            }
            if !expected_digest.is_empty() && expected_digest != action_digest {
                return Err(MachineError::ReplayInputDivergence {
                    op_key: target_key,
                    recorded_digest: expected_digest,
                    attempted_digest: action_digest,
                });
            }
            self.replay_cursor += 1;
            self.replayed_hits += 1;
            // Crash-recovery for Compensate: if the child outbox row is still unclaimed (`DISPATCHED`),
            // dispatch it now so compensation actually completes on resume (closes P1-01!).
            if matches!(action, ObligationAction::Compensate { .. })
                && let Val::OpRef(ref child_op) = result
            {
                self.dispatch_pending_compensation_child(
                    child_op,
                    comp_contract,
                    evaluated_payload.as_ref(),
                )?;
            }
            return self.resolve_if_blob(result);
        }

        let mut spawned_comp: Option<(OperationId, Val)> = None;
        let ledger_op = match action {
            ObligationAction::Settle => LedgerObligationOp::Settle,
            ObligationAction::Escalate { queue, .. } => LedgerObligationOp::Escalate {
                queue: queue.clone(),
                reason: evaluated_payload.unwrap_or(Val::Unit),
            },
            ObligationAction::Reconcile { query_effect } => {
                let query_entity_key = self
                    .ledger
                    .get_recorded_entity_key_for_op(&self.instance_id, target_ref)?
                    .unwrap_or_else(|| target_ref.business_key.clone());
                let q_op = OperationId::new(
                    self.instance_id.clone(),
                    query_effect.0.clone(),
                    query_entity_key.clone(),
                );
                let q_input = Val::record([
                    ("item_key", Val::Str(query_entity_key.clone())),
                    ("order_id", Val::Str(query_entity_key.clone())),
                    ("target_effect", Val::Str(target_ref.namespace.clone())),
                ]);
                // Look up declared contract version from Program contracts instead of hardcoding 1 (closes P2-01!).
                let q_contract_ver = self
                    .contracts
                    .get(query_effect)
                    .map(|c| c.version)
                    .unwrap_or(1);
                let att = self.next_readonly_attempt(query_effect);
                let (query_result, evidence_committed) = match self.worker.invoke_readonly(
                    &self.instance_id,
                    self.epoch,
                    att,
                    &q_op,
                    query_effect,
                    q_contract_ver,
                    self.deadline_ms,
                    &q_input,
                    self.blobs,
                    self.max_inline_bytes,
                ) {
                    Ok(WorkerMessage::Completed { output, .. }) => {
                        self.live_dispatches += 1;
                        match extract_query_fact(&output, &query_entity_key) {
                            Ok(b) => (Val::ResultOk(Box::new(Val::Bool(b))), Some(b)),
                            Err(msg) => (Val::ResultErr(Box::new(Val::Str(msg))), None),
                        }
                    }
                    Ok(WorkerMessage::Failed { error, .. }) => {
                        self.live_dispatches += 1;
                        (Val::ResultErr(Box::new(error)), None)
                    }
                    Ok(WorkerMessage::Unknown { reason, .. }) => {
                        self.live_dispatches += 1;
                        (Val::ResultErr(Box::new(Val::Str(reason))), None)
                    }
                    Ok(other) => (
                        Val::ResultErr(Box::new(Val::Str(format!(
                            "UNEXPECTED_RECONCILE_REPLY:{other:?}"
                        )))),
                        None,
                    ),
                    Err(e) => (
                        Val::ResultErr(Box::new(Val::Str(format!("RECONCILE_WORKER_ERROR:{e}")))),
                        None,
                    ),
                };
                LedgerObligationOp::Reconcile {
                    query_effect: query_effect.clone(),
                    query_result,
                    evidence_committed,
                }
            }
            ObligationAction::Compensate { comp_effect, .. } => {
                let comp_key =
                    evaluated_comp_key.unwrap_or_else(|| target_ref.business_key.clone());
                let child_op = OperationId::new(
                    self.instance_id.clone(),
                    comp_effect.0.clone(),
                    comp_key.clone(),
                );
                let payload = evaluated_payload.unwrap_or(Val::Unit);
                let (comp_contract_ver, dedup_key, dedup_expires_ms) = match comp_contract {
                    Some(c) => {
                        let (dk, de) = match &c.dedup {
                            DedupGuarantee::IdempotentBy { key_field, ttl_ms } => (
                                payload
                                    .get_field(key_field)
                                    .and_then(Val::as_str)
                                    .map(str::to_string),
                                Some(self.now_ms.saturating_add(*ttl_ms).min(MAX_SIM_CLOCK_MS)),
                            ),
                            DedupGuarantee::Transactional { .. } => (Some(comp_key), None),
                            DedupGuarantee::None => (None, None),
                        };
                        (c.version, dk, de)
                    }
                    None => (1, None, None),
                };
                spawned_comp = Some((child_op.clone(), payload.clone()));
                LedgerObligationOp::Compensate {
                    child_op_id: child_op,
                    comp_effect_id: comp_effect.clone(),
                    comp_contract_ver,
                    comp_input: payload,
                    dedup_key,
                    dedup_expires_ms,
                }
            }
        };

        let (_, out) = self.ledger.execute_obligation_op(
            &self.instance_id,
            self.epoch,
            &site_id.0,
            target_ref,
            &action_digest,
            ledger_op,
            self.now_ms,
        )?;

        // Immediately dispatch the spawned compensation child outbox attempt to the live worker (closes P1-01!).
        if let Some((child_op, comp_payload)) = spawned_comp {
            self.dispatch_pending_compensation_child(&child_op, comp_contract, Some(&comp_payload))?;
        }
        Ok(out)
    }
}

/// Parsed worker read-only query response supporting both binary `{ committed: Bool }` and
/// M7 multi-state `{ state: Str(...) }` responses (closes B-P1-01!).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExtractedQueryFact {
    Binary(bool),
    State(String),
}

/// Parse and verify a worker's read-only query response against `expected_item_key` (closes P1-07 & B-P1-01!).
/// - Bare `Val::Bool(b)` is accepted directly as `ExtractedQueryFact::Binary(b)`.
/// - `Val::Record` validates that if `item_key` or `order_id` is present, it MUST match
///   `expected_item_key` verbatim, and accepts either `state: Str(non-empty)` or `committed: Bool`.
pub fn extract_query_fact_typed(
    val: &Val,
    expected_item_key: &str,
) -> Result<ExtractedQueryFact, String> {
    if let Some(b) = val.as_bool() {
        return Ok(ExtractedQueryFact::Binary(b));
    }
    if let Val::Record(map) = val {
        for field in ["item_key", "order_id"] {
            if let Some(id_val) = map.get(field) {
                let Some(s) = id_val.as_str() else {
                    return Err(format!(
                        "QUERY_ITEM_KEY_INVALID: response `{field}` must be a string, got {id_val:?}"
                    ));
                };
                if s != expected_item_key {
                    return Err(format!(
                        "QUERY_ITEM_KEY_MISMATCH: expected `{expected_item_key}`, worker returned `{field}={s}`"
                    ));
                }
            }
        }
        if let Some(st) = map.get("state").and_then(Val::as_str)
            && !st.is_empty()
        {
            return Ok(ExtractedQueryFact::State(st.to_string()));
        }
        if let Some(b) = map.get("committed").and_then(Val::as_bool) {
            return Ok(ExtractedQueryFact::Binary(b));
        }
        return Err(format!(
            "QUERY_MISSING_FACT: response must contain `committed: Bool` or non-empty `state: Str`, got {val:?}"
        ));
    }
    Err(format!(
        "QUERY_NON_BOOLEAN_RESPONSE: expected Bool or Record{{committed|state}}, got {val:?}"
    ))
}

/// Binary-only compatibility wrapper for `extract_query_fact_typed`.
pub fn extract_query_fact(val: &Val, expected_item_key: &str) -> Result<bool, String> {
    match extract_query_fact_typed(val, expected_item_key)? {
        ExtractedQueryFact::Binary(b) => Ok(b),
        ExtractedQueryFact::State(st) => Err(format!(
            "QUERY_EXPECTED_BOOLEAN_GOT_STATE: received multi-state `{st}` for binary reconciliation"
        )),
    }
}

/// Execute a Mneme program live against SQLite WAL `Ledger`, `BlobStore`, and a real subprocess worker.
pub fn run_live_workflow(
    program: &Program,
    ledger: &mut Ledger,
    blobs: &mut BlobStore,
    worker: &mut StdioWorkerClient,
    instance_id: &str,
    mode: LiveRunMode,
    cfg: &LiveRunConfig,
) -> Result<LiveRunReport, String> {
    if let Err(errs) = program.static_validate() {
        return Err(format!("program static validation failed: {}", errs.join("; ")));
    }
    let content_hash = program.content_hash();
    let (epoch, resumed_existing_instance) = match ledger.get_instance(instance_id) {
        Ok(inst) => {
            if !inst.artifact_content_hash.is_empty() && inst.artifact_content_hash != content_hash {
                return Err(format!(
                    "ARTIFACT_MISMATCH: instance `{instance_id}` is bound to `{}` ({}), refusing to run `{}` ({content_hash}) without verified takeover (`mneme verify`/`mneme migrate`)",
                    inst.artifact_id.0, inst.artifact_content_hash, program.artifact_id.0
                ));
            }
            (inst.fencing_epoch, true)
        }
        Err(LedgerError::NotFound(_)) => {
            if !matches!(mode, LiveRunMode::Workflow(_)) {
                return Err(format!(
                    "instance `{instance_id}` not found for late-event/recovery run"
                ));
            }
            let inst = ledger
                .create_instance_for_program(instance_id, program, cfg.now_ms.min(MAX_SIM_CLOCK_MS))
                .map_err(|e| format!("create instance `{instance_id}`: {e}"))?;
            (inst.fencing_epoch, false)
        }
        Err(e) => return Err(format!("load instance `{instance_id}`: {e}")),
    };

    // Load causal history for unified prefix replay ONLY when executing the main workflow entrypoint
    let prior_events = if resumed_existing_instance && matches!(mode, LiveRunMode::Workflow(_)) {
        Some(
            ledger
                .list_events(instance_id)
                .map_err(|e| format!("load journal events for replay: {e}"))?,
        )
    } else {
        None
    };

    let (run_res, live_dispatches, replayed_hits, persisted_chunks, discarded_chunks) = {
        let mut handler = LiveWorkerHandler::new(
            instance_id,
            epoch,
            program.contracts.clone(),
            prior_events.as_deref(),
            ledger,
            blobs,
            worker,
            cfg,
        );
        let mut machine = Machine::new(program, &mut handler);
        let r = match mode {
            LiveRunMode::Workflow(args) => machine.run_workflow_validated(args),
            LiveRunMode::LateEvent { event, target_op } => machine
                .run_late_event(event, target_op)
                .and_then(|opt| {
                    opt.ok_or_else(|| {
                        MachineError::HandlerError(
                            "program defines no `on_late_event` handler".to_string(),
                        )
                    })
                }),
            LiveRunMode::UnknownRecovery { event, target_op } => machine
                .run_unknown_recovery(event, target_op)
                .and_then(|opt| {
                    opt.ok_or_else(|| {
                        MachineError::HandlerError(
                            "program defines no `on_unknown_recovery` handler".to_string(),
                        )
                    })
                }),
        }
        .map_err(|e| format!("machine execution failed: {e}"))?;
        (
            r,
            handler.live_dispatches,
            handler.replayed_hits,
            handler.persisted_stream_chunks,
            handler.discarded_stream_chunks,
        )
    };

    let unsettled_obligations = ledger
        .list_obligations(instance_id)
        .map_err(|e| format!("list obligations: {e}"))?
        .into_iter()
        .filter(|o| o.state.is_unsettled())
        .count();

    Ok(LiveRunReport {
        schema_version: "mneme.run.v1".to_string(),
        instance_id: instance_id.to_string(),
        artifact_id: program.artifact_id.0.clone(),
        artifact_content_hash: content_hash,
        fencing_epoch: epoch,
        resumed_existing_instance,
        value: run_res.value,
        fuel_used: run_res.fuel_used,
        trace_hash: run_res.trace_hash,
        live_dispatches,
        replayed_hits,
        persisted_stream_chunks: persisted_chunks,
        discarded_stream_chunks: discarded_chunks,
        unsettled_obligations,
    })
}

// =========================================================================
// Automated L4 Pre-Fetch & Fencing CAS Migration Executor (`mneme migrate`)
// =========================================================================

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
pub struct ExecutedPreFetch {
    pub query_effect: String,
    pub target_effect: String,
    pub item_key: String,
    pub committed: Option<bool>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub state: Option<String>,
    pub journal_seq: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
#[serde(rename_all = "SCREAMING_SNAKE_CASE")]
pub enum LiveMigrateOutcome {
    Upgraded,
    MigratedAndUpgraded,
    DryRunUpgradeReady,
    DryRunMigratePlan,
    Rejected,
    Pinned,
    PostPreFetchRejected,
    PostPreFetchNotUpgradeable,
    CasConflict,
}

#[derive(Debug, Clone)]
pub struct LiveMigrateConfig {
    pub now_ms: u64,
    pub max_inline_bytes: usize,
    pub deadline_ms: u64,
    pub dry_run: bool,
}

impl Default for LiveMigrateConfig {
    fn default() -> Self {
        Self {
            now_ms: current_unix_ms(),
            max_inline_bytes: 4096,
            deadline_ms: 10_000,
            dry_run: false,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
pub struct LiveMigrateReport {
    pub schema_version: String,
    pub instance_id: String,
    pub old_artifact: String,
    pub new_artifact: String,
    pub outcome: LiveMigrateOutcome,
    pub previous_epoch: Option<u64>,
    pub new_epoch: Option<u64>,
    pub planned_pre_fetches: Vec<PreFetchQuery>,
    pub executed_pre_fetches: Vec<ExecutedPreFetch>,
    pub initial_verification: VerificationReport,
    pub final_verification: Option<VerificationReport>,
    pub detail: String,
}

/// End-to-end automated cross-version migration & takeover executor (`mneme migrate`):
/// 1. Verifies takeover on the current atomic snapshot.
/// 2. If `RolloutDecision::Migrate` is emitted, executes every L4-synthesized `PreFetchQuery`
///    against the live old-release worker (validating response item_key identity) and atomically
///    records canonical `PreFetchedEvidence`.
/// 3. Re-verifies the updated snapshot to obtain an unforgeable `TakeoverTicket` (never bypasses L0–L4!).
/// 4. Commits ticket-authorized Fencing CAS (`fencing_epoch += 1`, switching `artifact_id` to `new_prog`).
#[allow(clippy::too_many_arguments)]
pub fn execute_live_migration(
    old_prog: &Program,
    new_prog: &Program,
    workflow_args: &[Val],
    ledger: &mut Ledger,
    blobs: &mut BlobStore,
    old_worker: Option<&mut StdioWorkerClient>,
    instance_id: &str,
    epistemic_ctx: Option<&EpistemicContext>,
    cfg: &LiveMigrateConfig,
) -> Result<LiveMigrateReport, String> {
    let now_ms = cfg.now_ms.min(MAX_SIM_CLOCK_MS);
    let initial = verify_takeover(
        old_prog,
        new_prog,
        workflow_args,
        ledger,
        instance_id,
        epistemic_ctx,
    );
    let prev_epoch = initial.snapshot.as_ref().map(|s| s.fencing_epoch);

    match initial.decision.clone() {
        RolloutDecision::Reject { violations } => Ok(LiveMigrateReport {
            schema_version: "mneme.migrate.v1".to_string(),
            instance_id: instance_id.to_string(),
            old_artifact: old_prog.artifact_id.0.clone(),
            new_artifact: new_prog.artifact_id.0.clone(),
            outcome: LiveMigrateOutcome::Rejected,
            previous_epoch: prev_epoch,
            new_epoch: None,
            planned_pre_fetches: Vec::new(),
            executed_pre_fetches: Vec::new(),
            initial_verification: initial,
            final_verification: None,
            detail: format!("Takeover rejected before migration: {}", violations.join("; ")),
        }),
        RolloutDecision::Pin { reason } => Ok(LiveMigrateReport {
            schema_version: "mneme.migrate.v1".to_string(),
            instance_id: instance_id.to_string(),
            old_artifact: old_prog.artifact_id.0.clone(),
            new_artifact: new_prog.artifact_id.0.clone(),
            outcome: LiveMigrateOutcome::Pinned,
            previous_epoch: prev_epoch,
            new_epoch: None,
            planned_pre_fetches: Vec::new(),
            executed_pre_fetches: Vec::new(),
            initial_verification: initial,
            final_verification: None,
            detail: format!("Instance remains pinned on old release: {reason}"),
        }),
        RolloutDecision::Upgrade => {
            if cfg.dry_run {
                return Ok(LiveMigrateReport {
                    schema_version: "mneme.migrate.v1".to_string(),
                    instance_id: instance_id.to_string(),
                    old_artifact: old_prog.artifact_id.0.clone(),
                    new_artifact: new_prog.artifact_id.0.clone(),
                    outcome: LiveMigrateOutcome::DryRunUpgradeReady,
                    previous_epoch: prev_epoch,
                    new_epoch: None,
                    planned_pre_fetches: Vec::new(),
                    executed_pre_fetches: Vec::new(),
                    initial_verification: initial,
                    final_verification: None,
                    detail: "Dry-run: instance is directly upgradeable with 0 pre-fetch queries"
                        .to_string(),
                });
            }
            let Some(ref ticket) = initial.takeover_ticket else {
                return Err("verifier returned Upgrade without a TakeoverTicket".to_string());
            };
            match ledger
                .try_upgrade_cas_authorized(ticket, now_ms)
                .map_err(|e| format!("CAS upgrade failed: {e}"))?
            {
                CasOutcome::Upgraded { new_epoch, .. } => Ok(LiveMigrateReport {
                    schema_version: "mneme.migrate.v1".to_string(),
                    instance_id: instance_id.to_string(),
                    old_artifact: old_prog.artifact_id.0.clone(),
                    new_artifact: new_prog.artifact_id.0.clone(),
                    outcome: LiveMigrateOutcome::Upgraded,
                    previous_epoch: prev_epoch,
                    new_epoch: Some(new_epoch),
                    planned_pre_fetches: Vec::new(),
                    executed_pre_fetches: Vec::new(),
                    initial_verification: initial,
                    final_verification: None,
                    detail: format!(
                        "Direct atomic Fencing CAS succeeded (epoch {:?} -> {new_epoch})",
                        prev_epoch
                    ),
                }),
                conflict @ CasOutcome::Conflict { .. } => Ok(LiveMigrateReport {
                    schema_version: "mneme.migrate.v1".to_string(),
                    instance_id: instance_id.to_string(),
                    old_artifact: old_prog.artifact_id.0.clone(),
                    new_artifact: new_prog.artifact_id.0.clone(),
                    outcome: LiveMigrateOutcome::CasConflict,
                    previous_epoch: prev_epoch,
                    new_epoch: None,
                    planned_pre_fetches: Vec::new(),
                    executed_pre_fetches: Vec::new(),
                    initial_verification: initial,
                    final_verification: None,
                    detail: format!("CAS conflict during direct upgrade: {conflict:?}"),
                }),
            }
        }
        RolloutDecision::Migrate {
            prefetch_plan: pre_fetch_plan,
            is_minimal,
        } => {
            if cfg.dry_run {
                return Ok(LiveMigrateReport {
                    schema_version: "mneme.migrate.v1".to_string(),
                    instance_id: instance_id.to_string(),
                    old_artifact: old_prog.artifact_id.0.clone(),
                    new_artifact: new_prog.artifact_id.0.clone(),
                    outcome: LiveMigrateOutcome::DryRunMigratePlan,
                    previous_epoch: prev_epoch,
                    new_epoch: None,
                    planned_pre_fetches: pre_fetch_plan,
                    executed_pre_fetches: Vec::new(),
                    initial_verification: initial,
                    final_verification: None,
                    detail: format!("Dry-run migration plan ready (is_minimal={is_minimal})"),
                });
            }
            let Some(worker) = old_worker else {
                return Err(format!(
                    "MIGRATE requires `--worker` (old-release worker serving retiring queries) to execute {} pre-fetch query(ies)",
                    pre_fetch_plan.len()
                ));
            };
            let epoch = prev_epoch.ok_or_else(|| {
                "missing snapshot fencing_epoch for migration pre-fetch".to_string()
            })?;

            let mut executed = Vec::with_capacity(pre_fetch_plan.len());
            for (idx, step) in pre_fetch_plan.iter().enumerate() {
                let q_eff = &step.query_effect;
                let t_eff = &step.target_effect;
                let q_contract_ver = old_prog
                    .contracts
                    .get(q_eff)
                    .map(|c| c.version)
                    .unwrap_or(1);
                let q_op = OperationId::new(
                    instance_id.to_string(),
                    q_eff.0.clone(),
                    step.item_key.clone(),
                );
                let target_op = OperationId::new(
                    instance_id.to_string(),
                    t_eff.0.clone(),
                    step.item_key.clone(),
                );
                let att = AttemptId(format!(
                    "mig:{}:{}:{}:{}:{}",
                    instance_id.len(),
                    instance_id,
                    q_eff.0.len(),
                    q_eff.0,
                    idx + 1
                ));
                let input = Val::record([
                    ("item_key", Val::Str(step.item_key.clone())),
                    ("order_id", Val::Str(step.item_key.clone())),
                    ("target_effect", Val::Str(t_eff.0.clone())),
                ]);
                let reply = worker
                    .invoke_readonly(
                        instance_id,
                        epoch,
                        att,
                        &q_op,
                        q_eff,
                        q_contract_ver,
                        cfg.deadline_ms,
                        &input,
                        blobs,
                        cfg.max_inline_bytes,
                    )
                    .map_err(|e| {
                        format!(
                            "pre-fetch query `{}` for `{}` failed: {e}",
                            q_eff.0, step.item_key
                        )
                    })?;
                let fact = match reply {
                    WorkerMessage::Completed { output, .. } => {
                        extract_query_fact_typed(&output, &step.item_key).map_err(|msg| {
                            format!(
                                "pre-fetch query `{}` for `{}` failed validation: {msg}",
                                q_eff.0, step.item_key
                            )
                        })?
                    }
                    WorkerMessage::Failed { error, .. } => {
                        return Err(format!(
                            "pre-fetch query `{}` for `{}` failed remotely: {error:?}",
                            q_eff.0, step.item_key
                        ));
                    }
                    WorkerMessage::Unknown { reason, .. } => {
                        return Err(format!(
                            "pre-fetch query `{}` for `{}` returned Unknown: {reason}",
                            q_eff.0, step.item_key
                        ));
                    }
                    other => {
                        return Err(format!(
                            "unexpected pre-fetch reply for `{}`: {other:?}",
                            step.item_key
                        ));
                    }
                };
                let (fact_payload, committed_opt, state_opt) = match fact {
                    ExtractedQueryFact::Binary(b) => (
                        Val::record([
                            ("item_key", Val::Str(step.item_key.clone())),
                            ("committed", Val::Bool(b)),
                        ]),
                        Some(b),
                        None,
                    ),
                    ExtractedQueryFact::State(st) => (
                        Val::record([
                            ("item_key", Val::Str(step.item_key.clone())),
                            ("state", Val::Str(st.clone())),
                        ]),
                        None,
                        Some(st),
                    ),
                };
                let seq = ledger
                    .record_public_fact(
                        instance_id,
                        epoch,
                        Some(&target_op),
                        Some(t_eff),
                        PublicFactKind::PreFetchedEvidence,
                        &fact_payload,
                        now_ms.saturating_add(idx as u64 + 1).min(MAX_SIM_CLOCK_MS),
                    )
                    .map_err(|e| {
                        format!(
                            "persist PreFetchedEvidence for `{}` failed: {e}",
                            step.item_key
                        )
                    })?;
                executed.push(ExecutedPreFetch {
                    query_effect: q_eff.0.clone(),
                    target_effect: t_eff.0.clone(),
                    item_key: step.item_key.clone(),
                    committed: committed_opt,
                    state: state_opt,
                    journal_seq: seq,
                });
            }

            // Re-verify on freshly persisted facts to obtain a genuine post-migration TakeoverTicket!
            let final_rep = verify_takeover(
                old_prog,
                new_prog,
                workflow_args,
                ledger,
                instance_id,
                epistemic_ctx,
            );
            match final_rep.decision.clone() {
                RolloutDecision::Upgrade => {}
                RolloutDecision::Reject { violations } => {
                    return Ok(LiveMigrateReport {
                        schema_version: "mneme.migrate.v1".to_string(),
                        instance_id: instance_id.to_string(),
                        old_artifact: old_prog.artifact_id.0.clone(),
                        new_artifact: new_prog.artifact_id.0.clone(),
                        outcome: LiveMigrateOutcome::PostPreFetchRejected,
                        previous_epoch: prev_epoch,
                        new_epoch: None,
                        planned_pre_fetches: pre_fetch_plan,
                        executed_pre_fetches: executed,
                        initial_verification: initial,
                        final_verification: Some(final_rep),
                        detail: format!(
                            "Re-verification after pre-fetch was REJECTED: {}",
                            violations.join("; ")
                        ),
                    });
                }
                _ => {
                    return Ok(LiveMigrateReport {
                        schema_version: "mneme.migrate.v1".to_string(),
                        instance_id: instance_id.to_string(),
                        old_artifact: old_prog.artifact_id.0.clone(),
                        new_artifact: new_prog.artifact_id.0.clone(),
                        outcome: LiveMigrateOutcome::PostPreFetchNotUpgradeable,
                        previous_epoch: prev_epoch,
                        new_epoch: None,
                        planned_pre_fetches: pre_fetch_plan,
                        executed_pre_fetches: executed,
                        initial_verification: initial,
                        final_verification: Some(final_rep),
                        detail: "Re-verification after pre-fetch did not converge to Upgrade; CAS aborted"
                            .to_string(),
                    });
                }
            }
            let Some(ref ticket) = final_rep.takeover_ticket else {
                return Err("post-prefetch verification returned Upgrade without ticket".to_string());
            };
            let cas_ts = now_ms
                .saturating_add(executed.len() as u64 + 2)
                .min(MAX_SIM_CLOCK_MS);
            match ledger
                .try_upgrade_cas_authorized(ticket, cas_ts)
                .map_err(|e| format!("post-prefetch CAS upgrade failed: {e}"))?
            {
                CasOutcome::Upgraded { new_epoch, .. } => Ok(LiveMigrateReport {
                    schema_version: "mneme.migrate.v1".to_string(),
                    instance_id: instance_id.to_string(),
                    old_artifact: old_prog.artifact_id.0.clone(),
                    new_artifact: new_prog.artifact_id.0.clone(),
                    outcome: LiveMigrateOutcome::MigratedAndUpgraded,
                    previous_epoch: prev_epoch,
                    new_epoch: Some(new_epoch),
                    planned_pre_fetches: pre_fetch_plan,
                    executed_pre_fetches: executed,
                    initial_verification: initial,
                    final_verification: Some(final_rep),
                    detail: format!(
                        "Executed L4 pre-fetch plan, re-verified Upgrade, and committed Fencing CAS (epoch {:?} -> {new_epoch})",
                        prev_epoch
                    ),
                }),
                conflict @ CasOutcome::Conflict { .. } => Ok(LiveMigrateReport {
                    schema_version: "mneme.migrate.v1".to_string(),
                    instance_id: instance_id.to_string(),
                    old_artifact: old_prog.artifact_id.0.clone(),
                    new_artifact: new_prog.artifact_id.0.clone(),
                    outcome: LiveMigrateOutcome::CasConflict,
                    previous_epoch: prev_epoch,
                    new_epoch: None,
                    planned_pre_fetches: pre_fetch_plan,
                    executed_pre_fetches: executed,
                    initial_verification: initial,
                    final_verification: Some(final_rep),
                    detail: format!("CAS conflict after pre-fetch: {conflict:?}"),
                }),
            }
        }
    }
}

pub fn current_unix_ms() -> u64 {
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_millis() as u64)
        .unwrap_or(1_000)
        .min(MAX_SIM_CLOCK_MS)
}
