//! Obligation state machine, race boundaries, streams, approvals, compensation children,
//! and monotonic reconciliation evidence scanning.

use crate::ir::{AttemptId, EffectId, OperationId, Val};
use crate::ledger::cas::{get_instance_conn, refresh_obligation_hash_tx};
use crate::ledger::outbox::{alloc_attempt_id_tx, append_event_tx, check_epoch_exact_tx};
use crate::ledger::schema::Ledger;
use crate::ledger::types::{
    ApprovalResolveOutcome, ExternalFactStatus, JournalEventType, LedgerError, LedgerObligationOp,
    ObligationState, PublicFactKind, checked_sql_i64, extract_prefetched_fact,
};
use rusqlite::{OptionalExtension, TransactionBehavior, params};

impl Ledger {
    /// Persist deterministic Race start boundary (winner choice + whether loser executes; fixes P0-3!).
    pub fn record_race_started(
        &mut self,
        instance_id: &str,
        emitter_epoch: u64,
        site_id: &str,
        winner_is_left: bool,
        loser_executed: bool,
        timestamp_ms: u64,
    ) -> Result<u64, LedgerError> {
        let tx = self
            .conn
            .transaction_with_behavior(TransactionBehavior::Immediate)?;
        let cur_epoch = check_epoch_exact_tx(&tx, instance_id, emitter_epoch)?;
        let payload = Val::record([
            ("site_id", Val::Str(site_id.to_string())),
            ("winner_is_left", Val::Bool(winner_is_left)),
            ("loser_executed", Val::Bool(loser_executed)),
        ]);
        let seq = append_event_tx(
            &tx,
            instance_id,
            None,
            None,
            None,
            &JournalEventType::RaceStarted,
            None,
            &payload,
            cur_epoch,
            timestamp_ms,
        )?;
        tx.commit()?;
        Ok(seq)
    }

    /// Persist deterministic Race completion boundary (winner + pending loser obligations).
    #[allow(clippy::too_many_arguments)]
    pub fn record_race_resolution(
        &mut self,
        instance_id: &str,
        emitter_epoch: u64,
        site_id: &str,
        winner_is_left: bool,
        loser_executed: bool,
        pending_loser_ops: &[OperationId],
        timestamp_ms: u64,
    ) -> Result<u64, LedgerError> {
        let tx = self
            .conn
            .transaction_with_behavior(TransactionBehavior::Immediate)?;
        let cur_epoch = check_epoch_exact_tx(&tx, instance_id, emitter_epoch)?;
        let payload = Val::record([
            ("site_id", Val::Str(site_id.to_string())),
            ("winner_is_left", Val::Bool(winner_is_left)),
            ("loser_executed", Val::Bool(loser_executed)),
            (
                "pending_loser_ops",
                Val::List(
                    pending_loser_ops
                        .iter()
                        .map(|op| {
                            Val::record([
                                ("instance_id", Val::Str(op.instance_id.clone())),
                                ("namespace", Val::Str(op.namespace.clone())),
                                ("business_key", Val::Str(op.business_key.clone())),
                            ])
                        })
                        .collect(),
                ),
            ),
        ]);
        let seq = append_event_tx(
            &tx,
            instance_id,
            None,
            None,
            None,
            &JournalEventType::RaceResolved,
            None,
            &payload,
            cur_epoch,
            timestamp_ms,
        )?;
        tx.commit()?;
        Ok(seq)
    }

    /// Atomically apply an `ObligationOp` state transition (or compensation child spawn) AND
    /// persist its exact `ObligationOpRecorded` replay event (with full `action_digest`) in ONE tx!
    /// Closes P0-2 split-transaction crash hole completely!
    #[allow(clippy::too_many_arguments)]
    pub fn execute_obligation_op(
        &mut self,
        instance_id: &str,
        emitter_epoch: u64,
        site_id: &str,
        target_op: &OperationId,
        action_digest: &str,
        op: LedgerObligationOp,
        timestamp_ms: u64,
    ) -> Result<(u64, Val), LedgerError> {
        let tx = self
            .conn
            .transaction_with_behavior(TransactionBehavior::Immediate)?;
        let cur_epoch = check_epoch_exact_tx(&tx, instance_id, emitter_epoch)?;

        let result_val = match op {
            LedgerObligationOp::Settle => {
                transition_obligation_in_tx(
                    &tx,
                    instance_id,
                    cur_epoch,
                    target_op,
                    ObligationState::Settled,
                    &Val::Str("settled".to_string()),
                    timestamp_ms,
                )?;
                Val::Bool(true)
            }
            LedgerObligationOp::Escalate { queue, reason } => {
                transition_obligation_in_tx(
                    &tx,
                    instance_id,
                    cur_epoch,
                    target_op,
                    ObligationState::Escalated { queue },
                    &reason,
                    timestamp_ms,
                )?;
                Val::OpRef(Box::new(target_op.clone()))
            }
            LedgerObligationOp::Reconcile {
                query_effect,
                query_result,
                evidence_committed,
            } => {
                // Derive evidence strictly from `query_result` and reject any contradictory caller flag (closes P0!)
                let derived_committed = match &query_result {
                    Val::ResultOk(inner) => inner.as_bool(),
                    _ => None,
                };
                if evidence_committed.is_some() && evidence_committed != derived_committed {
                    return Err(LedgerError::InvalidTransition(format!(
                        "RECONCILE_EVIDENCE_MISMATCH: caller supplied evidence_committed={evidence_committed:?}, but query_result yielded {derived_committed:?}"
                    )));
                }
                transition_obligation_in_tx(
                    &tx,
                    instance_id,
                    cur_epoch,
                    target_op,
                    ObligationState::Reconciling,
                    &Val::Str(query_effect.0.clone()),
                    timestamp_ms,
                )?;
                if let Some(committed) = derived_committed {
                    let target_eff = EffectId(target_op.namespace.clone());
                    append_event_tx(
                        &tx,
                        instance_id,
                        None,
                        Some(target_op),
                        Some(&target_eff),
                        &JournalEventType::PreFetchedEvidence,
                        None,
                        &Val::record([
                            ("item_key", Val::Str(target_op.business_key.clone())),
                            ("committed", Val::Bool(committed)),
                            ("source_query", Val::Str(query_effect.0)),
                        ]),
                        cur_epoch,
                        timestamp_ms,
                    )?;
                }
                query_result
            }
            LedgerObligationOp::Compensate {
                child_op_id,
                comp_effect_id,
                comp_contract_ver,
                comp_input,
                dedup_key,
                dedup_expires_ms,
            } => {
                let _ = spawn_compensation_child_in_tx(
                    &tx,
                    instance_id,
                    cur_epoch,
                    target_op,
                    &child_op_id,
                    &comp_effect_id,
                    comp_contract_ver,
                    &comp_input,
                    dedup_key.as_deref(),
                    dedup_expires_ms,
                    timestamp_ms,
                )?;
                Val::OpRef(Box::new(child_op_id))
            }
        };

        let payload = Val::record([
            ("site_id", Val::Str(site_id.to_string())),
            ("action_digest", Val::Str(action_digest.to_string())),
            ("result", result_val.clone()),
        ]);
        let seq = append_event_tx(
            &tx,
            instance_id,
            None,
            Some(target_op),
            None,
            &JournalEventType::ObligationOpRecorded,
            None,
            &payload,
            cur_epoch,
            timestamp_ms,
        )?;

        refresh_obligation_hash_tx(&tx, instance_id)?;
        tx.commit()?;
        Ok((seq, result_val))
    }

    /// Enforce strict monotonic stream state machine per `(instance_id, correlation_id, stream_id)`
    /// (closes P0-8!). Display-only chunks update stream sequence/finality WITHOUT bloating `journal_events`.
    /// Duplicate/out-of-order `chunk_seq` and ANY chunk arriving after `is_final == true` are rejected!
    #[allow(clippy::too_many_arguments)]
    pub fn record_stream_chunk(
        &mut self,
        instance_id: &str,
        emitter_epoch: u64,
        correlation_id: &str,
        stream_id: &str,
        chunk_seq: u64,
        decision_bearing: bool,
        is_final: bool,
        truncated: bool,
        chunk: &Val,
        timestamp_ms: u64,
    ) -> Result<Option<u64>, LedgerError> {
        // Prevent signed SQLite i64 wraparound (`u64::MAX as i64 == -1` allowing 0 after u64::MAX; closes P0-8!)
        if chunk_seq > i64::MAX as u64 {
            return Err(LedgerError::InvalidTransition(format!(
                "STREAM_CHUNK_SEQ_OVERFLOW: chunk_seq={chunk_seq} exceeds i64::MAX"
            )));
        }
        let tx = self
            .conn
            .transaction_with_behavior(TransactionBehavior::Immediate)?;
        let cur_epoch = check_epoch_exact_tx(&tx, instance_id, emitter_epoch)?;

        let existing: Option<(Option<i64>, i64)> = tx
            .query_row(
                "SELECT last_chunk_seq, finalized FROM streams
                 WHERE instance_id = ?1 AND correlation_id = ?2 AND stream_id = ?3",
                params![instance_id, correlation_id, stream_id],
                |r| Ok((r.get(0)?, r.get(1)?)),
            )
            .optional()?;

        if let Some((last_seq, finalized)) = existing {
            if finalized != 0 {
                return Err(LedgerError::InvalidTransition(format!(
                    "STREAM_ALREADY_FINALIZED: stream `{stream_id}` (corr `{correlation_id}`) rejected chunk_seq={chunk_seq}"
                )));
            }
            if let Some(prev) = last_seq
                && (chunk_seq as i64) <= prev
            {
                return Err(LedgerError::InvalidTransition(format!(
                    "STREAM_NON_MONOTONIC_SEQ: stream `{stream_id}` (corr `{correlation_id}`) got chunk_seq={chunk_seq} <= last={prev}"
                )));
            }
            tx.execute(
                "UPDATE streams SET last_chunk_seq = ?1, finalized = ?2
                 WHERE instance_id = ?3 AND correlation_id = ?4 AND stream_id = ?5",
                params![
                    chunk_seq as i64,
                    i64::from(is_final),
                    instance_id,
                    correlation_id,
                    stream_id,
                ],
            )?;
        } else {
            tx.execute(
                "INSERT INTO streams (instance_id, correlation_id, stream_id, last_chunk_seq, finalized)
                 VALUES (?1, ?2, ?3, ?4, ?5)",
                params![
                    instance_id,
                    correlation_id,
                    stream_id,
                    chunk_seq as i64,
                    i64::from(is_final),
                ],
            )?;
        }

        if !decision_bearing {
            tx.commit()?;
            return Ok(None);
        }

        let payload = Val::record([
            ("correlation_id", Val::Str(correlation_id.to_string())),
            ("stream_id", Val::Str(stream_id.to_string())),
            ("chunk_seq", Val::Int(chunk_seq as i64)),
            ("is_final", Val::Bool(is_final)),
            ("truncated", Val::Bool(truncated)),
            ("chunk", chunk.clone()),
        ]);
        let seq = append_event_tx(
            &tx,
            instance_id,
            None,
            None,
            None,
            &JournalEventType::StreamChunkCommitted,
            None,
            &payload,
            cur_epoch,
            timestamp_ms,
        )?;
        tx.commit()?;
        Ok(Some(seq))
    }

    /// Register a long-lived human approval subscription scoped by `(instance_id, correlation_id)`
    /// and bound to an existing obligation `op_key` (fixes P1-approvals!).
    /// Idempotent when called repeatedly with identical `(op_key, expires_ms)`.
    pub fn register_approval_subscription(
        &mut self,
        instance_id: &str,
        emitter_epoch: u64,
        correlation_id: &str,
        op_key: &str,
        expires_ms: u64,
    ) -> Result<(), LedgerError> {
        let expires_i64 = checked_sql_i64("expires_ms", expires_ms)?;
        let tx = self
            .conn
            .transaction_with_behavior(TransactionBehavior::Immediate)?;
        let _ = check_epoch_exact_tx(&tx, instance_id, emitter_epoch)?;

        // Verify referenced obligation exists in this instance!
        let ob_exists: Option<i64> = tx
            .query_row(
                "SELECT 1 FROM obligations WHERE instance_id = ?1 AND op_key = ?2",
                params![instance_id, op_key],
                |r| r.get(0),
            )
            .optional()?;
        if ob_exists.is_none() {
            return Err(LedgerError::NotFound(format!(
                "obligation `{op_key}` not found in instance `{instance_id}`"
            )));
        }

        // Idempotent scoped registration
        let existing: Option<(String, i64)> = tx
            .query_row(
                "SELECT op_key, expires_ms FROM approvals WHERE instance_id = ?1 AND correlation_id = ?2",
                params![instance_id, correlation_id],
                |r| Ok((r.get(0)?, r.get(1)?)),
            )
            .optional()?;
        if let Some((prev_op, prev_exp)) = existing {
            if prev_op == op_key && prev_exp == expires_i64 {
                tx.commit()?;
                return Ok(());
            }
            return Err(LedgerError::AlreadyExists(format!(
                "approval `({instance_id}, {correlation_id})` already bound to `{prev_op}` (exp={prev_exp})"
            )));
        }

        tx.execute(
            "INSERT INTO approvals (
                instance_id, correlation_id, op_key, status, expires_ms,
                decision_payload_json, resolved_at_ms
             ) VALUES (?1, ?2, ?3, 'PENDING', ?4, NULL, NULL)",
            params![instance_id, correlation_id, op_key, expires_i64],
        )?;
        tx.commit()?;
        Ok(())
    }

    /// Scoped, idempotent, conflict-checked human approval callback resolution (fixes P1-approvals!).
    /// Atomically updates the linked obligation state in the same transaction.
    pub fn resolve_approval(
        &mut self,
        instance_id: &str,
        correlation_id: &str,
        decision_payload: &Val,
        now_ms: u64,
    ) -> Result<ApprovalResolveOutcome, LedgerError> {
        let now_i64 = checked_sql_i64("now_ms", now_ms)?;
        let tx = self
            .conn
            .transaction_with_behavior(TransactionBehavior::Immediate)?;
        let row: Option<(String, String, i64, Option<String>)> = tx
            .query_row(
                "SELECT op_key, status, expires_ms, decision_payload_json
                 FROM approvals WHERE instance_id = ?1 AND correlation_id = ?2",
                params![instance_id, correlation_id],
                |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?, r.get(3)?)),
            )
            .optional()?;
        let (op_key, status, expires_ms, prev_dec_json) = row.ok_or_else(|| {
            LedgerError::NotFound(format!("approval `({instance_id}, {correlation_id})`"))
        })?;

        let payload_json = serde_json::to_string(decision_payload)?;
        if status == "RESOLVED" {
            if prev_dec_json.as_deref() == Some(payload_json.as_str()) {
                tx.commit()?;
                return Ok(ApprovalResolveOutcome::DuplicateIgnored);
            }
            return Err(LedgerError::InvalidTransition(format!(
                "APPROVAL_CONFLICTING_DECISION on `({instance_id}, {correlation_id})`"
            )));
        }

        let inst = get_instance_conn(&tx, instance_id)?;
        let ob_row: Option<(String, String)> = tx
            .query_row(
                "SELECT operation_id_json, state_json FROM obligations WHERE instance_id = ?1 AND op_key = ?2",
                params![instance_id, op_key],
                |r| Ok((r.get(0)?, r.get(1)?)),
            )
            .optional()?;
        let (op_id_opt, ob_state_opt): (Option<OperationId>, Option<ObligationState>) = match ob_row {
            Some((oj, sj)) => (Some(serde_json::from_str(&oj)?), Some(serde_json::from_str(&sj)?)),
            None => (None, None),
        };

        if status == "EXPIRED" || now_i64 > expires_ms {
            if status != "EXPIRED" {
                tx.execute(
                    "UPDATE approvals SET status = 'EXPIRED', resolved_at_ms = ?1
                     WHERE instance_id = ?2 AND correlation_id = ?3",
                    params![now_i64, instance_id, correlation_id],
                )?;
                let seq = append_event_tx(
                    &tx,
                    instance_id,
                    None,
                    op_id_opt.as_ref(),
                    None,
                    &JournalEventType::ApprovalExpired,
                    None,
                    &Val::record([
                        ("correlation_id", Val::Str(correlation_id.to_string())),
                        ("op_key", Val::Str(op_key.clone())),
                    ]),
                    inst.fencing_epoch,
                    now_ms,
                )?;
                if let Some(st) = ob_state_opt
                    && st.is_unsettled()
                    && !matches!(st, ObligationState::Escalated { .. })
                {
                    tx.execute(
                        "UPDATE obligations SET state_json = ?1, updated_seq = ?2
                         WHERE instance_id = ?3 AND op_key = ?4",
                        params![
                            serde_json::to_string(&ObligationState::Escalated {
                                queue: "approval-expired".to_string()
                            })?,
                            seq as i64,
                            instance_id,
                            op_key,
                        ],
                    )?;
                    refresh_obligation_hash_tx(&tx, instance_id)?;
                }
            }
            tx.commit()?;
            return Ok(ApprovalResolveOutcome::AlreadyExpired);
        }

        tx.execute(
            "UPDATE approvals SET status = 'RESOLVED', decision_payload_json = ?1, resolved_at_ms = ?2
             WHERE instance_id = ?3 AND correlation_id = ?4",
            params![payload_json, now_ms as i64, instance_id, correlation_id],
        )?;
        let seq = append_event_tx(
            &tx,
            instance_id,
            None,
            op_id_opt.as_ref(),
            None,
            &JournalEventType::ApprovalResolved,
            None,
            &Val::record([
                ("correlation_id", Val::Str(correlation_id.to_string())),
                ("op_key", Val::Str(op_key.clone())),
                ("decision", decision_payload.clone()),
            ]),
            inst.fencing_epoch,
            now_ms,
        )?;
        // Respect obligation state machine & explicit approval decision (closes P1-4 / P0 bypass!):
        // - ONLY explicit approval settles `Escalated | Reconciling | CommittedUnconsumed`.
        // - Explicit rejection or non-approved payload NEVER settles; escalates to `approval-rejected`.
        // - `Unknown | Requested | InFlight` obligations NEVER jump directly to `Settled` via approval!
        let approved = is_explicit_approval(decision_payload);
        if let Some(st) = ob_state_opt
            && st.is_unsettled()
        {
            let next_st = if approved
                && matches!(
                    st,
                    ObligationState::Escalated { .. }
                        | ObligationState::Reconciling
                        | ObligationState::CommittedUnconsumed
                ) {
                Some(ObligationState::Settled)
            } else if !approved {
                Some(ObligationState::Escalated {
                    queue: "approval-rejected".to_string(),
                })
            } else {
                Some(ObligationState::Escalated {
                    queue: "approval-needs-reconcile".to_string(),
                })
            };
            if let Some(ns) = next_st {
                tx.execute(
                    "UPDATE obligations SET state_json = ?1, updated_seq = ?2
                     WHERE instance_id = ?3 AND op_key = ?4",
                    params![
                        serde_json::to_string(&ns)?,
                        seq as i64,
                        instance_id,
                        op_key,
                    ],
                )?;
                refresh_obligation_hash_tx(&tx, instance_id)?;
            }
        }
        tx.commit()?;
        Ok(ApprovalResolveOutcome::Resolved)
    }

    /// Deterministically expire all pending approvals whose `expires_ms < now_ms`,
    /// escalating their linked unsettled obligations atomically.
    pub fn expire_pending_approvals(
        &mut self,
        instance_id: &str,
        now_ms: u64,
    ) -> Result<usize, LedgerError> {
        let now_i64 = checked_sql_i64("now_ms", now_ms)?;
        let tx = self
            .conn
            .transaction_with_behavior(TransactionBehavior::Immediate)?;
        let inst = get_instance_conn(&tx, instance_id)?;
        let mut stmt = tx.prepare_cached(
            "SELECT correlation_id, op_key FROM approvals
             WHERE instance_id = ?1 AND status = 'PENDING' AND expires_ms < ?2
             ORDER BY correlation_id ASC",
        )?;
        let expired: Vec<(String, String)> = stmt
            .query_map(params![instance_id, now_i64], |r| {
                Ok((r.get(0)?, r.get(1)?))
            })?
            .collect::<Result<Vec<_>, _>>()?;
        drop(stmt);

        let mut obls_changed = false;
        for (cid, op_key) in &expired {
            tx.execute(
                "UPDATE approvals SET status = 'EXPIRED', resolved_at_ms = ?1
                 WHERE instance_id = ?2 AND correlation_id = ?3",
                params![now_i64, instance_id, cid],
            )?;
            let ob_row: Option<(String, String)> = tx
                .query_row(
                    "SELECT operation_id_json, state_json FROM obligations WHERE instance_id = ?1 AND op_key = ?2",
                    params![instance_id, op_key],
                    |r| Ok((r.get(0)?, r.get(1)?)),
                )
                .optional()?;
            let (op_id_opt, ob_state_opt): (Option<OperationId>, Option<ObligationState>) = match ob_row {
                Some((oj, sj)) => (Some(serde_json::from_str(&oj)?), Some(serde_json::from_str(&sj)?)),
                None => (None, None),
            };
            let seq = append_event_tx(
                &tx,
                instance_id,
                None,
                op_id_opt.as_ref(),
                None,
                &JournalEventType::ApprovalExpired,
                None,
                &Val::record([
                    ("correlation_id", Val::Str(cid.clone())),
                    ("op_key", Val::Str(op_key.clone())),
                ]),
                inst.fencing_epoch,
                now_ms,
            )?;
            if let Some(st) = ob_state_opt
                && st.is_unsettled()
                && !matches!(st, ObligationState::Escalated { .. })
            {
                tx.execute(
                    "UPDATE obligations SET state_json = ?1, updated_seq = ?2
                     WHERE instance_id = ?3 AND op_key = ?4",
                    params![
                        serde_json::to_string(&ObligationState::Escalated {
                            queue: "approval-expired".to_string()
                        })?,
                        seq as i64,
                        instance_id,
                        op_key,
                    ],
                )?;
                obls_changed = true;
            }
        }
        if obls_changed {
            refresh_obligation_hash_tx(&tx, instance_id)?;
        }
        tx.commit()?;
        Ok(expired.len())
    }


    /// Strict state-machine validated obligation transition (fixes P0-7!).
    /// Requires recorded reconciliation evidence before leaving `Reconciling -> Settled | CommittedUnconsumed | Failed`.
    pub fn transition_obligation(
        &mut self,
        instance_id: &str,
        emitter_epoch: u64,
        op_id: &OperationId,
        new_state: ObligationState,
        note: &Val,
        timestamp_ms: u64,
    ) -> Result<u64, LedgerError> {
        let tx = self
            .conn
            .transaction_with_behavior(TransactionBehavior::Immediate)?;
        let cur_epoch = check_epoch_exact_tx(&tx, instance_id, emitter_epoch)?;
        let seq = transition_obligation_in_tx(
            &tx,
            instance_id,
            cur_epoch,
            op_id,
            new_state,
            note,
            timestamp_ms,
        )?;
        refresh_obligation_hash_tx(&tx, instance_id)?;
        tx.commit()?;
        Ok(seq)
    }

    /// Atomically transition a parent obligation to `Compensating` AND create its UNIQUE linked child
    /// compensation obligation + outbox entry in a single transaction (fixes P0-7!).
    #[allow(clippy::too_many_arguments)]
    pub fn spawn_compensation_child(
        &mut self,
        instance_id: &str,
        emitter_epoch: u64,
        parent_op_id: &OperationId,
        child_op_id: &OperationId,
        comp_effect_id: &EffectId,
        comp_contract_ver: u32,
        comp_input: &Val,
        dedup_key: Option<&str>,
        dedup_expires_ms: Option<u64>,
        timestamp_ms: u64,
    ) -> Result<(u64, AttemptId), LedgerError> {
        let tx = self
            .conn
            .transaction_with_behavior(TransactionBehavior::Immediate)?;
        let cur_epoch = check_epoch_exact_tx(&tx, instance_id, emitter_epoch)?;
        let out = spawn_compensation_child_in_tx(
            &tx,
            instance_id,
            cur_epoch,
            parent_op_id,
            child_op_id,
            comp_effect_id,
            comp_contract_ver,
            comp_input,
            dedup_key,
            dedup_expires_ms,
            timestamp_ms,
        )?;
        refresh_obligation_hash_tx(&tx, instance_id)?;
        tx.commit()?;
        Ok(out)
    }

    /// Record a read-only query result bound to its exact `input_digest` (closes P0-2!).
    #[allow(clippy::too_many_arguments)]
    pub fn record_readonly_result(
        &mut self,
        instance_id: &str,
        emitter_epoch: u64,
        op_id: &OperationId,
        effect_id: &EffectId,
        input_digest: &str,
        result: &Val,
        timestamp_ms: u64,
    ) -> Result<u64, LedgerError> {
        if input_digest.trim().is_empty() {
            return Err(LedgerError::InvalidTransition(
                "READONLY_MISSING_INPUT_DIGEST: input_digest must be non-empty".to_string(),
            ));
        }
        let tx = self
            .conn
            .transaction_with_behavior(TransactionBehavior::Immediate)?;
        let cur_epoch = check_epoch_exact_tx(&tx, instance_id, emitter_epoch)?;
        let seq = append_event_tx(
            &tx,
            instance_id,
            None,
            Some(op_id),
            Some(effect_id),
            &JournalEventType::ReadOnlyRecorded,
            Some(input_digest),
            result,
            cur_epoch,
            timestamp_ms,
        )?;
        tx.commit()?;
        Ok(seq)
    }

    /// Transition an obligation to `Unknown` ONLY if it is currently `Requested` or `InFlight`.
    /// Returns `Ok(true)` if transitioned, `Ok(false)` if ALREADY `Unknown`/terminal (`CommittedUnconsumed`,
    /// `Failed`, `Settled`), and propagates all other errors (`FencingRejected`, `IntegerOverflow`,
    /// `NotFound`, `Sql`, or illegal state transitions such as `Reconciling`/`Compensating`/`Escalated`).
    pub fn mark_unknown_if_in_flight(
        &mut self,
        instance_id: &str,
        emitter_epoch: u64,
        op_id: &OperationId,
        note: &Val,
        timestamp_ms: u64,
    ) -> Result<bool, LedgerError> {
        let tx = self
            .conn
            .transaction_with_behavior(TransactionBehavior::Immediate)?;
        let cur_epoch = check_epoch_exact_tx(&tx, instance_id, emitter_epoch)?;
        let op_key = op_id.canonical_key();
        let prev_json: Option<String> = tx
            .query_row(
                "SELECT state_json FROM obligations WHERE instance_id = ?1 AND op_key = ?2",
                params![instance_id, op_key],
                |r| r.get(0),
            )
            .optional()?;
        let prev_json = prev_json.ok_or_else(|| LedgerError::NotFound(op_key.clone()))?;
        let prev_state: ObligationState = serde_json::from_str(&prev_json)?;
        match prev_state {
            ObligationState::Requested | ObligationState::InFlight => {
                transition_obligation_in_tx(
                    &tx,
                    instance_id,
                    cur_epoch,
                    op_id,
                    ObligationState::Unknown,
                    note,
                    timestamp_ms,
                )?;
                refresh_obligation_hash_tx(&tx, instance_id)?;
                tx.commit()?;
                Ok(true)
            }
            ObligationState::Unknown
            | ObligationState::CommittedUnconsumed
            | ObligationState::Failed
            | ObligationState::Settled => Ok(false),
            other => Err(LedgerError::InvalidTransition(format!(
                "Cannot mark `{op_key}` Unknown from non-in-flight state {other:?}"
            ))),
        }
    }

    /// Record a narrowed public external fact (enforcing strict identity consistency — closes P0-09 & P1-02!).
    #[allow(clippy::too_many_arguments)]
    pub fn record_public_fact(
        &mut self,
        instance_id: &str,
        emitter_epoch: u64,
        op_id: Option<&OperationId>,
        effect_id: Option<&EffectId>,
        kind: PublicFactKind,
        payload: &Val,
        timestamp_ms: u64,
    ) -> Result<u64, LedgerError> {
        if let Some(op) = op_id {
            if op.instance_id != instance_id {
                return Err(LedgerError::InvalidTransition(format!(
                    "PUBLIC_FACT_INSTANCE_MISMATCH: op instance `{}` != `{instance_id}`",
                    op.instance_id
                )));
            }
            if let Some(eff) = effect_id
                && eff.0 != op.namespace
            {
                return Err(LedgerError::InvalidTransition(format!(
                    "PUBLIC_FACT_EFFECT_MISMATCH: op namespace `{}` != effect `{}`",
                    op.namespace, eff.0
                )));
            }
            if let Some(item_key) = payload.get_field("item_key").and_then(Val::as_str)
                && item_key != op.business_key
            {
                return Err(LedgerError::InvalidTransition(format!(
                    "PUBLIC_FACT_ITEM_KEY_MISMATCH: op business_key `{}` != payload item_key `{item_key}`",
                    op.business_key
                )));
            }
        }
        // Normalize & validate `PreFetchedEvidence` using the single shared `PrefetchedFact`
        // contract for binary facts, or multi-state `{ item_key, state }` for M7 multi-valued facts!
        let normalized_effect: Option<EffectId> = if kind == PublicFactKind::PreFetchedEvidence {
            if let Some(pf) = extract_prefetched_fact(op_id, effect_id, payload) {
                Some(pf.effect_id)
            } else {
                // Allow M7 multi-state pre-fetched evidence carrying consistent effect/item_key + non-empty `state` string
                let resolved_eff = match (effect_id, op_id) {
                    (Some(e), Some(op)) if e.0 != op.namespace => None,
                    (Some(e), _) => Some(e.clone()),
                    (None, Some(op)) => Some(EffectId(op.namespace.clone())),
                    (None, None) => None,
                };
                let has_item = payload
                    .get_field("item_key")
                    .and_then(Val::as_str)
                    .is_some()
                    || op_id.is_some();
                let has_state = payload
                    .get_field("state")
                    .and_then(Val::as_str)
                    .is_some_and(|s| !s.is_empty());
                if let Some(eff) = resolved_eff
                    && has_item
                    && has_state
                {
                    Some(eff)
                } else {
                    return Err(LedgerError::InvalidTransition(
                        "PREFETCH_FACT_INVALID: PreFetchedEvidence requires consistent effect/op identity, item_key, and boolean `committed` or non-empty string `state`".to_string(),
                    ));
                }
            }
        } else {
            effect_id.cloned()
        };
        let tx = self
            .conn
            .transaction_with_behavior(TransactionBehavior::Immediate)?;
        let cur_epoch = check_epoch_exact_tx(&tx, instance_id, emitter_epoch)?;
        let ev_type: JournalEventType = kind.into();
        let seq = append_event_tx(
            &tx,
            instance_id,
            None,
            op_id,
            normalized_effect.as_ref(),
            &ev_type,
            None,
            payload,
            cur_epoch,
            timestamp_ms,
        )?;
        tx.commit()?;
        Ok(seq)
    }

}


/// Strictly closed approval decision recognizer (NO prefix wildcards like `APPROVED_*` so `APPROVED_FALSE` is rejected! Closes P0!).
fn is_explicit_approval(v: &Val) -> bool {
    match v {
        Val::Bool(true) => true,
        Val::Str(s) => matches!(
            s.trim().to_ascii_uppercase().as_str(),
            "APPROVED" | "APPROVE" | "APPROVAL_GRANTED" | "MANUAL_APPROVED"
        ),
        Val::Record(map) => map.get("approved") == Some(&Val::Bool(true)),
        _ => false,
    }
}

/// Monotonic reconciliation evidence scanner (closes P0-7 negative-then-positive & ResultErr bypass!).
/// - `ReadOnlyRecorded(ResultErr(_))` NEVER counts as valid reconciliation evidence!
/// - If positive external commit evidence (`committed=true` or `ReceiptCommitted`) EVER occurred,
///   `require_committed_val == Some(false)` MUST return `false`!
/// - If `ReceiptConflict` occurred, negative settlement requires explicit `PreFetchedEvidence(false)` or explicit approval AFTER conflict!
pub(super) fn has_reconciliation_evidence_tx(
    tx: &rusqlite::Transaction<'_>,
    instance_id: &str,
    op_id: &OperationId,
    min_seq: u64,
    require_committed_val: Option<bool>,
) -> Result<bool, LedgerError> {
    let op_json = serde_json::to_string(op_id)?;
    // Push operation_id/effect_id filtering into SQL so unrelated operations' evidence payloads
    // are NEVER fetched or JSON-deserialized!
    let mut stmt = tx.prepare_cached(
        "SELECT seq, event_type_json, operation_id_json, effect_id, payload_json
         FROM journal_events
         WHERE instance_id = ?1
           AND event_type_json IN (
               '\"ReceiptCommitted\"',
               '\"ReceiptConflict\"',
               '\"PreFetchedEvidence\"',
               '\"ReadOnlyRecorded\"',
               '\"ApprovalResolved\"'
           )
           AND (
               operation_id_json = ?2
               OR (operation_id_json IS NULL AND effect_id = ?3)
           )
         ORDER BY seq ASC",
    )?;
    let rows = stmt.query_map(params![instance_id, op_json, op_id.namespace], |r| {
        Ok((
            r.get::<_, i64>(0)? as u64,
            r.get::<_, String>(1)?,
            r.get::<_, Option<String>>(2)?,
            r.get::<_, Option<String>>(3)?,
            r.get::<_, String>(4)?,
        ))
    })?;

    let mut ever_positive = false;
    let mut ever_conflict = false;
    let mut saw_any_since_min = false;
    let mut saw_positive_since_min = false;
    let mut saw_negative_since_min = false;
    let mut saw_explicit_resolution_since_min = false;

    for r in rows {
        let (seq, et_json, ev_op_json, ev_eff, payload_json) = r?;
        let et: JournalEventType = serde_json::from_str(&et_json)?;
        // Check cheap metadata filters BEFORE parsing payload_json
        if let Some(ev_op) = ev_op_json.as_deref() {
            if ev_op != op_json.as_str() {
                continue;
            }
            let eff_ok = matches!(et, JournalEventType::ReadOnlyRecorded)
                || ev_eff
                    .as_deref()
                    .is_none_or(|e| e == op_id.namespace.as_str());
            if !eff_ok {
                continue;
            }
        } else if ev_eff.as_deref() != Some(op_id.namespace.as_str()) {
            continue;
        }
        let payload: Val = serde_json::from_str(&payload_json)?;
        // Strict identity matching by event type (closes P0-02, P0-09, and P1-02!):
        // - `PreFetchedEvidence` uses the exact same `extract_prefetched_fact` parser as L4.
        // - For attempt/operation-bound receipts (`ReceiptCommitted`, `ReceiptConflict`,
        //   `ReadOnlyRecorded`, `ApprovalResolved`), the ledger-bound `operation_id` is authoritative;
        //   arbitrary remote service payload fields (e.g. `payload.item_key`) MUST NEVER suppress
        //   monotonic positive/conflict receipt evidence!
        if et == JournalEventType::PreFetchedEvidence {
            let parsed_op: Option<OperationId> = match ev_op_json.as_deref() {
                Some(s) => Some(serde_json::from_str(s)?),
                None => None,
            };
            let parsed_eff = ev_eff.as_deref().map(|s| EffectId(s.to_string()));
            let Some(pf) = extract_prefetched_fact(parsed_op.as_ref(), parsed_eff.as_ref(), &payload)
            else {
                continue;
            };
            if pf.effect_id.0 != op_id.namespace || pf.item_key != op_id.business_key {
                continue;
            }
            if pf.committed {
                ever_positive = true;
            }
            if seq >= min_seq {
                saw_any_since_min = true;
                saw_explicit_resolution_since_min = true;
                if pf.committed {
                    saw_positive_since_min = true;
                } else {
                    saw_negative_since_min = true;
                }
            }
            continue;
        }
        let item_ok = match ev_op_json.as_deref() {
            Some(_) => true,
            None => {
                payload.get_field("item_key").and_then(Val::as_str)
                    == Some(op_id.business_key.as_str())
            }
        };
        if !item_ok {
            continue;
        }
        match et {
            JournalEventType::ReceiptCommitted => {
                ever_positive = true;
            }
            JournalEventType::ReceiptConflict => {
                ever_conflict = true;
            }
            JournalEventType::PreFetchedEvidence => unreachable!(),
            JournalEventType::ReadOnlyRecorded => {
                // ONLY explicit boolean commit conclusions (`ResultOk(Bool(true|false))`) count as
                // reconciliation evidence! `ResultOk(Unit)` or `ResultErr(_)` NEVER settles! (Closes P0!)
                if let Val::ResultOk(inner) = &payload {
                    match inner.as_ref() {
                        Val::Bool(true) => {
                            ever_positive = true;
                            if seq >= min_seq {
                                saw_any_since_min = true;
                                saw_positive_since_min = true;
                            }
                        }
                        Val::Bool(false) if seq >= min_seq => {
                            saw_any_since_min = true;
                            saw_negative_since_min = true;
                        }
                        _ => {}
                    }
                }
            }
            JournalEventType::ApprovalResolved
                if seq >= min_seq
                    && payload
                        .get_field("decision")
                        .is_some_and(is_explicit_approval) =>
            {
                saw_any_since_min = true;
                saw_explicit_resolution_since_min = true;
            }
            _ => {}
        }
    }

    match require_committed_val {
        None => Ok(saw_any_since_min && (!ever_conflict || saw_explicit_resolution_since_min)),
        Some(true) => Ok(saw_positive_since_min),
        Some(false) => {
            Ok(saw_negative_since_min
                && !ever_positive
                && (!ever_conflict || saw_explicit_resolution_since_min))
        }
    }
}

fn verify_compensation_child_link_tx(
    tx: &rusqlite::Transaction<'_>,
    instance_id: &str,
    parent_op_key: &str,
    child_op_key: &str,
) -> Result<Option<ObligationState>, LedgerError> {
    let row: Option<(Option<String>, String)> = tx
        .query_row(
            "SELECT parent_op_key, state_json FROM obligations WHERE instance_id = ?1 AND op_key = ?2",
            params![instance_id, child_op_key],
            |r| Ok((r.get(0)?, r.get(1)?)),
        )
        .optional()?;
    match row {
        Some((Some(recorded_parent), state_json)) if recorded_parent == parent_op_key => {
            let st: ObligationState = serde_json::from_str(&state_json)?;
            Ok(Some(st))
        }
        _ => Ok(None),
    }
}

fn transition_obligation_in_tx(
    tx: &rusqlite::Transaction<'_>,
    instance_id: &str,
    cur_epoch: u64,
    op_id: &OperationId,
    new_state: ObligationState,
    note: &Val,
    timestamp_ms: u64,
) -> Result<u64, LedgerError> {
    let op_key = op_id.canonical_key();
    let prev_row: Option<(String, i64)> = tx
        .query_row(
            "SELECT state_json, updated_seq FROM obligations WHERE instance_id = ?1 AND op_key = ?2",
            params![instance_id, op_key],
            |r| Ok((r.get(0)?, r.get(1)?)),
        )
        .optional()?;
    let (prev_json, prev_updated_seq) =
        prev_row.ok_or_else(|| LedgerError::NotFound(op_key.clone()))?;
    let prev_state: ObligationState = serde_json::from_str(&prev_json)?;

    // Idempotent no-op self-transition returns existing `updated_seq` WITHOUT drifting settlement cutoff (closes P1!)
    if prev_state == new_state {
        return Ok(prev_updated_seq as u64);
    }

    let allowed = match (&prev_state, &new_state) {
        (
            ObligationState::Requested | ObligationState::InFlight,
            ObligationState::Unknown
            | ObligationState::Reconciling
            | ObligationState::Escalated { .. },
        ) => true,
        (
            ObligationState::Unknown,
            ObligationState::Reconciling | ObligationState::Escalated { .. },
        ) => true,
        (
            ObligationState::Unknown
            | ObligationState::CommittedUnconsumed
            | ObligationState::Escalated { .. },
            ObligationState::Compensating { child_op_key },
        ) => {
            // Require child obligation to genuinely exist AND link back to THIS parent (closes forged child bypass!)
            verify_compensation_child_link_tx(tx, instance_id, &op_key, child_op_key)?.is_some()
        }
        (ObligationState::Reconciling, ObligationState::CommittedUnconsumed) => {
            has_reconciliation_evidence_tx(tx, instance_id, op_id, prev_updated_seq as u64, Some(true))?
        }
        (ObligationState::Reconciling, ObligationState::Failed) => {
            // Closes P0: Reconciling -> Failed MUST require negative evidence (never accepts positive evidence or ResultErr!)
            has_reconciliation_evidence_tx(tx, instance_id, op_id, prev_updated_seq as u64, Some(false))?
        }
        (ObligationState::Reconciling, ObligationState::Settled) => {
            has_reconciliation_evidence_tx(tx, instance_id, op_id, prev_updated_seq as u64, None)?
        }
        (ObligationState::Reconciling, ObligationState::Escalated { .. }) => true,
        (
            ObligationState::CommittedUnconsumed,
            ObligationState::Escalated { .. } | ObligationState::Settled,
        ) => true,
        (
            ObligationState::Compensating { child_op_key },
            ObligationState::Settled,
        ) => matches!(
            verify_compensation_child_link_tx(tx, instance_id, &op_key, child_op_key)?,
            Some(ObligationState::Settled | ObligationState::CommittedUnconsumed)
        ),
        (ObligationState::Compensating { .. }, ObligationState::Escalated { .. }) => true,
        (ObligationState::Escalated { .. }, ObligationState::Reconciling) => true,
        (ObligationState::Escalated { .. }, ObligationState::Settled) => {
            // Closes P0-7: Unknown -> Escalated -> Settled requires valid non-error evidence or explicit approval!
            has_reconciliation_evidence_tx(tx, instance_id, op_id, prev_updated_seq as u64, None)?
        }
        _ => false,
    };

    if !allowed {
        return Err(LedgerError::InvalidTransition(format!(
            "Illegal obligation transition on `{op_key}`: {:?} -> {:?}",
            prev_state, new_state
        )));
    }

    let event_type = match new_state {
        ObligationState::Unknown => JournalEventType::MarkedUnknown,
        _ => JournalEventType::ObligationTransition,
    };

    let seq = append_event_tx(
        tx,
        instance_id,
        None,
        Some(op_id),
        None,
        &event_type,
        None,
        note,
        cur_epoch,
        timestamp_ms,
    )?;

    tx.execute(
        "UPDATE obligations SET state_json = ?1, updated_seq = ?2
         WHERE instance_id = ?3 AND op_key = ?4",
        params![
            serde_json::to_string(&new_state)?,
            seq as i64,
            instance_id,
            op_key,
        ],
    )?;
    Ok(seq)
}

#[allow(clippy::too_many_arguments)]
fn spawn_compensation_child_in_tx(
    tx: &rusqlite::Transaction<'_>,
    instance_id: &str,
    cur_epoch: u64,
    parent_op_id: &OperationId,
    child_op_id: &OperationId,
    comp_effect_id: &EffectId,
    comp_contract_ver: u32,
    comp_input: &Val,
    dedup_key: Option<&str>,
    dedup_expires_ms: Option<u64>,
    timestamp_ms: u64,
) -> Result<(u64, AttemptId), LedgerError> {
    let parent_key = parent_op_id.canonical_key();
    let child_key = child_op_id.canonical_key();
    let input_digest = comp_input.canonical_digest();

    let p_json: Option<String> = tx
        .query_row(
            "SELECT state_json FROM obligations WHERE instance_id = ?1 AND op_key = ?2",
            params![instance_id, parent_key],
            |r| r.get(0),
        )
        .optional()?;
    let p_json = p_json.ok_or_else(|| LedgerError::NotFound(parent_key.clone()))?;
    let p_state: ObligationState = serde_json::from_str(&p_json)?;
    // Forbid overwriting an existing compensation child or compensating a terminal obligation (fixes P0-7!)
    if matches!(
        p_state,
        ObligationState::Settled | ObligationState::Failed | ObligationState::Compensating { .. }
    ) {
        return Err(LedgerError::InvalidTransition(format!(
            "Cannot spawn compensation child on `{parent_key}` in state {:?}",
            p_state
        )));
    }

    // Forbid duplicate child for this parent even after Escalated (closes P0-7 Compensating->Escalated->Compensating bypass!)
    let parent_has_child: Option<String> = tx
        .query_row(
            "SELECT op_key FROM obligations WHERE instance_id = ?1 AND parent_op_key = ?2 LIMIT 1",
            params![instance_id, parent_key],
            |r| r.get(0),
        )
        .optional()?;
    if let Some(existing_child) = parent_has_child {
        return Err(LedgerError::InvalidTransition(format!(
            "COMPENSATION_CHILD_ALREADY_EXISTS: parent `{parent_key}` already linked to `{existing_child}`"
        )));
    }

    // Forbid duplicate child obligation
    let child_exists: Option<i64> = tx
        .query_row(
            "SELECT 1 FROM obligations WHERE instance_id = ?1 AND op_key = ?2",
            params![instance_id, child_key],
            |r| r.get(0),
        )
        .optional()?;
    if child_exists.is_some() {
        return Err(LedgerError::AlreadyExists(format!(
            "compensation child `{child_key}` already exists"
        )));
    }

    let attempt_id = alloc_attempt_id_tx(tx, instance_id, comp_effect_id)?;
    // Emit `CompensationSpawned` (NOT `OperationRequested`) so ReplayHandler does not inject a phantom Perform step (closes P0-2!)
    let seq = append_event_tx(
        tx,
        instance_id,
        Some(&attempt_id),
        Some(child_op_id),
        Some(comp_effect_id),
        &JournalEventType::CompensationSpawned,
        Some(&input_digest),
        comp_input,
        cur_epoch,
        timestamp_ms,
    )?;

    let dedup_exp_i64 = dedup_expires_ms
        .map(|v| checked_sql_i64("dedup_expires_ms", v))
        .transpose()?;
    let ts_i64 = checked_sql_i64("timestamp_ms", timestamp_ms)?;

    tx.execute(
        "INSERT INTO obligations (
            instance_id, op_key, operation_id_json, effect_id, contract_ver, parent_op_key,
            state_json, external_status_json, input_digest, dedup_key, dedup_expires_ms,
            last_attempt_id, created_ms, updated_seq
         ) VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9, ?10, ?11, ?12, ?13, ?14)",
        params![
            instance_id,
            child_key,
            serde_json::to_string(child_op_id)?,
            comp_effect_id.0,
            comp_contract_ver as i64,
            parent_key,
            serde_json::to_string(&ObligationState::Requested)?,
            serde_json::to_string(&ExternalFactStatus::None)?,
            input_digest,
            dedup_key,
            dedup_exp_i64,
            attempt_id.0,
            ts_i64,
            seq as i64,
        ],
    )?;

    tx.execute(
        "INSERT INTO outbox (
            attempt_id, instance_id, op_key, effect_id, fencing_epoch,
            dedup_key, dedup_expires_ms, payload_json, status, receipt_kind
         ) VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, 'DISPATCHED', NULL)",
        params![
            attempt_id.0,
            instance_id,
            child_key,
            comp_effect_id.0,
            cur_epoch as i64,
            dedup_key,
            dedup_exp_i64,
            serde_json::to_string(comp_input)?,
        ],
    )?;

    tx.execute(
        "UPDATE obligations SET state_json = ?1, updated_seq = ?2
         WHERE instance_id = ?3 AND op_key = ?4",
        params![
            serde_json::to_string(&ObligationState::Compensating {
                child_op_key: child_key
            })?,
            seq as i64,
            instance_id,
            parent_key,
        ],
    )?;

    Ok((seq, attempt_id))
}

