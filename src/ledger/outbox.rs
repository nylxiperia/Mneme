//! Outbox intent/retry persistence, full-field atomic claim, receipt state reducer,
//! and single-writer Group Commit with per-command SAVEPOINT isolation.

use crate::ir::{AttemptId, EffectId, OperationId, Val};
use crate::ledger::cas::refresh_obligation_hash_tx;
use crate::ledger::obligations::has_reconciliation_evidence_tx;
use crate::ledger::schema::Ledger;
use crate::ledger::types::{
    BatchWriteCmd, BatchWriteResult, ExternalFactStatus, JournalEventType, LedgerError,
    ObligationState, ReceiptOutcome, checked_sql_i64,
};
use rusqlite::{Connection, OptionalExtension, TransactionBehavior, params};

impl Ledger {
    /// Record a brand-new external write intent BEFORE dispatching to external world.
    #[allow(clippy::too_many_arguments)]
    pub fn record_initial_intent(
        &mut self,
        instance_id: &str,
        emitter_epoch: u64,
        op_id: &OperationId,
        effect_id: &EffectId,
        contract_ver: u32,
        parent_op_key: Option<&str>,
        input: &Val,
        dedup_key: Option<&str>,
        dedup_expires_ms: Option<u64>,
        timestamp_ms: u64,
    ) -> Result<(u64, AttemptId), LedgerError> {
        let tx = self
            .conn
            .transaction_with_behavior(TransactionBehavior::Immediate)?;
        let res = record_initial_intent_in_tx(
            &tx,
            instance_id,
            emitter_epoch,
            op_id,
            effect_id,
            contract_ver,
            parent_op_key,
            input,
            dedup_key,
            dedup_expires_ms,
            timestamp_ms,
        )?;
        refresh_obligation_hash_tx(&tx, instance_id)?;
        tx.commit()?;
        Ok(res)
    }

    /// Explicitly authorize a retry attempt on an EXISTING unsettled obligation (fixes P0-7!).
    /// - Refuses retries on Settled/Failed/CommittedUnconsumed/Compensating/Escalated.
    /// - Verifies exact `input_digest` AND exact original `dedup_key` (cannot change dedup_key!).
    /// - Refuses blind retry without a dedup key or after `dedup_expires_ms`, UNLESS
    ///   reconciled with recorded negative external evidence (`committed == false`).
    #[allow(clippy::too_many_arguments)]
    pub fn record_retry_attempt(
        &mut self,
        instance_id: &str,
        emitter_epoch: u64,
        op_id: &OperationId,
        input: &Val,
        attempt_dedup_key: Option<&str>,
        timestamp_ms: u64,
    ) -> Result<(u64, AttemptId), LedgerError> {
        let tx = self
            .conn
            .transaction_with_behavior(TransactionBehavior::Immediate)?;
        let cur_epoch = check_epoch_exact_tx(&tx, instance_id, emitter_epoch)?;
        let op_key = op_id.canonical_key();
        let input_digest = input.canonical_digest();

        type RetryOblRow = (String, String, String, Option<String>, Option<i64>, i64);
        let row: Option<RetryOblRow> = tx
            .query_row(
                "SELECT effect_id, state_json, input_digest, dedup_key, dedup_expires_ms, updated_seq
                 FROM obligations WHERE instance_id = ?1 AND op_key = ?2",
                params![instance_id, op_key],
                |r| {
                    Ok((
                        r.get(0)?,
                        r.get(1)?,
                        r.get(2)?,
                        r.get(3)?,
                        r.get(4)?,
                        r.get(5)?,
                    ))
                },
            )
            .optional()?;
        let (effect_id_str, state_json, prev_digest, orig_dedup_key, orig_dedup_exp, updated_seq) =
            row.ok_or_else(|| LedgerError::NotFound(op_key.clone()))?;
        if prev_digest != input_digest {
            return Err(LedgerError::InputDigestMismatch {
                op_key,
                recorded_digest: prev_digest,
                attempted_digest: input_digest,
            });
        }
        let prev_state: ObligationState = serde_json::from_str(&state_json)?;
        if !matches!(
            prev_state,
            ObligationState::Requested
                | ObligationState::InFlight
                | ObligationState::Unknown
                | ObligationState::Reconciling
        ) {
            return Err(LedgerError::InvalidTransition(format!(
                "Retry forbidden on obligation `{op_key}` in state {:?}",
                prev_state
            )));
        }

        // Strict dedup_key immutability across retries (fixes P0-7!)
        if attempt_dedup_key != orig_dedup_key.as_deref() {
            return Err(LedgerError::InvalidTransition(format!(
                "RETRY_DEDUP_KEY_MISMATCH on `{op_key}`: recorded {:?}, attempted {:?}",
                orig_dedup_key, attempt_dedup_key
            )));
        }

        // Enforce dedup TTL & reconciliation authorization (fixes P0-7!)
        let has_neg_evidence =
            has_reconciliation_evidence_tx(&tx, instance_id, op_id, updated_seq as u64, Some(false))?;
        if prev_state == ObligationState::Reconciling {
            if !has_neg_evidence {
                return Err(LedgerError::InvalidTransition(format!(
                    "RETRY_WITHOUT_NEGATIVE_RECONCILE_EVIDENCE on `{op_key}`"
                )));
            }
        } else {
            if orig_dedup_key.is_none() {
                return Err(LedgerError::InvalidTransition(format!(
                    "BLIND_RETRY_NO_DEDUP_KEY on `{op_key}` without reconciliation evidence"
                )));
            }
            if let Some(exp) = orig_dedup_exp
                && timestamp_ms > (exp as u64)
            {
                return Err(LedgerError::InvalidTransition(format!(
                    "BLIND_RETRY_AFTER_DEDUP_EXPIRY on `{op_key}`: t={timestamp_ms}ms > dedup_expires_ms={exp}ms"
                )));
            }
        }

        let effect_id = EffectId(effect_id_str);
        let attempt_id = alloc_attempt_id_tx(&tx, instance_id, &effect_id)?;
        let seq = append_event_tx(
            &tx,
            instance_id,
            Some(&attempt_id),
            Some(op_id),
            Some(&effect_id),
            &JournalEventType::RetryAuthorized,
            Some(&input_digest),
            input,
            cur_epoch,
            timestamp_ms,
        )?;

        // Invalidate any superseded unclaimed outbox attempts for this operation atomically
        // so an older attempt can NEVER be dispatched after a retry is authorized (closes P0-08!).
        tx.execute(
            "UPDATE outbox SET status = 'SUPERSEDED'
             WHERE instance_id = ?1 AND op_key = ?2 AND status = 'DISPATCHED' AND receipt_kind IS NULL",
            params![instance_id, op_key],
        )?;

        tx.execute(
            "UPDATE obligations SET state_json = ?1, last_attempt_id = ?2, updated_seq = ?3
             WHERE instance_id = ?4 AND op_key = ?5",
            params![
                serde_json::to_string(&ObligationState::InFlight)?,
                attempt_id.0,
                seq as i64,
                instance_id,
                op_key,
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
                op_key,
                effect_id.0,
                cur_epoch as i64,
                orig_dedup_key,
                orig_dedup_exp,
                serde_json::to_string(input)?,
            ],
        )?;

        refresh_obligation_hash_tx(&tx, instance_id)?;
        tx.commit()?;
        Ok((seq, attempt_id))
    }

    /// Verify that a Worker `Invoke` matches an authoritative persisted `outbox` row AND
    /// its obligation's `effect_id`, `contract_ver`, `dedup_key`, `input_digest`, live `fencing_epoch`,
    /// and non-terminal status (closes P0-8!).
    #[allow(clippy::too_many_arguments)]
    pub fn verify_outbox_attempt_full(
        &self,
        instance_id: &str,
        attempt_id: &AttemptId,
        op_id: &OperationId,
        effect_id: &EffectId,
        contract_ver: u32,
        expected_epoch: u64,
        dedup_key: Option<&str>,
        input_digest: &str,
    ) -> Result<(), LedgerError> {
        validate_outbox_attempt_conn(
            &self.conn,
            instance_id,
            attempt_id,
            op_id,
            effect_id,
            contract_ver,
            expected_epoch,
            dedup_key,
            input_digest,
        )
    }

    /// Atomically verify ALL outbox/obligation/epoch bindings AND claim `outbox.status = 'CLAIMED'`
    /// in ONE `IMMEDIATE` transaction so a timed-out or already-dispatched attempt can NEVER be
    /// re-dispatched blindly (closes P0!).
    #[allow(clippy::too_many_arguments)]
    pub fn claim_outbox_attempt_for_dispatch(
        &mut self,
        instance_id: &str,
        attempt_id: &AttemptId,
        op_id: &OperationId,
        effect_id: &EffectId,
        contract_ver: u32,
        expected_epoch: u64,
        dedup_key: Option<&str>,
        input_digest: &str,
    ) -> Result<(), LedgerError> {
        let tx = self
            .conn
            .transaction_with_behavior(TransactionBehavior::Immediate)?;
        validate_outbox_attempt_conn(
            &tx,
            instance_id,
            attempt_id,
            op_id,
            effect_id,
            contract_ver,
            expected_epoch,
            dedup_key,
            input_digest,
        )?;
        let mut stmt = tx.prepare_cached(
            "UPDATE outbox SET status = 'CLAIMED' WHERE attempt_id = ?1 AND instance_id = ?2 AND status = 'DISPATCHED'",
        )?;
        stmt.execute(params![attempt_id.0, instance_id])?;
        drop(stmt);
        tx.commit()?;
        Ok(())
    }

    /// Backwards-compatible summary check (delegated to by legacy callers; Worker uses `verify_outbox_attempt_full`).
    pub fn verify_outbox_attempt(
        &self,
        instance_id: &str,
        attempt_id: &AttemptId,
        op_id: &OperationId,
        expected_epoch: u64,
    ) -> Result<(), LedgerError> {
        let row: Option<(String, i64, String, Option<String>)> = self
            .conn
            .query_row(
                "SELECT op_key, fencing_epoch, status, receipt_kind FROM outbox WHERE attempt_id = ?1 AND instance_id = ?2",
                params![attempt_id.0, instance_id],
                |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?, r.get(3)?)),
            )
            .optional()?;
        let (recorded_op_key, recorded_epoch, recorded_status, recorded_receipt_kind) =
            row.ok_or_else(|| LedgerError::UnknownAttempt(attempt_id.0.clone()))?;
        let attempted_op_key = op_id.canonical_key();
        if recorded_op_key != attempted_op_key {
            return Err(LedgerError::InvalidTransition(format!(
                "OUTBOX_OP_MISMATCH: attempt `{}` belongs to `{recorded_op_key}`, not `{attempted_op_key}`",
                attempt_id.0
            )));
        }
        if recorded_epoch as u64 != expected_epoch {
            return Err(LedgerError::FencingRejected {
                emitter_epoch: expected_epoch,
                current_epoch: recorded_epoch as u64,
            });
        }
        if recorded_status != "DISPATCHED" || recorded_receipt_kind.is_some() {
            return Err(LedgerError::InvalidTransition(format!(
                "OUTBOX_TERMINAL_ATTEMPT: attempt `{}` already finalized (status={recorded_status}, receipt={recorded_receipt_kind:?})",
                attempt_id.0
            )));
        }
        Ok(())
    }

    /// Ingest an external receipt for a previously issued `attempt_id` using a monotonic state reducer.
    /// Verifies `emitter_epoch == outbox.fencing_epoch` (closes P0-8!).
    pub fn ingest_attempt_receipt(
        &mut self,
        instance_id: &str,
        attempt_id: &AttemptId,
        emitter_epoch: u64,
        committed: bool,
        payload: &Val,
        timestamp_ms: u64,
    ) -> Result<ReceiptOutcome, LedgerError> {
        let tx = self
            .conn
            .transaction_with_behavior(TransactionBehavior::Immediate)?;
        let out = ingest_attempt_receipt_in_tx(
            &tx,
            instance_id,
            attempt_id,
            emitter_epoch,
            committed,
            payload,
            timestamp_ms,
        )?;
        if out != ReceiptOutcome::DuplicateIgnored {
            refresh_obligation_hash_tx(&tx, instance_id)?;
        }
        tx.commit()?;
        Ok(out)
    }

    /// Single-Writer Group Commit with per-command `SAVEPOINT` error isolation (M3 PoC-2!).
    /// Executes an entire batch of intents/receipts inside ONE durable `synchronous=FULL` SQLite WAL
    /// transaction: any single invalid command (`FencingRejected`, `AlreadyExists`, `UnknownAttempt`, etc.)
    /// rolls back ONLY its own savepoint without poisoning sibling commands in the batch.
    /// Callers MUST only acknowledge after this method returns `Ok(...)` (strict Commit-After-Ack).
    pub fn apply_batch_with_savepoints(
        &mut self,
        cmds: &[BatchWriteCmd],
    ) -> Result<Vec<Result<BatchWriteResult, LedgerError>>, LedgerError> {
        if cmds.is_empty() {
            return Ok(Vec::new());
        }
        let tx = self
            .conn
            .transaction_with_behavior(TransactionBehavior::Immediate)?;
        let mut results = Vec::with_capacity(cmds.len());
        let mut dirty_instances = std::collections::BTreeSet::new();

        for (idx, cmd) in cmds.iter().enumerate() {
            let sp = format!("sp_{idx}");
            tx.execute_batch(&format!("SAVEPOINT {sp};"))?;
            let step_res = match cmd {
                BatchWriteCmd::InitialIntent {
                    instance_id,
                    emitter_epoch,
                    op_id,
                    effect_id,
                    contract_ver,
                    parent_op_key,
                    input,
                    dedup_key,
                    dedup_expires_ms,
                    timestamp_ms,
                } => record_initial_intent_in_tx(
                    &tx,
                    instance_id,
                    *emitter_epoch,
                    op_id,
                    effect_id,
                    *contract_ver,
                    parent_op_key.as_deref(),
                    input,
                    dedup_key.as_deref(),
                    *dedup_expires_ms,
                    *timestamp_ms,
                )
                .map(|(seq, attempt_id)| {
                    dirty_instances.insert(instance_id.clone());
                    BatchWriteResult::IntentRecorded { seq, attempt_id }
                }),
                BatchWriteCmd::IngestReceipt {
                    instance_id,
                    attempt_id,
                    emitter_epoch,
                    committed,
                    payload,
                    timestamp_ms,
                } => ingest_attempt_receipt_in_tx(
                    &tx,
                    instance_id,
                    attempt_id,
                    *emitter_epoch,
                    *committed,
                    payload,
                    *timestamp_ms,
                )
                .map(|outcome| {
                    if outcome != ReceiptOutcome::DuplicateIgnored {
                        dirty_instances.insert(instance_id.clone());
                    }
                    BatchWriteResult::ReceiptIngested(outcome)
                }),
            };
            match step_res {
                Ok(v) => {
                    tx.execute_batch(&format!("RELEASE SAVEPOINT {sp};"))?;
                    results.push(Ok(v));
                }
                Err(e) => {
                    tx.execute_batch(&format!("ROLLBACK TO SAVEPOINT {sp}; RELEASE SAVEPOINT {sp};"))?;
                    results.push(Err(e));
                }
            }
        }

        for inst in &dirty_instances {
            refresh_obligation_hash_tx(&tx, inst)?;
        }
        tx.commit()?;
        Ok(results)
    }

}

#[allow(clippy::too_many_arguments)]
fn record_initial_intent_in_tx(
    tx: &rusqlite::Transaction<'_>,
    instance_id: &str,
    emitter_epoch: u64,
    op_id: &OperationId,
    effect_id: &EffectId,
    contract_ver: u32,
    parent_op_key: Option<&str>,
    input: &Val,
    dedup_key: Option<&str>,
    dedup_expires_ms: Option<u64>,
    timestamp_ms: u64,
) -> Result<(u64, AttemptId), LedgerError> {
    let cur_epoch = check_epoch_exact_tx(tx, instance_id, emitter_epoch)?;
    let op_key = op_id.canonical_key();
    let input_digest = input.canonical_digest();

    let existing: Option<(String, String)> = {
        let mut stmt = tx.prepare_cached(
            "SELECT input_digest, state_json FROM obligations WHERE instance_id = ?1 AND op_key = ?2",
        )?;
        stmt.query_row(params![instance_id, op_key], |r| Ok((r.get(0)?, r.get(1)?)))
            .optional()?
    };
    if let Some((prev_digest, _)) = existing {
        if prev_digest != input_digest {
            return Err(LedgerError::InputDigestMismatch {
                op_key,
                recorded_digest: prev_digest,
                attempted_digest: input_digest,
            });
        }
        return Err(LedgerError::AlreadyExists(format!(
            "obligation `{op_key}` already exists; use record_retry_attempt"
        )));
    }

    // Forbid arbitrary `parent_op_key` on normal `InitialIntent` (single or batch)!
    // Compensation children MUST ONLY be created via `spawn_compensation_child` so unrelated ops can
    // NEVER masquerade as compensation children (closes P0!).
    if parent_op_key.is_some() {
        return Err(LedgerError::InvalidTransition(
            "USE_SPAWN_COMPENSATION_CHILD: parent_op_key may only be set via spawn_compensation_child"
                .to_string(),
        ));
    }

    let dedup_exp_i64 = dedup_expires_ms
        .map(|v| checked_sql_i64("dedup_expires_ms", v))
        .transpose()?;
    let ts_i64 = checked_sql_i64("timestamp_ms", timestamp_ms)?;

    let attempt_id = alloc_attempt_id_tx(tx, instance_id, effect_id)?;
    let seq = append_event_tx(
        tx,
        instance_id,
        Some(&attempt_id),
        Some(op_id),
        Some(effect_id),
        &JournalEventType::OperationRequested,
        Some(&input_digest),
        input,
        cur_epoch,
        timestamp_ms,
    )?;

    {
        let mut stmt = tx.prepare_cached(
            "INSERT INTO obligations (
                instance_id, op_key, operation_id_json, effect_id, contract_ver, parent_op_key,
                state_json, external_status_json, input_digest, dedup_key, dedup_expires_ms,
                last_attempt_id, created_ms, updated_seq
             ) VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9, ?10, ?11, ?12, ?13, ?14)",
        )?;
        stmt.execute(params![
            instance_id,
            op_key,
            serde_json::to_string(op_id)?,
            effect_id.0,
            contract_ver as i64,
            parent_op_key,
            serde_json::to_string(&ObligationState::Requested)?,
            serde_json::to_string(&ExternalFactStatus::None)?,
            input_digest,
            dedup_key,
            dedup_exp_i64,
            attempt_id.0,
            ts_i64,
            seq as i64,
        ])?;
    }

    {
        let mut stmt = tx.prepare_cached(
            "INSERT INTO outbox (
                attempt_id, instance_id, op_key, effect_id, fencing_epoch,
                dedup_key, dedup_expires_ms, payload_json, status, receipt_kind
             ) VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, 'DISPATCHED', NULL)",
        )?;
        stmt.execute(params![
            attempt_id.0,
            instance_id,
            op_key,
            effect_id.0,
            cur_epoch as i64,
            dedup_key,
            dedup_exp_i64,
            serde_json::to_string(input)?,
        ])?;
    }

    Ok((seq, attempt_id))
}

fn ingest_attempt_receipt_in_tx(
    tx: &rusqlite::Transaction<'_>,
    instance_id: &str,
    attempt_id: &AttemptId,
    emitter_epoch: u64,
    committed: bool,
    payload: &Val,
    timestamp_ms: u64,
) -> Result<ReceiptOutcome, LedgerError> {
    let row: Option<(String, String, i64, Option<String>)> = {
        let mut stmt = tx.prepare_cached(
            "SELECT op_key, effect_id, fencing_epoch, receipt_kind FROM outbox WHERE attempt_id = ?1 AND instance_id = ?2",
        )?;
        stmt.query_row(params![attempt_id.0, instance_id], |r| {
            Ok((r.get(0)?, r.get(1)?, r.get(2)?, r.get(3)?))
        })
        .optional()?
    };

    let (op_key, effect_id_str, outbox_epoch, prev_receipt) =
        row.ok_or_else(|| LedgerError::UnknownAttempt(attempt_id.0.clone()))?;
    if emitter_epoch != outbox_epoch as u64 {
        return Err(LedgerError::FencingRejected {
            emitter_epoch,
            current_epoch: outbox_epoch as u64,
        });
    }

    let receipt_tag = if committed { "COMMITTED" } else { "FAILED" };

    let (op_json, cur_state_json, cur_ext_json): (String, String, String) = {
        let mut stmt = tx.prepare_cached(
            "SELECT operation_id_json, state_json, external_status_json
             FROM obligations WHERE instance_id = ?1 AND op_key = ?2",
        )?;
        stmt.query_row(params![instance_id, op_key], |r| {
            Ok((r.get(0)?, r.get(1)?, r.get(2)?))
        })?
    };
    let op_id: OperationId = serde_json::from_str(&op_json)?;
    let cur_state: ObligationState = serde_json::from_str(&cur_state_json)?;
    let cur_ext: ExternalFactStatus = serde_json::from_str(&cur_ext_json)?;

    if let Some(prev) = prev_receipt {
        if prev == receipt_tag {
            return Ok(ReceiptOutcome::DuplicateIgnored);
        }
        let seq = append_event_tx(
            tx,
            instance_id,
            Some(attempt_id),
            Some(&op_id),
            Some(&EffectId(effect_id_str)),
            &JournalEventType::ReceiptConflict,
            None,
            payload,
            emitter_epoch,
            timestamp_ms,
        )?;
        // Contradicting receipt on ANY obligation (EVEN if previously Settled!) reopens it to
        // `Reconciling` so `Settled + Conflict` can NEVER hide a conflict from L2/L3 (closes P0!)
        let next_state = match cur_state {
            ObligationState::Compensating { .. } => cur_state,
            _ => ObligationState::Reconciling,
        };
        tx.execute(
            "UPDATE obligations SET state_json = ?1, external_status_json = ?2, updated_seq = ?3
             WHERE instance_id = ?4 AND op_key = ?5",
            params![
                serde_json::to_string(&next_state)?,
                serde_json::to_string(&ExternalFactStatus::Conflict)?,
                seq as i64,
                instance_id,
                op_key,
            ],
        )?;
        return Ok(ReceiptOutcome::ConflictEscalatedToReconciling);
    }

    // If a failure receipt arrives AFTER positive reconciliation evidence (`PreFetchedEvidence(true)` /
    // `ReadOnlyRecorded(ResultOk(Bool(true)))` / `ReceiptCommitted`) was already persisted, escalate to
    // `Conflict + Reconciling` AND record `JournalEventType::ReceiptConflict` so the journal outcome
    // reducer agrees with the authoritative obligation state! (Closes P1-08!)
    let prior_positive = !committed
        && has_reconciliation_evidence_tx(tx, instance_id, &op_id, 0, Some(true))?;

    let event_type = if prior_positive {
        JournalEventType::ReceiptConflict
    } else if committed {
        JournalEventType::ReceiptCommitted
    } else {
        JournalEventType::ReceiptFailed
    };

    let seq = append_event_tx(
        tx,
        instance_id,
        Some(attempt_id),
        Some(&op_id),
        Some(&EffectId(effect_id_str)),
        &event_type,
        None,
        payload,
        emitter_epoch,
        timestamp_ms,
    )?;

    {
        let mut stmt = tx.prepare_cached(
            "UPDATE outbox SET status = 'RECEIVED', receipt_kind = ?1 WHERE attempt_id = ?2",
        )?;
        stmt.execute(params![receipt_tag, attempt_id.0])?;
    }

    let next_ext = if prior_positive {
        ExternalFactStatus::Conflict
    } else {
        match (&cur_ext, committed) {
            (ExternalFactStatus::ConfirmedCommitted, _) => ExternalFactStatus::ConfirmedCommitted,
            (ExternalFactStatus::Conflict, _) => ExternalFactStatus::Conflict,
            (_, true) => ExternalFactStatus::ConfirmedCommitted,
            (ExternalFactStatus::None, false) => ExternalFactStatus::ConfirmedFailed,
            (ExternalFactStatus::ConfirmedFailed, false) => ExternalFactStatus::ConfirmedFailed,
        }
    };

    // If `next_ext` transitions to `Conflict`, ALWAYS reopen to `Reconciling` (except `Compensating`)
    // EVEN if `cur_state` was `Settled`, `Escalated`, or `CommittedUnconsumed` so `Settled + Conflict`
    // is structurally impossible (closes P0-D & P0-E!).
    let next_state = if next_ext == ExternalFactStatus::Conflict {
        match cur_state {
            ObligationState::Compensating { .. } => cur_state.clone(),
            _ => ObligationState::Reconciling,
        }
    } else {
        match cur_state {
            ObligationState::Settled
            | ObligationState::Compensating { .. }
            | ObligationState::Escalated { .. } => cur_state.clone(),
            ObligationState::CommittedUnconsumed => ObligationState::CommittedUnconsumed,
            ObligationState::Requested
            | ObligationState::InFlight
            | ObligationState::Unknown
            | ObligationState::Reconciling
            | ObligationState::Failed => {
                if next_ext == ExternalFactStatus::ConfirmedCommitted {
                    ObligationState::CommittedUnconsumed
                } else {
                    ObligationState::Failed
                }
            }
        }
    };

    // Preserve settlement `updated_seq` when a benign late receipt leaves a Settled obligation unchanged (closes P1!)
    if cur_state == ObligationState::Settled && next_state == cur_state && next_ext == cur_ext {
        return Ok(ReceiptOutcome::Applied);
    }

    {
        let mut stmt = tx.prepare_cached(
            "UPDATE obligations SET state_json = ?1, external_status_json = ?2, updated_seq = ?3
             WHERE instance_id = ?4 AND op_key = ?5",
        )?;
        stmt.execute(params![
            serde_json::to_string(&next_state)?,
            serde_json::to_string(&next_ext)?,
            seq as i64,
            instance_id,
            op_key,
        ])?;
    }

    Ok(ReceiptOutcome::Applied)
}

#[allow(clippy::too_many_arguments)]
fn validate_outbox_attempt_conn(
    conn: &Connection,
    instance_id: &str,
    attempt_id: &AttemptId,
    op_id: &OperationId,
    effect_id: &EffectId,
    contract_ver: u32,
    expected_epoch: u64,
    dedup_key: Option<&str>,
    input_digest: &str,
) -> Result<(), LedgerError> {
    type OutboxVerifyRow = (String, String, i64, Option<String>, String, Option<String>);
    let row: Option<OutboxVerifyRow> = conn
        .prepare_cached(
            "SELECT op_key, effect_id, fencing_epoch, dedup_key, status, receipt_kind
             FROM outbox WHERE attempt_id = ?1 AND instance_id = ?2",
        )?
        .query_row(params![attempt_id.0, instance_id], |r| {
            Ok((
                r.get(0)?,
                r.get(1)?,
                r.get(2)?,
                r.get(3)?,
                r.get(4)?,
                r.get(5)?,
            ))
        })
        .optional()?;
    let (
        recorded_op_key,
        recorded_effect,
        recorded_epoch,
        recorded_dedup,
        recorded_status,
        recorded_receipt_kind,
    ) = row.ok_or_else(|| LedgerError::UnknownAttempt(attempt_id.0.clone()))?;
    let attempted_op_key = op_id.canonical_key();
    if recorded_op_key != attempted_op_key {
        return Err(LedgerError::InvalidTransition(format!(
            "OUTBOX_OP_MISMATCH: attempt `{}` belongs to `{recorded_op_key}`, not `{attempted_op_key}`",
            attempt_id.0
        )));
    }
    if recorded_effect != effect_id.0 {
        return Err(LedgerError::InvalidTransition(format!(
            "OUTBOX_EFFECT_MISMATCH: attempt `{}` belongs to effect `{recorded_effect}`, not `{}`",
            attempt_id.0, effect_id.0
        )));
    }
    if recorded_epoch as u64 != expected_epoch {
        return Err(LedgerError::FencingRejected {
            emitter_epoch: expected_epoch,
            current_epoch: recorded_epoch as u64,
        });
    }
    if recorded_dedup.as_deref() != dedup_key {
        return Err(LedgerError::InvalidTransition(format!(
            "OUTBOX_DEDUP_MISMATCH: attempt `{}` recorded dedup_key={recorded_dedup:?}, attempted {dedup_key:?}",
            attempt_id.0
        )));
    }
    if recorded_status != "DISPATCHED" || recorded_receipt_kind.is_some() {
        return Err(LedgerError::InvalidTransition(format!(
            "OUTBOX_ALREADY_CLAIMED_OR_FINALIZED: attempt `{}` status={recorded_status}, receipt={recorded_receipt_kind:?}",
            attempt_id.0
        )));
    }
    let current_inst_epoch: i64 = conn
        .prepare_cached("SELECT fencing_epoch FROM instances WHERE instance_id = ?1")?
        .query_row(params![instance_id], |r| r.get(0))
        .optional()?
        .ok_or_else(|| LedgerError::NotFound(format!("instance `{instance_id}`")))?;
    if current_inst_epoch as u64 != expected_epoch {
        return Err(LedgerError::FencingRejected {
            emitter_epoch: expected_epoch,
            current_epoch: current_inst_epoch as u64,
        });
    }
    type ObligationVerifyRow = (
        i64,
        String,
        String,
        String,
        String,
        Option<String>,
        Option<String>,
    );
    let ob_row: Option<ObligationVerifyRow> = conn
        .prepare_cached(
            "SELECT contract_ver, input_digest, state_json, external_status_json,
                    effect_id, dedup_key, last_attempt_id
             FROM obligations WHERE instance_id = ?1 AND op_key = ?2",
        )?
        .query_row(params![instance_id, recorded_op_key], |r| {
            Ok((
                r.get(0)?,
                r.get(1)?,
                r.get(2)?,
                r.get(3)?,
                r.get(4)?,
                r.get(5)?,
                r.get(6)?,
            ))
        })
        .optional()?;
    let (
        recorded_ver,
        recorded_digest,
        ob_state_json,
        ob_ext_json,
        ob_effect_id,
        ob_dedup_key,
        ob_last_attempt_id,
    ) = ob_row.ok_or_else(|| LedgerError::NotFound(recorded_op_key.clone()))?;
    if ob_last_attempt_id.as_deref() != Some(attempt_id.0.as_str()) {
        return Err(LedgerError::InvalidTransition(format!(
            "OUTBOX_ATTEMPT_SUPERSEDED: attempt `{}` is not the active attempt ({ob_last_attempt_id:?}) for `{recorded_op_key}`",
            attempt_id.0
        )));
    }
    if ob_effect_id != recorded_effect {
        return Err(LedgerError::InvalidTransition(format!(
            "OUTBOX_OBLIGATION_EFFECT_MISMATCH: obligation effect `{ob_effect_id}` != outbox `{recorded_effect}`"
        )));
    }
    if ob_dedup_key != recorded_dedup {
        return Err(LedgerError::InvalidTransition(format!(
            "OUTBOX_OBLIGATION_DEDUP_MISMATCH: obligation dedup `{ob_dedup_key:?}` != outbox `{recorded_dedup:?}`"
        )));
    }
    let ob_state: ObligationState = serde_json::from_str(&ob_state_json)?;
    let ob_ext: ExternalFactStatus = serde_json::from_str(&ob_ext_json)?;
    if matches!(
        ob_state,
        ObligationState::Settled
            | ObligationState::Failed
            | ObligationState::CommittedUnconsumed
            | ObligationState::Compensating { .. }
    ) || ob_ext == ExternalFactStatus::ConfirmedCommitted
    {
        return Err(LedgerError::InvalidTransition(format!(
            "OUTBOX_OBLIGATION_ALREADY_COMMITTED_OR_TERMINAL: obligation `{recorded_op_key}` is {:?} ({:?}); refusing re-dispatch of `{}`",
            ob_state, ob_ext, attempt_id.0
        )));
    }
    if recorded_ver as u32 != contract_ver {
        return Err(LedgerError::InvalidTransition(format!(
            "OUTBOX_CONTRACT_VER_MISMATCH: attempt `{}` recorded contract_ver={recorded_ver}, attempted {contract_ver}",
            attempt_id.0
        )));
    }
    if recorded_digest != input_digest {
        return Err(LedgerError::InputDigestMismatch {
            op_key: recorded_op_key,
            recorded_digest,
            attempted_digest: input_digest.to_string(),
        });
    }
    Ok(())
}

pub(super) fn check_epoch_exact_tx(
    tx: &rusqlite::Transaction<'_>,
    instance_id: &str,
    emitter_epoch: u64,
) -> Result<u64, LedgerError> {
    let cur_epoch: Option<i64> = tx
        .prepare_cached("SELECT fencing_epoch FROM instances WHERE instance_id = ?1")?
        .query_row(params![instance_id], |r| r.get(0))
        .optional()?;
    let cur_epoch = cur_epoch.ok_or_else(|| LedgerError::NotFound(instance_id.to_string()))? as u64;
    if emitter_epoch != cur_epoch {
        return Err(LedgerError::FencingRejected {
            emitter_epoch,
            current_epoch: cur_epoch,
        });
    }
    Ok(cur_epoch)
}

pub(super) fn alloc_attempt_id_tx(
    tx: &rusqlite::Transaction<'_>,
    instance_id: &str,
    effect_id: &EffectId,
) -> Result<AttemptId, LedgerError> {
    let cur: i64 = tx
        .prepare_cached("SELECT next_attempt_seq FROM instances WHERE instance_id = ?1")?
        .query_row(params![instance_id], |r| r.get(0))?;
    let next = (cur + 1) as u64;
    tx.prepare_cached("UPDATE instances SET next_attempt_seq = ?1 WHERE instance_id = ?2")?
        .execute(params![next as i64, instance_id])?;
    // Length-prefixed injective AttemptId encoding (eliminates cross-instance `a:b`+`c` vs `a`+`b:c` collisions!)
    Ok(AttemptId(format!(
        "att:{}:{}:{}:{}:{next}",
        instance_id.len(),
        instance_id,
        effect_id.0.len(),
        effect_id.0
    )))
}

#[allow(clippy::too_many_arguments)]
pub(super) fn append_event_tx(
    tx: &rusqlite::Transaction<'_>,
    instance_id: &str,
    attempt_id: Option<&AttemptId>,
    op_id: Option<&OperationId>,
    effect_id: Option<&EffectId>,
    event_type: &JournalEventType,
    input_digest: Option<&str>,
    payload: &Val,
    emitter_epoch: u64,
    timestamp_ms: u64,
) -> Result<u64, LedgerError> {
    let cur_seq: i64 = tx
        .prepare_cached("SELECT journal_seq FROM instances WHERE instance_id = ?1")?
        .query_row(params![instance_id], |r| r.get(0))?;
    let next_seq = (cur_seq + 1) as u64;
    let op_json = match op_id {
        Some(op) => Some(serde_json::to_string(op)?),
        None => None,
    };
    tx.prepare_cached(
        "INSERT INTO journal_events (
            instance_id, seq, attempt_id, operation_id_json, effect_id,
            event_type_json, input_digest, payload_json, emitter_epoch, timestamp_ms
         ) VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9, ?10)",
    )?
    .execute(params![
        instance_id,
        next_seq as i64,
        attempt_id.map(|a| a.0.as_str()),
        op_json,
        effect_id.map(|e| e.0.as_str()),
        serde_json::to_string(event_type)?,
        input_digest,
        serde_json::to_string(payload)?,
        emitter_epoch as i64,
        timestamp_ms as i64,
    ])?;
    tx.prepare_cached("UPDATE instances SET journal_seq = ?1 WHERE instance_id = ?2")?
        .execute(params![next_seq as i64, instance_id])?;
    Ok(next_seq)
}
