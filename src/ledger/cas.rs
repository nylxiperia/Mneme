//! Verification snapshot capture, ticket-bound fencing CAS upgrades, pure event reducers,
//! and low-level SQLite read/hash helpers.

use crate::ir::{ArtifactId, AttemptId, EffectId, FrozenVow, OperationId, Val};
use crate::ledger::outbox::append_event_tx;
use crate::ledger::schema::Ledger;
use crate::ledger::types::{
    ApprovalRow, CasOutcome, ExternalFactStatus, InstanceRow, JournalEvent, JournalEventType,
    LedgerError, ObligationRecord, ObligationState, OutboxRow, SnapshotBundle, StreamRow,
    TakeoverTicket, VerificationSnapshot, checked_sql_i64,
};
use rusqlite::{Connection, OptionalExtension, TransactionBehavior, params};
use std::borrow::Cow;
use std::collections::BTreeMap;

impl Ledger {
    /// Capture an atomic, consistent snapshot + all instance tables in a single read transaction.
    pub fn capture_verification_snapshot(
        &mut self,
        instance_id: &str,
    ) -> Result<SnapshotBundle, LedgerError> {
        let tx = self
            .conn
            .transaction_with_behavior(TransactionBehavior::Deferred)?;
        let inst = get_instance_conn(&tx, instance_id)?;
        let events = list_events_conn(&tx, instance_id)?;
        let obligations = list_obligations_conn(&tx, instance_id)?;
        let outbox = list_outbox_conn(&tx, instance_id)?;
        let approvals = list_approvals_conn(&tx, instance_id)?;
        let streams = list_streams_conn(&tx, instance_id)?;
        tx.commit()?;
        let snapshot = VerificationSnapshot {
            ledger_id: self.ledger_id.clone(),
            instance_id: inst.instance_id.clone(),
            artifact_id: inst.artifact_id.clone(),
            artifact_content_hash: inst.artifact_content_hash.clone(),
            fencing_epoch: inst.fencing_epoch,
            journal_seq: inst.journal_seq,
            obligation_state_hash: inst.obligation_state_hash.clone(),
            cumulative_vow_hash: inst.cumulative_vow_hash.clone(),
        };
        Ok(SnapshotBundle {
            snapshot,
            instance: inst,
            events,
            obligations,
            outbox,
            approvals,
            streams,
        })
    }


    /// Authoritative Ticket-Bound Atomic Fencing Upgrade CAS (closes P0-1!).
    /// Accepts ONLY a crate-sealed `TakeoverTicket` minted by `verify_takeover` on THIS exact `ledger_id`,
    /// checks ALL snapshot fields INCLUDING `artifact_content_hash` and `cumulative_vow_hash`,
    /// and persists the target content hash + merged cumulative vow!
    pub fn try_upgrade_cas_authorized(
        &mut self,
        ticket: &TakeoverTicket,
        timestamp_ms: u64,
    ) -> Result<CasOutcome, LedgerError> {
        if ticket.ledger_id != self.ledger_id {
            return Err(LedgerError::SnapshotConflict(format!(
                "TICKET_LEDGER_MISMATCH: ticket belongs to ledger `{}`, target is `{}`",
                ticket.ledger_id, self.ledger_id
            )));
        }
        self.execute_upgrade_cas_raw(
            &ticket.snapshot,
            &ticket.target_artifact,
            &ticket.target_artifact_content_hash,
            &ticket.new_cumulative_vow_json,
            &ticket.new_cumulative_vow_hash,
            timestamp_ms,
        )
    }

    /// Crate-internal CAS helper for L3 fencing checks on in-memory cloned ledgers only.
    pub(crate) fn try_upgrade_cas_internal(
        &mut self,
        snapshot: &VerificationSnapshot,
        new_artifact: &ArtifactId,
        new_artifact_content_hash: &str,
        new_vow: &FrozenVow,
        timestamp_ms: u64,
    ) -> Result<CasOutcome, LedgerError> {
        let vow_json = serde_json::to_string(new_vow)?;
        let vow_hash = new_vow.content_hash();
        self.execute_upgrade_cas_raw(
            snapshot,
            new_artifact,
            new_artifact_content_hash,
            &vow_json,
            &vow_hash,
            timestamp_ms,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn execute_upgrade_cas_raw(
        &mut self,
        snapshot: &VerificationSnapshot,
        new_artifact: &ArtifactId,
        new_artifact_content_hash: &str,
        new_vow_json: &str,
        new_vow_hash: &str,
        timestamp_ms: u64,
    ) -> Result<CasOutcome, LedgerError> {
        let new_epoch = snapshot.fencing_epoch.checked_add(1).ok_or_else(|| {
            LedgerError::InvalidTransition("SQLITE_I64_OVERFLOW: fencing_epoch overflow".to_string())
        })?;
        let new_epoch_i64 = checked_sql_i64("new_epoch", new_epoch)?;
        let old_epoch_i64 = checked_sql_i64("fencing_epoch", snapshot.fencing_epoch)?;
        let old_seq_i64 = checked_sql_i64("journal_seq", snapshot.journal_seq)?;
        let tx = self
            .conn
            .transaction_with_behavior(TransactionBehavior::Immediate)?;
        let updated = tx.execute(
            "UPDATE instances
                SET artifact_id = ?1,
                    artifact_content_hash = ?2,
                    fencing_epoch = ?3,
                    cumulative_vow_json = ?4,
                    cumulative_vow_hash = ?5
              WHERE instance_id = ?6
                AND artifact_id = ?7
                AND artifact_content_hash = ?8
                AND fencing_epoch = ?9
                AND journal_seq = ?10
                AND obligation_state_hash = ?11
                AND cumulative_vow_hash = ?12",
            params![
                new_artifact.0,
                new_artifact_content_hash,
                new_epoch_i64,
                new_vow_json,
                new_vow_hash,
                snapshot.instance_id,
                snapshot.artifact_id.0,
                snapshot.artifact_content_hash,
                old_epoch_i64,
                old_seq_i64,
                snapshot.obligation_state_hash,
                snapshot.cumulative_vow_hash,
            ],
        )?;

        if updated == 0 {
            let actual = get_instance_conn(&tx, &snapshot.instance_id)?;
            tx.commit()?;
            return Ok(CasOutcome::Conflict {
                actual_artifact: actual.artifact_id,
                actual_seq: actual.journal_seq,
                actual_obl_hash: actual.obligation_state_hash,
                actual_epoch: actual.fencing_epoch,
            });
        }

        let upgrade_seq = append_event_tx(
            &tx,
            &snapshot.instance_id,
            None,
            None,
            None,
            &JournalEventType::UpgradeApplied,
            None,
            &Val::record([
                ("from", Val::Str(snapshot.artifact_id.0.clone())),
                ("to", Val::Str(new_artifact.0.clone())),
                ("new_epoch", Val::Int(new_epoch as i64)),
                ("cumulative_vow_hash", Val::Str(new_vow_hash.to_string())),
            ]),
            new_epoch,
            timestamp_ms,
        )?;
        tx.commit()?;
        Ok(CasOutcome::Upgraded {
            new_epoch,
            upgrade_seq,
        })
    }

    /// Reconstruct persisted pre-fetched item facts and aggregate observations directly from SQLite journal!
    pub fn persisted_epistemic_facts(
        &self,
        instance_id: &str,
        target_effect: &EffectId,
    ) -> Result<(BTreeMap<String, bool>, Option<usize>), LedgerError> {
        let events = self.list_events(instance_id)?;
        Ok(persisted_epistemic_facts_from_events(
            &events,
            target_effect,
        ))
    }

    /// Monotonic recorded outcome per operation key (closes P0-7!).
    /// Precedence matches `obligations.external_status`:
    /// `ReceiptCommitted` is NEVER overwritten by a later `ReceiptFailed` or `MarkedUnknown`.
    pub fn recorded_outcomes(
        &self,
        instance_id: &str,
    ) -> Result<BTreeMap<String, (JournalEventType, Val)>, LedgerError> {
        let events = self.list_events(instance_id)?;
        let mut map: BTreeMap<String, (JournalEventType, Val)> = BTreeMap::new();
        for ev in events {
            if let Some(op) = &ev.operation_id {
                let key = op.canonical_key();
                match ev.event_type {
                    JournalEventType::ReceiptConflict => {
                        // Conflict supersedes prior committed/failed until explicitly reconciled (closes P0-7!)
                        map.insert(key, (JournalEventType::ReceiptConflict, ev.payload));
                    }
                    JournalEventType::ReceiptCommitted => {
                        match map.get(&key) {
                            Some((
                                JournalEventType::ReceiptConflict
                                | JournalEventType::ReceiptCommitted,
                                _,
                            )) => {}
                            _ => {
                                map.insert(key, (JournalEventType::ReceiptCommitted, ev.payload));
                            }
                        }
                    }
                    JournalEventType::ReceiptFailed => {
                        match map.get(&key) {
                            Some((
                                JournalEventType::ReceiptConflict
                                | JournalEventType::ReceiptCommitted,
                                _,
                            )) => {}
                            _ => {
                                map.insert(key, (JournalEventType::ReceiptFailed, ev.payload));
                            }
                        }
                    }
                    JournalEventType::MarkedUnknown => {
                        match map.get(&key) {
                            Some((
                                JournalEventType::ReceiptConflict
                                | JournalEventType::ReceiptCommitted
                                | JournalEventType::ReceiptFailed,
                                _,
                            )) => {}
                            _ => {
                                map.insert(key, (JournalEventType::MarkedUnknown, ev.payload));
                            }
                        }
                    }
                    JournalEventType::ReadOnlyRecorded => {
                        map.entry(key)
                            .or_insert((JournalEventType::ReadOnlyRecorded, ev.payload));
                    }
                    _ => {}
                }
            }
        }
        Ok(map)
    }

    /// O(log N) indexed point-lookup for a single operation's monotonic recorded outcome
    /// along with its recorded `input_digest` (replaces O(N) full-journal scan on every `SimHandler::on_perform`
    /// and preserves read-only input-digest verification — closes P0-07!).
    pub fn get_recorded_outcome_for_op(
        &self,
        instance_id: &str,
        op_id: &OperationId,
    ) -> Result<Option<(JournalEventType, Val, Option<String>)>, LedgerError> {
        let op_json = serde_json::to_string(op_id)?;
        let mut stmt = self.conn.prepare_cached(
            "SELECT event_type_json, payload_json, input_digest
             FROM journal_events
             WHERE instance_id = ?1 AND operation_id_json = ?2
             ORDER BY seq ASC",
        )?;
        let rows = stmt.query_map(params![instance_id, op_json], |r| {
            Ok((
                r.get::<_, String>(0)?,
                r.get::<_, String>(1)?,
                r.get::<_, Option<String>>(2)?,
            ))
        })?;
        let mut acc: Option<(JournalEventType, Val, Option<String>)> = None;
        for row in rows {
            let (et_json, payload_json, input_digest) = row?;
            let et: JournalEventType = serde_json::from_str(&et_json)?;
            let payload: Val = serde_json::from_str(&payload_json)?;
            match et {
                JournalEventType::ReceiptConflict => {
                    acc = Some((JournalEventType::ReceiptConflict, payload, input_digest));
                }
                JournalEventType::ReceiptCommitted => {
                    if !matches!(
                        acc,
                        Some((
                            JournalEventType::ReceiptConflict | JournalEventType::ReceiptCommitted,
                            _,
                            _
                        ))
                    ) {
                        acc = Some((JournalEventType::ReceiptCommitted, payload, input_digest));
                    }
                }
                JournalEventType::ReceiptFailed => {
                    if !matches!(
                        acc,
                        Some((
                            JournalEventType::ReceiptConflict | JournalEventType::ReceiptCommitted,
                            _,
                            _
                        ))
                    ) {
                        acc = Some((JournalEventType::ReceiptFailed, payload, input_digest));
                    }
                }
                JournalEventType::MarkedUnknown => {
                    if !matches!(
                        acc,
                        Some((
                            JournalEventType::ReceiptConflict
                                | JournalEventType::ReceiptCommitted
                                | JournalEventType::ReceiptFailed,
                            _,
                            _
                        ))
                    ) {
                        acc = Some((JournalEventType::MarkedUnknown, payload, input_digest));
                    }
                }
                JournalEventType::ReadOnlyRecorded if acc.is_none() => {
                    acc = Some((JournalEventType::ReadOnlyRecorded, payload, input_digest));
                }
                _ => {}
            }
        }
        Ok(acc)
    }

    /// O(log N) PK point-lookup for an obligation's `input_digest`.
    pub fn get_obligation_input_digest(
        &self,
        instance_id: &str,
        op_key: &str,
    ) -> Result<Option<String>, LedgerError> {
        let mut stmt = self.conn.prepare_cached(
            "SELECT input_digest FROM obligations WHERE instance_id = ?1 AND op_key = ?2",
        )?;
        Ok(stmt.query_row(params![instance_id, op_key], |r| r.get(0)).optional()?)
    }

    /// O(log N) indexed point-lookup for an operation's recorded external `order_id` entity key
    /// (checks both `OperationRequested` and `CompensationSpawned`).
    pub fn get_recorded_entity_key_for_op(
        &self,
        instance_id: &str,
        op_id: &OperationId,
    ) -> Result<Option<String>, LedgerError> {
        let op_json = serde_json::to_string(op_id)?;
        let mut stmt = self.conn.prepare_cached(
            "SELECT payload_json
             FROM journal_events
             WHERE instance_id = ?1
               AND operation_id_json = ?2
               AND event_type_json IN ('\"OperationRequested\"', '\"CompensationSpawned\"')
             ORDER BY seq ASC
             LIMIT 1",
        )?;
        let payload_json: Option<String> = stmt
            .query_row(params![instance_id, op_json], |r| r.get(0))
            .optional()?;
        if let Some(raw) = payload_json {
            let val: Val = serde_json::from_str(&raw)?;
            if let Some(k) = val.get_field("order_id").and_then(Val::as_str) {
                return Ok(Some(k.to_string()));
            }
        }
        Ok(None)
    }
}

/// Shared pure reducer extracting persisted per-item epistemic facts, aggregate count, and total_items.
/// - Folds `ReceiptConflict` by invalidating conflicting receipt facts (closes P0-6!).
/// - Requires `succeeded_count` and `total_items` atomically in the SAME `AggregateObservation` event (closes P0-6!).
pub fn persisted_epistemic_facts_with_total_from_events(
    events: &[JournalEvent],
    target_effect: &EffectId,
) -> (BTreeMap<String, bool>, Option<usize>, Option<usize>) {
    let mut item_facts = BTreeMap::new();
    let mut conflicted = std::collections::BTreeSet::new();
    let mut agg_count = None;
    let mut total_items = None;
    let mut agg_seq: Option<u64> = None;
    for ev in events {
        match ev.event_type {
            JournalEventType::PreFetchedEvidence => {
                if ev.effect_id.as_ref() == Some(target_effect)
                    && let (Some(k), Some(v)) = (
                        ev.payload.get_field("item_key").and_then(Val::as_str),
                        ev.payload.get_field("committed").and_then(Val::as_bool),
                    )
                {
                    conflicted.remove(k);
                    if v {
                        item_facts.insert(k.to_string(), true);
                    } else {
                        item_facts.entry(k.to_string()).or_insert(false);
                    }
                }
            }
            JournalEventType::ReceiptConflict => {
                if ev.effect_id.as_ref() == Some(target_effect)
                    && let Some(op) = &ev.operation_id
                {
                    conflicted.insert(op.business_key.clone());
                    item_facts.remove(&op.business_key);
                    if agg_seq.is_some_and(|s| ev.seq > s) {
                        agg_count = None;
                        total_items = None;
                        agg_seq = None;
                    }
                }
            }
            JournalEventType::ReceiptCommitted => {
                if ev.effect_id.as_ref() == Some(target_effect)
                    && let Some(op) = &ev.operation_id
                {
                    let was_true = item_facts.get(&op.business_key) == Some(&true);
                    // ANY new commit after an AggregateObservation invalidates the stale count,
                    // EVEN on a previously conflicted key! (Closes P0-I!)
                    if !was_true && agg_seq.is_some_and(|s| ev.seq > s) {
                        agg_count = None;
                        total_items = None;
                        agg_seq = None;
                    }
                    if !conflicted.contains(&op.business_key) {
                        item_facts.insert(op.business_key.clone(), true);
                    }
                }
            }
            JournalEventType::ReceiptFailed => {
                if ev.effect_id.as_ref() == Some(target_effect)
                    && let Some(op) = &ev.operation_id
                    && !conflicted.contains(&op.business_key)
                {
                    item_facts.entry(op.business_key.clone()).or_insert(false);
                }
            }
            JournalEventType::AggregateObservation
                if ev.effect_id.as_ref() == Some(target_effect) =>
            {
                if let (Some(cnt), Some(tot)) = (
                    ev.payload.get_field("succeeded_count").and_then(Val::as_int),
                    ev.payload.get_field("total_items").and_then(Val::as_int),
                ) && cnt >= 0
                    && tot >= 0
                    && cnt <= tot
                {
                    agg_count = Some(cnt as usize);
                    total_items = Some(tot as usize);
                    agg_seq = Some(ev.seq);
                }
            }
            _ => {}
        }
    }
    (item_facts, agg_count, total_items)
}

pub fn persisted_epistemic_facts_from_events(
    events: &[JournalEvent],
    target_effect: &EffectId,
) -> (BTreeMap<String, bool>, Option<usize>) {
    let (facts, agg, _) = persisted_epistemic_facts_with_total_from_events(events, target_effect);
    (facts, agg)
}

pub(super) fn get_instance_conn(conn: &Connection, instance_id: &str) -> Result<InstanceRow, LedgerError> {
    conn.query_row(
        "SELECT instance_id, artifact_id, artifact_content_hash, fencing_epoch, journal_seq,
                next_attempt_seq, obligation_state_hash, cumulative_vow_json, cumulative_vow_hash, status
         FROM instances WHERE instance_id = ?1",
        params![instance_id],
        |row| {
            Ok(InstanceRow {
                instance_id: row.get(0)?,
                artifact_id: ArtifactId(row.get(1)?),
                artifact_content_hash: row.get(2)?,
                fencing_epoch: row.get::<_, i64>(3)? as u64,
                journal_seq: row.get::<_, i64>(4)? as u64,
                next_attempt_seq: row.get::<_, i64>(5)? as u64,
                obligation_state_hash: row.get(6)?,
                cumulative_vow_json: row.get(7)?,
                cumulative_vow_hash: row.get(8)?,
                status: row.get(9)?,
            })
        },
    )
    .optional()?
    .ok_or_else(|| LedgerError::NotFound(format!("instance `{instance_id}`")))
}

pub(super) fn list_events_conn(conn: &Connection, instance_id: &str) -> Result<Vec<JournalEvent>, LedgerError> {
    let mut stmt = conn.prepare_cached(
        "SELECT instance_id, seq, attempt_id, operation_id_json, effect_id, event_type_json,
                input_digest, payload_json, emitter_epoch, timestamp_ms
         FROM journal_events WHERE instance_id = ?1 ORDER BY seq ASC",
    )?;
    let rows = stmt.query_map(params![instance_id], |row| {
        Ok((
            row.get::<_, String>(0)?,
            row.get::<_, i64>(1)? as u64,
            row.get::<_, Option<String>>(2)?,
            row.get::<_, Option<String>>(3)?,
            row.get::<_, Option<String>>(4)?,
            row.get::<_, String>(5)?,
            row.get::<_, Option<String>>(6)?,
            row.get::<_, String>(7)?,
            row.get::<_, i64>(8)? as u64,
            row.get::<_, i64>(9)? as u64,
        ))
    })?;
    let mut out = Vec::new();
    for r in rows {
        let (inst, seq, att, op_json, eff, et_json, digest, payload_json, epoch, ts) = r?;
        out.push(JournalEvent {
            instance_id: inst,
            seq,
            attempt_id: att.map(AttemptId),
            operation_id: match op_json {
                Some(s) => Some(serde_json::from_str(&s)?),
                None => None,
            },
            effect_id: eff.map(EffectId),
            event_type: serde_json::from_str(&et_json)?,
            input_digest: digest,
            payload: serde_json::from_str(&payload_json)?,
            emitter_epoch: epoch,
            timestamp_ms: ts,
        });
    }
    Ok(out)
}

pub(super) fn list_obligations_conn(
    conn: &Connection,
    instance_id: &str,
) -> Result<Vec<ObligationRecord>, LedgerError> {
    let mut stmt = conn.prepare_cached(
        "SELECT instance_id, operation_id_json, effect_id, contract_ver, parent_op_key,
                state_json, external_status_json, input_digest, dedup_key, dedup_expires_ms,
                last_attempt_id, created_ms, updated_seq
         FROM obligations WHERE instance_id = ?1 ORDER BY op_key ASC",
    )?;
    let rows = stmt.query_map(params![instance_id], |r| {
        Ok((
            r.get::<_, String>(0)?,
            r.get::<_, String>(1)?,
            r.get::<_, String>(2)?,
            r.get::<_, i64>(3)? as u32,
            r.get::<_, Option<String>>(4)?,
            r.get::<_, String>(5)?,
            r.get::<_, String>(6)?,
            r.get::<_, String>(7)?,
            r.get::<_, Option<String>>(8)?,
            r.get::<_, Option<i64>>(9)?.map(|v| v as u64),
            r.get::<_, Option<String>>(10)?,
            r.get::<_, i64>(11)? as u64,
            r.get::<_, i64>(12)? as u64,
        ))
    })?;
    let mut out = Vec::new();
    for r in rows {
        let (inst, op_json, eff, cver, parent, st_json, ext_json, digest, dkey, dexp, latt, cms, useq) =
            r?;
        out.push(ObligationRecord {
            instance_id: inst,
            operation_id: serde_json::from_str(&op_json)?,
            effect_id: EffectId(eff),
            contract_ver: cver,
            parent_op_key: parent,
            state: serde_json::from_str(&st_json)?,
            external_status: serde_json::from_str(&ext_json)?,
            input_digest: digest,
            dedup_key: dkey,
            dedup_expires_ms: dexp,
            last_attempt_id: latt.map(AttemptId),
            created_ms: cms,
            updated_seq: useq,
        });
    }
    Ok(out)
}

pub(super) fn list_outbox_conn(conn: &Connection, instance_id: &str) -> Result<Vec<OutboxRow>, LedgerError> {
    let mut stmt = conn.prepare_cached(
        "SELECT attempt_id, instance_id, op_key, effect_id, fencing_epoch,
                dedup_key, dedup_expires_ms, payload_json, status, receipt_kind
         FROM outbox WHERE instance_id = ?1 ORDER BY attempt_id ASC",
    )?;
    let rows = stmt.query_map(params![instance_id], |r| {
        Ok((
            r.get::<_, String>(0)?,
            r.get::<_, String>(1)?,
            r.get::<_, String>(2)?,
            r.get::<_, String>(3)?,
            r.get::<_, i64>(4)? as u64,
            r.get::<_, Option<String>>(5)?,
            r.get::<_, Option<i64>>(6)?.map(|v| v as u64),
            r.get::<_, String>(7)?,
            r.get::<_, String>(8)?,
            r.get::<_, Option<String>>(9)?,
        ))
    })?;
    let mut out = Vec::new();
    for r in rows {
        let (att, inst, op_key, eff, epoch, dkey, dexp, payload_json, status, rkind) = r?;
        out.push(OutboxRow {
            attempt_id: AttemptId(att),
            instance_id: inst,
            op_key,
            effect_id: EffectId(eff),
            fencing_epoch: epoch,
            dedup_key: dkey,
            dedup_expires_ms: dexp,
            payload: serde_json::from_str(&payload_json)?,
            status,
            receipt_kind: rkind,
        });
    }
    Ok(out)
}

pub(super) fn list_approvals_conn(
    conn: &Connection,
    instance_id: &str,
) -> Result<Vec<ApprovalRow>, LedgerError> {
    let mut stmt = conn.prepare_cached(
        "SELECT correlation_id, instance_id, op_key, status, expires_ms,
                decision_payload_json, resolved_at_ms
         FROM approvals WHERE instance_id = ?1 ORDER BY correlation_id ASC",
    )?;
    let rows = stmt.query_map(params![instance_id], |r| {
        Ok((
            r.get::<_, String>(0)?,
            r.get::<_, String>(1)?,
            r.get::<_, String>(2)?,
            r.get::<_, String>(3)?,
            r.get::<_, i64>(4)? as u64,
            r.get::<_, Option<String>>(5)?,
            r.get::<_, Option<i64>>(6)?.map(|v| v as u64),
        ))
    })?;
    let mut out = Vec::new();
    for r in rows {
        let (cid, inst, op_key, status, expires_ms, dec_json, res_ms) = r?;
        let decision_payload = match dec_json {
            Some(s) => Some(serde_json::from_str(&s)?),
            None => None,
        };
        out.push(ApprovalRow {
            correlation_id: cid,
            instance_id: inst,
            op_key,
            status,
            expires_ms,
            decision_payload,
            resolved_at_ms: res_ms,
        });
    }
    Ok(out)
}

pub(super) fn list_streams_conn(conn: &Connection, instance_id: &str) -> Result<Vec<StreamRow>, LedgerError> {
    let mut stmt = conn.prepare_cached(
        "SELECT instance_id, correlation_id, stream_id, last_chunk_seq, finalized
         FROM streams WHERE instance_id = ?1 ORDER BY correlation_id ASC, stream_id ASC",
    )?;
    let rows = stmt.query_map(params![instance_id], |r| {
        Ok((
            r.get::<_, String>(0)?,
            r.get::<_, String>(1)?,
            r.get::<_, String>(2)?,
            r.get::<_, Option<i64>>(3)?.map(|v| v as u64),
            r.get::<_, i64>(4)? != 0,
        ))
    })?;
    let mut out = Vec::new();
    for r in rows {
        let (inst, cid, sid, last_seq, fin) = r?;
        out.push(StreamRow {
            instance_id: inst,
            correlation_id: cid,
            stream_id: sid,
            last_chunk_seq: last_seq,
            finalized: fin,
        });
    }
    Ok(out)
}

fn state_canonical_tag_from_json(state_json: &str) -> Result<Cow<'static, str>, LedgerError> {
    match state_json {
        "\"Requested\"" => Ok(Cow::Borrowed("Requested")),
        "\"InFlight\"" => Ok(Cow::Borrowed("InFlight")),
        "\"CommittedUnconsumed\"" => Ok(Cow::Borrowed("CommittedUnconsumed")),
        "\"Failed\"" => Ok(Cow::Borrowed("Failed")),
        "\"Unknown\"" => Ok(Cow::Borrowed("Unknown")),
        "\"Reconciling\"" => Ok(Cow::Borrowed("Reconciling")),
        "\"Settled\"" => Ok(Cow::Borrowed("Settled")),
        other => {
            let st: ObligationState = serde_json::from_str(other)?;
            Ok(Cow::Owned(st.canonical_tag()))
        }
    }
}

fn external_status_from_json(ext_json: &str) -> Result<ExternalFactStatus, LedgerError> {
    match ext_json {
        "\"None\"" => Ok(ExternalFactStatus::None),
        "\"ConfirmedCommitted\"" => Ok(ExternalFactStatus::ConfirmedCommitted),
        "\"ConfirmedFailed\"" => Ok(ExternalFactStatus::ConfirmedFailed),
        "\"Conflict\"" => Ok(ExternalFactStatus::Conflict),
        other => Ok(serde_json::from_str(other)?),
    }
}

/// Zero-deserialization streamed obligation hash refresh (byte-for-byte identical to `compute_obligations_hash`).
pub(super) fn refresh_obligation_hash_tx(
    tx: &rusqlite::Transaction<'_>,
    instance_id: &str,
) -> Result<(), LedgerError> {
    let mut hasher = blake3::Hasher::new();
    let mut buf: Vec<u8> = Vec::with_capacity(256);
    {
        let mut stmt = tx.prepare_cached(
            "SELECT op_key, effect_id, contract_ver, parent_op_key,
                    state_json, external_status_json, input_digest,
                    dedup_key, dedup_expires_ms, last_attempt_id
             FROM obligations WHERE instance_id = ?1 ORDER BY op_key ASC",
        )?;
        let mut rows = stmt.query(params![instance_id])?;
        while let Some(r) = rows.next()? {
            let op_key: String = r.get(0)?;
            let effect_id: String = r.get(1)?;
            let contract_ver: u32 = r.get::<_, i64>(2)? as u32;
            let parent_op_key: Option<String> = r.get(3)?;
            let state_json: String = r.get(4)?;
            let ext_json: String = r.get(5)?;
            let input_digest: String = r.get(6)?;
            let dedup_key: Option<String> = r.get(7)?;
            let dedup_expires_ms: Option<u64> = r.get::<_, Option<i64>>(8)?.map(|v| v as u64);
            let last_attempt_id: Option<String> = r.get(9)?;

            let state_tag = state_canonical_tag_from_json(&state_json)?;
            let ext_status = external_status_from_json(&ext_json)?;

            buf.clear();
            serde_json::to_writer(
                &mut buf,
                &(
                    &op_key,
                    &effect_id,
                    contract_ver,
                    state_tag.as_ref(),
                    &ext_status,
                    &input_digest,
                    &parent_op_key,
                    &dedup_key,
                    dedup_expires_ms,
                    &last_attempt_id,
                ),
            )?;
            hasher.update(&(buf.len() as u64).to_le_bytes());
            hasher.update(&buf);
        }
    }
    let hash = hasher.finalize().to_hex().to_string();
    let mut upd = tx.prepare_cached(
        "UPDATE instances SET obligation_state_hash = ?1 WHERE instance_id = ?2",
    )?;
    upd.execute(params![hash, instance_id])?;
    Ok(())
}

/// Canonical BLAKE3 hash covering ALL obligation fields.
pub fn compute_obligations_hash(obligations: &[ObligationRecord]) -> String {
    let mut hasher = blake3::Hasher::new();
    let mut buf: Vec<u8> = Vec::with_capacity(256);
    for ob in obligations {
        buf.clear();
        let _ = serde_json::to_writer(
            &mut buf,
            &(
                ob.operation_id.canonical_key(),
                &ob.effect_id.0,
                ob.contract_ver,
                ob.state.canonical_tag(),
                &ob.external_status,
                &ob.input_digest,
                &ob.parent_op_key,
                &ob.dedup_key,
                ob.dedup_expires_ms,
                ob.last_attempt_id.as_ref().map(|a| &a.0),
            ),
        );
        hasher.update(&(buf.len() as u64).to_le_bytes());
        hasher.update(&buf);
    }
    hasher.finalize().to_hex().to_string()
}
