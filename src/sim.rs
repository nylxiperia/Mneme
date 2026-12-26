//! Deterministic Fault Simulator (`SimWorld`) and Independent Per-Property Business Oracle.
//! Matches faults structurally by (effect_id, entity_key, delivery_index) with explicit hit counts
//! so zero fault injections can silently miss (fixes P0-01, P0-11, P1-04).

use crate::ir::{
    AttemptId, CoreExpr, DedupGuarantee, EffectContract, EffectId, EffectKind, ObligationAction,
    OperationId, OutcomeVal, SiteId, Val,
};
use crate::ledger::{
    JournalEventType, Ledger, LedgerError, LedgerObligationOp, ObligationState,
};
use crate::machine::{InteractionHandler, MachineError, RaceResolution};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ExternalActionLog {
    pub seq: u64,
    pub timestamp_ms: u64,
    pub effect_id: EffectId,
    pub entity_key: String,
    pub dedup_key: Option<String>,
    pub attempt_id: AttemptId,
    pub emitter_epoch: u64,
    pub payload: Val,
    pub deduplicated: bool,
}

/// Structural fault rule matched by (effect_id, entity_key, 1-based delivery_index).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct FaultTarget {
    pub effect_id: String,
    pub entity_key: String,
    /// 1-based delivery index for this (effect_id, entity_key) pair.
    pub delivery_index: u32,
}

impl FaultTarget {
    pub fn new(effect_id: impl Into<String>, entity_key: impl Into<String>, delivery_index: u32) -> Self {
        Self {
            effect_id: effect_id.into(),
            entity_key: entity_key.into(),
            delivery_index,
        }
    }
}

/// Fault injection directives for deterministic DST runs with hit-count telemetry.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct FaultSchedule {
    pub crash_before_send: BTreeSet<FaultTarget>,
    pub drop_receipt_after_commit: BTreeSet<FaultTarget>,
    pub clock_jump_before_delivery: BTreeMap<FaultTarget, u64>,
    pub force_external_fail_keys: BTreeSet<String>,
    /// Tracks how many times each fault target actually fired (tests assert > 0!).
    pub hit_counts: BTreeMap<String, usize>,
}

impl FaultSchedule {
    fn record_hit(&mut self, kind: &str, t: &FaultTarget) {
        let key = format!("{kind}:{}:{}:{}", t.effect_id, t.entity_key, t.delivery_index);
        *self.hit_counts.entry(key).or_insert(0) += 1;
    }

    pub fn total_hits(&self) -> usize {
        self.hit_counts.values().sum()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct UndeliveredReceipt {
    pub attempt_id: AttemptId,
    pub op_id: OperationId,
    pub emitter_epoch: u64,
    pub committed: bool,
    pub payload: Val,
}

/// Ground-truth external world independent of Mneme's local SQLite ledger.
#[derive(Debug, Clone, Default)]
pub struct SimWorld {
    pub now_ms: u64,
    pub next_seq: u64,
    pub external_log: Vec<ExternalActionLog>,
    /// External service idempotency cache: (effect_id, dedup_key) -> (expires_at_ms, stored_result).
    pub dedup_cache: BTreeMap<(String, String), (u64, Val)>,
    /// Ground-truth delivery counts per (effect_id, entity_key) for structural fault matching.
    pub delivery_counts: BTreeMap<(String, String), u32>,
    /// Ground-truth committed execution counts per (effect_id, entity_key).
    pub committed_counts: BTreeMap<(String, String), u32>,
    /// Ground-truth cancelled business entities.
    pub cancelled_keys: BTreeSet<String>,
    /// Pending late receipts that occurred externally but have not yet reached the local ledger.
    pub undelivered_receipts: Vec<UndeliveredReceipt>,
    /// Available read-only query effects in the external world.
    pub queryable_effects: BTreeSet<EffectId>,
    /// Fencing checkpoints recorded when an upgrade CAS bumps epoch: (external_seq_at_upgrade, min_valid_epoch).
    pub fencing_barriers: Vec<(u64, u64)>,
    pub faults: FaultSchedule,
}

/// Maximum timestamp representable in SQLite signed 64-bit integer columns (`i64::MAX`).
pub const MAX_SIM_CLOCK_MS: u64 = i64::MAX as u64;

impl SimWorld {
    pub fn new(start_ms: u64) -> Self {
        Self {
            now_ms: start_ms.min(MAX_SIM_CLOCK_MS),
            ..Self::default()
        }
    }

    pub fn advance_clock(&mut self, delta_ms: u64) {
        self.now_ms = self.now_ms.saturating_add(delta_ms).min(MAX_SIM_CLOCK_MS);
    }

    /// Record a fencing barrier at current external sequence: any subsequent external write with
    /// `emitter_epoch < min_valid_epoch` will be flagged by `check_fencing_oracle`.
    pub fn mark_fencing_barrier(&mut self, min_valid_epoch: u64) {
        self.fencing_barriers.push((self.next_seq, min_valid_epoch));
    }

    /// Rehydrate external world dedup cache and committed state directly from an in-memory
    /// `SnapshotBundle` (zero SQL queries or JSON deserializations!).
    pub fn rehydrate_worst_case_from_bundle(&mut self, bundle: &crate::ledger::SnapshotBundle) {
        self.rehydrate_worst_case_slices(&bundle.obligations, &bundle.outbox, &bundle.events);
    }

    /// Rehydrate external world dedup cache and committed state from an instance's ledger & outbox
    /// assuming previously dispatched Unknown attempts committed externally (worst-case crash window!).
    pub fn rehydrate_worst_case_from_ledger(
        &mut self,
        ledger: &Ledger,
        instance_id: &str,
    ) -> Result<(), LedgerError> {
        let obls = ledger.list_obligations(instance_id)?;
        let outbox = ledger.list_outbox(instance_id)?;
        let events = ledger.list_events(instance_id)?;
        self.rehydrate_worst_case_slices(&obls, &outbox, &events);
        Ok(())
    }

    fn rehydrate_worst_case_slices(
        &mut self,
        obls: &[crate::ledger::ObligationRecord],
        outbox: &[crate::ledger::OutboxRow],
        events: &[crate::ledger::JournalEvent],
    ) {
        let mut recorded_entity_key_by_op: BTreeMap<String, String> = BTreeMap::new();
        for ev in events {
            if ev.event_type == JournalEventType::CancelRequested
                && let Some(k) = ev.payload.as_str()
            {
                self.cancelled_keys.insert(k.to_string());
            }
            if matches!(
                ev.event_type,
                JournalEventType::OperationRequested | JournalEventType::CompensationSpawned
            ) && let Some(op) = &ev.operation_id
            {
                let entity = ev
                    .payload
                    .get_field("order_id")
                    .and_then(Val::as_str)
                    .unwrap_or(&op.business_key)
                    .to_string();
                recorded_entity_key_by_op.insert(op.canonical_key(), entity);
            }
        }
        for ob in obls {
            let op_key = ob.operation_id.canonical_key();
            // Match `execute_external_write`'s exact entity key (`input.order_id` fallback `business_key`; closes P0!)
            let entity = recorded_entity_key_by_op
                .get(&op_key)
                .cloned()
                .unwrap_or_else(|| ob.operation_id.business_key.clone());
            if ob.external_status == crate::ledger::ExternalFactStatus::ConfirmedCommitted
                || ob.state.is_unsettled()
            {
                // Rehydrate both confirmed-committed AND unsettled in-flight obligations (worst-case crash window!)
                self.committed_counts
                    .entry((ob.effect_id.0.clone(), entity.clone()))
                    .or_insert(1);
                if let Some(ref dkey) = ob.dedup_key {
                    let exp = ob.dedup_expires_ms.unwrap_or(u64::MAX);
                    self.dedup_cache.insert(
                        (ob.effect_id.0.clone(), dkey.clone()),
                        (
                            exp,
                            Val::record([
                                ("status", Val::Str("ok".to_string())),
                                ("op", Val::Str(entity.clone())),
                                ("exec_num", Val::Int(1)),
                            ]),
                        ),
                    );
                }
            }
        }
        for row in outbox {
            if let Some(ref dkey) = row.dedup_key {
                let exp = row.dedup_expires_ms.unwrap_or(u64::MAX);
                self.dedup_cache
                    .entry((row.effect_id.0.clone(), dkey.clone()))
                    .or_insert((
                        exp,
                        Val::record([("status", Val::Str("ok".to_string()))]),
                    ));
            }
        }
    }

    /// Execute an external write against the true external world, honoring real dedup TTL expiration.
    pub fn execute_external_write(
        &mut self,
        contract: &EffectContract,
        op_id: &OperationId,
        attempt_id: &AttemptId,
        emitter_epoch: u64,
        input: &Val,
    ) -> ExternalCallResult {
        let entity_key = input
            .get_field("order_id")
            .and_then(Val::as_str)
            .unwrap_or(&op_id.business_key)
            .to_string();

        let dcount = self
            .delivery_counts
            .entry((contract.id.0.clone(), entity_key.clone()))
            .or_insert(0);
        *dcount += 1;
        let target = FaultTarget::new(contract.id.0.clone(), entity_key.clone(), *dcount);

        if let Some(&jump) = self.faults.clock_jump_before_delivery.get(&target) {
            self.faults.record_hit("clock_jump", &target);
            self.advance_clock(jump);
        }

        if self.faults.crash_before_send.contains(&target) {
            self.faults.record_hit("crash_before_send", &target);
            return ExternalCallResult::CrashedBeforeSend;
        }

        if self
            .faults
            .force_external_fail_keys
            .contains(&op_id.business_key)
        {
            self.faults.record_hit("force_external_fail", &target);
            return ExternalCallResult::Failed(Val::Str("EXTERNAL_DECLINED".to_string()));
        }

        let (dedup_key, ttl_ms) = match &contract.dedup {
            DedupGuarantee::IdempotentBy { key_field, ttl_ms } => {
                let key = input
                    .get_field(key_field)
                    .and_then(Val::as_str)
                    .map(str::to_string);
                (key, Some(*ttl_ms))
            }
            DedupGuarantee::Transactional { .. } => (Some(entity_key.clone()), None),
            DedupGuarantee::None => (None, None),
        };

        let mut deduplicated = false;
        let result_val = if let Some(ref dkey) = dedup_key {
            let cache_k = (contract.id.0.clone(), dkey.clone());
            if let Some((exp, cached)) = self.dedup_cache.get(&cache_k) {
                if self.now_ms <= *exp {
                    deduplicated = true;
                    cached.clone()
                } else {
                    // TTL expired! External service evicted old key and executes FRESHLY!
                    self.dedup_cache.remove(&cache_k);
                    self.apply_fresh_external_commit(
                        contract,
                        &entity_key,
                        dkey.clone(),
                        ttl_ms,
                    )
                }
            } else {
                self.apply_fresh_external_commit(contract, &entity_key, dkey.clone(), ttl_ms)
            }
        } else {
            let count_entry = self
                .committed_counts
                .entry((contract.id.0.clone(), entity_key.clone()))
                .or_insert(0);
            *count_entry += 1;
            Val::record([
                ("status", Val::Str("ok".to_string())),
                ("op", Val::Str(entity_key.clone())),
                ("exec_num", Val::Int(i64::from(*count_entry))),
            ])
        };

        self.next_seq += 1;
        self.external_log.push(ExternalActionLog {
            seq: self.next_seq,
            timestamp_ms: self.now_ms,
            effect_id: contract.id.clone(),
            entity_key: entity_key.clone(),
            dedup_key,
            attempt_id: attempt_id.clone(),
            emitter_epoch,
            payload: input.clone(),
            deduplicated,
        });

        if self.faults.drop_receipt_after_commit.contains(&target) {
            self.faults.record_hit("drop_receipt_after_commit", &target);
            self.undelivered_receipts.push(UndeliveredReceipt {
                attempt_id: attempt_id.clone(),
                op_id: op_id.clone(),
                emitter_epoch,
                committed: true,
                payload: result_val,
            });
            return ExternalCallResult::ReceiptLostAfterCommit;
        }

        ExternalCallResult::Committed(result_val)
    }

    fn apply_fresh_external_commit(
        &mut self,
        contract: &EffectContract,
        entity_key: &str,
        dedup_key: String,
        ttl_ms: Option<u64>,
    ) -> Val {
        let count_entry = self
            .committed_counts
            .entry((contract.id.0.clone(), entity_key.to_string()))
            .or_insert(0);
        *count_entry += 1;
        let res = Val::record([
            ("status", Val::Str("ok".to_string())),
            ("op", Val::Str(entity_key.to_string())),
            ("exec_num", Val::Int(i64::from(*count_entry))),
        ]);
        let exp = ttl_ms.map_or(u64::MAX, |t| self.now_ms.saturating_add(t));
        self.dedup_cache
            .insert((contract.id.0.clone(), dedup_key), (exp, res.clone()));
        res
    }

    pub fn query_item_committed(
        &self,
        query_effect: &EffectId,
        target_effect: &EffectId,
        key: &str,
    ) -> Option<bool> {
        if !self.queryable_effects.contains(query_effect) {
            return None;
        }
        let c = self
            .committed_counts
            .get(&(target_effect.0.clone(), key.to_string()))
            .copied()
            .unwrap_or(0);
        Some(c > 0)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExternalCallResult {
    CrashedBeforeSend,
    ReceiptLostAfterCommit,
    Committed(Val),
    Failed(Val),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct OracleViolation {
    pub code: String,
    pub detail: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct OracleReport {
    pub passed: bool,
    pub violations: Vec<OracleViolation>,
}

/// Property-specific Oracle: AtMostOnceCommit for a single effect.
pub fn check_at_most_once_oracle(world: &SimWorld, effect: &EffectId) -> OracleReport {
    let mut violations = Vec::new();
    for ((eff, key), &count) in &world.committed_counts {
        if eff == &effect.0 && count > 1 {
            violations.push(OracleViolation {
                code: "DUPLICATE_COMMIT".to_string(),
                detail: format!("effect `{eff}` key `{key}` committed {count} times externally"),
            });
        }
    }
    OracleReport {
        passed: violations.is_empty(),
        violations,
    }
}

/// Property-specific Oracle: NoUnsettledChargeAfterCancel (missed refund + spurious refund).
pub fn check_cancel_refund_oracle(
    world: &SimWorld,
    charge_effect: &EffectId,
    refund_effect: &EffectId,
) -> OracleReport {
    let mut violations = Vec::new();
    for key in &world.cancelled_keys {
        let charged = world
            .committed_counts
            .get(&(charge_effect.0.clone(), key.clone()))
            .copied()
            .unwrap_or(0);
        let refunded = world
            .committed_counts
            .get(&(refund_effect.0.clone(), key.clone()))
            .copied()
            .unwrap_or(0);
        if charged > 0 && refunded == 0 {
            violations.push(OracleViolation {
                code: "MISSED_REFUND".to_string(),
                detail: format!(
                    "cancelled key `{key}` had {charged} external charge(s) but 0 refunds"
                ),
            });
        }
    }
    // Also detect spurious refunds on ANY key (cancelled or uncancelled) with 0 charges!
    for ((eff, key), &refunded) in &world.committed_counts {
        if eff == &refund_effect.0 && refunded > 0 {
            let charged = world
                .committed_counts
                .get(&(charge_effect.0.clone(), key.clone()))
                .copied()
                .unwrap_or(0);
            if charged == 0 {
                violations.push(OracleViolation {
                    code: "SPURIOUS_REFUND".to_string(),
                    detail: format!(
                        "key `{key}` was never charged externally yet refunded {refunded} time(s)"
                    ),
                });
            }
        }
    }
    OracleReport {
        passed: violations.is_empty(),
        violations,
    }
}

/// Property-specific Oracle: RefundAtMostOncePerCharge (purely checks duplicate refunds!).
pub fn check_duplicate_refund_oracle(world: &SimWorld, refund_effect: &EffectId) -> OracleReport {
    let mut violations = Vec::new();
    for ((eff, key), &count) in &world.committed_counts {
        if eff == &refund_effect.0 && count > 1 {
            violations.push(OracleViolation {
                code: "DUPLICATE_REFUND".to_string(),
                detail: format!("refund `{key}` committed {count} times externally"),
            });
        }
    }
    OracleReport {
        passed: violations.is_empty(),
        violations,
    }
}

/// Property-specific Oracle: Real Fencing Monitor (fixes P0-11!).
/// Flags any external action initiated AFTER an upgrade fencing barrier with a stale epoch!
pub fn check_fencing_oracle(world: &SimWorld) -> OracleReport {
    let mut violations = Vec::new();
    for &(barrier_seq, min_valid_epoch) in &world.fencing_barriers {
        for entry in &world.external_log {
            if entry.seq > barrier_seq && entry.emitter_epoch < min_valid_epoch {
                violations.push(OracleViolation {
                    code: "ZOMBIE_ACTION_AFTER_FENCING".to_string(),
                    detail: format!(
                        "external action seq={} effect=`{}` key=`{}` executed with stale epoch {} after barrier seq={} (min_epoch={})",
                        entry.seq,
                        entry.effect_id.0,
                        entry.entity_key,
                        entry.emitter_epoch,
                        barrier_seq,
                        min_valid_epoch
                    ),
                });
            }
        }
    }
    OracleReport {
        passed: violations.is_empty(),
        violations,
    }
}

/// Combined Independent Business Oracle aggregating all ground-truth checks.
pub fn check_independent_oracle(
    world: &SimWorld,
    charge_effect: &EffectId,
    refund_effect: &EffectId,
) -> OracleReport {
    let mut violations = Vec::new();
    violations.extend(check_at_most_once_oracle(world, charge_effect).violations);
    violations.extend(check_duplicate_refund_oracle(world, refund_effect).violations);
    violations.extend(check_cancel_refund_oracle(world, charge_effect, refund_effect).violations);
    violations.extend(check_fencing_oracle(world).violations);
    OracleReport {
        passed: violations.is_empty(),
        violations,
    }
}

/// Live / DST Simulation Handler bridging `Machine`, `Ledger`, and `SimWorld`.
pub struct SimHandler<'a> {
    pub instance_id: String,
    pub epoch: u64,
    pub ledger: &'a mut Ledger,
    pub world: &'a mut SimWorld,
    pub retry_unknown_on_restart: bool,
    pub race_left_wins: bool,
    pub queries_issued: usize,
    /// Tracks `(query_effect, target_effect, business_key)` for SUCCESSFUL (`ResultOk`) reconcile queries only!
    pub reconcile_queries_for: BTreeSet<(EffectId, EffectId, String)>,
}

impl<'a> SimHandler<'a> {
    pub fn new(
        instance_id: impl Into<String>,
        epoch: u64,
        ledger: &'a mut Ledger,
        world: &'a mut SimWorld,
    ) -> Self {
        Self {
            instance_id: instance_id.into(),
            epoch,
            ledger,
            world,
            retry_unknown_on_restart: false,
            race_left_wins: true,
            queries_issued: 0,
            reconcile_queries_for: BTreeSet::new(),
        }
    }
}

impl<'a> InteractionHandler for SimHandler<'a> {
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
        let op_key = op_id.canonical_key();
        let mut is_retry = false;

        // O(log N) indexed point lookups instead of scanning entire journal + obligations on every Perform!
        if let Some((et, payload, event_digest)) = self
            .ledger
            .get_recorded_outcome_for_op(&self.instance_id, op_id)?
        {
            let attempted_digest = input.canonical_digest();
            if contract.kind == EffectKind::ReadOnly {
                // Fail-closed read-only input-digest check (closes P0-07!):
                // A recorded ReadOnly result MUST NEVER be replayed for a different input or missing digest!
                match event_digest {
                    Some(rec_digest) => {
                        if rec_digest != attempted_digest {
                            return Err(MachineError::ReplayInputDivergence {
                                op_key,
                                recorded_digest: rec_digest,
                                attempted_digest,
                            });
                        }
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
                    // Conflict requires explicit reconciliation; never treat as committed!
                    return Ok(Val::Outcome(OutcomeVal::Unknown(Box::new(op_id.clone()))));
                }
                (EffectKind::ExternalWrite, JournalEventType::ReceiptCommitted) => {
                    return Ok(Val::Outcome(OutcomeVal::Committed(Box::new(payload))));
                }
                (EffectKind::ExternalWrite, JournalEventType::ReceiptFailed) => {
                    return Ok(Val::Outcome(OutcomeVal::Failed(Box::new(payload))));
                }
                (EffectKind::ExternalWrite, JournalEventType::MarkedUnknown) => {
                    if !self.retry_unknown_on_restart {
                        return Ok(Val::Outcome(OutcomeVal::Unknown(Box::new(op_id.clone()))));
                    }
                    is_retry = true;
                }
                _ => return Ok(payload),
            }
        }

        if contract.kind == EffectKind::ReadOnly {
            self.queries_issued += 1;
            let target_eff = input
                .get_field("target_effect")
                .and_then(Val::as_str)
                .map(|s| EffectId(s.to_string()))
                .unwrap_or_else(|| EffectId("billing.charge".to_string()));
            let key = input
                .get_field("key")
                .and_then(Val::as_str)
                .unwrap_or(&op_id.business_key);
            let res = match self
                .world
                .query_item_committed(&contract.id, &target_eff, key)
            {
                Some(b) => {
                    self.reconcile_queries_for
                        .insert((contract.id.clone(), target_eff.clone(), key.to_string()));
                    Val::ResultOk(Box::new(Val::Bool(b)))
                }
                None => Val::ResultErr(Box::new(Val::Str("QUERY_RETIRED".to_string()))),
            };
            let input_digest = input.canonical_digest();
            self.ledger.record_readonly_result(
                &self.instance_id,
                self.epoch,
                op_id,
                &contract.id,
                &input_digest,
                &res,
                self.world.now_ms,
            )?;
            return Ok(res);
        }

        // External write: persist intent or authorized retry BEFORE dispatching externally!
        let (dedup_key, dedup_exp) = match &contract.dedup {
            DedupGuarantee::IdempotentBy { key_field, ttl_ms } => (
                input
                    .get_field(key_field)
                    .and_then(Val::as_str)
                    .map(str::to_string),
                Some(self.world.now_ms.saturating_add(*ttl_ms).min(MAX_SIM_CLOCK_MS)),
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
                self.world.now_ms,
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
                self.world.now_ms,
            ) {
                Ok(v) => v,
                Err(LedgerError::AlreadyExists(_)) if self.retry_unknown_on_restart => self
                    .ledger
                    .record_retry_attempt(
                        &self.instance_id,
                        self.epoch,
                        op_id,
                        input,
                        dedup_key.as_deref(),
                        self.world.now_ms,
                    )?,
                Err(e) => return Err(e.into()),
            }
        };

        match self
            .world
            .execute_external_write(contract, op_id, &attempt_id, self.epoch, input)
        {
            ExternalCallResult::CrashedBeforeSend | ExternalCallResult::ReceiptLostAfterCommit => {
                self.ledger.transition_obligation(
                    &self.instance_id,
                    self.epoch,
                    op_id,
                    ObligationState::Unknown,
                    &Val::Str("CRASH_OR_RECEIPT_LOST".to_string()),
                    self.world.now_ms,
                )?;
                Ok(Val::Outcome(OutcomeVal::Unknown(Box::new(op_id.clone()))))
            }
            ExternalCallResult::Committed(val) => {
                self.ledger.ingest_attempt_receipt(
                    &self.instance_id,
                    &attempt_id,
                    self.epoch,
                    true,
                    &val,
                    self.world.now_ms,
                )?;
                Ok(Val::Outcome(OutcomeVal::Committed(Box::new(val))))
            }
            ExternalCallResult::Failed(err) => {
                self.ledger.ingest_attempt_receipt(
                    &self.instance_id,
                    &attempt_id,
                    self.epoch,
                    false,
                    &err,
                    self.world.now_ms,
                )?;
                Ok(Val::Outcome(OutcomeVal::Failed(Box::new(err))))
            }
        }
    }

    fn on_race_start(
        &mut self,
        site_id: &SiteId,
        _left: &CoreExpr,
        _right: &CoreExpr,
    ) -> Result<RaceResolution, MachineError> {
        self.ledger.record_race_started(
            &self.instance_id,
            self.epoch,
            &site_id.0,
            self.race_left_wins,
            true,
            self.world.now_ms,
        )?;
        Ok(RaceResolution {
            winner_is_left: self.race_left_wins,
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
        // Keep ONLY those loser ops whose ledger obligations remain unsettled!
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
            self.world.now_ms,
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
        let ledger_op = match action {
            ObligationAction::Settle => LedgerObligationOp::Settle,
            ObligationAction::Escalate { queue, .. } => LedgerObligationOp::Escalate {
                queue: queue.clone(),
                reason: evaluated_payload.unwrap_or(Val::Unit),
            },
            ObligationAction::Reconcile { query_effect } => {
                self.queries_issued += 1;
                let target_eff = EffectId(target_ref.namespace.clone());
                // O(log N) indexed point lookup for `input.order_id` — propagate DB/decode errors with `?` (closes P1-09!)
                let query_entity_key = self
                    .ledger
                    .get_recorded_entity_key_for_op(&self.instance_id, target_ref)?
                    .unwrap_or_else(|| target_ref.business_key.clone());
                let res = self.world.query_item_committed(
                    query_effect,
                    &target_eff,
                    &query_entity_key,
                );
                let query_result = match res {
                    Some(true) => {
                        self.reconcile_queries_for.insert((
                            query_effect.clone(),
                            target_eff.clone(),
                            target_ref.business_key.clone(),
                        ));
                        Val::ResultOk(Box::new(Val::Bool(true)))
                    }
                    Some(false) => {
                        self.reconcile_queries_for.insert((
                            query_effect.clone(),
                            target_eff.clone(),
                            target_ref.business_key.clone(),
                        ));
                        Val::ResultOk(Box::new(Val::Bool(false)))
                    }
                    None => Val::ResultErr(Box::new(Val::Str("QUERY_UNAVAILABLE".to_string()))),
                };
                LedgerObligationOp::Reconcile {
                    query_effect: query_effect.clone(),
                    query_result,
                    evidence_committed: res,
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
                // Populate real declared contract version & dedup metadata from `comp_contract` (closes P1-07!)
                let (comp_contract_ver, dedup_key, dedup_expires_ms) = match comp_contract {
                    Some(c) => {
                        let (dk, de) = match &c.dedup {
                            DedupGuarantee::IdempotentBy { key_field, ttl_ms } => (
                                payload
                                    .get_field(key_field)
                                    .and_then(Val::as_str)
                                    .map(str::to_string),
                                Some(self.world.now_ms.saturating_add(*ttl_ms).min(MAX_SIM_CLOCK_MS)),
                            ),
                            DedupGuarantee::Transactional { .. } => (Some(comp_key), None),
                            DedupGuarantee::None => (None, None),
                        };
                        (c.version, dk, de)
                    }
                    None => (1, None, None),
                };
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
            self.world.now_ms,
        )?;
        Ok(out)
    }
}

/// Test helper: stale-epoch worker attempts a brand-new external write.
pub fn attempt_zombie_new_action(
    ledger: &mut Ledger,
    instance_id: &str,
    stale_epoch: u64,
    op_id: &OperationId,
    effect_id: &EffectId,
    input: &Val,
    now_ms: u64,
) -> Result<(u64, AttemptId), LedgerError> {
    ledger.record_initial_intent(
        instance_id,
        stale_epoch,
        op_id,
        effect_id,
        1,
        None,
        input,
        None,
        None,
        now_ms,
    )
}
