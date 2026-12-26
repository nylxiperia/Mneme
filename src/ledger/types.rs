//! Core persistent ledger domain types, rows, tickets, batch commands, and errors.

use crate::ir::{ArtifactId, AttemptId, EffectId, FrozenVow, OperationId, Val};
use schemars::JsonSchema;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
pub enum ObligationState {
    Requested,
    InFlight,
    CommittedUnconsumed,
    Failed,
    Unknown,
    Reconciling,
    Compensating { child_op_key: String },
    Escalated { queue: String },
    Settled,
}

impl ObligationState {
    pub fn is_unsettled(&self) -> bool {
        !matches!(self, ObligationState::Settled | ObligationState::Failed)
    }

    pub fn canonical_tag(&self) -> String {
        match self {
            ObligationState::Requested => "Requested".to_string(),
            ObligationState::InFlight => "InFlight".to_string(),
            ObligationState::CommittedUnconsumed => "CommittedUnconsumed".to_string(),
            ObligationState::Failed => "Failed".to_string(),
            ObligationState::Unknown => "Unknown".to_string(),
            ObligationState::Reconciling => "Reconciling".to_string(),
            ObligationState::Compensating { child_op_key } => {
                format!("Compensating:{child_op_key}")
            }
            ObligationState::Escalated { queue } => format!("Escalated:{queue}"),
            ObligationState::Settled => "Settled".to_string(),
        }
    }
}

/// Ground-truth external commit observation separated from disposition state (fixes P0-07).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
pub enum ExternalFactStatus {
    None,
    ConfirmedCommitted,
    ConfirmedFailed,
    Conflict,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ObligationRecord {
    pub instance_id: String,
    pub operation_id: OperationId,
    pub effect_id: EffectId,
    pub contract_ver: u32,
    pub parent_op_key: Option<String>,
    pub state: ObligationState,
    pub external_status: ExternalFactStatus,
    pub input_digest: String,
    pub dedup_key: Option<String>,
    pub dedup_expires_ms: Option<u64>,
    pub last_attempt_id: Option<AttemptId>,
    pub created_ms: u64,
    pub updated_seq: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum JournalEventType {
    WorkflowStarted,
    OperationRequested,
    CompensationSpawned,
    RetryAuthorized,
    ReceiptCommitted,
    ReceiptFailed,
    ReceiptConflict,
    MarkedUnknown,
    CancelRequested,
    ObligationTransition,
    ReadOnlyRecorded,
    AggregateObservation,
    PreFetchedEvidence,
    RaceStarted,
    RaceResolved,
    ObligationOpRecorded,
    StreamChunkCommitted,
    ApprovalResolved,
    ApprovalExpired,
    UpgradeApplied,
    WorkflowFinished,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ApprovalRow {
    pub correlation_id: String,
    pub instance_id: String,
    pub op_key: String,
    pub status: String, // PENDING | RESOLVED | EXPIRED
    pub expires_ms: u64,
    pub decision_payload: Option<Val>,
    pub resolved_at_ms: Option<u64>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StreamRow {
    pub instance_id: String,
    pub correlation_id: String,
    pub stream_id: String,
    pub last_chunk_seq: Option<u64>,
    pub finalized: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ApprovalResolveOutcome {
    Resolved,
    DuplicateIgnored,
    AlreadyExpired,
}

/// Narrowed public external fact types (prevents callers from forging receipt/upgrade events).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum PublicFactKind {
    CancelRequested,
    AggregateObservation,
    PreFetchedEvidence,
}

impl From<PublicFactKind> for JournalEventType {
    fn from(k: PublicFactKind) -> Self {
        match k {
            PublicFactKind::CancelRequested => JournalEventType::CancelRequested,
            PublicFactKind::AggregateObservation => JournalEventType::AggregateObservation,
            PublicFactKind::PreFetchedEvidence => JournalEventType::PreFetchedEvidence,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct JournalEvent {
    pub instance_id: String,
    pub seq: u64,
    pub attempt_id: Option<AttemptId>,
    pub operation_id: Option<OperationId>,
    pub effect_id: Option<EffectId>,
    pub event_type: JournalEventType,
    pub input_digest: Option<String>,
    pub payload: Val,
    pub emitter_epoch: u64,
    pub timestamp_ms: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct OutboxRow {
    pub attempt_id: AttemptId,
    pub instance_id: String,
    pub op_key: String,
    pub effect_id: EffectId,
    pub fencing_epoch: u64,
    pub dedup_key: Option<String>,
    pub dedup_expires_ms: Option<u64>,
    pub payload: Val,
    pub status: String,
    pub receipt_kind: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct InstanceRow {
    pub instance_id: String,
    pub artifact_id: ArtifactId,
    pub artifact_content_hash: String,
    pub fencing_epoch: u64,
    pub journal_seq: u64,
    pub next_attempt_seq: u64,
    pub obligation_state_hash: String,
    pub cumulative_vow_json: String,
    pub cumulative_vow_hash: String,
    pub status: String,
}

/// Immutable bundle captured atomically in a single SQLite read transaction.
#[derive(Debug, Clone)]
pub struct SnapshotBundle {
    pub snapshot: VerificationSnapshot,
    pub instance: InstanceRow,
    pub events: Vec<JournalEvent>,
    pub obligations: Vec<ObligationRecord>,
    pub outbox: Vec<OutboxRow>,
    pub approvals: Vec<ApprovalRow>,
    pub streams: Vec<StreamRow>,
}

/// Immutable snapshot captured atomically inside a single SQLite read transaction during `verify`.
/// Binds `ledger_id`, `artifact_content_hash`, and persisted `cumulative_vow_hash` (closes P0-1!).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
pub struct VerificationSnapshot {
    pub ledger_id: String,
    pub instance_id: String,
    pub artifact_id: ArtifactId,
    pub artifact_content_hash: String,
    pub fencing_epoch: u64,
    pub journal_seq: u64,
    pub obligation_state_hash: String,
    pub cumulative_vow_hash: String,
}

/// Crate-sealed, unforgeable takeover authorization capability minted ONLY by `verify_takeover`
/// when the rollout decision is `RolloutDecision::Upgrade` (closes P0-1 completely!).
/// Bound strictly to source `ledger_id`, target `artifact_id`, target `Program::content_hash()`,
/// and merged `cumulative_vow`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TakeoverTicket {
    pub(super) ledger_id: String,
    pub(super) snapshot: VerificationSnapshot,
    pub(super) target_artifact: ArtifactId,
    pub(super) target_artifact_content_hash: String,
    pub(super) new_cumulative_vow_json: String,
    pub(super) new_cumulative_vow_hash: String,
}

impl TakeoverTicket {
    pub(crate) fn mint(
        snapshot: VerificationSnapshot,
        target_artifact: ArtifactId,
        target_artifact_content_hash: String,
        new_cumulative_vow: &FrozenVow,
    ) -> Result<Self, LedgerError> {
        let new_cumulative_vow_json = serde_json::to_string(new_cumulative_vow)?;
        let new_cumulative_vow_hash = new_cumulative_vow.content_hash();
        let ledger_id = snapshot.ledger_id.clone();
        Ok(Self {
            ledger_id,
            snapshot,
            target_artifact,
            target_artifact_content_hash,
            new_cumulative_vow_json,
            new_cumulative_vow_hash,
        })
    }

    pub fn ledger_id(&self) -> &str {
        &self.ledger_id
    }

    pub fn snapshot(&self) -> &VerificationSnapshot {
        &self.snapshot
    }

    pub fn target_artifact(&self) -> &ArtifactId {
        &self.target_artifact
    }

    pub fn target_artifact_content_hash(&self) -> &str {
        &self.target_artifact_content_hash
    }

    pub fn new_cumulative_vow_hash(&self) -> &str {
        &self.new_cumulative_vow_hash
    }
}

/// Atomic ledger-level ObligationOp command executed in ONE SQLite transaction (fixes P0-2!).
#[derive(Debug, Clone)]
pub enum LedgerObligationOp {
    Settle,
    Escalate {
        queue: String,
        reason: Val,
    },
    Reconcile {
        query_effect: EffectId,
        query_result: Val,
        evidence_committed: Option<bool>,
    },
    Compensate {
        child_op_id: OperationId,
        comp_effect_id: EffectId,
        comp_contract_ver: u32,
        comp_input: Val,
        dedup_key: Option<String>,
        dedup_expires_ms: Option<u64>,
    },
}

/// Batch write command executed inside a Single-Writer Group Commit transaction
/// with per-command `SAVEPOINT` error isolation (M3 PoC-2).
#[derive(Debug, Clone)]
pub enum BatchWriteCmd {
    InitialIntent {
        instance_id: String,
        emitter_epoch: u64,
        op_id: OperationId,
        effect_id: EffectId,
        contract_ver: u32,
        parent_op_key: Option<String>,
        input: Val,
        dedup_key: Option<String>,
        dedup_expires_ms: Option<u64>,
        timestamp_ms: u64,
    },
    IngestReceipt {
        instance_id: String,
        attempt_id: AttemptId,
        emitter_epoch: u64,
        committed: bool,
        payload: Val,
        timestamp_ms: u64,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BatchWriteResult {
    IntentRecorded { seq: u64, attempt_id: AttemptId },
    ReceiptIngested(ReceiptOutcome),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum CasOutcome {
    Upgraded {
        new_epoch: u64,
        upgrade_seq: u64,
    },
    Conflict {
        actual_artifact: ArtifactId,
        actual_seq: u64,
        actual_obl_hash: String,
        actual_epoch: u64,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReceiptOutcome {
    Applied,
    DuplicateIgnored,
    ConflictEscalatedToReconciling,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LedgerError {
    Sql(String),
    Serialization(String),
    NotFound(String),
    AlreadyExists(String),
    /// Epoch mismatch: emitter_epoch != current_epoch (rejects BOTH stale AND future epochs!).
    FencingRejected {
        emitter_epoch: u64,
        current_epoch: u64,
    },
    InputDigestMismatch {
        op_key: String,
        recorded_digest: String,
        attempted_digest: String,
    },
    UnknownAttempt(String),
    InvalidTransition(String),
    IntegerOverflow(String),
    SnapshotConflict(String),
}

impl std::fmt::Display for LedgerError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            LedgerError::Sql(m) => write!(f, "SQL error: {m}"),
            LedgerError::Serialization(m) => write!(f, "serialization error: {m}"),
            LedgerError::NotFound(m) => write!(f, "not found: {m}"),
            LedgerError::AlreadyExists(m) => write!(f, "already exists: {m}"),
            LedgerError::FencingRejected {
                emitter_epoch,
                current_epoch,
            } => write!(
                f,
                "fencing rejected: emitter epoch {emitter_epoch} != current epoch {current_epoch}"
            ),
            LedgerError::InputDigestMismatch {
                op_key,
                recorded_digest,
                attempted_digest,
            } => write!(
                f,
                "input digest mismatch on `{op_key}`: recorded={recorded_digest}, attempted={attempted_digest}"
            ),
            LedgerError::UnknownAttempt(id) => write!(f, "unknown attempt `{id}`"),
            LedgerError::InvalidTransition(m) => write!(f, "invalid transition: {m}"),
            LedgerError::IntegerOverflow(m) => write!(f, "integer overflow: {m}"),
            LedgerError::SnapshotConflict(m) => write!(f, "snapshot conflict: {m}"),
        }
    }
}

impl std::error::Error for LedgerError {}

pub(crate) fn checked_sql_i64(field: &str, v: u64) -> Result<i64, LedgerError> {
    i64::try_from(v).map_err(|_| {
        LedgerError::IntegerOverflow(format!(
            "SQLITE_I64_OVERFLOW: `{field}` value {v} exceeds i64::MAX ({})",
            i64::MAX
        ))
    })
}

/// Canonical normalized pre-fetched epistemic fact shared by write validation,
/// reconciliation scanning, and L4 epistemic reduction (closes P1-02!).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct PrefetchedFact {
    pub effect_id: EffectId,
    pub item_key: String,
    pub committed: bool,
}

/// Parse and validate a `PreFetchedEvidence` record using one canonical identity rule:
/// - `effect_id` and `op_id.namespace` must agree if both are present; at least one must exist.
/// - `payload.item_key` and `op_id.business_key` must agree if both are present; at least one must exist.
/// - `payload.committed` must be a boolean.
pub(crate) fn extract_prefetched_fact(
    op_id: Option<&OperationId>,
    effect_id: Option<&EffectId>,
    payload: &Val,
) -> Option<PrefetchedFact> {
    let resolved_effect = match (effect_id, op_id) {
        (Some(e), Some(op)) if e.0 != op.namespace => return None,
        (Some(e), _) => e.clone(),
        (None, Some(op)) => EffectId(op.namespace.clone()),
        (None, None) => return None,
    };
    let payload_item = payload.get_field("item_key").and_then(Val::as_str);
    let resolved_item = match (payload_item, op_id) {
        (Some(k), Some(op)) if k != op.business_key => return None,
        (Some(k), _) => k.to_string(),
        (None, Some(op)) => op.business_key.clone(),
        (None, None) => return None,
    };
    let committed = payload.get_field("committed").and_then(Val::as_bool)?;
    Some(PrefetchedFact {
        effect_id: resolved_effect,
        item_key: resolved_item,
        committed,
    })
}

impl From<rusqlite::Error> for LedgerError {
    fn from(e: rusqlite::Error) -> Self {
        let is_busy = matches!(
            e,
            rusqlite::Error::SqliteFailure(
                rusqlite::ffi::Error {
                    code: rusqlite::ErrorCode::DatabaseBusy
                        | rusqlite::ErrorCode::DatabaseLocked,
                    ..
                },
                _
            )
        );
        let msg = e.to_string();
        if is_busy || msg.contains("SQLITE_BUSY") || msg.contains("database is locked") {
            LedgerError::SnapshotConflict(msg)
        } else {
            LedgerError::Sql(msg)
        }
    }
}

impl From<serde_json::Error> for LedgerError {
    fn from(e: serde_json::Error) -> Self {
        LedgerError::Serialization(e.to_string())
    }
}
