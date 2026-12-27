//! Domain-agnostic durable types for `mneme-ledger`.

use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::fmt;

/// Logical owner/principal (software version artifact OR agent authority role).
#[derive(Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug, Serialize, Deserialize)]
pub struct PrincipalId(pub String);

/// Stable business operation identity: `(instance_id, namespace, business_key)`.
/// Injective JSON-tuple encoding prevents delimiter collision.
#[derive(Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug, Serialize, Deserialize)]
pub struct OperationId {
    pub instance_id: String,
    pub namespace: String,
    pub business_key: String,
}

impl OperationId {
    pub fn new(
        instance_id: impl Into<String>,
        namespace: impl Into<String>,
        business_key: impl Into<String>,
    ) -> Self {
        Self {
            instance_id: instance_id.into(),
            namespace: namespace.into(),
            business_key: business_key.into(),
        }
    }

    pub fn canonical_key(&self) -> String {
        serde_json::to_string(&(&self.instance_id, &self.namespace, &self.business_key))
            .unwrap_or_else(|_| {
                format!(
                    "{}:{}:{}:{}:{}:{}",
                    self.instance_id.len(),
                    self.instance_id,
                    self.namespace.len(),
                    self.namespace,
                    self.business_key.len(),
                    self.business_key
                )
            })
    }
}

/// Unique identifier for a single external delivery attempt.
#[derive(Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug, Serialize, Deserialize)]
pub struct AttemptId(pub String);

#[derive(Clone, Eq, PartialEq, Debug, Serialize, Deserialize)]
pub enum ObligationState {
    Requested,
    InFlight,
    CommittedUnconsumed,
    Failed,
    Unknown,
    Reconciling,
    Escalated { queue: String },
    Settled,
}

impl ObligationState {
    pub fn is_unsettled(&self) -> bool {
        !matches!(self, ObligationState::Settled | ObligationState::Failed)
    }
}

/// Ground-truth external commit observation separated from disposition state.
#[derive(Clone, Eq, PartialEq, Debug, Serialize, Deserialize)]
pub enum ExternalFactStatus {
    None,
    ConfirmedCommitted,
    ConfirmedFailed,
    Conflict,
}

#[derive(Clone, Eq, PartialEq, Debug, Serialize, Deserialize)]
pub struct ObligationRecord {
    pub instance_id: String,
    pub operation_id: OperationId,
    pub state: ObligationState,
    pub external_status: ExternalFactStatus,
    pub input_digest: String,
    pub dedup_key: Option<String>,
    pub dedup_expires_ms: Option<u64>,
    pub last_attempt_id: Option<AttemptId>,
    pub created_ms: u64,
    pub updated_seq: u64,
}

/// Finality classification attached to an `(attribute, observed_value)` evidence record.
#[derive(Copy, Clone, Eq, PartialEq, Debug, Serialize, Deserialize)]
pub enum EvidenceFinality {
    /// Permanent terminal fact (never expires).
    Terminal,
    /// Valid while `now_ms <= valid_until_ms`; after expiry, evolves via `expiry_targets`
    /// while preserving `durable_exclusions` (resolves M8.5 D2!).
    SnapshotLeased,
    /// Non-final observation (e.g., in-flight `NotApplied`); NEVER collapses active belief!
    NonFinalDriftable,
}

/// Dual-layer typed evidence record separating:
/// - **Durable reachability constraints** (`durable_exclusions`, survive lease expiry!)
/// - **Leased / transient snapshot** (`value`, `valid_until_ms`, `expiry_targets`, `finality`)
#[derive(Clone, Eq, PartialEq, Debug, Serialize, Deserialize)]
pub struct EvidenceRecord {
    pub subject: String,
    pub attribute: String,
    pub value: String,
    pub source: String,
    pub observed_at_ms: u64,
    pub valid_until_ms: Option<u64>,
    pub finality: EvidenceFinality,
    /// States permanently ruled out by historical reachability (preserved even after lease expiry!).
    pub durable_exclusions: Vec<String>,
    /// Directed set of reachable values once a `SnapshotLeased` record expires (`now_ms > valid_until_ms`).
    pub expiry_targets: Vec<String>,
}

/// Single canonical projection of stored evidence at timestamp `now_ms`.
#[derive(Clone, Eq, PartialEq, Debug, Serialize, Deserialize)]
pub enum ProjectedEvidence {
    /// Fresh & final observation: active belief collapses cleanly to `value`.
    Collapsed {
        value: String,
        durable_exclusions: Vec<String>,
    },
    /// Lease expired (`now_ms > valid_until_ms`): snapshot expanded to directed `possible_values`,
    /// while `durable_exclusions` are faithfully preserved (supports M8.5 D2!).
    Drifted {
        possible_values: Vec<String>,
        durable_exclusions: Vec<String>,
    },
    /// Non-final observation (`NonFinalDriftable`): MUST NOT collapse belief.
    Unfinalized {
        observed_value: String,
        durable_exclusions: Vec<String>,
    },
}

impl EvidenceRecord {
    /// Canonical single-source projection at `now_ms` (closed-interval `now_ms <= valid_until_ms`).
    pub fn project_at(&self, now_ms: u64) -> ProjectedEvidence {
        match self.finality {
            EvidenceFinality::Terminal => ProjectedEvidence::Collapsed {
                value: self.value.clone(),
                durable_exclusions: self.durable_exclusions.clone(),
            },
            EvidenceFinality::SnapshotLeased => match self.valid_until_ms {
                Some(until) if now_ms <= until => ProjectedEvidence::Collapsed {
                    value: self.value.clone(),
                    durable_exclusions: self.durable_exclusions.clone(),
                },
                _ => {
                    let possible_values: Vec<String> = self
                        .expiry_targets
                        .iter()
                        .filter(|v| !self.durable_exclusions.contains(v))
                        .cloned()
                        .collect();
                    ProjectedEvidence::Drifted {
                        possible_values,
                        durable_exclusions: self.durable_exclusions.clone(),
                    }
                }
            },
            EvidenceFinality::NonFinalDriftable => ProjectedEvidence::Unfinalized {
                observed_value: self.value.clone(),
                durable_exclusions: self.durable_exclusions.clone(),
            },
        }
    }
}

#[derive(Clone, Eq, PartialEq, Debug, Serialize, Deserialize)]
pub enum JournalEventType {
    InstanceCreated,
    OperationRequested,
    OutboxClaimed,
    ReceiptCommitted,
    ReceiptFailed,
    ReceiptConflict,
    MarkedUnknown,
    ObligationTransition,
    EvidenceRecorded,
    ResourceBorrowed,
    ResourceReleased,
    HandoffApplied,
}

#[derive(Clone, Eq, PartialEq, Debug, Serialize, Deserialize)]
pub struct JournalEvent {
    pub instance_id: String,
    pub seq: u64,
    pub attempt_id: Option<AttemptId>,
    pub op_key: Option<String>,
    pub event_type: JournalEventType,
    pub payload: Value,
    pub emitter_epoch: u64,
    pub timestamp_ms: u64,
}

#[derive(Clone, Eq, PartialEq, Debug, Serialize, Deserialize)]
pub struct InstanceRow {
    pub instance_id: String,
    pub principal_id: PrincipalId,
    pub fencing_epoch: u64,
    pub journal_seq: u64,
    pub next_attempt_seq: u64,
    pub obligation_state_hash: String,
    pub evidence_state_hash: String,
    pub status: String,
}

/// Atomic consistent snapshot for domain-agnostic Fencing Handoff CAS.
#[derive(Clone, Eq, PartialEq, Debug, Serialize, Deserialize)]
pub struct HandoffSnapshot {
    pub ledger_id: String,
    pub instance_id: String,
    pub principal_id: PrincipalId,
    pub fencing_epoch: u64,
    pub journal_seq: u64,
    pub obligation_state_hash: String,
    pub evidence_state_hash: String,
}

/// Domain-agnostic handoff authorization record binding snapshot, target principal,
/// transferred evidence projection hash, and explicit external assumptions.
#[derive(Clone, Eq, PartialEq, Debug, Serialize, Deserialize)]
pub struct HandoffTicket {
    pub snapshot: HandoffSnapshot,
    pub to_principal: PrincipalId,
    pub evidence_projection_hash: String,
    pub assumptions: Vec<String>,
}

#[derive(Clone, Eq, PartialEq, Debug, Serialize, Deserialize)]
pub enum CasOutcome {
    HandedOff {
        new_epoch: u64,
        handoff_seq: u64,
    },
    Conflict {
        actual_principal: PrincipalId,
        actual_epoch: u64,
        actual_seq: u64,
        actual_obligation_hash: String,
        actual_evidence_hash: String,
    },
}

#[derive(Clone, Eq, PartialEq, Debug)]
pub enum ReceiptOutcome {
    Applied,
    DuplicateIgnored,
    ConflictEscalated,
}

/// Persistent Tier-1 exclusive borrowing lease row.
#[derive(Clone, Eq, PartialEq, Debug, Serialize, Deserialize)]
pub struct ResourceLease {
    pub resource_key: String,
    pub instance_id: String,
    pub owner_epoch: u64,
    pub held_for_op_key: Option<String>,
    pub acquired_ms: u64,
}

#[derive(Clone, Eq, PartialEq, Debug)]
pub enum BorrowOutcome {
    Acquired { leased_keys: Vec<String> },
    Contended {
        resource_key: String,
        held_by_instance: String,
        held_by_epoch: u64,
    },
}

#[derive(Clone, Eq, PartialEq, Debug)]
pub enum LedgerError {
    Sql(String),
    Serialization(String),
    NotFound(String),
    AlreadyExists(String),
    FencingRejected { emitter_epoch: u64, current_epoch: u64 },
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

impl fmt::Display for LedgerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for LedgerError {}

impl From<rusqlite::Error> for LedgerError {
    fn from(e: rusqlite::Error) -> Self {
        let msg = e.to_string();
        if msg.contains("SQLITE_BUSY") || msg.contains("database is locked") {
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

pub(crate) fn checked_i64(field: &str, v: u64) -> Result<i64, LedgerError> {
    i64::try_from(v).map_err(|_| {
        LedgerError::IntegerOverflow(format!("`{field}` value {v} exceeds SQLite i64::MAX"))
    })
}

pub(crate) fn checked_u64(field: &str, v: i64) -> Result<u64, LedgerError> {
    u64::try_from(v).map_err(|_| {
        LedgerError::IntegerOverflow(format!("`{field}` negative SQLite value {v}"))
    })
}

/// Canonical collision-free BLAKE3 digest of any JSON value.
pub fn canonical_json_digest(val: &Value) -> String {
    let mut hasher = blake3::Hasher::new();
    write_canonical_json(val, &mut hasher);
    hasher.finalize().to_hex().to_string()
}

fn write_canonical_json(val: &Value, h: &mut blake3::Hasher) {
    match val {
        Value::Null => {
            h.update(&[0x00]);
        }
        Value::Bool(b) => {
            h.update(&[0x01, u8::from(*b)]);
        }
        Value::Number(n) => {
            let s = n.to_string();
            h.update(&[0x02]);
            h.update(&(s.len() as u64).to_le_bytes());
            h.update(s.as_bytes());
        }
        Value::String(s) => {
            h.update(&[0x03]);
            h.update(&(s.len() as u64).to_le_bytes());
            h.update(s.as_bytes());
        }
        Value::Array(arr) => {
            h.update(&[0x04]);
            h.update(&(arr.len() as u64).to_le_bytes());
            for item in arr {
                write_canonical_json(item, h);
            }
        }
        Value::Object(map) => {
            // `serde_json::Map` preserves insertion order unless `preserve_order` is off;
            // default `BTreeMap` is already sorted, and collecting into Vec guarantees canonical order.
            let mut entries: Vec<(&String, &Value)> = map.iter().collect();
            entries.sort_by_key(|(a, _)| *a);
            h.update(&[0x05]);
            h.update(&(entries.len() as u64).to_le_bytes());
            for (k, v) in entries {
                h.update(&(k.len() as u64).to_le_bytes());
                h.update(k.as_bytes());
                write_canonical_json(v, h);
            }
        }
    }
}
