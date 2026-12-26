//! Pure-data Worker wire protocol types (`WorkerMessage`, `WorkerError`, `MAX_NDJSON_LINE_BYTES`).
//! Zero OS-process or `process-wrap` dependency so schema & core builds stay lightweight.

use crate::blob::BlobRef;
use crate::ir::{AttemptId, EffectId, OperationId, Val};
use crate::ledger::LedgerError;
use schemars::JsonSchema;
use serde::{Deserialize, Serialize};

/// Hard cap on a single NDJSON line from a subprocess worker (1 MiB; prevents unbounded OOM).
pub const MAX_NDJSON_LINE_BYTES: usize = 1024 * 1024;

/// Exact 6-message wire envelope serialized as NDJSON lines across process boundaries.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
#[serde(tag = "msg_type")]
pub enum WorkerMessage {
    Invoke {
        attempt_id: AttemptId,
        instance_id: String,
        op_id: OperationId,
        effect_id: EffectId,
        contract_ver: u32,
        fencing_epoch: u64,
        dedup_key: Option<String>,
        deadline_ms: u64,
        input: Val,
        blob_refs: Vec<BlobRef>,
    },
    Completed {
        attempt_id: AttemptId,
        instance_id: String,
        emitter_epoch: u64,
        output: Val,
        blob_refs: Vec<BlobRef>,
    },
    Failed {
        attempt_id: AttemptId,
        instance_id: String,
        emitter_epoch: u64,
        error: Val,
    },
    Unknown {
        attempt_id: AttemptId,
        instance_id: String,
        emitter_epoch: u64,
        reason: String,
    },
    CancelRequested {
        attempt_id: AttemptId,
        instance_id: String,
        emitter_epoch: u64,
    },
    Event {
        correlation_id: String,
        instance_id: String,
        emitter_epoch: u64,
        stream_id: Option<String>,
        chunk_seq: u64,
        decision_bearing: bool,
        is_final: bool,
        truncated: bool,
        payload: Val,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WorkerError {
    Io(String),
    Protocol(String),
    Ledger(String),
    Timeout,
    QueueFull { capacity: usize },
    Cancelled,
}

impl From<LedgerError> for WorkerError {
    fn from(e: LedgerError) -> Self {
        WorkerError::Ledger(format!("{e:?}"))
    }
}


impl std::fmt::Display for WorkerError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            WorkerError::Io(m) => write!(f, "worker I/O error: {m}"),
            WorkerError::Protocol(m) => write!(f, "worker protocol error: {m}"),
            WorkerError::Ledger(m) => write!(f, "worker ledger error: {m}"),
            WorkerError::Timeout => write!(f, "worker deadline exceeded"),
            WorkerError::QueueFull { capacity } => {
                write!(f, "worker queue full (capacity={capacity})")
            }
            WorkerError::Cancelled => write!(f, "worker task cancelled"),
        }
    }
}

impl std::error::Error for WorkerError {}
