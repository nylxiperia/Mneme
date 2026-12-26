//! Durable SQLite WAL Ledger (Modularized):
//! - `types`: persistent records, state enums, unforgeable `TakeoverTicket`, and batch commands
//! - `schema`: SQLite WAL setup, DDL + indexes, instance lifecycle, and cloning
//! - `outbox`: intent/retry persistence, atomic dispatch claim, receipt reducer, and Group Commit
//! - `obligations`: state-machine transitions, compensation children, approvals, streams, and evidence scanner
//! - `cas`: atomic verification snapshots, ticket-bound fencing CAS, and pure epistemic reducers

mod cas;
mod obligations;
mod outbox;
mod schema;
mod types;

pub use cas::{
    compute_obligations_hash, persisted_epistemic_facts_from_events,
    persisted_epistemic_facts_with_total_from_events,
};
pub use schema::Ledger;
pub use types::{
    ApprovalResolveOutcome, ApprovalRow, BatchWriteCmd, BatchWriteResult, CasOutcome,
    ExternalFactStatus, InstanceRow, JournalEvent, JournalEventType, LedgerError,
    LedgerObligationOp, ObligationRecord, ObligationState, OutboxRow, PublicFactKind,
    ReceiptOutcome, SnapshotBundle, StreamRow, TakeoverTicket, VerificationSnapshot,
};
