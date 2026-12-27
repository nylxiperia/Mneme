//! `mneme-ledger`: Purified, domain-agnostic SQLite WAL durable ledger.
//!
//! Zero domain vocabulary (`order_id`/`billing.charge`/`.mn` `Program` completely eliminated).
//! Provides:
//! - 3-ID identity model (`OperationId`, `AttemptId`, `PrincipalId`)
//! - Atomic durable outbox, monotonic receipt reducer, and cryptographic zero-mutation read-only snapshots
//! - Single canonical **Dual-Layer Evidence** store separating durable reachability constraints from
//!   leased snapshots with directional expiry drift (resolving M8.5 D2 tension)
//! - Domain-agnostic **Fencing Handoff CAS** across principals / versions
//! - **Tier 1 Epistemic Exclusive Borrowing** admission control (canonically ordered deadlock-free
//!   multi-resource locks persisted across crashes and fenced by epoch)

pub mod ledger;
pub mod types;

pub use ledger::Ledger;
pub use types::{
    AttemptId, BorrowOutcome, CasOutcome, EvidenceFinality, EvidenceRecord, ExternalFactStatus,
    HandoffSnapshot, HandoffTicket, InstanceRow, JournalEvent, JournalEventType, LedgerError,
    ObligationRecord, ObligationState, OperationId, PrincipalId, ProjectedEvidence, ReceiptOutcome,
    ResourceLease,
};
