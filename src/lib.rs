//! Mneme M1+M2 Core Library:
//! Typed ANF Core IR, Fuel-Bounded Deterministic Interpreter, SQLite WAL Durable Ledger,
//! Content-Addressed BlobStore, Typed Worker NDJSON Protocol, Bounded Fan-Out & WAL Benchmark,
//! DST Simulator & Independent Oracle, and L1–L4 Epistemic Takeover Verifier.

pub mod bench;
pub mod blob;
pub mod cli_m3;
pub mod eval_harness;
pub mod ir;
pub mod ledger;
pub mod lsp;
pub mod machine;
pub mod scenarios;
pub mod schema;
pub mod sim;
pub mod symbolic_l4;
pub mod syntax;
pub mod verify;
pub mod worker;
