//! Mneme M1–M5 Core Library:
//! - `.mn` surface syntax, lossless `rowan` CST, lowering, and idempotent formatter (`syntax`)
//! - Typed ANF Core IR, flow-sensitive validation, and fuel-bounded deterministic interpreter (`ir`, `machine`)
//! - SQLite WAL durable ledger, atomic obligation state machine, group commit, and ticket-bound CAS (`ledger`)
//! - Content-addressed `BlobStore` and typed NDJSON Worker protocol (`blob`, `worker`)
//! - Deterministic fault simulator (`sim`), L0–L4 cross-version verifier (`verify`), and `oxidd` symbolic L4 (`symbolic_l4`)
//! - Synchronous LSP server (`lsp`), Draft 2020-12 schema exporter (`schema`), and Agent CLI services (`cli_m3`)

#[cfg(feature = "demos")]
pub mod bench;
pub mod blob;
pub mod cli_m3;
#[cfg(feature = "demos")]
pub mod eval_harness;
#[cfg(feature = "gate0")]
pub mod gate0;
pub mod ir;
pub mod ledger;
#[cfg(feature = "worker-process")]
pub mod live;
#[cfg(feature = "lsp")]
pub mod lsp;
pub mod machine;
pub mod mcp;
#[cfg(feature = "demos")]
pub mod scenarios;
pub mod schema;
pub mod sim;
#[cfg(feature = "symbolic-l4")]
pub mod symbolic_l4;
pub mod syntax;
pub mod verify;
pub mod worker;
