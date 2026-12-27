//! Mneme v3.0 Gate-0 Isolated Falsification Prototype (`#[cfg(feature = "gate0")]`).
//!
//! Zero edits to frozen legacy subsystems (`syntax/`, `lsp/`, `verify/`, `ir/`, `ledger/`, `mcp.rs`).
//! Evaluates Mneme's bounded-horizon `∃∀` epistemic gateway against strong non-strawman
//! engineering baselines (`B0`–`B4`) under shared hidden ground-truth `ExternalTruthOracle`.

pub mod contract;
pub mod gateway;
pub mod mcp_wire;
pub mod oracle;
pub mod solver;
