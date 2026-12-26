# Mneme (M1 Core Prototype)

**Mneme** (Greek Μνήμη) is an Agent-first language & verification runtime for **Durable Interaction, Epistemic Fulfillment Conservation, and Verifiable Live Evolution**.

> Core thesis: *What a living program must remember — and what it may safely forget or retire — is determined by the future commitments it has made to the world.*

## M1 Scope (Experiment-First, Zero Parser)
Per the [Mneme v2.0 Blueprint](../../Tasks/Dado-v3-Blueprint/mneme-blueprint-v2.md), M1 intentionally omits surface syntax and proves the hard semantic hypothesis first:
- **Typed ANF Core IR & Fuel-Bounded Deterministic Interpreter** (`src/ir.rs`, `src/machine.rs`)
- **SQLite WAL Durable Ledger, Atomic Obligation State Machine & Fencing CAS** (`src/ledger.rs`)
- **Deterministic Fault Simulator & Independent External World Oracle** (`src/sim.rs`)
- **L1–L4 Cross-Version Takeover Verifier** (`src/verify.rs`):
  - **L1**: Replay compatibility & canonical input digest verification
  - **L2**: Persistent ledger obligation conservation
  - **L3**: Frozen safety properties under fault injection (late receipts, receipt loss, TTL expiry, zombie workers)
  - **L4**: **Epistemic Fulfillment Conservation** (2-World Observational Indistinguishability + Minimal Pre-Fetch Witness Synthesis)
- **9-Case Adversarial & Positive Suite** (`tests/m1_adversarial_suite.rs` + `cargo run -- demo-m1`)

## Quick Verification
```bash
cargo test
cargo run -- demo-m1 --compact
cargo run -- demo-m1 --json
```
