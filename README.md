# Mneme

**Mneme** (Greek Μνήμη) is an Agent-first language, durable runtime, and verification toolchain for **Durable Interaction, Epistemic Fulfillment Conservation, and Verifiable Live Evolution**.

> Core thesis: *What a living program must remember — and what it may safely forget or retire — is determined by the future commitments it has made to the world.*

## Architecture (M1–M5)

- **Surface Syntax (`.mn`) & Lossless CST** (`src/syntax/`): `rowan`-backed lexer, recursive-descent + Pratt parser, AST lowering, and canonical idempotent formatter (`mneme check`, `mneme fmt`, `mneme emit-ir`).
- **Typed ANF Core IR & Fuel-Bounded Deterministic Interpreter** (`src/ir.rs`, `src/machine.rs`): Pure value semantics, dedicated 3-way external `Outcome<T, E>` (forbidding `?` or wildcards from swallowing `Unknown`), flow-sensitive static validation, and unified causal replay (`ReplayHandler`).
- **SQLite WAL Durable Ledger & Ticket-Authorized Fencing CAS** (`src/ledger/`): Append-only journal, atomic obligation state machine, outbox & group commit (`apply_batch_with_savepoints`), approvals/streams, and strict zero-mutation read-only snapshot capture (`open_existing_read_only`).
- **L0–L4 Cross-Version Takeover Verifier & Symbolic Engine** (`src/verify/`, `src/symbolic_l4.rs`, `src/sim.rs`):
  - **L0/L1**: Static validation, cumulative frozen vow verification, and causal replay compatibility.
  - **L2**: Persistent ledger obligation conservation & reachable late/recovery disposition checks.
  - **L3**: Deterministic Fault Simulation (DST) against independent external-world oracles.
  - **L4**: **Epistemic Fulfillment Conservation** (2-World Observational Indistinguishability + Minimal Pre-Fetch Witness Synthesis) via dual exact Bitmask (`N <= 16`) and `oxidd` BCDD Symbolic CEGAR (`N <= 256`) engines.
- **LSP Server & Draft 2020-12 Schema Exporter** (`src/lsp/`, `src/schema.rs`): Pure-sync `lsp-server` stdio LSP (`mneme lsp`) with `mneme/verifyTakeover`, plus `mneme schema`.
- **Content-Addressed BlobStore & Polyglot Worker Protocol** (`src/blob.rs`, `src/worker.rs`, `sdk/python/`, `sdk/typescript/`): Bounded-line NDJSON stdio workers with process-tree isolation (`process-wrap`), idempotency conformance checking, and Python + TypeScript SDKs.

## Quick Commands

```bash
# Run full clippy & test suite (includes Rust, Python, and TypeScript worker integration tests)
cargo clippy --all-targets --locked -- -D warnings
cargo test --locked

# Check, format, and emit IR from .mn source
cargo run --locked -- check <file.mn>
cargo run --locked -- fmt <file.mn> [--write]
cargo run --locked -- emit-ir <file.mn> [--out <prog.json>]

# Agent lifecycle & verification commands
cargo run --locked -- explain --slice <prog.mn|json> [--ledger <db> --instance <id>] [--retirement <eff>]
cargo run --locked -- verify --old <old.mn|json> --new <new.mn|json> --ledger <db> --instance <id> [--apply-cas]
cargo run --locked -- simulate --program <prog.mn|json> --ledger <db> --instance <id> [--faults <faults.json>]
cargo run --locked -- blame --ledger <db> --instance <id> [--op-key <key>]
cargo run --locked -- schema [--target all|program|worker|cli|grammar]
cargo run --locked -- lsp

# Built-in verification demos & empirical benchmarks
cargo run --locked -- demo-m1 --compact
cargo run --locked -- eval-bench
cargo run --locked -- bench-wal --tasks 200
```
