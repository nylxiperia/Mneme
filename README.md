<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/icon/mneme-badge.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/icon/mneme-mark.svg">
    <img alt="Mneme" src="assets/icon/mneme-mark.svg" width="96" height="96">
  </picture>
</p>

<h1 align="center">Mneme</h1>

<p align="center">
  <a href="https://github.com/nylxiperia/Mneme/actions/workflows/ci.yml"><img src="https://img.shields.io/github/actions/workflow/status/nylxiperia/Mneme/ci.yml?branch=main&style=flat-square&label=CI" alt="CI"></a>
  <a href="#license"><img src="https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-blue?style=flat-square" alt="License: MIT OR Apache-2.0"></a>
  <img src="https://img.shields.io/badge/Rust-Edition%202024-orange?style=flat-square" alt="Rust Edition 2024">
  <img src="https://img.shields.io/badge/unsafe__code-forbid-success?style=flat-square" alt="unsafe_code forbid">
</p>

**Mneme** (Greek Μνήμη) is an Agent-first language, durable runtime, and verification toolchain for **Durable Interaction, Epistemic Fulfillment Conservation, and Verifiable Live Evolution**.

> Core thesis: *What a living program must remember — and what it may safely forget or retire — is determined by the future commitments it has made to the world.*

## Architecture (M1–M8)

- **Surface Syntax (`.mn`), Lossless CST & Source-Level Patcher** (`src/syntax/`): `rowan`-backed lexer, recursive-descent + Pratt parser, AST lowering, canonical idempotent formatter (`mneme check`, `mneme fmt`, `mneme emit-ir`), and structural CST source surgery preserving untouched declarations and top-level comments (`src/syntax/patch.rs`, `mneme patch *.mn -> *.mn`).
- **Typed ANF Core IR & Fuel-Bounded Deterministic Interpreter** (`src/ir/`, `src/machine/`): Pure value semantics, dedicated 3-way external `Outcome<T, E>` (forbidding `?` or wildcards from swallowing `Unknown`), flow-sensitive static validation (`src/ir/validate.rs`), reachability analysis (`src/ir/reachability.rs`), and unified causal replay (`src/machine/replay.rs`).
- **SQLite WAL Durable Ledger & Ticket-Authorized Fencing CAS** (`src/ledger/`): Append-only journal, atomic obligation state machine, outbox & group commit (`apply_batch_with_savepoints`), approvals/streams, and strict zero-mutation read-only snapshot capture (`open_existing_read_only`).
- **L0–L4 Cross-Version Takeover Verifier & Multi-Valued Symbolic Engine** (`src/verify/`, `src/symbolic_l4.rs`, `src/sim.rs`):
  - **L0/L1**: Static validation, cumulative frozen vow verification, and causal replay compatibility.
  - **L2**: Persistent ledger obligation conservation & reachable late/recovery disposition checks.
  - **L3**: Deterministic Fault Simulation (DST) against independent external-world oracles.
  - **L4**: **Epistemic Fulfillment Conservation** (2-World Observational Indistinguishability + Minimal Pre-Fetch Witness Synthesis) with zero-flag auto-derivation from `.mn` `frozen_vow`, binary exact Bitmask (`N <= 16`) & `oxidd` BCDD Symbolic CEGAR (`N <= 256`), plus generalized finite multi-state (`state_machine`) and cross-effect coupled (`coupled_invariant`) verification (`src/verify/l4_multivalue.rs`).
- **Live Execution Engine & Automated Migration Executor** (`src/live.rs`): End-to-end `mneme run` (unified causal replay + live worker dispatch + compensation child dispatch + BlobRef symmetry) and `mneme migrate` (automated L4 pre-fetch execution → re-verification → atomic Fencing CAS).
- **LSP Server, Zero-Dep MCP Server & Draft 2020-12 Schema Exporter** (`src/lsp/`, `src/mcp.rs`, `src/schema.rs`): Pure-sync `lsp-server` stdio LSP (`mneme lsp`), zero-extra-dependency JSON-RPC 2.0 stdio MCP server (`mneme mcp`), and `mneme schema`.
- **Content-Addressed BlobStore & Polyglot Worker Protocol** (`src/blob.rs`, `src/worker/`, `sdk/python/`, `sdk/typescript/`): Bounded-line NDJSON stdio workers (`src/worker/stdio.rs`), unconditional bounded fan-out coordinator (`src/worker/fanout.rs`), built-in reference mock (`src/worker/mock.rs`), idempotency conformance checking, and Python + TypeScript SDKs.

## Prerequisites

- **Rust** (Edition 2024, stable toolchain with `cargo` & `clippy`) — required for all core builds and Rust tests.
- **Python 3.10+** (`python3` or `python`) — required for the polyglot Python Worker SDK integration tests (`m5_polyglot_workers_and_eval`, `m5_codex_audit_regressions`).
- **Bun** or **Node.js 22.18+** (native TypeScript type-stripping) — required for the polyglot TypeScript Worker SDK integration tests.

## Cargo Features

Default features enable the full CLI, LSP, symbolic L4 engine, process-isolated worker client, and built-in benchmarks/demos:

| Feature | Default | Enables |
| --- | :---: | --- |
| `cli` | ✓ | `mneme` CLI binary (`lexopt`) + `symbolic-l4` + `worker-process` + `lsp` + `demos` |
| `symbolic-l4` | via `cli` | `oxidd` BCDD symbolic L4 engine (`src/symbolic_l4.rs`, up to `N <= 256`) |
| `worker-process` | via `cli` | `process-wrap` JobObject / ProcessGroup stdio worker client (`src/worker/stdio.rs`) |
| `lsp` | via `cli` | `lsp-server` stdio LSP server (`src/lsp/`) |
| `demos` | via `cli` | Built-in scenarios, WAL benchmarks, and empirical eval harness (`scenarios`, `bench`, `eval_harness`) |

Disabling all default features (`--no-default-features`) builds the minimal core library (`.mn` syntax/patch, IR, deterministic interpreter, SQLite WAL ledger, `BlobStore`, L0–L3 + Bitmask & Exact Multi-Valued L4 verifier, `fanout`, `mcp`, and `schema`) with 60% fewer crates.

## Testing Matrix

```bash
# Minimal core library (no optional features, no Python/TS required)
cargo clippy --locked --no-default-features --all-targets -- -D warnings
cargo test --locked --no-default-features

# Full toolchain & test suite (requires Python 3.10+ and Bun or Node 22.18+)
cargo clippy --locked --all-targets -- -D warnings
cargo test --locked
```

## Quick Commands

```bash
# Check, format, and emit IR from .mn source
cargo run --locked -- check <file.mn>
cargo run --locked -- fmt <file.mn> [--write]
cargo run --locked -- emit-ir <file.mn> [--out <prog.json>]

# Agent lifecycle, live execution & verification commands
cargo run --locked -- run --program <prog.mn|json> --ledger <db> --instance <id> --worker <cmd> [--worker-arg <arg>...] [--args <json>]
cargo run --locked -- migrate --old <old.mn|json> --new <new.mn|json> --ledger <db> --instance <id> [--worker <cmd> --worker-arg <arg>...] [--dry-run]
cargo run --locked -- explain --slice <prog.mn|json> [--ledger <db> --instance <id>] [--retirement <eff>]
cargo run --locked -- verify --old <old.mn|json> --new <new.mn|json> --ledger <db> --instance <id> [--apply-cas]
cargo run --locked -- simulate --program <prog.mn|json> --ledger <db> --instance <id> [--faults <faults.json>]
cargo run --locked -- blame --ledger <db> --instance <id> [--op-key <key>]
cargo run --locked -- schema [--target all|program|worker|cli|grammar]
cargo run --locked -- lsp
cargo run --locked -- mcp

# Built-in verification demos, WAL benchmark & cross-stack eval
cargo run --locked -- demo-m1 --compact
cargo run --locked -- eval-bench
cargo run --locked -- bench-wal --tasks 200
python3 eval/cross_stack/run_benchmark.py --mode baseline
```

## License

Licensed under either of

- Apache License, Version 2.0 ([LICENSE-APACHE](LICENSE-APACHE) or <https://www.apache.org/licenses/LICENSE-2.0>)
- MIT license ([LICENSE-MIT](LICENSE-MIT) or <https://opensource.org/licenses/MIT>)

at your option.

### Contribution

Unless you explicitly state otherwise, any contribution intentionally submitted for inclusion in the work by you, as defined in the Apache-2.0 license, shall be dual licensed as above, without any additional terms or conditions.
