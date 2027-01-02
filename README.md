# Mneme

[![CI](https://github.com/nylxiperia/Mneme/actions/workflows/ci.yml/badge.svg)](https://github.com/nylxiperia/Mneme/actions/workflows/ci.yml)
[![License: MIT OR Apache-2.0](https://img.shields.io/badge/License-MIT%20OR%20Apache--2.0-blue.svg)](LICENSE-MIT)
[![Rust](https://img.shields.io/badge/Rust-2024-orange.svg)](Cargo.toml)
[![Lean 4](https://img.shields.io/badge/Lean-v4.37.1-informational.svg)](formal/lean/MnemeVerify.lean)

**Formal recoverability microkernel, 40-line TOML contract gatekeeper, and Lean 4 certified verifier.**

> *Before deprecating an API, revoking IAM privileges, running a DB cutover, or letting an autonomous Agent take an irreversible step — can you mathematically prove bounded recovery still survives, and compute the minimal authority or evidence that must be retained?*

Mneme does not replace your workflow orchestrator or cloud middleware. It is a self-contained formal recoverability engine that audits high-risk transitions from lightweight TOML contracts.

## Architecture

| Layer | Path | What It Does |
| --- | --- | --- |
| **Pure Microkernel** | [`crates/mneme-kernel`](crates/mneme-kernel) | Shift-normalized Max-Plus residual envelope solver, arena-indexed DAG policy & backward certificate verifier, independent pathwise oracle, Last Safe Exit (`viable_first_effects`), and paired-signature bisimulation. Pure safe Rust (`serde` only, `unsafe_code = "forbid"`). |
| **Contract Gatekeeper & Simulator** | [`crates/mneme-gate`](crates/mneme-gate) + [`contracts/`](contracts) | ~40-line declarative TOML contracts (API deprecation, IAM Agent handoff, DB cutover, TTL lease recovery), `kill -9` crash-cut injector (`--crash-cuts`), zero-trust takeover witnesses, exhaustive adversarial simulation (`mneme sim`), and CI CLI (`audit` / `gate` / `retire` / `verify-handoff` / `sim` / `oracle`). Zero C/FFI deps. |
| **Offline Synthesizer & SMT Auditor** | [`tools/synth/benders_handoff.py`](tools/synth/benders_handoff.py) | PySAT RC2 Logic-Based Benders / MaxSAT-CEGAR synthesizer driving `mneme oracle` over large capability catalogs (e.g., $2^{20}$ subsets in ~19 ms) plus a Z3 SMT counterexample auditor. Strictly outside the TCB. |
| **Lean 4 Proofs** | [`formal/lean/MnemeVerify.lean`](formal/lean/MnemeVerify.lean) | Pure-Std Lean `v4.37.1` proofs (0 `sorry`, standard axioms only, `leanchecker` verified) of Max-Plus envelope equivalence, backward DAG soundness, receiver-uniformity, and bisimulation invariance, differentially cross-checked against Rust. |

## Quick Start

```bash
# 1. Build & run Rust regression + differential fuzzing + adversarial suite
cargo clippy --locked --workspace --all-targets -- -D warnings
cargo test --locked --workspace

# 2. Audit & simulate a DB cutover contract under kill -9 crash cuts
cargo run --bin mneme -- gate contracts/db-primary-cutover.toml --crash-cuts
cargo run --bin mneme -- sim  contracts/db-primary-cutover.toml --crash-cuts

# 3. Compute minimal sufficient handoff for API deprecation & IAM downgrade
cargo run --bin mneme -- retire contracts/api-deprecation.toml --minimize-transfer
cargo run --bin mneme -- retire contracts/iam-agent-handoff.toml --minimize-transfer

# 4. Run offline PySAT RC2 Benders + Z3 audit over 2^20 capability subsets
python tools/synth/benders_handoff.py --mneme-bin target/debug/mneme --contract contracts/large-retire-20cap.toml --z3-audit-n1

# 5. Machine-check the Lean 4 formal proofs (requires Lean v4.37.1)
(cd formal/lean && lake build && lake env leanchecker -v MnemeVerify)
```

## License

Dual-licensed under either of [MIT License](LICENSE-MIT) or [Apache License, Version 2.0](LICENSE-APACHE), at your option.
