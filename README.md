# Mneme

[![CI](https://github.com/nylxiperia/Mneme/actions/workflows/ci.yml/badge.svg)](https://github.com/nylxiperia/Mneme/actions/workflows/ci.yml)
[![License: MIT OR Apache-2.0](https://img.shields.io/badge/License-MIT%20OR%20Apache--2.0-blue.svg)](LICENSE-MIT)
[![Rust](https://img.shields.io/badge/Rust-2024-orange.svg)](Cargo.toml)
[![Lean 4](https://img.shields.io/badge/Lean-v4.37.1-informational.svg)](formal/lean/MnemeVerify.lean)

**40-Line Recoverability Contracts · CI Auditor & High-Risk Gatekeeper · Pure Epistemic Microkernel · Lean 4 Certified Spec & Reference Verifier**

> **Core Question**: *Before you deprecate an API, drop IAM privileges, run a DB cutover script, or let an autonomous Agent take an irreversible step — can you mathematically prove that guaranteed bounded recovery still survives, and compute the smallest piece of evidence or authority that must be kept?*

Mneme intentionally does **not** orchestrate production workflows or integrate with heavy cloud/DB middleware. Your business logic can run in Python, Bash, Temporal, or any Agent framework. Mneme is a pure, textbook-grade formal recoverability engine with four cleanly separated layers:

| Layer | Path | Responsibility & Stack |
| --- | --- | --- |
| **Pure Microkernel** | [`crates/mneme-kernel`](crates/mneme-kernel) | Zero-domain-word 3-primitive kernel $\mathcal{K}=(S,\mathcal{E},\Phi)$: shift-normalized **N1 Max-Plus Residual Envelope** solver, arena-indexed **DAG `Policy`**, **N3 Max-Plus Backward Certificate** verifier + independent pathwise oracle, **F11 Receiver-Uniformity** by construction, **F12** explicit horizon, **F13** SHA-256 `ModelDigest`, Last Safe Exit (`viable_first_effects`), paired-signature bisimulation, and isolated `static_query` two-pass Bellman. Pure safe Rust (`serde` only, `unsafe_code = "forbid"`). |
| **40-Line Contract Gatekeeper & Adversarial Range** | [`crates/mneme-gate`](crates/mneme-gate) + [`contracts/`](contracts) | ~40-line declarative TOML contracts (API deprecation, IAM Agent handoff, DB primary-replica cutover, TTL lease recovery), F10 `K=1` **`--crash-cuts`** (`kill -9`) injector, unified strict `remaining_slack > 0` dual-layer `EvidenceRecord` & F13 zero-trust `TakeoverWitness`, exhaustive adversarial simulation range (`mneme sim`) with isolated `ReceiverRunner`, and CI CLI (`mneme audit / gate / retire / verify-handoff / sim / oracle`). Zero C/FFI deps. |
| **Offline Synthesis & Falsification** | [`tools/synth/benders_handoff.py`](tools/synth/benders_handoff.py) | **PySAT RC2** Logic-Based Benders / MaxSAT-CEGAR synthesizer driving the real Rust `mneme oracle` binary over large capability catalogs (e.g. $2^{20}$ subsets solved in ~19 ms) + **Z3** SMT soundness/counterexample auditor. Strictly outside the TCB. |
| **Mechanized Lean 4 Proof** | [`formal/lean/MnemeVerify.lean`](formal/lean/MnemeVerify.lean) | Pure-Std Lean 4 (`v4.37.1`) machine-checked proofs (zero `sorry`, zero non-standard axioms, `lake env leanchecker` verified) of the mathematical specification & reference verifier over unbounded `Nat`: **N1 envelope equivalence**, **N3 backward DAG soundness (F11+F12)**, **execution-level F11 receiver-uniformity**, and **set-based paired-signature bisimulation invariance** (Rust checked-`u64` implementation mirrors these rules and is differentially cross-checked). |

## Quick Start

```bash
# 1. Build & run full Rust regression + 500-game differential fuzzing + adversarial range
cargo clippy --locked --workspace --all-targets -- -D warnings
cargo test --locked --workspace

# 2. Last Safe Exit gatekeeper on a 40-line DB cutover contract (with kill -9 crash cuts)
cargo run --bin mneme -- gate contracts/db-primary-cutover.toml --crash-cuts
cargo run --bin mneme -- sim  contracts/db-primary-cutover.toml --crash-cuts

# 3. Minimum Sufficient Handoff on API deprecation & IAM Agent privilege downgrade
cargo run --bin mneme -- retire contracts/api-deprecation.toml --minimize-transfer
cargo run --bin mneme -- retire contracts/iam-agent-handoff.toml --minimize-transfer

# 4. Offline PySAT RC2 Logic Benders + Z3 audit over 2^20 catalog subsets
python tools/synth/benders_handoff.py --mneme-bin target/debug/mneme --contract contracts/large-retire-20cap.toml --z3-audit-n1

# 5. Machine-check the Lean 4 formal proofs (requires Lean v4.37.1)
(cd formal/lean && lake build && lake env leanchecker -v MnemeVerify)
```

## Historical Archives

Earlier experimental phases are preserved intact in Git history:
- `archive/m1-m8-mn-prototype` — M1–M8 `.mn` surface language prototype
- `archive/gate0-falsification` — Gate-0 falsification benchmark
- commit `fd43ea1` — M9a SQLite WAL orchestration ledger baseline (`crates/mneme-ledger`)

## License

Dual-licensed under either of:

- [MIT License](LICENSE-MIT)
- [Apache License, Version 2.0](LICENSE-APACHE)

at your option.
