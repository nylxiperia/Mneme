# Mneme

**Open-World Epistemic Effect & Obligation Microkernel** — exploring the conceptual frontier of programming languages and execution kernels under partial observability, non-exact quasi-inverses, non-final external drift, and obligation-preserving capability retirement.

## Workspace Layout (M9a+)

| Crate | Responsibility | Dependencies |
| --- | --- | --- |
| [`crates/mneme-kernel`](crates/mneme-kernel) | Pure, zero-domain-word 3-primitive mathematical kernel $\mathcal{K}=(S,\mathcal{E},\Phi)$: dual-mode exact solver (Fast Path + Joint $K \subseteq S \times R$ maximal antichains), two-pass Bellman static solver, lossless observational atom & paired-signature bisimulation quotients, and independent pathwise verifier | `serde` only (`unsafe_code = "forbid"`) |
| [`crates/mneme-ledger`](crates/mneme-ledger) | Purified domain-agnostic SQLite WAL durable ledger: 3-ID identity, atomic outbox, monotonic receipt conflict reducer, zero-mutation cryptographic BLAKE3 read-only snapshots, dual-layer `Evidence` (durable exclusions + directed lease expiry), Fencing Handoff CAS, and deadlock-free Tier-1 Exclusive Borrowing | `rusqlite`, `blake3`, `serde`, `serde_json` (`unsafe_code = "forbid"`) |

## Quick Verification

```bash
cargo test --workspace
cargo clippy --workspace --all-targets -- -D warnings
```

## Historical Archives

The earlier M1–M8 `.mn` surface-language prototype and Gate-0 falsification benchmark are preserved intact in Git history:
- `git checkout archive/m1-m8-mn-prototype`
- `git checkout archive/gate0-falsification`
