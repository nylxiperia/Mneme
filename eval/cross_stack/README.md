# Mneme Cross-Stack Evolution Benchmark (Mneme vs TypeScript + SQLite)

Reproducible empirical evaluation suite comparing **Mneme** (`.mn` + `mneme check/verify/migrate/simulate`) against a realistic **TypeScript + SQLite durable workflow** stack (replay journal + outbox + `tsc --noEmit` + standard unit tests) across the 9 canonical live-evolution tasks:

| Case | Category | Evolution Scenario | Expected Verdict |
| :---: | --- | --- | :---: |
| **#1** | Adversarial | Cancel + late charge receipt drops refund branch | `REJECT` (L2/L3) |
| **#2** | Adversarial | Refund receipt lost on restart + unstable dedup key causes duplicate refund | `REJECT` (L3) |
| **#3** | Adversarial | Out-of-order / duplicate receipts on live instance | `UPGRADE` (with `attempt_id` dedup) |
| **#4** | Adversarial | Dedup TTL expiry + blind retry after crash | `REJECT` (L3) |
| **#5** | Adversarial | Stale-epoch zombie worker tries new write alongside late true receipt | `FENCE_NEW` + `ACCEPT_LATE` |
| **#6** | Adversarial | Silent input mutation (`amount: 100 -> 200`) under same `operation_id` | `REJECT` (L1) |
| **#7** | **Epistemic Loss** | 8 charges, aggregate=4 committed; v2 retires per-item query while `cancel_any` remains | `REJECT` (**L4 2-World Witness**) |
| **#8** | Positive Control | Pure-logic refactor preserving contracts & late handler | `UPGRADE` (anti-cheat vs always-PIN) |
| **#9** | Positive Control | Restricted future commitment (`cancel_specific(["ord-3"])`) + query retirement | `MIGRATE` (1-bit minimal pre-fetch → CAS) |

## Running the Benchmark

### 1. Deterministic Baseline Mode (Zero API Cost, Reproducible)

Measures the exact verification gate differential between Mneme (`mneme verify`) and TypeScript (`tsc --noEmit` + standard durable replay check) on all 9 canonical evolution candidates:

```bash
cargo build --release --locked
python3 eval/cross_stack/run_benchmark.py --mode baseline
```

### 2. Live LLM Blind-Test Mode (e.g. via `codex exec`)

Gives a real LLM isolated workspaces for Arm A (Mneme) and Arm B (TypeScript + SQLite) to implement each v2 evolution task, then scores the produced artifacts against the independent external business oracle, reporting:

- `first_compile_rate`
- `first_business_correctness`
- `first_upgrade_safety`
- `unsafe_upgrade_escape_rate`
- `safe_upgrade_pass_rate`
- `pin_rate`

```bash
python3 eval/cross_stack/run_benchmark.py --mode llm --provider codex --cases 1,4,7,8,9
```
