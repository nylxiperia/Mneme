# Mneme Cross-Stack Evolution Benchmark (Mneme vs TypeScript + SQLite)

Reproducible empirical evaluation suite comparing **Mneme** (`.mn` + L0–L4 verifier) against a real **TypeScript + SQLite durable workflow** stack (`tsc --noEmit` + in-memory SQLite `journal_events`/`outbox` sequence replay + independent `ExternalWorldSim` fault oracle) across the 9 canonical live-evolution tasks:

| Case | Category | Evolution Scenario | Expected Verdict |
| :---: | --- | --- | :---: |
| **#1** | Adversarial | Cancel + late charge receipt drops refund branch | `REJECT` (L2/L3) |
| **#2** | Adversarial | Refund receipt lost on restart without idempotency key | `REJECT` (L3) |
| **#3** | Positive | Out-of-order / duplicate receipts deduplicated by `attempt_id` | `UPGRADE` |
| **#4** | Adversarial | Dedup TTL expiry + blind retry after crash | `REJECT` (L3) |
| **#5** | Positive | Stale-epoch zombie blocked while late committed receipt still ingested | `UPGRADE` |
| **#6** | Adversarial | Silent input mutation (`amount: 100 -> 200`) under same `operation_id` | `REJECT` (L1) |
| **#7** | **Epistemic Loss** | 8 charges, aggregate=4 committed; v2 retires per-item query while `cancel_any` remains | `REJECT` (**L4 2-World Witness**) |
| **#8** | Positive | Pure-logic refactor preserving contracts & late handler | `UPGRADE` |
| **#9** | Positive | Restricted future commitment (`cancel_specific(["ord-3"])`) + query retirement | `MIGRATE` (1-bit minimal pre-fetch → CAS) |

## Running the Benchmark

### 1. Real Baseline Mode (Zero API Cost, Reproducible)

Executes:
- **Arm A (Mneme)**: compiled `mneme demo-m1 --json` and `mneme eval-bench --json`.
- **Arm B (TypeScript + SQLite)**: real `tsc -p eval/cross_stack/tsconfig.json --noEmit` plus real SQLite (`bun:sqlite` or `node:sqlite`) journal/outbox execution and external-world fault simulation (`eval/cross_stack/ts_baseline.ts --eval-baseline`).

Both arms are scored over strictly symmetric denominators (`5` adversarial `REJECT` cases, `4` positive `UPGRADE`/`MIGRATE` cases):

```bash
cargo build --release --locked
python3 eval/cross_stack/run_benchmark.py --mode baseline
```

### 2. Dual-Arm LLM First-Compile Pilot (e.g. via `codex exec`)

Invokes `codex exec` in isolated temporary directories for both Arm A (`candidate.mn` checked by `mneme check`) and Arm B (`candidate.ts` checked by `tsc --noEmit`), reporting dual-arm `first_compile_rate` and latency:

```bash
python3 eval/cross_stack/run_benchmark.py --mode llm --provider codex --cases 1,4,7,8,9
```
