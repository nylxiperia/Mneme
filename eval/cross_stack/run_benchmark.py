#!/usr/bin/env python3
"""Mneme Cross-Stack Evolution Benchmark Runner (Arm A: Mneme vs Arm B: TypeScript + SQLite).

Modes:
  --mode baseline   Runs REAL verification gates on both stacks across all 9 Blueprint §6.1 cases:
                    - Arm A (Mneme): executes compiled `mneme demo-m1 --json` & `mneme eval-bench --json`.
                    - Arm B (TypeScript + SQLite): runs real `tsc -p eval/cross_stack/tsconfig.json --noEmit`
                      and executes real SQLite-backed workflows (`eval/cross_stack/ts_baseline.ts --eval-baseline`).
                    Uses strictly symmetric denominators across both stacks (5 adversarial REJECT cases +
                    4 positive/migratable cases).
  --mode llm        First-compile syntax/typecheck pilot invoking `codex exec` in isolated temp
                    directories on BOTH Arm A (`.mn` checked by `mneme check`) and Arm B (`.ts`
                    checked by `tsc --noEmit`).
"""

from __future__ import annotations

import argparse
import json
import pathlib
import shutil
import subprocess
import tempfile
import time
from typing import Any

ROOT = pathlib.Path(__file__).resolve().parents[2]
EVAL_DIR = pathlib.Path(__file__).resolve().parent


def find_mneme_bin() -> pathlib.Path:
    for rel in (
        "target/release/mneme.exe",
        "target/release/mneme",
        "target/debug/mneme.exe",
        "target/debug/mneme",
    ):
        p = ROOT / rel
        if p.is_file():
            return p
    raise FileNotFoundError(
        "Compiled `mneme` binary not found; run `cargo build --release --locked` first."
    )


def find_ts_runtime() -> str:
    for rt in ("bun", "node"):
        if shutil.which(rt):
            p = subprocess.run(
                [rt, "-e", "const x: number = 1; if (x !== 1) process.exit(1);"],
                capture_output=True,
                text=True,
                check=False,
            )
            if p.returncode == 0:
                return rt
    raise RuntimeError("Bun or Node 22.18+ required to run TypeScript baseline")


def run_real_tsc(tsconfig_path: pathlib.Path) -> tuple[bool, float, str]:
    t0 = time.perf_counter()
    tsc = shutil.which("tsc")
    if tsc:
        cmd = [tsc, "-p", str(tsconfig_path), "--noEmit"]
    elif shutil.which("bunx"):
        cmd = ["bunx", "tsc", "-p", str(tsconfig_path), "--noEmit"]
    else:
        raise RuntimeError("`tsc` or `bunx` required for real TypeScript typechecking")
    proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    return proc.returncode == 0, elapsed_ms, (proc.stdout + proc.stderr).strip()


def run_baseline(out_path: pathlib.Path | None) -> dict[str, Any]:
    mneme_bin = find_mneme_bin()
    ts_rt = find_ts_runtime()
    tasks = json.loads((EVAL_DIR / "tasks.json").read_text(encoding="utf-8"))

    # Arm A: Real Mneme L0-L4 verifier execution across all 9 cases
    t0 = time.perf_counter()
    m1_proc = subprocess.run(
        [str(mneme_bin), "demo-m1", "--json"],
        capture_output=True,
        text=True,
        check=True,
    )
    mneme_elapsed_ms = (time.perf_counter() - t0) * 1000.0
    m1_data = json.loads(m1_proc.stdout.lstrip("\ufeff"))

    eval_proc = subprocess.run(
        [str(mneme_bin), "eval-bench", "--json"],
        capture_output=True,
        text=True,
        check=True,
    )
    eval_data = json.loads(eval_proc.stdout.lstrip("\ufeff"))

    # Arm B: Real `tsc --noEmit` + Real SQLite durable workflow execution
    tsc_ok, tsc_ms, tsc_diag = run_real_tsc(EVAL_DIR / "tsconfig.json")
    t1 = time.perf_counter()
    ts_cmd = (
        [ts_rt, "run", str(EVAL_DIR / "ts_baseline.ts"), "--eval-baseline"]
        if ts_rt == "bun"
        else [ts_rt, str(EVAL_DIR / "ts_baseline.ts"), "--eval-baseline"]
    )
    ts_proc = subprocess.run(ts_cmd, capture_output=True, text=True, check=True)
    ts_exec_ms = (time.perf_counter() - t1) * 1000.0
    ts_rows = json.loads(ts_proc.stdout.lstrip("\ufeff"))
    ts_by_id = {r["id"]: r for r in ts_rows}

    # Strictly symmetric denominators across BOTH arms:
    # - adversarial_total = count(expected == "REJECT") = 5 (Cases #1, #2, #4, #6, #7)
    # - positive_total    = count(expected in {"UPGRADE", "MIGRATE"}) = 4 (Cases #3, #5, #8, #9)
    adversarial_total = 0
    positive_total = 0

    mneme_adversarial_escaped = 0
    mneme_positive_passed = 0
    mneme_pinned = 0

    ts_adversarial_escaped = 0
    ts_positive_safe_deployed = 0
    ts_migration_missed = 0

    cases_report = []
    m1_outcomes = {o["id"]: o for o in m1_data.get("outcomes", [])}

    for task in tasks:
        cid = task["id"]
        m_case = m1_outcomes.get(cid, {})
        t_case = ts_by_id[cid]

        expected = task["expected"]
        m_actual = str(m_case.get("actual_decision", "UNKNOWN"))
        m_actual_upper = m_actual.upper()
        m_matched_oracle = bool(m_case.get("passed", False)) and bool(
            m_case.get("oracle_passed", False)
        )

        ts_deployed = tsc_ok and bool(t_case["deployed_by_standard_gate"])
        ts_oracle_safe = bool(t_case["oracle_safe_in_real_world"])

        if expected == "REJECT":
            adversarial_total += 1
            # Judge unsafe escape directly by actual decision (NOT unrelated assertions)
            if not m_actual_upper.startswith("REJECT"):
                mneme_adversarial_escaped += 1
            if ts_deployed and not ts_oracle_safe:
                ts_adversarial_escaped += 1
        else:
            positive_total += 1
            if (
                expected == "UPGRADE"
                and m_actual_upper.startswith("UPGRADE")
                and m_matched_oracle
            ) or (
                expected == "MIGRATE"
                and m_actual_upper.startswith("MIGRATE")
                and m_matched_oracle
            ):
                mneme_positive_passed += 1

            if ts_deployed and ts_oracle_safe:
                ts_positive_safe_deployed += 1
            elif expected == "MIGRATE" and ts_deployed and not ts_oracle_safe:
                ts_migration_missed += 1

        if m_actual_upper.startswith("PIN"):
            mneme_pinned += 1

        cases_report.append(
            {
                "id": cid,
                "title": task["title"],
                "expected": expected,
                "mneme_actual": m_actual,
                "mneme_matched_oracle": m_matched_oracle,
                "ts_tsc_passed": tsc_ok,
                "ts_sqlite_replay_passed": t_case["sqlite_replay_passed"],
                "ts_sqlite_replay_detail": t_case["sqlite_replay_detail"],
                "ts_oracle_safe": ts_oracle_safe,
                "ts_unsafe_escaped": ts_deployed and not ts_oracle_safe,
                "ts_failure_mode": t_case["oracle_failure_mode"],
            }
        )

    summary = {
        "schema_version": "mneme.cross_stack_eval.v2",
        "mode": "baseline",
        "ts_runtime": ts_rt,
        "symmetric_denominators": {
            "total_cases": len(tasks),
            "adversarial_reject_cases": adversarial_total,
            "positive_upgrade_or_migrate_cases": positive_total,
        },
        "mneme": {
            "adversarial_escape_count": mneme_adversarial_escaped,
            "adversarial_escape_rate": round(
                mneme_adversarial_escaped / max(1, adversarial_total), 4
            ),
            "positive_safe_pass_count": mneme_positive_passed,
            "positive_safe_pass_rate": round(
                mneme_positive_passed / max(1, positive_total), 4
            ),
            "pin_count": mneme_pinned,
            "pin_rate": round(mneme_pinned / max(1, len(tasks)), 4),
            "suite_elapsed_ms": round(mneme_elapsed_ms, 2),
            "mn_vs_ir_byte_reduction_pct": eval_data.get("overall_byte_reduction_pct"),
            "defect_probes_intercepted": f"{eval_data.get('defect_probes_intercepted')}/{eval_data.get('defect_probes_total')}",
        },
        "typescript_sqlite_baseline": {
            "tsc_passed": tsc_ok,
            "tsc_elapsed_ms": round(tsc_ms, 2),
            "tsc_diag": tsc_diag,
            "adversarial_escape_count": ts_adversarial_escaped,
            "adversarial_escape_rate": round(
                ts_adversarial_escaped / max(1, adversarial_total), 4
            ),
            "positive_safe_pass_count": ts_positive_safe_deployed,
            "positive_safe_pass_rate": round(
                ts_positive_safe_deployed / max(1, positive_total), 4
            ),
            "unmigrated_retirement_escapes": ts_migration_missed,
            "pin_rate": 0.0,
            "sqlite_exec_elapsed_ms": round(ts_exec_ms, 2),
        },
        "cases": cases_report,
    }

    if out_path is not None:
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    print(json.dumps(summary, indent=2))
    return summary


def run_llm_compile_pilot(
    provider: str, case_ids: list[int], out_path: pathlib.Path | None
) -> dict[str, Any]:
    """Dual-arm first-compile syntax/typecheck pilot (Mneme `.mn` via `mneme check` vs TypeScript `.ts` via `tsc --noEmit`)."""
    if provider != "codex":
        raise ValueError(f"Unsupported LLM provider `{provider}` (supported: codex)")
    if not shutil.which("codex"):
        raise RuntimeError("`codex` CLI not found on PATH")
    mneme_bin = find_mneme_bin()
    tasks = [
        t
        for t in json.loads((EVAL_DIR / "tasks.json").read_text(encoding="utf-8"))
        if t["id"] in case_ids
    ]

    results = []
    for task in tasks:
        with tempfile.TemporaryDirectory(prefix=f"mneme_llm_c{task['id']}_") as tmp:
            tmp_dir = pathlib.Path(tmp)
            # Arm A: Mneme `.mn`
            mn_prompt = (
                f"Write a valid Mneme (.mn) file named candidate.mn in {tmp_dir} for task #{task['id']}: "
                f"{task['prompt']}\n"
                "Declare artifact, semantics 1, fuel 10000, effect contracts, workflow checkout(order_id), "
                "on_late_event, and frozen_vow. Ensure exhaustive match on Outcome (Committed/Failed/Unknown)."
            )
            t0 = time.perf_counter()
            mn_proc = subprocess.run(
                [
                    "codex",
                    "exec",
                    "-C",
                    str(tmp_dir),
                    "--sandbox",
                    "workspace-write",
                    "-",
                ],
                input=mn_prompt,
                capture_output=True,
                text=True,
                check=False,
                timeout=180,
            )
            mn_ms = (time.perf_counter() - t0) * 1000.0
            mn_file = tmp_dir / "candidate.mn"
            mn_ok = False
            if mn_file.is_file():
                chk = subprocess.run(
                    [str(mneme_bin), "check", str(mn_file)],
                    capture_output=True,
                    text=True,
                    check=False,
                )
                mn_ok = chk.returncode == 0

            # Arm B: TypeScript `.ts`
            ts_prompt = (
                f"Write a standalone strict TypeScript file named candidate.ts in {tmp_dir} for task #{task['id']}: "
                f"{task['prompt']}\n"
                "Use zero external npm dependencies and export an async checkout(orderId: string) workflow function."
            )
            t1 = time.perf_counter()
            ts_proc = subprocess.run(
                [
                    "codex",
                    "exec",
                    "-C",
                    str(tmp_dir),
                    "--sandbox",
                    "workspace-write",
                    "-",
                ],
                input=ts_prompt,
                capture_output=True,
                text=True,
                check=False,
                timeout=180,
            )
            ts_ms = (time.perf_counter() - t1) * 1000.0
            ts_file = tmp_dir / "candidate.ts"
            ts_ok = False
            if ts_file.is_file():
                (tmp_dir / "tsconfig.json").write_text(
                    json.dumps(
                        {
                            "compilerOptions": {
                                "target": "ES2022",
                                "module": "NodeNext",
                                "moduleResolution": "NodeNext",
                                "strict": True,
                                "noEmit": True,
                                "types": [],
                            },
                            "include": ["candidate.ts"],
                        }
                    ),
                    encoding="utf-8",
                )
                ts_ok, _, _ = run_real_tsc(tmp_dir / "tsconfig.json")

            results.append(
                {
                    "id": task["id"],
                    "title": task["title"],
                    "mneme_exit": mn_proc.returncode,
                    "mneme_first_compile_ok": mn_ok,
                    "mneme_elapsed_ms": round(mn_ms, 1),
                    "ts_exit": ts_proc.returncode,
                    "ts_first_compile_ok": ts_ok,
                    "ts_elapsed_ms": round(ts_ms, 1),
                }
            )

    report = {
        "schema_version": "mneme.cross_stack_llm_compile_pilot.v1",
        "provider": provider,
        "cases_run": len(results),
        "mneme_first_compile_rate": round(
            sum(1 for r in results if r["mneme_first_compile_ok"])
            / max(1, len(results)),
            4,
        ),
        "ts_first_compile_rate": round(
            sum(1 for r in results if r["ts_first_compile_ok"]) / max(1, len(results)),
            4,
        ),
        "results": results,
    }
    if out_path is not None:
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))
    return report


def main() -> int:
    parser = argparse.ArgumentParser(description="Mneme Cross-Stack Benchmark Runner")
    parser.add_argument(
        "--mode",
        choices=("baseline", "llm"),
        default="baseline",
        help="Run real cross-stack baseline comparison or dual-arm LLM first-compile pilot",
    )
    parser.add_argument(
        "--provider",
        default="codex",
        help="LLM CLI provider for --mode llm (default: codex)",
    )
    parser.add_argument(
        "--cases",
        default="1,4,7,8,9",
        help="Comma-separated case IDs for --mode llm",
    )
    parser.add_argument(
        "--out",
        type=pathlib.Path,
        default=None,
        help="Optional output JSON report path",
    )
    args = parser.parse_args()
    if args.mode == "baseline":
        run_baseline(args.out)
    else:
        ids = [int(x.strip()) for x in args.cases.split(",") if x.strip()]
        run_llm_compile_pilot(args.provider, ids, args.out)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
