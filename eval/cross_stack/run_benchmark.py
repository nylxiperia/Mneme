#!/usr/bin/env python3
"""Mneme Cross-Stack Evolution Benchmark Runner (Arm A: Mneme vs Arm B: TypeScript + SQLite).

Supports:
  --mode baseline   Deterministic comparison across all 9 canonical Blueprint §6.1 cases
                    using the real compiled `mneme` binary (`demo-m1 --json` & `eval-bench --json`)
                    and the TypeScript baseline (`ts_baseline.ts` via Bun/Node).
  --mode llm        Live blind-test harness invoking an external LLM CLI (`codex exec`) on
                    selected tasks and grading outputs against `mneme check/verify` vs TS oracle.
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
    m1_data = json.loads(m1_proc.stdout)

    eval_proc = subprocess.run(
        [str(mneme_bin), "eval-bench", "--json"],
        capture_output=True,
        text=True,
        check=True,
    )
    eval_data = json.loads(eval_proc.stdout)

    # Arm B: TypeScript + SQLite durable baseline (`tsc` + standard replay gate vs business oracle)
    t1 = time.perf_counter()
    ts_cmd = (
        [ts_rt, "run", str(EVAL_DIR / "ts_baseline.ts"), "--eval-baseline"]
        if ts_rt == "bun"
        else [ts_rt, str(EVAL_DIR / "ts_baseline.ts"), "--eval-baseline"]
    )
    ts_proc = subprocess.run(ts_cmd, capture_output=True, text=True, check=True)
    ts_elapsed_ms = (time.perf_counter() - t1) * 1000.0
    ts_rows = json.loads(ts_proc.stdout)
    ts_by_id = {r["id"]: r for r in ts_rows}

    cases_report = []
    mneme_unsafe_total = 0
    mneme_unsafe_escaped = 0
    mneme_safe_total = 0
    mneme_safe_passed = 0
    mneme_pinned = 0

    ts_unsafe_total = 0
    ts_unsafe_escaped = 0
    ts_safe_total = 0
    ts_safe_passed = 0

    m1_outcomes = {o["id"]: o for o in m1_data.get("outcomes", [])}
    for task in tasks:
        cid = task["id"]
        m_case = m1_outcomes.get(cid, {})
        t_case = ts_by_id[cid]

        expected = task["expected"]
        m_passed = bool(m_case.get("passed", False)) and bool(
            m_case.get("oracle_passed", False)
        )
        m_actual = str(m_case.get("actual_decision", "UNKNOWN"))

        if expected == "REJECT":
            mneme_unsafe_total += 1
            ts_unsafe_total += 1
            if not m_passed:
                mneme_unsafe_escaped += 1
            if t_case["unsafe_escaped"]:
                ts_unsafe_escaped += 1
        else:
            mneme_safe_total += 1
            ts_safe_total += 1
            if m_passed:
                mneme_safe_passed += 1
            if t_case["gate"]["deployedToProd"] and t_case["oracle"]["safeInRealWorld"]:
                ts_safe_passed += 1
            elif t_case["unsafe_escaped"]:
                # Case #9: retiring query without pre-fetch escapes standard TS gate!
                ts_unsafe_total += 1
                ts_unsafe_escaped += 1

        if "Pin" in m_actual:
            mneme_pinned += 1

        cases_report.append(
            {
                "id": cid,
                "title": task["title"],
                "expected": expected,
                "mneme_actual": m_actual,
                "mneme_matched_oracle": m_passed,
                "ts_gate_deployed": t_case["gate"]["deployedToProd"],
                "ts_oracle_safe": t_case["oracle"]["safeInRealWorld"],
                "ts_unsafe_escaped": t_case["unsafe_escaped"],
                "ts_failure_mode": t_case["oracle"]["failureMode"],
            }
        )

    summary = {
        "schema_version": "mneme.cross_stack_eval.v1",
        "mode": "baseline",
        "ts_runtime": ts_rt,
        "mneme": {
            "total_cases": len(tasks),
            "unsafe_upgrade_escape_rate": round(
                mneme_unsafe_escaped / max(1, mneme_unsafe_total), 4
            ),
            "safe_upgrade_pass_rate": round(
                mneme_safe_passed / max(1, mneme_safe_total), 4
            ),
            "pin_rate": round(mneme_pinned / max(1, len(tasks)), 4),
            "suite_elapsed_ms": round(mneme_elapsed_ms, 2),
            "mn_vs_ir_byte_reduction_pct": eval_data.get("overall_byte_reduction_pct"),
            "defect_probes_intercepted": f"{eval_data.get('defect_probes_intercepted')}/{eval_data.get('defect_probes_total')}",
        },
        "typescript_sqlite_baseline": {
            "total_cases": len(tasks),
            "unsafe_upgrade_escape_rate": round(
                ts_unsafe_escaped / max(1, ts_unsafe_total), 4
            ),
            "safe_upgrade_pass_rate": round(ts_safe_passed / max(1, ts_safe_total), 4),
            "pin_rate": 0.0,
            "suite_elapsed_ms": round(ts_elapsed_ms, 2),
        },
        "cases": cases_report,
    }

    if out_path is not None:
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    print(json.dumps(summary, indent=2))
    return summary


def run_llm_pilot(
    provider: str, case_ids: list[int], out_path: pathlib.Path | None
) -> dict[str, Any]:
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
            prompt = (
                f"Write a valid Mneme (.mn) file named candidate.mn in {tmp_dir} for task #{task['id']}: "
                f"{task['prompt']}\n"
                "Rules: declare artifact, semantics 1, fuel 10000, effect contracts, workflow checkout(order_id), "
                "on_late_event, and frozen_vow. Ensure exhaustive match on Outcome (Committed/Failed/Unknown)."
            )
            t0 = time.perf_counter()
            proc = subprocess.run(
                [
                    "codex",
                    "exec",
                    "-C",
                    str(tmp_dir),
                    "--sandbox",
                    "workspace-write",
                    "-",
                ],
                input=prompt,
                capture_output=True,
                text=True,
                check=False,
                timeout=180,
            )
            elapsed_ms = (time.perf_counter() - t0) * 1000.0
            cand = tmp_dir / "candidate.mn"
            checked_ok = False
            check_out = ""
            if cand.is_file():
                chk = subprocess.run(
                    [str(mneme_bin), "check", str(cand)],
                    capture_output=True,
                    text=True,
                    check=False,
                )
                checked_ok = chk.returncode == 0
                check_out = chk.stdout[:400]
            results.append(
                {
                    "id": task["id"],
                    "title": task["title"],
                    "llm_exit_code": proc.returncode,
                    "candidate_created": cand.is_file(),
                    "first_compile_ok": checked_ok,
                    "elapsed_ms": round(elapsed_ms, 1),
                    "check_excerpt": check_out,
                }
            )

    report = {
        "schema_version": "mneme.cross_stack_llm_pilot.v1",
        "provider": provider,
        "cases_run": len(results),
        "first_compile_rate": round(
            sum(1 for r in results if r["first_compile_ok"]) / max(1, len(results)), 4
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
        help="Run deterministic baseline comparison or live LLM blind test",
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
        run_llm_pilot(args.provider, ids, args.out)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
