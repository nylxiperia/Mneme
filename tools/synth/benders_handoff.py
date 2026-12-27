#!/usr/bin/env python3
"""
Mneme Offline Synthesis & Adversarial Audit Tool (PySAT RC2 + Z3).

Drives the pure-Rust `mneme oracle` binary inside a Logic-Based Benders / MaxSAT-CEGAR loop
to find the PROVABLY GLOBALLY MINIMUM sufficient handoff transfer/capability set over large
catalogs (e.g. 20-40 capabilities, 2^20..2^40 subsets) while keeping Python 100% OUTSIDE the TCB!

Safety guarantees:
1. Monotone upward-closure cut strengthening via inclusion-maximal losing supersets `L`:
     clause = OR_{q not in L} x_q
2. Never learns a cut when the Rust oracle returns `SolverBudgetExceeded` (fail-closed!).
3. Every final winning candidate is already N3-certified inside the Rust oracle.
4. Optional `--z3-audit-n1` runs a Z3 symbolic SMT proof check of N1 Max-Plus envelope equivalence
   for rectangular caps on bounded-horizon 2D additive games.
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
import time
import tomllib
from pathlib import Path

from pysat.examples.rc2 import RC2
from pysat.formula import WCNF


class RustOracle:
    """Persistent stdin/stdout JSON bridge to `mneme oracle <contract.toml>`."""

    def __init__(self, mneme_bin: Path, contract_path: Path, crash_cuts: bool = False):
        cmd = [str(mneme_bin), "oracle", str(contract_path)]
        if crash_cuts:
            cmd.append("--crash-cuts")
        self.proc = subprocess.Popen(
            cmd,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            encoding="utf-8",
            bufsize=1,
        )
        self.calls = 0

    def query(self, selection: list[bool]) -> dict:
        assert self.proc.stdin is not None and self.proc.stdout is not None
        self.calls += 1
        self.proc.stdin.write(json.dumps({"selection": selection}) + "\n")
        self.proc.stdin.flush()
        line = self.proc.stdout.readline()
        if not line:
            err = self.proc.stderr.read() if self.proc.stderr else ""
            raise RuntimeError(f"mneme oracle exited unexpectedly: {err}")
        return json.loads(line)

    def close(self) -> None:
        if self.proc.stdin:
            self.proc.stdin.close()
        self.proc.wait(timeout=5)


def synthesize_minimal_handoff_rc2(
    mneme_bin: Path,
    contract_path: Path,
    crash_cuts: bool = False,
    strengthen_cuts: bool = True,
) -> dict:
    spec = tomllib.loads(contract_path.read_text(encoding="utf-8"))
    catalog = spec.get("catalog", [])
    n = len(catalog)
    if n == 0:
        raise ValueError("Contract defines no [[catalog]] items to minimize.")

    costs = [int(item["cost"]) for item in catalog]
    ids = [str(item["id"]) for item in catalog]

    # Verify positive integer weights for RC2 soft clauses (0-cost items encoded as weight 1 with offset or free)
    wcnf = WCNF()
    for i, c in enumerate(costs):
        if c > 0:
            wcnf.append([-(i + 1)], weight=c)

    t0 = time.perf_counter()
    oracle = RustOracle(mneme_bin, contract_path, crash_cuts=crash_cuts)
    iterations = 0
    cuts_learned = 0

    try:
        while True:
            iterations += 1
            with RC2(wcnf) as rc2:
                model = rc2.compute()
                if model is None:
                    dt_ms = (time.perf_counter() - t0) * 1000.0
                    return {
                        "status": "INFEASIBLE",
                        "contract": spec.get("name", contract_path.stem),
                        "iterations": iterations,
                        "cuts_learned": cuts_learned,
                        "oracle_calls": oracle.calls,
                        "elapsed_ms": round(dt_ms, 2),
                    }
                pos_vars = {lit for lit in model if lit > 0}
                selection = [(i + 1) in pos_vars for i in range(n)]

            reply = oracle.query(selection)
            status = reply.get("status", "")
            if reply.get("feasible"):
                chosen_indices = [i for i, b in enumerate(selection) if b]
                dt_ms = (time.perf_counter() - t0) * 1000.0
                return {
                    "status": "OPTIMAL_CERTIFIED",
                    "contract": spec.get("name", contract_path.stem),
                    "catalog_size": n,
                    "search_space_subsets": 1 << n,
                    "chosen_indices": chosen_indices,
                    "chosen_ids": [ids[i] for i in chosen_indices],
                    "total_catalog_cost": sum(costs[i] for i in chosen_indices),
                    "worst_recovery_cost": reply.get("worst_primary_cost"),
                    "policy_nodes": reply.get("policy_nodes"),
                    "iterations": iterations,
                    "cuts_learned": cuts_learned,
                    "oracle_calls": oracle.calls,
                    "elapsed_ms": round(dt_ms, 2),
                }

            # P0-4: ONLY exact mathematical refutations (`Unsolvable` / `OverBudget`) may generate cuts!
            # Any budget exhaustion or error MUST fail closed immediately!
            if status not in {"Unsolvable", "OverBudget"}:
                dt_ms = (time.perf_counter() - t0) * 1000.0
                return {
                    "status": f"FAIL_CLOSED_{status or 'UNKNOWN_ERROR'}",
                    "contract": spec.get("name", contract_path.stem),
                    "iterations": iterations,
                    "oracle_calls": oracle.calls,
                    "elapsed_ms": round(dt_ms, 2),
                }

            # Strengthen losing subset `selection` into an inclusion-maximal losing superset `L`
            # (sound because `mneme-gate` enforces monotone refinement-only catalog semantics).
            losing = list(selection)
            if strengthen_cuts:
                omitted = sorted(
                    [i for i in range(n) if not losing[i]],
                    key=lambda idx: -costs[idx],
                )
                for idx in omitted:
                    trial = list(losing)
                    trial[idx] = True
                    r2 = oracle.query(trial)
                    if r2.get("status") in {"Unsolvable", "OverBudget"} and not r2.get(
                        "feasible"
                    ):
                        losing[idx] = True

            # Learn sound Logic Benders / Implicit Hitting Set cut: OR_{q not in L} x_q
            cut = [i + 1 for i in range(n) if not losing[i]]
            if not cut:
                dt_ms = (time.perf_counter() - t0) * 1000.0
                return {
                    "status": "PROVEN_IMPOSSIBLE_EVEN_WITH_ALL_ITEMS",
                    "contract": spec.get("name", contract_path.stem),
                    "iterations": iterations,
                    "cuts_learned": cuts_learned,
                    "oracle_calls": oracle.calls,
                    "elapsed_ms": round(dt_ms, 2),
                }
            wcnf.append(cut)
            cuts_learned += 1
    finally:
        oracle.close()


def z3_audit_n1_envelope_soundness() -> dict:
    """Symbolic SMT proof via Z3 that for arbitrary 2D non-negative path costs and rectangular cap C,
    (r1 + f <= C and r2 + f <= C)  <==>  (max(r1, r2) + f <= C)
    AND proves why non-rectangular cap (x + y <= C) BREAKS the equivalence (F6 witness)!"""
    import z3

    r1_0, r1_1, r2_0, r2_1, f0, f1, c0, c1 = z3.Ints("r1_0 r1_1 r2_0 r2_1 f0 f1 c0 c1")
    nonneg = z3.And(
        r1_0 >= 0, r1_1 >= 0, r2_0 >= 0, r2_1 >= 0, f0 >= 0, f1 >= 0, c0 >= 0, c1 >= 0
    )
    m0 = z3.If(r1_0 >= r2_0, r1_0, r2_0)
    m1 = z3.If(r1_1 >= r2_1, r1_1, r2_1)

    both_hold = z3.And(
        r1_0 + f0 <= c0, r1_1 + f1 <= c1, r2_0 + f0 <= c0, r2_1 + f1 <= c1
    )
    env_holds = z3.And(m0 + f0 <= c0, m1 + f1 <= c1)

    s1 = z3.Solver()
    s1.add(nonneg, both_hold != env_holds)
    n1_rect_proved = s1.check() == z3.unsat

    # Check F6: non-rectangular cap (x + y <= c0) produces a concrete counterexample!
    s2 = z3.Solver()
    both_diag = z3.And((r1_0 + f0) + (r1_1 + f1) <= c0, (r2_0 + f0) + (r2_1 + f1) <= c0)
    env_diag = (m0 + f0) + (m1 + f1) <= c0
    s2.add(nonneg, both_diag, z3.Not(env_diag))
    f6_cex = None
    if s2.check() == z3.sat:
        m = s2.model()
        f6_cex = {str(v): m[v].as_long() for v in [r1_0, r1_1, r2_0, r2_1, f0, f1, c0]}

    return {
        "n1_rectangular_equivalence_proved_unsat_diff": n1_rect_proved,
        "f6_non_rectangular_counterexample": f6_cex,
    }


def main() -> int:
    ap = argparse.ArgumentParser(
        description="Mneme PySAT RC2 Logic Benders + Z3 Auditor"
    )
    ap.add_argument("--mneme-bin", type=Path, help="Path to compiled `mneme` binary")
    ap.add_argument(
        "--contract", type=Path, help="Path to TOML contract with [[catalog]]"
    )
    ap.add_argument("--crash-cuts", action="store_true")
    ap.add_argument("--no-strengthen", action="store_true")
    ap.add_argument("--z3-audit-n1", action="store_true")
    args = ap.parse_args()

    out = {}
    if args.z3_audit_n1:
        out["z3_audit"] = z3_audit_n1_envelope_soundness()
    if args.contract:
        if not args.mneme_bin:
            ap.error("--mneme-bin is required when --contract is given")
        out["benders_synthesis"] = synthesize_minimal_handoff_rc2(
            args.mneme_bin,
            args.contract,
            crash_cuts=args.crash_cuts,
            strengthen_cuts=not args.no_strengthen,
        )
    print(json.dumps(out, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
