#!/usr/bin/env python3
"""Run all reproducible Python verification scripts for Paper 1 and Paper 2."""

import os
import subprocess
import sys
import time

SCRIPTS = [
    # Paper 1: Topological Genus Barrier
    "genus_exact_weingarten.py",
    "genus_ribbon_and_expanders.py",
    "genus_finite_d_mc.py",
    "dehn_commutator_area.py",
    # Paper 2: Multi-Cut Hankel-Rank Lower Bounds
    "commutator_rank_full_audit.py",
    "multicut_algebra_exp.py",
    "verify_multicut_theorems.py",
    "multiparty_tensor_exp.py",
    "verify_multiparty_theorems.py",
]


def main() -> int:
    exp_dir = os.path.dirname(os.path.abspath(__file__))
    failures = []
    t0_all = time.perf_counter()

    for script in SCRIPTS:
        path = os.path.join(exp_dir, script)
        t0 = time.perf_counter()
        proc = subprocess.run(
            [sys.executable, path],
            cwd=exp_dir,
            capture_output=True,
            text=True,
        )
        dt = time.perf_counter() - t0
        status = "PASS" if proc.returncode == 0 else f"FAIL (exit={proc.returncode})"
        print(f"[{status}] {script:<34} ({dt:5.2f}s)")
        if proc.returncode != 0:
            failures.append((script, proc.stdout, proc.stderr))

    total = time.perf_counter() - t0_all
    print(f"\nCompleted {len(SCRIPTS)} scripts in {total:.2f}s — {len(SCRIPTS) - len(failures)}/{len(SCRIPTS)} passed.")
    if failures:
        for script, out, err in failures:
            print(f"\n--- FAILURE: {script} ---")
            if out:
                print(out[-1500:])
            if err:
                print(err[-1500:])
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
