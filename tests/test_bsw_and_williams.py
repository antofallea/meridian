"""Tests for Concrete Ben-Sasson–Wigderson Theorem 3.3 & Williams Branching SAT."""

import json
import subprocess
import sys
import unittest
from pathlib import Path

from axiom import LeanBridge
from meridian.williams_sat import (
    benchmark_williams_3sat,
    branch_sat,
    cnf_to_rift_satisfiable,
    random_k_cnf,
    verify_cnf_assignment,
)

ROOT = Path(__file__).resolve().parent.parent
LEAN_ROOT = ROOT / "lean"


class BSWAndWilliamsTests(unittest.TestCase):
    def test_williams_branch_sat_exact_agreement_with_rift_robdd_on_60_random_3cnfs(self):
        # Exhaustively cross-check 60 random 3-CNF instances at the phase transition against exact RIFT ROBDD!
        for seed in range(60):
            n = 7 if seed < 30 else 8
            m = int(round(n * 4.26))
            cnf = random_k_cnf(n, m, k=3, seed=100 + seed)
            res = branch_sat(cnf, num_vars=n)
            robdd_sat = cnf_to_rift_satisfiable(cnf, n)
            self.assertEqual(res.satisfiable, robdd_sat, msg=f"mismatch on seed={seed}")
            if res.satisfiable:
                self.assertIsNotNone(res.assignment)
                self.assertTrue(verify_cnf_assignment(cnf, res.assignment))

    def test_williams_exponential_speedup_over_brute_force_and_cli(self):
        # At n=16 (2^16 = 65,536 brute force assignments), Williams clause-branching must beat 2^n by > 100x!
        bench = benchmark_williams_3sat(num_vars=16, trials=10, seed=42)
        self.assertEqual(bench["brute_force_2_pow_n"], 65536)
        self.assertGreater(bench["avg_speedup_over_brute_force"], 100.0)
        self.assertEqual(bench["robdd_mismatches"], 0)

        proc = subprocess.run(
            [sys.executable, "-m", "meridian", "williams-bench", "--vars", "14", "--trials", "6"],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=True,
        )
        cli_out = json.loads(proc.stdout)
        self.assertGreater(cli_out["avg_speedup_over_brute_force"], 40.0)

    def test_bsw_theorem_3_3_and_williams_lean4_verified(self):
        bridge = LeanBridge()
        if not bridge.available():
            self.skipTest("Lean 4 binary not installed in this environment")

        reports = bridge.verify_library(
            LEAN_ROOT,
            targets=[
                LEAN_ROOT / "PvsNP" / "BSWTradeoff.lean",
                LEAN_ROOT / "PvsNP" / "WilliamsMethod.lean",
            ],
        )
        self.assertEqual(len(reports), 2)
        for rep in reports:
            self.assertTrue(rep.verified, msg=f"{rep.source_name}: {rep.to_dict()}")

        bsw_thms = set(reports[0].verified_theorems)
        self.assertIn("PvsNP.BSW.resTree_refutation_implies_unsat", bsw_thms)
        self.assertIn("PvsNP.BSW.bsw_tree_width_size_tradeoff", bsw_thms)
        self.assertIn("PvsNP.BSW.bsw_tree_exponential_size_lower_bound", bsw_thms)

        wil_thms = set(reports[1].verified_theorems)
        self.assertIn("PvsNP.Williams.branchSAT_sound", wil_thms)
        self.assertIn("PvsNP.Williams.branchSAT_complete", wil_thms)
        self.assertIn("PvsNP.Williams.branchSAT_iff_satisfiable", wil_thms)
        self.assertIn("PvsNP.Williams.branchCircuitSAT_iff_satisfiable", wil_thms)
        self.assertIn("PvsNP.Williams.branching_3_beats_4", wil_thms)
        self.assertIn("PvsNP.Williams.branching_7_beats_8", wil_thms)


if __name__ == "__main__":
    unittest.main()
