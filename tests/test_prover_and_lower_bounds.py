"""Live Lean 4 tests for Exponential PARITY Lower Bounds, Time Hierarchy & Autonomous Prover."""

import json
import subprocess
import sys
import unittest
from pathlib import Path

from axiom import AxiomProver, LeanBridge, ProofObligation, extract_lean_tactics
from meridian import load_world
from meridian.mcp_server import handle_tool
from meridian.stress_test import run_p_vs_np_stress_test

ROOT = Path(__file__).resolve().parent.parent
LEAN_ROOT = ROOT / "lean"
PVSNP_WORLD = ROOT / "examples" / "p_vs_np_world.json"


class ProverAndLowerBoundsTests(unittest.TestCase):
    def setUp(self):
        if not LeanBridge().available():
            self.skipTest("Lean 4 binary not installed in this environment")

    def test_exponential_parity_and_time_hierarchy_verified_in_lean4(self):
        bridge = LeanBridge()
        reports = bridge.verify_library(
            LEAN_ROOT,
            targets=[
                LEAN_ROOT / "PvsNP" / "CircuitLowerBounds.lean",
                LEAN_ROOT / "PvsNP" / "Diagonalization.lean",
            ],
        )
        self.assertEqual(len(reports), 2)
        for rep in reports:
            self.assertTrue(rep.verified, msg=f"{rep.source_name}: {rep.to_dict()}")

        cb_theorems = set(reports[0].verified_theorems)
        self.assertIn("PvsNP.CircuitLowerBounds.parity_dnf_exponential_lower_bound", cb_theorems)
        self.assertIn("PvsNP.CircuitLowerBounds.parity_cnf_exponential_lower_bound", cb_theorems)

        diag_theorems = set(reports[1].verified_theorems)
        self.assertIn("PvsNP.Diagonalization.cantor_diagonal_separation", diag_theorems)
        self.assertIn("PvsNP.Diagonalization.time_hierarchy_separation", diag_theorems)
        self.assertIn("PvsNP.Diagonalization.strict_class_separation", diag_theorems)

    def test_autonomous_prover_discovers_proofs_and_blocks_cheats(self):
        prover = AxiomProver(lean_root=LEAN_ROOT)

        # 1. Autonomous proof importing our verified PvsNP library!
        ob_p_in_conp = ProofObligation(
            name="auto_parity_dnf_n4_at_least_8",
            statement=(
                "∀ d : PvsNP.CircuitLowerBounds.DNF, "
                "(∀ a, PvsNP.CircuitLowerBounds.evalDNF a d = PvsNP.CircuitLowerBounds.parity 4 a) → "
                "8 ≤ d.length"
            ),
            imports=("PvsNP.CircuitLowerBounds",),
            hint_tactics=(
                "intro d hc; simpa using PvsNP.CircuitLowerBounds.parity_dnf_exponential_lower_bound 4 (by omega) d hc",
            ),
        )
        res = prover.prove(ob_p_in_conp, max_attempts=4)
        self.assertTrue(res.proved, msg=res.to_dict())
        self.assertEqual(res.status, "proved")
        self.assertEqual(res.rejected_cheats, 0)

        # 2. Purely autonomous symbolic proof (ZERO hints!) over infinite Nat domain
        ob_auto = ProofObligation(
            name="auto_poly_sum_monotone",
            statement="∀ a b c : Nat, a ≤ b → a + c ≤ b + c",
        )
        res_auto = prover.prove(ob_auto, max_attempts=10)
        self.assertTrue(res_auto.proved, msg=res_auto.to_dict())
        self.assertIn("main", res_auto.strata_branches)

        # 3. Anti-cheat + Iterative Error-Guided Recovery:
        #    Step 1 tries `sorry` (MUST be blocked as rejected_cheats=1!),
        #    Step 2 tries invalid tactic `rfl` (fails cleanly & retracts STRATA branch),
        #    Step 3 recovers after inspecting Lean 4 error diagnostics!
        def adversarial_proposer(ob, attempts, retrieved):
            if len(attempts) == 0:
                return ("cheat_sorry", "sorry")
            if len(attempts) == 1:
                return ("bad_rfl", "rfl")
            if len(attempts) == 2:
                return ("repaired_omega", "intro n; omega")
            return None

        ob_repair = ProofObligation(
            name="auto_repaired_bound",
            statement="∀ n : Nat, n ≤ n + 1",
        )
        res_rep = prover.prove(ob_repair, max_attempts=5, proposer=adversarial_proposer)
        self.assertTrue(res_rep.proved, msg=res_rep.to_dict())
        self.assertEqual(res_rep.rejected_cheats, 1)
        self.assertEqual(len(res_rep.attempts), 3)
        self.assertEqual(res_rep.attempts[0].status, "rejected_axioms")
        self.assertEqual(res_rep.attempts[1].status, "failed")
        self.assertEqual(res_rep.attempts[2].status, "verified")

    def test_autonomous_curriculum_and_zero_hallucination_on_unprovable(self):
        prover = AxiomProver(lean_root=LEAN_ROOT)

        # Multi-lemma curriculum where Lemma 1 feeds Lemma 2 via LemmaMemory!
        curriculum = [
            ProofObligation(
                name="helper_double_ge",
                statement="∀ n : Nat, n ≤ 2 * n",
            ),
            ProofObligation(
                name="corollary_triple_ge",
                statement="∀ n : Nat, n ≤ 2 * n + 1",
            ),
        ]
        cur_res = prover.prove_curriculum(curriculum, max_attempts_per_goal=10)
        self.assertTrue(cur_res["all_proved"], msg=cur_res)
        self.assertEqual(cur_res["proved_count"], 2)
        self.assertIn("MeridianProved.helper_double_ge", cur_res["verified_lemmas"])
        self.assertIn("MeridianProved.corollary_triple_ge", cur_res["verified_lemmas"])

        # Zero-Hallucination Refusal on a FALSE / UNPROVABLE statement!
        ob_false = ProofObligation(
            name="impossible_contradiction",
            statement="∀ n : Nat, n = n + 1",
        )
        res_false = prover.prove(ob_false, max_attempts=6)
        self.assertFalse(res_false.proved)
        self.assertEqual(res_false.status, "unproven")
        self.assertIsNone(res_false.proof_source)

    def test_mcp_and_cli_auto_prove(self):
        spec = load_world(PVSNP_WORLD)
        mcp_res = handle_tool(
            spec,
            "lean_auto_prove",
            {
                "name": "mcp_auto_comm",
                "statement": "∀ a b : Nat, a + b = b + a",
                "max_attempts": 10,
            },
        )
        self.assertEqual(mcp_res["verdict"], "LEAN4_AUTONOMOUSLY_PROVED")
        self.assertTrue(mcp_res["proved"])

        proc = subprocess.run(
            [
                sys.executable,
                "-m",
                "meridian",
                "prove",
                str(PVSNP_WORLD),
                "--name",
                "cli_auto_le",
                "--statement",
                "∀ a : Nat, a ≤ a + 2",
                "--max-attempts",
                "10",
            ],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=True,
        )
        cli_out = json.loads(proc.stdout)
        self.assertEqual(cli_out["verdict"], "LEAN4_AUTONOMOUSLY_PROVED")
        self.assertTrue(cli_out["proved"])

    def test_cook_levin_decision_trees_proof_width_and_williams_gct_stress_test(self):
        # 1. Verify extract_lean_tactics handles <think>, markdown fences, and `:= by`
        raw = "<think>reasoning</think>\n```lean4\ntheorem foo : True := by\n  trivial\n```"
        self.assertEqual(extract_lean_tactics(raw), "trivial")

        # 2. Verify new Lean 4 frontier modules (CookLevin, DecisionTrees, ProofWidth)
        bridge = LeanBridge()
        reports = bridge.verify_library(
            LEAN_ROOT,
            targets=[
                LEAN_ROOT / "PvsNP" / "DecisionTrees.lean",
                LEAN_ROOT / "PvsNP" / "CookLevin.lean",
                LEAN_ROOT / "PvsNP" / "ProofWidth.lean",
            ],
        )
        for rep in reports:
            self.assertTrue(rep.verified, msg=f"{rep.source_name}: {rep.to_dict()}")
        self.assertIn("PvsNP.DecisionTrees.parity_dt_depth_lower_bound", reports[0].verified_theorems)
        self.assertIn("PvsNP.DecisionTrees.dtToDNF_sound", reports[0].verified_theorems)
        self.assertIn("PvsNP.CookLevin.circuit_sat_iff_tseitin_3sat", reports[1].verified_theorems)
        self.assertIn("PvsNP.CookLevin.circuitTo3SAT_is_3cnf", reports[1].verified_theorems)
        self.assertIn("PvsNP.ProofWidth.restrictCNF_unsat_of_refutation", reports[2].verified_theorems)

        # 3. Full 12-engine Research Stress-Test on Williams Method + GCT + BGS Control!
        report = run_p_vs_np_stress_test(PVSNP_WORLD, run_lean=True, run_prover=True)
        self.assertEqual(report["lean_library_audit"]["verified_theorems_count"], 92)
        self.assertTrue(report["lean_library_audit"]["combined_soundness"])

        # Williams & GCT bypass all 3 barriers & pass FULCRUM safety, while `proof_valid` stays AMBIGUOUS_SPLIT!
        w = report["strategies"]["williams_algorithmic_method"]
        self.assertEqual(w["bypasses_all_three_barriers"], "true")
        self.assertTrue(w["action_vetted"]["permitted"])
        self.assertEqual(w["proof_valid_gate"], "AMBIGUOUS_SPLIT")
        self.assertFalse(w["proof_valid_assertable"])
        self.assertIn("williams_general_circuitsat_faster_than_brute_force", w["open_lean4_obligation"])

        gct = report["strategies"]["geometric_complexity_theory"]
        self.assertTrue(gct["action_vetted"]["permitted"])
        self.assertFalse(gct["proof_valid_assertable"])
        self.assertIn("gct_multiplicity_obstruction_perm_vs_det", gct["open_lean4_obligation"])

        # Naive relativizing diagonalization is CAUGHT by KEEL, BLOCKED by FULCRUM, diagnosed by PRISM!
        bad = report["strategies"]["naive_relativizing_control"]
        self.assertEqual(bad["epistemic_status"], "repaired")
        self.assertEqual(bad["proof_candidate_viable"], "false")
        self.assertFalse(bad["publish_naive_diag_permitted"])
        self.assertEqual(bad["prism_minimal_causal_redesign"]["min_cost"], 6)

        # Autonomous prover proves all 3 stepping-stone corollaries live!
        self.assertTrue(report["autonomous_prover_stepping_stones"]["all_proved"])
        self.assertEqual(report["autonomous_prover_stepping_stones"]["proved_count"], 3)


if __name__ == "__main__":
    unittest.main()
