"""Comprehensive tests for AXIOM (Lean 4 Bridge) + P vs NP Formal Truth World."""

import json
import subprocess
import sys
import unittest
from pathlib import Path

from axiom import (
    CONSTRUCTIVE_AXIOMS,
    LeanBridge,
    discover_theorems,
    emit_obligation,
    to_meridian_observations,
)
from meridian import MeridianAI, WorldKernel, load_world
from meridian.mcp_server import handle_tool

ROOT = Path(__file__).resolve().parent.parent
LEAN_ROOT = ROOT / "lean"
PVSNP_WORLD = ROOT / "examples" / "p_vs_np_world.json"


class AxiomAndPvsNPTests(unittest.TestCase):
    def test_discover_theorems_and_obligation_emission(self):
        src = (LEAN_ROOT / "PvsNP" / "Foundations.lean").read_text("utf-8")
        thms = discover_theorems(src)
        self.assertIn("PvsNP.P_subset_NP", thms)
        self.assertIn("PvsNP.NPComplete_in_P_iff_P_eq_NP", thms)
        self.assertIn("PvsNP.P_eq_NP_implies_NP_eq_coNP", thms)

        ob = emit_obligation(
            "p_neq_np_target",
            "∀ S : PvsNP.PolySystem, ¬ PvsNP.P_eq_NP S",
            imports=["PvsNP.Foundations"],
            context_comment="Open Millennium Prize target generated from MERIDIAN split.",
        )
        self.assertIn("theorem p_neq_np_target", ob)
        self.assertIn("sorry", ob)

    def test_p_vs_np_finite_world_all_engines_and_anti_hallucination(self):
        with MeridianAI(PVSNP_WORLD) as ai:
            # Before any observations, P ≠ NP MUST remain AMBIGUOUS_SPLIT (never hallucinated!)
            c_open = ai.verify_claim({"not": "p_eq_np"})
            self.assertEqual(c_open["verdict"], "AMBIGUOUS_SPLIT")
            self.assertFalse(c_open["assertable"])

            # Universal safety gate:
            # - formalize_lean_lemma is ALWAYS safe (safe_if: true)
            self.assertTrue(ai.vet_action("formalize_lean_lemma")["permitted"])
            # - publish_naive_diag is BLOCKED because tech_relativizes could be True!
            v_diag = ai.vet_action("publish_naive_diag")
            self.assertFalse(v_diag["permitted"])
            self.assertTrue(v_diag["unsafe_counterexample"]["tech_relativizes"])

            # Observe OWF existence (standard crypto assumption) -> RIFT deduces P ≠ NP!
            ai.ingest_observation("assume_owf_hardness", True, source="crypto_consensus")
            c_after_owf = ai.verify_claim({"not": "p_eq_np"})
            self.assertEqual(c_after_owf["verdict"], "CERTIFIED_TRUE")
            self.assertTrue(c_after_owf["assertable"])

            # Now test barrier conflict detection via KEEL:
            # Suppose a draft claims proof_valid=True AND tech_relativizes=True -> CONTRADICTION!
            ai.ingest_observation("check_proof_validity", True, source="ai_proof_draft")
            ai.ingest_observation("test_bgs_oracle", True, source="peer_reviewed_complexity")
            cert = ai.kernel.certify(criterion="minimax_regret")
            self.assertEqual(cert["epistemic_status"], "repaired")
            # Peer-reviewed BGS barrier (weight 20) MUST defeat ai_proof_draft (weight 2)!
            self.assertEqual(cert["repair"]["min_cost"], 2)
            self.assertEqual(cert["truths"]["proof_candidate_viable"]["answer"]["status"], "false")

            # PRISM causal minimal redesign to make a blocked strategy viable:
            ctrl = ai.kernel.causal_control(goal="strategy_viable", evidence={"strategy_viable": False})
            self.assertEqual(ctrl["status"], "controllable")
            self.assertEqual(ctrl["min_cost"], 6)

            # EPOCH detects the relativizing branch trap state & finds safe path to lean_verified!
            self.assertEqual(cert["temporal"]["shortest_safe_plan_EF_goal"]["actions"], [
                "check_barriers",
                "draft_nonrelativizing_lemma",
                "verify_in_lean4",
            ])
            self.assertEqual(cert["temporal"]["trap_free_controller"]["status"], "winning")

            # CONCORD aggregates expert rankings without paradox
            self.assertIn("formalize_lean_lemma", cert["concord"]["rank_aggregation"]["kemeny_winners"])

    def test_live_lean4_kernel_verification_and_anti_cheat(self):
        bridge = LeanBridge()
        if not bridge.available():
            self.skipTest("Lean 4 binary not installed in this environment")

        # 1. Verify ALL 11 real Lean 4 P vs NP truth files!
        reports = bridge.verify_library(LEAN_ROOT)
        self.assertEqual(len(reports), 11)
        total_verified = 0
        for rep in reports:
            self.assertTrue(
                rep.verified,
                msg=f"{rep.source_name} failed Lean 4 verification: {rep.to_dict()}",
            )
            self.assertEqual(rep.status, "verified")
            self.assertEqual(rep.rejected_theorems, [])
            total_verified += len(rep.verified_theorems)
        # Ensure we verified the complete corpus of 92 real infinite-domain theorems
        self.assertGreaterEqual(total_verified, 92)

        # 2. Anti-Cheat Test A: `sorry` MUST BE REJECTED!
        sorry_src = """
theorem fake_p_neq_np : False := by
  sorry
"""
        r_sorry = bridge.verify_source(sorry_src)
        self.assertFalse(r_sorry.verified)
        self.assertEqual(r_sorry.status, "rejected_axioms")
        self.assertIn("sorryAx", r_sorry.theorems[0].unauthorized_axioms)

        # 3. Anti-Cheat Test B: Sneaky custom `axiom` MUST BE REJECTED!
        cheat_src = """
axiom fake_magic : False
theorem sneaky_theorem : False := fake_magic
"""
        r_cheat = bridge.verify_source(cheat_src)
        self.assertFalse(r_cheat.verified)
        self.assertEqual(r_cheat.status, "rejected_axioms")
        self.assertIn("fake_magic", r_cheat.theorems[0].unauthorized_axioms)

        # 4. Anti-Cheat Test C: Constructive mode MUST reject Classical.choice!
        classical_src = """
theorem uses_em (P : Prop) : P ∨ ¬ P := Classical.em P
"""
        r_classical_std = bridge.verify_source(classical_src)
        self.assertTrue(r_classical_std.verified)
        c_bridge = LeanBridge(allowed_axioms=CONSTRUCTIVE_AXIOMS)
        r_classical_strict = c_bridge.verify_source(classical_src)
        self.assertFalse(r_classical_strict.verified)
        self.assertIn("Classical.choice", r_classical_strict.theorems[0].unauthorized_axioms)

        # 5. Unverified/sorry reports must NEVER become MERIDIAN observations!
        obs_blocked = to_meridian_observations(r_sorry, {"fake_p_neq_np": "check_proof_validity"})
        self.assertEqual(obs_blocked, [])

        # 6. Full MeridianAI + MCP + CLI live Lean 4 audit on P vs NP world!
        spec = load_world(PVSNP_WORLD)
        desc = handle_tool(spec, "world_describe", {})
        self.assertTrue(desc["lean_formal_enabled"])

        mcp_audit = handle_tool(spec, "lean_audit_library", {})
        self.assertTrue(mcp_audit["combined_soundness"])
        self.assertEqual(mcp_audit["lean_kernel_status"], "verified")
        self.assertIn("PvsNP.Boolean.phpCNF_unsat", mcp_audit["verified_theorems"])
        self.assertIn(
            "PvsNP.Barriers.valid_p_neq_np_strategy_must_bypass_all_barriers",
            mcp_audit["verified_theorems"],
        )

        # Verify `meridian lean-audit` CLI works end-to-end
        proc = subprocess.run(
            [sys.executable, "-m", "meridian", "lean-audit", str(PVSNP_WORLD)],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=True,
        )
        cli_out = json.loads(proc.stdout)
        self.assertTrue(cli_out["combined_soundness"])
        self.assertGreaterEqual(cli_out["verified_theorems_count"], 30)


if __name__ == "__main__":
    unittest.main()
