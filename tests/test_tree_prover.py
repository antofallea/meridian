"""Exhaustive live Lean 4 tests for Best-First & MCTS (PUCT) Multi-Step Tree-Search Prover."""

import json
import subprocess
import sys
import unittest
from pathlib import Path

from axiom import (
    CONSTRUCTIVE_AXIOMS,
    LeanBridge,
    ProofObligation,
    StepCandidate,
    TreeSearchProver,
    extract_step_candidates,
    goal_aware_step_policy,
    parse_unsolved_goals,
)
from meridian import load_world
from meridian.mcp_server import handle_tool

ROOT = Path(__file__).resolve().parent.parent
LEAN_ROOT = ROOT / "lean"
PVSNP_WORLD = ROOT / "examples" / "p_vs_np_world.json"


class TreeProverTests(unittest.TestCase):
    def test_parsers_and_candidate_extraction(self):
        raw_goals = """case left
P Q : Prop
hp : P
hq : Q
⊢ P

case right
P Q : Prop
hp : P
hq : Q
⊢ Q"""
        parsed = parse_unsolved_goals(raw_goals)
        self.assertEqual(parsed.num_goals, 2)
        self.assertEqual(parsed.active_case, "left")
        self.assertEqual(parsed.target, "P")
        self.assertIn(("P", "Prop"), parsed.hypotheses)
        self.assertIn(("Q", "Prop"), parsed.hypotheses)
        self.assertIn(("hp", "P"), parsed.hypotheses)
        self.assertIn(("hq", "Q"), parsed.hypotheses)

        llm_out = "<think>let's split</think>\n```lean4\n1. intro h\n2. constructor\n3. omega\n```"
        cands = extract_step_candidates(llm_out, max_k=3)
        self.assertEqual(cands, ["intro h", "constructor", "omega"])

    def test_multi_step_best_first_and_mcts_solve_non_trivial_goals(self):
        if not LeanBridge().available():
            self.skipTest("Lean 4 binary not installed in this environment")

        prover = TreeSearchProver(lean_root=LEAN_ROOT)

        # 1. Genuine multi-step First-Order Existential + Conjunction proof (cannot be solved in 1 step!)
        #    Must decompose: intros -> rcases hex with ⟨w, hw⟩ -> rcases hw -> refine ⟨w, ?_⟩ -> constructor -> exact
        ob_fol = ProofObligation(
            name="tree_multi_step_fol_exists",
            statement="∀ (α : Type) (P Q : α → Prop), (∃ x : α, P x ∧ Q x) → (∃ x : α, Q x ∧ P x)",
        )
        for mode in ("best_first", "mcts"):
            res = prover.prove(ob_fol, mode=mode, max_expansions=24, max_depth=8, branch_factor=10)
            self.assertTrue(res.proved, msg=f"mode={mode}: {res.to_dict()}")
            self.assertEqual(res.status, "proved")
            self.assertEqual(res.rejected_cheats, 0)
            self.assertGreaterEqual(len(res.proof_tactics), 3)
            self.assertTrue(set(res.axioms).issubset(CONSTRUCTIVE_AXIOMS))
            self.assertIn("main", res.strata_branches)

        # 2. Disjunction backtracking: `left` dead-ends on `P`, MCTS must backpropagate -1 and win via `right`!
        def or_branch_policy(obligation, node, retrieved):
            if node.depth == 0:
                return [StepCandidate("intros", 0.95, "test:intros")]
            if node.depth == 1:
                return [
                    StepCandidate("left", 0.95, "test:left_dead"),
                    StepCandidate("right", 0.80, "test:right_win"),
                ]
            return [StepCandidate("assumption", 0.95, "test:assumption")]

        ob_or = ProofObligation(
            name="tree_or_backtrack",
            statement="∀ (P Q : Prop), Q → (P ∨ Q)",
        )
        res_or = prover.prove(
            ob_or, mode="mcts", max_expansions=12, max_depth=5, branch_factor=4, policy=or_branch_policy
        )
        self.assertTrue(res_or.proved, msg=res_or.to_dict())
        self.assertIn("right", res_or.proof_tactics)

        # 3. Multi-step Bool case split!
        ob_bool = ProofObligation(
            name="tree_bool_split",
            statement="∀ b : Bool, (b && !b) = false",
        )
        res_bool = prover.prove(ob_bool, mode="best_first", max_expansions=16, max_depth=6)
        self.assertTrue(res_bool.proved, msg=res_bool.to_dict())

        # 4. Multi-step PvsNP library corollary using LemmaMemory + constructor split!
        prover.memory.record_verified(
            "PvsNP.P_subset_NP",
            "∀ (S : PvsNP.PolySystem) (L : PvsNP.Lang), PvsNP.InP S L → PvsNP.InNP S L",
        )
        prover.memory.record_verified(
            "PvsNP.P_subset_coNP",
            "∀ (S : PvsNP.PolySystem) (L : PvsNP.Lang), PvsNP.InP S L → PvsNP.InCoNP S L",
        )
        ob_p_both = ProofObligation(
            name="tree_P_subset_NP_inter_coNP",
            statement="∀ (S : PvsNP.PolySystem) (L : PvsNP.Lang), PvsNP.InP S L → (PvsNP.InNP S L ∧ PvsNP.InCoNP S L)",
            imports=("PvsNP.Foundations",),
        )
        res_p = prover.prove(ob_p_both, mode="best_first", max_expansions=18, max_depth=6, branch_factor=10)
        self.assertTrue(res_p.proved, msg=res_p.to_dict())
        self.assertGreaterEqual(len(res_p.proof_tactics), 2)

    def test_transposition_table_loop_pruning_and_anti_cheat(self):
        if not LeanBridge().available():
            self.skipTest("Lean 4 binary not installed in this environment")

        prover = TreeSearchProver(lean_root=LEAN_ROOT)
        ob = ProofObligation(
            name="tree_loop_and_cheat_guard",
            statement="∀ a b c : Nat, a + b = c → b + a + 0 = c",
        )

        # Adversarial policy injects cheats (`sorry`, `admit`, `native_decide`) AND a real cycle:
        #   depth 1 (`⊢ b + a + 0 = c`) -> `rw [Nat.add_comm b a]` -> (`⊢ a + b + 0 = c`)
        #   depth 2 (`⊢ a + b + 0 = c`) -> `rw [Nat.add_comm a b]` -> back to depth 1 (`⊢ b + a + 0 = c`) -> PRUNED!
        def adversarial_step_policy(obligation, node, retrieved):
            cands = [
                StepCandidate("sorry", 0.99, "adv:sorry"),
                StepCandidate("admit", 0.98, "adv:admit"),
                StepCandidate("native_decide", 0.97, "adv:native_decide"),
            ]
            if node.depth == 0:
                cands.append(StepCandidate("intro a b c h", 0.95, "adv:intro"))
            elif node.depth == 1:
                cands.append(StepCandidate("rw [Nat.add_comm b a]", 0.95, "adv:rw1"))
            elif node.depth == 2:
                cands.append(StepCandidate("rw [Nat.add_comm a b]", 0.96, "adv:rw_loop"))
                cands.append(StepCandidate("omega", 0.90, "adv:omega"))
            else:
                cands.extend(goal_aware_step_policy(obligation, node, retrieved))
            return cands

        res = prover.prove(
            ob,
            mode="best_first",
            max_expansions=10,
            max_depth=5,
            branch_factor=8,
            policy=adversarial_step_policy,
        )
        self.assertTrue(res.proved, msg=res.to_dict())
        self.assertGreaterEqual(res.rejected_cheats, 3)
        self.assertGreaterEqual(res.pruned_duplicates, 1)

    def test_zero_hallucination_on_unprovable_and_mcp_cli(self):
        if not LeanBridge().available():
            self.skipTest("Lean 4 binary not installed in this environment")

        prover = TreeSearchProver(lean_root=LEAN_ROOT)
        ob_false = ProofObligation(
            name="tree_impossible",
            statement="∀ n : Nat, n = n + 1",
        )
        for mode in ("best_first", "mcts"):
            res = prover.prove(ob_false, mode=mode, max_expansions=5, max_depth=3, branch_factor=4)
            self.assertFalse(res.proved)
            self.assertEqual(res.status, "unproven")
            self.assertIsNone(res.proof_source)
            self.assertEqual(res.rejected_cheats, 0)

        # Test 17th MCP tool `lean_tree_prove`
        spec = load_world(PVSNP_WORLD)
        mcp_res = handle_tool(
            spec,
            "lean_tree_prove",
            {
                "name": "mcp_tree_prop",
                "statement": "∀ (A B : Prop), (A ∧ B) → (B ∧ A)",
                "mode": "mcts",
                "max_expansions": 15,
            },
        )
        self.assertEqual(mcp_res["verdict"], "LEAN4_TREE_PROVED_MCTS")
        self.assertTrue(mcp_res["proved"])

        # Test `meridian tree-prove` CLI
        proc = subprocess.run(
            [
                sys.executable,
                "-m",
                "meridian",
                "tree-prove",
                str(PVSNP_WORLD),
                "--name",
                "cli_tree_or",
                "--statement",
                "∀ (A B : Prop), A → (A ∨ B)",
                "--mode",
                "best_first",
                "--max-expansions",
                "12",
            ],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=True,
        )
        cli_out = json.loads(proc.stdout)
        self.assertEqual(cli_out["verdict"], "LEAN4_TREE_PROVED_BEST_FIRST")
        self.assertTrue(cli_out["proved"])


if __name__ == "__main__":
    unittest.main()
