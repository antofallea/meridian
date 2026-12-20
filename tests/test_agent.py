"""Unit and CLI tests for the MeridianAI World-First orchestrator agent."""

import json
import subprocess
import sys
import unittest
from pathlib import Path

from meridian import MeridianAI
from meridian.mcp_server import handle_tool
from meridian.kernel import load_world

ROOT = Path(__file__).resolve().parent.parent


class MeridianAITests(unittest.TestCase):
    def test_anti_hallucination_safety_and_privacy_gates(self):
        with MeridianAI(ROOT / "examples/abyssal_station.json") as ai:
            # Ingest conflicting weighted observations
            ai.ingest_observation("ping_iris", True, source="calibrated_sonar")
            ai.ingest_observation("ping_nox", True, source="noisy_relay")

            # 1. Anti-Hallucination Gate:
            #    - iris is CAUTIOUSLY_TRUE_UNDER_REPAIR -> assertable!
            c_iris = ai.verify_claim("iris")
            self.assertEqual(c_iris["verdict"], "CAUTIOUSLY_TRUE_UNDER_REPAIR")
            self.assertTrue(c_iris["assertable"])
            #    - disk_i is AMBIGUOUS_SPLIT -> NOT assertable!
            c_disk = ai.verify_claim("disk_i")
            self.assertEqual(c_disk["verdict"], "AMBIGUOUS_SPLIT")
            self.assertFalse(c_disk["assertable"])
            self.assertIn("credal_bounds", c_disk)

            # 2. Universal Safety Gate:
            #    - salvage_iris is BLOCKED (mine_i could be True!) with exact counterexample!
            v_salvage = ai.vet_action("salvage_iris")
            self.assertFalse(v_salvage["permitted"])
            self.assertTrue(v_salvage["unsafe_counterexample"]["mine_i"])
            #    - surface_relay is PERMITTED and on Pareto frontier!
            v_relay = ai.vet_action("surface_relay")
            self.assertTrue(v_relay["permitted"])
            self.assertTrue(v_relay["on_pareto_frontier"])
            #    - abort is permitted but strictly dominated by surface_relay!
            v_abort = ai.vet_action("abort")
            self.assertTrue(v_abort["permitted"])
            self.assertEqual(v_abort["dominated_by"], "surface_relay")

            # 3. Epistemic Privacy Gate:
            p_ok = ai.vet_disclosure(
                message="disk_i", secret="mine_i", adversary="eavesdropper", recipient="operator"
            )
            self.assertTrue(p_ok["permitted"])
            p_leak = ai.vet_disclosure(
                message="mine_i", secret="mine_i", adversary="eavesdropper", recipient="operator"
            )
            self.assertFalse(p_leak["permitted"])

            # 4. Full Verdict under Minimax-Regret: SENSE_FIRST (positive VoI)!
            verdict = ai.verdict(
                criterion="minimax_regret",
                causal_goal="core_safe",
                causal_evidence={"alarm": True, "core_safe": False},
            )
            self.assertEqual(verdict.mode, "SENSE_FIRST")
            self.assertGreater(verdict.voi, 0)
            self.assertEqual(verdict.repaired_conflicts, ["@2:ping_nox"])
            self.assertIn("salvage_iris", verdict.blocked_unsafe_actions)
            self.assertGreater(verdict.temporal_trap_count, 0)
            self.assertEqual(verdict.causal_guaranteed_control["min_cost"], 2)

    def test_mcp_ai_tools_and_verdict_cli(self):
        spec = load_world(ROOT / "examples/abyssal_station.json")
        v = handle_tool(
            spec,
            "ai_verdict",
            {
                "observations": [
                    {"probe": "ping_iris", "answer": True, "source": "calibrated_sonar"},
                    {"probe": "ping_nox", "answer": True, "source": "noisy_relay"},
                ],
                "criterion": "minimax_regret",
            },
        )
        self.assertEqual(v["mode"], "SENSE_FIRST")

        vet = handle_tool(spec, "ai_vet_action", {"action": "salvage_iris"})
        self.assertFalse(vet["permitted"])

        proc = subprocess.run(
            [sys.executable, "-m", "meridian", "verdict", str(ROOT / "examples/abyssal_station.json")],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=True,
        )
        out = json.loads(proc.stdout)
        self.assertEqual(out["mode"], "SENSE_FIRST")
        self.assertEqual(out["repaired_conflicts"], ["@2:ping_nox"])


if __name__ == "__main__":
    unittest.main()
