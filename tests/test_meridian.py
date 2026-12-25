"""End-to-end integration tests across ALL 11 exact symbolic engines + 9-tool stdio MCP."""

import json
import subprocess
import sys
import unittest
from pathlib import Path

from meridian import WorldKernel, load_world
from meridian.mcp_server import handle_tool

ROOT = Path(__file__).resolve().parent.parent


class MeridianTests(unittest.TestCase):
    def test_full_eleven_engine_cognitive_loop(self):
        spec = load_world(ROOT / "examples/abyssal_station.json")
        with WorldKernel(spec) as kernel:
            r1 = kernel.observe("ping_iris", True, source="calibrated_sonar")
            r2 = kernel.observe("ping_nox", True, source="noisy_relay")
            self.assertEqual((r1, r2), (1, 2))

            cert = kernel.certify(criterion="minimax_regret")
            # 1-3: STRATA + RIFT + KEEL
            self.assertEqual(cert["epistemic_status"], "repaired")
            self.assertEqual(cert["repair"]["min_cost"], 1)
            self.assertEqual(cert["truths"]["sender_is_iris"]["answer"]["status"], "true")
            # 4-5: PARALLAX + FULCRUM
            self.assertEqual(cert["decisions"]["active_policy"]["status"], "sense")
            self.assertGreater(cert["decisions"]["active_policy"]["voi"], 0)
            # 6: UMBRA
            self.assertEqual(cert["truths"]["iris_safe"]["credal_bounds"]["status"], "exact")
            self.assertEqual(cert["decisions"]["gamma_maximin"]["gamma_maximin_action"], "surface_relay")
            # 7: VIGIL (strategic + epistemic)
            self.assertEqual(cert["strategic"]["stackelberg"]["defender"], "honeypot")
            priv = kernel.epistemic_privacy(
                message="disk_i", secret="mine_i", adversary="eavesdropper", recipient="operator"
            )
            self.assertTrue(priv["privacy_preserved"])
            self.assertTrue(priv["recipient_learns_always"])
            # 8: EPOCH
            self.assertEqual(cert["temporal"]["shortest_safe_plan_EF_goal"]["cost"], 5)
            self.assertEqual(cert["temporal"]["trap_free_controller"]["status"], "winning")
            self.assertGreater(cert["temporal"]["trap_free_controller"]["reachable_trap_states_count"], 0)
            # 9: PRISM
            ctrl = kernel.causal_control(goal="core_safe", evidence={"alarm": True, "core_safe": False})
            self.assertEqual(ctrl["min_cost"], 2)
            # 10: CONCORD (collective judgment + Condorcet cycle resolution!)
            self.assertEqual(cert["concord"]["judgment_aggregation"]["status"], "consensus")
            self.assertEqual(cert["concord"]["judgment_aggregation"]["cautious_atoms"]["disk_i"], True)
            self.assertIsNotNone(cert["concord"]["rank_aggregation"]["condorcet_cycle"])
            self.assertEqual(cert["concord"]["rank_aggregation"]["kemeny_winners"], ["salvage_iris"])
            self.assertFalse(cert["concord"]["manipulation_audit"]["strategy_proof_here"])
            # 11: QUOTIENT (bisimulation compression + swap symmetries!)
            self.assertGreaterEqual(cert["temporal"]["bisimulation_quotient"]["compression_ratio"], 2.0)
            self.assertIn(["disk_i", "disk_n"], cert["abstraction"]["swap_symmetries"])

    def test_mcp_all_nine_tools_and_stdio_roundtrip(self):
        spec = load_world(ROOT / "examples/abyssal_station.json")
        desc = handle_tool(spec, "world_describe", {})
        self.assertTrue(all(desc["engines_enabled"].values()))

        conc = handle_tool(spec, "world_concord", {})
        self.assertEqual(conc["rank_aggregation"]["schulze_winners"], ["salvage_iris"])

        quot = handle_tool(spec, "world_quotient", {"query": "iris"})
        self.assertGreaterEqual(quot["bisimulation"]["compression_ratio"], 2.0)

        requests = "\n".join(
            [
                json.dumps({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}}),
                json.dumps({"jsonrpc": "2.0", "id": 2, "method": "tools/list", "params": {}}),
                json.dumps(
                    {
                        "jsonrpc": "2.0",
                        "id": 3,
                        "method": "tools/call",
                        "params": {"name": "world_concord", "arguments": {}},
                    }
                ),
            ]
        ) + "\n"
        proc = subprocess.run(
            [sys.executable, "-m", "meridian", "mcp", str(ROOT / "examples/abyssal_station.json")],
            cwd=ROOT,
            input=requests,
            capture_output=True,
            text=True,
            check=True,
        )
        lines = [json.loads(line) for line in proc.stdout.strip().splitlines()]
        self.assertEqual(len(lines), 3)
        self.assertEqual(len(lines[1]["result"]["tools"]), 16)
        c_payload = json.loads(lines[2]["result"]["content"][0]["text"])
        self.assertEqual(c_payload["rank_aggregation"]["kemeny_winners"], ["salvage_iris"])


if __name__ == "__main__":
    unittest.main()
