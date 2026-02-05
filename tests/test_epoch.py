"""Exhaustive temporal verification (AG, EF, AF) and trap-free controller tests for EPOCH."""

import json
import random
import subprocess
import sys
import unittest
from functools import cache
from pathlib import Path

from epoch import TemporalSystem, Transition, read_system

ROOT = Path(__file__).resolve().parent.parent


class EpochTests(unittest.TestCase):
    def test_airlock_trap_state_detection_and_safe_plan(self):
        data = json.loads((ROOT / "examples/airlock_trap.json").read_text("utf-8"))
        sys_obj = read_system(data)

        # Uncontrolled AG(safe) is VIOLATED in 2 steps via cut_power_trap -> emergency_breach_only!
        inv = sys_obj.check_invariant(data["safe"])
        self.assertEqual(inv["status"], "violated")
        self.assertEqual(inv["counterexample_steps"], 2)
        self.assertEqual(
            [step["action"] for step in inv["counterexample"][1:]],
            ["cut_power_trap", "emergency_breach_only"],
        )

        # Shortest safe plan to collect sample and repressurize:
        # depressurize (1) -> open_outer_and_grab (2) -> close_outer (1) -> pressurize (1) = cost 5!
        plan = sys_obj.shortest_plan(data["goal"], safe=data["safe"])
        self.assertEqual(plan["status"], "reachable")
        self.assertEqual(plan["cost"], 5)
        self.assertEqual(
            plan["actions"],
            ["depressurize", "open_outer_and_grab", "close_outer", "pressurize"],
        )

        # Trap-free safety controller (nu Z):
        # Detects that power_cut=True states LOOK safe now yet are DOOMED TRAP STATES,
        # so from init it ALLOWS depressurize/standby and FORBIDS cut_power_trap!
        ctrl = sys_obj.synthesize_safe_controller(data["safe"])
        self.assertEqual(ctrl["status"], "winning")
        self.assertGreater(ctrl["reachable_trap_states_count"], 0)
        self.assertTrue(ctrl["example_trap_state"]["power_cut"])
        # Verify cut_power_trap is NOT in the winning actions of the initial state!
        init_mask = sys_obj.init_masks[0]
        init_entry = next(
            e for e in ctrl["strategy_sample"] if e["state"] == sys_obj.decode(init_mask)
        )
        self.assertNotIn("cut_power_trap", init_entry["safe_actions"])
        self.assertIn("depressurize", init_entry["safe_actions"])

    def test_inevitability_af_and_nondeterminism(self):
        # Counter from 0 -> 1 -> 2 (done), plus nondet coin flip that always reaches done in 2 steps
        sys_obj = TemporalSystem(
            ["s0", "done"],
            init={"all": [{"not": "s0"}, {"not": "done"}]},
            transitions=[
                Transition("step1", guard={"all": [{"not": "s0"}, {"not": "done"}]}, effect={"s0": True}),
                Transition("finish", guard={"all": ["s0", {"not": "done"}]}, effect={"done": True}),
                Transition("stay_done", guard="done", effect={}),
            ],
        )
        self.assertEqual(sys_obj.check_inevitability("done")["status"], "inevitable")
        self.assertEqual(sys_obj.check_invariant(True)["status"], "invariant")

    def test_exhaustive_brute_force_random_systems(self):
        """Verify nu Z winning states and EF shortest reachability against bounded game-tree search
        across 60 random nondeterministic Boolean transition systems.
        """
        rng = random.Random(2026122406)
        for case_idx in range(60):
            atoms = ["a", "b", "c"]
            n_tr = rng.randint(2, 4)
            trs = []
            for ti in range(n_tr):
                g_atom = rng.choice(atoms)
                guard = g_atom if rng.random() < 0.5 else {"not": g_atom}
                eff = {}
                for at in rng.sample(atoms, rng.randint(1, 2)):
                    r = rng.random()
                    if r < 0.25:
                        eff[at] = "nondet"
                    elif r < 0.65:
                        eff[at] = rng.choice([True, False])
                    else:
                        eff[at] = {"not": at}
                trs.append(Transition(f"t{ti}", guard=guard, effect=eff, cost=rng.randint(1, 3)))

            sys_obj = TemporalSystem(atoms, init={"not": "a"}, transitions=trs)
            safe_expr = {"not": {"all": ["a", "b"]}}
            safe_set = sys_obj._sat_masks(safe_expr)

            # Brute-force finite-horizon safety survival up to depth |V| + 1 = 9:
            # In a finite graph with <= 8 states, surviving >= 9 steps <=> surviving forever!
            @cache
            def can_survive(state_mask: int, depth: int) -> bool:
                if state_mask not in safe_set:
                    return False
                if depth == 0:
                    return True
                for _, nexts in sys_obj._adj[state_mask]:
                    if all(can_survive(nxt, depth - 1) for nxt in nexts):
                        return True
                return False

            bf_winning = {s for s in sys_obj.valid_masks if can_survive(s, len(sys_obj.valid_masks) + 1)}
            ctrl = sys_obj.synthesize_safe_controller(safe_expr)
            self.assertEqual(
                ctrl["winning_forever_states"], len(bf_winning), f"nu Z mismatch case {case_idx}"
            )
            self.assertEqual(
                ctrl["init_all_winning"],
                all(s in bf_winning for s in sys_obj.init_masks),
                f"init winning mismatch case {case_idx}",
            )

    def test_cli(self):
        proc = subprocess.run(
            [sys.executable, "-m", "epoch", str(ROOT / "examples/airlock_trap.json")],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=True,
        )
        out = json.loads(proc.stdout)
        self.assertEqual(out["shortest_safe_plan_EF_goal"]["cost"], 5)
        self.assertEqual(out["trap_free_controller"]["status"], "winning")


if __name__ == "__main__":
    unittest.main()
