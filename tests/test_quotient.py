"""Exhaustive truth-preservation verification tests for QUOTIENT."""

import json
import random
import subprocess
import sys
import unittest
from pathlib import Path

from epoch import TemporalSystem, Transition, read_system
from rift import Snapshot

from quotient import (
    find_irrelevant_for_query,
    find_redundant_atoms,
    find_swap_symmetries,
    minimize_bisimulation,
    project_snapshot,
)

ROOT = Path(__file__).resolve().parent.parent


def _eval_ref(d, ref, assign):
    cur = ref
    while cur not in (0, 1):
        node = d._nodes[cur]
        cur = node.high if assign[d.names[node.level]] else node.low
    return cur == 1


def _random_expr(rng, atoms, depth=0):
    if depth >= 2 or rng.random() < 0.45:
        a = rng.choice(atoms)
        return a if rng.random() < 0.6 else {"not": a}
    op = rng.choice(["all", "any", "implies", "xor"])
    return {op: [_random_expr(rng, atoms, depth + 1), _random_expr(rng, atoms, depth + 1)]}


class QuotientTests(unittest.TestCase):
    def test_compressed_airlock_and_symmetries(self):
        data = json.loads((ROOT / "examples/compressed_airlock.json").read_text("utf-8"))
        state = Snapshot.create(data["atoms"], data["rules"])

        # current and temp_ok are completely redundant!
        red = find_redundant_atoms(state)
        self.assertEqual(set(red["redundant_atoms"]), {"current", "temp_ok"})
        self.assertEqual(red["effective_worlds"], 6)

        # Pairwise swap symmetries include (iris, nox), (disk_i, disk_n), (current, temp_ok)
        syms = set(find_swap_symmetries(state))
        self.assertIn(("iris", "nox"), syms)
        self.assertIn(("disk_i", "disk_n"), syms)
        self.assertIn(("current", "temp_ok"), syms)

        # Because of one_sender (iris <-> ~nox), EVERY atom is individually removable (even iris if nox is kept!),
        # and the minimal essential subset has size 1 (either iris or nox)!
        irr = find_irrelevant_for_query(state, "iris")
        self.assertEqual(set(irr["individually_irrelevant"]), set(data["atoms"]))
        self.assertEqual(len(irr["essential_subset"]), 1)
        self.assertIn(irr["essential_subset"][0], ("iris", "nox"))

        # Strong bisimulation compresses 64 states (with irrelevant led_blink!) cleanly while preserving AG, EF, nu Z!
        ts = read_system(data["temporal"])
        self.assertEqual(len(ts.valid_masks), 64)
        obs = {"safe": data["temporal"]["safe"], "goal": data["temporal"]["goal"]}
        q = minimize_bisimulation(ts, obs)
        self.assertLess(q.quotient_states, q.original_states)
        self.assertGreaterEqual(q.compression_ratio, 2.0)

        # Exact temporal preservation check!
        self.assertEqual(q.check_invariant("safe")["status"], ts.check_invariant(obs["safe"])["status"])
        self.assertEqual(
            q.check_invariant("safe")["counterexample_steps"],
            ts.check_invariant(obs["safe"])["counterexample_steps"],
        )
        self.assertEqual(
            q.shortest_plan("goal", safe_obs="safe")["cost"],
            ts.shortest_plan(obs["goal"], safe=obs["safe"])["cost"],
        )
        self.assertEqual(
            q.synthesize_safe_controller("safe")["status"],
            ts.synthesize_safe_controller(obs["safe"])["status"],
        )

    def test_exhaustive_existential_projection_and_symmetries(self):
        """Compare ROBDD existential projection & swap symmetries against 2^n brute force on 100 cases."""
        rng = random.Random(2026122409)
        for case_idx in range(100):
            n = 5
            atoms = [f"a{i}" for i in range(n)]
            rules = {f"r{i}": _random_expr(rng, atoms) for i in range(rng.randint(1, 2))}
            state = Snapshot.create(atoms, rules)
            d = state.diagram

            # Brute-force worlds
            worlds = []
            for mask in range(1 << n):
                w = {atoms[i]: bool((mask >> i) & 1) for i in range(n)}
                if _eval_ref(d, state.root, w):
                    worlds.append(w)

            # 1. Projection check
            hide = rng.sample(atoms, rng.randint(1, 3))
            keep = [a for a in atoms if a not in hide]
            proj = project_snapshot(state, hide)
            bf_projected = {tuple(w[a] for a in keep) for w in worlds}
            self.assertEqual(proj["projected_worlds"], len(bf_projected), f"proj count mismatch {case_idx}")

            # 2. Swap symmetries check
            syms = set(find_swap_symmetries(state))
            world_set = {tuple(w[a] for a in atoms) for w in worlds}
            bf_syms = set()
            for i in range(n):
                for j in range(i + 1, n):
                    swapped = set()
                    for tup in world_set:
                        lst = list(tup)
                        lst[i], lst[j] = lst[j], lst[i]
                        swapped.add(tuple(lst))
                    if swapped == world_set:
                        bf_syms.add((atoms[i], atoms[j]))
            self.assertEqual(syms, bf_syms, f"symmetry mismatch {case_idx}")

    def test_exhaustive_bisimulation_temporal_preservation(self):
        """Verify 100% identical AG, EF, and nu Z results between full system and bisimulation quotient
        across 60 random nondeterministic transition systems.
        """
        rng = random.Random(2026122410)
        for case_idx in range(60):
            atoms = ["a", "b", "c", "noise"]
            trs = []
            for ti in range(rng.randint(2, 4)):
                ga = rng.choice(["a", "b", "c"])
                guard = ga if rng.random() < 0.5 else {"not": ga}
                eff = {"noise": "nondet"}
                for at in rng.sample(["a", "b", "c"], rng.randint(1, 2)):
                    r = rng.random()
                    eff[at] = "nondet" if r < 0.25 else (rng.choice([True, False]) if r < 0.7 else {"not": at})
                trs.append(Transition(f"t{ti}", guard=guard, effect=eff, cost=rng.randint(1, 3)))

            ts = TemporalSystem(atoms, init={"all": [{"not": "a"}, {"not": "b"}]}, transitions=trs)
            safe_e = {"not": {"all": ["a", "b"]}}
            goal_e = {"all": ["a", "c"]}
            q = minimize_bisimulation(ts, {"safe": safe_e, "goal": goal_e})

            # Must compress at least 2x because `noise` is unobservable & bisimilar!
            self.assertGreaterEqual(q.compression_ratio, 2.0, f"expected >=2x compression {case_idx}")

            # 1. Exact AG preservation
            full_ag = ts.check_invariant(safe_e)
            quot_ag = q.check_invariant("safe")
            self.assertEqual(quot_ag["status"], full_ag["status"], f"AG status mismatch {case_idx}")
            if full_ag["status"] == "violated":
                self.assertEqual(
                    quot_ag["counterexample_steps"],
                    full_ag["counterexample_steps"],
                    f"AG step length mismatch {case_idx}",
                )

            # 2. Exact EF minimum-cost safe plan preservation
            full_ef = ts.shortest_plan(goal_e, safe=safe_e)
            quot_ef = q.shortest_plan("goal", safe_obs="safe")
            self.assertEqual(quot_ef["status"], full_ef["status"], f"EF status mismatch {case_idx}")
            self.assertEqual(quot_ef["cost"], full_ef["cost"], f"EF cost mismatch {case_idx}")

            # 3. Exact nu Z trap-free controller preservation
            full_nu = ts.synthesize_safe_controller(safe_e)
            quot_nu = q.synthesize_safe_controller("safe")
            self.assertEqual(quot_nu["status"], full_nu["status"], f"nu Z status mismatch {case_idx}")
            self.assertEqual(
                quot_nu["init_all_winning"],
                full_nu["init_all_winning"],
                f"nu Z init mismatch {case_idx}",
            )

    def test_cli(self):
        proc = subprocess.run(
            [sys.executable, "-m", "quotient", str(ROOT / "examples/compressed_airlock.json")],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=True,
        )
        out = json.loads(proc.stdout)
        self.assertGreaterEqual(out["bisimulation"]["compression_ratio"], 2.0)
        self.assertEqual(out["bisimulation"]["quotient_EF_goal"]["cost"], 5)


if __name__ == "__main__":
    unittest.main()
