"""Exhaustive brute-force verification and unit tests for FULCRUM."""

import json
import random
import subprocess
import sys
import unittest
from functools import cache
from pathlib import Path

from rift import LimitExceeded, Snapshot, compile_expr

from fulcrum import (
    Action,
    ActionProbe,
    PayoffTerm,
    evaluate_action,
    maximin,
    minimax_regret,
    pareto,
    plan_act,
    read_actions,
    read_probes,
)

ROOT = Path(__file__).resolve().parent.parent


def _eval_ref(d, ref, assign):
    cur = ref
    while cur not in (0, 1):
        node = d._nodes[cur]
        cur = node.high if assign[d.names[node.level]] else node.low
    return cur == 1


def _all_worlds(state: Snapshot):
    d = state.diagram
    n = len(d.names)
    worlds = []
    for mask in range(1 << n):
        assign = {d.names[i]: bool((mask >> i) & 1) for i in range(n)}
        if _eval_ref(d, state.root, assign):
            worlds.append(assign)
    return worlds


def _eval_action_world(d, action: Action, assign):
    safe = _eval_ref(d, compile_expr(d, action.safe_if), assign)
    u = action.base
    for t in action.terms:
        if _eval_ref(d, compile_expr(d, t.expr), assign):
            u += t.value
    return safe, u


def _random_expr(rng, atoms, depth=0):
    if depth >= 2 or rng.random() < 0.45:
        a = rng.choice(atoms)
        return a if rng.random() < 0.6 else {"not": a}
    op = rng.choice(["all", "any", "implies", "xor"])
    if op in ("implies", "xor"):
        return {op: [_random_expr(rng, atoms, depth + 1), _random_expr(rng, atoms, depth + 1)]}
    return {op: [_random_expr(rng, atoms, depth + 1), _random_expr(rng, atoms, depth + 1)]}


class FulcrumTests(unittest.TestCase):
    def test_deep_rescue_scenario(self):
        data = json.loads((ROOT / "examples/deep_rescue.json").read_text("utf-8"))
        state = Snapshot.create(data["atoms"], data["rules"])
        actions = read_actions(data["actions"])
        probes = read_probes(data["probes"])

        # Without probes, salvage_iris and salvage_nox are UNSAFE (mines possible!)
        mm = maximin(state, actions)
        self.assertEqual(mm.status, "optimal")
        self.assertEqual(mm.action, "surface_relay")
        self.assertEqual(mm.score, 3)

        # surface_relay strictly dominates abort!
        pr = pareto(state, actions)
        self.assertEqual(pr.frontier, ("surface_relay",))
        self.assertEqual(len(pr.dominated), 1)
        self.assertEqual(pr.dominated[0]["action"], "abort")
        self.assertEqual(pr.dominated[0]["dominated_by"], "surface_relay")
        self.assertTrue(pr.dominated[0]["strict"])
        self.assertEqual(set(pr.unsafe), {"salvage_iris", "salvage_nox"})

        # With probes + budget=6: check whether sensing improves worst-case payoff
        pol = plan_act(state, actions, probes, budget=6, criterion="maximin")
        self.assertIn(pol.status, ("act", "sense"))
        self.assertGreaterEqual(pol.value, 3)

        # Under minimax_regret, sensing MUST have strictly positive VoI because oracle can salvage!
        pol_reg = plan_act(state, actions, probes, budget=6, criterion="minimax_regret")
        self.assertEqual(pol_reg.status, "sense")
        self.assertGreater(pol_reg.voi, 0)
        self.assertLess(pol_reg.value, pol_reg.act_now_value)

    def test_sensing_unlocks_safety(self):
        # Neither action is safe initially; a probe unlocks 100% safety!
        state = Snapshot.create(["hazard"], {})
        actions = [
            Action("go_left", base=10, safe_if={"not": "hazard"}),
            Action("go_right", base=10, safe_if="hazard"),
        ]
        probes = [ActionProbe("sensor", "hazard", cost=3)]
        self.assertEqual(maximin(state, actions).status, "unsafe")
        pol = plan_act(state, actions, probes, budget=3, criterion="maximin")
        self.assertEqual(pol.status, "sense")
        self.assertEqual(pol.probe, "sensor")
        self.assertEqual(pol.voi, "unlocks_safety")
        self.assertEqual(pol.value, 7)
        self.assertEqual(pol.yes.action, "go_right")
        self.assertEqual(pol.no.action, "go_left")

        # With budget=2 (<3), cannot unlock safety -> unsafe!
        pol_low = plan_act(state, actions, probes, budget=2, criterion="maximin")
        self.assertEqual(pol_low.status, "unsafe")

    def test_exhaustive_brute_force_random_decisions(self):
        """Compare Maximin, Minimax-Regret, Pareto, and Sense-Then-Act against explicit world sets."""
        rng = random.Random(2026122402)
        for case_idx in range(120):
            n_atoms = rng.randint(3, 4)
            atoms = [f"v{i}" for i in range(n_atoms)]
            rules = {f"r{i}": _random_expr(rng, atoms) for i in range(rng.randint(0, 2))}
            state = Snapshot.create(atoms, rules)
            worlds = _all_worlds(state)
            if not worlds:
                continue
            d = state.diagram

            n_actions = rng.randint(2, 4)
            actions = []
            for a_idx in range(n_actions):
                safe_if = True if rng.random() < 0.5 else _random_expr(rng, atoms)
                terms = tuple(
                    PayoffTerm(_random_expr(rng, atoms), rng.randint(-6, 8))
                    for _ in range(rng.randint(1, 3))
                )
                actions.append(Action(f"act{a_idx}", terms=terms, base=rng.randint(-3, 5), safe_if=safe_if))

            # Precompute brute-force safety & payoffs per world
            bf_safe = {}
            bf_pay = {}
            for a in actions:
                safes = []
                pays = []
                for w in worlds:
                    s_flag, u_val = _eval_action_world(d, a, w)
                    safes.append(s_flag)
                    pays.append(u_val)
                bf_safe[a.name] = safes
                bf_pay[a.name] = pays

                # Verify evaluate_action
                ev = evaluate_action(state, a)
                self.assertEqual(ev.safe, all(safes), f"safe mismatch case {case_idx}")
                self.assertEqual(ev.min_payoff, min(pays), f"min mismatch case {case_idx}")
                self.assertEqual(ev.max_payoff, max(pays), f"max mismatch case {case_idx}")

            # Verify Maximin
            mm = maximin(state, actions)
            safe_actions = [a for a in actions if all(bf_safe[a.name])]
            if not safe_actions:
                self.assertEqual(mm.status, "unsafe")
            else:
                self.assertEqual(mm.status, "optimal")
                best_mm = max(min(bf_pay[a.name]) for a in safe_actions)
                self.assertEqual(mm.score, best_mm, f"maximin mismatch case {case_idx}")

            # Verify Minimax-Regret (world_safe oracle)
            mr = minimax_regret(state, actions, oracle_scope="world_safe")
            if not safe_actions:
                self.assertEqual(mr.status, "unsafe")
            else:
                self.assertEqual(mr.status, "optimal")
                bf_regrets = {}
                for a in safe_actions:
                    worst_r = None
                    for wi in range(len(worlds)):
                        oracle_best = max(
                            bf_pay[b.name][wi] for b in actions if bf_safe[b.name][wi]
                        )
                        r = oracle_best - bf_pay[a.name][wi]
                        if worst_r is None or r > worst_r:
                            worst_r = r
                    bf_regrets[a.name] = worst_r
                self.assertEqual(mr.score, min(bf_regrets.values()), f"regret mismatch case {case_idx}")

            # Verify Pareto frontier
            pr = pareto(state, actions)
            if not safe_actions:
                self.assertEqual(pr.status, "unsafe")
            else:
                bf_frontier = []
                for b in safe_actions:
                    is_dom = False
                    for a in safe_actions:
                        if a.name == b.name:
                            continue
                        diffs = [bf_pay[a.name][wi] - bf_pay[b.name][wi] for wi in range(len(worlds))]
                        if min(diffs) >= 0 and max(diffs) > 0:
                            is_dom = True
                            break
                    if not is_dom:
                        bf_frontier.append(b.name)
                self.assertEqual(pr.frontier, tuple(sorted(bf_frontier)), f"pareto mismatch {case_idx}")

            # Verify Sense-Then-Act VoI against explicit world-set DP on 3 probes!
            probes = [
                ActionProbe(f"p{i}", _random_expr(rng, atoms), rng.randint(1, 4))
                for i in range(3)
            ]
            budget = rng.randint(2, 6)
            probe_masks = [
                tuple(_eval_ref(d, compile_expr(d, p.expr), w) for w in worlds)
                for p in probes
            ]

            for crit in ("maximin", "minimax_regret"):
                @cache
                def bf_solve(w_indices: tuple[int, ...], rem: int):
                    # Act now
                    act_val = None
                    for a in actions:
                        if not all(bf_safe[a.name][wi] for wi in w_indices):
                            continue
                        if crit == "maximin":
                            v = min(bf_pay[a.name][wi] for wi in w_indices)
                            if act_val is None or v > act_val:
                                act_val = v
                        else:
                            r = max(
                                max(bf_pay[b.name][wi] for b in actions if bf_safe[b.name][wi])
                                - bf_pay[a.name][wi]
                                for wi in w_indices
                            )
                            if act_val is None or r < act_val:
                                act_val = r
                    best = act_val
                    for pi, p in enumerate(probes):
                        if p.cost > rem:
                            continue
                        pos = tuple(wi for wi in w_indices if probe_masks[pi][wi])
                        neg = tuple(wi for wi in w_indices if not probe_masks[pi][wi])
                        if not pos or not neg:
                            continue
                        lv = bf_solve(pos, rem - p.cost)
                        rv = bf_solve(neg, rem - p.cost)
                        if lv is None or rv is None:
                            continue
                        if crit == "maximin":
                            cand = min(lv, rv) - p.cost
                            if best is None or cand > best:
                                best = cand
                        else:
                            cand = max(lv, rv) + p.cost
                            if best is None or cand < best:
                                best = cand
                    return best

                bf_val = bf_solve(tuple(range(len(worlds))), budget)
                pol = plan_act(state, actions, probes, budget=budget, criterion=crit)
                if bf_val is None:
                    self.assertEqual(pol.status, "unsafe", f"plan unsafe mismatch {case_idx} {crit}")
                else:
                    self.assertEqual(pol.value, bf_val, f"plan value mismatch {case_idx} {crit}")

    def test_cli(self):
        proc = subprocess.run(
            [sys.executable, "-m", "fulcrum", str(ROOT / "examples/deep_rescue.json")],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=True,
        )
        out = json.loads(proc.stdout)
        self.assertEqual(out["maximin"]["action"], "surface_relay")
        self.assertEqual(out["pareto"]["frontier"], ["surface_relay"])


if __name__ == "__main__":
    unittest.main()
