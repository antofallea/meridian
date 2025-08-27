"""Exhaustive verification and unit tests for UMBRA credal probability engine."""

import json
import random
import subprocess
import sys
import unittest
from fractions import Fraction
from itertools import product
from pathlib import Path

from rift import Snapshot, compile_expr

from umbra import CredalAction, CredalModel, read_credal_actions, read_intervals

ROOT = Path(__file__).resolve().parent.parent


def _eval_ref(d, ref, assign):
    cur = ref
    while cur not in (0, 1):
        node = d._nodes[cur]
        cur = node.high if assign[d.names[node.level]] else node.low
    return cur == 1


def _brute_force_prob(state: Snapshot, expr_ref: int, probs: tuple[Fraction, ...]) -> Fraction:
    d = state.diagram
    n = len(d.names)
    total = Fraction(0)
    for mask in range(1 << n):
        assign = {d.names[i]: bool((mask >> i) & 1) for i in range(n)}
        if _eval_ref(d, expr_ref, assign):
            w = Fraction(1)
            for i in range(n):
                w *= probs[i] if assign[d.names[i]] else (Fraction(1) - probs[i])
            total += w
    return total


def _random_expr(rng, atoms, depth=0):
    if depth >= 2 or rng.random() < 0.45:
        a = rng.choice(atoms)
        return a if rng.random() < 0.6 else {"not": a}
    op = rng.choice(["all", "any", "implies", "xor"])
    return {op: [_random_expr(rng, atoms, depth + 1), _random_expr(rng, atoms, depth + 1)]}


class UmbraTests(unittest.TestCase):
    def test_classic_epistemic_dilation(self):
        """Seidenfeld-Wasserman dilation: fair coin H (p=1/2) & unknown coin U (p in [1/10, 9/10]).
        Observing E = (H iff U) DILATES P(H) from exact [1/2, 1/2] to [1/10, 9/10]!
        """
        state = Snapshot.create(["H", "U"], {})
        model = CredalModel(
            state,
            {"H": (Fraction(1, 2), Fraction(1, 2)), "U": (Fraction(1, 10), Fraction(9, 10))},
        )
        dil = model.check_dilation("H", {"iff": ["H", "U"]})
        self.assertEqual(dil["status"], "exact")
        self.assertTrue(dil["strict_dilation"])
        self.assertTrue(dil["width_expanded"])
        self.assertEqual(dil["prior"]["low"], "1/2")
        self.assertEqual(dil["prior"]["high"], "1/2")
        self.assertEqual(dil["posterior"]["low"], "1/10")
        self.assertEqual(dil["posterior"]["high"], "9/10")

    def test_noisy_sonar_example(self):
        data = json.loads((ROOT / "examples/noisy_sonar_credal.json").read_text("utf-8"))
        state = Snapshot.create(data["atoms"], data["rules"])
        model = CredalModel(state, read_intervals(data["intervals"]))
        b = model.bounds("fault", evidence=data["evidence"])
        self.assertEqual(b.status, "exact")
        self.assertGreater(b.low, Fraction(0))
        self.assertLess(b.high, Fraction(1))
        self.assertLess(b.low, b.high)

        dec = model.decide_gamma_maximin(read_credal_actions(data["actions"]), evidence=data["evidence"])
        self.assertEqual(dec.status, "optimal")
        self.assertEqual(dec.gamma_maximin_action, "inspect_subsystem")

    def test_exhaustive_brute_force_and_interior_envelope(self):
        """Verify ROBDD exact WMC, conditional credal bounds, interior sampling containment,
        and Gamma-Maximin against explicit 2^n truth-table probability sums on 80 random cases.
        """
        rng = random.Random(2026122404)
        for case_idx in range(80):
            n_atoms = rng.randint(3, 4)
            atoms = [f"a{i}" for i in range(n_atoms)]
            rules = {f"r{i}": _random_expr(rng, atoms) for i in range(rng.randint(0, 1))}
            state = Snapshot.create(atoms, rules)
            intervals = {}
            for a in atoms:
                lo = Fraction(rng.randint(1, 4), 10)
                hi = Fraction(rng.randint(int(lo * 10), 9), 10)
                intervals[a] = (lo, hi)

            model = CredalModel(state, intervals)
            ev = _random_expr(rng, atoms)
            q = _random_expr(rng, atoms)
            d = state.diagram
            e_ref = d.both(state.root, compile_expr(d, ev))
            qe_ref = d.both(e_ref, compile_expr(d, q))

            b = model.bounds(q, evidence=ev)
            if e_ref == 0:
                self.assertEqual(b.status, "impossible_evidence")
                continue

            # Brute-force across ALL 2^n corners using truth-table probability sum
            bf_vals = []
            for choice in product((0, 1), repeat=n_atoms):
                pt = tuple(intervals[atoms[i]][choice[i]] for i in range(n_atoms))
                den = _brute_force_prob(state, e_ref, pt)
                if den > 0:
                    num = _brute_force_prob(state, qe_ref, pt)
                    bf_vals.append(num / den)

            self.assertEqual(b.status, "exact", f"case {case_idx}")
            self.assertEqual(b.low, min(bf_vals), f"low mismatch case {case_idx}")
            self.assertEqual(b.high, max(bf_vals), f"high mismatch case {case_idx}")

            # Verify 10 random INTERIOR points in the continuous hypercube lie inside [low, high]!
            for _ in range(10):
                pt = tuple(
                    intervals[a][0]
                    + Fraction(rng.randint(0, 100), 100) * (intervals[a][1] - intervals[a][0])
                    for a in atoms
                )
                den = _brute_force_prob(state, e_ref, pt)
                if den > 0:
                    r = _brute_force_prob(state, qe_ref, pt) / den
                    self.assertGreaterEqual(r, b.low, f"interior below low case {case_idx}")
                    self.assertLessEqual(r, b.high, f"interior above high case {case_idx}")

            # Verify Gamma-Maximin against brute-force corner expected utilities!
            actions = [
                CredalAction(
                    f"act{k}",
                    terms=((_random_expr(rng, atoms), Fraction(rng.randint(-5, 8))),),
                    base=Fraction(rng.randint(-3, 3)),
                )
                for k in range(3)
            ]
            dec = model.decide_gamma_maximin(actions, evidence=ev)
            self.assertEqual(dec.status, "optimal")
            bf_lows = {}
            for act in actions:
                t_ref = d.both(e_ref, compile_expr(d, act.terms[0][0]))
                t_val = act.terms[0][1]
                evs = []
                for choice in product((0, 1), repeat=n_atoms):
                    pt = tuple(intervals[atoms[i]][choice[i]] for i in range(n_atoms))
                    den = _brute_force_prob(state, e_ref, pt)
                    if den > 0:
                        evs.append(act.base + t_val * (_brute_force_prob(state, t_ref, pt) / den))
                bf_lows[act.name] = min(evs)
            self.assertEqual(dec.gamma_maximin_lower_ev, max(bf_lows.values()))

    def test_cli(self):
        proc = subprocess.run(
            [sys.executable, "-m", "umbra", str(ROOT / "examples/noisy_sonar_credal.json")],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=True,
        )
        out = json.loads(proc.stdout)
        self.assertEqual(out["gamma_maximin"]["gamma_maximin_action"], "inspect_subsystem")


if __name__ == "__main__":
    unittest.main()
