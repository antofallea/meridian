"""Exhaustive brute-force verification and unit tests for KEEL."""

import json
import random
import subprocess
import sys
import unittest
from itertools import combinations
from pathlib import Path

from rift import LimitExceeded, Snapshot

from keel import Assumption, BeliefBase, read_assumptions

ROOT = Path(__file__).resolve().parent.parent


def _brute_force_worlds(atoms, formulas):
    """Return set of satisfying bitmasks over len(atoms) bits."""
    n = len(atoms)
    snap = Snapshot.create(atoms, {f"r{i}": expr for i, expr in enumerate(formulas)})
    d = snap.diagram
    worlds = set()
    for mask in range(1 << n):
        assign = {atoms[i]: bool((mask >> i) & 1) for i in range(n)}
        # Check membership via ROBDD evaluation
        ref = snap.root
        while ref not in (0, 1):
            node = d._nodes[ref]
            ref = node.high if assign[d.names[node.level]] else node.low
        if ref == 1:
            worlds.add(mask)
    return worlds


def _eval_expr_masks(atoms, expr, value=True):
    snap = Snapshot.create(atoms, {"q": expr if value else {"not": expr}})
    d = snap.diagram
    n = len(atoms)
    worlds = set()
    for mask in range(1 << n):
        assign = {atoms[i]: bool((mask >> i) & 1) for i in range(n)}
        ref = snap.root
        while ref not in (0, 1):
            node = d._nodes[ref]
            ref = node.high if assign[d.names[node.level]] else node.low
        if ref == 1:
            worlds.add(mask)
    return worlds


def _brute_force_diagnose(atoms, hard_rules, assumptions):
    """Exhaustively enumerate all 2^m subsets to compute exact All-MUS, All-MCS, optimal repairs."""
    hard_worlds = _brute_force_worlds(atoms, list(hard_rules.values()))
    if not hard_worlds:
        return "inconsistent_hard", None, (), (), ()

    m = len(assumptions)
    a_worlds = [_eval_expr_masks(atoms, a.expr, a.value) for a in assumptions]

    sat = {}
    for mask in range(1 << m):
        w = set(hard_worlds)
        for i in range(m):
            if (mask >> i) & 1:
                w &= a_worlds[i]
                if not w:
                    break
        sat[mask] = w

    full = (1 << m) - 1
    if sat[full]:
        return "consistent", 0, (), ((),), ((),)

    # All MUS: minimal subsets where sat[mask] is empty
    muses = []
    for mask in range(1 << m):
        if not sat[mask]:
            is_min = True
            for i in range(m):
                if (mask >> i) & 1 and not sat[mask ^ (1 << i)]:
                    is_min = False
                    break
            if is_min:
                muses.append(tuple(assumptions[i].name for i in range(m) if (mask >> i) & 1))
    muses.sort(key=lambda t: (len(t), t))

    # All MSS -> MCS: maximal subsets where sat[mask] is nonempty
    mcses = []
    for mask in range(1 << m):
        if sat[mask]:
            is_max = True
            for i in range(m):
                if not ((mask >> i) & 1) and sat[mask | (1 << i)]:
                    is_max = False
                    break
            if is_max:
                dropped = tuple(assumptions[i].name for i in range(m) if not ((mask >> i) & 1))
                cost = sum(assumptions[i].weight for i in range(m) if not ((mask >> i) & 1))
                mcses.append((cost, len(dropped), dropped, len(sat[mask]), sat[mask]))
    mcses.sort(key=lambda x: (x[0], x[1], x[2]))
    min_cost = mcses[0][0]
    optimal = tuple(x for x in mcses if x[0] == min_cost)
    return (
        "repaired",
        min_cost,
        tuple(muses),
        tuple((x[2], x[0], x[3]) for x in mcses),
        optimal,
    )


def _random_expr(rng, atoms, depth=0):
    if depth >= 2 or rng.random() < 0.45:
        atom = rng.choice(atoms)
        return atom if rng.random() < 0.6 else {"not": atom}
    op = rng.choice(["all", "any", "implies", "xor", "iff"])
    if op in ("implies", "xor", "iff"):
        return {op: [_random_expr(rng, atoms, depth + 1), _random_expr(rng, atoms, depth + 1)]}
    k = rng.randint(2, 3)
    return {op: [_random_expr(rng, atoms, depth + 1) for _ in range(k)]}


class KeelTests(unittest.TestCase):
    def test_sonar_conflict_cautious_truth(self):
        data = json.loads((ROOT / "examples/sonar_conflict.json").read_text("utf-8"))
        base = BeliefBase(
            data["atoms"], data["hard_rules"], read_assumptions(data["assumptions"])
        )
        diag = base.diagnose()
        self.assertEqual(diag.status, "repaired")
        # Cheapest way to break iris/nox is drop noisy_nox (cost 1).
        # Cheapest way to break disk_i/disk_n is drop either disk_iris_read (2) or disk_nox_read (2).
        # So min_cost = 3, with 2 tied optimal repairs!
        self.assertEqual(diag.min_cost, 3)
        self.assertEqual(len(diag.optimal_repairs), 2)
        self.assertEqual(
            [r.retracted for r in diag.optimal_repairs],
            [
                ("noisy_nox", "disk_iris_read"),
                ("noisy_nox", "disk_nox_read"),
            ],
        )

        # Even across the conflict, IRIS is cautiously TRUE in every optimal repair!
        ans_iris = base.ask_cautious(data["questions"]["sender_is_iris"], report=diag)
        self.assertEqual(ans_iris["status"], "true")

        # At least one disk holds an archive in every optimal repair!
        ans_any = base.ask_cautious(data["questions"]["any_archive"], report=diag)
        self.assertEqual(ans_any["status"], "true")

        # Beacon is cautiously TRUE!
        ans_beacon = base.ask_cautious(data["questions"]["beacon_active"], report=diag)
        self.assertEqual(ans_beacon["status"], "true")

        # Whether the archive is on the sender is SPLIT across the two optimal repairs!
        ans_arch = base.ask_cautious(data["questions"]["archive_on_sender"], report=diag)
        self.assertEqual(ans_arch["status"], "split")
        self.assertTrue(ans_arch["credulous_yes"])
        self.assertTrue(ans_arch["credulous_no"])

    def test_inconsistent_hard_axioms(self):
        base = BeliefBase(
            ["a", "b"],
            {"r1": "a", "r2": {"not": "a"}},
            [Assumption("soft_b", "b", weight=2)],
        )
        diag = base.diagnose()
        self.assertEqual(diag.status, "inconsistent_hard")
        self.assertIsNone(diag.min_cost)
        self.assertEqual(set(diag.hard_core), {"r1", "r2"})
        ans = base.ask_cautious("b", report=diag)
        self.assertEqual(ans["status"], "inconsistent_hard")

    def test_agm_revision(self):
        base = BeliefBase(
            ["a", "b", "c"],
            {"impl": {"implies": ["a", "b"]}},
            [
                Assumption("bel_a", "a", weight=2),
                Assumption("bel_b", "b", weight=5),
                Assumption("bel_c", "c", weight=1),
            ],
        )
        # Consistent initially
        self.assertEqual(base.diagnose().status, "consistent")
        # Now observe hard fact: NOT b! Must retract bel_a AND bel_b, keeping bel_c!
        rev = base.revise({"obs_not_b": {"not": "b"}})
        self.assertEqual(rev.status, "revised")
        self.assertEqual(rev.min_cost, 7)
        self.assertEqual(rev.always_retracted, ("bel_a", "bel_b"))
        self.assertEqual(rev.always_kept, ("bel_c",))

    def test_exhaustive_brute_force_random_cases(self):
        """Compare KEEL exact ROBDD hitting-set solver against 2^m brute force on 150 cases."""
        rng = random.Random(20261224)
        checked = 0
        repaired_cases = 0
        for case_idx in range(150):
            n_atoms = rng.randint(3, 5)
            atoms = [f"x{i}" for i in range(n_atoms)]
            n_hard = rng.randint(0, 2)
            hard = {f"h{i}": _random_expr(rng, atoms) for i in range(n_hard)}
            m = rng.randint(2, 7)
            assumptions = [
                Assumption(
                    name=f"a{i}",
                    expr=_random_expr(rng, atoms),
                    weight=rng.randint(1, 5),
                    value=rng.choice([True, False]),
                )
                for i in range(m)
            ]
            base = BeliefBase(atoms, hard, assumptions)
            diag = base.diagnose()
            bf_status, bf_min, bf_muses, bf_mcses, bf_opt = _brute_force_diagnose(
                atoms, hard, assumptions
            )
            self.assertEqual(diag.status, bf_status, f"case {case_idx}")
            self.assertEqual(diag.min_cost, bf_min, f"case {case_idx}")
            if bf_status == "repaired":
                repaired_cases += 1
                self.assertEqual(diag.muses, bf_muses, f"MUS mismatch on case {case_idx}")
                keel_mcses = tuple((r.retracted, r.cost, r.worlds) for r in diag.mcses)
                self.assertEqual(keel_mcses, bf_mcses, f"MCS mismatch on case {case_idx}")

                # Also verify cautious query against union of optimal repair worlds!
                q = _random_expr(rng, atoms)
                q_worlds = _eval_expr_masks(atoms, q, True)
                opt_union = set().union(*(entry[4] for entry in bf_opt))
                ans = base.ask_cautious(q, report=diag)
                yes_w = opt_union & q_worlds
                no_w = opt_union - q_worlds
                expected_status = (
                    "true" if not no_w else ("false" if not yes_w else "split")
                )
                self.assertEqual(ans["status"], expected_status, f"cautious mismatch {case_idx}")
                self.assertEqual(ans["union_worlds"], len(opt_union))
                self.assertEqual(ans["yes_worlds"], len(yes_w))
                self.assertEqual(ans["no_worlds"], len(no_w))
            checked += 1

        self.assertEqual(checked, 150)
        self.assertGreater(repaired_cases, 30)

    def test_limit_exceeded_and_validation(self):
        atoms = [f"a{i}" for i in range(6)]
        assumptions = [Assumption(f"s{i}", atoms[i % 6], weight=1) for i in range(25)]
        base = BeliefBase(atoms, {}, assumptions)
        with self.assertRaises(LimitExceeded):
            base.diagnose()
        with self.assertRaises(ValueError):
            Assumption("bad", "a0", weight=0)
        with self.assertRaises(ValueError):
            BeliefBase(["a"], {"x": "a"}, [Assumption("x", "a")])

    def test_cli(self):
        proc = subprocess.run(
            [
                sys.executable,
                "-m",
                "keel",
                str(ROOT / "examples/sonar_conflict.json"),
                "--ask",
                "sender_is_iris",
            ],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=True,
        )
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["diagnosis"]["min_cost"], 3)
        self.assertEqual(payload["cautious_answer"]["status"], "true")


if __name__ == "__main__":
    unittest.main()
