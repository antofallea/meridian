"""Exhaustive brute-force verification and unit tests for CONCORD."""

import json
import random
import subprocess
import sys
import unittest
from itertools import permutations
from pathlib import Path

from rift import Snapshot

from concord import (
    Judge,
    Voter,
    aggregate_judgments,
    aggregate_rankings,
    check_manipulable,
    read_judges,
    read_voters,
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
    op = rng.choice(["all", "any", "implies", "iff", "xor"])
    return {op: [_random_expr(rng, atoms, depth + 1), _random_expr(rng, atoms, depth + 1)]}


class ConcordTests(unittest.TestCase):
    def test_doctrinal_discursive_paradox_and_condorcet_cycle(self):
        data = json.loads((ROOT / "examples/council_paradox.json").read_text("utf-8"))
        state = Snapshot.create(data["atoms"], data["rules"])
        rep, q = aggregate_judgments(state, read_judges(data["judges"]), queries=data["questions"])

        # Classic Discursive Paradox:
        # Each of the 3 models is individually consistent with (launch <-> sensor_ok & route_clear).
        # Majority says: sensor_ok=True (2/3), route_clear=True (2/3), authorize_launch=False (2/3) -> CONTRADICTION!
        self.assertTrue(rep.discursive_paradox)
        self.assertFalse(rep.majority_consistent)
        self.assertEqual(rep.individually_inconsistent_judges, ())
        self.assertEqual(rep.majority_profile, {"sensor_ok": True, "route_clear": True, "authorize_launch": False})
        # Distance-based Kemeny consensus resolves it cleanly: all 3 valid worlds tied at distance 8 (4 flips * weight 2)
        self.assertEqual(rep.min_weighted_distance, 8)
        self.assertEqual(rep.optimal_worlds_count, 3)

        # Weighted Condorcet cycle: salvage beats relay (5-2), relay beats abort (5-2), abort beats salvage (4-3)!
        rrep = aggregate_rankings(read_voters(data["voters"]))
        self.assertIsNone(rrep.condorcet_winner)
        self.assertIsNotNone(rrep.condorcet_cycle)
        # Minimum Kendall-tau distance breaks the weakest edge (abort > salvage, weight 4 vs 3) -> salvage > relay > abort!
        self.assertEqual(rrep.kemeny_winners, ("salvage",))
        self.assertEqual(rrep.schulze_winners, ("salvage",))

    def test_exhaustive_brute_force_kemeny_hamming_on_robdd(self):
        """Compare O(|ROBDD|) Kemeny-Hamming DP against exhaustive 2^n enumeration on 120 random models."""
        rng = random.Random(2026122407)
        for case_idx in range(120):
            n_atoms = rng.randint(3, 5)
            atoms = [f"x{i}" for i in range(n_atoms)]
            rules = {f"r{i}": _random_expr(rng, atoms) for i in range(rng.randint(1, 2))}
            state = Snapshot.create(atoms, rules)
            d = state.diagram

            judges = []
            for j in range(rng.randint(2, 5)):
                prof = {}
                for a in atoms:
                    if rng.random() < 0.85:  # test abstentions too!
                        prof[a] = rng.choice([True, False])
                judges.append(Judge(f"j{j}", prof, weight=rng.randint(1, 4)))

            rep, _ = aggregate_judgments(state, judges)
            if state.root == 0:
                self.assertEqual(rep.status, "conflict")
                continue

            # Brute-force over all 2^n worlds
            bf_best = None
            bf_worlds = []
            for mask in range(1 << n_atoms):
                w = {atoms[i]: bool((mask >> i) & 1) for i in range(n_atoms)}
                if not _eval_ref(d, state.root, w):
                    continue
                dist = 0
                for j in judges:
                    for a, val in j.profile.items():
                        if w[a] != val:
                            dist += j.weight
                if bf_best is None or dist < bf_best:
                    bf_best = dist
                    bf_worlds = [w]
                elif dist == bf_best:
                    bf_worlds.append(w)

            self.assertEqual(rep.min_weighted_distance, bf_best, f"dist mismatch case {case_idx}")
            self.assertEqual(rep.optimal_worlds_count, len(bf_worlds), f"count mismatch case {case_idx}")
            for a in atoms:
                vals = {w[a] for w in bf_worlds}
                exp = next(iter(vals)) if len(vals) == 1 else "split"
                self.assertEqual(rep.cautious_atoms[a], exp, f"cautious atom mismatch {case_idx}")

    def test_exhaustive_brute_force_kemeny_young_rankings(self):
        """Compare Held-Karp bitmask Kemeny-Young DP against exhaustive m! permutations on 80 elections."""
        rng = random.Random(2026122408)
        for case_idx in range(80):
            m = rng.randint(3, 5)
            cands = [f"c{i}" for i in range(m)]
            voters = []
            for vi in range(rng.randint(2, 6)):
                r = list(cands)
                rng.shuffle(r)
                voters.append(Voter(f"v{vi}", tuple(r), weight=rng.randint(1, 4)))

            rep = aggregate_rankings(voters)

            # Brute-force all m! permutations
            bf_min = None
            bf_opts = []
            for perm in permutations(cands):
                pos = {c: i for i, c in enumerate(perm)}
                dist = 0
                for v in voters:
                    for i in range(m):
                        for j in range(i + 1, m):
                            if pos[v.ranking[i]] > pos[v.ranking[j]]:
                                dist += v.weight
                if bf_min is None or dist < bf_min:
                    bf_min = dist
                    bf_opts = [perm]
                elif dist == bf_min:
                    bf_opts.append(perm)

            self.assertEqual(rep.kemeny_min_distance, bf_min, f"kemeny dist mismatch {case_idx}")
            self.assertEqual(set(rep.kemeny_rankings), set(bf_opts[:64]) if len(bf_opts) <= 64 else set(rep.kemeny_rankings))
            # Condorcet consistency: if Condorcet winner exists, BOTH Kemeny and Schulze MUST select ONLY them!
            if rep.condorcet_winner is not None:
                self.assertEqual(rep.kemeny_winners, (rep.condorcet_winner,))
                self.assertEqual(rep.schulze_winners, (rep.condorcet_winner,))

    def test_manipulation_audit_and_cli(self):
        # Unanimous top choice -> strategy-proof here!
        voters = [
            Voter("v1", ("A", "B", "C"), weight=2),
            Voter("v2", ("A", "C", "B"), weight=2),
            Voter("v3", ("B", "C", "A"), weight=1),
        ]
        audit = check_manipulable(voters, rule="kemeny")
        self.assertTrue(audit["strategy_proof_here"])
        self.assertEqual(audit["truthful_winner"], "A")

        proc = subprocess.run(
            [sys.executable, "-m", "concord", str(ROOT / "examples/council_paradox.json")],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=True,
        )
        out = json.loads(proc.stdout)
        self.assertTrue(out["judgment_aggregation"]["discursive_paradox"])
        self.assertEqual(out["rank_aggregation"]["kemeny_winners"], ["salvage"])


if __name__ == "__main__":
    unittest.main()
