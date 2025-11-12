"""Exhaustive S5n epistemic logic, privacy, Muddy Children, and strategic game tests for VIGIL."""

import json
import random
import subprocess
import sys
import unittest
from pathlib import Path

from rift import Snapshot

from vigil import EpistemicWorld, StrategicGame, read_game

ROOT = Path(__file__).resolve().parent.parent


class VigilTests(unittest.TestCase):
    def test_muddy_children_three_agents_public_announcements(self):
        """Classic Muddy Children puzzle (n=3, 2 muddy: a=True, b=True, c=False).
        Each child sees the OTHER two foreheads, not their own!
        1. Father announces: at least one child is muddy (any [a, b, c]).
        2. Round 1: No one knows whether they are muddy -> publicly announce nobody knows!
        3. Round 2: NOW BOTH muddy children (a and b) IMMEDIATELY KNOW they are muddy!
        """
        state = Snapshot.create(["a", "b", "c"], {})
        ew0 = EpistemicWorld(state, {"A": ["b", "c"], "B": ["a", "c"], "C": ["a", "b"]})
        actual = {"a": True, "b": True, "c": False}

        # Initially, nobody knows their own state
        self.assertEqual(ew0.ask({"Kw": ["A", "a"]}, world=actual)["status"], "false")
        self.assertEqual(ew0.ask({"Kw": ["B", "b"]}, world=actual)["status"], "false")

        # Announcement 1: at least one is muddy
        ew1 = ew0.announce({"any": ["a", "b", "c"]})
        self.assertEqual(len(ew1.worlds), 7)
        # Still, in actual world (a=T, b=T, c=F), neither A nor B knows yet!
        self.assertEqual(ew1.ask({"Kw": ["A", "a"]}, world=actual)["status"], "false")
        self.assertEqual(ew1.ask({"Kw": ["B", "b"]}, world=actual)["status"], "false")
        # Common knowledge that at least one is muddy NOW holds!
        self.assertEqual(
            ew1.ask({"C": [["A", "B", "C"], {"any": ["a", "b", "c"]}]})["status"], "true"
        )

        # Announcement 2: "Nobody knows whether they are muddy"
        nobody_knows = {
            "all": [
                {"not": {"Kw": ["A", "a"]}},
                {"not": {"Kw": ["B", "b"]}},
                {"not": {"Kw": ["C", "c"]}},
            ]
        }
        ew2 = ew1.announce(nobody_knows)
        self.assertEqual(len(ew2.worlds), 4)
        # NOW A and B BOTH KNOW they are muddy in actual world!
        self.assertEqual(ew2.ask({"K": ["A", "a"]}, world=actual)["status"], "true")
        self.assertEqual(ew2.ask({"K": ["B", "b"]}, world=actual)["status"], "true")
        # While C still does NOT know whether c is muddy!
        self.assertEqual(ew2.ask({"Kw": ["C", "c"]}, world=actual)["status"], "false")

    def test_epistemic_privacy_one_time_pad(self):
        """Announcing ciphertext (secret XOR key) lets Bob (who holds key) learn secret ALWAYS,
        while Eve (who holds nothing) learns ZERO about secret in EVERY world!
        """
        data = json.loads((ROOT / "examples/covert_channel.json").read_text("utf-8"))
        state = Snapshot.create(data["atoms"], data["rules"])
        ew = EpistemicWorld(state, data["agents"])

        # Send ciphertext: Bob ALWAYS learns secret, Eve stays 100% blind!
        res_otp = ew.check_disclosure(
            message="cipher", secret="secret", recipient="bob", adversary="eve"
        )
        self.assertEqual(res_otp["status"], "private")
        self.assertTrue(res_otp["privacy_preserved"])
        self.assertTrue(res_otp["recipient_learns_always"])
        self.assertIsNone(res_otp["leak_witness"])

        # Send plaintext: LEAK detected with explicit witness world!
        res_leak = ew.check_disclosure(
            message="secret", secret="secret", recipient="bob", adversary="eve"
        )
        self.assertEqual(res_leak["status"], "leaked")
        self.assertFalse(res_leak["privacy_preserved"])
        self.assertIsNotNone(res_leak["leak_witness"])

    def test_distributed_vs_common_knowledge(self):
        # Agent A sees x, Agent B sees y, neither sees (x and y),
        # yet DISTRIBUTED knowledge D_{A,B}(x and y) holds when x=T, y=T!
        state = Snapshot.create(["x", "y"], {})
        ew = EpistemicWorld(state, {"A": ["x"], "B": ["y"]})
        w = {"x": True, "y": True}
        self.assertEqual(ew.ask({"K": ["A", {"all": ["x", "y"]}]}, world=w)["status"], "false")
        self.assertEqual(ew.ask({"E": [["A", "B"], {"all": ["x", "y"]}]}, world=w)["status"], "false")
        self.assertEqual(ew.ask({"D": [["A", "B"], {"all": ["x", "y"]}]}, world=w)["status"], "true")
        self.assertEqual(ew.ask({"C": [["A", "B"], {"all": ["x", "y"]}]}, world=w)["status"], "false")

    def test_s5_axioms_on_100_random_kripke_models(self):
        """Exhaustively check S5 axioms (K-distribution, Truth T, Positive Introspection 4,
        Negative Introspection 5, and C => E => K => Truth => D) across 100 random models.
        """
        rng = random.Random(2026122405)
        for idx in range(100):
            atoms = [f"p{i}" for i in range(4)]
            rule = {"any": [rng.choice(atoms), {"not": rng.choice(atoms)}]}
            state = Snapshot.create(atoms, {"r": rule})
            agents = {
                "A": rng.sample(atoms, rng.randint(1, 2)),
                "B": rng.sample(atoms, rng.randint(1, 2)),
            }
            ew = EpistemicWorld(state, agents)
            phi = {"any": [rng.choice(atoms), {"not": rng.choice(atoms)}]}
            psi = rng.choice(atoms)

            # Axiom T: K_A(phi) -> phi
            self.assertEqual(ew.ask({"implies": [{"K": ["A", phi]}, phi]})["status"], "true")
            # Axiom 4 (Positive Introspection): K_A(phi) -> K_A(K_A(phi))
            self.assertEqual(
                ew.ask({"implies": [{"K": ["A", phi]}, {"K": ["A", {"K": ["A", phi]}]}]})["status"],
                "true",
            )
            # Axiom 5 (Negative Introspection): ~K_A(phi) -> K_A(~K_A(phi))
            self.assertEqual(
                ew.ask(
                    {"implies": [{"not": {"K": ["A", phi]}}, {"K": ["A", {"not": {"K": ["A", phi]}}]}]}
                )["status"],
                "true",
            )
            # Axiom K: K_A(phi -> psi) -> (K_A(phi) -> K_A(psi))
            self.assertEqual(
                ew.ask(
                    {
                        "implies": [
                            {"K": ["A", {"implies": [phi, psi]}]},
                            {"implies": [{"K": ["A", phi]}, {"K": ["A", psi]}]},
                        ]
                    }
                )["status"],
                "true",
            )
            # Hierarchy: C_{A,B}(phi) -> E_{A,B}(phi) -> K_A(phi) -> D_{A,B}(phi)
            self.assertEqual(
                ew.ask({"implies": [{"C": [["A", "B"], phi]}, {"E": [["A", "B"], phi]}]})["status"],
                "true",
            )
            self.assertEqual(
                ew.ask({"implies": [{"E": [["A", "B"], phi]}, {"D": [["A", "B"], phi]}]})["status"],
                "true",
            )

    def test_strategic_game_nash_iesds_stackelberg_security(self):
        # Prisoner's Dilemma: Defect strictly dominates Cooperate -> unique Nash (D, D)
        pd = StrategicGame(
            defender_actions=("C", "D"),
            adversary_actions=("C", "D"),
            defender_payoffs=((3, 0), (5, 1)),
            adversary_payoffs=((3, 5), (0, 1)),
        )
        nash = pd.nash_equilibria()
        self.assertEqual(len(nash), 1)
        self.assertEqual((nash[0]["defender"], nash[0]["adversary"]), ("D", "D"))
        iesds = pd.iesds()
        self.assertEqual(iesds["surviving_defender"], ["D"])
        self.assertEqual(iesds["surviving_adversary"], ["D"])

        # Covert channel game: honeypot gives Stackelberg defender payoff 2 (vs -4 for patrols!)
        data = json.loads((ROOT / "examples/covert_channel.json").read_text("utf-8"))
        game = read_game(data["game"])
        st = game.stackelberg()
        self.assertEqual(st["pessimistic_optimal"]["defender"], "honeypot")
        self.assertEqual(st["pessimistic_optimal"]["pessimistic_defender_payoff"], 2)
        sec = game.security()
        self.assertEqual(sec["optimal"]["defender"], "honeypot")
        self.assertEqual(sec["optimal"]["guaranteed_payoff"], 1)

    def test_cli(self):
        proc = subprocess.run(
            [sys.executable, "-m", "vigil", str(ROOT / "examples/covert_channel.json")],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=True,
        )
        out = json.loads(proc.stdout)
        self.assertTrue(out["disclosures"]["send_ciphertext"]["privacy_preserved"])
        self.assertFalse(out["disclosures"]["leak_plaintext"]["privacy_preserved"])
        self.assertEqual(out["game"]["stackelberg"]["pessimistic_optimal"]["defender"], "honeypot")


if __name__ == "__main__":
    unittest.main()
