"""Exact two-player strategic game analysis: Pure Nash, IESDS, Stackelberg & Security."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any


@dataclass(frozen=True)
class StrategicGame:
    """Exact integer two-player game (Defender vs Adversary)."""

    defender_actions: tuple[str, ...]
    adversary_actions: tuple[str, ...]
    defender_payoffs: tuple[tuple[int, ...], ...]
    adversary_payoffs: tuple[tuple[int, ...], ...]

    def __post_init__(self):
        nd = len(self.defender_actions)
        na = len(self.adversary_actions)
        if nd == 0 or na == 0:
            raise ValueError("each player must have at least one action")
        if len(set(self.defender_actions)) != nd or len(set(self.adversary_actions)) != na:
            raise ValueError("duplicate action names")
        if len(self.defender_payoffs) != nd or len(self.adversary_payoffs) != nd:
            raise ValueError("payoff matrix rows must match defender_actions")
        for row_d, row_a in zip(self.defender_payoffs, self.adversary_payoffs):
            if len(row_d) != na or len(row_a) != na:
                raise ValueError("payoff matrix columns must match adversary_actions")
            if any(type(x) is not int for x in row_d) or any(type(x) is not int for x in row_a):
                raise ValueError("payoffs must be exact integers")

    def nash_equilibria(self) -> list[dict[str, Any]]:
        """Return ALL exact pure-strategy Nash equilibria."""
        nd = len(self.defender_actions)
        na = len(self.adversary_actions)
        out = []
        for i in range(nd):
            best_a = max(self.adversary_payoffs[i][j] for j in range(na))
            for j in range(na):
                if self.adversary_payoffs[i][j] != best_a:
                    continue
                best_d = max(self.defender_payoffs[r][j] for r in range(nd))
                if self.defender_payoffs[i][j] == best_d:
                    out.append(
                        {
                            "defender": self.defender_actions[i],
                            "adversary": self.adversary_actions[j],
                            "defender_payoff": self.defender_payoffs[i][j],
                            "adversary_payoff": self.adversary_payoffs[i][j],
                        }
                    )
        return out

    def iesds(self) -> dict[str, Any]:
        """Exact Iterated Elimination of Strictly Dominated Strategies (pure strategies)."""
        alive_d = list(range(len(self.defender_actions)))
        alive_a = list(range(len(self.adversary_actions)))
        trace = []

        changed = True
        while changed:
            changed = False
            # Eliminate strictly dominated defender strategies
            for i in list(alive_d):
                for alt in alive_d:
                    if alt == i:
                        continue
                    if all(
                        self.defender_payoffs[alt][j] > self.defender_payoffs[i][j]
                        for j in alive_a
                    ):
                        alive_d.remove(i)
                        trace.append(
                            {
                                "player": "defender",
                                "eliminated": self.defender_actions[i],
                                "dominated_by": self.defender_actions[alt],
                            }
                        )
                        changed = True
                        break
            # Eliminate strictly dominated adversary strategies
            for j in list(alive_a):
                for alt in alive_a:
                    if alt == j:
                        continue
                    if all(
                        self.adversary_payoffs[i][alt] > self.adversary_payoffs[i][j]
                        for i in alive_d
                    ):
                        alive_a.remove(j)
                        trace.append(
                            {
                                "player": "adversary",
                                "eliminated": self.adversary_actions[j],
                                "dominated_by": self.adversary_actions[alt],
                            }
                        )
                        changed = True
                        break

        return {
            "surviving_defender": [self.defender_actions[i] for i in alive_d],
            "surviving_adversary": [self.adversary_actions[j] for j in alive_a],
            "eliminations": trace,
        }

    def stackelberg(self) -> dict[str, Any]:
        """Exact Stackelberg commitment strategy (Defender leads, Adversary best-responds).

        Reports BOTH pessimistic (adversary breaks ties against Defender — guaranteed floor!)
        and optimistic (Strong Stackelberg) evaluations.
        """
        na = len(self.adversary_actions)
        rows = []
        for i, d_name in enumerate(self.defender_actions):
            max_adv = max(self.adversary_payoffs[i][j] for j in range(na))
            br_indices = [j for j in range(na) if self.adversary_payoffs[i][j] == max_adv]
            pess_val = min(self.defender_payoffs[i][j] for j in br_indices)
            opt_val = max(self.defender_payoffs[i][j] for j in br_indices)
            rows.append(
                {
                    "defender": d_name,
                    "adversary_best_responses": [self.adversary_actions[j] for j in br_indices],
                    "pessimistic_defender_payoff": pess_val,
                    "optimistic_defender_payoff": opt_val,
                    "adversary_payoff": max_adv,
                }
            )
        best_pess = min(
            rows, key=lambda r: (-r["pessimistic_defender_payoff"], -r["optimistic_defender_payoff"], r["defender"])
        )
        best_opt = min(
            rows, key=lambda r: (-r["optimistic_defender_payoff"], -r["pessimistic_defender_payoff"], r["defender"])
        )
        return {
            "pessimistic_optimal": best_pess,
            "strong_stackelberg_optimal": best_opt,
            "all_commitments": rows,
        }

    def security(self) -> dict[str, Any]:
        """Exact Maximin Security strategy (worst-case guarantee even against irrational adversary)."""
        rows = []
        for i, d_name in enumerate(self.defender_actions):
            worst = min(self.defender_payoffs[i])
            worst_adv = [
                self.adversary_actions[j]
                for j, val in enumerate(self.defender_payoffs[i])
                if val == worst
            ]
            rows.append({"defender": d_name, "guaranteed_payoff": worst, "worst_responses": worst_adv})
        best = min(rows, key=lambda r: (-r["guaranteed_payoff"], r["defender"]))
        return {"optimal": best, "all_actions": rows}


def read_game(spec: dict[str, Any]) -> StrategicGame:
    return StrategicGame(
        defender_actions=tuple(spec["defender_actions"]),
        adversary_actions=tuple(spec["adversary_actions"]),
        defender_payoffs=tuple(tuple(row) for row in spec["defender_payoffs"]),
        adversary_payoffs=tuple(tuple(row) for row in spec["adversary_payoffs"]),
    )
