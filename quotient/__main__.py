"""CLI for QUOTIENT exact abstraction, irrelevance, symmetry and bisimulation minimization."""

import argparse
import json
from pathlib import Path

from epoch import read_system
from rift import LimitExceeded, Snapshot, loads

from .abstraction import (
    find_irrelevant_for_query,
    find_redundant_atoms,
    find_swap_symmetries,
    project_snapshot,
)
from .bisimulation import minimize_bisimulation


def main():
    parser = argparse.ArgumentParser(
        description="Compute exact truth-preserving ROBDD abstraction and strong bisimulation quotients"
    )
    parser.add_argument("case", type=Path, help="JSON case file")
    args = parser.parse_args()
    try:
        data = loads(args.case.read_text("utf-8"))
        out: dict = {"title": data.get("title", "")}
        if "atoms" in data and "rules" in data:
            state = Snapshot.create(data["atoms"], data["rules"])
            out["redundant"] = find_redundant_atoms(state)
            out["swap_symmetries"] = [list(p) for p in find_swap_symmetries(state)]
            if "hide" in data:
                proj = project_snapshot(state, data["hide"])
                out["projection"] = {k: v for k, v in proj.items() if k != "projected_snapshot"}
            if "questions" in data:
                out["query_irrelevance"] = {
                    qn: find_irrelevant_for_query(state, qexpr)
                    for qn, qexpr in data["questions"].items()
                }
        if "temporal" in data:
            ts = read_system(data["temporal"])
            obs = {"safe": data["temporal"].get("safe", True), "goal": data["temporal"].get("goal", False)}
            q = minimize_bisimulation(ts, obs)
            out["bisimulation"] = {
                **q.to_dict(),
                "quotient_AG_safe": q.check_invariant("safe"),
                "quotient_EF_goal": q.shortest_plan("goal", safe_obs="safe"),
                "quotient_nu_Z": q.synthesize_safe_controller("safe"),
            }
        print(json.dumps(out, indent=2, ensure_ascii=False))
    except (ValueError, KeyError, LimitExceeded, OSError, RecursionError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
