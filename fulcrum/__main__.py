"""CLI for FULCRUM exact safe decision-making and active Value-of-Information control."""

import argparse
import json
from pathlib import Path

from rift import LimitExceeded, Snapshot, loads

from .decisions import maximin, minimax_regret, pareto, plan_act, read_actions, read_probes


def main():
    parser = argparse.ArgumentParser(
        description="Compute exact safe optimal actions and Sense-Then-Act VoI policies over RIFT worlds"
    )
    parser.add_argument("case", type=Path, help="JSON case file")
    parser.add_argument(
        "--mode",
        choices=["all", "maximin", "regret", "pareto", "plan"],
        default="all",
    )
    parser.add_argument(
        "--criterion",
        choices=["maximin", "minimax_regret"],
        default="maximin",
    )
    parser.add_argument("--budget", type=int)
    args = parser.parse_args()
    try:
        data = loads(args.case.read_text("utf-8"))
        if not isinstance(data, dict):
            raise ValueError("case must be a JSON object")
        state = Snapshot.create(data["atoms"], data.get("rules", {}))
        actions = read_actions(data["actions"])
        probes = read_probes(data.get("probes", {}))
        budget = data.get("budget") if args.budget is None else args.budget

        if args.mode == "maximin":
            out = maximin(state, actions).to_dict()
        elif args.mode == "regret":
            out = minimax_regret(state, actions).to_dict()
        elif args.mode == "pareto":
            out = pareto(state, actions).to_dict()
        elif args.mode == "plan":
            out = plan_act(
                state, actions, probes, budget=budget, criterion=args.criterion
            ).report(tree=True)
        else:
            out = {
                "worlds": state.count,
                "maximin": maximin(state, actions).to_dict(),
                "minimax_regret": minimax_regret(state, actions).to_dict(),
                "pareto": pareto(state, actions).to_dict(),
                "policy": plan_act(
                    state, actions, probes, budget=budget, criterion=args.criterion
                ).report(tree=True),
            }
        print(json.dumps(out, indent=2, ensure_ascii=False))
    except (ValueError, KeyError, LimitExceeded, OSError, RecursionError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
