"""CLI for PRISM exact Boolean Structural Causal Models, counterfactuals and control."""

import argparse
import json
from pathlib import Path

from rift import LimitExceeded, loads

from .causal import read_levers, read_model


def main():
    parser = argparse.ArgumentParser(
        description="Run exact causal interventions, twin-network counterfactuals and control over RIFT"
    )
    parser.add_argument("case", type=Path, help="JSON causal case file")
    parser.add_argument("--query", help="Named query to evaluate")
    parser.add_argument("--mode", choices=["summary", "counterfactual", "control"], default="summary")
    args = parser.parse_args()
    try:
        data = loads(args.case.read_text("utf-8"))
        model = read_model(data)
        evidence = data.get("evidence", {})
        do = data.get("do", {})
        queries = data.get("queries", {})
        q_name = args.query or next(iter(queries))
        goal = queries[q_name]

        if args.mode == "counterfactual":
            out = model.counterfactual(evidence=evidence, do=do, query=goal).to_dict()
        elif args.mode == "control":
            levers = read_levers(data.get("levers", {}))
            out = model.minimal_control(goal, levers, evidence=evidence).to_dict()
        else:
            obs = model.snapshot(evidence).ask(goal, explain=True)
            intervened = model.intervene(do).ask(goal, explain=True)
            cf = model.counterfactual(evidence=evidence, do=do, query=goal).to_dict()
            out = {
                "title": data.get("title", ""),
                "query": q_name,
                "observational": obs,
                "interventional_do": intervened,
                "counterfactual": cf,
            }
            if "levers" in data:
                out["minimal_control"] = model.minimal_control(
                    goal, read_levers(data["levers"]), evidence=evidence
                ).to_dict()
        print(json.dumps(out, indent=2, ensure_ascii=False))
    except (ValueError, KeyError, LimitExceeded, OSError, RecursionError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
