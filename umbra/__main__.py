"""CLI for UMBRA exact imprecise-probability (credal) bounds and Gamma-Maximin."""

import argparse
import json
from pathlib import Path

from rift import LimitExceeded, Snapshot, loads

from .credal import CredalModel, read_credal_actions, read_intervals


def main():
    parser = argparse.ArgumentParser(
        description="Compute exact credal probability bounds [P_min, P_max] and Gamma-Maximin over RIFT worlds"
    )
    parser.add_argument("case", type=Path, help="JSON credal case file")
    parser.add_argument("--query", help="Named query to evaluate")
    args = parser.parse_args()
    try:
        data = loads(args.case.read_text("utf-8"))
        state = Snapshot.create(data["atoms"], data.get("rules", {}))
        intervals = read_intervals(data.get("intervals", {}))
        model = CredalModel(state, intervals)
        evidence = data.get("evidence", True)
        queries = data.get("questions", data.get("queries", {}))

        out: dict = {"title": data.get("title", ""), "worlds": state.count, "bounds": {}}
        q_names = [args.query] if args.query else list(queries.keys())
        for qn in q_names:
            qexpr = queries[qn]
            out["bounds"][qn] = {
                "posterior": model.bounds(qexpr, evidence=evidence).to_dict(),
                "dilation": model.check_dilation(qexpr, evidence=evidence),
            }
        if "actions" in data:
            actions = read_credal_actions(data["actions"])
            out["gamma_maximin"] = model.decide_gamma_maximin(
                actions, evidence=evidence
            ).to_dict()
        print(json.dumps(out, indent=2, ensure_ascii=False))
    except (ValueError, KeyError, LimitExceeded, OSError, RecursionError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
