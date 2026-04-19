"""CLI for CONCORD exact judgment aggregation and social choice."""

import argparse
import json
from pathlib import Path

from rift import LimitExceeded, Snapshot, loads

from .consensus import (
    aggregate_judgments,
    aggregate_rankings,
    check_manipulable,
    read_judges,
    read_voters,
)


def main():
    parser = argparse.ArgumentParser(
        description="Compute exact paradox-free collective truth (Kemeny-Hamming, Condorcet, Kemeny-Young, Schulze)"
    )
    parser.add_argument("case", type=Path, help="JSON case file")
    args = parser.parse_args()
    try:
        data = loads(args.case.read_text("utf-8"))
        out: dict = {"title": data.get("title", "")}
        if "atoms" in data and "judges" in data:
            state = Snapshot.create(data["atoms"], data.get("rules", {}))
            rep, q_ans = aggregate_judgments(
                state, read_judges(data["judges"]), queries=data.get("questions")
            )
            out["judgment_aggregation"] = rep.to_dict()
            if q_ans:
                out["collective_questions"] = q_ans
        if "voters" in data:
            voters = read_voters(data["voters"])
            out["rank_aggregation"] = aggregate_rankings(voters).to_dict()
            if len(voters[0].ranking) <= 6:
                out["manipulation_audit"] = check_manipulable(voters)
        print(json.dumps(out, indent=2, ensure_ascii=False))
    except (ValueError, KeyError, LimitExceeded, OSError, RecursionError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
