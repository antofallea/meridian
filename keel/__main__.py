"""CLI for KEEL exact weighted belief repair and cautious truth."""

import argparse
import json
from pathlib import Path

from rift import LimitExceeded, loads

from .repair import BeliefBase, read_assumptions


def main():
    parser = argparse.ArgumentParser(
        description="Compute exact weighted repairs and cautious truth over RIFT worlds"
    )
    parser.add_argument("case", type=Path, help="JSON case file")
    parser.add_argument("--ask", help="Optional named question to evaluate cautiously")
    args = parser.parse_args()
    try:
        data = loads(args.case.read_text("utf-8"))
        if not isinstance(data, dict):
            raise ValueError("case must be a JSON object")
        base = BeliefBase(
            data["atoms"],
            data.get("hard_rules", data.get("rules", {})),
            read_assumptions(data.get("assumptions", {})),
        )
        report = base.diagnose()
        output = {"diagnosis": report.to_dict()}
        if args.ask is not None:
            questions = data.get("questions", {})
            if args.ask not in questions:
                raise KeyError(f"unknown question: {args.ask}")
            output["question"] = args.ask
            output["cautious_answer"] = base.ask_cautious(
                questions[args.ask], report=report, explain=True
            )
        print(json.dumps(output, indent=2, ensure_ascii=False))
    except (ValueError, KeyError, LimitExceeded, OSError, RecursionError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
