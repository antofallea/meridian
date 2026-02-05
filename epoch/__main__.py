"""CLI for EPOCH exact temporal verification and trap-free safety synthesis."""

import argparse
import json
from pathlib import Path

from rift import LimitExceeded, loads

from .temporal import read_system


def main():
    parser = argparse.ArgumentParser(
        description="Verify temporal invariants (AG, EF, AF) and synthesize trap-free safe controllers over RIFT"
    )
    parser.add_argument("case", type=Path, help="JSON temporal case file")
    args = parser.parse_args()
    try:
        data = loads(args.case.read_text("utf-8"))
        sys_obj = read_system(data)
        safe_expr = data.get("safe", True)
        goal_expr = data.get("goal", False)
        out = {
            "title": data.get("title", ""),
            "valid_states": len(sys_obj.valid_masks),
            "init_states": len(sys_obj.init_masks),
            "invariant_AG_safe": sys_obj.check_invariant(safe_expr),
            "shortest_safe_plan_EF_goal": sys_obj.shortest_plan(goal_expr, safe=safe_expr),
            "inevitability_AF_goal": sys_obj.check_inevitability(goal_expr),
            "trap_free_controller": sys_obj.synthesize_safe_controller(safe_expr),
        }
        print(json.dumps(out, indent=2, ensure_ascii=False))
    except (ValueError, KeyError, LimitExceeded, OSError, RecursionError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
