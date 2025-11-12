"""CLI for VIGIL exact S5n epistemic logic and strategic games."""

import argparse
import json
from pathlib import Path

from rift import LimitExceeded, Snapshot, loads

from .epistemic import EpistemicWorld
from .game import read_game


def main():
    parser = argparse.ArgumentParser(
        description="Evaluate exact S5n epistemic truth, privacy non-leak and strategic equilibria over RIFT"
    )
    parser.add_argument("case", type=Path, help="JSON case file")
    args = parser.parse_args()
    try:
        data = loads(args.case.read_text("utf-8"))
        out: dict = {"title": data.get("title", "")}
        if "atoms" in data and "agents" in data:
            state = Snapshot.create(data["atoms"], data.get("rules", {}))
            ew = EpistemicWorld(state, data["agents"])
            out["worlds"] = len(ew.worlds)
            out["epistemic_queries"] = {
                name: ew.ask(expr) for name, expr in data.get("queries", {}).items()
            }
            if "disclosures" in data:
                out["disclosures"] = {
                    name: ew.check_disclosure(
                        message=d["message"],
                        secret=d["secret"],
                        adversary=d["adversary"],
                        recipient=d.get("recipient"),
                    )
                    for name, d in data["disclosures"].items()
                }
        if "game" in data:
            game = read_game(data["game"])
            out["game"] = {
                "nash_equilibria": game.nash_equilibria(),
                "iesds": game.iesds(),
                "stackelberg": game.stackelberg(),
                "security": game.security(),
            }
        print(json.dumps(out, indent=2, ensure_ascii=False))
    except (ValueError, KeyError, LimitExceeded, OSError, RecursionError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
