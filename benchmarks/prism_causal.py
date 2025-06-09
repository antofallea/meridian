"""Reproducible benchmark for PRISM twin-network counterfactuals and minimal control."""

import json
import time
from pathlib import Path

from prism import read_levers, read_model

ROOT = Path(__file__).resolve().parent.parent


def run():
    data = json.loads((ROOT / "examples/reactor_trip.json").read_text("utf-8"))
    model = read_model(data)
    levers = read_levers(data["levers"])

    t0 = time.perf_counter()
    obs = model.snapshot({"alarm": True}).ask("core_safe")
    intervened = model.intervene({"manual_shutoff": False}).ask("core_safe")
    cf = model.counterfactual(
        evidence=data["evidence"], do={"manual_shutoff": False}, query="core_safe"
    )
    ctrl = model.minimal_control("core_safe", levers, evidence=data["evidence"])
    elapsed_ms = round((time.perf_counter() - t0) * 1000, 3)

    print(
        json.dumps(
            {
                "case": data["title"],
                "seeing_alarm_core_safe": obs["status"],
                "doing_no_shutoff_core_safe": intervened["status"],
                "counterfactual_no_shutoff": cf.status,
                "minimal_guaranteed_control": ctrl.to_dict(),
                "elapsed_ms": elapsed_ms,
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    run()
