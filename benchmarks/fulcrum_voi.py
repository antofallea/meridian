"""Benchmark comparing immediate safe action vs active Sense-Then-Act VoI."""

import json
import time
from pathlib import Path

from rift import Snapshot

from fulcrum import maximin, minimax_regret, pareto, plan_act, read_actions, read_probes

ROOT = Path(__file__).resolve().parent.parent


def run():
    data = json.loads((ROOT / "examples/deep_rescue.json").read_text("utf-8"))
    state = Snapshot.create(data["atoms"], data["rules"])
    actions = read_actions(data["actions"])
    probes = read_probes(data["probes"])

    t0 = time.perf_counter()
    mm = maximin(state, actions)
    mr = minimax_regret(state, actions)
    pr = pareto(state, actions)
    pol_mm = plan_act(state, actions, probes, budget=data["budget"], criterion="maximin")
    pol_mr = plan_act(state, actions, probes, budget=data["budget"], criterion="minimax_regret")
    elapsed_ms = round((time.perf_counter() - t0) * 1000, 3)

    print(
        json.dumps(
            {
                "case": data["title"],
                "worlds": state.count,
                "maximin_immediate": {"action": mm.action, "guaranteed": mm.score},
                "maximin_active_voi": {
                    "status": pol_mm.status,
                    "value": pol_mm.value,
                    "voi": pol_mm.voi,
                    "first_probe": pol_mm.probe,
                },
                "regret_immediate": {
                    "action": mr.action,
                    "max_regret": mr.score,
                    "oracle": mr.oracle_action,
                },
                "regret_active_voi": {
                    "status": pol_mr.status,
                    "total_loss": pol_mr.value,
                    "voi": pol_mr.voi,
                    "first_probe": pol_mr.probe,
                },
                "pareto_frontier": list(pr.frontier),
                "elapsed_ms": elapsed_ms,
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    run()
