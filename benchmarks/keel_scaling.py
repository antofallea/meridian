"""Reproducible benchmark for KEEL exact conflict repair."""

import json
import time
from pathlib import Path

from keel import BeliefBase, read_assumptions

ROOT = Path(__file__).resolve().parent.parent


def run():
    results = []
    # 1. Sonar conflict scenario
    data = json.loads((ROOT / "examples/sonar_conflict.json").read_text("utf-8"))
    base = BeliefBase(
        data["atoms"], data["hard_rules"], read_assumptions(data["assumptions"])
    )
    t0 = time.perf_counter()
    diag = base.diagnose()
    dt_ms = (time.perf_counter() - t0) * 1000
    results.append(
        {
            "case": "sonar_conflict",
            "assumptions": len(base.assumptions),
            "muses": len(diag.muses),
            "mcses": len(diag.mcses),
            "optimal_repairs": len(diag.optimal_repairs),
            "min_cost": diag.min_cost,
            "elapsed_ms": round(dt_ms, 3),
        }
    )

    # 2. Structured disjoint-conflict scaling family: k independent conflicting pairs
    for k in (2, 4, 6, 8):
        atoms = [f"x{i}" for i in range(k)]
        assumptions = []
        for i in range(k):
            assumptions.append({"name": f"pos_{i}", "expr": f"x{i}", "value": True, "weight": 2})
            assumptions.append({"name": f"neg_{i}", "expr": f"x{i}", "value": False, "weight": 1})
        b = BeliefBase(atoms, {}, read_assumptions(assumptions))
        t0 = time.perf_counter()
        d = b.diagnose()
        dt_ms = (time.perf_counter() - t0) * 1000
        results.append(
            {
                "case": f"disjoint_pairs_k{k}",
                "assumptions": 2 * k,
                "muses": len(d.muses),
                "mcses": len(d.mcses),
                "optimal_repairs": len(d.optimal_repairs),
                "min_cost": d.min_cost,
                "elapsed_ms": round(dt_ms, 3),
            }
        )
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    run()
