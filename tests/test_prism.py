"""Exhaustive brute-force verification and unit tests for PRISM."""

import json
import random
import subprocess
import sys
import unittest
from itertools import combinations, product
from pathlib import Path

from prism import CausalModel, Lever, read_levers, read_model

ROOT = Path(__file__).resolve().parent.parent


def _eval_expr(expr, env):
    if isinstance(expr, bool):
        return expr
    if isinstance(expr, str):
        return env[expr]
    op, arg = next(iter(expr.items()))
    if op == "not":
        return not _eval_expr(arg, env)
    if op == "all":
        return all(_eval_expr(x, env) for x in arg)
    if op == "any":
        return any(_eval_expr(x, env) for x in arg)
    if op == "one":
        return sum(1 for x in arg if _eval_expr(x, env)) == 1
    if op == "implies":
        return (not _eval_expr(arg[0], env)) or _eval_expr(arg[1], env)
    if op == "iff":
        return _eval_expr(arg[0], env) == _eval_expr(arg[1], env)
    if op == "xor":
        return _eval_expr(arg[0], env) != _eval_expr(arg[1], env)
    raise ValueError(op)


def _simulate_scm(model: CausalModel, u_assign: dict[str, bool], do: dict[str, bool]):
    env = dict(u_assign)
    for v in model.endogenous:
        if v in do:
            env[v] = do[v]
        else:
            env[v] = _eval_expr(model.equations[v], env)
    return env


def _brute_force_exogenous(model: CausalModel):
    n = len(model.exogenous)
    valid = []
    for mask in range(1 << n):
        u_assign = {model.exogenous[i]: bool((mask >> i) & 1) for i in range(n)}
        if all(_eval_expr(rule, u_assign) for rule in model.background_rules.values()):
            valid.append(u_assign)
    return valid


def _random_dag_expr(rng, available):
    if len(available) == 1 or rng.random() < 0.3:
        a = rng.choice(available)
        return a if rng.random() < 0.6 else {"not": a}
    k = min(len(available), rng.randint(2, 3))
    chosen = rng.sample(available, k)
    lits = [c if rng.random() < 0.65 else {"not": c} for c in chosen]
    op = rng.choice(["all", "any", "xor", "implies"])
    if op in ("xor", "implies"):
        return {op: lits[:2]}
    return {op: lits}


class PrismTests(unittest.TestCase):
    def test_seeing_vs_doing_confounding(self):
        # Classic confounder U -> X and U -> Y, with NO causal edge X -> Y!
        model = CausalModel(
            exogenous=["u_heat"],
            equations={
                "ice_cream": "u_heat",
                "drowning": "u_heat",
            },
        )
        # Seeing ice_cream == True implies drowning == True (correlation!)
        self.assertEqual(model.snapshot({"ice_cream": True}).ask("drowning")["status"], "true")
        # Doing do(ice_cream = False) does NOT stop drowning (split!)
        self.assertEqual(model.intervene({"ice_cream": False}).ask("drowning")["status"], "split")
        # Counterfactual: given ice_cream=True & drowning=True, would banning ice_cream stop drowning? NO!
        cf = model.counterfactual(
            evidence={"ice_cream": True, "drowning": True},
            do={"ice_cream": False},
            query="drowning",
        )
        self.assertEqual(cf.status, "true")  # Drowning STILL happens!

    def test_halpern_pearl_preemption_suzy_billy(self):
        # Classic rock-throwing preemption:
        # Both Suzy and Billy throw; Suzy's rock hits first and shatters the bottle,
        # preventing Billy's rock from hitting.
        model = CausalModel(
            exogenous=["u_suzy", "u_billy"],
            equations={
                "suzy_throws": "u_suzy",
                "billy_throws": "u_billy",
                "suzy_hits": "suzy_throws",
                "billy_hits": {"all": ["billy_throws", {"not": "suzy_hits"}]},
                "bottle_shatters": {"any": ["suzy_hits", "billy_hits"]},
            },
        )
        ev = {"suzy_throws": True, "billy_throws": True}
        # Suzy is NOT a pure but-for cause (if she didn't throw, Billy would still shatter it!)
        # BUT holding contingency W = {billy_hits: False} fixed, Suzy IS an HP actual cause!
        res_suzy = model.actual_cause(evidence=ev, cause_var="suzy_throws", outcome="bottle_shatters")
        self.assertTrue(res_suzy["is_actual_cause"])
        self.assertFalse(res_suzy["is_but_for"])
        self.assertEqual(res_suzy["status"], "hp_actual_cause")
        self.assertEqual(res_suzy["contingency"], {"billy_hits": False})

        # Meanwhile Billy did NOT hit in the factual world, so Billy's throw is NOT an actual cause!
        res_billy = model.actual_cause(evidence=ev, cause_var="billy_throws", outcome="bottle_shatters")
        self.assertFalse(res_billy["is_actual_cause"])

    def test_reactor_trip_scenario(self):
        data = json.loads((ROOT / "examples/reactor_trip.json").read_text("utf-8"))
        model = read_model(data)
        levers = read_levers(data["levers"])
        # Evidence: alarm=True and core_safe=False -> could be u_surge=True OR u_pump_fault=True!
        # So simply do(manual_shutoff=False) does NOT guarantee core_safe across all consistent U
        # because u_pump_fault might be True!
        cf = model.counterfactual(
            evidence=data["evidence"],
            do={"manual_shutoff": False},
            query="core_safe",
        )
        self.assertEqual(cf.status, "split")

        # Minimal guaranteed control across EVERY consistent background world U:
        # Engaging backup_engaged=True (cost 2) GUARANTEES core_safe=True even if pump failed!
        ctrl = model.minimal_control("core_safe", levers, evidence=data["evidence"])
        self.assertEqual(ctrl.status, "controllable")
        self.assertEqual(ctrl.min_cost, 2)
        self.assertEqual(ctrl.optimal_interventions[0]["do"], {"backup_engaged": True})

    def test_cycle_detection(self):
        with self.assertRaises(ValueError):
            CausalModel(["u"], {"a": "b", "b": "a"})

    def test_exhaustive_brute_force_random_scms(self):
        """Verify observe, do, twin counterfactuals, and minimal_control against 2^|U| brute force on 120 DAGs."""
        rng = random.Random(2026122403)
        for case_idx in range(120):
            n_u = rng.randint(2, 4)
            n_v = rng.randint(3, 5)
            exog = [f"u{i}" for i in range(n_u)]
            eqs = {}
            avail = list(exog)
            for j in range(n_v):
                v = f"v{j}"
                eqs[v] = _random_dag_expr(rng, avail)
                avail.append(v)

            bg = {}
            if rng.random() < 0.35:
                bg["bg0"] = _random_dag_expr(rng, exog)

            model = CausalModel(exog, eqs, bg)
            u_worlds = _brute_force_exogenous(model)

            # Random evidence on 1-2 endogenous vars
            ev_vars = rng.sample(list(model.endogenous), rng.randint(1, 2))
            evidence = {v: rng.choice([True, False]) for v in ev_vars}

            # Random intervention on 1-2 endogenous vars
            do_vars = rng.sample(list(model.endogenous), rng.randint(1, 2))
            do_map = {v: rng.choice([True, False]) for v in do_vars}

            goal = _random_dag_expr(rng, list(model.endogenous))

            # 1. Brute-force counterfactual check
            consistent_u = []
            for u in u_worlds:
                fact = _simulate_scm(model, u, {})
                if all(fact[k] == val for k, val in evidence.items()):
                    consistent_u.append(u)

            cf = model.counterfactual(evidence=evidence, do=do_map, query=goal)
            if not consistent_u:
                self.assertEqual(cf.status, "conflict", f"cf conflict mismatch {case_idx}")
            else:
                cf_results = [_eval_expr(goal, _simulate_scm(model, u, do_map)) for u in consistent_u]
                yes_cnt = sum(1 for r in cf_results if r)
                no_cnt = len(cf_results) - yes_cnt
                exp_status = "true" if no_cnt == 0 else ("false" if yes_cnt == 0 else "split")
                self.assertEqual(cf.status, exp_status, f"cf status mismatch {case_idx}")
                self.assertEqual(cf.worlds, len(consistent_u), f"cf worlds mismatch {case_idx}")
                self.assertEqual(cf.yes, yes_cnt, f"cf yes mismatch {case_idx}")
                self.assertEqual(cf.no, no_cnt, f"cf no mismatch {case_idx}")

            # 2. Brute-force minimal_control check over 3 levers!
            lever_vars = rng.sample(list(model.endogenous), min(3, n_v))
            levers = [Lever(v, cost=rng.randint(1, 4)) for v in lever_vars]
            ctrl = model.minimal_control(goal, levers, evidence=evidence)

            if not consistent_u:
                self.assertEqual(ctrl.status, "conflict")
            else:
                # Check empty intervention
                if all(_eval_expr(goal, _simulate_scm(model, u, {})) for u in consistent_u):
                    self.assertEqual(ctrl.status, "already_guaranteed")
                    self.assertEqual(ctrl.min_cost, 0)
                else:
                    bf_best_cost = None
                    bf_opts = []
                    for r in range(1, len(levers) + 1):
                        for combo in combinations(levers, r):
                            cost = sum(lv.cost for lv in combo)
                            for vals in product(*(lv.values for lv in combo)):
                                dm = {lv.variable: val for lv, val in zip(combo, vals)}
                                if all(_eval_expr(goal, _simulate_scm(model, u, dm)) for u in consistent_u):
                                    if bf_best_cost is None or cost < bf_best_cost:
                                        bf_best_cost = cost
                                        bf_opts = [dm]
                                    elif cost == bf_best_cost:
                                        bf_opts.append(dm)
                    if bf_best_cost is None:
                        self.assertEqual(ctrl.status, "uncontrollable", f"ctrl mismatch {case_idx}")
                    else:
                        self.assertEqual(ctrl.status, "controllable", f"ctrl mismatch {case_idx}")
                        self.assertEqual(ctrl.min_cost, bf_best_cost, f"ctrl cost mismatch {case_idx}")
                        got_dos = sorted(tuple(sorted(x["do"].items())) for x in ctrl.optimal_interventions)
                        exp_dos = sorted(tuple(sorted(d.items())) for d in bf_opts)
                        self.assertEqual(got_dos, exp_dos, f"ctrl sets mismatch {case_idx}")

    def test_cli(self):
        proc = subprocess.run(
            [sys.executable, "-m", "prism", str(ROOT / "examples/reactor_trip.json")],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=True,
        )
        out = json.loads(proc.stdout)
        self.assertEqual(out["counterfactual"]["status"], "split")
        self.assertEqual(out["minimal_control"]["min_cost"], 2)


if __name__ == "__main__":
    unittest.main()
