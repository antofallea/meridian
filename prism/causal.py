"""Exact Structural Causal Models, do() interventions, twin-network counterfactuals & control.

Built directly on RIFT ROBDDs with zero third-party dependencies.
"""

from __future__ import annotations

from dataclasses import dataclass
from itertools import combinations, product
from typing import Any

from rift import LimitExceeded, Snapshot, compile_expr


def _collect_atoms(expr: Any, out: set[str]) -> None:
    if isinstance(expr, bool):
        return
    if isinstance(expr, str):
        out.add(expr)
        return
    if isinstance(expr, dict) and len(expr) == 1:
        op, arg = next(iter(expr.items()))
        if op == "not":
            _collect_atoms(arg, out)
            return
        if isinstance(arg, list):
            for item in arg:
                _collect_atoms(item, out)
            return
    raise ValueError(f"invalid RIFT expression: {expr!r}")


def _rename_expr(expr: Any, mapping: dict[str, str]) -> Any:
    if isinstance(expr, bool):
        return expr
    if isinstance(expr, str):
        return mapping.get(expr, expr)
    if isinstance(expr, dict) and len(expr) == 1:
        op, arg = next(iter(expr.items()))
        if op == "not":
            return {"not": _rename_expr(arg, mapping)}
        if isinstance(arg, list):
            return {op: [_rename_expr(item, mapping) for item in arg]}
    raise ValueError(f"invalid RIFT expression: {expr!r}")


@dataclass(frozen=True)
class Lever:
    """An intervenable endogenous variable with integer intervention cost."""

    variable: str
    cost: int = 1
    values: tuple[bool, ...] = (False, True)

    def __post_init__(self):
        if not isinstance(self.variable, str) or not self.variable.strip():
            raise ValueError("lever variable must be a nonempty string")
        if type(self.cost) is not int or self.cost <= 0:
            raise ValueError("lever cost must be a positive integer")
        if not self.values or any(type(v) is not bool for v in self.values):
            raise ValueError("lever values must be a nonempty tuple of booleans")


def read_levers(spec) -> tuple[Lever, ...]:
    if isinstance(spec, dict):
        out = []
        for var, item in spec.items():
            if not isinstance(item, dict):
                raise ValueError(f"lever {var!r} must be an object")
            vals = item.get("values", [False, True])
            out.append(Lever(variable=var, cost=item.get("cost", 1), values=tuple(vals)))
        return tuple(out)
    if isinstance(spec, list):
        out = []
        for item in spec:
            if not isinstance(item, dict) or "variable" not in item:
                raise ValueError("each lever needs 'variable'")
            vals = item.get("values", [False, True])
            out.append(
                Lever(variable=item["variable"], cost=item.get("cost", 1), values=tuple(vals))
            )
        return tuple(out)
    raise ValueError("levers must be an object or array")


@dataclass(frozen=True)
class CounterfactualReport:
    """Result of an exact twin-network counterfactual query."""

    status: str  # "true" | "false" | "split" | "conflict"
    worlds: int
    yes: int
    no: int
    witnesses: dict[str, dict[str, dict[str, bool]] | None]
    changes: tuple[str, ...] = ()

    def to_dict(self) -> dict[str, Any]:
        out: dict[str, Any] = {
            "status": self.status,
            "worlds": self.worlds,
            "yes": self.yes,
            "no": self.no,
            "witnesses": self.witnesses,
        }
        if self.changes:
            out["changes"] = list(self.changes)
        return out


@dataclass(frozen=True)
class ControlReport:
    """Result of exact minimal guaranteed intervention synthesis."""

    status: str  # "already_guaranteed" | "controllable" | "uncontrollable" | "conflict"
    min_cost: int | None
    optimal_interventions: tuple[dict[str, Any], ...]
    counterexample_exogenous: dict[str, bool] | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "status": self.status,
            "min_cost": self.min_cost,
            "optimal_interventions": list(self.optimal_interventions),
            "counterexample_exogenous": self.counterexample_exogenous,
        }


class CausalModel:
    """Exact Boolean Structural Causal Model (SCM) compiled to RIFT ROBDDs."""

    def __init__(
        self,
        exogenous: list[str] | tuple[str, ...],
        equations: dict[str, Any],
        background_rules: dict[str, Any] | None = None,
        *,
        max_nodes: int = 100_000,
    ):
        if isinstance(exogenous, str) or not isinstance(equations, dict):
            raise ValueError("exogenous must be a sequence and equations a dict")
        self.exogenous = tuple(exogenous)
        if len(set(self.exogenous)) != len(self.exogenous):
            raise ValueError("duplicate exogenous variable")
        for u in self.exogenous:
            if not isinstance(u, str) or not u.strip() or u.startswith("cf__"):
                raise ValueError(f"invalid exogenous variable name: {u!r}")

        self.equations = dict(equations)
        for v in self.equations:
            if not isinstance(v, str) or not v.strip() or v.startswith("cf__"):
                raise ValueError(f"invalid endogenous variable name: {v!r}")
            if v in self.exogenous:
                raise ValueError(f"variable cannot be both exogenous and endogenous: {v!r}")

        self.background_rules = dict(background_rules or {})
        self.max_nodes = max_nodes

        # Validate references & topological order (must be a DAG!)
        all_known = set(self.exogenous) | set(self.equations)
        for label, expr in self.background_rules.items():
            refs: set[str] = set()
            _collect_atoms(expr, refs)
            bad = refs - set(self.exogenous)
            if bad:
                raise ValueError(
                    f"background rule {label!r} references non-exogenous atom(s): {sorted(bad)}"
                )

        parents: dict[str, set[str]] = {}
        for v, expr in self.equations.items():
            refs = set()
            _collect_atoms(expr, refs)
            unknown = refs - all_known
            if unknown:
                raise ValueError(f"equation {v!r} references unknown atom(s): {sorted(unknown)}")
            if v in refs:
                raise ValueError(f"self-cycle in equation for {v!r}")
            parents[v] = refs & set(self.equations)

        # Kahn's topological sort (deterministic lexicographic tie-breaking)
        indeg = {v: len(parents[v]) for v in self.equations}
        children: dict[str, list[str]] = {v: [] for v in self.equations}
        for v, ps in parents.items():
            for p in ps:
                children[p].append(v)
        ready = sorted(v for v, deg in indeg.items() if deg == 0)
        order: list[str] = []
        while ready:
            cur = ready.pop(0)
            order.append(cur)
            for ch in children[cur]:
                indeg[ch] -= 1
                if indeg[ch] == 0:
                    ready.append(ch)
                    ready.sort()
        if len(order) != len(self.equations):
            raise ValueError("structural equations contain a causal cycle")
        self.endogenous = tuple(order)
        self.atoms = list(self.exogenous + self.endogenous)
        self.parents = {v: tuple(sorted(parents[v])) for v in self.endogenous}

    def snapshot(self, observations: dict[str, bool] | None = None) -> Snapshot:
        """Build the observational RIFT Snapshot (Rung 1: Seeing)."""
        rules: dict[str, Any] = {}
        for label, expr in self.background_rules.items():
            rules[f"bg:{label}"] = expr
        for v in self.endogenous:
            rules[f"eq:{v}"] = {"iff": [v, self.equations[v]]}
        state = Snapshot.create(self.atoms, rules, max_nodes=self.max_nodes)
        if observations:
            for var, val in observations.items():
                if var not in self.atoms:
                    raise ValueError(f"unknown variable in observations: {var!r}")
                state = state.assume(f"obs:{var}", var, val)
        return state

    def intervene(
        self,
        do: dict[str, bool],
        *,
        observations: dict[str, bool] | None = None,
    ) -> Snapshot:
        """Build the post-intervention RIFT Snapshot under do(X = x) (Rung 2: Doing).

        Surgically replaces each intervened endogenous variable's structural equation
        with its forced constant while preserving exogenous background rules.
        """
        for var, val in do.items():
            if var not in self.equations:
                raise ValueError(f"can only intervene on endogenous variable, got {var!r}")
            if type(val) is not bool:
                raise ValueError(f"intervention value for {var!r} must be bool")

        rules: dict[str, Any] = {}
        for label, expr in self.background_rules.items():
            rules[f"bg:{label}"] = expr
        for v in self.endogenous:
            if v in do:
                rules[f"do:{v}"] = v if do[v] else {"not": v}
            else:
                rules[f"eq:{v}"] = {"iff": [v, self.equations[v]]}
        state = Snapshot.create(self.atoms, rules, max_nodes=self.max_nodes)
        if observations:
            for var, val in observations.items():
                if var not in self.atoms:
                    raise ValueError(f"unknown variable in observations: {var!r}")
                state = state.assume(f"obs:{var}", var, val)
        return state

    def _build_twin(
        self,
        evidence: dict[str, bool],
        do: dict[str, bool],
    ) -> tuple[Snapshot, dict[str, str]]:
        """Compile Pearl's exact Twin Network sharing exogenous U across factual V and counterfactual V'."""
        for var, val in evidence.items():
            if var not in self.atoms:
                raise ValueError(f"unknown variable in evidence: {var!r}")
            if type(val) is not bool:
                raise ValueError(f"evidence value for {var!r} must be bool")
        for var, val in do.items():
            if var not in self.equations:
                raise ValueError(f"can only intervene on endogenous variable, got {var!r}")
            if type(val) is not bool:
                raise ValueError(f"intervention value for {var!r} must be bool")

        cf_map = {v: f"cf__{v}" for v in self.endogenous}
        # Interleave factual and counterfactual variables right after exogenous U for compact ROBDD!
        twin_atoms = list(self.exogenous)
        for v in self.endogenous:
            twin_atoms.append(v)
            twin_atoms.append(cf_map[v])

        rules: dict[str, Any] = {}
        for label, expr in self.background_rules.items():
            rules[f"bg:{label}"] = expr
        for v in self.endogenous:
            rules[f"eq:{v}"] = {"iff": [v, self.equations[v]]}
        for var, val in evidence.items():
            rules[f"ev:{var}"] = var if val else {"not": var}
        for v in self.endogenous:
            cf_v = cf_map[v]
            if v in do:
                rules[f"cf_do:{v}"] = cf_v if do[v] else {"not": cf_v}
            else:
                rules[f"cf_eq:{v}"] = {"iff": [cf_v, _rename_expr(self.equations[v], cf_map)]}

        return Snapshot.create(twin_atoms, rules, max_nodes=self.max_nodes), cf_map

    def _split_twin_witness(
        self, assign: dict[str, bool] | None, cf_map: dict[str, str]
    ) -> dict[str, dict[str, bool]] | None:
        if assign is None:
            return None
        return {
            "exogenous": {u: assign[u] for u in self.exogenous},
            "factual": {v: assign[v] for v in self.endogenous},
            "counterfactual": {v: assign[cf_map[v]] for v in self.endogenous},
        }

    def counterfactual(
        self,
        *,
        evidence: dict[str, bool],
        do: dict[str, bool],
        query: Any,
    ) -> CounterfactualReport:
        """Exact Rung-3 counterfactual: given `evidence`, would `query` hold under `do`?"""
        twin, cf_map = self._build_twin(evidence, do)
        cf_query = _rename_expr(query, cf_map)
        ans = twin.ask(cf_query, explain=True)
        witnesses = {
            "yes": self._split_twin_witness(ans["witnesses"]["yes"], cf_map),
            "no": self._split_twin_witness(ans["witnesses"]["no"], cf_map),
        }
        changes = tuple(
            ch for ch in ans.get("changes", []) if ch in self.exogenous
        )
        return CounterfactualReport(
            status=ans["status"],
            worlds=ans["worlds"],
            yes=ans["yes"],
            no=ans["no"],
            witnesses=witnesses,
            changes=changes,
        )

    def actual_cause(
        self,
        *,
        evidence: dict[str, bool],
        cause_var: str,
        outcome: Any,
        max_contingency: int = 3,
    ) -> dict[str, Any]:
        """Test exact But-For and Halpern-Pearl (modified HP) actual causation across all consistent U.

        Checks:
          AC1: Both `cause_var == cause_val` and `outcome == True` hold across all factual worlds consistent with `evidence`.
          AC2 (Modified HP): There exists a contingency set W (disjoint from {cause_var}) of size <= max_contingency
               such that holding W fixed at its factual values and flipping `do(cause_var = not cause_val)`
               refutes `outcome` across ALL consistent background worlds U!
        """
        if cause_var not in self.equations:
            raise ValueError(f"cause_var must be endogenous, got {cause_var!r}")
        factual = self.snapshot(evidence)
        if factual.root == 0:
            return {"status": "conflict", "is_actual_cause": False, "is_but_for": False}

        c_check = factual.ask(cause_var)
        if c_check["status"] not in ("true", "false"):
            return {
                "status": "ambiguous_cause",
                "is_actual_cause": False,
                "is_but_for": False,
                "detail": f"{cause_var} is not determined by evidence",
            }
        cause_val = c_check["status"] == "true"

        out_check = factual.ask(outcome)
        if out_check["status"] != "true":
            return {
                "status": "outcome_not_factual",
                "is_actual_cause": False,
                "is_but_for": False,
                "detail": "outcome does not hold across all factual worlds consistent with evidence",
            }

        # Step 1: Pure But-For test (W = empty)
        bf = self.counterfactual(evidence=evidence, do={cause_var: not cause_val}, query=outcome)
        if bf.status == "false":
            return {
                "status": "but_for_cause",
                "is_actual_cause": True,
                "is_but_for": True,
                "cause": {cause_var: cause_val},
                "contingency": {},
                "counterfactual_worlds": bf.worlds,
            }

        # Step 2: Modified HP contingency search over endogenous variables whose factual value is fixed
        fixed_others: dict[str, bool] = {}
        for v in self.endogenous:
            if v == cause_var:
                continue
            v_ans = factual.ask(v)
            if v_ans["status"] in ("true", "false"):
                fixed_others[v] = v_ans["status"] == "true"

        other_vars = sorted(fixed_others)
        for size in range(1, min(max_contingency, len(other_vars)) + 1):
            for subset in combinations(other_vars, size):
                do_map = {cause_var: not cause_val}
                for w_var in subset:
                    do_map[w_var] = fixed_others[w_var]
                cf = self.counterfactual(evidence=evidence, do=do_map, query=outcome)
                if cf.status == "false":
                    return {
                        "status": "hp_actual_cause",
                        "is_actual_cause": True,
                        "is_but_for": False,
                        "cause": {cause_var: cause_val},
                        "contingency": {w_var: fixed_others[w_var] for w_var in subset},
                        "counterfactual_worlds": cf.worlds,
                    }

        return {
            "status": "not_actual_cause",
            "is_actual_cause": False,
            "is_but_for": False,
            "cause": {cause_var: cause_val},
            "but_for_status": bf.status,
            "witnesses": bf.witnesses,
        }

    def minimal_control(
        self,
        goal: Any,
        levers,
        *,
        evidence: dict[str, bool] | None = None,
        max_levers: int = 10,
    ) -> ControlReport:
        """Synthesize ALL minimum-cost intervention sets do(...) that GUARANTEE `goal`
        across EVERY background world U consistent with `evidence`.
        """
        levers = tuple(levers)
        if len({lv.variable for lv in levers}) != len(levers):
            raise ValueError("duplicate lever variable")
        if len(levers) > max_levers:
            raise LimitExceeded(f"at most {max_levers} levers supported")
        for lv in levers:
            if lv.variable not in self.equations:
                raise ValueError(f"lever variable {lv.variable!r} must be endogenous")

        ev = dict(evidence or {})
        # First check empty intervention (cost 0)
        base_cf = self.counterfactual(evidence=ev, do={}, query=goal)
        if base_cf.status == "conflict":
            return ControlReport("conflict", None, ())
        if base_cf.status == "true":
            return ControlReport(
                "already_guaranteed",
                0,
                ({"do": {}, "cost": 0, "worlds": base_cf.worlds},),
            )

        # Enumerate candidate intervention sets in increasing order of cost!
        # Since levers <= 10, we can prune by best_cost cleanly.
        candidates: list[tuple[int, int, tuple[tuple[str, bool], ...]]] = []
        n = len(levers)
        for r in range(1, n + 1):
            for combo in combinations(levers, r):
                cost = sum(lv.cost for lv in combo)
                for vals in product(*(lv.values for lv in combo)):
                    assign = tuple(sorted((lv.variable, val) for lv, val in zip(combo, vals)))
                    candidates.append((cost, r, assign))
        candidates.sort()

        best_cost: int | None = None
        optimal: list[dict[str, Any]] = []
        for cost, _, assign in candidates:
            if best_cost is not None and cost > best_cost:
                break
            do_map = dict(assign)
            cf = self.counterfactual(evidence=ev, do=do_map, query=goal)
            if cf.status == "true":
                best_cost = cost
                optimal.append({"do": do_map, "cost": cost, "worlds": cf.worlds})

        if optimal:
            return ControlReport("controllable", best_cost, tuple(optimal))

        counterexample = (
            base_cf.witnesses["no"]["exogenous"] if base_cf.witnesses["no"] else None
        )
        return ControlReport("uncontrollable", None, (), counterexample_exogenous=counterexample)


def read_model(data: dict[str, Any]) -> CausalModel:
    if not isinstance(data, dict):
        raise ValueError("causal case must be a JSON object")
    return CausalModel(
        exogenous=data["exogenous"],
        equations=data["equations"],
        background_rules=data.get("background_rules", {}),
    )
