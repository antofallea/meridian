"""Exact safe actions, Maximin, Minimax-Regret, Pareto dominance & Sense-Then-Act VoI.

Every bound, regret, dominance proof, and contingent sense-then-act policy is
computed directly over RIFT ROBDDs with exact integer arithmetic and explicit
witness worlds.
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import cache
from typing import Any

from rift import LimitExceeded, Snapshot, compile_expr


@dataclass(frozen=True)
class PayoffTerm:
    """An integer utility contribution activated whenever `expr` holds in a world."""

    expr: Any
    value: int
    label: str = ""

    def __post_init__(self):
        if type(self.value) is not int:
            raise ValueError("payoff term value must be an integer")
        if not isinstance(self.label, str):
            raise ValueError("payoff term label must be a string")


@dataclass(frozen=True)
class Action:
    """A candidate action with integer payoff terms and an optional hard safety invariant."""

    name: str
    terms: tuple[PayoffTerm, ...] = ()
    base: int = 0
    safe_if: Any = True
    description: str = ""

    def __post_init__(self):
        if not isinstance(self.name, str) or not self.name.strip():
            raise ValueError("action name must be a nonempty string")
        if type(self.base) is not int:
            raise ValueError("action base payoff must be an integer")
        if not isinstance(self.description, str):
            raise ValueError("action description must be a string")


@dataclass(frozen=True)
class ActionProbe:
    """A binary measurement with positive integer cost (compatible with PARALLAX Probe)."""

    name: str
    expr: Any
    cost: int
    prompt: str = ""

    def __post_init__(self):
        if not isinstance(self.name, str) or not self.name.strip():
            raise ValueError("probe name must be a nonempty string")
        if type(self.cost) is not int or self.cost <= 0:
            raise ValueError("probe cost must be a positive integer")
        if not isinstance(self.prompt, str):
            raise ValueError("probe prompt must be a string")


def read_actions(spec) -> tuple[Action, ...]:
    """Parse actions from a JSON object mapping name -> action spec."""
    if not isinstance(spec, dict) or not spec:
        raise ValueError("actions must be a nonempty object")
    out = []
    for name, item in spec.items():
        if not isinstance(item, dict):
            raise ValueError(f"action {name!r} must be an object")
        raw_terms = item.get("terms", [])
        if not isinstance(raw_terms, list):
            raise ValueError(f"action {name!r} terms must be a list")
        terms = tuple(
            PayoffTerm(
                expr=t["expr"],
                value=t["value"],
                label=t.get("label", ""),
            )
            for t in raw_terms
        )
        out.append(
            Action(
                name=name,
                terms=terms,
                base=item.get("base", 0),
                safe_if=item.get("safe_if", True),
                description=item.get("description", ""),
            )
        )
    return tuple(out)


def read_probes(spec) -> tuple[ActionProbe, ...]:
    """Parse probes from a JSON object mapping name -> probe spec."""
    if not isinstance(spec, dict):
        raise ValueError("probes must be an object")
    out = []
    for name, item in spec.items():
        if not isinstance(item, dict) or "expr" not in item or "cost" not in item:
            raise ValueError(f"probe {name!r} needs 'expr' and integer 'cost'")
        out.append(
            ActionProbe(
                name=name,
                expr=item["expr"],
                cost=item["cost"],
                prompt=item.get("prompt", ""),
            )
        )
    return tuple(out)


def _compile_action(diagram, action: Action):
    safe_ref = compile_expr(diagram, action.safe_if)
    compiled_terms = tuple(
        (compile_expr(diagram, t.expr), t.value)
        for t in action.terms
        if t.value != 0
    )
    return safe_ref, action.base, compiled_terms


def _optimize_linear_on_root(
    diagram,
    root: int,
    base: int,
    terms: tuple[tuple[int, int], ...],
    *,
    maximize: bool,
    max_states: int = 100_000,
) -> tuple[int, int]:
    """Exact min or max of base + sum(v_i * 1[w |= t_i]) over worlds in `root`.

    Returns (extreme_value, achieving_subroot).
    """
    if root == 0:
        raise ValueError("cannot optimize over empty world set")

    # Merge identical ROBDD term handles to reduce branching
    merged: dict[int, int] = {}
    const_shift = base
    for tref, val in terms:
        if tref == 0:
            continue
        if tref == 1:
            const_shift += val
            continue
        merged[tref] = merged.get(tref, 0) + val

    active = tuple(
        sorted(
            ((tref, val) for tref, val in merged.items() if val != 0),
            key=lambda kv: (-abs(kv[1]), kv[0]),
        )
    )
    k = len(active)
    visited = 0

    @cache
    def solve(cur: int, idx: int) -> tuple[int, int]:
        nonlocal visited
        visited += 1
        if visited > max_states:
            raise LimitExceeded("payoff optimization state limit exceeded")
        if idx == k:
            return 0, cur
        tref, val = active[idx]
        yes = diagram.both(cur, tref)
        if yes == cur:
            sub_val, sub_root = solve(cur, idx + 1)
            return val + sub_val, sub_root
        if yes == 0:
            return solve(cur, idx + 1)
        no = diagram.ite(tref, 0, cur)
        y_val, y_root = solve(yes, idx + 1)
        y_total = val + y_val
        n_val, n_root = solve(no, idx + 1)
        if maximize:
            if y_total > n_val:
                return y_total, y_root
            if n_val > y_total:
                return n_val, n_root
            return y_total, diagram.ite(y_root, 1, n_root)
        else:
            if y_total < n_val:
                return y_total, y_root
            if n_val < y_total:
                return n_val, n_root
            return y_total, diagram.ite(y_root, 1, n_root)

    val, best_root = solve(root, 0)
    return const_shift + val, best_root


@dataclass(frozen=True)
class ActionEval:
    """Exact safety and payoff envelope of one action on a world set."""

    name: str
    safe: bool
    min_payoff: int | None
    max_payoff: int | None
    min_witness: dict[str, bool] | None
    max_witness: dict[str, bool] | None
    unsafe_witness: dict[str, bool] | None

    def to_dict(self) -> dict[str, Any]:
        return {
            "name": self.name,
            "safe": self.safe,
            "min_payoff": self.min_payoff,
            "max_payoff": self.max_payoff,
            "min_witness": self.min_witness,
            "max_witness": self.max_witness,
            "unsafe_witness": self.unsafe_witness,
        }


def evaluate_action(
    state: Snapshot,
    action: Action,
    *,
    max_states: int = 100_000,
) -> ActionEval:
    """Compute exact safety status and min/max payoff bounds with witness worlds."""
    if state.root == 0:
        return ActionEval(action.name, False, None, None, None, None, None)
    d = state.diagram
    safe_ref, base, compiled_terms = _compile_action(d, action)
    unsafe_root = d.ite(safe_ref, 0, state.root)
    is_safe = unsafe_root == 0
    min_val, min_root = _optimize_linear_on_root(
        d, state.root, base, compiled_terms, maximize=False, max_states=max_states
    )
    max_val, max_root = _optimize_linear_on_root(
        d, state.root, base, compiled_terms, maximize=True, max_states=max_states
    )
    return ActionEval(
        name=action.name,
        safe=is_safe,
        min_payoff=min_val,
        max_payoff=max_val,
        min_witness=d.witness(min_root),
        max_witness=d.witness(max_root),
        unsafe_witness=None if is_safe else d.witness(unsafe_root),
    )


@dataclass(frozen=True)
class DecisionChoice:
    """Exact optimal action recommendation under Maximin or Minimax-Regret."""

    status: str  # "optimal" | "unsafe" | "conflict"
    criterion: str
    worlds: int
    action: str | None
    score: int | None  # min_payoff for maximin; max_regret for minimax_regret
    witness: dict[str, bool] | None
    oracle_action: str | None
    candidates: tuple[dict[str, Any], ...]

    def to_dict(self) -> dict[str, Any]:
        return {
            "status": self.status,
            "criterion": self.criterion,
            "worlds": self.worlds,
            "action": self.action,
            "score": self.score,
            "witness": self.witness,
            "oracle_action": self.oracle_action,
            "candidates": list(self.candidates),
        }


def _validate_actions(actions) -> tuple[Action, ...]:
    actions = tuple(actions)
    if not actions:
        raise ValueError("at least one action is required")
    if len({a.name for a in actions}) != len(actions):
        raise ValueError("duplicate action name")
    return actions


def maximin(
    state: Snapshot,
    actions,
    *,
    require_safe: bool = True,
    max_states: int = 100_000,
) -> DecisionChoice:
    """Exact Wald Maximin: maximize guaranteed worst-case payoff over safe actions."""
    actions = _validate_actions(actions)
    if state.root == 0:
        return DecisionChoice("conflict", "maximin", 0, None, None, None, None, ())
    evals = [evaluate_action(state, a, max_states=max_states) for a in actions]
    admissible = [e for e in evals if (e.safe or not require_safe)]
    candidates = tuple(e.to_dict() for e in evals)
    if not admissible:
        return DecisionChoice(
            "unsafe", "maximin", state.count, None, None, None, None, candidates
        )
    # Maximize min_payoff, tie-break by higher max_payoff, then lexicographic name
    best = min(admissible, key=lambda e: (-e.min_payoff, -e.max_payoff, e.name))
    return DecisionChoice(
        status="optimal",
        criterion="maximin",
        worlds=state.count,
        action=best.name,
        score=best.min_payoff,
        witness=best.min_witness,
        oracle_action=None,
        candidates=candidates,
    )


def _compute_regret_on_root(
    d,
    root: int,
    compiled_all: list[tuple[Action, int, int, tuple[tuple[int, int], ...]]],
    target_idx: int,
    *,
    oracle_scope: str = "world_safe",
    max_states: int = 100_000,
) -> tuple[int, int, str]:
    """Exact worst-case regret of action `target_idx` on world-set `root`.

    Uses the exact minimax swap identity:
        max_{w in S} [ max_{a' in C(w)} u(a', w) - u(a, w) ]
      = max_{a'} max_{w in S ∩ dom(a')} (u(a', w) - u(a, w)).
    Returns (max_regret, worst_world_root, best_oracle_action_name).
    """
    action_a, safe_a, base_a, terms_a = compiled_all[target_idx]
    neg_terms_a = tuple((tref, -val) for tref, val in terms_a)

    best_regret: int | None = None
    best_root = root
    best_oracle = action_a.name

    for idx_b, (action_b, safe_b, base_b, terms_b) in enumerate(compiled_all):
        if oracle_scope == "world_safe":
            dom = d.both(root, safe_b)
        elif oracle_scope == "globally_safe":
            if d.both(root, safe_b) != root:
                continue
            dom = root
        elif oracle_scope == "all":
            dom = root
        else:
            raise ValueError("oracle_scope must be 'world_safe', 'globally_safe', or 'all'")

        if dom == 0:
            continue

        if idx_b == target_idx:
            val, wroot = 0, dom
        else:
            diff_terms = terms_b + neg_terms_a
            val, wroot = _optimize_linear_on_root(
                d, dom, base_b - base_a, diff_terms, maximize=True, max_states=max_states
            )
        if best_regret is None or val > best_regret:
            best_regret = val
            best_root = wroot
            best_oracle = action_b.name

    assert best_regret is not None
    return best_regret, best_root, best_oracle


def minimax_regret(
    state: Snapshot,
    actions,
    *,
    require_safe: bool = True,
    oracle_scope: str = "world_safe",
    max_states: int = 100_000,
) -> DecisionChoice:
    """Exact Savage Minimax-Regret over safe actions against a clairvoyant oracle."""
    actions = _validate_actions(actions)
    if state.root == 0:
        return DecisionChoice("conflict", "minimax_regret", 0, None, None, None, None, ())
    d = state.diagram
    compiled = [(a, *_compile_action(d, a)) for a in actions]

    rows = []
    admissible = []
    for idx, (action, safe_ref, base, terms) in enumerate(compiled):
        unsafe_root = d.ite(safe_ref, 0, state.root)
        is_safe = unsafe_root == 0
        min_v, _ = _optimize_linear_on_root(
            d, state.root, base, terms, maximize=False, max_states=max_states
        )
        max_v, _ = _optimize_linear_on_root(
            d, state.root, base, terms, maximize=True, max_states=max_states
        )
        regret_val, regret_root, oracle_name = _compute_regret_on_root(
            d,
            state.root,
            compiled,
            idx,
            oracle_scope=oracle_scope,
            max_states=max_states,
        )
        row = {
            "name": action.name,
            "safe": is_safe,
            "max_regret": regret_val,
            "oracle_action": oracle_name,
            "regret_witness": d.witness(regret_root),
            "min_payoff": min_v,
            "max_payoff": max_v,
            "unsafe_witness": None if is_safe else d.witness(unsafe_root),
        }
        rows.append(row)
        if is_safe or not require_safe:
            admissible.append(row)

    if not admissible:
        return DecisionChoice(
            "unsafe", "minimax_regret", state.count, None, None, None, None, tuple(rows)
        )
    best = min(admissible, key=lambda r: (r["max_regret"], -r["min_payoff"], r["name"]))
    return DecisionChoice(
        status="optimal",
        criterion="minimax_regret",
        worlds=state.count,
        action=best["name"],
        score=best["max_regret"],
        witness=best["regret_witness"],
        oracle_action=best["oracle_action"],
        candidates=tuple(rows),
    )


@dataclass(frozen=True)
class ParetoReport:
    """Exact dominance analysis and non-dominated action frontier over a RIFT world set."""

    status: str  # "ok" | "unsafe" | "conflict"
    worlds: int
    frontier: tuple[str, ...]
    dominated: tuple[dict[str, Any], ...]
    unsafe: tuple[str, ...]

    def to_dict(self) -> dict[str, Any]:
        return {
            "status": self.status,
            "worlds": self.worlds,
            "frontier": list(self.frontier),
            "dominated": list(self.dominated),
            "unsafe": list(self.unsafe),
        }


def pareto(
    state: Snapshot,
    actions,
    *,
    require_safe: bool = True,
    max_states: int = 100_000,
) -> ParetoReport:
    """Compute exact world-wise dominance and the non-dominated safe action frontier.

    Action A weakly dominates B on world-set S iff:
        min_{w in S} (u(A, w) - u(B, w)) >= 0  AND
        max_{w in S} (u(A, w) - u(B, w)) > 0.
    """
    actions = _validate_actions(actions)
    if state.root == 0:
        return ParetoReport("conflict", 0, (), (), ())
    d = state.diagram
    compiled = [(a, *_compile_action(d, a)) for a in actions]

    admissible = []
    unsafe_names = []
    for item in compiled:
        action, safe_ref, _, _ = item
        if d.ite(safe_ref, 0, state.root) == 0 or not require_safe:
            admissible.append(item)
        else:
            unsafe_names.append(action.name)

    if not admissible:
        return ParetoReport("unsafe", state.count, (), (), tuple(sorted(unsafe_names)))

    dominated_info: list[dict[str, Any]] = []
    frontier: list[str] = []

    for i, (act_b, _, base_b, terms_b) in enumerate(admissible):
        neg_b = tuple((tref, -val) for tref, val in terms_b)
        dominator = None
        for j, (act_a, _, base_a, terms_a) in enumerate(admissible):
            if i == j:
                continue
            diff_terms = terms_a + neg_b
            min_diff, _ = _optimize_linear_on_root(
                d, state.root, base_a - base_b, diff_terms, maximize=False, max_states=max_states
            )
            if min_diff < 0:
                continue
            max_diff, win_root = _optimize_linear_on_root(
                d, state.root, base_a - base_b, diff_terms, maximize=True, max_states=max_states
            )
            if max_diff > 0:
                dominator = {
                    "action": act_b.name,
                    "dominated_by": act_a.name,
                    "strict": min_diff > 0,
                    "min_advantage": min_diff,
                    "max_advantage": max_diff,
                    "strict_witness": d.witness(win_root),
                }
                break
        if dominator is not None:
            dominated_info.append(dominator)
        else:
            frontier.append(act_b.name)

    return ParetoReport(
        status="ok",
        worlds=state.count,
        frontier=tuple(sorted(frontier)),
        dominated=tuple(dominated_info),
        unsafe=tuple(sorted(unsafe_names)),
    )


@dataclass(frozen=True)
class PolicyNode:
    """Exact contingent Sense-Then-Act policy tree."""

    status: str  # "act" | "sense" | "unsafe" | "conflict"
    criterion: str
    worlds: int
    value: int | None  # guaranteed net value (maximin) or total regret+spend (minimax_regret)
    act_now_value: int | None
    voi: int | str | None  # exact net gain of sensing over acting now, or "unlocks_safety"
    action: str | None = None
    probe: str | None = None
    probe_cost: int | None = None
    probe_prompt: str | None = None
    yes: PolicyNode | None = None
    no: PolicyNode | None = None

    def report(self, *, tree: bool = True) -> dict[str, Any]:
        out: dict[str, Any] = {
            "status": self.status,
            "criterion": self.criterion,
            "worlds": self.worlds,
            "value": self.value,
            "act_now_value": self.act_now_value,
            "voi": self.voi,
        }
        if self.action is not None:
            out["action"] = self.action
        if self.probe is not None:
            out["probe"] = self.probe
            out["probe_cost"] = self.probe_cost
            if self.probe_prompt:
                out["probe_prompt"] = self.probe_prompt
            if tree and self.yes is not None and self.no is not None:
                out["yes"] = self.yes.report(tree=True)
                out["no"] = self.no.report(tree=True)
        return out


def plan_act(
    state: Snapshot,
    actions,
    probes=(),
    *,
    budget: int | None = None,
    criterion: str = "maximin",
    oracle_scope: str = "world_safe",
    max_probes: int = 12,
    max_states: int = 12_000,
) -> PolicyNode:
    """Exact Joint Sense-Then-Act Optimal Policy (Active Epistemic Value of Information).

    At each reachable world-set S and remaining probe budget b:
      - Computes the best safe immediate action value (Act Now).
      - Evaluates every informative probe p with cost(p) <= b.
      - Buys a probe ONLY if it strictly improves guaranteed worst-case net outcome
        (or unlocks a safe policy when no safe action exists right now!).

    For criterion == 'maximin':
        Maximize worst-case (payoff - total_probe_cost).
    For criterion == 'minimax_regret':
        Minimize worst-case (savage_regret + total_probe_cost).
    """
    if criterion not in ("maximin", "minimax_regret"):
        raise ValueError("criterion must be 'maximin' or 'minimax_regret'")
    if budget is not None and (type(budget) is not int or budget < 0):
        raise ValueError("budget must be a nonnegative integer")
    actions = _validate_actions(actions)
    probes = tuple(probes)
    if len({p.name for p in probes}) != len(probes):
        raise ValueError("duplicate probe name")
    if len(probes) > max_probes:
        raise LimitExceeded(f"at most {max_probes} probes per policy")

    if state.root == 0:
        return PolicyNode("conflict", criterion, 0, None, None, None)

    d = state.diagram
    compiled_actions = [(a, *_compile_action(d, a)) for a in actions]
    compiled_probes = [(p, compile_expr(d, p.expr)) for p in probes]
    max_possible_spend = sum(p.cost for p in probes)
    eff_budget = max_possible_spend if budget is None else min(budget, max_possible_spend)
    visited = 0

    @cache
    def best_immediate(root: int) -> tuple[str | None, int | None]:
        best_name: str | None = None
        best_val: int | None = None
        for idx, (action, safe_ref, base, terms) in enumerate(compiled_actions):
            if d.ite(safe_ref, 0, root) != 0:
                continue  # Unsafe in at least one world of `root`
            if criterion == "maximin":
                val, _ = _optimize_linear_on_root(d, root, base, terms, maximize=False)
                if best_val is None or val > best_val or (val == best_val and action.name < best_name):
                    best_val = val
                    best_name = action.name
            else:
                val, _, _ = _compute_regret_on_root(
                    d, root, compiled_actions, idx, oracle_scope=oracle_scope
                )
                if best_val is None or val < best_val or (val == best_val and action.name < best_name):
                    best_val = val
                    best_name = action.name
        return best_name, best_val

    @cache
    def solve(root: int, rem: int) -> PolicyNode:
        nonlocal visited
        visited += 1
        if visited > max_states:
            raise LimitExceeded("sense-then-act planner state limit exceeded")
        size = d.count(root)
        act_name, act_val = best_immediate(root)

        best_node: PolicyNode | None = None
        if act_name is not None:
            best_node = PolicyNode(
                status="act",
                criterion=criterion,
                worlds=size,
                value=act_val,
                act_now_value=act_val,
                voi=0,
                action=act_name,
            )

        best_probe_key = None
        best_probe_node: PolicyNode | None = None

        for probe, term in compiled_probes:
            if probe.cost > rem:
                continue
            pos = d.both(root, term)
            if pos in (0, root):
                continue
            neg = d.ite(term, 0, root)
            left = solve(pos, rem - probe.cost)
            if left.status == "unsafe":
                continue
            right = solve(neg, rem - probe.cost)
            if right.status == "unsafe":
                continue

            if criterion == "maximin":
                net = min(left.value, right.value) - probe.cost
                improves = (act_val is None) or (net > act_val)
                if not improves:
                    continue
                voi: int | str = "unlocks_safety" if act_val is None else (net - act_val)
                key = (-net, probe.cost, probe.name)
            else:
                total_loss = max(left.value, right.value) + probe.cost
                improves = (act_val is None) or (total_loss < act_val)
                if not improves:
                    continue
                voi = "unlocks_safety" if act_val is None else (act_val - total_loss)
                net = total_loss
                key = (total_loss, probe.cost, probe.name)

            if best_probe_key is None or key < best_probe_key:
                best_probe_key = key
                best_probe_node = PolicyNode(
                    status="sense",
                    criterion=criterion,
                    worlds=size,
                    value=net,
                    act_now_value=act_val,
                    voi=voi,
                    probe=probe.name,
                    probe_cost=probe.cost,
                    probe_prompt=probe.prompt,
                    yes=left,
                    no=right,
                )

        if best_probe_node is not None:
            return best_probe_node
        if best_node is not None:
            return best_node
        return PolicyNode("unsafe", criterion, size, None, None, None)

    return solve(state.root, eff_budget)
