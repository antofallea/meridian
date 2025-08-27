"""Exact Credal / Imprecise-Probability Truth over RIFT ROBDDs using exact Fractions.

Mathematical foundations:
1. Exact Weighted Model Counting (WMC) directly on a RIFT ROBDD in O(|ROBDD|) using
   exact `fractions.Fraction` arithmetic (zero floating-point drift).
2. Independent Interval Priors: each atom x_i has p_i in [low_i, high_i] subset [0, 1].
   By multilinearity of P(F; p) and coordinate-wise monotonicity of fractional
   multilinear ratios P(Q & E; p) / P(E; p) on any box with P(E; p) > 0, the EXACT
   global minimum and maximum over the ENTIRE continuous hypercube prod_i [l_i, u_i]
   are guaranteed to occur at extreme corners p in prod_i {l_i, u_i}!
3. Expert / Multi-Distribution Credal Sets (convex hull of explicit prior corners):
   by quasiconvexity/quasiconcavity of ratios of linear functionals on a polytope,
   exact conditional bounds [P_min(Q|E), P_max(Q|E)] and robust expectations
   [E_min(u|E), E_max(u|E)] are achieved at the credal vertices!
4. Epistemic Dilation detection: formally detects when observing evidence E *widens*
   the probability interval [P_min, P_max] rather than narrowing it.
5. Gamma-Maximin & Interval Dominance: robust action choice across every distribution
   in the credal set.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from typing import Any

from rift import LimitExceeded, Snapshot, compile_expr


def _to_fraction(value: Any) -> Fraction:
    if isinstance(value, bool):
        raise ValueError("probability bound cannot be a boolean")
    if isinstance(value, Fraction):
        return value
    if isinstance(value, (int, str)):
        return Fraction(value)
    if isinstance(value, float):
        return Fraction(str(value))
    raise ValueError(f"unsupported rational value: {value!r}")


@dataclass(frozen=True)
class IntervalPrior:
    """Exact rational probability interval [low, high] for a Boolean atom."""

    atom: str
    low: Fraction
    high: Fraction

    def __post_init__(self):
        if not isinstance(self.atom, str) or not self.atom.strip():
            raise ValueError("atom name must be a nonempty string")
        lo = _to_fraction(self.low)
        hi = _to_fraction(self.high)
        if not (0 <= lo <= hi <= 1):
            raise ValueError(f"invalid probability interval [{lo}, {hi}] for {self.atom!r}")
        object.__setattr__(self, "low", lo)
        object.__setattr__(self, "high", hi)

    @property
    def is_point(self) -> bool:
        return self.low == self.high


def read_intervals(spec: dict[str, Any]) -> dict[str, tuple[Fraction, Fraction]]:
    if not isinstance(spec, dict):
        raise ValueError("intervals must be an object mapping atom -> [low, high] or point")
    out: dict[str, tuple[Fraction, Fraction]] = {}
    for atom, val in spec.items():
        if isinstance(val, (list, tuple)) and len(val) == 2:
            ip = IntervalPrior(atom, _to_fraction(val[0]), _to_fraction(val[1]))
            out[atom] = (ip.low, ip.high)
        else:
            p = _to_fraction(val)
            ip = IntervalPrior(atom, p, p)
            out[atom] = (ip.low, ip.high)
    return out


@dataclass(frozen=True)
class CredalAction:
    """An action with exact rational payoffs conditioned on RIFT expressions."""

    name: str
    terms: tuple[tuple[Any, Fraction], ...] = ()
    base: Fraction = Fraction(0)
    safe_if: Any = True

    def __post_init__(self):
        if not isinstance(self.name, str) or not self.name.strip():
            raise ValueError("action name must be nonempty")
        object.__setattr__(self, "base", _to_fraction(self.base))
        norm_terms = tuple((expr, _to_fraction(val)) for expr, val in self.terms)
        object.__setattr__(self, "terms", norm_terms)


def read_credal_actions(spec: dict[str, Any]) -> tuple[CredalAction, ...]:
    if not isinstance(spec, dict) or not spec:
        raise ValueError("actions must be a nonempty object")
    out = []
    for name, item in spec.items():
        if not isinstance(item, dict):
            raise ValueError(f"action {name!r} must be an object")
        terms = tuple((t["expr"], _to_fraction(t["value"])) for t in item.get("terms", []))
        out.append(
            CredalAction(
                name=name,
                terms=terms,
                base=_to_fraction(item.get("base", 0)),
                safe_if=item.get("safe_if", True),
            )
        )
    return tuple(out)


@dataclass(frozen=True)
class ProbabilityBounds:
    """Exact rational lower and upper probability bounds with achieving prior witnesses."""

    status: str  # "exact" | "impossible_evidence" | "zero_prior_evidence" | "degenerate_corner"
    low: Fraction | None
    high: Fraction | None
    width: Fraction | None
    min_prior: dict[str, str] | None
    max_prior: dict[str, str] | None
    corners_evaluated: int

    def to_dict(self) -> dict[str, Any]:
        return {
            "status": self.status,
            "low": None if self.low is None else str(self.low),
            "high": None if self.high is None else str(self.high),
            "low_float": None if self.low is None else round(float(self.low), 6),
            "high_float": None if self.high is None else round(float(self.high), 6),
            "width": None if self.width is None else str(self.width),
            "min_prior": self.min_prior,
            "max_prior": self.max_prior,
            "corners_evaluated": self.corners_evaluated,
        }


@dataclass(frozen=True)
class CredalDecisionReport:
    """Exact Gamma-Maximin and Interval Dominance decision report over a credal set."""

    status: str  # "optimal" | "unsafe" | "impossible_evidence" | "zero_prior_evidence"
    gamma_maximin_action: str | None
    gamma_maximin_lower_ev: Fraction | None
    interval_undominated: tuple[str, ...]
    candidates: tuple[dict[str, Any], ...]

    def to_dict(self) -> dict[str, Any]:
        return {
            "status": self.status,
            "gamma_maximin_action": self.gamma_maximin_action,
            "gamma_maximin_lower_ev": (
                None if self.gamma_maximin_lower_ev is None else str(self.gamma_maximin_lower_ev)
            ),
            "gamma_maximin_lower_ev_float": (
                None
                if self.gamma_maximin_lower_ev is None
                else round(float(self.gamma_maximin_lower_ev), 6)
            ),
            "interval_undominated": list(self.interval_undominated),
            "candidates": list(self.candidates),
        }


def exact_wmc(diagram, ref: int, probs: tuple[Fraction, ...]) -> Fraction:
    """Exact Weighted Model Count on a RIFT ROBDD in O(|ROBDD|) using exact Fractions.

    Skipped variables sum to p_i + (1 - p_i) = 1 automatically, so NO multiplication
    is needed for skipped levels!
    """
    if ref == 0:
        return Fraction(0)
    if ref == 1:
        return Fraction(1)
    memo: dict[int, Fraction] = {0: Fraction(0), 1: Fraction(1)}

    def visit(node_ref: int) -> Fraction:
        if node_ref in memo:
            return memo[node_ref]
        level, low, high = diagram._nodes[node_ref]
        p = probs[level]
        val = (Fraction(1) - p) * visit(low) + p * visit(high)
        memo[node_ref] = val
        return val

    return visit(ref)


def _relevant_levels(diagram, *refs: int) -> set[int]:
    """Collect the exact set of variable levels that actually appear in any ROBDD ref."""
    seen: set[int] = set()
    levels: set[int] = set()
    stack = [r for r in refs if r not in (0, 1)]
    while stack:
        cur = stack.pop()
        if cur in seen or cur in (0, 1):
            continue
        seen.add(cur)
        level, low, high = diagram._nodes[cur]
        levels.add(level)
        if low not in (0, 1):
            stack.append(low)
        if high not in (0, 1):
            stack.append(high)
    return levels


class CredalModel:
    """A RIFT possible-world model equipped with exact imprecise (interval) priors."""

    def __init__(
        self,
        state: Snapshot,
        intervals: dict[str, tuple[Fraction, Fraction]] | None = None,
        *,
        default_interval: tuple[Fraction, Fraction] = (Fraction(1, 2), Fraction(1, 2)),
    ):
        self.state = state
        self.diagram = state.diagram
        d_lo, d_hi = _to_fraction(default_interval[0]), _to_fraction(default_interval[1])
        if not (0 <= d_lo <= d_hi <= 1):
            raise ValueError("invalid default interval")
        intervals = intervals or {}
        for atom in intervals:
            if atom not in self.diagram.order:
                raise ValueError(f"unknown atom in intervals: {atom!r}")

        self.intervals: tuple[tuple[Fraction, Fraction], ...] = tuple(
            intervals.get(name, (d_lo, d_hi)) for name in self.diagram.names
        )

    def _prior_dict(self, probs: tuple[Fraction, ...], levels: list[int]) -> dict[str, str]:
        return {self.diagram.names[i]: str(probs[i]) for i in levels}

    def bounds(
        self,
        query: Any,
        *,
        evidence: Any = True,
        max_uncertain_vars: int = 16,
    ) -> ProbabilityBounds:
        """Compute EXACT conditional credal probability bounds [P_min(Q|E), P_max(Q|E)].

        Conditioning includes all hard rules already in `self.state` AND `evidence`.
        Only atoms that are BOTH interval-valued (low < high) AND structurally
        relevant to the compiled ROBDDs (E and Q&E) are branched over!
        """
        d = self.diagram
        ev_term = compile_expr(d, evidence)
        e_root = d.both(self.state.root, ev_term)
        if e_root == 0:
            return ProbabilityBounds("impossible_evidence", None, None, None, None, None, 0)

        q_term = compile_expr(d, query)
        qe_root = d.both(e_root, q_term)

        # Fast path for logical certainty (exact 0 or 1 regardless of any positive prior!)
        if qe_root == e_root:
            # Verify at least one corner gives P(E) > 0
            rel = sorted(_relevant_levels(d, e_root))
            active_unc = [i for i in rel if self.intervals[i][0] < self.intervals[i][1]]
            if len(active_unc) > max_uncertain_vars:
                raise LimitExceeded(f"at most {max_uncertain_vars} relevant interval atoms supported")
            # Check if P(E) > 0 at some corner
            base_p = [self.intervals[i][0] for i in range(len(d.names))]
            found_pos = None
            for choice in product((0, 1), repeat=len(active_unc)):
                for idx, bit in zip(active_unc, choice):
                    base_p[idx] = self.intervals[idx][bit]
                pt = tuple(base_p)
                if exact_wmc(d, e_root, pt) > 0:
                    found_pos = pt
                    break
            if found_pos is None:
                return ProbabilityBounds("zero_prior_evidence", None, None, None, None, None, 1)
            pd = self._prior_dict(found_pos, rel)
            return ProbabilityBounds("exact", Fraction(1), Fraction(1), Fraction(0), pd, pd, 1)

        if qe_root == 0:
            rel = sorted(_relevant_levels(d, e_root))
            active_unc = [i for i in rel if self.intervals[i][0] < self.intervals[i][1]]
            if len(active_unc) > max_uncertain_vars:
                raise LimitExceeded(f"at most {max_uncertain_vars} relevant interval atoms supported")
            base_p = [self.intervals[i][0] for i in range(len(d.names))]
            found_pos = None
            for choice in product((0, 1), repeat=len(active_unc)):
                for idx, bit in zip(active_unc, choice):
                    base_p[idx] = self.intervals[idx][bit]
                pt = tuple(base_p)
                if exact_wmc(d, e_root, pt) > 0:
                    found_pos = pt
                    break
            if found_pos is None:
                return ProbabilityBounds("zero_prior_evidence", None, None, None, None, None, 1)
            pd = self._prior_dict(found_pos, rel)
            return ProbabilityBounds("exact", Fraction(0), Fraction(0), Fraction(0), pd, pd, 1)

        rel_levels = sorted(_relevant_levels(d, e_root, qe_root))
        active_unc = [i for i in rel_levels if self.intervals[i][0] < self.intervals[i][1]]
        if len(active_unc) > max_uncertain_vars:
            raise LimitExceeded(
                f"at most {max_uncertain_vars} relevant interval atoms supported, got {len(active_unc)}"
            )

        base_probs = [self.intervals[i][0] for i in range(len(d.names))]
        min_val: Fraction | None = None
        max_val: Fraction | None = None
        min_p: tuple[Fraction, ...] | None = None
        max_p: tuple[Fraction, ...] | None = None
        evaluated = 0

        for choice in product((0, 1), repeat=len(active_unc)):
            for idx, bit in zip(active_unc, choice):
                base_probs[idx] = self.intervals[idx][bit]
            pt = tuple(base_probs)
            denom = exact_wmc(d, e_root, pt)
            if denom == 0:
                continue
            evaluated += 1
            num = exact_wmc(d, qe_root, pt)
            ratio = num / denom
            if min_val is None or ratio < min_val:
                min_val = ratio
                min_p = pt
            if max_val is None or ratio > max_val:
                max_val = ratio
                max_p = pt

        if min_val is None or max_val is None:
            return ProbabilityBounds("zero_prior_evidence", None, None, None, None, None, 0)

        return ProbabilityBounds(
            status="exact",
            low=min_val,
            high=max_val,
            width=max_val - min_val,
            min_prior=self._prior_dict(min_p, rel_levels),
            max_prior=self._prior_dict(max_p, rel_levels),
            corners_evaluated=evaluated,
        )

    def check_dilation(self, query: Any, evidence: Any, *, max_uncertain_vars: int = 16) -> dict[str, Any]:
        """Formally detect Epistemic Dilation: whether observing `evidence` widens [P_min, P_max].

        Dilation occurs iff P_min(Q|E) < P_min(Q) AND P_max(Q|E) > P_max(Q) (strict dilation),
        or width(Q|E) > width(Q) (width expansion).
        """
        prior_b = self.bounds(query, evidence=True, max_uncertain_vars=max_uncertain_vars)
        post_b = self.bounds(query, evidence=evidence, max_uncertain_vars=max_uncertain_vars)
        if prior_b.status != "exact" or post_b.status != "exact":
            return {
                "status": "unavailable",
                "prior": prior_b.to_dict(),
                "posterior": post_b.to_dict(),
            }
        strict_dilation = (post_b.low < prior_b.low) and (post_b.high > prior_b.high)
        width_expanded = post_b.width > prior_b.width
        return {
            "status": "exact",
            "strict_dilation": strict_dilation,
            "width_expanded": width_expanded,
            "width_delta": str(post_b.width - prior_b.width),
            "prior": prior_b.to_dict(),
            "posterior": post_b.to_dict(),
        }

    def decide_gamma_maximin(
        self,
        actions: tuple[CredalAction, ...] | list[CredalAction],
        *,
        evidence: Any = True,
        require_safe: bool = True,
        max_uncertain_vars: int = 16,
    ) -> CredalDecisionReport:
        """Exact Gamma-Maximin & Interval Dominance over all distributions in the credal box.

        For each action a, E_p[u(a) | E] = base + sum_k val_k * P_p(term_k | E)
        is a ratio of two multilinear functions of p, so its exact lower and upper
        expectations [E_min(a), E_max(a)] are achieved at corners of the credal box!
        """
        actions = tuple(actions)
        if not actions:
            raise ValueError("at least one action is required")
        d = self.diagram
        e_root = d.both(self.state.root, compile_expr(d, evidence))
        if e_root == 0:
            return CredalDecisionReport("impossible_evidence", None, None, (), ())

        compiled = []
        all_refs = [e_root]
        for a in actions:
            sref = compile_expr(d, a.safe_if)
            is_safe = d.ite(sref, 0, e_root) == 0
            trefs = tuple((d.both(e_root, compile_expr(d, expr)), val) for expr, val in a.terms)
            for tr, _ in trefs:
                all_refs.append(tr)
            compiled.append((a, is_safe, trefs))

        rel_levels = sorted(_relevant_levels(d, *all_refs))
        active_unc = [i for i in rel_levels if self.intervals[i][0] < self.intervals[i][1]]
        if len(active_unc) > max_uncertain_vars:
            raise LimitExceeded(
                f"at most {max_uncertain_vars} relevant interval atoms supported, got {len(active_unc)}"
            )

        # Evaluate every action at every positive-evidence corner
        base_probs = [self.intervals[i][0] for i in range(len(d.names))]
        lows: dict[str, Fraction | None] = {a.name: None for a, _, _ in compiled}
        highs: dict[str, Fraction | None] = {a.name: None for a, _, _ in compiled}
        valid_corners = 0

        for choice in product((0, 1), repeat=len(active_unc)):
            for idx, bit in zip(active_unc, choice):
                base_probs[idx] = self.intervals[idx][bit]
            pt = tuple(base_probs)
            denom = exact_wmc(d, e_root, pt)
            if denom == 0:
                continue
            valid_corners += 1
            for a, _, trefs in compiled:
                ev = a.base
                for tr, val in trefs:
                    if tr != 0 and val != 0:
                        ev += val * (exact_wmc(d, tr, pt) / denom)
                if lows[a.name] is None or ev < lows[a.name]:
                    lows[a.name] = ev
                if highs[a.name] is None or ev > highs[a.name]:
                    highs[a.name] = ev

        if valid_corners == 0:
            return CredalDecisionReport("zero_prior_evidence", None, None, (), ())

        rows = []
        admissible = []
        for a, is_safe, _ in compiled:
            lo = lows[a.name]
            hi = highs[a.name]
            row = {
                "name": a.name,
                "safe": is_safe,
                "lower_ev": str(lo),
                "upper_ev": str(hi),
                "lower_ev_float": round(float(lo), 6),
                "upper_ev_float": round(float(hi), 6),
            }
            rows.append(row)
            if is_safe or not require_safe:
                admissible.append((a.name, lo, hi))

        if not admissible:
            return CredalDecisionReport("unsafe", None, None, (), tuple(rows))

        # Gamma-Maximin: maximize lower expected utility!
        best_name, best_lo, _ = min(admissible, key=lambda x: (-x[1], -x[2], x[0]))

        # Interval Dominance: action B is interval-dominated iff some admissible A has low(A) > high(B)
        undominated = sorted(
            b_name
            for b_name, _, b_hi in admissible
            if not any(a_lo > b_hi for a_name, a_lo, _ in admissible if a_name != b_name)
        )

        return CredalDecisionReport(
            status="optimal",
            gamma_maximin_action=best_name,
            gamma_maximin_lower_ev=best_lo,
            interval_undominated=tuple(undominated),
            candidates=tuple(rows),
        )
