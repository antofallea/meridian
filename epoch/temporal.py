"""Exact temporal verification (AG, EF, AF), safe planning & trap-free controller synthesis.

Compiles finite-state Boolean transition systems with RIFT expressions, supporting:
- Global safety invariants (AG phi) with exact shortest counterexample traces;
- Minimum-cost safe reachability planning (EF goal staying inside safe);
- Inevitability / liveness (AF goal) via exact least fixed point mu Z;
- Trap-free infinite-horizon safety controller synthesis via exact greatest fixed
  point nu Z = safe & Pre_exists_forall(Z), explicitly distinguishing states that
  look safe NOW from states that admit an infinite safe future!
"""

from __future__ import annotations

import heapq
from collections import deque
from dataclasses import dataclass
from itertools import product
from typing import Any

from rift import LimitExceeded, Snapshot, compile_expr


@dataclass(frozen=True)
class Transition:
    """A named controllable action with RIFT guard, deterministic/nondet effects and cost."""

    name: str
    guard: Any = True
    effect: dict[str, Any] = None  # type: ignore[assignment]
    cost: int = 1

    def __post_init__(self):
        if not isinstance(self.name, str) or not self.name.strip():
            raise ValueError("transition name must be nonempty")
        if self.effect is None:
            object.__setattr__(self, "effect", {})
        if not isinstance(self.effect, dict):
            raise ValueError("transition effect must be a dict mapping atom -> expr or None/'nondet'")
        if type(self.cost) is not int or self.cost <= 0:
            raise ValueError("transition cost must be a positive integer")


def _eval_ref_mask(diagram, ref: int, mask: int, n: int) -> bool:
    cur = ref
    while cur not in (0, 1):
        node = diagram._nodes[cur]
        bit = bool((mask >> node.level) & 1)
        cur = node.high if bit else node.low
    return cur == 1


def _enumerate_masks(state: Snapshot, *, max_states: int = 4096) -> list[int]:
    if state.root == 0:
        return []
    if state.count > max_states:
        raise LimitExceeded(f"state count {state.count} exceeds max_states={max_states}")
    d = state.diagram
    n = len(d.names)
    out: list[int] = []

    def dfs(ref: int, level: int, mask: int):
        if ref == 0:
            return
        if level == n:
            out.append(mask)
            return
        node = d._nodes[ref]
        if node.level > level:
            dfs(ref, level + 1, mask)
            dfs(ref, level + 1, mask | (1 << level))
        else:
            dfs(node.low, level + 1, mask)
            dfs(node.high, level + 1, mask | (1 << level))

    dfs(state.root, 0, 0)
    return out


class TemporalSystem:
    """Finite-state Boolean transition system grounded in RIFT."""

    def __init__(
        self,
        atoms: list[str] | tuple[str, ...],
        *,
        init: Any = True,
        invariants: dict[str, Any] | None = None,
        transitions: list[Transition] | tuple[Transition, ...] = (),
        max_states: int = 4096,
    ):
        self.atoms = tuple(atoms)
        self.n = len(self.atoms)
        self.invariants = dict(invariants or {})
        self.base = Snapshot.create(list(self.atoms), self.invariants)
        self.diagram = self.base.diagram
        self.init_expr = init
        self.transitions = tuple(transitions)
        if len({t.name for t in self.transitions}) != len(self.transitions):
            raise ValueError("duplicate transition name")

        self.valid_masks: frozenset[int] = frozenset(
            _enumerate_masks(self.base, max_states=max_states)
        )
        init_ref = self.diagram.both(self.base.root, compile_expr(self.diagram, init))
        init_snap = Snapshot(self.diagram, self.base.rules, init_ref)
        self.init_masks: tuple[int, ...] = tuple(_enumerate_masks(init_snap, max_states=max_states))

        # Precompile guards & effect expressions
        self._compiled_trans = []
        for tr in self.transitions:
            g_ref = compile_expr(self.diagram, tr.guard)
            eff_compiled: list[tuple[int, int | None]] = []
            for atom, expr in tr.effect.items():
                if atom not in self.diagram.order:
                    raise ValueError(f"unknown atom in transition {tr.name!r}: {atom!r}")
                lvl = self.diagram.order[atom]
                if expr is None or expr == "nondet":
                    eff_compiled.append((lvl, None))
                else:
                    eff_compiled.append((lvl, compile_expr(self.diagram, expr)))
            self._compiled_trans.append((tr, g_ref, tuple(eff_compiled)))

        # Build exact outgoing transitions: adj[s] = list of (tr, frozenset_of_valid_next_masks)
        self._adj: dict[int, list[tuple[Transition, tuple[int, ...]]]] = {}
        for s in self.valid_masks:
            edges = []
            for tr, g_ref, eff_compiled in self._compiled_trans:
                if not _eval_ref_mask(self.diagram, g_ref, s, self.n):
                    continue
                base_next = s
                nondet_levels = []
                for lvl, eref in eff_compiled:
                    if eref is None:
                        nondet_levels.append(lvl)
                    else:
                        val = _eval_ref_mask(self.diagram, eref, s, self.n)
                        if val:
                            base_next |= 1 << lvl
                        else:
                            base_next &= ~(1 << lvl)
                nexts = []
                for bits in product((0, 1), repeat=len(nondet_levels)):
                    nxt = base_next
                    for lvl, b in zip(nondet_levels, bits):
                        if b:
                            nxt |= 1 << lvl
                        else:
                            nxt &= ~(1 << lvl)
                    if nxt in self.valid_masks:
                        nexts.append(nxt)
                if nexts:
                    edges.append((tr, tuple(sorted(set(nexts)))))
            self._adj[s] = edges

    def decode(self, mask: int) -> dict[str, bool]:
        return {self.atoms[i]: bool((mask >> i) & 1) for i in range(self.n)}

    def _sat_masks(self, expr: Any) -> frozenset[int]:
        ref = compile_expr(self.diagram, expr)
        return frozenset(s for s in self.valid_masks if _eval_ref_mask(self.diagram, ref, s, self.n))

    def reachable(self) -> tuple[set[int], dict[int, tuple[int | None, str | None]]]:
        """Exact BFS reachable set from all initial states with shortest-path parent pointers."""
        visited: set[int] = set(self.init_masks)
        parent: dict[int, tuple[int | None, str | None]] = {s: (None, None) for s in self.init_masks}
        q = deque(self.init_masks)
        while q:
            cur = q.popleft()
            for tr, nexts in self._adj[cur]:
                for nxt in nexts:
                    if nxt not in visited:
                        visited.add(nxt)
                        parent[nxt] = (cur, tr.name)
                        q.append(nxt)
        return visited, parent

    def _reconstruct_trace(
        self, target: int, parent: dict[int, tuple[int | None, str | None]]
    ) -> list[dict[str, Any]]:
        steps = []
        cur: int | None = target
        while cur is not None:
            prev, act = parent[cur]
            steps.append({"action": act, "state": self.decode(cur)})
            cur = prev
        steps.reverse()
        return steps

    def check_invariant(self, prop: Any) -> dict[str, Any]:
        """Exact AG(prop): prove `prop` holds across EVERY reachable state on EVERY path,
        or return the exact shortest counterexample trace!
        """
        if not self.init_masks:
            return {"status": "empty_init", "reachable_states": 0}
        sat = self._sat_masks(prop)
        reach, parent = self.reachable()
        # Check initial states first for shortest (0-step) counterexample
        bad_init = [s for s in self.init_masks if s not in sat]
        if bad_init:
            return {
                "status": "violated",
                "reachable_states": len(reach),
                "counterexample_steps": 0,
                "counterexample": [{"action": None, "state": self.decode(bad_init[0])}],
            }
        # BFS guarantees first violated state in BFS order has minimum step length
        visited: set[int] = set(self.init_masks)
        bfs_parent: dict[int, tuple[int | None, str | None]] = {
            s: (None, None) for s in self.init_masks
        }
        q = deque(self.init_masks)
        while q:
            cur = q.popleft()
            for tr, nexts in self._adj[cur]:
                for nxt in nexts:
                    if nxt not in visited:
                        visited.add(nxt)
                        bfs_parent[nxt] = (cur, tr.name)
                        if nxt not in sat:
                            trace = self._reconstruct_trace(nxt, bfs_parent)
                            return {
                                "status": "violated",
                                "reachable_states": len(reach),
                                "counterexample_steps": len(trace) - 1,
                                "counterexample": trace,
                            }
                        q.append(nxt)
        return {
            "status": "invariant",
            "reachable_states": len(reach),
            "counterexample_steps": None,
            "counterexample": None,
        }

    def shortest_plan(self, goal: Any, *, safe: Any = True) -> dict[str, Any]:
        """Exact minimum-cost safe reachability plan (EF goal while staying inside `safe`)."""
        if not self.init_masks:
            return {"status": "empty_init"}
        safe_set = self._sat_masks(safe)
        goal_set = self._sat_masks(goal)

        dist: dict[int, int] = {}
        parent: dict[int, tuple[int | None, str | None]] = {}
        pq: list[tuple[int, int, int]] = []  # (cost, steps, state_mask)
        for s in self.init_masks:
            if s in safe_set:
                dist[s] = 0
                parent[s] = (None, None)
                heapq.heappush(pq, (0, 0, s))

        while pq:
            cost, steps, cur = heapq.heappop(pq)
            if cost > dist[cur]:
                continue
            if cur in goal_set:
                trace = self._reconstruct_trace(cur, parent)
                return {
                    "status": "reachable",
                    "cost": cost,
                    "steps": steps,
                    "actions": [step["action"] for step in trace[1:]],
                    "trace": trace,
                }
            for tr, nexts in self._adj[cur]:
                for nxt in nexts:
                    if nxt not in safe_set:
                        continue
                    nc = cost + tr.cost
                    if nxt not in dist or nc < dist[nxt]:
                        dist[nxt] = nc
                        parent[nxt] = (cur, tr.name)
                        heapq.heappush(pq, (nc, steps + 1, nxt))

        return {"status": "unreachable", "cost": None, "steps": None, "actions": [], "trace": None}

    def check_inevitability(self, goal: Any) -> dict[str, Any]:
        """Exact CTL AF(goal): prove EVERY maximal path from EVERY initial state hits `goal`.

        Computes least fixed point:
            Z_0 = goal
            Z_{k+1} = Z_k union { s in valid : adj(s) nonempty AND all nexts in Z_k }.
        """
        if not self.init_masks:
            return {"status": "empty_init"}
        goal_set = self._sat_masks(goal)
        z = set(goal_set)
        changed = True
        while changed:
            changed = False
            for s in self.valid_masks:
                if s in z:
                    continue
                edges = self._adj[s]
                if not edges:
                    continue  # Deadlock without reaching goal -> cannot be inevitable
                all_nexts = [nxt for _, nexts in edges for nxt in nexts]
                if all_nexts and all(nxt in z for nxt in all_nexts):
                    z.add(s)
                    changed = True

        failing = [s for s in self.init_masks if s not in z]
        if not failing:
            return {
                "status": "inevitable",
                "inevitable_states": len(z),
                "counterexample_start": None,
            }
        # Construct an explicit avoiding trace (either deadlock or cycle!) from failing[0]
        avoid_trace = []
        seen_idx: dict[int, int] = {}
        cur = failing[0]
        while True:
            if cur in seen_idx:
                break
            seen_idx[cur] = len(avoid_trace)
            chosen_act = None
            chosen_next = None
            for tr, nexts in self._adj[cur]:
                for nxt in nexts:
                    if nxt not in z:
                        chosen_act = tr.name
                        chosen_next = nxt
                        break
                if chosen_next is not None:
                    break
            avoid_trace.append({"state": self.decode(cur), "next_action": chosen_act})
            if chosen_next is None:
                break
            cur = chosen_next

        return {
            "status": "avoidable",
            "inevitable_states": len(z),
            "counterexample_start": self.decode(failing[0]),
            "avoiding_trace": avoid_trace,
        }

    def synthesize_safe_controller(self, safe: Any) -> dict[str, Any]:
        """Exact greatest fixed point nu Z. safe & Pre_exists_forall(Z).

        A state s belongs to the winning region W* iff:
          1. s satisfies `safe`, AND
          2. there exists at least one enabled controllable action a at s such that
             EVERY nondeterministic outcome s' of (s, a) stays inside W*!

        Crucially exposes `doomed_trap_states`: states that satisfy `safe` RIGHT NOW
        yet have NO infinite-horizon safe strategy!
        """
        safe_set = self._sat_masks(safe)
        w = set(safe_set)
        changed = True
        while changed:
            changed = False
            next_w = set()
            for s in w:
                has_winning = any(
                    all(nxt in w for nxt in nexts) for _, nexts in self._adj[s]
                )
                if has_winning:
                    next_w.add(s)
                else:
                    changed = True
            w = next_w

        doomed_traps = sorted(safe_set - w)
        init_all_winning = all(s in w for s in self.init_masks)
        init_doomed = [s for s in self.init_masks if s not in w]

        # Permissive winning strategy over reachable winning states
        reach, _ = self.reachable()
        reachable_traps = sorted(s for s in doomed_traps if s in reach)
        strategy = {}
        for s in sorted(w & reach):
            good_acts = [
                tr.name for tr, nexts in self._adj[s] if all(nxt in w for nxt in nexts)
            ]
            strategy[str(s)] = {"state": self.decode(s), "safe_actions": good_acts}

        return {
            "status": "winning" if (self.init_masks and init_all_winning) else "unsafe_init",
            "safe_now_states": len(safe_set),
            "winning_forever_states": len(w),
            "doomed_trap_states_count": len(doomed_traps),
            "reachable_trap_states_count": len(reachable_traps),
            "example_trap_state": self.decode(reachable_traps[0])
            if reachable_traps
            else (self.decode(doomed_traps[0]) if doomed_traps else None),
            "init_all_winning": init_all_winning,
            "init_doomed_example": self.decode(init_doomed[0]) if init_doomed else None,
            "permissive_strategy_size": len(strategy),
            "strategy_sample": list(strategy.values())[:10],
        }


def read_system(data: dict[str, Any]) -> TemporalSystem:
    if not isinstance(data, dict):
        raise ValueError("temporal case must be a JSON object")
    transitions = []
    for name, spec in data.get("transitions", {}).items():
        transitions.append(
            Transition(
                name=name,
                guard=spec.get("guard", True),
                effect=spec.get("effect", {}),
                cost=spec.get("cost", 1),
            )
        )
    return TemporalSystem(
        data["atoms"],
        init=data.get("init", True),
        invariants=data.get("invariants", {}),
        transitions=transitions,
    )
