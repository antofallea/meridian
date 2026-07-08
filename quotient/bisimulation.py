"""Exact Strong Bisimulation Quotient Minimization over EPOCH temporal systems.

Computes the coarsest strong bisimulation ~ preserving ALL observables AND
ALL branching-time temporal truths (AG, EF, AF, and trap-free safety games nu Z)!
"""

from __future__ import annotations

import heapq
from collections import defaultdict, deque
from dataclasses import dataclass
from typing import Any

from epoch import TemporalSystem


@dataclass(frozen=True)
class BisimulationQuotient:
    """Minimal behavioral quotient machine M / ~ with verified temporal preservation."""

    original_states: int
    quotient_states: int
    compression_ratio: float
    blocks: tuple[tuple[int, ...], ...]
    init_blocks: tuple[int, ...]
    block_of: dict[int, int]
    block_observables: dict[int, dict[str, bool]]
    transitions: dict[int, tuple[tuple[str, int, tuple[int, ...]], ...]]  # b -> ((act, cost, target_blocks), ...)

    def check_invariant(self, obs_name: str) -> dict[str, Any]:
        """Exact AG(obs_name) directly on the compressed quotient machine."""
        if not self.init_blocks:
            return {"status": "empty_init", "reachable_blocks": 0}
        visited = set(self.init_blocks)
        q = deque(self.init_blocks)
        for b in self.init_blocks:
            if not self.block_observables[b][obs_name]:
                return {"status": "violated", "counterexample_steps": 0, "violating_block": b}
        dist = {b: 0 for b in self.init_blocks}
        while q:
            cur = q.popleft()
            for _, _, targets in self.transitions[cur]:
                for nxt in targets:
                    if nxt not in visited:
                        visited.add(nxt)
                        dist[nxt] = dist[cur] + 1
                        if not self.block_observables[nxt][obs_name]:
                            return {
                                "status": "violated",
                                "counterexample_steps": dist[nxt],
                                "violating_block": nxt,
                            }
                        q.append(nxt)
        return {"status": "invariant", "reachable_blocks": len(visited)}

    def shortest_plan(self, goal_obs: str, *, safe_obs: str | None = None) -> dict[str, Any]:
        """Exact minimum-cost safe reachability directly on the compressed quotient machine."""
        dist: dict[int, int] = {}
        pq: list[tuple[int, int, int]] = []
        for b in self.init_blocks:
            if safe_obs is None or self.block_observables[b][safe_obs]:
                dist[b] = 0
                heapq.heappush(pq, (0, 0, b))
        while pq:
            cost, steps, cur = heapq.heappop(pq)
            if cost > dist[cur]:
                continue
            if self.block_observables[cur][goal_obs]:
                return {"status": "reachable", "cost": cost, "steps": steps, "goal_block": cur}
            for _, tcost, targets in self.transitions[cur]:
                for nxt in targets:
                    if safe_obs is not None and not self.block_observables[nxt][safe_obs]:
                        continue
                    nc = cost + tcost
                    if nxt not in dist or nc < dist[nxt]:
                        dist[nxt] = nc
                        heapq.heappush(pq, (nc, steps + 1, nxt))
        return {"status": "unreachable", "cost": None, "steps": None}

    def synthesize_safe_controller(self, safe_obs: str) -> dict[str, Any]:
        """Exact nu Z infinite-horizon winning blocks directly on the compressed quotient."""
        safe_blocks = {b for b, obs in self.block_observables.items() if obs[safe_obs]}
        w = set(safe_blocks)
        changed = True
        while changed:
            changed = False
            nxt_w = set()
            for b in w:
                if any(all(t in w for t in targets) for _, _, targets in self.transitions[b]):
                    nxt_w.add(b)
                else:
                    changed = True
            w = nxt_w
        init_all_win = all(b in w for b in self.init_blocks)
        return {
            "status": "winning" if (self.init_blocks and init_all_win) else "unsafe_init",
            "safe_now_blocks": len(safe_blocks),
            "winning_forever_blocks": len(w),
            "doomed_trap_blocks": len(safe_blocks - w),
            "init_all_winning": init_all_win,
        }

    def to_dict(self) -> dict[str, Any]:
        return {
            "original_states": self.original_states,
            "quotient_states": self.quotient_states,
            "compression_ratio": round(self.compression_ratio, 4),
            "init_blocks": list(self.init_blocks),
            "blocks_sizes": [len(b) for b in self.blocks],
        }


def minimize_bisimulation(
    system: TemporalSystem,
    observables: dict[str, Any],
) -> BisimulationQuotient:
    """Compute the exact coarsest strong bisimulation quotient of `system` w.r.t. `observables`."""
    if not observables:
        raise ValueError("at least one observable predicate is required")
    obs_names = sorted(observables.keys())
    obs_sets = {name: system._sat_masks(expr) for name, expr in observables.items()}

    # Initial partition by observable truth signature
    init_groups: dict[tuple[bool, ...], list[int]] = defaultdict(list)
    for s in sorted(system.valid_masks):
        sig = tuple(s in obs_sets[name] for name in obs_names)
        init_groups[sig].append(s)

    blocks: list[list[int]] = [sorted(g) for _, g in sorted(init_groups.items())]
    block_of: dict[int, int] = {}
    for bi, members in enumerate(blocks):
        for s in members:
            block_of[s] = bi

    # Exact partition refinement until fixed point!
    changed = True
    while changed:
        changed = False
        new_blocks: list[list[int]] = []
        for members in blocks:
            sub: dict[frozenset, list[int]] = defaultdict(list)
            for s in members:
                # Action-labeled nondeterministic transition signature into current blocks
                tsig = frozenset(
                    (tr.name, tr.cost, frozenset(block_of[nxt] for nxt in nexts))
                    for tr, nexts in system._adj[s]
                )
                sub[tsig].append(s)
            if len(sub) > 1:
                changed = True
            for grp in sorted(sub.values(), key=lambda g: g[0]):
                new_blocks.append(sorted(grp))
        blocks = new_blocks
        block_of = {}
        for bi, members in enumerate(blocks):
            for s in members:
                block_of[s] = bi

    # Build minimal quotient transitions & observables from one representative per block
    q_obs: dict[int, dict[str, bool]] = {}
    q_trans: dict[int, tuple[tuple[str, int, tuple[int, ...]], ...]] = {}
    for bi, members in enumerate(blocks):
        rep = members[0]
        q_obs[bi] = {name: (rep in obs_sets[name]) for name in obs_names}
        seen_edges = sorted(
            {
                (tr.name, tr.cost, tuple(sorted({block_of[nxt] for nxt in nexts})))
                for tr, nexts in system._adj[rep]
            }
        )
        q_trans[bi] = tuple(seen_edges)

    init_blocks = tuple(sorted({block_of[s] for s in system.init_masks}))
    orig_n = len(system.valid_masks)
    quot_n = len(blocks)
    ratio = orig_n / quot_n if quot_n else 1.0

    return BisimulationQuotient(
        original_states=orig_n,
        quotient_states=quot_n,
        compression_ratio=ratio,
        blocks=tuple(tuple(b) for b in blocks),
        init_blocks=init_blocks,
        block_of=block_of,
        block_observables=q_obs,
        transitions=q_trans,
    )
