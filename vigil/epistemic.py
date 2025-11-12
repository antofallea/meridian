"""Exact S5_n Kripke epistemic logic, common/distributed knowledge, public announcements & privacy.

Constructs exact equivalence partitions over RIFT worlds: two consistent worlds w, w'
are indistinguishable to agent i (w ~_i w') iff every observation expression in agent i's
observable set evaluates identically in w and w'.
"""

from __future__ import annotations

from collections import defaultdict, deque
from typing import Any

from rift import LimitExceeded, Snapshot, compile_expr


def _enumerate_worlds(state: Snapshot, *, max_worlds: int = 4096) -> list[dict[str, bool]]:
    """Extract all satisfying worlds from a RIFT ROBDD in deterministic order."""
    if state.root == 0:
        return []
    total = state.count
    if total > max_worlds:
        raise LimitExceeded(f"epistemic world count {total} exceeds max_worlds={max_worlds}")
    d = state.diagram
    n = len(d.names)
    worlds: list[dict[str, bool]] = []
    cur_vals: list[bool] = [False] * n

    def dfs(ref: int, level: int):
        if ref == 0:
            return
        if level == n:
            worlds.append({d.names[i]: cur_vals[i] for i in range(n)})
            return
        node = d._nodes[ref]
        if node.level > level:
            cur_vals[level] = False
            dfs(ref, level + 1)
            cur_vals[level] = True
            dfs(ref, level + 1)
        else:
            cur_vals[level] = False
            dfs(node.low, level + 1)
            cur_vals[level] = True
            dfs(node.high, level + 1)

    dfs(state.root, 0)
    return worlds


def _eval_compiled_on_world(diagram, ref: int, assign: dict[str, bool]) -> bool:
    cur = ref
    while cur not in (0, 1):
        node = diagram._nodes[cur]
        cur = node.high if assign[diagram.names[node.level]] else node.low
    return cur == 1


class EpistemicWorld:
    """Exact S5_n multi-agent epistemic Kripke model grounded in a RIFT Snapshot."""

    def __init__(
        self,
        state: Snapshot,
        observations: dict[str, list[Any]],
        *,
        max_worlds: int = 4096,
        _worlds: list[dict[str, bool]] | None = None,
    ):
        if not isinstance(observations, dict) or not observations:
            raise ValueError("observations must map at least one agent name to observable expressions")
        self.state = state
        self.diagram = state.diagram
        self.observations: dict[str, tuple[Any, ...]] = {}
        self._compiled_obs: dict[str, tuple[int, ...]] = {}
        for agent, obs_list in observations.items():
            if not isinstance(agent, str) or not agent.strip():
                raise ValueError("agent name must be nonempty")
            if not isinstance(obs_list, (list, tuple)):
                raise ValueError(f"observations for {agent!r} must be a list")
            self.observations[agent] = tuple(obs_list)
            self._compiled_obs[agent] = tuple(compile_expr(self.diagram, e) for e in obs_list)

        self.worlds: tuple[dict[str, bool], ...] = tuple(
            _enumerate_worlds(state, max_worlds=max_worlds) if _worlds is None else _worlds
        )
        self.all_indices: frozenset[int] = frozenset(range(len(self.worlds)))

        # Build exact S5 equivalence classes per agent
        self._equiv_class: dict[str, list[frozenset[int]]] = {}
        self._signatures: dict[str, list[tuple[bool, ...]]] = {}
        for agent, refs in self._compiled_obs.items():
            buckets: dict[tuple[bool, ...], list[int]] = defaultdict(list)
            sigs: list[tuple[bool, ...]] = []
            for idx, w in enumerate(self.worlds):
                sig = tuple(_eval_compiled_on_world(self.diagram, r, w) for r in refs)
                sigs.append(sig)
                buckets[sig].append(idx)
            frozen_buckets = {sig: frozenset(idxs) for sig, idxs in buckets.items()}
            self._signatures[agent] = sigs
            self._equiv_class[agent] = [frozen_buckets[sigs[idx]] for idx in range(len(self.worlds))]

    @property
    def agents(self) -> tuple[str, ...]:
        return tuple(self.observations.keys())

    def _group_components(self, group: list[str] | tuple[str, ...]) -> list[frozenset[int]]:
        """Exact transitive closure of union_{i in group} (~_i) for Common Knowledge C_G."""
        for a in group:
            if a not in self._equiv_class:
                raise ValueError(f"unknown agent: {a!r}")
        n = len(self.worlds)
        comp_of: list[frozenset[int] | None] = [None] * n
        for start in range(n):
            if comp_of[start] is not None:
                continue
            visited = {start}
            q = deque([start])
            while q:
                cur = q.popleft()
                for agent in group:
                    for nxt in self._equiv_class[agent][cur]:
                        if nxt not in visited:
                            visited.add(nxt)
                            q.append(nxt)
            fcomp = frozenset(visited)
            for idx in visited:
                comp_of[idx] = fcomp
        return comp_of  # type: ignore[return-value]

    def _distributed_classes(self, group: list[str] | tuple[str, ...]) -> list[frozenset[int]]:
        """Exact intersection of equivalence relations intersection_{i in group} (~_i) for D_G."""
        for a in group:
            if a not in self._equiv_class:
                raise ValueError(f"unknown agent: {a!r}")
        buckets: dict[tuple, list[int]] = defaultdict(list)
        joint_sigs = []
        for idx in range(len(self.worlds)):
            sig = tuple(self._signatures[a][idx] for a in group)
            joint_sigs.append(sig)
            buckets[sig].append(idx)
        fb = {s: frozenset(idxs) for s, idxs in buckets.items()}
        return [fb[joint_sigs[idx]] for idx in range(len(self.worlds))]

    def eval_worlds(self, formula: Any) -> frozenset[int]:
        """Return exact set of world indices where epistemic/Boolean `formula` holds."""
        if isinstance(formula, bool):
            return self.all_indices if formula else frozenset()
        if isinstance(formula, str):
            if formula not in self.diagram.order:
                raise ValueError(f"unknown atom: {formula!r}")
            return frozenset(i for i, w in enumerate(self.worlds) if w[formula])
        if not isinstance(formula, dict) or len(formula) != 1:
            raise ValueError(f"invalid epistemic formula: {formula!r}")

        op, arg = next(iter(formula.items()))
        if op == "not":
            return self.all_indices - self.eval_worlds(arg)
        if op == "all":
            if not isinstance(arg, list) or not arg:
                raise ValueError("'all' needs a nonempty list")
            res = self.all_indices
            for sub in arg:
                res = res & self.eval_worlds(sub)
            return res
        if op == "any":
            if not isinstance(arg, list) or not arg:
                raise ValueError("'any' needs a nonempty list")
            res: frozenset[int] = frozenset()
            for sub in arg:
                res = res | self.eval_worlds(sub)
            return res
        if op == "one":
            if not isinstance(arg, list) or not arg:
                raise ValueError("'one' needs a nonempty list")
            subs = [self.eval_worlds(sub) for sub in arg]
            return frozenset(i for i in self.all_indices if sum(1 for s in subs if i in s) == 1)
        if op == "implies":
            a, b = arg
            return (self.all_indices - self.eval_worlds(a)) | self.eval_worlds(b)
        if op == "iff":
            a, b = arg
            sa, sb = self.eval_worlds(a), self.eval_worlds(b)
            return (sa & sb) | ((self.all_indices - sa) & (self.all_indices - sb))
        if op == "xor":
            a, b = arg
            return self.eval_worlds(a) ^ self.eval_worlds(b)

        # Epistemic modal operators!
        if op == "K":
            agent, phi = arg
            if agent not in self._equiv_class:
                raise ValueError(f"unknown agent: {agent!r}")
            sat = self.eval_worlds(phi)
            eq = self._equiv_class[agent]
            return frozenset(i for i in self.all_indices if eq[i].issubset(sat))
        if op == "M":
            agent, phi = arg
            if agent not in self._equiv_class:
                raise ValueError(f"unknown agent: {agent!r}")
            sat = self.eval_worlds(phi)
            eq = self._equiv_class[agent]
            return frozenset(i for i in self.all_indices if not eq[i].isdisjoint(sat))
        if op == "Kw":
            agent, phi = arg
            sat = self.eval_worlds(phi)
            unsat = self.all_indices - sat
            if agent not in self._equiv_class:
                raise ValueError(f"unknown agent: {agent!r}")
            eq = self._equiv_class[agent]
            return frozenset(
                i for i in self.all_indices if eq[i].issubset(sat) or eq[i].issubset(unsat)
            )
        if op == "E":
            group, phi = arg
            if not group:
                return self.all_indices
            sat = self.eval_worlds(phi)
            return frozenset(
                i
                for i in self.all_indices
                if all(self._equiv_class[a][i].issubset(sat) for a in group)
            )
        if op == "D":
            group, phi = arg
            if not group:
                return self.eval_worlds(phi)
            sat = self.eval_worlds(phi)
            d_classes = self._distributed_classes(group)
            return frozenset(i for i in self.all_indices if d_classes[i].issubset(sat))
        if op == "C":
            group, phi = arg
            if not group:
                return self.eval_worlds(phi)
            sat = self.eval_worlds(phi)
            comps = self._group_components(group)
            return frozenset(i for i in self.all_indices if comps[i].issubset(sat))
        if op == "announce":
            psi, phi = arg
            psi_worlds = self.eval_worlds(psi)
            if not psi_worlds:
                return self.all_indices  # Vacuously true if announcement is false everywhere
            sub_world = self.announce(psi)
            sub_sat = sub_world.eval_worlds(phi)
            ordered_psi = sorted(psi_worlds)
            sat_original = {ordered_psi[j] for j in sub_sat}
            return (self.all_indices - psi_worlds) | sat_original

        raise ValueError(f"unknown epistemic operator: {op!r}")

    def announce(self, psi: Any) -> EpistemicWorld:
        """Public Announcement update: restrict worlds to those where `psi` holds,
        dynamically updating higher-order knowledge and common knowledge!
        """
        kept = sorted(self.eval_worlds(psi))
        return EpistemicWorld(
            self.state,
            {a: list(obs) for a, obs in self.observations.items()},
            _worlds=[self.worlds[i] for i in kept],
        )

    def ask(self, formula: Any, *, world: dict[str, bool] | None = None) -> dict[str, Any]:
        """Evaluate an epistemic formula globally across all worlds or at one specific world."""
        if not self.worlds:
            return {"status": "conflict", "worlds": 0, "yes": 0, "no": 0}
        sat = self.eval_worlds(formula)
        if world is not None:
            try:
                idx = self.worlds.index(world)
            except ValueError as exc:
                raise ValueError("supplied world is not consistent with this epistemic model") from exc
            return {
                "status": "true" if idx in sat else "false",
                "world": world,
                "global_yes": len(sat),
                "global_worlds": len(self.worlds),
            }
        yes = len(sat)
        no = len(self.worlds) - yes
        status = "true" if no == 0 else ("false" if yes == 0 else "split")
        yes_w = self.worlds[min(sat)] if sat else None
        unsat = self.all_indices - sat
        no_w = self.worlds[min(unsat)] if unsat else None
        return {
            "status": status,
            "worlds": len(self.worlds),
            "yes": yes,
            "no": no,
            "witnesses": {"yes": yes_w, "no": no_w},
        }

    def check_disclosure(
        self,
        *,
        message: Any,
        secret: Any,
        adversary: str,
        recipient: str | None = None,
    ) -> dict[str, Any]:
        """Verify Epistemic Privacy / Non-Leak under a Public Announcement!

        Checks whether publicly announcing `message`:
          - Keeps `secret` hidden from `adversary` (adversary does NOT know whether `secret`
            in ANY surviving world -> privacy_preserved = True), or exhibits a leak witness world!
          - Optionally checks whether `recipient` learns whether `secret` holds in ALL surviving worlds!
        """
        updated = self.announce(message)
        if not updated.worlds:
            return {"status": "impossible_message", "privacy_preserved": True}

        adv_kw = updated.eval_worlds({"Kw": [adversary, secret]})
        privacy_preserved = len(adv_kw) == 0
        leak_witness = updated.worlds[min(adv_kw)] if adv_kw else None

        result: dict[str, Any] = {
            "status": "private" if privacy_preserved else "leaked",
            "surviving_worlds": len(updated.worlds),
            "privacy_preserved": privacy_preserved,
            "adversary_knows_in_worlds": len(adv_kw),
            "leak_witness": leak_witness,
        }
        if recipient is not None:
            rec_kw = updated.eval_worlds({"Kw": [recipient, secret]})
            result["recipient_learns_always"] = len(rec_kw) == len(updated.worlds)
            result["recipient_knows_in_worlds"] = len(rec_kw)
        return result
