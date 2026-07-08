"""Exact ROBDD existential projection, semantic irrelevance and symmetry detection over RIFT."""

from __future__ import annotations

from typing import Any

from rift import Snapshot, compile_expr


def _restrict(diagram, ref: int, level: int, value: bool) -> int:
    """Compute exact cofactor ref[x_level := value] on a RIFT ROBDD."""
    memo: dict[int, int] = {0: 0, 1: 1}

    def visit(r: int) -> int:
        if r in memo:
            return memo[r]
        lvl, low, high = diagram._nodes[r]
        if lvl > level:
            return r
        if lvl == level:
            res = high if value else low
        else:
            res = diagram._intern(lvl, visit(low), visit(high))
        memo[r] = res
        return res

    return visit(ref)


def exists_project(diagram, ref: int, levels_to_hide: set[int]) -> int:
    """Compute exact existential projection (exists H. ref) directly on the ROBDD."""
    if not levels_to_hide or ref in (0, 1):
        return ref
    memo: dict[int, int] = {0: 0, 1: 1}

    def visit(r: int) -> int:
        if r in memo:
            return memo[r]
        lvl, low, high = diagram._nodes[r]
        p_low = visit(low)
        p_high = visit(high)
        if lvl in levels_to_hide:
            res = diagram.ite(p_high, 1, p_low)  # p_high OR p_low
        else:
            res = diagram._intern(lvl, p_low, p_high)
        memo[r] = res
        return res

    return visit(ref)


def project_snapshot(state: Snapshot, hidden_atoms: list[str] | tuple[str, ...] | set[str]) -> dict[str, Any]:
    """Eliminate `hidden_atoms` via exact existential projection on the RIFT ROBDD.

    Preserves EVERY logical truth over the remaining observable atoms `keep_atoms`.
    """
    d = state.diagram
    hidden = set(hidden_atoms)
    for a in hidden:
        if a not in d.order:
            raise ValueError(f"unknown atom to hide: {a!r}")
    levels = {d.order[a] for a in hidden}
    proj_ref = exists_project(d, state.root, levels)
    keep_atoms = [a for a in d.names if a not in hidden]

    # Exact count of projected observable worlds = total_count(proj_ref) / 2^|hidden|
    proj_worlds = d.count(proj_ref) >> len(hidden)
    return {
        "observable_atoms": keep_atoms,
        "hidden_atoms": sorted(hidden),
        "original_worlds": state.count,
        "projected_worlds": proj_worlds,
        "projected_ref": proj_ref,
        "projected_snapshot": Snapshot(d, state.rules, proj_ref),
    }


def find_redundant_atoms(state: Snapshot) -> dict[str, Any]:
    """Identify atoms that are semantically unconstrained / irrelevant to membership in `state`.

    Because RIFT ROBDDs are canonical and drop nodes with low == high, an atom is
    semantically irrelevant to `state.root` iff its level never appears in the ROBDD!
    """
    d = state.diagram
    seen: set[int] = set()
    used_levels: set[int] = set()
    stack = [state.root]
    while stack:
        cur = stack.pop()
        if cur in seen or cur in (0, 1):
            continue
        seen.add(cur)
        lvl, low, high = d._nodes[cur]
        used_levels.add(lvl)
        if low not in (0, 1):
            stack.append(low)
        if high not in (0, 1):
            stack.append(high)
    relevant = [d.names[i] for i in range(len(d.names)) if i in used_levels]
    redundant = [d.names[i] for i in range(len(d.names)) if i not in used_levels]
    return {
        "worlds": state.count,
        "relevant_atoms": relevant,
        "redundant_atoms": redundant,
        "effective_worlds": state.count >> len(redundant),
    }


def find_irrelevant_for_query(state: Snapshot, query: Any) -> dict[str, Any]:
    """Prove exact decision-irrelevance of each atom for `query` on world-set `state`.

    Theorem: atom x is decision-irrelevant to Q on S iff
        (exists x. (S & Q)) AND (exists x. (S & ~Q)) == 0,
    meaning no two consistent worlds agreeing on all other atoms ever disagree on Q!
    Also computes a greedy maximal jointly-irrelevant subset H that can be projected
    out simultaneously without changing ANY answer to Q!
    """
    d = state.diagram
    if state.root == 0:
        return {"status": "conflict", "individually_irrelevant": [], "joint_removable": [], "essential_subset": []}
    q_ref = compile_expr(d, query)
    yes_ref = d.both(state.root, q_ref)
    no_ref = d.ite(q_ref, 0, state.root)

    individually = []
    for a in d.names:
        lvl = {d.order[a]}
        py = exists_project(d, yes_ref, lvl)
        pn = exists_project(d, no_ref, lvl)
        if d.both(py, pn) == 0:
            individually.append(a)

    # Greedily grow a jointly removable set H preserving disjointness of yes and no!
    joint_hidden: set[int] = set()
    cur_yes, cur_no = yes_ref, no_ref
    for a in individually:
        lvl = d.order[a]
        ny = exists_project(d, cur_yes, {lvl})
        nn = exists_project(d, cur_no, {lvl})
        if d.both(ny, nn) == 0:
            joint_hidden.add(lvl)
            cur_yes, cur_no = ny, nn

    joint_removable = [d.names[i] for i in sorted(joint_hidden)]
    essential = [a for a in d.names if d.order[a] not in joint_hidden]
    return {
        "status": "ok",
        "worlds": state.count,
        "individually_irrelevant": individually,
        "joint_removable": joint_removable,
        "essential_subset": essential,
        "compression_factor": 1 << len(joint_removable),
    }


def find_swap_symmetries(state: Snapshot) -> list[tuple[str, str]]:
    """Find all exact pairwise variable swap symmetries (x, y) such that S(x, y) == S(y, x).

    Computed directly via exact ROBDD Shannon decomposition:
        S(x, y) == S(y, x)  iff  S[x=0, y=1] == S[x=1, y=0]!
    """
    d = state.diagram
    n = len(d.names)
    symmetries: list[tuple[str, str]] = []
    for i in range(n):
        s_i0 = _restrict(d, state.root, i, False)
        s_i1 = _restrict(d, state.root, i, True)
        for j in range(i + 1, n):
            s_01 = _restrict(d, s_i0, j, True)
            s_10 = _restrict(d, s_i1, j, False)
            if s_01 == s_10:
                symmetries.append((d.names[i], d.names[j]))
    return symmetries
