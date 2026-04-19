"""Exact Collective Judgment Aggregation & Social Choice Truth without Paradoxes.

1. Judgment Aggregation over RIFT worlds:
   - Detects the Doctrinal / Discursive Paradox: when proposition-wise majority
     of individually consistent judges violates the hard RIFT axioms!
   - Computes EXACT minimum weighted Hamming distance consensus worlds directly
     on the RIFT ROBDD in O(|ROBDD|) dynamic programming (zero world enumeration!):
         min_{w in S} sum_j weight_j * Hamming(w, judge_j)
   - Extracts ALL optimal consensus worlds (as a RIFT sub-ROBDD) and answers
     any query cautiously across EVERY optimal collective world!

2. Social Choice / Rank Aggregation:
   - Exact pairwise beat-graph, Condorcet winner detection & Condorcet cycle witness.
   - Exact Kemeny-Young optimal consensus rankings (minimum weighted Kendall-tau
     inversion distance) via exact bitmask DP (Held-Karp style, up to 12 candidates).
   - Exact Schulze (Beatpath) winners (Condorcet-consistent & clone-independent).
   - Exact Strategic Manipulation audit (Gibbard-Satterthwaite check): proves whether
     any single voter can strictly improve their outcome by submitting a false ranking.
"""

from __future__ import annotations

from dataclasses import dataclass
from itertools import permutations
from typing import Any

from rift import LimitExceeded, Snapshot, compile_expr


@dataclass(frozen=True)
class Judge:
    """One agent/expert/model submitting a Boolean judgment profile over RIFT atoms."""

    name: str
    profile: dict[str, bool]
    weight: int = 1

    def __post_init__(self):
        if not isinstance(self.name, str) or not self.name.strip():
            raise ValueError("judge name must be nonempty")
        if type(self.weight) is not int or self.weight <= 0:
            raise ValueError("judge weight must be a positive integer")
        if not isinstance(self.profile, dict):
            raise ValueError("judge profile must be a dict mapping atom -> bool")
        for k, v in self.profile.items():
            if type(v) is not bool:
                raise ValueError(f"judge {self.name!r} assignment for {k!r} must be bool")


def read_judges(spec) -> tuple[Judge, ...]:
    if isinstance(spec, dict):
        return tuple(
            Judge(name=k, profile=v["profile"], weight=v.get("weight", 1))
            for k, v in spec.items()
        )
    if isinstance(spec, list):
        return tuple(
            Judge(name=item["name"], profile=item["profile"], weight=item.get("weight", 1))
            for item in spec
        )
    raise ValueError("judges must be an object or array")


@dataclass(frozen=True)
class JudgmentReport:
    """Exact collective judgment aggregation diagnosis over a RIFT Snapshot."""

    status: str  # "consensus" | "conflict"
    discursive_paradox: bool
    majority_profile: dict[str, bool | None]
    majority_consistent: bool
    majority_conflict_core: tuple[str, ...]
    min_weighted_distance: int | None
    optimal_worlds_count: int
    example_consensus_world: dict[str, bool] | None
    cautious_atoms: dict[str, bool | str]  # True / False / "split"
    individually_inconsistent_judges: tuple[str, ...]

    def to_dict(self) -> dict[str, Any]:
        return {
            "status": self.status,
            "discursive_paradox": self.discursive_paradox,
            "majority_profile": dict(self.majority_profile),
            "majority_consistent": self.majority_consistent,
            "majority_conflict_core": list(self.majority_conflict_core),
            "min_weighted_distance": self.min_weighted_distance,
            "optimal_worlds_count": self.optimal_worlds_count,
            "example_consensus_world": self.example_consensus_world,
            "cautious_atoms": dict(self.cautious_atoms),
            "individually_inconsistent_judges": list(self.individually_inconsistent_judges),
        }


def _eval_world_in_snapshot(state: Snapshot, assign: dict[str, bool]) -> bool:
    d = state.diagram
    cur = state.root
    while cur not in (0, 1):
        node = d._nodes[cur]
        cur = node.high if assign[d.names[node.level]] else node.low
    return cur == 1


def aggregate_judgments(
    state: Snapshot,
    judges: tuple[Judge, ...] | list[Judge],
    *,
    queries: dict[str, Any] | None = None,
) -> tuple[JudgmentReport, dict[str, dict[str, Any]]]:
    """Exact Kemeny-Hamming judgment aggregation in O(|ROBDD|) directly over RIFT.

    For each atom i:
      - cost_false[i] = total weight of judges who voted True for atom i
      - cost_true[i]  = total weight of judges who voted False for atom i
    (Judges omitting atom i abstain on atom i with 0 penalty for either value.)
    """
    judges = tuple(judges)
    if not judges:
        raise ValueError("at least one judge is required")
    if len({j.name for j in judges}) != len(judges):
        raise ValueError("duplicate judge name")

    d = state.diagram
    n = len(d.names)
    for j in judges:
        for atom in j.profile:
            if atom not in d.order:
                raise ValueError(f"judge {j.name!r} references unknown atom {atom!r}")

    if state.root == 0:
        rep = JudgmentReport("conflict", False, {}, False, (), None, 0, None, {}, ())
        return rep, {}

    # Check individual consistency of complete judge profiles
    bad_judges = []
    for j in judges:
        if len(j.profile) == n and not _eval_world_in_snapshot(state, j.profile):
            bad_judges.append(j.name)
        elif len(j.profile) < n:
            sub = state
            for atom, val in j.profile.items():
                sub = sub.assume(f"__j_{atom}", atom, val)
            if sub.root == 0:
                bad_judges.append(j.name)

    # Compute per-atom costs & naive proposition-wise majority
    cost_false = [0] * n
    cost_true = [0] * n
    majority: dict[str, bool | None] = {}
    for i, atom in enumerate(d.names):
        w_true = sum(j.weight for j in judges if j.profile.get(atom) is True)
        w_false = sum(j.weight for j in judges if j.profile.get(atom) is False)
        cost_false[i] = w_true
        cost_true[i] = w_false
        if w_true > w_false:
            majority[atom] = True
        elif w_false > w_true:
            majority[atom] = False
        else:
            majority[atom] = None

    # Test consistency of proposition-wise majority!
    maj_state = state
    for atom, val in majority.items():
        if val is not None:
            maj_state = maj_state.assume(f"maj:{atom}", atom, val)
    maj_consistent = maj_state.root != 0
    maj_core: tuple[str, ...] = ()
    if not maj_consistent:
        maj_core = tuple(maj_state.ask(True, explain=True)["core"])
    discursive_paradox = (not bad_judges) and (not maj_consistent)

    # Exact O(|ROBDD|) DP computing minimum weighted Hamming distance AND the exact
    # sub-ROBDD of ALL optimal consistent worlds!
    # For skipped level k between start and node.level:
    #   - if cost_false[k] < cost_true[k]: optimal choice is False (0)
    #   - if cost_true[k] < cost_false[k]: optimal choice is True (1)
    #   - if tied: BOTH choices are optimal!
    memo: dict[int, tuple[int, int]] = {}  # node_ref -> (min_cost_from_node_level, opt_subroot)

    def wrap_skipped(start_lvl: int, end_lvl: int, child_cost: int, child_ref: int) -> tuple[int, int]:
        total = child_cost
        ref = child_ref
        for lvl in range(end_lvl - 1, start_lvl - 1, -1):
            cf = cost_false[lvl]
            ct = cost_true[lvl]
            if cf < ct:
                total += cf
                ref = d._intern(lvl, ref, 0)
            elif ct < cf:
                total += ct
                ref = d._intern(lvl, 0, ref)
            else:
                total += cf
                # Both low and high reach `ref` -> ROBDD reduction keeps `ref` unchanged!
        return total, ref

    def solve_node(ref: int) -> tuple[int, int]:
        if ref == 1:
            return 0, 1
        if ref in memo:
            return memo[ref]
        level, low, high = d._nodes[ref]
        cands: list[tuple[int, int, int]] = []  # (total_cost, opt_low_ref, opt_high_ref)
        low_opt_cost: int | None = None
        low_opt_ref = 0
        if low != 0:
            lc, lr = solve_node(low)
            lc, lr = wrap_skipped(level + 1, d._nodes[low].level, lc, lr)
            low_opt_cost = cost_false[level] + lc
            low_opt_ref = lr

        high_opt_cost: int | None = None
        high_opt_ref = 0
        if high != 0:
            hc, hr = solve_node(high)
            hc, hr = wrap_skipped(level + 1, d._nodes[high].level, hc, hr)
            high_opt_cost = cost_true[level] + hc
            high_opt_ref = hr

        if low_opt_cost is not None and (high_opt_cost is None or low_opt_cost < high_opt_cost):
            res = (low_opt_cost, d._intern(level, low_opt_ref, 0))
        elif high_opt_cost is not None and (low_opt_cost is None or high_opt_cost < low_opt_cost):
            res = (high_opt_cost, d._intern(level, 0, high_opt_ref))
        else:
            assert low_opt_cost is not None
            res = (low_opt_cost, d._intern(level, low_opt_ref, high_opt_ref))
        memo[ref] = res
        return res

    root_cost, root_opt = solve_node(state.root)
    min_dist, opt_root = wrap_skipped(0, d._nodes[state.root].level, root_cost, root_opt)

    opt_snap = Snapshot(d, state.rules, opt_root)
    cautious_atoms: dict[str, bool | str] = {}
    for atom in d.names:
        a_ans = opt_snap.ask(atom)
        if a_ans["status"] == "true":
            cautious_atoms[atom] = True
        elif a_ans["status"] == "false":
            cautious_atoms[atom] = False
        else:
            cautious_atoms[atom] = "split"

    q_results: dict[str, dict[str, Any]] = {}
    if queries:
        for qn, qexpr in queries.items():
            q_results[qn] = opt_snap.ask(qexpr, explain=True)

    report = JudgmentReport(
        status="consensus",
        discursive_paradox=discursive_paradox,
        majority_profile=majority,
        majority_consistent=maj_consistent,
        majority_conflict_core=maj_core,
        min_weighted_distance=min_dist,
        optimal_worlds_count=opt_snap.count,
        example_consensus_world=d.witness(opt_root),
        cautious_atoms=cautious_atoms,
        individually_inconsistent_judges=tuple(bad_judges),
    )
    return report, q_results


# ---------------------------------------------------------------------------
# Social Choice / Exact Rank Aggregation (Condorcet, Kemeny-Young, Schulze)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Voter:
    """One voter submitting a strict complete ranking (best -> worst) over candidates."""

    name: str
    ranking: tuple[str, ...]
    weight: int = 1

    def __post_init__(self):
        if not isinstance(self.name, str) or not self.name.strip():
            raise ValueError("voter name must be nonempty")
        if type(self.weight) is not int or self.weight <= 0:
            raise ValueError("voter weight must be a positive integer")
        if not self.ranking or len(set(self.ranking)) != len(self.ranking):
            raise ValueError(f"voter {self.name!r} ranking must be a nonempty list of distinct candidates")


def read_voters(spec) -> tuple[Voter, ...]:
    if isinstance(spec, dict):
        return tuple(
            Voter(name=k, ranking=tuple(v["ranking"]), weight=v.get("weight", 1))
            for k, v in spec.items()
        )
    if isinstance(spec, list):
        return tuple(
            Voter(name=item["name"], ranking=tuple(item["ranking"]), weight=item.get("weight", 1))
            for item in spec
        )
    raise ValueError("voters must be an object or array")


@dataclass(frozen=True)
class RankingReport:
    """Exact social choice consensus: Condorcet, Kemeny-Young and Schulze."""

    candidates: tuple[str, ...]
    condorcet_winner: str | None
    condorcet_cycle: tuple[str, ...] | None
    kemeny_min_distance: int
    kemeny_rankings: tuple[tuple[str, ...], ...]
    kemeny_winners: tuple[str, ...]
    schulze_winners: tuple[str, ...]
    pairwise_margins: dict[str, dict[str, int]]

    def to_dict(self) -> dict[str, Any]:
        return {
            "candidates": list(self.candidates),
            "condorcet_winner": self.condorcet_winner,
            "condorcet_cycle": None if self.condorcet_cycle is None else list(self.condorcet_cycle),
            "kemeny_min_distance": self.kemeny_min_distance,
            "kemeny_rankings": [list(r) for r in self.kemeny_rankings],
            "kemeny_winners": list(self.kemeny_winners),
            "schulze_winners": list(self.schulze_winners),
            "pairwise_margins": self.pairwise_margins,
        }


def _find_cycle(m: int, beats: list[list[bool]], names: tuple[str, ...]) -> tuple[str, ...] | None:
    """Find a directed cycle in the strict majority beat-graph if one exists."""
    color = [0] * m  # 0=unvisited, 1=visiting, 2=done
    stack: list[int] = []

    def dfs(u: int) -> tuple[str, ...] | None:
        color[u] = 1
        stack.append(u)
        for v in range(m):
            if not beats[u][v]:
                continue
            if color[v] == 1:
                idx = stack.index(v)
                cyc = stack[idx:] + [v]
                return tuple(names[x] for x in cyc)
            if color[v] == 0:
                res = dfs(v)
                if res is not None:
                    return res
        stack.pop()
        color[u] = 2
        return None

    for start in range(m):
        if color[start] == 0:
            res = dfs(start)
            if res is not None:
                return res
    return None


def aggregate_rankings(
    voters: tuple[Voter, ...] | list[Voter],
    *,
    max_candidates: int = 12,
) -> RankingReport:
    """Compute exact Condorcet, Kemeny-Young (via bitmask DP) and Schulze consensus."""
    voters = tuple(voters)
    if not voters:
        raise ValueError("at least one voter is required")
    cands = tuple(sorted(voters[0].ranking))
    m = len(cands)
    if m > max_candidates:
        raise LimitExceeded(f"at most {max_candidates} candidates supported for exact Kemeny-Young")
    cand_set = set(cands)
    for v in voters:
        if set(v.ranking) != cand_set:
            raise ValueError(f"voter {v.name!r} ranking does not match candidate set")

    idx_of = {c: i for i, c in enumerate(cands)}
    # d[i][j] = total weight of voters preferring i over j
    d = [[0] * m for _ in range(m)]
    for v in voters:
        pos = [idx_of[c] for c in v.ranking]
        for a_idx in range(m):
            u = pos[a_idx]
            for b_idx in range(a_idx + 1, m):
                d[u][pos[b_idx]] += v.weight

    margins = {
        cands[i]: {cands[j]: d[i][j] - d[j][i] for j in range(m) if i != j}
        for i in range(m)
    }

    # 1. Condorcet winner & cycle detection
    beats = [[d[i][j] > d[j][i] for j in range(m)] for i in range(m)]
    condorcet_winner = None
    for i in range(m):
        if all(beats[i][j] for j in range(m) if j != i):
            condorcet_winner = cands[i]
            break
    condorcet_cycle = None if condorcet_winner is not None else _find_cycle(m, beats, cands)

    # 2. Exact Kemeny-Young via Held-Karp bitmask DP:
    # Placing candidate c NEXT after prefix set `mask` incurs penalty:
    #   sum_{prev in mask} d[c][prev]   (voters who preferred c over an already-placed candidate!)
    # Wait: if `prev` is placed BEFORE `c`, we agree with d[prev][c] and disagree with d[c][prev]!
    full_mask = (1 << m) - 1
    INF = 10**18
    dp = [INF] * (1 << m)
    dp[0] = 0
    for mask in range(1 << m):
        cur_cost = dp[mask]
        if cur_cost == INF:
            continue
        for nxt in range(m):
            if (mask >> nxt) & 1:
                continue
            add = 0
            for prev in range(m):
                if (mask >> prev) & 1:
                    add += d[nxt][prev]
            nmask = mask | (1 << nxt)
            cand_cost = cur_cost + add
            if cand_cost < dp[nmask]:
                dp[nmask] = cand_cost

    min_kemeny = dp[full_mask]

    # Reconstruct ALL optimal Kemeny-Young rankings deterministically (capped at 64 ties)
    opt_rankings: list[tuple[str, ...]] = []

    def backtrack(mask: int, suffix: list[int]):
        if len(opt_rankings) >= 64:
            return
        if mask == 0:
            opt_rankings.append(tuple(cands[x] for x in reversed(suffix)))
            return
        for last in range(m):
            if not ((mask >> last) & 1):
                continue
            prev_mask = mask ^ (1 << last)
            add = 0
            for p in range(m):
                if (prev_mask >> p) & 1:
                    add += d[last][p]
            if dp[prev_mask] + add == dp[mask]:
                suffix.append(last)
                backtrack(prev_mask, suffix)
                suffix.pop()

    backtrack(full_mask, [])
    opt_rankings.sort()
    kemeny_winners = tuple(sorted({r[0] for r in opt_rankings}))

    # 3. Exact Schulze (Beatpath / Floyd-Warshall widest path)
    p = [[0] * m for _ in range(m)]
    for i in range(m):
        for j in range(m):
            if i != j and d[i][j] > d[j][i]:
                p[i][j] = d[i][j]
    for k in range(m):
        for i in range(m):
            if i == k:
                continue
            for j in range(m):
                if j == i or j == k:
                    continue
                via = min(p[i][k], p[k][j])
                if via > p[i][j]:
                    p[i][j] = via
    schulze_winners = tuple(
        cands[i]
        for i in range(m)
        if all(p[i][j] >= p[j][i] for j in range(m) if j != i)
    )

    return RankingReport(
        candidates=cands,
        condorcet_winner=condorcet_winner,
        condorcet_cycle=condorcet_cycle,
        kemeny_min_distance=min_kemeny,
        kemeny_rankings=tuple(opt_rankings),
        kemeny_winners=kemeny_winners,
        schulze_winners=schulze_winners,
        pairwise_margins=margins,
    )


def check_manipulable(
    voters: tuple[Voter, ...] | list[Voter],
    *,
    rule: str = "kemeny",
    max_candidates: int = 6,
) -> dict[str, Any]:
    """Exact strategic manipulation (Gibbard-Satterthwaite) audit.

    Checks whether any single voter can submit a dishonest ranking that yields a
    strictly better unique winner (by that voter's true ranking) under `rule`
    ('kemeny' or 'schulze').
    """
    if rule not in ("kemeny", "schulze"):
        raise ValueError("rule must be 'kemeny' or 'schulze'")
    voters = tuple(voters)
    cands = tuple(sorted(voters[0].ranking))
    if len(cands) > max_candidates:
        raise LimitExceeded(f"manipulation audit supports at most {max_candidates} candidates")

    def winner_of(vs: tuple[Voter, ...]) -> str:
        rep = aggregate_rankings(vs)
        ws = rep.kemeny_winners if rule == "kemeny" else rep.schulze_winners
        return ws[0]  # deterministic lexicographic tie-break

    truthful_winner = winner_of(voters)
    manipulations = []
    all_perms = list(permutations(cands))
    for vi, voter in enumerate(voters):
        true_rank = {c: pos for pos, c in enumerate(voter.ranking)}
        base_pos = true_rank[truthful_winner]
        for perm in all_perms:
            if perm == voter.ranking:
                continue
            mod = voters[:vi] + (Voter(voter.name, perm, voter.weight),) + voters[vi + 1 :]
            new_winner = winner_of(mod)
            if true_rank[new_winner] < base_pos:
                manipulations.append(
                    {
                        "voter": voter.name,
                        "true_ranking": list(voter.ranking),
                        "manipulated_ranking": list(perm),
                        "truthful_winner": truthful_winner,
                        "manipulated_winner": new_winner,
                    }
                )
                break  # One witness per manipulable voter is enough

    return {
        "rule": rule,
        "truthful_winner": truthful_winner,
        "strategy_proof_here": len(manipulations) == 0,
        "manipulable_voters": manipulations,
    }
