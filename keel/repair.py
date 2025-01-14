"""Exact weighted All-MUS, All-MCS, optimal belief repair, and cautious truth.

Every repair is computed exactly over a shared RIFT ROBDD arena.
Hard axioms are never retracted. Soft assumptions carry positive integer weights
(retraction costs). When the soft assumptions conflict with the hard axioms or
with each other, KEEL enumerates Minimal Unsatisfiable Subsets (MUS) and Minimal
Correction Subsets (MCS) using exact hitting-set duality, identifies all
minimum-cost repairs, and answers queries cautiously across every optimal repair.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any

from rift import LimitExceeded, Snapshot, compile_expr
from rift.diagram import Diagram


@dataclass(frozen=True)
class Assumption:
    """A retractable weighted belief or observation."""

    name: str
    expr: Any
    weight: int = 1
    value: bool = True
    source: str = ""

    def __post_init__(self):
        if not isinstance(self.name, str) or not self.name.strip():
            raise ValueError("assumption name must be a nonempty string")
        if type(self.weight) is not int or self.weight <= 0:
            raise ValueError("assumption weight must be a positive integer")
        if type(self.value) is not bool:
            raise ValueError("assumption value must be a boolean")
        if not isinstance(self.source, str):
            raise ValueError("assumption source must be a string")


def read_assumptions(spec) -> tuple[Assumption, ...]:
    """Parse a JSON mapping or list of weighted assumptions."""
    if isinstance(spec, dict):
        items = []
        for name, item in spec.items():
            if not isinstance(item, dict) or "expr" not in item:
                raise ValueError(f"assumption {name!r} must be an object with 'expr'")
            items.append(
                Assumption(
                    name=name,
                    expr=item["expr"],
                    weight=item.get("weight", 1),
                    value=item.get("value", True),
                    source=item.get("source", ""),
                )
            )
        return tuple(items)
    if isinstance(spec, list):
        items = []
        for item in spec:
            if not isinstance(item, dict) or "name" not in item or "expr" not in item:
                raise ValueError("each assumption must have 'name' and 'expr'")
            items.append(
                Assumption(
                    name=item["name"],
                    expr=item["expr"],
                    weight=item.get("weight", 1),
                    value=item.get("value", True),
                    source=item.get("source", ""),
                )
            )
        return tuple(items)
    raise ValueError("assumptions must be an object or array")


@dataclass(frozen=True)
class Repair:
    """One minimal correction subset (MCS) restoring consistency."""

    retracted: tuple[str, ...]
    kept: tuple[str, ...]
    cost: int
    worlds: int
    snapshot: Snapshot = field(repr=False)

    def to_dict(self) -> dict[str, Any]:
        return {
            "retracted": list(self.retracted),
            "kept": list(self.kept),
            "cost": self.cost,
            "worlds": self.worlds,
        }


@dataclass(frozen=True)
class RepairReport:
    """Complete exact diagnosis of a belief base."""

    status: str  # "consistent" | "repaired" | "inconsistent_hard"
    min_cost: int | None
    hard_core: tuple[str, ...]
    muses: tuple[tuple[str, ...], ...]
    mcses: tuple[Repair, ...]
    optimal_repairs: tuple[Repair, ...]

    def to_dict(self) -> dict[str, Any]:
        return {
            "status": self.status,
            "min_cost": self.min_cost,
            "hard_core": list(self.hard_core),
            "muses": [list(m) for m in self.muses],
            "mcses": [r.to_dict() for r in self.mcses],
            "optimal_repairs": [r.to_dict() for r in self.optimal_repairs],
        }


@dataclass(frozen=True)
class RevisionResult:
    """Exact AGM-style belief revision after integrating new hard evidence."""

    status: str  # "retained_all" | "revised" | "inconsistent_hard"
    min_cost: int | None
    optimal_repairs: tuple[Repair, ...]
    always_retracted: tuple[str, ...]
    always_kept: tuple[str, ...]

    def to_dict(self) -> dict[str, Any]:
        return {
            "status": self.status,
            "min_cost": self.min_cost,
            "always_retracted": list(self.always_retracted),
            "always_kept": list(self.always_kept),
            "optimal_repairs": [r.to_dict() for r in self.optimal_repairs],
        }


class BeliefBase:
    """Hard RIFT axioms combined with retractable weighted soft assumptions."""

    def __init__(
        self,
        atoms: list[str],
        hard_rules: dict[str, Any],
        assumptions: tuple[Assumption, ...] | list[Assumption] = (),
        *,
        max_nodes: int = 100_000,
    ):
        self.atoms = list(atoms)
        self.hard_rules = dict(hard_rules)
        self.base = Snapshot.create(self.atoms, self.hard_rules, max_nodes=max_nodes)
        self.diagram: Diagram = self.base.diagram
        self.assumptions: tuple[Assumption, ...] = tuple(assumptions)
        names = [a.name for a in self.assumptions]
        if len(set(names)) != len(names):
            raise ValueError("duplicate assumption name")
        hard_names = set(self.hard_rules)
        overlap = hard_names.intersection(names)
        if overlap:
            raise ValueError(f"assumption collides with hard rule: {sorted(overlap)[0]}")
        self._compiled: tuple[tuple[Assumption, int], ...] = tuple(
            (a, self._compile_assumption(a)) for a in self.assumptions
        )
        self._by_name: dict[str, tuple[Assumption, int]] = {
            a.name: (a, term) for a, term in self._compiled
        }

    def _compile_assumption(self, assumption: Assumption) -> int:
        term = compile_expr(self.diagram, assumption.expr)
        return term if assumption.value else self.diagram.negate(term)

    def _intersect_indices(self, indices: tuple[int, ...] | frozenset[int]) -> int:
        root = self.base.root
        for i in sorted(indices):
            root = self.diagram.both(root, self._compiled[i][1])
            if root == 0:
                return 0
        return root

    def _snapshot_from_kept(self, kept_indices: tuple[int, ...]) -> Snapshot:
        state = self.base
        for i in kept_indices:
            a, _ = self._compiled[i]
            state = state.assume(a.name, a.expr, a.value)
        return state

    def add_assumption(self, assumption: Assumption) -> BeliefBase:
        return BeliefBase(
            self.atoms,
            self.hard_rules,
            self.assumptions + (assumption,),
            max_nodes=self.diagram.max_nodes,
        )

    def diagnose(
        self,
        *,
        max_assumptions: int = 24,
        max_steps: int = 50_000,
    ) -> RepairReport:
        """Compute exact All-MUS, All-MCS, and all minimum-cost optimal repairs.

        Uses exact iterative hitting-set duality (MARCO / Reiter-HS style):
        - Each unexplored subset seed S is tested for consistency with hard axioms.
        - If consistent: grow S to a maximal consistent subset (MSS); its complement
          is an exact Minimal Correction Subset (MCS).
        - If inconsistent: shrink S to an inclusion-minimal unsatisfiable subset
          (MUS).
        - Every new MUS blocks all supersets; every new MSS blocks all subsets,
          represented compactly in a separate RIFT ROBDD over assumption selectors!
        Using a RIFT ROBDD as the map solver makes subset/superset blocking exact
        and deterministic with zero third-party SAT solver dependencies.
        """
        m = len(self._compiled)
        if m > max_assumptions:
            raise LimitExceeded(f"at most {max_assumptions} soft assumptions supported")

        if self.base.root == 0:
            hard_info = self.base.ask(True, explain=True)
            return RepairReport(
                status="inconsistent_hard",
                min_cost=None,
                hard_core=tuple(hard_info["core"]),
                muses=(),
                mcses=(),
                optimal_repairs=(),
            )

        all_indices = tuple(range(m))
        full_root = self._intersect_indices(all_indices)
        if full_root != 0:
            snap = self._snapshot_from_kept(all_indices)
            repair = Repair(
                retracted=(),
                kept=tuple(a.name for a, _ in self._compiled),
                cost=0,
                worlds=snap.count,
                snapshot=snap,
            )
            return RepairReport(
                status="consistent",
                min_cost=0,
                hard_core=(),
                muses=(),
                mcses=(repair,),
                optimal_repairs=(repair,),
            )

        # Map solver ROBDD over m Boolean variables: bit i = 1 means assumption i is kept.
        map_names = [f"s{i}" for i in range(m)]
        map_d = Diagram(map_names, max_nodes=max(100_000, max_steps * 4))
        map_atoms = [map_d.atom(name) for name in map_names]
        unexplored = 1  # All 2^m subsets initially unexplored

        muses_idx: list[tuple[int, ...]] = []
        mcses_idx: list[tuple[int, ...]] = []
        steps = 0

        def pick_maximal_seed(ref: int) -> tuple[int, ...]:
            """Pick a maximal satisfying assignment (preferring 1 over 0) from map ROBDD."""
            chosen: list[int] = []
            level = 0
            cur = ref
            while level < m:
                node = map_d._nodes[cur]
                if node.level > level:
                    # Skipped variable can take 1 freely (maximizes kept assumptions)
                    chosen.append(level)
                    level += 1
                else:
                    if node.high != 0:
                        chosen.append(level)
                        cur = node.high
                    else:
                        cur = node.low
                    level += 1
            return tuple(chosen)

        def block_supersets(subset: tuple[int, ...]) -> int:
            """Block all sets T >= subset: require at least one i in subset to be 0."""
            clause = 0
            for i in subset:
                clause = map_d.ite(map_atoms[i], clause, 1)  # clause |= ~s_i
            return clause

        def block_subsets(subset: tuple[int, ...]) -> int:
            """Block all sets T <= subset: require at least one i not in subset to be 1."""
            subset_set = set(subset)
            clause = 0
            for i in range(m):
                if i not in subset_set:
                    clause = map_d.ite(map_atoms[i], 1, clause)  # clause |= s_i
            return clause

        def shrink_to_mus(seed: tuple[int, ...]) -> tuple[int, ...]:
            kept = list(seed)
            for pos in reversed(range(len(kept))):
                trial = kept[:pos] + kept[pos + 1 :]
                if self._intersect_indices(trial) == 0:
                    kept = trial
            return tuple(kept)

        def grow_to_mss(seed: tuple[int, ...]) -> tuple[int, ...]:
            kept = list(seed)
            kept_set = set(kept)
            cur_root = self._intersect_indices(kept)
            for i in range(m):
                if i not in kept_set:
                    nxt = self.diagram.both(cur_root, self._compiled[i][1])
                    if nxt != 0:
                        cur_root = nxt
                        kept.append(i)
                        kept_set.add(i)
            kept.sort()
            return tuple(kept)

        while unexplored != 0:
            steps += 1
            if steps > max_steps:
                raise LimitExceeded("repair enumeration step limit exceeded")
            seed = pick_maximal_seed(unexplored)
            if self._intersect_indices(seed) != 0:
                mss = grow_to_mss(seed)
                mss_set = set(mss)
                mcs = tuple(i for i in range(m) if i not in mss_set)
                mcses_idx.append(mcs)
                unexplored = map_d.both(unexplored, block_subsets(mss))
            else:
                mus = shrink_to_mus(seed)
                muses_idx.append(mus)
                unexplored = map_d.both(unexplored, block_supersets(mus))

        # Build canonical sorted Repair objects
        muses = tuple(
            sorted(
                (tuple(self._compiled[i][0].name for i in mus) for mus in muses_idx),
                key=lambda tup: (len(tup), tup),
            )
        )

        repairs: list[Repair] = []
        for mcs in mcses_idx:
            mcs_set = set(mcs)
            kept_idx = tuple(i for i in range(m) if i not in mcs_set)
            cost = sum(self._compiled[i][0].weight for i in mcs)
            snap = self._snapshot_from_kept(kept_idx)
            repairs.append(
                Repair(
                    retracted=tuple(self._compiled[i][0].name for i in mcs),
                    kept=tuple(self._compiled[i][0].name for i in kept_idx),
                    cost=cost,
                    worlds=snap.count,
                    snapshot=snap,
                )
            )

        repairs.sort(key=lambda r: (r.cost, len(r.retracted), r.retracted))
        min_cost = repairs[0].cost
        optimal = tuple(r for r in repairs if r.cost == min_cost)

        return RepairReport(
            status="repaired",
            min_cost=min_cost,
            hard_core=(),
            muses=muses,
            mcses=tuple(repairs),
            optimal_repairs=optimal,
        )

    def ask_cautious(
        self,
        expr: Any,
        *,
        report: RepairReport | None = None,
        explain: bool = True,
    ) -> dict[str, Any]:
        """Paraconsistent cautious query across ALL minimum-cost optimal repairs.

        - 'true'  : holds in EVERY world of EVERY optimal repair.
        - 'false' : refuted in EVERY world of EVERY optimal repair.
        - 'split' : true in at least one optimal-repair world and false in at least one.
        - 'inconsistent_hard' : hard axioms themselves are unsatisfiable.
        """
        diag = self.diagnose() if report is None else report
        if diag.status == "inconsistent_hard":
            return {
                "status": "inconsistent_hard",
                "hard_core": list(diag.hard_core),
                "repairs_checked": 0,
            }

        target = compile_expr(self.diagram, expr)
        # Union of all worlds across all optimal repairs!
        union_root = 0
        per_repair = []
        for repair in diag.optimal_repairs:
            union_root = self.diagram.ite(repair.snapshot.root, 1, union_root)
            ans = repair.snapshot.ask(expr, explain=False)
            per_repair.append(
                {
                    "retracted": list(repair.retracted),
                    "cost": repair.cost,
                    "status": ans["status"],
                    "worlds": ans["worlds"],
                    "yes": ans["yes"],
                    "no": ans["no"],
                }
            )

        yes = self.diagram.both(union_root, target)
        no = self.diagram.ite(target, 0, union_root)
        if not no:
            status = "true"
        elif not yes:
            status = "false"
        else:
            status = "split"

        result: dict[str, Any] = {
            "status": status,
            "repair_status": diag.status,
            "min_repair_cost": diag.min_cost,
            "repairs_checked": len(diag.optimal_repairs),
            "union_worlds": self.diagram.count(union_root),
            "yes_worlds": self.diagram.count(yes),
            "no_worlds": self.diagram.count(no),
            "credulous_yes": yes != 0,
            "credulous_no": no != 0,
            "per_repair": per_repair,
        }
        if explain:
            if status == "split":
                dist, first, second = self.diagram.closest(yes, no)
                result["distance"] = dist
                result["changes"] = [k for k in first if first[k] != second[k]]
                result["witnesses"] = {"yes": first, "no": second}
            else:
                result["witnesses"] = {
                    "yes": self.diagram.witness(yes),
                    "no": self.diagram.witness(no),
                }
        return result

    def revise(self, new_hard_rules: dict[str, Any]) -> RevisionResult:
        """Exact AGM belief revision: enforce new hard rules and minimally retract soft beliefs."""
        merged_hard = dict(self.hard_rules)
        for label, expr in new_hard_rules.items():
            if label in merged_hard or label in self._by_name:
                raise ValueError(f"rule label already exists: {label}")
            merged_hard[label] = expr
        revised_base = BeliefBase(
            self.atoms,
            merged_hard,
            self.assumptions,
            max_nodes=self.diagram.max_nodes,
        )
        diag = revised_base.diagnose()
        if diag.status == "inconsistent_hard":
            return RevisionResult(
                status="inconsistent_hard",
                min_cost=None,
                optimal_repairs=(),
                always_retracted=(),
                always_kept=(),
            )
        retracted_sets = [set(r.retracted) for r in diag.optimal_repairs]
        kept_sets = [set(r.kept) for r in diag.optimal_repairs]
        always_retracted = tuple(sorted(set.intersection(*retracted_sets))) if retracted_sets else ()
        always_kept = tuple(sorted(set.intersection(*kept_sets))) if kept_sets else ()
        return RevisionResult(
            status="retained_all" if diag.min_cost == 0 else "revised",
            min_cost=diag.min_cost,
            optimal_repairs=diag.optimal_repairs,
            always_retracted=always_retracted,
            always_kept=always_kept,
        )
