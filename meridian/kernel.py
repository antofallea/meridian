"""Unified Epistemic World Kernel: one verifiable cognitive loop over all 11 exact engines.

Cognitive loop:
  1.  STRATA   : branchable, retractable SQLite journal of weighted observations.
  2.  RIFT     : exact ROBDD possible worlds & irreducible explanations.
  3.  KEEL     : exact All-MUS/All-MCS optimal repairs & cautious truth under conflict.
  4.  PARALLAX : exact adaptive minimax measurement plans for Boolean questions.
  5.  FULCRUM  : exact safety-filtered Maximin, Minimax-Regret, Pareto & Sense-Then-Act VoI.
  6.  PRISM    : exact causal do() interventions, twin counterfactuals & minimal control.
  7.  UMBRA    : exact credal probability bounds [P_min, P_max], dilation & Gamma-Maximin.
  8.  VIGIL    : exact S5n multi-agent epistemic logic, privacy non-leak & strategic games.
  9.  EPOCH    : exact temporal invariants (AG, EF, AF) & trap-free safety synthesis (nu Z).
  10. CONCORD  : exact paradox-free collective truth (Kemeny-Hamming, Condorcet, Kemeny-Young, Schulze).
  11. QUOTIENT : exact ROBDD projection, irrelevance, symmetry & strong bisimulation minimization.
"""

from __future__ import annotations

import hashlib
import json
from dataclasses import asdict, dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any

from axiom import (
    CONSTRUCTIVE_AXIOMS,
    STANDARD_AXIOMS,
    AxiomProver,
    LeanBridge,
    ProofObligation,
    TreeSearchProver,
    audit_proof_strategy,
    emit_obligation,
    make_nexus_step_policy,
    to_meridian_observations,
)
from concord import (
    Judge,
    Voter,
    aggregate_judgments,
    aggregate_rankings,
    check_manipulable,
    read_judges,
    read_voters,
)
from epoch import TemporalSystem, read_system
from fulcrum import (
    Action,
    ActionProbe,
    maximin,
    minimax_regret,
    pareto,
    plan_act,
    read_actions,
    read_probes as read_fulcrum_probes,
)
from keel import Assumption, BeliefBase
from parallax import Probe, plan as plan_parallax
from prism import CausalModel, Lever, read_levers, read_model
from quotient import (
    find_irrelevant_for_query,
    find_redundant_atoms,
    find_swap_symmetries,
    minimize_bisimulation,
)
from rift import Snapshot, loads
from strata import Ledger
from umbra import CredalAction, CredalModel, read_intervals
from vigil import EpistemicWorld, StrategicGame, read_game


def _canonical_id(data: dict[str, Any]) -> str:
    payload = json.dumps(data, sort_keys=True, ensure_ascii=False, separators=(",", ":"))
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()[:16]


@dataclass(frozen=True)
class WorldSpec:
    """Immutable declarative specification of a unified 11-engine world."""

    title: str
    identity: str
    atoms: tuple[str, ...]
    hard_rules: dict[str, Any]
    questions: dict[str, Any]
    probes: dict[str, ActionProbe]
    actions: tuple[Action, ...]
    budget: int
    source_weights: dict[str, int]
    causal_model: CausalModel | None
    levers: tuple[Lever, ...]
    credal_intervals: dict[str, tuple[Fraction, Fraction]] | None
    agent_observations: dict[str, list[Any]] | None
    strategic_game: StrategicGame | None
    temporal_system: TemporalSystem | None
    temporal_safe: Any
    temporal_goal: Any
    council_judges: tuple[Judge, ...]
    council_voters: tuple[Voter, ...]
    lean_library: dict[str, Any] | None
    source_dir: Path | None
    raw: dict[str, Any]


def load_world(source: dict[str, Any] | Path | str) -> WorldSpec:
    """Load and validate a unified MERIDIAN world specification."""
    source_dir: Path | None = None
    if isinstance(source, (str, Path)):
        src_path = Path(source).resolve()
        source_dir = src_path.parent
        data = loads(src_path.read_text("utf-8"))
    elif isinstance(source, dict):
        data = source
    else:
        raise ValueError("world source must be a path or dict")

    if not isinstance(data, dict):
        raise ValueError("world spec must be a JSON object")

    atoms = tuple(data["atoms"])
    hard_rules = dict(data.get("hard_rules", data.get("rules", {})))
    Snapshot.create(list(atoms), hard_rules)

    questions = dict(data.get("questions", {}))
    probes_tuple = read_fulcrum_probes(data.get("probes", {}))
    probes = {p.name: p for p in probes_tuple}
    actions = read_actions(data["actions"]) if data.get("actions") else ()
    budget = int(data.get("budget", 0))
    if budget < 0:
        raise ValueError("budget must be nonnegative")

    source_weights = {
        str(k): int(v) for k, v in data.get("source_weights", {}).items()
    }
    for k, w in source_weights.items():
        if w <= 0:
            raise ValueError(f"source weight for {k!r} must be a positive integer")

    causal_model = None
    levers: tuple[Lever, ...] = ()
    if data.get("causal"):
        causal_spec = data["causal"]
        causal_model = read_model(causal_spec)
        if "levers" in causal_spec:
            levers = read_levers(causal_spec["levers"])

    credal_intervals = (
        read_intervals(data["credal_intervals"]) if data.get("credal_intervals") else None
    )
    agent_observations = (
        {str(k): list(v) for k, v in data["agents"].items()} if data.get("agents") else None
    )
    strategic_game = read_game(data["game"]) if data.get("game") else None

    temporal_system = None
    temporal_safe = True
    temporal_goal = False
    if data.get("temporal"):
        temporal_system = read_system(data["temporal"])
        temporal_safe = data["temporal"].get("safe", True)
        temporal_goal = data["temporal"].get("goal", False)

    council_judges = read_judges(data["judges"]) if data.get("judges") else ()
    council_voters = read_voters(data["voters"]) if data.get("voters") else ()
    lean_library = dict(data["lean_library"]) if data.get("lean_library") else None

    return WorldSpec(
        title=str(data.get("title", "Untitled World")),
        identity=_canonical_id(data),
        atoms=atoms,
        hard_rules=hard_rules,
        questions=questions,
        probes=probes,
        actions=actions,
        budget=budget,
        source_weights=source_weights,
        causal_model=causal_model,
        levers=levers,
        credal_intervals=credal_intervals,
        agent_observations=agent_observations,
        strategic_game=strategic_game,
        temporal_system=temporal_system,
        temporal_safe=temporal_safe,
        temporal_goal=temporal_goal,
        council_judges=council_judges,
        council_voters=council_voters,
        lean_library=lean_library,
        source_dir=source_dir,
        raw=data,
    )


class WorldKernel:
    """Live epistemic world engine uniting all 11 exact symbolic engines."""

    def __init__(
        self,
        spec: WorldSpec,
        db_path: str | Path = ":memory:",
        *,
        dynamic_source_weights: dict[str, int] | None = None,
    ):
        self.spec = spec
        self.ledger = Ledger(str(db_path), spec.identity)
        self._dynamic_weights = dict(dynamic_source_weights or {})

    def __enter__(self) -> WorldKernel:
        return self

    def __exit__(self, *exc):
        self.close()

    def close(self) -> None:
        self.ledger.close()

    def set_source_weights(self, weights: dict[str, int]) -> None:
        """Update soft retraction weights (e.g. derived from ChronoWeave corroboration)."""
        for k, w in weights.items():
            if type(w) is not int or w <= 0:
                raise ValueError(f"weight for {k!r} must be a positive integer")
            self._dynamic_weights[str(k)] = w

    def head(self, branch: str = "main") -> int:
        return self.ledger.head(branch)

    def branches(self) -> dict[str, int]:
        return self.ledger.branches()

    def fork(self, name: str, revision: int | None = None, *, from_branch: str = "main") -> None:
        rev = self.head(from_branch) if revision is None else revision
        self.ledger.fork(name, rev)

    def observe(
        self,
        probe: str,
        answer: bool,
        *,
        source: str,
        expected: int | None = None,
        branch: str = "main",
    ) -> int:
        if probe not in self.spec.probes:
            raise ValueError(f"unknown probe: {probe!r}")
        exp = self.head(branch) if expected is None else expected
        return self.ledger.observe(probe, answer, source=source, expected=exp, branch=branch)

    def retract(
        self,
        revision: int,
        *,
        source: str,
        expected: int | None = None,
        branch: str = "main",
    ) -> int:
        exp = self.head(branch) if expected is None else expected
        return self.ledger.retract(revision, source=source, expected=exp, branch=branch)

    def _source_weight(self, source: str) -> int:
        if source in self._dynamic_weights:
            return self._dynamic_weights[source]
        return self.spec.source_weights.get(source, 1)

    def belief_base(self, revision: int) -> BeliefBase:
        assumptions = []
        for ev in self.ledger.active(revision):
            probe = self.spec.probes[ev.probe]
            assumptions.append(
                Assumption(
                    name=f"@{ev.revision}:{ev.probe}",
                    expr=probe.expr,
                    weight=self._source_weight(ev.source),
                    value=bool(ev.answer),
                    source=ev.source,
                )
            )
        return BeliefBase(list(self.spec.atoms), self.spec.hard_rules, assumptions)

    def effective_snapshot(self, revision: int) -> tuple[Snapshot, dict[str, Any]]:
        """Return consistent RIFT Snapshot, or exact union of all KEEL optimal repairs."""
        bb = self.belief_base(revision)
        diag = bb.diagnose()
        if diag.status == "consistent":
            return diag.optimal_repairs[0].snapshot, diag.to_dict()
        if diag.status == "inconsistent_hard":
            return Snapshot.create(list(self.spec.atoms), self.spec.hard_rules), diag.to_dict()
        d = bb.diagram
        union_root = 0
        for rep in diag.optimal_repairs:
            union_root = d.ite(rep.snapshot.root, 1, union_root)
        return Snapshot(d, bb.base.rules, union_root), diag.to_dict()

    def certify(
        self,
        *,
        branch: str = "main",
        revision: int | None = None,
        question: str | None = None,
        criterion: str = "maximin",
        budget: int | None = None,
        include_lean: bool = False,
        lean_constructive: bool = False,
    ) -> dict[str, Any]:
        """Produce a complete, deterministic World Certificate unifying all 12 exact engines."""
        rev = self.head(branch) if revision is None else revision
        path = self.ledger.history(rev)
        spent = sum(self.spec.probes[e.probe].cost for e in path if e.probe is not None)
        limit = self.spec.budget if budget is None else budget
        remaining = max(limit - spent, 0)

        bb = self.belief_base(rev)
        snap, repair_diag = self.effective_snapshot(rev)
        in_conflict = repair_diag["status"] == "repaired"

        cert: dict[str, Any] = {
            "world": self.spec.title,
            "identity": self.spec.identity,
            "branch": branch,
            "revision": rev,
            "epistemic_status": repair_diag["status"],
            "consistent_worlds": snap.count,
            "budget": {"limit": limit, "spent": spent, "remaining": remaining},
            "repair": repair_diag,
            "truths": {},
            "abstraction": {
                "redundant": find_redundant_atoms(snap),
                "swap_symmetries": [list(p) for p in find_swap_symmetries(snap)],
            },
            "history": [asdict(e) for e in path],
        }

        q_names = [question] if question is not None else list(self.spec.questions.keys())
        parallax_probes = [
            Probe(p.name, p.expr, p.cost, p.prompt) for p in self.spec.probes.values()
        ]
        credal_model = (
            CredalModel(snap, self.spec.credal_intervals)
            if self.spec.credal_intervals is not None
            else None
        )

        for qn in q_names:
            if qn not in self.spec.questions:
                raise ValueError(f"unknown question: {qn!r}")
            qexpr = self.spec.questions[qn]
            ans = bb.ask_cautious(qexpr, explain=True) if in_conflict else snap.ask(qexpr, explain=True)
            p_plan = plan_parallax(snap, qexpr, parallax_probes, budget=remaining).report(tree=False)
            entry: dict[str, Any] = {
                "answer": ans,
                "parallax_probe": p_plan,
                "essential_atoms": find_irrelevant_for_query(snap, qexpr)["essential_subset"],
            }
            if credal_model is not None:
                entry["credal_bounds"] = credal_model.bounds(qexpr).to_dict()
            cert["truths"][qn] = entry

        if self.spec.actions:
            probes_list = list(self.spec.probes.values())
            dec_block: dict[str, Any] = {
                "maximin": maximin(snap, self.spec.actions).to_dict(),
                "minimax_regret": minimax_regret(snap, self.spec.actions).to_dict(),
                "pareto": pareto(snap, self.spec.actions).to_dict(),
                "active_policy": plan_act(
                    snap,
                    self.spec.actions,
                    probes_list,
                    budget=remaining,
                    criterion=criterion,
                ).report(tree=True),
            }
            if credal_model is not None:
                c_actions = [
                    CredalAction(
                        a.name,
                        terms=tuple((t.expr, Fraction(t.value)) for t in a.terms),
                        base=Fraction(a.base),
                        safe_if=a.safe_if,
                    )
                    for a in self.spec.actions
                ]
                dec_block["gamma_maximin"] = credal_model.decide_gamma_maximin(c_actions).to_dict()
            cert["decisions"] = dec_block

        if self.spec.strategic_game is not None:
            g = self.spec.strategic_game
            cert["strategic"] = {
                "nash_equilibria": g.nash_equilibria(),
                "iesds": g.iesds(),
                "stackelberg": g.stackelberg()["pessimistic_optimal"],
                "security": g.security()["optimal"],
            }

        if self.spec.temporal_system is not None:
            ts = self.spec.temporal_system
            obs = {"safe": self.spec.temporal_safe, "goal": self.spec.temporal_goal}
            bq = minimize_bisimulation(ts, obs)
            cert["temporal"] = {
                "invariant_AG_safe": ts.check_invariant(self.spec.temporal_safe),
                "shortest_safe_plan_EF_goal": ts.shortest_plan(
                    self.spec.temporal_goal, safe=self.spec.temporal_safe
                ),
                "trap_free_controller": ts.synthesize_safe_controller(self.spec.temporal_safe),
                "bisimulation_quotient": bq.to_dict(),
            }

        if self.spec.council_judges or self.spec.council_voters:
            concord_block: dict[str, Any] = {}
            if self.spec.council_judges:
                j_rep, _ = aggregate_judgments(snap, self.spec.council_judges)
                concord_block["judgment_aggregation"] = j_rep.to_dict()
            if self.spec.council_voters:
                r_rep = aggregate_rankings(self.spec.council_voters)
                concord_block["rank_aggregation"] = r_rep.to_dict()
                if len(self.spec.council_voters[0].ranking) <= 6:
                    concord_block["manipulation_audit"] = check_manipulable(self.spec.council_voters)
            cert["concord"] = concord_block

        if include_lean and self.spec.lean_library is not None:
            cert["lean_formal"] = self.audit_lean_library(
                constructive=lean_constructive,
                world_cert=cert,
            )

        return cert

    # --- AXIOM (12th Exact Engine: Lean 4 Infinite-Domain Proof Kernel) ---
    def _resolve_lean_root(self) -> Path:
        if self.spec.lean_library is None:
            raise ValueError("this world declares no lean_library")
        raw_root = Path(self.spec.lean_library["root"])
        if raw_root.is_absolute():
            return raw_root
        base = self.spec.source_dir if self.spec.source_dir is not None else Path.cwd()
        return (base / raw_root).resolve()

    def audit_lean_library(
        self,
        *,
        lean_bin: str | Path | None = None,
        constructive: bool = False,
        inject_observations: bool = False,
        branch: str = "main",
        world_cert: dict[str, Any] | None = None,
    ) -> dict[str, Any]:
        """Verify all Lean 4 theorem modules attached to this world via AXIOM."""
        root = self._resolve_lean_root()
        lib_cfg = self.spec.lean_library or {}
        files_cfg = lib_cfg.get("files")
        targets = [(root / f).resolve() for f in files_cfg] if files_cfg else None
        allowed = CONSTRUCTIVE_AXIOMS if constructive else STANDARD_AXIOMS
        bridge = LeanBridge(lean_bin=lean_bin, allowed_axioms=allowed)
        reports = bridge.verify_library(root, targets=targets)

        injected: list[dict[str, Any]] = []
        if inject_observations and lib_cfg.get("theorem_to_probe"):
            obs_list = to_meridian_observations(reports, dict(lib_cfg["theorem_to_probe"]))
            for obs in obs_list:
                rev = self.observe(
                    obs["probe"],
                    bool(obs["answer"]),
                    source=obs["source"],
                    branch=branch,
                )
                injected.append({**obs, "revision": rev})

        cert_ref = world_cert if world_cert is not None else {
            "world": self.spec.title,
            "epistemic_status": "consistent",
            "consistent_worlds": self.effective_snapshot(self.head(branch))[0].count,
        }
        audit = audit_proof_strategy(cert_ref, reports)
        if injected:
            audit["injected_observations"] = injected
        return audit

    def lean_verify_source(
        self,
        source: str,
        *,
        theorems: list[str] | None = None,
        constructive: bool = False,
        lean_bin: str | Path | None = None,
    ) -> dict[str, Any]:
        """Verify a standalone Lean 4 proof snippet via AXIOM (sorry/custom axioms rejected)."""
        allowed = CONSTRUCTIVE_AXIOMS if constructive else STANDARD_AXIOMS
        bridge = LeanBridge(lean_bin=lean_bin, allowed_axioms=allowed)
        return bridge.verify_source(source, theorems=theorems).to_dict()

    def lean_emit_obligation(
        self,
        name: str,
        statement: str,
        *,
        namespace: str = "MeridianObligations",
        imports: list[str] | None = None,
        context_comment: str = "",
    ) -> str:
        """Emit a typed Lean 4 proof obligation skeleton for an unresolved claim."""
        return emit_obligation(
            name,
            statement,
            namespace=namespace,
            imports=imports,
            context_comment=context_comment,
        )

    def lean_auto_prove(
        self,
        name: str,
        statement: str,
        *,
        imports: list[str] | None = None,
        open_namespaces: list[str] | None = None,
        hint_tactics: list[str] | None = None,
        max_attempts: int = 16,
        constructive: bool = False,
        lean_bin: str | Path | None = None,
    ) -> dict[str, Any]:
        """Run the autonomous AXIOM <-> STRATA <-> LemmaMemory Lean 4 proof-search loop."""
        lean_root = self._resolve_lean_root() if self.spec.lean_library is not None else None
        prover = AxiomProver(
            lean_root=lean_root,
            lean_bin=lean_bin,
            constructive=constructive,
        )
        ob = ProofObligation(
            name=name,
            statement=statement,
            imports=tuple(imports or ()),
            open_namespaces=tuple(open_namespaces or ()),
            hint_tactics=tuple(hint_tactics or ()),
        )
        return prover.prove(ob, max_attempts=max_attempts).to_dict()

    def lean_tree_prove(
        self,
        name: str,
        statement: str,
        *,
        mode: str = "mcts",
        imports: list[str] | None = None,
        open_namespaces: list[str] | None = None,
        hint_tactics: list[str] | None = None,
        max_expansions: int = 24,
        max_depth: int = 8,
        branch_factor: int = 8,
        constructive: bool = False,
        use_nexus_llm: bool = False,
        model: str = "qwen3-vl:2b-instruct",
        base_url: str = "http://127.0.0.1:11434/v1",
        backend: str = "local",
        key_env: str | None = None,
        lean_bin: str | Path | None = None,
    ) -> dict[str, Any]:
        """Run multi-step Best-First or MCTS (PUCT) Lean 4 tree search over STRATA branches."""
        lean_root = self._resolve_lean_root() if self.spec.lean_library is not None else None
        prover = TreeSearchProver(
            lean_root=lean_root,
            lean_bin=lean_bin,
            constructive=constructive,
        )
        policy = None
        telemetry = None
        if use_nexus_llm:
            policy, telemetry = make_nexus_step_policy(
                model=model,
                base_url=base_url,
                backend=backend,
                key_env=key_env,
            )
        ob = ProofObligation(
            name=name,
            statement=statement,
            imports=tuple(imports or ()),
            open_namespaces=tuple(open_namespaces or ()),
            hint_tactics=tuple(hint_tactics or ()),
        )
        return prover.prove(
            ob,
            mode=mode,
            max_expansions=max_expansions,
            max_depth=max_depth,
            branch_factor=branch_factor,
            policy=policy,
            neural_telemetry=telemetry,
        ).to_dict()

    # --- PRISM ---
    def causal_counterfactual(self, *, evidence: dict[str, bool], do: dict[str, bool], query: Any) -> dict[str, Any]:
        if self.spec.causal_model is None:
            raise ValueError("this world has no causal model")
        return self.spec.causal_model.counterfactual(evidence=evidence, do=do, query=query).to_dict()

    def causal_control(self, *, goal: Any, evidence: dict[str, bool] | None = None) -> dict[str, Any]:
        if self.spec.causal_model is None:
            raise ValueError("this world has no causal model")
        if not self.spec.levers:
            raise ValueError("this world declares no causal levers")
        return self.spec.causal_model.minimal_control(goal, self.spec.levers, evidence=evidence).to_dict()

    def causal_actual_cause(self, *, evidence: dict[str, bool], cause_var: str, outcome: Any) -> dict[str, Any]:
        if self.spec.causal_model is None:
            raise ValueError("this world has no causal model")
        return self.spec.causal_model.actual_cause(evidence=evidence, cause_var=cause_var, outcome=outcome)

    # --- VIGIL ---
    def epistemic_world(self, *, branch: str = "main", revision: int | None = None) -> EpistemicWorld:
        if self.spec.agent_observations is None:
            raise ValueError("this world declares no multi-agent observations")
        rev = self.head(branch) if revision is None else revision
        snap, _ = self.effective_snapshot(rev)
        return EpistemicWorld(snap, self.spec.agent_observations)

    def epistemic_ask(self, formula: Any, *, branch: str = "main", revision: int | None = None) -> dict[str, Any]:
        return self.epistemic_world(branch=branch, revision=revision).ask(formula)

    def epistemic_privacy(
        self,
        *,
        message: Any,
        secret: Any,
        adversary: str,
        recipient: str | None = None,
        branch: str = "main",
        revision: int | None = None,
    ) -> dict[str, Any]:
        return self.epistemic_world(branch=branch, revision=revision).check_disclosure(
            message=message, secret=secret, adversary=adversary, recipient=recipient
        )

    # --- EPOCH + QUOTIENT ---
    def temporal_verify(self, *, safe: Any = None, goal: Any = None) -> dict[str, Any]:
        if self.spec.temporal_system is None:
            raise ValueError("this world has no temporal transition system")
        s_expr = self.spec.temporal_safe if safe is None else safe
        g_expr = self.spec.temporal_goal if goal is None else goal
        ts = self.spec.temporal_system
        bq = minimize_bisimulation(ts, {"safe": s_expr, "goal": g_expr})
        return {
            "invariant_AG_safe": ts.check_invariant(s_expr),
            "shortest_safe_plan_EF_goal": ts.shortest_plan(g_expr, safe=s_expr),
            "inevitability_AF_goal": ts.check_inevitability(g_expr),
            "trap_free_controller": ts.synthesize_safe_controller(s_expr),
            "bisimulation_quotient": bq.to_dict(),
        }

    # --- CONCORD ---
    def concord_aggregate(
        self,
        *,
        judges=None,
        voters=None,
        branch: str = "main",
        revision: int | None = None,
    ) -> dict[str, Any]:
        rev = self.head(branch) if revision is None else revision
        snap, _ = self.effective_snapshot(rev)
        out: dict[str, Any] = {}
        js = read_judges(judges) if judges is not None else self.spec.council_judges
        vs = read_voters(voters) if voters is not None else self.spec.council_voters
        if js:
            j_rep, _ = aggregate_judgments(snap, js)
            out["judgment_aggregation"] = j_rep.to_dict()
        if vs:
            r_rep = aggregate_rankings(vs)
            out["rank_aggregation"] = r_rep.to_dict()
            if len(vs[0].ranking) <= 6:
                out["manipulation_audit"] = check_manipulable(vs)
        return out

    # --- QUOTIENT ---
    def quotient_summary(
        self,
        *,
        query: Any = None,
        branch: str = "main",
        revision: int | None = None,
    ) -> dict[str, Any]:
        rev = self.head(branch) if revision is None else revision
        snap, _ = self.effective_snapshot(rev)
        out: dict[str, Any] = {
            "redundant": find_redundant_atoms(snap),
            "swap_symmetries": [list(p) for p in find_swap_symmetries(snap)],
        }
        if query is not None:
            out["query_irrelevance"] = find_irrelevant_for_query(snap, query)
        if self.spec.temporal_system is not None:
            bq = minimize_bisimulation(
                self.spec.temporal_system,
                {"safe": self.spec.temporal_safe, "goal": self.spec.temporal_goal},
            )
            out["bisimulation"] = bq.to_dict()
        return out
