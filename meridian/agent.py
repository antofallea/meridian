"""MeridianAI — The Final Merged World-First AI Orchestrator.

Enforces all 12 Truth Invariants before any claim is stated, any action is taken,
any message is disclosed, or any LLM response is emitted:
  - Anti-Hallucination Gate (`verify_claim`): RIFT + KEEL + UMBRA
  - Universal Safety & Trap-Free Gate (`vet_action`): FULCRUM + EPOCH
  - Epistemic Privacy Gate (`vet_disclosure`): VIGIL
  - Collective Paradox-Free Synthesis (`concord`): CONCORD
  - Certified Action / Sense-Then-Act Verdict (`verdict`): ALL 11 EXACT ENGINES
  - Optional Grounded Soft Rendering (`respond_async`): ChronoWeave + NEXUS AI
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

from .bridges import chronoweave_corroborate_weights, nexus_constrained_preflight
from .kernel import WorldKernel, WorldSpec, load_world


@dataclass(frozen=True)
class Verdict:
    """Machine-verifiable and human-readable certified verdict from MeridianAI."""

    mode: str  # "SENSE_FIRST" | "ACT_SAFELY" | "UNSAFE_HALT" | "CONFLICT_HARD"
    summary: str
    recommended_probe: str | None
    recommended_action: str | None
    voi: int | str | None
    repaired_conflicts: list[str]
    blocked_unsafe_actions: list[str]
    temporal_trap_count: int
    causal_guaranteed_control: dict[str, Any] | None
    certificate: dict[str, Any]

    def to_dict(self) -> dict[str, Any]:
        return {
            "mode": self.mode,
            "summary": self.summary,
            "recommended_probe": self.recommended_probe,
            "recommended_action": self.recommended_action,
            "voi": self.voi,
            "repaired_conflicts": self.repaired_conflicts,
            "blocked_unsafe_actions": self.blocked_unsafe_actions,
            "temporal_trap_count": self.temporal_trap_count,
            "causal_guaranteed_control": self.causal_guaranteed_control,
            "certificate": self.certificate,
        }


class MeridianAI:
    """World-First AI Agent grounded in the 11-engine MERIDIAN exact kernel."""

    def __init__(self, world: WorldSpec | dict[str, Any] | str, db_path: str = ":memory:"):
        self.spec = world if isinstance(world, WorldSpec) else load_world(world)
        self.kernel = WorldKernel(self.spec, db_path=db_path)

    def __enter__(self) -> MeridianAI:
        return self

    def __exit__(self, *exc):
        self.close()

    def close(self) -> None:
        self.kernel.close()

    def ingest_observation(
        self, probe: str, answer: bool, *, source: str, branch: str = "main"
    ) -> int:
        return self.kernel.observe(probe, answer, source=source, branch=branch)

    def ingest_corroborated_evidence(
        self, evidence_items: list[dict[str, Any]], *, query: str, now: float | None = None
    ) -> dict[str, Any]:
        """Use live ChronoWeave corroboration to calibrate KEEL retraction weights."""
        cw = chronoweave_corroborate_weights(evidence_items, query=query, now=now)
        self.kernel.set_source_weights(cw["keel_weights"])
        return cw

    def verify_claim(
        self, expr: Any, *, branch: str = "main", revision: int | None = None
    ) -> dict[str, Any]:
        """Anti-Hallucination Gate: classify a proposed Boolean claim against exact worlds.

        Never allows an ambiguous (`split`) proposition to be asserted as fact!
        """
        rev = self.kernel.head(branch) if revision is None else revision
        bb = self.kernel.belief_base(rev)
        snap, repair_diag = self.kernel.effective_snapshot(rev)
        in_conflict = repair_diag["status"] == "repaired"

        if repair_diag["status"] == "inconsistent_hard":
            return {
                "verdict": "HARD_AXIOM_CONFLICT",
                "assertable": False,
                "hard_core": repair_diag["hard_core"],
            }

        ans = bb.ask_cautious(expr, explain=True) if in_conflict else snap.ask(expr, explain=True)
        status = ans["status"]
        if status == "true":
            verdict = "CAUTIOUSLY_TRUE_UNDER_REPAIR" if in_conflict else "CERTIFIED_TRUE"
            assertable = True
        elif status == "false":
            verdict = "CAUTIOUSLY_FALSE_UNDER_REPAIR" if in_conflict else "CERTIFIED_FALSE"
            assertable = True
        else:
            verdict = "AMBIGUOUS_SPLIT"
            assertable = False

        out: dict[str, Any] = {
            "verdict": verdict,
            "assertable": assertable,
            "epistemic_status": repair_diag["status"],
            "answer": ans,
        }
        if self.spec.credal_intervals is not None:
            from umbra import CredalModel

            out["credal_bounds"] = CredalModel(snap, self.spec.credal_intervals).bounds(expr).to_dict()
        return out

    def verify_lean_proof(
        self,
        source: str,
        *,
        theorems: list[str] | None = None,
        constructive: bool = False,
        lean_bin: str | None = None,
    ) -> dict[str, Any]:
        """Infinite-Domain Kernel Gate (AXIOM / Invariant #13):
        Never certifies an infinite-domain theorem unless the Lean 4 kernel accepts it
        with zero `sorry` and allowed axioms only.
        """
        rep = self.kernel.lean_verify_source(
            source, theorems=theorems, constructive=constructive, lean_bin=lean_bin
        )
        return {
            "verdict": "LEAN4_KERNEL_CERTIFIED" if rep["verified"] else f"LEAN4_REJECTED_{rep['status'].upper()}",
            "certified": bool(rep["verified"]),
            **rep,
        }

    def audit_lean_library(
        self,
        *,
        constructive: bool = False,
        inject_observations: bool = True,
        branch: str = "main",
        lean_bin: str | None = None,
    ) -> dict[str, Any]:
        """Verify all Lean 4 modules bound to this world and unify with finite engines."""
        return self.kernel.audit_lean_library(
            lean_bin=lean_bin,
            constructive=constructive,
            inject_observations=inject_observations,
            branch=branch,
        )

    def emit_lean_obligation(
        self,
        name: str,
        statement: str,
        *,
        namespace: str = "MeridianObligations",
        imports: list[str] | None = None,
        context_comment: str = "",
    ) -> str:
        """Emit a typed Lean 4 proof obligation skeleton for an unresolved claim."""
        return self.kernel.lean_emit_obligation(
            name,
            statement,
            namespace=namespace,
            imports=imports,
            context_comment=context_comment,
        )

    def auto_prove_lean(
        self,
        name: str,
        statement: str,
        *,
        imports: list[str] | None = None,
        open_namespaces: list[str] | None = None,
        hint_tactics: list[str] | None = None,
        max_attempts: int = 16,
        constructive: bool = False,
        lean_bin: str | None = None,
    ) -> dict[str, Any]:
        """Run the autonomous zero-hallucination AXIOM Lean 4 proof-search loop."""
        res = self.kernel.lean_auto_prove(
            name,
            statement,
            imports=imports,
            open_namespaces=open_namespaces,
            hint_tactics=hint_tactics,
            max_attempts=max_attempts,
            constructive=constructive,
            lean_bin=lean_bin,
        )
        return {
            "verdict": "LEAN4_AUTONOMOUSLY_PROVED" if res["proved"] else "OPEN_UNPROVEN",
            **res,
        }

    def tree_prove_lean(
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
        lean_bin: str | None = None,
    ) -> dict[str, Any]:
        """Run multi-step Best-First or MCTS (PUCT) Lean 4 tree search with zero hallucination."""
        res = self.kernel.lean_tree_prove(
            name,
            statement,
            mode=mode,
            imports=imports,
            open_namespaces=open_namespaces,
            hint_tactics=hint_tactics,
            max_expansions=max_expansions,
            max_depth=max_depth,
            branch_factor=branch_factor,
            constructive=constructive,
            use_nexus_llm=use_nexus_llm,
            model=model,
            base_url=base_url,
            backend=backend,
            key_env=key_env,
            lean_bin=lean_bin,
        )
        return {
            "verdict": f"LEAN4_TREE_PROVED_{mode.upper()}" if res["proved"] else "OPEN_UNPROVEN",
            **res,
        }

    def vet_action(
        self, action_name: str, *, branch: str = "main", revision: int | None = None
    ) -> dict[str, Any]:
        """Universal Safety Gate: check whether `action_name` is 100% safe across ALL
        surviving worlds (FULCRUM) and non-dominated on the Pareto frontier.
        """
        rev = self.kernel.head(branch) if revision is None else revision
        snap, _ = self.kernel.effective_snapshot(rev)
        by_name = {a.name: a for a in self.spec.actions}
        if action_name not in by_name:
            raise ValueError(f"unknown action: {action_name!r}")

        from fulcrum import evaluate_action, pareto

        ev = evaluate_action(snap, by_name[action_name])
        pr = pareto(snap, self.spec.actions)
        dominated_entry = next((d for d in pr.dominated if d["action"] == action_name), None)

        return {
            "action": action_name,
            "permitted": ev.safe,
            "on_pareto_frontier": action_name in pr.frontier,
            "min_payoff": ev.min_payoff,
            "max_payoff": ev.max_payoff,
            "unsafe_counterexample": ev.unsafe_witness,
            "dominated_by": None if dominated_entry is None else dominated_entry["dominated_by"],
        }

    def vet_disclosure(
        self,
        *,
        message: Any,
        secret: Any,
        adversary: str,
        recipient: str | None = None,
        branch: str = "main",
        revision: int | None = None,
    ) -> dict[str, Any]:
        """Epistemic Privacy Gate (VIGIL): block any public message that leaks `secret`."""
        res = self.kernel.epistemic_privacy(
            message=message,
            secret=secret,
            adversary=adversary,
            recipient=recipient,
            branch=branch,
            revision=revision,
        )
        return {
            "permitted": bool(res.get("privacy_preserved", False)),
            **res,
        }

    def verdict(
        self,
        *,
        branch: str = "main",
        revision: int | None = None,
        criterion: str = "minimax_regret",
        budget: int | None = None,
        causal_goal: Any = None,
        causal_evidence: dict[str, bool] | None = None,
    ) -> Verdict:
        """Execute the full 11-engine World-First decision cycle and return a Verdict."""
        cert = self.kernel.certify(
            branch=branch, revision=revision, criterion=criterion, budget=budget
        )

        if cert["epistemic_status"] == "inconsistent_hard":
            return Verdict(
                mode="CONFLICT_HARD",
                summary="Hard world axioms are contradictory; refusing to speculate.",
                recommended_probe=None,
                recommended_action=None,
                voi=None,
                repaired_conflicts=list(cert["repair"]["hard_core"]),
                blocked_unsafe_actions=[],
                temporal_trap_count=0,
                causal_guaranteed_control=None,
                certificate=cert,
            )

        repaired = (
            list(cert["repair"]["optimal_repairs"][0]["retracted"])
            if cert["epistemic_status"] == "repaired" and cert["repair"]["optimal_repairs"]
            else []
        )

        blocked_unsafe = (
            list(cert["decisions"]["pareto"]["unsafe"]) if "decisions" in cert else []
        )
        trap_count = (
            int(cert["temporal"]["trap_free_controller"]["reachable_trap_states_count"])
            if "temporal" in cert
            else 0
        )

        causal_ctrl = None
        if causal_goal is not None and self.spec.causal_model is not None and self.spec.levers:
            causal_ctrl = self.kernel.causal_control(goal=causal_goal, evidence=causal_evidence)

        if "decisions" not in cert:
            return Verdict(
                mode="ACT_SAFELY",
                summary=f"Certified {cert['consistent_worlds']} consistent worlds (no actions declared).",
                recommended_probe=None,
                recommended_action=None,
                voi=0,
                repaired_conflicts=repaired,
                blocked_unsafe_actions=[],
                temporal_trap_count=trap_count,
                causal_guaranteed_control=causal_ctrl,
                certificate=cert,
            )

        pol = cert["decisions"]["active_policy"]
        if pol["status"] == "sense":
            mode = "SENSE_FIRST"
            rec_probe = pol["probe"]
            rec_action = None
            voi = pol["voi"]
            summary = (
                f"Measure '{rec_probe}' before acting (cost={pol['probe_cost']}, VoI={voi}, "
                f"criterion={criterion}). Blocked unsafe actions: {blocked_unsafe}."
            )
        elif pol["status"] == "act":
            mode = "ACT_SAFELY"
            rec_probe = None
            rec_action = pol["action"]
            voi = 0
            summary = (
                f"Execute safe optimal action '{rec_action}' immediately "
                f"(value={pol['value']}, VoI=0). Blocked unsafe actions: {blocked_unsafe}."
            )
        else:
            mode = "UNSAFE_HALT"
            rec_probe = None
            rec_action = None
            voi = None
            summary = (
                f"HALT: no provably safe action or safe probing policy within budget "
                f"{cert['budget']['remaining']}."
            )

        if repaired:
            summary = f"[KEEL repaired {repaired}] " + summary
        if trap_count:
            summary += f" [EPOCH blocked {trap_count} reachable temporal trap states.]"

        return Verdict(
            mode=mode,
            summary=summary,
            recommended_probe=rec_probe,
            recommended_action=rec_action,
            voi=voi,
            repaired_conflicts=repaired,
            blocked_unsafe_actions=blocked_unsafe,
            temporal_trap_count=trap_count,
            causal_guaranteed_control=causal_ctrl,
            certificate=cert,
        )

    async def respond_async(
        self,
        *,
        criterion: str = "minimax_regret",
        budget: int | None = None,
        evidence_texts: list[str] | None = None,
        nexus_budget_usd: float = 0.01,
        execute_nexus_demo: bool = False,
    ) -> dict[str, Any]:
        """Produce a certified Verdict and optionally route a grounded explanation via NEXUS AI."""
        v = self.verdict(criterion=criterion, budget=budget)
        out = v.to_dict()
        if evidence_texts is not None:
            out["nexus"] = await nexus_constrained_preflight(
                v.certificate,
                evidence_texts,
                budget_usd=nexus_budget_usd,
                local_only=True,
                execute_demo=execute_nexus_demo,
            )
        return out
