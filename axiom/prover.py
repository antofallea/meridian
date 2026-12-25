"""Autonomous Formal Proof-Search Loop: NEXUS AI / Symbolic Prover <-> AXIOM (Lean 4) <-> STRATA <-> ChronoWeave.

Enforces zero-hallucination infinite-domain proof discovery:
  1. Maintains a STRATA append-only ledger branching every proof attempt and
     retracting failed branches cleanly.
  2. Maintains a verified LemmaMemory (backed by ChronoWeave when installed,
     with deterministic stdlib token retrieval fallback) storing ONLY Lean 4
     kernel-certified lemmas.
  3. Iteratively generates Lean 4 proof candidates (via built-in symbolic/error-guided
     tactic synthesizer, custom proposer callable, or optional NEXUS AI LLM route),
     compiles against prebuilt `.olean` libraries, and audits `#print axioms`.
  4. Strictly rejects `sorryAx`, `Lean.trustCompiler`, or unauthorized axioms —
     never hallucinates a proof when an obligation is open or unprovable.
"""

from __future__ import annotations

import asyncio
import hashlib
import re
import tempfile
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Callable

from strata import Ledger

from .bridge import (
    CONSTRUCTIVE_AXIOMS,
    STANDARD_AXIOMS,
    LeanBridge,
    LeanVerificationReport,
    discover_imports,
)

_TOKEN_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")


@dataclass(frozen=True)
class ProofObligation:
    """A typed Lean 4 mathematical theorem goal to prove autonomously."""

    name: str
    statement: str
    namespace: str = "MeridianProved"
    imports: tuple[str, ...] = ()
    open_namespaces: tuple[str, ...] = ()
    context: str = ""
    hint_tactics: tuple[str, ...] = ()

    @property
    def full_name(self) -> str:
        return f"{self.namespace}.{self.name}" if self.namespace else self.name


@dataclass(frozen=True)
class ProofAttempt:
    """Audit record of one proof-search branch tested by the Lean 4 kernel."""

    step: int
    branch: str
    strategy: str
    tactic_body: str
    status: str  # "verified" | "failed" | "rejected_axioms" | "lean_unavailable"
    diagnostics: tuple[str, ...]
    axioms: tuple[str, ...]
    elapsed_ms: int

    def to_dict(self) -> dict[str, Any]:
        return {
            "step": self.step,
            "branch": self.branch,
            "strategy": self.strategy,
            "tactic_body": self.tactic_body,
            "status": self.status,
            "diagnostics": list(self.diagnostics),
            "axioms": list(self.axioms),
            "elapsed_ms": self.elapsed_ms,
        }


@dataclass(frozen=True)
class ProverResult:
    """Machine-verifiable outcome of an autonomous formal proof-search run."""

    obligation_name: str
    statement: str
    status: str  # "proved" | "unproven" | "lean_unavailable"
    proved: bool
    proof_source: str | None
    tactic_body: str | None
    axioms: tuple[str, ...]
    attempts: tuple[ProofAttempt, ...]
    rejected_cheats: int
    strata_branches: dict[str, int]
    lemmas_retrieved: tuple[str, ...]

    def to_dict(self) -> dict[str, Any]:
        return {
            "obligation_name": self.obligation_name,
            "statement": self.statement,
            "status": self.status,
            "proved": self.proved,
            "tactic_body": self.tactic_body,
            "axioms": list(self.axioms),
            "attempt_count": len(self.attempts),
            "rejected_cheats": self.rejected_cheats,
            "lemmas_retrieved": list(self.lemmas_retrieved),
            "strata_branches": self.strata_branches,
            "attempts": [a.to_dict() for a in self.attempts],
            "proof_source": self.proof_source,
        }


class LemmaMemory:
    """Verified lemma store backed by ChronoWeave (if installed) or deterministic lexical retrieval."""

    def __init__(self, *, dimension: int = 256):
        self.dimension = dimension
        self._entries: dict[str, dict[str, Any]] = {}
        self._cw_index: Any = None
        self._cw_embed: Any = None
        try:
            from chronoweave import ChronoWeave, hash_text_embedding

            self._cw_index = ChronoWeave(dimension=dimension, backend="flat")
            self._cw_embed = hash_text_embedding
        except ImportError:
            pass

    @property
    def backend(self) -> str:
        return "chronoweave" if self._cw_index is not None else "stdlib_lexical"

    def record_verified(
        self,
        name: str,
        statement: str,
        *,
        axioms: tuple[str, ...] = (),
        source: str = "",
        timestamp: float = 1.0,
    ) -> None:
        """Store a Lean 4 kernel-verified lemma for downstream retrieval."""
        text = f"{name} : {statement}"
        self._entries[name] = {
            "name": name,
            "statement": statement,
            "axioms": list(axioms),
            "source": source,
            "tokens": frozenset(_TOKEN_RE.findall(text.lower())),
        }
        if self._cw_index is not None and self._cw_embed is not None:
            vec = self._cw_embed(text, self.dimension)
            self._cw_index.upsert(
                name,
                vec,
                timestamp=float(timestamp),
                payload={"name": name, "statement": statement},
                support=1.0,
                contradiction=0.0,
                source_id="lean4_kernel",
                source_group="lean4_kernel",
                source_weight=10.0,
            )

    def retrieve(self, query_statement: str, *, k: int = 4) -> list[dict[str, Any]]:
        if not self._entries:
            return []
        if self._cw_index is not None and self._cw_embed is not None:
            hits = self._cw_index.query(
                self._cw_embed(query_statement, self.dimension),
                k=min(k, len(self._entries)),
            )
            return [
                {
                    "name": h.key,
                    "statement": self._entries[h.key]["statement"],
                    "score": round(float(h.score), 6),
                }
                for h in hits
                if h.key in self._entries
            ]
        q_tokens = frozenset(_TOKEN_RE.findall(query_statement.lower()))
        scored = []
        for name, entry in self._entries.items():
            overlap = len(q_tokens & entry["tokens"])
            scored.append((overlap, name, entry["statement"]))
        scored.sort(key=lambda t: (-t[0], t[1]))
        return [
            {"name": name, "statement": stmt, "score": float(ov)}
            for ov, name, stmt in scored[:k]
        ]

    def all_verified_names(self) -> list[str]:
        return list(self._entries.keys())


def _render_candidate_file(
    obligation: ProofObligation,
    tactic_body: str,
    *,
    extra_lemmas_source: str = "",
) -> str:
    """Assemble a complete Lean 4 source file for one candidate proof attempt."""
    lines: list[str] = []
    for imp in obligation.imports:
        lines.append(f"import {imp}")
    if obligation.imports:
        lines.append("")
    if obligation.namespace:
        lines.append(f"namespace {obligation.namespace}")
        lines.append("")
    for op in obligation.open_namespaces:
        lines.append(f"open {op}")
    if obligation.open_namespaces:
        lines.append("")
    if extra_lemmas_source.strip():
        lines.append(extra_lemmas_source.strip())
        lines.append("")
    if obligation.context.strip():
        lines.append(obligation.context.strip())
        lines.append("")

    body_lines = [ln for ln in tactic_body.strip().splitlines()]
    indented = "\n".join(f"  {ln}" for ln in body_lines) if body_lines else "  rfl"
    lines.append(f"theorem {obligation.name} : {obligation.statement} := by")
    lines.append(indented)
    lines.append("")
    if obligation.namespace:
        lines.append(f"end {obligation.namespace}")
    return "\n".join(lines) + "\n"


def _symbolic_candidates(
    obligation: ProofObligation,
    retrieved_lemmas: list[dict[str, Any]],
) -> list[tuple[str, str]]:
    """Deterministic symbolic tactic bank ordered from cheapest to richest."""
    cands: list[tuple[str, str]] = []
    seen: set[str] = set()

    def add(label: str, body: str) -> None:
        norm = body.strip()
        if norm and norm not in seen:
            seen.add(norm)
            cands.append((label, norm))

    for i, hint in enumerate(obligation.hint_tactics):
        add(f"hint_{i + 1}", hint)

    # 1. Direct kernel closers
    add("rfl", "rfl")
    add("decide", "decide")
    add("omega", "omega")
    add("simp", "simp")
    add("intros_rfl", "intros; rfl")
    add("intros_assumption", "intros; assumption")
    add("intros_omega", "intros; omega")
    add("intros_simp_all", "intros; simp_all")
    add("intros_decide", "intros; decide")

    # 2. Retrieved verified lemma application
    for lem in retrieved_lemmas:
        lname = lem["name"]
        short = lname.split(".")[-1]
        for ref in (short, lname):
            add(f"lemma_exact_{short}", f"exact {ref}")
            add(f"lemma_simpa_{short}", f"intros; simpa using {ref}")
            add(f"lemma_apply_{short}", f"intros; apply {ref} <;> assumption")
            add(f"lemma_simp_{short}", f"intros; simp [{ref}]")
            add(f"lemma_intro_apply_{short}", f"intro h; exact {ref} h")
            add(f"lemma_two_intro_apply_{short}", f"intro a b; exact {ref} a b")

    # 3. Propositional / structural combinators
    add("and_swap", "intro h; exact ⟨h.2, h.1⟩")
    add("iff_refl", "constructor <;> (intro h; exact h)")
    add("double_neg_intro", "intro h hn; exact hn h")
    add("contrapositive", "intro hab hnb ha; exact hnb (hab ha)")
    add("or_comm_intro", "intro h; rcases h with h1 | h2; exact Or.inr h1; exact Or.inl h2")

    # 4. Inductive strategies for Nat / List goals
    stmt = obligation.statement
    if "Nat" in stmt or "ℕ" in stmt:
        add(
            "nat_induction_simp",
            "intro n; induction n with\n| zero => simp\n| succ k ih => simp_all",
        )
        add(
            "nat_induction_omega",
            "intro n; induction n with\n| zero => simp\n| succ k ih => simp_all; omega",
        )
    if "List" in stmt:
        add(
            "list_induction_simp",
            "intro xs; induction xs with\n| nil => simp\n| cons x tl ih => simp_all",
        )

    return cands


ProposerFn = Callable[
    [ProofObligation, list[ProofAttempt], list[dict[str, Any]]],
    tuple[str, str] | None,
]


async def nexus_propose_tactic_async(
    obligation: ProofObligation,
    prior_attempts: list[ProofAttempt],
    retrieved_lemmas: list[dict[str, Any]],
    *,
    budget_usd: float = 0.01,
    local_only: bool = True,
) -> dict[str, Any]:
    """Optional live NEXUS AI budget-aware preflight + tactic proposal hook.

    Strictly respects NEXUS AI budget ceilings; any proposed tactic MUST still pass
    the AXIOM Lean 4 kernel + `#print axioms` audit before acceptance.
    """
    from nexus_ai.engine import Engine
    from nexus_ai.schema import Chat, Policy

    err_summary = [
        f"Attempt {a.step} ({a.strategy}) -> {a.status}: {'; '.join(a.diagnostics[:2])}"
        for a in prior_attempts[-3:]
    ]
    lemma_ctx = [f"Verified lemma `{l['name']}` : {l['statement']}" for l in retrieved_lemmas]
    prompt = (
        f"Provide ONLY a valid Lean 4 tactic proof body (NO sorry, NO custom axioms) for:\n"
        f"theorem {obligation.name} : {obligation.statement} := by\n"
        f"Prior Lean 4 diagnostics: {err_summary}"
    )
    req = Chat.model_validate(
        {
            "messages": [{"role": "user", "content": prompt}],
            "nexus": {
                "local_only": local_only,
                "quality": 0.75,
                "budget_usd": budget_usd,
                "context": lemma_ctx,
            },
        }
    )
    engine = Engine(Policy.load())
    try:
        planned = engine.plan(req).info
        return {"preflight": planned, "prompt": prompt}
    finally:
        await engine.client.aclose()


_FENCE_RE = re.compile(r"```(?:lean4?|lean)?\s*\n(.*?)```", re.DOTALL | re.IGNORECASE)
_BY_SPLIT_RE = re.compile(r":=\s*by\b(.*)", re.DOTALL)


def extract_lean_tactics(raw_text: str) -> str:
    """Extract a clean Lean 4 tactic proof body from an LLM completion."""
    text = raw_text.strip()
    # Strip <think>...</think> reasoning blocks if emitted by reasoning models (e.g., Qwen3)
    text = re.sub(r"<think>.*?</think>", "", text, flags=re.DOTALL).strip()
    m_fence = _FENCE_RE.search(text)
    if m_fence:
        text = m_fence.group(1).strip()
    m_by = _BY_SPLIT_RE.search(text)
    if m_by:
        text = m_by.group(1).strip()
    # Remove any leading `by` token if the LLM started with `by\n  omega`
    if text.startswith("by\n") or text.startswith("by "):
        text = text[2:].strip()
    lines = [ln.rstrip() for ln in text.splitlines() if ln.strip() and not ln.strip().startswith("--")]
    return "\n".join(lines).strip()


def make_nexus_llm_proposer(
    *,
    model: str = "qwen3-vl:2b-instruct",
    base_url: str = "http://127.0.0.1:11434/v1",
    budget_usd: float = 0.01,
    max_llm_calls: int = 3,
    temperature: float = 0.1,
    timeout_s: float = 45.0,
) -> tuple[ProposerFn, list[dict[str, Any]]]:
    """Build a live NEXUS AI -> local Ollama LLM tactic proposer for `AxiomProver`.

    Every call is preflight-checked and executed through `nexus_ai.engine.Engine`
    with strict budget enforcement. Every proposed tactic MUST still pass the
    AXIOM Lean 4 kernel + `#print axioms` gate before acceptance.
    Returns `(proposer_fn, telemetry_log)`.
    """
    telemetry: list[dict[str, Any]] = []

    def proposer(
        obligation: ProofObligation,
        attempts: list[ProofAttempt],
        retrieved_lemmas: list[dict[str, Any]],
    ) -> tuple[str, str] | None:
        if len(telemetry) >= max_llm_calls:
            return None
        try:
            from nexus_ai.engine import Engine
            from nexus_ai.schema import Chat, Policy, Route
        except ImportError:
            telemetry.append({"status": "nexus_not_installed"})
            return None

        err_lines = [
            f"- Attempt {a.step} (`{a.tactic_body}`) failed with {a.status}: {'; '.join(a.diagnostics[:2])}"
            for a in attempts[-3:]
        ]
        lemma_ctx = [f"Verified lemma `{l['name']}` : {l['statement']}" for l in retrieved_lemmas]
        prompt = (
            "You are a Lean 4 theorem prover. Output ONLY the Lean 4 tactic lines that go AFTER `:= by` "
            "(no explanations, no markdown, NO `sorry`, NO custom axioms).\n"
            f"Theorem: theorem {obligation.name} : {obligation.statement} := by\n"
        )
        if err_lines:
            prompt += "Prior Lean 4 compiler errors to fix:\n" + "\n".join(err_lines) + "\n"

        import json
        import httpx

        safe_model = re.sub(r"[^a-zA-Z0-9._/-]", "-", model)[:96]
        policy = Policy(
            timeout_s=timeout_s,
            routes=[
                Route(
                    name="ollama_local_lean",
                    backend="local",
                    url=base_url,
                    model=safe_model,
                    window=8192,
                    input_per_m=0.0,
                    output_per_m=0.0,
                    latency_ms=800,
                    quality={"general": 0.85, "code": 0.85, "math": 0.85, "lookup": 0.85},
                )
            ],
        )
        req = Chat.model_validate(
            {
                "model": "ollama_local_lean",
                "max_tokens": 128,
                "temperature": temperature,
                "messages": [{"role": "user", "content": prompt}],
                "nexus": {
                    "local_only": True,
                    "budget_usd": budget_usd,
                    "quality": 0.5,
                    "context": lemma_ctx,
                },
            }
        )

        class _OllamaTagTransport(httpx.AsyncBaseTransport):
            """Rewrites NEXUS-safe model slug back to exact Ollama tag (e.g. `qwen3-vl:2b-instruct`)."""

            def __init__(self, target_model: str):
                self._inner = httpx.AsyncHTTPTransport()
                self._target_model = target_model

            async def handle_async_request(self, request: httpx.Request) -> httpx.Response:
                if request.content:
                    payload = json.loads(request.content.decode("utf-8"))
                    if payload.get("model") == safe_model:
                        payload["model"] = self._target_model
                        body = json.dumps(payload).encode("utf-8")
                        headers = dict(request.headers)
                        headers["content-length"] = str(len(body))
                        request = httpx.Request(
                            request.method,
                            request.url,
                            headers=headers,
                            content=body,
                            extensions=request.extensions,
                        )
                return await self._inner.handle_async_request(request)

            async def aclose(self) -> None:
                await self._inner.aclose()

        async def _call() -> dict[str, Any]:
            transport = _OllamaTagTransport(model) if safe_model != model else None
            engine = Engine(policy, transport=transport)
            try:
                return await engine.chat(req)
            finally:
                await engine.client.aclose()

        try:
            resp = asyncio.run(_call())
            raw = resp["choices"][0]["message"]["content"]
            tactic = extract_lean_tactics(raw)
            telemetry.append(
                {
                    "status": "ok",
                    "route": resp["nexus"]["route"],
                    "cost_usd": resp["nexus"]["cost_usd"],
                    "elapsed_ms": resp["nexus"]["elapsed_ms"],
                    "proposed_tactic": tactic,
                }
            )
            if tactic:
                return (f"nexus_llm_{len(telemetry)}", tactic)
            return None
        except Exception as exc:  # pragma: no cover - graceful offline fallback
            telemetry.append({"status": "backend_unavailable", "error": str(exc)})
            return None

    return proposer, telemetry


class AxiomProver:
    """Autonomous Lean 4 formal proof-search engine with STRATA branching & LemmaMemory."""

    def __init__(
        self,
        *,
        lean_root: str | Path | None = None,
        lean_bin: str | Path | None = None,
        constructive: bool = False,
        memory: LemmaMemory | None = None,
    ):
        self.lean_root = Path(lean_root).resolve() if lean_root is not None else None
        allowed = CONSTRUCTIVE_AXIOMS if constructive else STANDARD_AXIOMS
        self.bridge = LeanBridge(lean_bin=lean_bin, allowed_axioms=allowed)
        self.memory = memory if memory is not None else LemmaMemory()

    def _precompile_library(self, build_dir: Path) -> None:
        """Compile all `.lean` modules under `self.lean_root` into `build_dir` in import order."""
        if self.lean_root is None or not self.lean_root.exists():
            return
        all_files = sorted(self.lean_root.rglob("*.lean"))
        mod_to_path: dict[str, Path] = {}
        for fp in all_files:
            rel = fp.relative_to(self.lean_root).with_suffix("")
            mod_to_path[".".join(rel.parts)] = fp

        visited: set[Path] = set()
        order: list[Path] = []

        def dfs(fp: Path) -> None:
            if fp in visited:
                return
            visited.add(fp)
            src = fp.read_text("utf-8")
            for imp in discover_imports(src):
                if imp in mod_to_path:
                    dfs(mod_to_path[imp])
            order.append(fp)

        for fp in all_files:
            dfs(fp)

        for fp in order:
            rel = fp.relative_to(self.lean_root)
            olean = (build_dir / rel).with_suffix(".olean")
            olean.parent.mkdir(parents=True, exist_ok=True)
            self.bridge._run_lean(
                ["-R", str(self.lean_root), "-o", str(olean), str(fp)],
                lean_path=build_dir,
                cwd=self.lean_root,
            )

    def _prove_with_build_dir(
        self,
        obligation: ProofObligation,
        *,
        build_dir: Path | None,
        extra_lemmas_source: str,
        max_attempts: int,
        proposer: ProposerFn | None,
    ) -> ProverResult:
        retrieved = self.memory.retrieve(obligation.statement, k=6)
        retrieved_names = tuple(r["name"] for r in retrieved)

        if not self.bridge.available():
            return ProverResult(
                obligation_name=obligation.full_name,
                statement=obligation.statement,
                status="lean_unavailable",
                proved=False,
                proof_source=None,
                tactic_body=None,
                axioms=(),
                attempts=(),
                rejected_cheats=0,
                strata_branches={"main": 0},
                lemmas_retrieved=retrieved_names,
            )

        world_id = hashlib.sha256(
            f"{obligation.full_name}:{obligation.statement}".encode("utf-8")
        ).hexdigest()[:16]
        ledger = Ledger(":memory:", world_id)
        try:
            attempts: list[ProofAttempt] = []
            rejected_cheats = 0

            symbolic_queue = _symbolic_candidates(obligation, retrieved)
            sym_idx = 0

            for step in range(1, max_attempts + 1):
                candidate: tuple[str, str] | None = None
                if proposer is not None:
                    candidate = proposer(obligation, attempts, retrieved)
                if candidate is None:
                    if sym_idx >= len(symbolic_queue):
                        break
                    candidate = symbolic_queue[sym_idx]
                    sym_idx += 1

                strategy, tactic_body = candidate
                branch = f"attempt_{step}_{strategy[:24]}"
                ledger.fork(branch, ledger.head("main"))

                src = _render_candidate_file(
                    obligation, tactic_body, extra_lemmas_source=extra_lemmas_source
                )
                rep: LeanVerificationReport = self.bridge.verify_source(
                    src,
                    theorems=[obligation.full_name],
                    source_name=f"{obligation.name}_attempt_{step}.lean",
                    lean_path=build_dir,
                )

                thm_cert = rep.theorems[0] if rep.theorems else None
                diag_msgs = tuple(
                    f"L{d.line}:{d.severity}:{d.message}" for d in rep.diagnostics[:6]
                )
                used_axioms = thm_cert.axioms if thm_cert else ()

                if rep.status == "rejected_axioms":
                    rejected_cheats += 1

                # Record attempt on its isolated STRATA branch
                rev = ledger.observe(
                    "lean4_kernel_verified",
                    rep.verified,
                    source=f"axiom_prover:{strategy}",
                    expected=ledger.head(branch),
                    branch=branch,
                )

                att = ProofAttempt(
                    step=step,
                    branch=branch,
                    strategy=strategy,
                    tactic_body=tactic_body,
                    status=rep.status,
                    diagnostics=diag_msgs,
                    axioms=used_axioms,
                    elapsed_ms=rep.elapsed_ms,
                )
                attempts.append(att)

                if rep.verified:
                    # Promote verified proof onto main STRATA branch & record in LemmaMemory!
                    ledger.observe(
                        f"proved:{obligation.full_name}",
                        True,
                        source="lean4_kernel",
                        expected=ledger.head("main"),
                        branch="main",
                    )
                    self.memory.record_verified(
                        obligation.full_name,
                        obligation.statement,
                        axioms=used_axioms,
                        source=src,
                    )
                    return ProverResult(
                        obligation_name=obligation.full_name,
                        statement=obligation.statement,
                        status="proved",
                        proved=True,
                        proof_source=src,
                        tactic_body=tactic_body,
                        axioms=used_axioms,
                        attempts=tuple(attempts),
                        rejected_cheats=rejected_cheats,
                        strata_branches=ledger.branches(),
                        lemmas_retrieved=retrieved_names,
                    )
                else:
                    # Cleanly retract failed attempt on its branch
                    ledger.retract(
                        rev,
                        source="lean4_kernel_rejected",
                        expected=ledger.head(branch),
                        branch=branch,
                    )

            return ProverResult(
                obligation_name=obligation.full_name,
                statement=obligation.statement,
                status="unproven",
                proved=False,
                proof_source=None,
                tactic_body=None,
                axioms=(),
                attempts=tuple(attempts),
                rejected_cheats=rejected_cheats,
                strata_branches=ledger.branches(),
                lemmas_retrieved=retrieved_names,
            )
        finally:
            ledger.close()

    def prove(
        self,
        obligation: ProofObligation,
        *,
        max_attempts: int = 16,
        proposer: ProposerFn | None = None,
    ) -> ProverResult:
        """Attempt to autonomously discover and Lean 4 kernel-certify a proof for `obligation`."""
        if not self.bridge.available():
            return self._prove_with_build_dir(
                obligation,
                build_dir=None,
                extra_lemmas_source="",
                max_attempts=max_attempts,
                proposer=proposer,
            )

        with tempfile.TemporaryDirectory(prefix="meridian_prover_") as tmp:
            build_dir = Path(tmp)
            self._precompile_library(build_dir)
            return self._prove_with_build_dir(
                obligation,
                build_dir=build_dir,
                extra_lemmas_source="",
                max_attempts=max_attempts,
                proposer=proposer,
            )

    def prove_curriculum(
        self,
        obligations: list[ProofObligation],
        *,
        max_attempts_per_goal: int = 16,
        proposer: ProposerFn | None = None,
    ) -> dict[str, Any]:
        """Autonomously prove a curriculum of lemmas where each verified theorem feeds the next!"""
        results: list[ProverResult] = []
        accumulated_lemmas: list[str] = []
        accumulated_imports: list[str] = []

        with tempfile.TemporaryDirectory(prefix="meridian_curriculum_") as tmp:
            build_dir = Path(tmp)
            if self.bridge.available():
                self._precompile_library(build_dir)

            for ob in obligations:
                extra_src = "\n\n".join(accumulated_lemmas)
                merged_imports = tuple(dict.fromkeys([*accumulated_imports, *ob.imports]))
                eff_ob = ProofObligation(
                    name=ob.name,
                    statement=ob.statement,
                    namespace=ob.namespace,
                    imports=merged_imports,
                    open_namespaces=ob.open_namespaces,
                    context=ob.context,
                    hint_tactics=ob.hint_tactics,
                )
                res = self._prove_with_build_dir(
                    eff_ob,
                    build_dir=build_dir if self.bridge.available() else None,
                    extra_lemmas_source=extra_src,
                    max_attempts=max_attempts_per_goal,
                    proposer=proposer,
                )
                results.append(res)
                if res.proved and res.tactic_body is not None:
                    for imp in ob.imports:
                        if imp not in accumulated_imports:
                            accumulated_imports.append(imp)
                    indented = "\n".join(f"  {ln}" for ln in res.tactic_body.splitlines())
                    accumulated_lemmas.append(
                        f"theorem {ob.name} : {ob.statement} := by\n{indented}"
                    )

        proved_count = sum(1 for r in results if r.proved)
        return {
            "total_obligations": len(obligations),
            "proved_count": proved_count,
            "unproven_count": len(obligations) - proved_count,
            "all_proved": proved_count == len(obligations),
            "memory_backend": self.memory.backend,
            "verified_lemmas": self.memory.all_verified_names(),
            "results": [r.to_dict() for r in results],
        }
