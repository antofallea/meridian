"""Best-First & MCTS (PUCT) Multi-Step Neural-Symbolic Theorem Prover for Lean 4.

Drives the REAL Lean 4 kernel interactively step-by-step on intermediate proof states:
  - Extracts exact Lean 4 open subgoals (`case ...`, hypotheses, `⊢ target`).
  - Supports TWO search algorithms:
      * `best_first` : Priority-queue Best-First Search with goal-progress heuristic.
      * `mcts`       : AlphaProof-style PUCT Monte Carlo Tree Search (Selection ->
                       Expansion -> Value Evaluation -> Backpropagation).
  - Deduplicates states via a Transposition Table (eliminating tactic loops like
    repeated `rw [Nat.add_comm]`).
  - Forks a real `STRATA` branch for every valid search node and retracts dead/invalid
    branches cleanly.
  - Strictly enforces Invariant #13 (Zero-Trust Lean 4 Kernel Soundness): blocks
    `sorry`, `admit`, `native_decide`, `unsafe`, `partial`, and custom axioms both
    pre-flight and via `#print axioms` post-verification.
  - Supports pluggable neural step policies via `NEXUS AI` (local Ollama or cloud
    OpenAI-compatible Lean prover APIs with hard USD budget limits) blended with a
    goal-aware symbolic step policy + `ChronoWeave` `LemmaMemory`.
"""

from __future__ import annotations

import asyncio
import hashlib
import heapq
import math
import re
import tempfile
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Callable

from strata import Ledger

from .bridge import (
    CONSTRUCTIVE_AXIOMS,
    STANDARD_AXIOMS,
    LeanBridge,
    discover_imports,
)
from .prover import (
    LemmaMemory,
    ProofObligation,
    _render_candidate_file,
    extract_lean_tactics,
)

_DIAG_LINE_RE = re.compile(
    r"^(?P<file>[^:]+):(?P<line>\d+):(?P<col>\d+):\s*(?P<sev>error|warning|info):\s*(?P<msg>.*)$"
)
_CHEAT_TOKEN_RE = re.compile(
    r"\b(?:sorry|admit|axiom|native_decide|unsafe|partial)\b|Lean\.ofReduceBool|Lean\.trustCompiler"
)


@dataclass(frozen=True)
class StepCandidate:
    """One proposed single-step Lean 4 tactic move with policy prior."""

    tactic: str
    prior: float
    source: str  # e.g. "symbolic:constructor", "nexus_llm:1", "memory:exact"


@dataclass(frozen=True)
class ParsedGoal:
    """Structured view of the active (first) Lean 4 open goal."""

    num_goals: int
    active_case: str | None
    hypotheses: tuple[tuple[str, str], ...]
    target: str
    raw_state: str


@dataclass(frozen=True)
class TacticStateResult:
    """Result of executing a partial tactic sequence against the real Lean 4 kernel."""

    status: str  # "proved" | "open" | "invalid" | "cheat_blocked" | "lean_unavailable"
    parsed: ParsedGoal | None
    axioms: tuple[str, ...]
    error_message: str
    elapsed_ms: int


@dataclass
class SearchNode:
    """Mutable node inside the Best-First / MCTS proof-search tree."""

    node_id: int
    parent_id: int | None
    tactics: tuple[str, ...]
    last_source: str
    parsed: ParsedGoal | None
    depth: int
    prior: float
    strata_branch: str
    status: str = "open"  # "open" | "expanded" | "proved" | "dead"
    visits: int = 0
    value_sum: float = 0.0
    children: list[int] = field(default_factory=list)
    tried_tactics: list[str] = field(default_factory=list)

    @property
    def q_value(self) -> float:
        return self.value_sum / self.visits if self.visits > 0 else 0.0

    def to_summary(self) -> dict[str, Any]:
        return {
            "node_id": self.node_id,
            "parent_id": self.parent_id,
            "depth": self.depth,
            "tactics": list(self.tactics),
            "last_source": self.last_source,
            "num_goals": 0 if self.parsed is None else self.parsed.num_goals,
            "active_target": "" if self.parsed is None else self.parsed.target,
            "status": self.status,
            "visits": self.visits,
            "q_value": round(self.q_value, 4),
            "strata_branch": self.strata_branch,
        }


@dataclass(frozen=True)
class TreeSearchResult:
    """Complete machine-verifiable certificate from a tree-search proving run."""

    obligation_name: str
    statement: str
    mode: str  # "best_first" | "mcts"
    status: str  # "proved" | "unproven" | "lean_unavailable"
    proved: bool
    proof_tactics: tuple[str, ...]
    proof_source: str | None
    axioms: tuple[str, ...]
    nodes_expanded: int
    nodes_created: int
    lean_calls: int
    pruned_duplicates: int
    rejected_cheats: int
    max_depth_reached: int
    memory_backend: str
    lemmas_retrieved: tuple[str, ...]
    strata_branches: dict[str, int]
    neural_telemetry: tuple[dict[str, Any], ...]
    search_trace: tuple[dict[str, Any], ...]

    def to_dict(self) -> dict[str, Any]:
        return {
            "obligation_name": self.obligation_name,
            "statement": self.statement,
            "mode": self.mode,
            "status": self.status,
            "proved": self.proved,
            "proof_tactics": list(self.proof_tactics),
            "axioms": list(self.axioms),
            "nodes_expanded": self.nodes_expanded,
            "nodes_created": self.nodes_created,
            "lean_calls": self.lean_calls,
            "pruned_duplicates": self.pruned_duplicates,
            "rejected_cheats": self.rejected_cheats,
            "max_depth_reached": self.max_depth_reached,
            "memory_backend": self.memory_backend,
            "lemmas_retrieved": list(self.lemmas_retrieved),
            "strata_branches": self.strata_branches,
            "neural_telemetry": list(self.neural_telemetry),
            "search_trace": list(self.search_trace),
            "proof_source": self.proof_source,
        }


StepPolicyFn = Callable[
    [ProofObligation, SearchNode, list[dict[str, Any]]],
    list[StepCandidate],
]


def _contains_cheat_token(tactic: str) -> bool:
    return bool(_CHEAT_TOKEN_RE.search(tactic))


def parse_unsolved_goals(raw_goals_text: str) -> ParsedGoal:
    """Parse Lean 4's `unsolved goals` pretty-printed output into structured active goal + hypotheses."""
    raw = raw_goals_text.strip()
    lines = raw.splitlines()
    num_goals = sum(1 for ln in lines if ln.lstrip().startswith("⊢"))

    # Extract only the FIRST goal block (up to the first `⊢ ...` line and its continuation)
    active_case: str | None = None
    hyps: list[tuple[str, str]] = []
    target_lines: list[str] = []
    in_target = False

    for ln in lines:
        s = ln.strip()
        if not s:
            if in_target:
                break
            continue
        if in_target:
            if s.startswith("case ") or s.startswith("⊢") or ":" in s and not ln.startswith(" "):
                break
            target_lines.append(s)
            continue
        if s.startswith("case "):
            active_case = s[5:].strip()
            continue
        if s.startswith("⊢"):
            target_lines.append(s[1:].strip())
            in_target = True
            continue
        if ":" in s:
            lhs, rhs = s.split(":", 1)
            typ = rhs.strip()
            for name in lhs.strip().split():
                if name and re.match(r"^[A-Za-z_][A-Za-z0-9_'✝]*$", name):
                    hyps.append((name, typ))

    return ParsedGoal(
        num_goals=max(num_goals, 1 if target_lines else 0),
        active_case=active_case,
        hypotheses=tuple(hyps),
        target=" ".join(target_lines).strip(),
        raw_state=raw,
    )


def _canonical_state_key(parsed: ParsedGoal) -> str:
    """Canonical hash key for transposition-table loop detection."""
    normalized = re.sub(r"\s+", " ", parsed.raw_state).strip()
    return hashlib.sha256(normalized.encode("utf-8")).hexdigest()[:24]


def inspect_tactic_state(
    bridge: LeanBridge,
    obligation: ProofObligation,
    tactics: tuple[str, ...],
    *,
    build_dir: Path | None = None,
    extra_lemmas_source: str = "",
) -> TacticStateResult:
    """Execute a partial tactic sequence in Lean 4 and classify it as proved, open, invalid, or cheat."""
    if not bridge.available():
        return TacticStateResult(
            status="lean_unavailable",
            parsed=None,
            axioms=(),
            error_message="lean binary unavailable",
            elapsed_ms=0,
        )

    for tac in tactics:
        if _contains_cheat_token(tac):
            return TacticStateResult(
                status="cheat_blocked",
                parsed=None,
                axioms=(),
                error_message=f"blocked forbidden cheat token in tactic: {tac!r}",
                elapsed_ms=0,
            )

    body = "\n".join(tactics) if tactics else "skip"
    src = _render_candidate_file(obligation, body, extra_lemmas_source=extra_lemmas_source)

    t0 = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="meridian_step_") as tmp:
        fp = Path(tmp) / "StepCheck.lean"
        fp.write_text(src, encoding="utf-8")
        proc = bridge._run_lean([str(fp)], lean_path=build_dir)
    elapsed_ms = int((time.monotonic() - t0) * 1000)
    combined = (proc.stdout or "") + "\n" + (proc.stderr or "")

    # If Lean exited 0, ALL goals were solved! Now run the strict `#print axioms` audit!
    if proc.returncode == 0 and tactics:
        rep = bridge.verify_source(
            src,
            theorems=[obligation.full_name],
            source_name=f"{obligation.name}_verified.lean",
            lean_path=build_dir,
        )
        if rep.verified:
            axioms = rep.theorems[0].axioms if rep.theorems else ()
            return TacticStateResult(
                status="proved",
                parsed=None,
                axioms=axioms,
                error_message="",
                elapsed_ms=elapsed_ms + rep.elapsed_ms,
            )
        if rep.status == "rejected_axioms":
            return TacticStateResult(
                status="cheat_blocked",
                parsed=None,
                axioms=rep.theorems[0].axioms if rep.theorems else (),
                error_message="rejected unauthorized axioms during #print axioms audit",
                elapsed_ms=elapsed_ms + rep.elapsed_ms,
            )
        return TacticStateResult(
            status="invalid",
            parsed=None,
            axioms=(),
            error_message="final verification failed",
            elapsed_ms=elapsed_ms + rep.elapsed_ms,
        )

    # Parse diagnostics line-by-line to separate valid `unsolved goals` from real tactic errors
    real_errors: list[str] = []
    sorry_detected = False
    unsolved_blocks: list[str] = []
    capturing_unsolved = False
    cur_block: list[str] = []

    for raw_line in combined.splitlines():
        m = _DIAG_LINE_RE.match(raw_line)
        if m:
            if capturing_unsolved:
                unsolved_blocks.append("\n".join(cur_block).strip())
                cur_block = []
                capturing_unsolved = False
            sev = m.group("sev")
            msg = m.group("msg").strip()
            if "uses 'sorry'" in msg:
                sorry_detected = True
            if sev == "error":
                if msg == "unsolved goals":
                    capturing_unsolved = True
                else:
                    real_errors.append(f"L{m.group('line')}:{msg}")
        elif capturing_unsolved:
            cur_block.append(raw_line)

    if capturing_unsolved and cur_block:
        unsolved_blocks.append("\n".join(cur_block).strip())

    if sorry_detected:
        return TacticStateResult(
            status="cheat_blocked",
            parsed=None,
            axioms=(),
            error_message="sorry usage detected by Lean 4 kernel",
            elapsed_ms=elapsed_ms,
        )

    if real_errors:
        return TacticStateResult(
            status="invalid",
            parsed=None,
            axioms=(),
            error_message="; ".join(real_errors[:4]),
            elapsed_ms=elapsed_ms,
        )

    if unsolved_blocks:
        parsed = parse_unsolved_goals(unsolved_blocks[0])
        return TacticStateResult(
            status="open",
            parsed=parsed,
            axioms=(),
            error_message="",
            elapsed_ms=elapsed_ms,
        )

    return TacticStateResult(
        status="invalid",
        parsed=None,
        axioms=(),
        error_message=combined.strip()[:240] or "unknown Lean 4 error",
        elapsed_ms=elapsed_ms,
    )


def goal_aware_step_policy(
    obligation: ProofObligation,
    node: SearchNode,
    retrieved_lemmas: list[dict[str, Any]],
) -> list[StepCandidate]:
    """Goal-state-aware symbolic single-step tactic policy inspecting live Lean 4 hypotheses & target."""
    cands: list[StepCandidate] = []
    seen: set[str] = set()

    def add(tac: str, prior: float, source: str) -> None:
        t = tac.strip()
        if t and t not in seen and not _contains_cheat_token(t):
            seen.add(t)
            cands.append(StepCandidate(tactic=t, prior=prior, source=source))

    # 0. Caller-provided hints at root
    if node.depth == 0:
        for i, h in enumerate(obligation.hint_tactics):
            add(h, 0.99 - 0.01 * i, f"hint:{i + 1}")

    parsed = node.parsed
    target = parsed.target if parsed else obligation.statement
    hyps = parsed.hypotheses if parsed else ()

    # 1. Exact hypothesis match / exfalso closers
    for hname, htype in hyps:
        if "✝" in hname:
            continue
        if htype == target:
            add(f"exact {hname}", 0.98, f"symbolic:exact_hyp:{hname}")
        if htype == "False":
            add(f"exact False.elim {hname}", 0.98, f"symbolic:exfalso:{hname}")

    # 2. Fast universal closers tailored to target shape
    if target == "True":
        add("trivial", 0.97, "symbolic:trivial")
    if "=" in target:
        add("rfl", 0.92, "symbolic:rfl")
    if any(tok in target for tok in ("≤", "<", "≥", ">", "+", "-", "*", "Nat")) or any(
        "Nat" in ht for _, ht in hyps
    ):
        add("omega", 0.91, "symbolic:omega")
    add("assumption", 0.90, "symbolic:assumption")
    add("decide", 0.85, "symbolic:decide")
    add("simp_all", 0.84, "symbolic:simp_all")
    add("simp", 0.80, "symbolic:simp")

    # 3. Structural target decomposition (true multi-step search moves!)
    if target.startswith("∀") or "→" in target or target.startswith("¬"):
        add("intro", 0.89, "symbolic:intro")
        add("intros", 0.87, "symbolic:intros")
    if "∧" in target or "↔" in target:
        add("constructor", 0.88, "symbolic:constructor")
    if "∨" in target:
        add("left", 0.72, "symbolic:or_left")
        add("right", 0.72, "symbolic:or_right")
    if target.startswith("∃"):
        for hname, htype in hyps:
            if "✝" in hname or htype in ("Prop", "Type", "Type _"):
                continue
            if "→" not in htype and "∧" not in htype and "∨" not in htype and not htype.startswith("∃"):
                add(f"refine ⟨{hname}, ?_⟩", 0.84, f"symbolic:exists_witness:{hname}")

    # 4. Hypothesis decomposition & application
    for hname, htype in hyps:
        if "✝" in hname:
            continue
        if "∧" in htype:
            add(f"rcases {hname} with ⟨{hname}_l, {hname}_r⟩", 0.86, f"symbolic:rcases_and:{hname}")
        if "∨" in htype:
            add(f"rcases {hname} with {hname}_l | {hname}_r", 0.85, f"symbolic:rcases_or:{hname}")
        if htype.startswith("∃"):
            add(f"rcases {hname} with ⟨w_{hname}, h_{hname}⟩", 0.85, f"symbolic:rcases_ex:{hname}")
        if "↔" in htype:
            add(
                f"rcases {hname} with ⟨{hname}_mp, {hname}_mpr⟩",
                0.83,
                f"symbolic:rcases_iff:{hname}",
            )
            add(f"rw [{hname}]", 0.74, f"symbolic:rw_iff:{hname}")
            add(f"rw [← {hname}]", 0.73, f"symbolic:rw_iff_rev:{hname}")
        if "→" in htype or htype.startswith("∀"):
            add(f"apply {hname}", 0.82, f"symbolic:apply_hyp:{hname}")
        if htype.startswith("¬"):
            add(f"exact False.elim ({hname} (by assumption))", 0.81, f"symbolic:neg_contra:{hname}")
            add(f"apply False.elim; apply {hname}", 0.76, f"symbolic:apply_neg:{hname}")
        if htype == "Bool":
            add(f"cases {hname}", 0.78, f"symbolic:cases_bool:{hname}")
        if htype == "Nat" and node.depth <= 3:
            add(f"induction {hname}", 0.65, f"symbolic:induction_nat:{hname}")
        if htype.startswith("List ") and node.depth <= 3:
            add(f"induction {hname}", 0.65, f"symbolic:induction_list:{hname}")

    # 5. Verified LemmaMemory hints (ChronoWeave / stdlib), prioritized by active-target relevance!
    target_tokens = frozenset(re.findall(r"[A-Za-z_][A-Za-z0-9_']*", target))
    scored_lemmas: list[tuple[int, dict[str, Any]]] = []
    for lem in retrieved_lemmas:
        lem_tokens = frozenset(re.findall(r"[A-Za-z_][A-Za-z0-9_']*", lem.get("statement", "") + " " + lem["name"]))
        overlap = len(target_tokens & lem_tokens)
        scored_lemmas.append((overlap, lem))
    scored_lemmas.sort(key=lambda pair: -pair[0])
    for overlap, lem in scored_lemmas[:3]:
        lname = lem["name"]
        short = lname.split(".")[-1]
        boost = 0.14 if overlap > 0 else 0.0
        # Prefer fully-qualified `lname` so it works without `open`!
        add(f"apply {lname}", 0.79 + boost, f"memory:apply:{short}")
        add(f"exact {lname}", 0.78 + boost, f"memory:exact:{short}")
        add(f"simpa using {lname}", 0.74 + boost, f"memory:simpa:{short}")
        if short != lname:
            add(f"apply {short}", 0.72 + boost * 0.5, f"memory:apply_short:{short}")

    cands.sort(key=lambda c: -c.prior)
    return cands


def extract_step_candidates(raw_text: str, *, max_k: int = 5) -> list[str]:
    """Parse up to `max_k` single-step Lean 4 tactic candidates from a neural model response."""
    cleaned = extract_lean_tactics(raw_text)
    out: list[str] = []
    seen: set[str] = set()
    for raw_ln in cleaned.splitlines():
        ln = raw_ln.strip()
        # Strip numbering like `1. intro h` or `- constructor`
        ln = re.sub(r"^(?:\d+[.)]\s*|[-*•]\s*)", "", ln).strip()
        ln = ln.strip("`").strip()
        if not ln or ln.startswith("--") or ln.startswith("#") or len(ln) > 160:
            continue
        if ln not in seen:
            seen.add(ln)
            out.append(ln)
            if len(out) >= max_k:
                break
    return out


def make_nexus_step_policy(
    *,
    model: str = "qwen3-vl:2b-instruct",
    base_url: str = "http://127.0.0.1:11434/v1",
    backend: str = "local",  # "local" (Ollama/vLLM) or "cloud" (HTTPS + key_env)
    key_env: str | None = None,
    input_per_m: float = 0.0,
    output_per_m: float = 0.0,
    budget_usd: float = 0.05,
    max_llm_calls: int = 4,
    candidates_per_call: int = 4,
    temperature: float = 0.2,
    timeout_s: float = 45.0,
    blend_symbolic: bool = True,
) -> tuple[StepPolicyFn, list[dict[str, Any]]]:
    """Build a multi-backend Neural + Symbolic step policy routed through `NEXUS AI`.

    Works with:
      - Local Ollama / vLLM (`backend="local"`, `base_url="http://127.0.0.1:11434/v1"`)
      - Cloud Lean Prover / LLM APIs (`backend="cloud"`, `base_url="https://..."`, `key_env=...`)
    Enforces strict `NEXUS AI` USD budget limits and merges neural proposals with
    `goal_aware_step_policy` so the tree search stays fast and complete even offline.
    """
    telemetry: list[dict[str, Any]] = []

    def policy(
        obligation: ProofObligation,
        node: SearchNode,
        retrieved_lemmas: list[dict[str, Any]],
    ) -> list[StepCandidate]:
        neural_cands: list[StepCandidate] = []

        if len(telemetry) < max_llm_calls and node.parsed is not None:
            try:
                import json as _json
                import httpx
                from nexus_ai.engine import Engine
                from nexus_ai.schema import Chat, Policy, Route

                safe_model = re.sub(r"[^a-zA-Z0-9._/-]", "-", model)[:96]
                lemma_ctx = [
                    f"Verified lemma `{l['name']}` : {l['statement']}" for l in retrieved_lemmas
                ]
                prompt = (
                    f"You are a Lean 4 tactic policy. Given the current Lean 4 proof state, output "
                    f"up to {candidates_per_call} distinct SINGLE-STEP Lean 4 tactics (one per line, "
                    f"most promising first, NO explanations, NO markdown, NO sorry/admit/axiom).\n"
                    f"Theorem: {obligation.name} : {obligation.statement}\n"
                    f"Current Lean 4 goal state:\n{node.parsed.raw_state}\n"
                )
                if node.tried_tactics:
                    prompt += f"Already tried (do not repeat): {node.tried_tactics[-5:]}\n"

                route_kwargs: dict[str, Any] = {
                    "name": "nexus_lean_neural",
                    "backend": backend,
                    "url": base_url,
                    "model": safe_model,
                    "window": 8192,
                    "input_per_m": input_per_m,
                    "output_per_m": output_per_m,
                    "latency_ms": 800,
                    "quality": {"general": 0.9, "code": 0.9, "math": 0.9, "lookup": 0.85},
                }
                if key_env is not None:
                    route_kwargs["key_env"] = key_env

                nexus_policy = Policy(timeout_s=timeout_s, routes=[Route(**route_kwargs)])
                req = Chat.model_validate(
                    {
                        "model": "nexus_lean_neural",
                        "max_tokens": 128,
                        "temperature": temperature,
                        "messages": [{"role": "user", "content": prompt}],
                        "nexus": {
                            "local_only": backend == "local",
                            "budget_usd": budget_usd,
                            "quality": 0.5,
                            "context": lemma_ctx,
                        },
                    }
                )

                class _TagRewriteTransport(httpx.AsyncBaseTransport):
                    def __init__(self, target_model: str):
                        self._inner = httpx.AsyncHTTPTransport()
                        self._target_model = target_model

                    async def handle_async_request(self, request: httpx.Request) -> httpx.Response:
                        if request.content:
                            payload = _json.loads(request.content.decode("utf-8"))
                            if payload.get("model") == safe_model:
                                payload["model"] = self._target_model
                                body = _json.dumps(payload).encode("utf-8")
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
                    transport = _TagRewriteTransport(model) if safe_model != model else None
                    eng = Engine(nexus_policy, transport=transport)
                    try:
                        return await eng.chat(req)
                    finally:
                        await eng.client.aclose()

                resp = asyncio.run(_call())
                raw = resp["choices"][0]["message"]["content"]
                steps = extract_step_candidates(raw, max_k=candidates_per_call)
                telemetry.append(
                    {
                        "node_id": node.node_id,
                        "status": "ok",
                        "route": resp["nexus"]["route"],
                        "model": model,
                        "cost_usd": resp["nexus"]["cost_usd"],
                        "elapsed_ms": resp["nexus"]["elapsed_ms"],
                        "proposed_steps": steps,
                    }
                )
                for rank, st in enumerate(steps):
                    prior = max(0.55, 0.94 - 0.08 * rank)
                    neural_cands.append(
                        StepCandidate(tactic=st, prior=prior, source=f"nexus_llm:{rank + 1}")
                    )
            except Exception as exc:  # pragma: no cover - graceful offline fallback
                telemetry.append(
                    {"node_id": node.node_id, "status": "unavailable", "error": str(exc)}
                )

        if not blend_symbolic:
            return neural_cands

        sym_cands = goal_aware_step_policy(obligation, node, retrieved_lemmas)
        merged: list[StepCandidate] = []
        seen_tacs: set[str] = set()
        for c in [*neural_cands, *sym_cands]:
            if c.tactic not in seen_tacs:
                seen_tacs.add(c.tactic)
                merged.append(c)
        merged.sort(key=lambda c: -c.prior)
        return merged

    return policy, telemetry


def _evaluate_progress(parent: SearchNode, child_parsed: ParsedGoal) -> float:
    """Heuristic value estimate v ∈ [-1, 1] measuring genuine Lean 4 proof progress."""
    p_goals = parent.parsed.num_goals if parent.parsed else 1
    c_goals = child_parsed.num_goals
    p_len = len(parent.parsed.target) if parent.parsed else 80
    c_len = len(child_parsed.target)

    # Strong positive reward for strictly reducing open goals!
    goal_delta = (p_goals - c_goals) * 0.45
    # Mild reward for simplifying/shrinking the target or introducing hypotheses
    len_delta = max(-0.2, min(0.2, (p_len - c_len) / max(p_len, 20) * 0.25))
    depth_pen = 0.05 * (parent.depth + 1)
    return max(-0.95, min(0.95, 0.25 + goal_delta + len_delta - depth_pen))


class TreeSearchProver:
    """Multi-Step Best-First & MCTS (PUCT) Lean 4 Theorem Prover backed by STRATA & LemmaMemory."""

    def __init__(
        self,
        *,
        lean_root: str | Path | None = None,
        lean_bin: str | Path | None = None,
        constructive: bool = False,
        memory: LemmaMemory | None = None,
        c_puct: float = 1.4,
    ):
        self.lean_root = Path(lean_root).resolve() if lean_root is not None else None
        allowed = CONSTRUCTIVE_AXIOMS if constructive else STANDARD_AXIOMS
        self.bridge = LeanBridge(lean_bin=lean_bin, allowed_axioms=allowed)
        self.memory = memory if memory is not None else LemmaMemory()
        self.c_puct = float(c_puct)

    def _precompile_library(self, build_dir: Path) -> None:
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

    def _puct_score(self, parent: SearchNode, child: SearchNode) -> float:
        return child.q_value + self.c_puct * child.prior * math.sqrt(max(1, parent.visits)) / (
            1.0 + child.visits
        )

    def _select_mcts_leaf(self, nodes: dict[int, SearchNode]) -> SearchNode | None:
        """PUCT selection from root to an unexpanded open leaf."""
        cur = nodes[0]
        while cur.status == "expanded":
            live_children = [
                nodes[cid]
                for cid in cur.children
                if nodes[cid].status in ("open", "expanded")
            ]
            if not live_children:
                cur.status = "dead"
                if cur.parent_id is None:
                    return None
                cur = nodes[cur.parent_id]
                continue
            cur = max(live_children, key=lambda ch: self._puct_score(cur, ch))
        return cur if cur.status == "open" else None

    def _backpropagate(self, nodes: dict[int, SearchNode], node_id: int, value: float) -> None:
        cur_id: int | None = node_id
        while cur_id is not None:
            nd = nodes[cur_id]
            nd.visits += 1
            nd.value_sum += value
            cur_id = nd.parent_id

    def prove(
        self,
        obligation: ProofObligation,
        *,
        mode: str = "best_first",
        max_expansions: int = 24,
        max_depth: int = 8,
        branch_factor: int = 8,
        policy: StepPolicyFn | None = None,
        neural_telemetry: list[dict[str, Any]] | None = None,
        extra_lemmas_source: str = "",
    ) -> TreeSearchResult:
        """Run Best-First or MCTS multi-step proof search against the live Lean 4 kernel."""
        if mode not in ("best_first", "mcts"):
            raise ValueError(f"unsupported search mode: {mode!r} (expected 'best_first' or 'mcts')")

        retrieved = self.memory.retrieve(obligation.statement, k=6)
        retrieved_names = tuple(r["name"] for r in retrieved)
        step_policy = policy if policy is not None else goal_aware_step_policy
        tel_list = neural_telemetry if neural_telemetry is not None else []

        if not self.bridge.available():
            return TreeSearchResult(
                obligation_name=obligation.full_name,
                statement=obligation.statement,
                mode=mode,
                status="lean_unavailable",
                proved=False,
                proof_tactics=(),
                proof_source=None,
                axioms=(),
                nodes_expanded=0,
                nodes_created=0,
                lean_calls=0,
                pruned_duplicates=0,
                rejected_cheats=0,
                max_depth_reached=0,
                memory_backend=self.memory.backend,
                lemmas_retrieved=retrieved_names,
                strata_branches={"main": 0},
                neural_telemetry=tuple(tel_list),
                search_trace=(),
            )

        world_id = hashlib.sha256(
            f"tree:{mode}:{obligation.full_name}:{obligation.statement}".encode("utf-8")
        ).hexdigest()[:16]
        ledger = Ledger(":memory:", world_id)

        try:
            with tempfile.TemporaryDirectory(prefix="meridian_tree_") as tmp:
                build_dir = Path(tmp)
                self._precompile_library(build_dir)

                # Step 0: Inspect initial Lean 4 goal state (`skip`)
                lean_calls = 1
                init_state = inspect_tactic_state(
                    self.bridge,
                    obligation,
                    (),
                    build_dir=build_dir,
                    extra_lemmas_source=extra_lemmas_source,
                )
                if init_state.status != "open" or init_state.parsed is None:
                    return TreeSearchResult(
                        obligation_name=obligation.full_name,
                        statement=obligation.statement,
                        mode=mode,
                        status="unproven",
                        proved=False,
                        proof_tactics=(),
                        proof_source=None,
                        axioms=(),
                        nodes_expanded=0,
                        nodes_created=0,
                        lean_calls=lean_calls,
                        pruned_duplicates=0,
                        rejected_cheats=0,
                        max_depth_reached=0,
                        memory_backend=self.memory.backend,
                        lemmas_retrieved=retrieved_names,
                        strata_branches=ledger.branches(),
                        neural_telemetry=tuple(tel_list),
                        search_trace=(
                            {"event": "init_failed", "error": init_state.error_message},
                        ),
                    )

                root = SearchNode(
                    node_id=0,
                    parent_id=None,
                    tactics=(),
                    last_source="root",
                    parsed=init_state.parsed,
                    depth=0,
                    prior=1.0,
                    strata_branch="main",
                    status="open",
                )
                nodes: dict[int, SearchNode] = {0: root}
                seen_states: dict[str, int] = {_canonical_state_key(init_state.parsed): 0}
                next_id = 1
                nodes_expanded = 0
                pruned_duplicates = 0
                rejected_cheats = 0
                max_depth_reached = 0
                trace: list[dict[str, Any]] = [root.to_summary()]

                # Priority queue for Best-First Search: (-priority, node_id)
                pq: list[tuple[float, int]] = [(-1.0, 0)]

                while nodes_expanded < max_expansions:
                    # 1. Selection
                    current: SearchNode | None = None
                    if mode == "best_first":
                        while pq:
                            _, nid = heapq.heappop(pq)
                            if nodes[nid].status == "open":
                                current = nodes[nid]
                                break
                    else:
                        current = self._select_mcts_leaf(nodes)

                    if current is None:
                        break
                    if current.depth >= max_depth:
                        current.status = "dead"
                        self._backpropagate(nodes, current.node_id, -0.8)
                        continue

                    nodes_expanded += 1
                    candidates = step_policy(obligation, current, retrieved)[:branch_factor]
                    valid_children_added = 0
                    best_child_val = -1.0

                    # 2. Expansion against LIVE Lean 4 kernel
                    for cand in candidates:
                        current.tried_tactics.append(cand.tactic)
                        new_tactics = (*current.tactics, cand.tactic)
                        lean_calls += 1
                        res = inspect_tactic_state(
                            self.bridge,
                            obligation,
                            new_tactics,
                            build_dir=build_dir,
                            extra_lemmas_source=extra_lemmas_source,
                        )

                        if res.status == "cheat_blocked":
                            rejected_cheats += 1
                            continue

                        if res.status == "proved":
                            # QED!! Kernel-certified sorry-free multi-step proof!
                            win_branch = f"n{next_id}_qed"
                            ledger.fork(win_branch, ledger.head(current.strata_branch))
                            ledger.observe(
                                f"proved:{obligation.full_name}",
                                True,
                                source=f"lean4_kernel:{cand.source}",
                                expected=ledger.head("main"),
                                branch="main",
                            )
                            proof_src = _render_candidate_file(
                                obligation,
                                "\n".join(new_tactics),
                                extra_lemmas_source=extra_lemmas_source,
                            )
                            self.memory.record_verified(
                                obligation.full_name,
                                obligation.statement,
                                axioms=res.axioms,
                                source=proof_src,
                            )
                            win_node = SearchNode(
                                node_id=next_id,
                                parent_id=current.node_id,
                                tactics=new_tactics,
                                last_source=cand.source,
                                parsed=None,
                                depth=current.depth + 1,
                                prior=cand.prior,
                                strata_branch=win_branch,
                                status="proved",
                            )
                            nodes[next_id] = win_node
                            current.children.append(next_id)
                            self._backpropagate(nodes, next_id, 1.0)
                            max_depth_reached = max(max_depth_reached, win_node.depth)
                            trace.append(win_node.to_summary())
                            return TreeSearchResult(
                                obligation_name=obligation.full_name,
                                statement=obligation.statement,
                                mode=mode,
                                status="proved",
                                proved=True,
                                proof_tactics=new_tactics,
                                proof_source=proof_src,
                                axioms=res.axioms,
                                nodes_expanded=nodes_expanded,
                                nodes_created=len(nodes),
                                lean_calls=lean_calls,
                                pruned_duplicates=pruned_duplicates,
                                rejected_cheats=rejected_cheats,
                                max_depth_reached=max_depth_reached,
                                memory_backend=self.memory.backend,
                                lemmas_retrieved=retrieved_names,
                                strata_branches=ledger.branches(),
                                neural_telemetry=tuple(tel_list),
                                search_trace=tuple(trace),
                            )

                        if res.status == "open" and res.parsed is not None:
                            skey = _canonical_state_key(res.parsed)
                            if skey in seen_states:
                                pruned_duplicates += 1
                                continue
                            seen_states[skey] = next_id

                            child_branch = f"n{next_id}"
                            ledger.fork(child_branch, ledger.head(current.strata_branch))
                            ledger.observe(
                                f"step:{cand.source}",
                                True,
                                source="lean4_kernel_open",
                                expected=ledger.head(child_branch),
                                branch=child_branch,
                            )
                            val = _evaluate_progress(current, res.parsed)
                            child = SearchNode(
                                node_id=next_id,
                                parent_id=current.node_id,
                                tactics=new_tactics,
                                last_source=cand.source,
                                parsed=res.parsed,
                                depth=current.depth + 1,
                                prior=cand.prior,
                                strata_branch=child_branch,
                                status="open",
                                visits=1,
                                value_sum=val,
                            )
                            nodes[next_id] = child
                            current.children.append(next_id)
                            max_depth_reached = max(max_depth_reached, child.depth)
                            valid_children_added += 1
                            best_child_val = max(best_child_val, val)

                            # Best-first priority combines policy prior + goal-reduction progress!
                            bf_priority = cand.prior + val - 0.35 * res.parsed.num_goals
                            heapq.heappush(pq, (-bf_priority, next_id))
                            trace.append(child.to_summary())
                            next_id += 1
                        else:
                            # Invalid tactic: fork & immediately retract in STRATA audit trail
                            dead_branch = f"dead_{current.node_id}_{len(current.tried_tactics)}"
                            ledger.fork(dead_branch, ledger.head(current.strata_branch))
                            rev = ledger.observe(
                                f"step:{cand.source}",
                                False,
                                source="lean4_kernel_invalid",
                                expected=ledger.head(dead_branch),
                                branch=dead_branch,
                            )
                            ledger.retract(
                                rev,
                                source="strata_prune",
                                expected=ledger.head(dead_branch),
                                branch=dead_branch,
                            )

                    if valid_children_added > 0:
                        current.status = "expanded"
                        self._backpropagate(nodes, current.node_id, best_child_val)
                    else:
                        current.status = "dead"
                        self._backpropagate(nodes, current.node_id, -1.0)

                return TreeSearchResult(
                    obligation_name=obligation.full_name,
                    statement=obligation.statement,
                    mode=mode,
                    status="unproven",
                    proved=False,
                    proof_tactics=(),
                    proof_source=None,
                    axioms=(),
                    nodes_expanded=nodes_expanded,
                    nodes_created=len(nodes),
                    lean_calls=lean_calls,
                    pruned_duplicates=pruned_duplicates,
                    rejected_cheats=rejected_cheats,
                    max_depth_reached=max_depth_reached,
                    memory_backend=self.memory.backend,
                    lemmas_retrieved=retrieved_names,
                    strata_branches=ledger.branches(),
                    neural_telemetry=tuple(tel_list),
                    search_trace=tuple(trace),
                )
        finally:
            ledger.close()
