"""Live Soft <-> Hard Bridges connecting ChronoWeave, RIS, and NEXUS AI to MERIDIAN.

Core invariant (Invariant #10 — Soft/Hard Separation):
  Soft components (ChronoWeave temporal corroboration, RIS relational similarity,
  NEXUS LLM routing) may retrieve context, propose entity hypotheses, and supply
  bounded integer retraction weights for KEEL, but can NEVER override hard RIFT
  axioms, safety invariants, causal laws, or World Certificates.
"""

from __future__ import annotations

import json
import time
from typing import Any


def chronoweave_corroborate_weights(
    evidence_items: list[dict[str, Any]],
    *,
    query: str,
    now: float | None = None,
    scale: int = 10,
    dimension: int = 256,
) -> dict[str, Any]:
    """Index observations/claims in real ChronoWeave and derive deterministic integer
    retraction weights for KEEL based on temporal freshness & multi-source corroboration.

    Each evidence item supports:
      - key: str (e.g. probe/source identifier)
      - text: str
      - source_id: str
      - source_group: str (independent source families corroborate more strongly!)
      - timestamp: float (default: now)
      - support: float (default: 1.0)
      - contradiction: float (default: 0.0)
      - source_weight: float (default: 1.0)
    """
    from chronoweave import ChronoWeave, hash_text_embedding

    ts_now = time.time() if now is None else float(now)
    index = ChronoWeave(dimension=dimension, backend="flat")
    for item in evidence_items:
        vec = hash_text_embedding(item["text"], dimension)
        index.upsert(
            item["key"],
            vec,
            timestamp=float(item.get("timestamp", ts_now)),
            payload={"text": item["text"], "source_id": item.get("source_id", "unknown")},
            support=float(item.get("support", 1.0)),
            contradiction=float(item.get("contradiction", 0.0)),
            source_id=str(item.get("source_id", item["key"])),
            source_group=str(item.get("source_group", item.get("source_id", item["key"]))),
            source_weight=float(item.get("source_weight", 1.0)),
        )

    hits = index.query(
        hash_text_embedding(query, dimension),
        now=ts_now,
        k=max(1, len(evidence_items)),
    )
    keel_weights: dict[str, int] = {}
    ranked = []
    for hit in hits:
        # Deterministic positive integer weight >= 1 derived from corroborated ChronoWeave score
        w = max(1, int(round(hit.score * scale)))
        keel_weights[hit.key] = w
        ranked.append(
            {
                "key": hit.key,
                "text": hit.payload["text"],
                "score": round(hit.score, 6),
                "recency": round(hit.recency, 6),
                "reliability": round(hit.reliability, 6),
                "support_strength": round(hit.support_strength, 6),
                "keel_weight": w,
            }
        )
    return {"query": query, "now": ts_now, "keel_weights": keel_weights, "ranked_evidence": ranked}


def ris_hypothesis_handoff(
    candidate: dict[str, Any],
    *,
    threshold: float = 0.8,
) -> dict[str, Any]:
    """Convert a RIS relational-identity pair (live or JSON fixture) into a soft
    identity hypothesis WITHOUT performing any irreversible entity merge.
    """
    nodes = candidate.get("nodes")
    cosine = float(candidate.get("cosine", 0.0))
    kind = candidate.get("type", "entity")
    if not isinstance(nodes, list) or len(nodes) != 2:
        raise ValueError("RIS candidate must specify two node IDs in 'nodes'")
    return {
        "nodes": nodes,
        "type": kind,
        "cosine": round(cosine, 6),
        "propose_same_entity": cosine >= threshold,
        "irreversible_merge_executed": False,
        "note": "Soft RIS hypothesis only; must be verified by RIFT/KEEL/PARALLAX constraints.",
    }


async def nexus_constrained_preflight(
    certificate: dict[str, Any],
    evidence_texts: list[str],
    *,
    budget_usd: float = 0.01,
    quality: float = 0.75,
    local_only: bool = True,
    execute_demo: bool = False,
) -> dict[str, Any]:
    """Connect a MERIDIAN WorldCertificate to real NEXUS AI budget-aware routing.

    - Plans the minimum-cost local route via `nexus_ai.engine.Engine.plan()`.
    - Verifies that a zero-dollar budget is strictly rejected (`Rejected`).
    - Optionally executes the built-in offline demo route when `execute_demo=True`.
    """
    from nexus_ai.engine import Engine
    from nexus_ai.schema import Chat, Policy, Rejected

    compact_cert = {
        "world": certificate.get("world"),
        "epistemic_status": certificate.get("epistemic_status"),
        "consistent_worlds": certificate.get("consistent_worlds"),
        "repair_min_cost": certificate.get("repair", {}).get("min_cost"),
        "maximin_action": certificate.get("decisions", {}).get("maximin", {}).get("action"),
        "stackelberg": certificate.get("strategic", {}).get("stackelberg", {}).get("defender"),
        "temporal_plan": certificate.get("temporal", {}).get("shortest_safe_plan_EF_goal", {}).get("actions"),
    }
    prompt = (
        "Spiega in modo fedele al WorldCertificate (senza contraddire alcun invariante): "
        + json.dumps(compact_cert, ensure_ascii=False)
    )
    req = Chat.model_validate(
        {
            "messages": [{"role": "user", "content": prompt}],
            "nexus": {
                "local_only": local_only,
                "quality": quality,
                "budget_usd": budget_usd,
                "context": list(evidence_texts),
            },
        }
    )

    engine = Engine(Policy.load())
    try:
        planned = engine.plan(req).info

        # Verify strict budget enforcement (zero-dollar ceiling MUST reject!)
        zero_req = Chat.model_validate(
            {
                "messages": [{"role": "user", "content": prompt}],
                "nexus": {
                    "local_only": local_only,
                    "quality": quality,
                    "budget_usd": 0.0,
                    "context": list(evidence_texts),
                },
            }
        )
        zero_budget_rejected = False
        try:
            engine.plan(zero_req)
        except Rejected:
            zero_budget_rejected = True

        result: dict[str, Any] = {
            "preflight": planned,
            "zero_budget_rejected": zero_budget_rejected,
            "model_calls_executed": 0,
        }
        if execute_demo:
            resp = await engine.chat(req)
            result["model_calls_executed"] = 1
            result["demo_reply_preview"] = resp["choices"][0]["message"]["content"][:240]
        return result
    finally:
        await engine.client.aclose()
