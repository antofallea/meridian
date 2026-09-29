"""Zero-dependency JSON-RPC 2.0 stdio MCP server exposing all 11 engines + MeridianAI gates."""

from __future__ import annotations

import json
import sys
from typing import Any

from rift import LimitExceeded

from .agent import MeridianAI
from .kernel import WorldKernel, WorldSpec

PROTOCOL_VERSION = "2025-06-18"

TOOLS = [
    {
        "name": "world_describe",
        "description": "Describe the loaded MERIDIAN world and all enabled exact truth engines.",
        "inputSchema": {"type": "object", "properties": {}, "additionalProperties": False},
    },
    {
        "name": "world_certify",
        "description": "Run the unified 11-engine cognitive loop and emit an exact deterministic World Certificate.",
        "inputSchema": {
            "type": "object",
            "properties": {
                "observations": {
                    "type": "array",
                    "items": {
                        "type": "object",
                        "properties": {
                            "probe": {"type": "string"},
                            "answer": {"type": "boolean"},
                            "source": {"type": "string"},
                        },
                        "required": ["probe", "answer"],
                    },
                },
                "question": {"type": "string"},
                "criterion": {"type": "string", "enum": ["maximin", "minimax_regret"]},
                "budget": {"type": "integer", "minimum": 0},
            },
            "additionalProperties": False,
        },
    },
    {
        "name": "ai_verdict",
        "description": "Run the MeridianAI World-First orchestrator to decide whether to sense, act safely, or halt.",
        "inputSchema": {
            "type": "object",
            "properties": {
                "observations": {"type": "array"},
                "criterion": {"type": "string", "enum": ["maximin", "minimax_regret"]},
                "budget": {"type": "integer", "minimum": 0},
            },
            "additionalProperties": False,
        },
    },
    {
        "name": "ai_vet_claim",
        "description": "Anti-hallucination gate: verify whether a Boolean claim is certified true, certified false, cautiously true, or ambiguous (split).",
        "inputSchema": {
            "type": "object",
            "properties": {"expr": {}, "observations": {"type": "array"}},
            "required": ["expr"],
            "additionalProperties": False,
        },
    },
    {
        "name": "ai_vet_action",
        "description": "Universal safety gate: check whether an action is 100% safe across all surviving worlds and Pareto-optimal.",
        "inputSchema": {
            "type": "object",
            "properties": {"action": {"type": "string"}, "observations": {"type": "array"}},
            "required": ["action"],
            "additionalProperties": False,
        },
    },
    {
        "name": "world_counterfactual",
        "description": "Evaluate an exact Pearl twin-network counterfactual (Rung 3) via PRISM.",
        "inputSchema": {
            "type": "object",
            "properties": {"evidence": {"type": "object"}, "do": {"type": "object"}, "query": {}},
            "required": ["evidence", "do", "query"],
            "additionalProperties": False,
        },
    },
    {
        "name": "world_control",
        "description": "Synthesize ALL minimum-cost surgical interventions do(...) guaranteeing a goal across every consistent hidden world via PRISM.",
        "inputSchema": {
            "type": "object",
            "properties": {"goal": {}, "evidence": {"type": "object"}},
            "required": ["goal"],
            "additionalProperties": False,
        },
    },
    {
        "name": "world_epistemic",
        "description": "Evaluate exact S5n multi-agent knowledge (K, M, Kw, E, D, C, announce) via VIGIL.",
        "inputSchema": {
            "type": "object",
            "properties": {"formula": {}, "observations": {"type": "array"}},
            "required": ["formula"],
            "additionalProperties": False,
        },
    },
    {
        "name": "world_privacy",
        "description": "Verify whether publicly announcing a message preserves epistemic privacy against an adversary via VIGIL.",
        "inputSchema": {
            "type": "object",
            "properties": {
                "message": {},
                "secret": {},
                "adversary": {"type": "string"},
                "recipient": {"type": "string"},
                "observations": {"type": "array"},
            },
            "required": ["message", "secret", "adversary"],
            "additionalProperties": False,
        },
    },
    {
        "name": "world_temporal",
        "description": "Run exact temporal verification (AG, EF, AF), trap-free synthesis (nu Z) and bisimulation minimization via EPOCH + QUOTIENT.",
        "inputSchema": {
            "type": "object",
            "properties": {"safe": {}, "goal": {}},
            "additionalProperties": False,
        },
    },
    {
        "name": "world_concord",
        "description": "Aggregate multi-agent judgments (Kemeny-Hamming) or rankings (Condorcet, Kemeny-Young, Schulze, manipulation audit) via CONCORD.",
        "inputSchema": {
            "type": "object",
            "properties": {"judges": {}, "voters": {}, "observations": {"type": "array"}},
            "additionalProperties": False,
        },
    },
    {
        "name": "world_quotient",
        "description": "Compute exact redundant atoms, swap symmetries, decision-irrelevance and bisimulation compression via QUOTIENT.",
        "inputSchema": {
            "type": "object",
            "properties": {"query": {}, "observations": {"type": "array"}},
            "additionalProperties": False,
        },
    },
]


def handle_tool(spec: WorldSpec, name: str, args: dict[str, Any]) -> dict[str, Any]:
    if name == "world_describe":
        return {
            "title": spec.title,
            "identity": spec.identity,
            "atoms": list(spec.atoms),
            "hard_rules": list(spec.hard_rules.keys()),
            "questions": list(spec.questions.keys()),
            "probes": {
                k: {"cost": p.cost, "prompt": p.prompt} for k, p in spec.probes.items()
            },
            "actions": [a.name for a in spec.actions],
            "budget": spec.budget,
            "engines_enabled": {
                "rift": True,
                "strata": True,
                "keel": True,
                "parallax": bool(spec.probes),
                "fulcrum": bool(spec.actions),
                "prism": spec.causal_model is not None,
                "umbra": spec.credal_intervals is not None,
                "vigil_epistemic": spec.agent_observations is not None,
                "vigil_game": spec.strategic_game is not None,
                "epoch": spec.temporal_system is not None,
                "concord": bool(spec.council_judges or spec.council_voters),
                "quotient": True,
            },
        }

    if name in ("ai_verdict", "ai_vet_claim", "ai_vet_action"):
        with MeridianAI(spec) as ai:
            for obs in args.get("observations", []):
                ai.ingest_observation(
                    obs["probe"], bool(obs["answer"]), source=obs.get("source", "mcp_caller")
                )
            if name == "ai_verdict":
                return ai.verdict(
                    criterion=args.get("criterion", "minimax_regret"), budget=args.get("budget")
                ).to_dict()
            if name == "ai_vet_claim":
                return ai.verify_claim(args["expr"])
            return ai.vet_action(args["action"])

    with WorldKernel(spec) as kernel:
        for obs in args.get("observations", []):
            kernel.observe(
                obs["probe"], bool(obs["answer"]), source=obs.get("source", "mcp_caller")
            )
        if name == "world_certify":
            return kernel.certify(
                question=args.get("question"),
                criterion=args.get("criterion", "maximin"),
                budget=args.get("budget"),
            )
        if name == "world_counterfactual":
            return kernel.causal_counterfactual(
                evidence=args["evidence"], do=args["do"], query=args["query"]
            )
        if name == "world_control":
            return kernel.causal_control(goal=args["goal"], evidence=args.get("evidence"))
        if name == "world_epistemic":
            return kernel.epistemic_ask(args["formula"])
        if name == "world_privacy":
            return kernel.epistemic_privacy(
                message=args["message"],
                secret=args["secret"],
                adversary=args["adversary"],
                recipient=args.get("recipient"),
            )
        if name == "world_temporal":
            return kernel.temporal_verify(safe=args.get("safe"), goal=args.get("goal"))
        if name == "world_concord":
            return kernel.concord_aggregate(
                judges=args.get("judges"), voters=args.get("voters")
            )
        if name == "world_quotient":
            return kernel.quotient_summary(query=args.get("query"))
    raise ValueError(f"unknown tool: {name}")


def serve_stdio(spec: WorldSpec) -> None:
    for line in sys.stdin:
        line = line.strip()
        if not line:
            continue
        try:
            msg = json.loads(line)
        except json.JSONDecodeError:
            continue
        req_id = msg.get("id")
        method = msg.get("method")
        params = msg.get("params") or {}
        if req_id is None:
            continue
        try:
            if method == "initialize":
                result = {
                    "protocolVersion": PROTOCOL_VERSION,
                    "capabilities": {"tools": {}},
                    "serverInfo": {"name": "meridian-world", "version": "1.0.0"},
                }
            elif method == "tools/list":
                result = {"tools": TOOLS}
            elif method == "tools/call":
                payload = handle_tool(spec, params["name"], params.get("arguments") or {})
                result = {
                    "content": [
                        {"type": "text", "text": json.dumps(payload, indent=2, ensure_ascii=False)}
                    ]
                }
            else:
                raise ValueError(f"unsupported method: {method}")
            resp = {"jsonrpc": "2.0", "id": req_id, "result": result}
        except (ValueError, KeyError, LimitExceeded) as exc:
            resp = {"jsonrpc": "2.0", "id": req_id, "error": {"code": -32602, "message": str(exc)}}
        sys.stdout.write(json.dumps(resp, ensure_ascii=False) + "\n")
        sys.stdout.flush()
