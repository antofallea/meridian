"""CLI for MERIDIAN unified world kernel, MeridianAI orchestrator and stdio MCP server."""

import argparse
import json
from pathlib import Path

from rift import LimitExceeded

from .agent import MeridianAI
from .kernel import WorldKernel, load_world
from .mcp_server import serve_stdio


def main():
    parser = argparse.ArgumentParser(
        description="MERIDIAN — World-First AI unifying 11 exact truth engines + soft bridges"
    )
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_cert = sub.add_parser("certify", help="Output the complete 11-engine World Certificate")
    p_cert.add_argument("world", type=Path)
    p_cert.add_argument("--criterion", choices=["maximin", "minimax_regret"], default="maximin")
    p_cert.add_argument("--budget", type=int)

    p_verd = sub.add_parser("verdict", help="Run MeridianAI World-First orchestrator verdict")
    p_verd.add_argument("world", type=Path)
    p_verd.add_argument("--criterion", choices=["maximin", "minimax_regret"], default="minimax_regret")
    p_verd.add_argument("--budget", type=int)

    p_mcp = sub.add_parser("mcp", help="Run the zero-dependency stdio MCP server on a world file")
    p_mcp.add_argument("world", type=Path)

    args = parser.parse_args()
    try:
        spec = load_world(args.world)
        if args.cmd == "mcp":
            serve_stdio(spec)
            return

        if args.cmd == "verdict":
            with MeridianAI(spec) as ai:
                for obs in spec.raw.get("initial_observations", []):
                    ai.ingest_observation(
                        obs["probe"],
                        bool(obs["answer"]),
                        source=obs.get("source", "initial"),
                    )
                v = ai.verdict(criterion=args.criterion, budget=args.budget)
                print(json.dumps(v.to_dict(), indent=2, ensure_ascii=False))
                return

        with WorldKernel(spec) as kernel:
            for obs in spec.raw.get("initial_observations", []):
                kernel.observe(
                    obs["probe"],
                    bool(obs["answer"]),
                    source=obs.get("source", "initial"),
                )
            cert = kernel.certify(criterion=args.criterion, budget=args.budget)
            if spec.causal_model is not None and "causal_checks" in spec.raw:
                cert["causal"] = {}
                for cname, cspec in spec.raw["causal_checks"].items():
                    if cspec["type"] == "counterfactual":
                        cert["causal"][cname] = kernel.causal_counterfactual(
                            evidence=cspec["evidence"], do=cspec["do"], query=cspec["query"]
                        )
                    elif cspec["type"] == "control":
                        cert["causal"][cname] = kernel.causal_control(
                            goal=cspec["goal"], evidence=cspec.get("evidence")
                        )
                    elif cspec["type"] == "actual_cause":
                        cert["causal"][cname] = kernel.causal_actual_cause(
                            evidence=cspec["evidence"],
                            cause_var=cspec["cause_var"],
                            outcome=cspec["outcome"],
                        )
            print(json.dumps(cert, indent=2, ensure_ascii=False))
    except (ValueError, KeyError, LimitExceeded, OSError, RecursionError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
