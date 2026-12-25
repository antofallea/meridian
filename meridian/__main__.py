"""CLI for MERIDIAN unified world kernel, MeridianAI orchestrator and stdio MCP server."""

import argparse
import json
from pathlib import Path

from rift import LimitExceeded

from .agent import MeridianAI
from .kernel import WorldKernel, load_world
from .mcp_server import serve_stdio
from .stress_test import run_p_vs_np_stress_test
from .williams_sat import benchmark_williams_3sat


def main():
    parser = argparse.ArgumentParser(
        description="MERIDIAN — World-First AI unifying 11 exact truth engines + soft bridges"
    )
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_cert = sub.add_parser("certify", help="Output the complete 12-engine World Certificate")
    p_cert.add_argument("world", type=Path)
    p_cert.add_argument("--criterion", choices=["maximin", "minimax_regret"], default="maximin")
    p_cert.add_argument("--budget", type=int)
    p_cert.add_argument("--lean", action="store_true", help="Also run AXIOM Lean 4 kernel verification on attached lean_library")
    p_cert.add_argument("--constructive", action="store_true", help="Disallow Classical.choice in Lean 4 verification")

    p_verd = sub.add_parser("verdict", help="Run MeridianAI World-First orchestrator verdict")
    p_verd.add_argument("world", type=Path)
    p_verd.add_argument("--criterion", choices=["maximin", "minimax_regret"], default="minimax_regret")
    p_verd.add_argument("--budget", type=int)

    p_lean = sub.add_parser("lean-audit", help="Run AXIOM Lean 4 infinite-domain proof audit attached to a world")
    p_lean.add_argument("world", type=Path)
    p_lean.add_argument("--constructive", action="store_true")

    p_prove = sub.add_parser("prove", help="Autonomously prove a Lean 4 theorem against a world's lean_library")
    p_prove.add_argument("world", type=Path)
    p_prove.add_argument("--name", required=True)
    p_prove.add_argument("--statement", required=True)
    p_prove.add_argument("--import", dest="imports", action="append", default=[])
    p_prove.add_argument("--open", dest="opens", action="append", default=[])
    p_prove.add_argument("--max-attempts", type=int, default=16)
    p_prove.add_argument("--constructive", action="store_true")

    p_tree = sub.add_parser(
        "tree-prove",
        help="Multi-step Best-First / MCTS (PUCT) Lean 4 tree-search theorem prover",
    )
    p_tree.add_argument("world", type=Path)
    p_tree.add_argument("--name", required=True)
    p_tree.add_argument("--statement", required=True)
    p_tree.add_argument("--mode", choices=["best_first", "mcts"], default="mcts")
    p_tree.add_argument("--import", dest="imports", action="append", default=[])
    p_tree.add_argument("--open", dest="opens", action="append", default=[])
    p_tree.add_argument("--max-expansions", type=int, default=24)
    p_tree.add_argument("--max-depth", type=int, default=8)
    p_tree.add_argument("--branch-factor", type=int, default=8)
    p_tree.add_argument("--nexus-llm", action="store_true")
    p_tree.add_argument("--model", default="qwen3-vl:2b-instruct")
    p_tree.add_argument("--base-url", default="http://127.0.0.1:11434/v1")
    p_tree.add_argument("--backend", choices=["local", "cloud"], default="local")
    p_tree.add_argument("--key-env")
    p_tree.add_argument("--constructive", action="store_true")

    p_st = sub.add_parser("stress-test", help="Run the 12-engine P vs NP strategy stress-test (Williams + GCT + BGS control)")
    p_st.add_argument("world", type=Path)
    p_st.add_argument("--no-lean", action="store_true")
    p_st.add_argument("--no-prover", action="store_true")
    p_st.add_argument("--nexus-llm", action="store_true", help="Route tactic proposals through live NEXUS AI -> local Ollama")
    p_st.add_argument("--ollama-model", default="qwen3-vl:2b-instruct")

    p_wb = sub.add_parser("williams-bench", help="Benchmark the Lean-4-verified Williams clause-branching 3-SAT solver vs 2^n brute force")
    p_wb.add_argument("--vars", type=int, default=16)
    p_wb.add_argument("--trials", type=int, default=12)
    p_wb.add_argument("--seed", type=int, default=42)

    p_mcp = sub.add_parser("mcp", help="Run the zero-dependency stdio MCP server on a world file")
    p_mcp.add_argument("world", type=Path)

    args = parser.parse_args()
    try:
        if args.cmd == "williams-bench":
            print(
                json.dumps(
                    benchmark_williams_3sat(
                        num_vars=args.vars, trials=args.trials, seed=args.seed
                    ),
                    indent=2,
                )
            )
            return

        spec = load_world(args.world)
        if args.cmd == "mcp":
            serve_stdio(spec)
            return

        if args.cmd == "lean-audit":
            with MeridianAI(spec) as ai:
                for obs in spec.raw.get("initial_observations", []):
                    ai.ingest_observation(
                        obs["probe"],
                        bool(obs["answer"]),
                        source=obs.get("source", "initial"),
                    )
                audit = ai.audit_lean_library(constructive=args.constructive)
                print(json.dumps(audit, indent=2, ensure_ascii=False))
                return

        if args.cmd == "stress-test":
            report = run_p_vs_np_stress_test(
                args.world,
                run_lean=not args.no_lean,
                run_prover=not args.no_prover,
                use_nexus_llm=args.nexus_llm,
                ollama_model=args.ollama_model,
            )
            print(json.dumps(report, indent=2, ensure_ascii=False))
            return

        if args.cmd == "tree-prove":
            with MeridianAI(spec) as ai:
                res = ai.tree_prove_lean(
                    args.name,
                    args.statement,
                    mode=args.mode,
                    imports=args.imports,
                    open_namespaces=args.opens,
                    max_expansions=args.max_expansions,
                    max_depth=args.max_depth,
                    branch_factor=args.branch_factor,
                    constructive=args.constructive,
                    use_nexus_llm=args.nexus_llm,
                    model=args.model,
                    base_url=args.base_url,
                    backend=args.backend,
                    key_env=args.key_env,
                )
                print(json.dumps(res, indent=2, ensure_ascii=False))
                return

        if args.cmd == "prove":
            with MeridianAI(spec) as ai:
                res = ai.auto_prove_lean(
                    args.name,
                    args.statement,
                    imports=args.imports,
                    open_namespaces=args.opens,
                    max_attempts=args.max_attempts,
                    constructive=args.constructive,
                )
                print(json.dumps(res, indent=2, ensure_ascii=False))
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
            cert = kernel.certify(
                criterion=args.criterion,
                budget=args.budget,
                include_lean=args.lean,
                lean_constructive=args.constructive,
            )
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
