"""CLI for AXIOM — Exact Lean 4 Formal Proof Bridge."""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from .bridge import CONSTRUCTIVE_AXIOMS, STANDARD_AXIOMS, LeanBridge
from .prover import AxiomProver, ProofObligation
from .tree_prover import TreeSearchProver, make_nexus_step_policy


def main() -> None:
    parser = argparse.ArgumentParser(
        description="AXIOM — Zero-Trust Lean 4 Kernel Proof Verifier & MERIDIAN Bridge"
    )
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_ver = sub.add_parser("verify", help="Verify a Lean 4 file or library directory")
    p_ver.add_argument("target", type=Path, help="Path to a .lean file or Lean library root directory")
    p_ver.add_argument("--root", type=Path, help="Library root directory for resolving imports")
    p_ver.add_argument(
        "--constructive",
        action="store_true",
        help="Disallow Classical.choice (allow only propext and Quot.sound)",
    )
    p_ver.add_argument("--lean-bin", type=Path, help="Explicit path to lean executable")

    p_info = sub.add_parser("info", help="Check whether Lean 4 kernel is installed and print version")
    p_info.add_argument("--lean-bin", type=Path)

    p_prove = sub.add_parser("prove", help="Autonomously prove a Lean 4 theorem obligation (zero-hallucination)")
    p_prove.add_argument("--name", required=True, help="Theorem identifier")
    p_prove.add_argument("--statement", required=True, help="Lean 4 theorem type/statement")
    p_prove.add_argument("--root", type=Path, help="Lean library root directory")
    p_prove.add_argument("--import", dest="imports", action="append", default=[], help="Lean module to import")
    p_prove.add_argument("--open", dest="opens", action="append", default=[], help="Namespace to open")
    p_prove.add_argument("--max-attempts", type=int, default=16)
    p_prove.add_argument("--constructive", action="store_true")
    p_prove.add_argument("--lean-bin", type=Path)

    p_tree = sub.add_parser(
        "tree-prove",
        help="Multi-step Best-First / MCTS (PUCT) Lean 4 tree-search theorem prover",
    )
    p_tree.add_argument("--name", required=True)
    p_tree.add_argument("--statement", required=True)
    p_tree.add_argument("--mode", choices=["best_first", "mcts"], default="mcts")
    p_tree.add_argument("--root", type=Path)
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
    p_tree.add_argument("--lean-bin", type=Path)

    args = parser.parse_args()
    allowed = CONSTRUCTIVE_AXIOMS if getattr(args, "constructive", False) else STANDARD_AXIOMS
    bridge = LeanBridge(lean_bin=args.lean_bin, allowed_axioms=allowed)

    if args.cmd == "info":
        print(
            json.dumps(
                {
                    "available": bridge.available(),
                    "lean_bin": bridge.lean_bin,
                    "version": bridge.version(),
                },
                indent=2,
            )
        )
        return

    if args.cmd == "prove":
        prover = AxiomProver(
            lean_root=args.root,
            lean_bin=args.lean_bin,
            constructive=args.constructive,
        )
        ob = ProofObligation(
            name=args.name,
            statement=args.statement,
            imports=tuple(args.imports),
            open_namespaces=tuple(args.opens),
        )
        res = prover.prove(ob, max_attempts=args.max_attempts)
        print(json.dumps(res.to_dict(), indent=2, ensure_ascii=False))
        if not res.proved:
            sys.exit(1)
        return

    if args.cmd == "tree-prove":
        prover = TreeSearchProver(
            lean_root=args.root,
            lean_bin=args.lean_bin,
            constructive=args.constructive,
        )
        policy = None
        telemetry = None
        if args.nexus_llm:
            policy, telemetry = make_nexus_step_policy(
                model=args.model,
                base_url=args.base_url,
                backend=args.backend,
                key_env=args.key_env,
            )
        ob = ProofObligation(
            name=args.name,
            statement=args.statement,
            imports=tuple(args.imports),
            open_namespaces=tuple(args.opens),
        )
        res = prover.prove(
            ob,
            mode=args.mode,
            max_expansions=args.max_expansions,
            max_depth=args.max_depth,
            branch_factor=args.branch_factor,
            policy=policy,
            neural_telemetry=telemetry,
        )
        print(json.dumps(res.to_dict(), indent=2, ensure_ascii=False))
        if not res.proved:
            sys.exit(1)
        return

    target: Path = args.target.resolve()
    if target.is_dir():
        reports = bridge.verify_library(target)
        payload = {
            "status": "verified" if all(r.verified for r in reports) else "failed",
            "files_checked": len(reports),
            "total_theorems": sum(len(r.theorems) for r in reports),
            "verified_theorems": sum(len(r.verified_theorems) for r in reports),
            "reports": [r.to_dict() for r in reports],
        }
        print(json.dumps(payload, indent=2, ensure_ascii=False))
        if payload["status"] != "verified":
            sys.exit(1)
    else:
        rep = bridge.verify_file(target, root_dir=args.root)
        print(json.dumps(rep.to_dict(), indent=2, ensure_ascii=False))
        if not rep.verified:
            sys.exit(1)


if __name__ == "__main__":
    main()
