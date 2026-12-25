"""AXIOM — Exact Lean 4 Infinite-Domain Proof Bridge for MERIDIAN.

Enforces Truth Invariant #13 (Infinite-Domain Kernel Soundness):
  - Runs the real Lean 4 type-checker kernel on formal proofs.
  - Audits `#print axioms` for every claimed theorem.
  - Strictly rejects `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`,
    or any unauthorized custom axioms.
  - Bridges verified infinite-domain theorems into MERIDIAN's finite world
    engines (STRATA/RIFT/KEEL) and emits typed Lean 4 proof obligations for
    unresolved `AMBIGUOUS_SPLIT` claims.
"""

from .bridge import (
    CONSTRUCTIVE_AXIOMS,
    FORBIDDEN_AXIOMS,
    STANDARD_AXIOMS,
    LeanBridge,
    LeanDiagnostic,
    LeanVerificationReport,
    TheoremCertificate,
    audit_proof_strategy,
    discover_theorems,
    emit_obligation,
    to_meridian_observations,
)
from .prover import (
    AxiomProver,
    LemmaMemory,
    ProofAttempt,
    ProofObligation,
    ProverResult,
    extract_lean_tactics,
    make_nexus_llm_proposer,
    nexus_propose_tactic_async,
)
from .tree_prover import (
    ParsedGoal,
    SearchNode,
    StepCandidate,
    StepPolicyFn,
    TacticStateResult,
    TreeSearchProver,
    TreeSearchResult,
    extract_step_candidates,
    goal_aware_step_policy,
    inspect_tactic_state,
    make_nexus_step_policy,
    parse_unsolved_goals,
)

__all__ = [
    "CONSTRUCTIVE_AXIOMS",
    "FORBIDDEN_AXIOMS",
    "STANDARD_AXIOMS",
    "AxiomProver",
    "LeanBridge",
    "LeanDiagnostic",
    "LeanVerificationReport",
    "LemmaMemory",
    "ParsedGoal",
    "ProofAttempt",
    "ProofObligation",
    "ProverResult",
    "SearchNode",
    "StepCandidate",
    "StepPolicyFn",
    "TacticStateResult",
    "TheoremCertificate",
    "TreeSearchProver",
    "TreeSearchResult",
    "audit_proof_strategy",
    "discover_theorems",
    "emit_obligation",
    "extract_lean_tactics",
    "extract_step_candidates",
    "goal_aware_step_policy",
    "inspect_tactic_state",
    "make_nexus_llm_proposer",
    "make_nexus_step_policy",
    "nexus_propose_tactic_async",
    "parse_unsolved_goals",
    "to_meridian_observations",
]
