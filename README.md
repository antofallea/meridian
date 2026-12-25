# MERIDIAN

<p align="left">
  <a href="https://github.com/antofallea/meridian/actions/workflows/checks.yml">
    <img src="https://img.shields.io/github/actions/workflow/status/antofallea/meridian/checks.yml?style=for-the-badge&label=CI&logo=githubactions" alt="CI" />
  </a>
  <img src="https://img.shields.io/badge/Python-3.11+-3776AB?style=for-the-badge&logo=python&logoColor=white" alt="Python 3.11+" />
  <img src="https://img.shields.io/badge/Core_Deps-Zero_(Stdlib_%2B_RIFT_Stack)-00c835?style=for-the-badge" alt="Zero Third-Party Core Dependencies" />
  <img src="https://img.shields.io/badge/Truth_Engines-12_Exact_Modules_(incl._Lean_4)-7c3aed?style=for-the-badge" alt="12 Exact Truth Engines" />
  <img src="https://img.shields.io/badge/MCP-Stdio_Server_(17_Tools)-0ea5e9?style=for-the-badge&logo=modelcontextprotocol&logoColor=white" alt="MCP Server" />
  <img src="https://img.shields.io/badge/Lean_4_Corpus-92_Verified_Theorems-7c3aed?style=for-the-badge&logo=lean&logoColor=white" alt="92 Lean 4 Verified Theorems" />
  <img src="https://img.shields.io/badge/License-MIT-22c55e?style=for-the-badge" alt="MIT License" />
</p>

[![Indexed on TensorBlock MCP Index](https://mcp-index.tensorblock.co/v1/servers/github-antofallea-meridian-2f262477/badge.svg)](https://www.tensorblock.co/mcp/servers/github-antofallea-meridian-2f262477)
[![Listed in Awesome MCP Servers](https://sagargupta.online/awesome-mcp-servers/badge.svg)](https://sagargupta.online/awesome-mcp-servers/?q=MERIDIAN)

<p align="left">
  <a href="https://github.com/TensorBlock/awesome-mcp-servers/pull/12455">
    <img src="https://img.shields.io/badge/Listed_In-TensorBlock_Awesome_MCP-7c3aed?style=flat-square&logo=awesomelists&logoColor=white" alt="TensorBlock awesome-mcp-servers" />
  </a>
  <a href="https://github.com/abordage/awesome-mcp/pull/526">
    <img src="https://img.shields.io/badge/Listed_In-abordage_Awesome_MCP-0ea5e9?style=flat-square&logo=awesomelists&logoColor=white" alt="abordage awesome-mcp" />
  </a>
  <a href="https://github.com/Sagargupta16/awesome-mcp-servers/pull/1821">
    <img src="https://img.shields.io/badge/Listed_In-Sagargupta16_Awesome_MCP-10b981?style=flat-square&logo=awesomelists&logoColor=white" alt="Sagargupta16 awesome-mcp-servers" />
  </a>
</p>

**A World-First AI kernel uniting 12 exact mathematical & formal truth engines (including a live Lean 4 infinite-domain proof bridge) with soft memory, identity, and LLM routing.**

Instead of letting a statistical model hallucinate over a single implicit world, **MERIDIAN** compiles an explicit, verifiable world of truths, conflicts, causal laws, credal bounds, multi-agent knowledge, temporal invariants, collective consensus, lossless abstractions, and Lean 4 infinite-domain proofs — emitting a deterministic **`WorldCertificate`** and hard **Anti-Hallucination / Safety / Privacy / Formal-Proof Gates** (`MeridianAI`) that constrain any LLM or [NEXUS AI](https://github.com/antofallea/nexus-ai) route.

[Complete 16-Module Architecture & 13 Truth Invariants](WORLD_ARCHITECTURE.md)

---

## The 12 Exact Symbolic & Formal Engines Merged Here

Built cleanly on top of the sibling [RIFT](https://github.com/antofallea/rift), [PARALLAX](https://github.com/antofallea/parallax), and [STRATA](https://github.com/antofallea/strata) stack (zero third-party runtime dependencies):

| Module | Core Question | Exact Mathematical Guarantee |
|---|---|---|
| **RIFT** *(upstream)* | What remains true in *every* consistent world? | Exact ROBDD, world counts, closest opposing pair, irreducible core |
| **STRATA** *(upstream)* | How do we branch and retract observations cleanly? | Append-only SQLite ledger, forks, atomic retractions, diffs |
| **PARALLAX** *(upstream)* | Which measurement resolves a Boolean question cheapest? | Adaptive minimax sensing or `unobservable` blind-pair proof |
| **KEEL** | When evidence contradicts itself, what is the cheapest repair and what survives *all* optimal repairs? | All-MUS & All-MCS via ROBDD hitting-set duality, weighted MaxSAT, AGM revision, cautious paraconsistent truth |
| **FULCRUM** | Which action is 100% safe and optimal, and when does sensing have positive Value of Information? | Universal `safe_if`, Wald Maximin, Savage Minimax-Regret on ROBDD, Pareto frontier, Sense-Then-Act DP |
| **PRISM** | What changes under `do(X)` vs `observe(X)`, and what minimal intervention guarantees a goal? | Boolean SCMs on ROBDD, Pearl Twin-Network counterfactuals (Rung 3), Halpern-Pearl actual causation, minimal guaranteed control |
| **UMBRA** | What are the exact probability bounds $[P_{\min}, P_{\max}]$ without faking point priors? | Exact `Fraction` ROBDD WMC, multilinear corner theorem, Epistemic Dilation detection, $\Gamma$-Maximin |
| **VIGIL** | What does each agent know, does a message leak a secret, and what holds against an adversary? | $S5_n$ epistemic logic ($K, M, Kw, E, D, C$, public announcements), non-leak privacy proof, Nash, IESDS, Stackelberg, Security |
| **EPOCH** | What holds *forever* ($AG$), what is the shortest safe plan ($EF$), and which safe states are *traps*? | Exact temporal verification ($AG, EF, AF$), shortest counterexamples, trap-free infinite-horizon synthesis ($\nu Z$) |
| **CONCORD** | How do multiple AIs agree without Majority or Condorcet paradoxes? | $O(|\text{ROBDD}|)$ Kemeny-Hamming judgment aggregation, Discursive Paradox detection, Condorcet, Kemeny-Young, Schulze, manipulation audit |
| **QUOTIENT** | How small can a world be compressed without losing *any* relevant truth? | ROBDD existential projection ($\exists H. S$), decision-irrelevance, swap symmetries, strong bisimulation quotient ($M / {\sim}$) |
| **AXIOM** | Does an infinite-domain theorem hold for *all* $n \in \mathbb{N}$ without `sorry` or hidden axioms? | Live Lean 4 kernel bridge, `#print axioms` anti-cheat audit, multi-step **Best-First & MCTS (PUCT) Neural-Symbolic Tree-Search Prover** over `STRATA` + `ChronoWeave` + `NEXUS AI` (local Ollama or cloud Lean prover APIs), **11-module / 92-theorem `PvsNP` library** (concrete **Ben-Sasson–Wigderson Theorem 3.3** Width-Size Tradeoff, Williams faster-than-$2^n$ Clause-Branching `k-SAT`/`Circuit-SAT`, Cook–Levin `Circuit-SAT ≤_p 3-SAT`, exponential `PARITY` depth-2 & decision-tree lower bounds, Restrictions/Switching Lemma foundations, `PHP_n`, Time Hierarchy, Cook–Reckhow, BGS/RR/AW barriers) |
| **MERIDIAN** | How do all 12 engines + soft AI (`ChronoWeave`, `RIS`, `NEXUS AI`) operate as one AI? | `WorldKernel`, `MeridianAI` orchestrator with anti-hallucination/safety/privacy/formal-proof gates, live Soft↔Hard bridges, 17-tool stdio MCP server |

---

## Install & Try it

Install `meridian` and its zero-dependency core stack (`rift`, `parallax`, `strata`):

```sh
pip install \
  git+https://github.com/antofallea/rift.git \
  git+https://github.com/antofallea/parallax.git \
  git+https://github.com/antofallea/strata.git \
  git+https://github.com/antofallea/meridian.git
```

Or run directly from sibling checkouts `rift`, `parallax`, and `strata`:

```sh
export PYTHONPATH=../rift:../parallax:../strata:.
python3 -m meridian verdict examples/abyssal_station.json
python3 -m meridian certify examples/abyssal_station.json --criterion minimax_regret
python3 -m meridian lean-audit examples/p_vs_np_world.json
python3 -m meridian stress-test examples/p_vs_np_world.json
python3 -m meridian williams-bench --vars 16 --trials 12
python3 -m meridian tree-prove examples/p_vs_np_world.json --name swap_and --statement "∀ (A B : Prop), (A ∧ B) → (B ∧ A)" --mode mcts
python3 -m axiom verify lean/
python3 -m unittest discover -s tests -v
```

Run individual truth engines directly:

```sh
python3 -m keel examples/sonar_conflict.json --ask sender_is_iris
python3 -m fulcrum examples/deep_rescue.json
python3 -m prism examples/reactor_trip.json
python3 -m umbra examples/noisy_sonar_credal.json
python3 -m vigil examples/covert_channel.json
python3 -m epoch examples/airlock_trap.json
python3 -m concord examples/council_paradox.json
python3 -m quotient examples/compressed_airlock.json
```

Run the **live Soft↔Hard bridge test** connecting [ChronoWeave](https://github.com/antofallea/ChronoWeave), [RIS](https://github.com/antofallea/relational-identity-structure), all 11 exact engines, and [NEXUS AI](https://github.com/antofallea/nexus-ai):

```sh
PYTHONPATH=../rift:../parallax:../strata:. ../nexus-ai/.venv/bin/python -m unittest tests/test_live_soft_hard_bridge.py -v
```

---

## MCP Server (stdio — 17 tools)

```json
{
  "mcpServers": {
    "meridian": {
      "command": "meridian",
      "args": ["mcp", "/absolute/path/to/examples/p_vs_np_world.json"]
    }
  }
}
```

Exposed tools: `world_describe`, `world_certify`, `ai_verdict`, `ai_vet_claim`, `ai_vet_action`, `world_counterfactual`, `world_control`, `world_epistemic`, `world_privacy`, `world_temporal`, `world_concord`, `world_quotient`, `lean_verify_proof`, `lean_audit_library`, `lean_emit_obligation`, `lean_auto_prove`, `lean_tree_prove`.

---

## Verification

Every exact engine is exhaustively cross-checked against brute-force truth-table / permutation / game-tree enumeration (over **790+ randomized verification cases** in `tests/`):
- `KEEL`: 150 random weighted bases vs $2^m$ brute force
- `FULCRUM`: 120 random multi-action/multi-probe safety models vs explicit world enumeration
- `PRISM`: 120 random causal DAGs vs $2^{|U|}$ exogenous enumeration + Suzy/Billy preemption
- `UMBRA`: 80 random credal models + 800 continuous interior samples vs $2^n$ rational sums + Seidenfeld-Wasserman dilation
- `VIGIL`: 100 random $S5_n$ Kripke models (axioms $K, T, 4, 5$, hierarchy $C \Rightarrow E \Rightarrow D$) + Muddy Children + One-Time-Pad privacy
- `EPOCH`: 60 random nondeterministic transition systems vs bounded game-tree search
- `CONCORD`: 120 random ROBDD judgment profiles vs $2^n$ brute force + 80 random elections vs $m!$ permutations
- `QUOTIENT`: 100 random ROBDD projections/symmetries + 60 random temporal bisimulation preservation proofs
- `AXIOM`: live Lean 4.16.0 kernel verification across all 11 `lean/PvsNP/` modules (92 verified theorems, 0 `sorry`, 0 custom axioms) + Best-First & MCTS (PUCT) tree-search prover
- `MERIDIAN`: full 12-engine loop, `MeridianAI` gates, 17-tool stdio MCP round-trip, and live `ChronoWeave` + `NEXUS AI` bridge.

## License

MIT — see [LICENSE](LICENSE).
