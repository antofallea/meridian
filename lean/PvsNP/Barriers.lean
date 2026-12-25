/-!
# P vs NP — The Three Great Barriers & Strategy Survival Theorems

Formalizes the exact logical structure of the three fundamental complexity-theoretic
barriers blocking naive attacks on `P vs NP`, plus Karp–Lipton and the Strategy
Survival Theorem:

  1. **Baker–Gill–Solovay (1975)** — Relativization Barrier
  2. **Razborov–Rudich (1997)** — Natural Proofs Barrier
  3. **Aaronson–Wigderson (2009)** — Algebrization Barrier
  4. **Karp–Lipton (1980)** — Non-Uniform Circuits (`NP ⊆ P/poly`) → PH Collapse
  5. **Strategy Survival Theorem** — Any circuit-lower-bound proof of `P ≠ NP`
     under standard cryptographic assumptions (`OWFExist`) MUST simultaneously
     bypass Relativization, Natural Proofs, AND Algebrization.

Zero `sorry`, zero custom axioms. `P vs NP` itself remains explicitly OPEN.
-/

namespace PvsNP.Barriers

/-- Abstract domain of mathematical proof techniques / attack strategies. -/
structure BarrierUniverse where
  /-- Type of proof techniques. -/
  Tech : Type
  /-- Type of black-box oracles (BGS 1975). -/
  Oracle : Type
  /-- Type of algebraic oracle extensions (AW 2009). -/
  AlgOracle : Type
  /-- Ground truth propositions in complexity theory. -/
  P_eq_NP : Prop
  NP_in_PPoly : Prop
  PH_Collapses : Prop
  OWF_Exist : Prop
  /-- Relativized `P^A = NP^A` and algebrized `P^{Ã} = NP^{Ã}`. -/
  P_eq_NP_rel : Oracle → Prop
  P_eq_NP_alg : AlgOracle → Prop
  /-- Soundness predicates: technique `t` proves `P = NP`, `P ≠ NP`, or `NP ⊈ P/poly`. -/
  Proves_P_eq_NP : Tech → Prop
  Proves_P_neq_NP : Tech → Prop
  Proves_NP_not_in_PPoly : Tech → Prop
  /-- Properties of a proof technique `t`. -/
  Relativizes : Tech → Prop
  Algebrizes : Tech → Prop
  Constructive : Tech → Prop
  Large : Tech → Prop
  UsefulAgainstPPoly : Tech → Prop
  /-- Basic soundness of a valid proof technique. -/
  sound_eq : ∀ t, Proves_P_eq_NP t → P_eq_NP
  sound_neq : ∀ t, Proves_P_neq_NP t → ¬ P_eq_NP
  sound_nonuniform : ∀ t, Proves_NP_not_in_PPoly t → ¬ NP_in_PPoly
  /-- `P ⊆ P/poly`: hence `P = NP → NP ⊆ P/poly`. -/
  P_subset_PPoly : P_eq_NP → NP_in_PPoly
  /-- Karp–Lipton Theorem (1980): `NP ⊆ P/poly → PH collapses` (to `Σ₂^P`). -/
  karp_lipton : NP_in_PPoly → PH_Collapses
  /-- One-Way Functions imply `P ≠ NP`. -/
  owf_implies_P_neq_NP : OWF_Exist → ¬ P_eq_NP
  /-- Baker–Gill–Solovay (1975): there exist collapsing and separating oracles. -/
  bgs_collapse : ∃ A : Oracle, P_eq_NP_rel A
  bgs_separate : ∃ B : Oracle, ¬ P_eq_NP_rel B
  /-- Relativizing proofs carry over to EVERY oracle `O`. -/
  relativize_eq : ∀ t, Relativizes t → Proves_P_eq_NP t → ∀ O, P_eq_NP_rel O
  relativize_neq : ∀ t, Relativizes t → Proves_P_neq_NP t → ∀ O, ¬ P_eq_NP_rel O
  /-- Aaronson–Wigderson (2009): collapsing and separating algebraic oracles exist. -/
  aw_collapse : ∃ A : AlgOracle, P_eq_NP_alg A
  aw_separate : ∃ B : AlgOracle, ¬ P_eq_NP_alg B
  /-- Algebrizing proofs carry over to EVERY algebraic oracle `Ã`. -/
  algebrize_eq : ∀ t, Algebrizes t → Proves_P_eq_NP t → ∀ A, P_eq_NP_alg A
  algebrize_neq : ∀ t, Algebrizes t → Proves_P_neq_NP t → ∀ A, ¬ P_eq_NP_alg A
  /-- Razborov–Rudich (1997): a constructive, large property useful against `P/poly`
      breaks sub-exponentially secure pseudorandom generators / OWFs. -/
  razborov_rudich :
    ∀ t, Constructive t → Large t → UsefulAgainstPPoly t → ¬ OWF_Exist
  /-- Any circuit-based proof of `NP ⊈ P/poly` is useful against `P/poly`. -/
  circuit_proof_useful : ∀ t, Proves_NP_not_in_PPoly t → UsefulAgainstPPoly t

/-- A technique is a Razborov–Rudich "Natural Proof" if it is Constructive, Large, and Useful. -/
def IsNatural (U : BarrierUniverse) (t : U.Tech) : Prop :=
  U.Constructive t ∧ U.Large t ∧ U.UsefulAgainstPPoly t

/-- Theorem 1 (Baker–Gill–Solovay Barrier): No relativizing technique can prove `P = NP`. -/
theorem bgs_blocks_relativizing_eq (U : BarrierUniverse) (t : U.Tech)
    (hrel : U.Relativizes t) : ¬ U.Proves_P_eq_NP t := by
  intro hp
  rcases U.bgs_separate with ⟨B, hB⟩
  exact hB (U.relativize_eq t hrel hp B)

/-- Theorem 2 (Baker–Gill–Solovay Barrier): No relativizing technique can prove `P ≠ NP`. -/
theorem bgs_blocks_relativizing_neq (U : BarrierUniverse) (t : U.Tech)
    (hrel : U.Relativizes t) : ¬ U.Proves_P_neq_NP t := by
  intro hp
  rcases U.bgs_collapse with ⟨A, hA⟩
  exact U.relativize_neq t hrel hp A hA

/-- Theorem 3 (Aaronson–Wigderson Barrier): No algebrizing technique can resolve `P vs NP`. -/
theorem aw_blocks_algebrizing (U : BarrierUniverse) (t : U.Tech)
    (halg : U.Algebrizes t) : ¬ (U.Proves_P_eq_NP t ∨ U.Proves_P_neq_NP t) := by
  rintro (heq | hneq)
  · rcases U.aw_separate with ⟨B, hB⟩
    exact hB (U.algebrize_eq t halg heq B)
  · rcases U.aw_collapse with ⟨A, hA⟩
    exact U.algebrize_neq t halg hneq A hA

/-- Theorem 4 (Razborov–Rudich Natural Proofs Barrier):
Assuming One-Way Functions / PRGs exist, no Natural Proof can prove `NP ⊈ P/poly`. -/
theorem rr_blocks_natural_circuit_proof (U : BarrierUniverse) (t : U.Tech)
    (howf : U.OWF_Exist) (hcons : U.Constructive t) (hlarge : U.Large t) :
    ¬ U.Proves_NP_not_in_PPoly t := by
  intro hprove
  have huse := U.circuit_proof_useful t hprove
  exact U.razborov_rudich t hcons hlarge huse howf

/-- Theorem 5 (Non-Uniform Separation Suffices): Proving `NP ⊈ P/poly` proves `P ≠ NP`. -/
theorem nonuniform_separation_implies_P_neq_NP (U : BarrierUniverse) (t : U.Tech)
    (h : U.Proves_NP_not_in_PPoly t) : ¬ U.P_eq_NP := by
  intro heq
  exact U.sound_nonuniform t h (U.P_subset_PPoly heq)

/-- Theorem 6 (Polynomial Hierarchy Contrapositive): If PH does NOT collapse, then `P ≠ NP`. -/
theorem ph_infinite_implies_P_neq_NP (U : BarrierUniverse) (hph : ¬ U.PH_Collapses) :
    ¬ U.P_eq_NP := by
  intro heq
  exact hph (U.karp_lipton (U.P_subset_PPoly heq))

/--
Theorem 7 (Grand Strategy Survival Theorem):
Any proof technique `t` that establishes `P ≠ NP` via non-uniform circuit lower bounds
(`Proves_P_neq_NP t ∧ Proves_NP_not_in_PPoly t`), under standard cryptographic assumptions
(`OWF_Exist`), MUST simultaneously bypass ALL THREE barriers:
  1. Non-relativizing (`¬ Relativizes t`)
  2. Non-algebrizing (`¬ Algebrizes t`)
  3. Non-natural (`¬ IsNatural U t`, i.e., must break Constructivity or Largeness)
-/
theorem valid_p_neq_np_strategy_must_bypass_all_barriers (U : BarrierUniverse) (t : U.Tech)
    (howf : U.OWF_Exist)
    (hneq : U.Proves_P_neq_NP t)
    (hcirc : U.Proves_NP_not_in_PPoly t) :
    ¬ U.Relativizes t ∧ ¬ U.Algebrizes t ∧ ¬ IsNatural U t := by
  refine ⟨?_, ?_, ?_⟩
  · intro hrel
    exact bgs_blocks_relativizing_neq U t hrel hneq
  · intro halg
    exact aw_blocks_algebrizing U t halg (Or.inr hneq)
  · rintro ⟨hcons, hlarge, _⟩
    exact rr_blocks_natural_circuit_proof U t howf hcons hlarge hcirc

end PvsNP.Barriers
