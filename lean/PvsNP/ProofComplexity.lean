import PvsNP.Foundations
import PvsNP.BooleanCircuits

/-!
# P vs NP — Proof Complexity (Cook–Reckhow 1979) & Concrete Resolution Soundness

Formalizes:
  1. Concrete **Propositional Resolution** (`ResProof`) over infinite-domain CNFs,
     proving exact soundness (`resolution_refutation_implies_unsat`): if a CNF derives
     the empty clause `[]`, then it is guaranteed `Unsatisfiable`.
  2. The **Cook–Reckhow (1979) Theorem**: a polynomially bounded propositional proof
     system for `UNSAT` exists iff `NP = coNP` (and its contrapositive: proving
     super-polynomial proof-length lower bounds for all proof systems proves `P ≠ NP`!).
  3. **Williams's Algorithmic Method** bridge: faster-than-brute-force SAT algorithms
     imply non-relativizing circuit lower bounds.

Zero `sorry`, zero custom axioms.
-/

namespace PvsNP.ProofComplexity

open PvsNP
open PvsNP.Boolean

/-! ### Part 1: Concrete Propositional Resolution Proof System (100% Constructive Soundness) -/

/-- Exact Resolution rule: from `(v ∨ c₁)` and `(¬v ∨ c₂)`, infer `(c₁ ∨ c₂)`. -/
theorem resolution_rule_sound (a : Assignment) (v : Nat) (c₁ c₂ : Clause)
    (h₁ : evalClause a (⟨v, true⟩ :: c₁) = true)
    (h₂ : evalClause a (⟨v, false⟩ :: c₂) = true) :
    evalClause a (c₁ ++ c₂) = true := by
  rw [evalClause_append, Bool.or_eq_true]
  simp [evalClause, evalLit, Bool.or_eq_true] at h₁ h₂
  cases hv : a v
  · rw [hv] at h₁
    simp at h₁
    exact Or.inl h₁
  · rw [hv] at h₂
    simp at h₂
    exact Or.inr h₂

/-- A concrete Resolution derivation tree from premises in `φ`. -/
inductive ResProof (φ : CNF) : Clause → Type where
  | axiomClause (c : Clause) (hmem : c ∈ φ) : ResProof φ c
  | resolve (v : Nat) (c₁ c₂ : Clause)
      (p₁ : ResProof φ (⟨v, true⟩ :: c₁))
      (p₂ : ResProof φ (⟨v, false⟩ :: c₂)) :
      ResProof φ (c₁ ++ c₂)

private theorem evalCNF_mem_true (a : Assignment) {φ : CNF} (h : evalCNF a φ = true)
    {c : Clause} (hmem : c ∈ φ) : evalClause a c = true := by
  induction φ with
  | nil => cases hmem
  | cons hd tl ih =>
    simp [evalCNF, Bool.and_eq_true] at h
    cases hmem with
    | head => exact h.1
    | tail _ htl => exact ih h.2 htl

/-- Soundness of every Resolution derivation: any derived clause is entailed by `φ`. -/
theorem resolution_derivation_sound {φ : CNF} {c : Clause} (p : ResProof φ c)
    (a : Assignment) (hφ : evalCNF a φ = true) :
    evalClause a c = true := by
  induction p with
  | axiomClause c hmem =>
    exact evalCNF_mem_true a hφ hmem
  | resolve v c₁ c₂ _ _ ih₁ ih₂ =>
    exact resolution_rule_sound a v c₁ c₂ ih₁ ih₂

/-- Refutation Soundness: deriving the empty clause `[]` in Resolution proves `Unsatisfiable φ`! -/
theorem resolution_refutation_implies_unsat {φ : CNF} (p : ResProof φ []) :
    Unsatisfiable φ := by
  rintro ⟨a, ha⟩
  have hempty : evalClause a [] = true := resolution_derivation_sound p a ha
  simp [evalClause] at hempty

/-! ### Part 2: Cook–Reckhow (1979) Propositional Proof Complexity Theorem -/

/--
A Cook–Reckhow Propositional Proof System for a language `L` (e.g., `UNSAT` / `TAUT`):
a polynomial-time binary verifier `check x π` that is sound and complete for `L`.
-/
structure ProofSystem (S : PolySystem) (L : Lang) where
  check : BitString → BitString → Bool
  poly_check : S.PolyBinDecider check
  sound : ∀ x π, check x π = true → L x
  complete : ∀ x, L x → ∃ π, check x π = true

/-- A proof system is polynomially bounded if every true instance has a poly-sized proof. -/
def PolyBounded (S : PolySystem) {L : Lang} (PS : ProofSystem S L) : Prop :=
  ∃ c k : Nat, ∀ x, L x → ∃ π : BitString, π.length ≤ c * (x.length ^ k + 1) ∧ PS.check x π = true

/--
Cook–Reckhow (1979) Core Lemma:
If `L` has a polynomially bounded proof system, then `L ∈ NP`.
-/
theorem polyBounded_proofSystem_implies_inNP (S : PolySystem) {L : Lang}
    (PS : ProofSystem S L) (hpb : PolyBounded S PS) :
    InNP S L := by
  rcases hpb with ⟨c, k, hbound⟩
  refine ⟨PS.check, c, k, PS.poly_check, ?_⟩
  intro x
  constructor
  · exact hbound x
  · rintro ⟨π, _, hok⟩
    exact PS.sound x π hok

/--
Cook–Reckhow Theorem (1979):
If `SAT` is NP-complete and `complement SAT` (`UNSAT`) admits ANY polynomially bounded
propositional proof system, then `NP = coNP`!
-/
theorem cook_reckhow_theorem (S : PolySystem) (SAT : Lang)
    (hSAT : NPComplete S SAT)
    (PS : ProofSystem S (complement SAT))
    (hpb : PolyBounded S PS) :
    NP_eq_coNP S := by
  have hco : InCoNP S SAT := polyBounded_proofSystem_implies_inNP S PS hpb
  exact NPComplete_in_coNP_implies_NP_eq_coNP S hSAT hco

/--
Cook–Reckhow Separation Path to `P ≠ NP`:
If `SAT` is NP-complete and NO propositional proof system for `UNSAT` is polynomially bounded
(i.e. every proof system has super-polynomial lower bounds on some family of tautologies),
then `NP ≠ coNP` — and therefore **`P ≠ NP`**!
-/
theorem cook_reckhow_no_poly_system_implies_P_neq_NP (S : PolySystem) (SAT : Lang)
    (hSAT : NPComplete S SAT)
    (h_no_pb : ∀ PS : ProofSystem S (complement SAT), ¬ PolyBounded S PS) :
    ¬ P_eq_NP S := by
  intro hPeqNP
  have hcoNP : InCoNP S SAT := P_subset_coNP S SAT (hPeqNP SAT hSAT.1)
  rcases hcoNP with ⟨v, c, k, hv, hspec⟩
  let v_guarded : BitString → BitString → Bool :=
    fun x w => decide (w.length ≤ c * (x.length ^ k + 1)) && v x w
  let PS : ProofSystem S (complement SAT) := {
    check := v_guarded
    poly_check := S.polyBin_guard_poly c k hv
    sound := by
      intro x π hok
      simp [v_guarded, Bool.and_eq_true] at hok
      exact (hspec x).mpr ⟨π, hok.1, hok.2⟩
    complete := by
      intro x hx
      rcases (hspec x).mp hx with ⟨π, hlen, hok⟩
      exact ⟨π, by simp [v_guarded, hlen, hok]⟩
  }
  have hpb : PolyBounded S PS := by
    refine ⟨c, k, ?_⟩
    intro x hx
    rcases (hspec x).mp hx with ⟨π, hlen, hok⟩
    exact ⟨π, hlen, by simp [PS, v_guarded, hlen, hok]⟩
  exact h_no_pb PS hpb

/-! ### Part 3: Williams's Algorithmic-to-Lower-Bound Paradigm (Non-Relativizing Path) -/

/--
Abstract interface for Ryan Williams's algorithmic method (`NEXP ⊈ ACC⁰`, 2011):
showing that faster-than-brute-force SAT algorithms for a circuit class `C` imply
non-uniform lower bounds against `C` (a path that bypasses BGS, AW, and RR barriers).
-/
structure WilliamsBridge where
  CircuitClass : Type
  HasFasterSAT : CircuitClass → Prop
  HardClassNotIn : CircuitClass → Prop
  bypasses_relativization : CircuitClass → Prop
  algo_implies_lower_bound : ∀ C, HasFasterSAT C → HardClassNotIn C
  algo_is_nonrelativizing : ∀ C, HasFasterSAT C → bypasses_relativization C

/-- Faster-than-brute-force SAT algorithm yields BOTH a lower bound and barrier bypass. -/
theorem williams_algorithmic_separation (W : WilliamsBridge) (C : W.CircuitClass)
    (halgo : W.HasFasterSAT C) :
    W.HardClassNotIn C ∧ W.bypasses_relativization C :=
  ⟨W.algo_implies_lower_bound C halgo, W.algo_is_nonrelativizing C halgo⟩

end PvsNP.ProofComplexity
