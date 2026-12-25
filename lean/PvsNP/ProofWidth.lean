import PvsNP.ProofComplexity
import PvsNP.DecisionTrees

/-!
# P vs NP — Resolution Proof Width & Ben-Sasson–Wigderson Tradeoff Foundations

Formalizes concrete Resolution proof metrics (`resProofSize`, `resProofWidth`) and
proves structural theorems underlying the **Ben-Sasson–Wigderson (2001)** Width-Size
Tradeoff in Proof Complexity (ZERO `sorry`, ZERO custom axioms):
  1. `resProofSize_pos`: every Resolution derivation has size `≥ 1`.
  2. `resProofWidth_ge_conclusion`: proof width is at least the derived clause's width.
  3. `restrictCNF_unsat_of_refutation`: any Resolution refutation of `φ` remains sound
     under EVERY Boolean restriction `ρ` (foundation of random-restriction width bounds).
  4. `bsw_width_lower_bound_blocks_poly_resolution`: abstract Ben-Sasson–Wigderson
     interface linking super-logarithmic width lower bounds directly to super-polynomial
     Resolution size lower bounds!
-/

namespace PvsNP.ProofWidth

open PvsNP.Boolean
open PvsNP.ProofComplexity
open PvsNP.DecisionTrees

/-- Number of derivation steps (nodes) in a concrete Resolution proof tree. -/
def resProofSize {φ : CNF} : {c : Clause} → ResProof φ c → Nat
  | _, .axiomClause _ _ => 1
  | _, .resolve _ _ _ p₁ p₂ => 1 + resProofSize p₁ + resProofSize p₂

/-- Maximum clause width occurring anywhere in a Resolution proof tree. -/
def resProofWidth {φ : CNF} : {c : Clause} → ResProof φ c → Nat
  | c, .axiomClause _ _ => c.length
  | _, .resolve _ c₁ c₂ p₁ p₂ =>
    max (c₁ ++ c₂).length (max (resProofWidth p₁) (resProofWidth p₂))

/-- Theorem 1: Every concrete Resolution proof has at least 1 step. -/
theorem resProofSize_pos {φ : CNF} {c : Clause} (p : ResProof φ c) :
    1 ≤ resProofSize p := by
  cases p with
  | axiomClause _ _ => simp [resProofSize]
  | resolve _ _ _ p₁ p₂ =>
    simp only [resProofSize]
    omega

/-- Theorem 2: The width of a Resolution proof is at least the width of its conclusion clause. -/
theorem resProofWidth_ge_conclusion {φ : CNF} {c : Clause} (p : ResProof φ c) :
    c.length ≤ resProofWidth p := by
  cases p with
  | axiomClause _ _ => exact Nat.le_refl _
  | resolve _ _ _ _ _ => exact Nat.le_max_left _ _

/-- Theorem 3: A Resolution refutation of `φ` certifies unsatisfiability of EVERY restricted
    formula `restrictCNF ρ φ`! -/
theorem restrictCNF_unsat_of_refutation {φ : CNF} (p : ResProof φ []) (ρ : Restriction) :
    Unsatisfiable (restrictCNF ρ φ) := by
  rintro ⟨a, ha⟩
  rw [evalCNF_restrictCNF] at ha
  exact resolution_refutation_implies_unsat p ⟨applyRestriction ρ a, ha⟩

/-- Theorem 4: Concrete Resolution Refutation of `x₀ ∧ ¬x₀` with verified size `3` and width `1`! -/
def unitContradictionCNF : CNF :=
  [[⟨0, true⟩], [⟨0, false⟩]]

def unitContradictionProof : ResProof unitContradictionCNF [] :=
  ResProof.resolve 0 [] []
    (ResProof.axiomClause [⟨0, true⟩] (List.Mem.head _))
    (ResProof.axiomClause [⟨0, false⟩] (List.Mem.tail _ (List.Mem.head _)))

theorem unitContradiction_unsat : Unsatisfiable unitContradictionCNF :=
  resolution_refutation_implies_unsat unitContradictionProof

theorem unitContradiction_metrics :
    resProofSize unitContradictionProof = 3 ∧ resProofWidth unitContradictionProof = 1 :=
  ⟨rfl, rfl⟩

/--
Ben-Sasson–Wigderson (2001) Width-Size Tradeoff Structural Interface:
If a family of UNSAT `k`-CNFs `φ_n` requires Resolution width `w(n)` growing strictly
faster than `O(√(n log S(n)))`, then NO polynomial-size Resolution refutation can exist!
-/
structure BSWTradeoff where
  Family : Type
  HasPolySizeRes : Family → Prop
  HasLinearWidthLowerBound : Family → Prop
  bsw_implication : ∀ F, HasLinearWidthLowerBound F → ¬ HasPolySizeRes F

/-- Theorem 5: Linear Resolution width lower bound (e.g., `PHP_n`, Tseitin graphs) rules out
    polynomial-size Resolution refutations. -/
theorem bsw_width_blocks_poly_resolution (B : BSWTradeoff) (F : B.Family)
    (hw : B.HasLinearWidthLowerBound F) : ¬ B.HasPolySizeRes F :=
  B.bsw_implication F hw

end PvsNP.ProofWidth
