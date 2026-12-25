import PvsNP.BooleanCircuits
import PvsNP.CircuitLowerBounds

/-!
# P vs NP — Boolean Restrictions & Decision Trees (Håstad Switching Lemma Foundations)

Formalizes with ZERO `sorry` and ZERO custom axioms:
  1. Concrete partial Boolean **Restrictions** (`Restriction := Nat → Option Bool`),
     literal/clause/CNF simplification under restriction (`restrictCNF`), and exact
     semantic soundness (`evalCNF_restrictCNF`).
  2. Concrete **Decision Trees** (`DecisionTree`), depth (`dtDepth`), leaf count (`dtLeaves`),
     and exact compilation into width-bounded DNF (`dtToDNF`):
       - `dtLeaves_le_two_pow_depth`: every depth-`d` tree has `≤ 2^d` leaves.
       - `dtToDNF_sound`: `evalDNF a (dtToDNF t) = evalDT a t`.
       - `dtToDNF_size_le`: `(dtToDNF t).length ≤ 2 ^ dtDepth t`.
       - `dtToDNF_width_le`: every term in `dtToDNF t` has width `≤ dtDepth t`.
  3. **Exact Decision-Tree Complexity Lower Bound for `PARITY_n`**:
       - `parity_dt_depth_lower_bound`: EVERY decision tree computing `PARITY_n`
         MUST have depth `≥ n` (`D(PARITY_n) ≥ n` for ALL `n : Nat`)!
-/

namespace PvsNP.DecisionTrees

open PvsNP.Boolean
open PvsNP.CircuitLowerBounds

/-! ### Part 1: Partial Boolean Restrictions -/

/-- A partial Boolean restriction fixes some variables to `some b` and leaves others `none` (`*`). -/
abbrev Restriction := Nat → Option Bool

/-- Apply restriction `ρ` to an assignment `a` (fixing variables assigned by `ρ`). -/
def applyRestriction (ρ : Restriction) (a : Assignment) : Assignment :=
  fun i => match ρ i with
    | some b => b
    | none => a i

/-- Restrict a literal under `ρ`: returns `Sum.inl true` (satisfied), `Sum.inl false` (falsified),
    or `Sum.inr l` (still live). -/
def restrictLit (ρ : Restriction) (l : Lit) : Bool ⊕ Lit :=
  match ρ l.var with
  | some b => Sum.inl (if l.pos then b else !b)
  | none => Sum.inr l

/-- Restrict a clause under `ρ`: `none` means clause is ALREADY satisfied (dropped!),
    `some c'` is the narrowed residual clause. -/
def restrictClause (ρ : Restriction) : Clause → Option Clause
  | [] => some []
  | l :: ls =>
    match restrictLit ρ l with
    | Sum.inl true => none
    | Sum.inl false => restrictClause ρ ls
    | Sum.inr l' =>
      match restrictClause ρ ls with
      | none => none
      | some rest => some (l' :: rest)

/-- Restrict a CNF formula under `ρ` (drops satisfied clauses, shrinks residual clauses). -/
def restrictCNF (ρ : Restriction) : CNF → CNF
  | [] => []
  | c :: cs =>
    match restrictClause ρ c with
    | none => restrictCNF ρ cs
    | some c' => c' :: restrictCNF ρ cs

/-- Semantic soundness of `restrictClause`: matches evaluating under `applyRestriction ρ a`. -/
theorem evalClause_restrictClause (ρ : Restriction) (a : Assignment) (c : Clause) :
    (match restrictClause ρ c with
     | none => true
     | some c' => evalClause a c') = evalClause (applyRestriction ρ a) c := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    unfold restrictClause restrictLit
    cases hρ : ρ l.var with
    | none =>
      have hlit : evalLit (applyRestriction ρ a) l = evalLit a l := by
        unfold evalLit applyRestriction
        simp [hρ]
      cases hrc : restrictClause ρ ls with
      | none =>
        rw [hrc] at ih
        simp [evalClause, ← ih]
      | some rest =>
        rw [hrc] at ih
        simp [evalClause, hlit, ih]
    | some b =>
      have hlit : evalLit (applyRestriction ρ a) l = (if l.pos then b else !b) := by
        unfold evalLit applyRestriction
        simp [hρ]
      cases hb : (if l.pos then b else !b)
      · simp [evalClause, hlit, hb, ih]
      · simp [evalClause, hlit, hb]

/-- Semantic soundness of `restrictCNF`: `evalCNF a (restrictCNF ρ φ) = evalCNF (applyRestriction ρ a) φ`. -/
theorem evalCNF_restrictCNF (ρ : Restriction) (a : Assignment) (φ : CNF) :
    evalCNF a (restrictCNF ρ φ) = evalCNF (applyRestriction ρ a) φ := by
  induction φ with
  | nil => rfl
  | cons c cs ih =>
    unfold restrictCNF
    have hc := evalClause_restrictClause ρ a c
    cases hrc : restrictClause ρ c with
    | none =>
      rw [hrc] at hc
      simp [evalCNF, ← hc, ih]
    | some c' =>
      rw [hrc] at hc
      simp [evalCNF, hc, ih]

/-- Restriction never increases clause length. -/
theorem restrictClause_width_le (ρ : Restriction) (c c' : Clause)
    (h : restrictClause ρ c = some c') : c'.length ≤ c.length := by
  induction c generalizing c' with
  | nil =>
    simp [restrictClause] at h
    subst h
    exact Nat.le_refl 0
  | cons l ls ih =>
    unfold restrictClause restrictLit at h
    cases hρ : ρ l.var with
    | none =>
      rw [hρ] at h
      cases hrc : restrictClause ρ ls with
      | none => rw [hrc] at h; cases h
      | some rest =>
        rw [hrc] at h
        have heq : l :: rest = c' := Option.some.inj h
        subst heq
        have hlen := ih rest hrc
        simp
        omega
    | some b =>
      rw [hρ] at h
      dsimp only at h
      cases hb : (if l.pos then b else !b)
      · simp [hb] at h
        have hlen := ih c' h
        simp
        omega
      · simp [hb] at h

/-! ### Part 2: Concrete Decision Trees & Compilation to Narrow DNF -/

/-- A Boolean Decision Tree querying variables `var : Nat`. -/
inductive DecisionTree where
  | leaf (b : Bool)
  | node (var : Nat) (lo hi : DecisionTree)
  deriving Repr

/-- Evaluate a decision tree on assignment `a`. -/
def evalDT (a : Assignment) : DecisionTree → Bool
  | .leaf b => b
  | .node v lo hi => if a v then evalDT a hi else evalDT a lo

/-- Query depth of a decision tree. -/
def dtDepth : DecisionTree → Nat
  | .leaf _ => 0
  | .node _ lo hi => 1 + max (dtDepth lo) (dtDepth hi)

/-- Number of leaves in a decision tree. -/
def dtLeaves : DecisionTree → Nat
  | .leaf _ => 1
  | .node _ lo hi => dtLeaves lo + dtLeaves hi

/-- Every decision tree of depth `d` has at most `2 ^ d` leaves. -/
theorem dtLeaves_le_two_pow_depth (t : DecisionTree) :
    dtLeaves t ≤ 2 ^ dtDepth t := by
  induction t with
  | leaf _ => simp [dtLeaves, dtDepth]
  | node _ lo hi ihlo ihhi =>
    simp only [dtLeaves, dtDepth]
    have h1 : 2 ^ dtDepth lo ≤ 2 ^ max (dtDepth lo) (dtDepth hi) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
    have h2 : 2 ^ dtDepth hi ≤ 2 ^ max (dtDepth lo) (dtDepth hi) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
    have hpow : 2 ^ (1 + max (dtDepth lo) (dtDepth hi)) =
        2 ^ max (dtDepth lo) (dtDepth hi) + 2 ^ max (dtDepth lo) (dtDepth hi) := by
      rw [Nat.add_comm 1, Nat.pow_succ]
      omega
    omega

/-- Compile a Decision Tree into an equivalent DNF (each `true`-leaf produces one term). -/
def dtToDNF : DecisionTree → DNF
  | .leaf false => []
  | .leaf true => [[]]
  | .node v lo hi =>
    (dtToDNF lo).map (⟨v, false⟩ :: ·) ++ (dtToDNF hi).map (⟨v, true⟩ :: ·)

private theorem evalDNF_append (a : Assignment) (d₁ d₂ : DNF) :
    evalDNF a (d₁ ++ d₂) = (evalDNF a d₁ || evalDNF a d₂) := by
  induction d₁ with
  | nil => simp [evalDNF]
  | cons t ts ih => simp [evalDNF, ih, Bool.or_assoc]

private theorem evalDNF_map_cons (a : Assignment) (l : Lit) (d : DNF) :
    evalDNF a (d.map (l :: ·)) = (evalLit a l && evalDNF a d) := by
  induction d with
  | nil => simp [evalDNF]
  | cons t ts ih =>
    simp [evalDNF, evalTerm, ih]
    cases evalLit a l <;> cases evalTerm a t <;> cases evalDNF a ts <;> rfl

/-- Exact semantic preservation of Decision Tree → DNF compilation (Switching Lemma step 2). -/
theorem dtToDNF_sound (a : Assignment) (t : DecisionTree) :
    evalDNF a (dtToDNF t) = evalDT a t := by
  induction t with
  | leaf b =>
    cases b <;> rfl
  | node v lo hi ihlo ihhi =>
    simp only [dtToDNF, evalDT, evalDNF_append, evalDNF_map_cons, ihlo, ihhi]
    have hfalse : evalLit a ⟨v, false⟩ = !(a v) := rfl
    have htrue : evalLit a ⟨v, true⟩ = a v := rfl
    rw [hfalse, htrue]
    cases a v <;> simp

/-- A Decision Tree of depth `d` compiles to a DNF with at most `2 ^ d` terms. -/
theorem dtToDNF_size_le (t : DecisionTree) :
    (dtToDNF t).length ≤ 2 ^ dtDepth t := by
  have hleaves : (dtToDNF t).length ≤ dtLeaves t := by
    induction t with
    | leaf b => cases b <;> simp [dtToDNF, dtLeaves]
    | node v lo hi ihlo ihhi =>
      simp only [dtToDNF, dtLeaves, List.length_append, List.length_map]
      omega
  exact Nat.le_trans hleaves (dtLeaves_le_two_pow_depth t)

/-- Every term in `dtToDNF t` has width at most `dtDepth t`! -/
theorem dtToDNF_width_le (t : DecisionTree) :
    ∀ term ∈ dtToDNF t, term.length ≤ dtDepth t := by
  induction t with
  | leaf b =>
    cases b
    · intro term hm; cases hm
    · intro term hm
      simp [dtToDNF] at hm
      subst hm
      simp [dtDepth]
  | node v lo hi ihlo ihhi =>
    intro term hm
    simp only [dtToDNF, List.mem_append, List.mem_map] at hm
    simp only [dtDepth]
    rcases hm with ⟨t', ht', rfl⟩ | ⟨t', ht', rfl⟩
    · have h := ihlo t' ht'
      have hmax : dtDepth lo ≤ max (dtDepth lo) (dtDepth hi) := Nat.le_max_left _ _
      simp
      omega
    · have h := ihhi t' ht'
      have hmax : dtDepth hi ≤ max (dtDepth lo) (dtDepth hi) := Nat.le_max_right _ _
      simp
      omega

/-! ### Part 3: Exact Decision-Tree Depth Lower Bound for `PARITY_n` (`D(PARITY_n) ≥ n`) -/

/-- Follow a decision tree along assignment `a` and collect all variables queried on the path. -/
def queriedVars (a : Assignment) : DecisionTree → List Nat
  | .leaf _ => []
  | .node v lo hi => v :: (if a v then queriedVars a hi else queriedVars a lo)

private theorem queriedVars_length_le_depth (a : Assignment) (t : DecisionTree) :
    (queriedVars a t).length ≤ dtDepth t := by
  induction t with
  | leaf _ => simp [queriedVars, dtDepth]
  | node v lo hi ihlo ihhi =>
    simp only [queriedVars, dtDepth]
    cases a v
    · simp
      have hmax : dtDepth lo ≤ max (dtDepth lo) (dtDepth hi) := Nat.le_max_left _ _
      omega
    · simp
      have hmax : dtDepth hi ≤ max (dtDepth lo) (dtDepth hi) := Nat.le_max_right _ _
      omega

private theorem evalDT_update_unqueried (a : Assignment) (i : Nat) (val : Bool) (t : DecisionTree)
    (hnot : i ∉ queriedVars a t) :
    evalDT (updateAssign a i val) t = evalDT a t := by
  induction t with
  | leaf _ => rfl
  | node v lo hi ihlo ihhi =>
    simp only [queriedVars, List.mem_cons, not_or] at hnot
    have hne : v ≠ i := fun h => hnot.1 h.symm
    have hv : updateAssign a i val v = a v := by
      unfold updateAssign; simp [hne]
    simp only [evalDT, hv]
    cases hav : a v
    · rw [hav] at hnot
      simp at hnot
      exact ihlo hnot.2
    · rw [hav] at hnot
      simp at hnot
      exact ihhi hnot.2

/--
**Exact Decision-Tree Complexity Theorem (`D(PARITY_n) ≥ n`)**:
For EVERY `n : Nat`, ANY decision tree `t` computing `PARITY_n` MUST have depth `≥ n`!
-/
theorem parity_dt_depth_lower_bound (n : Nat) (t : DecisionTree)
    (hcomp : ∀ a, evalDT a t = parity n a) :
    n ≤ dtDepth t := by
  let a0 : Assignment := fun _ => false
  have hall : ∀ i ∈ List.range n, i ∈ queriedVars a0 t := by
    intro i hi
    have hilt : i < n := List.mem_range.mp hi
    by_cases hmem : i ∈ queriedVars a0 t
    · exact hmem
    · exfalso
      let a' := updateAssign a0 i (!(a0 i))
      have heq_dt : evalDT a' t = evalDT a0 t := evalDT_update_unqueried a0 i (!(a0 i)) t hmem
      rw [hcomp a', hcomp a0] at heq_dt
      have hflip : parity n a' = !(parity n a0) := parity_flip n i a0 hilt
      rw [hflip] at heq_dt
      cases h : parity n a0 <;> simp [h] at heq_dt
  have hlen : (List.range n).length ≤ (queriedVars a0 t).length := by
    refine nodup_injective_relation_le_length (fun x y => x = y)
      (List.range n) (queriedVars a0 t) (List.nodup_range n) ?_ ?_
    · intro x hx
      exact ⟨x, hall x hx, rfl⟩
    · intro y _ x₁ _ x₂ _ h₁ h₂
      exact h₁.trans h₂.symm
  have hrlen : (List.range n).length = n := by simp
  have hqdepth := queriedVars_length_le_depth a0 t
  omega

end PvsNP.DecisionTrees
