/-!
# P vs NP — Concrete Boolean Formulas, CNF/SAT, 3-SAT Clause Splitting,
# Monotone Circuits, and Infinite-Domain Pigeonhole Principle (`PHP n`)

All definitions and theorems here are 100% concrete over infinite `Nat`-indexed
variables and arbitrary sizes `n : Nat`, with ZERO `sorry` and ZERO custom axioms.
-/

namespace PvsNP.Boolean

/-- A truth assignment to infinitely many Boolean variables `0, 1, 2, ...`. -/
abbrev Assignment := Nat → Bool

/-- Update a truth assignment at a single variable `v` to value `val`. -/
def updateAssign (a : Assignment) (v : Nat) (val : Bool) : Assignment :=
  fun i => if i = v then val else a i

/-- A Boolean literal: variable index + polarity (`true` = positive, `false` = negated). -/
structure Lit where
  var : Nat
  pos : Bool
  deriving DecidableEq, Repr

/-- Evaluate a literal under an assignment. -/
def evalLit (a : Assignment) (l : Lit) : Bool :=
  if l.pos then a l.var else !(a l.var)

/-- A clause is a disjunction of literals. -/
abbrev Clause := List Lit

/-- A CNF formula is a conjunction of clauses. -/
abbrev CNF := List Clause

/-- Evaluate a clause (empty clause is `false`). -/
def evalClause (a : Assignment) : Clause → Bool
  | [] => false
  | l :: ls => evalLit a l || evalClause a ls

/-- Evaluate a CNF formula (empty CNF is `true`). -/
def evalCNF (a : Assignment) : CNF → Bool
  | [] => true
  | c :: cs => evalClause a c && evalCNF a cs

/-- Concrete SAT predicate on CNF formulas. -/
def Satisfiable (φ : CNF) : Prop :=
  ∃ a : Assignment, evalCNF a φ = true

/-- Concrete UNSAT predicate on CNF formulas. -/
def Unsatisfiable (φ : CNF) : Prop :=
  ¬ Satisfiable φ

/-- Does variable `v` occur in clause `c`? -/
def varInClause (v : Nat) : Clause → Prop
  | [] => False
  | l :: ls => l.var = v ∨ varInClause v ls

/-- Does variable `v` occur in CNF `φ`? -/
def varInCNF (v : Nat) : CNF → Prop
  | [] => False
  | c :: cs => varInClause v c ∨ varInCNF v cs

/-- Clause evaluation splits over list append. -/
theorem evalClause_append (a : Assignment) (c₁ c₂ : Clause) :
    evalClause a (c₁ ++ c₂) = (evalClause a c₁ || evalClause a c₂) := by
  induction c₁ with
  | nil => simp [evalClause]
  | cons l ls ih =>
    simp [evalClause, ih, Bool.or_assoc]

/-- CNF evaluation splits over list append (foundation of modular conjunction). -/
theorem evalCNF_append (a : Assignment) (φ₁ φ₂ : CNF) :
    evalCNF a (φ₁ ++ φ₂) = (evalCNF a φ₁ && evalCNF a φ₂) := by
  induction φ₁ with
  | nil => simp [evalCNF]
  | cons c cs ih =>
    simp [evalCNF, ih, Bool.and_assoc]

/-- Exact foundation of KEEL MUS: adding clauses to an UNSAT CNF preserves UNSAT. -/
theorem unsat_monotonicity {φ₁ φ₂ : CNF} (h : Unsatisfiable φ₁) :
    Unsatisfiable (φ₁ ++ φ₂) := by
  intro hsat
  rcases hsat with ⟨a, ha⟩
  rw [evalCNF_append, Bool.and_eq_true] at ha
  exact h ⟨a, ha.1⟩

/-- Satisfying a conjunction satisfies both parts. -/
theorem sat_subformula {φ₁ φ₂ : CNF} (h : Satisfiable (φ₁ ++ φ₂)) :
    Satisfiable φ₁ ∧ Satisfiable φ₂ := by
  rcases h with ⟨a, ha⟩
  rw [evalCNF_append, Bool.and_eq_true] at ha
  exact ⟨⟨a, ha.1⟩, ⟨a, ha.2⟩⟩

/-- Updating a variable not occurring in a clause does not change its truth value. -/
theorem evalClause_update_fresh (a : Assignment) (v : Nat) (val : Bool) (c : Clause)
    (hf : ¬ varInClause v c) :
    evalClause (updateAssign a v val) c = evalClause a c := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    have hneq : l.var ≠ v := fun heq => hf (Or.inl heq)
    have hrest : ¬ varInClause v ls := fun hr => hf (Or.inr hr)
    have hlit : evalLit (updateAssign a v val) l = evalLit a l := by
      unfold evalLit updateAssign
      simp [hneq]
    simp [evalClause, hlit, ih hrest]

/-- Exact foundation of QUOTIENT projection: flipping an unused variable preserves CNF truth. -/
theorem evalCNF_update_fresh (a : Assignment) (v : Nat) (val : Bool) (φ : CNF)
    (hf : ¬ varInCNF v φ) :
    evalCNF (updateAssign a v val) φ = evalCNF a φ := by
  induction φ with
  | nil => rfl
  | cons c cs ih =>
    have hc : ¬ varInClause v c := fun h => hf (Or.inl h)
    have hcs : ¬ varInCNF v cs := fun h => hf (Or.inr h)
    simp [evalCNF, evalClause_update_fresh a v val c hc, ih hcs]

/--
Exact Tseitin / 3-SAT Clause Splitting Gadget (the core inductive step of `SAT ≤_p 3-SAT`):
Given any clause `l₁ :: l₂ :: rest` and a fresh variable `z` not occurring in `l₁`, `l₂`, `rest`,
or the remaining formula `φ`, replacing `(l₁ ∨ l₂ ∨ rest)` by `(l₁ ∨ l₂ ∨ ¬z) ∧ (z ∨ rest)`
is **exactly equisatisfiable**!
-/
theorem tseitin_clause_split_equisat (l₁ l₂ : Lit) (rest : Clause) (φ : CNF) (z : Nat)
    (hz : ¬ varInCNF z ((l₁ :: l₂ :: rest) :: φ)) :
    Satisfiable ((l₁ :: l₂ :: rest) :: φ) ↔
    Satisfiable ([l₁, l₂, ⟨z, false⟩] :: (⟨z, true⟩ :: rest) :: φ) := by
  have hz_clause : ¬ varInClause z (l₁ :: l₂ :: rest) := fun h => hz (Or.inl h)
  have hz_phi : ¬ varInCNF z φ := fun h => hz (Or.inr h)
  have hz1 : l₁.var ≠ z := fun h => hz_clause (Or.inl h)
  have hz2 : l₂.var ≠ z := fun h => hz_clause (Or.inr (Or.inl h))
  have hz_rest : ¬ varInClause z rest := fun h => hz_clause (Or.inr (Or.inr h))
  constructor
  · rintro ⟨a, ha⟩
    simp [evalCNF, evalClause] at ha
    rcases ha with ⟨hdisj, hphi⟩
    -- Set z := evalLit a l₁ || evalLit a l₂
    let zval : Bool := evalLit a l₁ || evalLit a l₂
    refine ⟨updateAssign a z zval, ?_⟩
    have hphi' : evalCNF (updateAssign a z zval) φ = true := by
      rw [evalCNF_update_fresh a z zval φ hz_phi]
      exact hphi
    have hrest' : evalClause (updateAssign a z zval) rest = evalClause a rest :=
      evalClause_update_fresh a z zval rest hz_rest
    have hl1' : evalLit (updateAssign a z zval) l₁ = evalLit a l₁ := by
      unfold evalLit updateAssign; simp [hz1]
    have hl2' : evalLit (updateAssign a z zval) l₂ = evalLit a l₂ := by
      unfold evalLit updateAssign; simp [hz2]
    have hzp : evalLit (updateAssign a z zval) ⟨z, true⟩ = zval := by
      unfold evalLit updateAssign; simp
    have hzn : evalLit (updateAssign a z zval) ⟨z, false⟩ = !zval := by
      unfold evalLit updateAssign; simp
    simp [evalCNF, evalClause, hl1', hl2', hzp, hzn, hrest', hphi', zval]
    by_cases h1 : evalLit a l₁ = true
    · simp [h1]
    · by_cases h2 : evalLit a l₂ = true
      · simp [h2]
      · have hr : evalClause a rest = true := by
          rcases hdisj with hl1 | hl2 | hr
          · exact False.elim (h1 hl1)
          · exact False.elim (h2 hl2)
          · exact hr
        have hf1 : evalLit a l₁ = false := Bool.eq_false_iff.mpr h1
        have hf2 : evalLit a l₂ = false := Bool.eq_false_iff.mpr h2
        simp [hf1, hf2, hr]
  · rintro ⟨a, ha⟩
    simp [evalCNF, evalClause] at ha
    rcases ha with ⟨hc1, hc2, hphi⟩
    refine ⟨a, ?_⟩
    simp [evalCNF, evalClause, hphi]
    have hzn : evalLit a ⟨z, false⟩ = !(a z) := rfl
    have hzp : evalLit a ⟨z, true⟩ = a z := rfl
    rw [hzn] at hc1
    rw [hzp] at hc2
    by_cases h_az : a z = true
    · rw [h_az] at hc1
      simp at hc1
      rcases hc1 with hl1 | hl2
      · exact Or.inl hl1
      · exact Or.inr (Or.inl hl2)
    · have hfalse : a z = false := Bool.eq_false_iff.mpr h_az
      rw [hfalse] at hc2
      simp at hc2
      exact Or.inr (Or.inr hc2)

/-! ### Monotone Boolean Circuits (Foundation of Razborov's Clique Lower Bound) -/

/-- Monotone Boolean circuits (AND, OR, inputs, constants — no NOT gates). -/
inductive MonoCircuit where
  | var (i : Nat)
  | const (b : Bool)
  | and (l r : MonoCircuit)
  | or (l r : MonoCircuit)
  deriving Repr

/-- Evaluate a monotone circuit on an assignment. -/
def evalMono (a : Assignment) : MonoCircuit → Bool
  | .var i => a i
  | .const b => b
  | .and l r => evalMono a l && evalMono a r
  | .or l r => evalMono a l || evalMono a r

/-- Pointwise order `a ≤ b` on Boolean assignments. -/
def LeAssign (a b : Assignment) : Prop :=
  ∀ i : Nat, a i = true → b i = true

/-- A Boolean function is monotone if flipping inputs `0 → 1` never flips output `1 → 0`. -/
def IsMonotone (f : Assignment → Bool) : Prop :=
  ∀ a b : Assignment, LeAssign a b → f a = true → f b = true

/-- Every monotone circuit of ANY size computes a monotone Boolean function. -/
theorem monoCircuit_is_monotone (c : MonoCircuit) : IsMonotone (fun a => evalMono a c) := by
  induction c with
  | var i =>
    intro a b hab ha
    exact hab i ha
  | const b =>
    intro a b _ ha
    exact ha
  | and l r ihl ihr =>
    intro a b hab ha
    simp [evalMono, Bool.and_eq_true] at ha ⊢
    exact ⟨ihl a b hab ha.1, ihr a b hab ha.2⟩
  | or l r ihl ihr =>
    intro a b hab ha
    simp [evalMono, Bool.or_eq_true] at ha ⊢
    rcases ha with hl | hr
    · exact Or.inl (ihl a b hab hl)
    · exact Or.inr (ihr a b hab hr)

/-- Negation is not monotone — hence NO monotone circuit of ANY size computes `¬x₀`. -/
theorem negation_not_monotone : ¬ IsMonotone (fun a => !(a 0)) := by
  intro hmono
  let a0 : Assignment := fun _ => false
  let a1 : Assignment := fun _ => true
  have hle : LeAssign a0 a1 := by
    intro i hi
    simp [a0] at hi
  have h0 : !(a0 0) = true := rfl
  have h1 := hmono a0 a1 hle h0
  simp [a1] at h1

/-! ### Infinite-Domain Pigeonhole Principle (`PHP n`) — Unsatisfiable for ALL `n : Nat`! -/

/-- Unique variable encoding `x_{p, h}` for pigeon `p` in hole `h` (with `n` holes). -/
def phpVar (n p h : Nat) : Nat := p * n + h

/-- Finite Pigeonhole Principle: there is NO injective map `f : Fin (n + 1) → Fin n`. -/
theorem fin_pigeonhole : ∀ n : Nat, ∀ f : Fin (n + 1) → Fin n,
    ∃ p₁ p₂ : Fin (n + 1), p₁ ≠ p₂ ∧ f p₁ = f p₂
  | 0, f => Fin.elim0 (f ⟨0, Nat.succ_pos 0⟩)
  | n + 1, f => by
    -- Check if some `p < n + 1` collides with the last pigeon `n + 1`
    by_cases hhit : ∃ p : Fin (n + 1), f ⟨p.val, Nat.lt_succ_of_lt p.isLt⟩ = f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
    · rcases hhit with ⟨p, hp⟩
      refine ⟨⟨p.val, Nat.lt_succ_of_lt p.isLt⟩, ⟨n + 1, Nat.lt_succ_self (n + 1)⟩, ?_, hp⟩
      intro heq
      have hval : p.val = n + 1 := congrArg Fin.val heq
      omega
    · -- Otherwise every `p < n + 1` avoids the hole `h_last = f (n + 1)`, so compress `Fin (n+1) → Fin n`
      let h_last := f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
      let g : Fin (n + 1) → Fin n := fun p =>
        let y := f ⟨p.val, Nat.lt_succ_of_lt p.isLt⟩
        if hlt : y.val < h_last.val then
          ⟨y.val, by omega⟩
        else
          ⟨y.val - 1, by
            have hne : y ≠ h_last := fun eq => hhit ⟨p, eq⟩
            have hne_val : y.val ≠ h_last.val := fun eq => hne (Fin.ext eq)
            omega⟩
      rcases fin_pigeonhole n g with ⟨p₁, p₂, hpne, hg_eq⟩
      refine ⟨⟨p₁.val, Nat.lt_succ_of_lt p₁.isLt⟩, ⟨p₂.val, Nat.lt_succ_of_lt p₂.isLt⟩, ?_, ?_⟩
      · intro heq
        apply hpne
        exact Fin.ext (by simpa using congrArg Fin.val heq)
      · -- Show `g p₁ = g p₂` implies `f p₁ = f p₂`
        have hne1 : f ⟨p₁.val, Nat.lt_succ_of_lt p₁.isLt⟩ ≠ h_last := fun eq => hhit ⟨p₁, eq⟩
        have hne2 : f ⟨p₂.val, Nat.lt_succ_of_lt p₂.isLt⟩ ≠ h_last := fun eq => hhit ⟨p₂, eq⟩
        have hnv1 : (f ⟨p₁.val, Nat.lt_succ_of_lt p₁.isLt⟩).val ≠ h_last.val := fun eq => hne1 (Fin.ext eq)
        have hnv2 : (f ⟨p₂.val, Nat.lt_succ_of_lt p₂.isLt⟩).val ≠ h_last.val := fun eq => hne2 (Fin.ext eq)
        have hval := congrArg Fin.val hg_eq
        dsimp only [g] at hval
        split at hval <;> split at hval <;> dsimp only [] at hval <;> apply Fin.ext <;> omega

/-- Pigeon `p` must occupy at least one hole `0 .. n-1`: `⋁_{h < n} x_{p,h}`. -/
def phpPigeonClause (n p : Nat) : Clause :=
  (List.range n).map (fun h => ⟨phpVar n p h, true⟩)

/-- All pigeon clauses for pigeons `0 .. n`. -/
def phpPigeonClauses (n : Nat) : CNF :=
  (List.range (n + 1)).map (phpPigeonClause n)

/-- Hole exclusivity: no two distinct pigeons `p₁ ≠ p₂` share hole `h`. -/
def phpHoleClauses (n : Nat) : CNF :=
  (List.range (n + 1)).flatMap fun p₁ =>
    (List.range (n + 1)).flatMap fun p₂ =>
      if p₁ < p₂ then
        (List.range n).map fun h => [⟨phpVar n p₁ h, false⟩, ⟨phpVar n p₂ h, false⟩]
      else
        []

/-- Complete concrete CNF formula for the Pigeonhole Principle `PHP_n` (`n+1` pigeons, `n` holes). -/
def phpCNF (n : Nat) : CNF :=
  phpPigeonClauses n ++ phpHoleClauses n

private theorem evalClause_true_iff_mem (a : Assignment) (c : Clause) :
    evalClause a c = true ↔ ∃ l ∈ c, evalLit a l = true := by
  induction c with
  | nil => simp [evalClause]
  | cons l ls ih =>
    simp [evalClause, Bool.or_eq_true, ih]

private theorem evalCNF_true_iff_mem (a : Assignment) (φ : CNF) :
    evalCNF a φ = true ↔ ∀ c ∈ φ, evalClause a c = true := by
  induction φ with
  | nil => simp [evalCNF]
  | cons c cs ih =>
    simp [evalCNF, Bool.and_eq_true, ih]

/--
Infinite-Domain Theorem: For EVERY `n : Nat`, the concrete CNF formula `phpCNF n`
is UNSATISFIABLE (`∀ n, Unsatisfiable (phpCNF n)`).
While a finite ROBDD engine (`RIFT`) can only check fixed instances `n = 1, 2, 3, ...`,
the Lean 4 kernel certifies all infinitely many `PHP_n` instances simultaneously!
-/
theorem phpCNF_unsat (n : Nat) : Unsatisfiable (phpCNF n) := by
  rintro ⟨a, ha⟩
  rw [phpCNF, evalCNF_append, Bool.and_eq_true] at ha
  rcases ha with ⟨hpigeons, hholes⟩
  rw [evalCNF_true_iff_mem] at hpigeons hholes
  -- Extract a hole `h < n` for every pigeon `p < n + 1`
  have hex : ∀ p : Fin (n + 1), ∃ h : Fin n, a (phpVar n p.val h.val) = true := by
    intro p
    have hmem : phpPigeonClause n p.val ∈ phpPigeonClauses n := by
      unfold phpPigeonClauses
      exact List.mem_map.mpr ⟨p.val, List.mem_range.mpr p.isLt, rfl⟩
    have hsat := hpigeons _ hmem
    rw [evalClause_true_iff_mem] at hsat
    rcases hsat with ⟨l, hl_mem, hl_true⟩
    unfold phpPigeonClause at hl_mem
    rcases List.mem_map.mp hl_mem with ⟨h, hh_range, rfl⟩
    have hh_lt : h < n := List.mem_range.mp hh_range
    exact ⟨⟨h, hh_lt⟩, hl_true⟩
  -- Build the pigeon-to-hole function `f : Fin (n + 1) → Fin n` via classical choice
  let f : Fin (n + 1) → Fin n := fun p => Classical.choose (hex p)
  have hf : ∀ p : Fin (n + 1), a (phpVar n p.val (f p).val) = true :=
    fun p => Classical.choose_spec (hex p)
  -- Apply finite Pigeonhole Principle to get two distinct pigeons in the same hole!
  rcases fin_pigeonhole n f with ⟨p₁, p₂, hne, hfeq⟩
  have hval_ne : p₁.val ≠ p₂.val := fun eq => hne (Fin.ext eq)
  -- Order `q₁ < q₂` so the exclusivity clause `[¬x_{q₁,h}, ¬x_{q₂,h}]` is in `phpHoleClauses n`
  have hpair : ∃ q₁ q₂ : Fin (n + 1), q₁.val < q₂.val ∧ f q₁ = f q₂ := by
    by_cases hlt : p₁.val < p₂.val
    · exact ⟨p₁, p₂, hlt, hfeq⟩
    · exact ⟨p₂, p₁, by omega, hfeq.symm⟩
  rcases hpair with ⟨q₁, q₂, hlt, hqeq⟩
  let h := f q₁
  have h1 : a (phpVar n q₁.val h.val) = true := hf q₁
  have h2 : a (phpVar n q₂.val h.val) = true := by
    have := hf q₂
    rw [← hqeq] at this
    exact this
  -- Show the exclusivity clause `[¬x_{q₁,h}, ¬x_{q₂,h}]` belongs to `phpHoleClauses n`
  have hcl_mem : [⟨phpVar n q₁.val h.val, false⟩, ⟨phpVar n q₂.val h.val, false⟩] ∈ phpHoleClauses n := by
    unfold phpHoleClauses
    rw [List.mem_flatMap]
    refine ⟨q₁.val, List.mem_range.mpr q₁.isLt, ?_⟩
    rw [List.mem_flatMap]
    refine ⟨q₂.val, List.mem_range.mpr q₂.isLt, ?_⟩
    simp [hlt]
    exact ⟨h.val, h.isLt, rfl, rfl⟩
  have hcl_sat := hholes _ hcl_mem
  simp [evalClause, evalLit, h1, h2] at hcl_sat

end PvsNP.Boolean
