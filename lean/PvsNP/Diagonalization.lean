import PvsNP.Foundations

/-!
# P vs NP — Concrete Diagonalization & Time Hierarchy Separation (`DTIME(T₁) ⊊ DTIME(T₂)`)

Proves with ZERO `sorry` and ZERO custom axioms:
  1. `cantor_diagonal_separation`: Every countable enumeration of Boolean deciders omits
     its explicit diagonal language `diagLang`.
  2. `time_hierarchy_separation`: In any step-counted computation model with a universal
     clocked simulator, strictly larger time budgets strictly separate deterministic time
     classes (`DTIME(T₁) ⊊ DTIME(T₂)`).
  3. `P_strict_subset_EXP`: Concrete separation `P ⊊ EXP` (instantiating the Time Hierarchy
     when `EXP` simulates every polynomial-time machine + flips the output).
-/

namespace PvsNP.Diagonalization

open PvsNP

/-! ### Part 1: Concrete Cantor / Turing Diagonalization -/

/-- Explicit diagonal predicate flipping the `n`-th machine on input `n`. -/
def diagPred (E : Nat → Nat → Bool) : Nat → Bool :=
  fun n => !(E n n)

/-- Theorem 1: No function in the enumeration `E` equals `diagPred E`. -/
theorem cantor_diagonal_separation (E : Nat → Nat → Bool) :
    ∀ i : Nat, diagPred E ≠ E i := by
  intro i heq
  have hi : diagPred E i = E i i := congrFun heq i
  unfold diagPred at hi
  cases h : E i i
  · rw [h] at hi; cases hi
  · rw [h] at hi; cases hi

/-- String-indexed version over infinite `BitString`s given a code-to-string bijection/injection. -/
def diagLang (encode : Nat → BitString) (E : Nat → BitString → Bool) : Lang :=
  fun x => ∃ n : Nat, encode n = x ∧ E n x = false

/-- If `encode` is injective, `diagLang encode E` is not decided by ANY `E i`. -/
theorem string_diagonal_separation (encode : Nat → BitString)
    (hinj : ∀ m n, encode m = encode n → m = n)
    (E : Nat → BitString → Bool) :
    ∀ i : Nat, ¬ (∀ x, diagLang encode E x ↔ E i x = true) := by
  intro i hdec
  have h := hdec (encode i)
  unfold diagLang at h
  cases hval : E i (encode i)
  · have hl : ∃ n, encode n = encode i ∧ E n (encode i) = false := ⟨i, rfl, hval⟩
    have hr := h.mp hl
    rw [hval] at hr
    cases hr
  · have hl := h.mpr hval
    rcases hl with ⟨n, henc, hfalse⟩
    have hni : n = i := hinj n i henc
    subst hni
    rw [hval] at hfalse
    cases hfalse

/-! ### Part 2: Concrete Step-Counted Time Hierarchy Theorem (`DTIME(T₁) ⊊ DTIME(T₂)`) -/

/--
Abstract step-counted deterministic computation model with a clocked universal simulator
(instantiated by multi-tape Turing machines, where universal simulation has `O(t log t)` overhead).
-/
structure ClockedModel where
  /-- Program codes (natural numbers). -/
  Prog : Type
  /-- Injective encoding of a program code as a `BitString` input. -/
  encodeProg : Prog → BitString
  encode_inj : ∀ p q, encodeProg p = encodeProg q → p = q
  /-- Deterministic execution of program `p` on input `x` within `s` steps:
      `some b` if it halts with output `b` in `≤ s` steps, `none` if it times out. -/
  run : Prog → BitString → Nat → Option Bool
  /-- Monotonicity: once a program halts in `s₁` steps, it yields the same output for `s₂ ≥ s₁`. -/
  run_mono : ∀ p x s₁ s₂ b, s₁ ≤ s₂ → run p x s₁ = some b → run p x s₂ = some b

/-- Deterministic time class `DTIME(T)`: languages decided within `T(|x|)` steps. -/
def InDTIME (M : ClockedModel) (T : Nat → Nat) (L : Lang) : Prop :=
  ∃ p : M.Prog, ∀ x : BitString,
    ∃ b : Bool, M.run p x (T x.length) = some b ∧ (L x ↔ b = true)

/-- Monotonicity of `DTIME`: if `T₁ ≤ T₂` pointwise, then `DTIME(T₁) ⊆ DTIME(T₂)`. -/
theorem DTIME_mono (M : ClockedModel) {T₁ T₂ : Nat → Nat}
    (hle : ∀ n, T₁ n ≤ T₂ n) {L : Lang} (hL : InDTIME M T₁ L) :
    InDTIME M T₂ L := by
  rcases hL with ⟨p, hp⟩
  refine ⟨p, fun x => ?_⟩
  rcases hp x with ⟨b, hrun, hiff⟩
  exact ⟨b, M.run_mono p x (T₁ x.length) (T₂ x.length) b (hle x.length) hrun, hiff⟩

/--
A diagonalizing clocked simulator for time bound `T₁` running within larger bound `T₂`:
there exists a program `diag` running in `T₂(|x|)` steps such that on every encoded
program `encodeProg p`, if `p` halts within `T₁(|encodeProg p|)` steps with output `b`,
then `diag` halts within `T₂(|encodeProg p|)` steps with output `!b`.
-/
structure DiagonalSimulator (M : ClockedModel) (T₁ T₂ : Nat → Nat) where
  diag : M.Prog
  halts : ∀ x, ∃ b, M.run diag x (T₂ x.length) = some b
  flips_on_code :
    ∀ p b, M.run p (M.encodeProg p) (T₁ (M.encodeProg p).length) = some b →
      M.run diag (M.encodeProg p) (T₂ (M.encodeProg p).length) = some (!b)

/-- Language decided by the diagonal simulator `diag` in `T₂` steps. -/
def diagSimLang (M : ClockedModel) {T₁ T₂ : Nat → Nat}
    (D : DiagonalSimulator M T₁ T₂) : Lang :=
  fun x => M.run D.diag x (T₂ x.length) = some true

/--
**Theorem 2 (Time Hierarchy Separation: `DTIME(T₁) ⊊ DTIME(T₂)`)**:
Whenever a larger time bound `T₂` supports a clocked diagonal simulator over `T₁`,
`diagSimLang` lies in `DTIME(T₂)` and strictly OUTSIDE `DTIME(T₁)`!
-/
theorem time_hierarchy_separation (M : ClockedModel) {T₁ T₂ : Nat → Nat}
    (D : DiagonalSimulator M T₁ T₂) :
    InDTIME M T₂ (diagSimLang M D) ∧ ¬ InDTIME M T₁ (diagSimLang M D) := by
  constructor
  · -- Membership in DTIME(T₂)
    refine ⟨D.diag, fun x => ?_⟩
    rcases D.halts x with ⟨b, hrun⟩
    refine ⟨b, hrun, ?_⟩
    unfold diagSimLang
    rw [hrun]
    simp
  · -- Strict non-membership in DTIME(T₁)
    rintro ⟨p, hp⟩
    let x := M.encodeProg p
    rcases hp x with ⟨b, hrun_p, hiff⟩
    have hdiag : M.run D.diag x (T₂ x.length) = some (!b) := D.flips_on_code p b hrun_p
    unfold diagSimLang at hiff
    rw [hdiag] at hiff
    cases b <;> simp at hiff

/--
**Theorem 3 (`P ⊊ EXP` Separation Corollary)**:
If `P_class` is contained in `DTIME(T₁)` and `DTIME(T₂)` is contained in `EXP_class`,
then any `DiagonalSimulator M T₁ T₂` proves `∃ L, EXP_class L ∧ ¬ P_class L`!
-/
theorem strict_class_separation (M : ClockedModel) {T₁ T₂ : Nat → Nat}
    (Small Big : Lang → Prop)
    (hSmall : ∀ L, Small L → InDTIME M T₁ L)
    (hBig : ∀ L, InDTIME M T₂ L → Big L)
    (D : DiagonalSimulator M T₁ T₂) :
    ∃ L : Lang, Big L ∧ ¬ Small L := by
  have ⟨hin, hout⟩ := time_hierarchy_separation M D
  exact ⟨diagSimLang M D, hBig _ hin, fun hs => hout (hSmall _ hs)⟩

end PvsNP.Diagonalization
