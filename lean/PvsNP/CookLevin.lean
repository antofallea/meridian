import PvsNP.BooleanCircuits

/-!
# P vs NP — Concrete Cook–Levin Reduction (`Circuit-SAT ≤_p 3-SAT` via Tseitin Encoding)

Formalizes general Boolean circuits (`BoolCircuit` with `NOT`, `AND`, `OR`, `var`, `const`),
implements the concrete **Tseitin 3-CNF transformation** `tseitinCompile`, and proves with
ZERO `sorry` and ZERO custom axioms:
  1. `circuitTo3SAT_is_3cnf`: EVERY clause emitted by `circuitTo3SAT` has width `≤ 3`.
  2. `circuitTo3SAT_linear_size`: clause count is at most `3 * circuitSize c + 1` (linear blowup!).
  3. `circuit_sat_iff_tseitin_3sat`: a general Boolean circuit `c` is satisfiable IFF its
     Tseitin 3-CNF formula is satisfiable!

This is a 100% concrete, constructive Lean 4 formalization of the `Circuit-SAT ≤_p 3-SAT`
Cook–Levin reduction over arbitrary circuit sizes.
-/

namespace PvsNP.CookLevin

open PvsNP.Boolean

/-- General (non-monotone) Boolean circuits with `NOT`, `AND`, `OR`, variables, and constants. -/
inductive BoolCircuit where
  | var (i : Nat)
  | const (b : Bool)
  | not (c : BoolCircuit)
  | and (l r : BoolCircuit)
  | or (l r : BoolCircuit)
  deriving Repr

/-- Exact semantic evaluation of a general Boolean circuit. -/
def evalCircuit (a : Assignment) : BoolCircuit → Bool
  | .var i => a i
  | .const b => b
  | .not c => !(evalCircuit a c)
  | .and l r => evalCircuit a l && evalCircuit a r
  | .or l r => evalCircuit a l || evalCircuit a r

/-- Number of nodes (gates + leaves) in a Boolean circuit. -/
def circuitSize : BoolCircuit → Nat
  | .var _ => 1
  | .const _ => 1
  | .not c => 1 + circuitSize c
  | .and l r => 1 + circuitSize l + circuitSize r
  | .or l r => 1 + circuitSize l + circuitSize r

/-- Maximum input variable index plus one (all variables occurring in `c` are `< maxVar c`). -/
def maxVar : BoolCircuit → Nat
  | .var i => i + 1
  | .const _ => 0
  | .not c => maxVar c
  | .and l r => max (maxVar l) (maxVar r)
  | .or l r => max (maxVar l) (maxVar r)

/-- Concrete `Circuit-SAT` predicate. -/
def CircuitSatisfiable (c : BoolCircuit) : Prop :=
  ∃ a : Assignment, evalCircuit a c = true

/-- Every clause in `φ` has width at most `k` (`k-CNF`). -/
def IsKCNF (k : Nat) (φ : CNF) : Prop :=
  ∀ cl ∈ φ, cl.length ≤ k

/-- Concrete 3-CNF clauses encoding gate identities. -/
def gateConstClauses (g : Nat) (b : Bool) : CNF :=
  [[⟨g, b⟩]]

def gateEqClauses (g x : Nat) : CNF :=
  [[⟨g, false⟩, ⟨x, true⟩], [⟨g, true⟩, ⟨x, false⟩]]

def gateNotClauses (g x : Nat) : CNF :=
  [[⟨g, false⟩, ⟨x, false⟩], [⟨g, true⟩, ⟨x, true⟩]]

def gateAndClauses (g x y : Nat) : CNF :=
  [ [⟨g, false⟩, ⟨x, true⟩],
    [⟨g, false⟩, ⟨y, true⟩],
    [⟨g, true⟩, ⟨x, false⟩, ⟨y, false⟩] ]

def gateOrClauses (g x y : Nat) : CNF :=
  [ [⟨g, true⟩, ⟨x, false⟩],
    [⟨g, true⟩, ⟨y, false⟩],
    [⟨g, false⟩, ⟨x, true⟩, ⟨y, true⟩] ]

/-- Structured output of Tseitin compilation (clean projection reduction). -/
structure TseitinOut where
  clauses : CNF
  outVar : Nat
  nextVar : Nat

/-- Concrete Tseitin 3-CNF compiler allocating auxiliary wires in `[next, nextVar)`. -/
def tseitinCompile : BoolCircuit → Nat → TseitinOut
  | .var i, next =>
    ⟨gateEqClauses next i, next, next + 1⟩
  | .const b, next =>
    ⟨gateConstClauses next b, next, next + 1⟩
  | .not c, next =>
    let r := tseitinCompile c next
    ⟨r.clauses ++ gateNotClauses r.nextVar r.outVar, r.nextVar, r.nextVar + 1⟩
  | .and l r, next =>
    let rl := tseitinCompile l next
    let rr := tseitinCompile r rl.nextVar
    ⟨rl.clauses ++ rr.clauses ++ gateAndClauses rr.nextVar rl.outVar rr.outVar,
      rr.nextVar, rr.nextVar + 1⟩
  | .or l r, next =>
    let rl := tseitinCompile l next
    let rr := tseitinCompile r rl.nextVar
    ⟨rl.clauses ++ rr.clauses ++ gateOrClauses rr.nextVar rl.outVar rr.outVar,
      rr.nextVar, rr.nextVar + 1⟩

/-- Full Cook–Levin 3-SAT formula for circuit `c`: Tseitin gate constraints + output = true. -/
def circuitTo3SAT (c : BoolCircuit) : CNF :=
  let r := tseitinCompile c (maxVar c)
  [⟨r.outVar, true⟩] :: r.clauses

/-! ### Part 1: 3-CNF Width Bound & Linear Size Bound -/

private theorem isKCNF_append {k : Nat} {φ₁ φ₂ : CNF} (h₁ : IsKCNF k φ₁) (h₂ : IsKCNF k φ₂) :
    IsKCNF k (φ₁ ++ φ₂) := by
  intro cl hcl
  rcases List.mem_append.mp hcl with h | h
  · exact h₁ cl h
  · exact h₂ cl h

private theorem tseitinCompile_is3CNF (c : BoolCircuit) (next : Nat) :
    IsKCNF 3 (tseitinCompile c next).clauses := by
  induction c generalizing next with
  | var i =>
    intro cl hcl
    simp [tseitinCompile, gateEqClauses] at hcl
    rcases hcl with rfl | rfl <;> simp
  | const b =>
    intro cl hcl
    simp [tseitinCompile, gateConstClauses] at hcl
    subst hcl
    simp
  | not c ih =>
    simp only [tseitinCompile]
    refine isKCNF_append (ih next) ?_
    intro cl hcl
    simp [gateNotClauses] at hcl
    rcases hcl with rfl | rfl <;> simp
  | and l r ihl ihr =>
    simp only [tseitinCompile]
    refine isKCNF_append (isKCNF_append (ihl next) (ihr (tseitinCompile l next).nextVar)) ?_
    intro cl hcl
    simp [gateAndClauses] at hcl
    rcases hcl with rfl | rfl | rfl <;> simp
  | or l r ihl ihr =>
    simp only [tseitinCompile]
    refine isKCNF_append (isKCNF_append (ihl next) (ihr (tseitinCompile l next).nextVar)) ?_
    intro cl hcl
    simp [gateOrClauses] at hcl
    rcases hcl with rfl | rfl | rfl <;> simp

/-- Theorem 1: `circuitTo3SAT c` is ALWAYS a valid 3-CNF formula (every clause width `≤ 3`). -/
theorem circuitTo3SAT_is_3cnf (c : BoolCircuit) : IsKCNF 3 (circuitTo3SAT c) := by
  unfold circuitTo3SAT
  intro cl hcl
  cases hcl with
  | head => simp
  | tail _ htl => exact tseitinCompile_is3CNF c (maxVar c) cl htl

private theorem tseitinCompile_size_le (c : BoolCircuit) (next : Nat) :
    (tseitinCompile c next).clauses.length ≤ 3 * circuitSize c := by
  induction c generalizing next with
  | var _ => simp [tseitinCompile, gateEqClauses, circuitSize]
  | const _ => simp [tseitinCompile, gateConstClauses, circuitSize]
  | not c ih =>
    simp only [tseitinCompile, circuitSize, List.length_append, gateNotClauses, List.length_cons,
      List.length_nil]
    have h := ih next
    omega
  | and l r ihl ihr =>
    simp only [tseitinCompile, circuitSize, List.length_append, gateAndClauses, List.length_cons,
      List.length_nil]
    have hl := ihl next
    have hr := ihr (tseitinCompile l next).nextVar
    omega
  | or l r ihl ihr =>
    simp only [tseitinCompile, circuitSize, List.length_append, gateOrClauses, List.length_cons,
      List.length_nil]
    have hl := ihl next
    have hr := ihr (tseitinCompile l next).nextVar
    omega

/-- Theorem 2 (Linear Blowup): `circuitTo3SAT c` has at most `3 * circuitSize c + 1` clauses. -/
theorem circuitTo3SAT_linear_size (c : BoolCircuit) :
    (circuitTo3SAT c).length ≤ 3 * circuitSize c + 1 := by
  unfold circuitTo3SAT
  simp only [List.length_cons]
  have h := tseitinCompile_size_le c (maxVar c)
  omega

/-! ### Part 2: Exact Equisatisfiability (`Circuit-SAT ↔ Tseitin 3-SAT`) -/

private theorem evalCNF_gateConst (a : Assignment) (g : Nat) (b : Bool) :
    evalCNF a (gateConstClauses g b) = true ↔ a g = b := by
  simp [gateConstClauses, evalCNF, evalClause, evalLit]
  cases b <;> cases a g <;> simp

private theorem evalCNF_gateEq (a : Assignment) (g x : Nat) :
    evalCNF a (gateEqClauses g x) = true ↔ a g = a x := by
  simp [gateEqClauses, evalCNF, evalClause, evalLit]
  cases a g <;> cases a x <;> simp

private theorem evalCNF_gateNot (a : Assignment) (g x : Nat) :
    evalCNF a (gateNotClauses g x) = true ↔ a g = !(a x) := by
  simp [gateNotClauses, evalCNF, evalClause, evalLit]
  cases a g <;> cases a x <;> simp

private theorem evalCNF_gateAnd (a : Assignment) (g x y : Nat) :
    evalCNF a (gateAndClauses g x y) = true ↔ a g = (a x && a y) := by
  simp [gateAndClauses, evalCNF, evalClause, evalLit]
  cases a g <;> cases a x <;> cases a y <;> simp

private theorem evalCNF_gateOr (a : Assignment) (g x y : Nat) :
    evalCNF a (gateOrClauses g x y) = true ↔ a g = (a x || a y) := by
  simp [gateOrClauses, evalCNF, evalClause, evalLit]
  cases a g <;> cases a x <;> cases a y <;> simp

/-- Soundness invariant: if `a` satisfies the Tseitin clauses of `c`, then `a outVar = evalCircuit a c`. -/
private theorem tseitinCompile_sound (c : BoolCircuit) (next : Nat) (a : Assignment)
    (hsat : evalCNF a (tseitinCompile c next).clauses = true) :
    a (tseitinCompile c next).outVar = evalCircuit a c := by
  induction c generalizing next with
  | var i =>
    simp only [tseitinCompile, evalCircuit] at hsat ⊢
    exact (evalCNF_gateEq a next i).mp hsat
  | const b =>
    simp only [tseitinCompile, evalCircuit] at hsat ⊢
    exact (evalCNF_gateConst a next b).mp hsat
  | not c ih =>
    simp only [tseitinCompile, evalCircuit] at hsat ⊢
    rw [evalCNF_append, Bool.and_eq_true] at hsat
    have hwire := (evalCNF_gateNot a (tseitinCompile c next).nextVar (tseitinCompile c next).outVar).mp hsat.2
    rw [hwire, ih next hsat.1]
  | and l r ihl ihr =>
    simp only [tseitinCompile, evalCircuit] at hsat ⊢
    rw [evalCNF_append, Bool.and_eq_true, evalCNF_append, Bool.and_eq_true] at hsat
    have hwire :=
      (evalCNF_gateAnd a
        (tseitinCompile r (tseitinCompile l next).nextVar).nextVar
        (tseitinCompile l next).outVar
        (tseitinCompile r (tseitinCompile l next).nextVar).outVar).mp hsat.2
    rw [hwire, ihl next hsat.1.1, ihr (tseitinCompile l next).nextVar hsat.1.2]
  | or l r ihl ihr =>
    simp only [tseitinCompile, evalCircuit] at hsat ⊢
    rw [evalCNF_append, Bool.and_eq_true, evalCNF_append, Bool.and_eq_true] at hsat
    have hwire :=
      (evalCNF_gateOr a
        (tseitinCompile r (tseitinCompile l next).nextVar).nextVar
        (tseitinCompile l next).outVar
        (tseitinCompile r (tseitinCompile l next).nextVar).outVar).mp hsat.2
    rw [hwire, ihl next hsat.1.1, ihr (tseitinCompile l next).nextVar hsat.1.2]

private theorem tseitinCompile_bounds (c : BoolCircuit) (next : Nat) :
    next ≤ (tseitinCompile c next).outVar ∧ (tseitinCompile c next).outVar < (tseitinCompile c next).nextVar := by
  induction c generalizing next with
  | var _ => simp [tseitinCompile]
  | const _ => simp [tseitinCompile]
  | not c ih =>
    have h := ih next
    simp only [tseitinCompile]
    omega
  | and l r ihl ihr =>
    have hl := ihl next
    have hr := ihr (tseitinCompile l next).nextVar
    simp only [tseitinCompile]
    omega
  | or l r ihl ihr =>
    have hl := ihl next
    have hr := ihr (tseitinCompile l next).nextVar
    simp only [tseitinCompile]
    omega

private theorem evalClause_agree_below {cl : Clause} {n : Nat} {a b : Assignment}
    (hvars : ∀ v, varInClause v cl → v < n)
    (hagree : ∀ v < n, a v = b v) :
    evalClause a cl = evalClause b cl := by
  induction cl with
  | nil => rfl
  | cons l ls ih =>
    have hlv : l.var < n := hvars l.var (Or.inl rfl)
    have hl : evalLit a l = evalLit b l := by
      unfold evalLit
      rw [hagree l.var hlv]
    have hls := ih (fun v hv => hvars v (Or.inr hv))
    simp [evalClause, hl, hls]

private theorem evalCNF_agree_below {φ : CNF} {n : Nat} {a b : Assignment}
    (hvars : ∀ v, varInCNF v φ → v < n)
    (hagree : ∀ v < n, a v = b v) :
    evalCNF a φ = evalCNF b φ := by
  induction φ with
  | nil => rfl
  | cons cl cs ih =>
    have hcl := evalClause_agree_below (fun v hv => hvars v (Or.inl hv)) hagree
    have hcs := ih (fun v hv => hvars v (Or.inr hv))
    simp [evalCNF, hcl, hcs]

private theorem varInCNF_append {v : Nat} {φ₁ φ₂ : CNF} :
    varInCNF v (φ₁ ++ φ₂) ↔ varInCNF v φ₁ ∨ varInCNF v φ₂ := by
  induction φ₁ with
  | nil => simp [varInCNF]
  | cons c cs ih =>
    simp only [List.cons_append, varInCNF, ih]
    constructor
    · rintro (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)

private theorem tseitinCompile_vars_lt (c : BoolCircuit) (next : Nat) (hfresh : maxVar c ≤ next) :
    ∀ v, varInCNF v (tseitinCompile c next).clauses → v < (tseitinCompile c next).nextVar := by
  induction c generalizing next with
  | var i =>
    intro v hv
    simp [maxVar] at hfresh
    simp [tseitinCompile, gateEqClauses, varInCNF, varInClause] at hv ⊢
    rcases hv with (rfl | rfl) | (rfl | rfl) <;> omega
  | const b =>
    intro v hv
    simp [tseitinCompile, gateConstClauses, varInCNF, varInClause] at hv ⊢
    omega
  | not c ih =>
    intro v hv
    simp only [tseitinCompile] at hv ⊢
    rw [varInCNF_append] at hv
    have hb := tseitinCompile_bounds c next
    rcases hv with hc | hg
    · have hlt := ih next hfresh v hc
      omega
    · simp [gateNotClauses, varInCNF, varInClause] at hg
      omega
  | and l r ihl ihr =>
    intro v hv
    simp only [maxVar] at hfresh
    have hfl : maxVar l ≤ next := Nat.le_trans (Nat.le_max_left _ _) hfresh
    have hbl := tseitinCompile_bounds l next
    have hfr : maxVar r ≤ (tseitinCompile l next).nextVar :=
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans hfresh (by omega))
    have hbr := tseitinCompile_bounds r (tseitinCompile l next).nextVar
    simp only [tseitinCompile] at hv ⊢
    rw [varInCNF_append, varInCNF_append] at hv
    rcases hv with (hl | hr) | hg
    · have := ihl next hfl v hl; omega
    · have := ihr (tseitinCompile l next).nextVar hfr v hr; omega
    · simp [gateAndClauses, varInCNF, varInClause] at hg; omega
  | or l r ihl ihr =>
    intro v hv
    simp only [maxVar] at hfresh
    have hfl : maxVar l ≤ next := Nat.le_trans (Nat.le_max_left _ _) hfresh
    have hbl := tseitinCompile_bounds l next
    have hfr : maxVar r ≤ (tseitinCompile l next).nextVar :=
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans hfresh (by omega))
    have hbr := tseitinCompile_bounds r (tseitinCompile l next).nextVar
    simp only [tseitinCompile] at hv ⊢
    rw [varInCNF_append, varInCNF_append] at hv
    rcases hv with (hl | hr) | hg
    · have := ihl next hfl v hl; omega
    · have := ihr (tseitinCompile l next).nextVar hfr v hr; omega
    · simp [gateOrClauses, varInCNF, varInClause] at hg; omega

private theorem evalCircuit_agree_below {c : BoolCircuit} {n : Nat} {a b : Assignment}
    (hmax : maxVar c ≤ n) (hagree : ∀ v < n, a v = b v) :
    evalCircuit a c = evalCircuit b c := by
  induction c with
  | var i =>
    simp [maxVar] at hmax
    exact hagree i (by omega)
  | const _ => rfl
  | not c ih =>
    simp only [evalCircuit]
    exact congrArg (!·) (ih hmax)
  | and l r ihl ihr =>
    simp only [maxVar] at hmax
    simp only [evalCircuit]
    rw [ihl (Nat.le_trans (Nat.le_max_left _ _) hmax), ihr (Nat.le_trans (Nat.le_max_right _ _) hmax)]
  | or l r ihl ihr =>
    simp only [maxVar] at hmax
    simp only [evalCircuit]
    rw [ihl (Nat.le_trans (Nat.le_max_left _ _) hmax), ihr (Nat.le_trans (Nat.le_max_right _ _) hmax)]

/-- Completeness invariant: any assignment `a` extends cleanly on `[next, nextVar)` to satisfy
    all Tseitin clauses with `a' outVar = evalCircuit a c` and preserving all variables `< next`. -/
private theorem tseitinCompile_complete (c : BoolCircuit) (next : Nat) (hfresh : maxVar c ≤ next)
    (a : Assignment) :
    ∃ a' : Assignment,
      (∀ v < next, a' v = a v) ∧
      evalCNF a' (tseitinCompile c next).clauses = true ∧
      a' (tseitinCompile c next).outVar = evalCircuit a c := by
  induction c generalizing next a with
  | var i =>
    simp only [maxVar] at hfresh
    let a' := updateAssign a next (a i)
    refine ⟨a', ?_, ?_, ?_⟩
    · intro v hv
      unfold a' updateAssign
      have hne : v ≠ next := by omega
      simp [hne]
    · simp only [tseitinCompile]
      rw [evalCNF_gateEq]
      unfold a' updateAssign
      have hne : i ≠ next := by omega
      simp [hne]
    · simp only [tseitinCompile, evalCircuit]
      unfold a' updateAssign; simp
  | const b =>
    let a' := updateAssign a next b
    refine ⟨a', ?_, ?_, ?_⟩
    · intro v hv
      unfold a' updateAssign
      have hne : v ≠ next := by omega
      simp [hne]
    · simp only [tseitinCompile]
      rw [evalCNF_gateConst]
      unfold a' updateAssign; simp
    · simp only [tseitinCompile, evalCircuit]
      unfold a' updateAssign; simp
  | not c ih =>
    rcases ih next hfresh a with ⟨a1, hag1, hsat1, hout1⟩
    let n1 := (tseitinCompile c next).nextVar
    let vc := (tseitinCompile c next).outVar
    have hbc := tseitinCompile_bounds c next
    let a' := updateAssign a1 n1 (!(a1 vc))
    refine ⟨a', ?_, ?_, ?_⟩
    · intro v hv
      have hne : v ≠ n1 := by omega
      have hstep : a' v = a1 v := by unfold a' updateAssign; simp [hne]
      rw [hstep, hag1 v hv]
    · simp only [tseitinCompile]
      rw [evalCNF_append, Bool.and_eq_true]
      constructor
      · have hvars := tseitinCompile_vars_lt c next hfresh
        have hag : ∀ v < n1, a' v = a1 v := by
          intro v hv
          unfold a' updateAssign
          have hne : v ≠ n1 := by omega
          simp [hne]
        rw [evalCNF_agree_below hvars hag]
        exact hsat1
      · rw [evalCNF_gateNot]
        have hvc_ne : vc ≠ n1 := by omega
        have h1 : a' n1 = !(a1 vc) := by unfold a' updateAssign; simp
        have h2 : a' vc = a1 vc := by unfold a' updateAssign; simp [hvc_ne]
        rw [h1, h2]
    · simp only [tseitinCompile, evalCircuit]
      have h1 : a' n1 = !(a1 vc) := by unfold a' updateAssign; simp
      rw [h1, hout1]
  | and l r ihl ihr =>
    simp only [maxVar] at hfresh
    have hfl : maxVar l ≤ next := Nat.le_trans (Nat.le_max_left _ _) hfresh
    rcases ihl next hfl a with ⟨a1, hag1, hsat1, hout1⟩
    let n1 := (tseitinCompile l next).nextVar
    let vl := (tseitinCompile l next).outVar
    have hbl := tseitinCompile_bounds l next
    have hfr : maxVar r ≤ n1 := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans hfresh (by omega))
    rcases ihr n1 hfr a1 with ⟨a2, hag2, hsat2, hout2⟩
    let n2 := (tseitinCompile r n1).nextVar
    let vr := (tseitinCompile r n1).outVar
    have hbr := tseitinCompile_bounds r n1
    let a' := updateAssign a2 n2 (a2 vl && a2 vr)
    have h_a1_r : evalCircuit a1 r = evalCircuit a r :=
      evalCircuit_agree_below (Nat.le_trans (Nat.le_max_right _ _) hfresh) hag1
    have h_a2_vl : a2 vl = a1 vl := hag2 vl hbl.2
    refine ⟨a', ?_, ?_, ?_⟩
    · intro v hv
      have hne : v ≠ n2 := by omega
      have hstep : a' v = a2 v := by unfold a' updateAssign; simp [hne]
      rw [hstep, hag2 v (by omega), hag1 v hv]
    · simp only [tseitinCompile]
      rw [evalCNF_append, Bool.and_eq_true, evalCNF_append, Bool.and_eq_true]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · have hvars := tseitinCompile_vars_lt l next hfl
        have hag : ∀ v < n1, a' v = a1 v := by
          intro v hv
          have hne : v ≠ n2 := by omega
          have hstep : a' v = a2 v := by unfold a' updateAssign; simp [hne]
          rw [hstep, hag2 v hv]
        rw [evalCNF_agree_below hvars hag]
        exact hsat1
      · have hvars := tseitinCompile_vars_lt r n1 hfr
        have hag : ∀ v < n2, a' v = a2 v := by
          intro v hv
          unfold a' updateAssign
          have hne : v ≠ n2 := by omega
          simp [hne]
        rw [evalCNF_agree_below hvars hag]
        exact hsat2
      · rw [evalCNF_gateAnd]
        have hvl_ne : vl ≠ n2 := by omega
        have hvr_ne : vr ≠ n2 := by omega
        have h0 : a' n2 = (a2 vl && a2 vr) := by unfold a' updateAssign; simp
        have h1 : a' vl = a2 vl := by unfold a' updateAssign; simp [hvl_ne]
        have h2 : a' vr = a2 vr := by unfold a' updateAssign; simp [hvr_ne]
        rw [h0, h1, h2]
    · simp only [tseitinCompile, evalCircuit]
      have h0 : a' n2 = (a2 vl && a2 vr) := by unfold a' updateAssign; simp
      rw [h0, h_a2_vl, hout1, hout2, h_a1_r]
  | or l r ihl ihr =>
    simp only [maxVar] at hfresh
    have hfl : maxVar l ≤ next := Nat.le_trans (Nat.le_max_left _ _) hfresh
    rcases ihl next hfl a with ⟨a1, hag1, hsat1, hout1⟩
    let n1 := (tseitinCompile l next).nextVar
    let vl := (tseitinCompile l next).outVar
    have hbl := tseitinCompile_bounds l next
    have hfr : maxVar r ≤ n1 := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans hfresh (by omega))
    rcases ihr n1 hfr a1 with ⟨a2, hag2, hsat2, hout2⟩
    let n2 := (tseitinCompile r n1).nextVar
    let vr := (tseitinCompile r n1).outVar
    have hbr := tseitinCompile_bounds r n1
    let a' := updateAssign a2 n2 (a2 vl || a2 vr)
    have h_a1_r : evalCircuit a1 r = evalCircuit a r :=
      evalCircuit_agree_below (Nat.le_trans (Nat.le_max_right _ _) hfresh) hag1
    have h_a2_vl : a2 vl = a1 vl := hag2 vl hbl.2
    refine ⟨a', ?_, ?_, ?_⟩
    · intro v hv
      have hne : v ≠ n2 := by omega
      have hstep : a' v = a2 v := by unfold a' updateAssign; simp [hne]
      rw [hstep, hag2 v (by omega), hag1 v hv]
    · simp only [tseitinCompile]
      rw [evalCNF_append, Bool.and_eq_true, evalCNF_append, Bool.and_eq_true]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · have hvars := tseitinCompile_vars_lt l next hfl
        have hag : ∀ v < n1, a' v = a1 v := by
          intro v hv
          have hne : v ≠ n2 := by omega
          have hstep : a' v = a2 v := by unfold a' updateAssign; simp [hne]
          rw [hstep, hag2 v hv]
        rw [evalCNF_agree_below hvars hag]
        exact hsat1
      · have hvars := tseitinCompile_vars_lt r n1 hfr
        have hag : ∀ v < n2, a' v = a2 v := by
          intro v hv
          unfold a' updateAssign
          have hne : v ≠ n2 := by omega
          simp [hne]
        rw [evalCNF_agree_below hvars hag]
        exact hsat2
      · rw [evalCNF_gateOr]
        have hvl_ne : vl ≠ n2 := by omega
        have hvr_ne : vr ≠ n2 := by omega
        have h0 : a' n2 = (a2 vl || a2 vr) := by unfold a' updateAssign; simp
        have h1 : a' vl = a2 vl := by unfold a' updateAssign; simp [hvl_ne]
        have h2 : a' vr = a2 vr := by unfold a' updateAssign; simp [hvr_ne]
        rw [h0, h1, h2]
    · simp only [tseitinCompile, evalCircuit]
      have h0 : a' n2 = (a2 vl || a2 vr) := by unfold a' updateAssign; simp
      rw [h0, h_a2_vl, hout1, hout2, h_a1_r]

/--
**Theorem 3 (Concrete Cook–Levin `Circuit-SAT ≤_p 3-SAT` Equisatisfiability)**:
Every general Boolean circuit `c` is satisfiable IFF its linear-size 3-CNF Tseitin
encoding `circuitTo3SAT c` is satisfiable!
-/
theorem circuit_sat_iff_tseitin_3sat (c : BoolCircuit) :
    CircuitSatisfiable c ↔ Satisfiable (circuitTo3SAT c) := by
  constructor
  · rintro ⟨a, ha⟩
    rcases tseitinCompile_complete c (maxVar c) (Nat.le_refl _) a with ⟨a', _, hsat, hout⟩
    refine ⟨a', ?_⟩
    unfold circuitTo3SAT
    simp [evalCNF, evalClause, evalLit, hsat, hout, ha]
  · rintro ⟨a, ha⟩
    unfold circuitTo3SAT at ha
    simp [evalCNF, evalClause, evalLit] at ha
    rcases ha with ⟨hout, hsat⟩
    have hsound := tseitinCompile_sound c (maxVar c) a hsat
    exact ⟨a, by rw [← hsound, hout]⟩

end PvsNP.CookLevin
