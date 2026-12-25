import PvsNP.BooleanCircuits

/-!
# P vs NP — Concrete Exponential Depth-2 Circuit Lower Bounds for `PARITY_n`

Proves from scratch over the infinite family `n : Nat` (ZERO `sorry`, ZERO custom axioms):
  1. `parity_dnf_exponential_lower_bound`:
     For EVERY `n ≥ 1`, ANY DNF circuit computing `PARITY_n` MUST have at least `2 ^ (n - 1)` terms.
  2. `parity_cnf_exponential_lower_bound`:
     For EVERY `n ≥ 1`, ANY CNF circuit computing `PARITY_n` MUST have at least `2 ^ (n - 1)` clauses.

This establishes a genuine concrete super-polynomial / exponential lower bound against
unbounded-fanin depth-2 Boolean circuits (`AC⁰` depth 2) in the Lean 4 kernel!
-/

namespace PvsNP.CircuitLowerBounds

open PvsNP.Boolean

/-! ### Part 1: Depth-2 DNF Circuits & `PARITY_n` -/

/-- A DNF term is a conjunction of literals. -/
abbrev Term := List Lit

/-- A DNF circuit is a disjunction of terms. -/
abbrev DNF := List Term

/-- Evaluate a conjunction term (empty term is `true`). -/
def evalTerm (a : Assignment) : Term → Bool
  | [] => true
  | l :: ls => evalLit a l && evalTerm a ls

/-- Evaluate a DNF circuit (empty DNF is `false`). -/
def evalDNF (a : Assignment) : DNF → Bool
  | [] => false
  | t :: ts => evalTerm a t || evalDNF a ts

/-- Does variable `v` occur in term `t`? -/
def varInTerm (v : Nat) : Term → Prop
  | [] => False
  | l :: ls => l.var = v ∨ varInTerm v ls

/-- Parity of variables `offset, offset+1, ..., offset+k-1`. -/
def parityFrom : Nat → Nat → Assignment → Bool
  | _, 0, _ => false
  | offset, k + 1, a => xor (a offset) (parityFrom (offset + 1) k a)

/-- `PARITY_n(a) = a(0) ⊕ a(1) ⊕ ... ⊕ a(n-1)`. -/
def parity (n : Nat) (a : Assignment) : Bool :=
  parityFrom 0 n a

/-- Updating a variable outside `[offset, offset + k)` leaves `parityFrom` unchanged. -/
theorem parityFrom_update_outside (offset k v : Nat) (val : Bool) (a : Assignment)
    (hout : v < offset ∨ offset + k ≤ v) :
    parityFrom offset k (updateAssign a v val) = parityFrom offset k a := by
  induction k generalizing offset with
  | zero => rfl
  | succ m ih =>
    unfold parityFrom
    have hne : offset ≠ v := by omega
    have hhead : updateAssign a v val offset = a offset := by
      unfold updateAssign; simp [hne]
    have hout' : v < offset + 1 ∨ (offset + 1) + m ≤ v := by omega
    rw [hhead, ih (offset + 1) hout']

/-- Flipping any bit `i ∈ [offset, offset + k)` flips `parityFrom`. -/
theorem parityFrom_flip (offset k i : Nat) (a : Assignment)
    (hlo : offset ≤ i) (hhi : i < offset + k) :
    parityFrom offset k (updateAssign a i (!(a i))) = !(parityFrom offset k a) := by
  induction k generalizing offset with
  | zero => omega
  | succ m ih =>
    unfold parityFrom
    by_cases heq : i = offset
    · subst heq
      have hhead : updateAssign a i (!(a i)) i = !(a i) := by
        unfold updateAssign; simp
      have htail : parityFrom (i + 1) m (updateAssign a i (!(a i))) = parityFrom (i + 1) m a :=
        parityFrom_update_outside (i + 1) m i (!(a i)) a (Or.inl (Nat.lt_succ_self i))
      rw [hhead, htail]
      cases a i <;> cases parityFrom (i + 1) m a <;> rfl
    · have hhead : updateAssign a i (!(a i)) offset = a offset := by
        unfold updateAssign
        have hne : offset ≠ i := fun h => heq h.symm
        simp [hne]
      have hlo' : offset + 1 ≤ i := by omega
      have hhi' : i < (offset + 1) + m := by omega
      rw [hhead, ih (offset + 1) hlo' hhi']
      cases a offset <;> cases parityFrom (offset + 1) m a <;> rfl

/-- Key Sensitivity Lemma: `PARITY_n` has full sensitivity `n` at EVERY input! -/
theorem parity_flip (n i : Nat) (a : Assignment) (hi : i < n) :
    parity n (updateAssign a i (!(a i))) = !(parity n a) :=
  parityFrom_flip 0 n i a (Nat.zero_le i) (by omega)

/-- Updating a variable not occurring in a term preserves its truth value. -/
theorem evalTerm_update_fresh (a : Assignment) (v : Nat) (val : Bool) (t : Term)
    (hf : ¬ varInTerm v t) :
    evalTerm (updateAssign a v val) t = evalTerm a t := by
  induction t with
  | nil => rfl
  | cons l ls ih =>
    have hne : l.var ≠ v := fun h => hf (Or.inl h)
    have hrest : ¬ varInTerm v ls := fun h => hf (Or.inr h)
    have hlit : evalLit (updateAssign a v val) l = evalLit a l := by
      unfold evalLit updateAssign; simp [hne]
    simp [evalTerm, hlit, ih hrest]

private theorem evalDNF_true_iff_mem (a : Assignment) (d : DNF) :
    evalDNF a d = true ↔ ∃ t ∈ d, evalTerm a t = true := by
  induction d with
  | nil => simp [evalDNF]
  | cons t ts ih => simp [evalDNF, Bool.or_eq_true, ih]

private theorem evalTerm_true_iff_mem (a : Assignment) (t : Term) :
    evalTerm a t = true ↔ ∀ l ∈ t, evalLit a l = true := by
  induction t with
  | nil => simp [evalTerm]
  | cons l ls ih => simp [evalTerm, Bool.and_eq_true, ih]

private theorem varInTerm_iff_mem (v : Nat) (t : Term) :
    varInTerm v t ↔ ∃ l ∈ t, l.var = v := by
  induction t with
  | nil => simp [varInTerm]
  | cons l ls ih =>
    constructor
    · rintro (h | h)
      · exact ⟨l, List.Mem.head _, h⟩
      · rcases ih.mp h with ⟨l', hm, hv⟩
        exact ⟨l', List.Mem.tail _ hm, hv⟩
    · rintro ⟨l', hm, hv⟩
      cases hm with
      | head => exact Or.inl hv
      | tail _ htl => exact Or.inr (ih.mpr ⟨l', htl, hv⟩)

/-- Every satisfiable term of a DNF computing `PARITY_n` MUST depend on ALL `n` variables. -/
theorem parity_dnf_term_uses_all_vars (n : Nat) (d : DNF)
    (hcomp : ∀ a, evalDNF a d = parity n a)
    (t : Term) (ht : t ∈ d) (a : Assignment) (ha : evalTerm a t = true)
    (i : Nat) (hi : i < n) :
    varInTerm i t := by
  by_cases hv : varInTerm i t
  · exact hv
  · exfalso
    have hpar_a : parity n a = true := by
      rw [← hcomp a]
      exact (evalDNF_true_iff_mem a d).mpr ⟨t, ht, ha⟩
    let a' := updateAssign a i (!(a i))
    have ht' : evalTerm a' t = true := by
      rw [evalTerm_update_fresh a i (!(a i)) t hv]
      exact ha
    have hpar_a' : parity n a' = true := by
      rw [← hcomp a']
      exact (evalDNF_true_iff_mem a' d).mpr ⟨t, ht, ht'⟩
    have hflip : parity n a' = !(parity n a) := parity_flip n i a hi
    rw [hpar_a] at hflip
    rw [hflip] at hpar_a'
    cases hpar_a'

/-- Therefore, each term in a DNF computing `PARITY_n` accepts AT MOST ONE input on `0 .. n-1`! -/
theorem parity_dnf_term_unique_input (n : Nat) (d : DNF)
    (hcomp : ∀ a, evalDNF a d = parity n a)
    (t : Term) (ht : t ∈ d) (a b : Assignment)
    (ha : evalTerm a t = true) (hb : evalTerm b t = true) :
    ∀ i < n, a i = b i := by
  intro i hi
  have hv := parity_dnf_term_uses_all_vars n d hcomp t ht a ha i hi
  rcases (varInTerm_iff_mem i t).mp hv with ⟨l, hl_mem, hl_var⟩
  have hla := (evalTerm_true_iff_mem a t).mp ha l hl_mem
  have hlb := (evalTerm_true_iff_mem b t).mp hb l hl_mem
  unfold evalLit at hla hlb
  rw [hl_var] at hla hlb
  cases hp : l.pos
  · rw [hp] at hla hlb
    simp at hla hlb
    rw [hla, hlb]
  · rw [hp] at hla hlb
    simp at hla hlb
    rw [hla, hlb]

/-! ### Part 2: Exact Enumeration of All `2^(n-1)` Odd-Parity Bitstrings -/

/-- Parity of a concrete bitstring. -/
def parityList : List Bool → Bool
  | [] => false
  | b :: bs => xor b (parityList bs)

/-- Convert a finite bitstring into an infinite `Assignment` (zero-padded). -/
def toAssign (xs : List Bool) : Assignment :=
  fun i => xs.getD i false

private theorem parityFrom_shift (offset k : Nat) (a : Assignment) :
    parityFrom (offset + 1) k a = parityFrom offset k (fun i => a (i + 1)) := by
  induction k generalizing offset with
  | zero => rfl
  | succ m ih =>
    unfold parityFrom
    rw [ih (offset + 1)]

private theorem parity_toAssign (xs : List Bool) :
    parity xs.length (toAssign xs) = parityList xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    have hhead : toAssign (b :: bs) 0 = b := rfl
    have hshift :
        parityFrom 1 bs.length (toAssign (b :: bs)) =
          parityFrom 0 bs.length (fun i => toAssign (b :: bs) (i + 1)) :=
      parityFrom_shift 0 bs.length (toAssign (b :: bs))
    have hfun : (fun i => toAssign (b :: bs) (i + 1)) = toAssign bs := by
      funext i
      rfl
    show xor (toAssign (b :: bs) 0) (parityFrom 1 bs.length (toAssign (b :: bs))) =
      xor b (parityList bs)
    rw [hhead, hshift, hfun]
    exact congrArg (xor b) ih

/-- All `2^k` bitstrings of length `k`. -/
def allStrings : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 =>
    (allStrings k).map (false :: ·) ++ (allStrings k).map (true :: ·)

/-- All `2^k` odd-parity bitstrings of length `k + 1`. -/
def oddStrings (k : Nat) : List (List Bool) :=
  (allStrings k).map (fun xs => (!(parityList xs)) :: xs)

private theorem allStrings_length (k : Nat) : (allStrings k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp [allStrings, ih, Nat.pow_succ]
    omega

private theorem allStrings_mem_len (k : Nat) (xs : List Bool) (h : xs ∈ allStrings k) :
    xs.length = k := by
  induction k generalizing xs with
  | zero =>
    simp [allStrings] at h
    subst h
    rfl
  | succ m ih =>
    simp [allStrings] at h
    rcases h with ⟨ys, hys, rfl⟩ | ⟨ys, hys, rfl⟩
    · simp [ih ys hys]
    · simp [ih ys hys]

private theorem list_nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y)
    {l : List α} (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd ⊢
    refine ⟨?_, ih hnd.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, heq⟩
    have hxy := hinj y x heq
    subst hxy
    exact hnd.1 hy

private theorem list_nodup_append {α : Type} {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (hdisj : ∀ a ∈ l₁, a ∉ l₂) :
    (l₁ ++ l₂).Nodup := by
  induction l₁ with
  | nil => simpa using h₂
  | cons x xs ih =>
    rw [List.nodup_cons] at h₁
    simp only [List.cons_append, List.nodup_cons]
    refine ⟨?_, ih h₁.2 (fun a ha => hdisj a (List.Mem.tail _ ha))⟩
    intro hmem
    rcases List.mem_append.mp hmem with hxs | hl₂
    · exact h₁.1 hxs
    · exact hdisj x (List.Mem.head _) hl₂

private theorem allStrings_nodup (k : Nat) : (allStrings k).Nodup := by
  induction k with
  | zero => simp [allStrings]
  | succ m ih =>
    unfold allStrings
    refine list_nodup_append ?_ ?_ ?_
    · exact list_nodup_map_inj (fun _ _ h => (List.cons.inj h).2) ih
    · exact list_nodup_map_inj (fun _ _ h => (List.cons.inj h).2) ih
    · intro a ha hb
      rcases List.mem_map.mp ha with ⟨x, _, rfl⟩
      rcases List.mem_map.mp hb with ⟨y, _, heq⟩
      cases heq

private theorem oddStrings_length (k : Nat) : (oddStrings k).length = 2 ^ k := by
  simp [oddStrings, allStrings_length]

private theorem oddStrings_nodup (k : Nat) : (oddStrings k).Nodup :=
  list_nodup_map_inj (fun _ _ h => (List.cons.inj h).2) (allStrings_nodup k)

private theorem oddStrings_spec (k : Nat) (xs : List Bool) (h : xs ∈ oddStrings k) :
    xs.length = k + 1 ∧ parity (k + 1) (toAssign xs) = true := by
  rcases List.mem_map.mp h with ⟨ys, hys, rfl⟩
  have hlen : ys.length = k := allStrings_mem_len k ys hys
  have hlen' : ((!(parityList ys)) :: ys).length = k + 1 := by simp [hlen]
  refine ⟨hlen', ?_⟩
  rw [← hlen', parity_toAssign]
  unfold parityList
  cases parityList ys <;> rfl

private theorem list_eq_of_getD_eq :
    ∀ (xs ys : List Bool), xs.length = ys.length →
      (∀ i < xs.length, xs.getD i false = ys.getD i false) → xs = ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, hget => by
    have h0 : x = y := hget 0 (Nat.succ_pos _)
    have htail : xs = ys := list_eq_of_getD_eq xs ys (Nat.succ.inj hlen) fun i hi =>
      hget (i + 1) (Nat.succ_lt_succ hi)
    rw [h0, htail]

/-! ### Part 3: Combinatorial Counting / Pigeonhole Lower Bound on List Length -/

private theorem length_erase_lt {α : Type} [DecidableEq α] {y : α} {ys : List α} (h : y ∈ ys) :
    (ys.erase y).length + 1 = ys.length := by
  induction ys with
  | nil => cases h
  | cons hd tl ih =>
    by_cases heq : hd = y
    · subst heq
      simp [List.erase_cons_head]
    · have hmem_tl : y ∈ tl := by
        cases h with
        | head => exact False.elim (heq rfl)
        | tail _ htl => exact htl
      have hne : (hd == y) = false := beq_false_of_ne heq
      simp [List.erase_cons, hne, ih hmem_tl]

private theorem mem_erase_of_ne {α : Type} [DecidableEq α] {x y : α} {ys : List α}
    (hne : x ≠ y) (hx : x ∈ ys) : x ∈ ys.erase y := by
  induction ys with
  | nil => cases hx
  | cons hd tl ih =>
    by_cases hdy : hd = y
    · subst hdy
      simp [List.erase_cons_head]
      cases hx with
      | head => exact False.elim (hne rfl)
      | tail _ htl => exact htl
    · have hbeq : (hd == y) = false := beq_false_of_ne hdy
      simp [List.erase_cons, hbeq]
      cases hx with
      | head => exact Or.inl rfl
      | tail _ htl => exact Or.inr (ih htl)

/-- If every element of a duplicate-free list `xs` maps to some element of `ys` such that
no two distinct elements of `xs` share the same `y ∈ ys`, then `xs.length ≤ ys.length`. -/
theorem nodup_injective_relation_le_length {α β : Type} [DecidableEq β]
    (P : α → β → Prop) :
    ∀ (xs : List α) (ys : List β),
      xs.Nodup →
      (∀ x ∈ xs, ∃ y ∈ ys, P x y) →
      (∀ y ∈ ys, ∀ x₁ ∈ xs, ∀ x₂ ∈ xs, P x₁ y → P x₂ y → x₁ = x₂) →
      xs.length ≤ ys.length
  | [], _, _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd, hcov, huniq => by
    rw [List.nodup_cons] at hnd
    rcases hcov x (List.Mem.head _) with ⟨y, hy_mem, hPxy⟩
    have hcov' : ∀ x' ∈ xs, ∃ y' ∈ ys.erase y, P x' y' := by
      intro x' hx'
      rcases hcov x' (List.Mem.tail _ hx') with ⟨y', hy'_mem, hPx'y'⟩
      have hne : y' ≠ y := by
        intro heq
        subst heq
        have hxeq := huniq y' hy'_mem x (List.Mem.head _) x' (List.Mem.tail _ hx') hPxy hPx'y'
        subst hxeq
        exact hnd.1 hx'
      exact ⟨y', mem_erase_of_ne hne hy'_mem, hPx'y'⟩
    have huniq' : ∀ y' ∈ ys.erase y, ∀ x₁ ∈ xs, ∀ x₂ ∈ xs, P x₁ y' → P x₂ y' → x₁ = x₂ := by
      intro y' hy' x₁ hx₁ x₂ hx₂ h₁ h₂
      exact huniq y' (List.mem_of_mem_erase hy') x₁ (List.Mem.tail _ hx₁) x₂ (List.Mem.tail _ hx₂) h₁ h₂
    have ih := nodup_injective_relation_le_length P xs (ys.erase y) hnd.2 hcov' huniq'
    have herase := length_erase_lt hy_mem
    simp
    omega

/-! ### Part 4: Main Theorems — Concrete Exponential Lower Bounds for `PARITY_n` -/

/--
**Theorem 1 (Concrete Exponential DNF Lower Bound for `PARITY_n`)**:
For EVERY `n ≥ 1`, ANY DNF circuit `d` computing `PARITY_n` requires at least `2 ^ (n - 1)` terms!
-/
theorem parity_dnf_exponential_lower_bound (n : Nat) (hn : 1 ≤ n) (d : DNF)
    (hcomp : ∀ a, evalDNF a d = parity n a) :
    2 ^ (n - 1) ≤ d.length := by
  cases n with
  | zero => omega
  | succ k =>
    have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
    rw [hsub, ← oddStrings_length k]
    refine nodup_injective_relation_le_length
      (fun xs t => evalTerm (toAssign xs) t = true)
      (oddStrings k) d (oddStrings_nodup k) ?_ ?_
    · intro xs hxs
      have hpar := (oddStrings_spec k xs hxs).2
      rw [← hcomp (toAssign xs)] at hpar
      exact (evalDNF_true_iff_mem (toAssign xs) d).mp hpar
    · intro t ht x₁ hx₁ x₂ hx₂ h₁ h₂
      have hl1 := (oddStrings_spec k x₁ hx₁).1
      have hl2 := (oddStrings_spec k x₂ hx₂).1
      have heq_bits := parity_dnf_term_unique_input (k + 1) d hcomp t ht
        (toAssign x₁) (toAssign x₂) h₁ h₂
      exact list_eq_of_getD_eq x₁ x₂ (hl1.trans hl2.symm) fun i hi =>
        heq_bits i (by omega)

/-! ### Part 5: De Morgan Duality → Concrete Exponential CNF Lower Bound for `PARITY_n` -/

/-- Flip polarity of a literal. -/
def flipLit (l : Lit) : Lit := ⟨l.var, !l.pos⟩

/-- Dualize a CNF clause into a DNF term by De Morgan's law. -/
def dualClause (c : Clause) : Term := c.map flipLit

/-- Dualize a CNF formula into a DNF formula of identical size (`(dualCNF φ).length = φ.length`). -/
def dualCNF (φ : CNF) : DNF := φ.map dualClause

private theorem evalLit_flip (a : Assignment) (l : Lit) :
    evalLit a (flipLit l) = !(evalLit a l) := by
  unfold evalLit flipLit
  cases l.pos <;> cases a l.var <;> rfl

private theorem evalTerm_dualClause (a : Assignment) (c : Clause) :
    evalTerm a (dualClause c) = !(evalClause a c) := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    unfold dualClause at ih ⊢
    simp [evalTerm, evalClause, evalLit_flip, ih, Bool.not_or]

private theorem evalDNF_dualCNF (a : Assignment) (φ : CNF) :
    evalDNF a (dualCNF φ) = !(evalCNF a φ) := by
  induction φ with
  | nil => rfl
  | cons c cs ih =>
    unfold dualCNF at ih ⊢
    simp [evalDNF, evalCNF, evalTerm_dualClause, ih, Bool.not_and]

/-- Flipping bit `0` in every literal of a DNF flips the computed function for `n ≥ 1`. -/
def flipBit0Lit (l : Lit) : Lit :=
  if l.var = 0 then ⟨0, !l.pos⟩ else l

def flipBit0Term (t : Term) : Term := t.map flipBit0Lit
def flipBit0DNF (d : DNF) : DNF := d.map flipBit0Term

private theorem evalLit_flipBit0 (a : Assignment) (l : Lit) :
    evalLit a (flipBit0Lit l) = evalLit (updateAssign a 0 (!(a 0))) l := by
  unfold flipBit0Lit evalLit updateAssign
  by_cases h0 : l.var = 0
  · simp [h0]
    cases l.pos <;> cases a 0 <;> rfl
  · simp [h0]

private theorem evalTerm_flipBit0 (a : Assignment) (t : Term) :
    evalTerm a (flipBit0Term t) = evalTerm (updateAssign a 0 (!(a 0))) t := by
  induction t with
  | nil => rfl
  | cons l ls ih =>
    unfold flipBit0Term at ih ⊢
    simp [evalTerm, evalLit_flipBit0, ih]

private theorem evalDNF_flipBit0 (a : Assignment) (d : DNF) :
    evalDNF a (flipBit0DNF d) = evalDNF (updateAssign a 0 (!(a 0))) d := by
  induction d with
  | nil => rfl
  | cons t ts ih =>
    unfold flipBit0DNF at ih ⊢
    simp [evalDNF, evalTerm_flipBit0, ih]

/--
**Theorem 2 (Concrete Exponential CNF Lower Bound for `PARITY_n`)**:
For EVERY `n ≥ 1`, ANY CNF circuit `φ` computing `PARITY_n` requires at least `2 ^ (n - 1)` clauses!
-/
theorem parity_cnf_exponential_lower_bound (n : Nat) (hn : 1 ≤ n) (φ : CNF)
    (hcomp : ∀ a, evalCNF a φ = parity n a) :
    2 ^ (n - 1) ≤ φ.length := by
  let d : DNF := flipBit0DNF (dualCNF φ)
  have hd_len : d.length = φ.length := by simp [d, flipBit0DNF, dualCNF]
  have hd_comp : ∀ a, evalDNF a d = parity n a := by
    intro a
    dsimp [d]
    rw [evalDNF_flipBit0, evalDNF_dualCNF, hcomp, parity_flip n 0 a (by omega)]
    cases parity n a <;> rfl
  rw [← hd_len]
  exact parity_dnf_exponential_lower_bound n hn d hd_comp

end PvsNP.CircuitLowerBounds
