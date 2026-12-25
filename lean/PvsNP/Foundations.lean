/-!
# P vs NP — Foundations of Computational Complexity (Infinite-Domain Truths)

Formalizes languages over infinite bitstrings, polynomial growth bounds and their
closure laws (constants, addition, multiplication, powers, composition), complexity
classes `P`, `NP`, `coNP`, Karp polynomial-time many-one reductions, NP-completeness,
and structural collapse theorems — with ZERO `sorry` and ZERO custom axioms.
-/

namespace PvsNP

/-- Infinite domain of binary inputs. -/
abbrev BitString := List Bool

/-- A decision problem (language) over all finite binary strings. -/
abbrev Lang := BitString → Prop

/-- Complement of a language. -/
def complement (L : Lang) : Lang := fun x => ¬ L x

/-- A function `f : Nat → Nat` is polynomially bounded: `∃ c k, ∀ n, f n ≤ c * (n^k + 1)`. -/
def PolyBound (f : Nat → Nat) : Prop :=
  ∃ c k : Nat, ∀ n : Nat, f n ≤ c * (n ^ k + 1)

private theorem nat_pow_le_pow_of_le_exp {n k₁ k₂ : Nat} (h : k₁ ≤ k₂) :
    n ^ k₁ ≤ n ^ k₂ + 1 := by
  cases n with
  | zero =>
    cases k₁ with
    | zero => simp
    | succ m =>
      have h0 : 0 ^ (m + 1) = 0 := Nat.zero_pow (Nat.succ_pos m)
      rw [h0]
      exact Nat.zero_le _
  | succ m =>
    have h1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    have hpow : (m + 1) ^ k₁ ≤ (m + 1) ^ k₂ := Nat.pow_le_pow_right h1 h
    omega

private theorem pow_add_one_bound (n a b : Nat) :
    (n ^ a + 1) * (n ^ b + 1) ≤ 4 * (n ^ (a + b) + 1) := by
  have ha : n ^ a ≤ n ^ (a + b) + 1 := nat_pow_le_pow_of_le_exp (Nat.le_add_right a b)
  have hb : n ^ b ≤ n ^ (a + b) + 1 := nat_pow_le_pow_of_le_exp (Nat.le_add_left b a)
  have hmul : n ^ a * n ^ b = n ^ (a + b) := (Nat.pow_add n a b).symm
  have h1 : (n ^ a + 1) * (n ^ b + 1) = n ^ a * n ^ b + n ^ a + n ^ b + 1 := by
    rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
    simp [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  rw [h1, hmul]
  omega

/-- Every constant function is polynomially bounded. -/
theorem polyBound_const (m : Nat) : PolyBound (fun _ => m) := by
  refine ⟨m, 0, ?_⟩
  intro n
  dsimp
  have : m * (n ^ 0 + 1) = m * 2 := by simp
  omega

/-- The identity function `n ↦ n` is polynomially bounded. -/
theorem polyBound_id : PolyBound (fun n => n) := by
  refine ⟨1, 1, ?_⟩
  intro n
  simp

/-- Sum of two polynomially bounded functions is polynomially bounded. -/
theorem polyBound_add {f g : Nat → Nat} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n => f n + g n) := by
  rcases hf with ⟨c₁, k₁, h₁⟩
  rcases hg with ⟨c₂, k₂, h₂⟩
  refine ⟨2 * (c₁ + c₂), k₁ + k₂, ?_⟩
  intro n
  have hf_n := h₁ n
  have hg_n := h₂ n
  have ha : n ^ k₁ ≤ n ^ (k₁ + k₂) + 1 := nat_pow_le_pow_of_le_exp (Nat.le_add_right k₁ k₂)
  have hb : n ^ k₂ ≤ n ^ (k₁ + k₂) + 1 := nat_pow_le_pow_of_le_exp (Nat.le_add_left k₂ k₁)
  have h1' : c₁ * (n ^ k₁ + 1) ≤ c₁ * (2 * (n ^ (k₁ + k₂) + 1)) := by
    apply Nat.mul_le_mul_left
    omega
  have h2' : c₂ * (n ^ k₂ + 1) ≤ c₂ * (2 * (n ^ (k₁ + k₂) + 1)) := by
    apply Nat.mul_le_mul_left
    omega
  have hsum :
      c₁ * (2 * (n ^ (k₁ + k₂) + 1)) + c₂ * (2 * (n ^ (k₁ + k₂) + 1)) =
        2 * (c₁ + c₂) * (n ^ (k₁ + k₂) + 1) := by
    rw [← Nat.add_mul, ← Nat.mul_assoc, Nat.mul_comm (c₁ + c₂) 2]
  dsimp
  exact Nat.le_trans (Nat.add_le_add (Nat.le_trans hf_n h1') (Nat.le_trans hg_n h2')) (Nat.le_of_eq hsum)

/-- Product of two polynomially bounded functions is polynomially bounded. -/
theorem polyBound_mul {f g : Nat → Nat} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n => f n * g n) := by
  rcases hf with ⟨c₁, k₁, h₁⟩
  rcases hg with ⟨c₂, k₂, h₂⟩
  refine ⟨4 * c₁ * c₂, k₁ + k₂, ?_⟩
  intro n
  have hm : f n * g n ≤ (c₁ * (n ^ k₁ + 1)) * (c₂ * (n ^ k₂ + 1)) :=
    Nat.mul_le_mul (h₁ n) (h₂ n)
  have hrearr :
      (c₁ * (n ^ k₁ + 1)) * (c₂ * (n ^ k₂ + 1)) =
        (c₁ * c₂) * ((n ^ k₁ + 1) * (n ^ k₂ + 1)) := by
    simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have hpow := pow_add_one_bound n k₁ k₂
  have hstep :
      (c₁ * c₂) * ((n ^ k₁ + 1) * (n ^ k₂ + 1)) ≤
        (c₁ * c₂) * (4 * (n ^ (k₁ + k₂) + 1)) :=
    Nat.mul_le_mul_left (c₁ * c₂) hpow
  have hfin :
      (c₁ * c₂) * (4 * (n ^ (k₁ + k₂) + 1)) =
        (4 * c₁ * c₂) * (n ^ (k₁ + k₂) + 1) := by
    simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  exact Nat.le_trans hm (by rw [hrearr, ← hfin]; exact hstep)

/-- Any fixed natural power of a polynomially bounded function is polynomially bounded. -/
theorem polyBound_pow {f : Nat → Nat} (hf : PolyBound f) :
    ∀ m : Nat, PolyBound (fun n => (f n) ^ m)
  | 0 => by
    simpa using polyBound_const 1
  | m + 1 => by
    have ih := polyBound_pow hf m
    simpa [Nat.pow_succ] using polyBound_mul ih hf

/-- Composition of two polynomially bounded functions is polynomially bounded. -/
theorem polyBound_comp {f g : Nat → Nat} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n => f (g n)) := by
  rcases hf with ⟨c, k, h_f⟩
  have hgk : PolyBound (fun n => (g n) ^ k) := polyBound_pow hg k
  have hgk1 : PolyBound (fun n => (g n) ^ k + 1) := polyBound_add hgk (polyBound_const 1)
  have hscaled : PolyBound (fun n => c * ((g n) ^ k + 1)) := polyBound_mul (polyBound_const c) hgk1
  rcases hscaled with ⟨C, K, hCK⟩
  refine ⟨C, K, ?_⟩
  intro n
  exact Nat.le_trans (h_f (g n)) (hCK n)

/-- Monotone polynomial upper bound helper: if `f n ≤ g n` for all `n` and `g` is
polynomially bounded, then `f` is polynomially bounded. -/
theorem polyBound_of_le {f g : Nat → Nat} (hle : ∀ n, f n ≤ g n) (hg : PolyBound g) :
    PolyBound f := by
  rcases hg with ⟨c, k, h⟩
  exact ⟨c, k, fun n => Nat.le_trans (hle n) (h n)⟩

/--
Abstract polynomial-time computation model (`PolySystem`).
Any standard model of deterministic polynomial-time computation (Turing machines,
RAM machines, Cobham function algebra) instantiates this structure without axioms.
-/
structure PolySystem where
  /-- Polynomial-time computable string transformations. -/
  PolyFn : (BitString → BitString) → Prop
  /-- Polynomial-time unary Boolean deciders. -/
  PolyDecider : (BitString → Bool) → Prop
  /-- Polynomial-time binary Boolean verifiers `v x w`. -/
  PolyBinDecider : (BitString → BitString → Bool) → Prop
  polyFn_id : PolyFn (fun x => x)
  polyFn_comp : ∀ {f g}, PolyFn f → PolyFn g → PolyFn (fun x => g (f x))
  polyFn_len_bound : ∀ {f}, PolyFn f → ∃ b : Nat → Nat, PolyBound b ∧ ∀ x, (f x).length ≤ b x.length
  polyDecider_comp : ∀ {f d}, PolyFn f → PolyDecider d → PolyDecider (fun x => d (f x))
  polyDecider_not : ∀ {d}, PolyDecider d → PolyDecider (fun x => !d x)
  polyBin_of_unary : ∀ {d}, PolyDecider d → PolyBinDecider (fun x _ => d x)
  polyBin_comp_left : ∀ {f v}, PolyFn f → PolyBinDecider v → PolyBinDecider (fun x w => v (f x) w)
  polyBin_guard_poly :
    ∀ {v} (c k : Nat), PolyBinDecider v →
      PolyBinDecider (fun x w => decide (w.length ≤ c * (x.length ^ k + 1)) && v x w)

/-- Class `P`: languages decided by a polynomial-time decider. -/
def InP (S : PolySystem) (L : Lang) : Prop :=
  ∃ d : BitString → Bool, S.PolyDecider d ∧ ∀ x, L x ↔ d x = true

/-- Class `NP`: languages with a polynomial-time verifier and polynomially bounded witness. -/
def InNP (S : PolySystem) (L : Lang) : Prop :=
  ∃ (v : BitString → BitString → Bool) (c k : Nat),
    S.PolyBinDecider v ∧
    ∀ x, L x ↔ ∃ w : BitString, w.length ≤ c * (x.length ^ k + 1) ∧ v x w = true

/-- Class `coNP`: languages whose complement is in `NP`. -/
def InCoNP (S : PolySystem) (L : Lang) : Prop :=
  InNP S (complement L)

/-- Polynomial-time Karp (many-one) reduction `L₁ ≤_p L₂`. -/
def KarpReduces (S : PolySystem) (L₁ L₂ : Lang) : Prop :=
  ∃ f : BitString → BitString, S.PolyFn f ∧ ∀ x, L₁ x ↔ L₂ (f x)

/-- `L` is NP-hard under Karp reductions. -/
def NPHard (S : PolySystem) (L : Lang) : Prop :=
  ∀ L' : Lang, InNP S L' → KarpReduces S L' L

/-- `L` is NP-complete: in `NP` and `NP`-hard. -/
def NPComplete (S : PolySystem) (L : Lang) : Prop :=
  InNP S L ∧ NPHard S L

/-- The central question: `P = NP` (given `P ⊆ NP`, equivalent to `∀ L, InNP S L → InP S L`). -/
def P_eq_NP (S : PolySystem) : Prop :=
  ∀ L : Lang, InNP S L → InP S L

/-- The open question `NP = coNP`. -/
def NP_eq_coNP (S : PolySystem) : Prop :=
  ∀ L : Lang, InNP S L ↔ InCoNP S L

/-- Theorem 1: `P ⊆ NP` (every deterministic poly-time decider is a trivial verifier). -/
theorem P_subset_NP (S : PolySystem) (L : Lang) (h : InP S L) : InNP S L := by
  rcases h with ⟨d, hd, hspec⟩
  refine ⟨fun x _ => d x, 0, 0, S.polyBin_of_unary hd, ?_⟩
  intro x
  constructor
  · intro hx
    exact ⟨[], by simp, (hspec x).mp hx⟩
  · rintro ⟨_, _, hdx⟩
    exact (hspec x).mpr hdx

/-- Theorem 2: `P` is closed under complement (`P = coP`). -/
theorem P_closed_complement (S : PolySystem) (L : Lang) (h : InP S L) :
    InP S (complement L) := by
  rcases h with ⟨d, hd, hspec⟩
  refine ⟨fun x => !d x, S.polyDecider_not hd, ?_⟩
  intro x
  unfold complement
  rw [hspec x]
  cases hdx : d x <;> simp [hdx]

/-- Theorem 3: `P ⊆ coNP`. -/
theorem P_subset_coNP (S : PolySystem) (L : Lang) (h : InP S L) : InCoNP S L :=
  P_subset_NP S (complement L) (P_closed_complement S L h)

/-- Theorem 4: Karp reductions are reflexive. -/
theorem karp_refl (S : PolySystem) (L : Lang) : KarpReduces S L L :=
  ⟨fun x => x, S.polyFn_id, fun _ => Iff.rfl⟩

/-- Theorem 5: Karp reductions are transitive. -/
theorem karp_trans (S : PolySystem) {L₁ L₂ L₃ : Lang}
    (h₁₂ : KarpReduces S L₁ L₂) (h₂₃ : KarpReduces S L₂ L₃) :
    KarpReduces S L₁ L₃ := by
  rcases h₁₂ with ⟨f, hf, hspec₁⟩
  rcases h₂₃ with ⟨g, hg, hspec₂⟩
  refine ⟨fun x => g (f x), S.polyFn_comp hf hg, ?_⟩
  intro x
  exact (hspec₁ x).trans (hspec₂ (f x))

/-- Theorem 6: `P` is downward-closed under Karp reductions. -/
theorem P_closed_karp (S : PolySystem) {L₁ L₂ : Lang}
    (hred : KarpReduces S L₁ L₂) (h₂ : InP S L₂) : InP S L₁ := by
  rcases hred with ⟨f, hf, hrf⟩
  rcases h₂ with ⟨d, hd, hspec⟩
  refine ⟨fun x => d (f x), S.polyDecider_comp hf hd, ?_⟩
  intro x
  exact (hrf x).trans (hspec (f x))

/-- Theorem 7: `NP` is downward-closed under Karp reductions. -/
theorem NP_closed_karp (S : PolySystem) {L₁ L₂ : Lang}
    (hred : KarpReduces S L₁ L₂) (h₂ : InNP S L₂) : InNP S L₁ := by
  rcases hred with ⟨f, hf, hrf⟩
  rcases h₂ with ⟨v, c, k, hv, hspec⟩
  rcases S.polyFn_len_bound hf with ⟨bf, hbf, hlen⟩
  have hcomp : PolyBound (fun n => c * ((bf n) ^ k + 1)) :=
    polyBound_comp (f := fun m => c * (m ^ k + 1)) ⟨c, k, fun _ => Nat.le_refl _⟩ hbf
  rcases hcomp with ⟨C, K, hCK⟩
  have hv_guard : S.PolyBinDecider (fun y w => decide (w.length ≤ c * (y.length ^ k + 1)) && v y w) :=
    S.polyBin_guard_poly c k hv
  have hv_comp : S.PolyBinDecider (fun x w => decide (w.length ≤ c * ((f x).length ^ k + 1)) && v (f x) w) :=
    S.polyBin_comp_left hf hv_guard
  refine ⟨fun x w => decide (w.length ≤ c * ((f x).length ^ k + 1)) && v (f x) w, C, K, hv_comp, ?_⟩
  intro x
  rw [hrf x, hspec (f x)]
  constructor
  · rintro ⟨w, hwlen, hvw⟩
    have hpow : (f x).length ^ k ≤ (bf x.length) ^ k := Nat.pow_le_pow_left (hlen x) k
    have hmul : c * ((f x).length ^ k + 1) ≤ c * ((bf x.length) ^ k + 1) :=
      Nat.mul_le_mul_left c (Nat.succ_le_succ hpow)
    have hbound : w.length ≤ C * (x.length ^ K + 1) :=
      Nat.le_trans hwlen (Nat.le_trans hmul (hCK x.length))
    refine ⟨w, hbound, ?_⟩
    simp [hwlen, hvw]
  · rintro ⟨w, _, hcheck⟩
    simp [Bool.and_eq_true] at hcheck
    exact ⟨w, hcheck.1, hcheck.2⟩

/-- Theorem 8: `coNP` is downward-closed under Karp reductions. -/
theorem coNP_closed_karp (S : PolySystem) {L₁ L₂ : Lang}
    (hred : KarpReduces S L₁ L₂) (h₂ : InCoNP S L₂) : InCoNP S L₁ := by
  rcases hred with ⟨f, hf, hrf⟩
  have hcomp_red : KarpReduces S (complement L₁) (complement L₂) :=
    ⟨f, hf, fun x => not_congr (hrf x)⟩
  exact NP_closed_karp S hcomp_red h₂

/-- Theorem 9: NP-completeness transfers along Karp reductions. -/
theorem NPComplete_transfer (S : PolySystem) {L₁ L₂ : Lang}
    (hc₁ : NPComplete S L₁) (hnp₂ : InNP S L₂) (hred : KarpReduces S L₁ L₂) :
    NPComplete S L₂ := by
  refine ⟨hnp₂, ?_⟩
  intro L' hL'
  exact karp_trans S (hc₁.2 L' hL') hred

/-- Theorem 10 (Cook–Levin–Karp Equivalence):
If `L` is NP-complete, then `L ∈ P ↔ P = NP`. -/
theorem NPComplete_in_P_iff_P_eq_NP (S : PolySystem) {L : Lang} (hc : NPComplete S L) :
    InP S L ↔ P_eq_NP S := by
  constructor
  · intro hP L' hNP'
    exact P_closed_karp S (hc.2 L' hNP') hP
  · intro hEq
    exact hEq L hc.1

/-- Theorem 11: `P = NP` implies `NP = coNP`. -/
theorem P_eq_NP_implies_NP_eq_coNP (S : PolySystem) (h : P_eq_NP S) : NP_eq_coNP S := by
  intro L
  constructor
  · intro hNP
    exact P_subset_coNP S L (h L hNP)
  · intro hcoNP
    have hPcomp : InP S (complement L) := h (complement L) hcoNP
    have hPcc : InP S (complement (complement L)) := P_closed_complement S (complement L) hPcomp
    rcases hPcc with ⟨d, hd, hspec⟩
    apply P_subset_NP S L
    refine ⟨d, hd, ?_⟩
    intro x
    have hdx := hspec x
    unfold complement at hdx
    constructor
    · intro hx
      exact hdx.mp (fun hn => hn hx)
    · intro hdt
      exact Classical.byContradiction (fun hn => (hdx.mpr hdt) hn)

/-- Theorem 12 (Contrapositive Separation Path): `NP ≠ coNP → P ≠ NP`. -/
theorem NP_neq_coNP_implies_P_neq_NP (S : PolySystem) (h : ¬ NP_eq_coNP S) : ¬ P_eq_NP S :=
  fun heq => h (P_eq_NP_implies_NP_eq_coNP S heq)

/-- Theorem 13: If ANY NP-complete language is in `coNP`, then `NP = coNP`. -/
theorem NPComplete_in_coNP_implies_NP_eq_coNP (S : PolySystem) {L : Lang}
    (hc : NPComplete S L) (hco : InCoNP S L) : NP_eq_coNP S := by
  intro L'
  constructor
  · intro hNP'
    exact coNP_closed_karp S (hc.2 L' hNP') hco
  · intro hcoNP'
    have hcc : InCoNP S (complement L') := coNP_closed_karp S (hc.2 (complement L') hcoNP') hco
    rcases hcc with ⟨v, c, k, hv, hspec⟩
    refine ⟨v, c, k, hv, ?_⟩
    intro x
    have hx := hspec x
    unfold complement at hx
    constructor
    · intro hLx
      exact hx.mp (fun hn => hn hLx)
    · intro hw
      exact Classical.byContradiction (fun hn => (hx.mpr hw) hn)

end PvsNP
