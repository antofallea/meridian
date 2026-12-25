import PvsNP.BooleanCircuits
import PvsNP.CircuitLowerBounds
import PvsNP.DecisionTrees

/-!
# P vs NP — Concrete Ben-Sasson–Wigderson (2001) Width-Size Tradeoff Theorem

Proves **Ben-Sasson & Wigderson (JACM 2001), Theorem 3.3** completely from scratch
in pure Lean 4 (ZERO `sorry`, ZERO custom axioms):

  **Theorem (`bsw_tree_width_size_tradeoff`)**:
  Let `φ` be ANY CNF formula of initial clause width `cnfWidth φ ≤ w₀`.
  If `φ` has a tree-like Resolution refutation `p : ResTree φ []` with
  `resLeaves p ≤ 2 ^ b`, then `φ` has a Resolution refutation `q : ResTree φ []`
  of width **`resWidth q ≤ w₀ + b`**!

  **Corollary (`bsw_tree_exponential_size_lower_bound`)**:
  If EVERY Resolution refutation of `φ` requires width strictly greater than `w₀ + b`,
  then EVERY tree-like Resolution refutation of `φ` MUST have exponential size
  **`resLeaves p > 2 ^ b`**!
-/

namespace PvsNP.BSW

open PvsNP.Boolean
open PvsNP.CircuitLowerBounds
open PvsNP.DecisionTrees

/-! ### Part 1: Concrete Resolution Trees (`ResTree`) with Exact Soundness -/

/-- Remove all occurrences of literal `l` from clause `c`. -/
def eraseLit (c : Clause) (l : Lit) : Clause :=
  c.filter (fun x => x != l)

/-- Insert literal `l` into clause `c` without duplicating it. -/
def addLit (l : Lit) (c : Clause) : Clause :=
  if c.contains l then c else l :: c

/-- Maximum clause width of a CNF formula. -/
def cnfWidth : CNF → Nat
  | [] => 0
  | c :: cs => max c.length (cnfWidth cs)

/-- Single-variable partial Boolean restriction setting `v := val`. -/
def singleRestrict (v : Nat) (val : Bool) : Restriction :=
  fun i => if i = v then some val else none

/--
General tree-like Resolution derivation (`ResTree φ c`) with standard weakening:
  - `axiomClause`: any input clause `c ∈ φ`.
  - `weaken`: derives any super-clause `c'` containing all literals of `c` (0 leaf cost).
  - `resolve`: resolves on literal `l` between `p₁ : ResTree φ c₁` and `p₂ : ResTree φ c₂`,
    deriving any clause `c` containing `eraseLit c₁ l` and `eraseLit c₂ (flipLit l)`.
-/
inductive ResTree (φ : CNF) : Clause → Type where
  | axiomClause (c : Clause) (hmem : c ∈ φ) : ResTree φ c
  | weaken (c c' : Clause) (hsub : ∀ x ∈ c, x ∈ c') (p : ResTree φ c) : ResTree φ c'
  | resolve (l : Lit) (c₁ c₂ c : Clause)
      (h₁ : ∀ x ∈ eraseLit c₁ l, x ∈ c)
      (h₂ : ∀ x ∈ eraseLit c₂ (flipLit l), x ∈ c)
      (p₁ : ResTree φ c₁) (p₂ : ResTree φ c₂) :
      ResTree φ c

/-- Number of axiom leaves in a Resolution tree (`S_T`). -/
def resLeaves {φ : CNF} : {c : Clause} → ResTree φ c → Nat
  | _, .axiomClause _ _ => 1
  | _, .weaken _ _ _ p => resLeaves p
  | _, .resolve _ _ _ _ _ _ p₁ p₂ => resLeaves p₁ + resLeaves p₂

/-- Structural height of a Resolution tree (used solely for termination on `weaken`). -/
def resHeight {φ : CNF} : {c : Clause} → ResTree φ c → Nat
  | _, .axiomClause _ _ => 0
  | _, .weaken _ _ _ p => 1 + resHeight p
  | _, .resolve _ _ _ _ _ _ p₁ p₂ => 1 + max (resHeight p₁) (resHeight p₂)

/-- Maximum clause width occurring anywhere in a Resolution tree (`w(π)`). -/
def resWidth {φ : CNF} : {c : Clause} → ResTree φ c → Nat
  | c, .axiomClause _ _ => c.length
  | c', .weaken _ _ _ p => max c'.length (resWidth p)
  | c, .resolve _ _ _ _ _ _ p₁ p₂ => max c.length (max (resWidth p₁) (resWidth p₂))

theorem resLeaves_pos {φ : CNF} {c : Clause} (p : ResTree φ c) : 1 ≤ resLeaves p := by
  induction p with
  | axiomClause _ _ => exact Nat.le_refl 1
  | weaken _ _ _ _ ih => exact ih
  | resolve _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    simp only [resLeaves]
    omega

theorem resWidth_ge_conclusion {φ : CNF} {c : Clause} (p : ResTree φ c) :
    c.length ≤ resWidth p := by
  cases p with
  | axiomClause _ _ => exact Nat.le_refl _
  | weaken _ _ _ _ => exact Nat.le_max_left _ _
  | resolve _ _ _ _ _ _ _ _ => exact Nat.le_max_left _ _

private theorem evalClause_true_iff_mem' (a : Assignment) (c : Clause) :
    evalClause a c = true ↔ ∃ l ∈ c, evalLit a l = true := by
  induction c with
  | nil => simp [evalClause]
  | cons l ls ih => simp [evalClause, Bool.or_eq_true, ih]

private theorem evalCNF_mem_true' (a : Assignment) {φ : CNF} (h : evalCNF a φ = true)
    {c : Clause} (hmem : c ∈ φ) : evalClause a c = true := by
  induction φ with
  | nil => cases hmem
  | cons hd tl ih =>
    simp [evalCNF, Bool.and_eq_true] at h
    cases hmem with
    | head => exact h.1
    | tail _ htl => exact ih h.2 htl

private theorem evalLit_flip' (a : Assignment) (l : Lit) :
    evalLit a (flipLit l) = !(evalLit a l) := by
  unfold evalLit flipLit
  cases l.pos <;> cases a l.var <;> rfl

private theorem mem_eraseLit {c : Clause} {l x : Lit} :
    x ∈ eraseLit c l ↔ x ∈ c ∧ x ≠ l := by
  unfold eraseLit
  simp [List.mem_filter, bne_iff_ne]

/-- Exact Soundness of `ResTree`: every derived clause is semantically entailed by `φ`. -/
theorem resTree_sound {φ : CNF} {c : Clause} (p : ResTree φ c)
    (a : Assignment) (hφ : evalCNF a φ = true) :
    evalClause a c = true := by
  induction p with
  | axiomClause c hmem => exact evalCNF_mem_true' a hφ hmem
  | weaken c c' hsub _ ih =>
    rw [evalClause_true_iff_mem'] at ih ⊢
    rcases ih with ⟨x, hx, ht⟩
    exact ⟨x, hsub x hx, ht⟩
  | resolve l c₁ c₂ c h₁ h₂ _ _ ih₁ ih₂ =>
    rw [evalClause_true_iff_mem'] at ih₁ ih₂ ⊢
    cases hl : evalLit a l
    · rcases ih₁ with ⟨x, hx_mem, hx_true⟩
      have hne : x ≠ l := by
        intro heq; subst heq; rw [hl] at hx_true; cases hx_true
      exact ⟨x, h₁ x (mem_eraseLit.mpr ⟨hx_mem, hne⟩), hx_true⟩
    · rcases ih₂ with ⟨x, hx_mem, hx_true⟩
      have hne : x ≠ flipLit l := by
        intro heq; subst heq
        rw [evalLit_flip', hl] at hx_true
        cases hx_true
      exact ⟨x, h₂ x (mem_eraseLit.mpr ⟨hx_mem, hne⟩), hx_true⟩

/-- Refutation Soundness: `ResTree φ []` certifies `Unsatisfiable φ`! -/
theorem resTree_refutation_implies_unsat {φ : CNF} (p : ResTree φ []) :
    Unsatisfiable φ := by
  rintro ⟨a, ha⟩
  have h := resTree_sound p a ha
  simp [evalClause] at h

/-! ### Part 2: Helper Lemmas for `addLit`, `cnfWidth`, and `singleRestrict` -/

private theorem mem_addLit {l x : Lit} {c : Clause} :
    x ∈ addLit l c ↔ x = l ∨ x ∈ c := by
  unfold addLit
  by_cases hc : c.contains l = true
  · simp only [hc, ↓reduceIte]
    have hmem : l ∈ c := List.mem_of_elem_eq_true hc
    constructor
    · intro hx; exact Or.inr hx
    · rintro (rfl | hx)
      · exact hmem
      · exact hx
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.mem_cons]

private theorem addLit_length_le (l : Lit) (c : Clause) :
    (addLit l c).length ≤ c.length + 1 := by
  unfold addLit
  split <;> simp

private theorem mem_cnfWidth_le {φ : CNF} {c : Clause} (hmem : c ∈ φ) :
    c.length ≤ cnfWidth φ := by
  induction φ with
  | nil => cases hmem
  | cons hd tl ih =>
    unfold cnfWidth
    cases hmem with
    | head => exact Nat.le_max_left _ _
    | tail _ htl => exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)

private theorem cnfWidth_restrict_le (ρ : Restriction) (φ : CNF) :
    cnfWidth (restrictCNF ρ φ) ≤ cnfWidth φ := by
  induction φ with
  | nil => exact Nat.le_refl 0
  | cons c cs ih =>
    simp only [restrictCNF]
    cases hrc : restrictClause ρ c with
    | none =>
      simp only [cnfWidth]
      exact Nat.le_trans ih (Nat.le_max_right _ _)
    | some c' =>
      have hw := restrictClause_width_le ρ c c' hrc
      simp only [cnfWidth]
      omega

private theorem flipLit_involutive (l : Lit) : flipLit (flipLit l) = l := by
  cases l with
  | mk v p => cases p <;> rfl

private theorem lit_ne_flipLit (l : Lit) : l ≠ flipLit l := by
  cases l with
  | mk v p =>
    intro h
    have hp := congrArg Lit.pos h
    cases p <;> cases hp

private theorem singleRestrict_clause_spec (l : Lit) (c : Clause) :
    (restrictClause (singleRestrict l.var (!l.pos)) c = none ↔ flipLit l ∈ c) ∧
    (∀ c', restrictClause (singleRestrict l.var (!l.pos)) c = some c' →
      c' = eraseLit c l ∧ flipLit l ∉ c) := by
  induction c with
  | nil =>
    simp [restrictClause, eraseLit]
  | cons x xs ih =>
    have hstep :
        restrictClause (singleRestrict l.var (!l.pos)) (x :: xs) =
          match restrictLit (singleRestrict l.var (!l.pos)) x with
          | Sum.inl true => none
          | Sum.inl false => restrictClause (singleRestrict l.var (!l.pos)) xs
          | Sum.inr l' =>
            match restrictClause (singleRestrict l.var (!l.pos)) xs with
            | none => none
            | some rest => some (l' :: rest) := rfl
    rw [hstep]
    by_cases hv : x.var = l.var
    · have hrl : restrictLit (singleRestrict l.var (!l.pos)) x = Sum.inl (if x.pos then !l.pos else !!l.pos) := by
        unfold restrictLit singleRestrict; simp [hv]
      rw [hrl]
      by_cases hp : x.pos = l.pos
      · have hxl : x = l := by
          cases x; cases l; simp at hv hp; subst hv; subst hp; rfl
        have hne_flip : x ≠ flipLit l := by rw [hxl]; exact lit_ne_flipLit l
        have heval : (if x.pos = true then !l.pos else !!l.pos) = false := by
          rw [hp]; cases l.pos <;> rfl
        simp only [heval]
        refine ⟨?_, ?_⟩
        · rw [ih.1]
          constructor
          · intro h; exact List.Mem.tail _ h
          · intro h
            cases h with
            | head => exact False.elim (hne_flip rfl)
            | tail _ htl => exact htl
        · intro c' hc'
          rcases ih.2 c' hc' with ⟨heq, hnot⟩
          refine ⟨?_, ?_⟩
          · simp [eraseLit, hxl, heq]
          · intro hmem
            cases hmem with
            | head => exact hne_flip rfl
            | tail _ htl => exact hnot htl
      · have hxflip : x = flipLit l := by
          cases x with | mk xv xp =>
          cases l with | mk lv lp =>
            simp at hv hp
            subst hv
            cases xp <;> cases lp <;> simp_all [flipLit]
        have heval : (if x.pos = true then !l.pos else !!l.pos) = true := by
          cases hxp : x.pos <;> cases hlp : l.pos <;> simp_all
        rw [heval]
        refine ⟨?_, fun c' hc' => by cases hc'⟩
        constructor
        · intro _; rw [← hxflip]; exact List.Mem.head _
        · intro _; rfl
    · have hrl : restrictLit (singleRestrict l.var (!l.pos)) x = Sum.inr x := by
        unfold restrictLit singleRestrict; simp [hv]
      rw [hrl]
      have hne_l : x ≠ l := fun h => hv (congrArg Lit.var h)
      have hne_flip : x ≠ flipLit l := by
        intro h
        exact hv (by simpa [flipLit] using congrArg Lit.var h)
      cases hrc : restrictClause (singleRestrict l.var (!l.pos)) xs with
      | none =>
        have hmem : flipLit l ∈ xs := ih.1.mp hrc
        refine ⟨⟨fun _ => List.Mem.tail _ hmem, fun _ => rfl⟩, fun c' hc' => by cases hc'⟩
      | some rest =>
        rcases ih.2 rest hrc with ⟨heq, hnot⟩
        refine ⟨?_, ?_⟩
        · constructor
          · intro h; cases h
          · intro hmem
            cases hmem with
            | head => exact False.elim (hne_flip rfl)
            | tail _ htl => exact False.elim (hnot htl)
        · intro c' hc'
          have hcons : x :: rest = c' := Option.some.inj hc'
          subst hcons
          refine ⟨?_, ?_⟩
          · simp [eraseLit, bne_iff_ne, hne_l, heq]
          · intro hmem
            cases hmem with
            | head => exact hne_flip rfl
            | tail _ htl => exact hnot htl

private theorem mem_restrictCNF_of_mem {ρ : Restriction} {φ : CNF} {c c' : Clause}
    (hmem : c ∈ φ) (hrc : restrictClause ρ c = some c') :
    c' ∈ restrictCNF ρ φ := by
  induction φ with
  | nil => cases hmem
  | cons hd tl ih =>
    unfold restrictCNF
    cases hmem with
    | head =>
      rw [hrc]
      exact List.Mem.head _
    | tail _ htl =>
      cases restrictClause ρ hd with
      | none => exact ih htl
      | some _ => exact List.Mem.tail _ (ih htl)

private theorem mem_restrictCNF_preimage {ρ : Restriction} {φ : CNF} {c' : Clause}
    (hmem : c' ∈ restrictCNF ρ φ) :
    ∃ c ∈ φ, restrictClause ρ c = some c' := by
  induction φ with
  | nil => cases hmem
  | cons hd tl ih =>
    unfold restrictCNF at hmem
    cases hrc : restrictClause ρ hd with
    | none =>
      rw [hrc] at hmem
      rcases ih hmem with ⟨c, hctl, hcr⟩
      exact ⟨c, List.Mem.tail _ hctl, hcr⟩
    | some hd' =>
      rw [hrc] at hmem
      cases hmem with
      | head => exact ⟨hd, List.Mem.head _, hrc⟩
      | tail _ htl =>
        rcases ih htl with ⟨c, hctl, hcr⟩
        exact ⟨c, List.Mem.tail _ hctl, hcr⟩

/-! ### Part 3: The Three Exact BSW Proof-Transformation Lemmas -/

/--
**BSW Lemma 1 (Restriction of a Resolution Tree)**:
Setting literal `l := false` (`ρ := singleRestrict l.var (!l.pos)`) transforms ANY
derivation `p : ResTree φ c` into EITHER `flipLit l ∈ c` OR a derivation
`q : ResTree (restrictCNF ρ φ) (eraseLit c l)` with **`resLeaves q ≤ resLeaves p`**!
-/
theorem restrictResTree (l : Lit) {φ : CNF} {c : Clause} (p : ResTree φ c) :
    flipLit l ∈ c ∨
    ∃ q : ResTree (restrictCNF (singleRestrict l.var (!l.pos)) φ) (eraseLit c l),
      resLeaves q ≤ resLeaves p := by
  induction p with
  | axiomClause c hmem =>
    cases hrc : restrictClause (singleRestrict l.var (!l.pos)) c with
    | none =>
      exact Or.inl ((singleRestrict_clause_spec l c).1.mp hrc)
    | some c' =>
      have hspec := (singleRestrict_clause_spec l c).2 c' hrc
      have hmem' : eraseLit c l ∈ restrictCNF (singleRestrict l.var (!l.pos)) φ := by
        rw [← hspec.1]
        exact mem_restrictCNF_of_mem hmem hrc
      exact Or.inr ⟨ResTree.axiomClause (eraseLit c l) hmem', Nat.le_refl 1⟩
  | weaken c c' hsub p ih =>
    by_cases hflip : flipLit l ∈ c'
    · exact Or.inl hflip
    · rcases ih with hfc | ⟨q, hql⟩
      · exact False.elim (hflip (hsub (flipLit l) hfc))
      · have hsub' : ∀ x ∈ eraseLit c l, x ∈ eraseLit c' l := by
          intro x hx
          rcases mem_eraseLit.mp hx with ⟨hxc, hxne⟩
          exact mem_eraseLit.mpr ⟨hsub x hxc, hxne⟩
        exact Or.inr ⟨ResTree.weaken (eraseLit c l) (eraseLit c' l) hsub' q, hql⟩
  | resolve r c₁ c₂ c h₁ h₂ p₁ p₂ ih₁ ih₂ =>
    by_cases hflip : flipLit l ∈ c
    · exact Or.inl hflip
    · rcases ih₁ with hf₁ | ⟨q₁, hl₁⟩
      · rcases ih₂ with hf₂ | ⟨q₂, hl₂⟩
        · -- Both c₁ and c₂ contain `flipLit l`, yet `c` does not -> impossible since `r ≠ flipLit r`!
          have hr₁ : r = flipLit l := by
            by_cases heq : r = flipLit l
            · exact heq
            · exact False.elim (hflip (h₁ (flipLit l) (mem_eraseLit.mpr ⟨hf₁, fun eq => heq eq.symm⟩)))
          have hr₂ : flipLit r = flipLit l := by
            by_cases heq : flipLit r = flipLit l
            · exact heq
            · exact False.elim (hflip (h₂ (flipLit l) (mem_eraseLit.mpr ⟨hf₂, fun eq => heq eq.symm⟩)))
          have hcontra : r = flipLit r := hr₁.trans hr₂.symm
          exact False.elim (lit_ne_flipLit r hcontra)
        · -- `flipLit l ∈ c₁`, `flipLit l ∉ c` -> `r = flipLit l` -> `flipLit r = l` -> weaken `q₂`!
          have hr : r = flipLit l := by
            by_cases heq : r = flipLit l
            · exact heq
            · exact False.elim (hflip (h₁ (flipLit l) (mem_eraseLit.mpr ⟨hf₁, fun eq => heq eq.symm⟩)))
          have hfr : flipLit r = l := by rw [hr, flipLit_involutive]
          have hsub : ∀ x ∈ eraseLit c₂ l, x ∈ eraseLit c l := by
            intro x hx
            rcases mem_eraseLit.mp hx with ⟨hxc₂, hxne⟩
            have hxc : x ∈ c := h₂ x (mem_eraseLit.mpr ⟨hxc₂, by rw [hfr]; exact hxne⟩)
            exact mem_eraseLit.mpr ⟨hxc, hxne⟩
          refine Or.inr ⟨ResTree.weaken (eraseLit c₂ l) (eraseLit c l) hsub q₂, ?_⟩
          simp only [resLeaves]
          omega
      · rcases ih₂ with hf₂ | ⟨q₂, hl₂⟩
        · -- `flipLit l ∈ c₂`, `flipLit l ∉ c` -> `flipLit r = flipLit l` -> `r = l` -> weaken `q₁`!
          have hfr : flipLit r = flipLit l := by
            by_cases heq : flipLit r = flipLit l
            · exact heq
            · exact False.elim (hflip (h₂ (flipLit l) (mem_eraseLit.mpr ⟨hf₂, fun eq => heq eq.symm⟩)))
          have hr : r = l := by
            have := congrArg flipLit hfr
            simpa [flipLit_involutive] using this
          have hsub : ∀ x ∈ eraseLit c₁ l, x ∈ eraseLit c l := by
            intro x hx
            rcases mem_eraseLit.mp hx with ⟨hxc₁, hxne⟩
            have hxc : x ∈ c := h₁ x (mem_eraseLit.mpr ⟨hxc₁, by rw [hr]; exact hxne⟩)
            exact mem_eraseLit.mpr ⟨hxc, hxne⟩
          refine Or.inr ⟨ResTree.weaken (eraseLit c₁ l) (eraseLit c l) hsub q₁, ?_⟩
          simp only [resLeaves]
          omega
        · -- Both sides restrict cleanly -> resolve `q₁` and `q₂` on `r`!
          have hsub₁ : ∀ x ∈ eraseLit (eraseLit c₁ l) r, x ∈ eraseLit c l := by
            intro x hx
            rcases mem_eraseLit.mp hx with ⟨hx₁, hxner⟩
            rcases mem_eraseLit.mp hx₁ with ⟨hxc₁, hxnel⟩
            exact mem_eraseLit.mpr ⟨h₁ x (mem_eraseLit.mpr ⟨hxc₁, hxner⟩), hxnel⟩
          have hsub₂ : ∀ x ∈ eraseLit (eraseLit c₂ l) (flipLit r), x ∈ eraseLit c l := by
            intro x hx
            rcases mem_eraseLit.mp hx with ⟨hx₂, hxnefr⟩
            rcases mem_eraseLit.mp hx₂ with ⟨hxc₂, hxnel⟩
            exact mem_eraseLit.mpr ⟨h₂ x (mem_eraseLit.mpr ⟨hxc₂, hxnefr⟩), hxnel⟩
          refine Or.inr ⟨ResTree.resolve r (eraseLit c₁ l) (eraseLit c₂ l) (eraseLit c l)
            hsub₁ hsub₂ q₁ q₂, ?_⟩
          simp only [resLeaves]
          omega

/--
**BSW Lemma 2 (Lifting a Narrow Refutation by +1 Literal)**:
Given `q : ResTree (restrictCNF (singleRestrict l.var (!l.pos)) φ) c`, adding `l`
to every clause yields `q_lift : ResTree φ (addLit l c)` with
**`resWidth q_lift ≤ max (cnfWidth φ) (resWidth q + 1)`**!
-/
theorem liftResTree (l : Lit) {φ : CNF} {c : Clause}
    (q : ResTree (restrictCNF (singleRestrict l.var (!l.pos)) φ) c) :
    ∃ q' : ResTree φ (addLit l c),
      resWidth q' ≤ max (cnfWidth φ) (resWidth q + 1) := by
  induction q with
  | axiomClause c' hmem' =>
    rcases mem_restrictCNF_preimage hmem' with ⟨c, hcmem, hrc⟩
    have hspec := (singleRestrict_clause_spec l c).2 c' hrc
    have hsub : ∀ x ∈ c, x ∈ addLit l c' := by
      intro x hx
      by_cases hxl : x = l
      · exact mem_addLit.mpr (Or.inl hxl)
      · rw [hspec.1]
        exact mem_addLit.mpr (Or.inr (mem_eraseLit.mpr ⟨hx, hxl⟩))
    refine ⟨ResTree.weaken c (addLit l c') hsub (ResTree.axiomClause c hcmem), ?_⟩
    simp only [resWidth]
    have hlen1 : (addLit l c').length ≤ c'.length + 1 := addLit_length_le l c'
    have hlen2 : c.length ≤ cnfWidth φ := mem_cnfWidth_le hcmem
    omega
  | weaken d d' hsub q ih =>
    rcases ih with ⟨q', hqw⟩
    have hsub' : ∀ x ∈ addLit l d, x ∈ addLit l d' := by
      intro x hx
      rcases mem_addLit.mp hx with rfl | hxd
      · exact mem_addLit.mpr (Or.inl rfl)
      · exact mem_addLit.mpr (Or.inr (hsub x hxd))
    refine ⟨ResTree.weaken (addLit l d) (addLit l d') hsub' q', ?_⟩
    simp only [resWidth] at hqw ⊢
    have hlen : (addLit l d').length ≤ d'.length + 1 := addLit_length_le l d'
    omega
  | resolve r d₁ d₂ d h₁ h₂ q₁ q₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨q₁', hw₁⟩
    rcases ih₂ with ⟨q₂', hw₂⟩
    have hsub₁ : ∀ x ∈ eraseLit (addLit l d₁) r, x ∈ addLit l d := by
      intro x hx
      rcases mem_eraseLit.mp hx with ⟨hxadd, hxner⟩
      rcases mem_addLit.mp hxadd with rfl | hxd₁
      · exact mem_addLit.mpr (Or.inl rfl)
      · exact mem_addLit.mpr (Or.inr (h₁ x (mem_eraseLit.mpr ⟨hxd₁, hxner⟩)))
    have hsub₂ : ∀ x ∈ eraseLit (addLit l d₂) (flipLit r), x ∈ addLit l d := by
      intro x hx
      rcases mem_eraseLit.mp hx with ⟨hxadd, hxnefr⟩
      rcases mem_addLit.mp hxadd with rfl | hxd₂
      · exact mem_addLit.mpr (Or.inl rfl)
      · exact mem_addLit.mpr (Or.inr (h₂ x (mem_eraseLit.mpr ⟨hxd₂, hxnefr⟩)))
    refine ⟨ResTree.resolve r (addLit l d₁) (addLit l d₂) (addLit l d) hsub₁ hsub₂ q₁' q₂', ?_⟩
    simp only [resWidth] at hw₁ hw₂ ⊢
    have hlen : (addLit l d).length ≤ d.length + 1 := addLit_length_le l d
    omega

/--
**BSW Lemma 3 (Unit Substitution — Eliminating `flipLit l` Without Increasing Width)**:
Given a unit derivation `u : ResTree φ [l]` and a derivation
`q : ResTree (restrictCNF (singleRestrict l.var l.pos) φ) c`, resolving every axiom of `q`
against `u` yields `q_sub : ResTree φ c` with
**`resWidth q_sub ≤ max (resWidth q) (max (cnfWidth φ) (resWidth u))`**!
-/
theorem substResTree (l : Lit) {φ : CNF} (u : ResTree φ [l]) {c : Clause}
    (q : ResTree (restrictCNF (singleRestrict l.var l.pos) φ) c) :
    ∃ q' : ResTree φ c,
      resWidth q' ≤ max (resWidth q) (max (cnfWidth φ) (resWidth u)) := by
  have hρ : singleRestrict l.var l.pos = singleRestrict (flipLit l).var (!(flipLit l).pos) := by
    cases l with
    | mk v p => cases p <;> rfl
  induction q with
  | axiomClause c' hmem' =>
    rcases mem_restrictCNF_preimage hmem' with ⟨c, hcmem, hrc⟩
    rw [hρ] at hrc
    have hspec := (singleRestrict_clause_spec (flipLit l) c).2 c' hrc
    have hsub₁ : ∀ x ∈ eraseLit [l] l, x ∈ c' := by
      intro x hx
      rcases mem_eraseLit.mp hx with ⟨hmem, hne⟩
      simp at hmem
      exact False.elim (hne hmem)
    have hsub₂ : ∀ x ∈ eraseLit c (flipLit l), x ∈ c' := by
      intro x hx
      rw [hspec.1]
      exact hx
    refine ⟨ResTree.resolve l [l] c c' hsub₁ hsub₂ u (ResTree.axiomClause c hcmem), ?_⟩
    simp only [resWidth]
    have hlen : c.length ≤ cnfWidth φ := mem_cnfWidth_le hcmem
    omega
  | weaken d d' hsub q ih =>
    rcases ih with ⟨q', hqw⟩
    refine ⟨ResTree.weaken d d' hsub q', ?_⟩
    simp only [resWidth] at hqw ⊢
    omega
  | resolve r d₁ d₂ d h₁ h₂ q₁ q₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨q₁', hw₁⟩
    rcases ih₂ with ⟨q₂', hw₂⟩
    refine ⟨ResTree.resolve r d₁ d₂ d h₁ h₂ q₁' q₂', ?_⟩
    simp only [resWidth] at hw₁ hw₂ ⊢
    omega

/-! ### Part 4: Main Theorem — Ben-Sasson–Wigderson (2001) Theorem 3.3 -/

/-- One symmetric BSW induction step when `p_small : ResTree φ [l]` has `≤ 2^b'` leaves
    and `p_other : ResTree φ [flipLit l]` has `< leaves` total leaves. -/
private theorem bsw_symmetric_step
    {b' w₀ : Nat} {φ : CNF} (hwφ : cnfWidth φ ≤ w₀)
    (l : Lit)
    (p_small : ResTree φ [l])
    (p_other : ResTree φ [flipLit l])
    (hs : resLeaves p_small ≤ 2 ^ b')
    (ih_b : ∀ (ψ : CNF), cnfWidth ψ ≤ w₀ → ∀ (p : ResTree ψ []),
      resLeaves p ≤ 2 ^ b' → ∃ q : ResTree ψ [], resWidth q ≤ w₀ + b')
    (ih_l : ∀ (ψ : CNF), cnfWidth ψ ≤ w₀ → ∀ (p : ResTree ψ []),
      resLeaves p ≤ resLeaves p_other → ∃ q : ResTree ψ [], resWidth q ≤ w₀ + (b' + 1)) :
    ∃ q : ResTree φ [], resWidth q ≤ w₀ + (b' + 1) := by
  -- Step A: Restrict `p_small` by setting `l := false`
  have hres_s := restrictResTree l p_small
  have hnot_flip_s : flipLit l ∉ [l] := by
    simp [lit_ne_flipLit l |>.symm]
  have ⟨ps', hps'_leaves⟩ :
      ∃ ps' : ResTree (restrictCNF (singleRestrict l.var (!l.pos)) φ) [],
        resLeaves ps' ≤ resLeaves p_small := by
    rcases hres_s with hmem | ⟨q, hql⟩
    · exact False.elim (hnot_flip_s hmem)
    · have hsub : ∀ x ∈ eraseLit [l] l, x ∈ ([] : Clause) := by
        intro x hx; simp [eraseLit] at hx
      exact ⟨ResTree.weaken (eraseLit [l] l) [] hsub q, hql⟩
  -- Apply IH at strictly smaller `b'`
  have hw_s : cnfWidth (restrictCNF (singleRestrict l.var (!l.pos)) φ) ≤ w₀ :=
    Nat.le_trans (cnfWidth_restrict_le _ φ) hwφ
  rcases ih_b _ hw_s ps' (Nat.le_trans hps'_leaves hs) with ⟨qs, hqs_w⟩
  -- Step B: Lift `qs` back to `φ` by adding literal `l` -> unit proof `u : ResTree φ [l]`!
  rcases liftResTree l qs with ⟨u_raw, hu_w⟩
  have hu_clause : addLit l [] = [l] := rfl
  let u : ResTree φ [l] := ResTree.weaken (addLit l []) [l] (fun x hx => by simpa [hu_clause] using hx) u_raw
  have hu_bound : resWidth u ≤ w₀ + (b' + 1) := by
    change max ([l].length) (resWidth u_raw) ≤ w₀ + (b' + 1)
    simp only [List.length_cons, List.length_nil]
    omega
  -- Step C: Restrict `p_other` by setting `flipLit l := false` (i.e. `l := true`)
  have hres_o := restrictResTree (flipLit l) p_other
  have hnot_flip_o : flipLit (flipLit l) ∉ [flipLit l] := by
    rw [flipLit_involutive]
    simp [lit_ne_flipLit l]
  have hρ_eq : singleRestrict (flipLit l).var (!(flipLit l).pos) = singleRestrict l.var l.pos := by
    cases l with | mk v p => cases p <;> rfl
  have ⟨po', hpo'_leaves⟩ :
      ∃ po' : ResTree (restrictCNF (singleRestrict l.var l.pos) φ) [],
        resLeaves po' ≤ resLeaves p_other := by
    rcases hres_o with hmem | ⟨q, hql⟩
    · exact False.elim (hnot_flip_o hmem)
    · have hsub : ∀ x ∈ eraseLit [flipLit l] (flipLit l), x ∈ ([] : Clause) := by
        intro x hx; simp [eraseLit] at hx
      let q0 : ResTree (restrictCNF (singleRestrict (flipLit l).var (!(flipLit l).pos)) φ) [] :=
        ResTree.weaken _ [] hsub q
      have hcast : ∀ {ρ₁ ρ₂ : Restriction} (heq : ρ₁ = ρ₂)
          (t : ResTree (restrictCNF ρ₁ φ) []),
          ∃ t' : ResTree (restrictCNF ρ₂ φ) [], resLeaves t' = resLeaves t := by
        intro ρ₁ ρ₂ heq t; subst heq; exact ⟨t, rfl⟩
      rcases hcast hρ_eq q0 with ⟨po', hpo'_eq⟩
      exact ⟨po', by rw [hpo'_eq]; exact hql⟩
  -- Apply IH at strictly smaller leaf count `resLeaves po' ≤ resLeaves p_other`!
  have hw_o : cnfWidth (restrictCNF (singleRestrict l.var l.pos) φ) ≤ w₀ :=
    Nat.le_trans (cnfWidth_restrict_le _ φ) hwφ
  rcases ih_l _ hw_o po' hpo'_leaves with ⟨qo, hqo_w⟩
  -- Step D: Substitute every axiom of `qo` against `u : ResTree φ [l]`!
  rcases substResTree l u qo with ⟨q_final, hqf_w⟩
  exact ⟨q_final, by omega⟩

/-- Helper strong-induction driver over `(b, maxLeaves, maxHeight)`. -/
private theorem bsw_strong_aux (w₀ : Nat) :
    ∀ b : Nat, ∀ n : Nat, ∀ h : Nat,
      ∀ (φ : CNF), cnfWidth φ ≤ w₀ →
      ∀ (p : ResTree φ []),
        resLeaves p ≤ 2 ^ b →
        resLeaves p ≤ n →
        resHeight p ≤ h →
        ∃ q : ResTree φ [], resWidth q ≤ w₀ + b := by
  intro b
  induction b with
  | zero =>
    intro n h
    induction h with
    | zero =>
      intro φ hwφ p _ _ hht
      cases p with
      | axiomClause _ hmem => exact ⟨ResTree.axiomClause [] hmem, by simp [resWidth]⟩
      | weaken _ _ _ _ => simp [resHeight] at hht
      | resolve _ _ _ _ _ _ _ _ => simp [resHeight] at hht
    | succ h' ih_h =>
      intro φ hwφ p hlb hln hht
      cases p with
      | axiomClause _ hmem => exact ⟨ResTree.axiomClause [] hmem, by simp [resWidth]⟩
      | weaken c _ hsub p' =>
        have hc_nil : c = [] := by
          cases c with
          | nil => rfl
          | cons x _ => cases (hsub x (List.Mem.head _))
        subst hc_nil
        simp only [resLeaves, resHeight] at hlb hln hht
        exact ih_h φ hwφ p' hlb hln (by omega)
      | resolve _ _ _ _ _ _ p₁ p₂ =>
        have h1 := resLeaves_pos p₁
        have h2 := resLeaves_pos p₂
        simp only [resLeaves] at hlb
        omega
  | succ b' ih_b =>
    intro n
    -- Plain induction on `n` gives strong induction on `resLeaves p ≤ n`!
    induction n with
    | zero =>
      intro h φ _ p _ hln _
      have hpos := resLeaves_pos p
      omega
    | succ n' ih_n =>
      intro h
      induction h with
      | zero =>
        intro φ hwφ p hlb hln hht
        cases p with
        | axiomClause _ hmem =>
          exact ⟨ResTree.axiomClause [] hmem, by simp [resWidth]⟩
        | weaken _ _ _ _ => simp [resHeight] at hht
        | resolve _ _ _ _ _ _ _ _ => simp [resHeight] at hht
      | succ h' ih_h =>
        intro φ hwφ p hlb hln hht
        cases p with
        | axiomClause _ hmem =>
          exact ⟨ResTree.axiomClause [] hmem, by simp [resWidth]⟩
        | weaken c _ hsub p' =>
          have hc_nil : c = [] := by
            cases c with
            | nil => rfl
            | cons x _ => cases (hsub x (List.Mem.head _))
          subst hc_nil
          simp only [resLeaves, resHeight] at hlb hln hht
          exact ih_h φ hwφ p' hlb hln (by omega)
        | resolve r c₁ c₂ _ h₁ h₂ p₁ p₂ =>
          have hsub₁ : ∀ x ∈ c₁, x ∈ [r] := by
            intro x hx
            by_cases hxr : x = r
            · simp [hxr]
            · cases (h₁ x (mem_eraseLit.mpr ⟨hx, hxr⟩))
          have hsub₂ : ∀ x ∈ c₂, x ∈ [flipLit r] := by
            intro x hx
            by_cases hxfr : x = flipLit r
            · simp [hxfr]
            · cases (h₂ x (mem_eraseLit.mpr ⟨hx, hxfr⟩))
          let p₁u : ResTree φ [r] := ResTree.weaken c₁ [r] hsub₁ p₁
          let p₂u : ResTree φ [flipLit r] := ResTree.weaken c₂ [flipLit r] hsub₂ p₂
          have hpos₁ : 1 ≤ resLeaves p₁ := resLeaves_pos p₁
          have hpos₂ : 1 ≤ resLeaves p₂ := resLeaves_pos p₂
          simp only [resLeaves] at hlb hln
          have hpow : 2 ^ (b' + 1) = 2 ^ b' + 2 ^ b' := by rw [Nat.pow_succ]; omega
          have hih_b_clean :
              ∀ (ψ : CNF), cnfWidth ψ ≤ w₀ → ∀ (q : ResTree ψ []),
                resLeaves q ≤ 2 ^ b' → ∃ q' : ResTree ψ [], resWidth q' ≤ w₀ + b' :=
            fun ψ hwψ q hql => ih_b (resLeaves q) (resHeight q) ψ hwψ q hql (Nat.le_refl _) (Nat.le_refl _)
          by_cases hsmall : resLeaves p₁ ≤ 2 ^ b'
          · have hle₂ : resLeaves p₂u ≤ n' := by
              change resLeaves p₂ ≤ n'
              omega
            have hih_l_clean :
                ∀ (ψ : CNF), cnfWidth ψ ≤ w₀ → ∀ (q : ResTree ψ []),
                  resLeaves q ≤ resLeaves p₂u → ∃ q' : ResTree ψ [], resWidth q' ≤ w₀ + (b' + 1) := by
              intro ψ hwψ q hql
              have hql_pow : resLeaves q ≤ 2 ^ (b' + 1) := by
                change resLeaves q ≤ resLeaves p₂ at hql
                omega
              exact ih_n (resHeight q) ψ hwψ q hql_pow (Nat.le_trans hql hle₂) (Nat.le_refl _)
            exact bsw_symmetric_step hwφ r p₁u p₂u hsmall hih_b_clean hih_l_clean
          · have hsmall₂ : resLeaves p₂u ≤ 2 ^ b' := by
              change resLeaves p₂ ≤ 2 ^ b'
              omega
            have hle₁ : resLeaves p₁u ≤ n' := by
              change resLeaves p₁ ≤ n'
              omega
            have hih_l_clean :
                ∀ (ψ : CNF), cnfWidth ψ ≤ w₀ → ∀ (q : ResTree ψ []),
                  resLeaves q ≤ resLeaves p₁u → ∃ q' : ResTree ψ [], resWidth q' ≤ w₀ + (b' + 1) := by
              intro ψ hwψ q hql
              have hql_pow : resLeaves q ≤ 2 ^ (b' + 1) := by
                change resLeaves q ≤ resLeaves p₁ at hql
                omega
              exact ih_n (resHeight q) ψ hwψ q hql_pow (Nat.le_trans hql hle₁) (Nat.le_refl _)
            let p₁u_flip : ResTree φ [flipLit (flipLit r)] :=
              ResTree.weaken [r] [flipLit (flipLit r)] (fun x hx => by simpa [flipLit_involutive] using hx) p₁u
            have hih_l_flip :
                ∀ (ψ : CNF), cnfWidth ψ ≤ w₀ → ∀ (q : ResTree ψ []),
                  resLeaves q ≤ resLeaves p₁u_flip → ∃ q' : ResTree ψ [], resWidth q' ≤ w₀ + (b' + 1) :=
              hih_l_clean
            exact bsw_symmetric_step hwφ (flipLit r) p₂u p₁u_flip hsmall₂ hih_b_clean hih_l_flip

/--
**Main Theorem (Ben-Sasson & Wigderson 2001, Theorem 3.3 — Tree-Like Resolution Size vs Width)**:
For EVERY CNF `φ` with initial width `cnfWidth φ ≤ w₀`, and EVERY `b : Nat`:
If `φ` has a tree-like Resolution refutation `p : ResTree φ []` with `resLeaves p ≤ 2 ^ b`,
then `φ` has a Resolution refutation `q : ResTree φ []` of width `resWidth q ≤ w₀ + b`!
-/
theorem bsw_tree_width_size_tradeoff (w₀ b : Nat) (φ : CNF) (hwφ : cnfWidth φ ≤ w₀)
    (p : ResTree φ []) (hsize : resLeaves p ≤ 2 ^ b) :
    ∃ q : ResTree φ [], resWidth q ≤ w₀ + b :=
  bsw_strong_aux w₀ b (resLeaves p) (resHeight p) φ hwφ p hsize (Nat.le_refl _) (Nat.le_refl _)

/--
**Corollary (Ben-Sasson–Wigderson Exponential Tree-Like Resolution Lower Bound)**:
If EVERY Resolution refutation of `φ` requires width `> w₀ + b`, then EVERY tree-like
Resolution refutation `p : ResTree φ []` MUST have strictly more than `2 ^ b` leaves!
-/
theorem bsw_tree_exponential_size_lower_bound (w₀ b : Nat) (φ : CNF) (hwφ : cnfWidth φ ≤ w₀)
    (hwidth : ∀ q : ResTree φ [], w₀ + b < resWidth q)
    (p : ResTree φ []) :
    2 ^ b < resLeaves p := by
  by_cases hle : resLeaves p ≤ 2 ^ b
  · rcases bsw_tree_width_size_tradeoff w₀ b φ hwφ p hle with ⟨q, hqw⟩
    have hgt := hwidth q
    omega
  · omega

end PvsNP.BSW
