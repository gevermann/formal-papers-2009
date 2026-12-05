module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Montanari, G. Puppis, P. Sala, G.
   Sciavicco, "Decidability of the interval temporal logic ABBar over the natural numbers",
   arXiv:0912.3429, https://arxiv.org/abs/0912.3429. Original paper copyright (c) 2009 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Finset.Card

/-!
# Syntax and Semantics of the Interval Temporal Logic `ABB`

This module defines the syntax and semantics of the interval temporal logic `A B B̄` (`ABB`),
following Section 2.1 of Montanari, Puppis, Sala, and Sciavicco (`arXiv:0912.3429`).

Formulas are built from propositional variables using negation, disjunction, and the three unary
modalities `⟨A⟩` ("meets"), `⟨B⟩` ("begins"), and `⟨B̄⟩` ("begun by"). They are interpreted over
non-singleton closed intervals `[x, y]` (`0 ≤ x < y < N`) of prefixes of length `N ≤ ω` of the
natural numbers (represented via `ℕ∞`).

## Main definitions

* `Papers.arxiv_0912_3429.Rel`: Allen's relations `A`, `B`, `B̄`.
* `Papers.arxiv_0912_3429.Formula`: formulas of `ABB` over propositional variables `α`.
* `Papers.arxiv_0912_3429.Formula.normNeg`, `Papers.arxiv_0912_3429.Formula.dualNeg`:
  double-negation normalization and canonical single-negation involution.
* `Papers.arxiv_0912_3429.Interval`: non-singleton closed intervals `[x, y]` with `x < y < N`.
* `Papers.arxiv_0912_3429.IntervalStructure`, `Papers.arxiv_0912_3429.IntervalStructure.Sat`:
  interval structures and satisfaction relation.
* `Papers.arxiv_0912_3429.Satisfiable`, `Papers.arxiv_0912_3429.SatisfiableFinite`,
  `Papers.arxiv_0912_3429.SatisfiableInfinite`: satisfiability over prefixes of `ℕ`.

## Main results

* `Papers.arxiv_0912_3429.IntervalStructure.sat_normNeg_iff`: double-negation normalization
  preserves satisfaction.
* `Papers.arxiv_0912_3429.IntervalStructure.sat_iterDiamondB_top_iff`,
  `Papers.arxiv_0912_3429.IntervalStructure.sat_iterBoxB_bot_iff`: exact metric length
  characterizations in `ABB`.

## References

* A. Montanari, G. Puppis, P. Sala, G. Sciavicco, *Decidability of the interval temporal logic
  `ABBar` over the natural numbers*, STACS 2010, pp. 597–608 (`arXiv:0912.3429`).
-/

public section

namespace Papers.arxiv_0912_3429

/-- The three Allen interval relations featured in the logic `ABB`:
`A` ("meets"), `B` ("begins"), and `BBar` ("begun by", transpose of `B`). -/
inductive Rel where
  | A : Rel
  | B : Rel
  | BBar : Rel
  deriving DecidableEq, Repr

/-- Finite enumeration of `Rel`. -/
@[expose]
def Rel.all : List Rel := [.A, .B, .BBar]

theorem Rel.mem_all (R : Rel) : R ∈ Rel.all := by
  cases R <;> simp [Rel.all]

/-- Formulas of the interval temporal logic `ABB` over propositional variables `α`. -/
inductive Formula (α : Type*) where
  | atom (a : α) : Formula α
  | neg (φ : Formula α) : Formula α
  | or (φ₁ φ₂ : Formula α) : Formula α
  | diamond (R : Rel) (φ : Formula α) : Formula α
  deriving DecidableEq, Repr

namespace Formula

variable {α : Type*}

/-- Conjunction shorthand `φ₁ ∧ φ₂ := ¬(¬φ₁ ∨ ¬φ₂)`. -/
@[expose]
def and (φ₁ φ₂ : Formula α) : Formula α := .neg (.or (.neg φ₁) (.neg φ₂))

theorem and_eq (φ₁ φ₂ : Formula α) :
    and φ₁ φ₂ = .neg (.or (.neg φ₁) (.neg φ₂)) := rfl

/-- Implication shorthand `φ₁ → φ₂ := ¬φ₁ ∨ φ₂`. -/
@[expose]
def imp (φ₁ φ₂ : Formula α) : Formula α := .or (.neg φ₁) φ₂

theorem imp_eq (φ₁ φ₂ : Formula α) :
    imp φ₁ φ₂ = .or (.neg φ₁) φ₂ := rfl

/-- Universal modality shorthand `[R] φ := ¬⟨R⟩¬φ`. -/
@[expose]
def box (R : Rel) (φ : Formula α) : Formula α := .neg (.diamond R (.neg φ))

theorem box_eq (R : Rel) (φ : Formula α) :
    box R φ = .neg (.diamond R (.neg φ)) := rfl

/-- Existential "meets" modality `⟨A⟩ φ`. -/
abbrev diamondA (φ : Formula α) : Formula α := .diamond .A φ

/-- Existential "begins" modality `⟨B⟩ φ`. -/
abbrev diamondB (φ : Formula α) : Formula α := .diamond .B φ

/-- Existential "begun by" modality `⟨B̄⟩ φ`. -/
abbrev diamondBBar (φ : Formula α) : Formula α := .diamond .BBar φ

/-- Universal "meets" modality `[A] φ`. -/
abbrev boxA (φ : Formula α) : Formula α := box .A φ

/-- Universal "begins" modality `[B] φ`. -/
abbrev boxB (φ : Formula α) : Formula α := box .B φ

/-- Universal "begun by" modality `[B̄] φ`. -/
abbrev boxBBar (φ : Formula α) : Formula α := box .BBar φ

/-- Propositional truth `⊤ := p ∨ ¬p` built from a witness variable `p`. -/
@[expose]
def top (p : α) : Formula α := .or (.atom p) (.neg (.atom p))

/-- Propositional falsity `⊥ := p ∧ ¬p` built from a witness variable `p`. -/
@[expose]
def bot (p : α) : Formula α := and (.atom p) (.neg (.atom p))

/-- Iterated `⟨B⟩^k φ`. -/
@[expose]
def iterDiamondB : ℕ → Formula α → Formula α
  | 0, φ => φ
  | k + 1, φ => diamondB (iterDiamondB k φ)

/-- Iterated `[B]^k φ`. -/
@[expose]
def iterBoxB : ℕ → Formula α → Formula α
  | 0, φ => φ
  | k + 1, φ => boxB (iterBoxB k φ)

/-- Syntax-tree size `|φ|` (number of syntactic nodes). -/
@[expose]
def size : Formula α → ℕ
  | .atom _ => 1
  | .neg φ => φ.size + 1
  | .or φ₁ φ₂ => φ₁.size + φ₂.size + 1
  | .diamond _ φ => φ.size + 1

@[simp]
theorem size_atom (a : α) : (Formula.atom a).size = 1 := rfl

@[simp]
theorem size_neg (φ : Formula α) : (Formula.neg φ).size = φ.size + 1 := rfl

@[simp]
theorem size_or (φ₁ φ₂ : Formula α) : (Formula.or φ₁ φ₂).size = φ₁.size + φ₂.size + 1 := rfl

@[simp]
theorem size_diamond (R : Rel) (φ : Formula α) :
    (Formula.diamond R φ).size = φ.size + 1 := rfl

theorem size_pos (φ : Formula α) : 0 < φ.size := by
  cases φ <;> simp [size]

/-- Finite set of all subformulas of `φ`. -/
def subformulas [DecidableEq α] : Formula α → Finset (Formula α)
  | .atom a => {.atom a}
  | .neg φ => insert (.neg φ) φ.subformulas
  | .or φ₁ φ₂ => insert (.or φ₁ φ₂) (φ₁.subformulas ∪ φ₂.subformulas)
  | .diamond R φ => insert (.diamond R φ) φ.subformulas

theorem mem_subformulas_atom [DecidableEq α] (a : α) (ψ : Formula α) :
    ψ ∈ (Formula.atom a).subformulas ↔ ψ = .atom a := by
  simp [subformulas]

theorem mem_subformulas_neg [DecidableEq α] (φ ψ : Formula α) :
    ψ ∈ (Formula.neg φ).subformulas ↔ ψ = .neg φ ∨ ψ ∈ φ.subformulas := by
  simp [subformulas]

theorem mem_subformulas_or [DecidableEq α] (φ₁ φ₂ ψ : Formula α) :
    ψ ∈ (Formula.or φ₁ φ₂).subformulas ↔
      ψ = .or φ₁ φ₂ ∨ ψ ∈ φ₁.subformulas ∨ ψ ∈ φ₂.subformulas := by
  simp [subformulas]

theorem mem_subformulas_diamond [DecidableEq α] (R : Rel) (φ ψ : Formula α) :
    ψ ∈ (Formula.diamond R φ).subformulas ↔ ψ = .diamond R φ ∨ ψ ∈ φ.subformulas := by
  simp [subformulas]

theorem self_mem_subformulas [DecidableEq α] (φ : Formula α) : φ ∈ φ.subformulas := by
  cases φ <;> simp [subformulas]

theorem mem_subformulas_of_neg [DecidableEq α] (φ : Formula α) :
    φ ∈ (Formula.neg φ).subformulas := by
  simp [subformulas, self_mem_subformulas]

theorem mem_subformulas_of_or_left [DecidableEq α] (φ₁ φ₂ : Formula α) :
    φ₁ ∈ (Formula.or φ₁ φ₂).subformulas := by
  simp [subformulas, self_mem_subformulas]

theorem mem_subformulas_of_or_right [DecidableEq α] (φ₁ φ₂ : Formula α) :
    φ₂ ∈ (Formula.or φ₁ φ₂).subformulas := by
  simp [subformulas, self_mem_subformulas]

theorem mem_subformulas_of_diamond [DecidableEq α] (R : Rel) (φ : Formula α) :
    φ ∈ (Formula.diamond R φ).subformulas := by
  simp [subformulas, self_mem_subformulas]

theorem subformulas_nonempty [DecidableEq α] (φ : Formula α) : φ.subformulas.Nonempty :=
  ⟨φ, self_mem_subformulas φ⟩

theorem mem_subformulas_trans [DecidableEq α] {φ ψ χ : Formula α}
    (h₁ : ψ ∈ φ.subformulas) (h₂ : χ ∈ ψ.subformulas) : χ ∈ φ.subformulas := by
  induction φ with
  | atom a =>
    simp only [subformulas, Finset.mem_singleton] at h₁
    subst h₁
    exact h₂
  | neg φ ih =>
    simp only [subformulas, Finset.mem_insert] at h₁
    rcases h₁ with rfl | h₁
    · exact h₂
    · simp only [subformulas, Finset.mem_insert]
      exact Or.inr (ih h₁)
  | or φ₁ φ₂ ih₁ ih₂ =>
    simp only [subformulas, Finset.mem_insert, Finset.mem_union] at h₁
    rcases h₁ with rfl | h₁ | h₁
    · exact h₂
    · simp only [subformulas, Finset.mem_insert, Finset.mem_union]
      exact Or.inr (Or.inl (ih₁ h₁))
    · simp only [subformulas, Finset.mem_insert, Finset.mem_union]
      exact Or.inr (Or.inr (ih₂ h₁))
  | diamond R φ ih =>
    simp only [subformulas, Finset.mem_insert] at h₁
    rcases h₁ with rfl | h₁
    · exact h₂
    · simp only [subformulas, Finset.mem_insert]
      exact Or.inr (ih h₁)

theorem card_subformulas_le_size [DecidableEq α] (φ : Formula α) :
    φ.subformulas.card ≤ φ.size := by
  induction φ with
  | atom a => simp [subformulas, size]
  | neg φ ih =>
    simp only [subformulas, size]
    exact (Finset.card_insert_le _ _).trans (by omega)
  | or φ₁ φ₂ ih₁ ih₂ =>
    simp only [subformulas, size]
    exact (Finset.card_insert_le _ _).trans
      ((Nat.add_le_add_right (Finset.card_union_le _ _) 1).trans (by omega))
  | diamond R φ ih =>
    simp only [subformulas, size]
    exact (Finset.card_insert_le _ _).trans (by omega)

/-- Number of distinct subformulas of `φ`. -/
def subformulaCount [DecidableEq α] (φ : Formula α) : ℕ := φ.subformulas.card

theorem subformulaCount_pos [DecidableEq α] (φ : Formula α) : 0 < φ.subformulaCount :=
  Finset.card_pos.mpr (subformulas_nonempty φ)

theorem subformulaCount_le_size [DecidableEq α] (φ : Formula α) :
    φ.subformulaCount ≤ φ.size :=
  card_subformulas_le_size φ

/-- Whether a formula has a top-level negation constructor. -/
@[expose]
def isNeg : Formula α → Bool
  | .neg _ => true
  | _ => false

@[simp]
theorem isNeg_atom (a : α) : (Formula.atom a).isNeg = false := rfl

@[simp]
theorem isNeg_neg (φ : Formula α) : (Formula.neg φ).isNeg = true := rfl

@[simp]
theorem isNeg_or (φ₁ φ₂ : Formula α) : (Formula.or φ₁ φ₂).isNeg = false := rfl

@[simp]
theorem isNeg_diamond (R : Rel) (φ : Formula α) : (Formula.diamond R φ).isNeg = false := rfl

/-- Canonical single negation `~φ`, identifying `¬¬ψ` with `ψ`. -/
@[expose]
def dualNeg : Formula α → Formula α
  | .neg ψ => ψ
  | ψ => .neg ψ

@[simp]
theorem dualNeg_atom (a : α) : (Formula.atom a).dualNeg = .neg (.atom a) := rfl

@[simp]
theorem dualNeg_neg (φ : Formula α) : (Formula.neg φ).dualNeg = φ := rfl

@[simp]
theorem dualNeg_or (φ₁ φ₂ : Formula α) :
    (Formula.or φ₁ φ₂).dualNeg = .neg (.or φ₁ φ₂) := rfl

@[simp]
theorem dualNeg_diamond (R : Rel) (φ : Formula α) :
    (Formula.diamond R φ).dualNeg = .neg (.diamond R φ) := rfl

theorem dualNeg_of_isNeg_false {φ : Formula α} (h : φ.isNeg = false) :
    φ.dualNeg = .neg φ := by
  cases φ with
  | neg _ => simp at h
  | atom _ | or _ _ | diamond _ _ => rfl

/-- Predicate asserting that no subformula has nested double negation `¬¬ψ`. -/
def NoDoubleNeg : Formula α → Prop
  | .atom _ => True
  | .neg (.neg _) => False
  | .neg ψ => ψ.NoDoubleNeg
  | .or φ₁ φ₂ => φ₁.NoDoubleNeg ∧ φ₂.NoDoubleNeg
  | .diamond _ φ => φ.NoDoubleNeg

theorem noDoubleNeg_neg_neg_false {φ : Formula α} : ¬ (Formula.neg (Formula.neg φ)).NoDoubleNeg :=
  fun h => h

theorem noDoubleNeg_neg_of_isNeg_false {φ : Formula α} (hneg : φ.isNeg = false)
    (hndn : φ.NoDoubleNeg) : (Formula.neg φ).NoDoubleNeg := by
  cases φ with
  | neg _ => simp [isNeg] at hneg
  | atom _ | or _ _ | diamond _ _ => exact hndn

theorem noDoubleNeg_diamond {R : Rel} {φ : Formula α} (h : φ.NoDoubleNeg) :
    (Formula.diamond R φ).NoDoubleNeg := h

theorem noDoubleNeg_dualNeg {φ : Formula α} (h : φ.NoDoubleNeg) :
    φ.dualNeg.NoDoubleNeg := by
  cases φ with
  | atom a => trivial
  | neg ψ =>
    cases ψ with
    | neg _ => exact False.elim h
    | _ => exact h
  | or φ₁ φ₂ => exact h
  | diamond R ψ => exact h

theorem dualNeg_dualNeg {φ : Formula α} (h : φ.NoDoubleNeg) :
    φ.dualNeg.dualNeg = φ := by
  cases φ with
  | atom a => rfl
  | neg ψ =>
    cases ψ with
    | neg _ => exact False.elim h
    | atom _ | or _ _ | diamond _ _ => rfl
  | or φ₁ φ₂ => rfl
  | diamond R ψ => rfl

theorem dualNeg_ne_self (φ : Formula α) : φ.dualNeg ≠ φ := by
  cases φ with
  | neg ψ =>
    intro h
    have := congrArg size h
    simp [dualNeg, size] at this
  | atom _ | or _ _ | diamond _ _ =>
    intro h
    have := congrArg size h
    simp [dualNeg, size] at this

theorem noDoubleNeg_of_mem_subformulas [DecidableEq α] {φ ψ : Formula α}
    (hφ : φ.NoDoubleNeg) (hψ : ψ ∈ φ.subformulas) : ψ.NoDoubleNeg := by
  induction φ with
  | atom a =>
    simp only [subformulas, Finset.mem_singleton] at hψ
    exact hψ ▸ hφ
  | neg χ ih =>
    simp only [subformulas, Finset.mem_insert] at hψ
    rcases hψ with rfl | hψ
    · exact hφ
    · cases χ with
      | neg _ => exact False.elim hφ
      | atom _ | or _ _ | diamond _ _ => exact ih hφ hψ
  | or φ₁ φ₂ ih₁ ih₂ =>
    simp only [subformulas, Finset.mem_insert, Finset.mem_union] at hψ
    rcases hψ with rfl | hψ | hψ
    · exact hφ
    · exact ih₁ hφ.1 hψ
    · exact ih₂ hφ.2 hψ
  | diamond R χ ih =>
    simp only [subformulas, Finset.mem_insert] at hψ
    rcases hψ with rfl | hψ
    · exact hφ
    · exact ih hφ hψ

/-- Double-negation normalization: eliminates all `¬¬` pairs recursively. -/
@[expose]
def normNeg : Formula α → Formula α
  | .atom a => .atom a
  | .neg φ => dualNeg (normNeg φ)
  | .or φ₁ φ₂ => .or (normNeg φ₁) (normNeg φ₂)
  | .diamond R φ => .diamond R (normNeg φ)

@[simp]
theorem normNeg_atom (a : α) : (Formula.atom a).normNeg = .atom a := rfl

@[simp]
theorem normNeg_neg (φ : Formula α) : (Formula.neg φ).normNeg = φ.normNeg.dualNeg := rfl

@[simp]
theorem normNeg_or (φ₁ φ₂ : Formula α) :
    (Formula.or φ₁ φ₂).normNeg = .or φ₁.normNeg φ₂.normNeg := rfl

@[simp]
theorem normNeg_diamond (R : Rel) (φ : Formula α) :
    (Formula.diamond R φ).normNeg = .diamond R φ.normNeg := rfl

theorem noDoubleNeg_normNeg (φ : Formula α) : φ.normNeg.NoDoubleNeg := by
  induction φ with
  | atom a => trivial
  | neg φ ih => exact noDoubleNeg_dualNeg ih
  | or φ₁ φ₂ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | diamond R φ ih => exact ih

theorem normNeg_eq_self {φ : Formula α} (h : φ.NoDoubleNeg) : φ.normNeg = φ := by
  induction φ with
  | atom a => rfl
  | neg ψ ih =>
    cases ψ with
    | neg _ => exact False.elim h
    | atom a => rfl
    | or φ₁ φ₂ =>
      change dualNeg (Formula.or φ₁ φ₂).normNeg = Formula.neg (Formula.or φ₁ φ₂)
      rw [ih h]
      rfl
    | diamond R χ =>
      change dualNeg (Formula.diamond R χ).normNeg = Formula.neg (Formula.diamond R χ)
      rw [ih h]
      rfl
  | or φ₁ φ₂ ih₁ ih₂ =>
    simp only [normNeg, ih₁ h.1, ih₂ h.2]
  | diamond R ψ ih =>
    simp only [normNeg, ih h]

theorem size_normNeg_le (φ : Formula α) : φ.normNeg.size ≤ φ.size := by
  induction φ with
  | atom a => simp [normNeg, size]
  | neg ψ ih =>
    simp only [normNeg, size]
    cases h : ψ.normNeg with
    | neg χ =>
      simp only [dualNeg]
      have hχ : χ.size + 1 ≤ ψ.size := by simpa [h, size] using ih
      omega
    | atom a =>
      have hsz : (Formula.atom a).size ≤ ψ.size := h ▸ ih
      simp only [dualNeg, size] at hsz ⊢
      omega
    | or φ₁ φ₂ =>
      have hsz : (Formula.or φ₁ φ₂).size ≤ ψ.size := h ▸ ih
      simp only [dualNeg, size] at hsz ⊢
      omega
    | diamond R χ =>
      have hsz : (Formula.diamond R χ).size ≤ ψ.size := h ▸ ih
      simp only [dualNeg, size] at hsz ⊢
      omega
  | or φ₁ φ₂ ih₁ ih₂ =>
    simp only [normNeg, size]
    omega
  | diamond R ψ ih =>
    simp only [normNeg, size]
    omega

theorem subformulas_normNeg_subset [DecidableEq α] (φ : Formula α) :
    φ.normNeg.subformulas ⊆ φ.subformulas.image normNeg := by
  induction φ with
  | atom a =>
    simp [normNeg, subformulas]
  | neg ψ ih =>
    intro χ hχ
    simp only [normNeg] at hχ
    cases h : ψ.normNeg with
    | neg ξ =>
      rw [h] at hχ ih
      simp only [dualNeg] at hχ
      have hξ : χ ∈ (Formula.neg ξ).subformulas := by
        simp only [subformulas, Finset.mem_insert]
        exact Or.inr hχ
      have hmem := ih hξ
      simp only [subformulas, Finset.image_insert, Finset.mem_insert]
      exact Or.inr hmem
    | atom _ | or _ _ | diamond _ _ =>
      rw [h] at hχ ih
      simp only [dualNeg] at hχ
      rw [subformulas, Finset.mem_insert] at hχ
      simp only [subformulas, Finset.image_insert, Finset.mem_insert]
      rcases hχ with rfl | hχ
      · left
        simp [normNeg, h, dualNeg]
      · right
        exact ih hχ
  | or φ₁ φ₂ ih₁ ih₂ =>
    intro χ hχ
    simp only [normNeg, subformulas, Finset.mem_insert, Finset.mem_union] at hχ
    simp only [subformulas, Finset.image_insert, Finset.image_union, Finset.mem_insert,
      Finset.mem_union]
    rcases hχ with rfl | hχ | hχ
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (ih₁ hχ))
    · exact Or.inr (Or.inr (ih₂ hχ))
  | diamond R ψ ih =>
    intro χ hχ
    simp only [normNeg, subformulas, Finset.mem_insert] at hχ
    simp only [subformulas, Finset.image_insert, Finset.mem_insert]
    rcases hχ with rfl | hχ
    · exact Or.inl rfl
    · exact Or.inr (ih hχ)

theorem card_subformulas_normNeg_le [DecidableEq α] (φ : Formula α) :
    φ.normNeg.subformulas.card ≤ φ.subformulaCount :=
  (Finset.card_le_card (subformulas_normNeg_subset φ)).trans Finset.card_image_le

end Formula

/-- Non-singleton closed intervals `[left, right]` with `0 ≤ left < right < N` (`N ≤ ω`).
This is the domain `𝕀_N` (and equivalently the discrete grid `ℙ_N`) of Section 2.1 and 2.3. -/
@[ext]
structure Interval (N : ℕ∞) where
  /-- Left endpoint `x`. -/
  left : ℕ
  /-- Right endpoint `y`. -/
  right : ℕ
  /-- Strict order `x < y` (non-singleton interval). -/
  lt : left < right
  /-- Upper bound `y < N` in `ℕ∞`. -/
  right_lt : (right : ℕ∞) < N
  deriving DecidableEq

namespace Interval

variable {N : ℕ∞}

/-- Left endpoint also satisfies `left < N`. -/
theorem left_lt (I : Interval N) : (I.left : ℕ∞) < N :=
  lt_trans (WithTop.coe_lt_coe.mpr I.lt) I.right_lt

/-- Allen's "meets" relation `A`: `[x, y] A [x', y'] ↔ y = x'`. -/
@[expose]
def RelA (I J : Interval N) : Prop := I.right = J.left

theorem relA_iff (I J : Interval N) : RelA I J ↔ I.right = J.left := Iff.rfl

/-- Allen's "begins" relation `B`: `[x, y] B [x', y'] ↔ x = x' ∧ y' < y`. -/
@[expose]
def RelB (I J : Interval N) : Prop := I.left = J.left ∧ J.right < I.right

theorem relB_iff (I J : Interval N) : RelB I J ↔ I.left = J.left ∧ J.right < I.right := Iff.rfl

/-- Allen's "begun by" relation `B̄`: `[x, y] B̄ [x', y'] ↔ x = x' ∧ y < y'`. -/
@[expose]
def RelBBar (I J : Interval N) : Prop := I.left = J.left ∧ I.right < J.right

theorem relBBar_iff (I J : Interval N) :
    RelBBar I J ↔ I.left = J.left ∧ I.right < J.right := Iff.rfl

/-- Dispatching the three Allen relations indexed by `Rel`. -/
@[expose]
def Rel (R : Papers.arxiv_0912_3429.Rel) (I J : Interval N) : Prop :=
  match R with
  | .A => RelA I J
  | .B => RelB I J
  | .BBar => RelBBar I J

@[simp]
theorem rel_A (I J : Interval N) : Rel .A I J ↔ RelA I J := Iff.rfl

@[simp]
theorem rel_B (I J : Interval N) : Rel .B I J ↔ RelB I J := Iff.rfl

@[simp]
theorem rel_BBar (I J : Interval N) : Rel .BBar I J ↔ RelBBar I J := Iff.rfl

theorem relBBar_iff_relB_symm (I J : Interval N) : RelBBar I J ↔ RelB J I := by
  simp only [RelBBar, RelB, eq_comm]

theorem relB_trans {I J K : Interval N} (h₁ : RelB I J) (h₂ : RelB J K) : RelB I K :=
  ⟨h₁.1.trans h₂.1, lt_trans h₂.2 h₁.2⟩

theorem relBBar_trans {I J K : Interval N} (h₁ : RelBBar I J) (h₂ : RelBBar J K) :
    RelBBar I K :=
  ⟨h₁.1.trans h₂.1, lt_trans h₁.2 h₂.2⟩

theorem relA_of_relA_relB {I J K : Interval N} (h₁ : RelA I J) (h₂ : RelB J K) : RelA I K :=
  h₁.trans h₂.1

theorem relA_of_relA_relBBar {I J K : Interval N} (h₁ : RelA I J) (h₂ : RelBBar J K) :
    RelA I K :=
  h₁.trans h₂.1

/-- Construct a finite-length interval from `ℕ` inequalities. -/
@[expose]
def mkFin {n : ℕ} (x y : ℕ) (hxy : x < y) (hy : y < n) : Interval (n : ℕ∞) :=
  ⟨x, y, hxy, WithTop.coe_lt_coe.mpr hy⟩

@[simp]
theorem mkFin_left {n : ℕ} (x y : ℕ) (hxy : x < y) (hy : y < n) :
    (mkFin x y hxy hy).left = x := rfl

@[simp]
theorem mkFin_right {n : ℕ} (x y : ℕ) (hxy : x < y) (hy : y < n) :
    (mkFin x y hxy hy).right = y := rfl

/-- Construct an infinite-length interval from `x < y`. -/
@[expose]
def mkInf (x y : ℕ) (hxy : x < y) : Interval (⊤ : ℕ∞) :=
  ⟨x, y, hxy, ENat.natCast_lt_top y⟩

@[simp]
theorem mkInf_left (x y : ℕ) (hxy : x < y) : (mkInf x y hxy).left = x := rfl

@[simp]
theorem mkInf_right (x y : ℕ) (hxy : x < y) : (mkInf x y hxy).right = y := rfl

end Interval

/-- An interval temporal structure `𝒮 = (𝕀_N, A, B, B̄, σ)` of length `N ≤ ω` over propositional
variables `α`, determined by its valuation `val : Interval N → Set α`. -/
@[ext]
structure IntervalStructure (α : Type*) (N : ℕ∞) where
  /-- Valuation mapping each interval to the set of propositional variables true on it. -/
  val : Interval N → Set α

namespace IntervalStructure

variable {α : Type*} {N : ℕ∞}

/-- Satisfaction relation `𝒮, I ⊨ φ` of `ABB` (Section 2.1). -/
def Sat (S : IntervalStructure α N) (I : Interval N) : Formula α → Prop
  | .atom a => a ∈ S.val I
  | .neg φ => ¬ S.Sat I φ
  | .or φ₁ φ₂ => S.Sat I φ₁ ∨ S.Sat I φ₂
  | .diamond R φ => ∃ J : Interval N, Interval.Rel R I J ∧ S.Sat J φ

@[simp]
theorem sat_atom (S : IntervalStructure α N) (I : Interval N) (a : α) :
    S.Sat I (.atom a) ↔ a ∈ S.val I := Iff.rfl

@[simp]
theorem sat_neg (S : IntervalStructure α N) (I : Interval N) (φ : Formula α) :
    S.Sat I (.neg φ) ↔ ¬ S.Sat I φ := Iff.rfl

@[simp]
theorem sat_or (S : IntervalStructure α N) (I : Interval N) (φ₁ φ₂ : Formula α) :
    S.Sat I (.or φ₁ φ₂) ↔ S.Sat I φ₁ ∨ S.Sat I φ₂ := Iff.rfl

@[simp]
theorem sat_diamond (S : IntervalStructure α N) (I : Interval N) (R : Rel) (φ : Formula α) :
    S.Sat I (.diamond R φ) ↔ ∃ J : Interval N, Interval.Rel R I J ∧ S.Sat J φ := Iff.rfl

@[simp]
theorem sat_and (S : IntervalStructure α N) (I : Interval N) (φ₁ φ₂ : Formula α) :
    S.Sat I (Formula.and φ₁ φ₂) ↔ S.Sat I φ₁ ∧ S.Sat I φ₂ := by
  simp only [Formula.and, sat_neg, sat_or, not_or, not_not]

@[simp]
theorem sat_imp (S : IntervalStructure α N) (I : Interval N) (φ₁ φ₂ : Formula α) :
    S.Sat I (Formula.imp φ₁ φ₂) ↔ (S.Sat I φ₁ → S.Sat I φ₂) := by
  simp only [Formula.imp, sat_or, sat_neg, imp_iff_not_or]

@[simp]
theorem sat_box (S : IntervalStructure α N) (I : Interval N) (R : Rel) (φ : Formula α) :
    S.Sat I (Formula.box R φ) ↔ ∀ J : Interval N, Interval.Rel R I J → S.Sat J φ := by
  simp only [Formula.box, sat_neg, sat_diamond, not_exists, not_and, not_not]

@[simp]
theorem sat_top (S : IntervalStructure α N) (I : Interval N) (p : α) :
    S.Sat I (Formula.top p) := by
  simp only [Formula.top, sat_or, sat_atom, sat_neg]
  exact Classical.em _

@[simp]
theorem sat_bot (S : IntervalStructure α N) (I : Interval N) (p : α) :
    ¬ S.Sat I (Formula.bot p) := by
  simp only [Formula.bot, sat_and, sat_atom, sat_neg, and_not_self, not_false_eq_true]

theorem sat_dualNeg_iff (S : IntervalStructure α N) (I : Interval N) (φ : Formula α) :
    S.Sat I φ.dualNeg ↔ ¬ S.Sat I φ := by
  cases φ with
  | neg ψ => simp [Formula.dualNeg]
  | atom _ | or _ _ | diamond _ _ => simp [Formula.dualNeg]

theorem sat_normNeg_iff (S : IntervalStructure α N) (I : Interval N) (φ : Formula α) :
    S.Sat I φ.normNeg ↔ S.Sat I φ := by
  induction φ generalizing I with
  | atom a => rfl
  | neg ψ ih =>
    simp only [Formula.normNeg, sat_dualNeg_iff, sat_neg, ih]
  | or φ₁ φ₂ ih₁ ih₂ =>
    simp only [Formula.normNeg, sat_or, ih₁, ih₂]
  | diamond R ψ ih =>
    simp only [Formula.normNeg, sat_diamond]
    exact exists_congr fun J => and_congr_right fun _ => ih J

/-- An interval structure `𝒮` satisfies `φ` if `𝒮, I ⊨ φ` for some interval `I`. -/
def Satisfies (S : IntervalStructure α N) (φ : Formula α) : Prop :=
  ∃ I : Interval N, S.Sat I φ

theorem satisfies_iff (S : IntervalStructure α N) (φ : Formula α) :
    S.Satisfies φ ↔ ∃ I : Interval N, S.Sat I φ := Iff.rfl

theorem satisfies_normNeg_iff (S : IntervalStructure α N) (φ : Formula α) :
    S.Satisfies φ.normNeg ↔ S.Satisfies φ :=
  exists_congr fun I => S.sat_normNeg_iff I φ

/-- Semantic characterization of `⟨B⟩^k ⊤`: holds at `[x, y]` iff `k < y - x`
(Section 2.1 metric constraints). -/
theorem sat_iterDiamondB_top_iff (S : IntervalStructure α N) (p : α) :
    ∀ (k : ℕ) (I : Interval N), S.Sat I (Formula.iterDiamondB k (Formula.top p)) ↔
      k < I.right - I.left
  | 0, I => by
    have := I.lt
    simp only [Formula.iterDiamondB, sat_top, true_iff]
    omega
  | k + 1, I => by
    simp only [Formula.iterDiamondB, Formula.diamondB, sat_diamond, Interval.Rel, Interval.RelB]
    constructor
    · rintro ⟨J, ⟨hL, hR⟩, hJ⟩
      have hk := (sat_iterDiamondB_top_iff S p k J).mp hJ
      omega
    · intro h
      have hlt : I.left < I.right - 1 := by omega
      have hrt : ((I.right - 1 : ℕ) : ℕ∞) < N :=
        lt_trans (WithTop.coe_lt_coe.mpr (by omega : I.right - 1 < I.right)) I.right_lt
      let J : Interval N := ⟨I.left, I.right - 1, hlt, hrt⟩
      refine ⟨J, ⟨rfl, by simp [J]; omega⟩, (sat_iterDiamondB_top_iff S p k J).mpr ?_⟩
      simp [J]
      omega

/-- Semantic characterization of `[B]^k ⊥`: holds at `[x, y]` iff `y - x ≤ k`
(Section 2.1 metric constraints). -/
theorem sat_iterBoxB_bot_iff (S : IntervalStructure α N) (p : α) :
    ∀ (k : ℕ) (I : Interval N), S.Sat I (Formula.iterBoxB k (Formula.bot p)) ↔
      I.right - I.left ≤ k
  | 0, I => by
    have := I.lt
    simp only [Formula.iterBoxB, sat_bot, false_iff]
    omega
  | k + 1, I => by
    simp only [Formula.iterBoxB, Formula.boxB, sat_box, Interval.Rel, Interval.RelB]
    constructor
    · intro h
      by_contra hgt
      have hlt : I.left < I.right - 1 := by omega
      have hrt : ((I.right - 1 : ℕ) : ℕ∞) < N :=
        lt_trans (WithTop.coe_lt_coe.mpr (by omega : I.right - 1 < I.right)) I.right_lt
      let J : Interval N := ⟨I.left, I.right - 1, hlt, hrt⟩
      have hJ := (sat_iterBoxB_bot_iff S p k J).mp (h J ⟨rfl, by simp [J]; omega⟩)
      simp [J] at hJ
      omega
    · intro h J ⟨hL, hR⟩
      exact (sat_iterBoxB_bot_iff S p k J).mpr (by omega)

/-- A unit interval `[x, x + 1]` is characterized by `[B] ⊥`. -/
theorem sat_boxB_bot_iff (S : IntervalStructure α N) (p : α) (I : Interval N) :
    S.Sat I (Formula.boxB (Formula.bot p)) ↔ I.right = I.left + 1 := by
  have h := S.sat_iterBoxB_bot_iff p 1 I
  simp only [Formula.iterBoxB] at h
  rw [h]
  have hlt := I.lt
  omega

end IntervalStructure

/-- `φ` is satisfiable over prefixes of `ℕ` (finite or infinite, `N ≤ ω`). -/
def Satisfiable {α : Type*} (φ : Formula α) : Prop :=
  ∃ (N : ℕ∞) (S : IntervalStructure α N), S.Satisfies φ

theorem satisfiable_iff {α : Type*} (φ : Formula α) :
    Satisfiable φ ↔ ∃ (N : ℕ∞) (S : IntervalStructure α N), S.Satisfies φ := Iff.rfl

/-- `φ` is satisfiable over some finite interval structure (`N < ω`). -/
def SatisfiableFinite {α : Type*} (φ : Formula α) : Prop :=
  ∃ (N : ℕ) (S : IntervalStructure α (N : ℕ∞)), S.Satisfies φ

theorem satisfiableFinite_iff {α : Type*} (φ : Formula α) :
    SatisfiableFinite φ ↔ ∃ (N : ℕ) (S : IntervalStructure α (N : ℕ∞)), S.Satisfies φ := Iff.rfl

/-- `φ` is satisfiable over an infinite interval structure (`N = ω`). -/
def SatisfiableInfinite {α : Type*} (φ : Formula α) : Prop :=
  ∃ (S : IntervalStructure α (⊤ : ℕ∞)), S.Satisfies φ

theorem satisfiableInfinite_iff {α : Type*} (φ : Formula α) :
    SatisfiableInfinite φ ↔ ∃ (S : IntervalStructure α (⊤ : ℕ∞)), S.Satisfies φ := Iff.rfl

theorem satisfiable_iff_finite_or_infinite {α : Type*} (φ : Formula α) :
    Satisfiable φ ↔ SatisfiableFinite φ ∨ SatisfiableInfinite φ := by
  constructor
  · rintro ⟨N, S, hS⟩
    cases N with
    | top => exact Or.inr ⟨S, hS⟩
    | coe n => exact Or.inl ⟨n, S, hS⟩
  · rintro (⟨n, S, hS⟩ | ⟨S, hS⟩)
    · exact ⟨(n : ℕ∞), S, hS⟩
    · exact ⟨⊤, S, hS⟩

end Papers.arxiv_0912_3429
