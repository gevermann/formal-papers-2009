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

public import Papers.arxiv_0912_3429.Syntax
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Powerset

/-!
# Atoms, Types, Dependencies, and Compass Structures for `ABB`

This module formalizes Sections 2.2 and 2.3 (plus Lemma `lemma:entanglement` from Section 3.1) of
Montanari, Puppis, Sala, and Sciavicco (`arXiv:0912.3429`).

## Main definitions

* `Papers.arxiv_0912_3429.closure`, `Papers.arxiv_0912_3429.eclosure`: the closure
  `𝒞l(φ)` and extended closure `𝒞l⁺(φ)` of an `ABB`-formula `φ`.
* `Papers.arxiv_0912_3429.Atom`: locally consistent maximal subsets of `eclosure φ`.
* `Papers.arxiv_0912_3429.Atom.obs`, `Papers.arxiv_0912_3429.Atom.req`: observables and
  `R`-requests of an atom.
* `Papers.arxiv_0912_3429.Atom.DepA`, `Papers.arxiv_0912_3429.Atom.DepB`: dependency
  relations `⟶_A` and `⟶_B` between atoms.
* `Papers.arxiv_0912_3429.IntervalStructure.typeOf`: the `φ`-type `𝒯ype_𝒮(I)` of an interval.
* `Papers.arxiv_0912_3429.CompassStructure`: consistent and fulfilling `φ`-compass structures
  (Definition `def:compassstructure`).
* `Papers.arxiv_0912_3429.CompassStructure.shading`: the shading `𝒮hading_𝒢(y)` of row `y`.

## Main results

* `Papers.arxiv_0912_3429.card_atom_le`: `Fintype.card (Atom φ) ≤ 2 ^ (7 * φ.subformulaCount)`.
* `Papers.arxiv_0912_3429.Atom.depB_trans`: transitivity of `⟶_B`.
* `Papers.arxiv_0912_3429.Atom.entanglement`: Lemma `lemma:entanglement`
  (`F ⟶_A H ∧ G ⟶_B H → F ⟶_A G`).
* `Papers.arxiv_0912_3429.IntervalStructure.view_to_type_A`,
  `Papers.arxiv_0912_3429.IntervalStructure.view_to_type_B`: view-to-type dependencies.
* `Papers.arxiv_0912_3429.compassStructure_iff_satisfiable`: Proposition `prop:compassstructure`
  (plus finite and infinite specializations).

## References

* A. Montanari, G. Puppis, P. Sala, G. Sciavicco, *Decidability of the interval temporal logic
  `ABBar` over the natural numbers*, STACS 2010, pp. 597–608 (`arXiv:0912.3429`).
-/

public section

namespace Papers.arxiv_0912_3429

variable {α : Type*} [DecidableEq α]

/-- Non-negated subformulas of `φ.normNeg`. -/
def posClosure (φ : Formula α) : Finset (Formula α) :=
  φ.normNeg.subformulas.filter fun ψ => !ψ.isNeg

/-- The closure `𝒞l(φ)`: subformulas of `φ` (up to `¬¬α ≡ α`) and their negations. -/
def closure (φ : Formula α) : Finset (Formula α) :=
  posClosure φ ∪ (posClosure φ).image Formula.neg

/-- Non-negated formulas in the extended closure `𝒞l⁺(φ)`. -/
def posEClosure (φ : Formula α) : Finset (Formula α) :=
  posClosure φ ∪
    ((closure φ).image (.diamond .A) ∪
      ((closure φ).image (.diamond .B) ∪ (closure φ).image (.diamond .BBar)))

/-- The extended closure `𝒞l⁺(φ)`: `𝒞l(φ)` together with `⟨R⟩ψ` and `¬⟨R⟩ψ` for
`R ∈ {A, B, B̄}` and `ψ ∈ 𝒞l(φ)`. -/
def eclosure (φ : Formula α) : Finset (Formula α) :=
  posEClosure φ ∪ (posEClosure φ).image Formula.neg

theorem mem_posClosure_iff {φ ψ : Formula α} :
    ψ ∈ posClosure φ ↔ ψ ∈ φ.normNeg.subformulas ∧ ψ.isNeg = false := by
  simp [posClosure]

theorem mem_closure_iff {φ ψ : Formula α} :
    ψ ∈ closure φ ↔ ψ ∈ posClosure φ ∨ ∃ χ ∈ posClosure φ, Formula.neg χ = ψ := by
  simp [closure]

theorem mem_posEClosure_iff {φ ψ : Formula α} :
    ψ ∈ posEClosure φ ↔
      ψ ∈ posClosure φ ∨
      (∃ χ ∈ closure φ, Formula.diamond .A χ = ψ) ∨
      (∃ χ ∈ closure φ, Formula.diamond .B χ = ψ) ∨
      (∃ χ ∈ closure φ, Formula.diamond .BBar χ = ψ) := by
  simp [posEClosure]

theorem mem_eclosure_iff {φ ψ : Formula α} :
    ψ ∈ eclosure φ ↔ ψ ∈ posEClosure φ ∨ ∃ χ ∈ posEClosure φ, Formula.neg χ = ψ := by
  simp [eclosure]

theorem isNeg_eq_false_of_mem_posClosure {φ ψ : Formula α} (h : ψ ∈ posClosure φ) :
    ψ.isNeg = false := by
  simp only [posClosure, Finset.mem_filter, Bool.not_eq_true'] at h
  exact h.2

theorem noDoubleNeg_of_mem_posClosure {φ ψ : Formula α} (h : ψ ∈ posClosure φ) :
    ψ.NoDoubleNeg := by
  simp only [posClosure, Finset.mem_filter] at h
  exact Formula.noDoubleNeg_of_mem_subformulas (Formula.noDoubleNeg_normNeg φ) h.1

theorem mem_closure_of_mem_subformulas_normNeg {φ ψ : Formula α}
    (h : ψ ∈ φ.normNeg.subformulas) : ψ ∈ closure φ := by
  have hndn := Formula.noDoubleNeg_of_mem_subformulas (Formula.noDoubleNeg_normNeg φ) h
  cases ψ with
  | neg χ =>
    have hχsub : χ ∈ φ.normNeg.subformulas :=
      Formula.mem_subformulas_trans h (Formula.mem_subformulas_of_neg χ)
    have hχneg : χ.isNeg = false := by
      cases χ with
      | neg _ => exact False.elim (Formula.noDoubleNeg_neg_neg_false hndn)
      | atom _ | or _ _ | diamond _ _ => rfl
    have hχpos : χ ∈ posClosure φ := by
      simp [posClosure, hχsub, hχneg]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem Formula.neg hχpos)
  | atom _ | or _ _ | diamond _ _ =>
    exact Finset.mem_union_left _ (by simp [posClosure, h])

theorem normNeg_mem_closure (φ : Formula α) : φ.normNeg ∈ closure φ :=
  mem_closure_of_mem_subformulas_normNeg (Formula.self_mem_subformulas _)

theorem noDoubleNeg_of_mem_closure {φ ψ : Formula α} (h : ψ ∈ closure φ) :
    ψ.NoDoubleNeg := by
  simp only [closure, Finset.mem_union, Finset.mem_image] at h
  rcases h with h | ⟨χ, hχ, rfl⟩
  · exact noDoubleNeg_of_mem_posClosure h
  · exact Formula.noDoubleNeg_neg_of_isNeg_false
      (isNeg_eq_false_of_mem_posClosure hχ) (noDoubleNeg_of_mem_posClosure hχ)

theorem dualNeg_mem_closure {φ ψ : Formula α} (h : ψ ∈ closure φ) :
    ψ.dualNeg ∈ closure φ := by
  simp only [closure, Finset.mem_union, Finset.mem_image] at h ⊢
  rcases h with h | ⟨χ, hχ, rfl⟩
  · have hneg := isNeg_eq_false_of_mem_posClosure h
    cases ψ with
    | neg _ => simp at hneg
    | atom _ | or _ _ | diamond _ _ =>
      exact Or.inr ⟨_, h, rfl⟩
  · exact Or.inl hχ

theorem mem_closure_of_neg_mem_closure {φ ψ : Formula α} (h : Formula.neg ψ ∈ closure φ) :
    ψ ∈ closure φ :=
  dualNeg_mem_closure h

theorem mem_closure_of_or_mem_closure {φ ψ₁ ψ₂ : Formula α}
    (h : Formula.or ψ₁ ψ₂ ∈ closure φ) : ψ₁ ∈ closure φ ∧ ψ₂ ∈ closure φ := by
  simp only [closure, Finset.mem_union, Finset.mem_image] at h
  rcases h with h | ⟨χ, _, hχ⟩
  · simp only [posClosure, Finset.mem_filter] at h
    have h₁ : ψ₁ ∈ φ.normNeg.subformulas :=
      Formula.mem_subformulas_trans h.1 (Formula.mem_subformulas_of_or_left ψ₁ ψ₂)
    have h₂ : ψ₂ ∈ φ.normNeg.subformulas :=
      Formula.mem_subformulas_trans h.1 (Formula.mem_subformulas_of_or_right ψ₁ ψ₂)
    exact ⟨mem_closure_of_mem_subformulas_normNeg h₁, mem_closure_of_mem_subformulas_normNeg h₂⟩
  · cases hχ

theorem mem_closure_of_diamond_mem_closure {φ ψ : Formula α} {R : Rel}
    (h : Formula.diamond R ψ ∈ closure φ) : ψ ∈ closure φ := by
  simp only [closure, Finset.mem_union, Finset.mem_image] at h
  rcases h with h | ⟨χ, _, hχ⟩
  · simp only [posClosure, Finset.mem_filter] at h
    have hψ : ψ ∈ φ.normNeg.subformulas :=
      Formula.mem_subformulas_trans h.1 (Formula.mem_subformulas_of_diamond R ψ)
    exact mem_closure_of_mem_subformulas_normNeg hψ
  · cases hχ

theorem isNeg_eq_false_of_mem_posEClosure {φ ψ : Formula α} (h : ψ ∈ posEClosure φ) :
    ψ.isNeg = false := by
  simp only [posEClosure, Finset.mem_union, Finset.mem_image] at h
  rcases h with h | ⟨χ, _, rfl⟩ | ⟨χ, _, rfl⟩ | ⟨χ, _, rfl⟩
  · exact isNeg_eq_false_of_mem_posClosure h
  · rfl
  · rfl
  · rfl

theorem noDoubleNeg_of_mem_posEClosure {φ ψ : Formula α} (h : ψ ∈ posEClosure φ) :
    ψ.NoDoubleNeg := by
  simp only [posEClosure, Finset.mem_union, Finset.mem_image] at h
  rcases h with h | ⟨χ, hχ, rfl⟩ | ⟨χ, hχ, rfl⟩ | ⟨χ, hχ, rfl⟩
  · exact noDoubleNeg_of_mem_posClosure h
  · exact Formula.noDoubleNeg_diamond (noDoubleNeg_of_mem_closure hχ)
  · exact Formula.noDoubleNeg_diamond (noDoubleNeg_of_mem_closure hχ)
  · exact Formula.noDoubleNeg_diamond (noDoubleNeg_of_mem_closure hχ)

theorem noDoubleNeg_of_mem_eclosure {φ ψ : Formula α} (h : ψ ∈ eclosure φ) :
    ψ.NoDoubleNeg := by
  simp only [eclosure, Finset.mem_union, Finset.mem_image] at h
  rcases h with h | ⟨χ, hχ, rfl⟩
  · exact noDoubleNeg_of_mem_posEClosure h
  · exact Formula.noDoubleNeg_neg_of_isNeg_false
      (isNeg_eq_false_of_mem_posEClosure hχ) (noDoubleNeg_of_mem_posEClosure hχ)

theorem closure_subset_eclosure (φ : Formula α) : closure φ ⊆ eclosure φ := by
  intro ψ hψ
  simp only [closure, Finset.mem_union, Finset.mem_image] at hψ
  simp only [eclosure, Finset.mem_union, Finset.mem_image]
  rcases hψ with h | ⟨χ, hχ, rfl⟩
  · exact Or.inl (Finset.mem_union_left _ h)
  · exact Or.inr ⟨χ, Finset.mem_union_left _ hχ, rfl⟩

theorem diamond_mem_posEClosure {φ ψ : Formula α} (R : Rel) (hψ : ψ ∈ closure φ) :
    Formula.diamond R ψ ∈ posEClosure φ := by
  simp only [posEClosure, Finset.mem_union, Finset.mem_image]
  cases R with
  | A => exact Or.inr (Or.inl ⟨ψ, hψ, rfl⟩)
  | B => exact Or.inr (Or.inr (Or.inl ⟨ψ, hψ, rfl⟩))
  | BBar => exact Or.inr (Or.inr (Or.inr ⟨ψ, hψ, rfl⟩))

theorem diamond_mem_eclosure {φ ψ : Formula α} (R : Rel) (hψ : ψ ∈ closure φ) :
    Formula.diamond R ψ ∈ eclosure φ :=
  Finset.mem_union_left _ (diamond_mem_posEClosure R hψ)

theorem dualNeg_mem_eclosure {φ ψ : Formula α} (h : ψ ∈ eclosure φ) :
    ψ.dualNeg ∈ eclosure φ := by
  simp only [eclosure, Finset.mem_union, Finset.mem_image] at h ⊢
  rcases h with h | ⟨χ, hχ, rfl⟩
  · have hneg := isNeg_eq_false_of_mem_posEClosure h
    cases ψ with
    | neg _ => simp at hneg
    | atom _ | or _ _ | diamond _ _ => exact Or.inr ⟨_, h, rfl⟩
  · exact Or.inl hχ

theorem mem_closure_of_or_mem_eclosure {φ ψ₁ ψ₂ : Formula α}
    (h : Formula.or ψ₁ ψ₂ ∈ eclosure φ) : Formula.or ψ₁ ψ₂ ∈ closure φ := by
  simp only [eclosure, posEClosure, Finset.mem_union, Finset.mem_image] at h
  rcases h with (h | ⟨_, _, h1⟩ | ⟨_, _, h2⟩ | ⟨_, _, h3⟩) | ⟨_, _, h4⟩
  · exact Finset.mem_union_left _ h
  · cases h1
  · cases h2
  · cases h3
  · cases h4

theorem card_posClosure_le (φ : Formula α) :
    (posClosure φ).card ≤ φ.subformulaCount :=
  (Finset.card_filter_le _ _).trans (Formula.card_subformulas_normNeg_le φ)

theorem card_closure_le (φ : Formula α) :
    (closure φ).card ≤ 2 * (posClosure φ).card := by
  calc (closure φ).card
      ≤ (posClosure φ).card + ((posClosure φ).image Formula.neg).card := Finset.card_union_le _ _
    _ ≤ (posClosure φ).card + (posClosure φ).card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * (posClosure φ).card := by omega

theorem card_closure_le_two_mul (φ : Formula α) :
    (closure φ).card ≤ 2 * φ.subformulaCount :=
  (card_closure_le φ).trans (Nat.mul_le_mul_left 2 (card_posClosure_le φ))

theorem card_posEClosure_le (φ : Formula α) :
    (posEClosure φ).card ≤ 7 * φ.subformulaCount := by
  have h1 := card_posClosure_le φ
  have h2 := card_closure_le φ
  have hu1 := Finset.card_union_le (posClosure φ)
    ((closure φ).image (Formula.diamond .A) ∪
      ((closure φ).image (Formula.diamond .B) ∪ (closure φ).image (Formula.diamond .BBar)))
  have hu2 := Finset.card_union_le ((closure φ).image (Formula.diamond .A))
    ((closure φ).image (Formula.diamond .B) ∪ (closure φ).image (Formula.diamond .BBar))
  have hu3 := Finset.card_union_le ((closure φ).image (Formula.diamond .B))
    ((closure φ).image (Formula.diamond .BBar))
  have hiA : ((closure φ).image (Formula.diamond .A)).card ≤ (closure φ).card :=
    Finset.card_image_le
  have hiB : ((closure φ).image (Formula.diamond .B)).card ≤ (closure φ).card :=
    Finset.card_image_le
  have hiBB : ((closure φ).image (Formula.diamond .BBar)).card ≤ (closure φ).card :=
    Finset.card_image_le
  change (posEClosure φ).card ≤ _ at hu1
  omega

theorem card_eclosure_le (φ : Formula α) :
    (eclosure φ).card ≤ 14 * φ.subformulaCount := by
  have h1 := card_posEClosure_le φ
  have hu := Finset.card_union_le (posEClosure φ) ((posEClosure φ).image Formula.neg)
  have hi : ((posEClosure φ).image Formula.neg).card ≤ (posEClosure φ).card := Finset.card_image_le
  change (eclosure φ).card ≤ _ at hu
  omega

/-- A `φ`-atom (Section 2.2): a non-empty, locally consistent maximal subset `F ⊆ 𝒞l⁺(φ)`. -/
@[ext]
structure Atom (φ : Formula α) where
  /-- Underlying set of formulas from `eclosure φ`. -/
  formulas : Finset (Formula α)
  /-- `F ⊆ 𝒞l⁺(φ)`. -/
  subset_eclosure : formulas ⊆ eclosure φ
  /-- `F` is non-empty. -/
  nonempty : formulas.Nonempty
  /-- Negation completeness: `ψ ∈ F ↔ ~ψ ∉ F` for all `ψ ∈ 𝒞l⁺(φ)`. -/
  neg_complete : ∀ ψ ∈ eclosure φ, ψ ∈ formulas ↔ ψ.dualNeg ∉ formulas
  /-- Disjunction consistency: `ψ₁ ∨ ψ₂ ∈ F ↔ ψ₁ ∈ F ∨ ψ₂ ∈ F` for `ψ₁ ∨ ψ₂ ∈ 𝒞l⁺(φ)`. -/
  or_consistent : ∀ ψ₁ ψ₂, Formula.or ψ₁ ψ₂ ∈ eclosure φ →
    (Formula.or ψ₁ ψ₂ ∈ formulas ↔ ψ₁ ∈ formulas ∨ ψ₂ ∈ formulas)

namespace Atom

instance decidableEqAtom {φ : Formula α} : DecidableEq (Atom φ) :=
  fun F G => decidable_of_iff (F.formulas = G.formulas) Atom.ext_iff.symm

/-- The positive subset `F ∩ posEClosure φ` viewed in `(posEClosure φ).powerset`. -/
def toPosSubset {φ : Formula α} (F : Atom φ) :
    { s : Finset (Formula α) // s ∈ (posEClosure φ).powerset } :=
  ⟨F.formulas ∩ posEClosure φ, Finset.mem_powerset.mpr Finset.inter_subset_right⟩

theorem toPosSubset_injective (φ : Formula α) :
    Function.Injective (toPosSubset (φ := φ)) := by
  intro F G hFG
  have hsub : F.formulas ∩ posEClosure φ = G.formulas ∩ posEClosure φ := congrArg Subtype.val hFG
  ext ψ
  by_cases hψ : ψ ∈ eclosure φ
  · simp only [eclosure, Finset.mem_union, Finset.mem_image] at hψ
    rcases hψ with hpos | ⟨χ, hχ, rfl⟩
    · have hmem := Finset.ext_iff.mp hsub ψ
      simpa [Finset.mem_inter, hpos] using hmem
    · have hχe : χ ∈ eclosure φ := Finset.mem_union_left _ hχ
      have hneg : χ.isNeg = false := isNeg_eq_false_of_mem_posEClosure hχ
      have hdual : χ.dualNeg = Formula.neg χ := Formula.dualNeg_of_isNeg_false hneg
      have hF := F.neg_complete χ hχe
      have hG := G.neg_complete χ hχe
      rw [hdual] at hF hG
      have hposEq : χ ∈ F.formulas ↔ χ ∈ G.formulas := by
        have hmem := Finset.ext_iff.mp hsub χ
        simpa [Finset.mem_inter, hχ] using hmem
      tauto
  · exact ⟨fun h => False.elim (hψ (F.subset_eclosure h)),
      fun h => False.elim (hψ (G.subset_eclosure h))⟩

noncomputable instance fintypeAtom (φ : Formula α) : Fintype (Atom φ) :=
  Fintype.ofInjective (toPosSubset (φ := φ)) (toPosSubset_injective φ)

/-- Upper bound on the number of `φ`-atoms: `|Atoms(φ)| ≤ 2 ^ (7 * |φ|)` (Section 2.2). -/
theorem card_atom_le (φ : Formula α) :
    Fintype.card (Atom φ) ≤ 2 ^ (7 * φ.subformulaCount) := by
  calc Fintype.card (Atom φ)
      ≤ Fintype.card { s : Finset (Formula α) // s ∈ (posEClosure φ).powerset } :=
        Fintype.card_le_of_injective _ (toPosSubset_injective φ)
    _ = ((posEClosure φ).powerset).card := Fintype.card_coe _
    _ = 2 ^ (posEClosure φ).card := Finset.card_powerset _
    _ ≤ 2 ^ (7 * φ.subformulaCount) :=
        Nat.pow_le_pow_right (by omega) (card_posEClosure_le φ)

/-- The set `𝒪bs(F)` of observables of an atom `F`: formulas in `𝒞l(φ) ∩ F`. -/
def obs {φ : Formula α} (F : Atom φ) : Finset (Formula α) :=
  (closure φ).filter fun ψ => ψ ∈ F.formulas

/-- The set `ℛeq_R(F)` of `R`-requests of an atom `F`: `{ψ ∈ 𝒞l(φ) | ⟨R⟩ψ ∈ F}`. -/
def req {φ : Formula α} (R : Rel) (F : Atom φ) : Finset (Formula α) :=
  (closure φ).filter fun ψ => Formula.diamond R ψ ∈ F.formulas

@[simp]
theorem mem_obs {φ : Formula α} {F : Atom φ} {ψ : Formula α} :
    ψ ∈ F.obs ↔ ψ ∈ closure φ ∧ ψ ∈ F.formulas :=
  Finset.mem_filter

@[simp]
theorem mem_req {φ : Formula α} {R : Rel} {F : Atom φ} {ψ : Formula α} :
    ψ ∈ F.req R ↔ ψ ∈ closure φ ∧ Formula.diamond R ψ ∈ F.formulas :=
  Finset.mem_filter

/-- The union `𝒪bs(G) ∪ ℛeq_B(G) ∪ ℛeq_{B̄}(G)`. -/
def verticalSpan {φ : Formula α} (G : Atom φ) : Finset (Formula α) :=
  G.obs ∪ G.req .B ∪ G.req .BBar

/-- The `A`-dependency relation `F ⟶_A G` between atoms (Section 2.2). -/
def DepA {φ : Formula α} (F G : Atom φ) : Prop :=
  F.req .A = G.obs ∪ G.req .B ∪ G.req .BBar

theorem depA_iff {φ : Formula α} {F G : Atom φ} :
    DepA F G ↔ F.req .A = G.obs ∪ G.req .B ∪ G.req .BBar := Iff.rfl

/-- The `B`-dependency relation `F ⟶_B G` between atoms (Section 2.2). -/
def DepB {φ : Formula α} (F G : Atom φ) : Prop :=
  (F.obs ∪ F.req .BBar ⊆ G.req .BBar) ∧
  (G.req .BBar ⊆ F.obs ∪ F.req .BBar ∪ F.req .B) ∧
  (G.obs ∪ G.req .B ⊆ F.req .B) ∧
  (F.req .B ⊆ G.obs ∪ G.req .B ∪ G.req .BBar)

theorem depB_obs_subset_reqBBar {φ : Formula α} {F G : Atom φ} (h : DepB F G) :
    F.obs ⊆ G.req .BBar :=
  Finset.subset_union_left.trans h.1

theorem depB_reqBBar_subset_reqBBar {φ : Formula α} {F G : Atom φ} (h : DepB F G) :
    F.req .BBar ⊆ G.req .BBar :=
  Finset.subset_union_right.trans h.1

theorem depB_obs_subset_reqB {φ : Formula α} {F G : Atom φ} (h : DepB F G) :
    G.obs ⊆ F.req .B :=
  Finset.subset_union_left.trans h.2.2.1

theorem depB_reqB_subset_reqB {φ : Formula α} {F G : Atom φ} (h : DepB F G) :
    G.req .B ⊆ F.req .B :=
  Finset.subset_union_right.trans h.2.2.1

theorem depB_iff {φ : Formula α} {F G : Atom φ} :
    DepB F G ↔
      (F.obs ∪ F.req .BBar ⊆ G.req .BBar) ∧
      (G.req .BBar ⊆ F.obs ∪ F.req .BBar ∪ F.req .B) ∧
      (G.obs ∪ G.req .B ⊆ F.req .B) ∧
      (F.req .B ⊆ G.obs ∪ G.req .B ∪ G.req .BBar) := Iff.rfl

/-- Transitivity of `⟶_B` (Section 2.2). -/
theorem depB_trans {φ : Formula α} {F G H : Atom φ}
    (hFG : DepB F G) (hGH : DepB G H) : DepB F H := by
  rcases hFG with ⟨h1, h2, h3, h4⟩
  rcases hGH with ⟨k1, k2, k3, k4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    exact k1 (Finset.mem_union_right _ (h1 hx))
  · intro x hx
    have hxk := k2 hx
    simp only [Finset.mem_union] at hxk ⊢
    rcases hxk with (hobs | hbb) | hb
    · exact Or.inr (h3 (Finset.mem_union_left _ hobs))
    · have := h2 hbb
      simpa only [Finset.mem_union] using this
    · exact Or.inr (h3 (Finset.mem_union_right _ hb))
  · intro x hx
    exact h3 (Finset.mem_union_right _ (k3 hx))
  · intro x hx
    have hxh := h4 hx
    simp only [Finset.mem_union] at hxh ⊢
    rcases hxh with (hobs | hb) | hbb
    · exact Or.inr (k1 (Finset.mem_union_left _ hobs))
    · have := k4 hb
      simpa only [Finset.mem_union] using this
    · exact Or.inr (k1 (Finset.mem_union_right _ hbb))

/-- `G ⟶_B H` implies that `G` and `H` have identical vertical spans
`𝒪bs(G) ∪ ℛeq_B(G) ∪ ℛeq_{B̄}(G) = 𝒪bs(H) ∪ ℛeq_B(H) ∪ ℛeq_{B̄}(H)`. -/
theorem verticalSpan_eq_of_depB {φ : Formula α} {G H : Atom φ} (hGH : DepB G H) :
    G.obs ∪ G.req .B ∪ G.req .BBar = H.obs ∪ H.req .B ∪ H.req .BBar := by
  rcases hGH with ⟨h1, h2, h3, h4⟩
  ext x
  simp only [Finset.mem_union]
  constructor
  · rintro ((hobs | hb) | hbb)
    · exact Or.inr (h1 (Finset.mem_union_left _ hobs))
    · have := h4 hb
      simpa only [Finset.mem_union] using this
    · exact Or.inr (h1 (Finset.mem_union_right _ hbb))
  · rintro ((hobs | hb) | hbb)
    · exact Or.inl (Or.inr (h3 (Finset.mem_union_left _ hobs)))
    · exact Or.inl (Or.inr (h3 (Finset.mem_union_right _ hb)))
    · have := h2 hbb
      simp only [Finset.mem_union] at this
      tauto

/-- **Lemma `lemma:entanglement`** (Section 3.1):
If `F ⟶_A H` and `G ⟶_B H` hold for atoms `F, G, H`, then `F ⟶_A G` holds as well. -/
theorem entanglement {φ : Formula α} {F G H : Atom φ}
    (hFH : DepA F H) (hGH : DepB G H) : DepA F G :=
  hFH.trans (verticalSpan_eq_of_depB hGH).symm

end Atom

namespace IntervalStructure

/-- The `φ`-type `𝒯ype_𝒮(I)` of an interval `I` in an interval structure `𝒮` (Section 2.2). -/
noncomputable def typeOf {N : ℕ∞} (φ : Formula α) (S : IntervalStructure α N)
    (I : Interval N) : Atom φ := by
  classical
  exact
    { formulas := (eclosure φ).filter fun ψ => S.Sat I ψ
      subset_eclosure := Finset.filter_subset _ _
      nonempty := by
        have hmem : φ.normNeg ∈ eclosure φ := closure_subset_eclosure φ (normNeg_mem_closure φ)
        by_cases hsat : S.Sat I φ.normNeg
        · exact ⟨φ.normNeg, Finset.mem_filter.mpr ⟨hmem, hsat⟩⟩
        · refine ⟨φ.normNeg.dualNeg, Finset.mem_filter.mpr ⟨dualNeg_mem_eclosure hmem, ?_⟩⟩
          exact (S.sat_dualNeg_iff I φ.normNeg).mpr hsat
      neg_complete := fun ψ hψ => by
        simp only [Finset.mem_filter, hψ, dualNeg_mem_eclosure hψ, true_and,
          S.sat_dualNeg_iff I ψ, not_not]
      or_consistent := fun ψ₁ ψ₂ hor => by
        have hcl := mem_closure_of_or_mem_eclosure hor
        have ⟨h₁, h₂⟩ := mem_closure_of_or_mem_closure hcl
        have h₁e := closure_subset_eclosure φ h₁
        have h₂e := closure_subset_eclosure φ h₂
        simp only [Finset.mem_filter, hor, h₁e, h₂e, true_and, sat_or] }

theorem mem_typeOf {N : ℕ∞} {φ : Formula α} {S : IntervalStructure α N} {I : Interval N}
    {ψ : Formula α} : ψ ∈ (S.typeOf φ I).formulas ↔ ψ ∈ eclosure φ ∧ S.Sat I ψ := by
  classical
  simp [typeOf]

theorem mem_obs_typeOf {N : ℕ∞} {φ : Formula α} {S : IntervalStructure α N} {I : Interval N}
    {ψ : Formula α} : ψ ∈ (S.typeOf φ I).obs ↔ ψ ∈ closure φ ∧ S.Sat I ψ := by
  simp only [Atom.mem_obs, mem_typeOf]
  exact ⟨fun ⟨hcl, _, hsat⟩ => ⟨hcl, hsat⟩,
    fun ⟨hcl, hsat⟩ => ⟨hcl, closure_subset_eclosure φ hcl, hsat⟩⟩

theorem mem_req_typeOf {N : ℕ∞} {φ : Formula α} {S : IntervalStructure α N} {I : Interval N}
    {R : Rel} {ψ : Formula α} :
    ψ ∈ (S.typeOf φ I).req R ↔ ψ ∈ closure φ ∧ S.Sat I (.diamond R ψ) := by
  simp only [Atom.mem_req, mem_typeOf]
  exact ⟨fun ⟨hcl, _, hsat⟩ => ⟨hcl, hsat⟩,
    fun ⟨hcl, hsat⟩ => ⟨hcl, diamond_mem_eclosure R hcl, hsat⟩⟩

/-- View-to-type dependency for `A`: `I A J → 𝒯ype_𝒮(I) ⟶_A 𝒯ype_𝒮(J)` (Section 2.2). -/
theorem view_to_type_A {N : ℕ∞} (φ : Formula α) (S : IntervalStructure α N)
    {I J : Interval N} (hIJ : Interval.RelA I J) :
    Atom.DepA (S.typeOf φ I) (S.typeOf φ J) := by
  ext ψ
  simp only [Finset.mem_union, mem_req_typeOf, mem_obs_typeOf, sat_diamond, Interval.rel_A,
    Interval.rel_B, Interval.rel_BBar, Interval.relA_iff, Interval.relB_iff, Interval.relBBar_iff]
  constructor
  · rintro ⟨hcl, K, hIK, hK⟩
    have hJL : J.left = K.left := hIJ.symm.trans hIK
    rcases lt_trichotomy K.right J.right with hlt | heq | hgt
    · exact Or.inl (Or.inr ⟨hcl, K, ⟨hJL, hlt⟩, hK⟩)
    · have hKJ : K = J := Interval.ext hJL.symm heq
      exact Or.inl (Or.inl ⟨hcl, hKJ ▸ hK⟩)
    · exact Or.inr ⟨hcl, K, ⟨hJL, hgt⟩, hK⟩
  · rintro ((⟨hcl, hJ⟩ | ⟨hcl, K, ⟨hJL, _⟩, hK⟩) | ⟨hcl, K, ⟨hJL, _⟩, hK⟩)
    · exact ⟨hcl, J, hIJ, hJ⟩
    · exact ⟨hcl, K, hIJ.trans hJL, hK⟩
    · exact ⟨hcl, K, hIJ.trans hJL, hK⟩

/-- View-to-type dependency for `B`: `I B J → 𝒯ype_𝒮(I) ⟶_B 𝒯ype_𝒮(J)` (Section 2.2). -/
theorem view_to_type_B {N : ℕ∞} (φ : Formula α) (S : IntervalStructure α N)
    {I J : Interval N} (hIJ : Interval.RelB I J) :
    Atom.DepB (S.typeOf φ I) (S.typeOf φ J) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ψ hψ
    simp only [Finset.mem_union, mem_obs_typeOf, mem_req_typeOf, sat_diamond, Interval.rel_BBar,
      Interval.relBBar_iff] at hψ ⊢
    rcases hψ with ⟨hcl, hI⟩ | ⟨hcl, K, ⟨hIL, hIR⟩, hK⟩
    · exact ⟨hcl, I, ⟨hIJ.1.symm, hIJ.2⟩, hI⟩
    · exact ⟨hcl, K, ⟨hIJ.1.symm.trans hIL, lt_trans hIJ.2 hIR⟩, hK⟩
  · intro ψ hψ
    simp only [Finset.mem_union, mem_obs_typeOf, mem_req_typeOf, sat_diamond, Interval.rel_B,
      Interval.rel_BBar, Interval.relB_iff, Interval.relBBar_iff] at hψ ⊢
    rcases hψ with ⟨hcl, K, ⟨hJL, hJR⟩, hK⟩
    have hIL : I.left = K.left := hIJ.1.trans hJL
    rcases lt_trichotomy K.right I.right with hlt | heq | hgt
    · exact Or.inr ⟨hcl, K, ⟨hIL, hlt⟩, hK⟩
    · have hKI : K = I := Interval.ext hIL.symm heq
      exact Or.inl (Or.inl ⟨hcl, hKI ▸ hK⟩)
    · exact Or.inl (Or.inr ⟨hcl, K, ⟨hIL, hgt⟩, hK⟩)
  · intro ψ hψ
    simp only [Finset.mem_union, mem_obs_typeOf, mem_req_typeOf, sat_diamond, Interval.rel_B,
      Interval.relB_iff] at hψ ⊢
    rcases hψ with ⟨hcl, hJ⟩ | ⟨hcl, K, ⟨hJL, hJR⟩, hK⟩
    · exact ⟨hcl, J, hIJ, hJ⟩
    · exact ⟨hcl, K, ⟨hIJ.1.trans hJL, lt_trans hJR hIJ.2⟩, hK⟩
  · intro ψ hψ
    simp only [Finset.mem_union, mem_obs_typeOf, mem_req_typeOf, sat_diamond, Interval.rel_B,
      Interval.rel_BBar, Interval.relB_iff, Interval.relBBar_iff] at hψ ⊢
    rcases hψ with ⟨hcl, K, ⟨hIL, hIR⟩, hK⟩
    have hJL : J.left = K.left := hIJ.1.symm.trans hIL
    rcases lt_trichotomy K.right J.right with hlt | heq | hgt
    · exact Or.inl (Or.inr ⟨hcl, K, ⟨hJL, hlt⟩, hK⟩)
    · have hKJ : K = J := Interval.ext hJL.symm heq
      exact Or.inl (Or.inl ⟨hcl, hKJ ▸ hK⟩)
    · exact Or.inr ⟨hcl, K, ⟨hJL, hgt⟩, hK⟩

end IntervalStructure

/-- **Definition `def:compassstructure`** (Section 2.3):
A consistent and fulfilling `φ`-compass structure `𝒢 = (ℙ_N, ℒ)` of length `N ≤ ω`. -/
@[ext]
structure CompassStructure (φ : Formula α) (N : ℕ∞) where
  /-- Atom labeling `ℒ : ℙ_N → Atoms(φ)`. -/
  label : Interval N → Atom φ
  /-- `A`-consistency: `p A q → ℒ(p) ⟶_A ℒ(q)`. -/
  consistentA : ∀ p q : Interval N, Interval.RelA p q → Atom.DepA (label p) (label q)
  /-- `B`-consistency: `p B q → ℒ(p) ⟶_B ℒ(q)`. -/
  consistentB : ∀ p q : Interval N, Interval.RelB p q → Atom.DepB (label p) (label q)
  /-- Fulfillment: every `R`-request of `ℒ(p)` (`R ∈ {A, B, B̄}`) is observed at some
  `R`-successor `q`. -/
  fulfilling : ∀ (p : Interval N) (R : Rel) (ψ : Formula α),
    ψ ∈ (label p).req R → ∃ q : Interval N, Interval.Rel R p q ∧ ψ ∈ (label q).obs

namespace CompassStructure

/-- A compass structure `𝒢` features `ψ` if `ψ.normNeg ∈ ℒ(p)` for some `p ∈ ℙ_N`.
(For double-negation-free formulas `ψ`, `ψ.normNeg = ψ`.) -/
def Features {φ : Formula α} {N : ℕ∞} (G : CompassStructure φ N) (ψ : Formula α) : Prop :=
  ∃ p : Interval N, ψ.normNeg ∈ (G.label p).formulas

theorem features_iff {φ : Formula α} {N : ℕ∞} (G : CompassStructure φ N) (ψ : Formula α) :
    G.Features ψ ↔ ∃ p : Interval N, ψ.normNeg ∈ (G.label p).formulas := Iff.rfl

/-- The compass structure associated to an interval structure via `𝒯ype_𝒮`. -/
noncomputable def ofIntervalStructure {N : ℕ∞} (φ : Formula α)
    (S : IntervalStructure α N) : CompassStructure φ N where
  label := S.typeOf φ
  consistentA _ _ h := S.view_to_type_A φ h
  consistentB _ _ h := S.view_to_type_B φ h
  fulfilling p R ψ hψ := by
    obtain ⟨hcl, hsat⟩ := IntervalStructure.mem_req_typeOf.mp hψ
    obtain ⟨q, hpq, hq⟩ := (IntervalStructure.sat_diamond S p R ψ).mp hsat
    exact ⟨q, hpq, IntervalStructure.mem_obs_typeOf.mpr ⟨hcl, hq⟩⟩

/-- The interval structure induced by a compass structure via atomic propositions in `ℒ(p)`. -/
def toIntervalStructure {φ : Formula α} {N : ℕ∞} (G : CompassStructure φ N) :
    IntervalStructure α N where
  val p := { a : α | Formula.atom a ∈ (G.label p).formulas }

/-- Truth lemma for compass structures: for every `ψ ∈ 𝒞l(φ)` and `p ∈ ℙ_N`,
`𝒮_𝒢, p ⊨ ψ ↔ ψ ∈ ℒ(p)`. -/
theorem sat_toIntervalStructure_iff {φ : Formula α} {N : ℕ∞} (G : CompassStructure φ N) :
    ∀ ψ ∈ closure φ, ∀ p : Interval N,
      G.toIntervalStructure.Sat p ψ ↔ ψ ∈ (G.label p).formulas
  | .atom a, _, p => by
    simp [toIntervalStructure]
  | .neg χ, hcl, p => by
    have hndn := noDoubleNeg_of_mem_closure hcl
    have hχcl : χ ∈ closure φ := mem_closure_of_neg_mem_closure hcl
    have hχe : χ ∈ eclosure φ := closure_subset_eclosure φ hχcl
    have hneg_not_neg : χ.dualNeg = Formula.neg χ := by
      cases χ with
      | neg _ => exact False.elim (Formula.noDoubleNeg_neg_neg_false hndn)
      | atom _ | or _ _ | diamond _ _ => rfl
    rw [IntervalStructure.sat_neg, sat_toIntervalStructure_iff G χ hχcl p]
    have hnc := (G.label p).neg_complete χ hχe
    rw [hneg_not_neg] at hnc
    tauto
  | .or ψ₁ ψ₂, hcl, p => by
    have ⟨h₁, h₂⟩ := mem_closure_of_or_mem_closure hcl
    have hore : Formula.or ψ₁ ψ₂ ∈ eclosure φ := closure_subset_eclosure φ hcl
    rw [IntervalStructure.sat_or, sat_toIntervalStructure_iff G ψ₁ h₁ p,
      sat_toIntervalStructure_iff G ψ₂ h₂ p, (G.label p).or_consistent ψ₁ ψ₂ hore]
  | .diamond R χ, hcl, p => by
    have hχcl : χ ∈ closure φ := mem_closure_of_diamond_mem_closure hcl
    rw [IntervalStructure.sat_diamond]
    constructor
    · rintro ⟨q, hpq, hq⟩
      have hqmem : χ ∈ (G.label q).obs :=
        Atom.mem_obs.mpr ⟨hχcl, (sat_toIntervalStructure_iff G χ hχcl q).mp hq⟩
      have hreq : χ ∈ (G.label p).req R := by
        cases R with
        | A =>
          have hA := G.consistentA p q hpq
          rw [Atom.DepA] at hA
          rw [hA]
          exact Finset.mem_union_left _ (Finset.mem_union_left _ hqmem)
        | B =>
          have hB := G.consistentB p q hpq
          exact hB.2.2.1 (Finset.mem_union_left _ hqmem)
        | BBar =>
          have hB := G.consistentB q p ((Interval.relBBar_iff_relB_symm p q).mp hpq)
          exact hB.1 (Finset.mem_union_left _ hqmem)
      exact (Atom.mem_req.mp hreq).2
    · intro hmem
      have hreq : χ ∈ (G.label p).req R := Atom.mem_req.mpr ⟨hχcl, hmem⟩
      obtain ⟨q, hpq, hqobs⟩ := G.fulfilling p R χ hreq
      exact ⟨q, hpq, (sat_toIntervalStructure_iff G χ hχcl q).mpr (Atom.mem_obs.mp hqobs).2⟩

/-- Length-preserving correspondence between interval structures and compass structures. -/
theorem exists_compassStructure_iff_exists_intervalStructure (φ : Formula α) (N : ℕ∞) :
    (∃ S : IntervalStructure α N, S.Satisfies φ) ↔
    (∃ G : CompassStructure φ N, G.Features φ) := by
  constructor
  · rintro ⟨S, hS⟩
    obtain ⟨I, hI⟩ := (S.satisfies_iff φ).mp hS
    refine ⟨ofIntervalStructure φ S, I, ?_⟩
    exact IntervalStructure.mem_typeOf.mpr
      ⟨closure_subset_eclosure φ (normNeg_mem_closure φ), (S.sat_normNeg_iff I φ).mpr hI⟩
  · rintro ⟨G, p, hp⟩
    refine ⟨G.toIntervalStructure, (G.toIntervalStructure.satisfies_iff φ).mpr ⟨p, ?_⟩⟩
    exact (G.toIntervalStructure.sat_normNeg_iff p φ).mp
      ((G.sat_toIntervalStructure_iff φ.normNeg (normNeg_mem_closure φ) p).mpr hp)

/-- **Proposition `prop:compassstructure`** (Section 2.3):
An `ABB`-formula `φ` is satisfied by some interval structure if and only if it is featured by
some `φ`-compass structure. -/
theorem compassStructure_iff_satisfiable (φ : Formula α) :
    Satisfiable φ ↔ ∃ (N : ℕ∞) (G : CompassStructure φ N), G.Features φ :=
  (satisfiable_iff φ).trans
    (exists_congr fun N => exists_compassStructure_iff_exists_intervalStructure φ N)

/-- Finite specialization of Proposition `prop:compassstructure`. -/
theorem compassStructure_iff_satisfiableFinite (φ : Formula α) :
    SatisfiableFinite φ ↔ ∃ (N : ℕ) (G : CompassStructure φ (N : ℕ∞)), G.Features φ :=
  (satisfiableFinite_iff φ).trans
    (exists_congr fun N => exists_compassStructure_iff_exists_intervalStructure φ (N : ℕ∞))

/-- Infinite specialization of Proposition `prop:compassstructure`. -/
theorem compassStructure_iff_satisfiableInfinite (φ : Formula α) :
    SatisfiableInfinite φ ↔ ∃ G : CompassStructure φ (⊤ : ℕ∞), G.Features φ :=
  (satisfiableInfinite_iff φ).trans
    (exists_compassStructure_iff_exists_intervalStructure φ (⊤ : ℕ∞))

/-- The shading `𝒮hading_𝒢(y) = {ℒ(x, y) | 0 ≤ x < y}` of row `y` (with `y < N`) of a compass
structure `𝒢` (Section 3). -/
def shading {φ : Formula α} {N : ℕ∞} (G : CompassStructure φ N) (y : ℕ)
    (hy : (y : ℕ∞) < N) : Finset (Atom φ) :=
  (Finset.range y).attach.image fun x =>
    G.label ⟨x.1, y, Finset.mem_range.mp x.2, hy⟩

theorem mem_shading_iff {φ : Formula α} {N : ℕ∞} (G : CompassStructure φ N) {y : ℕ}
    (hy : (y : ℕ∞) < N) {F : Atom φ} :
    F ∈ G.shading y hy ↔ ∃ (x : ℕ) (hxy : x < y), G.label ⟨x, y, hxy, hy⟩ = F := by
  simp only [shading, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_range]

theorem shading_nonempty {φ : Formula α} {N : ℕ∞} (G : CompassStructure φ N) {y : ℕ}
    (hy0 : 0 < y) (hy : (y : ℕ∞) < N) : (G.shading y hy).Nonempty :=
  ⟨G.label ⟨0, y, hy0, hy⟩, (mem_shading_iff G hy).mpr ⟨0, hy0, rfl⟩⟩

theorem reqA_eq_of_mem_shading {φ : Formula α} {N : ℕ∞} (G : CompassStructure φ N) {y : ℕ}
    (hy : (y : ℕ∞) < N) (hy1 : ((y + 1 : ℕ) : ℕ∞) < N) {F F' : Atom φ}
    (hF : F ∈ G.shading y hy) (hF' : F' ∈ G.shading y hy) :
    F.req .A = F'.req .A := by
  obtain ⟨x, hxy, rfl⟩ := (mem_shading_iff G hy).mp hF
  obtain ⟨x', hx'y, rfl⟩ := (mem_shading_iff G hy).mp hF'
  let q : Interval N := ⟨y, y + 1, Nat.lt_succ_self y, hy1⟩
  have h1 := G.consistentA ⟨x, y, hxy, hy⟩ q rfl
  have h2 := G.consistentA ⟨x', y, hx'y, hy⟩ q rfl
  exact h1.trans h2.symm

/-- Every unit interval `(y, y + 1)` has no `B`-requests in a fulfilling compass structure. -/
theorem reqB_eq_empty_of_succ {φ : Formula α} {N : ℕ∞} (G : CompassStructure φ N)
    {y : ℕ} (hy : ((y + 1 : ℕ) : ℕ∞) < N) :
    (G.label ⟨y, y + 1, Nat.lt_succ_self y, hy⟩).req .B = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro ψ hψ
  obtain ⟨q, ⟨hL, hR⟩, _⟩ := G.fulfilling ⟨y, y + 1, Nat.lt_succ_self y, hy⟩ .B ψ hψ
  have hqlt := q.lt
  simp only at hL hR
  omega

/-- Every top-row point `(x, N - 1)` in a finite compass structure has no `A`- or `B̄`-requests. -/
theorem reqA_eq_empty_of_top {φ : Formula α} {N : ℕ} (G : CompassStructure φ (N : ℕ∞))
    {x : ℕ} (hx : x < N - 1) (hN : 0 < N) :
    (G.label ⟨x, N - 1, hx, WithTop.coe_lt_coe.mpr (by omega)⟩).req .A = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro ψ hψ
  obtain ⟨q, hA, _⟩ := G.fulfilling ⟨x, N - 1, hx, WithTop.coe_lt_coe.mpr (by omega)⟩ .A ψ hψ
  have hqlt := q.lt
  have hqrt : q.right < N := WithTop.coe_lt_coe.mp q.right_lt
  simp only [Interval.rel_A, Interval.relA_iff] at hA
  omega

theorem reqBBar_eq_empty_of_top {φ : Formula α} {N : ℕ} (G : CompassStructure φ (N : ℕ∞))
    {x : ℕ} (hx : x < N - 1) (hN : 0 < N) :
    (G.label ⟨x, N - 1, hx, WithTop.coe_lt_coe.mpr (by omega)⟩).req .BBar = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro ψ hψ
  obtain ⟨q, ⟨_, hR⟩, _⟩ :=
    G.fulfilling ⟨x, N - 1, hx, WithTop.coe_lt_coe.mpr (by omega)⟩ .BBar ψ hψ
  have hqrt : q.right < N := WithTop.coe_lt_coe.mp q.right_lt
  simp only at hR
  omega

end CompassStructure

end Papers.arxiv_0912_3429
