module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liu Weihua, Wu Junde, "On supremum of
   bounded quantum observable", arXiv:0904.3954 (v1), https://arxiv.org/abs/0904.3954, DOI:
   https://doi.org/10.1063/1.3204082. Original paper copyright (c) 2009 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_0904_3954.SupremumSpectralMeasure

/-!
# Existence and Spectral Representation of the Logic Supremum (Theorems 3.1 and 3.2)

This module formalizes the main theorems of Section 3 of Liu Weihua and Wu Junde, "On supremum of
bounded quantum observable" (`arXiv:0904.3954v1`):
- **Theorem 3.1**: If `A, B ∈ S(H)` satisfy `P^A(Δ₁) * P^B(Δ₂) = 0` for all disjoint Borel sets
  `Δ₁, Δ₂ ⊆ ℝ` avoiding `0`, then the supremum `A ∨ B` exists with respect to Gudder's logic
  order `≼` and is realized by `K = ∫_{-M}^M λ dE_λ` (`supObservable A B h`).
- **Theorem 3.2**: For `A, B ∈ S(H)`, the supremum `A ∨ B` exists with respect to `≼` iff
  `P^A(Δ₁) * P^B(Δ₂) = 0` for all disjoint Borel sets `Δ₁, Δ₂ ⊆ ℝ` avoiding `0`; moreover, in
  that case `A ∨ B = ∫_{-M}^M λ dE_λ` where `E_λ = E(-∞, λ]` and `M = max ‖A‖ ‖B‖`.
- Concrete non-vacuity checks on `EuclideanSpace ℂ (Fin 2)` witnessing both existence (for
  non-comparable observables with disjoint off-zero spectral supports) and non-existence (for
  scalar multiples `I` and `2I` with overlapping non-orthogonal spectral projections).

## Main declarations

- Logic supremum predicate: `IsLogicSup`, `isLogicSup_iff`, `IsLogicSup.unique`.
- Theorem 3.1: `isLogicSup_supObservable`, `exists_isLogicSup_of_spectralDisjointOffZero`.
- Theorem 3.2: `exists_isLogicSup_iff`, `eq_integral_truncIdSymbol_supPVM_of_isLogicSup`,
  `logicSup_iff_and_representation`.
- Concrete 2-dimensional quantum observable examples: `exists_nontrivial_logicSup_fin2`,
  `not_exists_logicSup_one_two_fin2`.

## Source correspondence

Corresponds to Section 3 of `main.tex` (lines 260–319):
- Theorem 3.1 (lines 262–285): `isLogicSup_supObservable`,
  `exists_isLogicSup_of_spectralDisjointOffZero`.
- Theorem 3.2 (lines 292–300): `exists_isLogicSup_iff`,
  `eq_integral_truncIdSymbol_supPVM_of_isLogicSup`, `logicSup_iff_and_representation`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace Papers.arxiv_0904_3954

section HilbertSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Least upper bound predicate for Gudder's logic order -/

/-- `IsLogicSup A B K` states that `K ∈ S(H)` is the supremum `A ∨ B` of `A, B ∈ S(H)` with
respect to Gudder's logic order `logicLE`. -/
def IsLogicSup (A B K : selfAdjoint (H →L[ℂ] H)) : Prop :=
  logicLE A K ∧ logicLE B K ∧
    ∀ K' : selfAdjoint (H →L[ℂ] H), logicLE A K' → logicLE B K' → logicLE K K'

/-- Definitional characterization of `IsLogicSup`. -/
@[simp]
theorem isLogicSup_iff (A B K : selfAdjoint (H →L[ℂ] H)) :
    IsLogicSup A B K ↔
      logicLE A K ∧ logicLE B K ∧
        ∀ K' : selfAdjoint (H →L[ℂ] H), logicLE A K' → logicLE B K' → logicLE K K' := Iff.rfl

/-- Uniqueness of the supremum with respect to `logicLE`. -/
theorem IsLogicSup.unique {A B K₁ K₂ : selfAdjoint (H →L[ℂ] H)}
    (h₁ : IsLogicSup A B K₁) (h₂ : IsLogicSup A B K₂) : K₁ = K₂ :=
  logicLE_antisymm (h₁.2.2 K₂ h₂.1 h₂.2.1) (h₂.2.2 K₁ h₁.1 h₁.2.1)

/-! ### Theorem 3.1: Existence and realization of the logic supremum -/

/-- The bounded self-adjoint observable `supObservable A B h = ∫_{-M}^M λ dE_λ` is the supremum
of `A` and `B` with respect to Gudder's logic order `logicLE`. -/
theorem isLogicSup_supObservable (A B : selfAdjoint (H →L[ℂ] H))
    (h : SpectralDisjointOffZero A B) :
    IsLogicSup A B (supObservable A B h) := by
  set K := supObservable A B h
  have hAK : logicLE A K := by
    rw [logicLE_iff_forall_realSpectralPVM_proj_le]
    intro Δ hΔ h0
    rw [realSpectralPVM_supObservable A B h, supPVM_proj, supProj_of_notMem_zero A B hΔ h0]
    exact left_le_projSup
      (((A : H →L[ℂ] H).realSpectralPVM A.prop).isStarProjection_proj Δ hΔ)
      (((B : H →L[ℂ] H).realSpectralPVM B.prop).proj Δ hΔ)
  have hBK : logicLE B K := by
    rw [logicLE_iff_forall_realSpectralPVM_proj_le]
    intro Δ hΔ h0
    rw [realSpectralPVM_supObservable A B h, supPVM_proj, supProj_of_notMem_zero A B hΔ h0]
    exact right_le_projSup
      (((A : H →L[ℂ] H).realSpectralPVM A.prop).proj Δ hΔ)
      (((B : H →L[ℂ] H).realSpectralPVM B.prop).isStarProjection_proj Δ hΔ)
  refine ⟨hAK, hBK, fun K' hAK' hBK' ↦ ?_⟩
  rw [logicLE_iff_forall_realSpectralPVM_proj_le] at hAK' hBK' ⊢
  intro Δ hΔ h0
  rw [realSpectralPVM_supObservable A B h, supPVM_proj, supProj_of_notMem_zero A B hΔ h0]
  exact projSup_le
    (((A : H →L[ℂ] H).realSpectralPVM A.prop).isStarProjection_proj Δ hΔ)
    (((B : H →L[ℂ] H).realSpectralPVM B.prop).isStarProjection_proj Δ hΔ)
    (((K' : H →L[ℂ] H).realSpectralPVM K'.prop).isStarProjection_proj Δ hΔ)
    (hAK' Δ hΔ h0) (hBK' Δ hΔ h0)

/-- If `A, B ∈ S(H)` satisfy `P^A(Δ₁) * P^B(Δ₂) = 0` for all disjoint Borel sets `Δ₁, Δ₂ ⊆ ℝ`
avoiding `0`, then the supremum `A ∨ B` of `A` and `B` exists with respect to `logicLE`. -/
theorem exists_isLogicSup_of_spectralDisjointOffZero (A B : selfAdjoint (H →L[ℂ] H))
    (h : ∀ (Δ₁ Δ₂ : Set ℝ) (hΔ₁ : MeasurableSet Δ₁) (hΔ₂ : MeasurableSet Δ₂),
      Disjoint Δ₁ Δ₂ → 0 ∉ Δ₁ → 0 ∉ Δ₂ →
        ((A : H →L[ℂ] H).realSpectralPVM A.prop).proj Δ₁ hΔ₁ *
          ((B : H →L[ℂ] H).realSpectralPVM B.prop).proj Δ₂ hΔ₂ = 0) :
    ∃ K : selfAdjoint (H →L[ℂ] H),
      logicLE A K ∧ logicLE B K ∧
        ∀ K' : selfAdjoint (H →L[ℂ] H), logicLE A K' → logicLE B K' → logicLE K K' :=
  ⟨supObservable A B h, isLogicSup_supObservable A B h⟩

/-! ### Theorem 3.2: Necessary and sufficient condition and spectral representation -/

/-- Necessary and sufficient condition for the existence of the supremum `A ∨ B` in
`(S(H), ≼)`: `A ∨ B` exists iff `P^A(Δ₁) * P^B(Δ₂) = 0` for every pair of disjoint Borel sets
`Δ₁, Δ₂ ⊆ ℝ` neither of which contains `0`. -/
theorem exists_isLogicSup_iff (A B : selfAdjoint (H →L[ℂ] H)) :
    (∃ K : selfAdjoint (H →L[ℂ] H),
      logicLE A K ∧ logicLE B K ∧
        ∀ K' : selfAdjoint (H →L[ℂ] H), logicLE A K' → logicLE B K' → logicLE K K') ↔
    ∀ (Δ₁ Δ₂ : Set ℝ) (hΔ₁ : MeasurableSet Δ₁) (hΔ₂ : MeasurableSet Δ₂),
      Disjoint Δ₁ Δ₂ → 0 ∉ Δ₁ → 0 ∉ Δ₂ →
        ((A : H →L[ℂ] H).realSpectralPVM A.prop).proj Δ₁ hΔ₁ *
          ((B : H →L[ℂ] H).realSpectralPVM B.prop).proj Δ₂ hΔ₂ = 0 := by
  constructor
  · rintro ⟨K, hAK, hBK, _⟩ Δ₁ Δ₂ hΔ₁ hΔ₂ hdisj h01 h02
    obtain ⟨h1, h2, h3⟩ :=
      realSpectralPVM_proj_mul_eq_zero_of_logicLE hAK hBK hΔ₁ hΔ₂ hdisj h01 h02
    exact h1.trans (h2.trans h3)
  · exact exists_isLogicSup_of_spectralDisjointOffZero A B

/-- Whenever `K` is the supremum of `A` and `B` with respect to `logicLE`, `K` admits the
spectral integral representation `K = ∫_{-M}^M λ dE_λ` with `M = max ‖A‖ ‖B‖` and resolution of
the identity `E_λ = E(-∞, λ]`. -/
theorem eq_integral_truncIdSymbol_supPVM_of_isLogicSup {A B K : selfAdjoint (H →L[ℂ] H)}
    (hK : logicLE A K ∧ logicLE B K ∧
      ∀ K' : selfAdjoint (H →L[ℂ] H), logicLE A K' → logicLE B K' → logicLE K K') :
    ∃ h : SpectralDisjointOffZero A B,
      (K : H →L[ℂ] H) =
        (supPVM h).integral
          (truncIdSymbol (max ‖(A : H →L[ℂ] H)‖ ‖(B : H →L[ℂ] H)‖)) ∧
      ∀ t : ℝ, (supPVM h).proj (Iic t) measurableSet_Iic =
        supProj A B (Iic t) measurableSet_Iic := by
  have h : SpectralDisjointOffZero A B :=
    (exists_isLogicSup_iff A B).mp ⟨K, hK⟩
  have huniq : K = supObservable A B h :=
    IsLogicSup.unique hK (isLogicSup_supObservable A B h)
  refine ⟨h, ?_, fun _ ↦ rfl⟩
  rw [huniq, supObservable_coe_eq]

/-- Combined existence and spectral representation theorem: `A ∨ B` exists with respect to
`logicLE` iff `SpectralDisjointOffZero A B` holds, and in that case the unique supremum equals
`∫_{-M}^M λ dE_λ` for `M = max ‖A‖ ‖B‖`. -/
theorem logicSup_iff_and_representation (A B : selfAdjoint (H →L[ℂ] H)) :
    (∃ K : selfAdjoint (H →L[ℂ] H), IsLogicSup A B K) ↔
      ∃ h : SpectralDisjointOffZero A B,
        ∃ K : selfAdjoint (H →L[ℂ] H),
          IsLogicSup A B K ∧
          (K : H →L[ℂ] H) =
            (supPVM h).integral
              (truncIdSymbol (max ‖(A : H →L[ℂ] H)‖ ‖(B : H →L[ℂ] H)‖)) := by
  constructor
  · intro hex
    have h : SpectralDisjointOffZero A B := (exists_isLogicSup_iff A B).mp hex
    exact ⟨h, supObservable A B h, isLogicSup_supObservable A B h, rfl⟩
  · rintro ⟨_, K, hK, _⟩
    exact ⟨K, hK⟩

end HilbertSpace

/-! ### Concrete 2-dimensional quantum observable sanity checks -/

section ConcreteExamples

private def p0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (Submodule.span ℂ
    ({EuclideanSpace.single 0 (1 : ℂ)} : Set (EuclideanSpace ℂ (Fin 2)))).starProjection

private def p1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (Submodule.span ℂ
    ({EuclideanSpace.single 1 (1 : ℂ)} : Set (EuclideanSpace ℂ (Fin 2)))).starProjection

private lemma p0_apply_single0 :
    p0 (EuclideanSpace.single 0 (1 : ℂ)) = EuclideanSpace.single 0 (1 : ℂ) :=
  Submodule.starProjection_eq_self_iff.mpr (Submodule.subset_span (Set.mem_singleton _))

private lemma p1_apply_single1 :
    p1 (EuclideanSpace.single 1 (1 : ℂ)) = EuclideanSpace.single 1 (1 : ℂ) :=
  Submodule.starProjection_eq_self_iff.mpr (Submodule.subset_span (Set.mem_singleton _))

private lemma p0_apply_single1 :
    p0 (EuclideanSpace.single 1 (1 : ℂ)) = 0 := by
  let U : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) :=
    Submodule.span ℂ ({EuclideanSpace.single 0 (1 : ℂ)} : Set (EuclideanSpace ℂ (Fin 2)))
  change U.starProjection (EuclideanSpace.single 1 (1 : ℂ)) = 0
  have horth : EuclideanSpace.single (1 : Fin 2) (1 : ℂ) ∈ Uᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    simp [EuclideanSpace.inner_single_left]
  have hv : ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℂ),
      U.starProjection (EuclideanSpace.single 1 (1 : ℂ))⟫_ℂ = 0 := by
    rw [← inner_conj_symm,
      horth _ (Submodule.starProjection_apply_mem U (EuclideanSpace.single 1 (1 : ℂ))), map_zero]
  have h0 : ⟪U.starProjection (EuclideanSpace.single 1 (1 : ℂ)),
      U.starProjection (EuclideanSpace.single 1 (1 : ℂ))⟫_ℂ = 0 := by
    calc
      ⟪U.starProjection (EuclideanSpace.single 1 (1 : ℂ)),
          U.starProjection (EuclideanSpace.single 1 (1 : ℂ))⟫_ℂ =
          ⟪U.starProjection (EuclideanSpace.single 1 (1 : ℂ)) - EuclideanSpace.single 1 1,
            U.starProjection (EuclideanSpace.single 1 (1 : ℂ))⟫_ℂ +
          ⟪EuclideanSpace.single 1 1, U.starProjection (EuclideanSpace.single 1 (1 : ℂ))⟫_ℂ := by
        rw [inner_sub_left, sub_add_cancel]
      _ = -⟪EuclideanSpace.single 1 1 - U.starProjection (EuclideanSpace.single 1 (1 : ℂ)),
            U.starProjection (EuclideanSpace.single 1 (1 : ℂ))⟫_ℂ +
          ⟪EuclideanSpace.single 1 1, U.starProjection (EuclideanSpace.single 1 (1 : ℂ))⟫_ℂ := by
        rw [← neg_sub (EuclideanSpace.single 1 1), inner_neg_left]
      _ = 0 := by
        rw [Submodule.starProjection_inner_eq_zero _ _
          (Submodule.starProjection_apply_mem U _), hv, neg_zero, add_zero]
  exact inner_self_eq_zero.mp h0

private lemma p0_mul_p1 : p0 * p1 = 0 := by
  ext x
  simp only [mul_apply_eq_comp, zero_apply]
  have hmem : p1 x ∈ Submodule.span ℂ
      ({EuclideanSpace.single 1 (1 : ℂ)} : Set (EuclideanSpace ℂ (Fin 2))) :=
    Submodule.starProjection_apply_mem _ x
  rw [Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  rw [← hc, map_smul, p0_apply_single1, smul_zero]

private lemma p0_ne_zero : p0 ≠ 0 := by
  intro h0
  have h1 := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
    T (EuclideanSpace.single 0 (1 : ℂ))) h0
  rw [p0_apply_single0, zero_apply] at h1
  have h2 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h1
  simp at h2

private lemma p1_ne_zero : p1 ≠ 0 := by
  intro h0
  have h1 := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
    T (EuclideanSpace.single 1 (1 : ℂ))) h0
  rw [p1_apply_single1, zero_apply] at h1
  have h2 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) h1
  simp at h2

/-- Intended-domain non-vacuity check: on `EuclideanSpace ℂ (Fin 2)`, there exist nonzero,
non-comparable bounded self-adjoint observables `A` and `B` satisfying `SpectralDisjointOffZero`
and possessing a nonzero supremum `K` in `logicLE`. -/
theorem exists_nontrivial_logicSup_fin2 :
    ∃ A B K : selfAdjoint (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      ¬ logicLE A B ∧ ¬ logicLE B A ∧ SpectralDisjointOffZero A B ∧ IsLogicSup A B K ∧
        (K : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≠ 0 := by
  let A : selfAdjoint (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    ⟨p0, selfAdjoint.mem_iff.mpr (isStarProjection_iff'.mp isStarProjection_starProjection).2⟩
  let B : selfAdjoint (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    ⟨p1, selfAdjoint.mem_iff.mpr (isStarProjection_iff'.mp isStarProjection_starProjection).2⟩
  have hAB_mul : (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) *
      (B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) = 0 := p0_mul_p1
  have hA_idem : (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) *
      (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    (isStarProjection_iff'.mp isStarProjection_starProjection).1
  have hB_idem : (B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) *
      (B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      (B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    (isStarProjection_iff'.mp isStarProjection_starProjection).1
  have h_not_AB : ¬ logicLE A B := by
    rw [logicLE_iff_mul_eq, hAB_mul, hA_idem]
    exact p0_ne_zero.symm
  have h_not_BA : ¬ logicLE B A := by
    rw [logicLE_iff_mul_eq]
    have hBA_mul : (B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) *
        (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) = 0 := by
      have := congrArg star hAB_mul
      simpa [star_mul, A.prop.star_eq, B.prop.star_eq] using this
    rw [hBA_mul, hB_idem]
    exact p1_ne_zero.symm
  let K : selfAdjoint (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := A + B
  have hAK : logicLE A K := ⟨B, hAB_mul, rfl⟩
  have hBK : logicLE B K := ⟨A, by
    have := congrArg star hAB_mul
    simpa [star_mul, A.prop.star_eq, B.prop.star_eq] using this, add_comm B A⟩
  have hK_sup : IsLogicSup A B K := by
    refine ⟨hAK, hBK, fun K' hAK' hBK' ↦ ?_⟩
    rw [logicLE_iff_mul_sub_eq_zero] at hAK' hBK' ⊢
    change (p0 + p1) *
      ((K' : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) - (p0 + p1)) = 0
    have hA_sub : p0 *
        ((K' : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) - p0) = 0 := hAK'
    have hB_sub : p1 *
        ((K' : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) - p1) = 0 := hBK'
    have hBA : p1 * p0 = 0 := by
      have := congrArg star hAB_mul
      simpa [star_mul, A.prop.star_eq, B.prop.star_eq] using this
    calc
      (p0 + p1) *
          ((K' : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) - (p0 + p1)) =
          p0 * ((K' : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) - p0) -
            p0 * p1 +
            (p1 * ((K' : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) - p1) -
              p1 * p0) := by
        noncomm_ring
      _ = 0 := by rw [hA_sub, hB_sub, p0_mul_p1, hBA]; abel
  have hdisj : SpectralDisjointOffZero A B :=
    (exists_isLogicSup_iff A B).mp ⟨K, hK_sup⟩
  have hK_ne : (K : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      T (EuclideanSpace.single 0 (1 : ℂ))) h0
    change p0 (EuclideanSpace.single 0 (1 : ℂ)) +
      p1 (EuclideanSpace.single 0 (1 : ℂ)) = 0 at h1
    have hP10 : p1 (EuclideanSpace.single 0 (1 : ℂ)) = 0 := by
      have hmul := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
        T (EuclideanSpace.single 0 (1 : ℂ)))
        (by
          have := congrArg star hAB_mul
          simpa [star_mul, A.prop.star_eq, B.prop.star_eq] using this :
          p1 * p0 = 0)
      simpa [mul_apply_eq_comp, p0_apply_single0] using hmul
    rw [p0_apply_single0, hP10, add_zero] at h1
    have h2 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h1
    simp at h2
  exact ⟨A, B, K, h_not_AB, h_not_BA, hdisj, hK_sup, hK_ne⟩

/-- Negative benchmark check: on `EuclideanSpace ℂ (Fin 2)`, the scalar observables `I` and `2I`
have no supremum (indeed no common upper bound) with respect to `logicLE`. -/
theorem not_exists_logicSup_one_two_fin2 :
    let A : selfAdjoint (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := 1
    let B : selfAdjoint (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
      (2 : ℝ) • (1 : selfAdjoint (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
    ¬ ∃ K : selfAdjoint (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      IsLogicSup A B K := by
  intro A B
  rintro ⟨K, hAK, hBK, _⟩
  have h1 : (K : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) = 1 := by
    have h := (logicLE_iff_mul_eq A K).mp hAK
    have hA1 : (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) = 1 := rfl
    simpa [hA1] using h
  have h2 : (B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      (2 : ℝ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := rfl
  rw [logicLE_iff_mul_sub_eq_zero, h1, h2] at hBK
  have h0 := congrArg
    (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      T (EuclideanSpace.single 0 (1 : ℂ)) 0) hBK
  suffices (1 - 2 : ℂ) = 0 by norm_num at this
  simpa using h0

end ConcreteExamples

end Papers.arxiv_0904_3954
