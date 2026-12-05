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

public import Papers.arxiv_0904_3954.SpectralDecomposition

import Mathlib.Analysis.InnerProductSpace.Subspace
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.DominatedConvergence
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Integral

/-!
# Spectral Measure of the Logic Supremum (Lemma 2.3)

This module formalizes Lemma 2.3 and the spectral representation step of Theorem 3.1 from
Liu Weihua and Wu Junde, "On supremum of bounded quantum observable" (`arXiv:0904.3954v1`).
Given bounded self-adjoint observables `A, B ∈ S(H)` whose nonzero spectral projections are
mutually orthogonal (`P^A(Δ₁) * P^B(Δ₂) = 0` whenever `Δ₁ ∩ Δ₂ = ∅` and `0 ∉ Δ₁, Δ₂`),
it constructs the piecewise projection map `supProj A B`, proves finite and strong countable
additivity, packages it as a `TauCeti.ProjValMeasure ℝ H` (`supPVM A B h`), and proves that its
bounded spectral integral `K = ∫_{-M}^M λ dE_λ` (`supObservable A B h`) is self-adjoint with
spectral measure `P^K = supPVM A B h`.

## Main declarations

- Compatibility condition: `SpectralDisjointOffZero`, `spectralDisjointOffZero_def`,
  `SpectralDisjointOffZero.symm`.
- Piecewise projection construction: `supProj`, `supProj_def`, `supProj_of_notMem_zero`,
  `supProj_singleton_zero`, `supProj_singleton_zero_eq_one_sub`, `supProj_of_mem_zero`.
- Projection-valued measure properties (Lemma 2.3): `isStarProjection_supProj`, `supProj_empty`,
  `supProj_univ`, `supProj_mul_eq_zero_of_disjoint`, `supProj_union_of_disjoint`, `supProj_inter`,
  `hasSum_supProj_of_pairwise_disjoint`, `supPVM`, `supPVM_proj`.
- Generated observable and its spectral measure: `supObservable`, `supObservable_coe_eq`,
  `realSpectralPVM_supObservable`.

## Source correspondence

Corresponds to Lemma 2.3 and the first half of the proof of Theorem 3.1 in
`main.tex` (lines 159–275):
- Definition of `E(Δ)` and verification that `E` is a spectral measure (lines 159–257):
  `supProj`, `supProj_of_notMem_zero`, `supProj_singleton_zero`,
  `supProj_singleton_zero_eq_one_sub`, `supProj_of_mem_zero`, `isStarProjection_supProj`,
  `supProj_empty`, `supProj_univ`, `supProj_mul_eq_zero_of_disjoint`,
  `supProj_union_of_disjoint`, `hasSum_supProj_of_pairwise_disjoint`, `supPVM`.
- Generation of `K = ∫_{-M}^M λ dE_λ` with `P^K = E` (lines 269–275):
  `supObservable`, `realSpectralPVM_supObservable`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Function
open scoped InnerProductSpace ENNReal Topology

namespace Papers.arxiv_0904_3954

section HilbertSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Off-zero spectral orthogonality condition -/

/-- The spectral compatibility condition for two bounded self-adjoint observables `A, B ∈ S(H)`:
for any disjoint Borel sets `Δ₁, Δ₂ ⊆ ℝ` neither of which contains `0`, `P^A(Δ₁) * P^B(Δ₂) = 0`. -/
def SpectralDisjointOffZero (A B : selfAdjoint (H →L[ℂ] H)) : Prop :=
  ∀ (Δ₁ Δ₂ : Set ℝ) (hΔ₁ : MeasurableSet Δ₁) (hΔ₂ : MeasurableSet Δ₂),
    Disjoint Δ₁ Δ₂ → 0 ∉ Δ₁ → 0 ∉ Δ₂ →
      ((A : H →L[ℂ] H).realSpectralPVM A.prop).proj Δ₁ hΔ₁ *
        ((B : H →L[ℂ] H).realSpectralPVM B.prop).proj Δ₂ hΔ₂ = 0

/-- Definitional unfolding of `SpectralDisjointOffZero`. -/
theorem spectralDisjointOffZero_def (A B : selfAdjoint (H →L[ℂ] H)) :
    SpectralDisjointOffZero A B ↔
      ∀ (Δ₁ Δ₂ : Set ℝ) (hΔ₁ : MeasurableSet Δ₁) (hΔ₂ : MeasurableSet Δ₂),
        Disjoint Δ₁ Δ₂ → 0 ∉ Δ₁ → 0 ∉ Δ₂ →
          ((A : H →L[ℂ] H).realSpectralPVM A.prop).proj Δ₁ hΔ₁ *
            ((B : H →L[ℂ] H).realSpectralPVM B.prop).proj Δ₂ hΔ₂ = 0 := Iff.rfl

/-- Symmetry of `SpectralDisjointOffZero`. -/
theorem SpectralDisjointOffZero.symm {A B : selfAdjoint (H →L[ℂ] H)}
    (h : SpectralDisjointOffZero A B) : SpectralDisjointOffZero B A := by
  intro Δ₁ Δ₂ hΔ₁ hΔ₂ hdisj h01 h02
  have h1 := h Δ₂ Δ₁ hΔ₂ hΔ₁ hdisj.symm h02 h01
  have h2 := congrArg star h1
  have hA : star (((A : H →L[ℂ] H).realSpectralPVM A.prop).proj Δ₂ hΔ₂) =
      ((A : H →L[ℂ] H).realSpectralPVM A.prop).proj Δ₂ hΔ₂ :=
    (((A : H →L[ℂ] H).realSpectralPVM A.prop).isSelfAdjoint_proj _ _).star_eq
  have hB : star (((B : H →L[ℂ] H).realSpectralPVM B.prop).proj Δ₁ hΔ₁) =
      ((B : H →L[ℂ] H).realSpectralPVM B.prop).proj Δ₁ hΔ₁ :=
    (((B : H →L[ℂ] H).realSpectralPVM B.prop).isSelfAdjoint_proj _ _).star_eq
  simpa [star_mul, hA, hB] using h2

/-! ### Piecewise projection construction `E(Δ)` -/

omit [CompleteSpace H] in
private def zeroTermOp (Δ : Set ℝ) (P : H →L[ℂ] H) : H →L[ℂ] H :=
  @ite _ (0 ∈ Δ) (Classical.propDecidable _) P 0

omit [CompleteSpace H] in
private lemma zeroTermOp_of_mem {Δ : Set ℝ} (h0 : 0 ∈ Δ) (P : H →L[ℂ] H) :
    zeroTermOp Δ P = P := by
  simp [zeroTermOp, h0]

omit [CompleteSpace H] in
private lemma zeroTermOp_of_notMem {Δ : Set ℝ} (h0 : 0 ∉ Δ) (P : H →L[ℂ] H) :
    zeroTermOp Δ P = 0 := by
  simp [zeroTermOp, h0]

private theorem saOf' (A : selfAdjoint (H →L[ℂ] H)) : IsSelfAdjoint (A : H →L[ℂ] H) :=
  selfAdjoint.mem_iff.mp A.prop

private def pvmOf' (A : selfAdjoint (H →L[ℂ] H)) : TauCeti.ProjValMeasure ℝ H :=
  (A : H →L[ℂ] H).realSpectralPVM (saOf' A)

private lemma pvmOf'_eq (A : selfAdjoint (H →L[ℂ] H)) :
    pvmOf' A = (A : H →L[ℂ] H).realSpectralPVM A.prop := rfl

/-- The candidate projection-valued set function `E(Δ)` for the logic supremum of `A` and `B`:
`P^A(Δ) ∨ P^B(Δ)` when `0 ∉ Δ`, and `P^A(Δ \ {0}) ∨ P^B(Δ \ {0}) + N(A) ∧ N(B)` when `0 ∈ Δ`. -/
def supProj (A B : selfAdjoint (H →L[ℂ] H)) (Δ : Set ℝ) (hΔ : MeasurableSet Δ) : H →L[ℂ] H :=
  projSup
    (((A : H →L[ℂ] H).realSpectralPVM A.prop).proj (Δ \ {0})
      (hΔ.diff (measurableSet_singleton 0)))
    (((B : H →L[ℂ] H).realSpectralPVM B.prop).proj (Δ \ {0})
      (hΔ.diff (measurableSet_singleton 0))) +
    @ite _ (0 ∈ Δ) (Classical.propDecidable _)
      (projInf (nullProj (A : H →L[ℂ] H)) (nullProj (B : H →L[ℂ] H))) 0

/-- Definitional unfolding of `supProj`. -/
theorem supProj_def (A B : selfAdjoint (H →L[ℂ] H)) (Δ : Set ℝ) (hΔ : MeasurableSet Δ) :
    supProj A B Δ hΔ =
      projSup
        (((A : H →L[ℂ] H).realSpectralPVM A.prop).proj (Δ \ {0})
          (hΔ.diff (measurableSet_singleton 0)))
        (((B : H →L[ℂ] H).realSpectralPVM B.prop).proj (Δ \ {0})
          (hΔ.diff (measurableSet_singleton 0))) +
        @ite _ (0 ∈ Δ) (Classical.propDecidable _)
          (projInf (nullProj (A : H →L[ℂ] H)) (nullProj (B : H →L[ℂ] H))) 0 := rfl

/-- Proof irrelevance in the measurability argument of `supProj`. -/
theorem supProj_congr (A B : selfAdjoint (H →L[ℂ] H)) {Δ₁ Δ₂ : Set ℝ} (h : Δ₁ = Δ₂)
    (h₁ : MeasurableSet Δ₁) (h₂ : MeasurableSet Δ₂) :
    supProj A B Δ₁ h₁ = supProj A B Δ₂ h₂ := by
  subst h; rfl

/-- When `0 ∉ Δ`, `supProj A B Δ hΔ = P^A(Δ) ∨ P^B(Δ)`. -/
theorem supProj_of_notMem_zero (A B : selfAdjoint (H →L[ℂ] H)) {Δ : Set ℝ}
    (hΔ : MeasurableSet Δ) (h0 : 0 ∉ Δ) :
    supProj A B Δ hΔ =
      projSup
        (((A : H →L[ℂ] H).realSpectralPVM A.prop).proj Δ hΔ)
        (((B : H →L[ℂ] H).realSpectralPVM B.prop).proj Δ hΔ) := by
  have hsdiff : Δ \ {0} = Δ := by
    ext x
    simp only [Set.mem_sdiff, mem_singleton_iff]
    exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, by rintro rfl; exact h0 hx⟩⟩
  rw [supProj_def]
  have hite :
      @ite _ (0 ∈ Δ) (Classical.propDecidable _)
        (projInf (nullProj (A : H →L[ℂ] H)) (nullProj (B : H →L[ℂ] H))) 0 = 0 := by
    simp [h0]
  rw [hite, add_zero,
    TauCeti.ProjValMeasure.proj_congr _ hsdiff _ hΔ,
    TauCeti.ProjValMeasure.proj_congr _ hsdiff _ hΔ]

/-- At `{0}`, `supProj A B {0} _ = N(A) ∧ N(B)`. -/
theorem supProj_singleton_zero (A B : selfAdjoint (H →L[ℂ] H)) :
    supProj A B {0} (measurableSet_singleton 0) =
      projInf (nullProj (A : H →L[ℂ] H)) (nullProj (B : H →L[ℂ] H)) := by
  rw [supProj_def]
  have hsdiff : ({0} : Set ℝ) \ {0} = ∅ := Set.sdiff_self
  rw [TauCeti.ProjValMeasure.proj_congr _ hsdiff _ MeasurableSet.empty,
    TauCeti.ProjValMeasure.proj_congr _ hsdiff _ MeasurableSet.empty,
    TauCeti.ProjValMeasure.proj_empty, TauCeti.ProjValMeasure.proj_empty,
    projSup_zero_zero, zero_add]
  simp

/-- At `{0}`, `supProj A B {0} _ = 1 - (P_A ∨ P_B)`. -/
theorem supProj_singleton_zero_eq_one_sub (A B : selfAdjoint (H →L[ℂ] H)) :
    supProj A B {0} (measurableSet_singleton 0) =
      1 - projSup (rangeProj (A : H →L[ℂ] H)) (rangeProj (B : H →L[ℂ] H)) := by
  rw [supProj_singleton_zero, rangeProj_sup_rangeProj (saOf' A) (saOf' B), sub_sub_cancel]

/-- When `0 ∈ Δ`, `supProj A B Δ hΔ = P^A(Δ \ {0}) ∨ P^B(Δ \ {0}) + N(A) ∧ N(B)`. -/
theorem supProj_of_mem_zero (A B : selfAdjoint (H →L[ℂ] H)) {Δ : Set ℝ}
    (hΔ : MeasurableSet Δ) (h0 : 0 ∈ Δ) :
    supProj A B Δ hΔ =
      projSup
        (((A : H →L[ℂ] H).realSpectralPVM A.prop).proj (Δ \ {0})
          (hΔ.diff (measurableSet_singleton 0)))
        (((B : H →L[ℂ] H).realSpectralPVM B.prop).proj (Δ \ {0})
          (hΔ.diff (measurableSet_singleton 0))) +
      projInf (nullProj (A : H →L[ℂ] H)) (nullProj (B : H →L[ℂ] H)) := by
  rw [supProj_def]
  have hite :
      @ite _ (0 ∈ Δ) (Classical.propDecidable _)
        (projInf (nullProj (A : H →L[ℂ] H)) (nullProj (B : H →L[ℂ] H))) 0 =
      projInf (nullProj (A : H →L[ℂ] H)) (nullProj (B : H →L[ℂ] H)) := by
    simp [h0]
  rw [hite]

/-! ### Orthogonal projection and finite additivity laws for `supProj` -/

private theorem projSup_offZero_le_rangeSup (A B : selfAdjoint (H →L[ℂ] H))
    {Δ : Set ℝ} (hΔ : MeasurableSet Δ) :
    projSup
      ((pvmOf' A).proj (Δ \ {0}) (hΔ.diff (measurableSet_singleton 0)))
      ((pvmOf' B).proj (Δ \ {0}) (hΔ.diff (measurableSet_singleton 0))) ≤
    projSup (rangeProj (A : H →L[ℂ] H)) (rangeProj (B : H →L[ℂ] H)) := by
  have hA_le :
      (pvmOf' A).proj (Δ \ {0}) (hΔ.diff (measurableSet_singleton 0)) ≤
        rangeProj (A : H →L[ℂ] H) := by
    rw [pvmOf'_eq A, ← realSpectralPVM_compl_singleton_zero A]
    refine starProjection_le_of_mul_eq_right
      (((A : H →L[ℂ] H).realSpectralPVM A.prop).isStarProjection_proj _ _)
      (((A : H →L[ℂ] H).realSpectralPVM A.prop).isStarProjection_proj _ _) ?_
    exact ((A : H →L[ℂ] H).realSpectralPVM A.prop).proj_mul_eq_right_of_subset
      (B := Δ \ {0}) (C := {0}ᶜ) (fun _ hx ↦ hx.2) _ _
  have hB_le :
      (pvmOf' B).proj (Δ \ {0}) (hΔ.diff (measurableSet_singleton 0)) ≤
        rangeProj (B : H →L[ℂ] H) := by
    rw [pvmOf'_eq B, ← realSpectralPVM_compl_singleton_zero B]
    refine starProjection_le_of_mul_eq_right
      (((B : H →L[ℂ] H).realSpectralPVM B.prop).isStarProjection_proj _ _)
      (((B : H →L[ℂ] H).realSpectralPVM B.prop).isStarProjection_proj _ _) ?_
    exact ((B : H →L[ℂ] H).realSpectralPVM B.prop).proj_mul_eq_right_of_subset
      (B := Δ \ {0}) (C := {0}ᶜ) (fun _ hx ↦ hx.2) _ _
  exact projSup_le
    ((pvmOf' A).isStarProjection_proj _ _)
    ((pvmOf' B).isStarProjection_proj _ _)
    (isStarProjection_projSup _ _)
    (hA_le.trans (left_le_projSup (isStarProjection_rangeProj _) _))
    (hB_le.trans (right_le_projSup _ (isStarProjection_rangeProj _)))

private theorem projSup_offZero_mul_nullInf (A B : selfAdjoint (H →L[ℂ] H))
    {Δ : Set ℝ} (hΔ : MeasurableSet Δ) :
    projSup
      ((pvmOf' A).proj (Δ \ {0}) (hΔ.diff (measurableSet_singleton 0)))
      ((pvmOf' B).proj (Δ \ {0}) (hΔ.diff (measurableSet_singleton 0))) *
    projInf (nullProj (A : H →L[ℂ] H)) (nullProj (B : H →L[ℂ] H)) = 0 := by
  refine starProjection_mul_eq_zero_of_le_one_sub
    (isStarProjection_projSup _ _)
    (isStarProjection_projInf _ _) ?_
  rw [← rangeProj_sup_rangeProj (saOf' A) (saOf' B)]
  exact projSup_offZero_le_rangeSup A B hΔ

/-- For every Borel set `Δ`, `supProj A B Δ hΔ` is an orthogonal projection. -/
theorem isStarProjection_supProj (A B : selfAdjoint (H →L[ℂ] H))
    (Δ : Set ℝ) (hΔ : MeasurableSet Δ) :
    IsStarProjection (supProj A B Δ hΔ) := by
  by_cases h0 : 0 ∈ Δ
  · rw [supProj_of_mem_zero A B hΔ h0]
    exact (isStarProjection_projSup _ _).add (isStarProjection_projInf _ _)
      (projSup_offZero_mul_nullInf A B hΔ)
  · rw [supProj_of_notMem_zero A B hΔ h0]
    exact isStarProjection_projSup _ _

/-- `supProj A B ∅ _ = 0`. -/
@[simp]
theorem supProj_empty (A B : selfAdjoint (H →L[ℂ] H)) :
    supProj A B ∅ MeasurableSet.empty = 0 := by
  rw [supProj_of_notMem_zero A B MeasurableSet.empty (notMem_empty 0),
    TauCeti.ProjValMeasure.proj_empty, TauCeti.ProjValMeasure.proj_empty, projSup_zero_zero]

/-- `supProj A B univ _ = 1`. -/
@[simp]
theorem supProj_univ (A B : selfAdjoint (H →L[ℂ] H)) :
    supProj A B Set.univ MeasurableSet.univ = 1 := by
  rw [supProj_of_mem_zero A B MeasurableSet.univ (mem_univ 0)]
  have huniv : (Set.univ : Set ℝ) \ {0} = ({0}ᶜ : Set ℝ) := by
    rw [Set.sdiff_eq, univ_inter]
  rw [TauCeti.ProjValMeasure.proj_congr _ huniv _ (measurableSet_singleton 0).compl,
    TauCeti.ProjValMeasure.proj_congr _ huniv _ (measurableSet_singleton 0).compl,
    realSpectralPVM_compl_singleton_zero A, realSpectralPVM_compl_singleton_zero B,
    rangeProj_sup_rangeProj (saOf' A) (saOf' B), sub_add_cancel]

/-- Disjointness implies orthogonality of `supProj`: if `Disjoint Δ₁ Δ₂`, then
`supProj A B Δ₁ h₁ * supProj A B Δ₂ h₂ = 0`. -/
theorem supProj_mul_eq_zero_of_disjoint {A B : selfAdjoint (H →L[ℂ] H)}
    (h : SpectralDisjointOffZero A B) {Δ₁ Δ₂ : Set ℝ}
    (h₁ : MeasurableSet Δ₁) (h₂ : MeasurableSet Δ₂) (hdisj : Disjoint Δ₁ Δ₂) :
    supProj A B Δ₁ h₁ * supProj A B Δ₂ h₂ = 0 := by
  have h0_disj : Disjoint (Δ₁ \ {0}) (Δ₂ \ {0}) :=
    hdisj.mono Set.sdiff_subset Set.sdiff_subset
  have h1_off : 0 ∉ Δ₁ \ {0} := fun hx ↦ hx.2 rfl
  have h2_off : 0 ∉ Δ₂ \ {0} := fun hx ↦ hx.2 rfl
  have hAA : (pvmOf' A).proj (Δ₁ \ {0}) (h₁.diff (measurableSet_singleton 0)) *
      (pvmOf' A).proj (Δ₂ \ {0}) (h₂.diff (measurableSet_singleton 0)) = 0 :=
    (pvmOf' A).proj_mul_eq_zero_of_disjoint _ _ h0_disj
  have hBB : (pvmOf' B).proj (Δ₁ \ {0}) (h₁.diff (measurableSet_singleton 0)) *
      (pvmOf' B).proj (Δ₂ \ {0}) (h₂.diff (measurableSet_singleton 0)) = 0 :=
    (pvmOf' B).proj_mul_eq_zero_of_disjoint _ _ h0_disj
  have hAB : (pvmOf' A).proj (Δ₁ \ {0}) (h₁.diff (measurableSet_singleton 0)) *
      (pvmOf' B).proj (Δ₂ \ {0}) (h₂.diff (measurableSet_singleton 0)) = 0 :=
    h _ _ _ _ h0_disj h1_off h2_off
  have hBA : (pvmOf' B).proj (Δ₁ \ {0}) (h₁.diff (measurableSet_singleton 0)) *
      (pvmOf' A).proj (Δ₂ \ {0}) (h₂.diff (measurableSet_singleton 0)) = 0 :=
    h.symm _ _ _ _ h0_disj h1_off h2_off
  set S₁ := projSup
    ((pvmOf' A).proj (Δ₁ \ {0}) (h₁.diff (measurableSet_singleton 0)))
    ((pvmOf' B).proj (Δ₁ \ {0}) (h₁.diff (measurableSet_singleton 0)))
  set S₂ := projSup
    ((pvmOf' A).proj (Δ₂ \ {0}) (h₂.diff (measurableSet_singleton 0)))
    ((pvmOf' B).proj (Δ₂ \ {0}) (h₂.diff (measurableSet_singleton 0)))
  have hS12 : S₁ * S₂ = 0 := by
    refine projSup_mul_eq_zero ((pvmOf' A).isStarProjection_proj _ _)
      ((pvmOf' B).isStarProjection_proj _ _) ?_ ?_
    · exact mul_projSup_eq_zero hAA hAB
    · exact mul_projSup_eq_zero hBA hBB
  set N := projInf (nullProj (A : H →L[ℂ] H)) (nullProj (B : H →L[ℂ] H))
  have hS1N : S₁ * N = 0 := projSup_offZero_mul_nullInf A B h₁
  have hNS2 : N * S₂ = 0 := by
    have h0 := congrArg star (projSup_offZero_mul_nullInf A B h₂)
    have hS2_sa : star S₂ = S₂ := (isStarProjection_iff'.mp (isStarProjection_projSup _ _)).2
    have hN_sa : star N = N := (isStarProjection_iff'.mp (isStarProjection_projInf _ _)).2
    change star (S₂ * N) = star 0 at h0
    rwa [star_mul, hS2_sa, hN_sa, star_zero] at h0
  have h_core : (S₁ + zeroTermOp Δ₁ N) * (S₂ + zeroTermOp Δ₂ N) = 0 := by
    by_cases h01 : 0 ∈ Δ₁
    · have h02 : 0 ∉ Δ₂ := fun hx ↦ Set.disjoint_left.mp hdisj h01 hx
      rw [zeroTermOp_of_mem h01, zeroTermOp_of_notMem h02, add_zero, add_mul, hS12, hNS2, add_zero]
    · by_cases h02 : 0 ∈ Δ₂
      · rw [zeroTermOp_of_notMem h01, zeroTermOp_of_mem h02, add_zero, mul_add, hS12, hS1N,
          add_zero]
      · rw [zeroTermOp_of_notMem h01, zeroTermOp_of_notMem h02, add_zero, add_zero, hS12]
  dsimp only [supProj, pvmOf'_eq, zeroTermOp, S₁, S₂, N] at h_core ⊢
  exact h_core

private theorem projSup_union_offZero {A B : selfAdjoint (H →L[ℂ] H)}
    (h : SpectralDisjointOffZero A B) {Δ₁ Δ₂ : Set ℝ}
    (h₁ : MeasurableSet Δ₁) (h₂ : MeasurableSet Δ₂) (hdisj : Disjoint Δ₁ Δ₂) :
    projSup
      ((pvmOf' A).proj ((Δ₁ ∪ Δ₂) \ {0}) ((h₁.union h₂).diff (measurableSet_singleton 0)))
      ((pvmOf' B).proj ((Δ₁ ∪ Δ₂) \ {0}) ((h₁.union h₂).diff (measurableSet_singleton 0))) =
    projSup
      ((pvmOf' A).proj (Δ₁ \ {0}) (h₁.diff (measurableSet_singleton 0)))
      ((pvmOf' B).proj (Δ₁ \ {0}) (h₁.diff (measurableSet_singleton 0))) +
    projSup
      ((pvmOf' A).proj (Δ₂ \ {0}) (h₂.diff (measurableSet_singleton 0)))
      ((pvmOf' B).proj (Δ₂ \ {0}) (h₂.diff (measurableSet_singleton 0))) := by
  have h0_disj : Disjoint (Δ₁ \ {0}) (Δ₂ \ {0}) :=
    hdisj.mono Set.sdiff_subset Set.sdiff_subset
  have h1_off : 0 ∉ Δ₁ \ {0} := fun hx ↦ hx.2 rfl
  have h2_off : 0 ∉ Δ₂ \ {0} := fun hx ↦ hx.2 rfl
  have hAA : (pvmOf' A).proj (Δ₁ \ {0}) (h₁.diff (measurableSet_singleton 0)) *
      (pvmOf' A).proj (Δ₂ \ {0}) (h₂.diff (measurableSet_singleton 0)) = 0 :=
    (pvmOf' A).proj_mul_eq_zero_of_disjoint _ _ h0_disj
  have hBB : (pvmOf' B).proj (Δ₁ \ {0}) (h₁.diff (measurableSet_singleton 0)) *
      (pvmOf' B).proj (Δ₂ \ {0}) (h₂.diff (measurableSet_singleton 0)) = 0 :=
    (pvmOf' B).proj_mul_eq_zero_of_disjoint _ _ h0_disj
  have hAB : (pvmOf' A).proj (Δ₁ \ {0}) (h₁.diff (measurableSet_singleton 0)) *
      (pvmOf' B).proj (Δ₂ \ {0}) (h₂.diff (measurableSet_singleton 0)) = 0 :=
    h _ _ _ _ h0_disj h1_off h2_off
  have hBA : (pvmOf' B).proj (Δ₁ \ {0}) (h₁.diff (measurableSet_singleton 0)) *
      (pvmOf' A).proj (Δ₂ \ {0}) (h₂.diff (measurableSet_singleton 0)) = 0 :=
    h.symm _ _ _ _ h0_disj h1_off h2_off
  set A1 := (pvmOf' A).proj (Δ₁ \ {0}) (h₁.diff (measurableSet_singleton 0))
  set A2 := (pvmOf' A).proj (Δ₂ \ {0}) (h₂.diff (measurableSet_singleton 0))
  set B1 := (pvmOf' B).proj (Δ₁ \ {0}) (h₁.diff (measurableSet_singleton 0))
  set B2 := (pvmOf' B).proj (Δ₂ \ {0}) (h₂.diff (measurableSet_singleton 0))
  have hS12 : projSup A1 B1 * projSup A2 B2 = 0 :=
    projSup_mul_eq_zero ((pvmOf' A).isStarProjection_proj _ _)
      ((pvmOf' B).isStarProjection_proj _ _)
      (mul_projSup_eq_zero hAA hAB) (mul_projSup_eq_zero hBA hBB)
  have hunion_sdiff : (Δ₁ ∪ Δ₂) \ {0} = (Δ₁ \ {0}) ∪ (Δ₂ \ {0}) := Set.union_sdiff_distrib
  have hA_un : (pvmOf' A).proj ((Δ₁ ∪ Δ₂) \ {0})
      ((h₁.union h₂).diff (measurableSet_singleton 0)) = A1 + A2 := by
    rw [TauCeti.ProjValMeasure.proj_congr _ hunion_sdiff _
      ((h₁.diff (measurableSet_singleton 0)).union (h₂.diff (measurableSet_singleton 0))),
      TauCeti.ProjValMeasure.proj_union _ _ _ h0_disj]
  have hB_un : (pvmOf' B).proj ((Δ₁ ∪ Δ₂) \ {0})
      ((h₁.union h₂).diff (measurableSet_singleton 0)) = B1 + B2 := by
    rw [TauCeti.ProjValMeasure.proj_congr _ hunion_sdiff _
      ((h₁.diff (measurableSet_singleton 0)).union (h₂.diff (measurableSet_singleton 0))),
      TauCeti.ProjValMeasure.proj_union _ _ _ h0_disj]
  rw [hA_un, hB_un]
  have hA1 := (pvmOf' A).isStarProjection_proj (Δ₁ \ {0}) (h₁.diff (measurableSet_singleton 0))
  have hA2 := (pvmOf' A).isStarProjection_proj (Δ₂ \ {0}) (h₂.diff (measurableSet_singleton 0))
  have hB1 := (pvmOf' B).isStarProjection_proj (Δ₁ \ {0}) (h₁.diff (measurableSet_singleton 0))
  have hB2 := (pvmOf' B).isStarProjection_proj (Δ₂ \ {0}) (h₂.diff (measurableSet_singleton 0))
  have hA_sup : A1 + A2 = projSup A1 A2 := (projSup_of_mul_eq_zero hA1 hA2 hAA).symm
  have hB_sup : B1 + B2 = projSup B1 B2 := (projSup_of_mul_eq_zero hB1 hB2 hBB).symm
  have hsum_proj : IsStarProjection (projSup A1 B1 + projSup A2 B2) :=
    (isStarProjection_projSup A1 B1).add (isStarProjection_projSup A2 B2) hS12
  refine le_antisymm ?_ ?_
  · refine projSup_le (hA1.add hA2 hAA) (hB1.add hB2 hBB) hsum_proj ?_ ?_
    · rw [hA_sup]
      refine projSup_le hA1 hA2 hsum_proj ?_ ?_
      · exact (left_le_projSup hA1 B1).trans
          (by rw [ContinuousLinearMap.le_def, add_sub_cancel_left];
              exact .of_isStarProjection (isStarProjection_projSup A2 B2))
      · exact (left_le_projSup hA2 B2).trans
          (by rw [ContinuousLinearMap.le_def, add_sub_cancel_right];
              exact .of_isStarProjection (isStarProjection_projSup A1 B1))
    · rw [hB_sup]
      refine projSup_le hB1 hB2 hsum_proj ?_ ?_
      · exact (right_le_projSup A1 hB1).trans
          (by rw [ContinuousLinearMap.le_def, add_sub_cancel_left];
              exact .of_isStarProjection (isStarProjection_projSup A2 B2))
      · exact (right_le_projSup A2 hB2).trans
          (by rw [ContinuousLinearMap.le_def, add_sub_cancel_right];
              exact .of_isStarProjection (isStarProjection_projSup A1 B1))
  · rw [← projSup_of_mul_eq_zero (isStarProjection_projSup A1 B1)
      (isStarProjection_projSup A2 B2) hS12]
    refine projSup_le (isStarProjection_projSup A1 B1) (isStarProjection_projSup A2 B2)
      (isStarProjection_projSup (A1 + A2) (B1 + B2)) ?_ ?_
    · refine projSup_le hA1 hB1 (isStarProjection_projSup (A1 + A2) (B1 + B2)) ?_ ?_
      · have hA1_le : A1 ≤ A1 + A2 := by
          rw [ContinuousLinearMap.le_def, add_sub_cancel_left]
          exact .of_isStarProjection hA2
        exact hA1_le.trans (left_le_projSup (hA1.add hA2 hAA) (B1 + B2))
      · have hB1_le : B1 ≤ B1 + B2 := by
          rw [ContinuousLinearMap.le_def, add_sub_cancel_left]
          exact .of_isStarProjection hB2
        exact hB1_le.trans (right_le_projSup (A1 + A2) (hB1.add hB2 hBB))
    · refine projSup_le hA2 hB2 (isStarProjection_projSup (A1 + A2) (B1 + B2)) ?_ ?_
      · have hA2_le : A2 ≤ A1 + A2 := by
          rw [ContinuousLinearMap.le_def, add_sub_cancel_right]
          exact .of_isStarProjection hA1
        exact hA2_le.trans (left_le_projSup (hA1.add hA2 hAA) (B1 + B2))
      · have hB2_le : B2 ≤ B1 + B2 := by
          rw [ContinuousLinearMap.le_def, add_sub_cancel_right]
          exact .of_isStarProjection hB1
        exact hB2_le.trans (right_le_projSup (A1 + A2) (hB1.add hB2 hBB))

/-- Finite additivity of `supProj` on disjoint Borel sets. -/
theorem supProj_union_of_disjoint {A B : selfAdjoint (H →L[ℂ] H)}
    (h : SpectralDisjointOffZero A B) {Δ₁ Δ₂ : Set ℝ}
    (h₁ : MeasurableSet Δ₁) (h₂ : MeasurableSet Δ₂) (hdisj : Disjoint Δ₁ Δ₂) :
    supProj A B (Δ₁ ∪ Δ₂) (h₁.union h₂) = supProj A B Δ₁ h₁ + supProj A B Δ₂ h₂ := by
  set N := projInf (nullProj (A : H →L[ℂ] H)) (nullProj (B : H →L[ℂ] H))
  have hoff := projSup_union_offZero h h₁ h₂ hdisj
  have h_core :
      projSup
        ((pvmOf' A).proj ((Δ₁ ∪ Δ₂) \ {0}) ((h₁.union h₂).diff (measurableSet_singleton 0)))
        ((pvmOf' B).proj ((Δ₁ ∪ Δ₂) \ {0}) ((h₁.union h₂).diff (measurableSet_singleton 0))) +
      zeroTermOp (Δ₁ ∪ Δ₂) N =
      (projSup
        ((pvmOf' A).proj (Δ₁ \ {0}) (h₁.diff (measurableSet_singleton 0)))
        ((pvmOf' B).proj (Δ₁ \ {0}) (h₁.diff (measurableSet_singleton 0))) +
        zeroTermOp Δ₁ N) +
      (projSup
        ((pvmOf' A).proj (Δ₂ \ {0}) (h₂.diff (measurableSet_singleton 0)))
        ((pvmOf' B).proj (Δ₂ \ {0}) (h₂.diff (measurableSet_singleton 0))) +
        zeroTermOp Δ₂ N) := by
    rw [hoff]
    by_cases h01 : 0 ∈ Δ₁
    · have h02 : 0 ∉ Δ₂ := fun hx ↦ Set.disjoint_left.mp hdisj h01 hx
      rw [zeroTermOp_of_mem (mem_union_left Δ₂ h01), zeroTermOp_of_mem h01,
        zeroTermOp_of_notMem h02, add_zero]
      abel
    · by_cases h02 : 0 ∈ Δ₂
      · rw [zeroTermOp_of_mem (mem_union_right Δ₁ h02), zeroTermOp_of_notMem h01,
          zeroTermOp_of_mem h02, add_zero]
        abel
      · have h012 : 0 ∉ Δ₁ ∪ Δ₂ := fun hx ↦ hx.elim h01 h02
        rw [zeroTermOp_of_notMem h012, zeroTermOp_of_notMem h01, zeroTermOp_of_notMem h02,
          add_zero, add_zero, add_zero]
  dsimp only [supProj, pvmOf'_eq, zeroTermOp, N] at h_core ⊢
  exact h_core

/-- Monotonicity of `supProj` on Borel subsets. -/
theorem supProj_le_of_subset {A B : selfAdjoint (H →L[ℂ] H)}
    (h : SpectralDisjointOffZero A B) {Δ₁ Δ₂ : Set ℝ}
    (h₁ : MeasurableSet Δ₁) (h₂ : MeasurableSet Δ₂) (hsub : Δ₁ ⊆ Δ₂) :
    supProj A B Δ₁ h₁ ≤ supProj A B Δ₂ h₂ := by
  have hunion : Δ₁ ∪ (Δ₂ \ Δ₁) = Δ₂ := Set.union_sdiff_cancel hsub
  rw [← supProj_congr A B hunion (h₁.union (h₂.diff h₁)) h₂,
    supProj_union_of_disjoint h h₁ (h₂.diff h₁) disjoint_sdiff_self_right,
    ContinuousLinearMap.le_def, add_sub_cancel_left]
  exact .of_isStarProjection (isStarProjection_supProj A B (Δ₂ \ Δ₁) (h₂.diff h₁))

/-- Multiplicativity `supProj A B Δ₁ h₁ * supProj A B Δ₂ h₂ = supProj A B (Δ₁ ∩ Δ₂) _`
for Borel sets `Δ₁, Δ₂`. -/
theorem supProj_inter {A B : selfAdjoint (H →L[ℂ] H)}
    (h : SpectralDisjointOffZero A B) (Δ₁ Δ₂ : Set ℝ)
    (h₁ : MeasurableSet Δ₁) (h₂ : MeasurableSet Δ₂) :
    supProj A B Δ₁ h₁ * supProj A B Δ₂ h₂ =
      supProj A B (Δ₁ ∩ Δ₂) (h₁.inter h₂) := by
  have hd1 : Disjoint (Δ₁ ∩ Δ₂) (Δ₁ \ Δ₂) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact hx2.2 hx1.2
  have hd2 : Disjoint (Δ₁ ∩ Δ₂) (Δ₂ \ Δ₁) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact hx2.2 hx1.1
  have h1_eq : supProj A B Δ₁ h₁ =
      supProj A B (Δ₁ ∩ Δ₂) (h₁.inter h₂) + supProj A B (Δ₁ \ Δ₂) (h₁.diff h₂) := by
    rw [← supProj_union_of_disjoint h (h₁.inter h₂) (h₁.diff h₂) hd1]
    exact supProj_congr A B (Set.inter_union_sdiff Δ₁ Δ₂).symm _ _
  have h2_eq : supProj A B Δ₂ h₂ =
      supProj A B (Δ₁ ∩ Δ₂) (h₁.inter h₂) + supProj A B (Δ₂ \ Δ₁) (h₂.diff h₁) := by
    rw [← supProj_union_of_disjoint h (h₁.inter h₂) (h₂.diff h₁) hd2]
    have hu : (Δ₁ ∩ Δ₂) ∪ (Δ₂ \ Δ₁) = Δ₂ := by
      rw [Set.inter_comm Δ₁ Δ₂]
      exact Set.inter_union_sdiff Δ₂ Δ₁
    exact supProj_congr A B hu.symm _ _
  have h_idem : supProj A B (Δ₁ ∩ Δ₂) (h₁.inter h₂) *
      supProj A B (Δ₁ ∩ Δ₂) (h₁.inter h₂) =
      supProj A B (Δ₁ ∩ Δ₂) (h₁.inter h₂) :=
    (isStarProjection_iff'.mp (isStarProjection_supProj A B (Δ₁ ∩ Δ₂) (h₁.inter h₂))).1
  have h12 : supProj A B (Δ₁ ∩ Δ₂) (h₁.inter h₂) *
      supProj A B (Δ₂ \ Δ₁) (h₂.diff h₁) = 0 :=
    supProj_mul_eq_zero_of_disjoint h (h₁.inter h₂) (h₂.diff h₁) hd2
  have h21 : supProj A B (Δ₁ \ Δ₂) (h₁.diff h₂) *
      supProj A B (Δ₁ ∩ Δ₂) (h₁.inter h₂) = 0 :=
    supProj_mul_eq_zero_of_disjoint h (h₁.diff h₂) (h₁.inter h₂) hd1.symm
  have h22 : supProj A B (Δ₁ \ Δ₂) (h₁.diff h₂) *
      supProj A B (Δ₂ \ Δ₁) (h₂.diff h₁) = 0 :=
    supProj_mul_eq_zero_of_disjoint h (h₁.diff h₂) (h₂.diff h₁)
      (disjoint_sdiff_self_right.mono_left Set.sdiff_subset)
  rw [h1_eq, h2_eq, add_mul, mul_add, mul_add, h_idem, h12, h21, h22, add_zero, zero_add, add_zero]

/-! ### Strong countable additivity and `supPVM` -/

private theorem hasSum_supProj_of_notMem_zero {A B : selfAdjoint (H →L[ℂ] H)}
    (h : SpectralDisjointOffZero A B) {f : ℕ → Set ℝ}
    (hf : ∀ n, MeasurableSet (f n)) (hdisj : Pairwise (Disjoint on f))
    (h0U : 0 ∉ ⋃ n, f n) (ξ : H) :
    HasSum (fun n ↦ supProj A B (f n) (hf n) ξ)
      (supProj A B (⋃ n, f n) (MeasurableSet.iUnion hf) ξ) := by
  let V : ℕ → Submodule ℂ H := fun n ↦
    LinearMap.range ((supProj A B (f n) (hf n) : H →L[ℂ] H) : H →ₗ[ℂ] H)
  let v : ∀ n, V n := fun n ↦ ⟨supProj A B (f n) (hf n) ξ, ⟨ξ, rfl⟩⟩
  have hV : OrthogonalFamily ℂ (fun n ↦ V n) (fun n ↦ (V n).subtypeₗᵢ) := by
    intro i j hij u w
    obtain ⟨x, hx⟩ := u.property
    obtain ⟨y, hy⟩ := w.property
    change ⟪(u : H), (w : H)⟫_ℂ = 0
    rw [← hx, ← hy]
    have hsym := (isStarProjection_iff'.mp (isStarProjection_supProj A B (f i) (hf i))).2
    have hsymm : (supProj A B (f i) (hf i) : H →ₗ[ℂ] H).IsSymmetric :=
      (isSelfAdjoint_iff.mpr hsym).isSymmetric
    calc
      ⟪supProj A B (f i) (hf i) x, supProj A B (f j) (hf j) y⟫_ℂ =
          ⟪x, supProj A B (f i) (hf i) (supProj A B (f j) (hf j) y)⟫_ℂ :=
        hsymm _ _
      _ = 0 := by
        rw [← mul_apply_eq_comp,
          supProj_mul_eq_zero_of_disjoint h (hf i) (hf j) (hdisj hij), zero_apply,
          inner_zero_right]
  have hnorms : Summable (fun n ↦ ‖v n‖ ^ 2) := by
    refine summable_of_sum_le (c := ‖ξ‖ ^ 2) (fun _ ↦ sq_nonneg _) (fun s ↦ ?_)
    have hsum_eq :
        ∑ n ∈ s, ‖v n‖ ^ 2 =
          ∑ n ∈ s, (⟪ξ, supProj A B (f n) (hf n) ξ⟫_ℂ).re := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      change ‖supProj A B (f n) (hf n) ξ‖ ^ 2 = (⟪ξ, supProj A B (f n) (hf n) ξ⟫_ℂ).re
      have hproj := isStarProjection_supProj A B (f n) (hf n)
      have hsymm : (supProj A B (f n) (hf n) : H →ₗ[ℂ] H).IsSymmetric :=
        (isSelfAdjoint_iff.mpr (isStarProjection_iff'.mp hproj).2).isSymmetric
      have hidem : supProj A B (f n) (hf n) (supProj A B (f n) (hf n) ξ) =
          supProj A B (f n) (hf n) ξ := by
        simpa [mul_apply_eq_comp] using congrArg (fun T : H →L[ℂ] H ↦ T ξ)
          (isStarProjection_iff'.mp hproj).1
      calc
        ‖supProj A B (f n) (hf n) ξ‖ ^ 2 =
            (⟪supProj A B (f n) (hf n) ξ, supProj A B (f n) (hf n) ξ⟫_ℂ).re := by
          rw [norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_eq_complex_re]
        _ = (⟪ξ, supProj A B (f n) (hf n) (supProj A B (f n) (hf n) ξ)⟫_ℂ).re :=
          congrArg Complex.re (hsymm _ _)
        _ = (⟪ξ, supProj A B (f n) (hf n) ξ⟫_ℂ).re := by rw [hidem]
    rw [hsum_eq, ← Complex.re_sum, ← inner_sum]
    clear hsum_eq
    have hle_proj : (∑ n ∈ s, supProj A B (f n) (hf n)) ≤
        supProj A B (⋃ n, f n) (MeasurableSet.iUnion hf) := by
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, ContinuousLinearMap.le_def, sub_zero]
        exact .of_isStarProjection (isStarProjection_supProj A B _ _)
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        have ha_le : supProj A B (f a) (hf a) ≤
            supProj A B (⋃ n, f n) (MeasurableSet.iUnion hf) :=
          supProj_le_of_subset h (hf a) (MeasurableSet.iUnion hf) (subset_iUnion f a)
        have horth_a : supProj A B (f a) (hf a) * (∑ n ∈ s, supProj A B (f n) (hf n)) = 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_eq_zero fun n hn ↦ ?_
          exact supProj_mul_eq_zero_of_disjoint h (hf a) (hf n)
            (hdisj (fun h_eq ↦ ha (h_eq ▸ hn)))
        have hsum_proj : IsStarProjection (∑ n ∈ s, supProj A B (f n) (hf n)) := by
          clear ha_le horth_a ih ha
          induction s using Finset.induction_on with
          | empty =>
            rw [Finset.sum_empty]
            exact isStarProjection_iff'.mpr
              ⟨zero_mul (0 : H →L[ℂ] H), star_zero (H →L[ℂ] H)⟩
          | insert b t hb iht =>
            rw [Finset.sum_insert hb]
            have horth_b : supProj A B (f b) (hf b) *
                (∑ n ∈ t, supProj A B (f n) (hf n)) = 0 := by
              rw [Finset.mul_sum]
              refine Finset.sum_eq_zero fun n hn ↦ ?_
              exact supProj_mul_eq_zero_of_disjoint h (hf b) (hf n)
                (hdisj (fun h_eq ↦ hb (h_eq ▸ hn)))
            exact (isStarProjection_supProj A B (f b) (hf b)).add iht horth_b
        rw [← projSup_of_mul_eq_zero (isStarProjection_supProj A B (f a) (hf a)) hsum_proj horth_a]
        exact projSup_le (isStarProjection_supProj A B (f a) (hf a)) hsum_proj
          (isStarProjection_supProj A B _ _) ha_le ih
    have hinner_le : (⟪ξ, (∑ n ∈ s, supProj A B (f n) (hf n)) ξ⟫_ℂ).re ≤
        (⟪ξ, supProj A B (⋃ n, f n) (MeasurableSet.iUnion hf) ξ⟫_ℂ).re := by
      have hpos := (ContinuousLinearMap.le_def.mp hle_proj).re_inner_nonneg_right ξ
      simpa [sub_apply, inner_sub_right, Complex.sub_re, sub_nonneg,
        RCLike.re_eq_complex_re, inner_sum, Complex.re_sum] using hpos
    have hU_le : (⟪ξ, supProj A B (⋃ n, f n) (MeasurableSet.iUnion hf) ξ⟫_ℂ).re ≤ ‖ξ‖ ^ 2 := by
      have hproj := isStarProjection_supProj A B (⋃ n, f n) (MeasurableSet.iUnion hf)
      have hsymm : (supProj A B (⋃ n, f n) (MeasurableSet.iUnion hf) : H →ₗ[ℂ] H).IsSymmetric :=
        (isSelfAdjoint_iff.mpr (isStarProjection_iff'.mp hproj).2).isSymmetric
      have hidem : supProj A B (⋃ n, f n) (MeasurableSet.iUnion hf)
          (supProj A B (⋃ n, f n) (MeasurableSet.iUnion hf) ξ) =
          supProj A B (⋃ n, f n) (MeasurableSet.iUnion hf) ξ := by
        simpa [mul_apply_eq_comp] using congrArg (fun T : H →L[ℂ] H ↦ T ξ)
          (isStarProjection_iff'.mp hproj).1
      have hnorm_eq :
          (⟪ξ, supProj A B (⋃ n, f n) (MeasurableSet.iUnion hf) ξ⟫_ℂ).re =
            ‖supProj A B (⋃ n, f n) (MeasurableSet.iUnion hf) ξ‖ ^ 2 := by
        calc
          (⟪ξ, supProj A B (⋃ n, f n) (MeasurableSet.iUnion hf) ξ⟫_ℂ).re =
              (⟪ξ, supProj A B (⋃ n, f n) (MeasurableSet.iUnion hf)
                (supProj A B (⋃ n, f n) (MeasurableSet.iUnion hf) ξ)⟫_ℂ).re := by
            rw [hidem]
          _ = (⟪supProj A B (⋃ n, f n) (MeasurableSet.iUnion hf) ξ,
                supProj A B (⋃ n, f n) (MeasurableSet.iUnion hf) ξ⟫_ℂ).re :=
            congrArg Complex.re (hsymm _ _).symm
          _ = ‖supProj A B (⋃ n, f n) (MeasurableSet.iUnion hf) ξ‖ ^ 2 := by
            rw [norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_eq_complex_re]
      rw [hnorm_eq]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (by simpa using ((supProj A B (⋃ n, f n) (MeasurableSet.iUnion hf)).le_of_opNorm_le
          hproj.norm_le ξ)) 2
    simpa only [sum_apply] using hinner_le.trans hU_le
  have hsum_vec : Summable (fun n ↦ supProj A B (f n) (hf n) ξ) := by
    simpa [V, v] using (hV.summable_iff_norm_sq_summable v).2 hnorms
  set y : H := ∑' n, supProj A B (f n) (hf n) ξ
  set EU := supProj A B (⋃ n, f n) (MeasurableSet.iUnion hf)
  have hy_mem : y ∈ LinearMap.range ((EU : H →L[ℂ] H) : H →ₗ[ℂ] H) := by
    have hclosed := isClosed_range_of_isStarProjection
      (isStarProjection_supProj A B (⋃ n, f n) (MeasurableSet.iUnion hf))
    refine hclosed.mem_of_tendsto hsum_vec.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall ?_)
    intro k
    refine Submodule.sum_mem _ fun n _ ↦ ?_
    have hle := supProj_le_of_subset h (hf n) (MeasurableSet.iUnion hf) (subset_iUnion f n)
    have hr := (starProjection_le_iff_range_le (isStarProjection_supProj A B _ _)
      (isStarProjection_supProj A B _ _)).mp hle
    exact hr ⟨ξ, rfl⟩
  have hPA_y : (pvmOf' A).proj (⋃ n, f n) (MeasurableSet.iUnion hf) y =
      (pvmOf' A).proj (⋃ n, f n) (MeasurableSet.iUnion hf) ξ := by
    have h1 :=
      ((pvmOf' A).proj (⋃ n, f n) (MeasurableSet.iUnion hf)).continuous.continuousAt.tendsto.comp
        hsum_vec.hasSum.tendsto_sum_nat
    have h2 := ((pvmOf' A).hasSum_proj_of_pairwise_disjoint hf hdisj ξ).tendsto_sum_nat
    refine tendsto_nhds_unique h1 ?_
    refine h2.congr fun k ↦ ?_
    simp only [Function.comp_apply, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have h0n : 0 ∉ f n := fun hx ↦ h0U (mem_iUnion.mpr ⟨n, hx⟩)
    rw [supProj_of_notMem_zero A B (hf n) h0n, ← pvmOf'_eq A, ← pvmOf'_eq B]
    let C : Set ℝ := (⋃ m, f m) \ f n
    have hC : MeasurableSet C := (MeasurableSet.iUnion hf).diff (hf n)
    have h0C : 0 ∉ C := fun hx ↦ h0U hx.1
    have hsplit : (pvmOf' A).proj (⋃ m, f m) (MeasurableSet.iUnion hf) =
        (pvmOf' A).proj (f n) (hf n) + (pvmOf' A).proj C hC := by
      have hun : f n ∪ C = ⋃ m, f m := Set.union_sdiff_cancel (subset_iUnion f n)
      rw [TauCeti.ProjValMeasure.proj_congr _ hun.symm (MeasurableSet.iUnion hf)
          ((hf n).union hC),
        TauCeti.ProjValMeasure.proj_union _ (hf n) hC disjoint_sdiff_self_right]
    have h_le : (pvmOf' A).proj (f n) (hf n) ≤
        projSup ((pvmOf' A).proj (f n) (hf n)) ((pvmOf' B).proj (f n) (hf n)) :=
      left_le_projSup ((pvmOf' A).isStarProjection_proj _ _) _
    have h_abs2 : (pvmOf' A).proj (f n) (hf n) *
        projSup ((pvmOf' A).proj (f n) (hf n)) ((pvmOf' B).proj (f n) (hf n)) =
        (pvmOf' A).proj (f n) (hf n) :=
      starProjection_mul_eq_left_of_le ((pvmOf' A).isStarProjection_proj _ _)
        (isStarProjection_projSup _ _) h_le
    have h_orth : (pvmOf' A).proj C hC *
        projSup ((pvmOf' A).proj (f n) (hf n)) ((pvmOf' B).proj (f n) (hf n)) = 0 := by
      refine mul_projSup_eq_zero ?_ ?_
      · exact (pvmOf' A).proj_mul_eq_zero_of_disjoint hC (hf n) disjoint_sdiff_self_left
      · exact h C (f n) hC (hf n) disjoint_sdiff_self_left h0C h0n
    have hop :
        (pvmOf' A).proj (⋃ m, f m) (MeasurableSet.iUnion hf) *
          projSup ((pvmOf' A).proj (f n) (hf n)) ((pvmOf' B).proj (f n) (hf n)) =
        (pvmOf' A).proj (f n) (hf n) := by
      rw [hsplit, add_mul, h_abs2, h_orth, add_zero]
    simpa [mul_apply_eq_comp] using (congrArg (fun T : H →L[ℂ] H ↦ T ξ) hop).symm
  have hPB_y : (pvmOf' B).proj (⋃ n, f n) (MeasurableSet.iUnion hf) y =
      (pvmOf' B).proj (⋃ n, f n) (MeasurableSet.iUnion hf) ξ := by
    have h1 :=
      ((pvmOf' B).proj (⋃ n, f n) (MeasurableSet.iUnion hf)).continuous.continuousAt.tendsto.comp
        hsum_vec.hasSum.tendsto_sum_nat
    have h2 := ((pvmOf' B).hasSum_proj_of_pairwise_disjoint hf hdisj ξ).tendsto_sum_nat
    refine tendsto_nhds_unique h1 ?_
    refine h2.congr fun k ↦ ?_
    simp only [Function.comp_apply, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have h0n : 0 ∉ f n := fun hx ↦ h0U (mem_iUnion.mpr ⟨n, hx⟩)
    rw [supProj_of_notMem_zero A B (hf n) h0n, ← pvmOf'_eq A, ← pvmOf'_eq B]
    let C : Set ℝ := (⋃ m, f m) \ f n
    have hC : MeasurableSet C := (MeasurableSet.iUnion hf).diff (hf n)
    have h0C : 0 ∉ C := fun hx ↦ h0U hx.1
    have hsplit : (pvmOf' B).proj (⋃ m, f m) (MeasurableSet.iUnion hf) =
        (pvmOf' B).proj (f n) (hf n) + (pvmOf' B).proj C hC := by
      have hun : f n ∪ C = ⋃ m, f m := Set.union_sdiff_cancel (subset_iUnion f n)
      rw [TauCeti.ProjValMeasure.proj_congr _ hun.symm (MeasurableSet.iUnion hf)
          ((hf n).union hC),
        TauCeti.ProjValMeasure.proj_union _ (hf n) hC disjoint_sdiff_self_right]
    have h_le : (pvmOf' B).proj (f n) (hf n) ≤
        projSup ((pvmOf' A).proj (f n) (hf n)) ((pvmOf' B).proj (f n) (hf n)) :=
      right_le_projSup _ ((pvmOf' B).isStarProjection_proj _ _)
    have h_abs2 : (pvmOf' B).proj (f n) (hf n) *
        projSup ((pvmOf' A).proj (f n) (hf n)) ((pvmOf' B).proj (f n) (hf n)) =
        (pvmOf' B).proj (f n) (hf n) :=
      starProjection_mul_eq_left_of_le ((pvmOf' B).isStarProjection_proj _ _)
        (isStarProjection_projSup _ _) h_le
    have h_orth : (pvmOf' B).proj C hC *
        projSup ((pvmOf' A).proj (f n) (hf n)) ((pvmOf' B).proj (f n) (hf n)) = 0 := by
      refine mul_projSup_eq_zero ?_ ?_
      · exact h.symm C (f n) hC (hf n) disjoint_sdiff_self_left h0C h0n
      · exact (pvmOf' B).proj_mul_eq_zero_of_disjoint hC (hf n) disjoint_sdiff_self_left
    have hop :
        (pvmOf' B).proj (⋃ m, f m) (MeasurableSet.iUnion hf) *
          projSup ((pvmOf' A).proj (f n) (hf n)) ((pvmOf' B).proj (f n) (hf n)) =
        (pvmOf' B).proj (f n) (hf n) := by
      rw [hsplit, add_mul, h_abs2, h_orth, add_zero]
    simpa [mul_apply_eq_comp] using (congrArg (fun T : H →L[ℂ] H ↦ T ξ) hop).symm
  have hy_eq : y = EU ξ := by
    have horth : EU ξ - y ∈
        (LinearMap.range ((EU : H →L[ℂ] H) : H →ₗ[ℂ] H))ᗮ := by
      have hEU_eq : EU = projSup ((pvmOf' A).proj (⋃ n, f n) (MeasurableSet.iUnion hf))
          ((pvmOf' B).proj (⋃ n, f n) (MeasurableSet.iUnion hf)) := by
        dsimp only [EU]
        rw [supProj_of_notMem_zero A B _ h0U, ← pvmOf'_eq A, ← pvmOf'_eq B]
      have hran : LinearMap.range ((EU : H →L[ℂ] H) : H →ₗ[ℂ] H) =
          (LinearMap.range (((pvmOf' A).proj (⋃ n, f n) (MeasurableSet.iUnion hf) : H →L[ℂ] H) :
              H →ₗ[ℂ] H) ⊔
            LinearMap.range (((pvmOf' B).proj (⋃ n, f n) (MeasurableSet.iUnion hf) : H →L[ℂ] H) :
              H →ₗ[ℂ] H)).topologicalClosure := by
        rw [hEU_eq, projSup_def, Submodule.range_starProjection]
      rw [hran]
      intro z hz
      have hcl : (LinearMap.range (((pvmOf' A).proj (⋃ n, f n) (MeasurableSet.iUnion hf) :
            H →L[ℂ] H) : H →ₗ[ℂ] H) ⊔
          LinearMap.range (((pvmOf' B).proj (⋃ n, f n) (MeasurableSet.iUnion hf) :
            H →L[ℂ] H) : H →ₗ[ℂ] H)).topologicalClosure ≤
          {w : H | ⟪w, EU ξ - y⟫_ℂ = 0} := by
        refine closure_minimal ?_
          (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
        intro w hw
        change w ∈ LinearMap.range (((pvmOf' A).proj (⋃ n, f n) (MeasurableSet.iUnion hf) :
              H →L[ℂ] H) : H →ₗ[ℂ] H) ⊔
            LinearMap.range (((pvmOf' B).proj (⋃ n, f n) (MeasurableSet.iUnion hf) :
              H →L[ℂ] H) : H →ₗ[ℂ] H) at hw
        rw [Submodule.mem_sup] at hw
        rcases hw with ⟨u, ⟨a, rfl⟩, v, ⟨b, rfl⟩, rfl⟩
        change ⟪(pvmOf' A).proj (⋃ n, f n) (MeasurableSet.iUnion hf) a +
          (pvmOf' B).proj (⋃ n, f n) (MeasurableSet.iUnion hf) b, EU ξ - y⟫_ℂ = 0
        rw [inner_add_left]
        have hAsymm :=
          ((pvmOf' A).isSelfAdjoint_proj (⋃ n, f n) (MeasurableSet.iUnion hf)).isSymmetric
        have hBsymm :=
          ((pvmOf' B).isSelfAdjoint_proj (⋃ n, f n) (MeasurableSet.iUnion hf)).isSymmetric
        have hPA_EU : (pvmOf' A).proj (⋃ n, f n) (MeasurableSet.iUnion hf) (EU ξ) =
            (pvmOf' A).proj (⋃ n, f n) (MeasurableSet.iUnion hf) ξ := by
          have hle := left_le_projSup ((pvmOf' A).isStarProjection_proj
            (⋃ n, f n) (MeasurableSet.iUnion hf))
            ((pvmOf' B).proj (⋃ n, f n) (MeasurableSet.iUnion hf))
          rw [← hEU_eq] at hle
          simpa [mul_apply_eq_comp] using congrArg (fun T : H →L[ℂ] H ↦ T ξ)
            (starProjection_mul_eq_left_of_le
              ((pvmOf' A).isStarProjection_proj (⋃ n, f n) (MeasurableSet.iUnion hf))
              (isStarProjection_supProj A B _ _) hle)
        have hPB_EU : (pvmOf' B).proj (⋃ n, f n) (MeasurableSet.iUnion hf) (EU ξ) =
            (pvmOf' B).proj (⋃ n, f n) (MeasurableSet.iUnion hf) ξ := by
          have hle := right_le_projSup ((pvmOf' A).proj (⋃ n, f n) (MeasurableSet.iUnion hf))
            ((pvmOf' B).isStarProjection_proj (⋃ n, f n) (MeasurableSet.iUnion hf))
          rw [← hEU_eq] at hle
          simpa [mul_apply_eq_comp] using congrArg (fun T : H →L[ℂ] H ↦ T ξ)
            (starProjection_mul_eq_left_of_le
              ((pvmOf' B).isStarProjection_proj (⋃ n, f n) (MeasurableSet.iUnion hf))
              (isStarProjection_supProj A B _ _) hle)
        have hinnerA :
            ⟪(pvmOf' A).proj (⋃ n, f n) (MeasurableSet.iUnion hf) a, EU ξ - y⟫_ℂ =
            ⟪a, (pvmOf' A).proj (⋃ n, f n) (MeasurableSet.iUnion hf) (EU ξ - y)⟫_ℂ :=
          hAsymm a (EU ξ - y)
        have hinnerB :
            ⟪(pvmOf' B).proj (⋃ n, f n) (MeasurableSet.iUnion hf) b, EU ξ - y⟫_ℂ =
            ⟪b, (pvmOf' B).proj (⋃ n, f n) (MeasurableSet.iUnion hf) (EU ξ - y)⟫_ℂ :=
          hBsymm b (EU ξ - y)
        rw [hinnerA, hinnerB, map_sub, map_sub, hPA_EU, hPA_y, hPB_EU, hPB_y,
          sub_self, sub_self, inner_zero_right, inner_zero_right, add_zero]
      exact hcl hz
    have hdiff_mem : EU ξ - y ∈ LinearMap.range ((EU : H →L[ℂ] H) : H →ₗ[ℂ] H) :=
      Submodule.sub_mem _ ⟨ξ, rfl⟩ hy_mem
    have h0 := horth (EU ξ - y) hdiff_mem
    exact (sub_eq_zero.mp (inner_self_eq_zero.mp h0)).symm
  rw [← hy_eq]
  exact hsum_vec.hasSum

/-- Strong countable additivity of `supProj`: for a pairwise disjoint sequence of Borel sets
`{Δ_n}` and any vector `ξ ∈ H`, `∑' n, supProj A B Δ_n ξ = supProj A B (⋃ n, Δ_n) ξ`. -/
theorem hasSum_supProj_of_pairwise_disjoint {A B : selfAdjoint (H →L[ℂ] H)}
    (h : SpectralDisjointOffZero A B) {f : ℕ → Set ℝ}
    (hf : ∀ n, MeasurableSet (f n)) (hdisj : Pairwise (Disjoint on f)) (ξ : H) :
    HasSum (fun n ↦ supProj A B (f n) (hf n) ξ)
      (supProj A B (⋃ n, f n) (MeasurableSet.iUnion hf) ξ) := by
  by_cases h0U : 0 ∈ ⋃ n, f n
  · obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp h0U
    let f' : ℕ → Set ℝ := fun n ↦ f n \ {0}
    have hf' : ∀ n, MeasurableSet (f' n) := fun n ↦ (hf n).diff (measurableSet_singleton 0)
    have hdisj' : Pairwise (Disjoint on f') := fun i j hij ↦
      (hdisj hij).mono Set.sdiff_subset Set.sdiff_subset
    have h0U' : 0 ∉ ⋃ n, f' n := by
      rw [mem_iUnion, not_exists]
      intro n hn
      exact hn.2 rfl
    have hbase := hasSum_supProj_of_notMem_zero h hf' hdisj' h0U' ξ
    have hUnion_eq : (⋃ n, f' n) = (⋃ n, f n) \ {0} := by
      ext x
      simp [f']
    have hbase_rhs : supProj A B (⋃ n, f' n) (MeasurableSet.iUnion hf') ξ =
        supProj A B ((⋃ n, f n) \ {0})
          ((MeasurableSet.iUnion hf).diff (measurableSet_singleton 0)) ξ := by
      rw [supProj_congr A B hUnion_eq (MeasurableSet.iUnion hf')
        ((MeasurableSet.iUnion hf).diff (measurableSet_singleton 0))]
    rw [hbase_rhs] at hbase
    let N := projInf (nullProj (A : H →L[ℂ] H)) (nullProj (B : H →L[ℂ] H))
    have hsingle := hasSum_single n₀ (f := fun n ↦ if n = n₀ then N ξ else 0)
      (fun n hn ↦ ite_eq_right (fun h_eq ↦ (hn h_eq).elim))
    simp only [↓reduceIte] at hsingle
    have hadd := hbase.add hsingle
    have hlhs : (fun n ↦ supProj A B (f' n) (hf' n) ξ + if n = n₀ then N ξ else 0) =
        fun n ↦ supProj A B (f n) (hf n) ξ := by
      funext n
      by_cases hn : n = n₀
      · subst hn
        have hsdiff : f n \ {0} = f' n := rfl
        simp [N, add_apply, hsdiff, supProj_of_mem_zero A B (hf n) hn₀,
          supProj_of_notMem_zero A B (hf' n) (fun hx ↦ hx.2 rfl)]
      · have h0n : 0 ∉ f n := fun hx ↦ Set.disjoint_left.mp (hdisj hn) hx hn₀
        have hsdiff : f' n = f n := by
          ext x
          simp only [f', Set.mem_sdiff, mem_singleton_iff]
          exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, by rintro rfl; exact h0n hx⟩⟩
        rw [ite_eq_right (fun h_eq ↦ (hn h_eq).elim), add_zero,
          supProj_congr A B hsdiff (hf' n) (hf n)]
    have hrhs : supProj A B ((⋃ n, f n) \ {0})
          ((MeasurableSet.iUnion hf).diff (measurableSet_singleton 0)) ξ + N ξ =
        supProj A B (⋃ n, f n) (MeasurableSet.iUnion hf) ξ := by
      rw [supProj_of_mem_zero A B (MeasurableSet.iUnion hf) h0U,
        supProj_of_notMem_zero A B ((MeasurableSet.iUnion hf).diff (measurableSet_singleton 0))
          (fun hx ↦ hx.2 rfl)]
      simp [N, add_apply]
    rwa [hlhs, hrhs] at hadd
  · exact hasSum_supProj_of_notMem_zero h hf hdisj h0U ξ

/-- The spectral projection-valued measure `E : B(ℝ) → P(H)` associated with a compatible pair
`A, B ∈ S(H)` satisfying `SpectralDisjointOffZero A B`. -/
def supPVM {A B : selfAdjoint (H →L[ℂ] H)} (h : SpectralDisjointOffZero A B) :
    TauCeti.ProjValMeasure ℝ H where
  proj := supProj A B
  diag ξ := Measure.ofMeasurable
    (fun Δ hΔ ↦ ‖supProj A B Δ hΔ ξ‖ₑ ^ 2)
    (by simp)
    (fun f hf hdisj ↦ by
      have hsum := hasSum_supProj_of_pairwise_disjoint h hf hdisj ξ
      have hinner : HasSum (fun n ↦ ⟪ξ, supProj A B (f n) (hf n) ξ⟫_ℂ)
          ⟪ξ, supProj A B (⋃ n, f n) (MeasurableSet.iUnion hf) ξ⟫_ℂ :=
        (innerSL ℂ ξ).hasSum hsum
      have hre : HasSum (fun n ↦ (⟪ξ, supProj A B (f n) (hf n) ξ⟫_ℂ).re)
          (⟪ξ, supProj A B (⋃ n, f n) (MeasurableSet.iUnion hf) ξ⟫_ℂ).re :=
        Complex.reCLM.hasSum hinner
      have hsq_eq : ∀ (Δ : Set ℝ) (hΔ : MeasurableSet Δ),
          (⟪ξ, supProj A B Δ hΔ ξ⟫_ℂ).re = ‖supProj A B Δ hΔ ξ‖ ^ 2 := by
        intro Δ hΔ
        have hproj := isStarProjection_supProj A B Δ hΔ
        have hsymm : (supProj A B Δ hΔ : H →ₗ[ℂ] H).IsSymmetric :=
          (isSelfAdjoint_iff.mpr (isStarProjection_iff'.mp hproj).2).isSymmetric
        have hidem : supProj A B Δ hΔ (supProj A B Δ hΔ ξ) = supProj A B Δ hΔ ξ := by
          simpa [mul_apply_eq_comp] using congrArg (fun T : H →L[ℂ] H ↦ T ξ)
            (isStarProjection_iff'.mp hproj).1
        calc
          (⟪ξ, supProj A B Δ hΔ ξ⟫_ℂ).re =
              (⟪ξ, supProj A B Δ hΔ (supProj A B Δ hΔ ξ)⟫_ℂ).re := by rw [hidem]
          _ = (⟪supProj A B Δ hΔ ξ, supProj A B Δ hΔ ξ⟫_ℂ).re :=
            congrArg Complex.re (hsymm _ _).symm
          _ = ‖supProj A B Δ hΔ ξ‖ ^ 2 := by
            rw [norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_eq_complex_re]
      simp only [hsq_eq] at hre
      have htsum :
          ENNReal.ofReal (‖supProj A B (⋃ n, f n) (MeasurableSet.iUnion hf) ξ‖ ^ 2) =
            ∑' n, ENNReal.ofReal (‖supProj A B (f n) (hf n) ξ‖ ^ 2) := by
        rw [← hre.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hre.summable]
      have hconv : ∀ (Δ : Set ℝ) (hΔ : MeasurableSet Δ),
          ENNReal.ofReal (‖supProj A B Δ hΔ ξ‖ ^ 2) = ‖supProj A B Δ hΔ ξ‖ₑ ^ 2 := by
        intro Δ hΔ
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      simpa only [hconv] using htsum)
  diag_finite ξ := by
    refine ⟨?_⟩
    rw [Measure.ofMeasurable_apply _ MeasurableSet.univ, supProj_univ, one_apply_eq_self]
    exact ENNReal.pow_lt_top eNorm_lt_top
  inner_proj Δ hΔ ξ := by
    rw [Measure.ofMeasurable_apply _ hΔ, ENNReal.toReal_pow, toReal_eNorm, Complex.ofReal_pow]
    have hproj := isStarProjection_supProj A B Δ hΔ
    have hsymm : (supProj A B Δ hΔ : H →ₗ[ℂ] H).IsSymmetric :=
      (isSelfAdjoint_iff.mpr (isStarProjection_iff'.mp hproj).2).isSymmetric
    have hidem : supProj A B Δ hΔ (supProj A B Δ hΔ ξ) = supProj A B Δ hΔ ξ := by
      simpa [mul_apply_eq_comp] using congrArg (fun T : H →L[ℂ] H ↦ T ξ)
        (isStarProjection_iff'.mp hproj).1
    calc
      ⟪ξ, supProj A B Δ hΔ ξ⟫_ℂ =
          ⟪ξ, supProj A B Δ hΔ (supProj A B Δ hΔ ξ)⟫_ℂ := by rw [hidem]
      _ = ⟪supProj A B Δ hΔ ξ, supProj A B Δ hΔ ξ⟫_ℂ := (hsymm _ _).symm
      _ = (‖supProj A B Δ hΔ ξ‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K _
  proj_univ := supProj_univ A B
  proj_inter := supProj_inter h

/-- The projections of `supPVM h` agree definitionally with `supProj A B`. -/
@[simp]
theorem supPVM_proj {A B : selfAdjoint (H →L[ℂ] H)} (h : SpectralDisjointOffZero A B)
    (Δ : Set ℝ) (hΔ : MeasurableSet Δ) :
    (supPVM h).proj Δ hΔ = supProj A B Δ hΔ := rfl

/-! ### Bounded support of `supPVM` and its spectral integral -/

private theorem realSpectralPVM_proj_compl_Icc_eq_zero {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    {M : ℝ} (hM : ‖T‖ ≤ M) :
    (T.realSpectralPVM hT).proj (Icc (-M) M)ᶜ measurableSet_Icc.compl = 0 := by
  have := hT.isStarNormal
  rw [← TauCeti.ProjValMeasure.integral_indicator _ measurableSet_Icc.compl,
    T.integral_realSpectralPVM hT]
  have hcomp :
      TauCeti.BoundedBorelFunction.compStarAlgHom'
        (fun z : spectrum ℂ T ↦ (z : ℂ).re)
        (Complex.continuous_re.measurable.comp measurable_subtype_coe)
        (TauCeti.BoundedBorelFunction.indicator (Icc (-M) M)ᶜ measurableSet_Icc.compl 1) = 0 := by
    ext z
    simp only [TauCeti.BoundedBorelFunction.compStarAlgHom'_apply,
      TauCeti.BoundedBorelFunction.indicator_apply, TauCeti.BoundedBorelFunction.zero_apply]
    have hre : (z : ℂ) = ((z : ℂ).re : ℂ) := hT.mem_spectrum_eq_re z.2
    have hnorm : |(z : ℂ).re| ≤ M := by
      have h1 : ‖(z : ℂ)‖ ≤ ‖T‖ := by
        by_cases hH : Nontrivial H
        · have := hH
          exact spectrum.norm_le_norm_of_mem z.2
        · exfalso
          have : Subsingleton H := not_nontrivial_iff_subsingleton.mp hH
          have hemp : spectrum ℂ T = ∅ := spectrum.of_subsingleton T
          exact Set.notMem_empty (z : ℂ) (hemp ▸ z.2)
      rw [hre, Complex.norm_real, Real.norm_eq_abs] at h1
      exact h1.trans hM
    exact ite_eq_right (fun hmem ↦ (hmem (abs_le.mp hnorm)).elim)
  rw [hcomp, map_zero]

/-- For `M = max ‖A‖ ‖B‖`, `(supPVM h).proj ([-M, M]ᶜ) _ = 0`. -/
theorem supPVM_proj_compl_Icc_eq_zero {A B : selfAdjoint (H →L[ℂ] H)}
    (h : SpectralDisjointOffZero A B) :
    let M := max ‖(A : H →L[ℂ] H)‖ ‖(B : H →L[ℂ] H)‖
    (supPVM h).proj (Icc (-M) M)ᶜ measurableSet_Icc.compl = 0 := by
  intro M
  have hM_nonneg : 0 ≤ M := le_trans (norm_nonneg _) (le_max_left _ _)
  have h0_mem : (0 : ℝ) ∈ Icc (-M) M := ⟨neg_nonpos.mpr hM_nonneg, hM_nonneg⟩
  have h0_not : (0 : ℝ) ∉ (Icc (-M) M)ᶜ := notMem_compl_iff.mpr h0_mem
  rw [supPVM_proj, supProj_of_notMem_zero A B measurableSet_Icc.compl h0_not,
    realSpectralPVM_proj_compl_Icc_eq_zero (saOf' A) (le_max_left _ _),
    realSpectralPVM_proj_compl_Icc_eq_zero (saOf' B) (le_max_right _ _),
    projSup_zero_zero]

private theorem star_truncIdSymbol (M : ℝ) : star (truncIdSymbol M) = truncIdSymbol M := by
  ext t
  rw [TauCeti.BoundedBorelFunction.star_apply, truncIdSymbol_apply]
  split_ifs <;> simp

/-- The bounded self-adjoint observable `K = ∫_{-M}^M λ dE_λ` generated by `supPVM h` with
`M = max ‖A‖ ‖B‖`. -/
def supObservable (A B : selfAdjoint (H →L[ℂ] H)) (h : SpectralDisjointOffZero A B) :
    selfAdjoint (H →L[ℂ] H) :=
  ⟨(supPVM h).integral (truncIdSymbol (max ‖(A : H →L[ℂ] H)‖ ‖(B : H →L[ℂ] H)‖)),
    selfAdjoint.mem_iff.mpr (by
      rw [← map_star, star_truncIdSymbol])⟩

/-- Underlying operator of `supObservable A B h`. -/
theorem supObservable_coe_eq (A B : selfAdjoint (H →L[ℂ] H)) (h : SpectralDisjointOffZero A B) :
    (supObservable A B h : H →L[ℂ] H) =
      (supPVM h).integral (truncIdSymbol (max ‖(A : H →L[ℂ] H)‖ ‖(B : H →L[ℂ] H)‖)) := rfl

/-- The spectral measure `P^K` of `K = supObservable A B h` equals `supPVM h`. -/
theorem realSpectralPVM_supObservable (A B : selfAdjoint (H →L[ℂ] H))
    (h : SpectralDisjointOffZero A B) :
    (supObservable A B h : H →L[ℂ] H).realSpectralPVM (supObservable A B h).prop =
      supPVM h := by
  symm
  refine eq_realSpectralPVM_of_integral_resolvent_neg_I (supObservable A B h).prop ?_
  set r := TauCeti.ProjValMeasure.resolventSymbol (-Complex.I) (by simp)
  set M := max ‖(A : H →L[ℂ] H)‖ ‖(B : H →L[ℂ] H)‖
  set K := (supObservable A B h : H →L[ℂ] H)
  have h_inv :
      (supPVM h).integral r * ((-Complex.I) • (1 : H →L[ℂ] H) - K) = 1 := by
    have hK_eq : K = (supPVM h).integral (truncIdSymbol M) := rfl
    have hprod_eq :
        (supPVM h).integral r * ((-Complex.I) • (1 : H →L[ℂ] H) - K) =
          (supPVM h).integral (r * (algebraMap ℂ _ (-Complex.I) - truncIdSymbol M)) := by
      rw [hK_eq, map_mul, map_sub, Algebra.algebraMap_eq_smul_one, map_smul, map_one]
    rw [hprod_eq]
    have hae :
        ⇑(r * (algebraMap ℂ _ (-Complex.I) - truncIdSymbol M)) =ᶠ[(supPVM h).ae] ⇑(1 :
          TauCeti.BoundedBorelFunction ℝ) := by
      rw [Filter.EventuallyEq, TauCeti.ProjValMeasure.eventually_ae_iff]
      intro ξ
      rw [ae_iff]
      have hsub :
          {t : ℝ | ¬((r * (algebraMap ℂ _ (-Complex.I) - truncIdSymbol M)) t =
            (1 : TauCeti.BoundedBorelFunction ℝ) t)} ⊆ (Icc (-M) M)ᶜ := by
        intro t ht hmem
        apply ht
        simp only [TauCeti.BoundedBorelFunction.mul_apply, TauCeti.BoundedBorelFunction.sub_apply,
          TauCeti.BoundedBorelFunction.algebraMap_apply, truncIdSymbol_apply,
          TauCeti.BoundedBorelFunction.one_apply, hmem, ↓reduceIte]
        rw [TauCeti.ProjValMeasure.resolventSymbol_apply (-Complex.I) (by simp)]
        refine inv_mul_cancel₀ (G₀ := ℂ) ?_
        intro h0
        simpa using congrArg Complex.im h0
      refine measure_mono_null hsub ?_
      have h0_proj := supPVM_proj_compl_Icc_eq_zero h
      have hdiag0 : (((supPVM h).diag ξ) (Icc (-M) M)ᶜ).toReal = 0 := by
        have hinner := (supPVM h).inner_proj (Icc (-M) M)ᶜ measurableSet_Icc.compl ξ
        rw [h0_proj, zero_apply, inner_zero_right] at hinner
        exact Complex.ofReal_eq_zero.mp hinner.symm
      exact ((ENNReal.toReal_eq_zero_iff _).mp hdiag0).resolve_right
        (measure_ne_top _ _)
    rw [TauCeti.ProjValMeasure.integral_congr_ae (supPVM h) hae, map_one]
  calc
    (supPVM h).integral r =
        (supPVM h).integral r * 1 := (mul_one _).symm
    _ = (supPVM h).integral r * (((-Complex.I) • (1 : H →L[ℂ] H) - K) *
          (K.realSpectralPVM (supObservable A B h).prop).integral r) := by
      rw [neg_I_sub_mul_integral_resolvent_neg_I (supObservable A B h).prop]
    _ = ((supPVM h).integral r * ((-Complex.I) • (1 : H →L[ℂ] H) - K)) *
          (K.realSpectralPVM (supObservable A B h).prop).integral r := by
      rw [mul_assoc]
    _ = (K.realSpectralPVM (supObservable A B h).prop).integral r := by
      rw [h_inv, one_mul]

end HilbertSpace

end Papers.arxiv_0904_3954
