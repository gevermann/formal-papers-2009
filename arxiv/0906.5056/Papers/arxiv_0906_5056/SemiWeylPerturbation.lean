module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shifang Zhang, Huaijie Zhong, and Junde Wu, "Fredholm Perturbation of Spectra of 2x2 Upper
Triangular Matrix", arXiv:0906.5056 (v1), https://arxiv.org/abs/0906.5056.
Original paper copyright (c) 2009 the authors, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_0906_5056.Preliminaries

import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint

/-!
# Semi-Fredholm, Semi-Weyl, and One-Sided Spectral Perturbations of Upper Triangular Matrices

This module proves Lemmas 5–6 and Theorems 4–5 (together with the dual upper semi-Fredholm
identity) of Shifang Zhang, Huaijie Zhong, and Junde Wu,
*Fredholm Perturbation of Spectra of `2 × 2` Upper Triangular Matrix* (`arXiv:0906.5056v1`).

## Main declarations

- `Papers.«arxiv-0906.5056».nonCompact_upperTriangularOp_tfae_right`: Lemma 5 (7-way
  characterization of non-compactness of $B$ via upper semi-Weyl and upper semi-Fredholm
  completions).
- `Papers.«arxiv-0906.5056».nonCompact_upperTriangularOp_tfae_left`: Lemma 6 (7-way dual
  characterization of non-compactness of $A$ via lower semi-Weyl and lower semi-Fredholm
  completions).
- `Papers.«arxiv-0906.5056».iInter_lowerSemiFredholmSpectrum_upperTriangularOp`,
  `Papers.«arxiv-0906.5056».iInter_rightSpectrum_upperTriangularOp`,
  `Papers.«arxiv-0906.5056».iInter_lowerSemiWeylSpectrum_upperTriangularOp`:
  Theorem 4 (Fredholm perturbations of $\sigma_{\mathrm{SF}-}$, $\sigma_r$, and
  $\sigma_{\mathrm{sw}}$).
- `Papers.«arxiv-0906.5056».iInter_leftSpectrum_upperTriangularOp`,
  `Papers.«arxiv-0906.5056».iInter_upperSemiWeylSpectrum_upperTriangularOp`,
  `Papers.«arxiv-0906.5056».iInter_upperSemiFredholmSpectrum_upperTriangularOp`:
  Theorem 5 and its dual upper semi-Fredholm counterpart (Fredholm perturbations of $\sigma_l$,
  $\sigma_{\mathrm{aw}}$, and $\sigma_{\mathrm{SF}+}$).

## Source correspondence

`main.tex` (`arXiv:0906.5056v1`):
- Section 2, Lemma 5 (lines 407–441): `nonCompact_upperTriangularOp_tfae_right`.
- Section 2, Lemma 6 (lines 448–455): `nonCompact_upperTriangularOp_tfae_left`.
- Section 2, Theorem 4 (lines 463–548):
  `iInter_lowerSemiFredholmSpectrum_upperTriangularOp`,
  `iInter_rightSpectrum_upperTriangularOp`,
  `iInter_lowerSemiWeylSpectrum_upperTriangularOp`.
- Section 2, Theorem 5 (lines 554–557):
  `iInter_leftSpectrum_upperTriangularOp`,
  `iInter_upperSemiWeylSpectrum_upperTriangularOp`.
-/

open ContinuousLinearMap Filter Module Set Submodule TopologicalSpace Topology
open scoped ENNReal InnerProduct InnerProductSpace

namespace Papers.arxiv_0906_5056
public noncomputable section

section SemiWeylPerturbations

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [SeparableSpace K]

/-! ### 1. Separable Hilbert Helpers and Non-Compact Subspace Lower Bounds -/

private lemma separableSpace_withLpProd {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [SeparableSpace E] [SeparableSpace F] :
    SeparableSpace (WithLp 2 (E × F)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ E F).symm.surjective.denseRange.separableSpace
    (WithLp.prodContinuousLinearEquiv 2 ℂ E F).symm.continuous

private lemma not_finiteDimensional_of_orthonormal_nat {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {u : ℕ → V} (hu : Orthonormal ℂ u) : ¬ FiniteDimensional ℂ V := by
  intro hfin
  have hli := hu.linearIndependent
  have hle := hli.cardinal_lift_le_rank
  have hlt : Module.rank ℂ V < Cardinal.aleph0 := Module.rank_lt_aleph0 ℂ V
  have hlt' : Cardinal.lift.{0} (Module.rank ℂ V) < Cardinal.aleph0 := by simpa using hlt
  have hge : Cardinal.aleph0 ≤ Cardinal.lift.{0} (Module.rank ℂ V) := by simpa using hle
  exact hge.not_gt hlt'

private lemma toENat_rank_top_of_not_finite {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (hE : ¬ FiniteDimensional ℂ E) :
    Cardinal.toENat (Module.rank ℂ E) = ⊤ :=
  Cardinal.toENat_eq_top.mpr (not_lt.mp (by rwa [Module.rank_lt_aleph0_iff]))

private lemma exists_isInvertible_clm_of_infinite_separable (hH : ¬ FiniteDimensional ℂ H)
    (hK : ¬ FiniteDimensional ℂ K) :
    ∃ C : K →L[ℂ] H, C.IsInvertible := by
  have hrank : Cardinal.toENat (Module.rank ℂ K) = Cardinal.toENat (Module.rank ℂ H) := by
    rw [toENat_rank_top_of_not_finite hK, toENat_rank_top_of_not_finite hH]
  obtain ⟨U⟩ := nonempty_linearIsometryEquiv_of_toENat_rank_eq hrank
  exact ⟨(U.toContinuousLinearEquiv : K →L[ℂ] H), ⟨U.toContinuousLinearEquiv, rfl⟩⟩

private lemma exists_upperSemiFredholm_infDeficiency (hH : ¬ FiniteDimensional ℂ H) :
    ∃ A : H →L[ℂ] H, A.IsUpperSemiFredholm ∧ A.deficiency = ⊤ := by
  have hsep : SeparableSpace (lp (fun _ : ℕ × ℕ ↦ ℂ) 2) :=
    lp.separableSpace (by simp : (2 : ℝ≥0∞) ≠ ⊤)
  have hinf : ¬ FiniteDimensional ℂ (lp (fun _ : ℕ × ℕ ↦ ℂ) 2) :=
    fun h ↦ not_isFredholm_lpDoubleShift
      ((isFredholm_iff_isUpperSemiFredholm_and_isLowerSemiFredholm _).mpr
        ⟨isUpperSemiFredholm_lpDoubleShift,
          (isLowerSemiFredholm_iff_cofg_range _).mpr inferInstance⟩)
  have hrank : Cardinal.toENat (Module.rank ℂ H) =
      Cardinal.toENat (Module.rank ℂ (lp (fun _ : ℕ × ℕ ↦ ℂ) 2)) := by
    rw [toENat_rank_top_of_not_finite hH, toENat_rank_top_of_not_finite hinf]
  obtain ⟨U⟩ := nonempty_linearIsometryEquiv_of_toENat_rank_eq hrank
  let A : H →L[ℂ] H :=
    (U.symm.toContinuousLinearEquiv : lp (fun _ : ℕ × ℕ ↦ ℂ) 2 →L[ℂ] H) ∘L
      lpDoubleShift ∘L (U.toContinuousLinearEquiv : H →L[ℂ] lp (fun _ : ℕ × ℕ ↦ ℂ) 2)
  refine ⟨A, ?_, ?_⟩
  · exact (isUpperSemiFredholm_lpDoubleShift.comp_equiv
      U.toContinuousLinearEquiv).equiv_comp U.symm.toContinuousLinearEquiv
  · rw [deficiency_equiv_comp, deficiency_comp_equiv, deficiency_lpDoubleShift]

omit [CompleteSpace H] [SeparableSpace H] [CompleteSpace K] [SeparableSpace K] in
private lemma norm_sum_sq_of_pairwise_ortho {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type*} (s : Finset ι) (f : ι → V)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪f i, f j⟫_ℂ = 0) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ‖f i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hinner : ⟪f a, ∑ i ∈ t, f i⟫_ℂ = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun i hi ↦
        horth a (Finset.mem_insert_self a t) i (Finset.mem_insert_of_mem hi)
          (fun h ↦ ha (h ▸ hi))
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (f a) (∑ i ∈ t, f i) hinner
    have hih := ih fun i hi j hj hij ↦
      horth i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    rw [sq, sq]; rw [sq] at hih; linarith

omit [SeparableSpace K] in
private lemma exists_infinite_closed_split_bounded_below {B : K →L[ℂ] K}
    (hnc : ¬ IsCompactOperator B) :
    ∃ (δ : ℝ) (K₂ : Submodule ℂ K), 0 < δ ∧ IsClosed (K₂ : Set K) ∧
      ¬ FiniteDimensional ℂ K₂ ∧ ¬ FiniteDimensional ℂ K₂ᗮ ∧
      ∀ y : K₂, δ * ‖(y : K)‖ ≤ ‖B (y : K)‖ := by
  obtain ⟨δ, hδ, e, he_ortho, he_Bortho, he_ge⟩ :=
    exists_orthonormal_seq_pairwise_ortho_apply_of_not_isCompactOperator hnc
  let S : Submodule ℂ K := Submodule.span ℂ (Set.range fun n : ℕ ↦ e (2 * n))
  let K₂ : Submodule ℂ K := S.topologicalClosure
  have hK₂_closed : IsClosed (K₂ : Set K) := S.isClosed_topologicalClosure
  have hK₂_ortho : Orthonormal ℂ (fun n : ℕ ↦
      (⟨e (2 * n), Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)⟩ : K₂)) :=
    he_ortho.comp (fun n ↦ 2 * n) (fun a b h ↦ by dsimp at h; omega)
  have hK₂_inf : ¬ FiniteDimensional ℂ K₂ := not_finiteDimensional_of_orthonormal_nat hK₂_ortho
  have hmem_orth (n : ℕ) : e (2 * n + 1) ∈ K₂ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro x hx
    have hsub : S ≤ (Submodule.span ℂ {e (2 * n + 1)})ᗮ := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      change e (2 * j) ∈ (Submodule.span ℂ {e (2 * n + 1)})ᗮ
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      exact he_ortho.2 (by omega)
    have hcl : K₂ ≤ (Submodule.span ℂ {e (2 * n + 1)})ᗮ :=
      S.topologicalClosure_minimal hsub (Submodule.isClosed_orthogonal _)
    have h0 : ⟪e (2 * n + 1), x⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal_singleton_iff_inner_right (u := e (2 * n + 1)) (v := x)).mp
        (hcl hx)
    rw [← inner_conj_symm, h0, map_zero]
  have hK₁_ortho : Orthonormal ℂ (fun n : ℕ ↦ (⟨e (2 * n + 1), hmem_orth n⟩ : K₂ᗮ)) :=
    he_ortho.comp (fun n ↦ 2 * n + 1) (fun a b h ↦ by dsimp at h; omega)
  have hK₁_inf : ¬ FiniteDimensional ℂ K₂ᗮ := not_finiteDimensional_of_orthonormal_nat hK₁_ortho
  refine ⟨δ, K₂, hδ, hK₂_closed, hK₂_inf, hK₁_inf, fun y ↦ ?_⟩
  have hspan : (S : Set K) ⊆ {z : K | δ * ‖z‖ ≤ ‖B z‖} := by
    intro z hz
    change δ * ‖z‖ ≤ ‖B z‖
    rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hz
    obtain ⟨c, rfl⟩ := hz
    have hnorm_z : ‖∑ i ∈ c.support, c i • e (2 * i)‖ ^ 2 = ∑ i ∈ c.support, ‖c i‖ ^ 2 := by
      rw [norm_sum_sq_of_pairwise_ortho]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_smul, he_ortho.1 (2 * i), mul_one]
      · intro i _ j _ hij
        rw [inner_smul_left, inner_smul_right, he_ortho.2 (by omega), mul_zero, mul_zero]
    have hnorm_Bz : ‖B (∑ i ∈ c.support, c i • e (2 * i))‖ ^ 2 =
        ∑ i ∈ c.support, ‖c i‖ ^ 2 * ‖B (e (2 * i))‖ ^ 2 := by
      rw [map_sum, norm_sum_sq_of_pairwise_ortho]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, norm_smul, mul_pow]
      · intro i _ j _ hij
        rw [map_smul, map_smul, inner_smul_left, inner_smul_right,
          he_Bortho (by omega), mul_zero, mul_zero]
    have hsq : (δ * ‖∑ i ∈ c.support, c i • e (2 * i)‖) ^ 2 ≤
        ‖B (∑ i ∈ c.support, c i • e (2 * i))‖ ^ 2 := by
      rw [mul_pow, hnorm_z, hnorm_Bz, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [mul_comm (δ ^ 2)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le (he_ge (2 * i)) 2) (sq_nonneg _)
    have hsum_eq : ∑ i ∈ c.support, c i • e (2 * i) = c.sum fun i a ↦ a • e (2 * i) := rfl
    rw [← hsum_eq]
    nlinarith [norm_nonneg (B (∑ i ∈ c.support, c i • e (2 * i))),
      mul_nonneg hδ.le (norm_nonneg (∑ i ∈ c.support, c i • e (2 * i)))]
  exact closure_minimal hspan
    (isClosed_le (continuous_const.mul continuous_norm) (continuous_norm.comp B.continuous)) y.2

end SemiWeylPerturbations

section Lemma5Helpers

private def lemma5KerEquiv {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (K₂ : Submodule ℂ K) [CompleteSpace K₂] :
    K ≃L[ℂ] ↥K₂ᗮ × ↥K₂ :=
  K₂.orthogonalDecomposition.toContinuousLinearEquiv.trans <|
    (WithLp.prodContinuousLinearEquiv 2 ℂ ↥K₂ ↥K₂ᗮ).trans <|
      ContinuousLinearEquiv.prodComm ℂ ↥K₂ ↥K₂ᗮ

private lemma lemma5KerEquiv_decomp {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (K₂ : Submodule ℂ K) [CompleteSpace K₂] (k : K) :
    k = ((lemma5KerEquiv K₂ k).1 : K) + ((lemma5KerEquiv K₂ k).2 : K) := by
  have hdecomp := Submodule.starProjection_add_starProjection_orthogonal (K := K₂) k
  have h1 : ((lemma5KerEquiv K₂ k).1 : K) = K₂ᗮ.starProjection k := by
    simp [lemma5KerEquiv, Submodule.coe_orthogonalProjectionOnto_apply]
  have h2 : ((lemma5KerEquiv K₂ k).2 : K) = K₂.starProjection k := by
    simp [lemma5KerEquiv, Submodule.coe_orthogonalProjectionOnto_apply]
  rw [h1, h2, add_comm]
  exact hdecomp.symm

private def lemma5RangeEquiv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) (M : Submodule ℂ A.rangeᗮ)
    [CompleteSpace A.range] [CompleteSpace M] :
    H ≃L[ℂ] ↥M × (↥Mᗮ × ↥A.range) :=
  A.range.orthogonalDecomposition.toContinuousLinearEquiv.trans <|
    (WithLp.prodContinuousLinearEquiv 2 ℂ ↥A.range ↥A.rangeᗮ).trans <|
      (ContinuousLinearEquiv.prodComm ℂ ↥A.range ↥A.rangeᗮ).trans <|
        ((M.orthogonalDecomposition.toContinuousLinearEquiv.trans
          (WithLp.prodContinuousLinearEquiv 2 ℂ ↥M ↥Mᗮ)).prodCongr
          (ContinuousLinearEquiv.refl ℂ ↥A.range)).trans
          (LinearIsometryEquiv.prodAssoc ℂ ↥M ↥Mᗮ ↥A.range).toContinuousLinearEquiv

private lemma lemma5RangeEquiv_apply_mem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A : H →L[ℂ] H) (M : Submodule ℂ A.rangeᗮ)
    [CompleteSpace A.range] [CompleteSpace M] (u : A.range) :
    lemma5RangeEquiv A M (u : H) = (0, (0, u)) := by
  simp only [lemma5RangeEquiv, ContinuousLinearEquiv.trans_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    Submodule.orthogonalDecomposition_apply_of_mem, WithLp.prodContinuousLinearEquiv_apply,
    ContinuousLinearEquiv.prodComm_apply, Prod.swap_prod_mk,
    ContinuousLinearEquiv.prodCongr_apply, map_zero, ContinuousLinearEquiv.refl_apply]
  rfl

private def lemma5MidEquiv {K H : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K₂ : Submodule ℂ K} {A : H →L[ℂ] H} {M : Submodule ℂ A.rangeᗮ}
    (U₁ : ↥K₂ᗮ ≃ₗᵢ[ℂ] ↥M) (U₂ : ↥K₂ ≃ₗᵢ[ℂ] WithLp 2 (↥Mᗮ × ↥A.range)) :
    (↥K₂ᗮ × ↥K₂) ≃L[ℂ] (↥M × (↥Mᗮ × ↥A.range)) :=
  U₁.toContinuousLinearEquiv.prodCongr
    (U₂.toContinuousLinearEquiv.trans (WithLp.prodContinuousLinearEquiv 2 ℂ ↥Mᗮ ↥A.range))

private def lemma5Equiv {K H : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (K₂ : Submodule ℂ K) (A : H →L[ℂ] H) (M : Submodule ℂ A.rangeᗮ)
    [CompleteSpace K₂] [CompleteSpace A.range] [CompleteSpace M]
    (U₁ : ↥K₂ᗮ ≃ₗᵢ[ℂ] ↥M) (U₂ : ↥K₂ ≃ₗᵢ[ℂ] WithLp 2 (↥Mᗮ × ↥A.range)) :
    K ≃L[ℂ] H :=
  (lemma5KerEquiv K₂).trans ((lemma5MidEquiv U₁ U₂).trans (lemma5RangeEquiv A M).symm)

private lemma lemma5RangeEquiv_lemma5Equiv {K H : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (K₂ : Submodule ℂ K) (A : H →L[ℂ] H) (M : Submodule ℂ A.rangeᗮ)
    [CompleteSpace K₂] [CompleteSpace A.range] [CompleteSpace M]
    (U₁ : ↥K₂ᗮ ≃ₗᵢ[ℂ] ↥M) (U₂ : ↥K₂ ≃ₗᵢ[ℂ] WithLp 2 (↥Mᗮ × ↥A.range)) (k : K) :
    lemma5RangeEquiv A M ((lemma5Equiv K₂ A M U₁ U₂ : K →L[ℂ] H) k) =
      (U₁ (lemma5KerEquiv K₂ k).1,
        ((U₂ (lemma5KerEquiv K₂ k).2).fst, (U₂ (lemma5KerEquiv K₂ k).2).snd)) :=
  (lemma5RangeEquiv A M).apply_symm_apply _

private lemma lemma5_snd_eq_zero {K H : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : H →L[ℂ] H} {B : K →L[ℂ] K} {δ : ℝ} (hδ : 0 < δ)
    {K₂ : Submodule ℂ K} (hK₂_bound : ∀ y : K₂, δ * ‖(y : K)‖ ≤ ‖B (y : K)‖)
    {M : Submodule ℂ A.rangeᗮ} [CompleteSpace K₂] [CompleteSpace A.range] [CompleteSpace M]
    (U₁ : ↥K₂ᗮ ≃ₗᵢ[ℂ] ↥M) (U₂ : ↥K₂ ≃ₗᵢ[ℂ] WithLp 2 (↥Mᗮ × ↥A.range))
    {k : K} {h : H} {r : ↥M × (↥Mᗮ × ↥A.range)}
    (hr1 : r.1 = 0)
    (heq : A h + (lemma5Equiv K₂ A M U₁ U₂ : K →L[ℂ] H) k = (lemma5RangeEquiv A M).symm r)
    (hBk : B k = 0) :
    k = 0 ∧ lemma5RangeEquiv A M (A h) = r := by
  have hhf := congrArg (lemma5RangeEquiv A M) heq
  rw [map_add, lemma5RangeEquiv_apply_mem A M ⟨A h, LinearMap.mem_range_self _ h⟩,
    lemma5RangeEquiv_lemma5Equiv, (lemma5RangeEquiv A M).apply_symm_apply] at hhf
  have hfst : U₁ (lemma5KerEquiv K₂ k).1 = 0 := by
    have h1 := congrArg Prod.fst hhf
    simpa [hr1] using h1
  have h1_0 : (lemma5KerEquiv K₂ k).1 = 0 := U₁.injective (hfst.trans (map_zero U₁).symm)
  have hk_mem : k = ((lemma5KerEquiv K₂ k).2 : K) := by
    conv_lhs => rw [lemma5KerEquiv_decomp K₂ k]
    rw [h1_0, Submodule.coe_zero, zero_add]
  have hB2 : B ((lemma5KerEquiv K₂ k).2 : K) = 0 := by rw [← hk_mem]; exact hBk
  have h2_0 : (lemma5KerEquiv K₂ k).2 = 0 := by
    have hle := hK₂_bound (lemma5KerEquiv K₂ k).2
    rw [hB2, norm_zero] at hle
    have h0 : ‖((lemma5KerEquiv K₂ k).2 : K)‖ ≤ 0 := nonpos_of_mul_nonpos_right hle hδ
    exact Subtype.ext (norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _)))
  have hk0 : k = 0 := by rw [hk_mem, h2_0, Submodule.coe_zero]
  refine ⟨hk0, ?_⟩
  rw [hk0, map_zero, add_zero] at heq
  rw [heq, (lemma5RangeEquiv A M).apply_symm_apply]

private lemma lemma5_ker {K H : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : H →L[ℂ] H} {B : K →L[ℂ] K} {δ : ℝ} (hδ : 0 < δ)
    {K₂ : Submodule ℂ K} (hK₂_bound : ∀ y : K₂, δ * ‖(y : K)‖ ≤ ‖B (y : K)‖)
    {M : Submodule ℂ A.rangeᗮ} [CompleteSpace K₂] [CompleteSpace A.range] [CompleteSpace M]
    (U₁ : ↥K₂ᗮ ≃ₗᵢ[ℂ] ↥M) (U₂ : ↥K₂ ≃ₗᵢ[ℂ] WithLp 2 (↥Mᗮ × ↥A.range)) :
    (upperTriangularOp A B (lemma5Equiv K₂ A M U₁ U₂ : K →L[ℂ] H)).ker =
      (blockOp A 0 0 (ContinuousLinearMap.id ℂ K)).ker := by
  ext x
  simp only [LinearMap.mem_ker, coe_coe, upperTriangularOp_apply, blockOp_apply, zero_apply,
    add_zero, zero_add, id_apply]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hf : A x.fst + (lemma5Equiv K₂ A M U₁ U₂ : K →L[ℂ] H) x.snd =
        (lemma5RangeEquiv A M).symm (0 : ↥M × (↥Mᗮ × ↥A.range)) := by
      rw [map_zero]
      simpa using congrArg (fun p : WithLp 2 (H × K) ↦ p.fst) hx
    have hs : B x.snd = 0 := by
      simpa using congrArg (fun p : WithLp 2 (H × K) ↦ p.snd) hx
    have ⟨hx2_0, _⟩ := lemma5_snd_eq_zero hδ hK₂_bound U₁ U₂ (r := 0) rfl hf hs
    have hAx1 : A x.fst = 0 := by
      have hf0 : A x.fst + (lemma5Equiv K₂ A M U₁ U₂ : K →L[ℂ] H) x.snd = 0 := by
        rw [← map_zero (lemma5RangeEquiv A M).symm]; exact hf
      simpa [hx2_0] using hf0
    exact WithLp.ofLp_injective 2 (Prod.ext hAx1 hx2_0)
  · have hf : A x.fst = 0 := by
      simpa using congrArg (fun p : WithLp 2 (H × K) ↦ p.fst) hx
    have hs : x.snd = 0 := by
      simpa using congrArg (fun p : WithLp 2 (H × K) ↦ p.snd) hx
    exact WithLp.ofLp_injective 2 (Prod.ext (by simp [hf, hs]) (by simp [hs]))

private lemma lemma5_isClosed_range {K H : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : H →L[ℂ] H} {B : K →L[ℂ] K}
    (hA_closed : IsClosed (A.range : Set H)) {δ : ℝ} (hδ : 0 < δ)
    {K₂ : Submodule ℂ K} (hK₂_bound : ∀ y : K₂, δ * ‖(y : K)‖ ≤ ‖B (y : K)‖)
    {M : Submodule ℂ A.rangeᗮ} [CompleteSpace K₂] [CompleteSpace A.range] [CompleteSpace M]
    (U₁ : ↥K₂ᗮ ≃ₗᵢ[ℂ] ↥M) (U₂ : ↥K₂ ≃ₗᵢ[ℂ] WithLp 2 (↥Mᗮ × ↥A.range)) :
    IsClosed ((upperTriangularOp A B (lemma5Equiv K₂ A M U₁ U₂ : K →L[ℂ] H)).range :
      Set (WithLp 2 (H × K))) := by
  have hB_anti : AntilipschitzWith (Real.toNNReal δ⁻¹) (B.comp K₂.subtypeL) :=
    AntilipschitzWith.of_le_mul_dist fun x y ↦ by
      have h := hK₂_bound (x - y)
      simp only [dist_eq_norm, comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype]
      rw [Real.coe_toNNReal _ (inv_nonneg.mpr hδ.le), ← map_sub, ← Submodule.coe_sub]
      calc ‖((x - y : K₂) : K)‖ = δ⁻¹ * (δ * ‖((x - y : K₂) : K)‖) := by
            rw [← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul]
        _ ≤ δ⁻¹ * ‖B ((x - y : K₂) : K)‖ :=
            mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hδ.le)
  have hBK₂_closed : IsClosed (Set.range (B.comp K₂.subtypeL)) :=
    hB_anti.isClosed_range (B.comp K₂.subtypeL).uniformContinuous
  rw [← isSeqClosed_iff_isClosed]
  intro p z hp_mem hp_tend
  choose w hw using fun n ↦ hp_mem n
  have hp_fst : Tendsto (fun n ↦ (p n).fst) atTop (𝓝 z.fst) :=
    (WithLp.fstL 2 ℂ H K).continuous.continuousAt.tendsto.comp hp_tend
  have hp_snd : Tendsto (fun n ↦ (p n).snd) atTop (𝓝 z.snd) :=
    (WithLp.sndL 2 ℂ H K).continuous.continuousAt.tendsto.comp hp_tend
  have hw_fst (n : ℕ) :
      A (w n).fst + (lemma5Equiv K₂ A M U₁ U₂ : K →L[ℂ] H) (w n).snd = (p n).fst := by
    simpa using congrArg (fun q : WithLp 2 (H × K) ↦ q.fst) (hw n)
  have hw_snd (n : ℕ) : B (w n).snd = (p n).snd := by
    simpa using congrArg (fun q : WithLp 2 (H × K) ↦ q.snd) (hw n)
  have hcomp1 (n : ℕ) :
      U₁ (lemma5KerEquiv K₂ (w n).snd).1 = (lemma5RangeEquiv A M (p n).fst).1 := by
    have h := congrArg (fun x : H ↦ (lemma5RangeEquiv A M x).1) (hw_fst n)
    rw [map_add, lemma5RangeEquiv_apply_mem A M ⟨A (w n).fst, LinearMap.mem_range_self _ _⟩,
      lemma5RangeEquiv_lemma5Equiv] at h
    simpa using h
  let y₁_sub : ↥K₂ᗮ := U₁.symm (lemma5RangeEquiv A M z.fst).1
  have hy₁_tend :
      Tendsto (fun n ↦ ((lemma5KerEquiv K₂ (w n).snd).1 : K)) atTop (𝓝 (y₁_sub : K)) := by
    have h1 : Tendsto (fun n ↦ (lemma5RangeEquiv A M (p n).fst).1) atTop
        (𝓝 (lemma5RangeEquiv A M z.fst).1) :=
      ((continuous_fst.comp (lemma5RangeEquiv A M).continuous).continuousAt.tendsto).comp hp_fst
    have h2 : Tendsto (fun n ↦ (lemma5KerEquiv K₂ (w n).snd).1) atTop (𝓝 y₁_sub) := by
      have h' := (U₁.symm.continuous.continuousAt.tendsto).comp h1
      refine h'.congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      rw [← hcomp1 n, U₁.symm_apply_apply]
    exact continuous_subtype_val.continuousAt.tendsto.comp h2
  have hB_diff_tend : Tendsto (fun n ↦ B ((lemma5KerEquiv K₂ (w n).snd).2 : K)) atTop
      (𝓝 (z.snd - B (y₁_sub : K))) := by
    have hBy₁ :
        Tendsto (fun n ↦ B ((lemma5KerEquiv K₂ (w n).snd).1 : K)) atTop (𝓝 (B (y₁_sub : K))) :=
      B.continuous.continuousAt.tendsto.comp hy₁_tend
    have heq (n : ℕ) :
        B ((lemma5KerEquiv K₂ (w n).snd).2 : K) =
          (p n).snd - B ((lemma5KerEquiv K₂ (w n).snd).1 : K) := by
      have hd := congrArg B (lemma5KerEquiv_decomp K₂ (w n).snd)
      rw [map_add, hw_snd n] at hd
      rw [eq_sub_iff_add_eq']
      exact hd.symm
    refine (hp_snd.sub hBy₁).congr fun n ↦ (heq n).symm
  have hmem_BK₂ : z.snd - B (y₁_sub : K) ∈ Set.range (B.comp K₂.subtypeL) :=
    hBK₂_closed.mem_of_tendsto hB_diff_tend
      (Eventually.of_forall fun n ↦ ⟨(lemma5KerEquiv K₂ (w n).snd).2, rfl⟩)
  obtain ⟨y₂_sub, hy₂_eq⟩ := hmem_BK₂
  have hy₂_eq' : B (y₂_sub : K) = z.snd - B (y₁_sub : K) := hy₂_eq
  have hy₂_tend :
      Tendsto (fun n ↦ ((lemma5KerEquiv K₂ (w n).snd).2 : K)) atTop (𝓝 (y₂_sub : K)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hB_tend' :
        Tendsto (fun n ↦ B ((lemma5KerEquiv K₂ (w n).snd).2 : K)) atTop (𝓝 (B (y₂_sub : K))) := by
      rw [hy₂_eq']
      exact hB_diff_tend
    rw [Metric.tendsto_atTop] at hB_tend'
    obtain ⟨N, hN⟩ := hB_tend' (δ * ε) (mul_pos hδ hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdist := hN n hn
    rw [dist_eq_norm, ← map_sub] at hdist
    have hbound := hK₂_bound ((lemma5KerEquiv K₂ (w n).snd).2 - y₂_sub)
    rw [Submodule.coe_sub] at hbound
    rw [dist_eq_norm]
    nlinarith
  let y : K := (y₁_sub : K) + (y₂_sub : K)
  have hy_tend : Tendsto (fun n ↦ (w n).snd) atTop (𝓝 y) := by
    have heq (n : ℕ) : (w n).snd =
        ((lemma5KerEquiv K₂ (w n).snd).1 : K) + ((lemma5KerEquiv K₂ (w n).snd).2 : K) :=
      lemma5KerEquiv_decomp K₂ (w n).snd
    exact (hy₁_tend.add hy₂_tend).congr fun n ↦ (heq n).symm
  have hBy : B y = z.snd := by
    have h1 : B y = B (y₁_sub : K) + B (y₂_sub : K) := map_add B _ _
    rw [h1, hy₂_eq', add_sub_cancel]
  have hA_tend : Tendsto (fun n ↦ A (w n).fst) atTop
      (𝓝 (z.fst - (lemma5Equiv K₂ A M U₁ U₂ : K →L[ℂ] H) y)) := by
    have hCy : Tendsto (fun n ↦ (lemma5Equiv K₂ A M U₁ U₂ : K →L[ℂ] H) (w n).snd) atTop
        (𝓝 ((lemma5Equiv K₂ A M U₁ U₂ : K →L[ℂ] H) y)) :=
      (lemma5Equiv K₂ A M U₁ U₂ : K →L[ℂ] H).continuous.continuousAt.tendsto.comp hy_tend
    refine (hp_fst.sub hCy).congr fun n ↦ ?_
    rw [← hw_fst n, add_sub_cancel_right]
  have hmem_A : z.fst - (lemma5Equiv K₂ A M U₁ U₂ : K →L[ℂ] H) y ∈ (A.range : Set H) :=
    hA_closed.mem_of_tendsto hA_tend (Eventually.of_forall fun n ↦ ⟨(w n).fst, rfl⟩)
  obtain ⟨x, hx⟩ := hmem_A
  refine ⟨WithLp.toLp 2 (x, y), WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)⟩
  · simp only [coe_coe, upperTriangularOp_apply, WithLp.toLp_fst, WithLp.toLp_snd]
    have hx' : A x = z.fst - (lemma5Equiv K₂ A M U₁ U₂ : K →L[ℂ] H) y := hx
    rw [hx', sub_add_cancel]
    rfl
  · simp only [coe_coe, upperTriangularOp_apply, WithLp.toLp_snd]
    rw [hBy]
    rfl

private lemma lemma5_not_cofg_range {K H : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : H →L[ℂ] H} {B : K →L[ℂ] K} {δ : ℝ} (hδ : 0 < δ)
    {K₂ : Submodule ℂ K} (hK₂_bound : ∀ y : K₂, δ * ‖(y : K)‖ ≤ ‖B (y : K)‖)
    {M : Submodule ℂ A.rangeᗮ} (hM_orth_inf : ¬ FiniteDimensional ℂ Mᗮ)
    [CompleteSpace K₂] [CompleteSpace A.range] [CompleteSpace M]
    (U₁ : ↥K₂ᗮ ≃ₗᵢ[ℂ] ↥M) (U₂ : ↥K₂ ≃ₗᵢ[ℂ] WithLp 2 (↥Mᗮ × ↥A.range)) :
    ¬ (upperTriangularOp A B (lemma5Equiv K₂ A M U₁ U₂ : K →L[ℂ] H)).range.CoFG := by
  intro hcofg
  have : FiniteDimensional ℂ
      (WithLp 2 (H × K) ⧸
        (upperTriangularOp A B (lemma5Equiv K₂ A M U₁ U₂ : K →L[ℂ] H)).range) := hcofg
  let ins : ↥Mᗮ →ₗ[ℂ] ↥M × (↥Mᗮ × ↥A.range) :=
    { toFun := fun m ↦ (0, (m, 0))
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  let φ : ↥Mᗮ →ₗ[ℂ] WithLp 2 (H × K) ⧸
      (upperTriangularOp A B (lemma5Equiv K₂ A M U₁ U₂ : K →L[ℂ] H)).range :=
    (upperTriangularOp A B (lemma5Equiv K₂ A M U₁ U₂ : K →L[ℂ] H)).range.mkQ.comp
      ((WithLp.inlL 2 ℂ H K).toLinearMap.comp
        (((lemma5RangeEquiv A M).symm : ↥M × (↥Mᗮ × ↥A.range) →ₗ[ℂ] H).comp ins))
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro m hm
    have hmem : WithLp.toLp 2 ((lemma5RangeEquiv A M).symm (0, (m, 0)), (0 : K)) ∈
        (upperTriangularOp A B (lemma5Equiv K₂ A M U₁ U₂ : K →L[ℂ] H)).range :=
      (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp hm)
    obtain ⟨p, hp⟩ := hmem
    have hfst : A p.fst + (lemma5Equiv K₂ A M U₁ U₂ : K →L[ℂ] H) p.snd =
        (lemma5RangeEquiv A M).symm (0, (m, 0)) := by
      simpa using congrArg (fun q : WithLp 2 (H × K) ↦ q.fst) hp
    have hsnd : B p.snd = 0 := by
      simpa using congrArg (fun q : WithLp 2 (H × K) ↦ q.snd) hp
    have ⟨_, hAh⟩ := lemma5_snd_eq_zero hδ hK₂_bound U₁ U₂ (r := (0, (m, 0))) rfl hfst hsnd
    rw [lemma5RangeEquiv_apply_mem A M ⟨A p.fst, LinearMap.mem_range_self _ p.fst⟩] at hAh
    exact (congrArg (fun q : ↥M × (↥Mᗮ × ↥A.range) ↦ q.2.1) hAh).symm
  exact hM_orth_inf (FiniteDimensional.of_injective φ hinj)

end Lemma5Helpers

section SemiWeylPerturbations

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [SeparableSpace K]

/-! ### 2. Lemma 5 and Lemma 6 -/

private lemma lemma5_forward {A : H →L[ℂ] H} {B : K →L[ℂ] K}
    (hA_up : A.IsUpperSemiFredholm) (hA_def : A.deficiency = ⊤)
    (hB : ¬ IsCompactOperator B) :
    ∃ C : K →L[ℂ] H, C.IsInvertible ∧ (upperTriangularOp A B C).IsUpperSemiWeyl ∧
      (upperTriangularOp A B C).nullity = A.nullity := by
  obtain ⟨δ, K₂, hδ, hK₂_closed, hK₂_inf, hK₁_inf, hK₂_bound⟩ :=
    exists_infinite_closed_split_bounded_below hB
  have : CompleteSpace K₂ := hK₂_closed.completeSpace_coe
  have : CompleteSpace A.range := hA_up.isClosed_range.completeSpace_coe
  have hArange_orth_inf : ¬ FiniteDimensional ℂ A.rangeᗮ := by
    intro hfin
    have hlt : A.deficiency < ⊤ := by
      rw [deficiency_eq_toENat_rank_orthogonal_range A hA_up.isClosed_range, Cardinal.toENat_lt_top]
      exact Module.rank_lt_aleph0 ℂ A.rangeᗮ
    exact hlt.ne hA_def
  obtain ⟨M, hM_closed, hM_rank, hM_orth_inf⟩ :=
    exists_closed_submodule_toENat_rank_eq_and_infinite_orthogonal (𝕜 := ℂ) (E := A.rangeᗮ)
      hArange_orth_inf ⊤
  have hM_inf : ¬ FiniteDimensional ℂ M := by
    intro hfin
    have hlt : Cardinal.toENat (Module.rank ℂ M) < ⊤ :=
      Cardinal.toENat_lt_top.mpr (Module.rank_lt_aleph0 ℂ M)
    exact hlt.ne hM_rank
  have : CompleteSpace M := hM_closed.completeSpace_coe
  have : SeparableSpace (WithLp 2 (↥Mᗮ × ↥A.range)) := separableSpace_withLpProd
  have htail_inf : ¬ FiniteDimensional ℂ (WithLp 2 (↥Mᗮ × ↥A.range)) := by
    intro hfin
    let ι : ↥Mᗮ →ₗ[ℂ] WithLp 2 (↥Mᗮ × ↥A.range) :=
      (WithLp.inlL 2 ℂ ↥Mᗮ ↥A.range).toLinearMap
    have hinj : Function.Injective ι := fun x y h ↦
      congrArg WithLp.fst h
    exact hM_orth_inf (FiniteDimensional.of_injective ι hinj)
  have hrank1 : Cardinal.toENat (Module.rank ℂ ↥K₂ᗮ) = Cardinal.toENat (Module.rank ℂ ↥M) := by
    rw [toENat_rank_top_of_not_finite hK₁_inf, toENat_rank_top_of_not_finite hM_inf]
  have hrank2 : Cardinal.toENat (Module.rank ℂ ↥K₂) =
      Cardinal.toENat (Module.rank ℂ (WithLp 2 (↥Mᗮ × ↥A.range))) := by
    rw [toENat_rank_top_of_not_finite hK₂_inf, toENat_rank_top_of_not_finite htail_inf]
  obtain ⟨U₁⟩ := nonempty_linearIsometryEquiv_of_toENat_rank_eq hrank1
  obtain ⟨U₂⟩ := nonempty_linearIsometryEquiv_of_toENat_rank_eq hrank2
  let Cequiv : K ≃L[ℂ] H := lemma5Equiv K₂ A M U₁ U₂
  let C : K →L[ℂ] H := (Cequiv : K →L[ℂ] H)
  have hker := lemma5_ker hδ hK₂_bound U₁ U₂
  have hM_fin_ker : FiniteDimensional ℂ (upperTriangularOp A B C).ker := by
    have : FiniteDimensional ℂ A.ker := hA_up.finite_ker
    have : FiniteDimensional ℂ (blockOp A 0 0 (ContinuousLinearMap.id ℂ K)).ker := by
      rw [← nullity_lt_top_iff, nullity_blockOp_diag,
        (nullity_eq_zero_iff (ContinuousLinearMap.id ℂ K)).mpr (by simp), add_zero,
        nullity_lt_top_iff]
      exact hA_up.finite_ker
    rwa [hker]
  have hM_nul : (upperTriangularOp A B C).nullity = A.nullity := by
    have heq : (upperTriangularOp A B C).nullity =
        (blockOp A 0 0 (ContinuousLinearMap.id ℂ K)).nullity := by
      rw [nullity_def, nullity_def, LinearMap.nullity_def, LinearMap.nullity_def]
      exact congrArg (fun S : Submodule ℂ (WithLp 2 (H × K)) ↦ Cardinal.toENat (Module.rank ℂ S))
        hker
    rw [heq, nullity_blockOp_diag,
      (nullity_eq_zero_iff (ContinuousLinearMap.id ℂ K)).mpr (by simp), add_zero]
  have hM_closed := lemma5_isClosed_range hA_up.isClosed_range hδ hK₂_bound U₁ U₂
  have hM_not_cofg := lemma5_not_cofg_range hδ hK₂_bound hM_orth_inf U₁ U₂
  have hM_up : (upperTriangularOp A B C).IsUpperSemiFredholm :=
    .of_isClosed_range_of_finite_ker _ hM_closed hM_fin_ker
  have hM_ext : (upperTriangularOp A B C).extendedIndex = ⊥ :=
    (extendedIndex_eq_bot_iff _).mpr ⟨hM_fin_ker, hM_not_cofg⟩
  refine ⟨C, ⟨Cequiv, rfl⟩, ?_, hM_nul⟩
  exact (isUpperSemiWeyl_iff _).mpr ⟨hM_up, hM_ext ▸ bot_le⟩

/-- **Lemma 5**: for $B \in B(K)$ on infinite-dimensional complex separable Hilbert spaces $H$
and $K$, the following seven statements are equivalent:
1. $B$ is not compact;
2. for every $A \in \Phi_+(H)$ with $\beta(A) = \infty$, there exists $C \in G(K, H)$ with
   $M_C \in \Phi_+^-(H \oplus K)$ and $\alpha(M_C) = \alpha(A)$;
3. for every $A \in \Phi_+(H)$ with $\beta(A) = \infty$, there exists $C \in \Phi(K, H)$ with
   $M_C \in \Phi_+^-(H \oplus K)$ and $\alpha(M_C) = \alpha(A)$;
4. for every $A \in \Phi_+(H)$ with $\beta(A) = \infty$, there exists $C \in G(K, H)$ with
   $M_C \in \Phi_+^-(H \oplus K)$;
5. for every $A \in \Phi_+(H)$ with $\beta(A) = \infty$, there exists $C \in \Phi(K, H)$ with
   $M_C \in \Phi_+^-(H \oplus K)$;
6. for every $A \in \Phi_+(H)$ with $\beta(A) = \infty$, there exists $C \in G(K, H)$ with
   $M_C \in \Phi_+(H \oplus K)$;
7. for every $A \in \Phi_+(H)$ with $\beta(A) = \infty$, there exists $C \in \Phi(K, H)$ with
   $M_C \in \Phi_+(H \oplus K)$. -/
theorem nonCompact_upperTriangularOp_tfae_right (hH : ¬ FiniteDimensional ℂ H)
    (hK : ¬ FiniteDimensional ℂ K) (B : K →L[ℂ] K) :
    List.TFAE [
      ¬ IsCompactOperator B,
      ∀ A : H →L[ℂ] H, A.IsUpperSemiFredholm → A.deficiency = ⊤ →
        ∃ C : K →L[ℂ] H, C.IsInvertible ∧ (upperTriangularOp A B C).IsUpperSemiWeyl ∧
          (upperTriangularOp A B C).nullity = A.nullity,
      ∀ A : H →L[ℂ] H, A.IsUpperSemiFredholm → A.deficiency = ⊤ →
        ∃ C : K →L[ℂ] H, C.IsFredholm ∧ (upperTriangularOp A B C).IsUpperSemiWeyl ∧
          (upperTriangularOp A B C).nullity = A.nullity,
      ∀ A : H →L[ℂ] H, A.IsUpperSemiFredholm → A.deficiency = ⊤ →
        ∃ C : K →L[ℂ] H, C.IsInvertible ∧ (upperTriangularOp A B C).IsUpperSemiWeyl,
      ∀ A : H →L[ℂ] H, A.IsUpperSemiFredholm → A.deficiency = ⊤ →
        ∃ C : K →L[ℂ] H, C.IsFredholm ∧ (upperTriangularOp A B C).IsUpperSemiWeyl,
      ∀ A : H →L[ℂ] H, A.IsUpperSemiFredholm → A.deficiency = ⊤ →
        ∃ C : K →L[ℂ] H, C.IsInvertible ∧ (upperTriangularOp A B C).IsUpperSemiFredholm,
      ∀ A : H →L[ℂ] H, A.IsUpperSemiFredholm → A.deficiency = ⊤ →
        ∃ C : K →L[ℂ] H, C.IsFredholm ∧ (upperTriangularOp A B C).IsUpperSemiFredholm
    ] := by
  tfae_have 1 → 2 := fun hB _ hA_up hA_def ↦ lemma5_forward hA_up hA_def hB
  tfae_have 2 → 3 := fun h A hA_up hA_def ↦
    let ⟨C, hC, hW, hN⟩ := h A hA_up hA_def; ⟨C, hC.isFredholm, hW, hN⟩
  tfae_have 2 → 4 := fun h A hA_up hA_def ↦
    let ⟨C, hC, hW, _⟩ := h A hA_up hA_def; ⟨C, hC, hW⟩
  tfae_have 3 → 5 := fun h A hA_up hA_def ↦
    let ⟨C, hC, hW, _⟩ := h A hA_up hA_def; ⟨C, hC, hW⟩
  tfae_have 4 → 5 := fun h A hA_up hA_def ↦
    let ⟨C, hC, hW⟩ := h A hA_up hA_def; ⟨C, hC.isFredholm, hW⟩
  tfae_have 4 → 6 := fun h A hA_up hA_def ↦
    let ⟨C, hC, hW⟩ := h A hA_up hA_def; ⟨C, hC, hW.isUpperSemiFredholm⟩
  tfae_have 5 → 7 := fun h A hA_up hA_def ↦
    let ⟨C, hC, hW⟩ := h A hA_up hA_def; ⟨C, hC, hW.isUpperSemiFredholm⟩
  tfae_have 6 → 7 := fun h A hA_up hA_def ↦
    let ⟨C, hC, hU⟩ := h A hA_up hA_def; ⟨C, hC.isFredholm, hU⟩
  tfae_have 7 → 1 := by
    intro h7 hB_comp
    obtain ⟨A, hA_up, hA_def⟩ := exists_upperSemiFredholm_infDeficiency hH
    obtain ⟨C, hC_fred, hM_up⟩ := h7 A hA_up hA_def
    exact not_isSemiFredholm_upperTriangularOp_of_isCompactOperator_right hH hK A hB_comp
      hC_fred hM_up.isSemiFredholm
  tfae_finish

omit [SeparableSpace H] [SeparableSpace K] in
private lemma isLowerSemiFredholm_upperTriangularOp_iff_adjoint {A : H →L[ℂ] H}
    {B : K →L[ℂ] K} {C : K →L[ℂ] H} :
    (upperTriangularOp A B C).IsLowerSemiFredholm ↔
      (upperTriangularOp (B†) (A†) (C†)).IsUpperSemiFredholm := by
  rw [← isUpperSemiFredholm_adjoint_iff, ← adjoint_upperTriangularOp_conj]
  refine ⟨fun h ↦ (h.comp_equiv _).equiv_comp _, fun h ↦ ?_⟩
  have h' := (h.equiv_comp (prodL2Swap ℂ H K).symm.toContinuousLinearEquiv).comp_equiv
    (prodL2Swap ℂ H K).toContinuousLinearEquiv
  convert h' using 1
  ext x; rfl

omit [SeparableSpace H] [SeparableSpace K] in
private lemma isLowerSemiWeyl_upperTriangularOp_iff_adjoint {A : H →L[ℂ] H}
    {B : K →L[ℂ] K} {C : K →L[ℂ] H} :
    (upperTriangularOp A B C).IsLowerSemiWeyl ↔
      (upperTriangularOp (B†) (A†) (C†)).IsUpperSemiWeyl := by
  rw [← isUpperSemiWeyl_adjoint_iff, ← adjoint_upperTriangularOp_conj]
  refine ⟨fun h ↦ (h.comp_equiv _).equiv_comp _, fun h ↦ ?_⟩
  have h' := (h.equiv_comp (prodL2Swap ℂ H K).symm.toContinuousLinearEquiv).comp_equiv
    (prodL2Swap ℂ H K).toContinuousLinearEquiv
  convert h' using 1
  ext x; rfl

omit [SeparableSpace H] [SeparableSpace K] in
private lemma deficiency_upperTriangularOp_eq_nullity_adjoint {A : H →L[ℂ] H}
    {B : K →L[ℂ] K} {C : K →L[ℂ] H}
    (hclosed : IsClosed ((upperTriangularOp A B C).range : Set (WithLp 2 (H × K)))) :
    (upperTriangularOp A B C).deficiency =
      (upperTriangularOp (B†) (A†) (C†)).nullity := by
  rw [← nullity_adjoint_eq_deficiency _ hclosed, ← adjoint_upperTriangularOp_conj,
    nullity_equiv_comp, nullity_comp_equiv]

/-- **Lemma 6**: for $A \in B(H)$ on infinite-dimensional complex separable Hilbert spaces $H$
and $K$, the following seven statements are equivalent:
1. $A$ is not compact;
2. for every $B \in \Phi_-(K)$ with $\alpha(B) = \infty$, there exists $C \in G(K, H)$ with
   $M_C \in \Phi_-^+(H \oplus K)$ and $\beta(M_C) = \beta(B)$;
3. for every $B \in \Phi_-(K)$ with $\alpha(B) = \infty$, there exists $C \in \Phi(K, H)$ with
   $M_C \in \Phi_-^+(H \oplus K)$ and $\beta(M_C) = \beta(B)$;
4. for every $B \in \Phi_-(K)$ with $\alpha(B) = \infty$, there exists $C \in G(K, H)$ with
   $M_C \in \Phi_-^+(H \oplus K)$;
5. for every $B \in \Phi_-(K)$ with $\alpha(B) = \infty$, there exists $C \in \Phi(K, H)$ with
   $M_C \in \Phi_-^+(H \oplus K)$;
6. for every $B \in \Phi_-(K)$ with $\alpha(B) = \infty$, there exists $C \in G(K, H)$ with
   $M_C \in \Phi_-(H \oplus K)$;
7. for every $B \in \Phi_-(K)$ with $\alpha(B) = \infty$, there exists $C \in \Phi(K, H)$ with
   $M_C \in \Phi_-(H \oplus K)$. -/
theorem nonCompact_upperTriangularOp_tfae_left (hH : ¬ FiniteDimensional ℂ H)
    (hK : ¬ FiniteDimensional ℂ K) (A : H →L[ℂ] H) :
    List.TFAE [
      ¬ IsCompactOperator A,
      ∀ B : K →L[ℂ] K, B.IsLowerSemiFredholm → B.nullity = ⊤ →
        ∃ C : K →L[ℂ] H, C.IsInvertible ∧ (upperTriangularOp A B C).IsLowerSemiWeyl ∧
          (upperTriangularOp A B C).deficiency = B.deficiency,
      ∀ B : K →L[ℂ] K, B.IsLowerSemiFredholm → B.nullity = ⊤ →
        ∃ C : K →L[ℂ] H, C.IsFredholm ∧ (upperTriangularOp A B C).IsLowerSemiWeyl ∧
          (upperTriangularOp A B C).deficiency = B.deficiency,
      ∀ B : K →L[ℂ] K, B.IsLowerSemiFredholm → B.nullity = ⊤ →
        ∃ C : K →L[ℂ] H, C.IsInvertible ∧ (upperTriangularOp A B C).IsLowerSemiWeyl,
      ∀ B : K →L[ℂ] K, B.IsLowerSemiFredholm → B.nullity = ⊤ →
        ∃ C : K →L[ℂ] H, C.IsFredholm ∧ (upperTriangularOp A B C).IsLowerSemiWeyl,
      ∀ B : K →L[ℂ] K, B.IsLowerSemiFredholm → B.nullity = ⊤ →
        ∃ C : K →L[ℂ] H, C.IsInvertible ∧ (upperTriangularOp A B C).IsLowerSemiFredholm,
      ∀ B : K →L[ℂ] K, B.IsLowerSemiFredholm → B.nullity = ⊤ →
        ∃ C : K →L[ℂ] H, C.IsFredholm ∧ (upperTriangularOp A B C).IsLowerSemiFredholm
    ] := by
  have htfae := nonCompact_upperTriangularOp_tfae_right hK hH (A†)
  tfae_have 1 → 2 := by
    intro hA B hB_low hB_nul
    have hA' : ¬ IsCompactOperator (A†) := by rwa [isCompactOperator_adjoint_iff]
    have hB'_up : (B†).IsUpperSemiFredholm := (isUpperSemiFredholm_adjoint_iff B).mpr hB_low
    have hB'_def : (B†).deficiency = ⊤ := by
      rw [deficiency_adjoint_eq_nullity B hB_low.isClosed_range, hB_nul]
    have h12 := htfae.out 1 2
    obtain ⟨Q', hQ'_inv, hM'_w, hM'_nul⟩ := h12.mp hA' (B†) hB'_up hB'_def
    have hQ_inv : (Q'†).IsInvertible := isInvertible_adjoint_iff.mpr hQ'_inv
    have hM_w : (upperTriangularOp A B (Q'†)).IsLowerSemiWeyl := by
      rw [isLowerSemiWeyl_upperTriangularOp_iff_adjoint, adjoint_adjoint]
      exact hM'_w
    have hM_def : (upperTriangularOp A B (Q'†)).deficiency = B.deficiency := by
      rw [deficiency_upperTriangularOp_eq_nullity_adjoint hM_w.isLowerSemiFredholm.isClosed_range,
        adjoint_adjoint, hM'_nul, nullity_adjoint_eq_deficiency B hB_low.isClosed_range]
    exact ⟨Q'†, hQ_inv, hM_w, hM_def⟩
  tfae_have 2 → 3 := fun h B hB_low hB_nul ↦
    let ⟨C, hC, hW, hD⟩ := h B hB_low hB_nul; ⟨C, hC.isFredholm, hW, hD⟩
  tfae_have 2 → 4 := fun h B hB_low hB_nul ↦
    let ⟨C, hC, hW, _⟩ := h B hB_low hB_nul; ⟨C, hC, hW⟩
  tfae_have 3 → 5 := fun h B hB_low hB_nul ↦
    let ⟨C, hC, hW, _⟩ := h B hB_low hB_nul; ⟨C, hC, hW⟩
  tfae_have 4 → 5 := fun h B hB_low hB_nul ↦
    let ⟨C, hC, hW⟩ := h B hB_low hB_nul; ⟨C, hC.isFredholm, hW⟩
  tfae_have 4 → 6 := fun h B hB_low hB_nul ↦
    let ⟨C, hC, hW⟩ := h B hB_low hB_nul; ⟨C, hC, hW.isLowerSemiFredholm⟩
  tfae_have 5 → 7 := fun h B hB_low hB_nul ↦
    let ⟨C, hC, hW⟩ := h B hB_low hB_nul; ⟨C, hC, hW.isLowerSemiFredholm⟩
  tfae_have 6 → 7 := fun h B hB_low hB_nul ↦
    let ⟨C, hC, hL⟩ := h B hB_low hB_nul; ⟨C, hC.isFredholm, hL⟩
  tfae_have 7 → 1 := by
    intro h7
    have h7' : ∀ B' : K →L[ℂ] K, B'.IsUpperSemiFredholm → B'.deficiency = ⊤ →
        ∃ Q' : H →L[ℂ] K, Q'.IsFredholm ∧ (upperTriangularOp B' (A†) Q').IsUpperSemiFredholm := by
      intro B' hB'_up hB'_def
      have hB_low : (B'†).IsLowerSemiFredholm := (isLowerSemiFredholm_adjoint_iff B').mpr hB'_up
      have hB_nul : (B'†).nullity = ⊤ := by
        rw [nullity_adjoint_eq_deficiency B' hB'_up.isClosed_range, hB'_def]
      obtain ⟨C, hC_fred, hM_low⟩ := h7 (B'†) hB_low hB_nul
      refine ⟨C†, hC_fred.adjoint, ?_⟩
      simpa [adjoint_adjoint] using isLowerSemiFredholm_upperTriangularOp_iff_adjoint.mp hM_low
    have hA' := (htfae.out 7 1).mp h7'
    rwa [isCompactOperator_adjoint_iff] at hA'
  tfae_finish

/-! ### 3. Theorem 4: Perturbations of Lower Semi-Fredholm, Right, and Lower Semi-Weyl Spectra -/

omit [SeparableSpace K] in
private lemma isFredholm_of_isLowerSemiFredholm_of_nullity_ne_top {B : K →L[ℂ] K}
    (hB_low : B.IsLowerSemiFredholm) (hB_nul : B.nullity ≠ ⊤) : B.IsFredholm :=
  (isFredholm_iff_isUpperSemiFredholm_and_isLowerSemiFredholm B).mpr
    ⟨(isUpperSemiFredholm_iff_isClosed_range_and_finite_ker B).mpr
      ⟨hB_low.isClosed_range, (nullity_lt_top_iff B).mp (lt_top_iff_ne_top.mpr hB_nul)⟩,
      hB_low⟩

/-- **Theorem 4 (case $\sigma_{\mathrm{SF}-}$)**: for $(A, B) \in B(H) \times B(K)$ on
infinite-dimensional complex separable Hilbert spaces $H$ and $K$,
$$\bigcap_{C \in \Phi(K, H)} \sigma_{\mathrm{SF}-}(M_C)
= \left(\bigcap_{C \in B(K, H)} \sigma_{\mathrm{SF}-}(M_C)\right) \cup
\{\lambda \in \mathbb{C} : A - \lambda \text{ is compact}\}.$$ -/
theorem iInter_lowerSemiFredholmSpectrum_upperTriangularOp (hH : ¬ FiniteDimensional ℂ H)
    (hK : ¬ FiniteDimensional ℂ K) (A : H →L[ℂ] H) (B : K →L[ℂ] K) :
    (⋂ C : {C : K →L[ℂ] H // C.IsFredholm},
        lowerSemiFredholmSpectrum ℂ (upperTriangularOp A B C.1)) =
      (⋂ C : K →L[ℂ] H, lowerSemiFredholmSpectrum ℂ (upperTriangularOp A B C)) ∪
        {μ : ℂ | IsCompactOperator (A - μ • (1 : H →L[ℂ] H))} := by
  ext μ
  simp only [Set.mem_iInter, Set.mem_union, mem_lowerSemiFredholmSpectrum_iff,
    upperTriangularOp_sub_smul_one, Subtype.forall, Set.mem_ofPred_eq]
  set A' := A - μ • (1 : H →L[ℂ] H)
  set B' := B - μ • (1 : K →L[ℂ] K)
  refine ⟨fun h ↦ ?_, fun h C hC_fred hM_low ↦ ?_⟩
  · by_cases hA'_comp : IsCompactOperator A'
    · exact Or.inr hA'_comp
    · refine Or.inl fun C₀ hC₀ ↦ ?_
      have hB'_low : B'.IsLowerSemiFredholm :=
        isLowerSemiFredholm_right_of_upperTriangularOp hC₀
      by_cases hB'_nul : B'.nullity = ⊤
      · have htfae := (nonCompact_upperTriangularOp_tfae_left hH hK A').out 1 7
        obtain ⟨C, hC_fred, hM_low⟩ := htfae.mp hA'_comp B' hB'_low hB'_nul
        exact h C hC_fred hM_low
      · have hB'_fred : B'.IsFredholm :=
          isFredholm_of_isLowerSemiFredholm_of_nullity_ne_top hB'_low hB'_nul
        have hA'_low : A'.IsLowerSemiFredholm :=
          (isLowerSemiFredholm_upperTriangularOp_iff_left_of_isFredholm_right A' hB'_fred C₀).mp
            hC₀
        obtain ⟨C, hC_inv⟩ := exists_isInvertible_clm_of_infinite_separable hH hK
        exact h C hC_inv.isFredholm
          ((isLowerSemiFredholm_upperTriangularOp_iff_left_of_isFredholm_right A' hB'_fred C).mpr
            hA'_low)
  · rcases h with h | hA'_comp
    · exact h C hM_low
    · exact not_isSemiFredholm_upperTriangularOp_of_isCompactOperator_left hH hK hA'_comp B'
        hC_fred hM_low.isSemiFredholm

end SemiWeylPerturbations

section RightSpecHelpers

private def rightSpecKerEquiv {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (B' : K →L[ℂ] K) (K₂ : Submodule ℂ B'.ker)
    [CompleteSpace B'.ker] [CompleteSpace K₂] :
    K ≃L[ℂ] ↥K₂ × (↥K₂ᗮ × ↥B'.kerᗮ) :=
  (B'.ker.orthogonalDecomposition.toContinuousLinearEquiv.trans
    (WithLp.prodContinuousLinearEquiv 2 ℂ ↥B'.ker ↥B'.kerᗮ)).trans <|
    ((K₂.orthogonalDecomposition.toContinuousLinearEquiv.trans
      (WithLp.prodContinuousLinearEquiv 2 ℂ ↥K₂ ↥K₂ᗮ)).prodCongr
      (ContinuousLinearEquiv.refl ℂ ↥B'.kerᗮ)).trans
      (LinearIsometryEquiv.prodAssoc ℂ ↥K₂ ↥K₂ᗮ ↥B'.kerᗮ).toContinuousLinearEquiv

private def rightSpecRangeEquiv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A' : H →L[ℂ] H) [CompleteSpace A'.range] :
    H ≃L[ℂ] ↥A'.rangeᗮ × ↥A'.range :=
  (A'.range.orthogonalDecomposition.toContinuousLinearEquiv.trans
    (WithLp.prodContinuousLinearEquiv 2 ℂ ↥A'.range ↥A'.rangeᗮ)).trans <|
    ContinuousLinearEquiv.prodComm ℂ ↥A'.range ↥A'.rangeᗮ

private def rightSpecMidEquiv {K H : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {B' : K →L[ℂ] K} {K₂ : Submodule ℂ B'.ker} {A' : H →L[ℂ] H}
    (U₂ : ↥K₂ ≃ₗᵢ[ℂ] ↥A'.rangeᗮ)
    (U₁ : WithLp 2 (↥K₂ᗮ × ↥B'.kerᗮ) ≃ₗᵢ[ℂ] ↥A'.range) :
    (↥K₂ × (↥K₂ᗮ × ↥B'.kerᗮ)) ≃L[ℂ] (↥A'.rangeᗮ × ↥A'.range) :=
  U₂.toContinuousLinearEquiv.prodCongr
    ((WithLp.prodContinuousLinearEquiv 2 ℂ ↥K₂ᗮ ↥B'.kerᗮ).symm.trans U₁.toContinuousLinearEquiv)

private def rightSpecEquiv {K H : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B' : K →L[ℂ] K) (K₂ : Submodule ℂ B'.ker) (A' : H →L[ℂ] H)
    [CompleteSpace B'.ker] [CompleteSpace K₂] [CompleteSpace A'.range]
    (U₂ : ↥K₂ ≃ₗᵢ[ℂ] ↥A'.rangeᗮ)
    (U₁ : WithLp 2 (↥K₂ᗮ × ↥B'.kerᗮ) ≃ₗᵢ[ℂ] ↥A'.range) :
    K ≃L[ℂ] H :=
  (rightSpecKerEquiv B' K₂).trans ((rightSpecMidEquiv U₂ U₁).trans (rightSpecRangeEquiv A').symm)

private lemma rightSpecRangeEquiv_rightSpecEquiv {K H : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B' : K →L[ℂ] K) (K₂ : Submodule ℂ B'.ker) (A' : H →L[ℂ] H)
    [CompleteSpace B'.ker] [CompleteSpace K₂] [CompleteSpace A'.range]
    (U₂ : ↥K₂ ≃ₗᵢ[ℂ] ↥A'.rangeᗮ)
    (U₁ : WithLp 2 (↥K₂ᗮ × ↥B'.kerᗮ) ≃ₗᵢ[ℂ] ↥A'.range) (k : K) :
    rightSpecRangeEquiv A' (rightSpecEquiv B' K₂ A' U₂ U₁ k) =
      rightSpecMidEquiv U₂ U₁ (rightSpecKerEquiv B' K₂ k) :=
  (rightSpecRangeEquiv A').apply_symm_apply _

private lemma rightSpecEquiv_surjective {K H : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A' : H →L[ℂ] H} {B' : K →L[ℂ] K} (hB'_r : B'.IsRightInvertible)
    (K₂ : Submodule ℂ B'.ker) [CompleteSpace B'.ker] [CompleteSpace K₂] [CompleteSpace A'.range]
    (U₂ : ↥K₂ ≃ₗᵢ[ℂ] ↥A'.rangeᗮ)
    (U₁ : WithLp 2 (↥K₂ᗮ × ↥B'.kerᗮ) ≃ₗᵢ[ℂ] ↥A'.range) :
    Function.Surjective
      (upperTriangularOp A' B' (rightSpecEquiv B' K₂ A' U₂ U₁ : K →L[ℂ] H)) := by
  let Qequiv := rightSpecEquiv B' K₂ A' U₂ U₁
  let Q : K →L[ℂ] H := (Qequiv : K →L[ℂ] H)
  intro z
  obtain ⟨k₃', hk₃'⟩ := hB'_r.surjective z.snd
  let k₃ : B'.kerᗮ := B'.kerᗮ.orthogonalProjectionOnto k₃'
  have hBk₃ : B' (k₃ : K) = z.snd := by
    have hdecomp := Submodule.starProjection_add_starProjection_orthogonal (K := B'.ker) k₃'
    have hk_ker : B' (B'.ker.starProjection k₃') = 0 :=
      LinearMap.mem_ker.mp (Submodule.starProjection_apply_mem B'.ker k₃')
    have hk_orth : (k₃ : K) = B'.kerᗮ.starProjection k₃' :=
      Submodule.coe_orthogonalProjectionOnto_apply _ _
    have hBdecomp := congrArg B' hdecomp
    rw [map_add, hk_ker, zero_add, ← hk_orth, hk₃'] at hBdecomp
    exact hBdecomp
  let u : H := z.fst - Q (k₃ : K)
  let u₂ : A'.rangeᗮ := A'.rangeᗮ.orthogonalProjectionOnto u
  let u₁ : A'.range := A'.range.orthogonalProjectionOnto u
  have hu_split : (u₁ : H) + (u₂ : H) = u := by
    rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_orthogonalProjectionOnto_apply]
    exact Submodule.starProjection_add_starProjection_orthogonal u
  obtain ⟨x, hx⟩ := u₁.2
  let k₂ : K₂ := U₂.symm u₂
  let k₂K : K := ((k₂ : B'.ker) : K)
  have hBk₂ : B' k₂K = 0 := (k₂ : B'.ker).2
  have hQk₂ : Q k₂K = (u₂ : H) := by
    have heK_k₂ : rightSpecKerEquiv B' K₂ k₂K = (k₂, (0, 0)) := by
      have h1 : B'.ker.orthogonalDecomposition k₂K = WithLp.toLp 2 ((k₂ : B'.ker), 0) :=
        Submodule.orthogonalDecomposition_apply_of_mem B'.ker (k₂ : B'.ker)
      have h2 : K₂.orthogonalDecomposition (k₂ : B'.ker) = WithLp.toLp 2 (k₂, 0) :=
        Submodule.orthogonalDecomposition_apply_of_mem K₂ k₂
      simp only [rightSpecKerEquiv, ContinuousLinearEquiv.trans_apply,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, h1,
        WithLp.prodContinuousLinearEquiv_apply,
        ContinuousLinearEquiv.prodCongr_apply, h2, ContinuousLinearEquiv.refl_apply,
        LinearIsometryEquiv.coe_prodAssoc, Equiv.prodAssoc_apply]
    have heH_u₂ : rightSpecRangeEquiv A' (u₂ : H) = (u₂, 0) := by
      have h' : A'.range.orthogonalDecomposition (u₂ : H) = WithLp.toLp 2 (0, u₂) :=
        Submodule.orthogonalDecomposition_apply_of_mem_orthogonal A'.range u₂
      simp only [rightSpecRangeEquiv, ContinuousLinearEquiv.trans_apply,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, h',
        WithLp.prodContinuousLinearEquiv_apply,
        ContinuousLinearEquiv.prodComm_apply, Prod.swap_prod_mk]
    have hmid : rightSpecMidEquiv U₂ U₁ (k₂, (0, 0)) = (U₂ k₂, 0) := by
      simp [rightSpecMidEquiv]
    apply (rightSpecRangeEquiv A').injective
    change rightSpecRangeEquiv A' (Qequiv k₂K) = rightSpecRangeEquiv A' (u₂ : H)
    rw [rightSpecRangeEquiv_rightSpecEquiv, heK_k₂, hmid, heH_u₂, U₂.apply_symm_apply]
  refine ⟨WithLp.toLp 2 (x, k₂K + (k₃ : K)), WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)⟩
  · have hAx : A' x = (u₁ : H) := hx
    simp only [upperTriangularOp_apply, WithLp.toLp_fst, WithLp.toLp_snd]
    rw [map_add, hQk₂, hAx, ← add_assoc, hu_split, sub_add_cancel]
    rfl
  · simp only [upperTriangularOp_apply, WithLp.toLp_snd]
    rw [map_add, hBk₂, zero_add, hBk₃]
    rfl

end RightSpecHelpers

section SemiWeylPerturbations

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [SeparableSpace K]

/-- **Theorem 4 (case $\sigma_r$)**: for $(A, B) \in B(H) \times B(K)$ on infinite-dimensional
complex separable Hilbert spaces $H$ and $K$,
$$\bigcap_{C \in \Phi(K, H)} \sigma_r(M_C)
= \left(\bigcap_{C \in B(K, H)} \sigma_r(M_C)\right) \cup
\{\lambda \in \mathbb{C} : A - \lambda \text{ is compact}\}.$$ -/
theorem iInter_rightSpectrum_upperTriangularOp (hH : ¬ FiniteDimensional ℂ H)
    (hK : ¬ FiniteDimensional ℂ K) (A : H →L[ℂ] H) (B : K →L[ℂ] K) :
    (⋂ C : {C : K →L[ℂ] H // C.IsFredholm},
        rightSpectrum ℂ (upperTriangularOp A B C.1)) =
      (⋂ C : K →L[ℂ] H, rightSpectrum ℂ (upperTriangularOp A B C)) ∪
        {μ : ℂ | IsCompactOperator (A - μ • (1 : H →L[ℂ] H))} := by
  ext μ
  simp only [Set.mem_iInter, Set.mem_union, mem_rightSpectrum_iff,
    upperTriangularOp_sub_smul_one, Subtype.forall, Set.mem_ofPred_eq]
  set A' := A - μ • (1 : H →L[ℂ] H)
  set B' := B - μ • (1 : K →L[ℂ] K)
  refine ⟨fun h ↦ ?_, fun h C hC_fred hM_r ↦ ?_⟩
  · by_cases hA'_comp : IsCompactOperator A'
    · exact Or.inr hA'_comp
    · refine Or.inl fun C₀ hC₀ ↦ ?_
      have hB'_r : B'.IsRightInvertible :=
        isRightInvertible_right_of_upperTriangularOp hC₀
      obtain ⟨hB'_low, hB'_def⟩ :=
        (isRightInvertible_iff_isLowerSemiFredholm_and_deficiency_eq_zero B').mp hB'_r
      by_cases hB'_nul : B'.nullity = ⊤
      · have htfae := (nonCompact_upperTriangularOp_tfae_left hH hK A').out 1 3
        obtain ⟨C, hC_fred, hM_w, hM_def⟩ := htfae.mp hA'_comp B' hB'_low hB'_nul
        have hM_r : (upperTriangularOp A' B' C).IsRightInvertible :=
          (isRightInvertible_iff_isLowerSemiFredholm_and_deficiency_eq_zero _).mpr
            ⟨hM_w.isLowerSemiFredholm, hM_def.trans hB'_def⟩
        exact h C hC_fred hM_r
      · have hB'_fred : B'.IsFredholm :=
          isFredholm_of_isLowerSemiFredholm_of_nullity_ne_top hB'_low hB'_nul
        have hC₀_low : (upperTriangularOp A' B' C₀).IsLowerSemiFredholm :=
          ((isRightInvertible_iff_isLowerSemiFredholm_and_deficiency_eq_zero _).mp hC₀).1
        have hA'_low : A'.IsLowerSemiFredholm :=
          (isLowerSemiFredholm_upperTriangularOp_iff_left_of_isFredholm_right A' hB'_fred C₀).mp
            hC₀_low
        have hle : A'.deficiency ≤ B'.nullity :=
          deficiency_left_le_nullity_right_of_isRightInvertible_upperTriangularOp hC₀
        have : CompleteSpace A'.range := hA'_low.isClosed_range.completeSpace_coe
        have : CompleteSpace B'.ker := B'.isClosed_ker.completeSpace_coe
        have : FiniteDimensional ℂ B'.ker := hB'_fred.finite_ker
        have : FiniteDimensional ℂ A'.rangeᗮ := by
          have : FiniteDimensional ℂ (H ⧸ A'.range) := hA'_low.finite_coker
          exact (Submodule.quotientEquivOfIsCompl A'.range A'.rangeᗮ
            A'.range.isCompl_orthogonal).finiteDimensional
        have hd_le : Module.finrank ℂ A'.rangeᗮ ≤ Module.finrank ℂ B'.ker := by
          have h1 : A'.deficiency = (Module.finrank ℂ A'.rangeᗮ : ℕ∞) := by
            rw [deficiency_eq_toENat_rank_orthogonal_range A' hA'_low.isClosed_range,
              ← Module.finrank_eq_rank ℂ A'.rangeᗮ]
            simp
          have h2 : B'.nullity = (Module.finrank ℂ B'.ker : ℕ∞) := by
            rw [nullity_def, LinearMap.nullity_def, ← Module.finrank_eq_rank ℂ B'.ker]
            simp
          rw [h1, h2] at hle
          exact_mod_cast hle
        let d : ℕ := Module.finrank ℂ A'.rangeᗮ
        let b := Module.finBasis ℂ B'.ker
        let K₂ : Submodule ℂ B'.ker :=
          Submodule.span ℂ (Set.range fun i : Fin d ↦ b (Fin.castLE hd_le i))
        have : FiniteDimensional ℂ K₂ := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
        have : CompleteSpace K₂ := FiniteDimensional.completeSpace ℂ K₂
        have hK₂_finrank : Module.finrank ℂ K₂ = d := by
          have hli : LinearIndependent ℂ (fun i : Fin d ↦ b (Fin.castLE hd_le i)) :=
            b.linearIndependent.comp (Fin.castLE hd_le)
              (fun i j hij ↦ Fin.ext (by simpa using congrArg Fin.val hij))
          rw [finrank_span_eq_card hli, Fintype.card_fin]
        have hBker_orth_inf : ¬ FiniteDimensional ℂ B'.kerᗮ := by
          intro hfin
          have hBrange : B'.range = ⊤ := LinearMap.range_eq_top.mpr hB'_r.surjective
          have : FiniteDimensional ℂ (⊤ : Submodule ℂ K) :=
            hBrange ▸ (B'.orthogonalKerEquivRange
              hB'_low.isClosed_range).toLinearEquiv.finiteDimensional
          exact hK (LinearEquiv.finiteDimensional (Submodule.topEquiv (R := ℂ) (M := K)))
        have hArange_inf : ¬ FiniteDimensional ℂ A'.range := by
          intro hfin
          have : FiniteDimensional ℂ (WithLp 2 (A'.range × A'.rangeᗮ)) := inferInstance
          exact hH A'.range.orthogonalDecomposition.symm.toLinearEquiv.finiteDimensional
        have : SeparableSpace (WithLp 2 (↥K₂ᗮ × ↥B'.kerᗮ)) := separableSpace_withLpProd
        have hKtail_inf : ¬ FiniteDimensional ℂ (WithLp 2 (↥K₂ᗮ × ↥B'.kerᗮ)) := by
          intro hfin
          let ι : ↥B'.kerᗮ →ₗ[ℂ] WithLp 2 (↥K₂ᗮ × ↥B'.kerᗮ) :=
            (WithLp.inrL 2 ℂ ↥K₂ᗮ ↥B'.kerᗮ).toLinearMap
          have hinj : Function.Injective ι := fun x y hxy ↦ congrArg WithLp.snd hxy
          exact hBker_orth_inf (FiniteDimensional.of_injective ι hinj)
        have hrank2 : Cardinal.toENat (Module.rank ℂ K₂) =
            Cardinal.toENat (Module.rank ℂ A'.rangeᗮ) := by
          rw [← Module.finrank_eq_rank ℂ K₂, ← Module.finrank_eq_rank ℂ A'.rangeᗮ, hK₂_finrank]
          simp [d]
        have hrank1 : Cardinal.toENat (Module.rank ℂ (WithLp 2 (↥K₂ᗮ × ↥B'.kerᗮ))) =
            Cardinal.toENat (Module.rank ℂ A'.range) := by
          rw [toENat_rank_top_of_not_finite hKtail_inf, toENat_rank_top_of_not_finite hArange_inf]
        obtain ⟨U₂⟩ := nonempty_linearIsometryEquiv_of_toENat_rank_eq hrank2
        obtain ⟨U₁⟩ := nonempty_linearIsometryEquiv_of_toENat_rank_eq hrank1
        let Qequiv : K ≃L[ℂ] H := rightSpecEquiv B' K₂ A' U₂ U₁
        let Q : K →L[ℂ] H := (Qequiv : K →L[ℂ] H)
        have hQ_surj : Function.Surjective (upperTriangularOp A' B' Q) :=
          rightSpecEquiv_surjective hB'_r K₂ U₂ U₁
        have hM_r : (upperTriangularOp A' B' Q).IsRightInvertible :=
          (isRightInvertible_iff_surjective _).mpr hQ_surj
        exact h Q (IsInvertible.isFredholm ⟨Qequiv, rfl⟩) hM_r
  · rcases h with h | hA'_comp
    · exact h C hM_r
    · have hM_low : (upperTriangularOp A' B' C).IsLowerSemiFredholm :=
        ((isRightInvertible_iff_isLowerSemiFredholm_and_deficiency_eq_zero _).mp hM_r).1
      exact not_isSemiFredholm_upperTriangularOp_of_isCompactOperator_left hH hK hA'_comp B'
        hC_fred hM_low.isSemiFredholm

/-- **Theorem 4 (case $\sigma_{\mathrm{sw}}$)**: for $(A, B) \in B(H) \times B(K)$ on
infinite-dimensional complex separable Hilbert spaces $H$ and $K$,
$$\bigcap_{C \in \Phi(K, H)} \sigma_{\mathrm{sw}}(M_C)
= \left(\bigcap_{C \in B(K, H)} \sigma_{\mathrm{sw}}(M_C)\right) \cup
\{\lambda \in \mathbb{C} : A - \lambda \text{ is compact}\}.$$ -/
theorem iInter_lowerSemiWeylSpectrum_upperTriangularOp (hH : ¬ FiniteDimensional ℂ H)
    (hK : ¬ FiniteDimensional ℂ K) (A : H →L[ℂ] H) (B : K →L[ℂ] K) :
    (⋂ C : {C : K →L[ℂ] H // C.IsFredholm},
        lowerSemiWeylSpectrum ℂ (upperTriangularOp A B C.1)) =
      (⋂ C : K →L[ℂ] H, lowerSemiWeylSpectrum ℂ (upperTriangularOp A B C)) ∪
        {μ : ℂ | IsCompactOperator (A - μ • (1 : H →L[ℂ] H))} := by
  ext μ
  simp only [Set.mem_iInter, Set.mem_union, mem_lowerSemiWeylSpectrum_iff,
    upperTriangularOp_sub_smul_one, Subtype.forall, Set.mem_ofPred_eq]
  set A' := A - μ • (1 : H →L[ℂ] H)
  set B' := B - μ • (1 : K →L[ℂ] K)
  refine ⟨fun h ↦ ?_, fun h C hC_fred hM_w ↦ ?_⟩
  · by_cases hA'_comp : IsCompactOperator A'
    · exact Or.inr hA'_comp
    · refine Or.inl fun C₀ hC₀ ↦ ?_
      have hB'_low : B'.IsLowerSemiFredholm :=
        isLowerSemiFredholm_right_of_upperTriangularOp hC₀.isLowerSemiFredholm
      by_cases hB'_nul : B'.nullity = ⊤
      · have htfae := (nonCompact_upperTriangularOp_tfae_left hH hK A').out 1 5
        obtain ⟨C, hC_fred, hM_w⟩ := htfae.mp hA'_comp B' hB'_low hB'_nul
        exact h C hC_fred hM_w
      · have hB'_fred : B'.IsFredholm :=
          isFredholm_of_isLowerSemiFredholm_of_nullity_ne_top hB'_low hB'_nul
        obtain ⟨C, hC_inv⟩ := exists_isInvertible_clm_of_infinite_separable hH hK
        have hdiag_w : (blockOp A' 0 0 B').IsLowerSemiWeyl :=
          (isLowerSemiWeyl_upperTriangularOp_iff_of_isFredholm_right A' hB'_fred C₀).mp hC₀
        exact h C hC_inv.isFredholm
          ((isLowerSemiWeyl_upperTriangularOp_iff_of_isFredholm_right A' hB'_fred C).mpr hdiag_w)
  · rcases h with h | hA'_comp
    · exact h C hM_w
    · exact not_isSemiFredholm_upperTriangularOp_of_isCompactOperator_left hH hK hA'_comp B'
        hC_fred hM_w.isLowerSemiFredholm.isSemiFredholm

/-! ### 4. Theorem 5: Perturbations of Left, Upper Semi-Weyl, and Upper Semi-Fredholm Spectra -/

omit [SeparableSpace H] [SeparableSpace K] in
private lemma iInter_dual_transfer_aux
    (P : (WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)) → Set ℂ)
    (Q : (WithLp 2 (K × H) →L[ℂ] WithLp 2 (K × H)) → Set ℂ)
    (A : H →L[ℂ] H) (B : K →L[ℂ] K) (μ : ℂ)
    (hL : ∀ C : K →L[ℂ] H,
      star μ ∈ Q (upperTriangularOp (B†) (A†) (C†)) ↔ μ ∈ P (upperTriangularOp A B C))
    (hthm : (⋂ C' : {C' : H →L[ℂ] K // C'.IsFredholm},
        Q (upperTriangularOp (B†) (A†) C'.1)) =
      (⋂ C' : H →L[ℂ] K, Q (upperTriangularOp (B†) (A†) C')) ∪
        {ν : ℂ | IsCompactOperator ((B†) - ν • (1 : K →L[ℂ] K))}) :
    (μ ∈ ⋂ C : {C : K →L[ℂ] H // C.IsFredholm}, P (upperTriangularOp A B C.1)) ↔
      (μ ∈ (⋂ C : K →L[ℂ] H, P (upperTriangularOp A B C)) ∪
        {ν : ℂ | IsCompactOperator (B - ν • (1 : K →L[ℂ] K))}) := by
  have hμ := congrArg (fun s : Set ℂ ↦ star μ ∈ s) hthm
  simp only [Set.mem_iInter, Set.mem_union, Set.mem_ofPred_eq, Subtype.forall] at hμ ⊢
  have hBcomp : IsCompactOperator (B† - star μ • (1 : K →L[ℂ] K)) ↔
      IsCompactOperator (B - μ • (1 : K →L[ℂ] K)) := by
    rw [← isCompactOperator_adjoint_iff, map_sub, map_smulₛₗ, starRingEnd_apply, adjoint_one,
      adjoint_adjoint, star_star]
  have h1 : (∀ C : K →L[ℂ] H, C.IsFredholm → μ ∈ P (upperTriangularOp A B C)) ↔
      (∀ C' : H →L[ℂ] K, C'.IsFredholm →
        star μ ∈ Q (upperTriangularOp (B†) (A†) C')) :=
    ⟨fun h C' hC' ↦ by simpa [adjoint_adjoint] using (hL (C'†)).mpr (h (C'†) hC'.adjoint),
      fun h C hC ↦ (hL C).mp (h (C†) hC.adjoint)⟩
  have h2 : (∀ C : K →L[ℂ] H, μ ∈ P (upperTriangularOp A B C)) ↔
      (∀ C' : H →L[ℂ] K, star μ ∈ Q (upperTriangularOp (B†) (A†) C')) :=
    ⟨fun h C' ↦ by simpa [adjoint_adjoint] using (hL (C'†)).mpr (h (C'†)),
      fun h C ↦ (hL C).mp (h (C†))⟩
  rw [h1, h2, ← hBcomp]
  exact hμ.to_iff

private lemma sub_smul_one_adjoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (T : E →L[ℂ] E) (μ : ℂ) :
    T† - star μ • (1 : E →L[ℂ] E) = (T - μ • (1 : E →L[ℂ] E))† := by
  rw [map_sub, map_smulₛₗ, starRingEnd_apply, adjoint_one]

/-- **Theorem 5 (case $\sigma_l$)**: for $(A, B) \in B(H) \times B(K)$ on infinite-dimensional
complex separable Hilbert spaces $H$ and $K$,
$$\bigcap_{C \in \Phi(K, H)} \sigma_l(M_C)
= \left(\bigcap_{C \in B(K, H)} \sigma_l(M_C)\right) \cup
\{\lambda \in \mathbb{C} : B - \lambda \text{ is compact}\}.$$ -/
theorem iInter_leftSpectrum_upperTriangularOp (hH : ¬ FiniteDimensional ℂ H)
    (hK : ¬ FiniteDimensional ℂ K) (A : H →L[ℂ] H) (B : K →L[ℂ] K) :
    (⋂ C : {C : K →L[ℂ] H // C.IsFredholm},
        leftSpectrum ℂ (upperTriangularOp A B C.1)) =
      (⋂ C : K →L[ℂ] H, leftSpectrum ℂ (upperTriangularOp A B C)) ∪
        {μ : ℂ | IsCompactOperator (B - μ • (1 : K →L[ℂ] K))} := by
  ext μ
  refine iInter_dual_transfer_aux (leftSpectrum ℂ) (rightSpectrum ℂ) A B μ (fun C ↦ ?_)
    (iInter_rightSpectrum_upperTriangularOp hK hH (B†) (A†))
  rw [← star_mem_rightSpectrum_adjoint_iff, mem_rightSpectrum_iff, mem_rightSpectrum_iff]
  refine not_congr ?_
  have hconj : ((prodL2Swap ℂ H K).toContinuousLinearEquiv :
        WithLp 2 (H × K) →L[ℂ] WithLp 2 (K × H)).comp
      (((upperTriangularOp A B C)† - star μ • 1).comp
        ((prodL2Swap ℂ H K).symm.toContinuousLinearEquiv :
          WithLp 2 (K × H) →L[ℂ] WithLp 2 (H × K))) =
      upperTriangularOp (B†) (A†) (C†) - star μ • 1 := by
    rw [sub_comp, comp_sub, smul_comp, comp_smul, one_def, id_comp, adjoint_upperTriangularOp_conj]
    have hsw : ((prodL2Swap ℂ H K).toContinuousLinearEquiv :
          WithLp 2 (H × K) →L[ℂ] WithLp 2 (K × H)).comp
        ((prodL2Swap ℂ H K).symm.toContinuousLinearEquiv :
          WithLp 2 (K × H) →L[ℂ] WithLp 2 (H × K)) = 1 := by
      ext x
      apply WithLp.ofLp_injective 2
      rfl
    rw [hsw]
  rw [← hconj]
  refine ⟨fun h ↦ ?_, fun h ↦ (h.comp_equiv _).equiv_comp _⟩
  have h1 := (h.equiv_comp (prodL2Swap ℂ H K).symm.toContinuousLinearEquiv).comp_equiv
    (prodL2Swap ℂ H K).toContinuousLinearEquiv
  have hinv (y : WithLp 2 (H × K)) :
      (prodL2Swap ℂ H K).symm.toContinuousLinearEquiv
        ((prodL2Swap ℂ H K).toContinuousLinearEquiv y) = y :=
    WithLp.ofLp_injective 2 rfl
  have heq : (((prodL2Swap ℂ H K).symm.toContinuousLinearEquiv :
          WithLp 2 (K × H) →L[ℂ] WithLp 2 (H × K)).comp
        (((prodL2Swap ℂ H K).toContinuousLinearEquiv :
            WithLp 2 (H × K) →L[ℂ] WithLp 2 (K × H)).comp
          (((upperTriangularOp A B C)† - star μ • 1).comp
            ((prodL2Swap ℂ H K).symm.toContinuousLinearEquiv :
              WithLp 2 (K × H) →L[ℂ] WithLp 2 (H × K))))).comp
        ((prodL2Swap ℂ H K).toContinuousLinearEquiv :
          WithLp 2 (H × K) →L[ℂ] WithLp 2 (K × H)) =
      (upperTriangularOp A B C)† - star μ • 1 := by
    ext x
    simp only [comp_apply, ContinuousLinearEquiv.coe_coe, hinv]
  rwa [heq] at h1

/-- **Theorem 5 (case $\sigma_{\mathrm{aw}}$)**: for $(A, B) \in B(H) \times B(K)$ on
infinite-dimensional complex separable Hilbert spaces $H$ and $K$,
$$\bigcap_{C \in \Phi(K, H)} \sigma_{\mathrm{aw}}(M_C)
= \left(\bigcap_{C \in B(K, H)} \sigma_{\mathrm{aw}}(M_C)\right) \cup
\{\lambda \in \mathbb{C} : B - \lambda \text{ is compact}\}.$$ -/
theorem iInter_upperSemiWeylSpectrum_upperTriangularOp (hH : ¬ FiniteDimensional ℂ H)
    (hK : ¬ FiniteDimensional ℂ K) (A : H →L[ℂ] H) (B : K →L[ℂ] K) :
    (⋂ C : {C : K →L[ℂ] H // C.IsFredholm},
        upperSemiWeylSpectrum ℂ (upperTriangularOp A B C.1)) =
      (⋂ C : K →L[ℂ] H, upperSemiWeylSpectrum ℂ (upperTriangularOp A B C)) ∪
        {μ : ℂ | IsCompactOperator (B - μ • (1 : K →L[ℂ] K))} := by
  ext μ
  refine iInter_dual_transfer_aux (upperSemiWeylSpectrum ℂ) (lowerSemiWeylSpectrum ℂ) A B μ
    (fun C ↦ ?_) (iInter_lowerSemiWeylSpectrum_upperTriangularOp hK hH (B†) (A†))
  rw [mem_lowerSemiWeylSpectrum_iff, mem_upperSemiWeylSpectrum_iff,
    upperTriangularOp_sub_smul_one, upperTriangularOp_sub_smul_one]
  refine not_congr ?_
  rw [sub_smul_one_adjoint, sub_smul_one_adjoint,
    isLowerSemiWeyl_upperTriangularOp_iff_adjoint, adjoint_adjoint, adjoint_adjoint,
    adjoint_adjoint]

/-- Dual companion to Theorem 4(i): for $(A, B) \in B(H) \times B(K)$ on infinite-dimensional
complex separable Hilbert spaces $H$ and $K$,
$$\bigcap_{C \in \Phi(K, H)} \sigma_{\mathrm{SF}+}(M_C)
= \left(\bigcap_{C \in B(K, H)} \sigma_{\mathrm{SF}+}(M_C)\right) \cup
\{\lambda \in \mathbb{C} : B - \lambda \text{ is compact}\}.$$ -/
theorem iInter_upperSemiFredholmSpectrum_upperTriangularOp (hH : ¬ FiniteDimensional ℂ H)
    (hK : ¬ FiniteDimensional ℂ K) (A : H →L[ℂ] H) (B : K →L[ℂ] K) :
    (⋂ C : {C : K →L[ℂ] H // C.IsFredholm},
        upperSemiFredholmSpectrum ℂ (upperTriangularOp A B C.1)) =
      (⋂ C : K →L[ℂ] H, upperSemiFredholmSpectrum ℂ (upperTriangularOp A B C)) ∪
        {μ : ℂ | IsCompactOperator (B - μ • (1 : K →L[ℂ] K))} := by
  ext μ
  refine iInter_dual_transfer_aux (upperSemiFredholmSpectrum ℂ) (lowerSemiFredholmSpectrum ℂ)
    A B μ (fun C ↦ ?_) (iInter_lowerSemiFredholmSpectrum_upperTriangularOp hK hH (B†) (A†))
  rw [mem_lowerSemiFredholmSpectrum_iff, mem_upperSemiFredholmSpectrum_iff,
    upperTriangularOp_sub_smul_one, upperTriangularOp_sub_smul_one]
  refine not_congr ?_
  rw [sub_smul_one_adjoint, sub_smul_one_adjoint,
    isLowerSemiFredholm_upperTriangularOp_iff_adjoint, adjoint_adjoint, adjoint_adjoint,
    adjoint_adjoint]

/-! ### 5. Intended-Domain Non-Vacuity Witness -/

/-- Joint intended-domain non-vacuity witness: on the infinite-dimensional complex separable
Hilbert space $\ell^2(\mathbb{N} \times \mathbb{N}, \mathbb{C})$, the shift pair
$(A, B) = (\mathrm{lpDoubleShift}, \mathrm{lpDoubleShift}^*)$ satisfies the hypotheses of
Lemmas 5–6 and Theorems 4–5 with $A, B$ non-compact, $A \in \Phi_+$ with $\beta(A) = \infty$,
and $B \in \Phi_-$ with $\alpha(B) = \infty$, yielding an invertible completion $C$ such that
$M_C \in \Phi_+^-$ and $\alpha(M_C) = \alpha(A)$. -/
private theorem exists_upperTriangularOp_semiWeyl_intended_witness :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
      (_ : CompleteSpace E) (_ : SeparableSpace E) (A B : E →L[ℂ] E),
      ¬ FiniteDimensional ℂ E ∧ ¬ IsCompactOperator A ∧ ¬ IsCompactOperator B ∧
        A.IsUpperSemiFredholm ∧ A.deficiency = ⊤ ∧
        B.IsLowerSemiFredholm ∧ B.nullity = ⊤ ∧
        ∃ C : E →L[ℂ] E, C.IsInvertible ∧
          (upperTriangularOp A B C).IsUpperSemiWeyl ∧
          (upperTriangularOp A B C).nullity = A.nullity := by
  let E := lp (fun _ : ℕ × ℕ ↦ ℂ) 2
  have hsep : SeparableSpace E := lp.separableSpace (by simp : (2 : ℝ≥0∞) ≠ ⊤)
  have hinf : ¬ FiniteDimensional ℂ E := fun h ↦
    not_isFredholm_lpDoubleShift
      ((isFredholm_iff_isUpperSemiFredholm_and_isLowerSemiFredholm _).mpr
        ⟨isUpperSemiFredholm_lpDoubleShift,
          (isLowerSemiFredholm_iff_cofg_range _).mpr inferInstance⟩)
  have hA_nc : ¬ IsCompactOperator lpDoubleShift := fun hcomp ↦
    hcomp.isStrictlySingular ⊤ isClosed_univ
      (fun hfin ↦ hinf (LinearEquiv.finiteDimensional (Submodule.topEquiv (R := ℂ) (M := E))))
      ⟨1, zero_lt_one, fun x ↦ by simp⟩
  have hB_nc : ¬ IsCompactOperator (lpDoubleShift†) := by
    rwa [isCompactOperator_adjoint_iff]
  have h12 := (nonCompact_upperTriangularOp_tfae_right hinf hinf (lpDoubleShift†)).out 1 2
  obtain ⟨C, hC_inv, hM_w, hM_nul⟩ :=
    h12.mp hB_nc lpDoubleShift isUpperSemiFredholm_lpDoubleShift deficiency_lpDoubleShift
  exact ⟨E, inferInstance, inferInstance, inferInstance, hsep,
    lpDoubleShift, lpDoubleShift†, hinf, hA_nc, hB_nc,
    isUpperSemiFredholm_lpDoubleShift, deficiency_lpDoubleShift,
    isLowerSemiFredholm_adjoint_lpDoubleShift, nullity_adjoint_lpDoubleShift,
    C, hC_inv, hM_w, hM_nul⟩

end SemiWeylPerturbations

end
end Papers.arxiv_0906_5056
