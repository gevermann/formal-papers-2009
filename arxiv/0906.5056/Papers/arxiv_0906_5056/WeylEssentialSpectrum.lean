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

/-!
# Perturbations of Weyl, Essential, and Ordinary Spectra of Upper Triangular Operator Matrices

This module proves Lemmas 1–3 and Theorems 1–3 of Shifang Zhang, Huaijie Zhong, and Junde Wu,
*Fredholm Perturbation of Spectra of `2 × 2` Upper Triangular Matrix* (`arXiv:0906.5056v1`),
including self-contained Hilbert-space proofs of the underlying bounded-completion characterizations
cited in the paper (Equations (1), (2), and (3)).

## Main declarations

- `Papers.«arxiv-0906.5056».exists_upperTriangularOp_isWeyl_tfae`: Lemma 1 (4-way equivalence for
  Weyl completions across `B(K, H)`, `G(K, H)`, and `Φ(K, H)`).
- `Papers.«arxiv-0906.5056».iInter_weylSpectrum_upperTriangularOp`: Theorem 1 (equality of the
  intersections of Weyl spectra over `Φ(K, H)`, `G(K, H)`, and `B(K, H)`, and explicit formula).
- `Papers.«arxiv-0906.5056».exists_upperTriangularOp_isFredholm_tfae`: Lemma 2 (4-way equivalence
  for Fredholm completions across `B(K, H)`, `G(K, H)`, and `Φ(K, H)`).
- `Papers.«arxiv-0906.5056».iInter_essentialSpectrum_upperTriangularOp`: Theorem 2 (equality of the
  intersections of essential spectra over `Φ(K, H)`, `G(K, H)`, and `B(K, H)`, and explicit
  formula).
- `Papers.«arxiv-0906.5056».exists_upperTriangularOp_isInvertible_tfae`: Lemma 3 (4-way equivalence
  for invertible completions across `B(K, H)`, `G(K, H)`, and `Φ(K, H)`).
- `Papers.«arxiv-0906.5056».iInter_spectrum_upperTriangularOp`: Theorem 3 (equality of the
  intersections of spectra over `Φ(K, H)`, `G(K, H)`, and `B(K, H)`, and explicit formula).

## Source correspondence

`main.tex` (`arXiv:0906.5056v1`):
- Section 1, Equations (1)–(3) (lines 118–124) & Section 2, Lemma 1 (lines 164–286):
  `exists_upperTriangularOp_isWeyl_tfae`.
- Section 2, Theorem 1 (lines 293–297): `iInter_weylSpectrum_upperTriangularOp`.
- Section 2, Lemma 2 (lines 301–325): `exists_upperTriangularOp_isFredholm_tfae`.
- Section 2, Theorem 2 (lines 331–334): `iInter_essentialSpectrum_upperTriangularOp`.
- Section 2, Lemma 3 (lines 344–361): `exists_upperTriangularOp_isInvertible_tfae`.
- Section 2, Theorem 3 (lines 369–372): `iInter_spectrum_upperTriangularOp`.
-/

open ContinuousLinearMap Module Set Submodule TopologicalSpace
open scoped ENNReal InnerProduct InnerProductSpace

namespace Papers.arxiv_0906_5056
public noncomputable section

section HilbertMatrixCompletions

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [SeparableSpace K]

/-! ### 1. Orthogonal-Block Construction Helpers -/

/-- Build a continuous linear equivalence `Q : K ≃L[ℂ] H` sending `M` onto `Nᗮ` and `Mᗮ` onto `N`
from continuous linear equivalences `T₁ : M ≃L[ℂ] Nᗮ` and `T₂ : Mᗮ ≃L[ℂ] N`. -/
private def orthBlockEquiv {M : Submodule ℂ K} [CompleteSpace M]
    {N : Submodule ℂ H} [CompleteSpace N]
    (T₁ : M ≃L[ℂ] Nᗮ) (T₂ : Mᗮ ≃L[ℂ] N) : K ≃L[ℂ] H :=
  M.orthogonalDecomposition.toContinuousLinearEquiv.trans <|
    (WithLp.prodContinuousLinearEquiv 2 ℂ M Mᗮ).trans <|
      (T₁.prodCongr T₂).trans <|
        (ContinuousLinearEquiv.prodComm ℂ Nᗮ N).trans <|
          (WithLp.prodContinuousLinearEquiv 2 ℂ N Nᗮ).symm.trans
            N.orthogonalDecomposition.symm.toContinuousLinearEquiv

omit [CompleteSpace H] [SeparableSpace H] [CompleteSpace K] [SeparableSpace K] in
private lemma orthBlockEquiv_apply {M : Submodule ℂ K} [CompleteSpace M]
    {N : Submodule ℂ H} [CompleteSpace N]
    (T₁ : M ≃L[ℂ] Nᗮ) (T₂ : Mᗮ ≃L[ℂ] N) (k : K) :
    orthBlockEquiv T₁ T₂ k =
      (T₂ (Mᗮ.orthogonalProjectionOnto k) : H) + (T₁ (M.orthogonalProjectionOnto k) : H) := by
  simp [orthBlockEquiv, Submodule.orthogonalDecomposition_symm_apply]

omit [CompleteSpace H] [SeparableSpace H] [CompleteSpace K] [SeparableSpace K] in
private lemma orthBlockEquiv_apply_of_mem {M : Submodule ℂ K} [CompleteSpace M]
    {N : Submodule ℂ H} [CompleteSpace N]
    (T₁ : M ≃L[ℂ] Nᗮ) (T₂ : Mᗮ ≃L[ℂ] N) (k : M) :
    orthBlockEquiv T₁ T₂ (k : K) = (T₁ k : H) := by
  rw [orthBlockEquiv_apply]
  have h1 : M.orthogonalProjectionOnto (k : K) = k :=
    Subtype.ext (by
      rw [Submodule.coe_orthogonalProjectionOnto_apply]
      exact Submodule.starProjection_eq_self_iff.mpr k.2)
  have h2 : Mᗮ.orthogonalProjectionOnto (k : K) = 0 :=
    Subtype.ext (by
      rw [Submodule.coe_orthogonalProjectionOnto_apply]
      exact Submodule.starProjection_orthogonal_apply_eq_zero k.2)
  rw [h1, h2, map_zero, Submodule.coe_zero, zero_add]

omit [CompleteSpace H] [SeparableSpace H] [CompleteSpace K] [SeparableSpace K] in
private lemma orthBlockEquiv_apply_of_mem_orth {M : Submodule ℂ K} [CompleteSpace M]
    {N : Submodule ℂ H} [CompleteSpace N]
    (T₁ : M ≃L[ℂ] Nᗮ) (T₂ : Mᗮ ≃L[ℂ] N) (k : Mᗮ) :
    orthBlockEquiv T₁ T₂ (k : K) = (T₂ k : H) := by
  rw [orthBlockEquiv_apply]
  have h1 : M.orthogonalProjectionOnto (k : K) = 0 :=
    Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal k.2
  have h2 : Mᗮ.orthogonalProjectionOnto (k : K) = k :=
    Subtype.ext (by
      rw [Submodule.coe_orthogonalProjectionOnto_apply]
      exact Submodule.starProjection_eq_self_iff.mpr k.2)
  rw [h1, h2, map_zero, Submodule.coe_zero, add_zero]

omit [SeparableSpace H] [SeparableSpace K] in
/-- The fundamental block-diagonal construction: given closed-range `A` and `B`, and equivalences
`T₁ : B.ker ≃L[ℂ] A.rangeᗮ` and `T₂ : B.kerᗮ ≃L[ℂ] A.range`, the invertible operator
`Q = orthBlockEquiv T₁ T₂` satisfies `ker M_Q ≃ₗ A.ker` and `ran M_Q = H × B.range` (so
`M_Q` has closed range, `α(M_Q) = α(A)`, and `β(M_Q) = β(B)`). -/
private lemma upperTriangularOp_orthBlockEquiv_ker_range {A : H →L[ℂ] H} {B : K →L[ℂ] K}
    (hA_closed : IsClosed (A.range : Set H)) (hB_closed : IsClosed (B.range : Set K))
    (T₁ : B.ker ≃L[ℂ] A.rangeᗮ) (T₂ : B.kerᗮ ≃L[ℂ] A.range) :
    let Q : K →L[ℂ] H := (orthBlockEquiv T₁ T₂ : K →L[ℂ] H)
    Q.IsInvertible ∧
      IsClosed ((upperTriangularOp A B Q).range : Set (WithLp 2 (H × K))) ∧
      (upperTriangularOp A B Q).nullity = A.nullity ∧
      (upperTriangularOp A B Q).deficiency = B.deficiency := by
  have : CompleteSpace A.range := hA_closed.completeSpace_coe
  have : CompleteSpace B.ker := B.isClosed_ker.completeSpace_coe
  let Qequiv : K ≃L[ℂ] H := orthBlockEquiv T₁ T₂
  let Q : K →L[ℂ] H := (Qequiv : K →L[ℂ] H)
  have hQ_inv : Q.IsInvertible := ⟨Qequiv, rfl⟩
  -- Compute range of M_Q: it is exactly { (h, b) | b ∈ B.range }!
  have hrange : (upperTriangularOp A B Q).range =
      (blockOp (ContinuousLinearMap.id ℂ H) 0 0 B).range := by
    ext x
    simp only [LinearMap.mem_range, coe_coe, upperTriangularOp_apply, blockOp_apply, id_apply,
      zero_apply, add_zero, zero_add]
    refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
    · have hs : B y.snd = x.snd := by
        simpa using congrArg (fun p : WithLp 2 (H × K) ↦ p.snd) hy
      exact ⟨WithLp.toLp 2 (x.fst, y.snd), WithLp.ofLp_injective 2 (Prod.ext rfl hs)⟩
    · have hs : B y.snd = x.snd := by
        simpa using congrArg (fun p : WithLp 2 (H × K) ↦ p.snd) hy
      -- Write x.fst = u + v with u ∈ A.range, v ∈ A.rangeᗮ
      let v : A.rangeᗮ := A.rangeᗮ.orthogonalProjectionOnto x.fst
      let k₀ : B.ker := T₁.symm v
      -- Decompose y.snd = k₁ + k₂ with k₁ ∈ B.ker, k₂ ∈ B.kerᗮ
      let k₂ : B.kerᗮ := B.kerᗮ.orthogonalProjectionOnto y.snd
      let k : K := (k₀ : K) + (k₂ : K)
      have hBk : B k = x.snd := by
        have hdecomp := Submodule.starProjection_add_starProjection_orthogonal (K := B.ker) y.snd
        have hB1 : B (B.ker.starProjection y.snd) = 0 :=
          LinearMap.mem_ker.mp (Submodule.starProjection_apply_mem B.ker y.snd)
        have hBy : B (k₂ : K) = B y.snd := by
          have h2 : (k₂ : K) = B.kerᗮ.starProjection y.snd :=
            Submodule.coe_orthogonalProjectionOnto_apply _ _
          have := congrArg B hdecomp
          rw [map_add, hB1, zero_add, ← h2] at this
          exact this
        have hB0 : B (k₀ : K) = 0 := k₀.2
        rw [show k = (k₀ : K) + (k₂ : K) from rfl, map_add, hB0, zero_add, hBy, hs]
      have hQk : Q k = (v : H) + (T₂ k₂ : H) := by
        change Qequiv ((k₀ : K) + (k₂ : K)) = _
        rw [map_add, orthBlockEquiv_apply_of_mem T₁ T₂ k₀,
          orthBlockEquiv_apply_of_mem_orth T₁ T₂ k₂]
        simp [k₀]
      -- Now x.fst - Q k = (x.fst - v) - T₂ k₂ ∈ A.range
      have hsub_mem : x.fst - Q k ∈ A.range := by
        have hx1 : x.fst - (v : H) ∈ A.range := by
          have hdecomp :=
            Submodule.starProjection_add_starProjection_orthogonal (K := A.range) x.fst
          have hv : (v : H) = A.rangeᗮ.starProjection x.fst :=
            Submodule.coe_orthogonalProjectionOnto_apply _ _
          have hsub : x.fst - A.rangeᗮ.starProjection x.fst = A.range.starProjection x.fst :=
            (eq_sub_iff_add_eq.mpr hdecomp).symm
          rw [hv, hsub]
          exact Submodule.starProjection_apply_mem A.range x.fst
        rw [hQk, show x.fst - ((v : H) + (T₂ k₂ : H)) = (x.fst - (v : H)) - (T₂ k₂ : H) by abel]
        exact A.range.sub_mem hx1 (T₂ k₂).2
      obtain ⟨h, hh⟩ := hsub_mem
      refine ⟨WithLp.toLp 2 (h, k), WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)⟩
      · change A h + Q k = x.fst
        have hAh : A h = x.fst - Q k := hh
        rw [hAh, sub_add_cancel]
      · exact hBk
  have hM_closed : IsClosed ((upperTriangularOp A B Q).range : Set (WithLp 2 (H × K))) := by
    rw [hrange, isClosed_range_blockOp_diag_iff]
    exact ⟨by simp [isClosed_univ], hB_closed⟩
  have hM_def : (upperTriangularOp A B Q).deficiency = B.deficiency := by
    have heq : (upperTriangularOp A B Q).deficiency =
        (blockOp (ContinuousLinearMap.id ℂ H) 0 0 B).deficiency := by
      rw [deficiency_def, deficiency_def, LinearMap.deficiency_def, LinearMap.deficiency_def]
      exact congrArg (fun S : Submodule ℂ (WithLp 2 (H × K)) ↦
        Cardinal.toENat (Module.rank ℂ (WithLp 2 (H × K) ⧸ S))) hrange
    rw [heq, deficiency_blockOp_diag]
    have hid : (ContinuousLinearMap.id ℂ H).deficiency = 0 :=
      (deficiency_eq_zero_iff _).mpr (by simp)
    rw [hid, zero_add]
  -- Compute kernel of M_Q: (h, k) ∈ ker M_Q iff B k = 0 and A h + Q k = 0; since k ∈ ker B,
  -- Q k = T₁ k ∈ A.rangeᗮ while A h ∈ A.range, so A h = 0 and T₁ k = 0 (hence k = 0)!
  have hM_ker : (upperTriangularOp A B Q).ker =
      (blockOp A 0 0 (ContinuousLinearMap.id ℂ K)).ker := by
    ext x
    simp only [LinearMap.mem_ker, coe_coe, upperTriangularOp_apply, blockOp_apply, zero_apply,
      add_zero, zero_add, id_apply]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have hf : A x.fst + Q x.snd = 0 := by
        simpa using congrArg (fun p : WithLp 2 (H × K) ↦ p.fst) hx
      have hs : B x.snd = 0 := by
        simpa using congrArg (fun p : WithLp 2 (H × K) ↦ p.snd) hx
      have hx2_ker : x.snd ∈ B.ker := LinearMap.mem_ker.mpr hs
      have hQx2 : Q x.snd = (T₁ ⟨x.snd, hx2_ker⟩ : H) :=
        orthBlockEquiv_apply_of_mem T₁ T₂ ⟨x.snd, hx2_ker⟩
      have horth : ⟪A x.fst, Q x.snd⟫_ℂ = 0 := by
        rw [hQx2]
        exact (Submodule.mem_orthogonal _ _).mp (T₁ ⟨x.snd, hx2_ker⟩).2 (A x.fst) ⟨x.fst, rfl⟩
      have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (A x.fst) (Q x.snd) horth
      rw [hf, norm_zero, mul_zero] at hpyth
      have hAx1 : A x.fst = 0 :=
        norm_eq_zero.mp (by nlinarith [norm_nonneg (A x.fst), norm_nonneg (Q x.snd)])
      have hQx2_0 : Q x.snd = 0 :=
        norm_eq_zero.mp (by nlinarith [norm_nonneg (A x.fst), norm_nonneg (Q x.snd)])
      have hx2_0 : x.snd = 0 := Qequiv.injective (hQx2_0.trans (map_zero Qequiv).symm)
      exact WithLp.ofLp_injective 2 (Prod.ext hAx1 hx2_0)
    · have hf : A x.fst = 0 := by
        simpa using congrArg (fun p : WithLp 2 (H × K) ↦ p.fst) hx
      have hs : x.snd = 0 := by
        simpa using congrArg (fun p : WithLp 2 (H × K) ↦ p.snd) hx
      exact WithLp.ofLp_injective 2 (Prod.ext (by simp [hf, hs]) (by simp [hs]))
  have hM_nul : (upperTriangularOp A B Q).nullity = A.nullity := by
    have heq : (upperTriangularOp A B Q).nullity =
        (blockOp A 0 0 (ContinuousLinearMap.id ℂ K)).nullity := by
      rw [nullity_def, nullity_def, LinearMap.nullity_def, LinearMap.nullity_def]
      exact congrArg (fun S : Submodule ℂ (WithLp 2 (H × K)) ↦ Cardinal.toENat (Module.rank ℂ S))
        hM_ker
    rw [heq, nullity_blockOp_diag]
    have hid : (ContinuousLinearMap.id ℂ K).nullity = 0 :=
      (nullity_eq_zero_iff _).mpr (by simp)
    rw [hid, add_zero]
  exact ⟨hQ_inv, hM_closed, hM_nul, hM_def⟩

omit [SeparableSpace H] [SeparableSpace K] in
/-- **Algebraic index constraint for Fredholm completions (Djordjević [5], Theorem 3.6)**:
if `M_C ∈ Φ(H ⊕ K)`, then `A ∈ Φ_+(H)`, `B ∈ Φ_-(K)`, and either both `A, B` are Fredholm
with `index M_C = index A + index B`, or `β(A) = α(B) = ∞`. In particular, if `M_C ∈ Φ_0(H ⊕ K)`,
then `α(A) + α(B) = β(A) + β(B)` in `ℕ∞`. -/
private lemma isFredholm_upperTriangularOp_dichotomy {A : H →L[ℂ] H} {B : K →L[ℂ] K}
    {C : K →L[ℂ] H} (hM : (upperTriangularOp A B C).IsFredholm) :
    A.IsUpperSemiFredholm ∧ B.IsLowerSemiFredholm ∧
      ((A.IsFredholm ∧ B.IsFredholm) ∨ (A.deficiency = ⊤ ∧ B.nullity = ⊤)) := by
  have hA_up : A.IsUpperSemiFredholm :=
    isUpperSemiFredholm_left_of_upperTriangularOp hM.isUpperSemiFredholm
  have hB_low : B.IsLowerSemiFredholm :=
    isLowerSemiFredholm_right_of_upperTriangularOp hM.isLowerSemiFredholm
  refine ⟨hA_up, hB_low, ?_⟩
  by_cases hA_fred : A.IsFredholm
  · exact Or.inl ⟨hA_fred,
      (isFredholm_upperTriangularOp_iff_right_of_isFredholm_left hA_fred B C).mp hM⟩
  · by_cases hB_fred : B.IsFredholm
    · exact False.elim (hA_fred
        ((isFredholm_upperTriangularOp_iff_left_of_isFredholm_right A hB_fred C).mp hM))
    · refine Or.inr ⟨?_, ?_⟩
      · rw [deficiency_eq_top_iff]
        intro hc
        exact hA_fred ((isFredholm_iff_isUpperSemiFredholm_and_isLowerSemiFredholm A).mpr
          ⟨hA_up, (isLowerSemiFredholm_iff_cofg_range A).mpr hc⟩)
      · rw [nullity_eq_top_iff]
        intro hk
        exact hB_fred ((isFredholm_iff_isUpperSemiFredholm_and_isLowerSemiFredholm B).mpr
          ⟨(isUpperSemiFredholm_iff_isClosed_range_and_finite_ker B).mpr
            ⟨hB_low.isClosed_range, hk⟩, hB_low⟩)

omit [SeparableSpace H] [SeparableSpace K] in
/-- If `M_C ∈ Φ_0(H ⊕ K)`, then `A ∈ Φ_+(H)`, `B ∈ Φ_-(K)`, and
`α(A) + α(B) = β(A) + β(B)` in `ℕ∞`. -/
private lemma weyl_upperTriangularOp_necessity {A : H →L[ℂ] H} {B : K →L[ℂ] K}
    {C : K →L[ℂ] H} (hM : (upperTriangularOp A B C).IsWeyl) :
    A.IsUpperSemiFredholm ∧ B.IsLowerSemiFredholm ∧
      A.nullity + B.nullity = A.deficiency + B.deficiency := by
  obtain ⟨hA_up, hB_low, hcases⟩ := isFredholm_upperTriangularOp_dichotomy hM.isFredholm
  refine ⟨hA_up, hB_low, ?_⟩
  rcases hcases with ⟨hA_fred, hB_fred⟩ | ⟨hA_inf, hB_inf⟩
  · have hidx : A.index + B.index = 0 := by
      rw [← index_upperTriangularOp_of_both hA_fred hB_fred C]
      exact hM.index_eq_zero
    have hna : A.nullity < ⊤ := (nullity_lt_top_iff A).mpr hA_fred.finite_ker
    have hnb : B.nullity < ⊤ := (nullity_lt_top_iff B).mpr hB_fred.finite_ker
    have hda : A.deficiency < ⊤ := (deficiency_lt_top_iff A).mpr hA_fred.finite_coker
    have hdb : B.deficiency < ⊤ := (deficiency_lt_top_iff B).mpr hB_fred.finite_coker
    rw [index_def, index_def, LinearMap.index_eq_toNat_nullity_sub_toNat_deficiency,
      LinearMap.index_eq_toNat_nullity_sub_toNat_deficiency] at hidx
    have hidx' : (A.nullity.toNat : ℤ) - (A.deficiency.toNat : ℤ) +
        ((B.nullity.toNat : ℤ) - (B.deficiency.toNat : ℤ)) = 0 := hidx
    have hnat : A.nullity.toNat + B.nullity.toNat = A.deficiency.toNat + B.deficiency.toNat := by
      omega
    rw [← ENat.natCast_toNat hna.ne, ← ENat.natCast_toNat hnb.ne,
      ← ENat.natCast_toNat hda.ne, ← ENat.natCast_toNat hdb.ne]
    exact_mod_cast hnat
  · rw [hA_inf, hB_inf, add_top, top_add]

end HilbertMatrixCompletions

section Lemma1Case2Helpers

private def splitKerSubEquiv {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {B : K →L[ℂ] K} (K₁ : Submodule ℂ B.kerᗮ) [CompleteSpace K₁] :
    (↥K₁ × ↥K₁ᗮ) ≃L[ℂ] ↥B.kerᗮ :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ K₁ K₁ᗮ).symm.trans
    K₁.orthogonalDecomposition.symm.toContinuousLinearEquiv

private lemma splitKerSubEquiv_apply {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {B : K →L[ℂ] K} (K₁ : Submodule ℂ B.kerᗮ) [CompleteSpace K₁] (k₁ : K₁) (k₂ : K₁ᗮ) :
    splitKerSubEquiv K₁ (k₁, k₂) = (k₁ : B.kerᗮ) + (k₂ : B.kerᗮ) := rfl

private def splitKerEquiv {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (B : K →L[ℂ] K) (K₁ : Submodule ℂ B.kerᗮ)
    [CompleteSpace B.ker] [CompleteSpace K₁] :
    K ≃L[ℂ] ↥B.ker × (↥K₁ × ↥K₁ᗮ) :=
  B.ker.orthogonalDecomposition.toContinuousLinearEquiv.trans <|
    (WithLp.prodContinuousLinearEquiv 2 ℂ B.ker B.kerᗮ).trans <|
      (ContinuousLinearEquiv.refl ℂ B.ker).prodCongr (splitKerSubEquiv K₁).symm

private lemma apply_splitKerEquiv {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (B : K →L[ℂ] K) (K₁ : Submodule ℂ B.kerᗮ)
    [CompleteSpace B.ker] [CompleteSpace K₁] (hB_closed : IsClosed (B.range : Set K)) (k : K) :
    B k = (B.orthogonalKerEquivRange hB_closed
      (splitKerSubEquiv K₁ (splitKerEquiv B K₁ k).2) : K) := by
  have hk_eq : k = ((splitKerEquiv B K₁ k).1 : K) +
      (splitKerSubEquiv K₁ (splitKerEquiv B K₁ k).2 : K) := by
    have hdecomp := Submodule.starProjection_add_starProjection_orthogonal (K := B.ker) k
    have h1 : ((splitKerEquiv B K₁ k).1 : K) = B.ker.starProjection k := by
      simp [splitKerEquiv, Submodule.coe_orthogonalProjectionOnto_apply]
    have h2 : (splitKerSubEquiv K₁ (splitKerEquiv B K₁ k).2 : K) = B.kerᗮ.starProjection k := by
      have h' : splitKerSubEquiv K₁ (splitKerEquiv B K₁ k).2 =
          B.kerᗮ.orthogonalProjectionOnto k := by
        simp [splitKerEquiv]
      rw [h', Submodule.coe_orthogonalProjectionOnto_apply]
    rw [h1, h2, hdecomp]
  have hB1 : B ((splitKerEquiv B K₁ k).1 : K) = 0 := (splitKerEquiv B K₁ k).1.2
  conv_lhs => rw [hk_eq]
  rw [map_add, hB1, zero_add]
  exact (B.orthogonalKerEquivRange_apply hB_closed _).symm

private def splitRangeSubEquiv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : H →L[ℂ] H} (H₂ : Submodule ℂ A.rangeᗮ) [CompleteSpace H₂] :
    ↥A.rangeᗮ ≃L[ℂ] ↥H₂ᗮ × ↥H₂ :=
  H₂.orthogonalDecomposition.toContinuousLinearEquiv.trans <|
    (WithLp.prodContinuousLinearEquiv 2 ℂ H₂ H₂ᗮ).trans
      (ContinuousLinearEquiv.prodComm ℂ H₂ H₂ᗮ)

private def splitRangeEquiv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) (H₂ : Submodule ℂ A.rangeᗮ)
    [CompleteSpace A.range] [CompleteSpace H₂] :
    H ≃L[ℂ] (↥H₂ᗮ × ↥H₂) × ↥A.range :=
  A.range.orthogonalDecomposition.toContinuousLinearEquiv.trans <|
    (WithLp.prodContinuousLinearEquiv 2 ℂ A.range A.rangeᗮ).trans <|
      (ContinuousLinearEquiv.prodComm ℂ A.range A.rangeᗮ).trans <|
        (splitRangeSubEquiv H₂).prodCongr (ContinuousLinearEquiv.refl ℂ A.range)

private lemma splitRangeEquiv_apply_mem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A : H →L[ℂ] H) (H₂ : Submodule ℂ A.rangeᗮ)
    [CompleteSpace A.range] [CompleteSpace H₂] (u : A.range) :
    splitRangeEquiv A H₂ (u : H) = ((0, 0), u) := by
  simp only [splitRangeEquiv, splitRangeSubEquiv, ContinuousLinearEquiv.trans_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    Submodule.orthogonalDecomposition_apply_of_mem, WithLp.prodContinuousLinearEquiv_apply,
    ContinuousLinearEquiv.prodComm_apply, Prod.swap_prod_mk,
    ContinuousLinearEquiv.prodCongr_apply, map_zero, ContinuousLinearEquiv.refl_apply]
  rfl

private def threeBlockMidEquiv {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {A : H →L[ℂ] H} {B : K →L[ℂ] K}
    {H₂ : Submodule ℂ A.rangeᗮ} {K₁ : Submodule ℂ B.kerᗮ}
    (U₁ : B.ker ≃ₗᵢ[ℂ] H₂ᗮ) (U₂ : K₁ ≃ₗᵢ[ℂ] H₂) (U₃ : K₁ᗮ ≃ₗᵢ[ℂ] A.range) :
    (↥B.ker × (↥K₁ × ↥K₁ᗮ)) ≃L[ℂ] ((↥H₂ᗮ × ↥H₂) × ↥A.range) where
  toFun p := ((U₁ p.1, U₂ p.2.1), U₃ p.2.2)
  invFun q := (U₁.symm q.1.1, (U₂.symm q.1.2, U₃.symm q.2))
  left_inv := fun ⟨_, _, _⟩ ↦ by simp
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp
  map_add' := fun _ _ ↦ by simp
  map_smul' := fun _ _ ↦ by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def threeBlockEquiv {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (A : H →L[ℂ] H) (B : K →L[ℂ] K)
    (H₂ : Submodule ℂ A.rangeᗮ) (K₁ : Submodule ℂ B.kerᗮ)
    [CompleteSpace B.ker] [CompleteSpace K₁] [CompleteSpace A.range] [CompleteSpace H₂]
    (U₁ : B.ker ≃ₗᵢ[ℂ] H₂ᗮ) (U₂ : K₁ ≃ₗᵢ[ℂ] H₂) (U₃ : K₁ᗮ ≃ₗᵢ[ℂ] A.range) :
    K ≃L[ℂ] H :=
  (splitKerEquiv B K₁).trans
    ((threeBlockMidEquiv U₁ U₂ U₃).trans (splitRangeEquiv A H₂).symm)

private lemma splitRangeEquiv_threeBlockEquiv {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {A : H →L[ℂ] H} {B : K →L[ℂ] K}
    {H₂ : Submodule ℂ A.rangeᗮ} {K₁ : Submodule ℂ B.kerᗮ}
    [CompleteSpace B.ker] [CompleteSpace K₁] [CompleteSpace A.range] [CompleteSpace H₂]
    (U₁ : B.ker ≃ₗᵢ[ℂ] H₂ᗮ) (U₂ : K₁ ≃ₗᵢ[ℂ] H₂) (U₃ : K₁ᗮ ≃ₗᵢ[ℂ] A.range) (k : K) :
    splitRangeEquiv A H₂ ((threeBlockEquiv A B H₂ K₁ U₁ U₂ U₃ : K →L[ℂ] H) k) =
      ((U₁ (splitKerEquiv B K₁ k).1, U₂ (splitKerEquiv B K₁ k).2.1),
        U₃ (splitKerEquiv B K₁ k).2.2) :=
  (splitRangeEquiv A H₂).apply_symm_apply _

private def threeBlockLy {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : H →L[ℂ] H) (B : K →L[ℂ] K)
    (H₂ : Submodule ℂ A.rangeᗮ) (K₁ : Submodule ℂ B.kerᗮ)
    [CompleteSpace A.range] [CompleteSpace H₂] (hB_closed : IsClosed (B.range : Set K))
    (U₂ : K₁ ≃ₗᵢ[ℂ] H₂) : H →L[ℂ] K :=
  let B_res : B.kerᗮ ≃L[ℂ] B.range := B.orthogonalKerEquivRange hB_closed
  let projH₂ : H →L[ℂ] H₂ :=
    (ContinuousLinearMap.snd ℂ H₂ᗮ H₂).comp
      ((ContinuousLinearMap.fst ℂ (H₂ᗮ × H₂) A.range).comp
        (splitRangeEquiv A H₂ : H →L[ℂ] (H₂ᗮ × H₂) × A.range))
  B.range.subtypeL ∘L (B_res : B.kerᗮ →L[ℂ] B.range) ∘L K₁.subtypeL ∘L
    (U₂.symm.toContinuousLinearEquiv : H₂ →L[ℂ] K₁) ∘L projH₂

private lemma threeBlockLy_apply {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : H →L[ℂ] H) (B : K →L[ℂ] K)
    (H₂ : Submodule ℂ A.rangeᗮ) (K₁ : Submodule ℂ B.kerᗮ)
    [CompleteSpace A.range] [CompleteSpace H₂] (hB_closed : IsClosed (B.range : Set K))
    (U₂ : K₁ ≃ₗᵢ[ℂ] H₂) (h : H) :
    threeBlockLy A B H₂ K₁ hB_closed U₂ h =
      (B.orthogonalKerEquivRange hB_closed
        ((U₂.symm (splitRangeEquiv A H₂ h).1.2 : K₁) : B.kerᗮ) : K) := rfl

private def threeBlockWMap {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (B : K →L[ℂ] K) (K₁ : Submodule ℂ B.kerᗮ)
    (hB_closed : IsClosed (B.range : Set K)) : K₁ᗮ →L[ℂ] K :=
  B.range.subtypeL ∘L (B.orthogonalKerEquivRange hB_closed : B.kerᗮ →L[ℂ] B.range) ∘L
    K₁ᗮ.subtypeL

private def threeBlockTW {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (B : K →L[ℂ] K) (K₁ : Submodule ℂ B.kerᗮ)
    (hB_closed : IsClosed (B.range : Set K)) [CompleteSpace B.ker] [CompleteSpace K₁] :
    K →L[ℂ] K :=
  have : CompleteSpace ↥K₁ᗮ := K₁.isClosed_orthogonal.completeSpace_coe
  threeBlockWMap B K₁ hB_closed ∘L K₁ᗮ.orthogonalProjectionOnto ∘L
    B.kerᗮ.orthogonalProjectionOnto

private lemma threeBlockTW_apply {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (B : K →L[ℂ] K) (K₁ : Submodule ℂ B.kerᗮ)
    (hB_closed : IsClosed (B.range : Set K)) [CompleteSpace B.ker] [CompleteSpace K₁] (y : K) :
    have : CompleteSpace ↥K₁ᗮ := K₁.isClosed_orthogonal.completeSpace_coe
    threeBlockTW B K₁ hB_closed y =
      threeBlockWMap B K₁ hB_closed
        (K₁ᗮ.orthogonalProjectionOnto (B.kerᗮ.orthogonalProjectionOnto y)) := rfl

private lemma threeBlockEquiv_ker {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : H →L[ℂ] H} {B : K →L[ℂ] K}
    {H₂ : Submodule ℂ A.rangeᗮ} {K₁ : Submodule ℂ B.kerᗮ}
    [CompleteSpace B.ker] [CompleteSpace K₁] [CompleteSpace A.range] [CompleteSpace H₂]
    (hB_closed : IsClosed (B.range : Set K))
    (U₁ : B.ker ≃ₗᵢ[ℂ] H₂ᗮ) (U₂ : K₁ ≃ₗᵢ[ℂ] H₂) (U₃ : K₁ᗮ ≃ₗᵢ[ℂ] A.range) :
    (upperTriangularOp A B (threeBlockEquiv A B H₂ K₁ U₁ U₂ U₃ : K →L[ℂ] H)).ker =
      (blockOp A 0 0 (ContinuousLinearMap.id ℂ K)).ker := by
  ext x
  simp only [LinearMap.mem_ker, coe_coe, upperTriangularOp_apply, blockOp_apply, zero_apply,
    add_zero, zero_add, id_apply]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hf : A x.fst + (threeBlockEquiv A B H₂ K₁ U₁ U₂ U₃ : K →L[ℂ] H) x.snd = 0 := by
      simpa using congrArg (fun p : WithLp 2 (H × K) ↦ p.fst) hx
    have hs : B x.snd = 0 := by
      simpa using congrArg (fun p : WithLp 2 (H × K) ↦ p.snd) hx
    rw [apply_splitKerEquiv B K₁ hB_closed] at hs
    have h2_0 : (splitKerEquiv B K₁ x.snd).2 = 0 :=
      (splitKerSubEquiv K₁).injective
        ((B.orthogonalKerEquivRange hB_closed).injective (Subtype.ext (by simpa using hs)))
    have hhf := congrArg (splitRangeEquiv A H₂) hf
    rw [map_add, map_zero,
      splitRangeEquiv_apply_mem A H₂ ⟨A x.fst, LinearMap.mem_range_self _ x.fst⟩,
      splitRangeEquiv_threeBlockEquiv] at hhf
    have h1_0 : (splitKerEquiv B K₁ x.snd).1 = 0 := by
      have hfst : U₁ (splitKerEquiv B K₁ x.snd).1 = 0 := by
        simpa using congrArg (fun p : (↥H₂ᗮ × ↥H₂) × ↥A.range ↦ p.1.1) hhf
      exact U₁.injective (hfst.trans (map_zero U₁).symm)
    have hx2_0 : x.snd = 0 :=
      (splitKerEquiv B K₁).injective (by rw [map_zero]; exact Prod.ext h1_0 h2_0)
    have hAx1 : A x.fst = 0 := by simpa [hx2_0] using hf
    exact WithLp.ofLp_injective 2 (Prod.ext hAx1 hx2_0)
  · have hf : A x.fst = 0 := by
      simpa using congrArg (fun p : WithLp 2 (H × K) ↦ p.fst) hx
    have hs : x.snd = 0 := by
      simpa using congrArg (fun p : WithLp 2 (H × K) ↦ p.snd) hx
    exact WithLp.ofLp_injective 2 (Prod.ext (by simp [hf, hs]) (by simp [hs]))

private lemma threeBlockEquiv_shear_range {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : H →L[ℂ] H} {B : K →L[ℂ] K}
    {H₂ : Submodule ℂ A.rangeᗮ} {K₁ : Submodule ℂ B.kerᗮ}
    [CompleteSpace B.ker] [CompleteSpace K₁] [CompleteSpace A.range] [CompleteSpace H₂]
    (hB_closed : IsClosed (B.range : Set K))
    (U₁ : B.ker ≃ₗᵢ[ℂ] H₂ᗮ) (U₂ : K₁ ≃ₗᵢ[ℂ] H₂) (U₃ : K₁ᗮ ≃ₗᵢ[ℂ] A.range) :
    ((lowerBlockShear (-threeBlockLy A B H₂ K₁ hB_closed U₂) :
        WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)).comp
      (upperTriangularOp A B (threeBlockEquiv A B H₂ K₁ U₁ U₂ U₃ : K →L[ℂ] H))).range =
      (blockOp (ContinuousLinearMap.id ℂ H) 0 0 (threeBlockTW B K₁ hB_closed)).range := by
  have : CompleteSpace ↥K₁ᗮ := K₁.isClosed_orthogonal.completeSpace_coe
  ext x
  simp only [LinearMap.mem_range, coe_coe, comp_apply, ContinuousLinearEquiv.coe_coe,
    lowerBlockShear_apply, upperTriangularOp_apply, neg_apply, blockOp_apply, id_apply,
    zero_apply, add_zero, zero_add]
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun ⟨p, hp⟩ ↦ ?_⟩
  · have hs : -threeBlockLy A B H₂ K₁ hB_closed U₂
        (A p.fst + (threeBlockEquiv A B H₂ K₁ U₁ U₂ U₃ : K →L[ℂ] H) p.snd) + B p.snd = x.snd := by
      simpa using congrArg (fun q : WithLp 2 (H × K) ↦ q.snd) hp
    have hLy : threeBlockLy A B H₂ K₁ hB_closed U₂
          (A p.fst + (threeBlockEquiv A B H₂ K₁ U₁ U₂ U₃ : K →L[ℂ] H) p.snd) =
        (B.orthogonalKerEquivRange hB_closed ((splitKerEquiv B K₁ p.snd).2.1 : B.kerᗮ) : K) := by
      rw [threeBlockLy_apply, map_add,
        splitRangeEquiv_apply_mem A H₂ ⟨A p.fst, LinearMap.mem_range_self _ p.fst⟩,
        splitRangeEquiv_threeBlockEquiv]
      simp
    have hBp : B p.snd =
        (B.orthogonalKerEquivRange hB_closed ((splitKerEquiv B K₁ p.snd).2.1 : B.kerᗮ) : K) +
          (B.orthogonalKerEquivRange hB_closed ((splitKerEquiv B K₁ p.snd).2.2 : B.kerᗮ) : K) := by
      rw [apply_splitKerEquiv B K₁ hB_closed, splitKerSubEquiv_apply, map_add, Submodule.coe_add]
    rw [hLy, hBp, neg_add_cancel_left] at hs
    let k' : K := ((splitKerEquiv B K₁ p.snd).2.2 : B.kerᗮ)
    have hk'_proj : K₁ᗮ.orthogonalProjectionOnto (B.kerᗮ.orthogonalProjectionOnto k') =
        (splitKerEquiv B K₁ p.snd).2.2 := by
      have h1 : B.kerᗮ.orthogonalProjectionOnto k' = ((splitKerEquiv B K₁ p.snd).2.2 : B.kerᗮ) :=
        Subtype.ext (by
          rw [Submodule.coe_orthogonalProjectionOnto_apply]
          exact Submodule.starProjection_eq_self_iff.mpr
            ((splitKerEquiv B K₁ p.snd).2.2 : B.kerᗮ).2)
      rw [h1]
      exact Subtype.ext (by
        rw [Submodule.coe_orthogonalProjectionOnto_apply]
        exact Submodule.starProjection_eq_self_iff.mpr (splitKerEquiv B K₁ p.snd).2.2.2)
    refine ⟨WithLp.toLp 2 (x.fst, k'), WithLp.ofLp_injective 2 (Prod.ext rfl ?_)⟩
    change threeBlockTW B K₁ hB_closed k' = x.snd
    rw [threeBlockTW_apply, hk'_proj]
    exact hs
  · have hs : threeBlockTW B K₁ hB_closed p.snd = x.snd := by
      simpa using congrArg (fun q : WithLp 2 (H × K) ↦ q.snd) hp
    let k₂ : K₁ᗮ := K₁ᗮ.orthogonalProjectionOnto (B.kerᗮ.orthogonalProjectionOnto p.snd)
    let k₀ : B.ker := U₁.symm (splitRangeEquiv A H₂ x.fst).1.1
    let k₁ : K₁ := U₂.symm (splitRangeEquiv A H₂ x.fst).1.2
    let k : K := (splitKerEquiv B K₁).symm (k₀, (k₁, k₂))
    have heKk : splitKerEquiv B K₁ k = (k₀, (k₁, k₂)) :=
      (splitKerEquiv B K₁).apply_symm_apply _
    have hdiff_mem : x.fst - (threeBlockEquiv A B H₂ K₁ U₁ U₂ U₃ : K →L[ℂ] H) k ∈ A.range := by
      have h1 : (splitRangeEquiv A H₂
          (x.fst - (threeBlockEquiv A B H₂ K₁ U₁ U₂ U₃ : K →L[ℂ] H) k)).1 = 0 := by
        rw [map_sub, splitRangeEquiv_threeBlockEquiv, heKk]
        exact Prod.ext (sub_eq_zero.mpr (U₁.apply_symm_apply _).symm)
          (sub_eq_zero.mpr (U₂.apply_symm_apply _).symm)
      have h2 : splitRangeEquiv A H₂
            (x.fst - (threeBlockEquiv A B H₂ K₁ U₁ U₂ U₃ : K →L[ℂ] H) k) =
          splitRangeEquiv A H₂ ((splitRangeEquiv A H₂
            (x.fst - (threeBlockEquiv A B H₂ K₁ U₁ U₂ U₃ : K →L[ℂ] H) k)).2 : H) := by
        rw [splitRangeEquiv_apply_mem]
        exact Prod.ext h1 rfl
      have h3 : x.fst - (threeBlockEquiv A B H₂ K₁ U₁ U₂ U₃ : K →L[ℂ] H) k =
          ((splitRangeEquiv A H₂
            (x.fst - (threeBlockEquiv A B H₂ K₁ U₁ U₂ U₃ : K →L[ℂ] H) k)).2 : H) :=
        (splitRangeEquiv A H₂).injective h2
      rw [h3]
      exact (splitRangeEquiv A H₂ _).2.2
    obtain ⟨h, hh⟩ := hdiff_mem
    have hAhQk : A h + (threeBlockEquiv A B H₂ K₁ U₁ U₂ U₃ : K →L[ℂ] H) k = x.fst := by
      have h' : A h = x.fst - (threeBlockEquiv A B H₂ K₁ U₁ U₂ U₃ : K →L[ℂ] H) k := hh
      rw [h', sub_add_cancel]
    refine ⟨WithLp.toLp 2 (h, k), WithLp.ofLp_injective 2 (Prod.ext hAhQk ?_)⟩
    change -threeBlockLy A B H₂ K₁ hB_closed U₂
      (A h + (threeBlockEquiv A B H₂ K₁ U₁ U₂ U₃ : K →L[ℂ] H) k) + B k = x.snd
    rw [hAhQk, apply_splitKerEquiv B K₁ hB_closed, heKk, splitKerSubEquiv_apply, map_add,
      Submodule.coe_add]
    have hLy : threeBlockLy A B H₂ K₁ hB_closed U₂ x.fst =
        (B.orthogonalKerEquivRange hB_closed (k₁ : B.kerᗮ) : K) := by
      rw [threeBlockLy_apply]
    rw [hLy, neg_add_cancel_left]
    exact hs

private lemma threeBlockTW_range {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (B : K →L[ℂ] K) (K₁ : Submodule ℂ B.kerᗮ)
    (hB_closed : IsClosed (B.range : Set K)) [CompleteSpace B.ker] [CompleteSpace K₁] :
    (threeBlockTW B K₁ hB_closed).range = (threeBlockWMap B K₁ hB_closed).range := by
  have : CompleteSpace ↥K₁ᗮ := K₁.isClosed_orthogonal.completeSpace_coe
  refine le_antisymm (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · obtain ⟨k, rfl⟩ := hz; exact ⟨_, rfl⟩
  · obtain ⟨k₂, rfl⟩ := hz
    refine ⟨((k₂ : B.kerᗮ) : K), ?_⟩
    change threeBlockTW B K₁ hB_closed ((k₂ : B.kerᗮ) : K) = threeBlockWMap B K₁ hB_closed k₂
    rw [threeBlockTW_apply]
    congr 1
    have h1 : B.kerᗮ.orthogonalProjectionOnto ((k₂ : B.kerᗮ) : K) = (k₂ : B.kerᗮ) :=
      Subtype.ext (by
        rw [Submodule.coe_orthogonalProjectionOnto_apply]
        exact Submodule.starProjection_eq_self_iff.mpr (k₂ : B.kerᗮ).2)
    rw [h1]
    exact Subtype.ext (by
      rw [Submodule.coe_orthogonalProjectionOnto_apply]
      exact Submodule.starProjection_eq_self_iff.mpr k₂.2)

private lemma threeBlockWMap_cofg_and_finrank {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (B : K →L[ℂ] K) (K₁ : Submodule ℂ B.kerᗮ)
    (hB_closed : IsClosed (B.range : Set K)) [CompleteSpace K₁]
    (hB_fin : B.range.CoFG) [FiniteDimensional ℂ K₁] :
    (threeBlockWMap B K₁ hB_closed).range.CoFG ∧
      Module.finrank ℂ (K ⧸ (threeBlockWMap B K₁ hB_closed).range) =
        B.deficiency.toNat + Module.finrank ℂ K₁ := by
  have hW_le_B : (threeBlockWMap B K₁ hB_closed).range ≤ B.range := by
    rintro z ⟨k₂, rfl⟩; exact (B.orthogonalKerEquivRange hB_closed (k₂ : B.kerᗮ)).2
  let q₁ : (K ⧸ (threeBlockWMap B K₁ hB_closed).range) →ₗ[ℂ] K ⧸ B.range :=
    Submodule.factor hW_le_B
  have hq₁_surj : Function.Surjective q₁ := Submodule.factor_surjective hW_le_B
  let emb₁ : K₁ →ₗ[ℂ] K :=
    (B.range.subtypeL ∘L (B.orthogonalKerEquivRange hB_closed : B.kerᗮ →L[ℂ] B.range) ∘L
      K₁.subtypeL).toLinearMap
  let φK₁ : K₁ →ₗ[ℂ] LinearMap.ker q₁ :=
    LinearMap.codRestrict (LinearMap.ker q₁)
      ((threeBlockWMap B K₁ hB_closed).range.mkQ.comp emb₁) fun k₁ ↦ by
      rw [LinearMap.mem_ker]
      change Submodule.Quotient.mk (emb₁ k₁) = (0 : K ⧸ B.range)
      rw [Submodule.Quotient.mk_eq_zero]
      exact (B.orthogonalKerEquivRange hB_closed (k₁ : B.kerᗮ)).2
  have hφK₁_bij : Function.Bijective φK₁ := by
    refine ⟨?_, ?_⟩
    · intro a b hab
      have hsub : Submodule.Quotient.mk (emb₁ a) =
          (Submodule.Quotient.mk (emb₁ b) : K ⧸ (threeBlockWMap B K₁ hB_closed).range) :=
        congrArg Subtype.val hab
      rw [Submodule.Quotient.eq] at hsub
      obtain ⟨k₂, hk₂⟩ := hsub
      have hk₂' : (B.orthogonalKerEquivRange hB_closed (k₂ : B.kerᗮ) : K) =
          (B.orthogonalKerEquivRange hB_closed ((a - b : K₁) : B.kerᗮ) : K) := by
        simpa [threeBlockWMap, emb₁, map_sub] using hk₂
      have h2 : B.orthogonalKerEquivRange hB_closed (k₂ : B.kerᗮ) =
          B.orthogonalKerEquivRange hB_closed ((a - b : K₁) : B.kerᗮ) :=
        Subtype.ext hk₂'
      have h3 : (k₂ : B.kerᗮ) = ((a - b : K₁) : B.kerᗮ) :=
        (B.orthogonalKerEquivRange hB_closed).injective h2
      have hdisj : ((a - b : K₁) : B.kerᗮ) = 0 := by
        have hmem1 : ((a - b : K₁) : B.kerᗮ) ∈ K₁ := (a - b).2
        have hmem2 : ((a - b : K₁) : B.kerᗮ) ∈ K₁ᗮ := h3 ▸ k₂.2
        exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp hmem2 _ hmem1)
      exact sub_eq_zero.mp (Subtype.ext hdisj)
    · rintro ⟨q, hq⟩
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      have hz_mem : z ∈ B.range :=
        (Submodule.Quotient.mk_eq_zero B.range).mp (LinearMap.mem_ker.mp hq)
      let y : B.kerᗮ := (B.orthogonalKerEquivRange hB_closed).symm ⟨z, hz_mem⟩
      let k₁ : K₁ := K₁.orthogonalProjectionOnto y
      let k₂ : K₁ᗮ := K₁ᗮ.orthogonalProjectionOnto y
      have hy_split : (k₁ : B.kerᗮ) + (k₂ : B.kerᗮ) = y := by
        rw [Submodule.coe_orthogonalProjectionOnto_apply,
          Submodule.coe_orthogonalProjectionOnto_apply]
        exact Submodule.starProjection_add_starProjection_orthogonal y
      refine ⟨k₁, Subtype.ext ?_⟩
      change Submodule.Quotient.mk (emb₁ k₁) =
        (Submodule.Quotient.mk z : K ⧸ (threeBlockWMap B K₁ hB_closed).range)
      rw [Submodule.Quotient.eq]
      refine ⟨-k₂, ?_⟩
      have hBy : (B.orthogonalKerEquivRange hB_closed y : K) = z :=
        congrArg Subtype.val ((B.orthogonalKerEquivRange hB_closed).apply_symm_apply ⟨z, hz_mem⟩)
      change (B.orthogonalKerEquivRange hB_closed ((-k₂ : K₁ᗮ) : B.kerᗮ) : K) =
        (B.orthogonalKerEquivRange hB_closed (k₁ : B.kerᗮ) : K) - z
      rw [← hBy, ← hy_split, map_add, Submodule.coe_add, Submodule.coe_neg, map_neg,
        Submodule.coe_neg]
      abel
  have : FiniteDimensional ℂ (LinearMap.ker q₁) :=
    (LinearEquiv.ofBijective φK₁ hφK₁_bij).finiteDimensional
  have : FiniteDimensional ℂ (K ⧸ B.range) := hB_fin
  have : FiniteDimensional ℂ
      ((K ⧸ (threeBlockWMap B K₁ hB_closed).range) ⧸ LinearMap.ker q₁) :=
    (LinearMap.quotKerEquivOfSurjective q₁ hq₁_surj).symm.finiteDimensional
  have hcofg : (threeBlockWMap B K₁ hB_closed).range.CoFG :=
    Module.Finite.of_submodule_quotient (LinearMap.ker q₁)
  refine ⟨hcofg, ?_⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker q₁
  rw [LinearMap.range_eq_top.mpr hq₁_surj, finrank_top] at h1
  have h2 : Module.finrank ℂ (LinearMap.ker q₁) = Module.finrank ℂ K₁ :=
    (LinearEquiv.ofBijective φK₁ hφK₁_bij).symm.finrank_eq
  have h3 : Module.finrank ℂ (K ⧸ B.range) = B.deficiency.toNat := by
    rw [deficiency_def, LinearMap.toNat_deficiency_eq_finrank]
  omega

end Lemma1Case2Helpers

section HilbertMatrixCompletions

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [SeparableSpace K]

/-- Helper for Lemma 1 Case 2: given `K₁ ≤ B.kerᗮ` finite-dimensional of dimension `l` and
`H₂ ≤ A.rangeᗮ` of dimension `l` with infinite complements, construct invertible `Q : K →L[ℂ] H`
mapping `B.ker ≃ H₂ᗮ`, `K₁ ≃ H₂`, and `K₁ᗮ ≃ A.range`, and verify `α(M_Q) = α(A)` and
`β(M_Q) = β(B) + l`. -/
private lemma exists_invertible_weyl_of_beta_le_alpha (hH : ¬ FiniteDimensional ℂ H)
    (hK : ¬ FiniteDimensional ℂ K) {A : H →L[ℂ] H} {B : K →L[ℂ] K}
    (hA_up : A.IsUpperSemiFredholm) (hB_low : B.IsLowerSemiFredholm)
    (hA_def : A.deficiency = ⊤) (hB_nul : B.nullity = ⊤)
    (hle : B.deficiency ≤ A.nullity) :
    ∃ Q : K →L[ℂ] H, Q.IsInvertible ∧ (upperTriangularOp A B Q).IsWeyl := by
  have : CompleteSpace A.range := hA_up.isClosed_range.completeSpace_coe
  have : CompleteSpace B.ker := B.isClosed_ker.completeSpace_coe
  have hA_fin : FiniteDimensional ℂ A.ker := hA_up.finite_ker
  have hB_fin : B.range.CoFG := hB_low.finite_coker
  have hna_lt : A.nullity < ⊤ := (nullity_lt_top_iff A).mpr hA_fin
  have hdb_lt : B.deficiency < ⊤ := (deficiency_lt_top_iff B).mpr hB_fin
  let l : ℕ := A.nullity.toNat - B.deficiency.toNat
  have hle_nat : B.deficiency.toNat ≤ A.nullity.toNat := by
    rw [← ENat.natCast_toNat hdb_lt.ne, ← ENat.natCast_toNat hna_lt.ne] at hle
    exact_mod_cast hle
  have hBrange_inf : ¬ FiniteDimensional ℂ B.range := by
    intro hfin
    have : FiniteDimensional ℂ (K ⧸ B.range) := hB_fin
    exact hK (Module.Finite.of_submodule_quotient B.range)
  have hBker_orth_inf : ¬ FiniteDimensional ℂ B.kerᗮ := fun hfin ↦
    hBrange_inf (B.orthogonalKerEquivRange hB_low.isClosed_range).toLinearEquiv.finiteDimensional
  have hArange_inf : ¬ FiniteDimensional ℂ A.range := by
    intro hfin
    have h1 : FiniteDimensional ℂ A.kerᗮ :=
      (A.orthogonalKerEquivRange hA_up.isClosed_range).symm.toLinearEquiv.finiteDimensional
    have : FiniteDimensional ℂ (WithLp 2 (A.ker × A.kerᗮ)) := inferInstance
    exact hH A.ker.orthogonalDecomposition.symm.toLinearEquiv.finiteDimensional
  have hArange_orth_inf : ¬ FiniteDimensional ℂ A.rangeᗮ := by
    intro hfin
    have hdef : A.deficiency < ⊤ := by
      rw [deficiency_eq_toENat_rank_orthogonal_range A hA_up.isClosed_range, Cardinal.toENat_lt_top]
      exact Module.rank_lt_aleph0 ℂ A.rangeᗮ
    exact hdef.ne hA_def
  have hBker_inf : ¬ FiniteDimensional ℂ B.ker := (nullity_eq_top_iff B).mp hB_nul
  obtain ⟨H₂, hH₂_closed, hH₂_rank, hH₂_orth_inf⟩ :=
    exists_closed_submodule_toENat_rank_eq_and_infinite_orthogonal (𝕜 := ℂ) (E := A.rangeᗮ)
      hArange_orth_inf (l : ℕ∞)
  obtain ⟨K₁, hK₁_closed, hK₁_rank, hK₁_orth_inf⟩ :=
    exists_closed_submodule_toENat_rank_eq_and_infinite_orthogonal (𝕜 := ℂ) (E := B.kerᗮ)
      hBker_orth_inf (l : ℕ∞)
  have : FiniteDimensional ℂ H₂ := by
    rw [FiniteDimensional, ← Module.rank_lt_aleph0_iff, ← Cardinal.toENat_lt_top, hH₂_rank]
    exact ENat.natCast_lt_top l
  have : FiniteDimensional ℂ K₁ := by
    rw [FiniteDimensional, ← Module.rank_lt_aleph0_iff, ← Cardinal.toENat_lt_top, hK₁_rank]
    exact ENat.natCast_lt_top l
  have : CompleteSpace H₂ := hH₂_closed.completeSpace_coe
  have : CompleteSpace K₁ := hK₁_closed.completeSpace_coe
  have hrank1 : Cardinal.toENat (Module.rank ℂ B.ker) =
      Cardinal.toENat (Module.rank ℂ H₂ᗮ) := by
    rw [Cardinal.toENat_eq_top.mpr (not_lt.mp (by rwa [Module.rank_lt_aleph0_iff])),
      Cardinal.toENat_eq_top.mpr (not_lt.mp (by rwa [Module.rank_lt_aleph0_iff]))]
  have hrank2 : Cardinal.toENat (Module.rank ℂ K₁) = Cardinal.toENat (Module.rank ℂ H₂) := by
    rw [hK₁_rank, hH₂_rank]
  have hrank3 : Cardinal.toENat (Module.rank ℂ K₁ᗮ) = Cardinal.toENat (Module.rank ℂ A.range) := by
    rw [Cardinal.toENat_eq_top.mpr (not_lt.mp (by rwa [Module.rank_lt_aleph0_iff])),
      Cardinal.toENat_eq_top.mpr (not_lt.mp (by rwa [Module.rank_lt_aleph0_iff]))]
  obtain ⟨U₁⟩ := nonempty_linearIsometryEquiv_of_toENat_rank_eq hrank1
  obtain ⟨U₂⟩ := nonempty_linearIsometryEquiv_of_toENat_rank_eq hrank2
  obtain ⟨U₃⟩ := nonempty_linearIsometryEquiv_of_toENat_rank_eq hrank3
  let Qequiv : K ≃L[ℂ] H := threeBlockEquiv A B H₂ K₁ U₁ U₂ U₃
  let Q : K →L[ℂ] H := (Qequiv : K →L[ℂ] H)
  let S : WithLp 2 (H × K) ≃L[ℂ] WithLp 2 (H × K) :=
    lowerBlockShear (-threeBlockLy A B H₂ K₁ hB_low.isClosed_range U₂)
  have hker := threeBlockEquiv_ker hB_low.isClosed_range U₁ U₂ U₃
  have hS_range := threeBlockEquiv_shear_range hB_low.isClosed_range U₁ U₂ U₃
  have hTW_range := threeBlockTW_range B K₁ hB_low.isClosed_range
  obtain ⟨hW_cofg, hW_finrank⟩ :=
    threeBlockWMap_cofg_and_finrank B K₁ hB_low.isClosed_range hB_fin
  have hK₁_finrank : Module.finrank ℂ K₁ = l := by
    have hK₁' : Cardinal.toENat (Module.rank ℂ K₁) = (Module.finrank ℂ K₁ : ℕ∞) := by
      rw [← Module.finrank_eq_rank ℂ K₁]; simp
    rw [hK₁'] at hK₁_rank
    exact_mod_cast hK₁_rank
  have hM_nul : (upperTriangularOp A B Q).nullity = A.nullity := by
    have heq : (upperTriangularOp A B Q).nullity =
        (blockOp A 0 0 (ContinuousLinearMap.id ℂ K)).nullity := by
      rw [nullity_def, nullity_def, LinearMap.nullity_def, LinearMap.nullity_def]
      exact congrArg (fun M : Submodule ℂ (WithLp 2 (H × K)) ↦ Cardinal.toENat (Module.rank ℂ M))
        hker
    rw [heq, nullity_blockOp_diag]
    have hid : (ContinuousLinearMap.id ℂ K).nullity = 0 :=
      (nullity_eq_zero_iff _).mpr (by simp)
    rw [hid, add_zero]
  have hM_def : (upperTriangularOp A B Q).deficiency = A.nullity := by
    have h1 : (upperTriangularOp A B Q).deficiency =
        ((S : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)).comp (upperTriangularOp A B Q)).deficiency :=
      (deficiency_equiv_comp _ S).symm
    have h2 : ((S : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)).comp
        (upperTriangularOp A B Q)).deficiency =
        (blockOp (ContinuousLinearMap.id ℂ H) 0 0
          (threeBlockTW B K₁ hB_low.isClosed_range)).deficiency := by
      rw [deficiency_def, deficiency_def, LinearMap.deficiency_def, LinearMap.deficiency_def]
      exact congrArg (fun M : Submodule ℂ (WithLp 2 (H × K)) ↦
        Cardinal.toENat (Module.rank ℂ (WithLp 2 (H × K) ⧸ M))) hS_range
    rw [h1, h2, deficiency_blockOp_diag]
    have hid : (ContinuousLinearMap.id ℂ H).deficiency = 0 :=
      (deficiency_eq_zero_iff _).mpr (by simp)
    rw [hid, zero_add, deficiency_def, LinearMap.deficiency_def, hTW_range]
    have : FiniteDimensional ℂ (K ⧸ (threeBlockWMap B K₁ hB_low.isClosed_range).range) := hW_cofg
    rw [← Module.finrank_eq_rank ℂ (K ⧸ (threeBlockWMap B K₁ hB_low.isClosed_range).range),
      hW_finrank, hK₁_finrank, show B.deficiency.toNat + l = A.nullity.toNat by omega]
    simp [ENat.natCast_toNat hna_lt.ne]
  have hM_fred : (upperTriangularOp A B Q).IsFredholm := by
    refine IsFredholm.of_finite_ker_coker _ ?_ ?_
    · rw [← nullity_lt_top_iff, hM_nul]; exact hna_lt
    · change (upperTriangularOp A B Q).range.CoFG
      rw [← deficiency_lt_top_iff, hM_def]; exact hna_lt
  refine ⟨Q, ⟨Qequiv, rfl⟩, isWeyl_iff.mpr ⟨hM_fred, ?_⟩⟩
  rw [index_def, LinearMap.index_eq_toNat_nullity_sub_toNat_deficiency]
  change ((upperTriangularOp A B Q).nullity.toNat : ℤ) -
      ((upperTriangularOp A B Q).deficiency.toNat : ℤ) = 0
  rw [hM_nul, hM_def, sub_self]

/-! ### 2. Lemma 1 and Theorem 1 (Weyl Spectrum) -/

/-- **Lemma 1**: for $(A, B) \in B(H) \times B(K)$ on infinite-dimensional complex separable
Hilbert spaces $H$ and $K$, the following four conditions are equivalent:
1. there exists $C \in B(K, H)$ with $M_C \in \Phi_0(H \oplus K)$;
2. $A \in \Phi_+(H)$, $B \in \Phi_-(K)$, and $\alpha(A) + \alpha(B) = \beta(A) + \beta(B)$;
3. there exists invertible $Q \in G(K, H)$ with $M_Q \in \Phi_0(H \oplus K)$;
4. there exists Fredholm $Q \in \Phi(K, H)$ with $M_Q \in \Phi_0(H \oplus K)$. -/
theorem exists_upperTriangularOp_isWeyl_tfae (hH : ¬ FiniteDimensional ℂ H)
    (hK : ¬ FiniteDimensional ℂ K) (A : H →L[ℂ] H) (B : K →L[ℂ] K) :
    List.TFAE [
      ∃ C : K →L[ℂ] H, (upperTriangularOp A B C).IsWeyl,
      A.IsUpperSemiFredholm ∧ B.IsLowerSemiFredholm ∧
        A.nullity + B.nullity = A.deficiency + B.deficiency,
      ∃ Q : K →L[ℂ] H, Q.IsInvertible ∧ (upperTriangularOp A B Q).IsWeyl,
      ∃ Q : K →L[ℂ] H, Q.IsFredholm ∧ (upperTriangularOp A B Q).IsWeyl
    ] := by
  tfae_have 1 → 2 := fun ⟨C, hC⟩ ↦ weyl_upperTriangularOp_necessity hC
  tfae_have 2 → 3 := by
    rintro ⟨hA_up, hB_low, hsum⟩
    by_cases hA_fred : A.IsFredholm
    · have hda_lt : A.deficiency < ⊤ := (deficiency_lt_top_iff A).mpr hA_fred.finite_coker
      have hdb_lt : B.deficiency < ⊤ := (deficiency_lt_top_iff B).mpr hB_low.finite_coker
      have hnb_lt : B.nullity < ⊤ := by
        by_contra htop
        rw [not_lt_top_iff] at htop
        rw [htop, add_top] at hsum
        exact (ENat.add_lt_top.mpr ⟨hda_lt, hdb_lt⟩).ne hsum.symm
      have hB_fred : B.IsFredholm :=
        (isFredholm_iff_isUpperSemiFredholm_and_isLowerSemiFredholm B).mpr
          ⟨(isUpperSemiFredholm_iff_isClosed_range_and_finite_ker B).mpr
            ⟨hB_low.isClosed_range, (nullity_lt_top_iff B).mp hnb_lt⟩, hB_low⟩
      have hrank : Cardinal.toENat (Module.rank ℂ K) = Cardinal.toENat (Module.rank ℂ H) := by
        rw [Cardinal.toENat_eq_top.mpr (not_lt.mp (by rwa [Module.rank_lt_aleph0_iff])),
          Cardinal.toENat_eq_top.mpr (not_lt.mp (by rwa [Module.rank_lt_aleph0_iff]))]
      obtain ⟨U⟩ := nonempty_linearIsometryEquiv_of_toENat_rank_eq hrank
      refine ⟨(U.toContinuousLinearEquiv : K →L[ℂ] H), ⟨U.toContinuousLinearEquiv, rfl⟩,
        isWeyl_iff.mpr ⟨isFredholm_upperTriangularOp_of_both hA_fred hB_fred _, ?_⟩⟩
      rw [index_upperTriangularOp_of_both hA_fred hB_fred _]
      have hna_lt : A.nullity < ⊤ := (nullity_lt_top_iff A).mpr hA_fred.finite_ker
      rw [← ENat.natCast_toNat hna_lt.ne, ← ENat.natCast_toNat hnb_lt.ne,
        ← ENat.natCast_toNat hda_lt.ne, ← ENat.natCast_toNat hdb_lt.ne] at hsum
      have hnat : A.nullity.toNat + B.nullity.toNat = A.deficiency.toNat + B.deficiency.toNat := by
        exact_mod_cast hsum
      rw [index_def, index_def, LinearMap.index_eq_toNat_nullity_sub_toNat_deficiency,
        LinearMap.index_eq_toNat_nullity_sub_toNat_deficiency]
      change (A.nullity.toNat : ℤ) - (A.deficiency.toNat : ℤ) +
        ((B.nullity.toNat : ℤ) - (B.deficiency.toNat : ℤ)) = 0
      omega
    · have hA_def : A.deficiency = ⊤ := by
        rw [deficiency_eq_top_iff]
        intro hc
        exact hA_fred ((isFredholm_iff_isUpperSemiFredholm_and_isLowerSemiFredholm A).mpr
          ⟨hA_up, (isLowerSemiFredholm_iff_cofg_range A).mpr hc⟩)
      have hB_nul : B.nullity = ⊤ := by
        rw [hA_def, top_add] at hsum
        have hna_lt : A.nullity < ⊤ := (nullity_lt_top_iff A).mpr hA_up.finite_ker
        by_contra hlt
        exact (ENat.add_lt_top.mpr ⟨hna_lt, lt_top_iff_ne_top.mpr hlt⟩).ne hsum
      rcases le_total B.deficiency A.nullity with hle | hle
      · exact exists_invertible_weyl_of_beta_le_alpha hH hK hA_up hB_low hA_def hB_nul hle
      · have hB'_up : (B†).IsUpperSemiFredholm := (isUpperSemiFredholm_adjoint_iff B).mpr hB_low
        have hA'_low : (A†).IsLowerSemiFredholm := (isLowerSemiFredholm_adjoint_iff A).mpr hA_up
        have hB'_def : (B†).deficiency = ⊤ := by
          rw [deficiency_adjoint_eq_nullity B hB_low.isClosed_range]; exact hB_nul
        have hA'_nul : (A†).nullity = ⊤ := by
          rw [nullity_adjoint_eq_deficiency A hA_up.isClosed_range]; exact hA_def
        have hle' : (A†).deficiency ≤ (B†).nullity := by
          rw [deficiency_adjoint_eq_nullity A hA_up.isClosed_range,
            nullity_adjoint_eq_deficiency B hB_low.isClosed_range]
          exact hle
        obtain ⟨Q', hQ'_inv, hQ'_weyl⟩ :=
          exists_invertible_weyl_of_beta_le_alpha hK hH hB'_up hA'_low hB'_def hA'_nul hle'
        refine ⟨Q'†, isInvertible_adjoint_iff.mpr hQ'_inv, ?_⟩
        rw [← isWeyl_adjoint_iff]
        have hconj : ((prodL2Swap ℂ H K).toContinuousLinearEquiv :
              WithLp 2 (H × K) →L[ℂ] WithLp 2 (K × H)).comp
            ((upperTriangularOp A B (Q'†))†.comp
              ((prodL2Swap ℂ H K).symm.toContinuousLinearEquiv :
                WithLp 2 (K × H) →L[ℂ] WithLp 2 (H × K))) =
            upperTriangularOp (B†) (A†) Q' := by
          simpa [adjoint_adjoint] using adjoint_upperTriangularOp_conj A B (Q'†)
        have h' := (hQ'_weyl.equiv_comp (prodL2Swap ℂ H K).symm.toContinuousLinearEquiv).comp_equiv
          (prodL2Swap ℂ H K).toContinuousLinearEquiv
        rw [← hconj] at h'
        convert h' using 1
        ext x; rfl
  tfae_have 3 → 4 := fun ⟨Q, hQ, hW⟩ ↦ ⟨Q, hQ.isFredholm, hW⟩
  tfae_have 4 → 1 := fun ⟨Q, _, hW⟩ ↦ ⟨Q, hW⟩
  tfae_finish

/-- **Theorem 1**: for $(A, B) \in B(H) \times B(K)$ on infinite-dimensional complex separable
Hilbert spaces $H$ and $K$,
$$\bigcap_{C \in \Phi(K, H)} \sigma_w(M_C) = \bigcap_{C \in G(K, H)} \sigma_w(M_C)
= \bigcap_{C \in B(K, H)} \sigma_w(M_C)
= \sigma_{SF+}(A) \cup \sigma_{SF-}(B) \cup
\{\lambda \in \mathbb{C} : \alpha(A - \lambda) + \alpha(B - \lambda) \ne
\beta(A - \lambda) + \beta(B - \lambda)\}.$$ -/
theorem iInter_weylSpectrum_upperTriangularOp (hH : ¬ FiniteDimensional ℂ H)
    (hK : ¬ FiniteDimensional ℂ K) (A : H →L[ℂ] H) (B : K →L[ℂ] K) :
    (⋂ C : {C : K →L[ℂ] H // C.IsFredholm}, weylSpectrum ℂ (upperTriangularOp A B C.1)) =
      (⋂ C : {C : K →L[ℂ] H // C.IsInvertible}, weylSpectrum ℂ (upperTriangularOp A B C.1)) ∧
    (⋂ C : {C : K →L[ℂ] H // C.IsInvertible}, weylSpectrum ℂ (upperTriangularOp A B C.1)) =
      (⋂ C : K →L[ℂ] H, weylSpectrum ℂ (upperTriangularOp A B C)) ∧
    (⋂ C : K →L[ℂ] H, weylSpectrum ℂ (upperTriangularOp A B C)) =
      upperSemiFredholmSpectrum ℂ A ∪ lowerSemiFredholmSpectrum ℂ B ∪
        {μ : ℂ | (A - μ • (1 : H →L[ℂ] H)).nullity + (B - μ • (1 : K →L[ℂ] K)).nullity ≠
          (A - μ • (1 : H →L[ℂ] H)).deficiency + (B - μ • (1 : K →L[ℂ] K)).deficiency} := by
  have htfae (μ : ℂ) := exists_upperTriangularOp_isWeyl_tfae hH hK
    (A - μ • (1 : H →L[ℂ] H)) (B - μ • (1 : K →L[ℂ] K))
  have h43 : ∀ μ : ℂ, (μ ∈ ⋂ C : {C : K →L[ℂ] H // C.IsFredholm},
        weylSpectrum ℂ (upperTriangularOp A B C.1)) ↔
      (μ ∈ ⋂ C : {C : K →L[ℂ] H // C.IsInvertible},
        weylSpectrum ℂ (upperTriangularOp A B C.1)) := fun μ ↦ by
    simp only [Set.mem_iInter, mem_weylSpectrum_iff, upperTriangularOp_sub_smul_one, Subtype.forall]
    have h34 := not_congr ((htfae μ).out 3 4)
    push Not at h34
    exact h34.symm
  have h31 : ∀ μ : ℂ, (μ ∈ ⋂ C : {C : K →L[ℂ] H // C.IsInvertible},
        weylSpectrum ℂ (upperTriangularOp A B C.1)) ↔
      (μ ∈ ⋂ C : K →L[ℂ] H, weylSpectrum ℂ (upperTriangularOp A B C)) := fun μ ↦ by
    simp only [Set.mem_iInter, mem_weylSpectrum_iff, upperTriangularOp_sub_smul_one, Subtype.forall]
    have h13 := not_congr ((htfae μ).out 1 3)
    push Not at h13
    exact h13.symm
  have h12 : ∀ μ : ℂ, (μ ∈ ⋂ C : K →L[ℂ] H, weylSpectrum ℂ (upperTriangularOp A B C)) ↔
      μ ∈ upperSemiFredholmSpectrum ℂ A ∪ lowerSemiFredholmSpectrum ℂ B ∪
        {μ : ℂ | (A - μ • (1 : H →L[ℂ] H)).nullity + (B - μ • (1 : K →L[ℂ] K)).nullity ≠
          (A - μ • (1 : H →L[ℂ] H)).deficiency + (B - μ • (1 : K →L[ℂ] K)).deficiency} := fun μ ↦ by
    simp only [Set.mem_iInter, mem_weylSpectrum_iff, upperTriangularOp_sub_smul_one,
      Set.mem_union, mem_upperSemiFredholmSpectrum_iff, mem_lowerSemiFredholmSpectrum_iff,
      Set.mem_ofPred_eq]
    have h12' := not_congr ((htfae μ).out 1 2)
    rw [← not_exists, h12']
    tauto
  exact ⟨Set.ext h43, Set.ext h31, Set.ext h12⟩

/-! ### 3. Lemma 2 and Theorem 2 (Essential Spectrum) -/

/-- **Lemma 2**: for $(A, B) \in B(H) \times B(K)$ on infinite-dimensional complex separable
Hilbert spaces $H$ and $K$, the following four conditions are equivalent:
1. there exists $C \in B(K, H)$ with $M_C \in \Phi(H \oplus K)$;
2. $(A \in \Phi(H) \land B \in \Phi(K)) \lor (A \in \Phi_+(H) \land B \in \Phi_-(K) \land
   \beta(A) = \alpha(B) = \infty)$;
3. there exists invertible $Q \in G(K, H)$ with $M_Q \in \Phi(H \oplus K)$;
4. there exists Fredholm $Q \in \Phi(K, H)$ with $M_Q \in \Phi(H \oplus K)$. -/
theorem exists_upperTriangularOp_isFredholm_tfae (hH : ¬ FiniteDimensional ℂ H)
    (hK : ¬ FiniteDimensional ℂ K) (A : H →L[ℂ] H) (B : K →L[ℂ] K) :
    List.TFAE [
      ∃ C : K →L[ℂ] H, (upperTriangularOp A B C).IsFredholm,
      (A.IsFredholm ∧ B.IsFredholm) ∨
        (A.IsUpperSemiFredholm ∧ B.IsLowerSemiFredholm ∧ A.deficiency = ⊤ ∧ B.nullity = ⊤),
      ∃ Q : K →L[ℂ] H, Q.IsInvertible ∧ (upperTriangularOp A B Q).IsFredholm,
      ∃ Q : K →L[ℂ] H, Q.IsFredholm ∧ (upperTriangularOp A B Q).IsFredholm
    ] := by
  tfae_have 1 → 2 := by
    rintro ⟨C, hC⟩
    obtain ⟨hA_up, hB_low, hcases⟩ := isFredholm_upperTriangularOp_dichotomy hC
    exact hcases.imp id fun ⟨hAd, hBn⟩ ↦ ⟨hA_up, hB_low, hAd, hBn⟩
  tfae_have 2 → 3 := by
    rintro (⟨hA, hB⟩ | ⟨hA_up, hB_low, hA_def, hB_nul⟩)
    · have hrank : Cardinal.toENat (Module.rank ℂ K) = Cardinal.toENat (Module.rank ℂ H) := by
        rw [Cardinal.toENat_eq_top.mpr (not_lt.mp (by rwa [Module.rank_lt_aleph0_iff])),
          Cardinal.toENat_eq_top.mpr (not_lt.mp (by rwa [Module.rank_lt_aleph0_iff]))]
      obtain ⟨U⟩ := nonempty_linearIsometryEquiv_of_toENat_rank_eq hrank
      exact ⟨(U.toContinuousLinearEquiv : K →L[ℂ] H), ⟨U.toContinuousLinearEquiv, rfl⟩,
        isFredholm_upperTriangularOp_of_both hA hB _⟩
    · have : CompleteSpace A.range := hA_up.isClosed_range.completeSpace_coe
      have : CompleteSpace B.ker := B.isClosed_ker.completeSpace_coe
      have hArange_inf : ¬ FiniteDimensional ℂ A.range := by
        intro hfin
        have hA_fin : FiniteDimensional ℂ A.ker := hA_up.finite_ker
        have h1 : FiniteDimensional ℂ A.kerᗮ :=
          (A.orthogonalKerEquivRange hA_up.isClosed_range).symm.toLinearEquiv.finiteDimensional
        have : FiniteDimensional ℂ (WithLp 2 (A.ker × A.kerᗮ)) := inferInstance
        exact hH A.ker.orthogonalDecomposition.symm.toLinearEquiv.finiteDimensional
      have hBker_orth_inf : ¬ FiniteDimensional ℂ B.kerᗮ := by
        intro hfin
        have hBrange_fin : FiniteDimensional ℂ B.range :=
          (B.orthogonalKerEquivRange hB_low.isClosed_range).toLinearEquiv.finiteDimensional
        have : FiniteDimensional ℂ (K ⧸ B.range) := hB_low.finite_coker
        exact hK (Module.Finite.of_submodule_quotient B.range)
      have hrank1 : Cardinal.toENat (Module.rank ℂ B.ker) =
          Cardinal.toENat (Module.rank ℂ A.rangeᗮ) := by
        rw [← deficiency_eq_toENat_rank_orthogonal_range A hA_up.isClosed_range, hA_def,
          ← LinearMap.nullity_def, ← nullity_def, hB_nul]
      have hrank2 : Cardinal.toENat (Module.rank ℂ B.kerᗮ) =
          Cardinal.toENat (Module.rank ℂ A.range) := by
        rw [Cardinal.toENat_eq_top.mpr (not_lt.mp (by rwa [Module.rank_lt_aleph0_iff])),
          Cardinal.toENat_eq_top.mpr (not_lt.mp (by rwa [Module.rank_lt_aleph0_iff]))]
      obtain ⟨U₁⟩ := nonempty_linearIsometryEquiv_of_toENat_rank_eq hrank1
      obtain ⟨U₂⟩ := nonempty_linearIsometryEquiv_of_toENat_rank_eq hrank2
      obtain ⟨hQ_inv, _, hM_nul, hM_def⟩ := upperTriangularOp_orthBlockEquiv_ker_range
        hA_up.isClosed_range hB_low.isClosed_range U₁.toContinuousLinearEquiv
        U₂.toContinuousLinearEquiv
      refine ⟨(orthBlockEquiv U₁.toContinuousLinearEquiv U₂.toContinuousLinearEquiv : K →L[ℂ] H),
        hQ_inv, IsFredholm.of_finite_ker_coker _ ?_ ?_⟩
      · rw [← nullity_lt_top_iff, hM_nul, nullity_lt_top_iff]; exact hA_up.finite_ker
      · change (upperTriangularOp A B _).range.CoFG
        rw [← deficiency_lt_top_iff, hM_def, deficiency_lt_top_iff]
        exact hB_low.finite_coker
  tfae_have 3 → 4 := fun ⟨Q, hQ, hF⟩ ↦ ⟨Q, hQ.isFredholm, hF⟩
  tfae_have 4 → 1 := fun ⟨Q, _, hF⟩ ↦ ⟨Q, hF⟩
  tfae_finish

omit [SeparableSpace H] [SeparableSpace K] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] in
private lemma enat_min_lt_max_and_max_eq_top_iff (a b : ℕ∞) :
    (min a b < max a b ∧ max a b = ⊤) ↔ ¬ ((a < ⊤ ∧ b < ⊤) ∨ (a = ⊤ ∧ b = ⊤)) := by
  rcases eq_or_ne a ⊤ with rfl | ha <;> rcases eq_or_ne b ⊤ with rfl | hb
  · simp
  · have hblt : b < ⊤ := lt_top_iff_ne_top.mpr hb
    simp [hb, hblt]
  · have halt : a < ⊤ := lt_top_iff_ne_top.mpr ha
    simp [ha, halt]
  · have halt : a < ⊤ := lt_top_iff_ne_top.mpr ha
    have hblt : b < ⊤ := lt_top_iff_ne_top.mpr hb
    have hmax : max a b < ⊤ := max_lt halt hblt
    simp [halt, hblt, hmax.ne]

/-- **Theorem 2**: for $(A, B) \in B(H) \times B(K)$ on infinite-dimensional complex separable
Hilbert spaces $H$ and $K$,
$$\bigcap_{C \in \Phi(K, H)} \sigma_e(M_C) = \bigcap_{C \in G(K, H)} \sigma_e(M_C)
= \bigcap_{C \in B(K, H)} \sigma_e(M_C)
= \sigma_{SF+}(A) \cup \sigma_{SF-}(B) \cup
\{\lambda \in \mathbb{C} : \min(\beta(A - \lambda), \alpha(B - \lambda)) <
\max(\beta(A - \lambda), \alpha(B - \lambda)) = \infty\}.$$ -/
theorem iInter_essentialSpectrum_upperTriangularOp (hH : ¬ FiniteDimensional ℂ H)
    (hK : ¬ FiniteDimensional ℂ K) (A : H →L[ℂ] H) (B : K →L[ℂ] K) :
    (⋂ C : {C : K →L[ℂ] H // C.IsFredholm}, essentialSpectrum ℂ (upperTriangularOp A B C.1)) =
      (⋂ C : {C : K →L[ℂ] H // C.IsInvertible}, essentialSpectrum ℂ (upperTriangularOp A B C.1)) ∧
    (⋂ C : {C : K →L[ℂ] H // C.IsInvertible}, essentialSpectrum ℂ (upperTriangularOp A B C.1)) =
      (⋂ C : K →L[ℂ] H, essentialSpectrum ℂ (upperTriangularOp A B C)) ∧
    (⋂ C : K →L[ℂ] H, essentialSpectrum ℂ (upperTriangularOp A B C)) =
      upperSemiFredholmSpectrum ℂ A ∪ lowerSemiFredholmSpectrum ℂ B ∪
        {μ : ℂ | min (A - μ • (1 : H →L[ℂ] H)).deficiency (B - μ • (1 : K →L[ℂ] K)).nullity <
          max (A - μ • (1 : H →L[ℂ] H)).deficiency (B - μ • (1 : K →L[ℂ] K)).nullity ∧
          max (A - μ • (1 : H →L[ℂ] H)).deficiency (B - μ • (1 : K →L[ℂ] K)).nullity = ⊤} := by
  have htfae (μ : ℂ) := exists_upperTriangularOp_isFredholm_tfae hH hK
    (A - μ • (1 : H →L[ℂ] H)) (B - μ • (1 : K →L[ℂ] K))
  have h43 : ∀ μ : ℂ, (μ ∈ ⋂ C : {C : K →L[ℂ] H // C.IsFredholm},
        essentialSpectrum ℂ (upperTriangularOp A B C.1)) ↔
      (μ ∈ ⋂ C : {C : K →L[ℂ] H // C.IsInvertible},
        essentialSpectrum ℂ (upperTriangularOp A B C.1)) := fun μ ↦ by
    simp only [Set.mem_iInter, mem_essentialSpectrum_iff, upperTriangularOp_sub_smul_one,
      Subtype.forall]
    have h34 := not_congr ((htfae μ).out 3 4)
    push Not at h34
    exact h34.symm
  have h31 : ∀ μ : ℂ, (μ ∈ ⋂ C : {C : K →L[ℂ] H // C.IsInvertible},
        essentialSpectrum ℂ (upperTriangularOp A B C.1)) ↔
      (μ ∈ ⋂ C : K →L[ℂ] H, essentialSpectrum ℂ (upperTriangularOp A B C)) := fun μ ↦ by
    simp only [Set.mem_iInter, mem_essentialSpectrum_iff, upperTriangularOp_sub_smul_one,
      Subtype.forall]
    have h13 := not_congr ((htfae μ).out 1 3)
    push Not at h13
    exact h13.symm
  have h12 : ∀ μ : ℂ, (μ ∈ ⋂ C : K →L[ℂ] H, essentialSpectrum ℂ (upperTriangularOp A B C)) ↔
      μ ∈ upperSemiFredholmSpectrum ℂ A ∪ lowerSemiFredholmSpectrum ℂ B ∪
        {μ : ℂ | min (A - μ • (1 : H →L[ℂ] H)).deficiency (B - μ • (1 : K →L[ℂ] K)).nullity <
          max (A - μ • (1 : H →L[ℂ] H)).deficiency (B - μ • (1 : K →L[ℂ] K)).nullity ∧
          max (A - μ • (1 : H →L[ℂ] H)).deficiency
            (B - μ • (1 : K →L[ℂ] K)).nullity = ⊤} := fun μ ↦ by
    simp only [Set.mem_iInter, mem_essentialSpectrum_iff, upperTriangularOp_sub_smul_one,
      Set.mem_union, mem_upperSemiFredholmSpectrum_iff, mem_lowerSemiFredholmSpectrum_iff,
      Set.mem_ofPred_eq]
    have h12' := not_congr ((htfae μ).out 1 2)
    rw [← not_exists, h12']
    have hA_fred_iff : (A - μ • (1 : H →L[ℂ] H)).IsFredholm ↔
        (A - μ • (1 : H →L[ℂ] H)).IsUpperSemiFredholm ∧
          (A - μ • (1 : H →L[ℂ] H)).deficiency < ⊤ := by
      rw [isFredholm_iff_isUpperSemiFredholm_and_isLowerSemiFredholm,
        isLowerSemiFredholm_iff_cofg_range, deficiency_lt_top_iff]
    have hB_fred_iff : (B - μ • (1 : K →L[ℂ] K)).IsFredholm ↔
        (B - μ • (1 : K →L[ℂ] K)).IsLowerSemiFredholm ∧
          (B - μ • (1 : K →L[ℂ] K)).nullity < ⊤ := by
      rw [isFredholm_iff_isUpperSemiFredholm_and_isLowerSemiFredholm,
        isUpperSemiFredholm_iff_isClosed_range_and_finite_ker, nullity_lt_top_iff]
      exact ⟨fun ⟨⟨_, hk⟩, hl⟩ ↦ ⟨hl, hk⟩, fun ⟨hl, hk⟩ ↦ ⟨⟨hl.isClosed_range, hk⟩, hl⟩⟩
    rw [hA_fred_iff, hB_fred_iff, enat_min_lt_max_and_max_eq_top_iff]
    by_cases hA : (A - μ • (1 : H →L[ℂ] H)).IsUpperSemiFredholm <;>
      by_cases hB : (B - μ • (1 : K →L[ℂ] K)).IsLowerSemiFredholm <;>
      simp only [hA, hB, true_and, false_and, and_false, not_true_eq_false,
        not_false_eq_true, true_or, false_or, or_true, or_false]
  exact ⟨Set.ext h43, Set.ext h31, Set.ext h12⟩

/-! ### 4. Lemma 3 and Theorem 3 (Ordinary Spectrum) -/

/-- **Lemma 3**: for $(A, B) \in B(H) \times B(K)$ on infinite-dimensional complex separable
Hilbert spaces $H$ and $K$, the following four conditions are equivalent:
1. there exists $C \in B(K, H)$ with $M_C \in G(H \oplus K)$;
2. $A \in G_l(H)$, $B \in G_r(K)$, and $\beta(A) = \alpha(B)$;
3. there exists invertible $Q \in G(K, H)$ with $M_Q \in G(H \oplus K)$;
4. there exists Fredholm $Q \in \Phi(K, H)$ with $M_Q \in G(H \oplus K)$. -/
theorem exists_upperTriangularOp_isInvertible_tfae (hH : ¬ FiniteDimensional ℂ H)
    (hK : ¬ FiniteDimensional ℂ K) (A : H →L[ℂ] H) (B : K →L[ℂ] K) :
    List.TFAE [
      ∃ C : K →L[ℂ] H, (upperTriangularOp A B C).IsInvertible,
      A.IsLeftInvertible ∧ B.IsRightInvertible ∧ A.deficiency = B.nullity,
      ∃ Q : K →L[ℂ] H, Q.IsInvertible ∧ (upperTriangularOp A B Q).IsInvertible,
      ∃ Q : K →L[ℂ] H, Q.IsFredholm ∧ (upperTriangularOp A B Q).IsInvertible
    ] := by
  tfae_have 1 → 2 := by
    rintro ⟨C, hC⟩
    have hA_l : A.IsLeftInvertible :=
      isLeftInvertible_left_of_upperTriangularOp hC.isLeftInvertible
    have hB_r : B.IsRightInvertible :=
      isRightInvertible_right_of_upperTriangularOp hC.isRightInvertible
    have hle1 : A.deficiency ≤ B.nullity :=
      deficiency_left_le_nullity_right_of_isRightInvertible_upperTriangularOp hC.isRightInvertible
    have hle2 : B.nullity ≤ A.deficiency :=
      nullity_right_le_deficiency_left_of_isLeftInvertible_upperTriangularOp hC.isLeftInvertible
    exact ⟨hA_l, hB_r, le_antisymm hle1 hle2⟩
  tfae_have 2 → 3 := by
    rintro ⟨hA_l, hB_r, heq⟩
    obtain ⟨hA_up, hA_nul⟩ :=
      (isLeftInvertible_iff_isUpperSemiFredholm_and_nullity_eq_zero A).mp hA_l
    obtain ⟨hB_low, hB_def⟩ :=
      (isRightInvertible_iff_isLowerSemiFredholm_and_deficiency_eq_zero B).mp hB_r
    have : CompleteSpace A.range := hA_up.isClosed_range.completeSpace_coe
    have : CompleteSpace B.ker := B.isClosed_ker.completeSpace_coe
    have hArange_inf : ¬ FiniteDimensional ℂ A.range := by
      intro hfin
      have hinj : Function.Injective A := hA_l.injective
      exact hH (FiniteDimensional.of_injective (A.toLinearMap.rangeRestrict)
        (fun x y h ↦ hinj (congrArg Subtype.val h)))
    have hBker_orth_inf : ¬ FiniteDimensional ℂ B.kerᗮ := by
      intro hfin
      have hsurj : Function.Surjective B := hB_r.surjective
      have hBrange : B.range = ⊤ := LinearMap.range_eq_top.mpr hsurj
      have htop_fin : FiniteDimensional ℂ (⊤ : Submodule ℂ K) :=
        hBrange ▸ (B.orthogonalKerEquivRange hB_low.isClosed_range).toLinearEquiv.finiteDimensional
      exact hK (LinearEquiv.finiteDimensional (Submodule.topEquiv (R := ℂ) (M := K)))
    have hrank1 : Cardinal.toENat (Module.rank ℂ B.ker) =
        Cardinal.toENat (Module.rank ℂ A.rangeᗮ) := by
      rw [← deficiency_eq_toENat_rank_orthogonal_range A hA_up.isClosed_range, heq,
        nullity_def, LinearMap.nullity_def]
    have hrank2 : Cardinal.toENat (Module.rank ℂ B.kerᗮ) =
        Cardinal.toENat (Module.rank ℂ A.range) := by
      rw [Cardinal.toENat_eq_top.mpr (not_lt.mp (by rwa [Module.rank_lt_aleph0_iff])),
        Cardinal.toENat_eq_top.mpr (not_lt.mp (by rwa [Module.rank_lt_aleph0_iff]))]
    obtain ⟨U₁⟩ := nonempty_linearIsometryEquiv_of_toENat_rank_eq hrank1
    obtain ⟨U₂⟩ := nonempty_linearIsometryEquiv_of_toENat_rank_eq hrank2
    obtain ⟨hQ_inv, hM_closed, hM_nul, hM_def⟩ := upperTriangularOp_orthBlockEquiv_ker_range
      hA_up.isClosed_range hB_low.isClosed_range U₁.toContinuousLinearEquiv
      U₂.toContinuousLinearEquiv
    refine ⟨(orthBlockEquiv U₁.toContinuousLinearEquiv U₂.toContinuousLinearEquiv : K →L[ℂ] H),
      hQ_inv, ?_⟩
    rw [isInvertible_iff_isLeftInvertible_and_isRightInvertible,
      isLeftInvertible_iff_isUpperSemiFredholm_and_nullity_eq_zero,
      isRightInvertible_iff_isLowerSemiFredholm_and_deficiency_eq_zero,
      isUpperSemiFredholm_iff_isClosed_range_and_finite_ker,
      isLowerSemiFredholm_iff_cofg_range, ← nullity_lt_top_iff, ← deficiency_lt_top_iff]
    rw [hM_nul, hM_def, hA_nul, hB_def]
    exact ⟨⟨⟨hM_closed, by simp⟩, rfl⟩, ⟨by simp, rfl⟩⟩
  tfae_have 3 → 4 := fun ⟨Q, hQ, hI⟩ ↦ ⟨Q, hQ.isFredholm, hI⟩
  tfae_have 4 → 1 := fun ⟨Q, _, hI⟩ ↦ ⟨Q, hI⟩
  tfae_finish

/-- **Theorem 3**: for $(A, B) \in B(H) \times B(K)$ on infinite-dimensional complex separable
Hilbert spaces $H$ and $K$,
$$\bigcap_{C \in \Phi(K, H)} \sigma(M_C) = \bigcap_{C \in G(K, H)} \sigma(M_C)
= \bigcap_{C \in B(K, H)} \sigma(M_C)
= \sigma_l(A) \cup \sigma_r(B) \cup
\{\lambda \in \mathbb{C} : \alpha(B - \lambda) \ne \beta(A - \lambda)\}.$$ -/
theorem iInter_spectrum_upperTriangularOp (hH : ¬ FiniteDimensional ℂ H)
    (hK : ¬ FiniteDimensional ℂ K) (A : H →L[ℂ] H) (B : K →L[ℂ] K) :
    (⋂ C : {C : K →L[ℂ] H // C.IsFredholm}, spectrum ℂ (upperTriangularOp A B C.1)) =
      (⋂ C : {C : K →L[ℂ] H // C.IsInvertible}, spectrum ℂ (upperTriangularOp A B C.1)) ∧
    (⋂ C : {C : K →L[ℂ] H // C.IsInvertible}, spectrum ℂ (upperTriangularOp A B C.1)) =
      (⋂ C : K →L[ℂ] H, spectrum ℂ (upperTriangularOp A B C)) ∧
    (⋂ C : K →L[ℂ] H, spectrum ℂ (upperTriangularOp A B C)) =
      leftSpectrum ℂ A ∪ rightSpectrum ℂ B ∪
        {μ : ℂ | (B - μ • (1 : K →L[ℂ] K)).nullity ≠ (A - μ • (1 : H →L[ℂ] H)).deficiency} := by
  have htfae (μ : ℂ) := exists_upperTriangularOp_isInvertible_tfae hH hK
    (A - μ • (1 : H →L[ℂ] H)) (B - μ • (1 : K →L[ℂ] K))
  have h43 : ∀ μ : ℂ, (μ ∈ ⋂ C : {C : K →L[ℂ] H // C.IsFredholm},
        spectrum ℂ (upperTriangularOp A B C.1)) ↔
      (μ ∈ ⋂ C : {C : K →L[ℂ] H // C.IsInvertible},
        spectrum ℂ (upperTriangularOp A B C.1)) := fun μ ↦ by
    simp only [Set.mem_iInter, mem_spectrum_iff_not_isInvertible, upperTriangularOp_sub_smul_one,
      Subtype.forall]
    have h34 := not_congr ((htfae μ).out 3 4)
    push Not at h34
    exact h34.symm
  have h31 : ∀ μ : ℂ, (μ ∈ ⋂ C : {C : K →L[ℂ] H // C.IsInvertible},
        spectrum ℂ (upperTriangularOp A B C.1)) ↔
      (μ ∈ ⋂ C : K →L[ℂ] H, spectrum ℂ (upperTriangularOp A B C)) := fun μ ↦ by
    simp only [Set.mem_iInter, mem_spectrum_iff_not_isInvertible, upperTriangularOp_sub_smul_one,
      Subtype.forall]
    have h13 := not_congr ((htfae μ).out 1 3)
    push Not at h13
    exact h13.symm
  have h12 : ∀ μ : ℂ, (μ ∈ ⋂ C : K →L[ℂ] H, spectrum ℂ (upperTriangularOp A B C)) ↔
      μ ∈ leftSpectrum ℂ A ∪ rightSpectrum ℂ B ∪
        {μ : ℂ | (B - μ • (1 : K →L[ℂ] K)).nullity ≠
          (A - μ • (1 : H →L[ℂ] H)).deficiency} := fun μ ↦ by
    simp only [Set.mem_iInter, mem_spectrum_iff_not_isInvertible, upperTriangularOp_sub_smul_one,
      Set.mem_union, mem_leftSpectrum_iff, mem_rightSpectrum_iff, Set.mem_ofPred_eq]
    have h12' := not_congr ((htfae μ).out 1 2)
    rw [← not_exists, h12', ne_comm (a := (B - μ • (1 : K →L[ℂ] K)).nullity)]
    tauto
  exact ⟨Set.ext h43, Set.ext h31, Set.ext h12⟩

end HilbertMatrixCompletions

end
end Papers.arxiv_0906_5056
