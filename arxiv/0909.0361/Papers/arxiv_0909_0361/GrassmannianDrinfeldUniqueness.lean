module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Gekhtman, Michael Shapiro,
   Alexander Stolin, Alek Vainshtein, "Poisson structures compatible with the cluster algebra
   structure in Grassmannians", arXiv:0909.0361 (arXiv:0909.0361v1),
   https://arxiv.org/abs/0909.0361, DOI: https://doi.org/10.1007/s11005-012-0547-8. Original paper
   copyright (c) 2009 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6 of
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_0909_0361.GrassmannianChartAction
public import Papers.arxiv_0909_0361.GrassmannianTorusInvariance

import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Drinfeld Uniqueness and Equation (4.1) Sign Erratum on $G_k(n)$

This module formalizes the algebraic Drinfeld uniqueness step (`[D]`) in the proof of
Theorem 4.3: any Poisson bracket `B` on `OpenCellPoly K k n` for which the right
$\mathrm{SL}_n$-action `chartActionAlgHom K I₀ I₀` (`I₀ := stdPluckerEmb hkn`) is a Poisson
morphism into `chartActionBracket B hB c S I₀ I₀` is invariant under Cartan torus scaling
`torusScalePolyEquiv` and equals `grassmannianScaledPolyBracket c S hkn` (and likewise on
`GrassmannianRatField K k n`, `isPoissonHomogeneousRat_iff_eq`). Section 4 records compiling
counterexamples (`G_1(3)` and `G_2(4)`) to the opposite sign printed in Eq. (4.1),
proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-0909.0361».torusScalePolyEquiv_isPoissonAlgHom_of_poissonHomogeneous`,
  `Papers.«arxiv-0909.0361».eq_grassmannianScaledPolyBracket_of_poissonHomogeneous`,
  `Papers.«arxiv-0909.0361».IsPoissonHomogeneousRat`,
  `Papers.«arxiv-0909.0361».isPoissonHomogeneousRat_def`,
  `Papers.«arxiv-0909.0361».isPoissonHomogeneousRat_grassmannianScaledRatBracket`,
  `Papers.«arxiv-0909.0361».isPoissonHomogeneousRat_iff_eq`: Drinfeld uniqueness on open-cell
  polynomials and `GrassmannianRatField K k n`.
- `Papers.«arxiv-0909.0361».printedEq41Bracket`,
  `Papers.«arxiv-0909.0361».printedEq41Bracket_def`,
  `Papers.«arxiv-0909.0361».printedEq41Bracket_X_X`,
  `Papers.«arxiv-0909.0361».printedEq41Bracket_eq_neg`,
  `Papers.«arxiv-0909.0361».isPoissonBracket_printedEq41Bracket`,
  `Papers.«arxiv-0909.0361».not_isPoissonAlgHom_printedEq41_g13`,
  `Papers.«arxiv-0909.0361».not_isPoissonAlgHom_printedEq41_g24`: counterexamples to the opposite
  sign printed in Eq. (4.1).

## Source correspondence

- `poisongrass2.tex`:
  - Section 4.2, proof of Theorem 4.3 (lines 799–800, `[D]`):
    `Papers.«arxiv-0909.0361».torusScalePolyEquiv_isPoissonAlgHom_of_poissonHomogeneous`,
    `Papers.«arxiv-0909.0361».eq_grassmannianScaledPolyBracket_of_poissonHomogeneous`,
    `Papers.«arxiv-0909.0361».isPoissonHomogeneousRat_iff_eq`.
  - Section 4.1, Eq. (4.1) (lines 630–633):
    `Papers.«arxiv-0909.0361».printedEq41Bracket`,
    `Papers.«arxiv-0909.0361».not_isPoissonAlgHom_printedEq41_g13`,
    `Papers.«arxiv-0909.0361».not_isPoissonAlgHom_printedEq41_g24`.

## Formalization notes

- Equation (4.1) prints $\{y_{ij}, y_{\alpha\beta}\}_0^{Gr} = \frac{\mathrm{sign}(\alpha - i) -
  \mathrm{sign}(\beta - j)}{2} y_{i\beta} y_{\alpha j} = -\{\cdot, \cdot\}_0^{Gr}$, which is
  not Poisson homogeneous with respect to Eq. (3.6) (`not_isPoissonAlgHom_printedEq41_g13`,
  `not_isPoissonAlgHom_printedEq41_g24`).
-/

public section

namespace Papers.arxiv_0909_0361

open scoped Matrix TensorProduct
universe u

/-! ### Algebraic Drinfeld Uniqueness (`[D]`) -/

section DrinfeldUniqueness

private lemma pluckerNormalize_map {R T : Type*} [CommRing R] [CommRing T] {k n : ℕ}
    {I : Fin k → Fin n} {A : Matrix (Fin k) (Fin n) R} (hA : A.InPluckerChart I)
    (φ : R →+* T) :
    (A.pluckerNormalize I).map φ = (A.map φ).pluckerNormalize I := by
  have hAφ : (A.map φ).InPluckerChart I := by
    rw [Matrix.inPluckerChart_iff, Matrix.pluckerMinor_map]
    exact ((Matrix.inPluckerChart_iff I A).mp hA).map φ
  have hsub : ((A.pluckerNormalize I).map φ).pluckerSubmatrix I = 1 := by
    rw [Matrix.pluckerSubmatrix_map, Matrix.pluckerSubmatrix_pluckerNormalize hA,
      Matrix.map_one φ (map_zero φ) (map_one φ)]
  have hmul : (A.pluckerNormalize I).map φ =
      ((A.pluckerSubmatrix I)⁻¹).map φ * (A.map φ) := by
    rw [Matrix.pluckerNormalize_def, Matrix.map_mul]
  exact Matrix.eq_pluckerNormalize_of_isPluckerNormalized_mul hAφ
    ((Matrix.isPluckerNormalized_iff I _).mpr hsub) hmul

private lemma zpow_two_ne_one_of_ne_zero {K : Type*} [Field K] [CharZero K] {m : ℤ}
    (hm : m ≠ 0) : (2 : K) ^ m ≠ 1 := by
  intro h
  have hq : (2 : ℚ) ^ m = 1 := (RingHom.injective (Rat.castHom K)) <| by
    have h0 := map_zpow₀ (Rat.castHom K) 2 m
    simp only [map_ofNat] at h0
    exact h0.trans (by simpa using h)
  exact hm ((zpow_eq_one_iff_right₀ (by norm_num : (0 : ℚ) ≤ 2) (by norm_num)).mp hq)

private noncomputable def torusEvalPT {K : Type u} [CommRing K] {n : ℕ} (d : Fin n → Kˣ)
    (hd : ∏ r : Fin n, (d r : K) = 1) : SLCoord K n →ₐ[K] K :=
  (cartanPointEval (fun r ↦ (d r : K)) hd).comp (cartanSubgroupRestr K n)

private noncomputable def torusEvalD {K : Type u} [CommRing K] (k : ℕ) {n : ℕ} (d : Fin n → Kˣ)
    (hd : ∏ r : Fin n, (d r : K) = 1) :
    OpenCellPoly K k n ⊗[K] SLCoord K n →ₐ[K] OpenCellPoly K k n :=
  (Algebra.TensorProduct.rid K K (OpenCellPoly K k n)).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id K (OpenCellPoly K k n)) (torusEvalPT d hd))

private lemma torusEvalD_tmul {K : Type u} [CommRing K] (k : ℕ) {n : ℕ} (d : Fin n → Kˣ)
    (hd : ∏ r : Fin n, (d r : K) = 1) (f : OpenCellPoly K k n) (g : SLCoord K n) :
    torusEvalD k d hd (f ⊗ₜ[K] g) = f * MvPolynomial.C (torusEvalPT d hd g) := by
  simp [torusEvalD, MvPolynomial.smul_eq_C_mul, mul_comm]

private lemma torusEvalD_mat {K : Type u} [CommRing K] {k n : ℕ} (hkn : k ≤ n)
    (d : Fin n → Kˣ) (hd : ∏ r : Fin n, (d r : K) = 1) :
    (actionFrameMatrix K (stdPluckerEmb hkn)).map (torusEvalD k d hd).toRingHom =
      chartFrameMatrix K (stdPluckerEmb hkn) *
        Matrix.diagonal fun r : Fin n ↦ MvPolynomial.C (d r : K) := by
  rw [actionFrameMatrix_def, Matrix.map_mul, Matrix.map_map, Matrix.map_map]
  congr 1
  · refine Matrix.ext fun r s ↦ ?_
    change torusEvalD k d hd (chartFrameMatrix K (stdPluckerEmb hkn) r s ⊗ₜ[K] (1 : SLCoord K n)) =
      _
    rw [torusEvalD_tmul, map_one, MvPolynomial.C_1, mul_one]
  · refine Matrix.ext fun r s ↦ ?_
    change torusEvalD k d hd ((1 : OpenCellPoly K k n) ⊗ₜ[K] slGenericMatrix K n r s) = _
    rw [torusEvalD_tmul, one_mul, Matrix.diagonal_apply]
    simp only [torusEvalPT, AlgHom.comp_apply, cartanSubgroupRestr_slGenericMatrix]
    split_ifs <;> simp

private lemma torusEvalD_minor {K : Type u} [CommRing K] {k n : ℕ} (hkn : k ≤ n)
    (d : Fin n → Kˣ) (hd : ∏ r : Fin n, (d r : K) = 1) :
    torusEvalD k d hd (actionMinor K (stdPluckerEmb hkn) (stdPluckerEmb hkn)) =
      MvPolynomial.C (∏ r : Fin k, (d ⟨r.1, by omega⟩ : K)) := by
  let I₀ := stdPluckerEmb hkn
  rw [actionMinor_def]
  change (torusEvalD k d hd).toRingHom ((actionFrameMatrix K I₀).pluckerMinor I₀) = _
  rw [← Matrix.pluckerMinor_map, torusEvalD_mat hkn d hd, pluckerMinor_mul_diagonal]
  have hsub : (chartFrameMatrix K I₀).pluckerSubmatrix I₀ = 1 := by
    refine Matrix.ext fun r u ↦ ?_
    simp [Matrix.pluckerSubmatrix_apply, Matrix.one_apply]
  rw [Matrix.pluckerMinor_def, hsub, Matrix.det_one, one_mul, map_stdPluckerEmb,
    ← map_prod MvPolynomial.C]
  congr 1
  symm
  refine Finset.prod_nbij (fun r : Fin k ↦ (⟨r.1, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
  · intro r _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩
  · intro _ _ _ _ h; exact Fin.ext (Fin.mk.inj h)
  · intro r hr; exact ⟨⟨r.1, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro _ _; rfl

private lemma torusEvalD_isUnit {K : Type u} [CommRing K] {k n : ℕ} (hkn : k ≤ n)
    (d : Fin n → Kˣ) (hd : ∏ r : Fin n, (d r : K) = 1) :
    IsUnit (torusEvalD k d hd (actionMinor K (stdPluckerEmb hkn) (stdPluckerEmb hkn))) := by
  rw [torusEvalD_minor hkn d hd]
  exact (IsUnit.prod_iff.mpr fun r _ ↦ (d ⟨r.1, by omega⟩).isUnit).map MvPolynomial.C

private noncomputable def torusEvalDLoc {K : Type u} [CommRing K] {k n : ℕ} (hkn : k ≤ n)
    (d : Fin n → Kˣ) (hd : ∏ r : Fin n, (d r : K) = 1) :
    let I₀ := stdPluckerEmb hkn
    ChartActionCoord K I₀ I₀ →ₐ[K] OpenCellPoly K k n :=
  IsLocalization.Away.liftAlgHom (actionMinor K (stdPluckerEmb hkn) (stdPluckerEmb hkn))
    (torusEvalD_isUnit hkn d hd)

private lemma isPoissonAlgHom_torusEvalDLoc {K : Type u} [Field K] [CharZero K] {k n : ℕ}
    (c : K) (S : CartanSkewMatrix K n) (hkn : k ≤ n)
    {B : OpenCellPoly K k n →ₗ[K] OpenCellPoly K k n →ₗ[K] OpenCellPoly K k n}
    (hB : B.IsPoissonBracket) (d : Fin n → Kˣ) (hd : ∏ r : Fin n, (d r : K) = 1) :
    let I₀ := stdPluckerEmb hkn
    LinearMap.IsPoissonAlgHom (chartActionBracket B hB c S I₀ I₀) B (torusEvalDLoc hkn d hd) := by
  intro I₀
  have hSL := isPoissonBracket_slScaledSklyaninBracket (K := K) (n := n) c S
  let ιK : K →ₐ[K] OpenCellPoly K k n := Algebra.ofId K (OpenCellPoly K k n)
  have hevD_pois : LinearMap.IsPoissonAlgHom
      (LinearMap.tensorPoisson B (slScaledSklyaninBracket c S)) B (torusEvalD k d hd) := by
    have hAlg : torusEvalD k d hd = Algebra.TensorProduct.productMap
        (AlgHom.id K (OpenCellPoly K k n)) (ιK.comp (torusEvalPT d hd)) := by
      apply Algebra.TensorProduct.ext'
      intro f g
      simp [torusEvalD, ιK, Algebra.TensorProduct.productMap_apply_tmul,
        MvPolynomial.smul_eq_C_mul, mul_comm]
    rw [hAlg, hB.isPoissonAlgHom_productMap_iff hSL hB]
    refine ⟨LinearMap.isPoissonAlgHom_id B, ?_, fun f g ↦ ?_⟩
    · have hpt : LinearMap.IsPoissonAlgHom (slScaledSklyaninBracket c S)
          (0 : K →ₗ[K] K →ₗ[K] K) (torusEvalPT d hd) :=
        ((LinearMap.isPoissonAlgHom_iff _ _ _).mpr fun _ _ ↦ by simp).comp
          (isPoissonAlgHom_cartanSubgroupRestr_scaled c S)
      have hι : LinearMap.IsPoissonAlgHom (0 : K →ₗ[K] K →ₗ[K] K) B ιK :=
        (LinearMap.isPoissonAlgHom_iff _ _ _).mpr fun a b ↦ by
          change ιK 0 = B (algebraMap K _ a) (algebraMap K _ b)
          rw [map_zero, hB.apply_algebraMap_left]
      exact hι.comp hpt
    · change B f (algebraMap K _ (torusEvalPT d hd g)) = 0
      exact hB.apply_algebraMap_right f (torusEvalPT d hd g)
  rw [chartActionBracket_def]
  refine ((hB.tensorPoisson hSL).isPoissonAlgHom_localization_iff_comp_toAlgHom
    (Submonoid.powers (actionMinor K I₀ I₀)) (ChartActionCoord K I₀ I₀) hB
    (torusEvalDLoc hkn d hd)).mpr ?_
  have hcompL : (torusEvalDLoc hkn d hd).comp
      (IsScalarTower.toAlgHom K (OpenCellPoly K k n ⊗[K] SLCoord K n)
        (ChartActionCoord K I₀ I₀)) = torusEvalD k d hd :=
    AlgHom.ext fun x ↦ IsLocalization.Away.lift_eq (S := ChartActionCoord K I₀ I₀)
      (actionMinor K I₀ I₀) (torusEvalD_isUnit hkn d hd) x
  rw [hcompL]
  exact hevD_pois

private lemma torusEvalDLoc_comp_chartAction {K : Type u} [Field K] {k n : ℕ} (hkn : k ≤ n)
    (d : Fin n → Kˣ) (hd : ∏ r : Fin n, (d r : K) = 1) :
    let I₀ := stdPluckerEmb hkn
    (torusEvalDLoc hkn d hd).comp (chartActionAlgHom K I₀ I₀) =
      (torusScalePolyEquiv hkn d).toAlgHom := by
  intro I₀
  let ι := algebraMap (OpenCellPoly K k n ⊗[K] SLCoord K n) (ChartActionCoord K I₀ I₀)
  have hAct : ((actionFrameMatrix K I₀).map ι).InPluckerChart I₀ := by
    rw [Matrix.inPluckerChart_iff, Matrix.pluckerMinor_map, ← actionMinor_def]
    exact IsLocalization.Away.algebraMap_isUnit _
  have hevLoc_map : ((actionFrameMatrix K I₀).map ι).map (torusEvalDLoc hkn d hd).toRingHom =
      chartFrameMatrix K I₀ * Matrix.diagonal fun r : Fin n ↦ MvPolynomial.C (d r : K) := by
    rw [Matrix.map_map, ← torusEvalD_mat hkn d hd]
    refine Matrix.ext fun r s ↦ ?_
    exact IsLocalization.Away.lift_eq (S := ChartActionCoord K I₀ I₀)
      (actionMinor K I₀ I₀) (torusEvalD_isUnit hkn d hd) _
  let D : Matrix (Fin n) (Fin n) (OpenCellPoly K k n) :=
    Matrix.diagonal fun r : Fin n ↦ MvPolynomial.C (d r : K)
  let D_I : Matrix (Fin k) (Fin k) (OpenCellPoly K k n) :=
    Matrix.diagonal fun r : Fin k ↦ MvPolynomial.C (d ⟨r.1, by omega⟩ : K)
  have hD_I : (chartFrameMatrix K I₀ * D).pluckerSubmatrix I₀ = D_I := by
    refine Matrix.ext fun r u ↦ ?_
    simp only [Matrix.pluckerSubmatrix_apply, Matrix.mul_diagonal, D, D_I,
      chartFrameMatrix_apply_emb, Matrix.diagonal_apply]
    split_ifs with h
    · subst h; rw [show I₀ r = ⟨r.1, by omega⟩ from Fin.ext (coe_stdPluckerEmb_val hkn r), one_mul]
    · rw [zero_mul]
  have hD_inv : D_I⁻¹ =
      Matrix.diagonal fun r : Fin k ↦ MvPolynomial.C ((d ⟨r.1, by omega⟩ : K)⁻¹) := by
    have hmul : D_I * Matrix.diagonal
        (fun r : Fin k ↦ MvPolynomial.C ((d ⟨r.1, by omega⟩ : K)⁻¹)) = 1 := by
      refine Matrix.ext fun a b ↦ ?_
      rw [Matrix.diagonal_mul_diagonal, Matrix.one_apply, Matrix.diagonal_apply]
      split_ifs with hab
      · subst hab; rw [← MvPolynomial.C_mul, mul_inv_cancel₀ (Units.ne_zero _), MvPolynomial.C_1]
      · rfl
    exact Matrix.inv_eq_right_inv hmul
  apply MvPolynomial.algHom_ext
  intro p
  simp only [AlgHom.comp_apply, chartActionAlgHom_X, AlgEquiv.coe_toAlgHom, torusScalePolyEquiv_X]
  have hnorm := congrArg (fun M ↦ M p.1 (compPluckerEmb I₀ p.2))
    (pluckerNormalize_map hAct (torusEvalDLoc hkn d hd).toRingHom)
  rw [Matrix.map_apply, hevLoc_map] at hnorm
  dsimp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hnorm
  change (torusEvalDLoc hkn d hd)
    (((actionFrameMatrix K I₀).map ι).pluckerNormalize I₀ p.1 (compPluckerEmb I₀ p.2)) = _
  rw [hnorm, Matrix.pluckerNormalize_def, hD_I, hD_inv, Matrix.diagonal_mul,
    Matrix.mul_diagonal, chartFrameMatrix_apply_comp]
  have hc : (compPluckerEmb I₀ p.2) = ⟨p.2.1 + k, by omega⟩ :=
    Fin.ext (by simp [I₀]; omega)
  rw [hc, div_eq_inv_mul, MvPolynomial.C_mul]
  ring

/-- If a Poisson bracket `B` on `OpenCellPoly K k n` makes `chartActionAlgHom K I₀ I₀`
(`I₀ := stdPluckerEmb hkn`, `1 ≤ k < n`) a Poisson morphism into `chartActionBracket B hB c S`,
then every Cartan diagonal scaling `torusScalePolyEquiv hkn d` is a Poisson automorphism of `B`. -/
theorem torusScalePolyEquiv_isPoissonAlgHom_of_poissonHomogeneous {K : Type u} [Field K]
    [CharZero K] {k n : ℕ} (c : K) (S : CartanSkewMatrix K n) (hkn : k ≤ n)
    {B : OpenCellPoly K k n →ₗ[K] OpenCellPoly K k n →ₗ[K] OpenCellPoly K k n}
    (hB : B.IsPoissonBracket)
    (hHom : let I₀ := stdPluckerEmb hkn
      LinearMap.IsPoissonAlgHom B (chartActionBracket B hB c S I₀ I₀)
        (chartActionAlgHom K I₀ I₀))
    (d : Fin n → Kˣ) (hd : ∏ r : Fin n, (d r : K) = 1) :
    LinearMap.IsPoissonAlgHom B B (torusScalePolyEquiv hkn d).toAlgHom := by
  have hevDLoc_pois := isPoissonAlgHom_torusEvalDLoc c S hkn hB d hd
  have hcomp := torusEvalDLoc_comp_chartAction hkn d hd
  rw [← hcomp]
  exact hevDLoc_pois.comp hHom

private noncomputable def originEval (K : Type u) [CommRing K] (k n : ℕ) :
    OpenCellPoly K k n ⊗[K] SLCoord K n →ₐ[K] SLCoord K n :=
  (Algebra.TensorProduct.lid K (SLCoord K n)).toAlgHom.comp
    (Algebra.TensorProduct.map (MvPolynomial.aeval (0 : Fin k × Fin (n - k) → K))
      (AlgHom.id K (SLCoord K n)))

private lemma originEval_mat {K : Type u} [CommRing K] {k n : ℕ} (hkn : k ≤ n) :
    (actionFrameMatrix K (stdPluckerEmb hkn)).map (originEval K k n).toRingHom =
      slTopRowsGeneric K hkn := by
  let I₀ := stdPluckerEmb hkn
  let ev0 : OpenCellPoly K k n →ₐ[K] K := MvPolynomial.aeval 0
  rw [actionFrameMatrix_def, Matrix.map_mul, Matrix.map_map, Matrix.map_map]
  have hL : (chartFrameMatrix K I₀).map ((originEval K k n).toRingHom.comp
      (Algebra.TensorProduct.includeLeft :
        OpenCellPoly K k n →ₐ[K] OpenCellPoly K k n ⊗[K] SLCoord K n).toRingHom) =
      openCellLift (0 : Matrix (Fin k) (Fin (n - k)) (SLCoord K n)) := by
    refine Matrix.ext fun r c ↦ ?_
    change originEval K k n (chartFrameMatrix K I₀ r c ⊗ₜ[K] (1 : SLCoord K n)) = _
    have hev_tmul (f : OpenCellPoly K k n) :
        originEval K k n (f ⊗ₜ[K] (1 : SLCoord K n)) = algebraMap K (SLCoord K n) (ev0 f) := by
      simp [originEval, ev0, Algebra.algebraMap_eq_smul_one]
    rw [hev_tmul, openCellLift_apply]
    by_cases hck : c.1 < k
    · have hc_val : (I₀ ⟨c.1, hck⟩).1 = c.1 := coe_stdPluckerEmb_val hkn ⟨c.1, hck⟩
      have hc : c = I₀ ⟨c.1, hck⟩ := Fin.ext hc_val.symm
      rw [hc, chartFrameMatrix_apply_emb]
      clear hc
      split_ifs <;> simp_all [ev0, Fin.ext_iff]
      omega
    · have hc_val : (compPluckerEmb I₀ ⟨c.1 - k, by omega⟩).1 = k + (c.1 - k) :=
        compPluckerEmb_stdPluckerEmb hkn ⟨c.1 - k, by omega⟩
      have hc : c = compPluckerEmb I₀ ⟨c.1 - k, by omega⟩ := Fin.ext (by omega)
      rw [hc, chartFrameMatrix_apply_comp]
      split_ifs <;> first | (exfalso; omega) |
        (dsimp only [ev0]; rw [MvPolynomial.aeval_X, Pi.zero_apply, map_zero]; rfl)
  have hR : (slGenericMatrix K n).map ((originEval K k n).toRingHom.comp
      (Algebra.TensorProduct.includeRight :
        SLCoord K n →ₐ[K] OpenCellPoly K k n ⊗[K] SLCoord K n).toRingHom) =
      slGenericMatrix K n := by
    refine Matrix.ext fun r c ↦ ?_
    change originEval K k n ((1 : OpenCellPoly K k n) ⊗ₜ[K] slGenericMatrix K n r c) = _
    simp [originEval]
  rw [show (chartFrameMatrix K I₀).map (⇑(originEval K k n).toRingHom ∘
        ⇑(Algebra.TensorProduct.includeLeft :
          OpenCellPoly K k n →ₐ[K] OpenCellPoly K k n ⊗[K] SLCoord K n).toRingHom) =
      (chartFrameMatrix K I₀).map ((originEval K k n).toRingHom.comp
        (Algebra.TensorProduct.includeLeft :
          OpenCellPoly K k n →ₐ[K] OpenCellPoly K k n ⊗[K] SLCoord K n).toRingHom) from rfl,
    show (slGenericMatrix K n).map (⇑(originEval K k n).toRingHom ∘
        ⇑(Algebra.TensorProduct.includeRight :
          SLCoord K n →ₐ[K] OpenCellPoly K k n ⊗[K] SLCoord K n).toRingHom) =
      (slGenericMatrix K n).map ((originEval K k n).toRingHom.comp
        (Algebra.TensorProduct.includeRight :
          SLCoord K n →ₐ[K] OpenCellPoly K k n ⊗[K] SLCoord K n).toRingHom) from rfl,
    hL, hR]
  refine Matrix.ext fun r c ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨r.1, by omega⟩]
  · simp [openCellLift_apply, r.2]
  · intro l _ hl
    rw [openCellLift_apply]
    split_ifs with hlk hrl
    · exfalso; exact hl (Fin.ext hrl.symm)
    · simp
    · simp
  · simp

private lemma originEval_isUnit {K : Type u} [CommRing K] {k n : ℕ} (hkn : k ≤ n) :
    let I₀ := stdPluckerEmb hkn
    let ι₀ := IsScalarTower.toAlgHom K (SLCoord K n) (SLChartCoord K hkn I₀)
    IsUnit ((ι₀.comp (originEval K k n)) (actionMinor K I₀ I₀)) := by
  intro I₀ ι₀
  have hminor : originEval K k n (actionMinor K I₀ I₀) = slTopRowsPlucker K hkn I₀ := by
    rw [actionMinor_def]
    change (originEval K k n).toRingHom ((actionFrameMatrix K I₀).pluckerMinor I₀) = _
    rw [← Matrix.pluckerMinor_map, originEval_mat hkn, slTopRowsPlucker_def]
  change IsUnit (ι₀ (originEval K k n (actionMinor K I₀ I₀)))
  rw [hminor]
  exact IsLocalization.Away.algebraMap_isUnit _

private noncomputable def originEvalLoc {K : Type u} [CommRing K] {k n : ℕ} (hkn : k ≤ n) :
    let I₀ := stdPluckerEmb hkn
    ChartActionCoord K I₀ I₀ →ₐ[K] SLChartCoord K hkn I₀ :=
  IsLocalization.Away.liftAlgHom (actionMinor K (stdPluckerEmb hkn) (stdPluckerEmb hkn))
    (originEval_isUnit hkn)

private lemma isPoissonAlgHom_originEvalLoc {K : Type u} [Field K] [CharZero K] {k n : ℕ}
    (c : K) (S : CartanSkewMatrix K n) (hkn : k ≤ n)
    {B : OpenCellPoly K k n →ₗ[K] OpenCellPoly K k n →ₗ[K] OpenCellPoly K k n}
    (hB : B.IsPoissonBracket)
    (hev0 : LinearMap.IsPoissonAlgHom B (0 : K →ₗ[K] K →ₗ[K] K)
      (MvPolynomial.aeval (0 : Fin k × Fin (n - k) → K))) :
    let I₀ := stdPluckerEmb hkn
    LinearMap.IsPoissonAlgHom (chartActionBracket B hB c S I₀ I₀)
      (slChartBracket c S hkn I₀) (originEvalLoc hkn) := by
  intro I₀
  let ι₀ := IsScalarTower.toAlgHom K (SLCoord K n) (SLChartCoord K hkn I₀)
  have hSL := isPoissonBracket_slScaledSklyaninBracket (K := K) (n := n) c S
  have hSC := isPoissonBracket_slChartBracket (K := K) c S hkn I₀
  have hψ_pois : LinearMap.IsPoissonAlgHom
      (LinearMap.tensorPoisson B (slScaledSklyaninBracket c S))
      (slScaledSklyaninBracket c S) (originEval K k n) := by
    have hAlg : originEval K k n = Algebra.TensorProduct.productMap
        ((Algebra.ofId K (SLCoord K n)).comp
          (MvPolynomial.aeval (0 : Fin k × Fin (n - k) → K)))
        (AlgHom.id K (SLCoord K n)) := by
      apply Algebra.TensorProduct.ext'
      intro f g
      simp [originEval, Algebra.TensorProduct.productMap_apply_tmul, Algebra.smul_def]
    rw [hAlg, hB.isPoissonAlgHom_productMap_iff hSL hSL]
    refine ⟨?_, LinearMap.isPoissonAlgHom_id (slScaledSklyaninBracket c S), fun f g ↦ ?_⟩
    · have hι : LinearMap.IsPoissonAlgHom (0 : K →ₗ[K] K →ₗ[K] K)
          (slScaledSklyaninBracket c S) (Algebra.ofId K (SLCoord K n)) :=
        (LinearMap.isPoissonAlgHom_iff _ _ _).mpr fun a b ↦ by
          change algebraMap K (SLCoord K n) 0 =
            slScaledSklyaninBracket c S (algebraMap K _ a) (algebraMap K _ b)
          rw [map_zero, hSL.apply_algebraMap_left]
      exact hι.comp hev0
    · change slScaledSklyaninBracket c S
        (algebraMap K _ (MvPolynomial.aeval (0 : Fin k × Fin (n - k) → K) f)) g = 0
      exact hSL.apply_algebraMap_left _ g
  rw [chartActionBracket_def]
  refine ((hB.tensorPoisson hSL).isPoissonAlgHom_localization_iff_comp_toAlgHom
    (Submonoid.powers (actionMinor K I₀ I₀)) (ChartActionCoord K I₀ I₀) hSC
    (originEvalLoc hkn)).mpr ?_
  have hcompL : (originEvalLoc hkn).comp (IsScalarTower.toAlgHom K
      (OpenCellPoly K k n ⊗[K] SLCoord K n) (ChartActionCoord K I₀ I₀)) =
      ι₀.comp (originEval K k n) :=
    AlgHom.ext fun x ↦ IsLocalization.Away.lift_eq (S := ChartActionCoord K I₀ I₀)
      (actionMinor K I₀ I₀) (originEval_isUnit hkn) x
  rw [hcompL, slChartBracket_def]
  exact (hSL.isPoissonAlgHom_toAlgHom (Submonoid.powers (slTopRowsPlucker K hkn I₀))
    (SLChartCoord K hkn I₀)).comp hψ_pois

private lemma originEvalLoc_comp_chartAction {K : Type u} [CommRing K] {k n : ℕ} (hkn : k ≤ n) :
    let I₀ := stdPluckerEmb hkn
    (originEvalLoc hkn).comp (chartActionAlgHom K I₀ I₀) = chartToSLCoord K hkn I₀ := by
  intro I₀
  let ι := algebraMap (OpenCellPoly K k n ⊗[K] SLCoord K n) (ChartActionCoord K I₀ I₀)
  have hAct : ((actionFrameMatrix K I₀).map ι).InPluckerChart I₀ := by
    rw [Matrix.inPluckerChart_iff, Matrix.pluckerMinor_map, ← actionMinor_def]
    exact IsLocalization.Away.algebraMap_isUnit _
  have heval_mat : ((actionFrameMatrix K I₀).map ι).map (originEvalLoc hkn).toRingHom =
      (slTopRowsGeneric K hkn).map (algebraMap (SLCoord K n) (SLChartCoord K hkn I₀)) := by
    rw [Matrix.map_map, ← originEval_mat hkn, Matrix.map_map]
    refine Matrix.ext fun r s ↦ ?_
    exact IsLocalization.Away.lift_eq (S := ChartActionCoord K I₀ I₀)
      (actionMinor K I₀ I₀) (originEval_isUnit hkn) _
  apply MvPolynomial.algHom_ext
  intro p
  simp only [AlgHom.comp_apply, chartActionAlgHom_X, chartToSLCoord_X]
  have hnorm := congrArg (fun M ↦ M p.1 (compPluckerEmb I₀ p.2))
    (pluckerNormalize_map hAct (originEvalLoc hkn).toRingHom)
  rw [Matrix.map_apply, heval_mat, ← slChartNormMatrix_def] at hnorm
  exact hnorm

/-- **Algebraic Drinfeld Uniqueness (`\cite{D}`)**: any Poisson bracket `B` on `OpenCellPoly K k n`
making `chartActionAlgHom K (stdPluckerEmb hkn) (stdPluckerEmb hkn)` a Poisson algebra morphism
into `chartActionBracket B hB c S` equals `grassmannianScaledPolyBracket c S hkn`. -/
theorem eq_grassmannianScaledPolyBracket_of_poissonHomogeneous {K : Type u} [Field K] [CharZero K]
    {k n : ℕ} (c : K) (S : CartanSkewMatrix K n) (hkn : k ≤ n)
    {B : OpenCellPoly K k n →ₗ[K] OpenCellPoly K k n →ₗ[K] OpenCellPoly K k n}
    (hB : B.IsPoissonBracket)
    (hHom : let I₀ := stdPluckerEmb hkn
      LinearMap.IsPoissonAlgHom B (chartActionBracket B hB c S I₀ I₀)
        (chartActionAlgHom K I₀ I₀)) :
    B = grassmannianScaledPolyBracket c S hkn := by
  by_cases hk0 : k = 0 ∨ k = n
  · refine hB.eq_of_eq_on_generators (isPoissonBracket_grassmannianScaledPolyBracket c S hkn)
      MvPolynomial.adjoin_range_X ?_
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    rcases hk0 with rfl | hk_eq
    · exact Fin.elim0 p.1
    · subst hk_eq; exact Fin.elim0 (p.2.cast (Nat.sub_self _))
  have hk : 1 ≤ k := Nat.pos_of_ne_zero fun h ↦ hk0 (Or.inl h)
  have hk_lt : k < n := lt_of_le_of_ne hkn fun h ↦ hk0 (Or.inr h)
  let twoU : Kˣ := Units.mk0 2 two_ne_zero
  let d₀ : Fin n → Kˣ := fun r ↦ if r.1 < k then twoU ^ (n - k : ℤ) else twoU ^ (-(k : ℤ))
  have hd₀ : ∏ r : Fin n, (d₀ r : K) = 1 := by
    have hsplit : (∏ r : Fin n, d₀ r) = 1 := by
      have hlt : (Finset.univ.filter (fun r : Fin n ↦ r.1 < k)).card = k := by
        rw [← map_stdPluckerEmb hkn, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      have hge : (Finset.univ.filter (fun r : Fin n ↦ ¬ r.1 < k)).card = n - k := by
        have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
          (fun r : Fin n ↦ r.1 < k)
        rw [Finset.card_univ, Fintype.card_fin, hlt] at hsum
        omega
      have hP1 : (∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.1 < k), d₀ r) =
          (twoU ^ (n - k : ℤ)) ^ k := by
        calc (∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.1 < k), d₀ r)
            = ∏ _r ∈ Finset.univ.filter (fun r : Fin n ↦ r.1 < k), twoU ^ (n - k : ℤ) :=
              Finset.prod_congr rfl fun r hr ↦ by simp [d₀, (Finset.mem_filter.mp hr).2]
          _ = (twoU ^ (n - k : ℤ)) ^ k := by rw [Finset.prod_const, hlt]
      have hP2 : (∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ ¬ r.1 < k), d₀ r) =
          (twoU ^ (-(k : ℤ))) ^ (n - k) := by
        calc (∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ ¬ r.1 < k), d₀ r)
            = ∏ _r ∈ Finset.univ.filter (fun r : Fin n ↦ ¬ r.1 < k), twoU ^ (-(k : ℤ)) :=
              Finset.prod_congr rfl fun r hr ↦ by simp [d₀, (Finset.mem_filter.mp hr).2]
          _ = (twoU ^ (-(k : ℤ))) ^ (n - k) := by rw [Finset.prod_const, hge]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin n ↦ r.1 < k) d₀,
        hP1, hP2, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add]
      have hexp : ((n - k : ℤ) * (k : ℤ) + -(k : ℤ) * ((n - k : ℕ) : ℤ)) = 0 := by
        rw [Int.ofNat_sub hkn]; ring
      rw [hexp, zpow_zero]
    have hval := congrArg (Units.val : Kˣ → K) hsplit
    simpa only [Units.coe_prod, Units.val_one] using hval
  have hScale_pois :=
    torusScalePolyEquiv_isPoissonAlgHom_of_poissonHomogeneous c S hkn hB hHom d₀ hd₀
  let lam : K := (2 : K) ^ (-(n : ℤ))
  have hd₀_ratio : ∀ p : Fin k × Fin (n - k),
      ((d₀ ⟨p.2.1 + k, by omega⟩ : K) / (d₀ ⟨p.1.1, by omega⟩ : K)) = lam := fun p ↦ by
    have hnum : ¬ (⟨p.2.1 + k, by omega⟩ : Fin n).1 < k := by dsimp; omega
    have hden : (⟨p.1.1, by omega⟩ : Fin n).1 < k := p.1.2
    simp only [d₀, hnum, hden, ↓reduceIte, Units.val_zpow_eq_zpow_val, twoU, Units.val_mk0,
      ← zpow_sub₀ (two_ne_zero : (2 : K) ≠ 0), lam]
    congr 1; omega
  let ev0 : OpenCellPoly K k n →ₐ[K] K := MvPolynomial.aeval 0
  have hev0_scale : ∀ f : OpenCellPoly K k n, ev0 (torusScalePolyEquiv hkn d₀ f) = ev0 f := by
    intro f
    change (ev0.comp (torusScalePolyEquiv hkn d₀).toAlgHom) f = ev0 f
    congr 1
    apply MvPolynomial.algHom_ext
    intro p
    simp [ev0]
  have hev0_pois : LinearMap.IsPoissonAlgHom B (0 : K →ₗ[K] K →ₗ[K] K) ev0 := by
    refine hB.isPoissonAlgHom_of_eq_on_generators LinearMap.isPoissonBracket_zero
      MvPolynomial.adjoin_range_X ?_
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    rw [LinearMap.zero_apply, LinearMap.zero_apply]
    have h1 := (LinearMap.isPoissonAlgHom_iff _ _ _).mp hScale_pois
      (MvPolynomial.X p) (MvPolynomial.X q)
    simp only [AlgEquiv.coe_toAlgHom, torusScalePolyEquiv_X, hd₀_ratio,
      ← MvPolynomial.smul_eq_C_mul] at h1
    simp only [LinearMap.map_smul, LinearMap.smul_apply, smul_smul] at h1
    have h2 := congrArg ev0 h1
    rw [hev0_scale, map_smul, smul_eq_mul] at h2
    have hmul : ((2 : K) ^ (-(2 * n : ℤ)) - 1) * ev0 (B (MvPolynomial.X p) (MvPolynomial.X q)) =
        0 := by
      have hlam : lam * lam = (2 : K) ^ (-(2 * n : ℤ)) := by
        dsimp [lam]; rw [← zpow_add₀ (two_ne_zero : (2 : K) ≠ 0)]; congr 1; omega
      rw [hlam] at h2
      linear_combination -h2
    have hne : (2 : K) ^ (-(2 * n : ℤ)) - 1 ≠ 0 := sub_ne_zero.mpr
      (zpow_two_ne_one_of_ne_zero (by omega))
    exact (mul_eq_zero.mp hmul).resolve_left hne
  let I₀ := stdPluckerEmb hkn
  have heval_pois := isPoissonAlgHom_originEvalLoc c S hkn hB hev0_pois
  have hcomp_chart := originEvalLoc_comp_chartAction (K := K) hkn
  refine LinearMap.ext fun f ↦ LinearMap.ext fun g ↦ ?_
  apply chartToSLCoord_injective K hkn I₀
  have h1 := AlgHom.congr_fun hcomp_chart (B f g)
  have h2 := (LinearMap.isPoissonAlgHom_iff _ _ _).mp hHom f g
  have h3 := (LinearMap.isPoissonAlgHom_iff _ _ _).mp heval_pois
    (chartActionAlgHom K I₀ I₀ f) (chartActionAlgHom K I₀ I₀ g)
  have hf := AlgHom.congr_fun hcomp_chart f
  have hg := AlgHom.congr_fun hcomp_chart g
  simp only [AlgHom.comp_apply] at h1 h2 hf hg
  have hS_eq : slChartBracket c S hkn I₀
        ((originEvalLoc hkn) ((chartActionAlgHom K I₀ I₀) f))
        ((originEvalLoc hkn) ((chartActionAlgHom K I₀ I₀) g)) =
      slChartBracket c S hkn I₀ (chartToSLCoord K hkn I₀ f) (chartToSLCoord K hkn I₀ g) :=
    (congrArg (fun x ↦ slChartBracket c S hkn I₀ x _) hf).trans
      (congrArg (slChartBracket c S hkn I₀ _) hg)
  have hstd := (LinearMap.isPoissonAlgHom_iff _ _ _).mp
    (isPoissonAlgHom_chartToSLCoord c S hkn I₀) f g
  have hchart_eq := h1.symm.trans ((congrArg (originEvalLoc hkn) h2).trans
    (h3.trans (hS_eq.trans hstd.symm)))
  simpa only [grassmannianScaledPolyBracket_eq_grassmannianChartBracket] using hchart_eq

/-- Rational-field Poisson homogeneity predicate on `GrassmannianRatField K k n`: `B_rat` is a
Poisson bracket restricting to a regular Poisson bracket `B` on `OpenCellPoly K k n` for which the
right $\mathrm{SL}_n$-action is Poisson into `chartActionBracket B hB c S`. -/
def IsPoissonHomogeneousRat {K : Type u} [Field K] [CharZero K] {k n : ℕ}
    (B_rat : GrassmannianRatField K k n →ₗ[K] GrassmannianRatField K k n →ₗ[K]
      GrassmannianRatField K k n)
    (c : K) (S : CartanSkewMatrix K n) (hkn : k ≤ n) : Prop :=
  B_rat.IsPoissonBracket ∧
    ∃ (B : OpenCellPoly K k n →ₗ[K] OpenCellPoly K k n →ₗ[K] OpenCellPoly K k n)
      (hB : B.IsPoissonBracket),
      LinearMap.IsPoissonAlgHom B B_rat
        (IsScalarTower.toAlgHom K (OpenCellPoly K k n) (GrassmannianRatField K k n)) ∧
      let I₀ := stdPluckerEmb hkn
      LinearMap.IsPoissonAlgHom B (chartActionBracket B hB c S I₀ I₀)
        (chartActionAlgHom K I₀ I₀)

/-- Definitional formula for `IsPoissonHomogeneousRat`. -/
theorem isPoissonHomogeneousRat_def {K : Type u} [Field K] [CharZero K] {k n : ℕ}
    (B_rat : GrassmannianRatField K k n →ₗ[K] GrassmannianRatField K k n →ₗ[K]
      GrassmannianRatField K k n)
    (c : K) (S : CartanSkewMatrix K n) (hkn : k ≤ n) :
    IsPoissonHomogeneousRat B_rat c S hkn =
      (B_rat.IsPoissonBracket ∧
        ∃ (B : OpenCellPoly K k n →ₗ[K] OpenCellPoly K k n →ₗ[K] OpenCellPoly K k n)
          (hB : B.IsPoissonBracket),
          LinearMap.IsPoissonAlgHom B B_rat
            (IsScalarTower.toAlgHom K (OpenCellPoly K k n) (GrassmannianRatField K k n)) ∧
          let I₀ := stdPluckerEmb hkn
          LinearMap.IsPoissonAlgHom B (chartActionBracket B hB c S I₀ I₀)
            (chartActionAlgHom K I₀ I₀)) := by rfl

/-- `grassmannianScaledRatBracket c S hkn` satisfies `IsPoissonHomogeneousRat`. -/
theorem isPoissonHomogeneousRat_grassmannianScaledRatBracket {K : Type u} [Field K] [CharZero K]
    {k n : ℕ} (c : K) (S : CartanSkewMatrix K n) (hkn : k ≤ n) :
    IsPoissonHomogeneousRat (grassmannianScaledRatBracket c S hkn) c S hkn := by
  refine ⟨isPoissonBracket_grassmannianScaledRatBracket c S hkn,
    grassmannianScaledPolyBracket c S hkn,
    isPoissonBracket_grassmannianScaledPolyBracket c S hkn, ?_, ?_⟩
  · rw [grassmannianScaledRatBracket_def]
    exact (isPoissonBracket_grassmannianScaledPolyBracket c S hkn).isPoissonAlgHom_toAlgHom
      (nonZeroDivisors (OpenCellPoly K k n)) (GrassmannianRatField K k n)
  · exact isPoissonAlgHom_chartActionAlgHom_std c S hkn

/-- **Drinfeld uniqueness on `GrassmannianRatField K k n`**: `IsPoissonHomogeneousRat B_rat c S hkn`
holds iff `B_rat = grassmannianScaledRatBracket c S hkn`. -/
@[simp, grind =] theorem isPoissonHomogeneousRat_iff_eq {K : Type u} [Field K] [CharZero K]
    {k n : ℕ} (B_rat : GrassmannianRatField K k n →ₗ[K] GrassmannianRatField K k n →ₗ[K]
      GrassmannianRatField K k n)
    (c : K) (S : CartanSkewMatrix K n) (hkn : k ≤ n) :
    IsPoissonHomogeneousRat B_rat c S hkn ↔ B_rat = grassmannianScaledRatBracket c S hkn := by
  refine ⟨fun ⟨hB_rat, B, hB, hRestr, hHom⟩ ↦ ?_, fun hEq ↦ ?_⟩
  · have hB_eq : B = grassmannianScaledPolyBracket c S hkn :=
      eq_grassmannianScaledPolyBracket_of_poissonHomogeneous c S hkn hB hHom
    subst hB_eq
    rw [grassmannianScaledRatBracket_def]
    exact (isPoissonBracket_grassmannianScaledPolyBracket c S
      hkn).eq_localization_of_isPoissonAlgHom
      (nonZeroDivisors (OpenCellPoly K k n)) (GrassmannianRatField K k n) hB_rat hRestr
  · rw [hEq]
    exact isPoissonHomogeneousRat_grassmannianScaledRatBracket c S hkn

end DrinfeldUniqueness

/-! ### Equation (4.1) Sign Erratum Counterexamples -/

section Eq41Erratum

/-- Literal biderivation printed in `poisongrass2.tex` Eq. (4.1) (line 631):
$\{y_{ij}, y_{\alpha\beta}\} = \frac{\mathrm{sign}(\alpha - i) - \mathrm{sign}(\beta - j)}{2}
y_{i\beta} y_{\alpha j}$. -/
noncomputable def printedEq41Bracket (K : Type*) [Field K] (k n : ℕ) :
    OpenCellPoly K k n →ₗ[K] OpenCellPoly K k n →ₗ[K] OpenCellPoly K k n :=
  MvPolynomial.polyBiderivation fun p q ↦
    MvPolynomial.C
      (((intSign ((q.1 : ℤ) - (p.1 : ℤ)) - intSign ((q.2 : ℤ) - (p.2 : ℤ))) / 2 : K)) *
      MvPolynomial.X (p.1, q.2) * MvPolynomial.X (q.1, p.2)

/-- Definitional equation for `printedEq41Bracket`. -/
theorem printedEq41Bracket_def (K : Type*) [Field K] (k n : ℕ) :
    printedEq41Bracket K k n = MvPolynomial.polyBiderivation fun p q ↦
      MvPolynomial.C
        (((intSign ((q.1 : ℤ) - (p.1 : ℤ)) - intSign ((q.2 : ℤ) - (p.2 : ℤ))) / 2 : K)) *
        MvPolynomial.X (p.1, q.2) * MvPolynomial.X (q.1, p.2) := by rfl

/-- Evaluation of `printedEq41Bracket` on coordinate indeterminates `MvPolynomial.X p, X q`. -/
@[simp, grind =] theorem printedEq41Bracket_X_X (K : Type*) [Field K] {k n : ℕ}
    (p q : Fin k × Fin (n - k)) :
    printedEq41Bracket K k n (MvPolynomial.X p) (MvPolynomial.X q) =
      MvPolynomial.C
        (((intSign ((q.1 : ℤ) - (p.1 : ℤ)) - intSign ((q.2 : ℤ) - (p.2 : ℤ))) / 2 : K)) *
        MvPolynomial.X (p.1, q.2) * MvPolynomial.X (q.1, p.2) := by
  rw [printedEq41Bracket_def, MvPolynomial.polyBiderivation_X_X]

/-- `printedEq41Bracket K k n` is the negative of `grassmannianStdPolyBracket K k n`. -/
theorem printedEq41Bracket_eq_neg (K : Type*) [Field K] (k n : ℕ) :
    printedEq41Bracket K k n = -grassmannianStdPolyBracket K k n := by
  refine LinearMap.ext fun f ↦ LinearMap.ext fun g ↦ ?_
  rw [printedEq41Bracket_def, LinearMap.neg_apply, LinearMap.neg_apply,
    grassmannianStdPolyBracket_def, MvPolynomial.polyBiderivation_eq_sum,
    MvPolynomial.polyBiderivation_eq_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have h : ((intSign ((q.1 : ℤ) - (p.1 : ℤ)) - intSign ((q.2 : ℤ) - (p.2 : ℤ))) / 2 : K) =
      -((intSign ((q.2 : ℤ) - (p.2 : ℤ)) - intSign ((q.1 : ℤ) - (p.1 : ℤ))) / 2) := by ring
  rw [h, map_neg]
  ring

/-- `printedEq41Bracket K k n` is a Poisson bracket for `k ≤ n` over any characteristic-zero
field `K`, equal to `(-1 : K) • grassmannianStdPolyBracket K k n`. -/
theorem isPoissonBracket_printedEq41Bracket (K : Type*) [Field K] [CharZero K] {k n : ℕ}
    (hkn : k ≤ n) : (printedEq41Bracket K k n).IsPoissonBracket := by
  have hEq : printedEq41Bracket K k n = (-1 : K) • grassmannianStdPolyBracket K k n := by
    rw [printedEq41Bracket_eq_neg, neg_one_smul]
  rw [hEq]
  exact (isPoissonBracket_grassmannianStdPolyBracket K hkn).smul (-1 : K)

/-- Counterexample on $G_1(3)$ to the sign printed in Eq. (4.1): over any
characteristic-zero field `K`, `printedEq41Bracket K 1 3` fails to be Poisson homogeneous with
respect to the standard Sklyanin bracket `R_0` (`S = 0`) on `SL_3`, via both `chartActionAlgHom`
and `chartToSLCoord`. -/
theorem not_isPoissonAlgHom_printedEq41_g13 (K : Type*) [Field K] [CharZero K] :
    let I₀ := stdPluckerEmb (show 1 ≤ 3 by omega)
    (¬ LinearMap.IsPoissonAlgHom (printedEq41Bracket K 1 3)
        (chartActionBracket (printedEq41Bracket K 1 3)
          (isPoissonBracket_printedEq41Bracket K (by omega)) (1 : K) 0 I₀ I₀)
        (chartActionAlgHom K I₀ I₀)) ∧
      (¬ LinearMap.IsPoissonAlgHom (printedEq41Bracket K 1 3)
        (slChartBracket (1 : K) 0 (by omega) I₀) (chartToSLCoord K (by omega) I₀)) := by
  intro I₀
  let p : Fin 1 × Fin (3 - 1) := (0, ⟨0, by omega⟩)
  let q : Fin 1 × Fin (3 - 1) := (0, ⟨1, by omega⟩)
  have hNe : printedEq41Bracket K 1 3 ≠ grassmannianScaledPolyBracket (1 : K) 0 (by omega) := by
    intro hEq
    have hpq := DFunLike.congr_fun (DFunLike.congr_fun hEq (MvPolynomial.X p)) (MvPolynomial.X q)
    have hval := congrArg (MvPolynomial.eval fun _ ↦ (1 : K)) hpq
    simp only [printedEq41Bracket_X_X, grassmannianScaledPolyBracket_X_X,
      CartanSkewMatrix.zero_matrix, Matrix.zero_apply, add_zero, sub_zero, zero_div,
      MvPolynomial.C_0, zero_mul, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, mul_one, p, q] at hval
    simp only [Fin.val_zero, Nat.cast_zero, Nat.cast_one, sub_self, sub_zero,
      zero_sub, intSign_zero, intSign_of_pos (by omega : (0 : ℤ) < 1)] at hval
    have h1 : (1 : K) = 0 := by rw [← add_halves (1 : K)]; linear_combination -hval
    exact one_ne_zero h1
  refine ⟨fun hHom ↦ hNe (eq_grassmannianScaledPolyBracket_of_poissonHomogeneous (1 : K)
      (0 : CartanSkewMatrix K 3) (by omega) (isPoissonBracket_printedEq41Bracket K (by omega))
      hHom),
    fun hSL ↦ hNe ?_⟩
  rw [grassmannianScaledPolyBracket_eq_grassmannianChartBracket]
  refine LinearMap.ext fun f ↦ LinearMap.ext fun g ↦ chartToSLCoord_injective K (by omega) I₀ ?_
  exact ((LinearMap.isPoissonAlgHom_iff _ _ _).mp hSL f g).trans
    ((LinearMap.isPoissonAlgHom_iff _ _ _).mp
      (isPoissonAlgHom_chartToSLCoord (1 : K) 0 (by omega) I₀) f g).symm

/-- Counterexample on $G_2(4)$ to the sign printed in Eq. (4.1): over any
characteristic-zero field `K` and for every `S : CartanSkewMatrix K 4`, `printedEq41Bracket K 2 4`
fails to be Poisson homogeneous with respect to the Sklyanin bracket `R_S` on `SL_4`, via both
`chartActionAlgHom` and `chartToSLCoord`. -/
theorem not_isPoissonAlgHom_printedEq41_g24 (K : Type*) [Field K] [CharZero K]
    (S : CartanSkewMatrix K 4) :
    let I₀ := stdPluckerEmb (show 2 ≤ 4 by omega)
    (¬ LinearMap.IsPoissonAlgHom (printedEq41Bracket K 2 4)
        (chartActionBracket (printedEq41Bracket K 2 4)
          (isPoissonBracket_printedEq41Bracket K (by omega)) (1 : K) S I₀ I₀)
        (chartActionAlgHom K I₀ I₀)) ∧
      (¬ LinearMap.IsPoissonAlgHom (printedEq41Bracket K 2 4)
        (slChartBracket (1 : K) S (by omega) I₀) (chartToSLCoord K (by omega) I₀)) := by
  intro I₀
  let p : Fin 2 × Fin (4 - 2) := (⟨0, by omega⟩, ⟨1, by omega⟩)
  let q : Fin 2 × Fin (4 - 2) := (⟨1, by omega⟩, ⟨0, by omega⟩)
  let ev : OpenCellPoly K 2 4 →ₐ[K] K :=
    MvPolynomial.aeval fun r ↦ if r = (⟨0, by omega⟩, ⟨0, by omega⟩) ∨
      r = (⟨1, by omega⟩, ⟨1, by omega⟩) then (1 : K) else 0
  have hev_pq : ev (MvPolynomial.X p) = 0 := by
    rw [MvPolynomial.aeval_X]
    refine ite_eq_right_iff.mpr fun h ↦ ?_
    rcases h with h | h <;> simp only [p, Prod.ext_iff, Fin.ext_iff] at h <;> omega
  have hev_qp : ev (MvPolynomial.X q) = 0 := by
    rw [MvPolynomial.aeval_X]
    refine ite_eq_right_iff.mpr fun h ↦ ?_
    rcases h with h | h <;> simp only [q, Prod.ext_iff, Fin.ext_iff] at h <;> omega
  have hev_00 : ev (MvPolynomial.X (⟨0, by omega⟩, ⟨0, by omega⟩)) = 1 := by
    rw [MvPolynomial.aeval_X]; exact ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl rfl) h
  have hev_11 : ev (MvPolynomial.X (⟨1, by omega⟩, ⟨1, by omega⟩)) = 1 := by
    rw [MvPolynomial.aeval_X]; exact ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr rfl) h
  have hNe : printedEq41Bracket K 2 4 ≠ grassmannianScaledPolyBracket (1 : K) S (by omega) := by
    intro hEq
    have hpq := DFunLike.congr_fun (DFunLike.congr_fun hEq (MvPolynomial.X p)) (MvPolynomial.X q)
    have hval := congrArg ev hpq
    have hpq0 : (p.1, q.2) = (⟨0, by omega⟩, ⟨0, by omega⟩) := rfl
    have hqp0 : (q.1, p.2) = (⟨1, by omega⟩, ⟨1, by omega⟩) := rfl
    simp only [printedEq41Bracket_X_X, grassmannianScaledPolyBracket_X_X, hpq0, hqp0,
      map_add, map_mul] at hval
    rw [hev_00, hev_11, hev_pq, hev_qp] at hval
    simp only [mul_zero, add_zero, mul_one, MvPolynomial.C_eq_algebraMap, AlgHom.commutes,
      p, q, Nat.cast_zero, Nat.cast_one, sub_zero, zero_sub,
      intSign_of_pos (by omega : (0 : ℤ) < 1), intSign_of_neg (by omega : (-1 : ℤ) < 0)] at hval
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at hval
    field_simp at hval
    exact (by norm_num : (4 : K) ≠ 0) (by linear_combination hval)
  refine ⟨fun hHom ↦ hNe (eq_grassmannianScaledPolyBracket_of_poissonHomogeneous (1 : K)
      S (by omega) (isPoissonBracket_printedEq41Bracket K (by omega)) hHom),
    fun hSL ↦ hNe ?_⟩
  rw [grassmannianScaledPolyBracket_eq_grassmannianChartBracket]
  refine LinearMap.ext fun f ↦ LinearMap.ext fun g ↦ chartToSLCoord_injective K (by omega) I₀ ?_
  exact ((LinearMap.isPoissonAlgHom_iff _ _ _).mp hSL f g).trans
    ((LinearMap.isPoissonAlgHom_iff _ _ _).mp
      (isPoissonAlgHom_chartToSLCoord (1 : K) S (by omega) I₀) f g).symm

end Eq41Erratum

end Papers.arxiv_0909_0361
