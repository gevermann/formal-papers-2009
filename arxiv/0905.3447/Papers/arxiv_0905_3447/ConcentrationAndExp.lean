module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Cinquemani, Mayank Agarwal,
   Debasish Chatterjee, and John Lygeros, "On convex problems in chance-constrained stochastic
   model predictive control", arXiv:0905.3447v1 (2009-05-21; DOI: 10.1016/j.automatica.2011.01.023),
   https://arxiv.org/abs/0905.3447v1. Original paper copyright (c) 2009 the authors, licensed under
   CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_0905_3447.ChanceConstraints

import PaperLib.Optimization.Conic.SProcedure
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Quantile
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Stochastic Model Predictive Control: Gaussian Concentration, Exponential and Ellipsoidal Bounds

Formalization of Sections 3.2.3, 3.2.4,
and 3.3 of Eugenio Cinquemani, Mayank Agarwal, Debasish Chatterjee, and
John Lygeros, *On convex problems in chance-constrained stochastic model predictive control*
(`arXiv:0905.3447v1`).

## Main declarations

- **Section 3.2.3 (`\label{s:comparison}`, Proposition 8 `\label{p:conc}`)**:
  `gaussian_concentration_upper_card`, `gaussian_concentration_lower_card`,
  `gaussian_concentration_upper`, `gaussian_concentration_lower`,
  `hasLaw_gaussian_concentration_upper`, `hasLaw_gaussian_concentration_lower`,
  `polytopicSOCPFeasibleSet_anti`, `strictAntiOn_polytopicSepScale`,
  `polytopicSepScale_div_le_of_le`, `chanceConstraint_polytopic_of_equal_sepSOCP`,
  `chiSqConfidenceRadius_mono`, `polytopicSepScale_le_chiSqConfidenceRadius`,
  `polytopicSepScale_div_le_sqrt_two_log`, `sqrt_mul_one_sub_lt_chiSqConfidenceRadius`.
- **Section 3.2.4 (`\label{section:approxviaexp}`, Lemma 9 `\label{p:expcons}`, Proposition 10
  `\label{proposition:GaussExp}`)**: `expApproxPhi`, `one_sub_prod_indicator_le_expApproxPhi`,
  `chanceConstraintIndicator_le_expApproxPhi_sub`, `one_sub_probReal_le_integral_expApproxPhi`,
  `one_sub_probReal_le_erealExpectationPos_expApproxPhi`, `integrable_expApproxPhi_polytopic`,
  `integral_expApproxPhi_polytopic_eq`, `polytopicExpApproxFeasibleSet`, `convexOn_log_sum_exp`,
  `convexOn_univ_log_polytopicExpApprox`, `convex_polytopicExpApproxFeasibleSet`,
  `chanceConstraint_polytopic_of_expApprox`, `convexOn_expectedCost_polytopicExpApproxFeasibleSet`,
  `relaxedConstraintFeasibleSet_mono`, `expApproxPhi_feasibleSet_subset_chanceConstraint`.
- **Section 3.3 (`\label{sec:ellipconstr}`, Proposition 11 `\label{prop:ellipLMI}`)**:
  `ellipsoidalConstraint`, `ellipOffset`, `ellipNoiseMat`, `ellipNormalizedNoise`,
  `ellipNormalizedOffset`, `ellipConstraintLMI`, `closedLoopJoint_sub_eq`,
  `ellipsoidalConstraint_closedLoopJoint`, `ellipsoidalConstraint_closedLoopJoint_of_posSemidef`,
  `ellipConstraintLMI_nonneg_iff_schur`, `norm_ellipNormalized_le_one_of_lmi`,
  `ellipConstraintLMI_one_sub_smul_add_smul`, `convex_ellipLMIPairFeasibleSet`,
  `convex_ellipLMIFeasibleSet`, `chanceConstraint_ellipsoidal_of_lmi`,
  `convexOn_expectedCost_ellipLMIFeasibleSet`, `convexOn_expectedCost_ellipLMIPairFeasibleSet`,
  `exists_concentrationAndExp_nontrivial_witness`.

## Source correspondence

Anchored to `ConvexSMPC.tex` (lines 958--1260).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_0905_3447

open Matrix MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability WithLp
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace

/-! ### Private Euclidean, calculus, and matrix helpers -/

section Helpers

private lemma toEuclideanLin_eval {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) (i : ι) : M.toEuclideanLin x i = ∑ j, M i j * x j :=
  rfl

private lemma toEuclideanLin_mul_apply {ι κ ν : Type*}
    [Finite ι] [Fintype κ] [Fintype ν] [DecidableEq κ] [DecidableEq ν]
    (M : Matrix ι κ ℝ) (N : Matrix κ ν ℝ) (x : EuclideanSpace ℝ ν) :
    (M * N).toEuclideanLin x = M.toEuclideanLin (N.toEuclideanLin x) := by
  have := Fintype.ofFinite ι
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

private lemma smul_toEuclideanLin_apply {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (c : ℝ) (M : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) :
    (c • M).toEuclideanLin x = c • M.toEuclideanLin x := by
  ext i; simp [toEuclideanLin_eval, Finset.mul_sum]

private lemma inner_toEuclideanLin_eq_transpose_inner {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (M : Matrix κ ι ℝ) (u : EuclideanSpace ℝ κ) (v : EuclideanSpace ℝ ι) :
    ⟪u, M.toEuclideanLin v⟫ = ⟪Mᵀ.toEuclideanLin u, v⟫ := by
  have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint M
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hadj
  rw [← LinearMap.adjoint_inner_left, ← hadj]

private lemma norm_cfcSqrt_sq_eq_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (x : EuclideanSpace ℝ ι) :
    ‖(CFC.sqrt S).toEuclideanLin x‖ ^ 2 = ⟪x, S.toEuclideanLin x⟫ := by
  have hsymm : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)).isHermitian.eq
  rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_eq_transpose_inner, hsymm,
    ← toEuclideanLin_mul_apply, CFC.sqrt_mul_sqrt_self S hS.nonneg, real_inner_comm]

private lemma cfcSqrt_inv_cfcSqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ ι) :
    (CFC.sqrt S).toEuclideanLin ((CFC.sqrt S)⁻¹.toEuclideanLin x) = x := by
  have hunit : IsUnit (CFC.sqrt S).det := isUnit_iff_ne_zero.mpr fun h ↦ by
    have hp := hS.det_pos
    rw [← CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg, Matrix.det_mul, h, mul_zero] at hp
    exact lt_irrefl 0 hp
  rw [← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv _ hunit]; ext i; simp

private lemma inner_polytopicNoiseRow {N m n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Tx : Matrix (Fin r) (Fin (N + 1) × Fin n) ℝ)
    (Tu : Matrix (Fin r) (Fin N × Fin m) ℝ) (G : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ)
    (i : Fin r) (wBar : EuclideanSpace ℝ (Fin N × Fin n)) :
    ⟪polytopicNoiseRow A B Tx Tu G i, wBar⟫ =
      (polytopicNoiseMat A B Tx Tu G).toEuclideanLin wBar i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, polytopicNoiseRow_apply,
    toEuclideanLin_eval]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma nonpos_Ico_zero_one_of_deriv_nonpos {f f' : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ico 0 1)) (hderiv : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivAt f (f' x) x)
    (hnonpos : ∀ x ∈ Set.Ico (0 : ℝ) 1, f' x ≤ 0) (hf0 : f 0 ≤ 0) {ε : ℝ}
    (hε : ε ∈ Set.Ico (0 : ℝ) 1) : f ε ≤ 0 :=
  ((antitoneOn_of_deriv_nonpos (convex_Ico 0 1) hcont
    (fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    fun x hx ↦ (hderiv x (interior_subset hx)).deriv ▸ hnonpos x (interior_subset hx))
    ⟨le_rfl, zero_lt_one⟩ hε hε.1).trans hf0

private lemma continuousOn_log_one_sub :
    ContinuousOn (fun x : ℝ ↦ Real.log (1 - x)) (Set.Ico 0 1) :=
  Real.continuousOn_log.comp (continuous_const.sub continuous_id).continuousOn fun _ hx ↦
    Set.mem_compl_singleton_iff.mpr (sub_ne_zero.mpr hx.2.ne')

private lemma neg_div_one_sub_sub_log_one_sub_le {ε : ℝ} (hε : ε ∈ Set.Ico (0 : ℝ) 1) :
    -ε / (1 - ε) - Real.log (1 - ε) ≤ -(ε ^ 2) / 2 := by
  have h1c : ContinuousOn (fun x : ℝ ↦ 1 - x) (Set.Ico 0 1) :=
    (continuous_const.sub continuous_id).continuousOn
  have hle := nonpos_Ico_zero_one_of_deriv_nonpos
    (f := fun x ↦ -x / (1 - x) - Real.log (1 - x) + x ^ 2 / 2)
    (f' := fun x ↦ x ^ 2 * (x - 2) / (1 - x) ^ 2)
    (((continuousOn_id.neg.div h1c fun _ hx ↦ sub_ne_zero.mpr hx.2.ne').sub
      continuousOn_log_one_sub).add ((continuous_pow 2).div_const 2).continuousOn)
    (fun x hx ↦ by
      have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.2.ne'
      have hd1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
        simpa using (hasDerivAt_id' x).const_sub 1
      convert (((hasDerivAt_id' x).fun_neg.fun_div hd1 h1x).fun_sub (hd1.log h1x)).fun_add
        (((hasDerivAt_id' x).fun_pow 2).div_const 2) using 1; field_simp [h1x]; ring)
    (fun x hx ↦ div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) (by linarith [hx.2])) (sq_nonneg _))
    (by norm_num) hε
  linarith

private lemma log_one_sub_add_le {ε : ℝ} (hε : ε ∈ Set.Ico (0 : ℝ) 1) :
    Real.log (1 - ε) + ε ≤ -(ε ^ 2) / 2 := by
  have hle := nonpos_Ico_zero_one_of_deriv_nonpos
    (f := fun x ↦ Real.log (1 - x) + x + x ^ 2 / 2) (f' := fun x ↦ -(x ^ 2) / (1 - x))
    ((continuousOn_log_one_sub.add continuousOn_id).add
      ((continuous_pow 2).div_const 2).continuousOn)
    (fun x hx ↦ by
      have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.2.ne'
      have hd1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
        simpa using (hasDerivAt_id' x).const_sub 1
      convert ((hd1.log h1x).fun_add (hasDerivAt_id' x)).fun_add
        (((hasDerivAt_id' x).fun_pow 2).div_const 2) using 1; field_simp [h1x]; ring)
    (fun x hx ↦ div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (sub_pos.mpr hx.2).le)
    (by norm_num) hε
  linarith

private lemma continuous_mahalanobisDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (h : EuclideanSpace ℝ ι) :
    Continuous (fun ξ : EuclideanSpace ℝ ι ↦ mahalanobisDist S h ξ) := by
  rw [funext (mahalanobisDist_def S h)]
  exact Real.continuous_sqrt.comp ((continuous_id.sub continuous_const).inner
    (S⁻¹.toEuclideanLin.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)))

private lemma hasLaw_mahalanobisDist_sq_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    HasLaw (fun ξ ↦ mahalanobisDist S h ξ ^ 2)
      (chiSquaredMeasure (Fintype.card ι : ℝ)) (multivariateGaussian h S) := by
  simpa only [id_eq] using
    hasLaw_mahalanobisDist_sq_multivariateGaussian hS (HasLaw.id (μ := multivariateGaussian h S))

private lemma chiSquaredMeasure_quantile_nonneg_nat (k : ℕ) {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    0 ≤ (chiSquaredMeasure (k : ℝ)).quantile u := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Measure.quantile_dirac 0 hu.1 hu.2.le]
  · by_contra hlt
    have hcdf := Measure.le_cdf_quantile (chiSquaredMeasure (k : ℝ)) hu.2
    rw [cdf_chiSquaredMeasure_eq (Nat.cast_pos.mpr hk),
      regularizedGamma_eq_zero_of_nonpos_right _ (by linarith)] at hcdf
    exact not_le.mpr hu.1 hcdf

private lemma probReal_mahalanobisSq_le_chiSqConfidenceRadius {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι}
    {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (hX : HasLaw X (multivariateGaussian m S) P) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    1 - α ≤
      P.real {ω | mahalanobisSq m S (X ω) ≤ chiSqConfidenceRadius (Fintype.card ι) α ^ 2} := by
  have _ := hX.isProbabilityMeasure
  have _ := isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg (Fintype.card ι))
  have hlaw_sq : HasLaw (fun ω ↦ mahalanobisSq m S (X ω))
      (chiSquaredMeasure (Fintype.card ι : ℝ)) P :=
    (funext fun ω ↦ (sq_mahalanobisDist hS m (X ω)).symm) ▸
      hasLaw_mahalanobisDist_sq_multivariateGaussian hS hX
  rw [chiSqConfidenceRadius_def, Real.sq_sqrt (chiSquaredMeasure_quantile_nonneg_nat
      (Fintype.card ι) ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩),
    hlaw_sq.measureReal_eq measurableSet_Iic, Set.Iic_def, ← cdf_eq_real]
  exact Measure.le_cdf_quantile _ (sub_lt_self 1 hα.1)

private lemma sum_elim_dotProduct_fromBlocks {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A : Matrix ι₁ ι₁ ℝ) (B : Matrix ι₁ ι₂ ℝ) (C : Matrix ι₂ ι₁ ℝ) (D : Matrix ι₂ ι₂ ℝ)
    (a : ι₁ → ℝ) (b : ι₂ → ℝ) :
    Sum.elim a b ⬝ᵥ Matrix.fromBlocks A B C D *ᵥ Sum.elim a b =
      a ⬝ᵥ A *ᵥ a + a ⬝ᵥ B *ᵥ b + b ⬝ᵥ C *ᵥ a + b ⬝ᵥ D *ᵥ b := by
  rw [Matrix.fromBlocks_mulVec]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.add_apply,
    Function.comp_def, mul_add, Finset.sum_add_distrib]; ring

private lemma nonneg_fromBlocks_diag {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {A : Matrix ι₁ ι₁ ℝ} {D : Matrix ι₂ ι₂ ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) :
    0 ≤ Matrix.fromBlocks A 0 0 D := by
  have := Fintype.ofFinite ι₁; have := Fintype.ofFinite ι₂
  rw [Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_iff_dotProduct_mulVec] at hA hD ⊢
  refine ⟨Matrix.IsHermitian.fromBlocks hA.1 (by simp) hD.1, fun u ↦ ?_⟩
  rw [star_trivial, ← Sum.elim_comp_inl_inr u, sum_elim_dotProduct_fromBlocks]
  simp only [Matrix.zero_mulVec, dotProduct_zero, add_zero]
  exact add_nonneg (by simpa [star_trivial] using hA.2 (u ∘ Sum.inl))
    (by simpa [star_trivial] using hD.2 (u ∘ Sum.inr))

end Helpers

/-! ### Section 3.2.3: Gaussian concentration of measure and method comparison (Proposition 8) -/

section ComparisonAndConcentration

/-- Upper tail concentration inequality for the Mahalanobis distance of
`multivariateGaussian h Sigma'` on any finite index type `ι`. -/
theorem gaussian_concentration_upper_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : EuclideanSpace ℝ ι) {Sigma' : Matrix ι ι ℝ} (hSigma : Sigma'.PosDef)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (multivariateGaussian h Sigma').real
        {ξ | √((Fintype.card ι : ℝ) / (1 - ε)) < mahalanobisDist Sigma' h ξ} ≤
      Real.exp (-(Fintype.card ι : ℝ) * ε ^ 2 / 4) := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hr0 | hr
  · have hsub : {ξ : EuclideanSpace ℝ ι |
        √((Fintype.card ι : ℝ) / (1 - ε)) < mahalanobisDist Sigma' h ξ} = ∅ := by
      ext ξ
      simp [hr0, show ξ = h from by ext i; exact (Fintype.card_eq_zero_iff.mp hr0).elim i,
        mahalanobisDist_self]
    rw [hsub, measureReal_empty]; positivity
  · have hr_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hr
    have h1ε : 0 < 1 - ε := sub_pos.mpr hε.2
    have _ := isProbabilityMeasure_chiSquaredMeasure hr_pos.le
    have hsub : {ξ | √((Fintype.card ι : ℝ) / (1 - ε)) < mahalanobisDist Sigma' h ξ} ⊆
        {ξ | (Fintype.card ι : ℝ) / (1 - ε) ≤ mahalanobisDist Sigma' h ξ ^ 2} := fun ξ hξ ↦
      (Real.sq_sqrt (div_nonneg hr_pos.le h1ε.le)).symm ▸
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hξ.le 2
    have hcher := measure_ge_le_exp_mul_mgf (μ := chiSquaredMeasure (Fintype.card ι : ℝ)) (X := id)
      (t := ε / 2) ((Fintype.card ι : ℝ) / (1 - ε)) (div_pos hε.1 two_pos).le (by
        change ε / 2 ∈ integrableExpSet id (chiSquaredMeasure (Fintype.card ι : ℝ))
        rw [integrableExpSet_id_chiSquaredMeasure hr_pos, Set.mem_Iio]; linarith [hε.2])
    rw [mgf_id_chiSquaredMeasure hr_pos.le (by linarith [hε.2] : ε / 2 < 2⁻¹),
      show 1 - 2 * (ε / 2) = 1 - ε by ring, Real.rpow_def_of_pos h1ε, ← Real.exp_add] at hcher
    have hexp_le : -(ε / 2) * ((Fintype.card ι : ℝ) / (1 - ε)) +
        Real.log (1 - ε) * -((Fintype.card ι : ℝ) / 2) ≤ -(Fintype.card ι : ℝ) * ε ^ 2 / 4 := by
      rw [show -(ε / 2) * ((Fintype.card ι : ℝ) / (1 - ε)) +
          Real.log (1 - ε) * -((Fintype.card ι : ℝ) / 2) =
          (Fintype.card ι : ℝ) / 2 * (-ε / (1 - ε) - Real.log (1 - ε)) by ring,
        show -(Fintype.card ι : ℝ) * ε ^ 2 / 4 = (Fintype.card ι : ℝ) / 2 * (-(ε ^ 2) / 2) by ring]
      exact mul_le_mul_of_nonneg_left (neg_div_one_sub_sub_log_one_sub_le ⟨hε.1.le, hε.2⟩)
        (by positivity)
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans
      (((hasLaw_mahalanobisDist_sq_self h hSigma).measureReal_eq measurableSet_Ici).symm ▸
        hcher.trans (Real.exp_le_exp.mpr hexp_le))

/-- Lower tail concentration inequality for the Mahalanobis distance of
`multivariateGaussian h Sigma'` on any finite index type `ι`. -/
theorem gaussian_concentration_lower_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : EuclideanSpace ℝ ι) {Sigma' : Matrix ι ι ℝ} (hSigma : Sigma'.PosDef)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (multivariateGaussian h Sigma').real
        {ξ | mahalanobisDist Sigma' h ξ < √((Fintype.card ι : ℝ) * (1 - ε))} ≤
      Real.exp (-(Fintype.card ι : ℝ) * ε ^ 2 / 4) := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hr0 | hr
  · have hsub : {ξ : EuclideanSpace ℝ ι |
        mahalanobisDist Sigma' h ξ < √((Fintype.card ι : ℝ) * (1 - ε))} = ∅ := by
      ext ξ; simp [hr0, mahalanobisDist_nonneg Sigma' h ξ]
    rw [hsub, measureReal_empty]; positivity
  · have hr_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hr
    have h1ε : 0 < 1 - ε := sub_pos.mpr hε.2
    have _ := isProbabilityMeasure_chiSquaredMeasure hr_pos.le
    have hsub : {ξ | mahalanobisDist Sigma' h ξ < √((Fintype.card ι : ℝ) * (1 - ε))} ⊆
        {ξ | mahalanobisDist Sigma' h ξ ^ 2 ≤ (Fintype.card ι : ℝ) * (1 - ε)} := fun ξ hξ ↦
      (Real.sq_sqrt (mul_nonneg hr_pos.le h1ε.le)).symm ▸
        pow_le_pow_left₀ (mahalanobisDist_nonneg Sigma' h ξ) hξ.le 2
    let t : ℝ := -ε / (2 * (1 - ε))
    have ht_nonpos : t ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.1.le) (by positivity)
    have ht_lt : t < 2⁻¹ := lt_of_le_of_lt ht_nonpos (by norm_num)
    have hcher := measure_le_le_exp_mul_mgf (μ := chiSquaredMeasure (Fintype.card ι : ℝ)) (X := id)
      ((Fintype.card ι : ℝ) * (1 - ε)) ht_nonpos (by
        change t ∈ integrableExpSet id (chiSquaredMeasure (Fintype.card ι : ℝ))
        rw [integrableExpSet_id_chiSquaredMeasure hr_pos, Set.mem_Iio]
        simpa only [one_div] using ht_lt)
    have hbase : 1 - 2 * t = (1 - ε)⁻¹ := by dsimp only [t]; field_simp [h1ε.ne']; ring
    rw [mgf_id_chiSquaredMeasure hr_pos.le ht_lt, hbase, Real.rpow_def_of_pos (inv_pos.mpr h1ε),
      Real.log_inv, ← Real.exp_add] at hcher
    have hexp_le : -t * ((Fintype.card ι : ℝ) * (1 - ε)) +
        -Real.log (1 - ε) * -((Fintype.card ι : ℝ) / 2) ≤ -(Fintype.card ι : ℝ) * ε ^ 2 / 4 := by
      rw [show -t * ((Fintype.card ι : ℝ) * (1 - ε)) +
          -Real.log (1 - ε) * -((Fintype.card ι : ℝ) / 2) =
          (Fintype.card ι : ℝ) / 2 * (Real.log (1 - ε) + ε) by
        dsimp only [t]; field_simp [h1ε.ne']; ring]
      linarith [mul_le_mul_of_nonneg_left (log_one_sub_add_le ⟨hε.1.le, hε.2⟩)
        (by positivity : (0 : ℝ) ≤ (Fintype.card ι : ℝ) / 2)]
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans
      (((hasLaw_mahalanobisDist_sq_self h hSigma).measureReal_eq measurableSet_Iic).symm ▸
        hcher.trans (Real.exp_le_exp.mpr hexp_le))

/-- Upper tail concentration inequality for the Mahalanobis norm of an `r`-dimensional
multivariate Gaussian `multivariateGaussian h Sigma'`. -/
theorem gaussian_concentration_upper {r : ℕ} (h : EuclideanSpace ℝ (Fin r))
    {Sigma' : Matrix (Fin r) (Fin r) ℝ} (hSigma : Sigma'.PosDef)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (multivariateGaussian h Sigma').real
        {ξ | √((r : ℝ) / (1 - ε)) < mahalanobisDist Sigma' h ξ} ≤
      Real.exp (-(r : ℝ) * ε ^ 2 / 4) := by
  simpa only [Fintype.card_fin] using gaussian_concentration_upper_card h hSigma hε

/-- Lower tail concentration inequality for the Mahalanobis norm of an `r`-dimensional
multivariate Gaussian `multivariateGaussian h Sigma'`. -/
theorem gaussian_concentration_lower {r : ℕ} (h : EuclideanSpace ℝ (Fin r))
    {Sigma' : Matrix (Fin r) (Fin r) ℝ} (hSigma : Sigma'.PosDef)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (multivariateGaussian h Sigma').real
        {ξ | mahalanobisDist Sigma' h ξ < √((r : ℝ) * (1 - ε))} ≤
      Real.exp (-(r : ℝ) * ε ^ 2 / 4) := by
  simpa only [Fintype.card_fin] using gaussian_concentration_lower_card h hSigma hε

/-- Random-vector `HasLaw` form of `gaussian_concentration_upper`. -/
theorem hasLaw_gaussian_concentration_upper {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ℕ} {X : Ω → EuclideanSpace ℝ (Fin r)} {h : EuclideanSpace ℝ (Fin r)}
    {Sigma' : Matrix (Fin r) (Fin r) ℝ} (hSigma : Sigma'.PosDef)
    (hX : HasLaw X (multivariateGaussian h Sigma') P) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    P.real {ω | √((r : ℝ) / (1 - ε)) < mahalanobisDist Sigma' h (X ω)} ≤
      Real.exp (-(r : ℝ) * ε ^ 2 / 4) := by
  rw [hX.measureReal_eq
    (measurableSet_lt measurable_const (continuous_mahalanobisDist Sigma' h).measurable)]
  exact gaussian_concentration_upper h hSigma hε

/-- Random-vector `HasLaw` form of `gaussian_concentration_lower`. -/
theorem hasLaw_gaussian_concentration_lower {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ℕ} {X : Ω → EuclideanSpace ℝ (Fin r)} {h : EuclideanSpace ℝ (Fin r)}
    {Sigma' : Matrix (Fin r) (Fin r) ℝ} (hSigma : Sigma'.PosDef)
    (hX : HasLaw X (multivariateGaussian h Sigma') P) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    P.real {ω | mahalanobisDist Sigma' h (X ω) < √((r : ℝ) * (1 - ε))} ≤
      Real.exp (-(r : ℝ) * ε ^ 2 / 4) := by
  rw [hX.measureReal_eq
    (measurableSet_lt (continuous_mahalanobisDist Sigma' h).measurable measurable_const)]
  exact gaussian_concentration_lower h hSigma hε

/-- Smaller SOCP scale factors `β` produce larger feasible sets. -/
theorem polytopicSOCPFeasibleSet_anti {N m n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (Tx : Matrix (Fin r) (Fin (N + 1) × Fin n) ℝ) (Tu : Matrix (Fin r) (Fin N × Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin r)) (SigmaBar : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    {β₁ β₂ : Fin r → ℝ} (hβ : ∀ i, β₁ i ≤ β₂ i) :
    polytopicSOCPFeasibleSet A B x₀ Tx Tu y SigmaBar β₂ ⊆
      polytopicSOCPFeasibleSet A B x₀ Tx Tu y SigmaBar β₁ := fun θ hθ ↦
  ⟨hθ.1, fun i ↦ by
    nlinarith [hθ.2 i, hβ i,
      norm_nonneg ((CFC.sqrt SigmaBar).toEuclideanLin (polytopicNoiseRow A B Tx Tu θ.1 i))]⟩

/-- `polytopicSepScale` is strictly decreasing on `(0, 1)`. -/
theorem strictAntiOn_polytopicSepScale :
    StrictAntiOn polytopicSepScale (Set.Ioo (0 : ℝ) 1) := fun _ h₁ _ h₂ _ ↦ by
  rw [polytopicSepScale_def, polytopicSepScale_def]
  exact mul_lt_mul_of_pos_left
    (Real.strictMonoOn_erfInv ⟨by linarith [h₂.2], by linarith [h₂.1]⟩
      ⟨by linarith [h₁.2], by linarith [h₁.1]⟩ (by linarith)) (Real.sqrt_pos.mpr zero_lt_two)

/-- Under equal allocation `αᵢ = α / r`, `polytopicSepScale (α / r)` is nondecreasing in `r`. -/
theorem polytopicSepScale_div_le_of_le {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {r₁ r₂ : ℕ} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) :
    polytopicSepScale (α / (r₁ : ℝ)) ≤ polytopicSepScale (α / (r₂ : ℝ)) := by
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hmem (k : ℕ) (hk : 0 < k) : α / (k : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos hα.1 (Nat.cast_pos.mpr hk), (div_le_self hα.1.le (by exact_mod_cast hk)).trans_lt
        hα.2⟩
    exact (strictAntiOn_polytopicSepScale (hmem r₂ (lt_trans hr₁ hlt)) (hmem r₁ hr₁)
      (div_lt_div_of_pos_left hα.1 (Nat.cast_pos.mpr hr₁) (Nat.cast_lt.mpr hlt))).le

/-- Equal-allocation constraint separation (`αᵢ = α / r`) certifies the joint polytopic chance
constraint for every `0 < r` and `α ∈ (0, 1)`. -/
theorem chanceConstraint_polytopic_of_equal_sepSOCP {N m n r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (Tx : Matrix (Fin r) (Fin (N + 1) × Fin n) ℝ)
    (Tu : Matrix (Fin r) (Fin N × Fin m) ℝ) (y : EuclideanSpace ℝ (Fin r))
    (SigmaBar : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (hSigma : SigmaBar.PosDef)
    {wBar : Ω → EuclideanSpace ℝ (Fin N × Fin n)}
    (hw : HasLaw wBar (multivariateGaussian 0 SigmaBar) P)
    (θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m))
    (hr : 0 < r) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hsocp : ∀ i : Fin r, polytopicOffset A B x₀ Tx Tu y θ.2 i +
      polytopicSepScale (α / (r : ℝ)) *
        ‖(CFC.sqrt SigmaBar).toEuclideanLin (polytopicNoiseRow A B Tx Tu θ.1 i)‖ ≤ 0) :
    1 - α ≤
      P.real {ω | ∀ i, polytopicConstraint Tx Tu y (closedLoopJoint A B x₀ θ (wBar ω)) i ≤ 0} := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  exact chanceConstraint_polytopic_of_sepSOCP A B x₀ Tx Tu y SigmaBar hSigma hw θ
    (fun _ ↦ ⟨div_pos hα.1 hr_pos, (div_le_self hα.1.le (by exact_mod_cast hr)).trans_lt hα.2⟩)
    (by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hr_pos.ne'])
    hsocp

/-- `chiSqConfidenceRadius k α` is nondecreasing in the degrees of freedom `k`. -/
theorem chiSqConfidenceRadius_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    chiSqConfidenceRadius k₁ α ≤ chiSqConfidenceRadius k₂ α := by
  rcases Nat.eq_zero_or_pos k₁ with rfl | hk₁
  · rw [chiSqConfidenceRadius_def, Nat.cast_zero, chiSquaredMeasure_zero,
      Measure.quantile_dirac 0 (sub_pos.mpr hα.2) (sub_lt_self 1 hα.1).le]
    simp [chiSqConfidenceRadius_nonneg]
  · let μ₁ := chiSquaredMeasure (k₁ : ℝ); let μd := chiSquaredMeasure ((k₂ - k₁ : ℕ) : ℝ)
    let μ₂ := chiSquaredMeasure (k₂ : ℝ)
    have _ := isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg k₁)
    have _ := isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg (k₂ - k₁))
    have _ := isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg k₂)
    have hconv : μ₂ = μ₁ ∗ μd := by
      rw [chiSquaredMeasure_conv_chiSquaredMeasure (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        ← Nat.cast_add, Nat.add_sub_of_le hk]
    have hcdf_le (x : ℝ) : cdf μ₂ x ≤ cdf μ₁ x := by
      rw [cdf_eq_real, cdf_eq_real, Measure.real, Measure.real, hconv, Measure.conv,
        Measure.map_apply (by fun_prop) measurableSet_Iic]
      refine ENNReal.toReal_mono (measure_ne_top μ₁ _) ?_
      rw [show μ₁ (Set.Iic x) = (μ₁.prod μd) (Set.Iic x ×ˢ Set.univ) by
        rw [Measure.prod_prod, measure_univ, mul_one]]
      refine measure_mono_ae ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae
        (ae_nonneg_chiSquaredMeasure ((k₂ - k₁ : ℕ) : ℝ))] with p hp hsum
      exact ⟨le_trans (le_add_of_nonneg_right hp) hsum, Set.mem_univ _⟩
    have hu : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
    have _ := nullSingletonClass_chiSquaredMeasure (Nat.cast_pos.mpr (lt_of_lt_of_le hk₁ hk))
    exact Real.sqrt_le_sqrt ((Measure.quantile_le_iff μ₁ hu.1 hu.2).mpr
      ((Measure.cdf_quantile_of_noAtoms μ₂ hu.1 hu.2).symm.le.trans (hcdf_le _)))

/-- At `r = 1` constraint, `polytopicSepScale α ≤ chiSqConfidenceRadius k α` for `1 ≤ k`. -/
theorem polytopicSepScale_le_chiSqConfidenceRadius {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {k : ℕ} (hk : 1 ≤ k) :
    polytopicSepScale α ≤ chiSqConfidenceRadius k α := by
  refine le_trans ?_ (chiSqConfidenceRadius_mono hk hα)
  by_cases hhalf : α ≤ 1 / 2
  · let c := chiSqConfidenceRadius 1 α
    have _ := isProbabilityMeasure_chiSquaredMeasure zero_le_one
    have _ := nullSingletonClass_chiSquaredMeasure zero_lt_one
    have hprob1 : (chiSquaredMeasure 1).real (Set.Iic (c ^ 2)) = 1 - α := by
      rw [show c ^ 2 = (chiSquaredMeasure 1).quantile (1 - α) by
          simpa [c] using sq_chiSqConfidenceRadius zero_lt_one hα, ← cdf_eq_real]
      exact Measure.cdf_quantile_of_noAtoms _ (sub_pos.mpr hα.2) (sub_lt_self 1 hα.1)
    have hsub : {x : ℝ | x ^ 2 ≤ c ^ 2} ⊆ Set.Iic c := fun x hx ↦
      (abs_le.mp (sq_le_sq.mp (by simpa [sq_abs] using hx))).2.trans
        (abs_of_nonneg (chiSqConfidenceRadius_nonneg 1 α)).le
    have hq := (Measure.quantile_le_iff (gaussianReal 0 1) (sub_pos.mpr hα.2)
      (sub_lt_self 1 hα.1)).mpr (by
        rw [cdf_eq_real, ← hprob1, ← gaussianReal_map_sq,
          map_measureReal_apply (by fun_prop) measurableSet_Iic]
        exact measureReal_mono hsub (measure_ne_top _ _))
    rw [quantile_gaussianReal_zero_one ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩] at hq
    rwa [polytopicSepScale_def, show 1 - 2 * α = 2 * (1 - α) - 1 by ring]
  · exact (polytopicSepScale_neg_of_gt_half (lt_of_not_ge hhalf) hα.2).le.trans
      (chiSqConfidenceRadius_nonneg 1 α)

/-- Logarithmic upper bound `polytopicSepScale (α / r) ≤ √(2 * Real.log (r / α))` for `1 ≤ r` and
`α ∈ (0, 1)`, showing $O(\sqrt{\log r})$ growth. -/
theorem polytopicSepScale_div_le_sqrt_two_log {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {r : ℕ} (hr : 1 ≤ r) :
    polytopicSepScale (α / (r : ℝ)) ≤ √(2 * Real.log ((r : ℝ) / α)) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hr_ge : (1 : ℝ) ≤ r := by exact_mod_cast hr
  let x := √(2 * Real.log ((r : ℝ) / α))
  have hcher := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := id) x
    (Real.sqrt_nonneg _) (integrable_exp_mul_gaussianReal x)
  have hmgf : mgf id (gaussianReal 0 1) x = Real.exp (x ^ 2 / 2) := by
    change mgf (fun z : ℝ ↦ z) (gaussianReal 0 1) x = _; rw [mgf_fun_id_gaussianReal]; simp
  have hx2 : -x * x + x ^ 2 / 2 = -Real.log ((r : ℝ) / α) := by
    rw [neg_mul, ← sq, Real.sq_sqrt (mul_nonneg zero_le_two
      (Real.log_pos ((one_lt_div hα.1).mpr (hα.2.trans_le hr_ge))).le)]; ring
  rw [hmgf, ← Real.exp_add, hx2, Real.exp_neg, Real.exp_log (div_pos hr_pos hα.1), inv_div]
    at hcher
  have _ := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  have hcdf_eq : 1 - cdf (gaussianReal 0 1) x ≤ (gaussianReal 0 1).real (Set.Ici x) := by
    rw [← Measure.measureReal_Ioi_eq_one_sub_cdf]
    exact measureReal_mono Set.Ioi_subset_Ici_self (measure_ne_top _ _)
  have hmem : α / (r : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hα.1 hr_pos, (div_le_self hα.1.le hr_ge).trans_lt hα.2⟩
  have hu : 1 - α / (r : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hmem.2, sub_lt_self 1 hmem.1⟩
  have hq := (Measure.quantile_le_iff (gaussianReal 0 1) hu.1 hu.2).mpr
    ((sub_le_sub_left (by simpa only [Set.Ici_def, id_eq] using hcher) 1).trans
      (by linarith only [hcdf_eq]))
  rw [quantile_gaussianReal_zero_one hu] at hq
  rwa [polytopicSepScale_def, show 1 - 2 * (α / (r : ℝ)) = 2 * (1 - α / (r : ℝ)) - 1 by ring]

/-- Lower bound `√(k * (1 - ε)) < chiSqConfidenceRadius k α` derived from lower-tail Gaussian
concentration whenever `Real.exp (-k * ε ^ 2 / 4) < 1 - α`. -/
theorem sqrt_mul_one_sub_lt_chiSqConfidenceRadius {k : ℕ} (hk : 0 < k)
    {ε α : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hexp : Real.exp (-(k : ℝ) * ε ^ 2 / 4) < 1 - α) :
    √((k : ℝ) * (1 - ε)) < chiSqConfidenceRadius k α := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hlaw : HasLaw (fun ξ : EuclideanSpace ℝ (Fin k) ↦
      mahalanobisDist (1 : Matrix (Fin k) (Fin k) ℝ) 0 ξ ^ 2)
      (chiSquaredMeasure (k : ℝ)) (multivariateGaussian 0 1) := by
    simpa only [Fintype.card_fin] using
      hasLaw_mahalanobisDist_sq_self (0 : EuclideanSpace ℝ (Fin k)) Matrix.PosDef.one
  have _ := isProbabilityMeasure_chiSquaredMeasure hk0.le
  have _ := nullSingletonClass_chiSquaredMeasure hk0
  have hcdf_lt : cdf (chiSquaredMeasure (k : ℝ)) ((k : ℝ) * (1 - ε)) < 1 - α := by
    rw [cdf_eq_real, Measure.real_def,
      congrArg ENNReal.toReal (measure_congr (Iio_ae_eq_Iic (a := (k : ℝ) * (1 - ε))).symm),
      ← Measure.real_def, ← Set.Iio_def, ← hlaw.measureReal_eq measurableSet_Iio]
    have hset : {ξ : EuclideanSpace ℝ (Fin k) |
        mahalanobisDist (1 : Matrix (Fin k) (Fin k) ℝ) 0 ξ ^ 2 < (k : ℝ) * (1 - ε)} =
        {ξ | mahalanobisDist (1 : Matrix (Fin k) (Fin k) ℝ) 0 ξ < √((k : ℝ) * (1 - ε))} := by
      ext ξ; simp only [Set.mem_ofPred_eq, Real.lt_sqrt (mahalanobisDist_nonneg _ _ _)]
    change (multivariateGaussian 0 1).real {ξ | mahalanobisDist 1 0 ξ ^ 2 < (k : ℝ) * (1 - ε)} < _
    rw [hset]; exact (gaussian_concentration_lower (r := k) 0 Matrix.PosDef.one hε).trans_lt hexp
  exact Real.sqrt_lt_sqrt (mul_nonneg hk0.le (sub_pos.mpr hε.2).le)
    ((Measure.lt_quantile_iff (chiSquaredMeasure (k : ℝ)) (sub_pos.mpr hα.2)
      (sub_lt_self 1 hα.1)).mpr hcdf_lt)

end ComparisonAndConcentration

/-! ### Section 3.2.4: Approximation via expectations (Lemma 9 & Proposition 10) -/

section ExponentialApproximation

/-- Exponential sum upper-bounding function $\varphi(\eta) = \sum_{i=1}^r \exp(t_i \eta_i)$. -/
def expApproxPhi {r : ℕ} (t : Fin r → ℝ) (η : EuclideanSpace ℝ (Fin r)) : ℝ :=
  ∑ i : Fin r, Real.exp (t i * η i)

/-- Definitional formula for `expApproxPhi`. -/
theorem expApproxPhi_def {r : ℕ} (t : Fin r → ℝ) (η : EuclideanSpace ℝ (Fin r)) :
    expApproxPhi t η = ∑ i : Fin r, Real.exp (t i * η i) := rfl

/-- Evaluation of `expApproxPhi` as a finite sum of exponentials. -/
@[simp, grind =]
theorem expApproxPhi_apply {r : ℕ} (t : Fin r → ℝ) (η : EuclideanSpace ℝ (Fin r)) :
    expApproxPhi t η = ∑ i : Fin r, Real.exp (t i * η i) := rfl

/-- Nonnegativity of `expApproxPhi t η`. -/
theorem expApproxPhi_nonneg {r : ℕ} (t : Fin r → ℝ) (η : EuclideanSpace ℝ (Fin r)) :
    0 ≤ expApproxPhi t η := Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le

/-- Continuity of `η ↦ expApproxPhi t η`. -/
theorem continuous_expApproxPhi {r : ℕ} (t : Fin r → ℝ) : Continuous (expApproxPhi t) := by
  rw [funext (expApproxPhi_def t)]; fun_prop

/-- Measurability of `η ↦ expApproxPhi t η`. -/
@[fun_prop]
theorem measurable_expApproxPhi {r : ℕ} (t : Fin r → ℝ) : Measurable (expApproxPhi t) :=
  (continuous_expApproxPhi t).measurable

/-- For positive weights `t i > 0`, `1 - ∏ i, 1_{(-∞, 0]}(η i) ≤ expApproxPhi t η`. -/
theorem one_sub_prod_indicator_le_expApproxPhi {r : ℕ} {t : Fin r → ℝ} (ht : ∀ i, 0 < t i)
    (η : EuclideanSpace ℝ (Fin r)) :
    1 - (∏ i : Fin r, Set.indicator (Set.Iic (0 : ℝ)) (1 : ℝ → ℝ) (η i)) ≤
      expApproxPhi t η := by
  by_cases h : ∀ i, η i ≤ 0
  · rw [Finset.prod_eq_one fun i _ ↦ by rw [Set.indicator_of_mem (h i)]; rfl, sub_self]
    exact expApproxPhi_nonneg t η
  · push Not at h; obtain ⟨i₀, hi₀⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀)
        (Set.indicator_of_notMem (Set.mem_Iic.not.mpr (not_le.mpr hi₀)) _),
      sub_zero, expApproxPhi_def]
    exact (Real.one_le_exp (mul_pos (ht i₀) hi₀).le).trans
      (Finset.single_le_sum (f := fun i : Fin r ↦ Real.exp (t i * η i))
        (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i₀))

/-- Pointwise domination of `chanceConstraintIndicator α` by `expApproxPhi t · - α`
for `t i > 0`. -/
theorem chanceConstraintIndicator_le_expApproxPhi_sub {r : ℕ} (α : ℝ) {t : Fin r → ℝ}
    (ht : ∀ i, 0 < t i) (η : EuclideanSpace ℝ (Fin r)) :
    chanceConstraintIndicator α η ≤ expApproxPhi t η - α := by
  rw [chanceConstraintIndicator_def]; linarith [one_sub_prod_indicator_le_expApproxPhi ht η]

/-- For integrable `expApproxPhi t (η ω)` and `∀ i, 0 < t i`,
`1 - P.real {ω | ∀ i, η ω i ≤ 0} ≤ ∫ ω, expApproxPhi t (η ω) ∂P`. -/
theorem one_sub_probReal_le_integral_expApproxPhi {r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {t : Fin r → ℝ} (ht : ∀ i, 0 < t i)
    {η : Ω → EuclideanSpace ℝ (Fin r)} (hη : AEMeasurable η P)
    (hint : Integrable (fun ω ↦ expApproxPhi t (η ω)) P) :
    1 - P.real {ω | ∀ i, η ω i ≤ 0} ≤ ∫ ω, expApproxPhi t (η ω) ∂P := by
  have hind := integral_chanceConstraintIndicator_eq (P := P) 0 hη
  rw [sub_zero] at hind; rw [← hind]
  exact integral_mono (integrable_chanceConstraintIndicator 0 hη) hint fun ω ↦ by
    simpa only [sub_zero] using chanceConstraintIndicator_le_expApproxPhi_sub 0 ht (η ω)

/-- Unconditional extended-real expectation bound without assuming integrability: for
`∀ i, 0 < t i` and `AEMeasurable η P`,
`((1 - P.real {ω | ∀ i, η ω i ≤ 0} : ℝ) : EReal) ≤
erealExpectationPos P (fun ω ↦ expApproxPhi t (η ω))`. -/
theorem one_sub_probReal_le_erealExpectationPos_expApproxPhi {r : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {t : Fin r → ℝ}
    (ht : ∀ i, 0 < t i) {η : Ω → EuclideanSpace ℝ (Fin r)} (hη : AEMeasurable η P) :
    ((1 - P.real {ω | ∀ i, η ω i ≤ 0} : ℝ) : EReal) ≤
      erealExpectationPos P (fun ω ↦ expApproxPhi t (η ω)) := by
  rw [erealExpectationPos_def, show (fun ω ↦ max (-(expApproxPhi t (η ω))) 0) = fun _ ↦ 0 from
      funext fun ω ↦ max_eq_right (neg_nonpos.mpr (expApproxPhi_nonneg t (η ω))),
    integral_zero, EReal.coe_zero, sub_zero]
  simp_rw [max_eq_left (expApproxPhi_nonneg t _)]
  have hind := integral_chanceConstraintIndicator_eq (P := P) 0 hη; rw [sub_zero] at hind
  have hlint : ENNReal.ofReal (1 - P.real {ω | ∀ i, η ω i ≤ 0}) ≤
      ∫⁻ ω, ENNReal.ofReal (expApproxPhi t (η ω)) ∂P := by
    rw [← hind, ofReal_integral_eq_lintegral_ofReal (integrable_chanceConstraintIndicator 0 hη)
        (ae_of_all P fun ω ↦ by
          dsimp only; rw [chanceConstraintIndicator_eq_ite, sub_zero]; split_ifs <;> norm_num)]
    exact lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal
      (by simpa only [sub_zero] using chanceConstraintIndicator_le_expApproxPhi_sub 0 ht (η ω))
  have he := EReal.coe_ennreal_le_coe_ennreal_iff.mpr hlint
  rwa [EReal.coe_ennreal_ofReal, max_eq_left (sub_nonneg.mpr measureReal_le_one)] at he

section GaussExp

variable {N m n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
  (x₀ : EuclideanSpace ℝ (Fin n)) (Tx : Matrix (Fin r) (Fin (N + 1) × Fin n) ℝ)
  (Tu : Matrix (Fin r) (Fin N × Fin m) ℝ) (y : EuclideanSpace ℝ (Fin r))
  (SigmaBar : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)

private lemma exp_polytopic_coord_eq (t : Fin r → ℝ)
    (θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m))
    (i : Fin r) (w : EuclideanSpace ℝ (Fin N × Fin n)) :
    Real.exp (t i * polytopicConstraint Tx Tu y (closedLoopJoint A B x₀ θ w) i) =
      Real.exp (t i * polytopicOffset A B x₀ Tx Tu y θ.2 i) *
        Real.exp (t i * ⟪polytopicNoiseRow A B Tx Tu θ.1 i, w⟫) := by
  rw [polytopicConstraint_closedLoopJoint, PiLp.add_apply,
    ← inner_polytopicNoiseRow A B Tx Tu θ.1 i w, mul_add, Real.exp_add]

private lemma integrable_exp_polytopic_coord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {wBar : Ω → EuclideanSpace ℝ (Fin N × Fin n)}
    (hw : HasLaw wBar (multivariateGaussian 0 SigmaBar) P) (t : Fin r → ℝ)
    (θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m))
    (i : Fin r) :
    Integrable (fun ω ↦
      Real.exp (t i * polytopicConstraint Tx Tu y (closedLoopJoint A B x₀ θ (wBar ω)) i)) P := by
  have hmem : t i ∈ integrableExpSet (fun x ↦ ⟪polytopicNoiseRow A B Tx Tu θ.1 i, x⟫)
      (multivariateGaussian 0 SigmaBar) := by
    rw [integrableExpSet_inner_multivariateGaussian]; trivial
  simp_rw [exp_polytopic_coord_eq A B x₀ Tx Tu y t θ i]; exact (hw.integrable_comp hmem).const_mul _

/-- Integrability of `ω ↦ expApproxPhi t (η_θ(wBar ω))` under a Gaussian disturbance `wBar`. -/
theorem integrable_expApproxPhi_polytopic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {wBar : Ω → EuclideanSpace ℝ (Fin N × Fin n)}
    (hw : HasLaw wBar (multivariateGaussian 0 SigmaBar) P) (t : Fin r → ℝ)
    (θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m)) :
    Integrable (fun ω ↦
      expApproxPhi t (polytopicConstraint Tx Tu y (closedLoopJoint A B x₀ θ (wBar ω)))) P := by
  simp_rw [expApproxPhi_apply]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_exp_polytopic_coord A B x₀ Tx Tu y SigmaBar hw t θ i

/-- Closed-form Gaussian expectation: for `SigmaBar.PosSemidef` and `wBar ~ N(0, SigmaBar)`,
`∫ ω, expApproxPhi t (η_θ(wBar ω)) ∂P =
∑ i, exp (t i * h_{i,θ} + (t i ^ 2 / 2) * ‖Σ^{1/2} P_{i,θ}‖^2)`. -/
theorem integral_expApproxPhi_polytopic_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hSigma : SigmaBar.PosSemidef) {wBar : Ω → EuclideanSpace ℝ (Fin N × Fin n)}
    (hw : HasLaw wBar (multivariateGaussian 0 SigmaBar) P) (t : Fin r → ℝ)
    (θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m)) :
    ∫ ω, expApproxPhi t (polytopicConstraint Tx Tu y (closedLoopJoint A B x₀ θ (wBar ω))) ∂P =
      ∑ i : Fin r, Real.exp (t i * polytopicOffset A B x₀ Tx Tu y θ.2 i + (t i ^ 2 / 2) *
        ‖(CFC.sqrt SigmaBar).toEuclideanLin (polytopicNoiseRow A B Tx Tu θ.1 i)‖ ^ 2) := by
  simp_rw [expApproxPhi_apply]
  refine (integral_finsetSum Finset.univ fun i _ ↦
    integrable_exp_polytopic_coord A B x₀ Tx Tu y SigmaBar hw t θ i).trans
    (Finset.sum_congr rfl fun i _ ↦ ?_)
  let pᵢ := polytopicNoiseRow A B Tx Tu θ.1 i
  have hmgf_eq : ∫ ω, Real.exp (t i * ⟪pᵢ, wBar ω⟫) ∂P =
      mgf (fun x ↦ ⟪pᵢ, x⟫) (multivariateGaussian 0 SigmaBar) (t i) := by
    rw [mgf, ← hw.map_eq]
    exact (integral_map hw.aemeasurable (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.inner continuous_id))).aestronglyMeasurable).symm
  simp_rw [exp_polytopic_coord_eq A B x₀ Tx Tu y t θ i, integral_const_mul]
  rw [hmgf_eq, mgf_inner_multivariateGaussian 0 pᵢ hSigma (t i), inner_zero_right, mul_zero,
    zero_add, ← Real.exp_add, ← norm_cfcSqrt_sq_eq_inner hSigma pᵢ]

/-- Feasible set for the exponential-expectation approximation of polytopic chance constraints. -/
def polytopicExpApproxFeasibleSet (t : Fin r → ℝ) (α : ℝ) :
    Set (Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m)) :=
  {θ ∈ causalPolicySubspace N m n |
    ∑ i : Fin r, Real.exp (t i * polytopicOffset A B x₀ Tx Tu y θ.2 i +
      (t i ^ 2 / 2) *
        ‖(CFC.sqrt SigmaBar).toEuclideanLin (polytopicNoiseRow A B Tx Tu θ.1 i)‖ ^ 2) ≤ α}

/-- Definitional formula for `polytopicExpApproxFeasibleSet`. -/
theorem polytopicExpApproxFeasibleSet_def (t : Fin r → ℝ) (α : ℝ) :
    polytopicExpApproxFeasibleSet A B x₀ Tx Tu y SigmaBar t α =
      {θ ∈ causalPolicySubspace N m n |
        ∑ i : Fin r, Real.exp (t i * polytopicOffset A B x₀ Tx Tu y θ.2 i +
          (t i ^ 2 / 2) *
            ‖(CFC.sqrt SigmaBar).toEuclideanLin (polytopicNoiseRow A B Tx Tu θ.1 i)‖ ^ 2) ≤ α} :=
  rfl

/-- Membership characterization of `polytopicExpApproxFeasibleSet`. -/
@[simp, grind =]
theorem mem_polytopicExpApproxFeasibleSet (t : Fin r → ℝ) (α : ℝ)
    (θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m)) :
    θ ∈ polytopicExpApproxFeasibleSet A B x₀ Tx Tu y SigmaBar t α ↔
      θ ∈ causalPolicySubspace N m n ∧
        ∑ i : Fin r, Real.exp (t i * polytopicOffset A B x₀ Tx Tu y θ.2 i +
          (t i ^ 2 / 2) *
            ‖(CFC.sqrt SigmaBar).toEuclideanLin (polytopicNoiseRow A B Tx Tu θ.1 i)‖ ^ 2) ≤ α :=
  Iff.rfl

/-- **Log-sum-exp convexity**: for convex functions `g i` on a convex set `s`,
`x ↦ Real.log (∑ i : Fin r, Real.exp (g i x))` is convex on `s`. -/
theorem convexOn_log_sum_exp {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Set E}
    (hs : Convex ℝ s) {r : ℕ} {g : Fin r → E → ℝ} (hg : ∀ i, ConvexOn ℝ s (g i)) :
    ConvexOn ℝ s (fun x ↦ Real.log (∑ i : Fin r, Real.exp (g i x))) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simpa only [Finset.univ_eq_empty, Finset.sum_empty, Real.log_zero] using convexOn_const 0 hs
  · refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
    rcases ha.eq_or_lt with rfl | ha_pos
    · obtain rfl : b = 1 := by linarith
      simp
    rcases hb.eq_or_lt with rfl | hb_pos
    · obtain rfl : a = 1 := by linarith
      simp
    have hconj : Real.HolderConjugate (1 / a) (1 / b) :=
      Real.holderConjugate_iff.mpr ⟨one_lt_one_div ha_pos (by linarith), by simp [hab]⟩
    have hS (z : E) : 0 < ∑ i : Fin r, Real.exp (g i z) :=
      Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨⟨0, hr⟩, Finset.mem_univ _⟩
    have hpt (i : Fin r) :
        Real.exp (g i (a • x + b • y)) ≤ Real.exp (g i x) ^ a * Real.exp (g i y) ^ b :=
      (Real.exp_le_exp.mpr (by simpa only [smul_eq_mul] using (hg i).2 hx hy ha hb hab)).trans_eq
        (by rw [Real.exp_add, ← Real.exp_mul, ← Real.exp_mul, mul_comm (g i x), mul_comm (g i y)])
    have hhol := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ)
      (f := fun i : Fin r ↦ Real.exp (g i x) ^ a) (g := fun i : Fin r ↦ Real.exp (g i y) ^ b)
      hconj (fun _ _ ↦ (Real.rpow_pos_of_pos (Real.exp_pos _) _).le)
      (fun _ _ ↦ (Real.rpow_pos_of_pos (Real.exp_pos _) _).le)
    simp_rw [← Real.rpow_mul (Real.exp_pos _).le, mul_one_div_cancel ha_pos.ne',
      mul_one_div_cancel hb_pos.ne', Real.rpow_one, one_div_one_div] at hhol
    have hlog := Real.log_le_log (hS _) ((Finset.sum_le_sum fun i _ ↦ hpt i).trans hhol)
    rw [Real.log_mul (Real.rpow_pos_of_pos (hS x) _).ne' (Real.rpow_pos_of_pos (hS y) _).ne',
      Real.log_rpow (hS x), Real.log_rpow (hS y)] at hlog
    simpa only [smul_eq_mul] using hlog

/-- Convexity of `θ ↦ Real.log (∑ i, exp (t i * h_{i,θ} + (t i^2 / 2) * ‖Σ^{1/2} P_{i,θ}‖^2))`
on `Set.univ`. -/
theorem convexOn_univ_log_polytopicExpApprox (t : Fin r → ℝ) :
    ConvexOn ℝ Set.univ
      (fun θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m) ↦
        Real.log (∑ i : Fin r, Real.exp (t i * polytopicOffset A B x₀ Tx Tu y θ.2 i +
          (t i ^ 2 / 2) *
            ‖(CFC.sqrt SigmaBar).toEuclideanLin (polytopicNoiseRow A B Tx Tu θ.1 i)‖ ^ 2))) := by
  refine convexOn_log_sum_exp convex_univ fun i ↦ ⟨convex_univ, fun θ₁ _ θ₂ _ a b ha hb hab ↦ ?_⟩
  let off (d : EuclideanSpace ℝ (Fin N × Fin m)) := polytopicOffset A B x₀ Tx Tu y d i
  have hoff : off (a • θ₁.2 + b • θ₂.2) = a * off θ₁.2 + b * off θ₂.2 := by
    simp only [off, polytopicOffset_def]
    let c := (Tx.toEuclideanLin ((stackStateInitMat A N).toEuclideanLin x₀) - y) i
    let K := (Tx * stackControlMat A B N + Tu).toEuclideanLin
    change c + K (a • θ₁.2 + b • θ₂.2) i = a * (c + K θ₁.2 i) + b * (c + K θ₂.2 i)
    rw [map_add, map_smul, map_smul, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
      smul_eq_mul, smul_eq_mul]
    linear_combination -c * hab
  let row (G : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ) :=
    (CFC.sqrt SigmaBar).toEuclideanLin (polytopicNoiseRow A B Tx Tu G i)
  have hp : polytopicNoiseRow A B Tx Tu (a • θ₁.1 + b • θ₂.1) i =
      a • polytopicNoiseRow A B Tx Tu θ₁.1 i + b • polytopicNoiseRow A B Tx Tu θ₂.1 i := by
    ext j; let C := (Tx * stackNoiseMat A N) i j; let K := Tx * stackControlMat A B N + Tu
    simp only [polytopicNoiseRow_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      polytopicNoiseMat_def, Matrix.mul_add, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply]
    change C + (a * (K * θ₁.1) i j + b * (K * θ₂.1) i j) =
      a * (C + (K * θ₁.1) i j) + b * (C + (K * θ₂.1) i j)
    linear_combination -C * hab
  have hnorm : ‖row (a • θ₁.1 + b • θ₂.1)‖ ≤ a * ‖row θ₁.1‖ + b * ‖row θ₂.1‖ := by
    rw [show row (a • θ₁.1 + b • θ₂.1) = a • row θ₁.1 + b • row θ₂.1 by simp [row, hp]]
    exact (norm_add_le _ _).trans (by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb, le_rfl])
  have hsq : ‖row (a • θ₁.1 + b • θ₂.1)‖ ^ 2 ≤ a * ‖row θ₁.1‖ ^ 2 + b * ‖row θ₂.1‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
      ((convexOn_pow 2 : ConvexOn ℝ (Set.Ici 0) (fun z : ℝ ↦ z ^ 2)).2
        (Set.mem_Ici.mpr (norm_nonneg _)) (Set.mem_Ici.mpr (norm_nonneg _)) ha hb hab)
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  change t i * off (a • θ₁.2 + b • θ₂.2) + (t i ^ 2 / 2) * ‖row (a • θ₁.1 + b • θ₂.1)‖ ^ 2 ≤
    a * (t i * off θ₁.2 + (t i ^ 2 / 2) * ‖row θ₁.1‖ ^ 2) +
    b * (t i * off θ₂.2 + (t i ^ 2 / 2) * ‖row θ₂.1‖ ^ 2)
  rw [hoff]; linarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ t i ^ 2 / 2)]

/-- Convexity of `polytopicExpApproxFeasibleSet A B x₀ Tx Tu y SigmaBar t α` for all `t` and `α`. -/
theorem convex_polytopicExpApproxFeasibleSet (t : Fin r → ℝ) (α : ℝ) :
    Convex ℝ (polytopicExpApproxFeasibleSet A B x₀ Tx Tu y SigmaBar t α) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · by_cases hα0 : 0 ≤ α
    · exact (show polytopicExpApproxFeasibleSet A B x₀ Tx Tu y SigmaBar t α =
        (causalPolicySubspace N m n : Set _) by ext θ; simp [hα0]) ▸
        convex_causalPolicySubspace N m n
    · exact (show polytopicExpApproxFeasibleSet A B x₀ Tx Tu y SigmaBar t α = ∅ by
        ext θ; simp [hα0]) ▸ convex_empty
  · by_cases hα : 0 < α
    · have hset : polytopicExpApproxFeasibleSet A B x₀ Tx Tu y SigmaBar t α =
          (causalPolicySubspace N m n : Set _) ∩
            {θ | Real.log (∑ i : Fin r, Real.exp (t i * polytopicOffset A B x₀ Tx Tu y θ.2 i +
              (t i ^ 2 / 2) *
                ‖(CFC.sqrt SigmaBar).toEuclideanLin (polytopicNoiseRow A B Tx Tu θ.1 i)‖ ^ 2)) ≤
              Real.log α} := by
        ext θ; simp only [mem_polytopicExpApproxFeasibleSet, Set.mem_inter_iff, SetLike.mem_coe,
          Set.mem_ofPred_eq]
        exact and_congr_right fun _ ↦ (Real.log_le_log_iff
          (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨⟨0, hr⟩, Finset.mem_univ _⟩) hα).symm
      rw [hset]; refine (convex_causalPolicySubspace N m n).inter ?_
      simpa only [Set.mem_univ, true_and] using
        (convexOn_univ_log_polytopicExpApprox A B x₀ Tx Tu y SigmaBar t).convex_le (Real.log α)
    · exact (show polytopicExpApproxFeasibleSet A B x₀ Tx Tu y SigmaBar t α = ∅ by
        ext θ; simp only [mem_polytopicExpApproxFeasibleSet, Set.mem_empty_iff_false, iff_false,
          not_and, not_le]
        exact fun _ ↦ lt_of_le_of_lt (not_lt.mp hα)
          (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨⟨0, hr⟩, Finset.mem_univ _⟩)) ▸ convex_empty

/-- If `SigmaBar.PosSemidef`, `wBar ~ N(0, SigmaBar)`, `∀ i, 0 < t i`, and
`θ ∈ polytopicExpApproxFeasibleSet A B x₀ Tx Tu y SigmaBar t α`, then `θ` satisfies the joint
chance constraint. -/
theorem chanceConstraint_polytopic_of_expApprox {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hSigma : SigmaBar.PosSemidef) {wBar : Ω → EuclideanSpace ℝ (Fin N × Fin n)}
    (hw : HasLaw wBar (multivariateGaussian 0 SigmaBar) P) {t : Fin r → ℝ}
    (ht : ∀ i, 0 < t i) {α : ℝ}
    {θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m)}
    (hθ : θ ∈ polytopicExpApproxFeasibleSet A B x₀ Tx Tu y SigmaBar t α) :
    1 - α ≤
      P.real {ω | ∀ i, polytopicConstraint Tx Tu y (closedLoopJoint A B x₀ θ (wBar ω)) i ≤ 0} := by
  have _ : IsProbabilityMeasure P := hw.isProbabilityMeasure
  have hbound := one_sub_probReal_le_integral_expApproxPhi ht
    ((measurable_polytopicConstraint Tx Tu y |>.comp
      (measurable_closedLoopJoint_noise A B x₀ θ)).comp_aemeasurable hw.aemeasurable)
    (integrable_expApproxPhi_polytopic A B x₀ Tx Tu y SigmaBar hw t θ)
  dsimp only [Function.comp_def] at hbound
  rw [integral_expApproxPhi_polytopic_eq A B x₀ Tx Tu y SigmaBar hSigma hw t θ] at hbound
  linarith [hθ.2]

/-- When `V` is convex on the joint trajectory space and integrable along closed-loop
trajectories on `causalPolicySubspace N m n`, the expected cost is convex on
`polytopicExpApproxFeasibleSet A B x₀ Tx Tu y SigmaBar t α`. -/
theorem convexOn_expectedCost_polytopicExpApproxFeasibleSet {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (t : Fin r → ℝ) (α : ℝ)
    (wBar : Ω → EuclideanSpace ℝ (Fin N × Fin n))
    {V : EuclideanSpace ℝ ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m)) → ℝ}
    (hV_conv : ConvexOn ℝ Set.univ V)
    (hV_int : ∀ θ ∈ causalPolicySubspace N m n,
      Integrable (fun ω ↦ V (closedLoopJoint A B x₀ θ (wBar ω))) P) :
    ConvexOn ℝ (polytopicExpApproxFeasibleSet A B x₀ Tx Tu y SigmaBar t α)
      (fun θ ↦ ∫ ω, V (closedLoopJoint A B x₀ θ (wBar ω)) ∂P) :=
  (convexOn_expectedCost_of_convex P A B x₀ wBar hV_conv hV_int).subset
    (fun _ hθ ↦ hθ.1) (convex_polytopicExpApproxFeasibleSet A B x₀ Tx Tu y SigmaBar t α)

end GaussExp

/-- Monotonicity of relaxed feasible sets under pointwise domination `φ'' ≤ φ'`. -/
theorem relaxedConstraintFeasibleSet_mono {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {r : ℕ} (Θ : Set E) (γ : Ω → E → EuclideanSpace ℝ (Fin r))
    {φ' φ'' : EuclideanSpace ℝ (Fin r) → ℝ} (hle : ∀ η, φ'' η ≤ φ' η)
    (hInt' : ∀ θ ∈ Θ, Integrable (fun ω ↦ φ' (γ ω θ)) P)
    (hInt'' : ∀ θ ∈ Θ, Integrable (fun ω ↦ φ'' (γ ω θ)) P) :
    {θ ∈ Θ | ∫ ω, φ' (γ ω θ) ∂P ≤ 0} ⊆ {θ ∈ Θ | ∫ ω, φ'' (γ ω θ) ∂P ≤ 0} := fun θ ⟨hθ, hle'⟩ ↦
  ⟨hθ, (integral_mono (hInt'' θ hθ) (hInt' θ hθ) fun ω ↦ hle (γ ω θ)).trans hle'⟩

/-- Subset inclusion between the exponential approximation feasible set for `expApproxPhi t · - α`
and the joint chance-constraint feasible set when `∀ i, 0 < t i`. -/
theorem expApproxPhi_feasibleSet_subset_chanceConstraint {N m n r : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (Tx : Matrix (Fin r) (Fin (N + 1) × Fin n) ℝ) (Tu : Matrix (Fin r) (Fin N × Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin r)) (SigmaBar : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    {wBar : Ω → EuclideanSpace ℝ (Fin N × Fin n)}
    (hw : HasLaw wBar (multivariateGaussian 0 SigmaBar) P) {t : Fin r → ℝ}
    (ht : ∀ i, 0 < t i) (α : ℝ) :
    {θ ∈ causalPolicySubspace N m n |
      ∫ ω, (expApproxPhi t (polytopicConstraint Tx Tu y (closedLoopJoint A B x₀ θ (wBar ω))) -
        α) ∂P ≤ 0} ⊆
      {θ ∈ causalPolicySubspace N m n |
        ∫ ω, chanceConstraintIndicator α
          (polytopicConstraint Tx Tu y (closedLoopJoint A B x₀ θ (wBar ω))) ∂P ≤ 0} := by
  have _ : IsProbabilityMeasure P := hw.isProbabilityMeasure
  refine relaxedConstraintFeasibleSet_mono P (causalPolicySubspace N m n)
    (fun ω θ ↦ polytopicConstraint Tx Tu y (closedLoopJoint A B x₀ θ (wBar ω)))
    (chanceConstraintIndicator_le_expApproxPhi_sub α ht)
    (fun θ _ ↦ (integrable_expApproxPhi_polytopic A B x₀ Tx Tu y SigmaBar hw t θ).sub
      (integrable_const α))
    (fun θ _ ↦ integrable_chanceConstraintIndicator α
      ((measurable_polytopicConstraint Tx Tu y |>.comp
        (measurable_closedLoopJoint_noise A B x₀ θ)).comp_aemeasurable hw.aemeasurable))

end ExponentialApproximation

/-! ### Section 3.3: Ellipsoidal constraint functions and LMI approximation (Proposition 11) -/

section EllipsoidalConstraints

/-- Ellipsoidal constraint function $\eta(z) = (z - \delta)^\top \Xi (z - \delta) - 1$. -/
def ellipsoidalConstraint {ι : Type*} [Fintype ι] [DecidableEq ι] (Ξ : Matrix ι ι ℝ)
    (δ z : EuclideanSpace ℝ ι) : ℝ :=
  ⟪z - δ, Ξ.toEuclideanLin (z - δ)⟫ - 1

/-- Definitional formula for `ellipsoidalConstraint`. -/
theorem ellipsoidalConstraint_def {ι : Type*} [Fintype ι] [DecidableEq ι] (Ξ : Matrix ι ι ℝ)
    (δ z : EuclideanSpace ℝ ι) :
    ellipsoidalConstraint Ξ δ z = ⟪z - δ, Ξ.toEuclideanLin (z - δ)⟫ - 1 := rfl

/-- Continuity of `z ↦ ellipsoidalConstraint Ξ δ z`. -/
theorem continuous_ellipsoidalConstraint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ξ : Matrix ι ι ℝ) (δ : EuclideanSpace ℝ ι) :
    Continuous (ellipsoidalConstraint Ξ δ) := by
  rw [funext (ellipsoidalConstraint_def Ξ δ)]
  exact ((continuous_id.sub continuous_const).inner
    (Ξ.toEuclideanLin.continuous_of_finiteDimensional.comp
      (continuous_id.sub continuous_const))).sub continuous_const

/-- Measurability of `z ↦ ellipsoidalConstraint Ξ δ z`. -/
@[fun_prop]
theorem measurable_ellipsoidalConstraint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ξ : Matrix ι ι ℝ) (δ : EuclideanSpace ℝ ι) :
    Measurable (ellipsoidalConstraint Ξ δ) :=
  (continuous_ellipsoidalConstraint Ξ δ).measurable

section EllipLMI

variable {N m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
  (x₀ : EuclideanSpace ℝ (Fin n))
  (Ξ : Matrix ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m))
    ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m)) ℝ)
  (δ : EuclideanSpace ℝ ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m)))
  (SigmaBar : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)

/-- Closed-loop offset vector $h'_\theta = [\bar{A} x_0 + \bar{B}\bar{d}; \bar{d}] - \delta$. -/
def ellipOffset (dBar : EuclideanSpace ℝ (Fin N × Fin m)) :
    EuclideanSpace ℝ ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m)) :=
  stackJoint ((stackStateInitMat A N).toEuclideanLin x₀ +
    (stackControlMat A B N).toEuclideanLin dBar) dBar - δ

/-- Definitional formula for `ellipOffset`. -/
theorem ellipOffset_def (dBar : EuclideanSpace ℝ (Fin N × Fin m)) :
    ellipOffset A B x₀ δ dBar = stackJoint ((stackStateInitMat A N).toEuclideanLin x₀ +
      (stackControlMat A B N).toEuclideanLin dBar) dBar - δ := rfl

/-- Closed-loop noise matrix $P'_\theta = [\bar{B}\bar{G} + \bar{D}; \bar{G}]$. -/
def ellipNoiseMat (G : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ) :
    Matrix ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m)) (Fin N × Fin n) ℝ :=
  Matrix.fromRows (stackControlMat A B N * G + stackNoiseMat A N) G

/-- Definitional formula for `ellipNoiseMat`. -/
theorem ellipNoiseMat_def (G : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ) :
    ellipNoiseMat A B G = Matrix.fromRows (stackControlMat A B N * G + stackNoiseMat A N) G := rfl

/-- Normalized noise matrix $S_\theta = \beta\,\Xi^{1/2} P'_\theta \bar{\Sigma}^{1/2}$. -/
def ellipNormalizedNoise (β : ℝ) (G : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ) :
    Matrix ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m)) (Fin N × Fin n) ℝ :=
  β • (CFC.sqrt Ξ * ellipNoiseMat A B G * CFC.sqrt SigmaBar)

/-- Definitional formula for `ellipNormalizedNoise`. -/
theorem ellipNormalizedNoise_def (β : ℝ) (G : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ) :
    ellipNormalizedNoise A B Ξ SigmaBar β G =
      β • (CFC.sqrt Ξ * ellipNoiseMat A B G * CFC.sqrt SigmaBar) := rfl

/-- Normalized offset vector $\xi_\theta = \Xi^{1/2} h'_\theta$. -/
def ellipNormalizedOffset (dBar : EuclideanSpace ℝ (Fin N × Fin m)) :
    EuclideanSpace ℝ ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m)) :=
  (CFC.sqrt Ξ).toEuclideanLin (ellipOffset A B x₀ δ dBar)

/-- Definitional formula for `ellipNormalizedOffset`. -/
theorem ellipNormalizedOffset_def (dBar : EuclideanSpace ℝ (Fin N × Fin m)) :
    ellipNormalizedOffset A B x₀ Ξ δ dBar =
      (CFC.sqrt Ξ).toEuclideanLin (ellipOffset A B x₀ δ dBar) := rfl

/-- Symmetric 3-block LMI matrix
`[[ -λ + 1, 0, ξ_θᵀ ], [ 0, λ I, S_θᵀ ], [ ξ_θ, S_θ, I ]]`. -/
def ellipConstraintLMI (β : ℝ)
    (θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m))
    (lam : ℝ) :
    Matrix ((Unit ⊕ (Fin N × Fin n)) ⊕ ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m)))
      ((Unit ⊕ (Fin N × Fin n)) ⊕ ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m))) ℝ :=
  Matrix.fromBlocks (Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) ↦ -lam + 1) 0 0 (lam • 1))
    (Matrix.fromRows (Matrix.replicateRow Unit (ellipNormalizedOffset A B x₀ Ξ δ θ.2).ofLp)
      (ellipNormalizedNoise A B Ξ SigmaBar β θ.1)ᵀ)
    (Matrix.fromCols (Matrix.replicateCol Unit (ellipNormalizedOffset A B x₀ Ξ δ θ.2).ofLp)
      (ellipNormalizedNoise A B Ξ SigmaBar β θ.1)) 1

/-- Definitional formula for `ellipConstraintLMI`. -/
theorem ellipConstraintLMI_def (β : ℝ)
    (θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m))
    (lam : ℝ) :
    ellipConstraintLMI A B x₀ Ξ δ SigmaBar β θ lam = Matrix.fromBlocks
      (Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) ↦ -lam + 1) 0 0 (lam • 1))
      (Matrix.fromRows (Matrix.replicateRow Unit (ellipNormalizedOffset A B x₀ Ξ δ θ.2).ofLp)
        (ellipNormalizedNoise A B Ξ SigmaBar β θ.1)ᵀ)
      (Matrix.fromCols (Matrix.replicateCol Unit (ellipNormalizedOffset A B x₀ Ξ δ θ.2).ofLp)
        (ellipNormalizedNoise A B Ξ SigmaBar β θ.1)) 1 := rfl

private lemma fromRows_toEuclideanLin {ι₁ ι₂ κ : Type*} [Finite ι₁] [Finite ι₂]
    [Fintype κ] [DecidableEq κ] (M₁ : Matrix ι₁ κ ℝ) (M₂ : Matrix ι₂ κ ℝ)
    (w : EuclideanSpace ℝ κ) :
    (Matrix.fromRows M₁ M₂).toEuclideanLin w =
      WithLp.toLp 2 (Sum.elim (M₁.toEuclideanLin w).ofLp (M₂.toEuclideanLin w).ofLp) := by
  have := Fintype.ofFinite ι₁; have := Fintype.ofFinite ι₂; ext (p | q) <;> simp

/-- Affine decomposition $y_\theta = [\bar{x}_\theta; \bar{u}_\theta] - \delta = h'_\theta +
P'_\theta \bar{w}$. -/
theorem closedLoopJoint_sub_eq
    (θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m))
    (wBar : EuclideanSpace ℝ (Fin N × Fin n)) :
    closedLoopJoint A B x₀ θ wBar - δ =
      ellipOffset A B x₀ δ θ.2 + (ellipNoiseMat A B θ.1).toEuclideanLin wBar := by
  rw [ellipOffset_def, ellipNoiseMat_def, fromRows_toEuclideanLin]; ext (p | q)
  · simp only [PiLp.sub_apply, PiLp.add_apply, closedLoopJoint_inl, closedLoopState_def,
      closedLoopControl_def, map_add, LinearMap.add_apply, toEuclideanLin_mul_apply,
      stackJoint_inl, Sum.elim_inl]; ring
  · simp only [PiLp.sub_apply, PiLp.add_apply, closedLoopJoint_inr, closedLoopControl_def,
      stackJoint_inr, Sum.elim_inr]; ring

/-- Closed-loop expansion of `ellipsoidalConstraint Ξ δ (closedLoopJoint A B x₀ θ wBar)`. -/
theorem ellipsoidalConstraint_closedLoopJoint
    (θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m))
    (wBar : EuclideanSpace ℝ (Fin N × Fin n)) :
    ellipsoidalConstraint Ξ δ (closedLoopJoint A B x₀ θ wBar) =
      ⟪ellipOffset A B x₀ δ θ.2 + (ellipNoiseMat A B θ.1).toEuclideanLin wBar,
        Ξ.toEuclideanLin (ellipOffset A B x₀ δ θ.2 +
          (ellipNoiseMat A B θ.1).toEuclideanLin wBar)⟫ - 1 := by
  rw [ellipsoidalConstraint_def, closedLoopJoint_sub_eq]

/-- Square-root norm form of `ellipsoidalConstraint_closedLoopJoint` when `Ξ.PosSemidef`. -/
theorem ellipsoidalConstraint_closedLoopJoint_of_posSemidef (hΞ : Ξ.PosSemidef)
    (θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m))
    (wBar : EuclideanSpace ℝ (Fin N × Fin n)) :
    ellipsoidalConstraint Ξ δ (closedLoopJoint A B x₀ θ wBar) =
      ‖ellipNormalizedOffset A B x₀ Ξ δ θ.2 +
        (CFC.sqrt Ξ * ellipNoiseMat A B θ.1).toEuclideanLin wBar‖ ^ 2 - 1 := by
  rw [ellipsoidalConstraint_closedLoopJoint, ← norm_cfcSqrt_sq_eq_inner hΞ, map_add,
    ← toEuclideanLin_mul_apply, ellipNormalizedOffset_def]

/-- Schur-complement equivalence: `0 ≤ ellipConstraintLMI ... θ lam` iff the reduced 2x2 Schur
complement matrix is positive semidefinite. -/
theorem ellipConstraintLMI_nonneg_iff_schur (β : ℝ)
    (θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m))
    (lam : ℝ) :
    0 ≤ ellipConstraintLMI A B x₀ Ξ δ SigmaBar β θ lam ↔
      0 ≤ Matrix.fromBlocks
        (Matrix.of fun (_ _ : Unit) ↦ -lam + 1 -
          ⟪ellipNormalizedOffset A B x₀ Ξ δ θ.2, ellipNormalizedOffset A B x₀ Ξ δ θ.2⟫)
        (-(Matrix.replicateRow Unit (ellipNormalizedOffset A B x₀ Ξ δ θ.2).ofLp *
          ellipNormalizedNoise A B Ξ SigmaBar β θ.1))
        (-((ellipNormalizedNoise A B Ξ SigmaBar β θ.1)ᵀ *
          Matrix.replicateCol Unit (ellipNormalizedOffset A B x₀ Ξ δ θ.2).ofLp))
        (lam • 1 - (ellipNormalizedNoise A B Ξ SigmaBar β θ.1)ᵀ *
          ellipNormalizedNoise A B Ξ SigmaBar β θ.1) := by
  let ξ := ellipNormalizedOffset A B x₀ Ξ δ θ.2; let S := ellipNormalizedNoise A B Ξ SigmaBar β θ.1
  let A₁₁ : Matrix (Unit ⊕ (Fin N × Fin n)) (Unit ⊕ (Fin N × Fin n)) ℝ :=
    Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) ↦ -lam + 1) 0 0 (lam • 1)
  let B₁₂ := Matrix.fromRows (Matrix.replicateRow Unit ξ.ofLp) Sᵀ
  have hLMI :
      ellipConstraintLMI A B x₀ Ξ δ SigmaBar β θ lam = Matrix.fromBlocks A₁₁ B₁₂ B₁₂ᵀ 1 := by
    rw [ellipConstraintLMI_def, Matrix.transpose_fromRows, Matrix.transpose_replicateRow,
      Matrix.transpose_transpose]
  rw [hLMI, ← neg_nonpos (a := Matrix.fromBlocks A₁₁ B₁₂ B₁₂ᵀ 1), Matrix.fromBlocks_neg,
    ← Matrix.transpose_neg, Matrix.fromBlocks_le_zero_iff_of_posDef₂₂ (-A₁₁) (-B₁₂)
    Matrix.PosDef.one]
  have hneg2 : -A₁₁ + (-B₁₂) * (1 : Matrix _ _ ℝ)⁻¹ * (-B₁₂)ᵀ ≤ 0 ↔ 0 ≤ A₁₁ - B₁₂ * B₁₂ᵀ := by
    rw [inv_one, Matrix.mul_one, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      show -A₁₁ + B₁₂ * B₁₂ᵀ = -(A₁₁ - B₁₂ * B₁₂ᵀ) by abel, neg_nonpos]
  have hrep : Matrix.replicateRow Unit ξ.ofLp * Matrix.replicateCol Unit ξ.ofLp =
      Matrix.of fun (_ _ : Unit) ↦ ⟪ξ, ξ⟫ := by
    ext ⟨⟩ ⟨⟩; rw [Matrix.replicateRow_mul_replicateCol_apply, Matrix.of_apply,
      real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
  have hmul : B₁₂ * B₁₂ᵀ = Matrix.fromBlocks
      (Matrix.replicateRow Unit ξ.ofLp * Matrix.replicateCol Unit ξ.ofLp)
      (Matrix.replicateRow Unit ξ.ofLp * S) (Sᵀ * Matrix.replicateCol Unit ξ.ofLp) (Sᵀ * S) := by
    dsimp only [B₁₂]; rw [Matrix.transpose_fromRows, Matrix.transpose_replicateRow,
      Matrix.transpose_transpose, Matrix.fromRows_mul_fromCols]
  rw [hneg2, show A₁₁ - B₁₂ * B₁₂ᵀ = Matrix.fromBlocks
      (Matrix.of fun (_ _ : Unit) ↦ -lam + 1 - ⟪ξ, ξ⟫) (-(Matrix.replicateRow Unit ξ.ofLp * S))
      (-(Sᵀ * Matrix.replicateCol Unit ξ.ofLp)) (lam • 1 - Sᵀ * S) by
    rw [hmul, hrep]; ext (⟨⟩ | i) (⟨⟩ | j) <;> simp [A₁₁]]

/-- Any `(θ, lam)` with `0 ≤ lam` and `0 ≤ ellipConstraintLMI ... θ lam` certifies
`‖ξ_θ + S_θ v‖^2 ≤ 1` for every `‖v‖ ≤ 1`. -/
theorem norm_ellipNormalized_le_one_of_lmi (β : ℝ)
    {θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m)}
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hlmi : 0 ≤ ellipConstraintLMI A B x₀ Ξ δ SigmaBar β θ lam)
    {v : EuclideanSpace ℝ (Fin N × Fin n)} (hv : ‖v‖ ≤ 1) :
    ‖ellipNormalizedOffset A B x₀ Ξ δ θ.2 +
      (ellipNormalizedNoise A B Ξ SigmaBar β θ.1).toEuclideanLin v‖ ^ 2 ≤ 1 := by
  let ξ := ellipNormalizedOffset A B x₀ Ξ δ θ.2; let S := ellipNormalizedNoise A B Ξ SigmaBar β θ.1
  let Sch := Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) ↦ -lam + 1 - ⟪ξ, ξ⟫)
    (-(Matrix.replicateRow Unit ξ.ofLp * S)) (-(Sᵀ * Matrix.replicateCol Unit ξ.ofLp))
    (lam • 1 - Sᵀ * S)
  have hle0 : -Sch ≤ 0 :=
    neg_nonpos.mpr ((ellipConstraintLMI_nonneg_iff_schur A B x₀ Ξ δ SigmaBar β θ lam).mp hlmi)
  let M₀ := Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) ↦ ⟪ξ, ξ⟫ - 1)
    (Matrix.replicateRow Unit ξ.ofLp * S) (Sᵀ * Matrix.replicateCol Unit ξ.ofLp) (Sᵀ * S)
  let M₁ : Matrix (Unit ⊕ (Fin N × Fin n)) (Unit ⊕ (Fin N × Fin n)) ℝ :=
    Matrix.fromBlocks (-1) 0 0 1
  rw [show -Sch = M₀ - lam • M₁ from by ext (⟨⟩ | i) (⟨⟩ | j) <;> simp [M₀, M₁, Sch]; ring]
    at hle0
  let x : Unit ⊕ (Fin N × Fin n) → ℝ := Sum.elim (fun _ ↦ 1) v.ofLp
  have hx₁ : x ⬝ᵥ M₁ *ᵥ x ≤ 0 := by
    rw [sum_elim_dotProduct_fromBlocks, Matrix.one_mulVec]
    have h1 : (fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ (-1) *ᵥ (fun _ : Unit ↦ (1 : ℝ)) = -1 := by
      simp [dotProduct, mulVec]
    have h2 : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
    simp only [Matrix.zero_mulVec, dotProduct_zero, add_zero, h1, h2]; nlinarith [norm_nonneg v]
  have hsproc := Matrix.dotProduct_mulVec_nonpos_of_sProcedure (s := ({()} : Finset Unit))
    (M := fun _ ↦ M₁) (τ := fun _ ↦ lam) (fun _ _ ↦ hlam) (by simpa using hle0) (fun _ _ ↦ hx₁)
  have hx₀ : x ⬝ᵥ M₀ *ᵥ x = ‖ξ + S.toEuclideanLin v‖ ^ 2 - 1 := by
    have h11 : (fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ (Matrix.of fun _ _ : Unit ↦ ⟪ξ, ξ⟫ - 1) *ᵥ
        (fun _ : Unit ↦ (1 : ℝ)) = ⟪ξ, ξ⟫ - 1 := by simp [dotProduct, mulVec]
    have h12 : (fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ (Matrix.replicateRow Unit ξ.ofLp * S) *ᵥ v.ofLp =
        ⟪ξ, S.toEuclideanLin v⟫ := by
      rw [← Matrix.mulVec_mulVec]; simp [dotProduct, mulVec, PiLp.inner_apply, mul_comm]
    have h21 : v.ofLp ⬝ᵥ (Sᵀ * Matrix.replicateCol Unit ξ.ofLp) *ᵥ (fun _ : Unit ↦ (1 : ℝ)) =
        ⟪ξ, S.toEuclideanLin v⟫ := by
      rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      simp [dotProduct, mulVec, PiLp.inner_apply]
    have h22 : v.ofLp ⬝ᵥ (Sᵀ * S) *ᵥ v.ofLp = ‖S.toEuclideanLin v‖ ^ 2 := by
      rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
        EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, mulVec, toEuclideanLin_eval, sq]
    rw [sum_elim_dotProduct_fromBlocks, h11, h12, h21, h22, norm_add_sq_real,
      real_inner_self_eq_norm_sq, real_inner_comm (S.toEuclideanLin v) ξ]; ring
  linarith

private lemma ellipOffset_one_sub_smul_add_smul
    (d₁ d₂ : EuclideanSpace ℝ (Fin N × Fin m)) (t : ℝ) :
    ellipOffset A B x₀ δ ((1 - t) • d₁ + t • d₂) =
      (1 - t) • ellipOffset A B x₀ δ d₁ + t • ellipOffset A B x₀ δ d₂ := by
  ext (p | q) <;> simp [ellipOffset_def, stackJoint_inl, stackJoint_inr] <;> ring

private lemma ellipNoiseMat_one_sub_smul_add_smul
    (G₁ G₂ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ) (t : ℝ) :
    ellipNoiseMat A B ((1 - t) • G₁ + t • G₂) =
      (1 - t) • ellipNoiseMat A B G₁ + t • ellipNoiseMat A B G₂ := by
  ext (p | q) j
  · simp [ellipNoiseMat_def, Matrix.mul_add, Matrix.mul_smul]; ring
  · simp [ellipNoiseMat_def]

private lemma fromBlocks_lmi_one_sub_smul_add_smul {W J : Type*} [DecidableEq W] [DecidableEq J]
    (ξ₁ ξ₂ : J → ℝ) (S₁ S₂ : Matrix J W ℝ) (lam₁ lam₂ t : ℝ) :
    Matrix.fromBlocks
        (Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) ↦ -((1 - t) * lam₁ + t * lam₂) + 1) 0 0
          (((1 - t) * lam₁ + t * lam₂) • (1 : Matrix W W ℝ)))
        (Matrix.fromRows (Matrix.replicateRow Unit ((1 - t) • ξ₁ + t • ξ₂))
          (((1 - t) • S₁ + t • S₂)ᵀ))
        (Matrix.fromCols (Matrix.replicateCol Unit ((1 - t) • ξ₁ + t • ξ₂))
          ((1 - t) • S₁ + t • S₂)) (1 : Matrix J J ℝ) =
      (1 - t) • Matrix.fromBlocks
        (Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) ↦ -lam₁ + 1) 0 0 (lam₁ • 1))
        (Matrix.fromRows (Matrix.replicateRow Unit ξ₁) S₁ᵀ)
        (Matrix.fromCols (Matrix.replicateCol Unit ξ₁) S₁) 1 +
      t • Matrix.fromBlocks
        (Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) ↦ -lam₂ + 1) 0 0 (lam₂ • 1))
        (Matrix.fromRows (Matrix.replicateRow Unit ξ₂) S₂ᵀ)
        (Matrix.fromCols (Matrix.replicateCol Unit ξ₂) S₂) 1 := by
  rw [Matrix.fromBlocks_smul, Matrix.fromBlocks_smul (x := t), Matrix.fromBlocks_add]; congr 1
  · rw [Matrix.fromBlocks_smul, Matrix.fromBlocks_smul (x := t), Matrix.fromBlocks_add]
    simp only [smul_zero, add_zero]
    congr 1
    · ext ⟨⟩ ⟨⟩; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]; ring
    · rw [smul_smul, smul_smul, ← add_smul]
  · ext (⟨⟩ | i) j <;> simp
  · ext j (⟨⟩ | i) <;> simp
  · rw [← add_smul, sub_add_cancel, one_smul]

/-- Affinity of `ellipConstraintLMI` under convex combinations `(1 - t) • · + t • ·`. -/
theorem ellipConstraintLMI_one_sub_smul_add_smul (β : ℝ)
    (θ₁ θ₂ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m))
    (lam₁ lam₂ t : ℝ) :
    ellipConstraintLMI A B x₀ Ξ δ SigmaBar β ((1 - t) • θ₁ + t • θ₂) ((1 - t) * lam₁ + t * lam₂) =
      (1 - t) • ellipConstraintLMI A B x₀ Ξ δ SigmaBar β θ₁ lam₁ +
        t • ellipConstraintLMI A B x₀ Ξ δ SigmaBar β θ₂ lam₂ := by
  have hξ : ellipNormalizedOffset A B x₀ Ξ δ ((1 - t) • θ₁.2 + t • θ₂.2) =
      (1 - t) • ellipNormalizedOffset A B x₀ Ξ δ θ₁.2 +
        t • ellipNormalizedOffset A B x₀ Ξ δ θ₂.2 := by
    rw [ellipNormalizedOffset_def, ellipOffset_one_sub_smul_add_smul, map_add, map_smul, map_smul]
    rfl
  have hS : ellipNormalizedNoise A B Ξ SigmaBar β ((1 - t) • θ₁.1 + t • θ₂.1) =
      (1 - t) • ellipNormalizedNoise A B Ξ SigmaBar β θ₁.1 +
        t • ellipNormalizedNoise A B Ξ SigmaBar β θ₂.1 := by
    rw [ellipNormalizedNoise_def, ellipNoiseMat_one_sub_smul_add_smul, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_add, smul_comm β (1 - t), smul_comm β t]; rfl
  simp only [ellipConstraintLMI_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    hξ, hS]
  exact fromBlocks_lmi_one_sub_smul_add_smul _ _ _ _ lam₁ lam₂ t

private lemma convex_combo_pos_of_pos {a b lam₁ lam₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) : 0 < a * lam₁ + b * lam₂ := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · obtain rfl : b = 1 := by linarith
    simpa using h₂
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos h₁) (mul_nonneg hb h₂.le)

/-- Joint convexity of
`{(θ, λ) | θ ∈ causalPolicySubspace N m n ∧ 0 < λ ∧ 0 ≤ ellipConstraintLMI ... θ λ}`. -/
theorem convex_ellipLMIPairFeasibleSet (β : ℝ) :
    Convex ℝ {p : (Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ ×
        EuclideanSpace ℝ (Fin N × Fin m)) × ℝ |
      p.1 ∈ causalPolicySubspace N m n ∧ 0 < p.2 ∧
        0 ≤ ellipConstraintLMI A B x₀ Ξ δ SigmaBar β p.1 p.2} := by
  rintro ⟨θ₁, lam₁⟩ ⟨hθ₁, hlam₁, hL₁⟩ ⟨θ₂, lam₂⟩ ⟨hθ₂, hlam₂, hL₂⟩ a b ha hb hab
  dsimp only at hθ₁ hlam₁ hL₁ hθ₂ hlam₂ hL₂; obtain rfl : a = 1 - b := by linarith
  have hcomb : 0 ≤ (1 - b) • ellipConstraintLMI A B x₀ Ξ δ SigmaBar β θ₁ lam₁ +
      b • ellipConstraintLMI A B x₀ Ξ δ SigmaBar β θ₂ lam₂ :=
    Matrix.nonneg_iff_posSemidef.mpr (((Matrix.nonneg_iff_posSemidef.1 hL₁).smul ha).add
      ((Matrix.nonneg_iff_posSemidef.1 hL₂).smul hb))
  rw [← ellipConstraintLMI_one_sub_smul_add_smul A B x₀ Ξ δ SigmaBar β θ₁ θ₂ lam₁ lam₂ b] at hcomb
  exact ⟨(causalPolicySubspace N m n).add_mem ((causalPolicySubspace N m n).smul_mem (1 - b) hθ₁)
      ((causalPolicySubspace N m n).smul_mem b hθ₂),
    convex_combo_pos_of_pos ha hb hab hlam₁ hlam₂, hcomb⟩

/-- Projected convexity of
`{θ ∈ causalPolicySubspace N m n | ∃ lam > 0, 0 ≤ ellipConstraintLMI ... θ lam}`. -/
theorem convex_ellipLMIFeasibleSet (β : ℝ) :
    Convex ℝ {θ ∈ causalPolicySubspace N m n |
      ∃ lam > 0, 0 ≤ ellipConstraintLMI A B x₀ Ξ δ SigmaBar β θ lam} := by
  have himg : LinearMap.fst ℝ (Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ ×
      EuclideanSpace ℝ (Fin N × Fin m)) ℝ ''
      {p | p.1 ∈ causalPolicySubspace N m n ∧ 0 < p.2 ∧
          0 ≤ ellipConstraintLMI A B x₀ Ξ δ SigmaBar β p.1 p.2} =
      {θ ∈ causalPolicySubspace N m n |
        ∃ lam > 0, 0 ≤ ellipConstraintLMI A B x₀ Ξ δ SigmaBar β θ lam} := by
    ext θ
    refine ⟨fun ⟨⟨θ', lam⟩, ⟨hθ, hlam, hlmi⟩, h_eq⟩ ↦ ?_,
      fun ⟨hθ, lam, hlam, hlmi⟩ ↦ ⟨(θ, lam), ⟨hθ, hlam, hlmi⟩, rfl⟩⟩
    simp only [LinearMap.fst_apply] at h_eq; subst h_eq; exact ⟨hθ, lam, hlam, hlmi⟩
  exact himg ▸ (convex_ellipLMIPairFeasibleSet A B x₀ Ξ δ SigmaBar β).linear_image _

/-- Under `SigmaBar.PosDef`, `Ξ.PosSemidef`, `wBar ~ N(0, SigmaBar)`, `α ∈ (0, 1)`, `0 ≤ lam`,
and `0 ≤ ellipConstraintLMI ... (chiSqConfidenceRadius (N * n) α) θ lam`, `θ` satisfies
`1 - α ≤ P.real {ω | ellipsoidalConstraint Ξ δ (closedLoopJoint A B x₀ θ (wBar ω)) ≤ 0}`. -/
theorem chanceConstraint_ellipsoidal_of_lmi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hSigma : SigmaBar.PosDef) (hΞ : Ξ.PosSemidef)
    {wBar : Ω → EuclideanSpace ℝ (Fin N × Fin n)}
    (hw : HasLaw wBar (multivariateGaussian 0 SigmaBar) P)
    (θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m))
    {α lam : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hlam : 0 ≤ lam)
    (hlmi : 0 ≤ ellipConstraintLMI A B x₀ Ξ δ SigmaBar (chiSqConfidenceRadius (N * n) α) θ lam) :
    1 - α ≤
      P.real {ω | ellipsoidalConstraint Ξ δ (closedLoopJoint A B x₀ θ (wBar ω)) ≤ 0} := by
  have _ := hw.isProbabilityMeasure; let β := chiSqConfidenceRadius (N * n) α
  have hprob : 1 - α ≤ P.real {ω | mahalanobisSq 0 SigmaBar (wBar ω) ≤ β ^ 2} := by
    simpa only [β, Fintype.card_prod, Fintype.card_fin] using
      probReal_mahalanobisSq_le_chiSqConfidenceRadius hSigma hw hα
  refine hprob.trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _))
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [mahalanobisSq_eq_mahalanobisForm, sub_zero, mahalanobisForm_eq_norm_sq_inv_cfcSqrt hSigma]
    at hω
  let z := (CFC.sqrt SigmaBar)⁻¹.toEuclideanLin (wBar ω)
  have hz_norm : ‖z‖ ≤ β :=
    (sq_le_sq₀ (norm_nonneg z) (chiSqConfidenceRadius_nonneg (N * n) α)).mp hω
  have hw_eq := cfcSqrt_inv_cfcSqrt hSigma (wBar ω)
  rw [ellipsoidalConstraint_closedLoopJoint_of_posSemidef A B x₀ Ξ δ hΞ θ (wBar ω)]
  rcases eq_or_lt_of_le (chiSqConfidenceRadius_nonneg (N * n) α) with hβ0 | hβ_pos
  · have hz0 : z = 0 := norm_le_zero_iff.mp (hz_norm.trans_eq hβ0.symm)
    have hw0 : wBar ω = 0 := by
      rw [← hw_eq]; change (CFC.sqrt SigmaBar).toEuclideanLin z = 0; rw [hz0, map_zero]
    have hball := norm_ellipNormalized_le_one_of_lmi A B x₀ Ξ δ SigmaBar β hlam hlmi (v := 0)
      (by norm_num)
    rw [map_zero, add_zero] at hball; rw [hw0, map_zero, add_zero]; linarith
  · let v : EuclideanSpace ℝ (Fin N × Fin n) := β⁻¹ • z
    have hv_norm : ‖v‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hβ_pos.le)]
      exact (mul_le_mul_of_nonneg_left hz_norm (inv_nonneg.mpr hβ_pos.le)).trans_eq
        (inv_mul_cancel₀ hβ_pos.ne')
    have hS_eq : (ellipNormalizedNoise A B Ξ SigmaBar β θ.1).toEuclideanLin v =
        (CFC.sqrt Ξ * ellipNoiseMat A B θ.1).toEuclideanLin (wBar ω) := by
      rw [ellipNormalizedNoise_def, smul_toEuclideanLin_apply, map_smul, smul_smul,
        mul_inv_cancel₀ hβ_pos.ne', one_smul, toEuclideanLin_mul_apply, hw_eq]
    have hle := norm_ellipNormalized_le_one_of_lmi A B x₀ Ξ δ SigmaBar β hlam hlmi hv_norm
    rw [hS_eq] at hle; linarith

/-- When `V` is convex on the joint trajectory space and integrable along closed-loop
trajectories, the expected cost is convex on the projected LMI-feasible set. -/
theorem convexOn_expectedCost_ellipLMIFeasibleSet {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (β : ℝ) (wBar : Ω → EuclideanSpace ℝ (Fin N × Fin n))
    {V : EuclideanSpace ℝ ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m)) → ℝ}
    (hV_conv : ConvexOn ℝ Set.univ V)
    (hV_int : ∀ θ ∈ causalPolicySubspace N m n,
      Integrable (fun ω ↦ V (closedLoopJoint A B x₀ θ (wBar ω))) P) :
    ConvexOn ℝ {θ ∈ causalPolicySubspace N m n |
        ∃ lam > 0, 0 ≤ ellipConstraintLMI A B x₀ Ξ δ SigmaBar β θ lam}
      (fun θ ↦ ∫ ω, V (closedLoopJoint A B x₀ θ (wBar ω)) ∂P) :=
  (convexOn_expectedCost_of_convex P A B x₀ wBar hV_conv hV_int).subset (fun _ hθ ↦ hθ.1)
    (convex_ellipLMIFeasibleSet A B x₀ Ξ δ SigmaBar β)

/-- When `V` is convex on the joint trajectory space and integrable along closed-loop
trajectories, `(θ, λ) ↦ E[V(x̄_θ, ū_θ)]` is convex on the joint LMI-feasible set. -/
theorem convexOn_expectedCost_ellipLMIPairFeasibleSet {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (β : ℝ) (wBar : Ω → EuclideanSpace ℝ (Fin N × Fin n))
    {V : EuclideanSpace ℝ ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m)) → ℝ}
    (hV_conv : ConvexOn ℝ Set.univ V)
    (hV_int : ∀ θ ∈ causalPolicySubspace N m n,
      Integrable (fun ω ↦ V (closedLoopJoint A B x₀ θ (wBar ω))) P) :
    ConvexOn ℝ {p : (Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ ×
          EuclideanSpace ℝ (Fin N × Fin m)) × ℝ |
        p.1 ∈ causalPolicySubspace N m n ∧ 0 < p.2 ∧
          0 ≤ ellipConstraintLMI A B x₀ Ξ δ SigmaBar β p.1 p.2}
      (fun p ↦ ∫ ω, V (closedLoopJoint A B x₀ p.1 (wBar ω)) ∂P) :=
  ⟨convex_ellipLMIPairFeasibleSet A B x₀ Ξ δ SigmaBar β,
    fun ⟨_, _⟩ ⟨hθ₁, _, _⟩ ⟨_, _⟩ ⟨hθ₂, _, _⟩ _ _ ha hb hab ↦
      (convexOn_expectedCost_of_convex P A B x₀ wBar hV_conv hV_int).2 hθ₁ hθ₂ ha hb hab⟩

end EllipLMI

end EllipsoidalConstraints

/-! ### Nontrivial two-stage witness jointly inhabiting Propositions 8, 10, and 11 -/

section Witness

private lemma exp_neg_le_two_ninths {c : ℝ} (hc : (7 / 2 : ℝ) ≤ c) : Real.exp (-c) ≤ 2 / 9 := by
  refine (Real.exp_le_exp.mpr (neg_le_neg hc)).trans ?_
  calc Real.exp (-(7 / 2 : ℝ)) = (Real.exp (7 / 2))⁻¹ := Real.exp_neg _
    _ ≤ (9 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (7 / 2 : ℝ)])
    _ = 2 / 9 := by norm_num

private lemma witness_chiSq_radius_le_two : chiSqConfidenceRadius (2 * 1) (1 / 2) ≤ 2 := by
  have _ := isProbabilityMeasure_chiSquaredMeasure zero_le_two
  have hint : Integrable (fun x : ℝ ↦ x) (chiSquaredMeasure 2) :=
    ((integrable_rpow_chiSquaredMeasure_iff zero_lt_two 1).mpr (by linarith)).congr
      (ae_of_all _ fun _ ↦ by simp)
  have hmul := mul_meas_ge_le_integral_of_nonneg (ae_nonneg_chiSquaredMeasure 2) hint 4
  simp only [integral_id_chiSquaredMeasure zero_le_two, Set.Ici_def] at hmul
  have hIoi : (chiSquaredMeasure 2).real (Set.Ioi 4) ≤ 1 / 2 :=
    (measureReal_mono Set.Ioi_subset_Ici_self (measure_ne_top _ _)).trans (by linarith)
  have hq : (chiSquaredMeasure 2).quantile (1 - 1 / 2) ≤ 4 :=
    (Measure.quantile_le_iff _ (by norm_num : (0 : ℝ) < 1 - 1 / 2) (by norm_num)).mpr
      (by linarith [Measure.measureReal_Ioi_eq_one_sub_cdf (chiSquaredMeasure 2) 4])
  rw [chiSqConfidenceRadius_def, Nat.mul_one, Nat.cast_ofNat]
  exact (Real.sqrt_le_sqrt hq).trans_eq
    (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two])

private lemma witness_schur_diag_nonneg {J W : Type*} [Fintype J] [Fintype W] [DecidableEq W]
    {S : Matrix J W ℝ} {lam : ℝ} (hlam1 : lam ≤ 1)
    (hS : ∀ v : EuclideanSpace ℝ W, ‖S.toEuclideanLin v‖ ^ 2 ≤ lam * ‖v‖ ^ 2) :
    0 ≤ Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) ↦ -lam + 1)
        (-(0 : Matrix Unit W ℝ)) (-(0 : Matrix W Unit ℝ)) (lam • 1 - Sᵀ * S) := by
  simp only [neg_zero]; refine nonneg_fromBlocks_diag ?_ ?_
  · rw [Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_iff_dotProduct_mulVec]
    exact ⟨funext fun ⟨⟩ ↦ funext fun ⟨⟩ ↦ rfl,
      fun x ↦ by simp [star_trivial, dotProduct, mulVec]; nlinarith [sq_nonneg (x ())]⟩
  · rw [Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (by
      ext i j; simp [Matrix.sub_apply, Matrix.one_apply, eq_comm, Matrix.mul_apply, mul_comm]),
      fun u ↦ ?_⟩
    let v : EuclideanSpace ℝ W := WithLp.toLp 2 u
    have h1 : u ⬝ᵥ (lam • (1 : Matrix W W ℝ)) *ᵥ u = lam * ‖v‖ ^ 2 := by
      rw [Matrix.smul_mulVec, dotProduct_smul, Matrix.one_mulVec, smul_eq_mul,
        EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, v, sq]
    have h2 : u ⬝ᵥ (Sᵀ * S) *ᵥ u = ‖S.toEuclideanLin v‖ ^ 2 := by
      rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
        EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, mulVec, sq, v]
    rw [star_trivial, sub_mulVec, dotProduct_sub, h1, h2]; linarith [hS v]

/-- Nontrivial two-stage witness (`N = 2, n = 1, m = 1`) jointly inhabiting Gaussian concentration
tails, `polytopicExpApproxFeasibleSet`, and `ellipConstraintLMI` with `G ≠ 0`, `Ξ ≠ 0`, `0 < λ`,
and `α ∈ (0, 1)`. -/
theorem exists_concentrationAndExp_nontrivial_witness :
    ∃ (P : Measure (EuclideanSpace ℝ (Fin 2 × Fin 1)))
      (A B : Matrix (Fin 1) (Fin 1) ℝ) (x₀ : EuclideanSpace ℝ (Fin 1))
      (Tx : Matrix (Fin 2) (Fin 3 × Fin 1) ℝ) (Tu : Matrix (Fin 2) (Fin 2 × Fin 1) ℝ)
      (y : EuclideanSpace ℝ (Fin 2)) (SigmaBar : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ)
      (Ξ : Matrix ((Fin 3 × Fin 1) ⊕ (Fin 2 × Fin 1)) ((Fin 3 × Fin 1) ⊕ (Fin 2 × Fin 1)) ℝ)
      (δ : EuclideanSpace ℝ ((Fin 3 × Fin 1) ⊕ (Fin 2 × Fin 1)))
      (θ : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ × EuclideanSpace ℝ (Fin 2 × Fin 1))
      (t : Fin 2 → ℝ) (α ε lam : ℝ),
      SigmaBar = 1 ∧ SigmaBar.PosDef ∧ HasLaw id (multivariateGaussian 0 SigmaBar) P ∧
        θ.1 ≠ 0 ∧ θ ∈ causalPolicySubspace 2 1 1 ∧ Ξ ≠ 0 ∧ Ξ.PosSemidef ∧
        α ∈ Set.Ioo (0 : ℝ) 1 ∧ ε ∈ Set.Ioo (0 : ℝ) 1 ∧ (∀ i, 0 < t i) ∧ 0 < lam ∧
        P.real {ξ | √((2 : ℝ) / (1 - ε)) < mahalanobisDist SigmaBar 0 ξ} ≤
          Real.exp (-(2 : ℝ) * ε ^ 2 / 4) ∧
        P.real {ξ | mahalanobisDist SigmaBar 0 ξ < √((2 : ℝ) * (1 - ε))} ≤
          Real.exp (-(2 : ℝ) * ε ^ 2 / 4) ∧
        θ ∈ polytopicExpApproxFeasibleSet A B x₀ Tx Tu y SigmaBar t α ∧
        1 - α ≤
          P.real {ω | ∀ i, polytopicConstraint Tx Tu y (closedLoopJoint A B x₀ θ ω) i ≤ 0} ∧
        0 ≤ ellipConstraintLMI A B x₀ Ξ δ SigmaBar (chiSqConfidenceRadius (2 * 1) α) θ lam ∧
        1 - α ≤
          P.real {ω | ellipsoidalConstraint Ξ δ (closedLoopJoint A B x₀ θ ω) ≤ 0} := by
  let SigmaBar : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ := 1
  let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2 × Fin 1)) SigmaBar
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1; let B : Matrix (Fin 1) (Fin 1) ℝ := 1
  let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
  let Tx : Matrix (Fin 2) (Fin 3 × Fin 1) ℝ :=
    Matrix.of fun i (t', _) ↦ if i.val = 0 ∧ t'.val = 2 then 1 else 0
  let Tu : Matrix (Fin 2) (Fin 2 × Fin 1) ℝ :=
    Matrix.of fun i (k, _) ↦ if i.val = 1 ∧ k.val = 1 then 1 else 0
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ 5
  let G : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ :=
    Matrix.of fun p q ↦ if p.1.val = 1 ∧ q.1.val = 0 then -1 else 0
  let θ := (G, (0 : EuclideanSpace ℝ (Fin 2 × Fin 1)))
  let t : Fin 2 → ℝ := fun _ ↦ 1; let α : ℝ := 1 / 2; let ε : ℝ := 1 / 2; let lam : ℝ := 1 / 2
  let Ξ : Matrix ((Fin 3 × Fin 1) ⊕ (Fin 2 × Fin 1))
      ((Fin 3 × Fin 1) ⊕ (Fin 2 × Fin 1)) ℝ := (1 / 16 : ℝ) • 1
  let δ := closedLoopJoint A B x₀ θ 0
  have hSigma : SigmaBar.PosDef := Matrix.PosDef.one
  have hΞ_psd : Ξ.PosSemidef := Matrix.PosSemidef.one.smul (by norm_num)
  have hα : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [α], by norm_num [α]⟩
  have hε : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [ε], by norm_num [ε]⟩
  have hG_causal : θ ∈ causalPolicySubspace 2 1 1 := by
    rw [mem_causalPolicySubspace, isStrictlyBlockLowerTriangular_def]
    intro s i _ _ _; fin_cases s <;> fin_cases i <;> simp_all [θ, G]
  have hPθ (i k : Fin 2) (j : Fin 1) : polytopicNoiseMat A B Tx Tu θ.1 i (k, j) =
      if i.val = 0 then (if k.val = 1 then 1 else 0) else (if k.val = 0 then -1 else 0) := by
    fin_cases j; fin_cases i <;> fin_cases k <;>
      simp [polytopicNoiseMat_def, θ, G, A, B, Tx, Tu, Matrix.mul_apply, Fintype.sum_prod_type,
        stackNoiseMat_apply, stackControlMat_apply, Fin.sum_univ_three, Fin.sum_univ_two]
  have hoff₀ : polytopicOffset A B x₀ Tx Tu y θ.2 0 = -4 := by
    simp [polytopicOffset_def, θ, A, Tx, y, x₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_prod_type, stackStateInitMat_apply,
      Fin.sum_univ_three]; norm_num
  have hoff₁ : polytopicOffset A B x₀ Tx Tu y θ.2 1 = -5 := by
    simp [polytopicOffset_def, θ, Tx, y, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Matrix.mul_apply]
  have hnorm_row (i : Fin 2) :
      ‖(CFC.sqrt SigmaBar).toEuclideanLin (polytopicNoiseRow A B Tx Tu θ.1 i)‖ ^ 2 = 1 := by
    rw [show CFC.sqrt SigmaBar = 1 by simp [SigmaBar], Matrix.toEuclideanLin, Matrix.toLpLin_one,
      LinearMap.id_apply, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
    simp only [polytopicNoiseRow_apply, hPθ]; fin_cases i <;> rw [Fin.sum_univ_two] <;> norm_num
  have hexp_mem : θ ∈ polytopicExpApproxFeasibleSet A B x₀ Tx Tu y SigmaBar t α := by
    refine ⟨hG_causal, ?_⟩
    rw [Fin.sum_univ_two, hnorm_row 0, hnorm_row 1, hoff₀, hoff₁]; dsimp only [t, α]
    rw [show (1 : ℝ) * (-4) + 1 ^ 2 / 2 * 1 = -(7 / 2 : ℝ) by norm_num,
      show (1 : ℝ) * (-5) + 1 ^ 2 / 2 * 1 = -(9 / 2 : ℝ) by norm_num]
    linarith [exp_neg_le_two_ninths (c := 7 / 2) le_rfl,
      exp_neg_le_two_ninths (c := 9 / 2) (by norm_num)]
  have hsqrtΞ : CFC.sqrt Ξ = (1 / 4 : ℝ) • (1 : Matrix _ _ ℝ) :=
    CFC.sqrt_unique (by ext p q; simp [Ξ]; ring)
      (Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.one.smul (by norm_num)))
  have hξ0 : ellipNormalizedOffset A B x₀ Ξ δ θ.2 = 0 := by
    rw [ellipNormalizedOffset_def, show ellipOffset A B x₀ δ θ.2 = 0 from by
      simpa [δ] using (closedLoopJoint_sub_eq A B x₀ δ θ 0).symm, map_zero]
  have hS_sq (v : EuclideanSpace ℝ (Fin 2 × Fin 1)) :
      ‖(ellipNormalizedNoise A B Ξ SigmaBar (chiSqConfidenceRadius (2 * 1) α) θ.1).toEuclideanLin
          v‖ ^ 2 ≤ lam * ‖v‖ ^ 2 := by
    rw [ellipNormalizedNoise_def, hsqrtΞ, show CFC.sqrt SigmaBar = 1 by simp [SigmaBar],
      Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul, smul_toEuclideanLin_apply,
      smul_toEuclideanLin_apply, smul_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (chiSqConfidenceRadius_nonneg _ _) (by norm_num)), mul_pow]
    have hβ_sq : (chiSqConfidenceRadius (2 * 1) α * (1 / 4 : ℝ)) ^ 2 ≤ 1 / 4 := by
      nlinarith [chiSqConfidenceRadius_nonneg (2 * 1) α, witness_chiSq_radius_le_two]
    have hP_le : ‖(ellipNoiseMat A B θ.1).toEuclideanLin v‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 := by
      rw [ellipNoiseMat_def, fromRows_toEuclideanLin, EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp [θ, G, A, B, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, Fintype.sum_prod_type, stackControlMat_apply, stackNoiseMat_apply,
        Fin.sum_univ_three, Fin.sum_univ_two]; nlinarith [sq_nonneg (v ((1 : Fin 2), (0 : Fin 1)))]
    exact (mul_le_mul hβ_sq hP_le (sq_nonneg _) (by norm_num)).trans_eq (by dsimp only [lam]; ring)
  have hlmi :
      0 ≤ ellipConstraintLMI A B x₀ Ξ δ SigmaBar (chiSqConfidenceRadius (2 * 1) α) θ lam := by
    rw [ellipConstraintLMI_nonneg_iff_schur, hξ0]
    simp only [WithLp.ofLp_zero, Matrix.replicateRow_zero, Matrix.replicateCol_zero,
      Matrix.zero_mul, Matrix.mul_zero, inner_zero_right, sub_zero]
    exact witness_schur_diag_nonneg (by norm_num [lam]) hS_sq
  exact ⟨P, A, B, x₀, Tx, Tu, y, SigmaBar, Ξ, δ, θ, t, α, ε, lam, rfl, hSigma, HasLaw.id,
    fun h0 ↦ by simpa [θ, G] using congrFun (congrFun h0 (1, 0)) (0, 0), hG_causal,
    fun h0 ↦ by simpa [Ξ] using congrFun (congrFun h0 (Sum.inl (0, 0))) (Sum.inl (0, 0)),
    hΞ_psd, hα, hε, fun _ ↦ zero_lt_one, by norm_num [lam],
    by simpa [P, Fintype.card_prod, Fintype.card_fin] using
      gaussian_concentration_upper_card (0 : EuclideanSpace ℝ (Fin 2 × Fin 1)) hSigma hε,
    by simpa [P, Fintype.card_prod, Fintype.card_fin] using
      gaussian_concentration_lower_card (0 : EuclideanSpace ℝ (Fin 2 × Fin 1)) hSigma hε,
    hexp_mem, chanceConstraint_polytopic_of_expApprox A B x₀ Tx Tu y SigmaBar hSigma.posSemidef
      HasLaw.id (fun _ ↦ zero_lt_one) hexp_mem, hlmi,
    chanceConstraint_ellipsoidal_of_lmi A B x₀ Ξ δ SigmaBar hSigma hΞ_psd HasLaw.id θ hα
      (by norm_num [lam]) hlmi⟩

end Witness

end Papers.arxiv_0905_3447
