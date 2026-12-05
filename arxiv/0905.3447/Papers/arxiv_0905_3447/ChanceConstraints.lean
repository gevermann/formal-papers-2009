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

public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import PaperLib.Statistics.Multivariate.MahalanobisCalibration
public import Papers.arxiv_0905_3447.CostConvexity
public import TauCeti.Analysis.Convex.LogConcave
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Probability.Distributions.ChiSquared.Quantile

import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Quantile

/-!
# Stochastic Model Predictive Control: Chance Constraints and Convex Approximations

Formalization of Sections 3, 3.1, 3.2.1, and 3.2.2 of Eugenio Cinquemani, Mayank Agarwal, Debasish
Chatterjee, and John Lygeros, *On convex problems in chance-constrained stochastic model predictive
control* (`arXiv:0905.3447v1`).

## Main declarations

- **Section 3**:
  `Papers.arxiv_0905_3447.chanceConstraintIndicator`,
  `Papers.arxiv_0905_3447.integral_chanceConstraintIndicator_le_zero_iff`.
- **Section 3.1 (`\label{sec:openloop}`, Proposition 5 `\label{thm:convexopenloop}`)**:
  `Papers.arxiv_0905_3447.openLoopConstraintEval`,
  `Papers.arxiv_0905_3447.openLoopSatisfactionProb`,
  `Papers.arxiv_0905_3447.openLoopChanceFeasibleSet`,
  `Papers.arxiv_0905_3447.logConcave_openLoopSatisfactionMeasure`,
  `Papers.arxiv_0905_3447.convex_openLoopChanceFeasibleSet`,
  `Papers.arxiv_0905_3447.convexOn_expectedCost_openLoopChanceFeasibleSet`.
- **Sections 3.2 & 3.2.1 (`\label{s:polyt}`, Proposition 6
  `\label{prop:constrsep}`)**:
  `Papers.arxiv_0905_3447.polytopicConstraint`, `Papers.arxiv_0905_3447.polytopicOffset`,
  `Papers.arxiv_0905_3447.polytopicNoiseMat`, `Papers.arxiv_0905_3447.polytopicNoiseRow`,
  `Papers.arxiv_0905_3447.polytopicSepScale`,
  `Papers.arxiv_0905_3447.polytopicSOCPFeasibleSet`,
  `Papers.arxiv_0905_3447.polytopicSepFeasibleSet`,
  `Papers.arxiv_0905_3447.polytopicConstraint_closedLoopJoint`,
  `Papers.arxiv_0905_3447.polytopic_single_chanceConstraint_iff_socp`,
  `Papers.arxiv_0905_3447.chanceConstraint_polytopic_of_sepSOCP`,
  `Papers.arxiv_0905_3447.convex_polytopicSOCPFeasibleSet`,
  `Papers.arxiv_0905_3447.convex_polytopicSepFeasibleSet`,
  `Papers.arxiv_0905_3447.convexOn_expectedCost_polytopicSepFeasibleSet`,
  `Papers.arxiv_0905_3447.not_convex_polytopicSepFeasibleSet_of_gt_half`.
- **Section 3.2.2 (`\label{s:confellipsoids}`, Proposition 7 `\label{prop:confellip}`)**:
  `Papers.arxiv_0905_3447.confidenceEllipsoid`,
  `Papers.arxiv_0905_3447.chiSqConfidenceRadius`,
  `Papers.arxiv_0905_3447.chanceConstraint_polytopic_of_confidenceEllipsoid`,
  `Papers.arxiv_0905_3447.confidenceEllipsoid_subset_nonpos_iff_socp`,
  `Papers.arxiv_0905_3447.chanceConstraint_polytopic_of_noiseEllipsoidSOCP`,
  `Papers.arxiv_0905_3447.convexOn_expectedCost_polytopicEllipsoidSOCPFeasibleSet`,
  `Papers.arxiv_0905_3447.exists_chanceConstraint_nontrivial_witness`.

## Source correspondence

Anchored to `ConvexSMPC.tex` (lines 593--955):
- Section 3 (`\label{sec:cc}`, Eq. `\eqref{e:constr}`): `chanceConstraintIndicator`,
  `integral_chanceConstraintIndicator_le_zero_iff`.
- Section 3.1 (`\label{sec:openloop}`, Eq. `\eqref{eq:reducedprob}`):
  `openLoopConstraintEval`, `openLoopSatisfactionProb`, `openLoopChanceFeasibleSet`,
  `logConcave_openLoopSatisfactionMeasure`, `convex_openLoopChanceFeasibleSet`,
  `convexOn_expectedCost_openLoopChanceFeasibleSet`.
- Sections 3.2 & 3.2.1 (`\label{s:polyt}`, `\eqref{e:etadef}`--`\eqref{e:appr2}`):
  `polytopicConstraint`--`polytopicSepFeasibleSet`,
  `polytopicConstraint_closedLoopJoint`, `polytopic_single_chanceConstraint_iff_socp`,
  `chanceConstraint_polytopic_of_sepSOCP`, `convex_polytopicSepFeasibleSet`,
  `convexOn_expectedCost_polytopicSepFeasibleSet`.
- Section 3.2.2 (`\label{s:confellipsoids}`, `\eqref{e:ellipsoid}`--`\eqref{eq:equivconfellip}`):
  `confidenceEllipsoid`, `chiSqConfidenceRadius`,
  `chanceConstraint_polytopic_of_confidenceEllipsoid`, `confidenceEllipsoid_subset_nonpos_iff_socp`,
  `chanceConstraint_polytopic_of_noiseEllipsoidSOCP`,
  `convexOn_expectedCost_polytopicEllipsoidSOCPFeasibleSet`.

## Formalization Notes

- **Proposition 6 (`\label{prop:constrsep}`, Section 3.2.1)**: In the source paper, Proposition 6
  states convexity of the separated second-order cone constraint
  $h_{i,\theta} + \beta_i \|\bar{\Sigma}^{1/2} P_{i,\theta}\| \le 0$ for any
  $\alpha_i \in ]0, 1[$. However, when $\alpha_i > 1/2$, we have
  $\beta_i = \sqrt{2}\,\mathrm{erf}^{-1}(1 - 2\alpha_i) < 0$, so the feasible set is not in
  general convex (`not_convex_polytopicSepFeasibleSet_of_gt_half`). Convexity holds under the
  additional assumption $\alpha_i \le 1/2$ for all $i$ (`convex_polytopicSepFeasibleSet`,
  `convexOn_expectedCost_polytopicSepFeasibleSet`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_0905_3447

open Matrix MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability WithLp
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace

/-! ### Private Euclidean, matrix square-root, and quantile helpers -/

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

private lemma inner_toEuclideanLin_eq_transpose_inner {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (M : Matrix κ ι ℝ) (u : EuclideanSpace ℝ κ) (v : EuclideanSpace ℝ ι) :
    ⟪u, M.toEuclideanLin v⟫ = ⟪Mᵀ.toEuclideanLin u, v⟫ := by
  have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint M
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hadj
  rw [← LinearMap.adjoint_inner_left, ← hadj]

private lemma inner_cfcSqrt_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι) :
    ⟪u, (CFC.sqrt S).toEuclideanLin v⟫ = ⟪(CFC.sqrt S).toEuclideanLin u, v⟫ := by
  have hsymm : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)).isHermitian.eq
  rw [inner_toEuclideanLin_eq_transpose_inner, hsymm]

private lemma norm_cfcSqrt_sq_eq_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (x : EuclideanSpace ℝ ι) :
    ‖(CFC.sqrt S).toEuclideanLin x‖ ^ 2 = ⟪x, S.toEuclideanLin x⟫ := by
  rw [← real_inner_self_eq_norm_sq, ← inner_cfcSqrt_eq, ← toEuclideanLin_mul_apply,
    CFC.sqrt_mul_sqrt_self S hS.nonneg]

private lemma sqrt_inner_eq_norm_cfcSqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (x : EuclideanSpace ℝ ι) :
    √⟪x, S.toEuclideanLin x⟫ = ‖(CFC.sqrt S).toEuclideanLin x‖ := by
  rw [← norm_cfcSqrt_sq_eq_inner hS, Real.sqrt_sq (norm_nonneg _)]

private lemma isUnit_det_cfcSqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) : IsUnit (CFC.sqrt S).det := by
  have hsq : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  exact isUnit_iff_ne_zero.mpr fun h ↦ by
    have hp := hS.det_pos; rw [← hsq, Matrix.det_mul, h, mul_zero] at hp; exact lt_irrefl 0 hp

private lemma cfcSqrt_inv_cfcSqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ ι) :
    (CFC.sqrt S).toEuclideanLin ((CFC.sqrt S)⁻¹.toEuclideanLin x) = x := by
  rw [← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv _ (isUnit_det_cfcSqrt hS)]; ext i; simp

private lemma inv_cfcSqrt_cfcSqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ ι) :
    (CFC.sqrt S)⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin x) = x := by
  rw [← toEuclideanLin_mul_apply, Matrix.nonsing_inv_mul _ (isUnit_det_cfcSqrt hS)]; ext i; simp

private lemma euclidean_single_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (x : EuclideanSpace ℝ ι) : ⟪EuclideanSpace.single i (1 : ℝ), x⟫ = x i := by
  simp [PiLp.inner_apply]

private lemma measurableSet_forall_le_zero (r : ℕ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin r) | ∀ i, x i ≤ 0} := by
  rw [show {x : EuclideanSpace ℝ (Fin r) | ∀ i, x i ≤ 0} =
      ⋂ i : Fin r, {x : EuclideanSpace ℝ (Fin r) | x i ≤ 0} by ext x; simp]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_le (PiLp.continuous_apply 2 _ i).measurable measurable_const

private lemma chiSquaredMeasure_quantile_nonneg {k : ℕ} (hk : 0 < k) {u : ℝ}
    (hu : u ∈ Set.Ioo 0 1) : 0 ≤ (chiSquaredMeasure (k : ℝ)).quantile u := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  by_contra hlt
  have hle : (chiSquaredMeasure (k : ℝ)).quantile u ≤ 0 := (not_le.mp hlt).le
  have hcdf : u ≤ cdf (chiSquaredMeasure (k : ℝ)) ((chiSquaredMeasure (k : ℝ)).quantile u) :=
    Measure.le_cdf_quantile _ hu.2
  rw [cdf_chiSquaredMeasure_eq hk0,
    regularizedGamma_eq_zero_of_nonpos_right _ (by linarith)] at hcdf
  exact not_le.mpr hu.1 hcdf

private lemma probReal_mahalanobisSq_le_quantile {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι}
    {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (hX : HasLaw X (multivariateGaussian m S) P) (hcard : 0 < Fintype.card ι)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    P.real {ω | mahalanobisSq m S (X ω) ≤
      (√((chiSquaredMeasure (Fintype.card ι : ℝ)).quantile (1 - α))) ^ 2} = 1 - α := by
  have hlaw_sq : HasLaw (fun ω ↦ mahalanobisSq m S (X ω))
      (chiSquaredMeasure (Fintype.card ι : ℝ)) P :=
    (funext fun ω ↦ (sq_mahalanobisDist hS m (X ω)).symm) ▸
      hasLaw_mahalanobisDist_sq_multivariateGaussian hS hX
  have hq_nn : 0 ≤ (chiSquaredMeasure (Fintype.card ι : ℝ)).quantile (1 - α) :=
    chiSquaredMeasure_quantile_nonneg hcard ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  have hset :
      {ω | mahalanobisSq m S (X ω) ≤
          (√((chiSquaredMeasure (Fintype.card ι : ℝ)).quantile (1 - α))) ^ 2} =
        {ω | mahalanobisSq m S (X ω) ≤
          (chiSquaredMeasure (Fintype.card ι : ℝ)).quantile (1 - α)} := by
    ext ω; simp [Real.sq_sqrt hq_nn]
  have hk0 : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hcard
  have _ : IsProbabilityMeasure (chiSquaredMeasure (Fintype.card ι : ℝ)) :=
    isProbabilityMeasure_chiSquaredMeasure hk0.le
  have _ : NullSingletonClass (chiSquaredMeasure (Fintype.card ι : ℝ)) :=
    nullSingletonClass_chiSquaredMeasure hk0
  rw [hset, hlaw_sq.measureReal_eq measurableSet_Iic]
  change (chiSquaredMeasure (Fintype.card ι : ℝ)).real
    (Set.Iic ((chiSquaredMeasure (Fintype.card ι : ℝ)).quantile (1 - α))) = 1 - α
  rw [← cdf_eq_real]
  exact Measure.cdf_quantile_of_noAtoms (chiSquaredMeasure (Fintype.card ι : ℝ))
    (sub_pos.mpr hα.2) (sub_lt_self 1 hα.1)

end Helpers

/-! ### Section 3: Chance constraints and indicator equivalence -/

section ChanceConstraintFormulation

/-- Chance-constraint relaxation function
$\phi_{CC}(\eta) = 1 - \prod_{i=1}^r \mathbf{1}_{(-\infty, 0]}(\eta_i) - \alpha$. -/
def chanceConstraintIndicator {r : ℕ} (α : ℝ) (η : EuclideanSpace ℝ (Fin r)) : ℝ :=
  1 - (∏ i : Fin r, Set.indicator (Set.Iic (0 : ℝ)) (1 : ℝ → ℝ) (η i)) - α

/-- Definitional formula for `chanceConstraintIndicator`. -/
theorem chanceConstraintIndicator_def {r : ℕ} (α : ℝ) (η : EuclideanSpace ℝ (Fin r)) :
    chanceConstraintIndicator α η =
      1 - (∏ i : Fin r, Set.indicator (Set.Iic (0 : ℝ)) (1 : ℝ → ℝ) (η i)) - α := rfl

private lemma prod_indicator_Iic_zero {r : ℕ} (η : EuclideanSpace ℝ (Fin r)) :
    (∏ i : Fin r, Set.indicator (Set.Iic (0 : ℝ)) (1 : ℝ → ℝ) (η i)) =
      if ∀ i, η i ≤ 0 then 1 else 0 := by
  by_cases h : ∀ i, η i ≤ 0
  · rw [ite_eq_left h]; exact Finset.prod_eq_one fun i _ ↦ Set.indicator_of_mem (h i) _
  · rw [ite_eq_right h]; push Not at h; obtain ⟨i₀, hi₀⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem (not_le.mpr hi₀) _)

/-- Closed-form indicator expression for `chanceConstraintIndicator`. -/
@[simp, grind =]
theorem chanceConstraintIndicator_eq_ite {r : ℕ} (α : ℝ) (η : EuclideanSpace ℝ (Fin r)) :
    chanceConstraintIndicator α η = (1 - α) - (if ∀ i, η i ≤ 0 then 1 else 0) := by
  rw [chanceConstraintIndicator_def, prod_indicator_Iic_zero]; ring

/-- Integrability of `ω ↦ chanceConstraintIndicator α (η ω)` under any finite measure whenever
`η` is a.e. measurable. -/
theorem integrable_chanceConstraintIndicator {r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (α : ℝ) {η : Ω → EuclideanSpace ℝ (Fin r)}
    (hη : AEMeasurable η P) : Integrable (fun ω ↦ chanceConstraintIndicator α (η ω)) P := by
  have hmeas : AEMeasurable (fun ω ↦ chanceConstraintIndicator α (η ω)) P := by
    have hfun : (fun ω ↦ chanceConstraintIndicator α (η ω)) =
        fun ω ↦ (1 - α) - Set.indicator {x : EuclideanSpace ℝ (Fin r) | ∀ i, x i ≤ 0}
          (1 : EuclideanSpace ℝ (Fin r) → ℝ) (η ω) := by
      funext ω; rw [chanceConstraintIndicator_eq_ite]; by_cases h : ∀ i, η ω i ≤ 0 <;> simp [h]
    rw [hfun]
    exact aemeasurable_const.sub ((measurable_const.indicator
      (measurableSet_forall_le_zero r)).aemeasurable.comp_aemeasurable hη)
  refine Integrable.of_bound hmeas.aestronglyMeasurable (|1 - α| + 1) (ae_of_all P fun ω ↦ ?_)
  rw [chanceConstraintIndicator_eq_ite]
  by_cases h : ∀ i, η ω i ≤ 0
  · simp only [h, Real.norm_eq_abs]; exact (abs_sub _ _).trans (by simp)
  · simp only [h, ↓reduceIte, sub_zero, Real.norm_eq_abs]; linarith [abs_nonneg (1 - α)]

/-- Exact identity $\mathbb{E}[\phi_{CC}(\eta)] = 1 - \alpha - \mathbb{P}(\eta \le 0)$ for a
probability measure `P`. -/
theorem integral_chanceConstraintIndicator_eq {r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (α : ℝ) {η : Ω → EuclideanSpace ℝ (Fin r)}
    (hη : AEMeasurable η P) :
    ∫ ω, chanceConstraintIndicator α (η ω) ∂P = 1 - α - P.real {ω | ∀ i, η ω i ≤ 0} := by
  have hS_null : NullMeasurableSet {ω | ∀ i, η ω i ≤ 0} P :=
    hη.nullMeasurableSet_preimage (measurableSet_forall_le_zero r)
  have hfun : (fun ω ↦ chanceConstraintIndicator α (η ω)) =
      fun ω ↦ (1 - α) - Set.indicator {ω | ∀ i, η ω i ≤ 0} (fun _ ↦ (1 : ℝ)) ω := by
    funext ω; rw [chanceConstraintIndicator_eq_ite]; by_cases h : ∀ i, η ω i ≤ 0 <;> simp [h]
  rw [hfun, integral_sub (integrable_const (1 - α))
    ((integrable_const (1 : ℝ)).indicator₀ hS_null), integral_const, probReal_univ,
    one_smul, integral_indicator₀ hS_null, setIntegral_const, smul_eq_mul, mul_one, Measure.real]

/-- Equivalence between $\mathbb{E}[\phi_{CC}(\eta)] \le 0$ and
$\mathbb{P}(\eta \le 0) \ge 1 - \alpha$ for an a.e. measurable vector `η`. -/
theorem integral_chanceConstraintIndicator_le_zero_iff {r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (α : ℝ) {η : Ω → EuclideanSpace ℝ (Fin r)}
    (hη : AEMeasurable η P) :
    (∫ ω, chanceConstraintIndicator α (η ω) ∂P ≤ 0) ↔
      1 - α ≤ P.real {ω | ∀ i, η ω i ≤ 0} := by
  rw [integral_chanceConstraintIndicator_eq α hη, sub_nonpos]

end ChanceConstraintFormulation

/-! ### Section 3.1: The fixed feedback case (Proposition 5) -/

section FixedFeedback

variable {N m n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
  (x₀ : EuclideanSpace ℝ (Fin n)) (G : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ)
  (η : EuclideanSpace ℝ ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m)) → EuclideanSpace ℝ (Fin r))

/-- Open-loop constraint evaluation
$g_i(\bar{d}, \bar{w}) =
\eta_i(\bar{A} x_0 + \bar{B}(\bar{G} \bar{w} + \bar{d}) + \bar{D} \bar{w},
\bar{G} \bar{w} + \bar{d})$ for fixed gain `G`. -/
def openLoopConstraintEval (i : Fin r) (dBar : EuclideanSpace ℝ (Fin N × Fin m))
    (wBar : EuclideanSpace ℝ (Fin N × Fin n)) : ℝ :=
  η (closedLoopJoint A B x₀ (G, dBar) wBar) i

/-- Definitional formula for `openLoopConstraintEval`. -/
theorem openLoopConstraintEval_def (i : Fin r) (dBar : EuclideanSpace ℝ (Fin N × Fin m))
    (wBar : EuclideanSpace ℝ (Fin N × Fin n)) :
    openLoopConstraintEval A B x₀ G η i dBar wBar =
      η (closedLoopJoint A B x₀ (G, dBar) wBar) i := rfl

/-- Joint constraint satisfaction probability
$p(\bar{d}) = \mathbb{P}[g_1(\bar{d}, \bar{w}) \le 0, \dots, g_r(\bar{d}, \bar{w}) \le 0]$. -/
def openLoopSatisfactionProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (wBar : Ω → EuclideanSpace ℝ (Fin N × Fin n)) (dBar : EuclideanSpace ℝ (Fin N × Fin m)) :
    ℝ :=
  P.real {ω | ∀ i, openLoopConstraintEval A B x₀ G η i dBar (wBar ω) ≤ 0}

/-- Definitional formula for `openLoopSatisfactionProb`. -/
theorem openLoopSatisfactionProb_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (wBar : Ω → EuclideanSpace ℝ (Fin N × Fin n)) (dBar : EuclideanSpace ℝ (Fin N × Fin m)) :
    openLoopSatisfactionProb A B x₀ G η P wBar dBar =
      P.real {ω | ∀ i, openLoopConstraintEval A B x₀ G η i dBar (wBar ω) ≤ 0} := rfl

/-- Fixed-feedback chance-constrained feasible set
$\mathcal{F}_{CC} = \{\bar{d} : p(\bar{d}) \ge 1 - \alpha\}$. -/
def openLoopChanceFeasibleSet {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (wBar : Ω → EuclideanSpace ℝ (Fin N × Fin n)) (α : ℝ) :
    Set (EuclideanSpace ℝ (Fin N × Fin m)) :=
  {dBar | 1 - α ≤ openLoopSatisfactionProb A B x₀ G η P wBar dBar}

/-- Membership characterization of `openLoopChanceFeasibleSet`. -/
@[simp, grind =]
theorem mem_openLoopChanceFeasibleSet {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (wBar : Ω → EuclideanSpace ℝ (Fin N × Fin n)) (α : ℝ)
    (dBar : EuclideanSpace ℝ (Fin N × Fin m)) :
    dBar ∈ openLoopChanceFeasibleSet A B x₀ G η P wBar α ↔
      1 - α ≤ openLoopSatisfactionProb A B x₀ G η P wBar dBar := Iff.rfl

/-- If `wBar` has a log-concave density `ρ` against Lebesgue measure and every component
`openLoopConstraintEval A B x₀ G η i` is measurable and quasiconvex on the product space, then
`dBar ↦ P {ω | ∀ i, openLoopConstraintEval A B x₀ G η i dBar (wBar ω) ≤ 0}` is log-concave. -/
theorem logConcave_openLoopSatisfactionMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (wBar : Ω → EuclideanSpace ℝ (Fin N × Fin n))
    {ρ : EuclideanSpace ℝ (Fin N × Fin n) → ℝ≥0∞}
    (hw : HasLaw wBar (volume.withDensity ρ) P) (hρ_meas : Measurable ρ)
    (hρ_lc : TauCeti.LogConcave ρ)
    (hg_meas : ∀ i, Measurable (Function.uncurry (openLoopConstraintEval A B x₀ G η i)))
    (hg_qconv : ∀ i, QuasiconvexOn ℝ Set.univ
      (Function.uncurry (openLoopConstraintEval A B x₀ G η i))) :
    TauCeti.LogConcave (fun dBar ↦
      P {ω | ∀ i, openLoopConstraintEval A B x₀ G η i dBar (wBar ω) ≤ 0}) := by
  let S : Set (EuclideanSpace ℝ (Fin N × Fin m) × EuclideanSpace ℝ (Fin N × Fin n)) :=
    {p | ∀ i, openLoopConstraintEval A B x₀ G η i p.1 p.2 ≤ 0}
  have hS_eq : S = ⋂ i : Fin r,
      {p | Function.uncurry (openLoopConstraintEval A B x₀ G η i) p ≤ 0} := by
    ext p; simp [S, Function.uncurry]
  have hS_meas : MeasurableSet S :=
    hS_eq ▸ MeasurableSet.iInter fun i ↦ (hg_meas i) measurableSet_Iic
  have hS_conv : Convex ℝ S :=
    hS_eq ▸ convex_iInter fun i ↦ by simpa only [Set.mem_univ, true_and] using hg_qconv i 0
  have hPL : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 →
      ((volume : Measure (EuclideanSpace ℝ (Fin N × Fin n))).withDensity ρ).HasPrekopaLeindler
        θ := fun _ hθ₀ hθ₁ ↦
    (TauCeti.hasPrekopaLeindler_volume (EuclideanSpace ℝ (Fin N × Fin n)) hθ₀ hθ₁).withDensity
      hθ₀ hθ₁ hρ_meas hρ_lc
  rw [show (fun dBar ↦ P {ω | ∀ i, openLoopConstraintEval A B x₀ G η i dBar (wBar ω) ≤ 0}) =
      fun dBar ↦ (volume.withDensity ρ) (Prod.mk dBar ⁻¹' S) from
    funext fun dBar ↦ hw.measure_eq (measurable_prodMk_left hS_meas)]
  exact hS_conv.logConcave_measure_preimage_prodMk hPL hS_meas

/-- Under the hypotheses of `logConcave_openLoopSatisfactionMeasure` and `[IsProbabilityMeasure P]`,
`openLoopChanceFeasibleSet A B x₀ G η P wBar α` is convex for every `α : ℝ`. -/
theorem convex_openLoopChanceFeasibleSet {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (wBar : Ω → EuclideanSpace ℝ (Fin N × Fin n)) (α : ℝ)
    {ρ : EuclideanSpace ℝ (Fin N × Fin n) → ℝ≥0∞}
    (hw : HasLaw wBar (volume.withDensity ρ) P) (hρ_meas : Measurable ρ)
    (hρ_lc : TauCeti.LogConcave ρ)
    (hg_meas : ∀ i, Measurable (Function.uncurry (openLoopConstraintEval A B x₀ G η i)))
    (hg_qconv : ∀ i, QuasiconvexOn ℝ Set.univ
      (Function.uncurry (openLoopConstraintEval A B x₀ G η i))) :
    Convex ℝ (openLoopChanceFeasibleSet A B x₀ G η P wBar α) := by
  have hlc := logConcave_openLoopSatisfactionMeasure A B x₀ G η P wBar hw hρ_meas hρ_lc
    hg_meas hg_qconv
  rw [show openLoopChanceFeasibleSet A B x₀ G η P wBar α =
      {dBar | ENNReal.ofReal (1 - α) ≤
        P {ω | ∀ i, openLoopConstraintEval A B x₀ G η i dBar (wBar ω) ≤ 0}} by
    ext dBar; simp only [mem_openLoopChanceFeasibleSet, openLoopSatisfactionProb_def,
      Set.mem_ofPred_eq, Measure.real]
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top P _)).symm]
  exact hlc.convex_ge (ENNReal.ofReal (1 - α))

/-- Under convex objective `V` with integrable closed-loop expectations on
`causalPolicySubspace N m n`, a causal fixed gain `G`, and the log-concavity and quasiconvexity
hypotheses of `logConcave_openLoopSatisfactionMeasure`, the fixed-gain expected cost is convex on
`openLoopChanceFeasibleSet A B x₀ G η P wBar α`. -/
theorem convexOn_expectedCost_openLoopChanceFeasibleSet {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (hG : IsStrictlyBlockLowerTriangular G)
    (wBar : Ω → EuclideanSpace ℝ (Fin N × Fin n)) (α : ℝ)
    {ρ : EuclideanSpace ℝ (Fin N × Fin n) → ℝ≥0∞}
    (hw : HasLaw wBar (volume.withDensity ρ) P) (hρ_meas : Measurable ρ)
    (hρ_lc : TauCeti.LogConcave ρ)
    (hg_meas : ∀ i, Measurable (Function.uncurry (openLoopConstraintEval A B x₀ G η i)))
    (hg_qconv : ∀ i, QuasiconvexOn ℝ Set.univ
      (Function.uncurry (openLoopConstraintEval A B x₀ G η i)))
    {V : EuclideanSpace ℝ ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m)) → ℝ}
    (hV_conv : ConvexOn ℝ Set.univ V)
    (hV_int : ∀ θ ∈ causalPolicySubspace N m n,
      Integrable (fun ω ↦ V (closedLoopJoint A B x₀ θ (wBar ω))) P) :
    ConvexOn ℝ (openLoopChanceFeasibleSet A B x₀ G η P wBar α)
      (fun dBar ↦ ∫ ω, V (closedLoopJoint A B x₀ (G, dBar) (wBar ω)) ∂P) := by
  let g : EuclideanSpace ℝ (Fin N × Fin m) →ᵃ[ℝ]
      (Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m)) :=
    { toFun := fun dBar ↦ (G, dBar)
      linear := LinearMap.inr ℝ (Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ)
        (EuclideanSpace ℝ (Fin N × Fin m))
      map_vadd' := fun _ _ ↦ by ext <;> simp [vadd_eq_add] }
  exact ((convexOn_expectedCost_of_convex P A B x₀ wBar hV_conv hV_int).comp_affineMap g).subset
    (fun _ _ ↦ mem_causalPolicySubspace.mpr hG)
    (convex_openLoopChanceFeasibleSet A B x₀ G η P wBar α hw hρ_meas hρ_lc hg_meas hg_qconv)

end FixedFeedback

/-! ### Section 3.2 & 3.2.1: Polytopic constraints and constraint separation (Proposition 6) -/

section PolytopicSeparation

section PolytopicDefs

variable {N m n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
  (x₀ : EuclideanSpace ℝ (Fin n)) (Tx : Matrix (Fin r) (Fin (N + 1) × Fin n) ℝ)
  (Tu : Matrix (Fin r) (Fin N × Fin m) ℝ) (y : EuclideanSpace ℝ (Fin r))

/-- Polytopic constraint function $\eta(\bar{x}, \bar{u}) = T^x \bar{x} + T^u \bar{u} - y$
evaluated on a joint stacked vector `z = [x̄; ū]`. -/
def polytopicConstraint (z : EuclideanSpace ℝ ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m))) :
    EuclideanSpace ℝ (Fin r) :=
  Tx.toEuclideanLin (WithLp.toLp 2 fun p ↦ z (Sum.inl p)) +
    Tu.toEuclideanLin (WithLp.toLp 2 fun q ↦ z (Sum.inr q)) - y

/-- Definitional formula for `polytopicConstraint`. -/
theorem polytopicConstraint_def (z : EuclideanSpace ℝ ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m))) :
    polytopicConstraint Tx Tu y z =
      Tx.toEuclideanLin (WithLp.toLp 2 fun p ↦ z (Sum.inl p)) +
        Tu.toEuclideanLin (WithLp.toLp 2 fun q ↦ z (Sum.inr q)) - y := rfl

/-- Evaluation of `polytopicConstraint` on `stackJoint xBar uBar`. -/
@[simp, grind =]
theorem polytopicConstraint_stackJoint
    (xBar : EuclideanSpace ℝ (Fin (N + 1) × Fin n)) (uBar : EuclideanSpace ℝ (Fin N × Fin m)) :
    polytopicConstraint Tx Tu y (stackJoint xBar uBar) =
      Tx.toEuclideanLin xBar + Tu.toEuclideanLin uBar - y := by
  rw [polytopicConstraint_def,
    show (WithLp.toLp 2 fun p ↦ stackJoint xBar uBar (Sum.inl p)) = xBar from
      by ext p; exact stackJoint_inl xBar uBar p,
    show (WithLp.toLp 2 fun q ↦ stackJoint xBar uBar (Sum.inr q)) = uBar from
      by ext q; exact stackJoint_inr xBar uBar q]

/-- Continuity of `z ↦ polytopicConstraint Tx Tu y z`. -/
theorem continuous_polytopicConstraint : Continuous (polytopicConstraint Tx Tu y) := by
  rw [funext (polytopicConstraint_def Tx Tu y)]
  refine ((Tx.toEuclideanLin.continuous_of_finiteDimensional.comp ?_).add
    (Tu.toEuclideanLin.continuous_of_finiteDimensional.comp ?_)).sub continuous_const
  · exact (PiLp.continuous_toLp 2 _).comp (continuous_pi
      (f := fun (z : EuclideanSpace ℝ ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m))) p ↦
        z (Sum.inl p)) fun p ↦ PiLp.continuous_apply 2 _ (Sum.inl p))
  · exact (PiLp.continuous_toLp 2 _).comp (continuous_pi
      (f := fun (z : EuclideanSpace ℝ ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m))) q ↦
        z (Sum.inr q)) fun q ↦ PiLp.continuous_apply 2 _ (Sum.inr q))

/-- Measurability of `z ↦ polytopicConstraint Tx Tu y z`. -/
@[fun_prop]
theorem measurable_polytopicConstraint : Measurable (polytopicConstraint Tx Tu y) :=
  (continuous_polytopicConstraint Tx Tu y).measurable

/-- Closed-loop polytopic offset vector
$h_\theta = (T^x \bar{A} x_0 - y) + (T^x \bar{B} + T^u) \bar{d}$. -/
def polytopicOffset (dBar : EuclideanSpace ℝ (Fin N × Fin m)) : EuclideanSpace ℝ (Fin r) :=
  (Tx.toEuclideanLin ((stackStateInitMat A N).toEuclideanLin x₀) - y) +
    (Tx * stackControlMat A B N + Tu).toEuclideanLin dBar

/-- Definitional formula for `polytopicOffset`. -/
theorem polytopicOffset_def (dBar : EuclideanSpace ℝ (Fin N × Fin m)) :
    polytopicOffset A B x₀ Tx Tu y dBar =
      (Tx.toEuclideanLin ((stackStateInitMat A N).toEuclideanLin x₀) - y) +
        (Tx * stackControlMat A B N + Tu).toEuclideanLin dBar := rfl

/-- Closed-loop polytopic noise matrix
$P_\theta = T^x \bar{D} + (T^x \bar{B} + T^u) \bar{G}$. -/
def polytopicNoiseMat (G : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ) :
    Matrix (Fin r) (Fin N × Fin n) ℝ :=
  Tx * stackNoiseMat A N + (Tx * stackControlMat A B N + Tu) * G

/-- Definitional formula for `polytopicNoiseMat`. -/
theorem polytopicNoiseMat_def (G : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ) :
    polytopicNoiseMat A B Tx Tu G =
      Tx * stackNoiseMat A N + (Tx * stackControlMat A B N + Tu) * G := rfl

/-- The `i`-th row $P_{i,\theta}$ of `polytopicNoiseMat A B Tx Tu G` as a column vector in
`EuclideanSpace ℝ (Fin N × Fin n)`. -/
def polytopicNoiseRow (G : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ) (i : Fin r) :
    EuclideanSpace ℝ (Fin N × Fin n) :=
  WithLp.toLp 2 fun j ↦ polytopicNoiseMat A B Tx Tu G i j

/-- Definitional formula for `polytopicNoiseRow`. -/
theorem polytopicNoiseRow_def (G : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ) (i : Fin r) :
    polytopicNoiseRow A B Tx Tu G i =
      WithLp.toLp 2 fun j ↦ polytopicNoiseMat A B Tx Tu G i j := rfl

/-- Coordinate evaluation of `polytopicNoiseRow`. -/
@[simp, grind =]
lemma polytopicNoiseRow_apply (G : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ) (i : Fin r)
    (j : Fin N × Fin n) : polytopicNoiseRow A B Tx Tu G i j = polytopicNoiseMat A B Tx Tu G i j :=
  rfl

private lemma inner_polytopicNoiseRow (G : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ) (i : Fin r)
    (wBar : EuclideanSpace ℝ (Fin N × Fin n)) :
    ⟪polytopicNoiseRow A B Tx Tu G i, wBar⟫ =
      (polytopicNoiseMat A B Tx Tu G).toEuclideanLin wBar i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, polytopicNoiseRow_apply,
    toEuclideanLin_eval]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma transpose_noiseMat_single (G : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ) (i : Fin r) :
    (polytopicNoiseMat A B Tx Tu G)ᵀ.toEuclideanLin (EuclideanSpace.single i (1 : ℝ)) =
      polytopicNoiseRow A B Tx Tu G i := by
  ext j; simp [toEuclideanLin_eval, EuclideanSpace.single]

/-- Affine decomposition $\eta(\bar{x}_\theta, \bar{u}_\theta) = h_\theta + P_\theta \bar{w}$
for polytopic closed-loop constraints. -/
theorem polytopicConstraint_closedLoopJoint
    (θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m))
    (wBar : EuclideanSpace ℝ (Fin N × Fin n)) :
    polytopicConstraint Tx Tu y (closedLoopJoint A B x₀ θ wBar) =
      polytopicOffset A B x₀ Tx Tu y θ.2 +
        (polytopicNoiseMat A B Tx Tu θ.1).toEuclideanLin wBar := by
  rw [closedLoopJoint_def, polytopicConstraint_stackJoint, closedLoopState_def,
    closedLoopControl_def, polytopicOffset_def, polytopicNoiseMat_def]
  simp only [map_add, LinearMap.add_apply, toEuclideanLin_mul_apply]; abel

end PolytopicDefs

/-- Standard normal quantile scale factor $\beta(\alpha) = \sqrt{2}\,\mathrm{erf}^{-1}(1 - 2\alpha)$
for scalar chance-constraint separation. -/
def polytopicSepScale (α : ℝ) : ℝ := √2 * Real.erfInv (1 - 2 * α)

/-- Definitional formula for `polytopicSepScale`. -/
theorem polytopicSepScale_def (α : ℝ) :
    polytopicSepScale α = √2 * Real.erfInv (1 - 2 * α) := rfl

/-- Nonnegativity of `polytopicSepScale α` for `α ≤ 1 / 2`. -/
theorem polytopicSepScale_nonneg_of_le_half {α : ℝ} (hα : α ≤ 1 / 2) :
    0 ≤ polytopicSepScale α := by
  rw [polytopicSepScale_def]; refine mul_nonneg (Real.sqrt_nonneg 2) ?_
  by_cases h0 : 0 < α
  · by_cases hhalf : α = 1 / 2
    · subst hhalf; norm_num
    · have hlt : α < 1 / 2 := lt_of_le_of_ne hα hhalf
      exact (Real.erfInv_pos_iff.mpr ⟨by linarith, by linarith⟩).le
  · rw [Real.erfInv_of_one_le (by linarith)]

/-- Strict negativity of `polytopicSepScale α` when `1 / 2 < α < 1`. -/
theorem polytopicSepScale_neg_of_gt_half {α : ℝ} (h1 : 1 / 2 < α) (h2 : α < 1) :
    polytopicSepScale α < 0 := by
  rw [polytopicSepScale_def]; refine mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr zero_lt_two) ?_
  have hpos : 0 < Real.erfInv (2 * α - 1) := Real.erfInv_pos_iff.mpr ⟨by linarith, by linarith⟩
  rw [show 1 - 2 * α = -(2 * α - 1) by ring, Real.erfInv_neg]; linarith

section PolytopicTheorems

variable {N m n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
  (x₀ : EuclideanSpace ℝ (Fin n)) (Tx : Matrix (Fin r) (Fin (N + 1) × Fin n) ℝ)
  (Tu : Matrix (Fin r) (Fin N × Fin m) ℝ) (y : EuclideanSpace ℝ (Fin r))
  (SigmaBar : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)

/-- General second-order cone feasible set
$\{\theta \in \Theta \mid \forall i,\,
h_{i,\theta} + \beta_i \|\bar{\Sigma}^{1/2} P_{i,\theta}\| \le 0\}$
for polytopic chance constraints. -/
def polytopicSOCPFeasibleSet (β : Fin r → ℝ) :
    Set (Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m)) :=
  {θ ∈ causalPolicySubspace N m n |
    ∀ i : Fin r,
      polytopicOffset A B x₀ Tx Tu y θ.2 i +
        β i * ‖(CFC.sqrt SigmaBar).toEuclideanLin (polytopicNoiseRow A B Tx Tu θ.1 i)‖ ≤ 0}

/-- Membership characterization of `polytopicSOCPFeasibleSet`. -/
@[simp, grind =]
theorem mem_polytopicSOCPFeasibleSet (β : Fin r → ℝ)
    (θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m)) :
    θ ∈ polytopicSOCPFeasibleSet A B x₀ Tx Tu y SigmaBar β ↔
      θ ∈ causalPolicySubspace N m n ∧
        ∀ i : Fin r, polytopicOffset A B x₀ Tx Tu y θ.2 i +
          β i * ‖(CFC.sqrt SigmaBar).toEuclideanLin (polytopicNoiseRow A B Tx Tu θ.1 i)‖ ≤ 0 :=
  Iff.rfl

/-- Separated second-order cone feasible set with scale coefficients
$\beta_i = \sqrt{2}\,\mathrm{erf}^{-1}(1 - 2\alpha_i)$. -/
def polytopicSepFeasibleSet (αᵢ : Fin r → ℝ) :
    Set (Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m)) :=
  polytopicSOCPFeasibleSet A B x₀ Tx Tu y SigmaBar (fun i ↦ polytopicSepScale (αᵢ i))

/-- Membership characterization of `polytopicSepFeasibleSet`. -/
@[simp, grind =]
theorem mem_polytopicSepFeasibleSet (αᵢ : Fin r → ℝ)
    (θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m)) :
    θ ∈ polytopicSepFeasibleSet A B x₀ Tx Tu y SigmaBar αᵢ ↔
      θ ∈ causalPolicySubspace N m n ∧
        ∀ i : Fin r, polytopicOffset A B x₀ Tx Tu y θ.2 i + polytopicSepScale (αᵢ i) *
          ‖(CFC.sqrt SigmaBar).toEuclideanLin (polytopicNoiseRow A B Tx Tu θ.1 i)‖ ≤ 0 :=
  Iff.rfl

private def polytopicOffsetEntryAffine (i : Fin r) :
    (Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m)) →ᵃ[ℝ] ℝ where
  toFun θ := polytopicOffset A B x₀ Tx Tu y θ.2 i
  linear :=
    { toFun := fun v ↦ (Tx * stackControlMat A B N + Tu).toEuclideanLin v.2 i
      map_add' := fun _ _ ↦ by simp only [Prod.snd_add, map_add, PiLp.add_apply]
      map_smul' := fun _ _ ↦ by
        simp only [Prod.smul_snd, map_smul, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply] }
  map_vadd' p v := by
    change polytopicOffset A B x₀ Tx Tu y (v.2 + p.2) i =
      (Tx * stackControlMat A B N + Tu).toEuclideanLin v.2 i +
        polytopicOffset A B x₀ Tx Tu y p.2 i
    rw [polytopicOffset_def, polytopicOffset_def, map_add, PiLp.add_apply, PiLp.add_apply,
      PiLp.add_apply]; ring

private def polytopicNoiseRowSqrtAffine (i : Fin r) :
    (Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m)) →ᵃ[ℝ]
      EuclideanSpace ℝ (Fin N × Fin n) where
  toFun θ := (CFC.sqrt SigmaBar).toEuclideanLin (polytopicNoiseRow A B Tx Tu θ.1 i)
  linear :=
    { toFun := fun v ↦ (CFC.sqrt SigmaBar).toEuclideanLin
        (WithLp.toLp 2 fun j ↦ ((Tx * stackControlMat A B N + Tu) * v.1) i j)
      map_add' := fun v₁ v₂ ↦ by
        simp only [Prod.fst_add, ← map_add]
        exact congrArg (CFC.sqrt SigmaBar).toEuclideanLin (by ext j; simp [Matrix.mul_add])
      map_smul' := fun c v ↦ by
        simp only [Prod.smul_fst, RingHom.id_apply, ← map_smul]
        exact congrArg (CFC.sqrt SigmaBar).toEuclideanLin (by ext j; simp [Matrix.mul_smul]) }
  map_vadd' p v := by
    simp only [vadd_eq_add, Prod.fst_add, LinearMap.coe_mk, AddHom.coe_mk, ← map_add]
    exact congrArg (CFC.sqrt SigmaBar).toEuclideanLin
      (by ext j; simp [polytopicNoiseMat_def, Matrix.mul_add]; ring)

/-- Convexity of `polytopicSOCPFeasibleSet` whenever every scale weight `β i` is nonnegative. -/
theorem convex_polytopicSOCPFeasibleSet {β : Fin r → ℝ} (hβ : ∀ i, 0 ≤ β i) :
    Convex ℝ (polytopicSOCPFeasibleSet A B x₀ Tx Tu y SigmaBar β) := by
  have hset : polytopicSOCPFeasibleSet A B x₀ Tx Tu y SigmaBar β =
      (causalPolicySubspace N m n :
        Set (Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m))) ∩
        ⋂ i : Fin r, {θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ ×
          EuclideanSpace ℝ (Fin N × Fin m) |
          polytopicOffset A B x₀ Tx Tu y θ.2 i +
            β i *
              ‖(CFC.sqrt SigmaBar).toEuclideanLin (polytopicNoiseRow A B Tx Tu θ.1 i)‖ ≤ 0} := by
    ext θ; simp only [mem_polytopicSOCPFeasibleSet, Set.mem_inter_iff, SetLike.mem_coe,
      Set.mem_iInter, Set.mem_ofPred_eq]
  rw [hset]; refine (convex_causalPolicySubspace N m n).inter (convex_iInter fun i ↦ ?_)
  have h1 : ConvexOn ℝ Set.univ (fun θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ ×
      EuclideanSpace ℝ (Fin N × Fin m) ↦ polytopicOffset A B x₀ Tx Tu y θ.2 i) :=
    (convexOn_id convex_univ).comp_affineMap (polytopicOffsetEntryAffine A B x₀ Tx Tu y i)
  have h2 : ConvexOn ℝ Set.univ (fun θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ ×
      EuclideanSpace ℝ (Fin N × Fin m) ↦
        β i * ‖(CFC.sqrt SigmaBar).toEuclideanLin (polytopicNoiseRow A B Tx Tu θ.1 i)‖) :=
    ((convexOn_norm convex_univ).comp_affineMap
      (polytopicNoiseRowSqrtAffine A B Tx Tu SigmaBar i)).smul (hβ i)
  simpa only [Set.mem_univ, true_and, Pi.add_apply] using (h1.add h2).convex_le 0

/-- Under `SigmaBar.PosDef`, `wBar ~ N(0, SigmaBar)`, and `αᵢ ∈ (0, 1)`, the single-row
chance constraint
`1 - αᵢ ≤ P.real {ω | polytopicConstraint Tx Tu y (closedLoopJoint A B x₀ θ (wBar ω)) i ≤ 0}`
is equivalent to $h_{i,\theta} + \beta_i \|\bar{\Sigma}^{1/2} P_{i,\theta}\| \le 0$ with
$\beta_i = \sqrt{2}\,\mathrm{erf}^{-1}(1 - 2\alpha_i)$, including when $P_{i,\theta} = 0$. -/
theorem polytopic_single_chanceConstraint_iff_socp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hSigma : SigmaBar.PosDef) {wBar : Ω → EuclideanSpace ℝ (Fin N × Fin n)}
    (hw : HasLaw wBar (multivariateGaussian 0 SigmaBar) P)
    (θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m))
    (i : Fin r) {αᵢ : ℝ} (hα : αᵢ ∈ Set.Ioo 0 1) :
    1 - αᵢ ≤
        P.real {ω | polytopicConstraint Tx Tu y (closedLoopJoint A B x₀ θ (wBar ω)) i ≤ 0} ↔
      polytopicOffset A B x₀ Tx Tu y θ.2 i + polytopicSepScale αᵢ *
        ‖(CFC.sqrt SigmaBar).toEuclideanLin (polytopicNoiseRow A B Tx Tu θ.1 i)‖ ≤ 0 := by
  let hᵢ := polytopicOffset A B x₀ Tx Tu y θ.2 i
  let pᵢ := polytopicNoiseRow A B Tx Tu θ.1 i
  have hevent :
      {ω | polytopicConstraint Tx Tu y (closedLoopJoint A B x₀ θ (wBar ω)) i ≤ 0} =
        {ω | ⟪pᵢ, wBar ω⟫ ≤ -hᵢ} := by
    ext ω; simp only [Set.mem_ofPred_eq, polytopicConstraint_closedLoopJoint, PiLp.add_apply,
      ← inner_polytopicNoiseRow A B Tx Tu θ.1 i (wBar ω)]
    change hᵢ + ⟪pᵢ, wBar ω⟫ ≤ 0 ↔ ⟪pᵢ, wBar ω⟫ ≤ -hᵢ
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hmeas_p : Measurable (fun x : EuclideanSpace ℝ (Fin N × Fin n) ↦ ⟪pᵢ, x⟫) :=
    (continuous_const.inner continuous_id).measurable
  have hprob : P.real {ω | polytopicConstraint Tx Tu y (closedLoopJoint A B x₀ θ (wBar ω)) i ≤ 0} =
      cdf ((multivariateGaussian 0 SigmaBar).map (fun x ↦ ⟪pᵢ, x⟫)) (-hᵢ) := by
    rw [hevent, hw.measureReal_eq (measurableSet_le hmeas_p measurable_const), cdf_eq_real,
      map_measureReal_apply hmeas_p measurableSet_Iic]; rfl
  have hu : 1 - αᵢ ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  have hq : ((multivariateGaussian 0 SigmaBar).map (fun x ↦ ⟪pᵢ, x⟫)).quantile (1 - αᵢ) =
      polytopicSepScale αᵢ * ‖(CFC.sqrt SigmaBar).toEuclideanLin pᵢ‖ := by
    rw [EuclideanSpace.quantile_map_inner_multivariateGaussian 0 pᵢ hSigma.posSemidef hu,
      inner_zero_right, zero_add, sqrt_inner_eq_norm_cfcSqrt hSigma.posSemidef pᵢ,
      quantile_gaussianReal_zero_one hu, polytopicSepScale_def,
      show 2 * (1 - αᵢ) - 1 = 1 - 2 * αᵢ by ring]; ring
  rw [hprob, ← Measure.quantile_le_iff _ hu.1 hu.2, hq]
  change polytopicSepScale αᵢ * ‖(CFC.sqrt SigmaBar).toEuclideanLin pᵢ‖ ≤ -hᵢ ↔
    hᵢ + polytopicSepScale αᵢ * ‖(CFC.sqrt SigmaBar).toEuclideanLin pᵢ‖ ≤ 0
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- If `SigmaBar.PosDef`, `wBar ~ N(0, SigmaBar)`, $\sum_{i=1}^r \alpha_i = \alpha$ with
$\alpha_i \in (0, 1)$, and `θ` satisfies all separated second-order cone constraints, then `θ`
satisfies $\mathbb{P}(\eta(\bar{x}_\theta, \bar{u}_\theta) \le 0) \ge 1 - \alpha$. -/
theorem chanceConstraint_polytopic_of_sepSOCP {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (hSigma : SigmaBar.PosDef)
    {wBar : Ω → EuclideanSpace ℝ (Fin N × Fin n)}
    (hw : HasLaw wBar (multivariateGaussian 0 SigmaBar) P)
    (θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m))
    {α : ℝ} {αᵢ : Fin r → ℝ} (hαᵢ : ∀ i, αᵢ i ∈ Set.Ioo 0 1) (hsum : ∑ i, αᵢ i = α)
    (hsocp : ∀ i : Fin r, polytopicOffset A B x₀ Tx Tu y θ.2 i + polytopicSepScale (αᵢ i) *
      ‖(CFC.sqrt SigmaBar).toEuclideanLin (polytopicNoiseRow A B Tx Tu θ.1 i)‖ ≤ 0) :
    1 - α ≤
      P.real {ω | ∀ i, polytopicConstraint Tx Tu y (closedLoopJoint A B x₀ θ (wBar ω)) i ≤ 0} := by
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin N × Fin n)) SigmaBar
  let E : Fin r → Set (EuclideanSpace ℝ (Fin N × Fin n)) := fun i ↦
    {w | polytopicConstraint Tx Tu y (closedLoopJoint A B x₀ θ w) i ≤ 0}
  have hE_meas : ∀ i, MeasurableSet (E i) := fun i ↦
    measurableSet_le ((PiLp.continuous_apply 2 _ i).measurable.comp
      ((measurable_polytopicConstraint Tx Tu y).comp
        (measurable_closedLoopJoint_noise A B x₀ θ))) measurable_const
  have hInter_meas : MeasurableSet (⋂ i, E i) := MeasurableSet.iInter hE_meas
  have hP_joint : P.real {ω | ∀ i, polytopicConstraint Tx Tu y
        (closedLoopJoint A B x₀ θ (wBar ω)) i ≤ 0} = μ.real (⋂ i, E i) := by
    rw [show {ω | ∀ i, polytopicConstraint Tx Tu y (closedLoopJoint A B x₀ θ (wBar ω)) i ≤ 0} =
        {ω | wBar ω ∈ ⋂ i, E i} by ext ω; simp [E]]
    exact hw.measureReal_eq hInter_meas
  have hE_compl (i : Fin r) : μ.real (E i)ᶜ ≤ αᵢ i := by
    have hrow := (polytopic_single_chanceConstraint_iff_socp A B x₀ Tx Tu y SigmaBar hSigma hw θ i
      (hαᵢ i)).mpr (hsocp i)
    rw [hw.measureReal_eq (hE_meas i)] at hrow
    rw [probReal_compl_eq_one_sub (hE_meas i)]; linarith
  have hunion : μ.real (⋂ i, E i)ᶜ ≤ α := by
    rw [Set.compl_iInter E]
    calc μ.real (⋃ i, (E i)ᶜ) ≤ ∑ i, μ.real (E i)ᶜ := measureReal_iUnion_fintype_le _
      _ ≤ ∑ i, αᵢ i := Finset.sum_le_sum fun i _ ↦ hE_compl i
      _ = α := hsum
  rw [hP_joint]; rw [probReal_compl_eq_one_sub hInter_meas] at hunion; linarith

/-- When `∀ i, αᵢ i ≤ 1 / 2` (so every scale factor $\beta_i \ge 0$),
`polytopicSepFeasibleSet A B x₀ Tx Tu y SigmaBar αᵢ` is convex. -/
theorem convex_polytopicSepFeasibleSet {αᵢ : Fin r → ℝ} (hα : ∀ i, αᵢ i ≤ 1 / 2) :
    Convex ℝ (polytopicSepFeasibleSet A B x₀ Tx Tu y SigmaBar αᵢ) :=
  convex_polytopicSOCPFeasibleSet A B x₀ Tx Tu y SigmaBar
    (fun i ↦ polytopicSepScale_nonneg_of_le_half (hα i))

/-- When `V` is convex on the joint trajectory space, integrable along closed-loop trajectories
on `causalPolicySubspace N m n`, and `∀ i, αᵢ i ≤ 1 / 2`, the expected cost is convex on
`polytopicSepFeasibleSet A B x₀ Tx Tu y SigmaBar αᵢ`. -/
theorem convexOn_expectedCost_polytopicSepFeasibleSet {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {αᵢ : Fin r → ℝ} (hα : ∀ i, αᵢ i ≤ 1 / 2)
    (wBar : Ω → EuclideanSpace ℝ (Fin N × Fin n))
    {V : EuclideanSpace ℝ ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m)) → ℝ}
    (hV_conv : ConvexOn ℝ Set.univ V)
    (hV_int : ∀ θ ∈ causalPolicySubspace N m n,
      Integrable (fun ω ↦ V (closedLoopJoint A B x₀ θ (wBar ω))) P) :
    ConvexOn ℝ (polytopicSepFeasibleSet A B x₀ Tx Tu y SigmaBar αᵢ)
      (fun θ ↦ ∫ ω, V (closedLoopJoint A B x₀ θ (wBar ω)) ∂P) :=
  (convexOn_expectedCost_of_convex P A B x₀ wBar hV_conv hV_int).subset
    (fun _ hθ ↦ hθ.1) (convex_polytopicSepFeasibleSet A B x₀ Tx Tu y SigmaBar hα)

end PolytopicTheorems

/-- Counterexample witness showing non-convexity for `α₁ > 1 / 2`: there exist linear dynamics,
positive-definite covariance `SigmaBar = 1` (`N = 2, n = 1, m = 1, r = 1`), and risk level
`α₁ = 3 / 4 ∈ (0, 1)` for which `polytopicSepFeasibleSet` is not convex. -/
theorem not_convex_polytopicSepFeasibleSet_of_gt_half :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 1) ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 1)) (Tx : Matrix (Fin 1) (Fin 3 × Fin 1) ℝ)
      (Tu : Matrix (Fin 1) (Fin 2 × Fin 1) ℝ) (y : EuclideanSpace ℝ (Fin 1))
      (SigmaBar : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ) (αᵢ : Fin 1 → ℝ),
      SigmaBar = 1 ∧ SigmaBar.PosDef ∧ αᵢ 0 = 3 / 4 ∧ αᵢ 0 ∈ Set.Ioo (0 : ℝ) 1 ∧
        ¬ Convex ℝ (polytopicSepFeasibleSet A B x₀ Tx Tu y SigmaBar αᵢ) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1; let B : Matrix (Fin 1) (Fin 1) ℝ := 1
  let x₀ : EuclideanSpace ℝ (Fin 1) := 0; let Tx : Matrix (Fin 1) (Fin 3 × Fin 1) ℝ := 0
  let Tu : Matrix (Fin 1) (Fin 2 × Fin 1) ℝ :=
    Matrix.of fun _ (k, _) ↦ if k.val = 1 then 1 else 0
  let y : EuclideanSpace ℝ (Fin 1) := 0
  let SigmaBar : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ := 1
  let αᵢ : Fin 1 → ℝ := fun _ ↦ 3 / 4
  refine ⟨A, B, x₀, Tx, Tu, y, SigmaBar, αᵢ, rfl, Matrix.PosDef.one, rfl,
    ⟨by norm_num, by norm_num⟩, fun hconv ↦ ?_⟩
  let β : ℝ := polytopicSepScale (αᵢ 0)
  have hβ_neg : β < 0 := polytopicSepScale_neg_of_gt_half (by norm_num [αᵢ]) (by norm_num [αᵢ])
  let G₁ : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ :=
    Matrix.of fun p q ↦ if p.1.val = 1 ∧ q.1.val = 0 then 1 else 0
  have hG₁ : IsStrictlyBlockLowerTriangular G₁ := by
    rw [isStrictlyBlockLowerTriangular_def]; intro t i hti j₁ j₂
    have hnot : ¬ (t.val = 1 ∧ i.val = 0) := by omega
    dsimp only [G₁]; rw [Matrix.of_apply, ite_eq_right hnot]
  have hG₂ : IsStrictlyBlockLowerTriangular (-G₁) := by
    simpa only [← mem_causalGainSubmodule] using (causalGainSubmodule 2 1 1).neg_mem hG₁
  let d : EuclideanSpace ℝ (Fin 2 × Fin 1) :=
    WithLp.toLp 2 fun (k, _) ↦ if k.val = 1 then -β else 0
  have hoff : polytopicOffset A B x₀ Tx Tu y d 0 = -β := by
    rw [polytopicOffset_def]; simp [Tx, y, Tu, d, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hp1 : polytopicNoiseRow A B Tx Tu G₁ 0 =
      EuclideanSpace.single ((0 : Fin 2), (0 : Fin 1)) 1 := by
    ext ⟨k, j⟩; fin_cases j; fin_cases k <;> simp [polytopicNoiseMat_def, Tx, Tu, G₁,
      Matrix.mul_apply, Fintype.sum_prod_type, EuclideanSpace.single]
  have hnorm₁ : ‖(CFC.sqrt SigmaBar).toEuclideanLin (polytopicNoiseRow A B Tx Tu G₁ 0)‖ = 1 := by
    rw [show CFC.sqrt SigmaBar = 1 by simp [SigmaBar], hp1]; simp
  have hnorm₂ :
      ‖(CFC.sqrt SigmaBar).toEuclideanLin (polytopicNoiseRow A B Tx Tu (-G₁) 0)‖ = 1 := by
    have hp2 : polytopicNoiseRow A B Tx Tu (-G₁) 0 = -(polytopicNoiseRow A B Tx Tu G₁ 0) := by
      ext ⟨k, j⟩; simp [polytopicNoiseMat_def, Tx]
    rw [hp2, map_neg, norm_neg, hnorm₁]
  have hmem₁ : (G₁, d) ∈ polytopicSepFeasibleSet A B x₀ Tx Tu y SigmaBar αᵢ := by
    refine ⟨mem_causalPolicySubspace.mpr hG₁, fun i ↦ ?_⟩; fin_cases i
    change polytopicOffset A B x₀ Tx Tu y d 0 +
      β * ‖(CFC.sqrt SigmaBar).toEuclideanLin (polytopicNoiseRow A B Tx Tu G₁ 0)‖ ≤ 0
    rw [hoff, hnorm₁]; linarith
  have hmem₂ : (-G₁, d) ∈ polytopicSepFeasibleSet A B x₀ Tx Tu y SigmaBar αᵢ := by
    refine ⟨mem_causalPolicySubspace.mpr hG₂, fun i ↦ ?_⟩; fin_cases i
    change polytopicOffset A B x₀ Tx Tu y d 0 +
      β * ‖(CFC.sqrt SigmaBar).toEuclideanLin (polytopicNoiseRow A B Tx Tu (-G₁) 0)‖ ≤ 0
    rw [hoff, hnorm₂]; linarith
  have hmid := (hconv hmem₁ hmem₂ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).2 0
  have hmid_G : ((1 / 2 : ℝ) • (G₁, d) + (1 / 2 : ℝ) • (-G₁, d)).1 = 0 := by ext p q; simp
  have hmid_d : ((1 / 2 : ℝ) • (G₁, d) + (1 / 2 : ℝ) • (-G₁, d)).2 = d := by
    ext p
    simp only [Prod.snd_add, Prod.smul_snd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hnorm0 : ‖(CFC.sqrt SigmaBar).toEuclideanLin (polytopicNoiseRow A B Tx Tu 0 0)‖ = 0 := by
    have hp0 : polytopicNoiseRow A B Tx Tu 0 0 = 0 := by ext j; simp [polytopicNoiseMat_def, Tx]
    rw [hp0, map_zero, norm_zero]
  rw [hmid_G, hmid_d, hnorm0, mul_zero, add_zero, hoff] at hmid; linarith

end PolytopicSeparation

/-! ### Section 3.2.2: Confidence-ellipsoid approximations (Proposition 7) -/

section ConfidenceEllipsoids

/-- Confidence ellipsoid
$\mathcal{E}(h, S, \beta) =
\{\eta \in \mathbb{R}^r : (\eta - h)^\top S^{-1} (\eta - h) \le \beta^2\}$. -/
def confidenceEllipsoid {r : ℕ} (h : EuclideanSpace ℝ (Fin r))
    (S : Matrix (Fin r) (Fin r) ℝ) (β : ℝ) : Set (EuclideanSpace ℝ (Fin r)) :=
  {η | mahalanobisSq h S η ≤ β ^ 2}

/-- Definitional formula for `confidenceEllipsoid`. -/
theorem confidenceEllipsoid_def {r : ℕ} (h : EuclideanSpace ℝ (Fin r))
    (S : Matrix (Fin r) (Fin r) ℝ) (β : ℝ) :
    confidenceEllipsoid h S β = {η | mahalanobisSq h S η ≤ β ^ 2} := rfl

/-- Membership characterization of `confidenceEllipsoid`. -/
@[simp, grind =]
theorem mem_confidenceEllipsoid {r : ℕ} (h : EuclideanSpace ℝ (Fin r))
    (S : Matrix (Fin r) (Fin r) ℝ) (β : ℝ) (η : EuclideanSpace ℝ (Fin r)) :
    η ∈ confidenceEllipsoid h S β ↔ mahalanobisSq h S η ≤ β ^ 2 := Iff.rfl

/-- Chi-squared confidence radius $\beta(\alpha) = \sqrt{F^{-1}(1 - \alpha)}$ for `k` degrees
of freedom and risk level `α`. -/
def chiSqConfidenceRadius (k : ℕ) (α : ℝ) : ℝ :=
  √((chiSquaredMeasure (k : ℝ)).quantile (1 - α))

/-- Definitional formula for `chiSqConfidenceRadius`. -/
theorem chiSqConfidenceRadius_def (k : ℕ) (α : ℝ) :
    chiSqConfidenceRadius k α = √((chiSquaredMeasure (k : ℝ)).quantile (1 - α)) := rfl

/-- Nonnegativity of `chiSqConfidenceRadius`. -/
theorem chiSqConfidenceRadius_nonneg (k : ℕ) (α : ℝ) : 0 ≤ chiSqConfidenceRadius k α :=
  Real.sqrt_nonneg _

/-- Squaring `chiSqConfidenceRadius k α` recovers `(chiSquaredMeasure k).quantile (1 - α)` when
`0 < k` and `α ∈ (0, 1)`. -/
theorem sq_chiSqConfidenceRadius {k : ℕ} (hk : 0 < k) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    chiSqConfidenceRadius k α ^ 2 = (chiSquaredMeasure (k : ℝ)).quantile (1 - α) :=
  Real.sq_sqrt (chiSquaredMeasure_quantile_nonneg hk ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩)

section EllipsoidTheorems

variable {N m n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
  (x₀ : EuclideanSpace ℝ (Fin n)) (Tx : Matrix (Fin r) (Fin (N + 1) × Fin n) ℝ)
  (Tu : Matrix (Fin r) (Fin N × Fin m) ℝ) (y : EuclideanSpace ℝ (Fin r))
  (SigmaBar : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)

/-- Under `SigmaBar.PosDef`, `wBar ~ N(0, SigmaBar)`, `(P_θ * SigmaBar * P_θᵀ).PosDef`,
`0 < r`, and `α ∈ (0, 1)`, containment of
`confidenceEllipsoid h_θ (P_θ * SigmaBar * P_θᵀ) (chiSqConfidenceRadius r α)` in
`{η | ∀ i, η i ≤ 0}` implies
$\mathbb{P}(\eta(\bar{x}_\theta, \bar{u}_\theta) \le 0) \ge 1 - \alpha$. -/
theorem chanceConstraint_polytopic_of_confidenceEllipsoid {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hSigma : SigmaBar.PosDef)
    {wBar : Ω → EuclideanSpace ℝ (Fin N × Fin n)}
    (hw : HasLaw wBar (multivariateGaussian 0 SigmaBar) P)
    (θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m))
    (hSθ : (polytopicNoiseMat A B Tx Tu θ.1 * SigmaBar *
      (polytopicNoiseMat A B Tx Tu θ.1)ᵀ).PosDef)
    (hr : 0 < r) {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (hell : confidenceEllipsoid (polytopicOffset A B x₀ Tx Tu y θ.2)
      (polytopicNoiseMat A B Tx Tu θ.1 * SigmaBar * (polytopicNoiseMat A B Tx Tu θ.1)ᵀ)
      (chiSqConfidenceRadius r α) ⊆ {η | ∀ i, η i ≤ 0}) :
    1 - α ≤
      P.real {ω | ∀ i, polytopicConstraint Tx Tu y (closedLoopJoint A B x₀ θ (wBar ω)) i ≤ 0} := by
  let hθ := polytopicOffset A B x₀ Tx Tu y θ.2; let Pθ := polytopicNoiseMat A B Tx Tu θ.1
  let Sθ := Pθ * SigmaBar * Pθᵀ
  let ηθ : Ω → EuclideanSpace ℝ (Fin r) :=
    fun ω ↦ polytopicConstraint Tx Tu y (closedLoopJoint A B x₀ θ (wBar ω))
  have hη_eq : ηθ = fun ω ↦ Pθ.toEuclideanLin (wBar ω) + hθ := funext fun ω ↦ by
    dsimp only [ηθ, Pθ, hθ]; rw [polytopicConstraint_closedLoopJoint, add_comm]
  have haff : HasLaw (fun w : EuclideanSpace ℝ (Fin N × Fin n) ↦ Pθ.toEuclideanLin w + hθ)
      (multivariateGaussian hθ Sθ) (multivariateGaussian 0 SigmaBar) :=
    ⟨by fun_prop, by
      simpa only [map_zero, zero_add] using
        map_affine_multivariateGaussian 0 hSigma.posSemidef Pθ hθ⟩
  have hlaw_η : HasLaw ηθ (multivariateGaussian hθ Sθ) P := hη_eq ▸ haff.comp hw
  have hprob_ell : P.real {ω | ηθ ω ∈ confidenceEllipsoid hθ Sθ (chiSqConfidenceRadius r α)} =
      1 - α := by
    have hcard : 0 < Fintype.card (Fin r) := by simpa using hr
    dsimp only [confidenceEllipsoid, chiSqConfidenceRadius]
    simpa only [Set.mem_ofPred_eq, Fintype.card_fin] using
      probReal_mahalanobisSq_le_quantile hSθ hlaw_η hcard hα
  change 1 - α ≤ P.real {ω | ∀ i, ηθ ω i ≤ 0}
  exact hprob_ell.ge.trans (measureReal_mono (fun _ hω ↦ hell hω) (measure_ne_top P _))

/-- Under `SigmaBar.PosSemidef`, `(P_θ * SigmaBar * P_θᵀ).PosDef`, and `0 ≤ β`, the ellipsoid
containment `confidenceEllipsoid h_θ (P_θ * SigmaBar * P_θᵀ) β ⊆ {η | ∀ i, η i ≤ 0}` is
equivalent to the second-order cone constraints
$\forall i,\, h_{i,\theta} + \beta \|\bar{\Sigma}^{1/2} P_{i,\theta}\| \le 0$. -/
theorem confidenceEllipsoid_subset_nonpos_iff_socp (hSigma : SigmaBar.PosSemidef)
    (θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m))
    (hSθ : (polytopicNoiseMat A B Tx Tu θ.1 * SigmaBar *
      (polytopicNoiseMat A B Tx Tu θ.1)ᵀ).PosDef)
    {β : ℝ} (hβ : 0 ≤ β) :
    confidenceEllipsoid (polytopicOffset A B x₀ Tx Tu y θ.2)
        (polytopicNoiseMat A B Tx Tu θ.1 * SigmaBar * (polytopicNoiseMat A B Tx Tu θ.1)ᵀ) β ⊆
        {η | ∀ i, η i ≤ 0} ↔
      ∀ i : Fin r, polytopicOffset A B x₀ Tx Tu y θ.2 i +
        β * ‖(CFC.sqrt SigmaBar).toEuclideanLin (polytopicNoiseRow A B Tx Tu θ.1 i)‖ ≤ 0 := by
  let hθ := polytopicOffset A B x₀ Tx Tu y θ.2; let Pθ := polytopicNoiseMat A B Tx Tu θ.1
  let Sθ := Pθ * SigmaBar * Pθᵀ; let R := CFC.sqrt Sθ
  have hnorm_row (i : Fin r) : ‖R.toEuclideanLin (EuclideanSpace.single i (1 : ℝ))‖ =
      ‖(CFC.sqrt SigmaBar).toEuclideanLin (polytopicNoiseRow A B Tx Tu θ.1 i)‖ := by
    have hsq : ‖R.toEuclideanLin (EuclideanSpace.single i (1 : ℝ))‖ ^ 2 =
        ‖(CFC.sqrt SigmaBar).toEuclideanLin (polytopicNoiseRow A B Tx Tu θ.1 i)‖ ^ 2 := by
      rw [norm_cfcSqrt_sq_eq_inner hSθ.posSemidef, norm_cfcSqrt_sq_eq_inner hSigma]
      simp only [Matrix.mul_assoc, toEuclideanLin_mul_apply]
      rw [inner_toEuclideanLin_eq_transpose_inner, transpose_noiseMat_single A B Tx Tu θ.1 i]
    have h1 := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h1
  have hell_iff (η : EuclideanSpace ℝ (Fin r)) : η ∈ confidenceEllipsoid hθ Sθ β ↔
      ∃ u : EuclideanSpace ℝ (Fin r), ‖u‖ ≤ β ∧ η = hθ + R.toEuclideanLin u := by
    rw [mem_confidenceEllipsoid, mahalanobisSq_eq_mahalanobisForm,
      mahalanobisForm_eq_norm_sq_inv_cfcSqrt hSθ, sq_le_sq₀ (norm_nonneg _) hβ]
    refine ⟨fun hle ↦ ⟨R⁻¹.toEuclideanLin (η - hθ), hle, ?_⟩, ?_⟩
    · dsimp only [R]; rw [cfcSqrt_inv_cfcSqrt hSθ]; abel
    · rintro ⟨u, hu, rfl⟩; rw [show hθ + R.toEuclideanLin u - hθ = R.toEuclideanLin u by abel]
      dsimp only [R]; rwa [inv_cfcSqrt_cfcSqrt hSθ]
  have hrow_iff (i : Fin r) :
      (∀ u : EuclideanSpace ℝ (Fin r), ‖u‖ ≤ β →
        hθ i + ⟪R.toEuclideanLin (EuclideanSpace.single i 1), u⟫ ≤ 0) ↔
        hθ i + β * ‖R.toEuclideanLin (EuclideanSpace.single i 1)‖ ≤ 0 := by
    set v := R.toEuclideanLin (EuclideanSpace.single i (1 : ℝ))
    refine ⟨fun hu ↦ ?_, fun hle u hu ↦ ?_⟩
    · by_cases hv : v = 0
      · simpa [hv] using hu 0 (by simpa using hβ)
      · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        have hu₀_norm : ‖(β / ‖v‖) • v‖ ≤ β := by
          simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hβ hv_pos.le),
            div_mul_cancel₀ _ hv_pos.ne', le_rfl]
        have hu₀_inner : ⟪v, (β / ‖v‖) • v⟫ = β * ‖v‖ := by
          simp only [real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hv_pos.ne']
        simpa only [hu₀_inner] using hu ((β / ‖v‖) • v) hu₀_norm
    · have hcs : ⟪v, u⟫ ≤ β * ‖v‖ := (real_inner_le_norm v u).trans
        ((mul_le_mul_of_nonneg_left hu (norm_nonneg v)).trans (mul_comm _ _).le)
      linarith
  have hcoord (i : Fin r) (u : EuclideanSpace ℝ (Fin r)) :
      (hθ + R.toEuclideanLin u) i = hθ i + ⟪R.toEuclideanLin (EuclideanSpace.single i 1), u⟫ := by
    rw [PiLp.add_apply, ← euclidean_single_inner i (R.toEuclideanLin u), inner_cfcSqrt_eq]
  refine ⟨fun hell i ↦ ?_, fun hsocp η hη i ↦ ?_⟩
  · rw [← hnorm_row i, ← hrow_iff i]; intro u hu
    rw [← hcoord i u]; exact hell ((hell_iff _).mpr ⟨u, hu, rfl⟩) i
  · obtain ⟨u, hu, rfl⟩ := (hell_iff η).mp hη
    rw [hcoord i u]; refine (hrow_iff i).mpr ?_ u hu; rw [hnorm_row i]; exact hsocp i

/-- Without invertibility of `P_θ * SigmaBar * P_θᵀ` (assuming `SigmaBar.PosDef`,
`wBar ~ N(0, SigmaBar)`, `0 < N * n`, and `α ∈ (0, 1)`), the second-order cone constraints with
radius `chiSqConfidenceRadius (N * n) α` guarantee satisfaction of the joint chance constraint
$\mathbb{P}(\eta(\bar{x}_\theta, \bar{u}_\theta) \le 0) \ge 1 - \alpha$. -/
theorem chanceConstraint_polytopic_of_noiseEllipsoidSOCP {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hSigma : SigmaBar.PosDef)
    {wBar : Ω → EuclideanSpace ℝ (Fin N × Fin n)}
    (hw : HasLaw wBar (multivariateGaussian 0 SigmaBar) P)
    (θ : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ × EuclideanSpace ℝ (Fin N × Fin m))
    (hNn : 0 < N * n) {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (hsocp : ∀ i : Fin r, polytopicOffset A B x₀ Tx Tu y θ.2 i + chiSqConfidenceRadius (N * n) α *
      ‖(CFC.sqrt SigmaBar).toEuclideanLin (polytopicNoiseRow A B Tx Tu θ.1 i)‖ ≤ 0) :
    1 - α ≤
      P.real {ω | ∀ i, polytopicConstraint Tx Tu y (closedLoopJoint A B x₀ θ (wBar ω)) i ≤ 0} := by
  let β := chiSqConfidenceRadius (N * n) α
  have hprob : P.real {ω | mahalanobisSq 0 SigmaBar (wBar ω) ≤ β ^ 2} = 1 - α := by
    have hcard : 0 < Fintype.card (Fin N × Fin n) := by simpa using hNn
    simpa only [β, chiSqConfidenceRadius_def, Fintype.card_prod, Fintype.card_fin] using
      probReal_mahalanobisSq_le_quantile hSigma hw hcard hα
  have hsub : {ω | mahalanobisSq 0 SigmaBar (wBar ω) ≤ β ^ 2} ⊆
      {ω | ∀ i, polytopicConstraint Tx Tu y (closedLoopJoint A B x₀ θ (wBar ω)) i ≤ 0} := by
    intro ω hω i; simp only [Set.mem_ofPred_eq] at hω
    have hz_norm : ‖(CFC.sqrt SigmaBar)⁻¹.toEuclideanLin (wBar ω)‖ ≤ β := by
      rw [mahalanobisSq_eq_mahalanobisForm, sub_zero, mahalanobisForm_eq_norm_sq_inv_cfcSqrt hSigma]
        at hω
      exact (sq_le_sq₀ (norm_nonneg _) (chiSqConfidenceRadius_nonneg (N * n) α)).mp hω
    let z := (CFC.sqrt SigmaBar)⁻¹.toEuclideanLin (wBar ω)
    have hinner : (polytopicNoiseMat A B Tx Tu θ.1).toEuclideanLin (wBar ω) i =
        ⟪(CFC.sqrt SigmaBar).toEuclideanLin (polytopicNoiseRow A B Tx Tu θ.1 i), z⟫ := by
      rw [← inner_polytopicNoiseRow A B Tx Tu θ.1 i (wBar ω),
        (cfcSqrt_inv_cfcSqrt hSigma (wBar ω)).symm, inner_cfcSqrt_eq]
    have hcs := (real_inner_le_norm
        ((CFC.sqrt SigmaBar).toEuclideanLin (polytopicNoiseRow A B Tx Tu θ.1 i)) z).trans
      ((mul_le_mul_of_nonneg_left hz_norm (norm_nonneg _)).trans (mul_comm _ _).le)
    rw [polytopicConstraint_closedLoopJoint, PiLp.add_apply, hinner]; linarith [hsocp i]
  exact hprob.ge.trans (measureReal_mono hsub (measure_ne_top P _))

/-- When `0 ≤ β`, `V` is convex on the joint trajectory space, and `V` is integrable along
closed-loop trajectories on `causalPolicySubspace N m n`, the expected cost is convex on
`polytopicSOCPFeasibleSet A B x₀ Tx Tu y SigmaBar (fun _ ↦ β)`. -/
theorem convexOn_expectedCost_polytopicEllipsoidSOCPFeasibleSet {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {β : ℝ} (hβ : 0 ≤ β)
    (wBar : Ω → EuclideanSpace ℝ (Fin N × Fin n))
    {V : EuclideanSpace ℝ ((Fin (N + 1) × Fin n) ⊕ (Fin N × Fin m)) → ℝ}
    (hV_conv : ConvexOn ℝ Set.univ V)
    (hV_int : ∀ θ ∈ causalPolicySubspace N m n,
      Integrable (fun ω ↦ V (closedLoopJoint A B x₀ θ (wBar ω))) P) :
    ConvexOn ℝ (polytopicSOCPFeasibleSet A B x₀ Tx Tu y SigmaBar (fun _ ↦ β))
      (fun θ ↦ ∫ ω, V (closedLoopJoint A B x₀ θ (wBar ω)) ∂P) :=
  (convexOn_expectedCost_of_convex P A B x₀ wBar hV_conv hV_int).subset (fun _ hθ ↦ hθ.1)
    (convex_polytopicSOCPFeasibleSet A B x₀ Tx Tu y SigmaBar (fun _ ↦ hβ))

end EllipsoidTheorems

private lemma chiSquaredMeasure_real_Ici_four_le {k : ℕ} (hk : 0 < k) :
    (chiSquaredMeasure (k : ℝ)).real (Set.Ici 4) ≤ k / 4 := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hint : Integrable (fun x : ℝ ↦ x) (chiSquaredMeasure (k : ℝ)) :=
    ((integrable_rpow_chiSquaredMeasure_iff hk0 1).mpr (by linarith)).congr
      (ae_of_all _ fun x ↦ by simp)
  have hmul := mul_meas_ge_le_integral_of_nonneg (ae_nonneg_chiSquaredMeasure k) hint 4
  simp only [integral_id_chiSquaredMeasure hk0.le, Set.Ici_def] at hmul; linarith

/-- Nontrivial two-stage witness (`N = 2, n = 1, m = 1, r = 2, SigmaBar = 1`) establishing joint
inhabitation of separated SOCP constraints, confidence-ellipsoid containment, and SOCP equivalence
with nonzero causal feedback gain `G ≠ 0`, positive-definite output covariance
`P_θ * SigmaBar * P_θᵀ`, and probability satisfaction `≥ 1 - α`. -/
theorem exists_chanceConstraint_nontrivial_witness :
    ∃ (P : Measure (EuclideanSpace ℝ (Fin 2 × Fin 1))) (_ : IsProbabilityMeasure P)
      (A : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 1) ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 1)) (Tx : Matrix (Fin 2) (Fin 3 × Fin 1) ℝ)
      (Tu : Matrix (Fin 2) (Fin 2 × Fin 1) ℝ) (y : EuclideanSpace ℝ (Fin 2))
      (SigmaBar : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ)
      (θ : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ × EuclideanSpace ℝ (Fin 2 × Fin 1))
      (α : ℝ) (αᵢ : Fin 2 → ℝ),
      SigmaBar = 1 ∧ SigmaBar.PosDef ∧ HasLaw id (multivariateGaussian 0 SigmaBar) P ∧
        θ.1 ≠ 0 ∧ θ ∈ causalPolicySubspace 2 1 1 ∧
        (polytopicNoiseMat A B Tx Tu θ.1 * SigmaBar *
          (polytopicNoiseMat A B Tx Tu θ.1)ᵀ).PosDef ∧
        α ∈ Set.Ioo (0 : ℝ) 1 ∧ (∀ i, αᵢ i ∈ Set.Ioo (0 : ℝ) 1 ∧ αᵢ i ≤ 1 / 2) ∧
        ∑ i, αᵢ i = α ∧ θ ∈ polytopicSepFeasibleSet A B x₀ Tx Tu y SigmaBar αᵢ ∧
        θ ∈ polytopicSOCPFeasibleSet A B x₀ Tx Tu y SigmaBar
          (fun _ ↦ chiSqConfidenceRadius 2 α) ∧
        confidenceEllipsoid (polytopicOffset A B x₀ Tx Tu y θ.2)
          (polytopicNoiseMat A B Tx Tu θ.1 * SigmaBar * (polytopicNoiseMat A B Tx Tu θ.1)ᵀ)
          (chiSqConfidenceRadius 2 α) ⊆ {η | ∀ i, η i ≤ 0} ∧
        1 - α ≤
          P.real {ω | ∀ i, polytopicConstraint Tx Tu y (closedLoopJoint A B x₀ θ ω) i ≤ 0} := by
  let SigmaBar : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ := 1
  let P : Measure (EuclideanSpace ℝ (Fin 2 × Fin 1)) := multivariateGaussian 0 SigmaBar
  have hSigma : SigmaBar.PosDef := Matrix.PosDef.one
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1; let B : Matrix (Fin 1) (Fin 1) ℝ := 1
  let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
  let Tx : Matrix (Fin 2) (Fin 3 × Fin 1) ℝ :=
    Matrix.of fun i (t, _) ↦ if i.val = 0 ∧ t.val = 2 then 1 else 0
  let Tu : Matrix (Fin 2) (Fin 2 × Fin 1) ℝ :=
    Matrix.of fun i (k, _) ↦ if i.val = 1 ∧ k.val = 1 then 1 else 0
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ 4
  let G : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ :=
    Matrix.of fun p q ↦ if p.1.val = 1 ∧ q.1.val = 0 then -1 else 0
  let θ := (G, (0 : EuclideanSpace ℝ (Fin 2 × Fin 1)))
  let α : ℝ := 1 / 2; let αᵢ : Fin 2 → ℝ := fun _ ↦ 1 / 4
  have hG_ne : θ.1 ≠ 0 := fun h0 ↦ by
    have hv := congrFun (congrFun h0 ((1 : Fin 2), (0 : Fin 1))) ((0 : Fin 2), (0 : Fin 1))
    simp [θ, G] at hv
  have hG_causal : θ ∈ causalPolicySubspace 2 1 1 := by
    rw [mem_causalPolicySubspace, isStrictlyBlockLowerTriangular_def]; intro t i hti j₁ j₂
    have hnot : ¬ (t.val = 1 ∧ i.val = 0) := by omega
    dsimp only [θ, G]; rw [Matrix.of_apply, ite_eq_right hnot]
  have hPθ : ∀ i k : Fin 2, ∀ j : Fin 1, polytopicNoiseMat A B Tx Tu θ.1 i (k, j) =
      if i.val = 0 then (if k.val = 1 then 1 else 0) else (if k.val = 0 then -1 else 0) := by
    intro i k j; fin_cases j; fin_cases i <;> fin_cases k <;>
      simp [polytopicNoiseMat_def, θ, G, A, B, Tx, Tu, Matrix.mul_apply, Fintype.sum_prod_type,
        stackNoiseMat_apply, stackControlMat_apply, Fin.sum_univ_three, Fin.sum_univ_two]
  have hSθ :
      (polytopicNoiseMat A B Tx Tu θ.1 * SigmaBar * (polytopicNoiseMat A B Tx Tu θ.1)ᵀ).PosDef := by
    have hEq :
        polytopicNoiseMat A B Tx Tu θ.1 * SigmaBar * (polytopicNoiseMat A B Tx Tu θ.1)ᵀ = 1 := by
      ext i i'; simp only [SigmaBar, Matrix.mul_one, Matrix.mul_apply, Matrix.transpose_apply,
        Fintype.sum_prod_type, hPθ]
      fin_cases i <;> fin_cases i' <;> norm_num [Fin.sum_univ_two]
    rw [hEq]; exact Matrix.PosDef.one
  have hoff₀ : polytopicOffset A B x₀ Tx Tu y θ.2 0 = -3 := by
    rw [polytopicOffset_def]; simp [θ, A, Tx, y, x₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_prod_type, stackStateInitMat_apply,
      Fin.sum_univ_three]; norm_num
  have hoff₁ : polytopicOffset A B x₀ Tx Tu y θ.2 1 = -4 := by
    rw [polytopicOffset_def]; simp [θ, Tx, y, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Matrix.mul_apply]
  have hnorm_row (i : Fin 2) :
      ‖(CFC.sqrt SigmaBar).toEuclideanLin (polytopicNoiseRow A B Tx Tu θ.1 i)‖ = 1 := by
    rw [show CFC.sqrt SigmaBar = 1 by simp [SigmaBar]]
    have h1 (v : EuclideanSpace ℝ (Fin 2 × Fin 1)) :
        (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ).toEuclideanLin v = v := by ext p; simp
    have hsq : ‖(1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ).toEuclideanLin
        (polytopicNoiseRow A B Tx Tu θ.1 i)‖ ^ 2 = 1 := by
      rw [h1, EuclideanSpace.real_norm_sq_eq]; simp only [polytopicNoiseRow_apply,
        Fintype.sum_prod_type, hPθ]
      fin_cases i <;> rw [Fin.sum_univ_two] <;> norm_num
    nlinarith [norm_nonneg ((1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ).toEuclideanLin
      (polytopicNoiseRow A B Tx Tu θ.1 i))]
  have hsep_scale : polytopicSepScale (1 / 4) ≤ 2 := by
    have htail : (gaussianReal 0 1).real (Set.Ioi 2) ≤ 1 / 4 := calc
      (gaussianReal 0 1).real (Set.Ioi 2) ≤ (gaussianReal 0 1).real {x : ℝ | (4 : ℝ) ≤ x ^ 2} :=
        measureReal_mono (fun x hx ↦ show (4 : ℝ) ≤ x ^ 2 by
          nlinarith [show (2 : ℝ) < x from hx]) (measure_ne_top _ _)
      _ = (chiSquaredMeasure 1).real (Set.Ici 4) := by
          rw [← gaussianReal_map_sq, map_measureReal_apply (by fun_prop) measurableSet_Ici]; rfl
      _ ≤ 1 / 4 := by simpa using chiSquaredMeasure_real_Ici_four_le zero_lt_one
    have hq := (Measure.quantile_le_iff _ (by norm_num) (by norm_num)).mpr
      (by linarith [Measure.measureReal_Ioi_eq_one_sub_cdf (gaussianReal 0 1) 2] :
        3 / 4 ≤ cdf (gaussianReal 0 1) 2)
    rw [quantile_gaussianReal_zero_one ⟨by norm_num, by norm_num⟩] at hq
    rw [polytopicSepScale_def]; linarith
  have hchi_rad : chiSqConfidenceRadius 2 α ≤ 2 := by
    have _ : IsProbabilityMeasure (chiSquaredMeasure 2) :=
      isProbabilityMeasure_chiSquaredMeasure (by norm_num)
    have htail : (chiSquaredMeasure 2).real (Set.Ioi 4) ≤ 1 / 2 :=
      (measureReal_mono Set.Ioi_subset_Ici_self (measure_ne_top _ _)).trans
        ((chiSquaredMeasure_real_Ici_four_le zero_lt_two).trans (by norm_num))
    have hq := (Measure.quantile_le_iff _ (by norm_num [α]) (by norm_num [α])).mpr (by
      dsimp only [α]; linarith [Measure.measureReal_Ioi_eq_one_sub_cdf (chiSquaredMeasure 2) 4] :
      1 - α ≤ cdf (chiSquaredMeasure 2) 4)
    calc chiSqConfidenceRadius 2 α = √((chiSquaredMeasure ((2 : ℕ) : ℝ)).quantile (1 - α)) := rfl
      _ ≤ √4 := Real.sqrt_le_sqrt (by simpa using hq)
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hsep_mem : θ ∈ polytopicSepFeasibleSet A B x₀ Tx Tu y SigmaBar αᵢ := by
    refine ⟨hG_causal, fun i ↦ ?_⟩; rw [hnorm_row i, mul_one]
    fin_cases i <;> [change polytopicOffset A B x₀ Tx Tu y θ.2 0 + polytopicSepScale (αᵢ 0) ≤ 0;
      change polytopicOffset A B x₀ Tx Tu y θ.2 1 + polytopicSepScale (αᵢ 1) ≤ 0] <;>
      dsimp only [αᵢ] <;> linarith [hoff₀, hoff₁, hsep_scale]
  have hell_socp : θ ∈ polytopicSOCPFeasibleSet A B x₀ Tx Tu y SigmaBar
      (fun _ ↦ chiSqConfidenceRadius 2 α) := by
    refine ⟨hG_causal, fun i ↦ ?_⟩; rw [hnorm_row i, mul_one]
    fin_cases i <;> [change polytopicOffset A B x₀ Tx Tu y θ.2 0 + chiSqConfidenceRadius 2 α ≤ 0;
      change polytopicOffset A B x₀ Tx Tu y θ.2 1 + chiSqConfidenceRadius 2 α ≤ 0] <;>
      linarith [hoff₀, hoff₁, hchi_rad]
  have hell_sub := (confidenceEllipsoid_subset_nonpos_iff_socp A B x₀ Tx Tu y SigmaBar
    hSigma.posSemidef θ hSθ (chiSqConfidenceRadius_nonneg 2 α)).mpr hell_socp.2
  have hprob := chanceConstraint_polytopic_of_confidenceEllipsoid A B x₀ Tx Tu y SigmaBar hSigma
    HasLaw.id θ hSθ zero_lt_two ⟨by norm_num [α], by norm_num [α]⟩ hell_sub
  refine ⟨P, inferInstance, A, B, x₀, Tx, Tu, y, SigmaBar, θ, α, αᵢ, rfl, hSigma, HasLaw.id,
    hG_ne, hG_causal, hSθ, ⟨by norm_num [α], by norm_num [α]⟩,
    fun _ ↦ ⟨⟨by norm_num [αᵢ], by norm_num [αᵢ]⟩, by norm_num [αᵢ]⟩,
    by simp [αᵢ, α]; norm_num, hsep_mem, hell_socp, hell_sub, hprob⟩

end ConfidenceEllipsoids

end Papers.arxiv_0905_3447
