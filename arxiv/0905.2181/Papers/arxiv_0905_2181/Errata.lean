module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre J. Chorin, Xuemin Tu,
   "Non-Bayesian particle filters", arXiv:0905.2181v1, https://arxiv.org/abs/0905.2181. Original
   paper copyright (c) 2009 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0905_2181.ChainlessPathSampling
public import Papers.arxiv_0905_2181.NonlinearPathIteration
public import Papers.arxiv_0905_2181.ResamplingAndBackwardStep
public import Papers.arxiv_0905_2181.ShipAzimuthAndForwardStep
public import Papers.arxiv_0905_2181.ShipAzimuthProblem
public import Papers.arxiv_0905_2181.StateSpaceAndGaussianFusion

import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Formalization Notes Counterexamples for Chorin–Tu (`arXiv:0905.2181v1`)

This module formalizes concrete mathematical counterexamples and separations for the typographical
and algebraic discrepancies in the compiled LaTeX source of Chorin and Tu, *"Non-Bayesian particle
filters"* (`arXiv:0905.2181v1`, `CT09regular.tex`), on genuine
carriers and benchmark parameters under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-0905.2181».printedGaussianFusionMean` and
  `Papers.«arxiv-0905.2181».printedBackwardPhase`: printed fused Gaussian mean with transposed
  variance weights and printed backward phase missing the factor of `1 / 2`.
* `Papers.«arxiv-0905.2181».errata_gaussian_fusion_mean_swapped_weights` and
  `Papers.«arxiv-0905.2181».errata_backward_phase_missing_half`: counterexamples on the ship
  azimuth benchmark and general positive variances proving that the printed formulas fail the
  Gaussian product completion-of-squares identity.
* `Papers.«arxiv-0905.2181».printedEtaOrthoCoord`: printed orthogonal coordinate swapping `dX` and
  `dY`.
* `Papers.«arxiv-0905.2181».errata_printed_etaOrthoCoord_not_orthogonal`,
  `Papers.«arxiv-0905.2181».errata_forward_no_diagonal_quadratic_form`,
  `Papers.«arxiv-0905.2181».errata_independent_draws_zero_cov`, and
  `Papers.«arxiv-0905.2181».errata_independent_gaussian_draws_zero_cov`: non-orthogonality and
  nonzero covariance of `printedEtaOrthoCoord`, impossibility of diagonalizing the forward
  quadratic exponent in unrotated `(dX, dY)` coordinates whenever `fx ≠ 0`, `fy ≠ 0`, `σ ≠ 0`,
  `s ≠ 0`, and zero covariance of independent draws versus `shipBenchmark_forwardStep_correlated`.
* `Papers.«arxiv-0905.2181».printedBackwardYTerm`,
  `Papers.«arxiv-0905.2181».printedBackwardMidpointStep`,
  `Papers.«arxiv-0905.2181».errata_backward_exponent_y_var_mismatch`,
  `Papers.«arxiv-0905.2181».errata_backward_midpoint_scaling`,
  `Papers.«arxiv-0905.2181».errata_backward_no_diagonal_quadratic_form`, and
  `Papers.«arxiv-0905.2181».errata_backward_stageOne_correlated`: counterexamples for the printed
  backward `y`-exponent, midpoint step scaling, unrotated three-factor quadratic diagonalization,
  and Stage 1 off-diagonal covariance on the ship azimuth benchmark.
* `Papers.«arxiv-0905.2181».printedLeftSum`, `Papers.«arxiv-0905.2181».printedRightSum`,
  `Papers.«arxiv-0905.2181».errata_dyadic_sum_index_mismatch`, and
  `Papers.«arxiv-0905.2181».errata_ship_azimuth_initial_condition`: counterexample on `N = 4`
  omitting index `0`, and verification that `shipBenchmarkX₀ ≠ shipBenchmarkY₀`.
* `Papers.«arxiv-0905.2181».errata_ktm_lt_one_counterexample` and
  `Papers.«arxiv-0905.2181».errata_variable_variance_no_unbounded_xi_contraction`: period-2
  non-convergence of `nonlinearPathIterate` under `0 < 1 - δ f'` and uniform step bound
  `∀ n, ‖T^[n + 1] xInit - T^[n] xInit‖ = M` with `K T M = 1 / 3 < 1`, and non-existence of an
  innovation-independent global Lipschitz/contraction constant across unbounded `ξ` on `sinDrift`.

## Source correspondence

* `CT09regular.tex` (compiled text before `\end{document}`):
  - Sections 4 and 5 (Gaussian fusion summary and backward normalization phase): Note 1.
  - Section 4, Eq. (8) (rotated orthogonal coordinate and bivariate forward update): Note 2.
  - Section 5 (two-step backward exponent, midpoint replacement, and unrotated quadratic form):
    Note 3.
  - Section 2, Eq. (4) (dyadic sub-sums) and Section 3 (initial ship position): Note 4.
  - Section 2 (nonlinear iteration condition `K T M < 1` and variable-variance scaling): Note 5.

## Formalization notes

All items documented in `Papers/arxiv-0905.2181/README.md` (`## Formalization Notes`) are
formalized here on canonical carriers under standard Lean axioms.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Real Finset
open scoped InnerProductSpace ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_0905_2181

/-! ### 1. Transposed Variance Weights in Fused Mean and Missing `1/2` in Backward Phase -/

/-- Printed fused Gaussian mean $(a_1 v_1 + a_2 v_2) / (v_1 + v_2)$ from Sections 4 and 5 of the
source preprint, which transposes the variance weights $v_1$ and $v_2$ relative to
`gaussianFusionMean`. -/
noncomputable def printedGaussianFusionMean (a₁ v₁ a₂ v₂ : ℝ) : ℝ :=
  (a₁ * v₁ + a₂ * v₂) / (v₁ + v₂)

/-- Definitional unfolding of `printedGaussianFusionMean`. -/
lemma printedGaussianFusionMean_def (a₁ v₁ a₂ v₂ : ℝ) :
    printedGaussianFusionMean a₁ v₁ a₂ v₂ = (a₁ * v₁ + a₂ * v₂) / (v₁ + v₂) := rfl

/-- Pointwise evaluation of `printedGaussianFusionMean`. -/
@[simp, grind =]
lemma printedGaussianFusionMean_apply (a₁ v₁ a₂ v₂ : ℝ) :
    printedGaussianFusionMean a₁ v₁ a₂ v₂ = (a₁ * v₁ + a₂ * v₂) / (v₁ + v₂) := rfl

/-- Printed backward normalization phase $(a_1 - a_2)^2 / (v_1 + v_2)$ from Section 5 of the
source preprint, which omits the factor $1 / 2$ present in `gaussianFusionPhase`. -/
noncomputable def printedBackwardPhase (a₁ v₁ a₂ v₂ : ℝ) : ℝ :=
  (a₁ - a₂) ^ 2 / (v₁ + v₂)

/-- Definitional unfolding of `printedBackwardPhase`. -/
lemma printedBackwardPhase_def (a₁ v₁ a₂ v₂ : ℝ) :
    printedBackwardPhase a₁ v₁ a₂ v₂ = (a₁ - a₂) ^ 2 / (v₁ + v₂) := rfl

/-- Pointwise evaluation of `printedBackwardPhase`. -/
@[simp, grind =]
lemma printedBackwardPhase_apply (a₁ v₁ a₂ v₂ : ℝ) :
    printedBackwardPhase a₁ v₁ a₂ v₂ = (a₁ - a₂) ^ 2 / (v₁ + v₂) := rfl

/-- Counterexample on the standard ship azimuth benchmark showing that replacing
`gaussianFusionMean` with `printedGaussianFusionMean` violates the Gaussian product identity
`exp_neg_gaussian_product` because $v_1 \ne v_2$: at $a_1 = 0$, $a_2 = 1$, $x = 0$, the product of
the two Gaussian kernels differs strictly from the formula using `printedGaussianFusionMean`. -/
theorem errata_gaussian_fusion_mean_swapped_weights :
    let x₀Vec : EuclideanSpace ℝ (Fin 2) := !₂[shipBenchmarkX₀, shipBenchmarkY₀]
    let g := azimuthGrad x₀Vec
    let v₁ := forwardObsVar (g 0) (g 1) shipBenchmarkS
    let v₂ := shipBenchmarkSigma
    0 < v₁ ∧ 0 < v₂ ∧ v₁ ≠ v₂ ∧
      Real.exp (-(0 - 0 : ℝ) ^ 2 / (2 * v₁) - (0 - 1 : ℝ) ^ 2 / (2 * v₂)) ≠
        Real.exp (-(0 - printedGaussianFusionMean 0 v₁ 1 v₂) ^ 2 /
            (2 * gaussianFusionVar v₁ v₂) -
          gaussianFusionPhase 0 v₁ 1 v₂) := by
  dsimp only
  set x₀Vec : EuclideanSpace ℝ (Fin 2) := !₂[shipBenchmarkX₀, shipBenchmarkY₀]
  set g := azimuthGrad x₀Vec
  set v₁ := forwardObsVar (g 0) (g 1) shipBenchmarkS
  set v₂ := shipBenchmarkSigma
  have hx₀ : x₀Vec 0 ≠ 0 := by
    change shipBenchmarkX₀ ≠ 0
    norm_num [shipBenchmarkX₀_eq]
  have hv₁ : 0 < v₁ := forwardObsVar_pos (azimuthGrad_ne_zero (Or.inl hx₀)) shipBenchmarkS_pos
  have hv₂ : 0 < v₂ := shipBenchmarkSigma_pos
  have hv_ne : v₁ ≠ v₂ := by
    have hg0 : g 0 = -20 / (0.01 ^ 2 + 20 ^ 2) := by
      change azimuthGrad x₀Vec 0 = _
      rw [azimuthGrad_apply_zero]
      change -shipBenchmarkY₀ / (shipBenchmarkX₀ ^ 2 + shipBenchmarkY₀ ^ 2) = _
      norm_num [shipBenchmarkX₀_eq, shipBenchmarkY₀_eq]
    have hg1 : g 1 = 0.01 / (0.01 ^ 2 + 20 ^ 2) := by
      change azimuthGrad x₀Vec 1 = _
      rw [azimuthGrad_apply_one]
      change shipBenchmarkX₀ / (shipBenchmarkX₀ ^ 2 + shipBenchmarkY₀ ^ 2) = _
      norm_num [shipBenchmarkX₀_eq, shipBenchmarkY₀_eq]
    have hv1_val : v₁ = 25 * (10 : ℝ) ^ (-6 : ℤ) * (0.01 ^ 2 + 20 ^ 2) := by
      dsimp only [v₁]
      rw [forwardObsVar_apply, hg0, hg1, shipBenchmarkS_eq]
      have hpos : (0.01 : ℝ) ^ 2 + 20 ^ 2 ≠ 0 := by norm_num
      field_simp
      ring
    rw [hv1_val, show v₂ = (10 : ℝ) ^ (-6 : ℤ) from shipBenchmarkSigma_eq]
    norm_num
  refine ⟨hv₁, hv₂, hv_ne, ?_⟩
  rw [ne_eq, Real.exp_eq_exp]
  simp only [printedGaussianFusionMean_apply, gaussianFusionVar_apply, gaussianFusionPhase_apply]
  have h1 : v₁ + v₂ ≠ 0 := by positivity
  have h2 : v₁ ≠ 0 := hv₁.ne'
  have h3 : v₂ ≠ 0 := hv₂.ne'
  intro heq
  have hdiff :
      (-(0 - 0 : ℝ) ^ 2 / (2 * v₁) - (0 - 1 : ℝ) ^ 2 / (2 * v₂)) -
        (-(0 - (0 * v₁ + 1 * v₂) / (v₁ + v₂)) ^ 2 / (2 * ((v₁ * v₂) / (v₁ + v₂))) -
          (0 - 1 : ℝ) ^ 2 / (2 * (v₁ + v₂))) =
        (v₂ - v₁) / (2 * v₁ * v₂) := by
    field_simp
    ring
  rw [heq, sub_self] at hdiff
  have hnum : v₂ - v₁ = 0 := by
    by_contra hsub
    exact absurd hdiff.symm (div_ne_zero hsub (by positivity))
  exact hv_ne (sub_eq_zero.mp hnum).symm

/-- For any positive variances $v_1, v_2 > 0$ and distinct means $a_1 \ne a_2$, evaluating at
$x = \bar{a}$ shows that replacing `gaussianFusionPhase` by `printedBackwardPhase` (which omits
the $1/2$ factor) violates the Gaussian product identity `exp_neg_gaussian_product`. -/
theorem errata_backward_phase_missing_half (a₁ a₂ v₁ v₂ : ℝ)
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (ha : a₁ ≠ a₂) :
    let x := gaussianFusionMean a₁ v₁ a₂ v₂
    Real.exp (-(x - a₁) ^ 2 / (2 * v₁) - (x - a₂) ^ 2 / (2 * v₂)) ≠
      Real.exp (-(x - x) ^ 2 / (2 * gaussianFusionVar v₁ v₂) -
        printedBackwardPhase a₁ v₁ a₂ v₂) := by
  dsimp only
  set x := gaussianFusionMean a₁ v₁ a₂ v₂
  have hsub : -(x - a₁) ^ 2 / (2 * v₁) - (x - a₂) ^ 2 / (2 * v₂) =
      -(x - a₁) ^ 2 / (2 * v₁) + -(x - a₂) ^ 2 / (2 * v₂) := by ring
  rw [hsub, Real.exp_add,
    exp_neg_gaussian_product x a₁ v₁ a₂ v₂ hv₁.ne' hv₂.ne' (by positivity),
    ← Real.exp_add, ne_eq, Real.exp_eq_exp]
  simp only [printedBackwardPhase_apply, gaussianFusionPhase_apply]
  rw [sub_self, zero_pow two_ne_zero, neg_zero, zero_div, zero_add]
  have hne : (a₁ - a₂) ^ 2 / (2 * (v₁ + v₂)) ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr ha)) (by positivity)
  have h12 : v₁ + v₂ ≠ 0 := by positivity
  have htwo : (a₁ - a₂) ^ 2 / (v₁ + v₂) = 2 * ((a₁ - a₂) ^ 2 / (2 * (v₁ + v₂))) := by
    field_simp
  intro h
  rw [htwo] at h
  have hzero : (a₁ - a₂) ^ 2 / (2 * (v₁ + v₂)) = 0 := by linarith
  exact hne hzero

/-! ### 2. Non-Orthogonal Printed `η₊` Coordinate and Non-Separable Forward Covariance -/

/-- Printed orthogonal coordinate $(-f_y dY + f_x dX) / \sqrt{f_x^2 + f_y^2}$ from Sections 4 and 5
of the source preprint, which swaps $dX$ and $dY$ relative to `etaOrthoCoord`. -/
noncomputable def printedEtaOrthoCoord (fx fy dX dY : ℝ) : ℝ :=
  (-fy * dY + fx * dX) / Real.sqrt (fx ^ 2 + fy ^ 2)

/-- Definitional unfolding of `printedEtaOrthoCoord`. -/
lemma printedEtaOrthoCoord_def (fx fy dX dY : ℝ) :
    printedEtaOrthoCoord fx fy dX dY =
      (-fy * dY + fx * dX) / Real.sqrt (fx ^ 2 + fy ^ 2) := rfl

/-- Pointwise evaluation of `printedEtaOrthoCoord`. -/
@[simp, grind =]
lemma printedEtaOrthoCoord_apply (fx fy dX dY : ℝ) :
    printedEtaOrthoCoord fx fy dX dY =
      (-fy * dY + fx * dX) / Real.sqrt (fx ^ 2 + fy ^ 2) := rfl

/-- On the standard ship azimuth benchmark, the printed coordinate `printedEtaOrthoCoord` fails
orthogonality with `etaCoord` (their unit direction vectors have nonzero inner product
$(g_0^2 - g_1^2) / (g_0^2 + g_1^2) \ne 0$) and has strictly nonzero covariance with `etaCoord`
under independent $\mathcal{N}(0, \sigma)$ increments $(dX, dY)$. -/
theorem errata_printed_etaOrthoCoord_not_orthogonal :
    let x₀Vec : EuclideanSpace ℝ (Fin 2) := !₂[shipBenchmarkX₀, shipBenchmarkY₀]
    let g := azimuthGrad x₀Vec
    let r := Real.sqrt (g 0 ^ 2 + g 1 ^ 2)
    let u : EuclideanSpace ℝ (Fin 2) := !₂[g 0 / r, g 1 / r]
    let vPrint : EuclideanSpace ℝ (Fin 2) := !₂[g 0 / r, -g 1 / r]
    let P : Measure (Fin 2 → ℝ) :=
      Measure.pi fun _ : Fin 2 ↦ ProbabilityTheory.gaussianReal 0 shipBenchmarkSigma.toNNReal
    ⟪u, vPrint⟫_ℝ = (g 0 ^ 2 - g 1 ^ 2) / (g 0 ^ 2 + g 1 ^ 2) ∧
      ⟪u, vPrint⟫_ℝ ≠ 0 ∧
      cov[fun ω ↦ etaCoord (g 0) (g 1) (ω 0) (ω 1),
        fun ω ↦ printedEtaOrthoCoord (g 0) (g 1) (ω 0) (ω 1); P] ≠ 0 := by
  dsimp only
  set x₀Vec : EuclideanSpace ℝ (Fin 2) := !₂[shipBenchmarkX₀, shipBenchmarkY₀]
  set g := azimuthGrad x₀Vec
  set r := Real.sqrt (g 0 ^ 2 + g 1 ^ 2)
  set u : EuclideanSpace ℝ (Fin 2) := !₂[g 0 / r, g 1 / r]
  set vPrint : EuclideanSpace ℝ (Fin 2) := !₂[g 0 / r, -g 1 / r]
  set σnn : ℝ≥0 := shipBenchmarkSigma.toNNReal
  set P : Measure (Fin 2 → ℝ) :=
    Measure.pi fun _ : Fin 2 ↦ ProbabilityTheory.gaussianReal 0 σnn
  have hx₀ : x₀Vec 0 ≠ 0 := by
    change shipBenchmarkX₀ ≠ 0
    norm_num [shipBenchmarkX₀_eq]
  have hsum_pos : 0 < g 0 ^ 2 + g 1 ^ 2 := norm_sq_azimuthGrad_pos (Or.inl hx₀)
  have hinner : ⟪u, vPrint⟫_ℝ = (g 0 ^ 2 - g 1 ^ 2) / (g 0 ^ 2 + g 1 ^ 2) := by
    simp only [u, vPrint, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsq : r ^ 2 = g 0 ^ 2 + g 1 ^ 2 := Real.sq_sqrt hsum_pos.le
    rw [← hsq]
    field_simp
    ring
  have hg0 : g 0 = -20 / (0.01 ^ 2 + 20 ^ 2) := by
    change azimuthGrad x₀Vec 0 = _
    rw [azimuthGrad_apply_zero]
    change -shipBenchmarkY₀ / (shipBenchmarkX₀ ^ 2 + shipBenchmarkY₀ ^ 2) = _
    norm_num [shipBenchmarkX₀_eq, shipBenchmarkY₀_eq]
  have hg1 : g 1 = 0.01 / (0.01 ^ 2 + 20 ^ 2) := by
    change azimuthGrad x₀Vec 1 = _
    rw [azimuthGrad_apply_one]
    change shipBenchmarkX₀ / (shipBenchmarkX₀ ^ 2 + shipBenchmarkY₀ ^ 2) = _
    norm_num [shipBenchmarkX₀_eq, shipBenchmarkY₀_eq]
  have hdiff_ne : g 0 ^ 2 - g 1 ^ 2 ≠ 0 := by
    rw [hg0, hg1]
    norm_num
  have hinner_ne : ⟪u, vPrint⟫_ℝ ≠ 0 := by
    rw [hinner]
    exact div_ne_zero hdiff_ne hsum_pos.ne'
  refine ⟨hinner, hinner_ne, ?_⟩
  have hlaw0 : ProbabilityTheory.HasLaw (fun ω : Fin 2 → ℝ ↦ ω 0)
      (ProbabilityTheory.gaussianReal 0 σnn) P :=
    (measurePreserving_eval (fun _ : Fin 2 ↦ ProbabilityTheory.gaussianReal 0 σnn) 0).hasLaw
  have hlaw1 : ProbabilityTheory.HasLaw (fun ω : Fin 2 → ℝ ↦ ω 1)
      (ProbabilityTheory.gaussianReal 0 σnn) P :=
    (measurePreserving_eval (fun _ : Fin 2 ↦ ProbabilityTheory.gaussianReal 0 σnn) 1).hasLaw
  have hind : ProbabilityTheory.IndepFun (fun ω : Fin 2 → ℝ ↦ ω 0)
      (fun ω : Fin 2 → ℝ ↦ ω 1) P := by
    have hi := ProbabilityTheory.iIndepFun_pi
      (μ := fun _ : Fin 2 ↦ ProbabilityTheory.gaussianReal 0 σnn)
      (fun _ ↦ measurable_id.aemeasurable)
    exact hi.indepFun (by decide : (0 : Fin 2) ≠ 1)
  have hd0 : MemLp (fun ω : Fin 2 → ℝ ↦ ω 0) 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id hlaw0.aemeasurable).mp
      (hlaw0.map_eq ▸ ProbabilityTheory.memLp_id_gaussianReal 2)
  have hd1 : MemLp (fun ω : Fin 2 → ℝ ↦ ω 1) 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id hlaw1.aemeasurable).mp
      (hlaw1.map_eq ▸ ProbabilityTheory.memLp_id_gaussianReal 2)
  have hv0 : Var[fun ω : Fin 2 → ℝ ↦ ω 0; P] = σnn := by
    rw [← Function.id_comp (fun ω : Fin 2 → ℝ ↦ ω 0),
      ← ProbabilityTheory.variance_map aemeasurable_id hlaw0.aemeasurable,
      hlaw0.map_eq, ProbabilityTheory.variance_id_gaussianReal]
  have hv1 : Var[fun ω : Fin 2 → ℝ ↦ ω 1; P] = σnn := by
    rw [← Function.id_comp (fun ω : Fin 2 → ℝ ↦ ω 1),
      ← ProbabilityTheory.variance_map aemeasurable_id hlaw1.aemeasurable,
      hlaw1.map_eq, ProbabilityTheory.variance_id_gaussianReal]
  have h1 : (fun ω : Fin 2 → ℝ ↦ etaCoord (g 0) (g 1) (ω 0) (ω 1)) =
      (fun ω ↦ (g 0 / r) * ω 0) + (fun ω ↦ (g 1 / r) * ω 1) := by
    ext ω
    simp only [etaCoord_apply, Pi.add_apply, r]
    ring
  have h2 : (fun ω : Fin 2 → ℝ ↦ printedEtaOrthoCoord (g 0) (g 1) (ω 0) (ω 1)) =
      (fun ω ↦ (g 0 / r) * ω 0) + (fun ω ↦ (-g 1 / r) * ω 1) := by
    ext ω
    simp only [printedEtaOrthoCoord_apply, Pi.add_apply, r]
    ring
  rw [h1, h2,
    ProbabilityTheory.covariance_add_left (hd0.const_mul _) (hd1.const_mul _)
      ((hd0.const_mul _).add (hd1.const_mul _)),
    ProbabilityTheory.covariance_add_right (hd0.const_mul _) (hd0.const_mul _) (hd1.const_mul _),
    ProbabilityTheory.covariance_add_right (hd1.const_mul _) (hd0.const_mul _) (hd1.const_mul _)]
  simp only [ProbabilityTheory.covariance_const_mul_left,
    ProbabilityTheory.covariance_const_mul_right]
  rw [ProbabilityTheory.covariance_self hd0.aemeasurable, hv0,
    ProbabilityTheory.covariance_self hd1.aemeasurable, hv1,
    hind.covariance_eq_zero hd0 hd1, hind.symm.covariance_eq_zero hd1 hd0]
  have hcov_eq :
      g 0 / r * (g 0 / r * (σnn : ℝ)) + -g 1 / r * (g 0 / r * 0) +
          (g 0 / r * (g 1 / r * 0) + -g 1 / r * (g 1 / r * (σnn : ℝ))) =
        (σnn : ℝ) * ((g 0 ^ 2 - g 1 ^ 2) / (g 0 ^ 2 + g 1 ^ 2)) := by
    have hsq : r ^ 2 = g 0 ^ 2 + g 1 ^ 2 := Real.sq_sqrt hsum_pos.le
    rw [← hsq]
    field_simp
    ring
  rw [hcov_eq]
  have hσ_pos : (0 : ℝ) < σnn := by
    rw [Real.coe_toNNReal _ shipBenchmarkSigma_pos.le]
    exact shipBenchmarkSigma_pos
  exact mul_ne_zero hσ_pos.ne' (div_ne_zero hdiff_ne hsum_pos.ne')

/-- For ANY nonzero partial derivatives `fx ≠ 0`, `fy ≠ 0` and nonzero variances `σ ≠ 0`, `s ≠ 0`
(in particular on the ship azimuth benchmark), there exist **no** constants `ax ay vx vy φ : ℝ`
with `vx ≠ 0` and `vy ≠ 0` such that the linearized bivariate forward exponent equals a sum of
separated univariate quadratics `(dX - ax)^2 / (2 vx) + (dY - ay)^2 / (2 vy) - φ` for all
`(dX, dY) ∈ ℝ²`. -/
theorem errata_forward_no_diagonal_quadratic_form
    (fx fy σ s dXn dYn f dXj dYj bNext : ℝ)
    (hfx : fx ≠ 0) (hfy : fy ≠ 0) (hσ : σ ≠ 0) (hs : s ≠ 0) :
    ¬ ∃ ax ay vx vy φ : ℝ, vx ≠ 0 ∧ vy ≠ 0 ∧ ∀ dX dY : ℝ,
      (dX - dXn) ^ 2 / (2 * σ) + (dY - dYn) ^ 2 / (2 * σ) +
          (linearizedObs f fx fy dXj dYj dX dY - bNext) ^ 2 / (2 * s) =
        (dX - ax) ^ 2 / (2 * vx) + (dY - ay) ^ 2 / (2 * vy) - φ := by
  rintro ⟨ax, ay, vx, vy, φ, _, _, h⟩
  let Q : ℝ → ℝ → ℝ := fun dX dY ↦
    (dX - dXn) ^ 2 / (2 * σ) + (dY - dYn) ^ 2 / (2 * σ) +
      (linearizedObs f fx fy dXj dYj dX dY - bNext) ^ 2 / (2 * s)
  have hcross : Q 1 1 - Q 1 0 - Q 0 1 + Q 0 0 = (fx * fy) / s := by
    simp only [Q, linearizedObs_apply]
    field_simp
    ring
  have hdiag : Q 1 1 - Q 1 0 - Q 0 1 + Q 0 0 = 0 := by
    have h11 := h 1 1
    have h10 := h 1 0
    have h01 := h 0 1
    have h00 := h 0 0
    change Q 1 1 = _ at h11
    change Q 1 0 = _ at h10
    change Q 0 1 = _ at h01
    change Q 0 0 = _ at h00
    rw [h11, h10, h01, h00]
    ring
  rw [hdiag] at hcross
  exact div_ne_zero (mul_ne_zero hfx hfy) hs hcross.symm

/-- Independent square-integrable univariate draws $\xi_x, \xi_y$ produce zero covariance between
any affine transforms $a_x + \sqrt{v_x}\,\xi_x$ and $a_y + \sqrt{v_y}\,\xi_y$ (whereas the
inverse-rotated forward update `forwardStepUpdate` on the ship azimuth benchmark has strictly
nonzero covariance, as shown in `shipBenchmark_forwardStep_correlated`). -/
theorem errata_independent_draws_zero_cov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (ax vx ay vy : ℝ) {ξx ξy : Ω → ℝ}
    (hξx : MemLp ξx 2 P) (hξy : MemLp ξy 2 P)
    (hξ : ProbabilityTheory.IndepFun ξx ξy P) :
    cov[fun ω ↦ ax + Real.sqrt vx * ξx ω,
      fun ω ↦ ay + Real.sqrt vy * ξy ω; P] = 0 := by
  have h1 : MemLp (fun ω ↦ ax + Real.sqrt vx * ξx ω) 2 P :=
    (memLp_const ax).add (hξx.const_mul (Real.sqrt vx))
  have h2 : MemLp (fun ω ↦ ay + Real.sqrt vy * ξy ω) 2 P :=
    (memLp_const ay).add (hξy.const_mul (Real.sqrt vy))
  have hm1 : Measurable (fun u : ℝ ↦ ax + Real.sqrt vx * u) := by fun_prop
  have hm2 : Measurable (fun u : ℝ ↦ ay + Real.sqrt vy * u) := by fun_prop
  exact (hξ.comp hm1 hm2).covariance_eq_zero h1 h2

/-- Independent standard normal draws $\xi_x, \xi_y \sim \mathcal{N}(0, 1)$ produce zero
covariance between any affine transforms $a_x + \sqrt{v_x}\,\xi_x$ and
$a_y + \sqrt{v_y}\,\xi_y$, separating independent univariate draws from the correlated bivariate
Gaussian law `forwardStep_hasLaw_multivariateGaussian` on `shipBenchmark_forwardStep_correlated`. -/
theorem errata_independent_gaussian_draws_zero_cov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (ax vx ay vy : ℝ) {ξx ξy : Ω → ℝ}
    (hξx : ProbabilityTheory.HasLaw ξx (ProbabilityTheory.gaussianReal 0 1) P)
    (hξy : ProbabilityTheory.HasLaw ξy (ProbabilityTheory.gaussianReal 0 1) P)
    (hξ : ProbabilityTheory.IndepFun ξx ξy P) :
    cov[fun ω ↦ ax + Real.sqrt vx * ξx ω,
      fun ω ↦ ay + Real.sqrt vy * ξy ω; P] = 0 := by
  have hx : MemLp ξx 2 P := (memLp_map_measure_iff aestronglyMeasurable_id
    hξx.aemeasurable).mp (hξx.map_eq ▸ ProbabilityTheory.memLp_id_gaussianReal 2)
  have hy : MemLp ξy 2 P := (memLp_map_measure_iff aestronglyMeasurable_id
    hξy.aemeasurable).mp (hξy.map_eq ▸ ProbabilityTheory.memLp_id_gaussianReal 2)
  exact errata_independent_draws_zero_cov ax vx ay vy hx hy hξ

/-! ### 3. Backward-Step `y`-Exponent Typo, Midpoint Scaling, and Unrotated Quadratic Coupling -/

/-- Printed backward-step $y$-exponent quadratic term $(dY^{\mathrm{new}} - dX^{\mathrm{tot}})^2 /
(2 \sigma)$ from Section 5 of the source preprint, which writes $dX^{\mathrm{tot}}$ in place of
$dY^{\mathrm{tot}}$. -/
noncomputable def printedBackwardYTerm (dYNew dXTot σ : ℝ) : ℝ :=
  (dYNew - dXTot) ^ 2 / (2 * σ)

/-- Definitional unfolding of `printedBackwardYTerm`. -/
lemma printedBackwardYTerm_def (dYNew dXTot σ : ℝ) :
    printedBackwardYTerm dYNew dXTot σ = (dYNew - dXTot) ^ 2 / (2 * σ) := rfl

/-- Pointwise evaluation of `printedBackwardYTerm`. -/
@[simp, grind =]
lemma printedBackwardYTerm_apply (dYNew dXTot σ : ℝ) :
    printedBackwardYTerm dYNew dXTot σ = (dYNew - dXTot) ^ 2 / (2 * σ) := rfl

/-- Printed backward-step midpoint replacement $a_x^{\mathrm{new}} / 2 + \sqrt{v_x^{\mathrm{new}}}
\,\xi_x$ from Section 5 of the source preprint, which omits the factor $1 / 2$ on
$\sqrt{v_x^{\mathrm{new}}}\,\xi_x$ relative to `backwardMidpointReplacement`. -/
noncomputable def printedBackwardMidpointStep (axNew vxNew ξx : ℝ) : ℝ :=
  axNew / 2 + Real.sqrt vxNew * ξx

/-- Definitional unfolding of `printedBackwardMidpointStep`. -/
lemma printedBackwardMidpointStep_def (axNew vxNew ξx : ℝ) :
    printedBackwardMidpointStep axNew vxNew ξx = axNew / 2 + Real.sqrt vxNew * ξx := rfl

/-- Pointwise evaluation of `printedBackwardMidpointStep`. -/
@[simp, grind =]
lemma printedBackwardMidpointStep_apply (axNew vxNew ξx : ℝ) :
    printedBackwardMidpointStep axNew vxNew ξx = axNew / 2 + Real.sqrt vxNew * ξx := rfl

/-- Whenever $dX^{\mathrm{tot}} \ne dY^{\mathrm{tot}}$, $\sigma \ne 0$, and
$dY^{\mathrm{new}} = dY^{\mathrm{tot}}$, the printed backward $y$-exponent term
`printedBackwardYTerm dYNew dXTot σ` differs strictly from the true term
$(dY^{\mathrm{new}} - dY^{\mathrm{tot}})^2 / (2 \sigma) = 0$. -/
theorem errata_backward_exponent_y_var_mismatch (dYNew dXTot dYTot σ : ℝ)
    (hne : dXTot ≠ dYTot) (hσ : σ ≠ 0) (hy : dYNew = dYTot) :
    printedBackwardYTerm dYNew dXTot σ ≠ (dYNew - dYTot) ^ 2 / (2 * σ) := by
  rw [printedBackwardYTerm_apply, hy, sub_self]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
  exact div_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hne.symm)) (mul_ne_zero two_ne_zero hσ)

/-- Whenever $0 < v_x^{\mathrm{new}}$ and $\xi_x \ne 0$, `printedBackwardMidpointStep` differs
strictly from `(backwardMidpointReplacement axNew vxNew ayNew vyNew ξx ξy).1`, and twice
`printedBackwardMidpointStep` differs strictly from
`(backwardNewTotalStep axNew vxNew ayNew vyNew ξx ξy).1`. -/
theorem errata_backward_midpoint_scaling (axNew vxNew ayNew vyNew ξx ξy : ℝ)
    (hvx : 0 < vxNew) (hξ : ξx ≠ 0) :
    printedBackwardMidpointStep axNew vxNew ξx ≠
        (backwardMidpointReplacement axNew vxNew ayNew vyNew ξx ξy).1 ∧
      2 * printedBackwardMidpointStep axNew vxNew ξx ≠
        (backwardNewTotalStep axNew vxNew ayNew vyNew ξx ξy).1 := by
  rw [printedBackwardMidpointStep_apply,
    (backwardMidpointReplacement_eq axNew vxNew ayNew vyNew ξx ξy).1,
    backwardNewTotalStep_apply]
  have hsqrt : Real.sqrt vxNew ≠ 0 := (Real.sqrt_pos.mpr hvx).ne'
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hdiff : Real.sqrt vxNew * ξx = 0 := by linarith
    exact (mul_ne_zero hsqrt hξ) hdiff
  · have hdiff : Real.sqrt vxNew * ξx = 0 := by linarith
    exact (mul_ne_zero hsqrt hξ) hdiff

/-- For ANY nonzero midpoint partial derivatives `fx ≠ 0`, `fy ≠ 0` and nonzero variances `σ ≠ 0`,
`s ≠ 0`, there exist **no** constants `axNew ayNew vxNew vyNew φ : ℝ` with `vxNew ≠ 0` and
`vyNew ≠ 0` diagonalizing the full three-factor linearized backward quadratic exponent in unrotated
`(u, w)` coordinates (its mixed second difference equals `(fx * fy) / (4 * s) ≠ 0`). -/
theorem errata_backward_no_diagonal_quadratic_form
    (fx fy σ s dXPrev dYPrev dXTot dYTot fMid dXj dYj bn : ℝ)
    (hfx : fx ≠ 0) (hfy : fy ≠ 0) (hσ : σ ≠ 0) (hs : s ≠ 0) :
    ¬ ∃ axNew ayNew vxNew vyNew φ : ℝ, vxNew ≠ 0 ∧ vyNew ≠ 0 ∧ ∀ u w : ℝ,
      (u - 2 * dXPrev) ^ 2 / (8 * σ) + (w - 2 * dYPrev) ^ 2 / (8 * σ) +
          (fMid + fx * (u / 2 - dXj / 2) + fy * (w / 2 - dYj / 2) - bn) ^ 2 / (2 * s) +
          ((u - dXTot) ^ 2 / (2 * σ) + (w - dYTot) ^ 2 / (2 * σ)) =
        (u - axNew) ^ 2 / (2 * vxNew) + (w - ayNew) ^ 2 / (2 * vyNew) - φ := by
  rintro ⟨axNew, ayNew, vxNew, vyNew, φ, _, _, h⟩
  let Q : ℝ → ℝ → ℝ := fun u w ↦
    (u - 2 * dXPrev) ^ 2 / (8 * σ) + (w - 2 * dYPrev) ^ 2 / (8 * σ) +
      (fMid + fx * (u / 2 - dXj / 2) + fy * (w / 2 - dYj / 2) - bn) ^ 2 / (2 * s) +
      ((u - dXTot) ^ 2 / (2 * σ) + (w - dYTot) ^ 2 / (2 * σ))
  have hcross : Q 1 1 - Q 1 0 - Q 0 1 + Q 0 0 = (fx * fy) / (4 * s) := by
    simp only [Q]
    field_simp
    ring
  have hdiag : Q 1 1 - Q 1 0 - Q 0 1 + Q 0 0 = 0 := by
    have h11 := h 1 1; have h10 := h 1 0; have h01 := h 0 1; have h00 := h 0 0
    change Q 1 1 = _ at h11; change Q 1 0 = _ at h10
    change Q 0 1 = _ at h01; change Q 0 0 = _ at h00
    rw [h11, h10, h01, h00]
    ring
  rw [hdiag] at hcross
  exact div_ne_zero (mul_ne_zero hfx hfy) (mul_ne_zero (by norm_num) hs) hcross.symm

/-- On the ship azimuth benchmark state `p₀ = (x₀, y₀) = (0.01, 20)`, the Stage 1 Cartesian
covariance matrix `(1 / 4) • forwardCovMatrix fx fy v1Eta (4 * σ)` for `(dX^n, dY^n)` recovers the
Stage 1 marginal variances `(s1.2.1, s1.2.2.2.1)` on the diagonal while having a strictly nonzero
off-diagonal covariance entry `covStageOne 0 1 ≠ 0`, explaining why Stage 2
(`backwardStageTwoParams`) fuses decoupled Cartesian marginals rather than an exact diagonal joint
Gaussian. -/
theorem errata_backward_stageOne_correlated (dXPrev dYPrev dXj dYj fMid bn : ℝ) :
    let p₀ : EuclideanSpace ℝ (Fin 2) := !₂[shipBenchmarkX₀, shipBenchmarkY₀]
    let fx := azimuthGrad p₀ 0
    let fy := azimuthGrad p₀ 1
    let v1Eta := backwardStageOneEtaVar fx fy shipBenchmarkSigma shipBenchmarkS
    let covStageOne :=
      (1 / 4 : ℝ) • forwardCovMatrix fx fy v1Eta (4 * shipBenchmarkSigma)
    let s1 := backwardStageOneParams dXPrev dYPrev dXj dYj fMid fx fy bn
      shipBenchmarkSigma shipBenchmarkS
    covStageOne 0 0 = s1.2.1 ∧ covStageOne 1 1 = s1.2.2.2.1 ∧ covStageOne 0 1 ≠ 0 := by
  dsimp only
  set p₀ : EuclideanSpace ℝ (Fin 2) := !₂[shipBenchmarkX₀, shipBenchmarkY₀]
  set fx := azimuthGrad p₀ 0
  set fy := azimuthGrad p₀ 1
  set v1Eta := backwardStageOneEtaVar fx fy shipBenchmarkSigma shipBenchmarkS
  have hfx : fx ≠ 0 := by
    rw [show fx = azimuthGrad p₀ 0 from rfl, azimuthGrad_apply_zero]
    change -shipBenchmarkY₀ / (shipBenchmarkX₀ ^ 2 + shipBenchmarkY₀ ^ 2) ≠ 0
    norm_num [shipBenchmarkX₀_eq, shipBenchmarkY₀_eq]
  have hfy : fy ≠ 0 := by
    rw [show fy = azimuthGrad p₀ 1 from rfl, azimuthGrad_apply_one]
    change shipBenchmarkX₀ / (shipBenchmarkX₀ ^ 2 + shipBenchmarkY₀ ^ 2) ≠ 0
    norm_num [shipBenchmarkX₀_eq, shipBenchmarkY₀_eq]
  have hsum_pos : 0 < fx ^ 2 + fy ^ 2 := by positivity
  have hvObs_pos : 0 < (4 * shipBenchmarkS) / (fx ^ 2 + fy ^ 2) :=
    div_pos (mul_pos (by norm_num) shipBenchmarkS_pos) hsum_pos
  have hv1_lt : v1Eta < 4 * shipBenchmarkSigma := by
    change gaussianFusionVar ((4 * shipBenchmarkS) / (fx ^ 2 + fy ^ 2))
      (4 * shipBenchmarkSigma) < 4 * shipBenchmarkSigma
    rw [gaussianFusionVar_apply, div_lt_iff₀ (by linarith [shipBenchmarkSigma_pos])]
    nlinarith [shipBenchmarkSigma_pos]
  have hsum_ne : fx ^ 2 + fy ^ 2 ≠ 0 := hsum_pos.ne'
  refine ⟨?_, ?_, ?_⟩
  · simp only [Matrix.smul_apply, smul_eq_mul, forwardCovMatrix_apply_zero_zero, forwardVarX_apply,
      backwardStageOneParams_def]
    dsimp only [v1Eta]; field_simp
  · simp only [Matrix.smul_apply, smul_eq_mul, forwardCovMatrix_apply_one_one, forwardVarY_apply,
      backwardStageOneParams_def]
    dsimp only [v1Eta]; field_simp
  · simp only [Matrix.smul_apply, smul_eq_mul]
    exact mul_ne_zero (by norm_num)
      (forwardCovMatrix_apply_zero_one_ne_zero hfx hfy hv1_lt.ne)

/-! ### 4. Section 2 Mesh Index Typo, Section 3 Initial Condition Typo, and Section 2 Iteration -/

/-- Printed left dyadic drift sum $\sum_{n=1}^{N/2} a_n$ over `Finset.Icc 1 (N / 2)` from
Section 2 of the source preprint, which omits index $0$. -/
def printedLeftSum (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 (N / 2), a n

/-- Definitional unfolding of `printedLeftSum`. -/
lemma printedLeftSum_def (a : ℕ → ℝ) (N : ℕ) :
    printedLeftSum a N = ∑ n ∈ Finset.Icc 1 (N / 2), a n := rfl

/-- Pointwise evaluation of `printedLeftSum`. -/
@[simp, grind =]
lemma printedLeftSum_apply (a : ℕ → ℝ) (N : ℕ) :
    printedLeftSum a N = ∑ n ∈ Finset.Icc 1 (N / 2), a n := rfl

/-- Printed right dyadic drift sum $\sum_{n=N/2+1}^{N-1} a_n$ over
`Finset.Icc (N / 2 + 1) (N - 1)` from Section 2 of the source preprint. -/
def printedRightSum (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc (N / 2 + 1) (N - 1), a n

/-- Definitional unfolding of `printedRightSum`. -/
lemma printedRightSum_def (a : ℕ → ℝ) (N : ℕ) :
    printedRightSum a N = ∑ n ∈ Finset.Icc (N / 2 + 1) (N - 1), a n := rfl

/-- Pointwise evaluation of `printedRightSum`. -/
@[simp, grind =]
lemma printedRightSum_apply (a : ℕ → ℝ) (N : ℕ) :
    printedRightSum a N = ∑ n ∈ Finset.Icc (N / 2 + 1) (N - 1), a n := rfl

/-- On $N = 4$ ($k = 2$) with constant unit drift $a_n = 1$, `printedLeftSum a 4 +
printedRightSum a 4 = 3 ≠ 4 = ∑ i : Fin (2 ^ 2), a i.val` because index $0$ is omitted, whereas
`dyadicLeftHalf` and `dyadicRightHalf` partition `Fin (2 ^ 2)` into two disjoint `2 ^ 1`-element
halves summing to `4`. -/
theorem errata_dyadic_sum_index_mismatch :
    let a : ℕ → ℝ := fun _ ↦ 1
    printedLeftSum a 4 + printedRightSum a 4 = 3 ∧
      (3 : ℝ) ≠ ∑ i : Fin (2 ^ 2), a i.val ∧
      (∑ i : Fin (2 ^ 1), dyadicLeftHalf (fun j : Fin (2 ^ (1 + 1)) ↦ a j.val) i) +
        (∑ i : Fin (2 ^ 1), dyadicRightHalf (fun j : Fin (2 ^ (1 + 1)) ↦ a j.val) i) =
        ∑ i : Fin (2 ^ 2), a i.val := by
  dsimp only
  have h12 : Finset.Icc 1 (4 / 2) = {1, 2} := by decide
  have h33 : Finset.Icc (4 / 2 + 1) (4 - 1) = {3} := by decide
  have hleft : printedLeftSum (fun _ : ℕ ↦ (1 : ℝ)) 4 = 2 := by
    rw [printedLeftSum_apply, h12]
    norm_num
  have hright : printedRightSum (fun _ : ℕ ↦ (1 : ℝ)) 4 = 1 := by
    rw [printedRightSum_apply, h33]
    norm_num
  have hfull : (∑ i : Fin (2 ^ 2), (1 : ℝ)) = 4 := by
    simp
  have hhalves :
      (∑ i : Fin (2 ^ 1),
          dyadicLeftHalf (fun j : Fin (2 ^ (1 + 1)) ↦ ((fun _ : ℕ ↦ (1 : ℝ)) j.val)) i) +
        (∑ i : Fin (2 ^ 1),
          dyadicRightHalf (fun j : Fin (2 ^ (1 + 1)) ↦ ((fun _ : ℕ ↦ (1 : ℝ)) j.val)) i) = 4 := by
    simp [dyadicLeftHalf_apply, dyadicRightHalf_apply]
    norm_num
  refine ⟨by rw [hleft, hright]; norm_num, by rw [hfull]; norm_num, by rw [hfull, hhalves]⟩

/-- On the benchmark parameters from Section 3 of the source preprint, the initial ship coordinates
satisfy `shipBenchmarkX₀ ≠ shipBenchmarkY₀` ($0.01 \ne 20$), refuting the printed initial condition
$x^0 = y^0$. -/
theorem errata_ship_azimuth_initial_condition :
    shipBenchmarkX₀ ≠ shipBenchmarkY₀ ∧
      (shipTrajectory shipBenchmarkX₀ shipBenchmarkY₀ shipBenchmarkDX₁ shipBenchmarkDY₁
          shipBenchmarkSigma (fun _ ↦ (0, 0)) 0).1.1 ≠
        (shipTrajectory shipBenchmarkX₀ shipBenchmarkY₀ shipBenchmarkDX₁ shipBenchmarkDY₁
          shipBenchmarkSigma (fun _ ↦ (0, 0)) 0).1.2 := by
  rw [shipTrajectory_zero, shipBenchmarkX₀_eq, shipBenchmarkY₀_eq]
  norm_num

private lemma chainlessPath_one_mid (x₀ X : ℝ) (a v : Fin (2 ^ 1) → ℝ)
    (ξ : Fin (2 ^ 1 - 1) → ℝ) :
    chainlessPath 1 x₀ X a v ξ 1 =
      gaussianFusionMean (x₀ + a 0) (v 0) (X - a 1) (v 1) +
        Real.sqrt (gaussianFusionVar (v 0) (v 1)) * ξ ⟨0, by decide⟩ := by
  simp only [chainlessPath_apply, dyadicTreeEquiv_symm_apply, dyadicTreeOfVec_succ,
    dyadicTreeOfVec_zero, dyadicInterpolatePath_succ, dyadicInterpolatePath_zero]
  simp [glueDyadicPath_apply, dyadicLeftHalf_apply, dyadicRightHalf_apply]

/-- Counterexample to the printed convergence criterion $K T M < 1$ in Section 2 (`CT09regular.tex`,
lines 222–227, where $M$ is the maximum norm of the vectors $\mathbf{x}^{j+1} - \mathbf{x}^j$
across all iterates $j \in \mathbb{N}$): for the smooth linear drift $f(z, t) = \frac{4}{3}z$
($K = 4/3$, $T = 1$, $k = 1$, $\delta = 1/2$, $\sigma = 1$) under `balancedImplicitDrift` and
`balancedImplicitVar` with $\xi = 0$ and initial path $x^{(0)} = (0, 1/8, 0)$, the implicit factor
satisfies $1 - \delta f'(z) = 1/3 > 0$, every iterate step has constant sup-norm
$\|T^{[n+1]}(x^{(0)}) - T^{[n]}(x^{(0)})\|_\infty = M = 1/4$ for all $n \in \mathbb{N}$ with
$K \cdot 1 \cdot M = 1/3 < 1$, yet $T^{[n]}(x^{(0)}) = (0, (-1)^n / 8, 0)$ oscillates with
period $2$ and fails to converge. -/
theorem errata_ktm_lt_one_counterexample :
    let f : ℝ → ℝ → ℝ := fun z _ ↦ (4 / 3 : ℝ) * z
    let K : ℝ≥0 := 4 / 3
    let δ : ℝ := 1 / 2 ^ 1
    let T : (Fin (2 ^ 1 + 1) → ℝ) → (Fin (2 ^ 1 + 1) → ℝ) :=
      nonlinearPathIterate 1 0 0
        (fun y i ↦ balancedImplicitDrift f δ i (y i.castSucc))
        (fun y i ↦ balancedImplicitVar f 1 δ i (y i.castSucc)) 0
    let xInit : Fin (2 ^ 1 + 1) → ℝ := ![0, 1 / 8, 0]
    let M : ℝ := 1 / 4
    (∀ t : ℝ, LipschitzWith K (fun z ↦ f z t)) ∧
      (∀ z : ℝ, ∀ i : Fin (2 ^ 1),
        0 < 1 - δ * deriv (fun u ↦ f u (i * δ)) z ∧ 0 < balancedImplicitVar f 1 δ i z) ∧
      (∀ n : ℕ, ‖WithLp.toLp ⊤ (T^[n + 1] xInit - T^[n] xInit)‖ = M) ∧
      0 < M ∧ (K : ℝ) * 1 * M < 1 ∧
      T xInit = ![0, -1 / 8, 0] ∧ T (T xInit) = xInit ∧
      ¬ ∃ xLim : PiLp ⊤ (fun _ : Fin (2 ^ 1 + 1) ↦ ℝ),
        Filter.Tendsto (fun n : ℕ ↦ WithLp.toLp ⊤ (T^[n] xInit))
          Filter.atTop (nhds xLim) := by
  dsimp only
  let f : ℝ → ℝ → ℝ := fun z _ ↦ (4 / 3 : ℝ) * z
  let δ : ℝ := 1 / 2 ^ 1
  let T : (Fin (2 ^ 1 + 1) → ℝ) → (Fin (2 ^ 1 + 1) → ℝ) :=
    nonlinearPathIterate 1 0 0
      (fun y i ↦ balancedImplicitDrift f δ i (y i.castSucc))
      (fun y i ↦ balancedImplicitVar f 1 δ i (y i.castSucc)) 0
  let xInit : Fin (2 ^ 1 + 1) → ℝ := ![0, 1 / 8, 0]
  have hderiv : ∀ z : ℝ, ∀ i : Fin (2 ^ 1), deriv (fun u ↦ f u (i * δ)) z = 4 / 3 := fun z _ ↦ by
    have hd := ((hasDerivAt_id z).const_mul (4 / 3 : ℝ)).deriv
    simpa only [f, id_eq, mul_one] using hd
  have hlip : ∀ t : ℝ, LipschitzWith (4 / 3 : ℝ≥0) (fun z ↦ f z t) := fun _ ↦ by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    simp only [f, Real.dist_eq, ← mul_sub, abs_mul]
    push_cast; norm_num
  have hvar : ∀ z : ℝ, ∀ i : Fin (2 ^ 1), balancedImplicitVar f 1 δ i z = 9 / 2 := fun z i ↦ by
    rw [balancedImplicitVar_apply, hderiv z i]
    norm_num [δ]
  have hdrift : ∀ z : ℝ, ∀ i : Fin (2 ^ 1), balancedImplicitDrift f δ i z = 2 * z := fun z i ↦ by
    rw [balancedImplicitDrift_apply, hderiv z i]
    dsimp only [f, δ]
    ring
  have hstep : ∀ c : ℝ, T ![0, c, 0] = ![0, -c, 0] := fun c ↦ by
    ext j
    fin_cases j
    · simpa [T] using chainlessPath_zero 1 0 0 _ _ _
    · change chainlessPath 1 0 0 _ _ 0 1 = -c
      rw [chainlessPath_one_mid]
      simp only [hdrift, hvar, Fin.castSucc_zero, Fin.castSucc_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.zero_apply, mul_zero, add_zero, gaussianFusionMean_apply]
      ring
    · simpa [T] using chainlessPath_last 1 0 0 _ _ _
  have hiter : ∀ n : ℕ, T^[n] xInit = ![0, (-1 : ℝ) ^ n / 8, 0] := fun n ↦ by
    induction n with
    | zero => ext j; fin_cases j <;> norm_num [xInit]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, hstep]
      ext j
      fin_cases j
      · simp
      · change -((-1 : ℝ) ^ n / 8) = (-1 : ℝ) ^ (n + 1) / 8; rw [pow_succ]; ring
      · simp
  have hnorm_diff : ∀ n : ℕ,
      ‖WithLp.toLp ⊤ (T^[n + 1] xInit - T^[n] xInit)‖ = 1 / 4 := fun n ↦ by
    have hsub : T^[n + 1] xInit - T^[n] xInit = ![0, -((-1 : ℝ) ^ n) / 4, 0] := by
      rw [hiter (n + 1), hiter n]
      ext j
      fin_cases j
      · simp
      · change (-1 : ℝ) ^ (n + 1) / 8 - (-1 : ℝ) ^ n / 8 = -((-1 : ℝ) ^ n) / 4
        rw [pow_succ]; ring
      · simp
    have habs : |-((-1 : ℝ) ^ n) / 4| = 1 / 4 := by
      rw [abs_div, abs_neg, abs_pow, abs_neg, abs_one, one_pow]; norm_num
    rw [hsub, PiLp.norm_eq_ciSup]
    apply le_antisymm
    · refine ciSup_le fun j ↦ ?_
      fin_cases j
      · change |(0 : ℝ)| ≤ 1 / 4; norm_num
      · change |-((-1 : ℝ) ^ n) / 4| ≤ 1 / 4; rw [habs]
      · change |(0 : ℝ)| ≤ 1 / 4; norm_num
    · refine le_trans ?_ (le_ciSup (Finite.bddAbove_range _) (1 : Fin 3))
      change (1 / 4 : ℝ) ≤ |-((-1 : ℝ) ^ n) / 4|
      rw [habs]
  have hTx : T xInit = ![0, -1 / 8, 0] := by
    simpa only [neg_div] using hstep (1 / 8)
  have hTTx : T (T xInit) = xInit := by
    rw [hTx, hstep (-1 / 8)]
    ext j; fin_cases j <;> norm_num [xInit]
  refine ⟨hlip, fun z i ↦ ⟨by rw [hderiv z i]; norm_num [δ], by rw [hvar z i]; norm_num⟩,
    hnorm_diff, by norm_num, by push_cast; norm_num, hTx, hTTx, ?_⟩
  rintro ⟨xLim, hlim⟩
  let u : ℕ → PiLp ⊤ (fun _ : Fin (2 ^ 1 + 1) ↦ ℝ) := fun n ↦ WithLp.toLp ⊤ (T^[n] xInit)
  have hlim_u : Filter.Tendsto u Filter.atTop (nhds xLim) := hlim
  have hsub0 : Filter.Tendsto (fun n : ℕ ↦ ‖u (n + 1) - u n‖) Filter.atTop (nhds ‖xLim - xLim‖) :=
    (((Filter.tendsto_add_atTop_iff_nat 1).mpr hlim_u).sub hlim_u).norm
  have hu_diff : (fun n : ℕ ↦ ‖u (n + 1) - u n‖) = fun _ : ℕ ↦ (1 / 4 : ℝ) :=
    funext fun n ↦ by simpa only [u, ← WithLp.toLp_sub] using hnorm_diff n
  rw [hu_diff, sub_self, norm_zero] at hsub0
  have h14 : (1 / 4 : ℝ) = 0 := tendsto_const_nhds_iff.mp hsub0
  norm_num at h14

/-- For the smooth globally $(1/4)$-Lipschitz drift `sinDrift` ($K T = 1/4 < 1$) under
state-dependent `balancedImplicitDrift` and `balancedImplicitVar` ($k = 1$, $\delta = 1/2$,
$\sigma = 1$), there is **no** innovation-independent Lipschitz constant $C \in \mathbb{R}$ valid
across all unbounded reference draws $\xi \in \mathbb{R}^{2^1 - 1}$ (and hence no uniform
`ContractingWith c` constant across all $\xi$), justifying the bounded-innovation hypothesis
`∀ r, |ξ r| ≤ R` in `contractingWith_nonlinearPathIterate_var`. -/
theorem errata_variable_variance_no_unbounded_xi_contraction :
    let f : ℝ → ℝ → ℝ := fun z _ ↦ sinDrift z
    let δ : ℝ := 1 / 2 ^ 1
    let T : (Fin (2 ^ 1 - 1) → ℝ) → (Fin (2 ^ 1 + 1) → ℝ) → (Fin (2 ^ 1 + 1) → ℝ) :=
      fun ξ ↦ nonlinearPathIterate 1 0 0
        (fun y i ↦ balancedImplicitDrift f δ i (y i.castSucc))
        (fun y i ↦ balancedImplicitVar f 1 δ i (y i.castSucc)) ξ
    (∀ C : ℝ, ∃ (ξ : Fin (2 ^ 1 - 1) → ℝ) (x y : Fin (2 ^ 1 + 1) → ℝ),
        WithLp.toLp ⊤ x ≠ WithLp.toLp ⊤ y ∧
        C * ‖WithLp.toLp ⊤ (x - y)‖ < ‖WithLp.toLp ⊤ (T ξ x - T ξ y)‖) ∧
      ¬ ∃ c : ℝ≥0, ∀ ξ : Fin (2 ^ 1 - 1) → ℝ,
        ContractingWith c (fun x : PiLp ⊤ (fun _ : Fin (2 ^ 1 + 1) ↦ ℝ) ↦
          WithLp.toLp ⊤ (T ξ x)) := by
  dsimp only
  let f : ℝ → ℝ → ℝ := fun z _ ↦ sinDrift z
  let δ : ℝ := 1 / 2 ^ 1
  let T : (Fin (2 ^ 1 - 1) → ℝ) → (Fin (2 ^ 1 + 1) → ℝ) → (Fin (2 ^ 1 + 1) → ℝ) :=
    fun ξ ↦ nonlinearPathIterate 1 0 0
      (fun y i ↦ balancedImplicitDrift f δ i (y i.castSucc))
      (fun y i ↦ balancedImplicitVar f 1 δ i (y i.castSucc)) ξ
  let x : Fin (2 ^ 1 + 1) → ℝ := ![0, 0, 0]
  let y : Fin (2 ^ 1 + 1) → ℝ := ![0, Real.pi / 2, 0]
  have hderiv : ∀ z : ℝ, ∀ i : Fin (2 ^ 1),
      deriv (fun u ↦ f u (i * δ)) z = (1 / 4 : ℝ) * Real.cos z := fun z _ ↦
    ((Real.hasDerivAt_sin z).const_mul (1 / 4 : ℝ)).deriv
  have hvx0 : balancedImplicitVar f 1 δ 0 (x 0) = 32 / 49 := by
    rw [balancedImplicitVar_apply, hderiv (x 0) 0]
    simp [x, δ]
    norm_num
  have hvx1 : balancedImplicitVar f 1 δ 1 (x 1) = 32 / 49 := by
    rw [balancedImplicitVar_apply, hderiv (x 1) 1]
    simp [x, δ]
    norm_num
  have hvy0 : balancedImplicitVar f 1 δ 0 (y 0) = 32 / 49 := by
    rw [balancedImplicitVar_apply, hderiv (y 0) 0]
    simp [y, δ]
    norm_num
  have hvy1 : balancedImplicitVar f 1 δ 1 (y 1) = 1 / 2 := by
    rw [balancedImplicitVar_apply, hderiv (y 1) 1]
    simp [y, δ]
  set sx := Real.sqrt (gaussianFusionVar (32 / 49) (32 / 49))
  set sy := Real.sqrt (gaussianFusionVar (32 / 49) (1 / 2))
  have hs_ne : sx - sy ≠ 0 := by
    intro hsub
    have hsq := congrArg (fun u : ℝ ↦ u ^ 2) (sub_eq_zero.mp hsub)
    dsimp only [sx, sy] at hsq
    rw [Real.sq_sqrt (by rw [gaussianFusionVar_apply]; positivity),
      Real.sq_sqrt (by rw [gaussianFusionVar_apply]; positivity),
      gaussianFusionVar_apply, gaussianFusionVar_apply] at hsq
    norm_num at hsq
  have hxy_ne : WithLp.toLp ⊤ x ≠ WithLp.toLp ⊤ y := by
    intro h
    have h1 := congrFun (congrArg WithLp.ofLp h) 1
    simp [x, y] at h1
    linarith [Real.pi_pos]
  have hmain : ∀ C : ℝ, ∃ (ξ : Fin (2 ^ 1 - 1) → ℝ) (u v : Fin (2 ^ 1 + 1) → ℝ),
      WithLp.toLp ⊤ u ≠ WithLp.toLp ⊤ v ∧
      C * ‖WithLp.toLp ⊤ (u - v)‖ < ‖WithLp.toLp ⊤ (T ξ u - T ξ v)‖ := fun C ↦ by
    set mDiff :=
      gaussianFusionMean (0 + balancedImplicitDrift f δ 0 (x 0)) (32 / 49)
        (0 - balancedImplicitDrift f δ 1 (x 1)) (32 / 49) -
      gaussianFusionMean (0 + balancedImplicitDrift f δ 0 (y 0)) (32 / 49)
        (0 - balancedImplicitDrift f δ 1 (y 1)) (1 / 2)
    let ξval : ℝ := (|mDiff| + |C| * ‖WithLp.toLp ⊤ (x - y)‖ + 1) / (sx - sy)
    let ξ : Fin (2 ^ 1 - 1) → ℝ := fun _ ↦ ξval
    refine ⟨ξ, x, y, hxy_ne, ?_⟩
    have hmid : T ξ x 1 - T ξ y 1 = mDiff + (sx - sy) * ξval := by
      change chainlessPath 1 0 0 _ _ ξ 1 - chainlessPath 1 0 0 _ _ ξ 1 = _
      rw [chainlessPath_one_mid, chainlessPath_one_mid]
      simp only [Fin.castSucc_zero, Fin.castSucc_one, Fin.val_zero, Fin.val_one,
        hvx0, hvx1, hvy0, hvy1, ξ]
      dsimp only [mDiff, sx, sy]
      ring
    have hmul : (sx - sy) * ξval = |mDiff| + |C| * ‖WithLp.toLp ⊤ (x - y)‖ + 1 :=
      mul_div_cancel₀ _ hs_ne
    have habs_ge : |C| * ‖WithLp.toLp ⊤ (x - y)‖ + 1 ≤ |T ξ x 1 - T ξ y 1| := by
      rw [hmid, hmul]
      have htri := abs_sub_abs_le_abs_sub (|mDiff| + |C| * ‖WithLp.toLp ⊤ (x - y)‖ + 1) (-mDiff)
      rw [sub_neg_eq_add, abs_neg, add_comm _ mDiff] at htri
      have hpos : 0 ≤ |mDiff| + |C| * ‖WithLp.toLp ⊤ (x - y)‖ + 1 := by positivity
      rw [abs_of_nonneg hpos] at htri
      linarith
    have hle_norm : |T ξ x 1 - T ξ y 1| ≤ ‖WithLp.toLp ⊤ (T ξ x - T ξ y)‖ :=
      PiLp.norm_apply_le (WithLp.toLp ⊤ (T ξ x - T ξ y)) 1
    have hC_le : C * ‖WithLp.toLp ⊤ (x - y)‖ ≤ |C| * ‖WithLp.toLp ⊤ (x - y)‖ :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)
    linarith
  refine ⟨hmain, ?_⟩
  rintro ⟨c, hc⟩
  obtain ⟨ξ, u, v, _, hgt⟩ := hmain c
  have hle : ‖WithLp.toLp ⊤ (T ξ u - T ξ v)‖ ≤ c * ‖WithLp.toLp ⊤ (u - v)‖ := by
    have hd := (hc ξ).2.dist_le_mul (WithLp.toLp ⊤ u) (WithLp.toLp ⊤ v)
    simpa only [dist_eq_norm, ← WithLp.toLp_sub] using hd
  linarith

end Papers.arxiv_0905_2181
end
