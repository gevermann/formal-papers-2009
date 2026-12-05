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

public import Papers.arxiv_0905_2181.ShipAzimuthProblem
public import Papers.arxiv_0905_2181.StateSpaceAndGaussianFusion
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Variance

import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Orthogonal-Coordinate Linearized Gaussian Forward Filter Step

Formalization of the orthogonal-coordinate linearized Gaussian forward filter step, inverse
rotation covariance structure, and nonlinear azimuth fixed-point posterior identities from
Section 4 of Chorin and Tu, *"Non-Bayesian particle filters"* (`arXiv:0905.2181v1`), under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-0905.2181».constraintRotation`, `Papers.«arxiv-0905.2181».constraintRotationEquiv`,
  `Papers.«arxiv-0905.2181».etaCoord`, `Papers.«arxiv-0905.2181».etaOrthoCoord`,
  `Papers.«arxiv-0905.2181».etaCoord_sq_add_etaOrthoCoord_sq`,
  `Papers.«arxiv-0905.2181».covariance_etaCoord_etaOrthoCoord_eq_zero`, and
  `Papers.«arxiv-0905.2181».covariance_etaCoord_etaOrthoCoord_eq_zero_gaussianReal`: proper planar
  rotation into the linearized constraint coordinate $\eta$ and orthogonal coordinate $\eta_+$,
  isometric norm preservation, and zero covariance under independent equal-variance increments.
* `Papers.«arxiv-0905.2181».linearizedObs`, `Papers.«arxiv-0905.2181».forwardObsMean`,
  `Papers.«arxiv-0905.2181».forwardObsVar`, `Papers.«arxiv-0905.2181».forwardPriorMean`,
  `Papers.«arxiv-0905.2181».forwardOrthoMean`, `Papers.«arxiv-0905.2181».forwardFusedEtaVar`,
  `Papers.«arxiv-0905.2181».forwardFusedEtaMean`, `Papers.«arxiv-0905.2181».forwardPhase`,
  `Papers.«arxiv-0905.2181».forwardStepUpdate`, `Papers.«arxiv-0905.2181».forwardMeanX`,
  `Papers.«arxiv-0905.2181».forwardMeanY`, `Papers.«arxiv-0905.2181».forwardVarX`,
  `Papers.«arxiv-0905.2181».forwardVarY`, `Papers.«arxiv-0905.2181».forwardCovXY`, and
  `Papers.«arxiv-0905.2181».forwardCovMatrix`: Taylor-linearized observation equation, conjugate
  one-dimensional Gaussian fusion parameters along $\eta$, inverse-rotated bivariate step update,
  and $2 \times 2$ posterior covariance matrix.
* `Papers.«arxiv-0905.2181».forwardStep_linearized_exponent_eq`,
  `Papers.«arxiv-0905.2181».forwardStep_reference_density_eq`,
  `Papers.«arxiv-0905.2181».forwardStep_fixedPoint_nonlinear_eq`,
  `Papers.«arxiv-0905.2181».forwardStep_fixedPoint_azimuth_eq`, and
  `Papers.«arxiv-0905.2181».forwardStep_hasLaw_multivariateGaussian`: exact completion-of-squares
  exponent diagonalization, reference-Gaussian density identity, nonlinear fixed-point posterior
  identities, and exact bivariate Gaussian law with non-zero off-diagonal covariance.
* `Papers.«arxiv-0905.2181».shipBenchmark_forwardStep_correlated` and
  `Papers.«arxiv-0905.2181».exists_forwardStep_fixedPoint_azimuth_benchmark`: benchmark
  verification of strictly non-diagonal covariance with positive determinant and non-degenerate
  exact fixed-point witness on `azimuth` with nonzero reference innovation $\xi = (1, -1)$.

## Source correspondence

* `CT09regular.tex` (compiled text before `\end{document}`):
  * Section 4 (lines 272–383, Eqs. (7)–(9)):
    `constraintRotation`, `constraintRotationEquiv`, `etaCoord`, `etaOrthoCoord`,
    `covariance_etaCoord_etaOrthoCoord_eq_zero`, `linearizedObs`, `forwardObsMean`,
    `forwardObsVar`, `forwardPriorMean`, `forwardOrthoMean`, `forwardFusedEtaVar`,
    `forwardFusedEtaMean`, `forwardPhase`, `forwardStepUpdate`, `forwardCovMatrix`,
    `forwardStep_linearized_exponent_eq`, `forwardStep_reference_density_eq`,
    `forwardStep_fixedPoint_nonlinear_eq`, `forwardStep_fixedPoint_azimuth_eq`,
    `forwardStep_hasLaw_multivariateGaussian`, `shipBenchmark_forwardStep_correlated`, and
    `exists_forwardStep_fixedPoint_azimuth_benchmark`.

## Formalization notes

* In Section 4 of `CT09regular.tex` (lines 352–369), the displayed fused mean $\bar{a}$
  transposes the variance weights $v_1$ and $v_2$ relative to $(a_1 v_2 + a_2 v_1) / (v_1 + v_2)$,
  the orthogonal coordinate $\eta_+^{j+1}$ swaps $dX^{j+1}$ and $dY^{j+1}$ relative to
  $(-f_y dX^{j+1} + f_x dY^{j+1}) / \sqrt{f_x^2 + f_y^2}$, and the bivariate increment formulas
  omit the cross-covariance $c_{xy} = f_x f_y (\bar{v} - \sigma) / (f_x^2 + f_y^2)$ induced by
  the inverse rotation $Q^\top$ whenever $f_x \ne 0$, $f_y \ne 0$, and $\bar{v} \ne \sigma$.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_0905_2181

/-! ### 1. Orthogonal Constraint Coordinates and Forward Filter Iteration -/

/-- Proper planar rotation matrix
$$Q(f_x, f_y) = \frac{1}{\sqrt{f_x^2 + f_y^2}}
\begin{pmatrix} f_x & f_y \\ -f_y & f_x \end{pmatrix}$$
aligning the first coordinate axis with the linearized constraint gradient $(f_x, f_y)$. -/
noncomputable def constraintRotation (fx fy : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let r := Real.sqrt (fx ^ 2 + fy ^ 2)
  Matrix.of ![![fx / r, fy / r], ![-fy / r, fx / r]]

/-- Definitional unfolding of `constraintRotation`. -/
lemma constraintRotation_def (fx fy : ℝ) :
    constraintRotation fx fy =
      let r := Real.sqrt (fx ^ 2 + fy ^ 2)
      Matrix.of ![![fx / r, fy / r], ![-fy / r, fx / r]] := rfl

/-- Entrywise evaluation of `constraintRotation`. -/
@[simp, grind =] lemma constraintRotation_apply (fx fy : ℝ) (i j : Fin 2) :
    constraintRotation fx fy i j =
      let r := Real.sqrt (fx ^ 2 + fy ^ 2)
      (!![fx / r, fy / r; -fy / r, fx / r] : Matrix (Fin 2) (Fin 2) ℝ) i j := rfl

private lemma radius_sq_eq {fx fy : ℝ} (h : fx ≠ 0 ∨ fy ≠ 0) :
    Real.sqrt (fx ^ 2 + fy ^ 2) ^ 2 = fx ^ 2 + fy ^ 2 :=
  Real.sq_sqrt (by rcases h with h0 | h1 <;> positivity)

/-- Right orthogonality $Q Q^\top = I_2$ of `constraintRotation` whenever
$f_x \ne 0 \lor f_y \ne 0$. -/
theorem constraintRotation_mul_transpose {fx fy : ℝ} (h : fx ≠ 0 ∨ fy ≠ 0) :
    constraintRotation fx fy * (constraintRotation fx fy)ᵀ = 1 := by
  have hr2 : Real.sqrt (fx ^ 2 + fy ^ 2) ^ 2 = fx ^ 2 + fy ^ 2 := radius_sq_eq h
  have hne : fx ^ 2 + fy ^ 2 ≠ 0 := by rcases h with h0 | h1 <;> positivity
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, constraintRotation_apply,
      Matrix.one_apply, Fin.sum_univ_two, Matrix.of_apply] <;> dsimp
  · rw [show fx / √(fx ^ 2 + fy ^ 2) * (fx / √(fx ^ 2 + fy ^ 2)) +
        fy / √(fx ^ 2 + fy ^ 2) * (fy / √(fx ^ 2 + fy ^ 2)) =
        (fx ^ 2 + fy ^ 2) / √(fx ^ 2 + fy ^ 2) ^ 2 by ring, hr2, div_self hne]
  · ring
  · ring
  · rw [show -fy / √(fx ^ 2 + fy ^ 2) * (-fy / √(fx ^ 2 + fy ^ 2)) +
        fx / √(fx ^ 2 + fy ^ 2) * (fx / √(fx ^ 2 + fy ^ 2)) =
        (fx ^ 2 + fy ^ 2) / √(fx ^ 2 + fy ^ 2) ^ 2 by ring, hr2, div_self hne]

/-- Left orthogonality $Q^\top Q = I_2$ of `constraintRotation` whenever
$f_x \ne 0 \lor f_y \ne 0$. -/
theorem transpose_mul_constraintRotation {fx fy : ℝ} (h : fx ≠ 0 ∨ fy ≠ 0) :
    (constraintRotation fx fy)ᵀ * constraintRotation fx fy = 1 := by
  have hr2 : Real.sqrt (fx ^ 2 + fy ^ 2) ^ 2 = fx ^ 2 + fy ^ 2 := radius_sq_eq h
  have hne : fx ^ 2 + fy ^ 2 ≠ 0 := by rcases h with h0 | h1 <;> positivity
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, constraintRotation_apply,
      Matrix.one_apply, Fin.sum_univ_two, Matrix.of_apply] <;> dsimp
  · rw [show fx / √(fx ^ 2 + fy ^ 2) * (fx / √(fx ^ 2 + fy ^ 2)) +
        -fy / √(fx ^ 2 + fy ^ 2) * (-fy / √(fx ^ 2 + fy ^ 2)) =
        (fx ^ 2 + fy ^ 2) / √(fx ^ 2 + fy ^ 2) ^ 2 by ring, hr2, div_self hne]
  · ring
  · ring
  · rw [show fy / √(fx ^ 2 + fy ^ 2) * (fy / √(fx ^ 2 + fy ^ 2)) +
        fx / √(fx ^ 2 + fy ^ 2) * (fx / √(fx ^ 2 + fy ^ 2)) =
        (fx ^ 2 + fy ^ 2) / √(fx ^ 2 + fy ^ 2) ^ 2 by ring, hr2, div_self hne]

/-- Unit determinant $\det Q = 1$ of `constraintRotation` whenever $f_x \ne 0 \lor f_y \ne 0$. -/
theorem det_constraintRotation {fx fy : ℝ} (h : fx ≠ 0 ∨ fy ≠ 0) :
    (constraintRotation fx fy).det = 1 := by
  have hr2 : Real.sqrt (fx ^ 2 + fy ^ 2) ^ 2 = fx ^ 2 + fy ^ 2 := radius_sq_eq h
  have hne : fx ^ 2 + fy ^ 2 ≠ 0 := by rcases h with h0 | h1 <;> positivity
  rw [Matrix.det_fin_two]
  simp only [constraintRotation_apply, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show fx / √(fx ^ 2 + fy ^ 2) * (fx / √(fx ^ 2 + fy ^ 2)) -
      fy / √(fx ^ 2 + fy ^ 2) * (-fy / √(fx ^ 2 + fy ^ 2)) =
      (fx ^ 2 + fy ^ 2) / √(fx ^ 2 + fy ^ 2) ^ 2 by ring, hr2, div_self hne]

/-- Constraint-aligned coordinate $\eta = (f_x \, dX + f_y \, dY) / \sqrt{f_x^2 + f_y^2}$. -/
noncomputable def etaCoord (fx fy dX dY : ℝ) : ℝ :=
  (fx * dX + fy * dY) / Real.sqrt (fx ^ 2 + fy ^ 2)

/-- Definitional unfolding of `etaCoord`. -/
lemma etaCoord_def (fx fy dX dY : ℝ) :
    etaCoord fx fy dX dY = (fx * dX + fy * dY) / Real.sqrt (fx ^ 2 + fy ^ 2) := rfl

/-- Evaluation of `etaCoord`. -/
@[simp, grind =] lemma etaCoord_apply (fx fy dX dY : ℝ) :
    etaCoord fx fy dX dY = (fx * dX + fy * dY) / Real.sqrt (fx ^ 2 + fy ^ 2) := rfl

/-- Orthogonal constraint coordinate
$\eta_+ = (-f_y \, dX + f_x \, dY) / \sqrt{f_x^2 + f_y^2}$. -/
noncomputable def etaOrthoCoord (fx fy dX dY : ℝ) : ℝ :=
  (-fy * dX + fx * dY) / Real.sqrt (fx ^ 2 + fy ^ 2)

/-- Definitional unfolding of `etaOrthoCoord`. -/
lemma etaOrthoCoord_def (fx fy dX dY : ℝ) :
    etaOrthoCoord fx fy dX dY = (-fy * dX + fx * dY) / Real.sqrt (fx ^ 2 + fy ^ 2) := rfl

/-- Evaluation of `etaOrthoCoord`. -/
@[simp, grind =] lemma etaOrthoCoord_apply (fx fy dX dY : ℝ) :
    etaOrthoCoord fx fy dX dY = (-fy * dX + fx * dY) / Real.sqrt (fx ^ 2 + fy ^ 2) := rfl

/-- Rotational invariance of squared Euclidean norm:
$\eta(dX, dY)^2 + \eta_+(dX, dY)^2 = dX^2 + dY^2$ whenever $f_x \ne 0 \lor f_y \ne 0$. -/
theorem etaCoord_sq_add_etaOrthoCoord_sq {fx fy : ℝ} (h : fx ≠ 0 ∨ fy ≠ 0) (dX dY : ℝ) :
    etaCoord fx fy dX dY ^ 2 + etaOrthoCoord fx fy dX dY ^ 2 = dX ^ 2 + dY ^ 2 := by
  have hr2 : Real.sqrt (fx ^ 2 + fy ^ 2) ^ 2 = fx ^ 2 + fy ^ 2 := radius_sq_eq h
  have hne : fx ^ 2 + fy ^ 2 ≠ 0 := by rcases h with h0 | h1 <;> positivity
  rw [etaCoord_apply, etaOrthoCoord_apply,
    show ((fx * dX + fy * dY) / √(fx ^ 2 + fy ^ 2)) ^ 2 +
        ((-fy * dX + fx * dY) / √(fx ^ 2 + fy ^ 2)) ^ 2 =
        ((fx ^ 2 + fy ^ 2) * (dX ^ 2 + dY ^ 2)) / √(fx ^ 2 + fy ^ 2) ^ 2 by ring,
    hr2, mul_div_cancel_left₀ _ hne]

private lemma toEuclideanLin_comp_eq_mul (A B : Matrix (Fin 2) (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    A.toEuclideanLin (B.toEuclideanLin x) = (A * B).toEuclideanLin x := by
  ext i
  fin_cases i <;> simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Linear isometric equivalence $\mathbb{R}^2 \simeq_{\mathrm{li}} \mathbb{R}^2$ induced by
the constraint rotation matrix `constraintRotation fx fy` whenever $f_x \ne 0 \lor f_y \ne 0$. -/
noncomputable def constraintRotationEquiv (fx fy : ℝ) (h : fx ≠ 0 ∨ fy ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toLinearMap := (constraintRotation fx fy).toEuclideanLin
  invFun := (constraintRotation fx fy)ᵀ.toEuclideanLin
  left_inv x := by
    change (constraintRotation fx fy)ᵀ.toEuclideanLin
        ((constraintRotation fx fy).toEuclideanLin x) = x
    rw [toEuclideanLin_comp_eq_mul, transpose_mul_constraintRotation h]
    simp
  right_inv y := by
    change (constraintRotation fx fy).toEuclideanLin
        ((constraintRotation fx fy)ᵀ.toEuclideanLin y) = y
    rw [toEuclideanLin_comp_eq_mul, constraintRotation_mul_transpose h]
    simp
  norm_map' x := by
    change ‖(constraintRotation fx fy).toEuclideanLin x‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    have h0 : (constraintRotation fx fy).toEuclideanLin x 0 = etaCoord fx fy (x 0) (x 1) := by
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    have h1 : (constraintRotation fx fy).toEuclideanLin x 1 =
        etaOrthoCoord fx fy (x 0) (x 1) := by
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    rw [h0, h1, etaCoord_sq_add_etaOrthoCoord_sq h (x 0) (x 1)]

/-- Forward action of `constraintRotationEquiv`. -/
@[simp, grind =] lemma constraintRotationEquiv_apply (fx fy : ℝ) (h : fx ≠ 0 ∨ fy ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    constraintRotationEquiv fx fy h x = (constraintRotation fx fy).toEuclideanLin x := rfl

/-- Inverse action of `constraintRotationEquiv`. -/
@[simp, grind =] lemma constraintRotationEquiv_symm_apply (fx fy : ℝ) (h : fx ≠ 0 ∨ fy ≠ 0)
    (y : EuclideanSpace ℝ (Fin 2)) :
    (constraintRotationEquiv fx fy h).symm y =
      (constraintRotation fx fy)ᵀ.toEuclideanLin y := rfl

/-- Zero covariance between the rotated constraint coordinate $\eta$ and orthogonal coordinate
$\eta_+$ when $dX, dY \in L^2(P)$ are independent with equal variance $\sigma$. -/
theorem covariance_etaCoord_etaOrthoCoord_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (fx fy σ : ℝ) {dX dY : Ω → ℝ}
    (hdX : MemLp dX 2 P) (hdY : MemLp dY 2 P)
    (hind : ProbabilityTheory.IndepFun dX dY P)
    (hvX : Var[dX; P] = σ) (hvY : Var[dY; P] = σ) :
    cov[fun ω ↦ etaCoord fx fy (dX ω) (dY ω),
      fun ω ↦ etaOrthoCoord fx fy (dX ω) (dY ω); P] = 0 := by
  let r : ℝ := Real.sqrt (fx ^ 2 + fy ^ 2)
  let cx : ℝ := fx / r
  let cy : ℝ := fy / r
  have h1 : (fun ω ↦ etaCoord fx fy (dX ω) (dY ω)) =
      (fun ω ↦ cx * dX ω) + (fun ω ↦ cy * dY ω) := by
    ext ω; simp only [etaCoord_apply, Pi.add_apply, r, cx, cy]; ring
  have h2 : (fun ω ↦ etaOrthoCoord fx fy (dX ω) (dY ω)) =
      (fun ω ↦ (-cy) * dX ω) + (fun ω ↦ cx * dY ω) := by
    ext ω; simp only [etaOrthoCoord_apply, Pi.add_apply, r, cx, cy]; ring
  rw [h1, h2,
    ProbabilityTheory.covariance_add_left (hdX.const_mul cx) (hdY.const_mul cy)
      ((hdX.const_mul (-cy)).add (hdY.const_mul cx)),
    ProbabilityTheory.covariance_add_right (hdX.const_mul cx) (hdX.const_mul (-cy))
      (hdY.const_mul cx),
    ProbabilityTheory.covariance_add_right (hdY.const_mul cy) (hdX.const_mul (-cy))
      (hdY.const_mul cx)]
  simp only [ProbabilityTheory.covariance_const_mul_left,
    ProbabilityTheory.covariance_const_mul_right]
  rw [ProbabilityTheory.covariance_self hdX.aemeasurable, hvX,
    ProbabilityTheory.covariance_self hdY.aemeasurable, hvY,
    hind.covariance_eq_zero hdX hdY, hind.symm.covariance_eq_zero hdY hdX]
  ring

/-- Zero covariance between the rotated constraint coordinate $\eta$ and orthogonal coordinate
$\eta_+$ when $dX \sim \mathcal{N}(m_x, \sigma)$ and $dY \sim \mathcal{N}(m_y, \sigma)$ are
independent real Gaussian random variables with equal variance $\sigma$. -/
theorem covariance_etaCoord_etaOrthoCoord_eq_zero_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (fx fy mx my : ℝ) (σ : ℝ≥0) {dX dY : Ω → ℝ}
    (hX : ProbabilityTheory.HasLaw dX (ProbabilityTheory.gaussianReal mx σ) P)
    (hY : ProbabilityTheory.HasLaw dY (ProbabilityTheory.gaussianReal my σ) P)
    (hind : ProbabilityTheory.IndepFun dX dY P) :
    cov[fun ω ↦ etaCoord fx fy (dX ω) (dY ω),
      fun ω ↦ etaOrthoCoord fx fy (dX ω) (dY ω); P] = 0 := by
  have hdX : MemLp dX 2 P := (memLp_map_measure_iff aestronglyMeasurable_id
    hX.aemeasurable).mp (hX.map_eq ▸ ProbabilityTheory.memLp_id_gaussianReal 2)
  have hdY : MemLp dY 2 P := (memLp_map_measure_iff aestronglyMeasurable_id
    hY.aemeasurable).mp (hY.map_eq ▸ ProbabilityTheory.memLp_id_gaussianReal 2)
  have hvX : Var[dX; P] = σ := by
    rw [← Function.id_comp dX, ← ProbabilityTheory.variance_map aemeasurable_id hX.aemeasurable,
      hX.map_eq, ProbabilityTheory.variance_id_gaussianReal]
  have hvY : Var[dY; P] = σ := by
    rw [← Function.id_comp dY, ← ProbabilityTheory.variance_map aemeasurable_id hY.aemeasurable,
      hY.map_eq, ProbabilityTheory.variance_id_gaussianReal]
  exact covariance_etaCoord_etaOrthoCoord_eq_zero fx fy σ hdX hdY hind hvX hvY

/-- First-order Taylor linearization of the observation function around iterate $(dX^j, dY^j)$:
$f + f_x (dX - dX^j) + f_y (dY - dY^j)$. -/
def linearizedObs (f fx fy dXj dYj dX dY : ℝ) : ℝ := f + fx * (dX - dXj) + fy * (dY - dYj)

/-- Definitional unfolding of `linearizedObs`. -/
lemma linearizedObs_def (f fx fy dXj dYj dX dY : ℝ) :
    linearizedObs f fx fy dXj dYj dX dY = f + fx * (dX - dXj) + fy * (dY - dYj) := rfl

/-- Evaluation of `linearizedObs`. -/
@[simp, grind =] lemma linearizedObs_apply (f fx fy dXj dYj dX dY : ℝ) :
    linearizedObs f fx fy dXj dYj dX dY = f + fx * (dX - dXj) + fy * (dY - dYj) := rfl

/-- At a fixed point $(dX, dY) = (dX^j, dY^j)$, the linearized observation recovers $f$. -/
lemma linearizedObs_self (f fx fy dX dY : ℝ) :
    linearizedObs f fx fy dX dY dX dY = f := by simp [linearizedObs_apply]

/-- Observation-induced mean $a_1 = -(f - f_x dX^j - f_y dY^j - b^{n+1}) / \sqrt{f_x^2 + f_y^2}$
for the constraint coordinate $\eta$. -/
noncomputable def forwardObsMean (f fx fy dXj dYj bNext : ℝ) : ℝ :=
  -(f - fx * dXj - fy * dYj - bNext) / Real.sqrt (fx ^ 2 + fy ^ 2)

/-- Definitional unfolding of `forwardObsMean`. -/
lemma forwardObsMean_def (f fx fy dXj dYj bNext : ℝ) :
    forwardObsMean f fx fy dXj dYj bNext =
      -(f - fx * dXj - fy * dYj - bNext) / Real.sqrt (fx ^ 2 + fy ^ 2) := rfl

/-- Evaluation of `forwardObsMean`. -/
@[simp, grind =] lemma forwardObsMean_apply (f fx fy dXj dYj bNext : ℝ) :
    forwardObsMean f fx fy dXj dYj bNext =
      -(f - fx * dXj - fy * dYj - bNext) / Real.sqrt (fx ^ 2 + fy ^ 2) := rfl

/-- Observation-induced variance $v_1 = s / (f_x^2 + f_y^2)$ along $\eta$. -/
noncomputable def forwardObsVar (fx fy s : ℝ) : ℝ := s / (fx ^ 2 + fy ^ 2)

/-- Definitional unfolding of `forwardObsVar`. -/
lemma forwardObsVar_def (fx fy s : ℝ) : forwardObsVar fx fy s = s / (fx ^ 2 + fy ^ 2) := rfl

/-- Evaluation of `forwardObsVar`. -/
@[simp, grind =] lemma forwardObsVar_apply (fx fy s : ℝ) :
    forwardObsVar fx fy s = s / (fx ^ 2 + fy ^ 2) := rfl

/-- Strict positivity of $v_1 = s / (f_x^2 + f_y^2)$ when $f_x \ne 0 \lor f_y \ne 0$ and $s > 0$. -/
lemma forwardObsVar_pos {fx fy s : ℝ} (hxy : fx ≠ 0 ∨ fy ≠ 0) (hs : 0 < s) :
    0 < forwardObsVar fx fy s := by
  rw [forwardObsVar_apply]; rcases hxy with h0 | h1 <;> positivity

/-- Prior mean $a_2 = \eta(dX^n, dY^n)$ of the constraint coordinate from the state dynamics. -/
noncomputable def forwardPriorMean (fx fy dXn dYn : ℝ) : ℝ := etaCoord fx fy dXn dYn

/-- Definitional unfolding of `forwardPriorMean`. -/
lemma forwardPriorMean_def (fx fy dXn dYn : ℝ) :
    forwardPriorMean fx fy dXn dYn = etaCoord fx fy dXn dYn := rfl

/-- Evaluation of `forwardPriorMean`. -/
@[simp, grind =] lemma forwardPriorMean_apply (fx fy dXn dYn : ℝ) :
    forwardPriorMean fx fy dXn dYn = etaCoord fx fy dXn dYn := rfl

/-- Unobserved orthogonal mean $a_+ = \eta_+(dX^n, dY^n)$ preserved by the forward step. -/
noncomputable def forwardOrthoMean (fx fy dXn dYn : ℝ) : ℝ := etaOrthoCoord fx fy dXn dYn

/-- Definitional unfolding of `forwardOrthoMean`. -/
lemma forwardOrthoMean_def (fx fy dXn dYn : ℝ) :
    forwardOrthoMean fx fy dXn dYn = etaOrthoCoord fx fy dXn dYn := rfl

/-- Evaluation of `forwardOrthoMean`. -/
@[simp, grind =] lemma forwardOrthoMean_apply (fx fy dXn dYn : ℝ) :
    forwardOrthoMean fx fy dXn dYn = etaOrthoCoord fx fy dXn dYn := rfl

/-- Fused variance $\bar{v} = \frac{v_1 \sigma}{v_1 + \sigma}$ along the constraint coordinate
$\eta$. -/
noncomputable def forwardFusedEtaVar (fx fy σ s : ℝ) : ℝ :=
  gaussianFusionVar (forwardObsVar fx fy s) σ

/-- Definitional unfolding of `forwardFusedEtaVar`. -/
lemma forwardFusedEtaVar_def (fx fy σ s : ℝ) :
    forwardFusedEtaVar fx fy σ s = gaussianFusionVar (forwardObsVar fx fy s) σ := rfl

/-- Evaluation of `forwardFusedEtaVar`. -/
@[simp, grind =] lemma forwardFusedEtaVar_apply (fx fy σ s : ℝ) :
    forwardFusedEtaVar fx fy σ s = gaussianFusionVar (forwardObsVar fx fy s) σ := rfl

/-- Strict positivity of $\bar{v}$ when $f_x \ne 0 \lor f_y \ne 0$, $\sigma > 0$, and $s > 0$. -/
lemma forwardFusedEtaVar_pos {fx fy σ s : ℝ} (hxy : fx ≠ 0 ∨ fy ≠ 0)
    (hσ : 0 < σ) (hs : 0 < s) :
    0 < forwardFusedEtaVar fx fy σ s :=
  gaussianFusionVar_pos (forwardObsVar_pos hxy hs) hσ

/-- Fused mean $\bar{a} = \frac{a_1 \sigma + a_2 v_1}{v_1 + \sigma}$ along the constraint
coordinate $\eta$. -/
noncomputable def forwardFusedEtaMean (f fx fy dXn dYn σ s bNext dXj dYj : ℝ) : ℝ :=
  gaussianFusionMean (forwardObsMean f fx fy dXj dYj bNext) (forwardObsVar fx fy s)
    (forwardPriorMean fx fy dXn dYn) σ

/-- Definitional unfolding of `forwardFusedEtaMean`. -/
lemma forwardFusedEtaMean_def (f fx fy dXn dYn σ s bNext dXj dYj : ℝ) :
    forwardFusedEtaMean f fx fy dXn dYn σ s bNext dXj dYj =
      gaussianFusionMean (forwardObsMean f fx fy dXj dYj bNext) (forwardObsVar fx fy s)
        (forwardPriorMean fx fy dXn dYn) σ := rfl

/-- Evaluation of `forwardFusedEtaMean`. -/
@[simp, grind =] lemma forwardFusedEtaMean_apply (f fx fy dXn dYn σ s bNext dXj dYj : ℝ) :
    forwardFusedEtaMean f fx fy dXn dYn σ s bNext dXj dYj =
      gaussianFusionMean (forwardObsMean f fx fy dXj dYj bNext) (forwardObsVar fx fy s)
        (forwardPriorMean fx fy dXn dYn) σ := rfl

/-- Forward-step quadratic normalization phase
$\phi = \frac{(a_1 - a_2)^2}{2(v_1 + \sigma)}$. -/
noncomputable def forwardPhase (f fx fy dXn dYn σ s bNext dXj dYj : ℝ) : ℝ :=
  gaussianFusionPhase (forwardObsMean f fx fy dXj dYj bNext) (forwardObsVar fx fy s)
    (forwardPriorMean fx fy dXn dYn) σ

/-- Definitional unfolding of `forwardPhase`. -/
lemma forwardPhase_def (f fx fy dXn dYn σ s bNext dXj dYj : ℝ) :
    forwardPhase f fx fy dXn dYn σ s bNext dXj dYj =
      gaussianFusionPhase (forwardObsMean f fx fy dXj dYj bNext) (forwardObsVar fx fy s)
        (forwardPriorMean fx fy dXn dYn) σ := rfl

/-- Evaluation of `forwardPhase`. -/
@[simp, grind =] lemma forwardPhase_apply (f fx fy dXn dYn σ s bNext dXj dYj : ℝ) :
    forwardPhase f fx fy dXn dYn σ s bNext dXj dYj =
      gaussianFusionPhase (forwardObsMean f fx fy dXj dYj bNext) (forwardObsVar fx fy s)
        (forwardPriorMean fx fy dXn dYn) σ := rfl

/-- Nonnegativity of `forwardPhase` when $\sigma \ge 0$ and $s \ge 0$. -/
lemma forwardPhase_nonneg (f fx fy dXn dYn : ℝ) {σ s : ℝ} (hσ : 0 ≤ σ) (hs : 0 ≤ s)
    (bNext dXj dYj : ℝ) :
    0 ≤ forwardPhase f fx fy dXn dYn σ s bNext dXj dYj := by
  rw [forwardPhase_apply]
  exact gaussianFusionPhase_nonneg _ _ _ _ (by rw [forwardObsVar_apply]; positivity)

/-- Linearized forward filter update mapping standard normal reference samples $(\xi_1, \xi_2)$
to rotated increments $(\eta_{\mathrm{next}}, \eta_{+,\mathrm{next}}) =
(\bar{a} + \sqrt{\bar{v}}\,\xi_1,\, a_+ + \sqrt{\sigma}\,\xi_2)$ and applying the inverse
rotation $Q^\top$ to return $(dX_{\mathrm{next}}, dY_{\mathrm{next}})$. -/
noncomputable def forwardStepUpdate (f fx fy dXn dYn σ s bNext dXj dYj ξ₁ ξ₂ : ℝ) : ℝ × ℝ :=
  let r := Real.sqrt (fx ^ 2 + fy ^ 2)
  let ηNext := forwardFusedEtaMean f fx fy dXn dYn σ s bNext dXj dYj +
    Real.sqrt (forwardFusedEtaVar fx fy σ s) * ξ₁
  let ηPlusNext := forwardOrthoMean fx fy dXn dYn + Real.sqrt σ * ξ₂
  ((fx * ηNext - fy * ηPlusNext) / r, (fy * ηNext + fx * ηPlusNext) / r)

/-- Definitional unfolding of `forwardStepUpdate`. -/
lemma forwardStepUpdate_def (f fx fy dXn dYn σ s bNext dXj dYj ξ₁ ξ₂ : ℝ) :
    forwardStepUpdate f fx fy dXn dYn σ s bNext dXj dYj ξ₁ ξ₂ =
      let r := Real.sqrt (fx ^ 2 + fy ^ 2)
      let ηNext := forwardFusedEtaMean f fx fy dXn dYn σ s bNext dXj dYj +
        Real.sqrt (forwardFusedEtaVar fx fy σ s) * ξ₁
      let ηPlusNext := forwardOrthoMean fx fy dXn dYn + Real.sqrt σ * ξ₂
      ((fx * ηNext - fy * ηPlusNext) / r, (fy * ηNext + fx * ηPlusNext) / r) := rfl

/-- Evaluation of `forwardStepUpdate`. -/
@[simp, grind =] lemma forwardStepUpdate_apply (f fx fy dXn dYn σ s bNext dXj dYj ξ₁ ξ₂ : ℝ) :
    forwardStepUpdate f fx fy dXn dYn σ s bNext dXj dYj ξ₁ ξ₂ =
      let r := Real.sqrt (fx ^ 2 + fy ^ 2)
      let ηNext := forwardFusedEtaMean f fx fy dXn dYn σ s bNext dXj dYj +
        Real.sqrt (forwardFusedEtaVar fx fy σ s) * ξ₁
      let ηPlusNext := forwardOrthoMean fx fy dXn dYn + Real.sqrt σ * ξ₂
      ((fx * ηNext - fy * ηPlusNext) / r, (fy * ηNext + fx * ηPlusNext) / r) := rfl

private lemma etaCoord_forwardStepUpdate (f fx fy dXn dYn σ s bNext dXj dYj ξ₁ ξ₂ : ℝ)
    (hxy : fx ≠ 0 ∨ fy ≠ 0) :
    let res := forwardStepUpdate f fx fy dXn dYn σ s bNext dXj dYj ξ₁ ξ₂
    etaCoord fx fy res.1 res.2 =
      forwardFusedEtaMean f fx fy dXn dYn σ s bNext dXj dYj +
        Real.sqrt (forwardFusedEtaVar fx fy σ s) * ξ₁ := by
  have hr2 : Real.sqrt (fx ^ 2 + fy ^ 2) ^ 2 = fx ^ 2 + fy ^ 2 := radius_sq_eq hxy
  have hne : fx ^ 2 + fy ^ 2 ≠ 0 := by rcases hxy with h0 | h1 <;> positivity
  dsimp only; rw [forwardStepUpdate_apply, etaCoord_apply]
  set ηNext := forwardFusedEtaMean f fx fy dXn dYn σ s bNext dXj dYj +
    Real.sqrt (forwardFusedEtaVar fx fy σ s) * ξ₁
  set ηPlusNext := forwardOrthoMean fx fy dXn dYn + Real.sqrt σ * ξ₂
  rw [show (fx * ((fx * ηNext - fy * ηPlusNext) / √(fx ^ 2 + fy ^ 2)) +
      fy * ((fy * ηNext + fx * ηPlusNext) / √(fx ^ 2 + fy ^ 2))) / √(fx ^ 2 + fy ^ 2) =
      ((fx ^ 2 + fy ^ 2) * ηNext) / √(fx ^ 2 + fy ^ 2) ^ 2 by ring,
    hr2, mul_div_cancel_left₀ _ hne]

private lemma etaOrthoCoord_forwardStepUpdate (f fx fy dXn dYn σ s bNext dXj dYj ξ₁ ξ₂ : ℝ)
    (hxy : fx ≠ 0 ∨ fy ≠ 0) :
    let res := forwardStepUpdate f fx fy dXn dYn σ s bNext dXj dYj ξ₁ ξ₂
    etaOrthoCoord fx fy res.1 res.2 =
      forwardOrthoMean fx fy dXn dYn + Real.sqrt σ * ξ₂ := by
  have hr2 : Real.sqrt (fx ^ 2 + fy ^ 2) ^ 2 = fx ^ 2 + fy ^ 2 := radius_sq_eq hxy
  have hne : fx ^ 2 + fy ^ 2 ≠ 0 := by rcases hxy with h0 | h1 <;> positivity
  dsimp only; rw [forwardStepUpdate_apply, etaOrthoCoord_apply]
  set ηNext := forwardFusedEtaMean f fx fy dXn dYn σ s bNext dXj dYj +
    Real.sqrt (forwardFusedEtaVar fx fy σ s) * ξ₁
  set ηPlusNext := forwardOrthoMean fx fy dXn dYn + Real.sqrt σ * ξ₂
  rw [show (-fy * ((fx * ηNext - fy * ηPlusNext) / √(fx ^ 2 + fy ^ 2)) +
      fx * ((fy * ηNext + fx * ηPlusNext) / √(fx ^ 2 + fy ^ 2))) / √(fx ^ 2 + fy ^ 2) =
      ((fx ^ 2 + fy ^ 2) * ηPlusNext) / √(fx ^ 2 + fy ^ 2) ^ 2 by ring,
    hr2, mul_div_cancel_left₀ _ hne]

private lemma invRotation_etaCoord_etaOrthoCoord {fx fy : ℝ} (hxy : fx ≠ 0 ∨ fy ≠ 0)
    (dX dY : ℝ) :
    let r := Real.sqrt (fx ^ 2 + fy ^ 2)
    ((fx * etaCoord fx fy dX dY - fy * etaOrthoCoord fx fy dX dY) / r,
      (fy * etaCoord fx fy dX dY + fx * etaOrthoCoord fx fy dX dY) / r) = (dX, dY) := by
  have hr2 : Real.sqrt (fx ^ 2 + fy ^ 2) ^ 2 = fx ^ 2 + fy ^ 2 := radius_sq_eq hxy
  have hne : fx ^ 2 + fy ^ 2 ≠ 0 := by rcases hxy with h0 | h1 <;> positivity
  dsimp only; rw [etaCoord_apply, etaOrthoCoord_apply]
  ext <;> dsimp
  · rw [show (fx * ((fx * dX + fy * dY) / √(fx ^ 2 + fy ^ 2)) -
        fy * ((-fy * dX + fx * dY) / √(fx ^ 2 + fy ^ 2))) / √(fx ^ 2 + fy ^ 2) =
        (fx ^ 2 + fy ^ 2) * dX / √(fx ^ 2 + fy ^ 2) ^ 2 by ring,
      hr2, mul_div_cancel_left₀ _ hne]
  · rw [show (fy * ((fx * dX + fy * dY) / √(fx ^ 2 + fy ^ 2)) +
        fx * ((-fy * dX + fx * dY) / √(fx ^ 2 + fy ^ 2))) / √(fx ^ 2 + fy ^ 2) =
        (fx ^ 2 + fy ^ 2) * dY / √(fx ^ 2 + fy ^ 2) ^ 2 by ring,
      hr2, mul_div_cancel_left₀ _ hne]

/-- Marginal posterior mean $a_x = (f_x \bar{a} - f_y a_+) / \sqrt{f_x^2 + f_y^2}$ of $dX$. -/
noncomputable def forwardMeanX (f fx fy dXn dYn σ s bNext dXj dYj : ℝ) : ℝ :=
  (fx * forwardFusedEtaMean f fx fy dXn dYn σ s bNext dXj dYj -
      fy * forwardOrthoMean fx fy dXn dYn) / Real.sqrt (fx ^ 2 + fy ^ 2)

/-- Definitional unfolding of `forwardMeanX`. -/
lemma forwardMeanX_def (f fx fy dXn dYn σ s bNext dXj dYj : ℝ) :
    forwardMeanX f fx fy dXn dYn σ s bNext dXj dYj =
      (fx * forwardFusedEtaMean f fx fy dXn dYn σ s bNext dXj dYj -
          fy * forwardOrthoMean fx fy dXn dYn) / Real.sqrt (fx ^ 2 + fy ^ 2) := rfl

/-- Evaluation of `forwardMeanX`. -/
@[simp, grind =] lemma forwardMeanX_apply (f fx fy dXn dYn σ s bNext dXj dYj : ℝ) :
    forwardMeanX f fx fy dXn dYn σ s bNext dXj dYj =
      (fx * forwardFusedEtaMean f fx fy dXn dYn σ s bNext dXj dYj -
          fy * forwardOrthoMean fx fy dXn dYn) / Real.sqrt (fx ^ 2 + fy ^ 2) := rfl

/-- Marginal posterior mean $a_y = (f_y \bar{a} + f_x a_+) / \sqrt{f_x^2 + f_y^2}$ of $dY$. -/
noncomputable def forwardMeanY (f fx fy dXn dYn σ s bNext dXj dYj : ℝ) : ℝ :=
  (fy * forwardFusedEtaMean f fx fy dXn dYn σ s bNext dXj dYj +
      fx * forwardOrthoMean fx fy dXn dYn) / Real.sqrt (fx ^ 2 + fy ^ 2)

/-- Definitional unfolding of `forwardMeanY`. -/
lemma forwardMeanY_def (f fx fy dXn dYn σ s bNext dXj dYj : ℝ) :
    forwardMeanY f fx fy dXn dYn σ s bNext dXj dYj =
      (fy * forwardFusedEtaMean f fx fy dXn dYn σ s bNext dXj dYj +
          fx * forwardOrthoMean fx fy dXn dYn) / Real.sqrt (fx ^ 2 + fy ^ 2) := rfl

/-- Evaluation of `forwardMeanY`. -/
@[simp, grind =] lemma forwardMeanY_apply (f fx fy dXn dYn σ s bNext dXj dYj : ℝ) :
    forwardMeanY f fx fy dXn dYn σ s bNext dXj dYj =
      (fy * forwardFusedEtaMean f fx fy dXn dYn σ s bNext dXj dYj +
          fx * forwardOrthoMean fx fy dXn dYn) / Real.sqrt (fx ^ 2 + fy ^ 2) := rfl

/-- Marginal variance $v_x = (f_x^2 \bar{v} + f_y^2 \sigma) / (f_x^2 + f_y^2)$ of $dX$. -/
noncomputable def forwardVarX (fx fy vBar σ : ℝ) : ℝ :=
  (fx ^ 2 * vBar + fy ^ 2 * σ) / (fx ^ 2 + fy ^ 2)

/-- Definitional unfolding of `forwardVarX`. -/
lemma forwardVarX_def (fx fy vBar σ : ℝ) :
    forwardVarX fx fy vBar σ = (fx ^ 2 * vBar + fy ^ 2 * σ) / (fx ^ 2 + fy ^ 2) := rfl

/-- Evaluation of `forwardVarX`. -/
@[simp, grind =] lemma forwardVarX_apply (fx fy vBar σ : ℝ) :
    forwardVarX fx fy vBar σ = (fx ^ 2 * vBar + fy ^ 2 * σ) / (fx ^ 2 + fy ^ 2) := rfl

/-- Marginal variance $v_y = (f_y^2 \bar{v} + f_x^2 \sigma) / (f_x^2 + f_y^2)$ of $dY$. -/
noncomputable def forwardVarY (fx fy vBar σ : ℝ) : ℝ :=
  (fy ^ 2 * vBar + fx ^ 2 * σ) / (fx ^ 2 + fy ^ 2)

/-- Definitional unfolding of `forwardVarY`. -/
lemma forwardVarY_def (fx fy vBar σ : ℝ) :
    forwardVarY fx fy vBar σ = (fy ^ 2 * vBar + fx ^ 2 * σ) / (fx ^ 2 + fy ^ 2) := rfl

/-- Evaluation of `forwardVarY`. -/
@[simp, grind =] lemma forwardVarY_apply (fx fy vBar σ : ℝ) :
    forwardVarY fx fy vBar σ = (fy ^ 2 * vBar + fx ^ 2 * σ) / (fx ^ 2 + fy ^ 2) := rfl

/-- Off-diagonal cross-covariance $c_{xy} = f_x f_y (\bar{v} - \sigma) / (f_x^2 + f_y^2)$
between $dX_{\mathrm{next}}$ and $dY_{\mathrm{next}}$. -/
noncomputable def forwardCovXY (fx fy vBar σ : ℝ) : ℝ := fx * fy * (vBar - σ) / (fx ^ 2 + fy ^ 2)

/-- Definitional unfolding of `forwardCovXY`. -/
lemma forwardCovXY_def (fx fy vBar σ : ℝ) :
    forwardCovXY fx fy vBar σ = fx * fy * (vBar - σ) / (fx ^ 2 + fy ^ 2) := rfl

/-- Evaluation of `forwardCovXY`. -/
@[simp, grind =] lemma forwardCovXY_apply (fx fy vBar σ : ℝ) :
    forwardCovXY fx fy vBar σ = fx * fy * (vBar - σ) / (fx ^ 2 + fy ^ 2) := rfl

/-- Bivariate covariance matrix $Q^\top \mathrm{diag}(\bar{v}, \sigma) Q$ of the linearized
forward increment $(dX_{\mathrm{next}}, dY_{\mathrm{next}})$. -/
noncomputable def forwardCovMatrix (fx fy vBar σ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (constraintRotation fx fy)ᵀ * Matrix.diagonal ![vBar, σ] * constraintRotation fx fy

/-- Definitional unfolding of `forwardCovMatrix`. -/
lemma forwardCovMatrix_def (fx fy vBar σ : ℝ) :
    forwardCovMatrix fx fy vBar σ =
      (constraintRotation fx fy)ᵀ * Matrix.diagonal ![vBar, σ] * constraintRotation fx fy := rfl

/-- Evaluation of `forwardCovMatrix`. -/
@[simp, grind =] lemma forwardCovMatrix_apply (fx fy vBar σ : ℝ) :
    forwardCovMatrix fx fy vBar σ =
      (constraintRotation fx fy)ᵀ * Matrix.diagonal ![vBar, σ] * constraintRotation fx fy := rfl

private lemma forwardCovMatrix_eq_zero_of_sum_sq {fx fy : ℝ} (h : fx ^ 2 + fy ^ 2 = 0)
    (vBar σ : ℝ) : forwardCovMatrix fx fy vBar σ = 0 := by
  have hfx : fx = 0 := by nlinarith [sq_nonneg fx, sq_nonneg fy]
  have hfy : fy = 0 := by nlinarith [sq_nonneg fx, sq_nonneg fy]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [forwardCovMatrix_apply, hfx, hfy, Matrix.mul_apply, Fin.sum_univ_two]

private lemma forwardCovMatrix_eq_of_ne {fx fy : ℝ} (h : fx ^ 2 + fy ^ 2 ≠ 0) (vBar σ : ℝ) :
    forwardCovMatrix fx fy vBar σ =
      !![forwardVarX fx fy vBar σ, fx * fy * (vBar - σ) / (fx ^ 2 + fy ^ 2);
         fx * fy * (vBar - σ) / (fx ^ 2 + fy ^ 2), forwardVarY fx fy vBar σ] := by
  have hr2 : Real.sqrt (fx ^ 2 + fy ^ 2) ^ 2 = fx ^ 2 + fy ^ 2 := Real.sq_sqrt (by positivity)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [forwardCovMatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
      constraintRotation_apply, Matrix.diagonal_apply, forwardVarX_apply, forwardVarY_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    dsimp <;> (set r := √(fx ^ 2 + fy ^ 2); rw [← hr2]; ring)

/-- Top-left entry `(0, 0)` of `forwardCovMatrix` equals `forwardVarX`. -/
theorem forwardCovMatrix_apply_zero_zero (fx fy vBar σ : ℝ) :
    forwardCovMatrix fx fy vBar σ 0 0 = forwardVarX fx fy vBar σ := by
  by_cases h : fx ^ 2 + fy ^ 2 = 0
  · rw [forwardCovMatrix_eq_zero_of_sum_sq h]; simp [h]
  · rw [forwardCovMatrix_eq_of_ne h]; rfl

/-- Off-diagonal entry `(0, 1)` of `forwardCovMatrix` equals
$f_x f_y (\bar{v} - \sigma) / (f_x^2 + f_y^2)$. -/
theorem forwardCovMatrix_apply_zero_one (fx fy vBar σ : ℝ) :
    forwardCovMatrix fx fy vBar σ 0 1 = fx * fy * (vBar - σ) / (fx ^ 2 + fy ^ 2) := by
  by_cases h : fx ^ 2 + fy ^ 2 = 0
  · rw [forwardCovMatrix_eq_zero_of_sum_sq h]; simp [h]
  · rw [forwardCovMatrix_eq_of_ne h]; rfl

/-- Off-diagonal entry `(0, 1)` of `forwardCovMatrix` equals `forwardCovXY`. -/
theorem forwardCovMatrix_apply_zero_one_eq_forwardCovXY (fx fy vBar σ : ℝ) :
    forwardCovMatrix fx fy vBar σ 0 1 = forwardCovXY fx fy vBar σ :=
  forwardCovMatrix_apply_zero_one fx fy vBar σ

/-- Off-diagonal entry `(1, 0)` of `forwardCovMatrix` equals
$f_x f_y (\bar{v} - \sigma) / (f_x^2 + f_y^2)$. -/
theorem forwardCovMatrix_apply_one_zero (fx fy vBar σ : ℝ) :
    forwardCovMatrix fx fy vBar σ 1 0 = fx * fy * (vBar - σ) / (fx ^ 2 + fy ^ 2) := by
  by_cases h : fx ^ 2 + fy ^ 2 = 0
  · rw [forwardCovMatrix_eq_zero_of_sum_sq h]; simp [h]
  · rw [forwardCovMatrix_eq_of_ne h]; rfl

/-- Bottom-right entry `(1, 1)` of `forwardCovMatrix` equals `forwardVarY`. -/
theorem forwardCovMatrix_apply_one_one (fx fy vBar σ : ℝ) :
    forwardCovMatrix fx fy vBar σ 1 1 = forwardVarY fx fy vBar σ := by
  by_cases h : fx ^ 2 + fy ^ 2 = 0
  · rw [forwardCovMatrix_eq_zero_of_sum_sq h]; simp [h]
  · rw [forwardCovMatrix_eq_of_ne h]; rfl

/-- Determinant of `forwardCovMatrix` equals $\bar{v}\,\sigma$ whenever
$f_x \ne 0 \lor f_y \ne 0$. -/
theorem det_forwardCovMatrix {fx fy : ℝ} (h : fx ≠ 0 ∨ fy ≠ 0) (vBar σ : ℝ) :
    (forwardCovMatrix fx fy vBar σ).det = vBar * σ := by
  rw [forwardCovMatrix_apply, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    det_constraintRotation h, one_mul, mul_one, Matrix.det_diagonal, Fin.prod_univ_two]
  rfl

/-- Strict positivity of $\det(\mathrm{forwardCovMatrix}(f_x, f_y, \bar{v}, \sigma)) =
\bar{v}\,\sigma > 0$ when $f_x \ne 0 \lor f_y \ne 0$, $\bar{v} > 0$, and $\sigma > 0$. -/
theorem det_forwardCovMatrix_pos {fx fy : ℝ} (h : fx ≠ 0 ∨ fy ≠ 0)
    {vBar σ : ℝ} (hv : 0 < vBar) (hσ : 0 < σ) :
    0 < (forwardCovMatrix fx fy vBar σ).det := by
  rw [det_forwardCovMatrix h]; exact mul_pos hv hσ

/-- Non-vanishing of the off-diagonal covariance `forwardCovMatrix fx fy vBar σ 0 1` whenever
$f_x \ne 0$, $f_y \ne 0$, and $\bar{v} \ne \sigma$. -/
theorem forwardCovMatrix_apply_zero_one_ne_zero {fx fy vBar σ : ℝ}
    (hfx : fx ≠ 0) (hfy : fy ≠ 0) (hv : vBar ≠ σ) :
    forwardCovMatrix fx fy vBar σ 0 1 ≠ 0 := by
  rw [forwardCovMatrix_apply_zero_one]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero hfx hfy) (sub_ne_zero.mpr hv)) (by positivity)

/-! ### 2. Main Forward-Step Theorems and Benchmark Realizations -/

/-- Exact completion-of-squares diagonalization of the linearized forward-step quadratic form:
$$\frac{(dX - dX^n)^2}{2\sigma} + \frac{(dY - dY^n)^2}{2\sigma} +
\frac{(\mathrm{linearizedObs}(f, f_x, f_y, dX^j, dY^j, dX, dY) - b^{n+1})^2}{2s}
= \frac{(\eta - \bar{a})^2}{2\bar{v}} + \frac{(\eta_+ - a_+)^2}{2\sigma} + \phi$$
for all $(dX, dY) \in \mathbb{R}^2$ whenever $f_x \ne 0 \lor f_y \ne 0$, $\sigma > 0$, and
$s > 0$. -/
theorem forwardStep_linearized_exponent_eq
    (f fx fy dXn dYn σ s bNext dXj dYj dX dY : ℝ)
    (hxy : fx ≠ 0 ∨ fy ≠ 0) (hσ : 0 < σ) (hs : 0 < s) :
    (dX - dXn) ^ 2 / (2 * σ) + (dY - dYn) ^ 2 / (2 * σ) +
        (linearizedObs f fx fy dXj dYj dX dY - bNext) ^ 2 / (2 * s) =
      (etaCoord fx fy dX dY - forwardFusedEtaMean f fx fy dXn dYn σ s bNext dXj dYj) ^ 2 /
          (2 * forwardFusedEtaVar fx fy σ s) +
        (etaOrthoCoord fx fy dX dY - forwardOrthoMean fx fy dXn dYn) ^ 2 / (2 * σ) +
        forwardPhase f fx fy dXn dYn σ s bNext dXj dYj := by
  have hr2 : Real.sqrt (fx ^ 2 + fy ^ 2) ^ 2 = fx ^ 2 + fy ^ 2 := radius_sq_eq hxy
  have hne : fx ^ 2 + fy ^ 2 ≠ 0 := by rcases hxy with h0 | h1 <;> positivity
  have hv1_pos : 0 < forwardObsVar fx fy s := forwardObsVar_pos hxy hs
  have hv12_ne : forwardObsVar fx fy s + σ ≠ 0 := by positivity
  have hprior_sq :
      (etaCoord fx fy dX dY - forwardPriorMean fx fy dXn dYn) ^ 2 +
          (etaOrthoCoord fx fy dX dY - forwardOrthoMean fx fy dXn dYn) ^ 2 =
        (dX - dXn) ^ 2 + (dY - dYn) ^ 2 := by
    have h1 : etaCoord fx fy dX dY - forwardPriorMean fx fy dXn dYn =
        etaCoord fx fy (dX - dXn) (dY - dYn) := by
      simp only [forwardPriorMean_apply, etaCoord_apply]; ring
    have h2 : etaOrthoCoord fx fy dX dY - forwardOrthoMean fx fy dXn dYn =
        etaOrthoCoord fx fy (dX - dXn) (dY - dYn) := by
      simp only [forwardOrthoMean_apply, etaOrthoCoord_apply]; ring
    rw [h1, h2, etaCoord_sq_add_etaOrthoCoord_sq hxy]
  have hobs_term :
      (etaCoord fx fy dX dY - forwardObsMean f fx fy dXj dYj bNext) ^ 2 /
          (2 * forwardObsVar fx fy s) =
        (linearizedObs f fx fy dXj dYj dX dY - bNext) ^ 2 / (2 * s) := by
    rw [etaCoord_apply, forwardObsMean_apply, forwardObsVar_apply, linearizedObs_apply,
      show (fx * dX + fy * dY) / √(fx ^ 2 + fy ^ 2) -
          -(f - fx * dXj - fy * dYj - bNext) / √(fx ^ 2 + fy ^ 2) =
        (f + fx * (dX - dXj) + fy * (dY - dYj) - bNext) / √(fx ^ 2 + fy ^ 2) by ring,
      div_pow, hr2]
    field_simp
  have hgauss := gaussian_product_exponent_eq (etaCoord fx fy dX dY)
    (forwardObsMean f fx fy dXj dYj bNext) (forwardObsVar fx fy s)
    (forwardPriorMean fx fy dXn dYn) σ hv1_pos.ne' hσ.ne' hv12_ne
  rw [← forwardFusedEtaMean_def, ← forwardFusedEtaVar_def, ← forwardPhase_def,
    hobs_term] at hgauss
  have h1 : (dX - dXn) ^ 2 / (2 * σ) + (dY - dYn) ^ 2 / (2 * σ) =
      (etaCoord fx fy dX dY - forwardPriorMean fx fy dXn dYn) ^ 2 / (2 * σ) +
        (etaOrthoCoord fx fy dX dY - forwardOrthoMean fx fy dXn dYn) ^ 2 / (2 * σ) := by
    rw [← add_div, ← hprior_sq, add_div]
  linear_combination h1 + hgauss

/-- Exact reference-Gaussian density identity at the linearized forward update
`(dXNext, dYNext) = forwardStepUpdate f fx fy dXn dYn σ s bNext dXj dYj ξ₁ ξ₂`:
$$\exp\!\left(-\frac{\xi_1^2 + \xi_2^2}{2}\right) =
\exp\!\left(-\frac{(dX_{\mathrm{next}} - dX^n)^2}{2\sigma} -
\frac{(dY_{\mathrm{next}} - dY^n)^2}{2\sigma} -
\frac{(\mathrm{linearizedObs} - b^{n+1})^2}{2s}\right)\exp(\phi).$$ -/
theorem forwardStep_reference_density_eq
    (f fx fy dXn dYn σ s bNext dXj dYj ξ₁ ξ₂ : ℝ)
    (hxy : fx ≠ 0 ∨ fy ≠ 0) (hσ : 0 < σ) (hs : 0 < s) :
    let res := forwardStepUpdate f fx fy dXn dYn σ s bNext dXj dYj ξ₁ ξ₂
    Real.exp (-(ξ₁ ^ 2 + ξ₂ ^ 2) / 2) =
      Real.exp (-(res.1 - dXn) ^ 2 / (2 * σ) - (res.2 - dYn) ^ 2 / (2 * σ) -
          (linearizedObs f fx fy dXj dYj res.1 res.2 - bNext) ^ 2 / (2 * s)) *
        Real.exp (forwardPhase f fx fy dXn dYn σ s bNext dXj dYj) := by
  dsimp only
  set res := forwardStepUpdate f fx fy dXn dYn σ s bNext dXj dYj ξ₁ ξ₂
  set aBar := forwardFusedEtaMean f fx fy dXn dYn σ s bNext dXj dYj
  set vBar := forwardFusedEtaVar fx fy σ s
  set aPlus := forwardOrthoMean fx fy dXn dYn
  have hvBar_pos : 0 < vBar := forwardFusedEtaVar_pos hxy hσ hs
  have hexp := forwardStep_linearized_exponent_eq
    f fx fy dXn dYn σ s bNext dXj dYj res.1 res.2 hxy hσ hs
  have heta : etaCoord fx fy res.1 res.2 = aBar + Real.sqrt vBar * ξ₁ :=
    etaCoord_forwardStepUpdate f fx fy dXn dYn σ s bNext dXj dYj ξ₁ ξ₂ hxy
  have hetaPlus : etaOrthoCoord fx fy res.1 res.2 = aPlus + Real.sqrt σ * ξ₂ :=
    etaOrthoCoord_forwardStepUpdate f fx fy dXn dYn σ s bNext dXj dYj ξ₁ ξ₂ hxy
  have hterm1 : (etaCoord fx fy res.1 res.2 - aBar) ^ 2 / (2 * vBar) = ξ₁ ^ 2 / 2 := by
    rw [heta, show aBar + Real.sqrt vBar * ξ₁ - aBar = Real.sqrt vBar * ξ₁ by ring,
      mul_pow, Real.sq_sqrt hvBar_pos.le]
    field_simp
  have hterm2 : (etaOrthoCoord fx fy res.1 res.2 - aPlus) ^ 2 / (2 * σ) = ξ₂ ^ 2 / 2 := by
    rw [hetaPlus, show aPlus + Real.sqrt σ * ξ₂ - aPlus = Real.sqrt σ * ξ₂ by ring,
      mul_pow, Real.sq_sqrt hσ.le]
    field_simp
  rw [← Real.exp_add]; congr 1
  dsimp only [aBar, vBar, aPlus] at hexp hterm1 hterm2
  rw [hterm1, hterm2] at hexp
  linear_combination hexp

/-- Nonlinear fixed-point posterior identity: for any observation map
$F : \mathbb{R}^2 \to \mathbb{R}$, at any fixed point $(dX^*, dY^*)$ of the linearized forward
iteration, the linearized observation coincides with $F(X^n + dX^*, Y^n + dY^*)$ and the exact
nonlinear target density identity
$$\exp\!\left(-\frac{\xi_1^2 + \xi_2^2}{2}\right) =
\exp\!\left(-\frac{(dX^* - dX^n)^2}{2\sigma} - \frac{(dY^* - dY^n)^2}{2\sigma} -
\frac{(F(X^n + dX^*, Y^n + dY^*) - b^{n+1})^2}{2s}\right)\exp(\phi)$$
holds. -/
theorem forwardStep_fixedPoint_nonlinear_eq
    (F : ℝ → ℝ → ℝ) (Xn Yn fx fy dXn dYn σ s bNext dXStar dYStar ξ₁ ξ₂ : ℝ)
    (hxy : fx ≠ 0 ∨ fy ≠ 0) (hσ : 0 < σ) (hs : 0 < s)
    (hfp : forwardStepUpdate (F (Xn + dXStar) (Yn + dYStar)) fx fy
      dXn dYn σ s bNext dXStar dYStar ξ₁ ξ₂ = (dXStar, dYStar)) :
    linearizedObs (F (Xn + dXStar) (Yn + dYStar)) fx fy dXStar dYStar dXStar dYStar =
        F (Xn + dXStar) (Yn + dYStar) ∧
      Real.exp (-(ξ₁ ^ 2 + ξ₂ ^ 2) / 2) =
        Real.exp (-(dXStar - dXn) ^ 2 / (2 * σ) - (dYStar - dYn) ^ 2 / (2 * σ) -
            (F (Xn + dXStar) (Yn + dYStar) - bNext) ^ 2 / (2 * s)) *
          Real.exp (forwardPhase (F (Xn + dXStar) (Yn + dYStar)) fx fy
            dXn dYn σ s bNext dXStar dYStar) := by
  refine ⟨linearizedObs_self (F (Xn + dXStar) (Yn + dYStar)) fx fy dXStar dYStar, ?_⟩
  have href := forwardStep_reference_density_eq
    (F (Xn + dXStar) (Yn + dYStar)) fx fy dXn dYn σ s bNext dXStar dYStar ξ₁ ξ₂ hxy hσ hs
  dsimp only at href
  rw [hfp, linearizedObs_self] at href
  exact href

/-- Specialization of `forwardStep_fixedPoint_nonlinear_eq` to the nonlinear ship azimuth
observation function $F(x, y) = \arctan(y / x)$ and its exact gradient `(fx, fy)` at
$(X^n + dX^*, Y^n + dY^*) \ne (0, 0)$. -/
theorem forwardStep_fixedPoint_azimuth_eq
    (Xn Yn dXn dYn σ s bNext dXStar dYStar ξ₁ ξ₂ : ℝ)
    (hpos : Xn + dXStar ≠ 0 ∨ Yn + dYStar ≠ 0) (hσ : 0 < σ) (hs : 0 < s)
    (hfp : forwardStepUpdate (azimuth !₂[Xn + dXStar, Yn + dYStar])
      (azimuthGrad !₂[Xn + dXStar, Yn + dYStar] 0)
      (azimuthGrad !₂[Xn + dXStar, Yn + dYStar] 1)
      dXn dYn σ s bNext dXStar dYStar ξ₁ ξ₂ = (dXStar, dYStar)) :
    Real.exp (-(ξ₁ ^ 2 + ξ₂ ^ 2) / 2) =
      Real.exp (-(dXStar - dXn) ^ 2 / (2 * σ) - (dYStar - dYn) ^ 2 / (2 * σ) -
          (azimuth !₂[Xn + dXStar, Yn + dYStar] - bNext) ^ 2 / (2 * s)) *
        Real.exp (forwardPhase (azimuth !₂[Xn + dXStar, Yn + dYStar])
          (azimuthGrad !₂[Xn + dXStar, Yn + dYStar] 0)
          (azimuthGrad !₂[Xn + dXStar, Yn + dYStar] 1)
          dXn dYn σ s bNext dXStar dYStar) :=
  (forwardStep_fixedPoint_nonlinear_eq (fun x y ↦ azimuth !₂[x, y])
    Xn Yn (azimuthGrad !₂[Xn + dXStar, Yn + dYStar] 0)
    (azimuthGrad !₂[Xn + dXStar, Yn + dYStar] 1)
    dXn dYn σ s bNext dXStar dYStar ξ₁ ξ₂
    (azimuthGrad_ne_zero hpos) hσ hs hfp).2

/-- Exact multivariate Gaussian law of the linearized forward update vector
`(dXNext, dYNext)` under the standard bivariate Gaussian reference measure:
`WithLp.toLp 2 ![dXNext, dYNext] ~ N(aVec, forwardCovMatrix fx fy vBar σ)`,
with positive determinant `det = vBar * σ > 0` and off-diagonal entry
`fx * fy * (vBar - σ) / (fx ^ 2 + fy ^ 2)`. -/
theorem forwardStep_hasLaw_multivariateGaussian
    (f fx fy dXn dYn σ s bNext dXj dYj : ℝ)
    (hxy : fx ≠ 0 ∨ fy ≠ 0) (hσ : 0 < σ) (hs : 0 < s) :
    let vBar := forwardFusedEtaVar fx fy σ s
    let aVec : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![forwardMeanX f fx fy dXn dYn σ s bNext dXj dYj,
        forwardMeanY f fx fy dXn dYn σ s bNext dXj dYj]
    let covMat := forwardCovMatrix fx fy vBar σ
    ProbabilityTheory.HasLaw
      (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        let u := forwardStepUpdate f fx fy dXn dYn σ s bNext dXj dYj (ξ 0) (ξ 1)
        WithLp.toLp 2 ![u.1, u.2])
      (ProbabilityTheory.multivariateGaussian aVec covMat)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))) ∧
      covMat.det = vBar * σ ∧
      0 < covMat.det ∧
      covMat 0 1 = fx * fy * (vBar - σ) / (fx ^ 2 + fy ^ 2) := by
  dsimp only
  set vBar := forwardFusedEtaVar fx fy σ s
  set aVec : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![forwardMeanX f fx fy dXn dYn σ s bNext dXj dYj,
      forwardMeanY f fx fy dXn dYn σ s bNext dXj dYj]
  set covMat := forwardCovMatrix fx fy vBar σ
  have hvBar_pos : 0 < vBar := forwardFusedEtaVar_pos hxy hσ hs
  let Q := constraintRotation fx fy
  let Dsqrt : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![Real.sqrt vBar, Real.sqrt σ]
  let L : Matrix (Fin 2) (Fin 2) ℝ := Qᵀ * Dsqrt
  have haffine_fn :
      (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        let u := forwardStepUpdate f fx fy dXn dYn σ s bNext dXj dYj (ξ 0) (ξ 1)
        WithLp.toLp 2 ![u.1, u.2]) =
      fun ξ : EuclideanSpace ℝ (Fin 2) ↦ L.toEuclideanLin ξ + aVec := by
    ext ξ i
    fin_cases i <;>
      simp only [forwardStepUpdate_apply, PiLp.add_apply, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, L, Q, Dsqrt, Matrix.mul_apply, Matrix.transpose_apply,
        constraintRotation_apply, Matrix.diagonal_apply, Matrix.of_apply, aVec,
        forwardMeanX_apply, forwardMeanY_apply, vBar] <;>
      dsimp <;> ring
  have hcov_eq : L * (1 : Matrix (Fin 2) (Fin 2) ℝ) * Lᵀ = covMat := by
    have hD : Dsqrt * Dsqrtᵀ = Matrix.diagonal ![vBar, σ] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Dsqrt, Matrix.mul_apply, Fin.sum_univ_two, Real.mul_self_sqrt hvBar_pos.le,
          Real.mul_self_sqrt hσ.le]
    calc
      L * (1 : Matrix (Fin 2) (Fin 2) ℝ) * Lᵀ
        = Qᵀ * Dsqrt * (Qᵀ * Dsqrt)ᵀ := by rw [Matrix.mul_one]
      _ = Qᵀ * (Dsqrt * Dsqrtᵀ) * Q := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]
      _ = covMat := by rw [hD]; rfl
  have hstd : ProbabilityTheory.multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2)) := by
    rw [TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt]; simp
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin 2)) (Matrix.PosSemidef.one (n := Fin 2) (R := ℝ)) L aVec
  rw [hstd, map_zero, zero_add, hcov_eq] at hmap
  have hmeas : Measurable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ L.toEuclideanLin ξ + aVec) :=
    L.toEuclideanLin.toContinuousLinearMap.continuous.measurable.add measurable_const
  refine ⟨?_, det_forwardCovMatrix hxy vBar σ, det_forwardCovMatrix_pos hxy hvBar_pos hσ,
    forwardCovMatrix_apply_zero_one fx fy vBar σ⟩
  rw [haffine_fn]
  exact ⟨hmeas.aemeasurable, hmap⟩

/-- Non-degenerate benchmark verification on the standard ship azimuth parameters: at the initial
position $p_0 = (x_0, y_0) = (0.01, 20)$ with azimuth gradient
$(f_x, f_y) = \nabla \mathrm{azimuth}(p_0)$, the forward step produces a strictly non-diagonal
covariance matrix ($c_{xy} \ne 0$) with strictly positive determinant. -/
theorem shipBenchmark_forwardStep_correlated :
    let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![shipBenchmarkX₀, shipBenchmarkY₀]
    let fx := azimuthGrad p₀ 0
    let fy := azimuthGrad p₀ 1
    let vBar := forwardFusedEtaVar fx fy shipBenchmarkSigma shipBenchmarkS
    let covMat := forwardCovMatrix fx fy vBar shipBenchmarkSigma
    covMat 0 1 ≠ 0 ∧ 0 < covMat.det := by
  dsimp only
  set p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![shipBenchmarkX₀, shipBenchmarkY₀]
  set fx := azimuthGrad p₀ 0
  set fy := azimuthGrad p₀ 1
  set vBar := forwardFusedEtaVar fx fy shipBenchmarkSigma shipBenchmarkS
  have hfx : fx ≠ 0 := by
    rw [show fx = azimuthGrad p₀ 0 from rfl, azimuthGrad_apply_zero]
    change -shipBenchmarkY₀ / (shipBenchmarkX₀ ^ 2 + shipBenchmarkY₀ ^ 2) ≠ 0
    norm_num [shipBenchmarkX₀_eq, shipBenchmarkY₀_eq]
  have hfy : fy ≠ 0 := by
    rw [show fy = azimuthGrad p₀ 1 from rfl, azimuthGrad_apply_one]
    change shipBenchmarkX₀ / (shipBenchmarkX₀ ^ 2 + shipBenchmarkY₀ ^ 2) ≠ 0
    norm_num [shipBenchmarkX₀_eq, shipBenchmarkY₀_eq]
  have hv1_pos : 0 < forwardObsVar fx fy shipBenchmarkS :=
    forwardObsVar_pos (Or.inl hfx) shipBenchmarkS_pos
  have hvBar_lt : vBar < shipBenchmarkSigma := by
    change gaussianFusionVar (forwardObsVar fx fy shipBenchmarkS)
      shipBenchmarkSigma < shipBenchmarkSigma
    rw [gaussianFusionVar_apply, div_lt_iff₀ (by linarith [shipBenchmarkSigma_pos])]
    nlinarith [shipBenchmarkSigma_pos]
  exact ⟨forwardCovMatrix_apply_zero_one_ne_zero hfx hfy hvBar_lt.ne,
    det_forwardCovMatrix_pos (Or.inl hfx)
      (forwardFusedEtaVar_pos (Or.inl hfx) shipBenchmarkSigma_pos shipBenchmarkS_pos)
      shipBenchmarkSigma_pos⟩

/-- Non-degenerate benchmark fixed-point witness for the nonlinear azimuth forward step: at the
benchmark state $(x_0, y_0, dx^1, dy^1, \sigma, s)$ and nonzero reference innovation
$(\xi_1, \xi_2) = (1, -1)$, there exist a scalar observation $b_{\mathrm{next}}$ and posterior
increment $(dX^*, dY^*) \ne (dx^1, dy^1)$ with $x_0 + dX^* > 0$ and $y_0 + dY^* > 0$ such that
$(dX^*, dY^*)$ is an exact fixed point of `forwardStepUpdate` on `azimuth` and satisfies the
exact nonlinear reference-to-posterior density identity. -/
theorem exists_forwardStep_fixedPoint_azimuth_benchmark :
    ∃ bNext dXStar dYStar : ℝ,
      0 < shipBenchmarkX₀ + dXStar ∧
      0 < shipBenchmarkY₀ + dYStar ∧
      (dXStar, dYStar) ≠ (shipBenchmarkDX₁, shipBenchmarkDY₁) ∧
      forwardStepUpdate
          (azimuth !₂[shipBenchmarkX₀ + dXStar, shipBenchmarkY₀ + dYStar])
          (azimuthGrad !₂[shipBenchmarkX₀ + dXStar, shipBenchmarkY₀ + dYStar] 0)
          (azimuthGrad !₂[shipBenchmarkX₀ + dXStar, shipBenchmarkY₀ + dYStar] 1)
          shipBenchmarkDX₁ shipBenchmarkDY₁ shipBenchmarkSigma shipBenchmarkS
          bNext dXStar dYStar 1 (-1) = (dXStar, dYStar) ∧
      Real.exp (-((1 : ℝ) ^ 2 + (-1 : ℝ) ^ 2) / 2) =
        Real.exp (-(dXStar - shipBenchmarkDX₁) ^ 2 / (2 * shipBenchmarkSigma) -
            (dYStar - shipBenchmarkDY₁) ^ 2 / (2 * shipBenchmarkSigma) -
            (azimuth !₂[shipBenchmarkX₀ + dXStar, shipBenchmarkY₀ + dYStar] - bNext) ^ 2 /
              (2 * shipBenchmarkS)) *
          Real.exp (forwardPhase
            (azimuth !₂[shipBenchmarkX₀ + dXStar, shipBenchmarkY₀ + dYStar])
            (azimuthGrad !₂[shipBenchmarkX₀ + dXStar, shipBenchmarkY₀ + dYStar] 0)
            (azimuthGrad !₂[shipBenchmarkX₀ + dXStar, shipBenchmarkY₀ + dYStar] 1)
            shipBenchmarkDX₁ shipBenchmarkDY₁ shipBenchmarkSigma shipBenchmarkS
            bNext dXStar dYStar) := by
  let Xhat : ℝ := shipBenchmarkX₀ + shipBenchmarkDX₁
  let Yhat : ℝ := shipBenchmarkY₀ + shipBenchmarkDY₁
  have hXhat : 0 < Xhat := by norm_num [Xhat, shipBenchmarkX₀_eq, shipBenchmarkDX₁_eq]
  have hYhat : 0 < Yhat := by norm_num [Yhat, shipBenchmarkY₀_eq, shipBenchmarkDY₁_eq]
  have hσ : 0 < shipBenchmarkSigma := shipBenchmarkSigma_pos
  have hs : 0 < shipBenchmarkS := shipBenchmarkS_pos
  let Rhat : ℝ := Real.sqrt (Xhat ^ 2 + Yhat ^ 2)
  have hRhat_sq : Rhat ^ 2 = Xhat ^ 2 + Yhat ^ 2 := Real.sq_sqrt (by positivity)
  have hRhat_pos : 0 < Rhat := Real.sqrt_pos.mpr (by positivity)
  let t : ℝ := 1 + Real.sqrt shipBenchmarkSigma / Rhat
  have ht_pos : 0 < t := by positivity
  let dXStar : ℝ := shipBenchmarkDX₁ + Real.sqrt shipBenchmarkSigma / Rhat * Xhat
  let dYStar : ℝ := shipBenchmarkDY₁ + Real.sqrt shipBenchmarkSigma / Rhat * Yhat
  have hX1_eq : shipBenchmarkX₀ + dXStar = t * Xhat := by dsimp [dXStar, t, Xhat]; ring
  have hY1_eq : shipBenchmarkY₀ + dYStar = t * Yhat := by dsimp [dYStar, t, Yhat]; ring
  have hX1_pos : 0 < shipBenchmarkX₀ + dXStar := by rw [hX1_eq]; positivity
  have hY1_pos : 0 < shipBenchmarkY₀ + dYStar := by rw [hY1_eq]; positivity
  have hne_prior : (dXStar, dYStar) ≠ (shipBenchmarkDX₁, shipBenchmarkDY₁) := by
    intro h
    have hx : dXStar - shipBenchmarkDX₁ = 0 := sub_eq_zero.mpr (congrArg Prod.fst h)
    have hpos : 0 < dXStar - shipBenchmarkDX₁ := by
      rw [show dXStar - shipBenchmarkDX₁ = Real.sqrt shipBenchmarkSigma / Rhat * Xhat by
        dsimp [dXStar]; ring]; positivity
    linarith
  let pStar : EuclideanSpace ℝ (Fin 2) := !₂[shipBenchmarkX₀ + dXStar, shipBenchmarkY₀ + dYStar]
  let fStar : ℝ := azimuth pStar
  let fx : ℝ := azimuthGrad pStar 0
  let fy : ℝ := azimuthGrad pStar 1
  have hxy : fx ≠ 0 ∨ fy ≠ 0 := azimuthGrad_ne_zero (Or.inl hX1_pos.ne')
  let r : ℝ := Real.sqrt (fx ^ 2 + fy ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (norm_sq_azimuthGrad_pos (Or.inl hX1_pos.ne'))
  have hp_norm : pStar 0 ^ 2 + pStar 1 ^ 2 = (t * Rhat) ^ 2 := by
    change (shipBenchmarkX₀ + dXStar) ^ 2 + (shipBenchmarkY₀ + dYStar) ^ 2 = (t * Rhat) ^ 2
    rw [hX1_eq, hY1_eq]; linear_combination t ^ 2 * hRhat_sq.symm
  have hr_eq : r = (t * Rhat)⁻¹ := by
    have hsq : fx ^ 2 + fy ^ 2 = ((t * Rhat)⁻¹) ^ 2 := by
      rw [show fx ^ 2 + fy ^ 2 = azimuthGrad pStar 0 ^ 2 + azimuthGrad pStar 1 ^ 2 from rfl,
        norm_sq_azimuthGrad, hp_norm, inv_pow]
    rw [show r = Real.sqrt (fx ^ 2 + fy ^ 2) from rfl, hsq, Real.sqrt_sq (by positivity)]
  have hortho_diff : etaOrthoCoord fx fy dXStar dYStar -
      forwardOrthoMean fx fy shipBenchmarkDX₁ shipBenchmarkDY₁ =
      -Real.sqrt shipBenchmarkSigma := by
    rw [forwardOrthoMean_apply, etaOrthoCoord_apply, etaOrthoCoord_apply,
      show Real.sqrt (fx ^ 2 + fy ^ 2) = r from rfl]
    have hfx : fx = -(t * Yhat) / (t * Rhat) ^ 2 := by
      rw [show fx = azimuthGrad pStar 0 from rfl, azimuthGrad_apply_zero, hp_norm]
      change -(shipBenchmarkY₀ + dYStar) / (t * Rhat) ^ 2 = _; rw [hY1_eq]
    have hfy : fy = t * Xhat / (t * Rhat) ^ 2 := by
      rw [show fy = azimuthGrad pStar 1 from rfl, azimuthGrad_apply_one, hp_norm]
      change (shipBenchmarkX₀ + dXStar) / (t * Rhat) ^ 2 = _; rw [hX1_eq]
    rw [show (-fy * dXStar + fx * dYStar) / r -
        (-fy * shipBenchmarkDX₁ + fx * shipBenchmarkDY₁) / r =
        (-fy * (dXStar - shipBenchmarkDX₁) + fx * (dYStar - shipBenchmarkDY₁)) / r by ring,
      show dXStar - shipBenchmarkDX₁ = Real.sqrt shipBenchmarkSigma / Rhat * Xhat by
        dsimp [dXStar]; ring,
      show dYStar - shipBenchmarkDY₁ = Real.sqrt shipBenchmarkSigma / Rhat * Yhat by
        dsimp [dYStar]; ring, hfx, hfy, hr_eq]
    have ht_ne : t ≠ 0 := ht_pos.ne'
    have hR_ne : Rhat ≠ 0 := hRhat_pos.ne'
    field_simp; rw [hRhat_sq]; dsimp only [Xhat, Yhat]; ring
  let v₁ : ℝ := forwardObsVar fx fy shipBenchmarkS
  let a₂ : ℝ := forwardPriorMean fx fy shipBenchmarkDX₁ shipBenchmarkDY₁
  let vBar : ℝ := forwardFusedEtaVar fx fy shipBenchmarkSigma shipBenchmarkS
  let ηTarget : ℝ := etaCoord fx fy dXStar dYStar - Real.sqrt vBar * 1
  let a₁Target : ℝ := (ηTarget * (v₁ + shipBenchmarkSigma) - a₂ * v₁) / shipBenchmarkSigma
  let bNext : ℝ := fStar - fx * dXStar - fy * dYStar + r * a₁Target
  have ha₁ : forwardObsMean fStar fx fy dXStar dYStar bNext = a₁Target := by
    rw [forwardObsMean_apply, show Real.sqrt (fx ^ 2 + fy ^ 2) = r from rfl]
    dsimp only [bNext]; have hr_ne : r ≠ 0 := hr_pos.ne'; field_simp; ring
  have haBar : forwardFusedEtaMean fStar fx fy shipBenchmarkDX₁ shipBenchmarkDY₁
      shipBenchmarkSigma shipBenchmarkS bNext dXStar dYStar = ηTarget := by
    rw [forwardFusedEtaMean_apply, ha₁, gaussianFusionMean_apply]
    change (a₁Target * shipBenchmarkSigma + a₂ * v₁) / (v₁ + shipBenchmarkSigma) = ηTarget
    dsimp only [a₁Target]
    have hσ_ne : shipBenchmarkSigma ≠ 0 := hσ.ne'
    have hvσ_ne : v₁ + shipBenchmarkSigma ≠ 0 := by linarith [forwardObsVar_pos hxy hs]
    field_simp; ring
  have hfp : forwardStepUpdate fStar fx fy shipBenchmarkDX₁ shipBenchmarkDY₁
      shipBenchmarkSigma shipBenchmarkS bNext dXStar dYStar 1 (-1) = (dXStar, dYStar) := by
    rw [forwardStepUpdate_apply]; dsimp only
    rw [show forwardFusedEtaVar fx fy shipBenchmarkSigma shipBenchmarkS = vBar from rfl,
      show forwardFusedEtaMean fStar fx fy shipBenchmarkDX₁ shipBenchmarkDY₁
          shipBenchmarkSigma shipBenchmarkS bNext dXStar dYStar + Real.sqrt vBar * 1 =
        etaCoord fx fy dXStar dYStar by rw [haBar]; dsimp only [ηTarget]; ring,
      show forwardOrthoMean fx fy shipBenchmarkDX₁ shipBenchmarkDY₁ +
          Real.sqrt shipBenchmarkSigma * (-1) = etaOrthoCoord fx fy dXStar dYStar by
        linarith [hortho_diff]]
    exact invRotation_etaCoord_etaOrthoCoord hxy dXStar dYStar
  exact ⟨bNext, dXStar, dYStar, hX1_pos, hY1_pos, hne_prior, hfp,
    forwardStep_fixedPoint_azimuth_eq shipBenchmarkX₀ shipBenchmarkY₀ shipBenchmarkDX₁
      shipBenchmarkDY₁ shipBenchmarkSigma shipBenchmarkS bNext dXStar dYStar 1 (-1)
      (Or.inl hX1_pos.ne') hσ hs hfp⟩

end Papers.arxiv_0905_2181
end
