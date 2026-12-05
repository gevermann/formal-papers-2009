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

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Orthogonal-Freeze Uncertainty Ensembles, Discriminant, and Variance MLE

This module formalizes the intrinsic-uncertainty trajectory construction, the variance-ratio
discriminant analysis, and the maximum-likelihood variance estimator accuracy from Section 6 of
Chorin and Tu, *"Non-Bayesian particle filters"* (`arXiv:0905.2181v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-0905.2181».perpUnit`: planar unit normal `(-u₁, u₀)` to a vector `u ∈ ℝ²`.
* `Papers.«arxiv-0905.2181».orthogonalFreezeIncrement`: planar increment freezing the projection
  along a unit constraint direction `u` to a reference increment `dXRef` while resampling the
  orthogonal component `zPerp`.
* `Papers.«arxiv-0905.2181».inner_orthogonalFreezeIncrement` and
  `Papers.«arxiv-0905.2181».linearizedResidual_orthogonalFreezeIncrement`: exact preservation of
  the constrained directional component and vanishing of the linearized observation residual.
* `Papers.«arxiv-0905.2181».orthogonalFreezeState`,
  `Papers.«arxiv-0905.2181».orthogonalFreezeTrajectory`, and
  `Papers.«arxiv-0905.2181».linearizedResidual_orthogonalFreezeTrajectory`: recursive construction
  of the orthogonal-freeze trajectory ensemble and step-by-step preservation of the linearized
  observation constraints.
* `Papers.«arxiv-0905.2181».secondDiff`, `Papers.«arxiv-0905.2181».discriminantNum`,
  `Papers.«arxiv-0905.2181».discriminantDen`, `Papers.«arxiv-0905.2181».discriminant`, and
  `Papers.«arxiv-0905.2181».discriminantVec`: the variance-ratio discriminant `D` and its
  Euclidean vector formulation.
* `Papers.«arxiv-0905.2181».discriminantNum_eq_telescoping`,
  `Papers.«arxiv-0905.2181».discriminant_eq_discriminantVec`,
  `Papers.«arxiv-0905.2181».discriminant_nonneg`, `Papers.«arxiv-0905.2181».discriminant_le`, and
  `Papers.«arxiv-0905.2181».discriminant_scale_invariant`: telescoping numerator identity,
  deterministic range `[0, J - 1]`, and scale invariance in the innovation standard deviation.
* `Papers.«arxiv-0905.2181».integral_discriminantVec_stdGaussian`,
  `Papers.«arxiv-0905.2181».integral_discriminant_of_iIndepFun_gaussianReal`, and
  `Papers.«arxiv-0905.2181».integral_discriminant_forty`: exact unbiasedness `𝔼[D] = 1` under
  independent `N(0, σ)` second-difference innovations for all `J ≥ 2` and at `J = 40`.
* `Papers.«arxiv-0905.2181».empiricalDiscriminantMean`,
  `Papers.«arxiv-0905.2181».integral_empiricalDiscriminantMean`,
  `Papers.«arxiv-0905.2181».variance_empiricalDiscriminantMean_le`, and
  `Papers.«arxiv-0905.2181».integral_and_variance_empiricalDiscriminantMean`: multi-run empirical
  mean `D̄_L`, its unbiasedness `𝔼[D̄_L] = 1`, and its `O(1 / L)` variance bound
  `Var[D̄_L] ≤ (J - 1)² / L`.
* `Papers.«arxiv-0905.2181».sigmaMLE`,
  `Papers.«arxiv-0905.2181».prod_gaussianPDFReal_le_sigmaMLE`,
  `Papers.«arxiv-0905.2181».integral_sigmaMLE`,
  `Papers.«arxiv-0905.2181».variance_sigmaMLE`,
  `Papers.«arxiv-0905.2181».stdDev_sigmaMLE`, and
  `Papers.«arxiv-0905.2181».integral_and_stdDev_sigmaMLE_160`: maximum-likelihood variance
  estimator `n⁻¹ ∑ xᵢ²`, global Gaussian likelihood optimality, exact unbiasedness `𝔼[σ̂] = σ`,
  exact variance `2σ² / n`, and specialization at `n = 160` (`sd(σ̂) = √(1 / 80) σ ∈
  (0.11 σ, 0.112 σ)`).

## Source correspondence

* Variance-MLE accuracy for `160` i.i.d. `N(0, σ)` samples: Section 6, lines 521–523
  (`CT09regular.tex`).
* Orthogonal-freeze uncertainty trajectories: Section 6, lines 528–554.
* Variance-ratio discriminant `D` and `𝔼[D] = 1` at `J = 40`: Section 6, lines 711–720.
* Multi-run sample mean `D̄_L` over `L` independent runs: Section 6, lines 722–726.

## Formalization notes

No formal discrepancies affect the Section 6 results formalized here. For precision, the
unbiasedness identity `𝔼[D] = 1` requires `J ≥ 2` and applies to the independent `N(0, σ)`
step-to-step displacement innovations `dX^{j+1} - dX^j` and `dY^{j+1} - dY^j` with `σ > 0`. For
`160` i.i.d. `N(0, σ)` samples, the exact standard deviation of `sigmaMLE` is
`√(1 / 80) * σ ≈ 0.1118 σ`, rounded to two decimals as `0.11 σ` in the source.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped InnerProductSpace RealInnerProductSpace NNReal ENNReal

namespace Papers.arxiv_0905_2181

/-! ### 1. Orthogonal-Freeze Uncertainty Trajectory Ensemble -/

/-- Planar perpendicular vector `(-u₁, u₀)` associated with `u : EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def perpUnit (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-u 1, u 0]

/-- Definitional equation for `perpUnit`. -/
lemma perpUnit_def (u : EuclideanSpace ℝ (Fin 2)) :
    perpUnit u = !₂[-u 1, u 0] := rfl

/-- Zero-th coordinate of `perpUnit u`. -/
@[simp, grind =]
lemma perpUnit_apply_zero (u : EuclideanSpace ℝ (Fin 2)) :
    perpUnit u 0 = -u 1 := rfl

/-- First coordinate of `perpUnit u`. -/
@[simp, grind =]
lemma perpUnit_apply_one (u : EuclideanSpace ℝ (Fin 2)) :
    perpUnit u 1 = u 0 := rfl

/-- Every planar vector `u` is orthogonal to `perpUnit u`. -/
lemma inner_self_perpUnit (u : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, perpUnit u⟫_ℝ = 0 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- `perpUnit u` is orthogonal to `u`. -/
lemma inner_perpUnit_self (u : EuclideanSpace ℝ (Fin 2)) :
    ⟪perpUnit u, u⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_self_perpUnit]

/-- `perpUnit u` has the same Euclidean norm as `u`. -/
lemma norm_perpUnit (u : EuclideanSpace ℝ (Fin 2)) :
    ‖perpUnit u‖ = ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [perpUnit_apply_zero, perpUnit_apply_one, neg_sq]
  ring

/-- Orthogonal-freeze planar increment: freezes the component along the unit constraint direction
`u` to `⟪u, dXRef⟫_ℝ` while setting the orthogonal component along `!₂[-u 1, u 0]` to `zPerp`. -/
noncomputable def orthogonalFreezeIncrement (u dXRef : EuclideanSpace ℝ (Fin 2)) (zPerp : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  ⟪u, dXRef⟫_ℝ • u + zPerp • !₂[-u 1, u 0]

/-- Definitional equation for `orthogonalFreezeIncrement`. -/
lemma orthogonalFreezeIncrement_def (u dXRef : EuclideanSpace ℝ (Fin 2)) (zPerp : ℝ) :
    orthogonalFreezeIncrement u dXRef zPerp = ⟪u, dXRef⟫_ℝ • u + zPerp • !₂[-u 1, u 0] := rfl

/-- Coordinate evaluation of `orthogonalFreezeIncrement`. -/
@[simp, grind =]
lemma orthogonalFreezeIncrement_apply (u dXRef : EuclideanSpace ℝ (Fin 2)) (zPerp : ℝ)
    (i : Fin 2) :
    orthogonalFreezeIncrement u dXRef zPerp i =
      ⟪u, dXRef⟫_ℝ * u i + zPerp * perpUnit u i := by
  simp [orthogonalFreezeIncrement, perpUnit]

/-- When `‖u‖ = 1`, `orthogonalFreezeIncrement` preserves the inner product with `u`. -/
theorem inner_orthogonalFreezeIncrement {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (dXRef : EuclideanSpace ℝ (Fin 2)) (zPerp : ℝ) :
    ⟪u, orthogonalFreezeIncrement u dXRef zPerp⟫_ℝ = ⟪u, dXRef⟫_ℝ := by
  rw [orthogonalFreezeIncrement_def, ← perpUnit_def, inner_add_right, inner_smul_right,
    inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one,
    inner_self_perpUnit, mul_zero, add_zero]

/-- When `‖u‖ = 1`, the component of `orthogonalFreezeIncrement` along `perpUnit u` is `zPerp`. -/
theorem inner_perpUnit_orthogonalFreezeIncrement {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (dXRef : EuclideanSpace ℝ (Fin 2)) (zPerp : ℝ) :
    ⟪perpUnit u, orthogonalFreezeIncrement u dXRef zPerp⟫_ℝ = zPerp := by
  rw [orthogonalFreezeIncrement_def, ← perpUnit_def, inner_add_right, inner_smul_right,
    inner_smul_right, inner_perpUnit_self, mul_zero, zero_add,
    real_inner_self_eq_norm_sq, norm_perpUnit, hu, one_pow, mul_one]

/-- Pythagorean norm-squared identity for `orthogonalFreezeIncrement` when `‖u‖ = 1`. -/
theorem norm_sq_orthogonalFreezeIncrement {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (dXRef : EuclideanSpace ℝ (Fin 2)) (zPerp : ℝ) :
    ‖orthogonalFreezeIncrement u dXRef zPerp‖ ^ 2 = ⟪u, dXRef⟫_ℝ ^ 2 + zPerp ^ 2 := by
  have horth : ⟪⟪u, dXRef⟫_ℝ • u, zPerp • perpUnit u⟫_ℝ = 0 := by
    rw [inner_smul_left, inner_smul_right, inner_self_perpUnit]
    ring
  have horth' : ⟪zPerp • perpUnit u, ⟪u, dXRef⟫_ℝ • u⟫_ℝ = 0 := by
    rw [real_inner_comm, horth]
  rw [orthogonalFreezeIncrement_def, ← perpUnit_def, ← real_inner_self_eq_norm_sq,
    inner_add_left, inner_add_right, inner_add_right, horth, horth',
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_smul, norm_smul, hu,
    norm_perpUnit, hu, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]
  ring

/-- For any nonzero constraint gradient `g ∈ ℝ²`, setting `u = ‖g‖⁻¹ • g` makes the linearized
observation residual `⟪g, orthogonalFreezeIncrement u dXRef zPerp - dXRef⟫_ℝ` vanish identically. -/
theorem linearizedResidual_orthogonalFreezeIncrement {g : EuclideanSpace ℝ (Fin 2)}
    (hg : g ≠ 0) (dXRef : EuclideanSpace ℝ (Fin 2)) (zPerp : ℝ) :
    ⟪g, orthogonalFreezeIncrement (‖g‖⁻¹ • g) dXRef zPerp - dXRef⟫_ℝ = 0 := by
  set u : EuclideanSpace ℝ (Fin 2) := ‖g‖⁻¹ • g
  have hu : ‖u‖ = 1 := norm_smul_inv_norm hg
  have hgnorm : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  have hg_eq : g = ‖g‖ • u := by
    rw [smul_smul, mul_inv_cancel₀ hgnorm, one_smul]
  rw [hg_eq, inner_smul_left, inner_sub_right, inner_orthogonalFreezeIncrement hu,
    sub_self, mul_zero]

/-- Joint position-and-increment recursion for an orthogonal-freeze trajectory ensemble starting
from initial state `x₀`, initial increment `dx₀`, constraint unit directions `u`, reference
increments `dXRef`, and resampled orthogonal perturbations `zPerp`. -/
noncomputable def orthogonalFreezeState
    (x₀ dx₀ : EuclideanSpace ℝ (Fin 2))
    (u dXRef : ℕ → EuclideanSpace ℝ (Fin 2))
    (zPerp : ℕ → ℝ) :
    ℕ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)
  | 0 => (x₀, dx₀)
  | n + 1 =>
      let prev := orthogonalFreezeState x₀ dx₀ u dXRef zPerp n
      let inc := orthogonalFreezeIncrement (u n) (dXRef n)
        (⟪perpUnit (u n), prev.2⟫_ℝ + zPerp n)
      (prev.1 + inc, inc)

/-- Definitional equation for `orthogonalFreezeState` at step `0`. -/
@[simp, grind =]
lemma orthogonalFreezeState_zero (x₀ dx₀ : EuclideanSpace ℝ (Fin 2))
    (u dXRef : ℕ → EuclideanSpace ℝ (Fin 2)) (zPerp : ℕ → ℝ) :
    orthogonalFreezeState x₀ dx₀ u dXRef zPerp 0 = (x₀, dx₀) := rfl

/-- Definitional equation for `orthogonalFreezeState` at step `n + 1`. -/
@[simp, grind =]
lemma orthogonalFreezeState_succ (x₀ dx₀ : EuclideanSpace ℝ (Fin 2))
    (u dXRef : ℕ → EuclideanSpace ℝ (Fin 2)) (zPerp : ℕ → ℝ) (n : ℕ) :
    orthogonalFreezeState x₀ dx₀ u dXRef zPerp (n + 1) =
      let prev := orthogonalFreezeState x₀ dx₀ u dXRef zPerp n
      let inc := orthogonalFreezeIncrement (u n) (dXRef n)
        (⟪perpUnit (u n), prev.2⟫_ℝ + zPerp n)
      (prev.1 + inc, inc) := rfl

/-- Position trajectory `X₀, X₁, ...` generated by the orthogonal-freeze uncertainty ensemble. -/
noncomputable def orthogonalFreezeTrajectory
    (x₀ dx₀ : EuclideanSpace ℝ (Fin 2))
    (u dXRef : ℕ → EuclideanSpace ℝ (Fin 2))
    (zPerp : ℕ → ℝ) (n : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  (orthogonalFreezeState x₀ dx₀ u dXRef zPerp n).1

/-- Step-increment sequence `dX₀, dX₁, ...` generated by the orthogonal-freeze ensemble. -/
noncomputable def orthogonalFreezeVelocity
    (x₀ dx₀ : EuclideanSpace ℝ (Fin 2))
    (u dXRef : ℕ → EuclideanSpace ℝ (Fin 2))
    (zPerp : ℕ → ℝ) (n : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  (orthogonalFreezeState x₀ dx₀ u dXRef zPerp n).2

/-- Definitional equation for `orthogonalFreezeTrajectory`. -/
lemma orthogonalFreezeTrajectory_def (x₀ dx₀ : EuclideanSpace ℝ (Fin 2))
    (u dXRef : ℕ → EuclideanSpace ℝ (Fin 2)) (zPerp : ℕ → ℝ) (n : ℕ) :
    orthogonalFreezeTrajectory x₀ dx₀ u dXRef zPerp n =
      (orthogonalFreezeState x₀ dx₀ u dXRef zPerp n).1 := rfl

/-- Definitional equation for `orthogonalFreezeVelocity`. -/
lemma orthogonalFreezeVelocity_def (x₀ dx₀ : EuclideanSpace ℝ (Fin 2))
    (u dXRef : ℕ → EuclideanSpace ℝ (Fin 2)) (zPerp : ℕ → ℝ) (n : ℕ) :
    orthogonalFreezeVelocity x₀ dx₀ u dXRef zPerp n =
      (orthogonalFreezeState x₀ dx₀ u dXRef zPerp n).2 := rfl

/-- Initial position of `orthogonalFreezeTrajectory`. -/
@[simp, grind =]
lemma orthogonalFreezeTrajectory_zero (x₀ dx₀ : EuclideanSpace ℝ (Fin 2))
    (u dXRef : ℕ → EuclideanSpace ℝ (Fin 2)) (zPerp : ℕ → ℝ) :
    orthogonalFreezeTrajectory x₀ dx₀ u dXRef zPerp 0 = x₀ := rfl

/-- Initial velocity increment of `orthogonalFreezeVelocity`. -/
@[simp, grind =]
lemma orthogonalFreezeVelocity_zero (x₀ dx₀ : EuclideanSpace ℝ (Fin 2))
    (u dXRef : ℕ → EuclideanSpace ℝ (Fin 2)) (zPerp : ℕ → ℝ) :
    orthogonalFreezeVelocity x₀ dx₀ u dXRef zPerp 0 = dx₀ := rfl

/-- Recurrence relation for `orthogonalFreezeTrajectory` at step `n + 1`. -/
@[simp, grind =]
lemma orthogonalFreezeTrajectory_succ (x₀ dx₀ : EuclideanSpace ℝ (Fin 2))
    (u dXRef : ℕ → EuclideanSpace ℝ (Fin 2)) (zPerp : ℕ → ℝ) (n : ℕ) :
    orthogonalFreezeTrajectory x₀ dx₀ u dXRef zPerp (n + 1) =
      orthogonalFreezeTrajectory x₀ dx₀ u dXRef zPerp n +
        orthogonalFreezeIncrement (u n) (dXRef n)
          (⟪perpUnit (u n), orthogonalFreezeVelocity x₀ dx₀ u dXRef zPerp n⟫_ℝ + zPerp n) := rfl

/-- Recurrence relation for `orthogonalFreezeVelocity` at step `n + 1`. -/
@[simp, grind =]
lemma orthogonalFreezeVelocity_succ (x₀ dx₀ : EuclideanSpace ℝ (Fin 2))
    (u dXRef : ℕ → EuclideanSpace ℝ (Fin 2)) (zPerp : ℕ → ℝ) (n : ℕ) :
    orthogonalFreezeVelocity x₀ dx₀ u dXRef zPerp (n + 1) =
      orthogonalFreezeIncrement (u n) (dXRef n)
        (⟪perpUnit (u n), orthogonalFreezeVelocity x₀ dx₀ u dXRef zPerp n⟫_ℝ + zPerp n) := rfl

/-- Single-step displacement `X_{n+1} - X_n` along `orthogonalFreezeTrajectory`. -/
lemma orthogonalFreezeTrajectory_step_sub (x₀ dx₀ : EuclideanSpace ℝ (Fin 2))
    (u dXRef : ℕ → EuclideanSpace ℝ (Fin 2)) (zPerp : ℕ → ℝ) (n : ℕ) :
    orthogonalFreezeTrajectory x₀ dx₀ u dXRef zPerp (n + 1) -
        orthogonalFreezeTrajectory x₀ dx₀ u dXRef zPerp n =
      orthogonalFreezeIncrement (u n) (dXRef n)
        (⟪perpUnit (u n), orthogonalFreezeVelocity x₀ dx₀ u dXRef zPerp n⟫_ℝ + zPerp n) := by
  rw [orthogonalFreezeTrajectory_succ, add_sub_cancel_left]

/-- At every step `n`, `orthogonalFreezeTrajectory` freezes the displacement component along `u n`
to `⟪u n, dXRef n⟫_ℝ`. -/
theorem inner_orthogonalFreezeTrajectory_step (x₀ dx₀ : EuclideanSpace ℝ (Fin 2))
    (u dXRef : ℕ → EuclideanSpace ℝ (Fin 2)) (zPerp : ℕ → ℝ) (n : ℕ)
    (hu : ‖u n‖ = 1) :
    ⟪u n, orthogonalFreezeTrajectory x₀ dx₀ u dXRef zPerp (n + 1) -
      orthogonalFreezeTrajectory x₀ dx₀ u dXRef zPerp n⟫_ℝ = ⟪u n, dXRef n⟫_ℝ := by
  rw [orthogonalFreezeTrajectory_step_sub, inner_orthogonalFreezeIncrement hu]

/-- At every step `n`, `orthogonalFreezeTrajectory` with unit constraint directions
`u n = ‖g n‖⁻¹ • g n` satisfies the linearized observation constraint with zero residual. -/
theorem linearizedResidual_orthogonalFreezeTrajectory (x₀ dx₀ : EuclideanSpace ℝ (Fin 2))
    (g dXRef : ℕ → EuclideanSpace ℝ (Fin 2)) (zPerp : ℕ → ℝ)
    (hg : ∀ n, g n ≠ 0) (n : ℕ) :
    ⟪g n, orthogonalFreezeTrajectory x₀ dx₀ (fun k ↦ ‖g k‖⁻¹ • g k) dXRef zPerp (n + 1) -
      orthogonalFreezeTrajectory x₀ dx₀ (fun k ↦ ‖g k‖⁻¹ • g k) dXRef zPerp n -
      dXRef n⟫_ℝ = 0 := by
  rw [orthogonalFreezeTrajectory_step_sub]
  exact linearizedResidual_orthogonalFreezeIncrement (hg n) (dXRef n) _

/-- Along `orthogonalFreezeVelocity`, the orthogonal component advances by `zPerp n` at step `n`. -/
theorem inner_perpUnit_orthogonalFreezeVelocity_succ (x₀ dx₀ : EuclideanSpace ℝ (Fin 2))
    (u dXRef : ℕ → EuclideanSpace ℝ (Fin 2)) (zPerp : ℕ → ℝ) (n : ℕ)
    (hu : ‖u n‖ = 1) :
    ⟪perpUnit (u n), orthogonalFreezeVelocity x₀ dx₀ u dXRef zPerp (n + 1)⟫_ℝ =
      ⟪perpUnit (u n), orthogonalFreezeVelocity x₀ dx₀ u dXRef zPerp n⟫_ℝ + zPerp n := by
  rw [orthogonalFreezeVelocity_succ, inner_perpUnit_orthogonalFreezeIncrement hu]

/-! ### 2. Variance-Ratio Discriminant `D` -/

/-- Step-to-step displacement difference `d(j + 1) - d(j)`. -/
def secondDiff (d : ℕ → ℝ) (j : ℕ) : ℝ :=
  d (j + 1) - d j

/-- Definitional equation for `secondDiff`. -/
lemma secondDiff_def (d : ℕ → ℝ) (j : ℕ) :
    secondDiff d j = d (j + 1) - d j := rfl

/-- Evaluation of `secondDiff`. -/
@[simp, grind =]
lemma secondDiff_apply (d : ℕ → ℝ) (j : ℕ) :
    secondDiff d j = d (j + 1) - d j := rfl

/-- Numerator of the variance-ratio discriminant `D` up to step `J`. -/
def discriminantNum (J : ℕ) (dX dY : ℕ → ℝ) : ℝ :=
  (∑ j ∈ Finset.Icc 2 J, secondDiff dX j) ^ 2 +
    (∑ j ∈ Finset.Icc 2 J, secondDiff dY j) ^ 2

/-- Definitional equation for `discriminantNum`. -/
lemma discriminantNum_def (J : ℕ) (dX dY : ℕ → ℝ) :
    discriminantNum J dX dY =
      (∑ j ∈ Finset.Icc 2 J, secondDiff dX j) ^ 2 +
        (∑ j ∈ Finset.Icc 2 J, secondDiff dY j) ^ 2 := rfl

/-- Evaluation of `discriminantNum`. -/
@[simp, grind =]
lemma discriminantNum_apply (J : ℕ) (dX dY : ℕ → ℝ) :
    discriminantNum J dX dY =
      (∑ j ∈ Finset.Icc 2 J, secondDiff dX j) ^ 2 +
        (∑ j ∈ Finset.Icc 2 J, secondDiff dY j) ^ 2 := rfl

/-- Denominator of the variance-ratio discriminant `D` up to step `J`. -/
def discriminantDen (J : ℕ) (dX dY : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 2 J, secondDiff dX j ^ 2 +
    ∑ j ∈ Finset.Icc 2 J, secondDiff dY j ^ 2

/-- Definitional equation for `discriminantDen`. -/
lemma discriminantDen_def (J : ℕ) (dX dY : ℕ → ℝ) :
    discriminantDen J dX dY =
      ∑ j ∈ Finset.Icc 2 J, secondDiff dX j ^ 2 +
        ∑ j ∈ Finset.Icc 2 J, secondDiff dY j ^ 2 := rfl

/-- Evaluation of `discriminantDen`. -/
@[simp, grind =]
lemma discriminantDen_apply (J : ℕ) (dX dY : ℕ → ℝ) :
    discriminantDen J dX dY =
      ∑ j ∈ Finset.Icc 2 J, secondDiff dX j ^ 2 +
        ∑ j ∈ Finset.Icc 2 J, secondDiff dY j ^ 2 := rfl

/-- Variance-ratio discriminant `D` for a planar trajectory's displacement sequence `(dX, dY)`. -/
noncomputable def discriminant (J : ℕ) (dX dY : ℕ → ℝ) : ℝ :=
  discriminantNum J dX dY / discriminantDen J dX dY

/-- Definitional equation for `discriminant`. -/
lemma discriminant_def (J : ℕ) (dX dY : ℕ → ℝ) :
    discriminant J dX dY = discriminantNum J dX dY / discriminantDen J dX dY := rfl

/-- Evaluation of `discriminant`. -/
@[simp, grind =]
lemma discriminant_apply (J : ℕ) (dX dY : ℕ → ℝ) :
    discriminant J dX dY = discriminantNum J dX dY / discriminantDen J dX dY := rfl

/-- Vector formulation of the variance-ratio discriminant for pairs of vectors in `ℝⁿ`. -/
noncomputable def discriminantVec {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((∑ j, u j) ^ 2 + (∑ j, v j) ^ 2) / (‖u‖ ^ 2 + ‖v‖ ^ 2)

/-- Definitional equation for `discriminantVec`. -/
lemma discriminantVec_def {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    discriminantVec u v = ((∑ j, u j) ^ 2 + (∑ j, v j) ^ 2) / (‖u‖ ^ 2 + ‖v‖ ^ 2) := rfl

/-- Evaluation of `discriminantVec`. -/
@[simp, grind =]
lemma discriminantVec_apply {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    discriminantVec u v = ((∑ j, u j) ^ 2 + (∑ j, v j) ^ 2) / (‖u‖ ^ 2 + ‖v‖ ^ 2) := rfl

/-- Telescoping sum of `secondDiff d` over `Finset.Icc 2 J` for `2 ≤ J`. -/
lemma sum_Icc_secondDiff {J : ℕ} (hJ : 2 ≤ J) (d : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc 2 J, secondDiff d j = d (J + 1) - d 2 := by
  induction J, hJ using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ k + 1), ih, secondDiff_apply]
      ring

/-- Telescoping formula for `discriminantNum J dX dY` when `2 ≤ J`. -/
theorem discriminantNum_eq_telescoping {J : ℕ} (hJ : 2 ≤ J) (dX dY : ℕ → ℝ) :
    discriminantNum J dX dY = (dX (J + 1) - dX 2) ^ 2 + (dY (J + 1) - dY 2) ^ 2 := by
  rw [discriminantNum_def, sum_Icc_secondDiff hJ, sum_Icc_secondDiff hJ]

private lemma sum_fin_eq_sum_Icc {J : ℕ} (hJ : 2 ≤ J) (f : ℕ → ℝ) :
    ∑ k : Fin (J - 1), f (k.1 + 2) = ∑ j ∈ Finset.Icc 2 J, f j := by
  refine Finset.sum_nbij (fun k : Fin (J - 1) ↦ k.1 + 2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k _
    rw [Finset.mem_Icc]
    omega
  · intro k₁ _ k₂ _ h
    dsimp only at h
    ext
    omega
  · intro j hj
    rw [Finset.mem_coe, Finset.mem_Icc] at hj
    refine ⟨⟨j - 2, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
    dsimp only
    omega

/-- Equivalence between `discriminant J dX dY` and `discriminantVec` on
`EuclideanSpace ℝ (Fin (J - 1))` for `2 ≤ J`. -/
theorem discriminant_eq_discriminantVec {J : ℕ} (hJ : 2 ≤ J) (dX dY : ℕ → ℝ) :
    discriminant J dX dY =
      discriminantVec
        (WithLp.toLp 2 (fun k : Fin (J - 1) ↦ secondDiff dX (k.1 + 2)))
        (WithLp.toLp 2 (fun k : Fin (J - 1) ↦ secondDiff dY (k.1 + 2))) := by
  rw [discriminant_def, discriminantNum_def, discriminantDen_def, discriminantVec_def,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  dsimp only
  have h1 := sum_fin_eq_sum_Icc hJ (secondDiff dX)
  have h2 := sum_fin_eq_sum_Icc hJ (secondDiff dY)
  have h3 := sum_fin_eq_sum_Icc hJ (fun j ↦ secondDiff dX j ^ 2)
  have h4 := sum_fin_eq_sum_Icc hJ (fun j ↦ secondDiff dY j ^ 2)
  rw [h1, h2, h3, h4]

/-- Nonnegativity of `discriminantVec`. -/
theorem discriminantVec_nonneg {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    0 ≤ discriminantVec u v := by
  rw [discriminantVec_def]
  positivity

/-- Nonnegativity of `discriminant`. -/
theorem discriminant_nonneg (J : ℕ) (dX dY : ℕ → ℝ) :
    0 ≤ discriminant J dX dY := by
  rw [discriminant_def, discriminantNum_def, discriminantDen_def]
  positivity

/-- Deterministic Cauchy–Schwarz upper bound `discriminantVec u v ≤ n`. -/
theorem discriminantVec_le {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    discriminantVec u v ≤ n := by
  rw [discriminantVec_def]
  by_cases hden : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 0
  · rw [hden, div_zero]
    exact Nat.cast_nonneg n
  · have hden_pos : 0 < ‖u‖ ^ 2 + ‖v‖ ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm hden)
    rw [div_le_iff₀ hden_pos]
    have hu : (∑ j : Fin n, u j) ^ 2 ≤ n * ‖u‖ ^ 2 := by
      simpa [EuclideanSpace.real_norm_sq_eq] using
        (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j : Fin n ↦ u j))
    have hv : (∑ j : Fin n, v j) ^ 2 ≤ n * ‖v‖ ^ 2 := by
      simpa [EuclideanSpace.real_norm_sq_eq] using
        (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j : Fin n ↦ v j))
    linarith

/-- Deterministic Cauchy–Schwarz upper bound `discriminant J dX dY ≤ J - 1` for `2 ≤ J`. -/
theorem discriminant_le {J : ℕ} (hJ : 2 ≤ J) (dX dY : ℕ → ℝ) :
    discriminant J dX dY ≤ (J : ℝ) - 1 := by
  rw [discriminant_eq_discriminantVec hJ]
  have hle := discriminantVec_le
    (WithLp.toLp 2 (fun k : Fin (J - 1) ↦ secondDiff dX (k.1 + 2)))
    (WithLp.toLp 2 (fun k : Fin (J - 1) ↦ secondDiff dY (k.1 + 2)))
  have hcast : ((J - 1 : ℕ) : ℝ) = (J : ℝ) - 1 := by
    rw [Nat.cast_sub (m := 1) (n := J) (by omega), Nat.cast_one]
  linarith

/-- Scale invariance of `discriminantVec` under nonzero scalar multiplication. -/
theorem discriminantVec_smul {n : ℕ} {c : ℝ} (hc : c ≠ 0) (u v : EuclideanSpace ℝ (Fin n)) :
    discriminantVec (c • u) (c • v) = discriminantVec u v := by
  rw [discriminantVec_def, discriminantVec_def]
  simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  calc
    (c ^ 2 * (∑ j, u j) ^ 2 + c ^ 2 * (∑ j, v j) ^ 2) /
        (c ^ 2 * ‖u‖ ^ 2 + c ^ 2 * ‖v‖ ^ 2)
      = (c ^ 2 * ((∑ j, u j) ^ 2 + (∑ j, v j) ^ 2)) / (c ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2)) := by
          ring
    _ = ((∑ j, u j) ^ 2 + (∑ j, v j) ^ 2) / (‖u‖ ^ 2 + ‖v‖ ^ 2) :=
          mul_div_mul_left _ _ hc2

/-- Scale invariance of `discriminant J` when both displacement sequences are scaled by `c ≠ 0`. -/
theorem discriminant_scale_invariant (J : ℕ) {c : ℝ} (hc : c ≠ 0) (dX dY : ℕ → ℝ) :
    discriminant J (fun n ↦ c * dX n) (fun n ↦ c * dY n) = discriminant J dX dY := by
  rw [discriminant_def, discriminant_def, discriminantNum_def, discriminantNum_def,
    discriminantDen_def, discriminantDen_def]
  have hdiff : ∀ (d : ℕ → ℝ) (j : ℕ), secondDiff (fun n ↦ c * d n) j = c * secondDiff d j := by
    intro d j
    simp only [secondDiff_apply]
    ring
  simp_rw [hdiff, ← Finset.mul_sum, mul_pow]
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  calc
    (c ^ 2 * (∑ j ∈ Finset.Icc 2 J, secondDiff dX j) ^ 2 +
        c ^ 2 * (∑ j ∈ Finset.Icc 2 J, secondDiff dY j) ^ 2) /
      (∑ j ∈ Finset.Icc 2 J, c ^ 2 * secondDiff dX j ^ 2 +
        ∑ j ∈ Finset.Icc 2 J, c ^ 2 * secondDiff dY j ^ 2)
      = (c ^ 2 * ((∑ j ∈ Finset.Icc 2 J, secondDiff dX j) ^ 2 +
          (∑ j ∈ Finset.Icc 2 J, secondDiff dY j) ^ 2)) /
        (c ^ 2 * (∑ j ∈ Finset.Icc 2 J, secondDiff dX j ^ 2 +
          ∑ j ∈ Finset.Icc 2 J, secondDiff dY j ^ 2)) := by
          simp_rw [← Finset.mul_sum]
          ring
    _ = ((∑ j ∈ Finset.Icc 2 J, secondDiff dX j) ^ 2 +
          (∑ j ∈ Finset.Icc 2 J, secondDiff dY j) ^ 2) /
        (∑ j ∈ Finset.Icc 2 J, secondDiff dX j ^ 2 +
          ∑ j ∈ Finset.Icc 2 J, secondDiff dY j ^ 2) :=
          mul_div_mul_left _ _ hc2

/-! ### 3. Exact Unbiasedness `𝔼[D] = 1` under i.i.d. `N(0, σ)` Increments -/

private noncomputable def sumAxisReflection {n : ℕ} (hn : 0 < n) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  let i₀ : Fin n := ⟨0, hn⟩
  let v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ (1 : ℝ)
  let w : EuclideanSpace ℝ (Fin n) :=
    (√n)⁻¹ • WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))
  Submodule.reflection (ℝ ∙ (v - w))ᗮ

private lemma sumAxisReflection_coord_zero {n : ℕ} (hn : 0 < n)
    (x : EuclideanSpace ℝ (Fin n)) :
    sumAxisReflection hn x ⟨0, hn⟩ = (∑ j : Fin n, x j) / √n := by
  dsimp only [sumAxisReflection]
  let i₀ : Fin n := ⟨0, hn⟩
  let v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ (1 : ℝ)
  let ones : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))
  let w : EuclideanSpace ℝ (Fin n) := (√n)⁻¹ • ones
  have hones_sq : ‖ones‖ ^ 2 = n := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [ones]
  have hones : ‖ones‖ = √n := by
    rw [← hones_sq, Real.sqrt_sq (norm_nonneg _)]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < √n := Real.sqrt_pos.mpr hn_pos
  have hv_norm : ‖v‖ = 1 := by
    simp [v]
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, hones, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsqrt_pos),
      inv_mul_cancel₀ hsqrt_pos.ne']
  have hvw : ‖v‖ = ‖w‖ := hv_norm.trans hw_norm.symm
  let T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    Submodule.reflection (ℝ ∙ (v - w))ᗮ
  have hTv : T v = w := Submodule.reflection_sub hvw
  have hinner_v : T x i₀ = ⟪T x, v⟫_ℝ := by
    have h := EuclideanSpace.inner_single_right i₀ (1 : ℝ) (T x)
    simpa [v] using h.symm
  have hinner_w : ⟪T x, v⟫_ℝ = ⟪x, w⟫_ℝ := by
    calc
      ⟪T x, v⟫_ℝ = ⟪T x, T (T v)⟫_ℝ := by rw [Submodule.reflection_reflection]
      _ = ⟪x, T v⟫_ℝ := T.inner_map_map x (T v)
      _ = ⟪x, w⟫_ℝ := by rw [hTv]
  have hinner_sum : ⟪x, w⟫_ℝ = (∑ j : Fin n, x j) / √n := by
    rw [inner_smul_right, PiLp.inner_apply]
    simp [ones, div_eq_inv_mul]
  exact hinner_v.trans (hinner_w.trans hinner_sum)

private lemma discriminantVec_eq_mul_coordRatio {n : ℕ} (hn : 0 < n)
    (u v : EuclideanSpace ℝ (Fin n)) :
    discriminantVec u v =
      n * (((sumAxisReflection hn u ⟨0, hn⟩) ^ 2 +
          (sumAxisReflection hn v ⟨0, hn⟩) ^ 2) /
        (‖sumAxisReflection hn u‖ ^ 2 + ‖sumAxisReflection hn v‖ ^ 2)) := by
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hu_sum : ∑ j : Fin n, u j = √(n : ℝ) * sumAxisReflection hn u ⟨0, hn⟩ := by
    rw [sumAxisReflection_coord_zero hn u, mul_div_cancel₀ _ hsqrt_pos.ne']
  have hv_sum : ∑ j : Fin n, v j = √(n : ℝ) * sumAxisReflection hn v ⟨0, hn⟩ := by
    rw [sumAxisReflection_coord_zero hn v, mul_div_cancel₀ _ hsqrt_pos.ne']
  rw [discriminantVec_def, hu_sum, hv_sum, (sumAxisReflection hn).norm_map,
    (sumAxisReflection hn).norm_map]
  have hsq : (√(n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  rw [mul_pow, mul_pow, hsq]
  ring

private noncomputable def coordRatio {n : ℕ} (k : Fin n)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  (p.1 k ^ 2 + p.2 k ^ 2) / (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)

private lemma measurable_coordRatio {n : ℕ} (k : Fin n) :
    Measurable (coordRatio k) := by
  unfold coordRatio
  fun_prop

private lemma norm_coordRatio_le_one {n : ℕ} (k : Fin n)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    ‖coordRatio k p‖ ≤ 1 := by
  have hnonneg : 0 ≤ coordRatio k p := by
    unfold coordRatio
    positivity
  rw [Real.norm_of_nonneg hnonneg, coordRatio]
  have h1 : p.1 k ^ 2 ≤ ‖p.1‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (p.1 j)) (Finset.mem_univ k)
  have h2 : p.2 k ^ 2 ≤ ‖p.2‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (p.2 j)) (Finset.mem_univ k)
  by_cases hden : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 0
  · rw [hden, div_zero]
    exact zero_le_one
  · have hden_pos : 0 < ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm hden)
    rw [div_le_one hden_pos]
    linarith

private lemma prod_stdGaussian_measurePreserving_equiv {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    MeasurePreserving (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (T p.1, T p.2))
      ((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).prod
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))))
      ((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).prod
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)))) := by
  have hT : MeasurePreserving T
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)))
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    ⟨T.continuous.measurable, ProbabilityTheory.stdGaussian_map T⟩
  exact hT.prod hT

private lemma integral_coordRatio_eq {n : ℕ} (i₀ k : Fin n) :
    ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n), coordRatio k p
        ∂((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).prod
          (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)))) =
      ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n), coordRatio i₀ p
        ∂((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).prod
          (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)))) := by
  let S : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i₀ k)
  have hS := prod_stdGaussian_measurePreserving_equiv S
  have hcomp : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      coordRatio i₀ (S p.1, S p.2)) = coordRatio k := by
    ext p
    simp [coordRatio, S, LinearIsometryEquiv.piLpCongrLeft_apply]
  rw [← hcomp, ← integral_map hS.measurable.aemeasurable
    (measurable_coordRatio i₀).aestronglyMeasurable, hS.map_eq]

private lemma ae_norm_sq_add_ne_zero_prod_stdGaussian {n : ℕ} (hn : 0 < n) :
    ∀ᵐ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
      ∂((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).prod
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)))),
      ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≠ 0 := by
  let i₀ : Fin n := ⟨0, hn⟩
  let E := EuclideanSpace ℝ (Fin n)
  let μ := ProbabilityTheory.stdGaussian E
  have h1 : MeasurePreserving Prod.fst (μ.prod μ) μ := measurePreserving_fst
  have h2 : MeasurePreserving (fun x : E ↦ x i₀) μ (ProbabilityTheory.gaussianReal 0 1) := by
    have hmp := ProbabilityTheory.measurePreserving_eval_multivariateGaussian
      (ι := Fin n) (μ := 0) (S := (1 : Matrix (Fin n) (Fin n) ℝ)) Matrix.PosSemidef.one (i := i₀)
    simpa [μ, E] using hmp
  have h12 : MeasurePreserving (fun p : E × E ↦ p.1 i₀) (μ.prod μ)
      (ProbabilityTheory.gaussianReal 0 1) := h2.comp h1
  have hnull : (μ.prod μ) {p : E × E | p.1 i₀ = 0} = 0 := by
    change (μ.prod μ) ((fun p : E × E ↦ p.1 i₀) ⁻¹' {0}) = 0
    rw [h12.measure_preimage (MeasurableSet.singleton 0).nullMeasurableSet]
    exact @measure_singleton _ _ _ (ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero) 0
  have hae : ∀ᵐ p : E × E ∂(μ.prod μ), p.1 i₀ ≠ 0 :=
    ae_iff.mpr (by simpa [ne_eq, not_not] using hnull)
  filter_upwards [hae] with p hp
  have hle : p.1 i₀ ^ 2 ≤ ‖p.1‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (p.1 j)) (Finset.mem_univ i₀)
  have hpos : 0 < p.1 i₀ ^ 2 := sq_pos_of_ne_zero hp
  linarith [sq_nonneg ‖p.2‖]

/-- Under the product standard Gaussian measure on
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)` for `n ≥ 1`, the vector variance-ratio
discriminant has exact expectation `1`. -/
theorem integral_discriminantVec_stdGaussian {n : ℕ} (hn : 0 < n) :
    ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      discriminantVec p.1 p.2
      ∂((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).prod
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)))) = 1 := by
  let E := EuclideanSpace ℝ (Fin n)
  let μ := ProbabilityTheory.stdGaussian E
  let i₀ : Fin n := ⟨0, hn⟩
  have hrefl : ∫ p : E × E, discriminantVec p.1 p.2 ∂(μ.prod μ) =
      n * ∫ p : E × E, coordRatio i₀ p ∂(μ.prod μ) := by
    have hfun : (fun p : E × E ↦ discriminantVec p.1 p.2) =
        fun p : E × E ↦ (n : ℝ) * coordRatio i₀
          (sumAxisReflection hn p.1, sumAxisReflection hn p.2) := by
      ext p
      exact discriminantVec_eq_mul_coordRatio hn p.1 p.2
    have hR := prod_stdGaussian_measurePreserving_equiv (sumAxisReflection hn)
    rw [hfun, integral_const_mul,
      ← integral_map hR.measurable.aemeasurable (measurable_coordRatio i₀).aestronglyMeasurable,
      hR.map_eq]
  have hsum_int : (n : ℝ) * ∫ p : E × E, coordRatio i₀ p ∂(μ.prod μ) =
      ∑ k : Fin n, ∫ p : E × E, coordRatio k p ∂(μ.prod μ) := by
    rw [Finset.sum_congr rfl fun k _ ↦ integral_coordRatio_eq i₀ k,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hint_k : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      Integrable (coordRatio k) (μ.prod μ) := fun k _ ↦
    Integrable.of_bound (measurable_coordRatio k).aestronglyMeasurable 1
      (ae_of_all _ (norm_coordRatio_le_one k))
  have hswap : ∑ k : Fin n, ∫ p : E × E, coordRatio k p ∂(μ.prod μ) =
      ∫ p : E × E, ∑ k : Fin n, coordRatio k p ∂(μ.prod μ) :=
    (integral_finsetSum Finset.univ hint_k).symm
  have hae_one : (fun p : E × E ↦ ∑ k : Fin n, coordRatio k p) =ᵐ[μ.prod μ] fun _ ↦ (1 : ℝ) := by
    filter_upwards [ae_norm_sq_add_ne_zero_prod_stdGaussian hn] with p hp
    simp only [coordRatio, ← Finset.sum_div, Finset.sum_add_distrib,
      ← EuclideanSpace.real_norm_sq_eq]
    exact div_self hp
  rw [hrefl, hsum_int, hswap, integral_congr_ae hae_one, integral_const]
  simp

/-- Bundled `Fin (J - 1) ⊕ Fin (J - 1)` family of planar second-difference innovations
`secondDiff dX (k + 2)` and `secondDiff dY (k + 2)` for `2 ≤ j ≤ J`. -/
def secondDiffPair {Ω : Type*} (dX dY : ℕ → Ω → ℝ) (J : ℕ) :
    Fin (J - 1) ⊕ Fin (J - 1) → Ω → ℝ :=
  Sum.elim
    (fun k ω ↦ secondDiff (fun n ↦ dX n ω) (k.1 + 2))
    (fun k ω ↦ secondDiff (fun n ↦ dY n ω) (k.1 + 2))

/-- Definitional equation for `secondDiffPair`. -/
lemma secondDiffPair_def {Ω : Type*} (dX dY : ℕ → Ω → ℝ) (J : ℕ) :
    secondDiffPair dX dY J =
      Sum.elim
        (fun k ω ↦ secondDiff (fun n ↦ dX n ω) (k.1 + 2))
        (fun k ω ↦ secondDiff (fun n ↦ dY n ω) (k.1 + 2)) := rfl

/-- Left branch of `secondDiffPair` (corresponding to `dX`). -/
@[simp, grind =]
lemma secondDiffPair_inl {Ω : Type*} (dX dY : ℕ → Ω → ℝ) (J : ℕ)
    (k : Fin (J - 1)) (ω : Ω) :
    secondDiffPair dX dY J (Sum.inl k) ω = secondDiff (fun n ↦ dX n ω) (k.1 + 2) := rfl

/-- Right branch of `secondDiffPair` (corresponding to `dY`). -/
@[simp, grind =]
lemma secondDiffPair_inr {Ω : Type*} (dX dY : ℕ → Ω → ℝ) (J : ℕ)
    (k : Fin (J - 1)) (ω : Ω) :
    secondDiffPair dX dY J (Sum.inr k) ω = secondDiff (fun n ↦ dY n ω) (k.1 + 2) := rfl

private noncomputable def evalDiscriminant (J : ℕ) :
    (Fin (J - 1) ⊕ Fin (J - 1) → ℝ) → ℝ :=
  fun f ↦ discriminantVec
    (WithLp.toLp 2 (fun k : Fin (J - 1) ↦ f (Sum.inl k)))
    (WithLp.toLp 2 (fun k : Fin (J - 1) ↦ f (Sum.inr k)))

private lemma measurable_evalDiscriminant (J : ℕ) :
    Measurable (evalDiscriminant J) := by
  unfold evalDiscriminant discriminantVec
  fun_prop

private lemma evalDiscriminant_secondDiffPair {Ω : Type*} {J : ℕ} (hJ : 2 ≤ J)
    (dX dY : ℕ → Ω → ℝ) (ω : Ω) :
    evalDiscriminant J (fun s ↦ secondDiffPair dX dY J s ω) =
      discriminant J (fun n ↦ dX n ω) (fun n ↦ dY n ω) := by
  rw [discriminant_eq_discriminantVec hJ]
  rfl

private noncomputable def piSumToProdStdGaussian (n : ℕ)
    (f : Fin n ⊕ Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  (WithLp.toLp 2 (fun k : Fin n ↦ f (Sum.inl k)),
    WithLp.toLp 2 (fun k : Fin n ↦ f (Sum.inr k)))

private lemma measurePreserving_piSumToProdStdGaussian (n : ℕ) :
    MeasurePreserving (piSumToProdStdGaussian n)
      (Measure.pi (fun _ : Fin n ⊕ Fin n ↦ ProbabilityTheory.gaussianReal 0 1))
      ((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).prod
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)))) := by
  let p : Fin n ⊕ Fin n → Prop := fun s ↦ s.isLeft
  have h1 : MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ⊕ Fin n ↦ ℝ) p)
      (Measure.pi (fun _ : Fin n ⊕ Fin n ↦ ProbabilityTheory.gaussianReal 0 1))
      ((Measure.pi (fun _ : {s : Fin n ⊕ Fin n // p s} ↦ ProbabilityTheory.gaussianReal 0 1)).prod
        (Measure.pi (fun _ : {s : Fin n ⊕ Fin n // ¬ p s} ↦
          ProbabilityTheory.gaussianReal 0 1))) :=
    measurePreserving_piEquivPiSubtypeProd
      (fun _ : Fin n ⊕ Fin n ↦ ProbabilityTheory.gaussianReal 0 1) p
  let eL : {s : Fin n ⊕ Fin n // p s} ≃ Fin n :=
    { toFun := fun s ↦ match s with
        | ⟨Sum.inl k, _⟩ => k
        | ⟨Sum.inr _, hs⟩ => False.elim (by simp [p] at hs)
      invFun := fun k ↦ ⟨Sum.inl k, rfl⟩
      left_inv := fun s ↦ by
        rcases s with ⟨k | k, hs⟩
        · rfl
        · simp [p] at hs
      right_inv := fun k ↦ rfl }
  let eR : {s : Fin n ⊕ Fin n // ¬ p s} ≃ Fin n :=
    { toFun := fun s ↦ match s with
        | ⟨Sum.inr k, _⟩ => k
        | ⟨Sum.inl _, hs⟩ => False.elim (by simp [p] at hs)
      invFun := fun k ↦ ⟨Sum.inr k, by simp [p]⟩
      left_inv := fun s ↦ by
        rcases s with ⟨k | k, hs⟩
        · simp [p] at hs
        · rfl
      right_inv := fun k ↦ rfl }
  have hL : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eL)
      (Measure.pi (fun _ : {s : Fin n ⊕ Fin n // p s} ↦ ProbabilityTheory.gaussianReal 0 1))
      (Measure.pi (fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 1)) :=
    measurePreserving_piCongrLeft (fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 1) eL
  have hR : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eR)
      (Measure.pi (fun _ : {s : Fin n ⊕ Fin n // ¬ p s} ↦ ProbabilityTheory.gaussianReal 0 1))
      (Measure.pi (fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 1)) :=
    measurePreserving_piCongrLeft (fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 1) eR
  have hToLp : MeasurePreserving (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n))
      (Measure.pi (fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 1))
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    ⟨by fun_prop, ProbabilityTheory.map_pi_eq_stdGaussian⟩
  have hComp := ((hToLp.comp hL).prod (hToLp.comp hR)).comp h1
  have hEq : piSumToProdStdGaussian n =
      (Prod.map (WithLp.toLp 2) (WithLp.toLp 2) ∘
        Prod.map (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eL)
          (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eR)) ∘
        MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ⊕ Fin n ↦ ℝ) p := by
    funext f
    refine Prod.ext ?_ ?_ <;> rfl
  rw [hEq]
  exact hComp

private noncomputable def standardizedSecondDiffPair {Ω : Type*} (σ : ℝ)
    (dX dY : ℕ → Ω → ℝ) (J : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin (J - 1)) × EuclideanSpace ℝ (Fin (J - 1)) :=
  (WithLp.toLp 2 (fun k : Fin (J - 1) ↦ (√σ)⁻¹ * secondDiff (fun n ↦ dX n ω) (k.1 + 2)),
    WithLp.toLp 2 (fun k : Fin (J - 1) ↦ (√σ)⁻¹ * secondDiff (fun n ↦ dY n ω) (k.1 + 2)))

private lemma hasLaw_standardizedSecondDiffPair {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {J : ℕ} {σ : ℝ} (hσ : 0 < σ) (dX dY : ℕ → Ω → ℝ)
    (hIndep : ProbabilityTheory.iIndepFun (secondDiffPair dX dY J) P)
    (hLaw : ∀ s, ProbabilityTheory.HasLaw (secondDiffPair dX dY J s)
      (ProbabilityTheory.gaussianReal 0 σ.toNNReal) P) :
    ProbabilityTheory.HasLaw
      (standardizedSecondDiffPair σ dX dY J)
      ((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (J - 1)))).prod
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (J - 1)))))
      P := by
  let c : ℝ := (√σ)⁻¹
  let Z : Fin (J - 1) ⊕ Fin (J - 1) → Ω → ℝ := fun s ω ↦ c * secondDiffPair dX dY J s ω
  have hZ_indep : ProbabilityTheory.iIndepFun Z P :=
    hIndep.comp₀ (fun _ ↦ (c * ·)) (fun s ↦ (hLaw s).aemeasurable)
      (fun _ ↦ (measurable_const_mul c).aemeasurable)
  have hZ_law : ∀ s, ProbabilityTheory.HasLaw (Z s) (ProbabilityTheory.gaussianReal 0 1) P := by
    intro s
    have hmap : (ProbabilityTheory.gaussianReal 0 σ.toNNReal).map (c * ·) =
        ProbabilityTheory.gaussianReal 0 1 := by
      rw [ProbabilityTheory.gaussianReal_map_const_mul c, mul_zero]
      congr 1
      ext
      simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, c]
      rw [Real.coe_toNNReal σ hσ.le, inv_pow, Real.sq_sqrt hσ.le, inv_mul_cancel₀ hσ.ne']
    have hmp : MeasurePreserving (c * ·) (ProbabilityTheory.gaussianReal 0 σ.toNNReal)
        (ProbabilityTheory.gaussianReal 0 1) :=
      ⟨measurable_const_mul c, hmap⟩
    exact hmp.fun_comp_hasLaw (hLaw s)
  have hPi : ProbabilityTheory.HasLaw (fun ω s ↦ Z s ω)
      (Measure.pi (fun _ : Fin (J - 1) ⊕ Fin (J - 1) ↦ ProbabilityTheory.gaussianReal 0 1)) P :=
    hZ_indep.hasLaw_pi hZ_law
  have hSum := (measurePreserving_piSumToProdStdGaussian (J - 1)).fun_comp_hasLaw hPi
  have hEq : standardizedSecondDiffPair σ dX dY J =
      fun ω ↦ piSumToProdStdGaussian (J - 1) (fun s ↦ Z s ω) := by
    ext ω <;> rfl
  rw [hEq]
  exact hSum

/-- Exact unbiasedness `𝔼[D] = 1` of the variance-ratio discriminant for any `J ≥ 2` and `σ > 0`
whenever the step-to-step displacement differences `secondDiff dX j` and `secondDiff dY j`
(`2 ≤ j ≤ J`) are mutually independent `N(0, σ)` random variables. -/
theorem integral_discriminant_of_iIndepFun_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {J : ℕ} (hJ : 2 ≤ J) {σ : ℝ} (hσ : 0 < σ) (dX dY : ℕ → Ω → ℝ)
    (hIndep : ProbabilityTheory.iIndepFun (secondDiffPair dX dY J) P)
    (hLaw : ∀ s, ProbabilityTheory.HasLaw (secondDiffPair dX dY J s)
      (ProbabilityTheory.gaussianReal 0 σ.toNNReal) P) :
    ∫ ω, discriminant J (fun n ↦ dX n ω) (fun n ↦ dY n ω) ∂P = 1 := by
  have hn : 0 < J - 1 := by omega
  have hΦ := hasLaw_standardizedSecondDiffPair hσ dX dY hIndep hLaw
  have hc_ne : (√σ)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr hσ)
  let F : EuclideanSpace ℝ (Fin (J - 1)) × EuclideanSpace ℝ (Fin (J - 1)) → ℝ :=
    fun p ↦ discriminantVec p.1 p.2
  have hdisc_eq : (fun ω ↦ discriminant J (fun n ↦ dX n ω) (fun n ↦ dY n ω)) =
      F ∘ standardizedSecondDiffPair σ dX dY J := by
    ext ω
    rw [← discriminant_scale_invariant J hc_ne (fun n ↦ dX n ω) (fun n ↦ dY n ω),
      discriminant_eq_discriminantVec hJ]
    simp only [Function.comp_apply, F, standardizedSecondDiffPair, secondDiff_apply, mul_sub]
  have hmeas : Measurable F := by
    unfold F discriminantVec
    fun_prop
  rw [hdisc_eq]
  exact (hΦ.integral_comp hmeas.aestronglyMeasurable).trans
    (integral_discriminantVec_stdGaussian hn)

/-- Exact unbiasedness `𝔼[D] = 1` at the paper's benchmark horizon `J = 40`. -/
theorem integral_discriminant_forty
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ : ℝ} (hσ : 0 < σ) (dX dY : ℕ → Ω → ℝ)
    (hIndep : ProbabilityTheory.iIndepFun (secondDiffPair dX dY 40) P)
    (hLaw : ∀ s, ProbabilityTheory.HasLaw (secondDiffPair dX dY 40 s)
      (ProbabilityTheory.gaussianReal 0 σ.toNNReal) P) :
    ∫ ω, discriminant 40 (fun n ↦ dX n ω) (fun n ↦ dY n ω) ∂P = 1 :=
  integral_discriminant_of_iIndepFun_gaussianReal (by decide) hσ dX dY hIndep hLaw

/-! ### 4. Multi-Run Sample Mean `D̄_L` -/

/-- Sample mean `D̄_L = L⁻¹ ∑_{ℓ=1}^L D^{(ℓ)}` of the variance-ratio discriminant across `L`
trajectory realizations. -/
noncomputable def empiricalDiscriminantMean (L J : ℕ) (dX dY : Fin L → ℕ → ℝ) : ℝ :=
  (L : ℝ)⁻¹ * ∑ ℓ : Fin L, discriminant J (dX ℓ) (dY ℓ)

/-- Definitional equation for `empiricalDiscriminantMean`. -/
lemma empiricalDiscriminantMean_def (L J : ℕ) (dX dY : Fin L → ℕ → ℝ) :
    empiricalDiscriminantMean L J dX dY =
      (L : ℝ)⁻¹ * ∑ ℓ : Fin L, discriminant J (dX ℓ) (dY ℓ) := rfl

/-- Evaluation of `empiricalDiscriminantMean`. -/
@[simp, grind =]
lemma empiricalDiscriminantMean_apply (L J : ℕ) (dX dY : Fin L → ℕ → ℝ) :
    empiricalDiscriminantMean L J dX dY =
      (L : ℝ)⁻¹ * ∑ ℓ : Fin L, discriminant J (dX ℓ) (dY ℓ) := rfl

/-- Nonnegativity of `empiricalDiscriminantMean`. -/
theorem empiricalDiscriminantMean_nonneg (L J : ℕ) (dX dY : Fin L → ℕ → ℝ) :
    0 ≤ empiricalDiscriminantMean L J dX dY := by
  rw [empiricalDiscriminantMean_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg L))
    (Finset.sum_nonneg fun ℓ _ ↦ discriminant_nonneg J (dX ℓ) (dY ℓ))

/-- Deterministic upper bound `empiricalDiscriminantMean L J dX dY ≤ J - 1` for `0 < L` and
`2 ≤ J`. -/
theorem empiricalDiscriminantMean_le {L J : ℕ} (hL : 0 < L) (hJ : 2 ≤ J)
    (dX dY : Fin L → ℕ → ℝ) :
    empiricalDiscriminantMean L J dX dY ≤ (J : ℝ) - 1 := by
  rw [empiricalDiscriminantMean_def]
  have hsum : ∑ ℓ : Fin L, discriminant J (dX ℓ) (dY ℓ) ≤ (L : ℝ) * ((J : ℝ) - 1) := by
    calc
      ∑ ℓ : Fin L, discriminant J (dX ℓ) (dY ℓ)
        ≤ ∑ _ℓ : Fin L, ((J : ℝ) - 1) :=
          Finset.sum_le_sum fun ℓ _ ↦ discriminant_le hJ (dX ℓ) (dY ℓ)
      _ = (L : ℝ) * ((J : ℝ) - 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  calc
    (L : ℝ)⁻¹ * ∑ ℓ : Fin L, discriminant J (dX ℓ) (dY ℓ)
      ≤ (L : ℝ)⁻¹ * ((L : ℝ) * ((J : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hL_pos.le)
    _ = (J : ℝ) - 1 := by
        rw [← mul_assoc, inv_mul_cancel₀ hL_pos.ne', one_mul]

/-- Joint family of second-difference innovations across `L` independent runs. -/
def multiRunSecondDiffPair {Ω : Type*} (L J : ℕ) (dX dY : Fin L → ℕ → Ω → ℝ) :
    Fin L × (Fin (J - 1) ⊕ Fin (J - 1)) → Ω → ℝ :=
  fun p ω ↦ secondDiffPair (dX p.1) (dY p.1) J p.2 ω

/-- Definitional equation for `multiRunSecondDiffPair`. -/
lemma multiRunSecondDiffPair_def {Ω : Type*} (L J : ℕ) (dX dY : Fin L → ℕ → Ω → ℝ) :
    multiRunSecondDiffPair L J dX dY =
      fun p ω ↦ secondDiffPair (dX p.1) (dY p.1) J p.2 ω := rfl

/-- Evaluation of `multiRunSecondDiffPair`. -/
@[simp, grind =]
lemma multiRunSecondDiffPair_apply {Ω : Type*} (L J : ℕ) (dX dY : Fin L → ℕ → Ω → ℝ)
    (p : Fin L × (Fin (J - 1) ⊕ Fin (J - 1))) (ω : Ω) :
    multiRunSecondDiffPair L J dX dY p ω =
      secondDiffPair (dX p.1) (dY p.1) J p.2 ω := rfl

private lemma run_aemeasurable_discriminant {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L J : ℕ} (hJ : 2 ≤ J) (dX dY : Fin L → ℕ → Ω → ℝ)
    (haem : ∀ p, AEMeasurable (multiRunSecondDiffPair L J dX dY p) P) (ℓ : Fin L) :
    AEMeasurable (fun ω ↦ discriminant J (fun n ↦ dX ℓ n ω) (fun n ↦ dY ℓ n ω)) P := by
  have hfun : (fun ω ↦ discriminant J (fun n ↦ dX ℓ n ω) (fun n ↦ dY ℓ n ω)) =
      fun ω ↦ evalDiscriminant J (fun s ↦ multiRunSecondDiffPair L J dX dY (ℓ, s) ω) := by
    ext ω
    exact (evalDiscriminant_secondDiffPair hJ (dX ℓ) (dY ℓ) ω).symm
  rw [hfun]
  exact (measurable_evalDiscriminant J).comp_aemeasurable
    (AEMeasurable.of_eval fun s ↦ haem (ℓ, s))

private lemma run_pairwise_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L J : ℕ} (hJ : 2 ≤ J) (dX dY : Fin L → ℕ → Ω → ℝ)
    (hIndep : ProbabilityTheory.iIndepFun (multiRunSecondDiffPair L J dX dY) P)
    (haem : ∀ p, AEMeasurable (multiRunSecondDiffPair L J dX dY p) P)
    {ℓ₁ ℓ₂ : Fin L} (hℓ : ℓ₁ ≠ ℓ₂) :
    (fun ω ↦ discriminant J (fun n ↦ dX ℓ₁ n ω) (fun n ↦ dY ℓ₁ n ω)) ⟂ᵢ[P]
      (fun ω ↦ discriminant J (fun n ↦ dX ℓ₂ n ω) (fun n ↦ dY ℓ₂ n ω)) := by
  let W : Fin L × (Fin (J - 1) ⊕ Fin (J - 1)) → Ω → ℝ :=
    fun p ↦ (haem p).mk (multiRunSecondDiffPair L J dX dY p)
  have hW_indep : ProbabilityTheory.iIndepFun W P :=
    hIndep.congr (fun p ↦ (haem p).ae_eq_mk)
  have hW_meas : ∀ p, Measurable (W p) := fun p ↦ (haem p).measurable_mk
  let S : Set (Fin L × (Fin (J - 1) ⊕ Fin (J - 1))) := {p | p.1 = ℓ₁}
  let T : Set (Fin L × (Fin (J - 1) ⊕ Fin (J - 1))) := {p | p.1 = ℓ₂}
  have hST : Disjoint S T := by
    rw [Set.disjoint_left]
    intro p hpS hpT
    exact hℓ (hpS.symm.trans hpT)
  have hBlock := hW_indep.indepFun_set S T hST hW_meas
  let g₁ : (S → ℝ) → (Fin (J - 1) ⊕ Fin (J - 1) → ℝ) := fun f s ↦ f ⟨(ℓ₁, s), rfl⟩
  let g₂ : (T → ℝ) → (Fin (J - 1) ⊕ Fin (J - 1) → ℝ) := fun f s ↦ f ⟨(ℓ₂, s), rfl⟩
  have hg₁ : Measurable g₁ := Measurable.of_eval fun s ↦ measurable_pi_apply _
  have hg₂ : Measurable g₂ := Measurable.of_eval fun s ↦ measurable_pi_apply _
  have hComp := hBlock.comp ((measurable_evalDiscriminant J).comp hg₁)
    ((measurable_evalDiscriminant J).comp hg₂)
  have hae₁ : ((evalDiscriminant J ∘ g₁) ∘ fun ω (p : S) ↦ W p ω) =ᵐ[P]
      fun ω ↦ discriminant J (fun n ↦ dX ℓ₁ n ω) (fun n ↦ dY ℓ₁ n ω) := by
    have hall : ∀ᵐ ω ∂P, ∀ s : Fin (J - 1) ⊕ Fin (J - 1),
        W (ℓ₁, s) ω = multiRunSecondDiffPair L J dX dY (ℓ₁, s) ω :=
      ae_all_iff.mpr fun s ↦ (haem (ℓ₁, s)).ae_eq_mk.symm
    filter_upwards [hall] with ω hω
    rw [← evalDiscriminant_secondDiffPair hJ (dX ℓ₁) (dY ℓ₁) ω]
    simp only [Function.comp_apply, g₁]
    congr 1
    exact funext hω
  have hae₂ : ((evalDiscriminant J ∘ g₂) ∘ fun ω (p : T) ↦ W p ω) =ᵐ[P]
      fun ω ↦ discriminant J (fun n ↦ dX ℓ₂ n ω) (fun n ↦ dY ℓ₂ n ω) := by
    have hall : ∀ᵐ ω ∂P, ∀ s : Fin (J - 1) ⊕ Fin (J - 1),
        W (ℓ₂, s) ω = multiRunSecondDiffPair L J dX dY (ℓ₂, s) ω :=
      ae_all_iff.mpr fun s ↦ (haem (ℓ₂, s)).ae_eq_mk.symm
    filter_upwards [hall] with ω hω
    rw [← evalDiscriminant_secondDiffPair hJ (dX ℓ₂) (dY ℓ₂) ω]
    simp only [Function.comp_apply, g₂]
    congr 1
    exact funext hω
  exact hComp.congr hae₁ hae₂

/-- Exact unbiasedness `𝔼[D̄_L] = 1` of the multi-run sample mean across `L ≥ 1` independent
runs. -/
theorem integral_empiricalDiscriminantMean
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {L J : ℕ} (hL : 0 < L) (hJ : 2 ≤ J) {σ : ℝ} (hσ : 0 < σ)
    (dX dY : Fin L → ℕ → Ω → ℝ)
    (hIndep : ProbabilityTheory.iIndepFun (multiRunSecondDiffPair L J dX dY) P)
    (hLaw : ∀ p, ProbabilityTheory.HasLaw (multiRunSecondDiffPair L J dX dY p)
      (ProbabilityTheory.gaussianReal 0 σ.toNNReal) P) :
    ∫ ω, empiricalDiscriminantMean L J (fun ℓ n ↦ dX ℓ n ω)
      (fun ℓ n ↦ dY ℓ n ω) ∂P = 1 := by
  let D : Fin L → Ω → ℝ := fun ℓ ω ↦ discriminant J (fun n ↦ dX ℓ n ω) (fun n ↦ dY ℓ n ω)
  have hint : ∀ ℓ ∈ (Finset.univ : Finset (Fin L)), Integrable (D ℓ) P := by
    intro ℓ _
    have ha := run_aemeasurable_discriminant hJ dX dY (fun p ↦ (hLaw p).aemeasurable) ℓ
    refine Integrable.of_bound ha.aestronglyMeasurable ((J : ℝ) - 1) (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (discriminant_nonneg J _ _)]
    exact discriminant_le hJ _ _
  have hrun_int : ∀ ℓ : Fin L, ∫ ω, D ℓ ω ∂P = 1 := by
    intro ℓ
    exact integral_discriminant_of_iIndepFun_gaussianReal hJ hσ (dX ℓ) (dY ℓ)
      (hIndep.precomp (g := Prod.mk ℓ) (Prod.mk_right_injective ℓ)) (fun s ↦ hLaw (ℓ, s))
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  simp only [empiricalDiscriminantMean_apply]
  rw [integral_const_mul]
  change (L : ℝ)⁻¹ * ∫ ω, ∑ ℓ : Fin L, D ℓ ω ∂P = 1
  rw [integral_finsetSum Finset.univ hint]
  simp only [hrun_int, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, inv_mul_cancel₀ hL_pos.ne']

/-- Variance bound `Var[D̄_L] ≤ (J - 1)² / L` for the multi-run sample mean across `L ≥ 1`
independent runs. -/
theorem variance_empiricalDiscriminantMean_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {L J : ℕ} (hL : 0 < L) (hJ : 2 ≤ J) {σ : ℝ}
    (dX dY : Fin L → ℕ → Ω → ℝ)
    (hIndep : ProbabilityTheory.iIndepFun (multiRunSecondDiffPair L J dX dY) P)
    (hLaw : ∀ p, ProbabilityTheory.HasLaw (multiRunSecondDiffPair L J dX dY p)
      (ProbabilityTheory.gaussianReal 0 σ.toNNReal) P) :
    ProbabilityTheory.variance
      (fun ω ↦ empiricalDiscriminantMean L J (fun ℓ n ↦ dX ℓ n ω)
        (fun ℓ n ↦ dY ℓ n ω)) P ≤ ((J : ℝ) - 1) ^ 2 / L := by
  let D : Fin L → Ω → ℝ := fun ℓ ω ↦ discriminant J (fun n ↦ dX ℓ n ω) (fun n ↦ dY ℓ n ω)
  have haem : ∀ ℓ : Fin L, AEMeasurable (D ℓ) P :=
    run_aemeasurable_discriminant hJ dX dY (fun p ↦ (hLaw p).aemeasurable)
  have hmemLp : ∀ ℓ ∈ (Finset.univ : Finset (Fin L)), MemLp (D ℓ) 2 P := by
    intro ℓ _
    refine memLp_of_bounded (ae_of_all P fun ω ↦ ⟨discriminant_nonneg J _ _,
      discriminant_le hJ _ _⟩) (haem ℓ).aestronglyMeasurable 2
  have hpwise : Set.Pairwise ↑(Finset.univ : Finset (Fin L)) fun ℓ₁ ℓ₂ ↦ D ℓ₁ ⟂ᵢ[P] D ℓ₂ :=
    fun ℓ₁ _ ℓ₂ _ hℓ ↦
      run_pairwise_indepFun hJ dX dY hIndep (fun p ↦ (hLaw p).aemeasurable) hℓ
  have hvar_single : ∀ ℓ : Fin L, Var[D ℓ; P] ≤ ((J : ℝ) - 1) ^ 2 := by
    intro ℓ
    have hpop := ProbabilityTheory.variance_le_sq_of_bounded
      (ae_of_all P fun ω ↦ ⟨discriminant_nonneg J _ _, discriminant_le hJ _ _⟩) (haem ℓ)
    have hq : (((J : ℝ) - 1 - 0) / 2) ^ 2 ≤ ((J : ℝ) - 1) ^ 2 := by
      have hnonneg : 0 ≤ ((J : ℝ) - 1) ^ 2 := sq_nonneg _
      linarith
    exact hpop.trans hq
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  calc
    Var[fun ω ↦ empiricalDiscriminantMean L J (fun ℓ n ↦ dX ℓ n ω) (fun ℓ n ↦ dY ℓ n ω); P]
      = Var[fun ω ↦ (L : ℝ)⁻¹ * ∑ ℓ : Fin L, D ℓ ω; P] := rfl
    _ = ((L : ℝ)⁻¹) ^ 2 * Var[fun ω ↦ ∑ ℓ : Fin L, D ℓ ω; P] :=
        ProbabilityTheory.variance_const_mul (L : ℝ)⁻¹ _ P
    _ = ((L : ℝ)⁻¹) ^ 2 * Var[∑ ℓ ∈ Finset.univ, D ℓ; P] := by
        congr 2
        ext ω
        simp
    _ = ((L : ℝ)⁻¹) ^ 2 * ∑ ℓ ∈ Finset.univ, Var[D ℓ; P] := by
        rw [ProbabilityTheory.IndepFun.variance_sum hmemLp hpwise]
    _ ≤ ((L : ℝ)⁻¹) ^ 2 * ∑ _ℓ ∈ Finset.univ, ((J : ℝ) - 1) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ ↦ hvar_single ℓ) (sq_nonneg _)
    _ = ((J : ℝ) - 1) ^ 2 / L := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-- Combined unbiasedness `𝔼[D̄_L] = 1` and `O(1 / L)` variance bound
`Var[D̄_L] ≤ (J - 1)² / L` for the multi-run sample mean across `L ≥ 1` independent runs. -/
theorem integral_and_variance_empiricalDiscriminantMean
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {L J : ℕ} (hL : 0 < L) (hJ : 2 ≤ J) {σ : ℝ} (hσ : 0 < σ)
    (dX dY : Fin L → ℕ → Ω → ℝ)
    (hIndep : ProbabilityTheory.iIndepFun (multiRunSecondDiffPair L J dX dY) P)
    (hLaw : ∀ p, ProbabilityTheory.HasLaw (multiRunSecondDiffPair L J dX dY p)
      (ProbabilityTheory.gaussianReal 0 σ.toNNReal) P) :
    (∫ ω, empiricalDiscriminantMean L J (fun ℓ n ↦ dX ℓ n ω)
        (fun ℓ n ↦ dY ℓ n ω) ∂P = 1) ∧
      (ProbabilityTheory.variance
        (fun ω ↦ empiricalDiscriminantMean L J (fun ℓ n ↦ dX ℓ n ω)
          (fun ℓ n ↦ dY ℓ n ω)) P ≤ ((J : ℝ) - 1) ^ 2 / L) :=
  ⟨integral_empiricalDiscriminantMean hL hJ hσ dX dY hIndep hLaw,
    variance_empiricalDiscriminantMean_le hL hJ dX dY hIndep hLaw⟩

/-! ### 5. Maximum Likelihood Estimator of the Innovation Variance `σ` -/

/-- Maximum likelihood estimator `σ̂ = n⁻¹ ∑_{i=1}^n x_i²` of the variance `σ` of `n` i.i.d.
centered Gaussian observations `x₁, ..., xₙ ~ N(0, σ)`. -/
noncomputable def sigmaMLE (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, x i ^ 2

/-- Definitional equation for `sigmaMLE`. -/
lemma sigmaMLE_def (n : ℕ) (x : Fin n → ℝ) :
    sigmaMLE n x = (n : ℝ)⁻¹ * ∑ i : Fin n, x i ^ 2 := rfl

/-- Evaluation of `sigmaMLE`. -/
@[simp, grind =]
lemma sigmaMLE_apply (n : ℕ) (x : Fin n → ℝ) :
    sigmaMLE n x = (n : ℝ)⁻¹ * ∑ i : Fin n, x i ^ 2 := rfl

/-- Nonnegativity of `sigmaMLE`. -/
theorem sigmaMLE_nonneg (n : ℕ) (x : Fin n → ℝ) : 0 ≤ sigmaMLE n x := by
  rw [sigmaMLE_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i))

/-- Strict positivity of `sigmaMLE` when `n > 0` and at least one sample is nonzero. -/
theorem sigmaMLE_pos {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (hx : ∃ i : Fin n, x i ≠ 0) :
    0 < sigmaMLE n x := by
  rw [sigmaMLE_def]
  obtain ⟨i₀, hi₀⟩ := hx
  have hsum : 0 < ∑ i : Fin n, x i ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg (x i)) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hn)) hsum

private lemma prod_gaussianPDFReal_log_sub {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hx : ∃ i : Fin n, x i ≠ 0) {v : ℝ≥0} (hv : 0 < v) :
    Real.log (∏ i : Fin n, ProbabilityTheory.gaussianPDFReal 0 (sigmaMLE n x).toNNReal (x i)) -
        Real.log (∏ i : Fin n, ProbabilityTheory.gaussianPDFReal 0 v (x i)) =
      (n : ℝ) / 2 * ((sigmaMLE n x / v - 1) - Real.log (sigmaMLE n x / v)) := by
  set s : ℝ := sigmaMLE n x
  have hs_pos : 0 < s := sigmaMLE_pos hn x hx
  have hvs_pos : 0 < s.toNNReal := Real.toNNReal_pos.mpr hs_pos
  have hlog_eq : ∀ {w : ℝ≥0}, 0 < w →
      Real.log (∏ i : Fin n, ProbabilityTheory.gaussianPDFReal 0 w (x i)) =
        -(n : ℝ) / 2 * Real.log (2 * Real.pi * w) - (∑ i : Fin n, x i ^ 2) / (2 * w) := by
    intro w hw
    have hw_pos : (0 : ℝ) < w := hw
    have hprod_ne : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        ProbabilityTheory.gaussianPDFReal 0 w (x i) ≠ 0 := fun i _ ↦
      (ProbabilityTheory.gaussianPDFReal_pos 0 w (x i) hw.ne').ne'
    rw [Real.log_prod hprod_ne]
    have hterm : ∀ i : Fin n,
        Real.log (ProbabilityTheory.gaussianPDFReal 0 w (x i)) =
          -(1 / 2 : ℝ) * Real.log (2 * Real.pi * w) - x i ^ 2 / (2 * w) := by
      intro i
      rw [ProbabilityTheory.gaussianPDFReal_def]
      dsimp only
      have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * w) := by positivity
      rw [Real.log_mul (inv_ne_zero hsqrt_pos.ne') (Real.exp_ne_zero _), Real.log_inv,
        Real.log_sqrt (by positivity), Real.log_exp, sub_zero]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_div]
    ring
  have hsum_eq : ∑ i : Fin n, x i ^ 2 = n * s := by
    dsimp only [s]
    rw [sigmaMLE_def]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp
  rw [hlog_eq hvs_pos, hlog_eq hv, hsum_eq, Real.coe_toNNReal s hs_pos.le]
  have hv_pos : (0 : ℝ) < v := hv
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [Real.log_mul h2pi.ne' hs_pos.ne', Real.log_mul h2pi.ne' hv_pos.ne',
    Real.log_div hs_pos.ne' hv_pos.ne']
  have hcancel : (n : ℝ) * s / (2 * s) = (n : ℝ) / 2 := by
    have hs_ne : s ≠ 0 := hs_pos.ne'
    field_simp
  have hdiv : (n : ℝ) * s / (2 * v) = (n : ℝ) / 2 * (s / v) := by
    have hv_ne : (v : ℝ) ≠ 0 := hv_pos.ne'
    field_simp
  rw [hcancel, hdiv]
  ring

/-- Global optimality of `sigmaMLE`: for `n > 0` samples `x : Fin n → ℝ` not all zero,
`sigmaMLE n x` maximizes the i.i.d. centered Gaussian joint likelihood over all `v > 0`. -/
theorem prod_gaussianPDFReal_le_sigmaMLE {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hx : ∃ i : Fin n, x i ≠ 0) {v : ℝ≥0} (hv : 0 < v) :
    ∏ i : Fin n, ProbabilityTheory.gaussianPDFReal 0 v (x i) ≤
      ∏ i : Fin n, ProbabilityTheory.gaussianPDFReal 0 (sigmaMLE n x).toNNReal (x i) := by
  have hs_pos : 0 < sigmaMLE n x := sigmaMLE_pos hn x hx
  have hvs_pos : 0 < (sigmaMLE n x).toNNReal := Real.toNNReal_pos.mpr hs_pos
  have hLv_pos : 0 < ∏ i : Fin n, ProbabilityTheory.gaussianPDFReal 0 v (x i) :=
    Finset.prod_pos fun i _ ↦ ProbabilityTheory.gaussianPDFReal_pos 0 v (x i) hv.ne'
  have hLs_pos : 0 < ∏ i : Fin n,
      ProbabilityTheory.gaussianPDFReal 0 (sigmaMLE n x).toNNReal (x i) :=
    Finset.prod_pos fun i _ ↦ ProbabilityTheory.gaussianPDFReal_pos 0 _ (x i) hvs_pos.ne'
  rw [← Real.log_le_log_iff hLv_pos hLs_pos, ← sub_nonneg,
    prod_gaussianPDFReal_log_sub hn x hx hv]
  have hratio : 0 < sigmaMLE n x / v := div_pos hs_pos hv
  have hlog := Real.log_le_sub_one_of_pos hratio
  exact mul_nonneg (by positivity) (sub_nonneg.mpr hlog)

/-- Strict global optimality (uniqueness) of `sigmaMLE`: for `n > 0` samples not all zero and any
`v > 0` distinct from `(sigmaMLE n x).toNNReal`, the joint Gaussian likelihood at `v` is strictly
smaller than at `sigmaMLE n x`. -/
theorem prod_gaussianPDFReal_lt_sigmaMLE {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hx : ∃ i : Fin n, x i ≠ 0) {v : ℝ≥0} (hv : 0 < v) (hne : v ≠ (sigmaMLE n x).toNNReal) :
    ∏ i : Fin n, ProbabilityTheory.gaussianPDFReal 0 v (x i) <
      ∏ i : Fin n, ProbabilityTheory.gaussianPDFReal 0 (sigmaMLE n x).toNNReal (x i) := by
  have hs_pos : 0 < sigmaMLE n x := sigmaMLE_pos hn x hx
  have hvs_pos : 0 < (sigmaMLE n x).toNNReal := Real.toNNReal_pos.mpr hs_pos
  have hLv_pos : 0 < ∏ i : Fin n, ProbabilityTheory.gaussianPDFReal 0 v (x i) :=
    Finset.prod_pos fun i _ ↦ ProbabilityTheory.gaussianPDFReal_pos 0 v (x i) hv.ne'
  have hLs_pos : 0 < ∏ i : Fin n,
      ProbabilityTheory.gaussianPDFReal 0 (sigmaMLE n x).toNNReal (x i) :=
    Finset.prod_pos fun i _ ↦ ProbabilityTheory.gaussianPDFReal_pos 0 _ (x i) hvs_pos.ne'
  rw [← Real.log_lt_log_iff hLv_pos hLs_pos, ← sub_pos,
    prod_gaussianPDFReal_log_sub hn x hx hv]
  have hratio_pos : 0 < sigmaMLE n x / v := div_pos hs_pos hv
  have hratio_ne : sigmaMLE n x / v ≠ 1 := by
    intro h1
    apply hne
    ext
    rw [Real.coe_toNNReal _ hs_pos.le]
    exact ((div_eq_one_iff_eq (NNReal.coe_pos.mpr hv).ne').mp h1).symm
  have hlog := Real.log_lt_sub_one_of_pos hratio_pos hratio_ne
  exact mul_pos (by positivity) (sub_pos.mpr hlog)

private lemma memLp_sq_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ : ℝ} {X : Ω → ℝ}
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal 0 σ.toNNReal) P) :
    MemLp (fun ω ↦ X ω ^ 2) 2 P := by
  have hid4 : MemLp (id : ℝ → ℝ) 4 (ProbabilityTheory.gaussianReal 0 σ.toNNReal) :=
    ProbabilityTheory.memLp_id_gaussianReal' 4 (by simp)
  have htriple : ENNReal.HolderTriple 4 4 2 := by
    refine ⟨?_⟩
    change ((4 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((4 : ℝ≥0) : ℝ≥0∞)⁻¹ = ((2 : ℝ≥0) : ℝ≥0∞)⁻¹
    rw [← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_add,
      ENNReal.coe_inj]
    norm_num
  have hid2 : MemLp (fun x : ℝ ↦ x ^ 2) 2 (ProbabilityTheory.gaussianReal 0 σ.toNNReal) := by
    have hmul := hid4.fun_mul (r := 2) (hpqr := htriple) hid4
    simpa [pow_two] using hmul
  have haesm : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) (Measure.map X P) :=
    (by fun_prop : Measurable (fun x : ℝ ↦ x ^ 2)).aestronglyMeasurable
  exact (memLp_map_measure_iff haesm hX.aemeasurable).mp (hX.map_eq ▸ hid2)

/-- Second moment `𝔼[X²] = σ` for `X ~ N(0, σ)` (`σ ≥ 0`). -/
theorem integral_sq_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ : ℝ} (hσ : 0 ≤ σ) {X : Ω → ℝ}
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal 0 σ.toNNReal) P) :
    ∫ ω, X ω ^ 2 ∂P = σ := by
  change ∫ ω, ((fun x : ℝ ↦ x ^ 2) ∘ X) ω ∂P = σ
  rw [hX.integral_comp (by fun_prop : Measurable (fun x : ℝ ↦ x ^ 2)).aestronglyMeasurable,
    TauCeti.Probability.integral_sq_gaussianReal, Real.coe_toNNReal σ hσ]
  ring

/-- Fourth moment `𝔼[X⁴] = 3 σ²` and squared variance `Var[X²] = 2 σ²` for `X ~ N(0, σ)`
(`σ ≥ 0`). -/
theorem variance_sq_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {σ : ℝ} (hσ : 0 ≤ σ) {X : Ω → ℝ}
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal 0 σ.toNNReal) P) :
    Var[fun ω ↦ X ω ^ 2; P] = 2 * σ ^ 2 := by
  have hmem : MemLp (fun ω ↦ X ω ^ 2) 2 P := memLp_sq_of_hasLaw_gaussianReal hX
  rw [ProbabilityTheory.variance_eq_sub hmem, integral_sq_of_hasLaw_gaussianReal hσ hX]
  have h4 : ∫ ω, ((fun ω ↦ X ω ^ 2) ^ 2) ω ∂P = 3 * σ ^ 2 := by
    have hcomp : ∫ ω, ((fun ω ↦ X ω ^ 2) ^ 2) ω ∂P =
        ∫ x : ℝ, (x - 0) ^ 4 ∂ProbabilityTheory.gaussianReal 0 σ.toNNReal := by
      have hfn : ((fun ω ↦ X ω ^ 2) ^ 2) = fun ω ↦ (X ω - 0) ^ 4 := by
        ext ω
        simp only [Pi.pow_apply, sub_zero]
        ring
      rw [hfn]
      exact hX.integral_comp
        (by fun_prop : Measurable (fun x : ℝ ↦ (x - 0) ^ 4)).aestronglyMeasurable
    rw [hcomp, TauCeti.Probability.integral_sub_pow_four_gaussianReal, Real.coe_toNNReal σ hσ]
  rw [h4]
  ring

/-- Exact unbiasedness `𝔼[σ̂] = σ` of `sigmaMLE` for `n > 0` identically distributed `N(0, σ)`
samples (`σ ≥ 0`). -/
theorem integral_sigmaMLE {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : 0 ≤ σ) (X : Fin n → Ω → ℝ)
    (hLaw : ∀ i : Fin n,
      ProbabilityTheory.HasLaw (X i) (ProbabilityTheory.gaussianReal 0 σ.toNNReal) P) :
    ∫ ω, sigmaMLE n (fun i ↦ X i ω) ∂P = σ := by
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin n)), Integrable (fun ω ↦ X i ω ^ 2) P :=
    fun i _ ↦ (memLp_sq_of_hasLaw_gaussianReal (hLaw i)).integrable one_le_two
  have hexp : ∀ i : Fin n, ∫ ω, X i ω ^ 2 ∂P = σ :=
    fun i ↦ integral_sq_of_hasLaw_gaussianReal hσ (hLaw i)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [sigmaMLE_apply]
  rw [integral_const_mul, integral_finsetSum Finset.univ hint]
  simp only [hexp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ hn_ne]

/-- Exact variance `Var[σ̂] = 2 σ² / n` of `sigmaMLE` for `n > 0` independent `N(0, σ)` samples
(`σ ≥ 0`). -/
theorem variance_sigmaMLE {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : 0 ≤ σ) (X : Fin n → Ω → ℝ)
    (hIndep : ProbabilityTheory.iIndepFun X P)
    (hLaw : ∀ i : Fin n,
      ProbabilityTheory.HasLaw (X i) (ProbabilityTheory.gaussianReal 0 σ.toNNReal) P) :
    Var[fun ω ↦ sigmaMLE n (fun i ↦ X i ω); P] = 2 * σ ^ 2 / n := by
  let Y : Fin n → Ω → ℝ := fun i ω ↦ X i ω ^ 2
  have hY_mem : ∀ i ∈ (Finset.univ : Finset (Fin n)), MemLp (Y i) 2 P :=
    fun i _ ↦ memLp_sq_of_hasLaw_gaussianReal (hLaw i)
  have hY_indep : ProbabilityTheory.iIndepFun Y P :=
    hIndep.comp₀ (fun _ x ↦ x ^ 2) (fun i ↦ (hLaw i).aemeasurable)
      (fun _ ↦ (by fun_prop : Measurable (fun x : ℝ ↦ x ^ 2)).aemeasurable)
  have hY_pwise : Set.Pairwise ↑(Finset.univ : Finset (Fin n)) fun i j ↦ Y i ⟂ᵢ[P] Y j :=
    fun i _ j _ hij ↦ hY_indep.indepFun hij
  have hY_var : ∀ i : Fin n, Var[Y i; P] = 2 * σ ^ 2 :=
    fun i ↦ variance_sq_of_hasLaw_gaussianReal hσ (hLaw i)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  calc
    Var[fun ω ↦ sigmaMLE n (fun i ↦ X i ω); P]
      = Var[fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω; P] := rfl
    _ = ((n : ℝ)⁻¹) ^ 2 * Var[fun ω ↦ ∑ i : Fin n, Y i ω; P] :=
        ProbabilityTheory.variance_const_mul (n : ℝ)⁻¹ _ P
    _ = ((n : ℝ)⁻¹) ^ 2 * Var[∑ i ∈ Finset.univ, Y i; P] := by
        congr 2
        ext ω
        simp
    _ = ((n : ℝ)⁻¹) ^ 2 * ∑ i ∈ Finset.univ, Var[Y i; P] := by
        rw [ProbabilityTheory.IndepFun.variance_sum hY_mem hY_pwise]
    _ = ((n : ℝ)⁻¹) ^ 2 * ∑ _i ∈ Finset.univ, (2 * σ ^ 2) := by
        refine congrArg (((n : ℝ)⁻¹) ^ 2 * ·) (Finset.sum_congr rfl fun i _ ↦ hY_var i)
    _ = 2 * σ ^ 2 / n := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-- Exact standard deviation `√Var[σ̂] = √(2 / n) * σ` of `sigmaMLE` for `n > 0` independent
`N(0, σ)` samples (`σ ≥ 0`). -/
theorem stdDev_sigmaMLE {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : 0 ≤ σ) (X : Fin n → Ω → ℝ)
    (hIndep : ProbabilityTheory.iIndepFun X P)
    (hLaw : ∀ i : Fin n,
      ProbabilityTheory.HasLaw (X i) (ProbabilityTheory.gaussianReal 0 σ.toNNReal) P) :
    Real.sqrt (Var[fun ω ↦ sigmaMLE n (fun i ↦ X i ω); P]) = Real.sqrt (2 / n) * σ := by
  rw [variance_sigmaMLE hn hσ X hIndep hLaw, show 2 * σ ^ 2 / n = (2 / n) * σ ^ 2 by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hσ]

/-- Exact mean `σ`, variance `σ² / 80`, exact standard deviation `√(1 / 80) * σ`, and two-digit
numerical enclosure `(0.11 * σ, 0.112 * σ)` for `sigmaMLE` on `160` i.i.d. `N(0, σ)` samples
(`σ > 0`), matching the Section 6 accuracy estimate reported as `0.11 σ`. -/
theorem integral_and_stdDev_sigmaMLE_160 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {σ : ℝ} (hσ : 0 < σ) (X : Fin 160 → Ω → ℝ)
    (hIndep : ProbabilityTheory.iIndepFun X P)
    (hLaw : ∀ i : Fin 160,
      ProbabilityTheory.HasLaw (X i) (ProbabilityTheory.gaussianReal 0 σ.toNNReal) P) :
    (∫ ω, sigmaMLE 160 (fun i ↦ X i ω) ∂P = σ) ∧
      (Var[fun ω ↦ sigmaMLE 160 (fun i ↦ X i ω); P] = σ ^ 2 / 80) ∧
      (Real.sqrt (Var[fun ω ↦ sigmaMLE 160 (fun i ↦ X i ω); P]) = Real.sqrt (1 / 80) * σ) ∧
      (0.11 * σ < Real.sqrt (Var[fun ω ↦ sigmaMLE 160 (fun i ↦ X i ω); P]) ∧
        Real.sqrt (Var[fun ω ↦ sigmaMLE 160 (fun i ↦ X i ω); P]) < 0.112 * σ) := by
  have hmean := integral_sigmaMLE (by decide : 0 < 160) hσ.le X hLaw
  have hvar : Var[fun ω ↦ sigmaMLE 160 (fun i ↦ X i ω); P] = σ ^ 2 / 80 := by
    rw [variance_sigmaMLE (by decide : 0 < 160) hσ.le X hIndep hLaw]
    push_cast
    ring
  have hsd : Real.sqrt (Var[fun ω ↦ sigmaMLE 160 (fun i ↦ X i ω); P]) =
      Real.sqrt (1 / 80) * σ := by
    rw [stdDev_sigmaMLE (by decide : 0 < 160) hσ.le X hIndep hLaw]
    norm_num
  have hlow : (0.11 : ℝ) < Real.sqrt (1 / 80) :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hhigh : Real.sqrt (1 / 80) < 0.112 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  exact ⟨hmean, hvar, hsd, by rw [hsd]; exact mul_lt_mul_of_pos_right hlow hσ,
    by rw [hsd]; exact mul_lt_mul_of_pos_right hhigh hσ⟩

/-! ### 6. Non-Vacuity Verification on Canonical Gaussian Random-Walk Increments -/

example :
    ∀ n,
      let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[0.01, 20]
      let dx₀ : EuclideanSpace ℝ (Fin 2) := !₂[0.002, -0.06]
      let g : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[-20, 0.01]
      let dXRef : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ dx₀
      let zPerp : ℕ → ℝ := fun _ ↦ 0.001
      ⟪g n, orthogonalFreezeTrajectory x₀ dx₀ (fun k ↦ ‖g k‖⁻¹ • g k) dXRef zPerp (n + 1) -
        orthogonalFreezeTrajectory x₀ dx₀ (fun k ↦ ‖g k‖⁻¹ • g k) dXRef zPerp n -
        dXRef n⟫_ℝ = 0 := by
  intro n x₀ dx₀ g dXRef zPerp
  refine linearizedResidual_orthogonalFreezeTrajectory x₀ dx₀ g dXRef zPerp (fun _ h ↦ ?_) n
  have h0 : (!₂[-20, 0.01] : EuclideanSpace ℝ (Fin 2)) 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  norm_num at h0

example {L : ℕ} (hL : 0 < L) :
    let σ : ℝ := 10 ^ (-6 : ℤ)
    let P := Measure.pi (fun _ : Fin L × (Fin 39 ⊕ Fin 39) ↦
      ProbabilityTheory.gaussianReal 0 σ.toNNReal)
    let dX : Fin L → ℕ → (Fin L × (Fin 39 ⊕ Fin 39) → ℝ) → ℝ :=
      fun ℓ n ω ↦ ∑ j ∈ Finset.range n, if h : 2 ≤ j ∧ j - 2 < 39 then
        ω (ℓ, Sum.inl ⟨j - 2, h.2⟩) else 0
    let dY : Fin L → ℕ → (Fin L × (Fin 39 ⊕ Fin 39) → ℝ) → ℝ :=
      fun ℓ n ω ↦ ∑ j ∈ Finset.range n, if h : 2 ≤ j ∧ j - 2 < 39 then
        ω (ℓ, Sum.inr ⟨j - 2, h.2⟩) else 0
    (∫ ω, empiricalDiscriminantMean L 40 (fun ℓ n ↦ dX ℓ n ω)
        (fun ℓ n ↦ dY ℓ n ω) ∂P = 1) ∧
      (ProbabilityTheory.variance
        (fun ω ↦ empiricalDiscriminantMean L 40 (fun ℓ n ↦ dX ℓ n ω)
          (fun ℓ n ↦ dY ℓ n ω)) P ≤ ((40 : ℝ) - 1) ^ 2 / L) := by
  intro σ P dX dY
  have hσ : 0 < σ := by norm_num [σ]
  have hpair : multiRunSecondDiffPair L 40 dX dY = fun p ω ↦ ω p := by
    ext p ω
    rcases p with ⟨ℓ, k | k⟩
    · simp only [multiRunSecondDiffPair_apply, secondDiffPair_inl, secondDiff_apply, dX,
        Finset.sum_range_succ, add_sub_cancel_left]
      split_ifs
      · rfl
      · omega
    · simp only [multiRunSecondDiffPair_apply, secondDiffPair_inr, secondDiff_apply, dY,
        Finset.sum_range_succ, add_sub_cancel_left]
      split_ifs
      · rfl
      · omega
  have hIndep : ProbabilityTheory.iIndepFun (multiRunSecondDiffPair L 40 dX dY) P := by
    rw [hpair]
    exact ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hLaw : ∀ p, ProbabilityTheory.HasLaw (multiRunSecondDiffPair L 40 dX dY p)
      (ProbabilityTheory.gaussianReal 0 σ.toNNReal) P := by
    intro p
    rw [hpair]
    exact (measurePreserving_eval
      (fun _ : Fin L × (Fin 39 ⊕ Fin 39) ↦ ProbabilityTheory.gaussianReal 0 σ.toNNReal) p).hasLaw
  exact ⟨integral_empiricalDiscriminantMean hL (by decide) hσ dX dY hIndep hLaw,
    variance_empiricalDiscriminantMean_le hL (by decide) dX dY hIndep hLaw⟩

example :
    let σ : ℝ := 10 ^ (-6 : ℤ)
    let P := Measure.pi (fun _ : Fin 160 ↦ ProbabilityTheory.gaussianReal 0 σ.toNNReal)
    let X : Fin 160 → (Fin 160 → ℝ) → ℝ := fun i ω ↦ ω i
    (∫ ω, sigmaMLE 160 (fun i ↦ X i ω) ∂P = σ) ∧
      (Var[fun ω ↦ sigmaMLE 160 (fun i ↦ X i ω); P] = σ ^ 2 / 80) ∧
      (0.11 * σ < Real.sqrt (Var[fun ω ↦ sigmaMLE 160 (fun i ↦ X i ω); P]) ∧
        Real.sqrt (Var[fun ω ↦ sigmaMLE 160 (fun i ↦ X i ω); P]) < 0.112 * σ) := by
  intro σ P X
  have hσ : 0 < σ := by norm_num [σ]
  have hIndep : ProbabilityTheory.iIndepFun X P :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hLaw : ∀ i : Fin 160,
      ProbabilityTheory.HasLaw (X i) (ProbabilityTheory.gaussianReal 0 σ.toNNReal) P :=
    fun i ↦ (measurePreserving_eval
      (fun _ : Fin 160 ↦ ProbabilityTheory.gaussianReal 0 σ.toNNReal) i).hasLaw
  obtain ⟨hm, hv, _, hlow, hhigh⟩ := integral_and_stdDev_sigmaMLE_160 hσ X hIndep hLaw
  exact ⟨hm, hv, hlow, hhigh⟩

end Papers.arxiv_0905_2181
