module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandre J. Chorin and Xuemin Tu, "Interpolation and Iteration for Nonlinear Filters",
arXiv:0910.3241 (v1), https://arxiv.org/abs/0910.3241. Original paper copyright (c) 2009
Alexandre J. Chorin and Xuemin Tu, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.Filtering.ImplicitSampling
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw

import Mathlib.Analysis.Convex.Mul

/-!
# Marine Ecosystem PZND Model and Resampling Diversity

Formalization of Section 5 ("Example 1") of Alexandre J. Chorin and Xuemin Tu, "Interpolation and
Iteration for Nonlinear Filters" (`arXiv:0910.3241v1`, `CT2arxiv.tex`,
lines 568–650), covering the 4-state marine ecosystem PZND ODE system (Eq. (25)), exact
total-biomass conservation, smoothness away from the pole hyperplanes, the AR(1) growth-rate
dynamics and stationary variance, the 1%-floored Euler discretization preserving strict positivity,
the nonlinear SeaWiFS `log P` observation operator and Jacobian, and exact multinomial resampling
distinct-particle diversity expectations, uniform-weight Jensen optimality, and Table 1 rational
bounds.

Empirical Monte Carlo runs in Table 1 and Figures 1–3 rely on unpublished SeaWiFS satellite data
and external plot files not present in the source repository and are outside the formal scope.

## Main declarations

- `Papers.«arxiv-0910.3241».pzndInit`, `Papers.«arxiv-0910.3241».pzndNoiseStd`,
  `Papers.«arxiv-0910.3241».pzndDrift`,
  `Papers.«arxiv-0910.3241».sum_pzndDrift_eq_zero`, `Papers.«arxiv-0910.3241».contDiffAt_pzndDrift`,
  `Papers.«arxiv-0910.3241».contDiffAt_pzndDrift_of_pos`,
  `Papers.«arxiv-0910.3241».differentiableAt_pzndDrift_of_pos`:
  4-state PZND model (Eq. (25)), total-biomass conservation, and smoothness on the positive
  orthant.
- `Papers.«arxiv-0910.3241».pzndGrowthRate`, `Papers.«arxiv-0910.3241».pzndDeltaStep`,
  `Papers.«arxiv-0910.3241».pzndDeltaVar`,
  `Papers.«arxiv-0910.3241».pzndDeltaVar_eq`, `Papers.«arxiv-0910.3241».pzndDeltaVar_stationary`,
  `Papers.«arxiv-0910.3241».pzndGrowthRate_stationaryVar`,
  `Papers.«arxiv-0910.3241».hasLaw_pzndDeltaNoise`,
  `Papers.«arxiv-0910.3241».integral_pzndDeltaStep_eq`,
  `Papers.«arxiv-0910.3241».variance_pzndDeltaStep_eq`,
  `Papers.«arxiv-0910.3241».integral_pzndGrowthRate_eq`,
  `Papers.«arxiv-0910.3241».variance_pzndGrowthRate_eq`,
  `Papers.«arxiv-0910.3241».variance_pzndGrowthRate_stationary`:
  AR(1) growth-rate dynamics, closed-form and stationary variances, and probabilistic moments.
- `Papers.«arxiv-0910.3241».pzndFloor`, `Papers.«arxiv-0910.3241».pzndFlooredEulerStep`,
  `Papers.«arxiv-0910.3241».pzndFloor_zero_eq`,
  `Papers.«arxiv-0910.3241».pzndFloor_pos`,
  `Papers.«arxiv-0910.3241».pzndFloor_le_pzndFlooredEulerStep`,
  `Papers.«arxiv-0910.3241».pzndFlooredEulerStep_pos`,
  `Papers.«arxiv-0910.3241».pzndFlooredEulerStep_mem_posOrthant`,
  `Papers.«arxiv-0910.3241».pzndFlooredEulerStep_denominators_pos`,
  `Papers.«arxiv-0910.3241».contDiffAt_pzndDrift_of_flooredStep`:
  1%-floored Euler step, strict positivity preservation, and denominator safety.
- `Papers.«arxiv-0910.3241».seawifsObs`, `Papers.«arxiv-0910.3241».seawifsObsVar`,
  `Papers.«arxiv-0910.3241».seawifsJacobian`,
  `Papers.«arxiv-0910.3241».seawifsObsVar_pos`, `Papers.«arxiv-0910.3241».seawifsJacobian_mulVec`,
  `Papers.«arxiv-0910.3241».seawifsObs_not_linear_at_pzndInit`,
  `Papers.«arxiv-0910.3241».hasFDerivAt_seawifsObs`,
  `Papers.«arxiv-0910.3241».hasFDerivAt_seawifsObs_of_flooredStep`:
  nonlinear SeaWiFS `log P` observation operator, variance, and Fréchet derivative.
- `Papers.«arxiv-0910.3241».distinctResampledCount`,
  `Papers.«arxiv-0910.3241».integral_distinctResampledCount_eq`,
  `Papers.«arxiv-0910.3241».concaveOn_one_sub_one_sub_pow`,
  `Papers.«arxiv-0910.3241».distinctResampledCount_le_uniform`,
  `Papers.«arxiv-0910.3241».integral_distinctResampledCount_uniform`,
  `Papers.«arxiv-0910.3241».integral_distinctResampledCount_le_uniform`,
  `Papers.«arxiv-0910.3241».uniform_resampling_diversity_loss_lt`,
  `Papers.«arxiv-0910.3241».table1_uniform_hundred_bounds`,
  `Papers.«arxiv-0910.3241».table1_uniform_ten_bounds`:
  exact resampling distinct-particle expectation, uniform optimality via concavity, diversity loss
  even for equal weights, and Table 1 rational bounds (`M = 100` and `M = 10`).

## Source correspondence

- `CT2arxiv.tex` (`arXiv:0910.3241v1`, Section 5, lines 568–650):
  - Lines 576–586 (Eq. (25)): `pzndInit`, `pzndNoiseStd`, `pzndDrift`,
    `sum_pzndDrift_eq_zero`, `contDiffAt_pzndDrift`, `pzndGrowthRate`, `pzndDeltaStep`,
    `pzndDeltaVar`, `pzndDeltaVar_eq`, `variance_pzndDeltaStep_eq`, `variance_pzndGrowthRate_eq`.
  - Lines 588–592: `seawifsObs`, `seawifsObsVar`, `seawifsJacobian`,
    `seawifsObs_not_linear_at_pzndInit`, `hasFDerivAt_seawifsObs`.
  - Lines 596–597: `pzndFloor`, `pzndFlooredEulerStep`, `pzndFloor_zero_eq`,
    `pzndFlooredEulerStep_pos`, `pzndFlooredEulerStep_denominators_pos`.
  - Lines 608–610 and Table 1 (lines 619–630): `distinctResampledCount`,
    `integral_distinctResampledCount_eq`, `distinctResampledCount_le_uniform`,
    `integral_distinctResampledCount_uniform`, `uniform_resampling_diversity_loss_lt`,
    `table1_uniform_hundred_bounds`, `table1_uniform_ten_bounds`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_0910_3241

/-! ### 1. Four-state PZND marine ecosystem model (Eq. (25)) -/

section PZNDModel

/-- Initial state $(P(0), Z(0), N(0), D(0)) = (0.125, 0.00708, 0.764, 0.136)$ of the 4-state
marine ecosystem model (`CT2arxiv.tex`, L576). -/
def pzndInit : Fin 4 → ℝ := ![0.125, 0.00708, 0.764, 0.136]

/-- Definitional unfolding of `pzndInit`. -/
lemma pzndInit_def : pzndInit = ![0.125, 0.00708, 0.764, 0.136] := rfl

/-- Pointwise evaluation of `pzndInit`. -/
@[simp, grind =]
lemma pzndInit_apply (i : Fin 4) : pzndInit i = ![0.125, 0.00708, 0.764, 0.136] i := rfl

lemma pzndInit_zero : pzndInit 0 = 0.125 := rfl
lemma pzndInit_one : pzndInit 1 = 0.00708 := rfl
lemma pzndInit_two : pzndInit 2 = 0.764 := rfl
lemma pzndInit_three : pzndInit 3 = 0.136 := rfl

/-- System noise standard deviations $\sigma_i = 0.01 x_i(0)$ (`CT2arxiv.tex`, L586). -/
def pzndNoiseStd (i : Fin 4) : ℝ := 0.01 * pzndInit i

/-- Definitional unfolding of `pzndNoiseStd`. -/
lemma pzndNoiseStd_def : pzndNoiseStd = fun i ↦ 0.01 * pzndInit i := rfl

/-- Pointwise evaluation of `pzndNoiseStd`. -/
@[simp, grind =]
lemma pzndNoiseStd_apply (i : Fin 4) : pzndNoiseStd i = 0.01 * pzndInit i := rfl

/-- Strict positivity of every PZND system noise standard deviation. -/
lemma pzndNoiseStd_pos (i : Fin 4) : 0 < pzndNoiseStd i := by
  fin_cases i <;> norm_num [pzndInit_zero, pzndInit_one, pzndInit_two, pzndInit_three]

/-- Deterministic drift vector field $(dP/dt, dZ/dt, dN/dt, dD/dt)$ of the PZND ecosystem
model (Eq. (25), `CT2arxiv.tex`, L578–581) parameterized by growth rate $\gamma$. -/
noncomputable def pzndDrift (γ : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![(x 2 / (0.2 + x 2)) * γ * x 0 - 0.1 * x 0 - 0.6 * (x 0 / (0.1 + x 0)) * x 1,
    0.18 * (x 0 / (0.1 + x 0)) * x 1 - 0.1 * x 1,
    0.1 * x 3 + 0.24 * (x 0 / (0.1 + x 0)) * x 1
      - γ * x 0 * (x 2 / (0.2 + x 2)) + 0.05 * x 1,
    -0.1 * x 3 + 0.1 * x 0 + 0.18 * (x 0 / (0.1 + x 0)) * x 1 + 0.05 * x 1]

/-- Definitional unfolding of `pzndDrift`. -/
lemma pzndDrift_def (γ : ℝ) : pzndDrift γ = fun x ↦
    ![(x 2 / (0.2 + x 2)) * γ * x 0 - 0.1 * x 0 - 0.6 * (x 0 / (0.1 + x 0)) * x 1,
      0.18 * (x 0 / (0.1 + x 0)) * x 1 - 0.1 * x 1,
      0.1 * x 3 + 0.24 * (x 0 / (0.1 + x 0)) * x 1
        - γ * x 0 * (x 2 / (0.2 + x 2)) + 0.05 * x 1,
      -0.1 * x 3 + 0.1 * x 0 + 0.18 * (x 0 / (0.1 + x 0)) * x 1 + 0.05 * x 1] := rfl

/-- Pointwise evaluation of `pzndDrift γ x i`. -/
@[simp, grind =]
lemma pzndDrift_apply (γ : ℝ) (x : Fin 4 → ℝ) (i : Fin 4) : pzndDrift γ x i =
    (![(x 2 / (0.2 + x 2)) * γ * x 0 - 0.1 * x 0 - 0.6 * (x 0 / (0.1 + x 0)) * x 1,
      0.18 * (x 0 / (0.1 + x 0)) * x 1 - 0.1 * x 1,
      0.1 * x 3 + 0.24 * (x 0 / (0.1 + x 0)) * x 1
        - γ * x 0 * (x 2 / (0.2 + x 2)) + 0.05 * x 1,
      -0.1 * x 3 + 0.1 * x 0 + 0.18 * (x 0 / (0.1 + x 0)) * x 1 + 0.05 * x 1] :
      Fin 4 → ℝ) i := rfl

lemma pzndDrift_zero (γ : ℝ) (x : Fin 4 → ℝ) : pzndDrift γ x 0 =
    (x 2 / (0.2 + x 2)) * γ * x 0 - 0.1 * x 0 - 0.6 * (x 0 / (0.1 + x 0)) * x 1 := rfl

lemma pzndDrift_one (γ : ℝ) (x : Fin 4 → ℝ) : pzndDrift γ x 1 =
    0.18 * (x 0 / (0.1 + x 0)) * x 1 - 0.1 * x 1 := rfl

lemma pzndDrift_two (γ : ℝ) (x : Fin 4 → ℝ) : pzndDrift γ x 2 =
    0.1 * x 3 + 0.24 * (x 0 / (0.1 + x 0)) * x 1
      - γ * x 0 * (x 2 / (0.2 + x 2)) + 0.05 * x 1 := rfl

lemma pzndDrift_three (γ : ℝ) (x : Fin 4 → ℝ) : pzndDrift γ x 3 =
    -0.1 * x 3 + 0.1 * x 0 + 0.18 * (x 0 / (0.1 + x 0)) * x 1 + 0.05 * x 1 := rfl

/-- **Exact total-biomass conservation**: the deterministic PZND drift components sum identically
to zero for every growth rate $\gamma$ and state $x \in \mathbb{R}^4$. -/
theorem sum_pzndDrift_eq_zero (γ : ℝ) (x : Fin 4 → ℝ) : ∑ i : Fin 4, pzndDrift γ x i = 0 := by
  rw [Fin.sum_univ_four, pzndDrift_zero, pzndDrift_one, pzndDrift_two, pzndDrift_three]
  ring

private lemma contDiffAt_pzndGrazing {n : WithTop ℕ∞} {x : Fin 4 → ℝ} (hx0 : x 0 ≠ -0.1) :
    ContDiffAt ℝ n (fun y : Fin 4 → ℝ ↦ y 0 / (0.1 + y 0)) x := by
  have hx : 0.1 + x 0 ≠ 0 := fun h ↦ hx0 (by linarith)
  exact (contDiffAt_apply ℝ (fun _ : Fin 4 ↦ ℝ) (n := n) 0 x).div
    (contDiffAt_const.add (contDiffAt_apply ℝ (fun _ : Fin 4 ↦ ℝ) (n := n) 0 x)) hx

private lemma contDiffAt_pzndUptake {n : WithTop ℕ∞} {x : Fin 4 → ℝ} (hx2 : x 2 ≠ -0.2) :
    ContDiffAt ℝ n (fun y : Fin 4 → ℝ ↦ y 2 / (0.2 + y 2)) x := by
  have hx : 0.2 + x 2 ≠ 0 := fun h ↦ hx2 (by linarith)
  exact (contDiffAt_apply ℝ (fun _ : Fin 4 ↦ ℝ) (n := n) 2 x).div
    (contDiffAt_const.add (contDiffAt_apply ℝ (fun _ : Fin 4 ↦ ℝ) (n := n) 2 x)) hx

/-- Smoothness (`ContDiffAt ℝ n`) of `pzndDrift γ` at every state away from the Michaelis–Menten
poles $P = -0.1$ and $N = -0.2$. -/
theorem contDiffAt_pzndDrift (n : WithTop ℕ∞) (γ : ℝ) {x : Fin 4 → ℝ}
    (hx0 : x 0 ≠ -0.1) (hx2 : x 2 ≠ -0.2) :
    ContDiffAt ℝ n (pzndDrift γ) x := by
  rw [contDiffAt_pi]
  intro i
  have hP := contDiffAt_apply ℝ (fun _ : Fin 4 ↦ ℝ) (n := n) 0 x
  have hZ := contDiffAt_apply ℝ (fun _ : Fin 4 ↦ ℝ) (n := n) 1 x
  have hD := contDiffAt_apply ℝ (fun _ : Fin 4 ↦ ℝ) (n := n) 3 x
  have hG := contDiffAt_pzndGrazing (n := n) hx0
  have hU := contDiffAt_pzndUptake (n := n) hx2
  fin_cases i
  · change ContDiffAt ℝ n (fun y ↦
        (y 2 / (0.2 + y 2)) * γ * y 0 - 0.1 * y 0 - 0.6 * (y 0 / (0.1 + y 0)) * y 1) x
    exact (((hU.mul contDiffAt_const).mul hP).sub (contDiffAt_const.mul hP)).sub
      ((contDiffAt_const.mul hG).mul hZ)
  · change ContDiffAt ℝ n (fun y ↦ 0.18 * (y 0 / (0.1 + y 0)) * y 1 - 0.1 * y 1) x
    exact ((contDiffAt_const.mul hG).mul hZ).sub (contDiffAt_const.mul hZ)
  · change ContDiffAt ℝ n (fun y ↦
        0.1 * y 3 + 0.24 * (y 0 / (0.1 + y 0)) * y 1
          - γ * y 0 * (y 2 / (0.2 + y 2)) + 0.05 * y 1) x
    exact (((contDiffAt_const.mul hD).add ((contDiffAt_const.mul hG).mul hZ)).sub
      ((contDiffAt_const.mul hP).mul hU)).add (contDiffAt_const.mul hZ)
  · change ContDiffAt ℝ n (fun y ↦
        -0.1 * y 3 + 0.1 * y 0 + 0.18 * (y 0 / (0.1 + y 0)) * y 1 + 0.05 * y 1) x
    exact (((contDiffAt_const.mul hD).add (contDiffAt_const.mul hP)).add
      ((contDiffAt_const.mul hG).mul hZ)).add (contDiffAt_const.mul hZ)

/-- Smoothness (`ContDiffAt ℝ n`) of `pzndDrift γ` on the positive orthant
$\{x \in \mathbb{R}^4 \mid \forall i,\ 0 < x_i\}$. -/
theorem contDiffAt_pzndDrift_of_pos (n : WithTop ℕ∞) (γ : ℝ) {x : Fin 4 → ℝ}
    (hx : ∀ i, 0 < x i) :
    ContDiffAt ℝ n (pzndDrift γ) x :=
  contDiffAt_pzndDrift n γ (by linarith [hx 0]) (by linarith [hx 2])

/-- Differentiability of `pzndDrift γ` at every point in the positive orthant. -/
theorem differentiableAt_pzndDrift_of_pos (γ : ℝ) {x : Fin 4 → ℝ} (hx : ∀ i, 0 < x i) :
    DifferentiableAt ℝ (pzndDrift γ) x :=
  (contDiffAt_pzndDrift_of_pos ⊤ γ hx).differentiableAt (by simp)

end PZNDModel

/-! ### 2. AR(1) growth-rate dynamics and stationary variance (`CT2arxiv.tex`, L585) -/

section GrowthRateAR1

/-- Affine growth-rate map $\gamma(\Delta\gamma) = 0.14 + 3\Delta\gamma$ (`CT2arxiv.tex`, L585). -/
def pzndGrowthRate (Δγ : ℝ) : ℝ := 0.14 + 3 * Δγ

/-- Definitional unfolding of `pzndGrowthRate`. -/
lemma pzndGrowthRate_def : pzndGrowthRate = fun Δγ ↦ 0.14 + 3 * Δγ := rfl

/-- Pointwise evaluation of `pzndGrowthRate`. -/
@[simp, grind =]
lemma pzndGrowthRate_apply (Δγ : ℝ) : pzndGrowthRate Δγ = 0.14 + 3 * Δγ := rfl

/-- One-step AR(1) transition $\Delta\gamma_t = 0.9 \Delta\gamma_{t-1} + 0.01 \eta_t$
(`CT2arxiv.tex`, L585–586). -/
def pzndDeltaStep (Δγ η : ℝ) : ℝ := 0.9 * Δγ + 0.01 * η

/-- Definitional unfolding of `pzndDeltaStep`. -/
lemma pzndDeltaStep_def : pzndDeltaStep = fun Δγ η ↦ 0.9 * Δγ + 0.01 * η := rfl

/-- Pointwise evaluation of `pzndDeltaStep`. -/
@[simp, grind =]
lemma pzndDeltaStep_apply (Δγ η : ℝ) : pzndDeltaStep Δγ η = 0.9 * Δγ + 0.01 * η := rfl

/-- Exact variance recursion $v_{t+1} = 0.81 v_t + 0.01^2$ starting from $v_0$. -/
def pzndDeltaVar (v₀ : ℝ) : ℕ → ℝ
  | 0 => v₀
  | t + 1 => 0.81 * pzndDeltaVar v₀ t + 0.01 ^ 2

/-- Base value of `pzndDeltaVar`. -/
@[simp, grind =]
lemma pzndDeltaVar_zero (v₀ : ℝ) : pzndDeltaVar v₀ 0 = v₀ := rfl

/-- Inductive step of `pzndDeltaVar`. -/
@[simp, grind =]
lemma pzndDeltaVar_succ (v₀ : ℝ) (t : ℕ) :
    pzndDeltaVar v₀ (t + 1) = 0.81 * pzndDeltaVar v₀ t + 0.01 ^ 2 := rfl

/-- **Closed-form AR(1) variance**: $v_t = 0.81^t v_0 + (1 - 0.81^t) / 1900$. -/
theorem pzndDeltaVar_eq (v₀ : ℝ) (t : ℕ) :
    pzndDeltaVar v₀ t = 0.81 ^ t * v₀ + (1 - 0.81 ^ t) * (1 / 1900) := by
  induction t with
  | zero => simp
  | succ t ih => rw [pzndDeltaVar_succ, ih]; ring

/-- Stationary fixed point $v_t = 1 / 1900$ when $v_0 = 1 / 1900$. -/
theorem pzndDeltaVar_stationary (t : ℕ) : pzndDeltaVar (1 / 1900) t = 1 / 1900 := by
  rw [pzndDeltaVar_eq]; ring

/-- Stationary variance of $\gamma_t = 0.14 + 3\Delta\gamma_t$: $9 / 1900$. -/
theorem pzndGrowthRate_stationaryVar : (3 : ℝ) ^ 2 * (1 / 1900) = 9 / 1900 := by
  norm_num

section ProbabilityMoments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The scaled innovation $0.01 \eta$ has law $\mathcal{N}(0, 0.01^2)$ when
$\eta \sim \mathcal{N}(0, 1)$. -/
theorem hasLaw_pzndDeltaNoise {η : Ω → ℝ} (hη : HasLaw η (gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ 0.01 * η ω) (gaussianReal 0 ⟨0.01 ^ 2, by norm_num⟩) P := by
  have h := gaussianReal_const_mul hη 0.01
  rw [mul_zero, mul_one] at h
  exact h

/-- Expectation propagation $\mathbb{E}[\Delta\gamma_t] = 0.9 \mathbb{E}[\Delta\gamma_{t-1}]$ for
standard Gaussian innovation $\eta \sim \mathcal{N}(0, 1)$. -/
theorem integral_pzndDeltaStep_eq {ΔγPrev η : Ω → ℝ} (hΔγ : MemLp ΔγPrev 2 P)
    (hη : HasLaw η (gaussianReal 0 1) P) :
    ∫ ω, pzndDeltaStep (ΔγPrev ω) (η ω) ∂P = 0.9 * ∫ ω, ΔγPrev ω ∂P := by
  have hP : IsProbabilityMeasure P := hη.isProbabilityMeasure
  have hΔγ_int : Integrable ΔγPrev P := hΔγ.integrable one_le_two
  have hη_int : Integrable η P := hη.integrable ((memLp_id_gaussianReal 1).integrable le_rfl)
  have hη_mean : ∫ ω, η ω ∂P = 0 := by rw [hη.integral_eq, integral_id_gaussianReal]
  simp only [pzndDeltaStep_apply]
  rw [integral_add (hΔγ_int.const_mul 0.9) (hη_int.const_mul 0.01),
    integral_const_mul, integral_const_mul, hη_mean, mul_zero, add_zero]

/-- Variance recursion $\mathrm{Var}(\Delta\gamma_t) = 0.81 \mathrm{Var}(\Delta\gamma_{t-1}) +
0.01^2$ when $\eta \sim \mathcal{N}(0, 1)$ is independent of $\Delta\gamma_{t-1}$. -/
theorem variance_pzndDeltaStep_eq {ΔγPrev η : Ω → ℝ} (hΔγ : MemLp ΔγPrev 2 P)
    (hη : HasLaw η (gaussianReal 0 1) P) (hind : IndepFun ΔγPrev η P) :
    Var[fun ω ↦ pzndDeltaStep (ΔγPrev ω) (η ω); P] = 0.81 * Var[ΔγPrev; P] + 0.01 ^ 2 := by
  have hη_lp : MemLp η 2 P := hη.memLp (memLp_id_gaussianReal' 2 (by simp))
  have hind_scaled : (fun ω ↦ 0.9 * ΔγPrev ω) ⟂ᵢ[P] (fun ω ↦ 0.01 * η ω) :=
    hind.comp (measurable_const_mul 0.9) (measurable_const_mul 0.01)
  have hvar_η : Var[η; P] = 1 := by rw [hη.variance_eq, variance_id_gaussianReal]; norm_num
  simp only [pzndDeltaStep_apply]
  rw [hind_scaled.variance_fun_add (hΔγ.const_mul 0.9) (hη_lp.const_mul 0.01),
    variance_const_mul, variance_const_mul, hvar_η]
  norm_num

/-- Mean of $\gamma_t = 0.14 + 3\Delta\gamma_t$:
$\mathbb{E}[\gamma_t] = 0.14 + 3\mathbb{E}[\Delta\gamma_t]$. -/
theorem integral_pzndGrowthRate_eq [IsProbabilityMeasure P] {Δγ : Ω → ℝ}
    (hΔγ : Integrable Δγ P) :
    ∫ ω, pzndGrowthRate (Δγ ω) ∂P = 0.14 + 3 * ∫ ω, Δγ ω ∂P := by
  simp only [pzndGrowthRate_apply]
  rw [integral_add (integrable_const 0.14) (hΔγ.const_mul 3), integral_const, smul_eq_mul,
    probReal_univ, one_mul, integral_const_mul]

/-- Variance of $\gamma_t = 0.14 + 3\Delta\gamma_t$:
$\mathrm{Var}(\gamma_t) = 9\,\mathrm{Var}(\Delta\gamma_t)$. -/
theorem variance_pzndGrowthRate_eq [IsProbabilityMeasure P] {Δγ : Ω → ℝ}
    (hΔγ : AEStronglyMeasurable Δγ P) :
    Var[fun ω ↦ pzndGrowthRate (Δγ ω); P] = 9 * Var[Δγ; P] := by
  simp only [pzndGrowthRate_apply]
  rw [variance_const_add (hΔγ.const_mul 3), variance_const_mul]
  norm_num

/-- Stationary growth-rate variance: if $\mathrm{Var}(\Delta\gamma_{t-1}) = 1/1900$, then
$\mathrm{Var}(\gamma_t) = 9 / 1900$. -/
theorem variance_pzndGrowthRate_stationary [IsProbabilityMeasure P] {ΔγPrev η : Ω → ℝ}
    (hΔγ : MemLp ΔγPrev 2 P) (hη : HasLaw η (gaussianReal 0 1) P)
    (hind : IndepFun ΔγPrev η P) (hstat : Var[ΔγPrev; P] = 1 / 1900) :
    Var[fun ω ↦ pzndGrowthRate (pzndDeltaStep (ΔγPrev ω) (η ω)); P] = 9 / 1900 := by
  have hstep_meas : AEStronglyMeasurable (fun ω ↦ pzndDeltaStep (ΔγPrev ω) (η ω)) P :=
    (hΔγ.aestronglyMeasurable.const_mul 0.9).add
      (hη.aemeasurable.aestronglyMeasurable.const_mul 0.01)
  rw [variance_pzndGrowthRate_eq hstep_meas, variance_pzndDeltaStep_eq hΔγ hη hind, hstat]
  norm_num

end ProbabilityMoments

end GrowthRateAR1

/-! ### 3. Floored Euler discretization and positivity (`CT2arxiv.tex`, L596–597) -/

section FlooredEuler

/-- One-percent positive floor $0.01 x_i(0)$ enforcing positivity (`CT2arxiv.tex`, L597). -/
def pzndFloor (i : Fin 4) : ℝ := 0.01 * pzndInit i

/-- Definitional unfolding of `pzndFloor`. -/
lemma pzndFloor_def : pzndFloor = fun i ↦ 0.01 * pzndInit i := rfl

/-- Pointwise evaluation of `pzndFloor`. -/
@[simp, grind =]
lemma pzndFloor_apply (i : Fin 4) : pzndFloor i = 0.01 * pzndInit i := rfl

/-- Numerical phytoplankton floor $0.01 P(0) = 0.00125$. -/
lemma pzndFloor_zero_eq : pzndFloor 0 = 0.00125 := by
  norm_num [pzndInit_zero]

/-- Every PZND floor coordinate is strictly positive. -/
lemma pzndFloor_pos (i : Fin 4) : 0 < pzndFloor i := by
  fin_cases i <;> norm_num [pzndInit_zero, pzndInit_one, pzndInit_two, pzndInit_three]

/-- One-step 1%-floored Euler–Maruyama update for the PZND ecosystem (`CT2arxiv.tex`, L596–597). -/
noncomputable def pzndFlooredEulerStep (dt γ : ℝ) (ξ x : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  max (x i + pzndDrift γ x i * dt + pzndNoiseStd i * ξ i) (pzndFloor i)

/-- Definitional unfolding of `pzndFlooredEulerStep`. -/
lemma pzndFlooredEulerStep_def (dt γ : ℝ) (ξ x : Fin 4 → ℝ) :
    pzndFlooredEulerStep dt γ ξ x =
      fun i ↦ max (x i + pzndDrift γ x i * dt + pzndNoiseStd i * ξ i) (pzndFloor i) := rfl

/-- Pointwise evaluation of `pzndFlooredEulerStep`. -/
@[simp, grind =]
lemma pzndFlooredEulerStep_apply (dt γ : ℝ) (ξ x : Fin 4 → ℝ) (i : Fin 4) :
    pzndFlooredEulerStep dt γ ξ x i =
      max (x i + pzndDrift γ x i * dt + pzndNoiseStd i * ξ i) (pzndFloor i) := rfl

/-- Every coordinate after `pzndFlooredEulerStep` is bounded below by `pzndFloor`. -/
theorem pzndFloor_le_pzndFlooredEulerStep (dt γ : ℝ) (ξ x : Fin 4 → ℝ) (i : Fin 4) :
    pzndFloor i ≤ pzndFlooredEulerStep dt γ ξ x i :=
  le_max_right _ _

/-- **Strict positivity preservation**: every coordinate after `pzndFlooredEulerStep` is strictly
positive, unconditionally in `dt`, `γ`, `ξ`, and `x`. -/
theorem pzndFlooredEulerStep_pos (dt γ : ℝ) (ξ x : Fin 4 → ℝ) (i : Fin 4) :
    0 < pzndFlooredEulerStep dt γ ξ x i :=
  (pzndFloor_pos i).trans_le (pzndFloor_le_pzndFlooredEulerStep dt γ ξ x i)

/-- Membership of the floored Euler iterate in the open positive orthant. -/
theorem pzndFlooredEulerStep_mem_posOrthant (dt γ : ℝ) (ξ x : Fin 4 → ℝ) :
    pzndFlooredEulerStep dt γ ξ x ∈ {y : Fin 4 → ℝ | ∀ i, 0 < y i} :=
  fun i ↦ pzndFlooredEulerStep_pos dt γ ξ x i

/-- Both Michaelis–Menten denominators $0.1 + P$ and $0.2 + N$ remain strictly positive after every
floored Euler step. -/
theorem pzndFlooredEulerStep_denominators_pos (dt γ : ℝ) (ξ x : Fin 4 → ℝ) :
    0 < 0.1 + pzndFlooredEulerStep dt γ ξ x 0 ∧
      0 < 0.2 + pzndFlooredEulerStep dt γ ξ x 2 :=
  ⟨by linarith [pzndFlooredEulerStep_pos dt γ ξ x 0],
    by linarith [pzndFlooredEulerStep_pos dt γ ξ x 2]⟩

/-- The PZND drift remains `ContDiffAt ℝ n` at every state produced by `pzndFlooredEulerStep`. -/
theorem contDiffAt_pzndDrift_of_flooredStep (n : WithTop ℕ∞) (γ dt γ' : ℝ) (ξ x : Fin 4 → ℝ) :
    ContDiffAt ℝ n (pzndDrift γ) (pzndFlooredEulerStep dt γ' ξ x) :=
  contDiffAt_pzndDrift_of_pos n γ (pzndFlooredEulerStep_mem_posOrthant dt γ' ξ x)

end FlooredEuler

/-! ### 4. SeaWiFS nonlinear `log P` observation operator (`CT2arxiv.tex`, L588–592) -/

section SeaWiFSObs

/-- SeaWiFS satellite ocean-color observation operator $h(x) = (\log P)$ (`CT2arxiv.tex`, L591). -/
noncomputable def seawifsObs (x : Fin 4 → ℝ) : Fin 1 → ℝ := fun _ ↦ Real.log (x 0)

/-- Definitional unfolding of `seawifsObs`. -/
lemma seawifsObs_def : seawifsObs = fun x _ ↦ Real.log (x 0) := rfl

/-- Pointwise evaluation of `seawifsObs`. -/
@[simp, grind =]
lemma seawifsObs_apply (x : Fin 4 → ℝ) (i : Fin 1) : seawifsObs x i = Real.log (x 0) := rfl

/-- SeaWiFS observation noise variance $\sigma_{\mathrm{obs}}^2 = 0.3^2$ (`CT2arxiv.tex`, L592). -/
def seawifsObsVar : ℝ := (0.3 : ℝ) ^ 2

/-- Definitional unfolding of `seawifsObsVar`. -/
lemma seawifsObsVar_def : seawifsObsVar = (0.3 : ℝ) ^ 2 := rfl

/-- Positivity of `seawifsObsVar`. -/
lemma seawifsObsVar_pos : 0 < seawifsObsVar := by
  rw [seawifsObsVar_def]; positivity

/-- Jacobian matrix $Dh(x) = \begin{pmatrix} P^{-1} & 0 & 0 & 0 \end{pmatrix}$ of `seawifsObs`
at $x \in \mathbb{R}^4$. -/
noncomputable def seawifsJacobian (x : Fin 4 → ℝ) : Matrix (Fin 1) (Fin 4) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then (x 0)⁻¹ else 0

/-- Definitional unfolding of `seawifsJacobian`. -/
lemma seawifsJacobian_def (x : Fin 4 → ℝ) :
    seawifsJacobian x = Matrix.of fun _ j ↦ if j = 0 then (x 0)⁻¹ else 0 := rfl

/-- Entrywise evaluation of `seawifsJacobian`. -/
@[simp, grind =]
lemma seawifsJacobian_apply (x : Fin 4 → ℝ) (i : Fin 1) (j : Fin 4) :
    seawifsJacobian x i j = if j = 0 then (x 0)⁻¹ else 0 := rfl

/-- Action of `seawifsJacobian x` on a tangent vector $v \in \mathbb{R}^4$. -/
theorem seawifsJacobian_mulVec (x v : Fin 4 → ℝ) :
    seawifsJacobian x *ᵥ v = fun _ ↦ (x 0)⁻¹ * v 0 := by
  ext i
  simp [Matrix.mulVec, dotProduct]

/-- **Nonlinearity of the SeaWiFS observation equation** (`CT2arxiv.tex`, L592):
`seawifsObs` fails positive homogeneity at the initial state `pzndInit`. -/
theorem seawifsObs_not_linear_at_pzndInit :
    seawifsObs (2 • pzndInit) ≠ 2 • seawifsObs pzndInit := by
  intro heq
  have h0 : (0 : ℝ) < pzndInit 0 := by norm_num [pzndInit_zero]
  have h1 : pzndInit 0 < 1 := by norm_num [pzndInit_zero]
  have hneg : Real.log (pzndInit 0) < 0 := Real.log_neg h0 h1
  have hlt : Real.log (pzndInit 0) < Real.log (2 * pzndInit 0) :=
    Real.log_lt_log h0 (by linarith)
  have hcoord := congrFun heq 0
  rw [seawifsObs_apply, Pi.smul_apply, Pi.smul_apply, seawifsObs_apply] at hcoord
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hcoord
  linarith

/-- **Fréchet derivative of `seawifsObs`**: for $x_0 > 0$, `seawifsObs` is Fréchet differentiable
at $x$ with derivative given by `seawifsJacobian x`. -/
theorem hasFDerivAt_seawifsObs {x : Fin 4 → ℝ} (hx : 0 < x 0) :
    HasFDerivAt seawifsObs (LinearMap.toContinuousLinearMap (seawifsJacobian x).mulVecLin) x := by
  rw [hasFDerivAt_pi']
  intro i
  have hclm :
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) i).comp
          (LinearMap.toContinuousLinearMap (seawifsJacobian x).mulVecLin) =
        (x 0)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0 := by
    ext v
    simp [seawifsJacobian_mulVec]
  rw [hclm]
  convert (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 ↦ ℝ) 0 x).log hx.ne'
  rfl

/-- Fréchet differentiability of `seawifsObs` at every state produced by `pzndFlooredEulerStep`. -/
theorem hasFDerivAt_seawifsObs_of_flooredStep (dt γ : ℝ) (ξ x : Fin 4 → ℝ) :
    HasFDerivAt seawifsObs
      (LinearMap.toContinuousLinearMap
        (seawifsJacobian (pzndFlooredEulerStep dt γ ξ x)).mulVecLin)
      (pzndFlooredEulerStep dt γ ξ x) :=
  hasFDerivAt_seawifsObs (pzndFlooredEulerStep_pos dt γ ξ x 0)

end SeaWiFSObs

/-! ### 5. Exact multinomial resampling distinct-particle diversity and Table 1 bounds -/

section ResamplingDiversity

/-- Number of distinct ancestor particle indices drawn by $M$ i.i.d. inverse-CDF resampling
draws `θ : Fin M → ℝ` from probability weights `w : Fin M → ℝ`. -/
noncomputable def distinctResampledCount {M : ℕ} [NeZero M]
    (w : Fin M → ℝ) (θ : Fin M → ℝ) : ℕ :=
  (Finset.image (fun k ↦ resamplingIndex w (θ k)) Finset.univ).card

/-- Definitional unfolding of `distinctResampledCount`. -/
lemma distinctResampledCount_def {M : ℕ} [NeZero M] (w : Fin M → ℝ) :
    distinctResampledCount w =
      fun θ ↦ (Finset.image (fun k ↦ resamplingIndex w (θ k)) Finset.univ).card := rfl

/-- Pointwise evaluation of `distinctResampledCount`. -/
@[simp, grind =]
lemma distinctResampledCount_apply {M : ℕ} [NeZero M] (w : Fin M → ℝ) (θ : Fin M → ℝ) :
    distinctResampledCount w θ =
      (Finset.image (fun k ↦ resamplingIndex w (θ k)) Finset.univ).card := rfl

/-- **Exact multinomial resampling distinct-particle expectation** (`CT2arxiv.tex`, L608–610,
Table 1): for any `IsProbDist w` on `Fin M` ($M \ge 1$), the expected number of distinct particles
surviving $M$ independent uniform inverse-CDF resampling draws equals $\sum_i (1 - (1 - w_i)^M)$. -/
theorem integral_distinctResampledCount_eq {M : ℕ} [NeZero M] {w : Fin M → ℝ}
    (hw : IsProbDist w) :
    ∫ θ : Fin M → ℝ, (distinctResampledCount w θ : ℝ)
        ∂(Measure.pi fun _ : Fin M ↦ TauCeti.Probability.uniformMeasure 0 1) =
      ∑ i : Fin M, (1 - (1 - w i) ^ M) := by
  let μ : Measure (Fin M → ℝ) :=
    Measure.pi fun _ : Fin M ↦ TauCeti.Probability.uniformMeasure 0 1
  let S : Fin M → Set (Fin M → ℝ) := fun i ↦ {θ | ∃ k : Fin M, resamplingIndex w (θ k) = i}
  let B : Fin M → Set ℝ := fun i ↦ {u | resamplingIndex w u ≠ i}
  have hA_meas : ∀ i : Fin M, MeasurableSet {u : ℝ | resamplingIndex w u = i} :=
    fun i ↦ (measurable_resamplingIndex w) (measurableSet_singleton i)
  have hB_meas : ∀ i : Fin M, MeasurableSet (B i) := fun i ↦ (hA_meas i).compl
  have hSc_eq : ∀ i : Fin M, (S i)ᶜ = Set.univ.pi (fun _ : Fin M ↦ B i) := by
    intro i; ext θ
    simp only [S, B, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
      forall_const, not_exists]
  have hS_meas : ∀ i : Fin M, MeasurableSet (S i) := fun i ↦ by
    rw [← compl_compl (S i), hSc_eq i]
    exact (MeasurableSet.univ_pi fun _ ↦ hB_meas i).compl
  have hcard : ∀ θ : Fin M → ℝ,
      (distinctResampledCount w θ : ℝ) = ∑ i : Fin M, (S i).indicator (fun _ ↦ (1 : ℝ)) θ := by
    intro θ
    have hsub : Finset.image (fun k : Fin M ↦ resamplingIndex w (θ k)) Finset.univ =
        Finset.univ.filter fun i : Fin M ↦ θ ∈ S i := by
      ext i; simp [S]
    rw [distinctResampledCount_apply, hsub, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : θ ∈ S i <;> simp [hi]
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin M)),
      Integrable ((S i).indicator (fun _ ↦ (1 : ℝ))) μ := fun i _ ↦
    (integrable_indicator_iff (hS_meas i)).mpr integrableOn_const
  simp_rw [hcard]
  rw [integral_finsetSum Finset.univ hint]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_indicator (hS_meas i), setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  have hB_val : TauCeti.Probability.uniformMeasure 0 1 (B i) = ENNReal.ofReal (1 - w i) := by
    have hBc : B i = {u : ℝ | resamplingIndex w u = i}ᶜ := by ext u; simp [B]
    rw [hBc, measure_compl (hA_meas i) (measure_ne_top _ _), measure_univ,
      uniformMeasure_resamplingIndex_eq hw i, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 (hw.nonneg i)]
  have hSc_val : μ (S i)ᶜ = ENNReal.ofReal ((1 - w i) ^ M) := by
    rw [hSc_eq i, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hB_val,
      ← ENNReal.ofReal_pow (sub_nonneg.mpr (hw.le_one i)) M]
  have hS_val : μ (S i) = ENNReal.ofReal (1 - (1 - w i) ^ M) := by
    rw [← compl_compl (S i), measure_compl (hS_meas i).compl (measure_ne_top _ _), measure_univ,
      hSc_val, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 (pow_nonneg (sub_nonneg.mpr (hw.le_one i)) M)]
  rw [hS_val, ENNReal.toReal_ofReal]
  exact sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr (hw.le_one i)) (sub_le_self 1 (hw.nonneg i)))

/-- Concavity of $t \mapsto 1 - (1 - t)^M$ on $[0, 1]$ for every $M \in \mathbb{N}$. -/
theorem concaveOn_one_sub_one_sub_pow (M : ℕ) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun t : ℝ ↦ 1 - (1 - t) ^ M) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hconv := (convexOn_pow (𝕜 := ℝ) M).2 (show (0 : ℝ) ≤ 1 - x by linarith [hx.2])
    (show (0 : ℝ) ≤ 1 - y by linarith [hy.2]) ha hb hab
  have hlin : a • (1 - x) + b • (1 - y) = 1 - (a • x + b • y) := by
    simp only [smul_eq_mul]; linear_combination hab
  rw [hlin] at hconv
  simp only [smul_eq_mul] at hconv ⊢
  linarith

/-- **Uniform-weight optimality (Jensen's inequality)**: among all probability distributions `w` on
`Fin M` ($M \ge 1$), the expected distinct-particle count is maximized at the uniform weights
$w_i = 1/M$. -/
theorem distinctResampledCount_le_uniform {M : ℕ} [NeZero M] {w : Fin M → ℝ}
    (hw : IsProbDist w) :
    ∑ i : Fin M, (1 - (1 - w i) ^ M) ≤ (M : ℝ) * (1 - (1 - (M : ℝ)⁻¹) ^ M) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hj := (concaveOn_one_sub_one_sub_pow M).le_map_sum
    (t := (Finset.univ : Finset (Fin M))) (w := fun _ ↦ (M : ℝ)⁻¹)
    (fun _ _ ↦ inv_nonneg.mpr hMpos.le)
    (by simp [hMpos.ne'])
    (fun i _ ↦ hw.mem_Icc i)
  have havg : ∑ i : Fin M, (M : ℝ)⁻¹ • w i = (M : ℝ)⁻¹ := by
    simp only [smul_eq_mul, ← Finset.mul_sum, hw.sum_eq_one, mul_one]
  rw [havg] at hj
  have hj_mul : (M : ℝ) * ∑ i : Fin M, (M : ℝ)⁻¹ * (1 - (1 - w i) ^ M) ≤
      (M : ℝ) * (1 - (1 - (M : ℝ)⁻¹) ^ M) :=
    mul_le_mul_of_nonneg_left (by simpa only [smul_eq_mul] using hj) hMpos.le
  rwa [Finset.mul_sum, show (∑ i : Fin M, (M : ℝ) * ((M : ℝ)⁻¹ * (1 - (1 - w i) ^ M))) =
      ∑ i : Fin M, (1 - (1 - w i) ^ M) by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, mul_inv_cancel₀ hMpos.ne', one_mul]] at hj_mul

/-- Exact expected number of distinct particles under uniform weights $w_i = 1/M$. -/
theorem integral_distinctResampledCount_uniform (M : ℕ) [NeZero M] :
    ∫ θ : Fin M → ℝ, (distinctResampledCount (fun _ : Fin M ↦ (M : ℝ)⁻¹) θ : ℝ)
        ∂(Measure.pi fun _ : Fin M ↦ TauCeti.Probability.uniformMeasure 0 1) =
      (M : ℝ) * (1 - (1 - (M : ℝ)⁻¹) ^ M) := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hw : IsProbDist (fun _ : Fin M ↦ (M : ℝ)⁻¹) :=
    isProbDist_iff.mpr ⟨fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg M), by simp [hMne]⟩
  rw [integral_distinctResampledCount_eq hw, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- Integral form of uniform-weight optimality for distinct resampled particles. -/
theorem integral_distinctResampledCount_le_uniform {M : ℕ} [NeZero M] {w : Fin M → ℝ}
    (hw : IsProbDist w) :
    ∫ θ : Fin M → ℝ, (distinctResampledCount w θ : ℝ)
        ∂(Measure.pi fun _ : Fin M ↦ TauCeti.Probability.uniformMeasure 0 1) ≤
      ∫ θ : Fin M → ℝ, (distinctResampledCount (fun _ : Fin M ↦ (M : ℝ)⁻¹) θ : ℝ)
        ∂(Measure.pi fun _ : Fin M ↦ TauCeti.Probability.uniformMeasure 0 1) := by
  rw [integral_distinctResampledCount_eq hw, integral_distinctResampledCount_uniform]
  exact distinctResampledCount_le_uniform hw

/-- **Strict diversity loss even under uniform weights** (`CT2arxiv.tex`, L609–610): for $M \ge 2$,
the expected distinct count under uniform weights is strictly less than $M$. -/
theorem uniform_resampling_diversity_loss_lt {M : ℕ} (hM : 2 ≤ M) :
    (M : ℝ) * (1 - (1 - (M : ℝ)⁻¹) ^ M) < M := by
  have hM1 : (1 : ℝ) < M := by exact_mod_cast (by omega : 1 < M)
  have hMpos : (0 : ℝ) < M := by linarith
  have hbase : 0 < 1 - (M : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hM1)
  have hpow : 0 < (1 - (M : ℝ)⁻¹) ^ M := pow_pos hbase M
  nlinarith

private lemma pow_five_ninetyNine_bounds :
    (0.9508 : ℝ) < (99 / 100 : ℝ) ^ 5 ∧ (99 / 100 : ℝ) ^ 5 < 0.951 := by
  have h2 : (99 / 100 : ℝ) ^ 2 = 0.9801 := by norm_num
  have h4 : (99 / 100 : ℝ) ^ 4 = (99 / 100 : ℝ) ^ 2 * (99 / 100 : ℝ) ^ 2 := by ring
  have h5 : (99 / 100 : ℝ) ^ 5 = (99 / 100 : ℝ) ^ 4 * (99 / 100 : ℝ) := by ring
  rw [h5, h4, h2]; norm_num

private lemma pow_twentyFive_ninetyNine_bounds :
    (0.776 : ℝ) < (99 / 100 : ℝ) ^ 25 ∧ (99 / 100 : ℝ) ^ 25 < 0.7782 := by
  obtain ⟨h5lo, h5hi⟩ := pow_five_ninetyNine_bounds
  have h5nonneg : (0 : ℝ) ≤ (99 / 100 : ℝ) ^ 5 := by positivity
  have h10 : (99 / 100 : ℝ) ^ 10 = (99 / 100 : ℝ) ^ 5 * (99 / 100 : ℝ) ^ 5 := by ring
  have h20 : (99 / 100 : ℝ) ^ 20 = (99 / 100 : ℝ) ^ 10 * (99 / 100 : ℝ) ^ 10 := by ring
  have h25 : (99 / 100 : ℝ) ^ 25 = (99 / 100 : ℝ) ^ 20 * (99 / 100 : ℝ) ^ 5 := by ring
  have h10lo : (0.904 : ℝ) < (99 / 100 : ℝ) ^ 10 := by rw [h10]; nlinarith
  have h10hi : (99 / 100 : ℝ) ^ 10 < 0.9045 := by rw [h10]; nlinarith
  have h20lo : (0.817 : ℝ) < (99 / 100 : ℝ) ^ 20 := by rw [h20]; nlinarith
  have h20hi : (99 / 100 : ℝ) ^ 20 < 0.8182 := by rw [h20]; nlinarith
  rw [h25]; constructor <;> nlinarith

/-- **Table 1 rational bounds ($M = 100$)**: under uniform weights with $100$ particles, the exact
expected distinct particle count lies in $(63, 64)$, matching Table 1's reported `63`. -/
theorem table1_uniform_hundred_bounds :
    63 < (100 : ℝ) * (1 - (99 / 100 : ℝ) ^ 100) ∧
      (100 : ℝ) * (1 - (99 / 100 : ℝ) ^ 100) < 64 := by
  obtain ⟨h25lo, h25hi⟩ := pow_twentyFive_ninetyNine_bounds
  have h25nonneg : (0 : ℝ) ≤ (99 / 100 : ℝ) ^ 25 := by positivity
  have h50 : (99 / 100 : ℝ) ^ 50 = (99 / 100 : ℝ) ^ 25 * (99 / 100 : ℝ) ^ 25 := by ring
  have h100 : (99 / 100 : ℝ) ^ 100 = (99 / 100 : ℝ) ^ 50 * (99 / 100 : ℝ) ^ 50 := by ring
  have h50lo : (0.602 : ℝ) < (99 / 100 : ℝ) ^ 50 := by rw [h50]; nlinarith
  have h50hi : (99 / 100 : ℝ) ^ 50 < 0.606 := by rw [h50]; nlinarith
  have h100lo : (0.36 : ℝ) < (99 / 100 : ℝ) ^ 100 := by rw [h100]; nlinarith
  have h100hi : (99 / 100 : ℝ) ^ 100 < 0.37 := by rw [h100]; nlinarith
  constructor <;> linarith

/-- **Table 1 rational bounds ($M = 10$)**: under uniform weights with $10$ particles, the exact
expected distinct particle count lies in $(6, 7)$, consistent with Table 1's `6.3`. -/
theorem table1_uniform_ten_bounds :
    6 < (10 : ℝ) * (1 - (9 / 10 : ℝ) ^ 10) ∧
      (10 : ℝ) * (1 - (9 / 10 : ℝ) ^ 10) < 7 := by
  have h5 : (9 / 10 : ℝ) ^ 5 = 0.59049 := by norm_num
  have h10 : (9 / 10 : ℝ) ^ 10 = (9 / 10 : ℝ) ^ 5 * (9 / 10 : ℝ) ^ 5 := by ring
  have h10val : (9 / 10 : ℝ) ^ 10 = 0.3486784401 := by rw [h10, h5]; norm_num
  rw [h10val]; constructor <;> norm_num

end ResamplingDiversity

end Papers.arxiv_0910_3241
