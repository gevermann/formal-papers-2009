module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Motamed, Olof Runborg, "Taylor
   Expansion and Discretization Errors in Gaussian Beam Superposition", arXiv:0908.3416v2,
   https://arxiv.org/abs/0908.3416. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_0908_3416.ConstCoeff
public import Papers.arxiv_0908_3416.Prelims
public import Papers.arxiv_0908_3416.Setup
public import Papers.arxiv_0908_3416.TaylorBounds
public import Papers.arxiv_0908_3416.TaylorDefs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Constant-Coefficient Relative Errors, Optimal Width, and Source Discrepancies

Formalization of the second part of Section 5 (`\label{const_coeff}`) of Motamed and Runborg
(2010): leading relative Taylor error $|E_{\rm rel}|$ for straight-line and curved sources,
small- and large-$Q_0$ limits (showing $|E_{\rm rel}| \to 0$ as $Q_0 \to 0^+$ and
$Q_0 \to +\infty$), minimum local beam width at $Q_0 = y^*$ and the resulting
$O(\omega^{-1}{y^*}^{-1/2})$ and $O(\omega^{-1}{y^*}^{-1})$ scaling, the genuine
constant-coefficient straight-line carrier (`constLineAmp`, `constLinePhase`, `id`), and formal
counterexamples to the source discrepancies.

## Main declarations

* `Papers.«arxiv-0908.3416».constRelError`, `Papers.«arxiv-0908.3416».constRelError_line`,
  `Papers.«arxiv-0908.3416».constRelError_line_tendsto_zero_right`,
  `Papers.«arxiv-0908.3416».constRelError_line_tendsto_atTop`: straight-line relative error.
* `Papers.«arxiv-0908.3416».constRelError_circle_small_Q0`,
  `Papers.«arxiv-0908.3416».constRelError_circle_large_Q0`,
  `Papers.«arxiv-0908.3416».constRelError_circle_tendsto_zero_right`: curved-source relative error.
* `Papers.«arxiv-0908.3416».constCoeffBeamWidth_min_at_yStar`,
  `Papers.«arxiv-0908.3416».constRelError_line_at_yStar`,
  `Papers.«arxiv-0908.3416».constRelError_circle_at_yStar_tendsto`: minimum width at $Q_0 = y^*$.
* `Papers.«arxiv-0908.3416».constLineAmp`, `Papers.«arxiv-0908.3416».constLinePhase`,
  `Papers.«arxiv-0908.3416».constLine_intendedDomain_witness`,
  `Papers.«arxiv-0908.3416».constLine_cStar`: genuine constant-coefficient model matching
  `constCoeffCStar`.
* `Papers.«arxiv-0908.3416».erratum_cBar_omega_dependent`,
  `Papers.«arxiv-0908.3416».erratum_E_even_1_phase_sign`,
  `Papers.«arxiv-0908.3416».erratum_E_even_2_phase_sign`,
  `Papers.«arxiv-0908.3416».erratum_E_rel_c_missing_modulus`: formal errata disproofs.

## Source correspondence

* `gb_arXiv2.tex` (`arXiv:0908.3416v2`, §5): relative error formulas
  and optimal $Q_0 = y^*$ discussion (lines 1459–1511).

## Formalization notes

* Eq. (37) (lines 1079–1080): `erratum_cBar_omega_dependent`.
* Eq. (58) (line 1448): `erratum_E_even_1_phase_sign`.
* Eq. (59) (lines 1454–1456): `erratum_E_even_2_phase_sign`.
* §5 $|E_{\rm rel}^{\rm c}|$ (lines 1473–1479): `erratum_E_rel_c_missing_modulus`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_0908_3416

open Filter MeasureTheory Set Real Complex
open scoped Real Topology

private lemma sqrt2_ne_m : (Real.sqrt 2 : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'

private lemma ofReal_cpow_nat_add_half_m {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (x : ℂ) ^ (((n : ℕ) : ℂ) + 1 / 2) = (x : ℂ) ^ n * (Real.sqrt x : ℂ) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · have hne : ((n : ℂ) + 1 / 2 : ℂ) ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith
    rw [Complex.ofReal_zero, Complex.zero_cpow hne, Real.sqrt_zero, Complex.ofReal_zero, mul_zero]
  · rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx_pos.ne'), Complex.cpow_natCast,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hx,
      Real.sqrt_eq_rpow]

/-! ### 1. Constant-Coefficient Relative Errors and Optimal Beam Width -/

section RelativeErrorsAndOptimalQ0

/-- Leading relative Taylor error
$|E_{\rm rel}| = \omega^{1/2} \eta(0)^3 |C^*(0)| |1 - y^* y_0''(0)|^{1/2}$
from Section 5 of Motamed and Runborg (2010). -/
def constRelError (Q₀ yStar y0pp ω : ℝ) : ℝ :=
  Real.sqrt ω * constCoeffBeamWidth Q₀ yStar ω ^ 3 *
    ‖constCoeffCStar Q₀ yStar y0pp ω‖ * Real.sqrt |1 - yStar * y0pp|

/-- Definitional unfolding of `constRelError`. -/
theorem constRelError_def (Q₀ yStar y0pp ω : ℝ) :
    constRelError Q₀ yStar y0pp ω =
      Real.sqrt ω * constCoeffBeamWidth Q₀ yStar ω ^ 3 *
        ‖constCoeffCStar Q₀ yStar y0pp ω‖ * Real.sqrt |1 - yStar * y0pp| := rfl

private lemma norm_constCoeffCStar (Q₀ yStar y0pp ω : ℝ) :
    ‖constCoeffCStar Q₀ yStar y0pp ω‖ =
      ‖constCoeffE12 Q₀ yStar y0pp + constCoeffE22 Q₀ yStar y0pp‖ := by
  rw [constCoeffCStar_def, norm_mul, Complex.norm_exp]
  have hre : (Complex.I * (ω : ℂ) * (yStar : ℂ)).re = 0 := by
    rw [mul_assoc, ← Complex.ofReal_mul]; simp
  rw [hre, Real.exp_zero, one_mul]

/-- The leading relative error depends only on the magnitude `‖e₁₂(0) + e₂₂(0)‖`. -/
theorem constRelError_eq_leading (Q₀ yStar y0pp ω : ℝ) :
    constRelError Q₀ yStar y0pp ω =
      Real.sqrt ω * constCoeffBeamWidth Q₀ yStar ω ^ 3 *
        ‖constCoeffE12 Q₀ yStar y0pp + constCoeffE22 Q₀ yStar y0pp‖ *
        Real.sqrt |1 - yStar * y0pp| := by
  rw [constRelError_def, norm_constCoeffCStar]

private lemma sqrt_mul_beamWidth_cube {Q₀ : ℝ} (hQ₀ : 0 < Q₀) (yStar : ℝ) {ω : ℝ} (hω : 0 < ω) :
    Real.sqrt ω * constCoeffBeamWidth Q₀ yStar ω ^ 3 =
      ω⁻¹ * ((Q₀ ^ 2 + yStar ^ 2) * Real.sqrt (Q₀ ^ 2 + yStar ^ 2)) / (Q₀ * Real.sqrt Q₀) := by
  rw [constCoeffBeamWidth_def]
  have hr_pos : 0 < Q₀ ^ 2 + yStar ^ 2 := by positivity
  have hu_pos : 0 < (Q₀ ^ 2 + yStar ^ 2) / (ω * Q₀) := div_pos hr_pos (mul_pos hω hQ₀)
  have h3 : ∀ {x : ℝ}, 0 ≤ x → Real.sqrt x ^ 3 = x * Real.sqrt x := fun hx ↦ by
    rw [pow_succ, Real.sq_sqrt hx, mul_comm]
  rw [h3 hu_pos.le, Real.sqrt_div hr_pos.le, Real.sqrt_mul hω.le]
  have hsω : Real.sqrt ω ≠ 0 := (Real.sqrt_pos.mpr hω).ne'
  have hsQ : Real.sqrt Q₀ ≠ 0 := (Real.sqrt_pos.mpr hQ₀).ne'
  field_simp [hω.ne', hQ₀.ne', hsω, hsQ]

/-- Closed-form straight-line ($y_0''(0) = 0$) relative error
`|E_rel^l| = ω⁻¹ ‖n₀ y* √Q₀ / (Q₀ + i y*)²‖`. -/
theorem constRelError_line {Q₀ : ℝ} (hQ₀ : 0 < Q₀) (yStar : ℝ) {ω : ℝ} (hω : 0 < ω) :
    constRelError Q₀ yStar 0 ω =
      ω⁻¹ * ‖constN0 * (yStar : ℂ) * (Real.sqrt Q₀ : ℂ) /
        ((Q₀ : ℂ) + Complex.I * (yStar : ℂ)) ^ 2‖ := by
  rw [constRelError_def, norm_constCoeffCStar, constCoeff_line_e12_add_e22 hQ₀ yStar]
  simp only [mul_zero, sub_zero, abs_one, Real.sqrt_one, mul_one]
  rw [sqrt_mul_beamWidth_cube hQ₀ yStar hω]
  set r : ℝ := Q₀ ^ 2 + yStar ^ 2
  have hr_pos : 0 < r := by positivity
  have hr_norm : ‖((r : ℝ) : ℂ) ^ (3 / 2 : ℂ)‖ = r * Real.sqrt r := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hr_pos]
    simp only [Complex.div_ofNat_re, Complex.re_ofNat]
    rw [show (3 / 2 : ℝ) = (1 : ℝ) + 1 / 2 by norm_num, Real.rpow_add hr_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  rw [norm_div, norm_mul, norm_mul, norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow,
    Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos hQ₀, abs_of_nonneg (Real.sqrt_nonneg Q₀), hr_norm]
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hsr_ne : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
  have hsQ_ne : Real.sqrt Q₀ ≠ 0 := (Real.sqrt_pos.mpr hQ₀).ne'
  have hz_ne : ‖(Q₀ : ℂ) + Complex.I * (yStar : ℂ)‖ ^ 2 ≠ 0 := by
    have hre : ((Q₀ : ℂ) + Complex.I * (yStar : ℂ)).re = Q₀ := by simp
    have hnz : (Q₀ : ℂ) + Complex.I * (yStar : ℂ) ≠ 0 :=
      fun h ↦ hQ₀.ne' (hre ▸ congrArg Complex.re h)
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hnz)
  field_simp [hQ₀.ne', hsQ_ne, hr_ne, hsr_ne, hz_ne]
  rw [Real.sq_sqrt hQ₀.le]

/-- In the straight-line case ($y_0''(0) = 0$), `|E_rel^l| → 0` as `Q₀ → 0⁺`. -/
theorem constRelError_line_tendsto_zero_right {yStar ω : ℝ} (hyStar : 0 < yStar) (hω : 0 < ω) :
    Filter.Tendsto (fun Q₀ : ℝ ↦ constRelError Q₀ yStar 0 ω) (𝓝[>] 0) (𝓝 0) := by
  let g : ℝ → ℝ := fun Q₀ ↦
    ω⁻¹ * ‖constN0 * (yStar : ℂ) * (Real.sqrt Q₀ : ℂ) /
      ((Q₀ : ℂ) + Complex.I * (yStar : ℂ)) ^ 2‖
  have hz0 : ((0 : ℝ) : ℂ) + Complex.I * (yStar : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp [hyStar.ne'] at this
  have hcont : ContinuousAt g 0 := by
    refine ContinuousAt.mul continuousAt_const (ContinuousAt.norm ?_)
    refine ContinuousAt.div ?_ (((Complex.continuous_ofReal.continuousAt.add
      continuousAt_const).pow 2)) (pow_ne_zero 2 hz0)
    exact continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
      Real.continuous_sqrt.continuousAt)
  have hg0 : g 0 = 0 := by simp [g]
  have ht : Filter.Tendsto g (𝓝[>] 0) (𝓝 0) := by
    simpa only [hg0] using hcont.continuousWithinAt.tendsto (s := Set.Ioi (0 : ℝ))
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Q₀ hQ₀
  exact (constRelError_line hQ₀ yStar hω).symm

/-- In the straight-line case ($y_0''(0) = 0$), `|E_rel^l| → 0` as `Q₀ → +∞`. -/
theorem constRelError_line_tendsto_atTop (yStar : ℝ) {ω : ℝ} (hω : 0 < ω) :
    Filter.Tendsto (fun Q₀ : ℝ ↦ constRelError Q₀ yStar 0 ω) Filter.atTop (𝓝 0) := by
  let C : ℝ := ω⁻¹ * ‖constN0 * (yStar : ℂ)‖
  have hC_nn : 0 ≤ C := by positivity
  have h0 : Filter.Tendsto (fun _ : ℝ ↦ (0 : ℝ)) Filter.atTop (𝓝 0) := tendsto_const_nhds
  have hup : Filter.Tendsto (fun Q₀ : ℝ ↦ C * Q₀⁻¹) Filter.atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_const_nhds (x := C)).mul tendsto_inv_atTop_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 hup ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with Q₀ hQ₀
    rw [constRelError_line hQ₀ yStar hω]
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with Q₀ hQ₀
    have hQ₀_pos : 0 < Q₀ := lt_of_lt_of_le zero_lt_one hQ₀
    rw [constRelError_line hQ₀_pos yStar hω]
    have hns : ‖(Q₀ : ℂ) + Complex.I * (yStar : ℂ)‖ ^ 2 = Q₀ ^ 2 + yStar ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
    rw [norm_div, norm_mul, norm_pow, hns, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg Q₀)]
    have hsq_le : Real.sqrt Q₀ ≤ Q₀ := by
      calc Real.sqrt Q₀ ≤ Real.sqrt (Q₀ ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = Q₀ := Real.sqrt_sq hQ₀_pos.le
    have hdiv_le : Real.sqrt Q₀ / (Q₀ ^ 2 + yStar ^ 2) ≤ Q₀⁻¹ := by
      calc Real.sqrt Q₀ / (Q₀ ^ 2 + yStar ^ 2)
          ≤ Q₀ / Q₀ ^ 2 := div_le_div₀ hQ₀_pos.le hsq_le (sq_pos_of_pos hQ₀_pos)
              (le_add_of_nonneg_right (sq_nonneg yStar))
        _ = Q₀⁻¹ := by field_simp [hQ₀_pos.ne']
    calc ω⁻¹ * (‖constN0 * (yStar : ℂ)‖ * Real.sqrt Q₀ / (Q₀ ^ 2 + yStar ^ 2))
        = C * (Real.sqrt Q₀ / (Q₀ ^ 2 + yStar ^ 2)) := by simp only [C]; ring
      _ ≤ C * Q₀⁻¹ := by gcongr

private lemma one_add_rpow_three_halves_sub_one_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ (1 + t) ^ (3 / 2 : ℝ) - 1 ∧ (1 + t) ^ (3 / 2 : ℝ) - 1 ≤ 4 * t := by
  have h1 : (1 : ℝ) ≤ (1 + t) ^ (3 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  refine ⟨sub_nonneg.mpr h1, ?_⟩
  have hrp : (1 + t) ^ (3 / 2 : ℝ) = (1 + t) * Real.sqrt (1 + t) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith), Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  rw [hrp, sub_le_iff_le_add]
  have hsq : ((1 + t) * Real.sqrt (1 + t)) ^ 2 ≤ (4 * t + 1) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    nlinarith [sq_nonneg t]
  exact le_of_sq_le_sq hsq (by linarith)

/-- Large-$Q_0$ asymptotic of `|E_rel^c|` (`y0pp = -1`):
`‖constRelError Q₀ yStar (-1) ω - ω⁻¹ * ‖constN4‖ / Q₀‖ ≤ C * ω⁻¹ * Q₀⁻²`. -/
theorem constRelError_circle_large_Q0 {yStar : ℝ} (hyStar : 0 < yStar) {ω : ℝ} (hω : 0 < ω) :
    ∃ R > 0, ∃ C > 0, ∀ Q₀ : ℝ, R ≤ Q₀ →
      |constRelError Q₀ yStar (-1) ω - ω⁻¹ * ‖constN4‖ / Q₀| ≤ C * ω⁻¹ * Q₀ ^ (-(2 : ℝ)) := by
  obtain ⟨R₁, hR₁_pos, C₁, hC₁_pos, hrem⟩ := constCoeff_circle_large_Q0_remainder hyStar
  let R : ℝ := max R₁ (max yStar 1)
  have hu_pos : 0 < 1 + yStar := by linarith
  let L : ℂ := constN4 / (Real.sqrt (1 + yStar) : ℂ)
  let C : ℝ := Real.sqrt (1 + yStar) * C₁ +
    4 * yStar ^ 2 * (‖constN4‖ + Real.sqrt (1 + yStar) * C₁) + 1
  refine ⟨R, lt_of_lt_of_le (by positivity) (le_max_right R₁ (max yStar 1)), C, by positivity,
    fun Q₀ hQ₀ ↦ ?_⟩
  have hQ₀_R₁ : R₁ ≤ Q₀ := (le_max_left R₁ _).trans hQ₀
  have hQ₀_y : yStar ≤ Q₀ := ((le_max_left yStar 1).trans (le_max_right R₁ _)).trans hQ₀
  have hQ₀_1 : 1 ≤ Q₀ := ((le_max_right yStar 1).trans (le_max_right R₁ _)).trans hQ₀
  have hQ₀_pos : 0 < Q₀ := lt_of_lt_of_le zero_lt_one hQ₀_1
  let t : ℝ := (yStar / Q₀) ^ 2
  have ht0 : 0 ≤ t := sq_nonneg _
  have ht1 : t ≤ 1 := by
    have hdiv : yStar / Q₀ ≤ 1 := (div_le_one hQ₀_pos).mpr hQ₀_y
    nlinarith [div_nonneg hyStar.le hQ₀_pos.le]
  have hrt := one_add_rpow_three_halves_sub_one_le ht0 ht1
  let u : ℝ := (1 + t) ^ (3 / 2 : ℝ)
  let E : ℂ := constCoeffE12 Q₀ yStar (-1) + constCoeffE22 Q₀ yStar (-1)
  have hE_rem : ‖E - L * (Q₀ : ℂ) ^ (-(5 / 2 : ℂ))‖ ≤ C₁ * Q₀ ^ (-(7 / 2 : ℝ)) := hrem Q₀ hQ₀_R₁
  have hL_norm : Real.sqrt (1 + yStar) * ‖L * (Q₀ : ℂ) ^ (-(5 / 2 : ℂ))‖ =
      ‖constN4‖ * Q₀ ^ (-(5 / 2 : ℝ)) := by
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hQ₀_pos]
    simp only [Complex.neg_re, Complex.div_ofNat_re, Complex.re_ofNat, L, norm_div,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hu_pos)]
    field_simp [(Real.sqrt_pos.mpr hu_pos).ne']
  have hdiff_norm : |Real.sqrt (1 + yStar) * ‖E‖ - ‖constN4‖ * Q₀ ^ (-(5 / 2 : ℝ))| ≤
      Real.sqrt (1 + yStar) * C₁ * Q₀ ^ (-(7 / 2 : ℝ)) := by
    rw [← hL_norm, ← mul_sub, abs_mul, abs_of_pos (Real.sqrt_pos.mpr hu_pos), mul_assoc]
    exact mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le E _).trans hE_rem)
      (Real.sqrt_nonneg (1 + yStar))
  have hv_le : Real.sqrt (1 + yStar) * ‖E‖ ≤
      (‖constN4‖ + Real.sqrt (1 + yStar) * C₁) * Q₀ ^ (-(5 / 2 : ℝ)) := by
    have h1 := (le_abs_self _).trans hdiff_norm
    have h75 : Q₀ ^ (-(7 / 2 : ℝ)) ≤ Q₀ ^ (-(5 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hQ₀_1 (by norm_num)
    linarith [mul_le_mul_of_nonneg_left h75 (mul_nonneg (Real.sqrt_nonneg (1 + yStar)) hC₁_pos.le)]
  have hrel_eq : constRelError Q₀ yStar (-1) ω =
      ω⁻¹ * Q₀ ^ (3 / 2 : ℝ) * u * (Real.sqrt (1 + yStar) * ‖E‖) := by
    rw [constRelError_def, norm_constCoeffCStar, sqrt_mul_beamWidth_cube hQ₀_pos yStar hω]
    rw [show |1 - yStar * (-1 : ℝ)| = 1 + yStar by rw [abs_of_pos (by linarith)]; ring]
    have hqr : ((Q₀ ^ 2 + yStar ^ 2) * Real.sqrt (Q₀ ^ 2 + yStar ^ 2)) / (Q₀ * Real.sqrt Q₀) =
        Q₀ ^ (3 / 2 : ℝ) * u := by
      have hfactor : Q₀ ^ 2 + yStar ^ 2 = Q₀ ^ 2 * (1 + t) := by
        dsimp only [t]; field_simp [hQ₀_pos.ne']
      rw [hfactor, Real.sqrt_mul (sq_nonneg Q₀), Real.sqrt_sq hQ₀_pos.le]
      have hur : Real.sqrt (1 + t) * (1 + t) = u := by
        dsimp only [u]
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith), Real.rpow_one,
          ← Real.sqrt_eq_rpow, mul_comm]
      have hQ32 : Q₀ ^ 3 / (Q₀ * Real.sqrt Q₀) = Q₀ ^ (3 / 2 : ℝ) := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hQ₀_pos, Real.rpow_one,
          ← Real.sqrt_eq_rpow]
        field_simp [hQ₀_pos.ne', (Real.sqrt_pos.mpr hQ₀_pos).ne']
        rw [Real.sq_sqrt hQ₀_pos.le]
      calc (Q₀ ^ 2 * (1 + t) * (Q₀ * Real.sqrt (1 + t))) / (Q₀ * Real.sqrt Q₀)
          = (Q₀ ^ 3 / (Q₀ * Real.sqrt Q₀)) * (Real.sqrt (1 + t) * (1 + t)) := by ring
        _ = Q₀ ^ (3 / 2 : ℝ) * u := by rw [hQ32, hur]
    calc ω⁻¹ * ((Q₀ ^ 2 + yStar ^ 2) * Real.sqrt (Q₀ ^ 2 + yStar ^ 2)) / (Q₀ * Real.sqrt Q₀) *
          ‖E‖ * Real.sqrt (1 + yStar)
        = ω⁻¹ * (((Q₀ ^ 2 + yStar ^ 2) * Real.sqrt (Q₀ ^ 2 + yStar ^ 2)) / (Q₀ * Real.sqrt Q₀)) *
          (Real.sqrt (1 + yStar) * ‖E‖) := by ring
      _ = ω⁻¹ * Q₀ ^ (3 / 2 : ℝ) * u * (Real.sqrt (1 + yStar) * ‖E‖) := by rw [hqr]; ring
  have hmain_eq : ω⁻¹ * ‖constN4‖ / Q₀ =
      ω⁻¹ * Q₀ ^ (3 / 2 : ℝ) * (‖constN4‖ * Q₀ ^ (-(5 / 2 : ℝ))) := by
    have hpow : Q₀ ^ (3 / 2 : ℝ) * Q₀ ^ (-(5 / 2 : ℝ)) = Q₀⁻¹ := by
      rw [← Real.rpow_add hQ₀_pos, show (3 / 2 : ℝ) + -(5 / 2 : ℝ) = -1 by norm_num,
        Real.rpow_neg_one]
    calc ω⁻¹ * ‖constN4‖ / Q₀ = ω⁻¹ * ‖constN4‖ * Q₀⁻¹ := by rw [div_eq_mul_inv]
      _ = ω⁻¹ * ‖constN4‖ * (Q₀ ^ (3 / 2 : ℝ) * Q₀ ^ (-(5 / 2 : ℝ))) := by rw [hpow]
      _ = _ := by ring
  rw [hrel_eq, hmain_eq]
  have hsplit : ω⁻¹ * Q₀ ^ (3 / 2 : ℝ) * u * (Real.sqrt (1 + yStar) * ‖E‖) -
      ω⁻¹ * Q₀ ^ (3 / 2 : ℝ) * (‖constN4‖ * Q₀ ^ (-(5 / 2 : ℝ))) =
      ω⁻¹ * Q₀ ^ (3 / 2 : ℝ) *
        ((u - 1) * (Real.sqrt (1 + yStar) * ‖E‖) +
          (Real.sqrt (1 + yStar) * ‖E‖ - ‖constN4‖ * Q₀ ^ (-(5 / 2 : ℝ)))) := by ring
  rw [hsplit, abs_mul, abs_of_pos (mul_pos (inv_pos.mpr hω) (Real.rpow_pos_of_pos hQ₀_pos _))]
  have hu_term : |(u - 1) * (Real.sqrt (1 + yStar) * ‖E‖)| ≤
      4 * yStar ^ 2 * (‖constN4‖ + Real.sqrt (1 + yStar) * C₁) * Q₀ ^ (-(7 / 2 : ℝ)) := by
    rw [abs_of_nonneg (mul_nonneg hrt.1 (by positivity))]
    have h72 : Q₀ ^ (-(2 : ℝ)) * Q₀ ^ (-(5 / 2 : ℝ)) = Q₀ ^ (-(9 / 2 : ℝ)) := by
      rw [← Real.rpow_add hQ₀_pos]; norm_num
    have h97 : Q₀ ^ (-(9 / 2 : ℝ)) ≤ Q₀ ^ (-(7 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hQ₀_1 (by norm_num)
    have ht_eq : t = yStar ^ 2 * Q₀ ^ (-(2 : ℝ)) := by
      dsimp only [t]
      rw [div_pow, Real.rpow_neg hQ₀_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, div_eq_mul_inv]
    calc (u - 1) * (Real.sqrt (1 + yStar) * ‖E‖)
        ≤ (4 * t) * ((‖constN4‖ + Real.sqrt (1 + yStar) * C₁) * Q₀ ^ (-(5 / 2 : ℝ))) :=
          mul_le_mul hrt.2 hv_le (by positivity) (by positivity)
      _ = 4 * yStar ^ 2 * (‖constN4‖ + Real.sqrt (1 + yStar) * C₁) *
            (Q₀ ^ (-(2 : ℝ)) * Q₀ ^ (-(5 / 2 : ℝ))) := by rw [ht_eq]; ring
      _ = 4 * yStar ^ 2 * (‖constN4‖ + Real.sqrt (1 + yStar) * C₁) * Q₀ ^ (-(9 / 2 : ℝ)) := by
          rw [h72]
      _ ≤ 4 * yStar ^ 2 * (‖constN4‖ + Real.sqrt (1 + yStar) * C₁) * Q₀ ^ (-(7 / 2 : ℝ)) := by
          gcongr
  have hQ_neg2 : Q₀ ^ (3 / 2 : ℝ) * Q₀ ^ (-(7 / 2 : ℝ)) = Q₀ ^ (-(2 : ℝ)) := by
    rw [← Real.rpow_add hQ₀_pos]; norm_num
  calc ω⁻¹ * Q₀ ^ (3 / 2 : ℝ) *
        |(u - 1) * (Real.sqrt (1 + yStar) * ‖E‖) +
          (Real.sqrt (1 + yStar) * ‖E‖ - ‖constN4‖ * Q₀ ^ (-(5 / 2 : ℝ)))|
      ≤ ω⁻¹ * Q₀ ^ (3 / 2 : ℝ) *
          (|(u - 1) * (Real.sqrt (1 + yStar) * ‖E‖)| +
            |Real.sqrt (1 + yStar) * ‖E‖ - ‖constN4‖ * Q₀ ^ (-(5 / 2 : ℝ))|) := by
        gcongr; exact abs_add_le _ _
    _ ≤ ω⁻¹ * Q₀ ^ (3 / 2 : ℝ) *
          (4 * yStar ^ 2 * (‖constN4‖ + Real.sqrt (1 + yStar) * C₁) * Q₀ ^ (-(7 / 2 : ℝ)) +
            Real.sqrt (1 + yStar) * C₁ * Q₀ ^ (-(7 / 2 : ℝ))) := by gcongr
    _ = (Real.sqrt (1 + yStar) * C₁ + 4 * yStar ^ 2 * (‖constN4‖ + Real.sqrt (1 + yStar) * C₁)) *
          ω⁻¹ * (Q₀ ^ (3 / 2 : ℝ) * Q₀ ^ (-(7 / 2 : ℝ))) := by ring
    _ = (Real.sqrt (1 + yStar) * C₁ + 4 * yStar ^ 2 * (‖constN4‖ + Real.sqrt (1 + yStar) * C₁)) *
          ω⁻¹ * Q₀ ^ (-(2 : ℝ)) := by rw [hQ_neg2]
    _ ≤ C * ω⁻¹ * Q₀ ^ (-(2 : ℝ)) := by
        have hCle : Real.sqrt (1 + yStar) * C₁ +
            4 * yStar ^ 2 * (‖constN4‖ + Real.sqrt (1 + yStar) * C₁) ≤ C := by
          dsimp only [C]; linarith
        gcongr

/-- In the curved case ($y_0''(0) = -1$), `|E_rel^c| / √Q₀` tends to
`ω⁻¹ * ‖n₁ + n₂ y* + n₃ {y*}²‖ / y*` and `|E_rel^c| → 0` as `Q₀ → 0⁺`. -/
theorem constRelError_circle_tendsto_zero_right {yStar ω : ℝ} (hyStar : 0 < yStar) (hω : 0 < ω) :
    Filter.Tendsto (fun Q₀ : ℝ ↦ constRelError Q₀ yStar (-1) ω / Real.sqrt Q₀) (𝓝[>] 0)
        (𝓝 (ω⁻¹ * ‖constN1 + constN2 * (yStar : ℂ) + constN3 * (yStar : ℂ) ^ 2‖ / yStar)) ∧
      Filter.Tendsto (fun Q₀ : ℝ ↦ constRelError Q₀ yStar (-1) ω) (𝓝[>] 0) (𝓝 0) := by
  have hu_pos : 0 < 1 + yStar := by linarith
  have hsu_pos : 0 < Real.sqrt (1 + yStar) := Real.sqrt_pos.mpr hu_pos
  have hE_lim := (constCoeff_circle_tendsto_zero hyStar).norm
  let f1 : ℝ → ℝ := fun Q₀ ↦
    ω⁻¹ * ((Q₀ ^ 2 + yStar ^ 2) * Real.sqrt (Q₀ ^ 2 + yStar ^ 2)) * Real.sqrt (1 + yStar)
  have hf1_cont : ContinuousAt f1 0 := by
    refine ((continuousAt_const.mul (((continuousAt_id.pow 2).add continuousAt_const).mul
      (Real.continuous_sqrt.continuousAt.comp
        ((continuousAt_id.pow 2).add continuousAt_const)))).mul continuousAt_const)
  have hf1_0 : f1 0 = ω⁻¹ * yStar ^ 3 * Real.sqrt (1 + yStar) := by
    dsimp only [f1]
    rw [zero_pow (by norm_num : 2 ≠ 0), zero_add, Real.sqrt_sq hyStar.le]; ring
  have hf1_lim : Filter.Tendsto f1 (𝓝[>] 0) (𝓝 (ω⁻¹ * yStar ^ 3 * Real.sqrt (1 + yStar))) := by
    simpa only [hf1_0] using hf1_cont.continuousWithinAt.tendsto (s := Set.Ioi (0 : ℝ))
  have hprod := hf1_lim.mul hE_lim
  have hlim_eq : ω⁻¹ * yStar ^ 3 * Real.sqrt (1 + yStar) *
      ‖(constN1 + constN2 * (yStar : ℂ) + constN3 * (yStar : ℂ) ^ 2) /
        ((yStar : ℂ) ^ 4 * (Real.sqrt (1 + yStar) : ℂ))‖ =
      ω⁻¹ * ‖constN1 + constN2 * (yStar : ℂ) + constN3 * (yStar : ℂ) ^ 2‖ / yStar := by
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hyStar, abs_of_pos hsu_pos]
    field_simp [hyStar.ne', hsu_pos.ne']
  rw [hlim_eq] at hprod
  have hdiv_lim : Filter.Tendsto (fun Q₀ : ℝ ↦ constRelError Q₀ yStar (-1) ω / Real.sqrt Q₀)
      (𝓝[>] 0)
      (𝓝 (ω⁻¹ * ‖constN1 + constN2 * (yStar : ℂ) + constN3 * (yStar : ℂ) ^ 2‖ / yStar)) := by
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with Q₀ hQ₀
    have hsQ : Real.sqrt Q₀ ≠ 0 := (Real.sqrt_pos.mpr hQ₀).ne'
    have hQ_sq : (Real.sqrt Q₀) ^ 2 = Q₀ := Real.sq_sqrt hQ₀.le
    rw [constRelError_def, norm_constCoeffCStar, sqrt_mul_beamWidth_cube hQ₀ yStar hω,
      show |1 - yStar * (-1 : ℝ)| = 1 + yStar by rw [abs_of_pos (by linarith)]; ring,
      norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hQ₀]
    dsimp only [f1]
    field_simp [hQ₀.ne', hsQ]
    rw [hQ_sq]; ring
  refine ⟨hdiv_lim, ?_⟩
  have hzero := hdiv_lim.mul
    (Real.continuous_sqrt.continuousWithinAt.tendsto (x := (0 : ℝ)) (s := Set.Ioi (0 : ℝ)))
  rw [Real.sqrt_zero, mul_zero] at hzero
  refine hzero.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Q₀ hQ₀
  exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr hQ₀).ne'

/-- Small-$Q_0$ asymptotic of `|E_rel^c|` (`y0pp = -1`):
`|constRelError Q₀ yStar (-1) ω - ω⁻¹ * (‖n₁ + n₂ y* + n₃ {y*}²‖ / y*) * √Q₀| ≤
C * ω⁻¹ * Q₀^(3/2)`. -/
theorem constRelError_circle_small_Q0 {yStar : ℝ} (hyStar : 0 < yStar) {ω : ℝ} (hω : 0 < ω) :
    ∃ R > 0, ∃ C > 0, ∀ Q₀ : ℝ, 0 < Q₀ → Q₀ ≤ R →
      |constRelError Q₀ yStar (-1) ω -
          ω⁻¹ * (‖constN1 + constN2 * (yStar : ℂ) + constN3 * (yStar : ℂ) ^ 2‖ / yStar) *
            Real.sqrt Q₀| ≤
        C * ω⁻¹ * Q₀ ^ (3 / 2 : ℝ) := by
  obtain ⟨R₁, hR₁_pos, C₁, hC₁_pos, hrem⟩ := constCoeff_circle_small_Q0_remainder hyStar
  let R : ℝ := min R₁ yStar
  have hu_pos : 0 < 1 + yStar := by linarith
  have hsu_pos : 0 < Real.sqrt (1 + yStar) := Real.sqrt_pos.mpr hu_pos
  let P : ℂ := constN1 + constN2 * (yStar : ℂ) + constN3 * (yStar : ℂ) ^ 2
  let L : ℂ := P / ((yStar : ℂ) ^ 4 * (Real.sqrt (1 + yStar) : ℂ))
  let K : ℝ := ‖P‖ / yStar + yStar ^ 4 * Real.sqrt (1 + yStar) * C₁
  let C : ℝ := yStar ^ 3 * Real.sqrt (1 + yStar) * C₁ + 4 * K / yStar + 1
  refine ⟨R, lt_min hR₁_pos hyStar, C, by positivity, fun Q₀ hQ₀ hQ₀_le ↦ ?_⟩
  have hQ₀_R₁ : Q₀ ≤ R₁ := hQ₀_le.trans (min_le_left R₁ yStar)
  have hQ₀_y : Q₀ ≤ yStar := hQ₀_le.trans (min_le_right R₁ yStar)
  let t : ℝ := (Q₀ / yStar) ^ 2
  have ht0 : 0 ≤ t := sq_nonneg _
  have ht1 : t ≤ 1 := by
    have hdiv : Q₀ / yStar ≤ 1 := (div_le_one hyStar).mpr hQ₀_y
    nlinarith [div_nonneg hQ₀.le hyStar.le]
  have hrt := one_add_rpow_three_halves_sub_one_le ht0 ht1
  let u : ℝ := (1 + t) ^ (3 / 2 : ℝ)
  let E : ℂ := constCoeffE12 Q₀ yStar (-1) + constCoeffE22 Q₀ yStar (-1)
  have hE_rem : ‖E - L * (Q₀ : ℂ) ^ 2‖ ≤ C₁ * Q₀ ^ 3 := hrem Q₀ hQ₀ hQ₀_R₁
  have hLn : ‖L‖ = ‖P‖ / (yStar ^ 4 * Real.sqrt (1 + yStar)) := by
    dsimp only [L]
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hyStar, abs_of_pos hsu_pos]
  have hL_norm : yStar ^ 3 * Real.sqrt (1 + yStar) * ‖L * (Q₀ : ℂ) ^ 2‖ =
      (‖P‖ / yStar) * Q₀ ^ 2 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hQ₀, hLn]
    field_simp [hyStar.ne', hsu_pos.ne']
  have hdiff_norm : |yStar ^ 3 * Real.sqrt (1 + yStar) * ‖E‖ - (‖P‖ / yStar) * Q₀ ^ 2| ≤
      yStar ^ 3 * Real.sqrt (1 + yStar) * C₁ * Q₀ ^ 3 := by
    rw [← hL_norm, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    have hle := mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le E _).trans hE_rem)
      (mul_nonneg (pow_nonneg hyStar.le 3) (Real.sqrt_nonneg (1 + yStar)))
    linarith
  have hv_le : yStar ^ 3 * Real.sqrt (1 + yStar) * ‖E‖ ≤ K * Q₀ ^ 2 := by
    have h1 := (le_abs_self _).trans hdiff_norm
    have hQ3 : Q₀ ^ 3 ≤ yStar * Q₀ ^ 2 := by
      calc Q₀ ^ 3 = Q₀ * Q₀ ^ 2 := by ring
        _ ≤ yStar * Q₀ ^ 2 := by gcongr
    have h2 : yStar ^ 3 * Real.sqrt (1 + yStar) * C₁ * Q₀ ^ 3 ≤
        yStar ^ 4 * Real.sqrt (1 + yStar) * C₁ * Q₀ ^ 2 := by
      calc yStar ^ 3 * Real.sqrt (1 + yStar) * C₁ * Q₀ ^ 3
          ≤ yStar ^ 3 * Real.sqrt (1 + yStar) * C₁ * (yStar * Q₀ ^ 2) := by gcongr
        _ = yStar ^ 4 * Real.sqrt (1 + yStar) * C₁ * Q₀ ^ 2 := by ring
    dsimp only [K]; linarith
  have hrel_eq : constRelError Q₀ yStar (-1) ω =
      ω⁻¹ / (Q₀ * Real.sqrt Q₀) * (u * (yStar ^ 3 * Real.sqrt (1 + yStar) * ‖E‖)) := by
    rw [constRelError_def, norm_constCoeffCStar, sqrt_mul_beamWidth_cube hQ₀ yStar hω,
      show |1 - yStar * (-1 : ℝ)| = 1 + yStar by rw [abs_of_pos (by linarith)]; ring]
    have hqr : (Q₀ ^ 2 + yStar ^ 2) * Real.sqrt (Q₀ ^ 2 + yStar ^ 2) = yStar ^ 3 * u := by
      have hfactor : Q₀ ^ 2 + yStar ^ 2 = yStar ^ 2 * (1 + t) := by
        dsimp only [t]; field_simp [hyStar.ne']; ring
      rw [hfactor, Real.sqrt_mul (sq_nonneg yStar), Real.sqrt_sq hyStar.le]
      have hur : (1 + t) * Real.sqrt (1 + t) = u := by
        dsimp only [u]
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith), Real.rpow_one,
          ← Real.sqrt_eq_rpow]
      calc yStar ^ 2 * (1 + t) * (yStar * Real.sqrt (1 + t))
          = yStar ^ 3 * ((1 + t) * Real.sqrt (1 + t)) := by ring
        _ = yStar ^ 3 * u := by rw [hur]
    calc ω⁻¹ * ((Q₀ ^ 2 + yStar ^ 2) * Real.sqrt (Q₀ ^ 2 + yStar ^ 2)) / (Q₀ * Real.sqrt Q₀) *
          ‖E‖ * Real.sqrt (1 + yStar)
        = ω⁻¹ / (Q₀ * Real.sqrt Q₀) *
            (((Q₀ ^ 2 + yStar ^ 2) * Real.sqrt (Q₀ ^ 2 + yStar ^ 2)) *
              Real.sqrt (1 + yStar) * ‖E‖) := by ring
      _ = ω⁻¹ / (Q₀ * Real.sqrt Q₀) * (u * (yStar ^ 3 * Real.sqrt (1 + yStar) * ‖E‖)) := by
          rw [hqr]; ring
  have hmain_eq : ω⁻¹ * (‖P‖ / yStar) * Real.sqrt Q₀ =
      ω⁻¹ / (Q₀ * Real.sqrt Q₀) * ((‖P‖ / yStar) * Q₀ ^ 2) := by
    field_simp [hω.ne', hQ₀.ne', (Real.sqrt_pos.mpr hQ₀).ne', hyStar.ne']
    rw [Real.sq_sqrt hQ₀.le]
  rw [show constN1 + constN2 * (yStar : ℂ) + constN3 * (yStar : ℂ) ^ 2 = P from rfl,
    hrel_eq, hmain_eq]
  have hsplit : ω⁻¹ / (Q₀ * Real.sqrt Q₀) * (u * (yStar ^ 3 * Real.sqrt (1 + yStar) * ‖E‖)) -
      ω⁻¹ / (Q₀ * Real.sqrt Q₀) * ((‖P‖ / yStar) * Q₀ ^ 2) =
      ω⁻¹ / (Q₀ * Real.sqrt Q₀) *
        ((u - 1) * (yStar ^ 3 * Real.sqrt (1 + yStar) * ‖E‖) +
          (yStar ^ 3 * Real.sqrt (1 + yStar) * ‖E‖ - (‖P‖ / yStar) * Q₀ ^ 2)) := by ring
  rw [hsplit, abs_mul,
    abs_of_pos (div_pos (inv_pos.mpr hω) (mul_pos hQ₀ (Real.sqrt_pos.mpr hQ₀)))]
  have hu_term : |(u - 1) * (yStar ^ 3 * Real.sqrt (1 + yStar) * ‖E‖)| ≤
      (4 * K / yStar) * Q₀ ^ 3 := by
    rw [abs_of_nonneg (mul_nonneg hrt.1 (by positivity))]
    have ht_eq : t = Q₀ ^ 2 / yStar ^ 2 := by dsimp only [t]; rw [div_pow]
    have hQ4 : Q₀ ^ 4 ≤ yStar * Q₀ ^ 3 := by
      calc Q₀ ^ 4 = Q₀ * Q₀ ^ 3 := by ring
        _ ≤ yStar * Q₀ ^ 3 := by gcongr
    calc (u - 1) * (yStar ^ 3 * Real.sqrt (1 + yStar) * ‖E‖)
        ≤ (4 * t) * (K * Q₀ ^ 2) := by
          have hK : 0 ≤ K := by dsimp only [K]; positivity
          exact mul_le_mul hrt.2 hv_le (by positivity) (by positivity)
      _ = (4 * K / yStar ^ 2) * Q₀ ^ 4 := by rw [ht_eq]; ring
      _ ≤ (4 * K / yStar ^ 2) * (yStar * Q₀ ^ 3) := by
          have hK : 0 ≤ K := by dsimp only [K]; positivity
          gcongr
      _ = (4 * K / yStar) * Q₀ ^ 3 := by field_simp [hyStar.ne']
  have hQ3_div : Q₀ ^ 3 / (Q₀ * Real.sqrt Q₀) = Q₀ ^ (3 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hQ₀, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
    field_simp [hQ₀.ne', (Real.sqrt_pos.mpr hQ₀).ne']
    rw [Real.sq_sqrt hQ₀.le]
  calc ω⁻¹ / (Q₀ * Real.sqrt Q₀) *
        |(u - 1) * (yStar ^ 3 * Real.sqrt (1 + yStar) * ‖E‖) +
          (yStar ^ 3 * Real.sqrt (1 + yStar) * ‖E‖ - (‖P‖ / yStar) * Q₀ ^ 2)|
      ≤ ω⁻¹ / (Q₀ * Real.sqrt Q₀) *
          (|(u - 1) * (yStar ^ 3 * Real.sqrt (1 + yStar) * ‖E‖)| +
            |yStar ^ 3 * Real.sqrt (1 + yStar) * ‖E‖ - (‖P‖ / yStar) * Q₀ ^ 2|) := by
        gcongr; exact abs_add_le _ _
    _ ≤ ω⁻¹ / (Q₀ * Real.sqrt Q₀) *
          ((4 * K / yStar) * Q₀ ^ 3 + yStar ^ 3 * Real.sqrt (1 + yStar) * C₁ * Q₀ ^ 3) := by
        gcongr
    _ = (yStar ^ 3 * Real.sqrt (1 + yStar) * C₁ + 4 * K / yStar) * ω⁻¹ *
          (Q₀ ^ 3 / (Q₀ * Real.sqrt Q₀)) := by ring
    _ = (yStar ^ 3 * Real.sqrt (1 + yStar) * C₁ + 4 * K / yStar) * ω⁻¹ * Q₀ ^ (3 / 2 : ℝ) := by
        rw [hQ3_div]
    _ ≤ C * ω⁻¹ * Q₀ ^ (3 / 2 : ℝ) := by
        have hCle : yStar ^ 3 * Real.sqrt (1 + yStar) * C₁ + 4 * K / yStar ≤ C := by
          dsimp only [C]; linarith
        gcongr

/-- Exact quadratic identity for `constCoeffBeamWidth Q₀ yStar ω ^ 2` showing the unique
minimum at `Q₀ = y*`. -/
theorem constCoeffBeamWidth_sq_eq {Q₀ : ℝ} (hQ₀ : 0 < Q₀) (yStar : ℝ) {ω : ℝ} (hω : 0 < ω) :
    constCoeffBeamWidth Q₀ yStar ω ^ 2 = 2 * yStar / ω + (Q₀ - yStar) ^ 2 / (ω * Q₀) := by
  rw [constCoeffBeamWidth_def, Real.sq_sqrt (by positivity)]
  field_simp [hQ₀.ne', hω.ne']; ring

/-- For `y* > 0` and `ω > 0`, the local beam width `constCoeffBeamWidth Q₀ yStar ω` attains
its unique minimum over `Q₀ > 0` at `Q₀ = y*`. -/
theorem constCoeffBeamWidth_min_at_yStar {Q₀ yStar ω : ℝ}
    (hQ₀ : 0 < Q₀) (hyStar : 0 < yStar) (hω : 0 < ω) :
    constCoeffBeamWidth yStar yStar ω ≤ constCoeffBeamWidth Q₀ yStar ω ∧
      (constCoeffBeamWidth Q₀ yStar ω = constCoeffBeamWidth yStar yStar ω ↔ Q₀ = yStar) := by
  have hsq_opt : constCoeffBeamWidth yStar yStar ω ^ 2 = 2 * yStar / ω := by
    rw [constCoeffBeamWidth_sq_eq hyStar yStar hω]; simp
  have hsq : constCoeffBeamWidth Q₀ yStar ω ^ 2 =
      constCoeffBeamWidth yStar yStar ω ^ 2 + (Q₀ - yStar) ^ 2 / (ω * Q₀) := by
    rw [constCoeffBeamWidth_sq_eq hQ₀ yStar hω, hsq_opt]
  have hnn : 0 ≤ (Q₀ - yStar) ^ 2 / (ω * Q₀) := by positivity
  have h_le : constCoeffBeamWidth yStar yStar ω ≤ constCoeffBeamWidth Q₀ yStar ω := by
    have hnn1 : 0 ≤ constCoeffBeamWidth yStar yStar ω := by
      rw [constCoeffBeamWidth_def]; positivity
    have hnn2 : 0 ≤ constCoeffBeamWidth Q₀ yStar ω := by
      rw [constCoeffBeamWidth_def]; positivity
    rw [← Real.sqrt_sq hnn1, ← Real.sqrt_sq hnn2]
    exact Real.sqrt_le_sqrt (by linarith [hsq])
  refine ⟨h_le, ?_⟩
  constructor
  · intro heq
    have hsq_eq : constCoeffBeamWidth Q₀ yStar ω ^ 2 = constCoeffBeamWidth yStar yStar ω ^ 2 :=
      congrArg (· ^ 2) heq
    rw [hsq, add_eq_left] at hsq_eq
    have hnum0 : (Q₀ - yStar) ^ 2 = 0 := (div_eq_zero_iff.mp hsq_eq).resolve_right (by positivity)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hnum0)
  · rintro rfl; rfl

/-- At the minimal beam width `Q₀ = y*`, the straight-line relative error equals
`(‖constN0‖ / 2) / (ω * √y*) = (3 * √(2π) / 16) / (ω * √y*)`. -/
theorem constRelError_line_at_yStar {yStar ω : ℝ} (hyStar : 0 < yStar) (hω : 0 < ω) :
    constRelError yStar yStar 0 ω = (3 * Real.sqrt (2 * Real.pi) / 16) / (ω * Real.sqrt yStar) := by
  rw [constRelError_line hyStar yStar hω]
  have hnorm_z : ‖((yStar : ℂ) + Complex.I * (yStar : ℂ)) ^ 2‖ = 2 * yStar ^ 2 := by
    rw [show (yStar : ℂ) + Complex.I * (yStar : ℂ) = (yStar : ℂ) * (1 + Complex.I) by ring,
      mul_pow, show (1 + Complex.I : ℂ) ^ 2 = 2 * Complex.I by linear_combination Complex.I_sq,
      norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hyStar,
      Complex.norm_ofNat, Complex.norm_I, mul_one]; ring
  have hn0_norm : ‖constN0‖ = 3 * Real.sqrt (2 * Real.pi) / 8 := by
    rw [constN0_def, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Complex.norm_ofNat]
  rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos hyStar, abs_of_pos (Real.sqrt_pos.mpr hyStar), hnorm_z, hn0_norm]
  field_simp [hω.ne', hyStar.ne', (Real.sqrt_pos.mpr hyStar).ne']
  rw [Real.sq_sqrt hyStar.le]; ring

/-- At the minimal beam width `Q₀ = y*` in the curved case ($y_0''(0) = -1$),
`ω * y* * constRelError y* y* (-1) ω → √(445 π / 2) / 8` as `y* → +∞`
(`|E_rel^c| ~ N' / (ω y*)`). -/
theorem constRelError_circle_at_yStar_tendsto {ω : ℝ} (hω : 0 < ω) :
    Filter.Tendsto (fun yStar : ℝ ↦ ω * yStar * constRelError yStar yStar (-1) ω)
      Filter.atTop (𝓝 (Real.sqrt (445 * Real.pi / 2) / 8)) := by
  set w : ℂ := 1 + Complex.I
  have hw_re : 0 < w.re := by simp [w]
  have hw_slit : w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hw_re)
  have hw_ne : w ≠ 0 := Complex.slitPlane_ne_zero hw_slit
  have hw2 : w ^ 2 = 2 * Complex.I := by dsimp only [w]; linear_combination Complex.I_sq
  have hw3 : w ^ 3 = -2 + 2 * Complex.I := by
    rw [pow_succ, hw2]; dsimp only [w]; linear_combination 2 * Complex.I_sq
  have hw4 : w ^ 4 = -4 := by
    rw [show (4 : ℕ) = 2 + 2 by norm_num, pow_add, hw2]; linear_combination 4 * Complex.I_sq
  have hw5 : w ^ 5 = -4 * w := by rw [pow_succ, hw4]
  have hw_norm : ‖w‖ = Real.sqrt 2 := by
    dsimp only [w]; rw [Complex.norm_def, Complex.normSq_apply]; norm_num
  let uFn : ℝ → ℝ := fun yStar ↦ yStar / (1 + yStar)
  have hu_lim : Filter.Tendsto uFn Filter.atTop (𝓝 1) := by
    have hinv : Filter.Tendsto (fun yStar : ℝ ↦ (1 + yStar⁻¹)⁻¹) Filter.atTop (𝓝 1) := by
      have h1 : Filter.Tendsto (fun yStar : ℝ ↦ 1 + yStar⁻¹) Filter.atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero
      simpa using h1.inv₀ one_ne_zero
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with yStar hyStar
    dsimp only [uFn]
    field_simp [hyStar.ne', (by linarith : 1 + yStar ≠ 0)]; ring
  have hc1_lim : Filter.Tendsto (fun yStar : ℝ ↦ w - 2 * Complex.I / ((1 + yStar : ℝ) : ℂ))
      Filter.atTop (𝓝 w) := by
    have h0 : Filter.Tendsto (fun yStar : ℝ ↦ 2 * Complex.I / ((1 + yStar : ℝ) : ℂ))
        Filter.atTop (𝓝 0) := by
      rw [show (fun yStar : ℝ ↦ 2 * Complex.I / ((1 + yStar : ℝ) : ℂ)) =
          fun yStar : ℝ ↦ 2 * Complex.I * (((1 + yStar)⁻¹ : ℝ) : ℂ) by ext yStar; push_cast; ring]
      have hinv1 : Filter.Tendsto (fun yStar : ℝ ↦ (1 + yStar)⁻¹) Filter.atTop (𝓝 0) := by
        have hadd : Filter.Tendsto (fun yStar : ℝ ↦ yStar + 1) Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_id
        exact (tendsto_inv_atTop_zero.comp hadd).congr (fun yStar ↦ by dsimp; rw [add_comm])
      have hof_inv : Filter.Tendsto (fun yStar : ℝ ↦ (((1 + yStar)⁻¹ : ℝ) : ℂ))
          Filter.atTop (𝓝 0) := by
        simpa only [Function.comp_def, Complex.ofReal_zero] using
          Complex.continuous_ofReal.continuousAt.tendsto.comp hinv1
      simpa using (tendsto_const_nhds (x := 2 * Complex.I)).mul hof_inv
    simpa using (tendsto_const_nhds (x := w)).sub h0
  let rescaledE : ℝ → ℂ := fun yStar ↦
    (yStar : ℂ) ^ 3 * (constCoeffE12 yStar yStar (-1) + constCoeffE22 yStar yStar (-1))
  let L : ℂ := (Real.sqrt (2 * Real.pi) : ℂ) *
    (Complex.I * (3 + 4 * Complex.I) / (4 * w ^ (7 / 2 : ℂ)) * w ^ (-(3 / 2 : ℂ)) +
      w ^ (-(1 / 2 : ℂ)) * (-Complex.I * (-1 - 8 * Complex.I) / 16) * 3 * w ^ (-(5 / 2 : ℂ)))
  have h2pi_cp : (2 * Real.pi : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt (2 * Real.pi) : ℂ) := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by positivity), Real.sqrt_eq_rpow]
  have hgm2 (c₁ : ℝ) : gaussianMoment 2 c₁ =
      (Real.sqrt (2 * Real.pi) : ℂ) * (1 - 2 * Complex.I * (c₁ : ℂ)) ^ (-(3 / 2 : ℂ)) := by
    have hg := gaussianMoment_even 1 c₁
    rw [show Nat.doubleFactorial (2 * 1 - 1) = 1 from rfl,
      show -(((2 * 1 + 1 : ℕ) : ℂ) / 2) = -(3 / 2 : ℂ) by norm_num, h2pi_cp] at hg
    simpa only [Nat.cast_one, one_mul] using hg
  have hgm4 (c₁ : ℝ) : gaussianMoment 4 c₁ =
      3 * (Real.sqrt (2 * Real.pi) : ℂ) * (1 - 2 * Complex.I * (c₁ : ℂ)) ^ (-(5 / 2 : ℂ)) := by
    have hg := gaussianMoment_even 2 c₁
    rw [show Nat.doubleFactorial (2 * 2 - 1) = 3 from rfl,
      show -(((2 * 2 + 1 : ℕ) : ℂ) / 2) = -(5 / 2 : ℂ) by norm_num, h2pi_cp] at hg
    simpa only [Nat.cast_ofNat] using hg
  have hrescaled_lim : Filter.Tendsto rescaledE Filter.atTop (𝓝 L) := by
    let g : ℝ → ℂ := fun yStar ↦
      (Real.sqrt (2 * Real.pi) : ℂ) *
        ((uFn yStar : ℂ) * (Complex.I * (3 + 4 * Complex.I * (uFn yStar : ℂ)) /
            (4 * w ^ (7 / 2 : ℂ))) *
            (w - 2 * Complex.I / ((1 + yStar : ℝ) : ℂ)) ^ (-(3 / 2 : ℂ)) +
          (uFn yStar : ℂ) * w ^ (-(1 / 2 : ℂ)) *
            (-Complex.I * (-1 - 8 * Complex.I * (uFn yStar : ℂ)) / 16) * 3 *
            (w - 2 * Complex.I / ((1 + yStar : ℝ) : ℂ)) ^ (-(5 / 2 : ℂ)))
    have hg_lim : Filter.Tendsto g Filter.atTop (𝓝 L) := by
      have huC : Filter.Tendsto (fun yStar : ℝ ↦ (uFn yStar : ℂ)) Filter.atTop (𝓝 1) := by
        simpa only [Function.comp_def, Complex.ofReal_one] using
          Complex.continuous_ofReal.continuousAt.tendsto.comp hu_lim
      have hc32 : Filter.Tendsto (fun yStar : ℝ ↦
          (w - 2 * Complex.I / ((1 + yStar : ℝ) : ℂ)) ^ (-(3 / 2 : ℂ))) Filter.atTop
          (𝓝 (w ^ (-(3 / 2 : ℂ)))) :=
        (Complex.hasStrictDerivAt_cpow_const hw_slit).hasDerivAt.continuousAt.tendsto.comp hc1_lim
      have hc52 : Filter.Tendsto (fun yStar : ℝ ↦
          (w - 2 * Complex.I / ((1 + yStar : ℝ) : ℂ)) ^ (-(5 / 2 : ℂ))) Filter.atTop
          (𝓝 (w ^ (-(5 / 2 : ℂ)))) :=
        (Complex.hasStrictDerivAt_cpow_const hw_slit).hasDerivAt.continuousAt.tendsto.comp hc1_lim
      have ht1 : Filter.Tendsto (fun yStar : ℝ ↦
          (uFn yStar : ℂ) * (Complex.I * (3 + 4 * Complex.I * (uFn yStar : ℂ)) /
            (4 * w ^ (7 / 2 : ℂ))) *
            (w - 2 * Complex.I / ((1 + yStar : ℝ) : ℂ)) ^ (-(3 / 2 : ℂ))) Filter.atTop
          (𝓝 (Complex.I * (3 + 4 * Complex.I) / (4 * w ^ (7 / 2 : ℂ)) * w ^ (-(3 / 2 : ℂ)))) := by
        simpa only [one_mul, mul_one] using
          (huC.mul (((tendsto_const_nhds (x := Complex.I)).mul
            ((tendsto_const_nhds (x := (3 : ℂ))).add
              ((tendsto_const_nhds (x := 4 * Complex.I)).mul huC))).div_const
                (4 * w ^ (7 / 2 : ℂ)))).mul hc32
      have ht2 : Filter.Tendsto (fun yStar : ℝ ↦
          (uFn yStar : ℂ) * w ^ (-(1 / 2 : ℂ)) *
            (-Complex.I * (-1 - 8 * Complex.I * (uFn yStar : ℂ)) / 16) * 3 *
            (w - 2 * Complex.I / ((1 + yStar : ℝ) : ℂ)) ^ (-(5 / 2 : ℂ))) Filter.atTop
          (𝓝 (w ^ (-(1 / 2 : ℂ)) * (-Complex.I * (-1 - 8 * Complex.I) / 16) * 3 *
            w ^ (-(5 / 2 : ℂ)))) := by
        simpa only [one_mul, mul_one] using
          ((((huC.mul (tendsto_const_nhds (x := w ^ (-(1 / 2 : ℂ))))).mul
            (((tendsto_const_nhds (x := -Complex.I)).mul
              ((tendsto_const_nhds (x := (-1 : ℂ))).sub
                ((tendsto_const_nhds (x := 8 * Complex.I)).mul huC))).div_const 16)).mul
            (tendsto_const_nhds (x := (3 : ℂ)))).mul hc52)
      dsimp only [g, L]
      exact (tendsto_const_nhds (x := (Real.sqrt (2 * Real.pi) : ℂ))).mul (ht1.add ht2)
    refine hg_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with yStar hyStar
    have hy_ne : (yStar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hyStar.ne'
    have hu_pos : 0 < 1 + yStar := by linarith
    have hu_ne : (1 + (yStar : ℂ)) ≠ 0 := by exact_mod_cast hu_pos.ne'
    have hz_eq : (yStar : ℂ) + Complex.I * (yStar : ℂ) = (yStar : ℂ) * w := by
      dsimp only [w]; ring
    have hmul_cp (r : ℂ) : ((yStar : ℂ) * w) ^ r = (yStar : ℂ) ^ r * w ^ r := by
      rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hy_ne hw_ne),
        Complex.cpow_def_of_ne_zero hy_ne, Complex.cpow_def_of_ne_zero hw_ne,
        Complex.log_ofReal_mul hyStar hw_ne, Complex.ofReal_log hyStar.le, add_mul,
        Complex.exp_add]
    have hc1_eq : (1 - 2 * Complex.I * (constCoeffC1 yStar yStar (-1) : ℂ)) =
        w - 2 * Complex.I / ((1 + yStar : ℝ) : ℂ) := by
      rw [constCoeffC1_def]; dsimp only [w]; push_cast; field_simp [hy_ne, hu_ne]; ring
    have hy_half : (yStar : ℂ) ^ (1 / 2 : ℂ) * (yStar : ℂ) / (yStar : ℂ) ^ (7 / 2 : ℂ) =
        ((yStar : ℂ) ^ 2)⁻¹ := by
      rw [show (yStar : ℂ) ^ (1 / 2 : ℂ) * (yStar : ℂ) =
            (yStar : ℂ) ^ (1 / 2 : ℂ) * (yStar : ℂ) ^ (1 : ℂ) by rw [Complex.cpow_one],
        ← Complex.cpow_add _ _ hy_ne, div_eq_mul_inv, ← Complex.cpow_neg,
        ← Complex.cpow_add _ _ hy_ne,
        show (1 / 2 : ℂ) + 1 + -(7 / 2 : ℂ) = ((-2 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast,
        show (-2 : ℤ) = -((2 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
    dsimp only [rescaledE, g, uFn]
    rw [constCoeffE12_def, constCoeffE22_def, constCoeffA2_def, constCoeffA0_def, a0Sol_def,
      constCoeffB2_def, hgm2, hgm4, hc1_eq,
      show (1 - yStar * (-1 : ℝ)) = 1 + yStar by ring, hz_eq, hmul_cp (7 / 2 : ℂ),
      hmul_cp (1 / 2 : ℂ), mul_pow (yStar : ℂ) w 2,
      show w ^ 2 = 2 * Complex.I from hw2, show ((yStar : ℂ) * w) ^ 4 = (yStar : ℂ) ^ 4 * (-4)
        by rw [mul_pow, hw4]]
    have ha0_eq : (yStar : ℂ) ^ (1 / 2 : ℂ) / ((yStar : ℂ) ^ (1 / 2 : ℂ) * w ^ (1 / 2 : ℂ)) =
        w ^ (-(1 / 2 : ℂ)) := by
      have hy12 : (yStar : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := fun h ↦ by
        rw [Complex.cpow_def_of_ne_zero hy_ne] at h; exact Complex.exp_ne_zero _ h
      have hw12 : w ^ (1 / 2 : ℂ) ≠ 0 := fun h ↦ by
        rw [Complex.cpow_def_of_ne_zero hw_ne] at h; exact Complex.exp_ne_zero _ h
      rw [Complex.cpow_neg]; field_simp [hy12, hw12]
    rw [ha0_eq]
    have hy32 : (yStar : ℂ) ^ 3 * (yStar : ℂ) ^ (1 / 2 : ℂ) * (yStar : ℂ) /
        (yStar : ℂ) ^ (7 / 2 : ℂ) = (yStar : ℂ) := by
      calc (yStar : ℂ) ^ 3 * (yStar : ℂ) ^ (1 / 2 : ℂ) * (yStar : ℂ) / (yStar : ℂ) ^ (7 / 2 : ℂ)
          = (yStar : ℂ) ^ 3 * ((yStar : ℂ) ^ (1 / 2 : ℂ) * (yStar : ℂ) /
              (yStar : ℂ) ^ (7 / 2 : ℂ)) := by ring
        _ = (yStar : ℂ) ^ 3 * ((yStar : ℂ) ^ 2)⁻¹ := by rw [hy_half]
        _ = (yStar : ℂ) := by field_simp [hy_ne]
    push_cast
    rw [mul_add, mul_add ((yStar : ℂ) ^ 3)]
    refine congrArg₂ (· + ·) ?_ ?_
    · have hw72 : w ^ (7 / 2 : ℂ) ≠ 0 := fun h ↦ by
        rw [Complex.cpow_def_of_ne_zero hw_ne] at h; exact Complex.exp_ne_zero _ h
      symm
      calc (yStar : ℂ) ^ 3 * ((1 + (yStar : ℂ))⁻¹ *
            (Complex.I * (3 * (yStar : ℂ) ^ (1 / 2 : ℂ) * (yStar : ℂ) -
              2 * (yStar : ℂ) ^ (1 / 2 : ℂ) * ((yStar : ℂ) ^ 2 * (2 * Complex.I)) *
                (1 + (yStar : ℂ))⁻¹ * (-1 : ℂ)) /
              (4 * ((yStar : ℂ) ^ (7 / 2 : ℂ) * w ^ (7 / 2 : ℂ)))) *
            ((Real.sqrt (2 * Real.pi) : ℂ) *
              (w - 2 * Complex.I / (1 + (yStar : ℂ))) ^ (-(3 / 2 : ℂ))))
          = (yStar : ℂ) ^ 3 * (yStar : ℂ) ^ (1 / 2 : ℂ) * (yStar : ℂ) /
              (yStar : ℂ) ^ (7 / 2 : ℂ) * ((1 + (yStar : ℂ))⁻¹ *
              (Complex.I * (3 + 4 * Complex.I * ((yStar : ℂ) / (1 + (yStar : ℂ)))) /
                (4 * w ^ (7 / 2 : ℂ))) * ((Real.sqrt (2 * Real.pi) : ℂ) *
                (w - 2 * Complex.I / (1 + (yStar : ℂ))) ^ (-(3 / 2 : ℂ)))) := by
            field_simp [hy_ne, hu_ne, hw72]; ring
        _ = _ := by rw [hy32]; ring
    · field_simp [hy_ne, hu_ne]; ring
  have hL_norm : ‖L‖ = Real.sqrt (2 * Real.pi) * Real.sqrt 445 / (32 * Real.sqrt 2) := by
    have hL_eq : L = (Real.sqrt (2 * Real.pi) : ℂ) * ((11 + 18 * Complex.I) / (32 * w)) := by
      dsimp only [L]
      have hw_p1 : w ^ (7 / 2 : ℂ) * w ^ (3 / 2 : ℂ) = -4 * w := by
        rw [← Complex.cpow_add _ _ hw_ne, show (7 / 2 : ℂ) + 3 / 2 = ((5 : ℕ) : ℂ) by norm_num,
          Complex.cpow_natCast, hw5]
      have hw_p2 : w ^ (-(1 / 2 : ℂ)) * w ^ (-(5 / 2 : ℂ)) = (w ^ 3)⁻¹ := by
        rw [← Complex.cpow_add _ _ hw_ne, show -(1 / 2 : ℂ) + -(5 / 2 : ℂ) = ((-3 : ℤ) : ℂ)
          by norm_num, Complex.cpow_intCast, show (-3 : ℤ) = -((3 : ℕ) : ℤ) by norm_num,
          zpow_neg, zpow_natCast]
      have hsub : w ^ (-(3 / 2 : ℂ)) = (w ^ (3 / 2 : ℂ))⁻¹ := Complex.cpow_neg w _
      have hterm1 : Complex.I * (3 + 4 * Complex.I) / (4 * w ^ (7 / 2 : ℂ)) * w ^ (-(3 / 2 : ℂ)) =
          (8 - 6 * Complex.I) / (32 * w) := by
        rw [hsub, show Complex.I * (3 + 4 * Complex.I) / (4 * w ^ (7 / 2 : ℂ)) *
            (w ^ (3 / 2 : ℂ))⁻¹ = Complex.I * (3 + 4 * Complex.I) /
            (4 * (w ^ (7 / 2 : ℂ) * w ^ (3 / 2 : ℂ))) by ring, hw_p1]
        field_simp [hw_ne]; ring_nf; rw [Complex.I_sq]; ring
      have hterm2 : w ^ (-(1 / 2 : ℂ)) * (-Complex.I * (-1 - 8 * Complex.I) / 16) * 3 *
            w ^ (-(5 / 2 : ℂ)) =
          (3 + 24 * Complex.I) / (32 * w) := by
        calc w ^ (-(1 / 2 : ℂ)) * (-Complex.I * (-1 - 8 * Complex.I) / 16) * 3 *
              w ^ (-(5 / 2 : ℂ))
            = (w ^ (-(1 / 2 : ℂ)) * w ^ (-(5 / 2 : ℂ))) *
                (-3 * Complex.I * (-1 - 8 * Complex.I) / 16) := by ring
          _ = (w ^ 3)⁻¹ * (-3 * Complex.I * (-1 - 8 * Complex.I) / 16) := by rw [hw_p2]
          _ = (3 + 24 * Complex.I) / (32 * w) := by
              have h3_inv : (w ^ 3)⁻¹ = -Complex.I / (2 * w) := by
                rw [inv_eq_iff_eq_inv]; symm
                calc (-Complex.I / (2 * w))⁻¹ = -2 * w / Complex.I := by field_simp [hw_ne]
                  _ = 2 * Complex.I * w := by
                      field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]
                  _ = w ^ 3 := by
                      rw [hw3, show w = 1 + Complex.I from rfl]; ring_nf; rw [Complex.I_sq]; ring
              rw [h3_inv]; field_simp [hw_ne]
              linear_combination -96 * Complex.I_sq - 768 * Complex.I * Complex.I_sq
      rw [hterm1, hterm2]
      congr 1; field_simp [hw_ne]; ring
    rw [hL_eq, norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), show (32 : ℂ) = ((32 : ℝ) : ℂ) by norm_num,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 32), hw_norm,
      show ‖(11 : ℂ) + 18 * Complex.I‖ = Real.sqrt 445 by
        rw [Complex.norm_def, Complex.normSq_apply]; norm_num]
    ring
  have hpref_lim : Filter.Tendsto (fun yStar : ℝ ↦ 2 * Real.sqrt 2 * Real.sqrt (1 + yStar⁻¹))
      Filter.atTop (𝓝 (2 * Real.sqrt 2)) := by
    have h1 : Filter.Tendsto (fun yStar : ℝ ↦ Real.sqrt (1 + yStar⁻¹)) Filter.atTop (𝓝 1) := by
      have hin : Filter.Tendsto (fun yStar : ℝ ↦ 1 + yStar⁻¹) Filter.atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero
      simpa only [Function.comp_def, Real.sqrt_one] using
        Real.continuous_sqrt.continuousAt.tendsto.comp hin
    simpa using (tendsto_const_nhds (x := 2 * Real.sqrt 2)).mul h1
  have hlim_all := hpref_lim.mul hrescaled_lim.norm
  have hlim_val : 2 * Real.sqrt 2 * ‖L‖ = Real.sqrt (445 * Real.pi / 2) / 8 := by
    rw [hL_norm]
    have h2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
      Real.sqrt_mul (by norm_num) Real.pi
    have h445 : Real.sqrt 445 * Real.sqrt Real.pi =
        Real.sqrt 2 * Real.sqrt (445 * Real.pi / 2) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 445),
        ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    have hs2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
    calc 2 * Real.sqrt 2 * (Real.sqrt (2 * Real.pi) * Real.sqrt 445 / (32 * Real.sqrt 2))
        = (Real.sqrt (2 * Real.pi) * Real.sqrt 445) / 16 := by field_simp [hs2_ne]; ring
      _ = Real.sqrt 2 * (Real.sqrt 445 * Real.sqrt Real.pi) / 16 := by rw [h2pi]; ring
      _ = (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt (445 * Real.pi / 2) / 16 := by rw [h445]; ring
      _ = Real.sqrt (445 * Real.pi / 2) / 8 := by rw [Real.mul_self_sqrt (by norm_num)]; ring
  rw [hlim_val] at hlim_all
  refine hlim_all.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with yStar hyStar
  rw [constRelError_def, norm_constCoeffCStar, sqrt_mul_beamWidth_cube hyStar yStar hω,
    show |1 - yStar * (-1 : ℝ)| = 1 + yStar by rw [abs_of_pos (by linarith)]; ring]
  dsimp only [rescaledE]
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hyStar]
  have hnum : (yStar ^ 2 + yStar ^ 2) * Real.sqrt (yStar ^ 2 + yStar ^ 2) =
      2 * Real.sqrt 2 * yStar ^ 3 := by
    rw [show yStar ^ 2 + yStar ^ 2 = 2 * yStar ^ 2 by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq hyStar.le]; ring
  have h1y : Real.sqrt (1 + yStar⁻¹) * Real.sqrt yStar = Real.sqrt (1 + yStar) := by
    rw [← Real.sqrt_mul (by positivity), add_mul, one_mul, inv_mul_cancel₀ hyStar.ne', add_comm]
  rw [hnum, ← h1y]
  field_simp [hω.ne', hyStar.ne', (Real.sqrt_pos.mpr hyStar).ne']

end RelativeErrorsAndOptimalQ0

/-! ### 2. Genuine Constant-Coefficient Carrier and Source Discrepancy Counterexamples -/

section GenuineModelAndErrata

/-- Smooth, globally bounded constant-coefficient amplitude family (`k = 0` gives
`a0Sol Q₀ yStar + (1 - cos (x - s)) * a2Sol Q₀ yStar`, `k ≥ 1` gives `0`). -/
def constLineAmp (Q₀ yStar : ℝ) (k : ℕ) (p : ℝ × ℝ) : ℂ :=
  if k = 0 then a0Sol Q₀ yStar + ((1 - Real.cos (p.1 - p.2) : ℝ) : ℂ) * a2Sol Q₀ yStar else 0
/-- Definitional unfolding of `constLineAmp`. -/
theorem constLineAmp_def (Q₀ yStar : ℝ) (k : ℕ) (p : ℝ × ℝ) : constLineAmp Q₀ yStar k p =
    if k = 0 then a0Sol Q₀ yStar + ((1 - Real.cos (p.1 - p.2) : ℝ) : ℂ) * a2Sol Q₀ yStar
    else 0 := rfl

/-- Smooth constant-coefficient Gaussian beam phase. -/
def constLinePhase (Q₀ yStar : ℝ) (p : ℝ × ℝ) : ℂ :=
  (yStar : ℂ) + ((p.1 - p.2 : ℝ) : ℂ) ^ 2 * phi2Sol Q₀ yStar / 2 +
    ((p.1 - p.2 : ℝ) : ℂ) ^ 4 * phi4Sol Q₀ yStar / 24
/-- Definitional unfolding of `constLinePhase`. -/
theorem constLinePhase_def (Q₀ yStar : ℝ) (p : ℝ × ℝ) : constLinePhase Q₀ yStar p =
    (yStar : ℂ) + ((p.1 - p.2 : ℝ) : ℂ) ^ 2 * phi2Sol Q₀ yStar / 2 +
      ((p.1 - p.2 : ℝ) : ℂ) ^ 4 * phi4Sol Q₀ yStar / 24 := rfl

private def diffCLM : ℝ × ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ

private lemma norm_diffCLM_le : ‖diffCLM‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound diffCLM (by norm_num) fun p ↦ ?_
  calc ‖diffCLM p‖ = |p.1 - p.2| := by simp [diffCLM, Real.norm_eq_abs]
    _ ≤ |p.1| + |p.2| := abs_sub _ _
    _ ≤ 2 * ‖p‖ := by linarith [
        show |p.1| ≤ ‖p‖ from by simpa [Real.norm_eq_abs] using norm_fst_le p,
        show |p.2| ≤ ‖p‖ from by simpa [Real.norm_eq_abs] using norm_snd_le p]

private def lineAmpSlice (Q₀ yStar u : ℝ) : ℂ :=
  a0Sol Q₀ yStar + ((1 - Real.cos u : ℝ) : ℂ) * a2Sol Q₀ yStar

private def linePhaseSlice (Q₀ yStar u : ℝ) : ℂ :=
  (yStar : ℂ) + (u : ℂ) ^ 2 * phi2Sol Q₀ yStar / 2 + (u : ℂ) ^ 4 * phi4Sol Q₀ yStar / 24

private lemma contDiff_lineAmpSlice (Q₀ yStar : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (lineAmpSlice Q₀ yStar) :=
  contDiff_const.add ((Complex.ofRealCLM.contDiff.comp
    (contDiff_const.sub Real.contDiff_cos)).mul contDiff_const)

private lemma contDiff_linePhaseSlice (Q₀ yStar : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (linePhaseSlice Q₀ yStar) := by
  have hof : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ (u : ℂ)) := Complex.ofRealCLM.contDiff
  exact (contDiff_const.add ((hof.pow 2).mul contDiff_const |>.div_const _)).add
    ((hof.pow 4).mul contDiff_const |>.div_const _)

private lemma deriv_lineAmpSlice (Q₀ yStar : ℝ) :
    deriv (lineAmpSlice Q₀ yStar) = fun u : ℝ ↦ ((Real.sin u : ℝ) : ℂ) * a2Sol Q₀ yStar := by
  ext u
  have hm := ((hasDerivAt_const u (a0Sol Q₀ yStar)).fun_add
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u
      ((hasDerivAt_const u (1 : ℝ)).fun_sub (Real.hasDerivAt_cos u))).mul_const
      (a2Sol Q₀ yStar))).deriv
  rw [show lineAmpSlice Q₀ yStar = fun i ↦ a0Sol Q₀ yStar +
      (Complex.ofRealCLM ∘ fun t ↦ 1 - Real.cos t) i * a2Sol Q₀ yStar from rfl, hm]; simp

private lemma iteratedDeriv_lineAmpSlice_succ {Q₀ yStar : ℝ} (j : ℕ) (u : ℝ) :
    iteratedDeriv (j + 1) (lineAmpSlice Q₀ yStar) u =
      ((iteratedDeriv j Real.sin u : ℝ) : ℂ) * a2Sol Q₀ yStar := by
  rw [iteratedDeriv_succ', deriv_lineAmpSlice]
  induction j generalizing u with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, show (iteratedDeriv j fun t : ℝ ↦
      ((Real.sin t : ℝ) : ℂ) * a2Sol Q₀ yStar) = fun t : ℝ ↦
      ((iteratedDeriv j Real.sin t : ℝ) : ℂ) * a2Sol Q₀ yStar from funext ih]
    simpa [Function.comp_def] using ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u
      ((Real.differentiable_iteratedDeriv_sin j) u).hasDerivAt).mul_const (a2Sol Q₀ yStar)).deriv

private lemma deriv_linePhaseSlice (Q₀ yStar : ℝ) :
    deriv (linePhaseSlice Q₀ yStar) =
      fun u : ℝ ↦ (u : ℂ) * phi2Sol Q₀ yStar + (u : ℂ) ^ 3 * phi4Sol Q₀ yStar / 6 := by
  ext u
  have hu : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
  have hd := ((hasDerivAt_const u (yStar : ℂ)).fun_add
    (((hu.fun_pow 2).mul_const (phi2Sol Q₀ yStar)).div_const 2)).fun_add
    (((hu.fun_pow 4).mul_const (phi4Sol Q₀ yStar)).div_const 24)
  change deriv (fun t : ℝ ↦ (yStar : ℂ) + (t : ℂ) ^ 2 * phi2Sol Q₀ yStar / 2 +
    (t : ℂ) ^ 4 * phi4Sol Q₀ yStar / 24) u = _
  rw [hd.deriv]; ring

private lemma iteratedDeriv_2_linePhaseSlice (Q₀ yStar : ℝ) :
    iteratedDeriv 2 (linePhaseSlice Q₀ yStar) =
      fun u : ℝ ↦ phi2Sol Q₀ yStar + (u : ℂ) ^ 2 * phi4Sol Q₀ yStar / 2 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, deriv_linePhaseSlice]
  ext u
  have hu : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
  rw [((hu.mul_const (phi2Sol Q₀ yStar)).fun_add
    (((hu.fun_pow 3).mul_const (phi4Sol Q₀ yStar)).div_const 6)).deriv]; ring

private lemma iteratedDeriv_3_linePhaseSlice (Q₀ yStar : ℝ) :
    iteratedDeriv 3 (linePhaseSlice Q₀ yStar) = fun u : ℝ ↦ (u : ℂ) * phi4Sol Q₀ yStar := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_2_linePhaseSlice]
  ext u
  have hu : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
  rw [((hasDerivAt_const u (phi2Sol Q₀ yStar)).fun_add
    (((hu.fun_pow 2).mul_const (phi4Sol Q₀ yStar)).div_const 2)).deriv]; ring

private lemma iteratedDeriv_4_linePhaseSlice (Q₀ yStar : ℝ) :
    iteratedDeriv 4 (linePhaseSlice Q₀ yStar) = fun _ : ℝ ↦ phi4Sol Q₀ yStar := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_3_linePhaseSlice]
  ext u
  have hu : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
  simpa using (hu.mul_const (phi4Sol Q₀ yStar)).deriv

private lemma iteratedDeriv_ge_5_linePhaseSlice (Q₀ yStar : ℝ) {j : ℕ} (hj : 5 ≤ j) :
    iteratedDeriv j (linePhaseSlice Q₀ yStar) = fun _ : ℝ ↦ 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 5 := ⟨j - 5, by omega⟩
  clear hj; induction k with
  | zero => rw [show 0 + 5 = 4 + 1 by norm_num, iteratedDeriv_succ,
      iteratedDeriv_4_linePhaseSlice]; ext u; simp
  | succ k ih => rw [show k + 1 + 5 = (k + 5) + 1 by omega, iteratedDeriv_succ, ih]; ext u; simp

private lemma iteratedDeriv_constLineAmp_self (j : ℕ) (Q₀ yStar x : ℝ) :
    iteratedDeriv j (fun u : ℝ ↦ constLineAmp Q₀ yStar 0 (u, x)) x =
      iteratedDeriv j (lineAmpSlice Q₀ yStar) 0 := by
  change iteratedDeriv j (fun u : ℝ ↦ lineAmpSlice Q₀ yStar (u - x)) x = _
  rw [iteratedDeriv_comp_sub_const]; simp

private lemma iteratedDeriv_constLinePhase_self (j : ℕ) (Q₀ yStar x : ℝ) :
    iteratedDeriv j (fun u : ℝ ↦ constLinePhase Q₀ yStar (u, x)) x =
      iteratedDeriv j (linePhaseSlice Q₀ yStar) 0 := by
  change iteratedDeriv j (fun u : ℝ ↦ linePhaseSlice Q₀ yStar (u - x)) x = _
  rw [iteratedDeriv_comp_sub_const]; simp

private lemma constLinePhase_snd_slice (Q₀ yStar x : ℝ) :
    (fun z : ℝ ↦ constLinePhase Q₀ yStar (x, id (x + z))) = linePhaseSlice Q₀ yStar := by
  ext z; dsimp only [constLinePhase, linePhaseSlice, id_eq]
  rw [show ((x - (x + z) : ℝ) : ℂ) ^ 2 = (z : ℂ) ^ 2 by push_cast; ring,
    show ((x - (x + z) : ℝ) : ℂ) ^ 4 = (z : ℂ) ^ 4 by push_cast; ring]

private lemma comp_diffCLM_norm_le {f : ℝ → ℂ} {j m : ℕ} (hjm : j ≤ m) (p : ℝ × ℝ) :
    ‖(iteratedFDeriv ℝ j f (diffCLM p)).compContinuousLinearMap (fun _ ↦ diffCLM)‖ ≤
      ‖iteratedDeriv j f (diffCLM p)‖ * 2 ^ m := by
  have hprod : ∏ _ : Fin j, ‖diffCLM‖ ≤ (2 : ℝ) ^ m := by
    calc ∏ _ : Fin j, ‖diffCLM‖ ≤ ∏ _ : Fin j, (2 : ℝ) := by gcongr; exact norm_diffCLM_le
      _ = (2 : ℝ) ^ j := by simp
      _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hjm
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact mul_le_mul_of_nonneg_left hprod (norm_nonneg _)

/-- The constant-coefficient amplitude, phase, and `X = id` satisfy `AssumpA1 A ϕ id 2 0`. -/
theorem constLineAmp_assumpA1 (Q₀ yStar : ℝ) :
    AssumpA1 (constLineAmp Q₀ yStar) (constLinePhase Q₀ yStar) id 2 0 := by
  rw [AssumpA1_def]
  have hA0_eq : constLineAmp Q₀ yStar 0 = lineAmpSlice Q₀ yStar ∘ diffCLM := by
    ext p; simp [constLineAmp_def, lineAmpSlice, diffCLM]
  have hϕ_eq : constLinePhase Q₀ yStar = linePhaseSlice Q₀ yStar ∘ diffCLM := by
    ext p; simp [constLinePhase_def, linePhaseSlice, diffCLM]
  have htop (n : ℕ) : ((n : ℕ∞) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  refine ⟨le_rfl, ?_, ?_, contDiff_id, ?_⟩
  · intro k hk; have hk0 : k = 0 := by omega
    subst hk0; refine ⟨?_, fun j hj ↦ ?_⟩
    · rw [hA0_eq]; exact ((contDiff_lineAmpSlice Q₀ yStar).comp diffCLM.contDiff).of_le (htop _)
    · refine ⟨(‖a0Sol Q₀ yStar‖ + 2 * ‖a2Sol Q₀ yStar‖) * 2 ^ 4, fun z ↦ ?_⟩
      rw [hA0_eq, diffCLM.iteratedFDeriv_comp_right (contDiff_lineAmpSlice Q₀ yStar) z (htop j)]
      refine (comp_diffCLM_norm_le hj z).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      rcases j with _ | j'
      · rw [iteratedDeriv_zero]; dsimp only [lineAmpSlice]
        refine (norm_add_le _ _).trans ?_; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have : |1 - Real.cos (diffCLM z)| ≤ 2 := (abs_sub _ _).trans
          (by linarith [abs_one (α := ℝ), Real.abs_cos_le_one (diffCLM z)])
        gcongr
      · rw [iteratedDeriv_lineAmpSlice_succ, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h1 : |iteratedDeriv j' Real.sin (diffCLM z)| * ‖a2Sol Q₀ yStar‖ ≤
            ‖a2Sol Q₀ yStar‖ := by
          simpa using mul_le_mul_of_nonneg_right (Real.abs_iteratedDeriv_sin_le_one j' (diffCLM z))
            (norm_nonneg (a2Sol Q₀ yStar))
        linarith [norm_nonneg (a0Sol Q₀ yStar), norm_nonneg (a2Sol Q₀ yStar)]
  · rw [hϕ_eq]; exact ((contDiff_linePhaseSlice Q₀ yStar).comp diffCLM.contDiff).of_le (htop _)
  · intro j hj1 _; refine ⟨1, fun s ↦ ?_⟩
    rcases j with _ | _ | _
    · omega
    · simp
    · rw [iteratedDeriv_succ', show deriv id = fun _ ↦ (1 : ℝ) from funext fun _ ↦ by simp,
        iteratedDeriv_const]; norm_num

/-- `constLinePhase Q₀ yStar` satisfies `AssumpA2` with `p = 2`, `q = 0`, and `pbar = 4`. -/
theorem constLinePhase_assumpA2 (Q₀ yStar : ℝ) :
    ∃ C > 0, AssumpA2 (constLinePhase Q₀ yStar) id 2 0 4 C := by
  let M : ℝ := max 1 (|yStar| + ‖phi2Sol Q₀ yStar‖ + ‖phi4Sol Q₀ yStar‖)
  refine ⟨64 * M, by positivity, ?_⟩; rw [AssumpA2_def]
  refine ⟨by norm_num, by positivity, fun j hj x s ↦ ?_⟩
  have hϕ_eq : constLinePhase Q₀ yStar = linePhaseSlice Q₀ yStar ∘ diffCLM := by
    ext p; simp [constLinePhase_def, linePhaseSlice, diffCLM]
  have htop : ((j : ℕ∞) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  rw [hϕ_eq, diffCLM.iteratedFDeriv_comp_right (contDiff_linePhaseSlice Q₀ yStar) (x, s) htop]
  dsimp only [id_eq]; refine (comp_diffCLM_norm_le hj (x, s)).trans ?_
  change ‖iteratedDeriv j (linePhaseSlice Q₀ yStar) (x - s)‖ * 2 ^ 6 ≤ 64 * M * (1 + |x - s| ^ 4)
  set r : ℝ := |x - s|
  have hpow (m : ℕ) (hm : m ≤ 4) : r ^ m ≤ 1 + r ^ 4 := by
    rcases le_total r 1 with hr1 | hr1
    · exact ((pow_le_pow_left₀ (abs_nonneg _) hr1 m).trans_eq (one_pow m : (1 : ℝ) ^ m = 1)).trans
        (le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) 4))
    · exact (pow_le_pow_right₀ hr1 hm).trans (le_add_of_nonneg_left zero_le_one)
  have hlin {a b c : ℝ} (ha : a ≤ |yStar|) (hb : b ≤ ‖phi2Sol Q₀ yStar‖)
      (hc : c ≤ ‖phi4Sol Q₀ yStar‖) (m n : ℕ) (hm : m ≤ 4) (hn : n ≤ 4) :
      a + b * r ^ m + c * r ^ n ≤ M * (1 + r ^ 4) := by
    have h1 : 1 ≤ 1 + r ^ 4 := le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) 4)
    have hA : a ≤ |yStar| * (1 + r ^ 4) := ha.trans (le_mul_of_one_le_right (abs_nonneg _) h1)
    have hB : b * r ^ m ≤ ‖phi2Sol Q₀ yStar‖ * (1 + r ^ 4) :=
      (mul_le_mul_of_nonneg_right hb (pow_nonneg (abs_nonneg _) m)).trans
        (mul_le_mul_of_nonneg_left (hpow m hm) (norm_nonneg _))
    have hC : c * r ^ n ≤ ‖phi4Sol Q₀ yStar‖ * (1 + r ^ 4) :=
      (mul_le_mul_of_nonneg_right hc (pow_nonneg (abs_nonneg _) n)).trans
        (mul_le_mul_of_nonneg_left (hpow n hn) (norm_nonneg _))
    calc a + b * r ^ m + c * r ^ n
        ≤ (|yStar| + ‖phi2Sol Q₀ yStar‖ + ‖phi4Sol Q₀ yStar‖) * (1 + r ^ 4) := by linarith
      _ ≤ M * (1 + r ^ 4) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hslice : ‖iteratedDeriv j (linePhaseSlice Q₀ yStar) (x - s)‖ ≤ M * (1 + r ^ 4) := by
    rcases le_or_gt 5 j with hj5 | hj5
    · rw [iteratedDeriv_ge_5_linePhaseSlice Q₀ yStar hj5, norm_zero]; positivity
    · interval_cases j
      · rw [iteratedDeriv_zero, show linePhaseSlice Q₀ yStar (x - s) = (yStar : ℂ) +
            ((x - s : ℝ) : ℂ) ^ 2 * phi2Sol Q₀ yStar / 2 +
            ((x - s : ℝ) : ℂ) ^ 4 * phi4Sol Q₀ yStar / 24 from rfl]
        refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
        simp only [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_ofNat]
        refine (add_le_add (add_le_add le_rfl (div_le_self (by positivity) (by norm_num)))
          (div_le_self (by positivity) (by norm_num))).trans ?_
        simpa [r, mul_comm] using hlin le_rfl le_rfl le_rfl 2 4 (by norm_num) le_rfl
      · rw [iteratedDeriv_one, deriv_linePhaseSlice]; refine (norm_add_le _ _).trans ?_
        simp only [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_ofNat]
        refine (add_le_add le_rfl (div_le_self (by positivity) (by norm_num))).trans ?_
        simpa [r, zero_add, pow_one, mul_comm] using
          hlin (abs_nonneg _) le_rfl le_rfl 1 3 (by norm_num) (by norm_num)
      · rw [iteratedDeriv_2_linePhaseSlice]; refine (norm_add_le _ _).trans ?_
        simp only [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_ofNat]
        refine (add_le_add le_rfl (div_le_self (by positivity) (by norm_num))).trans ?_
        simpa [r, zero_add, pow_zero, mul_one, mul_comm] using
          hlin (abs_nonneg _) le_rfl le_rfl 0 2 (by norm_num) (by norm_num)
      · rw [iteratedDeriv_3_linePhaseSlice, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        simpa [r, zero_add, pow_one, mul_comm] using
          hlin (abs_nonneg _) (norm_nonneg _) le_rfl 0 1 (by norm_num) (by norm_num)
      · rw [iteratedDeriv_4_linePhaseSlice]
        simpa [r, zero_add, pow_zero, mul_one] using
          hlin (abs_nonneg _) (norm_nonneg _) le_rfl 0 0 (by norm_num) (by norm_num)
  exact (mul_le_mul_of_nonneg_right hslice (by positivity)).trans_eq
    (by rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring)

/-- `X = id` satisfies `AssumpA3 id 1 1`. -/
theorem constLineX_assumpA3 : AssumpA3 id 1 1 := by
  rw [AssumpA3_def]; exact ⟨one_pos, fun _ ↦ by simp⟩

/-- `constLinePhase Q₀ yStar` satisfies `AssumpA4` with constant `Q₀ / (Q₀² + yStar²)`. -/
theorem constLinePhase_assumpA4 {Q₀ : ℝ} (hQ₀ : 0 < Q₀) (yStar : ℝ) :
    AssumpA4 (constLinePhase Q₀ yStar) id (Q₀ / (Q₀ ^ 2 + yStar ^ 2))
      (Q₀ / (Q₀ ^ 2 + yStar ^ 2)) := by
  rw [AssumpA4_def]; refine ⟨div_pos hQ₀ (by positivity), fun s ↦ ?_⟩
  dsimp only [id_eq]; rw [iteratedDeriv_constLinePhase_self, iteratedDeriv_2_linePhaseSlice]
  simp [phi2Sol_im]

/-- `constLinePhase Q₀ yStar` satisfies `IsCentralRayPhase` for `X = id`. -/
theorem constLinePhase_isCentralRayPhase (Q₀ yStar : ℝ) :
    IsCentralRayPhase (constLinePhase Q₀ yStar) id := by
  rw [IsCentralRayPhase_def]; intro s
  have hval : constLinePhase Q₀ yStar (id s, s) = (yStar : ℂ) := by simp [constLinePhase_def]
  have hfst : partialFst (constLinePhase Q₀ yStar) (id s, s) = 0 := by
    rw [partialFst_def, ← iteratedDeriv_one]; dsimp only [id_eq]
    rw [iteratedDeriv_constLinePhase_self, iteratedDeriv_one, deriv_linePhaseSlice]; simp
  have hsnd : partialSnd (constLinePhase Q₀ yStar) (id s, s) = 0 := by
    rw [partialSnd_def, ← iteratedDeriv_one]; dsimp only [id_eq]
    have hslice : (fun t : ℝ ↦ constLinePhase Q₀ yStar (s, t)) =
        fun t : ℝ ↦ linePhaseSlice Q₀ yStar (t - s) := by
      ext t; dsimp only [constLinePhase, linePhaseSlice]
      rw [show ((s - t : ℝ) : ℂ) ^ 2 = ((t - s : ℝ) : ℂ) ^ 2 by push_cast; ring,
        show ((s - t : ℝ) : ℂ) ^ 4 = ((t - s : ℝ) : ℂ) ^ 4 by push_cast; ring]
    rw [hslice, iteratedDeriv_comp_sub_const]; simp [iteratedDeriv_one, deriv_linePhaseSlice]
  exact ⟨by rw [hval]; simp, by rw [hfst]; simp, hsnd⟩

/-- The genuine constant-coefficient model satisfies `(A1)`–`(A5)` and `IsCentralRayPhase`. -/
theorem constLine_intendedDomain_witness {Q₀ yStar α : ℝ} (hQ₀ : 0 < Q₀) (hα : 0 < α) :
    AssumpA1 (constLineAmp Q₀ yStar) (constLinePhase Q₀ yStar) id 2 0 ∧
      (∃ C > 0, AssumpA2 (constLinePhase Q₀ yStar) id 2 0 4 C) ∧
      AssumpA3 id 1 1 ∧ AssumpA4 (constLinePhase Q₀ yStar) id (Q₀ / (Q₀ ^ 2 + yStar ^ 2))
        (Q₀ / (Q₀ ^ 2 + yStar ^ 2)) ∧ IsCentralRayPhase (constLinePhase Q₀ yStar) id ∧
      AssumpA5 α (smoothRadialCutoff α) :=
  ⟨constLineAmp_assumpA1 Q₀ yStar, constLinePhase_assumpA2 Q₀ yStar, constLineX_assumpA3,
    constLinePhase_assumpA4 hQ₀ yStar, constLinePhase_isCentralRayPhase Q₀ yStar,
    assumpA5_smoothRadialCutoff hα⟩

/-- `coeffA1` vanishes identically for `constLineAmp Q₀ yStar 0`. -/
theorem constLine_coeffA1 (Q₀ yStar x : ℝ) : coeffA1 (constLineAmp Q₀ yStar 0) id 0 x = 0 := by
  rw [coeffA1_def, aTilde_def, zero_add]; dsimp only [id_eq]
  rw [iteratedDeriv_constLineAmp_self, iteratedDeriv_one, deriv_lineAmpSlice]; simp

/-- `coeffA2` for `constLineAmp Q₀ yStar 0` matches `constCoeffA2 Q₀ yStar 0`. -/
theorem constLine_coeffA2 {Q₀ : ℝ} (hQ₀ : 0 < Q₀) (yStar x : ℝ) :
    coeffA2 (constLineAmp Q₀ yStar 0) id 0 x = constCoeffA2 Q₀ yStar 0 := by
  have ha1 : aTilde (constLineAmp Q₀ yStar 0) id 1 = fun _ ↦ (0 : ℂ) :=
    funext fun u ↦ by simpa [coeffA1_def] using constLine_coeffA1 Q₀ yStar u
  rw [coeffA2_def, ha1, deriv_const', add_zero, aTilde_def]; dsimp only [id_eq]
  rw [iteratedDeriv_constLineAmp_self, iteratedDeriv_lineAmpSlice_succ 1 0, iteratedDeriv_one,
    Real.deriv_sin, Real.cos_zero, constCoeffA2_eq_rayCentered hQ₀]; simp [div_eq_mul_inv, mul_comm]

/-- `bTilde` of order `1` vanishes identically for `constLineAmp Q₀ yStar 0`. -/
theorem constLine_bTilde1 (Q₀ yStar x : ℝ) : bTilde (constLineAmp Q₀ yStar 0) id 1 x = 0 := by
  rw [bTilde_def, iteratedDeriv_one, show (fun z : ℝ ↦ constLineAmp Q₀ yStar 0 (x, id (x + z))) =
    lineAmpSlice Q₀ yStar from by ext z; simp [constLineAmp_def, lineAmpSlice, Real.cos_neg],
    deriv_lineAmpSlice]; simp

/-- `imPhiXX` for `constLinePhase Q₀ yStar` equals `Q₀ / (Q₀² + yStar²)`. -/
theorem constLine_imPhiXX (Q₀ yStar x : ℝ) :
    imPhiXX (constLinePhase Q₀ yStar) id x = Q₀ / (Q₀ ^ 2 + yStar ^ 2) := by
  rw [imPhiXX_def]; dsimp only [id_eq]
  rw [iteratedDeriv_constLinePhase_self, iteratedDeriv_2_linePhaseSlice]; simp [phi2Sol_im]

/-- `beamWidth` for `constLinePhase Q₀ yStar` matches `constCoeffBeamWidth Q₀ yStar ω`. -/
theorem constLine_beamWidth {Q₀ yStar ω : ℝ} (hQ₀ : 0 < Q₀) (hω : 0 < ω) (x : ℝ) :
    beamWidth (constLinePhase Q₀ yStar) id ω x = constCoeffBeamWidth Q₀ yStar ω := by
  rw [beamWidth_def, constLine_imPhiXX, ← phi2Sol_im, constCoeffBeamWidth_eq_rayCentered hQ₀ hω]

/-- `coeffB1` vanishes identically for `constLinePhase Q₀ yStar`. -/
theorem constLine_coeffB1 (Q₀ yStar x : ℝ) : coeffB1 (constLinePhase Q₀ yStar) id 0 x = 0 := by
  rw [coeffB1_def, pTilde_def, zero_add]; dsimp only [id_eq]
  rw [iteratedDeriv_constLinePhase_self, iteratedDeriv_3_linePhaseSlice]; simp

/-- `coeffB2` for `constLinePhase Q₀ yStar` matches `constCoeffB2 Q₀ yStar 0`. -/
theorem constLine_coeffB2 {Q₀ : ℝ} (hQ₀ : 0 < Q₀) (yStar x : ℝ) :
    coeffB2 (constLinePhase Q₀ yStar) id 0 x = constCoeffB2 Q₀ yStar 0 := by
  have hp3 : pTilde (constLinePhase Q₀ yStar) id 3 = fun _ ↦ (0 : ℂ) := by
    ext u; rw [pTilde_def]; dsimp only [id_eq]
    rw [iteratedDeriv_constLinePhase_self, iteratedDeriv_3_linePhaseSlice]; simp
  rw [coeffB2_def, hp3, deriv_const', add_zero, pTilde_def, zero_add, constLine_imPhiXX]
  dsimp only [id_eq]
  rw [iteratedDeriv_constLinePhase_self, iteratedDeriv_4_linePhaseSlice,
    constCoeffB2_eq_rayCentered hQ₀, phi2Sol_im,
    show ((-1 : ℂ) ^ 4 / (Nat.factorial 4 : ℂ)) = 1 / 24 by norm_num]
  simp [div_eq_mul_inv, mul_comm]

/-- `coeffC1` for `constLinePhase Q₀ yStar` matches `constCoeffC1 Q₀ yStar 0`. -/
theorem constLine_coeffC1 {Q₀ : ℝ} (hQ₀ : 0 < Q₀) (yStar x : ℝ) :
    coeffC1 (constLinePhase Q₀ yStar) id x = constCoeffC1 Q₀ yStar 0 := by
  rw [coeffC1_def, rTilde_def, constLine_imPhiXX, constLinePhase_snd_slice,
    iteratedDeriv_2_linePhaseSlice]
  simp only [Nat.factorial_two, Nat.cast_ofNat, Complex.ofReal_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div, add_zero, one_div]
  rw [show ((2 : ℂ)⁻¹ * phi2Sol Q₀ yStar).re = (phi2Sol Q₀ yStar).re / 2 by
      rw [Complex.mul_re]; simp; ring, constCoeffC1_eq_rayCentered hQ₀, phi2Sol_im]; simp; ring

/-- `coeffC2` vanishes identically for `constLinePhase Q₀ yStar`. -/
theorem constLine_coeffC2 (Q₀ yStar x : ℝ) : coeffC2 (constLinePhase Q₀ yStar) id 0 x = 0 := by
  rw [coeffC2_def, rTilde_def, pTilde_def, constLinePhase_snd_slice]; dsimp only [id_eq]
  rw [iteratedDeriv_constLinePhase_self, iteratedDeriv_3_linePhaseSlice]; simp

/-- `termE12` for the genuine constant-coefficient model matches `constCoeffE12 Q₀ yStar 0`. -/
theorem constLine_termE12 {Q₀ : ℝ} (hQ₀ : 0 < Q₀) (yStar x : ℝ) :
    termE12 (constLineAmp Q₀ yStar 0) (constLinePhase Q₀ yStar) id 0 0 x =
      constCoeffE12 Q₀ yStar 0 := by
  rw [termE12_def, constLine_coeffA1, constLine_coeffA2 hQ₀, constLine_coeffC1 hQ₀,
    constCoeffE12_def]; simp

/-- `termE22` for the genuine constant-coefficient model matches `constCoeffE22 Q₀ yStar 0`. -/
theorem constLine_termE22 {Q₀ : ℝ} (hQ₀ : 0 < Q₀) (yStar x : ℝ) :
    termE22 (constLineAmp Q₀ yStar 0) (constLinePhase Q₀ yStar) id 0 x =
      constCoeffE22 Q₀ yStar 0 := by
  rw [termE22_def, constLine_bTilde1, constLine_coeffB1, constLine_coeffB2 hQ₀,
    constLine_coeffC1 hQ₀, constCoeffE22_def, constCoeffA0_def,
    show constLineAmp Q₀ yStar 0 (x, id x) = a0Sol Q₀ yStar by simp [constLineAmp_def]]
  simp [mul_assoc]

/-- `cBar` for the genuine constant-coefficient model matches `constCoeffCStar Q₀ yStar 0 ω`. -/
theorem constLine_cBar {Q₀ : ℝ} (hQ₀ : 0 < Q₀) (yStar ω x : ℝ) :
    cBar (constLineAmp Q₀ yStar 0) (constLinePhase Q₀ yStar) id 0 0 ω x =
      constCoeffCStar Q₀ yStar 0 ω := by
  simp only [cBar_def, show Even (0 : ℕ) from ⟨0, rfl⟩, ↓reduceIte, constLine_termE12 hQ₀,
    constLine_termE22 hQ₀, constCoeffCStar_def]
  rw [show constLinePhase Q₀ yStar (x, id x) = (yStar : ℂ) by simp [constLinePhase_def]]

/-- `cStar` for the genuine constant-coefficient model equals the closed-form expression. -/
theorem constLine_cStar {Q₀ : ℝ} (hQ₀ : 0 < Q₀) (yStar ω x : ℝ) :
    cStar (constLineAmp Q₀ yStar) (constLinePhase Q₀ yStar) id 0 ω x =
      Complex.exp (Complex.I * (ω : ℂ) * (yStar : ℂ)) *
        (constN0 * (yStar : ℂ) * (Q₀ : ℂ) ^ 2 / (((Q₀ : ℂ) + Complex.I * (yStar : ℂ)) ^ 2 *
          ((Q₀ ^ 2 + yStar ^ 2 : ℝ) : ℂ) ^ (3 / 2 : ℂ))) := by
  rw [cStar_def]; simp only [Nat.zero_div, zero_add, Finset.sum_range_one, Nat.cast_zero,
    neg_zero, zpow_zero, mul_zero, Nat.sub_zero, one_mul]
  rw [constLine_cBar hQ₀, constCoeffCStar_line hQ₀]

/-- Exact evaluation of `cStar` for `constLineAmp 1 1` and `constLinePhase 1 1`. -/
theorem constLine_cStar_one_one (ω : ℝ) :
    cStar (constLineAmp 1 1) (constLinePhase 1 1) id 0 ω 0 =
      Complex.exp (Complex.I * (ω : ℂ)) * ((3 * Real.sqrt Real.pi / 32 : ℝ) : ℂ) := by
  rw [constLine_cStar one_pos 1 ω 0, constN0_def,
    show (((1 : ℝ) : ℂ) + Complex.I * ((1 : ℝ) : ℂ)) ^ 2 = 2 * Complex.I by
      push_cast; linear_combination Complex.I_sq,
    show ((1 ^ 2 + 1 ^ 2 : ℝ) : ℂ) ^ (3 / 2 : ℂ) = 2 * (Real.sqrt 2 : ℂ) by
      rw [show (1 ^ 2 + 1 ^ 2 : ℝ) = 2 by norm_num,
        show (3 / 2 : ℂ) = ((1 : ℕ) : ℂ) + 1 / 2 by norm_num,
        ofReal_cpow_nat_add_half_m (by norm_num) 1, pow_one]; push_cast; rfl,
    Real.sqrt_mul (by norm_num) Real.pi]
  push_cast; field_simp [Complex.I_ne_zero, sqrt2_ne_m]; ring

private lemma no_opposite_phase_coeff {L : ℂ} (hL : L ≠ 0) :
    ¬ ∃ K : ℂ, ∀ ω ≥ (1 : ℝ),
      Complex.exp (Complex.I * (ω : ℂ)) * L = Complex.exp (-Complex.I * (ω : ℂ)) * K := by
  rintro ⟨K, hK⟩
  have hpi := hK Real.pi (by linarith [Real.two_le_pi])
  have hpi2 := hK (Real.pi / 2) (by linarith [Real.two_le_pi])
  rw [show Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 by
      rw [mul_comm]; exact Complex.exp_pi_mul_I,
    show Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 by
      rw [show -Complex.I * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) by ring,
        Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg_one]] at hpi
  rw [show Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I by
      push_cast; rw [mul_comm]; exact Complex.exp_pi_div_two_mul_I,
    show Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -Complex.I by
      push_cast; rw [show -Complex.I * ((Real.pi : ℂ) / 2) = -((Real.pi : ℂ) / 2 * Complex.I)
        by ring, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]] at hpi2
  have hKL : K = L := by linear_combination hpi
  rw [hKL] at hpi2
  exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hL
    (show (2 : ℂ) * Complex.I * L = 0 by linear_combination hpi2)

/-- Counterexample to `\label{OR:eq:bardef}` claiming `cBar` (and `cStar`) is independent of `ω`. -/
theorem erratum_cBar_omega_dependent :
    AssumpA1 (constLineAmp 1 1) (constLinePhase 1 1) id 2 0 ∧
      (∃ C > 0, AssumpA2 (constLinePhase 1 1) id 2 0 4 C) ∧
      AssumpA3 id 1 1 ∧ AssumpA4 (constLinePhase 1 1) id (1 / 2) (1 / 2) ∧
      IsCentralRayPhase (constLinePhase 1 1) id ∧ AssumpA5 1 (smoothRadialCutoff 1) ∧
      ∃ ω₁ ω₂ : ℝ, 1 ≤ ω₁ ∧ 1 ≤ ω₂ ∧
        cBar (constLineAmp 1 1 0) (constLinePhase 1 1) id 0 0 ω₁ 0 ≠
          cBar (constLineAmp 1 1 0) (constLinePhase 1 1) id 0 0 ω₂ 0 ∧
        cStar (constLineAmp 1 1) (constLinePhase 1 1) id 0 ω₁ 0 ≠
          cStar (constLineAmp 1 1) (constLinePhase 1 1) id 0 ω₂ 0 := by
  have hw := constLine_intendedDomain_witness (Q₀ := 1) (yStar := 1) (α := 1) one_pos one_pos
  have ha4 : AssumpA4 (constLinePhase 1 1) id (1 / 2) (1 / 2) := by
    convert hw.2.2.2.1 using 2 <;> norm_num
  have hneq : cStar (constLineAmp 1 1) (constLinePhase 1 1) id 0 1 0 ≠
      cStar (constLineAmp 1 1) (constLinePhase 1 1) id 0 (1 + Real.pi) 0 := by
    rw [constLine_cStar_one_one, constLine_cStar_one_one]
    have hc : ((3 * Real.sqrt Real.pi / 32 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    rw [show Complex.exp (Complex.I * ((1 + Real.pi : ℝ) : ℂ)) =
        -Complex.exp (Complex.I * ((1 : ℝ) : ℂ)) by push_cast; rw [mul_add, Complex.exp_add,
      mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]; ring]
    intro heq
    have h2 : (2 : ℂ) * Complex.exp (Complex.I * ((1 : ℝ) : ℂ)) = 0 := by
      linear_combination mul_right_cancel₀ hc heq
    exact Complex.exp_ne_zero _ ((mul_eq_zero.mp h2).resolve_left (by norm_num))
  refine ⟨hw.1, hw.2.1, hw.2.2.1, ha4, hw.2.2.2.2.1, hw.2.2.2.2.2,
    1, 1 + Real.pi, le_rfl, by linarith [Real.pi_pos], by simpa [cStar_def] using hneq, hneq⟩

/-- Counterexample to the sign `-i ω y*` in the source expression for `C*_l(0)`. -/
theorem erratum_E_even_1_phase_sign :
    ¬ ∃ n₀ : ℂ, ∀ ω ≥ (1 : ℝ),
      cStar (constLineAmp 1 1) (constLinePhase 1 1) id 0 ω 0 =
        Complex.exp (-Complex.I * (ω : ℂ) * (1 : ℂ)) *
          (n₀ * 1 * 1 ^ 2 / (((1 : ℂ) + Complex.I) ^ 2 * ((2 : ℝ) : ℂ) ^ (3 / 2 : ℂ))) := by
  rintro ⟨n₀, hn₀⟩
  refine no_opposite_phase_coeff
    (Complex.ofReal_ne_zero.mpr (by positivity : (0 : ℝ) < 3 * Real.sqrt Real.pi / 32).ne')
    ⟨n₀ * 1 * 1 ^ 2 / (((1 : ℂ) + Complex.I) ^ 2 * ((2 : ℝ) : ℂ) ^ (3 / 2 : ℂ)),
      fun ω hω ↦ by simpa [constLine_cStar_one_one, mul_one] using hn₀ ω hω⟩

/-- Disproof of the `-i ω y*` phase sign in the curved-source asymptotic for `C*_c(0)`. -/
theorem erratum_E_even_2_phase_sign :
    constN4 ≠ 0 ∧
      (∀ Q₀ yStar ω : ℝ,
        constCoeffE12 Q₀ yStar (-1) + constCoeffE22 Q₀ yStar (-1) =
          Complex.exp (-Complex.I * (ω : ℂ) * (yStar : ℂ)) * constCoeffCStar Q₀ yStar (-1) ω) ∧
      (∀ {yStar : ℝ}, 0 < yStar → ∀ ω : ℝ,
        Filter.Tendsto (fun Q₀ : ℝ ↦ constCoeffCStar Q₀ yStar (-1) ω * (Q₀ : ℂ) ^ (5 / 2 : ℂ))
          Filter.atTop (𝓝 (Complex.exp (Complex.I * (ω : ℂ) * (yStar : ℂ)) *
            (constN4 / (Real.sqrt (1 + yStar) : ℂ)))) ∧
        Complex.exp (-Complex.I * (ω : ℂ) * (yStar : ℂ)) *
            (constN4 / (Real.sqrt (1 + yStar) : ℂ)) =
          Complex.exp (-2 * Complex.I * (ω : ℂ) * (yStar : ℂ)) *
            (Complex.exp (Complex.I * (ω : ℂ) * (yStar : ℂ)) *
              (constN4 / (Real.sqrt (1 + yStar) : ℂ)))) ∧
      ¬ ∃ n : ℂ, ∀ ω ≥ (1 : ℝ),
        Filter.Tendsto (fun Q₀ : ℝ ↦ constCoeffCStar Q₀ 1 (-1) ω * (Q₀ : ℂ) ^ (5 / 2 : ℂ))
          Filter.atTop (𝓝 (Complex.exp (-Complex.I * (ω : ℂ) * (1 : ℂ)) * n)) := by
  have hn4 : constN4 ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
    (fun h ↦ by have := congrArg Complex.im h; simp at this)
  have hlim {yStar : ℝ} (hyStar : 0 < yStar) (ω : ℝ) :
      Filter.Tendsto (fun Q₀ : ℝ ↦ constCoeffCStar Q₀ yStar (-1) ω * (Q₀ : ℂ) ^ (5 / 2 : ℂ))
        Filter.atTop (𝓝 (Complex.exp (Complex.I * (ω : ℂ) * (yStar : ℂ)) *
          (constN4 / (Real.sqrt (1 + yStar) : ℂ)))) := by
    rw [show (fun Q₀ : ℝ ↦ constCoeffCStar Q₀ yStar (-1) ω * (Q₀ : ℂ) ^ (5 / 2 : ℂ)) =
        fun Q₀ : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (yStar : ℂ)) *
          ((constCoeffE12 Q₀ yStar (-1) + constCoeffE22 Q₀ yStar (-1)) * (Q₀ : ℂ) ^ (5 / 2 : ℂ))
        from by ext Q₀; rw [constCoeffCStar_def]; ring]
    exact tendsto_const_nhds.mul (constCoeff_circle_tendsto_atTop hyStar)
  refine ⟨hn4, fun Q₀ yStar ω ↦ ?_, fun {yStar} hyStar ω ↦ ⟨hlim hyStar ω, ?_⟩, ?_⟩
  · rw [constCoeffCStar_def, ← mul_assoc, ← Complex.exp_add,
      show -Complex.I * (ω : ℂ) * (yStar : ℂ) + Complex.I * (ω : ℂ) * (yStar : ℂ) = 0 by ring,
      Complex.exp_zero, one_mul]
  · rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring
  · rintro ⟨n, hn⟩
    exact no_opposite_phase_coeff (div_ne_zero hn4
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1 + 1)).ne'))
      ⟨n, fun ω hω ↦ by simpa [mul_one] using tendsto_nhds_unique (hlim one_pos ω) (hn ω hω)⟩

/-- Disproof of the un-modulused leading terms in the displayed equations for `|E_{rel}^c|`. -/
theorem erratum_E_rel_c_missing_modulus :
    constN4.im ≠ 0 ∧
      (∀ ω Q₀ : ℝ, 0 < ω → 0 < Q₀ →
        (((ω : ℂ)⁻¹ * constN4 / (Q₀ : ℂ))).im < 0 ∧
          ¬ ∃ r : ℝ, 0 ≤ r ∧ (r : ℂ) = (ω : ℂ)⁻¹ * constN4 / (Q₀ : ℂ)) ∧
      (∀ yStar : ℝ, 0 < yStar →
        (constN1 + constN2 * (yStar : ℂ) + constN3 * (yStar : ℂ) ^ 2).im < 0 ∧
          ∀ ω Q₀ : ℝ, 0 < ω → 0 < Q₀ →
            (((ω : ℂ)⁻¹ * (constN1 + constN2 * (yStar : ℂ) + constN3 * (yStar : ℂ) ^ 2) /
              (yStar : ℂ) * (Real.sqrt Q₀ : ℂ))).im < 0 ∧
              ¬ ∃ r : ℝ, 0 ≤ r ∧ (r : ℂ) =
                (ω : ℂ)⁻¹ * (constN1 + constN2 * (yStar : ℂ) + constN3 * (yStar : ℂ) ^ 2) /
                  (yStar : ℂ) * (Real.sqrt Q₀ : ℂ)) := by
  have hn4_neg : constN4.im < 0 := by
    rw [constN4_def, Complex.im_ofReal_mul]
    have h1mI : (1 - Complex.I : ℂ).im = -1 := by
      simp only [Complex.sub_im, Complex.one_im, Complex.I_im, zero_sub]
    rw [h1mI, mul_neg_one]
    exact neg_lt_zero.mpr (div_pos (Real.sqrt_pos.mpr Real.pi_pos) two_pos)
  have no_nonneg (z : ℂ) (hz : z.im < 0) : ¬ ∃ r : ℝ, 0 ≤ r ∧ (r : ℂ) = z := by
    rintro ⟨r, _, hr⟩; exact absurd (congrArg Complex.im hr ▸ hz) (by simp)
  refine ⟨hn4_neg.ne, fun ω Q₀ hω hQ₀ ↦ ?_, fun yStar hyStar ↦ ?_⟩
  · have him : (((ω : ℂ)⁻¹ * constN4 / (Q₀ : ℂ))).im < 0 := by
      rw [show (ω : ℂ)⁻¹ * constN4 / (Q₀ : ℂ) = (((ω * Q₀)⁻¹ : ℝ) : ℂ) * constN4 by
          push_cast; ring, Complex.im_ofReal_mul]
      exact mul_neg_of_pos_of_neg (inv_pos.mpr (mul_pos hω hQ₀)) hn4_neg
    exact ⟨him, no_nonneg _ him⟩
  · let P : ℂ := constN1 + constN2 * (yStar : ℂ) + constN3 * (yStar : ℂ) ^ 2
    have hP_neg : P.im < 0 := by
      have h1 : constN1.im < 0 := by
        rw [constN1_def, show -3 * Complex.I * (Real.sqrt Real.pi : ℂ) / (4 * (Real.sqrt 2 : ℂ)) =
          ((-(3 * Real.sqrt Real.pi / (4 * Real.sqrt 2)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.im_ofReal_mul, Complex.I_im, mul_one]
        exact neg_lt_zero.mpr (by positivity)
      have h2' : (constN2 * (yStar : ℂ)).im < 0 := by
        rw [constN2_def, show -Complex.I * (Real.sqrt (2 * Real.pi) : ℂ) * (yStar : ℂ) =
          ((-(Real.sqrt (2 * Real.pi) * yStar) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.im_ofReal_mul, Complex.I_im, mul_one]
        exact neg_lt_zero.mpr (by positivity)
      have h3 : (constN3 * (yStar : ℂ) ^ 2).im ≤ 0 := by
        rw [constN3_def, show -9 * Complex.I * (Real.sqrt Real.pi : ℂ) / (4 * (Real.sqrt 2 : ℂ)) *
          (yStar : ℂ) ^ 2 = ((-(9 * Real.sqrt Real.pi / (4 * Real.sqrt 2) * yStar ^ 2) : ℝ) : ℂ) *
            Complex.I by push_cast; ring,
          Complex.im_ofReal_mul, Complex.I_im, mul_one]
        exact neg_nonpos.mpr (by positivity)
      dsimp only [P]; simp only [Complex.add_im]; linarith
    refine ⟨hP_neg, fun ω Q₀ hω hQ₀ ↦ ?_⟩
    have him : (((ω : ℂ)⁻¹ * P / (yStar : ℂ) * (Real.sqrt Q₀ : ℂ))).im < 0 := by
      rw [show (ω : ℂ)⁻¹ * P / (yStar : ℂ) * (Real.sqrt Q₀ : ℂ) =
          (((Real.sqrt Q₀ / (ω * yStar) : ℝ) : ℂ)) * P by push_cast; ring, Complex.im_ofReal_mul]
      exact mul_neg_of_pos_of_neg (div_pos (Real.sqrt_pos.mpr hQ₀) (mul_pos hω hyStar)) hP_neg
    exact ⟨him, no_nonneg _ him⟩

end GenuineModelAndErrata

end Papers.arxiv_0908_3416
