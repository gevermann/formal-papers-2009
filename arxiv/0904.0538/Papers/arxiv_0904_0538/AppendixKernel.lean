module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_0904_0538.CesaroWeights

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Appendix Cesàro Weight Kernel, Five-Regime Tail Weight, and Hyperbolic Quadruple Count

Analytic kernel evaluations, five-regime complete-convergence tail weights, and discrete hyperbolic
lattice quadruple counting for the Appendix (`\label{app}`, eqs. `(A.3)` and `(A.6)`) of Allan Gut
and Ulrich Stadtmüller, *Cesàro summation for random fields* (`arXiv:0904.0538v1`):

* **Cesàro weight kernel (`(A.3)`, `\label{dreib}`)**: `cesaroWeightKernel`, exact evaluations for
  `γ ≠ 1 / 2` and `γ = 1 / 2`, continuity on `[1, ∞)`, and two-sided positive bounds on `[2, ∞)`.
* **Five-regime tail weight (`\label{dreid}`)**: `completeTailWeight`, regime characterizations,
  monotonicity, multiplicative and dyadic rescaling bounds, and Borel measurability.
* **Discrete hyperbolic quadruple count**: `hyperbolicQuadFinset`, `hyperbolicQuadCount`,
  positivity above `1`, monotonicity, and `ℝ≥0∞` lattice-indicator `tsum` identity.

## Main declarations

* `Papers.«arxiv-0904.0538».cesaroWeightKernel`,
  `Papers.«arxiv-0904.0538».cesaroWeightKernel_eq_of_ne_half`,
  `Papers.«arxiv-0904.0538».cesaroWeightKernel_half_eq`,
  `Papers.«arxiv-0904.0538».exists_pos_cesaroWeightKernel_bounds`,
  `Papers.«arxiv-0904.0538».rpow_mul_cesaroWeightKernel_le`,
  `Papers.«arxiv-0904.0538».exists_pos_le_rpow_mul_cesaroWeightKernel`,
  `Papers.«arxiv-0904.0538».cesaroUnitFactor`,
  `Papers.«arxiv-0904.0538».cesaroKernelBasis`,
  `Papers.«arxiv-0904.0538».exists_pos_cesaroUnitFactor_bounds`.
* `Papers.«arxiv-0904.0538».completeTailWeight`,
  `Papers.«arxiv-0904.0538».completeTailWeight_mono`,
  `Papers.«arxiv-0904.0538».completeTailWeight_mul_le`,
  `Papers.«arxiv-0904.0538».completeTailWeight_two_pow_mul_le`,
  `Papers.«arxiv-0904.0538».measurable_completeTailWeight`.
* `Papers.«arxiv-0904.0538».hyperbolicQuadFinset`,
  `Papers.«arxiv-0904.0538».mem_hyperbolicQuadFinset_iff`,
  `Papers.«arxiv-0904.0538».hyperbolicQuadCount`,
  `Papers.«arxiv-0904.0538».tsum_Icc_lt_eq_hyperbolicQuadCount`.

## Source correspondence

Cites `main.tex` (`arXiv:0904.0538v1`, Appendix `\label{app}`):
* Equation `(A.3)` (`\label{dreib}`): `cesaroWeightKernel` and
  `exists_pos_cesaroWeightKernel_bounds`.
* Equation `(A.6)` (`\label{dreid}`): `completeTailWeight`, `hyperbolicQuadFinset`, and
  `hyperbolicQuadCount`.

## Formalization notes

None in this module (see `AppendixIntegrals.lean` for `(A.4)`).
-/

public section

namespace Papers.arxiv_0904_0538

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### 1. Cesàro weight kernel `(A.3)` -/

/-- The Cesàro appendix weight kernel `∫ x in y..(y ^ (1 / γ)), x ^ (-(γ / (1 - γ)))`. -/
noncomputable def cesaroWeightKernel (γ y : ℝ) : ℝ :=
  ∫ x in y..(y ^ (1 / γ)), x ^ (-(γ / (1 - γ)))

/-- Definitional unfolding of `cesaroWeightKernel` as a function of `y`. -/
theorem cesaroWeightKernel_def (γ : ℝ) :
    cesaroWeightKernel γ = fun y ↦ ∫ x in y..(y ^ (1 / γ)), x ^ (-(γ / (1 - γ))) := by
  rfl

/-- Pointwise evaluation formula for `cesaroWeightKernel`. -/
theorem cesaroWeightKernel_apply (γ y : ℝ) :
    cesaroWeightKernel γ y = ∫ x in y..(y ^ (1 / γ)), x ^ (-(γ / (1 - γ))) := by
  rfl

/-- At `y = 1`, `cesaroWeightKernel` vanishes because both integration endpoints equal `1`. -/
@[simp, grind =]
theorem cesaroWeightKernel_eq_zero_of_one (γ : ℝ) : cesaroWeightKernel γ 1 = 0 := by
  simp [cesaroWeightKernel_apply]

/-- For `0 < γ < 1` and `1 ≤ y`, `cesaroWeightKernel γ y` is nonnegative. -/
theorem cesaroWeightKernel_nonneg {γ y : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hy : 1 ≤ y) :
    0 ≤ cesaroWeightKernel γ y := by
  rw [cesaroWeightKernel_apply]
  have hle : y ≤ y ^ (1 / γ) := by
    conv_lhs => rw [← Real.rpow_one y]
    exact Real.rpow_le_rpow_of_exponent_le hy (one_le_one_div hγ0 hγ1.le)
  exact intervalIntegral.integral_nonneg hle fun x hx ↦
    Real.rpow_nonneg (by linarith [hx.1]) _

/-- Closed-form evaluation of `cesaroWeightKernel γ y` for `0 < γ < 1`, `γ ≠ 1 / 2`, and
`1 ≤ y`. -/
theorem cesaroWeightKernel_eq_of_ne_half {γ y : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hγh : γ ≠ 1 / 2)
    (hy : 1 ≤ y) :
    cesaroWeightKernel γ y =
      ((1 - γ) / (1 - 2 * γ)) *
        (y ^ ((1 - 2 * γ) / (γ * (1 - γ))) - y ^ ((1 - 2 * γ) / (1 - γ))) := by
  rw [cesaroWeightKernel_apply]
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy
  have hγ_ne : γ ≠ 0 := hγ0.ne'
  have h1γ_ne : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ1.ne'
  have h2γ_ne : 1 - 2 * γ ≠ 0 := fun h ↦ hγh (by linarith)
  have hle : y ≤ y ^ (1 / γ) := by
    conv_lhs => rw [← Real.rpow_one y]
    exact Real.rpow_le_rpow_of_exponent_le hy (one_le_one_div hγ0 hγ1.le)
  have hr_ne : -(γ / (1 - γ)) ≠ -1 := by
    intro h; apply h2γ_ne
    have h' : γ / (1 - γ) = 1 := by linarith
    rw [div_eq_one_iff_eq h1γ_ne] at h'; linarith
  have h0 : (0 : ℝ) ∉ Set.uIcc y (y ^ (1 / γ)) := by
    rw [Set.uIcc_of_le hle]; intro hx; linarith [hx.1]
  rw [integral_rpow (Or.inr ⟨hr_ne, h0⟩),
    show -(γ / (1 - γ)) + 1 = (1 - 2 * γ) / (1 - γ) by field_simp; ring,
    ← Real.rpow_mul hy0.le,
    show (1 / γ) * ((1 - 2 * γ) / (1 - γ)) = (1 - 2 * γ) / (γ * (1 - γ)) by field_simp]
  field_simp

/-- Closed-form evaluation of `cesaroWeightKernel (1 / 2) y` for `1 ≤ y`: equals `Real.log y`. -/
theorem cesaroWeightKernel_half_eq {y : ℝ} (hy : 1 ≤ y) :
    cesaroWeightKernel (1 / 2) y = Real.log y := by
  rw [cesaroWeightKernel_apply]
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy
  have hpow : y ^ (1 / (1 / 2 : ℝ)) = y ^ 2 := by norm_num
  have hexp : -((1 / 2 : ℝ) / (1 - 1 / 2)) = -1 := by norm_num
  simp_rw [hpow, hexp, Real.rpow_neg_one]
  rw [integral_inv_of_pos hy0 (by positivity), pow_two, mul_div_cancel_right₀ _ hy0.ne']

/-- For `0 < γ < 1`, `cesaroWeightKernel γ` is continuous on `[1, ∞)`. -/
theorem continuousOn_cesaroWeightKernel {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ContinuousOn (cesaroWeightKernel γ) (Set.Ici 1) := by
  by_cases hγh : γ = 1 / 2
  · subst hγh
    refine (Real.continuousOn_log.mono fun y hy ↦ ?_).congr fun y hy ↦
      cesaroWeightKernel_half_eq hy
    exact (lt_of_lt_of_le zero_lt_one hy).ne'
  · refine (continuousOn_const.mul ((continuousOn_id.rpow_const fun y hy ↦
      Or.inl (lt_of_lt_of_le zero_lt_one hy).ne').sub
      (continuousOn_id.rpow_const fun y hy ↦
        Or.inl (lt_of_lt_of_le zero_lt_one hy).ne'))).congr fun y hy ↦
      cesaroWeightKernel_eq_of_ne_half hγ0 hγ1 hγh hy

/-- Upper bound for `cesaroWeightKernel γ y` when `0 < γ < 1 / 2` and `1 ≤ y`. -/
theorem cesaroWeightKernel_le_of_lt_half {γ y : ℝ} (hγ0 : 0 < γ) (hγh : γ < 1 / 2) (hy : 1 ≤ y) :
    cesaroWeightKernel γ y ≤ ((1 - γ) / (1 - 2 * γ)) * y ^ ((1 - 2 * γ) / (γ * (1 - γ))) := by
  rw [cesaroWeightKernel_eq_of_ne_half hγ0 (by linarith) hγh.ne hy]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (Real.rpow_nonneg (by linarith) _))
    (div_nonneg (by linarith) (by linarith))

/-- Upper bound for `cesaroWeightKernel γ y` when `1 / 2 < γ < 1` and `1 ≤ y`. -/
theorem cesaroWeightKernel_le_of_gt_half {γ y : ℝ} (hγh : 1 / 2 < γ) (hγ1 : γ < 1) (hy : 1 ≤ y) :
    cesaroWeightKernel γ y ≤ ((1 - γ) / (2 * γ - 1)) * y ^ ((1 - 2 * γ) / (1 - γ)) := by
  rw [cesaroWeightKernel_eq_of_ne_half (by linarith) hγ1 hγh.ne' hy]
  have hrew : ((1 - γ) / (1 - 2 * γ)) *
      (y ^ ((1 - 2 * γ) / (γ * (1 - γ))) - y ^ ((1 - 2 * γ) / (1 - γ))) =
      ((1 - γ) / (2 * γ - 1)) *
        (y ^ ((1 - 2 * γ) / (1 - γ)) - y ^ ((1 - 2 * γ) / (γ * (1 - γ)))) := by
    rw [show (1 - 2 * γ) = -(2 * γ - 1) by ring, div_neg]; ring
  rw [hrew]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (Real.rpow_nonneg (by linarith) _))
    (div_nonneg (by linarith) (by linarith))

private lemma pos_lower_rpow_sub {y p q : ℝ} (hy : 2 ≤ y) (hd : 0 < p - q) :
    (1 - (2 : ℝ) ^ (-(p - q))) * y ^ p ≤ y ^ p - y ^ q := by
  have hy0 : 0 < y := by linarith
  have hy_pow : y ^ (-(p - q)) ≤ (2 : ℝ) ^ (-(p - q)) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hy (by linarith)
  have hmul : y ^ p * y ^ (-(p - q)) = y ^ q := by
    rw [← Real.rpow_add hy0, show p + -(p - q) = q by ring]
  nlinarith [mul_le_mul_of_nonneg_left hy_pow (Real.rpow_nonneg hy0.le p)]

/-- Two-sided positive bounds for `cesaroWeightKernel γ y` when `0 < γ < 1 / 2` and `2 ≤ y`. -/
theorem exists_pos_cesaroWeightKernel_bounds_lt_half {γ : ℝ} (hγ0 : 0 < γ) (hγh : γ < 1 / 2) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ y : ℝ, 2 ≤ y →
      c₁ * y ^ ((1 - 2 * γ) / (γ * (1 - γ))) ≤ cesaroWeightKernel γ y ∧
        cesaroWeightKernel γ y ≤ c₂ * y ^ ((1 - 2 * γ) / (γ * (1 - γ))) := by
  let p : ℝ := (1 - 2 * γ) / (γ * (1 - γ))
  let q : ℝ := (1 - 2 * γ) / (1 - γ)
  let c : ℝ := (1 - γ) / (1 - 2 * γ)
  have hd : 0 < p - q := by
    have h1γ_ne : 1 - γ ≠ 0 := by linarith
    have : p - q = (1 - 2 * γ) / γ := by dsimp [p, q]; field_simp
    rw [this]; exact div_pos (by linarith) hγ0
  have h2 : (2 : ℝ) ^ (-(p - q)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hc : 0 < c := div_pos (by linarith) (by linarith)
  refine ⟨c * (1 - (2 : ℝ) ^ (-(p - q))), c, mul_pos hc (sub_pos.mpr h2), ?_, fun y hy ↦ ?_⟩
  · nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(p - q))]
  · refine ⟨?_, cesaroWeightKernel_le_of_lt_half hγ0 hγh (by linarith)⟩
    rw [cesaroWeightKernel_eq_of_ne_half hγ0 (by linarith) hγh.ne (by linarith), mul_assoc]
    exact mul_le_mul_of_nonneg_left (pos_lower_rpow_sub hy hd) hc.le

/-- Two-sided positive bounds for `cesaroWeightKernel γ y` when `1 / 2 < γ < 1` and `2 ≤ y`. -/
theorem exists_pos_cesaroWeightKernel_bounds_gt_half {γ : ℝ} (hγh : 1 / 2 < γ) (hγ1 : γ < 1) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ y : ℝ, 2 ≤ y →
      c₁ * y ^ ((1 - 2 * γ) / (1 - γ)) ≤ cesaroWeightKernel γ y ∧
        cesaroWeightKernel γ y ≤ c₂ * y ^ ((1 - 2 * γ) / (1 - γ)) := by
  let p : ℝ := (1 - 2 * γ) / (γ * (1 - γ))
  let q : ℝ := (1 - 2 * γ) / (1 - γ)
  let c : ℝ := (1 - γ) / (2 * γ - 1)
  have hd : 0 < q - p := by
    have : q - p = (2 * γ - 1) / γ := by dsimp [p, q]; field_simp; ring
    rw [this]; exact div_pos (by linarith) (by linarith)
  have h2 : (2 : ℝ) ^ (-(q - p)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hc : 0 < c := div_pos (by linarith) (by linarith)
  refine ⟨c * (1 - (2 : ℝ) ^ (-(q - p))), c, mul_pos hc (sub_pos.mpr h2), ?_, fun y hy ↦ ?_⟩
  · nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(q - p))]
  · refine ⟨?_, cesaroWeightKernel_le_of_gt_half hγh hγ1 (by linarith)⟩
    rw [cesaroWeightKernel_eq_of_ne_half (by linarith) hγ1 hγh.ne' (by linarith)]
    have hrew : ((1 - γ) / (1 - 2 * γ)) * (y ^ p - y ^ q) = c * (y ^ q - y ^ p) := by
      dsimp [c]; rw [show (1 - 2 * γ) = -(2 * γ - 1) by ring, div_neg]; ring
    rw [hrew, mul_assoc]
    exact mul_le_mul_of_nonneg_left (pos_lower_rpow_sub hy hd) hc.le

/-- Unified two-sided positive bounds for `cesaroWeightKernel γ y` across all three regimes of
`0 < γ < 1` on `2 ≤ y`. -/
theorem exists_pos_cesaroWeightKernel_bounds {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ y : ℝ, 2 ≤ y →
      (c₁ * if γ < 1 / 2 then y ^ ((1 - 2 * γ) / (γ * (1 - γ)))
            else if γ = 1 / 2 then Real.log y else y ^ ((1 - 2 * γ) / (1 - γ))) ≤
        cesaroWeightKernel γ y ∧
      cesaroWeightKernel γ y ≤
        c₂ * if γ < 1 / 2 then y ^ ((1 - 2 * γ) / (γ * (1 - γ)))
            else if γ = 1 / 2 then Real.log y else y ^ ((1 - 2 * γ) / (1 - γ)) := by
  rcases lt_trichotomy γ (1 / 2) with hlt | rfl | hgt
  · obtain ⟨c₁, c₂, hc₁, hc₁₂, h⟩ := exists_pos_cesaroWeightKernel_bounds_lt_half hγ0 hlt
    exact ⟨c₁, c₂, hc₁, hc₁₂, fun y hy ↦ by
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hlt hnot]; exact h y hy⟩
  · refine ⟨1, 1, zero_lt_one, le_rfl, fun y hy ↦ ?_⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_mul, cesaroWeightKernel_half_eq (by linarith)]
    exact ⟨le_rfl, le_rfl⟩
  · obtain ⟨c₁, c₂, hc₁, hc₁₂, h⟩ := exists_pos_cesaroWeightKernel_bounds_gt_half hgt hγ1
    exact ⟨c₁, c₂, hc₁, hc₁₂, fun y hy ↦ by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hgt.le),
        ite_eq_right_iff.mpr fun h ↦ absurd h hgt.ne']; exact h y hy⟩

private lemma rpow_mul_kernel_basis {γ z : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hz : 0 < z) :
    z ^ (γ / (1 - γ)) *
        (if γ < 1 / 2 then z ^ ((1 - 2 * γ) / (γ * (1 - γ)))
         else if γ = 1 / 2 then Real.log z else z ^ ((1 - 2 * γ) / (1 - γ))) =
      if γ < 1 / 2 then z ^ ((1 - γ) / γ)
      else if γ = 1 / 2 then z * Real.log z else z := by
  have h1γ : 1 - γ ≠ 0 := by linarith
  have hγ : γ ≠ 0 := hγ0.ne'
  rcases lt_trichotomy γ (1 / 2) with hlt | rfl | hgt
  · simp only [hlt, ↓reduceIte]; rw [← Real.rpow_add hz]; congr 1; field_simp; ring
  · norm_num [Real.rpow_one]
  · simp only [not_lt.mpr hgt.le, hgt.ne', ↓reduceIte]
    rw [← Real.rpow_add hz, show γ / (1 - γ) + (1 - 2 * γ) / (1 - γ) = 1 by field_simp; ring,
      Real.rpow_one]

/-- Upper bound for `z ^ (γ / (1 - γ)) * cesaroWeightKernel γ z` on `1 ≤ z`. -/
theorem rpow_mul_cesaroWeightKernel_le {γ z : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hz : 1 ≤ z) :
    z ^ (γ / (1 - γ)) * cesaroWeightKernel γ z ≤
      if γ < 1 / 2 then ((1 - γ) / (1 - 2 * γ)) * z ^ ((1 - γ) / γ)
      else if γ = 1 / 2 then z * Real.log z
      else ((1 - γ) / (2 * γ - 1)) * z := by
  have hz0 : 0 < z := lt_of_lt_of_le zero_lt_one hz
  have hz_nn : 0 ≤ z ^ (γ / (1 - γ)) := Real.rpow_nonneg hz0.le _
  rcases lt_trichotomy γ (1 / 2) with hlt | rfl | hgt
  · simp only [hlt, ↓reduceIte]
    calc
      z ^ (γ / (1 - γ)) * cesaroWeightKernel γ z
        ≤ z ^ (γ / (1 - γ)) * (((1 - γ) / (1 - 2 * γ)) * z ^ ((1 - 2 * γ) / (γ * (1 - γ)))) :=
          mul_le_mul_of_nonneg_left (cesaroWeightKernel_le_of_lt_half hγ0 hlt hz) hz_nn
      _ = ((1 - γ) / (1 - 2 * γ)) * (z ^ (γ / (1 - γ)) * z ^ ((1 - 2 * γ) / (γ * (1 - γ)))) := by
          ring
      _ = ((1 - γ) / (1 - 2 * γ)) * z ^ ((1 - γ) / γ) := by
          have hb := rpow_mul_kernel_basis hγ0 hγ1 hz0
          simp only [hlt, ↓reduceIte] at hb; rw [hb]
  · norm_num [cesaroWeightKernel_half_eq hz, Real.rpow_one]
  · simp only [not_lt.mpr hgt.le, hgt.ne', ↓reduceIte]
    calc
      z ^ (γ / (1 - γ)) * cesaroWeightKernel γ z
        ≤ z ^ (γ / (1 - γ)) * (((1 - γ) / (2 * γ - 1)) * z ^ ((1 - 2 * γ) / (1 - γ))) :=
          mul_le_mul_of_nonneg_left (cesaroWeightKernel_le_of_gt_half hgt hγ1 hz) hz_nn
      _ = ((1 - γ) / (2 * γ - 1)) * (z ^ (γ / (1 - γ)) * z ^ ((1 - 2 * γ) / (1 - γ))) := by ring
      _ = ((1 - γ) / (2 * γ - 1)) * z := by
          have hb := rpow_mul_kernel_basis hγ0 hγ1 hz0
          simp only [not_lt.mpr hgt.le, hgt.ne', ↓reduceIte] at hb; rw [hb]

/-- Positive lower bound for `z ^ (γ / (1 - γ)) * cesaroWeightKernel γ z` on `2 ≤ z`. -/
theorem exists_pos_le_rpow_mul_cesaroWeightKernel {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ c > 0, ∀ z : ℝ, 2 ≤ z →
      (c * if γ < 1 / 2 then z ^ ((1 - γ) / γ)
           else if γ = 1 / 2 then z * Real.log z else z) ≤
        z ^ (γ / (1 - γ)) * cesaroWeightKernel γ z := by
  obtain ⟨c₁, _, hc₁, _, hkern⟩ := exists_pos_cesaroWeightKernel_bounds hγ0 hγ1
  refine ⟨c₁, hc₁, fun z hz ↦ ?_⟩
  have hz0 : 0 < z := by linarith
  rw [← rpow_mul_kernel_basis hγ0 hγ1 hz0, ← mul_assoc, mul_comm c₁, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hkern z hz).1 (Real.rpow_nonneg hz0.le _)

/-- Unified one-parameter appendix factor covering both `0 < γ < 1` and `γ = 1`. -/
noncomputable def cesaroUnitFactor (γ z : ℝ) : ℝ :=
  if γ < 1 then (1 / (1 - γ)) * z ^ (γ / (1 - γ)) * cesaroWeightKernel γ z else z - 1

/-- Definitional unfolding of `cesaroUnitFactor`. -/
theorem cesaroUnitFactor_def (γ z : ℝ) :
    cesaroUnitFactor γ z =
      if γ < 1 then (1 / (1 - γ)) * z ^ (γ / (1 - γ)) * cesaroWeightKernel γ z else z - 1 := by
  rfl

/-- Asymptotic basis function matching `cesaroUnitFactor γ z` for `0 < γ ≤ 1`. -/
noncomputable def cesaroKernelBasis (γ z : ℝ) : ℝ :=
  if γ < 1 / 2 then z ^ (1 / γ - 1)
  else if γ = 1 / 2 then z * Real.log z
  else z

/-- Definitional unfolding of `cesaroKernelBasis`. -/
theorem cesaroKernelBasis_def (γ z : ℝ) :
    cesaroKernelBasis γ z =
      if γ < 1 / 2 then z ^ (1 / γ - 1)
      else if γ = 1 / 2 then z * Real.log z
      else z := by
  rfl

/-- Nonnegativity of `cesaroUnitFactor γ z` for `0 < γ ≤ 1` and `1 ≤ z`. -/
theorem cesaroUnitFactor_nonneg {γ z : ℝ} (hγ0 : 0 < γ) (hy : 1 ≤ z) :
    0 ≤ cesaroUnitFactor γ z := by
  rw [cesaroUnitFactor_def]
  split_ifs with hγ1
  · exact mul_nonneg (mul_nonneg (one_div_nonneg.mpr (by linarith))
      (Real.rpow_nonneg (by linarith) _)) (cesaroWeightKernel_nonneg hγ0 hγ1 hy)
  · linarith

/-- Continuity of `z ↦ cesaroUnitFactor γ (max z 1)` on `ℝ` for `0 < γ ≤ 1`. -/
theorem continuous_cesaroUnitFactor_max {γ : ℝ} (hγ0 : 0 < γ) :
    Continuous (fun z : ℝ ↦ cesaroUnitFactor γ (max z 1)) := by
  have hc_on : ContinuousOn (cesaroUnitFactor γ) (Set.Ici 1) := by
    by_cases hγ1 : γ < 1
    · have heq : cesaroUnitFactor γ =
          fun z ↦ (1 / (1 - γ)) * z ^ (γ / (1 - γ)) * cesaroWeightKernel γ z := funext fun z ↦ by
        rw [cesaroUnitFactor_def, ite_eq_left_iff.mpr fun h ↦ absurd hγ1 h]
      rw [heq]
      exact (continuousOn_const.mul (continuousOn_id.rpow_const fun z hz ↦
        Or.inl (lt_of_lt_of_le zero_lt_one hz).ne')).mul
        (continuousOn_cesaroWeightKernel hγ0 hγ1)
    · have heq : cesaroUnitFactor γ = fun z ↦ z - 1 := funext fun z ↦ by
        rw [cesaroUnitFactor_def, ite_eq_right_iff.mpr fun h ↦ absurd h hγ1]
      rw [heq]
      exact continuousOn_id.sub continuousOn_const
  exact hc_on.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ _

/-- Nonnegativity of `cesaroKernelBasis γ z` for `1 ≤ z`. -/
theorem cesaroKernelBasis_nonneg (γ : ℝ) {z : ℝ} (hz : 1 ≤ z) :
    0 ≤ cesaroKernelBasis γ z := by
  rw [cesaroKernelBasis_def]
  split_ifs
  · exact Real.rpow_nonneg (by linarith) _
  · exact mul_nonneg (by linarith) (Real.log_nonneg hz)
  · linarith

/-- Strict positivity of `cesaroKernelBasis γ z` on `2 ≤ z`. -/
theorem cesaroKernelBasis_pos (γ : ℝ) {z : ℝ} (hz : 2 ≤ z) :
    0 < cesaroKernelBasis γ z := by
  rw [cesaroKernelBasis_def]
  split_ifs
  · exact Real.rpow_pos_of_pos (by linarith) _
  · exact mul_pos (by linarith) (Real.log_pos (by linarith))
  · linarith

/-- Continuity of `z ↦ cesaroKernelBasis γ (max z 1)` on `ℝ`. -/
theorem continuous_cesaroKernelBasis_max (γ : ℝ) :
    Continuous (fun z : ℝ ↦ cesaroKernelBasis γ (max z 1)) := by
  have hc_on : ContinuousOn (cesaroKernelBasis γ) (Set.Ici 1) := by
    rw [show cesaroKernelBasis γ = _ from funext (cesaroKernelBasis_def γ)]
    split_ifs
    · exact continuousOn_id.rpow_const fun z hz ↦ Or.inl (lt_of_lt_of_le zero_lt_one hz).ne'
    · exact continuousOn_id.mul (Real.continuousOn_log.mono fun z hz ↦
        (lt_of_lt_of_le zero_lt_one hz).ne')
    · exact continuousOn_id
  exact hc_on.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ _

/-- Monotonicity of `cesaroKernelBasis γ` on `[1, ∞)` for `0 < γ ≤ 1`. -/
theorem cesaroKernelBasis_mono {γ : ℝ} (hγ0 : 0 < γ) :
    MonotoneOn (cesaroKernelBasis γ) (Set.Ici 1) := by
  intro x hx y hy hxy
  have hx1 : 1 ≤ x := hx; have hy1 : 1 ≤ y := hy
  rw [cesaroKernelBasis_def, cesaroKernelBasis_def]
  split_ifs with hlt
  · have hexp : 0 ≤ 1 / γ - 1 := by
      have : 2 < 1 / γ := (lt_div_iff₀ hγ0).mpr (by linarith)
      linarith
    exact Real.rpow_le_rpow (by linarith) hxy hexp
  · exact mul_le_mul hxy (Real.log_le_log (by linarith) hxy) (Real.log_nonneg hx1) (by linarith)
  · exact hxy

/-- Unified global upper bound (`1 ≤ z`) and positive lower bound (`2 ≤ z`) for `cesaroUnitFactor`
in terms of `cesaroKernelBasis` across all `0 < γ ≤ 1`. -/
theorem exists_pos_cesaroUnitFactor_bounds {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      (∀ z : ℝ, 1 ≤ z → cesaroUnitFactor γ z ≤ c₂ * cesaroKernelBasis γ z) ∧
      (∀ z : ℝ, 2 ≤ z → c₁ * cesaroKernelBasis γ z ≤ cesaroUnitFactor γ z) := by
  rcases hγ1.lt_or_eq with hlt1 | rfl
  · have h1γ : 0 < 1 - γ := sub_pos.mpr hlt1
    have hbasis : ∀ z : ℝ, (if γ < 1 / 2 then z ^ ((1 - γ) / γ)
        else if γ = 1 / 2 then z * Real.log z else z) = cesaroKernelBasis γ z := fun z ↦ by
      rw [cesaroKernelBasis_def, show (1 - γ) / γ = 1 / γ - 1 by field_simp [hγ0.ne']]
    obtain ⟨c₀, hc₀, hlo⟩ := exists_pos_le_rpow_mul_cesaroWeightKernel hγ0 hlt1
    let C₀ : ℝ := if γ < 1 / 2 then 1 / (1 - 2 * γ)
      else if γ = 1 / 2 then 2 else 1 / (2 * γ - 1)
    have hC₀ : 0 < C₀ := by
      dsimp [C₀]
      rcases lt_trichotomy γ (1 / 2) with h | rfl | h
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn]; exact div_pos zero_lt_one (by linarith)
      · norm_num
      · rw [ite_eq_right_iff.mpr fun hn ↦ absurd hn (not_lt.mpr h.le),
          ite_eq_right_iff.mpr fun hn ↦ absurd hn h.ne']
        exact div_pos zero_lt_one (by linarith)
    let a₁ : ℝ := (1 / (1 - γ)) * c₀
    have ha₁ : 0 < a₁ := mul_pos (one_div_pos.mpr h1γ) hc₀
    refine ⟨min a₁ C₀, max a₁ C₀, lt_min ha₁ hC₀, (min_le_left _ _).trans (le_max_left _ _),
      fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rw [cesaroUnitFactor_def, ite_eq_left_iff.mpr fun h ↦ absurd hlt1 h, mul_assoc]
      have hup := mul_le_mul_of_nonneg_left (rpow_mul_cesaroWeightKernel_le hγ0 hlt1 hz)
        (one_div_nonneg.mpr h1γ.le)
      have hrhs : (1 / (1 - γ)) * (if γ < 1 / 2 then ((1 - γ) / (1 - 2 * γ)) * z ^ ((1 - γ) / γ)
          else if γ = 1 / 2 then z * Real.log z
          else ((1 - γ) / (2 * γ - 1)) * z) = C₀ * cesaroKernelBasis γ z := by
        rw [← hbasis z]; dsimp [C₀]
        rcases lt_trichotomy γ (1 / 2) with h | rfl | h
        · simp only [h, ↓reduceIte]; field_simp [h1γ.ne']
        · norm_num
        · simp only [not_lt.mpr h.le, h.ne', ↓reduceIte]; field_simp [h1γ.ne']
      exact (hup.trans_eq hrhs).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (cesaroKernelBasis_nonneg γ hz))
    · rw [cesaroUnitFactor_def, ite_eq_left_iff.mpr fun h ↦ absurd hlt1 h, mul_assoc]
      have h1 := mul_le_mul_of_nonneg_left (hlo z hz) (one_div_nonneg.mpr h1γ.le)
      rw [hbasis z, ← mul_assoc] at h1
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (cesaroKernelBasis_nonneg γ (by linarith))).trans h1
  · refine ⟨1 / 2, 1, by norm_num, by norm_num, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · norm_num [cesaroUnitFactor_def, cesaroKernelBasis_def]
    · norm_num [cesaroUnitFactor_def, cesaroKernelBasis_def]
      linarith

/-! ### 2. Five-regime tail weight and hyperbolic quadruple count -/

/-- The five-regime complete-convergence tail weight `W_{α,β}(T)` on `0 < α ≤ β ≤ 1`. -/
noncomputable def completeTailWeight (α β T : ℝ) : ℝ :=
  if α < 1 / 2 then
    if α < β then (max T 0) ^ (1 / α)
    else (max T 0) ^ (1 / α) * cesaroLogPlus T
  else if α = 1 / 2 then
    if β = 1 / 2 then (max T 0) ^ 2 * cesaroLogPlus T ^ 3
    else (max T 0) ^ 2 * cesaroLogPlus T ^ 2
  else (max T 0) ^ 2 * cesaroLogPlus T

/-- Definitional unfolding of `completeTailWeight` as a function of `T`. -/
theorem completeTailWeight_def (α β : ℝ) :
    completeTailWeight α β = fun T ↦
      if α < 1 / 2 then
        if α < β then (max T 0) ^ (1 / α)
        else (max T 0) ^ (1 / α) * cesaroLogPlus T
      else if α = 1 / 2 then
        if β = 1 / 2 then (max T 0) ^ 2 * cesaroLogPlus T ^ 3
        else (max T 0) ^ 2 * cesaroLogPlus T ^ 2
      else (max T 0) ^ 2 * cesaroLogPlus T := by
  rfl

/-- Pointwise evaluation of `completeTailWeight`. -/
theorem completeTailWeight_apply (α β T : ℝ) :
    completeTailWeight α β T =
      if α < 1 / 2 then
        if α < β then (max T 0) ^ (1 / α)
        else (max T 0) ^ (1 / α) * cesaroLogPlus T
      else if α = 1 / 2 then
        if β = 1 / 2 then (max T 0) ^ 2 * cesaroLogPlus T ^ 3
        else (max T 0) ^ 2 * cesaroLogPlus T ^ 2
      else (max T 0) ^ 2 * cesaroLogPlus T := by
  rfl

/-- Regime 1 (`α < 1 / 2` and `α < β`): `completeTailWeight α β T = (max T 0) ^ (1 / α)`. -/
theorem completeTailWeight_lt_half_of_lt {α β : ℝ} (hα : α < 1 / 2) (hαβ : α < β) (T : ℝ) :
    completeTailWeight α β T = (max T 0) ^ (1 / α) := by
  rw [completeTailWeight_apply, ite_eq_left_iff.mpr fun h ↦ absurd hα h,
    ite_eq_left_iff.mpr fun h ↦ absurd hαβ h]

/-- Regime 2 (`α < 1 / 2` and `α = β`): `(max T 0) ^ (1 / α) * cesaroLogPlus T`. -/
theorem completeTailWeight_lt_half_of_eq {α : ℝ} (hα : α < 1 / 2) (T : ℝ) :
    completeTailWeight α α T = (max T 0) ^ (1 / α) * cesaroLogPlus T := by
  rw [completeTailWeight_apply, ite_eq_left_iff.mpr fun h ↦ absurd hα h,
    ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _)]

/-- Regime 3 (`α = 1 / 2` and `β = 1 / 2`): `(max T 0) ^ 2 * cesaroLogPlus T ^ 3`. -/
theorem completeTailWeight_half_half (T : ℝ) :
    completeTailWeight (1 / 2) (1 / 2) T = (max T 0) ^ 2 * cesaroLogPlus T ^ 3 := by
  norm_num [completeTailWeight_apply]

/-- Regime 4 (`α = 1 / 2` and `1 / 2 < β`): `(max T 0) ^ 2 * cesaroLogPlus T ^ 2`. -/
theorem completeTailWeight_half_gt {β : ℝ} (hβ : 1 / 2 < β) (T : ℝ) :
    completeTailWeight (1 / 2) β T = (max T 0) ^ 2 * cesaroLogPlus T ^ 2 := by
  rw [completeTailWeight_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_right_iff.mpr fun h ↦ absurd h hβ.ne']

/-- Regime 5 (`1 / 2 < α`): `(max T 0) ^ 2 * cesaroLogPlus T`. -/
theorem completeTailWeight_gt_half {α : ℝ} (hα : 1 / 2 < α) (β T : ℝ) :
    completeTailWeight α β T = (max T 0) ^ 2 * cesaroLogPlus T := by
  rw [completeTailWeight_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hα.le),
    ite_eq_right_iff.mpr fun h ↦ absurd h hα.ne']

/-- `completeTailWeight α β T` is always nonnegative. -/
theorem completeTailWeight_nonneg (α β T : ℝ) : 0 ≤ completeTailWeight α β T := by
  rw [completeTailWeight_apply]
  have hm : 0 ≤ max T 0 := le_max_right _ _
  have hl : 0 ≤ cesaroLogPlus T := cesaroLogPlus_nonneg T
  split_ifs <;> positivity

/-- For `T > 0`, `completeTailWeight α β T` is strictly positive. -/
theorem completeTailWeight_pos (α β : ℝ) {T : ℝ} (hT : 0 < T) :
    0 < completeTailWeight α β T := by
  rw [completeTailWeight_apply, max_eq_left hT.le]
  have hl : 0 < cesaroLogPlus T := cesaroLogPlus_pos T
  split_ifs <;> positivity

/-- For `α > 0` and `1 ≤ T`, `1 ≤ completeTailWeight α β T`. -/
theorem one_le_completeTailWeight {α : ℝ} (hα : 0 < α) (β : ℝ) {T : ℝ} (hT : 1 ≤ T) :
    1 ≤ completeTailWeight α β T := by
  rw [completeTailWeight_apply, max_eq_left (zero_le_one.trans hT)]
  have hr : 1 ≤ T ^ (1 / α) := Real.one_le_rpow hT (one_div_nonneg.mpr hα.le)
  have hsq : 1 ≤ T ^ 2 := one_le_pow₀ hT
  have hl : 1 ≤ cesaroLogPlus T := one_le_cesaroLogPlus T
  split_ifs
  · exact hr
  · exact one_le_mul_of_one_le_of_one_le hr hl
  · exact one_le_mul_of_one_le_of_one_le hsq (one_le_pow₀ hl)
  · exact one_le_mul_of_one_le_of_one_le hsq (one_le_pow₀ hl)
  · exact one_le_mul_of_one_le_of_one_le hsq hl

/-- For `α > 0` and `T ≤ 0`, `completeTailWeight α β T = 0`. -/
theorem completeTailWeight_eq_zero_of_nonpos {α : ℝ} (hα : 0 < α) (β : ℝ) {T : ℝ} (hT : T ≤ 0) :
    completeTailWeight α β T = 0 := by
  rw [completeTailWeight_apply, max_eq_right hT]
  have h1α : 1 / α ≠ 0 := (one_div_pos.mpr hα).ne'
  split_ifs
  · exact Real.zero_rpow h1α
  · rw [Real.zero_rpow h1α, zero_mul]
  · simp
  · simp
  · simp

/-- For `α > 0`, `completeTailWeight α β` is nondecreasing on `[0, ∞)`. -/
theorem completeTailWeight_mono {α : ℝ} (hα : 0 < α) (β : ℝ) :
    MonotoneOn (completeTailWeight α β) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := Set.mem_Ici.mp hx
  have hy0 : 0 ≤ y := Set.mem_Ici.mp hy
  rw [completeTailWeight_apply, completeTailWeight_apply, max_eq_left hx0, max_eq_left hy0]
  have hl : cesaroLogPlus x ≤ cesaroLogPlus y := cesaroLogPlus_le_cesaroLogPlus hx0 hxy
  have hl_nn : 0 ≤ cesaroLogPlus x := cesaroLogPlus_nonneg x
  have hr : x ^ (1 / α) ≤ y ^ (1 / α) := Real.rpow_le_rpow hx0 hxy (one_div_nonneg.mpr hα.le)
  have hsq : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx0 hxy 2
  split_ifs
  · exact hr
  · exact mul_le_mul hr hl hl_nn (Real.rpow_nonneg hy0 _)
  · exact mul_le_mul hsq (pow_le_pow_left₀ hl_nn hl 3) (pow_nonneg hl_nn 3) (sq_nonneg y)
  · exact mul_le_mul hsq (pow_le_pow_left₀ hl_nn hl 2) (sq_nonneg _) (sq_nonneg y)
  · exact mul_le_mul hsq hl hl_nn (sq_nonneg y)

private lemma cesaroLogPlus_pow_mul_le {k : ℕ} (hk : k ≤ 3) {c T : ℝ} (hc : 0 ≤ c) (hT : 0 ≤ T) :
    cesaroLogPlus (c * T) ^ k ≤ (cesaroLogPlus c + 1) ^ 3 * cesaroLogPlus T ^ k := by
  have hL1 : 1 ≤ cesaroLogPlus c + 1 := by linarith [one_le_cesaroLogPlus c]
  have hl : cesaroLogPlus (c * T) ^ k ≤ ((cesaroLogPlus c + 1) * cesaroLogPlus T) ^ k :=
    pow_le_pow_left₀ (cesaroLogPlus_nonneg _) (cesaroLogPlus_const_mul_le hc hT) k
  rw [mul_pow] at hl
  exact hl.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 hk)
    (pow_nonneg (cesaroLogPlus_nonneg T) k))

/-- Multiplicative rescaling upper bound for `completeTailWeight` when `c ≥ 1` and `T ≥ 0`. -/
theorem completeTailWeight_mul_le (α β : ℝ) {c T : ℝ} (hc : 1 ≤ c) (hT : 0 ≤ T) :
    completeTailWeight α β (c * T) ≤
      max (c ^ (1 / α)) (c ^ 2) * (cesaroLogPlus c + 1) ^ 3 * completeTailWeight α β T := by
  have hc0 : 0 ≤ c := by linarith
  have hL3 : (1 : ℝ) ≤ (cesaroLogPlus c + 1) ^ 3 :=
    one_le_pow₀ (by linarith [one_le_cesaroLogPlus c])
  have hc_pow : c ^ (1 / α) ≤ max (c ^ (1 / α)) (c ^ 2) := le_max_left _ _
  have hc_sq : c ^ 2 ≤ max (c ^ (1 / α)) (c ^ 2) := le_max_right _ _
  have hM_nn : 0 ≤ max (c ^ (1 / α)) (c ^ 2) := le_trans (sq_nonneg c) hc_sq
  have hl_step : ∀ k : ℕ, k ≤ 3 → (c * T) ^ 2 * cesaroLogPlus (c * T) ^ k ≤
      max (c ^ (1 / α)) (c ^ 2) * (cesaroLogPlus c + 1) ^ 3 * (T ^ 2 * cesaroLogPlus T ^ k) := by
    intro k hk
    have hlk := cesaroLogPlus_pow_mul_le hk hc0 hT
    have h1 : c ^ 2 * (cesaroLogPlus c + 1) ^ 3 ≤
        max (c ^ (1 / α)) (c ^ 2) * (cesaroLogPlus c + 1) ^ 3 :=
      mul_le_mul_of_nonneg_right hc_sq (by positivity)
    calc
      (c * T) ^ 2 * cesaroLogPlus (c * T) ^ k
        ≤ c ^ 2 * T ^ 2 * ((cesaroLogPlus c + 1) ^ 3 * cesaroLogPlus T ^ k) := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_left hlk (by positivity)
      _ = (c ^ 2 * (cesaroLogPlus c + 1) ^ 3) * (T ^ 2 * cesaroLogPlus T ^ k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1
          (mul_nonneg (sq_nonneg T) (pow_nonneg (cesaroLogPlus_nonneg T) k))
  rw [completeTailWeight_apply, completeTailWeight_apply, max_eq_left (mul_nonneg hc0 hT),
    max_eq_left hT]
  split_ifs
  · rw [Real.mul_rpow hc0 hT]
    simpa [mul_assoc, mul_one] using mul_le_mul_of_nonneg_right
      (mul_le_mul hc_pow hL3 zero_le_one hM_nn) (Real.rpow_nonneg hT _)
  · rw [Real.mul_rpow hc0 hT]
    have hl1 := cesaroLogPlus_pow_mul_le (k := 1) (by norm_num) hc0 hT
    simp only [pow_one] at hl1
    calc
      c ^ (1 / α) * T ^ (1 / α) * cesaroLogPlus (c * T)
        ≤ c ^ (1 / α) * T ^ (1 / α) * ((cesaroLogPlus c + 1) ^ 3 * cesaroLogPlus T) :=
          mul_le_mul_of_nonneg_left hl1
            (mul_nonneg (Real.rpow_nonneg hc0 _) (Real.rpow_nonneg hT _))
      _ = (c ^ (1 / α) * (cesaroLogPlus c + 1) ^ 3) * (T ^ (1 / α) * cesaroLogPlus T) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc_pow (by positivity))
          (mul_nonneg (Real.rpow_nonneg hT _) (cesaroLogPlus_nonneg T))
  · exact hl_step 3 (by norm_num)
  · simpa only [pow_two] using hl_step 2 (by norm_num)
  · simpa only [pow_one] using hl_step 1 (by norm_num)

/-- Dyadic rescaling bound for `completeTailWeight`: for `r : ℕ` and `0 ≤ T`,
`completeTailWeight α β (2 ^ r * T)` grows at most like `(2 ^ max (1 / α) 2) ^ r * (r + 2) ^ 3`. -/
theorem completeTailWeight_two_pow_mul_le (α β : ℝ) (r : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    completeTailWeight α β ((2 : ℝ) ^ r * T) ≤
      ((2 : ℝ) ^ max (1 / α) 2) ^ r * ((r : ℝ) + 2) ^ 3 * completeTailWeight α β T := by
  let c : ℝ := (2 : ℝ) ^ r
  have hc : 1 ≤ c := one_le_pow₀ (by norm_num)
  have hmax : max (c ^ (1 / α)) (c ^ 2) ≤ ((2 : ℝ) ^ max (1 / α) 2) ^ r := by
    have h1 : c ^ (1 / α) ≤ c ^ max (1 / α) 2 :=
      Real.rpow_le_rpow_of_exponent_le hc (le_max_left _ _)
    have h2 : c ^ 2 ≤ c ^ max (1 / α) 2 := by
      rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hc (le_max_right _ _)
    have heq : c ^ max (1 / α) 2 = ((2 : ℝ) ^ max (1 / α) 2) ^ r := by
      dsimp [c]
      rw [← Real.rpow_natCast 2 r, ← Real.rpow_mul two_pos.le, mul_comm (r : ℝ),
        Real.rpow_mul two_pos.le, Real.rpow_natCast]
    exact heq ▸ max_le h1 h2
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlogc : cesaroLogPlus c + 1 ≤ (r : ℝ) + 2 := by
    dsimp [c]; rw [cesaroLogPlus_def, Real.log_pow]
    have hr_nn : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hrl : (r : ℝ) * Real.log 2 ≤ r := mul_le_of_le_one_right hr_nn hlog2
    linarith [max_le (hrl.trans (by linarith)) (by linarith : (1 : ℝ) ≤ (r : ℝ) + 1)]
  refine (completeTailWeight_mul_le α β hc hT).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hmax (pow_le_pow_left₀ (by linarith [cesaroLogPlus_nonneg c]) hlogc 3)
      (pow_nonneg (by linarith [cesaroLogPlus_nonneg c]) 3) (by positivity))
    (completeTailWeight_nonneg α β T))

/-- `completeTailWeight α β` is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_completeTailWeight (α β : ℝ) : Measurable (completeTailWeight α β) := by
  rw [completeTailWeight_def]
  split_ifs <;> fun_prop

/-- Finite set of positive lattice quadruples `(k, l, m, n)` satisfying `1 ≤ k ≤ m`, `1 ≤ l ≤ n`,
and `m ^ α * n ^ β * k ^ (1 - α) * l ^ (1 - β) < T`. -/
noncomputable def hyperbolicQuadFinset (α β T : ℝ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  let M : ℕ := ⌊(max T 0) ^ (1 / α)⌋₊
  let N : ℕ := ⌊(max T 0) ^ (1 / β)⌋₊
  ((Finset.Icc 1 M) ×ˢ ((Finset.Icc 1 N) ×ˢ ((Finset.Icc 1 M) ×ˢ Finset.Icc 1 N))).filter
    fun p ↦ p.1 ≤ p.2.2.1 ∧ p.2.1 ≤ p.2.2.2 ∧
      (p.2.2.1 : ℝ) ^ α * (p.2.2.2 : ℝ) ^ β * (p.1 : ℝ) ^ (1 - α) * (p.2.1 : ℝ) ^ (1 - β) < T

/-- Definitional unfolding of `hyperbolicQuadFinset`. -/
theorem hyperbolicQuadFinset_def (α β T : ℝ) :
    hyperbolicQuadFinset α β T =
      let M : ℕ := ⌊(max T 0) ^ (1 / α)⌋₊
      let N : ℕ := ⌊(max T 0) ^ (1 / β)⌋₊
      ((Finset.Icc 1 M) ×ˢ ((Finset.Icc 1 N) ×ˢ ((Finset.Icc 1 M) ×ˢ Finset.Icc 1 N))).filter
        fun p ↦ p.1 ≤ p.2.2.1 ∧ p.2.1 ≤ p.2.2.2 ∧
          (p.2.2.1 : ℝ) ^ α * (p.2.2.2 : ℝ) ^ β * (p.1 : ℝ) ^ (1 - α) *
            (p.2.1 : ℝ) ^ (1 - β) < T := by
  rfl

/-- Coordinate lower bounds for the hyperbolic product `u ^ (1 - α) * v ^ (1 - β) * x ^ α * y ^ β`
when `0 < α ≤ 1`, `0 < β ≤ 1`, `1 ≤ u ≤ x`, and `1 ≤ v ≤ y`. -/
theorem rpow_quad_bounds {α β u v x y : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hu1 : 1 ≤ u) (hux : u ≤ x) (hv1 : 1 ≤ v) (hvy : v ≤ y) :
    1 ≤ u ^ (1 - α) * v ^ (1 - β) * x ^ α * y ^ β ∧
      x ^ α ≤ u ^ (1 - α) * v ^ (1 - β) * x ^ α * y ^ β ∧
      y ^ β ≤ u ^ (1 - α) * v ^ (1 - β) * x ^ α * y ^ β := by
  have hu_ge : 1 ≤ u ^ (1 - α) := Real.one_le_rpow hu1 (sub_nonneg.mpr hα1)
  have hv_ge : 1 ≤ v ^ (1 - β) := Real.one_le_rpow hv1 (sub_nonneg.mpr hβ1)
  have hx_ge : 1 ≤ x ^ α := Real.one_le_rpow (hu1.trans hux) hα0.le
  have hy_ge : 1 ≤ y ^ β := Real.one_le_rpow (hv1.trans hvy) hβ0.le
  have h1 : 1 ≤ u ^ (1 - α) * v ^ (1 - β) * x ^ α * y ^ β :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hu_ge hv_ge) hx_ge) hy_ge
  have hx_le : x ^ α ≤ u ^ (1 - α) * v ^ (1 - β) * x ^ α * y ^ β := by
    have ha : x ^ α ≤ u ^ (1 - α) * x ^ α := le_mul_of_one_le_left (by positivity) hu_ge
    have hb : u ^ (1 - α) * x ^ α ≤ u ^ (1 - α) * v ^ (1 - β) * x ^ α := by
      have hc : x ^ α ≤ v ^ (1 - β) * x ^ α :=
        le_mul_of_one_le_left (Real.rpow_nonneg (by linarith) _) hv_ge
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg (by linarith) _)
    exact (ha.trans hb).trans (le_mul_of_one_le_right (by positivity) hy_ge)
  have hy_le : y ^ β ≤ u ^ (1 - α) * v ^ (1 - β) * x ^ α * y ^ β :=
    le_mul_of_one_le_left (by positivity)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hu_ge hv_ge) hx_ge)
  exact ⟨h1, hx_le, hy_le⟩

/-- Inversion of `x ^ γ < B` to `x ≤ B ^ (1 / γ)` for `γ > 0` and `x ≥ 0`. -/
theorem rpow_le_rpow_inv_of_lt {γ x B : ℝ} (hγ0 : 0 < γ) (hx : 0 ≤ x)
    (hlt : x ^ γ < B) : x ≤ B ^ (1 / γ) := by
  have hr := Real.rpow_le_rpow (by positivity) hlt.le (one_div_nonneg.mpr hγ0.le)
  rwa [← Real.rpow_mul hx, mul_one_div_cancel hγ0.ne', Real.rpow_one] at hr

/-- Membership characterization for `hyperbolicQuadFinset` when `0 < α ≤ 1` and `0 < β ≤ 1`. -/
@[simp, grind =]
theorem mem_hyperbolicQuadFinset_iff {α β T : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) {p : ℕ × ℕ × ℕ × ℕ} :
    p ∈ hyperbolicQuadFinset α β T ↔
      1 ≤ p.1 ∧ p.1 ≤ p.2.2.1 ∧ 1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2.2 ∧
        (p.2.2.1 : ℝ) ^ α * (p.2.2.2 : ℝ) ^ β * (p.1 : ℝ) ^ (1 - α) *
          (p.2.1 : ℝ) ^ (1 - β) < T := by
  classical
  rw [hyperbolicQuadFinset_def]
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨hk1, _⟩, ⟨hl1, _⟩, ⟨hm1, _⟩, ⟨hn1, _⟩⟩, hkm, hln, hlt⟩
    exact ⟨hk1, hkm, hl1, hln, hlt⟩
  · rintro ⟨hk1, hkm, hl1, hln, hlt⟩
    have hm1 : 1 ≤ p.2.2.1 := hk1.trans hkm
    have hn1 : 1 ≤ p.2.2.2 := hl1.trans hln
    have hcomm : (p.1 : ℝ) ^ (1 - α) * (p.2.1 : ℝ) ^ (1 - β) *
        (p.2.2.1 : ℝ) ^ α * (p.2.2.2 : ℝ) ^ β =
        (p.2.2.1 : ℝ) ^ α * (p.2.2.2 : ℝ) ^ β * (p.1 : ℝ) ^ (1 - α) * (p.2.1 : ℝ) ^ (1 - β) := by
      ring
    obtain ⟨_, hxm, hyn⟩ := rpow_quad_bounds (u := (p.1 : ℝ)) (v := (p.2.1 : ℝ))
      (x := (p.2.2.1 : ℝ)) (y := (p.2.2.2 : ℝ)) hα0 hα1 hβ0 hβ1
      (by exact_mod_cast hk1) (by exact_mod_cast hkm)
      (by exact_mod_cast hl1) (by exact_mod_cast hln)
    rw [hcomm] at hxm hyn
    have hm_le_M : p.2.2.1 ≤ ⌊(max T 0) ^ (1 / α)⌋₊ := Nat.le_floor
      (rpow_le_rpow_inv_of_lt hα0 (Nat.cast_nonneg _)
        (lt_of_le_of_lt hxm (lt_of_lt_of_le hlt (le_max_left T 0))))
    have hn_le_N : p.2.2.2 ≤ ⌊(max T 0) ^ (1 / β)⌋₊ := Nat.le_floor
      (rpow_le_rpow_inv_of_lt hβ0 (Nat.cast_nonneg _)
        (lt_of_le_of_lt hyn (lt_of_lt_of_le hlt (le_max_left T 0))))
    exact ⟨⟨⟨hk1, hkm.trans hm_le_M⟩, ⟨hl1, hln.trans hn_le_N⟩, ⟨hm1, hm_le_M⟩,
      ⟨hn1, hn_le_N⟩⟩, hkm, hln, hlt⟩

/-- Number of positive lattice quadruples `(k, l, m, n)` with `1 ≤ k ≤ m`, `1 ≤ l ≤ n`, and
`m ^ α * n ^ β * k ^ (1 - α) * l ^ (1 - β) < T`. -/
noncomputable def hyperbolicQuadCount (α β T : ℝ) : ℕ :=
  (hyperbolicQuadFinset α β T).card

/-- Definitional unfolding of `hyperbolicQuadCount`. -/
theorem hyperbolicQuadCount_def (α β T : ℝ) :
    hyperbolicQuadCount α β T = (hyperbolicQuadFinset α β T).card := by
  rfl

/-- For `T ≤ 1`, `hyperbolicQuadCount α β T = 0`. -/
theorem hyperbolicQuadCount_eq_zero_of_le_one {α β T : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hT : T ≤ 1) :
    hyperbolicQuadCount α β T = 0 := by
  rw [hyperbolicQuadCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_hyperbolicQuadFinset_iff hα0 hα1 hβ0 hβ1] at hp
  rcases hp with ⟨hk1, hkm, hl1, hln, hlt⟩
  obtain ⟨h1, _, _⟩ := rpow_quad_bounds (u := (p.1 : ℝ)) (v := (p.2.1 : ℝ))
    (x := (p.2.2.1 : ℝ)) (y := (p.2.2.2 : ℝ)) hα0 hα1 hβ0 hβ1
    (by exact_mod_cast hk1) (by exact_mod_cast hkm)
    (by exact_mod_cast hl1) (by exact_mod_cast hln)
  linarith [show (p.1 : ℝ) ^ (1 - α) * (p.2.1 : ℝ) ^ (1 - β) *
      (p.2.2.1 : ℝ) ^ α * (p.2.2.2 : ℝ) ^ β =
      (p.2.2.1 : ℝ) ^ α * (p.2.2.2 : ℝ) ^ β * (p.1 : ℝ) ^ (1 - α) * (p.2.1 : ℝ) ^ (1 - β) by ring]

/-- For `1 < T`, `(1, 1, 1, 1)` belongs to `hyperbolicQuadFinset α β T`, so
`1 ≤ hyperbolicQuadCount α β T`. -/
theorem one_le_hyperbolicQuadCount {α β T : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hT : 1 < T) :
    1 ≤ hyperbolicQuadCount α β T := by
  rw [hyperbolicQuadCount_def]
  refine Finset.card_pos.mpr ⟨(1, 1, 1, 1), ?_⟩
  rw [mem_hyperbolicQuadFinset_iff hα0 hα1 hβ0 hβ1]
  refine ⟨le_rfl, le_rfl, le_rfl, le_rfl, ?_⟩
  simpa using hT

/-- Monotonicity of `hyperbolicQuadCount` in `T`. -/
theorem hyperbolicQuadCount_mono {α β T₁ T₂ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hT : T₁ ≤ T₂) :
    hyperbolicQuadCount α β T₁ ≤ hyperbolicQuadCount α β T₂ := by
  rw [hyperbolicQuadCount_def, hyperbolicQuadCount_def]
  refine Finset.card_le_card fun p hp ↦ ?_
  rw [mem_hyperbolicQuadFinset_iff hα0 hα1 hβ0 hβ1] at hp ⊢
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.trans_le hT⟩

/-- Summation of the `ℝ≥0∞` lattice quadruple indicator over `(m, n) ∈ ℕ × ℕ` and
`1 ≤ k ≤ m, 1 ≤ l ≤ n` equals `(hyperbolicQuadCount α β T : ℝ≥0∞)`. -/
theorem tsum_Icc_lt_eq_hyperbolicQuadCount {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (T : ℝ) :
    (∑' p : ℕ × ℕ, ∑ k ∈ Finset.Icc 1 p.1, ∑ l ∈ Finset.Icc 1 p.2,
      if (p.1 : ℝ) ^ α * (p.2 : ℝ) ^ β * (k : ℝ) ^ (1 - α) * (l : ℝ) ^ (1 - β) < T
      then (1 : ℝ≥0∞) else 0) = (hyperbolicQuadCount α β T : ℝ≥0∞) := by
  classical
  let P : ℕ → ℕ → ℕ → ℕ → Prop := fun k l m n ↦
    (m : ℝ) ^ α * (n : ℝ) ^ β * (k : ℝ) ^ (1 - α) * (l : ℝ) ^ (1 - β) < T
  let g : ℕ × ℕ → ℕ := fun p ↦
    ∑ k ∈ Finset.Icc 1 p.1, ∑ l ∈ Finset.Icc 1 p.2, if P k l p.1 p.2 then 1 else 0
  have hcast : ∀ p : ℕ × ℕ, (∑ k ∈ Finset.Icc 1 p.1, ∑ l ∈ Finset.Icc 1 p.2,
      if P k l p.1 p.2 then (1 : ℝ≥0∞) else 0) = (g p : ℝ≥0∞) := fun p ↦ by
    dsimp [g]; simp_rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> simp
  change (∑' p : ℕ × ℕ, ∑ k ∈ Finset.Icc 1 p.1, ∑ l ∈ Finset.Icc 1 p.2,
    if P k l p.1 p.2 then (1 : ℝ≥0∞) else 0) = _
  simp_rw [hcast]
  let M : ℕ := ⌊(max T 0) ^ (1 / α)⌋₊
  let N : ℕ := ⌊(max T 0) ^ (1 / β)⌋₊
  let B : Finset (ℕ × ℕ) := Finset.Icc 1 M ×ˢ Finset.Icc 1 N
  have hzero : ∀ p ∉ B, (g p : ℝ≥0∞) = 0 := fun p hp ↦ by
    suffices g p = 0 by simp [this]
    refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun l hl ↦ ?_
    rw [ite_eq_right_iff]; intro hlt
    have hmem : (k, l, p.1, p.2) ∈ hyperbolicQuadFinset α β T :=
      (mem_hyperbolicQuadFinset_iff hα0 hα1 hβ0 hβ1).mpr
        ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2,
          (Finset.mem_Icc.mp hl).1, (Finset.mem_Icc.mp hl).2, hlt⟩
    rw [hyperbolicQuadFinset_def] at hmem
    simp only [Finset.mem_filter, Finset.mem_product] at hmem
    exact absurd (Finset.mem_product.mpr ⟨hmem.1.2.2.1, hmem.1.2.2.2⟩) hp
  rw [tsum_eq_sum hzero, ← Nat.cast_sum, hyperbolicQuadCount_def]
  congr 1
  let S := ((B.sigma fun p ↦ Finset.Icc 1 p.1).sigma fun q ↦ Finset.Icc 1 q.1.2).filter
    fun r ↦ P r.1.2 r.2 r.1.1.1 r.1.1.2
  have hsum : (∑ p ∈ B, g p) = S.card := by
    dsimp [g, S]
    simp_rw [← Finset.card_filter, Finset.filter_sigma, Finset.card_sigma]
    exact Finset.sum_sigma' B (fun p ↦ Finset.Icc 1 p.1)
      (fun p k ↦ {i ∈ Finset.Icc 1 p.2 | P k i p.1 p.2}.card)
  rw [hsum]
  refine Finset.card_bij (fun r _ ↦ (r.1.2, r.2, r.1.1.1, r.1.1.2))
    (fun r hr ↦ ?_) (fun r₁ _ r₂ _ h ↦ ?_) (fun q hq ↦ ?_)
  · rcases Finset.mem_filter.mp hr with ⟨hr1, hlt⟩
    rcases Finset.mem_sigma.mp hr1 with ⟨hr2, hl⟩
    rcases Finset.mem_sigma.mp hr2 with ⟨_, hk⟩
    exact (mem_hyperbolicQuadFinset_iff hα0 hα1 hβ0 hβ1).mpr
      ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2,
        (Finset.mem_Icc.mp hl).1, (Finset.mem_Icc.mp hl).2, hlt⟩
  · rcases r₁ with ⟨⟨⟨m₁, n₁⟩, k₁⟩, l₁⟩; rcases r₂ with ⟨⟨⟨m₂, n₂⟩, k₂⟩, l₂⟩
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
  · have hmem := (mem_hyperbolicQuadFinset_iff hα0 hα1 hβ0 hβ1).mp hq
    rw [hyperbolicQuadFinset_def] at hq
    simp only [Finset.mem_filter, Finset.mem_product] at hq
    refine ⟨⟨⟨(q.2.2.1, q.2.2.2), q.1⟩, q.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr
      ⟨Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr ⟨hq.1.2.2.1, hq.1.2.2.2⟩,
        Finset.mem_Icc.mpr ⟨hmem.1, hmem.2.1⟩⟩,
        Finset.mem_Icc.mpr ⟨hmem.2.2.1, hmem.2.2.2.1⟩⟩, hmem.2.2.2.2⟩, ?_⟩
    rcases q with ⟨k, l, m, n⟩; rfl

end Papers.arxiv_0904_0538
