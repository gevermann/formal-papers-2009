module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moa Apagodu, "Series Evaluation of a
   Quartic Integral", arXiv:0907.4056 (v1), https://arxiv.org/abs/0907.4056v1. Public domain
   dedication under CC Public Domain (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Integrands, Maclaurin Coefficients, and Sharp Integrability on `(0, ∞)`

This module defines the integrands, improper integrals on `(0, ∞)`, and single-sum Gamma Maclaurin
coefficients for Moll's quartic integral
$$\int_{0}^{\infty} \frac{\mathrm{d}x}{(x^4 + 2 a x^2 + 1)^{m+1}}$$
and its one- and two-parameter trinomial generalizations
$$\int_{0}^{\infty} \frac{\mathrm{d}x}{(x^{2n} + n a x^n + 1)^{m+1}}, \qquad
  \int_{0}^{\infty} \frac{\mathrm{d}x}{(x^{2n} + \alpha a x^n + 1)^{m+1}},$$
and proves sharp necessary and sufficient conditions for Lebesgue integrability on `(0, ∞)`.

## Main declarations

- `Papers.arxiv_0907_4056.quarticMaclaurinCoeff`,
  `Papers.arxiv_0907_4056.trinomialMaclaurinCoeff`: Maclaurin coefficients of the quartic and
  generalized trinomial integrals, together with `_def` unfoldings, simplified `Real.Gamma` forms
  (`quarticMaclaurinCoeff_eq`, `trinomialMaclaurinCoeff_eq_of_pos`), and `@[simp, grind =]`
  specialization `trinomialMaclaurinCoeff_two`.
- `Papers.arxiv_0907_4056.quarticIntegrand`, `Papers.arxiv_0907_4056.quarticIntegral`,
  `Papers.arxiv_0907_4056.trinomialIntegrand`, `Papers.arxiv_0907_4056.trinomialZIntegrand`,
  `Papers.arxiv_0907_4056.trinomialIntegral`: integrands and improper `(0, ∞)` integrals in
  `x`-coordinates and `z = x^n` coordinates, together with `_def` lemmas and `@[simp, grind =]`
  specializations at `n = 2` (`trinomialIntegrand_two`, `trinomialIntegral_two`).
- `Papers.arxiv_0907_4056.integrableOn_trinomial_int_iff`,
  `Papers.arxiv_0907_4056.integrableOn_quartic_iff`,
  `Papers.arxiv_0907_4056.integrableOn_paramTrinomial_iff`,
  `Papers.arxiv_0907_4056.integrableOn_trinomialZIntegrand_iff`: sharp characterizations of
  Lebesgue integrability on `Set.Ioi (0 : ℝ)`.

## Source correspondence

Corresponds to Moa Apagodu, *Series Evaluation of a Quartic Integral*, `arXiv:0907.4056v1`
(`main.tex`):
- Quartic integral and Maclaurin coefficients in Theorem 1 and Theorem 2 (lines 56–60, 81–86):
  `quarticIntegrand`, `quarticIntegral`, `quarticMaclaurinCoeff`, `integrableOn_quartic_iff`.
- Trinomial generalizations and existence domains in Theorem 3, its `z = x^n` reduction, and
  Theorem 4 (lines 147–164, 186–195): `trinomialIntegrand`, `trinomialZIntegrand`,
  `trinomialIntegral`, `trinomialMaclaurinCoeff`, `integrableOn_trinomial_int_iff`,
  `integrableOn_trinomialZIntegrand_iff`, `integrableOn_paramTrinomial_iff`.

## Formalization notes

None for the definitions and sharp integrability domains in this module; `0 < n ∧ -2 < n * a` (and
`-1 < a` for `n = 2`, `-2 < α * a` for parameter `α`) characterizes the exact parameter region on
which the improper integrals exist.
-/

public section

namespace Papers.arxiv_0907_4056

open Filter MeasureTheory Real Set
open scoped Nat Topology Interval

/-! ### Maclaurin coefficients -/

/-- The `l`-th Maclaurin coefficient in the power series expansion of Moll's quartic integral
`∫ x in Set.Ioi 0, 1 / (x ^ 4 + 2 * a * x ^ 2 + 1) ^ (m + 1)`. -/
noncomputable def quarticMaclaurinCoeff (m l : ℕ) : ℝ :=
  1 / 4 *
    ((-1 : ℝ) ^ l *
      (2 ^ l *
        Real.Gamma ((l : ℝ) / 2 - 3 / 4 + 1) *
        Real.Gamma ((m : ℝ) + (l : ℝ) / 2 - 1 / 4 + 1) /
        ((l ! : ℝ) * (m ! : ℝ))))

/-- Definitional unfolding of `quarticMaclaurinCoeff`. -/
theorem quarticMaclaurinCoeff_def (m l : ℕ) :
    quarticMaclaurinCoeff m l =
      1 / 4 *
        ((-1 : ℝ) ^ l *
          (2 ^ l *
            Real.Gamma ((l : ℝ) / 2 - 3 / 4 + 1) *
            Real.Gamma ((m : ℝ) + (l : ℝ) / 2 - 1 / 4 + 1) /
            ((l ! : ℝ) * (m ! : ℝ)))) := by
  rfl

/-- The `l`-th Maclaurin coefficient in the power series expansion of the generalized trinomial
integral `∫ x in Set.Ioi 0, 1 / (x ^ (2 * n) + n * a * x ^ n + 1) ^ (m + 1)`. -/
noncomputable def trinomialMaclaurinCoeff (n : ℤ) (m l : ℕ) : ℝ :=
  1 / (2 * (n : ℝ)) *
    ((-1 : ℝ) ^ l *
      ((n : ℝ) ^ l *
        Real.Gamma ((l : ℝ) / 2 - (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) + 1) *
        Real.Gamma ((l : ℝ) / 2 + (m : ℝ) - 1 / (2 * (n : ℝ)) + 1) /
        ((l ! : ℝ) * (m ! : ℝ))))

/-- Definitional unfolding of `trinomialMaclaurinCoeff`. -/
theorem trinomialMaclaurinCoeff_def (n : ℤ) (m l : ℕ) :
    trinomialMaclaurinCoeff n m l =
      1 / (2 * (n : ℝ)) *
        ((-1 : ℝ) ^ l *
          ((n : ℝ) ^ l *
            Real.Gamma ((l : ℝ) / 2 - (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) + 1) *
            Real.Gamma ((l : ℝ) / 2 + (m : ℝ) - 1 / (2 * (n : ℝ)) + 1) /
            ((l ! : ℝ) * (m ! : ℝ)))) := by
  rfl

/-- Simplified form of `quarticMaclaurinCoeff` with combined positive arguments in `Real.Gamma`. -/
theorem quarticMaclaurinCoeff_eq (m l : ℕ) :
    quarticMaclaurinCoeff m l =
      1 / 4 *
        ((-1 : ℝ) ^ l *
          (2 ^ l *
            Real.Gamma ((l : ℝ) / 2 + 1 / 4) *
            Real.Gamma ((m : ℝ) + (l : ℝ) / 2 + 3 / 4) /
            ((l ! : ℝ) * (m ! : ℝ)))) := by
  have h1 : (l : ℝ) / 2 - 3 / 4 + 1 = (l : ℝ) / 2 + 1 / 4 := by ring
  have h2 : (m : ℝ) + (l : ℝ) / 2 - 1 / 4 + 1 = (m : ℝ) + (l : ℝ) / 2 + 3 / 4 := by ring
  rw [quarticMaclaurinCoeff_def, h1, h2]

/-- Simplified form of `trinomialMaclaurinCoeff` for `0 < n` with strictly positive `Real.Gamma`
arguments. -/
theorem trinomialMaclaurinCoeff_eq_of_pos {n : ℤ} (hn : 0 < n) (m l : ℕ) :
    trinomialMaclaurinCoeff n m l =
      1 / (2 * (n : ℝ)) *
        ((-1 : ℝ) ^ l *
          ((n : ℝ) ^ l *
            Real.Gamma ((l : ℝ) / 2 + 1 / (2 * (n : ℝ))) *
            Real.Gamma ((l : ℝ) / 2 + (m : ℝ) + 1 - 1 / (2 * (n : ℝ))) /
            ((l ! : ℝ) * (m ! : ℝ)))) := by
  have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn.ne'
  have h1 : (l : ℝ) / 2 - (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) + 1 =
      (l : ℝ) / 2 + 1 / (2 * (n : ℝ)) := by
    field_simp
    ring
  have h2 : (l : ℝ) / 2 + (m : ℝ) - 1 / (2 * (n : ℝ)) + 1 =
      (l : ℝ) / 2 + (m : ℝ) + 1 - 1 / (2 * (n : ℝ)) := by
    ring
  rw [trinomialMaclaurinCoeff_def, h1, h2]

/-- At `n = 2`, `trinomialMaclaurinCoeff` specializes to `quarticMaclaurinCoeff`. -/
@[simp, grind =]
theorem trinomialMaclaurinCoeff_two (m l : ℕ) :
    trinomialMaclaurinCoeff 2 m l = quarticMaclaurinCoeff m l := by
  rw [trinomialMaclaurinCoeff_def, quarticMaclaurinCoeff_def]
  have h1 : (l : ℝ) / 2 - (2 * ((2 : ℤ) : ℝ) - 1) / (2 * ((2 : ℤ) : ℝ)) + 1 =
      (l : ℝ) / 2 - 3 / 4 + 1 := by norm_num
  have h2 : (l : ℝ) / 2 + (m : ℝ) - 1 / (2 * ((2 : ℤ) : ℝ)) + 1 =
      (m : ℝ) + (l : ℝ) / 2 - 1 / 4 + 1 := by
    norm_num
    ring
  rw [h1, h2]
  norm_num

/-! ### Integrands and improper integrals on `(0, ∞)` -/

/-- The integrand `1 / (x ^ 4 + 2 * a * x ^ 2 + 1) ^ (m + 1)` of Moll's quartic integral. -/
noncomputable def quarticIntegrand (m : ℕ) (x a : ℝ) : ℝ :=
  1 / (x ^ 4 + 2 * a * x ^ 2 + 1) ^ (m + 1)

/-- Definitional unfolding of `quarticIntegrand`. -/
theorem quarticIntegrand_def (m : ℕ) (x a : ℝ) :
    quarticIntegrand m x a = 1 / (x ^ 4 + 2 * a * x ^ 2 + 1) ^ (m + 1) := by
  rfl

/-- Moll's quartic integral `∫ x in Set.Ioi 0, 1 / (x ^ 4 + 2 * a * x ^ 2 + 1) ^ (m + 1)`. -/
noncomputable def quarticIntegral (m : ℕ) (a : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), 1 / (x ^ 4 + 2 * a * x ^ 2 + 1) ^ (m + 1)

/-- Definitional unfolding of `quarticIntegral`. -/
theorem quarticIntegral_def (m : ℕ) (a : ℝ) :
    quarticIntegral m a = ∫ x in Set.Ioi (0 : ℝ), 1 / (x ^ 4 + 2 * a * x ^ 2 + 1) ^ (m + 1) := by
  rfl

/-- The generalized trinomial integrand `1 / (x ^ (2 * n) + n * a * x ^ n + 1) ^ (m + 1)`. -/
noncomputable def trinomialIntegrand (n : ℤ) (m : ℕ) (x a : ℝ) : ℝ :=
  1 / (x ^ (2 * n) + (n : ℝ) * a * x ^ n + 1) ^ (m + 1)

/-- Definitional unfolding of `trinomialIntegrand`. -/
theorem trinomialIntegrand_def (n : ℤ) (m : ℕ) (x a : ℝ) :
    trinomialIntegrand n m x a = 1 / (x ^ (2 * n) + (n : ℝ) * a * x ^ n + 1) ^ (m + 1) := by
  rfl

/-- The generalized trinomial integrand in `z = x ^ n` coordinates with linear parameter `b`:
`1 / (n * (z ^ 2 + b * z + 1) ^ (m + 1) * z ^ (1 - 1 / n))`. -/
noncomputable def trinomialZIntegrand (n : ℤ) (m : ℕ) (z b : ℝ) : ℝ :=
  1 / ((n : ℝ) * (z ^ 2 + b * z + 1) ^ (m + 1) * z ^ (1 - 1 / (n : ℝ)))

/-- Definitional unfolding of `trinomialZIntegrand`. -/
theorem trinomialZIntegrand_def (n : ℤ) (m : ℕ) (z b : ℝ) :
    trinomialZIntegrand n m z b =
      1 / ((n : ℝ) * (z ^ 2 + b * z + 1) ^ (m + 1) * z ^ (1 - 1 / (n : ℝ))) := by
  rfl

/-- The generalized trinomial integral
`∫ x in Set.Ioi 0, 1 / (x ^ (2 * n) + n * a * x ^ n + 1) ^ (m + 1)`. -/
noncomputable def trinomialIntegral (n : ℤ) (m : ℕ) (a : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), 1 / (x ^ (2 * n) + (n : ℝ) * a * x ^ n + 1) ^ (m + 1)

/-- Definitional unfolding of `trinomialIntegral`. -/
theorem trinomialIntegral_def (n : ℤ) (m : ℕ) (a : ℝ) :
    trinomialIntegral n m a =
      ∫ x in Set.Ioi (0 : ℝ), 1 / (x ^ (2 * n) + (n : ℝ) * a * x ^ n + 1) ^ (m + 1) := by
  rfl

/-- At `n = 2`, `trinomialIntegrand` specializes to `quarticIntegrand`. -/
@[simp, grind =]
theorem trinomialIntegrand_two (m : ℕ) (x a : ℝ) :
    trinomialIntegrand 2 m x a = quarticIntegrand m x a := by
  rw [trinomialIntegrand_def, quarticIntegrand_def]
  norm_num

/-- At `n = 2`, `trinomialIntegral` specializes to `quarticIntegral`. -/
@[simp, grind =]
theorem trinomialIntegral_two (m : ℕ) (a : ℝ) :
    trinomialIntegral 2 m a = quarticIntegral m a := by
  rw [trinomialIntegral_def, quarticIntegral_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  norm_num

/-! ### Sharp integrability characterizations on `(0, ∞)` -/

private lemma not_integrableOn_Ioi_of_const_le {f : ℝ → ℝ} {X C : ℝ} (hC : 0 < C)
    (hle : ∀ x ∈ Set.Ioi X, C ≤ f x) : ¬MeasureTheory.IntegrableOn f (Set.Ioi X) := by
  intro hf
  have hconst : MeasureTheory.IntegrableOn (fun _ : ℝ ↦ C) (Set.Ioi X) := by
    refine hf.mono' measurable_const.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp only [Real.norm_eq_abs, abs_of_pos hC]
    exact hle x hx
  rw [integrableOn_const_iff, Real.volume_Ioi] at hconst
  simp [hC.ne'] at hconst

private lemma pow_sub_pow_le_mul_sub {x x₀ : ℝ} (hx₀ : 1 ≤ x₀) (hx : x ∈ Set.Ioo x₀ (x₀ + 1))
    (k : ℕ) : x ^ k - x₀ ^ k ≤ (k : ℝ) * (x₀ + 1) ^ k * (x - x₀) := by
  rw [← geom_sum₂_mul x x₀ k]
  have hsub : 0 ≤ x - x₀ := sub_nonneg.mpr hx.1.le
  refine mul_le_mul_of_nonneg_right ?_ hsub
  have hterm : ∀ i ∈ Finset.range k, x ^ i * x₀ ^ (k - 1 - i) ≤ (x₀ + 1) ^ k := by
    intro i hi
    have hi_lt : i < k := Finset.mem_range.mp hi
    have hx₀_pos : 0 ≤ x₀ := by linarith
    have hx_pos : 0 ≤ x := by linarith [hx.1]
    have h1 : 1 ≤ x₀ + 1 := by linarith
    calc
      x ^ i * x₀ ^ (k - 1 - i) ≤ (x₀ + 1) ^ i * (x₀ + 1) ^ (k - 1 - i) :=
        mul_le_mul (pow_le_pow_left₀ hx_pos hx.2.le i)
          (pow_le_pow_left₀ hx₀_pos (by linarith) _) (pow_nonneg hx₀_pos _) (by positivity)
      _ = (x₀ + 1) ^ (i + (k - 1 - i)) := (pow_add (x₀ + 1) i (k - 1 - i)).symm
      _ ≤ (x₀ + 1) ^ k := pow_le_pow_right₀ h1 (by omega)
  simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul (Finset.range k) _ _ hterm

private lemma integrableOn_trinomial_of_pos_of_gt_neg_two {k : ℕ} (hk : 0 < k) (m : ℕ) {c : ℝ}
    (hc : -2 < c) :
    MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ 1 / (x ^ (2 * k) + c * x ^ k + 1) ^ (m + 1)) (Set.Ioi 0) := by
  let δ : ℝ := min 1 ((c + 2) / 4)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by linarith)
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  have hδ_le_c : 4 * δ ≤ c + 2 := by
    have h : δ ≤ (c + 2) / 4 := min_le_right _ _
    linarith
  have hquad : ∀ u : ℝ, 0 ≤ u → δ * (u + 1) ^ 2 ≤ u ^ 2 + c * u + 1 := by
    intro u hu
    have hid : u ^ 2 + c * u + 1 - δ * (u + 1) ^ 2 =
        (1 - δ) * (u - 1) ^ 2 + (c + 2 - 4 * δ) * u := by ring
    have hnn : 0 ≤ (1 - δ) * (u - 1) ^ 2 + (c + 2 - 4 * δ) * u :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr hδ_le_one) (sq_nonneg _))
        (mul_nonneg (by linarith) hu)
    linarith
  have hmeas : Measurable (fun x : ℝ ↦ 1 / (x ^ (2 * k) + c * x ^ k + 1) ^ (m + 1)) := by
    fun_prop
  have hIoc : MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ 1 / (x ^ (2 * k) + c * x ^ k + 1) ^ (m + 1)) (Set.Ioc 0 1) := by
    refine (integrableOn_const (C := (δ ^ (m + 1))⁻¹) ?_).mono' hmeas.aestronglyMeasurable ?_
    · simp
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hu : 0 ≤ x ^ k := pow_nonneg hx.1.le k
      have h1 : δ ≤ (x ^ k) ^ 2 + c * x ^ k + 1 := by
        calc
          δ = δ * 1 := (mul_one δ).symm
          _ ≤ δ * (x ^ k + 1) ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ hδ_pos.le
            nlinarith
          _ ≤ (x ^ k) ^ 2 + c * x ^ k + 1 := hquad (x ^ k) hu
      have hpow : δ ^ (m + 1) ≤ (x ^ (2 * k) + c * x ^ k + 1) ^ (m + 1) := by
        rw [mul_comm 2 k, pow_mul]
        exact pow_le_pow_left₀ hδ_pos.le h1 (m + 1)
      have hpos : 0 < (x ^ (2 * k) + c * x ^ k + 1) ^ (m + 1) :=
        lt_of_lt_of_le (pow_pos hδ_pos (m + 1)) hpow
      rw [Real.norm_of_nonneg (by positivity)]
      simpa [one_div] using inv_anti₀ (pow_pos hδ_pos (m + 1)) hpow
  have hIoi : MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ 1 / (x ^ (2 * k) + c * x ^ k + 1) ^ (m + 1)) (Set.Ioi 1) := by
    have hrpow : MeasureTheory.IntegrableOn
        (fun x : ℝ ↦ (δ ^ (m + 1))⁻¹ * x ^ (-2 : ℝ)) (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul _
    refine hrpow.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_pos : 0 < x := zero_lt_one.trans hx
    have hx_le_uk : x ≤ x ^ k := le_self_pow₀ hx.le hk.ne'
    have hbase : δ * x ^ 2 ≤ x ^ (2 * k) + c * x ^ k + 1 := by
      rw [mul_comm 2 k, pow_mul]
      calc
        δ * x ^ 2 ≤ δ * (x ^ k + 1) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ hδ_pos.le
          nlinarith
        _ ≤ (x ^ k) ^ 2 + c * x ^ k + 1 := hquad (x ^ k) (pow_nonneg hx_pos.le k)
    have h1le : 1 ≤ x ^ 2 := by nlinarith [mem_Ioi.mp hx]
    have hpow : δ ^ (m + 1) * x ^ 2 ≤ (x ^ (2 * k) + c * x ^ k + 1) ^ (m + 1) := by
      calc
        δ ^ (m + 1) * x ^ 2 ≤ δ ^ (m + 1) * (x ^ 2) ^ (m + 1) :=
          mul_le_mul_of_nonneg_left (le_self_pow₀ h1le (Nat.succ_ne_zero m)) (by positivity)
        _ = (δ * x ^ 2) ^ (m + 1) := (mul_pow δ (x ^ 2) (m + 1)).symm
        _ ≤ (x ^ (2 * k) + c * x ^ k + 1) ^ (m + 1) :=
          pow_le_pow_left₀ (by positivity) hbase (m + 1)
    have hpos : 0 < (x ^ (2 * k) + c * x ^ k + 1) ^ (m + 1) :=
      lt_of_lt_of_le (by positivity) hpow
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg hx_pos.le, Real.rpow_two, ← mul_inv]
    simpa [one_div] using inv_anti₀ (by positivity) hpow
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  exact hIoc.union hIoi

private lemma not_integrableOn_trinomial_of_pos_of_le_neg_two {k : ℕ} (hk : 0 < k) (m : ℕ)
    {c : ℝ} (hc : c ≤ -2) :
    ¬MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ 1 / (x ^ (2 * k) + c * x ^ k + 1) ^ (m + 1)) (Set.Ioi 0) := by
  intro hf
  have hc2 : 0 ≤ c ^ 2 - 4 := by nlinarith
  let u₀ : ℝ := (-c + Real.sqrt (c ^ 2 - 4)) / 2
  let u₁ : ℝ := (-c - Real.sqrt (c ^ 2 - 4)) / 2
  have hsqrt_nn : 0 ≤ Real.sqrt (c ^ 2 - 4) := Real.sqrt_nonneg _
  have hu₀_ge_one : 1 ≤ u₀ := by
    dsimp [u₀]
    linarith
  have hu_mul : u₀ * u₁ = 1 := by
    have hsq : Real.sqrt (c ^ 2 - 4) ^ 2 = c ^ 2 - 4 := Real.sq_sqrt hc2
    dsimp [u₀, u₁]
    nlinarith
  have hu₁_pos : 0 < u₁ := by nlinarith
  have hu₁_le_u₀ : u₁ ≤ u₀ := by
    dsimp [u₀, u₁]
    linarith
  have hfac : ∀ u : ℝ, u ^ 2 + c * u + 1 = (u - u₀) * (u - u₁) := by
    intro u
    have hsum : u₀ + u₁ = -c := by
      dsimp [u₀, u₁]
      ring
    calc
      u ^ 2 + c * u + 1 = u ^ 2 - (u₀ + u₁) * u + u₀ * u₁ := by rw [hsum, hu_mul]; ring
      _ = (u - u₀) * (u - u₁) := by ring
  let x₀ : ℝ := u₀ ^ (1 / (k : ℝ))
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hx₀_ge_one : 1 ≤ x₀ := Real.one_le_rpow hu₀_ge_one (by positivity)
  have hx₀_pow : x₀ ^ k = u₀ := by
    dsimp [x₀]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), one_div_mul_cancel hk_pos.ne',
      Real.rpow_one]
  let B : ℝ := (k : ℝ) * (x₀ + 1) ^ (2 * k)
  have hB_pos : 0 < B := by positivity
  let M : ℝ := B ^ (m + 1)
  have hM_pos : 0 < M := pow_pos hB_pos (m + 1)
  have hsub_Ioi : Set.Ioo x₀ (x₀ + 1) ⊆ Set.Ioi 0 :=
    fun x hx ↦ Set.mem_Ioi.mpr (by linarith [hx.1, hx₀_ge_one])
  have hf_Ioo : MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ 1 / (x ^ (2 * k) + c * x ^ k + 1) ^ (m + 1)) (Set.Ioo x₀ (x₀ + 1)) :=
    hf.mono_set hsub_Ioi
  have hinv_Ioo : MeasureTheory.IntegrableOn (fun x : ℝ ↦ M⁻¹ * (x - x₀)⁻¹)
      (Set.Ioo x₀ (x₀ + 1)) := by
    refine hf_Ioo.mono' ((measurable_id.sub_const x₀).inv.const_mul M⁻¹).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx_sub_pos : 0 < x - x₀ := sub_pos.mpr hx.1
    have hx_sub_lt : x - x₀ < 1 := by linarith [hx.2]
    have hxk_gt_u₀ : u₀ < x ^ k := by
      rw [← hx₀_pow]
      exact pow_lt_pow_left₀ hx.1 (by linarith) hk.ne'
    have hu₀_sub_pos : 0 < x ^ k - u₀ := sub_pos.mpr hxk_gt_u₀
    have hu₁_sub_pos : 0 < x ^ k - u₁ := sub_pos.mpr (lt_of_le_of_lt hu₁_le_u₀ hxk_gt_u₀)
    have hu₀_le : x ^ k - u₀ ≤ (k : ℝ) * (x₀ + 1) ^ k * (x - x₀) := by
      rw [← hx₀_pow]
      exact pow_sub_pow_le_mul_sub hx₀_ge_one hx k
    have hu₁_le : x ^ k - u₁ ≤ (x₀ + 1) ^ k := by
      have hxk_le : x ^ k ≤ (x₀ + 1) ^ k := pow_le_pow_left₀ (by linarith [hx.1]) hx.2.le k
      linarith
    have hprod_le : x ^ (2 * k) + c * x ^ k + 1 ≤ B * (x - x₀) := by
      rw [mul_comm 2 k, pow_mul, hfac (x ^ k)]
      calc
        (x ^ k - u₀) * (x ^ k - u₁)
            ≤ ((k : ℝ) * (x₀ + 1) ^ k * (x - x₀)) * (x₀ + 1) ^ k :=
          mul_le_mul hu₀_le hu₁_le hu₁_sub_pos.le (by positivity)
        _ = B * (x - x₀) := by
          dsimp [B]
          rw [mul_comm 2 k, pow_mul]
          ring
    have hprod_pos : 0 < x ^ (2 * k) + c * x ^ k + 1 := by
      rw [mul_comm 2 k, pow_mul, hfac (x ^ k)]
      exact mul_pos hu₀_sub_pos hu₁_sub_pos
    have hpow_le : (x ^ (2 * k) + c * x ^ k + 1) ^ (m + 1) ≤ M * (x - x₀) := by
      have hsub_pow : (x - x₀) ^ (m + 1) ≤ x - x₀ := by
        rw [pow_succ]
        calc
          (x - x₀) ^ m * (x - x₀) ≤ 1 * (x - x₀) :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ hx_sub_pos.le hx_sub_lt.le) hx_sub_pos.le
          _ = x - x₀ := one_mul _
      calc
        (x ^ (2 * k) + c * x ^ k + 1) ^ (m + 1) ≤ (B * (x - x₀)) ^ (m + 1) :=
          pow_le_pow_left₀ hprod_pos.le hprod_le (m + 1)
        _ = M * (x - x₀) ^ (m + 1) := mul_pow B (x - x₀) (m + 1)
        _ ≤ M * (x - x₀) := mul_le_mul_of_nonneg_left hsub_pow hM_pos.le
    rw [Real.norm_of_nonneg (by positivity), ← mul_inv]
    simpa [one_div] using inv_anti₀ (pow_pos hprod_pos (m + 1)) hpow_le
  have hinv_pure : MeasureTheory.IntegrableOn (fun x : ℝ ↦ (x - x₀)⁻¹) (Set.Ioo x₀ (x₀ + 1)) := by
    have hM : MeasureTheory.IntegrableOn (fun x : ℝ ↦ M * (M⁻¹ * (x - x₀)⁻¹))
        (Set.Ioo x₀ (x₀ + 1)) := hinv_Ioo.const_mul M
    exact hM.congr_fun (fun x _ ↦ mul_inv_cancel_left₀ hM_pos.ne' (x - x₀)⁻¹) measurableSet_Ioo
  have hintv : IntervalIntegrable (fun x : ℝ ↦ (x - x₀)⁻¹) volume x₀ (x₀ + 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mpr hinv_pure
  rw [intervalIntegrable_sub_inv_iff] at hintv
  rcases hintv with heq | hnotmem
  · linarith
  · exact hnotmem Set.left_mem_uIcc

/-- The generalized trinomial integrand `1 / (x ^ (2 * n) + n * a * x ^ n + 1) ^ (m + 1)` is
Lebesgue integrable on `(0, ∞)` if and only if `0 < n` and `-2 < (n : ℝ) * a`. -/
theorem integrableOn_trinomial_int_iff (n : ℤ) (m : ℕ) (a : ℝ) :
    MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ 1 / (x ^ (2 * n) + (n : ℝ) * a * x ^ n + 1) ^ (m + 1)) (Set.Ioi 0) ↔
      0 < n ∧ -2 < (n : ℝ) * a := by
  rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
  · refine iff_of_false ?_ (fun h ↦ (lt_asymm hn_neg h.1).elim)
    intro hf
    have h2n_neg : 2 * n < 0 := by omega
    have hlim : Tendsto (fun x : ℝ ↦ (x ^ (2 * n) + (n : ℝ) * a * x ^ n + 1) ^ (m + 1))
        atTop (𝓝 1) := by
      have h1 : Tendsto (fun x : ℝ ↦ x ^ (2 * n) + (n : ℝ) * a * x ^ n + 1) atTop (𝓝 1) := by
        simpa using ((tendsto_zpow_atTop_zero h2n_neg).add
          ((tendsto_zpow_atTop_zero hn_neg).const_mul ((n : ℝ) * a))).add_const 1
      simpa using h1.pow (m + 1)
    have hev : ∀ᶠ x : ℝ in atTop,
        (x ^ (2 * n) + (n : ℝ) * a * x ^ n + 1) ^ (m + 1) ∈ Set.Ioo (0 : ℝ) 2 :=
      hlim.eventually (Ioo_mem_nhds zero_lt_one one_lt_two)
    obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hev
    let X : ℝ := max X₀ 0
    have hfX : MeasureTheory.IntegrableOn
        (fun x : ℝ ↦ 1 / (x ^ (2 * n) + (n : ℝ) * a * x ^ n + 1) ^ (m + 1)) (Set.Ioi X) :=
      hf.mono_set (Set.Ioi_subset_Ioi (le_max_right X₀ 0))
    refine not_integrableOn_Ioi_of_const_le (C := 1 / 2) (by positivity) (fun x hx ↦ ?_) hfX
    have hxX₀ : X₀ ≤ x := (le_max_left X₀ 0).trans (mem_Ioi.mp hx).le
    obtain ⟨hpos, hlt2⟩ := hX₀ x hxX₀
    exact one_div_le_one_div_of_le hpos hlt2.le
  · refine iff_of_false ?_ (fun h ↦ (lt_irrefl 0 h.1).elim)
    intro hf
    refine not_integrableOn_Ioi_of_const_le (C := 1 / 2 ^ (m + 1)) (by positivity)
      (fun x _ ↦ ?_) hf
    norm_num
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn_pos.le
    have hk : 0 < k := by omega
    have hcongr : MeasureTheory.IntegrableOn
        (fun x : ℝ ↦ 1 / (x ^ (2 * (k : ℤ)) + ((k : ℤ) : ℝ) * a * x ^ (k : ℤ) + 1) ^ (m + 1))
          (Set.Ioi 0) ↔
        MeasureTheory.IntegrableOn
          (fun x : ℝ ↦ 1 / (x ^ (2 * k) + ((k : ℝ) * a) * x ^ k + 1) ^ (m + 1)) (Set.Ioi 0) := by
      refine integrableOn_congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
      have h2k : (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) := by push_cast; rfl
      rw [h2k, zpow_natCast, zpow_natCast, Int.cast_natCast]
    rw [hcongr]
    constructor
    · intro hf
      refine ⟨hn_pos, ?_⟩
      by_contra! hle
      exact not_integrableOn_trinomial_of_pos_of_le_neg_two hk m hle hf
    · rintro ⟨_, hc⟩
      rw [Int.cast_natCast] at hc
      exact integrableOn_trinomial_of_pos_of_gt_neg_two hk m hc

/-- Moll's quartic integrand `1 / (x ^ 4 + 2 * a * x ^ 2 + 1) ^ (m + 1)` is Lebesgue integrable on
`(0, ∞)` if and only if `-1 < a`. -/
theorem integrableOn_quartic_iff (m : ℕ) (a : ℝ) :
    IntegrableOn (fun x : ℝ ↦ 1 / (x ^ 4 + 2 * a * x ^ 2 + 1) ^ (m + 1)) (Set.Ioi 0) ↔
      -1 < a := by
  have hcongr : IntegrableOn (fun x : ℝ ↦ 1 / (x ^ 4 + 2 * a * x ^ 2 + 1) ^ (m + 1)) (Set.Ioi 0) ↔
      IntegrableOn
        (fun x : ℝ ↦ 1 / (x ^ (2 * (2 : ℤ)) + ((2 : ℤ) : ℝ) * a * x ^ (2 : ℤ) + 1) ^ (m + 1))
        (Set.Ioi 0) := by
    refine integrableOn_congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    norm_num
  rw [hcongr, integrableOn_trinomial_int_iff]
  constructor
  · rintro ⟨_, ha⟩
    push_cast at ha
    linarith
  · intro ha
    refine ⟨by decide, ?_⟩
    push_cast
    linarith

/-- For `0 < n`, the two-parameter trinomial integrand
`1 / (x ^ (2 * n) + α * a * x ^ n + 1) ^ (m + 1)` is Lebesgue integrable on `(0, ∞)` if and only if
`-2 < α * a`. -/
theorem integrableOn_paramTrinomial_iff {n : ℤ} (hn : 0 < n) (m : ℕ) (α a : ℝ) :
    MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ 1 / (x ^ (2 * n) + α * a * x ^ n + 1) ^ (m + 1)) (Set.Ioi 0) ↔
      -2 < α * a := by
  have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn.ne'
  have hrewrite : α * a = (n : ℝ) * (α * a / (n : ℝ)) := (mul_div_cancel₀ (α * a) hn').symm
  rw [hrewrite, integrableOn_trinomial_int_iff]
  simp [hn]

/-- For `0 < n`, the substituted `z`-integrand `trinomialZIntegrand n m · b` is Lebesgue integrable
on `(0, ∞)` if and only if `-2 < b`. -/
theorem integrableOn_trinomialZIntegrand_iff {n : ℤ} (hn : 0 < n) (m : ℕ) (b : ℝ) :
    IntegrableOn (fun z : ℝ ↦ trinomialZIntegrand n m z b) (Set.Ioi 0) ↔ -2 < b := by
  have hn_pos : (0 : ℝ) < n := Int.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  rw [← integrableOn_Ioi_comp_rpow_iff (fun z ↦ trinomialZIntegrand n m z b) hn_ne]
  have hcongr : IntegrableOn
      (fun x : ℝ ↦ (|(n : ℝ)| * x ^ ((n : ℝ) - 1)) • trinomialZIntegrand n m (x ^ (n : ℝ)) b)
        (Set.Ioi 0) ↔
      IntegrableOn
        (fun x : ℝ ↦ 1 / (x ^ (2 * n) + (n : ℝ) * (b / (n : ℝ)) * x ^ n + 1) ^ (m + 1))
        (Set.Ioi 0) := by
    refine integrableOn_congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    have hx_pos : 0 < x := mem_Ioi.mp hx
    have hrpow : (x ^ (n : ℝ)) ^ (1 - 1 / (n : ℝ)) = x ^ ((n : ℝ) - 1) := by
      rw [← Real.rpow_mul hx_pos.le]
      congr 1
      field_simp
    have hx2n : (x ^ (n : ℝ)) ^ 2 = x ^ (2 * n) := by
      rw [Real.rpow_intCast, mul_comm 2 n, zpow_mul, zpow_two, ← sq]
    have hxr_ne : x ^ ((n : ℝ) - 1) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
    rw [smul_eq_mul, abs_of_pos hn_pos, trinomialZIntegrand_def, hrpow, hx2n, Real.rpow_intCast,
      mul_div_cancel₀ b hn_ne]
    field_simp
  rw [hcongr, integrableOn_trinomial_int_iff, mul_div_cancel₀ b hn_ne]
  simp [hn]

end Papers.arxiv_0907_4056

end
