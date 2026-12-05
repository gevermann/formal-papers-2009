module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moa Apagodu, "Series Evaluation of a
   Quartic Integral", arXiv:0907.4056 (v1), https://arxiv.org/abs/0907.4056v1. Public domain
   dedication under CC Public Domain (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_0907_4056.HypergeometricEval
public import Papers.arxiv_0907_4056.SeriesEval

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Moll's Associated Polynomial, Power-Series Factorization, and Coefficient Formulas

This module defines Moll's associated polynomial $P_m \in \mathbb{R}[X]$ of degree $m$ attached to
the hypergeometric evaluation of Moll's quartic integral, establishes its power-series factorization
`(Polypart)` expressing $P_m(a)$ as the product of $(a + 1)^{m + 1/2}$ with the Maclaurin series of
the quartic integral, derives Newton's binomial expansion of $(1 + a)^{m + 1/2}$ and finite
convolution formulas for the coefficients $d_n(m) = [a^n] P_m(a)$, and analyzes the $n = 2$
specialization of the closing polynomial-part problem.

## Main declarations

- `Papers.arxiv_0907_4056.mollPoly`: Moll's polynomial $P_m \in \mathbb{R}[X]$, together with
  `mollPoly_def`, `eval_mollPoly`, `eval_mollPoly_neg_one`, `mollPoly_zero`, `mollPoly_one`,
  `natDegree_mollPoly`, and `quarticIntegral_eq_mollPoly`.
- `Papers.arxiv_0907_4056.eval_mollPoly_eq_tsum`: the `(Polypart)` identity expressing
  `(mollPoly m).eval a` for `|a| < 1` via the single-sum Gamma series.
- `Papers.arxiv_0907_4056.hasSum_one_add_rpow_half`,
  `Papers.arxiv_0907_4056.one_add_rpow_half_eq_tsum`,
  `Papers.arxiv_0907_4056.coeff_mollPoly_eq_sum_antidiagonal`,
  `Papers.arxiv_0907_4056.coeff_mollPoly_eq_sum_range`: Newton's binomial expansion of
  `(1 + a) ^ (m + 1/2)` and Cauchy-product formulas for `d_n(m) = (mollPoly m).coeff n`.
- `Papers.arxiv_0907_4056.inv_closedForm_two_mul_trinomial_tsum_eq_eval_mollPoly`,
  `Papers.arxiv_0907_4056.literal_closedForm_mul_tsum_zero_ne_eval_mollPoly`,
  `Papers.arxiv_0907_4056.not_exists_poly_eq_literal_closedForm_mul_tsum`,
  `Papers.arxiv_0907_4056.not_exists_poly_eq_literal_closedForm_mul_tsum_forall`: the `n = 2`
  polynomial-part factorization and reciprocal-prefactor discrepancy analysis.

## Source correspondence

Corresponds to Moa Apagodu, *Series Evaluation of a Quartic Integral*, `arXiv:0907.4056v1`
(`main.tex`):
- Associated polynomial $P_m(a)$ (lines 73–77): `mollPoly`, `mollPoly_def`, `eval_mollPoly`,
  `eval_mollPoly_neg_one`, `mollPoly_zero`, `mollPoly_one`, `natDegree_mollPoly`,
  `quarticIntegral_eq_mollPoly`.
- Equation `(Polypart)` (lines 124–130): `eval_mollPoly_eq_tsum`.
- Newton's binomial expansion and coefficient formula $d_n(m)$ (lines 134–145):
  `hasSum_one_add_rpow_half`, `one_add_rpow_half_eq_tsum`,
  `coeff_mollPoly_eq_sum_antidiagonal`, `coeff_mollPoly_eq_sum_range`.
- Special case $n = 2$ of the closing `Problem` (lines 197–208):
  `inv_closedForm_two_mul_trinomial_tsum_eq_eval_mollPoly`,
  `literal_closedForm_mul_tsum_zero_ne_eval_mollPoly`,
  `not_exists_poly_eq_literal_closedForm_mul_tsum`,
  `not_exists_poly_eq_literal_closedForm_mul_tsum_forall`.

## Formalization notes

On line 208 of `arXiv:0907.4056v1` (`main.tex`), after defining
$P_m^n(a) := \mathrm{closedForm}(n, m, a) \times \frac{1}{2n} \sum_{l=0}^{\infty} \cdots$ on
lines 201–203, the special case $n = 2$ states
$\mathrm{closedForm}(2, m, a) = \frac{\pi}{2} \frac{1}{(2(a+1))^{m+1/2}}$, which is the prefactor
multiplying $P_m(a)$ in Theorem 1 rather than its reciprocal
$\left(\frac{\pi}{2} \frac{1}{(2(a+1))^{m+1/2}}\right)^{-1} = \frac{2 (2(a+1))^{m+1/2}}{\pi}$ used
in `(Polypart)` (line 129). Multiplying the series by $\frac{\pi}{2 (2(a+1))^{m+1/2}}$ yields
$\frac{\pi^2}{2^{2m+3}(a+1)^{2m+1}} P_m(a)$ rather than a polynomial in $a$ for every $m$
(`not_exists_poly_eq_literal_closedForm_mul_tsum_forall`, generalizing the $m = 0$ case
`literal_closedForm_mul_tsum_zero_ne_eval_mollPoly` and
`not_exists_poly_eq_literal_closedForm_mul_tsum`), whereas multiplying by the reciprocal prefactor
recovers `(mollPoly m).eval a` for every $m$
(`inv_closedForm_two_mul_trinomial_tsum_eq_eval_mollPoly`).
-/

public section

namespace Papers.arxiv_0907_4056

open Filter MeasureTheory Polynomial Real Set
open scoped Nat Topology ENNReal NNReal

/-! ### Moll's polynomial $P_m(a)$ as a genuine `Polynomial ℝ` -/

/-- Moll's polynomial $P_m \in \mathbb{R}[X]$ of degree $m$ associated with the evaluation of
Moll's quartic integral:
$$P_m(a) = \frac{\binom{2m}{m}}{4^m}\,
  {}_2F_1\!\left(\begin{matrix}-m,\, m+1 \\ -m + 1/2\end{matrix}\,;\, \frac{a+1}{2}\right).$$ -/
noncomputable def mollPoly (m : ℕ) : Polynomial ℝ :=
  Polynomial.C (((2 * m).choose m : ℝ) / 4 ^ m) *
    ∑ k ∈ Finset.range (m + 1),
      Polynomial.C
        (ordinaryHypergeometricCoefficient (-(m : ℝ)) ((m : ℝ) + 1) (-(m : ℝ) + 1 / 2) k) *
        (Polynomial.C (1 / 2 : ℝ) * (Polynomial.X + 1)) ^ k

/-- Definitional unfolding of `mollPoly`. -/
theorem mollPoly_def (m : ℕ) :
    mollPoly m =
      Polynomial.C (((2 * m).choose m : ℝ) / 4 ^ m) *
        ∑ k ∈ Finset.range (m + 1),
          Polynomial.C
            (ordinaryHypergeometricCoefficient (-(m : ℝ)) ((m : ℝ) + 1) (-(m : ℝ) + 1 / 2) k) *
            (Polynomial.C (1 / 2 : ℝ) * (Polynomial.X + 1)) ^ k := by
  rfl

/-- Evaluating `mollPoly m` at `a : ℝ` reproduces the hypergeometric definition of $P_m(a)$. -/
@[simp, grind =]
theorem eval_mollPoly (m : ℕ) (a : ℝ) :
    (mollPoly m).eval a =
      ((2 * m).choose m : ℝ) / 4 ^ m *
        ₂F₁ (-(m : ℝ)) ((m : ℝ) + 1) (-(m : ℝ) + 1 / 2) ((a + 1) / 2) := by
  rw [mollPoly_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum,
    ordinaryHypergeometric_neg_nat_eq_sum m _ _ _
      (fun k _ ↦ ascPochhammer_eval_neg_nat_add_half_ne_zero m k)]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
    ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
  ring

/-- Evaluating `mollPoly m` at `a = -1` gives `((2 * m).choose m : ℝ) / 4 ^ m`. -/
theorem eval_mollPoly_neg_one (m : ℕ) :
    (mollPoly m).eval (-1) = ((2 * m).choose m : ℝ) / 4 ^ m := by
  rw [mollPoly_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum]
  have hsum :
      (∑ k ∈ Finset.range (m + 1),
        (Polynomial.C
          (ordinaryHypergeometricCoefficient
            (-(m : ℝ)) ((m : ℝ) + 1) (-(m : ℝ) + 1 / 2) k) *
          (Polynomial.C (1 / 2 : ℝ) * (Polynomial.X + 1)) ^ k).eval (-1)) = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp [ordinaryHypergeometricCoefficient]
    · intro k _ hk
      simp [hk]
    · intro h0
      exact (h0 (Finset.mem_range.mpr (Nat.zero_lt_succ m))).elim
  rw [hsum, mul_one]

/-- At `m = 0`, `mollPoly 0` is the constant polynomial `1`. -/
@[simp, grind =]
theorem mollPoly_zero : mollPoly 0 = 1 := by
  rw [mollPoly_def, Finset.sum_range_one]
  simp [ordinaryHypergeometricCoefficient]

/-- At `m = 1`, `mollPoly 1` equals `X + 3 / 2`. -/
@[simp, grind =]
theorem mollPoly_one : mollPoly 1 = Polynomial.X + Polynomial.C (3 / 2) := by
  rw [mollPoly_def, Finset.sum_range_succ, Finset.sum_range_one, Nat.cast_one]
  have hc0 : ordinaryHypergeometricCoefficient (-1 : ℝ) (1 + 1) (-1 + 1 / 2) 0 = 1 := by
    simp [ordinaryHypergeometricCoefficient]
  have hc1 : ordinaryHypergeometricCoefficient (-1 : ℝ) (1 + 1) (-1 + 1 / 2) 1 = 4 := by
    rw [ordinaryHypergeometricCoefficient]
    simp only [ascPochhammer_one, Nat.factorial_one, Nat.cast_one, inv_one, one_mul,
      Polynomial.eval_X]
    norm_num
  have hchoose : ((2 * 1).choose 1 : ℝ) / 4 ^ 1 = 1 / 2 := by norm_num
  rw [hc0, hc1, hchoose, pow_zero, pow_one, mul_one, ← Polynomial.C_1]
  have hring : Polynomial.C (1 / 2 : ℝ) *
      (Polynomial.C 1 + Polynomial.C 4 * (Polynomial.C (1 / 2 : ℝ) *
        (Polynomial.X + Polynomial.C 1))) =
      Polynomial.C (1 / 2 : ℝ) * Polynomial.C 1 +
        Polynomial.C (1 / 2 : ℝ) * Polynomial.C 4 * Polynomial.C (1 / 2 : ℝ) * Polynomial.X +
        Polynomial.C (1 / 2 : ℝ) * Polynomial.C 4 * Polynomial.C (1 / 2 : ℝ) * Polynomial.C 1 := by
    ring
  rw [hring]
  simp only [← Polynomial.C_mul]
  rw [add_right_comm, ← Polynomial.C_add]
  norm_num
  ring

/-- For every `m : ℕ`, `mollPoly m` has exact degree `m`. -/
@[simp, grind =]
theorem natDegree_mollPoly (m : ℕ) : (mollPoly m).natDegree = m := by
  apply le_antisymm
  · rw [mollPoly_def]
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
    have hk_le : k ≤ m := Finset.mem_range_succ_iff.mp hk
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    refine (Polynomial.natDegree_pow_le).trans ?_
    have hlin_deg : (Polynomial.C (1 / 2 : ℝ) * (Polynomial.X + 1)).natDegree ≤ 1 := by
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_C, zero_add,
        show (1 : Polynomial ℝ) = Polynomial.C 1 from Polynomial.C_1.symm,
        Polynomial.natDegree_X_add_C]
    exact (Nat.mul_le_mul_left k hlin_deg).trans (by omega)
  · suffices hcoeff : (mollPoly m).coeff m ≠ 0 by
      exact Polynomial.le_natDegree_of_ne_zero hcoeff
    rw [mollPoly_def, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    have hpre_ne : (((2 * m).choose m : ℝ) / 4 ^ m) ≠ 0 := by
      have hch_pos : 0 < (2 * m).choose m := Nat.choose_pos (by omega)
      positivity
    refine mul_ne_zero hpre_ne ?_
    rw [Finset.sum_eq_single m]
    · rw [Polynomial.coeff_C_mul]
      have hlin_eq : Polynomial.C (1 / 2 : ℝ) * (Polynomial.X + 1) =
          Polynomial.C (1 / 2 : ℝ) * Polynomial.X + Polynomial.C (1 / 2 : ℝ) := by ring
      have hdeg_lin : (Polynomial.C (1 / 2 : ℝ) * (Polynomial.X + 1)).natDegree = 1 := by
        rw [hlin_eq]
        compute_degree!
      have hlead_lin : (Polynomial.C (1 / 2 : ℝ) * (Polynomial.X + 1)).leadingCoeff = 1 / 2 := by
        rw [← Polynomial.coeff_natDegree, hdeg_lin, hlin_eq]
        simp
      have hpow_deg : ((Polynomial.C (1 / 2 : ℝ) * (Polynomial.X + 1)) ^ m).natDegree = m := by
        rw [Polynomial.natDegree_pow, hdeg_lin, mul_one]
      have hpow_coeff : ((Polynomial.C (1 / 2 : ℝ) * (Polynomial.X + 1)) ^ m).coeff m =
          (1 / 2 : ℝ) ^ m := by
        have hc := Polynomial.coeff_natDegree
          (p := (Polynomial.C (1 / 2 : ℝ) * (Polynomial.X + 1)) ^ m)
        rwa [hpow_deg, Polynomial.leadingCoeff_pow, hlead_lin] at hc
      rw [hpow_coeff]
      refine mul_ne_zero ?_ (by positivity)
      rw [ordinaryHypergeometricCoefficient]
      have hpoch_a : (ascPochhammer ℝ m).eval (-(m : ℝ)) ≠ 0 := by
        rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
        rintro ⟨j, hj_lt, hj⟩
        have hjm : (j : ℝ) = (m : ℝ) := by linarith
        have := Nat.cast_injective hjm
        omega
      have hpoch_b : 0 < (ascPochhammer ℝ m).eval ((m : ℝ) + 1) :=
        ascPochhammer_pos m ((m : ℝ) + 1) (by positivity)
      have hpoch_c : (ascPochhammer ℝ m).eval (-(m : ℝ) + 1 / 2) ≠ 0 :=
        ascPochhammer_eval_neg_nat_add_half_ne_zero m m
      have hm_fac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      exact mul_ne_zero
        (mul_ne_zero (mul_ne_zero (inv_ne_zero hm_fac) hpoch_a) hpoch_b.ne')
        (inv_ne_zero hpoch_c)
    · intro k hk hkm
      have hk_lt : k < m := lt_of_le_of_ne (Finset.mem_range_succ_iff.mp hk) hkm
      refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      refine Polynomial.natDegree_mul_le.trans_lt ?_
      rw [Polynomial.natDegree_C, zero_add]
      refine (Polynomial.natDegree_pow_le).trans_lt ?_
      have hlin_deg : (Polynomial.C (1 / 2 : ℝ) * (Polynomial.X + 1)).natDegree ≤ 1 := by
        refine Polynomial.natDegree_mul_le.trans ?_
        rw [Polynomial.natDegree_C, zero_add,
          show (1 : Polynomial ℝ) = Polynomial.C 1 from Polynomial.C_1.symm,
          Polynomial.natDegree_X_add_C]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left k hlin_deg) (by omega)
    · intro hm_not_mem
      exact (hm_not_mem (Finset.mem_range.mpr (Nat.lt_succ_self m))).elim

/-- Expresses `quarticIntegral m a` for `-1 < a` in terms of `mollPoly m`. -/
theorem quarticIntegral_eq_mollPoly (m : ℕ) {a : ℝ} (ha : -1 < a) :
    quarticIntegral m a =
      Real.pi / (2 * (2 * (a + 1)) ^ ((m : ℝ) + 1 / 2)) * (mollPoly m).eval a := by
  rw [quarticIntegral_eq_hypergeometric m ha, eval_mollPoly]
  have hpos : 0 < (2 * (a + 1)) ^ ((m : ℝ) + 1 / 2) :=
    Real.rpow_pos_of_pos (by linarith) _
  field_simp

/-! ### Power-series factorization, Newton's binomial theorem, and polynomial coefficients -/

/-- For `|a| < 1`, `(mollPoly m).eval a` equals
`2 ^ (m + 3 / 2) * (a + 1) ^ (m + 1 / 2) / (4 * π)` times the single-sum Gamma Maclaurin series of
Moll's quartic integral. -/
theorem eval_mollPoly_eq_tsum (m : ℕ) {a : ℝ} (ha : |a| < 1) :
    (mollPoly m).eval a =
      2 ^ ((m : ℝ) + 3 / 2) * (a + 1) ^ ((m : ℝ) + 1 / 2) / (4 * Real.pi) *
        ∑' l : ℕ,
          (-1 : ℝ) ^ l *
            (2 ^ l *
              Real.Gamma ((l : ℝ) / 2 - 3 / 4 + 1) *
              Real.Gamma ((m : ℝ) + (l : ℝ) / 2 - 1 / 4 + 1) /
              ((l ! : ℝ) * (m ! : ℝ))) *
            a ^ l := by
  let S : ℝ :=
    ∑' l : ℕ,
      (-1 : ℝ) ^ l *
        (2 ^ l *
          Real.Gamma ((l : ℝ) / 2 - 3 / 4 + 1) *
          Real.Gamma ((m : ℝ) + (l : ℝ) / 2 - 1 / 4 + 1) /
          ((l ! : ℝ) * (m ! : ℝ))) *
        a ^ l
  have ha_gt : -1 < a := (abs_lt.mp ha).1
  have ha1_pos : 0 < a + 1 := by linarith
  have h1 := quarticIntegral_eq_mollPoly m ha_gt
  have h2 : quarticIntegral m a = 1 / 4 * S := by
    rw [quarticIntegral_def, quartic_integral_eq_tsum m ha]
  have hpow2 : 2 * (2 * (a + 1)) ^ ((m : ℝ) + 1 / 2) =
      2 ^ ((m : ℝ) + 3 / 2) * (a + 1) ^ ((m : ℝ) + 1 / 2) := by
    rw [Real.mul_rpow zero_le_two ha1_pos.le, ← mul_assoc]
    congr 1
    nth_rw 1 [← Real.rpow_one 2]
    rw [← Real.rpow_add two_pos]
    congr 1
    ring
  rw [h2, hpow2] at h1
  change (mollPoly m).eval a =
    2 ^ ((m : ℝ) + 3 / 2) * (a + 1) ^ ((m : ℝ) + 1 / 2) / (4 * Real.pi) * S
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hrpow1_ne : (2 : ℝ) ^ ((m : ℝ) + 3 / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have hrpow2_ne : (a + 1) ^ ((m : ℝ) + 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos ha1_pos _).ne'
  field_simp at h1 ⊢
  linarith

/-- Newton's binomial series expansion (`HasSum` form) of `(1 + a) ^ (m + 1 / 2)` for `|a| < 1`. -/
theorem hasSum_one_add_rpow_half (m : ℕ) {a : ℝ} (ha : |a| < 1) :
    HasSum (fun k : ℕ ↦ Ring.choose ((m : ℝ) + 1 / 2) k * a ^ k)
      ((1 + a) ^ ((m : ℝ) + 1 / 2)) := by
  have hmem : a ∈ Metric.eball (0 : ℝ) 1 := by
    simpa [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_lt_one] using ha
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (m : ℝ) + 1 / 2)).hasSum hmem
  rw [zero_add] at h
  refine h.congr_fun fun k ↦ ?_
  simp only [binomialSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]

/-- Newton's binomial series evaluation (`tsum` form) of `(1 + a) ^ (m + 1 / 2)` for `|a| < 1`. -/
theorem one_add_rpow_half_eq_tsum (m : ℕ) {a : ℝ} (ha : |a| < 1) :
    (1 + a) ^ ((m : ℝ) + 1 / 2) =
      ∑' k : ℕ, Ring.choose ((m : ℝ) + 1 / 2) k * a ^ k :=
  (hasSum_one_add_rpow_half m ha).tsum_eq.symm

private lemma eq_of_eventually_hasSum_pow {c₁ c₂ : ℕ → ℝ} {f : ℝ → ℝ}
    (h₁ : ∀ᶠ a in 𝓝 (0 : ℝ), HasSum (fun n : ℕ ↦ c₁ n * a ^ n) (f a))
    (h₂ : ∀ᶠ a in 𝓝 (0 : ℝ), HasSum (fun n : ℕ ↦ c₂ n * a ^ n) (f a)) :
    c₁ = c₂ := by
  have hp₁ : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ c₁) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [h₁] with a ha
    simpa [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm] using ha
  have hp₂ : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ c₂) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [h₂] with a ha
    simpa [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm] using ha
  exact (FormalMultilinearSeries.ofScalars_series_eq_iff ℝ c₁ c₂).mp
    (hp₁.eq_formalMultilinearSeries hp₂)

private lemma summable_norm_quarticMaclaurinCoeff_mul_pow (m : ℕ) {a : ℝ} (ha : |a| < 1) :
    Summable (fun l : ℕ ↦ ‖quarticMaclaurinCoeff m l * a ^ l‖) := by
  have hneg : Summable (fun l : ℕ ↦ quarticMaclaurinCoeff m l * (-|a|) ^ l) := by
    have hlt : |(-|a|)| < 1 := by rwa [abs_neg, abs_abs]
    exact (hasSum_quarticMaclaurinCoeff m hlt).summable
  refine hneg.congr fun l ↦ ?_
  have hg1 : 0 < Real.Gamma ((l : ℝ) / 2 + 1 / 4) := Real.Gamma_pos_of_pos (by positivity)
  have hg2 : 0 < Real.Gamma ((m : ℝ) + (l : ℝ) / 2 + 3 / 4) :=
    Real.Gamma_pos_of_pos (by positivity)
  let A : ℝ := 1 / 4 *
    (2 ^ l * Real.Gamma ((l : ℝ) / 2 + 1 / 4) *
      Real.Gamma ((m : ℝ) + (l : ℝ) / 2 + 3 / 4) / ((l ! : ℝ) * (m ! : ℝ)))
  have hA_nn : 0 ≤ A := by dsimp [A]; positivity
  have hc_eq : quarticMaclaurinCoeff m l = (-1 : ℝ) ^ l * A := by
    rw [quarticMaclaurinCoeff_eq]
    dsimp [A]
    ring
  have hsign : (-1 : ℝ) ^ l * (-|a|) ^ l = |a| ^ l := by
    rw [← mul_pow]
    simp
  rw [hc_eq, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg hA_nn, abs_pow]
  calc
    (-1 : ℝ) ^ l * A * (-|a|) ^ l = A * ((-1 : ℝ) ^ l * (-|a|) ^ l) := by ring
    _ = A * |a| ^ l := by rw [hsign]

/-- **Cauchy-product formula for $d_n(m) = [a^n] P_m(a)$ (antidiagonal form)**: the `n`-th
coefficient of `mollPoly m` equals the finite convolution of the half-integer binomial coefficients
`Ring.choose (m + 1 / 2) k` with the Gamma Maclaurin coefficients. -/
theorem coeff_mollPoly_eq_sum_antidiagonal (m n : ℕ) :
    (mollPoly m).coeff n =
      2 ^ ((m : ℝ) + 3 / 2) / (4 * Real.pi) *
        ∑ kl ∈ Finset.antidiagonal n,
          Ring.choose ((m : ℝ) + 1 / 2) kl.1 *
            ((-1 : ℝ) ^ kl.2 *
              (2 ^ kl.2 *
                Real.Gamma ((kl.2 : ℝ) / 2 - 3 / 4 + 1) *
                Real.Gamma ((m : ℝ) + (kl.2 : ℝ) / 2 - 1 / 4 + 1) /
                ((kl.2 ! : ℝ) * (m ! : ℝ)))) := by
  let rawTerm : ℕ → ℝ := fun l ↦
    (-1 : ℝ) ^ l *
      (2 ^ l *
        Real.Gamma ((l : ℝ) / 2 - 3 / 4 + 1) *
        Real.Gamma ((m : ℝ) + (l : ℝ) / 2 - 1 / 4 + 1) /
        ((l ! : ℝ) * (m ! : ℝ)))
  let rhsCoeff : ℕ → ℝ := fun j ↦
    2 ^ ((m : ℝ) + 3 / 2) / (4 * Real.pi) *
      ∑ kl ∈ Finset.antidiagonal j, Ring.choose ((m : ℝ) + 1 / 2) kl.1 * rawTerm kl.2
  suffices hfun : (mollPoly m).coeff = rhsCoeff by
    exact congr_fun hfun n
  refine eq_of_eventually_hasSum_pow (f := (mollPoly m).eval) ?_ ?_
  · refine Filter.Eventually.of_forall fun a ↦ ?_
    rw [Polynomial.eval_eq_sum_range]
    exact hasSum_sum_of_ne_finset_zero fun k hk ↦ by
      have hgt : (mollPoly m).natDegree < k := by
        rw [Finset.mem_range] at hk
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with a ha_ball
    have ha : |a| < 1 := by simpa [Metric.mem_ball, dist_zero_right] using ha_ball
    let f₁ : ℕ → ℝ := fun k ↦ Ring.choose ((m : ℝ) + 1 / 2) k * a ^ k
    let f₂ : ℕ → ℝ := fun l ↦ rawTerm l * a ^ l
    have hf₁_norm : Summable (fun k ↦ ‖f₁ k‖) := by
      have hmem1 : a ∈ Metric.eball (0 : ℝ) 1 := by
        simpa [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
          ENNReal.ofReal_lt_one] using ha
      have hmem : a ∈ Metric.eball (0 : ℝ) (binomialSeries ℝ ((m : ℝ) + 1 / 2)).radius :=
        Metric.eball_subset_eball binomialSeries_radius_ge_one hmem1
      have h := (binomialSeries ℝ ((m : ℝ) + 1 / 2)).summable_norm_apply hmem
      refine h.congr fun k ↦ ?_
      simp only [f₁, binomialSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
        mul_comm]
    have hf₂_norm : Summable (fun l ↦ ‖f₂ l‖) := by
      have hq := (summable_norm_quarticMaclaurinCoeff_mul_pow m ha).mul_left (4 : ℝ)
      refine hq.congr fun l ↦ ?_
      have hrel : 4 * (quarticMaclaurinCoeff m l * a ^ l) = f₂ l := by
        dsimp [f₂, rawTerm]
        rw [quarticMaclaurinCoeff_def]
        ring
      rw [← hrel, norm_mul (4 : ℝ) _, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    have hsum_anti : Summable (fun j : ℕ ↦ ∑ kl ∈ Finset.antidiagonal j, f₁ kl.1 * f₂ kl.2) :=
      (summable_norm_sum_mul_antidiagonal_of_summable_norm hf₁_norm hf₂_norm).of_norm
    have hprod_tsum : (∑' k, f₁ k) * (∑' l, f₂ l) =
        ∑' j, ∑ kl ∈ Finset.antidiagonal j, f₁ kl.1 * f₂ kl.2 :=
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf₁_norm hf₂_norm
    have hhas : HasSum
        (fun j : ℕ ↦
          2 ^ ((m : ℝ) + 3 / 2) / (4 * Real.pi) *
            (∑ kl ∈ Finset.antidiagonal j, f₁ kl.1 * f₂ kl.2))
        (2 ^ ((m : ℝ) + 3 / 2) / (4 * Real.pi) * ((∑' k, f₁ k) * (∑' l, f₂ l))) := by
      rw [hprod_tsum]
      exact hsum_anti.hasSum.mul_left _
    have htarget : 2 ^ ((m : ℝ) + 3 / 2) / (4 * Real.pi) * ((∑' k, f₁ k) * (∑' l, f₂ l)) =
        (mollPoly m).eval a := by
      have hs₁ : ∑' k, f₁ k = (a + 1) ^ ((m : ℝ) + 1 / 2) := by
        rw [add_comm a 1]
        exact (one_add_rpow_half_eq_tsum m ha).symm
      rw [hs₁, eval_mollPoly_eq_tsum m ha]
      dsimp [f₂, rawTerm]
      ring
    rw [htarget] at hhas
    refine hhas.congr_fun fun j ↦ ?_
    dsimp [rhsCoeff, f₁, f₂]
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    have hadd : kl.1 + kl.2 = j := Finset.mem_antidiagonal.mp hkl
    rw [← hadd, pow_add]
    ring

/-- **Cauchy-product formula for $d_n(m) = [a^n] P_m(a)$ (range form)**: single-index finite sum
for the `n`-th coefficient of `mollPoly m`. -/
theorem coeff_mollPoly_eq_sum_range (m n : ℕ) :
    (mollPoly m).coeff n =
      2 ^ ((m : ℝ) + 3 / 2) / (4 * Real.pi) *
        ∑ l ∈ Finset.range (n + 1),
          Ring.choose ((m : ℝ) + 1 / 2) (n - l) *
            ((-1 : ℝ) ^ l *
              (2 ^ l *
                Real.Gamma ((l : ℝ) / 2 - 3 / 4 + 1) *
                Real.Gamma ((m : ℝ) + (l : ℝ) / 2 - 1 / 4 + 1) /
                ((l ! : ℝ) * (m ! : ℝ)))) := by
  rw [coeff_mollPoly_eq_sum_antidiagonal, ← Finset.Nat.sum_antidiagonal_swap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

/-! ### Special case $n = 2$ of the closing polynomial-part problem -/

/-- For `n = 2` and `|a| < 1`, multiplying the trinomial Maclaurin series by the reciprocal
`(π / 2 * (1 / (2 * (a + 1)) ^ (m + 1 / 2)))⁻¹` of the hypergeometric prefactor recovers the
polynomial `(mollPoly m).eval a`. -/
theorem inv_closedForm_two_mul_trinomial_tsum_eq_eval_mollPoly (m : ℕ) {a : ℝ} (ha : |a| < 1) :
    (Real.pi / 2 * (1 / (2 * (a + 1)) ^ ((m : ℝ) + 1 / 2)))⁻¹ *
        (1 / (2 * ((2 : ℤ) : ℝ)) *
          ∑' l : ℕ,
            (-1 : ℝ) ^ l *
              (((2 : ℤ) : ℝ) ^ l *
                Real.Gamma ((l : ℝ) / 2 -
                  (2 * ((2 : ℤ) : ℝ) - 1) / (2 * ((2 : ℤ) : ℝ)) + 1) *
                Real.Gamma ((l : ℝ) / 2 + (m : ℝ) - 1 / (2 * ((2 : ℤ) : ℝ)) + 1) /
                ((l ! : ℝ) * (m ! : ℝ))) *
              a ^ l) =
      (mollPoly m).eval a := by
  have ha2 : |((2 : ℤ) : ℝ) * a| < 2 := by
    rw [Int.cast_ofNat, abs_mul, abs_of_pos two_pos]
    linarith
  rw [← trinomial_integral_eq_tsum (by decide : (0 : ℤ) < 2) m ha2,
    ← trinomialIntegral_def, trinomialIntegral_two,
    quarticIntegral_eq_mollPoly m (abs_lt.mp ha).1]
  let P : ℝ := (2 * (a + 1)) ^ ((m : ℝ) + 1 / 2)
  have hP_pos : 0 < P := Real.rpow_pos_of_pos (by linarith [(abs_lt.mp ha).1]) _
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hP_ne : P ≠ 0 := hP_pos.ne'
  change (Real.pi / 2 * (1 / P))⁻¹ * (Real.pi / (2 * P) * (mollPoly m).eval a) =
    (mollPoly m).eval a
  field_simp

/-- At `n = 2`, `m = 0`, `a = 0` (`|0| < 1`), multiplying the trinomial series directly by
`π / 2 * (1 / (2 * (a + 1)) ^ (m + 1 / 2))` rather than its reciprocal yields `π ^ 2 / 8 ≠ 1 =
(mollPoly 0).eval 0`. -/
theorem literal_closedForm_mul_tsum_zero_ne_eval_mollPoly :
    (Real.pi / 2 * (1 / (2 * ((0 : ℝ) + 1)) ^ (((0 : ℕ) : ℝ) + 1 / 2))) *
        (1 / (2 * ((2 : ℤ) : ℝ)) *
          ∑' l : ℕ,
            (-1 : ℝ) ^ l *
              (((2 : ℤ) : ℝ) ^ l *
                Real.Gamma ((l : ℝ) / 2 -
                  (2 * ((2 : ℤ) : ℝ) - 1) / (2 * ((2 : ℤ) : ℝ)) + 1) *
                Real.Gamma ((l : ℝ) / 2 + ((0 : ℕ) : ℝ) - 1 / (2 * ((2 : ℤ) : ℝ)) + 1) /
                ((l ! : ℝ) * (0 ! : ℝ))) *
              (0 : ℝ) ^ l) ≠
      (mollPoly 0).eval 0 := by
  rw [← trinomial_integral_eq_tsum (by decide : (0 : ℤ) < 2) 0 (a := 0) (by norm_num),
    ← trinomialIntegral_def, trinomialIntegral_two, quarticIntegral_eq_mollPoly 0 (by norm_num),
    mollPoly_zero, Polynomial.eval_one]
  have hpow : (2 * ((0 : ℝ) + 1)) ^ (((0 : ℕ) : ℝ) + 1 / 2) = √2 := by
    rw [show (2 : ℝ) * (0 + 1) = 2 by norm_num, show ((0 : ℕ) : ℝ) + 1 / 2 = 1 / 2 by norm_num,
      Real.sqrt_eq_rpow]
  rw [hpow]
  have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have hval : (Real.pi / 2 * (1 / √2)) * (Real.pi / (2 * √2) * 1) = Real.pi ^ 2 / 8 := by
    have hrt_ne : (√2 : ℝ) ≠ 0 := by positivity
    field_simp
    nlinarith [hsq2]
  rw [hval]
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  intro heq
  nlinarith

/-- At `n = 2` and `m = 0`, there is no polynomial `Q : Polynomial ℝ` agreeing on `|a| < 1` with
the literal product `(π / 2 * (1 / (2 * (a + 1)) ^ (0 + 1 / 2))) * (1 / 4 * ∑' l, ...)`. -/
theorem not_exists_poly_eq_literal_closedForm_mul_tsum :
    ¬∃ Q : Polynomial ℝ, ∀ a : ℝ, |a| < 1 →
      Q.eval a =
        (Real.pi / 2 * (1 / (2 * (a + 1)) ^ (((0 : ℕ) : ℝ) + 1 / 2))) *
          (1 / (2 * ((2 : ℤ) : ℝ)) *
            ∑' l : ℕ,
              (-1 : ℝ) ^ l *
                (((2 : ℤ) : ℝ) ^ l *
                  Real.Gamma ((l : ℝ) / 2 -
                    (2 * ((2 : ℤ) : ℝ) - 1) / (2 * ((2 : ℤ) : ℝ)) + 1) *
                  Real.Gamma ((l : ℝ) / 2 + ((0 : ℕ) : ℝ) - 1 / (2 * ((2 : ℤ) : ℝ)) + 1) /
                  ((l ! : ℝ) * (0 ! : ℝ))) *
                a ^ l) := by
  rintro ⟨Q, hQ⟩
  have hpoly_id : ∀ a ∈ Set.Ioo (-1 : ℝ) 1,
      ((Polynomial.X + 1) * Q - Polynomial.C (Real.pi ^ 2 / 8)).eval a = 0 := by
    intro a ha_mem
    have ha : |a| < 1 := abs_lt.mpr ha_mem
    have ha2 : |((2 : ℤ) : ℝ) * a| < 2 := by
      rw [Int.cast_ofNat, abs_mul, abs_of_pos two_pos]
      linarith [ha_mem.1, ha_mem.2]
    have hval := hQ a ha
    rw [← trinomial_integral_eq_tsum (by decide : (0 : ℤ) < 2) 0 ha2,
      ← trinomialIntegral_def, trinomialIntegral_two, quarticIntegral_eq_mollPoly 0 ha_mem.1,
      mollPoly_zero, Polynomial.eval_one] at hval
    have hpos2 : 0 < 2 * (a + 1) := by linarith [ha_mem.1]
    let P : ℝ := (2 * (a + 1)) ^ (((0 : ℕ) : ℝ) + 1 / 2)
    have hP_sq : P * P = 2 * (a + 1) := by
      dsimp [P]
      rw [← Real.rpow_add hpos2]
      norm_num
    have hP_ne : P ≠ 0 := (Real.rpow_pos_of_pos hpos2 _).ne'
    have hval' : Q.eval a = (Real.pi / 2 * (1 / P)) * (Real.pi / (2 * P) * 1) := hval
    have hqa : (a + 1) * Q.eval a = Real.pi ^ 2 / 8 := by
      rw [hval']
      field_simp
      nlinarith [hP_sq]
    simp [hqa]
  let R : Polynomial ℝ := (Polynomial.X + 1) * Q - Polynomial.C (Real.pi ^ 2 / 8)
  have hR_zero : R = 0 := by
    by_contra hR_ne
    have hfin : (Set.Ioo (-1 : ℝ) 1).Finite := by
      refine R.roots.toFinset.finite_toSet.subset fun a ha ↦ ?_
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hR_ne, Polynomial.IsRoot]
      exact hpoly_id a ha
    exact Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1) hfin
  have heval_neg1 : R.eval (-1) = 0 := by rw [hR_zero, Polynomial.eval_zero]
  dsimp [R] at heval_neg1
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_C, neg_add_cancel, zero_mul, zero_sub,
    neg_eq_zero] at heval_neg1
  have hpi_pos : 0 < Real.pi ^ 2 / 8 := by positivity
  linarith

/-- At `n = 2`, for every `m : ℕ`, there is no polynomial `Q : Polynomial ℝ` agreeing on
`|a| < 1` with the literal product
`(π / 2 * (1 / (2 * (a + 1)) ^ (m + 1 / 2))) * (1 / 4 * ∑' l, ...)`. -/
theorem not_exists_poly_eq_literal_closedForm_mul_tsum_forall (m : ℕ) :
    ¬∃ Q : Polynomial ℝ, ∀ a : ℝ, |a| < 1 →
      Q.eval a =
        (Real.pi / 2 * (1 / (2 * (a + 1)) ^ ((m : ℝ) + 1 / 2))) *
          (1 / (2 * ((2 : ℤ) : ℝ)) *
            ∑' l : ℕ,
              (-1 : ℝ) ^ l *
                (((2 : ℤ) : ℝ) ^ l *
                  Real.Gamma ((l : ℝ) / 2 -
                    (2 * ((2 : ℤ) : ℝ) - 1) / (2 * ((2 : ℤ) : ℝ)) + 1) *
                  Real.Gamma ((l : ℝ) / 2 + (m : ℝ) - 1 / (2 * ((2 : ℤ) : ℝ)) + 1) /
                  ((l ! : ℝ) * (m ! : ℝ))) *
                a ^ l) := by
  rintro ⟨Q, hQ⟩
  have hpoly_id : ∀ a ∈ Set.Ioo (-1 : ℝ) 1,
      ((Polynomial.X + 1) ^ (2 * m + 1) * Q -
        Polynomial.C (Real.pi ^ 2 / 2 ^ (2 * m + 3)) * mollPoly m).eval a = 0 := by
    intro a ha_mem
    have ha : |a| < 1 := abs_lt.mpr ha_mem
    have ha2 : |((2 : ℤ) : ℝ) * a| < 2 := by
      rw [Int.cast_ofNat, abs_mul, abs_of_pos two_pos]
      linarith [ha_mem.1, ha_mem.2]
    have hval := hQ a ha
    rw [← trinomial_integral_eq_tsum (by decide : (0 : ℤ) < 2) m ha2,
      ← trinomialIntegral_def, trinomialIntegral_two,
      quarticIntegral_eq_mollPoly m ha_mem.1] at hval
    have ha1_pos : 0 < a + 1 := by linarith [ha_mem.1]
    have hpos2 : 0 < 2 * (a + 1) := by linarith
    let P : ℝ := (2 * (a + 1)) ^ ((m : ℝ) + 1 / 2)
    have hP_sq : P * P = 2 ^ (2 * m + 1) * (a + 1) ^ (2 * m + 1) := by
      dsimp [P]
      rw [← Real.rpow_add hpos2]
      have hexp : (m : ℝ) + 1 / 2 + ((m : ℝ) + 1 / 2) = ((2 * m + 1 : ℕ) : ℝ) := by
        push_cast
        ring
      rw [hexp, Real.rpow_natCast, mul_pow]
    have hP_ne : P ≠ 0 := (Real.rpow_pos_of_pos hpos2 _).ne'
    have hval' : Q.eval a =
        (Real.pi / 2 * (1 / P)) * (Real.pi / (2 * P) * (mollPoly m).eval a) := hval
    have hqa : (a + 1) ^ (2 * m + 1) * Q.eval a =
        Real.pi ^ 2 / 2 ^ (2 * m + 3) * (mollPoly m).eval a := by
      rw [hval']
      have hpow2 : (2 : ℝ) ^ (2 * m + 3) = 4 * 2 ^ (2 * m + 1) := by
        rw [show 2 * m + 3 = (2 * m + 1) + 2 by omega, pow_add]
        norm_num
        ring
      have ha1_pow_ne : (a + 1) ^ (2 * m + 1) ≠ 0 := pow_ne_zero _ ha1_pos.ne'
      rw [hpow2]
      field_simp
      rw [sq P, hP_sq]
      ring
    simp [hqa]
  let R : Polynomial ℝ :=
    (Polynomial.X + 1) ^ (2 * m + 1) * Q -
      Polynomial.C (Real.pi ^ 2 / 2 ^ (2 * m + 3)) * mollPoly m
  have hR_zero : R = 0 := by
    by_contra hR_ne
    have hfin : (Set.Ioo (-1 : ℝ) 1).Finite := by
      refine R.roots.toFinset.finite_toSet.subset fun a ha ↦ ?_
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hR_ne, Polynomial.IsRoot]
      exact hpoly_id a ha
    exact Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1) hfin
  have heval_neg1 : R.eval (-1) = 0 := by rw [hR_zero, Polynomial.eval_zero]
  dsimp [R] at heval_neg1
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C, neg_add_cancel,
    zero_pow (Nat.succ_ne_zero (2 * m)), zero_mul, zero_sub, neg_eq_zero,
    eval_mollPoly_neg_one] at heval_neg1
  have hch_pos : 0 < (2 * m).choose m := Nat.choose_pos (by omega)
  have hpos : 0 < Real.pi ^ 2 / 2 ^ (2 * m + 3) * (((2 * m).choose m : ℝ) / 4 ^ m) := by
    positivity
  linarith

end Papers.arxiv_0907_4056

end
