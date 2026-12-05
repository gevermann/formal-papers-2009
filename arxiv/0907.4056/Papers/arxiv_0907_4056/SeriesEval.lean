module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moa Apagodu, "Series Evaluation of a
   Quartic Integral", arXiv:0907.4056 (v1), https://arxiv.org/abs/0907.4056v1. Public domain
   dedication under CC Public Domain (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_0907_4056.Integrability
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Power Series Evaluations and Sharp Convergence Disks

This module formalizes the single-sum Gamma Maclaurin power series evaluations (`HasSum` and `tsum`
forms) of Moll's quartic integral
$$\int_{0}^{\infty} \frac{\mathrm{d}x}{(x^4 + 2 a x^2 + 1)^{m+1}}$$
and its one- and two-parameter trinomial generalizations
$$\int_{0}^{\infty} \frac{\mathrm{d}x}{(x^{2n} + n a x^n + 1)^{m+1}}, \qquad
  \int_{0}^{\infty} \frac{\mathrm{d}x}{(x^{2n} + \alpha a x^n + 1)^{m+1}},$$
together with divergence theorems outside the open convergence disk proving that `|(n : ℝ) * a| < 2`
(`|a| < 1` for `n = 2`, `|α * a| < 2` for parameter `α`) is the sharp open radius of convergence.

## Main declarations

- `Papers.arxiv_0907_4056.hasSum_trinomial_integral`,
  `Papers.arxiv_0907_4056.hasSum_trinomialMaclaurinCoeff`,
  `Papers.arxiv_0907_4056.trinomial_integral_eq_tsum`,
  `Papers.arxiv_0907_4056.trinomial_integral_nat_eq_tsum`: power series evaluation of the
  one-parameter generalized trinomial integral for `0 < n` and `|(n : ℝ) * a| < 2`.
- `Papers.arxiv_0907_4056.hasSum_quartic_integral`,
  `Papers.arxiv_0907_4056.hasSum_quarticMaclaurinCoeff`,
  `Papers.arxiv_0907_4056.quartic_integral_eq_tsum`: power series evaluation of Moll's quartic
  integral for `|a| < 1`.
- `Papers.arxiv_0907_4056.hasSum_paramTrinomial_integral`,
  `Papers.arxiv_0907_4056.paramTrinomial_integral_eq_tsum`,
  `Papers.arxiv_0907_4056.paramTrinomial_integral_nat_eq_tsum`: power series evaluation of the
  two-parameter trinomial integral for `0 < n` and `|α * a| < 2`.
- `Papers.arxiv_0907_4056.not_summable_trinomialMaclaurinCoeff_of_two_lt`,
  `Papers.arxiv_0907_4056.not_summable_quarticMaclaurinCoeff_of_one_lt`,
  `Papers.arxiv_0907_4056.not_summable_paramTrinomial_of_two_lt`: divergence of the Maclaurin
  power series outside the open convergence disk (`2 < |(n : ℝ) * a|`, `1 < |a|`, `2 < |α * a|`).

## Source correspondence

Corresponds to Moa Apagodu, *Series Evaluation of a Quartic Integral*, `arXiv:0907.4056v1`
(`main.tex`):
- Theorem 2 (lines 81–86): `hasSum_quartic_integral`, `hasSum_quarticMaclaurinCoeff`,
  `quartic_integral_eq_tsum`, `not_summable_quarticMaclaurinCoeff_of_one_lt`.
- Theorem 3 (lines 147–156): `hasSum_trinomial_integral`, `hasSum_trinomialMaclaurinCoeff`,
  `trinomial_integral_eq_tsum`, `trinomial_integral_nat_eq_tsum`,
  `not_summable_trinomialMaclaurinCoeff_of_two_lt`.
- Theorem 4 (lines 186–195): `hasSum_paramTrinomial_integral`, `paramTrinomial_integral_eq_tsum`,
  `paramTrinomial_integral_nat_eq_tsum`, `not_summable_paramTrinomial_of_two_lt`.

## Formalization notes

None for the theorem formulas in this module; the open disk `|(n : ℝ) * a| < 2` (`|a| < 1` for
`n = 2`, `|α * a| < 2` for parameter `α`) makes explicit the exact radius of convergence of the
Maclaurin series around `a = 0`.
-/

public section

namespace Papers.arxiv_0907_4056

open Filter MeasureTheory Real Set
open scoped Nat Topology

/-! ### Beta moments and generalized trinomial power series -/

private lemma hasSum_choose_mul_pow (m : ℕ) {z : ℝ} (hz : |z| < 1) :
    HasSum (fun l : ℕ ↦ ((m + l).choose m : ℝ) * z ^ l) (1 / (1 - z) ^ (m + 1)) := by
  have hz_ball : z ∈ Metric.eball (0 : ℝ) ‖(1 : ℝ)‖ₑ := by
    simpa [Metric.mem_eball, edist_dist, dist_zero_right, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_lt_one] using hz
  have hser := (Real.one_div_sub_pow_hasFPowerSeriesOnBall_zero m one_ne_zero).hasSum hz_ball
  simpa [mul_comm] using hser

private lemma integral_zpow_div_one_add_zpow_pow {n : ℤ} (hn : 0 < n) (m l : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), (x ^ n) ^ l / (x ^ (2 * n) + 1) ^ (m + l + 1) =
      1 / (2 * (n : ℝ)) *
        (Real.Gamma ((l : ℝ) / 2 - (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) + 1) *
          Real.Gamma ((l : ℝ) / 2 + (m : ℝ) - 1 / (2 * (n : ℝ)) + 1) /
          ((m + l)! : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Int.cast_pos.mpr hn
  have hn_ge_one : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let s : ℝ := (l : ℝ) + 1 / (n : ℝ)
  let r : ℝ := 2 * ((m : ℝ) + (l : ℝ) + 1)
  have hs_pos : 0 < s := by positivity
  have hinv_le : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ hn_ge_one hn_pos.le
  have hsr : s < r := by
    dsimp [s, r]
    linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) l]
  let g : ℝ → ℝ := fun y ↦ y ^ (s - 1) * (1 + y ^ 2) ^ (-r / 2)
  have hsub := integral_comp_rpow_Ioi_of_pos (g := g) hn_pos
  have hbeta := TauCeti.integral_rpow_mul_one_add_sq_rpow (s := s) (r := r) hs_pos hsr
  have hcongr : ∫ x in Set.Ioi (0 : ℝ), ((n : ℝ) * x ^ ((n : ℝ) - 1)) • g (x ^ (n : ℝ)) =
      (n : ℝ) * ∫ x in Set.Ioi (0 : ℝ), (x ^ n) ^ l / (x ^ (2 * n) + 1) ^ (m + l + 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx_pos : 0 < x := mem_Ioi.mp hx
    have hpow1 : x ^ ((n : ℝ) - 1) * (x ^ (n : ℝ)) ^ (s - 1) = (x ^ n) ^ l := by
      rw [← Real.rpow_mul hx_pos.le, ← Real.rpow_add hx_pos]
      have hexp : (n : ℝ) - 1 + (n : ℝ) * (s - 1) = (n : ℝ) * (l : ℝ) := by
        dsimp [s]
        field_simp
        ring
      rw [hexp, Real.rpow_mul hx_pos.le, Real.rpow_intCast, Real.rpow_natCast]
    have hpow2 : (1 + (x ^ (n : ℝ)) ^ 2) ^ (-r / 2) =
        ((x ^ (2 * n) + 1) ^ (m + l + 1))⁻¹ := by
      have hx2n : 1 + (x ^ (n : ℝ)) ^ 2 = x ^ (2 * n) + 1 := by
        rw [Real.rpow_intCast, mul_comm 2 n, zpow_mul, zpow_two, sq]
        ring
      have hpos_base : 0 < x ^ (2 * n) + 1 := by
        have : 0 < x ^ (2 * n) := zpow_pos hx_pos (2 * n)
        linarith
      have hexp : -r / 2 = -((m + l + 1 : ℕ) : ℝ) := by
        dsimp [r]
        push_cast
        ring
      rw [hx2n, hexp, Real.rpow_neg hpos_base.le, Real.rpow_natCast]
    dsimp [g]
    rw [mul_assoc (n : ℝ), ← mul_assoc (x ^ ((n : ℝ) - 1)), hpow1, hpow2, div_eq_mul_inv]
  have hint_eq : ∫ x in Set.Ioi (0 : ℝ), (x ^ n) ^ l / (x ^ (2 * n) + 1) ^ (m + l + 1) =
      1 / (2 * (n : ℝ)) * ProbabilityTheory.beta (s / 2) ((r - s) / 2) := by
    rw [hcongr, hbeta] at hsub
    field_simp at hsub ⊢
    linarith
  rw [hint_eq, ProbabilityTheory.beta]
  have hs2 : s / 2 = (l : ℝ) / 2 - (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) + 1 := by
    dsimp [s]
    field_simp
    ring
  have hrs2 : (r - s) / 2 = (l : ℝ) / 2 + (m : ℝ) - 1 / (2 * (n : ℝ)) + 1 := by
    dsimp [s, r]
    field_simp
    ring
  have hsum_sr : s / 2 + (r - s) / 2 = ((m + l : ℕ) : ℝ) + 1 := by
    dsimp [r]
    push_cast
    ring
  rw [hsum_sr, Real.Gamma_nat_eq_factorial, hs2, hrs2]

/-- Power series expansion (`HasSum` form) of the generalized trinomial integral on `(0, ∞)` for
`0 < n` and `|(n : ℝ) * a| < 2`. -/
theorem hasSum_trinomial_integral {n : ℤ} (hn : 0 < n) (m : ℕ) {a : ℝ}
    (ha : |(n : ℝ) * a| < 2) :
    HasSum
      (fun l : ℕ ↦
        1 / (2 * (n : ℝ)) *
          ((-1 : ℝ) ^ l *
            ((n : ℝ) ^ l *
              Real.Gamma ((l : ℝ) / 2 - (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) + 1) *
              Real.Gamma ((l : ℝ) / 2 + (m : ℝ) - 1 / (2 * (n : ℝ)) + 1) /
              ((l ! : ℝ) * (m ! : ℝ))) *
            a ^ l))
      (∫ x in Set.Ioi (0 : ℝ), 1 / (x ^ (2 * n) + (n : ℝ) * a * x ^ n + 1) ^ (m + 1)) := by
  let c : ℝ := (n : ℝ) * a
  have hc : |c| < 2 := ha
  have hc2 : |(|c| / 2)| < 1 := by
    rw [abs_of_nonneg (by positivity)]
    linarith
  let F : ℕ → ℝ → ℝ := fun l x ↦
    ((-1 : ℝ) ^ l * (n : ℝ) ^ l * ((m + l).choose m : ℝ) * a ^ l) *
      ((x ^ n) ^ l / (x ^ (2 * n) + 1) ^ (m + l + 1))
  let bound : ℕ → ℝ → ℝ := fun l x ↦
    (((m + l).choose m : ℝ) * (|c| / 2) ^ l) * (1 / (x ^ (2 * n) + 1) ^ (m + 1))
  have hbase_int : MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ 1 / (x ^ (2 * n) + 1) ^ (m + 1)) (Set.Ioi 0) := by
    have h0 := (integrableOn_trinomial_int_iff n m 0).mpr ⟨hn, by norm_num⟩
    simpa using h0
  have hsum_coeff : HasSum (fun l : ℕ ↦ ((m + l).choose m : ℝ) * (|c| / 2) ^ l)
      (1 / (1 - |c| / 2) ^ (m + 1)) :=
    hasSum_choose_mul_pow m hc2
  have hratio : ∀ x : ℝ, 0 < x → x ^ n / (x ^ (2 * n) + 1) ≤ 1 / 2 := by
    intro x hx
    have hxn_pos : 0 < x ^ n := zpow_pos hx n
    have hx2n_pos : 0 < x ^ (2 * n) + 1 := by
      have : 0 < x ^ (2 * n) := zpow_pos hx (2 * n)
      linarith
    have hsq : 2 * x ^ n ≤ x ^ (2 * n) + 1 := by
      have : 0 ≤ (x ^ n - 1) ^ 2 := sq_nonneg _
      have hx2 : x ^ (2 * n) = (x ^ n) ^ 2 := by
        rw [mul_comm 2 n, zpow_mul, zpow_two, sq]
      linarith
    rw [div_le_div_iff₀ hx2n_pos two_pos]
    linarith
  have hdom : HasSum (fun l : ℕ ↦ ∫ x in Set.Ioi (0 : ℝ), F l x)
      (∫ x in Set.Ioi (0 : ℝ), 1 / (x ^ (2 * n) + (n : ℝ) * a * x ^ n + 1) ^ (m + 1)) := by
    refine hasSum_integral_of_dominated_convergence bound ?_ ?_ ?_ ?_ ?_
    · intro l
      have hmeas : Measurable (F l) := by
        dsimp [F]
        fun_prop
      exact hmeas.aestronglyMeasurable
    · intro l
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx_pos : 0 < x := mem_Ioi.mp hx
      have hxn_pos : 0 < x ^ n := zpow_pos hx_pos n
      have hx2n_pos : 0 < x ^ (2 * n) + 1 := by
        have : 0 < x ^ (2 * n) := zpow_pos hx_pos (2 * n)
        linarith
      have hr_le : |c| * (x ^ n / (x ^ (2 * n) + 1)) ≤ |c| / 2 := by
        calc
          |c| * (x ^ n / (x ^ (2 * n) + 1)) ≤ |c| * (1 / 2) :=
            mul_le_mul_of_nonneg_left (hratio x hx_pos) (abs_nonneg c)
          _ = |c| / 2 := by ring
      have hFeq : F l x = (((m + l).choose m : ℝ) * (-c * (x ^ n / (x ^ (2 * n) + 1))) ^ l) *
          (1 / (x ^ (2 * n) + 1) ^ (m + 1)) := by
        dsimp [F, c]
        rw [show m + l + 1 = l + (m + 1) by omega, pow_add (x ^ (2 * n) + 1) l (m + 1),
          mul_pow, div_pow]
        field_simp
        ring
      have hrewrite : ‖F l x‖ =
          (((m + l).choose m : ℝ) * (|c| * (x ^ n / (x ^ (2 * n) + 1))) ^ l) *
            (1 / (x ^ (2 * n) + 1) ^ (m + 1)) := by
        rw [hFeq, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_mul, abs_neg,
          abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (div_pos hxn_pos hx2n_pos),
          abs_of_pos (one_div_pos.mpr (pow_pos hx2n_pos (m + 1)))]
      rw [hrewrite]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      exact pow_le_pow_left₀ (by positivity) hr_le l
    · filter_upwards with x
      exact hsum_coeff.mul_right (1 / (x ^ (2 * n) + 1) ^ (m + 1)) |>.summable
    · have htsum : (fun x : ℝ ↦ ∑' l : ℕ, bound l x) =
          fun x : ℝ ↦ (1 / (1 - |c| / 2) ^ (m + 1)) * (1 / (x ^ (2 * n) + 1) ^ (m + 1)) := by
        ext x
        exact (hsum_coeff.mul_right (1 / (x ^ (2 * n) + 1) ^ (m + 1))).tsum_eq
      rw [htsum]
      exact hbase_int.const_mul _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx_pos : 0 < x := mem_Ioi.mp hx
      have hx2n_pos : 0 < x ^ (2 * n) + 1 := by
        have : 0 < x ^ (2 * n) := zpow_pos hx_pos (2 * n)
        linarith
      let u : ℝ := -c * x ^ n / (x ^ (2 * n) + 1)
      have hu_lt : |u| < 1 := by
        have hxn_pos : 0 < x ^ n := zpow_pos hx_pos n
        have hu_le : |u| ≤ |c| / 2 := by
          dsimp [u]
          rw [abs_div, abs_mul, abs_neg, abs_of_pos hxn_pos, abs_of_pos hx2n_pos, mul_div_assoc]
          calc
            |c| * (x ^ n / (x ^ (2 * n) + 1)) ≤ |c| * (1 / 2) :=
              mul_le_mul_of_nonneg_left (hratio x hx_pos) (abs_nonneg c)
            _ = |c| / 2 := by ring
        linarith
      have hpt := (hasSum_choose_mul_pow m hu_lt).mul_left (1 / (x ^ (2 * n) + 1) ^ (m + 1))
      have htarget : 1 / (x ^ (2 * n) + 1) ^ (m + 1) * (1 / (1 - u) ^ (m + 1)) =
          1 / (x ^ (2 * n) + (n : ℝ) * a * x ^ n + 1) ^ (m + 1) := by
        have hden : (x ^ (2 * n) + 1) * (1 - u) = x ^ (2 * n) + (n : ℝ) * a * x ^ n + 1 := by
          dsimp [u, c]
          field_simp
          ring
        rw [one_div_mul_one_div, ← mul_pow, hden]
      rw [htarget] at hpt
      refine hpt.congr_fun fun l ↦ ?_
      dsimp [F, u, c]
      rw [show m + l + 1 = (m + 1) + l by omega, pow_add (x ^ (2 * n) + 1) (m + 1) l, div_pow]
      field_simp
      ring
  refine hdom.congr_fun fun l ↦ ?_
  dsimp [F]
  rw [integral_const_mul, integral_zpow_div_one_add_zpow_pow hn m l]
  have hfac : ((m + l)! : ℝ) = ((m + l).choose m : ℝ) * (l ! : ℝ) * (m ! : ℝ) := by
    have hnat := (Nat.add_choose_mul_factorial_mul_factorial l m).symm
    rw [add_comm l m] at hnat
    exact_mod_cast hnat
  have hchoose_ne : ((m + l).choose m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right m l)).ne'
  have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hl_ne : (l ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  have hn_ne : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn.ne'
  rw [hfac]
  field_simp

/-- Power series expansion of the generalized trinomial integral in terms of
`trinomialMaclaurinCoeff` for `0 < n` and `|(n : ℝ) * a| < 2`. -/
theorem hasSum_trinomialMaclaurinCoeff {n : ℤ} (hn : 0 < n) (m : ℕ) {a : ℝ}
    (ha : |(n : ℝ) * a| < 2) :
    HasSum (fun l : ℕ ↦ trinomialMaclaurinCoeff n m l * a ^ l)
      (∫ x in Set.Ioi (0 : ℝ), 1 / (x ^ (2 * n) + (n : ℝ) * a * x ^ n + 1) ^ (m + 1)) := by
  refine (hasSum_trinomial_integral hn m ha).congr_fun fun l ↦ ?_
  rw [trinomialMaclaurinCoeff_def, mul_assoc]

/-- `tsum` evaluation of the generalized trinomial integral on `(0, ∞)` for integer exponent
`0 < n` and `|(n : ℝ) * a| < 2`. -/
theorem trinomial_integral_eq_tsum {n : ℤ} (hn : 0 < n) (m : ℕ) {a : ℝ}
    (ha : |(n : ℝ) * a| < 2) :
    ∫ x in Set.Ioi (0 : ℝ), 1 / (x ^ (2 * n) + (n : ℝ) * a * x ^ n + 1) ^ (m + 1) =
      1 / (2 * (n : ℝ)) *
        ∑' l : ℕ,
          (-1 : ℝ) ^ l *
            ((n : ℝ) ^ l *
              Real.Gamma ((l : ℝ) / 2 - (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) + 1) *
              Real.Gamma ((l : ℝ) / 2 + (m : ℝ) - 1 / (2 * (n : ℝ)) + 1) /
              ((l ! : ℝ) * (m ! : ℝ))) *
            a ^ l := by
  rw [← (hasSum_trinomial_integral hn m ha).tsum_eq, tsum_mul_left]

/-- `tsum` evaluation of the generalized trinomial integral on `(0, ∞)` for natural-number exponent
`0 < n` and `|(n : ℝ) * a| < 2`. -/
theorem trinomial_integral_nat_eq_tsum {n : ℕ} (hn : 0 < n) (m : ℕ) {a : ℝ}
    (ha : |(n : ℝ) * a| < 2) :
    ∫ x in Set.Ioi (0 : ℝ), 1 / (x ^ (2 * n) + (n : ℝ) * a * x ^ n + 1) ^ (m + 1) =
      1 / (2 * (n : ℝ)) *
        ∑' l : ℕ,
          (-1 : ℝ) ^ l *
            ((n : ℝ) ^ l *
              Real.Gamma ((l : ℝ) / 2 - (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) + 1) *
              Real.Gamma ((l : ℝ) / 2 + (m : ℝ) - 1 / (2 * (n : ℝ)) + 1) /
              ((l ! : ℝ) * (m ! : ℝ))) *
            a ^ l := by
  have hn' : (0 : ℤ) < (n : ℤ) := by omega
  have ha' : |((n : ℤ) : ℝ) * a| < 2 := by simpa using ha
  have h := trinomial_integral_eq_tsum hn' m ha'
  have hint : ∫ x in Set.Ioi (0 : ℝ),
        1 / (x ^ (2 * (n : ℤ)) + ((n : ℤ) : ℝ) * a * x ^ (n : ℤ) + 1) ^ (m + 1) =
      ∫ x in Set.Ioi (0 : ℝ), 1 / (x ^ (2 * n) + (n : ℝ) * a * x ^ n + 1) ^ (m + 1) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    have h2n : (2 * (n : ℤ)) = ((2 * n : ℕ) : ℤ) := by push_cast; rfl
    rw [h2n, zpow_natCast, zpow_natCast, Int.cast_natCast]
  rw [← hint, h, Int.cast_natCast]

/-! ### Moll's quartic integral (`n = 2`) -/

/-- Power series expansion (`HasSum` form) of Moll's quartic integral on `(0, ∞)` for `|a| < 1`. -/
theorem hasSum_quartic_integral (m : ℕ) {a : ℝ} (ha : |a| < 1) :
    HasSum
      (fun l : ℕ ↦
        1 / 4 *
          ((-1 : ℝ) ^ l *
            (2 ^ l *
              Real.Gamma ((l : ℝ) / 2 - 3 / 4 + 1) *
              Real.Gamma ((m : ℝ) + (l : ℝ) / 2 - 1 / 4 + 1) /
              ((l ! : ℝ) * (m ! : ℝ))) *
            a ^ l))
      (∫ x in Set.Ioi (0 : ℝ), 1 / (x ^ 4 + 2 * a * x ^ 2 + 1) ^ (m + 1)) := by
  have ha2 : |((2 : ℤ) : ℝ) * a| < 2 := by
    rw [Int.cast_ofNat, abs_mul, abs_of_pos two_pos]
    linarith
  have h := hasSum_trinomial_integral (by decide : (0 : ℤ) < 2) m ha2
  have hint : ∫ x in Set.Ioi (0 : ℝ),
        1 / (x ^ (2 * (2 : ℤ)) + ((2 : ℤ) : ℝ) * a * x ^ (2 : ℤ) + 1) ^ (m + 1) =
      ∫ x in Set.Ioi (0 : ℝ), 1 / (x ^ 4 + 2 * a * x ^ 2 + 1) ^ (m + 1) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    norm_num
  rw [← hint]
  refine h.congr_fun fun l ↦ ?_
  have h1 : (l : ℝ) / 2 - (2 * ((2 : ℤ) : ℝ) - 1) / (2 * ((2 : ℤ) : ℝ)) + 1 =
      (l : ℝ) / 2 - 3 / 4 + 1 := by norm_num
  have h2 : (l : ℝ) / 2 + (m : ℝ) - 1 / (2 * ((2 : ℤ) : ℝ)) + 1 =
      (m : ℝ) + (l : ℝ) / 2 - 1 / 4 + 1 := by
    norm_num
    ring
  rw [h1, h2]
  norm_num

/-- Power series expansion of Moll's quartic integral in terms of `quarticMaclaurinCoeff` for
`|a| < 1`. -/
theorem hasSum_quarticMaclaurinCoeff (m : ℕ) {a : ℝ} (ha : |a| < 1) :
    HasSum (fun l : ℕ ↦ quarticMaclaurinCoeff m l * a ^ l)
      (∫ x in Set.Ioi (0 : ℝ), 1 / (x ^ 4 + 2 * a * x ^ 2 + 1) ^ (m + 1)) := by
  refine (hasSum_quartic_integral m ha).congr_fun fun l ↦ ?_
  rw [quarticMaclaurinCoeff_def, mul_assoc]

/-- `tsum` evaluation of Moll's quartic integral on `(0, ∞)` for `|a| < 1`. -/
theorem quartic_integral_eq_tsum (m : ℕ) {a : ℝ} (ha : |a| < 1) :
    ∫ x in Set.Ioi (0 : ℝ), 1 / (x ^ 4 + 2 * a * x ^ 2 + 1) ^ (m + 1) =
      1 / 4 *
        ∑' l : ℕ,
          (-1 : ℝ) ^ l *
            (2 ^ l *
              Real.Gamma ((l : ℝ) / 2 - 3 / 4 + 1) *
              Real.Gamma ((m : ℝ) + (l : ℝ) / 2 - 1 / 4 + 1) /
              ((l ! : ℝ) * (m ! : ℝ))) *
            a ^ l := by
  rw [← (hasSum_quartic_integral m ha).tsum_eq, tsum_mul_left]

/-! ### Two-parameter trinomial generalization -/

/-- Power series expansion (`HasSum` form) of the two-parameter trinomial integral on `(0, ∞)` for
`0 < n` and `|α * a| < 2`. -/
theorem hasSum_paramTrinomial_integral {n : ℤ} (hn : 0 < n) (m : ℕ) (α : ℝ) {a : ℝ}
    (ha : |α * a| < 2) :
    HasSum
      (fun l : ℕ ↦
        1 / 2 *
          ((-1 : ℝ) ^ l * (n : ℝ) ^ ((l : ℤ) - 1) * (α / (n : ℝ)) ^ l *
            (Real.Gamma ((l : ℝ) / 2 - (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) + 1) *
              Real.Gamma ((l : ℝ) / 2 + (m : ℝ) - 1 / (2 * (n : ℝ)) + 1) /
              ((l ! : ℝ) * (m ! : ℝ))) *
            a ^ l))
      (∫ x in Set.Ioi (0 : ℝ), 1 / (x ^ (2 * n) + α * a * x ^ n + 1) ^ (m + 1)) := by
  have hn_ne : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn.ne'
  have hmul : (n : ℝ) * (α * a / (n : ℝ)) = α * a := mul_div_cancel₀ (α * a) hn_ne
  have ha' : |(n : ℝ) * (α * a / (n : ℝ))| < 2 := by rwa [hmul]
  have h := hasSum_trinomial_integral hn m ha'
  simp_rw [hmul] at h
  refine h.congr_fun fun l ↦ ?_
  have hzpow : (n : ℝ) ^ ((l : ℤ) - 1) = (n : ℝ) ^ l / (n : ℝ) := by
    rw [zpow_sub₀ hn_ne, zpow_natCast, zpow_one]
  have hapow : (α * a / (n : ℝ)) ^ l = (α / (n : ℝ)) ^ l * a ^ l := by
    rw [show α * a / (n : ℝ) = α / (n : ℝ) * a by ring, mul_pow]
  rw [hzpow, hapow]
  field_simp

/-- `tsum` evaluation of the two-parameter trinomial integral on `(0, ∞)` for integer exponent
`0 < n` and `|α * a| < 2`. -/
theorem paramTrinomial_integral_eq_tsum {n : ℤ} (hn : 0 < n) (m : ℕ) (α : ℝ) {a : ℝ}
    (ha : |α * a| < 2) :
    ∫ x in Set.Ioi (0 : ℝ), 1 / (x ^ (2 * n) + α * a * x ^ n + 1) ^ (m + 1) =
      1 / 2 *
        ∑' l : ℕ,
          (-1 : ℝ) ^ l * (n : ℝ) ^ ((l : ℤ) - 1) * (α / (n : ℝ)) ^ l *
            (Real.Gamma ((l : ℝ) / 2 - (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) + 1) *
              Real.Gamma ((l : ℝ) / 2 + (m : ℝ) - 1 / (2 * (n : ℝ)) + 1) /
              ((l ! : ℝ) * (m ! : ℝ))) *
            a ^ l := by
  rw [← (hasSum_paramTrinomial_integral hn m α ha).tsum_eq, tsum_mul_left]

/-- `tsum` evaluation of the two-parameter trinomial integral on `(0, ∞)` for natural-number
exponent `0 < n` and `|α * a| < 2`. -/
theorem paramTrinomial_integral_nat_eq_tsum {n : ℕ} (hn : 0 < n) (m : ℕ) (α : ℝ) {a : ℝ}
    (ha : |α * a| < 2) :
    ∫ x in Set.Ioi (0 : ℝ), 1 / (x ^ (2 * n) + α * a * x ^ n + 1) ^ (m + 1) =
      1 / 2 *
        ∑' l : ℕ,
          (-1 : ℝ) ^ l * (n : ℝ) ^ ((l : ℤ) - 1) * (α / (n : ℝ)) ^ l *
            (Real.Gamma ((l : ℝ) / 2 - (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) + 1) *
              Real.Gamma ((l : ℝ) / 2 + (m : ℝ) - 1 / (2 * (n : ℝ)) + 1) /
              ((l ! : ℝ) * (m ! : ℝ))) *
            a ^ l := by
  have hn' : (0 : ℤ) < (n : ℤ) := by omega
  have h := paramTrinomial_integral_eq_tsum hn' m α ha
  have hint : ∫ x in Set.Ioi (0 : ℝ),
        1 / (x ^ (2 * (n : ℤ)) + α * a * x ^ (n : ℤ) + 1) ^ (m + 1) =
      ∫ x in Set.Ioi (0 : ℝ), 1 / (x ^ (2 * n) + α * a * x ^ n + 1) ^ (m + 1) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    have h2n : (2 * (n : ℤ)) = ((2 * n : ℕ) : ℤ) := by push_cast; rfl
    rw [h2n, zpow_natCast, zpow_natCast]
  rw [← hint, h, Int.cast_natCast]

/-! ### Sharpness of the open convergence disk -/

private lemma abs_trinomialMaclaurinCoeff_pos {n : ℤ} (hn : 0 < n) (m l : ℕ) :
    0 < |trinomialMaclaurinCoeff n m l| := by
  have hn_pos : (0 : ℝ) < n := Int.cast_pos.mpr hn
  have hn_ge_one : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hg1 : 0 < Real.Gamma ((l : ℝ) / 2 + 1 / (2 * (n : ℝ))) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hg2 : 0 < Real.Gamma ((l : ℝ) / 2 + (m : ℝ) + 1 - 1 / (2 * (n : ℝ))) := by
    have hinv_le : 1 / (2 * (n : ℝ)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le two_pos (by linarith)
    exact Real.Gamma_pos_of_pos
      (by linarith [Nat.cast_nonneg (α := ℝ) l, Nat.cast_nonneg (α := ℝ) m])
  rw [trinomialMaclaurinCoeff_eq_of_pos hn m l, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul]
  positivity

private lemma abs_trinomialMaclaurinCoeff_step_ge {n : ℤ} (hn : 0 < n) (m l : ℕ) :
    ((n : ℝ) ^ 2 / 4 * ((l : ℝ) / ((l : ℝ) + 2))) * |trinomialMaclaurinCoeff n m l| ≤
      |trinomialMaclaurinCoeff n m (l + 2)| := by
  have hn_pos : (0 : ℝ) < n := Int.cast_pos.mpr hn
  have hn_ge_one : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let u : ℝ := (l : ℝ) / 2 + 1 / (2 * (n : ℝ))
  let v : ℝ := (l : ℝ) / 2 + (m : ℝ) + 1 - 1 / (2 * (n : ℝ))
  have hu_pos : 0 < u := by positivity
  have hinv_le : 1 / (2 * (n : ℝ)) ≤ 1 / 2 :=
    one_div_le_one_div_of_le two_pos (by linarith)
  have hv_pos : 0 < v := by
    dsimp [v]
    linarith [Nat.cast_nonneg (α := ℝ) l, Nat.cast_nonneg (α := ℝ) m]
  have hu_ge : (l : ℝ) / 2 ≤ u := by
    dsimp [u]
    linarith [div_pos one_pos (mul_pos two_pos hn_pos)]
  have hv_ge : ((l : ℝ) + 1) / 2 ≤ v := by
    dsimp [v]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have huv_ge : (l : ℝ) * ((l : ℝ) + 1) / 4 ≤ u * v := by
    have hmul : ((l : ℝ) / 2) * (((l : ℝ) + 1) / 2) ≤ u * v :=
      mul_le_mul hu_ge hv_ge (by positivity) hu_pos.le
    linarith
  have hratio : |trinomialMaclaurinCoeff n m (l + 2)| =
      ((n : ℝ) ^ 2 * (u * v) / (((l : ℝ) + 2) * ((l : ℝ) + 1))) *
        |trinomialMaclaurinCoeff n m l| := by
    rw [trinomialMaclaurinCoeff_eq_of_pos hn m (l + 2), trinomialMaclaurinCoeff_eq_of_pos hn m l]
    have hu_shift : ((l + 2 : ℕ) : ℝ) / 2 + 1 / (2 * (n : ℝ)) = u + 1 := by
      dsimp [u]; push_cast; ring
    have hv_shift : ((l + 2 : ℕ) : ℝ) / 2 + (m : ℝ) + 1 - 1 / (2 * (n : ℝ)) = v + 1 := by
      dsimp [v]; push_cast; ring
    have hfac : ((l + 2)! : ℝ) = ((l : ℝ) + 2) * ((l : ℝ) + 1) * (l ! : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have hg1 : 0 < Real.Gamma u := Real.Gamma_pos_of_pos hu_pos
    have hg2 : 0 < Real.Gamma v := Real.Gamma_pos_of_pos hv_pos
    change |1 / (2 * (n : ℝ)) *
          ((-1 : ℝ) ^ (l + 2) *
            ((n : ℝ) ^ (l + 2) *
              Real.Gamma (((l + 2 : ℕ) : ℝ) / 2 + 1 / (2 * (n : ℝ))) *
              Real.Gamma (((l + 2 : ℕ) : ℝ) / 2 + (m : ℝ) + 1 - 1 / (2 * (n : ℝ))) /
              (((l + 2)! : ℝ) * (m ! : ℝ))))| =
        ((n : ℝ) ^ 2 * (u * v) / (((l : ℝ) + 2) * ((l : ℝ) + 1))) *
          |1 / (2 * (n : ℝ)) *
            ((-1 : ℝ) ^ l *
              ((n : ℝ) ^ l * Real.Gamma u * Real.Gamma v / ((l ! : ℝ) * (m ! : ℝ))))|
    rw [hu_shift, hv_shift, Real.Gamma_add_one hu_pos.ne', Real.Gamma_add_one hv_pos.ne', hfac,
      pow_add (n : ℝ) l 2]
    repeat rw [abs_mul]
    rw [abs_pow (-1 : ℝ), abs_pow (-1 : ℝ), abs_neg, abs_one, one_pow, one_pow, one_mul, one_mul,
      abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have hl_ne : (l ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hl1_ne : (l : ℝ) + 1 ≠ 0 := by positivity
    have hl2_ne : (l : ℝ) + 2 ≠ 0 := by positivity
    field_simp
  rw [hratio]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have hl1_pos : 0 < (l : ℝ) + 1 := by positivity
  have hl2_pos : 0 < (l : ℝ) + 2 := by positivity
  calc
    (n : ℝ) ^ 2 / 4 * ((l : ℝ) / ((l : ℝ) + 2))
        = (n : ℝ) ^ 2 * ((l : ℝ) * ((l : ℝ) + 1) / 4) / (((l : ℝ) + 2) * ((l : ℝ) + 1)) := by
      field_simp
    _ ≤ (n : ℝ) ^ 2 * (u * v) / (((l : ℝ) + 2) * ((l : ℝ) + 1)) := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left huv_ge (sq_nonneg _)) (by positivity)

/-- Outside the closed disk `|(n : ℝ) * a| ≤ 2`, the generalized trinomial Maclaurin series
diverges (`¬Summable`). -/
theorem not_summable_trinomialMaclaurinCoeff_of_two_lt {n : ℤ} (hn : 0 < n) (m : ℕ) {a : ℝ}
    (ha : 2 < |(n : ℝ) * a|) :
    ¬Summable (fun l : ℕ ↦ trinomialMaclaurinCoeff n m l * a ^ l) := by
  intro hsum
  have hn_pos : (0 : ℝ) < n := Int.cast_pos.mpr hn
  have ha_ne : a ≠ 0 := by
    intro h0
    simp [h0] at ha
    linarith
  let ρ : ℝ := ((n : ℝ) * a) ^ 2 / 4
  have hρ_gt : 1 < ρ := by
    dsimp [ρ]
    have hsq : 4 < |(n : ℝ) * a| ^ 2 := by nlinarith
    rw [sq_abs] at hsq
    linarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / (ρ - 1))
  let N : ℕ := max N₀ 1
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_right N₀ 1)
  have hN_gt : 2 / (ρ - 1) < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast le_max_left N₀ 1)
  have hstep : ∀ k : ℕ, N ≤ k →
      |trinomialMaclaurinCoeff n m (2 * k) * a ^ (2 * k)| ≤
        |trinomialMaclaurinCoeff n m (2 * (k + 1)) * a ^ (2 * (k + 1))| := by
    intro k hk
    have hk_ge : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hρ_sub : 0 < ρ - 1 := sub_pos.mpr hρ_gt
    have h2 : 2 < (ρ - 1) * (2 * (k : ℝ)) := by
      have : 2 < (N : ℝ) * (ρ - 1) := (div_lt_iff₀ hρ_sub).mp hN_gt
      nlinarith
    have hfac_ge_one : 1 ≤ ρ * (((2 * k : ℕ) : ℝ) / (((2 * k : ℕ) : ℝ) + 2)) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc', le_div_iff₀ (by positivity)]
      linarith
    have hrec := abs_trinomialMaclaurinCoeff_step_ge hn m (2 * k)
    have hmul_a : |trinomialMaclaurinCoeff n m (2 * (k + 1)) * a ^ (2 * (k + 1))| =
        a ^ 2 * |trinomialMaclaurinCoeff n m (2 * k + 2)| * |a| ^ (2 * k) := by
      rw [show 2 * (k + 1) = (2 * k + 2) by omega, abs_mul, abs_pow, pow_add |a| (2 * k) 2,
        sq_abs]
      ring
    have hbase_a : |trinomialMaclaurinCoeff n m (2 * k) * a ^ (2 * k)| =
        |trinomialMaclaurinCoeff n m (2 * k)| * |a| ^ (2 * k) := by
      rw [abs_mul, abs_pow]
    rw [hmul_a, hbase_a]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hρ_eq : a ^ 2 * ((n : ℝ) ^ 2 / 4 * (((2 * k : ℕ) : ℝ) / (((2 * k : ℕ) : ℝ) + 2))) =
        ρ * (((2 * k : ℕ) : ℝ) / (((2 * k : ℕ) : ℝ) + 2)) := by
      dsimp [ρ]
      ring
    calc
      |trinomialMaclaurinCoeff n m (2 * k)|
          ≤ (ρ * (((2 * k : ℕ) : ℝ) / (((2 * k : ℕ) : ℝ) + 2))) *
              |trinomialMaclaurinCoeff n m (2 * k)| :=
        le_mul_of_one_le_left (abs_nonneg _) hfac_ge_one
      _ = a ^ 2 * (((n : ℝ) ^ 2 / 4 * (((2 * k : ℕ) : ℝ) / (((2 * k : ℕ) : ℝ) + 2))) *
            |trinomialMaclaurinCoeff n m (2 * k)|) := by
        rw [← mul_assoc, hρ_eq]
      _ ≤ a ^ 2 * |trinomialMaclaurinCoeff n m (2 * k + 2)| :=
        mul_le_mul_of_nonneg_left hrec (sq_nonneg a)
  have hind : ∀ d : ℕ,
      |trinomialMaclaurinCoeff n m (2 * N) * a ^ (2 * N)| ≤
        |trinomialMaclaurinCoeff n m (2 * (N + d)) * a ^ (2 * (N + d))| := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [show N + (d + 1) = (N + d) + 1 by omega]
      exact ih.trans (hstep (N + d) (Nat.le_add_right N d))
  let ε : ℝ := |trinomialMaclaurinCoeff n m (2 * N) * a ^ (2 * N)|
  have hε_pos : 0 < ε := by
    dsimp [ε]
    rw [abs_mul, abs_pow]
    exact mul_pos (abs_trinomialMaclaurinCoeff_pos hn m (2 * N))
      (pow_pos (abs_pos.mpr ha_ne) (2 * N))
  have htend := hsum.norm.tendsto_atTop_zero
  have hev := htend.eventually (gt_mem_nhds hε_pos)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  have hlt := hM (2 * (N + M)) (by omega)
  rw [Real.norm_eq_abs] at hlt
  linarith [hind M]

/-- Outside the closed interval `|a| ≤ 1`, the Maclaurin series of Moll's quartic integral diverges
(`¬Summable`). -/
theorem not_summable_quarticMaclaurinCoeff_of_one_lt (m : ℕ) {a : ℝ} (ha : 1 < |a|) :
    ¬Summable (fun l : ℕ ↦ quarticMaclaurinCoeff m l * a ^ l) := by
  have ha2 : 2 < |((2 : ℤ) : ℝ) * a| := by
    rw [Int.cast_ofNat, abs_mul, abs_of_pos two_pos]
    linarith
  have h := not_summable_trinomialMaclaurinCoeff_of_two_lt (by decide : (0 : ℤ) < 2) m ha2
  simpa only [trinomialMaclaurinCoeff_two] using h

/-- Outside `|α * a| ≤ 2`, the Maclaurin series of the two-parameter trinomial integral diverges
(`¬Summable`). -/
theorem not_summable_paramTrinomial_of_two_lt {n : ℤ} (hn : 0 < n) (m : ℕ) {α a : ℝ}
    (ha : 2 < |α * a|) :
    ¬Summable
      (fun l : ℕ ↦
        1 / 2 *
          ((-1 : ℝ) ^ l * (n : ℝ) ^ ((l : ℤ) - 1) * (α / (n : ℝ)) ^ l *
            (Real.Gamma ((l : ℝ) / 2 - (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) + 1) *
              Real.Gamma ((l : ℝ) / 2 + (m : ℝ) - 1 / (2 * (n : ℝ)) + 1) /
              ((l ! : ℝ) * (m ! : ℝ))) *
            a ^ l)) := by
  have hn_ne : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn.ne'
  have hmul : (n : ℝ) * (α * a / (n : ℝ)) = α * a := mul_div_cancel₀ (α * a) hn_ne
  have ha' : 2 < |(n : ℝ) * (α * a / (n : ℝ))| := by rwa [hmul]
  intro hsum
  refine not_summable_trinomialMaclaurinCoeff_of_two_lt hn m ha' ?_
  refine hsum.congr fun l ↦ ?_
  rw [trinomialMaclaurinCoeff_def]
  have hzpow : (n : ℝ) ^ ((l : ℤ) - 1) = (n : ℝ) ^ l / (n : ℝ) := by
    rw [zpow_sub₀ hn_ne, zpow_natCast, zpow_one]
  have hapow : (α * a / (n : ℝ)) ^ l = (α / (n : ℝ)) ^ l * a ^ l := by
    rw [show α * a / (n : ℝ) = α / (n : ℝ) * a by ring, mul_pow]
  rw [hzpow, hapow]
  field_simp

end Papers.arxiv_0907_4056

end
