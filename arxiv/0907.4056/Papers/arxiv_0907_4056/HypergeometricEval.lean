module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moa Apagodu, "Series Evaluation of a
   Quartic Integral", arXiv:0907.4056 (v1), https://arxiv.org/abs/0907.4056v1. Public domain
   dedication under CC Public Domain (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Papers.arxiv_0907_4056.Integrability

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Hypergeometric Evaluation of Moll's Quartic Integral

This module formalizes Amdeberhan and Moll's hypergeometric evaluation of Moll's quartic integral
$$\int_{0}^{\infty} \frac{\mathrm{d}x}{(x^4 + 2 x^2 a + 1)^{m+1}}
  = \frac{\pi}{2} \frac{\binom{2m}{m}}{4^m (2(a+1))^{m+1/2}}\,
    {}_2F_1\!\left(\begin{matrix}-m,\, m+1 \\ -m + 1/2\end{matrix}\,;\, \frac{a+1}{2}\right)$$
for every `m : ℕ` and `-1 < a`, together with the finite rising-factorial representation of
terminating Gaussian hypergeometric series `₂F₁ (-(m : ℝ)) b c x` and the nonvanishing of the
half-integer denominator Pochhammer symbols `(ascPochhammer ℝ k).eval (-(m : ℝ) + 1 / 2)`.

## Main declarations

- `Papers.arxiv_0907_4056.ordinaryHypergeometric_neg_nat_eq_sum`: finite-sum representation of
  `₂F₁ (-(m : ℝ)) b c x` in rising-factorial quotient form when `(ascPochhammer ℝ k).eval c ≠ 0`
  for all `k ≤ m`.
- `Papers.arxiv_0907_4056.ascPochhammer_eval_neg_nat_add_half_ne_zero`: nonvanishing of
  `(ascPochhammer ℝ k).eval (-(m : ℝ) + 1 / 2)` for all `m k : ℕ`.
- `Papers.arxiv_0907_4056.quartic_integral_eq_hypergeometric`,
  `Papers.arxiv_0907_4056.quarticIntegral_eq_hypergeometric`: hypergeometric evaluation of
  Moll's quartic integral for `-1 < a`.

## Source correspondence

Corresponds to Moa Apagodu, *Series Evaluation of a Quartic Integral*, `arXiv:0907.4056v1`
(`main.tex`):
- Theorem 1 and rising-factorial hypergeometric series (lines 56–70):
  `ordinaryHypergeometric_neg_nat_eq_sum`, `ascPochhammer_eval_neg_nat_add_half_ne_zero`,
  `quartic_integral_eq_hypergeometric`, `quarticIntegral_eq_hypergeometric`.

## Formalization notes

None for the hypergeometric evaluation in this module; the condition `-1 < a` matches the sharp
integrability domain `integrableOn_quartic_iff`.
-/

public section

namespace Papers.arxiv_0907_4056

open Filter MeasureTheory Polynomial Real Set
open scoped Nat Topology ENNReal NNReal

/-! ### Terminating hypergeometric sums and Pochhammer nonvanishing -/

/-- When the first parameter is a nonpositive integer `-(m : ℝ)` and the denominator Pochhammer
symbols `(ascPochhammer ℝ k).eval c` do not vanish for `k ≤ m`, the Gaussian hypergeometric series
`₂F₁ (-(m : ℝ)) b c x` terminates at index `m` and equals the finite rising-factorial sum over
`Finset.range (m + 1)`. -/
theorem ordinaryHypergeometric_neg_nat_eq_sum (m : ℕ) (b c x : ℝ)
    (hc : ∀ k ≤ m, (ascPochhammer ℝ k).eval c ≠ 0) :
    ₂F₁ (-(m : ℝ)) b c x =
      ∑ k ∈ Finset.range (m + 1),
        (ascPochhammer ℝ k).eval (-(m : ℝ)) * (ascPochhammer ℝ k).eval b /
          ((ascPochhammer ℝ k).eval c * (ascPochhammer ℝ k).eval 1) * x ^ k := by
  rw [ordinaryHypergeometric_eq_tsum]
  dsimp only
  rw [tsum_eq_sum (s := Finset.range (m + 1))]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hck : (ascPochhammer ℝ k).eval c ≠ 0 := hc k (Finset.mem_range_succ_iff.mp hk)
    have hfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [ascPochhammer_eval_one, smul_eq_mul]
    field_simp [hck, hfac]
  · intro k hk
    have hmk : m < k := by
      rw [Finset.mem_range] at hk
      omega
    rw [ascPochhammer_eval_neg_natCast_of_lt hmk]
    simp

/-- The rising factorial `(ascPochhammer ℝ k).eval (-(m : ℝ) + 1 / 2)` never vanishes for
`m k : ℕ`. -/
theorem ascPochhammer_eval_neg_nat_add_half_ne_zero (m k : ℕ) :
    (ascPochhammer ℝ k).eval (-(m : ℝ) + 1 / 2) ≠ 0 := by
  rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨j, _, hj⟩
  have h2 : 2 * (j : ℝ) = 2 * (m : ℝ) - 1 := by linarith
  have hint : ((2 * j + 1 : ℕ) : ℝ) = ((2 * m : ℕ) : ℝ) := by
    push_cast
    linarith
  have hnat : 2 * j + 1 = 2 * m := Nat.cast_injective hint
  omega

/-! ### Algebraic and Pochhammer identities for the hypergeometric evaluation -/

private noncomputable def chebyshevOddSum (m : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), ((m + k).choose (2 * k) : ℝ) * t ^ (2 * k)

private lemma chebyshevOddSum_recurrence (m : ℕ) (t : ℝ) :
    (t ^ 2 + 2) * chebyshevOddSum (m + 1) t - chebyshevOddSum m t =
      chebyshevOddSum (m + 2) t := by
  have hm_ext : chebyshevOddSum m t =
      ∑ k ∈ Finset.range (m + 3), ((m + k).choose (2 * k) : ℝ) * t ^ (2 * k) := by
    have h1 : (m + (m + 1)).choose (2 * (m + 1)) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h2 : (m + (m + 2)).choose (2 * (m + 2)) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    symm
    rw [chebyshevOddSum, Finset.sum_range_succ, Finset.sum_range_succ, h2, h1]
    simp
  have hm1_ext : chebyshevOddSum (m + 1) t =
      ∑ k ∈ Finset.range (m + 3), ((m + 1 + k).choose (2 * k) : ℝ) * t ^ (2 * k) := by
    have h1 : (m + 1 + (m + 2)).choose (2 * (m + 2)) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    symm
    rw [chebyshevOddSum, Finset.sum_range_succ, h1]
    simp
  have ht2 : t ^ 2 * chebyshevOddSum (m + 1) t =
      ∑ j ∈ Finset.range (m + 2), ((m + 1 + j).choose (2 * j) : ℝ) * t ^ (2 * (j + 1)) := by
    rw [chebyshevOddSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show 2 * (j + 1) = 2 * j + 2 by omega, pow_add]
    ring
  have hsplit_m : ∑ k ∈ Finset.range (m + 3), ((m + k).choose (2 * k) : ℝ) * t ^ (2 * k) =
      1 + ∑ j ∈ Finset.range (m + 2),
        ((m + (j + 1)).choose (2 * (j + 1)) : ℝ) * t ^ (2 * (j + 1)) := by
    rw [Finset.sum_range_succ']
    simp [add_comm]
  have hsplit_m1 : ∑ k ∈ Finset.range (m + 3), ((m + 1 + k).choose (2 * k) : ℝ) * t ^ (2 * k) =
      1 + ∑ j ∈ Finset.range (m + 2),
        ((m + 1 + (j + 1)).choose (2 * (j + 1)) : ℝ) * t ^ (2 * (j + 1)) := by
    rw [Finset.sum_range_succ']
    simp [add_comm]
  have hsplit_m2 : chebyshevOddSum (m + 2) t =
      1 + ∑ j ∈ Finset.range (m + 2),
        ((m + 2 + (j + 1)).choose (2 * (j + 1)) : ℝ) * t ^ (2 * (j + 1)) := by
    rw [chebyshevOddSum, Finset.sum_range_succ']
    simp [add_comm]
  have hsum_rel : ∀ j : ℕ,
      (((m + 1 + j).choose (2 * j) : ℝ) +
        2 * ((m + 1 + (j + 1)).choose (2 * (j + 1)) : ℝ) -
        ((m + (j + 1)).choose (2 * (j + 1)) : ℝ)) =
        ((m + 2 + (j + 1)).choose (2 * (j + 1)) : ℝ) := by
    intro j
    let A : ℕ := m + j + 1
    let B : ℕ := 2 * j
    have hnat : A.choose B + 2 * (A + 1).choose (B + 2) =
        A.choose (B + 2) + (A + 2).choose (B + 2) := by
      rw [show (A + 2).choose (B + 2) = (A + 1).choose (B + 1) + (A + 1).choose (B + 2) from
        Nat.choose_succ_succ (A + 1) (B + 1)]
      rw [show (A + 1).choose (B + 1) = A.choose B + A.choose (B + 1) from
        Nat.choose_succ_succ A B]
      have hmid : A.choose (B + 1) + A.choose (B + 2) = (A + 1).choose (B + 2) :=
        (Nat.choose_succ_succ A (B + 1)).symm
      omega
    have hreal : (A.choose B : ℝ) + 2 * ((A + 1).choose (B + 2) : ℝ) =
        (A.choose (B + 2) : ℝ) + ((A + 2).choose (B + 2) : ℝ) := by exact_mod_cast hnat
    rw [show m + 1 + j = A by omega, show m + (j + 1) = A by omega,
      show m + 1 + (j + 1) = A + 1 by omega, show m + 2 + (j + 1) = A + 2 by omega,
      show 2 * (j + 1) = B + 2 by omega]
    linarith
  have hlin : (t ^ 2 + 2) * chebyshevOddSum (m + 1) t - chebyshevOddSum m t =
      t ^ 2 * chebyshevOddSum (m + 1) t + 2 * chebyshevOddSum (m + 1) t -
        chebyshevOddSum m t := by
    ring
  rw [hlin, ht2, hm1_ext, hm_ext, hsplit_m1, hsplit_m, hsplit_m2]
  have hcomb :
      (∑ j ∈ Finset.range (m + 2), ((m + 1 + j).choose (2 * j) : ℝ) * t ^ (2 * (j + 1))) +
        2 * (1 + ∑ j ∈ Finset.range (m + 2),
          ((m + 1 + (j + 1)).choose (2 * (j + 1)) : ℝ) * t ^ (2 * (j + 1))) -
        (1 + ∑ j ∈ Finset.range (m + 2),
          ((m + (j + 1)).choose (2 * (j + 1)) : ℝ) * t ^ (2 * (j + 1))) =
      1 + ∑ j ∈ Finset.range (m + 2),
        (((m + 1 + j).choose (2 * j) : ℝ) +
          2 * ((m + 1 + (j + 1)).choose (2 * (j + 1)) : ℝ) -
          ((m + (j + 1)).choose (2 * (j + 1)) : ℝ)) * t ^ (2 * (j + 1)) := by
    rw [mul_add, mul_one, Finset.mul_sum]
    have hsum_eq :
        (∑ j ∈ Finset.range (m + 2), ((m + 1 + j).choose (2 * j) : ℝ) * t ^ (2 * (j + 1))) +
          (∑ x ∈ Finset.range (m + 2),
            2 * (((m + 1 + (x + 1)).choose (2 * (x + 1)) : ℝ) * t ^ (2 * (x + 1)))) -
          (∑ j ∈ Finset.range (m + 2),
            ((m + (j + 1)).choose (2 * (j + 1)) : ℝ) * t ^ (2 * (j + 1))) =
        ∑ j ∈ Finset.range (m + 2),
          (((m + 1 + j).choose (2 * j) : ℝ) +
            2 * ((m + 1 + (j + 1)).choose (2 * (j + 1)) : ℝ) -
            ((m + (j + 1)).choose (2 * (j + 1)) : ℝ)) * t ^ (2 * (j + 1)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    linarith
  rw [hcomb]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hsum_rel j]

private lemma odd_pow_add_inv_div_eq_chebyshevOddSum (m : ℕ) {x : ℝ} (hx : 0 < x) :
    (x ^ (2 * m + 1) + (x⁻¹) ^ (2 * m + 1)) / (x + x⁻¹) = chebyshevOddSum m (x - x⁻¹) := by
  have hx_ne : x ≠ 0 := hx.ne'
  have hsum_pos : 0 < x + x⁻¹ := by positivity
  have hsum_ne : x + x⁻¹ ≠ 0 := hsum_pos.ne'
  induction m using Nat.twoStepInduction with
  | zero =>
    simp [chebyshevOddSum, div_self hsum_ne]
  | one =>
    rw [chebyshevOddSum, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
    field_simp
    ring
  | more m ih0 ih1 =>
    rw [← chebyshevOddSum_recurrence m (x - x⁻¹), ← ih0, ← ih1]
    have hp1 : x ^ (2 * (m + 1) + 1) = x ^ (2 * m + 1) * x ^ 2 := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add]
    have hp2 : x ^ (2 * (m + 2) + 1) = x ^ (2 * m + 1) * x ^ 4 := by
      rw [show 2 * (m + 2) + 1 = (2 * m + 1) + 4 by omega, pow_add]
    have hq1 : (x⁻¹) ^ (2 * (m + 1) + 1) = (x⁻¹) ^ (2 * m + 1) * (x⁻¹) ^ 2 := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add]
    have hq2 : (x⁻¹) ^ (2 * (m + 2) + 1) = (x⁻¹) ^ (2 * m + 1) * (x⁻¹) ^ 4 := by
      rw [show 2 * (m + 2) + 1 = (2 * m + 1) + 4 by omega, pow_add]
    rw [hp1, hp2, hq1, hq2, inv_pow, inv_pow, inv_pow]
    field_simp
    ring

private lemma ascPochhammer_eval_neg_nat_of_le {m k : ℕ} (hk : k ≤ m) :
    (ascPochhammer ℝ k).eval (-(m : ℝ)) = (-1 : ℝ) ^ k * (m ! : ℝ) / ((m - k)! : ℝ) := by
  induction k with
  | zero =>
    have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    simp [div_self hm_ne]
  | succ k ih =>
    have hk_lt : k < m := Nat.lt_of_succ_le hk
    rw [ascPochhammer_succ_eval, ih hk_lt.le]
    have hsub : m - k = (m - (k + 1)) + 1 := by omega
    have hfac : ((m - k)! : ℝ) = (((m - (k + 1)) + 1 : ℕ) : ℝ) * ((m - (k + 1))! : ℝ) := by
      rw [hsub, Nat.factorial_succ]
      push_cast
      ring
    have hlin : -(m : ℝ) + (k : ℝ) = -(((m - (k + 1)) + 1 : ℕ) : ℝ) := by
      have hmk : (m : ℝ) - (k : ℝ) = (((m - (k + 1)) + 1 : ℕ) : ℝ) := by
        have hnat : m = k + ((m - (k + 1)) + 1) := by omega
        conv_lhs => rw [hnat]
        push_cast
        ring
      linarith
    have h1 : (((m - (k + 1)) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : ((m - (k + 1))! : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - (k + 1)))
    rw [hfac, hlin, pow_succ]
    field_simp

private lemma ascPochhammer_eval_neg_nat_add_half_of_le {m k : ℕ} (hk : k ≤ m) :
    (ascPochhammer ℝ k).eval (-(m : ℝ) + 1 / 2) =
      (-1 : ℝ) ^ k * ((2 * m)! : ℝ) * ((m - k)! : ℝ) /
        (4 ^ k * (m ! : ℝ) * ((2 * (m - k))! : ℝ)) := by
  induction k with
  | zero =>
    have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have h2m_ne : ((2 * m)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m))
    simp only [ascPochhammer_zero, Polynomial.eval_one, pow_zero, one_mul, tsub_zero]
    field_simp
  | succ k ih =>
    have hk_lt : k < m := Nat.lt_of_succ_le hk
    rw [ascPochhammer_succ_eval, ih hk_lt.le]
    let q : ℕ := m - (k + 1)
    have hsub1 : m - k = q + 1 := by omega
    have hsub2 : 2 * (m - k) = 2 * q + 2 := by omega
    have hfac1 : ((q + 1)! : ℝ) = ((q : ℝ) + 1) * (q ! : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hfac2 : ((2 * q + 2)! : ℝ) =
        (2 * (q : ℝ) + 2) * (2 * (q : ℝ) + 1) * ((2 * q)! : ℝ) := by
      rw [show 2 * q + 2 = (2 * q + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have hlin : -(m : ℝ) + 1 / 2 + (k : ℝ) = -(2 * (q : ℝ) + 1) / 2 := by
      have hnat : m = k + (q + 1) := by omega
      conv_lhs => rw [hnat]
      push_cast
      ring
    have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hq_ne : (q ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
    have hq1_ne : (q : ℝ) + 1 ≠ 0 := by positivity
    have h2q_ne : ((2 * q)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * q))
    have h2q1_ne : 2 * (q : ℝ) + 1 ≠ 0 := by positivity
    have h2q2_ne : 2 * (q : ℝ) + 2 ≠ 0 := by positivity
    change ((-1 : ℝ) ^ k * ((2 * m)! : ℝ) * ((m - k)! : ℝ) /
        (4 ^ k * (m ! : ℝ) * ((2 * (m - k))! : ℝ))) * (-(m : ℝ) + 1 / 2 + (k : ℝ)) =
      (-1 : ℝ) ^ (k + 1) * ((2 * m)! : ℝ) * ((q)! : ℝ) /
        (4 ^ (k + 1) * (m ! : ℝ) * ((2 * q)! : ℝ))
    rw [hsub2, hsub1, hfac1, hfac2, hlin, pow_succ (-1 : ℝ) k, pow_succ (4 : ℝ) k]
    field_simp
    ring

private lemma beta_moment_term_eq_hypergeometric_term {m k : ℕ} (hk : k ≤ m) {c : ℝ}
    (hc : 0 < c) :
    ((m + k).choose (2 * k) : ℝ) *
        (∫ t in Set.Ioi (0 : ℝ), t ^ (2 * k) / (t ^ 2 + c ^ 2) ^ (m + 1)) =
      Real.pi / 2 * (((2 * m).choose m : ℝ) / (4 ^ m * c ^ (2 * m + 1))) *
        (ordinaryHypergeometricCoefficient (-(m : ℝ)) ((m : ℝ) + 1) (-(m : ℝ) + 1 / 2) k *
          (c ^ 2 / 4) ^ k) := by
  have hc_ne : c ≠ 0 := hc.ne'
  let g : ℝ → ℝ := fun u ↦ u ^ (2 * k) / (u ^ 2 + c ^ 2) ^ (m + 1)
  have hscale := integral_comp_mul_left_Ioi g 0 hc
  simp only [mul_zero, smul_eq_mul] at hscale
  have hscale' : ∫ t in Set.Ioi (0 : ℝ), t ^ (2 * k) / (t ^ 2 + c ^ 2) ^ (m + 1) =
      ∫ x in Set.Ioi (0 : ℝ), c * g (c * x) := by
    change ∫ t in Set.Ioi (0 : ℝ), g t = ∫ x in Set.Ioi (0 : ℝ), c * g (c * x)
    rw [integral_const_mul, hscale, mul_inv_cancel_left₀ hc_ne]
  have hcongr_scale : ∫ x in Set.Ioi (0 : ℝ), c * g (c * x) =
      c ^ (2 * k) * c / c ^ (2 * m + 2) *
        ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * k) / (1 + x ^ 2) ^ (m + 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    dsimp [g]
    have hden : ((c * x) ^ 2 + c ^ 2) ^ (m + 1) = c ^ (2 * m + 2) * (1 + x ^ 2) ^ (m + 1) := by
      calc
        ((c * x) ^ 2 + c ^ 2) ^ (m + 1) = (c ^ 2 * (1 + x ^ 2)) ^ (m + 1) := by ring
        _ = (c ^ 2) ^ (m + 1) * (1 + x ^ 2) ^ (m + 1) := mul_pow _ _ _
        _ = c ^ (2 * m + 2) * (1 + x ^ 2) ^ (m + 1) := by
          rw [← pow_mul, show 2 * (m + 1) = 2 * m + 2 by omega]
    rw [mul_pow, hden]
    field_simp
  let s : ℝ := 2 * (k : ℝ) + 1
  let r : ℝ := 2 * ((m : ℝ) + 1)
  have hs_pos : 0 < s := by positivity
  have hsr : s < r := by
    dsimp [s, r]
    have hkm : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk
    linarith
  have hbeta := TauCeti.integral_rpow_mul_one_add_sq_rpow (s := s) (r := r) hs_pos hsr
  have hbeta_congr : ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * k) / (1 + x ^ 2) ^ (m + 1) =
      ∫ x in Set.Ioi (0 : ℝ), x ^ (s - 1) * (1 + x ^ 2) ^ (-r / 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx_pos : 0 < x := mem_Ioi.mp hx
    have hs1 : s - 1 = ((2 * k : ℕ) : ℝ) := by dsimp [s]; push_cast; ring
    have hr2 : -r / 2 = -((m + 1 : ℕ) : ℝ) := by dsimp [r]; push_cast; ring
    have h1x : 0 < 1 + x ^ 2 := by positivity
    rw [hs1, hr2, Real.rpow_natCast, Real.rpow_neg h1x.le, Real.rpow_natCast, div_eq_mul_inv]
  have hs_half : s / 2 = (k : ℝ) + 1 / 2 := by dsimp [s]; ring
  have hrs_half : (r - s) / 2 = ((m - k : ℕ) : ℝ) + 1 / 2 := by
    dsimp [s, r]
    have hnat : (m : ℝ) - (k : ℝ) = ((m - k : ℕ) : ℝ) := by
      have hm_eq : m = (m - k) + k := (Nat.sub_add_cancel hk).symm
      conv_lhs => rw [hm_eq]
      push_cast
      ring
    linarith
  have hsum_half : ((k : ℝ) + 1 / 2) + (((m - k : ℕ) : ℝ) + 1 / 2) = (m : ℝ) + 1 := by
    have hm_eq : m = (m - k) + k := (Nat.sub_add_cancel hk).symm
    conv_rhs => rw [hm_eq]
    push_cast
    ring
  rw [hscale', hcongr_scale, hbeta_congr, hbeta, ProbabilityTheory.beta, hs_half, hrs_half,
    hsum_half, Real.Gamma_nat_add_half_eq_factorial k,
    Real.Gamma_nat_add_half_eq_factorial (m - k), Real.Gamma_nat_eq_factorial m]
  have hchoose_2k : ((m + k).choose (2 * k) : ℝ) * ((2 * k)! : ℝ) * ((m - k)! : ℝ) =
      ((m + k)! : ℝ) := by
    have hnat := Nat.add_choose_mul_factorial_mul_factorial (m - k) (2 * k)
    rw [show m - k + 2 * k = m + k by omega] at hnat
    have hreal : ((m + k).choose (2 * k) : ℝ) * ((m - k)! : ℝ) * ((2 * k)! : ℝ) =
        ((m + k)! : ℝ) := by exact_mod_cast hnat
    linarith
  have hchoose_2m : ((2 * m).choose m : ℝ) * (m ! : ℝ) * (m ! : ℝ) = ((2 * m)! : ℝ) := by
    have hnat := Nat.add_choose_mul_factorial_mul_factorial m m
    rw [← two_mul] at hnat
    exact_mod_cast hnat
  have hpoch_b : (ascPochhammer ℝ k).eval ((m : ℝ) + 1) = ((m + k)! : ℝ) / (m ! : ℝ) := by
    have h := factorial_mul_ascPochhammer ℝ m k
    have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    exact eq_div_of_mul_eq hm_ne (by linarith)
  rw [ordinaryHypergeometricCoefficient, ascPochhammer_eval_neg_nat_of_le hk, hpoch_b,
    ascPochhammer_eval_neg_nat_add_half_of_le hk]
  have h4pow : (4 : ℝ) ^ k * (4 : ℝ) ^ (m - k) = (4 : ℝ) ^ m := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  have hk_fac_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hm_fac_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hmk_fac_ne : ((m - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
  have h2k_fac_ne : ((2 * k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k))
  have h2m_fac_ne : ((2 * m)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m))
  have h2mk_fac_ne : ((2 * (m - k))! : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * (m - k)))
  have hchoose_2k_div : ((m + k).choose (2 * k) : ℝ) =
      ((m + k)! : ℝ) / (((2 * k)! : ℝ) * ((m - k)! : ℝ)) := by
    rw [eq_div_iff (mul_ne_zero h2k_fac_ne hmk_fac_ne)]
    linarith
  have hchoose_2m_div : ((2 * m).choose m : ℝ) = ((2 * m)! : ℝ) / ((m ! : ℝ) * (m ! : ℝ)) := by
    rw [eq_div_iff (mul_ne_zero hm_fac_ne hm_fac_ne)]
    linarith
  rw [hchoose_2k_div, hchoose_2m_div, div_pow]
  field_simp
  rw [Real.sq_sqrt Real.pi_pos.le, ← h4pow]
  ring

/-! ### Change of variables `t = x - x⁻¹` and hypergeometric evaluation -/

private noncomputable def sinhLikeMap (t : ℝ) : ℝ :=
  (t + √(t ^ 2 + 4)) / 2

private lemma sinhLikeMap_pos (t : ℝ) : 0 < sinhLikeMap t := by
  rw [sinhLikeMap]
  have hlt : |t| < √(t ^ 2 + 4) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg t) (by linarith)
  have hneg : -t ≤ |t| := neg_le_abs t
  linarith

private lemma sinhLikeMap_mul_neg (t : ℝ) : sinhLikeMap t * sinhLikeMap (-t) = 1 := by
  rw [sinhLikeMap, sinhLikeMap, neg_sq]
  have hsq : √(t ^ 2 + 4) ^ 2 = t ^ 2 + 4 := Real.sq_sqrt (by positivity)
  nlinarith

private lemma sinhLikeMap_neg_eq_inv (t : ℝ) : sinhLikeMap (-t) = (sinhLikeMap t)⁻¹ :=
  eq_inv_of_mul_eq_one_right (sinhLikeMap_mul_neg t)

private lemma sinhLikeMap_sub_inv (t : ℝ) : sinhLikeMap t - (sinhLikeMap t)⁻¹ = t := by
  rw [← sinhLikeMap_neg_eq_inv, sinhLikeMap, sinhLikeMap, neg_sq]
  ring

private lemma sinhLikeMap_add_inv (t : ℝ) : sinhLikeMap t + (sinhLikeMap t)⁻¹ = √(t ^ 2 + 4) := by
  rw [← sinhLikeMap_neg_eq_inv, sinhLikeMap, sinhLikeMap, neg_sq]
  ring

private lemma sinhLikeMap_inj : Function.Injective sinhLikeMap := by
  intro t₁ t₂ h
  have h1 := sinhLikeMap_sub_inv t₁
  have h2 := sinhLikeMap_sub_inv t₂
  rw [h] at h1
  linarith

private lemma sinhLikeMap_image_univ : sinhLikeMap '' Set.univ = Set.Ioi (0 : ℝ) := by
  ext x
  simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ioi]
  constructor
  · rintro ⟨t, rfl⟩
    exact sinhLikeMap_pos t
  · intro hx
    refine ⟨x - x⁻¹, ?_⟩
    rw [sinhLikeMap]
    have hsq : (x - x⁻¹) ^ 2 + 4 = (x + x⁻¹) ^ 2 := by
      have hne : x ≠ 0 := hx.ne'
      field_simp
      ring
    have hpos : 0 ≤ x + x⁻¹ := by positivity
    rw [hsq, Real.sqrt_sq hpos]
    ring

private lemma hasDerivAt_sinhLikeMap (t : ℝ) :
    HasDerivAt sinhLikeMap (sinhLikeMap t / √(t ^ 2 + 4)) t := by
  unfold sinhLikeMap
  have hrad_pos : 0 < t ^ 2 + 4 := by positivity
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 + 4) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).add_const 4
  have hsqrt : HasDerivAt (fun s : ℝ ↦ √(s ^ 2 + 4)) (t / √(t ^ 2 + 4)) t := by
    refine (HasDerivAt.sqrt hsq hrad_pos.ne').congr_deriv ?_
    field_simp
  refine (((hasDerivAt_id t).add hsqrt).div_const 2).congr_deriv ?_
  have hne : √(t ^ 2 + 4) ≠ 0 := (Real.sqrt_pos.mpr hrad_pos).ne'
  field_simp
  ring

private lemma integral_univ_eq_integral_Ioi_add_neg {f : ℝ → ℝ} (hf : Integrable f) :
    ∫ t : ℝ, f t = ∫ t in Set.Ioi (0 : ℝ), (f t + f (-t)) := by
  have hunion : ∫ t : ℝ, f t =
      (∫ t in Set.Iic (0 : ℝ), f t) + ∫ t in Set.Ioi (0 : ℝ), f t := by
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hf.integrableOn
        hf.integrableOn]
  have hneg : ∫ t in Set.Iic (0 : ℝ), f t = ∫ t in Set.Ioi (0 : ℝ), f (-t) := by
    simp
  have hf_neg : IntegrableOn (fun t ↦ f (-t)) (Set.Ioi 0) :=
    (hf.comp_neg).integrableOn
  rw [hunion, hneg, add_comm, ← integral_add hf.integrableOn hf_neg]

private lemma integrableOn_even_moment_Ioi {m k : ℕ} (hk : k ≤ m) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ t ^ (2 * k) / (t ^ 2 + c ^ 2) ^ (m + 1)) (Set.Ioi 0) := by
  have hmeas : Measurable (fun t : ℝ ↦ t ^ (2 * k) / (t ^ 2 + c ^ 2) ^ (m + 1)) := by fun_prop
  have hIoc : IntegrableOn (fun t : ℝ ↦ t ^ (2 * k) / (t ^ 2 + c ^ 2) ^ (m + 1)) (Set.Ioc 0 1) := by
    refine (integrableOn_const (C := (c ^ (2 * (m + 1)))⁻¹) ?_).mono'
      hmeas.aestronglyMeasurable ?_
    · simp
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht_nn : 0 ≤ t := ht.1.le
      have ht2k_le : t ^ (2 * k) ≤ 1 := pow_le_one₀ ht_nn ht.2
      have hden_ge : c ^ (2 * (m + 1)) ≤ (t ^ 2 + c ^ 2) ^ (m + 1) := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (by positivity) (by nlinarith) (m + 1)
      rw [Real.norm_of_nonneg (by positivity)]
      calc
        t ^ (2 * k) / (t ^ 2 + c ^ 2) ^ (m + 1) ≤ 1 / c ^ (2 * (m + 1)) :=
          div_le_div₀ zero_le_one ht2k_le (by positivity) hden_ge
        _ = (c ^ (2 * (m + 1)))⁻¹ := one_div _
  have hIoi1 : IntegrableOn (fun t : ℝ ↦ t ^ (2 * k) / (t ^ 2 + c ^ 2) ^ (m + 1)) (Set.Ioi 1) := by
    have hrpow : IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℝ)) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one
    refine hrpow.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_gt1 : 1 < t := mem_Ioi.mp ht
    have ht_pos : 0 < t := zero_lt_one.trans ht_gt1
    have ht_pow_le : t ^ (2 * k + 2) ≤ t ^ (2 * (m + 1)) :=
      pow_le_pow_right₀ ht_gt1.le (by omega)
    have hden_ge : t ^ (2 * (m + 1)) ≤ (t ^ 2 + c ^ 2) ^ (m + 1) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) (m + 1)
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg ht_pos.le, Real.rpow_two]
    rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
    calc
      t ^ (2 * k) * t ^ 2 = t ^ (2 * k + 2) := (pow_add t (2 * k) 2).symm
      _ ≤ t ^ (2 * (m + 1)) := ht_pow_le
      _ ≤ (t ^ 2 + c ^ 2) ^ (m + 1) := hden_ge
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  exact hIoc.union hIoi1

/-- **Amdeberhan–Moll hypergeometric evaluation**: for every `m : ℕ` and `-1 < a`, Moll's quartic
integral evaluates in terms of the Gaussian hypergeometric function
`₂F₁ (-m) (m + 1) (-m + 1/2) ((a + 1) / 2)`. -/
theorem quartic_integral_eq_hypergeometric (m : ℕ) {a : ℝ} (ha : -1 < a) :
    ∫ x in Set.Ioi (0 : ℝ), 1 / (x ^ 4 + 2 * x ^ 2 * a + 1) ^ (m + 1) =
      Real.pi / 2 *
        (((2 * m).choose m : ℝ) /
          (4 ^ m * (2 * (a + 1)) ^ ((m : ℝ) + 1 / 2))) *
        ₂F₁ (-(m : ℝ)) ((m : ℝ) + 1) (-(m : ℝ) + 1 / 2) ((a + 1) / 2) := by
  let b : ℝ := 2 * (a + 1)
  have hb_pos : 0 < b := by dsimp [b]; linarith
  let c : ℝ := √b
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hb_pos
  have hc_sq : c ^ 2 = b := Real.sq_sqrt hb_pos.le
  let g : ℝ → ℝ := fun x ↦ 1 / (x ^ 4 + 2 * x ^ 2 * a + 1) ^ (m + 1)
  have hint_g : IntegrableOn g (Set.Ioi 0) := by
    have hiff := (integrableOn_quartic_iff m a).mpr ha
    refine hiff.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    dsimp [g]
    ring
  have himg := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun t _ ↦ (hasDerivAt_sinhLikeMap t).hasDerivWithinAt)
    (sinhLikeMap_inj.injOn) g
  rw [sinhLikeMap_image_univ] at himg
  let h : ℝ → ℝ := fun t ↦ |sinhLikeMap t / √(t ^ 2 + 4)| * g (sinhLikeMap t)
  have hint_h : Integrable h := by
    have hiff := (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
      (fun t _ ↦ (hasDerivAt_sinhLikeMap t).hasDerivWithinAt)
      (sinhLikeMap_inj.injOn) g)
    rw [sinhLikeMap_image_univ] at hiff
    have hh_univ : IntegrableOn h Set.univ := by simpa [h, smul_eq_mul] using hiff.mp hint_g
    exact integrableOn_univ.mp hh_univ
  have hstep1 : ∫ x in Set.Ioi (0 : ℝ), g x = ∫ t : ℝ, h t := by
    rw [himg, setIntegral_univ]
    rfl
  rw [hstep1, integral_univ_eq_integral_Ioi_add_neg hint_h]
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
      h t + h (-t) =
        ∑ k ∈ Finset.range (m + 1),
          ((m + k).choose (2 * k) : ℝ) * (t ^ (2 * k) / (t ^ 2 + c ^ 2) ^ (m + 1)) := by
    intro t _
    let x : ℝ := sinhLikeMap t
    have hx_pos : 0 < x := sinhLikeMap_pos t
    have hx_ne : x ≠ 0 := hx_pos.ne'
    have hrad_pos : 0 < √(t ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
    have hneg_x : sinhLikeMap (-t) = x⁻¹ := sinhLikeMap_neg_eq_inv t
    have hsub_x : x - x⁻¹ = t := sinhLikeMap_sub_inv t
    have hadd_x : x + x⁻¹ = √(t ^ 2 + 4) := sinhLikeMap_add_inv t
    have hquart_x : x ^ 4 + 2 * x ^ 2 * a + 1 = x ^ 2 * (t ^ 2 + c ^ 2) := by
      rw [hc_sq, ← hsub_x]
      dsimp [b]
      field_simp
      ring
    have hquart_inv : (x⁻¹) ^ 4 + 2 * (x⁻¹) ^ 2 * a + 1 = (x⁻¹) ^ 2 * (t ^ 2 + c ^ 2) := by
      rw [hc_sq, ← hsub_x]
      dsimp [b]
      field_simp
      ring
    have habs1 : |x / √(t ^ 2 + 4)| = x / √(t ^ 2 + 4) := abs_of_pos (div_pos hx_pos hrad_pos)
    have habs2 : |x⁻¹ / √((-t) ^ 2 + 4)| = x⁻¹ / √(t ^ 2 + 4) := by
      rw [neg_sq]
      exact abs_of_pos (div_pos (inv_pos.mpr hx_pos) hrad_pos)
    have hsum_x : h t + h (-t) =
        ((x ^ (2 * m + 1) + (x⁻¹) ^ (2 * m + 1)) / (x + x⁻¹)) / (t ^ 2 + c ^ 2) ^ (m + 1) := by
      dsimp [h, g]
      change |x / √(t ^ 2 + 4)| * (1 / (x ^ 4 + 2 * x ^ 2 * a + 1) ^ (m + 1)) +
          |sinhLikeMap (-t) / √((-t) ^ 2 + 4)| *
            (1 / (sinhLikeMap (-t) ^ 4 + 2 * sinhLikeMap (-t) ^ 2 * a + 1) ^ (m + 1)) = _
      rw [hneg_x, habs1, habs2, hquart_x, hquart_inv, ← hadd_x, mul_pow, mul_pow,
        ← pow_mul, ← pow_mul, show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
        pow_succ x (2 * m + 1), pow_succ x⁻¹ (2 * m + 1), inv_pow]
      have hden_pos : 0 < (t ^ 2 + c ^ 2) ^ (m + 1) := by positivity
      have hx_add_ne : x + x⁻¹ ≠ 0 := by positivity
      field_simp
      ring
    rw [hsum_x, odd_pow_add_inv_div_eq_chebyshevOddSum m hx_pos, hsub_x, chebyshevOddSum,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt]
  rw [integral_finsetSum _ fun k hk ↦
    (integrableOn_even_moment_Ioi (Finset.mem_range_succ_iff.mp hk) hc_pos).const_mul _]
  have hc_rpow : c ^ (2 * m + 1) = (2 * (a + 1)) ^ ((m : ℝ) + 1 / 2) := by
    dsimp [c, b]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    ring
  have hc_arg : c ^ 2 / 4 = (a + 1) / 2 := by
    rw [hc_sq]
    dsimp [b]
    ring
  have h2F1 : ₂F₁ (-(m : ℝ)) ((m : ℝ) + 1) (-(m : ℝ) + 1 / 2) ((a + 1) / 2) =
      ∑ k ∈ Finset.range (m + 1),
        ordinaryHypergeometricCoefficient (-(m : ℝ)) ((m : ℝ) + 1) (-(m : ℝ) + 1 / 2) k *
          ((a + 1) / 2) ^ k := by
    rw [ordinaryHypergeometric_neg_nat_eq_sum m _ _ _
      (fun k _ ↦ ascPochhammer_eval_neg_nat_add_half_ne_zero m k)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
    ring
  rw [h2F1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [integral_const_mul, beta_moment_term_eq_hypergeometric_term
    (Finset.mem_range_succ_iff.mp hk) hc_pos, hc_rpow, hc_arg]

/-- `quarticIntegral` form of `quartic_integral_eq_hypergeometric` for `-1 < a`. -/
theorem quarticIntegral_eq_hypergeometric (m : ℕ) {a : ℝ} (ha : -1 < a) :
    quarticIntegral m a =
      Real.pi / 2 *
        (((2 * m).choose m : ℝ) /
          (4 ^ m * (2 * (a + 1)) ^ ((m : ℝ) + 1 / 2))) *
        ₂F₁ (-(m : ℝ)) ((m : ℝ) + 1) (-(m : ℝ) + 1 / 2) ((a + 1) / 2) := by
  rw [quarticIntegral_def, ← quartic_integral_eq_hypergeometric m ha]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  ring

end Papers.arxiv_0907_4056

end
