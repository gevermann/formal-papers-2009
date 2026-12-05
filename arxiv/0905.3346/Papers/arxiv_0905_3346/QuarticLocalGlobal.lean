module

/- Source paper attribution (adapted work):
   Adapted from: Konstantine Zelator, "A family of diophantine equations of the form
   x^4 + 2nx^2y^2 + my^4 = z^2 with no solutions in (Z+)^3", arXiv:0905.3346 (v1),
   https://arxiv.org/abs/0905.3346. Copyright (c) 2009 Konstantine Zelator, licensed under
   CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/,
   https://creativecommons.org/licenses/by/3.0/legalcode), provided without warranties
   (see Sections 5-6 of CC BY 3.0). Modifications: AI-generated Lean 4 formalization adapted
   from the preprint; no endorsement by the original author is implied.
-/

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Basic

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Papers.arxiv_0905_3346.QuarticCommentary

/-!
# Local Solvability and Hasse-Principle Failure for $x^4 - q y^4 = d z^2$

This module formalizes under standard Lean axioms the local solvability and complete
Hasse-principle counterexample theorems for the Aitken–Lemmermeyer quartic family
$x^4 - q y^4 = d z^2$ and its classical Lind–Reichardt specialization $x^4 - 17 y^4 = 2 z^2$:

1. **Real solvability**: for every positive integer $q > 0$ and nonzero integer $d \neq 0$, the
   equation $x^4 - q y^4 = d z^2$ admits a nontrivial solution in $\mathbb{R}^3$.
2. **Prime-power primitive modular solvability**: for every prime $q \equiv 1 \pmod{16}$ and integer
   $d$ that is a nonzero square modulo $q$ with $q$ a fourth power modulo every odd prime dividing
   $d$, the congruence $x^4 - q y^4 \equiv d z^2 \pmod{p^k}$ admits a $p$-primitive integer solution
   for every prime $p$ and exponent $k \ge 1$.
3. **Complete failure of the Hasse principle**: combining real solvability and prime-power primitive
   modular solvability with quadratic-reciprocity global insolvability yields the full three-part
   Hasse-principle counterexample theorem for the Aitken–Lemmermeyer family and for the
   Lind–Reichardt equation $x^4 - 17 y^4 = 2 z^2$.

## Main declarations

* `Papers.«arxiv-0905.3346».exists_real_ne_zero_aitken_lemmermeyer`: nontrivial real solvability
  of $x^4 - q y^4 = d z^2$ for $q > 0$ and $d \neq 0$.
* `Papers.«arxiv-0905.3346».exists_prim_mod_pow_aitken_lemmermeyer`: primitive solvability of
  $x^4 - q y^4 \equiv d z^2 \pmod{p^k}$ for all primes $p$ and exponents $k \ge 1$ under the
  Aitken–Lemmermeyer congruence conditions.
* `Papers.«arxiv-0905.3346».aitken_lemmermeyer_hasse_counterexample`: complete Hasse-principle
  failure (no nontrivial integer solution, nontrivial real solution, and primitive solution modulo
  every prime power) for the Aitken–Lemmermeyer family $x^4 - q y^4 = d z^2$.
* `Papers.«arxiv-0905.3346».aitken_lemmermeyer_quadric_system_hasse_counterexample`: complete
  Hasse-principle failure for the associated Aitken–Lemmermeyer quadric system
  $u^2 - q w^2 = d z^2$, $u w = v^2$.
* `Papers.«arxiv-0905.3346».exists_prim_mod_pow_lind_reichardt`: primitive solvability of
  $x^4 - 17 y^4 \equiv 2 z^2 \pmod{p^k}$ for all primes $p$ and exponents $k \ge 1$.
* `Papers.«arxiv-0905.3346».lind_reichardt_hasse_counterexample`: complete Hasse-principle failure
  for the Lind–Reichardt quartic $x^4 - 17 y^4 = 2 z^2$.
* `Papers.«arxiv-0905.3346».aitken_lemmermeyer_seventeen_nineteen_hasse_counterexample`:
  non-vacuous odd-prime-divisor specialization $x^4 - 17 y^4 = 19 z^2$ ($19 \mid d$ and
  $5^4 \equiv 17 \pmod{19}$).

## Source correspondence

* `main.tex` (`arXiv:0905.3346v1`, lines 635–650, Equations `(13)`
  and `(14)`):
  * Real solvability of $x^4 - q y^4 = d z^2$:
    `Papers.«arxiv-0905.3346».exists_real_ne_zero_aitken_lemmermeyer`.
  * Primitive modular solvability of $x^4 - q y^4 \equiv d z^2 \pmod{p^k}$ and full Hasse-principle
    failure for the Aitken–Lemmermeyer quartic family and associated quadric system:
    `Papers.«arxiv-0905.3346».exists_prim_mod_pow_aitken_lemmermeyer`,
    `Papers.«arxiv-0905.3346».aitken_lemmermeyer_hasse_counterexample`,
    `Papers.«arxiv-0905.3346».aitken_lemmermeyer_quadric_system_hasse_counterexample`,
    `Papers.«arxiv-0905.3346».aitken_lemmermeyer_seventeen_nineteen_hasse_counterexample`.
  * Primitive modular solvability and full Hasse-principle failure for the Lind–Reichardt equation
    $x^4 - 17 y^4 = 2 z^2$:
    `Papers.«arxiv-0905.3346».exists_prim_mod_pow_lind_reichardt`,
    `Papers.«arxiv-0905.3346».lind_reichardt_hasse_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_0905_3346

/-! ### 1. Real solvability of `x ^ 4 - q * y ^ 4 = d * z ^ 2` -/

section RealSolvability

/-- **Real solvability of the Aitken–Lemmermeyer quartic family**: for any positive natural number
`q > 0` and nonzero integer `d ≠ 0`, the quartic equation `x ^ 4 - q * y ^ 4 = d * z ^ 2` admits a
nontrivial solution in `ℝ³`. -/
theorem exists_real_ne_zero_aitken_lemmermeyer {q : ℕ} {d : ℤ} (hq : 0 < q) (hd : d ≠ 0) :
    ∃ x y z : ℝ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      x ^ 4 - (q : ℝ) * y ^ 4 = (d : ℝ) * z ^ 2 := by
  rcases lt_or_gt_of_ne hd with hd_neg | hd_pos
  · have hq_real : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have hnd_real : (0 : ℝ) < -(d : ℝ) := neg_pos.mpr (Int.cast_lt_zero.mpr hd_neg)
    have hquot_pos : 0 < (q : ℝ) / -(d : ℝ) := div_pos hq_real hnd_real
    refine ⟨0, 1, Real.sqrt ((q : ℝ) / -(d : ℝ)),
      Or.inr (Or.inr (Real.sqrt_pos.mpr hquot_pos).ne'), ?_⟩
    have hsq : Real.sqrt ((q : ℝ) / -(d : ℝ)) ^ 2 = (q : ℝ) / -(d : ℝ) :=
      Real.sq_sqrt hquot_pos.le
    have hd_ne : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd
    rw [hsq]
    field_simp [hd_ne]
    ring
  · have hd_real : (0 : ℝ) < (d : ℝ) := Int.cast_pos.mpr hd_pos
    have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_real
    refine ⟨Real.sqrt (Real.sqrt (d : ℝ)), 0, 1,
      Or.inl (Real.sqrt_pos.mpr hsd_pos).ne', ?_⟩
    have hsq1 : Real.sqrt (Real.sqrt (d : ℝ)) ^ 2 = Real.sqrt (d : ℝ) :=
      Real.sq_sqrt hsd_pos.le
    have hsq2 : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt hd_real.le
    calc Real.sqrt (Real.sqrt (d : ℝ)) ^ 4 - (q : ℝ) * 0 ^ 4
        = (Real.sqrt (Real.sqrt (d : ℝ)) ^ 2) ^ 2 := by ring
      _ = Real.sqrt (d : ℝ) ^ 2 := by rw [hsq1]
      _ = (d : ℝ) * 1 ^ 2 := by rw [hsq2]; ring

end RealSolvability

/-! ### 2. `2`-adic and odd-prime Hensel lifting -/

section HenselLifting

private lemma exists_odd_fourth_pow_mod_two_pow_add_four {q : ℕ} (hq16 : q % 16 = 1) :
    ∀ n : ℕ, ∃ x : ℤ, Odd x ∧ x ^ 4 ≡ (q : ℤ) [ZMOD (2 : ℤ) ^ (n + 4)]
  | 0 => by
    refine ⟨1, odd_one, ?_⟩
    change (1 : ℤ) ^ 4 ≡ (q : ℤ) [ZMOD 16]
    rw [Int.ModEq]
    omega
  | n + 1 => by
    obtain ⟨x, ⟨u, rfl⟩, hx⟩ := exists_odd_fourth_pow_mod_two_pow_add_four hq16 n
    obtain ⟨r, hr⟩ := Int.modEq_iff_dvd.mp hx.symm
    let P : ℤ := (2 : ℤ) ^ n
    have hP4 : (2 : ℤ) ^ (n + 4) = 16 * P := by ring
    have hP5 : (2 : ℤ) ^ (n + 1 + 4) = 32 * P := by ring
    rcases Int.even_or_odd r with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · refine ⟨2 * u + 1, ⟨u, rfl⟩, ?_⟩
      rw [Int.modEq_iff_dvd]
      refine ⟨-s, ?_⟩
      rw [hP4] at hr
      rw [hP5]
      linear_combination -hr
    · have hP2 : (2 : ℤ) ^ (n + 2) = 4 * P := by ring
      refine ⟨2 * u + 1 + (2 : ℤ) ^ (n + 2), ⟨u + 2 * P, by rw [hP2]; ring⟩, ?_⟩
      rw [Int.modEq_iff_dvd]
      refine ⟨-(s + 1 + 4 * u ^ 3 + 6 * u ^ 2 + 3 * u +
          3 * (2 * u + 1) ^ 2 * P + 8 * (2 * u + 1) * P ^ 2 + 8 * P ^ 3), ?_⟩
      rw [hP4] at hr
      rw [hP5, hP2]
      linear_combination -hr

private lemma exists_prim_mod_two_pow_aitken_lemmermeyer {q : ℕ} (hq16 : q % 16 = 1) (d : ℤ)
    (k : ℕ) :
    ∃ x y z : ℤ, (¬ (2 : ℤ) ∣ x ∨ ¬ (2 : ℤ) ∣ y ∨ ¬ (2 : ℤ) ∣ z) ∧
      x ^ 4 - (q : ℤ) * y ^ 4 ≡ d * z ^ 2 [ZMOD (2 : ℤ) ^ k] := by
  obtain ⟨x, _, hx⟩ := exists_odd_fourth_pow_mod_two_pow_add_four hq16 k
  have hx' : x ^ 4 ≡ (q : ℤ) [ZMOD (2 : ℤ) ^ k] :=
    hx.of_dvd (pow_dvd_pow (2 : ℤ) (by omega : k ≤ k + 4))
  refine ⟨x, 1, 0, Or.inr (Or.inl (by omega)), ?_⟩
  simpa using hx'.sub_right (q : ℤ)

private lemma hensel_lift_first_order {p : ℕ} {f f' : ℤ → ℤ}
    (htaylor : ∀ u h : ℤ, ∃ r : ℤ, f (u + h) = f u + f' u * h + r * h ^ 2)
    (hderiv_cong : ∀ a b : ℤ, a ≡ b [ZMOD (p : ℤ)] → f' a ≡ f' b [ZMOD (p : ℤ)])
    (hp : p.Prime) {u₁ : ℤ}
    (hroot : f u₁ ≡ 0 [ZMOD (p : ℤ)])
    (hderiv : ¬ (p : ℤ) ∣ f' u₁)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ u : ℤ, u ≡ u₁ [ZMOD (p : ℤ)] ∧ f u ≡ 0 [ZMOD (p : ℤ) ^ k] := by
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  refine Nat.le_induction ?_ ?_ k hk
  · exact ⟨u₁, Int.ModEq.refl u₁, by simpa using hroot⟩
  · intro n hn ⟨u, hu_mod, hu_root⟩
    obtain ⟨q₀, hq₀⟩ := Int.modEq_zero_iff_dvd.mp hu_root
    have hdu : ¬ (p : ℤ) ∣ f' u := by
      intro hdvd
      have hcong := hderiv_cong u u₁ hu_mod
      exact hderiv ((dvd_sub_right hdvd).mp hcong.symm.dvd)
    obtain ⟨b, a, hbez⟩ := hp_int.coprime_iff_not_dvd.mpr hdu
    let t : ℤ := -a * q₀
    let h : ℤ := t * (p : ℤ) ^ n
    obtain ⟨r, hr⟩ := htaylor u h
    refine ⟨u + h, ?_, ?_⟩
    · obtain ⟨c, hc⟩ : (p : ℤ) ∣ (p : ℤ) ^ n := dvd_pow_self (p : ℤ) (by omega)
      have hmod_step : u + h ≡ u [ZMOD (p : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨-t * c, ?_⟩
        dsimp only [h]
        rw [hc]
        ring
      exact hmod_step.trans hu_mod
    · rw [Int.modEq_zero_iff_dvd]
      have hpow2 : ((p : ℤ) ^ n) ^ 2 = (p : ℤ) ^ (n + 1) * (p : ℤ) ^ (n - 1) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
      refine ⟨q₀ * b + r * t ^ 2 * (p : ℤ) ^ (n - 1), ?_⟩
      calc f (u + h)
          = f u + f' u * (t * (p : ℤ) ^ n) + r * (t * (p : ℤ) ^ n) ^ 2 := hr
        _ = (p : ℤ) ^ n * q₀ * (1 - a * f' u) + r * t ^ 2 * ((p : ℤ) ^ n) ^ 2 := by
            rw [hq₀]
            dsimp only [t]
            ring
        _ = (p : ℤ) ^ n * q₀ * (b * (p : ℤ)) +
              r * t ^ 2 * ((p : ℤ) ^ (n + 1) * (p : ℤ) ^ (n - 1)) := by
            have h1 : 1 - a * f' u = b * (p : ℤ) := by linear_combination -hbez
            rw [h1, hpow2]
        _ = (p : ℤ) ^ (n + 1) * (q₀ * b + r * t ^ 2 * (p : ℤ) ^ (n - 1)) := by
            rw [pow_succ]
            ring

private lemma int_not_dvd_of_modEq_val {p : ℕ} [NeZero p] {u : ℤ} {x₀ : ZMod p}
    (hx₀ : x₀ ≠ 0) (hu : u ≡ (x₀.val : ℤ) [ZMOD (p : ℤ)]) :
    ¬ (p : ℤ) ∣ u := by
  intro hdvd
  have hdvd_val : (p : ℤ) ∣ (x₀.val : ℤ) := (dvd_sub_right hdvd).mp hu.symm.dvd
  have hcast0 : ((x₀.val : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (x₀.val : ℤ) p).mpr hdvd_val
  rw [Int.cast_natCast, ZMod.natCast_zmod_val] at hcast0
  exact hx₀ hcast0

private lemma exists_prim_mod_pow_of_zmod_sol {q : ℕ} {d : ℤ} {p k : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) (hk : 1 ≤ k)
    {x₀ y₀ z₀ : ZMod p}
    (hsol : x₀ ^ 4 - (q : ZMod p) * y₀ ^ 4 = (d : ZMod p) * z₀ ^ 2)
    (hnsing : x₀ ≠ 0 ∨ (y₀ ≠ 0 ∧ (q : ZMod p) ≠ 0) ∨ (z₀ ≠ 0 ∧ (d : ZMod p) ≠ 0)) :
    ∃ x y z : ℤ, (¬ (p : ℤ) ∣ x ∨ ¬ (p : ℤ) ∣ y ∨ ¬ (p : ℤ) ∣ z) ∧
      x ^ 4 - (q : ℤ) * y ^ 4 ≡ d * z ^ 2 [ZMOD (p : ℤ) ^ k] := by
  let _ : Fact p.Prime := ⟨hp⟩
  have htwo_ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hp2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have heq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
    subst heq
    exact absurd hp_odd (by decide)
  have hfour_ne : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by ring]
    exact mul_ne_zero htwo_ne htwo_ne
  have hroot0 : ((x₀.val : ℤ) ^ 4 - (q : ℤ) * (y₀.val : ℤ) ^ 4 - d * (z₀.val : ℤ) ^ 2) ≡ 0
      [ZMOD (p : ℤ)] := by
    rw [Int.modEq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [ZMod.natCast_zmod_val]
    linear_combination hsol
  rcases hnsing with hx₀ | ⟨hy₀, hq₀⟩ | ⟨hz₀, hd₀⟩
  · have hderiv : ¬ (p : ℤ) ∣ 4 * (x₀.val : ℤ) ^ 3 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val]
      exact mul_ne_zero hfour_ne (pow_ne_zero 3 hx₀)
    obtain ⟨x, hx_mod, hx_root⟩ := hensel_lift_first_order
      (f := fun u ↦ u ^ 4 - (q : ℤ) * (y₀.val : ℤ) ^ 4 - d * (z₀.val : ℤ) ^ 2)
      (f' := fun u ↦ 4 * u ^ 3)
      (fun u h ↦ ⟨6 * u ^ 2 + 4 * u * h + h ^ 2, by ring⟩)
      (fun a b hab ↦ (hab.pow 3).mul_left 4)
      hp hroot0 hderiv hk
    refine ⟨x, y₀.val, z₀.val, Or.inl (int_not_dvd_of_modEq_val hx₀ hx_mod), ?_⟩
    rw [Int.modEq_iff_dvd]
    obtain ⟨r, hr⟩ := Int.modEq_zero_iff_dvd.mp hx_root
    exact ⟨-r, by linear_combination -hr⟩
  · have hderiv : ¬ (p : ℤ) ∣ -4 * (q : ℤ) * (y₀.val : ℤ) ^ 3 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val]
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hfour_ne) hq₀) (pow_ne_zero 3 hy₀)
    obtain ⟨y, hy_mod, hy_root⟩ := hensel_lift_first_order
      (f := fun u ↦ (x₀.val : ℤ) ^ 4 - (q : ℤ) * u ^ 4 - d * (z₀.val : ℤ) ^ 2)
      (f' := fun u ↦ -4 * (q : ℤ) * u ^ 3)
      (fun u h ↦ ⟨-(q : ℤ) * (6 * u ^ 2 + 4 * u * h + h ^ 2), by ring⟩)
      (fun a b hab ↦ (hab.pow 3).mul_left (-4 * (q : ℤ)))
      hp hroot0 hderiv hk
    refine ⟨x₀.val, y, z₀.val, Or.inr (Or.inl (int_not_dvd_of_modEq_val hy₀ hy_mod)), ?_⟩
    rw [Int.modEq_iff_dvd]
    obtain ⟨r, hr⟩ := Int.modEq_zero_iff_dvd.mp hy_root
    exact ⟨-r, by linear_combination -hr⟩
  · have hderiv : ¬ (p : ℤ) ∣ -2 * d * (z₀.val : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val]
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr htwo_ne) hd₀) hz₀
    obtain ⟨z, hz_mod, hz_root⟩ := hensel_lift_first_order
      (f := fun u ↦ (x₀.val : ℤ) ^ 4 - (q : ℤ) * (y₀.val : ℤ) ^ 4 - d * u ^ 2)
      (f' := fun u ↦ -2 * d * u)
      (fun _ _ ↦ ⟨-d, by ring⟩)
      (fun a b hab ↦ hab.mul_left (-2 * d))
      hp hroot0 hderiv hk
    refine ⟨x₀.val, y₀.val, z, Or.inr (Or.inr (int_not_dvd_of_modEq_val hz₀ hz_mod)), ?_⟩
    rw [Int.modEq_iff_dvd]
    obtain ⟨r, hr⟩ := Int.modEq_zero_iff_dvd.mp hz_root
    exact ⟨-r, by linear_combination -hr⟩

end HenselLifting

/-! ### 3. Nontrivial zeros of `x ^ 4 - a * y ^ 4 = b * z ^ 2` over `ZMod p` -/

section ZModQuarticSolvability

private lemma exists_zmod_quartic_of_mod_four_eq_three {p : ℕ} [hp : Fact p.Prime]
    (hp4 : p % 4 = 3) {a b r : ZMod p} (hr0 : r ≠ 0) (hra : r * r = -a) :
    ∃ x y z : ZMod p, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ x ^ 4 - a * y ^ 4 = b * z ^ 2 := by
  have hpow : ∀ w : ZMod p, (w ^ ((p + 1) / 4)) ^ 4 = w ^ 2 := by
    intro w
    by_cases hw : w = 0
    · subst hw
      have hm_pos : 0 < (p + 1) / 4 := by omega
      simp [zero_pow hm_pos.ne']
    · rw [← pow_mul, show ((p + 1) / 4) * 4 = (p - 1) + 2 by omega, pow_add,
        ZMod.pow_card_sub_one_eq_one hw, one_mul]
  obtain ⟨u, v, huv⟩ := ZMod.sq_add_sq p b
  refine ⟨u ^ ((p + 1) / 4), (v * r⁻¹) ^ ((p + 1) / 4), 1, Or.inr (Or.inr one_ne_zero), ?_⟩
  have ha_eq : a = -(r * r) := by rw [hra, neg_neg]
  rw [hpow, hpow, ha_eq]
  have hvr : (r * r) * (v * r⁻¹) ^ 2 = v ^ 2 := by
    field_simp [hr0]
  calc u ^ 2 - -(r * r) * (v * r⁻¹) ^ 2
      = u ^ 2 + (r * r) * (v * r⁻¹) ^ 2 := by ring
    _ = u ^ 2 + v ^ 2 := by rw [hvr]
    _ = b * 1 ^ 2 := by rw [huv]; ring

private lemma exists_sq_mul_of_not_isSquare {p : ℕ} [Fact p.Prime] {b b₀ : ZMod p}
    (hb : b ≠ 0) (hnb : ¬ IsSquare b) (hb₀ : b₀ ≠ 0) (hnb₀ : ¬ IsSquare b₀) :
    ∃ s : ZMod p, s ≠ 0 ∧ b = b₀ * s ^ 2 := by
  have hqb : quadraticChar (ZMod p) b = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hnb
  have hqb₀ : quadraticChar (ZMod p) b₀ = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hnb₀
  have hprod_ne : b * b₀⁻¹ ≠ 0 := mul_ne_zero hb (inv_ne_zero hb₀)
  have hq_inv : quadraticChar (ZMod p) b₀⁻¹ = -1 := by
    have h1 : quadraticChar (ZMod p) b₀ * quadraticChar (ZMod p) b₀⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hb₀, map_one]
    rw [hqb₀] at h1
    omega
  have hq_prod : quadraticChar (ZMod p) (b * b₀⁻¹) = 1 := by
    rw [map_mul, hqb, hq_inv]
    norm_num
  obtain ⟨s, hs⟩ := (quadraticChar_one_iff_isSquare hprod_ne).mp hq_prod
  have hs0 : s ≠ 0 := fun h0 ↦ hprod_ne (by simp [hs, h0])
  refine ⟨s, hs0, ?_⟩
  calc b = b₀ * (b * b₀⁻¹) := by field_simp [hb₀]
    _ = b₀ * s ^ 2 := by rw [hs]; ring

private lemma exists_zmod_quartic_five {a b r : ZMod 5} (hb : b ≠ 0) (hnb : ¬ IsSquare b)
    (hr0 : r ≠ 0) (hra : r * r = -a) :
    ∃ x y z : ZMod 5, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ x ^ 4 - a * y ^ 4 = b * z ^ 2 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨s, hs0, rfl⟩ := exists_sq_mul_of_not_isSquare hb hnb
    (b₀ := (2 : ZMod 5)) (by decide) (by decide)
  have hfin : ∀ r : ZMod 5, r ≠ 0 →
      ∃ w ∈ ({0, 1} : Finset (ZMod 5)), (1 : ZMod 5) + r ^ 2 = 2 * w ^ 2 := by decide
  obtain ⟨w, _, hw⟩ := hfin r hr0
  refine ⟨1, 1, w * s⁻¹, Or.inl one_ne_zero, ?_⟩
  have ha_eq : a = -(r ^ 2) := by rw [sq, hra, neg_neg]
  rw [ha_eq]
  calc (1 : ZMod 5) ^ 4 - -(r ^ 2) * 1 ^ 4
      = 1 + r ^ 2 := by ring
    _ = 2 * w ^ 2 := hw
    _ = 2 * s ^ 2 * (w * s⁻¹) ^ 2 := by field_simp [hs0]

private lemma exists_zmod_quartic_thirteen {a b r : ZMod 13} (hb : b ≠ 0) (hnb : ¬ IsSquare b)
    (hr0 : r ≠ 0) (hra : r * r = -a) :
    ∃ x y z : ZMod 13, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ x ^ 4 - a * y ^ 4 = b * z ^ 2 := by
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  obtain ⟨s, hs0, rfl⟩ := exists_sq_mul_of_not_isSquare hb hnb
    (b₀ := (2 : ZMod 13)) (by decide) (by decide)
  have hfin : ∀ r : ZMod 13, r ≠ 0 →
      ∃ y ∈ ({1, 2, 4} : Finset (ZMod 13)),
        ∃ w ∈ ({0, 1, 3, 5} : Finset (ZMod 13)),
          (1 : ZMod 13) + r ^ 2 * y ^ 4 = 2 * w ^ 2 := by decide
  obtain ⟨y, _, w, _, hw⟩ := hfin r hr0
  refine ⟨1, y, w * s⁻¹, Or.inl one_ne_zero, ?_⟩
  have ha_eq : a = -(r ^ 2) := by rw [sq, hra, neg_neg]
  rw [ha_eq]
  calc (1 : ZMod 13) ^ 4 - -(r ^ 2) * y ^ 4
      = 1 + r ^ 2 * y ^ 4 := by ring
    _ = 2 * w ^ 2 := hw
    _ = 2 * s ^ 2 * (w * s⁻¹) ^ 2 := by field_simp [hs0]

private lemma exists_zmod_quartic_seventeen {a b r : ZMod 17} (hb : b ≠ 0) (hnb : ¬ IsSquare b)
    (hr0 : r ≠ 0) (hra : r * r = -a) :
    ∃ x y z : ZMod 17, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ x ^ 4 - a * y ^ 4 = b * z ^ 2 := by
  let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
  obtain ⟨s, hs0, rfl⟩ := exists_sq_mul_of_not_isSquare hb hnb
    (b₀ := (3 : ZMod 17)) (by decide) (by decide)
  have hfin : ∀ r : ZMod 17, r ≠ 0 →
      ∃ y ∈ ({1, 2} : Finset (ZMod 17)),
        ∃ w ∈ ({0, 1, 3, 4, 8} : Finset (ZMod 17)),
          (1 : ZMod 17) + r ^ 2 * y ^ 4 = 3 * w ^ 2 := by decide
  obtain ⟨y, _, w, _, hw⟩ := hfin r hr0
  refine ⟨1, y, w * s⁻¹, Or.inl one_ne_zero, ?_⟩
  have ha_eq : a = -(r ^ 2) := by rw [sq, hra, neg_neg]
  rw [ha_eq]
  calc (1 : ZMod 17) ^ 4 - -(r ^ 2) * y ^ 4
      = 1 + r ^ 2 * y ^ 4 := by ring
    _ = 3 * w ^ 2 := hw
    _ = 3 * s ^ 2 * (w * s⁻¹) ^ 2 := by field_simp [hs0]

private noncomputable def zmodExpSum (p : ℕ) [NeZero p] (S : Finset (ZMod p)) (t : ZMod p) : ℂ :=
  ∑ s ∈ S, ZMod.stdAddChar (t * s)

private lemma stdAddChar_star {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  have hpos : 0 < ringChar (ZMod p) := by
    rw [ZMod.ringChar_zmod_n p]
    exact (Fact.out : p.Prime).pos
  change (starRingEnd ℂ) (ZMod.stdAddChar x) = ZMod.stdAddChar (-x)
  rw [AddChar.starComp_apply hpos, AddChar.inv_apply]

private lemma sum_erase_zero_norm_zmodExpSum_sq {p : ℕ} [hp : Fact p.Prime]
    (S : Finset (ZMod p)) :
    ∑ t ∈ Finset.univ.erase (0 : ZMod p), ‖zmodExpSum p S t‖ ^ 2 =
      (S.card : ℝ) * ((p : ℝ) - (S.card : ℝ)) := by
  have hprim : (ZMod.stdAddChar (N := p)).IsPrimitive := ZMod.isPrimitive_stdAddChar p
  have hfull_complex : (∑ t : ZMod p, (‖zmodExpSum p S t‖ : ℂ) ^ 2) =
      (S.card : ℂ) * (p : ℂ) := by
    have hterm : ∀ t : ZMod p, (‖zmodExpSum p S t‖ : ℂ) ^ 2 =
        ∑ s₁ ∈ S, ∑ s₂ ∈ S, ZMod.stdAddChar (t * (s₁ - s₂)) := by
      intro t
      rw [← Complex.mul_conj', zmodExpSum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
      change ZMod.stdAddChar (t * s₁) * star (ZMod.stdAddChar (t * s₂)) = _
      rw [stdAddChar_star, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    trans ∑ s₁ ∈ S, ∑ t : ZMod p, ∑ s₂ ∈ S, ZMod.stdAddChar (t * (s₁ - s₂))
    · rfl
    · trans ∑ _s₁ ∈ S, (p : ℂ)
      · refine Finset.sum_congr rfl fun s₁ hs₁ ↦ ?_
        rw [Finset.sum_comm]
        trans ∑ s₂ ∈ S, if s₁ - s₂ = 0 then (p : ℂ) else 0
        · refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
          simpa [ZMod.card p] using AddChar.sum_mulShift (s₁ - s₂) hprim
        · rw [Finset.sum_eq_single s₁]
          · simp
          · intro s₂ _ hs₂
            simp [sub_ne_zero.mpr (Ne.symm hs₂)]
          · intro hnot
            exact absurd hs₁ hnot
      · simp
  have hfull : ∑ t : ZMod p, ‖zmodExpSum p S t‖ ^ 2 = (S.card : ℝ) * (p : ℝ) := by
    apply Complex.ofReal_injective
    push_cast
    exact hfull_complex
  have hzero : ‖zmodExpSum p S 0‖ ^ 2 = (S.card : ℝ) ^ 2 := by
    have hz : zmodExpSum p S 0 = (S.card : ℂ) := by
      simp [zmodExpSum]
    rw [hz, Complex.norm_natCast]
  have hsplit := Finset.add_sum_erase Finset.univ (fun t : ZMod p ↦ ‖zmodExpSum p S t‖ ^ 2)
    (Finset.mem_univ (0 : ZMod p))
  rw [hzero, hfull] at hsplit
  linarith

private lemma zmodExpSum_mul_invariant {p : ℕ} [Fact p.Prime] {H C : Finset (ZMod p)}
    (h0H : (0 : ZMod p) ∉ H)
    (hstab : ∀ h ∈ H, ∀ c ∈ C, h * c ∈ C)
    (t : ZMod p) {h : ZMod p} (hh : h ∈ H) :
    zmodExpSum p C (t * h) = zmodExpSum p C t := by
  have hh0 : h ≠ 0 := fun heq ↦ h0H (heq ▸ hh)
  have hinj : Function.Injective (fun c : ZMod p ↦ h * c) := mul_right_injective₀ hh0
  have himg_sub : C.image (fun c ↦ h * c) ⊆ C := by
    intro y hy
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hy
    exact hstab h hh c hc
  have himg_eq : C.image (fun c ↦ h * c) = C :=
    Finset.eq_of_subset_of_card_le himg_sub (by rw [Finset.card_image_of_injective C hinj])
  calc zmodExpSum p C (t * h)
      = ∑ c ∈ C, ZMod.stdAddChar (t * (h * c)) := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [mul_assoc]
    _ = ∑ y ∈ C.image (fun c ↦ h * c), ZMod.stdAddChar (t * y) := by
          rw [Finset.sum_image (fun _ _ _ _ heq ↦ hinj heq)]
    _ = zmodExpSum p C t := by rw [himg_eq]; rfl

private lemma norm_zmodExpSum_sq_le_of_mul_invariant {p : ℕ} [Fact p.Prime]
    {H C : Finset (ZMod p)} (hH_pos : 0 < H.card) (hcard : C.card = H.card)
    (h0H : (0 : ZMod p) ∉ H) (hstab : ∀ h ∈ H, ∀ c ∈ C, h * c ∈ C)
    {t : ZMod p} (ht : t ≠ 0) :
    ‖zmodExpSum p C t‖ ^ 2 ≤ (p : ℝ) - (H.card : ℝ) := by
  have hinj : Function.Injective (fun h : ZMod p ↦ t * h) := mul_right_injective₀ ht
  let T : Finset (ZMod p) := H.image (fun h ↦ t * h)
  have hT_sub : T ⊆ Finset.univ.erase 0 := by
    intro s hs
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hs
    have hh0 : h ≠ 0 := fun heq ↦ h0H (heq ▸ hh)
    exact Finset.mem_erase.mpr ⟨mul_ne_zero ht hh0, Finset.mem_univ _⟩
  have hT_sum : ∑ s ∈ T, ‖zmodExpSum p C s‖ ^ 2 = (H.card : ℝ) * ‖zmodExpSum p C t‖ ^ 2 := by
    have hconst : ∀ s ∈ T, ‖zmodExpSum p C s‖ ^ 2 = ‖zmodExpSum p C t‖ ^ 2 := by
      intro s hs
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hs
      rw [zmodExpSum_mul_invariant h0H hstab t hh]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      Finset.card_image_of_injective H hinj]
  have hle : ∑ s ∈ T, ‖zmodExpSum p C s‖ ^ 2 ≤
      ∑ s ∈ Finset.univ.erase (0 : ZMod p), ‖zmodExpSum p C s‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hT_sub (fun _ _ _ ↦ sq_nonneg _)
  rw [hT_sum, sum_erase_zero_norm_zmodExpSum_sq, hcard] at hle
  have hH_real : (0 : ℝ) < (H.card : ℝ) := Nat.cast_pos.mpr hH_pos
  exact le_of_mul_le_mul_left hle hH_real

private lemma triple_product_bound_of_disjoint_sum {p : ℕ} [Fact p.Prime]
    {A B C : Finset (ZMod p)} (hAB : B.card = A.card) (hA_pos : 0 < A.card)
    {M : ℝ} (hC_bound : ∀ t : ZMod p, t ≠ 0 → ‖zmodExpSum p C t‖ ^ 2 ≤ M)
    (hno_sol : ∀ u ∈ A, ∀ v ∈ B, ∀ w ∈ C, u + v ≠ w) :
    ((A.card : ℝ) * (C.card : ℝ)) ^ 2 ≤ ((p : ℝ) - (A.card : ℝ)) ^ 2 * M := by
  have hprim : (ZMod.stdAddChar (N := p)).IsPrimitive := ZMod.isPrimitive_stdAddChar p
  have hsum_zero : ∑ t : ZMod p,
      zmodExpSum p A t * zmodExpSum p B t * star (zmodExpSum p C t) = 0 := by
    have hexp : ∀ t : ZMod p,
        zmodExpSum p A t * zmodExpSum p B t * star (zmodExpSum p C t) =
          ∑ u ∈ A, ∑ v ∈ B, ∑ w ∈ C, ZMod.stdAddChar (t * (u + v - w)) := by
      intro t
      rw [zmodExpSum, zmodExpSum, zmodExpSum, star_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [stdAddChar_star, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    have hne : u + v - w ≠ 0 := sub_ne_zero.mpr (hno_sol u hu v hv w hw)
    simpa [ZMod.card p, hne] using AddChar.sum_mulShift (u + v - w) hprim
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun t : ZMod p ↦ zmodExpSum p A t * zmodExpSum p B t * star (zmodExpSum p C t))
    (Finset.mem_univ (0 : ZMod p))
  rw [hsum_zero] at hsplit
  have ht0 : zmodExpSum p A 0 * zmodExpSum p B 0 * star (zmodExpSum p C 0) =
      ((A.card : ℂ) * (B.card : ℂ) * (C.card : ℂ)) := by
    simp [zmodExpSum]
  have heq_neg : ((A.card : ℂ) * (B.card : ℂ) * (C.card : ℂ)) =
      - ∑ t ∈ Finset.univ.erase (0 : ZMod p),
          zmodExpSum p A t * zmodExpSum p B t * star (zmodExpSum p C t) := by
    rw [← ht0]
    linear_combination hsplit
  have hnorm_lhs : ‖((A.card : ℂ) * (B.card : ℂ) * (C.card : ℂ))‖ =
      (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) := by
    rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast]
  have h1_ne : (1 : ZMod p) ≠ 0 := one_ne_zero
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := Finset.exists_max_image (Finset.univ.erase (0 : ZMod p))
    (fun t ↦ ‖zmodExpSum p C t‖) ⟨1, Finset.mem_erase.mpr ⟨h1_ne, Finset.mem_univ 1⟩⟩
  have ht₀_ne : t₀ ≠ 0 := (Finset.mem_erase.mp ht₀_mem).1
  have htri : (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) ≤
      ∑ t ∈ Finset.univ.erase (0 : ZMod p),
        ((‖zmodExpSum p A t‖ ^ 2 + ‖zmodExpSum p B t‖ ^ 2) / 2) * ‖zmodExpSum p C t₀‖ := by
    rw [← hnorm_lhs, heq_neg, norm_neg]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t ht ↦ ?_)
    rw [norm_mul, norm_mul, norm_star]
    have hmax : ‖zmodExpSum p C t‖ ≤ ‖zmodExpSum p C t₀‖ := ht₀_max t ht
    have hamgm : ‖zmodExpSum p A t‖ * ‖zmodExpSum p B t‖ ≤
        (‖zmodExpSum p A t‖ ^ 2 + ‖zmodExpSum p B t‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖zmodExpSum p A t‖ - ‖zmodExpSum p B t‖)]
    have hprod_nonneg : 0 ≤ ‖zmodExpSum p A t‖ * ‖zmodExpSum p B t‖ :=
      mul_nonneg (norm_nonneg _) (norm_nonneg _)
    nlinarith [norm_nonneg (zmodExpSum p C t)]
  have hsum_amgm : ∑ t ∈ Finset.univ.erase (0 : ZMod p),
        ((‖zmodExpSum p A t‖ ^ 2 + ‖zmodExpSum p B t‖ ^ 2) / 2) * ‖zmodExpSum p C t₀‖ =
      (A.card : ℝ) * ((p : ℝ) - (A.card : ℝ)) * ‖zmodExpSum p C t₀‖ := by
    rw [← Finset.sum_mul]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, Finset.sum_add_distrib,
      sum_erase_zero_norm_zmodExpSum_sq, sum_erase_zero_norm_zmodExpSum_sq, hAB]
    ring
  rw [hsum_amgm, hAB] at htri
  have hA_real : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA_pos
  have hlin : (A.card : ℝ) * (C.card : ℝ) ≤ ((p : ℝ) - (A.card : ℝ)) * ‖zmodExpSum p C t₀‖ := by
    nlinarith
  have hpA_nonneg : 0 ≤ (p : ℝ) - (A.card : ℝ) := by
    have hle : A.card ≤ p := (Finset.card_le_univ A).trans_eq (ZMod.card p)
    exact sub_nonneg.mpr (Nat.cast_le.mpr hle)
  have hC_t₀ : ‖zmodExpSum p C t₀‖ ^ 2 ≤ M := hC_bound t₀ ht₀_ne
  have hAC_nonneg : 0 ≤ (A.card : ℝ) * (C.card : ℝ) := by positivity
  nlinarith [norm_nonneg (zmodExpSum p C t₀), sq_nonneg ((p : ℝ) - (A.card : ℝ))]

private lemma card_squares_ge_half {p : ℕ} [hp : Fact p.Prime] :
    p - 1 ≤ 2 * ((Finset.univ.erase (0 : ZMod p)).image (fun x ↦ x ^ 2)).card := by
  let U : Finset (ZMod p) := Finset.univ.erase 0
  have hU_card : U.card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card p]
  rw [← hU_card]
  refine Finset.card_le_mul_card_image U 2 fun y hy ↦ ?_
  obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp hy
  have hsub : U.filter (fun x ↦ x ^ 2 = x₀ ^ 2) ⊆ {x₀, -x₀} := by
    intro x hx
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (Finset.mem_filter.mp hx).2 with rfl | rfl <;> simp
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_insert_le x₀ {-x₀}).trans (by simp))

private lemma card_fourth_powers_ge_quarter {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1) :
    p - 1 ≤ 4 * ((Finset.univ.erase (0 : ZMod p)).image (fun x ↦ x ^ 4)).card := by
  let U : Finset (ZMod p) := Finset.univ.erase 0
  have hU_card : U.card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card p]
  have hsq_neg1 : IsSquare (-1 : ZMod p) := by
    rw [FiniteField.isSquare_neg_one_iff, ZMod.card p]
    omega
  obtain ⟨i₀, hi₀⟩ := hsq_neg1
  rw [← hU_card]
  refine Finset.card_le_mul_card_image U 4 fun y hy ↦ ?_
  obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp hy
  have hsub : U.filter (fun x ↦ x ^ 4 = x₀ ^ 4) ⊆ {x₀, -x₀, x₀ * i₀, -(x₀ * i₀)} := by
    intro x hx
    have h4 : (x ^ 2) ^ 2 = (x₀ ^ 2) ^ 2 := by
      linear_combination (Finset.mem_filter.mp hx).2
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h4 with h2 | h2
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with rfl | rfl <;> simp
    · have h2' : x ^ 2 = (x₀ * i₀) ^ 2 := by
        calc x ^ 2 = -(x₀ ^ 2) := h2
          _ = x₀ ^ 2 * (-1) := by ring
          _ = x₀ ^ 2 * (i₀ * i₀) := by rw [hi₀]
          _ = (x₀ * i₀) ^ 2 := by ring
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2' with rfl | rfl <;> simp
  refine (Finset.card_le_card hsub).trans ?_
  have c1 := Finset.card_insert_le x₀ {-x₀, x₀ * i₀, -(x₀ * i₀)}
  have c2 := Finset.card_insert_le (-x₀) {x₀ * i₀, -(x₀ * i₀)}
  have c3 := Finset.card_insert_le (x₀ * i₀) {-(x₀ * i₀)}
  simp only [Finset.card_singleton] at c3
  omega

private lemma exists_zmod_quartic_of_mod_four_eq_one_large {p : ℕ} [hp : Fact p.Prime]
    (hp4 : p % 4 = 1) (hp29 : 29 ≤ p) {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ x y z : ZMod p, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ x ^ 4 - a * y ^ 4 = b * z ^ 2 := by
  let U : Finset (ZMod p) := Finset.univ.erase 0
  let H₄ : Finset (ZMod p) := U.image (fun x ↦ x ^ 4)
  let H₂ : Finset (ZMod p) := U.image (fun x ↦ x ^ 2)
  let B : Finset (ZMod p) := H₄.image (fun u ↦ -a * u)
  let C : Finset (ZMod p) := H₂.image (fun v ↦ b * v)
  have h0H₂ : (0 : ZMod p) ∉ H₂ := by
    intro h0
    obtain ⟨x, hx, hx2⟩ := Finset.mem_image.mp h0
    exact (Finset.mem_erase.mp hx).1 (sq_eq_zero_iff.mp hx2)
  have h1H₂ : (1 : ZMod p) ∈ H₂ :=
    Finset.mem_image.mpr ⟨1, Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ 1⟩, one_pow 2⟩
  have h1H₄ : (1 : ZMod p) ∈ H₄ :=
    Finset.mem_image.mpr ⟨1, Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ 1⟩, one_pow 4⟩
  have hB_card : B.card = H₄.card :=
    Finset.card_image_of_injective H₄ (mul_right_injective₀ (neg_ne_zero.mpr ha))
  have hC_card : C.card = H₂.card :=
    Finset.card_image_of_injective H₂ (mul_right_injective₀ hb)
  have hstab : ∀ h ∈ H₂, ∀ c ∈ C, h * c ∈ C := by
    intro h hh c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    have hxy : x * y ∈ U := Finset.mem_erase.mpr
      ⟨mul_ne_zero (Finset.mem_erase.mp hx).1 (Finset.mem_erase.mp hy).1, Finset.mem_univ _⟩
    refine Finset.mem_image.mpr ⟨(x * y) ^ 2, Finset.mem_image.mpr ⟨x * y, hxy, rfl⟩, ?_⟩
    ring
  have hH₂_le_p : H₂.card ≤ p - 1 := by
    have hsub : H₂ ⊆ U := by
      intro s hs
      exact Finset.mem_erase.mpr ⟨fun h0 ↦ h0H₂ (h0 ▸ hs), Finset.mem_univ _⟩
    simpa [U, ZMod.card p] using Finset.card_le_card hsub
  have hH₄_le_p : H₄.card ≤ p - 1 := by
    have hsub : H₄ ⊆ U := by
      intro s hs
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
      exact Finset.mem_erase.mpr
        ⟨pow_ne_zero 4 (Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩
    simpa [U, ZMod.card p] using Finset.card_le_card hsub
  by_contra hno
  have hdisj : ∀ u ∈ H₄, ∀ v ∈ B, ∀ w ∈ C, u + v ≠ w := by
    intro u hu v hv w hw huv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hu'
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hv'
    apply hno
    refine ⟨x, y, z, Or.inl (Finset.mem_erase.mp hx).1, ?_⟩
    linear_combination huv
  have hM_nonneg : 0 ≤ (p : ℝ) - (H₂.card : ℝ) :=
    sub_nonneg.mpr (Nat.cast_le.mpr (hH₂_le_p.trans (Nat.sub_le p 1)))
  have hbound := triple_product_bound_of_disjoint_sum hB_card
    (Finset.card_pos.mpr ⟨1, h1H₄⟩)
    (fun t ht ↦ norm_zmodExpSum_sq_le_of_mul_invariant
      (Finset.card_pos.mpr ⟨1, h1H₂⟩) hC_card h0H₂ hstab ht)
    hdisj
  rw [hC_card] at hbound
  let m : ℕ := (p - 1) / 4
  have hp_eq : p = 4 * m + 1 := by omega
  have hm7 : 7 ≤ m := by omega
  have hH₄_ge : m ≤ H₄.card := by
    have h := card_fourth_powers_ge_quarter (p := p) hp4
    change p - 1 ≤ 4 * H₄.card at h
    omega
  have hH₂_ge : 2 * m ≤ H₂.card := by
    have h := card_squares_ge_half (p := p)
    change p - 1 ≤ 2 * H₂.card at h
    omega
  have hm_real : (7 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm7
  have hp_real : (p : ℝ) = 4 * (m : ℝ) + 1 := by exact_mod_cast hp_eq
  have hH₄_real : (m : ℝ) ≤ (H₄.card : ℝ) := Nat.cast_le.mpr hH₄_ge
  have hH₂_real : 2 * (m : ℝ) ≤ (H₂.card : ℝ) := by exact_mod_cast hH₂_ge
  have hpA_nonneg : 0 ≤ (p : ℝ) - (H₄.card : ℝ) :=
    sub_nonneg.mpr (Nat.cast_le.mpr (hH₄_le_p.trans (Nat.sub_le p 1)))
  have hlhs : 4 * (m : ℝ) ^ 4 ≤ ((H₄.card : ℝ) * (H₂.card : ℝ)) ^ 2 := by
    have hprod : 2 * (m : ℝ) ^ 2 ≤ (H₄.card : ℝ) * (H₂.card : ℝ) := by nlinarith
    nlinarith
  have hrhs : ((p : ℝ) - (H₄.card : ℝ)) ^ 2 * ((p : ℝ) - (H₂.card : ℝ)) ≤
      (3 * (m : ℝ) + 1) ^ 2 * (2 * (m : ℝ) + 1) := by
    have h1 : (p : ℝ) - (H₄.card : ℝ) ≤ 3 * (m : ℝ) + 1 := by linarith
    have h2 : (p : ℝ) - (H₂.card : ℝ) ≤ 2 * (m : ℝ) + 1 := by linarith
    have hsq : ((p : ℝ) - (H₄.card : ℝ)) ^ 2 ≤ (3 * (m : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith
  have hpoly : 4 * (m : ℝ) ^ 4 ≤ (3 * (m : ℝ) + 1) ^ 2 * (2 * (m : ℝ) + 1) :=
    hlhs.trans (hbound.trans hrhs)
  let d₀ : ℝ := (m : ℝ) - 7
  have hd₀ : 0 ≤ d₀ := by dsimp [d₀]; linarith
  have hm_d₀ : (m : ℝ) = d₀ + 7 := by dsimp [d₀]; ring
  rw [hm_d₀] at hpoly
  nlinarith [sq_nonneg d₀, sq_nonneg (d₀ ^ 2), mul_nonneg hd₀ (sq_nonneg d₀)]

private lemma exists_zmod_ne_zero_quartic_eq_sq {p : ℕ} [hp : Fact p.Prime] (hp_odd : Odd p)
    {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ x y z : ZMod p, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ x ^ 4 - a * y ^ 4 = b * z ^ 2 := by
  by_cases hsq_b : IsSquare b
  · obtain ⟨s, rfl⟩ := hsq_b
    have hs : s ≠ 0 := fun h0 ↦ hb (by simp [h0])
    exact ⟨s, 0, s, Or.inl hs, by ring⟩
  · by_cases hsq_ab : IsSquare (-a * b⁻¹)
    · obtain ⟨s, hs⟩ := hsq_ab
      refine ⟨0, 1, s, Or.inr (Or.inl one_ne_zero), ?_⟩
      calc (0 : ZMod p) ^ 4 - a * 1 ^ 4
          = b * (-a * b⁻¹) := by field_simp [hb]; ring
        _ = b * s ^ 2 := by rw [hs]; ring
    · have hqb : quadraticChar (ZMod p) b = -1 :=
        quadraticChar_neg_one_iff_not_isSquare.mpr hsq_b
      have hqab : quadraticChar (ZMod p) (-a * b⁻¹) = -1 :=
        quadraticChar_neg_one_iff_not_isSquare.mpr hsq_ab
      have hqa : quadraticChar (ZMod p) (-a) = 1 := by
        have hdecomp : -a = (-a * b⁻¹) * b := by field_simp [hb]
        rw [hdecomp, map_mul, hqab, hqb]
        norm_num
      obtain ⟨r, hr⟩ := (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr ha)).mp hqa
      have hr0 : r ≠ 0 := fun h0 ↦ neg_ne_zero.mpr ha (by simp [hr, h0])
      have hp_mod : p % 4 = 1 ∨ p % 4 = 3 := by
        obtain ⟨m, rfl⟩ := hp_odd
        omega
      rcases hp_mod with hp4 | hp4
      · by_cases hp29 : 29 ≤ p
        · exact exists_zmod_quartic_of_mod_four_eq_one_large hp4 hp29 ha hb
        · push Not at hp29
          let m : ℕ := p / 4
          have hp_eq : p = 4 * m + 1 := by omega
          have hm_lt : m < 7 := by omega
          interval_cases m
          · have hp1 : p = 1 := by omega
            subst hp1
            exact absurd hp.1 (by decide)
          · have hp5 : p = 5 := by omega
            subst hp5
            exact exists_zmod_quartic_five hb hsq_b hr0 hr.symm
          · have hp9 : p = 9 := by omega
            subst hp9
            exact absurd hp.1 (by decide)
          · have hp13 : p = 13 := by omega
            subst hp13
            exact exists_zmod_quartic_thirteen hb hsq_b hr0 hr.symm
          · have hp17 : p = 17 := by omega
            subst hp17
            exact exists_zmod_quartic_seventeen hb hsq_b hr0 hr.symm
          · have hp21 : p = 21 := by omega
            subst hp21
            exact absurd hp.1 (by decide)
          · have hp25 : p = 25 := by omega
            subst hp25
            exact absurd hp.1 (by decide)
      · exact exists_zmod_quartic_of_mod_four_eq_three hp4 hr0 hr.symm

end ZModQuarticSolvability

/-! ### 4. Prime-power local solvability and Hasse-principle counterexamples -/

section MainTheorems

/-- **Prime-power primitive modular solvability of the Aitken–Lemmermeyer family**: let `q` be a
prime with `q ≡ 1 (mod 16)` and let `d` be an integer such that `d` is a nonzero square modulo `q`
and `q` is a fourth power modulo every odd prime dividing `d`. Then for every prime `p` and
exponent `k ≥ 1`, the quartic congruence `x ^ 4 - q * y ^ 4 ≡ d * z ^ 2 (mod p ^ k)` admits an
integer solution `(x, y, z)` not divisible simultaneously by `p`. -/
theorem exists_prim_mod_pow_aitken_lemmermeyer {q : ℕ} {d : ℤ}
    (hq : q.Prime) (hq16 : q % 16 = 1)
    (hd_sq : (d : ZMod q) ≠ 0 ∧ IsSquare (d : ZMod q))
    (hodd_div : ∀ p : ℕ, p.Prime → Odd p → (p : ℤ) ∣ d → ∃ t : ZMod p, t ^ 4 = (q : ZMod p))
    {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    ∃ x y z : ℤ, (¬ (p : ℤ) ∣ x ∨ ¬ (p : ℤ) ∣ y ∨ ¬ (p : ℤ) ∣ z) ∧
      x ^ 4 - (q : ℤ) * y ^ 4 ≡ d * z ^ 2 [ZMOD (p : ℤ) ^ k] := by
  rcases hp.eq_two_or_odd with rfl | hp_odd_mod
  · exact exists_prim_mod_two_pow_aitken_lemmermeyer hq16 d k
  · have hp_odd : Odd p := Nat.odd_iff.mpr hp_odd_mod
    by_cases hpq : p = q
    · subst hpq
      obtain ⟨hd_ne0, ⟨s, hs⟩⟩ := hd_sq
      have hs0 : s ≠ 0 := fun h0 ↦ hd_ne0 (by simp [hs, h0])
      refine exists_prim_mod_pow_of_zmod_sol hp hp_odd hk (x₀ := s) (y₀ := 0) (z₀ := s) ?_
        (Or.inl hs0)
      rw [hs]
      ring
    · have hqp_ne : (q : ZMod p) ≠ 0 := by
        intro h0
        have hpq_dvd : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp h0
        exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hpq_dvd)
      by_cases hpd : (p : ℤ) ∣ d
      · obtain ⟨t, ht⟩ := hodd_div p hp hp_odd hpd
        have ht0 : t ≠ 0 := fun h0 ↦ hqp_ne (by simpa [h0] using ht.symm)
        refine exists_prim_mod_pow_of_zmod_sol hp hp_odd hk (x₀ := t) (y₀ := 1) (z₀ := 0) ?_
          (Or.inl ht0)
        rw [ht]
        ring
      · let _ : Fact p.Prime := ⟨hp⟩
        have hd_ne : (d : ZMod p) ≠ 0 := fun h0 ↦
          hpd ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp h0)
        obtain ⟨x₀, y₀, z₀, hnz, hsol⟩ :=
          exists_zmod_ne_zero_quartic_eq_sq hp_odd hqp_ne hd_ne
        refine exists_prim_mod_pow_of_zmod_sol hp hp_odd hk hsol ?_
        rcases hnz with hx₀ | hy₀ | hz₀
        · exact Or.inl hx₀
        · exact Or.inr (Or.inl ⟨hy₀, hqp_ne⟩)
        · exact Or.inr (Or.inr ⟨hz₀, hd_ne⟩)

/-- **Complete Hasse-principle failure for the Aitken–Lemmermeyer quartic family**: let `q` be a
prime with `q ≡ 1 (mod 16)` and let `d` be a squarefree integer such that `d` is a nonzero square
modulo `q`, `d` is not a fourth power modulo `q`, and `q` is a fourth power modulo every odd prime
`p` dividing `d`. Then `x ^ 4 - q * y ^ 4 = d * z ^ 2` has no nontrivial solution in `ℤ³`, yet
admits a nontrivial solution in `ℝ³` and a `p`-primitive integer solution modulo `p ^ k` for every
prime `p` and exponent `k ≥ 1`. -/
theorem aitken_lemmermeyer_hasse_counterexample {q : ℕ} {d : ℤ}
    (hq : q.Prime) (hq16 : q % 16 = 1) (hd : Squarefree d)
    (hd_sq : (d : ZMod q) ≠ 0 ∧ IsSquare (d : ZMod q))
    (hd_not_fourth : ¬ ∃ t : ZMod q, t ^ 4 = (d : ZMod q))
    (hodd_div : ∀ p : ℕ, p.Prime → Odd p → (p : ℤ) ∣ d → ∃ t : ZMod p, t ^ 4 = (q : ZMod p)) :
    (¬ ∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ x ^ 4 - (q : ℤ) * y ^ 4 = d * z ^ 2) ∧
    (∃ x y z : ℝ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ x ^ 4 - (q : ℝ) * y ^ 4 = (d : ℝ) * z ^ 2) ∧
    (∀ p k : ℕ, p.Prime → 1 ≤ k →
      ∃ x y z : ℤ, (¬ (p : ℤ) ∣ x ∨ ¬ (p : ℤ) ∣ y ∨ ¬ (p : ℤ) ∣ z) ∧
        x ^ 4 - (q : ℤ) * y ^ 4 ≡ d * z ^ 2 [ZMOD (p : ℤ) ^ k]) :=
  ⟨not_exists_int_ne_zero_aitken_lemmermeyer hq hq16 hd hd_sq hd_not_fourth hodd_div,
   exists_real_ne_zero_aitken_lemmermeyer hq.pos hd.ne_zero,
   fun _ _ hp hk ↦ exists_prim_mod_pow_aitken_lemmermeyer hq hq16 hd_sq hodd_div hp hk⟩

/-- **Complete Hasse-principle failure for the Aitken–Lemmermeyer quadric system**: let `q` be a
prime with `q ≡ 1 (mod 16)` and let `d` be a squarefree integer such that `d` is a nonzero square
modulo `q`, `d` is not a fourth power modulo `q`, and `q` is a fourth power modulo every odd prime
`p` dividing `d`. Then the quadric system `u ^ 2 - q * w ^ 2 = d * z ^ 2`, `u * w = v ^ 2` has no
nontrivial solution in `ℤ⁴`, yet admits a nontrivial solution in `ℝ⁴` and a `p`-primitive integer
solution modulo `p ^ k` for every prime `p` and exponent `k ≥ 1`. -/
theorem aitken_lemmermeyer_quadric_system_hasse_counterexample {q : ℕ} {d : ℤ}
    (hq : q.Prime) (hq16 : q % 16 = 1) (hd : Squarefree d)
    (hd_sq : (d : ZMod q) ≠ 0 ∧ IsSquare (d : ZMod q))
    (hd_not_fourth : ¬ ∃ t : ZMod q, t ^ 4 = (d : ZMod q))
    (hodd_div : ∀ p : ℕ, p.Prime → Odd p → (p : ℤ) ∣ d → ∃ t : ZMod p, t ^ 4 = (q : ZMod p)) :
    (¬ ∃ u v w z : ℤ, (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0 ∨ z ≠ 0) ∧
      u ^ 2 - (q : ℤ) * w ^ 2 = d * z ^ 2 ∧ u * w = v ^ 2) ∧
    (∃ u v w z : ℝ, (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0 ∨ z ≠ 0) ∧
      u ^ 2 - (q : ℝ) * w ^ 2 = (d : ℝ) * z ^ 2 ∧ u * w = v ^ 2) ∧
    (∀ p k : ℕ, p.Prime → 1 ≤ k →
      ∃ u v w z : ℤ, (¬ (p : ℤ) ∣ u ∨ ¬ (p : ℤ) ∣ v ∨ ¬ (p : ℤ) ∣ w ∨ ¬ (p : ℤ) ∣ z) ∧
        u ^ 2 - (q : ℤ) * w ^ 2 ≡ d * z ^ 2 [ZMOD (p : ℤ) ^ k] ∧
        u * w ≡ v ^ 2 [ZMOD (p : ℤ) ^ k]) := by
  refine ⟨?_, ?_, fun p k hp hk ↦ ?_⟩
  · rintro ⟨u, v, w, z, hnz, heq, huw⟩
    apply not_exists_int_ne_zero_aitken_lemmermeyer hq hq16 hd hd_sq hd_not_fourth hodd_div
    obtain ⟨x, y, z', hnz', heq'⟩ :=
      (exists_int_ne_zero_quartic_eq_sq_iff_quadric_system
        (a := 1) (b := 0) (c := -(q : ℤ)) (d := d)).mpr
        ⟨u, v, w, z, hnz, by linear_combination heq, huw⟩
    exact ⟨x, y, z', hnz', by linear_combination heq'⟩
  · obtain ⟨x, y, z, hnz, heq⟩ := exists_real_ne_zero_aitken_lemmermeyer hq.pos hd.ne_zero
    obtain ⟨u, v, w, z', hnz', heq', huw⟩ :=
      (exists_real_ne_zero_quartic_eq_sq_iff_quadric_system
        (a := 1) (b := 0) (c := -(q : ℤ)) (d := d)).mp
        ⟨x, y, z, hnz, by push_cast; linear_combination heq⟩
    exact ⟨u, v, w, z', hnz', by push_cast at heq'; linear_combination heq', huw⟩
  · obtain ⟨x, y, z, hprim, hmod⟩ :=
      exists_prim_mod_pow_aitken_lemmermeyer hq hq16 hd_sq hodd_div hp hk
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    refine ⟨x ^ 2, x * y, y ^ 2, z, ?_, ?_, ?_⟩
    · rcases hprim with hx | hy | hz
      · exact Or.inl fun hdvd ↦ hx (hp_int.dvd_of_dvd_pow hdvd)
      · exact Or.inr (Or.inr (Or.inl fun hdvd ↦ hy (hp_int.dvd_of_dvd_pow hdvd)))
      · exact Or.inr (Or.inr (Or.inr hz))
    · convert hmod using 1; ring
    · exact (by ring : x ^ 2 * y ^ 2 = (x * y) ^ 2) ▸ Int.ModEq.refl _

/-- **Prime-power primitive modular solvability of the Lind–Reichardt equation**: for every prime
`p` and exponent `k ≥ 1`, the quartic congruence `x ^ 4 - 17 * y ^ 4 ≡ 2 * z ^ 2 (mod p ^ k)`
admits an integer solution `(x, y, z)` not divisible simultaneously by `p`. -/
theorem exists_prim_mod_pow_lind_reichardt {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    ∃ x y z : ℤ, (¬ (p : ℤ) ∣ x ∨ ¬ (p : ℤ) ∣ y ∨ ¬ (p : ℤ) ∣ z) ∧
      x ^ 4 - 17 * y ^ 4 ≡ 2 * z ^ 2 [ZMOD (p : ℤ) ^ k] := by
  refine exists_prim_mod_pow_aitken_lemmermeyer (q := 17) (d := 2)
    (by decide) (by norm_num) ⟨by decide, ⟨6, by decide⟩⟩ ?_ hp hk
  intro r hr hodd hrd
  have hr2 : r ∣ 2 := Int.ofNat_dvd.mp hrd
  have heq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hr2
  subst heq
  exact absurd hodd (by decide)

/-- **Complete Hasse-principle failure for the Lind–Reichardt equation**: the quartic Diophantine
equation `x ^ 4 - 17 * y ^ 4 = 2 * z ^ 2` has no nontrivial solution in `ℤ³`, yet admits a
nontrivial solution in `ℝ³` and a `p`-primitive integer solution modulo `p ^ k` for every prime `p`
and exponent `k ≥ 1`. -/
theorem lind_reichardt_hasse_counterexample :
    (¬ ∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ x ^ 4 - 17 * y ^ 4 = 2 * z ^ 2) ∧
    (∃ x y z : ℝ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ x ^ 4 - 17 * y ^ 4 = 2 * z ^ 2) ∧
    (∀ p k : ℕ, p.Prime → 1 ≤ k →
      ∃ x y z : ℤ, (¬ (p : ℤ) ∣ x ∨ ¬ (p : ℤ) ∣ y ∨ ¬ (p : ℤ) ∣ z) ∧
        x ^ 4 - 17 * y ^ 4 ≡ 2 * z ^ 2 [ZMOD (p : ℤ) ^ k]) :=
  ⟨not_exists_int_ne_zero_lind_reichardt,
   exists_real_ne_zero_lind_reichardt,
   fun _ _ hp hk ↦ exists_prim_mod_pow_lind_reichardt hp hk⟩

/-- **Concrete odd-divisor instance `x ^ 4 - 17 * y ^ 4 = 19 * z ^ 2` of the Aitken–Lemmermeyer
family**: `(q, d) = (17, 19)` satisfies all Aitken–Lemmermeyer hypotheses with an odd prime divisor
`19 ∣ d` (`5 ^ 4 ≡ 17 (mod 19)`), and `x ^ 4 - 17 * y ^ 4 = 19 * z ^ 2` has no nontrivial solution
in `ℤ³` while admitting a nontrivial solution in `ℝ³` and `p`-primitive solutions modulo `p ^ k`
for all primes `p` and `k ≥ 1`. -/
theorem aitken_lemmermeyer_seventeen_nineteen_hasse_counterexample :
    (¬ ∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ x ^ 4 - 17 * y ^ 4 = 19 * z ^ 2) ∧
    (∃ x y z : ℝ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ x ^ 4 - 17 * y ^ 4 = 19 * z ^ 2) ∧
    (∀ p k : ℕ, p.Prime → 1 ≤ k →
      ∃ x y z : ℤ, (¬ (p : ℤ) ∣ x ∨ ¬ (p : ℤ) ∣ y ∨ ¬ (p : ℤ) ∣ z) ∧
        x ^ 4 - 17 * y ^ 4 ≡ 19 * z ^ 2 [ZMOD (p : ℤ) ^ k]) := by
  have hp19 : Prime (19 : ℤ) := by decide
  simpa using aitken_lemmermeyer_hasse_counterexample (q := 17) (d := 19)
    (by decide) (by norm_num) hp19.squarefree ⟨by decide, ⟨6, by decide⟩⟩ (by decide)
    (fun p hp _ hpd ↦ by
      have hp19_nat : p ∣ 19 := Int.ofNat_dvd.mp hpd
      have heq : p = 19 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hp19_nat
      subst heq
      exact ⟨5, by decide⟩)

end MainTheorems

end Papers.arxiv_0905_3346

end
