module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moa Apagodu, "Series Evaluation of a
   Quartic Integral", arXiv:0907.4056 (v1), https://arxiv.org/abs/0907.4056v1. Public domain
   dedication under CC Public Domain (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_0907_4056.CreativeTelescoping
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Annihilating Differential Equations and ODE-to-Recurrence Translation

This module completes the Almkvist–Zeilberger creative telescoping pipeline begun in
`Papers.arxiv_0907_4056.CreativeTelescoping`. Differentiating under the integral sign and
integrating the creative telescoping identity over `(0, ∞)` yields the homogeneous second-order
linear ODEs annihilating Moll's quartic integral and its trinomial generalization. Termwise
differentiation of convergent Maclaurin series translates these ODEs into the two-step coefficient
recurrences, which together with the direct integral initial conditions at `a = 0` uniquely
determine the coefficients and close the non-circular Almkvist–Zeilberger power series proofs.

## Main declarations

- `Papers.arxiv_0907_4056.trinomialIntegral_ode`,
  `Papers.arxiv_0907_4056.quarticIntegral_ode`: second-order homogeneous linear ODEs satisfied
  by `trinomialIntegral n m` (`0 < n`, `-2 < (n : ℝ) * a`) and `quarticIntegral m` (`-1 < a`).
- `Papers.arxiv_0907_4056.trinomial_ode_to_recurrence`,
  `Papers.arxiv_0907_4056.quartic_ode_to_recurrence`: power-series translation from the
  trinomial and quartic annihilating ODEs on `|a| < r` to the two-step coefficient recurrences.
- `Papers.arxiv_0907_4056.trinomialMaclaurinCoeff_zero_eq_integral`,
  `Papers.arxiv_0907_4056.trinomialMaclaurinCoeff_one_eq_deriv`,
  `Papers.arxiv_0907_4056.quarticMaclaurinCoeff_zero_eq_integral`,
  `Papers.arxiv_0907_4056.quarticMaclaurinCoeff_one_eq_deriv`: initial conditions at `a = 0`
  computed directly from the `(0, ∞)` integral and its derivative at `a = 0`.
- `Papers.arxiv_0907_4056.eq_trinomialMaclaurinCoeff_of_recurrence`,
  `Papers.arxiv_0907_4056.eq_quarticMaclaurinCoeff_of_recurrence`: uniqueness of solutions to
  the two-step recurrences given the initial conditions at `a = 0`.
- `Papers.arxiv_0907_4056.hasSum_trinomial_integral_via_az`,
  `Papers.arxiv_0907_4056.hasSum_quartic_integral_via_az`: non-circular Almkvist–Zeilberger
  power series evaluations of `trinomialIntegral n m a` (`0 < n`, `|(n : ℝ) * a| < 2`) and
  `quarticIntegral m a` (`|a| < 1`).
- `Papers.arxiv_0907_4056.trinomialIntegral_literal_ode_ne_zero`: counterexample showing that
  the literal `D_a^2` coefficient `-n^2 (a^2 - 1)` fails at `n = 3, m = 0, a = 0`.

## Source correspondence

Corresponds to Moa Apagodu, *Series Evaluation of a Quartic Integral*, `arXiv:0907.4056v1`
(`main.tex`), Proofs of Theorem 2 (lines 108–120) and Theorem 3
(lines 166–184): annihilating ODEs (`quarticIntegral_ode`, `trinomialIntegral_ode`, and
`trinomialIntegral_literal_ode_ne_zero`), ODE-to-recurrence translation
(`quartic_ode_to_recurrence`, `trinomial_ode_to_recurrence`), direct integral initial conditions,
recurrence uniqueness (`eq_quarticMaclaurinCoeff_of_recurrence`,
`eq_trinomialMaclaurinCoeff_of_recurrence`), and the complete Almkvist–Zeilberger series proofs
(`hasSum_quartic_integral_via_az`, `hasSum_trinomial_integral_via_az`).
-/

public section

namespace Papers.arxiv_0907_4056

open Filter MeasureTheory Real Set
open scoped Nat Topology

/-! ### Differentiation under the integral sign and annihilating ODEs -/

private noncomputable def trinomialMomentIntegrand (n : ℤ) (r k : ℕ) (x a : ℝ) : ℝ :=
  (x ^ n) ^ r / (x ^ (2 * n) + (n : ℝ) * a * x ^ n + 1) ^ (k + 1)

private lemma hasDerivAt_inv_affine_pow (A B : ℝ) (k : ℕ) {a : ℝ} (hQ : A + B * a ≠ 0) :
    HasDerivAt (fun t ↦ 1 / (A + B * t) ^ k) (-(k : ℝ) * B / (A + B * a) ^ (k + 1)) a := by
  have haff : HasDerivAt (fun t ↦ A + B * t) B a := by
    simpa using ((hasDerivAt_id a).const_mul B).const_add A
  have hinv := (haff.pow k).inv (pow_ne_zero k hQ)
  simp only [← one_div] at hinv
  refine hinv.congr_deriv ?_
  rcases k with _ | k
  · simp
  · rw [Nat.add_sub_cancel]
    simp only [Pi.pow_apply]
    have hQk : (A + B * a) ^ k ≠ 0 := pow_ne_zero k hQ
    have h1 : (A + B * a) ^ (k + 1) = (A + B * a) ^ k * (A + B * a) := pow_succ _ k
    have h2 : (A + B * a) ^ (k + 2) = (A + B * a) ^ k * (A + B * a) ^ 2 := by
      rw [pow_succ, pow_succ]; ring
    rw [h1, h2]; field_simp [hQ, hQk]

private lemma deriv_inv_affine_pow (A B : ℝ) (k : ℕ) {a : ℝ} (hQ : A + B * a ≠ 0) :
    deriv (fun t ↦ 1 / (A + B * t) ^ k) a = -(k : ℝ) * B / (A + B * a) ^ (k + 1) :=
  (hasDerivAt_inv_affine_pow A B k hQ).deriv

private lemma deriv_deriv_inv_affine_pow (A B : ℝ) (k : ℕ) {a : ℝ} (hQ : A + B * a ≠ 0) :
    deriv (deriv (fun t ↦ 1 / (A + B * t) ^ k)) a =
      (k : ℝ) * ((k : ℝ) + 1) * B ^ 2 / (A + B * a) ^ (k + 2) := by
  have hcont : ContinuousAt (fun t ↦ A + B * t) a := by fun_prop
  have hev : deriv (fun t ↦ 1 / (A + B * t) ^ k) =ᶠ[𝓝 a]
      fun t ↦ (-(k : ℝ) * B) * (1 / (A + B * t) ^ (k + 1)) := by
    filter_upwards [hcont.eventually_ne hQ] with t ht
    rw [deriv_inv_affine_pow A B k ht]; ring
  rw [hev.deriv_eq, deriv_const_mul_field, deriv_inv_affine_pow A B (k + 1) hQ]
  push_cast; ring

private lemma trinomial_denom_pos {n : ℤ} {x a : ℝ} (hx : 0 < x) (ha : -2 < (n : ℝ) * a) :
    0 < x ^ (2 * n) + (n : ℝ) * a * x ^ n + 1 := by
  let u : ℝ := x ^ n
  have hu : 0 < u := zpow_pos hx n
  have hu2 : x ^ (2 * n) = u ^ 2 := by
    dsimp [u]; rw [mul_comm 2 n, zpow_mul, zpow_two, ← sq]
  rw [hu2]
  have hsq : 0 ≤ (u - 1) ^ 2 := sq_nonneg (u - 1)
  have hmul : -2 * u < (n : ℝ) * a * u := mul_lt_mul_of_pos_right ha hu
  linarith

private lemma exists_quad_lower_bound {c : ℝ} (hc : -2 < c) :
    ∃ δ > 0, ∀ u : ℝ, 0 ≤ u → δ * (u + 1) ^ 2 ≤ u ^ 2 + c * u + 1 := by
  let δ : ℝ := min 1 ((c + 2) / 4)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by linarith)
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  have hδ_le_c : 4 * δ ≤ c + 2 := by have : δ ≤ (c + 2) / 4 := min_le_right _ _; linarith
  refine ⟨δ, hδ_pos, fun u hu ↦ ?_⟩
  have hid : u ^ 2 + c * u + 1 - δ * (u + 1) ^ 2 =
      (1 - δ) * (u - 1) ^ 2 + (c + 2 - 4 * δ) * u := by ring
  have hnn : 0 ≤ (1 - δ) * (u - 1) ^ 2 + (c + 2 - 4 * δ) * u :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hδ_le_one) (sq_nonneg _))
      (mul_nonneg (by linarith) hu)
  linarith

private lemma integrableOn_and_hasDerivAt_trinomialMoment {n : ℤ} (hn : 0 < n) {r k : ℕ}
    (hrk : r ≤ k) {a₀ : ℝ} (ha₀ : -2 < (n : ℝ) * a₀) :
    IntegrableOn (fun x ↦ trinomialMomentIntegrand n r k x a₀) (Set.Ioi 0) ∧
      HasDerivAt (fun a ↦ ∫ x in Set.Ioi (0 : ℝ), trinomialMomentIntegrand n r k x a)
        (∫ x in Set.Ioi (0 : ℝ),
          -((k + 1 : ℕ) : ℝ) * (n : ℝ) * trinomialMomentIntegrand n (r + 1) (k + 1) x a₀) a₀ := by
  have hn_pos : (0 : ℝ) < n := Int.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  let a₁ : ℝ := a₀ - ((n : ℝ) * a₀ + 2) / (2 * (n : ℝ))
  have ha₁_lt : a₁ < a₀ := by
    have : 0 < ((n : ℝ) * a₀ + 2) / (2 * (n : ℝ)) := div_pos (by linarith) (by positivity)
    dsimp [a₁]; linarith
  have ha₁_gt : -2 < (n : ℝ) * a₁ := by
    have : (n : ℝ) * a₁ = ((n : ℝ) * a₀ - 2) / 2 := by dsimp [a₁]; field_simp; ring
    linarith
  let c₁ : ℝ := (n : ℝ) * a₁
  obtain ⟨δ, hδ_pos, hquad⟩ := exists_quad_lower_bound (c := c₁) ha₁_gt
  have hdom_pointwise : ∀ {m' r' : ℕ}, r' ≤ m' → ∀ {a : ℝ}, a₁ ≤ a → ∀ {x : ℝ}, 0 < x →
      0 ≤ trinomialMomentIntegrand n r' m' x a ∧
        trinomialMomentIntegrand n r' m' x a ≤
          (δ ^ m')⁻¹ * (1 / (x ^ (2 * n) + (n : ℝ) * a₁ * x ^ n + 1)) := by
    intro m' r' hr' a ha_ge x hx_pos
    let u : ℝ := x ^ n
    have hu_pos : 0 < u := zpow_pos hx_pos n
    have hu2 : x ^ (2 * n) = u ^ 2 := by
      dsimp [u]; rw [mul_comm 2 n, zpow_mul, zpow_two, ← sq]
    have hq₁_ge : δ * (u + 1) ^ 2 ≤ u ^ 2 + c₁ * u + 1 := hquad u hu_pos.le
    have hq₁_pos : 0 < u ^ 2 + c₁ * u + 1 := lt_of_lt_of_le (by positivity) hq₁_ge
    have hqa_ge : u ^ 2 + c₁ * u + 1 ≤ u ^ 2 + (n : ℝ) * a * u + 1 := by
      have : c₁ * u ≤ (n : ℝ) * a * u := by
        dsimp [c₁]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_ge hn_pos.le) hu_pos.le
      linarith
    have hqa_pos : 0 < u ^ 2 + (n : ℝ) * a * u + 1 := lt_of_lt_of_le hq₁_pos hqa_ge
    refine ⟨?_, ?_⟩
    · rw [trinomialMomentIntegrand, hu2]
      exact div_nonneg (pow_nonneg hu_pos.le r') (pow_nonneg hqa_pos.le (m' + 1))
    · have hnum_le : u ^ r' ≤ ((u + 1) ^ 2) ^ m' :=
        (pow_le_pow_left₀ hu_pos.le (by nlinarith) r').trans (pow_le_pow_right₀ (by nlinarith) hr')
      have hden_ge : δ ^ m' * ((u + 1) ^ 2) ^ m' * (u ^ 2 + c₁ * u + 1) ≤
          (u ^ 2 + (n : ℝ) * a * u + 1) ^ (m' + 1) := by
        calc
          δ ^ m' * ((u + 1) ^ 2) ^ m' * (u ^ 2 + c₁ * u + 1)
              = (δ * (u + 1) ^ 2) ^ m' * (u ^ 2 + c₁ * u + 1) := by rw [mul_pow]
          _ ≤ (u ^ 2 + c₁ * u + 1) ^ m' * (u ^ 2 + c₁ * u + 1) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hq₁_ge m') hq₁_pos.le
          _ = (u ^ 2 + c₁ * u + 1) ^ (m' + 1) := (pow_succ _ _).symm
          _ ≤ (u ^ 2 + (n : ℝ) * a * u + 1) ^ (m' + 1) :=
              pow_le_pow_left₀ hq₁_pos.le hqa_ge (m' + 1)
      rw [trinomialMomentIntegrand, hu2]
      calc
        u ^ r' / (u ^ 2 + (n : ℝ) * a * u + 1) ^ (m' + 1)
            ≤ ((u + 1) ^ 2) ^ m' / (δ ^ m' * ((u + 1) ^ 2) ^ m' * (u ^ 2 + c₁ * u + 1)) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
        _ = (δ ^ m')⁻¹ * (1 / (u ^ 2 + c₁ * u + 1)) := by
          have : ((u + 1) ^ 2) ^ m' ≠ 0 := by positivity
          have : δ ^ m' ≠ 0 := by positivity
          have : u ^ 2 + c₁ * u + 1 ≠ 0 := hq₁_pos.ne'
          field_simp
  have hbase_int : IntegrableOn
      (fun x ↦ 1 / (x ^ (2 * n) + (n : ℝ) * a₁ * x ^ n + 1)) (Set.Ioi 0) := by
    simpa using (integrableOn_trinomial_int_iff n 0 a₁).mpr ⟨hn, ha₁_gt⟩
  have hF0_int : IntegrableOn (fun x ↦ trinomialMomentIntegrand n r k x a₀) (Set.Ioi 0) := by
    have hmeas : Measurable (fun x ↦ trinomialMomentIntegrand n r k x a₀) := by
      dsimp [trinomialMomentIntegrand]; fun_prop
    refine (hbase_int.const_mul (δ ^ k)⁻¹).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    obtain ⟨hnn, hle⟩ := hdom_pointwise hrk ha₁_lt.le (mem_Ioi.mp hx)
    rwa [Real.norm_of_nonneg hnn]
  refine ⟨hF0_int, ?_⟩
  let F' : ℝ → ℝ → ℝ := fun a x ↦
    -((k + 1 : ℕ) : ℝ) * (n : ℝ) * trinomialMomentIntegrand n (r + 1) (k + 1) x a
  let bound : ℝ → ℝ := fun x ↦
    ((k + 1 : ℕ) : ℝ) * (n : ℝ) * (δ ^ (k + 1))⁻¹ *
      (1 / (x ^ (2 * n) + (n : ℝ) * a₁ * x ^ n + 1))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (F := fun a x ↦ trinomialMomentIntegrand n r k x a)
    (F' := F') (x₀ := a₀) (s := Set.Ioi a₁) (bound := bound)
    (Ioi_mem_nhds ha₁_lt)
    (Filter.Eventually.of_forall fun a ↦
      (show Measurable (fun x ↦ trinomialMomentIntegrand n r k x a) by
        dsimp [trinomialMomentIntegrand]; fun_prop).aestronglyMeasurable)
    hF0_int
    ((show Measurable (F' a₀) by
        dsimp [F', trinomialMomentIntegrand]; fun_prop).aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx a ha
      obtain ⟨hnn, hle⟩ := hdom_pointwise (Nat.add_le_add_right hrk 1) (mem_Ioi.mp ha).le
        (mem_Ioi.mp hx)
      dsimp [F', bound]
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hn_pos,
        abs_of_nonneg hnn, mul_assoc (((k + 1 : ℕ) : ℝ) * (n : ℝ))]
      exact mul_le_mul_of_nonneg_left hle (by positivity))
    (hbase_int.const_mul (((k + 1 : ℕ) : ℝ) * (n : ℝ) * (δ ^ (k + 1))⁻¹))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx a ha
      have ha_gt : -2 < (n : ℝ) * a := by
        have := mul_lt_mul_of_pos_left (mem_Ioi.mp ha) hn_pos; linarith
      have hq_pos := trinomial_denom_pos (mem_Ioi.mp hx) ha_gt
      have hd := (hasDerivAt_inv_affine_pow (x ^ (2 * n) + 1) ((n : ℝ) * x ^ n) (k + 1) (a := a)
        (by linarith)).const_mul ((x ^ n) ^ r)
      have hfn_eq : (fun t ↦ (x ^ n) ^ r * (1 / ((x ^ (2 * n) + 1) + ((n : ℝ) * x ^ n) * t) ^
          (k + 1))) = fun t ↦ trinomialMomentIntegrand n r k x t := by
        ext t; dsimp [trinomialMomentIntegrand]; ring
      rw [hfn_eq] at hd
      refine hd.congr_deriv ?_
      dsimp [F', trinomialMomentIntegrand]
      rw [pow_succ (x ^ n) r, show (x ^ (2 * n) + 1) + (n : ℝ) * x ^ n * a =
        x ^ (2 * n) + (n : ℝ) * a * x ^ n + 1 by ring]
      ring)).2

private lemma trinomialIntegral_eq_moment0 (n : ℤ) (m : ℕ) :
    trinomialIntegral n m = fun t ↦ ∫ x in Set.Ioi (0 : ℝ), trinomialMomentIntegrand n 0 m x t := by
  ext t; rw [trinomialIntegral_def]
  exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by simp [trinomialMomentIntegrand]

private lemma deriv_trinomialIntegral_eq {n : ℤ} (hn : 0 < n) (m : ℕ) {a : ℝ}
    (ha : -2 < (n : ℝ) * a) :
    IntegrableOn (fun x ↦ deriv (trinomialIntegrand n m x) a) (Set.Ioi 0) ∧
      deriv (trinomialIntegral n m) a =
        ∫ x in Set.Ioi (0 : ℝ), deriv (trinomialIntegrand n m x) a := by
  obtain ⟨_, hderiv⟩ := integrableOn_and_hasDerivAt_trinomialMoment hn (Nat.zero_le m) ha
  obtain ⟨hint1, _⟩ :=
    integrableOn_and_hasDerivAt_trinomialMoment hn (Nat.succ_le_succ (Nat.zero_le m)) ha
  have hcongr_pt : ∀ x ∈ Set.Ioi (0 : ℝ),
      -((m + 1 : ℕ) : ℝ) * (n : ℝ) * trinomialMomentIntegrand n 1 (m + 1) x a =
        deriv (trinomialIntegrand n m x) a := by
    intro x hx
    have hq_pos := trinomial_denom_pos (mem_Ioi.mp hx) ha
    have hfn_x : trinomialIntegrand n m x =
        fun t ↦ 1 / ((x ^ (2 * n) + 1) + ((n : ℝ) * x ^ n) * t) ^ (m + 1) := by
      ext t; rw [trinomialIntegrand_def]; congr 2; ring
    rw [hfn_x, deriv_inv_affine_pow _ _ _ (by linarith)]
    dsimp [trinomialMomentIntegrand]
    rw [pow_one, show (x ^ (2 * n) + 1) + (n : ℝ) * x ^ n * a =
      x ^ (2 * n) + (n : ℝ) * a * x ^ n + 1 by ring]
    ring
  refine ⟨IntegrableOn.congr_fun (hint1.const_mul (-((m + 1 : ℕ) : ℝ) * (n : ℝ)))
    hcongr_pt measurableSet_Ioi, ?_⟩
  rw [trinomialIntegral_eq_moment0, hderiv.deriv]
  exact setIntegral_congr_fun measurableSet_Ioi hcongr_pt

private lemma deriv_deriv_trinomialIntegral_eq {n : ℤ} (hn : 0 < n) (m : ℕ) {a : ℝ}
    (ha : -2 < (n : ℝ) * a) :
    IntegrableOn (fun x ↦ deriv (deriv (trinomialIntegrand n m x)) a) (Set.Ioi 0) ∧
      deriv (deriv (trinomialIntegral n m)) a =
        ∫ x in Set.Ioi (0 : ℝ), deriv (deriv (trinomialIntegrand n m x)) a := by
  have hn_pos : (0 : ℝ) < n := Int.cast_pos.mpr hn
  obtain ⟨_, hderiv2⟩ :=
    integrableOn_and_hasDerivAt_trinomialMoment hn (Nat.succ_le_succ (Nat.zero_le m)) ha
  obtain ⟨hint2, _⟩ := integrableOn_and_hasDerivAt_trinomialMoment hn
    (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m))) ha
  have ha_open : -2 / (n : ℝ) < a := (div_lt_iff₀ hn_pos).mpr (by linarith)
  have hev_d1 : deriv (trinomialIntegral n m) =ᶠ[𝓝 a]
      fun t ↦ (-((m + 1 : ℕ) : ℝ) * (n : ℝ)) *
        ∫ x in Set.Ioi (0 : ℝ), trinomialMomentIntegrand n 1 (m + 1) x t := by
    filter_upwards [Ioi_mem_nhds ha_open] with t ht
    have ht' : -2 < (n : ℝ) * t := by have := (div_lt_iff₀ hn_pos).mp (mem_Ioi.mp ht); linarith
    obtain ⟨_, hdt⟩ := integrableOn_and_hasDerivAt_trinomialMoment hn (Nat.zero_le m) ht'
    rw [trinomialIntegral_eq_moment0, hdt.deriv, ← integral_const_mul]
  have hcongr_pt : ∀ x ∈ Set.Ioi (0 : ℝ),
      (-((m + 1 : ℕ) : ℝ) * (n : ℝ)) *
          (-((m + 2 : ℕ) : ℝ) * (n : ℝ) * trinomialMomentIntegrand n 2 (m + 2) x a) =
        deriv (deriv (trinomialIntegrand n m x)) a := by
    intro x hx
    have hq_pos := trinomial_denom_pos (mem_Ioi.mp hx) ha
    have hfn_x : trinomialIntegrand n m x =
        fun t ↦ 1 / ((x ^ (2 * n) + 1) + ((n : ℝ) * x ^ n) * t) ^ (m + 1) := by
      ext t; rw [trinomialIntegrand_def]; congr 2; ring
    rw [hfn_x, deriv_deriv_inv_affine_pow _ _ _ (by linarith)]
    dsimp [trinomialMomentIntegrand]
    rw [show (x ^ (2 * n) + 1) + (n : ℝ) * x ^ n * a =
      x ^ (2 * n) + (n : ℝ) * a * x ^ n + 1 by ring]
    push_cast; ring
  have hint_raw : IntegrableOn (fun x ↦ (-((m + 1 : ℕ) : ℝ) * (n : ℝ)) *
      (-((m + 2 : ℕ) : ℝ) * (n : ℝ) * trinomialMomentIntegrand n 2 (m + 2) x a)) (Set.Ioi 0) :=
    (hint2.const_mul (-((m + 2 : ℕ) : ℝ) * (n : ℝ))).const_mul (-((m + 1 : ℕ) : ℝ) * (n : ℝ))
  refine ⟨hint_raw.congr_fun hcongr_pt measurableSet_Ioi, ?_⟩
  rw [hev_d1.deriv_eq, deriv_const_mul_field, hderiv2.deriv, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi hcongr_pt

private lemma integral_deriv_trinomialAZCert_mul_eq_zero {n : ℤ} (hn : 0 < n) (m : ℕ) {a : ℝ}
    (ha : -2 < (n : ℝ) * a)
    (hint : IntegrableOn
      (deriv (fun y ↦ trinomialAZCert n m y a * trinomialIntegrand n m y a)) (Set.Ioi 0)) :
    ∫ x in Set.Ioi (0 : ℝ),
      deriv (fun y ↦ trinomialAZCert n m y a * trinomialIntegrand n m y a) x = 0 := by
  let g : ℝ → ℝ := fun y ↦ trinomialAZCert n m y a * trinomialIntegrand n m y a
  obtain ⟨k, hk_eq⟩ := Int.eq_ofNat_of_zero_le hn.le
  have hk_pos : 0 < k := by omega
  let c₀ : ℝ := 2 * (n : ℝ) + 2 * (n : ℝ) * (m : ℝ) - 1
  let c₁ : ℝ := ((n : ℝ) * (m : ℝ) + (n : ℝ) - 1) * (n : ℝ) * a
  let c : ℝ := (n : ℝ) * a
  have hg_eq : g = fun y ↦
      (-y * (c₀ + c₁ * y ^ k - y ^ (2 * k))) / (y ^ (2 * k) + c * y ^ k + 1) ^ (m + 2) := by
    ext y; dsimp [g, c₀, c₁, c]
    rw [trinomialAZCert_def, trinomialIntegrand_def, div_mul_div_comm, mul_one, ← pow_succ',
      hk_eq, show (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) by push_cast; rfl,
      zpow_natCast, zpow_natCast]
  have hg0 : g 0 = 0 := by rw [hg_eq]; simp
  have hcont0 : ContinuousWithinAt g (Set.Ici 0) 0 := by
    rw [hg_eq]
    have hden0 : ((0 : ℝ) ^ (2 * k) + c * (0 : ℝ) ^ k + 1) ^ (m + 2) ≠ 0 := by
      rw [zero_pow (by omega), zero_pow hk_pos.ne']; norm_num
    exact ContinuousAt.continuousWithinAt (ContinuousAt.div (by fun_prop) (by fun_prop) hden0)
  have hdiff_Ioi : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt g (deriv g x) x := by
    intro x hx; rw [hg_eq]
    have hq_pos : 0 < x ^ (2 * k) + c * x ^ k + 1 := by
      have := trinomial_denom_pos (mem_Ioi.mp hx) ha
      dsimp [c]; rw [hk_eq] at this ⊢
      rwa [show (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) by push_cast; rfl,
        zpow_natCast, zpow_natCast] at this
    have hdiff : DifferentiableAt ℝ
        (fun y : ℝ ↦ (-y * (c₀ + c₁ * y ^ k - y ^ (2 * k))) /
          (y ^ (2 * k) + c * y ^ k + 1) ^ (m + 2)) x :=
      DifferentiableAt.div (by fun_prop) (by fun_prop) (pow_ne_zero (m + 2) hq_pos.ne')
    exact hdiff.hasDerivAt
  have htendsto : Tendsto g atTop (𝓝 0) := by
    obtain ⟨δ, hδ_pos, hquad_full⟩ := exists_quad_lower_bound (c := c) ha
    have hquad : ∀ u : ℝ, 0 ≤ u → δ * u ^ 2 ≤ u ^ 2 + c * u + 1 := fun u hu ↦
      (mul_le_mul_of_nonneg_left (by nlinarith) hδ_pos.le).trans (hquad_full u hu)
    let C : ℝ := (|c₀| + |c₁| + 1) / δ ^ (m + 2)
    refine squeeze_zero_norm' (a := fun y : ℝ ↦ C * y⁻¹) ?_
      (by simpa using tendsto_inv_atTop_zero.const_mul C)
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy
    have hy_pos : 0 < y := zero_lt_one.trans_le hy
    have hyk_ge_one : 1 ≤ y ^ k := one_le_pow₀ hy
    have hy2k_ge : y ^ k ≤ y ^ (2 * k) := pow_le_pow_right₀ hy (by omega)
    have hy2_le_2k : y ^ 2 ≤ y ^ (2 * k) := pow_le_pow_right₀ hy (by omega)
    have hnum_le : ‖-y * (c₀ + c₁ * y ^ k - y ^ (2 * k))‖ ≤
        (|c₀| + |c₁| + 1) * (y * y ^ (2 * k)) := by
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hy_pos]
      have htri : |c₀ + c₁ * y ^ k - y ^ (2 * k)| ≤ |c₀| + |c₁| * y ^ k + y ^ (2 * k) := by
        have ha1 := abs_sub (c₀ + c₁ * y ^ k) (y ^ (2 * k))
        have ha2 := abs_add_le c₀ (c₁ * y ^ k)
        rw [abs_mul, abs_of_nonneg (pow_nonneg hy_pos.le k)] at ha2
        rw [abs_of_nonneg (pow_nonneg hy_pos.le (2 * k))] at ha1
        linarith
      have hlin : |c₀| + |c₁| * y ^ k + y ^ (2 * k) ≤ (|c₀| + |c₁| + 1) * y ^ (2 * k) := by
        have := le_mul_of_one_le_right (abs_nonneg c₀) (hyk_ge_one.trans hy2k_ge)
        have := mul_le_mul_of_nonneg_left hy2k_ge (abs_nonneg c₁)
        linarith
      calc
        y * |c₀ + c₁ * y ^ k - y ^ (2 * k)| ≤ y * ((|c₀| + |c₁| + 1) * y ^ (2 * k)) :=
          mul_le_mul_of_nonneg_left (htri.trans hlin) hy_pos.le
        _ = (|c₀| + |c₁| + 1) * (y * y ^ (2 * k)) := by ring
    have hbase_ge : δ * y ^ (2 * k) ≤ y ^ (2 * k) + c * y ^ k + 1 := by
      have h := hquad (y ^ k) (pow_nonneg hy_pos.le k)
      rwa [← pow_mul, mul_comm k 2] at h
    have hden_ge : δ ^ (m + 2) * (y ^ 2 * y ^ (2 * k)) ≤
        (y ^ (2 * k) + c * y ^ k + 1) ^ (m + 2) := by
      have hy2_le_pow : y ^ 2 ≤ (y ^ (2 * k)) ^ (m + 1) :=
        hy2_le_2k.trans (le_self_pow₀ (hyk_ge_one.trans hy2k_ge) (Nat.succ_ne_zero m))
      calc
        δ ^ (m + 2) * (y ^ 2 * y ^ (2 * k))
            ≤ δ ^ (m + 2) * ((y ^ (2 * k)) ^ (m + 1) * y ^ (2 * k)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hy2_le_pow (by positivity)) (by positivity)
        _ = (δ * y ^ (2 * k)) ^ (m + 2) := by rw [mul_pow, pow_succ (y ^ (2 * k)) (m + 1)]
        _ ≤ (y ^ (2 * k) + c * y ^ k + 1) ^ (m + 2) :=
          pow_le_pow_left₀ (by positivity) hbase_ge (m + 2)
    have hden_pos : 0 < (y ^ (2 * k) + c * y ^ k + 1) ^ (m + 2) :=
      lt_of_lt_of_le (by positivity) hden_ge
    rw [hg_eq, norm_div, Real.norm_of_nonneg hden_pos.le]
    calc
      ‖-y * (c₀ + c₁ * y ^ k - y ^ (2 * k))‖ / (y ^ (2 * k) + c * y ^ k + 1) ^ (m + 2)
          ≤ ((|c₀| + |c₁| + 1) * (y * y ^ (2 * k))) / (δ ^ (m + 2) * (y ^ 2 * y ^ (2 * k))) :=
        div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ = C * y⁻¹ := by
        dsimp [C]
        have : y ≠ 0 := hy_pos.ne'
        have : y ^ (2 * k) ≠ 0 := by positivity
        have : δ ^ (m + 2) ≠ 0 := by positivity
        field_simp
  change ∫ x in Set.Ioi (0 : ℝ), deriv g x = 0
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hdiff_Ioi hint htendsto, hg0, sub_zero]

/-- Homogeneous second-order linear differential equation satisfied by `trinomialIntegral n m` for
`0 < n` and `-2 < (n : ℝ) * a`. -/
theorem trinomialIntegral_ode {n : ℤ} (hn : 0 < n) (m : ℕ) {a : ℝ} (ha : -2 < (n : ℝ) * a) :
    (-2 * (n : ℝ) - 2 * (n : ℝ) * (m : ℝ) + 1) * trinomialIntegral n m a -
      (2 * (m : ℝ) + 3) * (n : ℝ) ^ 2 * a * deriv (trinomialIntegral n m) a -
      ((n : ℝ) ^ 2 * a ^ 2 - 4) * deriv (deriv (trinomialIntegral n m)) a = 0 := by
  have hint0 : IntegrableOn (fun x ↦ trinomialIntegrand n m x a) (Set.Ioi 0) := by
    simpa [trinomialIntegrand_def] using (integrableOn_trinomial_int_iff n m a).mpr ⟨hn, ha⟩
  obtain ⟨hint1, hd1⟩ := deriv_trinomialIntegral_eq hn m ha
  obtain ⟨hint2, hd2⟩ := deriv_deriv_trinomialIntegral_eq hn m ha
  have hI0 : trinomialIntegral n m a = ∫ x in Set.Ioi (0 : ℝ), trinomialIntegrand n m x a := by
    simp [trinomialIntegral_def, trinomialIntegrand_def]
  let lhsIntegrand : ℝ → ℝ := fun x ↦
    (-2 * (n : ℝ) - 2 * (n : ℝ) * (m : ℝ) + 1) * trinomialIntegrand n m x a -
      (2 * (m : ℝ) + 3) * (n : ℝ) ^ 2 * a * deriv (trinomialIntegrand n m x) a -
      ((n : ℝ) ^ 2 * a ^ 2 - 4) * deriv (deriv (trinomialIntegrand n m x)) a
  have hlhs_int_eq :
      (-2 * (n : ℝ) - 2 * (n : ℝ) * (m : ℝ) + 1) * trinomialIntegral n m a -
        (2 * (m : ℝ) + 3) * (n : ℝ) ^ 2 * a * deriv (trinomialIntegral n m) a -
        ((n : ℝ) ^ 2 * a ^ 2 - 4) * deriv (deriv (trinomialIntegral n m)) a =
      ∫ x in Set.Ioi (0 : ℝ), lhsIntegrand x := by
    have hsub1 := integral_sub
      ((hint0.const_mul (-2 * (n : ℝ) - 2 * (n : ℝ) * (m : ℝ) + 1)).sub
        (hint1.const_mul ((2 * (m : ℝ) + 3) * (n : ℝ) ^ 2 * a)))
      (hint2.const_mul ((n : ℝ) ^ 2 * a ^ 2 - 4))
    have hsub2 := integral_sub
      (hint0.const_mul (-2 * (n : ℝ) - 2 * (n : ℝ) * (m : ℝ) + 1))
      (hint1.const_mul ((2 * (m : ℝ) + 3) * (n : ℝ) ^ 2 * a))
    simp only [Pi.sub_apply, integral_const_mul] at hsub1 hsub2
    dsimp [lhsIntegrand]; rw [hI0, hd1, hd2]; linarith
  rw [hlhs_int_eq]
  have hcongr_tele : ∀ x ∈ Set.Ioi (0 : ℝ), lhsIntegrand x =
      deriv (fun y ↦ trinomialAZCert n m y a * trinomialIntegrand n m y a) x := fun x hx ↦
    trinomial_creative_telescoping hn m (mem_Ioi.mp hx)
      (trinomial_denom_pos (mem_Ioi.mp hx) ha).ne'
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr_tele]
  have hint_lhs : IntegrableOn lhsIntegrand (Set.Ioi 0) :=
    ((hint0.const_mul _).sub (hint1.const_mul _)).sub (hint2.const_mul _)
  exact integral_deriv_trinomialAZCert_mul_eq_zero hn m ha
    (hint_lhs.congr_fun hcongr_tele measurableSet_Ioi)

/-- Homogeneous second-order linear differential equation satisfied by `quarticIntegral m` for
`-1 < a`. -/
theorem quarticIntegral_ode (m : ℕ) {a : ℝ} (ha : -1 < a) :
    (-4 * (m : ℝ) - 3) * quarticIntegral m a -
      4 * a * (2 * (m : ℝ) + 3) * deriv (quarticIntegral m) a -
      4 * (a ^ 2 - 1) * deriv (deriv (quarticIntegral m)) a = 0 := by
  have ha2 : -2 < ((2 : ℤ) : ℝ) * a := by push_cast; linarith
  have h := trinomialIntegral_ode (by decide : (0 : ℤ) < 2) m ha2
  have hfn : trinomialIntegral 2 m = quarticIntegral m := funext (trinomialIntegral_two m)
  rw [hfn] at h; push_cast at h; linarith

/-! ### Power-series differentiation and ODE-to-recurrence translation -/

private lemma hasSum_mul_zero_pow (g : ℕ → ℝ) :
    HasSum (fun l : ℕ ↦ g l * (0 : ℝ) ^ l) (g 0) := by
  refine (hasSum_ite_eq 0 (g 0)).congr_fun fun l ↦ ?_
  rcases eq_or_ne l 0 with rfl | hl
  · simp
  · simp [hl, zero_pow hl]

private lemma hasSum_deriv_of_hasSum_pow {c : ℕ → ℝ} {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf : ∀ a : ℝ, |a| < r → HasSum (fun l : ℕ ↦ c l * a ^ l) (f a)) :
    ∀ a : ℝ, |a| < r / 2 →
      HasSum (fun l : ℕ ↦ ((l : ℝ) + 1) * c (l + 1) * a ^ l) (deriv f a) := by
  let s : ℝ := r / 2
  let ρ : ℝ := 3 * r / 4
  have hs_pos : 0 < s := by positivity
  have hρ_pos : 0 < ρ := by positivity
  have hρ_lt : |ρ| < r := by rw [abs_of_pos hρ_pos]; dsimp [ρ]; linarith
  have hbdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ l : ℕ, |c l * ρ ^ l| ≤ B := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hf ρ hρ_lt).summable.tendsto_atTop_zero 1 zero_lt_one
    refine ⟨max 1 ((Finset.range N).sum fun l ↦ |c l * ρ ^ l|),
      le_trans zero_le_one (le_max_left _ _), fun l ↦ ?_⟩
    by_cases hl : N ≤ l
    · have hlt := hN l hl; rw [Real.dist_eq, sub_zero] at hlt; exact hlt.le.trans (le_max_left _ _)
    · exact (Finset.single_le_sum (f := fun i ↦ |c i * ρ ^ i|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.mpr (lt_of_not_ge hl))).trans (le_max_right _ _)
  obtain ⟨B, hB_nn, hB⟩ := hbdd
  let g : ℕ → ℝ → ℝ := fun l x ↦ c l * x ^ l
  let g' : ℕ → ℝ → ℝ := fun l x ↦ c l * ((l : ℝ) * x ^ (l - 1))
  let q : ℝ := s / ρ
  have hq_norm_lt : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ q)]
    dsimp [q]; rw [div_lt_one hρ_pos]; dsimp [s, ρ]; linarith
  let u : ℕ → ℝ := fun l ↦ (B / ρ) * ((l : ℝ) * q ^ (l - 1))
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one hq_norm_lt).summable
    have h2 := summable_geometric_of_norm_lt_one hq_norm_lt
    refine ((h1.add h2).mul_left (B / ρ)).congr fun l ↦ ?_
    dsimp [u]; push_cast; ring
  have hbound : ∀ l : ℕ, ∀ x ∈ Set.Ioo (-s) s, ‖g' l x‖ ≤ u l := by
    intro l x hx
    have hx_le : |x| ≤ s := (abs_lt.mpr hx).le
    rcases l with _ | k
    · simp [g', u]
    · dsimp [g', u, q]
      have hkn : |((k + 1 : ℕ) : ℝ)| = ((k + 1 : ℕ) : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
      rw [abs_mul, abs_mul, hkn, abs_pow]
      have hρk_ne : ρ ^ k ≠ 0 := by positivity
      have hck : |c (k + 1)| * ρ ^ k ≤ B / ρ := by
        rw [le_div_iff₀ hρ_pos]
        have := hB (k + 1)
        rw [abs_mul, abs_of_pos (pow_pos hρ_pos (k + 1)), pow_succ] at this
        linarith
      calc
        |c (k + 1)| * (((k + 1 : ℕ) : ℝ) * |x| ^ k)
            ≤ |c (k + 1)| * (((k + 1 : ℕ) : ℝ) * s ^ k) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg x) hx_le k) (Nat.cast_nonneg _)) (abs_nonneg _)
        _ = (|c (k + 1)| * ρ ^ k) * (((k + 1 : ℕ) : ℝ) * (s / ρ) ^ k) := by
          rw [div_pow s ρ, mul_left_comm (|c (k + 1)| * ρ ^ k) ((k + 1 : ℕ) : ℝ),
            mul_assoc |c (k + 1)| (ρ ^ k), mul_div_cancel₀ _ hρk_ne, mul_left_comm]
        _ ≤ (B / ρ) * (((k + 1 : ℕ) : ℝ) * (s / ρ) ^ k) :=
          mul_le_mul_of_nonneg_right hck (by positivity)
  intro a ha
  have ha_Ioo : a ∈ Set.Ioo (-s) s := abs_lt.mp ha
  have h0_Ioo : (0 : ℝ) ∈ Set.Ioo (-s) s := ⟨by linarith, hs_pos⟩
  have hsum0 : Summable (fun l : ℕ ↦ g l 0) := (hf 0 (by simpa using hr)).summable
  have hd : HasDerivAt (fun x ↦ ∑' l : ℕ, g l x) (∑' l : ℕ, g' l a) a :=
    hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
      (fun l x _ ↦ (hasDerivAt_pow l x).const_mul (c l)) hbound h0_Ioo hsum0 ha_Ioo
  have hev : f =ᶠ[𝓝 a] fun x ↦ ∑' l : ℕ, g l x := by
    filter_upwards [isOpen_Ioo.mem_nhds ha_Ioo] with x hx
    exact (hf x ((abs_lt.mpr hx).trans (by dsimp [s]; linarith))).tsum_eq.symm
  have hderiv_eq : deriv f a = ∑' l : ℕ, g' l a := (hd.congr_of_eventuallyEq hev).deriv
  have hsum_g' : Summable (fun l : ℕ ↦ g' l a) :=
    hu.of_norm_bounded fun l ↦ hbound l a ha_Ioo
  have hshift : HasSum (fun l : ℕ ↦ g' (l + 1) a) (deriv f a) := by
    rw [hderiv_eq]; simpa [g'] using (hasSum_nat_add_iff' 1).mpr hsum_g'.hasSum
  refine hshift.congr_fun fun l ↦ ?_
  dsimp [g']; push_cast; ring

private lemma eq_zero_of_hasSum_pow_eq_zero {d : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hd : ∀ a : ℝ, |a| < r → HasSum (fun l : ℕ ↦ d l * a ^ l) 0) (l : ℕ) :
    d l = 0 := by
  induction l generalizing d r with
  | zero => exact (hasSum_mul_zero_pow d).unique (hd 0 (by simpa using hr))
  | succ l ih =>
    have hderiv := hasSum_deriv_of_hasSum_pow hr hd
    have hnext : ((l : ℝ) + 1) * d (l + 1) = 0 :=
      ih (d := fun k ↦ ((k : ℝ) + 1) * d (k + 1)) (r := r / 2) (by positivity)
        (fun a ha ↦ by simpa using hderiv a ha)
    exact (mul_eq_zero.mp hnext).resolve_left (by positivity)

/-- Translating the second-order trinomial annihilating ODE satisfied by a convergent Maclaurin
series `f a = ∑' l, c l * a ^ l` on `|a| < r` into the two-step homogeneous recurrence relation
for its coefficients `c`. -/
theorem trinomial_ode_to_recurrence (n : ℤ) (m : ℕ) {c : ℕ → ℝ} {f : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hf : ∀ a : ℝ, |a| < r → HasSum (fun l : ℕ ↦ c l * a ^ l) (f a))
    (hode : ∀ a : ℝ, |a| < r →
      (-2 * (n : ℝ) - 2 * (n : ℝ) * (m : ℝ) + 1) * f a -
        (2 * (m : ℝ) + 3) * (n : ℝ) ^ 2 * a * deriv f a -
        ((n : ℝ) ^ 2 * a ^ 2 - 4) * deriv (deriv f) a = 0) (l : ℕ) :
    (-(n : ℝ) ^ 2 * (l : ℝ) ^ 2 - 2 * (n : ℝ) ^ 2 * ((m : ℝ) + 1) * (l : ℝ) -
        (2 * (n : ℝ) * (m : ℝ) + 2 * (n : ℝ) - 1)) * c l +
      4 * ((l : ℝ) + 2) * ((l : ℝ) + 1) * c (l + 2) = 0 := by
  have hf1 := hasSum_deriv_of_hasSum_pow hr hf
  have hf2 := hasSum_deriv_of_hasSum_pow (r := r / 2) (by positivity) hf1
  refine eq_zero_of_hasSum_pow_eq_zero
    (d := fun k ↦ (-(n : ℝ) ^ 2 * (k : ℝ) ^ 2 - 2 * (n : ℝ) ^ 2 * ((m : ℝ) + 1) * (k : ℝ) -
        (2 * (n : ℝ) * (m : ℝ) + 2 * (n : ℝ) - 1)) * c k +
      4 * ((k : ℝ) + 2) * ((k : ℝ) + 1) * c (k + 2))
    (r := r / 4) (by positivity) (fun a ha ↦ ?_) l
  have ha2 : |a| < r / 2 := ha.trans (by linarith)
  have ha1 : |a| < r := ha2.trans (by linarith)
  have hs0 : HasSum (fun k : ℕ ↦ c k * a ^ k) (f a) := hf a ha1
  have hs1 : HasSum (fun k : ℕ ↦ (k : ℝ) * c k * a ^ k) (a * deriv f a) := by
    have hmul : HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * c (k + 1) * a ^ (k + 1))
        (a * deriv f a) :=
      ((hf1 a ha2).mul_left a).congr_fun fun k ↦ by rw [pow_succ']; push_cast; ring
    simpa using (hasSum_nat_add_iff' 1 (f := fun k : ℕ ↦ (k : ℝ) * c k * a ^ k)).mp
      (by simpa using hmul)
  have hs2 : HasSum (fun k : ℕ ↦ ((k : ℝ) + 2) * ((k : ℝ) + 1) * c (k + 2) * a ^ k)
      (deriv (deriv f) a) :=
    (hf2 a (by linarith)).congr_fun fun k ↦ by push_cast; ring
  have hs2a : HasSum (fun k : ℕ ↦ (k : ℝ) * ((k : ℝ) - 1) * c k * a ^ k)
      (a ^ 2 * deriv (deriv f) a) := by
    have hmul : HasSum (fun k : ℕ ↦
        ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) * c (k + 2) * a ^ (k + 2))
        (a ^ 2 * deriv (deriv f) a) :=
      (hs2.mul_left (a ^ 2)).congr_fun fun k ↦ by rw [pow_add]; push_cast; ring
    simpa [Finset.sum_range_succ] using
      (hasSum_nat_add_iff' 2 (f := fun k : ℕ ↦ (k : ℝ) * ((k : ℝ) - 1) * c k * a ^ k)).mp
        (by simpa [Finset.sum_range_succ] using hmul)
  have hcomb := (((hs0.mul_left (-2 * (n : ℝ) - 2 * (n : ℝ) * (m : ℝ) + 1)).sub
      (hs1.mul_left ((2 * (m : ℝ) + 3) * (n : ℝ) ^ 2))).sub
      (hs2a.mul_left ((n : ℝ) ^ 2))).add (hs2.mul_left 4)
  have hrhs : (-2 * (n : ℝ) - 2 * (n : ℝ) * (m : ℝ) + 1) * f a -
      (2 * (m : ℝ) + 3) * (n : ℝ) ^ 2 * (a * deriv f a) -
      (n : ℝ) ^ 2 * (a ^ 2 * deriv (deriv f) a) + 4 * deriv (deriv f) a = 0 := by
    have := hode a ha1; linarith
  rw [hrhs] at hcomb
  exact hcomb.congr_fun fun k ↦ by ring

/-- Translating the second-order quartic annihilating ODE satisfied by a convergent Maclaurin
series `f a = ∑' l, c l * a ^ l` on `|a| < r` into the two-step homogeneous recurrence relation
for its coefficients `c`. -/
theorem quartic_ode_to_recurrence (m : ℕ) {c : ℕ → ℝ} {f : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hf : ∀ a : ℝ, |a| < r → HasSum (fun l : ℕ ↦ c l * a ^ l) (f a))
    (hode : ∀ a : ℝ, |a| < r →
      (-4 * (m : ℝ) - 3) * f a -
        4 * a * (2 * (m : ℝ) + 3) * deriv f a -
        4 * (a ^ 2 - 1) * deriv (deriv f) a = 0) (l : ℕ) :
    (-4 * (l : ℝ) ^ 2 + (-8 * (m : ℝ) - 8) * (l : ℝ) - 4 * (m : ℝ) - 3) * c l +
      (4 * (l : ℝ) ^ 2 + 12 * (l : ℝ) + 8) * c (l + 2) = 0 := by
  have h := trinomial_ode_to_recurrence 2 m hr hf
    (fun a ha ↦ by have := hode a ha; push_cast; linarith) l
  push_cast at h; linarith

/-! ### Initial conditions at `a = 0`, recurrence uniqueness, and AZ series closure -/

private lemma integral_zpow_div_one_add_zpow_pow {n : ℤ} (hn : 0 < n) (m l : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), (x ^ n) ^ l / (x ^ (2 * n) + 1) ^ (m + l + 1) =
      1 / (2 * (n : ℝ)) *
        (Real.Gamma ((l : ℝ) / 2 + 1 / (2 * (n : ℝ))) *
          Real.Gamma ((l : ℝ) / 2 + (m : ℝ) + 1 - 1 / (2 * (n : ℝ))) /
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
    exact hsub
  rw [hint_eq, ProbabilityTheory.beta]
  have hs2 : s / 2 = (l : ℝ) / 2 + 1 / (2 * (n : ℝ)) := by
    dsimp [s]
    field_simp
  have hrs2 : (r - s) / 2 = (l : ℝ) / 2 + (m : ℝ) + 1 - 1 / (2 * (n : ℝ)) := by
    dsimp [s, r]
    field_simp
    ring
  have hsum_sr : s / 2 + (r - s) / 2 = ((m + l : ℕ) : ℝ) + 1 := by
    dsimp [r]
    push_cast
    ring
  rw [hsum_sr, Real.Gamma_nat_eq_factorial, hs2, hrs2]

/-- At `a = 0`, the zeroth Maclaurin coefficient `trinomialMaclaurinCoeff n m 0` for `0 < n`
equals `trinomialIntegral n m 0`, computed directly from the `(0, ∞)` integral. -/
theorem trinomialMaclaurinCoeff_zero_eq_integral {n : ℤ} (hn : 0 < n) (m : ℕ) :
    trinomialMaclaurinCoeff n m 0 = trinomialIntegral n m 0 := by
  rw [trinomialMaclaurinCoeff_eq_of_pos hn m 0, trinomialIntegral_def]
  have hint : ∫ x in Set.Ioi (0 : ℝ),
        1 / (x ^ (2 * n) + (n : ℝ) * 0 * x ^ n + 1) ^ (m + 1) =
      ∫ x in Set.Ioi (0 : ℝ), (x ^ n) ^ 0 / (x ^ (2 * n) + 1) ^ (m + 0 + 1) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    simp
  rw [hint, integral_zpow_div_one_add_zpow_pow hn m 0]
  simp

/-- At `a = 0`, the first Maclaurin coefficient `trinomialMaclaurinCoeff n m 1` for `0 < n`
equals `deriv (trinomialIntegral n m) 0`, computed directly by differentiating under the `(0, ∞)`
integral sign at `a = 0`. -/
theorem trinomialMaclaurinCoeff_one_eq_deriv {n : ℤ} (hn : 0 < n) (m : ℕ) :
    trinomialMaclaurinCoeff n m 1 = deriv (trinomialIntegral n m) 0 := by
  have hn_pos : (0 : ℝ) < n := Int.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  obtain ⟨_, hd⟩ := deriv_trinomialIntegral_eq hn m (a := 0) (by norm_num)
  have hcongr : ∫ x in Set.Ioi (0 : ℝ), deriv (trinomialIntegrand n m x) 0 =
      (-((m + 1 : ℕ) : ℝ) * (n : ℝ)) *
        ∫ x in Set.Ioi (0 : ℝ), (x ^ n) ^ 1 / (x ^ (2 * n) + 1) ^ (m + 1 + 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hq_pos := trinomial_denom_pos (n := n) (mem_Ioi.mp hx) (a := 0) (by norm_num)
    have hfn_x : trinomialIntegrand n m x =
        fun t ↦ 1 / ((x ^ (2 * n) + 1) + ((n : ℝ) * x ^ n) * t) ^ (m + 1) := by
      ext t
      rw [trinomialIntegrand_def]
      congr 2
      ring
    rw [hfn_x, deriv_inv_affine_pow _ _ _ (by linarith)]
    rw [pow_one, show x ^ (2 * n) + 1 + (n : ℝ) * x ^ n * 0 = x ^ (2 * n) + 1 by ring]
    ring
  rw [hd, hcongr, integral_zpow_div_one_add_zpow_pow hn m 1,
    trinomialMaclaurinCoeff_eq_of_pos hn m 1]
  have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hfac : ((m + 1)! : ℝ) = ((m + 1 : ℕ) : ℝ) * (m ! : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [hfac]
  simp only [pow_one, Nat.cast_one, Nat.factorial_one, one_mul]
  field_simp

/-- At `a = 0`, the zeroth Maclaurin coefficient `quarticMaclaurinCoeff m 0` equals
`quarticIntegral m 0`. -/
theorem quarticMaclaurinCoeff_zero_eq_integral (m : ℕ) :
    quarticMaclaurinCoeff m 0 = quarticIntegral m 0 := by
  rw [← trinomialMaclaurinCoeff_two, ← trinomialIntegral_two]
  exact trinomialMaclaurinCoeff_zero_eq_integral (by decide : (0 : ℤ) < 2) m

/-- At `a = 0`, the first Maclaurin coefficient `quarticMaclaurinCoeff m 1` equals
`deriv (quarticIntegral m) 0`. -/
theorem quarticMaclaurinCoeff_one_eq_deriv (m : ℕ) :
    quarticMaclaurinCoeff m 1 = deriv (quarticIntegral m) 0 := by
  have hfn : trinomialIntegral 2 m = quarticIntegral m := funext (trinomialIntegral_two m)
  rw [← trinomialMaclaurinCoeff_two, ← hfn]
  exact trinomialMaclaurinCoeff_one_eq_deriv (by decide : (0 : ℤ) < 2) m

/-- Any sequence satisfying the two-step trinomial recurrence and initial conditions
`c 0 = trinomialIntegral n m 0` and `c 1 = deriv (trinomialIntegral n m) 0` for `0 < n` coincides
with `trinomialMaclaurinCoeff n m`. -/
theorem eq_trinomialMaclaurinCoeff_of_recurrence {n : ℤ} (hn : 0 < n) (m : ℕ) {c : ℕ → ℝ}
    (hc0 : c 0 = trinomialIntegral n m 0)
    (hc1 : c 1 = deriv (trinomialIntegral n m) 0)
    (hrec : ∀ l : ℕ,
      (-(n : ℝ) ^ 2 * (l : ℝ) ^ 2 - 2 * (n : ℝ) ^ 2 * ((m : ℝ) + 1) * (l : ℝ) -
          (2 * (n : ℝ) * (m : ℝ) + 2 * (n : ℝ) - 1)) * c l +
        4 * ((l : ℝ) + 2) * ((l : ℝ) + 1) * c (l + 2) = 0)
    (l : ℕ) :
    c l = trinomialMaclaurinCoeff n m l := by
  induction l using Nat.twoStepInduction with
  | zero => exact hc0.trans (trinomialMaclaurinCoeff_zero_eq_integral hn m).symm
  | one => exact hc1.trans (trinomialMaclaurinCoeff_one_eq_deriv hn m).symm
  | more l ih0 _ =>
    have h1 := hrec l
    have h2 := trinomialMaclaurinCoeff_recurrence hn m l
    rw [ih0] at h1
    have hdiff : 4 * ((l : ℝ) + 2) * ((l : ℝ) + 1) *
        (c (l + 2) - trinomialMaclaurinCoeff n m (l + 2)) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (by positivity))

/-- Any sequence satisfying the two-step quartic recurrence and initial conditions
`c 0 = quarticIntegral m 0` and `c 1 = deriv (quarticIntegral m) 0` coincides with
`quarticMaclaurinCoeff m`. -/
theorem eq_quarticMaclaurinCoeff_of_recurrence (m : ℕ) {c : ℕ → ℝ}
    (hc0 : c 0 = quarticIntegral m 0)
    (hc1 : c 1 = deriv (quarticIntegral m) 0)
    (hrec : ∀ l : ℕ,
      (-4 * (l : ℝ) ^ 2 + (-8 * (m : ℝ) - 8) * (l : ℝ) - 4 * (m : ℝ) - 3) * c l +
        (4 * (l : ℝ) ^ 2 + 12 * (l : ℝ) + 8) * c (l + 2) = 0)
    (l : ℕ) :
    c l = quarticMaclaurinCoeff m l := by
  have hfn : trinomialIntegral 2 m = quarticIntegral m := funext (trinomialIntegral_two m)
  rw [← trinomialMaclaurinCoeff_two]
  refine eq_trinomialMaclaurinCoeff_of_recurrence (by decide : (0 : ℤ) < 2) m
    (by rwa [hfn]) (by rwa [hfn]) (fun k ↦ ?_) l
  have := hrec k; push_cast; linarith

private lemma hasSum_choose_mul_pow (m : ℕ) {z : ℝ} (hz : |z| < 1) :
    HasSum (fun l : ℕ ↦ ((m + l).choose m : ℝ) * z ^ l) (1 / (1 - z) ^ (m + 1)) := by
  have hz_ball : z ∈ Metric.eball (0 : ℝ) ‖(1 : ℝ)‖ₑ := by
    simpa [Metric.mem_eball, edist_dist, dist_zero_right, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_lt_one] using hz
  have hser := (Real.one_div_sub_pow_hasFPowerSeriesOnBall_zero m one_ne_zero).hasSum hz_ball
  simpa [mul_comm] using hser

private lemma hasSum_trinomial_integral_series_exists {n : ℤ} (hn : 0 < n) (m : ℕ) :
    ∃ c : ℕ → ℝ, ∀ a : ℝ, |a| < 2 / (n : ℝ) →
      HasSum (fun l : ℕ ↦ c l * a ^ l) (trinomialIntegral n m a) := by
  have hn_pos : (0 : ℝ) < n := Int.cast_pos.mpr hn
  refine ⟨fun l ↦ (-1 : ℝ) ^ l * (n : ℝ) ^ l * ((m + l).choose m : ℝ) *
    ∫ x in Set.Ioi (0 : ℝ), (x ^ n) ^ l / (x ^ (2 * n) + 1) ^ (m + l + 1), fun a ha ↦ ?_⟩
  let c : ℝ := (n : ℝ) * a
  have hc : |c| < 2 := by
    dsimp [c]
    rw [abs_mul, abs_of_pos hn_pos]
    exact (lt_div_iff₀' hn_pos).mp ha
  have hc2 : |(|c| / 2)| < 1 := by
    rw [abs_of_nonneg (by positivity)]
    linarith
  let F : ℕ → ℝ → ℝ := fun l x ↦
    ((-1 : ℝ) ^ l * (n : ℝ) ^ l * ((m + l).choose m : ℝ) *
      ((x ^ n) ^ l / (x ^ (2 * n) + 1) ^ (m + l + 1))) * a ^ l
  let bound : ℕ → ℝ → ℝ := fun l x ↦
    (((m + l).choose m : ℝ) * (|c| / 2) ^ l) * (1 / (x ^ (2 * n) + 1) ^ (m + 1))
  have hbase_int : IntegrableOn
      (fun x : ℝ ↦ 1 / (x ^ (2 * n) + 1) ^ (m + 1)) (Set.Ioi 0) := by
    have h0 := (integrableOn_trinomial_int_iff n m 0).mpr ⟨hn, by norm_num⟩
    simpa using h0
  have hsum_coeff : HasSum (fun l : ℕ ↦ ((m + l).choose m : ℝ) * (|c| / 2) ^ l)
      (1 / (1 - |c| / 2) ^ (m + 1)) :=
    hasSum_choose_mul_pow m hc2
  have hratio : ∀ x : ℝ, 0 < x → x ^ n / (x ^ (2 * n) + 1) ≤ 1 / 2 := by
    intro x hx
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
      exact (hsum_coeff.mul_right (1 / (x ^ (2 * n) + 1) ^ (m + 1))).summable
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
  rw [← trinomialIntegral_def] at hdom
  refine hdom.congr_fun fun l ↦ ?_
  dsimp [F]
  rw [integral_mul_const, integral_const_mul]

/-- Non-circular Almkvist–Zeilberger proof of the Maclaurin power series expansion of
`trinomialIntegral n m a` for `0 < n` and `|(n : ℝ) * a| < 2`. -/
theorem hasSum_trinomial_integral_via_az {n : ℤ} (hn : 0 < n) (m : ℕ) {a : ℝ}
    (ha : |(n : ℝ) * a| < 2) :
    HasSum (fun l : ℕ ↦ trinomialMaclaurinCoeff n m l * a ^ l) (trinomialIntegral n m a) := by
  have hn_pos : (0 : ℝ) < n := Int.cast_pos.mpr hn
  have hr : 0 < 2 / (n : ℝ) := by positivity
  obtain ⟨c, hc⟩ := hasSum_trinomial_integral_series_exists hn m
  have hode : ∀ a' : ℝ, |a'| < 2 / (n : ℝ) →
      (-2 * (n : ℝ) - 2 * (n : ℝ) * (m : ℝ) + 1) * trinomialIntegral n m a' -
        (2 * (m : ℝ) + 3) * (n : ℝ) ^ 2 * a' * deriv (trinomialIntegral n m) a' -
        ((n : ℝ) ^ 2 * a' ^ 2 - 4) * deriv (deriv (trinomialIntegral n m)) a' = 0 := by
    intro a' ha'
    have hna' : -2 < (n : ℝ) * a' := by
      have habs : |(n : ℝ) * a'| < 2 := by
        rw [abs_mul, abs_of_pos hn_pos]
        exact (lt_div_iff₀' hn_pos).mp ha'
      exact (abs_lt.mp habs).1
    exact trinomialIntegral_ode hn m hna'
  have hrec := trinomial_ode_to_recurrence n m hr hc hode
  have hc0 : c 0 = trinomialIntegral n m 0 :=
    (hasSum_mul_zero_pow c).unique (hc 0 (by simpa using hr))
  have hc1 : c 1 = deriv (trinomialIntegral n m) 0 := by
    have hd := hasSum_deriv_of_hasSum_pow hr hc 0 (by simpa using half_pos hr)
    simpa using (hasSum_mul_zero_pow (fun l : ℕ ↦ ((l : ℝ) + 1) * c (l + 1))).unique hd
  have hcoeff : ∀ l : ℕ, c l = trinomialMaclaurinCoeff n m l :=
    eq_trinomialMaclaurinCoeff_of_recurrence hn m hc0 hc1 hrec
  have ha_div : |a| < 2 / (n : ℝ) := by
    rw [lt_div_iff₀' hn_pos]
    simpa [abs_mul, abs_of_pos hn_pos] using ha
  exact (hc a ha_div).congr_fun fun l ↦ by rw [hcoeff l]

/-- Non-circular Almkvist–Zeilberger proof of the Maclaurin power series expansion of
`quarticIntegral m a` for `|a| < 1`. -/
theorem hasSum_quartic_integral_via_az (m : ℕ) {a : ℝ} (ha : |a| < 1) :
    HasSum (fun l : ℕ ↦ quarticMaclaurinCoeff m l * a ^ l) (quarticIntegral m a) := by
  have ha2 : |((2 : ℤ) : ℝ) * a| < 2 := by
    rw [Int.cast_ofNat, abs_mul, abs_of_pos two_pos]
    linarith
  have h := hasSum_trinomial_integral_via_az (by decide : (0 : ℤ) < 2) m ha2
  rw [← trinomialIntegral_two]
  exact h.congr_fun fun l ↦ by rw [trinomialMaclaurinCoeff_two]

/-- At `n = 3`, `m = 0`, `a = 0` (`0 < 3` and `|3 * 0| = 0 < 2`), replacing
`((n : ℝ) ^ 2 * a ^ 2 - 4)` in `trinomialIntegral_ode` by `(n : ℝ) ^ 2 * (a ^ 2 - 1)` yields a
strictly positive value rather than `0`. -/
theorem trinomialIntegral_literal_ode_ne_zero :
    (-2 * (3 : ℝ) - 2 * 3 * 0 + 1) * trinomialIntegral 3 0 0 -
      (2 * 0 + 3) * (3 : ℝ) ^ 2 * 0 * deriv (trinomialIntegral 3 0) 0 -
      (3 : ℝ) ^ 2 * ((0 : ℝ) ^ 2 - 1) * deriv (deriv (trinomialIntegral 3 0)) 0 ≠ 0 := by
  have hode := trinomialIntegral_ode (n := 3) (by decide) 0 (a := 0) (by norm_num)
  have hI0_eq : trinomialIntegral 3 0 0 = trinomialMaclaurinCoeff 3 0 0 :=
    (trinomialMaclaurinCoeff_zero_eq_integral (by decide : (0 : ℤ) < 3) 0).symm
  have hI0_pos : 0 < trinomialIntegral 3 0 0 := by
    rw [hI0_eq, trinomialMaclaurinCoeff_eq_of_pos (by decide : (0 : ℤ) < 3) 0 0]
    have hg1 : 0 < Real.Gamma (((0 : ℕ) : ℝ) / 2 + 1 / (2 * ((3 : ℤ) : ℝ))) :=
      Real.Gamma_pos_of_pos (by norm_num)
    have hg2 : 0 < Real.Gamma (((0 : ℕ) : ℝ) / 2 + ((0 : ℕ) : ℝ) + 1 - 1 / (2 * ((3 : ℤ) : ℝ))) :=
      Real.Gamma_pos_of_pos (by norm_num)
    positivity
  push_cast at hode; linarith

end Papers.arxiv_0907_4056

end
