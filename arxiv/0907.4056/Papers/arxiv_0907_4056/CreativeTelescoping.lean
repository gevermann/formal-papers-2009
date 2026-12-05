module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moa Apagodu, "Series Evaluation of a
   Quartic Integral", arXiv:0907.4056 (v1), https://arxiv.org/abs/0907.4056v1. Public domain
   dedication under CC Public Domain (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_0907_4056.SeriesEval
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Almkvist–Zeilberger Creative Telescoping for Quartic and Trinomial Integrals

This module formalizes the Almkvist–Zeilberger rational certificates, the `z = x^n` change of
variables, the pointwise creative telescoping differential identities, and the two-step Maclaurin
coefficient recurrences underlying the power series evaluations of Moll's quartic integral
$$\int_{0}^{\infty} \frac{\mathrm{d}x}{(x^4 + 2 a x^2 + 1)^{m+1}}$$
and its trinomial generalization
$$\int_{0}^{\infty} \frac{\mathrm{d}x}{(x^{2n} + n a x^n + 1)^{m+1}}.$$

## Main declarations

- `Papers.arxiv_0907_4056.quarticAZCert`, `Papers.arxiv_0907_4056.trinomialAZCert`,
  `Papers.arxiv_0907_4056.trinomialAZCertZ`: Almkvist–Zeilberger rational certificates for the
  quartic integrand and the generalized trinomial integrand in `x`- and `z = x^n`-coordinates,
  together with `_def` unfolding lemmas and the `@[simp, grind =]` specialization
  `Papers.arxiv_0907_4056.trinomialAZCert_two`.
- `Papers.arxiv_0907_4056.trinomial_integral_eq_z_sub`: change-of-variables identity reducing
  `Papers.arxiv_0907_4056.trinomialIntegral n m a` for `0 < n` and `-2 < (n : ℝ) * a` to the
  `z = x^n` integral with linear coefficient `b = n * a`, paired with
  `Papers.arxiv_0907_4056.trinomial_integral_ne_literal_two_z_sub`.
- `Papers.arxiv_0907_4056.quartic_creative_telescoping`,
  `Papers.arxiv_0907_4056.trinomialZ_creative_telescoping`,
  `Papers.arxiv_0907_4056.trinomial_creative_telescoping`: Almkvist–Zeilberger creative
  telescoping differential identities in the quartic, unscaled `z`-trinomial, and scaled
  `x`-trinomial coordinates, paired with
  `Papers.arxiv_0907_4056.trinomialZ_creative_telescoping_literal_ne`.
- `Papers.arxiv_0907_4056.trinomialMaclaurinCoeff_recurrence`,
  `Papers.arxiv_0907_4056.quarticMaclaurinCoeff_recurrence`: two-step homogeneous recurrences
  satisfied by the Maclaurin coefficients, paired with
  `Papers.arxiv_0907_4056.quarticMaclaurinCoeff_literal_mul_ne_zero`.

## Source correspondence

Corresponds to Moa Apagodu, *Series Evaluation of a Quartic Integral*, `arXiv:0907.4056v1`
(`main.tex`):
- Proof of Theorem 2 (lines 96–120):
  - Certificate `R(x, a)` (line 99): `Papers.arxiv_0907_4056.quarticAZCert`.
  - Creative telescoping identity (line 105):
    `Papers.arxiv_0907_4056.quartic_creative_telescoping`.
  - Coefficient recurrence (line 117):
    `Papers.arxiv_0907_4056.quarticMaclaurinCoeff_recurrence`.
- Proof of Theorem 3 (lines 160–184):
  - Change of variables `z = x^n` (lines 160–163):
    `Papers.arxiv_0907_4056.trinomial_integral_eq_z_sub`.
  - Certificate `R(z, a)` and creative telescoping identity (lines 169–182):
    `Papers.arxiv_0907_4056.trinomialAZCertZ`,
    `Papers.arxiv_0907_4056.trinomialZ_creative_telescoping`,
    `Papers.arxiv_0907_4056.trinomialAZCert`,
    `Papers.arxiv_0907_4056.trinomial_creative_telescoping`.
  - Coefficient recurrence (line 184):
    `Papers.arxiv_0907_4056.trinomialMaclaurinCoeff_recurrence`.

## Formalization notes

Three typographical discrepancies in the intermediate proof displays of `arXiv:0907.4056v1`
(`main.tex`) are recorded here alongside their repaired statements and concrete counterexamples on
the domain of convergence:
1. On line 117, the shifted term in the two-step recurrence for `a_l(m)` is printed as
   `(4 l^2 + 12 l + 8) a_l(m)(l + 2)` rather than `(4 l^2 + 12 l + 8) a_{l+2}(m)`
   (`Papers.arxiv_0907_4056.quarticMaclaurinCoeff_literal_mul_ne_zero` vs
   `Papers.arxiv_0907_4056.quarticMaclaurinCoeff_recurrence`).
2. On line 163, after substituting `z = x^n` into `(x^{2n} + n a x^n + 1)^{-(m+1)}`, the quadratic
   factor in the denominator is printed as `z^2 + 2 a z + 1` (carrying over `n = 2`) rather than
   `z^2 + n a z + 1` (`Papers.arxiv_0907_4056.trinomial_integral_ne_literal_two_z_sub` vs
   `Papers.arxiv_0907_4056.trinomial_integral_eq_z_sub`).
3. On lines 169 and 181, for the unscaled `z`-integrand `(n (z^2 + b z + 1)^{m+1} z^{1 - 1/n})^{-1}`
   with certificate `R(z, b)` on line 175, the coefficient of `D_b^2` is printed as
   `-n^2 (b^2 - 1)` rather than `-n^2 (b^2 - 4)` (which rescales under `b = n a` to
   `-(n^2 a^2 - 4) D_a^2` for `(x^{2n} + n a x^n + 1)^{-(m+1)}`, agreeing with `-4 (a^2 - 1)` at
   `n = 2`; see `Papers.arxiv_0907_4056.trinomialZ_creative_telescoping_literal_ne` vs
   `Papers.arxiv_0907_4056.trinomialZ_creative_telescoping` and
   `Papers.arxiv_0907_4056.trinomial_creative_telescoping`).
-/

public section

namespace Papers.arxiv_0907_4056

open Filter MeasureTheory Real Set
open scoped Nat Topology

/-! ### Almkvist–Zeilberger rational certificates -/

/-- The Almkvist–Zeilberger rational certificate associated with `quarticIntegrand`. -/
noncomputable def quarticAZCert (m : ℕ) (x a : ℝ) : ℝ :=
  -x * (4 * (m : ℝ) + 3 + 4 * a * x ^ 2 * (m : ℝ) + 2 * a * x ^ 2 - x ^ 4) /
    (x ^ 4 + 2 * a * x ^ 2 + 1)

/-- Definitional unfolding of `quarticAZCert`. -/
theorem quarticAZCert_def (m : ℕ) (x a : ℝ) :
    quarticAZCert m x a =
      -x * (4 * (m : ℝ) + 3 + 4 * a * x ^ 2 * (m : ℝ) + 2 * a * x ^ 2 - x ^ 4) /
        (x ^ 4 + 2 * a * x ^ 2 + 1) := by
  rfl

/-- The Almkvist–Zeilberger rational certificate associated with `trinomialIntegrand` in
`x`-coordinates. -/
noncomputable def trinomialAZCert (n : ℤ) (m : ℕ) (x a : ℝ) : ℝ :=
  -x *
      (2 * (n : ℝ) + 2 * (n : ℝ) * (m : ℝ) - 1 +
        ((n : ℝ) * (m : ℝ) + (n : ℝ) - 1) * (n : ℝ) * a * x ^ n - x ^ (2 * n)) /
    (x ^ (2 * n) + (n : ℝ) * a * x ^ n + 1)

/-- Definitional unfolding of `trinomialAZCert`. -/
theorem trinomialAZCert_def (n : ℤ) (m : ℕ) (x a : ℝ) :
    trinomialAZCert n m x a =
      -x *
          (2 * (n : ℝ) + 2 * (n : ℝ) * (m : ℝ) - 1 +
            ((n : ℝ) * (m : ℝ) + (n : ℝ) - 1) * (n : ℝ) * a * x ^ n - x ^ (2 * n)) /
        (x ^ (2 * n) + (n : ℝ) * a * x ^ n + 1) := by
  rfl

/-- The Almkvist–Zeilberger rational certificate associated with `trinomialZIntegrand` in
`z`-coordinates. -/
noncomputable def trinomialAZCertZ (n : ℤ) (m : ℕ) (z b : ℝ) : ℝ :=
  -(n : ℝ) * z *
      (2 * (n : ℝ) + 2 * (n : ℝ) * (m : ℝ) - 1 + (n : ℝ) * z * (m : ℝ) * b +
        (n : ℝ) * b * z - b * z - z ^ 2) /
    (z ^ 2 + b * z + 1)

/-- Definitional unfolding of `trinomialAZCertZ`. -/
theorem trinomialAZCertZ_def (n : ℤ) (m : ℕ) (z b : ℝ) :
    trinomialAZCertZ n m z b =
      -(n : ℝ) * z *
          (2 * (n : ℝ) + 2 * (n : ℝ) * (m : ℝ) - 1 + (n : ℝ) * z * (m : ℝ) * b +
            (n : ℝ) * b * z - b * z - z ^ 2) /
        (z ^ 2 + b * z + 1) := by
  rfl

/-- At `n = 2`, `trinomialAZCert` specializes to `quarticAZCert`. -/
@[simp, grind =]
theorem trinomialAZCert_two (m : ℕ) (x a : ℝ) :
    trinomialAZCert 2 m x a = quarticAZCert m x a := by
  rw [trinomialAZCert_def, quarticAZCert_def]
  norm_num
  ring

/-! ### Variable substitution `z = x ^ n` -/

private lemma trinomial_denom_pos_of_gt {n : ℤ} {x a : ℝ} (hx : 0 < x)
    (ha : -2 < (n : ℝ) * a) :
    0 < x ^ (2 * n) + (n : ℝ) * a * x ^ n + 1 := by
  let u : ℝ := x ^ n
  have hu : 0 < u := zpow_pos hx n
  have hu2 : x ^ (2 * n) = u ^ 2 := by
    dsimp [u]
    rw [mul_comm 2 n, zpow_mul, zpow_two, ← sq]
  rw [hu2]
  have hsq : 0 ≤ (u - 1) ^ 2 := sq_nonneg (u - 1)
  have hmul : -2 * u < (n : ℝ) * a * u := mul_lt_mul_of_pos_right ha hu
  linarith

/-- Under the change of variables `z = x ^ n` for `0 < n` and `-2 < (n : ℝ) * a`,
`trinomialIntegral n m a` equals the integral over `(0, ∞)` of
`trinomialZIntegrand n m z (n * a)`. Both sides are genuinely Lebesgue-integrable on `(0, ∞)`. -/
theorem trinomial_integral_eq_z_sub {n : ℤ} (hn : 0 < n) (m : ℕ) {a : ℝ}
    (ha : -2 < (n : ℝ) * a) :
    trinomialIntegral n m a =
      ∫ z in Set.Ioi (0 : ℝ), trinomialZIntegrand n m z ((n : ℝ) * a) := by
  have hn_pos : (0 : ℝ) < n := Int.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  rw [← integral_comp_rpow_Ioi_of_pos
      (g := fun z ↦ trinomialZIntegrand n m z ((n : ℝ) * a)) hn_pos,
    trinomialIntegral_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hx_pos : 0 < x := mem_Ioi.mp hx
  have hrpow : (x ^ (n : ℝ)) ^ (1 - 1 / (n : ℝ)) = x ^ ((n : ℝ) - 1) := by
    rw [← Real.rpow_mul hx_pos.le]
    have hexp : (n : ℝ) * (1 - 1 / (n : ℝ)) = (n : ℝ) - 1 := by field_simp
    rw [hexp]
  have hx2n : (x ^ (n : ℝ)) ^ 2 = x ^ (2 * n) := by
    rw [Real.rpow_intCast, mul_comm 2 n, zpow_mul, zpow_two, ← sq]
  have hxr_ne : x ^ ((n : ℝ) - 1) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
  have hq_ne : (x ^ (2 * n) + (n : ℝ) * a * x ^ n + 1) ^ (m + 1) ≠ 0 :=
    (pow_pos (trinomial_denom_pos_of_gt hx_pos ha) (m + 1)).ne'
  rw [smul_eq_mul, trinomialZIntegrand_def, hrpow, hx2n, Real.rpow_intCast]
  field_simp [hq_ne, hn_ne, hxr_ne]

/-- At `n = 3`, `m = 0`, `a = 1 / 2` (`0 < 3` and `|3 * (1 / 2)| = 3 / 2 < 2`), replacing the
linear coefficient `(n : ℝ) * a` in `trinomialZIntegrand` by `2 * a` yields a strictly larger
improper integral, so equality fails. -/
theorem trinomial_integral_ne_literal_two_z_sub :
    trinomialIntegral 3 0 (1 / 2) ≠
      ∫ z in Set.Ioi (0 : ℝ), trinomialZIntegrand 3 0 z (2 * (1 / 2)) := by
  have hsub : ∫ z in Set.Ioi (0 : ℝ), trinomialZIntegrand 3 0 z (2 * (1 / 2)) =
      trinomialIntegral 3 0 (1 / 3) := by
    rw [trinomial_integral_eq_z_sub (by decide : (0 : ℤ) < 3) 0 (by norm_num)]
    congr 1
    ext z
    norm_num
  rw [hsub, trinomialIntegral_def, trinomialIntegral_def]
  intro heq
  let f₁ : ℝ → ℝ := fun x ↦
    1 / (x ^ (2 * (3 : ℤ)) + ((3 : ℤ) : ℝ) * (1 / 2) * x ^ (3 : ℤ) + 1) ^ (0 + 1)
  let f₂ : ℝ → ℝ := fun x ↦
    1 / (x ^ (2 * (3 : ℤ)) + ((3 : ℤ) : ℝ) * (1 / 3) * x ^ (3 : ℤ) + 1) ^ (0 + 1)
  have hint₁ : IntegrableOn f₁ (Set.Ioi 0) :=
    (integrableOn_trinomial_int_iff 3 0 (1 / 2)).mpr ⟨by decide, by norm_num⟩
  have hint₂ : IntegrableOn f₂ (Set.Ioi 0) :=
    (integrableOn_trinomial_int_iff 3 0 (1 / 3)).mpr ⟨by decide, by norm_num⟩
  have hpt : ∀ x : ℝ, 0 < x → f₁ x < f₂ x := by
    intro x hx_pos
    have hx3 : 0 < x ^ 3 := pow_pos hx_pos 3
    have hx6 : 0 < x ^ 6 := pow_pos hx_pos 6
    have hf₁_eq : f₁ x = 1 / (x ^ 6 + 3 / 2 * x ^ 3 + 1) := by
      dsimp [f₁]
      norm_num
    have hf₂_eq : f₂ x = 1 / (x ^ 6 + x ^ 3 + 1) := by
      dsimp [f₂]
      norm_num
    rw [hf₁_eq, hf₂_eq]
    exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have hdiff_pos : 0 < ∫ x in Set.Ioi (0 : ℝ), (f₂ x - f₁ x) := by
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun x ↦ f₂ x - f₁ x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact sub_nonneg.mpr (hpt x (mem_Ioi.mp hx)).le
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnn (hint₂.sub hint₁)]
    have hsupp : Function.support (fun x ↦ f₂ x - f₁ x) ∩ Set.Ioi 0 = Set.Ioi 0 := by
      ext x
      simp only [Set.mem_inter_iff, Function.mem_support, Set.mem_Ioi, and_iff_right_iff_imp]
      intro hx_pos
      exact sub_ne_zero.mpr (hpt x hx_pos).ne'
    rw [hsupp, Real.volume_Ioi]
    simp
  rw [integral_sub hint₂ hint₁] at hdiff_pos
  have heq' : ∫ x in Set.Ioi (0 : ℝ), f₁ x = ∫ x in Set.Ioi (0 : ℝ), f₂ x := heq
  linarith

/-! ### Creative telescoping differential identities -/

private lemma hasDerivAt_inv_affine_pow (A B : ℝ) (k : ℕ) {a : ℝ} (hQ : A + B * a ≠ 0) :
    HasDerivAt (fun t ↦ 1 / (A + B * t) ^ k) (-(k : ℝ) * B / (A + B * a) ^ (k + 1)) a := by
  have haff : HasDerivAt (fun t ↦ A + B * t) B a := by
    simpa using ((hasDerivAt_id a).const_mul B).const_add A
  have hpow : HasDerivAt (fun t ↦ (A + B * t) ^ k)
      ((k : ℝ) * (A + B * a) ^ (k - 1) * B) a := haff.pow k
  have hinv := hpow.inv (pow_ne_zero k hQ)
  simp only [← one_div] at hinv
  refine hinv.congr_deriv ?_
  rcases k with _ | k
  · simp
  · simp only [Nat.add_sub_cancel]
    have hQk : (A + B * a) ^ k ≠ 0 := pow_ne_zero k hQ
    have hnum : -((↑(k + 1) : ℝ) * (A + B * a) ^ k * B) =
        (-(↑(k + 1) : ℝ) * B) * (A + B * a) ^ k := by ring
    have hden : ((A + B * a) ^ (k + 1)) ^ 2 = (A + B * a) ^ (k + 2) * (A + B * a) ^ k := by
      rw [sq, pow_succ (A + B * a) (k + 1), pow_succ (A + B * a) k]
      ring
    rw [hnum, hden, mul_div_mul_right _ _ hQk]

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
    rw [deriv_inv_affine_pow A B k ht]
    ring
  rw [hev.deriv_eq, deriv_const_mul_field, deriv_inv_affine_pow A B (k + 1) hQ]
  push_cast
  ring

private lemma hasDerivAt_div_pow {P Q : ℝ → ℝ} {P' Q' x : ℝ} (k : ℕ)
    (hP : HasDerivAt P P' x) (hQ : HasDerivAt Q Q' x) (hQx : Q x ≠ 0) :
    HasDerivAt (fun y ↦ P y / Q y ^ (k + 1))
      ((P' * Q x - P x * ((k + 1 : ℕ) : ℝ) * Q') / Q x ^ (k + 2)) x := by
  have hQm : HasDerivAt (fun y ↦ Q y ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * Q x ^ k * Q') x :=
    hQ.pow (k + 1)
  refine (hP.div hQm (pow_ne_zero (k + 1) hQx)).congr_deriv ?_
  have hQk : Q x ^ k ≠ 0 := pow_ne_zero k hQx
  have hnum : P' * Q x ^ (k + 1) - P x * (((k + 1 : ℕ) : ℝ) * Q x ^ k * Q') =
      (P' * Q x - P x * ((k + 1 : ℕ) : ℝ) * Q') * Q x ^ k := by
    rw [pow_succ (Q x) k]
    ring
  have hden : (Q x ^ (k + 1)) ^ 2 = Q x ^ (k + 2) * Q x ^ k := by
    rw [sq, pow_succ (Q x) (k + 1), pow_succ (Q x) k]
    ring
  rw [hnum, hden, mul_div_mul_right _ _ hQk]

private lemma combine_pow_denoms {Q : ℝ} (hQ : Q ≠ 0) (m : ℕ) (A B C : ℝ) :
    A * (1 / Q ^ (m + 1)) - B * (Q ^ (m + 2))⁻¹ - C * (Q ^ (m + 3))⁻¹ =
      (A * Q ^ 2 - B * Q - C) / Q ^ (m + 3) := by
  have h1 : 1 / Q ^ (m + 1) = Q ^ 2 / Q ^ (m + 3) := by
    rw [div_eq_div_iff (pow_ne_zero (m + 1) hQ) (pow_ne_zero (m + 3) hQ), one_mul,
      show m + 3 = (m + 1) + 2 by omega, pow_add]
    ring
  have h2 : (Q ^ (m + 2))⁻¹ = Q / Q ^ (m + 3) := by
    rw [← one_div, div_eq_div_iff (pow_ne_zero (m + 2) hQ) (pow_ne_zero (m + 3) hQ), one_mul,
      pow_succ Q (m + 2)]
    ring
  rw [h1, h2, ← one_div (Q ^ (m + 3))]
  ring

/-- Almkvist–Zeilberger creative telescoping identity for Moll's quartic integrand. -/
theorem quartic_creative_telescoping (m : ℕ) {x a : ℝ}
    (hq : x ^ 4 + 2 * a * x ^ 2 + 1 ≠ 0) :
    (-4 * (m : ℝ) - 3) * quarticIntegrand m x a -
        4 * a * (2 * (m : ℝ) + 3) * deriv (quarticIntegrand m x) a -
        4 * (a ^ 2 - 1) * deriv (deriv (quarticIntegrand m x)) a =
      deriv (fun y ↦ quarticAZCert m y a * quarticIntegrand m y a) x := by
  have hfn : quarticIntegrand m x = fun t ↦ 1 / ((x ^ 4 + 1) + (2 * x ^ 2) * t) ^ (m + 1) := by
    ext t
    rw [quarticIntegrand_def]
    congr 2
    ring
  have hq' : (x ^ 4 + 1) + (2 * x ^ 2) * a ≠ 0 := by
    convert hq using 1
    ring
  rw [hfn, deriv_inv_affine_pow _ _ _ hq', deriv_deriv_inv_affine_pow _ _ _ hq']
  have hprod : (fun y ↦ quarticAZCert m y a * quarticIntegrand m y a) =
      fun y ↦
        (-y * (4 * (m : ℝ) + 3 + 4 * a * y ^ 2 * (m : ℝ) + 2 * a * y ^ 2 - y ^ 4)) /
          (y ^ 4 + 2 * a * y ^ 2 + 1) ^ (m + 2) := by
    ext y
    rw [quarticAZCert_def, quarticIntegrand_def, div_mul_div_comm, mul_one, ← pow_succ']
  rw [hprod]
  let P : ℝ → ℝ := fun y ↦
    -y * (4 * (m : ℝ) + 3 + 4 * a * y ^ 2 * (m : ℝ) + 2 * a * y ^ 2 - y ^ 4)
  let Q : ℝ → ℝ := fun y ↦ y ^ 4 + 2 * a * y ^ 2 + 1
  have hP : HasDerivAt P
      (-(4 * (m : ℝ) + 3 + 4 * a * x ^ 2 * (m : ℝ) + 2 * a * x ^ 2 - x ^ 4) +
        (-x) * (8 * a * x * (m : ℝ) + 4 * a * x - 4 * x ^ 3)) x := by
    dsimp [P]
    have h1 : HasDerivAt (fun y : ℝ ↦ -y) (-1) x := (hasDerivAt_id x).neg
    have h2 : HasDerivAt
        (fun y : ℝ ↦ 4 * (m : ℝ) + 3 + 4 * a * y ^ 2 * (m : ℝ) + 2 * a * y ^ 2 - y ^ 4)
        (8 * a * x * (m : ℝ) + 4 * a * x - 4 * x ^ 3) x := by
      have hy2 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x)
      have hy4 : HasDerivAt (fun y : ℝ ↦ y ^ 4) (4 * x ^ 3) x := by
        simpa using (hasDerivAt_pow 4 x)
      exact ((((hy2.const_mul (4 * a)).mul_const (m : ℝ)).const_add
        (4 * (m : ℝ) + 3)).add (hy2.const_mul (2 * a))).sub hy4
        |>.congr_deriv (by ring)
    exact (h1.mul h2).congr_deriv (by ring)
  have hQ_deriv : HasDerivAt Q (4 * x ^ 3 + 4 * a * x) x := by
    dsimp [Q]
    have hy2 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have hy4 : HasDerivAt (fun y : ℝ ↦ y ^ 4) (4 * x ^ 3) x := by simpa using hasDerivAt_pow 4 x
    exact ((hy4.add (hy2.const_mul (2 * a))).add_const 1).congr_deriv (by ring)
  rw [(hasDerivAt_div_pow (m + 1) hP hQ_deriv hq).deriv]
  dsimp [P, Q]
  have heqQ : (x ^ 4 + 1) + (2 * x ^ 2) * a = x ^ 4 + 2 * a * x ^ 2 + 1 := by ring
  rw [heqQ]
  have hlhs := combine_pow_denoms hq m (-4 * (m : ℝ) - 3)
    (4 * a * (2 * (m : ℝ) + 3) * (-((m + 1 : ℕ) : ℝ) * (2 * x ^ 2)))
    (4 * (a ^ 2 - 1) * (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1) * (2 * x ^ 2) ^ 2))
  convert hlhs using 1
  · ring
  · congr 1
    push_cast
    ring

private lemma hasDerivAt_trinomialAZCertZ_mul {n : ℤ} (hn : 0 < n) (m : ℕ) {z : ℝ} (hz : 0 < z)
    {b : ℝ} (hq : z ^ 2 + b * z + 1 ≠ 0) :
    HasDerivAt (fun w ↦ trinomialAZCertZ n m w b * trinomialZIntegrand n m w b)
      ((((-1 / (n : ℝ)) * z ^ (1 / (n : ℝ) - 1) *
            (2 * (n : ℝ) + 2 * (n : ℝ) * (m : ℝ) - 1 + (n : ℝ) * z * (m : ℝ) * b +
              (n : ℝ) * b * z - b * z - z ^ 2) +
          (-z ^ (1 / (n : ℝ))) *
            ((n : ℝ) * (m : ℝ) * b + (n : ℝ) * b - b - 2 * z)) *
            (z ^ 2 + b * z + 1) -
        (-z ^ (1 / (n : ℝ)) *
            (2 * (n : ℝ) + 2 * (n : ℝ) * (m : ℝ) - 1 + (n : ℝ) * z * (m : ℝ) * b +
              (n : ℝ) * b * z - b * z - z ^ 2)) *
          ((m + 2 : ℕ) : ℝ) * (2 * z + b)) /
        (z ^ 2 + b * z + 1) ^ (m + 3)) z := by
  have hn_ne : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn.ne'
  let P : ℝ → ℝ := fun w ↦
    2 * (n : ℝ) + 2 * (n : ℝ) * (m : ℝ) - 1 + (n : ℝ) * w * (m : ℝ) * b +
      (n : ℝ) * b * w - b * w - w ^ 2
  let Q : ℝ → ℝ := fun w ↦ w ^ 2 + b * w + 1
  have hev : (fun w ↦ (-w ^ (1 / (n : ℝ)) * P w) / Q w ^ (m + 2)) =ᶠ[𝓝 z]
      fun w ↦ trinomialAZCertZ n m w b * trinomialZIntegrand n m w b := by
    filter_upwards [Ioi_mem_nhds hz] with w hw
    have hw_pos : 0 < w := mem_Ioi.mp hw
    have hwr_ne : w ^ (1 - 1 / (n : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hw_pos _).ne'
    have hwr : w / w ^ (1 - 1 / (n : ℝ)) = w ^ (1 / (n : ℝ)) := by
      nth_rw 1 [← Real.rpow_one w]
      rw [← Real.rpow_sub hw_pos]
      congr 1
      ring
    rw [trinomialAZCertZ_def, trinomialZIntegrand_def]
    dsimp [P, Q]
    rw [div_mul_div_comm, mul_one]
    have hnum : -(n : ℝ) * w *
          (2 * (n : ℝ) + 2 * (n : ℝ) * (m : ℝ) - 1 + (n : ℝ) * w * (m : ℝ) * b +
            (n : ℝ) * b * w - b * w - w ^ 2) /
          ((w ^ 2 + b * w + 1) * ((n : ℝ) * (w ^ 2 + b * w + 1) ^ (m + 1) *
            w ^ (1 - 1 / (n : ℝ)))) =
        -(w / w ^ (1 - 1 / (n : ℝ))) *
          (2 * (n : ℝ) + 2 * (n : ℝ) * (m : ℝ) - 1 + (n : ℝ) * w * (m : ℝ) * b +
            (n : ℝ) * b * w - b * w - w ^ 2) /
          (w ^ 2 + b * w + 1) ^ (m + 2) := by
      rw [show (w ^ 2 + b * w + 1) ^ (m + 2) =
        (w ^ 2 + b * w + 1) * (w ^ 2 + b * w + 1) ^ (m + 1) from pow_succ' _ _]
      field_simp
    rw [hnum, hwr]
  have hrpow : HasDerivAt (fun w : ℝ ↦ -w ^ (1 / (n : ℝ)))
      ((-1 / (n : ℝ)) * z ^ (1 / (n : ℝ) - 1)) z := by
    have h0 := (Real.hasDerivAt_rpow_const (x := z) (p := 1 / (n : ℝ)) (Or.inl hz.ne')).neg
    exact h0.congr_deriv (by ring)
  have hP : HasDerivAt P ((n : ℝ) * (m : ℝ) * b + (n : ℝ) * b - b - 2 * z) z := by
    dsimp [P]
    have hw1 : HasDerivAt (fun w : ℝ ↦ w) 1 z := hasDerivAt_id z
    have hw2 : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
    exact ((((((hw1.const_mul (n : ℝ)).mul_const (m : ℝ)).mul_const b).const_add
      (2 * (n : ℝ) + 2 * (n : ℝ) * (m : ℝ) - 1)).add (hw1.const_mul ((n : ℝ) * b))).sub
      (hw1.const_mul b)).sub hw2 |>.congr_deriv (by ring)
  have hQ : HasDerivAt Q (2 * z + b) z := by
    dsimp [Q]
    have hw1 : HasDerivAt (fun w : ℝ ↦ w) 1 z := hasDerivAt_id z
    have hw2 : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
    exact ((hw2.add (hw1.const_mul b)).add_const 1).congr_deriv (by ring)
  exact (hasDerivAt_div_pow (m + 1) (hrpow.mul hP) hQ hq).congr_of_eventuallyEq hev.symm

/-- Almkvist–Zeilberger creative telescoping identity for `trinomialZIntegrand` in
`z`-coordinates. -/
theorem trinomialZ_creative_telescoping {n : ℤ} (hn : 0 < n) (m : ℕ) {z : ℝ} (hz : 0 < z)
    {b : ℝ} (hq : z ^ 2 + b * z + 1 ≠ 0) :
    (-2 * (n : ℝ) - 2 * (n : ℝ) * (m : ℝ) + 1) * trinomialZIntegrand n m z b -
        (2 * (m : ℝ) + 3) * (n : ℝ) ^ 2 * b * deriv (trinomialZIntegrand n m z) b -
        (n : ℝ) ^ 2 * (b ^ 2 - 4) * deriv (deriv (trinomialZIntegrand n m z)) b =
      deriv (fun w ↦ trinomialAZCertZ n m w b * trinomialZIntegrand n m w b) z := by
  have hn_ne : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn.ne'
  have hzr1 : (z ^ (1 - 1 / (n : ℝ)))⁻¹ = z ^ (1 / (n : ℝ) - 1) := by
    rw [← Real.rpow_neg hz.le]
    congr 1
    ring
  have hzr2 : z ^ (1 / (n : ℝ)) = z * z ^ (1 / (n : ℝ) - 1) := by
    nth_rw 2 [← Real.rpow_one z]
    rw [← Real.rpow_add hz]
    congr 1
    ring
  let C : ℝ := (1 / (n : ℝ)) * z ^ (1 / (n : ℝ) - 1)
  have hfn : trinomialZIntegrand n m z =
      fun t ↦ C * (1 / ((z ^ 2 + 1) + z * t) ^ (m + 1)) := by
    ext t
    rw [trinomialZIntegrand_def]
    dsimp [C]
    rw [← hzr1, show z ^ 2 + 1 + z * t = z ^ 2 + t * z + 1 by ring,
      one_div, one_div, one_div, mul_inv, mul_inv]
    ring
  have hq' : (z ^ 2 + 1) + z * b ≠ 0 := by
    convert hq using 1
    ring
  have hderiv1 : deriv (trinomialZIntegrand n m z) b =
      C * (-((m + 1 : ℕ) : ℝ) * z / ((z ^ 2 + 1) + z * b) ^ (m + 2)) := by
    rw [hfn, deriv_const_mul_field, deriv_inv_affine_pow _ _ _ hq']
  have hderiv2 : deriv (deriv (trinomialZIntegrand n m z)) b =
      C * (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1) * z ^ 2 /
        ((z ^ 2 + 1) + z * b) ^ (m + 3)) := by
    rw [hfn, deriv_const_mul_field', deriv_const_mul_field, deriv_deriv_inv_affine_pow _ _ _ hq']
  have hval0 : trinomialZIntegrand n m z b = C * (1 / (z ^ 2 + b * z + 1) ^ (m + 1)) := by
    have := congr_fun hfn b
    rw [this, show (z ^ 2 + 1) + z * b = z ^ 2 + b * z + 1 by ring]
  rw [hval0, hderiv1, hderiv2, (hasDerivAt_trinomialAZCertZ_mul hn m hz hq).deriv]
  have heqQ : (z ^ 2 + 1) + z * b = z ^ 2 + b * z + 1 := by ring
  rw [heqQ, hzr2]
  dsimp [C]
  have hlhs := combine_pow_denoms hq m
    ((-2 * (n : ℝ) - 2 * (n : ℝ) * (m : ℝ) + 1) * (1 / (n : ℝ) * z ^ (1 / (n : ℝ) - 1)))
    ((2 * (m : ℝ) + 3) * (n : ℝ) ^ 2 * b * (1 / (n : ℝ) * z ^ (1 / (n : ℝ) - 1)) *
      (-((m + 1 : ℕ) : ℝ) * z))
    ((n : ℝ) ^ 2 * (b ^ 2 - 4) * (1 / (n : ℝ) * z ^ (1 / (n : ℝ) - 1)) *
      (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1) * z ^ 2))
  convert hlhs using 1
  · ring
  · congr 1
    push_cast
    field_simp
    ring

/-- Almkvist–Zeilberger creative telescoping identity for `trinomialIntegrand` in
`x`-coordinates. -/
theorem trinomial_creative_telescoping {n : ℤ} (hn : 0 < n) (m : ℕ) {x : ℝ} (hx : 0 < x)
    {a : ℝ} (hq : x ^ (2 * n) + (n : ℝ) * a * x ^ n + 1 ≠ 0) :
    (-2 * (n : ℝ) - 2 * (n : ℝ) * (m : ℝ) + 1) * trinomialIntegrand n m x a -
        (2 * (m : ℝ) + 3) * (n : ℝ) ^ 2 * a * deriv (trinomialIntegrand n m x) a -
        ((n : ℝ) ^ 2 * a ^ 2 - 4) * deriv (deriv (trinomialIntegrand n m x)) a =
      deriv (fun y ↦ trinomialAZCert n m y a * trinomialIntegrand n m y a) x := by
  have hn_pos : (0 : ℝ) < n := Int.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  let z : ℝ := x ^ (n : ℝ)
  have hz : 0 < z := Real.rpow_pos_of_pos hx (n : ℝ)
  have hzn : z = x ^ n := Real.rpow_intCast x n
  have hz2 : z ^ 2 = x ^ (2 * n) := by
    rw [hzn, mul_comm 2 n, zpow_mul, zpow_two, ← sq]
  have hqZ : z ^ 2 + ((n : ℝ) * a) * z + 1 ≠ 0 := by
    rw [hz2, hzn]
    exact hq
  have hrel : ∀ t : ℝ, trinomialIntegrand n m x t =
      ((n : ℝ) * x ^ ((n : ℝ) - 1)) * trinomialZIntegrand n m z ((n : ℝ) * t) := by
    intro t
    have hrpow : z ^ (1 - 1 / (n : ℝ)) = x ^ ((n : ℝ) - 1) := by
      dsimp [z]
      rw [← Real.rpow_mul hx.le]
      congr 1
      field_simp
    have hxr_ne : x ^ ((n : ℝ) - 1) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
    rw [trinomialIntegrand_def, trinomialZIntegrand_def, hrpow, hz2, hzn]
    field_simp
  have hfn : trinomialIntegrand n m x =
      fun t ↦ ((n : ℝ) * x ^ ((n : ℝ) - 1)) * trinomialZIntegrand n m z ((n : ℝ) * t) :=
    funext hrel
  have hd1 : deriv (trinomialIntegrand n m x) a =
      ((n : ℝ) * x ^ ((n : ℝ) - 1)) *
        ((n : ℝ) * deriv (trinomialZIntegrand n m z) ((n : ℝ) * a)) := by
    rw [hfn, deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul]
  have hd2 : deriv (deriv (trinomialIntegrand n m x)) a =
      ((n : ℝ) * x ^ ((n : ℝ) - 1)) *
        ((n : ℝ) ^ 2 * deriv (deriv (trinomialZIntegrand n m z)) ((n : ℝ) * a)) := by
    have hd1_fn : deriv (trinomialIntegrand n m x) =
        fun t ↦ ((n : ℝ) * x ^ ((n : ℝ) - 1) * (n : ℝ)) *
          deriv (trinomialZIntegrand n m z) ((n : ℝ) * t) := by
      ext t
      rw [hfn, deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul]
      ring
    rw [hd1_fn, deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul]
    ring
  have hcert_ev : (fun y ↦ trinomialAZCertZ n m (y ^ (n : ℝ)) ((n : ℝ) * a) *
        trinomialZIntegrand n m (y ^ (n : ℝ)) ((n : ℝ) * a)) =ᶠ[𝓝 x]
      fun y ↦ trinomialAZCert n m y a * trinomialIntegrand n m y a := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    have hy_pos : 0 < y := mem_Ioi.mp hy
    have hyr : (y ^ (n : ℝ)) ^ (1 - 1 / (n : ℝ)) = y ^ ((n : ℝ) - 1) := by
      rw [← Real.rpow_mul hy_pos.le]
      congr 1
      field_simp
    have hy_div : y ^ (n : ℝ) / y ^ ((n : ℝ) - 1) = y := by
      rw [← Real.rpow_sub hy_pos]
      simp
    have hyn : y ^ (n : ℝ) = y ^ n := Real.rpow_intCast y n
    have hy2n : (y ^ (n : ℝ)) ^ 2 = y ^ (2 * n) := by
      rw [hyn, mul_comm 2 n, zpow_mul, zpow_two, ← sq]
    have hyr_ne : y ^ ((n : ℝ) - 1) ≠ 0 := (Real.rpow_pos_of_pos hy_pos _).ne'
    rw [trinomialAZCertZ_def, trinomialZIntegrand_def, trinomialAZCert_def, trinomialIntegrand_def,
      hyr, hy2n, div_mul_div_comm, div_mul_div_comm, mul_one, mul_one]
    have hstep : -(n : ℝ) * y ^ (n : ℝ) *
          (2 * (n : ℝ) + 2 * (n : ℝ) * (m : ℝ) - 1 +
            (n : ℝ) * y ^ (n : ℝ) * (m : ℝ) * ((n : ℝ) * a) +
            (n : ℝ) * ((n : ℝ) * a) * y ^ (n : ℝ) -
            ((n : ℝ) * a) * y ^ (n : ℝ) - y ^ (2 * n)) /
          ((y ^ (2 * n) + ((n : ℝ) * a) * y ^ (n : ℝ) + 1) *
            ((n : ℝ) * (y ^ (2 * n) + ((n : ℝ) * a) * y ^ (n : ℝ) + 1) ^ (m + 1) *
              y ^ ((n : ℝ) - 1))) =
        -(y ^ (n : ℝ) / y ^ ((n : ℝ) - 1)) *
          (2 * (n : ℝ) + 2 * (n : ℝ) * (m : ℝ) - 1 +
            ((n : ℝ) * (m : ℝ) + (n : ℝ) - 1) * (n : ℝ) * a * y ^ (n : ℝ) - y ^ (2 * n)) /
          ((y ^ (2 * n) + (n : ℝ) * a * y ^ (n : ℝ) + 1) *
            (y ^ (2 * n) + (n : ℝ) * a * y ^ (n : ℝ) + 1) ^ (m + 1)) := by
      field_simp
      ring
    rw [hstep, hy_div, hyn]
  have hchain : HasDerivAt
      (fun y ↦ trinomialAZCertZ n m (y ^ (n : ℝ)) ((n : ℝ) * a) *
        trinomialZIntegrand n m (y ^ (n : ℝ)) ((n : ℝ) * a))
      (deriv (fun w ↦ trinomialAZCertZ n m w ((n : ℝ) * a) *
          trinomialZIntegrand n m w ((n : ℝ) * a)) z *
        ((n : ℝ) * x ^ ((n : ℝ) - 1))) x := by
    have hZ := hasDerivAt_trinomialAZCertZ_mul hn m hz hqZ
    have hpow := Real.hasDerivAt_rpow_const (x := x) (p := (n : ℝ)) (Or.inl hx.ne')
    exact (hZ.comp x hpow).congr_deriv (by rw [← hZ.deriv])
  have hrhs : deriv (fun y ↦ trinomialAZCert n m y a * trinomialIntegrand n m y a) x =
      deriv (fun w ↦ trinomialAZCertZ n m w ((n : ℝ) * a) *
          trinomialZIntegrand n m w ((n : ℝ) * a)) z *
        ((n : ℝ) * x ^ ((n : ℝ) - 1)) :=
    (hchain.congr_of_eventuallyEq hcert_ev.symm).deriv
  have hteleZ := trinomialZ_creative_telescoping hn m hz hqZ
  rw [hrhs, ← hteleZ, hrel a, hd1, hd2]
  ring

/-- At `n = 3`, `m = 0`, `z = 1`, `b = 0` (`0 < 3`, `0 < 1`, `|b| < 2`, and
`z ^ 2 + b * z + 1 = 2 ≠ 0`), replacing `(n : ℝ) ^ 2 * (b ^ 2 - 4)` in
`trinomialZ_creative_telescoping` by `(n : ℝ) ^ 2 * (b ^ 2 - 1)` fails equality with the
derivative of the certificate product. -/
theorem trinomialZ_creative_telescoping_literal_ne :
    (-2 * (3 : ℝ) - 2 * 3 * 0 + 1) * trinomialZIntegrand 3 0 1 0 -
        (2 * 0 + 3) * (3 : ℝ) ^ 2 * 0 * deriv (trinomialZIntegrand 3 0 1) 0 -
        (3 : ℝ) ^ 2 * ((0 : ℝ) ^ 2 - 1) * deriv (deriv (trinomialZIntegrand 3 0 1)) 0 ≠
      deriv (fun w ↦ trinomialAZCertZ 3 0 w 0 * trinomialZIntegrand 3 0 w 0) 1 := by
  have htele := trinomialZ_creative_telescoping (n := 3) (by decide) 0 (z := 1) zero_lt_one
    (b := 0) (by norm_num)
  rw [← htele]
  intro heq
  have hd2_zero : deriv (deriv (trinomialZIntegrand 3 0 1)) 0 = 0 := by
    push_cast at htele heq ⊢
    linarith
  have hfn : trinomialZIntegrand 3 0 1 =
      fun t ↦ (1 / 3 : ℝ) * (1 / ((2 : ℝ) + 1 * t) ^ 1) := by
    ext t
    rw [trinomialZIntegrand_def]
    norm_num
    ring
  have hd2_val : deriv (deriv (trinomialZIntegrand 3 0 1)) 0 = 1 / 12 := by
    rw [hfn, deriv_const_mul_field', deriv_const_mul_field,
      deriv_deriv_inv_affine_pow 2 1 1 (by norm_num)]
    norm_num
  linarith

/-! ### Two-step Maclaurin coefficient recurrences -/

/-- Two-step homogeneous recurrence relation satisfied by `trinomialMaclaurinCoeff n m` for
`0 < n`. -/
theorem trinomialMaclaurinCoeff_recurrence {n : ℤ} (hn : 0 < n) (m l : ℕ) :
    (-(n : ℝ) ^ 2 * (l : ℝ) ^ 2 - 2 * (n : ℝ) ^ 2 * ((m : ℝ) + 1) * (l : ℝ) -
        (2 * (n : ℝ) * (m : ℝ) + 2 * (n : ℝ) - 1)) * trinomialMaclaurinCoeff n m l +
      4 * ((l : ℝ) + 2) * ((l : ℝ) + 1) * trinomialMaclaurinCoeff n m (l + 2) = 0 := by
  have hn_pos : (0 : ℝ) < n := Int.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hn_ge_one : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let u : ℝ := (l : ℝ) / 2 + 1 / (2 * (n : ℝ))
  let v : ℝ := (l : ℝ) / 2 + (m : ℝ) + 1 - 1 / (2 * (n : ℝ))
  have hu_pos : 0 < u := by positivity
  have hv_pos : 0 < v := by
    have hinv_le : 1 / (2 * (n : ℝ)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le two_pos (by linarith)
    dsimp [v]
    linarith [Nat.cast_nonneg (α := ℝ) l, Nat.cast_nonneg (α := ℝ) m]
  rw [trinomialMaclaurinCoeff_eq_of_pos hn m l,
    trinomialMaclaurinCoeff_eq_of_pos hn m (l + 2)]
  have hu_shift : ((l + 2 : ℕ) : ℝ) / 2 + 1 / (2 * (n : ℝ)) = u + 1 := by
    dsimp [u]
    push_cast
    ring
  have hv_shift : ((l + 2 : ℕ) : ℝ) / 2 + (m : ℝ) + 1 - 1 / (2 * (n : ℝ)) = v + 1 := by
    dsimp [v]
    push_cast
    ring
  rw [hu_shift, hv_shift, Real.Gamma_add_one hu_pos.ne', Real.Gamma_add_one hv_pos.ne']
  have hsign : (-1 : ℝ) ^ (l + 2) = (-1 : ℝ) ^ l := by simp [pow_add]
  have hnpow : (n : ℝ) ^ (l + 2) = (n : ℝ) ^ l * (n : ℝ) ^ 2 := pow_add (n : ℝ) l 2
  have hfac : ((l + 2)! : ℝ) = ((l : ℝ) + 2) * ((l : ℝ) + 1) * (l ! : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  have hl_ne : (l ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hl1_ne : (l : ℝ) + 1 ≠ 0 := by positivity
  have hl2_ne : (l : ℝ) + 2 ≠ 0 := by positivity
  rw [hsign, hnpow, hfac]
  change (-(n : ℝ) ^ 2 * (l : ℝ) ^ 2 - 2 * (n : ℝ) ^ 2 * ((m : ℝ) + 1) * (l : ℝ) -
        (2 * (n : ℝ) * (m : ℝ) + 2 * (n : ℝ) - 1)) *
      (1 / (2 * (n : ℝ)) *
        ((-1 : ℝ) ^ l * ((n : ℝ) ^ l * Real.Gamma u * Real.Gamma v / ((l ! : ℝ) * (m ! : ℝ))))) +
    4 * ((l : ℝ) + 2) * ((l : ℝ) + 1) *
      (1 / (2 * (n : ℝ)) *
        ((-1 : ℝ) ^ l *
          ((n : ℝ) ^ l * (n : ℝ) ^ 2 * (u * Real.Gamma u) * (v * Real.Gamma v) /
            (((l : ℝ) + 2) * ((l : ℝ) + 1) * (l ! : ℝ) * (m ! : ℝ))))) = 0
  dsimp [u, v]
  field_simp
  ring

/-- Two-step homogeneous recurrence relation satisfied by `quarticMaclaurinCoeff m`. -/
theorem quarticMaclaurinCoeff_recurrence (m l : ℕ) :
    (-4 * (l : ℝ) ^ 2 + (-8 * (m : ℝ) - 8) * (l : ℝ) - 4 * (m : ℝ) - 3) *
        quarticMaclaurinCoeff m l +
      (4 * (l : ℝ) ^ 2 + 12 * (l : ℝ) + 8) * quarticMaclaurinCoeff m (l + 2) = 0 := by
  have h := trinomialMaclaurinCoeff_recurrence (by decide : (0 : ℤ) < 2) m l
  rw [trinomialMaclaurinCoeff_two, trinomialMaclaurinCoeff_two] at h
  push_cast at h
  linarith

/-- At `m = 0` and `l = 0`, interpreting the shifted recurrence term as the literal product
`quarticMaclaurinCoeff m l * (l + 2)` yields `13 * quarticMaclaurinCoeff 0 0 > 0`, so it does not
vanish. -/
theorem quarticMaclaurinCoeff_literal_mul_ne_zero :
    (-4 * (0 : ℝ) ^ 2 + (-8 * (0 : ℝ) - 8) * 0 - 4 * 0 - 3) * quarticMaclaurinCoeff 0 0 +
      (4 * (0 : ℝ) ^ 2 + 12 * 0 + 8) * (quarticMaclaurinCoeff 0 0 * (0 + 2)) ≠ 0 := by
  have hpos : 0 < quarticMaclaurinCoeff 0 0 := by
    rw [quarticMaclaurinCoeff_eq]
    have hg1 : 0 < Real.Gamma (((0 : ℕ) : ℝ) / 2 + 1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
    have hg2 : 0 < Real.Gamma (((0 : ℕ) : ℝ) + ((0 : ℕ) : ℝ) / 2 + 3 / 4) :=
      Real.Gamma_pos_of_pos (by norm_num)
    positivity
  linarith

end Papers.arxiv_0907_4056

end
