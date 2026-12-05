module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Rezaei Akbarieh, Hossein Motavalli,
   "The Klein-Gordon Equation for the Coulomb Potential in Non-commutative Space",
   arXiv:0911.4929 (v1), https://arxiv.org/abs/0911.4929. Public domain dedication under CC
   Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Moments
public import Papers.arxiv_0911_4929.LaguerreSpectrum
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Radial Integrability, Moments, and Disproofs of Compiled Expectation Formulas

Formalizes exact `L²(0, ∞)` integrability and inverse-power radial moments for both the
Laguerre-profile wavefunctions `paperRadialSol` and the corrected bound-state radial solutions
`correctedRadialSol`, together with disproofs of the compiled Eq. (15) normalization and
`main.tex:209-211` expectation integrands.

## Main declarations

- `Papers.«arxiv-0911.4929».integrableOn_paperRadialSol_sq_mul_rpow`,
  `integral_paperRadialSol_sq`, `integral_paperRadialSol_sq_mul_inv`,
  `integral_paperRadialSol_sq_mul_inv_sq`, `integral_paperRadialSol_sq_mul_inv_cube`,
  `integral_paperRadialSol_sq_mul_inv_four`: exact `(0, ∞)` integrability and moments of
  `paperRadialSol n ℓ (paperNormConst n ℓ E0) ρ ^ 2`.
- `Papers.«arxiv-0911.4929».integrableOn_correctedRadialSol_sq_mul_inv_pow`,
  `integral_correctedRadialSol_sq`, `integral_correctedRadialSol_sq_mul_inv`,
  `integral_correctedRadialSol_sq_mul_inv_cube`,
  `integral_correctedRadialSol_sq_mul_inv_four`: exact `(0, ∞)` integrability, unit `L²`
  normalization, and inverse-power moments of `correctedRadialSol M Z α n ℓ`.
- `Papers.«arxiv-0911.4929».eq15_normalization_disproof`, `eq209_integrand_disproof`,
  `eq210_integrand_disproof`: disproofs of the compiled Eq. (15) normalization and the
  compiled `ρ⁻¹`/`ρ⁻²` integrands at `main.tex:209-211`.

## Source correspondence

- `arXiv:0911.4929v1`, `main.tex` lines 190, 205-212.

## Formalization notes

- In `main.tex:190` (compiled Eq. (15)), `paperNormConst` omits the Jacobian factor from
  `ρ = 2 * r * √(M ^ 2 - E ^ 2)` and inserts `1 / (2 * |E^(0)|)` instead of `√(M ^ 2 - E ^ 2)`,
  so `paperRadialSol n ℓ (paperNormConst n ℓ E0) (2 * r * s)` does not have unit `L²(0, ∞)` norm
  (`eq15_normalization_disproof`).
- In `main.tex:209-211`, the printed left-hand integrands omit a `ρ⁻²` factor (`ρ⁻¹` instead of
  `ρ⁻³` and `ρ⁻²` instead of `ρ⁻⁴`), making both printed integral identities false
  (`eq209_integrand_disproof`, `eq210_integrand_disproof`).

All proved results hold under standard Lean axioms.
-/

public section

namespace Papers.arxiv_0911_4929

open MeasureTheory Set
open scoped Nat

/-! ### Exact Radial Moments for `paperRadialSol` -/

private lemma nat_sub_sub_one_cast {n ℓ : ℕ} (hnl : ℓ + 1 ≤ n) :
    ((n - ℓ - 1 : ℕ) : ℝ) = (n : ℝ) - (ℓ : ℝ) - 1 := by
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring

private lemma paperRadialSol_sq_eq_laguerreFun {n ℓ : ℕ} (hnl : ℓ + 1 ≤ n)
    {E0 : ℝ} (hE0 : E0 ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) :
    paperRadialSol n ℓ (paperNormConst n ℓ E0) ρ ^ 2 =
      (1 / (2 * |E0| * (n : ℝ))) *
        (Real.laguerreFun (2 * (ℓ : ℝ) + 1) (n - ℓ - 1) ρ ^ 2 * ρ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 1 ≤ n)
  have habs : 0 < |E0| := abs_pos.mpr hE0
  have hf1 : ((n - ℓ - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : ((n + ℓ)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf3 : ((2 * ℓ + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsq1 : Real.sqrt (((n + ℓ)! : ℝ) / (2 * |E0| * (n : ℝ) * ((n - ℓ - 1)! : ℝ))) ^ 2 =
      ((n + ℓ)! : ℝ) / (2 * |E0| * (n : ℝ) * ((n - ℓ - 1)! : ℝ)) := Real.sq_sqrt (by positivity)
  have hsq2 : Real.sqrt (((n - ℓ - 1)! : ℝ) / ((n + ℓ)! : ℝ)) ^ 2 =
      ((n - ℓ - 1)! : ℝ) / ((n + ℓ)! : ℝ) := Real.sq_sqrt (by positivity)
  have hsq3 : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt hρ.le
  rw [paperRadialSol_apply, paperNormConst_apply, radialLaguerreProfile_eq_laguerreFun hnl hρ,
    mul_pow, div_pow, mul_pow, mul_pow, mul_pow, hsq1, hsq2, hsq3]
  field_simp [habs.ne', hn0.ne', hf1, hf2, hf3]

private lemma integral_paperRadialSol_sq_mul {n ℓ : ℕ} (hnl : ℓ + 1 ≤ n)
    {E0 : ℝ} (hE0 : E0 ≠ 0) (w : ℝ → ℝ) :
    ∫ ρ in Set.Ioi (0 : ℝ), paperRadialSol n ℓ (paperNormConst n ℓ E0) ρ ^ 2 * w ρ =
      (1 / (2 * |E0| * (n : ℝ))) *
        ∫ ρ in Set.Ioi (0 : ℝ),
          Real.laguerreFun (2 * (ℓ : ℝ) + 1) (n - ℓ - 1) ρ ^ 2 * (ρ * w ρ) := by
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun ρ (hρ : 0 < ρ) ↦ ?_
  rw [paperRadialSol_sq_eq_laguerreFun hnl hE0 hρ]
  ring

private lemma integral_laguerreFun_sq_mul_cancel (α : ℝ) (k m : ℕ) :
    ∫ ρ in Set.Ioi (0 : ℝ), Real.laguerreFun α k ρ ^ 2 * (ρ * (ρ ^ (m + 1))⁻¹) =
      ∫ ρ in Set.Ioi (0 : ℝ), Real.laguerreFun α k ρ ^ 2 * (ρ ^ m)⁻¹ :=
  setIntegral_congr_fun measurableSet_Ioi fun ρ (hρ : 0 < ρ) ↦ by
    rw [show ρ * (ρ ^ (m + 1))⁻¹ = (ρ ^ m)⁻¹ by rw [pow_succ']; field_simp [hρ.ne']]

/-- Weighted `(0, ∞)` integrability of `paperRadialSol n ℓ (paperNormConst n ℓ E0) ρ ^ 2`
against `ρ ^ β` for `-2 * ℓ - 3 < β`. -/
theorem integrableOn_paperRadialSol_sq_mul_rpow {n ℓ : ℕ} (hnl : ℓ + 1 ≤ n)
    {E0 : ℝ} (hE0 : E0 ≠ 0) (β : ℝ) (hβ : -2 * (ℓ : ℝ) - 3 < β) :
    IntegrableOn (fun ρ : ℝ ↦ paperRadialSol n ℓ (paperNormConst n ℓ E0) ρ ^ 2 * ρ ^ β)
      (Set.Ioi 0) := by
  have hint : IntegrableOn (fun ρ : ℝ ↦
      Real.laguerreFun (2 * (ℓ : ℝ) + 1) (n - ℓ - 1) ρ ^ 2 * ρ ^ (β + 1)) (Set.Ioi 0) :=
    Real.integrableOn_laguerreFun_sq_mul_rpow (by linarith) (n - ℓ - 1)
  refine IntegrableOn.congr_fun (hint.const_mul (1 / (2 * |E0| * (n : ℝ))))
    (fun ρ (hρ : 0 < ρ) ↦ ?_) measurableSet_Ioi
  rw [paperRadialSol_sq_eq_laguerreFun hnl hE0 hρ, Real.rpow_add hρ, Real.rpow_one]
  ring

/-- `L²(0, ∞)` integral of `paperRadialSol n ℓ (paperNormConst n ℓ E0)` (`1 / |E0|`). -/
theorem integral_paperRadialSol_sq {n ℓ : ℕ} (hnl : ℓ + 1 ≤ n) {E0 : ℝ} (hE0 : E0 ≠ 0) :
    ∫ ρ in Set.Ioi (0 : ℝ), paperRadialSol n ℓ (paperNormConst n ℓ E0) ρ ^ 2 = 1 / |E0| := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 1 ≤ n)
  have habs : 0 < |E0| := abs_pos.mpr hE0
  have h1 : (fun ρ : ℝ ↦ paperRadialSol n ℓ (paperNormConst n ℓ E0) ρ ^ 2) =
      fun ρ : ℝ ↦ paperRadialSol n ℓ (paperNormConst n ℓ E0) ρ ^ 2 * 1 := by ext ρ; ring
  have h2 : (fun ρ : ℝ ↦ Real.laguerreFun (2 * (ℓ : ℝ) + 1) (n - ℓ - 1) ρ ^ 2 * (ρ * 1)) =
      fun ρ : ℝ ↦ Real.laguerreFun (2 * (ℓ : ℝ) + 1) (n - ℓ - 1) ρ ^ 2 * ρ := by ext ρ; ring
  rw [h1, integral_paperRadialSol_sq_mul hnl hE0 (fun _ ↦ 1), h2,
    Real.integral_laguerreFun_sq_mul_id (by linarith : -1 < 2 * (ℓ : ℝ) + 1) (n - ℓ - 1),
    nat_sub_sub_one_cast hnl,
    show 2 * ((n : ℝ) - (ℓ : ℝ) - 1) + (2 * (ℓ : ℝ) + 1) + 1 = 2 * (n : ℝ) by ring]
  field_simp [habs.ne', hn0.ne']

/-- First inverse moment of `paperRadialSol n ℓ (paperNormConst n ℓ E0) ρ ^ 2` on `(0, ∞)`. -/
theorem integral_paperRadialSol_sq_mul_inv {n ℓ : ℕ} (hnl : ℓ + 1 ≤ n)
    {E0 : ℝ} (hE0 : E0 ≠ 0) :
    ∫ ρ in Set.Ioi (0 : ℝ), paperRadialSol n ℓ (paperNormConst n ℓ E0) ρ ^ 2 * ρ⁻¹ =
      1 / (2 * (n : ℝ) * |E0|) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 1 ≤ n)
  have habs : 0 < |E0| := abs_pos.mpr hE0
  rw [integral_paperRadialSol_sq_mul hnl hE0 (fun ρ ↦ ρ⁻¹)]
  have hcongr :
      ∫ ρ in Set.Ioi (0 : ℝ),
          Real.laguerreFun (2 * (ℓ : ℝ) + 1) (n - ℓ - 1) ρ ^ 2 * (ρ * ρ⁻¹) =
        ∫ ρ in Set.Ioi (0 : ℝ), Real.laguerreFun (2 * (ℓ : ℝ) + 1) (n - ℓ - 1) ρ ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioi fun ρ (hρ : 0 < ρ) ↦ by
      rw [mul_inv_cancel₀ hρ.ne', mul_one]
  rw [hcongr, Real.integral_laguerreFun_sq (by linarith : -1 < 2 * (ℓ : ℝ) + 1) (n - ℓ - 1)]
  field_simp [habs.ne', hn0.ne']

/-- Second inverse moment of `paperRadialSol n ℓ (paperNormConst n ℓ E0) ρ ^ 2` on `(0, ∞)`. -/
theorem integral_paperRadialSol_sq_mul_inv_sq {n ℓ : ℕ} (hnl : ℓ + 1 ≤ n)
    {E0 : ℝ} (hE0 : E0 ≠ 0) :
    ∫ ρ in Set.Ioi (0 : ℝ), paperRadialSol n ℓ (paperNormConst n ℓ E0) ρ ^ 2 * (ρ ^ 2)⁻¹ =
      1 / (2 * (n : ℝ) * |E0| * (2 * (ℓ : ℝ) + 1)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 1 ≤ n)
  have habs : 0 < |E0| := abs_pos.mpr hE0
  rw [integral_paperRadialSol_sq_mul hnl hE0 (fun ρ ↦ (ρ ^ 2)⁻¹),
    integral_laguerreFun_sq_mul_cancel _ _ 1]
  simp only [pow_one]
  rw [Real.integral_laguerreFun_sq_mul_inv (by positivity) (n - ℓ - 1)]
  field_simp [habs.ne', hn0.ne', (by positivity : 2 * (ℓ : ℝ) + 1 ≠ 0)]

/-- Third inverse moment of `paperRadialSol n ℓ (paperNormConst n ℓ E0) ρ ^ 2` on `(0, ∞)` for
`1 ≤ ℓ`, matching the right-hand side of the first `main.tex:209` display. -/
theorem integral_paperRadialSol_sq_mul_inv_cube {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hnl : ℓ + 1 ≤ n)
    {E0 : ℝ} (hE0 : E0 ≠ 0) :
    ∫ ρ in Set.Ioi (0 : ℝ), paperRadialSol n ℓ (paperNormConst n ℓ E0) ρ ^ 2 * (ρ ^ 3)⁻¹ =
      (1 / (2 * |E0|)) * (1 / ((ℓ : ℝ) * (2 * (ℓ : ℝ) + 1) * (2 * (ℓ : ℝ) + 2))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 1 ≤ n)
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have habs : 0 < |E0| := abs_pos.mpr hE0
  rw [integral_paperRadialSol_sq_mul hnl hE0 (fun ρ ↦ (ρ ^ 3)⁻¹),
    integral_laguerreFun_sq_mul_cancel _ _ 2,
    Real.integral_laguerreFun_sq_mul_inv_sq (by linarith) (n - ℓ - 1),
    nat_sub_sub_one_cast hnl]
  field_simp [habs.ne', hn0.ne', hℓ0.ne', (by positivity : 2 * (ℓ : ℝ) + 1 ≠ 0),
    (by positivity : 2 * (ℓ : ℝ) + 2 ≠ 0)]
  ring

private lemma gamma_two_mul_sub_one_div_add_four {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Real.Gamma (2 * (ℓ : ℝ) - 1) / Real.Gamma (2 * (ℓ : ℝ) + 4) =
      1 / ((2 * (ℓ : ℝ) - 1) * (2 * (ℓ : ℝ)) * (2 * (ℓ : ℝ) + 1) *
        (2 * (ℓ : ℝ) + 2) * (2 * (ℓ : ℝ) + 3)) := by
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have h0 : 2 * (ℓ : ℝ) - 1 ≠ 0 := by linarith
  have h1 : 2 * (ℓ : ℝ) ≠ 0 := by linarith
  have h2 : 2 * (ℓ : ℝ) + 1 ≠ 0 := by linarith
  have h3 : 2 * (ℓ : ℝ) + 2 ≠ 0 := by linarith
  have h4 : 2 * (ℓ : ℝ) + 3 ≠ 0 := by linarith
  have hgam : Real.Gamma (2 * (ℓ : ℝ) - 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hg1 := Real.Gamma_add_one h0
  rw [sub_add_cancel] at hg1
  have hg2 : Real.Gamma (2 * (ℓ : ℝ) + 1) = (2 * (ℓ : ℝ)) * Real.Gamma (2 * (ℓ : ℝ)) :=
    Real.Gamma_add_one h1
  have hg3 : Real.Gamma (2 * (ℓ : ℝ) + 2) = (2 * (ℓ : ℝ) + 1) * Real.Gamma (2 * (ℓ : ℝ) + 1) := by
    rw [show 2 * (ℓ : ℝ) + 2 = (2 * (ℓ : ℝ) + 1) + 1 by ring]; exact Real.Gamma_add_one h2
  have hg4 : Real.Gamma (2 * (ℓ : ℝ) + 3) = (2 * (ℓ : ℝ) + 2) * Real.Gamma (2 * (ℓ : ℝ) + 2) := by
    rw [show 2 * (ℓ : ℝ) + 3 = (2 * (ℓ : ℝ) + 2) + 1 by ring]; exact Real.Gamma_add_one h3
  have hg5 : Real.Gamma (2 * (ℓ : ℝ) + 4) = (2 * (ℓ : ℝ) + 3) * Real.Gamma (2 * (ℓ : ℝ) + 3) := by
    rw [show 2 * (ℓ : ℝ) + 4 = (2 * (ℓ : ℝ) + 3) + 1 by ring]; exact Real.Gamma_add_one h4
  rw [hg5, hg4, hg3, hg2, hg1]
  field_simp [hgam, h0, h1, h2, h3, h4]

/-- Fourth inverse moment of `paperRadialSol n ℓ (paperNormConst n ℓ E0) ρ ^ 2` on `(0, ∞)` for
`1 ≤ ℓ`, matching the right-hand side of the second `main.tex:210-211` display. -/
theorem integral_paperRadialSol_sq_mul_inv_four {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hnl : ℓ + 1 ≤ n)
    {E0 : ℝ} (hE0 : E0 ≠ 0) :
    ∫ ρ in Set.Ioi (0 : ℝ), paperRadialSol n ℓ (paperNormConst n ℓ E0) ρ ^ 2 * (ρ ^ 4)⁻¹ =
      (1 / ((n : ℝ) * |E0|)) *
        (Real.Gamma (2 * (ℓ : ℝ) - 1) / Real.Gamma (2 * (ℓ : ℝ) + 4)) *
        (3 * (n : ℝ) ^ 2 - (ℓ : ℝ) * ((ℓ : ℝ) + 1)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 1 ≤ n)
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have habs : 0 < |E0| := abs_pos.mpr hE0
  rw [integral_paperRadialSol_sq_mul hnl hE0 (fun ρ ↦ (ρ ^ 4)⁻¹),
    integral_laguerreFun_sq_mul_cancel _ _ 3,
    Real.integral_laguerreFun_sq_mul_inv_cube (by linarith) (n - ℓ - 1),
    gamma_two_mul_sub_one_div_add_four hℓ, nat_sub_sub_one_cast hnl,
    show 2 * (ℓ : ℝ) + 1 - 2 = 2 * (ℓ : ℝ) - 1 by ring,
    show 2 * (ℓ : ℝ) + 1 - 1 = 2 * (ℓ : ℝ) by ring,
    show 2 * (ℓ : ℝ) + 1 + 1 = 2 * (ℓ : ℝ) + 2 by ring,
    show 2 * (ℓ : ℝ) + 1 + 2 = 2 * (ℓ : ℝ) + 3 by ring]
  field_simp [habs.ne', hn0.ne', (by linarith : 2 * (ℓ : ℝ) - 1 ≠ 0),
    (by linarith : 2 * (ℓ : ℝ) ≠ 0), (by linarith : 2 * (ℓ : ℝ) + 1 ≠ 0),
    (by linarith : 2 * (ℓ : ℝ) + 2 ≠ 0), (by linarith : 2 * (ℓ : ℝ) + 3 ≠ 0)]
  ring

/-! ### Exact Radial Moments for `correctedRadialSol` -/

private lemma sqrt_eff_correctedEnergy_pos {M Zα : ℝ} {n : ℕ} (hM : 0 < M) (hZα : 0 < Zα)
    (hn : 1 ≤ n) : 0 < Real.sqrt (M ^ 2 - correctedEnergy M Zα n ^ 2) := by
  obtain ⟨_, _⟩ := abs_lt.mp (abs_correctedEnergy_lt hM hZα hn)
  exact Real.sqrt_pos.mpr (by nlinarith)

private lemma correctedRadialSol_eq_paperRadialSol {M Z α : ℝ} {n ℓ : ℕ}
    (hM : 0 < M) (hZα : 0 < Z * α) (hnl : ℓ + 1 ≤ n) (r : ℝ) :
    let s := Real.sqrt (M ^ 2 - correctedEnergy M (Z * α) n ^ 2)
    correctedRadialSol M Z α n ℓ r =
      paperRadialSol n ℓ (paperNormConst n ℓ (1 / (2 * s))) ((2 * s) * r) := by
  dsimp only
  have hs_pos : 0 < Real.sqrt (M ^ 2 - correctedEnergy M (Z * α) n ^ 2) :=
    sqrt_eff_correctedEnergy_pos hM hZα (by omega)
  have hconst : correctedNormConst M (Z * α) n ℓ =
      paperNormConst n ℓ (1 / (2 * Real.sqrt (M ^ 2 - correctedEnergy M (Z * α) n ^ 2))) := by
    rw [correctedNormConst_apply, paperNormConst_apply,
      abs_of_pos (by positivity :
        0 < 1 / (2 * Real.sqrt (M ^ 2 - correctedEnergy M (Z * α) n ^ 2)))]
    congr 2
    field_simp [hs_pos.ne']
  rw [correctedRadialSol_apply, hconst]
  congr 1
  ring

/-- Weighted `(0, ∞)` integrability of `correctedRadialSol M Z α n ℓ r ^ 2 * (r ^ k)⁻¹` for
`k ≤ 2 * ℓ + 2`. -/
theorem integrableOn_correctedRadialSol_sq_mul_inv_pow {M Z α : ℝ} {n ℓ : ℕ}
    (hM : 0 < M) (hZα : 0 < Z * α) (hnl : ℓ + 1 ≤ n) (k : ℕ) (hk : k ≤ 2 * ℓ + 2) :
    IntegrableOn (fun r : ℝ ↦ correctedRadialSol M Z α n ℓ r ^ 2 * (r ^ k)⁻¹) (Set.Ioi 0) := by
  set s := Real.sqrt (M ^ 2 - correctedEnergy M (Z * α) n ^ 2)
  have hs_pos : 0 < s := sqrt_eff_correctedEnergy_pos hM hZα (by omega)
  have hE0 : (1 / (2 * s)) ≠ 0 := by positivity
  have hkR : -2 * (ℓ : ℝ) - 3 < -((k : ℕ) : ℝ) := by
    have hk' : (k : ℝ) ≤ 2 * (ℓ : ℝ) + 2 := by exact_mod_cast hk
    linarith
  have hbase : IntegrableOn (fun ρ : ℝ ↦
      paperRadialSol n ℓ (paperNormConst n ℓ (1 / (2 * s))) ρ ^ 2 * ρ ^ (-((k : ℕ) : ℝ)))
      (Set.Ioi 0) := integrableOn_paperRadialSol_sq_mul_rpow hnl hE0 (-((k : ℕ) : ℝ)) hkR
  have hcomp : IntegrableOn (fun r : ℝ ↦
      paperRadialSol n ℓ (paperNormConst n ℓ (1 / (2 * s))) ((2 * s) * r) ^ 2 *
        ((2 * s) * r) ^ (-((k : ℕ) : ℝ))) (Set.Ioi 0) := by
    refine (integrableOn_Ioi_comp_mul_left_iff (fun ρ : ℝ ↦
      paperRadialSol n ℓ (paperNormConst n ℓ (1 / (2 * s))) ρ ^ 2 * ρ ^ (-((k : ℕ) : ℝ)))
      0 (by positivity : 0 < 2 * s)).mpr ?_
    simpa only [mul_zero] using hbase
  refine IntegrableOn.congr_fun (hcomp.const_mul ((2 * s) ^ k))
    (fun r (hr : 0 < r) ↦ ?_) measurableSet_Ioi
  rw [correctedRadialSol_eq_paperRadialSol hM hZα hnl r,
    Real.rpow_neg (mul_pos (by positivity : 0 < 2 * s) hr).le, Real.rpow_natCast]
  have hs0 : (2 * s) ^ k ≠ 0 := by positivity
  dsimp only [s] at hs0 ⊢
  rw [mul_pow (2 * Real.sqrt (M ^ 2 - correctedEnergy M (Z * α) n ^ 2)) r k]
  field_simp [hs0, hr.ne']

private lemma integral_correctedRadialSol_sq_mul_inv_pow_eq {M Z α : ℝ} {n ℓ : ℕ}
    (hM : 0 < M) (hZα : 0 < Z * α) (hnl : ℓ + 1 ≤ n) (k : ℕ) :
    ∫ r in Set.Ioi (0 : ℝ), correctedRadialSol M Z α n ℓ r ^ 2 * (r ^ k)⁻¹ =
      (2 * Real.sqrt (M ^ 2 - correctedEnergy M (Z * α) n ^ 2)) ^ k *
        (2 * Real.sqrt (M ^ 2 - correctedEnergy M (Z * α) n ^ 2))⁻¹ *
        ∫ ρ in Set.Ioi (0 : ℝ),
          paperRadialSol n ℓ
            (paperNormConst n ℓ (1 / (2 * Real.sqrt (M ^ 2 - correctedEnergy M (Z * α) n ^ 2))))
            ρ ^ 2 * (ρ ^ k)⁻¹ := by
  have hs_pos : 0 < Real.sqrt (M ^ 2 - correctedEnergy M (Z * α) n ^ 2) :=
    sqrt_eff_correctedEnergy_pos hM hZα (by omega)
  have hcongr :
      ∫ r in Set.Ioi (0 : ℝ), correctedRadialSol M Z α n ℓ r ^ 2 * (r ^ k)⁻¹ =
        (2 * Real.sqrt (M ^ 2 - correctedEnergy M (Z * α) n ^ 2)) ^ k *
          ∫ r in Set.Ioi (0 : ℝ),
            paperRadialSol n ℓ
              (paperNormConst n ℓ
                (1 / (2 * Real.sqrt (M ^ 2 - correctedEnergy M (Z * α) n ^ 2))))
              ((2 * Real.sqrt (M ^ 2 - correctedEnergy M (Z * α) n ^ 2)) * r) ^ 2 *
              (((2 * Real.sqrt (M ^ 2 - correctedEnergy M (Z * α) n ^ 2)) * r) ^ k)⁻¹ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    rw [correctedRadialSol_eq_paperRadialSol hM hZα hnl r,
      mul_pow (2 * Real.sqrt (M ^ 2 - correctedEnergy M (Z * α) n ^ 2)) r k]
    have hs0 : (2 * Real.sqrt (M ^ 2 - correctedEnergy M (Z * α) n ^ 2)) ^ k ≠ 0 := by positivity
    field_simp [hs0, hr.ne']
  rw [hcongr, MeasureTheory.integral_comp_mul_left_Ioi
    (fun ρ : ℝ ↦
      paperRadialSol n ℓ
        (paperNormConst n ℓ (1 / (2 * Real.sqrt (M ^ 2 - correctedEnergy M (Z * α) n ^ 2))))
        ρ ^ 2 * (ρ ^ k)⁻¹)
    0 (by positivity : 0 < 2 * Real.sqrt (M ^ 2 - correctedEnergy M (Z * α) n ^ 2)),
    mul_zero, smul_eq_mul, mul_assoc]

/-- Unit `L²(0, ∞)` normalization of `correctedRadialSol M Z α n ℓ`. -/
theorem integral_correctedRadialSol_sq {M Z α : ℝ} {n ℓ : ℕ}
    (hM : 0 < M) (hZα : 0 < Z * α) (hnl : ℓ + 1 ≤ n) :
    ∫ r in Set.Ioi (0 : ℝ), correctedRadialSol M Z α n ℓ r ^ 2 = 1 := by
  rw [show (∫ r in Set.Ioi (0 : ℝ), correctedRadialSol M Z α n ℓ r ^ 2) =
      ∫ r in Set.Ioi (0 : ℝ), correctedRadialSol M Z α n ℓ r ^ 2 * (r ^ 0)⁻¹ by simp]
  rw [integral_correctedRadialSol_sq_mul_inv_pow_eq hM hZα hnl 0]
  set s := Real.sqrt (M ^ 2 - correctedEnergy M (Z * α) n ^ 2)
  have hs_pos : 0 < s := sqrt_eff_correctedEnergy_pos hM hZα (by omega)
  have hE0 : (1 / (2 * s)) ≠ 0 := by positivity
  simp only [pow_zero, inv_one, mul_one, one_mul]
  rw [integral_paperRadialSol_sq hnl hE0, abs_of_pos (by positivity : 0 < 1 / (2 * s))]
  field_simp [hs_pos.ne']

/-- Exact `r⁻¹` expectation value for `correctedRadialSol M Z α n ℓ` on `(0, ∞)`. -/
theorem integral_correctedRadialSol_sq_mul_inv {M Z α : ℝ} {n ℓ : ℕ}
    (hM : 0 < M) (hZα : 0 < Z * α) (hnl : ℓ + 1 ≤ n) :
    ∫ r in Set.Ioi (0 : ℝ), correctedRadialSol M Z α n ℓ r ^ 2 * r⁻¹ =
      Real.sqrt (M ^ 2 - correctedEnergy M (Z * α) n ^ 2) / (n : ℝ) := by
  rw [show (∫ r in Set.Ioi (0 : ℝ), correctedRadialSol M Z α n ℓ r ^ 2 * r⁻¹) =
      ∫ r in Set.Ioi (0 : ℝ), correctedRadialSol M Z α n ℓ r ^ 2 * (r ^ 1)⁻¹ by simp]
  rw [integral_correctedRadialSol_sq_mul_inv_pow_eq hM hZα hnl 1]
  set s := Real.sqrt (M ^ 2 - correctedEnergy M (Z * α) n ^ 2)
  have hs_pos : 0 < s := sqrt_eff_correctedEnergy_pos hM hZα (by omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 1 ≤ n)
  have hE0 : (1 / (2 * s)) ≠ 0 := by positivity
  simp only [pow_one]
  rw [integral_paperRadialSol_sq_mul_inv hnl hE0, abs_of_pos (by positivity : 0 < 1 / (2 * s))]
  field_simp [hs_pos.ne', hn0.ne']

/-- Exact `r⁻³` expectation value for `correctedRadialSol M Z α n ℓ` on `(0, ∞)` (`1 ≤ ℓ`). -/
theorem integral_correctedRadialSol_sq_mul_inv_cube {M Z α : ℝ} {n ℓ : ℕ}
    (hM : 0 < M) (hZα : 0 < Z * α) (hℓ : 1 ≤ ℓ) (hnl : ℓ + 1 ≤ n) :
    ∫ r in Set.Ioi (0 : ℝ), correctedRadialSol M Z α n ℓ r ^ 2 * (r ^ 3)⁻¹ =
      2 * Real.sqrt (M ^ 2 - correctedEnergy M (Z * α) n ^ 2) ^ 3 /
        ((ℓ : ℝ) * ((ℓ : ℝ) + 1) * (2 * (ℓ : ℝ) + 1)) := by
  rw [integral_correctedRadialSol_sq_mul_inv_pow_eq hM hZα hnl 3]
  set s := Real.sqrt (M ^ 2 - correctedEnergy M (Z * α) n ^ 2)
  have hs_pos : 0 < s := sqrt_eff_correctedEnergy_pos hM hZα (by omega)
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hE0 : (1 / (2 * s)) ≠ 0 := by positivity
  rw [integral_paperRadialSol_sq_mul_inv_cube hℓ hnl hE0,
    abs_of_pos (by positivity : 0 < 1 / (2 * s))]
  field_simp [hs_pos.ne', hℓ0.ne', (by positivity : (ℓ : ℝ) + 1 ≠ 0),
    (by positivity : 2 * (ℓ : ℝ) + 1 ≠ 0), (by positivity : 2 * (ℓ : ℝ) + 2 ≠ 0)]

/-- Exact `r⁻⁴` expectation value for `correctedRadialSol M Z α n ℓ` on `(0, ∞)` (`1 ≤ ℓ`). -/
theorem integral_correctedRadialSol_sq_mul_inv_four {M Z α : ℝ} {n ℓ : ℕ}
    (hM : 0 < M) (hZα : 0 < Z * α) (hℓ : 1 ≤ ℓ) (hnl : ℓ + 1 ≤ n) :
    ∫ r in Set.Ioi (0 : ℝ), correctedRadialSol M Z α n ℓ r ^ 2 * (r ^ 4)⁻¹ =
      4 * (M ^ 2 - correctedEnergy M (Z * α) n ^ 2) ^ 2 *
          (3 * (n : ℝ) ^ 2 - (ℓ : ℝ) * ((ℓ : ℝ) + 1)) /
        ((n : ℝ) * (ℓ : ℝ) * ((ℓ : ℝ) + 1) * (2 * (ℓ : ℝ) + 1) *
          (2 * (ℓ : ℝ) - 1) * (2 * (ℓ : ℝ) + 3)) := by
  rw [integral_correctedRadialSol_sq_mul_inv_pow_eq hM hZα hnl 4]
  set s := Real.sqrt (M ^ 2 - correctedEnergy M (Z * α) n ^ 2)
  have hs_pos : 0 < s := sqrt_eff_correctedEnergy_pos hM hZα (by omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 1 ≤ n)
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hE0 : (1 / (2 * s)) ≠ 0 := by positivity
  have hs_sq : s ^ 2 = M ^ 2 - correctedEnergy M (Z * α) n ^ 2 := by
    obtain ⟨_, _⟩ := abs_lt.mp (abs_correctedEnergy_lt hM hZα (by omega : 1 ≤ n))
    exact Real.sq_sqrt (by nlinarith)
  rw [integral_paperRadialSol_sq_mul_inv_four hℓ hnl hE0,
    gamma_two_mul_sub_one_div_add_four hℓ, abs_of_pos (by positivity : 0 < 1 / (2 * s)),
    show (M ^ 2 - correctedEnergy M (Z * α) n ^ 2) ^ 2 = s ^ 4 by rw [← hs_sq]; ring]
  field_simp [hs_pos.ne', hn0.ne', (by linarith : 2 * (ℓ : ℝ) - 1 ≠ 0),
    (by linarith : (ℓ : ℝ) ≠ 0), (by linarith : (ℓ : ℝ) + 1 ≠ 0),
    (by linarith : 2 * (ℓ : ℝ) + 1 ≠ 0), (by linarith : 2 * (ℓ : ℝ) + 2 ≠ 0),
    (by linarith : 2 * (ℓ : ℝ) + 3 ≠ 0)]
  ring

/-! ### Disproofs of Compiled Eq. (15) Normalization and `main.tex:209-211` Integrands -/

/-- Disproof of the compiled Eq. (15) normalization `paperNormConst` under the physical change
of variables `ρ = 2 * r * √(M² - E_n²)`. -/
theorem eq15_normalization_disproof :
    ¬ (∀ (M Z α : ℝ) (n ℓ : ℕ), 0 < M → 0 < Z * α → ℓ + 1 ≤ n →
      let E0 := correctedEnergy M (Z * α) n
      let N := paperNormConst n ℓ E0
      let s := Real.sqrt (M ^ 2 - E0 ^ 2)
      E0 ≠ 0 →
      ∫ r in Set.Ioi (0 : ℝ), paperRadialSol n ℓ N (2 * r * s) ^ 2 = 1) := by
  intro hall
  have hE : correctedEnergy 1 ((1 / 2 : ℝ) * 1) 1 = 3 / 5 := by
    rw [correctedEnergy_apply]; norm_num
  have hE_ne : correctedEnergy 1 ((1 / 2 : ℝ) * 1) 1 ≠ 0 := by rw [hE]; norm_num
  have hw := hall 1 (1 / 2) 1 1 0 (by norm_num) (by norm_num) (by norm_num) hE_ne
  rw [hE,
    show Real.sqrt (1 ^ 2 - (3 / 5 : ℝ) ^ 2) = 4 / 5 by
      rw [show (1 : ℝ) ^ 2 - (3 / 5 : ℝ) ^ 2 = (4 / 5 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]] at hw
  have heq : (fun r : ℝ ↦ paperRadialSol 1 0 (paperNormConst 1 0 (3 / 5)) (2 * r * (4 / 5)) ^ 2) =
      fun r : ℝ ↦ paperRadialSol 1 0 (paperNormConst 1 0 (3 / 5)) ((8 / 5 : ℝ) * r) ^ 2 := by
    ext r; ring_nf
  rw [heq, MeasureTheory.integral_comp_mul_left_Ioi
    (fun ρ : ℝ ↦ paperRadialSol 1 0 (paperNormConst 1 0 (3 / 5)) ρ ^ 2) 0 (by norm_num),
    mul_zero, smul_eq_mul,
    integral_paperRadialSol_sq (by norm_num : 0 + 1 ≤ 1) (by norm_num : (3 / 5 : ℝ) ≠ 0)] at hw
  norm_num at hw

/-- Disproof of the first `main.tex:209` display, whose printed integrand uses `ρ⁻¹` instead of
`ρ⁻³`. -/
theorem eq209_integrand_disproof :
    ¬ (∀ (n ℓ : ℕ) (E0 : ℝ), 1 ≤ ℓ → ℓ + 1 ≤ n → E0 ≠ 0 →
      ∫ ρ in Set.Ioi (0 : ℝ), paperRadialSol n ℓ (paperNormConst n ℓ E0) ρ ^ 2 * ρ⁻¹ =
        (1 / (2 * |E0|)) * (1 / ((ℓ : ℝ) * (2 * (ℓ : ℝ) + 1) * (2 * (ℓ : ℝ) + 2)))) := by
  intro hall
  have hw := hall 2 1 1 (by norm_num) (by norm_num) (by norm_num)
  rw [integral_paperRadialSol_sq_mul_inv (by norm_num : 1 + 1 ≤ 2) (by norm_num : (1 : ℝ) ≠ 0)]
    at hw
  norm_num at hw

/-- Disproof of the second `main.tex:210-211` display, whose printed integrand uses `ρ⁻²` instead
of `ρ⁻⁴`. -/
theorem eq210_integrand_disproof :
    ¬ (∀ (n ℓ : ℕ) (E0 : ℝ), 1 ≤ ℓ → ℓ + 1 ≤ n → E0 ≠ 0 →
      ∫ ρ in Set.Ioi (0 : ℝ), paperRadialSol n ℓ (paperNormConst n ℓ E0) ρ ^ 2 * (ρ ^ 2)⁻¹ =
        (1 / ((n : ℝ) * |E0|)) *
          (Real.Gamma (2 * (ℓ : ℝ) - 1) / Real.Gamma (2 * (ℓ : ℝ) + 4)) *
          (3 * (n : ℝ) ^ 2 - (ℓ : ℝ) * ((ℓ : ℝ) + 1))) := by
  intro hall
  have hw := hall 2 1 1 (by norm_num) (by norm_num) (by norm_num)
  rw [integral_paperRadialSol_sq_mul_inv_sq (by norm_num : 1 + 1 ≤ 2) (by norm_num : (1 : ℝ) ≠ 0),
    gamma_two_mul_sub_one_div_add_four (by norm_num : 1 ≤ 1)] at hw
  norm_num at hw

end Papers.arxiv_0911_4929
