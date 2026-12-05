module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Harremoës, "Maximum Entropy on
   Compact Groups", arXiv:0901.0015 (2009-03-29 revision), https://arxiv.org/abs/0901.0015, DOI:
   https://doi.org/10.3390/e11020222. Original paper copyright (c) 2009 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0901_0015.Haar

import Mathlib.Analysis.LConvolution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Convolution of Fourier Densities on `SO(2)` (Section 5 Example)

Formalization of Example 14 (`compgr6.tex:630-667`) of Peter Harremoës, "Maximum Entropy on
Compact Groups" (`arXiv:0901.0015`, staged 2009-03-29 revision): convolution of trigonometric
Fourier densities on `SO(2)`, multiplicative convolution of `fourierProbMeasure`, explicit `n`-fold
convolution powers, strict sub-unit contraction `|a_{k+1} / 2| < 1` of every Fourier mode for
nonnegative densities, and exponential decay of every mode.

## Main declarations

- `summable_fourier_mul_half`: absolute summability of `a (n + 1) * b (n + 1) / 2`.
- `fourierDensity_conv_eq`: circular convolution integral identity for Fourier densities.
- `fourierDensity_conv_nonneg`: nonnegativity of the convolved Fourier density.
- `fourierProbMeasure_mconv`: `fourierProbMeasure a φ ∗ₘ fourierProbMeasure b ψ` equals
  `fourierProbMeasure (fun k ↦ a k * b k / 2) (fun k ↦ φ k + ψ k)`.
- `summable_fourierPow`, `fourierDensity_pow_nonneg`, `mconvPow_fourierProbMeasure`,
  `fourierPowCoeff_eq_div_pow`: exact formula for `mconvPow (fourierProbMeasure a φ) n`
  (`1 ≤ n`) with coefficients `(a k / 2) ^ n * 2 = a k ^ n / 2 ^ (n - 1)` and phases `n * φ k`.
- `abs_fourierCoeff_div_two_lt_one`, `abs_fourierPowCoeff_eq`, `tendsto_fourierPowCoeff_zero`,
  `exists_lt_one_abs_fourierDensity_mconvPow_sub_one_le`, `tendsto_fourierDensity_mconvPow_one`:
  strict bound `|a (k + 1) / 2| < 1`, geometric decay of every Fourier mode, and uniform
  exponential convergence of the convolution-power density to `1`.

## Source correspondence

- `compgr6.tex:630-667` (Example 14): all declarations above.
-/

public section

namespace Papers.arxiv_0901_0015

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### 1. Summability and Convolution Integral of Fourier Densities (`compgr6.tex:637-659`) -/

section FourierDensityConvolution

/-- Product Fourier coefficients `a (n + 1) * b (n + 1) / 2` remain absolutely summable. -/
theorem summable_fourier_mul_half {a b : ℕ → ℝ}
    (ha : Summable fun n : ℕ ↦ |a (n + 1)|) (hb : Summable fun n : ℕ ↦ |b (n + 1)|) :
    Summable fun n : ℕ ↦ |a (n + 1) * b (n + 1) / 2| := by
  let B : ℝ := ∑' m : ℕ, |b (m + 1)|
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) (ha.mul_right (B / 2))
  have hb_le : |b (n + 1)| ≤ B := hb.le_tsum n fun m _ ↦ abs_nonneg _
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc |a (n + 1)| * |b (n + 1)| / 2
      ≤ |a (n + 1)| * B / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb_le (abs_nonneg _)) (by norm_num)
    _ = |a (n + 1)| * (B / 2) := by ring

private lemma abs_fourier_cos_term_le (a : ℕ → ℝ) (θ : ℕ → ℝ → ℝ) (n : ℕ) (y : ℝ) :
    ‖a (n + 1) * Real.cos (θ n y)‖ ≤ |a (n + 1)| := by
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

private lemma summable_fourier_cos_terms {a : ℕ → ℝ} (ha : Summable fun n : ℕ ↦ |a (n + 1)|)
    (θ : ℕ → ℝ → ℝ) (y : ℝ) : Summable fun n : ℕ ↦ a (n + 1) * Real.cos (θ n y) :=
  ha.of_norm_bounded (abs_fourier_cos_term_le a θ · y)

private lemma intervalIntegral_cos_int_mul_add (k : ℤ) (hk : k ≠ 0) (c : ℝ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos ((k : ℝ) * x + c) = 0 := by
  have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t ↦ Real.sin ((k : ℝ) * t + c) / (k : ℝ))
        (Real.cos ((k : ℝ) * x + c)) x := fun x _ ↦ by
    have hlin : HasDerivAt (fun t ↦ (k : ℝ) * t + c) (k : ℝ) x := by
      simpa using ((hasDerivAt_id x).const_mul (k : ℝ)).add_const c
    simpa only [Function.comp_def, show Real.cos ((k : ℝ) * x + c) * (k : ℝ) / (k : ℝ) =
      Real.cos ((k : ℝ) * x + c) by field_simp [hk']] using
      ((Real.hasDerivAt_sin ((k : ℝ) * x + c)).comp x hlin).div_const (k : ℝ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun x : ℝ ↦ Real.cos ((k : ℝ) * x + c)).intervalIntegrable _ _)]
  simp [show Real.sin ((k : ℝ) * (2 * Real.pi) + c) = Real.sin c by simp [add_comm]]

private lemma intervalIntegral_tsum_fourier {a : ℕ → ℝ} (ha : Summable fun n : ℕ ↦ |a (n + 1)|)
    {g : ℕ → ℝ → ℝ} (M : ℝ) (hgc : ∀ n, Continuous (g n)) (hgb : ∀ n x, |g n x| ≤ M) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), (∑' n : ℕ, a (n + 1) * g n x) =
      ∑' n : ℕ, a (n + 1) * ∫ x in (0 : ℝ)..(2 * Real.pi), g n x := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  simp_rw [intervalIntegral.integral_of_le h2pi]
  have hint : ∀ n : ℕ, Integrable (fun x ↦ a (n + 1) * g n x)
      (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    fun n ↦ (continuous_const.mul (hgc n)).integrableOn_Ioc
  have hsum : Summable fun n : ℕ ↦ ∫ x in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖a (n + 1) * g n x‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (ha.mul_left (2 * Real.pi * M))
    calc ∫ x in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖a (n + 1) * g n x‖
        ≤ ∫ _ in Set.Ioc (0 : ℝ) (2 * Real.pi), |a (n + 1)| * M :=
          integral_mono (hint n).norm (integrableOn_const (hs := measure_Ioc_lt_top.ne))
            fun x ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul_of_nonneg_left (hgb n x) (abs_nonneg _)
      _ = 2 * Real.pi * M * |a (n + 1)| := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le h2pi, sub_zero, smul_eq_mul]; ring
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hint hsum]
  exact tsum_congr fun n ↦ integral_const_mul _ _

private lemma intervalIntegral_cos_sub_mul_cos_diag (n : ℕ) (α β : ℝ) :
    ∫ y in (0 : ℝ)..(2 * Real.pi),
        Real.cos ((n + 1 : ℝ) * (α - y)) * Real.cos ((n + 1 : ℝ) * (y + β)) =
      Real.pi * Real.cos ((n + 1 : ℝ) * (α + β)) := by
  let C : ℝ := (n + 1 : ℝ) * (α + β)
  let F : ℝ → ℝ := fun u ↦ Real.cos (C - (n + 1 : ℝ) * u) * Real.cos ((n + 1 : ℝ) * u)
  have hF_per : Function.Periodic F (2 * Real.pi) := fun u ↦ by
    have h1 : C - (n + 1 : ℝ) * (u + 2 * Real.pi) =
        (C - (n + 1 : ℝ) * u) + ((-(n + 1 : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    have h2 : (n + 1 : ℝ) * (u + 2 * Real.pi) =
        (n + 1 : ℝ) * u + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    dsimp only [F]
    rw [h1, h2, (Real.cos_periodic.int_mul (-(n + 1 : ℤ))) _, (Real.cos_periodic.nat_mul _) _]
  have hshift : (fun y : ℝ ↦ Real.cos ((n + 1 : ℝ) * (α - y)) * Real.cos ((n + 1 : ℝ) * (y + β))) =
      fun y ↦ F (y + β) := by
    ext y; dsimp only [F, C]; congr 2; ring
  rw [hshift, intervalIntegral.integral_comp_add_right F β, zero_add,
    add_comm (2 * Real.pi) β, hF_per.intervalIntegral_add_eq β 0, zero_add]
  have hF_split : F = fun u ↦
      Real.cos C * Real.cos ((n + 1 : ℝ) * u) ^ 2 +
        Real.sin C * (Real.sin ((n + 1 : ℝ) * u) * Real.cos ((n + 1 : ℝ) * u)) := by
    ext u; dsimp only [F]; rw [Real.cos_sub]; ring
  have hc1 : Continuous fun u : ℝ ↦ Real.cos C * Real.cos ((n + 1 : ℝ) * u) ^ 2 := by fun_prop
  have hc2 : Continuous fun u : ℝ ↦
      Real.sin C * (Real.sin ((n + 1 : ℝ) * u) * Real.cos ((n + 1 : ℝ) * u)) := by fun_prop
  have hn0 : (n + 1 : ℝ) ≠ 0 := by positivity
  have hsin_cos : ∫ u in (0 : ℝ)..(2 * Real.pi),
      Real.sin ((n + 1 : ℝ) * u) * Real.cos ((n + 1 : ℝ) * u) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left
      (fun t ↦ Real.sin t * Real.cos t) hn0, mul_zero, integral_sin_mul_cos₁]
    have hsin2pi : Real.sin ((n + 1 : ℝ) * (2 * Real.pi)) = 0 := by
      simpa [show (n + 1 : ℝ) * (2 * Real.pi) = ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) by
        push_cast; ring] using (Real.sin_periodic.nat_mul (n + 1)) 0
    simp [hsin2pi]
  have hcos_sq : ∫ u in (0 : ℝ)..(2 * Real.pi), Real.cos ((n + 1 : ℝ) * u) ^ 2 = Real.pi := by
    rw [intervalIntegral.integral_comp_mul_left (fun t ↦ Real.cos t ^ 2) hn0,
      mul_zero, integral_cos_sq]
    have hsin2pi : Real.sin ((n + 1 : ℝ) * (2 * Real.pi)) = 0 := by
      simpa [show (n + 1 : ℝ) * (2 * Real.pi) = ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) by
        push_cast; ring] using (Real.sin_periodic.nat_mul (n + 1)) 0
    simp only [hsin2pi, Real.sin_zero, mul_zero, sub_zero, zero_add, smul_eq_mul]
    field_simp [hn0]
  rw [hF_split, intervalIntegral.integral_add (hc1.intervalIntegrable _ _)
      (hc2.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hsin_cos, hcos_sq, mul_zero, add_zero, mul_comm]

private lemma intervalIntegral_cos_sub_mul_cos (m n : ℕ) (α β : ℝ) :
    ∫ y in (0 : ℝ)..(2 * Real.pi),
        Real.cos ((m + 1 : ℝ) * (α - y)) * Real.cos ((n + 1 : ℝ) * (y + β)) =
      if m = n then Real.pi * Real.cos ((n + 1 : ℝ) * (α + β)) else 0 := by
  split_ifs with hmn
  · subst hmn; exact intervalIntegral_cos_sub_mul_cos_diag m α β
  · let A : ℝ → ℝ := fun y ↦ (m + 1 : ℝ) * (α - y)
    let B : ℝ → ℝ := fun y ↦ (n + 1 : ℝ) * (y + β)
    have hsplit : (fun y ↦ Real.cos (A y) * Real.cos (B y)) =
        fun y ↦ (1 / 2 : ℝ) * Real.cos (A y - B y) + (1 / 2 : ℝ) * Real.cos (A y + B y) := by
      ext y; linarith [Real.two_mul_cos_mul_cos (A y) (B y)]
    have hc1 : Continuous fun y ↦ (1 / 2 : ℝ) * Real.cos (A y - B y) := by fun_prop
    have hc2 : Continuous fun y ↦ (1 / 2 : ℝ) * Real.cos (A y + B y) := by fun_prop
    have hsub : ∫ y in (0 : ℝ)..(2 * Real.pi), Real.cos (A y - B y) = 0 := by
      have hk : ∀ y : ℝ, A y - B y = ((-(m : ℤ) - n - 2 : ℤ) : ℝ) * y +
          ((m + 1 : ℝ) * α - (n + 1 : ℝ) * β) := fun y ↦ by
        dsimp [A, B]; push_cast; ring
      simp_rw [hk]
      exact intervalIntegral_cos_int_mul_add (-(m : ℤ) - n - 2) (by omega) _
    have hadd : ∫ y in (0 : ℝ)..(2 * Real.pi), Real.cos (A y + B y) = 0 := by
      have hk : ∀ y : ℝ, A y + B y = (((n : ℤ) - m : ℤ) : ℝ) * y +
          ((m + 1 : ℝ) * α + (n + 1 : ℝ) * β) := fun y ↦ by
        dsimp [A, B]; simp only [Int.cast_sub, Int.cast_natCast]; ring
      simp_rw [hk]
      exact intervalIntegral_cos_int_mul_add ((n : ℤ) - m) (by omega) _
    rw [hsplit, intervalIntegral.integral_add (hc1.intervalIntegrable _ _)
        (hc2.intervalIntegrable _ _)]
    simp [intervalIntegral.integral_const_mul, hsub, hadd]

/-- **Convolution of Fourier densities (`compgr6.tex:640-659`)**:
`(2π)⁻¹ ∫₀^{2π} f(x - y) g(y) dy` has Fourier coefficients `a k * b k / 2` and phases
`φ k + ψ k`. -/
theorem fourierDensity_conv_eq (a φ b ψ : ℕ → ℝ)
    (ha : Summable fun n : ℕ ↦ |a (n + 1)|) (hb : Summable fun n : ℕ ↦ |b (n + 1)|)
    (x : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ y in (0 : ℝ)..(2 * Real.pi),
        fourierDensity a φ (x - y) * fourierDensity b ψ y =
      fourierDensity (fun k ↦ a k * b k / 2) (fun k ↦ φ k + ψ k) x := by
  let θa : ℕ → ℝ → ℝ := fun k t ↦ (k + 1 : ℝ) * (x - t + φ (k + 1))
  let θb : ℕ → ℝ → ℝ := fun k t ↦ (k + 1 : ℝ) * (t + ψ (k + 1))
  let g : ℝ → ℝ := fun y ↦ ∑' m : ℕ, a (m + 1) * Real.cos (θa m y)
  let h : ℝ → ℝ := fun y ↦ ∑' n : ℕ, b (n + 1) * Real.cos (θb n y)
  let Sa : ℝ := ∑' m : ℕ, |a (m + 1)|
  have hg_cont : Continuous g :=
    continuous_tsum (fun _ ↦ by fun_prop) ha (abs_fourier_cos_term_le a θa)
  have hh_cont : Continuous h :=
    continuous_tsum (fun _ ↦ by fun_prop) hb (abs_fourier_cos_term_le b θb)
  have hg_bd : ∀ y : ℝ, |g y| ≤ Sa := fun y ↦ by
    have hs := summable_fourier_cos_terms ha θa y
    exact (norm_tsum_le_tsum_norm hs.norm).trans
      (hs.norm.tsum_le_tsum (abs_fourier_cos_term_le a θa · y) ha)
  have hg_int : ∫ y in (0 : ℝ)..(2 * Real.pi), g y = 0 := by
    have hg0 : ∀ m : ℕ, ∫ y in (0 : ℝ)..(2 * Real.pi), Real.cos (θa m y) = 0 := fun m ↦ by
      have hk : ∀ y : ℝ, θa m y = ((-(m + 1 : ℤ) : ℤ) : ℝ) * y +
          (m + 1 : ℝ) * (x + φ (m + 1)) := fun y ↦ by dsimp [θa]; push_cast; ring
      simp_rw [hk]
      exact intervalIntegral_cos_int_mul_add (-(m + 1 : ℤ)) (by omega) _
    rw [show g = fun y ↦ ∑' m : ℕ, a (m + 1) * Real.cos (θa m y) from rfl,
      intervalIntegral_tsum_fourier ha 1 (fun _ ↦ by fun_prop) fun _ _ ↦ Real.abs_cos_le_one _]
    simp_rw [hg0, mul_zero, tsum_zero]
  have hh_int : ∫ y in (0 : ℝ)..(2 * Real.pi), h y = 0 := by
    have hh0 : ∀ n : ℕ, ∫ y in (0 : ℝ)..(2 * Real.pi), Real.cos (θb n y) = 0 := fun n ↦ by
      have hk : ∀ y : ℝ, θb n y = ((n + 1 : ℤ) : ℝ) * y +
          (n + 1 : ℝ) * ψ (n + 1) := fun y ↦ by dsimp [θb]; push_cast; ring
      simp_rw [hk]
      exact intervalIntegral_cos_int_mul_add (n + 1 : ℤ) (by omega) _
    rw [show h = fun y ↦ ∑' n : ℕ, b (n + 1) * Real.cos (θb n y) from rfl,
      intervalIntegral_tsum_fourier hb 1 (fun _ ↦ by fun_prop) fun _ _ ↦ Real.abs_cos_le_one _]
    simp_rw [hh0, mul_zero, tsum_zero]
  have hgh_inner : ∀ n : ℕ, ∫ y in (0 : ℝ)..(2 * Real.pi),
        g y * Real.cos ((n + 1 : ℝ) * (y + ψ (n + 1))) =
      a (n + 1) * (Real.pi * Real.cos ((n + 1 : ℝ) * (x + (φ (n + 1) + ψ (n + 1))))) := by
    intro n
    have hterm : (fun y : ℝ ↦ g y * Real.cos ((n + 1 : ℝ) * (y + ψ (n + 1)))) = fun y ↦
        ∑' m : ℕ, a (m + 1) * (Real.cos ((m + 1 : ℝ) * ((x + φ (m + 1)) - y)) *
          Real.cos ((n + 1 : ℝ) * (y + ψ (n + 1)))) := by
      ext y
      rw [show g y = ∑' m : ℕ, a (m + 1) * Real.cos (θa m y) from rfl,
        ← (summable_fourier_cos_terms ha θa y).tsum_mul_right]
      exact tsum_congr fun m ↦ by dsimp only [θa]; ring_nf
    rw [hterm, intervalIntegral_tsum_fourier ha 1 (fun _ ↦ by fun_prop) fun m y ↦
      (abs_mul _ _).trans_le ((mul_le_of_le_one_left (abs_nonneg _)
        (Real.abs_cos_le_one _)).trans (Real.abs_cos_le_one _))]
    simp_rw [intervalIntegral_cos_sub_mul_cos]
    rw [tsum_eq_single n (fun m hm ↦ by simp [hm])]
    simp [add_assoc]
  have hgh_int : ∫ y in (0 : ℝ)..(2 * Real.pi), g y * h y =
      ∑' n : ℕ, b (n + 1) * (a (n + 1) *
        (Real.pi * Real.cos ((n + 1 : ℝ) * (x + (φ (n + 1) + ψ (n + 1)))))) := by
    let φn : ℕ → ℝ → ℝ := fun n y ↦ g y * Real.cos ((n + 1 : ℝ) * (y + ψ (n + 1)))
    have hsplit : (fun y : ℝ ↦ g y * h y) = fun y ↦ ∑' n : ℕ, b (n + 1) * φn n y := by
      ext y
      rw [show h y = ∑' n : ℕ, b (n + 1) * Real.cos (θb n y) from rfl,
        ← (summable_fourier_cos_terms hb θb y).tsum_mul_left]
      exact tsum_congr fun n ↦ by dsimp only [φn, θb]; ring
    have hφn_cont : ∀ n : ℕ, Continuous (φn n) := fun n ↦ hg_cont.mul (by fun_prop)
    rw [hsplit, intervalIntegral_tsum_fourier hb Sa hφn_cont fun n y ↦
      (abs_mul _ _).trans_le ((mul_le_of_le_one_right (abs_nonneg _)
        (Real.abs_cos_le_one _)).trans (hg_bd y))]
    exact tsum_congr fun n ↦ by dsimp only [φn]; rw [hgh_inner n]
  have hdecomp : (fun y : ℝ ↦ fourierDensity a φ (x - y) * fourierDensity b ψ y) =
      fun y ↦ (1 + g y) + (h y + g y * h y) := by
    ext y; rw [fourierDensity_def, fourierDensity_def]; dsimp only [g, h, θa, θb]; ring
  have hi_one : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 (2 * Real.pi) :=
    continuous_const.intervalIntegrable _ _
  have hi_g : IntervalIntegrable g volume 0 (2 * Real.pi) := hg_cont.intervalIntegrable _ _
  have hi_h : IntervalIntegrable h volume 0 (2 * Real.pi) := hh_cont.intervalIntegrable _ _
  have hi_gh : IntervalIntegrable (fun y : ℝ ↦ g y * h y) volume 0 (2 * Real.pi) :=
    (hg_cont.mul hh_cont).intervalIntegrable _ _
  have hi_1g : IntervalIntegrable (fun y : ℝ ↦ 1 + g y) volume 0 (2 * Real.pi) :=
    (continuous_const.add hg_cont).intervalIntegrable _ _
  have hi_hgh : IntervalIntegrable (fun y : ℝ ↦ h y + g y * h y) volume 0 (2 * Real.pi) :=
    (hh_cont.add (hg_cont.mul hh_cont)).intervalIntegrable _ _
  rw [hdecomp, intervalIntegral.integral_add hi_1g hi_hgh,
    intervalIntegral.integral_add hi_one hi_g, intervalIntegral.integral_add hi_h hi_gh,
    hg_int, hh_int, add_zero, zero_add, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    mul_one, mul_add, inv_mul_cancel₀ (by positivity), hgh_int, fourierDensity_def]
  have hsum_res : Summable fun n : ℕ ↦ b (n + 1) *
      (a (n + 1) * (Real.pi * Real.cos ((n + 1 : ℝ) * (x + (φ (n + 1) + ψ (n + 1)))))) := by
    have hmul : Summable fun n : ℕ ↦
        |a (n + 1) * b (n + 1) / 2| * (2 * Real.pi) :=
      (summable_fourier_mul_half ha hb).mul_right (2 * Real.pi)
    refine Summable.of_norm_bounded hmul fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos Real.pi_pos]
    calc |b (n + 1)| * (|a (n + 1)| * (Real.pi * |Real.cos ((n + 1 : ℝ) *
            (x + (φ (n + 1) + ψ (n + 1))))|))
        ≤ |b (n + 1)| * (|a (n + 1)| * (Real.pi * 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) Real.pi_pos.le) (abs_nonneg _))
            (abs_nonneg _)
      _ = |a (n + 1) * b (n + 1) / 2| * (2 * Real.pi) := by
          rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
  congr 1; rw [← hsum_res.tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

/-- If both Fourier densities are everywhere nonnegative, their convolution density is
nonnegative everywhere. -/
theorem fourierDensity_conv_nonneg (a φ b ψ : ℕ → ℝ)
    (ha : Summable fun n : ℕ ↦ |a (n + 1)|) (hb : Summable fun n : ℕ ↦ |b (n + 1)|)
    (hna : ∀ x : ℝ, 0 ≤ fourierDensity a φ x) (hnb : ∀ x : ℝ, 0 ≤ fourierDensity b ψ x)
    (x : ℝ) :
    0 ≤ fourierDensity (fun k ↦ a k * b k / 2) (fun k ↦ φ k + ψ k) x := by
  rw [← fourierDensity_conv_eq a φ b ψ ha hb x]
  refine mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg (by positivity) fun y _ ↦ ?_)
  exact mul_nonneg (hna (x - y)) (hnb y)

end FourierDensityConvolution

/-! ### 2. Measure Convolution and Convolution Powers on `SO(2)` (`compgr6.tex:637-665`) -/

section FourierMeasureConvolution

/-- Multiplicative convolution of two Fourier probability measures on `SO(2)` multiplies
coefficients as `a k * b k / 2` and adds phases as `φ k + ψ k` (`compgr6.tex:640-659`). -/
theorem fourierProbMeasure_mconv (a φ b ψ : ℕ → ℝ)
    (ha : Summable fun n : ℕ ↦ |a (n + 1)|) (hb : Summable fun n : ℕ ↦ |b (n + 1)|)
    (hna : ∀ x : ℝ, 0 ≤ fourierDensity a φ x) (hnb : ∀ x : ℝ, 0 ≤ fourierDensity b ψ x) :
    fourierProbMeasure a φ ∗ₘ fourierProbMeasure b ψ =
      fourierProbMeasure (fun k ↦ a k * b k / 2) (fun k ↦ φ k + ψ k) := by
  let U := Matrix.SpecialOrthogonalGroup.haarProbMeasure 2
  let f : Matrix.specialOrthogonalGroup (Fin 2) ℝ → ℝ≥0∞ :=
    fun h ↦ ENNReal.ofReal (fourierDensitySO2 a φ h)
  let g : Matrix.specialOrthogonalGroup (Fin 2) ℝ → ℝ≥0∞ :=
    fun h ↦ ENNReal.ofReal (fourierDensitySO2 b ψ h)
  have hf_cont : Continuous (fourierDensitySO2 a φ) := continuous_fourierDensitySO2 a φ ha
  have hg_cont : Continuous (fourierDensitySO2 b ψ) := continuous_fourierDensitySO2 b ψ hb
  have hf_meas : Measurable f := hf_cont.measurable.ennreal_ofReal
  have hg_meas : Measurable g := hg_cont.measurable.ennreal_ofReal
  have hna_so2 : ∀ h : Matrix.specialOrthogonalGroup (Fin 2) ℝ, 0 ≤ fourierDensitySO2 a φ h :=
    fun h ↦ by
      obtain ⟨γ, rfl⟩ := Matrix.SpecialOrthogonalGroup.so2Rotation_surjective h
      simpa using hna γ
  have hnb_so2 : ∀ h : Matrix.specialOrthogonalGroup (Fin 2) ℝ, 0 ≤ fourierDensitySO2 b ψ h :=
    fun h ↦ by
      obtain ⟨γ, rfl⟩ := Matrix.SpecialOrthogonalGroup.so2Rotation_surjective h
      simpa using hnb γ
  rw [fourierProbMeasure_def, fourierProbMeasure_def,
    mconv_withDensity_eq_mlconvolution hf_meas hg_meas, fourierProbMeasure_def]
  congr 1; funext k
  obtain ⟨x, rfl⟩ := Matrix.SpecialOrthogonalGroup.so2Rotation_surjective k
  rw [mlconvolution_def, fourierDensitySO2_so2Rotation]
  let F : Matrix.specialOrthogonalGroup (Fin 2) ℝ → ℝ :=
    fun h ↦ fourierDensitySO2 a φ h *
      fourierDensitySO2 b ψ (h⁻¹ * Matrix.SpecialOrthogonalGroup.so2Rotation x)
  have hF_eq : (fun h ↦ f h * g (h⁻¹ * Matrix.SpecialOrthogonalGroup.so2Rotation x)) =
      fun h ↦ ENNReal.ofReal (F h) := funext fun h ↦ by
    dsimp only [f, g, F]; rw [← ENNReal.ofReal_mul (hna_so2 h)]
  have hF_cont : Continuous F :=
    hf_cont.mul (hg_cont.comp (continuous_inv.mul continuous_const))
  have hF_int : Integrable F U :=
    hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hF_nn : ∀ᵐ h ∂U, 0 ≤ F h :=
    Eventually.of_forall fun h ↦ mul_nonneg (hna_so2 h) (hnb_so2 _)
  rw [hF_eq, ← ofReal_integral_eq_lintegral_ofReal hF_int hF_nn]
  dsimp only [U]
  rw [Matrix.SpecialOrthogonalGroup.integral_haarProbMeasure_fin_two]
  have hrot : (fun y : ℝ ↦ F (Matrix.SpecialOrthogonalGroup.so2Rotation y)) =
      fun y ↦ fourierDensity b ψ (x - y) * fourierDensity a φ y := funext fun y ↦ by
    dsimp only [F]
    rw [← Matrix.SpecialOrthogonalGroup.so2Rotation_neg,
      ← Matrix.SpecialOrthogonalGroup.so2Rotation_add, neg_add_eq_sub,
      fourierDensitySO2_so2Rotation, fourierDensitySO2_so2Rotation, mul_comm]
  simp_rw [hrot, smul_eq_mul, fourierDensity_conv_eq b ψ a φ hb ha x]
  congr 2
  · funext m; ring
  · funext m; ring

/-- For `1 ≤ n`, the `n`-fold convolution Fourier coefficients `(a k / 2) ^ n * 2` are
absolutely summable. -/
theorem summable_fourierPow (a : ℕ → ℝ) (ha : Summable fun n : ℕ ↦ |a (n + 1)|)
    {n : ℕ} (hn : 1 ≤ n) :
    Summable fun k : ℕ ↦ |(a (k + 1) / 2) ^ n * 2| := by
  induction n, hn using Nat.le_induction with
  | base => simpa [pow_one] using ha
  | succ m _ ih =>
    have heq : (fun k : ℕ ↦ |(a (k + 1) / 2) ^ (m + 1) * 2|) =
        fun k : ℕ ↦ |a (k + 1) * ((a (k + 1) / 2) ^ m * 2) / 2| := by
      ext k; congr 1; rw [pow_succ']; ring
    rw [heq]
    exact summable_fourier_mul_half (b := fun k ↦ (a k / 2) ^ m * 2) ha ih

/-- For `1 ≤ n`, if `fourierDensity a φ ≥ 0` everywhere then the `n`-fold convolved Fourier
density is nonnegative everywhere. -/
theorem fourierDensity_pow_nonneg (a φ : ℕ → ℝ)
    (ha : Summable fun n : ℕ ↦ |a (n + 1)|) (hn : ∀ x : ℝ, 0 ≤ fourierDensity a φ x)
    {n : ℕ} (hn1 : 1 ≤ n) (x : ℝ) :
    0 ≤ fourierDensity (fun k ↦ (a k / 2) ^ n * 2) (fun k ↦ (n : ℝ) * φ k) x := by
  induction n, hn1 using Nat.le_induction generalizing x with
  | base =>
    simpa [show (fun k : ℕ ↦ (a k / 2) ^ 1 * 2) = a from funext fun _ ↦ by ring,
      show (fun k : ℕ ↦ ((1 : ℕ) : ℝ) * φ k) = φ from funext fun _ ↦ by simp] using hn x
  | succ m hm ih =>
    have heq : fourierDensity (fun k ↦ (a k / 2) ^ (m + 1) * 2)
          (fun k ↦ ((m + 1 : ℕ) : ℝ) * φ k) x =
        fourierDensity (fun k ↦ a k * ((a k / 2) ^ m * 2) / 2)
          (fun k ↦ φ k + (m : ℝ) * φ k) x := by
      rw [fourierDensity_def, fourierDensity_def]
      congr 1; refine tsum_congr fun k ↦ ?_
      rw [show (a (k + 1) / 2) ^ (m + 1) * 2 = a (k + 1) * ((a (k + 1) / 2) ^ m * 2) / 2 by
        rw [pow_succ']; ring,
        show ((m + 1 : ℕ) : ℝ) * φ (k + 1) = φ (k + 1) + (m : ℝ) * φ (k + 1) by
          push_cast; ring]
    rw [heq]
    exact fourierDensity_conv_nonneg a φ (fun k ↦ (a k / 2) ^ m * 2) (fun k ↦ (m : ℝ) * φ k)
      ha (summable_fourierPow a ha hm) hn ih x

/-- Algebraic identity `(x / 2) ^ n * 2 = x ^ n / 2 ^ (n - 1)` for `1 ≤ n`
(`compgr6.tex:662-664`). -/
theorem fourierPowCoeff_eq_div_pow (x : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (x / 2) ^ n * 2 = x ^ n / (2 : ℝ) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel, div_pow, pow_succ]
  field_simp

/-- **`n`-fold convolution power (`compgr6.tex:660-665`)**: for `1 ≤ n`,
`mconvPow (fourierProbMeasure a φ) n` has Fourier coefficients `(a k / 2) ^ n * 2` and phases
`(n : ℝ) * φ k`. -/
theorem mconvPow_fourierProbMeasure (a φ : ℕ → ℝ)
    (ha : Summable fun n : ℕ ↦ |a (n + 1)|) (hn : ∀ x : ℝ, 0 ≤ fourierDensity a φ x)
    {n : ℕ} (hn1 : 1 ≤ n) :
    mconvPow (fourierProbMeasure a φ) n =
      fourierProbMeasure (fun k ↦ (a k / 2) ^ n * 2) (fun k ↦ (n : ℝ) * φ k) := by
  let : IsProbabilityMeasure (fourierProbMeasure a φ) :=
    isProbabilityMeasure_fourierProbMeasure a φ ha hn
  induction n, hn1 using Nat.le_induction with
  | base =>
    rw [mconvPow_one]
    congr 1
    · funext k; ring
    · funext k; simp
  | succ m hm ih =>
    rw [mconvPow_succ, ih, fourierProbMeasure_mconv a φ (fun k ↦ (a k / 2) ^ m * 2)
      (fun k ↦ (m : ℝ) * φ k) ha (summable_fourierPow a ha hm) hn
      (fourierDensity_pow_nonneg a φ ha hn hm)]
    congr 1
    · funext k; rw [pow_succ']; ring
    · funext k; push_cast; ring

/-- Equivalent form of `mconvPow_fourierProbMeasure` using `a k ^ n / 2 ^ (n - 1)`
(`compgr6.tex:662-664`). -/
theorem mconvPow_fourierProbMeasure_eq_div_pow (a φ : ℕ → ℝ)
    (ha : Summable fun n : ℕ ↦ |a (n + 1)|) (hn : ∀ x : ℝ, 0 ≤ fourierDensity a φ x)
    {n : ℕ} (hn1 : 1 ≤ n) :
    mconvPow (fourierProbMeasure a φ) n =
      fourierProbMeasure (fun k ↦ a k ^ n / (2 : ℝ) ^ (n - 1)) (fun k ↦ (n : ℝ) * φ k) := by
  rw [mconvPow_fourierProbMeasure a φ ha hn hn1]
  congr 1; funext k; exact fourierPowCoeff_eq_div_pow (a k) hn1

end FourierMeasureConvolution

/-! ### 3. Strict Contraction `|a_{k+1} / 2| < 1` and Exponential Decay (`compgr6.tex:666`) -/

section ExponentialDecay

private lemma exists_pos_fourierDensity_Icc (a φ : ℕ → ℝ)
    (ha : Summable fun n : ℕ ↦ |a (n + 1)|) (hn : ∀ x : ℝ, 0 ≤ fourierDensity a φ x) :
    ∃ x₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), 0 < fourierDensity a φ x₀ := by
  by_contra hle
  push Not at hle
  have hzero : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), fourierDensity a φ x = 0 := fun x hx ↦ by
    rw [Set.uIcc_of_le (by positivity)] at hx
    exact le_antisymm (hle x hx) (hn x)
  have hint0 : ∫ x in (0 : ℝ)..(2 * Real.pi), fourierDensity a φ x = 0 := by
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
  have hint1 := intervalIntegral_fourierDensity_eq a φ ha
  rw [hint0, mul_zero] at hint1
  exact zero_ne_one hint1

private lemma one_add_mul_fourierCoeff_pos (a φ : ℕ → ℝ)
    (ha : Summable fun n : ℕ ↦ |a (n + 1)|) (hn : ∀ x : ℝ, 0 ≤ fourierDensity a φ x)
    (k : ℕ) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    0 < 1 + s * (a (k + 1) / 2) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let c : ℝ → ℝ := fun x ↦ Real.cos ((k + 1 : ℝ) * (x + φ (k + 1)))
  let g : ℝ → ℝ := fun x ↦ fourierDensity a φ x * (1 + s * c x)
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hcos_nonneg : ∀ x : ℝ, 0 ≤ 1 + s * c x := fun x ↦ by
    have hbd : |s * c x| ≤ 1 := by
      rw [abs_mul, hs_abs, one_mul]; exact Real.abs_cos_le_one _
    linarith [(abs_le.mp hbd).1]
  have hg_nonneg : ∀ x : ℝ, 0 ≤ g x := fun x ↦ mul_nonneg (hn x) (hcos_nonneg x)
  have hg_cont : Continuous g := (continuous_fourierDensity a φ ha).mul (by fun_prop)
  obtain ⟨x₀, hx₀_mem, hx₀_pos⟩ := exists_pos_fourierDensity_Icc a φ ha hn
  have hex_pos : ∃ x₁ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), 0 < g x₁ := by
    by_cases hc₀ : 0 < 1 + s * c x₀
    · exact ⟨x₀, hx₀_mem, mul_pos hx₀_pos hc₀⟩
    · have hc₀_eq : 1 + s * c x₀ = 0 := le_antisymm (not_lt.mp hc₀) (hcos_nonneg x₀)
      obtain ⟨δ, hδ_pos, hδ_lt⟩ := Metric.continuousAt_iff.mp
        (continuous_fourierDensity a φ ha).continuousAt (fourierDensity a φ x₀ / 2)
        (half_pos hx₀_pos)
      let d : ℝ := min (δ / 2) (Real.pi / (2 * (k + 1 : ℝ)))
      have hd_pos : 0 < d := lt_min (half_pos hδ_pos) (by positivity)
      have hd_lt_δ : d < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
      have hkd_pos : 0 < (k + 1 : ℝ) * d := mul_pos (by positivity) hd_pos
      have hkd_le : (k + 1 : ℝ) * d ≤ Real.pi / 2 := by
        calc (k + 1 : ℝ) * d ≤ (k + 1 : ℝ) * (Real.pi / (2 * (k + 1 : ℝ))) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
          _ = Real.pi / 2 := by field_simp
      have hd_le_pi : d ≤ Real.pi := (min_le_right _ _).trans
        (div_le_self Real.pi_pos.le (by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]))
      let x₁ : ℝ := if x₀ ≤ Real.pi then x₀ + d else x₀ - d
      have hx₁_mem : x₁ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
        dsimp only [x₁]; split_ifs <;> constructor <;>
          linarith [hx₀_mem.1, hx₀_mem.2, hd_pos, hd_le_pi]
      have hx₁_dist : dist x₁ x₀ < δ := by
        rw [Real.dist_eq]
        dsimp only [x₁]; split_ifs <;>
          simpa [abs_of_pos hd_pos, abs_of_neg (neg_lt_zero.mpr hd_pos)] using hd_lt_δ
      have hx₁_f_pos : 0 < fourierDensity a φ x₁ := by
        have hlt := hδ_lt hx₁_dist
        rw [Real.dist_eq] at hlt
        linarith [(abs_lt.mp hlt).1]
      have hx₁_c_pos : 0 < 1 + s * c x₁ := by
        by_contra hc₁
        have hc₁_eq : 1 + s * c x₁ = 0 := le_antisymm (not_lt.mp hc₁) (hcos_nonneg x₁)
        let θ₀ : ℝ := (k + 1 : ℝ) * (x₀ + φ (k + 1))
        let θ₁ : ℝ := (k + 1 : ℝ) * (x₁ + φ (k + 1))
        have hcos0 : Real.cos θ₀ = -s := by
          change 1 + s * Real.cos θ₀ = 0 at hc₀_eq
          rcases hs with rfl | rfl <;> linarith
        have hcos1 : Real.cos θ₁ = -s := by
          change 1 + s * Real.cos θ₁ = 0 at hc₁_eq
          rcases hs with rfl | rfl <;> linarith
        have hsin0 : Real.sin θ₀ = 0 := by
          have h1 := Real.cos_sq_add_sin_sq θ₀
          rw [hcos0, neg_sq, hs_sq] at h1
          exact sq_eq_zero_iff.mp (by linarith)
        have hsin1 : Real.sin θ₁ = 0 := by
          have h1 := Real.cos_sq_add_sin_sq θ₁
          rw [hcos1, neg_sq, hs_sq] at h1
          exact sq_eq_zero_iff.mp (by linarith)
        have hcos_diff_one : Real.cos (θ₁ - θ₀) = 1 := by
          rw [Real.cos_sub, hcos1, hcos0, hsin1, hsin0]; nlinarith [hs_sq]
        have hcos_diff_eq : Real.cos (θ₁ - θ₀) = Real.cos ((k + 1 : ℝ) * d) := by
          dsimp only [θ₁, θ₀, x₁]
          split_ifs with hxle
          · congr 1; ring
          · rw [show (k + 1 : ℝ) * (x₀ - d + φ (k + 1)) - (k + 1 : ℝ) * (x₀ + φ (k + 1)) =
              -((k + 1 : ℝ) * d) by ring, Real.cos_neg]
        have hcos_lt : Real.cos ((k + 1 : ℝ) * d) < 1 := by
          simpa using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
            ⟨hkd_pos.le, hkd_le.trans (by linarith [Real.pi_pos])⟩ hkd_pos
        linarith
      exact ⟨x₁, hx₁_mem, mul_pos hx₁_f_pos hx₁_c_pos⟩
  have hint_pos : 0 < ∫ x in (0 : ℝ)..(2 * Real.pi), g x := by
    simpa only [intervalIntegral.integral_zero] using
      intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt h2pi
        continuousOn_const hg_cont.continuousOn (fun x _ ↦ hg_nonneg x) hex_pos
  have hint_val : (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), g x =
      1 + s * (a (k + 1) / 2) := by
    have hsplit : g = fun x ↦ fourierDensity a φ x + s * (fourierDensity a φ x * c x) := by
      ext x; dsimp only [g]; ring
    have hc_cont : Continuous c := by fun_prop
    have hi_f : IntervalIntegrable (fourierDensity a φ) volume 0 (2 * Real.pi) :=
      (continuous_fourierDensity a φ ha).intervalIntegrable _ _
    have hi_fc : IntervalIntegrable (fun x ↦ s * (fourierDensity a φ x * c x))
        volume 0 (2 * Real.pi) :=
      (continuous_const.mul ((continuous_fourierDensity a φ ha).mul
        hc_cont)).intervalIntegrable _ _
    rw [hsplit, intervalIntegral.integral_add hi_f hi_fc, intervalIntegral.integral_const_mul,
      mul_add, show (2 * Real.pi)⁻¹ *
        (s * ∫ x in (0 : ℝ)..(2 * Real.pi), fourierDensity a φ x * c x) =
        s * ((2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), fourierDensity a φ x * c x) by
        ring,
      intervalIntegral_fourierDensity_eq a φ ha,
      intervalIntegral_fourierDensity_mul_cos_eq a φ ha k]
  rw [← hint_val]
  exact mul_pos (inv_pos.mpr h2pi) hint_pos

/-- **Strict contraction of every mode (`compgr6.tex:662-666`)**: if `fourierDensity a φ ≥ 0`
everywhere and `∑ |a (n + 1)| < ∞`, then `|a (k + 1) / 2| < 1` strictly for every `k : ℕ`. -/
theorem abs_fourierCoeff_div_two_lt_one (a φ : ℕ → ℝ)
    (ha : Summable fun n : ℕ ↦ |a (n + 1)|) (hn : ∀ x : ℝ, 0 ≤ fourierDensity a φ x)
    (k : ℕ) : |a (k + 1) / 2| < 1 := by
  have h1 := one_add_mul_fourierCoeff_pos a φ ha hn k 1 (Or.inl rfl)
  have h2 := one_add_mul_fourierCoeff_pos a φ ha hn k (-1) (Or.inr rfl)
  rw [abs_lt]; constructor <;> linarith

/-- Geometric amplitude identity `|(a (k + 1) / 2) ^ n * 2| = 2 * |a (k + 1) / 2| ^ n`
(`compgr6.tex:662-666`). -/
theorem abs_fourierPowCoeff_eq (a : ℕ → ℝ) (k n : ℕ) :
    |(a (k + 1) / 2) ^ n * 2| = 2 * |a (k + 1) / 2| ^ n := by
  rw [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]

/-- Exponential decay of each Fourier mode `(a (k + 1) / 2) ^ n * 2 → 0` as `n → ∞`
(`compgr6.tex:666`). -/
theorem tendsto_fourierPowCoeff_zero (a φ : ℕ → ℝ)
    (ha : Summable fun n : ℕ ↦ |a (n + 1)|) (hn : ∀ x : ℝ, 0 ≤ fourierDensity a φ x)
    (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (a (k + 1) / 2) ^ n * 2) atTop (𝓝 0) := by
  have hpow : Tendsto (fun n : ℕ ↦ (a (k + 1) / 2) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (abs_fourierCoeff_div_two_lt_one a φ ha hn k)
  simpa using hpow.mul_const 2

/-- Absolute exponential decay `|(a (k + 1) / 2) ^ n * 2| → 0` as `n → ∞`. -/
theorem tendsto_abs_fourierPowCoeff_zero (a φ : ℕ → ℝ)
    (ha : Summable fun n : ℕ ↦ |a (n + 1)|) (hn : ∀ x : ℝ, 0 ≤ fourierDensity a φ x)
    (k : ℕ) :
    Tendsto (fun n : ℕ ↦ |(a (k + 1) / 2) ^ n * 2|) atTop (𝓝 0) := by
  simpa using (tendsto_fourierPowCoeff_zero a φ ha hn k).abs

/-- Uniform geometric bound on the `n`-fold convolution density around `1`: there exists `r < 1`
such that `|f^{*n}(x) - 1| ≤ (∑' k, |a (k + 1)|) * r ^ (n - 1)` for all `1 ≤ n` and `x : ℝ`. -/
theorem exists_lt_one_abs_fourierDensity_mconvPow_sub_one_le (a φ : ℕ → ℝ)
    (ha : Summable fun n : ℕ ↦ |a (n + 1)|) (hn : ∀ x : ℝ, 0 ≤ fourierDensity a φ x) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ {n : ℕ}, 1 ≤ n → ∀ x : ℝ,
      |fourierDensity (fun k ↦ (a k / 2) ^ n * 2) (fun k ↦ (n : ℝ) * φ k) x - 1| ≤
        (∑' k : ℕ, |a (k + 1)|) * r ^ (n - 1) := by
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    (ha.tendsto_atTop_zero.eventually (gt_mem_nhds (zero_lt_one' ℝ)))
  let S : Finset ℝ := insert (1 / 2 : ℝ) ((Finset.range K).image fun k ↦ |a (k + 1) / 2|)
  have hS_ne : S.Nonempty := Finset.insert_nonempty _ _
  let r : ℝ := S.max' hS_ne
  have hr_ge_half : (1 / 2 : ℝ) ≤ r := Finset.le_max' S _ (Finset.mem_insert_self _ _)
  have hr_lt_one : r < 1 := by
    have hy_mem : r ∈ S := Finset.max'_mem S hS_ne
    rcases Finset.mem_insert.mp hy_mem with hr_half | hy_img
    · rw [hr_half]; norm_num
    · obtain ⟨k, _, hk_eq⟩ := Finset.mem_image.mp hy_img
      rw [← hk_eq]
      exact abs_fourierCoeff_div_two_lt_one a φ ha hn k
  have hmode_le : ∀ k : ℕ, |a (k + 1) / 2| ≤ r := fun k ↦ by
    by_cases hk : k < K
    · exact Finset.le_max' S _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk)))
    · have hle1 : |a (k + 1)| < 1 := by simpa [Real.norm_eq_abs] using hK k (Nat.le_of_not_lt hk)
      have hhalf : |a (k + 1) / 2| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      exact hhalf.trans hr_ge_half
  refine ⟨r, by linarith, hr_lt_one, fun {n} hn1 x ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
  simp only [Nat.add_sub_cancel]
  refine (abs_fourierDensity_sub_one_le _ _ (summable_fourierPow a ha hn1) x).trans ?_
  have hterm : ∀ k : ℕ, |(a (k + 1) / 2) ^ (m + 1) * 2| ≤ |a (k + 1)| * r ^ m := fun k ↦ by
    rw [abs_fourierPowCoeff_eq, pow_succ', show 2 * (|a (k + 1) / 2| * |a (k + 1) / 2| ^ m) =
      (2 * |a (k + 1) / 2|) * |a (k + 1) / 2| ^ m by ring,
      show 2 * |a (k + 1) / 2| = |a (k + 1)| by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (hmode_le k) m) (abs_nonneg _)
  exact ((summable_fourierPow a ha hn1).tsum_le_tsum hterm (ha.mul_right (r ^ m))).trans_eq
    (ha.tsum_mul_right (r ^ m))

/-- Pointwise (in fact uniform) convergence of the `n`-fold convolution density to `1`. -/
theorem tendsto_fourierDensity_mconvPow_one (a φ : ℕ → ℝ)
    (ha : Summable fun n : ℕ ↦ |a (n + 1)|) (hn : ∀ x : ℝ, 0 ≤ fourierDensity a φ x)
    (x : ℝ) :
    Tendsto (fun n : ℕ ↦
        fourierDensity (fun k ↦ (a k / 2) ^ n * 2) (fun k ↦ (n : ℝ) * φ k) x)
      atTop (𝓝 1) := by
  obtain ⟨r, hr0, hr1, hbd⟩ := exists_lt_one_abs_fourierDensity_mconvPow_sub_one_le a φ ha hn
  let S : ℝ := ∑' k : ℕ, |a (k + 1)|
  have hpow : Tendsto (fun n : ℕ ↦ S * r ^ (n - 1)) atTop (𝓝 0) := by
    have hrpow : Tendsto (fun n : ℕ ↦ r ^ (n - 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp (tendsto_sub_atTop_nat 1)
    simpa using hrpow.const_mul S
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hpow
  filter_upwards [eventually_ge_atTop 1] with n hn1
  simpa [Real.norm_eq_abs] using hbd hn1 x

end ExponentialDecay

end Papers.arxiv_0901_0015
