module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Motamed, Olof Runborg, "Taylor
   Expansion and Discretization Errors in Gaussian Beam Superposition", arXiv:0908.3416v2,
   https://arxiv.org/abs/0908.3416. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_0908_3416.Prelims
public import Papers.arxiv_0908_3416.Setup
public import Papers.arxiv_0908_3416.TaylorBounds
public import Papers.arxiv_0908_3416.TaylorDefs
public import Papers.arxiv_0908_3416.TaylorReduction

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Whole-Line Taylor Error Asymptotic for Single WKBJ Terms

Formalization of the whole-line extension of `est1` (`est1_univ`) and the single-term asymptotic
estimate (`barTaylorError_asymptotic`) in Section 4.1 of Motamed and Runborg (2010).

## Main declarations

* `Papers.«arxiv-0908.3416».est1_univ`: extends the leading-order integral reduction in `est1`
  from `{z | |z| ≤ α / η}` to whole-line integrals over `ℝ`.
* `Papers.«arxiv-0908.3416».barTaylorError_asymptotic`: single-term asymptotic expansion
  `‖barTaylorError - cBar * √ω * η^{qBar + 1}‖ ≤ C * √ω * η^{qBar + 2}`.

## Source correspondence

* `gb_arXiv2.tex` (`arXiv:0908.3416v2`, §4.1):
  * Eq. (33) (whole-line form): `est1_univ`.
  * Eqs. (34), (36), and (37): `barTaylorError_asymptotic`.

## Formalization notes

* In `gb_arXiv2.tex` (`arXiv:0908.3416v2`, §4.1, Eq. (37)), the text
  states that $\bar{C}(x)$ is independent of $\omega$ and $h$, whereas $\bar{C}(x)$ includes
  $\exp(i \omega \phi(x, m(x)))$; it is $\exp(-i \omega \phi(x, m(x))) \bar{C}(x)$ and
  $\|\bar{C}(x)\|$ that are $\omega$-independent (`TaylorBounds.lean`, `ConstCoeffModel.lean`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_0908_3416

open Filter MeasureTheory Set Real Complex
open scoped Nat Real Topology

section SingleTermAsymptotic

private def gaussianWeight (c₁ z : ℝ) : ℂ :=
  Complex.exp (Complex.I * (c₁ : ℂ) * (z : ℂ) ^ 2 - (z : ℂ) ^ 2 / 2)

private lemma norm_gaussianWeight (c₁ z : ℝ) : ‖gaussianWeight c₁ z‖ = Real.exp (-z ^ 2 / 2) := by
  rw [gaussianWeight, Complex.norm_exp]
  have hz2_re : ((z : ℂ) ^ 2).re = z ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hz2_im : ((z : ℂ) ^ 2).im = 0 := by rw [← Complex.ofReal_pow, Complex.ofReal_im]
  have hre : (Complex.I * (c₁ : ℂ) * (z : ℂ) ^ 2 - (z : ℂ) ^ 2 / 2).re = -z ^ 2 / 2 := by
    simp [Complex.sub_re, Complex.mul_re, hz2_re, hz2_im]; ring
  rw [hre]

private lemma integrable_of_norm_le_mul_exp_neg_sq {f : ℝ → ℂ} {M a : ℝ} (ha : 0 < a)
    (hf : Continuous f) (hbd : ∀ z : ℝ, ‖f z‖ ≤ M * Real.exp (-a * z ^ 2)) :
    Integrable f :=
  Integrable.mono' ((integrable_abs_pow_mul_exp_neg_sq 0 ha).const_mul M)
    hf.aestronglyMeasurable (Eventually.of_forall fun z ↦ by simpa using hbd z)

private lemma norm_integral_le_of_norm_le_mul_exp_neg_sq {f : ℝ → ℂ} {M a : ℝ} (ha : 0 < a)
    (hf : Continuous f) (hbd : ∀ z : ℝ, ‖f z‖ ≤ M * Real.exp (-a * z ^ 2)) :
    ‖∫ z : ℝ, f z‖ ≤ M * √(Real.pi / a) := by
  have hint := integrable_of_norm_le_mul_exp_neg_sq ha hf hbd
  have hg : Integrable (fun z : ℝ ↦ M * Real.exp (-a * z ^ 2)) := by
    simpa using (integrable_abs_pow_mul_exp_neg_sq 0 ha).const_mul M
  calc ‖∫ z : ℝ, f z‖ ≤ ∫ z : ℝ, ‖f z‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z : ℝ, M * Real.exp (-a * z ^ 2) := integral_mono hint.norm hg hbd
    _ = M * √(Real.pi / a) := by rw [MeasureTheory.integral_const_mul, integral_gaussian]

private lemma continuous_CApprox (ϕ : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (q : ℕ) (ω x : ℝ) :
    Continuous (fun z : ℝ ↦ CApprox ϕ m q ω x z) := by
  simp_rw [CApprox_def]
  refine (Complex.continuous_exp.comp ?_).mul ?_
  · exact ((continuous_const.add ((continuous_const.mul
      ((Complex.continuous_ofReal.comp continuous_id).pow 2)).mul continuous_const)).sub
      (((Complex.continuous_ofReal.comp continuous_id).pow 2).div_const 2))
  · exact continuous_const.add (continuous_const.mul
      ((Complex.continuous_ofReal.comp continuous_id).pow 3))

private lemma continuous_mApprox (ϕ : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (ω x : ℝ) :
    Continuous (fun z : ℝ ↦ (mApprox ϕ m ω x z : ℂ)) := by
  simp_rw [mApprox_def]
  exact Complex.continuous_ofReal.comp
    (continuous_const.add ((continuous_const.mul continuous_id).mul continuous_const))

private lemma continuous_integrand1 (Ak ϕ : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (q qa : ℕ) (ω x : ℝ) :
    Continuous (fun z : ℝ ↦
      DApproxA Ak ϕ m qa ω x z * CApprox ϕ m q ω x z * (mApprox ϕ m ω x z : ℂ)) := by
  have hDA : Continuous (fun z : ℝ ↦ DApproxA Ak ϕ m qa ω x z) := by
    simp_rw [DApproxA_def]
    exact (((Complex.continuous_ofReal.comp continuous_id).pow (qa + 1)).mul continuous_const).add
      ((continuous_const.mul
        ((Complex.continuous_ofReal.comp continuous_id).pow (qa + 2))).mul continuous_const)
  exact (hDA.mul (continuous_CApprox ϕ m q ω x)).mul (continuous_mApprox ϕ m ω x)

private lemma continuous_integrand2 (Ak ϕ : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (q : ℕ) (ω x : ℝ) :
    Continuous (fun z : ℝ ↦
      AApprox Ak ϕ m ω x z * BApprox ϕ m q ω x z * CApprox ϕ m q ω x z *
        (mApprox ϕ m ω x z : ℂ)) := by
  have hA : Continuous (fun z : ℝ ↦ AApprox Ak ϕ m ω x z) := by
    simp_rw [AApprox_def]
    exact continuous_const.add
      ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_id)).mul continuous_const)
  have hB : Continuous (fun z : ℝ ↦ BApprox ϕ m q ω x z) := by
    simp_rw [BApprox_def]
    exact (continuous_const.mul
      ((Complex.continuous_ofReal.comp continuous_id).pow (q + 3))).add
      (continuous_const.mul ((continuous_const.mul
        ((Complex.continuous_ofReal.comp continuous_id).pow (q + 4))).add
        ((continuous_const.mul ((Complex.continuous_ofReal.comp continuous_id).pow
          (2 * q + 6))).div_const 2)))
  exact ((hA.mul hB).mul (continuous_CApprox ϕ m q ω x)).mul (continuous_mApprox ϕ m ω x)

private lemma norm_CApprox_univ_le {ϕ : ℝ × ℝ → ℂ} {m : ℝ → ℝ} {q : ℕ} {ω x Mc2 η_max : ℝ}
    (him0 : (ϕ (x, m x)).im = 0) (hη_pos : 0 < beamWidth ϕ m ω x)
    (hη_le : beamWidth ϕ m ω x ≤ η_max) (hMc2 : ‖coeffC2 ϕ m q x‖ ≤ Mc2) (hMc2_nn : 0 ≤ Mc2)
    (z : ℝ) :
    ‖CApprox ϕ m q ω x z‖ ≤
      (1 + Mc2 * η_max * absK28 3) * Real.exp (-(13 / 28 : ℝ) * z ^ 2) := by
  have hη_max : 0 ≤ η_max := hη_pos.le.trans hη_le
  rw [CApprox_def, norm_mul, Complex.norm_exp]
  have hz2_re : ((z : ℂ) ^ 2).re = z ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hz2_im : ((z : ℂ) ^ 2).im = 0 := by rw [← Complex.ofReal_pow, Complex.ofReal_im]
  have hre : (Complex.I * (ω : ℂ) * ϕ (x, m x) +
      Complex.I * (z : ℂ) ^ 2 * (coeffC1 ϕ m x : ℂ) - (z : ℂ) ^ 2 / 2).re = -z ^ 2 / 2 := by
    simp [Complex.add_re, Complex.sub_re, Complex.mul_re, hz2_re, hz2_im, him0]; ring
  rw [hre]
  have hzp3 := abs_pow_le_absK28 3 z
  have hexp1 : 1 ≤ Real.exp ((1 / 28 : ℝ) * z ^ 2) := Real.one_le_exp (by positivity)
  have hk3 := absK28_nonneg 3
  have hpoly : ‖1 + coeffC2 ϕ m q x * (beamWidth ϕ m ω x : ℂ) * (z : ℂ) ^ 3‖ ≤
      (1 + Mc2 * η_max * absK28 3) * Real.exp ((1 / 28 : ℝ) * z ^ 2) := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_one, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hη_pos]
    calc 1 + ‖coeffC2 ϕ m q x‖ * beamWidth ϕ m ω x * |z| ^ 3
        ≤ 1 * Real.exp ((1 / 28 : ℝ) * z ^ 2) +
            Mc2 * η_max * (absK28 3 * Real.exp ((1 / 28 : ℝ) * z ^ 2)) := by gcongr; linarith
      _ = (1 + Mc2 * η_max * absK28 3) * Real.exp ((1 / 28 : ℝ) * z ^ 2) := by ring
  calc Real.exp (-z ^ 2 / 2) * ‖1 + coeffC2 ϕ m q x * (beamWidth ϕ m ω x : ℂ) * (z : ℂ) ^ 3‖
      ≤ Real.exp (-z ^ 2 / 2) *
          ((1 + Mc2 * η_max * absK28 3) * Real.exp ((1 / 28 : ℝ) * z ^ 2)) := by gcongr
    _ = (1 + Mc2 * η_max * absK28 3) *
          (Real.exp (-z ^ 2 / 2) * Real.exp ((1 / 28 : ℝ) * z ^ 2)) := by ring
    _ = (1 + Mc2 * η_max * absK28 3) * Real.exp (-(13 / 28 : ℝ) * z ^ 2) := by
        rw [← Real.exp_add]; congr 2; ring

private lemma norm_mApprox_univ_le {ϕ : ℝ × ℝ → ℂ} {m : ℝ → ℝ} {ω x Mm1 Mm2 η_max : ℝ}
    (hη_pos : 0 < beamWidth ϕ m ω x) (hη_le : beamWidth ϕ m ω x ≤ η_max)
    (hMm1 : |deriv m x| ≤ Mm1) (hMm2 : |deriv (deriv m) x| ≤ Mm2)
    (hMm1_nn : 0 ≤ Mm1) (z : ℝ) :
    ‖(mApprox ϕ m ω x z : ℂ)‖ ≤
      (Mm1 + η_max * Mm2 * absK28 1) * Real.exp ((1 / 28 : ℝ) * z ^ 2) := by
  have hη_max : 0 ≤ η_max := hη_pos.le.trans hη_le
  rw [Complex.norm_real, Real.norm_eq_abs, mApprox_def]
  have hzp1 : |z| ≤ absK28 1 * Real.exp ((1 / 28 : ℝ) * z ^ 2) := by
    simpa [pow_one] using abs_pow_le_absK28 1 z
  have hexp1 : 1 ≤ Real.exp ((1 / 28 : ℝ) * z ^ 2) := Real.one_le_exp (by positivity)
  have hk1 := absK28_nonneg 1
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hη_pos]
  calc |deriv m x| + beamWidth ϕ m ω x * |z| * |deriv (deriv m) x|
      ≤ Mm1 * Real.exp ((1 / 28 : ℝ) * z ^ 2) +
          η_max * (absK28 1 * Real.exp ((1 / 28 : ℝ) * z ^ 2)) * Mm2 := by
        exact add_le_add (hMm1.trans (le_mul_of_one_le_right hMm1_nn hexp1))
          (mul_le_mul (mul_le_mul hη_le hzp1 (abs_nonneg _) hη_max) hMm2 (abs_nonneg _)
            (by positivity))
    _ = (Mm1 + η_max * Mm2 * absK28 1) * Real.exp ((1 / 28 : ℝ) * z ^ 2) := by ring

private lemma norm_AApprox_univ_le {Ak ϕ : ℝ × ℝ → ℂ} {m : ℝ → ℝ} {ω x MA0 Mb1 η_max : ℝ}
    (hη_pos : 0 < beamWidth ϕ m ω x) (hη_le : beamWidth ϕ m ω x ≤ η_max)
    (hMA0 : ‖Ak (x, m x)‖ ≤ MA0) (hMb1 : ‖bTilde Ak m 1 x‖ ≤ Mb1)
    (hMA0_nn : 0 ≤ MA0) (z : ℝ) :
    ‖AApprox Ak ϕ m ω x z‖ ≤
      (MA0 + η_max * Mb1 * absK28 1) * Real.exp ((1 / 28 : ℝ) * z ^ 2) := by
  have hη_max : 0 ≤ η_max := hη_pos.le.trans hη_le
  rw [AApprox_def]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη_pos]
  have hzp1 : |z| ≤ absK28 1 * Real.exp ((1 / 28 : ℝ) * z ^ 2) := by
    simpa [pow_one] using abs_pow_le_absK28 1 z
  have hexp1 : 1 ≤ Real.exp ((1 / 28 : ℝ) * z ^ 2) := Real.one_le_exp (by positivity)
  have hk1 := absK28_nonneg 1
  calc ‖Ak (x, m x)‖ + beamWidth ϕ m ω x * |z| * ‖bTilde Ak m 1 x‖
      ≤ MA0 * Real.exp ((1 / 28 : ℝ) * z ^ 2) +
          η_max * (absK28 1 * Real.exp ((1 / 28 : ℝ) * z ^ 2)) * Mb1 :=
        add_le_add (hMA0.trans (le_mul_of_one_le_right hMA0_nn hexp1))
          (mul_le_mul (mul_le_mul hη_le hzp1 (abs_nonneg _) hη_max) hMb1 (norm_nonneg _)
            (by positivity))
    _ = (MA0 + η_max * Mb1 * absK28 1) * Real.exp ((1 / 28 : ℝ) * z ^ 2) := by ring

private lemma norm_DApproxA_univ_le {Ak ϕ : ℝ × ℝ → ℂ} {m : ℝ → ℝ} {qa : ℕ}
    {ω x Ma1 Ma2 η_max : ℝ} (hη_pos : 0 < beamWidth ϕ m ω x)
    (hη_le : beamWidth ϕ m ω x ≤ η_max) (hMa1 : ‖coeffA1 Ak m qa x‖ ≤ Ma1)
    (hMa2 : ‖coeffA2 Ak m qa x‖ ≤ Ma2) (z : ℝ) :
    ‖DApproxA Ak ϕ m qa ω x z‖ ≤
      (Ma1 * absK28 (qa + 1) + η_max * Ma2 * absK28 (qa + 2)) *
        Real.exp ((1 / 28 : ℝ) * z ^ 2) := by
  have hη_max : 0 ≤ η_max := hη_pos.le.trans hη_le
  have hMa1_nn : 0 ≤ Ma1 := (norm_nonneg _).trans hMa1
  have hMa2_nn : 0 ≤ Ma2 := (norm_nonneg _).trans hMa2
  rw [DApproxA_def]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη_pos]
  have hzp1 := abs_pow_le_absK28 (qa + 1) z
  have hzp2 := abs_pow_le_absK28 (qa + 2) z
  have hk1 := absK28_nonneg (qa + 1); have hk2 := absK28_nonneg (qa + 2)
  calc |z| ^ (qa + 1) * ‖coeffA1 Ak m qa x‖ +
        beamWidth ϕ m ω x * |z| ^ (qa + 2) * ‖coeffA2 Ak m qa x‖
      ≤ (absK28 (qa + 1) * Real.exp ((1 / 28 : ℝ) * z ^ 2)) * Ma1 +
          η_max * (absK28 (qa + 2) * Real.exp ((1 / 28 : ℝ) * z ^ 2)) * Ma2 := by gcongr
    _ = (Ma1 * absK28 (qa + 1) + η_max * Ma2 * absK28 (qa + 2)) *
          Real.exp ((1 / 28 : ℝ) * z ^ 2) := by ring

private lemma norm_BApprox_univ_le {ϕ : ℝ × ℝ → ℂ} {m : ℝ → ℝ} {q : ℕ} {ω x MB1 MB2 η_max : ℝ}
    (hη_pos : 0 < beamWidth ϕ m ω x) (hη_le : beamWidth ϕ m ω x ≤ η_max)
    (hMB1 : ‖coeffB1 ϕ m q x‖ ≤ MB1) (hMB2 : ‖coeffB2 ϕ m q x‖ ≤ MB2)
    (hMB1_nn : 0 ≤ MB1) (hMB2_nn : 0 ≤ MB2) (z : ℝ) :
    ‖BApprox ϕ m q ω x z‖ ≤
      (MB1 * absK28 (q + 3) + η_max * MB2 * absK28 (q + 4) +
        η_max * ((1 / 2) * MB1 ^ 2) * absK28 (2 * q + 6)) * Real.exp ((1 / 28 : ℝ) * z ^ 2) := by
  have hη_max : 0 ≤ η_max := hη_pos.le.trans hη_le
  rw [BApprox_def]
  refine (norm_add_le _ _).trans ?_
  have hsig : ‖sigmaIndicator q‖ ≤ 1 := by rw [sigmaIndicator_def]; split_ifs <;> norm_num
  have hzp3 := abs_pow_le_absK28 (q + 3) z
  have hzp4 := abs_pow_le_absK28 (q + 4) z
  have hzp6 := abs_pow_le_absK28 (2 * q + 6) z
  have hk3 := absK28_nonneg (q + 3); have hk4 := absK28_nonneg (q + 4)
  have hk6 := absK28_nonneg (2 * q + 6)
  have ht1 : ‖coeffB1 ϕ m q x * (z : ℂ) ^ (q + 3)‖ ≤
      MB1 * absK28 (q + 3) * Real.exp ((1 / 28 : ℝ) * z ^ 2) := by
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul hMB1 hzp3 (by positivity) hMB1_nn).trans_eq (by ring)
  have ht2 : ‖coeffB2 ϕ m q x * (z : ℂ) ^ (q + 4)‖ ≤
      MB2 * absK28 (q + 4) * Real.exp ((1 / 28 : ℝ) * z ^ 2) := by
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul hMB2 hzp4 (by positivity) hMB2_nn).trans_eq (by ring)
  have ht3 : ‖sigmaIndicator q * coeffB1 ϕ m q x ^ 2 * (z : ℂ) ^ (2 * q + 6) / 2‖ ≤
      (1 / 2) * MB1 ^ 2 * absK28 (2 * q + 6) * Real.exp ((1 / 28 : ℝ) * z ^ 2) := by
    simp only [norm_div, Complex.norm_ofNat, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs]
    have h1 : ‖sigmaIndicator q‖ * ‖coeffB1 ϕ m q x‖ ^ 2 * |z| ^ (2 * q + 6) / 2 ≤
        1 * MB1 ^ 2 * (absK28 (2 * q + 6) * Real.exp ((1 / 28 : ℝ) * z ^ 2)) / 2 := by gcongr
    exact h1.trans_eq (by ring)
  have h23 := (norm_add_le _ _).trans (add_le_add ht2 ht3)
  have h23' : ‖(beamWidth ϕ m ω x : ℂ) * (coeffB2 ϕ m q x * (z : ℂ) ^ (q + 4) +
      sigmaIndicator q * coeffB1 ϕ m q x ^ 2 * (z : ℂ) ^ (2 * q + 6) / 2)‖ ≤
      η_max * (MB2 * absK28 (q + 4) * Real.exp ((1 / 28 : ℝ) * z ^ 2) +
        (1 / 2) * MB1 ^ 2 * absK28 (2 * q + 6) * Real.exp ((1 / 28 : ℝ) * z ^ 2)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη_pos]
    exact mul_le_mul hη_le h23 (norm_nonneg _) hη_max
  exact (add_le_add ht1 h23').trans_eq (by ring)

private lemma bounded_taylor_coeffs {Ak ϕ : ℝ × ℝ → ℂ} {X : ℝ → ℝ} {p q qa : ℕ}
    {pbar C_A2 c₀X c₁X c₀φ c₁φ : ℝ} (hp : 2 ≤ p)
    (hAk_cd : ContDiff ℝ (p + qa + 2 : ℕ) Ak)
    (hAk_bd : ∀ j ≤ p + qa + 2, ∃ B : ℝ, ∀ z : ℝ × ℝ, ‖iteratedFDeriv ℝ j Ak z‖ ≤ B)
    (hϕ_cd : ContDiff ℝ (p + q + 4 : ℕ) ϕ)
    (hX_cd : ContDiff ℝ (p + 1 : ℕ) X)
    (hX_bd : ∀ j : ℕ, 1 ≤ j → j ≤ p + 1 → ∃ B : ℝ, ∀ s : ℝ, |iteratedDeriv j X s| ≤ B)
    (hA2 : AssumpA2 ϕ X p q pbar C_A2) (hA3 : AssumpA3 X c₀X c₁X) (hA4 : AssumpA4 ϕ X c₀φ c₁φ) :
    let m : ℝ → ℝ := (contDiffDiffeomorph_of_deriv_bounds hA3.1 hX_cd hA3.2).symm
    ∃ MA0 Mb1 Ma1 Ma2 MB1 MB2 Mc2 Mm1 Mm2 : ℝ,
      0 ≤ MA0 ∧ 0 ≤ Mb1 ∧ 0 ≤ Ma1 ∧ 0 ≤ Ma2 ∧ 0 ≤ MB1 ∧ 0 ≤ MB2 ∧ 0 ≤ Mc2 ∧ 0 ≤ Mm1 ∧
      0 ≤ Mm2 ∧ (∀ x : ℝ, ‖Ak (x, m x)‖ ≤ MA0) ∧ (∀ x : ℝ, ‖bTilde Ak m 1 x‖ ≤ Mb1) ∧
      (∀ x : ℝ, ‖coeffA1 Ak m qa x‖ ≤ Ma1) ∧ (∀ x : ℝ, ‖coeffA2 Ak m qa x‖ ≤ Ma2) ∧
      (∀ x : ℝ, ‖coeffB1 ϕ m q x‖ ≤ MB1) ∧ (∀ x : ℝ, ‖coeffB2 ϕ m q x‖ ≤ MB2) ∧
      (∀ x : ℝ, ‖coeffC2 ϕ m q x‖ ≤ Mc2) ∧ (∀ x : ℝ, |deriv m x| ≤ Mm1) ∧
      (∀ x : ℝ, |deriv (deriv m) x| ≤ Mm2) := by
  intro m
  obtain ⟨hm_cd, hm_inv, _, hm_bd⟩ := bounded_iteratedDeriv_inv_symm hA3 hX_cd hX_bd
  obtain ⟨BA0, hBA0⟩ := hAk_bd 0 (Nat.zero_le _)
  obtain ⟨Bb1, hBb1⟩ := bounded_bTilde hAk_cd hAk_bd hm_cd hm_bd 1 (by omega) (by omega)
  obtain ⟨Ba1, hBa1⟩ := bounded_coeffA1 (m := m) (by omega : qa + 1 ≤ p + qa + 2) hAk_cd hAk_bd
  obtain ⟨Ba2, hBa2⟩ := bounded_coeffA2 (by omega : qa + 2 ≤ p + qa + 2) (by omega : 1 ≤ p + 1)
    hAk_cd hAk_bd hm_cd hm_bd
  obtain ⟨B1, hB1⟩ := bounded_coeffB1 hϕ_cd hA2 hA4 hm_inv
  obtain ⟨B2, hB2⟩ := bounded_coeffB2 (by omega : 1 ≤ p + 1) hϕ_cd hA2 hA4 hm_inv hm_cd hm_bd
  obtain ⟨Bc2, hBc2⟩ := bounded_coeffC2 hp (by omega : 3 ≤ p + 1) hϕ_cd hA2 hA4 hm_inv hm_cd hm_bd
  obtain ⟨Bm1, hBm1⟩ := hm_bd 1 le_rfl (by omega)
  obtain ⟨Bm2, hBm2⟩ := hm_bd 2 (by norm_num) (by omega)
  refine ⟨max BA0 0, max Bb1 0, max Ba1 0, max Ba2 0, max B1 0, max B2 0, max Bc2 0,
    max Bm1 0, max Bm2 0, le_max_right _ _, le_max_right _ _, le_max_right _ _,
    le_max_right _ _, le_max_right _ _, le_max_right _ _, le_max_right _ _,
    le_max_right _ _, le_max_right _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; have h0 := hBA0 (x, m x); rw [norm_iteratedFDeriv_zero] at h0
    exact h0.trans (le_max_left _ _)
  · exact fun x ↦ (hBb1 x).trans (le_max_left _ _)
  · exact fun x ↦ (hBa1 x).trans (le_max_left _ _)
  · exact fun x ↦ (hBa2 x).trans (le_max_left _ _)
  · exact fun x ↦ (hB1 x).trans (le_max_left _ _)
  · exact fun x ↦ (hB2 x).trans (le_max_left _ _)
  · exact fun x ↦ (hBc2 x).trans (le_max_left _ _)
  · exact fun x ↦ by rw [← iteratedDeriv_one]; exact (hBm1 x).trans (le_max_left _ _)
  · intro x
    rw [show deriv (deriv m) x = iteratedDeriv 2 m x by
      rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]]
    exact (hBm2 x).trans (le_max_left _ _)

private lemma tail_integral_bound {f : ℝ → ℂ} {K a η α : ℝ}
    (ha : 0 < a) (ha1 : 0 < a - 1 / 28) (hK : 0 ≤ K) (hη : 0 < η) (hα : 0 < α)
    (hf_cont : Continuous f) (hf_bd : ∀ z : ℝ, ‖f z‖ ≤ K * Real.exp (-a * z ^ 2)) :
    let S_z : Set ℝ := {z : ℝ | |z| ≤ α / η}
    ‖(∫ z : ℝ, f z) - (∫ z in S_z, f z)‖ ≤
      ((K * absK28 2 / α ^ 2) * √(Real.pi / (a - 1 / 28))) * η ^ 2 := by
  intro S_z
  have hf_int : Integrable f := integrable_of_norm_le_mul_exp_neg_sq ha hf_cont hf_bd
  have hSz_meas : MeasurableSet S_z := by
    rw [show S_z = Icc (-(α / η)) (α / η) by ext z; simp [S_z, abs_le]]
    exact measurableSet_Icc
  rw [sub_eq_of_eq_add' (integral_add_compl hSz_meas hf_int).symm]
  have hg : Integrable (fun z : ℝ ↦
      (K * absK28 2 / α ^ 2) * η ^ 2 * Real.exp (-(a - 1 / 28) * z ^ 2)) := by
    simpa using (integrable_abs_pow_mul_exp_neg_sq 0 ha1).const_mul ((K * absK28 2 / α ^ 2) * η ^ 2)
  have hk2 := absK28_nonneg 2
  calc ‖∫ z in S_zᶜ, f z‖ ≤ ∫ z in S_zᶜ, ‖f z‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z in S_zᶜ, (K * absK28 2 / α ^ 2) * η ^ 2 * Real.exp (-(a - 1 / 28) * z ^ 2) := by
        refine setIntegral_mono_on hf_int.integrableOn.norm hg.integrableOn hSz_meas.compl ?_
        intro z hz
        have hgt : α / η < |z| := not_le.mp hz
        have hsq : α ^ 2 / η ^ 2 < z ^ 2 := by
          have h1 := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 2 ≠ 0)
          rwa [div_pow, sq_abs] at h1
        have h1le : 1 ≤ (η ^ 2 / α ^ 2) * z ^ 2 := by
          have hlt := (div_lt_iff₀ (sq_pos_of_pos hη)).mp hsq
          calc 1 = α ^ 2 / α ^ 2 := (div_self (sq_pos_of_pos hα).ne').symm
            _ ≤ (z ^ 2 * η ^ 2) / α ^ 2 := div_le_div_of_nonneg_right hlt.le (sq_nonneg α)
            _ = (η ^ 2 / α ^ 2) * z ^ 2 := by ring
        have hz2 : z ^ 2 ≤ absK28 2 * Real.exp ((1 / 28 : ℝ) * z ^ 2) := by
          simpa [sq_abs] using abs_pow_le_absK28 2 z
        have hexp : Real.exp (-a * z ^ 2) * Real.exp ((1 / 28 : ℝ) * z ^ 2) =
            Real.exp (-(a - 1 / 28) * z ^ 2) := by rw [← Real.exp_add]; congr 1; ring
        calc ‖f z‖ ≤ K * Real.exp (-a * z ^ 2) * 1 := by linarith [hf_bd z]
          _ ≤ K * Real.exp (-a * z ^ 2) *
                ((η ^ 2 / α ^ 2) * (absK28 2 * Real.exp ((1 / 28 : ℝ) * z ^ 2))) :=
              mul_le_mul_of_nonneg_left
                (h1le.trans (mul_le_mul_of_nonneg_left hz2 (by positivity))) (by positivity)
          _ = (K * absK28 2 / α ^ 2) * η ^ 2 *
                (Real.exp (-a * z ^ 2) * Real.exp ((1 / 28 : ℝ) * z ^ 2)) := by ring
          _ = _ := by rw [hexp]
    _ ≤ ∫ z : ℝ, (K * absK28 2 / α ^ 2) * η ^ 2 * Real.exp (-(a - 1 / 28) * z ^ 2) :=
        setIntegral_le_integral hg (Eventually.of_forall fun z ↦ by positivity)
    _ = ((K * absK28 2 / α ^ 2) * √(Real.pi / (a - 1 / 28))) * η ^ 2 := by
        rw [MeasureTheory.integral_const_mul, integral_gaussian]; ring

/-- Whole-line version of `est1`: extends the truncated approximant integrals over
`|z| ≤ α / η` to all of `ℝ` up to exponentially small Gaussian tails. -/
theorem est1_univ {Ak ϕ : ℝ × ℝ → ℂ} {X : ℝ → ℝ} {p q qa : ℕ}
    {pbar C_A2 c₀X c₁X c₀φ c₁φ c₂ : ℝ}
    (hqa : qa ≤ q) (hp : 2 ≤ p)
    (hAk_cd : ContDiff ℝ (p + qa + 2 : ℕ) Ak)
    (hAk_bd : ∀ j ≤ p + qa + 2, ∃ B : ℝ, ∀ z : ℝ × ℝ, ‖iteratedFDeriv ℝ j Ak z‖ ≤ B)
    (hϕ_cd : ContDiff ℝ (p + q + 4 : ℕ) ϕ)
    (hX_cd : ContDiff ℝ (p + 1 : ℕ) X)
    (hX_bd : ∀ j : ℕ, 1 ≤ j → j ≤ p + 1 → ∃ B : ℝ, ∀ s : ℝ, |iteratedDeriv j X s| ≤ B)
    (hA2 : AssumpA2 ϕ X p q pbar C_A2) (hA3 : AssumpA3 X c₀X c₁X)
    (hA4 : AssumpA4 ϕ X c₀φ c₁φ) (hCR : IsCentralRayPhase ϕ X) (hc2 : 0 < c₂) :
    let m : ℝ → ℝ := (contDiffDiffeomorph_of_deriv_bounds hA3.1 hX_cd hA3.2).symm
    ∃ α₀ > 0, ∀ (α : ℝ) (cutoff : ℝ → ℝ), 0 < α → α ≤ α₀ → AssumpA5 α cutoff →
      ∃ C > 0, ∀ ω x : ℝ, c₂ ≤ ω →
        let η : ℝ := beamWidth ϕ m ω x
        ‖barTaylorError Ak ϕ X cutoff q qa ω x -
            (Real.sqrt ω : ℂ) * (η : ℂ) * (η : ℂ) ^ (qa + 1) *
              (∫ z : ℝ,
                DApproxA Ak ϕ m qa ω x z * CApprox ϕ m q ω x z * (mApprox ϕ m ω x z : ℂ)) -
            (Real.sqrt ω : ℂ) * (η : ℂ) * (η : ℂ) ^ (q + 1) *
              (∫ z : ℝ,
                AApprox Ak ϕ m ω x z * BApprox ϕ m q ω x z * CApprox ϕ m q ω x z *
                  (mApprox ϕ m ω x z : ℂ))‖ ≤
          C * Real.sqrt ω * η * η ^ (qa + 3) := by
  intro m
  obtain ⟨_, hm_inv, _, _⟩ := bounded_iteratedDeriv_inv_symm hA3 hX_cd hX_bd
  obtain ⟨MA0, Mb1, Ma1, Ma2, MB1, MB2, Mc2, Mm1, Mm2,
    hMA0n, hMb1n, hMa1n, hMa2n, hMB1n, hMB2n, hMc2n, hMm1n, hMm2n,
    ha0, hb1, ha1, ha2, hcb1, hcb2, hcc2, hdm1, hdm2⟩ :=
    bounded_taylor_coeffs hp hAk_cd hAk_bd hϕ_cd hX_cd hX_bd hA2 hA3 hA4
  obtain ⟨α₀, hα₀_pos, hest1⟩ :=
    est1 hqa hp hAk_cd hAk_bd hϕ_cd hX_cd hX_bd hA2 hA3 hA4 hCR hc2
  let η_max : ℝ := (c₂ * c₀φ) ^ (-(1 / 2 : ℝ))
  have hη_max_pos : 0 < η_max := Real.rpow_pos_of_pos (mul_pos hc2 hA4.1) _
  let M_C := 1 + Mc2 * η_max * absK28 3
  let M_m := Mm1 + η_max * Mm2 * absK28 1
  let M_A := MA0 + η_max * Mb1 * absK28 1
  let cDA := Ma1 * absK28 (qa + 1) + η_max * Ma2 * absK28 (qa + 2)
  let cB := MB1 * absK28 (q + 3) + η_max * MB2 * absK28 (q + 4) +
    η_max * ((1 / 2) * MB1 ^ 2) * absK28 (2 * q + 6)
  let K₁ := cDA * M_C * M_m
  let K₂ := M_A * cB * M_C * M_m
  have hk1 := absK28_nonneg 1; have hk3 := absK28_nonneg 3
  have hkqa1 := absK28_nonneg (qa + 1); have hkqa2 := absK28_nonneg (qa + 2)
  have hkq3 := absK28_nonneg (q + 3); have hkq4 := absK28_nonneg (q + 4)
  have hk2q6 := absK28_nonneg (2 * q + 6)
  have hK1_nn : 0 ≤ K₁ := by dsimp only [K₁, cDA, M_C, M_m]; positivity
  have hK2_nn : 0 ≤ K₂ := by dsimp only [K₂, M_A, cB, M_C, M_m]; positivity
  refine ⟨α₀, hα₀_pos, fun α cutoff hα hα_le hA5 ↦ ?_⟩
  obtain ⟨C₁, _, hC₁⟩ := hest1 α cutoff hα hα_le hA5
  let T₁ := (K₁ * absK28 2 / α ^ 2) * √(Real.pi / (11 / 28 - 1 / 28 : ℝ))
  let T₂ := (K₂ * absK28 2 / α ^ 2) * √(Real.pi / (5 / 14 - 1 / 28 : ℝ))
  let C := C₁ + T₁ + η_max ^ (q - qa) * T₂ + 1
  have hk2 := absK28_nonneg 2
  have hT1_nn : 0 ≤ T₁ := by dsimp only [T₁]; positivity
  have hT2_nn : 0 ≤ T₂ := by dsimp only [T₂]; positivity
  refine ⟨C, by dsimp only [C]; positivity, fun ω x hω ↦ ?_⟩
  have hω_pos : 0 < ω := hc2.trans_le hω
  have him_bounds := hA4.imPhiXX_bounds hm_inv x
  let η : ℝ := beamWidth ϕ m ω x
  have hη_pos : 0 < η := beamWidth_pos hω_pos (hA4.1.trans_le him_bounds.1)
  have hη_le : η ≤ η_max := beamWidth_le_eta_max hc2 hA4.1 hω him_bounds.1
  have him0 : (ϕ (x, m x)).im = 0 := by have hcr := (hCR (m x)).1; rwa [hm_inv x] at hcr
  let f₁ : ℝ → ℂ := fun z ↦ DApproxA Ak ϕ m qa ω x z * CApprox ϕ m q ω x z * (mApprox ϕ m ω x z : ℂ)
  let f₂ : ℝ → ℂ := fun z ↦
    AApprox Ak ϕ m ω x z * BApprox ϕ m q ω x z * CApprox ϕ m q ω x z * (mApprox ϕ m ω x z : ℂ)
  have htail1 := tail_integral_bound (f := f₁) (a := (11 / 28 : ℝ)) (by norm_num) (by norm_num)
    hK1_nn hη_pos hα (continuous_integrand1 Ak ϕ m q qa ω x) fun z ↦ by
    dsimp only [f₁, K₁]; rw [norm_mul, norm_mul]
    have hexp : Real.exp ((1 / 28 : ℝ) * z ^ 2) * Real.exp (-(13 / 28 : ℝ) * z ^ 2) *
        Real.exp ((1 / 28 : ℝ) * z ^ 2) = Real.exp (-(11 / 28 : ℝ) * z ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hD := norm_DApproxA_univ_le hη_pos hη_le (ha1 x) (ha2 x) z
    have hC := norm_CApprox_univ_le him0 hη_pos hη_le (hcc2 x) hMc2n z
    have hm := norm_mApprox_univ_le hη_pos hη_le (hdm1 x) (hdm2 x) hMm1n z
    calc ‖DApproxA Ak ϕ m qa ω x z‖ * ‖CApprox ϕ m q ω x z‖ * ‖(mApprox ϕ m ω x z : ℂ)‖
        ≤ (cDA * Real.exp ((1 / 28 : ℝ) * z ^ 2)) * (M_C * Real.exp (-(13 / 28 : ℝ) * z ^ 2)) *
            (M_m * Real.exp ((1 / 28 : ℝ) * z ^ 2)) := by gcongr
      _ = cDA * M_C * M_m * Real.exp (-(11 / 28 : ℝ) * z ^ 2) := by rw [← hexp]; ring
  have htail2 := tail_integral_bound (f := f₂) (a := (5 / 14 : ℝ)) (by norm_num) (by norm_num)
    hK2_nn hη_pos hα (continuous_integrand2 Ak ϕ m q ω x) fun z ↦ by
    dsimp only [f₂, K₂]; rw [norm_mul, norm_mul, norm_mul]
    have hexp : Real.exp ((1 / 28 : ℝ) * z ^ 2) * Real.exp ((1 / 28 : ℝ) * z ^ 2) *
        Real.exp (-(13 / 28 : ℝ) * z ^ 2) * Real.exp ((1 / 28 : ℝ) * z ^ 2) =
        Real.exp (-(5 / 14 : ℝ) * z ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hA := norm_AApprox_univ_le hη_pos hη_le (ha0 x) (hb1 x) hMA0n z
    have hB := norm_BApprox_univ_le hη_pos hη_le (hcb1 x) (hcb2 x) hMB1n hMB2n z
    have hC := norm_CApprox_univ_le him0 hη_pos hη_le (hcc2 x) hMc2n z
    have hm := norm_mApprox_univ_le hη_pos hη_le (hdm1 x) (hdm2 x) hMm1n z
    calc ‖AApprox Ak ϕ m ω x z‖ * ‖BApprox ϕ m q ω x z‖ * ‖CApprox ϕ m q ω x z‖ *
          ‖(mApprox ϕ m ω x z : ℂ)‖
        ≤ (M_A * Real.exp ((1 / 28 : ℝ) * z ^ 2)) * (cB * Real.exp ((1 / 28 : ℝ) * z ^ 2)) *
            (M_C * Real.exp (-(13 / 28 : ℝ) * z ^ 2)) *
            (M_m * Real.exp ((1 / 28 : ℝ) * z ^ 2)) := by gcongr
      _ = M_A * cB * M_C * M_m * Real.exp (-(5 / 14 : ℝ) * z ^ 2) := by rw [← hexp]; ring
  have h1 := hC₁ ω x hω
  dsimp only at h1 ⊢
  let S_z : Set ℝ := {z : ℝ | |z| ≤ α / η}
  let c₁ : ℂ := (Real.sqrt ω : ℂ) * (η : ℂ) * (η : ℂ) ^ (qa + 1)
  let c₂c : ℂ := (Real.sqrt ω : ℂ) * (η : ℂ) * (η : ℂ) ^ (q + 1)
  have hc1_norm : ‖c₁‖ = Real.sqrt ω * η * η ^ (qa + 1) := by
    simp only [c₁, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg ω), abs_of_pos hη_pos]
  have hc2_norm : ‖c₂c‖ = Real.sqrt ω * η * η ^ (q + 1) := by
    simp only [c₂c, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg ω), abs_of_pos hη_pos]
  have hηq_le : η ^ (q + 3) ≤ η_max ^ (q - qa) * η ^ (qa + 3) := by
    rw [show q + 3 = (q - qa) + (qa + 3) by omega, pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hη_pos.le hη_le _) (by positivity)
  have hb1 : ‖c₁ * ((∫ z : ℝ, f₁ z) - (∫ z in S_z, f₁ z))‖ ≤
      T₁ * Real.sqrt ω * η * η ^ (qa + 3) := by
    rw [norm_mul, hc1_norm]
    calc Real.sqrt ω * η * η ^ (qa + 1) * ‖(∫ z : ℝ, f₁ z) - (∫ z in S_z, f₁ z)‖
        ≤ Real.sqrt ω * η * η ^ (qa + 1) * (T₁ * η ^ 2) := by gcongr
      _ = T₁ * Real.sqrt ω * η * η ^ (qa + 3) := by ring
  have hb2 : ‖c₂c * ((∫ z : ℝ, f₂ z) - (∫ z in S_z, f₂ z))‖ ≤
      (η_max ^ (q - qa) * T₂) * Real.sqrt ω * η * η ^ (qa + 3) := by
    rw [norm_mul, hc2_norm]
    calc Real.sqrt ω * η * η ^ (q + 1) * ‖(∫ z : ℝ, f₂ z) - (∫ z in S_z, f₂ z)‖
        ≤ Real.sqrt ω * η * η ^ (q + 1) * (T₂ * η ^ 2) := by gcongr
      _ = T₂ * Real.sqrt ω * η * η ^ (q + 3) := by ring
      _ ≤ T₂ * Real.sqrt ω * η * (η_max ^ (q - qa) * η ^ (qa + 3)) := by gcongr
      _ = (η_max ^ (q - qa) * T₂) * Real.sqrt ω * η * η ^ (qa + 3) := by ring
  have hsplit : barTaylorError Ak ϕ X cutoff q qa ω x - c₁ * (∫ z : ℝ, f₁ z) -
        c₂c * (∫ z : ℝ, f₂ z) =
      (barTaylorError Ak ϕ X cutoff q qa ω x - c₁ * (∫ z in S_z, f₁ z) -
        c₂c * (∫ z in S_z, f₂ z)) -
      c₁ * ((∫ z : ℝ, f₁ z) - (∫ z in S_z, f₁ z)) -
      c₂c * ((∫ z : ℝ, f₂ z) - (∫ z in S_z, f₂ z)) := by ring
  change ‖barTaylorError Ak ϕ X cutoff q qa ω x - c₁ * (∫ z : ℝ, f₁ z) -
      c₂c * (∫ z : ℝ, f₂ z)‖ ≤ C * Real.sqrt ω * η * η ^ (qa + 3)
  rw [hsplit]
  refine ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 hb1))
    hb2)).trans ?_
  have hle : C₁ + T₁ + η_max ^ (q - qa) * T₂ ≤ C := by dsimp only [C]; linarith
  calc C₁ * Real.sqrt ω * η * η ^ (qa + 3) + T₁ * Real.sqrt ω * η * η ^ (qa + 3) +
        (η_max ^ (q - qa) * T₂) * Real.sqrt ω * η * η ^ (qa + 3)
      = (C₁ + T₁ + η_max ^ (q - qa) * T₂) * Real.sqrt ω * η * η ^ (qa + 3) := by ring
    _ ≤ C * Real.sqrt ω * η * η ^ (qa + 3) := by gcongr

private lemma integral_I1_univ_eq {Ak ϕ : ℝ × ℝ → ℂ} {m : ℝ → ℝ} {q qa : ℕ}
    {ω x η_max Ma1 Ma2 Mc2 Mm1 Mm2 : ℝ}
    (hη_pos : 0 < beamWidth ϕ m ω x) (hη_le : beamWidth ϕ m ω x ≤ η_max)
    (hMa1 : ‖coeffA1 Ak m qa x‖ ≤ Ma1) (hMa2 : ‖coeffA2 Ak m qa x‖ ≤ Ma2)
    (hMc2 : ‖coeffC2 ϕ m q x‖ ≤ Mc2) (hMm1 : |deriv m x| ≤ Mm1)
    (hMm2 : |deriv (deriv m) x| ≤ Mm2) (hMa1_nn : 0 ≤ Ma1) (hMa2_nn : 0 ≤ Ma2)
    (hMc2_nn : 0 ≤ Mc2) (hMm1_nn : 0 ≤ Mm1) (hMm2_nn : 0 ≤ Mm2) :
    ∃ R₁ : ℂ,
      ‖R₁‖ ≤ (Ma2 * Mm2 * absK28 (qa + 3) + (Ma2 * Mc2 * Mm1 + Ma1 * Mc2 * Mm2) *
          absK28 (qa + 5) + η_max * Ma2 * Mc2 * Mm2 * absK28 (qa + 6)) *
          √(Real.pi / (13 / 28 : ℝ)) ∧
      ∫ z : ℝ, DApproxA Ak ϕ m qa ω x z * CApprox ϕ m q ω x z * (mApprox ϕ m ω x z : ℂ) =
        Complex.exp (Complex.I * (ω : ℂ) * ϕ (x, m x)) *
          (termE11 Ak ϕ m qa x + (beamWidth ϕ m ω x : ℂ) * termE12 Ak ϕ m q qa x +
            (beamWidth ϕ m ω x : ℂ) ^ 2 * R₁) := by
  let η : ℝ := beamWidth ϕ m ω x
  have hη_max : 0 ≤ η_max := hη_pos.le.trans hη_le
  let a1 := coeffA1 Ak m qa x; let a2 := coeffA2 Ak m qa x
  let c2 := coeffC2 ϕ m q x; let c1 := coeffC1 ϕ m x
  let dm : ℂ := ((deriv m x : ℝ) : ℂ); let dm2 : ℂ := ((deriv (deriv m) x : ℝ) : ℂ)
  let E_z : ℝ → ℂ := fun z ↦ gaussianWeight c1 z
  let rem1 : ℝ → ℂ := fun z ↦
    ((a2 * dm2 * (z : ℂ) ^ (qa + 3) + a2 * c2 * dm * (z : ℂ) ^ (qa + 5) +
      a1 * c2 * dm2 * (z : ℂ) ^ (qa + 5)) + (η : ℂ) * a2 * c2 * dm2 * (z : ℂ) ^ (qa + 6)) * E_z z
  have hrem1_cont : Continuous rem1 := by
    have hE : Continuous E_z := by
      simp_rw [E_z, gaussianWeight]
      exact Complex.continuous_exp.comp
        ((continuous_const.mul ((Complex.continuous_ofReal.comp continuous_id).pow 2)).sub
          (((Complex.continuous_ofReal.comp continuous_id).pow 2).div_const 2))
    refine (((((continuous_const.mul ((Complex.continuous_ofReal.comp continuous_id).pow
      (qa + 3))).add (continuous_const.mul ((Complex.continuous_ofReal.comp continuous_id).pow
      (qa + 5)))).add (continuous_const.mul ((Complex.continuous_ofReal.comp continuous_id).pow
      (qa + 5)))).add (continuous_const.mul ((Complex.continuous_ofReal.comp continuous_id).pow
      (qa + 6))))).mul hE
  let M_R1 : ℝ := Ma2 * Mm2 * absK28 (qa + 3) +
    (Ma2 * Mc2 * Mm1 + Ma1 * Mc2 * Mm2) * absK28 (qa + 5) +
    η_max * Ma2 * Mc2 * Mm2 * absK28 (qa + 6)
  have hrem1_bd : ∀ z : ℝ, ‖rem1 z‖ ≤ M_R1 * Real.exp (-(13 / 28 : ℝ) * z ^ 2) := fun z ↦ by
    dsimp only [rem1]
    rw [norm_mul, norm_gaussianWeight]
    have hexp : Real.exp ((1 / 28 : ℝ) * z ^ 2) * Real.exp (-z ^ 2 / 2) =
        Real.exp (-(13 / 28 : ℝ) * z ^ 2) := by rw [← Real.exp_add]; congr 1; ring
    have hdm : ‖dm‖ ≤ Mm1 := by simpa [dm] using hMm1
    have hdm2 : ‖dm2‖ ≤ Mm2 := by simpa [dm2] using hMm2
    have hz3 := abs_pow_le_absK28 (qa + 3) z
    have hz5 := abs_pow_le_absK28 (qa + 5) z
    have hz6 := abs_pow_le_absK28 (qa + 6) z
    have hk3 := absK28_nonneg (qa + 3); have hk5 := absK28_nonneg (qa + 5)
    have hk6 := absK28_nonneg (qa + 6)
    have h123 : ‖a2 * dm2 * (z : ℂ) ^ (qa + 3) + a2 * c2 * dm * (z : ℂ) ^ (qa + 5) +
          a1 * c2 * dm2 * (z : ℂ) ^ (qa + 5)‖ ≤
        (Ma2 * Mm2 * absK28 (qa + 3) + (Ma2 * Mc2 * Mm1 + Ma1 * Mc2 * Mm2) *
          absK28 (qa + 5)) * Real.exp ((1 / 28 : ℝ) * z ^ 2) := by
      refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      calc ‖a2‖ * ‖dm2‖ * |z| ^ (qa + 3) + ‖a2‖ * ‖c2‖ * ‖dm‖ * |z| ^ (qa + 5) +
            ‖a1‖ * ‖c2‖ * ‖dm2‖ * |z| ^ (qa + 5)
          ≤ Ma2 * Mm2 * (absK28 (qa + 3) * Real.exp ((1 / 28 : ℝ) * z ^ 2)) +
              Ma2 * Mc2 * Mm1 * (absK28 (qa + 5) * Real.exp ((1 / 28 : ℝ) * z ^ 2)) +
              Ma1 * Mc2 * Mm2 * (absK28 (qa + 5) * Real.exp ((1 / 28 : ℝ) * z ^ 2)) := by gcongr
        _ = _ := by ring
    have h4 : ‖(η : ℂ) * a2 * c2 * dm2 * (z : ℂ) ^ (qa + 6)‖ ≤
        (η_max * Ma2 * Mc2 * Mm2 * absK28 (qa + 6)) * Real.exp ((1 / 28 : ℝ) * z ^ 2) := by
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos hη_pos]
      calc η * ‖a2‖ * ‖c2‖ * ‖dm2‖ * |z| ^ (qa + 6)
          ≤ η_max * Ma2 * Mc2 * Mm2 *
              (absK28 (qa + 6) * Real.exp ((1 / 28 : ℝ) * z ^ 2)) := by gcongr
        _ = _ := by ring
    have hpoly : ‖a2 * dm2 * (z : ℂ) ^ (qa + 3) + a2 * c2 * dm * (z : ℂ) ^ (qa + 5) +
          a1 * c2 * dm2 * (z : ℂ) ^ (qa + 5) +
          (η : ℂ) * a2 * c2 * dm2 * (z : ℂ) ^ (qa + 6)‖ ≤
        M_R1 * Real.exp ((1 / 28 : ℝ) * z ^ 2) :=
      ((norm_add_le _ _).trans (add_le_add h123 h4)).trans_eq (by dsimp only [M_R1]; ring)
    calc ‖_‖ * Real.exp (-z ^ 2 / 2)
        ≤ (M_R1 * Real.exp ((1 / 28 : ℝ) * z ^ 2)) * Real.exp (-z ^ 2 / 2) := by gcongr
      _ = M_R1 * Real.exp (-(13 / 28 : ℝ) * z ^ 2) := by rw [mul_assoc, hexp]
  have hrem1_int : Integrable rem1 :=
    integrable_of_norm_le_mul_exp_neg_sq (by norm_num) hrem1_cont hrem1_bd
  refine ⟨∫ z : ℝ, rem1 z,
    norm_integral_le_of_norm_le_mul_exp_neg_sq (by norm_num) hrem1_cont hrem1_bd, ?_⟩
  have hint_z : ∀ k : ℕ, Integrable (fun z : ℝ ↦ (z : ℂ) ^ k * E_z z) :=
    fun k ↦ integrable_zpow_mul_cexp_c1 k c1
  have hpw : ∀ z : ℝ,
      DApproxA Ak ϕ m qa ω x z * CApprox ϕ m q ω x z * (mApprox ϕ m ω x z : ℂ) =
        Complex.exp (Complex.I * (ω : ℂ) * ϕ (x, m x)) *
          ((a1 * dm) * ((z : ℂ) ^ (qa + 1) * E_z z) +
            (η : ℂ) * ((a2 * dm) * ((z : ℂ) ^ (qa + 2) * E_z z) +
              (a1 * dm2) * ((z : ℂ) ^ (qa + 2) * E_z z) +
              (a1 * c2 * dm) * ((z : ℂ) ^ (qa + 4) * E_z z)) +
            (η : ℂ) ^ 2 * rem1 z) := fun z ↦ by
    rw [DApproxA_def, CApprox_def, mApprox_def]
    have hE : Complex.exp (Complex.I * (ω : ℂ) * ϕ (x, m x) +
          Complex.I * (z : ℂ) ^ 2 * (c1 : ℂ) - (z : ℂ) ^ 2 / 2) =
        Complex.exp (Complex.I * (ω : ℂ) * ϕ (x, m x)) * E_z z := by
      dsimp only [E_z, gaussianWeight]; rw [← Complex.exp_add]; congr 1; ring
    rw [hE]; push_cast; dsimp only [rem1, η, a1, a2, c2, c1, dm, dm2]; ring
  simp_rw [hpw, MeasureTheory.integral_const_mul]
  congr 1
  have hL1 : Integrable (fun z : ℝ ↦ (a1 * dm) * ((z : ℂ) ^ (qa + 1) * E_z z)) :=
    (hint_z (qa + 1)).const_mul _
  have hL2a : Integrable (fun z : ℝ ↦ (a2 * dm) * ((z : ℂ) ^ (qa + 2) * E_z z)) :=
    (hint_z (qa + 2)).const_mul _
  have hL2b : Integrable (fun z : ℝ ↦ (a1 * dm2) * ((z : ℂ) ^ (qa + 2) * E_z z)) :=
    (hint_z (qa + 2)).const_mul _
  have hL2c : Integrable (fun z : ℝ ↦ (a1 * c2 * dm) * ((z : ℂ) ^ (qa + 4) * E_z z)) :=
    (hint_z (qa + 4)).const_mul _
  have hL2 : Integrable (fun z : ℝ ↦ (η : ℂ) * ((a2 * dm) * ((z : ℂ) ^ (qa + 2) * E_z z) +
      (a1 * dm2) * ((z : ℂ) ^ (qa + 2) * E_z z) +
      (a1 * c2 * dm) * ((z : ℂ) ^ (qa + 4) * E_z z))) :=
    ((hL2a.add hL2b).add hL2c).const_mul _
  have h_sum1 := integral_add (hL1.add hL2) (hrem1_int.const_mul ((η : ℂ) ^ 2))
  have h_sum2 := integral_add hL1 hL2
  have h_sum3 := integral_add (hL2a.add hL2b) hL2c
  have h_sum4 := integral_add hL2a hL2b
  dsimp only [Pi.add_apply] at h_sum1 h_sum3
  change (∫ z : ℝ, ((a1 * dm) * ((z : ℂ) ^ (qa + 1) * E_z z) +
      (η : ℂ) * ((a2 * dm) * ((z : ℂ) ^ (qa + 2) * E_z z) +
        (a1 * dm2) * ((z : ℂ) ^ (qa + 2) * E_z z) +
        (a1 * c2 * dm) * ((z : ℂ) ^ (qa + 4) * E_z z))) + (η : ℂ) ^ 2 * rem1 z) = _
  rw [h_sum1, h_sum2, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    h_sum3, h_sum4, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  have hgm : ∀ k : ℕ, ∫ z : ℝ, (z : ℂ) ^ k * E_z z = gaussianMoment k c1 :=
    fun k ↦ (gaussianMoment_def k c1).symm
  rw [hgm (qa + 1), hgm (qa + 2), hgm (qa + 4), termE11_def, termE12_def]
  dsimp only [a1, a2, c2, c1, dm, dm2, η]; ring

private lemma norm_prod3_e_le {a b c : ℂ} {A B C e : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (he : 1 ≤ e) (ha : ‖a‖ ≤ A * e) (hb : ‖b‖ ≤ B * e) (hc : ‖c‖ ≤ C * e) :
    ‖a * b * c‖ ≤ (A * B * C) * e ^ 4 := by
  have he3 : e ^ 3 ≤ e ^ 4 := by
    calc e ^ 3 = e ^ 3 * 1 := by ring
      _ ≤ e ^ 3 * e := by gcongr
      _ = e ^ 4 := by ring
  rw [norm_mul, norm_mul]
  calc ‖a‖ * ‖b‖ * ‖c‖ ≤ (A * e) * (B * e) * (C * e) := by gcongr
    _ = (A * B * C) * e ^ 3 := by ring
    _ ≤ (A * B * C) * e ^ 4 := by gcongr

private lemma norm_prod4_e_le {a b c d : ℂ} {A B C D e : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (_hD : 0 ≤ D) (he : 0 ≤ e)
    (ha : ‖a‖ ≤ A * e) (hb : ‖b‖ ≤ B * e) (hc : ‖c‖ ≤ C * e) (hd : ‖d‖ ≤ D * e) :
    ‖a * b * c * d‖ ≤ (A * B * C * D) * e ^ 4 := by
  rw [norm_mul, norm_mul, norm_mul]
  calc ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖ ≤ (A * e) * (B * e) * (C * e) * (D * e) := by gcongr
    _ = (A * B * C * D) * e ^ 4 := by ring

private lemma integral_I2_univ_eq {Ak ϕ : ℝ × ℝ → ℂ} {m : ℝ → ℝ} {q : ℕ}
    {ω x η_max MA0 Mb1 MB1 MB2 Mc2 Mm1 Mm2 : ℝ}
    (hη_pos : 0 < beamWidth ϕ m ω x) (hη_le : beamWidth ϕ m ω x ≤ η_max)
    (hMA0 : ‖Ak (x, m x)‖ ≤ MA0) (hMb1 : ‖bTilde Ak m 1 x‖ ≤ Mb1)
    (hMB1 : ‖coeffB1 ϕ m q x‖ ≤ MB1) (hMB2 : ‖coeffB2 ϕ m q x‖ ≤ MB2)
    (hMc2 : ‖coeffC2 ϕ m q x‖ ≤ Mc2) (hMm1 : |deriv m x| ≤ Mm1)
    (hMm2 : |deriv (deriv m) x| ≤ Mm2) (hMA0_nn : 0 ≤ MA0) (hMb1_nn : 0 ≤ Mb1)
    (hMB1_nn : 0 ≤ MB1) (hMB2_nn : 0 ≤ MB2) (hMc2_nn : 0 ≤ Mc2)
    (hMm1_nn : 0 ≤ Mm1) (hMm2_nn : 0 ≤ Mm2) :
    let B1_bd : ℝ := MB2 * absK28 (q + 4) + (1 / 2) * MB1 ^ 2 * absK28 (2 * q + 6)
    let M_R2 : ℝ :=
      (Mb1 * absK28 1) * B1_bd * Mm1 + (Mb1 * absK28 1) * (MB1 * absK28 (q + 3)) *
        (Mc2 * absK28 3) * Mm1 + MA0 * B1_bd * (Mc2 * absK28 3) * Mm1 +
      (Mb1 * absK28 1) * (MB1 * absK28 (q + 3)) * (Mm2 * absK28 1) +
      MA0 * B1_bd * (Mm2 * absK28 1) +
      MA0 * (MB1 * absK28 (q + 3)) * (Mc2 * absK28 3) * (Mm2 * absK28 1) +
      η_max * ((Mb1 * absK28 1) * B1_bd * (Mc2 * absK28 3) * Mm1 +
        (Mb1 * absK28 1) * B1_bd * (Mm2 * absK28 1) +
        (Mb1 * absK28 1) * (MB1 * absK28 (q + 3)) * (Mc2 * absK28 3) * (Mm2 * absK28 1) +
        MA0 * B1_bd * (Mc2 * absK28 3) * (Mm2 * absK28 1)) +
      η_max ^ 2 * ((Mb1 * absK28 1) * B1_bd * (Mc2 * absK28 3) * (Mm2 * absK28 1))
    ∃ R₂ : ℂ, ‖R₂‖ ≤ M_R2 * √(Real.pi / (5 / 14 : ℝ)) ∧
      ∫ z : ℝ, AApprox Ak ϕ m ω x z * BApprox ϕ m q ω x z * CApprox ϕ m q ω x z *
          (mApprox ϕ m ω x z : ℂ) =
        Complex.exp (Complex.I * (ω : ℂ) * ϕ (x, m x)) *
          (termE21 Ak ϕ m q x + (beamWidth ϕ m ω x : ℂ) * termE22 Ak ϕ m q x +
            (beamWidth ϕ m ω x : ℂ) ^ 2 * R₂) := by
  intro B1_bd M_R2
  let η : ℝ := beamWidth ϕ m ω x
  have hη_max : 0 ≤ η_max := hη_pos.le.trans hη_le
  let A₀ := Ak (x, m x); let b1 := bTilde Ak m 1 x
  let bB1 := coeffB1 ϕ m q x; let bB2 := coeffB2 ϕ m q x
  let c2 := coeffC2 ϕ m q x; let c1 := coeffC1 ϕ m x; let sig := sigmaIndicator q
  let dm : ℂ := ((deriv m x : ℝ) : ℂ); let dm2 : ℂ := ((deriv (deriv m) x : ℝ) : ℂ)
  let E_z : ℝ → ℂ := fun z ↦ gaussianWeight c1 z
  let A_1 : ℝ → ℂ := fun z ↦ (z : ℂ) * b1
  let B_0 : ℝ → ℂ := fun z ↦ bB1 * (z : ℂ) ^ (q + 3)
  let B_1 : ℝ → ℂ := fun z ↦
    bB2 * (z : ℂ) ^ (q + 4) + sig * bB1 ^ 2 * (z : ℂ) ^ (2 * q + 6) / 2
  let C_1 : ℝ → ℂ := fun z ↦ c2 * (z : ℂ) ^ 3
  let M_1 : ℝ → ℂ := fun z ↦ (z : ℂ) * dm2
  let R2_poly : ℝ → ℂ := fun z ↦
    A_1 z * B_1 z * dm + A_1 z * B_0 z * C_1 z * dm + A₀ * B_1 z * C_1 z * dm +
    A_1 z * B_0 z * M_1 z + A₀ * B_1 z * M_1 z + A₀ * B_0 z * C_1 z * M_1 z +
    (η : ℂ) * (A_1 z * B_1 z * C_1 z * dm + A_1 z * B_1 z * M_1 z +
      A_1 z * B_0 z * C_1 z * M_1 z + A₀ * B_1 z * C_1 z * M_1 z) +
    (η : ℂ) ^ 2 * (A_1 z * B_1 z * C_1 z * M_1 z)
  let rem2 : ℝ → ℂ := fun z ↦ R2_poly z * E_z z
  have hE_cont : Continuous E_z := by
    simp_rw [E_z, gaussianWeight]
    exact Complex.continuous_exp.comp
      ((continuous_const.mul ((Complex.continuous_ofReal.comp continuous_id).pow 2)).sub
        (((Complex.continuous_ofReal.comp continuous_id).pow 2).div_const 2))
  have hA1_c : Continuous A_1 := (Complex.continuous_ofReal.comp continuous_id).mul continuous_const
  have hB0_c : Continuous B_0 :=
    continuous_const.mul ((Complex.continuous_ofReal.comp continuous_id).pow (q + 3))
  have hB1_c : Continuous B_1 :=
    (continuous_const.mul ((Complex.continuous_ofReal.comp continuous_id).pow (q + 4))).add
      ((continuous_const.mul
        ((Complex.continuous_ofReal.comp continuous_id).pow (2 * q + 6))).div_const 2)
  have hC1_c : Continuous C_1 :=
    continuous_const.mul ((Complex.continuous_ofReal.comp continuous_id).pow 3)
  have hM1_c : Continuous M_1 := (Complex.continuous_ofReal.comp continuous_id).mul continuous_const
  have hrem2_cont : Continuous rem2 := by
    refine (((((((((hA1_c.mul hB1_c).mul continuous_const).add
      (((hA1_c.mul hB0_c).mul hC1_c).mul continuous_const)).add
      (((continuous_const.mul hB1_c).mul hC1_c).mul continuous_const)).add
      ((hA1_c.mul hB0_c).mul hM1_c)).add ((continuous_const.mul hB1_c).mul hM1_c)).add
      (((continuous_const.mul hB0_c).mul hC1_c).mul hM1_c)).add
      (continuous_const.mul ((((((hA1_c.mul hB1_c).mul hC1_c).mul continuous_const).add
        ((hA1_c.mul hB1_c).mul hM1_c)).add (((hA1_c.mul hB0_c).mul hC1_c).mul hM1_c)).add
        (((continuous_const.mul hB1_c).mul hC1_c).mul hM1_c)))).add
      (continuous_const.mul (((hA1_c.mul hB1_c).mul hC1_c).mul hM1_c))).mul hE_cont
  have hk1 := absK28_nonneg 1; have hk3 := absK28_nonneg 3
  have hk4 := absK28_nonneg (q + 4); have hk6 := absK28_nonneg (2 * q + 6)
  have hkq3 := absK28_nonneg (q + 3)
  have hB1_bd_nn : 0 ≤ B1_bd := by dsimp only [B1_bd]; positivity
  have hrem2_bd : ∀ z : ℝ, ‖rem2 z‖ ≤ M_R2 * Real.exp (-(5 / 14 : ℝ) * z ^ 2) := fun z ↦ by
    dsimp only [rem2]
    rw [norm_mul, norm_gaussianWeight]
    let e := Real.exp ((1 / 28 : ℝ) * z ^ 2)
    have he1 : 1 ≤ e := Real.one_le_exp (by positivity)
    have he0 : 0 ≤ e := zero_le_one.trans he1
    have hA0z : ‖A₀‖ ≤ MA0 * e := hMA0.trans (le_mul_of_one_le_right hMA0_nn he1)
    have hdmz : ‖dm‖ ≤ Mm1 * e := by
      have : ‖dm‖ ≤ Mm1 := by simpa [dm] using hMm1
      exact this.trans (le_mul_of_one_le_right hMm1_nn he1)
    have hA1z : ‖A_1 z‖ ≤ (Mb1 * absK28 1) * e := by
      simp only [A_1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hz1 : |z| ≤ absK28 1 * e := by simpa [e, pow_one] using abs_pow_le_absK28 1 z
      exact (mul_le_mul hz1 hMb1 (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hB0z : ‖B_0 z‖ ≤ (MB1 * absK28 (q + 3)) * e := by
      simp only [B_0, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul hMB1 (abs_pow_le_absK28 (q + 3) z) (by positivity) hMB1_nn).trans_eq
        (by ring)
    have hB1z : ‖B_1 z‖ ≤ B1_bd * e := by
      refine (norm_add_le _ _).trans ?_
      have hsig : ‖sig‖ ≤ 1 := by simp only [sig, sigmaIndicator_def]; split_ifs <;> norm_num
      have ht1 : ‖bB2 * (z : ℂ) ^ (q + 4)‖ ≤ (MB2 * absK28 (q + 4)) * e := by
        simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul hMB2 (abs_pow_le_absK28 (q + 4) z) (by positivity) hMB2_nn).trans_eq
          (by ring)
      have ht2 : ‖sig * bB1 ^ 2 * (z : ℂ) ^ (2 * q + 6) / 2‖ ≤
          ((1 / 2) * MB1 ^ 2 * absK28 (2 * q + 6)) * e := by
        simp only [norm_div, Complex.norm_ofNat, norm_mul, norm_pow,
          Complex.norm_real, Real.norm_eq_abs]
        have h1 : ‖sig‖ * ‖bB1‖ ^ 2 * |z| ^ (2 * q + 6) / 2 ≤
            1 * MB1 ^ 2 * (absK28 (2 * q + 6) * e) / 2 := by
          have hz6 := abs_pow_le_absK28 (2 * q + 6) z
          gcongr
        exact h1.trans_eq (by ring)
      exact (add_le_add ht1 ht2).trans_eq (by dsimp only [B1_bd]; ring)
    have hC1z : ‖C_1 z‖ ≤ (Mc2 * absK28 3) * e := by
      simp only [C_1, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul hMc2 (abs_pow_le_absK28 3 z) (by positivity) hMc2_nn).trans_eq (by ring)
    have hM1z : ‖M_1 z‖ ≤ (Mm2 * absK28 1) * e := by
      simp only [M_1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hz : |z| ≤ absK28 1 * e := by simpa [e, pow_one] using abs_pow_le_absK28 1 z
      have hdm2 : ‖dm2‖ ≤ Mm2 := by simpa [dm2] using hMm2
      exact (mul_le_mul hz hdm2 (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have h1 := norm_prod3_e_le (by positivity) hB1_bd_nn hMm1_nn he1 hA1z hB1z hdmz
    have h2 := norm_prod4_e_le (by positivity) (by positivity) (by positivity) hMm1_nn he0
      hA1z hB0z hC1z hdmz
    have h3 := norm_prod4_e_le hMA0_nn hB1_bd_nn (by positivity) hMm1_nn he0 hA0z hB1z hC1z hdmz
    have h4 := norm_prod3_e_le (by positivity) (by positivity) (by positivity) he1 hA1z hB0z hM1z
    have h5 := norm_prod3_e_le hMA0_nn hB1_bd_nn (by positivity) he1 hA0z hB1z hM1z
    have h6 := norm_prod4_e_le hMA0_nn (by positivity) (by positivity) (by positivity) he0
      hA0z hB0z hC1z hM1z
    have h7 := norm_prod4_e_le (by positivity) hB1_bd_nn (by positivity) hMm1_nn he0
      hA1z hB1z hC1z hdmz
    have h8 := norm_prod3_e_le (by positivity) hB1_bd_nn (by positivity) he1 hA1z hB1z hM1z
    have h9 := norm_prod4_e_le (by positivity) (by positivity) (by positivity) (by positivity) he0
      hA1z hB0z hC1z hM1z
    have h10 := norm_prod4_e_le hMA0_nn hB1_bd_nn (by positivity) (by positivity) he0
      hA0z hB1z hC1z hM1z
    have h11 := norm_prod4_e_le (by positivity) hB1_bd_nn (by positivity) (by positivity) he0
      hA1z hB1z hC1z hM1z
    have hs1 : ‖(η : ℂ) * (A_1 z * B_1 z * C_1 z * dm + A_1 z * B_1 z * M_1 z +
          A_1 z * B_0 z * C_1 z * M_1 z + A₀ * B_1 z * C_1 z * M_1 z)‖ ≤
        η_max * ((Mb1 * absK28 1) * B1_bd * (Mc2 * absK28 3) * Mm1 +
          (Mb1 * absK28 1) * B1_bd * (Mm2 * absK28 1) +
          (Mb1 * absK28 1) * (MB1 * absK28 (q + 3)) * (Mc2 * absK28 3) * (Mm2 * absK28 1) +
          MA0 * B1_bd * (Mc2 * absK28 3) * (Mm2 * absK28 1)) * e ^ 4 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη_pos]
      have ha := ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add h7 h8)) h9)) h10))
      exact (mul_le_mul hη_le ha (norm_nonneg _) hη_max).trans_eq (by ring)
    have hs2 : ‖(η : ℂ) ^ 2 * (A_1 z * B_1 z * C_1 z * M_1 z)‖ ≤
        η_max ^ 2 * ((Mb1 * absK28 1) * B1_bd * (Mc2 * absK28 3) * (Mm2 * absK28 1)) * e ^ 4 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη_pos]
      exact (mul_le_mul (pow_le_pow_left₀ hη_pos.le hη_le 2) h11 (norm_nonneg _)
        (by positivity)).trans_eq (by ring)
    have hpoly : ‖R2_poly z‖ ≤ M_R2 * e ^ 4 := by
      dsimp only [R2_poly]
      have ha1 := (norm_add_le _ _).trans (add_le_add h1 h2)
      have ha2 := (norm_add_le _ _).trans (add_le_add ha1 h3)
      have ha3 := (norm_add_le _ _).trans (add_le_add ha2 h4)
      have ha4 := (norm_add_le _ _).trans (add_le_add ha3 h5)
      have ha5 := (norm_add_le _ _).trans (add_le_add ha4 h6)
      have ha6 := (norm_add_le _ _).trans (add_le_add ha5 hs1)
      exact ((norm_add_le _ _).trans (add_le_add ha6 hs2)).trans_eq (by dsimp only [M_R2]; ring)
    have hexp4 : e ^ 4 * Real.exp (-z ^ 2 / 2) = Real.exp (-(5 / 14 : ℝ) * z ^ 2) := by
      dsimp only [e]; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    calc ‖R2_poly z‖ * Real.exp (-z ^ 2 / 2) ≤ (M_R2 * e ^ 4) * Real.exp (-z ^ 2 / 2) := by
          gcongr
      _ = M_R2 * Real.exp (-(5 / 14 : ℝ) * z ^ 2) := by rw [mul_assoc, hexp4]
  have hrem2_int : Integrable rem2 :=
    integrable_of_norm_le_mul_exp_neg_sq (by norm_num) hrem2_cont hrem2_bd
  refine ⟨∫ z : ℝ, rem2 z,
    norm_integral_le_of_norm_le_mul_exp_neg_sq (by norm_num) hrem2_cont hrem2_bd, ?_⟩
  have hint_z : ∀ k : ℕ, Integrable (fun z : ℝ ↦ (z : ℂ) ^ k * E_z z) :=
    fun k ↦ integrable_zpow_mul_cexp_c1 k c1
  have hpw : ∀ z : ℝ,
      AApprox Ak ϕ m ω x z * BApprox ϕ m q ω x z * CApprox ϕ m q ω x z *
          (mApprox ϕ m ω x z : ℂ) =
        Complex.exp (Complex.I * (ω : ℂ) * ϕ (x, m x)) *
          ((A₀ * bB1 * dm) * ((z : ℂ) ^ (q + 3) * E_z z) +
            (η : ℂ) * ((b1 * bB1 * dm) * ((z : ℂ) ^ (q + 4) * E_z z) +
              (A₀ * bB2 * dm) * ((z : ℂ) ^ (q + 4) * E_z z) +
              (A₀ * (sig / 2) * bB1 ^ 2 * dm) * ((z : ℂ) ^ (2 * q + 6) * E_z z) +
              (A₀ * bB1 * c2 * dm) * ((z : ℂ) ^ (q + 6) * E_z z) +
              (A₀ * bB1 * dm2) * ((z : ℂ) ^ (q + 4) * E_z z)) +
            (η : ℂ) ^ 2 * rem2 z) := fun z ↦ by
    rw [AApprox_def, BApprox_def, CApprox_def, mApprox_def]
    have hE : Complex.exp (Complex.I * (ω : ℂ) * ϕ (x, m x) +
          Complex.I * (z : ℂ) ^ 2 * (c1 : ℂ) - (z : ℂ) ^ 2 / 2) =
        Complex.exp (Complex.I * (ω : ℂ) * ϕ (x, m x)) * E_z z := by
      dsimp only [E_z, gaussianWeight]; rw [← Complex.exp_add]; congr 1; ring
    rw [hE]; push_cast
    dsimp only [rem2, R2_poly, A_1, B_0, B_1, C_1, M_1, η, A₀, b1, bB1, bB2, c2, c1, sig, dm, dm2]
    ring
  simp_rw [hpw, MeasureTheory.integral_const_mul]
  congr 1
  have hK0 : Integrable (fun z : ℝ ↦ (A₀ * bB1 * dm) * ((z : ℂ) ^ (q + 3) * E_z z)) :=
    (hint_z (q + 3)).const_mul _
  have hK1a : Integrable (fun z : ℝ ↦ (b1 * bB1 * dm) * ((z : ℂ) ^ (q + 4) * E_z z)) :=
    (hint_z (q + 4)).const_mul _
  have hK1b : Integrable (fun z : ℝ ↦ (A₀ * bB2 * dm) * ((z : ℂ) ^ (q + 4) * E_z z)) :=
    (hint_z (q + 4)).const_mul _
  have hK1c : Integrable (fun z : ℝ ↦
      (A₀ * (sig / 2) * bB1 ^ 2 * dm) * ((z : ℂ) ^ (2 * q + 6) * E_z z)) :=
    (hint_z (2 * q + 6)).const_mul _
  have hK1d : Integrable (fun z : ℝ ↦ (A₀ * bB1 * c2 * dm) * ((z : ℂ) ^ (q + 6) * E_z z)) :=
    (hint_z (q + 6)).const_mul _
  have hK1e : Integrable (fun z : ℝ ↦ (A₀ * bB1 * dm2) * ((z : ℂ) ^ (q + 4) * E_z z)) :=
    (hint_z (q + 4)).const_mul _
  have hK1 : Integrable (fun z : ℝ ↦ (η : ℂ) *
      ((b1 * bB1 * dm) * ((z : ℂ) ^ (q + 4) * E_z z) +
        (A₀ * bB2 * dm) * ((z : ℂ) ^ (q + 4) * E_z z) +
        (A₀ * (sig / 2) * bB1 ^ 2 * dm) * ((z : ℂ) ^ (2 * q + 6) * E_z z) +
        (A₀ * bB1 * c2 * dm) * ((z : ℂ) ^ (q + 6) * E_z z) +
        (A₀ * bB1 * dm2) * ((z : ℂ) ^ (q + 4) * E_z z))) :=
    ((((hK1a.add hK1b).add hK1c).add hK1d).add hK1e).const_mul _
  have hs1 := integral_add (hK0.add hK1) (hrem2_int.const_mul ((η : ℂ) ^ 2))
  have hs2 := integral_add hK0 hK1
  have hs3 := integral_add (((hK1a.add hK1b).add hK1c).add hK1d) hK1e
  have hs4 := integral_add ((hK1a.add hK1b).add hK1c) hK1d
  have hs5 := integral_add (hK1a.add hK1b) hK1c
  have hs6 := integral_add hK1a hK1b
  dsimp only [Pi.add_apply] at hs1 hs3 hs4 hs5
  change (∫ z : ℝ, ((A₀ * bB1 * dm) * ((z : ℂ) ^ (q + 3) * E_z z) +
      (η : ℂ) * ((b1 * bB1 * dm) * ((z : ℂ) ^ (q + 4) * E_z z) +
        (A₀ * bB2 * dm) * ((z : ℂ) ^ (q + 4) * E_z z) +
        (A₀ * (sig / 2) * bB1 ^ 2 * dm) * ((z : ℂ) ^ (2 * q + 6) * E_z z) +
        (A₀ * bB1 * c2 * dm) * ((z : ℂ) ^ (q + 6) * E_z z) +
        (A₀ * bB1 * dm2) * ((z : ℂ) ^ (q + 4) * E_z z))) + (η : ℂ) ^ 2 * rem2 z) = _
  rw [hs1, hs2, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    hs3, hs4, hs5, hs6, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  have hgm : ∀ k : ℕ, ∫ z : ℝ, (z : ℂ) ^ k * E_z z = gaussianMoment k c1 :=
    fun k ↦ (gaussianMoment_def k c1).symm
  rw [hgm (q + 3), hgm (q + 4), hgm (2 * q + 6), hgm (q + 6), termE21_def, termE22_def]
  dsimp only [A₀, b1, bB1, bB2, c2, c1, sig, dm, dm2, η]; ring

/-- Single-term Taylor expansion asymptotic estimate:
`‖barTaylorError - cBar * √ω * η^{qBar + 1}‖ ≤ C * √ω * η^{qBar + 2}`. -/
theorem barTaylorError_asymptotic {Ak ϕ : ℝ × ℝ → ℂ} {X : ℝ → ℝ} {p q qa : ℕ}
    {pbar C_A2 c₀X c₁X c₀φ c₁φ c₂ : ℝ}
    (hqa : qa ≤ q) (hpar : Even (q - qa)) (hp : 2 ≤ p)
    (hAk_cd : ContDiff ℝ (p + qa + 2 : ℕ) Ak)
    (hAk_bd : ∀ j ≤ p + qa + 2, ∃ B : ℝ, ∀ z : ℝ × ℝ, ‖iteratedFDeriv ℝ j Ak z‖ ≤ B)
    (hϕ_cd : ContDiff ℝ (p + q + 4 : ℕ) ϕ)
    (hX_cd : ContDiff ℝ (p + 1 : ℕ) X)
    (hX_bd : ∀ j : ℕ, 1 ≤ j → j ≤ p + 1 → ∃ B : ℝ, ∀ s : ℝ, |iteratedDeriv j X s| ≤ B)
    (hA2 : AssumpA2 ϕ X p q pbar C_A2) (hA3 : AssumpA3 X c₀X c₁X)
    (hA4 : AssumpA4 ϕ X c₀φ c₁φ) (hCR : IsCentralRayPhase ϕ X) (hc2 : 0 < c₂) :
    let m : ℝ → ℝ := (contDiffDiffeomorph_of_deriv_bounds hA3.1 hX_cd hA3.2).symm
    ∃ α₀ > 0, ∀ (α : ℝ) (cutoff : ℝ → ℝ), 0 < α → α ≤ α₀ → AssumpA5 α cutoff →
      ∃ C > 0, ∀ ω x : ℝ, c₂ ≤ ω →
        let η : ℝ := beamWidth ϕ m ω x
        ‖barTaylorError Ak ϕ X cutoff q qa ω x -
            cBar Ak ϕ m q qa ω x * (Real.sqrt ω : ℂ) * (η : ℂ) ^ (qBar qa + 1)‖ ≤
          C * Real.sqrt ω * η ^ (qBar qa + 2) := by
  intro m
  obtain ⟨_, hm_inv, _, _⟩ := bounded_iteratedDeriv_inv_symm hA3 hX_cd hX_bd
  obtain ⟨MA0, Mb1, Ma1, Ma2, MB1, MB2, Mc2, Mm1, Mm2,
    hMA0n, hMb1n, hMa1n, hMa2n, hMB1n, hMB2n, hMc2n, hMm1n, hMm2n,
    ha0, hb1, ha1, ha2, hcb1, hcb2, hcc2, hdm1, hdm2⟩ :=
    bounded_taylor_coeffs hp hAk_cd hAk_bd hϕ_cd hX_cd hX_bd hA2 hA3 hA4
  obtain ⟨α₀, hα₀_pos, hest1⟩ :=
    est1_univ hqa hp hAk_cd hAk_bd hϕ_cd hX_cd hX_bd hA2 hA3 hA4 hCR hc2
  let η_max : ℝ := (c₂ * c₀φ) ^ (-(1 / 2 : ℝ))
  have hη_max_pos : 0 < η_max := Real.rpow_pos_of_pos (mul_pos hc2 hA4.1) _
  let D := fun k ↦ ((k - 1 : ℕ)‼ : ℝ) * √(2 * Real.pi)
  let BE12 := Ma2 * Mm1 * D (qa + 2) + Ma1 * Mm2 * D (qa + 2) + Ma1 * Mc2 * Mm1 * D (qa + 4)
  let BE21 := MA0 * MB1 * D (q + 3) * Mm1
  let BE22 := Mb1 * MB1 * D (q + 4) * Mm1 +
    MA0 * (MB2 * D (q + 4) + (1 / 2) * MB1 ^ 2 * D (2 * q + 6)) * Mm1 +
    MA0 * MB1 * D (q + 6) * Mc2 * Mm1 + MA0 * MB1 * D (q + 4) * Mm2
  let BR1 := (Ma2 * Mm2 * absK28 (qa + 3) + (Ma2 * Mc2 * Mm1 + Ma1 * Mc2 * Mm2) *
    absK28 (qa + 5) + η_max * Ma2 * Mc2 * Mm2 * absK28 (qa + 6)) * √(Real.pi / (13 / 28 : ℝ))
  let B1_bd := MB2 * absK28 (q + 4) + (1 / 2) * MB1 ^ 2 * absK28 (2 * q + 6)
  let BR2 := ((Mb1 * absK28 1) * B1_bd * Mm1 + (Mb1 * absK28 1) * (MB1 * absK28 (q + 3)) *
      (Mc2 * absK28 3) * Mm1 + MA0 * B1_bd * (Mc2 * absK28 3) * Mm1 +
    (Mb1 * absK28 1) * (MB1 * absK28 (q + 3)) * (Mm2 * absK28 1) +
    MA0 * B1_bd * (Mm2 * absK28 1) +
    MA0 * (MB1 * absK28 (q + 3)) * (Mc2 * absK28 3) * (Mm2 * absK28 1) +
    η_max * ((Mb1 * absK28 1) * B1_bd * (Mc2 * absK28 3) * Mm1 +
      (Mb1 * absK28 1) * B1_bd * (Mm2 * absK28 1) +
      (Mb1 * absK28 1) * (MB1 * absK28 (q + 3)) * (Mc2 * absK28 3) * (Mm2 * absK28 1) +
      MA0 * B1_bd * (Mc2 * absK28 3) * (Mm2 * absK28 1)) +
    η_max ^ 2 * ((Mb1 * absK28 1) * B1_bd * (Mc2 * absK28 3) * (Mm2 * absK28 1))) *
      √(Real.pi / (5 / 14 : ℝ))
  have hk1 := absK28_nonneg 1; have hk3 := absK28_nonneg 3; have hkq3 := absK28_nonneg (q + 3)
  have hkq4 := absK28_nonneg (q + 4); have hk2q6 := absK28_nonneg (2 * q + 6)
  have hkqa3 := absK28_nonneg (qa + 3); have hkqa5 := absK28_nonneg (qa + 5)
  have hkqa6 := absK28_nonneg (qa + 6)
  have hB1nn : 0 ≤ B1_bd := by dsimp only [B1_bd]; positivity
  have hBR1_nn : 0 ≤ BR1 := by dsimp only [BR1]; positivity
  have hBR2_nn : 0 ≤ BR2 := by dsimp only [BR2]; positivity
  have hBE12_nn : 0 ≤ BE12 := by dsimp only [BE12, D]; positivity
  have hBE21_nn : 0 ≤ BE21 := by dsimp only [BE21, D]; positivity
  have hBE22_nn : 0 ≤ BE22 := by dsimp only [BE22, D]; positivity
  refine ⟨α₀, hα₀_pos, fun α cutoff hα hα_le hA5 ↦ ?_⟩
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := hest1 α cutoff hα hα_le hA5
  let tail_bd : ℝ := BE21 + η_max * BE22 + η_max ^ 2 * BR2
  have htail_nn : 0 ≤ tail_bd :=
    add_nonneg (add_nonneg hBE21_nn (mul_nonneg hη_max_pos.le hBE22_nn))
      (mul_nonneg (pow_nonneg hη_max_pos.le 2) hBR2_nn)
  let C_even := C₁ + BR1 + BR2 + η_max ^ (q - (qa + 2)) * tail_bd
  let C_odd := C₁ * η_max + BE12 + η_max * BR1 + BE22 + η_max * BR2 +
    η_max ^ (q - (qa + 1)) * tail_bd
  let C := max C_even C_odd + 1
  have hev_nn : 0 ≤ C_even :=
    add_nonneg (add_nonneg (add_nonneg hC₁_pos.le hBR1_nn) hBR2_nn)
      (mul_nonneg (pow_nonneg hη_max_pos.le _) htail_nn)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one
    (le_add_of_nonneg_left (le_trans hev_nn (le_max_left C_even C_odd)))
  have hC_even_le : C_even ≤ C :=
    (le_max_left C_even C_odd).trans (le_add_of_nonneg_right zero_le_one)
  have hC_odd_le : C_odd ≤ C :=
    (le_max_right C_even C_odd).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨C, hC_pos, fun ω x hω ↦ ?_⟩
  have hω_pos : 0 < ω := hc2.trans_le hω
  have him_bounds := hA4.imPhiXX_bounds hm_inv x
  let η : ℝ := beamWidth ϕ m ω x
  have hη_pos : 0 < η := beamWidth_pos hω_pos (hA4.1.trans_le him_bounds.1)
  have hη_le : η ≤ η_max := beamWidth_le_eta_max hc2 hA4.1 hω him_bounds.1
  have him0 : (ϕ (x, m x)).im = 0 := by have hcr := (hCR (m x)).1; rwa [hm_inv x] at hcr
  have hexp_norm : ‖Complex.exp (Complex.I * (ω : ℂ) * ϕ (x, m x))‖ = 1 := by
    rw [Complex.norm_exp]; simp [Complex.mul_re, him0]
  obtain ⟨R₁, hR₁_le, hI1_eq⟩ := integral_I1_univ_eq hη_pos hη_le (ha1 x) (ha2 x) (hcc2 x)
    (hdm1 x) (hdm2 x) hMa1n hMa2n hMc2n hMm1n hMm2n
  obtain ⟨R₂, hR₂_le, hI2_eq⟩ := integral_I2_univ_eq hη_pos hη_le (ha0 x) (hb1 x) (hcb1 x)
    (hcb2 x) (hcc2 x) (hdm1 x) (hdm2 x) hMA0n hMb1n hMB1n hMB2n hMc2n hMm1n hMm2n
  have ha0 := ha0 x; have hb1 := hb1 x; have ha1 := ha1 x; have ha2 := ha2 x
  have hcb1 := hcb1 x; have hcb2 := hcb2 x; have hcc2 := hcc2 x
  have hdm1 := hdm1 x; have hdm2 := hdm2 x
  have hdm1c : ‖((deriv m x : ℝ) : ℂ)‖ ≤ Mm1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hdm1
  have hdm2c : ‖((deriv (deriv m) x : ℝ) : ℂ)‖ ≤ Mm2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hdm2
  have hd : ∀ k : ℕ, ‖gaussianMoment k (coeffC1 ϕ m x)‖ ≤ D k :=
    fun k ↦ norm_gaussianMoment_le k (coeffC1 ϕ m x)
  have hsig : ‖sigmaIndicator q / 2‖ ≤ 1 / 2 := by
    rw [sigmaIndicator_def, norm_div, Complex.norm_ofNat]; split_ifs <;> norm_num
  have hE12_bd : ‖termE12 Ak ϕ m q qa x‖ ≤ BE12 := by
    rw [termE12_def]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul ha2 hdm1c (norm_nonneg _) (by positivity)) (hd _)
        (norm_nonneg _) (by positivity)
    · rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul ha1 hdm2c (norm_nonneg _) (by positivity)) (hd _)
        (norm_nonneg _) (by positivity)
    · rw [norm_mul, norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul (mul_le_mul ha1 hcc2 (norm_nonneg _) (by positivity)) hdm1c
        (norm_nonneg _) (by positivity)) (hd _) (norm_nonneg _) (by positivity)
  have hE21_bd : ‖termE21 Ak ϕ m q x‖ ≤ BE21 := by
    rw [termE21_def, norm_mul, norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul (mul_le_mul ha0 hcb1 (norm_nonneg _) (by positivity)) (hd _)
      (norm_nonneg _) (by positivity)) hdm1c (norm_nonneg _) (by positivity)
  have hE22_bd : ‖termE22 Ak ϕ m q x‖ ≤ BE22 := by
    rw [termE22_def]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
    · rw [norm_mul, norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul (mul_le_mul hb1 hcb1 (norm_nonneg _) (by positivity)) (hd _)
        (norm_nonneg _) (by positivity)) hdm1c (norm_nonneg _) (by positivity)
    · rw [norm_mul, norm_mul]
      refine mul_le_mul (mul_le_mul ha0 ((norm_add_le _ _).trans (add_le_add ?_ ?_))
        (norm_nonneg _) (by positivity)) hdm1c (norm_nonneg _) (by positivity)
      · rw [norm_mul]; exact mul_le_mul hcb2 (hd _) (norm_nonneg _) (by positivity)
      · rw [norm_mul, norm_mul, norm_pow]
        exact mul_le_mul (mul_le_mul hsig (pow_le_pow_left₀ (norm_nonneg _) hcb1 2)
          (pow_nonneg (norm_nonneg _) 2) (by positivity)) (hd _) (norm_nonneg _) (by positivity)
    · rw [norm_mul, norm_mul, norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul ha0 hcb1 (norm_nonneg _) (by positivity))
        (hd _) (norm_nonneg _) (by positivity)) hcc2 (norm_nonneg _) (by positivity)) hdm1c
        (norm_nonneg _) (by positivity)
    · rw [norm_mul, norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul (mul_le_mul ha0 hcb1 (norm_nonneg _) (by positivity)) (hd _)
        (norm_nonneg _) (by positivity)) hdm2c (norm_nonneg _) (by positivity)
  have hest := hC₁ ω x hω
  dsimp only at hest ⊢
  let E_bar := barTaylorError Ak ϕ X cutoff q qa ω x
  let J₁ := ∫ z : ℝ, DApproxA Ak ϕ m qa ω x z * CApprox ϕ m q ω x z * (mApprox ϕ m ω x z : ℂ)
  let J₂ := ∫ z : ℝ,
    AApprox Ak ϕ m ω x z * BApprox ϕ m q ω x z * CApprox ϕ m q ω x z * (mApprox ϕ m ω x z : ℂ)
  let err1 := E_bar - (Real.sqrt ω : ℂ) * (η : ℂ) * (η : ℂ) ^ (qa + 1) * J₁ -
    (Real.sqrt ω : ℂ) * (η : ℂ) * (η : ℂ) ^ (q + 1) * J₂
  have herr1 : ‖err1‖ ≤ C₁ * Real.sqrt ω * η * η ^ (qa + 3) := hest
  have hI1_rem : ‖termE12 Ak ϕ m q qa x + (η : ℂ) * R₁‖ ≤ BE12 + η_max * BR1 := by
    refine (norm_add_le _ _).trans (add_le_add hE12_bd ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη_pos]
    exact mul_le_mul hη_le hR₁_le (norm_nonneg _) hη_max_pos.le
  have hI2_rem : ‖termE21 Ak ϕ m q x + (η : ℂ) * termE22 Ak ϕ m q x + (η : ℂ) ^ 2 * R₂‖ ≤
      tail_bd := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hE21_bd
      ?_)) ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη_pos]
      exact mul_le_mul hη_le hE22_bd (norm_nonneg _) hη_max_pos.le
    · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη_pos]
      exact mul_le_mul (pow_le_pow_left₀ hη_pos.le hη_le 2) hR₂_le (norm_nonneg _)
        (pow_nonneg hη_max_pos.le 2)
  by_cases heven : Even qa
  · have hqBar : qBar qa = qa + 2 := by rw [qBar_def]; simp [heven]
    have hE11_zero : termE11 Ak ϕ m qa x = 0 := by
      rcases heven with ⟨k, hk⟩
      have hodd : qa + 1 = 2 * k + 1 := by omega
      rw [termE11_def, hodd, gaussianMoment_odd, zero_mul, zero_mul]
    rw [hqBar]
    by_cases hqq : q = qa
    · subst hqq
      have hE21_zero : termE21 Ak ϕ m q x = 0 := by
        rcases heven with ⟨k, hk⟩
        have hodd : q + 3 = 2 * (k + 1) + 1 := by omega
        rw [termE21_def, hodd, gaussianMoment_odd, mul_zero, zero_mul]
      have hcBar_eq : cBar Ak ϕ m q q ω x * (Real.sqrt ω : ℂ) * (η : ℂ) ^ (q + 2 + 1) =
          (Real.sqrt ω : ℂ) * (η : ℂ) * (η : ℂ) ^ (q + 1) *
            (Complex.exp (Complex.I * (ω : ℂ) * ϕ (x, m x)) *
              ((η : ℂ) * termE12 Ak ϕ m q q x)) +
          (Real.sqrt ω : ℂ) * (η : ℂ) * (η : ℂ) ^ (q + 1) *
            (Complex.exp (Complex.I * (ω : ℂ) * ϕ (x, m x)) *
              ((η : ℂ) * termE22 Ak ϕ m q x)) := by
        rw [cBar_def]; simp [heven]; ring
      have hdiff_eq : E_bar - cBar Ak ϕ m q q ω x * (Real.sqrt ω : ℂ) * (η : ℂ) ^ (q + 2 + 1) =
          err1 + (Real.sqrt ω : ℂ) * (η : ℂ) ^ (q + 4) *
            Complex.exp (Complex.I * (ω : ℂ) * ϕ (x, m x)) * (R₁ + R₂) := by
        dsimp only [err1]
        rw [hcBar_eq, show J₁ = _ from hI1_eq, show J₂ = _ from hI2_eq, hE11_zero, hE21_zero]; ring
      rw [show (barTaylorError Ak ϕ X cutoff q q ω x -
          cBar Ak ϕ m q q ω x * (Real.sqrt ω : ℂ) * (η : ℂ) ^ (q + 2 + 1)) =
          E_bar - cBar Ak ϕ m q q ω x * (Real.sqrt ω : ℂ) * (η : ℂ) ^ (q + 2 + 1) from rfl,
        hdiff_eq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg ω), abs_of_pos hη_pos,
        hexp_norm, mul_one]
      have hR12 : ‖R₁ + R₂‖ ≤ BR1 + BR2 := (norm_add_le _ _).trans (add_le_add hR₁_le hR₂_le)
      calc ‖err1‖ + Real.sqrt ω * η ^ (q + 4) * ‖R₁ + R₂‖
          ≤ C₁ * Real.sqrt ω * η * η ^ (q + 3) + Real.sqrt ω * η ^ (q + 4) * (BR1 + BR2) :=
            add_le_add herr1 (mul_le_mul_of_nonneg_left hR12
              (mul_nonneg (Real.sqrt_nonneg ω) (pow_nonneg hη_pos.le _)))
        _ = (C₁ + BR1 + BR2) * Real.sqrt ω * η ^ (q + 2 + 2) := by ring
        _ ≤ C * Real.sqrt ω * η ^ (q + 2 + 2) := by
            have hle : C₁ + BR1 + BR2 ≤ C :=
              (le_add_of_nonneg_right
                (mul_nonneg (pow_nonneg hη_max_pos.le _) htail_nn)).trans hC_even_le
            gcongr
    · have hqa2 : qa + 2 ≤ q := by rcases hpar with ⟨k, hk⟩; omega
      have hcBar_eq : cBar Ak ϕ m q qa ω x * (Real.sqrt ω : ℂ) * (η : ℂ) ^ (qa + 2 + 1) =
          (Real.sqrt ω : ℂ) * (η : ℂ) * (η : ℂ) ^ (qa + 1) *
            (Complex.exp (Complex.I * (ω : ℂ) * ϕ (x, m x)) *
              ((η : ℂ) * termE12 Ak ϕ m q qa x)) := by
        rw [cBar_def]; simp [heven, hqq]; ring
      have hdiff_eq : E_bar - cBar Ak ϕ m q qa ω x * (Real.sqrt ω : ℂ) * (η : ℂ) ^ (qa + 2 + 1) =
          err1 + (Real.sqrt ω : ℂ) * (η : ℂ) ^ (qa + 4) *
            Complex.exp (Complex.I * (ω : ℂ) * ϕ (x, m x)) * R₁ +
          (Real.sqrt ω : ℂ) * (η : ℂ) ^ (q + 2) *
            Complex.exp (Complex.I * (ω : ℂ) * ϕ (x, m x)) *
              (termE21 Ak ϕ m q x + (η : ℂ) * termE22 Ak ϕ m q x + (η : ℂ) ^ 2 * R₂) := by
        dsimp only [err1]
        rw [hcBar_eq, show J₁ = _ from hI1_eq, show J₂ = _ from hI2_eq, hE11_zero]; ring
      have hηq_le : η ^ (q + 2) ≤ η_max ^ (q - (qa + 2)) * η ^ (qa + 4) := by
        rw [show q + 2 = (q - (qa + 2)) + (qa + 4) by omega, pow_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hη_pos.le hη_le _)
          (pow_nonneg hη_pos.le _)
      rw [show (barTaylorError Ak ϕ X cutoff q qa ω x -
          cBar Ak ϕ m q qa ω x * (Real.sqrt ω : ℂ) * (η : ℂ) ^ (qa + 2 + 1)) =
          E_bar - cBar Ak ϕ m q qa ω x * (Real.sqrt ω : ℂ) * (η : ℂ) ^ (qa + 2 + 1) from rfl,
        hdiff_eq]
      have ht1 : ‖(Real.sqrt ω : ℂ) * (η : ℂ) ^ (qa + 4) *
            Complex.exp (Complex.I * (ω : ℂ) * ϕ (x, m x)) * R₁‖ ≤
          BR1 * Real.sqrt ω * η ^ (qa + 4) := by
        rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg ω),
          abs_of_pos hη_pos, hexp_norm, mul_one]
        exact (mul_le_mul_of_nonneg_left hR₁_le
          (mul_nonneg (Real.sqrt_nonneg ω) (pow_nonneg hη_pos.le _))).trans_eq (by ring)
      have ht2 : ‖(Real.sqrt ω : ℂ) * (η : ℂ) ^ (q + 2) *
            Complex.exp (Complex.I * (ω : ℂ) * ϕ (x, m x)) *
              (termE21 Ak ϕ m q x + (η : ℂ) * termE22 Ak ϕ m q x + (η : ℂ) ^ 2 * R₂)‖ ≤
          (η_max ^ (q - (qa + 2)) * tail_bd) * Real.sqrt ω * η ^ (qa + 4) := by
        rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg ω),
          abs_of_pos hη_pos, hexp_norm, mul_one]
        calc Real.sqrt ω * η ^ (q + 2) *
              ‖termE21 Ak ϕ m q x + (η : ℂ) * termE22 Ak ϕ m q x + (η : ℂ) ^ 2 * R₂‖
            ≤ Real.sqrt ω * (η_max ^ (q - (qa + 2)) * η ^ (qa + 4)) * tail_bd := by gcongr
          _ = _ := by ring
      calc ‖err1 + _ + _‖ ≤ (‖err1‖ + ‖_‖) + ‖_‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ C₁ * Real.sqrt ω * η * η ^ (qa + 3) + BR1 * Real.sqrt ω * η ^ (qa + 4) +
              (η_max ^ (q - (qa + 2)) * tail_bd) * Real.sqrt ω * η ^ (qa + 4) :=
            add_le_add (add_le_add herr1 ht1) ht2
        _ = (C₁ + BR1 + η_max ^ (q - (qa + 2)) * tail_bd) *
              Real.sqrt ω * η ^ (qa + 2 + 2) := by ring
        _ ≤ C * Real.sqrt ω * η ^ (qa + 2 + 2) := by
            have hle : C₁ + BR1 + η_max ^ (q - (qa + 2)) * tail_bd ≤ C :=
              (add_le_add (le_add_of_nonneg_right hBR2_nn) le_rfl).trans hC_even_le
            gcongr
  · have hqBar : qBar qa = qa + 1 := by rw [qBar_def]; simp [heven]
    rw [hqBar]
    have herr1' : ‖err1‖ ≤ (C₁ * η_max) * Real.sqrt ω * η ^ (qa + 3) := by
      calc ‖err1‖ ≤ C₁ * Real.sqrt ω * η * η ^ (qa + 3) := herr1
        _ ≤ C₁ * Real.sqrt ω * η_max * η ^ (qa + 3) := by gcongr
        _ = (C₁ * η_max) * Real.sqrt ω * η ^ (qa + 3) := by ring
    by_cases hqq : q = qa
    · subst hqq
      have hcBar_eq : cBar Ak ϕ m q q ω x * (Real.sqrt ω : ℂ) * (η : ℂ) ^ (q + 1 + 1) =
          (Real.sqrt ω : ℂ) * (η : ℂ) * (η : ℂ) ^ (q + 1) *
            (Complex.exp (Complex.I * (ω : ℂ) * ϕ (x, m x)) * termE11 Ak ϕ m q x) +
          (Real.sqrt ω : ℂ) * (η : ℂ) * (η : ℂ) ^ (q + 1) *
            (Complex.exp (Complex.I * (ω : ℂ) * ϕ (x, m x)) * termE21 Ak ϕ m q x) := by
        rw [cBar_def]; simp [heven]; ring
      have hdiff_eq : E_bar - cBar Ak ϕ m q q ω x * (Real.sqrt ω : ℂ) * (η : ℂ) ^ (q + 1 + 1) =
          err1 + (Real.sqrt ω : ℂ) * (η : ℂ) ^ (q + 3) *
            Complex.exp (Complex.I * (ω : ℂ) * ϕ (x, m x)) *
              ((termE12 Ak ϕ m q q x + (η : ℂ) * R₁) +
                (termE22 Ak ϕ m q x + (η : ℂ) * R₂)) := by
        dsimp only [err1]
        rw [hcBar_eq, show J₁ = _ from hI1_eq, show J₂ = _ from hI2_eq]; ring
      have hrem_bd : ‖(termE12 Ak ϕ m q q x + (η : ℂ) * R₁) +
            (termE22 Ak ϕ m q x + (η : ℂ) * R₂)‖ ≤
          BE12 + η_max * BR1 + (BE22 + η_max * BR2) := by
        refine (norm_add_le _ _).trans (add_le_add hI1_rem ((norm_add_le _ _).trans
          (add_le_add hE22_bd ?_)))
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη_pos]
        exact mul_le_mul hη_le hR₂_le (norm_nonneg _) hη_max_pos.le
      rw [show (barTaylorError Ak ϕ X cutoff q q ω x -
          cBar Ak ϕ m q q ω x * (Real.sqrt ω : ℂ) * (η : ℂ) ^ (q + 1 + 1)) =
          E_bar - cBar Ak ϕ m q q ω x * (Real.sqrt ω : ℂ) * (η : ℂ) ^ (q + 1 + 1) from rfl,
        hdiff_eq]
      have ht1 : ‖(Real.sqrt ω : ℂ) * (η : ℂ) ^ (q + 3) *
            Complex.exp (Complex.I * (ω : ℂ) * ϕ (x, m x)) *
              ((termE12 Ak ϕ m q q x + (η : ℂ) * R₁) +
                (termE22 Ak ϕ m q x + (η : ℂ) * R₂))‖ ≤
          (BE12 + η_max * BR1 + BE22 + η_max * BR2) * Real.sqrt ω * η ^ (q + 3) := by
        rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg ω),
          abs_of_pos hη_pos, hexp_norm, mul_one]
        exact (mul_le_mul_of_nonneg_left hrem_bd
          (mul_nonneg (Real.sqrt_nonneg ω) (pow_nonneg hη_pos.le _))).trans_eq (by ring)
      calc ‖err1 + _‖ ≤ ‖err1‖ + ‖_‖ := norm_add_le _ _
        _ ≤ (C₁ * η_max) * Real.sqrt ω * η ^ (q + 3) +
              (BE12 + η_max * BR1 + BE22 + η_max * BR2) * Real.sqrt ω * η ^ (q + 3) :=
            add_le_add herr1' ht1
        _ = (C₁ * η_max + BE12 + η_max * BR1 + BE22 + η_max * BR2) *
              Real.sqrt ω * η ^ (q + 1 + 2) := by ring
        _ ≤ C * Real.sqrt ω * η ^ (q + 1 + 2) := by
            have hle : C₁ * η_max + BE12 + η_max * BR1 + BE22 + η_max * BR2 ≤ C :=
              (le_add_of_nonneg_right
                (mul_nonneg (pow_nonneg hη_max_pos.le _) htail_nn)).trans hC_odd_le
            gcongr
    · have hqa1 : qa + 1 ≤ q := by omega
      have hcBar_eq : cBar Ak ϕ m q qa ω x * (Real.sqrt ω : ℂ) * (η : ℂ) ^ (qa + 1 + 1) =
          (Real.sqrt ω : ℂ) * (η : ℂ) * (η : ℂ) ^ (qa + 1) *
            (Complex.exp (Complex.I * (ω : ℂ) * ϕ (x, m x)) * termE11 Ak ϕ m qa x) := by
        rw [cBar_def]; simp [heven, hqq]; ring
      have hdiff_eq : E_bar - cBar Ak ϕ m q qa ω x * (Real.sqrt ω : ℂ) * (η : ℂ) ^ (qa + 1 + 1) =
          err1 + (Real.sqrt ω : ℂ) * (η : ℂ) ^ (qa + 3) *
            Complex.exp (Complex.I * (ω : ℂ) * ϕ (x, m x)) *
              (termE12 Ak ϕ m q qa x + (η : ℂ) * R₁) +
          (Real.sqrt ω : ℂ) * (η : ℂ) ^ (q + 2) *
            Complex.exp (Complex.I * (ω : ℂ) * ϕ (x, m x)) *
              (termE21 Ak ϕ m q x + (η : ℂ) * termE22 Ak ϕ m q x + (η : ℂ) ^ 2 * R₂) := by
        dsimp only [err1]
        rw [hcBar_eq, show J₁ = _ from hI1_eq, show J₂ = _ from hI2_eq]; ring
      have hηq_le : η ^ (q + 2) ≤ η_max ^ (q - (qa + 1)) * η ^ (qa + 3) := by
        rw [show q + 2 = (q - (qa + 1)) + (qa + 3) by omega, pow_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hη_pos.le hη_le _)
          (pow_nonneg hη_pos.le _)
      rw [show (barTaylorError Ak ϕ X cutoff q qa ω x -
          cBar Ak ϕ m q qa ω x * (Real.sqrt ω : ℂ) * (η : ℂ) ^ (qa + 1 + 1)) =
          E_bar - cBar Ak ϕ m q qa ω x * (Real.sqrt ω : ℂ) * (η : ℂ) ^ (qa + 1 + 1) from rfl,
        hdiff_eq]
      have ht1 : ‖(Real.sqrt ω : ℂ) * (η : ℂ) ^ (qa + 3) *
            Complex.exp (Complex.I * (ω : ℂ) * ϕ (x, m x)) *
              (termE12 Ak ϕ m q qa x + (η : ℂ) * R₁)‖ ≤
          (BE12 + η_max * BR1) * Real.sqrt ω * η ^ (qa + 3) := by
        rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg ω),
          abs_of_pos hη_pos, hexp_norm, mul_one]
        exact (mul_le_mul_of_nonneg_left hI1_rem
          (mul_nonneg (Real.sqrt_nonneg ω) (pow_nonneg hη_pos.le _))).trans_eq (by ring)
      have ht2 : ‖(Real.sqrt ω : ℂ) * (η : ℂ) ^ (q + 2) *
            Complex.exp (Complex.I * (ω : ℂ) * ϕ (x, m x)) *
              (termE21 Ak ϕ m q x + (η : ℂ) * termE22 Ak ϕ m q x + (η : ℂ) ^ 2 * R₂)‖ ≤
          (η_max ^ (q - (qa + 1)) * tail_bd) * Real.sqrt ω * η ^ (qa + 3) := by
        rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg ω),
          abs_of_pos hη_pos, hexp_norm, mul_one]
        calc Real.sqrt ω * η ^ (q + 2) *
              ‖termE21 Ak ϕ m q x + (η : ℂ) * termE22 Ak ϕ m q x + (η : ℂ) ^ 2 * R₂‖
            ≤ Real.sqrt ω * (η_max ^ (q - (qa + 1)) * η ^ (qa + 3)) * tail_bd := by gcongr
          _ = _ := by ring
      calc ‖err1 + _ + _‖ ≤ (‖err1‖ + ‖_‖) + ‖_‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ (C₁ * η_max) * Real.sqrt ω * η ^ (qa + 3) +
              (BE12 + η_max * BR1) * Real.sqrt ω * η ^ (qa + 3) +
              (η_max ^ (q - (qa + 1)) * tail_bd) * Real.sqrt ω * η ^ (qa + 3) :=
            add_le_add (add_le_add herr1' ht1) ht2
        _ = (C₁ * η_max + BE12 + η_max * BR1 + η_max ^ (q - (qa + 1)) * tail_bd) *
              Real.sqrt ω * η ^ (qa + 1 + 2) := by ring
        _ ≤ C * Real.sqrt ω * η ^ (qa + 1 + 2) := by
            have hle : C₁ * η_max + BE12 + η_max * BR1 + η_max ^ (q - (qa + 1)) * tail_bd ≤ C :=
              (add_le_add ((le_add_of_nonneg_right hBE22_nn).trans
                (le_add_of_nonneg_right (mul_nonneg hη_max_pos.le hBR2_nn))) le_rfl).trans
                hC_odd_le
            gcongr

end SingleTermAsymptotic

end Papers.arxiv_0908_3416
