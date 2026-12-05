module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Motamed, Olof Runborg, "Taylor
   Expansion and Discretization Errors in Gaussian Beam Superposition", arXiv:0908.3416v2,
   https://arxiv.org/abs/0908.3416. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Non-Stationary Phase and Poisson Summation

Whole-line weak Sobolev integration by parts, the non-stationary phase oscillatory integral
estimate (`lem3`), and scaled Poisson summation for compactly supported $C^2$ functions on `ℝ`.

## Main declarations

* `Papers.«arxiv-0908.3416».WkpComplex`: complex-valued $W^{p,1}(\mathbb{R}; \mathbb{C})$ built
  as pairs of real `TauCeti.Wkp` elements.
* `Papers.«arxiv-0908.3416».wkpComplexValue`, `Papers.«arxiv-0908.3416».wkpComplexValue_def`,
  `Papers.«arxiv-0908.3416».integrable_wkpComplexValue`: pointwise complex representative of a
  `WkpComplex p` element and its global integrability.
* `Papers.«arxiv-0908.3416».norm_wkpComplex_le`,
  `Papers.«arxiv-0908.3416».wkpComplex_mem_of_contDiff`: embedding of integrable $C^p$ functions
  into `WkpComplex p` with an $L^1$ norm bound on the derivatives through order $p$.
* `Papers.«arxiv-0908.3416».integral_deriv_smul_eq_neg_of_hasWeakLineDerivOn`,
  `Papers.«arxiv-0908.3416».integral_deriv_mul_eq_neg_of_hasWeakLineDerivOn`,
  `Papers.«arxiv-0908.3416».integral_deriv_mul_eq_neg_complex`: whole-line $L^1$ weak
  integration by parts against bounded $C^1$ functions.
* `Papers.«arxiv-0908.3416».hasWeakLineDerivOn_smul_of_bounded`,
  `Papers.«arxiv-0908.3416».hasWeakLineDerivOn_mul_of_bounded`,
  `Papers.«arxiv-0908.3416».hasWeakLineDerivOn_real_mul_complex`: weak product rule for
  multiplication by a bounded $C^1$ real function.
* `Papers.«arxiv-0908.3416».bounded_iteratedDeriv_inv`: uniform derivative bounds for reciprocals
  of $C_b^n$ real functions bounded away from zero.
* `Papers.«arxiv-0908.3416».lem3_chain`,
  `Papers.«arxiv-0908.3416».lem3_wkp_general`,
  `Papers.«arxiv-0908.3416».lem3_wkp_general_pos`,
  `Papers.«arxiv-0908.3416».lem3_wkp_general_sgn`,
  `Papers.«arxiv-0908.3416».lem3`,
  `Papers.«arxiv-0908.3416».lem3_of_contDiff`,
  `Papers.«arxiv-0908.3416».lem3_of_contDiff_pos`,
  `Papers.«arxiv-0908.3416».lem3_of_contDiff_sgn`: non-stationary phase oscillatory integral
  bounds for weak Sobolev and classical $C^p$ integrands.
* `Papers.«arxiv-0908.3416».summable_int_mul_of_hasCompactSupport`,
  `Papers.«arxiv-0908.3416».summable_fourier_scaled_of_compact_contDiff`,
  `Papers.«arxiv-0908.3416».tsum_eq_tsum_fourier_of_compact_contDiff`,
  `Papers.«arxiv-0908.3416».integral_sub_mul_tsum_of_compact_contDiff`: scaled Poisson summation
  and remainder identity for compactly supported $C^2$ functions.

## Source correspondence

* `gb_arXiv2.tex` (`arXiv:0908.3416v2`, §4.2):
  * Lemma 4 (Eq. (44)): `lem3`, `lem3_wkp_general`, `lem3_wkp_general_pos`,
    `lem3_wkp_general_sgn`, `lem3_of_contDiff`, `lem3_of_contDiff_pos`, `lem3_of_contDiff_sgn`.
  * Poisson summation in §4.2: `summable_int_mul_of_hasCompactSupport`,
    `summable_fourier_scaled_of_compact_contDiff`, `tsum_eq_tsum_fourier_of_compact_contDiff`,
    `integral_sub_mul_tsum_of_compact_contDiff`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_0908_3416

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal FourierTransform Real Topology

private lemma contDiff_deriv_of_succ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {k : ℕ} (hf : ContDiff ℝ (k + 1 : ℕ) f) :
    ContDiff ℝ (k : ℕ) (deriv f) := by
  have hf' : ContDiff ℝ ((k : ℕ∞ω) + 1) f := by exact_mod_cast hf
  exact hf'.deriv'

/-! ### 1. Complex Sobolev Space `W^{p,1}(ℝ; ℂ)` and Whole-Line Weak IBP -/

section WkpComplexSection

/-- Complex-valued whole-line Sobolev space `W^{p,1}(ℝ; ℂ)`, modeled as real and imaginary
parts in `TauCeti.Wkp volume (⊤ : Opens ℝ) 1 p`. -/
abbrev WkpComplex (p : ℕ) :=
  TauCeti.Wkp volume (⊤ : Opens ℝ) 1 p × TauCeti.Wkp volume (⊤ : Opens ℝ) 1 p

/-- Pointwise complex value of a `WkpComplex p` element on `ℝ`. -/
def wkpComplexValue (p : ℕ) (u : WkpComplex p) (z : ℝ) : ℂ :=
  (TauCeti.Wkp.value p u.1 z : ℂ) + Complex.I * (TauCeti.Wkp.value p u.2 z : ℂ)

/-- Defining formula for `wkpComplexValue`. -/
theorem wkpComplexValue_def (p : ℕ) (u : WkpComplex p) (z : ℝ) :
    wkpComplexValue p u z =
      (TauCeti.Wkp.value p u.1 z : ℂ) + Complex.I * (TauCeti.Wkp.value p u.2 z : ℂ) :=
  rfl

private lemma volume_restrict_opens_top :
    volume.restrict ((⊤ : Opens ℝ) : Set ℝ) = (volume : Measure ℝ) := by
  simp

/-- The pointwise representative `wkpComplexValue p u` is globally integrable on `ℝ`. -/
theorem integrable_wkpComplexValue (p : ℕ) (u : WkpComplex p) :
    Integrable (wkpComplexValue p u) := by
  have h1 : Integrable (TauCeti.Wkp.value p u.1 : ℝ → ℝ) := by
    simpa [volume_restrict_opens_top] using
      (memLp_one_iff_integrable.mp (Lp.memLp (TauCeti.Wkp.value p u.1)))
  have h2 : Integrable (TauCeti.Wkp.value p u.2 : ℝ → ℝ) := by
    simpa [volume_restrict_opens_top] using
      (memLp_one_iff_integrable.mp (Lp.memLp (TauCeti.Wkp.value p u.2)))
  exact (Complex.ofRealCLM.integrable_comp h1).add
    ((Complex.ofRealCLM.integrable_comp h2).const_mul Complex.I)

private lemma norm_proj_le_of_contDiff_integrable {p : ℕ} {g : ℝ → ℂ}
    (L : ℂ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) (hg : ContDiff ℝ p g)
    (hg_int : ∀ k ≤ p, Integrable (iteratedDeriv k g))
    (u : TauCeti.Wkp volume (⊤ : Opens ℝ) 1 p)
    (hu : (TauCeti.Wkp.value p u : ℝ → ℝ) =ᵐ[volume] L ∘ g) :
    ‖u‖ ≤ ∑ k ∈ Finset.range (p + 1), ∫ z : ℝ, ‖iteratedDeriv k g z‖ := by
  have hcd : ContDiffOn ℝ p (L ∘ g) ((⊤ : Opens ℝ) : Set ℝ) :=
    (L.contDiff.comp hg).contDiffOn
  have hu' : (TauCeti.Wkp.value p u : ℝ → ℝ) =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      L ∘ g := by
    simpa [volume_restrict_opens_top] using hu
  refine (TauCeti.Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn p u hcd hu').trans
    (Finset.sum_le_sum fun k hk ↦ ?_)
  have hkp : k ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hL_cd : ContDiff ℝ k (L ∘ g) := (L.contDiff.comp hg).of_le (by exact_mod_cast hkp)
  have h_aesm : AEStronglyMeasurable (iteratedFDeriv ℝ k (L ∘ g)) volume :=
    (hL_cd.continuous_iteratedFDeriv le_rfl).aestronglyMeasurable
  rw [volume_restrict_opens_top, lpNorm_one_eq_integral_norm h_aesm]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (hg_int k hkp).norm (Eventually.of_forall fun z ↦ ?_)
  have hg_k : ContDiff ℝ k g := hg.of_le (by exact_mod_cast hkp)
  have h1 := L.norm_iteratedFDeriv_comp_left hg_k.contDiffAt le_rfl (x := z)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv (f := g)] at h1
  exact h1.trans (mul_le_of_le_one_left (norm_nonneg _) hL)

private lemma memLp_comp_of_contDiff_integrable {p : ℕ} {g : ℝ → ℂ}
    (L : ℂ →L[ℝ] ℝ) (hg : ContDiff ℝ p g)
    (hg_int : ∀ k ≤ p, Integrable (iteratedDeriv k g)) :
    ∀ k ≤ p, MemLp (iteratedFDeriv ℝ k (L ∘ g)) 1
      (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
  intro k hk
  rw [volume_restrict_opens_top, memLp_one_iff_integrable]
  have hg_k : ContDiff ℝ k g := hg.of_le (by exact_mod_cast hk)
  have hL_cd : ContDiff ℝ k (L ∘ g) := (L.contDiff.comp hg).of_le (by exact_mod_cast hk)
  refine ((hg_int k hk).norm.const_mul ‖L‖).mono'
    (hL_cd.continuous_iteratedFDeriv le_rfl).aestronglyMeasurable
    (Eventually.of_forall fun z ↦ ?_)
  have h1 := L.norm_iteratedFDeriv_comp_left hg_k.contDiffAt le_rfl (x := z)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv (f := g)] at h1
  exact h1

/-- Norm bound for a `WkpComplex p` element representing a `C^p` function with integrable
derivatives through order `p`. -/
theorem norm_wkpComplex_le {p : ℕ} {g : ℝ → ℂ} (u : WkpComplex p)
    (hg : ContDiff ℝ p g) (hg_int : ∀ k ≤ p, Integrable (iteratedDeriv k g))
    (hu : wkpComplexValue p u =ᵐ[volume] g) :
    ‖u.1‖ + ‖u.2‖ ≤ 2 * ∑ k ∈ Finset.range (p + 1), ∫ z : ℝ, ‖iteratedDeriv k g z‖ := by
  have hre : ‖Complex.reCLM‖ ≤ 1 :=
    Complex.reCLM.opNorm_le_bound zero_le_one fun z ↦ by
      simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm z
  have him : ‖Complex.imCLM‖ ≤ 1 :=
    Complex.imCLM.opNorm_le_bound zero_le_one fun z ↦ by
      simpa [Real.norm_eq_abs] using Complex.abs_im_le_norm z
  have hu_re : (TauCeti.Wkp.value p u.1 : ℝ → ℝ) =ᵐ[volume] Complex.reCLM ∘ g := by
    filter_upwards [hu] with z hz
    simpa [wkpComplexValue] using congrArg Complex.re hz
  have hu_im : (TauCeti.Wkp.value p u.2 : ℝ → ℝ) =ᵐ[volume] Complex.imCLM ∘ g := by
    filter_upwards [hu] with z hz
    simpa [wkpComplexValue] using congrArg Complex.im hz
  have h1 := norm_proj_le_of_contDiff_integrable Complex.reCLM hre hg hg_int u.1 hu_re
  have h2 := norm_proj_le_of_contDiff_integrable Complex.imCLM him hg hg_int u.2 hu_im
  linarith

/-- Any `C^p` function `g : ℝ → ℂ` whose derivatives through order `p` are integrable on `ℝ`
defines an element of `WkpComplex p` with an `L^1` Sobolev norm bound. -/
theorem wkpComplex_mem_of_contDiff {p : ℕ} {g : ℝ → ℂ} (hg : ContDiff ℝ p g)
    (hg_int : ∀ k ≤ p, Integrable (iteratedDeriv k g)) :
    ∃ u : WkpComplex p, wkpComplexValue p u =ᵐ[volume] g ∧
      ‖u.1‖ + ‖u.2‖ ≤ 2 * ∑ k ∈ Finset.range (p + 1), ∫ z : ℝ, ‖iteratedDeriv k g z‖ := by
  obtain ⟨u1, hu1⟩ := TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn p
    (Complex.reCLM.contDiff.comp hg).contDiffOn
    (memLp_comp_of_contDiff_integrable Complex.reCLM hg hg_int)
  obtain ⟨u2, hu2⟩ := TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn p
    (Complex.imCLM.contDiff.comp hg).contDiffOn
    (memLp_comp_of_contDiff_integrable Complex.imCLM hg hg_int)
  have hu1' : (TauCeti.Wkp.value p u1 : ℝ → ℝ) =ᵐ[volume] Complex.reCLM ∘ g := by
    simpa [volume_restrict_opens_top] using hu1
  have hu2' : (TauCeti.Wkp.value p u2 : ℝ → ℝ) =ᵐ[volume] Complex.imCLM ∘ g := by
    simpa [volume_restrict_opens_top] using hu2
  have hae : wkpComplexValue p (u1, u2) =ᵐ[volume] g := by
    filter_upwards [hu1', hu2'] with z h1 h2
    rw [wkpComplexValue_def, h1, h2]
    calc ((Complex.reCLM (g z) : ℝ) : ℂ) + Complex.I * ((Complex.imCLM (g z) : ℝ) : ℂ)
        = ↑(g z).re + ↑(g z).im * Complex.I := by simp [mul_comm]
      _ = g z := Complex.re_add_im (g z)
  exact ⟨(u1, u2), hae, norm_wkpComplex_le (u1, u2) hg hg_int hae⟩

private lemma integrable_smul_of_bounded {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : ℝ → ℝ} {u : ℝ → F} (ha_cont : Continuous a) (ha_bd : ∃ M : ℝ, ∀ z : ℝ, |a z| ≤ M)
    (hu_int : Integrable u) :
    Integrable (fun z : ℝ ↦ a z • u z) := by
  obtain ⟨M, hM⟩ := ha_bd
  refine (hu_int.norm.const_mul (max M 0)).mono'
    (ha_cont.aestronglyMeasurable.smul hu_int.1) (Eventually.of_forall fun z ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((hM z).trans (le_max_left M 0)) (norm_nonneg _)

/-- Whole-line `L^1` weak integration by parts for Banach-valued functions against a bounded
`C^1` real multiplier. -/
theorem integral_deriv_smul_eq_neg_of_hasWeakLineDerivOn
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u u' : ℝ → F} {φ : ℝ → ℝ}
    (hu_deriv : TauCeti.HasWeakLineDerivOn volume ⊤ u u' 1)
    (hu_int : Integrable u) (hu'_int : Integrable u')
    (hφ : ContDiff ℝ 1 φ)
    (hφ0 : ∃ M₀ : ℝ, ∀ z : ℝ, |φ z| ≤ M₀)
    (hφ1 : ∃ M₁ : ℝ, ∀ z : ℝ, |deriv φ z| ≤ M₁) :
    ∫ z : ℝ, deriv φ z • u z = - ∫ z : ℝ, φ z • u' z := by
  have := hu_deriv.completeSpace
  obtain ⟨M₀, hM₀⟩ := hφ0
  obtain ⟨M₁, hM₁⟩ := hφ1
  obtain ⟨c, hc⟩ := hu_deriv.exists_ae_eq_add_intervalIntegral_top 0
  let v : ℝ → F := fun t ↦ c + ∫ s in (0 : ℝ)..t, u' s
  have hv_cont : Continuous v := continuous_const.add (hu'_int.continuous_primitive 0)
  have hv_int : Integrable v := hu_int.congr hc
  have htop_tend : Tendsto v atTop (𝓝 (c + ∫ s in Ioi (0 : ℝ), u' s)) :=
    tendsto_const_nhds.add (intervalIntegral_tendsto_integral_Ioi 0 hu'_int.integrableOn tendsto_id)
  have hv_top_lim : c + ∫ s in Ioi (0 : ℝ), u' s = 0 := by
    have hfilt : IntegrableAtFilter v atTop volume := ⟨Ioi 0, Ioi_mem_atTop 0, hv_int.integrableOn⟩
    refine hfilt.eq_zero_of_tendsto (fun s hs ↦ ?_) htop_tend
    obtain ⟨b, hb⟩ := mem_atTop_sets.mp hs
    rw [← top_le_iff, ← Real.volume_Ici (a := b)]
    exact measure_mono hb
  have hv_top : Tendsto v atTop (𝓝 0) := by rwa [hv_top_lim] at htop_tend
  have hbot_tend : Tendsto v atBot (𝓝 (c - ∫ s in Iic (0 : ℝ), u' s)) := by
    have hprim := intervalIntegral_tendsto_integral_Iic 0 hu'_int.integrableOn tendsto_id
    have heq : v = fun t ↦ c - ∫ s in t..(0 : ℝ), u' s := by
      ext t
      dsimp [v]
      rw [sub_eq_add_neg, ← intervalIntegral.integral_symm]
    rw [heq]
    exact tendsto_const_nhds.sub hprim
  have hv_bot_lim : c - ∫ s in Iic (0 : ℝ), u' s = 0 := by
    have hfilt : IntegrableAtFilter v atBot volume := ⟨Iic 0, Iic_mem_atBot 0, hv_int.integrableOn⟩
    refine hfilt.eq_zero_of_tendsto (fun s hs ↦ ?_) hbot_tend
    obtain ⟨b, hb⟩ := mem_atBot_sets.mp hs
    rw [← top_le_iff, ← Real.volume_Iic (a := b)]
    exact measure_mono hb
  have hv_bot : Tendsto v atBot (𝓝 0) := by rwa [hv_bot_lim] at hbot_tend
  have h_ibp : ∀ R : ℝ, 0 ≤ R →
      ∫ t in (-R)..R, deriv φ t • v t =
        φ R • v R - φ (-R) • v (-R) - ∫ t in (-R)..R, φ t • u' t := by
    intro R hR
    let Ω_R : Opens ℝ := ⟨Ioo (-R) R, isOpen_Ioo⟩
    exact (hu_deriv.mono (Ω' := Ω_R) le_top).integral_deriv_smul_eq_sub
      hu'_int.integrableOn hv_cont.continuousOn (ae_restrict_of_ae hc) (neg_le_self hR) hφ
  have hint_lhs : Integrable (fun t ↦ deriv φ t • v t) :=
    integrable_smul_of_bounded (hφ.continuous_deriv le_rfl) ⟨M₁, hM₁⟩ hv_int
  have hint_rhs : Integrable (fun t ↦ φ t • u' t) :=
    integrable_smul_of_bounded hφ.continuous ⟨M₀, hM₀⟩ hu'_int
  have htend_bdy_r : Tendsto (fun R : ℝ ↦ φ R • v R) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun R ↦ ?_)
      (by simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hv_top).const_mul (max M₀ 0)))
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((hM₀ R).trans (le_max_left M₀ 0)) (norm_nonneg _)
  have htend_bdy_l : Tendsto (fun R : ℝ ↦ φ (-R) • v (-R)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun R ↦ ?_)
      (by simpa using (tendsto_zero_iff_norm_tendsto_zero.mp
        (hv_bot.comp tendsto_neg_atTop_atBot)).const_mul (max M₀ 0)))
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((hM₀ (-R)).trans (le_max_left M₀ 0)) (norm_nonneg _)
  have htend_rhs : Tendsto (fun R : ℝ ↦
      φ R • v R - φ (-R) • v (-R) - ∫ t in (-R)..R, φ t • u' t) atTop
      (𝓝 (0 - 0 - ∫ t : ℝ, φ t • u' t)) :=
    (htend_bdy_r.sub htend_bdy_l).sub
      (intervalIntegral_tendsto_integral hint_rhs tendsto_neg_atTop_atBot tendsto_id)
  have htend_lhs : Tendsto (fun R : ℝ ↦
      φ R • v R - φ (-R) • v (-R) - ∫ t in (-R)..R, φ t • u' t) atTop
      (𝓝 (∫ t : ℝ, deriv φ t • v t)) :=
    (intervalIntegral_tendsto_integral hint_lhs tendsto_neg_atTop_atBot tendsto_id).congr'
      (by filter_upwards [Ici_mem_atTop (0 : ℝ)] with R hR; exact h_ibp R hR)
  have heq_v : ∫ t : ℝ, deriv φ t • v t = - ∫ t : ℝ, φ t • u' t := by
    simpa using tendsto_nhds_unique htend_lhs htend_rhs
  have heq_uv : ∫ t : ℝ, deriv φ t • u t = ∫ t : ℝ, deriv φ t • v t :=
    integral_congr_ae (hc.mono fun t ht ↦ by change deriv φ t • u t = deriv φ t • v t; rw [ht])
  exact heq_uv.trans heq_v

/-- Whole-line `L^1` weak integration by parts for real-valued functions against a bounded
`C^1` real multiplier. -/
theorem integral_deriv_mul_eq_neg_of_hasWeakLineDerivOn {u u' φ : ℝ → ℝ}
    (hu_deriv : TauCeti.HasWeakLineDerivOn volume ⊤ u u' 1)
    (hu_int : Integrable u) (hu'_int : Integrable u')
    (hφ : ContDiff ℝ 1 φ)
    (hφ0 : ∃ M₀ : ℝ, ∀ z : ℝ, |φ z| ≤ M₀)
    (hφ1 : ∃ M₁ : ℝ, ∀ z : ℝ, |deriv φ z| ≤ M₁) :
    ∫ z : ℝ, deriv φ z * u z = - ∫ z : ℝ, φ z * u' z := by
  simpa only [smul_eq_mul] using
    integral_deriv_smul_eq_neg_of_hasWeakLineDerivOn hu_deriv hu_int hu'_int hφ hφ0 hφ1

/-- Whole-line `L^1` weak integration by parts for complex-valued functions against a bounded
`C^1` complex multiplier. -/
theorem integral_deriv_mul_eq_neg_complex {u u' φ : ℝ → ℂ}
    (hu_deriv : TauCeti.HasWeakLineDerivOn volume ⊤ u u' 1)
    (hu_int : Integrable u) (hu'_int : Integrable u')
    (hφ : ContDiff ℝ 1 φ)
    (hφ0 : ∃ M₀ : ℝ, ∀ z : ℝ, ‖φ z‖ ≤ M₀)
    (hφ1 : ∃ M₁ : ℝ, ∀ z : ℝ, ‖deriv φ z‖ ≤ M₁) :
    ∫ z : ℝ, deriv φ z * u z = - ∫ z : ℝ, φ z * u' z := by
  obtain ⟨M₀, hM₀⟩ := hφ0
  obtain ⟨M₁, hM₁⟩ := hφ1
  let φ_re : ℝ → ℝ := Complex.reCLM ∘ φ
  let φ_im : ℝ → ℝ := Complex.imCLM ∘ φ
  have hφ_re : ContDiff ℝ 1 φ_re := Complex.reCLM.contDiff.comp hφ
  have hφ_im : ContDiff ℝ 1 φ_im := Complex.imCLM.contDiff.comp hφ
  have hd_re : ∀ z : ℝ, deriv φ_re z = (deriv φ z).re := fun z ↦
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt z
      ((hφ.differentiable one_ne_zero z).hasDerivAt)).deriv
  have hd_im : ∀ z : ℝ, deriv φ_im z = (deriv φ z).im := fun z ↦
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt z
      ((hφ.differentiable one_ne_zero z).hasDerivAt)).deriv
  have hre0 : ∃ M : ℝ, ∀ z : ℝ, |φ_re z| ≤ M :=
    ⟨M₀, fun z ↦ (Complex.abs_re_le_norm (φ z)).trans (hM₀ z)⟩
  have him0 : ∃ M : ℝ, ∀ z : ℝ, |φ_im z| ≤ M :=
    ⟨M₀, fun z ↦ (Complex.abs_im_le_norm (φ z)).trans (hM₀ z)⟩
  have hre1 : ∃ M : ℝ, ∀ z : ℝ, |deriv φ_re z| ≤ M :=
    ⟨M₁, fun z ↦ by rw [hd_re z]; exact (Complex.abs_re_le_norm (deriv φ z)).trans (hM₁ z)⟩
  have him1 : ∃ M : ℝ, ∀ z : ℝ, |deriv φ_im z| ≤ M :=
    ⟨M₁, fun z ↦ by rw [hd_im z]; exact (Complex.abs_im_le_norm (deriv φ z)).trans (hM₁ z)⟩
  have hibp_re := integral_deriv_smul_eq_neg_of_hasWeakLineDerivOn
    hu_deriv hu_int hu'_int hφ_re hre0 hre1
  have hibp_im := integral_deriv_smul_eq_neg_of_hasWeakLineDerivOn
    hu_deriv hu_int hu'_int hφ_im him0 him1
  have hi_re : Integrable (fun z : ℝ ↦ deriv φ_re z • u z) :=
    integrable_smul_of_bounded (hφ_re.continuous_deriv le_rfl) hre1 hu_int
  have hi_im : Integrable (fun z : ℝ ↦ Complex.I * (deriv φ_im z • u z)) :=
    (integrable_smul_of_bounded (hφ_im.continuous_deriv le_rfl) him1 hu_int).const_mul Complex.I
  have hi_re' : Integrable (fun z : ℝ ↦ φ_re z • u' z) :=
    integrable_smul_of_bounded hφ_re.continuous hre0 hu'_int
  have hi_im' : Integrable (fun z : ℝ ↦ Complex.I * (φ_im z • u' z)) :=
    (integrable_smul_of_bounded hφ_im.continuous him0 hu'_int).const_mul Complex.I
  have hlhs : (fun z : ℝ ↦ deriv φ z * u z) =
      fun z : ℝ ↦ deriv φ_re z • u z + Complex.I * (deriv φ_im z • u z) := by
    ext z
    rw [hd_re z, hd_im z, Complex.real_smul, Complex.real_smul]
    conv_lhs => rw [← Complex.re_add_im (deriv φ z)]
    ring
  have hrhs : (fun z : ℝ ↦ φ z * u' z) =
      fun z : ℝ ↦ φ_re z • u' z + Complex.I * (φ_im z • u' z) := by
    ext z
    rw [Complex.real_smul, Complex.real_smul]
    dsimp [φ_re, φ_im]
    conv_lhs => rw [← Complex.re_add_im (φ z)]
    ring
  rw [hlhs, hrhs, integral_add hi_re hi_im, integral_add hi_re' hi_im',
    integral_const_mul Complex.I, integral_const_mul Complex.I, hibp_re, hibp_im]
  ring

private lemma prod_bound_of_bounds {f g : ℝ → ℝ} {C M : ℝ}
    (hf : ∀ z, |f z| ≤ C) (hg : ∀ z, |g z| ≤ M) :
    ∃ K : ℝ, ∀ z : ℝ, |f z * g z| ≤ K :=
  ⟨max C 0 * max M 0, fun z ↦ by
    rw [abs_mul]
    exact mul_le_mul ((hf z).trans (le_max_left C 0)) ((hg z).trans (le_max_left M 0))
      (abs_nonneg _) (le_max_right _ _)⟩

/-- Weak product rule on `ℝ` for scaling a Banach-valued function by a bounded `C^1` real
function. -/
theorem hasWeakLineDerivOn_smul_of_bounded
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : ℝ → ℝ} {u u' : ℝ → F}
    (ha : ContDiff ℝ 1 a)
    (ha0 : ∃ M₀ : ℝ, ∀ z : ℝ, |a z| ≤ M₀)
    (ha1 : ∃ M₁ : ℝ, ∀ z : ℝ, |deriv a z| ≤ M₁)
    (hu_deriv : TauCeti.HasWeakLineDerivOn volume ⊤ u u' 1)
    (hu_int : Integrable u) (hu'_int : Integrable u') :
    TauCeti.HasWeakLineDerivOn volume ⊤
      (fun z ↦ a z • u z) (fun z ↦ deriv a z • u z + a z • u' z) 1 := by
  have := hu_deriv.completeSpace
  obtain ⟨M₀, hM₀⟩ := ha0
  obtain ⟨M₁, hM₁⟩ := ha1
  have h1_int : Integrable (fun z ↦ a z • u z) :=
    integrable_smul_of_bounded ha.continuous ⟨M₀, hM₀⟩ hu_int
  have h2_int : Integrable (fun z ↦ deriv a z • u z + a z • u' z) :=
    (integrable_smul_of_bounded (ha.continuous_deriv le_rfl) ⟨M₁, hM₁⟩ hu_int).add
      (integrable_smul_of_bounded ha.continuous ⟨M₀, hM₀⟩ hu'_int)
  refine TauCeti.hasWeakLineDerivOn_iff_testFunction.2
    ⟨inferInstance, h1_int.locallyIntegrable.locallyIntegrableOn _,
      h2_int.locallyIntegrable.locallyIntegrableOn _, fun φ ↦ ?_⟩
  let ψ : ℝ → ℝ := fun z ↦ (φ : ℝ → ℝ) z * a z
  have hφ1 : ContDiff ℝ 1 (φ : ℝ → ℝ) := φ.contDiff.of_le (by simp)
  have hψ : ContDiff ℝ 1 ψ := hφ1.mul ha
  obtain ⟨C₀, hC₀⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  obtain ⟨C₁, hC₁⟩ := (hφ1.continuous_deriv le_rfl).bounded_above_of_compact_support
    φ.hasCompactSupport.deriv
  have hC₀' : ∀ z, |(φ : ℝ → ℝ) z| ≤ C₀ := fun z ↦ by simpa using hC₀ z
  have hC₁' : ∀ z, |deriv (φ : ℝ → ℝ) z| ≤ C₁ := fun z ↦ by simpa using hC₁ z
  obtain ⟨K₁₀, hK₁₀⟩ := prod_bound_of_bounds hC₁' hM₀
  obtain ⟨K₀₁, hK₀₁⟩ := prod_bound_of_bounds hC₀' hM₁
  have hψ0 := prod_bound_of_bounds hC₀' hM₀
  have hdψ : ∀ z : ℝ, deriv ψ z = deriv (φ : ℝ → ℝ) z * a z + (φ : ℝ → ℝ) z * deriv a z :=
    fun z ↦ deriv_mul ((hφ1.differentiable one_ne_zero) z) ((ha.differentiable one_ne_zero) z)
  have hψ1 : ∃ N₁ : ℝ, ∀ z : ℝ, |deriv ψ z| ≤ N₁ :=
    ⟨K₁₀ + K₀₁, fun z ↦ by rw [hdψ z]; exact (abs_add_le _ _).trans (add_le_add (hK₁₀ z) (hK₀₁ z))⟩
  have hibp := integral_deriv_smul_eq_neg_of_hasWeakLineDerivOn hu_deriv hu_int hu'_int hψ hψ0 hψ1
  have hint1 : Integrable (fun z ↦ (deriv (φ : ℝ → ℝ) z * a z) • u z) :=
    integrable_smul_of_bounded ((hφ1.continuous_deriv le_rfl).mul ha.continuous) ⟨K₁₀, hK₁₀⟩ hu_int
  have hint2 : Integrable (fun z ↦ ((φ : ℝ → ℝ) z * deriv a z) • u z) :=
    integrable_smul_of_bounded (φ.continuous.mul (ha.continuous_deriv le_rfl)) ⟨K₀₁, hK₀₁⟩ hu_int
  have hint3 : Integrable (fun z ↦ (φ : ℝ → ℝ) z • (deriv a z • u z)) := by
    simpa only [smul_smul] using hint2
  have hint4 : Integrable (fun z ↦ (φ : ℝ → ℝ) z • (a z • u' z)) :=
    integrable_smul_of_bounded φ.continuous ⟨C₀, hC₀'⟩
      (integrable_smul_of_bounded ha.continuous ⟨M₀, hM₀⟩ hu'_int)
  have hlhs_eq : ∫ z : ℝ, lineDeriv ℝ (φ : ℝ → ℝ) z 1 • (a z • u z) =
      ∫ z : ℝ, (deriv (φ : ℝ → ℝ) z * a z) • u z := by
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp [smul_smul]
  have hibp' : (∫ z : ℝ, (deriv (φ : ℝ → ℝ) z * a z) • u z) +
      (∫ z : ℝ, ((φ : ℝ → ℝ) z * deriv a z) • u z) =
      - ∫ z : ℝ, ψ z • u' z := by
    rw [← integral_add hint1 hint2]
    refine (integral_congr_ae (Eventually.of_forall fun z ↦ ?_)).trans hibp
    rw [hdψ z, add_smul]
  have hrhs_eq : ∫ z : ℝ, (φ : ℝ → ℝ) z • (deriv a z • u z + a z • u' z) =
      (∫ z : ℝ, ((φ : ℝ → ℝ) z * deriv a z) • u z) + ∫ z : ℝ, ψ z • u' z := by
    simp_rw [smul_add]
    rw [integral_add hint3 hint4]
    simp [ψ, smul_smul]
  rw [hlhs_eq, hrhs_eq]
  exact eq_neg_of_add_eq_zero_left (by rw [← add_assoc, hibp', neg_add_cancel])

/-- Weak product rule on `ℝ` for two real-valued functions when the first factor is bounded and
`C^1` with bounded derivative. -/
theorem hasWeakLineDerivOn_mul_of_bounded {a u u' : ℝ → ℝ}
    (ha : ContDiff ℝ 1 a)
    (ha0 : ∃ M₀ : ℝ, ∀ z : ℝ, |a z| ≤ M₀)
    (ha1 : ∃ M₁ : ℝ, ∀ z : ℝ, |deriv a z| ≤ M₁)
    (hu_deriv : TauCeti.HasWeakLineDerivOn volume ⊤ u u' 1)
    (hu_int : Integrable u) (hu'_int : Integrable u') :
    TauCeti.HasWeakLineDerivOn volume ⊤
      (fun z ↦ a z * u z) (fun z ↦ deriv a z * u z + a z * u' z) 1 := by
  simpa only [smul_eq_mul] using
    hasWeakLineDerivOn_smul_of_bounded ha ha0 ha1 hu_deriv hu_int hu'_int

/-- Weak product rule on `ℝ` for multiplying a complex-valued weakly differentiable function by
a bounded `C^1` real function. -/
theorem hasWeakLineDerivOn_real_mul_complex {a : ℝ → ℝ} {u u' : ℝ → ℂ}
    (ha : ContDiff ℝ 1 a)
    (ha0 : ∃ M₀ : ℝ, ∀ z : ℝ, |a z| ≤ M₀)
    (ha1 : ∃ M₁ : ℝ, ∀ z : ℝ, |deriv a z| ≤ M₁)
    (hu_deriv : TauCeti.HasWeakLineDerivOn volume ⊤ u u' 1)
    (hu_int : Integrable u) (hu'_int : Integrable u') :
    TauCeti.HasWeakLineDerivOn volume ⊤
      (fun z ↦ Complex.ofReal (a z) * u z)
      (fun z ↦ Complex.ofReal (deriv a z) * u z + Complex.ofReal (a z) * u' z) 1 := by
  simpa only [Complex.real_smul] using
    hasWeakLineDerivOn_smul_of_bounded ha ha0 ha1 hu_deriv hu_int hu'_int

end WkpComplexSection

/-! ### 2. Non-Stationary Phase Lemma (`lem3`, Eq. `oscintestimate`) -/

section NonStationaryPhaseSection

/-- Uniform bounds on the iterated derivatives of `z ↦ (f z)⁻¹` when `f : ℝ → ℝ` is `C_b^n`
and uniformly bounded below by `c₀ > 0`. -/
theorem bounded_iteratedDeriv_inv {f : ℝ → ℝ} {n : ℕ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hf : ContDiff ℝ n f) (hf_pos : ∀ z : ℝ, c₀ ≤ f z)
    (hf_bd : ∀ k ≤ n, ∃ B : ℝ, ∀ z : ℝ, |iteratedDeriv k f z| ≤ B) :
    ∀ k ≤ n, ∃ B : ℝ, ∀ z : ℝ, |iteratedDeriv k (fun z ↦ (f z)⁻¹) z| ≤ B := by
  let invf : ℝ → ℝ := fun z ↦ (f z)⁻¹
  have hinv_cd : ContDiff ℝ n invf := hf.inv fun z ↦ (hc₀.trans_le (hf_pos z)).ne'
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hkn
    cases k with
    | zero =>
      refine ⟨c₀⁻¹, fun z ↦ ?_⟩
      have hz : 0 < f z := hc₀.trans_le (hf_pos z)
      simp only [iteratedDeriv_zero, abs_inv, abs_of_pos hz]
      exact inv_anti₀ hc₀ (hf_pos z)
    | succ k' =>
      have hsub : ∀ j ≤ k', ∃ B : ℝ, ∀ z : ℝ, |iteratedDeriv j invf z| ≤ B :=
        fun j hj ↦ ih j (Nat.lt_succ_of_le hj) (by omega)
      choose Binv hBinv using fun j : Fin (k' + 1) ↦ hsub j.1 (Nat.lt_succ_iff.mp j.2)
      choose Bf hBf using fun j : Fin (k' + 2) ↦ hf_bd j.1 (by omega)
      let B' : ℕ → ℝ := fun j ↦ if h : j ≤ k' then max (Binv ⟨j, Nat.lt_succ_of_le h⟩) 0 else 0
      let Bf' : ℕ → ℝ := fun j ↦ if h : j ≤ k' + 1 then max (Bf ⟨j, Nat.lt_succ_of_le h⟩) 0 else 0
      let S : ℝ := ∑ j ∈ Finset.range (k' + 1),
        ((k' + 1).choose j : ℝ) * B' j * Bf' (k' + 1 - j)
      have hB'_nonneg : ∀ j, 0 ≤ B' j := fun j ↦ by
        dsimp only [B']; split_ifs <;> positivity
      have hBf'_nonneg : ∀ j, 0 ≤ Bf' j := fun j ↦ by
        dsimp only [Bf']; split_ifs <;> positivity
      have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun j _ ↦
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB'_nonneg j)) (hBf'_nonneg _)
      refine ⟨c₀⁻¹ * S, fun z ↦ ?_⟩
      have hc1 : ContDiffAt ℝ ((k' + 1 : ℕ) : ℕ∞) invf z :=
        (hinv_cd.of_le (by exact_mod_cast hkn)).contDiffAt
      have hc2 : ContDiffAt ℝ ((k' + 1 : ℕ) : ℕ∞) f z :=
        (hf.of_le (by exact_mod_cast hkn)).contDiffAt
      have hprod : invf * f = fun _ : ℝ ↦ (1 : ℝ) := by
        ext y; simp [invf, (hc₀.trans_le (hf_pos y)).ne']
      have hzero : iteratedDeriv (k' + 1) (invf * f) z = 0 := by
        rw [hprod, iteratedDeriv_succ', deriv_const']; simp
      rw [iteratedDeriv_mul (n := k' + 1) hc1 hc2, Finset.sum_range_succ, Nat.choose_self,
        Nat.cast_one, one_mul, Nat.sub_self, iteratedDeriv_zero] at hzero
      have hmain : iteratedDeriv (k' + 1) invf z * f z =
          - ∑ j ∈ Finset.range (k' + 1), ((k' + 1).choose j : ℝ) *
            iteratedDeriv j invf z * iteratedDeriv (k' + 1 - j) f z :=
        eq_neg_of_add_eq_zero_right hzero
      have hsum_abs : |∑ j ∈ Finset.range (k' + 1), ((k' + 1).choose j : ℝ) *
          iteratedDeriv j invf z * iteratedDeriv (k' + 1 - j) f z| ≤ S := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
        have hjle : j ≤ k' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hsub_le : k' + 1 - j ≤ k' + 1 := by omega
        rw [abs_mul, abs_mul, Nat.abs_cast]
        refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) ?_
          (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hB'_nonneg j))
        · dsimp only [B']; split_ifs
          exact (hBinv ⟨j, Nat.lt_succ_of_le hjle⟩ z).trans (le_max_left _ _)
        · dsimp only [Bf']; split_ifs
          exact (hBf ⟨k' + 1 - j, Nat.lt_succ_of_le hsub_le⟩ z).trans (le_max_left _ _)
      have hz_pos : 0 < f z := hc₀.trans_le (hf_pos z)
      have hmul : |iteratedDeriv (k' + 1) invf z| * f z ≤ S := by
        rw [← abs_of_pos hz_pos, ← abs_mul, hmain, abs_neg]
        exact hsum_abs
      exact ((le_inv_mul_iff₀ hz_pos).mpr (by rw [mul_comm]; exact hmul)).trans
        (mul_le_mul_of_nonneg_right (inv_anti₀ hc₀ (hf_pos z)) hS_nonneg)

private lemma weakChain_mul {m : ℕ} {a : ℝ → ℝ} (ha : ContDiff ℝ m a)
    (ha_bd : ∀ j ≤ m, ∃ A : ℝ, 0 ≤ A ∧ ∀ z : ℝ, |iteratedDeriv j a z| ≤ A)
    (g : Fin (m + 1) → ℝ → ℂ)
    (hg_int : ∀ k, Integrable (g k))
    (hg_deriv : ∀ k : Fin m, TauCeti.HasWeakLineDerivOn volume ⊤ (g k.castSucc) (g k.succ) 1) :
    ∃ h : Fin (m + 1) → ℝ → ℂ,
      (∀ z : ℝ, h 0 z = Complex.ofReal (a z) * g 0 z) ∧
      (∀ k, Integrable (h k)) ∧
      (∀ k : Fin m, TauCeti.HasWeakLineDerivOn volume ⊤ (h k.castSucc) (h k.succ) 1) ∧
      (∀ k : Fin (m + 1), ∀ (A : ℕ → ℝ),
        (∀ j ≤ m, 0 ≤ A j ∧ ∀ z : ℝ, |iteratedDeriv j a z| ≤ A j) →
        ∫ z : ℝ, ‖h k z‖ ≤ ∑ j ∈ Finset.range (k.1 + 1),
          (k.1.choose j : ℝ) * A j * ∫ z : ℝ, ‖g ⟨k.1 - j, by omega⟩ z‖) := by
  let h : Fin (m + 1) → ℝ → ℂ := fun k z ↦
    ∑ j ∈ Finset.range (k.1 + 1), (k.1.choose j : ℂ) * Complex.ofReal (iteratedDeriv j a z) *
      g ⟨k.1 - j, by omega⟩ z
  have ha_cont : ∀ j ≤ m, Continuous (iteratedDeriv j a) := fun j hj ↦
    ha.continuous_iteratedDeriv j (by exact_mod_cast hj)
  have h_term_int : ∀ (k : ℕ) (hk : k ≤ m) (j : ℕ) (hj : j ≤ k) (c : ℂ),
      Integrable (fun z ↦ c * Complex.ofReal (iteratedDeriv j a z) * g ⟨k - j, by omega⟩ z) := by
    intro k hk j hj c
    obtain ⟨Aj, _, hAj⟩ := ha_bd j (hj.trans hk)
    have hmul : Integrable (fun z ↦ Complex.ofReal (iteratedDeriv j a z) *
        g ⟨k - j, by omega⟩ z) := by
      simpa only [Complex.real_smul] using
        integrable_smul_of_bounded (ha_cont j (hj.trans hk)) ⟨Aj, hAj⟩
          (hg_int ⟨k - j, by omega⟩)
    simpa only [mul_assoc] using hmul.const_mul c
  refine ⟨h, fun z ↦ by simp [h], fun k ↦ ?_, fun k ↦ ?_, fun k A hA ↦ ?_⟩
  · refine integrable_finsetSum (Finset.range (k.1 + 1)) fun j hj ↦ ?_
    exact h_term_int k.1 (Nat.lt_succ_iff.mp k.2) j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) _
  · have hk_lt : k.1 < m := k.isLt
    have h_term_deriv : ∀ j ∈ Finset.range (k.1 + 1),
        TauCeti.HasWeakLineDerivOn volume ⊤
          (fun z ↦ (k.1.choose j : ℂ) * Complex.ofReal (iteratedDeriv j a z) *
            g ⟨k.1 - j, by omega⟩ z)
          (fun z ↦ (k.1.choose j : ℂ) * (Complex.ofReal (iteratedDeriv (j + 1) a z) *
              g ⟨k.1 - j, by omega⟩ z +
            Complex.ofReal (iteratedDeriv j a z) * g ⟨k.1 + 1 - j, by omega⟩ z)) 1 := by
      intro j hj
      have hjk : j ≤ k.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hj1m : j + 1 ≤ m := by omega
      have ha_j : ContDiff ℝ 1 (iteratedDeriv j a) :=
        (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp
          (ha.of_le (by exact_mod_cast hj1m))).2
      obtain ⟨Aj, _, hAj⟩ := ha_bd j (by omega)
      obtain ⟨Aj1, _, hAj1⟩ := ha_bd (j + 1) hj1m
      have hstep := hasWeakLineDerivOn_real_mul_complex ha_j ⟨Aj, hAj⟩
        ⟨Aj1, fun z ↦ by rw [← iteratedDeriv_succ]; exact hAj1 z⟩
        (hg_deriv ⟨k.1 - j, by omega⟩) (hg_int ⟨k.1 - j, by omega⟩)
        (hg_int ⟨k.1 - j + 1, by omega⟩)
      have hsub_idx : (⟨k.1 - j, by omega⟩ : Fin m).succ = ⟨k.1 + 1 - j, by omega⟩ := by
        ext; dsimp; omega
      rw [show (⟨k.1 - j, by omega⟩ : Fin m).castSucc = ⟨k.1 - j, by omega⟩ from rfl,
        hsub_idx] at hstep
      have hstep_c := hstep.clm_comp (ContinuousLinearMap.mul ℝ ℂ (k.1.choose j : ℂ))
      refine (hstep_c.congr_ae (Eventually.of_forall fun z ↦ ?_)).congr_ae_deriv
        (Eventually.of_forall fun z ↦ ?_)
      · dsimp; ring
      · dsimp; rw [iteratedDeriv_succ]
    refine (TauCeti.HasWeakLineDerivOn.sum (Finset.range (k.1 + 1)) h_term_deriv).congr_ae_deriv
      (Eventually.of_forall fun z ↦ ?_)
    dsimp [h]
    let T : ℕ → ℂ := fun j ↦
      if h : j ≤ k.1 + 1 then Complex.ofReal (iteratedDeriv j a z) *
        g ⟨k.1 + 1 - j, by omega⟩ z else 0
    have hsplit : ∑ j ∈ Finset.range (k.1 + 1),
        (k.1.choose j : ℂ) * (Complex.ofReal (iteratedDeriv (j + 1) a z) *
          g ⟨k.1 - j, by omega⟩ z +
          Complex.ofReal (iteratedDeriv j a z) * g ⟨k.1 + 1 - j, by omega⟩ z) =
        ((∑ j ∈ Finset.range k.1, (k.1.choose j : ℂ) * T (j + 1)) + T (k.1 + 1)) +
        (T 0 + ∑ j ∈ Finset.range k.1, (k.1.choose (j + 1) : ℂ) * T (j + 1)) := by
      have h1 : ∑ j ∈ Finset.range (k.1 + 1), (k.1.choose j : ℂ) *
          Complex.ofReal (iteratedDeriv (j + 1) a z) * g ⟨k.1 - j, by omega⟩ z =
          (∑ j ∈ Finset.range k.1, (k.1.choose j : ℂ) * T (j + 1)) + T (k.1 + 1) := by
        rw [Finset.sum_range_succ]
        congr 1
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjlt : j < k.1 := Finset.mem_range.mp hj
          have hle : j + 1 ≤ k.1 + 1 := by omega
          have hidx : (⟨k.1 - j, by omega⟩ : Fin (m + 1)) = ⟨k.1 + 1 - (j + 1), by omega⟩ := by
            ext; dsimp; omega
          simp only [T, hle, ↓reduceDIte, hidx]; ring
        · simp [T]
      have h2 : ∑ j ∈ Finset.range (k.1 + 1), (k.1.choose j : ℂ) *
          Complex.ofReal (iteratedDeriv j a z) * g ⟨k.1 + 1 - j, by omega⟩ z =
          T 0 + ∑ j ∈ Finset.range k.1, (k.1.choose (j + 1) : ℂ) * T (j + 1) := by
        rw [Finset.sum_range_succ', add_comm]
        congr 1
        · simp [T]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjlt : j < k.1 := Finset.mem_range.mp hj
          have hle : j + 1 ≤ k.1 + 1 := by omega
          simp only [T, hle, ↓reduceDIte]; ring
      rw [← h1, ← h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hRHS : ∑ j ∈ Finset.range (k.1 + 2), ((k.1 + 1).choose j : ℂ) *
        Complex.ofReal (iteratedDeriv j a z) * g ⟨k.1 + 1 - j, by omega⟩ z =
        T 0 + (∑ j ∈ Finset.range k.1, ((k.1 + 1).choose (j + 1) : ℂ) * T (j + 1)) +
          T (k.1 + 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      congr 1
      · rw [add_comm]
        congr 1
        · simp [T]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjlt : j < k.1 := Finset.mem_range.mp hj
          have hle : j + 1 ≤ k.1 + 1 := by omega
          simp only [T, hle, ↓reduceDIte]; ring
      · simp [T]
    have h_pascal : ∑ j ∈ Finset.range k.1, (k.1.choose j : ℂ) * T (j + 1) +
        ∑ j ∈ Finset.range k.1, (k.1.choose (j + 1) : ℂ) * T (j + 1) =
        ∑ j ∈ Finset.range k.1, ((k.1 + 1).choose (j + 1) : ℂ) * T (j + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.choose_succ_succ k.1 j, Nat.cast_add]; ring
    rw [hsplit, hRHS]
    calc ((∑ j ∈ Finset.range k.1, (k.1.choose j : ℂ) * T (j + 1)) + T (k.1 + 1)) +
          (T 0 + ∑ j ∈ Finset.range k.1, (k.1.choose (j + 1) : ℂ) * T (j + 1))
        = T 0 + ((∑ j ∈ Finset.range k.1, (k.1.choose j : ℂ) * T (j + 1)) +
            ∑ j ∈ Finset.range k.1, (k.1.choose (j + 1) : ℂ) * T (j + 1)) + T (k.1 + 1) := by
          ring
      _ = T 0 + (∑ j ∈ Finset.range k.1, ((k.1 + 1).choose (j + 1) : ℂ) * T (j + 1)) +
            T (k.1 + 1) := by rw [h_pascal]
  · have h_int_term : ∀ j ∈ Finset.range (k.1 + 1),
        Integrable (fun z ↦ (k.1.choose j : ℝ) * A j * ‖g ⟨k.1 - j, by omega⟩ z‖) :=
      fun j hj ↦ ((hg_int ⟨k.1 - j, by omega⟩).norm).const_mul _
    have hpt : ∀ z : ℝ, ‖h k z‖ ≤ ∑ j ∈ Finset.range (k.1 + 1),
        (k.1.choose j : ℝ) * A j * ‖g ⟨k.1 - j, by omega⟩ z‖ := fun z ↦ by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
      have hjm : j ≤ m := by have := k.isLt; have := Finset.mem_range.mp hj; omega
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
      have hAj := (hA j hjm).2 z
      have hAnon := (hA j hjm).1
      gcongr
    have hint_norm : Integrable (fun z ↦ ‖h k z‖) := by
      have hk_int : Integrable (h k) := integrable_finsetSum (Finset.range (k.1 + 1)) fun j hj ↦
        h_term_int k.1 (Nat.lt_succ_iff.mp k.2) j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) _
      exact hk_int.norm
    calc ∫ z : ℝ, ‖h k z‖
        ≤ ∫ z : ℝ, ∑ j ∈ Finset.range (k.1 + 1),
            (k.1.choose j : ℝ) * A j * ‖g ⟨k.1 - j, by omega⟩ z‖ :=
          integral_mono hint_norm (integrable_finsetSum _ h_int_term) hpt
      _ = ∑ j ∈ Finset.range (k.1 + 1),
            (k.1.choose j : ℝ) * A j * ∫ z : ℝ, ‖g ⟨k.1 - j, by omega⟩ z‖ := by
          rw [integral_finsetSum _ h_int_term]
          exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _

/-- General non-stationary phase estimate for an $L^1$ weak-derivative chain of length `p + 1`
with negative phase sign `-I * ψ(δ z) / ε`, valid for all `0 < ε` and `0 < δ ≤ M_δ` with a
constant `C > 0` independent of `g`, `ε`, and `δ`. -/
theorem lem3_chain (p : ℕ) (ψ : ℝ → ℝ) (c₀ M_δ : ℝ)
    (hc₀ : 0 < c₀) (hMδ : 0 < M_δ)
    (hψ_cd : ContDiff ℝ (p + 1 : ℕ) ψ)
    (hψ_bd : ∀ k ≤ p, ∃ B : ℝ, ∀ z : ℝ, |iteratedDeriv k (deriv ψ) z| ≤ B)
    (hψ_pos : ∀ z : ℝ, c₀ ≤ deriv ψ z) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Fin (p + 1) → ℝ → ℂ),
      (∀ k, Integrable (g k)) →
      (∀ k : Fin p, TauCeti.HasWeakLineDerivOn volume ⊤ (g k.castSucc) (g k.succ) 1) →
      ∀ (ε δ : ℝ), 0 < ε → 0 < δ → δ ≤ M_δ →
        ‖∫ z : ℝ, g 0 z * Complex.exp (-Complex.I * (ψ (δ * z) : ℂ) / (ε : ℂ))‖ ≤
          C * (∑ k : Fin (p + 1), ∫ z : ℝ, ‖g k z‖) * (ε / δ) ^ p := by
  induction p with
  | zero =>
    refine ⟨1, one_pos, fun g hg_int _ ε δ hε hδ _ ↦ ?_⟩
    rw [Fin.sum_univ_one]
    simp only [pow_zero, mul_one, one_mul]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall ?_))
    intro z
    dsimp only
    have hnorm : ‖Complex.exp (-Complex.I * (ψ (δ * z) : ℂ) / (ε : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]
      have hrew : -Complex.I * (ψ (δ * z) : ℂ) / (ε : ℂ) =
          (((-ψ (δ * z) / ε : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [hrew]; simp
    rw [norm_mul, hnorm, mul_one]
  | succ n ih =>
    have hψ_cd_n : ContDiff ℝ (n + 1 : ℕ) ψ :=
      hψ_cd.of_le (by exact_mod_cast (by omega : n + 1 ≤ n + 2))
    obtain ⟨Cn, hCn_pos, hCn⟩ := ih hψ_cd_n (fun k hk ↦ hψ_bd k (by omega))
    have hdψ_cd : ContDiff ℝ (n + 1 : ℕ) (deriv ψ) := contDiff_deriv_of_succ hψ_cd
    have hinv_bd := bounded_iteratedDeriv_inv hc₀ hdψ_cd hψ_pos hψ_bd
    choose Binv hBinv using fun j : Fin (n + 2) ↦ hinv_bd j.1 (Nat.lt_succ_iff.mp j.2)
    let B' : ℕ → ℝ := fun j ↦ if h : j ≤ n + 1 then max (Binv ⟨j, Nat.lt_succ_of_le h⟩) 0 else 0
    have hB'_nonneg : ∀ j, 0 ≤ B' j := fun j ↦ by
      dsimp only [B']; split_ifs <;> positivity
    let K : ℝ := ∑ k : Fin (n + 1), ∑ j ∈ Finset.range (k.1 + 2),
      ((k.1 + 1).choose j : ℝ) * (M_δ ^ j * B' j)
    let C : ℝ := max 1 (Cn * K)
    have hC_pos : 0 < C := lt_of_lt_of_le one_pos (le_max_left 1 _)
    have h1C : 1 ≤ C := le_max_left 1 _
    have hCnKC : Cn * K ≤ C := le_max_right 1 _
    refine ⟨C, hC_pos, fun g hg_int hg_deriv ε δ hε hδ hδM ↦ ?_⟩
    let φ : ℝ → ℂ := fun z ↦ Complex.exp (-Complex.I * (ψ (δ * z) : ℂ) / (ε : ℂ))
    have hφ_norm : ∀ z : ℝ, ‖φ z‖ = 1 := fun z ↦ by
      dsimp [φ]; rw [Complex.norm_exp]
      have hrew : -Complex.I * (ψ (δ * z) : ℂ) / (ε : ℂ) =
          (((-ψ (δ * z) / ε : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [hrew]; simp
    have hsum_nonneg : 0 ≤ ∑ k : Fin (n + 2), ∫ z : ℝ, ‖g k z‖ :=
      Finset.sum_nonneg fun k _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
    by_cases hδε : δ ≤ ε
    · have h1pow : 1 ≤ (ε / δ) ^ (n + 1) := one_le_pow₀ ((one_le_div hδ).mpr hδε)
      have h0le : ∫ z : ℝ, ‖g 0 z‖ ≤ ∑ k : Fin (n + 2), ∫ z : ℝ, ‖g k z‖ :=
        Finset.single_le_sum (f := fun k : Fin (n + 2) ↦ ∫ z : ℝ, ‖g k z‖)
          (fun k _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (Finset.mem_univ (0 : Fin (n + 2)))
      calc ‖∫ z : ℝ, g 0 z * φ z‖
          ≤ ∫ z : ℝ, ‖g 0 z * φ z‖ := norm_integral_le_integral_norm _
        _ = ∫ z : ℝ, ‖g 0 z‖ :=
            integral_congr_ae (Eventually.of_forall fun z ↦ by
              dsimp only; rw [norm_mul, hφ_norm z, mul_one])
        _ ≤ ∑ k : Fin (n + 2), ∫ z : ℝ, ‖g k z‖ := h0le
        _ = 1 * (∑ k : Fin (n + 2), ∫ z : ℝ, ‖g k z‖) * 1 := by ring
        _ ≤ C * (∑ k : Fin (n + 2), ∫ z : ℝ, ‖g k z‖) * (ε / δ) ^ (n + 1) := by gcongr
    · have hinv_cd : ContDiff ℝ (n + 1 : ℕ) (fun y : ℝ ↦ (deriv ψ y)⁻¹) :=
        hdψ_cd.inv fun y ↦ (hc₀.trans_le (hψ_pos y)).ne'
      let inv_dψ : ℝ → ℝ := fun y ↦ (deriv ψ y)⁻¹
      let a : ℝ → ℝ := fun z ↦ inv_dψ (δ * z)
      have ha_cd : ContDiff ℝ (n + 1 : ℕ) a := hinv_cd.comp (contDiff_const.mul contDiff_id)
      let A : ℕ → ℝ := fun j ↦ M_δ ^ j * B' j
      have hA : ∀ j ≤ n + 1, 0 ≤ A j ∧ ∀ z : ℝ, |iteratedDeriv j a z| ≤ A j := by
        intro j hj
        refine ⟨mul_nonneg (pow_nonneg hMδ.le j) (hB'_nonneg j), fun z ↦ ?_⟩
        have hcomp : iteratedDeriv j a z = δ ^ j * iteratedDeriv j inv_dψ (δ * z) :=
          congrFun (iteratedDeriv_comp_const_mul (hinv_cd.of_le (by exact_mod_cast hj)) δ) z
        rw [hcomp, abs_mul, abs_pow, abs_of_pos hδ]
        have hb : |iteratedDeriv j inv_dψ (δ * z)| ≤ B' j := by
          dsimp only [B']; split_ifs
          exact (hBinv ⟨j, Nat.lt_succ_of_le hj⟩ (δ * z)).trans (le_max_left _ _)
        exact mul_le_mul (pow_le_pow_left₀ hδ.le hδM j) hb (abs_nonneg _) (pow_nonneg hMδ.le j)
      obtain ⟨h, hh0, hh_int, hh_deriv, hh_bd⟩ :=
        weakChain_mul ha_cd (fun j hj ↦ ⟨A j, hA j hj⟩) g hg_int hg_deriv
      have hφ_cd : ContDiff ℝ 1 φ := by
        have hψ1 : ContDiff ℝ 1 ψ := hψ_cd.of_le (by exact_mod_cast (by omega : 1 ≤ n + 2))
        exact Complex.contDiff_exp.comp ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
          (hψ1.comp (contDiff_const.mul contDiff_id)))).div_const (ε : ℂ))
      have hdφ : ∀ z : ℝ, deriv φ z =
          φ z * ((-Complex.I / (ε : ℂ)) * Complex.ofReal (deriv ψ (δ * z) * δ)) := by
        intro z
        have hψ_diff : DifferentiableAt ℝ ψ (δ * z) :=
          (hψ_cd.differentiable (by exact_mod_cast (by omega : n + 2 ≠ 0))) (δ * z)
        have h1 : HasDerivAt (fun t : ℝ ↦ ψ (δ * t)) (deriv ψ (δ * z) * δ) z :=
          hψ_diff.hasDerivAt.comp z (by simpa using (hasDerivAt_id z).const_mul δ)
        have h3 : HasDerivAt (fun t : ℝ ↦ -Complex.I * (ψ (δ * t) : ℂ) / (ε : ℂ))
            ((-Complex.I / (ε : ℂ)) * Complex.ofReal (deriv ψ (δ * z) * δ)) z := by
          have heq : (fun t : ℝ ↦ -Complex.I * (ψ (δ * t) : ℂ) / (ε : ℂ)) =
              fun t : ℝ ↦ (-Complex.I / (ε : ℂ)) * (ψ (δ * t) : ℂ) := by ext t; ring
          rw [heq]; exact h1.ofReal_comp.const_mul (-Complex.I / (ε : ℂ))
        exact h3.cexp.deriv
      obtain ⟨B₀, hB₀⟩ := hψ_bd 0 (Nat.zero_le _)
      have hφ0 : ∃ M₀ : ℝ, ∀ z : ℝ, ‖φ z‖ ≤ M₀ := ⟨1, fun z ↦ (hφ_norm z).le⟩
      have hφ1 : ∃ M₁ : ℝ, ∀ z : ℝ, ‖deriv φ z‖ ≤ M₁ := by
        refine ⟨ε⁻¹ * (max B₀ 0 * δ), fun z ↦ ?_⟩
        rw [hdφ z, norm_mul, hφ_norm z, one_mul, norm_mul, Complex.norm_div, norm_neg,
          Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε,
          Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hδ, one_div]
        have hd_bd : |deriv ψ (δ * z)| ≤ max B₀ 0 := by
          simpa only [iteratedDeriv_zero] using (hB₀ (δ * z)).trans (le_max_left _ _)
        gcongr
      have hibp := integral_deriv_mul_eq_neg_complex (hh_deriv 0) (hh_int 0) (hh_int 1)
        hφ_cd hφ0 hφ1
      have hc0 : Fin.castSucc (0 : Fin (n + 1)) = 0 := rfl
      have hs0 : Fin.succ (0 : Fin (n + 1)) = 1 := rfl
      rw [hc0, hs0] at hibp
      have hfactor : (fun z : ℝ ↦ g 0 z * φ z) =
          fun z : ℝ ↦ (Complex.I * ((ε : ℂ) / (δ : ℂ))) * (deriv φ z * h 0 z) := by
        ext z
        rw [hh0 z, hdφ z]
        have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
        have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
        have hdψc : Complex.ofReal (deriv ψ (δ * z)) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (hc₀.trans_le (hψ_pos (δ * z))).ne'
        dsimp [a, inv_dψ]
        push_cast
        rw [← sub_eq_zero]
        field_simp [hεc, hδc, hdψc]
        simp only [Complex.I_sq]
        ring
      have hint_eq : ∫ z : ℝ, g 0 z * φ z =
          -(Complex.I * ((ε : ℂ) / (δ : ℂ))) * ∫ z : ℝ, h 1 z * φ z := by
        rw [hfactor, integral_const_mul, hibp]
        have hcomm : (∫ z : ℝ, φ z * h 1 z) = ∫ z : ℝ, h 1 z * φ z :=
          integral_congr_ae (Eventually.of_forall fun z ↦ mul_comm _ _)
        rw [hcomm]; ring
      have hfactor_norm : ‖-(Complex.I * ((ε : ℂ) / (δ : ℂ)))‖ = ε / δ := by
        rw [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_div, Complex.norm_real,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hε, abs_of_pos hδ]
      let h' : Fin (n + 1) → ℝ → ℂ := fun k ↦ h k.succ
      have h_ih := hCn h' (fun k ↦ hh_int k.succ) (fun k ↦ hh_deriv k.succ) ε δ hε hδ hδM
      have h_tail_sum : ∑ k : Fin (n + 1), ∫ z : ℝ, ‖h' k z‖ ≤
          K * ∑ m : Fin (n + 2), ∫ z : ℝ, ‖g m z‖ := by
        calc ∑ k : Fin (n + 1), ∫ z : ℝ, ‖h' k z‖
            ≤ ∑ k : Fin (n + 1), ∑ j ∈ Finset.range (k.1 + 2),
                ((k.1 + 1).choose j : ℝ) * A j * ∫ z : ℝ, ‖g ⟨k.1 + 1 - j, by omega⟩ z‖ :=
              Finset.sum_le_sum fun k _ ↦ hh_bd k.succ A hA
          _ ≤ ∑ k : Fin (n + 1), ∑ j ∈ Finset.range (k.1 + 2),
                ((k.1 + 1).choose j : ℝ) * A j * (∑ m : Fin (n + 2), ∫ z : ℝ, ‖g m z‖) := by
              refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              have hle : ∫ z : ℝ, ‖g ⟨k.1 + 1 - j, by omega⟩ z‖ ≤
                  ∑ m : Fin (n + 2), ∫ z : ℝ, ‖g m z‖ :=
                Finset.single_le_sum (f := fun m : Fin (n + 2) ↦ ∫ z : ℝ, ‖g m z‖)
                  (fun m _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (Finset.mem_univ _)
              exact mul_le_mul_of_nonneg_left hle
                (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg hMδ.le j) (hB'_nonneg j)))
          _ = K * ∑ m : Fin (n + 2), ∫ z : ℝ, ‖g m z‖ := by
              dsimp only [K, A]; simp_rw [← Finset.sum_mul]
      have hεδ_nonneg : 0 ≤ ε / δ := (div_pos hε hδ).le
      calc ‖∫ z : ℝ, g 0 z * φ z‖
          = (ε / δ) * ‖∫ z : ℝ, h' 0 z * φ z‖ := by
            rw [hint_eq, norm_mul, hfactor_norm]; rfl
        _ ≤ (ε / δ) * (Cn * (∑ k : Fin (n + 1), ∫ z : ℝ, ‖h' k z‖) * (ε / δ) ^ n) :=
            mul_le_mul_of_nonneg_left h_ih hεδ_nonneg
        _ ≤ (ε / δ) * (Cn * (K * ∑ m : Fin (n + 2), ∫ z : ℝ, ‖g m z‖) * (ε / δ) ^ n) := by
            gcongr
        _ = (Cn * K) * (∑ m : Fin (n + 2), ∫ z : ℝ, ‖g m z‖) * (ε / δ) ^ (n + 1) := by
            rw [pow_succ]; ring
        _ ≤ C * (∑ m : Fin (n + 2), ∫ z : ℝ, ‖g m z‖) * (ε / δ) ^ (n + 1) := by gcongr

private def wkpProj : (p k : ℕ) → k ≤ p →
    TauCeti.Wkp volume (⊤ : Opens ℝ) 1 p → TauCeti.Wkp volume (⊤ : Opens ℝ) 1 k
  | 0, k, hk, w => (by omega : 0 = k) ▸ w
  | p + 1, k, hk, w =>
      if h : k = p + 1 then h ▸ w
      else wkpProj p k (by omega) (TauCeti.Wkp.lowerOrder p w)

private lemma wkpProj_self (p : ℕ) (hp : p ≤ p) (w : TauCeti.Wkp volume (⊤ : Opens ℝ) 1 p) :
    wkpProj p p hp w = w := by
  cases p with
  | zero => rfl
  | succ p => simp [wkpProj]

private lemma wkpProj_lowerOrder {p k : ℕ} (hk : k + 1 ≤ p)
    (w : TauCeti.Wkp volume (⊤ : Opens ℝ) 1 p) :
    TauCeti.Wkp.lowerOrder k (wkpProj p (k + 1) hk w) = wkpProj p k (by omega) w := by
  induction p with
  | zero => omega
  | succ p ih =>
    by_cases h : k + 1 = p + 1
    · have hk' : k = p := by omega
      subst hk'; simp [wkpProj, wkpProj_self]
    · have hk_ne : k ≠ p + 1 := by omega
      have hkp : k ≠ p := by omega
      have h1 : wkpProj (p + 1) (k + 1) hk w =
          wkpProj p (k + 1) (by omega) (TauCeti.Wkp.lowerOrder p w) := by
        simp [wkpProj, hkp]
      have h2 : wkpProj (p + 1) k (by omega) w =
          wkpProj p k (by omega) (TauCeti.Wkp.lowerOrder p w) := by
        simp [wkpProj, hk_ne]
      rw [h1, h2]
      exact ih (by omega) _

private lemma value_wkpProj {p k : ℕ} (hk : k ≤ p)
    (w : TauCeti.Wkp volume (⊤ : Opens ℝ) 1 p) :
    TauCeti.Wkp.value k (wkpProj p k hk w) = TauCeti.Wkp.value p w := by
  induction p with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ p ih =>
    by_cases h : k = p + 1
    · subst h; rw [wkpProj_self]
    · simp only [wkpProj, h, ↓reduceDIte]
      rw [ih (by omega) _, TauCeti.Wkp.value_succ]

private lemma norm_wkpProj_le {p k : ℕ} (hk : k ≤ p)
    (w : TauCeti.Wkp volume (⊤ : Opens ℝ) 1 p) :
    ‖wkpProj p k hk w‖ ≤ ‖w‖ := by
  induction p with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; exact le_rfl
  | succ p ih =>
    by_cases h : k = p + 1
    · subst h; rw [wkpProj_self]
    · simp only [wkpProj, h, ↓reduceDIte]
      exact (ih (by omega) _).trans (TauCeti.Wkp.norm_lowerOrder_le p w)

private def evalOnes : (k : ℕ) → TauCeti.IteratedGradient ℝ k →L[ℝ] ℝ
  | 0 => ContinuousLinearMap.id ℝ ℝ
  | k + 1 => (evalOnes k).comp
      (ContinuousLinearMap.apply ℝ (TauCeti.IteratedGradient ℝ k) (1 : ℝ))

private lemma opNorm_evalOnes_le (k : ℕ) : ‖evalOnes k‖ ≤ 1 := by
  induction k with
  | zero => exact ContinuousLinearMap.norm_id_le
  | succ k ih =>
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hap : ‖ContinuousLinearMap.apply ℝ (TauCeti.IteratedGradient ℝ k) (1 : ℝ)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ by simpa using A.le_opNorm 1
    calc ‖evalOnes k‖ * ‖ContinuousLinearMap.apply ℝ (TauCeti.IteratedGradient ℝ k) (1 : ℝ)‖
        ≤ ‖evalOnes k‖ * 1 := mul_le_mul_of_nonneg_left hap (norm_nonneg (evalOnes k))
      _ ≤ 1 * 1 := by linarith
      _ = 1 := one_mul 1

private def wkpRealDeriv (p : ℕ) (w : TauCeti.Wkp volume (⊤ : Opens ℝ) 1 p)
    (k : Fin (p + 1)) : ℝ → ℝ :=
  match k with
  | ⟨0, _⟩ => TauCeti.Wkp.value p w
  | ⟨j + 1, hj⟩ => fun z ↦
      evalOnes j (TauCeti.Wkp.iteratedGradient j
        (wkpProj p (j + 1) (Nat.lt_succ_iff.mp hj) w) z)

private lemma integrable_wkpRealDeriv (p : ℕ) (w : TauCeti.Wkp volume (⊤ : Opens ℝ) 1 p)
    (k : Fin (p + 1)) : Integrable (wkpRealDeriv p w k) := by
  rcases k with ⟨k, hk⟩
  cases k with
  | zero =>
    simpa [wkpRealDeriv, volume_restrict_opens_top] using
      (memLp_one_iff_integrable.mp (Lp.memLp (TauCeti.Wkp.value p w)))
  | succ j =>
    let u := wkpProj p (j + 1) (Nat.lt_succ_iff.mp hk) w
    have hu : Integrable (TauCeti.Wkp.iteratedGradient j u : ℝ → TauCeti.IteratedGradient ℝ j) := by
      simpa [volume_restrict_opens_top] using
        (memLp_one_iff_integrable.mp (Lp.memLp (TauCeti.Wkp.iteratedGradient j u)))
    exact (evalOnes j).integrable_comp hu

private lemma integral_norm_wkpRealDeriv_le (p : ℕ)
    (w : TauCeti.Wkp volume (⊤ : Opens ℝ) 1 p) (k : Fin (p + 1)) :
    ∫ z : ℝ, ‖wkpRealDeriv p w k z‖ ≤ ‖w‖ := by
  rcases k with ⟨k, hk⟩
  cases k with
  | zero =>
    have h1 : ∫ z : ℝ, ‖(TauCeti.Wkp.value p w : ℝ → ℝ) z‖ = ‖TauCeti.Wkp.value p w‖ := by
      simpa [volume_restrict_opens_top] using
        (MeasureTheory.L1.norm_eq_integral_norm (TauCeti.Wkp.value p w)).symm
    exact h1.le.trans (TauCeti.Wkp.norm_value_le p w)
  | succ j =>
    let u := wkpProj p (j + 1) (Nat.lt_succ_iff.mp hk) w
    have hu : Integrable (TauCeti.Wkp.iteratedGradient j u : ℝ → TauCeti.IteratedGradient ℝ j) := by
      simpa [volume_restrict_opens_top] using
        (memLp_one_iff_integrable.mp (Lp.memLp (TauCeti.Wkp.iteratedGradient j u)))
    have hmono : ∫ z : ℝ, ‖wkpRealDeriv p w ⟨j + 1, hk⟩ z‖ ≤
        ∫ z : ℝ, ‖TauCeti.Wkp.iteratedGradient j u z‖ := by
      refine integral_mono (integrable_wkpRealDeriv p w ⟨j + 1, hk⟩).norm hu.norm fun z ↦ ?_
      exact ((evalOnes j).le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (opNorm_evalOnes_le j))
    have hnorm : ∫ z : ℝ, ‖TauCeti.Wkp.iteratedGradient j u z‖ =
        ‖TauCeti.Wkp.iteratedGradient j u‖ := by
      simpa [volume_restrict_opens_top] using
        (MeasureTheory.L1.norm_eq_integral_norm (TauCeti.Wkp.iteratedGradient j u)).symm
    exact hmono.trans (hnorm ▸ (TauCeti.Wkp.norm_iteratedGradient_le j u).trans
      (norm_wkpProj_le (Nat.lt_succ_iff.mp hk) w))

private lemma hasWeakLineDerivOn_wkpRealDeriv (p : ℕ)
    (w : TauCeti.Wkp volume (⊤ : Opens ℝ) 1 p) (k : Fin p) :
    TauCeti.HasWeakLineDerivOn volume ⊤
      (wkpRealDeriv p w k.castSucc) (wkpRealDeriv p w k.succ) 1 := by
  rcases k with ⟨k, hk⟩
  cases k with
  | zero =>
    let u1 := wkpProj p 1 (by omega) w
    have hd := (TauCeti.Wkp.hasWeakFDerivOn_value u1).hasWeakLineDerivOn (1 : ℝ)
    have hval : ∀ z : ℝ, (TauCeti.Wkp.value 1 u1 : ℝ → ℝ) z =
        wkpRealDeriv p w (⟨0, hk⟩ : Fin p).castSucc z := by
      intro z
      change (TauCeti.Wkp.value 1 u1 : ℝ → ℝ) z = (TauCeti.Wkp.value p w : ℝ → ℝ) z
      rw [value_wkpProj]
    have hder : ∀ z : ℝ, innerSL ℝ (TauCeti.Wkp.iteratedGradient 0 u1 z) (1 : ℝ) =
        wkpRealDeriv p w (⟨0, hk⟩ : Fin p).succ z := by
      intro z
      simp [wkpRealDeriv, u1, evalOnes, innerSL_apply_apply]
    exact (hd.congr_ae (Eventually.of_forall hval)).congr_ae_deriv (Eventually.of_forall hder)
  | succ j =>
    let u1 := wkpProj p (j + 1) (by omega) w
    let u2 := wkpProj p (j + 2) (by omega) w
    have hlow : TauCeti.Wkp.lowerOrder (j + 1) u2 = u1 := wkpProj_lowerOrder (by omega) w
    have hd := ((TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient j u2).hasWeakLineDerivOn 1).clm_comp
      (evalOnes j)
    rw [hlow] at hd
    exact hd

private def wkpComplexDeriv (p : ℕ) (w : WkpComplex p) (k : Fin (p + 1)) (z : ℝ) : ℂ :=
  (wkpRealDeriv p w.1 k z : ℂ) + Complex.I * (wkpRealDeriv p w.2 k z : ℂ)

private lemma integrable_wkpComplexDeriv (p : ℕ) (w : WkpComplex p) (k : Fin (p + 1)) :
    Integrable (wkpComplexDeriv p w k) :=
  (Complex.ofRealCLM.integrable_comp (integrable_wkpRealDeriv p w.1 k)).add
    ((Complex.ofRealCLM.integrable_comp (integrable_wkpRealDeriv p w.2 k)).const_mul Complex.I)

private lemma hasWeakLineDerivOn_wkpComplexDeriv (p : ℕ) (w : WkpComplex p) (k : Fin p) :
    TauCeti.HasWeakLineDerivOn volume ⊤
      (wkpComplexDeriv p w k.castSucc) (wkpComplexDeriv p w k.succ) 1 := by
  have h1 := (hasWeakLineDerivOn_wkpRealDeriv p w.1 k).clm_comp Complex.ofRealCLM
  let mulI : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
  have h2 := (hasWeakLineDerivOn_wkpRealDeriv p w.2 k).clm_comp mulI
  exact ((h1.add h2).congr_ae (Eventually.of_forall fun _ ↦ rfl)).congr_ae_deriv
    (Eventually.of_forall fun _ ↦ rfl)

private lemma sum_integral_norm_wkpComplexDeriv_le (p : ℕ) (w : WkpComplex p) :
    ∑ k : Fin (p + 1), ∫ z : ℝ, ‖wkpComplexDeriv p w k z‖ ≤
      ((p + 1 : ℕ) : ℝ) * (‖w.1‖ + ‖w.2‖) := by
  calc ∑ k : Fin (p + 1), ∫ z : ℝ, ‖wkpComplexDeriv p w k z‖
      ≤ ∑ k : Fin (p + 1), ((∫ z : ℝ, ‖wkpRealDeriv p w.1 k z‖) +
          (∫ z : ℝ, ‖wkpRealDeriv p w.2 k z‖)) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hle : ∫ z : ℝ, ‖wkpComplexDeriv p w k z‖ ≤
            ∫ z : ℝ, (‖wkpRealDeriv p w.1 k z‖ + ‖wkpRealDeriv p w.2 k z‖) :=
          integral_mono (integrable_wkpComplexDeriv p w k).norm
            ((integrable_wkpRealDeriv p w.1 k).norm.add (integrable_wkpRealDeriv p w.2 k).norm)
            fun z ↦ (norm_add_le _ _).trans (by simp [Complex.norm_real])
        exact hle.trans_eq (integral_add (integrable_wkpRealDeriv p w.1 k).norm
          (integrable_wkpRealDeriv p w.2 k).norm)
    _ ≤ ∑ _k : Fin (p + 1), (‖w.1‖ + ‖w.2‖) :=
        Finset.sum_le_sum fun k _ ↦
          add_le_add (integral_norm_wkpRealDeriv_le p w.1 k)
            (integral_norm_wkpRealDeriv_le p w.2 k)
    _ = ((p + 1 : ℕ) : ℝ) * (‖w.1‖ + ‖w.2‖) := by simp; ring

/-- General non-stationary phase estimate for `g : WkpComplex p` with negative phase `-I` and
`0 < ε`, `0 < δ ≤ M_δ`; the constant `C > 0` depends only on `ψ`, `c₀`, `p`, and `M_δ`. -/
theorem lem3_wkp_general (p : ℕ) (ψ : ℝ → ℝ) (c₀ M_δ : ℝ)
    (hc₀ : 0 < c₀) (hMδ : 0 < M_δ)
    (hψ_cd : ContDiff ℝ (p + 1 : ℕ) ψ)
    (hψ_bd : ∀ k ≤ p, ∃ B : ℝ, ∀ z : ℝ, |iteratedDeriv k (deriv ψ) z| ≤ B)
    (hψ_pos : ∀ z : ℝ, c₀ ≤ deriv ψ z) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : WkpComplex p) (ε δ : ℝ), 0 < ε → 0 < δ → δ ≤ M_δ →
      ‖∫ z : ℝ, wkpComplexValue p g z *
          Complex.exp (-Complex.I * (ψ (δ * z) : ℂ) / (ε : ℂ))‖ ≤
        C * (‖g.1‖ + ‖g.2‖) * (ε / δ) ^ p := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := lem3_chain p ψ c₀ M_δ hc₀ hMδ hψ_cd hψ_bd hψ_pos
  refine ⟨C₀ * ((p + 1 : ℕ) : ℝ), mul_pos hC₀_pos (Nat.cast_pos.mpr (Nat.succ_pos p)), ?_⟩
  intro g ε δ hε hδ hδM
  have h_eq0 : wkpComplexDeriv p g 0 = wkpComplexValue p g := by
    rw [show (0 : Fin (p + 1)) = ⟨0, Nat.succ_pos p⟩ from rfl]
    rfl
  have h1 := hC₀ (wkpComplexDeriv p g) (integrable_wkpComplexDeriv p g)
    (hasWeakLineDerivOn_wkpComplexDeriv p g) ε δ hε hδ hδM
  rw [h_eq0] at h1
  have h2 := sum_integral_norm_wkpComplexDeriv_le p g
  have hεδ_nonneg : 0 ≤ (ε / δ) ^ p := pow_nonneg (div_pos hε hδ).le p
  calc ‖∫ z : ℝ, wkpComplexValue p g z *
          Complex.exp (-Complex.I * (ψ (δ * z) : ℂ) / (ε : ℂ))‖
      ≤ C₀ * (∑ k : Fin (p + 1), ∫ z : ℝ, ‖wkpComplexDeriv p g k z‖) * (ε / δ) ^ p := h1
    _ ≤ C₀ * (((p + 1 : ℕ) : ℝ) * (‖g.1‖ + ‖g.2‖)) * (ε / δ) ^ p := by gcongr
    _ = (C₀ * ((p + 1 : ℕ) : ℝ)) * (‖g.1‖ + ‖g.2‖) * (ε / δ) ^ p := by ring

/-- Positive-phase (`+I`) counterpart of `lem3_wkp_general`, obtained by complex conjugation
with the same constant `C > 0`. -/
theorem lem3_wkp_general_pos (p : ℕ) (ψ : ℝ → ℝ) (c₀ M_δ : ℝ)
    (hc₀ : 0 < c₀) (hMδ : 0 < M_δ)
    (hψ_cd : ContDiff ℝ (p + 1 : ℕ) ψ)
    (hψ_bd : ∀ k ≤ p, ∃ B : ℝ, ∀ z : ℝ, |iteratedDeriv k (deriv ψ) z| ≤ B)
    (hψ_pos : ∀ z : ℝ, c₀ ≤ deriv ψ z) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : WkpComplex p) (ε δ : ℝ), 0 < ε → 0 < δ → δ ≤ M_δ →
      ‖∫ z : ℝ, wkpComplexValue p g z *
          Complex.exp (Complex.I * (ψ (δ * z) : ℂ) / (ε : ℂ))‖ ≤
        C * (‖g.1‖ + ‖g.2‖) * (ε / δ) ^ p := by
  obtain ⟨C, hC_pos, hC⟩ := lem3_wkp_general p ψ c₀ M_δ hc₀ hMδ hψ_cd hψ_bd hψ_pos
  refine ⟨C, hC_pos, fun g ε δ hε hδ hδM ↦ ?_⟩
  let gbar : WkpComplex p := (g.1, -g.2)
  have hnorm_gbar : ‖gbar.1‖ + ‖gbar.2‖ = ‖g.1‖ + ‖g.2‖ := by simp [gbar]
  have hae : (fun z : ℝ ↦ starRingEnd ℂ (wkpComplexValue p g z *
        Complex.exp (Complex.I * (ψ (δ * z) : ℂ) / (ε : ℂ)))) =ᵐ[volume]
      fun z : ℝ ↦ wkpComplexValue p gbar z *
        Complex.exp (-Complex.I * (ψ (δ * z) : ℂ) / (ε : ℂ)) := by
    have hneg : (TauCeti.Wkp.value p (-g.2) : ℝ → ℝ) =ᵐ[volume]
        -TauCeti.Wkp.value p g.2 := by
      have hval : TauCeti.Wkp.value p (-g.2) = -TauCeti.Wkp.value p g.2 := by
        simpa only [← TauCeti.Wkp.valueL_apply] using map_neg (TauCeti.Wkp.valueL p) g.2
      rw [hval]
      simpa [volume_restrict_opens_top] using Lp.coeFn_neg (TauCeti.Wkp.value p g.2)
    filter_upwards [hneg] with z hz
    rw [map_mul, ← Complex.exp_conj, map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal,
      Complex.conj_ofReal]
    have hconj_val : starRingEnd ℂ (wkpComplexValue p g z) = wkpComplexValue p gbar z := by
      dsimp [wkpComplexValue, gbar]
      rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofReal,
        show (TauCeti.Wkp.value p (-g.2) : ℝ → ℝ) z = -(TauCeti.Wkp.value p g.2 z) from hz]
      push_cast; ring
    rw [hconj_val]
  calc ‖∫ z : ℝ, wkpComplexValue p g z *
          Complex.exp (Complex.I * (ψ (δ * z) : ℂ) / (ε : ℂ))‖
      = ‖starRingEnd ℂ (∫ z : ℝ, wkpComplexValue p g z *
          Complex.exp (Complex.I * (ψ (δ * z) : ℂ) / (ε : ℂ)))‖ :=
        (Complex.norm_conj _).symm
    _ = ‖∫ z : ℝ, starRingEnd ℂ (wkpComplexValue p g z *
          Complex.exp (Complex.I * (ψ (δ * z) : ℂ) / (ε : ℂ)))‖ := by
        rw [← integral_conj]
    _ = ‖∫ z : ℝ, wkpComplexValue p gbar z *
          Complex.exp (-Complex.I * (ψ (δ * z) : ℂ) / (ε : ℂ))‖ := by
        rw [integral_congr_ae hae]
    _ ≤ C * (‖gbar.1‖ + ‖gbar.2‖) * (ε / δ) ^ p := hC gbar ε δ hε hδ hδM
    _ = C * (‖g.1‖ + ‖g.2‖) * (ε / δ) ^ p := by rw [hnorm_gbar]

/-- Signed (`-I` when `sgn = true`, `+I` when `sgn = false`) general non-stationary phase
estimate for `WkpComplex p`. -/
theorem lem3_wkp_general_sgn (p : ℕ) (ψ : ℝ → ℝ) (c₀ M_δ : ℝ)
    (hc₀ : 0 < c₀) (hMδ : 0 < M_δ)
    (hψ_cd : ContDiff ℝ (p + 1 : ℕ) ψ)
    (hψ_bd : ∀ k ≤ p, ∃ B : ℝ, ∀ z : ℝ, |iteratedDeriv k (deriv ψ) z| ≤ B)
    (hψ_pos : ∀ z : ℝ, c₀ ≤ deriv ψ z) :
    ∃ C : ℝ, 0 < C ∧ ∀ (sgn : Bool) (g : WkpComplex p) (ε δ : ℝ),
      0 < ε → 0 < δ → δ ≤ M_δ →
      ‖∫ z : ℝ, wkpComplexValue p g z *
          Complex.exp ((if sgn then -Complex.I else Complex.I) *
            (ψ (δ * z) : ℂ) / (ε : ℂ))‖ ≤
        C * (‖g.1‖ + ‖g.2‖) * (ε / δ) ^ p := by
  obtain ⟨C1, hC1_pos, hC1⟩ := lem3_wkp_general p ψ c₀ M_δ hc₀ hMδ hψ_cd hψ_bd hψ_pos
  obtain ⟨C2, _, hC2⟩ := lem3_wkp_general_pos p ψ c₀ M_δ hc₀ hMδ hψ_cd hψ_bd hψ_pos
  refine ⟨max C1 C2, lt_of_lt_of_le hC1_pos (le_max_left _ _), fun sgn g ε δ hε hδ hδM ↦ ?_⟩
  have hg_nonneg : 0 ≤ (‖g.1‖ + ‖g.2‖) * (ε / δ) ^ p :=
    mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (pow_nonneg (div_pos hε hδ).le p)
  cases sgn with
  | true =>
    refine (hC1 g ε δ hε hδ hδM).trans ?_
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (le_max_left C1 C2) hg_nonneg
  | false =>
    refine (hC2 g ε δ hε hδ hδM).trans ?_
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (le_max_right C1 C2) hg_nonneg

/-- **Non-stationary phase oscillatory integral bound**: for `ψ ∈ C^{p+1}(ℝ)` with
`ψ' ∈ C_b^p(ℝ)` and `ψ'(z) ≥ c₀ > 0`, there is `C > 0` depending only on `ψ`, `c₀`, and `p` such
that for all `g ∈ W^{p,1}(ℝ; ℂ)` and `0 < ε < δ < 1`,
`‖∫ g(z) exp(-i ψ(δ z)/ε) dz‖ ≤ C (‖g.1‖ + ‖g.2‖) (ε/δ)^p`. -/
theorem lem3 (p : ℕ) (ψ : ℝ → ℝ) (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hψ_cd : ContDiff ℝ (p + 1 : ℕ) ψ)
    (hψ_bd : ∀ k ≤ p, ∃ B : ℝ, ∀ z : ℝ, |iteratedDeriv k (deriv ψ) z| ≤ B)
    (hψ_pos : ∀ z : ℝ, c₀ ≤ deriv ψ z) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : WkpComplex p) (ε δ : ℝ), 0 < ε → ε < δ → δ < 1 →
      ‖∫ z : ℝ, wkpComplexValue p g z *
          Complex.exp (-Complex.I * (ψ (δ * z) : ℂ) / (ε : ℂ))‖ ≤
        C * (‖g.1‖ + ‖g.2‖) * (ε / δ) ^ p := by
  obtain ⟨C, hC_pos, hC⟩ := lem3_wkp_general p ψ c₀ 1 hc₀ one_pos hψ_cd hψ_bd hψ_pos
  exact ⟨C, hC_pos, fun g ε δ hε hεδ hδ1 ↦ hC g ε δ hε (hε.trans hεδ) hδ1.le⟩

/-- Non-stationary phase estimate applied directly to a classical `C^p` integrand `g : ℝ → ℂ`
with integrable derivatives through order `p` and negative phase `-I`. -/
theorem lem3_of_contDiff (p : ℕ) (ψ : ℝ → ℝ) (c₀ M_δ : ℝ)
    (hc₀ : 0 < c₀) (hMδ : 0 < M_δ)
    (hψ_cd : ContDiff ℝ (p + 1 : ℕ) ψ)
    (hψ_bd : ∀ k ≤ p, ∃ B : ℝ, ∀ z : ℝ, |iteratedDeriv k (deriv ψ) z| ≤ B)
    (hψ_pos : ∀ z : ℝ, c₀ ≤ deriv ψ z) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : ℝ → ℂ), ContDiff ℝ p g →
      (∀ k ≤ p, Integrable (iteratedDeriv k g)) →
      ∀ (ε δ : ℝ), 0 < ε → 0 < δ → δ ≤ M_δ →
        ‖∫ z : ℝ, g z * Complex.exp (-Complex.I * (ψ (δ * z) : ℂ) / (ε : ℂ))‖ ≤
          C * (∑ k ∈ Finset.range (p + 1), ∫ z : ℝ, ‖iteratedDeriv k g z‖) * (ε / δ) ^ p := by
  obtain ⟨C, hC_pos, hC⟩ := lem3_chain p ψ c₀ M_δ hc₀ hMδ hψ_cd hψ_bd hψ_pos
  refine ⟨C, hC_pos, fun g hg hg_int ε δ hε hδ hδM ↦ ?_⟩
  let chain : Fin (p + 1) → ℝ → ℂ := fun k ↦ iteratedDeriv k.1 g
  have hc_int : ∀ k, Integrable (chain k) := fun k ↦ hg_int k.1 (Nat.lt_succ_iff.mp k.2)
  have hc_deriv : ∀ k : Fin p,
      TauCeti.HasWeakLineDerivOn volume ⊤ (chain k.castSucc) (chain k.succ) 1 := by
    intro k
    refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      ((hc_int k.castSucc).locallyIntegrable.locallyIntegrableOn _)
      ((hc_int k.succ).locallyIntegrable.locallyIntegrableOn _) fun x _ ↦ ?_
    have hdiff : DifferentiableAt ℝ (iteratedDeriv k.1 g) x :=
      (hg.differentiable_iteratedDeriv k.1 (by exact_mod_cast k.isLt)) x
    have hd : HasDerivAt (iteratedDeriv k.1 g) (iteratedDeriv (k.1 + 1) g x) x := by
      rw [iteratedDeriv_succ]; exact hdiff.hasDerivAt
    simpa [chain] using hd.hasFDerivAt.hasLineDerivAt 1
  have h_est := hC chain hc_int hc_deriv ε δ hε hδ hδM
  have hsum : ∑ k : Fin (p + 1), ∫ z : ℝ, ‖chain k z‖ =
      ∑ k ∈ Finset.range (p + 1), ∫ z : ℝ, ‖iteratedDeriv k g z‖ :=
    Fin.sum_univ_eq_sum_range (fun k ↦ ∫ z : ℝ, ‖iteratedDeriv k g z‖) (p + 1)
  simpa [chain, hsum] using h_est

/-- Positive-phase (`+I`) counterpart of `lem3_of_contDiff` via complex conjugation. -/
theorem lem3_of_contDiff_pos (p : ℕ) (ψ : ℝ → ℝ) (c₀ M_δ : ℝ)
    (hc₀ : 0 < c₀) (hMδ : 0 < M_δ)
    (hψ_cd : ContDiff ℝ (p + 1 : ℕ) ψ)
    (hψ_bd : ∀ k ≤ p, ∃ B : ℝ, ∀ z : ℝ, |iteratedDeriv k (deriv ψ) z| ≤ B)
    (hψ_pos : ∀ z : ℝ, c₀ ≤ deriv ψ z) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : ℝ → ℂ), ContDiff ℝ p g →
      (∀ k ≤ p, Integrable (iteratedDeriv k g)) →
      ∀ (ε δ : ℝ), 0 < ε → 0 < δ → δ ≤ M_δ →
        ‖∫ z : ℝ, g z * Complex.exp (Complex.I * (ψ (δ * z) : ℂ) / (ε : ℂ))‖ ≤
          C * (∑ k ∈ Finset.range (p + 1), ∫ z : ℝ, ‖iteratedDeriv k g z‖) * (ε / δ) ^ p := by
  obtain ⟨C, hC_pos, hC⟩ := lem3_of_contDiff p ψ c₀ M_δ hc₀ hMδ hψ_cd hψ_bd hψ_pos
  refine ⟨C, hC_pos, fun g hg hg_int ε δ hε hδ hδM ↦ ?_⟩
  let gbar : ℝ → ℂ := Complex.conjCLE ∘ g
  have hgbar_cd : ContDiff ℝ p gbar := Complex.conjCLE.contDiff.comp hg
  have hd_eq : ∀ k ≤ p, ∀ z : ℝ,
      iteratedDeriv k gbar z = Complex.conjCLE (iteratedDeriv k g z) := by
    intro k hk z
    induction k generalizing z with
    | zero => simp [gbar]
    | succ k ih =>
      have h_eq : iteratedDeriv k gbar = Complex.conjCLE ∘ iteratedDeriv k g := by
        ext y; exact ih (by omega) y
      rw [iteratedDeriv_succ, h_eq]
      have hd : DifferentiableAt ℝ (iteratedDeriv k g) z :=
        (hg.differentiable_iteratedDeriv k (by exact_mod_cast (by omega : k < p))) z
      rw [iteratedDeriv_succ]
      exact (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt z hd.hasDerivAt).deriv
  have hgbar_int : ∀ k ≤ p, Integrable (iteratedDeriv k gbar) := by
    intro k hk
    have heq : iteratedDeriv k gbar = (Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ iteratedDeriv k g := by
      ext z; exact hd_eq k hk z
    rw [heq]
    exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp (hg_int k hk)
  have hsum : ∑ k ∈ Finset.range (p + 1), ∫ z : ℝ, ‖iteratedDeriv k gbar z‖ =
      ∑ k ∈ Finset.range (p + 1), ∫ z : ℝ, ‖iteratedDeriv k g z‖ := by
    refine Finset.sum_congr rfl fun k hk ↦ integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [hd_eq k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) z]
    exact Complex.norm_conj _
  have hae : (fun z : ℝ ↦ starRingEnd ℂ
        (g z * Complex.exp (Complex.I * (ψ (δ * z) : ℂ) / (ε : ℂ)))) =
      fun z : ℝ ↦ gbar z * Complex.exp (-Complex.I * (ψ (δ * z) : ℂ) / (ε : ℂ)) := by
    ext z
    rw [map_mul, ← Complex.exp_conj, map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal,
      Complex.conj_ofReal]
    rfl
  calc ‖∫ z : ℝ, g z * Complex.exp (Complex.I * (ψ (δ * z) : ℂ) / (ε : ℂ))‖
      = ‖starRingEnd ℂ (∫ z : ℝ, g z * Complex.exp (Complex.I * (ψ (δ * z) : ℂ) / (ε : ℂ)))‖ :=
        (Complex.norm_conj _).symm
    _ = ‖∫ z : ℝ, gbar z * Complex.exp (-Complex.I * (ψ (δ * z) : ℂ) / (ε : ℂ))‖ := by
        rw [← integral_conj, hae]
    _ ≤ C * (∑ k ∈ Finset.range (p + 1), ∫ z : ℝ, ‖iteratedDeriv k gbar z‖) * (ε / δ) ^ p :=
        hC gbar hgbar_cd hgbar_int ε δ hε hδ hδM
    _ = C * (∑ k ∈ Finset.range (p + 1), ∫ z : ℝ, ‖iteratedDeriv k g z‖) * (ε / δ) ^ p := by
        rw [hsum]

/-- Signed (`-I` when `sgn = true`, `+I` when `sgn = false`) non-stationary phase estimate for a
classical `C^p` integrand `g : ℝ → ℂ`. -/
theorem lem3_of_contDiff_sgn (p : ℕ) (ψ : ℝ → ℝ) (c₀ M_δ : ℝ)
    (hc₀ : 0 < c₀) (hMδ : 0 < M_δ)
    (hψ_cd : ContDiff ℝ (p + 1 : ℕ) ψ)
    (hψ_bd : ∀ k ≤ p, ∃ B : ℝ, ∀ z : ℝ, |iteratedDeriv k (deriv ψ) z| ≤ B)
    (hψ_pos : ∀ z : ℝ, c₀ ≤ deriv ψ z) :
    ∃ C : ℝ, 0 < C ∧ ∀ (sgn : Bool) (g : ℝ → ℂ), ContDiff ℝ p g →
      (∀ k ≤ p, Integrable (iteratedDeriv k g)) →
      ∀ (ε δ : ℝ), 0 < ε → 0 < δ → δ ≤ M_δ →
        ‖∫ z : ℝ, g z * Complex.exp ((if sgn then -Complex.I else Complex.I) *
            (ψ (δ * z) : ℂ) / (ε : ℂ))‖ ≤
          C * (∑ k ∈ Finset.range (p + 1), ∫ z : ℝ, ‖iteratedDeriv k g z‖) * (ε / δ) ^ p := by
  obtain ⟨C1, hC1_pos, hC1⟩ := lem3_of_contDiff p ψ c₀ M_δ hc₀ hMδ hψ_cd hψ_bd hψ_pos
  obtain ⟨C2, _, hC2⟩ := lem3_of_contDiff_pos p ψ c₀ M_δ hc₀ hMδ hψ_cd hψ_bd hψ_pos
  refine ⟨max C1 C2, lt_of_lt_of_le hC1_pos (le_max_left _ _),
    fun sgn g hg hg_int ε δ hε hδ hδM ↦ ?_⟩
  have hsum_nonneg : 0 ≤ (∑ k ∈ Finset.range (p + 1), ∫ z : ℝ, ‖iteratedDeriv k g z‖) *
      (ε / δ) ^ p :=
    mul_nonneg (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (pow_nonneg (div_pos hε hδ).le p)
  cases sgn with
  | true =>
    refine (hC1 g hg hg_int ε δ hε hδ hδM).trans ?_
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (le_max_left C1 C2) hsum_nonneg
  | false =>
    refine (hC2 g hg hg_int ε δ hε hδ hδM).trans ?_
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (le_max_right C1 C2) hsum_nonneg

end NonStationaryPhaseSection

/-! ### 3. Compactly-Supported `C²` Poisson Summation -/

section PoissonSummationSection

private lemma hasCompactSupport_comp_mul_right {f : ℝ → ℂ} (hf : HasCompactSupport f)
    {h : ℝ} (hh : h ≠ 0) : HasCompactSupport (fun x : ℝ ↦ f (x * h)) :=
  hf.comp_isClosedEmbedding (Homeomorph.mulRight₀ h hh).isClosedEmbedding

private lemma scaled_isBigO_rpow {f : ℝ → ℂ} (hf_supp : HasCompactSupport f) {h : ℝ} (hh : h ≠ 0) :
    (fun x : ℝ ↦ f (x * h)) =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
  have hF_supp : HasCompactSupport (fun x : ℝ ↦ f (x * h)) :=
    hasCompactSupport_comp_mul_right hf_supp hh
  have hev : (fun x : ℝ ↦ f (x * h)) =ᶠ[cocompact ℝ] 0 := by
    rw [hasCompactSupport_iff_eventuallyEq, Filter.coclosedCompact_eq_cocompact] at hF_supp
    exact hF_supp
  exact (Asymptotics.isBigO_zero _ (cocompact ℝ)).congr' hev.symm EventuallyEq.rfl

private lemma fourier_scaled_isBigO_rpow {f : ℝ → ℂ} (hf_cd : ContDiff ℝ 2 f)
    (hf_supp : HasCompactSupport f) {h : ℝ} (hh : h ≠ 0) :
    (𝓕 (fun x : ℝ ↦ f (x * h))) =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
  let F : ℝ → ℂ := fun x ↦ f (x * h)
  have hF_cd : ContDiff ℝ 2 F := hf_cd.comp (contDiff_id.mul contDiff_const)
  have hF_supp : HasCompactSupport F := hasCompactSupport_comp_mul_right hf_supp hh
  have hF_int : ∀ k ≤ 2, Integrable (iteratedDeriv k F) := by
    intro k hk
    interval_cases k
    · simpa [iteratedDeriv_zero] using hF_cd.continuous.integrable_of_hasCompactSupport hF_supp
    · rw [iteratedDeriv_one]
      exact (hF_cd.continuous_deriv (by norm_num)).integrable_of_hasCompactSupport hF_supp.deriv
    · rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact ((hF_cd.continuous_iteratedDeriv 2 le_rfl).congr fun x ↦ by
        simp [iteratedDeriv_succ]).integrable_of_hasCompactSupport hF_supp.deriv.deriv
  let C : ℝ := (∫ v : ℝ, ‖F v‖) + (4 * π ^ 2)⁻¹ * ∫ v : ℝ, ‖iteratedDeriv 2 F v‖
  refine Asymptotics.IsBigO.of_bound C ?_
  have hev : ∀ᶠ u : ℝ in cocompact ℝ, u ≠ 0 := isCompact_singleton.compl_mem_cocompact
  filter_upwards [hev] with u hu
  have h1 := Real.one_add_sq_mul_norm_fourier_le hF_cd hF_int u
  have hsq_pos : 0 < u ^ 2 := sq_pos_of_ne_zero hu
  have h2 : u ^ 2 * ‖𝓕 F u‖ ≤ C :=
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans h1
  have hrpow : ‖|u| ^ (-2 : ℝ)‖ = (u ^ 2)⁻¹ := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg u) _),
      Real.rpow_neg (abs_nonneg u), Real.rpow_two, sq_abs]
  rw [hrpow]
  exact ((le_div_iff₀ hsq_pos).mpr (by linarith)).trans_eq (div_eq_mul_inv C (u ^ 2))

private lemma mul_fourier_scaled_eq {f : ℝ → ℂ} {h : ℝ} (hh : 0 < h) (k : ℤ) :
    (h : ℂ) * 𝓕 (fun x : ℝ ↦ f (x * h)) (k : ℝ) =
      ∫ s : ℝ, f s * Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * (k : ℂ) / (h : ℂ)) := by
  simp_rw [Real.fourier_eq', smul_eq_mul, Real.inner_apply]
  have h_eq : (fun v : ℝ ↦ Complex.exp (↑(-2 * π * (v * (k : ℝ))) * Complex.I) * f (v * h)) =
      fun v : ℝ ↦
        (fun s : ℝ ↦ f s * Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * (k : ℂ) / (h : ℂ)))
          (h * v) := by
    ext v
    rw [mul_comm (v : ℝ) h, mul_comm _ (f (h * v))]
    congr 2
    have hh_ne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
    push_cast
    field_simp [hh_ne]
  rw [h_eq, Measure.integral_comp_mul_left
      (fun s : ℝ ↦ f s * Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * (k : ℂ) / (h : ℂ))) h,
    abs_of_pos (inv_pos.mpr hh), Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ hh.ne', Complex.ofReal_one, one_mul]

/-- Summability of lattice samples `j ↦ f (j * h)` for compactly supported `f` and `0 < h`. -/
theorem summable_int_mul_of_hasCompactSupport {f : ℝ → ℂ} (hf_supp : HasCompactSupport f)
    {h : ℝ} (hh : 0 < h) :
    Summable (fun j : ℤ ↦ f ((j : ℝ) * h)) :=
  summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
    ((scaled_isBigO_rpow hf_supp hh.ne').comp_tendsto Int.tendsto_coe_cofinite)

/-- Summability of scaled Fourier modes for a compactly supported `C^2` function. -/
theorem summable_fourier_scaled_of_compact_contDiff {f : ℝ → ℂ} (hf_cd : ContDiff ℝ 2 f)
    (hf_supp : HasCompactSupport f) {h : ℝ} (hh : 0 < h) :
    Summable (fun k : ℤ ↦
      ∫ s : ℝ, f s * Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * (k : ℂ) / (h : ℂ))) := by
  have hsum : Summable (fun k : ℤ ↦ 𝓕 (fun x : ℝ ↦ f (x * h)) (k : ℝ)) :=
    summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
      ((fourier_scaled_isBigO_rpow hf_cd hf_supp hh.ne').comp_tendsto Int.tendsto_coe_cofinite)
  have heq : (fun k : ℤ ↦ (h : ℂ) * 𝓕 (fun x : ℝ ↦ f (x * h)) (k : ℝ)) =
      fun k : ℤ ↦
        ∫ s : ℝ, f s * Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * (k : ℂ) / (h : ℂ)) :=
    funext (mul_fourier_scaled_eq hh)
  rw [← heq]
  exact hsum.mul_left (h : ℂ)

/-- Scaled Poisson summation formula for compactly supported `C^2` functions on `ℝ`:
`h * ∑' j : ℤ, f(j h) = ∑' k : ℤ, ∫ f(s) exp(-2π i s k / h) ds`. -/
theorem tsum_eq_tsum_fourier_of_compact_contDiff {f : ℝ → ℂ} (hf_cd : ContDiff ℝ 2 f)
    (hf_supp : HasCompactSupport f) {h : ℝ} (hh : 0 < h) :
    (h : ℂ) * ∑' j : ℤ, f ((j : ℝ) * h) =
      ∑' k : ℤ, ∫ s : ℝ, f s *
        Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * (k : ℂ) / (h : ℂ)) := by
  let F : ℝ → ℂ := fun x ↦ f (x * h)
  have hF_cont : Continuous F := hf_cd.continuous.comp (continuous_id.mul continuous_const)
  have hF_O := scaled_isBigO_rpow hf_supp hh.ne'
  have hFf_O := fourier_scaled_isBigO_rpow hf_cd hf_supp hh.ne'
  have hps : ∑' j : ℤ, F (j : ℝ) = ∑' k : ℤ, 𝓕 F (k : ℝ) := by
    simpa [F, fourier_coe_apply] using
      Real.tsum_eq_tsum_fourier_of_rpow_decay hF_cont one_lt_two hF_O hFf_O 0
  calc (h : ℂ) * ∑' j : ℤ, f ((j : ℝ) * h)
      = (h : ℂ) * ∑' k : ℤ, 𝓕 F (k : ℝ) := by rw [← hps]
    _ = ∑' k : ℤ, (h : ℂ) * 𝓕 F (k : ℝ) :=
        (tsum_mul_left (f := fun k : ℤ ↦ 𝓕 F (k : ℝ)) (a := (h : ℂ))).symm
    _ = ∑' k : ℤ, ∫ s : ℝ, f s *
          Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * (k : ℂ) / (h : ℂ)) :=
        tsum_congr fun k ↦ mul_fourier_scaled_eq hh k

/-- Quadrature error identity obtained by subtracting the `k = 0` mode from scaled Poisson
summation: `(∫ f(s) ds) - h * ∑' j, f(j h) = - ∑' k ≠ 0, ∫ f(s) exp(-2π i s k / h) ds`. -/
theorem integral_sub_mul_tsum_of_compact_contDiff {f : ℝ → ℂ} (hf_cd : ContDiff ℝ 2 f)
    (hf_supp : HasCompactSupport f) {h : ℝ} (hh : 0 < h) :
    (∫ s : ℝ, f s) - (h : ℂ) * ∑' j : ℤ, f ((j : ℝ) * h) =
      - ∑' k : {k : ℤ // k ≠ 0}, ∫ s : ℝ, f s *
        Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * (k.1 : ℂ) / (h : ℂ)) := by
  let G : ℤ → ℂ := fun k ↦
    ∫ s : ℝ, f s * Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * (k : ℂ) / (h : ℂ))
  have hG_sum : Summable G := summable_fourier_scaled_of_compact_contDiff hf_cd hf_supp hh
  have hG0 : G 0 = ∫ s : ℝ, f s := by simp [G]
  have hsplit : ∑' k : ℤ, G k = G 0 + ∑' k : {k : ℤ // k ≠ 0}, G k.1 := by
    rw [hG_sum.tsum_eq_add_tsum_ite 0]
    congr 1
    rw [show (∑' k : {k : ℤ // k ≠ 0}, G k.1) = ∑' k : ↥({0}ᶜ : Set ℤ), G k.1 from rfl,
      tsum_subtype]
    refine tsum_congr fun k ↦ ?_
    by_cases hk : k = 0 <;> simp [hk]
  have hps := tsum_eq_tsum_fourier_of_compact_contDiff hf_cd hf_supp hh
  change (h : ℂ) * ∑' j : ℤ, f ((j : ℝ) * h) = ∑' k : ℤ, G k at hps
  rw [hsplit, hG0] at hps
  rw [hps]
  ring

end PoissonSummationSection

end Papers.arxiv_0908_3416
