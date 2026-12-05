module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Wu, Nihar Jindal, "Coding versus ARQ
   in Fading Channels: How reliable should the PHY be?", arXiv:0904.0226v2 (submitted 2009-04-01,
   revised 2010-03-30), https://arxiv.org/abs/0904.0226. Original paper copyright (c) 2009-2010
   Peng Wu and Nihar Jindal, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Gaussian.Quantile

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Gaussian Approximation to Outage Probability and Optimal PHY Reliability

Formalizes Sections III-A–B and Appendix A of Peng Wu and Nihar Jindal,
*Coding versus ARQ in Fading Channels: How reliable should the PHY be?* (`arXiv:0904.0226v2`):

* Single-block mutual information mean $\mu(\snr)$ and variance $\sigma^2(\snr)$ (Eqs. (8)–(9))
  under the unit-rate exponential Rayleigh power law `ProbabilityTheory.expMeasure 1`, together
  with the normalized standard deviation $\kappa = \sigma(\snr) / (\mu(\snr)\sqrt{L})$ (Eq. (13)).
* The standard Gaussian tail function $Q$ (`ProbabilityTheory.gaussianQ`) and its inverse
  $Q^{-1}(\varepsilon) = \Phi^{-1}(1 - \varepsilon)$ built from `TauCeti`'s Gaussian quantile
  function, with its derivative
  $(Q^{-1}(\varepsilon))' = -\sqrt{2\pi}\exp(Q^{-1}(\varepsilon)^2/2)$ (Eq. (34)).
* Strict concavity of the Gaussian-approximated goodput
  $\eta_g(\varepsilon) = \mu (1 - \kappa Q^{-1}(\varepsilon))(1 - \varepsilon)$
  (Eqs. (11)–(12), Eq. (35)) on $(0, 1)$, via Mills' ratio bound
  `ProbabilityTheory.mul_gaussianQ_lt_gaussianPDFReal` (Eq. (36)).
* **Proposition 1 (Eq. (15))**: for every $\kappa > 0$, there exists a unique
  $\varepsilon_g^\star \in (0, 1)$ solving
  $(Q^{-1}(\varepsilon_g^\star) - (1 - \varepsilon_g^\star)(Q^{-1})'(\varepsilon_g^\star))^{-1}
    = \kappa$ (Eq. (15)), $\varepsilon_g^\star$ is the unique global maximizer of $\eta_g$ on
  $(0, 1)$, and $\varepsilon_g^\star$ is strictly increasing in $\kappa > 0$ (hence strictly
  decreasing in $L$, Remark 2).

## Main declarations

* `Papers.«arxiv-0904.0226».singleBlockMean` and `Papers.«arxiv-0904.0226».singleBlockVar`:
  $\mu(\snr)$ and $\sigma^2(\snr)$ (Eqs. (8)–(9)).
* `Papers.«arxiv-0904.0226».normalizedStdDev`: $\kappa(\snr, L) = \sigma(\snr)/(\mu(\snr)\sqrt{L})$
  (Eq. (13)).
* `Papers.«arxiv-0904.0226».gaussianQInv`: $Q^{-1}(\varepsilon)$ on $(0, 1)$.
* `Papers.«arxiv-0904.0226».hasDerivAt_gaussianQInv`: exact derivative formula (Eq. (34)).
* `Papers.«arxiv-0904.0226».gaussianApproxGoodput`: $\eta_g(\varepsilon)$ (Eqs. (11)–(12)).
* `Papers.«arxiv-0904.0226».prop1_unique_fixedPoint`,
  `Papers.«arxiv-0904.0226».prop1_global_maximizer`, and
  `Papers.«arxiv-0904.0226».prop1_strictMono_kappa`: full formalization of Proposition 1
  (Eq. (15)) and Appendix A (Eqs. (33)–(36)).

## Source correspondence

* `draft_reliability_rev.tex`:
  - Section III-A, Eqs. (8)–(11): `singleBlockMean`, `singleBlockVar`, `gaussianQInv`,
    `gaussianApproxGoodput`.
  - Section III-B, Eqs. (12)–(15), Proposition 1, Remark 2, and Appendix A, Eqs. (33)–(36):
    `normalizedStdDev`, `normalizedStdDev_strictAnti_L`, `hasDerivAt_gaussianQInv`,
    `prop1_unique_fixedPoint`, `prop1_global_maximizer`, `prop1_strictMono_kappa`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_0904_0226

private instance instIsProbabilityMeasureExpOneGauss : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure zero_lt_one

/-! ### Single-block mutual information moments and normalized standard deviation -/

/-- Mean $\mu(\snr) = \mathbb{E}[\log_2(1 + \snr |h|^2)]$ of single-block mutual information under
Rayleigh fading $|h|^2 \sim \mathrm{Exp}(1)$. -/
def singleBlockMean (snr : ℝ) : ℝ :=
  ∫ x, Real.logb 2 (1 + snr * x) ∂(expMeasure 1)

/-- Variance $\sigma^2(\snr) = \mathbb{E}[(\log_2(1 + \snr |h|^2) - \mu(\snr))^2]$ of single-block
mutual information under Rayleigh fading $|h|^2 \sim \mathrm{Exp}(1)$. -/
def singleBlockVar (snr : ℝ) : ℝ :=
  ∫ x, (Real.logb 2 (1 + snr * x) - singleBlockMean snr) ^ 2 ∂(expMeasure 1)

/-- Integrability of `x ↦ Real.logb 2 (1 + snr * x)` against `expMeasure 1` for `0 < snr`. -/
theorem integrable_logb_expMeasure {snr : ℝ} (hsnr : 0 < snr) :
    Integrable (fun x : ℝ ↦ Real.logb 2 (1 + snr * x)) (expMeasure 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hid : Integrable (fun x : ℝ ↦ (snr / Real.log 2) * x) (expMeasure 1) :=
    (TauCeti.Probability.integrable_pow_expMeasure zero_lt_one 1).const_mul (snr / Real.log 2)
      |>.congr (ae_of_all _ fun x ↦ by simp)
  have hmeas : Measurable fun x : ℝ ↦ Real.logb 2 (1 + snr * x) :=
    ((measurable_const.add (measurable_const.mul measurable_id)).log).div_const _
  refine Integrable.mono' hid hmeas.aestronglyMeasurable ?_
  filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with x hx
  have h1 : 1 ≤ 1 + snr * x := by nlinarith
  have hnonneg : 0 ≤ Real.logb 2 (1 + snr * x) := Real.logb_nonneg one_lt_two h1
  rw [Real.norm_of_nonneg hnonneg, Real.logb, div_le_iff₀ hlog2]
  have hle := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + snr * x)
  calc Real.log (1 + snr * x) ≤ snr * x := by linarith
    _ = snr / Real.log 2 * x * Real.log 2 := by field_simp [hlog2.ne']

/-- Square-integrability of `x ↦ Real.logb 2 (1 + snr * x)` against `expMeasure 1` for
`0 < snr`. -/
theorem integrable_logb_sq_expMeasure {snr : ℝ} (hsnr : 0 < snr) :
    Integrable (fun x : ℝ ↦ (Real.logb 2 (1 + snr * x)) ^ 2) (expMeasure 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hid2 : Integrable (fun x : ℝ ↦ (snr / Real.log 2) ^ 2 * x ^ 2) (expMeasure 1) :=
    (TauCeti.Probability.integrable_pow_expMeasure zero_lt_one 2).const_mul _
  have hmeas : Measurable fun x : ℝ ↦ (Real.logb 2 (1 + snr * x)) ^ 2 :=
    (((measurable_const.add (measurable_const.mul measurable_id)).log).div_const _).pow_const 2
  refine Integrable.mono' hid2 hmeas.aestronglyMeasurable ?_
  filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with x hx
  have h1 : 1 ≤ 1 + snr * x := by nlinarith
  have hnonneg : 0 ≤ Real.logb 2 (1 + snr * x) := Real.logb_nonneg one_lt_two h1
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hbound : Real.logb 2 (1 + snr * x) ≤ (snr / Real.log 2) * x := by
    rw [Real.logb, div_le_iff₀ hlog2]
    have hle := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + snr * x)
    calc Real.log (1 + snr * x) ≤ snr * x := by linarith
      _ = snr / Real.log 2 * x * Real.log 2 := by field_simp [hlog2.ne']
  calc (Real.logb 2 (1 + snr * x)) ^ 2
      ≤ ((snr / Real.log 2) * x) ^ 2 := pow_le_pow_left₀ hnonneg hbound 2
    _ = (snr / Real.log 2) ^ 2 * x ^ 2 := by ring

/-- For $\snr > 0$, the single-block mean mutual information $\mu(\snr)$ is strictly positive. -/
theorem singleBlockMean_pos {snr : ℝ} (hsnr : 0 < snr) : 0 < singleBlockMean snr := by
  rw [singleBlockMean, TauCeti.Probability.integral_expMeasure_eq_integral_Ioi zero_lt_one]
  simp only [one_mul, smul_eq_mul]
  have hint : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * Real.logb 2 (1 + snr * x)) (Ioi 0) := by
    have h := (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi zero_lt_one
      (fun x : ℝ ↦ Real.logb 2 (1 + snr * x))).1 (integrable_logb_expMeasure hsnr)
    simpa [one_mul, smul_eq_mul] using h
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ hint]
  · have hsub : Ioi (0 : ℝ) ⊆
        (Function.support fun x : ℝ ↦ Real.exp (-x) * Real.logb 2 (1 + snr * x)) ∩ Ioi 0 := by
      intro x hx
      refine ⟨?_, hx⟩
      rw [Function.mem_support]
      have hpos : 0 < Real.logb 2 (1 + snr * x) :=
        Real.logb_pos one_lt_two (by nlinarith [mem_Ioi.1 hx])
      exact (mul_pos (Real.exp_pos _) hpos).ne'
    exact lt_of_lt_of_le (by simp) (measure_mono hsub)
  · rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
    refine ae_of_all _ fun x hx ↦ ?_
    exact mul_nonneg (Real.exp_nonneg _)
      (Real.logb_nonneg one_lt_two (by nlinarith [mem_Ioi.1 hx]))

/-- For $\snr > 0$, the single-block mutual information variance $\sigma^2(\snr)$ is strictly
positive. -/
theorem singleBlockVar_pos {snr : ℝ} (hsnr : 0 < snr) : 0 < singleBlockVar snr := by
  rw [singleBlockVar, TauCeti.Probability.integral_expMeasure_eq_integral_Ioi zero_lt_one]
  simp only [one_mul, smul_eq_mul]
  have hint_fn : Integrable (fun x : ℝ ↦ (Real.logb 2 (1 + snr * x) - singleBlockMean snr) ^ 2)
      (expMeasure 1) := by
    have h1 := integrable_logb_sq_expMeasure hsnr
    have h2 := (integrable_logb_expMeasure hsnr).const_mul (2 * singleBlockMean snr)
    have h3 : Integrable (fun _ : ℝ ↦ singleBlockMean snr ^ 2) (expMeasure 1) :=
      integrable_const _
    exact ((h1.sub h2).add h3).congr (ae_of_all _ fun x ↦ by dsimp; ring)
  have hint : IntegrableOn
      (fun x : ℝ ↦ Real.exp (-x) * (Real.logb 2 (1 + snr * x) - singleBlockMean snr) ^ 2)
      (Ioi 0) := by
    have h := (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi zero_lt_one _).1
      hint_fn
    simpa [one_mul, smul_eq_mul] using h
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ hint]
  · set x₀ : ℝ := (2 ^ singleBlockMean snr - 1) / snr
    have hsub : Ioi (max 0 x₀) ⊆
        (Function.support
          fun x : ℝ ↦ Real.exp (-x) * (Real.logb 2 (1 + snr * x) - singleBlockMean snr) ^ 2) ∩
        Ioi 0 := by
      intro x hx
      have hx0 : 0 < x := lt_of_le_of_lt (le_max_left _ _) (mem_Ioi.1 hx)
      refine ⟨?_, hx0⟩
      rw [Function.mem_support]
      have hxx₀ : x₀ < x := lt_of_le_of_lt (le_max_right _ _) (mem_Ioi.1 hx)
      have hgt : (2 : ℝ) ^ singleBlockMean snr < 1 + snr * x := by
        have : 2 ^ singleBlockMean snr - 1 < x * snr := (div_lt_iff₀ hsnr).1 hxx₀
        linarith [mul_comm snr x]
      have hne : Real.logb 2 (1 + snr * x) ≠ singleBlockMean snr := by
        intro heq
        have hpos1 : 0 < 1 + snr * x := by nlinarith
        have := congrArg ((2 : ℝ) ^ ·) heq
        rw [Real.rpow_logb zero_lt_two one_lt_two.ne' hpos1] at this
        linarith
      exact (mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero (sub_ne_zero.2 hne))).ne'
    exact lt_of_lt_of_le (by simp) (measure_mono hsub)
  · rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ fun x _ ↦ mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)

/-- The $\mu$-normalized standard deviation $\kappa = \frac{\sigma(\snr)}{\mu(\snr)\sqrt{L}}$
(Eq. (13)). -/
def normalizedStdDev (snr : ℝ) (L : ℕ) : ℝ :=
  Real.sqrt (singleBlockVar snr) / (singleBlockMean snr * Real.sqrt L)

/-- Unfolding lemma for `normalizedStdDev`. -/
theorem normalizedStdDev_def (snr : ℝ) (L : ℕ) :
    normalizedStdDev snr L =
      Real.sqrt (singleBlockVar snr) / (singleBlockMean snr * Real.sqrt L) := rfl

/-- For $\snr > 0$ and $L \ge 1$, $\kappa(\snr, L) > 0$. -/
theorem normalizedStdDev_pos {snr : ℝ} (hsnr : 0 < snr) {L : ℕ} (hL : 1 ≤ L) :
    0 < normalizedStdDev snr L := by
  rw [normalizedStdDev_def]
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  exact div_pos (Real.sqrt_pos.2 (singleBlockVar_pos hsnr))
    (mul_pos (singleBlockMean_pos hsnr) (Real.sqrt_pos.2 hLpos))

/-- For fixed $\snr > 0$, $\kappa(\snr, L)$ is strictly decreasing in $L \ge 1$. -/
theorem normalizedStdDev_strictAnti_L {snr : ℝ} (hsnr : 0 < snr) {L₁ L₂ : ℕ}
    (hL₁ : 1 ≤ L₁) (hlt : L₁ < L₂) :
    normalizedStdDev snr L₂ < normalizedStdDev snr L₁ := by
  rw [normalizedStdDev_def, normalizedStdDev_def]
  have hnum : 0 < Real.sqrt (singleBlockVar snr) := Real.sqrt_pos.2 (singleBlockVar_pos hsnr)
  have hμ : 0 < singleBlockMean snr := singleBlockMean_pos hsnr
  have hL₁pos : (0 : ℝ) < L₁ := Nat.cast_pos.2 (by omega)
  have hL₂pos : (0 : ℝ) < L₂ := Nat.cast_pos.2 (by omega)
  have hsqrt_lt : Real.sqrt L₁ < Real.sqrt L₂ :=
    Real.sqrt_lt_sqrt hL₁pos.le (Nat.cast_lt.2 hlt)
  exact div_lt_div_of_pos_left hnum (mul_pos hμ (Real.sqrt_pos.2 hL₁pos))
    (mul_lt_mul_of_pos_left hsqrt_lt hμ)

/-! ### Inverse Gaussian $Q$-function $Q^{-1}(\varepsilon)$ (Eq. (34)) -/

/-- Inverse of the standard Gaussian upper tail function $Q$ on $(0, 1)$, defined via `TauCeti`'s
standard normal quantile function $Q^{-1}(\varepsilon) = \Phi^{-1}(1 - \varepsilon)$. -/
def gaussianQInv (ε : ℝ) : ℝ :=
  (gaussianReal 0 1).quantile (1 - ε)

/-- Closed-form expression $Q^{-1}(\varepsilon) = \sqrt{2}\,\mathrm{erf}^{-1}(1 - 2\varepsilon)$
for $\varepsilon \in (0, 1)$. -/
theorem gaussianQInv_eq_sqrt_two_mul_erfInv {ε : ℝ} (hε : ε ∈ Ioo 0 1) :
    gaussianQInv ε = Real.sqrt 2 * Real.erfInv (1 - 2 * ε) := by
  have h1ε : 1 - ε ∈ Ioo 0 1 := ⟨by linarith [hε.2], by linarith [hε.1]⟩
  rw [gaussianQInv, TauCeti.Probability.quantile_gaussianReal_zero_one h1ε]
  congr 2
  ring

/-- Right-inverse identity $Q(Q^{-1}(\varepsilon)) = \varepsilon$ for $\varepsilon \in (0, 1)$. -/
@[simp]
theorem gaussianQ_gaussianQInv {ε : ℝ} (hε : ε ∈ Ioo 0 1) :
    gaussianQ (gaussianQInv ε) = ε := by
  have hy : 1 - 2 * ε ∈ Ioo (-1) 1 := ⟨by linarith [hε.2], by linarith [hε.1]⟩
  rw [gaussianQInv_eq_sqrt_two_mul_erfInv hε, gaussianQ_eq_erfc_div_two, TauCeti.Real.erfc_def,
    mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.2 zero_lt_two), Real.erf_erfInv hy]
  ring

/-- Left-inverse identity $Q^{-1}(Q(x)) = x$ for all $x \in \mathbb{R}$. -/
@[simp]
theorem gaussianQInv_gaussianQ (x : ℝ) :
    gaussianQInv (gaussianQ x) = x := by
  have hQ : gaussianQ x ∈ Ioo 0 1 := ⟨gaussianQ_pos x, gaussianQ_lt_one x⟩
  rw [gaussianQInv_eq_sqrt_two_mul_erfInv hQ, gaussianQ_eq_erfc_div_two, TauCeti.Real.erfc_def]
  have harg : 1 - 2 * ((1 - TauCeti.Real.erf (x / Real.sqrt 2)) / 2) =
      TauCeti.Real.erf (x / Real.sqrt 2) := by ring
  rw [harg, Real.erfInv_erf, mul_div_cancel₀ _ (Real.sqrt_ne_zero'.2 zero_lt_two)]

/-- $Q^{-1}$ is strictly decreasing on $(0, 1)$. -/
theorem strictAntiOn_gaussianQInv : StrictAntiOn gaussianQInv (Ioo 0 1) := by
  intro ε₁ hε₁ ε₂ hε₂ hlt
  by_contra! hle
  have hQle : gaussianQ (gaussianQInv ε₂) ≤ gaussianQ (gaussianQInv ε₁) :=
    antitone_gaussianQ hle
  rw [gaussianQ_gaussianQInv hε₁, gaussianQ_gaussianQInv hε₂] at hQle
  linarith

/-- Continuity of $Q^{-1}$ on $(0, 1)$. -/
theorem continuousOn_gaussianQInv : ContinuousOn gaussianQInv (Ioo 0 1) := by
  intro ε hε
  have hy : 1 - 2 * ε ∈ Ioo (-1) 1 := ⟨by linarith [hε.2], by linarith [hε.1]⟩
  have hlin : ContinuousAt (fun t : ℝ ↦ 1 - 2 * t) ε := Continuous.continuousAt (by fun_prop)
  have houter : ContinuousAt (fun y : ℝ ↦ Real.sqrt 2 * Real.erfInv y) (1 - 2 * ε) :=
    continuousAt_const.mul (Real.continuousAt_erfInv hy)
  have hcont : ContinuousAt (fun t : ℝ ↦ Real.sqrt 2 * Real.erfInv (1 - 2 * t)) ε :=
    ContinuousAt.comp (g := fun y : ℝ ↦ Real.sqrt 2 * Real.erfInv y)
      (f := fun t : ℝ ↦ 1 - 2 * t) houter hlin
  refine (hcont.congr ?_).continuousWithinAt
  filter_upwards [Ioo_mem_nhds hε.1 hε.2] with t ht
  exact (gaussianQInv_eq_sqrt_two_mul_erfInv ht).symm

/-- Exact derivative of $Q^{-1}$ on $(0, 1)$ (Eq. (34)):
$(Q^{-1}(\varepsilon))' = -\sqrt{2\pi}\exp\bigl((Q^{-1}(\varepsilon))^2 / 2\bigr)$. -/
theorem hasDerivAt_gaussianQInv {ε : ℝ} (hε : ε ∈ Ioo 0 1) :
    HasDerivAt gaussianQInv
      (-Real.sqrt (2 * Real.pi) * Real.exp (gaussianQInv ε ^ 2 / 2)) ε := by
  set x : ℝ := gaussianQInv ε
  have hQx : gaussianQ x = ε := gaussianQ_gaussianQInv hε
  have hdQ : HasDerivAt gaussianQ (-gaussianPDFReal 0 1 x) x :=
    (hasStrictDerivAt_gaussianQ x).hasDerivAt
  have hne : -gaussianPDFReal 0 1 x ≠ 0 :=
    neg_ne_zero.2 (gaussianPDFReal_pos 0 1 x one_ne_zero).ne'
  have hleft : ∀ᶠ y in 𝓝 ε, gaussianQ (gaussianQInv y) = y := by
    filter_upwards [Ioo_mem_nhds hε.1 hε.2] with y hy
    exact gaussianQ_gaussianQInv hy
  have hinv := hdQ.of_local_left_inverse
    (continuousOn_gaussianQInv.continuousAt (Ioo_mem_nhds hε.1 hε.2)) hne hleft
  convert hinv using 1
  rw [TauCeti.Probability.gaussianPDFReal_zero_one]
  have hsq : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  have hinv_exp : (Real.exp (-(x ^ 2 / 2)))⁻¹ = Real.exp (x ^ 2 / 2) := by
    rw [← Real.exp_neg, neg_neg]
  rw [inv_neg, mul_inv, inv_inv, hinv_exp, neg_mul]

/-! ### Proposition 1 (Eq. (15)) and Appendix A (Eqs. (33)–(36)) -/

/-- Gaussian-approximated goodput
$\eta_g(\varepsilon) = \mu (1 - \kappa Q^{-1}(\varepsilon))(1 - \varepsilon)$
(Eqs. (11)–(12)). -/
def gaussianApproxGoodput (μ κ ε : ℝ) : ℝ :=
  μ * (1 - κ * gaussianQInv ε) * (1 - ε)

/-- Unfolding lemma for `gaussianApproxGoodput`. -/
theorem gaussianApproxGoodput_def (μ κ ε : ℝ) :
    gaussianApproxGoodput μ κ ε = μ * (1 - κ * gaussianQInv ε) * (1 - ε) := rfl

/-- Denominator $Q^{-1}(\varepsilon) - (1 - \varepsilon)(Q^{-1})'(\varepsilon) =
Q^{-1}(\varepsilon) + (1 - \varepsilon)\sqrt{2\pi}\exp(Q^{-1}(\varepsilon)^2 / 2)$ appearing in
the fixed-point equation Eq. (15). -/
def fixedPointDenom (ε : ℝ) : ℝ :=
  gaussianQInv ε + (1 - ε) * Real.sqrt (2 * Real.pi) * Real.exp (gaussianQInv ε ^ 2 / 2)

/-- Right-hand side $\bigl(Q^{-1}(\varepsilon) - (1 - \varepsilon)(Q^{-1})'(\varepsilon)\bigr)^{-1}$
of the fixed-point equation Eq. (15) in Proposition 1. -/
def fixedPointRHS (ε : ℝ) : ℝ :=
  (fixedPointDenom ε)⁻¹

/-- Auxiliary $x$-parametrized function $h(x) = x + Q(-x)\sqrt{2\pi}\exp(x^2/2)$ corresponding to
`fixedPointDenom (gaussianQ x)`. -/
private def auxFixedPointFn (x : ℝ) : ℝ :=
  x + gaussianQ (-x) * Real.sqrt (2 * Real.pi) * Real.exp (x ^ 2 / 2)

private lemma fixedPointDenom_gaussianQ (x : ℝ) :
    fixedPointDenom (gaussianQ x) = auxFixedPointFn x := by
  rw [fixedPointDenom, auxFixedPointFn, gaussianQInv_gaussianQ, gaussianQ_neg]

private lemma gaussianPDFReal_neg_mul_norm (x : ℝ) :
    gaussianPDFReal 0 1 (-x) * (Real.sqrt (2 * Real.pi) * Real.exp (x ^ 2 / 2)) = 1 := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one]
  have hsq : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  have hexp : Real.exp (-((-x) ^ 2 / 2)) * Real.exp (x ^ 2 / 2) = 1 := by
    rw [← Real.exp_add]
    have : -((-x) ^ 2 / 2) + x ^ 2 / 2 = 0 := by ring
    rw [this, Real.exp_zero]
  calc ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((-x) ^ 2 / 2))) *
        (Real.sqrt (2 * Real.pi) * Real.exp (x ^ 2 / 2))
      = ((Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (2 * Real.pi)) *
        (Real.exp (-((-x) ^ 2 / 2)) * Real.exp (x ^ 2 / 2)) := by ring
    _ = 1 := by rw [inv_mul_cancel₀ hsq, hexp, one_mul]

private lemma hasDerivAt_auxFixedPointFn (x : ℝ) :
    HasDerivAt auxFixedPointFn
      (2 + x * Real.sqrt (2 * Real.pi) * Real.exp (x ^ 2 / 2) * gaussianQ (-x)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ gaussianQ (-t)) (gaussianPDFReal 0 1 (-x)) x := by
    have hd := (hasStrictDerivAt_gaussianQ (-x)).hasDerivAt.comp x (hasDerivAt_neg x)
    convert hd using 1
    · ext t; simp
    · ring
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (t ^ 2 / 2)) (x * Real.exp (x ^ 2 / 2)) x := by
    have hd := ((hasDerivAt_pow 2 x).div_const 2).exp
    convert hd using 1
    ring
  have hprod : HasDerivAt
      (fun t : ℝ ↦ gaussianQ (-t) * Real.sqrt (2 * Real.pi) * Real.exp (t ^ 2 / 2))
      (1 + x * Real.sqrt (2 * Real.pi) * Real.exp (x ^ 2 / 2) * gaussianQ (-x)) x := by
    have hmul := (h1.mul_const (Real.sqrt (2 * Real.pi))).mul h2
    convert hmul using 1
    have hnorm := gaussianPDFReal_neg_mul_norm x
    calc 1 + x * Real.sqrt (2 * Real.pi) * Real.exp (x ^ 2 / 2) * gaussianQ (-x)
        = gaussianPDFReal 0 1 (-x) * (Real.sqrt (2 * Real.pi) * Real.exp (x ^ 2 / 2)) +
          x * Real.sqrt (2 * Real.pi) * Real.exp (x ^ 2 / 2) * gaussianQ (-x) := by
          rw [hnorm]
      _ = gaussianPDFReal 0 1 (-x) * Real.sqrt (2 * Real.pi) * Real.exp (x ^ 2 / 2) +
          gaussianQ (-x) * Real.sqrt (2 * Real.pi) * (x * Real.exp (x ^ 2 / 2)) := by ring
  have hsum := (hasDerivAt_id x).add hprod
  convert hsum using 1
  · ext t; simp [auxFixedPointFn]
  · ring

private lemma one_lt_deriv_auxFixedPointFn (x : ℝ) :
    1 < 2 + x * Real.sqrt (2 * Real.pi) * Real.exp (x ^ 2 / 2) * gaussianQ (-x) := by
  rcases le_or_gt 0 x with hx | hx
  · have hnonneg : 0 ≤ x * Real.sqrt (2 * Real.pi) * Real.exp (x ^ 2 / 2) * gaussianQ (-x) :=
      mul_nonneg (mul_nonneg (mul_nonneg hx (by positivity)) (Real.exp_nonneg _))
        (gaussianQ_nonneg _)
    linarith
  · have hmills := mul_gaussianQ_lt_gaussianPDFReal (-x)
    have hprod_lt : (-x) * Real.sqrt (2 * Real.pi) * Real.exp (x ^ 2 / 2) * gaussianQ (-x) < 1 := by
      have h1 : (-x) * gaussianQ (-x) * (Real.sqrt (2 * Real.pi) * Real.exp (x ^ 2 / 2)) <
          gaussianPDFReal 0 1 (-x) * (Real.sqrt (2 * Real.pi) * Real.exp (x ^ 2 / 2)) :=
        mul_lt_mul_of_pos_right hmills (by positivity)
      rw [gaussianPDFReal_neg_mul_norm] at h1
      linarith [show (-x) * Real.sqrt (2 * Real.pi) * Real.exp (x ^ 2 / 2) * gaussianQ (-x) =
          (-x) * gaussianQ (-x) * (Real.sqrt (2 * Real.pi) * Real.exp (x ^ 2 / 2)) by ring]
    linarith [show (-x) * Real.sqrt (2 * Real.pi) * Real.exp (x ^ 2 / 2) * gaussianQ (-x) =
        -(x * Real.sqrt (2 * Real.pi) * Real.exp (x ^ 2 / 2) * gaussianQ (-x)) by ring]

private lemma strictMono_auxFixedPointFn : StrictMono auxFixedPointFn :=
  strictMono_of_deriv_pos fun x ↦ by
    rw [(hasDerivAt_auxFixedPointFn x).deriv]
    linarith [one_lt_deriv_auxFixedPointFn x]

private lemma continuous_auxFixedPointFn : Continuous auxFixedPointFn :=
  Differentiable.continuous fun x ↦ (hasDerivAt_auxFixedPointFn x).differentiableAt

private lemma tendsto_auxFixedPointFn_atTop : Tendsto auxFixedPointFn atTop atTop := by
  refine tendsto_atTop_mono (fun x ↦ ?_) tendsto_id
  rw [auxFixedPointFn]
  have hnonneg : 0 ≤ gaussianQ (-x) * Real.sqrt (2 * Real.pi) * Real.exp (x ^ 2 / 2) :=
    mul_nonneg (mul_nonneg (gaussianQ_nonneg _) (by positivity)) (Real.exp_nonneg _)
  simp only [id_eq]
  linarith

private lemma tendsto_auxFixedPointFn_atBot : Tendsto auxFixedPointFn atBot atBot := by
  rw [tendsto_atBot]
  intro b
  refine Filter.eventually_atBot.2 ⟨min (-1) (b - 1), fun x hx ↦ ?_⟩
  have hx1 : x ≤ -1 := le_trans hx (min_le_left _ _)
  have hxb : x ≤ b - 1 := le_trans hx (min_le_right _ _)
  have hy : 0 < -x := by linarith
  have hmills := mul_gaussianQ_lt_gaussianPDFReal (-x)
  have hterm : gaussianQ (-x) * Real.sqrt (2 * Real.pi) * Real.exp (x ^ 2 / 2) ≤ 1 := by
    have hmul : (-x) * (gaussianQ (-x) * Real.sqrt (2 * Real.pi) * Real.exp (x ^ 2 / 2)) ≤ 1 := by
      have h1 : (-x) * gaussianQ (-x) * (Real.sqrt (2 * Real.pi) * Real.exp (x ^ 2 / 2)) <
          gaussianPDFReal 0 1 (-x) * (Real.sqrt (2 * Real.pi) * Real.exp (x ^ 2 / 2)) :=
        mul_lt_mul_of_pos_right hmills (by positivity)
      rw [gaussianPDFReal_neg_mul_norm] at h1
      linarith [show (-x) * (gaussianQ (-x) * Real.sqrt (2 * Real.pi) * Real.exp (x ^ 2 / 2)) =
          (-x) * gaussianQ (-x) * (Real.sqrt (2 * Real.pi) * Real.exp (x ^ 2 / 2)) by ring]
    have hnonneg : 0 ≤ gaussianQ (-x) * Real.sqrt (2 * Real.pi) * Real.exp (x ^ 2 / 2) :=
      mul_nonneg (mul_nonneg (gaussianQ_nonneg (-x)) (by positivity)) (Real.exp_nonneg (x ^ 2 / 2))
    nlinarith
  unfold auxFixedPointFn
  linarith

/-- `fixedPointDenom` is strictly decreasing on $(0, 1)$. -/
theorem strictAntiOn_fixedPointDenom : StrictAntiOn fixedPointDenom (Ioo 0 1) := by
  intro ε₁ hε₁ ε₂ hε₂ hlt
  have hxlt : gaussianQInv ε₂ < gaussianQInv ε₁ := strictAntiOn_gaussianQInv hε₁ hε₂ hlt
  have h1 : fixedPointDenom ε₁ = auxFixedPointFn (gaussianQInv ε₁) := by
    rw [← fixedPointDenom_gaussianQ, gaussianQ_gaussianQInv hε₁]
  have h2 : fixedPointDenom ε₂ = auxFixedPointFn (gaussianQInv ε₂) := by
    rw [← fixedPointDenom_gaussianQ, gaussianQ_gaussianQInv hε₂]
  rw [h1, h2]
  exact strictMono_auxFixedPointFn hxlt

/-- Derivative of the Gaussian-approximated goodput $\eta_g(\varepsilon)$ on $(0, 1)$
(Appendix A):
$\eta_g'(\varepsilon) = \mu \bigl(\kappa \cdot \mathrm{fixedPointDenom}(\varepsilon) - 1\bigr)$. -/
theorem hasDerivAt_gaussianApproxGoodput {μ κ ε : ℝ} (hε : ε ∈ Ioo 0 1) :
    HasDerivAt (gaussianApproxGoodput μ κ) (μ * (κ * fixedPointDenom ε - 1)) ε := by
  have hq := hasDerivAt_gaussianQInv hε
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 - κ * gaussianQInv t)
      (-κ * (-Real.sqrt (2 * Real.pi) * Real.exp (gaussianQInv ε ^ 2 / 2))) ε := by
    simpa using (hq.const_mul κ).const_sub 1
  have h2 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) ε := by
    simpa using (hasDerivAt_id ε).const_sub 1
  have hmul := (h1.mul h2).const_mul μ
  convert hmul using 1
  · ext t; simp [gaussianApproxGoodput]; ring
  · unfold fixedPointDenom; ring

/-- **Proposition 1 (Eq. (15), existence and uniqueness of the fixed point)**:
For every $\kappa > 0$, there exists a unique $\varepsilon_g^\star \in (0, 1)$ satisfying
`fixedPointRHS ε_g_star = κ` (with strictly positive denominator
`fixedPointDenom ε_g_star = κ⁻¹`). -/
theorem prop1_unique_fixedPoint {κ : ℝ} (hκ : 0 < κ) :
    ∃! ε_star : ℝ, ε_star ∈ Ioo 0 1 ∧ fixedPointRHS ε_star = κ := by
  have hκ_inv_pos : 0 < κ⁻¹ := inv_pos.2 hκ
  obtain ⟨x₁, hx₁⟩ := (tendsto_atBot.1 tendsto_auxFixedPointFn_atBot (κ⁻¹ - 1)).exists
  obtain ⟨x₂, hx₂⟩ := (tendsto_atTop.1 tendsto_auxFixedPointFn_atTop (κ⁻¹ + 1)).exists
  have hle : x₁ ≤ x₂ := by
    by_contra! hgt
    have := strictMono_auxFixedPointFn hgt
    linarith
  obtain ⟨x_star, _, hx_star⟩ := intermediate_value_Icc hle continuous_auxFixedPointFn.continuousOn
    ⟨(by linarith : auxFixedPointFn x₁ ≤ κ⁻¹), (by linarith : κ⁻¹ ≤ auxFixedPointFn x₂)⟩
  set ε_star : ℝ := gaussianQ x_star
  have hε_mem : ε_star ∈ Ioo 0 1 := ⟨gaussianQ_pos x_star, gaussianQ_lt_one x_star⟩
  have hdenom : fixedPointDenom ε_star = κ⁻¹ := by
    rw [fixedPointDenom_gaussianQ, hx_star]
  have hdenom_pos : 0 < fixedPointDenom ε_star := hdenom ▸ hκ_inv_pos
  refine ⟨ε_star, ⟨hε_mem, ?_⟩, ?_⟩
  · rw [fixedPointRHS, hdenom, inv_inv]
  · intro ε' ⟨hε'_mem, hε'_eq⟩
    rw [fixedPointRHS] at hε'_eq
    have hdenom'_ne : fixedPointDenom ε' ≠ 0 := by
      intro hzero
      rw [hzero, inv_zero] at hε'_eq
      linarith
    have hdenom' : fixedPointDenom ε' = κ⁻¹ := by
      have hmul : fixedPointDenom ε' * κ = 1 := by
        rw [← hε'_eq, mul_inv_cancel₀ hdenom'_ne]
      exact eq_inv_of_mul_eq_one_left hmul
    by_contra! hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := strictAntiOn_fixedPointDenom hε'_mem hε_mem hlt
      linarith
    · have := strictAntiOn_fixedPointDenom hε_mem hε'_mem hgt
      linarith

/-- The unique Gaussian-approximated optimal error probability
$\varepsilon_g^\star(\kappa) \in (0, 1)$ for $\kappa > 0$. -/
def optGaussianOutageProb (κ : ℝ) (hκ : 0 < κ) : ℝ :=
  Classical.choose (prop1_unique_fixedPoint (κ := κ) hκ)

theorem optGaussianOutageProb_mem_Ioo {κ : ℝ} (hκ : 0 < κ) :
    optGaussianOutageProb κ hκ ∈ Ioo 0 1 :=
  (Classical.choose_spec (prop1_unique_fixedPoint hκ)).1.1

theorem fixedPointRHS_optGaussianOutageProb {κ : ℝ} (hκ : 0 < κ) :
    fixedPointRHS (optGaussianOutageProb κ hκ) = κ :=
  (Classical.choose_spec (prop1_unique_fixedPoint hκ)).1.2

/-- **Proposition 1 (Eq. (15), global optimality)**:
For $\mu > 0$ and $\kappa > 0$, $\varepsilon_g^\star(\kappa)$ is the unique global maximizer of
the Gaussian-approximated goodput $\eta_g(\varepsilon)$ on $(0, 1)$. -/
theorem prop1_global_maximizer {μ κ : ℝ} (hμ : 0 < μ) (hκ : 0 < κ)
    {ε : ℝ} (hε : ε ∈ Ioo 0 1) (hne : ε ≠ optGaussianOutageProb κ hκ) :
    gaussianApproxGoodput μ κ ε < gaussianApproxGoodput μ κ (optGaussianOutageProb κ hκ) := by
  set ε_star := optGaussianOutageProb κ hκ
  have hε_star := optGaussianOutageProb_mem_Ioo hκ
  have hdenom_star : fixedPointDenom ε_star = κ⁻¹ := by
    have h := fixedPointRHS_optGaussianOutageProb hκ
    calc fixedPointDenom ε_star = (fixedPointDenom ε_star)⁻¹⁻¹ := (inv_inv _).symm
      _ = κ⁻¹ := by rw [show (fixedPointDenom ε_star)⁻¹ = fixedPointRHS ε_star from rfl, h]
  have hcont : ContinuousOn (gaussianApproxGoodput μ κ) (Ioo 0 1) := by
    unfold gaussianApproxGoodput
    exact (continuousOn_const.mul (continuousOn_const.sub
      (continuousOn_const.mul continuousOn_gaussianQInv))).mul
      (continuousOn_const.sub continuousOn_id)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmono : StrictMonoOn (gaussianApproxGoodput μ κ) (Icc ε ε_star) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc ε ε_star)
        (hcont.mono (Icc_subset_Ioo hε.1 hε_star.2)) fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have ht_mem : t ∈ Ioo 0 1 := ⟨lt_trans hε.1 ht.1, lt_trans ht.2 hε_star.2⟩
      rw [(hasDerivAt_gaussianApproxGoodput ht_mem).deriv]
      have hgt_denom : κ⁻¹ < fixedPointDenom t := by
        rw [← hdenom_star]
        exact strictAntiOn_fixedPointDenom ht_mem hε_star ht.2
      have hpos : 0 < κ * fixedPointDenom t - 1 := by
        have : 1 < fixedPointDenom t * κ := (inv_lt_iff_one_lt_mul₀ hκ).1 hgt_denom
        linarith [mul_comm κ (fixedPointDenom t)]
      exact mul_pos hμ hpos
    exact hmono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
  · have hanti : StrictAntiOn (gaussianApproxGoodput μ κ) (Icc ε_star ε) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc ε_star ε)
        (hcont.mono (Icc_subset_Ioo hε_star.1 hε.2)) fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have ht_mem : t ∈ Ioo 0 1 := ⟨lt_trans hε_star.1 ht.1, lt_trans ht.2 hε.2⟩
      rw [(hasDerivAt_gaussianApproxGoodput ht_mem).deriv]
      have hlt_denom : fixedPointDenom t < κ⁻¹ := by
        rw [← hdenom_star]
        exact strictAntiOn_fixedPointDenom hε_star ht_mem ht.1
      have hneg : κ * fixedPointDenom t - 1 < 0 := by
        have : κ * fixedPointDenom t < 1 := by
          have h1 := mul_lt_mul_of_pos_left hlt_denom hκ
          rwa [mul_inv_cancel₀ hκ.ne'] at h1
        linarith
      exact mul_neg_of_pos_of_neg hμ hneg
    exact hanti ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt

/-- **Proposition 1 (Eq. (15), monotonicity in $\kappa$)**:
The optimal Gaussian-approximated error probability $\varepsilon_g^\star(\kappa)$ is strictly
increasing in $\kappa > 0$. -/
theorem prop1_strictMono_kappa {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hlt : κ₁ < κ₂) :
    optGaussianOutageProb κ₁ hκ₁ < optGaussianOutageProb κ₂ hκ₂ := by
  have hmem₁ := optGaussianOutageProb_mem_Ioo hκ₁
  have hmem₂ := optGaussianOutageProb_mem_Ioo hκ₂
  have hd₁ : fixedPointDenom (optGaussianOutageProb κ₁ hκ₁) = κ₁⁻¹ := by
    have h := fixedPointRHS_optGaussianOutageProb hκ₁
    calc fixedPointDenom (optGaussianOutageProb κ₁ hκ₁)
        = (fixedPointDenom (optGaussianOutageProb κ₁ hκ₁))⁻¹⁻¹ := (inv_inv _).symm
      _ = κ₁⁻¹ := by rw [show (fixedPointDenom _)⁻¹ = fixedPointRHS _ from rfl, h]
  have hd₂ : fixedPointDenom (optGaussianOutageProb κ₂ hκ₂) = κ₂⁻¹ := by
    have h := fixedPointRHS_optGaussianOutageProb hκ₂
    calc fixedPointDenom (optGaussianOutageProb κ₂ hκ₂)
        = (fixedPointDenom (optGaussianOutageProb κ₂ hκ₂))⁻¹⁻¹ := (inv_inv _).symm
      _ = κ₂⁻¹ := by rw [show (fixedPointDenom _)⁻¹ = fixedPointRHS _ from rfl, h]
  by_contra! hle
  rcases eq_or_lt_of_le hle with heq | hgt
  · have : κ₁⁻¹ = κ₂⁻¹ := by rw [← hd₁, ← hd₂, heq]
    have : κ₁ = κ₂ := inv_inj.1 this
    linarith
  · have hdlt := strictAntiOn_fixedPointDenom hmem₂ hmem₁ hgt
    rw [hd₁, hd₂] at hdlt
    have : κ₂ < κ₁ := (inv_lt_inv₀ hκ₁ hκ₂).1 hdlt
    linarith

end Papers.arxiv_0904_0226
