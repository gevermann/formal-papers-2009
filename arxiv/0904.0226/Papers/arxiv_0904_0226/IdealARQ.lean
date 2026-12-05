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

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Papers.arxiv_0904_0226.ChannelModel
public import TauCeti.Probability.Distributions.Geometric.Basic

import Mathlib.Topology.Order.Compact

/-!
# Optimal PHY Reliability in the Ideal ARQ Setting

Formalizes Section III of Peng Wu and Nihar Jindal,
*Coding versus ARQ in Fading Channels: How reliable should the PHY be?* (`arXiv:0904.0226v2`):

* Geometric distribution of ARQ transmission rounds (Eq. (3)) built from
  `ProbabilityTheory.geometricMeasure`, with expected round count
  $\mathbb{E}[X] = (1 - \varepsilon)^{-1}$.
* Long-term average goodput $\eta = R_\varepsilon(1 - \varepsilon)$ (Eq. (4)) and
  Definition 1 (Eq. (5)) of the optimal packet error probability $\varepsilon^\star(\snr, L)$,
  together with continuity, vanishing at $\infty$, positivity, and existence of optimal
  transmission rates $R^\star(\snr, L)$ for all $\snr > 0$ and $L \ge 1$.
* Exact closed-form optimal reliability for $L = 1$ (repaired Eq. (6)):
  $\varepsilon^\star(\snr, 1) = 1 - \exp((W_0(\snr) - \snr)/(\snr \cdot W_0(\snr)))$,
  proof that $\varepsilon^\star(\snr, 1) \in (0, 1 - e^{-1})$ is the unique global maximizer on
  $(0, 1)$ for every $\snr > 0$, and asymptotic limit
  $\lim_{\snr \to 0^+} \varepsilon^\star(\snr, 1) = 1 - e^{-1}$.
* Remark 1 (Eqs. (7a)–(7b)): step-function outage and goodput under instantaneous CSIT.

## Main declarations

* `Papers.«arxiv-0904.0226».arqSuccessParam` and `Papers.«arxiv-0904.0226».expectedArqRounds`:
  geometric ARQ round count and proof `expectedArqRounds_eq_inv` that
  $\mathbb{E}[X] = (1 - \varepsilon)^{-1}$.
* `Papers.«arxiv-0904.0226».idealGoodput` and `Papers.«arxiv-0904.0226».rateGoodput`:
  ideal ARQ goodput parametrized by outage probability $\varepsilon$ or rate $R$.
* `Papers.«arxiv-0904.0226».IsOptimalOutageProb` and `Papers.«arxiv-0904.0226».IsOptimalTxRate`:
  Definition 1 (Eq. (5)).
* `Papers.«arxiv-0904.0226».rateGoodput_pos_of_isOptimalTxRate` and
  `Papers.«arxiv-0904.0226».exists_isOptimalTxRate`: positivity and existence of optimal
  transmission rates for all $\snr > 0$ and $L \ge 1$.
* `Papers.«arxiv-0904.0226».optimalOutageProbOne`: exact $L = 1$ optimizer via `Real.lambertW`.
* `Papers.«arxiv-0904.0226».isOptimalOutageProb_optimalOutageProbOne`: global optimality and
  uniqueness for $L = 1$ and all $\snr > 0$.
* `Papers.«arxiv-0904.0226».tendsto_optimalOutageProbOne_nhdsGT_zero`: low-SNR limit $1 - e^{-1}$.
* `Papers.«arxiv-0904.0226».csitOutageProb` and `Papers.«arxiv-0904.0226».csitGoodput`:
  Remark 1 (Eqs. (7a)–(7b)).

## Source correspondence

* `draft_reliability_rev.tex`, Section III:
  - Eq. (3): `arqSuccessParam`, `expectedArqRounds`, `expectedArqRounds_eq_inv`.
  - Eq. (4): `idealGoodput`, `rateGoodput`.
  - Definition 1 (Eq. (5)): `IsOptimalOutageProb`, `IsOptimalTxRate`, `exists_isOptimalTxRate`.
  - Eq. (6) (repaired): `optimalOutageProbOne`, `optimalOutageProbOne_mem_Ioo`,
    `isOptimalOutageProb_optimalOutageProbOne`, `tendsto_optimalOutageProbOne_nhdsGT_zero`.
  - Remark 1 (Eqs. (7a)–(7b)): `csitOutageProb`, `csitGoodput`,
    `csitGoodput_of_lt`, `csitGoodput_of_ge`.

## Formalization notes

* Section III, Eq. (6) prints
  $\varepsilon^\star(\snr, 1) = 1 - e^{(1 - \snr)/(\snr \cdot W(\snr))}$ with `1 - \snr` in the
  numerator instead of `W(\snr) - \snr`; see `Errata.lean` and `README.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_0904_0226

/-! ### Geometric ARQ round count and goodput (Eqs. (3)–(4)) -/

/-- Success probability parameter $1 - \varepsilon \in [0, 1]$ clamped to `unitInterval` for
`ProbabilityTheory.geometricMeasure`. -/
def arqSuccessParam (ε : ℝ) : unitInterval :=
  ⟨max 0 (min 1 (1 - ε)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

@[simp]
theorem coe_arqSuccessParam_of_mem {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (arqSuccessParam ε : ℝ) = 1 - ε := by
  simp [arqSuccessParam, min_eq_right (by linarith : 1 - ε ≤ 1),
    max_eq_right (by linarith : (0 : ℝ) ≤ 1 - ε)]

/-- Expected number of ARQ transmission attempts $\mathbb{E}[X]$ per packet, where the number
of failed attempts prior to the first success follows `ProbabilityTheory.geometricMeasure`. -/
def expectedArqRounds (ε : ℝ) : ℝ :=
  ∫ n : ℕ, ((n : ℝ) + 1) ∂(geometricMeasure (arqSuccessParam ε))

/-- For packet error probability $\varepsilon \in [0, 1)$, the expected number of ARQ rounds is
$\mathbb{E}[X] = (1 - \varepsilon)^{-1}$ (Eq. (3)). -/
theorem expectedArqRounds_eq_inv {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    expectedArqRounds ε = (1 - ε)⁻¹ := by
  have hp_val : (arqSuccessParam ε : ℝ) = 1 - ε := coe_arqSuccessParam_of_mem hε0 hε1.le
  have hp_ne : arqSuccessParam ε ≠ 0 := by
    intro hzero
    have : (arqSuccessParam ε : ℝ) = 0 := congrArg Subtype.val hzero
    linarith
  have : IsProbabilityMeasure (geometricMeasure (arqSuccessParam ε)) :=
    isProbabilityMeasure_geometricMeasure
  have hint_id : Integrable (fun n : ℕ ↦ (n : ℝ)) (geometricMeasure (arqSuccessParam ε)) :=
    TauCeti.Probability.integrable_cast_geometricMeasure
  have hint_one : Integrable (fun _ : ℕ ↦ (1 : ℝ)) (geometricMeasure (arqSuccessParam ε)) :=
    integrable_const 1
  unfold expectedArqRounds
  rw [integral_add hint_id hint_one]
  have hmean : ∫ n : ℕ, (n : ℝ) ∂(geometricMeasure (arqSuccessParam ε)) =
      (1 - (arqSuccessParam ε : ℝ)) / (arqSuccessParam ε : ℝ) := by
    have hmap := TauCeti.Probability.integral_id_map_cast_geometricMeasure (p := arqSuccessParam ε)
    change ∫ x : ℝ, id x ∂Measure.map Nat.cast (geometricMeasure (arqSuccessParam ε)) = _ at hmap
    rw [integral_map Measurable.of_discrete.aemeasurable aestronglyMeasurable_id] at hmap
    exact hmap
  rw [hmean, integral_const, probReal_univ, one_smul, hp_val]
  field_simp [show 1 - ε ≠ 0 by linarith]
  ring

/-- Long-term average goodput $\eta(\snr, L, \varepsilon) = R_\varepsilon(\snr, L)(1 - \varepsilon)$
as a function of the target outage probability $\varepsilon$ (Eq. (4)). -/
def idealGoodput (snr : ℝ) (L : ℕ) (ε : ℝ) : ℝ :=
  inverseOutageRate snr L ε * (1 - ε)

/-- Long-term average goodput $R (1 - \varepsilon(\snr, L, R))$ as a function of the transmitted
rate $R \ge 0$. -/
def rateGoodput (snr : ℝ) (L : ℕ) (R : ℝ) : ℝ :=
  R * (1 - outageProb snr L R)

/-- Unfolding lemma for `rateGoodput`. -/
theorem rateGoodput_def (snr : ℝ) (L : ℕ) (R : ℝ) :
    rateGoodput snr L R = R * (1 - outageProb snr L R) := rfl

/-- **Definition 1 (Eq. (5))**:
$\varepsilon^\star \in (0, 1)$ is an optimal packet error probability if it maximizes
`idealGoodput snr L ε` over $\varepsilon \in (0, 1)$. -/
def IsOptimalOutageProb (snr : ℝ) (L : ℕ) (ε_star : ℝ) : Prop :=
  ε_star ∈ Ioo 0 1 ∧ ∀ ε ∈ Ioo 0 1, idealGoodput snr L ε ≤ idealGoodput snr L ε_star

/-- Optimal transmission rate $R^\star \ge 0$ maximizing `rateGoodput snr L R` over $R \ge 0$. -/
def IsOptimalTxRate (snr : ℝ) (L : ℕ) (R_star : ℝ) : Prop :=
  0 ≤ R_star ∧ ∀ R, 0 ≤ R → rateGoodput snr L R ≤ rateGoodput snr L R_star

/-- For $\snr > 0$ and $L \ge 1$, the rate-parametrized goodput is continuous on $\mathbb{R}$. -/
theorem continuous_rateGoodput {snr : ℝ} (hsnr : 0 < snr) {L : ℕ} (hL : 1 ≤ L) :
    Continuous (rateGoodput snr L) := by
  unfold rateGoodput
  exact continuous_id.mul (continuous_const.sub (continuous_outageProb hsnr hL))

/-- For $\snr > 0$ and $L \ge 1$, the goodput at rate $R = 1$ is strictly positive. -/
theorem rateGoodput_pos_at_one {snr : ℝ} (hsnr : 0 < snr) {L : ℕ} (hL : 1 ≤ L) :
    0 < rateGoodput snr L 1 := by
  rw [rateGoodput_def, one_mul]
  have hlt : outageProb snr L 1 < outageProb snr L 2 :=
    strictMonoOn_outageProb hsnr hL (by norm_num) (by norm_num) (by norm_num)
  linarith [outageProb_le_one snr L 2]

/-- For $\snr > 0$ and $L \ge 1$, any optimal transmission rate achieves strictly positive
goodput. -/
theorem rateGoodput_pos_of_isOptimalTxRate {snr R_star : ℝ} (hsnr : 0 < snr) {L : ℕ} (hL : 1 ≤ L)
    (hopt : IsOptimalTxRate snr L R_star) : 0 < rateGoodput snr L R_star :=
  lt_of_lt_of_le (rateGoodput_pos_at_one hsnr hL) (hopt.2 1 zero_le_one)

/-- For $\snr > 0$ and $L \ge 1$, the goodput vanishes as $R \to \infty$. -/
theorem tendsto_rateGoodput_atTop {snr : ℝ} (hsnr : 0 < snr) {L : ℕ} (hL : 1 ≤ L) :
    Tendsto (rateGoodput snr L) atTop (𝓝 0) := by
  set c : ℝ := Real.log 2 / snr
  have hc : 0 < c := div_pos (Real.log_pos one_lt_two) hsnr
  have hupper : Tendsto (fun R : ℝ ↦ (L : ℝ) * (4 / (c ^ 2 * R))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ ↦ ((L : ℝ) * (4 / c ^ 2)) * R⁻¹) atTop (𝓝 0) := by
      have h0 := tendsto_inv_atTop_zero.const_mul ((L : ℝ) * (4 / c ^ 2))
      rwa [mul_zero] at h0
    refine h1.congr fun R ↦ ?_
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [rateGoodput_def]
    exact mul_nonneg hR (by linarith [outageProb_le_one snr L R])
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have htail := one_sub_outageProb_le hsnr hL hR.le
    have h2pow : R * Real.log 2 ≤ (2 : ℝ) ^ R - 1 := by
      rw [Real.rpow_def_of_pos zero_lt_two]
      have := Real.add_one_le_exp (Real.log 2 * R)
      linarith [mul_comm R (Real.log 2)]
    have hexp_arg : -((2 : ℝ) ^ R - 1) / snr ≤ -(c * R) := by
      have hdiv : -(c * R) = -(R * Real.log 2) / snr := by simp only [c]; ring
      rw [hdiv]
      exact div_le_div_of_nonneg_right (by linarith) hsnr.le
    have hexp_le : Real.exp (-((2 : ℝ) ^ R - 1) / snr) ≤ Real.exp (-(c * R)) :=
      Real.exp_le_exp.2 hexp_arg
    have hsq : (c * R / 2) ^ 2 ≤ Real.exp (c * R) := by
      have h1 : c * R / 2 ≤ Real.exp (c * R / 2) := by
        linarith [Real.add_one_le_exp (c * R / 2)]
      calc (c * R / 2) ^ 2 ≤ (Real.exp (c * R / 2)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1 2
        _ = Real.exp (2 * (c * R / 2)) := (Real.exp_nat_mul _ 2).symm
        _ = Real.exp (c * R) := by ring_nf
    have hRexp : R * Real.exp (-(c * R)) ≤ 4 / (c ^ 2 * R) := by
      rw [Real.exp_neg, le_div_iff₀ (mul_pos (sq_pos_of_pos hc) hR)]
      have hmul : R * (Real.exp (c * R))⁻¹ * (c ^ 2 * R) =
          4 * ((c * R / 2) ^ 2 * (Real.exp (c * R))⁻¹) := by ring
      rw [hmul]
      have hle1 : (c * R / 2) ^ 2 * (Real.exp (c * R))⁻¹ ≤ 1 := by
        rw [mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
        exact hsq
      linarith
    calc rateGoodput snr L R = R * (1 - outageProb snr L R) := rfl
      _ ≤ R * ((L : ℝ) * Real.exp (-((2 : ℝ) ^ R - 1) / snr)) :=
          mul_le_mul_of_nonneg_left htail hR.le
      _ ≤ R * ((L : ℝ) * Real.exp (-(c * R))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg L)) hR.le
      _ = (L : ℝ) * (R * Real.exp (-(c * R))) := by ring
      _ ≤ (L : ℝ) * (4 / (c ^ 2 * R)) := mul_le_mul_of_nonneg_left hRexp (Nat.cast_nonneg L)

/-- For every $\snr > 0$ and diversity order $L \ge 1$, there exists a goodput-maximizing
transmission rate $R^\star \ge 0$. -/
theorem exists_isOptimalTxRate {snr : ℝ} (hsnr : 0 < snr) {L : ℕ} (hL : 1 ≤ L) :
    ∃ R_star : ℝ, IsOptimalTxRate snr L R_star := by
  have hpos1 : 0 < rateGoodput snr L 1 := rateGoodput_pos_at_one hsnr hL
  have hev := (tendsto_order.1 (tendsto_rateGoodput_atTop hsnr hL)).2 (rateGoodput snr L 1) hpos1
  rw [eventually_atTop] at hev
  obtain ⟨B, hB⟩ := hev
  set M_bound : ℝ := max 1 B
  have h1le : 1 ≤ M_bound := le_max_left 1 B
  have hBle : B ≤ M_bound := le_max_right 1 B
  have hne : (Icc (0 : ℝ) M_bound).Nonempty := nonempty_Icc.2 (by linarith)
  obtain ⟨R_star, hR_mem, hR_max⟩ :=
    isCompact_Icc.exists_isMaxOn hne (continuous_rateGoodput hsnr hL).continuousOn
  refine ⟨R_star, hR_mem.1, fun R hR ↦ ?_⟩
  rcases le_or_gt R M_bound with hle | hgt
  · exact hR_max ⟨hR, hle⟩
  · have hlt1 : rateGoodput snr L R < rateGoodput snr L 1 := hB R (le_trans hBle hgt.le)
    have h1_le_star : rateGoodput snr L 1 ≤ rateGoodput snr L R_star :=
      hR_max ⟨zero_le_one, h1le⟩
    linarith

/-! ### Exact closed-form optimal reliability for $L = 1$ (repaired Eq. (6)) -/

/-- Exact optimal packet error probability for $L = 1$ (Eq. (6), repaired):
$\varepsilon^\star(\snr, 1) = 1 - \exp((W_0(\snr) - \snr)/(\snr \cdot W_0(\snr)))$. -/
def optimalOutageProbOne (snr : ℝ) : ℝ :=
  1 - Real.exp ((Real.lambertW snr - snr) / (snr * Real.lambertW snr))

/-- Unfolding lemma for `optimalOutageProbOne`. -/
theorem optimalOutageProbOne_def (snr : ℝ) :
    optimalOutageProbOne snr =
      1 - Real.exp ((Real.lambertW snr - snr) / (snr * Real.lambertW snr)) := rfl

/-- For every $\snr > 0$, $\varepsilon^\star(\snr, 1) \in (0, 1 - e^{-1})$. -/
theorem optimalOutageProbOne_mem_Ioo_exp {snr : ℝ} (hsnr : 0 < snr) :
    optimalOutageProbOne snr ∈ Ioo 0 (1 - Real.exp (-1)) := by
  set w : ℝ := Real.lambertW snr
  have hw : 0 < w := Real.lambertW_pos hsnr
  have hw_eq : w * Real.exp w = snr :=
    Real.lambertW_mul_exp (by linarith [Real.exp_pos (-1)])
  have hexp_gt_one : 1 < Real.exp w := Real.one_lt_exp_iff.2 hw
  have hw_lt_snr : w < snr := by nlinarith
  have hnum_neg : w - snr < 0 := by linarith
  have hden_pos : 0 < snr * w := mul_pos hsnr hw
  have hexp_lt_one : Real.exp ((w - snr) / (snr * w)) < 1 :=
    Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos hnum_neg hden_pos)
  have hneg_w : 1 - w < Real.exp (-w) := by
    have := Real.add_one_lt_exp (neg_ne_zero.2 hw.ne')
    linarith
  have hexp_lt_snr_add_one : Real.exp w < snr + 1 := by
    have hmul : (1 - w) * Real.exp w < Real.exp (-w) * Real.exp w :=
      mul_lt_mul_of_pos_right hneg_w (Real.exp_pos w)
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    linarith [show (1 - w) * Real.exp w = Real.exp w - w * Real.exp w by ring]
  have hsnr_lt_mul : snr < w * (snr + 1) := by
    calc snr = w * Real.exp w := hw_eq.symm
      _ < w * (snr + 1) := mul_lt_mul_of_pos_left hexp_lt_snr_add_one hw
  have hgt_neg_one : -1 < (w - snr) / (snr * w) := by
    rw [lt_div_iff₀ hden_pos]
    nlinarith
  rw [optimalOutageProbOne_def]
  exact ⟨by linarith, by linarith [Real.exp_lt_exp.2 hgt_neg_one]⟩

/-- For every $\snr > 0$, $\varepsilon^\star(\snr, 1) \in (0, 1)$. -/
theorem optimalOutageProbOne_mem_Ioo {snr : ℝ} (hsnr : 0 < snr) :
    optimalOutageProbOne snr ∈ Ioo 0 1 := by
  have h := optimalOutageProbOne_mem_Ioo_exp hsnr
  have hexp : 0 < Real.exp (-1) := Real.exp_pos _
  exact ⟨h.1, by linarith [h.2]⟩

/-- Auxiliary $s$-parametrized objective $g(s) = s \ln(1 - \snr \ln s)$ on $(0, 1)$. -/
private def auxIdealObjOne (snr s : ℝ) : ℝ :=
  s * Real.log (1 - snr * Real.log s)

private lemma hasDerivAt_auxIdealObjOne {snr s : ℝ} (hsnr : 0 < snr) (hs0 : 0 < s) (hs1 : s < 1) :
    HasDerivAt (auxIdealObjOne snr)
      (Real.log (1 - snr * Real.log s) - snr / (1 - snr * Real.log s)) s := by
  have hlog_neg : Real.log s < 0 := Real.log_neg hs0 hs1
  have hu_pos : 0 < 1 - snr * Real.log s := by nlinarith
  have hd_inner : HasDerivAt (fun t : ℝ ↦ 1 - snr * Real.log t) (-snr * s⁻¹) s := by
    have hd := ((Real.hasDerivAt_log hs0.ne').const_mul snr).const_sub 1
    convert hd using 1
    ring
  have hd_log : HasDerivAt (fun t : ℝ ↦ Real.log (1 - snr * Real.log t))
      ((-snr * s⁻¹) / (1 - snr * Real.log s)) s :=
    hd_inner.log hu_pos.ne'
  have hmul : HasDerivAt (auxIdealObjOne snr)
      (1 * Real.log (1 - snr * Real.log s) + s * ((-snr * s⁻¹) / (1 - snr * Real.log s))) s :=
    (hasDerivAt_id s).mul hd_log
  convert hmul using 1
  field_simp [hs0.ne', hu_pos.ne']
  ring

private lemma continuousOn_auxIdealObjOne {snr : ℝ} (hsnr : 0 < snr) :
    ContinuousOn (auxIdealObjOne snr) (Ioo 0 1) := by
  intro s hs
  exact (hasDerivAt_auxIdealObjOne hsnr hs.1 hs.2).continuousAt.continuousWithinAt

/-- For every $\snr > 0$, `optimalOutageProbOne snr` is the unique global maximizer of
`idealGoodput snr 1` on $(0, 1)$. -/
theorem isOptimalOutageProb_optimalOutageProbOne {snr : ℝ} (hsnr : 0 < snr) :
    IsOptimalOutageProb snr 1 (optimalOutageProbOne snr) ∧
      ∀ ε ∈ Ioo 0 1, ε ≠ optimalOutageProbOne snr →
        idealGoodput snr 1 ε < idealGoodput snr 1 (optimalOutageProbOne snr) := by
  set ε_star : ℝ := optimalOutageProbOne snr
  have hε_star : ε_star ∈ Ioo 0 1 := optimalOutageProbOne_mem_Ioo hsnr
  set s_star : ℝ := 1 - ε_star
  have hs_star0 : 0 < s_star := by linarith [hε_star.2]
  have hs_star1 : s_star < 1 := by linarith [hε_star.1]
  set w : ℝ := Real.lambertW snr
  have hw : 0 < w := Real.lambertW_pos hsnr
  have hw_eq : w * Real.exp w = snr :=
    Real.lambertW_mul_exp (by linarith [Real.exp_pos (-1)])
  have hs_star_eq : s_star = Real.exp ((w - snr) / (snr * w)) := by
    simp only [s_star, ε_star, optimalOutageProbOne_def, w]
    ring
  have hu_star : 1 - snr * Real.log s_star = Real.exp w := by
    rw [hs_star_eq, Real.log_exp]
    have h1 : 1 - snr * ((w - snr) / (snr * w)) = snr / w := by
      field_simp [hsnr.ne', hw.ne']
      ring
    rw [h1, ← hw_eq, mul_div_cancel_left₀ _ hw.ne']
  have hgoodput_eq : ∀ ε ∈ Ioo 0 1,
      idealGoodput snr 1 ε = (Real.log 2)⁻¹ * auxIdealObjOne snr (1 - ε) := by
    intro ε hε
    rw [idealGoodput, inverseOutageRate_one_eq hsnr hε.1.le hε.2, inverseOutageRateOne_def,
      Real.logb, auxIdealObjOne]
    ring
  have hlog2_pos : 0 < (Real.log 2)⁻¹ := inv_pos.2 (Real.log_pos one_lt_two)
  have hstrict : ∀ s ∈ Ioo 0 1, s ≠ s_star → auxIdealObjOne snr s < auxIdealObjOne snr s_star := by
    intro s hs hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmono : StrictMonoOn (auxIdealObjOne snr) (Icc s s_star) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc s s_star)
          ((continuousOn_auxIdealObjOne hsnr).mono (Icc_subset_Ioo hs.1 hs_star1)) fun t ht ↦ ?_
        rw [interior_Icc] at ht
        have ht0 : 0 < t := lt_trans hs.1 ht.1
        have ht1 : t < 1 := lt_trans ht.2 hs_star1
        rw [(hasDerivAt_auxIdealObjOne hsnr ht0 ht1).deriv]
        have hlogt : Real.log t < Real.log s_star := Real.log_lt_log ht0 ht.2
        have hu_gt : Real.exp w < 1 - snr * Real.log t := by
          rw [← hu_star]
          nlinarith
        have hlog_u : w < Real.log (1 - snr * Real.log t) := by
          rw [← Real.log_exp w]
          exact Real.log_lt_log (Real.exp_pos w) hu_gt
        have hdiv_u : snr / (1 - snr * Real.log t) < w := by
          calc snr / (1 - snr * Real.log t) < snr / Real.exp w :=
                div_lt_div_of_pos_left hsnr (Real.exp_pos w) hu_gt
            _ = (w * Real.exp w) / Real.exp w := by rw [hw_eq]
            _ = w := mul_div_cancel_right₀ w (Real.exp_pos w).ne'
        linarith
      exact hmono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
    · have hanti : StrictAntiOn (auxIdealObjOne snr) (Icc s_star s) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc s_star s)
          ((continuousOn_auxIdealObjOne hsnr).mono (Icc_subset_Ioo hs_star0 hs.2)) fun t ht ↦ ?_
        rw [interior_Icc] at ht
        have ht0 : 0 < t := lt_trans hs_star0 ht.1
        have ht1 : t < 1 := lt_trans ht.2 hs.2
        rw [(hasDerivAt_auxIdealObjOne hsnr ht0 ht1).deriv]
        have hlogt : Real.log s_star < Real.log t := Real.log_lt_log hs_star0 ht.1
        have hu_pos : 0 < 1 - snr * Real.log t := by
          have : Real.log t < 0 := Real.log_neg ht0 ht1
          nlinarith
        have hu_lt : 1 - snr * Real.log t < Real.exp w := by
          rw [← hu_star]
          nlinarith
        have hlog_u : Real.log (1 - snr * Real.log t) < w := by
          rw [← Real.log_exp w]
          exact Real.log_lt_log hu_pos hu_lt
        have hdiv_u : w < snr / (1 - snr * Real.log t) := by
          calc w = (w * Real.exp w) / Real.exp w :=
                (mul_div_cancel_right₀ w (Real.exp_pos w).ne').symm
            _ = snr / Real.exp w := by rw [hw_eq]
            _ < snr / (1 - snr * Real.log t) := div_lt_div_of_pos_left hsnr hu_pos hu_lt
        linarith
      exact hanti ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt
  refine ⟨⟨hε_star, fun ε hε ↦ ?_⟩, fun ε hε hne ↦ ?_⟩
  · by_cases heq : ε = ε_star
    · rw [heq]
    · rw [hgoodput_eq ε hε, hgoodput_eq ε_star hε_star]
      have hs : 1 - ε ∈ Ioo 0 1 := ⟨by linarith [hε.2], by linarith [hε.1]⟩
      have hs_ne : 1 - ε ≠ s_star := fun h ↦ heq (by linarith)
      exact mul_le_mul_of_nonneg_left (hstrict (1 - ε) hs hs_ne).le hlog2_pos.le
  · rw [hgoodput_eq ε hε, hgoodput_eq ε_star hε_star]
    have hs : 1 - ε ∈ Ioo 0 1 := ⟨by linarith [hε.2], by linarith [hε.1]⟩
    have hs_ne : 1 - ε ≠ s_star := fun h ↦ hne (by linarith)
    exact mul_lt_mul_of_pos_left (hstrict (1 - ε) hs hs_ne) hlog2_pos

/-- Low-SNR asymptotic limit: $\lim_{\snr \to 0^+} \varepsilon^\star(\snr, 1) = 1 - e^{-1}$. -/
theorem tendsto_optimalOutageProbOne_nhdsGT_zero :
    Tendsto optimalOutageProbOne (𝓝[>] 0) (𝓝 (1 - Real.exp (-1))) := by
  have hexp_lim : Tendsto
      (fun snr : ℝ ↦ (Real.lambertW snr - snr) / (snr * Real.lambertW snr))
      (𝓝[>] 0) (𝓝 (-1)) := by
    have hw_cont : ContinuousAt Real.lambertW 0 :=
      Real.continuousAt_lambertW (by linarith [Real.exp_pos (-1)])
    have hw_lim : Tendsto Real.lambertW (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.lambertW_zero] using hw_cont.tendsto.mono_left nhdsWithin_le_nhds
    have hupper : Tendsto (fun snr : ℝ ↦ -(Real.exp (Real.lambertW snr))⁻¹) (𝓝[>] 0) (𝓝 (-1)) := by
      have h1 : Tendsto (fun snr : ℝ ↦ Real.exp (Real.lambertW snr)) (𝓝[>] 0) (𝓝 (Real.exp 0)) :=
        (Real.continuous_exp.tendsto 0).comp hw_lim
      rw [Real.exp_zero] at h1
      simpa using (h1.inv₀ one_ne_zero).neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with snr (hsnr : 0 < snr)
      have h := optimalOutageProbOne_mem_Ioo_exp hsnr
      rw [optimalOutageProbOne_def] at h
      exact (Real.exp_lt_exp.1 (by linarith [h.2])).le
    · filter_upwards [self_mem_nhdsWithin] with snr (hsnr : 0 < snr)
      set w : ℝ := Real.lambertW snr
      have hw : 0 < w := Real.lambertW_pos hsnr
      have hw_eq : w * Real.exp w = snr :=
        Real.lambertW_mul_exp (by linarith [Real.exp_pos (-1)])
      have hexp_ge : 1 + w ≤ Real.exp w := by linarith [Real.add_one_le_exp w]
      have hsnr_ge : w + w ^ 2 ≤ snr := by nlinarith
      have hdiv_le : (w - snr) / (snr * w) ≤ -w / snr := by
        rw [div_le_div_iff₀ (mul_pos hsnr hw) hsnr]
        nlinarith
      have h_eq : -w / snr = -(Real.exp w)⁻¹ := by
        rw [← hw_eq]
        have hw_ne : w ≠ 0 := hw.ne'
        have he_ne : Real.exp w ≠ 0 := (Real.exp_pos w).ne'
        field_simp [hw_ne, he_ne]
      linarith
  have hcomp : Tendsto
      (fun snr : ℝ ↦ 1 - Real.exp ((Real.lambertW snr - snr) / (snr * Real.lambertW snr)))
      (𝓝[>] 0) (𝓝 (1 - Real.exp (-1))) :=
    tendsto_const_nhds.sub ((Real.continuous_exp.tendsto (-1)).comp hexp_lim)
  exact hcomp.congr fun snr ↦ (optimalOutageProbOne_def snr).symm

/-! ### Remark 1: Instantaneous CSIT step-function outage and goodput (Eqs. (7a)–(7b)) -/

/-- Step-function packet error probability when instantaneous channel state information is
available at the transmitter (Remark 1, Eqs. (7a)–(7b)). -/
def csitOutageProb (snr hSq R : ℝ) : ℝ :=
  if R < Real.logb 2 (1 + snr * hSq) then 0 else 1

/-- Goodput $R (1 - \varepsilon_{\mathrm{CSIT}}(R))$ with instantaneous CSIT (`Remark 1`). -/
def csitGoodput (snr hSq R : ℝ) : ℝ :=
  R * (1 - csitOutageProb snr hSq R)

theorem csitGoodput_of_lt {snr hSq R : ℝ} (hR : R < Real.logb 2 (1 + snr * hSq)) :
    csitGoodput snr hSq R = R := by
  simp [csitGoodput, csitOutageProb, hR]

theorem csitGoodput_of_ge {snr hSq R : ℝ} (hR : Real.logb 2 (1 + snr * hSq) ≤ R) :
    csitGoodput snr hSq R = 0 := by
  simp [csitGoodput, csitOutageProb, not_lt.2 hR]

end Papers.arxiv_0904_0226
