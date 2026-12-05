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
public import Papers.arxiv_0904_0226.ChannelModel
public import TauCeti.Probability.Distributions.Laplace.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Finite Codeword Block-Length, CRC Error Detection, and Delay-Constrained ARQ

Formalizes Sections IV-A, IV-B, and IV-C of Peng Wu and Nihar Jindal,
*Coding versus ARQ in Fading Channels: How reliable should the PHY be?* (`arXiv:0904.0226v2`):

* **Section IV-A**: The finite-blocklength information-spectrum mutual information random variable
  (Eq. (16)) with i.i.d. Rayleigh fading gains `expMeasure 1` and i.i.d. zero-mean variance-$2$
  Laplace variables `laplaceMeasure 0 1`, and its conditional Gaussian approximation
  (Eqs. (17)–(18)) averaged over the fading realizations.
* **Section IV-B**: CRC parity-check overhead goodput
  $\eta_{\mathrm{CRC}}(\varepsilon, k) = (R_\varepsilon - k/n)(1 - \varepsilon)$ (Eq. (20))
  subject to the undetected-error constraint $\varepsilon \cdot 2^{-k} \le p$ (Eq. (21)), and proof
  that for any fixed $\varepsilon \in (0, 1)$ and $p > 0$, the optimal parity-bit count is
  $k^\star(\varepsilon) = \max(0, \lceil -\log_2(p/\varepsilon)\rceil)$.
* **Section IV-C**: Truncated ARQ with at most $d$ transmission rounds per packet, discarded packet
  probability $\varepsilon^d \le q$, renewal-reward invariance of the goodput
  $R_\varepsilon (1 - \varepsilon^d) / \sum_{i=0}^{d-1} \varepsilon^i =
  R_\varepsilon(1 - \varepsilon)$ (Footnote 5), and characterization of the delay-constrained
  optimal error probability $\min(\varepsilon^\star, q^{1/d})$.

## Main declarations

* `Papers.«arxiv-0904.0226».finiteBlockInfo` and
  `Papers.«arxiv-0904.0226».finiteBlockOutageProb`: finite-blocklength information-spectrum
  outage probability (Eq. (16)).
* `Papers.«arxiv-0904.0226».condGaussianMean`, `Papers.«arxiv-0904.0226».condGaussianVar`, and
  `Papers.«arxiv-0904.0226».finiteBlockGaussApproxOutage`: conditional Gaussian approximation
  (Eqs. (17)–(18)).
* `Papers.«arxiv-0904.0226».crcGoodput`, `Papers.«arxiv-0904.0226».optimalCrcBits`, and
  `Papers.«arxiv-0904.0226».optimalCrcBits_isMax`: exact CRC parity-bit optimization
  (Eqs. (20)–(21)).
* `Papers.«arxiv-0904.0226».discardedProb`, `Papers.«arxiv-0904.0226».truncatedExpectedRounds`,
  `Papers.«arxiv-0904.0226».truncatedGoodput_eq_idealGoodput`, and
  `Papers.«arxiv-0904.0226».delay_constrained_unimodal_max`: delay-constrained ARQ invariance and
  constrained optimization (Section IV-C, Footnote 5).

## Source correspondence

* `draft_reliability_rev.tex`:
  - Section IV-A, Eqs. (16)–(18): `finiteBlockInfo`, `finiteBlockOutageProb`, `condGaussianMean`,
    `condGaussianVar`, `finiteBlockGaussApproxOutage`.
  - Section IV-B, Eqs. (20)–(21): `crcGoodput`, `optimalCrcBits`, `optimalCrcBits_feasible`,
    `optimalCrcBits_isMax`.
  - Section IV-C, Footnote 5, $\varepsilon \le q^{1/d}$: `discardedProb`,
    `truncatedExpectedRounds`, `truncatedGoodput_eq_idealGoodput`,
    `delay_constrained_unimodal_max`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_0904_0226

/-! ### Section IV-A: Finite codeword block-length information spectrum -/

/-- Joint probability measure of the i.i.d. zero-mean, variance-$2$ Laplace noise variables
$\omega_{i,j}$ (`TauCeti.Probability.laplaceMeasure 0 1`) across $L$ blocks of $m = n/L$ symbols
each (Eq. (16)). -/
def finiteBlockLaplaceLaw (L m : ℕ) : Measure (Fin L → Fin m → ℝ) :=
  Measure.pi fun _ : Fin L ↦ Measure.pi fun _ : Fin m ↦ TauCeti.Probability.laplaceMeasure 0 1

instance instIsProbabilityMeasureFiniteBlockLaplaceLaw (L m : ℕ) :
    IsProbabilityMeasure (finiteBlockLaplaceLaw L m) := by
  have : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure zero_lt_one 0
  have : ∀ _ : Fin L, IsProbabilityMeasure (Measure.pi fun _ : Fin m ↦
      TauCeti.Probability.laplaceMeasure 0 1) := fun _ ↦ inferInstance
  rw [finiteBlockLaplaceLaw]
  infer_instance

/-- Finite-blocklength information-spectrum mutual information random variable (in nats/symbol)
for codeword length $n = L \cdot m$ (Eq. (16)). -/
def finiteBlockInfo (snr : ℝ) (L m : ℕ) (h : Fin L → ℝ) (w : Fin L → Fin m → ℝ) : ℝ :=
  (∑ i : Fin L, Real.log (1 + h i * snr)) / (L : ℝ) +
    (∑ i : Fin L, Real.sqrt ((h i * snr) / (1 + h i * snr)) * ∑ j : Fin m, w i j) /
      ((L * m : ℕ) : ℝ)

@[fun_prop]
theorem measurable_finiteBlockInfo (snr : ℝ) (L m : ℕ) :
    Measurable (fun p : (Fin L → ℝ) × (Fin L → Fin m → ℝ) ↦ finiteBlockInfo snr L m p.1 p.2) := by
  unfold finiteBlockInfo
  fun_prop

/-- Finite-blocklength information-spectrum outage probability $\varepsilon(n, \snr, L, R)$
(in nats/symbol, for $n = L \cdot m$) (Eq. (16)). -/
def finiteBlockOutageProb (snr : ℝ) (L m : ℕ) (R : ℝ) : ℝ :=
  ((rayleighBlockPowerLaw L).prod (finiteBlockLaplaceLaw L m)).real
    {p | finiteBlockInfo snr L m p.1 p.2 ≤ R}

theorem finiteBlockOutageProb_nonneg (snr : ℝ) (L m : ℕ) (R : ℝ) :
    0 ≤ finiteBlockOutageProb snr L m R :=
  measureReal_nonneg

theorem finiteBlockOutageProb_le_one (snr : ℝ) (L m : ℕ) (R : ℝ) :
    finiteBlockOutageProb snr L m R ≤ 1 := by
  rw [finiteBlockOutageProb, measureReal_def]
  exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one

theorem finiteBlockOutageProb_mono_rate (snr : ℝ) (L m : ℕ) :
    Monotone (finiteBlockOutageProb snr L m) := by
  intro R₁ R₂ hR
  exact measureReal_mono fun p hp ↦ le_trans hp hR

/-- Conditional mean $\frac{1}{L}\sum_{i=1}^L \log(1 + |h_i|^2 \snr)$ (in nats/symbol) in the
Gaussian approximation (Eq. (17)). -/
def condGaussianMean (snr : ℝ) {L : ℕ} (h : Fin L → ℝ) : ℝ :=
  (∑ i : Fin L, Real.log (1 + h i * snr)) / (L : ℝ)

/-- Conditional variance $\frac{1}{L}\sum_{i=1}^L \frac{2 |h_i|^2 \snr}{n(1 + |h_i|^2 \snr)}$
in the Gaussian approximation (Eq. (17)). -/
def condGaussianVar (snr : ℝ) (n : ℕ) {L : ℕ} (h : Fin L → ℝ) : ℝ :=
  (∑ i : Fin L, (2 * h i * snr) / ((n : ℝ) * (1 + h i * snr))) / (L : ℝ)

/-- Conditional Gaussian approximation to the finite-blocklength outage probability (Eq. (18)):
$\mathbb{E}_{|h_1|^2,\dots,|h_L|^2}[Q((m(h) - R)/\sqrt{v(h)})]$. -/
def finiteBlockGaussApproxOutage (snr : ℝ) (L n : ℕ) (R : ℝ) : ℝ :=
  ∫ h, gaussianQ ((condGaussianMean snr h - R) / Real.sqrt (condGaussianVar snr n h))
    ∂(rayleighBlockPowerLaw L)

@[fun_prop]
private lemma measurable_condGaussianIntegrand (snr : ℝ) (L n : ℕ) (R : ℝ) :
    Measurable (fun h : Fin L → ℝ ↦
      gaussianQ ((condGaussianMean snr h - R) / Real.sqrt (condGaussianVar snr n h))) := by
  refine continuous_gaussianQ.measurable.comp ?_
  unfold condGaussianMean condGaussianVar
  fun_prop

theorem integrable_condGaussianIntegrand (snr : ℝ) (L n : ℕ) (R : ℝ) :
    Integrable (fun h : Fin L → ℝ ↦
      gaussianQ ((condGaussianMean snr h - R) / Real.sqrt (condGaussianVar snr n h)))
      (rayleighBlockPowerLaw L) := by
  refine Integrable.of_bound (measurable_condGaussianIntegrand snr L n R).aestronglyMeasurable 1 ?_
  refine ae_of_all _ fun h ↦ ?_
  rw [Real.norm_of_nonneg (gaussianQ_nonneg _)]
  exact (gaussianQ_lt_one _).le

theorem finiteBlockGaussApproxOutage_nonneg (snr : ℝ) (L n : ℕ) (R : ℝ) :
    0 ≤ finiteBlockGaussApproxOutage snr L n R :=
  integral_nonneg fun _ ↦ gaussianQ_nonneg _

theorem finiteBlockGaussApproxOutage_le_one (snr : ℝ) (L n : ℕ) (R : ℝ) :
    finiteBlockGaussApproxOutage snr L n R ≤ 1 := by
  unfold finiteBlockGaussApproxOutage
  have hle : ∫ h, gaussianQ ((condGaussianMean snr h - R) / Real.sqrt (condGaussianVar snr n h))
      ∂(rayleighBlockPowerLaw L) ≤ ∫ _ : Fin L → ℝ, (1 : ℝ) ∂(rayleighBlockPowerLaw L) :=
    integral_mono (integrable_condGaussianIntegrand snr L n R) (integrable_const 1)
      fun h ↦ (gaussianQ_lt_one _).le
  simpa using hle

theorem finiteBlockGaussApproxOutage_mono_rate {snr : ℝ} {L n : ℕ} (hL : 1 ≤ L) (hn : 1 ≤ n)
    (hsnr : 0 < snr) : Monotone (finiteBlockGaussApproxOutage snr L n) := by
  intro R₁ R₂ hR
  refine integral_mono_ae (integrable_condGaussianIntegrand snr L n R₁)
    (integrable_condGaussianIntegrand snr L n R₂) ?_
  filter_upwards [ae_pos_rayleighBlockPowerLaw L] with h hh
  have hvar_pos : 0 < condGaussianVar snr n h := by
    unfold condGaussianVar
    have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    have : Nonempty (Fin L) := ⟨⟨0, by omega⟩⟩
    refine div_pos (Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty) hLpos
    have hgi : 0 < h i := hh i
    exact div_pos (by positivity) (mul_pos hnpos (by nlinarith))
  refine antitone_gaussianQ ?_
  exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_pos.2 hvar_pos).le

/-! ### Section IV-B: Non-ideal error detection (CRC overhead optimization, Eqs. (20)–(21)) -/

/-- Effective goodput $(R_\varepsilon - k/n)(1 - \varepsilon)$ after accounting for $k$ CRC parity
check bits in a codeword of $n$ channel symbols (Eq. (20)). -/
def crcGoodput (R_eps : ℝ) (k n : ℕ) (ε : ℝ) : ℝ :=
  (R_eps - (k : ℝ) / (n : ℝ)) * (1 - ε)

/-- Undetected error probability constraint $\varepsilon \cdot 2^{-k} \le p$ (Eq. (21)). -/
def SatisfiesUndetectedErrorConstraint (ε p : ℝ) (k : ℕ) : Prop :=
  ε * (2 : ℝ) ^ (-(k : ℤ)) ≤ p

/-- Optimal number of CRC parity bits
$k^\star(\varepsilon) = \max(0, \lceil -\log_2(p/\varepsilon)\rceil)$ (Section IV-B, following
Eq. (21)) for target undetected error probability $p > 0$ and packet error probability
$\varepsilon \in (0, 1)$. -/
def optimalCrcBits (p ε : ℝ) : ℕ :=
  Int.toNat ⌈-Real.logb 2 (p / ε)⌉

/-- `optimalCrcBits p ε` satisfies the undetected error probability constraint
$\varepsilon \cdot 2^{-k} \le p$ whenever $0 < p$ and $0 < \varepsilon < 1$. -/
theorem optimalCrcBits_feasible {p ε : ℝ} (hp : 0 < p) (hε0 : 0 < ε) :
    SatisfiesUndetectedErrorConstraint ε p (optimalCrcBits p ε) := by
  unfold SatisfiesUndetectedErrorConstraint optimalCrcBits
  have hceil : -Real.logb 2 (p / ε) ≤ (Int.toNat ⌈-Real.logb 2 (p / ε)⌉ : ℝ) := by
    calc -Real.logb 2 (p / ε) ≤ (⌈-Real.logb 2 (p / ε)⌉ : ℝ) := Int.le_ceil _
      _ ≤ (Int.toNat ⌈-Real.logb 2 (p / ε)⌉ : ℝ) := by exact_mod_cast Int.self_le_toNat _
  have hlog : Real.logb 2 (ε / p) ≤ (Int.toNat ⌈-Real.logb 2 (p / ε)⌉ : ℝ) := by
    have hinv : Real.logb 2 (ε / p) = -Real.logb 2 (p / ε) := by
      rw [← inv_div p ε, Real.logb_inv]
    linarith
  have hpow : ε / p ≤ (2 : ℝ) ^ ((Int.toNat ⌈-Real.logb 2 (p / ε)⌉ : ℤ) : ℝ) := by
    rw [← Real.logb_le_iff_le_rpow one_lt_two (div_pos hε0 hp)]
    exact_mod_cast hlog
  rw [Real.rpow_intCast] at hpow
  rw [zpow_neg, mul_inv_le_iff₀ (zpow_pos zero_lt_two _)]
  have := (div_le_iff₀ hp).1 hpow
  linarith [mul_comm p ((2 : ℝ) ^ (Int.toNat ⌈-Real.logb 2 (p / ε)⌉ : ℤ))]

/-- For any fixed $\varepsilon \in (0, 1)$, $0 < p$, and $1 \le n$, `optimalCrcBits p ε` maximizes
the CRC goodput `crcGoodput R_eps k n ε` over all $k \in \mathbb{N}$ satisfying
$\varepsilon \cdot 2^{-k} \le p$. -/
theorem optimalCrcBits_isMax {R_eps p ε : ℝ} (hp : 0 < p) (hε0 : 0 < ε) (hε1 : ε < 1)
    {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk : SatisfiesUndetectedErrorConstraint ε p k) :
    crcGoodput R_eps k n ε ≤ crcGoodput R_eps (optimalCrcBits p ε) n ε := by
  have hk_ge : optimalCrcBits p ε ≤ k := by
    unfold optimalCrcBits
    have hpow : ε / p ≤ (2 : ℝ) ^ (k : ℝ) := by
      rw [div_le_iff₀ hp, Real.rpow_natCast]
      have hk' := hk
      unfold SatisfiesUndetectedErrorConstraint at hk'
      rw [zpow_neg, zpow_natCast, mul_inv_le_iff₀ (pow_pos zero_lt_two _)] at hk'
      linarith [mul_comm p ((2 : ℝ) ^ k)]
    have hlog : Real.logb 2 (ε / p) ≤ (k : ℝ) :=
      (Real.logb_le_iff_le_rpow one_lt_two (div_pos hε0 hp)).2 hpow
    have hinv : Real.logb 2 (ε / p) = -Real.logb 2 (p / ε) := by
      rw [← inv_div p ε, Real.logb_inv]
    have hceil : ⌈-Real.logb 2 (p / ε)⌉ ≤ (k : ℤ) := Int.ceil_le.2 (by exact_mod_cast hinv ▸ hlog)
    exact Int.toNat_le.2 hceil
  unfold crcGoodput
  refine mul_le_mul_of_nonneg_right ?_ (by linarith)
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hdiv : ((optimalCrcBits p ε : ℕ) : ℝ) / (n : ℝ) ≤ (k : ℝ) / (n : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.2 hk_ge) hnpos.le
  linarith

/-! ### Section IV-C: End-to-end delay constraint -/

/-- Discarded packet probability $\varepsilon^d$ when at most $d$ transmission attempts are
allowed (Section IV-C). -/
def discardedProb (ε : ℝ) (d : ℕ) : ℝ :=
  ε ^ d

/-- Expected number of ARQ rounds $\sum_{i=0}^{d-1} \varepsilon^i$ per packet in a truncated ARQ
cycle of at most $d$ attempts (Section IV-C, Footnote 5). -/
def truncatedExpectedRounds (ε : ℝ) (d : ℕ) : ℝ :=
  ∑ i ∈ Finset.range d, ε ^ i

/-- Renewal-reward invariance of goodput under a delay limit $d \ge 1$ (Section IV-C, Footnote 5):
for $\varepsilon \ge 0$ and $d \ge 1$,
$\frac{R_\varepsilon(1 - \varepsilon^d)}{\mathbb{E}[X_d]} = R_\varepsilon(1 - \varepsilon)$. -/
theorem truncatedGoodput_eq_idealGoodput (R_eps : ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) {d : ℕ} (hd : 1 ≤ d) :
    R_eps * (1 - discardedProb ε d) / truncatedExpectedRounds ε d = R_eps * (1 - ε) := by
  unfold discardedProb truncatedExpectedRounds
  have hgeom : (∑ i ∈ Finset.range d, ε ^ i) * (1 - ε) = 1 - ε ^ d :=
    geom_sum_mul_neg ε d
  have hsum_pos : 0 < ∑ i ∈ Finset.range d, ε ^ i := by
    have hmem : 0 ∈ Finset.range d := Finset.mem_range.2 (by omega)
    calc (0 : ℝ) < 1 := zero_lt_one
      _ = ε ^ 0 := (pow_zero ε).symm
      _ ≤ ∑ i ∈ Finset.range d, ε ^ i :=
          Finset.single_le_sum (fun i _ ↦ pow_nonneg hε0 i) hmem
  rw [div_eq_iff hsum_pos.ne']
  calc R_eps * (1 - ε ^ d) = R_eps * ((∑ i ∈ Finset.range d, ε ^ i) * (1 - ε)) := by rw [hgeom]
    _ = R_eps * (1 - ε) * ∑ i ∈ Finset.range d, ε ^ i := by ring

/-- Delay-constrained optimization of a unimodal goodput objective $f(\varepsilon)$ on $[0, 1)$
subject to $\varepsilon^d \le q$ (Section IV-C):
if $f$ is nondecreasing on $[0, \varepsilon^\star]$ and attains its unconstrained maximum at
$\varepsilon^\star \in [0, 1)$, then the maximum over
$\{\varepsilon \in [0, 1) \mid \varepsilon^d \le q\}$ is attained at
$\min(\varepsilon^\star, q^{1/d})$. -/
theorem delay_constrained_unimodal_max {f : ℝ → ℝ} {ε_star q : ℝ} {d : ℕ}
    (hd : 1 ≤ d) (hq0 : 0 < q) (hq1 : q < 1)
    (hstar0 : 0 ≤ ε_star) (hstar1 : ε_star < 1)
    (hmax : ∀ ε ∈ Ico (0 : ℝ) 1, f ε ≤ f ε_star)
    (hmono : MonotoneOn f (Icc 0 ε_star)) :
    let ε_bound : ℝ := q ^ (1 / (d : ℝ))
    let ε_opt : ℝ := min ε_star ε_bound
    ε_opt ∈ Ico (0 : ℝ) 1 ∧ discardedProb ε_opt d ≤ q ∧
      ∀ ε ∈ Ico (0 : ℝ) 1, discardedProb ε d ≤ q → f ε ≤ f ε_opt := by
  intro ε_bound ε_opt
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have hb0 : 0 ≤ ε_bound := Real.rpow_nonneg hq0.le _
  have hb1 : ε_bound < 1 := Real.rpow_lt_one hq0.le hq1 (one_div_pos.2 hdpos)
  have hopt_mem : ε_opt ∈ Ico (0 : ℝ) 1 :=
    ⟨le_min hstar0 hb0, lt_of_le_of_lt (min_le_left _ _) hstar1⟩
  have hopt_disc : discardedProb ε_opt d ≤ q := by
    unfold discardedProb
    calc ε_opt ^ d ≤ ε_bound ^ d := pow_le_pow_left₀ hopt_mem.1 (min_le_right _ _) d
      _ = (q ^ (1 / (d : ℝ))) ^ (d : ℝ) := by rw [Real.rpow_natCast]
      _ = q ^ ((1 / (d : ℝ)) * (d : ℝ)) := (Real.rpow_mul hq0.le _ _).symm
      _ = q := by rw [one_div_mul_cancel hdpos.ne', Real.rpow_one]
  refine ⟨hopt_mem, hopt_disc, fun ε hε hdisc ↦ ?_⟩
  rcases le_or_gt ε_star ε_bound with hle | hgt
  · have heq : ε_opt = ε_star := min_eq_left hle
    rw [heq]
    exact hmax ε hε
  · have heq : ε_opt = ε_bound := min_eq_right hgt.le
    rw [heq]
    have hε_le_b : ε ≤ ε_bound := by
      unfold discardedProb at hdisc
      calc ε = (ε ^ (d : ℝ)) ^ (1 / (d : ℝ)) := by
            rw [← Real.rpow_mul hε.1, mul_one_div_cancel hdpos.ne', Real.rpow_one]
        _ ≤ q ^ (1 / (d : ℝ)) := by
            rw [Real.rpow_natCast]
            exact Real.rpow_le_rpow (pow_nonneg hε.1 d) hdisc (one_div_nonneg.2 hdpos.le)
    exact hmono ⟨hε.1, le_trans hε_le_b hgt.le⟩ ⟨hb0, hgt.le⟩ hε_le_b

end Papers.arxiv_0904_0226
