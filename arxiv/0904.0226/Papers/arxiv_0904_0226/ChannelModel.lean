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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Measure.Real

/-!
# Rayleigh Block-Fading Channel Model and Mutual Information Outage Probability

Formalizes Section II of Peng Wu and Nihar Jindal,
*Coding versus ARQ in Fading Channels: How reliable should the PHY be?* (`arXiv:0904.0226v2`):
the $L$-block i.i.d. Rayleigh fading power law on `Fin L → ℝ` constructed from canonical
unit-rate exponential measures `ProbabilityTheory.expMeasure 1`, the $L$-block average mutual
information, the mutual information outage probability $\varepsilon(\snr, L, R)$ (Eq. (2)),
its exact closed form for $L = 1$, strict monotonicity and continuity in the transmission rate $R$
for all $L \ge 1$, two-sided Erlang-$2$ bounds for $L = 2$, exponential tail upper bound, and the
inverse rate $R_\varepsilon(\snr, L)$.

## Main declarations

* `Papers.«arxiv-0904.0226».rayleighBlockPowerLaw`: i.i.d. unit-exponential fading power measure
  on `Fin L → ℝ`.
* `Papers.«arxiv-0904.0226».blockMutualInfo`: per-block Gaussian mutual information
  $\log_2(1 + \snr \cdot g)$.
* `Papers.«arxiv-0904.0226».avgMutualInfo`: $L$-block average mutual information.
* `Papers.«arxiv-0904.0226».outageProb`: mutual information outage probability
  $\varepsilon(\snr, L, R)$ (Eq. (2)).
* `Papers.«arxiv-0904.0226».outageProb_one_eq`: closed-form single-block outage probability
  $1 - \exp(-(2^R - 1)/\snr)$.
* `Papers.«arxiv-0904.0226».strictMonoOn_outageProb`: strict monotonicity of
  $R \mapsto \varepsilon(\snr, L, R)$ on $[0, \infty)$ for all $\snr > 0$ and $L \ge 1$.
* `Papers.«arxiv-0904.0226».continuous_outageProb`: continuity of
  $R \mapsto \varepsilon(\snr, L, R)$ for all $\snr > 0$ and $L \ge 1$.
* `Papers.«arxiv-0904.0226».one_sub_outageProb_le`: union-bound tail inequality
  $1 - \varepsilon(\snr, L, R) \le L \exp(-(2^R - 1)/\snr)$.
* `Papers.«arxiv-0904.0226».erlangTwo_cdf`: exact cumulative distribution function
  $1 - (1 + u) e^{-u}$ of the sum of two independent unit-exponential random variables.
* `Papers.«arxiv-0904.0226».outageProb_two_le_erlangTwo` and
  `Papers.«arxiv-0904.0226».erlangTwo_le_outageProb_two`: two-sided Erlang-$2$ sandwich bounds
  for $L = 2$.
* `Papers.«arxiv-0904.0226».inverseOutageRateOne` and
  `Papers.«arxiv-0904.0226».inverseOutageRate`: inverse rate $R_\varepsilon(\snr, L)$ as a
  function of target outage probability $\varepsilon \in (0, 1)$.

## Source correspondence

* `draft_reliability_rev.tex`, Section II:
  - Eq. (2): `outageProb`, `outageProb_one_eq`, `outageProb_mono_rate`,
    `strictMonoOn_outageProb`, `continuous_outageProb`.
  - Section III, inverse rate $R_\varepsilon$ for $L = 1$:
    `inverseOutageRateOne`, `inverseOutageRate`, `inverseOutageRate_one_eq`.

## Formalization notes

None in this module (the closed-form $L = 1$ optimizer in Eq. (6) is analyzed in
`IdealARQ.lean`, `Errata.lean`, and `README.md`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_0904_0226

private instance instIsProbabilityMeasureExpOne : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure zero_lt_one

/-! ### Rayleigh block-fading channel and mutual information -/

/-- The joint probability law of the $L$ independent Rayleigh fading channel power gains
$|h_1|^2, \dots, |h_L|^2$, modeled as the $L$-fold product of unit-rate exponential measures
`ProbabilityTheory.expMeasure 1`. -/
def rayleighBlockPowerLaw (L : ℕ) : Measure (Fin L → ℝ) :=
  Measure.pi fun _ : Fin L ↦ expMeasure 1

/-- Unfolding lemma for `rayleighBlockPowerLaw`. -/
theorem rayleighBlockPowerLaw_def (L : ℕ) :
    rayleighBlockPowerLaw L = Measure.pi fun _ : Fin L ↦ expMeasure 1 := rfl

instance instIsProbabilityMeasureRayleighBlockPowerLaw (L : ℕ) :
    IsProbabilityMeasure (rayleighBlockPowerLaw L) := by
  rw [rayleighBlockPowerLaw_def]
  infer_instance

/-- Instantaneous Gaussian mutual information $\log_2(1 + \snr \cdot g)$ (in bits/symbol) on a
single fading block with average signal-to-noise ratio $\snr$ and fading power gain $g$. -/
def blockMutualInfo (snr g : ℝ) : ℝ :=
  Real.logb 2 (1 + snr * g)

/-- Unfolding lemma for `blockMutualInfo`. -/
theorem blockMutualInfo_def (snr g : ℝ) :
    blockMutualInfo snr g = Real.logb 2 (1 + snr * g) := rfl

@[fun_prop]
theorem measurable_blockMutualInfo (snr : ℝ) : Measurable (blockMutualInfo snr) := by
  unfold blockMutualInfo Real.logb
  fun_prop

/-- Average mutual information $\frac{1}{L}\sum_{i=1}^L \log_2(1 + \snr \cdot g_i)$ across $L$
fading blocks (Eq. (2)). -/
def avgMutualInfo (snr : ℝ) {L : ℕ} (g : Fin L → ℝ) : ℝ :=
  (∑ i : Fin L, blockMutualInfo snr (g i)) / (L : ℝ)

/-- Unfolding lemma for `avgMutualInfo`. -/
theorem avgMutualInfo_def (snr : ℝ) {L : ℕ} (g : Fin L → ℝ) :
    avgMutualInfo snr g = (∑ i : Fin L, blockMutualInfo snr (g i)) / (L : ℝ) := rfl

@[fun_prop]
theorem measurable_avgMutualInfo (snr : ℝ) (L : ℕ) :
    Measurable (avgMutualInfo snr (L := L)) := by
  unfold avgMutualInfo
  fun_prop

/-- Mutual information outage probability $\varepsilon(\snr, L, R)$ for transmission at rate $R$
bits/symbol over $L$ i.i.d. Rayleigh fading blocks at average SNR $\snr$ (Eq. (2)). -/
def outageProb (snr : ℝ) (L : ℕ) (R : ℝ) : ℝ :=
  (rayleighBlockPowerLaw L).real {g | avgMutualInfo snr g ≤ R}

/-- Unfolding lemma for `outageProb`. -/
theorem outageProb_def (snr : ℝ) (L : ℕ) (R : ℝ) :
    outageProb snr L R = (rayleighBlockPowerLaw L).real {g | avgMutualInfo snr g ≤ R} := rfl

/-- Outage probability is nonnegative. -/
theorem outageProb_nonneg (snr : ℝ) (L : ℕ) (R : ℝ) : 0 ≤ outageProb snr L R :=
  measureReal_nonneg

/-- Outage probability is at most `1`. -/
theorem outageProb_le_one (snr : ℝ) (L : ℕ) (R : ℝ) : outageProb snr L R ≤ 1 := by
  rw [outageProb_def, measureReal_def]
  exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one

/-- Outage probability is monotonically nondecreasing in the transmission rate $R$. -/
theorem outageProb_mono_rate (snr : ℝ) (L : ℕ) : Monotone (outageProb snr L) := by
  intro R₁ R₂ hR
  exact measureReal_mono fun g hg ↦ le_trans hg hR

/-- Almost surely under `rayleighBlockPowerLaw L`, every block fading power gain is strictly
positive. -/
theorem ae_pos_rayleighBlockPowerLaw (L : ℕ) :
    ∀ᵐ g ∂(rayleighBlockPowerLaw L), ∀ i : Fin L, 0 < g i := by
  rw [ae_all_iff]
  intro i
  have hmp : MeasurePreserving (Function.eval i) (rayleighBlockPowerLaw L) (expMeasure 1) :=
    measurePreserving_eval (fun _ : Fin L ↦ expMeasure 1) i
  have hnull : expMeasure 1 (Ioi (0 : ℝ))ᶜ = 0 :=
    ae_iff.1 (TauCeti.Probability.ae_pos_expMeasure 1)
  have hpre : (Function.eval i) ⁻¹' (Ioi (0 : ℝ))ᶜ = {a : Fin L → ℝ | ¬0 < a i} := rfl
  rw [ae_iff, ← hpre, hmp.measure_preimage measurableSet_Ioi.compl.nullMeasurableSet, hnull]

private lemma measureReal_mono_of_null_sdiff {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {A B : Set α} (hnull : μ (A \ B) = 0) :
    μ.real A ≤ μ.real B := by
  have hsub : A ⊆ B ∪ (A \ B) := fun x hx ↦
    by_cases (fun hB : x ∈ B ↦ Or.inl hB) (fun hB ↦ Or.inr ⟨hx, hB⟩)
  calc μ.real A ≤ μ.real (B ∪ (A \ B)) := measureReal_mono hsub
    _ ≤ μ.real B + μ.real (A \ B) := measureReal_union_le B (A \ B)
    _ = μ.real B := by rw [measureReal_def (s := A \ B), hnull, ENNReal.toReal_zero, add_zero]

/-- For $\snr > 0$ and $L \ge 1$, the outage probability vanishes at every nonpositive rate
$R \le 0$. -/
theorem outageProb_eq_zero_of_le_zero {snr R : ℝ} (hsnr : 0 < snr) {L : ℕ} (hL : 1 ≤ L)
    (hR : R ≤ 0) : outageProb snr L R = 0 := by
  rw [outageProb_def, measureReal_eq_zero_iff]
  refine measure_mono_null (fun g hg ↦ ?_) (ae_iff.1 (ae_pos_rayleighBlockPowerLaw L))
  simp only [mem_ofPred_eq, not_forall, not_lt]
  by_contra! hpos
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  have hsum_pos : 0 < ∑ i : Fin L, blockMutualInfo snr (g i) := by
    have : Nonempty (Fin L) := ⟨⟨0, by omega⟩⟩
    refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
    unfold blockMutualInfo
    exact Real.logb_pos one_lt_two (by nlinarith [hpos i])
  have havg_pos : 0 < avgMutualInfo snr g := div_pos hsum_pos hLpos
  have hg' : avgMutualInfo snr g ≤ R := hg
  linarith

/-! ### Closed-form outage probability for $L = 1$ -/

/-- Exact closed-form mutual information outage probability for single-block transmission
($L = 1$): $\varepsilon(\snr, 1, R) = 1 - \exp(-(2^R - 1)/\snr)$ for $\snr > 0$ and $R \ge 0$. -/
theorem outageProb_one_eq {snr R : ℝ} (hsnr : 0 < snr) (hR : 0 ≤ R) :
    outageProb snr 1 R = 1 - Real.exp (-((2 : ℝ) ^ R - 1) / snr) := by
  have hmp : MeasurePreserving (Function.eval (0 : Fin 1))
      (rayleighBlockPowerLaw 1) (expMeasure 1) :=
    measurePreserving_eval (fun _ : Fin 1 ↦ expMeasure 1) 0
  set u : ℝ := ((2 : ℝ) ^ R - 1) / snr
  have hu : 0 ≤ u := by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ R := Real.one_le_rpow one_le_two hR
    exact div_nonneg (sub_nonneg.2 h2) hsnr.le
  have hae : {g : Fin 1 → ℝ | avgMutualInfo snr g ≤ R} =ᵐ[rayleighBlockPowerLaw 1]
      (Function.eval (0 : Fin 1)) ⁻¹' Iic u := by
    filter_upwards [ae_pos_rayleighBlockPowerLaw 1] with g hg
    have hg0 : 0 < g 0 := hg 0
    have hpos : 0 < 1 + snr * g 0 := by nlinarith
    simp only [avgMutualInfo_def, Fin.sum_univ_one, Nat.cast_one, div_one,
      blockMutualInfo_def, mem_preimage, mem_Iic, u]
    rw [Real.logb_le_iff_le_rpow one_lt_two hpos, le_div_iff₀ hsnr]
    constructor <;> intro h <;> linarith
  rw [outageProb_def, measureReal_congr hae,
    hmp.measureReal_preimage measurableSet_Iic.nullMeasurableSet,
    ← cdf_eq_real, cdf_expMeasure_eq zero_lt_one u, ite_eq_left hu, one_mul]
  congr 2
  simp only [u]
  ring

/-- For $\snr > 0$, the single-block outage probability $R \mapsto \varepsilon(\snr, 1, R)$ is
strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_outageProb_one {snr : ℝ} (hsnr : 0 < snr) :
    StrictMonoOn (outageProb snr 1) (Ici 0) := by
  intro R₁ hR₁ R₂ hR₂ hlt
  rw [outageProb_one_eq hsnr hR₁, outageProb_one_eq hsnr hR₂]
  have hpow : (2 : ℝ) ^ R₁ < (2 : ℝ) ^ R₂ := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlt
  have hexp_arg : -((2 : ℝ) ^ R₂ - 1) / snr < -((2 : ℝ) ^ R₁ - 1) / snr := by
    rw [div_lt_div_iff_of_pos_right hsnr]
    linarith
  linarith [Real.exp_lt_exp.2 hexp_arg]

/-! ### General $L \ge 1$ strict monotonicity, continuity, and exponential tail bound -/

/-- For every $\snr > 0$ and diversity order $L \ge 1$, the outage probability
$R \mapsto \varepsilon(\snr, L, R)$ is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_outageProb {snr : ℝ} (hsnr : 0 < snr) {L : ℕ} (hL : 1 ≤ L) :
    StrictMonoOn (outageProb snr L) (Ici 0) := by
  intro R₁ hR₁ R₂ hR₂ hlt
  set A : Set (Fin L → ℝ) := {g | avgMutualInfo snr g ≤ R₁}
  set B : Set (Fin L → ℝ) := {g | avgMutualInfo snr g ≤ R₂}
  have hA_meas : MeasurableSet A :=
    measurableSet_le (measurable_avgMutualInfo snr L) measurable_const
  have hB_meas : MeasurableSet B :=
    measurableSet_le (measurable_avgMutualInfo snr L) measurable_const
  have hsub : A ⊆ B := fun g hg ↦ le_trans hg hlt.le
  set a : ℝ := ((2 : ℝ) ^ R₁ - 1) / snr
  set b : ℝ := ((2 : ℝ) ^ R₂ - 1) / snr
  have ha0 : 0 ≤ a := div_nonneg (sub_nonneg.2 (Real.one_le_rpow one_le_two hR₁)) hsnr.le
  have hab : a < b := by
    have hpow : (2 : ℝ) ^ R₁ < (2 : ℝ) ^ R₂ := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlt
    exact div_lt_div_of_pos_right (by linarith) hsnr
  set Box : Set (Fin L → ℝ) := Set.univ.pi (fun _ : Fin L ↦ Ioc a b)
  have hBox_sub : Box ⊆ B \ A := by
    intro g hg
    have hg_coord : ∀ i : Fin L, a < g i ∧ g i ≤ b := fun i ↦ hg i (Set.mem_univ i)
    have hblock : ∀ i : Fin L, R₁ < blockMutualInfo snr (g i) ∧ blockMutualInfo snr (g i) ≤ R₂ := by
      intro i
      have hgi_pos : 0 < g i := lt_of_le_of_lt ha0 (hg_coord i).1
      have harg_pos : 0 < 1 + snr * g i := by nlinarith
      have hgt_pow : (2 : ℝ) ^ R₁ < 1 + snr * g i := by
        have h1 : (2 : ℝ) ^ R₁ - 1 < g i * snr := (div_lt_iff₀ hsnr).1 (hg_coord i).1
        linarith [mul_comm snr (g i)]
      have hle_pow : 1 + snr * g i ≤ (2 : ℝ) ^ R₂ := by
        have h1 : g i * snr ≤ (2 : ℝ) ^ R₂ - 1 := (le_div_iff₀ hsnr).1 (hg_coord i).2
        linarith [mul_comm snr (g i)]
      refine ⟨?_, ?_⟩
      · unfold blockMutualInfo
        exact (Real.lt_logb_iff_rpow_lt one_lt_two harg_pos).2 hgt_pow
      · unfold blockMutualInfo
        exact (Real.logb_le_iff_le_rpow one_lt_two harg_pos).2 hle_pow
    have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
    have : Nonempty (Fin L) := ⟨⟨0, by omega⟩⟩
    have hsum_gt : (L : ℝ) * R₁ < ∑ i : Fin L, blockMutualInfo snr (g i) := by
      calc (L : ℝ) * R₁ = ∑ _ : Fin L, R₁ := by simp
        _ < ∑ i : Fin L, blockMutualInfo snr (g i) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ (hblock i).1
    have hsum_le : ∑ i : Fin L, blockMutualInfo snr (g i) ≤ (L : ℝ) * R₂ := by
      calc ∑ i : Fin L, blockMutualInfo snr (g i) ≤ ∑ _ : Fin L, R₂ :=
            Finset.sum_le_sum fun i _ ↦ (hblock i).2
        _ = (L : ℝ) * R₂ := by simp
    refine ⟨?_, ?_⟩
    · change avgMutualInfo snr g ≤ R₂
      rw [avgMutualInfo_def, div_le_iff₀ hLpos]
      linarith
    · change ¬ avgMutualInfo snr g ≤ R₁
      rw [not_le, avgMutualInfo_def, lt_div_iff₀ hLpos]
      linarith
  have hexp_pos : 0 < expMeasure 1 (Ioc a b) := by
    have hIoc_eq : Ioc a b = Iic b \ Iic a := by
      ext x; simp [Ioc, Iic, not_le, and_comm]
    have hdiff : (expMeasure 1).real (Ioc a b) =
        (expMeasure 1).real (Iic b) - (expMeasure 1).real (Iic a) := by
      rw [hIoc_eq]
      exact measureReal_sdiff (Iic_subset_Iic.2 hab.le) measurableSet_Iic
    have hreal_pos : 0 < (expMeasure 1).real (Ioc a b) := by
      rw [hdiff, ← cdf_eq_real, ← cdf_eq_real, cdf_expMeasure_eq zero_lt_one b,
        cdf_expMeasure_eq zero_lt_one a, ite_eq_left (le_trans ha0 hab.le), ite_eq_left ha0,
        one_mul, one_mul]
      linarith [Real.exp_lt_exp.2 (neg_lt_neg hab)]
    rw [measureReal_def] at hreal_pos
    exact (ENNReal.toReal_pos_iff.1 hreal_pos).1
  have hBox_pos : 0 < (rayleighBlockPowerLaw L).real Box := by
    rw [measureReal_def, rayleighBlockPowerLaw_def, Measure.pi_pi]
    have hprod_ne : (∏ _ : Fin L, expMeasure 1 (Ioc a b)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun _ _ ↦ hexp_pos.ne'
    have hprod_lt_top : (∏ _ : Fin L, expMeasure 1 (Ioc a b)) < ∞ :=
      ENNReal.prod_lt_top fun _ _ ↦ measure_lt_top _ _
    exact ENNReal.toReal_pos hprod_ne hprod_lt_top.ne
  have hdiff_pos : 0 < (rayleighBlockPowerLaw L).real (B \ A) :=
    lt_of_lt_of_le hBox_pos (measureReal_mono hBox_sub)
  have hdiff_eq : (rayleighBlockPowerLaw L).real (B \ A) =
      outageProb snr L R₂ - outageProb snr L R₁ := by
    rw [outageProb_def, outageProb_def]
    exact measureReal_sdiff hsub hA_meas
  linarith

/-- For $\snr > 0$ and $L \ge 1$, the average mutual information has no point masses:
$\mathbb{P}\!\left[\frac{1}{L}\sum_{i=1}^L \log_2(1 + \snr g_i) = R\right] = 0$ for every
$R \in \mathbb{R}$. -/
theorem rayleighBlockPowerLaw_avgMutualInfo_eq_zero {snr : ℝ} (hsnr : 0 < snr) {L : ℕ}
    (hL : 1 ≤ L) (R : ℝ) :
    rayleighBlockPowerLaw L {g | avgMutualInfo snr g = R} = 0 := by
  cases L with
  | zero => omega
  | succ m =>
    set S : Set (Fin (m + 1) → ℝ) := {g | avgMutualInfo snr g = R}
    have hS_meas : MeasurableSet S :=
      measurableSet_eq_fun (measurable_avgMutualInfo snr (m + 1)) measurable_const
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    have hmp : MeasurePreserving e (rayleighBlockPowerLaw (m + 1))
        ((expMeasure 1).prod (rayleighBlockPowerLaw m)) := by
      rw [rayleighBlockPowerLaw_def, rayleighBlockPowerLaw_def]
      exact measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ expMeasure 1) 0
    have hpre_meas : MeasurableSet (e.symm ⁻¹' S) := e.symm.measurable hS_meas
    rw [← hmp.symm.measure_preimage hS_meas.nullMeasurableSet,
      Measure.prod_apply_symm hpre_meas]
    have hslice : ∀ g' : Fin m → ℝ,
        expMeasure 1 ((Prod.mk · g') ⁻¹' (e.symm ⁻¹' S)) = 0 := by
      intro g'
      set c : ℝ := ((m + 1 : ℕ) : ℝ) * R - ∑ j : Fin m, blockMutualInfo snr (g' j)
      set x₀ : ℝ := ((2 : ℝ) ^ c - 1) / snr
      have hsub : (Prod.mk · g') ⁻¹' (e.symm ⁻¹' S) ⊆ ({x₀} : Set ℝ) ∪ (Ioi (0 : ℝ))ᶜ := by
        intro x hx
        rcases le_or_gt x 0 with hx0 | hxpos
        · exact Or.inr (not_lt.2 hx0)
        · left
          change avgMutualInfo snr (e.symm (x, g')) = R at hx
          have hLpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos m)
          rw [avgMutualInfo_def, div_eq_iff hLpos.ne', Fin.sum_univ_succ] at hx
          have he0 : e.symm (x, g') 0 = x := by
            simp [e]
          have hes : ∀ j : Fin m, e.symm (x, g') j.succ = g' j := by
            intro j
            simp [e]
          simp_rw [he0, hes] at hx
          have hlog : Real.logb 2 (1 + snr * x) = c := by
            simp only [c]
            rw [← blockMutualInfo_def snr x]
            linarith
          have harg : 0 < 1 + snr * x := by nlinarith
          have hpow : 1 + snr * x = (2 : ℝ) ^ c := by
            rw [← hlog, Real.rpow_logb zero_lt_two one_lt_two.ne' harg]
          change x = x₀
          simp only [x₀]
          rw [eq_div_iff hsnr.ne']
          linarith
      have hnull_sing : expMeasure 1 ({x₀} : Set ℝ) = 0 := measure_singleton x₀
      have hnull_neg : expMeasure 1 (Ioi (0 : ℝ))ᶜ = 0 :=
        ae_iff.1 (TauCeti.Probability.ae_pos_expMeasure 1)
      exact measure_mono_null hsub (measure_union_null hnull_sing hnull_neg)
    simp_rw [hslice]
    exact lintegral_zero

/-- For $\snr > 0$ and $L \ge 1$, the outage probability $R \mapsto \varepsilon(\snr, L, R)$ is
continuous on $\mathbb{R}$. -/
theorem continuous_outageProb {snr : ℝ} (hsnr : 0 < snr) {L : ℕ} (hL : 1 ≤ L) :
    Continuous (outageProb snr L) := by
  rw [continuous_iff_continuousAt]
  intro R₀
  set μ := rayleighBlockPowerLaw L
  set X : (Fin L → ℝ) → ℝ := avgMutualInfo snr
  have hright : Tendsto (fun n : ℕ ↦ outageProb snr L (R₀ + 1 / ((n : ℝ) + 1)))
      atTop (𝓝 (outageProb snr L R₀)) := by
    let S : ℕ → Set (Fin L → ℝ) := fun n ↦ {g | X g ≤ R₀ + 1 / ((n : ℝ) + 1)}
    have hS_meas : ∀ n, NullMeasurableSet (S n) μ := fun n ↦
      (measurableSet_le (measurable_avgMutualInfo snr L) measurable_const).nullMeasurableSet
    have hS_anti : Antitone S := by
      intro m n hmn g hg
      change X g ≤ R₀ + 1 / ((n : ℝ) + 1) at hg
      change X g ≤ R₀ + 1 / ((m : ℝ) + 1)
      have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le hpos (by exact_mod_cast Nat.add_le_add_right hmn 1)
      linarith
    have hInter : (⋂ n : ℕ, S n) = {g | X g ≤ R₀} := by
      ext g
      simp only [mem_iInter, mem_ofPred_eq, S]
      constructor
      · intro h
        by_contra! hgt
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hgt)
        have hgn := h n
        linarith
      · intro hg n
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    have ht := tendsto_measure_iInter_atTop hS_meas hS_anti ⟨0, measure_ne_top μ (S 0)⟩
    rw [hInter] at ht
    exact (ENNReal.tendsto_toReal (measure_ne_top μ {g | X g ≤ R₀})).comp ht
  have hleft : Tendsto (fun n : ℕ ↦ outageProb snr L (R₀ - 1 / ((n : ℝ) + 1)))
      atTop (𝓝 (outageProb snr L R₀)) := by
    let T : ℕ → Set (Fin L → ℝ) := fun n ↦ {g | X g ≤ R₀ - 1 / ((n : ℝ) + 1)}
    have hT_mono : Monotone T := by
      intro m n hmn g hg
      change X g ≤ R₀ - 1 / ((m : ℝ) + 1) at hg
      change X g ≤ R₀ - 1 / ((n : ℝ) + 1)
      have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le hpos (by exact_mod_cast Nat.add_le_add_right hmn 1)
      linarith
    have hUnion : (⋃ n : ℕ, T n) = {g | X g < R₀} := by
      ext g
      simp only [mem_iUnion, mem_ofPred_eq, T]
      constructor
      · rintro ⟨n, hgn⟩
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      · intro hlt
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
        exact ⟨n, by linarith⟩
    have hlt_eq : μ {g | X g < R₀} = μ {g | X g ≤ R₀} := by
      have hunion : {g | X g ≤ R₀} = {g | X g < R₀} ∪ {g | X g = R₀} := by
        ext g; simp [le_iff_lt_or_eq]
      rw [hunion]
      have hnull : μ {g | X g = R₀} = 0 :=
        rayleighBlockPowerLaw_avgMutualInfo_eq_zero hsnr hL R₀
      exact le_antisymm (measure_mono subset_union_left)
        (le_trans (measure_union_le _ _) (by rw [hnull, add_zero]))
    have ht := tendsto_measure_iUnion_atTop (μ := μ) hT_mono
    rw [hUnion, hlt_eq] at ht
    exact (ENNReal.tendsto_toReal (measure_ne_top μ {g | X g ≤ R₀})).comp ht
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hright ε hε
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hleft ε hε
  have hr : outageProb snr L (R₀ + 1 / ((N₁ : ℝ) + 1)) - outageProb snr L R₀ < ε := by
    have h := hN₁ N₁ le_rfl
    rw [Real.dist_eq] at h
    linarith [le_abs_self (outageProb snr L (R₀ + 1 / ((N₁ : ℝ) + 1)) - outageProb snr L R₀)]
  have hl : outageProb snr L R₀ - outageProb snr L (R₀ - 1 / ((N₂ : ℝ) + 1)) < ε := by
    have h := hN₂ N₂ le_rfl
    rw [Real.dist_eq] at h
    linarith [neg_le_abs (outageProb snr L (R₀ - 1 / ((N₂ : ℝ) + 1)) - outageProb snr L R₀)]
  refine ⟨min (1 / ((N₁ : ℝ) + 1)) (1 / ((N₂ : ℝ) + 1)), by positivity, fun R hR ↦ ?_⟩
  rw [Real.dist_eq] at hR ⊢
  have hR_le : R ≤ R₀ + 1 / ((N₁ : ℝ) + 1) := by
    have h1 : R - R₀ < min (1 / ((N₁ : ℝ) + 1)) (1 / ((N₂ : ℝ) + 1)) :=
      lt_of_le_of_lt (le_abs_self _) hR
    linarith [min_le_left (1 / ((N₁ : ℝ) + 1)) (1 / ((N₂ : ℝ) + 1))]
  have hR_ge : R₀ - 1 / ((N₂ : ℝ) + 1) ≤ R := by
    have h1 : -(R - R₀) < min (1 / ((N₁ : ℝ) + 1)) (1 / ((N₂ : ℝ) + 1)) :=
      lt_of_le_of_lt (neg_le_abs _) hR
    linarith [min_le_right (1 / ((N₁ : ℝ) + 1)) (1 / ((N₂ : ℝ) + 1))]
  have hmono_hi := outageProb_mono_rate snr L hR_le
  have hmono_lo := outageProb_mono_rate snr L hR_ge
  rw [abs_lt]
  constructor <;> linarith

/-- Union-bound exponential tail inequality for the packet success probability:
for $\snr > 0$, $L \ge 1$, and $R \ge 0$,
$1 - \varepsilon(\snr, L, R) \le L \cdot \exp(-(2^R - 1)/\snr)$. -/
theorem one_sub_outageProb_le {snr R : ℝ} (hsnr : 0 < snr) {L : ℕ} (hL : 1 ≤ L) (hR : 0 ≤ R) :
    1 - outageProb snr L R ≤ (L : ℝ) * Real.exp (-((2 : ℝ) ^ R - 1) / snr) := by
  have hcompl : 1 - outageProb snr L R =
      (rayleighBlockPowerLaw L).real {g : Fin L → ℝ | R < avgMutualInfo snr g} := by
    rw [outageProb_def]
    have hmeas : MeasurableSet {g : Fin L → ℝ | avgMutualInfo snr g ≤ R} :=
      measurableSet_le (measurable_avgMutualInfo snr L) measurable_const
    have heq : {g : Fin L → ℝ | R < avgMutualInfo snr g} =
        {g : Fin L → ℝ | avgMutualInfo snr g ≤ R}ᶜ := by
      ext g; simp [not_le]
    rw [heq, probReal_compl_eq_one_sub hmeas]
  have hsub : {g : Fin L → ℝ | R < avgMutualInfo snr g} ⊆
      ⋃ i : Fin L, {g : Fin L → ℝ | R < blockMutualInfo snr (g i)} := by
    intro g hg
    by_contra hnot
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_lt] at hnot
    have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
    have hsum : ∑ i : Fin L, blockMutualInfo snr (g i) ≤ (L : ℝ) * R := by
      calc ∑ i : Fin L, blockMutualInfo snr (g i) ≤ ∑ _ : Fin L, R :=
            Finset.sum_le_sum fun i _ ↦ hnot i
        _ = (L : ℝ) * R := by simp
    have havg : avgMutualInfo snr g ≤ R := by
      rw [avgMutualInfo_def, div_le_iff₀ hLpos]
      linarith
    exact not_lt.2 havg hg
  have hcoord : ∀ i : Fin L,
      (rayleighBlockPowerLaw L).real {g : Fin L → ℝ | R < blockMutualInfo snr (g i)} =
        Real.exp (-((2 : ℝ) ^ R - 1) / snr) := by
    intro i
    have hmp : MeasurePreserving (Function.eval i) (rayleighBlockPowerLaw L) (expMeasure 1) :=
      measurePreserving_eval (fun _ : Fin L ↦ expMeasure 1) i
    have hmp1 : MeasurePreserving (Function.eval (0 : Fin 1))
        (rayleighBlockPowerLaw 1) (expMeasure 1) :=
      measurePreserving_eval (fun _ : Fin 1 ↦ expMeasure 1) 0
    have hmeas_x : MeasurableSet {x : ℝ | R < blockMutualInfo snr x} :=
      measurableSet_lt measurable_const (measurable_blockMutualInfo snr)
    have hpre : {g : Fin L → ℝ | R < blockMutualInfo snr (g i)} =
        (Function.eval i) ⁻¹' {x : ℝ | R < blockMutualInfo snr x} := rfl
    have hpre1 : {g : Fin 1 → ℝ | R < avgMutualInfo snr g} =
        (Function.eval (0 : Fin 1)) ⁻¹' {x : ℝ | R < blockMutualInfo snr x} := by
      ext g; simp [avgMutualInfo_def]
    rw [hpre, hmp.measureReal_preimage hmeas_x.nullMeasurableSet,
      ← hmp1.measureReal_preimage hmeas_x.nullMeasurableSet, ← hpre1]
    have hmeas1 : MeasurableSet {g : Fin 1 → ℝ | avgMutualInfo snr g ≤ R} :=
      measurableSet_le (measurable_avgMutualInfo snr 1) measurable_const
    have hcompl1 : {g : Fin 1 → ℝ | R < avgMutualInfo snr g} =
        {g : Fin 1 → ℝ | avgMutualInfo snr g ≤ R}ᶜ := by
      ext g; simp [not_le]
    rw [hcompl1, probReal_compl_eq_one_sub hmeas1, ← outageProb_def, outageProb_one_eq hsnr hR]
    ring
  calc 1 - outageProb snr L R
      = (rayleighBlockPowerLaw L).real {g : Fin L → ℝ | R < avgMutualInfo snr g} := hcompl
    _ ≤ (rayleighBlockPowerLaw L).real
          (⋃ i : Fin L, {g : Fin L → ℝ | R < blockMutualInfo snr (g i)}) :=
        measureReal_mono hsub
    _ ≤ ∑ i : Fin L,
          (rayleighBlockPowerLaw L).real {g : Fin L → ℝ | R < blockMutualInfo snr (g i)} :=
        measureReal_iUnion_fintype_le _
    _ = ∑ _ : Fin L, Real.exp (-((2 : ℝ) ^ R - 1) / snr) := by
        refine Finset.sum_congr rfl fun i _ ↦ hcoord i
    _ = (L : ℝ) * Real.exp (-((2 : ℝ) ^ R - 1) / snr) := by simp

/-! ### Exact Erlang-2 CDF and two-sided bounds for $L = 2$ -/

/-- Exact cumulative distribution function of the sum of two independent unit-rate exponential
random variables: for $u \ge 0$, $\mathbb{P}(g_1 + g_2 \le u) = 1 - (1 + u) e^{-u}$. -/
theorem erlangTwo_cdf {u : ℝ} (hu : 0 ≤ u) :
    ((expMeasure 1).prod (expMeasure 1)).real {p : ℝ × ℝ | p.1 + p.2 ≤ u} =
      1 - (1 + u) * Real.exp (-u) := by
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 ≤ u} :=
    measurableSet_le (measurable_fst.add measurable_snd) measurable_const
  rw [measureReal_def, Measure.prod_apply hmeas]
  have hsec : ∀ x : ℝ, expMeasure 1 (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 + p.2 ≤ u}) =
      ENNReal.ofReal (if x ≤ u then 1 - Real.exp (-(u - x)) else 0) := by
    intro x
    have hpre : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 + p.2 ≤ u} = Iic (u - x) := by
      ext y; simp [sub_eq_add_neg, add_comm]
    rw [hpre]
    have hcdf := cdf_expMeasure_eq zero_lt_one (u - x)
    rw [cdf_eq_real, measureReal_def, one_mul] at hcdf
    have hne : expMeasure 1 (Iic (u - x)) ≠ ∞ := measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hne, hcdf]
    simp [sub_nonneg]
  simp_rw [hsec]
  have hpdf_meas : Measurable (exponentialPDF 1) :=
    ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal 1)
  have hfun_meas : Measurable fun x : ℝ ↦
      ENNReal.ofReal (if x ≤ u then 1 - Real.exp (-(u - x)) else 0) :=
    ENNReal.measurable_ofReal.comp
      (Measurable.ite measurableSet_Iic (by fun_prop) measurable_const)
  rw [TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi 1,
    lintegral_withDensity_eq_lintegral_mul _ hpdf_meas hfun_meas]
  simp only [Pi.mul_apply]
  have hsplit : (∫⁻ x in Ioi (0 : ℝ),
      exponentialPDF 1 x *
        ENNReal.ofReal (if x ≤ u then 1 - Real.exp (-(u - x)) else 0)) =
      (∫⁻ x in Ioc 0 u, ENNReal.ofReal (Real.exp (-x) * (1 - Real.exp (-(u - x))))) +
      ∫⁻ x in Ioi u, 0 := by
    rw [← Ioc_union_Ioi_eq_Ioi hu, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine setLIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
      rw [exponentialPDF_of_nonneg hx.1.le, ite_eq_left hx.2,
        ← ENNReal.ofReal_mul (by positivity)]
      simp [one_mul]
    · refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      rw [ite_eq_right (not_le.2 hx), ENNReal.ofReal_zero, mul_zero]
  rw [hsplit, lintegral_zero, add_zero]
  have hnonneg : ∀ x ∈ Ioc (0 : ℝ) u, 0 ≤ Real.exp (-x) * (1 - Real.exp (-(u - x))) := by
    intro x hx
    exact mul_nonneg (Real.exp_nonneg _)
      (sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (sub_nonneg.2 hx.2))))
  have hint : IntegrableOn (fun x ↦ Real.exp (-x) * (1 - Real.exp (-(u - x)))) (Ioc 0 u) :=
    Continuous.integrableOn_Ioc (by fun_prop)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ hnonneg)),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc hnonneg)]
  have hfun : ∀ x : ℝ, Real.exp (-x) * (1 - Real.exp (-(u - x))) =
      Real.exp (-x) - Real.exp (-u) := by
    intro x
    rw [mul_sub, mul_one, ← Real.exp_add]
    congr 2
    ring
  simp_rw [hfun, ← intervalIntegral.integral_of_le hu]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (intervalIntegrable_const)]
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) u,
      HasDerivAt (fun t : ℝ ↦ -Real.exp (-t)) (Real.exp (-x)) x := by
    intro x _
    convert ((hasDerivAt_id x).neg.exp).const_mul (-1 : ℝ) using 1
    · ext t; simp
    · simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const]
  simp only [neg_zero, Real.exp_zero, sub_neg_eq_add, sub_zero, smul_eq_mul]
  ring

/-- Helper transferring a set measure on `(expMeasure 1).prod (expMeasure 1)` to
`rayleighBlockPowerLaw 2`. -/
private lemma prod_expMeasure_eq_rayleighTwo (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) :
    ((expMeasure 1).prod (expMeasure 1)).real S =
      (rayleighBlockPowerLaw 2).real {g : Fin 2 → ℝ | (g 0, g 1) ∈ S} := by
  have hmp : MeasurePreserving (fun g : Fin 2 → ℝ ↦ (g 0, g 1))
      (rayleighBlockPowerLaw 2) ((expMeasure 1).prod (expMeasure 1)) := by
    have heq : (fun g : Fin 2 → ℝ ↦ (g 0, g 1)) =
        (MeasurableEquiv.finTwoArrow (α := ℝ)).toEquiv := rfl
    rw [rayleighBlockPowerLaw_def, heq]
    exact MeasureTheory.measurePreserving_finTwoArrow (expMeasure 1)
  have hpre : (fun g : Fin 2 → ℝ ↦ (g 0, g 1)) ⁻¹' S = {g : Fin 2 → ℝ | (g 0, g 1) ∈ S} := rfl
  rw [← hpre, hmp.measureReal_preimage hS.nullMeasurableSet]

/-- Lower Erlang-$2$ bound on the $L = 2$ outage probability: by the AM--GM inequality
$(1 + \snr g_1)(1 + \snr g_2) \le (1 + \snr(g_1 + g_2)/2)^2$, for $\snr > 0$ and $R \ge 0$,
`1 - (1 + u) * exp (-u) ≤ outageProb snr 2 R` where $u = 2(2^R - 1)/\snr$. -/
theorem erlangTwo_le_outageProb_two {snr R : ℝ} (hsnr : 0 < snr) (hR : 0 ≤ R) :
    1 - (1 + 2 * ((2 : ℝ) ^ R - 1) / snr) * Real.exp (-2 * ((2 : ℝ) ^ R - 1) / snr) ≤
      outageProb snr 2 R := by
  set u : ℝ := 2 * ((2 : ℝ) ^ R - 1) / snr
  have hu : 0 ≤ u := by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ R := Real.one_le_rpow one_le_two hR
    exact div_nonneg (mul_nonneg zero_le_two (sub_nonneg.2 h2)) hsnr.le
  have h1 : 1 - (1 + u) * Real.exp (-u) =
      (rayleighBlockPowerLaw 2).real {g : Fin 2 → ℝ | g 0 + g 1 ≤ u} := by
    rw [← erlangTwo_cdf hu]
    exact prod_expMeasure_eq_rayleighTwo _
      (measurableSet_le (measurable_fst.add measurable_snd) measurable_const)
  have h2 : (rayleighBlockPowerLaw 2).real {g : Fin 2 → ℝ | g 0 + g 1 ≤ u} ≤
      outageProb snr 2 R := by
    rw [outageProb_def]
    have hae := ae_pos_rayleighBlockPowerLaw 2
    have hnull : rayleighBlockPowerLaw 2
        ({g : Fin 2 → ℝ | g 0 + g 1 ≤ u} \ {g : Fin 2 → ℝ | avgMutualInfo snr g ≤ R}) = 0 := by
      refine measure_mono_null (fun g hg ↦ ?_) (ae_iff.1 hae)
      simp only [Set.mem_sdiff, mem_ofPred_eq, not_le] at hg
      simp only [mem_ofPred_eq, not_forall, not_lt]
      by_contra! hpos
      have hg0 : 0 < 1 + snr * g 0 := by nlinarith [hpos 0]
      have hg1 : 0 < 1 + snr * g 1 := by nlinarith [hpos 1]
      have hprod_le : (1 + snr * g 0) * (1 + snr * g 1) ≤ (2 : ℝ) ^ (R * 2) := by
        have hamgm : (1 + snr * g 0) * (1 + snr * g 1) ≤
            (1 + snr * (g 0 + g 1) / 2) ^ 2 := by nlinarith [sq_nonneg (snr * (g 0 - g 1))]
        have hbase : 1 + snr * (g 0 + g 1) / 2 ≤ (2 : ℝ) ^ R := by
          have : (g 0 + g 1) * snr ≤ 2 * ((2 : ℝ) ^ R - 1) := (le_div_iff₀ hsnr).1 hg.1
          linarith [mul_comm snr (g 0 + g 1)]
        calc (1 + snr * g 0) * (1 + snr * g 1) ≤ (1 + snr * (g 0 + g 1) / 2) ^ 2 := hamgm
          _ ≤ ((2 : ℝ) ^ R) ^ 2 := pow_le_pow_left₀ (by linarith) hbase 2
          _ = (2 : ℝ) ^ (R * 2) := by rw [← Real.rpow_two, ← Real.rpow_mul zero_le_two]
      have hlog : avgMutualInfo snr g ≤ R := by
        rw [avgMutualInfo_def, Fin.sum_univ_two, Nat.cast_ofNat, div_le_iff₀ two_pos]
        unfold blockMutualInfo
        rw [← Real.logb_mul hg0.ne' hg1.ne', Real.logb_le_iff_le_rpow one_lt_two (mul_pos hg0 hg1)]
        exact hprod_le
      linarith [hg.2]
    exact measureReal_mono_of_null_sdiff (rayleighBlockPowerLaw 2) hnull
  have hexp_eq : -u = -2 * ((2 : ℝ) ^ R - 1) / snr := by simp only [u]; ring
  rw [← hexp_eq, h1]
  exact h2

/-- Upper Erlang-$2$ bound on the $L = 2$ outage probability: since
$1 + \snr(g_1 + g_2) \le (1 + \snr g_1)(1 + \snr g_2)$, for $\snr > 0$ and $R \ge 0$,
`outageProb snr 2 R ≤ 1 - (1 + v) * exp (-v)` where $v = (2^{2R} - 1)/\snr$. -/
theorem outageProb_two_le_erlangTwo {snr R : ℝ} (hsnr : 0 < snr) (hR : 0 ≤ R) :
    outageProb snr 2 R ≤
      1 - (1 + ((2 : ℝ) ^ (2 * R) - 1) / snr) *
        Real.exp (-(((2 : ℝ) ^ (2 * R) - 1) / snr)) := by
  set v : ℝ := ((2 : ℝ) ^ (2 * R) - 1) / snr
  have hv : 0 ≤ v := by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * R) := Real.one_le_rpow one_le_two (by linarith)
    exact div_nonneg (sub_nonneg.2 h2) hsnr.le
  have h1 : 1 - (1 + v) * Real.exp (-v) =
      (rayleighBlockPowerLaw 2).real {g : Fin 2 → ℝ | g 0 + g 1 ≤ v} := by
    rw [← erlangTwo_cdf hv]
    exact prod_expMeasure_eq_rayleighTwo _
      (measurableSet_le (measurable_fst.add measurable_snd) measurable_const)
  rw [h1, outageProb_def]
  have hae := ae_pos_rayleighBlockPowerLaw 2
  have hnull : rayleighBlockPowerLaw 2
      ({g : Fin 2 → ℝ | avgMutualInfo snr g ≤ R} \ {g : Fin 2 → ℝ | g 0 + g 1 ≤ v}) = 0 := by
    refine measure_mono_null (fun g hg ↦ ?_) (ae_iff.1 hae)
    simp only [Set.mem_sdiff, mem_ofPred_eq, not_le] at hg
    simp only [mem_ofPred_eq, not_forall, not_lt]
    by_contra! hpos
    have hg0 : 0 < 1 + snr * g 0 := by nlinarith [hpos 0]
    have hg1 : 0 < 1 + snr * g 1 := by nlinarith [hpos 1]
    have hlog := hg.1
    rw [avgMutualInfo_def, Fin.sum_univ_two, Nat.cast_ofNat, div_le_iff₀ two_pos] at hlog
    unfold blockMutualInfo at hlog
    rw [← Real.logb_mul hg0.ne' hg1.ne', Real.logb_le_iff_le_rpow one_lt_two (mul_pos hg0 hg1),
      mul_comm R 2] at hlog
    have hprod_ge : 1 + snr * (g 0 + g 1) ≤ (1 + snr * g 0) * (1 + snr * g 1) := by
      nlinarith [mul_pos (mul_pos hsnr (hpos 0)) (mul_pos hsnr (hpos 1))]
    have hv_ge : g 0 + g 1 ≤ v := by
      rw [le_div_iff₀ hsnr]
      linarith [mul_comm snr (g 0 + g 1)]
    linarith [hg.2]
  exact measureReal_mono_of_null_sdiff (rayleighBlockPowerLaw 2) hnull

/-! ### Inverse outage rate $R_\varepsilon(\snr, L)$ -/

/-- Closed-form inverse rate $R_\varepsilon(\snr, 1) = \log_2(1 - \snr \ln(1 - \varepsilon))$
achieving outage probability $\varepsilon \in [0, 1)$ for $L = 1$. -/
def inverseOutageRateOne (snr ε : ℝ) : ℝ :=
  Real.logb 2 (1 - snr * Real.log (1 - ε))

/-- Unfolding lemma for `inverseOutageRateOne`. -/
theorem inverseOutageRateOne_def (snr ε : ℝ) :
    inverseOutageRateOne snr ε = Real.logb 2 (1 - snr * Real.log (1 - ε)) := rfl

/-- For $\snr > 0$ and $\varepsilon \in [0, 1)$, `inverseOutageRateOne snr ε` is nonnegative. -/
theorem inverseOutageRateOne_nonneg {snr ε : ℝ} (hsnr : 0 < snr) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    0 ≤ inverseOutageRateOne snr ε := by
  rw [inverseOutageRateOne_def]
  refine Real.logb_nonneg one_lt_two ?_
  have hlog : Real.log (1 - ε) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  nlinarith

/-- For $\snr > 0$ and $\varepsilon \in [0, 1)$, evaluating the $L = 1$ outage probability at
`inverseOutageRateOne snr ε` recovers $\varepsilon$. -/
theorem outageProb_inverseOutageRateOne {snr ε : ℝ} (hsnr : 0 < snr) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    outageProb snr 1 (inverseOutageRateOne snr ε) = ε := by
  have hR := inverseOutageRateOne_nonneg hsnr hε0 hε1
  rw [outageProb_one_eq hsnr hR, inverseOutageRateOne_def]
  have hpos : 0 < 1 - snr * Real.log (1 - ε) := by
    have hlog : Real.log (1 - ε) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    nlinarith
  rw [Real.rpow_logb zero_lt_two one_lt_two.ne' hpos]
  have hexp_arg : -((1 - snr * Real.log (1 - ε)) - 1) / snr = Real.log (1 - ε) := by
    field_simp [hsnr.ne']
    ring
  rw [hexp_arg, Real.exp_log (by linarith)]
  ring

/-- General inverse outage rate
$R_\varepsilon(\snr, L) = \sup \{R \ge 0 \mid \varepsilon(\snr, L, R) \le \varepsilon\}$
for any selectivity order $L \ge 1$ and target outage probability $\varepsilon \in (0, 1)$. -/
def inverseOutageRate (snr : ℝ) (L : ℕ) (ε : ℝ) : ℝ :=
  sSup {R : ℝ | 0 ≤ R ∧ outageProb snr L R ≤ ε}

/-- Unfolding lemma for `inverseOutageRate`. -/
theorem inverseOutageRate_def (snr : ℝ) (L : ℕ) (ε : ℝ) :
    inverseOutageRate snr L ε = sSup {R : ℝ | 0 ≤ R ∧ outageProb snr L R ≤ ε} := rfl

/-- For $L = 1$, $\snr > 0$, and $\varepsilon \in [0, 1)$, `inverseOutageRate snr 1 ε` agrees
with the closed form `inverseOutageRateOne snr ε`. -/
theorem inverseOutageRate_one_eq {snr ε : ℝ} (hsnr : 0 < snr) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    inverseOutageRate snr 1 ε = inverseOutageRateOne snr ε := by
  rw [inverseOutageRate_def]
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ?_ ?_ ?_
  · refine ⟨0, le_rfl, ?_⟩
    rw [outageProb_eq_zero_of_le_zero hsnr le_rfl le_rfl]
    exact hε0
  · intro R hR
    by_contra! hlt
    have hout_lt : outageProb snr 1 (inverseOutageRateOne snr ε) < outageProb snr 1 R :=
      strictMonoOn_outageProb_one hsnr (inverseOutageRateOne_nonneg hsnr hε0 hε1) hR.1 hlt
    rw [outageProb_inverseOutageRateOne hsnr hε0 hε1] at hout_lt
    linarith [hR.2]
  · intro w hw
    refine ⟨inverseOutageRateOne snr ε, ⟨inverseOutageRateOne_nonneg hsnr hε0 hε1, ?_⟩, hw⟩
    rw [outageProb_inverseOutageRateOne hsnr hε0 hε1]

end Papers.arxiv_0904_0226
