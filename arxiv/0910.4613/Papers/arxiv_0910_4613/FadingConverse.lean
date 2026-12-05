module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruoheng Liu, Yingbin Liang, H. Vincent
   Poor, "Fading Cognitive Multiple-Access Channels With Confidential Messages", arXiv:0910.4613
   (v1), https://arxiv.org/abs/0910.4613. Original paper copyright (c) 2009 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_0910_4613.GaussianChannel
public import Papers.arxiv_0910_4613.FadingChannel

/-!
# Finite-State Fading Measures & Per-I/Q-Coordinate Converse Bounds (Section IV)

Provides the finite-state fading probability measure `finiteFadingMeasure`, per-state real I/Q
noise/rate reductions (`fadingEffDestNoise`, `fadingEffEavesNoise`), and the per-coordinate coupled
mutual information converse `fading_coord_converse_bound` for `arXiv:0910.4613v1`.
-/

public section

namespace Papers.arxiv_0910_4613

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal


/-! ### 1. Finite-State Fading Probability Measure -/

/-- Discrete fading-state measure assigning nonnegative weight `w j` to fading state `s j`. -/
noncomputable def finiteFadingMeasure {L : ℕ} (w : Fin L → ℝ) (s : Fin L → FadingState) :
    Measure FadingState :=
  ∑ j : Fin L, ENNReal.ofReal (w j) • Measure.dirac (s j)

/-- Definitional unfolding of `finiteFadingMeasure`. -/
theorem finiteFadingMeasure_def {L : ℕ} (w : Fin L → ℝ) (s : Fin L → FadingState) :
    finiteFadingMeasure w s = ∑ j : Fin L, ENNReal.ofReal (w j) • Measure.dirac (s j) := by rfl

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (t : Finset ι) (μ : ι → Measure α) (S : Set α) : (∑ j ∈ t, μ j) S = ∑ j ∈ t, μ j S := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih]

private lemma integrable_finset_sum_measure_of_forall {α ι : Type*} [MeasurableSpace α]
    (t : Finset ι) (μ : ι → Measure α) {f : α → ℝ}
    (hf : ∀ j ∈ t, Integrable f (μ j)) : Integrable f (∑ j ∈ t, μ j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, integrable_add_measure]
    exact ⟨hf a (Finset.mem_insert_self a t),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)⟩

private lemma integral_finset_sum_measure_of_forall {α ι : Type*} [MeasurableSpace α]
    (t : Finset ι) (μ : ι → Measure α) {f : α → ℝ}
    (hf : ∀ j ∈ t, Integrable f (μ j)) :
    (∫ x, f x ∂(∑ j ∈ t, μ j)) = ∑ j ∈ t, ∫ x, f x ∂(μ j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hrest : ∀ j ∈ t, Integrable f (μ j) := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      integral_add_measure (hf a (Finset.mem_insert_self a t))
        (integrable_finset_sum_measure_of_forall t μ hrest), ih hrest]

/-- `finiteFadingMeasure w s` is a probability measure whenever `w j ≥ 0` and `∑ j, w j = 1`. -/
theorem isProbabilityMeasure_finiteFadingMeasure {L : ℕ} {w : Fin L → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hsum : ∑ j : Fin L, w j = 1) (s : Fin L → FadingState) :
    IsProbabilityMeasure (finiteFadingMeasure w s) := by
  refine ⟨?_⟩
  rw [finiteFadingMeasure_def, finset_sum_measure_apply]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hw j), hsum, ENNReal.ofReal_one]

/-- Every real-valued function on `FadingState` is integrable under `finiteFadingMeasure`. -/
theorem integrable_finiteFadingMeasure {L : ℕ} (w : Fin L → ℝ) (s : Fin L → FadingState)
    (f : FadingState → ℝ) : Integrable f (finiteFadingMeasure w s) := by
  rw [finiteFadingMeasure_def]
  exact integrable_finset_sum_measure_of_forall _ _ fun j _ ↦
    (integrable_dirac (a := s j) (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- Bochner integral with respect to `finiteFadingMeasure w s` evaluates to the weighted sum
`∑ j, w j * f (s j)` for nonnegative weights `w`. -/
theorem integral_finiteFadingMeasure {L : ℕ} {w : Fin L → ℝ} (hw : ∀ j, 0 ≤ w j)
    (s : Fin L → FadingState) (f : FadingState → ℝ) :
    (∫ x, f x ∂(finiteFadingMeasure w s)) = ∑ j : Fin L, w j * f (s j) := by
  rw [finiteFadingMeasure_def, integral_finset_sum_measure_of_forall]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hw j), smul_eq_mul, integral_dirac]
  · intro j _
    exact (integrable_dirac (a := s j) (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top

/-! ### 2. Per-State Real I/Q Reduction Between Corollary 1 and Theorem 3 -/

/-- Effective per-I/Q-dimension destination noise variance `ν / 2`. -/
noncomputable def fadingEffDestNoise (ν : ℝ) : ℝ := ν / 2

/-- Definitional unfolding of `fadingEffDestNoise`. -/
theorem fadingEffDestNoise_def (ν : ℝ) : fadingEffDestNoise ν = ν / 2 := by rfl

/-- Effective per-I/Q-dimension eavesdropper noise variance `(μ / 2) * (‖h₁‖ ^ 2 / ‖g₁‖ ^ 2)`. -/
noncomputable def fadingEffEavesNoise (μ : ℝ) (s : FadingState) : ℝ :=
  (μ / 2) * (‖s.1.1‖ ^ 2 / ‖s.2.1‖ ^ 2)

/-- Definitional unfolding of `fadingEffEavesNoise`. -/
theorem fadingEffEavesNoise_def (μ : ℝ) (s : FadingState) :
    fadingEffEavesNoise μ s = (μ / 2) * (‖s.1.1‖ ^ 2 / ‖s.2.1‖ ^ 2) := by rfl

/-- On states with nonzero eavesdropper gain `‖g₁‖ ≠ 0`, membership in `fadingFavSet ν μ` is
equivalent to the real I/Q noise ordering `ν / 2 < (μ / 2) * (‖h₁‖ ^ 2 / ‖g₁‖ ^ 2)`. -/
theorem mem_fadingFavSet_iff_eff_noise_lt {ν μ : ℝ} {s : FadingState}
    (hν : 0 < ν) (hμ : 0 < μ) (hg₁ : ‖s.2.1‖ ≠ 0) :
    s ∈ fadingFavSet ν μ ↔ fadingEffDestNoise ν < fadingEffEavesNoise μ s := by
  have hg₁_sq : 0 < ‖s.2.1‖ ^ 2 := sq_pos_of_ne_zero hg₁
  rw [mem_fadingFavSet_iff_mul_lt hν hμ, fadingEffDestNoise_def, fadingEffEavesNoise_def]
  constructor
  · intro h
    have hmul := div_lt_div_of_pos_right h (show 0 < 2 * ‖s.2.1‖ ^ 2 by positivity)
    have hl : ν * ‖s.2.1‖ ^ 2 / (2 * ‖s.2.1‖ ^ 2) = ν / 2 := by field_simp [hg₁_sq.ne']
    have hr : μ * ‖s.1.1‖ ^ 2 / (2 * ‖s.2.1‖ ^ 2) = (μ / 2) * (‖s.1.1‖ ^ 2 / ‖s.2.1‖ ^ 2) := by
      ring
    linarith
  · intro h
    have hmul := mul_lt_mul_of_pos_right h (show 0 < 2 * ‖s.2.1‖ ^ 2 by positivity)
    have hl : ν / 2 * (2 * ‖s.2.1‖ ^ 2) = ν * ‖s.2.1‖ ^ 2 := by ring
    have hr : (μ / 2) * (‖s.1.1‖ ^ 2 / ‖s.2.1‖ ^ 2) * (2 * ‖s.2.1‖ ^ 2) = μ * ‖s.1.1‖ ^ 2 := by
      field_simp [hg₁_sq.ne']
    linarith

/-- Per-state I/Q confidential rate identity: on a favorable fading state with `‖g₁‖ ≠ 0`, the
complex instantaneous secrecy rate equals twice the real I/Q subchannel confidential rate. -/
theorem fadingInstSecrecyRate_eq_two_mul_subchannelConfRate {ν μ : ℝ} {s : FadingState}
    (hs : s ∈ fadingFavSet ν μ) (hν : 0 < ν) (hμ : 0 < μ) (hg₁ : ‖s.2.1‖ ≠ 0) (b : ℝ) :
    fadingInstSecrecyRate ν μ s b =
      2 * subchannelConfRate (fadingEffDestNoise ν) (fadingEffEavesNoise μ s)
        (b * ‖s.1.1‖ ^ 2 / 2) := by
  have hh₁_sq : 0 < ‖s.1.1‖ ^ 2 := norm_sq_h1_pos_of_mem_fadingFavSet hs hν hμ
  have hh₁ : ‖s.1.1‖ ≠ 0 := by intro h; rw [h] at hh₁_sq; norm_num at hh₁_sq
  rw [fadingInstSecrecyRate_of_mem hs, subchannelConfRate_def, fadingEffDestNoise_def,
    fadingEffEavesNoise_def]
  have h1 : b * ‖s.1.1‖ ^ 2 / 2 / (ν / 2) = b * ‖s.1.1‖ ^ 2 / ν := by field_simp [hν.ne']
  have h2 : b * ‖s.1.1‖ ^ 2 / 2 / ((μ / 2) * (‖s.1.1‖ ^ 2 / ‖s.2.1‖ ^ 2)) =
      b * ‖s.2.1‖ ^ 2 / μ := by field_simp [hμ.ne', hh₁, hg₁]
  rw [h1, h2]; ring

/-- Per-state I/Q confidential rate identity when `‖g₁‖ = 0`: on a favorable state with zero
eavesdropper gain, the complex instantaneous secrecy rate equals twice the single-dimension AWGN
rate in bits. -/
theorem fadingInstSecrecyRate_eq_of_eaves_zero {ν μ : ℝ} {s : FadingState}
    (hs : s ∈ fadingFavSet ν μ) (hν : 0 < ν) (hg₁ : ‖s.2.1‖ = 0) (b : ℝ) :
    fadingInstSecrecyRate ν μ s b =
      2 * (2⁻¹ * Real.log (1 + (b * ‖s.1.1‖ ^ 2 / 2) / fadingEffDestNoise ν) / Real.log 2) := by
  rw [fadingInstSecrecyRate_of_mem hs, fadingEffDestNoise_def, hg₁]
  have h1 : b * ‖s.1.1‖ ^ 2 / 2 / (ν / 2) = b * ‖s.1.1‖ ^ 2 / ν := by field_simp [hν.ne']
  rw [h1]
  simp only [zero_pow two_ne_zero, mul_zero, zero_div, add_zero, Real.logb, Real.log_one, sub_zero]
  ring

/-- Per-state I/Q common rate identity: for any nonnegative powers `(a, b, p₂)` with `b = 0` off
`fadingFavSet ν μ`, the complex instantaneous common rate equals twice the real I/Q subchannel
common rate. -/
theorem fadingInstCommonRate_eq_two_mul_gaussianSubchannelCommonRate {ν μ : ℝ} {s : FadingState}
    {a b p₂ : ℝ} (ha : 0 ≤ a) (hp₂ : 0 ≤ p₂)
    (hb0 : s ∉ fadingFavSet ν μ → b = 0) :
    fadingInstCommonRate ν μ s a b p₂ =
      2 * gaussianSubchannelCommonRate (fadingEffDestNoise ν)
        (a * ‖s.1.1‖ ^ 2 / 2) (b * ‖s.1.1‖ ^ 2 / 2) (p₂ * ‖s.1.2‖ ^ 2 / 2) := by
  rw [fadingInstCommonRate_eq_of_compl_zero hb0, gaussianSubchannelCommonRate_def,
    fadingEffDestNoise_def, fadingChi_def]
  have hsqrt : Real.sqrt (a * ‖s.1.1‖ ^ 2 / 2 * (p₂ * ‖s.1.2‖ ^ 2 / 2)) =
      Real.sqrt a * ‖s.1.1‖ * (Real.sqrt p₂ * ‖s.1.2‖) / 2 := by
    have hprod : a * ‖s.1.1‖ ^ 2 / 2 * (p₂ * ‖s.1.2‖ ^ 2 / 2) =
        (Real.sqrt a * ‖s.1.1‖ * (Real.sqrt p₂ * ‖s.1.2‖) / 2) ^ 2 := by
      calc a * ‖s.1.1‖ ^ 2 / 2 * (p₂ * ‖s.1.2‖ ^ 2 / 2)
          = Real.sqrt a ^ 2 * ‖s.1.1‖ ^ 2 * (Real.sqrt p₂ ^ 2 * ‖s.1.2‖ ^ 2) / 4 := by
            rw [Real.sq_sqrt ha, Real.sq_sqrt hp₂]; ring
        _ = (Real.sqrt a * ‖s.1.1‖ * (Real.sqrt p₂ * ‖s.1.2‖) / 2) ^ 2 := by ring
    rw [hprod, Real.sqrt_sq (by positivity)]
  have hnum : a * ‖s.1.1‖ ^ 2 / 2 + p₂ * ‖s.1.2‖ ^ 2 / 2 +
      2 * Real.sqrt (a * ‖s.1.1‖ ^ 2 / 2 * (p₂ * ‖s.1.2‖ ^ 2 / 2)) =
      (Real.sqrt a * ‖s.1.1‖ + Real.sqrt p₂ * ‖s.1.2‖) ^ 2 / 2 := by
    rw [hsqrt, add_sq, mul_pow, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hp₂]; ring
  have hden : b * ‖s.1.1‖ ^ 2 / 2 + ν / 2 = (b * ‖s.1.1‖ ^ 2 + ν) / 2 := by ring
  rw [hnum, hden, div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
  ring

/-! ### 3. Finite-State Corollary 1 Coupled Converse via Theorem 3 -/

/-- Per-I/Q-coordinate weighted coupled mutual information (in nats) at fading state `s` for
auxiliary/user-2 law `μQX₂` and conditional user-1 kernel `κ₁`. On favorable states with
`‖s.2.1‖ ≠ 0`, this matches the degraded-channel decomposition with effective noise variances
`ν / 2` and `(μ / 2) * (‖s.1.1‖ ^ 2 / ‖s.2.1‖ ^ 2)`; on favorable states with `‖s.2.1‖ = 0`, the
eavesdropper mutual information vanishes identically; on unfavorable states, this is the
destination sum-channel mutual information `h(Ỹ) - h(Z̃)`. -/
noncomputable def fadingCoordWeightedMI {α : Type*} [MeasurableSpace α] (ν μ γ₁ : ℝ)
    (s : FadingState) (μQX₂ : Measure (α × ℝ)) (κ₁ : Kernel (α × ℝ) ℝ) : ℝ := by
  classical
  exact if s ∈ fadingFavSet ν μ then
    if ‖s.2.1‖ ≠ 0 then
      (diffEntropy (sumLaw μQX₂ κ₁ ∗
          gaussianReal 0 (fadingEffDestNoise ν).toNNReal)).toReal +
        (γ₁ - 1) * condDiffEntropy μQX₂ κ₁ (fadingEffDestNoise ν) -
        γ₁ * condDiffEntropy μQX₂ κ₁ (fadingEffEavesNoise μ s) +
        (γ₁ / 2) * Real.log (fadingEffEavesNoise μ s / fadingEffDestNoise ν)
    else
      (diffEntropy (sumLaw μQX₂ κ₁ ∗
          gaussianReal 0 (fadingEffDestNoise ν).toNNReal)).toReal +
        (γ₁ - 1) * condDiffEntropy μQX₂ κ₁ (fadingEffDestNoise ν) -
        γ₁ * (diffEntropy (gaussianReal 0 (fadingEffDestNoise ν).toNNReal)).toReal
  else
    (diffEntropy (sumLaw μQX₂ κ₁ ∗
        gaussianReal 0 (fadingEffDestNoise ν).toNNReal)).toReal -
      (diffEntropy (gaussianReal 0 (fadingEffDestNoise ν).toNNReal)).toReal

/-- Evaluation of `fadingCoordWeightedMI` on a favorable state with nonzero eavesdropper gain. -/
theorem fadingCoordWeightedMI_of_mem_ne_zero {α : Type*} [MeasurableSpace α] (ν μ γ₁ : ℝ)
    {s : FadingState} (hs : s ∈ fadingFavSet ν μ) (hg₁ : ‖s.2.1‖ ≠ 0)
    (μQX₂ : Measure (α × ℝ)) (κ₁ : Kernel (α × ℝ) ℝ) :
    fadingCoordWeightedMI ν μ γ₁ s μQX₂ κ₁ =
      (diffEntropy (sumLaw μQX₂ κ₁ ∗
          gaussianReal 0 (fadingEffDestNoise ν).toNNReal)).toReal +
        (γ₁ - 1) * condDiffEntropy μQX₂ κ₁ (fadingEffDestNoise ν) -
        γ₁ * condDiffEntropy μQX₂ κ₁ (fadingEffEavesNoise μ s) +
        (γ₁ / 2) * Real.log (fadingEffEavesNoise μ s / fadingEffDestNoise ν) := by
  simp [fadingCoordWeightedMI, hs, hg₁]

/-- Evaluation of `fadingCoordWeightedMI` on a favorable state with zero eavesdropper gain. -/
theorem fadingCoordWeightedMI_of_mem_eq_zero {α : Type*} [MeasurableSpace α] (ν μ γ₁ : ℝ)
    {s : FadingState} (hs : s ∈ fadingFavSet ν μ) (hg₁ : ‖s.2.1‖ = 0)
    (μQX₂ : Measure (α × ℝ)) (κ₁ : Kernel (α × ℝ) ℝ) :
    fadingCoordWeightedMI ν μ γ₁ s μQX₂ κ₁ =
      (diffEntropy (sumLaw μQX₂ κ₁ ∗
          gaussianReal 0 (fadingEffDestNoise ν).toNNReal)).toReal +
        (γ₁ - 1) * condDiffEntropy μQX₂ κ₁ (fadingEffDestNoise ν) -
        γ₁ * (diffEntropy (gaussianReal 0 (fadingEffDestNoise ν).toNNReal)).toReal := by
  simp [fadingCoordWeightedMI, hs, hg₁]

/-- Evaluation of `fadingCoordWeightedMI` on an unfavorable fading state. -/
theorem fadingCoordWeightedMI_of_not_mem {α : Type*} [MeasurableSpace α] (ν μ γ₁ : ℝ)
    {s : FadingState} (hs : s ∉ fadingFavSet ν μ)
    (μQX₂ : Measure (α × ℝ)) (κ₁ : Kernel (α × ℝ) ℝ) :
    fadingCoordWeightedMI ν μ γ₁ s μQX₂ κ₁ =
      (diffEntropy (sumLaw μQX₂ κ₁ ∗
          gaussianReal 0 (fadingEffDestNoise ν).toNNReal)).toReal -
        (diffEntropy (gaussianReal 0 (fadingEffDestNoise ν).toNNReal)).toReal := by
  simp [fadingCoordWeightedMI, hs]

private lemma toReal_diffEntropy_conv_gaussianReal_le_of_var {P : Measure ℝ}
    [IsProbabilityMeasure P] (h2 : MemLp id 2 P) {v t : ℝ} (hv : Var[id; P] ≤ v) (ht : 0 < t) :
    (diffEntropy (P ∗ gaussianReal 0 t.toNNReal)).toReal ≤
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (v + t)) := by
  have hv_nn : 0 ≤ v := (variance_nonneg id P).trans hv
  have hvt_pos : 0 < v + t := add_pos_of_nonneg_of_pos hv_nn ht
  have hQ2 := memLp_id_two_conv_gaussianReal h2 t.toNNReal
  have hρ := hasLocationScore_gaussianSmoothedScore P (Real.toNNReal_pos.mpr ht).ne'
  have hvar : Var[id; P ∗ gaussianReal 0 t.toNNReal] ≤ v + t := by
    rw [Measure.conv, variance_map aemeasurable_id measurable_add.aemeasurable]
    have hadd := variance_add_prod h2 (memLp_id_gaussianReal 2 (μ := 0) (v := t.toNNReal))
    simp only [variance_id_gaussianReal, Real.coe_toNNReal _ ht.le, id_eq] at hadd
    change Var[fun p : ℝ × ℝ ↦ p.1 + p.2; P.prod (gaussianReal 0 t.toNNReal)] ≤ v + t
    linarith
  exact EReal.toReal_le_toReal (diffEntropy_le_of_variance_le hQ2 hvt_pos hvar)
    (hρ.diffEntropy_ne_bot hQ2) (EReal.coe_ne_top _)

private lemma gaussian_diffEntropy_le_conv_of_memLp {P : Measure ℝ} [IsProbabilityMeasure P]
    (h2 : MemLp id 2 P) {t : ℝ} (ht : 0 < t) :
    2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * t) ≤
      (diffEntropy (P ∗ gaussianReal 0 t.toNNReal)).toReal := by
  have ht_ne : t.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr ht).ne'
  have hρ := hasLocationScore_gaussianSmoothedScore P ht_ne
  have hQ2 := memLp_id_two_conv_gaussianReal h2 t.toNNReal
  have hstam := hρ.two_pi_exp_one_le_exp_mul_locationFisherInfo hQ2
  have hJ_le : (locationFisherInfo (P ∗ gaussianReal 0 t.toNNReal)).toReal ≤ t⁻¹ := by
    have h1 := ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr (ENNReal.coe_ne_zero.mpr ht_ne))
      (locationFisherInfo_conv_gaussianReal_le P t.toNNReal)
    rwa [ENNReal.toReal_inv, ENNReal.coe_toReal, Real.coe_toNNReal _ ht.le] at h1
  have hmul := hstam.trans (mul_le_mul_of_nonneg_left hJ_le (Real.exp_pos _).le)
  have hexp : 2 * Real.pi * Real.exp 1 * t ≤
      Real.exp (2 * (diffEntropy (P ∗ gaussianReal 0 t.toNNReal)).toReal) :=
    (le_div_iff₀ ht).mp (by simpa [div_eq_mul_inv] using hmul)
  have hlog := Real.log_le_log (by positivity) hexp
  rw [Real.log_exp] at hlog; linarith

private lemma converse_fav_zero_eaves_bound {α : Type*} [MeasurableSpace α]
    {μQX₂ : Measure (α × ℝ)} [IsProbabilityMeasure μQX₂]
    {κ₁ : Kernel (α × ℝ) ℝ} [IsMarkovKernel κ₁]
    (hX₁ : MemLp (fun z : (α × ℝ) × ℝ ↦ z.2) 2 (jointLaw μQX₂ κ₁))
    (hX₂ : MemLp (fun w : α × ℝ ↦ w.2) 2 μQX₂)
    {γ₁ p₁ p₂ ν_eff : ℝ} (hν : 0 < ν_eff)
    (hp₁ : ∫ w, (∫ x₁, x₁ ^ 2 ∂(κ₁ w)) ∂μQX₂ ≤ p₁) (hp₂ : ∫ w, w.2 ^ 2 ∂μQX₂ ≤ p₂)
    (hEnt_ν : Integrable
      (fun w ↦ (diffEntropy (κ₁ w ∗ gaussianReal 0 ν_eff.toNNReal)).toReal) μQX₂) :
    ∃ α_c : ℝ, 0 ≤ α_c ∧ α_c ≤ 1 ∧
      (diffEntropy (sumLaw μQX₂ κ₁ ∗ gaussianReal 0 ν_eff.toNNReal)).toReal +
          (γ₁ - 1) * condDiffEntropy μQX₂ κ₁ ν_eff -
          γ₁ * (diffEntropy (gaussianReal 0 ν_eff.toNNReal)).toReal ≤
        subchannelCommonRateNats ν_eff (α_c * p₁) ((1 - α_c) * p₁) p₂ +
          γ₁ * (2⁻¹ * Real.log (1 + ((1 - α_c) * p₁) / ν_eff)) := by
  have := isProbabilityMeasure_jointLaw μQX₂ κ₁
  have := isProbabilityMeasure_sumLaw μQX₂ κ₁
  have h2pe : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  obtain ⟨hcv_nn, hcv_le⟩ := condVar_nonneg_and_le hX₁ hp₁
  have hp₁_nn : 0 ≤ p₁ := hcv_nn.trans hcv_le
  have hp₂_nn : 0 ≤ p₂ := (integral_nonneg fun _ ↦ sq_nonneg _).trans hp₂
  have hsq : Integrable (fun z : (α × ℝ) × ℝ ↦ z.2 ^ 2) (μQX₂ ⊗ₘ κ₁) := hX₁.integrable_sq
  have hmem_ae : ∀ᵐ w ∂μQX₂, MemLp id 2 (κ₁ w) :=
    ((Measure.integrable_compProd_iff hsq.aestronglyMeasurable).mp hsq).1.mono fun w hw ↦
      (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr hw
  have hvar_int : Integrable (fun w ↦ Var[id; κ₁ w]) μQX₂ := by
    have hsq_int : Integrable (fun w ↦ ∫ x₁, x₁ ^ 2 ∂(κ₁ w)) μQX₂ := hsq.integral_compProd
    have hm_int : Integrable (fun w ↦ ∫ x₁, x₁ ∂(κ₁ w)) μQX₂ :=
      (hX₁.integrable one_le_two).integral_compProd
    have hvar_ae : (fun w ↦ Var[id; κ₁ w]) =ᵐ[μQX₂]
        fun w ↦ (∫ x₁, x₁ ^ 2 ∂(κ₁ w)) - (∫ x₁, x₁ ∂(κ₁ w)) ^ 2 :=
      hmem_ae.mono fun w hw ↦ by simpa using variance_eq_sub hw
    have hm_sq_int : Integrable (fun w ↦ (∫ x₁, x₁ ∂(κ₁ w)) ^ 2) μQX₂ :=
      hsq_int.mono' (hm_int.aestronglyMeasurable.pow 2) (hmem_ae.mono fun w hw ↦ by
        have hv_nn : 0 ≤ Var[id; κ₁ w] := variance_nonneg id (κ₁ w)
        have hv_eq : Var[id; κ₁ w] = (∫ x₁, x₁ ^ 2 ∂(κ₁ w)) - (∫ x₁, x₁ ∂(κ₁ w)) ^ 2 := by
          simpa using variance_eq_sub hw
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; linarith)
    exact (hsq_int.sub hm_sq_int).congr hvar_ae.symm
  set H_Y := condDiffEntropy μQX₂ κ₁ ν_eff
  set v := condVar μQX₂ κ₁
  have hHY_lb : 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * ν_eff) ≤ H_Y := by
    have hconst := integral_const (μ := μQX₂) (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * ν_eff))
    simp only [probReal_univ, smul_eq_mul, one_mul] at hconst
    rw [← hconst]
    exact integral_mono_ae (integrable_const _) hEnt_ν
      (hmem_ae.mono fun w hw ↦ gaussian_diffEntropy_le_conv_of_memLp hw hν)
  have hHY_ub : H_Y ≤ 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (v + ν_eff)) := by
    have hvν_pos : 0 < v + ν_eff := add_pos_of_nonneg_of_pos hcv_nn hν
    set c₀ := 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (v + ν_eff))
    set g : α × ℝ → ℝ := fun w ↦ c₀ + 2⁻¹ * ((Var[id; κ₁ w] - v) / (v + ν_eff))
    have hterm_int : Integrable (fun w ↦ 2⁻¹ * ((Var[id; κ₁ w] - v) / (v + ν_eff))) μQX₂ :=
      ((hvar_int.sub (integrable_const v)).div_const (v + ν_eff)).const_mul (2⁻¹ : ℝ)
    have hg_eq : ∫ w, g w ∂μQX₂ = c₀ := by
      dsimp only [g]
      rw [integral_add (integrable_const c₀) hterm_int, integral_const, probReal_univ,
        smul_eq_mul, one_mul, integral_const_mul, integral_div,
        integral_sub hvar_int (integrable_const v), integral_const, probReal_univ,
        smul_eq_mul, one_mul]
      change c₀ + 2⁻¹ * ((v - v) / (v + ν_eff)) = c₀
      simp
    rw [← hg_eq]
    refine integral_mono_ae hEnt_ν ((integrable_const c₀).add hterm_int)
      (hmem_ae.mono fun w hw ↦ ?_)
    have hpt := toReal_diffEntropy_conv_gaussianReal_le_of_var hw le_rfl hν
    have hwν_pos : 0 < Var[id; κ₁ w] + ν_eff := add_pos_of_nonneg_of_pos (variance_nonneg id _) hν
    have hlog_step : Real.log (2 * Real.pi * Real.exp 1 * (Var[id; κ₁ w] + ν_eff)) -
        Real.log (2 * Real.pi * Real.exp 1 * (v + ν_eff)) ≤ (Var[id; κ₁ w] - v) / (v + ν_eff) := by
      rw [← Real.log_div (mul_pos h2pe hwν_pos).ne' (mul_pos h2pe hvν_pos).ne',
        mul_div_mul_left _ _ h2pe.ne']
      have hlin := Real.log_le_sub_one_of_pos (div_pos hwν_pos hvν_pos)
      have hsub : (Var[id; κ₁ w] + ν_eff) / (v + ν_eff) - 1 =
          (Var[id; κ₁ w] - v) / (v + ν_eff) := by
        field_simp [hvν_pos.ne']; ring
      linarith
    dsimp only [g, c₀]; linarith
  set v_tilde := Real.exp (2 * H_Y) / (2 * Real.pi * Real.exp 1) - ν_eff
  have hv_nn : 0 ≤ v_tilde := by
    dsimp only [v_tilde]; rw [sub_nonneg, le_div_iff₀ h2pe]
    have hexp := Real.exp_le_exp.mpr (by linarith :
      Real.log (2 * Real.pi * Real.exp 1 * ν_eff) ≤ 2 * H_Y)
    rwa [Real.exp_log (mul_pos h2pe hν), mul_comm] at hexp
  have hv_le_cv : v_tilde ≤ v := by
    dsimp only [v_tilde]; rw [sub_le_iff_le_add, div_le_iff₀ h2pe]
    have hexp := Real.exp_le_exp.mpr (by linarith :
      2 * H_Y ≤ Real.log (2 * Real.pi * Real.exp 1 * (v + ν_eff)))
    rw [Real.exp_log (mul_pos h2pe (add_pos_of_nonneg_of_pos hcv_nn hν))] at hexp; linarith
  have hv_le_p₁ : v_tilde ≤ p₁ := hv_le_cv.trans hcv_le
  have hHY_eq : H_Y = 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (v_tilde + ν_eff)) := by
    have hmul : 2 * Real.pi * Real.exp 1 * (v_tilde + ν_eff) = Real.exp (2 * H_Y) := by
      dsimp only [v_tilde]; field_simp [h2pe.ne']; ring
    rw [hmul, Real.log_exp]; ring
  set α_c : ℝ := if p₁ = 0 then 1 else 1 - v_tilde / p₁
  have hα0 : 0 ≤ α_c := by
    dsimp only [α_c]; split_ifs with hp0
    · exact zero_le_one
    · rw [sub_nonneg, div_le_one (hp₁_nn.lt_of_ne' hp0)]; exact hv_le_p₁
  have hα1 : α_c ≤ 1 := by
    dsimp only [α_c]; split_ifs with hp0
    · exact le_rfl
    · exact sub_le_self 1 (div_nonneg hv_nn hp₁_nn)
  have hb_eq : (1 - α_c) * p₁ = v_tilde := by
    dsimp only [α_c]; split_ifs with hp0
    · subst hp0; linarith
    · rw [sub_sub_cancel, div_mul_cancel₀ _ hp0]
  have hvarS : Var[id; sumLaw μQX₂ κ₁] ≤
      α_c * p₁ + p₂ + 2 * Real.sqrt (α_c * p₁ * p₂) + v_tilde := by
    have hvar := variance_sumLaw_le hX₁ hX₂ hp₁ hp₂
    have hsqrt := Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_right (by linarith [hv_le_cv, hb_eq] : p₁ - v ≤ α_c * p₁) hp₂_nn)
    linarith
  have hYS := toReal_diffEntropy_conv_gaussianReal_le_of_var (memLp_id_sumLaw hX₁ hX₂) hvarS hν
  have hZ : (diffEntropy (gaussianReal 0 ν_eff.toNNReal)).toReal =
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * ν_eff) := by
    rw [diffEntropy_gaussianReal 0 (Real.toNNReal_pos.mpr hν).ne', EReal.toReal_coe,
      Real.coe_toNNReal _ hν.le]
  have hbn : 0 < v_tilde + ν_eff := by linarith
  have hc_nn : 0 ≤ α_c * p₁ + p₂ + 2 * Real.sqrt (α_c * p₁ * p₂) := by positivity
  refine ⟨α_c, hα0, hα1, ?_⟩
  rw [hb_eq, subchannelCommonRateNats_def]
  have hlog_c : 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 *
      (α_c * p₁ + p₂ + 2 * Real.sqrt (α_c * p₁ * p₂) + v_tilde + ν_eff)) -
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (v_tilde + ν_eff)) =
      2⁻¹ * Real.log (1 + (α_c * p₁ + p₂ + 2 * Real.sqrt (α_c * p₁ * p₂)) /
        (v_tilde + ν_eff)) := by
    rw [← mul_sub, ← Real.log_div (by positivity) (by positivity)]
    congr 2; field_simp [h2pe.ne', hbn.ne']; ring
  have hlog_s : 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (v_tilde + ν_eff)) -
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * ν_eff) =
      2⁻¹ * Real.log (1 + v_tilde / ν_eff) := by
    rw [← mul_sub, ← Real.log_div (by positivity) (by positivity)]
    congr 2; field_simp [h2pe.ne', hν.ne']; ring
  rw [← hlog_c, ← hlog_s, hZ]
  change (diffEntropy (sumLaw μQX₂ κ₁ ∗ gaussianReal 0 ν_eff.toNNReal)).toReal +
      (γ₁ - 1) * H_Y - γ₁ * (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * ν_eff)) ≤ _
  rw [hHY_eq]; linarith

private lemma subchannelCommonRateNats_eq_half_fadingInstCommonRate {ν μ : ℝ} {s : FadingState}
    {α_c p₁ p₂ : ℝ} (hα0 : 0 ≤ α_c) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hb0 : s ∉ fadingFavSet ν μ → (1 - α_c) * p₁ = 0) :
    subchannelCommonRateNats (fadingEffDestNoise ν)
        (α_c * (p₁ * ‖s.1.1‖ ^ 2 / 2)) ((1 - α_c) * (p₁ * ‖s.1.1‖ ^ 2 / 2))
        (p₂ * ‖s.1.2‖ ^ 2 / 2) =
      2⁻¹ * fadingInstCommonRate ν μ s (α_c * p₁) ((1 - α_c) * p₁) p₂ * Real.log 2 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [fadingInstCommonRate_eq_two_mul_gaussianSubchannelCommonRate (μ := μ) (s := s)
      (mul_nonneg hα0 hp₁) hp₂ hb0,
    gaussianSubchannelCommonRate_eq_div_log_two]
  have ha_eq : α_c * p₁ * ‖s.1.1‖ ^ 2 / 2 = α_c * (p₁ * ‖s.1.1‖ ^ 2 / 2) := by ring
  have hb_eq : (1 - α_c) * p₁ * ‖s.1.1‖ ^ 2 / 2 = (1 - α_c) * (p₁ * ‖s.1.1‖ ^ 2 / 2) := by ring
  rw [ha_eq, hb_eq]; field_simp [hlog2]

/-- Per-I/Q-coordinate converse bound in nats/bits reducing `fadingCoordWeightedMI` to
instantaneous fading common and secrecy rates at power `(2 * p₁, 2 * p₂)`. -/
theorem fading_coord_converse_bound {α : Type*} [MeasurableSpace α]
    {μQX₂ : Measure (α × ℝ)} [IsProbabilityMeasure μQX₂]
    {κ₁ : Kernel (α × ℝ) ℝ} [IsMarkovKernel κ₁]
    (hX₁ : MemLp (fun z : (α × ℝ) × ℝ ↦ z.2) 2 (jointLaw μQX₂ κ₁))
    (hX₂ : MemLp (fun w : α × ℝ ↦ w.2) 2 μQX₂)
    {ν μ γ₁ p₁ p₂ : ℝ} {s : FadingState} (hγ : 0 ≤ γ₁) (hν : 0 < ν) (hμ : 0 < μ)
    (hp₁_nn : 0 ≤ p₁) (hp₂_nn : 0 ≤ p₂)
    (hp₁ : ∫ w, (∫ x₁, x₁ ^ 2 ∂(κ₁ w)) ∂μQX₂ ≤ p₁ * ‖s.1.1‖ ^ 2 / 2)
    (hp₂ : ∫ w, w.2 ^ 2 ∂μQX₂ ≤ p₂ * ‖s.1.2‖ ^ 2 / 2)
    (hEnt_ν : s ∈ fadingFavSet ν μ → Integrable
      (fun w ↦ (diffEntropy (κ₁ w ∗
        gaussianReal 0 (fadingEffDestNoise ν).toNNReal)).toReal) μQX₂)
    (hEnt_μ : s ∈ fadingFavSet ν μ → ‖s.2.1‖ ≠ 0 → Integrable
      (fun w ↦ (diffEntropy (κ₁ w ∗
        gaussianReal 0 (fadingEffEavesNoise μ s).toNNReal)).toReal) μQX₂) :
    ∃ α_c : ℝ, 0 ≤ α_c ∧ α_c ≤ 1 ∧ (s ∉ fadingFavSet ν μ → α_c = 1) ∧
      fadingCoordWeightedMI ν μ γ₁ s μQX₂ κ₁ ≤
        2⁻¹ * (fadingInstCommonRate ν μ s (α_c * p₁) ((1 - α_c) * p₁) p₂ +
          γ₁ * fadingInstSecrecyRate ν μ s ((1 - α_c) * p₁)) * Real.log 2 := by
  have hν_eff : 0 < fadingEffDestNoise ν := by rw [fadingEffDestNoise_def]; linarith
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  by_cases hs : s ∈ fadingFavSet ν μ
  · by_cases hg₁ : ‖s.2.1‖ ≠ 0
    · obtain ⟨α_c, hα0, hα1, hbd⟩ := converse_fav_coupled_bound hX₁ hX₂ hγ hν_eff
        ((mem_fadingFavSet_iff_eff_noise_lt hν hμ hg₁).mp hs) hp₁ hp₂ (hEnt_ν hs) (hEnt_μ hs hg₁)
      refine ⟨α_c, hα0, hα1, fun hns ↦ False.elim (hns hs), ?_⟩
      rw [fadingCoordWeightedMI_of_mem_ne_zero ν μ γ₁ hs hg₁]
      have hcomm_eq := subchannelCommonRateNats_eq_half_fadingInstCommonRate (ν := ν) (μ := μ)
        (s := s) hα0 hp₁_nn hp₂_nn (fun hns ↦ False.elim (hns hs))
      have hconf_eq : subchannelConfRateNats (fadingEffDestNoise ν) (fadingEffEavesNoise μ s)
          ((1 - α_c) * (p₁ * ‖s.1.1‖ ^ 2 / 2)) =
          2⁻¹ * fadingInstSecrecyRate ν μ s ((1 - α_c) * p₁) * Real.log 2 := by
        rw [fadingInstSecrecyRate_eq_two_mul_subchannelConfRate hs hν hμ hg₁,
          subchannelConfRate_eq_div_log_two]
        have hb_eq : (1 - α_c) * p₁ * ‖s.1.1‖ ^ 2 / 2 = (1 - α_c) * (p₁ * ‖s.1.1‖ ^ 2 / 2) := by
          ring
        rw [hb_eq]; field_simp [hlog2]
      rw [hcomm_eq, hconf_eq] at hbd; linarith
    · push Not at hg₁
      obtain ⟨α_c, hα0, hα1, hbd⟩ := converse_fav_zero_eaves_bound hX₁ hX₂ (γ₁ := γ₁) hν_eff
        hp₁ hp₂ (hEnt_ν hs)
      refine ⟨α_c, hα0, hα1, fun hns ↦ False.elim (hns hs), ?_⟩
      rw [fadingCoordWeightedMI_of_mem_eq_zero ν μ γ₁ hs hg₁]
      have hcomm_eq := subchannelCommonRateNats_eq_half_fadingInstCommonRate (ν := ν) (μ := μ)
        (s := s) hα0 hp₁_nn hp₂_nn (fun hns ↦ False.elim (hns hs))
      have hconf_eq : 2⁻¹ * Real.log (1 + (1 - α_c) * (p₁ * ‖s.1.1‖ ^ 2 / 2) /
          fadingEffDestNoise ν) =
          2⁻¹ * fadingInstSecrecyRate ν μ s ((1 - α_c) * p₁) * Real.log 2 := by
        rw [fadingInstSecrecyRate_eq_of_eaves_zero hs hν hg₁]
        have hb_eq : (1 - α_c) * p₁ * ‖s.1.1‖ ^ 2 / 2 = (1 - α_c) * (p₁ * ‖s.1.1‖ ^ 2 / 2) := by
          ring
        rw [hb_eq]; field_simp [hlog2]
      rw [hcomm_eq, hconf_eq] at hbd; linarith
  · refine ⟨1, zero_le_one, le_rfl, fun _ ↦ rfl, ?_⟩
    have := isProbabilityMeasure_sumLaw μQX₂ κ₁
    rw [fadingCoordWeightedMI_of_not_mem ν μ γ₁ hs, sub_self, zero_mul, one_mul,
      fadingInstSecrecyRate_zero, mul_zero, add_zero]
    have hbd := converse_unfav_subchannel_bound (memLp_id_sumLaw hX₁ hX₂)
      (by positivity : 0 ≤ p₁ * ‖s.1.1‖ ^ 2 / 2) (by positivity : 0 ≤ p₂ * ‖s.1.2‖ ^ 2 / 2)
      hν_eff (variance_sumLaw_le_unfav hX₁ hX₂ hp₁ hp₂)
    have hcomm_eq := subchannelCommonRateNats_eq_half_fadingInstCommonRate (ν := ν) (μ := μ)
      (s := s) zero_le_one hp₁_nn hp₂_nn (fun _ ↦ by ring)
    simp only [sub_self, one_mul, zero_mul] at hcomm_eq
    linarith


end Papers.arxiv_0910_4613
