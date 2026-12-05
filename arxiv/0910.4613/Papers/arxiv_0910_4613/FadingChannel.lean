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

public import PaperLib.InformationTheory.GaussianChannel
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Fading Cognitive Multiple-Access Channels With Confidential Messages (Sections IV & V)

Formalization of the Section IV channel model, Corollary 1 (Eqs. 28–29), the complex
Gaussian mutual information and coherent phase-alignment achievability bridge, and Section V
Rayleigh-fading comparative statics of Ruoheng Liu, Yingbin Liang, and H. Vincent Poor,
*"Fading Cognitive Multiple-Access Channels With Confidential Messages"* (`arXiv:0910.4613v1`),
under standard Lean axioms. Corollary 2 optimal power allocation is in
`Papers.arxiv_0910_4613.FadingOptimization`.
-/

public section

namespace Papers.arxiv_0910_4613

open InformationTheory MeasureTheory ProbabilityTheory Real Set

/-! ### Section IV: Complex Fading CMAC-CM Model and Favorable Fading State Set -/

/-- Complex fading state `((h₁, h₂), (g₁, g₂)) : (ℂ × ℂ) × (ℂ × ℂ)`. -/
abbrev FadingState : Type := (ℂ × ℂ) × (ℂ × ℂ)

/-- Destination output law $Y = h_1 X_1 + h_2 X_2 + Z$, $Z \sim \mathcal{CN}(0, \nu)$. -/
noncomputable def fadingDestOutputLaw (s : FadingState) (ν : ℝ) (x₁ x₂ : ℂ) : Measure ℂ :=
  complexGaussian1D (s.1.1 * x₁ + s.1.2 * x₂) ν

/-- Definitional unfolding of `fadingDestOutputLaw`. -/
theorem fadingDestOutputLaw_def (s : FadingState) (ν : ℝ) (x₁ x₂ : ℂ) :
    fadingDestOutputLaw s ν x₁ x₂ = complexGaussian1D (s.1.1 * x₁ + s.1.2 * x₂) ν := by rfl

/-- User-2 output law $Y_2 = g_1 X_1 + g_2 X_2 + Z_2$, $Z_2 \sim \mathcal{CN}(0, \mu)$. -/
noncomputable def fadingEavesOutputLaw (s : FadingState) (μ : ℝ) (x₁ x₂ : ℂ) : Measure ℂ :=
  complexGaussian1D (s.2.1 * x₁ + s.2.2 * x₂) μ

/-- Definitional unfolding of `fadingEavesOutputLaw`. -/
theorem fadingEavesOutputLaw_def (s : FadingState) (μ : ℝ) (x₁ x₂ : ℂ) :
    fadingEavesOutputLaw s μ x₁ x₂ = complexGaussian1D (s.2.1 * x₁ + s.2.2 * x₂) μ := by rfl

/-- When $X_2 = 0$, `fadingDestOutputLaw` coincides with `complexAWGNKernel s.1.1 ν x₁`. -/
@[simp, grind =]
theorem fadingDestOutputLaw_zero_right (s : FadingState) (ν : ℝ) (x₁ : ℂ) :
    fadingDestOutputLaw s ν x₁ 0 = complexAWGNKernel s.1.1 ν x₁ := by simp [fadingDestOutputLaw_def]

/-- When $X_2 = 0$, `fadingEavesOutputLaw` coincides with `complexAWGNKernel s.2.1 μ x₁`. -/
@[simp, grind =]
theorem fadingEavesOutputLaw_zero_right (s : FadingState) (μ : ℝ) (x₁ : ℂ) :
    fadingEavesOutputLaw s μ x₁ 0 = complexAWGNKernel s.2.1 μ x₁ := by
  simp [fadingEavesOutputLaw_def]

/-- Favorable fading state set
$\mathcal{A}(\nu, \mu) = \{(\underline{h}, \underline{g}) : \|h_1\|^2 / \nu > \|g_1\|^2 / \mu\}$. -/
def fadingFavSet (ν μ : ℝ) : Set FadingState := {s | ‖s.2.1‖ ^ 2 / μ < ‖s.1.1‖ ^ 2 / ν}

/-- Definitional unfolding of `fadingFavSet`. -/
theorem fadingFavSet_def (ν μ : ℝ) :
    fadingFavSet ν μ = {s : FadingState | ‖s.2.1‖ ^ 2 / μ < ‖s.1.1‖ ^ 2 / ν} := by rfl

/-- Membership characterization for `fadingFavSet`. -/
@[simp, grind =]
theorem mem_fadingFavSet_iff (ν μ : ℝ) (s : FadingState) :
    s ∈ fadingFavSet ν μ ↔ ‖s.2.1‖ ^ 2 / μ < ‖s.1.1‖ ^ 2 / ν := by rfl

/-- Every favorable state `s ∈ fadingFavSet ν μ` with `0 < ν, 0 < μ` satisfies `0 < ‖s.1.1‖ ^ 2`. -/
theorem norm_sq_h1_pos_of_mem_fadingFavSet {ν μ : ℝ} {s : FadingState}
    (hs : s ∈ fadingFavSet ν μ) (hν : 0 < ν) (hμ : 0 < μ) : 0 < ‖s.1.1‖ ^ 2 := by
  rw [mem_fadingFavSet_iff] at hs
  exact (div_pos_iff_of_pos_right hν).mp (lt_of_le_of_lt (div_nonneg (sq_nonneg _) hμ.le) hs)

/-- Cross-multiplied characterization of `s ∈ fadingFavSet ν μ` when `0 < ν` and `0 < μ`. -/
theorem mem_fadingFavSet_iff_mul_lt {ν μ : ℝ} {s : FadingState} (hν : 0 < ν) (hμ : 0 < μ) :
    s ∈ fadingFavSet ν μ ↔ ν * ‖s.2.1‖ ^ 2 < μ * ‖s.1.1‖ ^ 2 := by
  rw [mem_fadingFavSet_iff, div_lt_div_iff₀ hμ hν, mul_comm _ ν, mul_comm _ μ]

/-! ### Corollary 1: Coherent Combining Power, Instantaneous Rates, and Ergodic Capacity Region -/

/-- Coherent combining power
$\chi(\underline{h},\underline{g}) = (\sqrt{a}\|h_1\| + \sqrt{p_2}\|h_2\|)^2$. -/
noncomputable def fadingChi (s : FadingState) (a p₂ : ℝ) : ℝ := (√a * ‖s.1.1‖ + √p₂ * ‖s.1.2‖) ^ 2

/-- Definitional unfolding of `fadingChi`. -/
theorem fadingChi_def (s : FadingState) (a p₂ : ℝ) :
    fadingChi s a p₂ = (√a * ‖s.1.1‖ + √p₂ * ‖s.1.2‖) ^ 2 := by rfl

/-- `fadingChi` is always nonnegative. -/
theorem fadingChi_nonneg (s : FadingState) (a p₂ : ℝ) : 0 ≤ fadingChi s a p₂ := sq_nonneg _

/-- `fadingChi` vanishes at zero power `(0, 0)`. -/
@[simp, grind =]
theorem fadingChi_zero (s : FadingState) : fadingChi s 0 0 = 0 := by simp [fadingChi_def]

/-- Instantaneous per-state confidential rate bound in bits per complex channel use. -/
noncomputable def fadingInstSecrecyRate (ν μ : ℝ) (s : FadingState) (b : ℝ) : ℝ := by
  classical
  exact if s ∈ fadingFavSet ν μ then
    Real.logb 2 (1 + b * ‖s.1.1‖ ^ 2 / ν) - Real.logb 2 (1 + b * ‖s.2.1‖ ^ 2 / μ) else 0

/-- Evaluation of `fadingInstSecrecyRate` on `s ∈ fadingFavSet ν μ`. -/
theorem fadingInstSecrecyRate_of_mem {ν μ : ℝ} {s : FadingState}
    (hs : s ∈ fadingFavSet ν μ) (b : ℝ) :
    fadingInstSecrecyRate ν μ s b =
      Real.logb 2 (1 + b * ‖s.1.1‖ ^ 2 / ν) - Real.logb 2 (1 + b * ‖s.2.1‖ ^ 2 / μ) := by
  simp [fadingInstSecrecyRate, hs]

/-- Evaluation of `fadingInstSecrecyRate` on `s ∉ fadingFavSet ν μ`. -/
theorem fadingInstSecrecyRate_of_not_mem {ν μ : ℝ} {s : FadingState}
    (hs : s ∉ fadingFavSet ν μ) (b : ℝ) : fadingInstSecrecyRate ν μ s b = 0 := by
  simp [fadingInstSecrecyRate, hs]

/-- Bridge between `fadingInstSecrecyRate` on `fadingFavSet` and complex AWGN capacities. -/
theorem fadingInstSecrecyRate_eq_sub_complexAWGNCapacityBits {ν μ : ℝ} {s : FadingState}
    (hs : s ∈ fadingFavSet ν μ) (b : ℝ) :
    fadingInstSecrecyRate ν μ s b =
      complexAWGNCapacityBits s.1.1 b ν - complexAWGNCapacityBits s.2.1 b μ := by
  rw [fadingInstSecrecyRate_of_mem hs, complexAWGNCapacityBits_def, complexAWGNCapacityBits_def]

/-- `fadingInstSecrecyRate` vanishes when $b = 0$. -/
@[simp, grind =]
theorem fadingInstSecrecyRate_zero (ν μ : ℝ) (s : FadingState) :
    fadingInstSecrecyRate ν μ s 0 = 0 := by
  by_cases hs : s ∈ fadingFavSet ν μ <;> simp [fadingInstSecrecyRate, hs]

/-- `fadingInstSecrecyRate` is nonnegative for all `0 < μ` and `0 ≤ b`. -/
theorem fadingInstSecrecyRate_nonneg {ν μ : ℝ} (hμ : 0 < μ)
    (s : FadingState) {b : ℝ} (hb : 0 ≤ b) : 0 ≤ fadingInstSecrecyRate ν μ s b := by
  by_cases hs : s ∈ fadingFavSet ν μ
  · rw [fadingInstSecrecyRate_of_mem hs, sub_nonneg]
    refine Real.logb_le_logb_of_le one_lt_two (by positivity) ?_
    have hmul := mul_le_mul_of_nonneg_left ((mem_fadingFavSet_iff ν μ s).mp hs).le hb
    linarith [mul_div_assoc' b (‖s.2.1‖ ^ 2) μ, mul_div_assoc' b (‖s.1.1‖ ^ 2) ν]
  · rw [fadingInstSecrecyRate_of_not_mem hs]

/-- Instantaneous per-state common rate bound in bits per complex channel use. -/
noncomputable def fadingInstCommonRate (ν μ : ℝ) (s : FadingState) (a b p₂ : ℝ) : ℝ :=
  by classical exact
    if s ∈ fadingFavSet ν μ then Real.logb 2 (1 + fadingChi s a p₂ / (b * ‖s.1.1‖ ^ 2 + ν))
    else Real.logb 2 (1 + fadingChi s a p₂ / ν)

/-- Evaluation of `fadingInstCommonRate` on `s ∈ fadingFavSet ν μ`. -/
theorem fadingInstCommonRate_of_mem {ν μ : ℝ} {s : FadingState}
    (hs : s ∈ fadingFavSet ν μ) (a b p₂ : ℝ) :
    fadingInstCommonRate ν μ s a b p₂ =
      Real.logb 2 (1 + fadingChi s a p₂ / (b * ‖s.1.1‖ ^ 2 + ν)) := by
  simp [fadingInstCommonRate, hs]

/-- Evaluation of `fadingInstCommonRate` on `s ∉ fadingFavSet ν μ`. -/
theorem fadingInstCommonRate_of_not_mem {ν μ : ℝ} {s : FadingState}
    (hs : s ∉ fadingFavSet ν μ) (a b p₂ : ℝ) :
    fadingInstCommonRate ν μ s a b p₂ = Real.logb 2 (1 + fadingChi s a p₂ / ν) := by
  simp [fadingInstCommonRate, hs]

/-- Whenever $b = 0$ on $\mathcal{A}^c$, `fadingInstCommonRate` has uniform denominator
`b * ‖s.1.1‖ ^ 2 + ν`. -/
theorem fadingInstCommonRate_eq_of_compl_zero {ν μ : ℝ} {s : FadingState} {a b p₂ : ℝ}
    (hb0 : s ∉ fadingFavSet ν μ → b = 0) :
    fadingInstCommonRate ν μ s a b p₂ =
      Real.logb 2 (1 + fadingChi s a p₂ / (b * ‖s.1.1‖ ^ 2 + ν)) := by
  by_cases hs : s ∈ fadingFavSet ν μ
  · exact fadingInstCommonRate_of_mem hs a b p₂
  · rw [fadingInstCommonRate_of_not_mem hs, hb0 hs, zero_mul, zero_add]

/-- `fadingInstCommonRate` vanishes at zero common power `(a, p₂) = (0, 0)`. -/
@[simp, grind =]
theorem fadingInstCommonRate_zero (ν μ : ℝ) (s : FadingState) (b : ℝ) :
    fadingInstCommonRate ν μ s 0 b 0 = 0 := by
  by_cases hs : s ∈ fadingFavSet ν μ <;> simp [fadingInstCommonRate, hs]

/-- `fadingInstCommonRate` is nonnegative for all `0 < ν` and `0 ≤ b`. -/
theorem fadingInstCommonRate_nonneg {ν : ℝ} (hν : 0 < ν) (μ : ℝ)
    (s : FadingState) (a : ℝ) {b : ℝ} (hb : 0 ≤ b) (p₂ : ℝ) :
    0 ≤ fadingInstCommonRate ν μ s a b p₂ := by
  have hchi := fadingChi_nonneg s a p₂
  by_cases hs : s ∈ fadingFavSet ν μ
  · rw [fadingInstCommonRate_of_mem hs]
    exact Real.logb_nonneg one_lt_two (le_add_of_nonneg_right (by positivity))
  · rw [fadingInstCommonRate_of_not_mem hs]
    exact Real.logb_nonneg one_lt_two (le_add_of_nonneg_right (by positivity))

/-- Admissible state-dependent power allocations $\mathcal{P}$. -/
def fadingPowerSet (μState : Measure FadingState) (ν μ P₁ P₂ : ℝ) :
    Set (FadingState → ℝ × ℝ × ℝ) :=
  {p | (∀ s, 0 ≤ (p s).1 ∧ 0 ≤ (p s).2.1 ∧ 0 ≤ (p s).2.2) ∧
    (∀ s, s ∉ fadingFavSet ν μ → (p s).2.1 = 0) ∧
    Integrable (fun s ↦ (p s).1) μState ∧ Integrable (fun s ↦ (p s).2.1) μState ∧
    Integrable (fun s ↦ (p s).2.2) μState ∧
    Integrable (fun s ↦ fadingInstSecrecyRate ν μ s (p s).2.1) μState ∧
    Integrable (fun s ↦ fadingInstCommonRate ν μ s (p s).1 (p s).2.1 (p s).2.2) μState ∧
    (∫ s, ((p s).1 + (p s).2.1) ∂μState) ≤ P₁ ∧ (∫ s, (p s).2.2 ∂μState) ≤ P₂}

/-- Definitional unfolding of `fadingPowerSet`. -/
theorem fadingPowerSet_def (μState : Measure FadingState) (ν μ P₁ P₂ : ℝ) :
    fadingPowerSet μState ν μ P₁ P₂ =
      {p | (∀ s, 0 ≤ (p s).1 ∧ 0 ≤ (p s).2.1 ∧ 0 ≤ (p s).2.2) ∧
        (∀ s, s ∉ fadingFavSet ν μ → (p s).2.1 = 0) ∧
        Integrable (fun s ↦ (p s).1) μState ∧ Integrable (fun s ↦ (p s).2.1) μState ∧
        Integrable (fun s ↦ (p s).2.2) μState ∧
        Integrable (fun s ↦ fadingInstSecrecyRate ν μ s (p s).2.1) μState ∧
        Integrable (fun s ↦ fadingInstCommonRate ν μ s (p s).1 (p s).2.1 (p s).2.2) μState ∧
        (∫ s, ((p s).1 + (p s).2.1) ∂μState) ≤ P₁ ∧ (∫ s, (p s).2.2 ∂μState) ≤ P₂} := by rfl

/-- Membership characterization for `fadingPowerSet`. -/
@[simp, grind =]
theorem mem_fadingPowerSet_iff (μState : Measure FadingState) (ν μ P₁ P₂ : ℝ)
    (p : FadingState → ℝ × ℝ × ℝ) :
    p ∈ fadingPowerSet μState ν μ P₁ P₂ ↔
      (∀ s, 0 ≤ (p s).1 ∧ 0 ≤ (p s).2.1 ∧ 0 ≤ (p s).2.2) ∧
        (∀ s, s ∉ fadingFavSet ν μ → (p s).2.1 = 0) ∧
        Integrable (fun s ↦ (p s).1) μState ∧ Integrable (fun s ↦ (p s).2.1) μState ∧
        Integrable (fun s ↦ (p s).2.2) μState ∧
        Integrable (fun s ↦ fadingInstSecrecyRate ν μ s (p s).2.1) μState ∧
        Integrable (fun s ↦ fadingInstCommonRate ν μ s (p s).1 (p s).2.1 (p s).2.2) μState ∧
        (∫ s, ((p s).1 + (p s).2.1) ∂μState) ≤ P₁ ∧ (∫ s, (p s).2.2 ∂μState) ≤ P₂ := by rfl

/-- The zero power allocation belongs to `fadingPowerSet` whenever `0 ≤ P₁` and `0 ≤ P₂`. -/
theorem zero_mem_fadingPowerSet (μState : Measure FadingState) (ν μ : ℝ)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    (fun _ : FadingState ↦ ((0 : ℝ), (0 : ℝ), (0 : ℝ))) ∈ fadingPowerSet μState ν μ P₁ P₂ := by
  refine ⟨fun _ ↦ ⟨le_rfl, le_rfl, le_rfl⟩, fun _ _ ↦ rfl, integrable_zero _ _ _,
    integrable_zero _ _ _, integrable_zero _ _ _, by simp [fadingInstSecrecyRate_zero],
    by simp [fadingInstCommonRate_zero], by simpa using hP₁, by simpa using hP₂⟩

/-- Monotonicity of `fadingPowerSet` in the average power budgets `(P₁, P₂)`. -/
theorem fadingPowerSet_mono (μState : Measure FadingState) (ν μ : ℝ)
    {P₁ P₁' P₂ P₂' : ℝ} (h₁ : P₁ ≤ P₁') (h₂ : P₂ ≤ P₂') :
    fadingPowerSet μState ν μ P₁ P₂ ⊆ fadingPowerSet μState ν μ P₁' P₂' := by
  rintro p ⟨hnn, hb0, ha, hb, hp2, hr1, hr0, hpow1, hpow2⟩
  exact ⟨hnn, hb0, ha, hb, hp2, hr1, hr0, hpow1.trans h₁, hpow2.trans h₂⟩

/-- Ergodic secrecy capacity region $\mathcal{C}_s^{[\mathrm{F}]}$ of the complex fading CMAC-CM. -/
def fadingSecrecyCapacityRegion (μState : Measure FadingState) (ν μ P₁ P₂ : ℝ) : Set (ℝ × ℝ) :=
  {R : ℝ × ℝ | 0 ≤ R.1 ∧ 0 ≤ R.2 ∧ ∃ p ∈ fadingPowerSet μState ν μ P₁ P₂,
    R.2 ≤ (∫ s, fadingInstSecrecyRate ν μ s (p s).2.1 ∂μState) ∧
    R.1 ≤ (∫ s, fadingInstCommonRate ν μ s (p s).1 (p s).2.1 (p s).2.2 ∂μState)}

/-- Definitional unfolding of `fadingSecrecyCapacityRegion`. -/
theorem fadingSecrecyCapacityRegion_def (μState : Measure FadingState) (ν μ P₁ P₂ : ℝ) :
    fadingSecrecyCapacityRegion μState ν μ P₁ P₂ =
      {R : ℝ × ℝ | 0 ≤ R.1 ∧ 0 ≤ R.2 ∧ ∃ p ∈ fadingPowerSet μState ν μ P₁ P₂,
        R.2 ≤ (∫ s, fadingInstSecrecyRate ν μ s (p s).2.1 ∂μState) ∧
        R.1 ≤ (∫ s, fadingInstCommonRate ν μ s (p s).1 (p s).2.1 (p s).2.2 ∂μState)} := by rfl

/-- Membership characterization for `fadingSecrecyCapacityRegion`. -/
@[simp, grind =]
theorem mem_fadingSecrecyCapacityRegion_iff (μState : Measure FadingState)
    (ν μ P₁ P₂ : ℝ) (R : ℝ × ℝ) :
    R ∈ fadingSecrecyCapacityRegion μState ν μ P₁ P₂ ↔
      0 ≤ R.1 ∧ 0 ≤ R.2 ∧ ∃ p ∈ fadingPowerSet μState ν μ P₁ P₂,
        R.2 ≤ (∫ s, fadingInstSecrecyRate ν μ s (p s).2.1 ∂μState) ∧
        R.1 ≤ (∫ s, fadingInstCommonRate ν μ s (p s).1 (p s).2.1 (p s).2.2 ∂μState) := by rfl

/-- Set-integral representation of the ergodic confidential rate bound over $\mathcal{A}$. -/
theorem integral_fadingInstSecrecyRate_eq_setIntegral (μState : Measure FadingState)
    (ν μ : ℝ) (hA : MeasurableSet (fadingFavSet ν μ)) (b : FadingState → ℝ) :
    (∫ s, fadingInstSecrecyRate ν μ s (b s) ∂μState) =
      ∫ s in fadingFavSet ν μ, (Real.logb 2 (1 + b s * ‖s.1.1‖ ^ 2 / ν) -
        Real.logb 2 (1 + b s * ‖s.2.1‖ ^ 2 / μ)) ∂μState := by
  rw [← integral_indicator hA]; refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  by_cases hs : s ∈ fadingFavSet ν μ <;> simp [fadingInstSecrecyRate, hs]

/-- Decomposition of the ergodic common rate bound into set integrals over $\mathcal{A}$ and
$\mathcal{A}^c$. -/
theorem integral_fadingInstCommonRate_eq_add_setIntegral (μState : Measure FadingState)
    (ν μ : ℝ) (hA : MeasurableSet (fadingFavSet ν μ)) {p : FadingState → ℝ × ℝ × ℝ}
    (hint : Integrable (fun s ↦ fadingInstCommonRate ν μ s (p s).1 (p s).2.1 (p s).2.2) μState) :
    (∫ s, fadingInstCommonRate ν μ s (p s).1 (p s).2.1 (p s).2.2 ∂μState) =
      (∫ s in fadingFavSet ν μ,
        Real.logb 2 (1 + fadingChi s (p s).1 (p s).2.2 / ((p s).2.1 * ‖s.1.1‖ ^ 2 + ν)) ∂μState) +
      (∫ s in (fadingFavSet ν μ)ᶜ,
        Real.logb 2 (1 + fadingChi s (p s).1 (p s).2.2 / ν) ∂μState) := by
  rw [← integral_add_compl hA hint]
  exact congrArg₂ (· + ·) (setIntegral_congr_fun hA fun s hs ↦ fadingInstCommonRate_of_mem hs _ _ _)
    (setIntegral_congr_fun hA.compl fun s hs ↦ fadingInstCommonRate_of_not_mem hs _ _ _)

/-- Nonnegativity of the ergodic confidential and common rate bounds on `fadingPowerSet`. -/
theorem integral_fadingRates_nonneg (μState : Measure FadingState) {ν μ P₁ P₂ : ℝ}
    (hν : 0 < ν) (hμ : 0 < μ) {p : FadingState → ℝ × ℝ × ℝ}
    (hp : p ∈ fadingPowerSet μState ν μ P₁ P₂) :
    0 ≤ (∫ s, fadingInstSecrecyRate ν μ s (p s).2.1 ∂μState) ∧
      0 ≤ (∫ s, fadingInstCommonRate ν μ s (p s).1 (p s).2.1 (p s).2.2 ∂μState) :=
  ⟨integral_nonneg fun s ↦ fadingInstSecrecyRate_nonneg hμ s (hp.1 s).2.1,
    integral_nonneg fun s ↦ fadingInstCommonRate_nonneg hν μ s (p s).1 (hp.1 s).2.1 (p s).2.2⟩

/-- The zero rate pair `(0, 0)` belongs to `fadingSecrecyCapacityRegion` for `0 ≤ P₁, 0 ≤ P₂`. -/
theorem zero_mem_fadingSecrecyCapacityRegion (μState : Measure FadingState) (ν μ : ℝ)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    ((0 : ℝ), (0 : ℝ)) ∈ fadingSecrecyCapacityRegion μState ν μ P₁ P₂ :=
  ⟨le_rfl, le_rfl, fun _ ↦ (0, 0, 0), zero_mem_fadingPowerSet μState ν μ hP₁ hP₂,
    by simp [fadingInstSecrecyRate_zero], by simp [fadingInstCommonRate_zero]⟩

/-- Monotonicity of `fadingSecrecyCapacityRegion` in the power budgets `(P₁, P₂)`. -/
theorem fadingSecrecyCapacityRegion_mono (μState : Measure FadingState) (ν μ : ℝ)
    {P₁ P₁' P₂ P₂' : ℝ} (h₁ : P₁ ≤ P₁') (h₂ : P₂ ≤ P₂') :
    fadingSecrecyCapacityRegion μState ν μ P₁ P₂ ⊆
      fadingSecrecyCapacityRegion μState ν μ P₁' P₂' := by
  rintro R ⟨hR0, hR1, p, hp, hle1, hle0⟩
  exact ⟨hR0, hR1, p, fadingPowerSet_mono μState ν μ h₁ h₂ hp, hle1, hle0⟩

/-! ### Complex Gaussian Mutual Information & Coherent Phase-Alignment Bridge (Corollary 1) -/

/-- Unit-modulus coherent phase-alignment factor $u(h) = h^* / \|h\|$ ($1$ if $h = 0$). -/
noncomputable def fadingAlignPhase (h : ℂ) : ℂ := if h = 0 then 1 else star h / (‖h‖ : ℂ)

/-- Definitional unfolding of `fadingAlignPhase`. -/
theorem fadingAlignPhase_def (h : ℂ) :
    fadingAlignPhase h = if h = 0 then 1 else star h / (‖h‖ : ℂ) := by rfl

/-- `fadingAlignPhase h` has unit modulus for every complex channel gain `h`. -/
@[simp, grind =]
theorem norm_fadingAlignPhase (h : ℂ) : ‖fadingAlignPhase h‖ = 1 := by
  rw [fadingAlignPhase_def]; split_ifs with hh
  · simp
  · rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg h),
      div_self (norm_ne_zero_iff.mpr hh)]

/-- Multiplying a complex gain `h` by `fadingAlignPhase h` aligns it onto `[0, ∞)` at `‖h‖`. -/
@[simp, grind =]
theorem mul_fadingAlignPhase (h : ℂ) : h * fadingAlignPhase h = (‖h‖ : ℂ) := by
  rw [fadingAlignPhase_def]; split_ifs with hh
  · simp [hh]
  · rw [mul_div_assoc', Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, sq,
      Complex.ofReal_mul,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hh))]

/-- **Coherent phase-alignment identity**: aligned unit phases achieve `fadingChi s a p₂`. -/
theorem norm_sq_coherent_align_eq_fadingChi (s : FadingState) (a p₂ : ℝ) :
    ‖s.1.1 * ((√a : ℂ) * fadingAlignPhase s.1.1) +
        s.1.2 * ((√p₂ : ℂ) * fadingAlignPhase s.1.2)‖ ^ 2 = fadingChi s a p₂ := by
  have h1 : s.1.1 * ((√a : ℂ) * fadingAlignPhase s.1.1) = ((√a * ‖s.1.1‖ : ℝ) : ℂ) := by
    rw [mul_left_comm, mul_fadingAlignPhase, Complex.ofReal_mul]
  have h2 : s.1.2 * ((√p₂ : ℂ) * fadingAlignPhase s.1.2) = ((√p₂ * ‖s.1.2‖ : ℝ) : ℂ) := by
    rw [mul_left_comm, mul_fadingAlignPhase, Complex.ofReal_mul]
  rw [h1, h2, ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    fadingChi_def]

/-- **Optimality of coherent phase alignment**: any complex coefficients with `‖c₁‖ ^ 2 ≤ a` and
`‖c₂‖ ^ 2 ≤ p₂` satisfy `‖s.1.1 * c₁ + s.1.2 * c₂‖ ^ 2 ≤ fadingChi s a p₂`. -/
theorem norm_sq_coherent_combine_le_fadingChi (s : FadingState) {a p₂ : ℝ} {c₁ c₂ : ℂ}
    (hc₁ : ‖c₁‖ ^ 2 ≤ a) (hc₂ : ‖c₂‖ ^ 2 ≤ p₂) :
    ‖s.1.1 * c₁ + s.1.2 * c₂‖ ^ 2 ≤ fadingChi s a p₂ := by
  have h1 := Real.le_sqrt_of_sq_le hc₁; have h2 := Real.le_sqrt_of_sq_le hc₂
  have htri : ‖s.1.1 * c₁ + s.1.2 * c₂‖ ≤ √a * ‖s.1.1‖ + √p₂ * ‖s.1.2‖ :=
    (norm_add_le _ _).trans <| by
      rw [norm_mul, norm_mul, mul_comm ‖s.1.1‖, mul_comm ‖s.1.2‖]; gcongr
  rw [fadingChi_def]; exact pow_le_pow_left₀ (norm_nonneg _) htri 2

/-- Existential coherent phase alignment: unit phases meet exact power constraints and achieve
`fadingChi s a p₂`. -/
theorem exists_coherent_phase_align_eq_fadingChi (s : FadingState) {a p₂ : ℝ}
    (ha : 0 ≤ a) (hp₂ : 0 ≤ p₂) :
    ∃ u₁ u₂ : ℂ, ‖u₁‖ ≤ 1 ∧ ‖u₂‖ ≤ 1 ∧
      ‖(√a : ℂ) * u₁‖ ^ 2 = a ∧ ‖(√p₂ : ℂ) * u₂‖ ^ 2 = p₂ ∧
      ‖s.1.1 * ((√a : ℂ) * u₁) + s.1.2 * ((√p₂ : ℂ) * u₂)‖ ^ 2 = fadingChi s a p₂ :=
  ⟨fadingAlignPhase s.1.1, fadingAlignPhase s.1.2, (norm_fadingAlignPhase _).le,
    (norm_fadingAlignPhase _).le, by simp [Complex.norm_real, Real.sq_sqrt ha],
    by simp [Complex.norm_real, Real.sq_sqrt hp₂], norm_sq_coherent_align_eq_fadingChi s a p₂⟩

/-- **Confidential-layer complex Gaussian mutual information bridge**: on `s ∈ fadingFavSet ν μ`,
the mutual information difference in bits under `complexGaussian1D 0 b` equals
`fadingInstSecrecyRate ν μ s b`. -/
theorem toReal_channelMutualInfo_sub_eq_fadingInstSecrecyRate {ν μ : ℝ} {s : FadingState}
    (hs : s ∈ fadingFavSet ν μ) (hν : 0 < ν) (hμ : 0 < μ) {b : ℝ} (hb : 0 ≤ b) :
    (channelMutualInfo (complexGaussian1D 0 b) (complexAWGNKernel s.1.1 ν)).toReal / Real.log 2 -
      (channelMutualInfo (complexGaussian1D 0 b) (complexAWGNKernel s.2.1 μ)).toReal / Real.log 2 =
      fadingInstSecrecyRate ν μ s b := by
  rw [toReal_channelMutualInfo_complexGaussian1D_complexAWGNKernel_div_log_two s.1.1 hb hν,
    toReal_channelMutualInfo_complexGaussian1D_complexAWGNKernel_div_log_two s.2.1 hb hμ,
    fadingInstSecrecyRate_eq_sub_complexAWGNCapacityBits hs b]

/-- Effective noise law at the destination when $X_1' \sim \mathcal{CN}(0, b)$ is treated as
independent additive interference during common-message decoding. -/
theorem comp_complexAWGNKernel_confidential_eq (s : FadingState) {ν b : ℝ}
    (hb : 0 ≤ b) (hν : 0 ≤ ν) :
    (complexAWGNKernel s.1.1 ν) ∘ₘ (complexGaussian1D 0 b) =
      complexGaussian1D 0 (b * ‖s.1.1‖ ^ 2 + ν) := by
  simpa using comp_complexAWGNKernel_complexGaussian1D s.1.1 0 hb hν

/-- **Common-layer complex Gaussian mutual information bridge**: coherent signal
`complexGaussian1D 0 (fadingChi s a p₂)` over effective noise `b * ‖s.1.1‖ ^ 2 + ν` achieves
`fadingInstCommonRate ν μ s a b p₂` (when `b = 0` on `(fadingFavSet ν μ)ᶜ`). -/
theorem toReal_channelMutualInfo_common_eq_fadingInstCommonRate {ν μ : ℝ} {s : FadingState}
    (hν : 0 < ν) {a b p₂ : ℝ} (hb : 0 ≤ b) (hb0 : s ∉ fadingFavSet ν μ → b = 0) :
    (channelMutualInfo (complexGaussian1D 0 (fadingChi s a p₂))
      (complexAWGNKernel 1 (b * ‖s.1.1‖ ^ 2 + ν))).toReal / Real.log 2 =
      fadingInstCommonRate ν μ s a b p₂ := by
  have hσ : 0 < b * ‖s.1.1‖ ^ 2 + ν := by positivity
  rw [toReal_channelMutualInfo_complexGaussian1D_complexAWGNKernel_div_log_two 1
      (fadingChi_nonneg s a p₂) hσ, complexAWGNCapacityBits_def,
    fadingInstCommonRate_eq_of_compl_zero hb0]; simp

/-- Superposition mutual information bound for arbitrary beamforming coefficients `c₁, c₂` with
`‖c₁‖ ^ 2 ≤ a` and `‖c₂‖ ^ 2 ≤ p₂`. -/
theorem toReal_channelMutualInfo_coherent_superposition_le {ν μ : ℝ} {s : FadingState}
    (hν : 0 < ν) {a b p₂ : ℝ} (hb : 0 ≤ b) (hb0 : s ∉ fadingFavSet ν μ → b = 0)
    {c₁ c₂ : ℂ} (hc₁ : ‖c₁‖ ^ 2 ≤ a) (hc₂ : ‖c₂‖ ^ 2 ≤ p₂) :
    (channelMutualInfo (complexGaussian1D 0 1)
      (complexAWGNKernel (s.1.1 * c₁ + s.1.2 * c₂) (b * ‖s.1.1‖ ^ 2 + ν))).toReal / Real.log 2 ≤
      fadingInstCommonRate ν μ s a b p₂ := by
  have hσ : 0 < b * ‖s.1.1‖ ^ 2 + ν := by positivity
  rw [toReal_channelMutualInfo_complexGaussian1D_complexAWGNKernel_div_log_two _ zero_le_one hσ,
    complexAWGNCapacityBits_def, one_mul, fadingInstCommonRate_eq_of_compl_zero hb0]
  have hle := norm_sq_coherent_combine_le_fadingChi s hc₁ hc₂
  exact Real.logb_le_logb_of_le one_lt_two (by positivity) (by gcongr)

/-- Coherent phase alignment achieves exact equality in the common-layer mutual information. -/
theorem toReal_channelMutualInfo_coherent_superposition_eq {ν μ : ℝ} {s : FadingState}
    (hν : 0 < ν) {a b p₂ : ℝ} (hb : 0 ≤ b) (hb0 : s ∉ fadingFavSet ν μ → b = 0) :
    (channelMutualInfo (complexGaussian1D 0 1)
      (complexAWGNKernel
        (s.1.1 * ((√a : ℂ) * fadingAlignPhase s.1.1) +
          s.1.2 * ((√p₂ : ℂ) * fadingAlignPhase s.1.2))
        (b * ‖s.1.1‖ ^ 2 + ν))).toReal / Real.log 2 =
      fadingInstCommonRate ν μ s a b p₂ := by
  have hσ : 0 < b * ‖s.1.1‖ ^ 2 + ν := by positivity
  rw [toReal_channelMutualInfo_complexGaussian1D_complexAWGNKernel_div_log_two _ zero_le_one hσ,
    complexAWGNCapacityBits_def, one_mul, norm_sq_coherent_align_eq_fadingChi s a p₂,
    fadingInstCommonRate_eq_of_compl_zero hb0]

/-! ### Section V: Rayleigh-Fading Comparative Statics (Figs. 4–6) -/

/-- Rayleigh-scaled fading state with power gains $(\sigma_1 u_1, \sigma_2 u_2, \sigma_3 u_3)$. -/
noncomputable def rayleighScaledState (σ₁ σ₂ σ₃ u₁ u₂ u₃ : ℝ) : FadingState :=
  (((√(σ₁ * u₁) : ℂ), (√(σ₂ * u₂) : ℂ)), ((√(σ₃ * u₃) : ℂ), 0))

/-- Definitional unfolding of `rayleighScaledState`. -/
theorem rayleighScaledState_def (σ₁ σ₂ σ₃ u₁ u₂ u₃ : ℝ) :
    rayleighScaledState σ₁ σ₂ σ₃ u₁ u₂ u₃ =
      (((√(σ₁ * u₁) : ℂ), (√(σ₂ * u₂) : ℂ)), ((√(σ₃ * u₃) : ℂ), 0)) := by rfl

/-- Squared destination gain $|h_1|^2$ of `rayleighScaledState`. -/
@[simp, grind =]
theorem norm_sq_h1_rayleighScaledState {σ₁ u₁ : ℝ} (hσ₁ : 0 ≤ σ₁) (hu₁ : 0 ≤ u₁)
    (σ₂ σ₃ u₂ u₃ : ℝ) : ‖(rayleighScaledState σ₁ σ₂ σ₃ u₁ u₂ u₃).1.1‖ ^ 2 = σ₁ * u₁ := by
  simp [rayleighScaledState_def, Complex.norm_real, Real.sq_sqrt (mul_nonneg hσ₁ hu₁)]

/-- Squared destination gain $|h_2|^2$ of `rayleighScaledState`. -/
@[simp, grind =]
theorem norm_sq_h2_rayleighScaledState {σ₂ u₂ : ℝ} (hσ₂ : 0 ≤ σ₂) (hu₂ : 0 ≤ u₂)
    (σ₁ σ₃ u₁ u₃ : ℝ) : ‖(rayleighScaledState σ₁ σ₂ σ₃ u₁ u₂ u₃).1.2‖ ^ 2 = σ₂ * u₂ := by
  simp [rayleighScaledState_def, Complex.norm_real, Real.sq_sqrt (mul_nonneg hσ₂ hu₂)]

/-- Squared eavesdropper gain $|g_1|^2$ of `rayleighScaledState`. -/
@[simp, grind =]
theorem norm_sq_g1_rayleighScaledState {σ₃ u₃ : ℝ} (hσ₃ : 0 ≤ σ₃) (hu₃ : 0 ≤ u₃)
    (σ₁ σ₂ u₁ u₂ : ℝ) : ‖(rayleighScaledState σ₁ σ₂ σ₃ u₁ u₂ u₃).2.1‖ ^ 2 = σ₃ * u₃ := by
  simp [rayleighScaledState_def, Complex.norm_real, Real.sq_sqrt (mul_nonneg hσ₃ hu₃)]

/-- **Comparative statics ($\sigma_1$ increases)**: favorable fading set expands. -/
theorem rayleigh_fadingFavSet_mono_sigma1 {σ₁ σ₁' σ₂ σ₃ u₁ u₂ u₃ ν μ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ : σ₁ ≤ σ₁') (hu₁ : 0 ≤ u₁) (hν : 0 < ν) :
    rayleighScaledState σ₁ σ₂ σ₃ u₁ u₂ u₃ ∈ fadingFavSet ν μ →
      rayleighScaledState σ₁' σ₂ σ₃ u₁ u₂ u₃ ∈ fadingFavSet ν μ := by
  intro hmem; rw [mem_fadingFavSet_iff, norm_sq_h1_rayleighScaledState hσ₁ hu₁] at hmem
  rw [mem_fadingFavSet_iff, norm_sq_h1_rayleighScaledState (hσ₁.trans hσ) hu₁]
  exact lt_of_lt_of_le hmem (by gcongr)

/-- **Comparative statics ($\sigma_1$ increases)**: $r_1$ is nondecreasing. -/
theorem rayleigh_fadingInstSecrecyRate_mono_sigma1 {σ₁ σ₁' σ₂ σ₃ u₁ u₂ u₃ ν μ b : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ : σ₁ ≤ σ₁') (hu₁ : 0 ≤ u₁) (hν : 0 < ν) (hμ : 0 < μ) (hb : 0 ≤ b) :
    fadingInstSecrecyRate ν μ (rayleighScaledState σ₁ σ₂ σ₃ u₁ u₂ u₃) b ≤
      fadingInstSecrecyRate ν μ (rayleighScaledState σ₁' σ₂ σ₃ u₁ u₂ u₃) b := by
  by_cases hs : rayleighScaledState σ₁ σ₂ σ₃ u₁ u₂ u₃ ∈ fadingFavSet ν μ
  · rw [fadingInstSecrecyRate_of_mem hs,
      fadingInstSecrecyRate_of_mem (rayleigh_fadingFavSet_mono_sigma1 hσ₁ hσ hu₁ hν hs),
      norm_sq_h1_rayleighScaledState hσ₁ hu₁, norm_sq_h1_rayleighScaledState (hσ₁.trans hσ) hu₁]
    dsimp only [rayleighScaledState]
    linarith [Real.logb_le_logb_of_le one_lt_two (by positivity)
      (by gcongr : 1 + b * (σ₁ * u₁) / ν ≤ 1 + b * (σ₁' * u₁) / ν)]
  · rw [fadingInstSecrecyRate_of_not_mem hs]; exact fadingInstSecrecyRate_nonneg hμ _ hb

/-- Strict confidential-rate improvement as $\sigma_1 < \sigma_1'$. -/
theorem rayleigh_fadingInstSecrecyRate_strictMono_sigma1 {σ₁ σ₁' σ₂ σ₃ u₁ u₂ u₃ ν μ b : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ : σ₁ < σ₁') (hu₁ : 0 < u₁) (hν : 0 < ν) (hb : 0 < b)
    (hs : rayleighScaledState σ₁ σ₂ σ₃ u₁ u₂ u₃ ∈ fadingFavSet ν μ) :
    fadingInstSecrecyRate ν μ (rayleighScaledState σ₁ σ₂ σ₃ u₁ u₂ u₃) b <
      fadingInstSecrecyRate ν μ (rayleighScaledState σ₁' σ₂ σ₃ u₁ u₂ u₃) b := by
  rw [fadingInstSecrecyRate_of_mem hs,
    fadingInstSecrecyRate_of_mem (rayleigh_fadingFavSet_mono_sigma1 hσ₁ hσ.le hu₁.le hν hs),
    norm_sq_h1_rayleighScaledState hσ₁ hu₁.le,
    norm_sq_h1_rayleighScaledState (hσ₁.trans hσ.le) hu₁.le]; dsimp only [rayleighScaledState]
  linarith [Real.logb_lt_logb one_lt_two (by positivity)
    (by gcongr : 1 + b * (σ₁ * u₁) / ν < 1 + b * (σ₁' * u₁) / ν)]

private lemma norm_sqrt_mul_le {a b u : ℝ} (hab : a ≤ b) (hu : 0 ≤ u) :
    ‖(√(a * u) : ℂ)‖ ≤ ‖(√(b * u) : ℂ)‖ := by
  simp only [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (by gcongr)

/-- **Comparative statics ($\sigma_1$ increases)**: $r_0$ at $b = 0$ is nondecreasing. -/
theorem rayleigh_fadingInstCommonRate_mono_sigma1 {σ₁ σ₁' σ₂ σ₃ u₁ u₂ u₃ ν μ a p₂ : ℝ}
    (hσ : σ₁ ≤ σ₁') (hu₁ : 0 ≤ u₁) (hν : 0 < ν) :
    fadingInstCommonRate ν μ (rayleighScaledState σ₁ σ₂ σ₃ u₁ u₂ u₃) a 0 p₂ ≤
      fadingInstCommonRate ν μ (rayleighScaledState σ₁' σ₂ σ₃ u₁ u₂ u₃) a 0 p₂ := by
  rw [fadingInstCommonRate_eq_of_compl_zero (fun _ ↦ rfl),
    fadingInstCommonRate_eq_of_compl_zero (fun _ ↦ rfl)]; simp only [zero_mul, zero_add]
  have hchi0 := fadingChi_nonneg (rayleighScaledState σ₁ σ₂ σ₃ u₁ u₂ u₃) a p₂
  have h1 := norm_sqrt_mul_le hσ hu₁
  refine Real.logb_le_logb_of_le one_lt_two (by positivity) ?_
  rw [fadingChi_def, fadingChi_def]; dsimp only [rayleighScaledState]; gcongr

/-- **Comparative statics ($\sigma_2$ increases)**: $\mathcal{A}$ and $r_1$ are invariant. -/
theorem rayleigh_fadingInstSecrecyRate_invariant_sigma2 (σ₁ σ₂ σ₂' σ₃ u₁ u₂ u₃ ν μ b : ℝ) :
    (rayleighScaledState σ₁ σ₂ σ₃ u₁ u₂ u₃ ∈ fadingFavSet ν μ ↔
      rayleighScaledState σ₁ σ₂' σ₃ u₁ u₂ u₃ ∈ fadingFavSet ν μ) ∧
    fadingInstSecrecyRate ν μ (rayleighScaledState σ₁ σ₂ σ₃ u₁ u₂ u₃) b =
      fadingInstSecrecyRate ν μ (rayleighScaledState σ₁ σ₂' σ₃ u₁ u₂ u₃) b := by
  exact ⟨Iff.rfl, rfl⟩

/-- **Comparative statics ($\sigma_2$ increases)**: $r_0$ is nondecreasing for $0 \le b$. -/
theorem rayleigh_fadingInstCommonRate_mono_sigma2 {σ₁ σ₂ σ₂' σ₃ u₁ u₂ u₃ ν μ a b p₂ : ℝ}
    (hσ : σ₂ ≤ σ₂') (hu₂ : 0 ≤ u₂) (hν : 0 < ν) (hb : 0 ≤ b) :
    fadingInstCommonRate ν μ (rayleighScaledState σ₁ σ₂ σ₃ u₁ u₂ u₃) a b p₂ ≤
      fadingInstCommonRate ν μ (rayleighScaledState σ₁ σ₂' σ₃ u₁ u₂ u₃) a b p₂ := by
  have h2 := norm_sqrt_mul_le hσ hu₂
  have hchi0 := fadingChi_nonneg (rayleighScaledState σ₁ σ₂ σ₃ u₁ u₂ u₃) a p₂
  have hchi : fadingChi (rayleighScaledState σ₁ σ₂ σ₃ u₁ u₂ u₃) a p₂ ≤
      fadingChi (rayleighScaledState σ₁ σ₂' σ₃ u₁ u₂ u₃) a p₂ := by
    rw [fadingChi_def, fadingChi_def]; dsimp only [rayleighScaledState]; gcongr
  have hiff := (rayleigh_fadingInstSecrecyRate_invariant_sigma2 σ₁ σ₂ σ₂' σ₃ u₁ u₂ u₃ ν μ b).1
  by_cases hs : rayleighScaledState σ₁ σ₂ σ₃ u₁ u₂ u₃ ∈ fadingFavSet ν μ
  · rw [fadingInstCommonRate_of_mem hs, fadingInstCommonRate_of_mem (hiff.mp hs)]
    dsimp only [rayleighScaledState] at hchi0 hchi ⊢
    exact Real.logb_le_logb_of_le one_lt_two (by positivity) (by gcongr)
  · rw [fadingInstCommonRate_of_not_mem hs, fadingInstCommonRate_of_not_mem (mt hiff.mpr hs)]
    exact Real.logb_le_logb_of_le one_lt_two (by positivity) (by gcongr)

/-- Strict common-rate improvement as $\sigma_2 < \sigma_2'$ when $p_2, u_2 > 0$. -/
theorem rayleigh_fadingInstCommonRate_strictMono_sigma2 {σ₁ σ₂ σ₂' σ₃ u₁ u₂ u₃ ν μ a b p₂ : ℝ}
    (hσ₂ : 0 ≤ σ₂) (hσ : σ₂ < σ₂') (hu₂ : 0 < u₂) (hν : 0 < ν) (hb : 0 ≤ b) (hp₂ : 0 < p₂) :
    fadingInstCommonRate ν μ (rayleighScaledState σ₁ σ₂ σ₃ u₁ u₂ u₃) a b p₂ <
      fadingInstCommonRate ν μ (rayleighScaledState σ₁ σ₂' σ₃ u₁ u₂ u₃) a b p₂ := by
  have h2 : ‖(√(σ₂ * u₂) : ℂ)‖ < ‖(√(σ₂' * u₂) : ℂ)‖ := by
    simp only [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_lt_sqrt (by positivity) (by gcongr)
  have hchi0 := fadingChi_nonneg (rayleighScaledState σ₁ σ₂ σ₃ u₁ u₂ u₃) a p₂
  have hsqrt_p2 := Real.sqrt_pos.mpr hp₂
  have hchi : fadingChi (rayleighScaledState σ₁ σ₂ σ₃ u₁ u₂ u₃) a p₂ <
      fadingChi (rayleighScaledState σ₁ σ₂' σ₃ u₁ u₂ u₃) a p₂ := by
    rw [fadingChi_def, fadingChi_def]; dsimp only [rayleighScaledState]; gcongr
  have hiff := (rayleigh_fadingInstSecrecyRate_invariant_sigma2 σ₁ σ₂ σ₂' σ₃ u₁ u₂ u₃ ν μ b).1
  by_cases hs : rayleighScaledState σ₁ σ₂ σ₃ u₁ u₂ u₃ ∈ fadingFavSet ν μ
  · rw [fadingInstCommonRate_of_mem hs, fadingInstCommonRate_of_mem (hiff.mp hs)]
    dsimp only [rayleighScaledState] at hchi0 hchi ⊢
    exact Real.logb_lt_logb one_lt_two (by positivity) (by gcongr)
  · rw [fadingInstCommonRate_of_not_mem hs, fadingInstCommonRate_of_not_mem (mt hiff.mpr hs)]
    exact Real.logb_lt_logb one_lt_two (by positivity) (by gcongr)

/-- **Comparative statics ($\sigma_3$ decreases)**: favorable fading set expands. -/
theorem rayleigh_fadingFavSet_anti_sigma3 {σ₁ σ₂ σ₃ σ₃' u₁ u₂ u₃ ν μ : ℝ}
    (hσ₃' : 0 ≤ σ₃') (hσ : σ₃' ≤ σ₃) (hu₃ : 0 ≤ u₃) (hμ : 0 < μ) :
    rayleighScaledState σ₁ σ₂ σ₃ u₁ u₂ u₃ ∈ fadingFavSet ν μ →
      rayleighScaledState σ₁ σ₂ σ₃' u₁ u₂ u₃ ∈ fadingFavSet ν μ := by
  intro hmem; rw [mem_fadingFavSet_iff, norm_sq_g1_rayleighScaledState (hσ₃'.trans hσ) hu₃] at hmem
  rw [mem_fadingFavSet_iff, norm_sq_g1_rayleighScaledState hσ₃' hu₃]
  exact lt_of_le_of_lt (by gcongr) hmem

/-- **Comparative statics ($\sigma_3$ decreases)**: $r_1$ is nondecreasing. -/
theorem rayleigh_fadingInstSecrecyRate_anti_sigma3 {σ₁ σ₂ σ₃ σ₃' u₁ u₂ u₃ ν μ b : ℝ}
    (hσ₃' : 0 ≤ σ₃') (hσ : σ₃' ≤ σ₃) (hu₃ : 0 ≤ u₃) (hμ : 0 < μ) (hb : 0 ≤ b) :
    fadingInstSecrecyRate ν μ (rayleighScaledState σ₁ σ₂ σ₃ u₁ u₂ u₃) b ≤
      fadingInstSecrecyRate ν μ (rayleighScaledState σ₁ σ₂ σ₃' u₁ u₂ u₃) b := by
  by_cases hs : rayleighScaledState σ₁ σ₂ σ₃ u₁ u₂ u₃ ∈ fadingFavSet ν μ
  · rw [fadingInstSecrecyRate_of_mem hs,
      fadingInstSecrecyRate_of_mem (rayleigh_fadingFavSet_anti_sigma3 hσ₃' hσ hu₃ hμ hs),
      norm_sq_g1_rayleighScaledState (hσ₃'.trans hσ) hu₃, norm_sq_g1_rayleighScaledState hσ₃' hu₃]
    dsimp only [rayleighScaledState]
    linarith [Real.logb_le_logb_of_le one_lt_two (by positivity)
      (by gcongr : 1 + b * (σ₃' * u₃) / μ ≤ 1 + b * (σ₃ * u₃) / μ)]
  · rw [fadingInstSecrecyRate_of_not_mem hs]; exact fadingInstSecrecyRate_nonneg hμ _ hb

/-- Strict confidential-rate improvement as $\sigma_3' < \sigma_3$. -/
theorem rayleigh_fadingInstSecrecyRate_strictAnti_sigma3 {σ₁ σ₂ σ₃ σ₃' u₁ u₂ u₃ ν μ b : ℝ}
    (hσ₃' : 0 ≤ σ₃') (hσ : σ₃' < σ₃) (hu₃ : 0 < u₃) (hμ : 0 < μ) (hb : 0 < b)
    (hs : rayleighScaledState σ₁ σ₂ σ₃ u₁ u₂ u₃ ∈ fadingFavSet ν μ) :
    fadingInstSecrecyRate ν μ (rayleighScaledState σ₁ σ₂ σ₃ u₁ u₂ u₃) b <
      fadingInstSecrecyRate ν μ (rayleighScaledState σ₁ σ₂ σ₃' u₁ u₂ u₃) b := by
  rw [fadingInstSecrecyRate_of_mem hs,
    fadingInstSecrecyRate_of_mem (rayleigh_fadingFavSet_anti_sigma3 hσ₃' hσ.le hu₃.le hμ hs),
    norm_sq_g1_rayleighScaledState (hσ₃'.trans hσ.le) hu₃.le,
    norm_sq_g1_rayleighScaledState hσ₃' hu₃.le]; dsimp only [rayleighScaledState]
  linarith [Real.logb_lt_logb one_lt_two (by positivity)
    (by gcongr : 1 + b * (σ₃' * u₃) / μ < 1 + b * (σ₃ * u₃) / μ)]

/-- Proper complex Gaussian Rayleigh-fading joint distribution on `FadingState`: independent
`h₁ ~ CN(0, σ₁)`, `h₂ ~ CN(0, σ₂)`, `g₁ ~ CN(0, σ₃)` with `g₂ = 0` (Section V, lines 781–799). -/
noncomputable def rayleighComplexFadingMeasure (σ₁ σ₂ σ₃ : ℝ) : Measure FadingState :=
  ((complexGaussian1D 0 σ₁).prod ((complexGaussian1D 0 σ₂).prod (complexGaussian1D 0 σ₃))).map
    (fun z ↦ ((z.1, z.2.1), (z.2.2, 0)))

/-- Definitional unfolding of `rayleighComplexFadingMeasure`. -/
theorem rayleighComplexFadingMeasure_def (σ₁ σ₂ σ₃ : ℝ) :
    rayleighComplexFadingMeasure σ₁ σ₂ σ₃ =
      ((complexGaussian1D 0 σ₁).prod ((complexGaussian1D 0 σ₂).prod (complexGaussian1D 0 σ₃))).map
        (fun z ↦ ((z.1, z.2.1), (z.2.2, 0))) := by rfl

private lemma measurable_rayleighStateEmbed :
    Measurable (fun z : ℂ × ℂ × ℂ ↦ ((z.1, z.2.1), (z.2.2, (0 : ℂ)))) :=
  (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
    ((measurable_snd.comp measurable_snd).prodMk measurable_const)

/-- `rayleighComplexFadingMeasure σ₁ σ₂ σ₃` is a probability measure for all variance parameters. -/
instance isProbabilityMeasure_rayleighComplexFadingMeasure (σ₁ σ₂ σ₃ : ℝ) :
    IsProbabilityMeasure (rayleighComplexFadingMeasure σ₁ σ₂ σ₃) := by
  rw [rayleighComplexFadingMeasure_def]
  exact ⟨by rw [Measure.map_apply measurable_rayleighStateEmbed MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

private lemma rayleighComplexFadingMeasure_map_scale1 (c : ℂ) {σ₁ : ℝ} (hσ₁ : 0 ≤ σ₁)
    (σ₂ σ₃ : ℝ) :
    (rayleighComplexFadingMeasure σ₁ σ₂ σ₃).map (fun s : FadingState ↦ ((c * s.1.1, s.1.2), s.2)) =
      rayleighComplexFadingMeasure (σ₁ * ‖c‖ ^ 2) σ₂ σ₃ := by
  have hm_scale : Measurable (fun s : FadingState ↦ ((c * s.1.1, s.1.2), s.2)) :=
    ((measurable_const.mul (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst)).prodMk measurable_snd
  rw [rayleighComplexFadingMeasure_def, rayleighComplexFadingMeasure_def,
    Measure.map_map hm_scale measurable_rayleighStateEmbed]
  have hcomp :
      ((fun s : FadingState ↦ ((c * s.1.1, s.1.2), s.2)) ∘
        fun z : ℂ × ℂ × ℂ ↦ ((z.1, z.2.1), (z.2.2, (0 : ℂ)))) =
        (fun z : ℂ × ℂ × ℂ ↦ ((z.1, z.2.1), (z.2.2, (0 : ℂ)))) ∘
          Prod.map (c * ·) id := rfl
  rw [hcomp, ← Measure.map_map measurable_rayleighStateEmbed
      ((measurable_const_mul c).prodMap measurable_id),
    ← Measure.map_prod_map _ _ (measurable_const_mul c) measurable_id,
    Measure.map_id, map_const_mul_complexGaussian1D c 0 hσ₁, mul_zero]

private lemma rayleighComplexFadingMeasure_map_scale2 (c : ℂ) (σ₁ : ℝ) {σ₂ : ℝ} (hσ₂ : 0 ≤ σ₂)
    (σ₃ : ℝ) :
    (rayleighComplexFadingMeasure σ₁ σ₂ σ₃).map (fun s : FadingState ↦ ((s.1.1, c * s.1.2), s.2)) =
      rayleighComplexFadingMeasure σ₁ (σ₂ * ‖c‖ ^ 2) σ₃ := by
  have hm_scale : Measurable (fun s : FadingState ↦ ((s.1.1, c * s.1.2), s.2)) :=
    ((measurable_fst.comp measurable_fst).prodMk
      (measurable_const.mul (measurable_snd.comp measurable_fst))).prodMk measurable_snd
  rw [rayleighComplexFadingMeasure_def, rayleighComplexFadingMeasure_def,
    Measure.map_map hm_scale measurable_rayleighStateEmbed]
  have hcomp :
      ((fun s : FadingState ↦ ((s.1.1, c * s.1.2), s.2)) ∘
        fun z : ℂ × ℂ × ℂ ↦ ((z.1, z.2.1), (z.2.2, (0 : ℂ)))) =
        (fun z : ℂ × ℂ × ℂ ↦ ((z.1, z.2.1), (z.2.2, (0 : ℂ)))) ∘
          Prod.map id (Prod.map (c * ·) id) := rfl
  rw [hcomp, ← Measure.map_map measurable_rayleighStateEmbed
      (measurable_id.prodMap ((measurable_const_mul c).prodMap measurable_id)),
    ← Measure.map_prod_map _ _ measurable_id ((measurable_const_mul c).prodMap measurable_id),
    Measure.map_id, ← Measure.map_prod_map _ _ (measurable_const_mul c) measurable_id,
    Measure.map_id, map_const_mul_complexGaussian1D c 0 hσ₂, mul_zero]

private lemma rayleighComplexFadingMeasure_map_scale3 (c : ℂ) (σ₁ σ₂ : ℝ) {σ₃ : ℝ} (hσ₃ : 0 ≤ σ₃) :
    (rayleighComplexFadingMeasure σ₁ σ₂ σ₃).map
        (fun s : FadingState ↦ (s.1, (c * s.2.1, s.2.2))) =
      rayleighComplexFadingMeasure σ₁ σ₂ (σ₃ * ‖c‖ ^ 2) := by
  have hm_scale : Measurable (fun s : FadingState ↦ (s.1, (c * s.2.1, s.2.2))) :=
    measurable_fst.prodMk ((measurable_const.mul (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))
  rw [rayleighComplexFadingMeasure_def, rayleighComplexFadingMeasure_def,
    Measure.map_map hm_scale measurable_rayleighStateEmbed]
  have hcomp :
      ((fun s : FadingState ↦ (s.1, (c * s.2.1, s.2.2))) ∘
        fun z : ℂ × ℂ × ℂ ↦ ((z.1, z.2.1), (z.2.2, (0 : ℂ)))) =
        (fun z : ℂ × ℂ × ℂ ↦ ((z.1, z.2.1), (z.2.2, (0 : ℂ)))) ∘
          Prod.map id (Prod.map id (c * ·)) := rfl
  rw [hcomp, ← Measure.map_map measurable_rayleighStateEmbed
      (measurable_id.prodMap (measurable_id.prodMap (measurable_const_mul c))),
    ← Measure.map_prod_map _ _ measurable_id (measurable_id.prodMap (measurable_const_mul c)),
    Measure.map_id, ← Measure.map_prod_map _ _ measurable_id (measurable_const_mul c),
    Measure.map_id, map_const_mul_complexGaussian1D c 0 hσ₃, mul_zero]

private lemma measurable_fadingFavSet (ν μ : ℝ) : MeasurableSet (fadingFavSet ν μ) := by
  rw [fadingFavSet_def]
  have hn1 : Measurable (fun s : FadingState ↦ ‖s.1.1‖ ^ 2 / ν) :=
    ((continuous_norm.measurable.comp (measurable_fst.comp measurable_fst)).pow_const 2).div_const ν
  have hg1 : Measurable (fun s : FadingState ↦ ‖s.2.1‖ ^ 2 / μ) :=
    ((continuous_norm.measurable.comp (measurable_fst.comp measurable_snd)).pow_const 2).div_const μ
  exact measurableSet_lt hg1 hn1

private lemma integrable_of_bound_integrable {α : Type*} [MeasurableSpace α] {m : Measure α}
    {f g : α → ℝ} (hf : AEStronglyMeasurable f m) (hg : Integrable g m)
    (h0 : ∀ x, 0 ≤ f x) (hle : ∀ x, f x ≤ g x) : Integrable f m :=
  hg.mono' hf (Filter.Eventually.of_forall fun x ↦ by
    rw [Real.norm_of_nonneg (h0 x)]; exact hle x)

private lemma rayleigh_integrable_comp_of_equiv {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {fwd : α → β} {inv : β → α}
    (hm_fwd : Measurable fwd) (hm_inv : Measurable inv)
    (hinv_fwd : ∀ x, inv (fwd x) = x) (hmap : μ.map fwd = ν) {f : α → ℝ} (hf : Integrable f μ) :
    Integrable (fun y ↦ f (inv y)) ν ∧ ∫ y, f (inv y) ∂ν = ∫ x, f x ∂μ := by
  have hf' : Integrable f (ν.map inv) := by
    rw [← hmap, Measure.map_map hm_inv hm_fwd]
    simpa [Function.comp_def, hinv_fwd] using hf
  have h1 : Integrable (fun y ↦ f (inv y)) ν :=
    (integrable_map_measure hf'.aestronglyMeasurable hm_inv.aemeasurable).mp hf'
  have hint : ∫ y, f (inv y) ∂ν = ∫ x, f x ∂μ := by
    rw [← hmap, integral_map hm_fwd.aemeasurable (hmap ▸ h1.aestronglyMeasurable)]
    simp_rw [hinv_fwd]
  exact ⟨h1, hint⟩

private lemma aestronglyMeasurable_fadingChi_of_mem {a p₂ : FadingState →
    ℝ} {m : Measure FadingState}
    (ha : AEStronglyMeasurable a m) (hp₂ : AEStronglyMeasurable p₂ m) :
    AEStronglyMeasurable (fun s ↦ fadingChi s (a s) (p₂ s)) m := by
  simp only [fadingChi_def]
  have hn1 : AEStronglyMeasurable (fun s : FadingState ↦ ‖s.1.1‖) m :=
    (continuous_norm.measurable.comp (measurable_fst.comp measurable_fst)).aestronglyMeasurable
  have hn2 : AEStronglyMeasurable (fun s : FadingState ↦ ‖s.1.2‖) m :=
    (continuous_norm.measurable.comp (measurable_snd.comp measurable_fst)).aestronglyMeasurable
  exact (((Real.continuous_sqrt.comp_aestronglyMeasurable ha).mul hn1).add
    ((Real.continuous_sqrt.comp_aestronglyMeasurable hp₂).mul hn2)).pow 2

private lemma aestronglyMeasurable_fadingInstSecrecyRate {ν μ : ℝ} {b : FadingState → ℝ}
    {m : Measure FadingState} (hb : AEStronglyMeasurable b m) :
    AEStronglyMeasurable (fun s ↦ fadingInstSecrecyRate ν μ s (b s)) m := by
  classical
  have hA : MeasurableSet (fadingFavSet ν μ) := measurable_fadingFavSet ν μ
  have hn1 : AEStronglyMeasurable (fun s : FadingState ↦ ‖s.1.1‖ ^ 2) m :=
    ((continuous_norm.measurable.comp (measurable_fst.comp measurable_fst)).pow_const
      2).aestronglyMeasurable
  have hg1 : AEStronglyMeasurable (fun s : FadingState ↦ ‖s.2.1‖ ^ 2) m :=
    ((continuous_norm.measurable.comp (measurable_fst.comp measurable_snd)).pow_const
      2).aestronglyMeasurable
  have hf1 : AEStronglyMeasurable
      (fun s ↦ Real.logb 2 (1 + b s * ‖s.1.1‖ ^ 2 / ν) -
        Real.logb 2 (1 + b s * ‖s.2.1‖ ^ 2 / μ)) m := by
    have hlog1 : AEStronglyMeasurable (fun s ↦ Real.log (1 + b s * ‖s.1.1‖ ^ 2 / ν)) m :=
      (Real.measurable_log.comp_aemeasurable
        (aestronglyMeasurable_const.add
          ((hb.mul hn1).mul_const ν⁻¹)).aemeasurable).aestronglyMeasurable
    have hlog2 : AEStronglyMeasurable (fun s ↦ Real.log (1 + b s * ‖s.2.1‖ ^ 2 / μ)) m :=
      (Real.measurable_log.comp_aemeasurable
        (aestronglyMeasurable_const.add
          ((hb.mul hg1).mul_const μ⁻¹)).aemeasurable).aestronglyMeasurable
    simp only [Real.logb, div_eq_mul_inv]
    exact (hlog1.mul_const (Real.log 2)⁻¹).sub (hlog2.mul_const (Real.log 2)⁻¹)
  have heq : (fun s ↦ fadingInstSecrecyRate ν μ s (b s)) =
      (fadingFavSet ν μ).indicator (fun s ↦ Real.logb 2 (1 + b s * ‖s.1.1‖ ^ 2 / ν) -
        Real.logb 2 (1 + b s * ‖s.2.1‖ ^ 2 / μ)) := by
    funext s
    by_cases hs : s ∈ fadingFavSet ν μ <;> simp [fadingInstSecrecyRate, hs]
  rw [heq]
  exact hf1.indicator hA

private lemma aestronglyMeasurable_fadingInstCommonRate {ν μ : ℝ}
    {a b p₂ : FadingState → ℝ} {m : Measure FadingState}
    (ha : AEStronglyMeasurable a m) (hb : AEStronglyMeasurable b m)
    (hp₂ : AEStronglyMeasurable p₂ m) :
    AEStronglyMeasurable (fun s ↦ fadingInstCommonRate ν μ s (a s) (b s) (p₂ s)) m := by
  classical
  have hA : MeasurableSet (fadingFavSet ν μ) := measurable_fadingFavSet ν μ
  have hn1 : AEStronglyMeasurable (fun s : FadingState ↦ ‖s.1.1‖ ^ 2) m :=
    ((continuous_norm.measurable.comp (measurable_fst.comp measurable_fst)).pow_const
      2).aestronglyMeasurable
  have hchi := aestronglyMeasurable_fadingChi_of_mem ha hp₂
  have hmem : AEStronglyMeasurable
      (fun s ↦ Real.logb 2 (1 + fadingChi s (a s) (p₂ s) / (b s * ‖s.1.1‖ ^ 2 + ν))) m := by
    have hinv : AEStronglyMeasurable (fun s ↦ (b s * ‖s.1.1‖ ^ 2 + ν)⁻¹) m :=
      ((hb.mul hn1).add aestronglyMeasurable_const).aemeasurable.inv.aestronglyMeasurable
    have harg : AEStronglyMeasurable
        (fun s ↦ 1 + fadingChi s (a s) (p₂ s) / (b s * ‖s.1.1‖ ^ 2 + ν)) m := by
      simp only [div_eq_mul_inv]
      exact aestronglyMeasurable_const.add (hchi.mul hinv)
    have hlog : AEStronglyMeasurable
        (fun s ↦ Real.log (1 + fadingChi s (a s) (p₂ s) / (b s * ‖s.1.1‖ ^ 2 + ν))) m :=
      (Real.measurable_log.comp_aemeasurable harg.aemeasurable).aestronglyMeasurable
    simp only [Real.logb, div_eq_mul_inv]
    exact hlog.mul_const (Real.log 2)⁻¹
  have hnot : AEStronglyMeasurable (fun s ↦ Real.logb 2 (1 + fadingChi s (a s) (p₂ s) / ν)) m := by
    have harg : AEStronglyMeasurable (fun s ↦ 1 + fadingChi s (a s) (p₂ s) / ν) m :=
      aestronglyMeasurable_const.add (hchi.mul_const ν⁻¹)
    have hlog : AEStronglyMeasurable (fun s ↦ Real.log (1 + fadingChi s (a s) (p₂ s) / ν)) m :=
      (Real.measurable_log.comp_aemeasurable harg.aemeasurable).aestronglyMeasurable
    simp only [Real.logb, div_eq_mul_inv]
    exact hlog.mul_const (Real.log 2)⁻¹
  have heq : (fun s ↦ fadingInstCommonRate ν μ s (a s) (b s) (p₂ s)) =
      (fadingFavSet ν μ).piecewise
        (fun s ↦ Real.logb 2 (1 + fadingChi s (a s) (p₂ s) / (b s * ‖s.1.1‖ ^ 2 + ν)))
        (fun s ↦ Real.logb 2 (1 + fadingChi s (a s) (p₂ s) / ν)) := by
    funext s; by_cases hs : s ∈ fadingFavSet ν μ
    · simp [Set.piecewise, fadingInstCommonRate_of_mem hs, hs]
    · simp [Set.piecewise, fadingInstCommonRate_of_not_mem hs, hs]
  rw [heq]
  exact hmem.restrict.piecewise hA.nullMeasurableSet hnot.restrict

private lemma integrable_logb_one_add_mul_norm_sq_h1_div {σ₁ σ₂ σ₃ ν : ℝ} (hν : 0 < ν)
    {b : FadingState → ℝ} (hb_nn : ∀ s, 0 ≤ b s)
    (hb_int : Integrable b (rayleighComplexFadingMeasure σ₁ σ₂ σ₃)) :
    Integrable (fun s ↦ Real.logb 2 (1 + b s * ‖s.1.1‖ ^ 2 / ν))
      (rayleighComplexFadingMeasure σ₁ σ₂ σ₃) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn1 : AEStronglyMeasurable (fun s : FadingState ↦ ‖s.1.1‖ ^ 2)
      (rayleighComplexFadingMeasure σ₁ σ₂ σ₃) :=
    ((continuous_norm.measurable.comp (measurable_fst.comp measurable_fst)).pow_const
      2).aestronglyMeasurable
  have hf_meas : AEStronglyMeasurable (fun s ↦ Real.logb 2 (1 + b s * ‖s.1.1‖ ^ 2 / ν))
      (rayleighComplexFadingMeasure σ₁ σ₂ σ₃) := by
    have harg : AEStronglyMeasurable (fun s ↦ 1 + b s * ‖s.1.1‖ ^ 2 / ν)
        (rayleighComplexFadingMeasure σ₁ σ₂ σ₃) :=
      aestronglyMeasurable_const.add ((hb_int.aestronglyMeasurable.mul hn1).mul_const ν⁻¹)
    have hlog : AEStronglyMeasurable (fun s ↦ Real.log (1 + b s * ‖s.1.1‖ ^ 2 / ν))
        (rayleighComplexFadingMeasure σ₁ σ₂ σ₃) :=
      (Real.measurable_log.comp_aemeasurable harg.aemeasurable).aestronglyMeasurable
    simp only [Real.logb, div_eq_mul_inv]
    exact hlog.mul_const (Real.log 2)⁻¹
  have hnorm_sq_int : Integrable (fun s : FadingState ↦ ‖s.1.1‖ ^ 2)
      (rayleighComplexFadingMeasure σ₁ σ₂ σ₃) := by
    rw [rayleighComplexFadingMeasure_def, integrable_map_measure hn1
        measurable_rayleighStateEmbed.aemeasurable]
    change Integrable (fun z : ℂ × ℂ × ℂ ↦ ‖z.1‖ ^ 2)
      ((complexGaussian1D 0 σ₁).prod ((complexGaussian1D 0 σ₂).prod (complexGaussian1D 0 σ₃)))
    exact (integrable_norm_sq_complexGaussian1D 0 σ₁).comp_fst _
  have hg_int : Integrable (fun s ↦ b s / Real.log 2 + ‖s.1.1‖ ^ 2 / (ν * Real.log 2))
      (rayleighComplexFadingMeasure σ₁ σ₂ σ₃) :=
    (hb_int.div_const _).add (hnorm_sq_int.div_const _)
  refine integrable_of_bound_integrable hf_meas hg_int ?_ ?_
  · intro s
    exact Real.logb_nonneg one_lt_two (le_add_of_nonneg_right (by have := hb_nn s; positivity))
  · intro s
    have hb0 := hb_nn s
    have h1 : 1 + b s * ‖s.1.1‖ ^ 2 / ν ≤ (1 + b s) * (1 + ‖s.1.1‖ ^ 2 / ν) := by
      have hterm : 0 ≤ b s * (‖s.1.1‖ ^ 2 / ν) := mul_nonneg hb0 (div_nonneg (sq_nonneg _) hν.le)
      have hid : (1 + b s) * (1 + ‖s.1.1‖ ^ 2 / ν) =
          1 + b s + ‖s.1.1‖ ^ 2 / ν + b s * (‖s.1.1‖ ^ 2 / ν) := by ring
      have hdiv : b s * ‖s.1.1‖ ^ 2 / ν = b s * (‖s.1.1‖ ^ 2 / ν) := by ring
      have hnsq : 0 ≤ ‖s.1.1‖ ^ 2 / ν := div_nonneg (sq_nonneg _) hν.le
      linarith
    have hlog_prod : Real.logb 2 (1 + b s * ‖s.1.1‖ ^ 2 / ν) ≤
        Real.logb 2 (1 + b s) + Real.logb 2 (1 + ‖s.1.1‖ ^ 2 / ν) := by
      rw [← Real.logb_mul (by positivity) (by positivity)]
      exact Real.logb_le_logb_of_le one_lt_two (by positivity) h1
    have hlin1 : Real.log (1 + b s) ≤ b s := by
      simpa using Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + b s)
    have hlin2 : Real.log (1 + ‖s.1.1‖ ^ 2 / ν) ≤ ‖s.1.1‖ ^ 2 / ν := by
      simpa using Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + ‖s.1.1‖ ^ 2 / ν)
    simp only [Real.logb] at hlog_prod ⊢
    have hdiv1 : Real.log (1 + b s) / Real.log 2 ≤ b s / Real.log 2 :=
      div_le_div_of_nonneg_right hlin1 hlog2.le
    have hdiv2 : Real.log (1 + ‖s.1.1‖ ^ 2 / ν) / Real.log 2 ≤
        ‖s.1.1‖ ^ 2 / (ν * Real.log 2) := by
      rw [← div_div]
      exact div_le_div_of_nonneg_right hlin2 hlog2.le
    linarith

private lemma integrable_rayleigh_commonRate_pullback {σ₁ σ₂ σ₃ ν μ : ℝ}
    {invMap : FadingState → FadingState} {p q : FadingState → ℝ × ℝ × ℝ}
    (hr0_comp : Integrable (fun s ↦ fadingInstCommonRate ν μ (invMap s) (p (invMap s)).1
      (p (invMap s)).2.1 (p (invMap s)).2.2) (rayleighComplexFadingMeasure σ₁ σ₂ σ₃))
    (hpt_r0 : ∀ s, fadingInstCommonRate ν μ (invMap s) (p (invMap s)).1 (p (invMap s)).2.1
      (p (invMap s)).2.2 = fadingInstCommonRate ν μ s (q s).1 (q s).2.1 (q s).2.2) :
    Integrable (fun s ↦ fadingInstCommonRate ν μ s (q s).1 (q s).2.1 (q s).2.2)
      (rayleighComplexFadingMeasure σ₁ σ₂ σ₃) := by
  have heq : (fun s ↦ fadingInstCommonRate ν μ s (q s).1 (q s).2.1 (q s).2.2) =
      fun s ↦ fadingInstCommonRate ν μ (invMap s) (p (invMap s)).1 (p (invMap s)).2.1
        (p (invMap s)).2.2 := funext fun s ↦ (hpt_r0 s).symm
  rw [heq]; exact hr0_comp

private lemma integrable_rayleigh_secrecyRate_of_le_b {σ₁ σ₂ σ₃ ν μ : ℝ} (hν : 0 < ν)
    (hμ : 0 < μ) {b : FadingState → ℝ} (hb_nn : ∀ s, 0 ≤ b s)
    (hb_int : Integrable b (rayleighComplexFadingMeasure σ₁ σ₂ σ₃)) :
    Integrable (fun s ↦ fadingInstSecrecyRate ν μ s (b s))
      (rayleighComplexFadingMeasure σ₁ σ₂ σ₃) := by
  have hupper := integrable_logb_one_add_mul_norm_sq_h1_div (σ₁ := σ₁) (σ₂ := σ₂) (σ₃ := σ₃) hν
    hb_nn hb_int
  refine integrable_of_bound_integrable
    (aestronglyMeasurable_fadingInstSecrecyRate hb_int.aestronglyMeasurable) hupper
    (fun s ↦ fadingInstSecrecyRate_nonneg hμ s (hb_nn s)) ?_
  intro s
  by_cases hs : s ∈ fadingFavSet ν μ
  · rw [fadingInstSecrecyRate_of_mem hs]
    have hnonneg : 0 ≤ Real.logb 2 (1 + b s * ‖s.2.1‖ ^ 2 / μ) :=
      Real.logb_nonneg one_lt_two (le_add_of_nonneg_right (by have := hb_nn s; positivity))
    linarith
  · rw [fadingInstSecrecyRate_of_not_mem hs]
    exact Real.logb_nonneg one_lt_two (le_add_of_nonneg_right (by have := hb_nn s; positivity))

private lemma rayleigh_fadingPowerSet_transport {σ₁ σ₂ σ₃ σ₁' σ₂' σ₃' ν μ P₁ P₂ : ℝ}
    {fwdMap invMap : FadingState → FadingState} (hm_fwd : Measurable fwdMap)
    (hm_inv : Measurable invMap) (hinv_fwd : ∀ s, invMap (fwdMap s) = s)
    (hmap : (rayleighComplexFadingMeasure σ₁ σ₂ σ₃).map fwdMap =
      rayleighComplexFadingMeasure σ₁' σ₂' σ₃')
    {p q : FadingState → ℝ × ℝ × ℝ}
    (hp : p ∈ fadingPowerSet (rayleighComplexFadingMeasure σ₁ σ₂ σ₃) ν μ P₁ P₂)
    (hq_nn : ∀ s, 0 ≤ (q s).1 ∧ 0 ≤ (q s).2.1 ∧ 0 ≤ (q s).2.2)
    (hq_b0 : ∀ s, s ∉ fadingFavSet ν μ → (q s).2.1 = 0)
    (hqa_le : ∃ c₁ ≥ 0, ∀ s, (q s).1 ≤ c₁ * (p (invMap s)).1)
    (hqb_le : ∃ c₂ ≥ 0, ∀ s, (q s).2.1 ≤ c₂ * (p (invMap s)).2.1)
    (hqp2_le : ∃ c₃ ≥ 0, ∀ s, (q s).2.2 ≤ c₃ * (p (invMap s)).2.2)
    (hq_meas :
      AEStronglyMeasurable (fun s ↦ (q s).1) (rayleighComplexFadingMeasure σ₁' σ₂' σ₃') ∧
      AEStronglyMeasurable (fun s ↦ (q s).2.1) (rayleighComplexFadingMeasure σ₁' σ₂' σ₃') ∧
      AEStronglyMeasurable (fun s ↦ (q s).2.2) (rayleighComplexFadingMeasure σ₁' σ₂' σ₃'))
    (hqpow1 : (∫ s, ((q s).1 + (q s).2.1) ∂rayleighComplexFadingMeasure σ₁' σ₂' σ₃') ≤ P₁)
    (hqpow2 : (∫ s, (q s).2.2 ∂rayleighComplexFadingMeasure σ₁' σ₂' σ₃') ≤ P₂)
    (hr1_bd : ∀ s, fadingInstSecrecyRate ν μ (invMap s) (p (invMap s)).2.1 ≤
      fadingInstSecrecyRate ν μ s (q s).2.1)
    (hr0_bd : ∀ s, fadingInstCommonRate ν μ (invMap s) (p (invMap s)).1 (p (invMap s)).2.1
      (p (invMap s)).2.2 ≤ fadingInstCommonRate ν μ s (q s).1 (q s).2.1 (q s).2.2)
    (hr1_int_q : Integrable (fun s ↦ fadingInstSecrecyRate ν μ s (q s).2.1)
      (rayleighComplexFadingMeasure σ₁' σ₂' σ₃'))
    (hr0_int_q : Integrable (fun s ↦ fadingInstCommonRate ν μ s (q s).1 (q s).2.1 (q s).2.2)
      (rayleighComplexFadingMeasure σ₁' σ₂' σ₃'))
    {R₀ R₁ : ℝ} (hR₀ : 0 ≤ R₀) (hR₁ : 0 ≤ R₁)
    (hR₁_le : R₁ ≤
      ∫ s, fadingInstSecrecyRate ν μ s (p s).2.1 ∂rayleighComplexFadingMeasure σ₁ σ₂ σ₃)
    (hR₀_le : R₀ ≤ ∫ s, fadingInstCommonRate ν μ s (p s).1 (p s).2.1 (p s).2.2
      ∂rayleighComplexFadingMeasure σ₁ σ₂ σ₃) :
    (R₀, R₁) ∈ fadingSecrecyCapacityRegion (rayleighComplexFadingMeasure σ₁' σ₂' σ₃') ν μ P₁ P₂ :=
  by
  obtain ⟨_, _, ha_i, hb_i, hp2_i, hr1_i, hr0_i, _, _⟩ :=
    (mem_fadingPowerSet_iff _ _ _ _ _ _).mp hp
  obtain ⟨ha_comp, _⟩ := rayleigh_integrable_comp_of_equiv hm_fwd hm_inv hinv_fwd hmap ha_i
  obtain ⟨hb_comp, _⟩ := rayleigh_integrable_comp_of_equiv hm_fwd hm_inv hinv_fwd hmap hb_i
  obtain ⟨hp2_comp, _⟩ := rayleigh_integrable_comp_of_equiv hm_fwd hm_inv hinv_fwd hmap hp2_i
  obtain ⟨hr1_comp, hr1_int⟩ := rayleigh_integrable_comp_of_equiv hm_fwd hm_inv hinv_fwd hmap hr1_i
  obtain ⟨hr0_comp, hr0_int⟩ := rayleigh_integrable_comp_of_equiv hm_fwd hm_inv hinv_fwd hmap hr0_i
  rcases hqa_le with ⟨c₁, _, hqa_le⟩
  rcases hqb_le with ⟨c₂, _, hqb_le⟩
  rcases hqp2_le with ⟨c₃, _, hqp2_le⟩
  have hqa_i : Integrable (fun s ↦ (q s).1) (rayleighComplexFadingMeasure σ₁' σ₂' σ₃') :=
    integrable_of_bound_integrable hq_meas.1 (ha_comp.const_mul c₁) (fun s ↦ (hq_nn s).1) hqa_le
  have hqb_i : Integrable (fun s ↦ (q s).2.1) (rayleighComplexFadingMeasure σ₁' σ₂' σ₃') :=
    integrable_of_bound_integrable hq_meas.2.1 (hb_comp.const_mul c₂) (fun s ↦ (hq_nn s).2.1) hqb_le
  have hqp2_i : Integrable (fun s ↦ (q s).2.2) (rayleighComplexFadingMeasure σ₁' σ₂' σ₃') :=
    integrable_of_bound_integrable hq_meas.2.2 (hp2_comp.const_mul c₃)
      (fun s ↦ (hq_nn s).2.2) hqp2_le
  have hq_mem : q ∈ fadingPowerSet (rayleighComplexFadingMeasure σ₁' σ₂' σ₃') ν μ P₁ P₂ :=
    (mem_fadingPowerSet_iff _ _ _ _ _ _).mpr
      ⟨hq_nn, hq_b0, hqa_i, hqb_i, hqp2_i, hr1_int_q, hr0_int_q, hqpow1, hqpow2⟩
  refine ⟨hR₀, hR₁, q, hq_mem, ?_, ?_⟩
  · exact hR₁_le.trans (hr1_int.symm.trans_le (integral_mono hr1_comp hr1_int_q hr1_bd))
  · exact hR₀_le.trans (hr0_int.symm.trans_le (integral_mono hr0_comp hr0_int_q hr0_bd))

/-- **Full-region ergodic Rayleigh monotonicity in $\sigma_1$ (Section V, Fig. 4, lines 787–792)**:
for $0 < \sigma_1 \le \sigma_1'$, increasing User 1's destination fading power expands the entire
ergodic secrecy capacity region. -/
theorem rayleighComplexFading_capacityRegion_mono_sigma1 {σ₁ σ₁' σ₂ σ₃ ν μ P₁ P₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ : σ₁ ≤ σ₁') (hν : 0 < ν) (hμ : 0 < μ) :
    fadingSecrecyCapacityRegion (rayleighComplexFadingMeasure σ₁ σ₂ σ₃) ν μ P₁ P₂ ⊆
      fadingSecrecyCapacityRegion (rayleighComplexFadingMeasure σ₁' σ₂ σ₃) ν μ P₁ P₂ := by
  classical
  rintro ⟨R₀, R₁⟩ ⟨hR₀, hR₁, p, hp, hR₁_le, hR₀_le⟩
  obtain ⟨hnn, hb0, ha_i, hb_i, hp2_i, _, hr0_i, hpow1, hpow2⟩ :=
    (mem_fadingPowerSet_iff _ _ _ _ _ _).mp hp
  set r : ℝ := σ₁ / σ₁'
  have hσ₁' : 0 < σ₁' := hσ₁.trans_le hσ
  have hr_pos : 0 < r := div_pos hσ₁ hσ₁'
  have hr_le : r ≤ 1 := (div_le_one hσ₁').mpr hσ
  let c : ℂ := (Real.sqrt r : ℂ)
  have hc_norm : ‖c‖ ^ 2 = r := by simp [c, Complex.norm_real, Real.sq_sqrt hr_pos.le]
  have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr_pos).ne'
  let fwdMap : FadingState → FadingState := fun s ↦ ((c⁻¹ * s.1.1, s.1.2), s.2)
  let invMap : FadingState → FadingState := fun s ↦ ((c * s.1.1, s.1.2), s.2)
  have hm_fwd : Measurable fwdMap :=
    ((measurable_const.mul (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst)).prodMk measurable_snd
  have hm_inv : Measurable invMap :=
    ((measurable_const.mul (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst)).prodMk measurable_snd
  have hinv_fwd : ∀ s, invMap (fwdMap s) = s := fun s ↦ by
    simp [invMap, fwdMap, ← mul_assoc, mul_inv_cancel₀ hc_ne]
  have hmap_eq : (rayleighComplexFadingMeasure σ₁ σ₂ σ₃).map fwdMap =
      rayleighComplexFadingMeasure σ₁' σ₂ σ₃ := by
    have hc_inv_norm : ‖c⁻¹‖ ^ 2 = σ₁' / σ₁ := by
      rw [norm_inv, inv_pow, hc_norm, inv_div]
    rw [rayleighComplexFadingMeasure_map_scale1 c⁻¹ hσ₁.le σ₂ σ₃, hc_inv_norm]
    congr 1; field_simp [hσ₁.ne']
  let q : FadingState → ℝ × ℝ × ℝ := fun s ↦
    (r * (p (invMap s)).1, r * (p (invMap s)).2.1, (p (invMap s)).2.2)
  have hq_nn : ∀ s, 0 ≤ (q s).1 ∧ 0 ≤ (q s).2.1 ∧ 0 ≤ (q s).2.2 := fun s ↦
    ⟨mul_nonneg hr_pos.le (hnn (invMap s)).1, mul_nonneg hr_pos.le (hnn (invMap s)).2.1,
      (hnn (invMap s)).2.2⟩
  have hinv_fav : ∀ s, invMap s ∈ fadingFavSet ν μ → s ∈ fadingFavSet ν μ := fun s hs ↦ by
    rw [mem_fadingFavSet_iff] at hs ⊢
    have hnorm : ‖(invMap s).1.1‖ ^ 2 = r * ‖s.1.1‖ ^ 2 := by
      simp [invMap, mul_pow, hc_norm]
    rw [hnorm] at hs
    have hle : r * ‖s.1.1‖ ^ 2 ≤ ‖s.1.1‖ ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hr_le
    exact lt_of_lt_of_le hs (div_le_div_of_nonneg_right hle hν.le)
  have hq_b0 : ∀ s, s ∉ fadingFavSet ν μ → (q s).2.1 = 0 := fun s hns ↦ by
    dsimp only [q]
    rw [hb0 (invMap s) (fun h ↦ hns (hinv_fav s h)), mul_zero]
  obtain ⟨ha_comp, ha_int⟩ := rayleigh_integrable_comp_of_equiv hm_fwd hm_inv hinv_fwd hmap_eq ha_i
  obtain ⟨hb_comp, hb_int⟩ := rayleigh_integrable_comp_of_equiv hm_fwd hm_inv hinv_fwd hmap_eq hb_i
  obtain ⟨hp2_comp, hp2_int⟩ :=
    rayleigh_integrable_comp_of_equiv hm_fwd hm_inv hinv_fwd hmap_eq hp2_i
  obtain ⟨hr0_comp, _⟩ := rayleigh_integrable_comp_of_equiv hm_fwd hm_inv hinv_fwd hmap_eq hr0_i
  have hqb_i : Integrable (fun s ↦ (q s).2.1) (rayleighComplexFadingMeasure σ₁' σ₂ σ₃) :=
    hb_comp.const_mul r
  have hqpow1 : (∫ s, ((q s).1 + (q s).2.1) ∂rayleighComplexFadingMeasure σ₁' σ₂ σ₃) ≤ P₁ := by
    have heq : (fun s ↦ (q s).1 + (q s).2.1) =
        fun s ↦ r * ((p (invMap s)).1 + (p (invMap s)).2.1) := by funext s; dsimp [q]; ring
    rw [heq, integral_const_mul]
    have hsum_eq : (∫ s, ((p (invMap s)).1 + (p (invMap s)).2.1)
        ∂rayleighComplexFadingMeasure σ₁' σ₂ σ₃) =
        ∫ s, ((p s).1 + (p s).2.1) ∂rayleighComplexFadingMeasure σ₁ σ₂ σ₃ := by
      rw [integral_add ha_comp hb_comp, ha_int, hb_int, ← integral_add ha_i hb_i]
    rw [hsum_eq]
    have hp1_nn : 0 ≤ ∫ s, ((p s).1 + (p s).2.1) ∂rayleighComplexFadingMeasure σ₁ σ₂ σ₃ :=
      integral_nonneg fun s ↦ add_nonneg (hnn s).1 (hnn s).2.1
    exact (mul_le_of_le_one_left hp1_nn hr_le).trans hpow1
  have hqpow2 : (∫ s, (q s).2.2 ∂rayleighComplexFadingMeasure σ₁' σ₂ σ₃) ≤ P₂ := by
    change (∫ s, (p (invMap s)).2.2 ∂rayleighComplexFadingMeasure σ₁' σ₂ σ₃) ≤ P₂
    rw [hp2_int]; exact hpow2
  have hpt_r1 : ∀ s, fadingInstSecrecyRate ν μ (invMap s) (p (invMap s)).2.1 ≤
      fadingInstSecrecyRate ν μ s (q s).2.1 := fun s ↦ by
    by_cases hs : invMap s ∈ fadingFavSet ν μ
    · have hs' : s ∈ fadingFavSet ν μ := hinv_fav s hs
      rw [fadingInstSecrecyRate_of_mem hs, fadingInstSecrecyRate_of_mem hs']
      have h1 : (p (invMap s)).2.1 * ‖(invMap s).1.1‖ ^ 2 = (q s).2.1 * ‖s.1.1‖ ^ 2 := by
        dsimp [q, invMap]; rw [norm_mul, mul_pow, hc_norm]; ring
      have h2 : (q s).2.1 * ‖(invMap s).2.1‖ ^ 2 ≤ (p (invMap s)).2.1 * ‖(invMap s).2.1‖ ^ 2 := by
        dsimp [q]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (hnn (invMap s)).2.1 hr_le)
          (sq_nonneg _)
      have hg_eq : ‖(invMap s).2.1‖ ^ 2 = ‖s.2.1‖ ^ 2 := rfl
      rw [h1, ← hg_eq]
      have hlog_le : Real.logb 2 (1 + (q s).2.1 * ‖(invMap s).2.1‖ ^ 2 / μ) ≤
          Real.logb 2 (1 + (p (invMap s)).2.1 * ‖(invMap s).2.1‖ ^ 2 / μ) :=
        Real.logb_le_logb_of_le one_lt_two (by have := (hq_nn s).2.1; positivity) (by gcongr)
      linarith
    · rw [fadingInstSecrecyRate_of_not_mem hs]
      exact fadingInstSecrecyRate_nonneg hμ s (hq_nn s).2.1
  have hpt_r0 : ∀ s, fadingInstCommonRate ν μ (invMap s) (p (invMap s)).1 (p (invMap s)).2.1
      (p (invMap s)).2.2 = fadingInstCommonRate ν μ s (q s).1 (q s).2.1 (q s).2.2 := fun s ↦ by
    have hchi_eq : fadingChi (invMap s) (p (invMap s)).1 (p (invMap s)).2.2 =
        fadingChi s (q s).1 (q s).2.2 := by
      rw [fadingChi_def, fadingChi_def]
      have hn1 : ‖(invMap s).1.1‖ = Real.sqrt r * ‖s.1.1‖ := by
        have hnc : ‖c‖ = Real.sqrt r := by
          simp [c, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        dsimp [invMap]; rw [norm_mul, hnc]
      have hsq : Real.sqrt (q s).1 * ‖s.1.1‖ = Real.sqrt (p (invMap s)).1 * ‖(invMap s).1.1‖ := by
        dsimp [q]; rw [Real.sqrt_mul hr_pos.le, hn1]; ring
      dsimp [q, invMap]; rw [hsq]
    have hden_eq : (q s).2.1 * ‖s.1.1‖ ^ 2 + ν =
        (p (invMap s)).2.1 * ‖(invMap s).1.1‖ ^ 2 + ν := by
      dsimp [q, invMap]; rw [norm_mul, mul_pow, hc_norm]; ring
    rw [fadingInstCommonRate_eq_of_compl_zero (hb0 (invMap s)),
      fadingInstCommonRate_eq_of_compl_zero (hq_b0 s), hchi_eq, hden_eq]
  have hr1_int_q := integrable_rayleigh_secrecyRate_of_le_b hν hμ (fun s ↦ (hq_nn s).2.1) hqb_i
  have hr0_int_q := integrable_rayleigh_commonRate_pullback hr0_comp hpt_r0
  exact rayleigh_fadingPowerSet_transport hm_fwd hm_inv hinv_fwd hmap_eq hp hq_nn hq_b0
    ⟨r, hr_pos.le, fun _ ↦ le_rfl⟩ ⟨r, hr_pos.le, fun _ ↦ le_rfl⟩
    ⟨1, zero_le_one, fun _ ↦ by simp [q]⟩
    ⟨(ha_comp.const_mul r).aestronglyMeasurable, hqb_i.aestronglyMeasurable,
      hp2_comp.aestronglyMeasurable⟩
    hqpow1 hqpow2 hpt_r1 (fun s ↦ (hpt_r0 s).le) hr1_int_q hr0_int_q hR₀ hR₁ hR₁_le hR₀_le

/-- **Full-region ergodic Rayleigh monotonicity in $\sigma_2$ (Section V, Fig. 5, lines 793–795)**:
for $0 < \sigma_2 \le \sigma_2'$, increasing User 2's fading power expands the entire ergodic
secrecy capacity region. -/
theorem rayleighComplexFading_capacityRegion_mono_sigma2 {σ₁ σ₂ σ₂' σ₃ ν μ P₁ P₂ : ℝ}
    (hσ₂ : 0 < σ₂) (hσ : σ₂ ≤ σ₂') :
    fadingSecrecyCapacityRegion (rayleighComplexFadingMeasure σ₁ σ₂ σ₃) ν μ P₁ P₂ ⊆
      fadingSecrecyCapacityRegion (rayleighComplexFadingMeasure σ₁ σ₂' σ₃) ν μ P₁ P₂ := by
  classical
  rintro ⟨R₀, R₁⟩ ⟨hR₀, hR₁, p, hp, hR₁_le, hR₀_le⟩
  obtain ⟨hnn, hb0, ha_i, hb_i, hp2_i, hr1_i, hr0_i, hpow1, hpow2⟩ :=
    (mem_fadingPowerSet_iff _ _ _ _ _ _).mp hp
  set r : ℝ := σ₂ / σ₂'
  have hσ₂' : 0 < σ₂' := hσ₂.trans_le hσ
  have hr_pos : 0 < r := div_pos hσ₂ hσ₂'
  have hr_le : r ≤ 1 := (div_le_one hσ₂').mpr hσ
  let c : ℂ := (Real.sqrt r : ℂ)
  have hc_norm : ‖c‖ ^ 2 = r := by simp [c, Complex.norm_real, Real.sq_sqrt hr_pos.le]
  have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr_pos).ne'
  let fwdMap : FadingState → FadingState := fun s ↦ ((s.1.1, c⁻¹ * s.1.2), s.2)
  let invMap : FadingState → FadingState := fun s ↦ ((s.1.1, c * s.1.2), s.2)
  have hm_fwd : Measurable fwdMap :=
    ((measurable_fst.comp measurable_fst).prodMk
      (measurable_const.mul (measurable_snd.comp measurable_fst))).prodMk measurable_snd
  have hm_inv : Measurable invMap :=
    ((measurable_fst.comp measurable_fst).prodMk
      (measurable_const.mul (measurable_snd.comp measurable_fst))).prodMk measurable_snd
  have hinv_fwd : ∀ s, invMap (fwdMap s) = s := fun s ↦ by
    simp [invMap, fwdMap, ← mul_assoc, mul_inv_cancel₀ hc_ne]
  have hmap_eq : (rayleighComplexFadingMeasure σ₁ σ₂ σ₃).map fwdMap =
      rayleighComplexFadingMeasure σ₁ σ₂' σ₃ := by
    have hc_inv_norm : ‖c⁻¹‖ ^ 2 = σ₂' / σ₂ := by
      rw [norm_inv, inv_pow, hc_norm, inv_div]
    rw [rayleighComplexFadingMeasure_map_scale2 c⁻¹ σ₁ hσ₂.le σ₃, hc_inv_norm]
    congr 1; field_simp [hσ₂.ne']
  let q : FadingState → ℝ × ℝ × ℝ := fun s ↦
    ((p (invMap s)).1, (p (invMap s)).2.1, r * (p (invMap s)).2.2)
  have hq_nn : ∀ s, 0 ≤ (q s).1 ∧ 0 ≤ (q s).2.1 ∧ 0 ≤ (q s).2.2 := fun s ↦
    ⟨(hnn (invMap s)).1, (hnn (invMap s)).2.1, mul_nonneg hr_pos.le (hnn (invMap s)).2.2⟩
  have hinv_fav : ∀ s, invMap s ∈ fadingFavSet ν μ ↔ s ∈ fadingFavSet ν μ := fun s ↦ by
    simp [invMap, fadingFavSet_def]
  have hq_b0 : ∀ s, s ∉ fadingFavSet ν μ → (q s).2.1 = 0 := fun s hns ↦
    hb0 (invMap s) (fun h ↦ hns ((hinv_fav s).mp h))
  obtain ⟨ha_comp, ha_int⟩ := rayleigh_integrable_comp_of_equiv hm_fwd hm_inv hinv_fwd hmap_eq ha_i
  obtain ⟨hb_comp, hb_int⟩ := rayleigh_integrable_comp_of_equiv hm_fwd hm_inv hinv_fwd hmap_eq hb_i
  obtain ⟨hp2_comp, hp2_int⟩ :=
    rayleigh_integrable_comp_of_equiv hm_fwd hm_inv hinv_fwd hmap_eq hp2_i
  obtain ⟨hr1_comp, _⟩ := rayleigh_integrable_comp_of_equiv hm_fwd hm_inv hinv_fwd hmap_eq hr1_i
  obtain ⟨hr0_comp, _⟩ := rayleigh_integrable_comp_of_equiv hm_fwd hm_inv hinv_fwd hmap_eq hr0_i
  have hqpow1 : (∫ s, ((q s).1 + (q s).2.1) ∂rayleighComplexFadingMeasure σ₁ σ₂' σ₃) ≤ P₁ := by
    have hsum_eq : (∫ s, ((q s).1 + (q s).2.1) ∂rayleighComplexFadingMeasure σ₁ σ₂' σ₃) =
        ∫ s, ((p s).1 + (p s).2.1) ∂rayleighComplexFadingMeasure σ₁ σ₂ σ₃ := by
      calc
        (∫ s, ((q s).1 + (q s).2.1) ∂rayleighComplexFadingMeasure σ₁ σ₂' σ₃)
            = ∫ s, (p (invMap s)).1 ∂rayleighComplexFadingMeasure σ₁ σ₂' σ₃ +
                ∫ s, (p (invMap s)).2.1 ∂rayleighComplexFadingMeasure σ₁ σ₂' σ₃ :=
              integral_add ha_comp hb_comp
        _ = ∫ s, (p s).1 ∂rayleighComplexFadingMeasure σ₁ σ₂ σ₃ +
                ∫ s, (p s).2.1 ∂rayleighComplexFadingMeasure σ₁ σ₂ σ₃ := by
              rw [ha_int, hb_int]
        _ = ∫ s, ((p s).1 + (p s).2.1) ∂rayleighComplexFadingMeasure σ₁ σ₂ σ₃ :=
              (integral_add ha_i hb_i).symm
    rw [hsum_eq]; exact hpow1
  have hqpow2 : (∫ s, (q s).2.2 ∂rayleighComplexFadingMeasure σ₁ σ₂' σ₃) ≤ P₂ := by
    have heq : (fun s ↦ (q s).2.2) = fun s ↦ r * (p (invMap s)).2.2 := rfl
    rw [heq, integral_const_mul, hp2_int]
    have hp2_nn : 0 ≤ ∫ s, (p s).2.2 ∂rayleighComplexFadingMeasure σ₁ σ₂ σ₃ :=
      integral_nonneg fun s ↦ (hnn s).2.2
    exact (mul_le_of_le_one_left hp2_nn hr_le).trans hpow2
  have hpt_r1 : ∀ s, fadingInstSecrecyRate ν μ (invMap s) (p (invMap s)).2.1 =
      fadingInstSecrecyRate ν μ s (q s).2.1 := fun s ↦ by
    by_cases hs : s ∈ fadingFavSet ν μ
    · have hs' : invMap s ∈ fadingFavSet ν μ := (hinv_fav s).mpr hs
      rw [fadingInstSecrecyRate_of_mem hs', fadingInstSecrecyRate_of_mem hs]
    · have hs' : invMap s ∉ fadingFavSet ν μ := fun h ↦ hs ((hinv_fav s).mp h)
      rw [fadingInstSecrecyRate_of_not_mem hs', fadingInstSecrecyRate_of_not_mem hs]
  have hpt_r0 : ∀ s, fadingInstCommonRate ν μ (invMap s) (p (invMap s)).1 (p (invMap s)).2.1
      (p (invMap s)).2.2 = fadingInstCommonRate ν μ s (q s).1 (q s).2.1 (q s).2.2 := fun s ↦ by
    have hchi_eq : fadingChi (invMap s) (p (invMap s)).1 (p (invMap s)).2.2 =
        fadingChi s (q s).1 (q s).2.2 := by
      rw [fadingChi_def, fadingChi_def]
      have hn2 : ‖(invMap s).1.2‖ = Real.sqrt r * ‖s.1.2‖ := by
        have hnc : ‖c‖ = Real.sqrt r := by
          simp [c, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        dsimp [invMap]; rw [norm_mul, hnc]
      have hsq : Real.sqrt (q s).2.2 * ‖s.1.2‖ =
          Real.sqrt (p (invMap s)).2.2 * ‖(invMap s).1.2‖ := by
        dsimp [q]; rw [Real.sqrt_mul hr_pos.le, hn2]; ring
      dsimp [q, invMap]; rw [hsq]
    rw [fadingInstCommonRate_eq_of_compl_zero (hb0 (invMap s)),
      fadingInstCommonRate_eq_of_compl_zero (hq_b0 s), hchi_eq]
  have hr1_int_q : Integrable (fun s ↦ fadingInstSecrecyRate ν μ s (q s).2.1)
      (rayleighComplexFadingMeasure σ₁ σ₂' σ₃) := by
    have heq : (fun s ↦ fadingInstSecrecyRate ν μ s (q s).2.1) =
        fun s ↦ fadingInstSecrecyRate ν μ (invMap s) (p (invMap s)).2.1 :=
      funext fun s ↦ (hpt_r1 s).symm
    rw [heq]; exact hr1_comp
  have hr0_int_q := integrable_rayleigh_commonRate_pullback hr0_comp hpt_r0
  exact rayleigh_fadingPowerSet_transport hm_fwd hm_inv hinv_fwd hmap_eq hp hq_nn hq_b0
    ⟨1, zero_le_one, fun _ ↦ by simp [q]⟩ ⟨1, zero_le_one, fun _ ↦ by simp [q]⟩
    ⟨r, hr_pos.le, fun _ ↦ le_rfl⟩
    ⟨ha_comp.aestronglyMeasurable, hb_comp.aestronglyMeasurable,
      (hp2_comp.const_mul r).aestronglyMeasurable⟩
    hqpow1 hqpow2 (fun s ↦ (hpt_r1 s).le) (fun s ↦ (hpt_r0 s).le) hr1_int_q hr0_int_q
    hR₀ hR₁ hR₁_le hR₀_le

/-- **Full-region ergodic Rayleigh antitonicity in $\sigma_3$ (Section V, Fig. 6, lines 796–798)**:
for $0 < \sigma_3' \le \sigma_3$, decreasing the eavesdropper fading power expands the entire
ergodic
secrecy capacity region. -/
theorem rayleighComplexFading_capacityRegion_anti_sigma3 {σ₁ σ₂ σ₃ σ₃' ν μ P₁ P₂ : ℝ}
    (hσ₃' : 0 < σ₃') (hσ : σ₃' ≤ σ₃) (hν : 0 < ν) (hμ : 0 < μ) :
    fadingSecrecyCapacityRegion (rayleighComplexFadingMeasure σ₁ σ₂ σ₃) ν μ P₁ P₂ ⊆
      fadingSecrecyCapacityRegion (rayleighComplexFadingMeasure σ₁ σ₂ σ₃') ν μ P₁ P₂ := by
  classical
  rintro ⟨R₀, R₁⟩ ⟨hR₀, hR₁, p, hp, hR₁_le, hR₀_le⟩
  obtain ⟨hnn, hb0, ha_i, hb_i, hp2_i, _, hr0_i, hpow1, hpow2⟩ :=
    (mem_fadingPowerSet_iff _ _ _ _ _ _).mp hp
  set r : ℝ := σ₃' / σ₃
  have hσ₃ : 0 < σ₃ := hσ₃'.trans_le hσ
  have hr_pos : 0 < r := div_pos hσ₃' hσ₃
  have hr_le : r ≤ 1 := (div_le_one hσ₃).mpr hσ
  let c : ℂ := (Real.sqrt r : ℂ)
  have hc_norm : ‖c‖ ^ 2 = r := by simp [c, Complex.norm_real, Real.sq_sqrt hr_pos.le]
  have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr_pos).ne'
  let fwdMap : FadingState → FadingState := fun s ↦ (s.1, (c * s.2.1, s.2.2))
  let invMap : FadingState → FadingState := fun s ↦ (s.1, (c⁻¹ * s.2.1, s.2.2))
  have hm_fwd : Measurable fwdMap :=
    measurable_fst.prodMk ((measurable_const.mul (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))
  have hm_inv : Measurable invMap :=
    measurable_fst.prodMk ((measurable_const.mul (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))
  have hinv_fwd : ∀ s, invMap (fwdMap s) = s := fun s ↦ by
    simp [invMap, fwdMap, ← mul_assoc, inv_mul_cancel₀ hc_ne]
  have hmap_eq : (rayleighComplexFadingMeasure σ₁ σ₂ σ₃).map fwdMap =
      rayleighComplexFadingMeasure σ₁ σ₂ σ₃' := by
    rw [rayleighComplexFadingMeasure_map_scale3 c σ₁ σ₂ hσ₃.le, hc_norm]
    congr 1; dsimp only [r]; field_simp [hσ₃.ne']
  let q : FadingState → ℝ × ℝ × ℝ := fun s ↦ p (invMap s)
  have hq_nn : ∀ s, 0 ≤ (q s).1 ∧ 0 ≤ (q s).2.1 ∧ 0 ≤ (q s).2.2 := fun s ↦ hnn (invMap s)
  have hinv_fav : ∀ s, invMap s ∈ fadingFavSet ν μ → s ∈ fadingFavSet ν μ := fun s hs ↦ by
    rw [mem_fadingFavSet_iff] at hs ⊢
    have hnorm : ‖(invMap s).2.1‖ ^ 2 = r⁻¹ * ‖s.2.1‖ ^ 2 := by
      simp [invMap, norm_inv, mul_pow, hc_norm]
    have h1 : (invMap s).1.1 = s.1.1 := rfl
    rw [hnorm, h1] at hs
    have hle : ‖s.2.1‖ ^ 2 ≤ r⁻¹ * ‖s.2.1‖ ^ 2 := by
      have : 1 ≤ r⁻¹ := (one_le_inv₀ hr_pos).mpr hr_le
      nlinarith [sq_nonneg ‖s.2.1‖]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right hle hμ.le) hs
  have hq_b0 : ∀ s, s ∉ fadingFavSet ν μ → (q s).2.1 = 0 := fun s hns ↦
    hb0 (invMap s) (fun h ↦ hns (hinv_fav s h))
  obtain ⟨ha_comp, ha_int⟩ := rayleigh_integrable_comp_of_equiv hm_fwd hm_inv hinv_fwd hmap_eq ha_i
  obtain ⟨hb_comp, hb_int⟩ := rayleigh_integrable_comp_of_equiv hm_fwd hm_inv hinv_fwd hmap_eq hb_i
  obtain ⟨hp2_comp, hp2_int⟩ :=
    rayleigh_integrable_comp_of_equiv hm_fwd hm_inv hinv_fwd hmap_eq hp2_i
  obtain ⟨hr0_comp, _⟩ := rayleigh_integrable_comp_of_equiv hm_fwd hm_inv hinv_fwd hmap_eq hr0_i
  have hqpow1 : (∫ s, ((q s).1 + (q s).2.1) ∂rayleighComplexFadingMeasure σ₁ σ₂ σ₃') ≤ P₁ := by
    have hsum_eq : (∫ s, ((q s).1 + (q s).2.1) ∂rayleighComplexFadingMeasure σ₁ σ₂ σ₃') =
        ∫ s, ((p s).1 + (p s).2.1) ∂rayleighComplexFadingMeasure σ₁ σ₂ σ₃ := by
      dsimp only [q]
      rw [integral_add ha_comp hb_comp, ha_int, hb_int, ← integral_add ha_i hb_i]
    rw [hsum_eq]; exact hpow1
  have hqpow2 : (∫ s, (q s).2.2 ∂rayleighComplexFadingMeasure σ₁ σ₂ σ₃') ≤ P₂ := by
    change (∫ s, (p (invMap s)).2.2 ∂rayleighComplexFadingMeasure σ₁ σ₂ σ₃') ≤ P₂
    rw [hp2_int]; exact hpow2
  have hpt_r1 : ∀ s, fadingInstSecrecyRate ν μ (invMap s) (p (invMap s)).2.1 ≤
      fadingInstSecrecyRate ν μ s (q s).2.1 := fun s ↦ by
    by_cases hs : invMap s ∈ fadingFavSet ν μ
    · have hs' : s ∈ fadingFavSet ν μ := hinv_fav s hs
      rw [fadingInstSecrecyRate_of_mem hs, fadingInstSecrecyRate_of_mem hs']
      have h1 : (invMap s).1.1 = s.1.1 := rfl
      have hnorm : ‖s.2.1‖ ^ 2 ≤ ‖(invMap s).2.1‖ ^ 2 := by
        simp [invMap, norm_inv, mul_pow, hc_norm]
        have : 1 ≤ r⁻¹ := (one_le_inv₀ hr_pos).mpr hr_le
        nlinarith [sq_nonneg ‖s.2.1‖]
      have hq_b_eq : (q s).2.1 = (p (invMap s)).2.1 := rfl
      rw [h1, ← hq_b_eq]
      have hq_b_nn : 0 ≤ (q s).2.1 := (hq_nn s).2.1
      have hlog_le : Real.logb 2 (1 + (q s).2.1 * ‖s.2.1‖ ^ 2 / μ) ≤
          Real.logb 2 (1 + (q s).2.1 * ‖(invMap s).2.1‖ ^ 2 / μ) :=
        Real.logb_le_logb_of_le one_lt_two (by positivity) (by gcongr)
      linarith
    · rw [fadingInstSecrecyRate_of_not_mem hs]
      exact fadingInstSecrecyRate_nonneg hμ s (hq_nn s).2.1
  have hpt_r0 : ∀ s, fadingInstCommonRate ν μ (invMap s) (p (invMap s)).1 (p (invMap s)).2.1
      (p (invMap s)).2.2 = fadingInstCommonRate ν μ s (q s).1 (q s).2.1 (q s).2.2 := fun s ↦ by
    rw [fadingInstCommonRate_eq_of_compl_zero (hb0 (invMap s)),
      fadingInstCommonRate_eq_of_compl_zero (hq_b0 s)]
    rfl
  have hr1_int_q := integrable_rayleigh_secrecyRate_of_le_b hν hμ (fun s ↦ (hq_nn s).2.1) hb_comp
  have hr0_int_q := integrable_rayleigh_commonRate_pullback hr0_comp hpt_r0
  exact rayleigh_fadingPowerSet_transport hm_fwd hm_inv hinv_fwd hmap_eq hp hq_nn hq_b0
    ⟨1, zero_le_one, fun _ ↦ by simp [q]⟩ ⟨1, zero_le_one, fun _ ↦ by simp [q]⟩
    ⟨1, zero_le_one, fun _ ↦ by simp [q]⟩
    ⟨ha_comp.aestronglyMeasurable, hb_comp.aestronglyMeasurable, hp2_comp.aestronglyMeasurable⟩
    hqpow1 hqpow2 hpt_r1 (fun s ↦ (hpt_r0 s).le) hr1_int_q hr0_int_q hR₀ hR₁ hR₁_le hR₀_le

end Papers.arxiv_0910_4613
