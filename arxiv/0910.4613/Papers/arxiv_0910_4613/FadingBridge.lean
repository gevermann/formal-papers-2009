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
public import Papers.arxiv_0910_4613.FadingConverse
public import Papers.arxiv_0910_4613.FadingPairBound

/-!
# Finite-State Fading Bridge Between Theorem 3 and Corollary 1 (Section IV)

Provides the complete finite-state reduction between Theorem 3 (Eq. 13) and
Corollary 1 (Eqs. 23–29) of Ruoheng Liu, Yingbin Liang, and H. Vincent Poor,
*"Fading Cognitive Multiple-Access Channels With Confidential Messages"* (`arXiv:0910.4613v1`),
under standard Lean axioms:

1. General asymmetric-I/Q coupled converse `corollary1_finite_state_fading_converse` and equal-I/Q
   specialization `corollary1_finite_state_fading_converse_symm` (handling both nonzero and zero
   eavesdropper gain `g₁`);
2. Coherent complex Gaussian achievability `corollary1_finite_state_fading_achievability`;
3. Concrete 2-state non-vacuity witnesses `exists_corollary1_finite_state_witness` and
   `exists_corollary1_asymmetric_iq_witness` with active favorable and unfavorable fading states
   and strictly positive common and confidential rates.
-/

public section

namespace Papers.arxiv_0910_4613

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

/-- **Finite-State Fading Coupled Converse (General Asymmetric I/Q)**: for any finite-state fading
distribution `finiteFadingMeasure w s` with injective state map `s`, positive noise variances
`ν, μ`, trade-off weight `γ₁ ≥ 0`, and coupled real I/Q input laws `(μQX₂ j c, κ₁ j c)` satisfying
arbitrary nonnegative per-coordinate power bounds `p₁c j c * ‖h₁,j‖²` and `p₂c j c * ‖h₂,j‖²`
with ergodic averages `∑ j, w j * (p₁c j 0 + p₁c j 1) ≤ P₁` and
`∑ j, w j * (p₂c j 0 + p₂c j 1) ≤ P₂`, there exists an admissible fading power allocation
`p ∈ fadingPowerSet` whose ergodic weighted sum rate upper-bounds the ergodic weighted sum of
coupled I/Q mutual informations. -/
theorem corollary1_finite_state_fading_converse {L : ℕ} {α : Fin L → Fin 2 → Type*}
    [∀ j c, MeasurableSpace (α j c)] {w : Fin L → ℝ} {p₁c p₂c : Fin L → Fin 2 → ℝ}
    {s : Fin L → FadingState} {ν μ P₁ P₂ γ₁ : ℝ}
    (μQX₂ : ∀ j c, Measure (α j c × ℝ)) [∀ j c, IsProbabilityMeasure (μQX₂ j c)]
    (κ₁ : ∀ j c, Kernel (α j c × ℝ) ℝ) [∀ j c, IsMarkovKernel (κ₁ j c)]
    (hw : ∀ j, 0 ≤ w j) (hs_inj : Function.Injective s)
    (hγ : 0 ≤ γ₁) (hν : 0 < ν) (hμ : 0 < μ)
    (hp₁_nn : ∀ j c, 0 ≤ p₁c j c) (hp₂_nn : ∀ j c, 0 ≤ p₂c j c)
    (hX₁ : ∀ j c, MemLp (fun z : (α j c × ℝ) × ℝ ↦ z.2) 2 (jointLaw (μQX₂ j c) (κ₁ j c)))
    (hX₂ : ∀ j c, MemLp (fun q : α j c × ℝ ↦ q.2) 2 (μQX₂ j c))
    (hp₁ : ∀ j c, ∫ q, (∫ x₁, x₁ ^ 2 ∂(κ₁ j c q)) ∂(μQX₂ j c) ≤ p₁c j c * ‖(s j).1.1‖ ^ 2)
    (hp₂ : ∀ j c, ∫ q, q.2 ^ 2 ∂(μQX₂ j c) ≤ p₂c j c * ‖(s j).1.2‖ ^ 2)
    (havg₁ : ∑ j : Fin L, w j * (p₁c j 0 + p₁c j 1) ≤ P₁)
    (havg₂ : ∑ j : Fin L, w j * (p₂c j 0 + p₂c j 1) ≤ P₂)
    (hEnt_ν : ∀ j c, s j ∈ fadingFavSet ν μ → Integrable
      (fun q ↦ (diffEntropy (κ₁ j c q ∗
        gaussianReal 0 (fadingEffDestNoise ν).toNNReal)).toReal) (μQX₂ j c))
    (hEnt_μ : ∀ j c, s j ∈ fadingFavSet ν μ → ‖(s j).2.1‖ ≠ 0 → Integrable
      (fun q ↦ (diffEntropy (κ₁ j c q ∗
        gaussianReal 0 (fadingEffEavesNoise μ (s j)).toNNReal)).toReal) (μQX₂ j c)) :
    ∃ p ∈ fadingPowerSet (finiteFadingMeasure w s) ν μ P₁ P₂,
      (∑ j : Fin L, w j * ∑ c : Fin 2,
          fadingCoordWeightedMI ν μ γ₁ (s j) (μQX₂ j c) (κ₁ j c)) ≤
        ((∫ x, fadingInstCommonRate ν μ x (p x).1 (p x).2.1 (p x).2.2
            ∂(finiteFadingMeasure w s)) +
          γ₁ * (∫ x, fadingInstSecrecyRate ν μ x (p x).2.1
            ∂(finiteFadingMeasure w s))) * Real.log 2 := by
  classical
  have hlog2_nn : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
  have hex (j : Fin L) : ∃ b_j : ℝ, 0 ≤ b_j ∧ b_j ≤ p₁c j 0 + p₁c j 1 ∧
      (s j ∉ fadingFavSet ν μ → b_j = 0) ∧
      (∑ c : Fin 2, fadingCoordWeightedMI ν μ γ₁ (s j) (μQX₂ j c) (κ₁ j c)) ≤
        (fadingInstCommonRate ν μ (s j) (p₁c j 0 + p₁c j 1 - b_j) b_j
            (p₂c j 0 + p₂c j 1) +
          γ₁ * fadingInstSecrecyRate ν μ (s j) b_j) * Real.log 2 := by
    obtain ⟨α₀, hα₀0, hα₀1, hα₀u, hbd₀⟩ := fading_coord_converse_bound (hX₁ j 0) (hX₂ j 0)
      hγ hν hμ (mul_nonneg zero_le_two (hp₁_nn j 0)) (mul_nonneg zero_le_two (hp₂_nn j 0))
      (by linarith [hp₁ j 0]) (by linarith [hp₂ j 0]) (hEnt_ν j 0) (hEnt_μ j 0)
    obtain ⟨α₁, hα₁0, hα₁1, hα₁u, hbd₁⟩ := fading_coord_converse_bound (hX₁ j 1) (hX₂ j 1)
      hγ hν hμ (mul_nonneg zero_le_two (hp₁_nn j 1)) (mul_nonneg zero_le_two (hp₂_nn j 1))
      (by linarith [hp₁ j 1]) (by linarith [hp₂ j 1]) (hEnt_ν j 1) (hEnt_μ j 1)
    obtain ⟨b_j, hb0, hbp₁, hbu, hpair⟩ := fading_pair_coord_bound hν hμ hγ
      (hp₁_nn j 0) (hp₁_nn j 1) (hp₂_nn j 0) (hp₂_nn j 1)
      hα₀0 hα₀1 hα₁0 hα₁1 hα₀u hα₁u
    refine ⟨b_j, hb0, hbp₁, hbu, ?_⟩
    rw [Fin.sum_univ_two]
    have hm0 : α₀ * (2 * p₁c j 0) = 2 * (α₀ * p₁c j 0) := by ring
    have hm1 : (1 - α₀) * (2 * p₁c j 0) = 2 * ((1 - α₀) * p₁c j 0) := by ring
    have hn0 : α₁ * (2 * p₁c j 1) = 2 * (α₁ * p₁c j 1) := by ring
    have hn1 : (1 - α₁) * (2 * p₁c j 1) = 2 * ((1 - α₁) * p₁c j 1) := by ring
    rw [hm0, hm1] at hbd₀
    rw [hn0, hn1] at hbd₁
    have hsum := add_le_add hbd₀ hbd₁
    have hmul := mul_le_mul_of_nonneg_right hpair hlog2_nn
    linarith
  choose b_vec hb0 hbp₁ hb_unfav hb_bd using hex
  let p : FadingState → ℝ × ℝ × ℝ := fun x ↦
    if h : ∃ j : Fin L, s j = x then
      (p₁c h.choose 0 + p₁c h.choose 1 - b_vec h.choose, b_vec h.choose,
        p₂c h.choose 0 + p₂c h.choose 1)
    else (0, 0, 0)
  have hp_at (j : Fin L) :
      p (s j) = (p₁c j 0 + p₁c j 1 - b_vec j, b_vec j, p₂c j 0 + p₂c j 1) := by
    dsimp only [p]; split_ifs with h
    · rw [hs_inj h.choose_spec]
    · exact False.elim (h ⟨j, rfl⟩)
  have hp_mem : p ∈ fadingPowerSet (finiteFadingMeasure w s) ν μ P₁ P₂ := by
    rw [mem_fadingPowerSet_iff]
    refine ⟨?_, ?_, integrable_finiteFadingMeasure w s _, integrable_finiteFadingMeasure w s _,
      integrable_finiteFadingMeasure w s _, integrable_finiteFadingMeasure w s _,
      integrable_finiteFadingMeasure w s _, ?_, ?_⟩
    · intro x; dsimp only [p]; split_ifs with h
      · exact ⟨sub_nonneg.mpr (hbp₁ _), hb0 _, add_nonneg (hp₂_nn _ 0) (hp₂_nn _ 1)⟩
      · exact ⟨le_rfl, le_rfl, le_rfl⟩
    · intro x hx; dsimp only [p]; split_ifs with h
      · have hns : s h.choose ∉ fadingFavSet ν μ := by rwa [h.choose_spec]
        exact hb_unfav h.choose hns
      · rfl
    · rw [integral_finiteFadingMeasure hw]
      exact (Finset.sum_congr rfl fun j _ ↦ by rw [hp_at j]; ring).trans_le havg₁
    · rw [integral_finiteFadingMeasure hw]
      exact (Finset.sum_congr rfl fun j _ ↦ by rw [hp_at j]).trans_le havg₂
  refine ⟨p, hp_mem, ?_⟩
  rw [integral_finiteFadingMeasure hw, integral_finiteFadingMeasure hw, Finset.mul_sum,
    ← Finset.sum_add_distrib, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hterm := mul_le_mul_of_nonneg_left (hb_bd j) (hw j)
  rw [hp_at j]; linarith

/-- **Finite-State Fading Coupled Converse (Symmetric Equal-I/Q Specialization)**:
specialization of `corollary1_finite_state_fading_converse` to equal I/Q per-coordinate power
budgets `p₁ j * ‖h₁,j‖² / 2` and `p₂ j * ‖h₂,j‖² / 2`. -/
theorem corollary1_finite_state_fading_converse_symm {L : ℕ} {α : Fin L → Fin 2 → Type*}
    [∀ j c, MeasurableSpace (α j c)] {w p₁ p₂ : Fin L → ℝ} {s : Fin L → FadingState}
    {ν μ P₁ P₂ γ₁ : ℝ}
    (μQX₂ : ∀ j c, Measure (α j c × ℝ)) [∀ j c, IsProbabilityMeasure (μQX₂ j c)]
    (κ₁ : ∀ j c, Kernel (α j c × ℝ) ℝ) [∀ j c, IsMarkovKernel (κ₁ j c)]
    (hw : ∀ j, 0 ≤ w j) (hs_inj : Function.Injective s)
    (hγ : 0 ≤ γ₁) (hν : 0 < ν) (hμ : 0 < μ)
    (hp₁_nn : ∀ j, 0 ≤ p₁ j) (hp₂_nn : ∀ j, 0 ≤ p₂ j)
    (hX₁ : ∀ j c, MemLp (fun z : (α j c × ℝ) × ℝ ↦ z.2) 2 (jointLaw (μQX₂ j c) (κ₁ j c)))
    (hX₂ : ∀ j c, MemLp (fun q : α j c × ℝ ↦ q.2) 2 (μQX₂ j c))
    (hp₁ : ∀ j c, ∫ q, (∫ x₁, x₁ ^ 2 ∂(κ₁ j c q)) ∂(μQX₂ j c) ≤ p₁ j * ‖(s j).1.1‖ ^ 2 / 2)
    (hp₂ : ∀ j c, ∫ q, q.2 ^ 2 ∂(μQX₂ j c) ≤ p₂ j * ‖(s j).1.2‖ ^ 2 / 2)
    (havg₁ : ∑ j : Fin L, w j * p₁ j ≤ P₁) (havg₂ : ∑ j : Fin L, w j * p₂ j ≤ P₂)
    (hEnt_ν : ∀ j c, s j ∈ fadingFavSet ν μ → Integrable
      (fun q ↦ (diffEntropy (κ₁ j c q ∗
        gaussianReal 0 (fadingEffDestNoise ν).toNNReal)).toReal) (μQX₂ j c))
    (hEnt_μ : ∀ j c, s j ∈ fadingFavSet ν μ → ‖(s j).2.1‖ ≠ 0 → Integrable
      (fun q ↦ (diffEntropy (κ₁ j c q ∗
        gaussianReal 0 (fadingEffEavesNoise μ (s j)).toNNReal)).toReal) (μQX₂ j c)) :
    ∃ p ∈ fadingPowerSet (finiteFadingMeasure w s) ν μ P₁ P₂,
      (∑ j : Fin L, w j * ∑ c : Fin 2,
          fadingCoordWeightedMI ν μ γ₁ (s j) (μQX₂ j c) (κ₁ j c)) ≤
        ((∫ x, fadingInstCommonRate ν μ x (p x).1 (p x).2.1 (p x).2.2
            ∂(finiteFadingMeasure w s)) +
          γ₁ * (∫ x, fadingInstSecrecyRate ν μ x (p x).2.1
            ∂(finiteFadingMeasure w s))) * Real.log 2 :=
  corollary1_finite_state_fading_converse (p₁c := fun j _ ↦ p₁ j / 2)
    (p₂c := fun j _ ↦ p₂ j / 2) μQX₂ κ₁ hw hs_inj hγ hν hμ
    (fun j _ ↦ div_nonneg (hp₁_nn j) zero_le_two)
    (fun j _ ↦ div_nonneg (hp₂_nn j) zero_le_two) hX₁ hX₂
    (fun j c ↦ by simpa [div_mul_eq_mul_div] using hp₁ j c)
    (fun j c ↦ by simpa [div_mul_eq_mul_div] using hp₂ j c)
    (by simpa [add_halves] using havg₁) (by simpa [add_halves] using havg₂) hEnt_ν hEnt_μ

/-! ### 4. Finite-State Corollary 1 Coherent Complex Gaussian Achievability -/

/-- **Finite-State Fading Coherent Complex Gaussian Achievability**: for any finite-state fading
distribution with nonnegative weights `w` and any admissible power allocation
`p ∈ fadingPowerSet (finiteFadingMeasure w s) ν μ P₁ P₂`, coherent phase-aligned complex Gaussian
superposition inputs satisfy the ergodic transmit power constraints and achieve the exact ergodic
rate pair `(R₀, R₁) ∈ fadingSecrecyCapacityRegion`. -/
theorem corollary1_finite_state_fading_achievability {L : ℕ} {w : Fin L → ℝ}
    {s : Fin L → FadingState} {ν μ P₁ P₂ : ℝ}
    (hw : ∀ j, 0 ≤ w j) (hν : 0 < ν) (hμ : 0 < μ)
    {p : FadingState → ℝ × ℝ × ℝ}
    (hp : p ∈ fadingPowerSet (finiteFadingMeasure w s) ν μ P₁ P₂) :
    let R₀ : ℝ := ∑ j : Fin L, w j *
      ((channelMutualInfo (complexGaussian1D 0 1)
        (complexAWGNKernel
          ((s j).1.1 * ((√(p (s j)).1 : ℂ) * fadingAlignPhase (s j).1.1) +
            (s j).1.2 * ((√(p (s j)).2.2 : ℂ) * fadingAlignPhase (s j).1.2))
          ((p (s j)).2.1 * ‖(s j).1.1‖ ^ 2 + ν))).toReal / Real.log 2)
    let R₁ : ℝ := ∑ j : Fin L, w j *
      ((channelMutualInfo (complexGaussian1D 0 (p (s j)).2.1)
          (complexAWGNKernel (s j).1.1 ν)).toReal / Real.log 2 -
        (channelMutualInfo (complexGaussian1D 0 (p (s j)).2.1)
          (complexAWGNKernel (s j).2.1 μ)).toReal / Real.log 2)
    (∑ j : Fin L, w j *
        (‖(√(p (s j)).1 : ℂ) * fadingAlignPhase (s j).1.1‖ ^ 2 + (p (s j)).2.1) ≤ P₁) ∧
      (∑ j : Fin L, w j *
        ‖(√(p (s j)).2.2 : ℂ) * fadingAlignPhase (s j).1.2‖ ^ 2 ≤ P₂) ∧
      R₀ = (∫ x, fadingInstCommonRate ν μ x (p x).1 (p x).2.1 (p x).2.2
        ∂(finiteFadingMeasure w s)) ∧
      R₁ = (∫ x, fadingInstSecrecyRate ν μ x (p x).2.1 ∂(finiteFadingMeasure w s)) ∧
      (R₀, R₁) ∈ fadingSecrecyCapacityRegion (finiteFadingMeasure w s) ν μ P₁ P₂ := by
  classical
  intro R₀ R₁
  obtain ⟨hnn, hb0, _, _, _, _, _, hpow1, hpow2⟩ := (mem_fadingPowerSet_iff _ _ _ _ _ _).mp hp
  have hP₁ : ∑ j : Fin L, w j *
      (‖(√(p (s j)).1 : ℂ) * fadingAlignPhase (s j).1.1‖ ^ 2 + (p (s j)).2.1) ≤ P₁ := by
    rw [integral_finiteFadingMeasure hw] at hpow1
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans_le hpow1
    simp [Complex.norm_real, Real.sq_sqrt (hnn (s j)).1]
  have hP₂ : ∑ j : Fin L, w j *
      ‖(√(p (s j)).2.2 : ℂ) * fadingAlignPhase (s j).1.2‖ ^ 2 ≤ P₂ := by
    rw [integral_finiteFadingMeasure hw] at hpow2
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans_le hpow2
    simp [Complex.norm_real, Real.sq_sqrt (hnn (s j)).2.2]
  have hR₀ : R₀ = ∫ x, fadingInstCommonRate ν μ x (p x).1 (p x).2.1 (p x).2.2
      ∂(finiteFadingMeasure w s) := by
    rw [integral_finiteFadingMeasure hw]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [toReal_channelMutualInfo_coherent_superposition_eq hν (hnn (s j)).2.1 (hb0 (s j))]
  have hR₁ : R₁ = ∫ x, fadingInstSecrecyRate ν μ x (p x).2.1 ∂(finiteFadingMeasure w s) := by
    rw [integral_finiteFadingMeasure hw]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : s j ∈ fadingFavSet ν μ
    · rw [toReal_channelMutualInfo_sub_eq_fadingInstSecrecyRate hj hν hμ (hnn (s j)).2.1]
    · have hb_zero : (p (s j)).2.1 = 0 := hb0 (s j) hj
      rw [hb_zero, fadingInstSecrecyRate_zero,
        toReal_channelMutualInfo_complexGaussian1D_complexAWGNKernel_div_log_two _ le_rfl hν,
        toReal_channelMutualInfo_complexGaussian1D_complexAWGNKernel_div_log_two _ le_rfl hμ]
      simp [complexAWGNCapacityBits_def]
  obtain ⟨hR₁_nn, hR₀_nn⟩ := integral_fadingRates_nonneg (finiteFadingMeasure w s) hν hμ hp
  refine ⟨hP₁, hP₂, hR₀, hR₁, ?_⟩
  rw [mem_fadingSecrecyCapacityRegion_iff]
  exact ⟨hR₀.symm ▸ hR₀_nn, hR₁.symm ▸ hR₁_nn, p, hp, hR₁.le, hR₀.le⟩

/-! ### 5. Concrete 2-State Non-Vacuity Witnesses -/

/-- **Non-vacuity witness for the finite-state fading bridge**: on a concrete 2-state fading
channel with uniform weights `w = ![2⁻¹, 2⁻¹]`, noises `ν = 2, μ = 2`, one favorable state
`s 0 = ((2, 1), (1, 0))`, one unfavorable state `s 1 = ((1, 1), (2, 0))`, power budgets
`(P₁, P₂) = (2, 1)`, and trade-off weight `γ₁ = 2`, all hypotheses of both
`corollary1_finite_state_fading_converse_symm` and `corollary1_finite_state_fading_achievability`
hold simultaneously with strictly positive ergodic common and confidential rates. -/
theorem exists_corollary1_finite_state_witness :
    let w : Fin 2 → ℝ := ![2⁻¹, 2⁻¹]
    let s : Fin 2 → FadingState := ![(((2 : ℂ), 1), (1, 0)), (((1 : ℂ), 1), (2, 0))]
    let p : FadingState → ℝ × ℝ × ℝ := fun x ↦
      if x = s 0 then (1, 1, 1) else if x = s 1 then (2, 0, 1) else (0, 0, 0)
    let μQX₂ : Fin 2 → Fin 2 → Measure (ℝ × ℝ) := fun j _ ↦
      gaussianSuperpositionQX₂ ((p (s j)).2.2 * ‖(s j).1.2‖ ^ 2 / 2)
    let κ₁ : Fin 2 → Fin 2 → Kernel (ℝ × ℝ) ℝ := fun j _ ↦
      gaussianSuperpositionKernel ((p (s j)).1 * ‖(s j).1.1‖ ^ 2 / 2)
        ((p (s j)).2.1 * ‖(s j).1.1‖ ^ 2 / 2)
    IsProbabilityMeasure (finiteFadingMeasure w s) ∧
      s 0 ∈ fadingFavSet 2 2 ∧ s 1 ∉ fadingFavSet 2 2 ∧
      p ∈ fadingPowerSet (finiteFadingMeasure w s) 2 2 2 1 ∧
      0 < (∫ x, fadingInstCommonRate 2 2 x (p x).1 (p x).2.1 (p x).2.2
        ∂(finiteFadingMeasure w s)) ∧
      0 < (∫ x, fadingInstSecrecyRate 2 2 x (p x).2.1 ∂(finiteFadingMeasure w s)) ∧
      ((∫ x, fadingInstCommonRate 2 2 x (p x).1 (p x).2.1 (p x).2.2
          ∂(finiteFadingMeasure w s)),
        (∫ x, fadingInstSecrecyRate 2 2 x (p x).2.1 ∂(finiteFadingMeasure w s))) ∈
        fadingSecrecyCapacityRegion (finiteFadingMeasure w s) 2 2 2 1 ∧
      ∃ q ∈ fadingPowerSet (finiteFadingMeasure w s) 2 2 2 1,
        (∑ j : Fin 2, w j * ∑ c : Fin 2,
            fadingCoordWeightedMI 2 2 2 (s j) (μQX₂ j c) (κ₁ j c)) ≤
          ((∫ x, fadingInstCommonRate 2 2 x (q x).1 (q x).2.1 (q x).2.2
              ∂(finiteFadingMeasure w s)) +
            2 * (∫ x, fadingInstSecrecyRate 2 2 x (q x).2.1
              ∂(finiteFadingMeasure w s))) * Real.log 2 := by
  intro w s p μQX₂ κ₁
  have hw : ∀ j : Fin 2, 0 ≤ w j := fun j ↦ by fin_cases j <;> norm_num [w]
  have hsum_w : ∑ j : Fin 2, w j = 1 := by simp [Fin.sum_univ_two, w]; norm_num
  have hprob : IsProbabilityMeasure (finiteFadingMeasure w s) :=
    isProbabilityMeasure_finiteFadingMeasure hw hsum_w s
  have hs01 : s 0 ≠ s 1 := fun h ↦ by
    have h1 : (2 : ℂ) = 1 := congrArg (fun x : FadingState ↦ x.1.1) h
    norm_num at h1
  have hs_inj : Function.Injective s := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (hs01 hij)
    · exact False.elim (hs01 hij.symm)
    · rfl
  have hs0_fav : s 0 ∈ fadingFavSet 2 2 := by
    rw [mem_fadingFavSet_iff]; dsimp only [s]; norm_num
  have hs1_unfav : s 1 ∉ fadingFavSet 2 2 := by
    rw [mem_fadingFavSet_iff]; dsimp only [s]; norm_num
  have hp0 : p (s 0) = (1, 1, 1) := by simp [p]
  have hp1 : p (s 1) = (2, 0, 1) := by simp [p, hs01.symm]
  have hp_mem : p ∈ fadingPowerSet (finiteFadingMeasure w s) 2 2 2 1 := by
    rw [mem_fadingPowerSet_iff]
    refine ⟨?_, ?_, integrable_finiteFadingMeasure w s _, integrable_finiteFadingMeasure w s _,
      integrable_finiteFadingMeasure w s _, integrable_finiteFadingMeasure w s _,
      integrable_finiteFadingMeasure w s _, ?_, ?_⟩
    · intro x; dsimp only [p]; split_ifs <;> norm_num
    · intro x hx; dsimp only [p]
      split_ifs with h0 h1
      · exact False.elim (hx (h0 ▸ hs0_fav))
      · rfl
      · rfl
    · rw [integral_finiteFadingMeasure hw, Fin.sum_univ_two, hp0, hp1]
      simp only [w, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
    · rw [integral_finiteFadingMeasure hw, Fin.sum_univ_two, hp0, hp1]
      simp only [w, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hcomm_pos : 0 < ∫ x, fadingInstCommonRate 2 2 x (p x).1 (p x).2.1 (p x).2.2
      ∂(finiteFadingMeasure w s) := by
    rw [integral_finiteFadingMeasure hw, Fin.sum_univ_two, hp0, hp1]
    have hc0 : 0 < fadingInstCommonRate 2 2 (s 0) 1 1 1 := by
      rw [fadingInstCommonRate_of_mem hs0_fav, fadingChi_def]
      simp only [s, Fin.isValue, Matrix.cons_val_zero]
      exact Real.logb_pos one_lt_two (by norm_num)
    have hc1 : 0 ≤ fadingInstCommonRate 2 2 (s 1) 2 0 1 :=
      fadingInstCommonRate_nonneg (by norm_num) 2 (s 1) 2 le_rfl 1
    simp only [w, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  have hconf_pos : 0 < ∫ x, fadingInstSecrecyRate 2 2 x (p x).2.1
      ∂(finiteFadingMeasure w s) := by
    rw [integral_finiteFadingMeasure hw, Fin.sum_univ_two, hp0, hp1,
      fadingInstSecrecyRate_of_mem hs0_fav, fadingInstSecrecyRate_zero]
    simp only [w, s, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hlt : Real.logb 2 (1 + 1 * ‖(1 : ℂ)‖ ^ 2 / 2) <
        Real.logb 2 (1 + 1 * ‖(2 : ℂ)‖ ^ 2 / 2) :=
      Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)
    linarith
  have hach := corollary1_finite_state_fading_achievability hw (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 2) hp_mem
  have hmem_cap : ((∫ x, fadingInstCommonRate 2 2 x (p x).1 (p x).2.1 (p x).2.2
        ∂(finiteFadingMeasure w s)),
      (∫ x, fadingInstSecrecyRate 2 2 x (p x).2.1 ∂(finiteFadingMeasure w s))) ∈
      fadingSecrecyCapacityRegion (finiteFadingMeasure w s) 2 2 2 1 := by
    rw [← hach.2.2.1, ← hach.2.2.2.1]
    exact hach.2.2.2.2
  obtain ⟨hnn, _, _, _, _, _, _, hpow1, hpow2⟩ := (mem_fadingPowerSet_iff _ _ _ _ _ _).mp hp_mem
  have hconv := @corollary1_finite_state_fading_converse_symm 2 (fun _ _ ↦ ℝ)
    (fun _ _ ↦ inferInstance) w (fun j ↦ (p (s j)).1 + (p (s j)).2.1) (fun j ↦ (p (s j)).2.2)
    s 2 2 2 1 2 μQX₂ (fun _ _ ↦ isProbabilityMeasure_gaussianSuperpositionQX₂ _)
    κ₁ (fun _ _ ↦ isMarkovKernel_gaussianSuperpositionKernel _ _) hw hs_inj
    (by norm_num) (by norm_num) (by norm_num)
    (fun j ↦ add_nonneg (hnn (s j)).1 (hnn (s j)).2.1) (fun j ↦ (hnn (s j)).2.2)
    (fun j _ ↦ memLp_snd_jointLaw_gaussianSuperposition
      (by have := (hnn (s j)).1; positivity) (by have := (hnn (s j)).2.1; positivity) _)
    (fun j _ ↦ memLp_snd_gaussianSuperpositionQX₂ _)
    (fun j _ ↦ by
      rw [gaussianSuperpositionKernel_second_moment
        (by have := (hnn (s j)).1; positivity) (by have := (hnn (s j)).2.1; positivity)]
      linarith)
    (fun j _ ↦ (gaussianSuperpositionQX₂_second_moment
      (by have := (hnn (s j)).2.2; positivity)).le)
    (by rwa [integral_finiteFadingMeasure hw] at hpow1)
    (by rwa [integral_finiteFadingMeasure hw] at hpow2)
    (fun j _ _ ↦ integrable_diffEntropy_gaussianSuperposition _
      (by have := (hnn (s j)).2.1; positivity) (by rw [fadingEffDestNoise_def]; norm_num) _)
    (fun j _ hj hg₁ ↦ integrable_diffEntropy_gaussianSuperposition _
      (by have := (hnn (s j)).2.1; positivity)
      ((by rw [fadingEffDestNoise_def]; norm_num : (0 : ℝ) < fadingEffDestNoise 2).trans
        ((mem_fadingFavSet_iff_eff_noise_lt (by norm_num) (by norm_num) hg₁).mp hj)) _)
  exact ⟨hprob, hs0_fav, hs1_unfav, hp_mem, hcomm_pos, hconf_pos, hmem_cap, hconv⟩

/-- **Asymmetric I/Q witness for the generalized finite-state fading converse**: on a 2-state
fading channel with unequal per-I/Q-coordinate powers `p₁c 0 = ![3/2, 1/2]` and
`p₂c 0 = ![3/4, 1/4]`, all hypotheses of `corollary1_finite_state_fading_converse` hold with
strictly positive coupled mutual information sum bounded above by an admissible complex fading
allocation `q ∈ fadingPowerSet`. -/
theorem exists_corollary1_asymmetric_iq_witness :
    let w : Fin 2 → ℝ := ![2⁻¹, 2⁻¹]
    let s : Fin 2 → FadingState := ![(((2 : ℂ), 1), (1, 0)), (((1 : ℂ), 1), (2, 0))]
    let p₁c : Fin 2 → Fin 2 → ℝ := ![![3 / 2, 1 / 2], ![3 / 2, 1 / 2]]
    let p₂c : Fin 2 → Fin 2 → ℝ := ![![3 / 4, 1 / 4], ![1 / 4, 3 / 4]]
    let a_iq : Fin 2 → Fin 2 → ℝ := fun j c ↦ if j = 0 then p₁c j c / 2 else p₁c j c
    let b_iq : Fin 2 → Fin 2 → ℝ := fun j c ↦ if j = 0 then p₁c j c / 2 else 0
    let μQX₂ : Fin 2 → Fin 2 → Measure (ℝ × ℝ) := fun j c ↦
      gaussianSuperpositionQX₂ (p₂c j c * ‖(s j).1.2‖ ^ 2)
    let κ₁ : Fin 2 → Fin 2 → Kernel (ℝ × ℝ) ℝ := fun j c ↦
      gaussianSuperpositionKernel (a_iq j c * ‖(s j).1.1‖ ^ 2) (b_iq j c * ‖(s j).1.1‖ ^ 2)
    IsProbabilityMeasure (finiteFadingMeasure w s) ∧
      p₁c 0 0 ≠ p₁c 0 1 ∧ p₂c 0 0 ≠ p₂c 0 1 ∧
      0 < (∑ j : Fin 2, w j * ∑ c : Fin 2,
          fadingCoordWeightedMI 2 2 2 (s j) (μQX₂ j c) (κ₁ j c)) ∧
      ∃ q ∈ fadingPowerSet (finiteFadingMeasure w s) 2 2 2 1,
        (∑ j : Fin 2, w j * ∑ c : Fin 2,
            fadingCoordWeightedMI 2 2 2 (s j) (μQX₂ j c) (κ₁ j c)) ≤
          ((∫ x, fadingInstCommonRate 2 2 x (q x).1 (q x).2.1 (q x).2.2
              ∂(finiteFadingMeasure w s)) +
            2 * (∫ x, fadingInstSecrecyRate 2 2 x (q x).2.1
              ∂(finiteFadingMeasure w s))) * Real.log 2 := by
  intro w s p₁c p₂c a_iq b_iq μQX₂ κ₁
  have hw : ∀ j : Fin 2, 0 ≤ w j := fun j ↦ by fin_cases j <;> norm_num [w]
  have hsum_w : ∑ j : Fin 2, w j = 1 := by simp [Fin.sum_univ_two, w]; norm_num
  have hprob : IsProbabilityMeasure (finiteFadingMeasure w s) :=
    isProbabilityMeasure_finiteFadingMeasure hw hsum_w s
  have hs01 : s 0 ≠ s 1 := fun h ↦ by
    have h1 : (2 : ℂ) = 1 := congrArg (fun x : FadingState ↦ x.1.1) h
    norm_num at h1
  have hs_inj : Function.Injective s := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (hs01 hij)
    · exact False.elim (hs01 hij.symm)
    · rfl
  have hp₁_nn : ∀ j c, 0 ≤ p₁c j c := fun j c ↦ by
    fin_cases j <;> fin_cases c <;> norm_num [p₁c]
  have hp₂_nn : ∀ j c, 0 ≤ p₂c j c := fun j c ↦ by
    fin_cases j <;> fin_cases c <;> norm_num [p₂c]
  have ha_nn : ∀ j c, 0 ≤ a_iq j c := fun j c ↦ by
    fin_cases j <;> fin_cases c <;> norm_num [a_iq, p₁c]
  have hb_nn : ∀ j c, 0 ≤ b_iq j c := fun j c ↦ by
    fin_cases j <;> fin_cases c <;> norm_num [b_iq, p₁c]
  have havg₁ : ∑ j : Fin 2, w j * (p₁c j 0 + p₁c j 1) ≤ 2 := by
    rw [Fin.sum_univ_two]; norm_num [w, p₁c]
  have havg₂ : ∑ j : Fin 2, w j * (p₂c j 0 + p₂c j 1) ≤ 1 := by
    rw [Fin.sum_univ_two]; norm_num [w, p₂c]
  have hs0_fav : s 0 ∈ fadingFavSet 2 2 := by
    rw [mem_fadingFavSet_iff]; dsimp only [s]; norm_num
  have hs1_unfav : s 1 ∉ fadingFavSet 2 2 := by
    rw [mem_fadingFavSet_iff]; dsimp only [s]; norm_num
  have hmi_pos : 0 < ∑ j : Fin 2, w j * ∑ c : Fin 2,
      fadingCoordWeightedMI 2 2 2 (s j) (μQX₂ j c) (κ₁ j c) := by
    have hge_nn : ∀ j c, 0 ≤ fadingCoordWeightedMI 2 2 2 (s j) (μQX₂ j c) (κ₁ j c) := by
      intro j c
      fin_cases j
      · have hg₁0 : ‖(s 0).2.1‖ ≠ 0 := by dsimp [s]; norm_num
        have heff_ν : fadingEffDestNoise 2 = 1 := by rw [fadingEffDestNoise_def]; norm_num
        have heff_μ : fadingEffEavesNoise 2 (s 0) = 4 := by
          rw [fadingEffEavesNoise_def]; dsimp [s]; norm_num
        change 0 ≤ fadingCoordWeightedMI 2 2 2 (s 0) (μQX₂ 0 c) (κ₁ 0 c)
        rw [fadingCoordWeightedMI_of_mem_ne_zero 2 2 2 hs0_fav hg₁0, heff_ν, heff_μ]
        have ha : 0 ≤ a_iq 0 c * ‖(s 0).1.1‖ ^ 2 := mul_nonneg (ha_nn 0 c) (sq_nonneg _)
        have hb : 0 ≤ b_iq 0 c * ‖(s 0).1.1‖ ^ 2 := mul_nonneg (hb_nn 0 c) (sq_nonneg _)
        have hp : 0 ≤ p₂c 0 c * ‖(s 0).1.2‖ ^ 2 := mul_nonneg (hp₂_nn 0 c) (sq_nonneg _)
        rw [sumLaw_gaussianSuperposition ha hb hp, gaussianReal_conv_gaussianReal, add_zero,
          ← Real.toNNReal_add (by positivity) (by norm_num : (0 : ℝ) ≤ 1),
          diffEntropy_gaussianReal _ (Real.toNNReal_pos.mpr (by positivity)).ne',
          EReal.toReal_coe, Real.coe_toNNReal _ (by positivity),
          condDiffEntropy_gaussianSuperposition _ hb (by norm_num : (0 : ℝ) < 1),
          condDiffEntropy_gaussianSuperposition _ hb (by norm_num : (0 : ℝ) < 4)]
        have h1 : 0 ≤ Real.log (2 * Real.pi * Real.exp 1 *
            (a_iq 0 c * ‖(s 0).1.1‖ ^ 2 + p₂c 0 c * ‖(s 0).1.2‖ ^ 2 +
              2 * √(a_iq 0 c * ‖(s 0).1.1‖ ^ 2 * (p₂c 0 c * ‖(s 0).1.2‖ ^ 2)) +
              b_iq 0 c * ‖(s 0).1.1‖ ^ 2 + 1)) -
            Real.log (2 * Real.pi * Real.exp 1 * (b_iq 0 c * ‖(s 0).1.1‖ ^ 2 + 1)) := by
          refine sub_nonneg.mpr (Real.log_le_log (by positivity) ?_)
          gcongr; linarith [show 0 ≤ a_iq 0 c * ‖(s 0).1.1‖ ^ 2 + p₂c 0 c * ‖(s 0).1.2‖ ^ 2 +
            2 * √(a_iq 0 c * ‖(s 0).1.1‖ ^ 2 * (p₂c 0 c * ‖(s 0).1.2‖ ^ 2)) by positivity]
        have h2 : 0 ≤ Real.log (4 / 1) +
            Real.log (2 * Real.pi * Real.exp 1 * (b_iq 0 c * ‖(s 0).1.1‖ ^ 2 + 1)) -
            Real.log (2 * Real.pi * Real.exp 1 * (b_iq 0 c * ‖(s 0).1.1‖ ^ 2 + 4)) := by
          have h2pe : 0 < 2 * Real.pi * Real.exp 1 := by positivity
          rw [← Real.log_mul (by norm_num : (4 / 1 : ℝ) ≠ 0) (by positivity),
            sub_nonneg]
          refine Real.log_le_log (by positivity) ?_
          nlinarith
        linarith
      · change 0 ≤ fadingCoordWeightedMI 2 2 2 (s 1) (μQX₂ 1 c) (κ₁ 1 c)
        rw [fadingCoordWeightedMI_of_not_mem 2 2 2 hs1_unfav]
        have heff_ν : fadingEffDestNoise 2 = 1 := by rw [fadingEffDestNoise_def]; norm_num
        have ha : 0 ≤ a_iq 1 c * ‖(s 1).1.1‖ ^ 2 := mul_nonneg (ha_nn 1 c) (sq_nonneg _)
        have hb : 0 ≤ b_iq 1 c * ‖(s 1).1.1‖ ^ 2 := mul_nonneg (hb_nn 1 c) (sq_nonneg _)
        have hp : 0 ≤ p₂c 1 c * ‖(s 1).1.2‖ ^ 2 := mul_nonneg (hp₂_nn 1 c) (sq_nonneg _)
        have hne_v : (a_iq 1 c * ‖(s 1).1.1‖ ^ 2 + p₂c 1 c * ‖(s 1).1.2‖ ^ 2 +
            2 * √(a_iq 1 c * ‖(s 1).1.1‖ ^ 2 * (p₂c 1 c * ‖(s 1).1.2‖ ^ 2)) +
            b_iq 1 c * ‖(s 1).1.1‖ ^ 2).toNNReal + 1 ≠ 0 := by positivity
        rw [heff_ν, sumLaw_gaussianSuperposition ha hb hp, gaussianReal_conv_gaussianReal,
          add_zero, Real.toNNReal_one,
          diffEntropy_gaussianReal _ hne_v, diffEntropy_gaussianReal _ one_ne_zero,
          EReal.toReal_coe, EReal.toReal_coe, NNReal.coe_add,
          Real.coe_toNNReal _ (by positivity), NNReal.coe_one, mul_one, ← mul_sub]
        refine mul_nonneg (by positivity) (sub_nonneg.mpr (Real.log_le_log
          (by positivity : 0 < 2 * Real.pi * Real.exp 1) ?_))
        have hnonneg : 0 ≤ a_iq 1 c * ‖(s 1).1.1‖ ^ 2 + p₂c 1 c * ‖(s 1).1.2‖ ^ 2 +
            2 * √(a_iq 1 c * ‖(s 1).1.1‖ ^ 2 * (p₂c 1 c * ‖(s 1).1.2‖ ^ 2)) +
            b_iq 1 c * ‖(s 1).1.1‖ ^ 2 := by positivity
        nlinarith [show 0 < 2 * Real.pi * Real.exp 1 by positivity]
    have h00_pos : 0 < fadingCoordWeightedMI 2 2 2 (s 0) (μQX₂ 0 0) (κ₁ 0 0) := by
      have hg₁0 : ‖(s 0).2.1‖ ≠ 0 := by dsimp [s]; norm_num
      have heff_ν : fadingEffDestNoise 2 = 1 := by rw [fadingEffDestNoise_def]; norm_num
      have heff_μ : fadingEffEavesNoise 2 (s 0) = 4 := by
        rw [fadingEffEavesNoise_def]; dsimp [s]; norm_num
      rw [fadingCoordWeightedMI_of_mem_ne_zero 2 2 2 hs0_fav hg₁0, heff_ν, heff_μ]
      have ha : a_iq 0 0 * ‖(s 0).1.1‖ ^ 2 = 3 := by dsimp [a_iq, p₁c, s]; norm_num
      have hb : b_iq 0 0 * ‖(s 0).1.1‖ ^ 2 = 3 := by dsimp [b_iq, p₁c, s]; norm_num
      have hp : p₂c 0 0 * ‖(s 0).1.2‖ ^ 2 = 3 / 4 := by dsimp [p₂c, s]; norm_num
      dsimp only [μQX₂, κ₁]
      rw [ha, hb, hp, sumLaw_gaussianSuperposition (by norm_num) (by norm_num) (by norm_num),
        gaussianReal_conv_gaussianReal, add_zero,
        ← Real.toNNReal_add (by positivity) (by norm_num : (0 : ℝ) ≤ 1),
        diffEntropy_gaussianReal _ (Real.toNNReal_pos.mpr (by positivity)).ne',
        EReal.toReal_coe, Real.coe_toNNReal _ (by positivity),
        condDiffEntropy_gaussianSuperposition _ (by norm_num : (0 : ℝ) ≤ 3)
          (by norm_num : (0 : ℝ) < 1),
        condDiffEntropy_gaussianSuperposition _ (by norm_num : (0 : ℝ) ≤ 3)
          (by norm_num : (0 : ℝ) < 4)]
      have h1 : 0 < Real.log (2 * Real.pi * Real.exp 1 *
          (3 + 3 / 4 + 2 * √(3 * (3 / 4)) + 3 + 1)) -
          Real.log (2 * Real.pi * Real.exp 1 * (3 + 1)) := by
        refine sub_pos.mpr (Real.log_lt_log (by positivity) ?_)
        have hsqrt : 0 ≤ √(3 * (3 / 4) : ℝ) := Real.sqrt_nonneg _
        have h2pe : 0 < 2 * Real.pi * Real.exp 1 := by positivity
        nlinarith
      have h2 : 0 ≤ Real.log (4 / 1) +
          Real.log (2 * Real.pi * Real.exp 1 * (3 + 1)) -
          Real.log (2 * Real.pi * Real.exp 1 * (3 + 4)) := by
        have h2pe : 0 < 2 * Real.pi * Real.exp 1 := by positivity
        rw [← Real.log_mul (by norm_num : (4 / 1 : ℝ) ≠ 0) (by positivity), sub_nonneg]
        refine Real.log_le_log (by positivity) ?_
        nlinarith
      linarith
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have hw0 : (0 : ℝ) < w 0 := by norm_num [w]
    have hw1 : (0 : ℝ) ≤ w 1 := hw 1
    have hsum0 : 0 < fadingCoordWeightedMI 2 2 2 (s 0) (μQX₂ 0 0) (κ₁ 0 0) +
        fadingCoordWeightedMI 2 2 2 (s 0) (μQX₂ 0 1) (κ₁ 0 1) := by linarith [hge_nn 0 1]
    have hsum1 : 0 ≤ fadingCoordWeightedMI 2 2 2 (s 1) (μQX₂ 1 0) (κ₁ 1 0) +
        fadingCoordWeightedMI 2 2 2 (s 1) (μQX₂ 1 1) (κ₁ 1 1) :=
      add_nonneg (hge_nn 1 0) (hge_nn 1 1)
    exact add_pos_of_pos_of_nonneg (mul_pos hw0 hsum0) (mul_nonneg hw1 hsum1)
  have hconv := @corollary1_finite_state_fading_converse 2 (fun _ _ ↦ ℝ)
    (fun _ _ ↦ inferInstance) w p₁c p₂c s 2 2 2 1 2
    μQX₂ (fun _ _ ↦ isProbabilityMeasure_gaussianSuperpositionQX₂ _)
    κ₁ (fun _ _ ↦ isMarkovKernel_gaussianSuperpositionKernel _ _) hw hs_inj
    (by norm_num) (by norm_num) (by norm_num) hp₁_nn hp₂_nn
    (fun j c ↦ memLp_snd_jointLaw_gaussianSuperposition
      (mul_nonneg (ha_nn j c) (sq_nonneg _)) (mul_nonneg (hb_nn j c) (sq_nonneg _)) _)
    (fun j c ↦ memLp_snd_gaussianSuperpositionQX₂ _)
    (fun j c ↦ by
      rw [gaussianSuperpositionKernel_second_moment
        (mul_nonneg (ha_nn j c) (sq_nonneg _)) (mul_nonneg (hb_nn j c) (sq_nonneg _))]
      have hab : a_iq j c + b_iq j c = p₁c j c := by
        fin_cases j <;> simp [a_iq, b_iq]
      have hmul_eq : a_iq j c * ‖(s j).1.1‖ ^ 2 + b_iq j c * ‖(s j).1.1‖ ^ 2 =
          p₁c j c * ‖(s j).1.1‖ ^ 2 := by
        rw [← add_mul, hab]
      exact hmul_eq.le)
    (fun j c ↦ (gaussianSuperpositionQX₂_second_moment
      (mul_nonneg (hp₂_nn j c) (sq_nonneg _))).le)
    havg₁ havg₂
    (fun j c _ ↦ integrable_diffEntropy_gaussianSuperposition _
      (mul_nonneg (hb_nn j c) (sq_nonneg _)) (by rw [fadingEffDestNoise_def]; norm_num) _)
    (fun j c hj hg₁ ↦ integrable_diffEntropy_gaussianSuperposition _
      (mul_nonneg (hb_nn j c) (sq_nonneg _))
      ((by rw [fadingEffDestNoise_def]; norm_num : (0 : ℝ) < fadingEffDestNoise 2).trans
        ((mem_fadingFavSet_iff_eff_noise_lt (by norm_num) (by norm_num) hg₁).mp hj)) _)
  refine ⟨hprob, by norm_num [p₁c], by norm_num [p₂c], hmi_pos, hconv⟩

end Papers.arxiv_0910_4613
