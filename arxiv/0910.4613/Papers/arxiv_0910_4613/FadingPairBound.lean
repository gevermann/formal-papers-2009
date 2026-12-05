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

public import Papers.arxiv_0910_4613.FadingChannel
public import Papers.arxiv_0910_4613.FadingOptimization
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Paired I/Q Coordinate Combining Bound for Finite-State Fading Channels (Section IV)

Proves `fading_pair_coord_bound`, combining arbitrary asymmetric real I/Q power allocations
`(p₁₀, p₂₀, α₀)` and `(p₁₁, p₂₁, α₁)` into a single complex fading allocation
`(p₁₀ + p₁₁ - b_j, b_j, p₂₀ + p₂₁)` via KKT optimality (`fadingOptAlloc_maximizes_stateLagrangian`).
-/

public section

namespace Papers.arxiv_0910_4613

open MeasureTheory Real Set Filter
open scoped ENNReal Topology

private lemma fadingChi_two_mul (s : FadingState) {a p₂ : ℝ} (_ha : 0 ≤ a) (_hp₂ : 0 ≤ p₂) :
    fadingChi s (2 * a) (2 * p₂) = 2 * fadingChi s a p₂ := by
  rw [fadingChi_def, fadingChi_def, Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num)]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc (Real.sqrt 2 * Real.sqrt a * ‖s.1.1‖ + Real.sqrt 2 * Real.sqrt p₂ * ‖s.1.2‖) ^ 2
      = Real.sqrt 2 ^ 2 * (Real.sqrt a * ‖s.1.1‖ + Real.sqrt p₂ * ‖s.1.2‖) ^ 2 := by ring
    _ = 2 * (Real.sqrt a * ‖s.1.1‖ + Real.sqrt p₂ * ‖s.1.2‖) ^ 2 := by rw [hsq]

private lemma half_fadingChi_add_le (s : FadingState) {a₀ a₁ p₂₀ p₂₁ : ℝ}
    (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (hp₂₀ : 0 ≤ p₂₀) (hp₂₁ : 0 ≤ p₂₁) :
    2⁻¹ * fadingChi s (2 * a₀) (2 * p₂₀) + 2⁻¹ * fadingChi s (2 * a₁) (2 * p₂₁) ≤
      fadingChi s (a₀ + a₁) (p₂₀ + p₂₁) := by
  rw [fadingChi_two_mul s ha₀ hp₂₀, fadingChi_two_mul s ha₁ hp₂₁]
  have hcs : Real.sqrt a₀ * Real.sqrt p₂₀ + Real.sqrt a₁ * Real.sqrt p₂₁ ≤
      Real.sqrt (a₀ + a₁) * Real.sqrt (p₂₀ + p₂₁) := by
    have hsq : (Real.sqrt a₀ * Real.sqrt p₂₀ + Real.sqrt a₁ * Real.sqrt p₂₁) ^ 2 ≤
        (a₀ + a₁) * (p₂₀ + p₂₁) := by
      have h1 : (Real.sqrt a₀ * Real.sqrt p₂₀ + Real.sqrt a₁ * Real.sqrt p₂₁) ^ 2 +
          (Real.sqrt a₀ * Real.sqrt p₂₁ - Real.sqrt a₁ * Real.sqrt p₂₀) ^ 2 =
          (Real.sqrt a₀ ^ 2 + Real.sqrt a₁ ^ 2) *
            (Real.sqrt p₂₀ ^ 2 + Real.sqrt p₂₁ ^ 2) := by ring
      rw [Real.sq_sqrt ha₀, Real.sq_sqrt ha₁, Real.sq_sqrt hp₂₀, Real.sq_sqrt hp₂₁] at h1
      nlinarith [sq_nonneg (Real.sqrt a₀ * Real.sqrt p₂₁ - Real.sqrt a₁ * Real.sqrt p₂₀)]
    rw [← Real.sqrt_mul (add_nonneg ha₀ ha₁)]
    exact Real.le_sqrt_of_sq_le hsq
  have h1 : fadingChi s a₀ p₂₀ + fadingChi s a₁ p₂₁ =
      (a₀ + a₁) * ‖s.1.1‖ ^ 2 + (p₂₀ + p₂₁) * ‖s.1.2‖ ^ 2 +
        2 * ‖s.1.1‖ * ‖s.1.2‖ * (Real.sqrt a₀ * Real.sqrt p₂₀ + Real.sqrt a₁ * Real.sqrt p₂₁) := by
    rw [fadingChi_def, fadingChi_def, add_sq, add_sq, mul_pow, mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt ha₀, Real.sq_sqrt ha₁, Real.sq_sqrt hp₂₀, Real.sq_sqrt hp₂₁]
    ring
  have h2 : fadingChi s (a₀ + a₁) (p₂₀ + p₂₁) =
      (a₀ + a₁) * ‖s.1.1‖ ^ 2 + (p₂₀ + p₂₁) * ‖s.1.2‖ ^ 2 +
        2 * ‖s.1.1‖ * ‖s.1.2‖ * (Real.sqrt (a₀ + a₁) * Real.sqrt (p₂₀ + p₂₁)) := by
    rw [fadingChi_def, add_sq, mul_pow, mul_pow, Real.sq_sqrt (add_nonneg ha₀ ha₁),
      Real.sq_sqrt (add_nonneg hp₂₀ hp₂₁)]
    ring
  have hmul : 2⁻¹ * (2 * fadingChi s a₀ p₂₀) + 2⁻¹ * (2 * fadingChi s a₁ p₂₁) =
      fadingChi s a₀ p₂₀ + fadingChi s a₁ p₂₁ := by ring
  rw [hmul, h1, h2]
  have hnorm : 0 ≤ 2 * ‖s.1.1‖ * ‖s.1.2‖ := by positivity
  linarith [mul_le_mul_of_nonneg_left hcs hnorm]

private lemma half_logb_one_add_le {x₀ x₁ : ℝ} (hx₀ : 0 ≤ x₀) (hx₁ : 0 ≤ x₁) :
    2⁻¹ * Real.logb 2 (1 + x₀) + 2⁻¹ * Real.logb 2 (1 + x₁) ≤
      Real.logb 2 (1 + (x₀ + x₁) / 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hp₀ : 0 < 1 + x₀ := by linarith
  have hp₁ : 0 < 1 + x₁ := by linarith
  have hprod : (1 + x₀) * (1 + x₁) ≤ (1 + (x₀ + x₁) / 2) ^ 2 := by
    have hdiff : (1 + (x₀ + x₁) / 2) ^ 2 - (1 + x₀) * (1 + x₁) = ((x₀ - x₁) / 2) ^ 2 := by ring
    nlinarith [sq_nonneg ((x₀ - x₁) / 2)]
  have hlog : Real.log (1 + x₀) + Real.log (1 + x₁) ≤ 2 * Real.log (1 + (x₀ + x₁) / 2) := by
    rw [← Real.log_mul hp₀.ne' hp₁.ne',
      show 2 * Real.log (1 + (x₀ + x₁) / 2) = Real.log ((1 + (x₀ + x₁) / 2) ^ 2) by
        rw [Real.log_pow]; norm_num]
    exact Real.log_le_log (mul_pos hp₀ hp₁) hprod
  simp only [Real.logb]
  have hle : (Real.log (1 + x₀) + Real.log (1 + x₁)) / Real.log 2 ≤
      2 * Real.log (1 + (x₀ + x₁) / 2) / Real.log 2 :=
    div_le_div_of_nonneg_right hlog hlog2.le
  rw [add_div, mul_div_assoc] at hle
  linarith

/-- **Paired I/Q Coordinate Combining Bound**: given two real I/Q coordinate allocations
`(p₁₀, p₂₀, α₀)` and `(p₁₁, p₂₁, α₁)` at a complex fading state `s`, there exists a single
complex confidential power `b_j ∈ [0, p₁₀ + p₁₁]` (with `b_j = 0` off `fadingFavSet ν μ`)
whose instantaneous complex fading weighted rate upper-bounds the average of the two real I/Q
coordinate bounds. -/
theorem fading_pair_coord_bound_zero_b {s : FadingState} {ν μ γ₁ a₀ a₁ p₂₀ p₂₁ : ℝ}
    (hν : 0 < ν) (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (hp₂₀ : 0 ≤ p₂₀) (hp₂₁ : 0 ≤ p₂₁) :
    2⁻¹ * (fadingInstCommonRate ν μ s (2 * a₀) 0 (2 * p₂₀) +
        γ₁ * fadingInstSecrecyRate ν μ s 0) +
      2⁻¹ * (fadingInstCommonRate ν μ s (2 * a₁) 0 (2 * p₂₁) +
        γ₁ * fadingInstSecrecyRate ν μ s 0) ≤
      fadingInstCommonRate ν μ s (a₀ + a₁) 0 (p₂₀ + p₂₁) +
        γ₁ * fadingInstSecrecyRate ν μ s 0 := by
  simp only [fadingInstSecrecyRate_zero, mul_zero, add_zero]
  have hchi_le := half_fadingChi_add_le s ha₀ ha₁ hp₂₀ hp₂₁
  have hchi0 := fadingChi_nonneg s (2 * a₀) (2 * p₂₀)
  have hchi1 := fadingChi_nonneg s (2 * a₁) (2 * p₂₁)
  have hlog := half_logb_one_add_le (div_nonneg hchi0 hν.le) (div_nonneg hchi1 hν.le)
  have hmono : Real.logb 2 (1 + (fadingChi s (2 * a₀) (2 * p₂₀) / ν +
      fadingChi s (2 * a₁) (2 * p₂₁) / ν) / 2) ≤
      Real.logb 2 (1 + fadingChi s (a₀ + a₁) (p₂₀ + p₂₁) / ν) := by
    refine Real.logb_le_logb_of_le one_lt_two (by positivity) ?_
    have hdiv : (fadingChi s (2 * a₀) (2 * p₂₀) / ν +
        fadingChi s (2 * a₁) (2 * p₂₁) / ν) / 2 =
        (2⁻¹ * fadingChi s (2 * a₀) (2 * p₂₀) +
          2⁻¹ * fadingChi s (2 * a₁) (2 * p₂₁)) / ν := by ring
    rw [hdiv]
    gcongr
  rw [fadingInstCommonRate_eq_of_compl_zero (fun _ ↦ rfl),
    fadingInstCommonRate_eq_of_compl_zero (fun _ ↦ rfl),
    fadingInstCommonRate_eq_of_compl_zero (fun _ ↦ rfl)]
  simp only [zero_mul, zero_add]
  exact hlog.trans hmono

private lemma fadingOptAlloc_deg_p2_exists {s : FadingState} {ν μ γ₁ p₁ : ℝ}
    (hs : s ∈ fadingFavSet ν μ) (hs2 : ‖s.1.2‖ ^ 2 = 0) (hν : 0 < ν) (hμ : 0 < μ)
    (hp₁ : 0 < p₁) :
    ∃ b, 0 ≤ b ∧ b ≤ p₁ ∧ ∃ lam₁, 0 < lam₁ ∧
      fadingOptAlloc s ν μ γ₁ lam₁ 1 = (p₁ - b, b, 0) := by
  have hh₁ : 0 < ‖s.1.1‖ ^ 2 := norm_sq_h1_pos_of_mem_fadingFavSet hs hν hμ
  have hn_s1 : ‖s.1.1‖ ≠ 0 := fun h ↦ hh₁.ne' (by simp [h])
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set νh := ν / ‖s.1.1‖ ^ 2
  have hνh : 0 < νh := div_pos hν hh₁
  have hω0 : ∀ l₁ : ℝ, fadingOmega s l₁ 1 = 0 := fun l₁ ↦ by simp [fadingOmega_def, hs2]
  have hs₁_eq : ∀ l₁ : ℝ, 0 < l₁ →
      fadingS1 s ν l₁ 1 = ‖s.1.1‖ ^ 2 * (1 / (l₁ * Real.log 2) - νh) := fun l₁ hl₁ ↦ by
    rw [fadingS1_def, hs2]; dsimp only [νh]; field_simp [hl₁.ne', hlog2.ne', hh₁.ne']; ring
  by_cases hg₁ : ‖s.2.1‖ ^ 2 = 0
  · by_cases hγ : 1 < γ₁
    · set l₁ := γ₁ / ((νh + p₁) * Real.log 2)
      refine ⟨p₁, hp₁.le, le_rfl, l₁, by positivity, ?_⟩
      have hcond : fadingBranchCond s ν μ γ₁ l₁ 1 := by
        rw [fadingBranchCond_def, hω0, hg₁, mul_zero, sub_zero]
        have heq : (γ₁ * (μ * ‖s.1.1‖ ^ 2) - μ * ‖s.1.1‖ ^ 2) / (μ * ν) =
            (γ₁ - 1) * ‖s.1.1‖ ^ 2 / ν := by field_simp [hμ.ne', hν.ne']
        rw [heq]; exact div_pos (mul_pos (sub_pos.mpr hγ) hh₁) hν
      have hs₂₀ : γ₁ / (l₁ * Real.log 2) - νh = p₁ := by
        dsimp only [l₁]; field_simp [(by linarith : 0 < γ₁).ne', hlog2.ne']; ring
      rw [fadingOptAlloc_def]
      simp only [hs, hg₁, hcond, hs2, ↓reduceIte]
      rw [show γ₁ / (l₁ * Real.log 2) - ν / ‖s.1.1‖ ^ 2 = p₁ from hs₂₀,
        max_eq_right hp₁.le, sub_self]
    · push Not at hγ
      set l₁ := 1 / ((νh + p₁) * Real.log 2)
      refine ⟨0, le_rfl, hp₁.le, l₁, by positivity, ?_⟩
      have hcond : ¬ fadingBranchCond s ν μ γ₁ l₁ 1 := by
        rw [fadingBranchCond_def, hω0, hg₁, mul_zero, sub_zero, not_lt]
        have heq : (γ₁ * (μ * ‖s.1.1‖ ^ 2) - μ * ‖s.1.1‖ ^ 2) / (μ * ν) =
            (γ₁ - 1) * ‖s.1.1‖ ^ 2 / ν := by field_simp [hμ.ne', hν.ne']
        rw [heq]
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hh₁.le)
          hν.le
      have hs₁_val : fadingS1 s ν l₁ 1 = p₁ * ‖s.1.1‖ ^ 2 := by
        rw [hs₁_eq l₁ (by positivity)]; dsimp only [l₁]; field_simp [hlog2.ne']; ring
      have ha_val : 1 ^ 2 * ‖s.1.1‖ ^ 2 / (0 + 1 * ‖s.1.1‖ ^ 2) ^ 2 *
          max 0 (p₁ * ‖s.1.1‖ ^ 2) = p₁ := by
        rw [max_eq_right (mul_nonneg hp₁.le hh₁.le)]
        field_simp [hh₁.ne', hn_s1]; ring
      rw [fadingOptAlloc_def]
      simp only [hs, hg₁, hcond, hs2, hs₁_val, sub_zero, mul_zero, zero_div, ↓reduceIte]
      rw [ha_val]; simp only [zero_mul]
  · have hg₁_pos : 0 < ‖s.2.1‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hg₁)
    have hn_g₁ : ‖s.2.1‖ ≠ 0 := fun h ↦ hg₁ (by simp [h])
    set μg := μ / ‖s.2.1‖ ^ 2
    have hμg : νh < μg := by
      dsimp only [νh, μg]; rw [div_lt_div_iff₀ hh₁ hg₁_pos]
      linarith [(mem_fadingFavSet_iff_mul_lt hν hμ).mp hs]
    set φ := γ₁ * (μg - νh) - μg
    have hφ_eq : ∀ l₁ : ℝ, fadingPhiEff s ν μ γ₁ l₁ 1 = φ := fun l₁ ↦ by
      simp [fadingPhiEff_def, hs2, φ, μg, νh]
    have hcond_iff : ∀ l₁ : ℝ, fadingBranchCond s ν μ γ₁ l₁ 1 ↔ 0 < φ := fun l₁ ↦ by
      rw [fadingBranchCond_def, hω0]
      have heq : (γ₁ * (μ * ‖s.1.1‖ ^ 2 - ν * ‖s.2.1‖ ^ 2) - μ * ‖s.1.1‖ ^ 2) / (μ * ν) =
          φ / (μg * νh) := by
        dsimp only [φ, μg, νh]
        field_simp [hμ.ne', hν.ne', hh₁.ne', hg₁_pos.ne', hn_s1, hn_g₁]
      rw [heq, div_pos_iff_of_pos_right (mul_pos (div_pos hμ hg₁_pos) hνh)]
    rcases le_or_gt φ 0 with hφ_le | hφ_pos
    · set l₁ := 1 / ((νh + p₁) * Real.log 2)
      refine ⟨0, le_rfl, hp₁.le, l₁, by positivity, ?_⟩
      have hcond : ¬ fadingBranchCond s ν μ γ₁ l₁ 1 := by rw [hcond_iff]; linarith
      have hs₁_val : fadingS1 s ν l₁ 1 = p₁ * ‖s.1.1‖ ^ 2 := by
        rw [hs₁_eq l₁ (by positivity)]; dsimp only [l₁]; field_simp [hlog2.ne']; ring
      have ha_val : 1 ^ 2 * ‖s.1.1‖ ^ 2 / (0 + 1 * ‖s.1.1‖ ^ 2) ^ 2 *
          max 0 (p₁ * ‖s.1.1‖ ^ 2) = p₁ := by
        rw [max_eq_right (mul_nonneg hp₁.le hh₁.le)]
        field_simp [hh₁.ne', hn_s1]; ring
      rw [fadingOptAlloc_def]
      simp only [hs, hg₁, hcond, hs2, hs₁_val, sub_zero, mul_zero, zero_div, ↓reduceIte]
      rw [ha_val]; simp only [zero_mul]
    · have hγ_pos : 0 < γ₁ * (μg - νh) := by linarith [div_pos hμ hg₁_pos]
      rcases lt_or_ge φ p₁ with hφ_lt | hp₁_le
      · set l₁ := 1 / ((νh + p₁) * Real.log 2)
        have hl₁ : 0 < l₁ := by positivity
        refine ⟨φ, hφ_pos.le, hφ_lt.le, l₁, hl₁, ?_⟩
        have hcond : fadingBranchCond s ν μ γ₁ l₁ 1 := (hcond_iff l₁).mpr hφ_pos
        have hs₁_val : fadingS1 s ν l₁ 1 = p₁ * ‖s.1.1‖ ^ 2 := by
          rw [hs₁_eq l₁ hl₁]; dsimp only [l₁]; field_simp [hlog2.ne']; ring
        have ha_val : 1 ^ 2 * ‖s.1.1‖ ^ 2 / (0 + 1 * ‖s.1.1‖ ^ 2) ^ 2 *
            max 0 (p₁ * ‖s.1.1‖ ^ 2 - ‖s.1.1‖ ^ 2 * φ) = p₁ - φ := by
          have hnn : 0 ≤ p₁ * ‖s.1.1‖ ^ 2 - ‖s.1.1‖ ^ 2 * φ := by nlinarith
          rw [max_eq_right hnn]; field_simp [hh₁.ne', hn_s1]; ring
        have hφ_le_s₂ : φ ≤ fadingS2 s ν μ γ₁ l₁ := by
          rw [fadingS2_def]
          have hl₁_inv : 4 * γ₁ / (l₁ * Real.log 2) = 4 * γ₁ * (νh + p₁) := by
            dsimp only [l₁]; field_simp [hlog2.ne']
          change φ ≤ 1 / 2 *
            (√((μg - νh) * (μg - νh + 4 * γ₁ / (l₁ * Real.log 2))) - (μg + νh))
          rw [hl₁_inv]
          have hsq : (2 * φ + (μg + νh)) ^ 2 ≤
              (μg - νh) * (μg - νh + 4 * γ₁ * (νh + p₁)) := by
            have hid : (2 * φ + (μg + νh)) ^ 2 = (μg - νh) ^ 2 + 4 * (νh + φ) * (μg + φ) := by
              ring
            have hμg_φ : μg + φ = γ₁ * (μg - νh) := by dsimp only [φ]; ring
            rw [hid, hμg_φ]; nlinarith
          have hsqrt := Real.le_sqrt_of_sq_le hsq
          linarith
        have hb_val : max 0 (min (fadingS2 s ν μ γ₁ l₁) φ) = φ := by
          rw [min_eq_right hφ_le_s₂, max_eq_right hφ_pos.le]
        rw [fadingOptAlloc_def]
        simp only [hs, hg₁, hcond, hs2, hφ_eq l₁, hs₁_val, mul_zero, zero_div, ↓reduceIte]
        rw [ha_val, hb_val]; simp only [zero_mul]
      · set l₁ := γ₁ * (μg - νh) / ((νh + p₁) * (μg + p₁) * Real.log 2)
        have hl₁ : 0 < l₁ := by positivity
        refine ⟨p₁, hp₁.le, le_rfl, l₁, hl₁, ?_⟩
        have hcond : fadingBranchCond s ν μ γ₁ l₁ 1 := (hcond_iff l₁).mpr hφ_pos
        have hs₂_eq : fadingS2 s ν μ γ₁ l₁ = p₁ := by
          rw [fadingS2_def]
          change 1 / 2 *
            (√((μg - νh) * (μg - νh + 4 * γ₁ / (l₁ * Real.log 2))) - (μg + νh)) = p₁
          have hl₁_inv : 4 * γ₁ / (l₁ * Real.log 2) =
              4 * (νh + p₁) * (μg + p₁) / (μg - νh) := by
            have hγ_ne : γ₁ ≠ 0 := left_ne_zero_of_mul hγ_pos.ne'
            dsimp only [l₁]
            field_simp [hlog2.ne', hγ_pos.ne', (sub_pos.mpr hμg).ne', hγ_ne]
          rw [hl₁_inv, show (μg - νh) * (μg - νh + 4 * (νh + p₁) * (μg + p₁) / (μg - νh)) =
              (2 * p₁ + (μg + νh)) ^ 2 by field_simp [(sub_pos.mpr hμg).ne']; ring,
            Real.sqrt_sq (by positivity)]
          ring
        have hb_val : max 0 (min (fadingS2 s ν μ γ₁ l₁) φ) = p₁ := by
          rw [hs₂_eq, min_eq_left hp₁_le, max_eq_right hp₁.le]
        have hs₁_le : fadingS1 s ν l₁ 1 - ‖s.1.1‖ ^ 2 * φ ≤ 0 := by
          rw [hs₁_eq l₁ hl₁]
          have h1 : 1 / (l₁ * Real.log 2) - νh ≤ p₁ := by
            have heq : 1 / (l₁ * Real.log 2) =
                (νh + p₁) * ((μg + p₁) / (γ₁ * (μg - νh))) := by
              dsimp only [l₁]; field_simp [hlog2.ne', hγ_pos.ne']
            have hle1 : (μg + p₁) / (γ₁ * (μg - νh)) ≤ 1 := by
              rw [div_le_one hγ_pos]; dsimp only [φ] at hp₁_le; linarith
            rw [heq]; nlinarith
          nlinarith
        have ha_val : 1 ^ 2 * ‖s.1.1‖ ^ 2 / (0 + 1 * ‖s.1.1‖ ^ 2) ^ 2 *
            max 0 (fadingS1 s ν l₁ 1 - ‖s.1.1‖ ^ 2 * φ) = 0 := by
          rw [max_eq_left hs₁_le, mul_zero]
        rw [fadingOptAlloc_def]
        simp only [hs, hg₁, hcond, hs2, hφ_eq l₁, mul_zero, zero_div, ↓reduceIte]
        rw [ha_val, hb_val, sub_self]; simp only [zero_mul]

/-- **Paired I/Q Coordinate Combining Bound**: given two real I/Q coordinate allocations
`(p₁₀, p₂₀, α₀)` and `(p₁₁, p₂₁, α₁)` at a complex fading state `s`, there exists a single
complex confidential power `b_j ∈ [0, p₁₀ + p₁₁]` (with `b_j = 0` off `fadingFavSet ν μ`)
whose instantaneous complex fading weighted rate upper-bounds the average of the two real I/Q
coordinate bounds. -/
theorem fading_pair_coord_bound_deg_p2 {s : FadingState} {ν μ γ₁ p₁₀ p₁₁ p₂₀ p₂₁ : ℝ}
    {a₀ b₀ a₁ b₁ : ℝ} (hs : s ∈ fadingFavSet ν μ) (hν : 0 < ν) (hμ : 0 < μ) (hγ₁ : 0 ≤ γ₁)
    (hp₁ : 0 < p₁₀ + p₁₁) (ha₀ : 0 ≤ a₀) (hb₀ : 0 ≤ b₀) (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁)
    (hp₂₀ : 0 ≤ p₂₀) (hp₂₁ : 0 ≤ p₂₁) (hsum₀ : a₀ + b₀ = p₁₀) (hsum₁ : a₁ + b₁ = p₁₁)
    (hdeg : p₂₀ + p₂₁ = 0 ∨ ‖s.1.2‖ ^ 2 = 0) :
    ∃ b, 0 ≤ b ∧ b ≤ p₁₀ + p₁₁ ∧
      2⁻¹ * (fadingInstCommonRate ν μ s (2 * a₀) (2 * b₀) (2 * p₂₀) +
          γ₁ * fadingInstSecrecyRate ν μ s (2 * b₀)) +
        2⁻¹ * (fadingInstCommonRate ν μ s (2 * a₁) (2 * b₁) (2 * p₂₁) +
          γ₁ * fadingInstSecrecyRate ν μ s (2 * b₁)) ≤
        fadingInstCommonRate ν μ s (p₁₀ + p₁₁ - b) b (p₂₀ + p₂₁) +
          γ₁ * fadingInstSecrecyRate ν μ s b := by
  let s' : FadingState := ((s.1.1, 0), s.2)
  have hs' : s' ∈ fadingFavSet ν μ := by simpa [s', mem_fadingFavSet_iff] using hs
  have hs'2 : ‖s'.1.2‖ ^ 2 = 0 := by simp [s']
  obtain ⟨b, hb0, hbp₁, lam₁, hlam₁, halloc⟩ :=
    fadingOptAlloc_deg_p2_exists (γ₁ := γ₁) hs' hs'2 hν hμ hp₁
  have hchi_eq : ∀ a q : ℝ, 0 ≤ a → (q = 0 ∨ ‖s.1.2‖ ^ 2 = 0) →
      fadingChi s a q = fadingChi s' a 0 := fun a q _ hq ↦ by
    rcases hq with rfl | h2
    · simp [s', fadingChi_def]
    · have hn2 : ‖s.1.2‖ = 0 := sq_eq_zero_iff.mp h2
      simp [s', fadingChi_def, hn2]
  have hcomm_eq : ∀ a b q : ℝ, 0 ≤ a → (q = 0 ∨ ‖s.1.2‖ ^ 2 = 0) →
      fadingInstCommonRate ν μ s a b q = fadingInstCommonRate ν μ s' a b 0 := fun a b q ha hq ↦ by
    rw [fadingInstCommonRate_of_mem hs, fadingInstCommonRate_of_mem hs', hchi_eq a q ha hq]
  have hsec_eq : ∀ b : ℝ, fadingInstSecrecyRate ν μ s b = fadingInstSecrecyRate ν μ s' b :=
    fun b ↦ by rw [fadingInstSecrecyRate_of_mem hs, fadingInstSecrecyRate_of_mem hs']
  have hq0 : 2 * p₂₀ = 0 ∨ ‖s.1.2‖ ^ 2 = 0 :=
    hdeg.imp (fun h ↦ by linarith) id
  have hq1 : 2 * p₂₁ = 0 ∨ ‖s.1.2‖ ^ 2 = 0 :=
    hdeg.imp (fun h ↦ by linarith) id
  have h0 := fadingOptAlloc_maximizes_stateLagrangian s' hν hμ hγ₁ hlam₁ one_pos
    (by linarith : 0 ≤ 2 * a₀) (by linarith : 0 ≤ 2 * b₀) le_rfl
    (fun hns ↦ False.elim (hns hs'))
  have h1 := fadingOptAlloc_maximizes_stateLagrangian s' hν hμ hγ₁ hlam₁ one_pos
    (by linarith : 0 ≤ 2 * a₁) (by linarith : 0 ≤ 2 * b₁) le_rfl
    (fun hns ↦ False.elim (hns hs'))
  rw [halloc] at h0 h1
  simp only [fadingStateLagrangian_def, one_mul, sub_zero] at h0 h1
  refine ⟨b, hb0, hbp₁, ?_⟩
  rw [hcomm_eq (2 * a₀) (2 * b₀) (2 * p₂₀) (by linarith) hq0,
    hcomm_eq (2 * a₁) (2 * b₁) (2 * p₂₁) (by linarith) hq1,
    hcomm_eq (p₁₀ + p₁₁ - b) b (p₂₀ + p₂₁) (by linarith) hdeg,
    hsec_eq (2 * b₀), hsec_eq (2 * b₁), hsec_eq b]
  have hsum_all : lam₁ * (2 * a₀ + 2 * b₀) + lam₁ * (2 * a₁ + 2 * b₁) =
      2 * (lam₁ * (p₁₀ + p₁₁ - b + b)) := by
    rw [show 2 * a₀ + 2 * b₀ = 2 * (a₀ + b₀) by ring,
      show 2 * a₁ + 2 * b₁ = 2 * (a₁ + b₁) by ring, hsum₀, hsum₁]; ring
  linarith

private lemma exists_max_fadingRateSum {s : FadingState} {ν μ γ₁ p₁ p₂ : ℝ}
    (hs : s ∈ fadingFavSet ν μ) (hν : 0 < ν) (hμ : 0 < μ) (hγ₁ : 0 ≤ γ₁)
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hs2 : 0 < ‖s.1.2‖ ^ 2) :
    let h : ℝ → ℝ := fun b ↦
      fadingInstCommonRate ν μ s (p₁ - b) b p₂ + γ₁ * fadingInstSecrecyRate ν μ s b
    ∃ b_bar ∈ Icc 0 p₁, IsMaxOn h (Icc 0 p₁) b_bar ∧ b_bar < p₁ := by
  intro h
  have hh₁ : 0 < ‖s.1.1‖ ^ 2 := norm_sq_h1_pos_of_mem_fadingFavSet hs hν hμ
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcont : ContinuousOn h (Icc 0 p₁) := by
    have heq_fn : h = fun b ↦
        Real.log (1 + fadingChi s (p₁ - b) p₂ / (b * ‖s.1.1‖ ^ 2 + ν)) / Real.log 2 +
          γ₁ * (Real.log (1 + b * ‖s.1.1‖ ^ 2 / ν) / Real.log 2 -
            Real.log (1 + b * ‖s.2.1‖ ^ 2 / μ) / Real.log 2) := funext fun b ↦ by
      dsimp only [h]
      rw [fadingInstCommonRate_of_mem hs, fadingInstSecrecyRate_of_mem hs]
      simp only [Real.logb]
    rw [heq_fn]
    have hchi_cont : Continuous (fun b : ℝ ↦ fadingChi s (p₁ - b) p₂) := by
      simp only [fadingChi_def]
      exact (((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).mul
        continuous_const).add continuous_const).pow 2
    have hc1 : ContinuousOn
        (fun b : ℝ ↦ 1 + fadingChi s (p₁ - b) p₂ / (b * ‖s.1.1‖ ^ 2 + ν)) (Icc 0 p₁) :=
      continuousOn_const.add (hchi_cont.continuousOn.div
        ((continuous_id.mul continuous_const).add continuous_const).continuousOn
        fun b hb ↦ by have := hb.1; positivity)
    have hl1 : ContinuousOn
        (fun b : ℝ ↦ Real.log (1 + fadingChi s (p₁ - b) p₂ / (b * ‖s.1.1‖ ^ 2 + ν)) /
          Real.log 2) (Icc 0 p₁) :=
      (hc1.log fun b hb ↦ by
        have := hb.1; have := fadingChi_nonneg s (p₁ - b) p₂; positivity).div_const _
    have hc2 : ContinuousOn (fun b : ℝ ↦ 1 + b * ‖s.1.1‖ ^ 2 / ν) (Icc 0 p₁) :=
      continuousOn_const.add (((continuous_id.mul continuous_const).div_const _).continuousOn)
    have hl2 : ContinuousOn
        (fun b : ℝ ↦ Real.log (1 + b * ‖s.1.1‖ ^ 2 / ν) / Real.log 2) (Icc 0 p₁) :=
      (hc2.log fun b hb ↦ by have := hb.1; positivity).div_const _
    have hc3 : ContinuousOn (fun b : ℝ ↦ 1 + b * ‖s.2.1‖ ^ 2 / μ) (Icc 0 p₁) :=
      continuousOn_const.add (((continuous_id.mul continuous_const).div_const _).continuousOn)
    have hl3 : ContinuousOn
        (fun b : ℝ ↦ Real.log (1 + b * ‖s.2.1‖ ^ 2 / μ) / Real.log 2) (Icc 0 p₁) :=
      (hc3.log fun b hb ↦ by have := hb.1; positivity).div_const _
    exact hl1.add (continuousOn_const.mul (hl2.sub hl3))
  obtain ⟨b_bar, hb_mem, hb_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hp₁.le) hcont
  refine ⟨b_bar, hb_mem, hb_max, ?_⟩
  by_contra hnot
  have hbp₁ : b_bar = p₁ := le_antisymm hb_mem.2 (not_lt.mp hnot)
  set H₁ := ‖s.1.1‖ ^ 2
  set H₂ := ‖s.1.2‖ ^ 2
  set G₁ := ‖s.2.1‖ ^ 2
  have hn₁ : 0 < ‖s.1.1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm (sq_pos_iff.mp hh₁))
  have hn₂ : 0 < ‖s.1.2‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm (sq_pos_iff.mp hs2))
  set C := 2 * √p₂ * ‖s.1.1‖ * ‖s.1.2‖
  have hC : 0 < C := by positivity
  set D₀ := p₁ * H₁ + ν
  have hD₀ : 0 < D₀ := by positivity
  set N₀ := p₂ * H₂
  have hN₀ : 0 < N₀ := mul_pos hp₂ hs2
  set M := 1 + (N₀ + p₁ * H₁ + C * √p₁) / ν
  have hM : 0 < M := by positivity
  set K₁ := C / (D₀ * M * Real.log 2)
  have hK₁ : 0 < K₁ := by positivity
  set K₂ := γ₁ * H₁ / (ν * Real.log 2)
  have hK₂ : 0 ≤ K₂ := by positivity
  set δ := min (p₁ / 2) ((K₁ / (2 * (K₂ + 1))) ^ 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_lt : δ < p₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hmemδ : p₁ - δ ∈ Icc 0 p₁ := ⟨by linarith, by linarith⟩
  set D₁ := (p₁ - δ) * H₁ + ν
  have hD₁ : ν ≤ D₁ := by dsimp only [D₁]; nlinarith
  have hD₁_pos : 0 < D₁ := hν.trans_le hD₁
  have hD₁_le : D₁ ≤ D₀ := by dsimp only [D₁, D₀]; nlinarith
  have hchi0 : fadingChi s 0 p₂ = N₀ := by
    rw [fadingChi_def]; simp only [Real.sqrt_zero, zero_mul, zero_add, mul_pow,
      Real.sq_sqrt hp₂.le]; rfl
  have hchiδ : fadingChi s δ p₂ = δ * H₁ + C * √δ + N₀ := by
    rw [fadingChi_def, add_sq, mul_pow, mul_pow, Real.sq_sqrt hδ_pos.le, Real.sq_sqrt hp₂.le]
    dsimp only [C, H₁, H₂, N₀]; ring
  set X₀ := 1 + N₀ / D₀
  set X₁ := 1 + fadingChi s δ p₂ / D₁
  have hX₀ : 0 < X₀ := by positivity
  have hX₁ : 0 < X₁ := by
    have := fadingChi_nonneg s δ p₂; positivity
  have hX₁_le_M : X₁ ≤ M := by
    have hchi_le : fadingChi s δ p₂ ≤ N₀ + p₁ * H₁ + C * √p₁ := by
      have hsq : √δ ≤ √p₁ := Real.sqrt_le_sqrt hδ_lt.le
      rw [hchiδ]; nlinarith
    have hdiv : fadingChi s δ p₂ / D₁ ≤ (N₀ + p₁ * H₁ + C * √p₁) / ν :=
      div_le_div₀ (by positivity) hchi_le hν hD₁
    dsimp only [X₁, M]; linarith
  have hdiff_X : C * √δ / D₀ ≤ X₁ - X₀ := by
    have h1 : N₀ / D₀ ≤ N₀ / D₁ := div_le_div_of_nonneg_left hN₀.le hD₁_pos hD₁_le
    have h2 : C * √δ / D₀ ≤ C * √δ / D₁ := div_le_div_of_nonneg_left (by positivity) hD₁_pos hD₁_le
    have h3 : (N₀ + C * √δ) / D₁ ≤ fadingChi s δ p₂ / D₁ := by
      rw [hchiδ]; exact div_le_div_of_nonneg_right (by linarith [mul_nonneg hδ_pos.le hh₁.le])
        hD₁_pos.le
    dsimp only [X₀, X₁]; rw [add_div] at h3; linarith
  have hcomm_gain : K₁ * √δ ≤
      fadingInstCommonRate ν μ s δ (p₁ - δ) p₂ - fadingInstCommonRate ν μ s 0 p₁ p₂ := by
    rw [fadingInstCommonRate_of_mem hs, fadingInstCommonRate_of_mem hs, hchi0]
    have hlog_inv := Real.one_sub_inv_le_log_of_pos (div_pos hX₁ hX₀)
    rw [Real.log_div hX₁.ne' hX₀.ne', inv_div] at hlog_inv
    have hfrac : C * √δ / (D₀ * M) ≤ 1 - X₀ / X₁ := by
      rw [show 1 - X₀ / X₁ = (X₁ - X₀) / X₁ by field_simp [hX₁.ne']]
      have hdiv1 : C * √δ / D₀ / X₁ ≤ (X₁ - X₀) / X₁ := div_le_div_of_nonneg_right hdiff_X hX₁.le
      have hdiv2 : C * √δ / D₀ / M ≤ C * √δ / D₀ / X₁ :=
        div_le_div_of_nonneg_left (by positivity) hX₁ hX₁_le_M
      rw [div_div] at hdiv2; exact hdiv2.trans hdiv1
    have hdiv_log : K₁ * √δ ≤ (Real.log X₁ - Real.log X₀) / Real.log 2 := by
      have heq : K₁ * √δ = (C * √δ / (D₀ * M)) / Real.log 2 := by dsimp only [K₁]; ring_nf
      rw [heq]
      exact div_le_div_of_nonneg_right (hfrac.trans hlog_inv) hlog2.le
    change K₁ * √δ ≤ Real.logb 2 X₁ - Real.logb 2 X₀
    rw [Real.logb, Real.logb, ← sub_div]
    exact hdiv_log
  have hsec_loss : γ₁ * fadingInstSecrecyRate ν μ s p₁ -
      γ₁ * fadingInstSecrecyRate ν μ s (p₁ - δ) ≤ K₂ * δ := by
    rw [fadingInstSecrecyRate_of_mem hs, fadingInstSecrecyRate_of_mem hs]
    have hlogG : Real.logb 2 (1 + (p₁ - δ) * G₁ / μ) ≤ Real.logb 2 (1 + p₁ * G₁ / μ) :=
      Real.logb_le_logb_of_le one_lt_two (by positivity) (by gcongr; linarith)
    have hlogH : Real.logb 2 (1 + p₁ * H₁ / ν) - Real.logb 2 (1 + (p₁ - δ) * H₁ / ν) ≤
        δ * H₁ / (ν * Real.log 2) := by
      have hp_pos : 0 < ν + p₁ * H₁ := by positivity
      have hpd_pos : 0 < ν + (p₁ - δ) * H₁ := by positivity
      have h1 : 1 + p₁ * H₁ / ν = (ν + p₁ * H₁) / ν := by field_simp [hν.ne']
      have h2 : 1 + (p₁ - δ) * H₁ / ν = (ν + (p₁ - δ) * H₁) / ν := by field_simp [hν.ne']
      simp only [Real.logb]
      rw [← sub_div, h1, h2, ← Real.log_div (div_pos hp_pos hν).ne' (div_pos hpd_pos hν).ne',
        show ((ν + p₁ * H₁) / ν) / ((ν + (p₁ - δ) * H₁) / ν) =
          (ν + p₁ * H₁) / (ν + (p₁ - δ) * H₁) by field_simp [hν.ne', hpd_pos.ne']]
      have hub := Real.log_le_sub_one_of_pos (div_pos hp_pos hpd_pos)
      have hsub : (ν + p₁ * H₁) / (ν + (p₁ - δ) * H₁) - 1 =
          δ * H₁ / (ν + (p₁ - δ) * H₁) := by field_simp [hpd_pos.ne']; ring
      have hle_ν : δ * H₁ / (ν + (p₁ - δ) * H₁) ≤ δ * H₁ / ν :=
        div_le_div_of_nonneg_left (by positivity) hν (by nlinarith)
      rw [← div_div]
      exact div_le_div_of_nonneg_right (hub.trans (hsub ▸ hle_ν)) hlog2.le
    have hdiff_r1 : fadingInstSecrecyRate ν μ s p₁ - fadingInstSecrecyRate ν μ s (p₁ - δ) ≤
        δ * H₁ / (ν * Real.log 2) := by
      rw [fadingInstSecrecyRate_of_mem hs, fadingInstSecrecyRate_of_mem hs]; linarith
    have hmul := mul_le_mul_of_nonneg_left hdiff_r1 hγ₁
    have hrhs : γ₁ * (δ * H₁ / (ν * Real.log 2)) = K₂ * δ := by dsimp only [K₂]; ring
    rw [fadingInstSecrecyRate_of_mem hs, fadingInstSecrecyRate_of_mem hs] at hmul
    linarith
  have hsqrt_le : √δ ≤ K₁ / (2 * (K₂ + 1)) := by
    have hle : δ ≤ (K₁ / (2 * (K₂ + 1))) ^ 2 := min_le_right _ _
    exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity))
  have hlt_gain : K₂ * δ < K₁ * √δ := by
    have h1 : K₂ * √δ ≤ K₂ * (K₁ / (2 * (K₂ + 1))) := mul_le_mul_of_nonneg_left hsqrt_le hK₂
    have h2 : K₂ * (K₁ / (2 * (K₂ + 1))) < K₁ := by
      rw [show K₂ * (K₁ / (2 * (K₂ + 1))) = K₁ * (K₂ / (2 * (K₂ + 1))) by ring]
      exact mul_lt_of_lt_one_right hK₁ (by rw [div_lt_one (by linarith)]; linarith)
    have hmul1 : √δ * (K₂ * √δ) ≤ √δ * (K₂ * (K₁ / (2 * (K₂ + 1)))) :=
      mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
    have hmul := mul_lt_mul_of_pos_left h2 (Real.sqrt_pos.mpr hδ_pos)
    have hsq : √δ * (K₂ * √δ) = K₂ * δ := by
      rw [show √δ * (K₂ * √δ) = K₂ * √δ ^ 2 by ring, Real.sq_sqrt hδ_pos.le]
    linarith
  have hmax_le : h (p₁ - δ) ≤ h p₁ := by
    have hle := hb_max hmemδ
    rwa [hbp₁] at hle
  have h1 : h (p₁ - δ) =
      fadingInstCommonRate ν μ s δ (p₁ - δ) p₂ + γ₁ * fadingInstSecrecyRate ν μ s (p₁ - δ) := by
    dsimp only [h]; rw [show p₁ - (p₁ - δ) = δ by ring]
  have h2 : h p₁ = fadingInstCommonRate ν μ s 0 p₁ p₂ + γ₁ * fadingInstSecrecyRate ν μ s p₁ := by
    dsimp only [h]; rw [sub_self]
  linarith

private lemma fadingRateSum_deriv_at_max {s : FadingState} {ν μ γ₁ p₁ p₂ b_bar : ℝ}
    (hs : s ∈ fadingFavSet ν μ) (hν : 0 < ν) (hμ : 0 < μ) (hp₂ : 0 < p₂)
    (_hs2 : 0 < ‖s.1.2‖ ^ 2) (hb_mem : b_bar ∈ Icc 0 p₁) (hb_lt : b_bar < p₁)
    (hb_max : IsMaxOn (fun b ↦ fadingInstCommonRate ν μ s (p₁ - b) b p₂ +
      γ₁ * fadingInstSecrecyRate ν μ s b) (Icc 0 p₁) b_bar) :
    let a_bar := p₁ - b_bar
    let H₁ := ‖s.1.1‖ ^ 2
    let G₁ := ‖s.2.1‖ ^ 2
    let S_bar := b_bar * H₁ + ν + fadingChi s a_bar p₂
    let ω_bar := √p₂ * ‖s.1.1‖ * ‖s.1.2‖ / (√a_bar * S_bar)
    (b_bar = 0 → (γ₁ - 1) * H₁ / ν - γ₁ * G₁ / μ ≤ ω_bar) ∧
      (0 < b_bar → ω_bar = (γ₁ - 1) * H₁ / (b_bar * H₁ + ν) - γ₁ * G₁ / (b_bar * G₁ + μ)) := by
  intro a_bar H₁ G₁ S_bar ω_bar
  have hh₁ : 0 < H₁ := norm_sq_h1_pos_of_mem_fadingFavSet hs hν hμ
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hp₁_pos : 0 < p₁ := hb_mem.1.trans_lt hb_lt
  have ha_pos : 0 < a_bar := sub_pos.mpr hb_lt
  let S : ℝ → ℝ := fun b ↦
    p₁ * H₁ + ν + p₂ * ‖s.1.2‖ ^ 2 + 2 * √p₂ * ‖s.1.1‖ * ‖s.1.2‖ * √(p₁ - b)
  let hAux : ℝ → ℝ := fun b ↦
    (Real.log (S b) + (γ₁ - 1) * Real.log (b * H₁ + ν) - γ₁ * Real.log (b * G₁ + μ) +
      γ₁ * Real.log μ - γ₁ * Real.log ν) / Real.log 2
  have hS_eq : ∀ b, b ≤ p₁ → b * H₁ + ν + fadingChi s (p₁ - b) p₂ = S b := fun b hb ↦ by
    rw [fadingChi_def, add_sq, mul_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hb),
      Real.sq_sqrt hp₂.le]
    dsimp only [S, H₁]; ring
  have hS_bar : S b_bar = S_bar := (hS_eq b_bar hb_mem.2).symm
  have hS_pos : 0 < S b_bar := by
    rw [hS_bar]
    have := hb_mem.1
    have := fadingChi_nonneg s a_bar p₂
    positivity
  have heq : ∀ b ∈ Icc 0 p₁, fadingInstCommonRate ν μ s (p₁ - b) b p₂ +
      γ₁ * fadingInstSecrecyRate ν μ s b = hAux b := fun b hb ↦ by
    have hbH : 0 < b * H₁ + ν := by have := hb.1; positivity
    have hbG : 0 < b * G₁ + μ := by have := hb.1; positivity
    have hSb : 0 < S b := by rw [← hS_eq b hb.2]; have := fadingChi_nonneg s (p₁ - b) p₂; positivity
    rw [fadingInstCommonRate_of_mem hs, fadingInstSecrecyRate_of_mem hs]
    have h1 : 1 + fadingChi s (p₁ - b) p₂ / (b * H₁ + ν) = S b / (b * H₁ + ν) := by
      rw [← hS_eq b hb.2]; field_simp [hbH.ne']
    have h2 : 1 + b * H₁ / ν = (b * H₁ + ν) / ν := by field_simp [hν.ne']; ring
    have h3 : 1 + b * G₁ / μ = (b * G₁ + μ) / μ := by field_simp [hμ.ne']; ring
    simp only [Real.logb]
    rw [h1, h2, h3, Real.log_div hSb.ne' hbH.ne', Real.log_div hbH.ne' hν.ne',
      Real.log_div hbG.ne' hμ.ne']
    dsimp only [hAux]; ring
  have hmaxAux : IsMaxOn hAux (Icc 0 p₁) b_bar := fun b hb ↦ by
    change hAux b ≤ hAux b_bar
    rw [← heq b hb, ← heq b_bar hb_mem]; exact hb_max hb
  have hd : HasDerivAt hAux
      ((-ω_bar + (γ₁ - 1) * H₁ / (b_bar * H₁ + ν) - γ₁ * G₁ / (b_bar * G₁ + μ)) / Real.log 2)
      b_bar := by
    have hsub : HasDerivAt (fun x : ℝ ↦ p₁ - x) (-1) b_bar := by
      have h' : HasDerivAt (fun x : ℝ ↦ p₁ + -x) (-1) b_bar :=
        (hasDerivAt_id b_bar).neg.const_add p₁
      simpa only [sub_eq_add_neg] using h'
    have hsqrt : HasDerivAt (fun x : ℝ ↦ √(p₁ - x)) (-1 / (2 * √a_bar)) b_bar :=
      hsub.sqrt ha_pos.ne'
    have hS : HasDerivAt S (-(√p₂ * ‖s.1.1‖ * ‖s.1.2‖ / √a_bar)) b_bar := by
      have hmul := (hsqrt.const_mul (2 * √p₂ * ‖s.1.1‖ * ‖s.1.2‖)).const_add
        (p₁ * H₁ + ν + p₂ * ‖s.1.2‖ ^ 2)
      refine hmul.congr_deriv ?_; ring
    have hlogS : HasDerivAt (fun x : ℝ ↦ Real.log (S x)) (-ω_bar) b_bar := by
      refine (hS.log hS_pos.ne').congr_deriv ?_
      dsimp only [ω_bar]; rw [hS_bar]; ring_nf
    have hH : HasDerivAt (fun x : ℝ ↦ x * H₁ + ν) H₁ b_bar := by
      simpa only [id_eq, one_mul] using ((hasDerivAt_id b_bar).mul_const H₁).add_const ν
    have hlogH : HasDerivAt (fun x : ℝ ↦ (γ₁ - 1) * Real.log (x * H₁ + ν))
        ((γ₁ - 1) * H₁ / (b_bar * H₁ + ν)) b_bar := by
      have := (hH.log (by have := hb_mem.1; positivity : b_bar * H₁ + ν ≠ 0)).const_mul (γ₁ - 1)
      refine this.congr_deriv ?_; ring
    have hG : HasDerivAt (fun x : ℝ ↦ x * G₁ + μ) G₁ b_bar := by
      simpa only [id_eq, one_mul] using ((hasDerivAt_id b_bar).mul_const G₁).add_const μ
    have hlogG : HasDerivAt (fun x : ℝ ↦ γ₁ * Real.log (x * G₁ + μ))
        (γ₁ * G₁ / (b_bar * G₁ + μ)) b_bar := by
      have := (hG.log (by have := hb_mem.1; positivity : b_bar * G₁ + μ ≠ 0)).const_mul γ₁
      refine this.congr_deriv ?_; ring
    exact (((((hlogS.add hlogH).sub hlogG).add_const (γ₁ * Real.log μ)).sub_const
      (γ₁ * Real.log ν)).div_const (Real.log 2))
  refine ⟨fun hb0 ↦ ?_, fun hb_pos ↦ ?_⟩
  · subst hb0
    have htend := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
    have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope hAux 0 t ≤ 0 :=
      Filter.mem_of_superset (Ioo_mem_nhdsGT hp₁_pos) fun t ht ↦ by
        change slope hAux 0 t ≤ 0
        rw [slope_def_field, sub_zero]
        exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmaxAux (Ioo_subset_Icc_self ht)))
          ht.1.le
    have hnonpos : (-ω_bar + (γ₁ - 1) * H₁ / (0 * H₁ + ν) - γ₁ * G₁ / (0 * G₁ + μ)) /
        Real.log 2 ≤ 0 := le_of_tendsto htend hle
    have hnum : -ω_bar + (γ₁ - 1) * H₁ / (0 * H₁ + ν) - γ₁ * G₁ / (0 * G₁ + μ) ≤ 0 :=
      ((div_nonpos_iff.mp hnonpos).resolve_left (fun h ↦ by linarith [h.2])).1
    simp only [zero_mul, zero_add] at hnum; linarith
  · have hloc : IsLocalMax hAux b_bar :=
      hmaxAux.isLocalMax (Filter.mem_of_superset (Ioo_mem_nhds hb_pos hb_lt) Ioo_subset_Icc_self)
    have hz := hloc.hasDerivAt_eq_zero hd
    rw [div_eq_zero_iff] at hz
    have hnum : -ω_bar + (γ₁ - 1) * H₁ / (b_bar * H₁ + ν) - γ₁ * G₁ / (b_bar * G₁ + μ) = 0 :=
      hz.resolve_right hlog2.ne'
    linarith

private lemma fadingOptAlloc_eq_of_max {s : FadingState} {ν μ γ₁ p₁ p₂ b_bar : ℝ}
    (hs : s ∈ fadingFavSet ν μ) (hν : 0 < ν) (hμ : 0 < μ) (hp₂ : 0 < p₂)
    (hs2 : 0 < ‖s.1.2‖ ^ 2) (hb0 : 0 ≤ b_bar) (hb_lt : b_bar < p₁)
    (hfoc0 : b_bar = 0 → (γ₁ - 1) * ‖s.1.1‖ ^ 2 / ν - γ₁ * ‖s.2.1‖ ^ 2 / μ ≤
      √p₂ * ‖s.1.1‖ * ‖s.1.2‖ /
        (√(p₁ - b_bar) * (b_bar * ‖s.1.1‖ ^ 2 + ν + fadingChi s (p₁ - b_bar) p₂)))
    (hfoc_pos : 0 < b_bar →
      √p₂ * ‖s.1.1‖ * ‖s.1.2‖ /
        (√(p₁ - b_bar) * (b_bar * ‖s.1.1‖ ^ 2 + ν + fadingChi s (p₁ - b_bar) p₂)) =
        (γ₁ - 1) * ‖s.1.1‖ ^ 2 / (b_bar * ‖s.1.1‖ ^ 2 + ν) -
          γ₁ * ‖s.2.1‖ ^ 2 / (b_bar * ‖s.2.1‖ ^ 2 + μ)) :
    ∃ lam₁ lam₂, 0 < lam₁ ∧ 0 < lam₂ ∧
      fadingOptAlloc s ν μ γ₁ lam₁ lam₂ = (p₁ - b_bar, b_bar, p₂) := by
  have hh₁ : 0 < ‖s.1.1‖ ^ 2 := norm_sq_h1_pos_of_mem_fadingFavSet hs hν hμ
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn₁ : 0 < ‖s.1.1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm (sq_pos_iff.mp hh₁))
  have hn₂ : 0 < ‖s.1.2‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm (sq_pos_iff.mp hs2))
  set a_bar := p₁ - b_bar
  have ha_pos : 0 < a_bar := sub_pos.mpr hb_lt
  set χ_bar := fadingChi s a_bar p₂
  have hχ_pos : 0 < χ_bar := by
    dsimp only [χ_bar]; rw [fadingChi_def]; positivity
  set S_bar := b_bar * ‖s.1.1‖ ^ 2 + ν + χ_bar
  have hS_pos : 0 < S_bar := by positivity
  set lam₁ := √χ_bar * ‖s.1.1‖ / (S_bar * √a_bar * Real.log 2)
  set lam₂ := √χ_bar * ‖s.1.2‖ / (S_bar * √p₂ * Real.log 2)
  have hlam₁ : 0 < lam₁ := by positivity
  have hlam₂ : 0 < lam₂ := by positivity
  set D := lam₁ * ‖s.1.2‖ ^ 2 + lam₂ * ‖s.1.1‖ ^ 2
  have hD_eq : D = χ_bar * ‖s.1.1‖ * ‖s.1.2‖ / (S_bar * Real.log 2 * √a_bar * √p₂) := by
    have hsqrt_chi : √a_bar * ‖s.1.1‖ + √p₂ * ‖s.1.2‖ = √χ_bar := by
      dsimp only [χ_bar]; rw [fadingChi_def, Real.sqrt_sq (by positivity)]
    have hcalc : D = √χ_bar * ‖s.1.1‖ * ‖s.1.2‖ * (√p₂ * ‖s.1.2‖ + √a_bar * ‖s.1.1‖) /
        (S_bar * Real.log 2 * √a_bar * √p₂) := by
      dsimp only [D, lam₁, lam₂]
      field_simp [hS_pos.ne', (Real.sqrt_pos.mpr ha_pos).ne',
        (Real.sqrt_pos.mpr hp₂).ne', hlog2.ne']
    rw [hcalc, add_comm (√p₂ * ‖s.1.2‖), hsqrt_chi, show √χ_bar * ‖s.1.1‖ * ‖s.1.2‖ * √χ_bar =
      √χ_bar ^ 2 * ‖s.1.1‖ * ‖s.1.2‖ by ring, Real.sq_sqrt hχ_pos.le]
  have hD_pos : 0 < D := by positivity
  have ha_eq : lam₂ ^ 2 * ‖s.1.1‖ ^ 2 / D ^ 2 * χ_bar = a_bar := by
    rw [hD_eq]
    dsimp only [lam₂]
    field_simp [hS_pos.ne', (Real.sqrt_pos.mpr hp₂).ne', hlog2.ne', hχ_pos.ne', hn₁.ne',
      hn₂.ne', (Real.sqrt_pos.mpr ha_pos).ne']
    rw [Real.sq_sqrt hχ_pos.le, Real.sq_sqrt ha_pos.le]
  have hp₂_eq : lam₁ ^ 2 * ‖s.1.2‖ ^ 2 / D ^ 2 * χ_bar = p₂ := by
    rw [hD_eq]
    dsimp only [lam₁]
    field_simp [hS_pos.ne', (Real.sqrt_pos.mpr ha_pos).ne', hlog2.ne', hχ_pos.ne', hn₁.ne',
      hn₂.ne', (Real.sqrt_pos.mpr hp₂).ne']
    rw [Real.sq_sqrt hχ_pos.le, Real.sq_sqrt hp₂.le]
  have hs₁_eq : fadingS1 s ν lam₁ lam₂ = b_bar * ‖s.1.1‖ ^ 2 + χ_bar := by
    rw [fadingS1_def, show lam₁ * ‖s.1.2‖ ^ 2 + lam₂ * ‖s.1.1‖ ^ 2 = D from rfl, hD_eq]
    have hprod : lam₁ * lam₂ * Real.log 2 =
        χ_bar * ‖s.1.1‖ * ‖s.1.2‖ / (S_bar ^ 2 * Real.log 2 * √a_bar * √p₂) := by
      dsimp only [lam₁, lam₂]
      field_simp [hS_pos.ne', (Real.sqrt_pos.mpr ha_pos).ne',
        (Real.sqrt_pos.mpr hp₂).ne', hlog2.ne']
      rw [Real.sq_sqrt hχ_pos.le]
    rw [hprod]
    have hquot :
        (χ_bar * ‖s.1.1‖ * ‖s.1.2‖ / (S_bar * Real.log 2 * √a_bar * √p₂)) /
          (χ_bar * ‖s.1.1‖ * ‖s.1.2‖ / (S_bar ^ 2 * Real.log 2 * √a_bar * √p₂)) = S_bar := by
      field_simp [hχ_pos.ne', hn₁.ne', hn₂.ne', hS_pos.ne', hlog2.ne',
        (Real.sqrt_pos.mpr ha_pos).ne', (Real.sqrt_pos.mpr hp₂).ne']
    rw [hquot]; dsimp only [S_bar]; ring
  have hω_eq : fadingOmega s lam₁ lam₂ = √p₂ * ‖s.1.1‖ * ‖s.1.2‖ / (√a_bar * S_bar) := by
    rw [fadingOmega_def, show lam₁ * ‖s.1.2‖ ^ 2 + lam₂ * ‖s.1.1‖ ^ 2 = D from rfl, hD_eq]
    dsimp only [lam₁]
    field_simp [hS_pos.ne', (Real.sqrt_pos.mpr ha_pos).ne', (Real.sqrt_pos.mpr hp₂).ne',
      hlog2.ne', hχ_pos.ne', hn₁.ne', hn₂.ne']
    rw [Real.sq_sqrt hχ_pos.le]
  have hlam₁_lt : lam₁ * Real.log 2 < ‖s.1.1‖ ^ 2 / (b_bar * ‖s.1.1‖ ^ 2 + ν) +
      fadingOmega s lam₁ lam₂ := by
    rw [hω_eq]
    have h1 : lam₁ * Real.log 2 = ‖s.1.1‖ ^ 2 / S_bar +
        √p₂ * ‖s.1.1‖ * ‖s.1.2‖ / (√a_bar * S_bar) := by
      have hsqrt_chi : √χ_bar = √a_bar * ‖s.1.1‖ + √p₂ * ‖s.1.2‖ := by
        dsimp only [χ_bar]; rw [fadingChi_def, Real.sqrt_sq (by positivity)]
      dsimp only [lam₁]; rw [hsqrt_chi]
      field_simp [hS_pos.ne', (Real.sqrt_pos.mpr ha_pos).ne', hlog2.ne']
    have h2 : ‖s.1.1‖ ^ 2 / S_bar < ‖s.1.1‖ ^ 2 / (b_bar * ‖s.1.1‖ ^ 2 + ν) :=
      div_lt_div_of_pos_left hh₁ (by positivity) (by dsimp only [S_bar]; linarith)
    linarith
  refine ⟨lam₁, lam₂, hlam₁, hlam₂, ?_⟩
  rcases eq_or_lt_of_le hb0 with rfl | hb_pos
  · have hω_ge := hfoc0 rfl
    have hcond : ¬ fadingBranchCond s ν μ γ₁ lam₁ lam₂ := by
      rw [fadingBranchCond_def, hω_eq, not_lt]
      have hrhs : (γ₁ * (μ * ‖s.1.1‖ ^ 2 - ν * ‖s.2.1‖ ^ 2) - μ * ‖s.1.1‖ ^ 2) / (μ * ν) =
          (γ₁ - 1) * ‖s.1.1‖ ^ 2 / ν - γ₁ * ‖s.2.1‖ ^ 2 / μ := by
        field_simp [hμ.ne', hν.ne']; ring
      rw [hrhs]; exact hω_ge
    have hs₁_0 : fadingS1 s ν lam₁ lam₂ = χ_bar := by rw [hs₁_eq, zero_mul, zero_add]
    have hmk : (lam₂ ^ 2 * ‖s.1.1‖ ^ 2 / D ^ 2 * max 0 χ_bar, (0 : ℝ),
        lam₁ ^ 2 * ‖s.1.2‖ ^ 2 / D ^ 2 * max 0 χ_bar) = (a_bar, 0, p₂) := by
      rw [max_eq_right hχ_pos.le, ha_eq, hp₂_eq]
    by_cases hg₁ : ‖s.2.1‖ ^ 2 = 0
    · rw [fadingOptAlloc_def]; simp only [hs, hg₁, hcond, ↓reduceIte]; rw [hs₁_0]; exact hmk
    · rw [fadingOptAlloc_def]; simp only [hs, hg₁, hcond, ↓reduceIte]; rw [hs₁_0]; exact hmk
  · have hω_val := hfoc_pos hb_pos
    have hω_pos : 0 < fadingOmega s lam₁ lam₂ := by rw [hω_eq]; positivity
    set νh := ν / ‖s.1.1‖ ^ 2
    have hνh : 0 < νh := div_pos hν hh₁
    have hlam₁_lt' : lam₁ * Real.log 2 < 1 / (νh + b_bar) + fadingOmega s lam₁ lam₂ := by
      have heq : ‖s.1.1‖ ^ 2 / (b_bar * ‖s.1.1‖ ^ 2 + ν) = 1 / (νh + b_bar) := by
        dsimp only [νh]; field_simp [hh₁.ne']; ring
      linarith [heq ▸ hlam₁_lt]
    by_cases hg₁ : ‖s.2.1‖ ^ 2 = 0
    · have hω_eq' : fadingOmega s lam₁ lam₂ = (γ₁ - 1) / (νh + b_bar) := by
        rw [hω_eq, hω_val, hg₁]
        simp only [mul_zero, zero_div, sub_zero]
        dsimp only [νh]
        have hden : b_bar * ‖s.1.1‖ ^ 2 + ν ≠ 0 := by positivity
        have hden2 : ν / ‖s.1.1‖ ^ 2 + b_bar ≠ 0 := by positivity
        field_simp [hh₁.ne', hden, hden2]; ring
      have hγ1 : 1 < γ₁ := by
        have hpos : 0 < (γ₁ - 1) / (νh + b_bar) := hω_eq' ▸ hω_pos
        linarith [(div_pos_iff_of_pos_right (add_pos hνh hb_pos)).mp hpos]
      have hcond : fadingBranchCond s ν μ γ₁ lam₁ lam₂ := by
        rw [fadingBranchCond_def, hω_eq', hg₁, mul_zero, sub_zero]
        have heq : (γ₁ * (μ * ‖s.1.1‖ ^ 2) - μ * ‖s.1.1‖ ^ 2) / (μ * ν) = (γ₁ - 1) / νh := by
          dsimp only [νh]; field_simp [hμ.ne', hν.ne', hh₁.ne']
        rw [heq]; exact div_lt_div_of_pos_left (sub_pos.mpr hγ1) hνh (by linarith)
      have hφ₀ : (γ₁ - 1) / fadingOmega s lam₁ lam₂ - νh = b_bar := by
        rw [hω_eq']; field_simp [(sub_pos.mpr hγ1).ne']; ring
      have hs₂₀ : b_bar < γ₁ / (lam₁ * Real.log 2) - νh := by
        have hlt : lam₁ * Real.log 2 < γ₁ / (νh + b_bar) := by
          linarith [hω_eq', show 1 / (νh + b_bar) + (γ₁ - 1) / (νh + b_bar) =
            γ₁ / (νh + b_bar) by ring]
        have hmul := mul_lt_mul_of_pos_left hlt (add_pos hνh hb_pos)
        rw [mul_div_cancel₀ _ (add_pos hνh hb_pos).ne'] at hmul
        rw [lt_sub_iff_add_lt, lt_div_iff₀ (mul_pos hlam₁ hlog2)]
        linarith
      have hb_eq : max 0 (min (γ₁ / (lam₁ * Real.log 2) - νh)
          ((γ₁ - 1) / fadingOmega s lam₁ lam₂ - νh)) = b_bar := by
        rw [hφ₀, min_eq_right hs₂₀.le, max_eq_right hb_pos.le]
      have hs₁_sub : fadingS1 s ν lam₁ lam₂ - ‖s.1.1‖ ^ 2 * b_bar = χ_bar := by
        rw [hs₁_eq]; ring
      rw [fadingOptAlloc_def]
      simp only [hs, hg₁, hcond, hs2.ne', ↓reduceIte]
      change (lam₂ ^ 2 * ‖s.1.1‖ ^ 2 / D ^ 2 *
          max 0 (fadingS1 s ν lam₁ lam₂ - ‖s.1.1‖ ^ 2 *
            ((γ₁ - 1) / fadingOmega s lam₁ lam₂ - νh)),
          max 0 (min (γ₁ / (lam₁ * Real.log 2) - νh)
            ((γ₁ - 1) / fadingOmega s lam₁ lam₂ - νh)),
          lam₁ ^ 2 * ‖s.1.2‖ ^ 2 / D ^ 2 *
          max 0 (fadingS1 s ν lam₁ lam₂ - ‖s.1.1‖ ^ 2 *
            ((γ₁ - 1) / fadingOmega s lam₁ lam₂ - νh))) = (a_bar, b_bar, p₂)
      rw [hb_eq, hφ₀, hs₁_sub, max_eq_right hχ_pos.le, ha_eq, hp₂_eq]
    · have hg₁_pos : 0 < ‖s.2.1‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hg₁)
      have hn_g₁ : ‖s.2.1‖ ≠ 0 := fun h ↦ hg₁ (by simp [h])
      set μg := μ / ‖s.2.1‖ ^ 2
      have hμg : νh < μg := by
        dsimp only [νh, μg]; rw [div_lt_div_iff₀ hh₁ hg₁_pos]
        linarith [(mem_fadingFavSet_iff_mul_lt hν hμ).mp hs]
      have hνhb_ne : νh + b_bar ≠ 0 := (add_pos hνh hb_pos).ne'
      have hμgb_ne : μg + b_bar ≠ 0 := by dsimp only [μg]; positivity
      have hω_eq' : fadingOmega s lam₁ lam₂ = (γ₁ - 1) / (νh + b_bar) - γ₁ / (μg + b_bar) := by
        rw [hω_eq, hω_val]
        have h1 : (γ₁ - 1) * ‖s.1.1‖ ^ 2 / (b_bar * ‖s.1.1‖ ^ 2 + ν) = (γ₁ - 1) / (νh + b_bar) := by
          dsimp only [νh]
          have hden : b_bar * ‖s.1.1‖ ^ 2 + ν ≠ 0 := by positivity
          field_simp [hh₁.ne', hden]; ring
        have h2 : γ₁ * ‖s.2.1‖ ^ 2 / (b_bar * ‖s.2.1‖ ^ 2 + μ) = γ₁ / (μg + b_bar) := by
          dsimp only [μg]
          have hden : b_bar * ‖s.2.1‖ ^ 2 + μ ≠ 0 := by positivity
          field_simp [hg₁_pos.ne', hn_g₁, hden]; ring
        rw [h1, h2]
      have hquad : γ₁ * (μg - νh) - (μg + b_bar) -
          fadingOmega s lam₁ lam₂ * (νh + b_bar) * (μg + b_bar) = 0 := by
        rw [hω_eq']
        have hdiv : ((γ₁ - 1) / (νh + b_bar) - γ₁ / (μg + b_bar)) * (νh + b_bar) * (μg + b_bar) =
            (γ₁ - 1) * (μg + b_bar) - γ₁ * (νh + b_bar) := by
          calc ((γ₁ - 1) / (νh + b_bar) - γ₁ / (μg + b_bar)) * (νh + b_bar) * (μg + b_bar)
              = ((γ₁ - 1) / (νh + b_bar) * (νh + b_bar)) * (μg + b_bar) -
                  (γ₁ / (μg + b_bar) * (μg + b_bar)) * (νh + b_bar) := by ring
            _ = (γ₁ - 1) * (μg + b_bar) - γ₁ * (νh + b_bar) := by
                  rw [div_mul_cancel₀ _ hνhb_ne, div_mul_cancel₀ _ hμgb_ne]
        linarith
      have hcond : fadingBranchCond s ν μ γ₁ lam₁ lam₂ := by
        rw [fadingBranchCond_def]
        have hμg_pos : 0 < μg := div_pos hμ hg₁_pos
        have heq : (γ₁ * (μ * ‖s.1.1‖ ^ 2 - ν * ‖s.2.1‖ ^ 2) - μ * ‖s.1.1‖ ^ 2) / (μ * ν) =
            (γ₁ * (μg - νh) - μg) / (μg * νh) := by
          dsimp only [νh, μg]
          rw [show μ / ‖s.2.1‖ ^ 2 - ν / ‖s.1.1‖ ^ 2 =
            (μ * ‖s.1.1‖ ^ 2 - ν * ‖s.2.1‖ ^ 2) / (‖s.2.1‖ ^ 2 * ‖s.1.1‖ ^ 2) by
              field_simp [hg₁_pos.ne', hh₁.ne'],
            show μ / ‖s.2.1‖ ^ 2 * (ν / ‖s.1.1‖ ^ 2) =
              (μ * ν) / (‖s.2.1‖ ^ 2 * ‖s.1.1‖ ^ 2) by ring]
          have hden : ‖s.2.1‖ ^ 2 * ‖s.1.1‖ ^ 2 ≠ 0 := mul_ne_zero hg₁_pos.ne' hh₁.ne'
          field_simp [hμ.ne', hν.ne', hg₁_pos.ne', hh₁.ne', hden]
        rw [heq, lt_div_iff₀ (mul_pos hμg_pos hνh)]
        have hinc : νh * μg < (νh + b_bar) * (μg + b_bar) := by nlinarith
        have hlt := mul_lt_mul_of_pos_left hinc hω_pos
        linarith
      have hφ_eq : fadingPhiEff s ν μ γ₁ lam₁ lam₂ = b_bar := by
        rw [fadingPhiEff_of_ne_zero hs2.ne', fadingPhi_def]
        set ω := fadingOmega s lam₁ lam₂
        set B := μg + νh + 1 / ω
        set C := μg * νh - (γ₁ * (μg - νh) - μg) / ω
        have hB : 0 < B := by positivity
        have hsq : (2 * b_bar + B) ^ 2 = B ^ 2 - 4 * C := by
          have hid : (2 * b_bar + B) ^ 2 - (B ^ 2 - 4 * C) = 4 * (b_bar ^ 2 + B * b_bar + C) := by
            ring
          have h0 : b_bar ^ 2 + B * b_bar + C = 0 := by
            have : -(γ₁ * (μg - νh) - (μg + b_bar) - ω * (νh + b_bar) * (μg + b_bar)) / ω =
                b_bar ^ 2 + B * b_bar + C := by
              dsimp only [B, C]; field_simp [hω_pos.ne']; ring
            rw [← this, hquad]; ring
          linarith
        change -(1 / 2) * B + 1 / 2 * √(B ^ 2 - 4 * C) = b_bar
        rw [← hsq, Real.sqrt_sq (by linarith)]; ring
      have hb_lt_s₂ : b_bar < fadingS2 s ν μ γ₁ lam₁ := by
        rw [fadingS2_def]
        have hmul_lt : (νh + b_bar) * (μg + b_bar) * (lam₁ * Real.log 2) < γ₁ * (μg - νh) := by
          have h1 : (νh + b_bar) * (μg + b_bar) * (1 / (νh + b_bar) + fadingOmega s lam₁ lam₂) =
              γ₁ * (μg - νh) := by
            have hinv : (νh + b_bar) * (μg + b_bar) * (1 / (νh + b_bar)) = μg + b_bar := by
              field_simp [(add_pos hνh hb_pos).ne']
            linarith [hquad]
          have hpos : 0 < (νh + b_bar) * (μg + b_bar) :=
            mul_pos (add_pos hνh hb_pos) (add_pos (div_pos hμ hg₁_pos) hb_pos)
          linarith [mul_lt_mul_of_pos_left hlam₁_lt' hpos]
        have hsq_lt : (2 * b_bar + (μg + νh)) ^ 2 <
            (μg - νh) * (μg - νh + 4 * γ₁ / (lam₁ * Real.log 2)) := by
          have hid : (2 * b_bar + (μg + νh)) ^ 2 =
              (μg - νh) ^ 2 + 4 * ((νh + b_bar) * (μg + b_bar)) := by ring
          have hdiv : ((νh + b_bar) * (μg + b_bar)) < γ₁ * (μg - νh) / (lam₁ * Real.log 2) :=
            (lt_div_iff₀ (mul_pos hlam₁ hlog2)).mpr hmul_lt
          have hrad : (μg - νh) * (μg - νh + 4 * γ₁ / (lam₁ * Real.log 2)) =
              (μg - νh) ^ 2 + 4 * ((μg - νh) * (γ₁ / (lam₁ * Real.log 2))) := by ring
          have heq : (μg - νh) * (γ₁ / (lam₁ * Real.log 2)) =
              γ₁ * (μg - νh) / (lam₁ * Real.log 2) := by ring
          rw [hid, hrad, heq]; linarith
        have hsqrt := (Real.sqrt_lt_sqrt_iff (sq_nonneg _)).mpr hsq_lt
        rw [Real.sqrt_sq (by linarith [hμg, hνh, hb_pos])] at hsqrt
        change b_bar < 1 / 2 *
          (√((μg - νh) * (μg - νh + 4 * γ₁ / (lam₁ * Real.log 2))) - (μg + νh))
        linarith
      have hb_eq : max 0 (min (fadingS2 s ν μ γ₁ lam₁)
          (fadingPhiEff s ν μ γ₁ lam₁ lam₂)) = b_bar := by
        rw [hφ_eq, min_eq_right hb_lt_s₂.le, max_eq_right hb_pos.le]
      have hs₁_sub : fadingS1 s ν lam₁ lam₂ - ‖s.1.1‖ ^ 2 * fadingPhiEff s ν μ γ₁ lam₁ lam₂ =
          χ_bar := by rw [hφ_eq, hs₁_eq]; ring
      rw [fadingOptAlloc_def]
      simp only [hs, hg₁, hcond, ↓reduceIte]
      change (lam₂ ^ 2 * ‖s.1.1‖ ^ 2 / D ^ 2 *
          max 0 (fadingS1 s ν lam₁ lam₂ - ‖s.1.1‖ ^ 2 * fadingPhiEff s ν μ γ₁ lam₁ lam₂),
          max 0 (min (fadingS2 s ν μ γ₁ lam₁) (fadingPhiEff s ν μ γ₁ lam₁ lam₂)),
          lam₁ ^ 2 * ‖s.1.2‖ ^ 2 / D ^ 2 *
          max 0 (fadingS1 s ν lam₁ lam₂ - ‖s.1.1‖ ^ 2 * fadingPhiEff s ν μ γ₁ lam₁ lam₂)) =
        (a_bar, b_bar, p₂)
      rw [hb_eq, hs₁_sub, max_eq_right hχ_pos.le, ha_eq, hp₂_eq]

/-- **Paired I/Q Coordinate Combining Bound**: given two real I/Q coordinate allocations
`(p₁₀, p₂₀, α₀)` and `(p₁₁, p₂₁, α₁)` at a complex fading state `s`, there exists a single
complex confidential power `b_j ∈ [0, p₁₀ + p₁₁]` (with `b_j = 0` off `fadingFavSet ν μ`)
whose instantaneous complex fading weighted rate upper-bounds the average of the two real I/Q
coordinate bounds. -/
theorem fading_pair_coord_bound {s : FadingState} {ν μ γ₁ p₁₀ p₁₁ p₂₀ p₂₁ α₀ α₁ : ℝ}
    (hν : 0 < ν) (hμ : 0 < μ) (hγ₁ : 0 ≤ γ₁)
    (hp₁₀ : 0 ≤ p₁₀) (hp₁₁ : 0 ≤ p₁₁) (hp₂₀ : 0 ≤ p₂₀) (hp₂₁ : 0 ≤ p₂₁)
    (hα₀0 : 0 ≤ α₀) (hα₀1 : α₀ ≤ 1) (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1)
    (hα₀u : s ∉ fadingFavSet ν μ → α₀ = 1) (hα₁u : s ∉ fadingFavSet ν μ → α₁ = 1) :
    ∃ b_j, 0 ≤ b_j ∧ b_j ≤ p₁₀ + p₁₁ ∧ (s ∉ fadingFavSet ν μ → b_j = 0) ∧
      2⁻¹ * (fadingInstCommonRate ν μ s (2 * (α₀ * p₁₀)) (2 * ((1 - α₀) * p₁₀)) (2 * p₂₀) +
          γ₁ * fadingInstSecrecyRate ν μ s (2 * ((1 - α₀) * p₁₀))) +
        2⁻¹ * (fadingInstCommonRate ν μ s (2 * (α₁ * p₁₁)) (2 * ((1 - α₁) * p₁₁)) (2 * p₂₁) +
          γ₁ * fadingInstSecrecyRate ν μ s (2 * ((1 - α₁) * p₁₁))) ≤
        fadingInstCommonRate ν μ s (p₁₀ + p₁₁ - b_j) b_j (p₂₀ + p₂₁) +
          γ₁ * fadingInstSecrecyRate ν μ s b_j := by
  set a₀ := α₀ * p₁₀; set b₀ := (1 - α₀) * p₁₀
  set a₁ := α₁ * p₁₁; set b₁ := (1 - α₁) * p₁₁
  have ha₀ : 0 ≤ a₀ := mul_nonneg hα₀0 hp₁₀
  have hb₀ : 0 ≤ b₀ := mul_nonneg (sub_nonneg.mpr hα₀1) hp₁₀
  have ha₁ : 0 ≤ a₁ := mul_nonneg hα₁0 hp₁₁
  have hb₁ : 0 ≤ b₁ := mul_nonneg (sub_nonneg.mpr hα₁1) hp₁₁
  have hsum₀ : a₀ + b₀ = p₁₀ := by dsimp only [a₀, b₀]; ring
  have hsum₁ : a₁ + b₁ = p₁₁ := by dsimp only [a₁, b₁]; ring
  by_cases hs : s ∈ fadingFavSet ν μ
  · rcases eq_or_lt_of_le (add_nonneg hp₁₀ hp₁₁) with hp₁_0 | hp₁_pos
    · have hp₁₀0 : p₁₀ = 0 := by linarith
      have hp₁₁0 : p₁₁ = 0 := by linarith
      have ha₀0 : a₀ = 0 := by dsimp only [a₀]; rw [hp₁₀0, mul_zero]
      have hb₀0 : b₀ = 0 := by dsimp only [b₀]; rw [hp₁₀0, mul_zero]
      have ha₁0 : a₁ = 0 := by dsimp only [a₁]; rw [hp₁₁0, mul_zero]
      have hb₁0 : b₁ = 0 := by dsimp only [b₁]; rw [hp₁₁0, mul_zero]
      refine ⟨0, le_rfl, add_nonneg hp₁₀ hp₁₁, fun _ ↦ rfl, ?_⟩
      rw [hp₁₀0, hp₁₁0, ha₀0, hb₀0, ha₁0, hb₁0]
      simp only [add_zero, sub_zero, mul_zero]
      have hzb := fading_pair_coord_bound_zero_b (s := s) (μ := μ) (γ₁ := γ₁) hν le_rfl le_rfl
        hp₂₀ hp₂₁
      rwa [mul_zero, zero_add] at hzb
    · by_cases hdeg : p₂₀ + p₂₁ = 0 ∨ ‖s.1.2‖ ^ 2 = 0
      · obtain ⟨b_j, hb0, hbp₁, hbd⟩ := fading_pair_coord_bound_deg_p2 hs hν hμ hγ₁ hp₁_pos
          ha₀ hb₀ ha₁ hb₁ hp₂₀ hp₂₁ hsum₀ hsum₁ hdeg
        exact ⟨b_j, hb0, hbp₁, fun hns ↦ False.elim (hns hs), hbd⟩
      · push Not at hdeg
        have hp₂_pos : 0 < p₂₀ + p₂₁ := lt_of_le_of_ne (add_nonneg hp₂₀ hp₂₁) (Ne.symm hdeg.1)
        have hs2_pos : 0 < ‖s.1.2‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hdeg.2)
        obtain ⟨b_bar, hb_mem, hb_max, hb_lt⟩ :=
          exists_max_fadingRateSum hs hν hμ hγ₁ hp₁_pos hp₂_pos hs2_pos
        obtain ⟨hfoc0, hfoc_pos⟩ :=
          fadingRateSum_deriv_at_max hs hν hμ hp₂_pos hs2_pos hb_mem hb_lt hb_max
        obtain ⟨lam₁, lam₂, hlam₁, hlam₂, halloc⟩ :=
          fadingOptAlloc_eq_of_max hs hν hμ hp₂_pos hs2_pos hb_mem.1 hb_lt hfoc0 hfoc_pos
        have h0 := fadingOptAlloc_maximizes_stateLagrangian s hν hμ hγ₁ hlam₁ hlam₂
          (by positivity : 0 ≤ 2 * a₀) (by positivity : 0 ≤ 2 * b₀) (by positivity : 0 ≤ 2 * p₂₀)
          (fun hns ↦ False.elim (hns hs))
        have h1 := fadingOptAlloc_maximizes_stateLagrangian s hν hμ hγ₁ hlam₁ hlam₂
          (by positivity : 0 ≤ 2 * a₁) (by positivity : 0 ≤ 2 * b₁) (by positivity : 0 ≤ 2 * p₂₁)
          (fun hns ↦ False.elim (hns hs))
        rw [halloc] at h0 h1
        simp only [fadingStateLagrangian_def] at h0 h1
        refine ⟨b_bar, hb_mem.1, hb_mem.2, fun hns ↦ False.elim (hns hs), ?_⟩
        have hc1 : lam₁ * (2 * a₀ + 2 * b₀) + lam₁ * (2 * a₁ + 2 * b₁) =
            2 * (lam₁ * (p₁₀ + p₁₁ - b_bar + b_bar)) := by
          rw [show 2 * a₀ + 2 * b₀ = 2 * (a₀ + b₀) by ring,
            show 2 * a₁ + 2 * b₁ = 2 * (a₁ + b₁) by ring, hsum₀, hsum₁]; ring
        have hc2 : lam₂ * (2 * p₂₀) + lam₂ * (2 * p₂₁) = 2 * (lam₂ * (p₂₀ + p₂₁)) := by ring
        linarith
  · refine ⟨0, le_rfl, add_nonneg hp₁₀ hp₁₁, fun _ ↦ rfl, ?_⟩
    have hb₀0 : b₀ = 0 := by dsimp only [b₀]; rw [hα₀u hs, sub_self, zero_mul]
    have hb₁0 : b₁ = 0 := by dsimp only [b₁]; rw [hα₁u hs, sub_self, zero_mul]
    have ha₀_eq : a₀ = p₁₀ := by linarith
    have ha₁_eq : a₁ = p₁₁ := by linarith
    rw [hb₀0, hb₁0, mul_zero, sub_zero, ← ha₀_eq, ← ha₁_eq]
    exact fading_pair_coord_bound_zero_b hν ha₀ ha₁ hp₂₀ hp₂₁

end Papers.arxiv_0910_4613
