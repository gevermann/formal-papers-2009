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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_0910_4613.GaussianChannel

/-!
# Section III.C & Appendix D: Optimal Power Allocation for the Parallel Gaussian CMAC-CM

Formalizes the boundary weighted sum-rate optimization problem (Eq. 15), the closed-form optimal
power allocation of Theorem 4 (Eqs. 16–22), and the full non-convex Lagrangian,
KKT ratio reduction, Fundamental Theorem of Calculus integral representations, quadratic root/sign
analysis, and global optimality proof from Appendix D (Eqs. 79–107) of Liu–Liang–Poor
(`arXiv:0910.4613v1`).
-/

@[expose] public section

namespace Papers.arxiv_0910_4613

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Section III.C: Closed-Form Quantities of Theorem 4 (Eqs. 16–22) -/

/-- Positive part `(x)^+ = max(0, x)` (Section III.C, line 491). -/
def posPart (x : ℝ) : ℝ := max 0 x
@[simp] theorem posPart_nonneg (x : ℝ) : 0 ≤ posPart x := le_max_left 0 x
theorem le_posPart (x : ℝ) : x ≤ posPart x := le_max_right 0 x
theorem posPart_eq_self {x : ℝ} (hx : 0 ≤ x) : posPart x = x := max_eq_right hx
theorem posPart_eq_zero {x : ℝ} (hx : x ≤ 0) : posPart x = 0 := max_eq_left hx
/-- KKT multiplier ratio `β = λ₁ / λ₂` (Appendix D, Eq. 85). -/
noncomputable def optBeta (lam₁ lam₂ : ℝ) : ℝ := lam₁ / lam₂
/-- Auxiliary weight `ω = (2 ln 2) λ₁² / (λ₁ + λ₂)` (Theorem 4 Eq. 21 / Appendix D Eq. 99). -/
noncomputable def optOmega (lam₁ lam₂ : ℝ) : ℝ := (2 * Real.log 2) * (lam₁ ^ 2 / (lam₁ + lam₂))
/-- Root `s_{1,j} = (λ₁ + λ₂) / (2 λ₁ λ₂ ln 2) - ν_j` of `t_{1,j}(s) = 0` (Eq. 21 / 88). -/
noncomputable def optS1 (lam₁ lam₂ ν_j : ℝ) : ℝ :=
  (lam₁ + lam₂) / (2 * lam₁ * lam₂ * Real.log 2) - ν_j
/-- Positive root `s_{2,j}` of `t_{2,j}(s) = 0` (Theorem 4 Eq. 21 / Appendix D Eq. 105). -/
noncomputable def optS2 (γ₁ lam₁ ν_j μ_j : ℝ) : ℝ :=
  2⁻¹ * (Real.sqrt ((μ_j - ν_j) * (μ_j - ν_j + 2 * γ₁ / (lam₁ * Real.log 2))) - (μ_j + ν_j))
/-- Positive intersection point `φ_j` of `t_{1,j}(s)` and `t_{2,j}(s)` (Eq. 21 / 103). -/
noncomputable def optPhi (γ₁ lam₁ lam₂ ν_j μ_j : ℝ) : ℝ :=
  -(2⁻¹ * (μ_j + ν_j + (optOmega lam₁ lam₂)⁻¹)) +
    2⁻¹ * Real.sqrt ((μ_j + ν_j + (optOmega lam₁ lam₂)⁻¹) ^ 2 -
      4 * (μ_j * ν_j - (γ₁ * (μ_j - ν_j) - μ_j) / optOmega lam₁ lam₂))
/-- Regime threshold `(γ₁(μ_j - ν_j) - μ_j) / (μ_j ν_j)` on `j ∈ A` (Eqs. 16 & 18). -/
noncomputable def optThreshold (γ₁ ν_j μ_j : ℝ) : ℝ := (γ₁ * (μ_j - ν_j) - μ_j) / (μ_j * ν_j)
/-- Closed-form optimal single-subchannel power triple `(a_j^\star, b_j^\star, p_{2,j}^\star)` of
Theorem 4 (Eqs. 16–20). -/
noncomputable def optSubchannelAlloc (γ₁ lam₁ lam₂ ν_j μ_j : ℝ) : ℝ × ℝ × ℝ :=
  if ν_j < μ_j then
    if optOmega lam₁ lam₂ < optThreshold γ₁ ν_j μ_j then
      (lam₂ ^ 2 / (lam₁ + lam₂) ^ 2 * posPart (optS1 lam₁ lam₂ ν_j - optPhi γ₁ lam₁ lam₂ ν_j μ_j),
       posPart (min (optS2 γ₁ lam₁ ν_j μ_j) (optPhi γ₁ lam₁ lam₂ ν_j μ_j)),
       lam₁ ^ 2 / (lam₁ + lam₂) ^ 2 * posPart (optS1 lam₁ lam₂ ν_j - optPhi γ₁ lam₁ lam₂ ν_j μ_j))
    else (lam₂ ^ 2 / (lam₁ + lam₂) ^ 2 * posPart (optS1 lam₁ lam₂ ν_j), 0,
          lam₁ ^ 2 / (lam₁ + lam₂) ^ 2 * posPart (optS1 lam₁ lam₂ ν_j))
  else (lam₂ ^ 2 / (lam₁ + lam₂) ^ 2 * posPart (optS1 lam₁ lam₂ ν_j), 0,
        lam₁ ^ 2 / (lam₁ + lam₂) ^ 2 * posPart (optS1 lam₁ lam₂ ν_j))
/-- Closed-form optimal power allocation vector `p^\star` (Theorem 4, Eqs. 16–20). -/
noncomputable def optPowerAlloc {L : ℕ} (γ₁ lam₁ lam₂ : ℝ) (ν μ : Fin L → ℝ) (j : Fin L) :
    ℝ × ℝ × ℝ := optSubchannelAlloc γ₁ lam₁ lam₂ (ν j) (μ j)
theorem optPowerAlloc_fav_lt {L : ℕ} {γ₁ lam₁ lam₂ : ℝ} {ν μ : Fin L → ℝ} {j : Fin L} (hfav : j ∈
    gaussianFavSet ν μ) (hlt : optOmega lam₁ lam₂ < optThreshold γ₁ (ν j) (μ j)) : optPowerAlloc γ₁
    lam₁ lam₂ ν μ j = (lam₂ ^ 2 / (lam₁ + lam₂) ^ 2 * posPart (optS1 lam₁ lam₂ (ν j) - optPhi γ₁
    lam₁ lam₂ (ν j) (μ j)), posPart (min (optS2 γ₁ lam₁ (ν j) (μ j)) (optPhi γ₁ lam₁ lam₂ (ν j) (μ
    j))), lam₁ ^ 2 / (lam₁ + lam₂) ^ 2 * posPart (optS1 lam₁ lam₂ (ν j) - optPhi γ₁ lam₁ lam₂ (ν j)
    (μ j))) := by simp [optPowerAlloc, optSubchannelAlloc, mem_gaussianFavSet.mp hfav, hlt]
theorem optPowerAlloc_fav_ge {L : ℕ} {γ₁ lam₁ lam₂ : ℝ} {ν μ : Fin L → ℝ} {j : Fin L} (hfav : j ∈
    gaussianFavSet ν μ) (hge : optThreshold γ₁ (ν j) (μ j) ≤ optOmega lam₁ lam₂) : optPowerAlloc γ₁
    lam₁ lam₂ ν μ j = (lam₂ ^ 2 / (lam₁ + lam₂) ^ 2 * posPart (optS1 lam₁ lam₂ (ν j)), 0, lam₁ ^ 2
    / (lam₁ + lam₂) ^ 2 * posPart (optS1 lam₁ lam₂ (ν j))) := by
  simp [optPowerAlloc, optSubchannelAlloc, mem_gaussianFavSet.mp hfav, not_lt_of_ge hge]
theorem optPowerAlloc_unfav {L : ℕ} {γ₁ lam₁ lam₂ : ℝ} {ν μ : Fin L → ℝ} {j : Fin L} (hunfav : j ∈
    gaussianUnfavSet ν μ) : optPowerAlloc γ₁ lam₁ lam₂ ν μ j = (lam₂ ^ 2 / (lam₁ + lam₂) ^ 2 *
    posPart (optS1 lam₁ lam₂ (ν j)), 0, lam₁ ^ 2 / (lam₁ + lam₂) ^ 2 * posPart (optS1 lam₁ lam₂ (ν
    j))) := by
  simp [optPowerAlloc, optSubchannelAlloc, not_lt_of_ge (mem_gaussianUnfavSet.mp hunfav)]
theorem optSubchannelAlloc_nonneg (γ₁ lam₁ lam₂ ν_j μ_j : ℝ) : 0 ≤ (optSubchannelAlloc γ₁ lam₁ lam₂
    ν_j μ_j).1 ∧ 0 ≤ (optSubchannelAlloc γ₁ lam₁ lam₂ ν_j μ_j).2.1 ∧ 0 ≤ (optSubchannelAlloc γ₁
    lam₁ lam₂ ν_j μ_j).2.2 := by
  unfold optSubchannelAlloc posPart
  split_ifs <;> refine ⟨by positivity, by positivity, by positivity⟩
theorem optSubchannelAlloc_kkt_ratio (γ₁ lam₁ : ℝ) {lam₂ : ℝ} (hlam₂ : lam₂ ≠ 0) (ν_j μ_j : ℝ) :
    (optSubchannelAlloc γ₁ lam₁ lam₂ ν_j μ_j).2.2 = (optBeta lam₁ lam₂) ^ 2 * (optSubchannelAlloc
    γ₁ lam₁ lam₂ ν_j μ_j).1 := by
  unfold optSubchannelAlloc optBeta; split_ifs <;> { dsimp only; field_simp [hlam₂] }
theorem optPowerAlloc_mem_gaussianPowerSet {L : ℕ} {γ₁ lam₁ lam₂ P₁ P₂ : ℝ} {ν μ : Fin L → ℝ}
    (hP₁ : ∑ j : Fin L,
      ((optPowerAlloc γ₁ lam₁ lam₂ ν μ j).1 + (optPowerAlloc γ₁ lam₁ lam₂ ν μ j).2.1) ≤ P₁)
    (hP₂ : ∑ j : Fin L, (optPowerAlloc γ₁ lam₁ lam₂ ν μ j).2.2 ≤ P₂) :
    optPowerAlloc γ₁ lam₁ lam₂ ν μ ∈ gaussianPowerSet ν μ P₁ P₂ :=
  ⟨fun j ↦ optSubchannelAlloc_nonneg γ₁ lam₁ lam₂ (ν j) (μ j),
    fun j hj ↦ by rw [optPowerAlloc_unfav hj], hP₁, hP₂⟩
/-! ### Appendix D: Lagrangians, KKT Stationarity & Power-Penalty Reduction -/
/-- Subchannel Lagrangian `L_j(a_j, p_{2,j})` for `j ∈ Aᶜ` (Appendix D, Eq. 81). -/
noncomputable def subchannelLagrangianUnfav (lam₁ lam₂ ν_j a_j p₂_j : ℝ) : ℝ :=
  subchannelCommonRateUnfav ν_j a_j p₂_j - lam₁ * a_j - lam₂ * p₂_j
/-- Subchannel Lagrangian `L_j(a_j, b_j, p_{2,j})` for `j ∈ A` (Appendix D, Eq. 91). -/
noncomputable def subchannelLagrangianFav (γ₁ lam₁ lam₂ ν_j μ_j a_j b_j p₂_j : ℝ) : ℝ :=
  gaussianSubchannelCommonRate ν_j a_j b_j p₂_j + γ₁ * subchannelConfRate ν_j μ_j b_j -
    lam₁ * (a_j + b_j) - lam₂ * p₂_j
@[simp] theorem subchannelLagrangianFav_zero_b (γ₁ lam₁ lam₂ ν_j μ_j a_j p₂_j : ℝ) :
    subchannelLagrangianFav γ₁ lam₁ lam₂ ν_j μ_j a_j 0 p₂_j =
      subchannelLagrangianUnfav lam₁ lam₂ ν_j a_j p₂_j := by
  simp [subchannelLagrangianFav, subchannelLagrangianUnfav]
/-- Total Lagrangian `L` across all subchannels (Appendix D, Eq. 80). -/
noncomputable def totalLagrangian {L : ℕ} (γ₁ lam₁ lam₂ : ℝ) (ν μ : Fin L → ℝ)
    (p : Fin L → ℝ × ℝ × ℝ) : ℝ :=
  (∑ j ∈ gaussianFavSet ν μ,
      subchannelLagrangianFav γ₁ lam₁ lam₂ (ν j) (μ j) (p j).1 (p j).2.1 (p j).2.2) +
    (∑ j ∈ gaussianUnfavSet ν μ, subchannelLagrangianUnfav lam₁ lam₂ (ν j) (p j).1 (p j).2.2)
theorem totalLagrangian_eq_rates_sub_power {L : ℕ} (γ₁ lam₁ lam₂ : ℝ) (ν μ : Fin L → ℝ) {p : Fin L
    → ℝ × ℝ × ℝ} (hb : ∀ j ∈ gaussianUnfavSet ν μ, (p j).2.1 = 0) : totalLagrangian γ₁ lam₁ lam₂ ν
    μ p = totalCommonRate ν μ p + γ₁ * totalConfRate ν μ p - lam₁ * (∑ j : Fin L, ((p j).1 + (p
    j).2.1)) - lam₂ * (∑ j : Fin L, (p j).2.2) := by
  have hp1 : (∑ j ∈ gaussianFavSet ν μ, ((p j).1 + (p j).2.1)) +
      (∑ j ∈ gaussianUnfavSet ν μ, (p j).1) = ∑ j : Fin L, ((p j).1 + (p j).2.1) := by
    rw [← sum_fav_add_sum_unfav ν μ]; congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hb j hj, add_zero]
  have hp2 := sum_fav_add_sum_unfav ν μ (fun j ↦ (p j).2.2)
  rw [totalLagrangian, totalCommonRate_def, totalConfRate_def, ← hp1, ← hp2]
  simp only [subchannelLagrangianFav, subchannelLagrangianUnfav, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum]; ring
/-- KKT derivative auxiliary `θ_{1,j}(a_j, p_{2,j})` on `j ∈ Aᶜ` (Appendix D, Eq. 83). -/
noncomputable def kktTheta1 (ν_j a_j p₂_j : ℝ) : ℝ :=
  (Real.sqrt a_j + Real.sqrt p₂_j) / (ν_j + a_j + p₂_j + 2 * Real.sqrt (a_j * p₂_j))
/-- KKT derivative auxiliary `θ_{2,j}(a_j, b_j, p_{2,j})` on `j ∈ A` (Appendix D, Eq. 93). -/
noncomputable def kktTheta2 (ν_j a_j b_j p₂_j : ℝ) : ℝ :=
  (Real.sqrt a_j + Real.sqrt p₂_j) / (ν_j + a_j + b_j + p₂_j + 2 * Real.sqrt (a_j * p₂_j))
/-- KKT stationarity implication on `j ∈ A` (Appendix D, Eqs. 92–94). -/
theorem kkt_stationarity_ratio_fav {ν_j a_j b_j p₂_j lam₁ lam₂ : ℝ} (ha : 0 < a_j) (hp₂ : 0 < p₂_j)
    (hbn : 0 < ν_j + a_j + b_j + p₂_j + 2 * Real.sqrt (a_j * p₂_j)) (hkkt1 : (2 * Real.log 2)⁻¹ *
    (kktTheta2 ν_j a_j b_j p₂_j / Real.sqrt a_j) = lam₁) (hkkt2 : (2 * Real.log 2)⁻¹ * (kktTheta2
    ν_j a_j b_j p₂_j / Real.sqrt p₂_j) = lam₂) : p₂_j = (optBeta lam₁ lam₂) ^ 2 * a_j := by
  have hθ : kktTheta2 ν_j a_j b_j p₂_j ≠ 0 := div_ne_zero (by positivity) hbn.ne'
  have hlog2 : (2 * Real.log 2)⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero two_ne_zero (Real.log_pos one_lt_two).ne')
  have hratio : lam₁ / lam₂ = Real.sqrt p₂_j / Real.sqrt a_j := by
    rw [← hkkt1, ← hkkt2, mul_div_mul_left _ _ hlog2, div_div_div_cancel_left₀ _ _ hθ]
  rw [optBeta, hratio, div_pow, Real.sq_sqrt hp₂.le, Real.sq_sqrt ha.le, div_mul_cancel₀ _ ha.ne']
/-- KKT stationarity implication on `j ∈ Aᶜ` (Appendix D, Eqs. 82–84). -/
theorem kkt_stationarity_ratio_unfav {ν_j a_j p₂_j lam₁ lam₂ : ℝ} (ha : 0 < a_j) (hp₂ : 0 < p₂_j)
    (hbn : 0 < ν_j + a_j + p₂_j + 2 * Real.sqrt (a_j * p₂_j)) (hkkt1 : (2 * Real.log 2)⁻¹ *
    (kktTheta1 ν_j a_j p₂_j / Real.sqrt a_j) = lam₁) (hkkt2 : (2 * Real.log 2)⁻¹ * (kktTheta1 ν_j
    a_j p₂_j / Real.sqrt p₂_j) = lam₂) : p₂_j = (optBeta lam₁ lam₂) ^ 2 * a_j := by
  have hθ2 : kktTheta2 ν_j a_j 0 p₂_j = kktTheta1 ν_j a_j p₂_j := by simp [kktTheta2, kktTheta1]
  exact kkt_stationarity_ratio_fav ha hp₂ (by simpa using hbn) (hθ2.symm ▸ hkkt1) (hθ2.symm ▸ hkkt2)
/-- **Cauchy–Schwarz Power-Penalty Reduction** (Appendix D, Eqs. 84–86 & 94–95). -/
theorem cauchy_schwarz_power_penalty {lam₁ lam₂ a_j p₂_j : ℝ} (hlam₁ : 0 < lam₁)
    (hlam₂ : 0 < lam₂) (ha : 0 ≤ a_j) (hp₂ : 0 ≤ p₂_j) :
    let a_tilde := lam₂ ^ 2 / (lam₁ + lam₂) ^ 2 * (Real.sqrt a_j + Real.sqrt p₂_j) ^ 2
    let p₂_tilde := (optBeta lam₁ lam₂) ^ 2 * a_tilde
    0 ≤ a_tilde ∧
      a_tilde + p₂_tilde + 2 * Real.sqrt (a_tilde * p₂_tilde) =
        a_j + p₂_j + 2 * Real.sqrt (a_j * p₂_j) ∧
      a_tilde * (1 + optBeta lam₁ lam₂) ^ 2 = a_j + p₂_j + 2 * Real.sqrt (a_j * p₂_j) ∧
      lam₁ * a_tilde + lam₂ * p₂_tilde ≤ lam₁ * a_j + lam₂ * p₂_j := by
  intro a_tilde p₂_tilde
  have hsum_pos : 0 < lam₁ + lam₂ := add_pos hlam₁ hlam₂
  have ha_tilde_nn : 0 ≤ a_tilde := by positivity
  have hbeta_pos : 0 < optBeta lam₁ lam₂ := div_pos hlam₁ hlam₂
  have hS : a_tilde * (1 + optBeta lam₁ lam₂) ^ 2 = a_j + p₂_j + 2 * Real.sqrt (a_j * p₂_j) := by
    dsimp only [a_tilde, optBeta]; rw [sq_sqrt_add_sqrt ha hp₂]
    field_simp [hlam₂.ne', hsum_pos.ne']; ring
  have hcomb : a_tilde + p₂_tilde + 2 * Real.sqrt (a_tilde * p₂_tilde) =
      a_tilde * (1 + optBeta lam₁ lam₂) ^ 2 := by
    dsimp only [p₂_tilde]
    rw [show a_tilde * ((optBeta lam₁ lam₂) ^ 2 * a_tilde) = (optBeta lam₁ lam₂ * a_tilde) ^ 2
      by ring, Real.sqrt_sq (mul_nonneg hbeta_pos.le ha_tilde_nn)]; ring
  have hpen : lam₁ * a_tilde + lam₂ * p₂_tilde ≤ lam₁ * a_j + lam₂ * p₂_j := by
    have hdiff : (lam₁ + lam₂) * ((lam₁ * a_j + lam₂ * p₂_j) - (lam₁ * a_tilde + lam₂ * p₂_tilde)) =
        (lam₁ * Real.sqrt a_j - lam₂ * Real.sqrt p₂_j) ^ 2 := by
      dsimp only [p₂_tilde, a_tilde, optBeta]
      have hsq_a : Real.sqrt a_j ^ 2 = a_j := Real.sq_sqrt ha
      have hsq_p : Real.sqrt p₂_j ^ 2 = p₂_j := Real.sq_sqrt hp₂
      field_simp [hlam₂.ne', hsum_pos.ne']
      linear_combination (lam₁ * (lam₁ + lam₂) ^ 2) * hsq_a.symm +
        (lam₂ * (lam₁ + lam₂) ^ 2) * hsq_p.symm
    have hnn : 0 ≤ (lam₁ + lam₂) *
        ((lam₁ * a_j + lam₂ * p₂_j) - (lam₁ * a_tilde + lam₂ * p₂_tilde)) := hdiff ▸ sq_nonneg _
    nlinarith [nonneg_of_mul_nonneg_right hnn hsum_pos]
  exact ⟨ha_tilde_nn, hcomb.trans hS, hS, hpen⟩
theorem subchannelLagrangianFav_le_kkt_ray (γ₁ : ℝ) {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁)
    (hlam₂ : 0 < lam₂) (ν_j μ_j : ℝ) {a_j : ℝ} (ha : 0 ≤ a_j) (b_j : ℝ) {p₂_j : ℝ}
    (hp₂ : 0 ≤ p₂_j) :
    let a_tilde := lam₂ ^ 2 / (lam₁ + lam₂) ^ 2 * (Real.sqrt a_j + Real.sqrt p₂_j) ^ 2
    subchannelLagrangianFav γ₁ lam₁ lam₂ ν_j μ_j a_j b_j p₂_j ≤
      subchannelLagrangianFav γ₁ lam₁ lam₂ ν_j μ_j a_tilde b_j
        ((optBeta lam₁ lam₂) ^ 2 * a_tilde) := by
  intro a_tilde
  obtain ⟨_, hcomb, _, hpen⟩ := cauchy_schwarz_power_penalty hlam₁ hlam₂ ha hp₂
  simp only [subchannelLagrangianFav, gaussianSubchannelCommonRate_def]; rw [hcomb]; linarith

/-! ### Appendix D: Integrands `t_{1,j}`, `t_{2,j}` & FTC Integral Identities (Eqs. 86–87, 95–96) -/

/-- Integrand `t_{1,j}(s) = (2 ln 2)⁻¹ (ν_j + s)⁻¹ - λ₁ / (1 + β)` (Appendix D, Eq. 87). -/
noncomputable def integrandT1 (lam₁ lam₂ ν_j s : ℝ) : ℝ :=
  (2 * Real.log 2)⁻¹ * (ν_j + s)⁻¹ - lam₁ / (1 + optBeta lam₁ lam₂)
/-- Integrand `t_{2,j}(s) = (γ₁ / (2 ln 2)) ((ν_j + s)⁻¹ - (μ_j + s)⁻¹) - λ₁` (Eq. 96). -/
noncomputable def integrandT2 (γ₁ lam₁ ν_j μ_j s : ℝ) : ℝ :=
  (γ₁ / (2 * Real.log 2)) * ((ν_j + s)⁻¹ - (μ_j + s)⁻¹) - lam₁
private noncomputable def primT1 (lam₁ lam₂ ν_j s : ℝ) : ℝ :=
  (2 * Real.log 2)⁻¹ * Real.log (ν_j + s) - (lam₁ / (1 + optBeta lam₁ lam₂)) * s
private noncomputable def primT2 (γ₁ lam₁ ν_j μ_j s : ℝ) : ℝ :=
  (γ₁ / (2 * Real.log 2)) * (Real.log (ν_j + s) - Real.log (μ_j + s)) - lam₁ * s
private lemma hasDerivAt_primT1 (lam₁ lam₂ : ℝ) {ν_j s : ℝ} (hνs : 0 < ν_j + s) : HasDerivAt
    (primT1 lam₁ lam₂ ν_j) (integrandT1 lam₁ lam₂ ν_j s) s := by
  have h1 : HasDerivAt (fun x ↦ ν_j + x) 1 s := by simpa using (hasDerivAt_id s).const_add ν_j
  have hlog := (h1.log hνs.ne').const_mul (2 * Real.log 2)⁻¹
  have hlin : HasDerivAt (fun x ↦ (lam₁ / (1 + optBeta lam₁ lam₂)) * x)
      (lam₁ / (1 + optBeta lam₁ lam₂)) s := by
    simpa using (hasDerivAt_id s).const_mul (lam₁ / (1 + optBeta lam₁ lam₂))
  exact (hlog.sub hlin).congr_deriv (by simp [integrandT1, div_eq_inv_mul])
private lemma hasDerivAt_primT2 (γ₁ lam₁ : ℝ) {ν_j μ_j s : ℝ} (hνs : 0 < ν_j + s) (hμs : 0 < μ_j +
    s) : HasDerivAt (primT2 γ₁ lam₁ ν_j μ_j) (integrandT2 γ₁ lam₁ ν_j μ_j s) s := by
  have h1 : HasDerivAt (fun x ↦ ν_j + x) 1 s := by simpa using (hasDerivAt_id s).const_add ν_j
  have h2 : HasDerivAt (fun x ↦ μ_j + x) 1 s := by simpa using (hasDerivAt_id s).const_add μ_j
  have hlog := ((h1.log hνs.ne').sub (h2.log hμs.ne')).const_mul (γ₁ / (2 * Real.log 2))
  have hlin : HasDerivAt (fun x ↦ lam₁ * x) lam₁ s := by
    simpa using (hasDerivAt_id s).const_mul lam₁
  exact (hlog.sub hlin).congr_deriv (by simp [integrandT2, div_eq_inv_mul])
private lemma le_of_hasDerivAt_nonneg {F f : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v) (hd : ∀ s ∈ Icc u v,
    HasDerivAt F (f s) s) (hf : ∀ s ∈ Ioo u v, 0 ≤ f s) : F u ≤ F v := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc u v)
    (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ ?_) (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv) huv
  rw [(hd s (interior_subset hs)).deriv]; exact hf s (by rwa [interior_Icc] at hs)
private lemma ge_of_hasDerivAt_nonpos {F f : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v) (hd : ∀ s ∈ Icc u v,
    HasDerivAt F (f s) s) (hf : ∀ s ∈ Ioo u v, f s ≤ 0) : F v ≤ F u := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc u v)
    (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ ?_) (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv) huv
  rw [(hd s (interior_subset hs)).deriv]; exact hf s (by rwa [interior_Icc] at hs)
private lemma integral_integrandT1_eq_primT1 (lam₁ lam₂ : ℝ) {ν_j u v : ℝ} (hν : 0 < ν_j) (hu : 0 ≤
    u) (hv : 0 ≤ v) : (∫ s in u..v, integrandT1 lam₁ lam₂ ν_j s) = primT1 lam₁ lam₂ ν_j v - primT1
    lam₁ lam₂ ν_j u := by
  have hpos : ∀ s ∈ uIcc u v, 0 < ν_j + s := fun s hs ↦ by linarith [(le_min hu hv).trans hs.1]
  have hcont : ContinuousOn (integrandT1 lam₁ lam₂ ν_j) (uIcc u v) := fun s hs ↦
    (ContinuousAt.sub (continuousAt_const.mul ((continuousAt_const.add
      continuousAt_id).inv₀ (hpos s hs).ne')) continuousAt_const).continuousWithinAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hasDerivAt_primT1 lam₁ lam₂ (hpos s hs)) hcont.intervalIntegrable
private lemma integral_integrandT2_eq_primT2 (γ₁ lam₁ : ℝ) {ν_j μ_j u v : ℝ} (hν : 0 < ν_j) (hμ : 0
    < μ_j) (hu : 0 ≤ u) (hv : 0 ≤ v) : (∫ s in u..v, integrandT2 γ₁ lam₁ ν_j μ_j s) = primT2 γ₁
    lam₁ ν_j μ_j v - primT2 γ₁ lam₁ ν_j μ_j u := by
  have hν_pos : ∀ s ∈ uIcc u v, 0 < ν_j + s := fun s hs ↦ by linarith [(le_min hu hv).trans hs.1]
  have hμ_pos : ∀ s ∈ uIcc u v, 0 < μ_j + s := fun s hs ↦ by linarith [(le_min hu hv).trans hs.1]
  have hcont : ContinuousOn (integrandT2 γ₁ lam₁ ν_j μ_j) (uIcc u v) := fun s hs ↦
    (ContinuousAt.sub (continuousAt_const.mul (((continuousAt_const.add
      continuousAt_id).inv₀ (hν_pos s hs).ne').sub ((continuousAt_const.add
      continuousAt_id).inv₀ (hμ_pos s hs).ne'))) continuousAt_const).continuousWithinAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hasDerivAt_primT2 γ₁ lam₁ (hν_pos s hs) (hμ_pos s hs)) hcont.intervalIntegrable
private lemma integral_T1_add (lam₁ lam₂ : ℝ) {ν_j u v w : ℝ} (hν : 0 < ν_j) (hu : 0 ≤ u) (hv : 0 ≤
    v) (hw : 0 ≤ w) : (∫ s in u..v, integrandT1 lam₁ lam₂ ν_j s) + (∫ s in v..w, integrandT1 lam₁
    lam₂ ν_j s) = ∫ s in u..w, integrandT1 lam₁ lam₂ ν_j s := by
  rw [integral_integrandT1_eq_primT1 lam₁ lam₂ hν hu hv,
    integral_integrandT1_eq_primT1 lam₁ lam₂ hν hv hw,
    integral_integrandT1_eq_primT1 lam₁ lam₂ hν hu hw]; ring
private lemma integral_T2_add (γ₁ lam₁ : ℝ) {ν_j μ_j u v w : ℝ} (hν : 0 < ν_j) (hμ : 0 < μ_j) (hu :
    0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) : (∫ s in u..v, integrandT2 γ₁ lam₁ ν_j μ_j s) + (∫ s in v..w,
    integrandT2 γ₁ lam₁ ν_j μ_j s) = ∫ s in u..w, integrandT2 γ₁ lam₁ ν_j μ_j s := by
  rw [integral_integrandT2_eq_primT2 γ₁ lam₁ hν hμ hu hv,
    integral_integrandT2_eq_primT2 γ₁ lam₁ hν hμ hv hw,
    integral_integrandT2_eq_primT2 γ₁ lam₁ hν hμ hu hw]; ring
/-- **Appendix D Integral Representation on `j ∈ A` (Eq. 95)**. -/
theorem subchannelLagrangianFav_eq_integral (γ₁ : ℝ) {lam₁ lam₂ ν_j μ_j a_j b_j : ℝ} (hlam₁ : 0 <
    lam₁) (hlam₂ : 0 < lam₂) (hν : 0 < ν_j) (hμ : 0 < μ_j) (ha : 0 ≤ a_j) (hb : 0 ≤ b_j) :
    subchannelLagrangianFav γ₁ lam₁ lam₂ ν_j μ_j a_j b_j ((optBeta lam₁ lam₂) ^ 2 * a_j) = (∫ s in
    b_j..(b_j + a_j * (1 + optBeta lam₁ lam₂) ^ 2), integrandT1 lam₁ lam₂ ν_j s) + (∫ s in (0 :
    ℝ)..b_j, integrandT2 γ₁ lam₁ ν_j μ_j s) := by
  have hS_nn : 0 ≤ a_j * (1 + optBeta lam₁ lam₂) ^ 2 := by positivity
  have hbn : 0 < b_j + ν_j := by linarith
  have hbm : 0 < b_j + μ_j := by linarith
  have hbeta_pos : 0 < optBeta lam₁ lam₂ := div_pos hlam₁ hlam₂
  have h1beta_pos : 0 < 1 + optBeta lam₁ lam₂ := by linarith
  rw [integral_integrandT1_eq_primT1 lam₁ lam₂ hν hb (add_nonneg hb hS_nn),
    integral_integrandT2_eq_primT2 γ₁ lam₁ hν hμ le_rfl hb]
  have hcomb : a_j + (optBeta lam₁ lam₂) ^ 2 * a_j +
      2 * Real.sqrt (a_j * ((optBeta lam₁ lam₂) ^ 2 * a_j)) =
      a_j * (1 + optBeta lam₁ lam₂) ^ 2 := by
    rw [show a_j * ((optBeta lam₁ lam₂) ^ 2 * a_j) = (optBeta lam₁ lam₂ * a_j) ^ 2 by ring,
      Real.sqrt_sq (mul_nonneg hbeta_pos.le ha)]; ring
  have hlog1 : Real.log (ν_j + (b_j + a_j * (1 + optBeta lam₁ lam₂) ^ 2)) - Real.log (ν_j + b_j) =
      Real.log (1 + a_j * (1 + optBeta lam₁ lam₂) ^ 2 / (b_j + ν_j)) := by
    rw [← Real.log_div (by positivity) (by positivity)]; congr 1; field_simp [hbn.ne']; ring
  have hlog2 : Real.log (ν_j + b_j) - Real.log (ν_j + 0) = Real.log (1 + b_j / ν_j) := by
    rw [add_zero, ← Real.log_div (by positivity) hν.ne']; congr 1; field_simp [hν.ne']
  have hlog3 : Real.log (μ_j + b_j) - Real.log (μ_j + 0) = Real.log (1 + b_j / μ_j) := by
    rw [add_zero, ← Real.log_div (by positivity) hμ.ne']; congr 1; field_simp [hμ.ne']
  have hpen : (lam₁ / (1 + optBeta lam₁ lam₂)) * (a_j * (1 + optBeta lam₁ lam₂) ^ 2) +
      lam₁ * b_j = lam₁ * (a_j + b_j) + lam₂ * ((optBeta lam₁ lam₂) ^ 2 * a_j) := by
    dsimp only [optBeta]; field_simp [hlam₂.ne', h1beta_pos.ne']; ring
  simp only [subchannelLagrangianFav, gaussianSubchannelCommonRate_def, subchannelConfRate_def,
    Real.logb, primT1, primT2, hcomb]
  linear_combination -(2 * Real.log 2)⁻¹ * hlog1 - (γ₁ / (2 * Real.log 2)) * hlog2 +
    (γ₁ / (2 * Real.log 2)) * hlog3 + hpen
/-- **Appendix D Integral Representation on `j ∈ Aᶜ` (Eq. 86)**. -/
theorem subchannelLagrangianUnfav_eq_integral {lam₁ lam₂ ν_j a_j : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0
    < lam₂) (hν : 0 < ν_j) (ha : 0 ≤ a_j) : subchannelLagrangianUnfav lam₁ lam₂ ν_j a_j ((optBeta
    lam₁ lam₂) ^ 2 * a_j) = ∫ s in (0 : ℝ)..(a_j * (1 + optBeta lam₁ lam₂) ^ 2), integrandT1 lam₁
    lam₂ ν_j s := by
  simpa using subchannelLagrangianFav_eq_integral 0 hlam₁ hlam₂ hν hν ha le_rfl

/-! ### Appendix D: Root & Sign Analysis of `t_{1,j}(s)` and Optimality on `j ∈ Aᶜ` -/

theorem integrandT1_eq_factored {lam₁ lam₂ ν_j s : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hνs :
    ν_j + s ≠ 0) : integrandT1 lam₁ lam₂ ν_j s = (lam₁ * lam₂ / (lam₁ + lam₂)) * ((optS1 lam₁ lam₂
    ν_j - s) / (ν_j + s)) := by
  have hsum : lam₁ + lam₂ ≠ 0 := (add_pos hlam₁ hlam₂).ne'
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  dsimp only [integrandT1, optBeta, optS1]
  field_simp [hlam₁.ne', hlam₂.ne', hsum, hlog2, hνs]; ring
theorem integrandT1_optS1 {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (ν_j : ℝ) :
    integrandT1 lam₁ lam₂ ν_j (optS1 lam₁ lam₂ ν_j) = 0 := by
  have hνs : ν_j + optS1 lam₁ lam₂ ν_j = (lam₁ + lam₂) / (2 * lam₁ * lam₂ * Real.log 2) := by
    dsimp only [optS1]; ring
  have hpos : 0 < ν_j + optS1 lam₁ lam₂ ν_j := by
    rw [hνs]; have := Real.log_pos one_lt_two; positivity
  rw [integrandT1_eq_factored hlam₁ hlam₂ hpos.ne', sub_self, zero_div, mul_zero]
theorem integrandT1_nonneg_of_le {lam₁ lam₂ ν_j s : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hνs :
    0 < ν_j + s) (hle : s ≤ optS1 lam₁ lam₂ ν_j) : 0 ≤ integrandT1 lam₁ lam₂ ν_j s := by
  rw [integrandT1_eq_factored hlam₁ hlam₂ hνs.ne']
  exact mul_nonneg (by positivity) (div_nonneg (sub_nonneg.mpr hle) hνs.le)
theorem integrandT1_nonpos_of_ge {lam₁ lam₂ ν_j s : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hνs :
    0 < ν_j + s) (hge : optS1 lam₁ lam₂ ν_j ≤ s) : integrandT1 lam₁ lam₂ ν_j s ≤ 0 := by
  rw [integrandT1_eq_factored hlam₁ hlam₂ hνs.ne']
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hge) hνs.le)
/-- General interval-integral maximization for `t_{1,j}(s)` starting at `c ≥ 0`. -/
theorem integral_integrandT1_le_posPart_sub {lam₁ lam₂ ν_j c S : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 <
    lam₂) (hν : 0 < ν_j) (hc : 0 ≤ c) (hS : 0 ≤ S) : (∫ s in c..(c + S), integrandT1 lam₁ lam₂ ν_j
    s) ≤ ∫ s in c..(c + posPart (optS1 lam₁ lam₂ ν_j - c)), integrandT1 lam₁ lam₂ ν_j s := by
  set u := c + S; set u_star := c + posPart (optS1 lam₁ lam₂ ν_j - c)
  have hu : 0 ≤ u := add_nonneg hc hS
  have hu_star : 0 ≤ u_star := add_nonneg hc (posPart_nonneg _)
  rw [integral_integrandT1_eq_primT1 lam₁ lam₂ hν hc hu,
    integral_integrandT1_eq_primT1 lam₁ lam₂ hν hc hu_star]
  suffices primT1 lam₁ lam₂ ν_j u ≤ primT1 lam₁ lam₂ ν_j u_star by linarith
  rcases le_total u u_star with hle | hge
  · refine le_of_hasDerivAt_nonneg hle (fun s hs ↦ hasDerivAt_primT1 lam₁ lam₂ (by linarith [hs.1]))
      fun s hs ↦ ?_
    have hpos : 0 < optS1 lam₁ lam₂ ν_j - c := by
      by_contra hnp
      have h0 : u_star = c := by
        dsimp only [u_star]; rw [posPart_eq_zero (le_of_not_gt hnp), add_zero]
      linarith [hs.1, hs.2]
    have hu_star_eq : u_star = optS1 lam₁ lam₂ ν_j := by
      dsimp only [u_star]; rw [posPart_eq_self hpos.le]; ring
    exact integrandT1_nonneg_of_le hlam₁ hlam₂ (by linarith [hs.1]) (hu_star_eq ▸ hs.2.le)
  · refine ge_of_hasDerivAt_nonpos hge (fun s hs ↦ hasDerivAt_primT1 lam₁ lam₂ (by linarith [hs.1]))
      fun s hs ↦ ?_
    have hs1_le : optS1 lam₁ lam₂ ν_j ≤ u_star := by
      dsimp only [u_star]; linarith [le_posPart (optS1 lam₁ lam₂ ν_j - c)]
    exact integrandT1_nonpos_of_ge hlam₁ hlam₂ (by linarith [hs.1]) (hs1_le.trans hs.1.le)
/-- **Appendix D Unfavorable Subchannel Optimality (`j ∈ Aᶜ`, Eqs. 89–90)**. -/
theorem subchannelLagrangianUnfav_le_opt {L : ℕ} {γ₁ lam₁ lam₂ : ℝ} {ν μ : Fin L → ℝ} {j : Fin L}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hν : 0 < ν j) (hunfav : j ∈ gaussianUnfavSet ν μ) {a_j
    p₂_j : ℝ} (ha : 0 ≤ a_j) (hp₂ : 0 ≤ p₂_j) : subchannelLagrangianUnfav lam₁ lam₂ (ν j) a_j p₂_j
    ≤ subchannelLagrangianUnfav lam₁ lam₂ (ν j) (optPowerAlloc γ₁ lam₁ lam₂ ν μ j).1 (optPowerAlloc
    γ₁ lam₁ lam₂ ν μ j).2.2 := by
  set a_tilde := lam₂ ^ 2 / (lam₁ + lam₂) ^ 2 * (Real.sqrt a_j + Real.sqrt p₂_j) ^ 2
  have hray := subchannelLagrangianFav_le_kkt_ray γ₁ hlam₁ hlam₂ (ν j) (μ j) ha 0 hp₂
  simp only [subchannelLagrangianFav_zero_b] at hray
  have ha_tilde_nn : 0 ≤ a_tilde := by positivity
  have h1 := subchannelLagrangianUnfav_eq_integral hlam₁ hlam₂ hν ha_tilde_nn
  have hsum_pos : 0 < lam₁ + lam₂ := add_pos hlam₁ hlam₂
  have ha_star : (optPowerAlloc γ₁ lam₁ lam₂ ν μ j).1 =
      lam₂ ^ 2 / (lam₁ + lam₂) ^ 2 * posPart (optS1 lam₁ lam₂ (ν j)) := by
    rw [optPowerAlloc_unfav hunfav]
  have hp2_star := optSubchannelAlloc_kkt_ratio γ₁ lam₁ hlam₂.ne' (ν j) (μ j)
  have ha_star_nn := (optSubchannelAlloc_nonneg γ₁ lam₁ lam₂ (ν j) (μ j)).1
  have h2 := subchannelLagrangianUnfav_eq_integral hlam₁ hlam₂ hν ha_star_nn; rw [← hp2_star] at h2
  have hstar_S : (optPowerAlloc γ₁ lam₁ lam₂ ν μ j).1 * (1 + optBeta lam₁ lam₂) ^ 2 =
      posPart (optS1 lam₁ lam₂ (ν j)) := by
    rw [ha_star, optBeta]; field_simp [hlam₂.ne', hsum_pos.ne']; ring
  have hint := integral_integrandT1_le_posPart_sub hlam₁ hlam₂ hν le_rfl
    (by positivity : 0 ≤ a_tilde * (1 + optBeta lam₁ lam₂) ^ 2)
  dsimp only [optPowerAlloc] at hstar_S ⊢; simp only [zero_add, sub_zero] at hint
  rw [hstar_S] at h2; linarith
/-! ### Appendix D: Intersection Quadratic, Roots `φ_j`, `s_{2,j}` & Optimality on `j ∈ A` -/
/-- Monic intersection quadratic `Q_j(s)` for `t_{1,j}(s) - t_{2,j}(s)` (Appendix D, Eq. 98). -/
noncomputable def intersectQuad (γ₁ lam₁ lam₂ ν_j μ_j s : ℝ) : ℝ :=
  s ^ 2 + (μ_j + ν_j + (optOmega lam₁ lam₂)⁻¹) * s +
    (μ_j * ν_j - (γ₁ * (μ_j - ν_j) - μ_j) / optOmega lam₁ lam₂)
theorem optOmega_pos {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    0 < optOmega lam₁ lam₂ := by have := Real.log_pos one_lt_two; unfold optOmega; positivity
/-- Exact algebraic factorization of `t_{1,j}(s) - t_{2,j}(s)` via `intersectQuad` (Eqs. 97–100). -/
theorem integrandT1_sub_integrandT2_eq (γ₁ : ℝ) {lam₁ lam₂ ν_j μ_j s : ℝ} (hlam₁ : 0 < lam₁) (hlam₂
    : 0 < lam₂) (hνs : ν_j + s ≠ 0) (hμs : μ_j + s ≠ 0) : integrandT1 lam₁ lam₂ ν_j s - integrandT2
    γ₁ lam₁ ν_j μ_j s = optOmega lam₁ lam₂ * intersectQuad γ₁ lam₁ lam₂ ν_j μ_j s / ((2 * Real.log
    2) * (ν_j + s) * (μ_j + s)) := by
  have hω : optOmega lam₁ lam₂ ≠ 0 := (optOmega_pos hlam₁ hlam₂).ne'
  have hsum : lam₁ + lam₂ ≠ 0 := (add_pos hlam₁ hlam₂).ne'
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  dsimp only [integrandT1, integrandT2, intersectQuad, optOmega, optBeta]
  field_simp [hlam₁.ne', hlam₂.ne', hsum, hlog2, hνs, hμs]; ring
/-- **Appendix D Case 1 (`ω ≥ threshold`, Eq. 100)**: `t_{2,j}(s) ≤ t_{1,j}(s)` for all `s ≥ 0`. -/
theorem integrandT2_le_integrandT1_of_ge {γ₁ lam₁ lam₂ ν_j μ_j s : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0
    < lam₂) (hν : 0 < ν_j) (hμ : 0 < μ_j) (hge : optThreshold γ₁ ν_j μ_j ≤ optOmega lam₁ lam₂) (hs
    : 0 ≤ s) : integrandT2 γ₁ lam₁ ν_j μ_j s ≤ integrandT1 lam₁ lam₂ ν_j s := by
  have hω_pos := optOmega_pos hlam₁ hlam₂
  have hνs : 0 < ν_j + s := by linarith
  have hμs : 0 < μ_j + s := by linarith
  rw [← sub_nonneg, integrandT1_sub_integrandT2_eq γ₁ hlam₁ hlam₂ hνs.ne' hμs.ne']
  have hC : 0 ≤ μ_j * ν_j - (γ₁ * (μ_j - ν_j) - μ_j) / optOmega lam₁ lam₂ := by
    rw [sub_nonneg, div_le_iff₀ hω_pos]; linarith [(div_le_iff₀ (mul_pos hμ hν)).mp hge]
  have hQ : 0 ≤ intersectQuad γ₁ lam₁ lam₂ ν_j μ_j s := by
    dsimp only [intersectQuad]
    have hB : 0 ≤ (μ_j + ν_j + (optOmega lam₁ lam₂)⁻¹) * s := by positivity
    linarith [sq_nonneg s]
  have hlog2 := Real.log_pos one_lt_two; positivity
private lemma integral_integrandT2_le_integrandT1_of_pointwise {γ₁ lam₁ lam₂ ν_j μ_j u v : ℝ} (hν :
    0 < ν_j) (hμ : 0 < μ_j) (hu : 0 ≤ u) (huv : u ≤ v) (hle : ∀ s ∈ Icc u v, integrandT2 γ₁ lam₁
    ν_j μ_j s ≤ integrandT1 lam₁ lam₂ ν_j s) : (∫ s in u..v, integrandT2 γ₁ lam₁ ν_j μ_j s) ≤ ∫ s
    in u..v, integrandT1 lam₁ lam₂ ν_j s := by
  rw [integral_integrandT2_eq_primT2 γ₁ lam₁ hν hμ hu (hu.trans huv),
    integral_integrandT1_eq_primT1 lam₁ lam₂ hν hu (hu.trans huv)]
  have h := le_of_hasDerivAt_nonneg huv
    (fun s hs ↦ (hasDerivAt_primT1 lam₁ lam₂ (by linarith [hs.1])).sub
      (hasDerivAt_primT2 γ₁ lam₁ (by linarith [hs.1]) (by linarith [hs.1])))
    (fun s hs ↦ sub_nonneg.mpr (hle s ⟨hs.1.le, hs.2.le⟩))
  dsimp only [Pi.sub_apply] at h; linarith
private lemma integral_integrandT1_le_integrandT2_of_pointwise {γ₁ lam₁ lam₂ ν_j μ_j u v : ℝ} (hν :
    0 < ν_j) (hμ : 0 < μ_j) (hu : 0 ≤ u) (huv : u ≤ v) (hle : ∀ s ∈ Icc u v, integrandT1 lam₁ lam₂
    ν_j s ≤ integrandT2 γ₁ lam₁ ν_j μ_j s) : (∫ s in u..v, integrandT1 lam₁ lam₂ ν_j s) ≤ ∫ s in
    u..v, integrandT2 γ₁ lam₁ ν_j μ_j s := by
  rw [integral_integrandT1_eq_primT1 lam₁ lam₂ hν hu (hu.trans huv),
    integral_integrandT2_eq_primT2 γ₁ lam₁ hν hμ hu (hu.trans huv)]
  have h := le_of_hasDerivAt_nonneg huv
    (fun s hs ↦ (hasDerivAt_primT2 γ₁ lam₁ (by linarith [hs.1]) (by linarith [hs.1])).sub
      (hasDerivAt_primT1 lam₁ lam₂ (by linarith [hs.1])))
    (fun s hs ↦ sub_nonneg.mpr (hle s ⟨hs.1.le, hs.2.le⟩))
  dsimp only [Pi.sub_apply] at h; linarith
/-- **Appendix D Case 1 Subchannel Optimality (`j ∈ A`, `ω ≥ threshold`, lines 1342–1365)**. -/
theorem subchannelLagrangianFav_le_opt_of_ge {L : ℕ} {γ₁ lam₁ lam₂ : ℝ} {ν μ : Fin L → ℝ} {j : Fin
    L} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hν : 0 < ν j) (hfav : j ∈ gaussianFavSet ν μ) (hge :
    optThreshold γ₁ (ν j) (μ j) ≤ optOmega lam₁ lam₂) {a_j b_j p₂_j : ℝ} (ha : 0 ≤ a_j) (hb : 0 ≤
    b_j) (hp₂ : 0 ≤ p₂_j) : subchannelLagrangianFav γ₁ lam₁ lam₂ (ν j) (μ j) a_j b_j p₂_j ≤
    subchannelLagrangianFav γ₁ lam₁ lam₂ (ν j) (μ j) (optPowerAlloc γ₁ lam₁ lam₂ ν μ j).1
    (optPowerAlloc γ₁ lam₁ lam₂ ν μ j).2.1 (optPowerAlloc γ₁ lam₁ lam₂ ν μ j).2.2 := by
  have hμ : 0 < μ j := hν.trans (mem_gaussianFavSet.mp hfav)
  set a_tilde := lam₂ ^ 2 / (lam₁ + lam₂) ^ 2 * (Real.sqrt a_j + Real.sqrt p₂_j) ^ 2
  set S := a_tilde * (1 + optBeta lam₁ lam₂) ^ 2
  have ha_tilde : 0 ≤ a_tilde := by positivity
  have hS : 0 ≤ S := by positivity
  have hray := subchannelLagrangianFav_le_kkt_ray γ₁ hlam₁ hlam₂ (ν j) (μ j) ha b_j hp₂
  dsimp only at hray
  have hint1 := subchannelLagrangianFav_eq_integral γ₁ hlam₁ hlam₂ hν hμ ha_tilde hb
  have ht2_le := integral_integrandT2_le_integrandT1_of_pointwise hν hμ le_rfl hb fun s hs ↦
    integrandT2_le_integrandT1_of_ge hlam₁ hlam₂ hν hμ hge hs.1
  have hadd_t1 := integral_T1_add lam₁ lam₂ hν le_rfl hb (add_nonneg hb hS)
  have hmax := integral_integrandT1_le_posPart_sub hlam₁ hlam₂ hν le_rfl (add_nonneg hb hS)
  simp only [zero_add, sub_zero] at hmax
  have hsum_pos : 0 < lam₁ + lam₂ := add_pos hlam₁ hlam₂
  have hopt_eq := optPowerAlloc_fav_ge (γ₁ := γ₁) hfav hge
  have ha_star_nn := (optSubchannelAlloc_nonneg γ₁ lam₁ lam₂ (ν j) (μ j)).1
  have hp2_star := optSubchannelAlloc_kkt_ratio γ₁ lam₁ hlam₂.ne' (ν j) (μ j)
  have hb_star : (optPowerAlloc γ₁ lam₁ lam₂ ν μ j).2.1 = 0 := by rw [hopt_eq]
  have hstar_S : (optPowerAlloc γ₁ lam₁ lam₂ ν μ j).1 * (1 + optBeta lam₁ lam₂) ^ 2 =
      posPart (optS1 lam₁ lam₂ (ν j)) := by
    rw [hopt_eq, optBeta]; dsimp only; field_simp [hlam₂.ne', hsum_pos.ne']; ring
  have hint_opt := subchannelLagrangianFav_eq_integral γ₁ hlam₁ hlam₂ hν hμ ha_star_nn
    (le_rfl : (0 : ℝ) ≤ 0)
  dsimp only [optPowerAlloc] at hb_star hstar_S ⊢
  rw [← hp2_star, hstar_S, zero_add, intervalIntegral.integral_same, add_zero] at hint_opt
  nth_rw 1 [← hb_star] at hint_opt; linarith
/-- In Case 2 (`ω < threshold`, `0 < ν_j < μ_j`), `γ₁ > 0`, `φ_j > 0`, and `Q_j` factors at `φ_j`.
-/
theorem intersectQuad_factor_and_optPhi_pos {γ₁ lam₁ lam₂ ν_j μ_j : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ :
    0 < lam₂) (hν : 0 < ν_j) (hfav : ν_j < μ_j) (hlt : optOmega lam₁ lam₂ < optThreshold γ₁ ν_j
    μ_j) : 0 < γ₁ ∧ 0 < optPhi γ₁ lam₁ lam₂ ν_j μ_j ∧ ∀ s : ℝ, intersectQuad γ₁ lam₁ lam₂ ν_j μ_j s
    = (s - optPhi γ₁ lam₁ lam₂ ν_j μ_j) * (s + optPhi γ₁ lam₁ lam₂ ν_j μ_j + μ_j + ν_j + (optOmega
    lam₁ lam₂)⁻¹) := by
  have hμ : 0 < μ_j := hν.trans hfav; have hω : 0 < optOmega lam₁ lam₂ := optOmega_pos hlam₁ hlam₂
  have hC_neg : μ_j * ν_j - (γ₁ * (μ_j - ν_j) - μ_j) / optOmega lam₁ lam₂ < 0 := by
    rw [sub_lt_zero, lt_div_iff₀ hω]; linarith [(lt_div_iff₀ (mul_pos hμ hν)).mp hlt]
  have hγ_pos : 0 < γ₁ := by
    have hnum : 0 < γ₁ * (μ_j - ν_j) - μ_j := by
      have := mul_pos (mul_pos hμ hν) hω; linarith [(lt_div_iff₀ (mul_pos hμ hν)).mp hlt]
    nlinarith [sub_pos.mpr hfav]
  set B := μ_j + ν_j + (optOmega lam₁ lam₂)⁻¹
  set C := μ_j * ν_j - (γ₁ * (μ_j - ν_j) - μ_j) / optOmega lam₁ lam₂
  have hB_pos : 0 < B := by positivity
  have hdisc : B ^ 2 < B ^ 2 - 4 * C := by linarith
  have hsqrt_gt : B < Real.sqrt (B ^ 2 - 4 * C) := (Real.lt_sqrt hB_pos.le).mpr hdisc
  have hφ_pos : 0 < optPhi γ₁ lam₁ lam₂ ν_j μ_j := by dsimp only [optPhi, B, C]; linarith
  refine ⟨hγ_pos, hφ_pos, fun s ↦ ?_⟩
  dsimp only [intersectQuad, optPhi]
  have hsq : Real.sqrt (B ^ 2 - 4 * C) ^ 2 = B ^ 2 - 4 * C :=
    Real.sq_sqrt (by linarith [sq_nonneg B])
  dsimp only [B, C] at hsq; linear_combination (4⁻¹ : ℝ) * hsq
/-- **Appendix D Case 2 Intersection Properties (Eq. 103)**. -/
theorem integrandT1_optPhi_eq_integrandT2 {γ₁ lam₁ lam₂ ν_j μ_j : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0
    < lam₂) (hν : 0 < ν_j) (hfav : ν_j < μ_j) (hlt : optOmega lam₁ lam₂ < optThreshold γ₁ ν_j μ_j)
    : integrandT1 lam₁ lam₂ ν_j (optPhi γ₁ lam₁ lam₂ ν_j μ_j) = integrandT2 γ₁ lam₁ ν_j μ_j (optPhi
    γ₁ lam₁ lam₂ ν_j μ_j) := by
  obtain ⟨_, hφ_pos, hfac⟩ := intersectQuad_factor_and_optPhi_pos hlam₁ hlam₂ hν hfav hlt
  have hμ : 0 < μ_j := hν.trans hfav
  refine sub_eq_zero.mp ?_
  rw [integrandT1_sub_integrandT2_eq γ₁ hlam₁ hlam₂ (by linarith) (by linarith), hfac, sub_self,
    zero_mul, mul_zero, zero_div]
theorem integrandT1_lt_integrandT2_of_lt_optPhi {γ₁ lam₁ lam₂ ν_j μ_j s : ℝ} (hlam₁ : 0 < lam₁)
    (hlam₂ : 0 < lam₂) (hν : 0 < ν_j) (hfav : ν_j < μ_j) (hlt : optOmega lam₁ lam₂ < optThreshold
    γ₁ ν_j μ_j) (hs0 : 0 ≤ s) (hslt : s < optPhi γ₁ lam₁ lam₂ ν_j μ_j) : integrandT1 lam₁ lam₂ ν_j
    s < integrandT2 γ₁ lam₁ ν_j μ_j s := by
  obtain ⟨_, hφ_pos, hfac⟩ := intersectQuad_factor_and_optPhi_pos hlam₁ hlam₂ hν hfav hlt
  have hμ : 0 < μ_j := hν.trans hfav; have hω : 0 < optOmega lam₁ lam₂ := optOmega_pos hlam₁ hlam₂
  have hlog2 := Real.log_pos one_lt_two
  rw [← sub_lt_zero, integrandT1_sub_integrandT2_eq γ₁ hlam₁ hlam₂ (by linarith) (by linarith),
    hfac]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hω
    (mul_neg_of_neg_of_pos (sub_neg.mpr hslt) (by positivity))) (by positivity)
theorem integrandT2_le_integrandT1_of_optPhi_le {γ₁ lam₁ lam₂ ν_j μ_j s : ℝ} (hlam₁ : 0 < lam₁)
    (hlam₂ : 0 < lam₂) (hν : 0 < ν_j) (hfav : ν_j < μ_j) (hlt : optOmega lam₁ lam₂ < optThreshold
    γ₁ ν_j μ_j) (hsge : optPhi γ₁ lam₁ lam₂ ν_j μ_j ≤ s) : integrandT2 γ₁ lam₁ ν_j μ_j s ≤
    integrandT1 lam₁ lam₂ ν_j s := by
  obtain ⟨_, hφ_pos, hfac⟩ := intersectQuad_factor_and_optPhi_pos hlam₁ hlam₂ hν hfav hlt
  have hμ : 0 < μ_j := hν.trans hfav; have hω : 0 < optOmega lam₁ lam₂ := optOmega_pos hlam₁ hlam₂
  have hlog2 := Real.log_pos one_lt_two; have hs0 : 0 ≤ s := hφ_pos.le.trans hsge
  rw [← sub_nonneg, integrandT1_sub_integrandT2_eq γ₁ hlam₁ hlam₂ (by linarith) (by linarith),
    hfac]
  exact div_nonneg (mul_nonneg hω.le (mul_nonneg (sub_nonneg.mpr hsge) (by positivity)))
    (by positivity)
/-- Factored form of `t_{2,j}(s)` via `optS2` (Appendix D, Eqs. 96 & 105). -/
theorem integrandT2_eq_factored {γ₁ lam₁ ν_j μ_j s : ℝ} (hγ : 0 ≤ γ₁) (hlam₁ : 0 < lam₁) (hν : 0 <
    ν_j) (hfav : ν_j < μ_j) (hs : 0 ≤ s) : 0 < s + optS2 γ₁ lam₁ ν_j μ_j + μ_j + ν_j ∧ integrandT2
    γ₁ lam₁ ν_j μ_j s = lam₁ * (s + optS2 γ₁ lam₁ ν_j μ_j + μ_j + ν_j) * (optS2 γ₁ lam₁ ν_j μ_j -
    s) / ((ν_j + s) * (μ_j + s)) := by
  have hμ : 0 < μ_j := hν.trans hfav; have hdiff : 0 < μ_j - ν_j := sub_pos.mpr hfav
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set D := (μ_j - ν_j) * (μ_j - ν_j + 2 * γ₁ / (lam₁ * Real.log 2))
  have hD_pos : 0 < D := by positivity
  set r := Real.sqrt D
  have hpos_fac : 0 < s + optS2 γ₁ lam₁ ν_j μ_j + μ_j + ν_j := by
    change 0 < s + 2⁻¹ * (r - (μ_j + ν_j)) + μ_j + ν_j
    have : 0 < r := Real.sqrt_pos.mpr hD_pos; linarith
  refine ⟨hpos_fac, ?_⟩
  have hνs : ν_j + s ≠ 0 := by linarith
  have hμs : μ_j + s ≠ 0 := by linarith
  have hsq : r ^ 2 = (μ_j - ν_j) * (μ_j - ν_j + 2 * γ₁ / (lam₁ * Real.log 2)) :=
    Real.sq_sqrt hD_pos.le
  have hsq' : lam₁ * Real.log 2 * r ^ 2 =
      (μ_j - ν_j) * (lam₁ * Real.log 2 * (μ_j - ν_j) + 2 * γ₁) := by
    rw [hsq]; field_simp [hlam₁.ne', hlog2.ne']
  change (γ₁ / (2 * Real.log 2)) * ((ν_j + s)⁻¹ - (μ_j + s)⁻¹) - lam₁ =
    lam₁ * (s + 2⁻¹ * (r - (μ_j + ν_j)) + μ_j + ν_j) * (2⁻¹ * (r - (μ_j + ν_j)) - s) /
      ((ν_j + s) * (μ_j + s))
  field_simp [hlog2.ne', hνs, hμs]; linear_combination -hsq'
theorem integrandT2_nonneg_of_le {γ₁ lam₁ ν_j μ_j s : ℝ} (hγ : 0 ≤ γ₁) (hlam₁ : 0 < lam₁) (hν : 0 <
    ν_j) (hfav : ν_j < μ_j) (hs : 0 ≤ s) (hle : s ≤ optS2 γ₁ lam₁ ν_j μ_j) : 0 ≤ integrandT2 γ₁
    lam₁ ν_j μ_j s := by
  obtain ⟨hpos_fac, hfac⟩ := integrandT2_eq_factored hγ hlam₁ hν hfav hs
  have hμ : 0 < μ_j := hν.trans hfav
  rw [hfac]; exact div_nonneg (mul_nonneg (mul_nonneg hlam₁.le hpos_fac.le) (sub_nonneg.mpr hle))
    (by positivity)
theorem integrandT2_nonpos_of_ge {γ₁ lam₁ ν_j μ_j s : ℝ} (hγ : 0 ≤ γ₁) (hlam₁ : 0 < lam₁) (hν : 0 <
    ν_j) (hfav : ν_j < μ_j) (hs : 0 ≤ s) (hge : optS2 γ₁ lam₁ ν_j μ_j ≤ s) : integrandT2 γ₁ lam₁
    ν_j μ_j s ≤ 0 := by
  obtain ⟨hpos_fac, hfac⟩ := integrandT2_eq_factored hγ hlam₁ hν hfav hs
  have hμ : 0 < μ_j := hν.trans hfav; rw [hfac]; exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hlam₁.le hpos_fac.le) (sub_nonpos.mpr hge))
    (by positivity)
private lemma mul_div_sub_neg_iff {c d a b : ℝ} (hc : 0 < c) (hd : 0 < d) : c * (a - b) / d < 0 ↔ a
    < b := by
  rw [div_lt_iff₀ hd, zero_mul, mul_neg_iff,
    or_iff_left (not_and_of_not_left _ (not_lt_of_gt hc)), and_iff_right hc, sub_neg]
/-- At `s = φ_j > 0`, `t_{1,j}(φ_j) = t_{2,j}(φ_j)` implies `s_{1,j} - φ_j` and `s_{2,j} - φ_j`
have identical sign. -/
theorem optS1_lt_optPhi_iff_optS2_lt_optPhi {γ₁ lam₁ lam₂ ν_j μ_j : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ :
    0 < lam₂) (hν : 0 < ν_j) (hfav : ν_j < μ_j) (hlt : optOmega lam₁ lam₂ < optThreshold γ₁ ν_j
    μ_j) : optS1 lam₁ lam₂ ν_j < optPhi γ₁ lam₁ lam₂ ν_j μ_j ↔ optS2 γ₁ lam₁ ν_j μ_j < optPhi γ₁
    lam₁ lam₂ ν_j μ_j := by
  obtain ⟨hγ_pos, hφ_pos, _⟩ := intersectQuad_factor_and_optPhi_pos hlam₁ hlam₂ hν hfav hlt
  have hμ : 0 < μ_j := hν.trans hfav; set φ := optPhi γ₁ lam₁ lam₂ ν_j μ_j
  have heq := integrandT1_optPhi_eq_integrandT2 hlam₁ hlam₂ hν hfav hlt
  have ht1 := integrandT1_eq_factored hlam₁ hlam₂ (ν_j := ν_j) (s := φ) (by linarith)
  obtain ⟨hpos_fac, ht2⟩ := integrandT2_eq_factored hγ_pos.le hlam₁ hν hfav hφ_pos.le
  have h1 : integrandT1 lam₁ lam₂ ν_j φ < 0 ↔ optS1 lam₁ lam₂ ν_j < φ := by
    rw [ht1, ← mul_div_assoc]; exact mul_div_sub_neg_iff (by positivity) (by linarith)
  have h2 : integrandT2 γ₁ lam₁ ν_j μ_j φ < 0 ↔ optS2 γ₁ lam₁ ν_j μ_j < φ := by
    rw [ht2]; exact mul_div_sub_neg_iff (mul_pos hlam₁ hpos_fac) (by positivity)
  rw [← h1, heq, h2]
/-- **Appendix D Subcase (2.a) (lines 1390–1394)**: if `t_{2,j}(0) < 0` in Case 2, then
`(a_j^\star, b_j^\star, p_{2,j}^\star) = (0, 0, 0)`. -/
theorem optSubchannelAlloc_case2a {γ₁ lam₁ lam₂ ν_j μ_j : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hν : 0 < ν_j) (hfav : ν_j < μ_j) (hlt : optOmega lam₁ lam₂ < optThreshold γ₁ ν_j μ_j) (ht2_neg
    : integrandT2 γ₁ lam₁ ν_j μ_j 0 < 0) : optSubchannelAlloc γ₁ lam₁ lam₂ ν_j μ_j = (0, 0, 0) :=
    by
  obtain ⟨hγ_pos, hφ_pos, _⟩ := intersectQuad_factor_and_optPhi_pos hlam₁ hlam₂ hν hfav hlt
  obtain ⟨hpos_fac, ht2_0⟩ := integrandT2_eq_factored hγ_pos.le hlam₁ hν hfav le_rfl
  have hμ : 0 < μ_j := hν.trans hfav; have hs2_neg : optS2 γ₁ lam₁ ν_j μ_j < 0 :=
    (mul_div_sub_neg_iff (mul_pos hlam₁ hpos_fac) (by positivity)).mp (ht2_0 ▸ ht2_neg)
  have hs2_lt_φ : optS2 γ₁ lam₁ ν_j μ_j < optPhi γ₁ lam₁ lam₂ ν_j μ_j := hs2_neg.trans hφ_pos
  have hs1_lt_φ := (optS1_lt_optPhi_iff_optS2_lt_optPhi hlam₁ hlam₂ hν hfav hlt).mpr hs2_lt_φ
  simp [optSubchannelAlloc, hfav, hlt, posPart_eq_zero (sub_nonpos.mpr hs1_lt_φ.le),
    min_eq_left hs2_lt_φ.le, posPart_eq_zero hs2_neg.le]
/-- **Appendix D Subcase (2.b) (lines 1396–1398)**: if `t_{2,j}(0) ≥ 0` and `s_{1,j} < φ_j` in Case
2, then `(a_j^\star, b_j^\star, p_{2,j}^\star) = (0, s_{2,j}, 0)`. -/
theorem optSubchannelAlloc_case2b {γ₁ lam₁ lam₂ ν_j μ_j : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hν : 0 < ν_j) (hfav : ν_j < μ_j) (hlt : optOmega lam₁ lam₂ < optThreshold γ₁ ν_j μ_j) (ht2_nn
    : 0 ≤ integrandT2 γ₁ lam₁ ν_j μ_j 0) (hs1_lt : optS1 lam₁ lam₂ ν_j < optPhi γ₁ lam₁ lam₂ ν_j
    μ_j) : optSubchannelAlloc γ₁ lam₁ lam₂ ν_j μ_j = (0, optS2 γ₁ lam₁ ν_j μ_j, 0) := by
  obtain ⟨hγ_pos, _, _⟩ := intersectQuad_factor_and_optPhi_pos hlam₁ hlam₂ hν hfav hlt
  obtain ⟨hpos_fac, ht2_0⟩ := integrandT2_eq_factored hγ_pos.le hlam₁ hν hfav le_rfl
  have hμ : 0 < μ_j := hν.trans hfav
  have hs2_nn : 0 ≤ optS2 γ₁ lam₁ ν_j μ_j := by
    by_contra hneg
    exact not_lt_of_ge ht2_nn (ht2_0.symm ▸ (mul_div_sub_neg_iff (mul_pos hlam₁ hpos_fac)
      (by positivity)).mpr (lt_of_not_ge hneg))
  have hs2_lt_φ := (optS1_lt_optPhi_iff_optS2_lt_optPhi hlam₁ hlam₂ hν hfav hlt).mp hs1_lt
  simp [optSubchannelAlloc, hfav, hlt, posPart_eq_zero (sub_nonpos.mpr hs1_lt.le),
    min_eq_left hs2_lt_φ.le, posPart_eq_self hs2_nn]
/-- **Appendix D Subcase (2.c) (lines 1400–1406)**: if `s_{1,j} ≥ φ_j` in Case 2, then `b_j^\star =
φ_j`, `a_j^\star = λ₂²/(λ₁+λ₂)² (s_{1,j} - φ_j)`, and `p_{2,j}^\star = λ₁²/(λ₁+λ₂)² (s_{1,j} -
φ_j)`. -/
theorem optSubchannelAlloc_case2c {γ₁ lam₁ lam₂ ν_j μ_j : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hν : 0 < ν_j) (hfav : ν_j < μ_j) (hlt : optOmega lam₁ lam₂ < optThreshold γ₁ ν_j μ_j) (hs1_ge
    : optPhi γ₁ lam₁ lam₂ ν_j μ_j ≤ optS1 lam₁ lam₂ ν_j) : optSubchannelAlloc γ₁ lam₁ lam₂ ν_j μ_j
    = (lam₂ ^ 2 / (lam₁ + lam₂) ^ 2 * (optS1 lam₁ lam₂ ν_j - optPhi γ₁ lam₁ lam₂ ν_j μ_j), optPhi
    γ₁ lam₁ lam₂ ν_j μ_j, lam₁ ^ 2 / (lam₁ + lam₂) ^ 2 * (optS1 lam₁ lam₂ ν_j - optPhi γ₁ lam₁ lam₂
    ν_j μ_j)) := by
  obtain ⟨_, hφ_pos, _⟩ := intersectQuad_factor_and_optPhi_pos hlam₁ hlam₂ hν hfav hlt
  have hs2_ge : optPhi γ₁ lam₁ lam₂ ν_j μ_j ≤ optS2 γ₁ lam₁ ν_j μ_j := by
    by_contra hlt2
    exact not_lt_of_ge hs1_ge ((optS1_lt_optPhi_iff_optS2_lt_optPhi hlam₁ hlam₂ hν hfav hlt).mpr
      (lt_of_not_ge hlt2))
  simp [optSubchannelAlloc, hfav, hlt, posPart_eq_self (sub_nonneg.mpr hs1_ge),
    min_eq_right hs2_ge, posPart_eq_self hφ_pos.le]
/-- Interval-integral maximization for `t_{2,j}(s)` on `[0, φ_j]`. -/
private lemma integral_integrandT2_le_optB {γ₁ lam₁ lam₂ ν_j μ_j c : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ :
    0 < lam₂) (hν : 0 < ν_j) (hfav : ν_j < μ_j) (hlt : optOmega lam₁ lam₂ < optThreshold γ₁ ν_j
    μ_j) (hc0 : 0 ≤ c) (hcφ : c ≤ optPhi γ₁ lam₁ lam₂ ν_j μ_j) : (∫ s in (0 : ℝ)..c, integrandT2 γ₁
    lam₁ ν_j μ_j s) ≤ ∫ s in (0 : ℝ)..(posPart (min (optS2 γ₁ lam₁ ν_j μ_j) (optPhi γ₁ lam₁ lam₂
    ν_j μ_j))), integrandT2 γ₁ lam₁ ν_j μ_j s := by
  obtain ⟨hγ_pos, _, _⟩ := intersectQuad_factor_and_optPhi_pos hlam₁ hlam₂ hν hfav hlt
  have hμ : 0 < μ_j := hν.trans hfav
  set b_star := posPart (min (optS2 γ₁ lam₁ ν_j μ_j) (optPhi γ₁ lam₁ lam₂ ν_j μ_j))
  have hb_star_nn : 0 ≤ b_star := posPart_nonneg _
  rw [integral_integrandT2_eq_primT2 γ₁ lam₁ hν hμ le_rfl hc0,
    integral_integrandT2_eq_primT2 γ₁ lam₁ hν hμ le_rfl hb_star_nn]
  suffices primT2 γ₁ lam₁ ν_j μ_j c ≤ primT2 γ₁ lam₁ ν_j μ_j b_star by linarith
  rcases le_total c b_star with hle | hge
  · refine le_of_hasDerivAt_nonneg hle
      (fun s hs ↦ hasDerivAt_primT2 γ₁ lam₁ (by linarith [hs.1]) (by linarith [hs.1])) fun s hs ↦ ?_
    have hm_pos : 0 < min (optS2 γ₁ lam₁ ν_j μ_j) (optPhi γ₁ lam₁ lam₂ ν_j μ_j) := by
      by_contra hnp
      have h0 : b_star = 0 := posPart_eq_zero (le_of_not_gt hnp); linarith [hs.1, hs.2]
    have hb_eq : b_star = min (optS2 γ₁ lam₁ ν_j μ_j) (optPhi γ₁ lam₁ lam₂ ν_j μ_j) :=
      posPart_eq_self hm_pos.le
    exact integrandT2_nonneg_of_le hγ_pos.le hlam₁ hν hfav (hc0.trans hs.1.le)
      (hs.2.le.trans (hb_eq ▸ min_le_left _ _))
  · refine ge_of_hasDerivAt_nonpos hge
      (fun s hs ↦ hasDerivAt_primT2 γ₁ lam₁ (by linarith [hs.1]) (by linarith [hs.1])) fun s hs ↦ ?_
    have hs2_le_b : optS2 γ₁ lam₁ ν_j μ_j ≤ b_star := by
      have hlt_φ : min (optS2 γ₁ lam₁ ν_j μ_j) (optPhi γ₁ lam₁ lam₂ ν_j μ_j) <
          optPhi γ₁ lam₁ lam₂ ν_j μ_j :=
        lt_of_le_of_lt (le_posPart _) ((hs.1.trans hs.2).trans_le hcφ)
      have hle_φ : optS2 γ₁ lam₁ ν_j μ_j ≤ optPhi γ₁ lam₁ lam₂ ν_j μ_j := by
        by_contra hgt; rw [min_eq_right (le_of_not_ge hgt)] at hlt_φ; exact lt_irrefl _ hlt_φ
      exact (min_eq_left hle_φ : min (optS2 γ₁ lam₁ ν_j μ_j) (optPhi γ₁ lam₁ lam₂ ν_j μ_j) =
        optS2 γ₁ lam₁ ν_j μ_j) ▸ le_posPart _
    exact integrandT2_nonpos_of_ge hγ_pos.le hlam₁ hν hfav (hb_star_nn.trans hs.1.le)
      (hs2_le_b.trans hs.1.le)
/-- **Appendix D Case 2 Subchannel Optimality (`j ∈ A`, `ω < threshold`, lines 1367–1415)**. -/
theorem subchannelLagrangianFav_le_opt_of_lt {L : ℕ} {γ₁ lam₁ lam₂ : ℝ} {ν μ : Fin L → ℝ} {j : Fin
    L} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hν : 0 < ν j) (hfav : j ∈ gaussianFavSet ν μ) (hlt :
    optOmega lam₁ lam₂ < optThreshold γ₁ (ν j) (μ j)) {a_j b_j p₂_j : ℝ} (ha : 0 ≤ a_j) (hb : 0 ≤
    b_j) (hp₂ : 0 ≤ p₂_j) : subchannelLagrangianFav γ₁ lam₁ lam₂ (ν j) (μ j) a_j b_j p₂_j ≤
    subchannelLagrangianFav γ₁ lam₁ lam₂ (ν j) (μ j) (optPowerAlloc γ₁ lam₁ lam₂ ν μ j).1
    (optPowerAlloc γ₁ lam₁ lam₂ ν μ j).2.1 (optPowerAlloc γ₁ lam₁ lam₂ ν μ j).2.2 := by
  have hfav' : ν j < μ j := mem_gaussianFavSet.mp hfav; have hμ : 0 < μ j := hν.trans hfav'
  obtain ⟨hγ_pos, hφ_pos, _⟩ := intersectQuad_factor_and_optPhi_pos hlam₁ hlam₂ hν hfav' hlt
  set φ := optPhi γ₁ lam₁ lam₂ (ν j) (μ j)
  set a_tilde := lam₂ ^ 2 / (lam₁ + lam₂) ^ 2 * (Real.sqrt a_j + Real.sqrt p₂_j) ^ 2
  set S := a_tilde * (1 + optBeta lam₁ lam₂) ^ 2
  have ha_tilde : 0 ≤ a_tilde := by positivity
  have hS : 0 ≤ S := by positivity
  have hray := subchannelLagrangianFav_le_kkt_ray γ₁ hlam₁ hlam₂ (ν j) (μ j) ha b_j hp₂
  dsimp only at hray
  have hint1 := subchannelLagrangianFav_eq_integral γ₁ hlam₁ hlam₂ hν hμ ha_tilde hb
  set b_star := posPart (min (optS2 γ₁ lam₁ (ν j) (μ j)) φ)
  set S_star := posPart (optS1 lam₁ lam₂ (ν j) - φ)
  have hsplit : (∫ s in b_j..(b_j + S), integrandT1 lam₁ lam₂ (ν j) s) +
      (∫ s in (0 : ℝ)..b_j, integrandT2 γ₁ lam₁ (ν j) (μ j) s) ≤
      (∫ s in φ..(φ + S_star), integrandT1 lam₁ lam₂ (ν j) s) +
        (∫ s in (0 : ℝ)..b_star, integrandT2 γ₁ lam₁ (ν j) (μ j) s) := by
    rcases le_total b_j φ with hbφ | hφb
    · set c := min (b_j + S) φ
      have hbc : b_j ≤ c := le_min (le_add_of_nonneg_right hS) hbφ
      have hc0 : 0 ≤ c := hb.trans hbc; have hcφ : c ≤ φ := min_le_right _ _
      have ht1_c_u := (integral_T1_add lam₁ lam₂ hν hb hc0 (add_nonneg hb hS)).symm
      have ht1_le_t2 := integral_integrandT1_le_integrandT2_of_pointwise hν hμ hb hbc fun s hs ↦ by
        rcases (hs.2.trans hcφ).eq_or_lt with rfl | hslt
        · exact (integrandT1_optPhi_eq_integrandT2 hlam₁ hlam₂ hν hfav' hlt).le
        · exact (integrandT1_lt_integrandT2_of_lt_optPhi hlam₁ hlam₂ hν hfav' hlt
            (hb.trans hs.1) hslt).le
      have ht2_add := integral_T2_add γ₁ lam₁ hν hμ le_rfl hb hc0
      have ht2_max := integral_integrandT2_le_optB hlam₁ hlam₂ hν hfav' hlt hc0 hcφ
      have ht1_rem : (∫ s in c..(b_j + S), integrandT1 lam₁ lam₂ (ν j) s) ≤
          ∫ s in φ..(φ + S_star), integrandT1 lam₁ lam₂ (ν j) s := by
        rcases le_total (b_j + S) φ with huφ | hφu
        · rw [show c = b_j + S from min_eq_left huφ, intervalIntegral.integral_same]
          have h0 := integral_integrandT1_le_posPart_sub hlam₁ hlam₂ hν hφ_pos.le le_rfl
          rwa [add_zero, intervalIntegral.integral_same] at h0
        · rw [show c = φ from min_eq_right hφu, show b_j + S = φ + (b_j + S - φ) by ring]
          exact integral_integrandT1_le_posPart_sub hlam₁ hlam₂ hν hφ_pos.le (sub_nonneg.mpr hφu)
      linarith
    · have ht2_split := (integral_T2_add γ₁ lam₁ hν hμ le_rfl hφ_pos.le hb).symm
      have ht2_le_t1 := integral_integrandT2_le_integrandT1_of_pointwise hν hμ hφ_pos.le hφb
        fun s hs ↦ integrandT2_le_integrandT1_of_optPhi_le hlam₁ hlam₂ hν hfav' hlt hs.1
      have ht1_add := integral_T1_add lam₁ lam₂ hν hφ_pos.le hb (add_nonneg hb hS)
      have ht1_max : (∫ s in φ..(b_j + S), integrandT1 lam₁ lam₂ (ν j) s) ≤
          ∫ s in φ..(φ + S_star), integrandT1 lam₁ lam₂ (ν j) s := by
        rw [show b_j + S = φ + (b_j + S - φ) by ring]
        exact integral_integrandT1_le_posPart_sub hlam₁ hlam₂ hν hφ_pos.le (by linarith)
      have ht2_max := integral_integrandT2_le_optB hlam₁ hlam₂ hν hfav' hlt hφ_pos.le le_rfl
      linarith
  have hsum_pos := add_pos hlam₁ hlam₂; have hopt_eq := optPowerAlloc_fav_lt hfav hlt
  have hstar_nn := optSubchannelAlloc_nonneg γ₁ lam₁ lam₂ (ν j) (μ j)
  have hp2_star := optSubchannelAlloc_kkt_ratio γ₁ lam₁ hlam₂.ne' (ν j) (μ j)
  have hb_star_eq : (optPowerAlloc γ₁ lam₁ lam₂ ν μ j).2.1 = b_star := by rw [hopt_eq]
  have hstar_S : (optPowerAlloc γ₁ lam₁ lam₂ ν μ j).1 * (1 + optBeta lam₁ lam₂) ^ 2 = S_star := by
    rw [hopt_eq, optBeta]; dsimp only [S_star, φ]; field_simp [hlam₂.ne', hsum_pos.ne']; ring
  have hint_opt := subchannelLagrangianFav_eq_integral γ₁ hlam₁ hlam₂ hν hμ hstar_nn.1 hstar_nn.2.1
  dsimp only [optPowerAlloc] at hb_star_eq hstar_S ⊢
  rw [← hp2_star, hstar_S, hb_star_eq] at hint_opt
  have ht1_shift : (∫ s in b_star..(b_star + S_star), integrandT1 lam₁ lam₂ (ν j) s) =
      ∫ s in φ..(φ + S_star), integrandT1 lam₁ lam₂ (ν j) s := by
    rcases le_or_gt (optS1 lam₁ lam₂ (ν j)) φ with hs1_le | hs1_gt
    · rw [show S_star = 0 from posPart_eq_zero (sub_nonpos.mpr hs1_le), add_zero, add_zero,
        intervalIntegral.integral_same, intervalIntegral.integral_same]
    · have hs2_ge : φ ≤ optS2 γ₁ lam₁ (ν j) (μ j) := by
        by_contra hlt2; exact not_lt_of_ge hs1_gt.le
          ((optS1_lt_optPhi_iff_optS2_lt_optPhi hlam₁ hlam₂ hν hfav' hlt).mpr (lt_of_not_ge hlt2))
      dsimp only [b_star]; rw [min_eq_right hs2_ge, posPart_eq_self hφ_pos.le]
  rw [hb_star_eq]; linarith
/-- **Appendix D Favorable Subchannel Optimality (`j ∈ A`, Eqs. 91–107)**. -/
theorem subchannelLagrangianFav_le_opt {L : ℕ} {γ₁ lam₁ lam₂ : ℝ} {ν μ : Fin L → ℝ} {j : Fin L}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hν : 0 < ν j) (hfav : j ∈ gaussianFavSet ν μ) {a_j b_j
    p₂_j : ℝ} (ha : 0 ≤ a_j) (hb : 0 ≤ b_j) (hp₂ : 0 ≤ p₂_j) : subchannelLagrangianFav γ₁ lam₁ lam₂
    (ν j) (μ j) a_j b_j p₂_j ≤ subchannelLagrangianFav γ₁ lam₁ lam₂ (ν j) (μ j) (optPowerAlloc γ₁
    lam₁ lam₂ ν μ j).1 (optPowerAlloc γ₁ lam₁ lam₂ ν μ j).2.1 (optPowerAlloc γ₁ lam₁ lam₂ ν μ
    j).2.2 := by
  rcases lt_or_ge (optOmega lam₁ lam₂) (optThreshold γ₁ (ν j) (μ j)) with hlt | hge
  · exact subchannelLagrangianFav_le_opt_of_lt hlam₁ hlam₂ hν hfav hlt ha hb hp₂
  · exact subchannelLagrangianFav_le_opt_of_ge hlam₁ hlam₂ hν hfav hge ha hb hp₂

/-! ### Global Lagrangian Optimality & Theorem 4 -/

/-- **Global Lagrangian Optimality** (Appendix D, Eq. 80). -/
theorem totalLagrangian_le_optPowerAlloc {L : ℕ} {γ₁ lam₁ lam₂ : ℝ} {ν μ : Fin L → ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hν : ∀ j, 0 < ν j) {p : Fin L → ℝ × ℝ × ℝ}
    (hp : ∀ j, 0 ≤ (p j).1 ∧ 0 ≤ (p j).2.1 ∧ 0 ≤ (p j).2.2) :
    totalLagrangian γ₁ lam₁ lam₂ ν μ p ≤
      totalLagrangian γ₁ lam₁ lam₂ ν μ (optPowerAlloc γ₁ lam₁ lam₂ ν μ) :=
  add_le_add (Finset.sum_le_sum fun j hj ↦
    subchannelLagrangianFav_le_opt hlam₁ hlam₂ (hν j) hj (hp j).1 (hp j).2.1 (hp j).2.2)
    (Finset.sum_le_sum fun j hj ↦
      subchannelLagrangianUnfav_le_opt hlam₁ hlam₂ (hν j) hj (hp j).1 (hp j).2.2)
/-- **Theorem 4 (Section III.C Eqs. 15–22 & Appendix D)**. -/
theorem theorem4_optimal_power_allocation {L : ℕ} {γ₁ lam₁ lam₂ P₁ P₂ : ℝ} {ν μ : Fin L → ℝ}
    (hγ : 0 ≤ γ₁) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hν : ∀ j, 0 < ν j)
    (hP₁ : ∑ j : Fin L,
      ((optPowerAlloc γ₁ lam₁ lam₂ ν μ j).1 + (optPowerAlloc γ₁ lam₁ lam₂ ν μ j).2.1) = P₁)
    (hP₂ : ∑ j : Fin L, (optPowerAlloc γ₁ lam₁ lam₂ ν μ j).2.2 = P₂) :
    let p_star := optPowerAlloc γ₁ lam₁ lam₂ ν μ
    p_star ∈ gaussianPowerSet ν μ P₁ P₂ ∧
      (totalCommonRate ν μ p_star, totalConfRate ν μ p_star) ∈
        gaussianSecrecyCapacityRegion ν μ P₁ P₂ ∧
      ∀ R ∈ gaussianSecrecyCapacityRegion ν μ P₁ P₂,
        R.1 + γ₁ * R.2 ≤ totalCommonRate ν μ p_star + γ₁ * totalConfRate ν μ p_star := by
  intro p_star
  have hp_star := optPowerAlloc_mem_gaussianPowerSet hP₁.le hP₂.le
  refine ⟨hp_star, ratePair_mem_gaussianSecrecyCapacityRegion hν hp_star, ?_⟩
  rintro ⟨R₀, R₁⟩ ⟨p, hp, _, _, hR₁, hR₀⟩
  dsimp only at hR₀ hR₁ ⊢
  have hlag_p := totalLagrangian_eq_rates_sub_power γ₁ lam₁ lam₂ ν μ hp.2.1
  have hlag_star := totalLagrangian_eq_rates_sub_power γ₁ lam₁ lam₂ ν μ hp_star.2.1
  have hlag_le := totalLagrangian_le_optPowerAlloc (γ₁ := γ₁) (ν := ν) (μ := μ) hlam₁ hlam₂ hν hp.1
  have hpen1 := mul_le_mul_of_nonneg_left hp.2.2.1 hlam₁.le
  have hpen2 := mul_le_mul_of_nonneg_left hp.2.2.2 hlam₂.le
  have hrate := add_le_add hR₀ (mul_le_mul_of_nonneg_left hR₁ hγ)
  rw [hP₁, hP₂] at hlag_star; linarith

/-! ### Uniqueness of the Optimal Power Allocation & Non-Vacuity Witness -/

private lemma lt_of_hasDerivAt_pos {F f : ℝ → ℝ} {u v : ℝ} (huv : u < v)
    (hd : ∀ s ∈ Icc u v, HasDerivAt F (f s) s) (hf : ∀ s ∈ Ioo u v, 0 < f s) : F u < F v :=
  strictMonoOn_of_deriv_pos (convex_Icc u v)
    (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ by rw [(hd s (interior_subset hs)).deriv]; exact hf s (by rwa [interior_Icc] at hs))
    (left_mem_Icc.mpr huv.le) (right_mem_Icc.mpr huv.le) huv

private lemma gt_of_hasDerivAt_neg {F f : ℝ → ℝ} {u v : ℝ} (huv : u < v)
    (hd : ∀ s ∈ Icc u v, HasDerivAt F (f s) s) (hf : ∀ s ∈ Ioo u v, f s < 0) : F v < F u :=
  strictAntiOn_of_deriv_neg (convex_Icc u v)
    (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ by rw [(hd s (interior_subset hs)).deriv]; exact hf s (by rwa [interior_Icc] at hs))
    (left_mem_Icc.mpr huv.le) (right_mem_Icc.mpr huv.le) huv

private lemma integral_T2_lt_T1_of_lt {γ₁ lam₁ lam₂ ν_j μ_j u v : ℝ} (hν : 0 < ν_j) (hμ : 0 < μ_j)
    (hu : 0 ≤ u) (huv : u < v)
    (hlt : ∀ s ∈ Ioo u v, integrandT2 γ₁ lam₁ ν_j μ_j s < integrandT1 lam₁ lam₂ ν_j s) :
    (∫ s in u..v, integrandT2 γ₁ lam₁ ν_j μ_j s) < ∫ s in u..v, integrandT1 lam₁ lam₂ ν_j s := by
  rw [integral_integrandT2_eq_primT2 γ₁ lam₁ hν hμ hu (hu.trans huv.le),
    integral_integrandT1_eq_primT1 lam₁ lam₂ hν hu (hu.trans huv.le)]
  have h := lt_of_hasDerivAt_pos huv (fun s hs ↦ (hasDerivAt_primT1 lam₁ lam₂
    (by linarith [hs.1])).sub (hasDerivAt_primT2 γ₁ lam₁ (by linarith [hs.1]) (by linarith [hs.1])))
    (fun s hs ↦ sub_pos.mpr (hlt s hs))
  dsimp only [Pi.sub_apply] at h; linarith

private lemma integral_T1_lt_T2_of_lt {γ₁ lam₁ lam₂ ν_j μ_j u v : ℝ} (hν : 0 < ν_j) (hμ : 0 < μ_j)
    (hu : 0 ≤ u) (huv : u < v)
    (hlt : ∀ s ∈ Ioo u v, integrandT1 lam₁ lam₂ ν_j s < integrandT2 γ₁ lam₁ ν_j μ_j s) :
    (∫ s in u..v, integrandT1 lam₁ lam₂ ν_j s) < ∫ s in u..v, integrandT2 γ₁ lam₁ ν_j μ_j s := by
  rw [integral_integrandT1_eq_primT1 lam₁ lam₂ hν hu (hu.trans huv.le),
    integral_integrandT2_eq_primT2 γ₁ lam₁ hν hμ hu (hu.trans huv.le)]
  have h := lt_of_hasDerivAt_pos huv (fun s hs ↦ (hasDerivAt_primT2 γ₁ lam₁ (by linarith [hs.1])
    (by linarith [hs.1])).sub (hasDerivAt_primT1 lam₁ lam₂ (by linarith [hs.1])))
    (fun s hs ↦ sub_pos.mpr (hlt s hs))
  dsimp only [Pi.sub_apply] at h; linarith

private lemma eq_kkt_ray_of_lagFav_eq {γ₁ lam₁ lam₂ ν_j μ_j a_j b_j p₂_j : ℝ} (hlam₁ : 0 < lam₁)
    (hlam₂ : 0 < lam₂) (ha : 0 ≤ a_j) (hp₂ : 0 ≤ p₂_j)
    (heq : subchannelLagrangianFav γ₁ lam₁ lam₂ ν_j μ_j a_j b_j p₂_j =
      subchannelLagrangianFav γ₁ lam₁ lam₂ ν_j μ_j
        (lam₂ ^ 2 / (lam₁ + lam₂) ^ 2 * (Real.sqrt a_j + Real.sqrt p₂_j) ^ 2) b_j
        ((optBeta lam₁ lam₂) ^ 2 *
          (lam₂ ^ 2 / (lam₁ + lam₂) ^ 2 * (Real.sqrt a_j + Real.sqrt p₂_j) ^ 2))) :
    a_j = lam₂ ^ 2 / (lam₁ + lam₂) ^ 2 * (Real.sqrt a_j + Real.sqrt p₂_j) ^ 2 ∧
      p₂_j = (optBeta lam₁ lam₂) ^ 2 * a_j := by
  set a_tilde := lam₂ ^ 2 / (lam₁ + lam₂) ^ 2 * (Real.sqrt a_j + Real.sqrt p₂_j) ^ 2
  set p₂_tilde := (optBeta lam₁ lam₂) ^ 2 * a_tilde
  have hsum_pos : 0 < lam₁ + lam₂ := add_pos hlam₁ hlam₂
  obtain ⟨_, hcomb, _, _⟩ := cauchy_schwarz_power_penalty hlam₁ hlam₂ ha hp₂
  simp only [subchannelLagrangianFav, gaussianSubchannelCommonRate_def] at heq; rw [hcomb] at heq
  have hdiff : (lam₁ + lam₂) * ((lam₁ * a_j + lam₂ * p₂_j) - (lam₁ * a_tilde + lam₂ * p₂_tilde)) =
      (lam₁ * Real.sqrt a_j - lam₂ * Real.sqrt p₂_j) ^ 2 := by
    dsimp only [p₂_tilde, a_tilde, optBeta]; field_simp [hlam₂.ne', hsum_pos.ne']
    linear_combination (lam₁ * (lam₁ + lam₂) ^ 2) * (Real.sq_sqrt ha).symm +
      (lam₂ * (lam₁ + lam₂) ^ 2) * (Real.sq_sqrt hp₂).symm
  have hlin : lam₁ * Real.sqrt a_j = lam₂ * Real.sqrt p₂_j :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp (by rw [← hdiff, show lam₁ * a_j + lam₂ * p₂_j =
      lam₁ * a_tilde + lam₂ * p₂_tilde by linarith]; ring))
  have hp2_eq : p₂_j = (optBeta lam₁ lam₂) ^ 2 * a_j := by
    have hrt : Real.sqrt p₂_j = optBeta lam₁ lam₂ * Real.sqrt a_j := by
      dsimp only [optBeta]; field_simp [hlam₂.ne']; linarith
    have hsq := congrArg (· ^ 2) hrt
    rwa [Real.sq_sqrt hp₂, mul_pow, Real.sq_sqrt ha] at hsq
  have ha_eq : a_j = a_tilde := by
    dsimp only [a_tilde]
    rw [show Real.sqrt a_j + Real.sqrt p₂_j = (lam₁ + lam₂) / lam₂ * Real.sqrt a_j by
      field_simp [hlam₂.ne']; linarith, mul_pow, Real.sq_sqrt ha]
    field_simp [hlam₂.ne', hsum_pos.ne']
  exact ⟨ha_eq, hp2_eq⟩

private lemma eq_posPart_sub_of_integral_T1_eq {lam₁ lam₂ ν_j c S : ℝ} (hlam₁ : 0 < lam₁)
    (hlam₂ : 0 < lam₂) (hν : 0 < ν_j) (hc : 0 ≤ c) (hS : 0 ≤ S)
    (heq : (∫ s in c..(c + S), integrandT1 lam₁ lam₂ ν_j s) =
      ∫ s in c..(c + posPart (optS1 lam₁ lam₂ ν_j - c)), integrandT1 lam₁ lam₂ ν_j s) :
    S = posPart (optS1 lam₁ lam₂ ν_j - c) := by
  set u := c + S; set u_star := c + posPart (optS1 lam₁ lam₂ ν_j - c)
  have hu_star : 0 ≤ u_star := add_nonneg hc (posPart_nonneg _)
  rw [integral_integrandT1_eq_primT1 lam₁ lam₂ hν hc (add_nonneg hc hS),
    integral_integrandT1_eq_primT1 lam₁ lam₂ hν hc hu_star] at heq
  rcases lt_trichotomy u u_star with hlt | heq' | hgt
  · have hpos : 0 < optS1 lam₁ lam₂ ν_j - c := by
      by_contra hnp
      have : u_star = c := by dsimp only [u_star]; rw [posPart_eq_zero (le_of_not_gt hnp), add_zero]
      linarith
    have hu_eq : u_star = optS1 lam₁ lam₂ ν_j := by
      dsimp only [u_star]; rw [posPart_eq_self hpos.le]; ring
    have := lt_of_hasDerivAt_pos (F := primT1 lam₁ lam₂ ν_j) hlt
      (fun s hs ↦ hasDerivAt_primT1 lam₁ lam₂ (by linarith [hs.1])) fun s hs ↦ by
        rw [integrandT1_eq_factored hlam₁ hlam₂ (by linarith [hs.1])]
        exact mul_pos (by positivity) (div_pos (sub_pos.mpr (hu_eq ▸ hs.2)) (by linarith [hs.1]))
    linarith
  · dsimp only [u, u_star] at heq'; linarith
  · have hs1_le : optS1 lam₁ lam₂ ν_j ≤ u_star := by
      dsimp only [u_star]; linarith [le_posPart (optS1 lam₁ lam₂ ν_j - c)]
    have := gt_of_hasDerivAt_neg (F := primT1 lam₁ lam₂ ν_j) hgt
      (fun s hs ↦ hasDerivAt_primT1 lam₁ lam₂ (by linarith [hs.1])) fun s hs ↦ by
        rw [integrandT1_eq_factored hlam₁ hlam₂ (by linarith [hs.1])]
        exact mul_neg_of_pos_of_neg (by positivity)
          (div_neg_of_neg_of_pos (sub_neg.mpr (hs1_le.trans_lt hs.1)) (by linarith [hs.1]))
    linarith

private lemma eq_optB_of_integral_T2_eq {γ₁ lam₁ lam₂ ν_j μ_j c : ℝ} (hlam₁ : 0 < lam₁)
    (hlam₂ : 0 < lam₂) (hν : 0 < ν_j) (hfav : ν_j < μ_j)
    (hlt : optOmega lam₁ lam₂ < optThreshold γ₁ ν_j μ_j) (hc0 : 0 ≤ c)
    (hcφ : c ≤ optPhi γ₁ lam₁ lam₂ ν_j μ_j)
    (heq : (∫ s in (0 : ℝ)..c, integrandT2 γ₁ lam₁ ν_j μ_j s) =
      ∫ s in (0 : ℝ)..(posPart (min (optS2 γ₁ lam₁ ν_j μ_j) (optPhi γ₁ lam₁ lam₂ ν_j μ_j))),
        integrandT2 γ₁ lam₁ ν_j μ_j s) :
    c = posPart (min (optS2 γ₁ lam₁ ν_j μ_j) (optPhi γ₁ lam₁ lam₂ ν_j μ_j)) := by
  obtain ⟨hγ_pos, _, _⟩ := intersectQuad_factor_and_optPhi_pos hlam₁ hlam₂ hν hfav hlt
  have hμ : 0 < μ_j := hν.trans hfav
  set b_star := posPart (min (optS2 γ₁ lam₁ ν_j μ_j) (optPhi γ₁ lam₁ lam₂ ν_j μ_j))
  have hb_star_nn : 0 ≤ b_star := posPart_nonneg _
  rw [integral_integrandT2_eq_primT2 γ₁ lam₁ hν hμ le_rfl hc0,
    integral_integrandT2_eq_primT2 γ₁ lam₁ hν hμ le_rfl hb_star_nn] at heq
  rcases lt_trichotomy c b_star with hlt' | heq' | hgt
  · have hm_pos : 0 < min (optS2 γ₁ lam₁ ν_j μ_j) (optPhi γ₁ lam₁ lam₂ ν_j μ_j) := by
      by_contra hnp; have : b_star = 0 := posPart_eq_zero (le_of_not_gt hnp); linarith
    have hb_eq : b_star = min (optS2 γ₁ lam₁ ν_j μ_j) (optPhi γ₁ lam₁ lam₂ ν_j μ_j) :=
      posPart_eq_self hm_pos.le
    have := lt_of_hasDerivAt_pos (F := primT2 γ₁ lam₁ ν_j μ_j) hlt'
      (fun s hs ↦ hasDerivAt_primT2 γ₁ lam₁ (by linarith [hs.1]) (by linarith [hs.1])) fun s hs ↦ by
        obtain ⟨hpos_fac, hfac⟩ :=
          integrandT2_eq_factored hγ_pos.le hlam₁ hν hfav (hc0.trans hs.1.le)
        rw [hfac]; exact div_pos (mul_pos (mul_pos hlam₁ hpos_fac)
          (sub_pos.mpr (hs.2.trans_le (hb_eq ▸ min_le_left _ _))))
          (mul_pos (by linarith [hs.1]) (by linarith [hs.1]))
    linarith
  · exact heq'
  · have hs2_le_b : optS2 γ₁ lam₁ ν_j μ_j ≤ b_star := by
      have hlt_φ : min (optS2 γ₁ lam₁ ν_j μ_j) (optPhi γ₁ lam₁ lam₂ ν_j μ_j) <
          optPhi γ₁ lam₁ lam₂ ν_j μ_j := lt_of_le_of_lt (le_posPart _) (hgt.trans_le hcφ)
      have hle_φ : optS2 γ₁ lam₁ ν_j μ_j ≤ optPhi γ₁ lam₁ lam₂ ν_j μ_j := by
        by_contra hgt'; rw [min_eq_right (le_of_not_ge hgt')] at hlt_φ; exact lt_irrefl _ hlt_φ
      exact (min_eq_left hle_φ : min (optS2 γ₁ lam₁ ν_j μ_j) (optPhi γ₁ lam₁ lam₂ ν_j μ_j) =
        optS2 γ₁ lam₁ ν_j μ_j) ▸ le_posPart _
    have := gt_of_hasDerivAt_neg (F := primT2 γ₁ lam₁ ν_j μ_j) hgt
      (fun s hs ↦ hasDerivAt_primT2 γ₁ lam₁ (by linarith [hs.1]) (by linarith [hs.1])) fun s hs ↦ by
        obtain ⟨hpos_fac, hfac⟩ :=
          integrandT2_eq_factored hγ_pos.le hlam₁ hν hfav (hb_star_nn.trans hs.1.le)
        rw [hfac]; exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hlam₁ hpos_fac)
          (sub_neg.mpr (hs2_le_b.trans_lt hs.1)))
          (mul_pos (by linarith [hs.1]) (by linarith [hs.1]))
    linarith

private lemma eq_opt_of_lagUnfav_eq {L : ℕ} {γ₁ lam₁ lam₂ : ℝ} {ν μ : Fin L → ℝ} {j : Fin L}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hν : 0 < ν j) (hunfav : j ∈ gaussianUnfavSet ν μ)
    {a_j p₂_j : ℝ} (ha : 0 ≤ a_j) (hp₂ : 0 ≤ p₂_j)
    (heq : subchannelLagrangianUnfav lam₁ lam₂ (ν j) a_j p₂_j =
      subchannelLagrangianUnfav lam₁ lam₂ (ν j) (optPowerAlloc γ₁ lam₁ lam₂ ν μ j).1
        (optPowerAlloc γ₁ lam₁ lam₂ ν μ j).2.2) :
    a_j = (optPowerAlloc γ₁ lam₁ lam₂ ν μ j).1 ∧ p₂_j = (optPowerAlloc γ₁ lam₁ lam₂ ν μ j).2.2 := by
  set a_tilde := lam₂ ^ 2 / (lam₁ + lam₂) ^ 2 * (Real.sqrt a_j + Real.sqrt p₂_j) ^ 2
  have hray := subchannelLagrangianFav_le_kkt_ray γ₁ hlam₁ hlam₂ (ν j) (μ j) ha 0 hp₂
  simp only [subchannelLagrangianFav_zero_b] at hray
  have hle_opt := subchannelLagrangianUnfav_le_opt (γ₁ := γ₁) hlam₁ hlam₂ hν hunfav
    (by positivity : 0 ≤ a_tilde) (by positivity : 0 ≤ (optBeta lam₁ lam₂) ^ 2 * a_tilde)
  have hray_eq : subchannelLagrangianFav γ₁ lam₁ lam₂ (ν j) (μ j) a_j 0 p₂_j =
      subchannelLagrangianFav γ₁ lam₁ lam₂ (ν j) (μ j) a_tilde 0
        ((optBeta lam₁ lam₂) ^ 2 * a_tilde) := by
    simp only [subchannelLagrangianFav_zero_b]; linarith
  obtain ⟨_, hp2_eq⟩ := eq_kkt_ray_of_lagFav_eq hlam₁ hlam₂ ha hp₂ hray_eq
  have h1 := subchannelLagrangianUnfav_eq_integral hlam₁ hlam₂ hν ha
  have hsum_pos := add_pos hlam₁ hlam₂
  have hp2_star := optSubchannelAlloc_kkt_ratio γ₁ lam₁ hlam₂.ne' (ν j) (μ j)
  have h2 := subchannelLagrangianUnfav_eq_integral hlam₁ hlam₂ hν
    (optSubchannelAlloc_nonneg γ₁ lam₁ lam₂ (ν j) (μ j)).1
  rw [← hp2_star] at h2
  have hstar_S : (optPowerAlloc γ₁ lam₁ lam₂ ν μ j).1 * (1 + optBeta lam₁ lam₂) ^ 2 =
      posPart (optS1 lam₁ lam₂ (ν j)) := by
    rw [optPowerAlloc_unfav hunfav, optBeta]; dsimp only; field_simp [hlam₂.ne', hsum_pos.ne']; ring
  dsimp only [optPowerAlloc] at hstar_S heq ⊢; rw [hstar_S] at h2; rw [hp2_eq] at heq
  have hS_eq := eq_posPart_sub_of_integral_T1_eq hlam₁ hlam₂ hν le_rfl
    (by positivity : 0 ≤ a_j * (1 + optBeta lam₁ lam₂) ^ 2)
    (by simpa using h1.symm.trans (heq.trans h2))
  simp only [sub_zero] at hS_eq
  have h1b : 0 < 1 + optBeta lam₁ lam₂ := by dsimp only [optBeta]; positivity
  have ha_f : a_j = (optSubchannelAlloc γ₁ lam₁ lam₂ (ν j) (μ j)).1 :=
    mul_right_cancel₀ (pow_ne_zero 2 h1b.ne') (hS_eq.trans hstar_S.symm)
  exact ⟨ha_f, hp2_eq.trans (by rw [ha_f, ← hp2_star])⟩

private lemma eq_opt_of_lagFav_eq_of_ge {L : ℕ} {γ₁ lam₁ lam₂ : ℝ} {ν μ : Fin L → ℝ} {j : Fin L}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hν : 0 < ν j) (hfav : j ∈ gaussianFavSet ν μ)
    (hge : optThreshold γ₁ (ν j) (μ j) ≤ optOmega lam₁ lam₂) {a_j b_j p₂_j : ℝ} (ha : 0 ≤ a_j)
    (hb : 0 ≤ b_j) (hp₂ : 0 ≤ p₂_j)
    (heq : subchannelLagrangianFav γ₁ lam₁ lam₂ (ν j) (μ j) a_j b_j p₂_j =
      subchannelLagrangianFav γ₁ lam₁ lam₂ (ν j) (μ j) (optPowerAlloc γ₁ lam₁ lam₂ ν μ j).1
        (optPowerAlloc γ₁ lam₁ lam₂ ν μ j).2.1 (optPowerAlloc γ₁ lam₁ lam₂ ν μ j).2.2) :
    a_j = (optPowerAlloc γ₁ lam₁ lam₂ ν μ j).1 ∧ b_j = (optPowerAlloc γ₁ lam₁ lam₂ ν μ j).2.1 ∧
      p₂_j = (optPowerAlloc γ₁ lam₁ lam₂ ν μ j).2.2 := by
  have hμ : 0 < μ j := hν.trans (mem_gaussianFavSet.mp hfav)
  set a_tilde := lam₂ ^ 2 / (lam₁ + lam₂) ^ 2 * (Real.sqrt a_j + Real.sqrt p₂_j) ^ 2
  set S := a_j * (1 + optBeta lam₁ lam₂) ^ 2; have hS_nn : 0 ≤ S := by positivity
  have hray := subchannelLagrangianFav_le_kkt_ray γ₁ hlam₁ hlam₂ (ν j) (μ j) ha b_j hp₂
  dsimp only at hray
  have hle_opt := subchannelLagrangianFav_le_opt_of_ge (γ₁ := γ₁) hlam₁ hlam₂ hν hfav hge
    (by positivity : 0 ≤ a_tilde) hb (by positivity : 0 ≤ (optBeta lam₁ lam₂) ^ 2 * a_tilde)
  obtain ⟨_, hp2_eq⟩ := eq_kkt_ray_of_lagFav_eq hlam₁ hlam₂ ha hp₂ (by linarith)
  have hint1 := subchannelLagrangianFav_eq_integral γ₁ hlam₁ hlam₂ hν hμ ha hb
  have ht2_le := integral_integrandT2_le_integrandT1_of_pointwise hν hμ le_rfl hb fun s hs ↦
    integrandT2_le_integrandT1_of_ge hlam₁ hlam₂ hν hμ hge hs.1
  have hadd_t1 := integral_T1_add lam₁ lam₂ hν le_rfl hb (add_nonneg hb hS_nn)
  have hmax := integral_integrandT1_le_posPart_sub hlam₁ hlam₂ hν le_rfl (add_nonneg hb hS_nn)
  simp only [zero_add, sub_zero] at hmax
  have hsum_pos := add_pos hlam₁ hlam₂; have hopt_eq := optPowerAlloc_fav_ge (γ₁ := γ₁) hfav hge
  have hp2_star := optSubchannelAlloc_kkt_ratio γ₁ lam₁ hlam₂.ne' (ν j) (μ j)
  have hb_star : (optPowerAlloc γ₁ lam₁ lam₂ ν μ j).2.1 = 0 := by rw [hopt_eq]
  have hstar_S : (optPowerAlloc γ₁ lam₁ lam₂ ν μ j).1 * (1 + optBeta lam₁ lam₂) ^ 2 =
      posPart (optS1 lam₁ lam₂ (ν j)) := by
    rw [hopt_eq, optBeta]; dsimp only; field_simp [hlam₂.ne', hsum_pos.ne']; ring
  have hint_opt := subchannelLagrangianFav_eq_integral γ₁ hlam₁ hlam₂ hν hμ
    (optSubchannelAlloc_nonneg γ₁ lam₁ lam₂ (ν j) (μ j)).1 (le_rfl : (0 : ℝ) ≤ 0)
  dsimp only [optPowerAlloc] at hb_star hstar_S heq ⊢
  rw [← hp2_star, hstar_S, zero_add, intervalIntegral.integral_same, add_zero] at hint_opt
  nth_rw 1 [← hb_star] at hint_opt; rw [hp2_eq] at heq
  have hb0 : b_j = 0 := by
    by_contra hne
    have hlt_int := integral_T2_lt_T1_of_lt hν hμ le_rfl (lt_of_le_of_ne hb (Ne.symm hne))
      fun s hs ↦ by
        have hω := optOmega_pos hlam₁ hlam₂; have hlog2 := Real.log_pos one_lt_two
        have hC : 0 ≤ μ j * ν j - (γ₁ * (μ j - ν j) - μ j) / optOmega lam₁ lam₂ := by
          rw [sub_nonneg, div_le_iff₀ hω]; linarith [(div_le_iff₀ (mul_pos hμ hν)).mp hge]
        have hQ : 0 < intersectQuad γ₁ lam₁ lam₂ (ν j) (μ j) s := by
          dsimp only [intersectQuad]
          linarith [sq_nonneg s, mul_pos (by positivity : 0 < μ j + ν j + (optOmega lam₁ lam₂)⁻¹)
            hs.1]
        rw [← sub_pos, integrandT1_sub_integrandT2_eq γ₁ hlam₁ hlam₂ (by linarith [hs.1])
          (by linarith [hs.1])]
        exact div_pos (mul_pos hω hQ)
          (mul_pos (mul_pos (mul_pos two_pos hlog2) (by linarith [hs.1])) (by linarith [hs.1]))
    linarith
  have hS_eq := eq_posPart_sub_of_integral_T1_eq hlam₁ hlam₂ hν le_rfl (add_nonneg hb hS_nn)
    (by simpa [zero_add, sub_zero] using (by linarith :
      (∫ s in (0 : ℝ)..(b_j + S), integrandT1 lam₁ lam₂ (ν j) s) =
        ∫ s in (0 : ℝ)..(posPart (optS1 lam₁ lam₂ (ν j))), integrandT1 lam₁ lam₂ (ν j) s))
  simp only [hb0, zero_add, sub_zero] at hS_eq
  have h1b : 0 < 1 + optBeta lam₁ lam₂ := by dsimp only [optBeta]; positivity
  have ha_f : a_j = (optSubchannelAlloc γ₁ lam₁ lam₂ (ν j) (μ j)).1 :=
    mul_right_cancel₀ (pow_ne_zero 2 h1b.ne') (hS_eq.trans hstar_S.symm)
  exact ⟨ha_f, hb0.trans hb_star.symm, hp2_eq.trans (by rw [ha_f, ← hp2_star])⟩

private lemma eq_opt_of_lagFav_eq_of_lt {L : ℕ} {γ₁ lam₁ lam₂ : ℝ} {ν μ : Fin L → ℝ} {j : Fin L}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hν : 0 < ν j) (hfav : j ∈ gaussianFavSet ν μ)
    (hlt : optOmega lam₁ lam₂ < optThreshold γ₁ (ν j) (μ j)) {a_j b_j p₂_j : ℝ} (ha : 0 ≤ a_j)
    (hb : 0 ≤ b_j) (hp₂ : 0 ≤ p₂_j)
    (heq : subchannelLagrangianFav γ₁ lam₁ lam₂ (ν j) (μ j) a_j b_j p₂_j =
      subchannelLagrangianFav γ₁ lam₁ lam₂ (ν j) (μ j) (optPowerAlloc γ₁ lam₁ lam₂ ν μ j).1
        (optPowerAlloc γ₁ lam₁ lam₂ ν μ j).2.1 (optPowerAlloc γ₁ lam₁ lam₂ ν μ j).2.2) :
    a_j = (optPowerAlloc γ₁ lam₁ lam₂ ν μ j).1 ∧ b_j = (optPowerAlloc γ₁ lam₁ lam₂ ν μ j).2.1 ∧
      p₂_j = (optPowerAlloc γ₁ lam₁ lam₂ ν μ j).2.2 := by
  have hfav' : ν j < μ j := mem_gaussianFavSet.mp hfav; have hμ : 0 < μ j := hν.trans hfav'
  obtain ⟨_, hφ_pos, hfac⟩ := intersectQuad_factor_and_optPhi_pos hlam₁ hlam₂ hν hfav' hlt
  set φ := optPhi γ₁ lam₁ lam₂ (ν j) (μ j)
  set a_tilde := lam₂ ^ 2 / (lam₁ + lam₂) ^ 2 * (Real.sqrt a_j + Real.sqrt p₂_j) ^ 2
  set S := a_j * (1 + optBeta lam₁ lam₂) ^ 2; have hS : 0 ≤ S := by positivity
  have hray := subchannelLagrangianFav_le_kkt_ray γ₁ hlam₁ hlam₂ (ν j) (μ j) ha b_j hp₂
  dsimp only at hray
  have hle_opt := subchannelLagrangianFav_le_opt_of_lt (γ₁ := γ₁) hlam₁ hlam₂ hν hfav hlt
    (by positivity : 0 ≤ a_tilde) hb (by positivity : 0 ≤ (optBeta lam₁ lam₂) ^ 2 * a_tilde)
  obtain ⟨_, hp2_eq⟩ := eq_kkt_ray_of_lagFav_eq hlam₁ hlam₂ ha hp₂ (by linarith)
  have hint1 := subchannelLagrangianFav_eq_integral γ₁ hlam₁ hlam₂ hν hμ ha hb
  set b_star := posPart (min (optS2 γ₁ lam₁ (ν j) (μ j)) φ)
  set S_star := posPart (optS1 lam₁ lam₂ (ν j) - φ)
  have hsum_pos := add_pos hlam₁ hlam₂; have hopt_eq := optPowerAlloc_fav_lt hfav hlt
  have hstar_nn := optSubchannelAlloc_nonneg γ₁ lam₁ lam₂ (ν j) (μ j)
  have hp2_star := optSubchannelAlloc_kkt_ratio γ₁ lam₁ hlam₂.ne' (ν j) (μ j)
  have hb_star_eq : (optPowerAlloc γ₁ lam₁ lam₂ ν μ j).2.1 = b_star := by rw [hopt_eq]
  have hstar_S : (optPowerAlloc γ₁ lam₁ lam₂ ν μ j).1 * (1 + optBeta lam₁ lam₂) ^ 2 = S_star := by
    rw [hopt_eq, optBeta]; dsimp only [S_star, φ]; field_simp [hlam₂.ne', hsum_pos.ne']; ring
  have hint_opt := subchannelLagrangianFav_eq_integral γ₁ hlam₁ hlam₂ hν hμ hstar_nn.1 hstar_nn.2.1
  dsimp only [optPowerAlloc] at hb_star_eq hstar_S heq ⊢
  rw [← hp2_star, hstar_S, hb_star_eq] at hint_opt; rw [hp2_eq, hb_star_eq] at heq
  have ht1_shift : (∫ s in b_star..(b_star + S_star), integrandT1 lam₁ lam₂ (ν j) s) =
      ∫ s in φ..(φ + S_star), integrandT1 lam₁ lam₂ (ν j) s := by
    rcases le_or_gt (optS1 lam₁ lam₂ (ν j)) φ with hs1_le | hs1_gt
    · rw [show S_star = 0 from posPart_eq_zero (sub_nonpos.mpr hs1_le), add_zero, add_zero,
        intervalIntegral.integral_same, intervalIntegral.integral_same]
    · have hs2_ge : φ ≤ optS2 γ₁ lam₁ (ν j) (μ j) := by
        by_contra hlt2; exact not_lt_of_ge hs1_gt.le
          ((optS1_lt_optPhi_iff_optS2_lt_optPhi hlam₁ hlam₂ hν hfav' hlt).mpr (lt_of_not_ge hlt2))
      dsimp only [b_star]; rw [min_eq_right hs2_ge, posPart_eq_self hφ_pos.le]
  have htot_eq : (∫ s in b_j..(b_j + S), integrandT1 lam₁ lam₂ (ν j) s) +
      (∫ s in (0 : ℝ)..b_j, integrandT2 γ₁ lam₁ (ν j) (μ j) s) =
      (∫ s in φ..(φ + S_star), integrandT1 lam₁ lam₂ (ν j) s) +
        (∫ s in (0 : ℝ)..b_star, integrandT2 γ₁ lam₁ (ν j) (μ j) s) := by linarith
  have hb_and_S : b_j = b_star ∧ S = S_star := by
    rcases le_or_gt b_j φ with hbφ | hφb
    · set c := min (b_j + S) φ
      have hbc : b_j ≤ c := le_min (le_add_of_nonneg_right hS) hbφ
      have hc0 : 0 ≤ c := hb.trans hbc; have hcφ : c ≤ φ := min_le_right _ _
      have ht1_c_u := (integral_T1_add lam₁ lam₂ hν hb hc0 (add_nonneg hb hS)).symm
      have ht1_le_t2 := integral_integrandT1_le_integrandT2_of_pointwise hν hμ hb hbc fun s hs ↦
        (hs.2.trans hcφ).eq_or_lt.elim
          (fun h ↦ h ▸ (integrandT1_optPhi_eq_integrandT2 hlam₁ hlam₂ hν hfav' hlt).le)
          (fun h ↦ (integrandT1_lt_integrandT2_of_lt_optPhi hlam₁ hlam₂ hν hfav' hlt
            (hb.trans hs.1) h).le)
      have ht2_add := integral_T2_add γ₁ lam₁ hν hμ le_rfl hb hc0
      have ht2_max := integral_integrandT2_le_optB hlam₁ hlam₂ hν hfav' hlt hc0 hcφ
      have ht1_rem : (∫ s in c..(b_j + S), integrandT1 lam₁ lam₂ (ν j) s) ≤
          ∫ s in φ..(φ + S_star), integrandT1 lam₁ lam₂ (ν j) s := by
        rcases le_total (b_j + S) φ with huφ | hφu
        · rw [show c = b_j + S from min_eq_left huφ, intervalIntegral.integral_same]
          simpa [add_zero] using integral_integrandT1_le_posPart_sub hlam₁ hlam₂ hν hφ_pos.le le_rfl
        · rw [show c = φ from min_eq_right hφu, show b_j + S = φ + (b_j + S - φ) by ring]
          exact integral_integrandT1_le_posPart_sub hlam₁ hlam₂ hν hφ_pos.le (sub_nonneg.mpr hφu)
      have hbc_eq : b_j = c := hbc.eq_or_lt.elim id fun hlt_bc ↦ absurd
        (integral_T1_lt_T2_of_lt hν hμ hb hlt_bc fun s hs ↦
          integrandT1_lt_integrandT2_of_lt_optPhi hlam₁ hlam₂ hν hfav' hlt (hb.trans hs.1.le)
            (hs.2.trans_le hcφ)) (by linarith)
      have hc_eq := eq_optB_of_integral_T2_eq hlam₁ hlam₂ hν hfav' hlt hc0 hcφ (by linarith)
      refine ⟨hbc_eq.trans hc_eq, ?_⟩
      rcases le_total (b_j + S) φ with huφ | hφu
      · have hS0 : S = 0 := by have : c = b_j + S := min_eq_left huφ; linarith
        refine hS0.trans (eq_posPart_sub_of_integral_T1_eq hlam₁ hlam₂ hν hφ_pos.le le_rfl ?_)
        have hrem_eq : (∫ s in c..(b_j + S), integrandT1 lam₁ lam₂ (ν j) s) =
            ∫ s in φ..(φ + S_star), integrandT1 lam₁ lam₂ (ν j) s := by linarith
        rw [show c = b_j + S from min_eq_left huφ, intervalIntegral.integral_same] at hrem_eq
        simpa [add_zero] using hrem_eq
      · have hc_φ : c = φ := min_eq_right hφu
        have hrem_eq : (∫ s in c..(b_j + S), integrandT1 lam₁ lam₂ (ν j) s) =
            ∫ s in φ..(φ + S_star), integrandT1 lam₁ lam₂ (ν j) s := by linarith
        rw [hbc_eq, hc_φ] at hrem_eq
        exact eq_posPart_sub_of_integral_T1_eq hlam₁ hlam₂ hν hφ_pos.le hS hrem_eq
    · exfalso
      have ht2_split := (integral_T2_add γ₁ lam₁ hν hμ le_rfl hφ_pos.le hb).symm
      have ht2_lt_t1 := integral_T2_lt_T1_of_lt hν hμ hφ_pos.le hφb fun s hs ↦ by
        have hω := optOmega_pos hlam₁ hlam₂; have hlog2 := Real.log_pos one_lt_two
        rw [← sub_pos, integrandT1_sub_integrandT2_eq γ₁ hlam₁ hlam₂ (by linarith [hs.1])
          (by linarith [hs.1]), hfac]
        exact div_pos (mul_pos hω (mul_pos (sub_pos.mpr hs.1)
          (by have := inv_pos.mpr hω; linarith [hs.1])))
          (mul_pos (mul_pos (mul_pos two_pos hlog2) (by linarith [hs.1])) (by linarith [hs.1]))
      have ht1_add := integral_T1_add lam₁ lam₂ hν hφ_pos.le hb (add_nonneg hb hS)
      have ht1_max : (∫ s in φ..(b_j + S), integrandT1 lam₁ lam₂ (ν j) s) ≤
          ∫ s in φ..(φ + S_star), integrandT1 lam₁ lam₂ (ν j) s := by
        rw [show b_j + S = φ + (b_j + S - φ) by ring]
        exact integral_integrandT1_le_posPart_sub hlam₁ hlam₂ hν hφ_pos.le (by linarith)
      have ht2_max := integral_integrandT2_le_optB hlam₁ hlam₂ hν hfav' hlt hφ_pos.le le_rfl
      linarith
  have h1b : 0 < 1 + optBeta lam₁ lam₂ := by dsimp only [optBeta]; positivity
  have ha_f : a_j = (optSubchannelAlloc γ₁ lam₁ lam₂ (ν j) (μ j)).1 :=
    mul_right_cancel₀ (pow_ne_zero 2 h1b.ne') (hb_and_S.2.trans hstar_S.symm)
  exact ⟨ha_f, hb_and_S.1.trans hb_star_eq.symm, hp2_eq.trans (by rw [ha_f, ← hp2_star])⟩

/-- **Strict Uniqueness of the Lagrangian Maximizer (Appendix D)**: for positive multipliers
`λ₁, λ₂ > 0` and `ν_j > 0`, `optPowerAlloc γ₁ lam₁ lam₂ ν μ` is the unique nonnegative power
allocation (with `b_j = 0` on `j ∈ Aᶜ`) maximizing `totalLagrangian`. -/
theorem eq_optPowerAlloc_of_totalLagrangian_eq {L : ℕ} {γ₁ lam₁ lam₂ : ℝ} {ν μ : Fin L → ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hν : ∀ j, 0 < ν j) {p : Fin L → ℝ × ℝ × ℝ}
    (hp : ∀ j, 0 ≤ (p j).1 ∧ 0 ≤ (p j).2.1 ∧ 0 ≤ (p j).2.2)
    (hb_unfav : ∀ j ∈ gaussianUnfavSet ν μ, (p j).2.1 = 0)
    (heq : totalLagrangian γ₁ lam₁ lam₂ ν μ p =
      totalLagrangian γ₁ lam₁ lam₂ ν μ (optPowerAlloc γ₁ lam₁ lam₂ ν μ)) :
    p = optPowerAlloc γ₁ lam₁ lam₂ ν μ := by
  have hfav_le : ∀ j ∈ gaussianFavSet ν μ,
      subchannelLagrangianFav γ₁ lam₁ lam₂ (ν j) (μ j) (p j).1 (p j).2.1 (p j).2.2 ≤
        subchannelLagrangianFav γ₁ lam₁ lam₂ (ν j) (μ j) (optPowerAlloc γ₁ lam₁ lam₂ ν μ j).1
          (optPowerAlloc γ₁ lam₁ lam₂ ν μ j).2.1 (optPowerAlloc γ₁ lam₁ lam₂ ν μ j).2.2 :=
    fun j hj ↦ subchannelLagrangianFav_le_opt hlam₁ hlam₂ (hν j) hj (hp j).1 (hp j).2.1 (hp j).2.2
  have hunfav_le : ∀ j ∈ gaussianUnfavSet ν μ,
      subchannelLagrangianUnfav lam₁ lam₂ (ν j) (p j).1 (p j).2.2 ≤
        subchannelLagrangianUnfav lam₁ lam₂ (ν j) (optPowerAlloc γ₁ lam₁ lam₂ ν μ j).1
          (optPowerAlloc γ₁ lam₁ lam₂ ν μ j).2.2 :=
    fun j hj ↦ subchannelLagrangianUnfav_le_opt hlam₁ hlam₂ (hν j) hj (hp j).1 (hp j).2.2
  have h1 := Finset.sum_le_sum hfav_le; have h2 := Finset.sum_le_sum hunfav_le
  rw [totalLagrangian, totalLagrangian] at heq
  have hfav_eq := (Finset.sum_eq_sum_iff_of_le hfav_le).mp (by linarith)
  have hunfav_eq := (Finset.sum_eq_sum_iff_of_le hunfav_le).mp (by linarith)
  funext j
  by_cases hj : j ∈ gaussianFavSet ν μ
  · obtain ⟨ha, hb, hp2⟩ := (lt_or_ge (optOmega lam₁ lam₂) (optThreshold γ₁ (ν j) (μ j))).elim
      (fun hlt ↦ eq_opt_of_lagFav_eq_of_lt hlam₁ hlam₂ (hν j) hj hlt
        (hp j).1 (hp j).2.1 (hp j).2.2 (hfav_eq j hj))
      (fun hge ↦ eq_opt_of_lagFav_eq_of_ge hlam₁ hlam₂ (hν j) hj hge
        (hp j).1 (hp j).2.1 (hp j).2.2 (hfav_eq j hj))
    exact Prod.ext ha (Prod.ext hb hp2)
  · have hun : j ∈ gaussianUnfavSet ν μ := by
      rw [mem_gaussianUnfavSet]; exact le_of_not_gt (by simpa [mem_gaussianFavSet] using hj)
    obtain ⟨ha, hp2⟩ := eq_opt_of_lagUnfav_eq hlam₁ hlam₂ (hν j) hun (hp j).1 (hp j).2.2
      (hunfav_eq j hun)
    exact Prod.ext ha (Prod.ext (by rw [hb_unfav j hun, optPowerAlloc_unfav hun]) hp2)

/-- **Theorem 4 Uniqueness**: under the hypotheses of
`theorem4_optimal_power_allocation`, `optPowerAlloc γ₁ lam₁ lam₂ ν μ` is the unique power
allocation in `gaussianPowerSet ν μ P₁ P₂` maximizing the weighted sum rate
`totalCommonRate ν μ p + γ₁ * totalConfRate ν μ p`. -/
theorem theorem4_optimal_power_allocation_unique {L : ℕ} {γ₁ lam₁ lam₂ P₁ P₂ : ℝ} {ν μ : Fin L → ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hν : ∀ j, 0 < ν j)
    (hP₁ : ∑ j : Fin L,
      ((optPowerAlloc γ₁ lam₁ lam₂ ν μ j).1 + (optPowerAlloc γ₁ lam₁ lam₂ ν μ j).2.1) = P₁)
    (hP₂ : ∑ j : Fin L, (optPowerAlloc γ₁ lam₁ lam₂ ν μ j).2.2 = P₂)
    {p : Fin L → ℝ × ℝ × ℝ} (hp : p ∈ gaussianPowerSet ν μ P₁ P₂)
    (heq : totalCommonRate ν μ p + γ₁ * totalConfRate ν μ p =
      totalCommonRate ν μ (optPowerAlloc γ₁ lam₁ lam₂ ν μ) +
        γ₁ * totalConfRate ν μ (optPowerAlloc γ₁ lam₁ lam₂ ν μ)) :
    p = optPowerAlloc γ₁ lam₁ lam₂ ν μ := by
  have hp_star := optPowerAlloc_mem_gaussianPowerSet hP₁.le hP₂.le
  have hlag_p := totalLagrangian_eq_rates_sub_power γ₁ lam₁ lam₂ ν μ hp.2.1
  have hlag_star := totalLagrangian_eq_rates_sub_power γ₁ lam₁ lam₂ ν μ hp_star.2.1
  have hlag_le := totalLagrangian_le_optPowerAlloc (γ₁ := γ₁) (ν := ν) (μ := μ) hlam₁ hlam₂ hν hp.1
  have hpen1 := mul_le_mul_of_nonneg_left hp.2.2.1 hlam₁.le
  have hpen2 := mul_le_mul_of_nonneg_left hp.2.2.2 hlam₂.le
  rw [hP₁, hP₂] at hlag_star
  exact eq_optPowerAlloc_of_totalLagrangian_eq hlam₁ hlam₂ hν hp.1 hp.2.1 (by linarith)

/-- **Non-vacuity witness for Theorem 4**: on a concrete 2-subchannel parallel Gaussian CMAC
(`ν = ![1, 5]`, `μ = ![5, 1]`, `γ₁ = 4`, `λ₁ = λ₂ = (100 ln 2)⁻¹`), all hypotheses of
`theorem4_optimal_power_allocation` hold with strictly positive power budgets `P₁, P₂ > 0`,
strictly positive common/confidential powers on the favorable subchannel `0`, and strictly positive
common power on the unfavorable subchannel `1`. -/
theorem exists_theorem4_nonvacuous_witness :
    let ν : Fin 2 → ℝ := ![1, 5]
    let μ : Fin 2 → ℝ := ![5, 1]
    let γ₁ : ℝ := 4
    let lam : ℝ := (100 * Real.log 2)⁻¹
    let p_star := optPowerAlloc γ₁ lam lam ν μ
    let P₁ := ∑ j : Fin 2, ((p_star j).1 + (p_star j).2.1)
    let P₂ := ∑ j : Fin 2, (p_star j).2.2
    0 < lam ∧ (∀ j, 0 < ν j) ∧ 0 < P₁ ∧ 0 < P₂ ∧
      0 < (p_star 0).1 ∧ 0 < (p_star 0).2.1 ∧ 0 < (p_star 0).2.2 ∧
      0 < (p_star 1).1 ∧ (p_star 1).2.1 = 0 ∧ 0 < (p_star 1).2.2 ∧
      (p_star ∈ gaussianPowerSet ν μ P₁ P₂ ∧
        (totalCommonRate ν μ p_star, totalConfRate ν μ p_star) ∈
          gaussianSecrecyCapacityRegion ν μ P₁ P₂ ∧
        ∀ R ∈ gaussianSecrecyCapacityRegion ν μ P₁ P₂,
          R.1 + γ₁ * R.2 ≤ totalCommonRate ν μ p_star + γ₁ * totalConfRate ν μ p_star) := by
  intro ν μ γ₁ lam p_star P₁ P₂
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlam : 0 < lam := by dsimp only [lam]; positivity
  have hν : ∀ j : Fin 2, 0 < ν j := fun j ↦ by fin_cases j <;> norm_num [ν]
  have h0_fav : (0 : Fin 2) ∈ gaussianFavSet ν μ := by simp [ν, μ]
  have h1_unfav : (1 : Fin 2) ∈ gaussianUnfavSet ν μ := by simp [ν, μ]
  have hω : optOmega lam lam = (100 : ℝ)⁻¹ := by
    dsimp only [optOmega, lam]; field_simp [hlog2.ne']; ring
  have hlt : optOmega lam lam < optThreshold γ₁ (ν 0) (μ 0) := by
    rw [hω]; simp [optThreshold, γ₁, ν, μ]; norm_num
  have hs1_0 : optS1 lam lam (ν 0) = 99 := by
    simp only [optS1, lam, ν, Matrix.cons_val_zero]; field_simp [hlog2.ne']; ring
  have hs1_1 : optS1 lam lam (ν 1) = 95 := by
    simp only [optS1, lam, ν, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp [hlog2.ne']; ring
  have hφ_pos : 0 < optPhi γ₁ lam lam (ν 0) (μ 0) :=
    (intersectQuad_factor_and_optPhi_pos hlam hlam (hν 0) (by norm_num [ν, μ]) hlt).2.1
  have hφ_lt : optPhi γ₁ lam lam (ν 0) (μ 0) < 10 := by
    rw [show optPhi γ₁ lam lam (ν 0) (μ 0) = -(2⁻¹ * 106) + 2⁻¹ * Real.sqrt 15616 by
      simp only [optPhi, hω, γ₁, ν, μ, Matrix.cons_val_zero]; ring_nf]
    linarith [(Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (15616 : ℝ) < 126 ^ 2)]
  have hs2_gt : 10 < optS2 γ₁ lam (ν 0) (μ 0) := by
    rw [show optS2 γ₁ lam (ν 0) (μ 0) = 2⁻¹ * (Real.sqrt 3216 - 6) by
      simp only [optS2, lam, γ₁, ν, μ, Matrix.cons_val_zero]
      rw [show (5 + 1 : ℝ) = 6 by norm_num,
        show (5 - 1 : ℝ) * (5 - 1 + 2 * 4 / ((100 * Real.log 2)⁻¹ * Real.log 2)) = 3216 by
          field_simp [hlog2.ne']; ring]]
    linarith [(Real.lt_sqrt (by norm_num)).mpr (by norm_num : (26 : ℝ) ^ 2 < 3216)]
  have hcoef : lam ^ 2 / (lam + lam) ^ 2 = (4 : ℝ)⁻¹ := by field_simp [hlam.ne']; ring
  have hp0 : p_star 0 = (4⁻¹ * (99 - optPhi γ₁ lam lam (ν 0) (μ 0)),
      optPhi γ₁ lam lam (ν 0) (μ 0), 4⁻¹ * (99 - optPhi γ₁ lam lam (ν 0) (μ 0))) := by
    have heq := optPowerAlloc_fav_lt (γ₁ := γ₁) (lam₁ := lam) (lam₂ := lam) h0_fav hlt
    rw [hs1_0, posPart_eq_self (by linarith), min_eq_right (by linarith),
      posPart_eq_self hφ_pos.le] at heq
    simpa [p_star, hcoef] using heq
  have hp1 : p_star 1 = (4⁻¹ * 95, 0, 4⁻¹ * 95) := by
    have heq := optPowerAlloc_unfav (γ₁ := γ₁) (lam₁ := lam) (lam₂ := lam) h1_unfav
    rw [hs1_1, posPart_eq_self (by norm_num), hcoef] at heq; simpa [p_star] using heq
  have ha0 : 0 < (p_star 0).1 := by rw [hp0]; dsimp only; linarith
  have hb0 : 0 < (p_star 0).2.1 := by rw [hp0]; exact hφ_pos
  have hp20 : 0 < (p_star 0).2.2 := by rw [hp0]; dsimp only; linarith
  have ha1 : 0 < (p_star 1).1 := by rw [hp1]; norm_num
  have hb1 : (p_star 1).2.1 = 0 := by rw [hp1]
  have hp21 : 0 < (p_star 1).2.2 := by rw [hp1]; norm_num
  exact ⟨hlam, hν, by dsimp only [P₁]; rw [Fin.sum_univ_two]; linarith,
    by dsimp only [P₂]; rw [Fin.sum_univ_two]; linarith, ha0, hb0, hp20, ha1, hb1, hp21,
    theorem4_optimal_power_allocation (by norm_num) hlam hlam hν rfl rfl⟩

end Papers.arxiv_0910_4613
