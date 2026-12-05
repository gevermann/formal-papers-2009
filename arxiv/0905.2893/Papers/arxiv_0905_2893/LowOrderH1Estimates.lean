module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fucai Li, "Quasineutral limit of the electro-diffusion model arising in Electrohydrodynamics",
arXiv:0905.2893 (v1), https://arxiv.org/abs/0905.2893v1 (J. Differential Equations 246 (2009),
3620-3641). Original paper copyright (c) 2009 Fucai Li, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_0905_2893.LowOrderEstimates

/-!
# Pointwise Low-Order Spatial `H¹` and Electric-Field Bounds (Lemma 2.4)

This module formalizes Lemma 2.4 (eq. (2.49)) of `arXiv:0905.2893v1`, recovering
pointwise-in-time bounds on
`‖∇z̃^λ(t)‖²_{L²} + ‖∇ṽ^λ(t)‖²_{L²} + ‖Ẽ^λ(t)‖²_{L²} + λ² ‖div Ẽ^λ(t)‖²_{L²}` on `[0, T]` in
terms of the `L²` norms of `(z̃^λ, ∂_t z̃^λ, ṽ^λ, ∂_t ṽ^λ, λ ∂_t Ẽ^λ)` and `O(‖|w̃^λ‖|⁴ + λ⁴)`.

## Main declarations

* `Papers.arxiv_0905_2893.lemma_2_4_low_order_h1` (Lemma 2.4, eq. (2.49)):
  pointwise-in-time low-order spatial `H^1` and electric-field bound on `[0, T]`.

## Source correspondence

* `main.tex` (`arXiv:0905.2893v1`):
  * Lemma 2.4, eq. (2.49): `Papers.arxiv_0905_2893.lemma_2_4_low_order_h1`

-/

public section

noncomputable section

open Filter MeasureTheory Set Topology TauCeti.UnitAddTorus
open scoped ContDiff Real

namespace Papers.arxiv_0905_2893

/-- Pointwise-in-time low-order `H^1` spatial derivative and electric-field bound (Lemma 2.4,
eq. (2.49)) for all `t ∈ [0, T]`. -/
theorem lemma_2_4_low_order_h1 {μ κ₀ : ℝ} {D : UnitAddTorus (Fin 3) → ℝ} {T₀ : WithTop ℝ}
    {n p Φ press : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ} {T : ℝ}
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    (hκ₀ : ∀ s ∈ timeInterval T₀, ∀ x, κ₀ ≤ n s x + p s x) (hκ₀_pos : 0 < κ₀) :
    ∃ K > 0, ∃ lam₀ > 0,
      ∀ {lam : ℝ} {TStar : WithTop ℝ} {nLam pLam ΦLam pressLam : ℝ → UnitAddTorus (Fin 3) → ℝ}
        {ELam vLam : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ},
        IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam →
        lam ≤ lam₀ → (T : WithTop ℝ) < min T₀ TStar →
        ∀ t ∈ Set.Icc 0 T,
          torusVecL2Sq (torusGrad (errTotalDensity nLam pLam n p t)) +
            (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ errVec vLam v t x k))) +
            torusVecL2Sq (errVec ELam E t) +
            lam ^ 2 * torusL2Sq (torusDiv (errVec ELam E t)) ≤
          K * (torusL2Sq (errTotalDensity nLam pLam n p t) +
              torusL2Sq (timeDeriv (errTotalDensity nLam pLam n p) t) +
              torusVecL2Sq (errVec vLam v t) +
              torusVecL2Sq (vecTimeDeriv (errVec vLam v) t)) +
            K * lam ^ 2 * torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
            K * (weightedNormSq lam (errTotalDensity nLam pLam n p)
              (errVec ELam E) (errVec vLam v) t) ^ 2 +
            K * lam ^ 4 := by
  obtain ⟨δ₁, hδ₁, δ₂, hδ₂, c₁, hc₁, K₁, hK₁, lam₀, hlam₀, hdiff⟩ :=
    lemma_2_2_diff_ineq hLim hκ₀ hκ₀_pos
  let lam₁ : ℝ := min lam₀ 1
  let M₁ : ℝ := max (max (δ₁ + K₁) (δ₂ + K₁)) (2 / c₁)
  refine ⟨M₁ / (c₁ / 2), div_pos (lt_of_lt_of_le (by positivity)
      ((le_max_left _ _).trans (le_max_left _ _))) (by positivity),
    lam₁, lt_min hlam₀ zero_lt_one, ?_⟩
  intro lam TStar nLam pLam ΦLam pressLam ELam vLam hSol hlam hT t ht
  have ht_min : t ∈ timeInterval (min T₀ TStar) := Icc_subset_timeInterval hT ht
  have hz_sm := isSmoothOnTimeTorus_errTotalDensity hSol.smooth_nLam hSol.smooth_pLam
    hLim.smooth_n hLim.smooth_p
  have hE_sm := isSmoothVecOnTimeTorus_errVec hSol.smooth_ELam hLim.smooth_E
  have hv_sm := isSmoothVecOnTimeTorus_errVec hSol.smooth_vLam hLim.smooth_v
  have hd := hdiff hSol (hlam.trans (min_le_left _ _)) hT t ht
  have hcs_z := integral_mul_le_eps_add (hz_sm.at_time ht_min) (hz_sm.timeDeriv.at_time ht_min)
    (ε := 1 / 2) (by norm_num)
  have hcs_v := integral_vecDot_le_eps_add
    (hv_sm.at_time ht_min) (hv_sm.vecTimeDeriv.at_time ht_min) (ε := 1 / 2) (by norm_num)
  have hcs_E := integral_vecDot_le_eps_add
    (hE_sm.at_time ht_min) (hE_sm.vecTimeDeriv.at_time ht_min) (ε := c₁ / 4) (by positivity)
  rw [show (1 : ℝ) / (4 * (1 / 2 : ℝ)) = 1 / 2 by norm_num] at hcs_z hcs_v
  rw [show (1 : ℝ) / (4 * (c₁ / 4)) = 1 / c₁ by field_simp] at hcs_E
  have hlam_nn : 0 ≤ lam := hSol.lam_pos.le
  have hlam2_le1 : lam ^ 2 ≤ 1 := by
    have h1 : lam ≤ 1 := hlam.trans (min_le_right _ _); nlinarith
  have hlam2 : 0 ≤ lam ^ 2 := sq_nonneg lam
  have hz_scaled : -(δ₁ * (2 * ∫ x, errTotalDensity nLam pLam n p t x *
      timeDeriv (errTotalDensity nLam pLam n p) t x)) ≤
      δ₁ * torusL2Sq (errTotalDensity nLam pLam n p t) +
        δ₁ * torusL2Sq (timeDeriv (errTotalDensity nLam pLam n p) t) := by
    have h := neg_le_abs (∫ x, errTotalDensity nLam pLam n p t x *
      timeDeriv (errTotalDensity nLam pLam n p) t x); nlinarith
  have hv_scaled : -(δ₂ * (2 * ∫ x, vecDot (errVec vLam v t x)
      (vecTimeDeriv (errVec vLam v) t x))) ≤
      δ₂ * torusVecL2Sq (errVec vLam v t) +
        δ₂ * torusVecL2Sq (vecTimeDeriv (errVec vLam v) t) := by
    have h := neg_le_abs (∫ x, vecDot (errVec vLam v t x) (vecTimeDeriv (errVec vLam v) t x))
    nlinarith
  have hE_scaled : -(lam ^ 2 * (2 * ∫ x, vecDot (errVec ELam E t x)
      (vecTimeDeriv (errVec ELam E) t x))) ≤
      (c₁ / 2) * torusVecL2Sq (errVec ELam E t) +
        (2 / c₁) * lam ^ 2 * torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) := by
    have hE_l2 := torusVecL2Sq_nonneg (errVec ELam E t)
    have h := neg_le_abs (∫ x, vecDot (errVec ELam E t x) (vecTimeDeriv (errVec ELam E) t x))
    have hm := mul_le_mul_of_nonneg_left (h.trans hcs_E) (by positivity : 0 ≤ 2 * lam ^ 2)
    have hE2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlam2_le1 (by positivity : 0 ≤ c₁ / 2)) hE_l2
    linarith [show 2 * lam ^ 2 * ((c₁ / 4) * torusVecL2Sq (errVec ELam E t) +
          (1 / c₁) * torusVecL2Sq (vecTimeDeriv (errVec ELam E) t)) =
        (c₁ / 2) * lam ^ 2 * torusVecL2Sq (errVec ELam E t) +
          (2 / c₁) * lam ^ 2 * torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) by ring,
      show (c₁ / 2) * 1 * torusVecL2Sq (errVec ELam E t) =
        (c₁ / 2) * torusVecL2Sq (errVec ELam E t) by ring]
  have hM₁_1 : δ₁ + K₁ ≤ M₁ := (le_max_left _ _).trans (le_max_left _ _)
  have hM₁_3 : δ₂ + K₁ ≤ M₁ := (le_max_right _ _).trans (le_max_left _ _)
  have b1 := mul_le_mul_of_nonneg_right hM₁_1 (torusL2Sq_nonneg (errTotalDensity nLam pLam n p t))
  have b2 := mul_le_mul_of_nonneg_right (by linarith : δ₁ ≤ M₁)
    (torusL2Sq_nonneg (timeDeriv (errTotalDensity nLam pLam n p) t))
  have b3 := mul_le_mul_of_nonneg_right hM₁_3 (torusVecL2Sq_nonneg (errVec vLam v t))
  have b4 := mul_le_mul_of_nonneg_right (by linarith : δ₂ ≤ M₁)
    (torusVecL2Sq_nonneg (vecTimeDeriv (errVec vLam v) t))
  have b5 := mul_le_mul_of_nonneg_right (le_max_right _ _ : 2 / c₁ ≤ M₁)
    (mul_nonneg hlam2 (torusVecL2Sq_nonneg (vecTimeDeriv (errVec ELam E) t)))
  have b6 := mul_le_mul_of_nonneg_right (by linarith : K₁ ≤ M₁) (sq_nonneg
    (weightedNormSq lam (errTotalDensity nLam pLam n p) (errVec ELam E) (errVec vLam v) t))
  have b7 := mul_le_mul_of_nonneg_right (by linarith : K₁ ≤ M₁) (by positivity : 0 ≤ lam ^ 4)
  set Dt := torusVecL2Sq (torusGrad (errTotalDensity nLam pLam n p t)) +
    (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ errVec vLam v t x k))) +
    torusVecL2Sq (errVec ELam E t) + lam ^ 2 * torusL2Sq (torusDiv (errVec ELam E t))
  set Rhs := torusL2Sq (errTotalDensity nLam pLam n p t) +
    torusL2Sq (timeDeriv (errTotalDensity nLam pLam n p) t) + torusVecL2Sq (errVec vLam v t) +
    torusVecL2Sq (vecTimeDeriv (errVec vLam v) t) +
    lam ^ 2 * torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
    (weightedNormSq lam (errTotalDensity nLam pLam n p) (errVec ELam E) (errVec vLam v) t) ^ 2 +
    lam ^ 4
  have h_div : (c₁ / 2) * Dt ≤ M₁ * Rhs := by
    have := torusVecL2Sq_nonneg (torusGrad (errTotalDensity nLam pLam n p t))
    have : 0 ≤ ∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ errVec vLam v t x k)) :=
      Finset.sum_nonneg fun _ _ ↦ torusVecL2Sq_nonneg _
    have := mul_nonneg hlam2 (torusL2Sq_nonneg (torusDiv (errVec ELam E t)))
    have hD_nn : 0 ≤ Dt - torusVecL2Sq (errVec ELam E t) := by dsimp only [Dt]; linarith
    have hc1_step : (c₁ / 2) * Dt + (c₁ / 2) * torusVecL2Sq (errVec ELam E t) ≤ c₁ * Dt := by
      have hm := mul_le_mul_of_nonneg_left hD_nn (by positivity : 0 ≤ c₁ / 2); linarith
    linarith [show M₁ * Rhs = M₁ * torusL2Sq (errTotalDensity nLam pLam n p t) +
      M₁ * torusL2Sq (timeDeriv (errTotalDensity nLam pLam n p) t) +
      M₁ * torusVecL2Sq (errVec vLam v t) + M₁ * torusVecL2Sq (vecTimeDeriv (errVec vLam v) t) +
      M₁ * (lam ^ 2 * torusVecL2Sq (vecTimeDeriv (errVec ELam E) t)) +
      M₁ * (weightedNormSq lam (errTotalDensity nLam pLam n p)
        (errVec ELam E) (errVec vLam v) t) ^ 2 + M₁ * lam ^ 4 by dsimp only [Rhs]; ring]
  dsimp only [Dt, Rhs] at h_div
  rw [mul_assoc (M₁ / (c₁ / 2)) (lam ^ 2), ← mul_add, ← mul_add, ← mul_add,
    div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm _ (c₁ / 2)]
  exact h_div

end Papers.arxiv_0905_2893
