module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fucai Li, "Quasineutral limit of the electro-diffusion model arising in Electrohydrodynamics",
arXiv:0905.2893 (v1), https://arxiv.org/abs/0905.2893v1 (J. Differential Equations 246 (2009),
3620-3641). Original paper copyright (c) 2009 Fucai Li, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_0905_2893.LowOrderComponentEstimates

/-!
# Low-Order Spatial and L² Energy Estimates (Lemma 2.2)

Formalizes Lemma 2.2 (eq. (2.13)) of `arXiv:0905.2893v1`, combining the component
differential energy inequalities from `LowOrderComponentEstimates` into `lemma_2_2_diff_ineq`
(eq. (2.29)) and integrating in time on `[0, t]` to establish `lemma_2_2_low_order_l2`.

## Main declarations

* `Papers.arxiv_0905_2893.lemma_2_2_diff_ineq` (eq. (2.29)): combined differential energy
  inequality for `δ₁ ‖z̃^λ‖^2 + δ₂ ‖ṽ^λ‖^2 + λ^2 ‖Ẽ^λ‖^2`.
* `Papers.arxiv_0905_2893.lemma_2_2_low_order_l2` (Lemma 2.2, eq. (2.13)): integrated
  low-order `L^∞_t(L^2_x)` and `L^2_t(H^1_x)` energy estimate on `[0, t]`.

## Source correspondence

* `main.tex` (`arXiv:0905.2893v1`):
  * Eq. (2.29): `Papers.arxiv_0905_2893.lemma_2_2_diff_ineq`
  * Lemma 2.2, eq. (2.13): `Papers.arxiv_0905_2893.lemma_2_2_low_order_l2`

-/

public section

noncomputable section

open Filter MeasureTheory Set Topology TauCeti.UnitAddTorus
open scoped ContDiff Real

namespace Papers.arxiv_0905_2893

/-! ### 1. Combined Differential Inequality and Integrated Low-Order Estimates -/

section CombinedAndIntegratedEstimates

private lemma continuousOn_weightedNormSq {TMax : WithTop ℝ} {t : ℝ}
    (ht0 : 0 ≤ t) (ht_lt : (t : WithTop ℝ) < TMax) (lam : ℝ)
    {z : ℝ → UnitAddTorus (Fin 3) → ℝ} {E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hz_sm : IsSmoothOnTimeTorus TMax z) (hE_sm : IsSmoothVecOnTimeTorus TMax E)
    (hv_sm : IsSmoothVecOnTimeTorus TMax v) :
    ContinuousOn (weightedNormSq lam z E v) (Set.Icc 0 t) := by
  rw [show weightedNormSq lam z E v = fun s ↦ torusH2Sq (z s) + lam ^ 2 * torusVecH2Sq (E s) +
      torusVecH2Sq (v s) + torusH1Sq (timeDeriv z s) + lam ^ 2 * torusVecH1Sq (vecTimeDeriv E s) +
      torusVecH1Sq (vecTimeDeriv v s) + torusVecH1Sq (E s) from
    funext fun s ↦ weightedNormSq_def lam z E v s]
  exact ((((((continuousOn_torusH2Sq ht0 ht_lt hz_sm).add
    (continuousOn_const.mul (continuousOn_torusVecH2Sq ht0 ht_lt hE_sm))).add
    (continuousOn_torusVecH2Sq ht0 ht_lt hv_sm)).add
    (continuousOn_torusH1Sq ht0 ht_lt hz_sm.timeDeriv)).add
    (continuousOn_const.mul (continuousOn_torusVecH1Sq ht0 ht_lt hE_sm.vecTimeDeriv))).add
    (continuousOn_torusVecH1Sq ht0 ht_lt hv_sm.vecTimeDeriv)).add
    (continuousOn_torusVecH1Sq ht0 ht_lt hE_sm)

/-- Combined low-order differential energy inequality (eq. (2.29)) for
`δ₁ ‖z̃^λ‖^2 + δ₂ ‖ṽ^λ‖^2 + λ^2 ‖Ẽ^λ‖^2` with `λ`-independent positive constants. -/
theorem lemma_2_2_diff_ineq {μ κ₀ : ℝ} {D : UnitAddTorus (Fin 3) → ℝ} {T₀ : WithTop ℝ}
    {n p Φ press : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ} {T : ℝ}
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    (hκ₀ : ∀ s ∈ timeInterval T₀, ∀ x, κ₀ ≤ n s x + p s x) (hκ₀_pos : 0 < κ₀) :
    ∃ δ₁ > 0, ∃ δ₂ > 0, ∃ c₁ > 0, ∃ K₁ > 0, ∃ lam₀ > 0,
      ∀ {lam : ℝ} {TStar : WithTop ℝ} {nLam pLam ΦLam pressLam : ℝ → UnitAddTorus (Fin 3) → ℝ}
        {ELam vLam : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ},
        IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam →
        lam ≤ lam₀ → (T : WithTop ℝ) < min T₀ TStar →
        ∀ t ∈ Set.Icc 0 T,
          (δ₁ * (2 * ∫ x, errTotalDensity nLam pLam n p t x *
              timeDeriv (errTotalDensity nLam pLam n p) t x) +
            δ₂ * (2 * ∫ x, vecDot (errVec vLam v t x) (vecTimeDeriv (errVec vLam v) t x)) +
            lam ^ 2 * (2 * ∫ x, vecDot (errVec ELam E t x) (vecTimeDeriv (errVec ELam E) t x))) +
          c₁ * (torusVecL2Sq (torusGrad (errTotalDensity nLam pLam n p t)) +
            (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ errVec vLam v t x k))) +
            torusVecL2Sq (errVec ELam E t) +
            lam ^ 2 * torusL2Sq (torusDiv (errVec ELam E t))) ≤
          K₁ * (torusL2Sq (errTotalDensity nLam pLam n p t) + torusVecL2Sq (errVec vLam v t)) +
          K₁ * (weightedNormSq lam (errTotalDensity nLam pLam n p)
            (errVec ELam E) (errVec vLam v) t) ^ 2 +
          K₁ * lam ^ 4 := by
  obtain ⟨Cz, hCz_pos, hz_all⟩ := err_z_l2_deriv_le hLim
  obtain ⟨CE, hCE_pos, lam₀, hlam₀_pos, hE_all⟩ :=
    err_electric_l2_deriv_le hLim hκ₀ hκ₀_pos
  obtain ⟨Cv, hCv_pos, hv_all⟩ := err_vel_l2_deriv_le hLim
  let δ₁ : ℝ := min 1 (min (κ₀ / (8 * Cz)) (1 / (2 * Cz)))
  let δ₂ : ℝ := min 1 (min (κ₀ / (8 * Cv)) (1 / (2 * Cv)))
  let c₁ : ℝ := min (min δ₁ (δ₂ * μ)) (min (κ₀ / 2) 1)
  let K₁ : ℝ := δ₁ * Cz + 2 * δ₂ * Cv + CE
  have hδ₁_pos : 0 < δ₁ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hδ₂_pos : 0 < δ₂ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hc₁_pos : 0 < c₁ := lt_min
    (lt_min hδ₁_pos (mul_pos hδ₂_pos hLim.mu_pos)) (lt_min (by positivity) zero_lt_one)
  have hK₁_pos : 0 < K₁ := by positivity
  refine ⟨δ₁, hδ₁_pos, δ₂, hδ₂_pos, c₁, hc₁_pos, K₁, hK₁_pos,
    min lam₀ 1, lt_min hlam₀_pos zero_lt_one, ?_⟩
  intro lam TStar nLam pLam ΦLam pressLam ELam vLam hSol hlam hT t ht
  have hz_ineq := hz_all hSol hT t ht
  have hE_ineq := hE_all hSol (hlam.trans (min_le_left _ _)) hT t ht
  have hv_ineq := hv_all hSol hT t ht
  have hlam_nn : 0 ≤ lam := hSol.lam_pos.le
  have hlam2_le1 : lam ^ 2 ≤ 1 := by
    have h1 : lam ≤ 1 := hlam.trans (min_le_right _ _); nlinarith
  have hlam4_le1 : lam ^ 4 ≤ 1 := by nlinarith
  have hδ₁Cz_k : δ₁ * (8 * Cz) ≤ κ₀ :=
    (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_left _ _))
  have hδ₁Cz_1 : δ₁ * (2 * Cz) ≤ 1 :=
    (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))
  have hδ₂Cv_k : δ₂ * (8 * Cv) ≤ κ₀ :=
    (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_left _ _))
  have hδ₂Cv_1 : δ₂ * (2 * Cv) ≤ 1 :=
    (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))
  have hc₁_1 : c₁ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hc₁_2 : c₁ ≤ δ₂ * μ := (min_le_left _ _).trans (min_le_right _ _)
  have hc₁_3 : c₁ ≤ κ₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hc₁_4 : c₁ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have h_gz := torusVecL2Sq_nonneg (torusGrad (errTotalDensity nLam pLam n p t))
  have h_gv : 0 ≤ ∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ errVec vLam v t x k)) :=
    Finset.sum_nonneg fun _ _ ↦ torusVecL2Sq_nonneg _
  obtain ⟨h_l2z, h_l2E, h_l2v, h_divE, h_W2⟩ := error_terms_nonneg lam nLam pLam n p ELam vLam E v t
  have hlam2 : 0 ≤ lam ^ 2 := sq_nonneg lam
  have hlam4 : 0 ≤ lam ^ 4 := by positivity
  set Gz := torusVecL2Sq (torusGrad (errTotalDensity nLam pLam n p t))
  set Gv := ∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ errVec vLam v t x k))
  set Z2 := torusL2Sq (errTotalDensity nLam pLam n p t)
  set V2 := torusVecL2Sq (errVec vLam v t)
  set E2 := torusVecL2Sq (errVec ELam E t)
  set DE2 := torusL2Sq (torusDiv (errVec ELam E t))
  set W2 := (weightedNormSq lam (errTotalDensity nLam pLam n p)
    (errVec ELam E) (errVec vLam v) t) ^ 2
  have h_comb := add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hz_ineq hδ₁_pos.le)
    (mul_le_mul_of_nonneg_left hv_ineq hδ₂_pos.le)) hE_ineq
  have h1a := mul_le_mul_of_nonneg_left (show 1 + lam ^ 4 ≤ 2 by linarith)
    (by positivity : 0 ≤ δ₁ * Cz)
  have h1b := mul_le_mul_of_nonneg_left (show 1 + lam ^ 2 ≤ 2 by linarith)
    (by positivity : 0 ≤ δ₂ * Cv)
  have h1c := mul_le_mul_of_nonneg_left hlam2_le1 (by positivity : 0 ≤ δ₁ * Cz)
  have hK_le : δ₁ * Cz + δ₂ * Cv + CE ≤ K₁ := by dsimp only [K₁]; linarith [mul_pos hδ₂_pos hCv_pos]
  have h_E_bd := mul_le_mul_of_nonneg_right (by linarith : δ₁ * Cz * (1 + lam ^ 4) +
    δ₂ * Cv * (1 + lam ^ 2) ≤ κ₀ / 2) h_l2E
  have h_divE_bd := mul_le_mul_of_nonneg_right (by linarith :
    δ₁ * Cz * lam ^ 2 + δ₂ * Cv ≤ 1) (mul_nonneg hlam2 h_divE)
  have h_z_bd := mul_le_mul_of_nonneg_right (by linarith : δ₁ * Cz + CE ≤ K₁) h_l2z
  have h_v_bd := mul_le_mul_of_nonneg_right (by dsimp only [K₁]; linarith :
    δ₁ * Cz + δ₂ * Cv * (1 + lam ^ 2) + CE ≤ K₁) h_l2v
  have h_W_bd := mul_le_mul_of_nonneg_right hK_le h_W2
  have h_lam_bd := mul_le_mul_of_nonneg_right hK_le hlam4
  have h_c1_bd : c₁ * (Gz + Gv + E2 + lam ^ 2 * DE2) ≤
      δ₁ * Gz + δ₂ * (μ * Gv) + (κ₀ / 2) * E2 + 1 * (lam ^ 2 * DE2) := by
    have h1 := mul_le_mul_of_nonneg_right hc₁_1 h_gz
    have h2 : c₁ * Gv ≤ δ₂ * (μ * Gv) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc₁_2 h_gv
    have h3 := mul_le_mul_of_nonneg_right hc₁_3 h_l2E
    have h4 := mul_le_mul_of_nonneg_right hc₁_4 (mul_nonneg hlam2 h_divE)
    linarith
  linarith only [h_comb, h_E_bd, h_divE_bd, h_z_bd, h_v_bd, h_W_bd, h_lam_bd, h_c1_bd,
    show K₁ * (Z2 + V2) = K₁ * Z2 + K₁ * V2 by ring,
    show δ₁ * (2 * (∫ x, errTotalDensity nLam pLam n p t x *
          timeDeriv (errTotalDensity nLam pLam n p) t x) + Gz) +
        δ₂ * (2 * (∫ x, vecDot (errVec vLam v t x) (vecTimeDeriv (errVec vLam v) t x)) + μ * Gv) =
      δ₁ * (2 * ∫ x, errTotalDensity nLam pLam n p t x *
          timeDeriv (errTotalDensity nLam pLam n p) t x) +
        δ₂ * (2 * ∫ x, vecDot (errVec vLam v t x) (vecTimeDeriv (errVec vLam v) t x)) +
        (δ₁ * Gz + δ₂ * (μ * Gv)) by ring,
    show κ₀ * E2 = (κ₀ / 2) * E2 + (κ₀ / 2) * E2 by ring,
    show 2 * lam ^ 2 * DE2 = 1 * (lam ^ 2 * DE2) + 1 * (lam ^ 2 * DE2) by ring,
    show δ₁ * (Cz * (Z2 + E2 + V2) + Cz * lam ^ 4 * (E2 + DE2) + Cz * W2 + Cz * lam ^ 4) +
      δ₂ * (Cv * (V2 + E2) + Cv * lam ^ 2 * (V2 + E2 + DE2) + Cv * W2 + Cv * lam ^ 4) +
      (CE * (Z2 + V2) + CE * W2 + CE * lam ^ 4) =
    (δ₁ * Cz + CE) * Z2 + (δ₁ * Cz + δ₂ * Cv * (1 + lam ^ 2) + CE) * V2 +
      (δ₁ * Cz * (1 + lam ^ 4) + δ₂ * Cv * (1 + lam ^ 2)) * E2 +
      (δ₁ * Cz * lam ^ 2 + δ₂ * Cv) * (lam ^ 2 * DE2) +
      (δ₁ * Cz + δ₂ * Cv + CE) * W2 + (δ₁ * Cz + δ₂ * Cv + CE) * lam ^ 4 by ring]

/-- Low-order `L^∞_t(L^2_x)` and `L^2_t(H^1_x)` energy estimate (Lemma 2.2, eq. (2.13))
on `[0, t]` for all `t ∈ [0, T]`. -/
theorem lemma_2_2_low_order_l2 {μ κ₀ : ℝ} {D : UnitAddTorus (Fin 3) → ℝ} {T₀ : WithTop ℝ}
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
          torusL2Sq (errTotalDensity nLam pLam n p t) +
            torusVecL2Sq (errVec vLam v t) +
            lam ^ 2 * torusVecL2Sq (errVec ELam E t) +
            (∫ s in (0 : ℝ)..t,
              (torusVecL2Sq (torusGrad (errTotalDensity nLam pLam n p s)) +
                lam ^ 2 * torusL2Sq (torusDiv (errVec ELam E s)) +
                torusVecL2Sq (errVec ELam E s) +
                (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ errVec vLam v s x k))))) ≤
          K * (torusL2Sq (errTotalDensity nLam pLam n p 0) +
              torusVecL2Sq (errVec vLam v 0) +
              lam ^ 2 * torusVecL2Sq (errVec ELam E 0)) +
            K * (∫ s in (0 : ℝ)..t,
              (torusL2Sq (errTotalDensity nLam pLam n p s) +
                torusVecL2Sq (errVec vLam v s) +
                (weightedNormSq lam (errTotalDensity nLam pLam n p)
                  (errVec ELam E) (errVec vLam v) s) ^ 2)) +
            K * lam ^ 4 := by
  obtain ⟨δ₁, hδ₁, δ₂, hδ₂, c₁, hc₁, K₁, hK₁, lam₀, hlam₀, hdiff⟩ :=
    lemma_2_2_diff_ineq hLim hκ₀ hκ₀_pos
  let m : ℝ := min (min δ₁ (min δ₂ 1)) c₁
  let M₀ : ℝ := max (max δ₁ (max δ₂ 1)) (max K₁ (K₁ * T))
  have hm_pos : 0 < m := lt_min (lt_min hδ₁ (lt_min hδ₂ zero_lt_one)) hc₁
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le hK₁ ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨M₀ / m, div_pos hM₀_pos hm_pos, lam₀, hlam₀, ?_⟩
  intro lam TStar nLam pLam ΦLam pressLam ELam vLam hSol hlam hT t ht
  have hz_sm := isSmoothOnTimeTorus_errTotalDensity hSol.smooth_nLam hSol.smooth_pLam
    hLim.smooth_n hLim.smooth_p
  have hE_sm := isSmoothVecOnTimeTorus_errVec hSol.smooth_ELam hLim.smooth_E
  have hv_sm := isSmoothVecOnTimeTorus_errVec hSol.smooth_vLam hLim.smooth_v
  have hv_comp := (isSmoothVecOnTimeTorus_iff (min T₀ TStar) (errVec vLam v)).1 hv_sm
  have ht_lt : (t : WithTop ℝ) < min T₀ TStar := lt_of_le_of_lt (WithTop.coe_le_coe.2 ht.2) hT
  let Ef : ℝ → ℝ := fun s ↦ δ₁ * torusL2Sq (errTotalDensity nLam pLam n p s) +
    δ₂ * torusVecL2Sq (errVec vLam v s) + lam ^ 2 * torusVecL2Sq (errVec ELam E s)
  let Ef' : ℝ → ℝ := fun s ↦
    δ₁ * (2 * ∫ x, errTotalDensity nLam pLam n p s x *
        timeDeriv (errTotalDensity nLam pLam n p) s x) +
      δ₂ * (2 * ∫ x, vecDot (errVec vLam v s x) (vecTimeDeriv (errVec vLam v) s x)) +
      lam ^ 2 * (2 * ∫ x, vecDot (errVec ELam E s x) (vecTimeDeriv (errVec ELam E) s x))
  let Df : ℝ → ℝ := fun s ↦ torusVecL2Sq (torusGrad (errTotalDensity nLam pLam n p s)) +
    (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ errVec vLam v s x k))) +
    torusVecL2Sq (errVec ELam E s) + lam ^ 2 * torusL2Sq (torusDiv (errVec ELam E s))
  let Qf : ℝ → ℝ := fun s ↦ torusL2Sq (errTotalDensity nLam pLam n p s) +
    torusVecL2Sq (errVec vLam v s) +
    (weightedNormSq lam (errTotalDensity nLam pLam n p) (errVec ELam E) (errVec vLam v) s) ^ 2
  let Rf : ℝ → ℝ := fun s ↦ -c₁ * Df s + K₁ * Qf s + K₁ * lam ^ 4
  have hE_cont : ContinuousOn Ef (Set.Icc 0 t) :=
    ((continuousOn_const.mul (continuousOn_torusL2Sq ht.1 ht_lt hz_sm)).add
      (continuousOn_const.mul (continuousOn_torusVecL2Sq ht.1 ht_lt hv_sm))).add
      (continuousOn_const.mul (continuousOn_torusVecL2Sq ht.1 ht_lt hE_sm))
  have hD_cont : ContinuousOn Df (Set.Icc 0 t) :=
    (((continuousOn_torusVecL2Sq ht.1 ht_lt hz_sm.torusGrad).add
      (continuousOn_finsetSum Finset.univ fun k _ ↦
        continuousOn_torusVecL2Sq ht.1 ht_lt (hv_comp k).torusGrad)).add
      (continuousOn_torusVecL2Sq ht.1 ht_lt hE_sm)).add
      (continuousOn_const.mul (continuousOn_torusL2Sq ht.1 ht_lt hE_sm.torusDiv))
  have hQf_cont : ContinuousOn Qf (Set.Icc 0 t) :=
    ((continuousOn_torusL2Sq ht.1 ht_lt hz_sm).add
      (continuousOn_torusVecL2Sq ht.1 ht_lt hv_sm)).add
      ((continuousOn_weightedNormSq ht.1 ht_lt lam hz_sm hE_sm hv_sm).pow 2)
  have hR_cont : ContinuousOn Rf (Set.Icc 0 t) :=
    ((continuousOn_const.mul hD_cont).add (continuousOn_const.mul hQf_cont)).add continuousOn_const
  have hE_deriv : ∀ s ∈ Set.Ico 0 t, HasDerivWithinAt Ef (Ef' s) (Set.Ici 0) s := fun s hs ↦ by
    have hs_ti : s ∈ timeInterval (min T₀ TStar) := Icc_subset_timeInterval ht_lt ⟨hs.1, hs.2.le⟩
    exact (((hasDerivWithinAt_torusL2Sq hz_sm hs_ti).const_mul δ₁).add
      ((hasDerivWithinAt_torusVecL2Sq hv_sm hs_ti).const_mul δ₂)).add
      ((hasDerivWithinAt_torusVecL2Sq hE_sm hs_ti).const_mul (lam ^ 2))
  have hbound : ∀ s ∈ Set.Ico 0 t, Ef' s ≤ Rf s := fun s hs ↦ by
    have hd := hdiff hSol hlam hT s ⟨hs.1, hs.2.le.trans ht.2⟩
    dsimp only [Ef', Rf, Df, Qf]; linarith
  have hftc := energy_integral_le_of_hasDerivWithinAt ht.1 hE_cont hE_deriv hR_cont hbound
  have hD_int : IntervalIntegrable Df volume 0 t :=
    (Set.uIcc_of_le ht.1 ▸ hD_cont).intervalIntegrable
  have hQf_int : IntervalIntegrable Qf volume 0 t :=
    (Set.uIcc_of_le ht.1 ▸ hQf_cont).intervalIntegrable
  have hR_int : (∫ s in (0 : ℝ)..t, Rf s) =
      -c₁ * (∫ s in (0 : ℝ)..t, Df s) + K₁ * (∫ s in (0 : ℝ)..t, Qf s) + K₁ * lam ^ 4 * t := by
    have h1 := intervalIntegral.integral_add ((hD_int.const_mul (-c₁)).add (hQf_int.const_mul K₁))
      (intervalIntegrable_const (c := K₁ * lam ^ 4))
    have h2 := intervalIntegral.integral_add (hD_int.const_mul (-c₁)) (hQf_int.const_mul K₁)
    have h5 : (∫ _s in (0 : ℝ)..t, K₁ * lam ^ 4) = K₁ * lam ^ 4 * t := by
      rw [intervalIntegral.integral_const]; simp; ring
    dsimp only [Rf]
    rw [h1, h2, intervalIntegral.integral_const_mul (-c₁) Df,
      intervalIntegral.integral_const_mul K₁ Qf, h5]
  have hD_int_eq : (∫ s in (0 : ℝ)..t,
      (torusVecL2Sq (torusGrad (errTotalDensity nLam pLam n p s)) +
        lam ^ 2 * torusL2Sq (torusDiv (errVec ELam E s)) + torusVecL2Sq (errVec ELam E s) +
        (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ errVec vLam v s x k))))) =
      ∫ s in (0 : ℝ)..t, Df s :=
    congrArg (intervalIntegral · 0 t volume) (funext fun s ↦ by dsimp only [Df]; ring)
  have hD_int_nn : 0 ≤ ∫ s in (0 : ℝ)..t, Df s :=
    intervalIntegral.integral_nonneg ht.1 fun s _ ↦ add_nonneg (add_nonneg (add_nonneg
      (torusVecL2Sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ torusVecL2Sq_nonneg _))
      (torusVecL2Sq_nonneg _)) (mul_nonneg (sq_nonneg _) (torusL2Sq_nonneg _))
  have hQ_int_nn : 0 ≤ ∫ s in (0 : ℝ)..t, Qf s :=
    intervalIntegral.integral_nonneg ht.1 fun s _ ↦ add_nonneg (add_nonneg
      (torusL2Sq_nonneg _) (torusVecL2Sq_nonneg _)) (sq_nonneg _)
  have hm_1 : m ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hm_2 : m ≤ δ₂ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hm_3 : m ≤ 1 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hm_4 : m ≤ c₁ := min_le_right _ _
  have hM₀_1 : δ₁ ≤ M₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hM₀_2 : δ₂ ≤ M₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hM₀_3 : 1 ≤ M₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hM₀_4 : K₁ ≤ M₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hM₀_5 : K₁ * T ≤ M₀ := (le_max_right _ _).trans (le_max_right _ _)
  set Et := torusL2Sq (errTotalDensity nLam pLam n p t) +
    torusVecL2Sq (errVec vLam v t) + lam ^ 2 * torusVecL2Sq (errVec ELam E t)
  set E0 := torusL2Sq (errTotalDensity nLam pLam n p 0) +
    torusVecL2Sq (errVec vLam v 0) + lam ^ 2 * torusVecL2Sq (errVec ELam E 0)
  have h_lhs : m * (Et + ∫ s in (0 : ℝ)..t, Df s) ≤ Ef t + c₁ * ∫ s in (0 : ℝ)..t, Df s := by
    dsimp only [Ef, Et]
    have := torusL2Sq_nonneg (errTotalDensity nLam pLam n p t)
    have := torusVecL2Sq_nonneg (errVec vLam v t)
    have := mul_nonneg (sq_nonneg lam) (torusVecL2Sq_nonneg (errVec ELam E t))
    have h1 := mul_le_mul_of_nonneg_right hm_1 ‹0 ≤ torusL2Sq _›
    have h2 := mul_le_mul_of_nonneg_right hm_2 ‹0 ≤ torusVecL2Sq _›
    have h3 := mul_le_mul_of_nonneg_right hm_3 ‹0 ≤ lam ^ 2 * torusVecL2Sq _›
    have h4 := mul_le_mul_of_nonneg_right hm_4 hD_int_nn
    linarith [show m * (torusL2Sq (errTotalDensity nLam pLam n p t) +
        torusVecL2Sq (errVec vLam v t) + lam ^ 2 * torusVecL2Sq (errVec ELam E t) +
        ∫ s in (0 : ℝ)..t, Df s) = m * torusL2Sq (errTotalDensity nLam pLam n p t) +
      m * torusVecL2Sq (errVec vLam v t) + m * (lam ^ 2 * torusVecL2Sq (errVec ELam E t)) +
      m * ∫ s in (0 : ℝ)..t, Df s by ring]
  have h_rhs : Ef 0 + K₁ * (∫ s in (0 : ℝ)..t, Qf s) + K₁ * lam ^ 4 * t ≤
      M₀ * (E0 + (∫ s in (0 : ℝ)..t, Qf s) + lam ^ 4) := by
    dsimp only [Ef, E0]
    have := torusL2Sq_nonneg (errTotalDensity nLam pLam n p 0)
    have := torusVecL2Sq_nonneg (errVec vLam v 0)
    have := mul_nonneg (sq_nonneg lam) (torusVecL2Sq_nonneg (errVec ELam E 0))
    have hlam4 : 0 ≤ lam ^ 4 := by positivity
    have h1 := mul_le_mul_of_nonneg_right hM₀_1 ‹0 ≤ torusL2Sq _›
    have h2 := mul_le_mul_of_nonneg_right hM₀_2 ‹0 ≤ torusVecL2Sq _›
    have h3 := mul_le_mul_of_nonneg_right hM₀_3 ‹0 ≤ lam ^ 2 * torusVecL2Sq _›
    have h4 := mul_le_mul_of_nonneg_right hM₀_4 hQ_int_nn
    have h5 := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 hK₁.le) hlam4).trans
      (mul_le_mul_of_nonneg_right hM₀_5 hlam4)
    linarith [show M₀ * ((torusL2Sq (errTotalDensity nLam pLam n p 0) +
          torusVecL2Sq (errVec vLam v 0) + lam ^ 2 * torusVecL2Sq (errVec ELam E 0)) +
        (∫ s in (0 : ℝ)..t, Qf s) + lam ^ 4) = M₀ * torusL2Sq (errTotalDensity nLam pLam n p 0) +
      M₀ * torusVecL2Sq (errVec vLam v 0) + M₀ * (lam ^ 2 * torusVecL2Sq (errVec ELam E 0)) +
      M₀ * (∫ s in (0 : ℝ)..t, Qf s) + M₀ * lam ^ 4 by ring]
  have h_div : m * (Et + ∫ s in (0 : ℝ)..t, Df s) ≤
      M₀ * (E0 + (∫ s in (0 : ℝ)..t, Qf s) + lam ^ 4) := by rw [hR_int] at hftc; linarith
  dsimp only [Et, E0, Qf] at h_div
  rw [hD_int_eq, ← mul_add, ← mul_add, div_mul_eq_mul_div, le_div_iff₀ hm_pos, mul_comm _ m]
  exact h_div

end CombinedAndIntegratedEstimates
end Papers.arxiv_0905_2893
