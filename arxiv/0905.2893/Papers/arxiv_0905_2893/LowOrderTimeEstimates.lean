module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fucai Li, "Quasineutral limit of the electro-diffusion model arising in Electrohydrodynamics",
arXiv:0905.2893 (v1), https://arxiv.org/abs/0905.2893v1 (J. Differential Equations 246 (2009),
3620-3641). Original paper copyright (c) 2009 Fucai Li, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_0905_2893.LowOrderElectricTimeEstimates

/-!
# Low-Order Time-Derivative Velocity and Combined Estimates (Lemma 2.3)

This module completes Lemma 2.3 (eq. (2.30)) of `arXiv:0905.2893v1`, establishing the
differential energy inequality `err_vt_l2_deriv_le` (eq. (2.47)) for `∂_t ṽ^λ` and integrating
the combined differential inequality on `[0, t]` to prove `lemma_2_3_low_order_timeDeriv`.

## Main declarations

* `Papers.arxiv_0905_2893.err_vt_l2_deriv_le`: differential energy inequality for `∂_t ṽ^λ`
  (eq. (2.47)).
* `Papers.arxiv_0905_2893.lemma_2_3_low_order_timeDeriv`: integrated low-order time-derivative
  energy inequality on `[0, t]` for `t ∈ [0, T]` and `0 < λ ≤ λ₀` (Lemma 2.3, eq. (2.30)).

## Source correspondence

* `main.tex` (`arXiv:0905.2893v1`):
  * Eqs. (2.39)–(2.47): `Papers.arxiv_0905_2893.err_vt_l2_deriv_le`
  * Lemma 2.3, eqs. (2.30), (2.48):
    `Papers.arxiv_0905_2893.lemma_2_3_low_order_timeDeriv`

-/

public section

noncomputable section

open Filter MeasureTheory Set Topology TauCeti.UnitAddTorus
open scoped ContDiff Real

namespace Papers.arxiv_0905_2893

/-! ### 1. Velocity Advection and Continuity Helpers -/

private lemma torusL2Sq_sum_three_le {f : Fin 3 → UnitAddTorus (Fin 3) → ℝ}
    (hf : ∀ j, IsSmoothTorus (f j)) :
    torusL2Sq (fun x ↦ ∑ j : Fin 3, f j x) ≤ 3 * ∑ j : Fin 3, torusL2Sq (f j) := by
  have hint_lhs : Integrable (fun x ↦ (∑ j : Fin 3, f j x) ^ 2) := by
    have hs := isSmoothTorus_finsetSum Finset.univ fun j _ ↦ hf j
    simpa only [sq] using integrable_of_isSmoothTorus (hs.mul hs)
  have hint_j : ∀ j : Fin 3, Integrable (fun x ↦ (f j x) ^ 2) := fun j ↦ by
    simpa only [sq] using integrable_of_isSmoothTorus ((hf j).mul (hf j))
  rw [torusL2Sq_def]
  calc ∫ x, (∑ j : Fin 3, f j x) ^ 2
      ≤ ∫ x, 3 * ∑ j : Fin 3, (f j x) ^ 2 :=
        integral_mono hint_lhs ((integrable_finsetSum Finset.univ fun j _ ↦ hint_j j).const_mul 3)
          fun x ↦ by
            simp only [Fin.sum_univ_three]
            nlinarith [sq_nonneg (f 0 x - f 1 x), sq_nonneg (f 0 x - f 2 x),
              sq_nonneg (f 1 x - f 2 x)]
    _ = 3 * ∑ j : Fin 3, torusL2Sq (f j) := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
        simp only [torusL2Sq_def]

private lemma torusVecL2Sq_advect_bounded_left {u v : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hu : IsSmoothTorusVec u) (hv : IsSmoothTorusVec v) {M : ℝ} (hM : ∀ x j, |u x j| ≤ M) :
    torusVecL2Sq (torusAdvect u v) ≤
      3 * M ^ 2 * ∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ v x k)) := by
  have hv' := (isSmoothTorusVec_iff v).1 hv
  rw [torusVecL2Sq_def]
  calc ∑ k : Fin 3, torusL2Sq (fun x ↦ torusAdvect u v x k)
      ≤ ∑ k : Fin 3, 3 * M ^ 2 * torusVecL2Sq (torusGrad (fun x ↦ v x k)) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have h1 := torusL2Sq_sum_three_le fun j ↦
          ((isSmoothTorusVec_iff u).1 hu j).mul ((isSmoothTorusVec_iff _).1 (hv' k).torusGrad j)
        have h2 : ∑ j : Fin 3, torusL2Sq (fun x ↦ u x j * torusGrad (fun y ↦ v y k) x j) ≤
            M ^ 2 * torusVecL2Sq (torusGrad (fun y ↦ v y k)) := by
          rw [torusVecL2Sq_def, Finset.mul_sum]
          exact Finset.sum_le_sum fun j _ ↦
            torusL2Sq_mul_le_sup_mul ((isSmoothTorusVec_iff u).1 hu j)
              ((isSmoothTorusVec_iff _).1 (hv' k).torusGrad j) (fun x ↦ hM x j)
        simp only [torusAdvect_apply, torusGrad_apply] at h1 h2 ⊢
        linarith
    _ = 3 * M ^ 2 * ∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ v x k)) := by
        rw [← Finset.mul_sum]

private lemma torusVecL2Sq_advect_bounded_right {u v : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hu : IsSmoothTorusVec u) (hv : IsSmoothTorusVec v)
    {M : ℝ} (hM : ∀ x j k, |torusGrad (fun y ↦ v y k) x j| ≤ M) :
    torusVecL2Sq (torusAdvect u v) ≤ 9 * M ^ 2 * torusVecL2Sq u := by
  have hv' := (isSmoothTorusVec_iff v).1 hv
  rw [torusVecL2Sq_def]
  calc ∑ k : Fin 3, torusL2Sq (fun x ↦ torusAdvect u v x k)
      ≤ ∑ _k : Fin 3, 3 * M ^ 2 * torusVecL2Sq u := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have h1 := torusL2Sq_sum_three_le fun j ↦
          ((isSmoothTorusVec_iff _).1 (hv' k).torusGrad j).mul ((isSmoothTorusVec_iff u).1 hu j)
        have h2 : ∑ j : Fin 3, torusL2Sq (fun x ↦ torusGrad (fun y ↦ v y k) x j * u x j) ≤
            M ^ 2 * torusVecL2Sq u := by
          rw [torusVecL2Sq_def, Finset.mul_sum]
          exact Finset.sum_le_sum fun j _ ↦
            torusL2Sq_mul_le_sup_mul ((isSmoothTorusVec_iff _).1 (hv' k).torusGrad j)
              ((isSmoothTorusVec_iff u).1 hu j) (fun x ↦ hM x j k)
        have heq : (fun x ↦ torusAdvect u v x k) =
            fun x ↦ ∑ j : Fin 3, torusGrad (fun y ↦ v y k) x j * u x j :=
          funext fun x ↦ by
            simp only [torusAdvect_apply, torusGrad_apply]
            exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        rw [heq]; linarith
    _ = 9 * M ^ 2 * torusVecL2Sq u := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num; ring

private lemma nonlin_advect_vt_gradv_le {lam : ℝ} {z : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {ETil vTil : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ} {t : ℝ}
    (hvT_t : IsSmoothTorusVec (vTil t)) (hvTt_t : IsSmoothTorusVec (vecTimeDeriv vTil t)) :
    torusVecL2Sq (torusAdvect (vecTimeDeriv vTil t) (vTil t)) ≤
      3 * sobolevProductConst * (weightedNormSq lam z ETil vTil t) ^ 2 := by
  have h1 := sobolevProduct_advect_le hvTt_t hvT_t
  have hW_nn := weightedNormSq_nonneg lam z ETil vTil t
  have hA :=
    torusVecH1Sq_vt_le_weightedNormSq (lam := lam) (z := z) (E := ETil) (v := vTil) (t := t)
  have hB := sum_torusVecH1Sq_grad_v_le_weightedNormSq
    (lam := lam) (z := z) (E := ETil) (v := vTil) (t := t)
  have hsq : 3 * sobolevProductConst * (weightedNormSq lam z ETil vTil t) ^ 2 =
      3 * sobolevProductConst * weightedNormSq lam z ETil vTil t *
        weightedNormSq lam z ETil vTil t := by ring
  rw [hsq]
  exact h1.trans ((mul_le_mul_of_nonneg_left hB
    (mul_nonneg (mul_nonneg (by norm_num) sobolevProductConst_pos.le)
      (torusVecH1Sq_nonneg _))).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hA (mul_nonneg (by norm_num) sobolevProductConst_pos.le)) hW_nn))

private lemma lam_sq_integral_vecDot_le_eps_add {F G : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hF : IsSmoothTorusVec F) (hG : IsSmoothTorusVec G) (lam : ℝ) {ε : ℝ} (hε : 0 < ε) :
    lam ^ 2 * ∫ x : UnitAddTorus (Fin 3), vecDot (F x) (G x) ≤
      ε * torusVecL2Sq F + (1 / (4 * ε)) * (lam ^ 4 * torusVecL2Sq G) := by
  have hG' : IsSmoothTorusVec (fun x j ↦ lam ^ 2 * G x j) :=
    hG.scalar_mul (isSmoothTorus_const (lam ^ 2))
  have heq : lam ^ 2 * ∫ x, vecDot (F x) (G x) =
      ∫ x, vecDot (F x) (fun j ↦ lam ^ 2 * G x j) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      simp only [vecDot_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring)
  rw [heq]
  have hbd := (le_abs_self _).trans (integral_vecDot_le_eps_add hF hG' hε)
  rw [torusVecL2Sq_const_mul, show (lam ^ 2) ^ 2 = lam ^ 4 by ring] at hbd
  exact hbd

private lemma continuousOn_weightedNormSq {TMax : WithTop ℝ} {T : ℝ}
    (hT0 : 0 ≤ T) (hT : (T : WithTop ℝ) < TMax) (lam : ℝ)
    {z : ℝ → UnitAddTorus (Fin 3) → ℝ} {E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hz : IsSmoothOnTimeTorus TMax z) (hE : IsSmoothVecOnTimeTorus TMax E)
    (hv : IsSmoothVecOnTimeTorus TMax v) :
    ContinuousOn (weightedNormSq lam z E v) (Set.Icc 0 T) := by
  have heq : weightedNormSq lam z E v = fun t ↦
      torusH2Sq (z t) + lam ^ 2 * torusVecH2Sq (E t) + torusVecH2Sq (v t) +
        torusH1Sq (timeDeriv z t) + lam ^ 2 * torusVecH1Sq (vecTimeDeriv E t) +
        torusVecH1Sq (vecTimeDeriv v t) + torusVecH1Sq (E t) :=
    funext fun t ↦ weightedNormSq_def lam z E v t
  rw [heq]
  exact ((((((continuousOn_torusH2Sq hT0 hT hz).add
    (continuousOn_const.mul (continuousOn_torusVecH2Sq hT0 hT hE))).add
    (continuousOn_torusVecH2Sq hT0 hT hv)).add
    (continuousOn_torusH1Sq hT0 hT hz.timeDeriv)).add
    (continuousOn_const.mul (continuousOn_torusVecH1Sq hT0 hT hE.vecTimeDeriv))).add
    (continuousOn_torusVecH1Sq hT0 hT hv.vecTimeDeriv)).add
    (continuousOn_torusVecH1Sq hT0 hT hE)

/-! ### 2. Differential Energy Inequality for `∂_t ṽ^λ` (eq. (2.47)) -/

section VTimeDerivEstimate

private lemma err_vt_l2_identity {lam μ : ℝ} {D : UnitAddTorus (Fin 3) → ℝ}
    {T₀ TStar : WithTop ℝ} {nLam pLam ΦLam pressLam n p Φ press : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {ELam vLam E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hSol : IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam)
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    {t : ℝ} (ht : t ∈ timeInterval (min T₀ TStar)) :
    (∫ x, vecDot (vecTimeDeriv (errVec vLam v) t x)
        (vecTimeDeriv (vecTimeDeriv (errVec vLam v)) t x)) +
      μ * (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv (errVec vLam v) t x k))) =
      (-∫ x, vecDot (vecTimeDeriv (errVec vLam v) t x)
        (torusAdvect (vecTimeDeriv (errVec vLam v) t) (errVec vLam v t) x)) +
      (-∫ x, vecDot (vecTimeDeriv (errVec vLam v) t x)
        (torusAdvect (vecTimeDeriv v t) (errVec vLam v t) x)) +
      (-∫ x, vecDot (vecTimeDeriv (errVec vLam v) t x)
        (torusAdvect (vecTimeDeriv (errVec vLam v) t) (v t) x)) +
      (-∫ x, vecDot (vecTimeDeriv (errVec vLam v) t x)
        (torusAdvect (errVec vLam v t) (vecTimeDeriv v t) x)) +
      lam ^ 2 * (∫ x, vecDot (vecTimeDeriv (errVec vLam v) t x)
        (vecTimeDeriv (fun s y j ↦ errVec ELam E s y j * torusDiv (E s) y) t x)) +
      lam ^ 2 * (∫ x, vecDot (vecTimeDeriv (errVec vLam v) t x)
        (vecTimeDeriv (fun s y j ↦ E s y j * torusDiv (errVec ELam E s) y) t x)) +
      lam ^ 2 * (∫ x, vecDot (vecTimeDeriv (errVec vLam v) t x)
        (vecTimeDeriv (fun s y j ↦ E s y j * torusDiv (E s) y) t x)) +
      (-∫ x, vecDot (vecTimeDeriv (errVec vLam v) t x)
        (fun k ↦ D x * vecTimeDeriv (errVec ELam E) t x k)) +
      lam ^ 2 * (∫ x, vecDot (vecTimeDeriv (errVec vLam v) t x)
        (vecTimeDeriv (fun s y j ↦
          errVec ELam E s y j * torusDiv (errVec ELam E s) y) t x)) := by
  obtain ⟨ht0, _⟩ := mem_timeInterval_min_iff.1 ht
  have hvT_sm := isSmoothVecOnTimeTorus_errVec hSol.smooth_vLam hLim.smooth_v
  have hET_sm := isSmoothVecOnTimeTorus_errVec hSol.smooth_ELam hLim.smooth_E
  have hπT_sm := isSmoothOnTimeTorus_errScalar hSol.smooth_pressLam hLim.smooth_press
  have hEm := hLim.smooth_E.mono (min_le_left T₀ TStar)
  have hvm := hLim.smooth_v.mono (min_le_left T₀ TStar)
  have hvT_t := hvT_sm.at_time ht
  have hvTt_t := hvT_sm.vecTimeDeriv.at_time ht
  have hvTtt_t := hvT_sm.vecTimeDeriv.vecTimeDeriv.at_time ht
  have hETt_t := hET_sm.vecTimeDeriv.at_time ht
  have hπt_t := hπT_sm.timeDeriv.at_time ht
  have hv_t := hLim.smooth_v.at_time ht0
  have hvt_t := hLim.smooth_v.vecTimeDeriv.at_time ht0
  set vTt := vecTimeDeriv (errVec vLam v) t
  have hadv_self1 : ∫ x, vecDot (vTt x) (torusAdvect (errVec vLam v t) vTt x) = 0 := by
    rw [show (fun x ↦ vecDot (vTt x) (torusAdvect (errVec vLam v t) vTt x)) =
      fun x ↦ vecDot (torusAdvect (errVec vLam v t) vTt x) (vTt x) from
      funext fun x ↦ vecDot_comm _ _]
    exact integral_vecDot_torusAdvect_self_eq_zero hvT_t hvTt_t (err_div_vel_eq hSol hLim ht)
  have hadv_self2 : ∫ x, vecDot (vTt x) (torusAdvect (v t) vTt x) = 0 := by
    rw [show (fun x ↦ vecDot (vTt x) (torusAdvect (v t) vTt x)) =
      fun x ↦ vecDot (torusAdvect (v t) vTt x) (vTt x) from funext fun x ↦ vecDot_comm _ _]
    exact integral_vecDot_torusAdvect_self_eq_zero hv_t hvTt_t (hLim.div_vel_eq ht0)
  have hgrad : ∫ x, vecDot (vTt x) (torusGrad (timeDeriv (errScalar pressLam press) t) x) = 0 :=
    integral_vecDot_torusGrad_eq_zero_of_div_zero hvTt_t hπt_t
      (reduced_err_div_vel_timeDeriv_eq hSol hLim ht)
  have hlap : μ * ∫ x, vecDot (vTt x) (fun k ↦ -torusVecLaplacian vTt x k) =
      μ * (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vTt x k))) := by
    rw [integral_vecDot_neg_torusVecLaplacian hvTt_t]
  set R1 := vecTimeDeriv (fun s y j ↦ errVec ELam E s y j * torusDiv (E s) y) t
  set R2 := vecTimeDeriv (fun s y j ↦ E s y j * torusDiv (errVec ELam E s) y) t
  set R3 := vecTimeDeriv (fun s y j ↦ E s y j * torusDiv (E s) y) t
  set R4 : UnitAddTorus (Fin 3) → Fin 3 → ℝ :=
    fun y k ↦ D y * vecTimeDeriv (errVec ELam E) t y k
  set R5 := vecTimeDeriv (fun s y j ↦ errVec ELam E s y j * torusDiv (errVec ELam E s) y) t
  have sR1 := (isSmoothVecOnTimeTorus_mul_right hET_sm hEm.torusDiv).vecTimeDeriv.at_time ht
  have sR2 := (isSmoothVecOnTimeTorus_mul_right hEm hET_sm.torusDiv).vecTimeDeriv.at_time ht
  have sR3 := (isSmoothVecOnTimeTorus_mul_right hEm hEm.torusDiv).vecTimeDeriv.at_time ht
  have sR4 : IsSmoothTorusVec R4 := hETt_t.scalar_mul hLim.smooth_D
  have sR5 := (isSmoothVecOnTimeTorus_mul_right hET_sm hET_sm.torusDiv).vecTimeDeriv.at_time ht
  have hpde : (fun x ↦ vecDot (vTt x) (vecTimeDeriv (vecTimeDeriv (errVec vLam v)) t x) +
        μ * vecDot (vTt x) (fun k ↦ -torusVecLaplacian vTt x k)) =
      fun x ↦ -(vecDot (vTt x) (torusAdvect (errVec vLam v t) vTt x) +
        vecDot (vTt x) (torusAdvect (v t) vTt x) +
        vecDot (vTt x) (torusGrad (timeDeriv (errScalar pressLam press) t) x)) -
        vecDot (vTt x) (torusAdvect vTt (errVec vLam v t) x) -
        vecDot (vTt x) (torusAdvect (vecTimeDeriv v t) (errVec vLam v t) x) -
        vecDot (vTt x) (torusAdvect vTt (v t) x) -
        vecDot (vTt x) (torusAdvect (errVec vLam v t) (vecTimeDeriv v t) x) +
        lam ^ 2 * vecDot (vTt x) (R1 x) + lam ^ 2 * vecDot (vTt x) (R2 x) +
        lam ^ 2 * vecDot (vTt x) (R3 x) - vecDot (vTt x) (R4 x) +
        lam ^ 2 * vecDot (vTt x) (R5 x) := funext fun x ↦ by
    simp only [vecDot_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 := reduced_err_vel_timeDeriv_eq hSol hLim ht x k
    rw [vecTimeDeriv_torusAdvect hvT_sm hvT_sm ht x k,
      vecTimeDeriv_torusAdvect hvm hvT_sm ht x k,
      vecTimeDeriv_torusAdvect hvT_sm hvm ht x k] at h1
    dsimp only [vTt, R1, R2, R3, R4, R5]
    linear_combination vTt x k * h1
  have hint_eq := congrArg (fun f : UnitAddTorus (Fin 3) → ℝ ↦ ∫ x, f x) hpde
  have iL1 := integrable_of_isSmoothTorus (hvTt_t.vecDot hvTtt_t)
  have iL2' := integrable_of_isSmoothTorus (hvTt_t.vecDot hvTt_t.torusVecLaplacian.neg)
  have iL2 : Integrable (fun x ↦ μ * vecDot (vTt x) (fun k ↦ -torusVecLaplacian vTt x k)) :=
    iL2'.const_mul μ
  have ia1 := integrable_of_isSmoothTorus (hvTt_t.vecDot (hvT_t.torusAdvect hvTt_t))
  have ia2 := integrable_of_isSmoothTorus (hvTt_t.vecDot (hv_t.torusAdvect hvTt_t))
  have ig := integrable_of_isSmoothTorus (hvTt_t.vecDot hπt_t.torusGrad)
  have i0 : Integrable (fun x ↦ -(vecDot (vTt x) (torusAdvect (errVec vLam v t) vTt x) +
      vecDot (vTt x) (torusAdvect (v t) vTt x) +
      vecDot (vTt x) (torusGrad (timeDeriv (errScalar pressLam press) t) x))) :=
    ((ia1.add ia2).add ig).neg
  have ib1 := integrable_of_isSmoothTorus (hvTt_t.vecDot (hvTt_t.torusAdvect hvT_t))
  have ib2 := integrable_of_isSmoothTorus (hvTt_t.vecDot (hvt_t.torusAdvect hvT_t))
  have ib3 := integrable_of_isSmoothTorus (hvTt_t.vecDot (hvTt_t.torusAdvect hv_t))
  have ib4 := integrable_of_isSmoothTorus (hvTt_t.vecDot (hvT_t.torusAdvect hvt_t))
  have ir1' := integrable_of_isSmoothTorus (hvTt_t.vecDot sR1)
  have ir2' := integrable_of_isSmoothTorus (hvTt_t.vecDot sR2)
  have ir3' := integrable_of_isSmoothTorus (hvTt_t.vecDot sR3)
  have ir4 := integrable_of_isSmoothTorus (hvTt_t.vecDot sR4)
  have ir5' := integrable_of_isSmoothTorus (hvTt_t.vecDot sR5)
  have ir1 : Integrable (fun x ↦ lam ^ 2 * vecDot (vTt x) (R1 x)) := ir1'.const_mul (lam ^ 2)
  have ir2 : Integrable (fun x ↦ lam ^ 2 * vecDot (vTt x) (R2 x)) := ir2'.const_mul (lam ^ 2)
  have ir3 : Integrable (fun x ↦ lam ^ 2 * vecDot (vTt x) (R3 x)) := ir3'.const_mul (lam ^ 2)
  have ir5 : Integrable (fun x ↦ lam ^ 2 * vecDot (vTt x) (R5 x)) := ir5'.const_mul (lam ^ 2)
  have hlhs_int :
      (∫ x, vecDot (vTt x) (vecTimeDeriv (vecTimeDeriv (errVec vLam v)) t x) +
        μ * vecDot (vTt x) (fun k ↦ -torusVecLaplacian vTt x k)) =
      (∫ x, vecDot (vTt x) (vecTimeDeriv (vecTimeDeriv (errVec vLam v)) t x)) +
        μ * (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vTt x k))) := by
    calc (∫ x, vecDot (vTt x) (vecTimeDeriv (vecTimeDeriv (errVec vLam v)) t x) +
            μ * vecDot (vTt x) (fun k ↦ -torusVecLaplacian vTt x k))
        = (∫ x, vecDot (vTt x) (vecTimeDeriv (vecTimeDeriv (errVec vLam v)) t x)) +
            ∫ x, μ * vecDot (vTt x) (fun k ↦ -torusVecLaplacian vTt x k) :=
          integral_add iL1 iL2
      _ = _ := by rw [integral_const_mul, hlap]
  have hrhs_int :
      (∫ x, -(vecDot (vTt x) (torusAdvect (errVec vLam v t) vTt x) +
          vecDot (vTt x) (torusAdvect (v t) vTt x) +
          vecDot (vTt x) (torusGrad (timeDeriv (errScalar pressLam press) t) x)) -
          vecDot (vTt x) (torusAdvect vTt (errVec vLam v t) x) -
          vecDot (vTt x) (torusAdvect (vecTimeDeriv v t) (errVec vLam v t) x) -
          vecDot (vTt x) (torusAdvect vTt (v t) x) -
          vecDot (vTt x) (torusAdvect (errVec vLam v t) (vecTimeDeriv v t) x) +
          lam ^ 2 * vecDot (vTt x) (R1 x) + lam ^ 2 * vecDot (vTt x) (R2 x) +
          lam ^ 2 * vecDot (vTt x) (R3 x) - vecDot (vTt x) (R4 x) +
          lam ^ 2 * vecDot (vTt x) (R5 x)) =
      (-∫ x, vecDot (vTt x) (torusAdvect vTt (errVec vLam v t) x)) +
        (-∫ x, vecDot (vTt x) (torusAdvect (vecTimeDeriv v t) (errVec vLam v t) x)) +
        (-∫ x, vecDot (vTt x) (torusAdvect vTt (v t) x)) +
        (-∫ x, vecDot (vTt x) (torusAdvect (errVec vLam v t) (vecTimeDeriv v t) x)) +
        lam ^ 2 * (∫ x, vecDot (vTt x) (R1 x)) + lam ^ 2 * (∫ x, vecDot (vTt x) (R2 x)) +
        lam ^ 2 * (∫ x, vecDot (vTt x) (R3 x)) + (-∫ x, vecDot (vTt x) (R4 x)) +
        lam ^ 2 * (∫ x, vecDot (vTt x) (R5 x)) := by
      have hr9 := integral_add
        ((((((((i0.sub ib1).sub ib2).sub ib3).sub ib4).add ir1).add ir2).add ir3).sub ir4) ir5
      have hr8 := integral_sub
        (((((((i0.sub ib1).sub ib2).sub ib3).sub ib4).add ir1).add ir2).add ir3) ir4
      have hr7 := integral_add ((((((i0.sub ib1).sub ib2).sub ib3).sub ib4).add ir1).add ir2) ir3
      have hr6 := integral_add (((((i0.sub ib1).sub ib2).sub ib3).sub ib4).add ir1) ir2
      have hr5 := integral_add ((((i0.sub ib1).sub ib2).sub ib3).sub ib4) ir1
      have hr4 := integral_sub (((i0.sub ib1).sub ib2).sub ib3) ib4
      have hr3 := integral_sub ((i0.sub ib1).sub ib2) ib3
      have hr2 := integral_sub (i0.sub ib1) ib2
      have hr1 := integral_sub i0 ib1
      have hia := integral_add (ia1.add ia2) ig
      have hia12 := integral_add ia1 ia2
      simp only [Pi.sub_apply, Pi.add_apply] at hr9 hr8 hr7 hr6 hr5 hr4 hr3 hr2 hr1 hia hia12
      rw [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, integral_neg,
        hia, hia12, hadv_self1, hadv_self2, hgrad,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
      ring
  rw [hlhs_int, hrhs_int] at hint_eq
  dsimp only [vTt, R1, R2, R3, R4, R5] at hint_eq ⊢
  linarith only [hint_eq]

/-- Differential `L^2` energy inequality for `∂_t ṽ^λ` on `[0, T]` (eq. (2.47)). -/
theorem err_vt_l2_deriv_le
    {μ : ℝ} {D : UnitAddTorus (Fin 3) → ℝ} {T₀ : WithTop ℝ}
    {n p Φ press : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    {T : ℝ}
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    (hT : (T : WithTop ℝ) < T₀) :
    ∃ K > 0,
      ∀ {lam : ℝ} {TStar : WithTop ℝ}
        {nLam pLam ΦLam pressLam : ℝ → UnitAddTorus (Fin 3) → ℝ}
        {ELam vLam : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ},
        IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam →
        (T : WithTop ℝ) < TStar →
        ∀ t ∈ Set.Icc 0 T,
          2 * (∫ x : UnitAddTorus (Fin 3),
              vecDot (vecTimeDeriv (errVec vLam v) t x)
                (vecTimeDeriv (vecTimeDeriv (errVec vLam v)) t x)) +
            μ * (∑ k : Fin 3, torusVecL2Sq
              (torusGrad (fun x ↦ vecTimeDeriv (errVec vLam v) t x k))) ≤
          K * (torusVecL2Sq (errVec vLam v t) +
            (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ errVec vLam v t x k))) +
            torusVecL2Sq (vecTimeDeriv (errVec vLam v) t) +
            torusVecL2Sq (errVec ELam E t) +
            torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
            lam ^ 4 * (torusVecL2Sq (errVec ELam E t) +
              torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
              torusL2Sq (torusDiv (errVec ELam E t)) +
              torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t))) +
            (weightedNormSq lam (errTotalDensity nLam pLam n p)
              (errVec ELam E) (errVec vLam v) t) ^ 2 +
            lam ^ 4) := by
  by_cases hT0 : 0 ≤ T
  · obtain ⟨bg⟩ := get_lowOrderTimeBgBounds hLim hT0 hT
    let B := bg.B
    have hB_ge : 1 ≤ B := bg.hB
    let C3 : ℝ := max 1
      (12 * B ^ 4 * (torusL2Sq (fun _ ↦ 1) + 2) + 9 * (sobolevProductConst + sobolevSupConst))
    have hC3_pos : 0 < C3 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨C3, hC3_pos, ?_⟩
    intro lam TStar nLam pLam ΦLam pressLam ELam vLam hSol hTStar t htIcc
    have ht : t ∈ timeInterval (min T₀ TStar) :=
      Icc_subset_timeInterval (lt_min hT hTStar) htIcc
    obtain ⟨ht0, _⟩ := mem_timeInterval_min_iff.1 ht
    have hvT_sm := isSmoothVecOnTimeTorus_errVec hSol.smooth_vLam hLim.smooth_v
    have hET_sm := isSmoothVecOnTimeTorus_errVec hSol.smooth_ELam hLim.smooth_E
    have hEm := hLim.smooth_E.mono (min_le_left T₀ TStar)
    have hvm := hLim.smooth_v.mono (min_le_left T₀ TStar)
    have hvT_t := hvT_sm.at_time ht
    have hvTt_t := hvT_sm.vecTimeDeriv.at_time ht
    have hET_t := hET_sm.at_time ht
    have hETt_t := hET_sm.vecTimeDeriv.at_time ht
    have hv_t := hLim.smooth_v.at_time ht0
    have hvt_t := hLim.smooth_v.vecTimeDeriv.at_time ht0
    have hε : (0 : ℝ) < 1 / 2 := by norm_num
    have h4ε : (1 : ℝ) / (4 * (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    have h1 :=
      (neg_le_abs _).trans (integral_vecDot_le_eps_add hvTt_t (hvTt_t.torusAdvect hvT_t) hε)
    have h1b := nonlin_advect_vt_gradv_le
      (lam := lam) (z := errTotalDensity nLam pLam n p) (ETil := errVec ELam E) hvT_t hvTt_t
    have h2 := (neg_le_abs _).trans (integral_vecDot_le_eps_add hvTt_t (hvt_t.torusAdvect hvT_t) hε)
    have h2b := torusVecL2Sq_advect_bounded_left hvt_t hvT_t (bg.hvt t htIcc)
    have h3 := (neg_le_abs _).trans (integral_vecDot_le_eps_add hvTt_t (hvTt_t.torusAdvect hv_t) hε)
    have h3b := torusVecL2Sq_advect_bounded_right hvTt_t hv_t (bg.hgradv t htIcc)
    have h4 := (neg_le_abs _).trans (integral_vecDot_le_eps_add hvTt_t (hvT_t.torusAdvect hvt_t) hε)
    have h4b := torusVecL2Sq_advect_bounded_right hvT_t hvt_t (bg.hgradvt t htIcc)
    have h5 := lam_sq_integral_vecDot_le_eps_add hvTt_t
      ((isSmoothVecOnTimeTorus_mul_right hET_sm hEm.torusDiv).vecTimeDeriv.at_time ht) lam hε
    have h5b := torusVecL2Sq_timeDeriv_vec_mul_bounded_right hET_sm hEm.torusDiv ht
      (bg.hdE t htIcc) (fun x ↦ by rw [timeDeriv_torusDiv hEm ht x]; exact bg.hdEt t htIcc x)
    have h6 := lam_sq_integral_vecDot_le_eps_add hvTt_t
      ((isSmoothVecOnTimeTorus_mul_right hEm hET_sm.torusDiv).vecTimeDeriv.at_time ht) lam hε
    have h6b := torusVecL2Sq_timeDeriv_vec_mul_bounded_left hEm hET_sm.torusDiv ht
      (bg.hE t htIcc) (bg.hEt t htIcc)
    rw [show timeDeriv (fun s ↦ torusDiv (errVec ELam E s)) t =
        torusDiv (vecTimeDeriv (errVec ELam E) t) from
      funext fun x ↦ timeDeriv_torusDiv hET_sm ht x] at h6b
    have h7 := lam_sq_integral_vecDot_le_eps_add hvTt_t
      ((isSmoothVecOnTimeTorus_mul_right hEm hEm.torusDiv).vecTimeDeriv.at_time ht) lam hε
    have h7b := torusVecL2Sq_timeDeriv_vec_mul_both_bounded hEm hEm.torusDiv ht (by positivity)
      (bg.hE t htIcc) (bg.hEt t htIcc) (bg.hdE t htIcc)
      (fun x ↦ by rw [timeDeriv_torusDiv hEm ht x]; exact bg.hdEt t htIcc x)
    have h8 := (neg_le_abs _).trans
      (integral_vecDot_le_eps_add hvTt_t (hETt_t.scalar_mul hLim.smooth_D) hε)
    have h8b := torusVecL2Sq_scalar_mul_bounded_le hLim.smooth_D hETt_t bg.hD
    have h9 := lam_sq_integral_vecDot_le_eps_add hvTt_t
      ((isSmoothVecOnTimeTorus_mul_right hET_sm hET_sm.torusDiv).vecTimeDeriv.at_time ht) lam hε
    have h9b : lam ^ 4 * torusVecL2Sq
        (vecTimeDeriv (fun s y j ↦ errVec ELam E s y j * torusDiv (errVec ELam E s) y) t) ≤
        6 * (sobolevProductConst + sobolevSupConst) *
          (weightedNormSq lam (errTotalDensity nLam pLam n p)
            (errVec ELam E) (errVec vLam v) t) ^ 2 := by
      let F9 : UnitAddTorus (Fin 3) → Fin 3 → ℝ := fun x j ↦
        vecTimeDeriv (errVec ELam E) t x j * torusDiv (errVec ELam E t) x +
          errVec ELam E t x j * torusDiv (vecTimeDeriv (errVec ELam E) t) x
      have heq : vecTimeDeriv (fun s y j ↦
            errVec ELam E s y j * torusDiv (errVec ELam E s) y) t = F9 :=
        funext fun x ↦ funext fun j ↦ by
          rw [vecTimeDeriv_vec_mul_scalar hET_sm hET_sm.torusDiv ht x j,
            timeDeriv_torusDiv hET_sm ht x]
      rw [heq]
      have hraw := nonlin_vec_divE_timeDeriv_le
        (z := errTotalDensity nLam pLam n p) (vTil := errVec vLam v)
        hET_t hETt_t hET_t hETt_t (sq_nonneg lam) (sq_nonneg lam)
        lam_sq_torusVecH2Sq_E_le_weightedNormSq
        lam_sq_torusVecH1Sq_Et_le_weightedNormSq
      have hmul : lam ^ 2 * (lam ^ 4 * torusVecL2Sq F9) ≤
          lam ^ 2 * (6 * (sobolevProductConst + sobolevSupConst) *
            (weightedNormSq lam (errTotalDensity nLam pLam n p)
              (errVec ELam E) (errVec vLam v) t) ^ 2) := by
        calc lam ^ 2 * (lam ^ 4 * torusVecL2Sq F9)
            = lam ^ 2 * lam ^ 2 * (lam ^ 2 * torusVecL2Sq F9) := by ring
          _ ≤ (lam ^ 2 * sobolevProductConst + lam ^ 2 * sobolevSupConst) *
                (6 * (weightedNormSq lam (errTotalDensity nLam pLam n p)
                  (errVec ELam E) (errVec vLam v) t) ^ 2) := hraw
          _ = lam ^ 2 * (6 * (sobolevProductConst + sobolevSupConst) *
                (weightedNormSq lam (errTotalDensity nLam pLam n p)
                  (errVec ELam E) (errVec vLam v) t) ^ 2) := by ring
      exact le_of_mul_le_mul_left hmul (sq_pos_of_pos hSol.lam_pos)
    rw [h4ε] at h1 h2 h3 h4 h5 h6 h7 h8 h9
    have hid := err_vt_l2_identity hSol hLim ht
    have h_visc : 0 ≤ μ * (∑ k : Fin 3, torusVecL2Sq
        (torusGrad (fun x ↦ vecTimeDeriv (errVec vLam v) t x k))) :=
      mul_nonneg hSol.mu_pos.le (Finset.sum_nonneg fun _ _ ↦ torusVecL2Sq_nonneg _)
    have hB2_ge : 1 ≤ B ^ 2 := by rw [sq]; nlinarith only [hB_ge]
    have hB4_ge : B ^ 2 ≤ B ^ 4 := by
      have h4 : B ^ 4 = B ^ 2 * B ^ 2 := by ring
      nlinarith only [h4, hB2_ge, sq_nonneg B]
    have hB4_ge1 : 1 ≤ B ^ 4 := hB2_ge.trans hB4_ge
    have hL1_nn := torusL2Sq_nonneg (fun _ : UnitAddTorus (Fin 3) ↦ (1 : ℝ))
    have hCS_nn := sobolevProductConst_pos.le
    have hCSp_nn := sobolevSupConst_pos.le
    have hlam4 : 0 ≤ lam ^ 4 := by positivity
    have h_l2v := torusVecL2Sq_nonneg (errVec vLam v t)
    have h_gv : 0 ≤ ∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ errVec vLam v t x k)) :=
      Finset.sum_nonneg fun _ _ ↦ torusVecL2Sq_nonneg _
    have h_l2vt := torusVecL2Sq_nonneg (vecTimeDeriv (errVec vLam v) t)
    have h_l2E := torusVecL2Sq_nonneg (errVec ELam E t)
    have h_l2Et := torusVecL2Sq_nonneg (vecTimeDeriv (errVec ELam E) t)
    have h_divE := torusL2Sq_nonneg (torusDiv (errVec ELam E t))
    have h_divEt := torusL2Sq_nonneg (torusDiv (vecTimeDeriv (errVec ELam E) t))
    have h_W2 : 0 ≤ (weightedNormSq lam (errTotalDensity nLam pLam n p)
        (errVec ELam E) (errVec vLam v) t) ^ 2 := sq_nonneg _
    have hm5 := mul_le_mul_of_nonneg_left h5b hlam4
    have hm6 := mul_le_mul_of_nonneg_left h6b hlam4
    have hm7 := mul_le_mul_of_nonneg_left h7b hlam4
    have hC3_ge : 12 * B ^ 4 * (torusL2Sq (fun _ ↦ 1) + 2) +
        9 * (sobolevProductConst + sobolevSupConst) ≤ C3 := le_max_right _ _
    have h24_le : 24 * B ^ 4 ≤ 12 * B ^ 4 * (torusL2Sq (fun _ ↦ 1) + 2) := by
      have hm := mul_le_mul_of_nonneg_left
        (show (2 : ℝ) ≤ torusL2Sq (fun _ ↦ 1) + 2 by linarith only [hL1_nn])
        (by positivity : 0 ≤ 12 * B ^ 4)
      linarith only [hm]
    have hnl_nn : 0 ≤ 9 * (sobolevProductConst + sobolevSupConst) := by
      linarith only [hCS_nn, hCSp_nn]
    have c_vt : 9 + 9 * B ^ 2 ≤ C3 := by
      linarith only [hB2_ge, hB4_ge, h24_le, hC3_ge, hnl_nn]
    have c_b2 : 9 * B ^ 2 ≤ C3 := by
      linarith only [hB4_ge, h24_le, hC3_ge, hnl_nn, sq_nonneg B]
    have c_l4 : 6 * B ^ 2 ≤ C3 := by
      linarith only [hB4_ge, h24_le, hC3_ge, hnl_nn, sq_nonneg B]
    have c_w2 : 9 * (sobolevProductConst + sobolevSupConst) ≤ C3 := by
      have : 0 ≤ 12 * B ^ 4 * (torusL2Sq (fun _ ↦ 1) + 2) :=
        mul_nonneg (by positivity) (by linarith only [hL1_nn])
      linarith only [this, hC3_ge]
    have c_const : 12 * B ^ 4 * torusL2Sq (fun _ ↦ 1) ≤ C3 := by
      have : 0 ≤ 12 * B ^ 4 := by positivity
      linarith only [this, hC3_ge, hnl_nn]
    have hb_gv : 3 * B ^ 2 * (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ errVec vLam v t x k))) ≤
        9 * B ^ 2 * (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ errVec vLam v t x k))) :=
      mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg B]) h_gv
    have hb_Et : B ^ 2 * torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) ≤
        9 * B ^ 2 * torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) :=
      mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg B]) h_l2Et
    have hb_E0 : 0 ≤ C3 * torusVecL2Sq (errVec ELam E t) := mul_nonneg hC3_pos.le h_l2E
    have hb_l4_1 : 2 * B ^ 2 * (lam ^ 4 * (torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
          torusVecL2Sq (errVec ELam E t))) +
        6 * B ^ 2 * (lam ^ 4 * (torusL2Sq (torusDiv (errVec ELam E t)) +
          torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t)))) ≤
        6 * B ^ 2 * (lam ^ 4 * (torusVecL2Sq (errVec ELam E t) +
          torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
          torusL2Sq (torusDiv (errVec ELam E t)) +
          torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t)))) := by
      have hm := mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg B] : 2 * B ^ 2 ≤ 6 * B ^ 2)
        (mul_nonneg hlam4 (add_nonneg h_l2Et h_l2E))
      linarith only [hm,
        show 6 * B ^ 2 * (lam ^ 4 * (torusVecL2Sq (errVec ELam E t) +
            torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
            torusL2Sq (torusDiv (errVec ELam E t)) +
            torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t)))) =
          6 * B ^ 2 * (lam ^ 4 * (torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
            torusVecL2Sq (errVec ELam E t))) +
          6 * B ^ 2 * (lam ^ 4 * (torusL2Sq (torusDiv (errVec ELam E t)) +
            torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t)))) by ring]
    have hb_w2_s : 3 * sobolevProductConst * (weightedNormSq lam (errTotalDensity nLam pLam n p)
          (errVec ELam E) (errVec vLam v) t) ^ 2 +
        6 * (sobolevProductConst + sobolevSupConst) * (weightedNormSq lam
          (errTotalDensity nLam pLam n p) (errVec ELam E) (errVec vLam v) t) ^ 2 ≤
        9 * (sobolevProductConst + sobolevSupConst) * (weightedNormSq lam
          (errTotalDensity nLam pLam n p) (errVec ELam E) (errVec vLam v) t) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right hCSp_nn h_W2
      linarith only [hm]
    have bv := mul_le_mul_of_nonneg_right c_b2 h_l2v
    have bgv := mul_le_mul_of_nonneg_right c_b2 h_gv
    have bvt := mul_le_mul_of_nonneg_right c_vt h_l2vt
    have bEt := mul_le_mul_of_nonneg_right c_b2 h_l2Et
    have bl4 := mul_le_mul_of_nonneg_right c_l4
      (mul_nonneg hlam4 (add_nonneg (add_nonneg h_l2E h_l2Et) (add_nonneg h_divE h_divEt)))
    have bw2 := mul_le_mul_of_nonneg_right c_w2 h_W2
    have bc := mul_le_mul_of_nonneg_right c_const hlam4
    have hid2 := congrArg (2 * ·) hid
    have h1' := mul_le_mul_of_nonneg_left h1 zero_le_two
    have h2' := mul_le_mul_of_nonneg_left h2 zero_le_two
    have h3' := mul_le_mul_of_nonneg_left h3 zero_le_two
    have h4' := mul_le_mul_of_nonneg_left h4 zero_le_two
    have h5' := mul_le_mul_of_nonneg_left h5 zero_le_two
    have h6' := mul_le_mul_of_nonneg_left h6 zero_le_two
    have h7' := mul_le_mul_of_nonneg_left h7 zero_le_two
    have h8' := mul_le_mul_of_nonneg_left h8 zero_le_two
    have h9' := mul_le_mul_of_nonneg_left h9 zero_le_two
    linarith only [hid2, h_visc, h1', h1b, h2', h2b, h3', h3b, h4', h4b, h5', hm5,
      h6', hm6, h7', hm7, h8', h8b, h9', h9b, hb_gv, hb_Et, hb_E0, hb_l4_1, hb_w2_s,
      bv, bgv, bvt, bEt, bl4, bw2, bc,
      show 2 * (μ * ∑ k : Fin 3,
            torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv (errVec vLam v) t x k))) =
          μ * (∑ k : Fin 3,
            torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv (errVec vLam v) t x k))) +
          μ * (∑ k : Fin 3,
            torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv (errVec vLam v) t x k))) by ring,
      show C3 * (torusVecL2Sq (errVec vLam v t) +
          (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ errVec vLam v t x k))) +
          torusVecL2Sq (vecTimeDeriv (errVec vLam v) t) +
          torusVecL2Sq (errVec ELam E t) + torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
          lam ^ 4 * (torusVecL2Sq (errVec ELam E t) +
            torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
            torusL2Sq (torusDiv (errVec ELam E t)) +
            torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t))) +
          (weightedNormSq lam (errTotalDensity nLam pLam n p)
            (errVec ELam E) (errVec vLam v) t) ^ 2 + lam ^ 4) =
        C3 * torusVecL2Sq (errVec vLam v t) +
        C3 * (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ errVec vLam v t x k))) +
        C3 * torusVecL2Sq (vecTimeDeriv (errVec vLam v) t) +
        C3 * torusVecL2Sq (errVec ELam E t) + C3 * torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
        C3 * (lam ^ 4 * (torusVecL2Sq (errVec ELam E t) +
          torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
          torusL2Sq (torusDiv (errVec ELam E t)) +
          torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t)))) +
        C3 * (weightedNormSq lam (errTotalDensity nLam pLam n p)
          (errVec ELam E) (errVec vLam v) t) ^ 2 + C3 * lam ^ 4 by ring]
  · refine ⟨1, zero_lt_one, fun {_ _ _ _ _ _ _ _} _ _ _ ht ↦
      False.elim (hT0 (le_trans ht.1 ht.2))⟩

end VTimeDerivEstimate

/-! ### 3. Combined Time-Derivative Differential Inequality and Lemma 2.3 (eq. (2.30)) -/

section CombinedTimeDerivEstimates

private lemma lemma_2_3_diff_ineq {μ κ₀ : ℝ} {D : UnitAddTorus (Fin 3) → ℝ} {T₀ : WithTop ℝ}
    {n p Φ press : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ} {T : ℝ}
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    (hκ₀ : ∀ s ∈ timeInterval T₀, ∀ x, κ₀ ≤ n s x + p s x) (hκ₀_pos : 0 < κ₀)
    (hT : (T : WithTop ℝ) < T₀) :
    ∃ δ₃ > 0, ∃ δ₄ > 0, ∃ c₅ > 0, ∃ K₂ > 0, ∃ lam₀ > 0,
      ∀ {lam : ℝ} {TStar : WithTop ℝ} {nLam pLam ΦLam pressLam : ℝ → UnitAddTorus (Fin 3) → ℝ}
        {ELam vLam : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ},
        IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam →
        lam ≤ lam₀ → (T : WithTop ℝ) < TStar →
        ∀ t ∈ Set.Icc 0 T,
          (δ₃ * (2 * ∫ x, timeDeriv (errTotalDensity nLam pLam n p) t x *
              timeDeriv (timeDeriv (errTotalDensity nLam pLam n p)) t x) +
            δ₄ * (2 * ∫ x, vecDot (vecTimeDeriv (errVec vLam v) t x)
              (vecTimeDeriv (vecTimeDeriv (errVec vLam v)) t x)) +
            lam ^ 2 * (2 * ∫ x, vecDot (vecTimeDeriv (errVec ELam E) t x)
              (vecTimeDeriv (vecTimeDeriv (errVec ELam E)) t x))) +
          c₅ * (torusVecL2Sq (torusGrad (timeDeriv (errTotalDensity nLam pLam n p) t)) +
            (∑ k : Fin 3, torusVecL2Sq
              (torusGrad (fun x ↦ vecTimeDeriv (errVec vLam v) t x k))) +
            torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
            lam ^ 2 * torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t))) ≤
          K₂ * (torusL2Sq (errTotalDensity nLam pLam n p t) +
            torusL2Sq (timeDeriv (errTotalDensity nLam pLam n p) t) +
            torusVecL2Sq (errVec vLam v t) +
            torusVecL2Sq (vecTimeDeriv (errVec vLam v) t) +
            (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ errVec vLam v t x k))) +
            torusVecL2Sq (errVec ELam E t) +
            torusL2Sq (torusDiv (errVec ELam E t))) +
          K₂ * ((weightedNormSq lam (errTotalDensity nLam pLam n p)
            (errVec ELam E) (errVec vLam v) t) ^ 2 +
            weightedNormSq lam (errTotalDensity nLam pLam n p)
              (errVec ELam E) (errVec vLam v) t *
              torusVecL2Sq (vecTimeDeriv (errVec ELam E) t)) +
          K₂ * lam ^ 4 := by
  obtain ⟨Cz, hCz_pos, hz_all⟩ := err_zt_l2_deriv_le hLim hT
  obtain ⟨CE, hCE_pos, lamE, hlamE_pos, hE_all⟩ :=
    err_et_l2_deriv_le hLim hκ₀ hκ₀_pos hT
  obtain ⟨Cv, hCv_pos, hv_all⟩ := err_vt_l2_deriv_le hLim hT
  let δ₃ : ℝ := min 1 (κ₀ / (8 * Cz))
  let δ₄ : ℝ := min 1 (κ₀ / (8 * Cv))
  let c₅ : ℝ := min (min δ₃ (δ₄ * μ)) (min (κ₀ / 2) 1)
  let K₂ : ℝ := δ₃ * Cz + 2 * CE + 2 * δ₄ * Cv
  let lam₀ : ℝ := min (min lamE 1) (Real.sqrt (1 / K₂))
  have hδ₃_pos : 0 < δ₃ := lt_min zero_lt_one (by positivity)
  have hδ₄_pos : 0 < δ₄ := lt_min zero_lt_one (by positivity)
  have hc₅_pos : 0 < c₅ := lt_min
    (lt_min hδ₃_pos (mul_pos hδ₄_pos hLim.mu_pos)) (lt_min (by positivity) zero_lt_one)
  have hK₂_pos : 0 < K₂ := by positivity
  have hlam₀_pos : 0 < lam₀ :=
    lt_min (lt_min hlamE_pos zero_lt_one) (Real.sqrt_pos.2 (by positivity))
  refine ⟨δ₃, hδ₃_pos, δ₄, hδ₄_pos, c₅, hc₅_pos, K₂, hK₂_pos, lam₀, hlam₀_pos, ?_⟩
  intro lam TStar nLam pLam ΦLam pressLam ELam vLam hSol hlam hTStar t ht
  have hz_ineq := hz_all hSol hTStar t ht
  have hE_ineq := hE_all hSol (hlam.trans ((min_le_left _ _).trans (min_le_left _ _))) hTStar t ht
  have hv_ineq := hv_all hSol hTStar t ht
  have hlam_nn : 0 ≤ lam := hSol.lam_pos.le
  have hlam2_le1 : lam ^ 2 ≤ 1 := by
    have h1 : lam ≤ 1 := hlam.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hpow := pow_le_pow_left₀ hlam_nn h1 2
    linarith only [hpow]
  have hlam4_le1 : lam ^ 4 ≤ 1 := by
    have hsq : lam ^ 4 = (lam ^ 2) ^ 2 := by ring
    have hpow := pow_le_pow_left₀ (sq_nonneg lam) hlam2_le1 2
    linarith only [hsq, hpow]
  have hK₂_lam2 : K₂ * lam ^ 2 ≤ 1 := by
    have hpow := pow_le_pow_left₀ hlam_nn (hlam.trans (min_le_right _ _)) 2
    rw [Real.sq_sqrt (by positivity), le_div_iff₀ hK₂_pos] at hpow
    linarith only [hpow]
  have hδ₃Cz_k : δ₃ * (8 * Cz) ≤ κ₀ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hδ₄Cv_k : δ₄ * (8 * Cv) ≤ κ₀ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hc₅_1 : c₅ ≤ δ₃ := (min_le_left _ _).trans (min_le_left _ _)
  have hc₅_2 : c₅ ≤ δ₄ * μ := (min_le_left _ _).trans (min_le_right _ _)
  have hc₅_3 : c₅ ≤ κ₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hc₅_4 : c₅ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have h_gz := torusVecL2Sq_nonneg (torusGrad (timeDeriv (errTotalDensity nLam pLam n p) t))
  have h_gv : 0 ≤ ∑ k : Fin 3, torusVecL2Sq
      (torusGrad (fun x ↦ vecTimeDeriv (errVec vLam v) t x k)) :=
    Finset.sum_nonneg fun _ _ ↦ torusVecL2Sq_nonneg _
  have h_l2z := torusL2Sq_nonneg (errTotalDensity nLam pLam n p t)
  have h_l2zt := torusL2Sq_nonneg (timeDeriv (errTotalDensity nLam pLam n p) t)
  have h_l2v := torusVecL2Sq_nonneg (errVec vLam v t)
  have h_l2vt := torusVecL2Sq_nonneg (vecTimeDeriv (errVec vLam v) t)
  have h_gv0 : 0 ≤ ∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ errVec vLam v t x k)) :=
    Finset.sum_nonneg fun _ _ ↦ torusVecL2Sq_nonneg _
  have h_l2E := torusVecL2Sq_nonneg (errVec ELam E t)
  have h_l2Et := torusVecL2Sq_nonneg (vecTimeDeriv (errVec ELam E) t)
  have h_divE := torusL2Sq_nonneg (torusDiv (errVec ELam E t))
  have h_divEt := torusL2Sq_nonneg (torusDiv (vecTimeDeriv (errVec ELam E) t))
  have h_W2 : 0 ≤ (weightedNormSq lam (errTotalDensity nLam pLam n p)
      (errVec ELam E) (errVec vLam v) t) ^ 2 := sq_nonneg _
  have h_WEt : 0 ≤ weightedNormSq lam (errTotalDensity nLam pLam n p)
      (errVec ELam E) (errVec vLam v) t * torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) :=
    mul_nonneg (weightedNormSq_nonneg _ _ _ _ _) h_l2Et
  have hlam2 : 0 ≤ lam ^ 2 := sq_nonneg lam
  have hlam4 : 0 ≤ lam ^ 4 := by positivity
  have h_d3Cz : 0 ≤ δ₃ * Cz := by positivity
  have h_d4Cv : 0 ≤ δ₄ * Cv := by positivity
  have h1a := mul_le_mul_of_nonneg_left (show 1 + lam ^ 4 ≤ 2 by linarith only [hlam4_le1]) h_d3Cz
  have h1b := mul_le_mul_of_nonneg_left (show 1 + lam ^ 4 ≤ 2 by linarith only [hlam4_le1]) h_d4Cv
  have h1c :=
    mul_le_mul_of_nonneg_left (show 1 + lam ^ 4 ≤ 2 by linarith only [hlam4_le1]) hCE_pos.le
  have h1d := mul_le_mul_of_nonneg_left hlam4_le1 h_d3Cz
  have h1e := mul_le_mul_of_nonneg_left hlam4_le1
    (by linarith only [h_d3Cz, hCE_pos.le, h_d4Cv] : 0 ≤ δ₃ * Cz + CE + δ₄ * Cv)
  have h_Et_abs := mul_le_mul_of_nonneg_right
    (by linarith only [h1a, h1b, hδ₃Cz_k, hδ₄Cv_k] :
      δ₃ * Cz * (1 + lam ^ 4) + δ₄ * Cv * (1 + lam ^ 4) ≤ κ₀ / 2) h_l2Et
  have h_dEt_abs : (δ₃ * Cz + CE + δ₄ * Cv) *
      (lam ^ 4 * torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t))) ≤
      1 * (lam ^ 2 * torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t))) := by
    have hcoeff : (δ₃ * Cz + CE + δ₄ * Cv) * lam ^ 2 ≤ 1 := by
      have hle : δ₃ * Cz + CE + δ₄ * Cv ≤ K₂ := by
        have := hCE_pos.le
        dsimp only [K₂]; linarith only [h_d4Cv, ‹0 ≤ CE›]
      have hm := mul_le_mul_of_nonneg_right hle hlam2
      linarith only [hm, hK₂_lam2]
    have hm := mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hlam2 h_divEt)
    linarith only [hm, show (δ₃ * Cz + CE + δ₄ * Cv) *
        (lam ^ 4 * torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t))) =
      ((δ₃ * Cz + CE + δ₄ * Cv) * lam ^ 2) *
        (lam ^ 2 * torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t))) by ring]
  have b_z := mul_le_mul_of_nonneg_right
    (by dsimp only [K₂]; linarith only [h_d4Cv, hCE_pos.le] : δ₃ * Cz + CE ≤ K₂)
    (add_nonneg h_l2z h_l2zt)
  have b_v := mul_le_mul_of_nonneg_right
    (by dsimp only [K₂]; linarith only [h1c, h_d4Cv] :
      δ₃ * Cz + CE * (1 + lam ^ 4) + δ₄ * Cv ≤ K₂) (add_nonneg h_l2v h_l2vt)
  have b_gv := mul_le_mul_of_nonneg_right
    (by dsimp only [K₂]; linarith only [h_d3Cz, hCE_pos.le, h_d4Cv] : δ₄ * Cv ≤ K₂) h_gv0
  have b_E := mul_le_mul_of_nonneg_right
    (by dsimp only [K₂]; linarith only [h1d, h1b, hCE_pos.le] :
      δ₃ * Cz * lam ^ 4 + CE + δ₄ * Cv * (1 + lam ^ 4) ≤ K₂) h_l2E
  have b_dE := mul_le_mul_of_nonneg_right
    (by dsimp only [K₂]; linarith only [h1e, h_d4Cv, hCE_pos.le] :
      (δ₃ * Cz + CE + δ₄ * Cv) * lam ^ 4 ≤ K₂) h_divE
  have b_nl := mul_le_mul_of_nonneg_right
    (by dsimp only [K₂]; linarith only [h_d4Cv, hCE_pos.le] :
      δ₃ * Cz + CE + δ₄ * Cv ≤ K₂) (add_nonneg h_W2 h_WEt)
  have b_l4 := mul_le_mul_of_nonneg_right
    (by dsimp only [K₂]; linarith only [h_d4Cv, hCE_pos.le] :
      δ₃ * Cz + CE + δ₄ * Cv ≤ K₂) hlam4
  have h_c5_bd : c₅ * (torusVecL2Sq (torusGrad (timeDeriv (errTotalDensity nLam pLam n p) t)) +
      (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv (errVec vLam v) t x k))) +
      torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
      lam ^ 2 * torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t))) ≤
      δ₃ * torusVecL2Sq (torusGrad (timeDeriv (errTotalDensity nLam pLam n p) t)) +
      δ₄ * (μ * ∑ k : Fin 3,
        torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv (errVec vLam v) t x k))) +
      (κ₀ / 2) * torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
      1 * (lam ^ 2 * torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t))) := by
    have h1 := mul_le_mul_of_nonneg_right hc₅_1 h_gz
    have h2 : c₅ * (∑ k : Fin 3,
          torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv (errVec vLam v) t x k))) ≤
        δ₄ * (μ * ∑ k : Fin 3,
          torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv (errVec vLam v) t x k))) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc₅_2 h_gv
    have h3 := mul_le_mul_of_nonneg_right hc₅_3 h_l2Et
    have h4 := mul_le_mul_of_nonneg_right hc₅_4 (mul_nonneg hlam2 h_divEt)
    linarith only [h1, h2, h3, h4]
  have h_nl_slack : 0 ≤ (δ₃ * Cz + δ₄ * Cv) *
      (weightedNormSq lam (errTotalDensity nLam pLam n p) (errVec ELam E) (errVec vLam v) t *
        torusVecL2Sq (vecTimeDeriv (errVec ELam E) t)) :=
    mul_nonneg (add_nonneg h_d3Cz h_d4Cv) h_WEt
  have hz_m := mul_le_mul_of_nonneg_left hz_ineq hδ₃_pos.le
  have hv_m := mul_le_mul_of_nonneg_left hv_ineq hδ₄_pos.le
  let z2 := torusL2Sq (errTotalDensity nLam pLam n p t)
  let zt2 := torusL2Sq (timeDeriv (errTotalDensity nLam pLam n p) t)
  let v2 := torusVecL2Sq (errVec vLam v t)
  let vt2 := torusVecL2Sq (vecTimeDeriv (errVec vLam v) t)
  let gv2 := ∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ errVec vLam v t x k))
  let E2 := torusVecL2Sq (errVec ELam E t)
  let Et2 := torusVecL2Sq (vecTimeDeriv (errVec ELam E) t)
  let dE2 := torusL2Sq (torusDiv (errVec ELam E t))
  let dEt2 := torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t))
  let Wval := weightedNormSq lam (errTotalDensity nLam pLam n p) (errVec ELam E) (errVec vLam v) t
  have hsum_rhs :
      δ₃ * (Cz * (Et2 + v2 + vt2 + z2 + zt2 + lam ^ 4 * (E2 + Et2 + dE2 + dEt2) +
          Wval ^ 2 + lam ^ 4)) +
        δ₄ * (Cv * (v2 + gv2 + vt2 + E2 + Et2 + lam ^ 4 * (E2 + Et2 + dE2 + dEt2) +
          Wval ^ 2 + lam ^ 4)) +
        CE * (z2 + zt2 + v2 + vt2 + E2 + lam ^ 4 * (dE2 + dEt2 + v2 + vt2) +
          Wval ^ 2 + Wval * Et2 + lam ^ 4) ≤
      (κ₀ / 2) * Et2 + 1 * (lam ^ 2 * dEt2) +
        K₂ * (z2 + zt2 + v2 + vt2 + gv2 + E2 + dE2) +
        K₂ * (Wval ^ 2 + Wval * Et2) + K₂ * lam ^ 4 := by
    dsimp only [z2, zt2, v2, vt2, gv2, E2, Et2, dE2, dEt2, Wval]
    linarith only [h_Et_abs, h_dEt_abs, b_z, b_v, b_gv, b_E, b_dE, b_nl, b_l4, h_nl_slack,
      show δ₃ * (Cz * (Et2 + v2 + vt2 + z2 + zt2 + lam ^ 4 * (E2 + Et2 + dE2 + dEt2) +
          Wval ^ 2 + lam ^ 4)) =
        (δ₃ * Cz * (1 + lam ^ 4)) * Et2 + (δ₃ * Cz) * (v2 + vt2) + (δ₃ * Cz) * (z2 + zt2) +
        (δ₃ * Cz * lam ^ 4) * E2 + (δ₃ * Cz) * (lam ^ 4 * dE2) + (δ₃ * Cz) * (lam ^ 4 * dEt2) +
        (δ₃ * Cz) * Wval ^ 2 + (δ₃ * Cz) * lam ^ 4 by ring,
      show δ₄ * (Cv * (v2 + gv2 + vt2 + E2 + Et2 + lam ^ 4 * (E2 + Et2 + dE2 + dEt2) +
          Wval ^ 2 + lam ^ 4)) =
        (δ₄ * Cv * (1 + lam ^ 4)) * Et2 + (δ₄ * Cv) * (v2 + vt2) + (δ₄ * Cv) * gv2 +
        (δ₄ * Cv * (1 + lam ^ 4)) * E2 + (δ₄ * Cv) * (lam ^ 4 * dE2) +
        (δ₄ * Cv) * (lam ^ 4 * dEt2) + (δ₄ * Cv) * Wval ^ 2 + (δ₄ * Cv) * lam ^ 4 by ring,
      show CE * (z2 + zt2 + v2 + vt2 + E2 + lam ^ 4 * (dE2 + dEt2 + v2 + vt2) +
          Wval ^ 2 + Wval * Et2 + lam ^ 4) =
        CE * (z2 + zt2) + (CE * (1 + lam ^ 4)) * (v2 + vt2) + CE * E2 +
        CE * (lam ^ 4 * dE2) + CE * (lam ^ 4 * dEt2) + CE * (Wval ^ 2 + Wval * Et2) +
        CE * lam ^ 4 by ring,
      show (δ₃ * Cz * (1 + lam ^ 4)) * Et2 + (δ₄ * Cv * (1 + lam ^ 4)) * Et2 =
        (δ₃ * Cz * (1 + lam ^ 4) + δ₄ * Cv * (1 + lam ^ 4)) * Et2 by ring,
      show (δ₃ * Cz) * (lam ^ 4 * dEt2) + (δ₄ * Cv) * (lam ^ 4 * dEt2) + CE * (lam ^ 4 * dEt2) =
        (δ₃ * Cz + CE + δ₄ * Cv) * (lam ^ 4 * dEt2) by ring,
      show (δ₃ * Cz) * (z2 + zt2) + CE * (z2 + zt2) = (δ₃ * Cz + CE) * (z2 + zt2) by ring,
      show (δ₃ * Cz) * (v2 + vt2) + (δ₄ * Cv) * (v2 + vt2) + (CE * (1 + lam ^ 4)) * (v2 + vt2) =
        (δ₃ * Cz + CE * (1 + lam ^ 4) + δ₄ * Cv) * (v2 + vt2) by ring,
      show (δ₃ * Cz * lam ^ 4) * E2 + (δ₄ * Cv * (1 + lam ^ 4)) * E2 + CE * E2 =
        (δ₃ * Cz * lam ^ 4 + CE + δ₄ * Cv * (1 + lam ^ 4)) * E2 by ring,
      show (δ₃ * Cz) * (lam ^ 4 * dE2) + (δ₄ * Cv) * (lam ^ 4 * dE2) + CE * (lam ^ 4 * dE2) =
        (δ₃ * Cz + CE + δ₄ * Cv) * lam ^ 4 * dE2 by ring,
      show (δ₃ * Cz) * Wval ^ 2 + (δ₄ * Cv) * Wval ^ 2 + CE * (Wval ^ 2 + Wval * Et2) +
          (δ₃ * Cz + δ₄ * Cv) * (Wval * Et2) =
        (δ₃ * Cz + CE + δ₄ * Cv) * (Wval ^ 2 + Wval * Et2) by ring,
      show (δ₃ * Cz) * lam ^ 4 + (δ₄ * Cv) * lam ^ 4 + CE * lam ^ 4 =
        (δ₃ * Cz + CE + δ₄ * Cv) * lam ^ 4 by ring,
      show K₂ * (z2 + zt2 + v2 + vt2 + gv2 + E2 + dE2) =
        K₂ * (z2 + zt2) + K₂ * (v2 + vt2) + K₂ * gv2 + K₂ * E2 + K₂ * dE2 by ring]
  dsimp only [z2, zt2, v2, vt2, gv2, E2, Et2, dE2, dEt2, Wval] at hsum_rhs
  linarith only [hz_m, hv_m, hE_ineq, h_c5_bd, hsum_rhs,
    show δ₃ * ((2 * ∫ x, timeDeriv (errTotalDensity nLam pLam n p) t x *
          timeDeriv (timeDeriv (errTotalDensity nLam pLam n p)) t x) +
        torusVecL2Sq (torusGrad (timeDeriv (errTotalDensity nLam pLam n p) t))) =
      δ₃ * (2 * ∫ x, timeDeriv (errTotalDensity nLam pLam n p) t x *
        timeDeriv (timeDeriv (errTotalDensity nLam pLam n p)) t x) +
      δ₃ * torusVecL2Sq (torusGrad (timeDeriv (errTotalDensity nLam pLam n p) t)) by ring,
    show δ₄ * ((2 * ∫ x, vecDot (vecTimeDeriv (errVec vLam v) t x)
          (vecTimeDeriv (vecTimeDeriv (errVec vLam v)) t x)) +
        μ * ∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv (errVec vLam v) t x k))) =
      δ₄ * (2 * ∫ x, vecDot (vecTimeDeriv (errVec vLam v) t x)
        (vecTimeDeriv (vecTimeDeriv (errVec vLam v)) t x)) +
      δ₄ * (μ * ∑ k : Fin 3,
        torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv (errVec vLam v) t x k))) by ring,
    show κ₀ * torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) =
      (κ₀ / 2) * torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
        (κ₀ / 2) * torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) by ring,
    show 2 * lam ^ 2 * torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t)) =
      1 * (lam ^ 2 * torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t))) +
        1 * (lam ^ 2 * torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t))) by ring]

/-- Integrated low-order time-derivative `L^∞_t(L^2_x)` and `L^2_t(H^1_x)` energy estimate
(Lemma 2.3, eq. (2.30)) on `[0, t]` for all `t ∈ [0, T]`. -/
theorem lemma_2_3_low_order_timeDeriv {μ κ₀ : ℝ} {D : UnitAddTorus (Fin 3) → ℝ} {T₀ : WithTop ℝ}
    {n p Φ press : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ} {T : ℝ}
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    (hκ₀ : ∀ s ∈ timeInterval T₀, ∀ x, κ₀ ≤ n s x + p s x) (hκ₀_pos : 0 < κ₀)
    (hT : (T : WithTop ℝ) < T₀) :
    ∃ K > 0, ∃ lam₀ > 0,
      ∀ {lam : ℝ} {TStar : WithTop ℝ} {nLam pLam ΦLam pressLam : ℝ → UnitAddTorus (Fin 3) → ℝ}
        {ELam vLam : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ},
        IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam →
        lam ≤ lam₀ → (T : WithTop ℝ) < TStar →
        ∀ t ∈ Set.Icc 0 T,
          torusL2Sq (timeDeriv (errTotalDensity nLam pLam n p) t) +
            torusVecL2Sq (vecTimeDeriv (errVec vLam v) t) +
            lam ^ 2 * torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
            (∫ s in (0 : ℝ)..t,
              (torusVecL2Sq (torusGrad (timeDeriv (errTotalDensity nLam pLam n p) s)) +
                (∑ k : Fin 3, torusVecL2Sq
                  (torusGrad (fun x ↦ vecTimeDeriv (errVec vLam v) s x k))) +
                torusVecL2Sq (vecTimeDeriv (errVec ELam E) s) +
                lam ^ 2 * torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) s)))) ≤
          K * (torusL2Sq (timeDeriv (errTotalDensity nLam pLam n p) 0) +
              torusVecL2Sq (vecTimeDeriv (errVec vLam v) 0) +
              lam ^ 2 * torusVecL2Sq (vecTimeDeriv (errVec ELam E) 0)) +
            K * (∫ s in (0 : ℝ)..t,
              (torusL2Sq (errTotalDensity nLam pLam n p s) +
                torusL2Sq (timeDeriv (errTotalDensity nLam pLam n p) s) +
                torusVecL2Sq (errVec vLam v s) +
                torusVecL2Sq (vecTimeDeriv (errVec vLam v) s) +
                (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ errVec vLam v s x k))) +
                torusVecL2Sq (errVec ELam E s) +
                torusL2Sq (torusDiv (errVec ELam E s)))) +
            K * (∫ s in (0 : ℝ)..t,
              ((weightedNormSq lam (errTotalDensity nLam pLam n p)
                (errVec ELam E) (errVec vLam v) s) ^ 2 +
                weightedNormSq lam (errTotalDensity nLam pLam n p)
                  (errVec ELam E) (errVec vLam v) s *
                  torusVecL2Sq (vecTimeDeriv (errVec ELam E) s))) +
            K * lam ^ 4 := by
  obtain ⟨δ₃, hδ₃, δ₄, hδ₄, c₅, hc₅, K₂, hK₂, lam₀, hlam₀, hdiff⟩ :=
    lemma_2_3_diff_ineq hLim hκ₀ hκ₀_pos hT
  let m : ℝ := min (min δ₃ (min δ₄ 1)) c₅
  let M₀ : ℝ := max (max δ₃ (max δ₄ 1)) (max K₂ (K₂ * T))
  have hm_pos : 0 < m := lt_min (lt_min hδ₃ (lt_min hδ₄ zero_lt_one)) hc₅
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le hK₂ ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨M₀ / m, div_pos hM₀_pos hm_pos, lam₀, hlam₀, ?_⟩
  intro lam TStar nLam pLam ΦLam pressLam ELam vLam hSol hlam hTStar t ht
  have hz_sm := isSmoothOnTimeTorus_errTotalDensity hSol.smooth_nLam hSol.smooth_pLam
    hLim.smooth_n hLim.smooth_p
  have hE_sm := isSmoothVecOnTimeTorus_errVec hSol.smooth_ELam hLim.smooth_E
  have hv_sm := isSmoothVecOnTimeTorus_errVec hSol.smooth_vLam hLim.smooth_v
  have hv_comp := (isSmoothVecOnTimeTorus_iff (min T₀ TStar) (errVec vLam v)).1 hv_sm
  have hvt_comp :=
    (isSmoothVecOnTimeTorus_iff (min T₀ TStar) (vecTimeDeriv (errVec vLam v))).1 hv_sm.vecTimeDeriv
  have ht_lt : (t : WithTop ℝ) < min T₀ TStar :=
    lt_of_le_of_lt (WithTop.coe_le_coe.2 ht.2) (lt_min hT hTStar)
  let Ef : ℝ → ℝ := fun s ↦ δ₃ * torusL2Sq (timeDeriv (errTotalDensity nLam pLam n p) s) +
    δ₄ * torusVecL2Sq (vecTimeDeriv (errVec vLam v) s) +
    lam ^ 2 * torusVecL2Sq (vecTimeDeriv (errVec ELam E) s)
  let Ef' : ℝ → ℝ := fun s ↦
    δ₃ * (2 * ∫ x, timeDeriv (errTotalDensity nLam pLam n p) s x *
        timeDeriv (timeDeriv (errTotalDensity nLam pLam n p)) s x) +
      δ₄ * (2 * ∫ x, vecDot (vecTimeDeriv (errVec vLam v) s x)
        (vecTimeDeriv (vecTimeDeriv (errVec vLam v)) s x)) +
      lam ^ 2 * (2 * ∫ x, vecDot (vecTimeDeriv (errVec ELam E) s x)
        (vecTimeDeriv (vecTimeDeriv (errVec ELam E)) s x))
  let Df : ℝ → ℝ := fun s ↦
    torusVecL2Sq (torusGrad (timeDeriv (errTotalDensity nLam pLam n p) s)) +
      (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv (errVec vLam v) s x k))) +
      torusVecL2Sq (vecTimeDeriv (errVec ELam E) s) +
      lam ^ 2 * torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) s))
  let Lf : ℝ → ℝ := fun s ↦ torusL2Sq (errTotalDensity nLam pLam n p s) +
    torusL2Sq (timeDeriv (errTotalDensity nLam pLam n p) s) +
    torusVecL2Sq (errVec vLam v s) + torusVecL2Sq (vecTimeDeriv (errVec vLam v) s) +
    (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ errVec vLam v s x k))) +
    torusVecL2Sq (errVec ELam E s) + torusL2Sq (torusDiv (errVec ELam E s))
  let Nf : ℝ → ℝ := fun s ↦
    (weightedNormSq lam (errTotalDensity nLam pLam n p) (errVec ELam E) (errVec vLam v) s) ^ 2 +
      weightedNormSq lam (errTotalDensity nLam pLam n p) (errVec ELam E) (errVec vLam v) s *
        torusVecL2Sq (vecTimeDeriv (errVec ELam E) s)
  let Rf : ℝ → ℝ := fun s ↦ -c₅ * Df s + K₂ * Lf s + K₂ * Nf s + K₂ * lam ^ 4
  have hE_cont : ContinuousOn Ef (Set.Icc 0 t) :=
    ((continuousOn_const.mul (continuousOn_torusL2Sq ht.1 ht_lt hz_sm.timeDeriv)).add
      (continuousOn_const.mul (continuousOn_torusVecL2Sq ht.1 ht_lt hv_sm.vecTimeDeriv))).add
      (continuousOn_const.mul (continuousOn_torusVecL2Sq ht.1 ht_lt hE_sm.vecTimeDeriv))
  have hD_cont : ContinuousOn Df (Set.Icc 0 t) :=
    (((continuousOn_torusVecL2Sq ht.1 ht_lt hz_sm.timeDeriv.torusGrad).add
      (continuousOn_finsetSum Finset.univ fun k _ ↦
        continuousOn_torusVecL2Sq ht.1 ht_lt (hvt_comp k).torusGrad)).add
      (continuousOn_torusVecL2Sq ht.1 ht_lt hE_sm.vecTimeDeriv)).add
      (continuousOn_const.mul (continuousOn_torusL2Sq ht.1 ht_lt hE_sm.vecTimeDeriv.torusDiv))
  have hL_cont : ContinuousOn Lf (Set.Icc 0 t) :=
    ((((((continuousOn_torusL2Sq ht.1 ht_lt hz_sm).add
      (continuousOn_torusL2Sq ht.1 ht_lt hz_sm.timeDeriv)).add
      (continuousOn_torusVecL2Sq ht.1 ht_lt hv_sm)).add
      (continuousOn_torusVecL2Sq ht.1 ht_lt hv_sm.vecTimeDeriv)).add
      (continuousOn_finsetSum Finset.univ fun k _ ↦
        continuousOn_torusVecL2Sq ht.1 ht_lt (hv_comp k).torusGrad)).add
      (continuousOn_torusVecL2Sq ht.1 ht_lt hE_sm)).add
      (continuousOn_torusL2Sq ht.1 ht_lt hE_sm.torusDiv)
  have hW_cont := continuousOn_weightedNormSq ht.1 ht_lt lam hz_sm hE_sm hv_sm
  have hN_cont : ContinuousOn Nf (Set.Icc 0 t) :=
    (hW_cont.pow 2).add (hW_cont.mul (continuousOn_torusVecL2Sq ht.1 ht_lt hE_sm.vecTimeDeriv))
  have hR_cont : ContinuousOn Rf (Set.Icc 0 t) :=
    (((continuousOn_const.mul hD_cont).add (continuousOn_const.mul hL_cont)).add
      (continuousOn_const.mul hN_cont)).add continuousOn_const
  have hE_deriv : ∀ s ∈ Set.Ico 0 t, HasDerivWithinAt Ef (Ef' s) (Set.Ici 0) s := fun s hs ↦ by
    have hs_ti : s ∈ timeInterval (min T₀ TStar) := Icc_subset_timeInterval ht_lt ⟨hs.1, hs.2.le⟩
    exact (((hasDerivWithinAt_torusL2Sq hz_sm.timeDeriv hs_ti).const_mul δ₃).add
      ((hasDerivWithinAt_torusVecL2Sq hv_sm.vecTimeDeriv hs_ti).const_mul δ₄)).add
      ((hasDerivWithinAt_torusVecL2Sq hE_sm.vecTimeDeriv hs_ti).const_mul (lam ^ 2))
  have hbound : ∀ s ∈ Set.Ico 0 t, Ef' s ≤ Rf s := fun s hs ↦ by
    have hd := hdiff hSol hlam hTStar s ⟨hs.1, hs.2.le.trans ht.2⟩
    dsimp only [Ef', Rf, Df, Lf, Nf]; linarith only [hd]
  have hftc := energy_integral_le_of_hasDerivWithinAt ht.1 hE_cont hE_deriv hR_cont hbound
  have hD_int : IntervalIntegrable Df volume 0 t :=
    (Set.uIcc_of_le ht.1 ▸ hD_cont).intervalIntegrable
  have hL_int : IntervalIntegrable Lf volume 0 t :=
    (Set.uIcc_of_le ht.1 ▸ hL_cont).intervalIntegrable
  have hN_int : IntervalIntegrable Nf volume 0 t :=
    (Set.uIcc_of_le ht.1 ▸ hN_cont).intervalIntegrable
  have hR_int : (∫ s in (0 : ℝ)..t, Rf s) = -c₅ * (∫ s in (0 : ℝ)..t, Df s) +
      K₂ * (∫ s in (0 : ℝ)..t, Lf s) + K₂ * (∫ s in (0 : ℝ)..t, Nf s) + K₂ * lam ^ 4 * t := by
    have h1 := intervalIntegral.integral_add
      (((hD_int.const_mul (-c₅)).add (hL_int.const_mul K₂)).add (hN_int.const_mul K₂))
      (intervalIntegrable_const (c := K₂ * lam ^ 4))
    have h2 := intervalIntegral.integral_add
      ((hD_int.const_mul (-c₅)).add (hL_int.const_mul K₂)) (hN_int.const_mul K₂)
    have h3 := intervalIntegral.integral_add (hD_int.const_mul (-c₅)) (hL_int.const_mul K₂)
    have h5 : (∫ _s in (0 : ℝ)..t, K₂ * lam ^ 4) = K₂ * lam ^ 4 * t := by
      rw [intervalIntegral.integral_const]; simp; ring
    dsimp only [Rf]
    rw [h1, h2, h3, intervalIntegral.integral_const_mul (-c₅) Df,
      intervalIntegral.integral_const_mul K₂ Lf, intervalIntegral.integral_const_mul K₂ Nf, h5]
  have hD_int_nn : 0 ≤ ∫ s in (0 : ℝ)..t, Df s :=
    intervalIntegral.integral_nonneg ht.1 fun s _ ↦ add_nonneg (add_nonneg (add_nonneg
      (torusVecL2Sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ torusVecL2Sq_nonneg _))
      (torusVecL2Sq_nonneg _)) (mul_nonneg (sq_nonneg _) (torusL2Sq_nonneg _))
  have hL_int_nn : 0 ≤ ∫ s in (0 : ℝ)..t, Lf s :=
    intervalIntegral.integral_nonneg ht.1 fun s _ ↦ add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (add_nonneg (add_nonneg (torusL2Sq_nonneg _) (torusL2Sq_nonneg _)) (torusVecL2Sq_nonneg _))
      (torusVecL2Sq_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ torusVecL2Sq_nonneg _))
      (torusVecL2Sq_nonneg _)) (torusL2Sq_nonneg _)
  have hN_int_nn : 0 ≤ ∫ s in (0 : ℝ)..t, Nf s :=
    intervalIntegral.integral_nonneg ht.1 fun s _ ↦ add_nonneg (sq_nonneg _)
      (mul_nonneg (weightedNormSq_nonneg _ _ _ _ _) (torusVecL2Sq_nonneg _))
  have hm_1 : m ≤ δ₃ := (min_le_left _ _).trans (min_le_left _ _)
  have hm_2 : m ≤ δ₄ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hm_3 : m ≤ 1 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hm_4 : m ≤ c₅ := min_le_right _ _
  have hM₀_1 : δ₃ ≤ M₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hM₀_2 : δ₄ ≤ M₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hM₀_3 : 1 ≤ M₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hM₀_4 : K₂ ≤ M₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hM₀_5 : K₂ * T ≤ M₀ := (le_max_right _ _).trans (le_max_right _ _)
  set Et := torusL2Sq (timeDeriv (errTotalDensity nLam pLam n p) t) +
    torusVecL2Sq (vecTimeDeriv (errVec vLam v) t) +
    lam ^ 2 * torusVecL2Sq (vecTimeDeriv (errVec ELam E) t)
  set E0 := torusL2Sq (timeDeriv (errTotalDensity nLam pLam n p) 0) +
    torusVecL2Sq (vecTimeDeriv (errVec vLam v) 0) +
    lam ^ 2 * torusVecL2Sq (vecTimeDeriv (errVec ELam E) 0)
  have h_lhs : m * (Et + ∫ s in (0 : ℝ)..t, Df s) ≤ Ef t + c₅ * ∫ s in (0 : ℝ)..t, Df s := by
    dsimp only [Ef, Et]
    have := torusL2Sq_nonneg (timeDeriv (errTotalDensity nLam pLam n p) t)
    have := torusVecL2Sq_nonneg (vecTimeDeriv (errVec vLam v) t)
    have := mul_nonneg (sq_nonneg lam) (torusVecL2Sq_nonneg (vecTimeDeriv (errVec ELam E) t))
    have h1 := mul_le_mul_of_nonneg_right hm_1 ‹0 ≤ torusL2Sq _›
    have h2 := mul_le_mul_of_nonneg_right hm_2 ‹0 ≤ torusVecL2Sq _›
    have h3 := mul_le_mul_of_nonneg_right hm_3 ‹0 ≤ lam ^ 2 * torusVecL2Sq _›
    have h4 := mul_le_mul_of_nonneg_right hm_4 hD_int_nn
    linarith only [h1, h2, h3, h4,
      show m * (torusL2Sq (timeDeriv (errTotalDensity nLam pLam n p) t) +
          torusVecL2Sq (vecTimeDeriv (errVec vLam v) t) +
          lam ^ 2 * torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
          ∫ s in (0 : ℝ)..t, Df s) =
        m * torusL2Sq (timeDeriv (errTotalDensity nLam pLam n p) t) +
        m * torusVecL2Sq (vecTimeDeriv (errVec vLam v) t) +
        m * (lam ^ 2 * torusVecL2Sq (vecTimeDeriv (errVec ELam E) t)) +
        m * ∫ s in (0 : ℝ)..t, Df s by ring]
  have h_rhs : Ef 0 + K₂ * (∫ s in (0 : ℝ)..t, Lf s) + K₂ * (∫ s in (0 : ℝ)..t, Nf s) +
      K₂ * lam ^ 4 * t ≤
      M₀ * (E0 + (∫ s in (0 : ℝ)..t, Lf s) + (∫ s in (0 : ℝ)..t, Nf s) + lam ^ 4) := by
    dsimp only [Ef, E0]
    have := torusL2Sq_nonneg (timeDeriv (errTotalDensity nLam pLam n p) 0)
    have := torusVecL2Sq_nonneg (vecTimeDeriv (errVec vLam v) 0)
    have := mul_nonneg (sq_nonneg lam) (torusVecL2Sq_nonneg (vecTimeDeriv (errVec ELam E) 0))
    have hlam4 : 0 ≤ lam ^ 4 := by positivity
    have h1 := mul_le_mul_of_nonneg_right hM₀_1 ‹0 ≤ torusL2Sq _›
    have h2 := mul_le_mul_of_nonneg_right hM₀_2 ‹0 ≤ torusVecL2Sq _›
    have h3 := mul_le_mul_of_nonneg_right hM₀_3 ‹0 ≤ lam ^ 2 * torusVecL2Sq _›
    have h4 := mul_le_mul_of_nonneg_right hM₀_4 hL_int_nn
    have h5 := mul_le_mul_of_nonneg_right hM₀_4 hN_int_nn
    have h6 := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 hK₂.le) hlam4).trans
      (mul_le_mul_of_nonneg_right hM₀_5 hlam4)
    linarith only [h1, h2, h3, h4, h5, h6,
      show (K₂ * t) * lam ^ 4 = K₂ * lam ^ 4 * t by ring,
      show M₀ * ((torusL2Sq (timeDeriv (errTotalDensity nLam pLam n p) 0) +
            torusVecL2Sq (vecTimeDeriv (errVec vLam v) 0) +
            lam ^ 2 * torusVecL2Sq (vecTimeDeriv (errVec ELam E) 0)) +
          (∫ s in (0 : ℝ)..t, Lf s) + (∫ s in (0 : ℝ)..t, Nf s) + lam ^ 4) =
        M₀ * torusL2Sq (timeDeriv (errTotalDensity nLam pLam n p) 0) +
        M₀ * torusVecL2Sq (vecTimeDeriv (errVec vLam v) 0) +
        M₀ * (lam ^ 2 * torusVecL2Sq (vecTimeDeriv (errVec ELam E) 0)) +
        M₀ * (∫ s in (0 : ℝ)..t, Lf s) + M₀ * (∫ s in (0 : ℝ)..t, Nf s) + M₀ * lam ^ 4 by ring]
  have h_div : m * (Et + ∫ s in (0 : ℝ)..t, Df s) ≤
      M₀ * (E0 + (∫ s in (0 : ℝ)..t, Lf s) + (∫ s in (0 : ℝ)..t, Nf s) + lam ^ 4) := by
    rw [hR_int] at hftc; linarith only [hftc, h_lhs, h_rhs]
  dsimp only [Et, E0, Df, Lf, Nf] at h_div
  rw [← mul_add, ← mul_add, ← mul_add, div_mul_eq_mul_div, le_div_iff₀ hm_pos, mul_comm _ m]
  exact h_div

end CombinedTimeDerivEstimates

end Papers.arxiv_0905_2893
