module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fucai Li, "Quasineutral limit of the electro-diffusion model arising in Electrohydrodynamics",
arXiv:0905.2893 (v1), https://arxiv.org/abs/0905.2893v1 (J. Differential Equations 246 (2009),
3620-3641). Original paper copyright (c) 2009 Fucai Li, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_0905_2893.LowOrderTimeHelpers

/-!
# Low-Order Time-Derivative Energy Estimate for `√λ ∂_t Ẽ^λ` (eq. (2.38))

This module formalizes the `L²` differential energy inequality for `√λ ∂_t Ẽ^λ` on
`[0, T] × UnitAddTorus (Fin 3)` (Section 2, Lemma 2.3 of `arXiv:0905.2893v1`), proving
`err_et_l2_deriv_le` (eqs. (2.35)–(2.38)).

## Main declarations

* `Papers.arxiv_0905_2893.err_et_l2_deriv_le`:
  differential energy inequality for `√λ ∂_t Ẽ^λ` using `Z ≥ κ₀ > 0` (eq. (2.38)).

## Source correspondence

* `main.tex` (`arXiv:0905.2893v1`):
  * Eqs. (2.35)–(2.38): `Papers.arxiv_0905_2893.err_et_l2_deriv_le`

-/

public section

noncomputable section

open Filter MeasureTheory Set Topology TauCeti.UnitAddTorus
open scoped ContDiff Real

namespace Papers.arxiv_0905_2893

private lemma nonlin_z_E_timeDeriv_le {lam : ℝ} {z : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {ETil vTil : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ} {t : ℝ}
    (hz_t : IsSmoothTorus (z t)) (hzt_t : IsSmoothTorus (timeDeriv z t))
    (hET_t : IsSmoothTorusVec (ETil t)) (hETt_t : IsSmoothTorusVec (vecTimeDeriv ETil t)) :
    torusVecL2Sq (fun x j ↦ timeDeriv z t x * ETil t x j + z t x * vecTimeDeriv ETil t x j) ≤
      2 * sobolevProductConst * (weightedNormSq lam z ETil vTil t) ^ 2 +
        2 * sobolevSupConst * weightedNormSq lam z ETil vTil t *
          torusVecL2Sq (vecTimeDeriv ETil t) := by
  have h1 := torusVecL2Sq_add_le (hET_t.scalar_mul hzt_t) (hETt_t.scalar_mul hz_t)
  have h2 := sobolevProduct_scalar_vec_le hzt_t hET_t
  have h3 := sobolevSup_scalar_vec_le hz_t hETt_t
  have hCS_nn := sobolevProductConst_pos.le
  have hCSp_nn := sobolevSupConst_pos.le
  have hW_nn := weightedNormSq_nonneg lam z ETil vTil t
  have hA := torusH1Sq_zt_le_weightedNormSq (lam := lam) (z := z) (E := ETil) (v := vTil) (t := t)
  have hB := torusVecH1Sq_E_le_weightedNormSq (lam := lam) (z := z) (E := ETil) (v := vTil) (t := t)
  have hC := torusH2Sq_z_le_weightedNormSq (lam := lam) (z := z) (E := ETil) (v := vTil) (t := t)
  have hsq : sobolevProductConst * (weightedNormSq lam z ETil vTil t) ^ 2 =
      sobolevProductConst * weightedNormSq lam z ETil vTil t *
        weightedNormSq lam z ETil vTil t := by ring
  have hp1 : sobolevProductConst * torusH1Sq (timeDeriv z t) * torusVecH1Sq (ETil t) ≤
      sobolevProductConst * (weightedNormSq lam z ETil vTil t) ^ 2 := by
    rw [hsq]; exact (mul_le_mul_of_nonneg_left hB (mul_nonneg hCS_nn (torusH1Sq_nonneg _))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hCS_nn) hW_nn)
  have hp2 : sobolevSupConst * torusH2Sq (z t) * torusVecL2Sq (vecTimeDeriv ETil t) ≤
      sobolevSupConst * weightedNormSq lam z ETil vTil t *
        torusVecL2Sq (vecTimeDeriv ETil t) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC hCSp_nn) (torusVecL2Sq_nonneg _)
  linarith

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

private lemma lam_sq_neg_integral_vecDot_le_eps_add {F G : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hF : IsSmoothTorusVec F) (hG : IsSmoothTorusVec G) (lam : ℝ) {ε : ℝ} (hε : 0 < ε) :
    -(lam ^ 2 * ∫ x : UnitAddTorus (Fin 3), vecDot (F x) (G x)) ≤
      ε * torusVecL2Sq F + (1 / (4 * ε)) * (lam ^ 4 * torusVecL2Sq G) := by
  have heq : -(lam ^ 2 * ∫ x, vecDot (F x) (G x)) =
      lam ^ 2 * ∫ x, vecDot (F x) (fun j ↦ -G x j) := by
    rw [← integral_const_mul, ← integral_neg]
    conv_rhs => rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      simp only [vecDot_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring)
  rw [heq]
  have hbd := lam_sq_integral_vecDot_le_eps_add hF hG.neg lam hε
  rw [torusVecL2Sq_neg] at hbd
  exact hbd

/-! ### 1. Differential Energy Inequality for `√λ ∂_t Ẽ^λ` (eq. (2.38)) -/

section ETimeDerivEstimate

private lemma err_et_l2_identity {lam μ : ℝ} {D : UnitAddTorus (Fin 3) → ℝ}
    {T₀ TStar : WithTop ℝ} {nLam pLam ΦLam pressLam n p Φ press : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {ELam vLam E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hSol : IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam)
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    {t : ℝ} (ht : t ∈ timeInterval (min T₀ TStar)) :
    lam ^ 2 * (∫ x, vecDot (vecTimeDeriv (errVec ELam E) t x)
        (vecTimeDeriv (vecTimeDeriv (errVec ELam E)) t x)) +
      lam ^ 2 * torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t)) +
      (∫ x, totalDensity n p t x * vecSq (vecTimeDeriv (errVec ELam E) t x)) =
      (-∫ x, vecDot (vecTimeDeriv (errVec ELam E) t x)
        (fun j ↦ timeDeriv (totalDensity n p) t x * errVec ELam E t x j)) -
      lam ^ 2 * (∫ x, vecDot (vecTimeDeriv (errVec ELam E) t x)
        (vecTimeDeriv (fun s y j ↦ vecTimeDeriv E s y j - torusVecLaplacian (E s) y j) t x)) -
      (∫ x, vecDot (vecTimeDeriv (errVec ELam E) t x)
        (vecTimeDeriv (fun s y j ↦ errTotalDensity nLam pLam n p s y * E s y j) t x)) -
      (∫ x, vecDot (vecTimeDeriv (errVec ELam E) t x)
        (vecTimeDeriv (fun s y j ↦
          errTotalDensity nLam pLam n p s y * errVec ELam E s y j) t x)) +
      (∫ x, vecDot (vecTimeDeriv (errVec ELam E) t x)
        (fun j ↦ D x * vecTimeDeriv (errVec vLam v) t x j)) -
      lam ^ 2 * (∫ x, vecDot (vecTimeDeriv (errVec ELam E) t x)
        (vecTimeDeriv (fun s y j ↦
          errVec vLam v s y j * torusDiv (E s) y + v s y j * torusDiv (E s) y) t x)) -
      lam ^ 2 * (∫ x, vecDot (vecTimeDeriv (errVec ELam E) t x)
        (vecTimeDeriv (fun s y j ↦
          errVec vLam v s y j * torusDiv (errVec ELam E s) y +
            v s y j * torusDiv (errVec ELam E s) y) t x)) := by
  have hz_sm := isSmoothOnTimeTorus_errTotalDensity hSol.smooth_nLam hSol.smooth_pLam
    hLim.smooth_n hLim.smooth_p
  have hET_sm := isSmoothVecOnTimeTorus_errVec hSol.smooth_ELam hLim.smooth_E
  have hvT_sm := isSmoothVecOnTimeTorus_errVec hSol.smooth_vLam hLim.smooth_v
  have hΦT_sm := isSmoothOnTimeTorus_errScalar hSol.smooth_ΦLam hLim.smooth_Φ
  have hEm := hLim.smooth_E.mono (min_le_left T₀ TStar)
  have hvm := hLim.smooth_v.mono (min_le_left T₀ TStar)
  have hZm := (hLim.smooth_n.totalDensity hLim.smooth_p).mono (min_le_left T₀ TStar)
  have hΦTt := hΦT_sm.timeDeriv.at_time ht
  have hETt := hET_sm.vecTimeDeriv.at_time ht
  have hpot := errElectric_timeDeriv_eq_neg_grad hSol hLim ht
  set ΦTt := timeDeriv (errScalar ΦLam Φ) t
  set ETt := vecTimeDeriv (errVec ELam E) t
  set FL1 : UnitAddTorus (Fin 3) → Fin 3 → ℝ :=
    fun y j ↦ vecTimeDeriv (vecTimeDeriv (errVec ELam E)) t y j - torusGrad (torusDiv ETt) y j
  set FL2 : UnitAddTorus (Fin 3) → Fin 3 → ℝ := fun y j ↦ totalDensity n p t y * ETt y j
  set FR0 : UnitAddTorus (Fin 3) → Fin 3 → ℝ :=
    fun y j ↦ timeDeriv (totalDensity n p) t y * errVec ELam E t y j
  set FR1 := vecTimeDeriv (fun s y j ↦ vecTimeDeriv E s y j - torusVecLaplacian (E s) y j) t
  set FR2 := vecTimeDeriv (fun s y j ↦ errTotalDensity nLam pLam n p s y * E s y j) t
  set FR3 := vecTimeDeriv (fun s y j ↦ errTotalDensity nLam pLam n p s y * errVec ELam E s y j) t
  set FR4 : UnitAddTorus (Fin 3) → Fin 3 → ℝ :=
    fun y j ↦ D y * vecTimeDeriv (errVec vLam v) t y j
  set FR5 := vecTimeDeriv (fun s y j ↦
    errVec vLam v s y j * torusDiv (E s) y + v s y j * torusDiv (E s) y) t
  set FR6 := vecTimeDeriv (fun s y j ↦
    errVec vLam v s y j * torusDiv (errVec ELam E s) y + v s y j * torusDiv (errVec ELam E s) y) t
  have sfL1 : IsSmoothTorusVec FL1 :=
    (hET_sm.vecTimeDeriv.vecTimeDeriv.at_time ht).sub hETt.torusDiv.torusGrad
  have sfL2 : IsSmoothTorusVec FL2 := hETt.scalar_mul (hZm.at_time ht)
  have sfR0 : IsSmoothTorusVec FR0 := (hET_sm.at_time ht).scalar_mul (hZm.timeDeriv.at_time ht)
  have sfR1 : IsSmoothTorusVec FR1 :=
    (hEm.vecTimeDeriv.sub hEm.torusVecLaplacian).vecTimeDeriv.at_time ht
  have sfR2 : IsSmoothTorusVec FR2 := (hEm.scalar_mul hz_sm).vecTimeDeriv.at_time ht
  have sfR3 : IsSmoothTorusVec FR3 := (hET_sm.scalar_mul hz_sm).vecTimeDeriv.at_time ht
  have sfR4 : IsSmoothTorusVec FR4 := (hvT_sm.vecTimeDeriv.at_time ht).scalar_mul hLim.smooth_D
  have sfR5 : IsSmoothTorusVec FR5 :=
    ((isSmoothVecOnTimeTorus_mul_right hvT_sm hEm.torusDiv).add
      (isSmoothVecOnTimeTorus_mul_right hvm hEm.torusDiv)).vecTimeDeriv.at_time ht
  have sfR6 : IsSmoothTorusVec FR6 :=
    ((isSmoothVecOnTimeTorus_mul_right hvT_sm hET_sm.torusDiv).add
      (isSmoothVecOnTimeTorus_mul_right hvm hET_sm.torusDiv)).vecTimeDeriv.at_time ht
  have hpde : ∀ x, lam ^ 2 * (ΦTt x * torusDiv FL1 x) + ΦTt x * torusDiv FL2 x =
      -(ΦTt x * torusDiv FR0 x) - lam ^ 2 * (ΦTt x * torusDiv FR1 x) -
        ΦTt x * torusDiv FR2 x - ΦTt x * torusDiv FR3 x + ΦTt x * torusDiv FR4 x -
        lam ^ 2 * (ΦTt x * torusDiv FR5 x) - lam ^ 2 * (ΦTt x * torusDiv FR6 x) := fun x ↦ by
    have h1 := reduced_err_electric_timeDeriv_eq hSol hLim ht x
    have hcomm : timeDeriv (fun s ↦ torusDiv (vecTimeDeriv (errVec ELam E) s)) t x -
        torusDiv (torusGrad (torusDiv ETt)) x = torusDiv FL1 x := by
      rw [timeDeriv_torusDiv hET_sm.vecTimeDeriv ht x,
        torusDiv_sub (hET_sm.vecTimeDeriv.vecTimeDeriv.at_time ht) hETt.torusDiv.torusGrad x]
    have hZprod :
        torusDiv (vecTimeDeriv (fun s y j ↦ totalDensity n p s y * errVec ELam E s y j) t) x =
          torusDiv FR0 x + torusDiv FL2 x := by
      have heq : vecTimeDeriv (fun s y j ↦ totalDensity n p s y * errVec ELam E s y j) t =
          fun y j ↦ FR0 y j + FL2 y j :=
        funext fun y ↦ funext fun j ↦ vecTimeDeriv_scalar_mul hZm hET_sm ht y j
      rw [heq, torusDiv_add sfR0 sfL2 x]
    rw [hcomm, hZprod] at h1
    linear_combination ΦTt x * h1
  have hint_eq := congrArg (fun f : UnitAddTorus (Fin 3) → ℝ ↦ ∫ x, f x) (funext hpde)
  have iL1' := integrable_of_isSmoothTorus (hΦTt.mul sfL1.torusDiv)
  have iL2 := integrable_of_isSmoothTorus (hΦTt.mul sfL2.torusDiv)
  have iR0' := integrable_of_isSmoothTorus (hΦTt.mul sfR0.torusDiv)
  have iR1' := integrable_of_isSmoothTorus (hΦTt.mul sfR1.torusDiv)
  have iR2 := integrable_of_isSmoothTorus (hΦTt.mul sfR2.torusDiv)
  have iR3 := integrable_of_isSmoothTorus (hΦTt.mul sfR3.torusDiv)
  have iR4 := integrable_of_isSmoothTorus (hΦTt.mul sfR4.torusDiv)
  have iR5' := integrable_of_isSmoothTorus (hΦTt.mul sfR5.torusDiv)
  have iR6' := integrable_of_isSmoothTorus (hΦTt.mul sfR6.torusDiv)
  have iL1 : Integrable (fun x ↦ lam ^ 2 * (ΦTt x * torusDiv FL1 x)) := iL1'.const_mul (lam ^ 2)
  have iR0 : Integrable (fun x ↦ -(ΦTt x * torusDiv FR0 x)) := iR0'.neg
  have iR1 : Integrable (fun x ↦ lam ^ 2 * (ΦTt x * torusDiv FR1 x)) := iR1'.const_mul (lam ^ 2)
  have iR5 : Integrable (fun x ↦ lam ^ 2 * (ΦTt x * torusDiv FR5 x)) := iR5'.const_mul (lam ^ 2)
  have iR6 : Integrable (fun x ↦ lam ^ 2 * (ΦTt x * torusDiv FR6 x)) := iR6'.const_mul (lam ^ 2)
  have hlhs_int : (∫ x, lam ^ 2 * (ΦTt x * torusDiv FL1 x) + ΦTt x * torusDiv FL2 x) =
      lam ^ 2 * (∫ x, vecDot (ETt x) (FL1 x)) + ∫ x, vecDot (ETt x) (FL2 x) := by
    calc (∫ x, lam ^ 2 * (ΦTt x * torusDiv FL1 x) + ΦTt x * torusDiv FL2 x)
        = (∫ x, lam ^ 2 * (ΦTt x * torusDiv FL1 x)) + ∫ x, ΦTt x * torusDiv FL2 x :=
          integral_add iL1 iL2
      _ = lam ^ 2 * (∫ x, vecDot (ETt x) (FL1 x)) + ∫ x, vecDot (ETt x) (FL2 x) := by
          rw [integral_const_mul, integral_pot_mul_torusDiv_eq hΦTt sfL1 hpot,
            integral_pot_mul_torusDiv_eq hΦTt sfL2 hpot]
  have hrhs_int : (∫ x, -(ΦTt x * torusDiv FR0 x) - lam ^ 2 * (ΦTt x * torusDiv FR1 x) -
        ΦTt x * torusDiv FR2 x - ΦTt x * torusDiv FR3 x + ΦTt x * torusDiv FR4 x -
        lam ^ 2 * (ΦTt x * torusDiv FR5 x) - lam ^ 2 * (ΦTt x * torusDiv FR6 x)) =
      (-∫ x, vecDot (ETt x) (FR0 x)) - lam ^ 2 * (∫ x, vecDot (ETt x) (FR1 x)) -
        (∫ x, vecDot (ETt x) (FR2 x)) - (∫ x, vecDot (ETt x) (FR3 x)) +
        (∫ x, vecDot (ETt x) (FR4 x)) - lam ^ 2 * (∫ x, vecDot (ETt x) (FR5 x)) -
        lam ^ 2 * (∫ x, vecDot (ETt x) (FR6 x)) := by
      have hr6 := integral_sub (((((iR0.sub iR1).sub iR2).sub iR3).add iR4).sub iR5) iR6
      have hr5 := integral_sub ((((iR0.sub iR1).sub iR2).sub iR3).add iR4) iR5
      have hr4 := integral_add (((iR0.sub iR1).sub iR2).sub iR3) iR4
      have hr3 := integral_sub ((iR0.sub iR1).sub iR2) iR3
      have hr2 := integral_sub (iR0.sub iR1) iR2
      have hr1 := integral_sub iR0 iR1
      simp only [Pi.sub_apply, Pi.add_apply] at hr6 hr5 hr4 hr3 hr2 hr1
      rw [hr6, hr5, hr4, hr3, hr2, hr1]
      simp only [integral_neg, integral_const_mul,
        integral_pot_mul_torusDiv_eq hΦTt sfR0 hpot,
        integral_pot_mul_torusDiv_eq hΦTt sfR1 hpot,
        integral_pot_mul_torusDiv_eq hΦTt sfR2 hpot,
        integral_pot_mul_torusDiv_eq hΦTt sfR3 hpot,
        integral_pot_mul_torusDiv_eq hΦTt sfR4 hpot,
        integral_pot_mul_torusDiv_eq hΦTt sfR5 hpot,
        integral_pot_mul_torusDiv_eq hΦTt sfR6 hpot]
  rw [hlhs_int, hrhs_int] at hint_eq
  have hL1 : (∫ x, vecDot (ETt x) (FL1 x)) =
      (∫ x, vecDot (ETt x) (vecTimeDeriv (vecTimeDeriv (errVec ELam E)) t x)) +
        torusL2Sq (torusDiv ETt) := by
    have hpt : (fun x ↦ vecDot (ETt x) (FL1 x)) =
        fun x ↦ vecDot (ETt x) (vecTimeDeriv (vecTimeDeriv (errVec ELam E)) t x) -
          vecDot (torusGrad (torusDiv ETt) x) (ETt x) := funext fun x ↦ by
      simp only [FL1, vecDot_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpt, integral_sub (integrable_of_isSmoothTorus
          (hETt.vecDot (hET_sm.vecTimeDeriv.vecTimeDeriv.at_time ht)))
        (integrable_of_isSmoothTorus (hETt.torusDiv.torusGrad.vecDot hETt)),
      sub_eq_add_neg, ← integral_mul_torusDiv hETt.torusDiv hETt]
    simp only [torusL2Sq_def, sq]
  have hL2 : (∫ x, vecDot (ETt x) (FL2 x)) = ∫ x, totalDensity n p t x * vecSq (ETt x) := by
    congr 1; funext x
    simp only [FL2, vecDot_apply, vecSq_apply, Finset.mul_sum, sq]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hL1, hL2] at hint_eq
  dsimp only [FR0, FR1, FR2, FR3, FR4, FR5, FR6] at hint_eq
  linarith only [hint_eq]

/-- Differential `L^2` energy inequality for `√λ ∂_t Ẽ^λ` on `[0, T]` (eq. (2.38)). -/
theorem err_et_l2_deriv_le
    {μ κ₀ : ℝ} {D : UnitAddTorus (Fin 3) → ℝ} {T₀ : WithTop ℝ}
    {n p Φ press : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    {T : ℝ}
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    (hκ₀ : ∀ s ∈ timeInterval T₀, ∀ x, κ₀ ≤ n s x + p s x) (hκ₀_pos : 0 < κ₀)
    (hT : (T : WithTop ℝ) < T₀) :
    ∃ K > 0, ∃ lam₀ > 0,
      ∀ {lam : ℝ} {TStar : WithTop ℝ}
        {nLam pLam ΦLam pressLam : ℝ → UnitAddTorus (Fin 3) → ℝ}
        {ELam vLam : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ},
        IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam →
        lam ≤ lam₀ →
        (T : WithTop ℝ) < TStar →
        ∀ t ∈ Set.Icc 0 T,
          lam ^ 2 * (2 * ∫ x : UnitAddTorus (Fin 3),
              vecDot (vecTimeDeriv (errVec ELam E) t x)
                (vecTimeDeriv (vecTimeDeriv (errVec ELam E)) t x)) +
            2 * lam ^ 2 * torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t)) +
            κ₀ * torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) ≤
          K * (torusL2Sq (errTotalDensity nLam pLam n p t) +
            torusL2Sq (timeDeriv (errTotalDensity nLam pLam n p) t) +
            torusVecL2Sq (errVec vLam v t) +
            torusVecL2Sq (vecTimeDeriv (errVec vLam v) t) +
            torusVecL2Sq (errVec ELam E t) +
            lam ^ 4 * (torusL2Sq (torusDiv (errVec ELam E t)) +
              torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t)) +
              torusVecL2Sq (errVec vLam v t) +
              torusVecL2Sq (vecTimeDeriv (errVec vLam v) t)) +
            (weightedNormSq lam (errTotalDensity nLam pLam n p)
              (errVec ELam E) (errVec vLam v) t) ^ 2 +
            weightedNormSq lam (errTotalDensity nLam pLam n p)
              (errVec ELam E) (errVec vLam v) t *
              torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
            lam ^ 4) := by
  by_cases hT0 : 0 ≤ T
  · obtain ⟨bg⟩ := get_lowOrderTimeBgBounds hLim hT0 hT
    let B := bg.B
    have hB_ge : 1 ≤ B := bg.hB
    let C2 : ℝ :=
      (252 * B ^ 4 * (torusL2Sq (fun _ ↦ 1) + 1) + 98 * (sobolevProductConst + sobolevSupConst)) /
        κ₀
    have hC2_pos : 0 < C2 := by
      have := sobolevProductConst_pos
      have := sobolevSupConst_pos
      have := torusL2Sq_nonneg (fun _ : UnitAddTorus (Fin 3) ↦ (1 : ℝ))
      dsimp only [C2]; positivity
    refine ⟨C2, hC2_pos, 1, zero_lt_one, ?_⟩
    intro lam TStar nLam pLam ΦLam pressLam ELam vLam hSol hlam hTStar t htIcc
    have ht : t ∈ timeInterval (min T₀ TStar) :=
      Icc_subset_timeInterval (lt_min hT hTStar) htIcc
    obtain ⟨ht0, _⟩ := mem_timeInterval_min_iff.1 ht
    have hz_sm := isSmoothOnTimeTorus_errTotalDensity hSol.smooth_nLam hSol.smooth_pLam
      hLim.smooth_n hLim.smooth_p
    have hET_sm := isSmoothVecOnTimeTorus_errVec hSol.smooth_ELam hLim.smooth_E
    have hvT_sm := isSmoothVecOnTimeTorus_errVec hSol.smooth_vLam hLim.smooth_v
    have hEm := hLim.smooth_E.mono (min_le_left T₀ TStar)
    have hvm := hLim.smooth_v.mono (min_le_left T₀ TStar)
    have hZm := (hLim.smooth_n.totalDensity hLim.smooth_p).mono (min_le_left T₀ TStar)
    have hz_t := hz_sm.at_time ht
    have hzt_t := hz_sm.timeDeriv.at_time ht
    have hET_t := hET_sm.at_time ht
    have hETt_t := hET_sm.vecTimeDeriv.at_time ht
    have hvT_t := hvT_sm.at_time ht
    have hvTt_t := hvT_sm.vecTimeDeriv.at_time ht
    have hε : (0 : ℝ) < κ₀ / 14 := by positivity
    have h4ε : (1 : ℝ) / (4 * (κ₀ / 14)) = 7 / (2 * κ₀) := by field_simp; ring
    have h1 := (neg_le_abs _).trans
      (integral_vecDot_le_eps_add hETt_t (hET_t.scalar_mul (hZm.timeDeriv.at_time ht)) hε)
    have h1b := torusVecL2Sq_scalar_mul_bounded_le (hZm.timeDeriv.at_time ht) hET_t
      (bg.hZt t htIcc)
    have sG2 := (hEm.vecTimeDeriv.sub hEm.torusVecLaplacian).vecTimeDeriv.at_time ht
    have h2 := lam_sq_neg_integral_vecDot_le_eps_add hETt_t sG2 lam hε
    have h2b : torusVecL2Sq
        (vecTimeDeriv (fun s y j ↦ vecTimeDeriv E s y j - torusVecLaplacian (E s) y j) t) ≤
        12 * B ^ 2 * torusL2Sq (fun _ ↦ 1) := by
      have hb := torusVecL2Sq_const_bound sG2 (B := 2 * B) fun x j ↦ by
        rw [vecTimeDeriv_sub hEm.vecTimeDeriv hEm.torusVecLaplacian ht x j,
          vecTimeDeriv_torusVecLaplacian hEm ht x j]
        exact (abs_sub _ _).trans
          (by linarith only [bg.hEtt t htIcc x j, bg.hlapdEt t htIcc x j])
      linarith only [hb, show 3 * (2 * B) ^ 2 * torusL2Sq (fun _ ↦ 1) =
        12 * B ^ 2 * torusL2Sq (fun _ ↦ 1) by ring]
    have h3 := (neg_le_abs _).trans
      (integral_vecDot_le_eps_add hETt_t ((hEm.scalar_mul hz_sm).vecTimeDeriv.at_time ht) hε)
    have h3b_raw := torusVecL2Sq_timeDeriv_vec_mul_bounded_left hEm hz_sm ht
      (bg.hE t htIcc) (bg.hEt t htIcc)
    have h3b_eq : vecTimeDeriv (fun s y j ↦ errTotalDensity nLam pLam n p s y * E s y j) t =
        vecTimeDeriv (fun s y j ↦ E s y j * errTotalDensity nLam pLam n p s y) t :=
      funext fun x ↦ funext fun j ↦ by simp only [vecTimeDeriv_apply, mul_comm]
    have h3b : torusVecL2Sq
        (vecTimeDeriv (fun s y j ↦ errTotalDensity nLam pLam n p s y * E s y j) t) ≤
        6 * bg.B ^ 2 * (torusL2Sq (errTotalDensity nLam pLam n p t) +
          torusL2Sq (timeDeriv (errTotalDensity nLam pLam n p) t)) := by
      rw [h3b_eq]; exact h3b_raw
    have h4 := (neg_le_abs _).trans
      (integral_vecDot_le_eps_add hETt_t ((hET_sm.scalar_mul hz_sm).vecTimeDeriv.at_time ht) hε)
    have h4b : torusVecL2Sq
        (vecTimeDeriv (fun s y j ↦ errTotalDensity nLam pLam n p s y * errVec ELam E s y j) t) ≤
        2 * sobolevProductConst * (weightedNormSq lam (errTotalDensity nLam pLam n p)
          (errVec ELam E) (errVec vLam v) t) ^ 2 +
        2 * sobolevSupConst * weightedNormSq lam (errTotalDensity nLam pLam n p)
          (errVec ELam E) (errVec vLam v) t *
          torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) := by
      have heq : vecTimeDeriv (fun s y j ↦
            errTotalDensity nLam pLam n p s y * errVec ELam E s y j) t =
          fun x j ↦ timeDeriv (errTotalDensity nLam pLam n p) t x * errVec ELam E t x j +
            errTotalDensity nLam pLam n p t x * vecTimeDeriv (errVec ELam E) t x j :=
        funext fun x ↦ funext fun j ↦ vecTimeDeriv_scalar_mul hz_sm hET_sm ht x j
      rw [heq]; exact nonlin_z_E_timeDeriv_le hz_t hzt_t hET_t hETt_t
    have h5 := (le_abs_self _).trans
      (integral_vecDot_le_eps_add hETt_t (hvTt_t.scalar_mul hLim.smooth_D) hε)
    have h5b := torusVecL2Sq_scalar_mul_bounded_le hLim.smooth_D hvTt_t bg.hD
    have sG6m := (isSmoothVecOnTimeTorus_mul_right hvT_sm hEm.torusDiv).add
      (isSmoothVecOnTimeTorus_mul_right hvm hEm.torusDiv)
    have h6 := lam_sq_neg_integral_vecDot_le_eps_add hETt_t (sG6m.vecTimeDeriv.at_time ht) lam hε
    have h6b : torusVecL2Sq (vecTimeDeriv (fun s y j ↦
        errVec vLam v s y j * torusDiv (E s) y + v s y j * torusDiv (E s) y) t) ≤
        4 * B ^ 2 * (torusVecL2Sq (errVec vLam v t) +
          torusVecL2Sq (vecTimeDeriv (errVec vLam v) t)) +
        24 * B ^ 4 * torusL2Sq (fun _ ↦ 1) := by
      have heq : vecTimeDeriv (fun s y j ↦
            errVec vLam v s y j * torusDiv (E s) y + v s y j * torusDiv (E s) y) t =
          fun x j ↦ vecTimeDeriv (fun s y j ↦ errVec vLam v s y j * torusDiv (E s) y) t x j +
            vecTimeDeriv (fun s y j ↦ v s y j * torusDiv (E s) y) t x j :=
        funext fun x ↦ funext fun j ↦ vecTimeDeriv_add
          (isSmoothVecOnTimeTorus_mul_right hvT_sm hEm.torusDiv)
          (isSmoothVecOnTimeTorus_mul_right hvm hEm.torusDiv) ht x j
      rw [heq]
      have hadd := torusVecL2Sq_add_le
        ((isSmoothVecOnTimeTorus_mul_right hvT_sm hEm.torusDiv).vecTimeDeriv.at_time ht)
        ((isSmoothVecOnTimeTorus_mul_right hvm hEm.torusDiv).vecTimeDeriv.at_time ht)
      have b1 := torusVecL2Sq_timeDeriv_vec_mul_bounded_right hvT_sm hEm.torusDiv ht
        (bg.hdE t htIcc) (fun x ↦ by rw [timeDeriv_torusDiv hEm ht x]; exact bg.hdEt t htIcc x)
      have b2 := torusVecL2Sq_timeDeriv_vec_mul_both_bounded hvm hEm.torusDiv ht (by positivity)
        (bg.hv t htIcc) (bg.hvt t htIcc) (bg.hdE t htIcc)
        (fun x ↦ by rw [timeDeriv_torusDiv hEm ht x]; exact bg.hdEt t htIcc x)
      linarith only [hadd, b1, b2]
    have sG7m := (isSmoothVecOnTimeTorus_mul_right hvT_sm hET_sm.torusDiv).add
      (isSmoothVecOnTimeTorus_mul_right hvm hET_sm.torusDiv)
    have h7 := lam_sq_neg_integral_vecDot_le_eps_add hETt_t (sG7m.vecTimeDeriv.at_time ht) lam hε
    have hlam_sq_le1 : lam ^ 2 ≤ 1 := by
      have hp := pow_le_pow_left₀ hSol.lam_pos.le hlam 2
      linarith only [hp]
    have h7b : lam ^ 4 * torusVecL2Sq (vecTimeDeriv (fun s y j ↦
        errVec vLam v s y j * torusDiv (errVec ELam E s) y +
          v s y j * torusDiv (errVec ELam E s) y) t) ≤
        12 * (sobolevProductConst + sobolevSupConst) *
          (weightedNormSq lam (errTotalDensity nLam pLam n p)
            (errVec ELam E) (errVec vLam v) t) ^ 2 +
        12 * B ^ 2 * lam ^ 4 * (torusL2Sq (torusDiv (errVec ELam E t)) +
          torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t))) := by
      have heq : vecTimeDeriv (fun s y j ↦
            errVec vLam v s y j * torusDiv (errVec ELam E s) y +
              v s y j * torusDiv (errVec ELam E s) y) t =
          fun x j ↦
            vecTimeDeriv (fun s y j ↦ errVec vLam v s y j * torusDiv (errVec ELam E s) y) t x j +
            vecTimeDeriv (fun s y j ↦ v s y j * torusDiv (errVec ELam E s) y) t x j :=
        funext fun x ↦ funext fun j ↦ vecTimeDeriv_add
          (isSmoothVecOnTimeTorus_mul_right hvT_sm hET_sm.torusDiv)
          (isSmoothVecOnTimeTorus_mul_right hvm hET_sm.torusDiv) ht x j
      rw [heq]
      have hadd := torusVecL2Sq_add_le
        ((isSmoothVecOnTimeTorus_mul_right hvT_sm hET_sm.torusDiv).vecTimeDeriv.at_time ht)
        ((isSmoothVecOnTimeTorus_mul_right hvm hET_sm.torusDiv).vecTimeDeriv.at_time ht)
      have b1_raw := nonlin_vec_divE_timeDeriv_le
        (z := errTotalDensity nLam pLam n p) (vTil := errVec vLam v)
        hvT_t hvTt_t hET_t hETt_t zero_le_one zero_le_one
        (by rw [one_mul]; exact torusVecH2Sq_v_le_weightedNormSq (lam := lam))
        (by rw [one_mul]; exact torusVecH1Sq_vt_le_weightedNormSq (lam := lam))
      have b1 : lam ^ 4 * torusVecL2Sq (vecTimeDeriv (fun s y j ↦
            errVec vLam v s y j * torusDiv (errVec ELam E s) y) t) ≤
          6 * (sobolevProductConst + sobolevSupConst) *
            (weightedNormSq lam (errTotalDensity nLam pLam n p)
              (errVec ELam E) (errVec vLam v) t) ^ 2 := by
        let F7a : UnitAddTorus (Fin 3) → Fin 3 → ℝ :=
          fun x j ↦ vecTimeDeriv (errVec vLam v) t x j * torusDiv (errVec ELam E t) x +
            errVec vLam v t x j * torusDiv (vecTimeDeriv (errVec ELam E) t) x
        have hfn : vecTimeDeriv (fun s y j ↦ errVec vLam v s y j * torusDiv (errVec ELam E s) y) t =
            F7a := funext fun x ↦ funext fun j ↦ by
          rw [vecTimeDeriv_vec_mul_scalar hvT_sm hET_sm.torusDiv ht x j,
            timeDeriv_torusDiv hET_sm ht x]
        rw [hfn]
        have hnn : 0 ≤ lam ^ 2 * torusVecL2Sq F7a :=
          mul_nonneg (sq_nonneg lam) (torusVecL2Sq_nonneg F7a)
        have hmul := mul_le_mul_of_nonneg_right hlam_sq_le1 hnn
        dsimp only [F7a] at b1_raw hmul ⊢
        linarith only [b1_raw, hmul,
          show lam ^ 4 * torusVecL2Sq (fun x j ↦
              vecTimeDeriv (errVec vLam v) t x j * torusDiv (errVec ELam E t) x +
                errVec vLam v t x j * torusDiv (vecTimeDeriv (errVec ELam E) t) x) =
            lam ^ 2 * (lam ^ 2 * torusVecL2Sq (fun x j ↦
              vecTimeDeriv (errVec vLam v) t x j * torusDiv (errVec ELam E t) x +
                errVec vLam v t x j * torusDiv (vecTimeDeriv (errVec ELam E) t) x)) by ring,
          show 1 * (lam ^ 2 * torusVecL2Sq (fun x j ↦
              vecTimeDeriv (errVec vLam v) t x j * torusDiv (errVec ELam E t) x +
                errVec vLam v t x j * torusDiv (vecTimeDeriv (errVec ELam E) t) x)) =
            lam ^ 2 * torusVecL2Sq (fun x j ↦
              vecTimeDeriv (errVec vLam v) t x j * torusDiv (errVec ELam E t) x +
                errVec vLam v t x j * torusDiv (vecTimeDeriv (errVec ELam E) t) x) by ring,
          show 1 * 1 * (lam ^ 2 * torusVecL2Sq (fun x j ↦
              vecTimeDeriv (errVec vLam v) t x j * torusDiv (errVec ELam E t) x +
                errVec vLam v t x j * torusDiv (vecTimeDeriv (errVec ELam E) t) x)) =
            lam ^ 2 * torusVecL2Sq (fun x j ↦
              vecTimeDeriv (errVec vLam v) t x j * torusDiv (errVec ELam E t) x +
                errVec vLam v t x j * torusDiv (vecTimeDeriv (errVec ELam E) t) x) by ring,
          show (1 * sobolevProductConst + 1 * sobolevSupConst) *
            (6 * (weightedNormSq lam (errTotalDensity nLam pLam n p)
              (errVec ELam E) (errVec vLam v) t) ^ 2) =
            6 * (sobolevProductConst + sobolevSupConst) *
              (weightedNormSq lam (errTotalDensity nLam pLam n p)
                (errVec ELam E) (errVec vLam v) t) ^ 2 by ring]
      have b2' := torusVecL2Sq_timeDeriv_vec_mul_bounded_left hvm hET_sm.torusDiv ht
        (bg.hv t htIcc) (bg.hvt t htIcc)
      rw [show timeDeriv (fun s ↦ torusDiv (errVec ELam E s)) t =
          torusDiv (vecTimeDeriv (errVec ELam E) t) from
        funext fun x ↦ timeDeriv_torusDiv hET_sm ht x] at b2'
      have b2 := mul_le_mul_of_nonneg_left b2' (by positivity : 0 ≤ lam ^ 4)
      have hm := mul_le_mul_of_nonneg_left hadd (by positivity : 0 ≤ lam ^ 4)
      linarith only [b1, b2, hm,
        show lam ^ 4 * (2 * torusVecL2Sq (vecTimeDeriv (fun s y j ↦
            errVec vLam v s y j * torusDiv (errVec ELam E s) y) t) +
          2 * torusVecL2Sq (vecTimeDeriv (fun s y j ↦ v s y j * torusDiv (errVec ELam E s) y) t)) =
        2 * (lam ^ 4 * torusVecL2Sq (vecTimeDeriv (fun s y j ↦
          errVec vLam v s y j * torusDiv (errVec ELam E s) y) t)) +
        2 * (lam ^ 4 * torusVecL2Sq (vecTimeDeriv (fun s y j ↦
          v s y j * torusDiv (errVec ELam E s) y) t)) by ring]
    rw [h4ε] at h1 h2 h3 h4 h5 h6 h7
    have hcoerc := coercive_totalDensity_vec (hZm.at_time ht)
      (fun x ↦ by rw [totalDensity_apply]; exact hκ₀ t ht0 x) hETt_t
    have hid := err_et_l2_identity hSol hLim ht
    have hB2_ge : 1 ≤ B ^ 2 := by rw [sq]; nlinarith only [hB_ge]
    have hB2_le : B ^ 2 ≤ B ^ 4 := by
      have h4 : B ^ 4 = B ^ 2 * B ^ 2 := by ring
      nlinarith only [h4, hB2_ge, sq_nonneg B]
    have hL1_nn := torusL2Sq_nonneg (fun _ : UnitAddTorus (Fin 3) ↦ (1 : ℝ))
    have hCS_nn := sobolevProductConst_pos.le
    have hCSp_nn := sobolevSupConst_pos.le
    have hlam4 : 0 ≤ lam ^ 4 := by positivity
    have h_l2z := torusL2Sq_nonneg (errTotalDensity nLam pLam n p t)
    have h_l2zt := torusL2Sq_nonneg (timeDeriv (errTotalDensity nLam pLam n p) t)
    have h_l2v := torusVecL2Sq_nonneg (errVec vLam v t)
    have h_l2vt := torusVecL2Sq_nonneg (vecTimeDeriv (errVec vLam v) t)
    have h_l2E := torusVecL2Sq_nonneg (errVec ELam E t)
    have h_l2Et := torusVecL2Sq_nonneg (vecTimeDeriv (errVec ELam E) t)
    have h_divE := torusL2Sq_nonneg (torusDiv (errVec ELam E t))
    have h_divEt := torusL2Sq_nonneg (torusDiv (vecTimeDeriv (errVec ELam E) t))
    have h_W2 : 0 ≤ (weightedNormSq lam (errTotalDensity nLam pLam n p)
        (errVec ELam E) (errVec vLam v) t) ^ 2 := sq_nonneg _
    have h_WEt : 0 ≤ weightedNormSq lam (errTotalDensity nLam pLam n p)
        (errVec ELam E) (errVec vLam v) t * torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) :=
      mul_nonneg (weightedNormSq_nonneg _ _ _ _ _) h_l2Et
    have hB4_L1_nn : 0 ≤ B ^ 4 * (torusL2Sq (fun _ ↦ 1) + 1) :=
      mul_nonneg (by positivity) (by linarith only [hL1_nn])
    have hB4_L1_le : B ^ 2 ≤ B ^ 4 * (torusL2Sq (fun _ ↦ 1) + 1) := by
      have h1 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ torusL2Sq (fun _ ↦ 1) + 1 by
        linarith only [hL1_nn]) (by positivity : 0 ≤ B ^ 4)
      linarith only [hB2_le, h1]
    have hB4_L1_self : B ^ 4 * torusL2Sq (fun _ ↦ 1) ≤ B ^ 4 * (torusL2Sq (fun _ ↦ 1) + 1) := by
      have : 0 ≤ B ^ 4 := by positivity
      linarith only [this]
    have c_z : 42 * B ^ 2 / κ₀ ≤ C2 :=
      div_le_div_of_nonneg_right
        (by linarith only [hB4_L1_le, hB4_L1_nn, hCS_nn, hCSp_nn]) hκ₀_pos.le
    have c_v : 7 * B ^ 2 / κ₀ ≤ C2 :=
      div_le_div_of_nonneg_right
        (by linarith only [hB4_L1_le, hB4_L1_nn, hCS_nn, hCSp_nn]) hκ₀_pos.le
    have c_l4 : 84 * B ^ 2 / κ₀ ≤ C2 :=
      div_le_div_of_nonneg_right
        (by linarith only [hB4_L1_le, hB4_L1_nn, hCS_nn, hCSp_nn]) hκ₀_pos.le
    have c_w2 :
        (14 * sobolevProductConst + 84 * (sobolevProductConst + sobolevSupConst)) / κ₀ ≤ C2 :=
      div_le_div_of_nonneg_right
        (by linarith only [hB4_L1_nn, hCS_nn, hCSp_nn]) hκ₀_pos.le
    have c_we : 14 * sobolevSupConst / κ₀ ≤ C2 :=
      div_le_div_of_nonneg_right
        (by linarith only [hB4_L1_nn, hCS_nn, hCSp_nn]) hκ₀_pos.le
    have c_const : (84 * B ^ 2 * torusL2Sq (fun _ ↦ 1) +
        168 * B ^ 4 * torusL2Sq (fun _ ↦ 1)) / κ₀ ≤ C2 := by
      have hm := mul_le_mul_of_nonneg_right hB2_le hL1_nn
      exact div_le_div_of_nonneg_right
        (by linarith only [hm, hB4_L1_self, hB4_L1_nn, hCS_nn, hCSp_nn]) hκ₀_pos.le
    have h7κ : 0 ≤ 7 / κ₀ := by positivity
    have h1_scaled : 2 * (-∫ x, vecDot (vecTimeDeriv (errVec ELam E) t x)
          (fun j ↦ timeDeriv (totalDensity n p) t x * errVec ELam E t x j)) ≤
        (κ₀ / 7) * torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
          (7 * B ^ 2 / κ₀) * torusVecL2Sq (errVec ELam E t) := by
      have hm := mul_le_mul_of_nonneg_left h1b h7κ
      have hm2 := mul_le_mul_of_nonneg_left h1 zero_le_two
      linarith only [hm, hm2,
        show 2 * ((κ₀ / 14) * torusVecL2Sq (vecTimeDeriv (errVec ELam E) t)) =
          (κ₀ / 7) * torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) by ring,
        show 2 * (7 / (2 * κ₀) * torusVecL2Sq (fun x j ↦
            timeDeriv (totalDensity n p) t x * errVec ELam E t x j)) =
          (7 / κ₀) * torusVecL2Sq (fun x j ↦
            timeDeriv (totalDensity n p) t x * errVec ELam E t x j) by field_simp,
        show (7 / κ₀) * (B ^ 2 * torusVecL2Sq (errVec ELam E t)) =
          (7 * B ^ 2 / κ₀) * torusVecL2Sq (errVec ELam E t) by ring]
    have h2_scaled : 2 * -(lam ^ 2 * ∫ x, vecDot (vecTimeDeriv (errVec ELam E) t x)
          (vecTimeDeriv (fun s y j ↦ vecTimeDeriv E s y j - torusVecLaplacian (E s) y j) t x)) ≤
        (κ₀ / 7) * torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
          (84 * B ^ 2 * torusL2Sq (fun _ ↦ 1) / κ₀) * lam ^ 4 := by
      have h2l := mul_le_mul_of_nonneg_left h2b hlam4
      have hm := mul_le_mul_of_nonneg_left h2l h7κ
      have hm2 := mul_le_mul_of_nonneg_left h2 zero_le_two
      linarith only [hm, hm2,
        show 2 * ((κ₀ / 14) * torusVecL2Sq (vecTimeDeriv (errVec ELam E) t)) =
          (κ₀ / 7) * torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) by ring,
        show 2 * (7 / (2 * κ₀) * (lam ^ 4 * torusVecL2Sq (vecTimeDeriv
            (fun s y j ↦ vecTimeDeriv E s y j - torusVecLaplacian (E s) y j) t))) =
          (7 / κ₀) * (lam ^ 4 * torusVecL2Sq (vecTimeDeriv
            (fun s y j ↦ vecTimeDeriv E s y j - torusVecLaplacian (E s) y j) t)) by field_simp,
        show (7 / κ₀) * (lam ^ 4 * (12 * B ^ 2 * torusL2Sq (fun _ ↦ 1))) =
          (84 * B ^ 2 * torusL2Sq (fun _ ↦ 1) / κ₀) * lam ^ 4 by ring]
    have h3_scaled : 2 * -∫ x, vecDot (vecTimeDeriv (errVec ELam E) t x)
          (vecTimeDeriv (fun s y j ↦ errTotalDensity nLam pLam n p s y * E s y j) t x) ≤
        (κ₀ / 7) * torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
          (42 * B ^ 2 / κ₀) * (torusL2Sq (errTotalDensity nLam pLam n p t) +
            torusL2Sq (timeDeriv (errTotalDensity nLam pLam n p) t)) := by
      have hm := mul_le_mul_of_nonneg_left h3b h7κ
      have hm2 := mul_le_mul_of_nonneg_left h3 zero_le_two
      linarith only [hm, hm2,
        show 2 * ((κ₀ / 14) * torusVecL2Sq (vecTimeDeriv (errVec ELam E) t)) =
          (κ₀ / 7) * torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) by ring,
        show 2 * (7 / (2 * κ₀) * torusVecL2Sq (vecTimeDeriv
            (fun s y j ↦ errTotalDensity nLam pLam n p s y * E s y j) t)) =
          (7 / κ₀) * torusVecL2Sq (vecTimeDeriv
            (fun s y j ↦ errTotalDensity nLam pLam n p s y * E s y j) t) by field_simp,
        show (7 / κ₀) * (6 * B ^ 2 * (torusL2Sq (errTotalDensity nLam pLam n p t) +
            torusL2Sq (timeDeriv (errTotalDensity nLam pLam n p) t))) =
          (42 * B ^ 2 / κ₀) * (torusL2Sq (errTotalDensity nLam pLam n p t) +
            torusL2Sq (timeDeriv (errTotalDensity nLam pLam n p) t)) by ring]
    have h4_scaled : 2 * -∫ x, vecDot (vecTimeDeriv (errVec ELam E) t x)
          (vecTimeDeriv (fun s y j ↦
            errTotalDensity nLam pLam n p s y * errVec ELam E s y j) t x) ≤
        (κ₀ / 7) * torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
          (14 * sobolevProductConst / κ₀) * (weightedNormSq lam
            (errTotalDensity nLam pLam n p) (errVec ELam E) (errVec vLam v) t) ^ 2 +
          (14 * sobolevSupConst / κ₀) * (weightedNormSq lam (errTotalDensity nLam pLam n p)
            (errVec ELam E) (errVec vLam v) t * torusVecL2Sq (vecTimeDeriv (errVec ELam E) t)) := by
      have hm := mul_le_mul_of_nonneg_left h4b h7κ
      have hm2 := mul_le_mul_of_nonneg_left h4 zero_le_two
      linarith only [hm, hm2,
        show 2 * ((κ₀ / 14) * torusVecL2Sq (vecTimeDeriv (errVec ELam E) t)) =
          (κ₀ / 7) * torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) by ring,
        show 2 * (7 / (2 * κ₀) * torusVecL2Sq (vecTimeDeriv (fun s y j ↦
            errTotalDensity nLam pLam n p s y * errVec ELam E s y j) t)) =
          (7 / κ₀) * torusVecL2Sq (vecTimeDeriv (fun s y j ↦
            errTotalDensity nLam pLam n p s y * errVec ELam E s y j) t) by field_simp,
        show (7 / κ₀) * (2 * sobolevProductConst * (weightedNormSq lam
              (errTotalDensity nLam pLam n p) (errVec ELam E) (errVec vLam v) t) ^ 2 +
            2 * sobolevSupConst * weightedNormSq lam (errTotalDensity nLam pLam n p)
              (errVec ELam E) (errVec vLam v) t * torusVecL2Sq (vecTimeDeriv (errVec ELam E) t)) =
          (14 * sobolevProductConst / κ₀) * (weightedNormSq lam
              (errTotalDensity nLam pLam n p) (errVec ELam E) (errVec vLam v) t) ^ 2 +
            (14 * sobolevSupConst / κ₀) * (weightedNormSq lam (errTotalDensity nLam pLam n p)
              (errVec ELam E) (errVec vLam v) t *
              torusVecL2Sq (vecTimeDeriv (errVec ELam E) t)) by ring]
    have h5_scaled : 2 * ∫ x, vecDot (vecTimeDeriv (errVec ELam E) t x)
          (fun j ↦ D x * vecTimeDeriv (errVec vLam v) t x j) ≤
        (κ₀ / 7) * torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
          (7 * B ^ 2 / κ₀) * torusVecL2Sq (vecTimeDeriv (errVec vLam v) t) := by
      have hm := mul_le_mul_of_nonneg_left h5b h7κ
      have hm2 := mul_le_mul_of_nonneg_left h5 zero_le_two
      linarith only [hm, hm2,
        show 2 * ((κ₀ / 14) * torusVecL2Sq (vecTimeDeriv (errVec ELam E) t)) =
          (κ₀ / 7) * torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) by ring,
        show 2 * (7 / (2 * κ₀) * torusVecL2Sq (fun x j ↦
            D x * vecTimeDeriv (errVec vLam v) t x j)) =
          (7 / κ₀) * torusVecL2Sq (fun x j ↦
            D x * vecTimeDeriv (errVec vLam v) t x j) by field_simp,
        show (7 / κ₀) * (B ^ 2 * torusVecL2Sq (vecTimeDeriv (errVec vLam v) t)) =
          (7 * B ^ 2 / κ₀) * torusVecL2Sq (vecTimeDeriv (errVec vLam v) t) by ring]
    have h6_scaled : 2 * -(lam ^ 2 * ∫ x, vecDot (vecTimeDeriv (errVec ELam E) t x)
          (vecTimeDeriv (fun s y j ↦
            errVec vLam v s y j * torusDiv (E s) y + v s y j * torusDiv (E s) y) t x)) ≤
        (κ₀ / 7) * torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
          (28 * B ^ 2 / κ₀) * (lam ^ 4 * (torusVecL2Sq (errVec vLam v t) +
            torusVecL2Sq (vecTimeDeriv (errVec vLam v) t))) +
          (168 * B ^ 4 * torusL2Sq (fun _ ↦ 1) / κ₀) * lam ^ 4 := by
      have h6l := mul_le_mul_of_nonneg_left h6b hlam4
      have hm := mul_le_mul_of_nonneg_left h6l h7κ
      have hm2 := mul_le_mul_of_nonneg_left h6 zero_le_two
      linarith only [hm, hm2,
        show 2 * ((κ₀ / 14) * torusVecL2Sq (vecTimeDeriv (errVec ELam E) t)) =
          (κ₀ / 7) * torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) by ring,
        show 2 * (7 / (2 * κ₀) * (lam ^ 4 * torusVecL2Sq (vecTimeDeriv (fun s y j ↦
            errVec vLam v s y j * torusDiv (E s) y + v s y j * torusDiv (E s) y) t))) =
          (7 / κ₀) * (lam ^ 4 * torusVecL2Sq (vecTimeDeriv (fun s y j ↦
            errVec vLam v s y j * torusDiv (E s) y + v s y j * torusDiv (E s) y) t)) by field_simp,
        show (7 / κ₀) * (lam ^ 4 * (4 * B ^ 2 * (torusVecL2Sq (errVec vLam v t) +
            torusVecL2Sq (vecTimeDeriv (errVec vLam v) t)) +
            24 * B ^ 4 * torusL2Sq (fun _ ↦ 1))) =
          (28 * B ^ 2 / κ₀) * (lam ^ 4 * (torusVecL2Sq (errVec vLam v t) +
            torusVecL2Sq (vecTimeDeriv (errVec vLam v) t))) +
          (168 * B ^ 4 * torusL2Sq (fun _ ↦ 1) / κ₀) * lam ^ 4 by ring]
    have h7_scaled : 2 * -(lam ^ 2 * ∫ x, vecDot (vecTimeDeriv (errVec ELam E) t x)
          (vecTimeDeriv (fun s y j ↦
            errVec vLam v s y j * torusDiv (errVec ELam E s) y +
              v s y j * torusDiv (errVec ELam E s) y) t x)) ≤
        (κ₀ / 7) * torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
          (84 * (sobolevProductConst + sobolevSupConst) / κ₀) *
            (weightedNormSq lam (errTotalDensity nLam pLam n p)
              (errVec ELam E) (errVec vLam v) t) ^ 2 +
          (84 * B ^ 2 / κ₀) * (lam ^ 4 * (torusL2Sq (torusDiv (errVec ELam E t)) +
            torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t)))) := by
      have hm := mul_le_mul_of_nonneg_left h7b h7κ
      have hm2 := mul_le_mul_of_nonneg_left h7 zero_le_two
      linarith only [hm, hm2,
        show 2 * ((κ₀ / 14) * torusVecL2Sq (vecTimeDeriv (errVec ELam E) t)) =
          (κ₀ / 7) * torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) by ring,
        show 2 * (7 / (2 * κ₀) * (lam ^ 4 * torusVecL2Sq (vecTimeDeriv (fun s y j ↦
            errVec vLam v s y j * torusDiv (errVec ELam E s) y +
              v s y j * torusDiv (errVec ELam E s) y) t))) =
          (7 / κ₀) * (lam ^ 4 * torusVecL2Sq (vecTimeDeriv (fun s y j ↦
            errVec vLam v s y j * torusDiv (errVec ELam E s) y +
              v s y j * torusDiv (errVec ELam E s) y) t)) by field_simp,
        show (7 / κ₀) * (12 * (sobolevProductConst + sobolevSupConst) *
            (weightedNormSq lam (errTotalDensity nLam pLam n p)
              (errVec ELam E) (errVec vLam v) t) ^ 2 +
            12 * B ^ 2 * lam ^ 4 * (torusL2Sq (torusDiv (errVec ELam E t)) +
              torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t)))) =
          (84 * (sobolevProductConst + sobolevSupConst) / κ₀) *
            (weightedNormSq lam (errTotalDensity nLam pLam n p)
              (errVec ELam E) (errVec vLam v) t) ^ 2 +
          (84 * B ^ 2 / κ₀) * (lam ^ 4 * (torusL2Sq (torusDiv (errVec ELam E t)) +
            torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t)))) by ring]
    have hl4_sum_bd :
        (28 * B ^ 2 / κ₀) * (lam ^ 4 * (torusVecL2Sq (errVec vLam v t) +
          torusVecL2Sq (vecTimeDeriv (errVec vLam v) t))) +
        (84 * B ^ 2 / κ₀) * (lam ^ 4 * (torusL2Sq (torusDiv (errVec ELam E t)) +
          torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t)))) ≤
        (84 * B ^ 2 / κ₀) * (lam ^ 4 * (torusL2Sq (torusDiv (errVec ELam E t)) +
          torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t)) +
          torusVecL2Sq (errVec vLam v t) + torusVecL2Sq (vecTimeDeriv (errVec vLam v) t))) := by
      have hm1 := mul_le_mul_of_nonneg_right
        (show 28 * B ^ 2 / κ₀ ≤ 84 * B ^ 2 / κ₀ by gcongr; norm_num)
        (mul_nonneg hlam4 (add_nonneg h_l2v h_l2vt))
      linarith only [hm1,
        show (84 * B ^ 2 / κ₀) * (lam ^ 4 * (torusL2Sq (torusDiv (errVec ELam E t)) +
            torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t)) +
            torusVecL2Sq (errVec vLam v t) + torusVecL2Sq (vecTimeDeriv (errVec vLam v) t))) =
          (84 * B ^ 2 / κ₀) * (lam ^ 4 * (torusVecL2Sq (errVec vLam v t) +
            torusVecL2Sq (vecTimeDeriv (errVec vLam v) t))) +
          (84 * B ^ 2 / κ₀) * (lam ^ 4 * (torusL2Sq (torusDiv (errVec ELam E t)) +
            torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t)))) by ring]
    have hz_b := mul_le_mul_of_nonneg_right c_z (add_nonneg h_l2z h_l2zt)
    have hv0_b : 0 ≤ C2 * torusVecL2Sq (errVec vLam v t) := mul_nonneg hC2_pos.le h_l2v
    have hv_b := mul_le_mul_of_nonneg_right c_v h_l2vt
    have hE_b := mul_le_mul_of_nonneg_right c_v h_l2E
    have hl4_b := mul_le_mul_of_nonneg_right c_l4
      (mul_nonneg hlam4 (add_nonneg (add_nonneg h_divE h_divEt) (add_nonneg h_l2v h_l2vt)))
    have hw2_b := mul_le_mul_of_nonneg_right c_w2 h_W2
    have hwe_b := mul_le_mul_of_nonneg_right c_we h_WEt
    have hc_b := mul_le_mul_of_nonneg_right c_const hlam4
    have hcoerc2 := mul_le_mul_of_nonneg_left hcoerc zero_le_two
    have hid2 := congrArg (2 * ·) hid
    linarith only [hid2, hcoerc2, h1_scaled, h2_scaled, h3_scaled, h4_scaled, h5_scaled,
      h6_scaled, h7_scaled, hl4_sum_bd, hz_b, hv0_b, hv_b, hE_b, hl4_b, hw2_b, hwe_b, hc_b,
      show 2 * (κ₀ * torusVecL2Sq (vecTimeDeriv (errVec ELam E) t)) =
        κ₀ * torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
          7 * ((κ₀ / 7) * torusVecL2Sq (vecTimeDeriv (errVec ELam E) t)) by ring,
      show (14 * sobolevProductConst / κ₀) * (weightedNormSq lam
            (errTotalDensity nLam pLam n p) (errVec ELam E) (errVec vLam v) t) ^ 2 +
          (84 * (sobolevProductConst + sobolevSupConst) / κ₀) * (weightedNormSq lam
            (errTotalDensity nLam pLam n p) (errVec ELam E) (errVec vLam v) t) ^ 2 =
        ((14 * sobolevProductConst + 84 * (sobolevProductConst + sobolevSupConst)) / κ₀) *
          (weightedNormSq lam (errTotalDensity nLam pLam n p)
            (errVec ELam E) (errVec vLam v) t) ^ 2 by ring,
      show (84 * B ^ 2 * torusL2Sq (fun _ ↦ 1) / κ₀) * lam ^ 4 +
          (168 * B ^ 4 * torusL2Sq (fun _ ↦ 1) / κ₀) * lam ^ 4 =
        ((84 * B ^ 2 * torusL2Sq (fun _ ↦ 1) + 168 * B ^ 4 * torusL2Sq (fun _ ↦ 1)) / κ₀) *
          lam ^ 4 by ring,
      show C2 * (torusL2Sq (errTotalDensity nLam pLam n p t) +
          torusL2Sq (timeDeriv (errTotalDensity nLam pLam n p) t) +
          torusVecL2Sq (errVec vLam v t) + torusVecL2Sq (vecTimeDeriv (errVec vLam v) t) +
          torusVecL2Sq (errVec ELam E t) +
          lam ^ 4 * (torusL2Sq (torusDiv (errVec ELam E t)) +
            torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t)) +
            torusVecL2Sq (errVec vLam v t) + torusVecL2Sq (vecTimeDeriv (errVec vLam v) t)) +
          (weightedNormSq lam (errTotalDensity nLam pLam n p)
            (errVec ELam E) (errVec vLam v) t) ^ 2 +
          weightedNormSq lam (errTotalDensity nLam pLam n p)
            (errVec ELam E) (errVec vLam v) t *
            torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) + lam ^ 4) =
        C2 * (torusL2Sq (errTotalDensity nLam pLam n p t) +
          torusL2Sq (timeDeriv (errTotalDensity nLam pLam n p) t)) +
        C2 * torusVecL2Sq (errVec vLam v t) + C2 * torusVecL2Sq (vecTimeDeriv (errVec vLam v) t) +
        C2 * torusVecL2Sq (errVec ELam E t) +
        C2 * (lam ^ 4 * (torusL2Sq (torusDiv (errVec ELam E t)) +
          torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t)) +
          torusVecL2Sq (errVec vLam v t) + torusVecL2Sq (vecTimeDeriv (errVec vLam v) t))) +
        C2 * (weightedNormSq lam (errTotalDensity nLam pLam n p)
          (errVec ELam E) (errVec vLam v) t) ^ 2 +
        C2 * (weightedNormSq lam (errTotalDensity nLam pLam n p)
          (errVec ELam E) (errVec vLam v) t *
          torusVecL2Sq (vecTimeDeriv (errVec ELam E) t)) + C2 * lam ^ 4 by ring]
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun {_ _ _ _ _ _ _ _} _ _ _ _ ht ↦
      False.elim (hT0 (le_trans ht.1 ht.2))⟩

end ETimeDerivEstimate

end Papers.arxiv_0905_2893
