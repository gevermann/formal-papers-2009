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
# Low-Order Time-Derivative Energy Helpers and `∂_t z̃^λ` Estimate

This module provides bilinear, product time-derivative, nonlinear Sobolev, and uniform `L^∞`
background helpers for Lemma 2.3 (eq. (2.30)) of `arXiv:0905.2893v1`, together with the
differential `L^2` energy inequality `err_zt_l2_deriv_le` (eq. (2.34)) for `∂_t z̃^λ`.

## Main declarations

* `Papers.arxiv_0905_2893.LowOrderTimeBgBounds`,
  `Papers.arxiv_0905_2893.get_lowOrderTimeBgBounds`:
  uniform `L^∞` background bounds on `[0, T]` for first-order time-derivative estimates.
* `Papers.arxiv_0905_2893.err_zt_l2_deriv_le`:
  differential energy inequality for `∂_t z̃^λ` (eq. (2.34)).

## Source correspondence

* `main.tex` (`arXiv:0905.2893v1`):
  * Eqs. (2.31)–(2.34): `Papers.arxiv_0905_2893.err_zt_l2_deriv_le`

-/

public section

noncomputable section

open Filter MeasureTheory Set Topology TauCeti.UnitAddTorus
open scoped ContDiff Real

namespace Papers.arxiv_0905_2893

/-! ### 1. Bilinear, Time-Derivative Product, Nonlinear, and Background Helpers -/

section TimeDerivHelpers

/-- `L²` bound on scalar multiplication of a smooth vector field by a bounded scalar. -/
theorem torusVecL2Sq_scalar_mul_bounded_le {f : UnitAddTorus (Fin 3) → ℝ}
    {F : UnitAddTorus (Fin 3) → Fin 3 → ℝ} (hf : IsSmoothTorus f) (hF : IsSmoothTorusVec F)
    {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    torusVecL2Sq (fun x j ↦ f x * F x j) ≤ M ^ 2 * torusVecL2Sq F := by
  rw [torusVecL2Sq_def, torusVecL2Sq_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦
    torusL2Sq_mul_le_sup_mul hf ((isSmoothTorusVec_iff F).1 hF j) hM

private lemma torusVecL2Sq_vec_mul_bounded_le {F : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    {g : UnitAddTorus (Fin 3) → ℝ} (hF : IsSmoothTorusVec F) (hg : IsSmoothTorus g)
    {M : ℝ} (hM : ∀ x j, |F x j| ≤ M) :
    torusVecL2Sq (fun x j ↦ F x j * g x) ≤ 3 * M ^ 2 * torusL2Sq g := by
  rw [torusVecL2Sq_def]
  calc ∑ j : Fin 3, torusL2Sq (fun x ↦ F x j * g x)
      ≤ ∑ _j : Fin 3, M ^ 2 * torusL2Sq g :=
        Finset.sum_le_sum fun j _ ↦
          torusL2Sq_mul_le_sup_mul ((isSmoothTorusVec_iff F).1 hF j) hg (fun x ↦ hM x j)
    _ = 3 * M ^ 2 * torusL2Sq g := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num; ring

/-- `L²` bound on a uniformly bounded smooth vector field. -/
theorem torusVecL2Sq_const_bound {F : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hF : IsSmoothTorusVec F) {B : ℝ} (hB : ∀ x j, |F x j| ≤ B) :
    torusVecL2Sq F ≤ 3 * B ^ 2 * torusL2Sq (fun _ ↦ 1) := by
  have heq : F = fun x j ↦ F x j * (fun _ : UnitAddTorus (Fin 3) ↦ (1 : ℝ)) x :=
    funext fun x ↦ funext fun j ↦ (mul_one _).symm
  rw [heq]
  exact torusVecL2Sq_vec_mul_bounded_le hF (isSmoothTorus_const 1) hB

/-- Product rule for `vecTimeDeriv` of a vector field times a scalar function. -/
theorem vecTimeDeriv_vec_mul_scalar {TMax : WithTop ℝ}
    {F : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ} {g : ℝ → UnitAddTorus (Fin 3) → ℝ}
    (hF : IsSmoothVecOnTimeTorus TMax F) (hg : IsSmoothOnTimeTorus TMax g)
    {t : ℝ} (ht : t ∈ timeInterval TMax) (x : UnitAddTorus (Fin 3)) (j : Fin 3) :
    vecTimeDeriv (fun s y k ↦ F s y k * g s y) t x j =
      vecTimeDeriv F t x j * g t x + F t x j * timeDeriv g t x := by
  simp only [vecTimeDeriv_apply]
  exact timeDeriv_mul ((isSmoothVecOnTimeTorus_iff TMax F).1 hF j) hg ht x

/-- `L²` bound on `∂_t (F g)` when `g` and `∂_t g` are bounded in `L^∞`. -/
theorem torusVecL2Sq_timeDeriv_vec_mul_bounded_right {TMax : WithTop ℝ}
    {F : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ} {g : ℝ → UnitAddTorus (Fin 3) → ℝ}
    (hF : IsSmoothVecOnTimeTorus TMax F) (hg : IsSmoothOnTimeTorus TMax g)
    {t : ℝ} (ht : t ∈ timeInterval TMax) {M : ℝ}
    (hg_b : ∀ x, |g t x| ≤ M) (hgt_b : ∀ x, |timeDeriv g t x| ≤ M) :
    torusVecL2Sq (vecTimeDeriv (fun s y j ↦ F s y j * g s y) t) ≤
      2 * M ^ 2 * (torusVecL2Sq (vecTimeDeriv F t) + torusVecL2Sq (F t)) := by
  have heq : vecTimeDeriv (fun s y j ↦ F s y j * g s y) t =
      fun x j ↦ g t x * vecTimeDeriv F t x j + timeDeriv g t x * F t x j := by
    funext x j; rw [vecTimeDeriv_vec_mul_scalar hF hg ht x j]; ring
  rw [heq]
  have hadd := torusVecL2Sq_add_le
    ((hF.vecTimeDeriv.at_time ht).scalar_mul (hg.at_time ht))
    ((hF.at_time ht).scalar_mul (hg.timeDeriv.at_time ht))
  have b1 := torusVecL2Sq_scalar_mul_bounded_le (hg.at_time ht) (hF.vecTimeDeriv.at_time ht) hg_b
  have b2 := torusVecL2Sq_scalar_mul_bounded_le (hg.timeDeriv.at_time ht) (hF.at_time ht) hgt_b
  linarith

/-- `L²` bound on `∂_t (F g)` when `F` and `∂_t F` are bounded in `L^∞`. -/
theorem torusVecL2Sq_timeDeriv_vec_mul_bounded_left {TMax : WithTop ℝ}
    {F : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ} {g : ℝ → UnitAddTorus (Fin 3) → ℝ}
    (hF : IsSmoothVecOnTimeTorus TMax F) (hg : IsSmoothOnTimeTorus TMax g)
    {t : ℝ} (ht : t ∈ timeInterval TMax) {M : ℝ}
    (hF_b : ∀ x j, |F t x j| ≤ M) (hFt_b : ∀ x j, |vecTimeDeriv F t x j| ≤ M) :
    torusVecL2Sq (vecTimeDeriv (fun s y j ↦ F s y j * g s y) t) ≤
      6 * M ^ 2 * (torusL2Sq (g t) + torusL2Sq (timeDeriv g t)) := by
  have heq : vecTimeDeriv (fun s y j ↦ F s y j * g s y) t =
      fun x j ↦ vecTimeDeriv F t x j * g t x + F t x j * timeDeriv g t x :=
    funext fun x ↦ funext fun j ↦ vecTimeDeriv_vec_mul_scalar hF hg ht x j
  rw [heq]
  have hadd := torusVecL2Sq_add_le
    ((hF.vecTimeDeriv.at_time ht).scalar_mul (hg.at_time ht))
    ((hF.at_time ht).scalar_mul (hg.timeDeriv.at_time ht))
  have hcomm : ∀ (f : UnitAddTorus (Fin 3) → ℝ) (G : UnitAddTorus (Fin 3) → Fin 3 → ℝ),
      (torusVecL2Sq fun x j ↦ f x * G x j) = torusVecL2Sq fun x j ↦ G x j * f x :=
    fun f G ↦ by congr 1; funext x j; exact mul_comm _ _
  have heq' : (fun x j ↦ g t x * vecTimeDeriv F t x j + timeDeriv g t x * F t x j) =
      fun x j ↦ vecTimeDeriv F t x j * g t x + F t x j * timeDeriv g t x :=
    funext fun x ↦ funext fun j ↦ by ring
  rw [heq', hcomm (g t), hcomm (timeDeriv g t)] at hadd
  have b1 := torusVecL2Sq_vec_mul_bounded_le (hF.vecTimeDeriv.at_time ht) (hg.at_time ht) hFt_b
  have b2 := torusVecL2Sq_vec_mul_bounded_le (hF.at_time ht) (hg.timeDeriv.at_time ht) hF_b
  have b1' : 2 * torusVecL2Sq (fun x j ↦ vecTimeDeriv F t x j * g t x) ≤
      6 * M ^ 2 * torusL2Sq (g t) := by
    have h := mul_le_mul_of_nonneg_left b1 zero_le_two
    linarith [show 2 * (3 * M ^ 2 * torusL2Sq (g t)) = 6 * M ^ 2 * torusL2Sq (g t) by ring]
  have b2' : 2 * torusVecL2Sq (fun x j ↦ F t x j * timeDeriv g t x) ≤
      6 * M ^ 2 * torusL2Sq (timeDeriv g t) := by
    have h := mul_le_mul_of_nonneg_left b2 zero_le_two
    linarith [show 2 * (3 * M ^ 2 * torusL2Sq (timeDeriv g t)) =
      6 * M ^ 2 * torusL2Sq (timeDeriv g t) by ring]
  linarith

/-- `L²` bound on `∂_t (F g)` when both factors and time derivatives are in `L^∞`. -/
theorem torusVecL2Sq_timeDeriv_vec_mul_both_bounded {TMax : WithTop ℝ}
    {F : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ} {g : ℝ → UnitAddTorus (Fin 3) → ℝ}
    (hF : IsSmoothVecOnTimeTorus TMax F) (hg : IsSmoothOnTimeTorus TMax g)
    {t : ℝ} (ht : t ∈ timeInterval TMax) {M : ℝ} (hM0 : 0 ≤ M)
    (hF_b : ∀ x j, |F t x j| ≤ M) (hFt_b : ∀ x j, |vecTimeDeriv F t x j| ≤ M)
    (hg_b : ∀ x, |g t x| ≤ M) (hgt_b : ∀ x, |timeDeriv g t x| ≤ M) :
    torusVecL2Sq (vecTimeDeriv (fun s y j ↦ F s y j * g s y) t) ≤
      12 * M ^ 4 * torusL2Sq (fun _ ↦ 1) := by
  have hsm : IsSmoothTorusVec (vecTimeDeriv (fun s y j ↦ F s y j * g s y) t) := by
    have h1 : IsSmoothVecOnTimeTorus TMax (fun s y j ↦ g s y * F s y j) := hF.scalar_mul hg
    have h2 : vecTimeDeriv (fun s y j ↦ F s y j * g s y) t =
        vecTimeDeriv (fun s y j ↦ g s y * F s y j) t :=
      funext fun x ↦ funext fun j ↦ by simp only [vecTimeDeriv_apply, mul_comm]
    rw [h2]; exact h1.vecTimeDeriv.at_time ht
  have hbd := torusVecL2Sq_const_bound hsm (B := 2 * M ^ 2) (fun x j ↦ ?_)
  · have h3 : 3 * (2 * M ^ 2) ^ 2 * torusL2Sq (fun _ ↦ 1) =
        12 * M ^ 4 * torusL2Sq (fun _ ↦ 1) := by ring
    rwa [h3] at hbd
  · rw [vecTimeDeriv_vec_mul_scalar hF hg ht x j]
    have hp1 := mul_le_mul (hFt_b x j) (hg_b x) (abs_nonneg _) hM0
    have hp2 := mul_le_mul (hF_b x j) (hgt_b x) (abs_nonneg _) hM0
    have habs := (abs_add_le (vecTimeDeriv F t x j * g t x) (F t x j * timeDeriv g t x)).trans
      (by rw [abs_mul, abs_mul])
    nlinarith

/-- Sobolev trilinear estimate for `λ² ‖∂_t (U · div Ẽ)‖²_{L²}`. -/
theorem nonlin_vec_divE_timeDeriv_le {lam : ℝ} {z : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {U ETil vTil : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ} {t : ℝ}
    (hU_t : IsSmoothTorusVec (U t)) (hUt_t : IsSmoothTorusVec (vecTimeDeriv U t))
    (hET_t : IsSmoothTorusVec (ETil t)) (hETt_t : IsSmoothTorusVec (vecTimeDeriv ETil t))
    {A2 A1 : ℝ} (hA2_nn : 0 ≤ A2) (hA1_nn : 0 ≤ A1)
    (hU2 : A2 * torusVecH2Sq (U t) ≤ weightedNormSq lam z ETil vTil t)
    (hUt1 : A1 * torusVecH1Sq (vecTimeDeriv U t) ≤ weightedNormSq lam z ETil vTil t) :
    A1 * A2 * (lam ^ 2 * torusVecL2Sq (fun x j ↦
        vecTimeDeriv U t x j * torusDiv (ETil t) x +
          U t x j * torusDiv (vecTimeDeriv ETil t) x)) ≤
      (A2 * sobolevProductConst + A1 * sobolevSupConst) *
        (6 * (weightedNormSq lam z ETil vTil t) ^ 2) := by
  have h1 := torusVecL2Sq_add_le
    (hUt_t.scalar_mul hET_t.torusDiv) (hU_t.scalar_mul hETt_t.torusDiv)
  have h2 := sobolevProduct_scalar_vec_le hET_t.torusDiv hUt_t
  have h3 := sobolevSup_vec_scalar_le hU_t hETt_t.torusDiv
  have hW_nn := weightedNormSq_nonneg lam z ETil vTil t
  have hCS_nn := sobolevProductConst_pos.le
  have hCSp_nn := sobolevSupConst_pos.le
  have hB := lam_sq_torusH1Sq_divE_le_three_weightedNormSq
    (lam := lam) (z := z) (E := ETil) (v := vTil) (t := t) hET_t
  have hD := lam_sq_torusL2Sq_divEt_le_three_weightedNormSq
    (lam := lam) (z := z) (E := ETil) (v := vTil) (t := t) hETt_t
  have hp1 : sobolevProductConst * (A1 * torusVecH1Sq (vecTimeDeriv U t)) *
      (lam ^ 2 * torusH1Sq (torusDiv (ETil t))) ≤
      sobolevProductConst * weightedNormSq lam z ETil vTil t *
        (3 * weightedNormSq lam z ETil vTil t) :=
    (mul_le_mul_of_nonneg_left hB
      (mul_nonneg hCS_nn (mul_nonneg hA1_nn (torusVecH1Sq_nonneg _)))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hUt1 hCS_nn) (by linarith))
  have hp2 : sobolevSupConst * (A2 * torusVecH2Sq (U t)) *
      (lam ^ 2 * torusL2Sq (torusDiv (vecTimeDeriv ETil t))) ≤
      sobolevSupConst * weightedNormSq lam z ETil vTil t *
        (3 * weightedNormSq lam z ETil vTil t) :=
    (mul_le_mul_of_nonneg_left hD
      (mul_nonneg hCSp_nn (mul_nonneg hA2_nn (torusVecH2Sq_nonneg _)))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU2 hCSp_nn) (by linarith))
  have hA12_nn : 0 ≤ A1 * A2 * lam ^ 2 := mul_nonneg (mul_nonneg hA1_nn hA2_nn) (sq_nonneg _)
  have heq : (fun x j ↦ torusDiv (ETil t) x * vecTimeDeriv U t x j +
        torusDiv (vecTimeDeriv ETil t) x * U t x j) =
      fun x j ↦ vecTimeDeriv U t x j * torusDiv (ETil t) x +
        U t x j * torusDiv (vecTimeDeriv ETil t) x :=
    funext fun x ↦ funext fun j ↦ by ring
  have hcomm1 : (fun x j ↦ torusDiv (ETil t) x * vecTimeDeriv U t x j) =
      fun x j ↦ vecTimeDeriv U t x j * torusDiv (ETil t) x :=
    funext fun x ↦ funext fun j ↦ mul_comm _ _
  have hcomm2 : (fun x j ↦ torusDiv (vecTimeDeriv ETil t) x * U t x j) =
      fun x j ↦ U t x j * torusDiv (vecTimeDeriv ETil t) x :=
    funext fun x ↦ funext fun j ↦ mul_comm _ _
  rw [heq, hcomm1, hcomm2] at h1
  rw [hcomm1] at h2
  calc A1 * A2 * (lam ^ 2 * torusVecL2Sq (fun x j ↦
          vecTimeDeriv U t x j * torusDiv (ETil t) x +
            U t x j * torusDiv (vecTimeDeriv ETil t) x))
      = A1 * A2 * lam ^ 2 * torusVecL2Sq _ := by ring
    _ ≤ A1 * A2 * lam ^ 2 * (2 * torusVecL2Sq _ + 2 * torusVecL2Sq _) :=
        mul_le_mul_of_nonneg_left h1 hA12_nn
    _ ≤ A1 * A2 * lam ^ 2 *
          (2 * (sobolevProductConst * torusH1Sq (torusDiv (ETil t)) *
              torusVecH1Sq (vecTimeDeriv U t)) +
            2 * (sobolevSupConst * torusVecH2Sq (U t) *
              torusL2Sq (torusDiv (vecTimeDeriv ETil t)))) := by gcongr
    _ = 2 * A2 * (sobolevProductConst * (A1 * torusVecH1Sq (vecTimeDeriv U t)) *
            (lam ^ 2 * torusH1Sq (torusDiv (ETil t)))) +
          2 * A1 * (sobolevSupConst * (A2 * torusVecH2Sq (U t)) *
            (lam ^ 2 * torusL2Sq (torusDiv (vecTimeDeriv ETil t)))) := by ring
    _ ≤ 2 * A2 * (sobolevProductConst * weightedNormSq lam z ETil vTil t *
            (3 * weightedNormSq lam z ETil vTil t)) +
          2 * A1 * (sobolevSupConst * weightedNormSq lam z ETil vTil t *
            (3 * weightedNormSq lam z ETil vTil t)) := by
        linarith [mul_le_mul_of_nonneg_left hp1 (by linarith : 0 ≤ 2 * A2),
          mul_le_mul_of_nonneg_left hp2 (by linarith : 0 ≤ 2 * A1)]
    _ = (A2 * sobolevProductConst + A1 * sobolevSupConst) *
          (6 * (weightedNormSq lam z ETil vTil t) ^ 2) := by ring

private lemma nonlin_z_v_timeDeriv_le {lam : ℝ} {z : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {ETil vTil : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ} {t : ℝ}
    (hz_t : IsSmoothTorus (z t)) (hzt_t : IsSmoothTorus (timeDeriv z t))
    (hv_t : IsSmoothTorusVec (vTil t)) (hvt_t : IsSmoothTorusVec (vecTimeDeriv vTil t)) :
    torusVecL2Sq (fun x j ↦ timeDeriv z t x * vTil t x j + z t x * vecTimeDeriv vTil t x j) ≤
      4 * sobolevProductConst * (weightedNormSq lam z ETil vTil t) ^ 2 := by
  have h1 := torusVecL2Sq_add_le (hv_t.scalar_mul hzt_t) (hvt_t.scalar_mul hz_t)
  have h2 := sobolevProduct_scalar_vec_le hzt_t hv_t
  have h3 := sobolevProduct_scalar_vec_le hz_t hvt_t
  have hCS_nn := sobolevProductConst_pos.le
  have hW_nn := weightedNormSq_nonneg lam z ETil vTil t
  have hA := torusH1Sq_zt_le_weightedNormSq (lam := lam) (z := z) (E := ETil) (v := vTil) (t := t)
  have hB := (torusVecH1Sq_le_torusVecH2Sq (vTil t)).trans
    (torusVecH2Sq_v_le_weightedNormSq (lam := lam) (z := z) (E := ETil) (v := vTil) (t := t))
  have hC := (torusH1Sq_le_torusH2Sq (z t)).trans
    (torusH2Sq_z_le_weightedNormSq (lam := lam) (z := z) (E := ETil) (v := vTil) (t := t))
  have hD :=
    torusVecH1Sq_vt_le_weightedNormSq (lam := lam) (z := z) (E := ETil) (v := vTil) (t := t)
  have hsq : sobolevProductConst * (weightedNormSq lam z ETil vTil t) ^ 2 =
      sobolevProductConst * weightedNormSq lam z ETil vTil t *
        weightedNormSq lam z ETil vTil t := by ring
  have hp1 : sobolevProductConst * torusH1Sq (timeDeriv z t) * torusVecH1Sq (vTil t) ≤
      sobolevProductConst * (weightedNormSq lam z ETil vTil t) ^ 2 := by
    rw [hsq]; exact (mul_le_mul_of_nonneg_left hB (mul_nonneg hCS_nn (torusH1Sq_nonneg _))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hCS_nn) hW_nn)
  have hp2 : sobolevProductConst * torusH1Sq (z t) * torusVecH1Sq (vecTimeDeriv vTil t) ≤
      sobolevProductConst * (weightedNormSq lam z ETil vTil t) ^ 2 := by
    rw [hsq]; exact (mul_le_mul_of_nonneg_left hD (mul_nonneg hCS_nn (torusH1Sq_nonneg _))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC hCS_nn) hW_nn)
  have h2' := mul_le_mul_of_nonneg_left (h2.trans hp1) zero_le_two
  have h3' := mul_le_mul_of_nonneg_left (h3.trans hp2) zero_le_two
  have h4 : 2 * (sobolevProductConst * (weightedNormSq lam z ETil vTil t) ^ 2) +
      2 * (sobolevProductConst * (weightedNormSq lam z ETil vTil t) ^ 2) =
      4 * sobolevProductConst * (weightedNormSq lam z ETil vTil t) ^ 2 := by ring
  linarith

/-- Smoothness of right scalar multiplication of a smooth time-torus vector field. -/
theorem isSmoothVecOnTimeTorus_mul_right {TMax : WithTop ℝ}
    {F : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ} {g : ℝ → UnitAddTorus (Fin 3) → ℝ}
    (hF : IsSmoothVecOnTimeTorus TMax F) (hg : IsSmoothOnTimeTorus TMax g) :
    IsSmoothVecOnTimeTorus TMax (fun s y j ↦ F s y j * g s y) := by
  have heq : (fun s y j ↦ F s y j * g s y) = fun s y j ↦ g s y * F s y j :=
    funext fun s ↦ funext fun y ↦ funext fun j ↦ mul_comm _ _
  rw [heq]; exact hF.scalar_mul hg

/-- Uniform `L^∞` background bounds on `[0, T] × UnitAddTorus (Fin 3)` for first-order
time-derivative estimates. -/
structure LowOrderTimeBgBounds (D : UnitAddTorus (Fin 3) → ℝ)
    (n p : ℝ → UnitAddTorus (Fin 3) → ℝ)
    (E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ) (T : ℝ) where
  /-- Uniform bound constant `B ≥ 1`. -/
  B : ℝ
  /-- Lower bound `1 ≤ B`. -/
  hB : 1 ≤ B
  /-- `L^∞` bound on the doping profile `D`. -/
  hD : ∀ x, |D x| ≤ B
  /-- `L^∞` bound on `Z`. -/
  hZ : ∀ t ∈ Set.Icc 0 T, ∀ x, |totalDensity n p t x| ≤ B
  /-- `L^∞` bound on `∂_t Z`. -/
  hZt : ∀ t ∈ Set.Icc 0 T, ∀ x, |timeDeriv (totalDensity n p) t x| ≤ B
  /-- `L^∞` bound on `E`. -/
  hE : ∀ t ∈ Set.Icc 0 T, ∀ x j, |E t x j| ≤ B
  /-- `L^∞` bound on `div E`. -/
  hdE : ∀ t ∈ Set.Icc 0 T, ∀ x, |torusDiv (E t) x| ≤ B
  /-- `L^∞` bound on `∂_t E`. -/
  hEt : ∀ t ∈ Set.Icc 0 T, ∀ x j, |vecTimeDeriv E t x j| ≤ B
  /-- `L^∞` bound on `div ∂_t E`. -/
  hdEt : ∀ t ∈ Set.Icc 0 T, ∀ x, |torusDiv (vecTimeDeriv E t) x| ≤ B
  /-- `L^∞` bound on `∂_t^2 E`. -/
  hEtt : ∀ t ∈ Set.Icc 0 T, ∀ x j, |vecTimeDeriv (vecTimeDeriv E) t x j| ≤ B
  /-- `L^∞` bound on `Δ ∂_t E`. -/
  hlapdEt : ∀ t ∈ Set.Icc 0 T, ∀ x j, |torusVecLaplacian (vecTimeDeriv E t) x j| ≤ B
  /-- `L^∞` bound on `v`. -/
  hv : ∀ t ∈ Set.Icc 0 T, ∀ x j, |v t x j| ≤ B
  /-- `L^∞` bound on `∂_t v`. -/
  hvt : ∀ t ∈ Set.Icc 0 T, ∀ x j, |vecTimeDeriv v t x j| ≤ B
  /-- `L^∞` bound on `∇v`. -/
  hgradv : ∀ t ∈ Set.Icc 0 T, ∀ x j k, |torusGrad (fun y ↦ v t y k) x j| ≤ B
  /-- `L^∞` bound on `∇ ∂_t v`. -/
  hgradvt : ∀ t ∈ Set.Icc 0 T, ∀ x j k, |torusGrad (fun y ↦ vecTimeDeriv v t y k) x j| ≤ B

/-- Existence of `LowOrderTimeBgBounds` on `[0, T]` for a smooth limiting solution. -/
theorem get_lowOrderTimeBgBounds {μ : ℝ} {D : UnitAddTorus (Fin 3) → ℝ} {T₀ : WithTop ℝ}
    {n p Φ press : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    {T : ℝ} (hT0 : 0 ≤ T) (hT : (T : WithTop ℝ) < T₀) :
    Nonempty (LowOrderTimeBgBounds D n p E v T) := by
  have hDm := isSmoothOnTimeTorus_of_spatial T₀ hLim.smooth_D
  have hZ := hLim.smooth_n.totalDensity hLim.smooth_p
  have hv_comp := (isSmoothVecOnTimeTorus_iff T₀ v).1 hLim.smooth_v
  have hvt_comp := (isSmoothVecOnTimeTorus_iff T₀ (vecTimeDeriv v)).1 hLim.smooth_v.vecTimeDeriv
  obtain ⟨M1, _, h1⟩ := exists_uniform_bound_on_Icc hT0 hT hDm
  obtain ⟨M2, _, h2⟩ := exists_uniform_bound_on_Icc hT0 hT hZ
  obtain ⟨M3, _, h3⟩ := exists_uniform_bound_on_Icc hT0 hT hZ.timeDeriv
  obtain ⟨M4, _, h4⟩ := exists_uniform_vec_bound_on_Icc hT0 hT hLim.smooth_E
  obtain ⟨M5, _, h5⟩ := exists_uniform_bound_on_Icc hT0 hT hLim.smooth_E.torusDiv
  obtain ⟨M6, _, h6⟩ := exists_uniform_vec_bound_on_Icc hT0 hT hLim.smooth_E.vecTimeDeriv
  obtain ⟨M7, _, h7⟩ := exists_uniform_bound_on_Icc hT0 hT hLim.smooth_E.vecTimeDeriv.torusDiv
  obtain ⟨M8, _, h8⟩ :=
    exists_uniform_vec_bound_on_Icc hT0 hT hLim.smooth_E.vecTimeDeriv.vecTimeDeriv
  obtain ⟨M9, _, h9⟩ :=
    exists_uniform_vec_bound_on_Icc hT0 hT hLim.smooth_E.vecTimeDeriv.torusVecLaplacian
  obtain ⟨M10, _, h10⟩ := exists_uniform_vec_bound_on_Icc hT0 hT hLim.smooth_v
  obtain ⟨M11, _, h11⟩ := exists_uniform_vec_bound_on_Icc hT0 hT hLim.smooth_v.vecTimeDeriv
  obtain ⟨M12, _, h12⟩ := exists_uniform_vec_bound_on_Icc hT0 hT (hv_comp 0).torusGrad
  obtain ⟨M13, _, h13⟩ := exists_uniform_vec_bound_on_Icc hT0 hT (hv_comp 1).torusGrad
  obtain ⟨M14, _, h14⟩ := exists_uniform_vec_bound_on_Icc hT0 hT (hv_comp 2).torusGrad
  obtain ⟨M15, _, h15⟩ := exists_uniform_vec_bound_on_Icc hT0 hT (hvt_comp 0).torusGrad
  obtain ⟨M16, _, h16⟩ := exists_uniform_vec_bound_on_Icc hT0 hT (hvt_comp 1).torusGrad
  obtain ⟨M17, _, h17⟩ := exists_uniform_vec_bound_on_Icc hT0 hT (hvt_comp 2).torusGrad
  let B := max 1 (max (max (max (max M1 M2) (max M3 M4)) (max (max M5 M6) (max M7 M8)))
    (max (max (max M9 M10) (max M11 M12)) (max (max M13 M14) (max M15 (max M16 M17)))))
  have hle : ∀ x ∈ ({M1, M2, M3, M4, M5, M6, M7, M8, M9, M10, M11, M12, M13, M14,
      M15, M16, M17} : Finset ℝ), x ≤ B := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> dsimp only [B] <;> grind
  have ht0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT0⟩
  exact ⟨⟨B, le_max_left _ _,
    fun x ↦ (h1 0 ht0 x).trans (hle M1 (by simp)),
    fun t ht x ↦ (h2 t ht x).trans (hle M2 (by simp)),
    fun t ht x ↦ (h3 t ht x).trans (hle M3 (by simp)),
    fun t ht x j ↦ (h4 t ht x j).trans (hle M4 (by simp)),
    fun t ht x ↦ (h5 t ht x).trans (hle M5 (by simp)),
    fun t ht x j ↦ (h6 t ht x j).trans (hle M6 (by simp)),
    fun t ht x ↦ (h7 t ht x).trans (hle M7 (by simp)),
    fun t ht x j ↦ (h8 t ht x j).trans (hle M8 (by simp)),
    fun t ht x j ↦ (h9 t ht x j).trans (hle M9 (by simp)),
    fun t ht x j ↦ (h10 t ht x j).trans (hle M10 (by simp)),
    fun t ht x j ↦ (h11 t ht x j).trans (hle M11 (by simp)),
    fun t ht x j k ↦ by
      fin_cases k
      · exact (h12 t ht x j).trans (hle M12 (by simp))
      · exact (h13 t ht x j).trans (hle M13 (by simp))
      · exact (h14 t ht x j).trans (hle M14 (by simp)),
    fun t ht x j k ↦ by
      fin_cases k
      · exact (h15 t ht x j).trans (hle M15 (by simp))
      · exact (h16 t ht x j).trans (hle M16 (by simp))
      · exact (h17 t ht x j).trans (hle M17 (by simp))⟩⟩

end TimeDerivHelpers

/-! ### 2. Differential Energy Inequality for `∂_t z̃^λ` (eq. (2.34)) -/

section ZTimeDerivEstimate

/-- Differential `L^2` energy inequality for `∂_t z̃^λ` on `[0, T]` with constant independent of
`λ` (eq. (2.34)). -/
theorem err_zt_l2_deriv_le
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
              timeDeriv (errTotalDensity nLam pLam n p) t x *
                timeDeriv (timeDeriv (errTotalDensity nLam pLam n p)) t x) +
            torusVecL2Sq (torusGrad (timeDeriv (errTotalDensity nLam pLam n p) t)) ≤
          K * (torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
            torusVecL2Sq (errVec vLam v t) +
            torusVecL2Sq (vecTimeDeriv (errVec vLam v) t) +
            torusL2Sq (errTotalDensity nLam pLam n p t) +
            torusL2Sq (timeDeriv (errTotalDensity nLam pLam n p) t) +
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
    let hD_b := bg.hD
    let hZ_b := bg.hZ
    let hZt_b := bg.hZt
    let hE_b := bg.hE
    let hdivE_b := bg.hdE
    let hEt_b := bg.hEt
    let hdivEt_b := bg.hdEt
    let hv_b := bg.hv
    let hvt_b := bg.hvt
    let C1 : ℝ := max 1
      (72 * B ^ 4 * (torusL2Sq (fun _ ↦ 1) + 1) + 84 * (sobolevProductConst + sobolevSupConst))
    refine ⟨C1, by positivity, ?_⟩
    intro lam TStar nLam pLam ΦLam pressLam ELam vLam hSol hTStar t htIcc
    have ht : t ∈ timeInterval (min T₀ TStar) :=
      Icc_subset_timeInterval (lt_min hT hTStar) htIcc
    have hz_sm := isSmoothOnTimeTorus_errTotalDensity hSol.smooth_nLam hSol.smooth_pLam
      hLim.smooth_n hLim.smooth_p
    have hET_sm := isSmoothVecOnTimeTorus_errVec hSol.smooth_ELam hLim.smooth_E
    have hvT_sm := isSmoothVecOnTimeTorus_errVec hSol.smooth_vLam hLim.smooth_v
    have hEm := hLim.smooth_E.mono (min_le_left T₀ TStar)
    have hvm := hLim.smooth_v.mono (min_le_left T₀ TStar)
    have hZm := (hLim.smooth_n.totalDensity hLim.smooth_p).mono (min_le_left T₀ TStar)
    have hzt_t := hz_sm.timeDeriv.at_time ht
    have hz_t := hz_sm.at_time ht
    have hET_t := hET_sm.at_time ht
    have hETt_t := hET_sm.vecTimeDeriv.at_time ht
    have hvT_t := hvT_sm.at_time ht
    have hvTt_t := hvT_sm.vecTimeDeriv.at_time ht
    let F1 : UnitAddTorus (Fin 3) → Fin 3 → ℝ :=
      fun y j ↦ torusGrad (timeDeriv (errTotalDensity nLam pLam n p) t) y j +
        D y * vecTimeDeriv (errVec ELam E) t y j
    let F2 : UnitAddTorus (Fin 3) → Fin 3 → ℝ :=
      vecTimeDeriv (fun s y j ↦
        E s y j * torusDiv (errVec ELam E s) y + errVec ELam E s y j * torusDiv (E s) y) t
    let F3 : UnitAddTorus (Fin 3) → Fin 3 → ℝ :=
      vecTimeDeriv (fun s y j ↦ E s y j * torusDiv (E s) y) t
    let F4 : UnitAddTorus (Fin 3) → Fin 3 → ℝ :=
      vecTimeDeriv (fun s y j ↦
        errTotalDensity nLam pLam n p s y * errVec vLam v s y j +
          errTotalDensity nLam pLam n p s y * v s y j) t
    let F5 : UnitAddTorus (Fin 3) → Fin 3 → ℝ :=
      vecTimeDeriv (fun s y j ↦ totalDensity n p s y * errVec vLam v s y j) t
    let F6 : UnitAddTorus (Fin 3) → Fin 3 → ℝ :=
      vecTimeDeriv (fun s y j ↦ errVec ELam E s y j * torusDiv (errVec ELam E s) y) t
    have hF1_sm : IsSmoothTorusVec F1 := hzt_t.torusGrad.add (hETt_t.scalar_mul hLim.smooth_D)
    have hF2_sm : IsSmoothTorusVec F2 :=
      ((isSmoothVecOnTimeTorus_mul_right hEm hET_sm.torusDiv).add
        (isSmoothVecOnTimeTorus_mul_right hET_sm hEm.torusDiv)).vecTimeDeriv.at_time ht
    have hF3_sm : IsSmoothTorusVec F3 :=
      (isSmoothVecOnTimeTorus_mul_right hEm hEm.torusDiv).vecTimeDeriv.at_time ht
    have hF4_sm : IsSmoothTorusVec F4 :=
      ((hvT_sm.scalar_mul hz_sm).add (hvm.scalar_mul hz_sm)).vecTimeDeriv.at_time ht
    have hF5_sm : IsSmoothTorusVec F5 := (hvT_sm.scalar_mul hZm).vecTimeDeriv.at_time ht
    have hF6_sm : IsSmoothTorusVec F6 :=
      (isSmoothVecOnTimeTorus_mul_right hET_sm hET_sm.torusDiv).vecTimeDeriv.at_time ht
    have hint_eq : ∫ x : UnitAddTorus (Fin 3),
        timeDeriv (errTotalDensity nLam pLam n p) t x *
          timeDeriv (timeDeriv (errTotalDensity nLam pLam n p)) t x =
        (∫ x, timeDeriv (errTotalDensity nLam pLam n p) t x * torusDiv F1 x) -
        lam ^ 2 * (∫ x, timeDeriv (errTotalDensity nLam pLam n p) t x * torusDiv F2 x) -
        lam ^ 2 * (∫ x, timeDeriv (errTotalDensity nLam pLam n p) t x * torusDiv F3 x) -
        (∫ x, timeDeriv (errTotalDensity nLam pLam n p) t x * torusDiv F4 x) -
        (∫ x, timeDeriv (errTotalDensity nLam pLam n p) t x * torusDiv F5 x) -
        lam ^ 2 * (∫ x, timeDeriv (errTotalDensity nLam pLam n p) t x * torusDiv F6 x) := by
      have hpt : (fun x ↦ timeDeriv (errTotalDensity nLam pLam n p) t x *
            timeDeriv (timeDeriv (errTotalDensity nLam pLam n p)) t x) = fun x ↦
          timeDeriv (errTotalDensity nLam pLam n p) t x * torusDiv F1 x -
          lam ^ 2 * (timeDeriv (errTotalDensity nLam pLam n p) t x * torusDiv F2 x) -
          lam ^ 2 * (timeDeriv (errTotalDensity nLam pLam n p) t x * torusDiv F3 x) -
          timeDeriv (errTotalDensity nLam pLam n p) t x * torusDiv F4 x -
          timeDeriv (errTotalDensity nLam pLam n p) t x * torusDiv F5 x -
          lam ^ 2 * (timeDeriv (errTotalDensity nLam pLam n p) t x * torusDiv F6 x) :=
        funext fun x ↦ by
          rw [reduced_err_z_timeDeriv_eq hSol hLim ht x]; dsimp only [F1, F2, F3, F4, F5, F6]; ring
      have i1 := integrable_of_isSmoothTorus (hzt_t.mul hF1_sm.torusDiv)
      have i2 := (integrable_of_isSmoothTorus (hzt_t.mul hF2_sm.torusDiv)).const_mul (lam ^ 2)
      have i3 := (integrable_of_isSmoothTorus (hzt_t.mul hF3_sm.torusDiv)).const_mul (lam ^ 2)
      have i4 := integrable_of_isSmoothTorus (hzt_t.mul hF4_sm.torusDiv)
      have i5 := integrable_of_isSmoothTorus (hzt_t.mul hF5_sm.torusDiv)
      have i6 := (integrable_of_isSmoothTorus (hzt_t.mul hF6_sm.torusDiv)).const_mul (lam ^ 2)
      have hs5 := integral_sub ((((i1.sub i2).sub i3).sub i4).sub i5) i6
      have hs4 := integral_sub (((i1.sub i2).sub i3).sub i4) i5
      have hs3 := integral_sub ((i1.sub i2).sub i3) i4
      have hs2 := integral_sub (i1.sub i2) i3
      have hs1 := integral_sub i1 i2
      simp only [Pi.sub_apply] at hs5 hs4 hs3 hs2 hs1
      rw [hpt, hs5, hs4, hs3, hs2, hs1]
      simp only [integral_const_mul]
    have hI1 : ∫ x, timeDeriv (errTotalDensity nLam pLam n p) t x * torusDiv F1 x ≤
        -(11 / 12 : ℝ) * torusVecL2Sq (torusGrad (timeDeriv (errTotalDensity nLam pLam n p) t)) +
          3 * B ^ 2 * torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) := by
      rw [integral_mul_torusDiv hzt_t hF1_sm]
      have hexp :
          (fun x ↦ vecDot (torusGrad (timeDeriv (errTotalDensity nLam pLam n p) t) x) (F1 x)) =
          fun x ↦ vecSq (torusGrad (timeDeriv (errTotalDensity nLam pLam n p) t) x) +
            vecDot (torusGrad (timeDeriv (errTotalDensity nLam pLam n p) t) x)
              (fun j ↦ D x * vecTimeDeriv (errVec ELam E) t x j) := funext fun x ↦ by
        simp only [F1, vecDot_apply, vecSq_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hexp,
        integral_add (integrable_of_isSmoothTorus hzt_t.torusGrad.vecSq)
          (integrable_of_isSmoothTorus (hzt_t.torusGrad.vecDot (hETt_t.scalar_mul hLim.smooth_D))),
        ← torusVecL2Sq_eq_integral hzt_t.torusGrad]
      have hcs := integral_vecDot_le_eps_add hzt_t.torusGrad (hETt_t.scalar_mul hLim.smooth_D)
        (ε := (1 / 12 : ℝ)) (by norm_num)
      have hD_bd := torusVecL2Sq_scalar_mul_bounded_le hLim.smooth_D hETt_t hD_b
      have h4 : (1 : ℝ) / (4 * (1 / 12 : ℝ)) = 3 := by norm_num
      rw [h4] at hcs
      linarith
        [neg_le_abs (∫ x, vecDot (torusGrad (timeDeriv (errTotalDensity nLam pLam n p) t) x)
          (fun j ↦ D x * vecTimeDeriv (errVec ELam E) t x j))]
    have hcs_div : ∀ (G : UnitAddTorus (Fin 3) → Fin 3 → ℝ) (hG : IsSmoothTorusVec G) (c : ℝ),
        -(c * ∫ x, timeDeriv (errTotalDensity nLam pLam n p) t x * torusDiv G x) ≤
          (1 / 12 : ℝ) * torusVecL2Sq (torusGrad (timeDeriv (errTotalDensity nLam pLam n p) t)) +
            3 * c ^ 2 * torusVecL2Sq G := by
      intro G hG c
      have heq : c * ∫ x, timeDeriv (errTotalDensity nLam pLam n p) t x * torusDiv G x =
          ∫ x, timeDeriv (errTotalDensity nLam pLam n p) t x *
            torusDiv (fun y j ↦ c * G y j) x := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
          dsimp only; rw [torusDiv_const_mul hG c x]; ring)
      rw [heq]
      have hbd :=
        abs_integral_mul_torusDiv_le_eps hzt_t (hG.scalar_mul (isSmoothTorus_const c))
          (ε := (1 / 12 : ℝ)) (by norm_num)
      have h4 : (1 : ℝ) / (4 * (1 / 12 : ℝ)) = 3 := by norm_num
      rw [h4, torusVecL2Sq_const_mul, ← mul_assoc] at hbd
      exact (neg_le_abs _).trans hbd
    have hF2_bd : torusVecL2Sq F2 ≤
        12 * B ^ 2 * (torusL2Sq (torusDiv (errVec ELam E t)) +
          torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t)) +
          torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) + torusVecL2Sq (errVec ELam E t)) := by
      have heq : F2 = fun x j ↦
          vecTimeDeriv (fun s y j ↦ E s y j * torusDiv (errVec ELam E s) y) t x j +
          vecTimeDeriv (fun s y j ↦ errVec ELam E s y j * torusDiv (E s) y) t x j :=
        funext fun x ↦ funext fun j ↦ vecTimeDeriv_add
          (isSmoothVecOnTimeTorus_mul_right hEm hET_sm.torusDiv)
          (isSmoothVecOnTimeTorus_mul_right hET_sm hEm.torusDiv) ht x j
      rw [heq]
      have hadd := torusVecL2Sq_add_le
        ((isSmoothVecOnTimeTorus_mul_right hEm hET_sm.torusDiv).vecTimeDeriv.at_time ht)
        ((isSmoothVecOnTimeTorus_mul_right hET_sm hEm.torusDiv).vecTimeDeriv.at_time ht)
      have b1 := torusVecL2Sq_timeDeriv_vec_mul_bounded_left hEm hET_sm.torusDiv ht
        (hE_b t htIcc) (hEt_b t htIcc)
      have b2 := torusVecL2Sq_timeDeriv_vec_mul_bounded_right hET_sm hEm.torusDiv ht
        (hdivE_b t htIcc)
        (fun x ↦ by rw [timeDeriv_torusDiv hEm ht x]; exact hdivEt_b t htIcc x)
      rw [show timeDeriv (fun s ↦ torusDiv (errVec ELam E s)) t =
          torusDiv (vecTimeDeriv (errVec ELam E) t) from
        funext fun x ↦ timeDeriv_torusDiv hET_sm ht x] at b1
      have hB_E : 0 ≤ B ^ 2 * (torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
          torusVecL2Sq (errVec ELam E t)) :=
        mul_nonneg (sq_nonneg B) (add_nonneg (torusVecL2Sq_nonneg _) (torusVecL2Sq_nonneg _))
      dsimp only [B] at b1 b2 hB_E ⊢
      linarith only [hadd, b1, b2, hB_E,
        show 12 * B ^ 2 * (torusL2Sq (torusDiv (errVec ELam E t)) +
            torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t)) +
            torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) + torusVecL2Sq (errVec ELam E t)) =
          12 * (B ^ 2 * (torusL2Sq (torusDiv (errVec ELam E t)) +
            torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t)))) +
          12 * (B ^ 2 * (torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
            torusVecL2Sq (errVec ELam E t))) by ring,
        show 6 * B ^ 2 * (torusL2Sq (torusDiv (errVec ELam E t)) +
            torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t))) =
          6 * (B ^ 2 * (torusL2Sq (torusDiv (errVec ELam E t)) +
            torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t)))) by ring,
        show 2 * B ^ 2 * (torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
            torusVecL2Sq (errVec ELam E t)) =
          2 * (B ^ 2 * (torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
            torusVecL2Sq (errVec ELam E t))) by ring]
    have hF3_bd : torusVecL2Sq F3 ≤ 12 * B ^ 4 * torusL2Sq (fun _ ↦ 1) :=
      torusVecL2Sq_timeDeriv_vec_mul_both_bounded hEm hEm.torusDiv ht (by positivity)
        (hE_b t htIcc) (hEt_b t htIcc) (hdivE_b t htIcc)
        (fun x ↦ by rw [timeDeriv_torusDiv hEm ht x]; exact hdivEt_b t htIcc x)
    have hF4_bd : torusVecL2Sq F4 ≤
        12 * B ^ 2 * (torusL2Sq (errTotalDensity nLam pLam n p t) +
          torusL2Sq (timeDeriv (errTotalDensity nLam pLam n p) t)) +
          8 * sobolevProductConst * (weightedNormSq lam (errTotalDensity nLam pLam n p)
            (errVec ELam E) (errVec vLam v) t) ^ 2 := by
      have heq : F4 = fun x j ↦
          vecTimeDeriv
            (fun s y j ↦ errVec vLam v s y j * errTotalDensity nLam pLam n p s y) t x j +
          vecTimeDeriv (fun s y j ↦ v s y j * errTotalDensity nLam pLam n p s y) t x j :=
        funext fun x ↦ funext fun j ↦ by
          dsimp only [F4]
          rw [vecTimeDeriv_add (hvT_sm.scalar_mul hz_sm) (hvm.scalar_mul hz_sm) ht x j]
          simp only [vecTimeDeriv_apply, mul_comm]
      rw [heq]
      have hadd := torusVecL2Sq_add_le
        ((isSmoothVecOnTimeTorus_mul_right hvT_sm hz_sm).vecTimeDeriv.at_time ht)
        ((isSmoothVecOnTimeTorus_mul_right hvm hz_sm).vecTimeDeriv.at_time ht)
      have b1 : torusVecL2Sq (vecTimeDeriv (fun s y j ↦
            errVec vLam v s y j * errTotalDensity nLam pLam n p s y) t) ≤
          4 * sobolevProductConst * (weightedNormSq lam (errTotalDensity nLam pLam n p)
            (errVec ELam E) (errVec vLam v) t) ^ 2 := by
        have hfn : vecTimeDeriv (fun s y j ↦
              errVec vLam v s y j * errTotalDensity nLam pLam n p s y) t =
            fun x j ↦ timeDeriv (errTotalDensity nLam pLam n p) t x * errVec vLam v t x j +
              errTotalDensity nLam pLam n p t x * vecTimeDeriv (errVec vLam v) t x j :=
          funext fun x ↦ funext fun j ↦ by
            rw [vecTimeDeriv_vec_mul_scalar hvT_sm hz_sm ht x j]; ring
        rw [hfn]; exact nonlin_z_v_timeDeriv_le hz_t hzt_t hvT_t hvTt_t
      have b2 := torusVecL2Sq_timeDeriv_vec_mul_bounded_left hvm hz_sm ht
        (hv_b t htIcc) (hvt_b t htIcc)
      dsimp only [B] at b2 ⊢
      linarith only [hadd, b1, b2]
    have hF5_bd : torusVecL2Sq F5 ≤
        2 * B ^ 2 * (torusVecL2Sq (vecTimeDeriv (errVec vLam v) t) +
          torusVecL2Sq (errVec vLam v t)) := by
      have hswap : F5 = vecTimeDeriv (fun s y j ↦ errVec vLam v s y j * totalDensity n p s y) t :=
        funext fun x ↦ funext fun j ↦ by simp only [F5, vecTimeDeriv_apply, mul_comm]
      rw [hswap]
      exact torusVecL2Sq_timeDeriv_vec_mul_bounded_right hvT_sm hZm ht
        (hZ_b t htIcc) (hZt_b t htIcc)
    have hF6_bd : lam ^ 4 * torusVecL2Sq F6 ≤
        6 * (sobolevProductConst + sobolevSupConst) *
          (weightedNormSq lam (errTotalDensity nLam pLam n p)
            (errVec ELam E) (errVec vLam v) t) ^ 2 := by
      let F6' : UnitAddTorus (Fin 3) → Fin 3 → ℝ := fun x j ↦
        vecTimeDeriv (errVec ELam E) t x j * torusDiv (errVec ELam E t) x +
          errVec ELam E t x j * torusDiv (vecTimeDeriv (errVec ELam E) t) x
      have heq : F6 = F6' := funext fun x ↦ funext fun j ↦ by
        dsimp only [F6, F6']
        rw [vecTimeDeriv_vec_mul_scalar hET_sm hET_sm.torusDiv ht x j,
          timeDeriv_torusDiv hET_sm ht x]
      rw [heq]
      have hraw := nonlin_vec_divE_timeDeriv_le
        (z := errTotalDensity nLam pLam n p) (vTil := errVec vLam v)
        hET_t hETt_t hET_t hETt_t (sq_nonneg lam) (sq_nonneg lam)
        lam_sq_torusVecH2Sq_E_le_weightedNormSq
        lam_sq_torusVecH1Sq_Et_le_weightedNormSq
      have hmul : lam ^ 2 * (lam ^ 4 * torusVecL2Sq F6') ≤
          lam ^ 2 * (6 * (sobolevProductConst + sobolevSupConst) *
            (weightedNormSq lam (errTotalDensity nLam pLam n p)
              (errVec ELam E) (errVec vLam v) t) ^ 2) := by
        calc lam ^ 2 * (lam ^ 4 * torusVecL2Sq F6')
            = lam ^ 2 * lam ^ 2 * (lam ^ 2 * torusVecL2Sq F6') := by ring
          _ ≤ (lam ^ 2 * sobolevProductConst + lam ^ 2 * sobolevSupConst) *
                (6 * (weightedNormSq lam (errTotalDensity nLam pLam n p)
                  (errVec ELam E) (errVec vLam v) t) ^ 2) := hraw
          _ = lam ^ 2 * (6 * (sobolevProductConst + sobolevSupConst) *
                (weightedNormSq lam (errTotalDensity nLam pLam n p)
                  (errVec ELam E) (errVec vLam v) t) ^ 2) := by ring
      exact le_of_mul_le_mul_left hmul (sq_pos_of_pos hSol.lam_pos)
    have h2 := hcs_div F2 hF2_sm (lam ^ 2)
    have h3 := hcs_div F3 hF3_sm (lam ^ 2)
    have h4 := hcs_div F4 hF4_sm 1
    have h5 := hcs_div F5 hF5_sm 1
    have h6 := hcs_div F6 hF6_sm (lam ^ 2)
    have hlam4_sq : (lam ^ 2) ^ 2 = lam ^ 4 := by ring
    rw [hlam4_sq] at h2 h3 h6
    have hb2 : 3 * lam ^ 4 * torusVecL2Sq F2 ≤
        36 * B ^ 2 * (lam ^ 4 * (torusVecL2Sq (errVec ELam E t) +
          torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
          torusL2Sq (torusDiv (errVec ELam E t)) +
          torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t)))) := by
      have hm := mul_le_mul_of_nonneg_left hF2_bd (by positivity : 0 ≤ 3 * lam ^ 4)
      linarith only [hm, show 3 * lam ^ 4 * (12 * B ^ 2 * (torusL2Sq (torusDiv (errVec ELam E t)) +
          torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t)) +
          torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) + torusVecL2Sq (errVec ELam E t))) =
        36 * B ^ 2 * (lam ^ 4 * (torusVecL2Sq (errVec ELam E t) +
          torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
          torusL2Sq (torusDiv (errVec ELam E t)) +
          torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t)))) by ring]
    have hb3 : 3 * lam ^ 4 * torusVecL2Sq F3 ≤
        36 * B ^ 4 * torusL2Sq (fun _ ↦ 1) * lam ^ 4 := by
      have hm := mul_le_mul_of_nonneg_left hF3_bd (by positivity : 0 ≤ 3 * lam ^ 4)
      linarith only [hm, show 3 * lam ^ 4 * (12 * B ^ 4 * torusL2Sq (fun _ ↦ 1)) =
        36 * B ^ 4 * torusL2Sq (fun _ ↦ 1) * lam ^ 4 by ring]
    have hb4 : 3 * 1 ^ 2 * torusVecL2Sq F4 ≤
        36 * B ^ 2 * (torusL2Sq (errTotalDensity nLam pLam n p t) +
          torusL2Sq (timeDeriv (errTotalDensity nLam pLam n p) t)) +
          24 * sobolevProductConst * (weightedNormSq lam (errTotalDensity nLam pLam n p)
            (errVec ELam E) (errVec vLam v) t) ^ 2 := by
      linarith only [hF4_bd]
    have hb5 : 3 * 1 ^ 2 * torusVecL2Sq F5 ≤
        6 * B ^ 2 * (torusVecL2Sq (errVec vLam v t) +
          torusVecL2Sq (vecTimeDeriv (errVec vLam v) t)) := by
      linarith only [hF5_bd]
    have hb6 : 3 * lam ^ 4 * torusVecL2Sq F6 ≤
        18 * (sobolevProductConst + sobolevSupConst) *
          (weightedNormSq lam (errTotalDensity nLam pLam n p)
            (errVec ELam E) (errVec vLam v) t) ^ 2 := by
      linarith only [hF6_bd]
    have hlhs_le : 2 * (∫ x, timeDeriv (errTotalDensity nLam pLam n p) t x *
          timeDeriv (timeDeriv (errTotalDensity nLam pLam n p)) t x) +
        torusVecL2Sq (torusGrad (timeDeriv (errTotalDensity nLam pLam n p) t)) ≤
        72 * B ^ 2 * (torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
          torusVecL2Sq (errVec vLam v t) + torusVecL2Sq (vecTimeDeriv (errVec vLam v) t) +
          torusL2Sq (errTotalDensity nLam pLam n p t) +
          torusL2Sq (timeDeriv (errTotalDensity nLam pLam n p) t) +
          lam ^ 4 * (torusVecL2Sq (errVec ELam E t) +
            torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
            torusL2Sq (torusDiv (errVec ELam E t)) +
            torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t)))) +
        84 * (sobolevProductConst + sobolevSupConst) *
          (weightedNormSq lam (errTotalDensity nLam pLam n p)
            (errVec ELam E) (errVec vLam v) t) ^ 2 +
        72 * B ^ 4 * torusL2Sq (fun _ ↦ 1) * lam ^ 4 := by
      have hnn1 := torusVecL2Sq_nonneg (vecTimeDeriv (errVec ELam E) t)
      have hnn2 := torusVecL2Sq_nonneg (errVec vLam v t)
      have hnn3 := torusVecL2Sq_nonneg (vecTimeDeriv (errVec vLam v) t)
      have hnn4 := torusL2Sq_nonneg (errTotalDensity nLam pLam n p t)
      have hnn5 := torusL2Sq_nonneg (timeDeriv (errTotalDensity nLam pLam n p) t)
      have hnn6 := torusVecL2Sq_nonneg (errVec ELam E t)
      have hnn7 := torusL2Sq_nonneg (torusDiv (errVec ELam E t))
      have hnn8 := torusL2Sq_nonneg (torusDiv (vecTimeDeriv (errVec ELam E) t))
      have hB2_nn : 0 ≤ B ^ 2 := sq_nonneg B
      have h_b2_et : 0 ≤ B ^ 2 * torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) :=
        mul_nonneg hB2_nn hnn1
      have h_b2_vt : 0 ≤ B ^ 2 * (torusVecL2Sq (errVec vLam v t) +
          torusVecL2Sq (vecTimeDeriv (errVec vLam v) t)) :=
        mul_nonneg hB2_nn (add_nonneg hnn2 hnn3)
      have h_b2_z : 0 ≤ B ^ 2 * (torusL2Sq (errTotalDensity nLam pLam n p t) +
          torusL2Sq (timeDeriv (errTotalDensity nLam pLam n p) t)) :=
        mul_nonneg hB2_nn (add_nonneg hnn4 hnn5)
      have h_b2_l4 : 0 ≤ B ^ 2 * (lam ^ 4 * (torusVecL2Sq (errVec ELam E t) +
          torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
          torusL2Sq (torusDiv (errVec ELam E t)) +
          torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t)))) :=
        mul_nonneg hB2_nn (mul_nonneg (by positivity)
          (add_nonneg (add_nonneg (add_nonneg hnn6 hnn1) hnn7) hnn8))
      have h_slack_ss : 0 ≤ 48 * sobolevSupConst * (weightedNormSq lam
          (errTotalDensity nLam pLam n p) (errVec ELam E) (errVec vLam v) t) ^ 2 :=
        mul_nonneg (mul_nonneg (by norm_num) sobolevSupConst_pos.le) (sq_nonneg _)
      linarith only [hint_eq, hI1, h2, h3, h4, h5, h6, hb2, hb3, hb4, hb5, hb6,
        h_b2_et, h_b2_vt, h_b2_z, h_b2_l4, h_slack_ss,
        show 3 * B ^ 2 * torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) =
          3 * (B ^ 2 * torusVecL2Sq (vecTimeDeriv (errVec ELam E) t)) by ring,
        show 6 * B ^ 2 * (torusVecL2Sq (errVec vLam v t) +
            torusVecL2Sq (vecTimeDeriv (errVec vLam v) t)) =
          6 * (B ^ 2 * (torusVecL2Sq (errVec vLam v t) +
            torusVecL2Sq (vecTimeDeriv (errVec vLam v) t))) by ring,
        show 36 * B ^ 2 * (torusL2Sq (errTotalDensity nLam pLam n p t) +
            torusL2Sq (timeDeriv (errTotalDensity nLam pLam n p) t)) =
          36 * (B ^ 2 * (torusL2Sq (errTotalDensity nLam pLam n p t) +
            torusL2Sq (timeDeriv (errTotalDensity nLam pLam n p) t))) by ring,
        show 36 * B ^ 2 * (lam ^ 4 * (torusVecL2Sq (errVec ELam E t) +
            torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
            torusL2Sq (torusDiv (errVec ELam E t)) +
            torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t)))) =
          36 * (B ^ 2 * (lam ^ 4 * (torusVecL2Sq (errVec ELam E t) +
            torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
            torusL2Sq (torusDiv (errVec ELam E t)) +
            torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t))))) by ring,
        show 72 * B ^ 2 * (torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
            torusVecL2Sq (errVec vLam v t) + torusVecL2Sq (vecTimeDeriv (errVec vLam v) t) +
            torusL2Sq (errTotalDensity nLam pLam n p t) +
            torusL2Sq (timeDeriv (errTotalDensity nLam pLam n p) t) +
            lam ^ 4 * (torusVecL2Sq (errVec ELam E t) +
              torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
              torusL2Sq (torusDiv (errVec ELam E t)) +
              torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t)))) =
          72 * (B ^ 2 * torusVecL2Sq (vecTimeDeriv (errVec ELam E) t)) +
          72 * (B ^ 2 * (torusVecL2Sq (errVec vLam v t) +
            torusVecL2Sq (vecTimeDeriv (errVec vLam v) t))) +
          72 * (B ^ 2 * (torusL2Sq (errTotalDensity nLam pLam n p t) +
            torusL2Sq (timeDeriv (errTotalDensity nLam pLam n p) t))) +
          72 * (B ^ 2 * (lam ^ 4 * (torusVecL2Sq (errVec ELam E t) +
            torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
            torusL2Sq (torusDiv (errVec ELam E t)) +
            torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t))))) by ring]
    have hB2_ge : 1 ≤ B ^ 2 := by
      have hp := pow_le_pow_left₀ zero_le_one hB_ge 2
      linarith only [hp]
    have hB4_ge : B ^ 2 ≤ B ^ 4 := by
      have h4 : B ^ 4 = B ^ 2 * B ^ 2 := by ring
      have hm := mul_le_mul_of_nonneg_left hB2_ge (sq_nonneg B)
      linarith only [h4, hm]
    have hC1_ge : 72 * B ^ 4 * (torusL2Sq (fun _ ↦ 1) + 1) +
        84 * (sobolevProductConst + sobolevSupConst) ≤ C1 := le_max_right _ _
    have hL1_nn := torusL2Sq_nonneg (fun _ : UnitAddTorus (Fin 3) ↦ (1 : ℝ))
    have hCS_nn := sobolevProductConst_pos.le
    have hCSp_nn := sobolevSupConst_pos.le
    have h72_le : 72 * B ^ 2 ≤ C1 := by
      have hb41 : 72 * B ^ 4 ≤ 72 * B ^ 4 * (torusL2Sq (fun _ ↦ 1) + 1) := by
        have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ torusL2Sq (fun _ ↦ 1) + 1 by linarith)
          (by positivity : 0 ≤ 72 * B ^ 4)
        linarith only [this]
      have hnl_nn : 0 ≤ 84 * (sobolevProductConst + sobolevSupConst) := by
        linarith only [hCS_nn, hCSp_nn]
      linarith only [hB4_ge, hb41, hC1_ge, hnl_nn]
    have h72b_le : 72 * B ^ 4 * torusL2Sq (fun _ ↦ 1) ≤ C1 := by
      have hb41 : 72 * B ^ 4 * torusL2Sq (fun _ ↦ 1) ≤
          72 * B ^ 4 * (torusL2Sq (fun _ ↦ 1) + 1) := by
        have : 0 ≤ 72 * B ^ 4 := by positivity
        linarith only [this]
      have hnl_nn : 0 ≤ 84 * (sobolevProductConst + sobolevSupConst) := by
        linarith only [hCS_nn, hCSp_nn]
      linarith only [hb41, hC1_ge, hnl_nn]
    have hnl_le : 84 * (sobolevProductConst + sobolevSupConst) ≤ C1 := by
      have : 0 ≤ 72 * B ^ 4 * (torusL2Sq (fun _ ↦ 1) + 1) := by
        exact mul_nonneg (by positivity) (by linarith only [hL1_nn])
      linarith only [this, hC1_ge]
    have hsum_nn : 0 ≤ torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
        torusVecL2Sq (errVec vLam v t) + torusVecL2Sq (vecTimeDeriv (errVec vLam v) t) +
        torusL2Sq (errTotalDensity nLam pLam n p t) +
        torusL2Sq (timeDeriv (errTotalDensity nLam pLam n p) t) +
        lam ^ 4 * (torusVecL2Sq (errVec ELam E t) +
          torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
          torusL2Sq (torusDiv (errVec ELam E t)) +
          torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t))) := by
      have := torusVecL2Sq_nonneg (vecTimeDeriv (errVec ELam E) t)
      have := torusVecL2Sq_nonneg (errVec vLam v t)
      have := torusVecL2Sq_nonneg (vecTimeDeriv (errVec vLam v) t)
      have := torusL2Sq_nonneg (errTotalDensity nLam pLam n p t)
      have := torusL2Sq_nonneg (timeDeriv (errTotalDensity nLam pLam n p) t)
      have := torusVecL2Sq_nonneg (errVec ELam E t)
      have := torusL2Sq_nonneg (torusDiv (errVec ELam E t))
      have := torusL2Sq_nonneg (torusDiv (vecTimeDeriv (errVec ELam E) t))
      have : 0 ≤ lam ^ 4 * (torusVecL2Sq (errVec ELam E t) +
          torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
          torusL2Sq (torusDiv (errVec ELam E t)) +
          torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t))) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
    have hW2_nn : 0 ≤ (weightedNormSq lam (errTotalDensity nLam pLam n p)
        (errVec ELam E) (errVec vLam v) t) ^ 2 := sq_nonneg _
    have hlam4_nn : 0 ≤ lam ^ 4 := by positivity
    have h_sum_bd := mul_le_mul_of_nonneg_right h72_le hsum_nn
    have h_w2_bd := mul_le_mul_of_nonneg_right hnl_le hW2_nn
    have h_l4_bd := mul_le_mul_of_nonneg_right h72b_le hlam4_nn
    linarith only [hlhs_le, h_sum_bd, h_w2_bd, h_l4_bd,
      show 72 * B ^ 2 * (torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
          torusVecL2Sq (errVec vLam v t) + torusVecL2Sq (vecTimeDeriv (errVec vLam v) t) +
          torusL2Sq (errTotalDensity nLam pLam n p t) +
          torusL2Sq (timeDeriv (errTotalDensity nLam pLam n p) t) +
          lam ^ 4 * (torusVecL2Sq (errVec ELam E t) +
            torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
            torusL2Sq (torusDiv (errVec ELam E t)) +
            torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t)))) =
        (72 * B ^ 2) * (torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
          torusVecL2Sq (errVec vLam v t) + torusVecL2Sq (vecTimeDeriv (errVec vLam v) t) +
          torusL2Sq (errTotalDensity nLam pLam n p t) +
          torusL2Sq (timeDeriv (errTotalDensity nLam pLam n p) t) +
          lam ^ 4 * (torusVecL2Sq (errVec ELam E t) +
            torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
            torusL2Sq (torusDiv (errVec ELam E t)) +
            torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t)))) by ring,
      show C1 * (torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
          torusVecL2Sq (errVec vLam v t) + torusVecL2Sq (vecTimeDeriv (errVec vLam v) t) +
          torusL2Sq (errTotalDensity nLam pLam n p t) +
          torusL2Sq (timeDeriv (errTotalDensity nLam pLam n p) t) +
          lam ^ 4 * (torusVecL2Sq (errVec ELam E t) +
            torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
            torusL2Sq (torusDiv (errVec ELam E t)) +
            torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t))) +
          (weightedNormSq lam (errTotalDensity nLam pLam n p)
            (errVec ELam E) (errVec vLam v) t) ^ 2 + lam ^ 4) =
        C1 * (torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
          torusVecL2Sq (errVec vLam v t) + torusVecL2Sq (vecTimeDeriv (errVec vLam v) t) +
          torusL2Sq (errTotalDensity nLam pLam n p t) +
          torusL2Sq (timeDeriv (errTotalDensity nLam pLam n p) t) +
          lam ^ 4 * (torusVecL2Sq (errVec ELam E t) +
            torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
            torusL2Sq (torusDiv (errVec ELam E t)) +
            torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t)))) +
        C1 * (weightedNormSq lam (errTotalDensity nLam pLam n p)
          (errVec ELam E) (errVec vLam v) t) ^ 2 + C1 * lam ^ 4 by ring]
  · refine ⟨1, zero_lt_one, fun {_ _ _ _ _ _ _ _} _ _ _ ht ↦
      False.elim (hT0 (le_trans ht.1 ht.2))⟩

end ZTimeDerivEstimate

end Papers.arxiv_0905_2893
