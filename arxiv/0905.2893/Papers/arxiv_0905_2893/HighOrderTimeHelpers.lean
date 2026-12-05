module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fucai Li, "Quasineutral limit of the electro-diffusion model arising in Electrohydrodynamics",
arXiv:0905.2893 (v1), https://arxiv.org/abs/0905.2893v1 (J. Differential Equations 246 (2009),
3620-3641). Original paper copyright (c) 2009 Fucai Li, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_0905_2893.EnergyHelpers

/-!
# High-Order Time-Derivative Energy Estimates for Density and Velocity

This module establishes the first two high-order time-derivative differential energy inequalities
for the reduced error system `(z̃^λ, Ẽ^λ, ṽ^λ)` on `[0, T] × UnitAddTorus (Fin 3)` (Section 2,
Lemma 2.6 of `arXiv:0905.2893v1`). Testing the time-differentiated total-density and momentum error
equations against `-Δ (∂_t z̃^λ)` and `-Δ (∂_t ṽ^λ)` yields the differential energy bounds
`err_zt_laplacian_deriv_le` (eq. (2.69)) and `err_vt_laplacian_deriv_le` (eq. (2.77)) with
constants independent of `λ` and `t`.

## Main declarations

* `Papers.arxiv_0905_2893.err_zt_laplacian_deriv_le`:
  differential energy inequality for `‖∇(∂_t z̃^λ)(t)‖²_{L²}` with coercivity
  `‖Δ(∂_t z̃^λ)(t)‖²_{L²}` (eq. (2.69)).
* `Papers.arxiv_0905_2893.err_vt_laplacian_deriv_le`:
  differential energy inequality for `‖∇(∂_t ṽ^λ)(t)‖²_{L²}` with coercivity
  `μ ‖Δ(∂_t ṽ^λ)(t)‖²_{L²}` (eq. (2.77)).

## Source correspondence

* `main.tex` (`arXiv:0905.2893v1`):
  * Eqs. (2.66)–(2.69): `Papers.arxiv_0905_2893.err_zt_laplacian_deriv_le`
  * Eqs. (2.74)–(2.77): `Papers.arxiv_0905_2893.err_vt_laplacian_deriv_le`

-/

public section

noncomputable section

open Filter MeasureTheory Set Topology TauCeti.UnitAddTorus
open scoped ContDiff Real

namespace Papers.arxiv_0905_2893

/-! ### 1. Pointwise-to-`L²`, Bilinear, Advection, and Nonlinear Helpers -/

section TimeHelpers

private lemma integrable_sq_smooth {f : UnitAddTorus (Fin 3) → ℝ} (hf : IsSmoothTorus f) :
    Integrable (fun x : UnitAddTorus (Fin 3) ↦ (f x) ^ 2) := by
  simpa only [sq] using integrable_of_isSmoothTorus (hf.mul hf)

private lemma torusL2Sq_le_sup_sq {f : UnitAddTorus (Fin 3) → ℝ} (hf : IsSmoothTorus f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    torusL2Sq f ≤ C ^ 2 * torusL2Sq (fun _ ↦ 1) := by
  simpa only [mul_one] using torusL2Sq_mul_le_sup_mul hf (isSmoothTorus_const 1) hC

private lemma torusL2Sq_add3_le {f g h : UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothTorus f) (hg : IsSmoothTorus g) (hh : IsSmoothTorus h) :
    torusL2Sq (fun x ↦ f x + g x + h x) ≤ 4 * torusL2Sq f + 4 * torusL2Sq g + 2 * torusL2Sq h := by
  linarith [torusL2Sq_add_le (hf.add hg) hh, torusL2Sq_add_le hf hg]

private lemma torusL2Sq_add4_le {f₁ f₂ f₃ f₄ : UnitAddTorus (Fin 3) → ℝ}
    (hf₁ : IsSmoothTorus f₁) (hf₂ : IsSmoothTorus f₂)
    (hf₃ : IsSmoothTorus f₃) (hf₄ : IsSmoothTorus f₄) :
    torusL2Sq (fun x ↦ f₁ x + f₂ x + f₃ x + f₄ x) ≤
      4 * torusL2Sq f₁ + 4 * torusL2Sq f₂ + 4 * torusL2Sq f₃ + 4 * torusL2Sq f₄ := by
  have heq : (fun x ↦ f₁ x + f₂ x + f₃ x + f₄ x) =
      fun x ↦ (f₁ x + f₂ x) + (f₃ x + f₄ x) := funext fun x ↦ by ring
  rw [heq]
  linarith [torusL2Sq_add_le (hf₁.add hf₂) (hf₃.add hf₄),
    torusL2Sq_add_le hf₁ hf₂, torusL2Sq_add_le hf₃ hf₄]

private lemma torusL2Sq_vecDot_le_three_sum {U V : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hU : IsSmoothTorusVec U) (hV : IsSmoothTorusVec V) :
    torusL2Sq (fun x ↦ vecDot (U x) (V x)) ≤
      3 * ∑ j : Fin 3, torusL2Sq (fun x ↦ U x j * V x j) := by
  have hU' := (isSmoothTorusVec_iff U).1 hU
  have hV' := (isSmoothTorusVec_iff V).1 hV
  have hint_j : ∀ j : Fin 3, Integrable (fun x ↦ (U x j * V x j) ^ 2) := fun j ↦
    integrable_sq_smooth ((hU' j).mul (hV' j))
  rw [torusL2Sq_def]
  calc ∫ x, (vecDot (U x) (V x)) ^ 2
      ≤ ∫ x, 3 * ∑ j : Fin 3, (U x j * V x j) ^ 2 :=
        integral_mono (integrable_sq_smooth (hU.vecDot hV))
          ((integrable_finsetSum Finset.univ fun j _ ↦ hint_j j).const_mul 3) fun x ↦ by
            simp only [vecDot_apply, Fin.sum_univ_three]
            nlinarith [sq_nonneg (U x 0 * V x 0 - U x 1 * V x 1),
              sq_nonneg (U x 0 * V x 0 - U x 2 * V x 2),
              sq_nonneg (U x 1 * V x 1 - U x 2 * V x 2)]
    _ = 3 * ∑ j : Fin 3, torusL2Sq (fun x ↦ U x j * V x j) := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
        simp only [torusL2Sq_def]

private lemma torusL2Sq_vecDot_le_sup_mul {U V : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hU : IsSmoothTorusVec U) (hV : IsSmoothTorusVec V) {C : ℝ} (hC : ∀ x j, |U x j| ≤ C) :
    torusL2Sq (fun x ↦ vecDot (U x) (V x)) ≤ 3 * C ^ 2 * torusVecL2Sq V := by
  have hU' := (isSmoothTorusVec_iff U).1 hU
  have hV' := (isSmoothTorusVec_iff V).1 hV
  calc torusL2Sq (fun x ↦ vecDot (U x) (V x))
      ≤ 3 * ∑ j : Fin 3, torusL2Sq (fun x ↦ U x j * V x j) :=
        torusL2Sq_vecDot_le_three_sum hU hV
    _ ≤ 3 * ∑ j : Fin 3, C ^ 2 * torusL2Sq (fun x ↦ V x j) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
          torusL2Sq_mul_le_sup_mul (hU' j) (hV' j) fun x ↦ hC x j) (by norm_num)
    _ = 3 * C ^ 2 * torusVecL2Sq V := by rw [← Finset.mul_sum, torusVecL2Sq_def]; ring

private lemma torusL2Sq_vecDot_comm_sup_mul {U V : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hU : IsSmoothTorusVec U) (hV : IsSmoothTorusVec V) {C : ℝ} (hC : ∀ x j, |V x j| ≤ C) :
    torusL2Sq (fun x ↦ vecDot (U x) (V x)) ≤ 3 * C ^ 2 * torusVecL2Sq U := by
  rw [show (fun x ↦ vecDot (U x) (V x)) = fun x ↦ vecDot (V x) (U x) from
    funext fun x ↦ vecDot_comm _ _]
  exact torusL2Sq_vecDot_le_sup_mul hV hU hC

private lemma torusL2Sq_vecDot_sobolevSup_le {U V : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hU : IsSmoothTorusVec U) (hV : IsSmoothTorusVec V) :
    torusL2Sq (fun x ↦ vecDot (U x) (V x)) ≤
      3 * sobolevSupConst * torusVecH2Sq U * torusVecL2Sq V := by
  have hU' := (isSmoothTorusVec_iff U).1 hU
  have hV' := (isSmoothTorusVec_iff V).1 hV
  have hsum : ∑ j : Fin 3, torusL2Sq (fun x ↦ U x j * V x j) ≤
      sobolevSupConst * torusVecH2Sq U * torusVecL2Sq V := by
    rw [torusVecH2Sq_def, torusVecL2Sq_def, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hnn : 0 ≤ sobolevSupConst * torusH2Sq (fun x ↦ U x j) :=
      mul_nonneg sobolevSupConst_pos.le (torusH2Sq_nonneg _)
    have hbd := torusL2Sq_mul_le_sup_mul (hU' j) (hV' j)
      (M := Real.sqrt (sobolevSupConst * torusH2Sq (fun x ↦ U x j))) fun x ↦ by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (sobolevSup_le (hU' j) x)
    rw [Real.sq_sqrt hnn] at hbd
    exact hbd.trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun i ↦ sobolevSupConst * torusH2Sq (fun x ↦ U x i))
        (fun i _ ↦ mul_nonneg sobolevSupConst_pos.le (torusH2Sq_nonneg _))
        (Finset.mem_univ j)) (torusL2Sq_nonneg _))
  linarith [torusL2Sq_vecDot_le_three_sum hU hV]

private lemma torusL2Sq_vecDot_sobolevProduct_le {U V : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hU : IsSmoothTorusVec U) (hV : IsSmoothTorusVec V) :
    torusL2Sq (fun x ↦ vecDot (U x) (V x)) ≤
      3 * sobolevProductConst * torusVecH1Sq U * torusVecH1Sq V := by
  have hU' := (isSmoothTorusVec_iff U).1 hU
  have hV' := (isSmoothTorusVec_iff V).1 hV
  have hsum : ∑ j : Fin 3, torusL2Sq (fun x ↦ U x j * V x j) ≤
      sobolevProductConst * torusVecH1Sq U * torusVecH1Sq V := by
    rw [torusVecH1Sq_def, torusVecH1Sq_def, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ (sobolevProduct_le (hU' j) (hV' j)).trans
      (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun i ↦ sobolevProductConst * torusH1Sq (fun x ↦ U x i))
          (fun i _ ↦ mul_nonneg sobolevProductConst_pos.le (torusH1Sq_nonneg _))
          (Finset.mem_univ j))
        (torusH1Sq_nonneg _))
  linarith [torusL2Sq_vecDot_le_three_sum hU hV]

private lemma finset_scalar_test_bound {n : ℕ} {g : Fin n → UnitAddTorus (Fin 3) → ℝ}
    {φ : UnitAddTorus (Fin 3) → ℝ} (hg : ∀ i, IsSmoothTorus (g i)) (hφ : IsSmoothTorus φ)
    {ε : ℝ} (hε : 0 < ε) :
    2 * (∫ x : UnitAddTorus (Fin 3), ∑ i : Fin n, g i x * φ x) ≤
      (2 * n) * ε * torusL2Sq φ + (1 / (2 * ε)) * ∑ i : Fin n, torusL2Sq (g i) := by
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_of_isSmoothTorus ((hg i).mul hφ)]
  calc 2 * ∑ i : Fin n, ∫ x, g i x * φ x
      ≤ ∑ i : Fin n, (2 * ε * torusL2Sq φ + (1 / (2 * ε)) * torusL2Sq (g i)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hcs := integral_mul_le_eps_add hφ (hg i) hε
        have hcomm : (∫ x, g i x * φ x) = ∫ x, φ x * g i x :=
          integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
        have habs := le_abs_self (∫ x, φ x * g i x)
        have hdiv : 2 * (1 / (4 * ε) * torusL2Sq (g i)) = 1 / (2 * ε) * torusL2Sq (g i) := by ring
        linarith
    _ = (2 * n) * ε * torusL2Sq φ + (1 / (2 * ε)) * ∑ i : Fin n, torusL2Sq (g i) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Finset.mul_sum, nsmul_eq_mul]; ring

private lemma finset_vec_test_bound {n : ℕ} {F : Fin n → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    {Ψ : UnitAddTorus (Fin 3) → Fin 3 → ℝ} (hF : ∀ i, IsSmoothTorusVec (F i))
    (hΨ : IsSmoothTorusVec Ψ) {ε : ℝ} (hε : 0 < ε) :
    2 * (∫ x : UnitAddTorus (Fin 3), ∑ i : Fin n, vecDot (F i x) (Ψ x)) ≤
      (2 * n) * ε * torusVecL2Sq Ψ + (1 / (2 * ε)) * ∑ i : Fin n, torusVecL2Sq (F i) := by
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_of_isSmoothTorus ((hF i).vecDot hΨ)]
  calc 2 * ∑ i : Fin n, ∫ x, vecDot (F i x) (Ψ x)
      ≤ ∑ i : Fin n, (2 * ε * torusVecL2Sq Ψ + (1 / (2 * ε)) * torusVecL2Sq (F i)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hcs := integral_vecDot_le_eps_add hΨ (hF i) hε
        have hcomm : (∫ x, vecDot (F i x) (Ψ x)) = ∫ x, vecDot (Ψ x) (F i x) :=
          integral_congr_ae (Eventually.of_forall fun x ↦ vecDot_comm _ _)
        have habs := le_abs_self (∫ x, vecDot (Ψ x) (F i x))
        have hdiv : 2 * (1 / (4 * ε) * torusVecL2Sq (F i)) = 1 / (2 * ε) * torusVecL2Sq (F i) := by
          ring
        linarith
    _ = (2 * n) * ε * torusVecL2Sq Ψ + (1 / (2 * ε)) * ∑ i : Fin n, torusVecL2Sq (F i) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Finset.mul_sum, nsmul_eq_mul]; ring

private lemma torusVecL2Sq_advect_bounded_left {u v : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hu : IsSmoothTorusVec u) (hv : IsSmoothTorusVec v) {M : ℝ} (hM : ∀ x j, |u x j| ≤ M) :
    torusVecL2Sq (torusAdvect u v) ≤
      3 * M ^ 2 * ∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ v x k)) := by
  have hv' := (isSmoothTorusVec_iff v).1 hv
  rw [torusVecL2Sq_def]
  calc ∑ k : Fin 3, torusL2Sq (fun x ↦ torusAdvect u v x k)
      ≤ ∑ k : Fin 3, 3 * M ^ 2 * torusVecL2Sq (torusGrad (fun x ↦ v x k)) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hdot : (fun x ↦ torusAdvect u v x k) =
            fun x ↦ vecDot (u x) (torusGrad (fun y ↦ v y k) x) :=
          funext fun x ↦ by simp only [torusAdvect_apply, vecDot_apply, torusGrad_apply]
        rw [hdot]
        exact torusL2Sq_vecDot_le_sup_mul hu (hv' k).torusGrad hM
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
        have hdot : (fun x ↦ torusAdvect u v x k) =
            fun x ↦ vecDot (u x) (torusGrad (fun y ↦ v y k) x) :=
          funext fun x ↦ by simp only [torusAdvect_apply, vecDot_apply, torusGrad_apply]
        rw [hdot]
        exact torusL2Sq_vecDot_comm_sup_mul hu (hv' k).torusGrad (fun x j ↦ hM x j k)
    _ = 9 * M ^ 2 * torusVecL2Sq u := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num; ring

private lemma nonlin_div_z_v_timeDeriv_le {lam : ℝ} {z : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {ETil vTil : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ} {t : ℝ}
    (hz_t : IsSmoothTorus (z t)) (hzt_t : IsSmoothTorus (timeDeriv z t))
    (hv_t : IsSmoothTorusVec (vTil t)) (hvt_t : IsSmoothTorusVec (vecTimeDeriv vTil t))
    (hdiv_v : ∀ x, torusDiv (vTil t) x = 0)
    (hdiv_vt : ∀ x, torusDiv (vecTimeDeriv vTil t) x = 0) :
    torusL2Sq (fun x ↦ torusDiv (fun y j ↦
        timeDeriv z t y * vTil t y j + z t y * vecTimeDeriv vTil t y j) x) ≤
      6 * (sobolevSupConst + sobolevProductConst) * (weightedNormSq lam z ETil vTil t) ^ 2 := by
  let W := weightedNormSq lam z ETil vTil t
  have hW_nn : 0 ≤ W := weightedNormSq_nonneg lam z ETil vTil t
  have heq : (fun x ↦ torusDiv (fun y j ↦
        timeDeriv z t y * vTil t y j + z t y * vecTimeDeriv vTil t y j) x) =
      fun x ↦ vecDot (vTil t x) (torusGrad (timeDeriv z t) x) +
        vecDot (torusGrad (z t) x) (vecTimeDeriv vTil t x) := funext fun x ↦ by
    rw [torusDiv_add (hv_t.scalar_mul hzt_t) (hvt_t.scalar_mul hz_t) x,
      torusDiv_scalar_mul hzt_t hv_t x, torusDiv_scalar_mul hz_t hvt_t x,
      hdiv_v x, hdiv_vt x, vecDot_comm (torusGrad (timeDeriv z t) x) (vTil t x)]
    ring
  rw [heq]
  have ha := torusL2Sq_add_le (hv_t.vecDot hzt_t.torusGrad) (hz_t.torusGrad.vecDot hvt_t)
  have hb1 : torusL2Sq (fun x ↦ vecDot (vTil t x) (torusGrad (timeDeriv z t) x)) ≤
      3 * sobolevSupConst * W ^ 2 := by
    have hv_W : torusVecH2Sq (vTil t) ≤ W := torusVecH2Sq_v_le_weightedNormSq
    have hgz_W : torusVecL2Sq (torusGrad (timeDeriv z t)) ≤ W :=
      (torusVecL2Sq_grad_le_torusH1Sq (timeDeriv z t)).trans torusH1Sq_zt_le_weightedNormSq
    have h1 := torusL2Sq_vecDot_sobolevSup_le hv_t hzt_t.torusGrad
    have h2 : 3 * sobolevSupConst * torusVecH2Sq (vTil t) *
        torusVecL2Sq (torusGrad (timeDeriv z t)) ≤ 3 * sobolevSupConst * W * W :=
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hv_W (mul_nonneg (by norm_num) sobolevSupConst_pos.le))
        (torusVecL2Sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hgz_W
          (mul_nonneg (mul_nonneg (by norm_num) sobolevSupConst_pos.le) hW_nn))
    linarith
  have hb2 : torusL2Sq (fun x ↦ vecDot (torusGrad (z t) x) (vecTimeDeriv vTil t x)) ≤
      3 * sobolevProductConst * W ^ 2 := by
    have hgz_W : torusVecH1Sq (torusGrad (z t)) ≤ W := torusVecH1Sq_grad_z_le_weightedNormSq
    have hvt_W : torusVecH1Sq (vecTimeDeriv vTil t) ≤ W := torusVecH1Sq_vt_le_weightedNormSq
    have h1 := torusL2Sq_vecDot_sobolevProduct_le hz_t.torusGrad hvt_t
    have h2 : 3 * sobolevProductConst * torusVecH1Sq (torusGrad (z t)) *
        torusVecH1Sq (vecTimeDeriv vTil t) ≤ 3 * sobolevProductConst * W * W :=
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hgz_W (mul_nonneg (by norm_num) sobolevProductConst_pos.le))
        (torusVecH1Sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hvt_W
          (mul_nonneg (mul_nonneg (by norm_num) sobolevProductConst_pos.le) hW_nn))
    linarith
  linarith

private lemma nonlin_div_divE_divE_timeDeriv_le {lam : ℝ} {z : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {ETil vTil : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ} {t : ℝ}
    (hET_t : IsSmoothTorusVec (ETil t)) (hETt_t : IsSmoothTorusVec (vecTimeDeriv ETil t)) :
    lam ^ 4 * torusL2Sq (fun x ↦ torusDiv (fun y j ↦
        vecTimeDeriv ETil t y j * torusDiv (ETil t) y +
          ETil t y j * torusDiv (vecTimeDeriv ETil t) y) x) ≤
      (48 * sobolevProductConst + 36 * sobolevSupConst) *
        lam ^ 2 * weightedNormSq lam z ETil vTil t *
        (torusVecH2Sq (vecTimeDeriv ETil t) +
          torusH1Sq (torusDiv (vecTimeDeriv ETil t)) +
          torusVecL2Sq (torusGrad (torusDiv (vecTimeDeriv ETil t)))) := by
  let W := weightedNormSq lam z ETil vTil t
  let ET := ETil t
  let ETt := vecTimeDeriv ETil t
  let dET := torusDiv ET
  let dETt := torusDiv ETt
  have hW_nn : 0 ≤ W := weightedNormSq_nonneg lam z ETil vTil t
  have hlam2 : 0 ≤ lam ^ 2 := sq_nonneg lam
  have hlam4 : 0 ≤ lam ^ 4 := by
    have h4 : lam ^ 4 = (lam ^ 2) ^ 2 := by ring
    rw [h4]; exact sq_nonneg _
  have heq : (fun x ↦ torusDiv (fun y j ↦ ETt y j * dET y + ET y j * dETt y) x) =
      fun x ↦ 2 * (dET x * dETt x) +
        vecDot (ETt x) (torusGrad dET x) + vecDot (ET x) (torusGrad dETt x) := funext fun x ↦ by
    dsimp only [ET, ETt, dET, dETt]
    have hcomm : (fun y j ↦ vecTimeDeriv ETil t y j * torusDiv (ETil t) y +
          ETil t y j * torusDiv (vecTimeDeriv ETil t) y) =
        fun y j ↦ torusDiv (ETil t) y * vecTimeDeriv ETil t y j +
          torusDiv (vecTimeDeriv ETil t) y * ETil t y j :=
      funext fun y ↦ funext fun j ↦ by ring
    rw [hcomm, torusDiv_add (hETt_t.scalar_mul hET_t.torusDiv) (hET_t.scalar_mul hETt_t.torusDiv) x,
      torusDiv_scalar_mul hET_t.torusDiv hETt_t x,
      torusDiv_scalar_mul hETt_t.torusDiv hET_t x,
      vecDot_comm (torusGrad (torusDiv (ETil t)) x) (vecTimeDeriv ETil t x),
      vecDot_comm (torusGrad (torusDiv (vecTimeDeriv ETil t)) x) (ETil t x)]
    ring
  rw [heq]
  have ha := torusL2Sq_add3_le ((hET_t.torusDiv.mul hETt_t.torusDiv).smul 2)
    (hETt_t.vecDot hET_t.torusDiv.torusGrad) (hET_t.vecDot hETt_t.torusDiv.torusGrad)
  have hdET_W : lam ^ 2 * torusH1Sq dET ≤ 3 * W :=
    lam_sq_torusH1Sq_divE_le_three_weightedNormSq hET_t
  have hgdET_W : lam ^ 2 * torusVecL2Sq (torusGrad dET) ≤ 3 * W :=
    (mul_le_mul_of_nonneg_left (torusVecL2Sq_grad_le_torusH1Sq dET) hlam2).trans hdET_W
  have hET_W : lam ^ 2 * torusVecH2Sq ET ≤ W := lam_sq_torusVecH2Sq_E_le_weightedNormSq
  have hb1 : 4 * lam ^ 4 * torusL2Sq (fun x ↦ 2 * (dET x * dETt x)) ≤
      48 * sobolevProductConst * lam ^ 2 * W * torusH1Sq dETt := by
    rw [torusL2Sq_const_mul 2 _]
    have h1 := mul_le_mul_of_nonneg_left (sobolevProduct_le hET_t.torusDiv hETt_t.torusDiv)
      (mul_nonneg (show (0 : ℝ) ≤ 16 by norm_num) hlam4)
    have h2 : 16 * sobolevProductConst * lam ^ 2 * (lam ^ 2 * torusH1Sq dET) * torusH1Sq dETt ≤
        16 * sobolevProductConst * lam ^ 2 * (3 * W) * torusH1Sq dETt :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdET_W
        (mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 16 by norm_num) sobolevProductConst_pos.le) hlam2))
        (torusH1Sq_nonneg dETt)
    linarith only [h1, h2,
      show 4 * lam ^ 4 * (2 ^ 2 * torusL2Sq (fun x ↦ dET x * dETt x)) =
        16 * lam ^ 4 * torusL2Sq (fun x ↦ dET x * dETt x) by ring,
      show 16 * lam ^ 4 * (sobolevProductConst * torusH1Sq dET * torusH1Sq dETt) =
        16 * sobolevProductConst * lam ^ 2 * (lam ^ 2 * torusH1Sq dET) * torusH1Sq dETt by ring,
      show 16 * sobolevProductConst * lam ^ 2 * (3 * W) * torusH1Sq dETt =
        48 * sobolevProductConst * lam ^ 2 * W * torusH1Sq dETt by ring]
  have hb2 : 4 * lam ^ 4 * torusL2Sq (fun x ↦ vecDot (ETt x) (torusGrad dET x)) ≤
      36 * sobolevSupConst * lam ^ 2 * W * torusVecH2Sq ETt := by
    have h1 := mul_le_mul_of_nonneg_left
      (torusL2Sq_vecDot_sobolevSup_le hETt_t hET_t.torusDiv.torusGrad)
      (mul_nonneg (show (0 : ℝ) ≤ 4 by norm_num) hlam4)
    have h2 : 12 * sobolevSupConst * lam ^ 2 * (lam ^ 2 * torusVecL2Sq (torusGrad dET)) *
        torusVecH2Sq ETt ≤ 12 * sobolevSupConst * lam ^ 2 * (3 * W) * torusVecH2Sq ETt :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgdET_W
        (mul_nonneg (mul_nonneg (by norm_num) sobolevSupConst_pos.le) hlam2))
        (torusVecH2Sq_nonneg ETt)
    linarith only [h1, h2,
      show 4 * lam ^ 4 * (3 * sobolevSupConst * torusVecH2Sq ETt * torusVecL2Sq (torusGrad dET)) =
        12 * sobolevSupConst * lam ^ 2 * (lam ^ 2 * torusVecL2Sq (torusGrad dET)) *
          torusVecH2Sq ETt by ring,
      show 12 * sobolevSupConst * lam ^ 2 * (3 * W) * torusVecH2Sq ETt =
        36 * sobolevSupConst * lam ^ 2 * W * torusVecH2Sq ETt by ring]
  have hb3 : 2 * lam ^ 4 * torusL2Sq (fun x ↦ vecDot (ET x) (torusGrad dETt x)) ≤
      6 * sobolevSupConst * lam ^ 2 * W * torusVecL2Sq (torusGrad dETt) := by
    have h1 := mul_le_mul_of_nonneg_left
      (torusL2Sq_vecDot_sobolevSup_le hET_t hETt_t.torusDiv.torusGrad)
      (mul_nonneg zero_le_two hlam4)
    have h2 : 6 * sobolevSupConst * lam ^ 2 * (lam ^ 2 * torusVecH2Sq ET) *
        torusVecL2Sq (torusGrad dETt) ≤
        6 * sobolevSupConst * lam ^ 2 * W * torusVecL2Sq (torusGrad dETt) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hET_W
        (mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 6 by norm_num) sobolevSupConst_pos.le) hlam2))
        (torusVecL2Sq_nonneg (torusGrad dETt))
    linarith only [h1, h2,
      show 2 * lam ^ 4 * (3 * sobolevSupConst * torusVecH2Sq ET * torusVecL2Sq (torusGrad dETt)) =
        6 * sobolevSupConst * lam ^ 2 * (lam ^ 2 * torusVecH2Sq ET) *
          torusVecL2Sq (torusGrad dETt) by ring]
  have hmul4 := mul_le_mul_of_nonneg_left ha hlam4
  have hsp := sobolevProductConst_pos.le; have hss := sobolevSupConst_pos.le
  have h1_nn : 0 ≤ torusVecH2Sq ETt := torusVecH2Sq_nonneg _
  have h2_nn : 0 ≤ torusH1Sq dETt := torusH1Sq_nonneg _
  have h3_nn : 0 ≤ torusVecL2Sq (torusGrad dETt) := torusVecL2Sq_nonneg _
  have hrest1 : 0 ≤ 48 * sobolevProductConst * lam ^ 2 * W * torusVecH2Sq ETt := by positivity
  have hrest2 : 0 ≤ 36 * sobolevSupConst * lam ^ 2 * W * torusH1Sq dETt := by positivity
  have hrest3 : 0 ≤ (48 * sobolevProductConst + 30 * sobolevSupConst) * lam ^ 2 * W *
      torusVecL2Sq (torusGrad dETt) := by positivity
  linarith

private lemma nonlin_advect_v_v_timeDeriv_le {lam : ℝ} {z : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {ETil vTil : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ} {t : ℝ}
    (hv_t : IsSmoothTorusVec (vTil t)) (hvt_t : IsSmoothTorusVec (vecTimeDeriv vTil t)) :
    torusVecL2Sq (fun x k ↦
        torusAdvect (vecTimeDeriv vTil t) (vTil t) x k +
          torusAdvect (vTil t) (vecTimeDeriv vTil t) x k) ≤
      6 * (sobolevProductConst + sobolevSupConst) * (weightedNormSq lam z ETil vTil t) ^ 2 := by
  let W := weightedNormSq lam z ETil vTil t
  have hW_nn : 0 ≤ W := weightedNormSq_nonneg lam z ETil vTil t
  have ha := torusVecL2Sq_add_le (hvt_t.torusAdvect hv_t) (hv_t.torusAdvect hvt_t)
  have hvt_W : torusVecH1Sq (vecTimeDeriv vTil t) ≤ W := torusVecH1Sq_vt_le_weightedNormSq
  have hgv_W : ∑ k : Fin 3, torusVecH1Sq (torusGrad (fun x ↦ vTil t x k)) ≤ W :=
    sum_torusVecH1Sq_grad_v_le_weightedNormSq
  have hv_W : torusVecH2Sq (vTil t) ≤ W := torusVecH2Sq_v_le_weightedNormSq
  have hgvt_W : ∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv vTil t x k)) ≤ W := by
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦
      torusVecL2Sq_grad_le_torusH1Sq (fun x ↦ vecTimeDeriv vTil t x k)
    rw [← torusVecH1Sq_def] at hsum
    exact hsum.trans hvt_W
  have hb1 : torusVecL2Sq (torusAdvect (vecTimeDeriv vTil t) (vTil t)) ≤
      3 * sobolevProductConst * W ^ 2 := by
    have h1 := sobolevProduct_advect_le hvt_t hv_t
    have h2 : 3 * sobolevProductConst * torusVecH1Sq (vecTimeDeriv vTil t) *
        (∑ k : Fin 3, torusVecH1Sq (torusGrad (fun x ↦ vTil t x k))) ≤
        3 * sobolevProductConst * W * W :=
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hvt_W (mul_nonneg (by norm_num) sobolevProductConst_pos.le))
        (Finset.sum_nonneg fun _ _ ↦ torusVecH1Sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hgv_W
          (mul_nonneg (mul_nonneg (by norm_num) sobolevProductConst_pos.le) hW_nn))
    linarith
  have hb2 : torusVecL2Sq (torusAdvect (vTil t) (vecTimeDeriv vTil t)) ≤
      3 * sobolevSupConst * W ^ 2 := by
    have h1 := sobolevSup_advect_le hv_t hvt_t
    have h2 : 3 * sobolevSupConst * torusVecH2Sq (vTil t) *
        (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv vTil t x k))) ≤
        3 * sobolevSupConst * W * W :=
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hv_W (mul_nonneg (by norm_num) sobolevSupConst_pos.le))
        (Finset.sum_nonneg fun _ _ ↦ torusVecL2Sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hgvt_W
          (mul_nonneg (mul_nonneg (by norm_num) sobolevSupConst_pos.le) hW_nn))
    linarith
  linarith

private structure LocalTimeBgBounds (D : UnitAddTorus (Fin 3) → ℝ)
    (n p : ℝ → UnitAddTorus (Fin 3) → ℝ)
    (E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ) (T : ℝ) where
  B : ℝ
  hB : 1 ≤ B
  hD : ∀ x, |D x| ≤ B
  hgradD : ∀ x j, |torusGrad D x j| ≤ B
  hgradZ : ∀ t ∈ Set.Icc 0 T, ∀ x j, |torusGrad (totalDensity n p t) x j| ≤ B
  hgradZt : ∀ t ∈ Set.Icc 0 T, ∀ x j, |torusGrad (timeDeriv (totalDensity n p) t) x j| ≤ B
  hE : ∀ t ∈ Set.Icc 0 T, ∀ x j, |E t x j| ≤ B
  hdE : ∀ t ∈ Set.Icc 0 T, ∀ x, |torusDiv (E t) x| ≤ B
  hgraddE : ∀ t ∈ Set.Icc 0 T, ∀ x j, |torusGrad (torusDiv (E t)) x j| ≤ B
  hEt : ∀ t ∈ Set.Icc 0 T, ∀ x j, |vecTimeDeriv E t x j| ≤ B
  hdEt : ∀ t ∈ Set.Icc 0 T, ∀ x, |torusDiv (vecTimeDeriv E t) x| ≤ B
  hgraddEt : ∀ t ∈ Set.Icc 0 T, ∀ x j, |torusGrad (torusDiv (vecTimeDeriv E t)) x j| ≤ B
  hv : ∀ t ∈ Set.Icc 0 T, ∀ x j, |v t x j| ≤ B
  hgradv : ∀ t ∈ Set.Icc 0 T, ∀ x j k, |torusGrad (fun y ↦ v t y k) x j| ≤ B
  hvt : ∀ t ∈ Set.Icc 0 T, ∀ x j, |vecTimeDeriv v t x j| ≤ B
  hgradvt : ∀ t ∈ Set.Icc 0 T, ∀ x j k, |torusGrad (fun y ↦ vecTimeDeriv v t y k) x j| ≤ B

private lemma get_localTimeBgBounds {μ : ℝ} {D : UnitAddTorus (Fin 3) → ℝ} {T₀ : WithTop ℝ}
    {n p Φ press : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    {T : ℝ} (hT0 : 0 ≤ T) (hT : (T : WithTop ℝ) < T₀) :
    Nonempty (LocalTimeBgBounds D n p E v T) := by
  have hDm := isSmoothOnTimeTorus_of_spatial T₀ hLim.smooth_D
  have hZ := hLim.smooth_n.totalDensity hLim.smooth_p
  have exists_mat : ∀ {U : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ},
      IsSmoothVecOnTimeTorus T₀ U →
      ∃ M : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ x j k, |torusGrad (fun y ↦ U t y k) x j| ≤ M := by
    intro U hU
    have hc := (isSmoothVecOnTimeTorus_iff T₀ U).1 hU
    obtain ⟨m0, _, hm0⟩ := exists_uniform_vec_bound_on_Icc hT0 hT (hc 0).torusGrad
    obtain ⟨m1, _, hm1⟩ := exists_uniform_vec_bound_on_Icc hT0 hT (hc 1).torusGrad
    obtain ⟨m2, _, hm2⟩ := exists_uniform_vec_bound_on_Icc hT0 hT (hc 2).torusGrad
    refine ⟨max m0 (max m1 m2), fun t ht x j k ↦ ?_⟩
    fin_cases k
    · exact (hm0 t ht x j).trans (le_max_left _ _)
    · exact (hm1 t ht x j).trans ((le_max_left _ _).trans (le_max_right m0 _))
    · exact (hm2 t ht x j).trans ((le_max_right m1 m2).trans (le_max_right m0 _))
  obtain ⟨M1, _, h1⟩ := exists_uniform_bound_on_Icc hT0 hT hDm
  obtain ⟨M2, _, h2⟩ := exists_uniform_vec_bound_on_Icc hT0 hT hDm.torusGrad
  obtain ⟨M3, _, h3⟩ := exists_uniform_vec_bound_on_Icc hT0 hT hZ.torusGrad
  obtain ⟨M4, _, h4⟩ := exists_uniform_vec_bound_on_Icc hT0 hT hZ.timeDeriv.torusGrad
  obtain ⟨M5, _, h5⟩ := exists_uniform_vec_bound_on_Icc hT0 hT hLim.smooth_E
  obtain ⟨M6, _, h6⟩ := exists_uniform_bound_on_Icc hT0 hT hLim.smooth_E.torusDiv
  obtain ⟨M7, _, h7⟩ := exists_uniform_vec_bound_on_Icc hT0 hT hLim.smooth_E.torusDiv.torusGrad
  obtain ⟨M8, _, h8⟩ := exists_uniform_vec_bound_on_Icc hT0 hT hLim.smooth_E.vecTimeDeriv
  obtain ⟨M9, _, h9⟩ := exists_uniform_bound_on_Icc hT0 hT hLim.smooth_E.vecTimeDeriv.torusDiv
  obtain ⟨M10, _, h10⟩ := exists_uniform_vec_bound_on_Icc hT0 hT
    hLim.smooth_E.vecTimeDeriv.torusDiv.torusGrad
  obtain ⟨M11, _, h11⟩ := exists_uniform_vec_bound_on_Icc hT0 hT hLim.smooth_v
  obtain ⟨M12, h12⟩ := exists_mat hLim.smooth_v
  obtain ⟨M13, _, h13⟩ := exists_uniform_vec_bound_on_Icc hT0 hT hLim.smooth_v.vecTimeDeriv
  obtain ⟨M14, h14⟩ := exists_mat hLim.smooth_v.vecTimeDeriv
  let B1 := max (max M1 M2) (max M3 M4)
  let B2 := max (max M5 M6) (max M7 M8)
  let B3 := max (max M9 M10) (max M11 M13)
  let B := max 1 (max (max B1 B2) (max B3 (max M12 M14)))
  have hB1 : B1 ≤ B :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right 1 _)
  have hB2 : B2 ≤ B :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right 1 _)
  have hB3 : B3 ≤ B :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right 1 _)
  have hB4 : max M12 M14 ≤ B :=
    le_trans (le_max_right B3 (max M12 M14))
      ((le_max_right (max B1 B2) (max B3 (max M12 M14))).trans
        (le_max_right 1 (max (max B1 B2) (max B3 (max M12 M14)))))
  have ht0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT0⟩
  exact ⟨⟨B, le_max_left _ _,
    fun x ↦ (h1 0 ht0 x).trans ((le_max_left M1 M2).trans ((le_max_left _ _).trans hB1)),
    fun x j ↦ (h2 0 ht0 x j).trans ((le_max_right M1 M2).trans ((le_max_left _ _).trans hB1)),
    fun t ht x j ↦ (h3 t ht x j).trans ((le_max_left M3 M4).trans ((le_max_right _ _).trans hB1)),
    fun t ht x j ↦ (h4 t ht x j).trans ((le_max_right M3 M4).trans ((le_max_right _ _).trans hB1)),
    fun t ht x j ↦ (h5 t ht x j).trans ((le_max_left M5 M6).trans ((le_max_left _ _).trans hB2)),
    fun t ht x ↦ (h6 t ht x).trans ((le_max_right M5 M6).trans ((le_max_left _ _).trans hB2)),
    fun t ht x j ↦ (h7 t ht x j).trans ((le_max_left M7 M8).trans ((le_max_right _ _).trans hB2)),
    fun t ht x j ↦ (h8 t ht x j).trans ((le_max_right M7 M8).trans ((le_max_right _ _).trans hB2)),
    fun t ht x ↦ (h9 t ht x).trans ((le_max_left M9 M10).trans ((le_max_left _ _).trans hB3)),
    fun t ht x j ↦ (h10 t ht x j).trans ((le_max_right M9 M10).trans ((le_max_left _ _).trans hB3)),
    fun t ht x j ↦
      (h11 t ht x j).trans ((le_max_left M11 M13).trans ((le_max_right _ _).trans hB3)),
    fun t ht x j k ↦ (h12 t ht x j k).trans ((le_max_left _ _).trans hB4),
    fun t ht x j ↦
      (h13 t ht x j).trans ((le_max_right M11 M13).trans ((le_max_right _ _).trans hB3)),
    fun t ht x j k ↦ (h14 t ht x j k).trans ((le_max_right _ _).trans hB4)⟩⟩

end TimeHelpers

/-! ### 2. High-Order Time-Derivative Inequalities for `∂_t z̃^λ` and `∂_t ṽ^λ` -/

section HighOrderTimeDifferentialInequalities

private lemma timeDeriv_eq_zero_on_timeInterval {TMax : WithTop ℝ}
    {f : ℝ → UnitAddTorus (Fin 3) → ℝ} (hf : IsSmoothOnTimeTorus TMax f)
    (hzero : ∀ {s : ℝ}, s ∈ timeInterval TMax → ∀ x, f s x = 0)
    {t : ℝ} (ht : t ∈ timeInterval TMax) (x : UnitAddTorus (Fin 3)) :
    timeDeriv f t x = 0 := by
  have hd1 := hasDerivWithinAt_timeDeriv hf ht x
  have hsub : timeInterval TMax ⊆ Set.Ici (0 : ℝ) := fun s hs ↦ (mem_timeInterval_iff.1 hs).1
  have hd_ti : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) (timeDeriv f t x) (timeInterval TMax) t :=
    (hd1.mono hsub).congr (fun s hs ↦ (hzero hs x).symm) (hzero ht x).symm
  have hd0_ti : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (timeInterval TMax) t :=
    (hasDerivWithinAt_const t (Set.Ici 0) 0).mono hsub
  have hud : UniqueDiffWithinAt ℝ (timeInterval TMax) t := by
    cases TMax with
    | top =>
      have hti : timeInterval ⊤ = Set.Ici (0 : ℝ) := by ext s; simp [mem_timeInterval_iff]
      rw [hti] at ht ⊢; exact uniqueDiffOn_Ici 0 t ht
    | coe b =>
      have hti : timeInterval (b : WithTop ℝ) = Set.Ico (0 : ℝ) b := by
        ext s; simp [mem_timeInterval_iff]
      rw [hti] at ht ⊢; exact uniqueDiffOn_Ico 0 b t ht
  exact (hd_ti.derivWithin hud).symm.trans (hd0_ti.derivWithin hud)

/-- High-order time-derivative differential energy inequality for `‖∇(∂_t z̃^λ)(t)‖²_{L²}` with
coercivity `‖Δ(∂_t z̃^λ)(t)‖²_{L²}` and constant `K > 0` independent of `λ` and `t`
(eq. (2.69)). -/
theorem err_zt_laplacian_deriv_le
    {μ : ℝ} {D : UnitAddTorus (Fin 3) → ℝ} {T₀ : WithTop ℝ}
    {n p Φ press : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    {T : ℝ}
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    (hT0 : 0 ≤ T) (hT_lim : (T : WithTop ℝ) < T₀) :
    ∃ K > 0,
      ∀ {lam : ℝ} {TStar : WithTop ℝ}
        {nLam pLam ΦLam pressLam : ℝ → UnitAddTorus (Fin 3) → ℝ}
        {ELam vLam : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ},
        IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam →
        (T : WithTop ℝ) < min T₀ TStar →
        ∀ t ∈ Set.Icc 0 T,
          2 * (∫ x : UnitAddTorus (Fin 3),
              timeDeriv (timeDeriv (errTotalDensity nLam pLam n p)) t x *
                (-torusLaplacian (timeDeriv (errTotalDensity nLam pLam n p) t) x)) +
            torusL2Sq (torusLaplacian (timeDeriv (errTotalDensity nLam pLam n p) t)) ≤
          K * (torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
            torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t))) +
          K * (torusVecL2Sq (torusGrad (errTotalDensity nLam pLam n p t)) +
            torusVecL2Sq (torusGrad (timeDeriv (errTotalDensity nLam pLam n p) t)) +
            torusVecL2Sq (errVec vLam v t) +
            torusVecL2Sq (vecTimeDeriv (errVec vLam v) t)) +
          K * lam ^ 4 * (torusVecL2Sq (errVec ELam E t) +
            torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
            torusL2Sq (torusDiv (errVec ELam E t)) +
            torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t)) +
            torusVecL2Sq (torusGrad (torusDiv (errVec ELam E t))) +
            torusVecL2Sq (torusGrad (torusDiv (vecTimeDeriv (errVec ELam E) t)))) +
          K * (weightedNormSq lam (errTotalDensity nLam pLam n p)
            (errVec ELam E) (errVec vLam v) t) ^ 2 +
          K * lam ^ 2 * weightedNormSq lam (errTotalDensity nLam pLam n p)
            (errVec ELam E) (errVec vLam v) t *
            (torusVecH2Sq (vecTimeDeriv (errVec ELam E) t) +
              torusH1Sq (torusDiv (vecTimeDeriv (errVec ELam E) t)) +
              torusVecL2Sq (torusGrad (torusDiv (vecTimeDeriv (errVec ELam E) t)))) +
          K * lam ^ 4 := by
  obtain ⟨bg⟩ := get_localTimeBgBounds hLim hT0 hT_lim
  let B := bg.B
  have hB_nn : 0 ≤ B := le_trans zero_le_one bg.hB
  let hD_b := bg.hD; let hgradD_b := bg.hgradD
  let hgradZ_b := bg.hgradZ; let hgradZt_b := bg.hgradZt
  let hE_b := bg.hE; let hdivE_b := bg.hdE; let hgraddE_b := bg.hgraddE
  let hEt_b := bg.hEt; let hdivEt_b := bg.hdEt; let hgraddEt_b := bg.hgraddEt
  let hv_b := bg.hv; let hvt_b := bg.hvt; let C1 := torusL2Sq (fun _ ↦ 1)
  let K := 7 * (32 * B ^ 2 + 64 * B ^ 4 * C1 +
    48 * sobolevProductConst + 36 * sobolevSupConst) + 1
  have hK_pos : 0 < K := by
    have : 0 ≤ C1 := torusL2Sq_nonneg _; have := sobolevProductConst_pos
    have := sobolevSupConst_pos; dsimp only [K]; positivity
  refine ⟨K, hK_pos, ?_⟩
  intro lam TStar nLam pLam ΦLam pressLam ELam vLam hSol hT t ht
  have ht_min : t ∈ timeInterval (min T₀ TStar) := Icc_subset_timeInterval hT ht
  obtain ⟨ht0, _⟩ := mem_timeInterval_min_iff.1 ht_min
  let zTil := errTotalDensity nLam pLam n p; let ETil := errVec ELam E
  let vTil := errVec vLam v; let Z := totalDensity n p
  have hz_sm := isSmoothOnTimeTorus_errTotalDensity hSol.smooth_nLam hSol.smooth_pLam
    hLim.smooth_n hLim.smooth_p
  have hET_sm := isSmoothVecOnTimeTorus_errVec hSol.smooth_ELam hLim.smooth_E
  have hvT_sm := isSmoothVecOnTimeTorus_errVec hSol.smooth_vLam hLim.smooth_v
  have hEm := hLim.smooth_E.mono (min_le_left T₀ TStar)
  have hvm := hLim.smooth_v.mono (min_le_left T₀ TStar)
  have hZm := (hLim.smooth_n.totalDensity hLim.smooth_p).mono (min_le_left T₀ TStar)
  have hz_t := hz_sm.at_time ht_min; have hzt_t := hz_sm.timeDeriv.at_time ht_min
  have hET_t := hET_sm.at_time ht_min; have hETt_t := hET_sm.vecTimeDeriv.at_time ht_min
  have hvT_t := hvT_sm.at_time ht_min; have hvTt_t := hvT_sm.vecTimeDeriv.at_time ht_min
  have hE_t := hLim.smooth_E.at_time ht0; have hEt_t := hLim.smooth_E.vecTimeDeriv.at_time ht0
  have hv_t := hLim.smooth_v.at_time ht0; have hvt_t := hLim.smooth_v.vecTimeDeriv.at_time ht0
  have hZ_t := (hLim.smooth_n.totalDensity hLim.smooth_p).at_time ht0
  have hZt_t := (hLim.smooth_n.totalDensity hLim.smooth_p).timeDeriv.at_time ht0
  have hD_sm := hLim.smooth_D
  let g : Fin 7 → UnitAddTorus (Fin 3) → ℝ := fun i ↦ match i with
    | 0 => fun x ↦ torusDiv (fun y j ↦ D y * vecTimeDeriv ETil t y j) x
    | 1 => fun x ↦ -lam ^ 2 * torusDiv (vecTimeDeriv (fun s y j ↦
        torusDiv (ETil s) y * E s y j + torusDiv (E s) y * ETil s y j) t) x
    | 2 => fun x ↦ -lam ^ 2 * torusDiv (vecTimeDeriv (fun s y j ↦ torusDiv (E s) y * E s y j) t) x
    | 3 => fun x ↦ -torusDiv (vecTimeDeriv (fun s y j ↦ zTil s y * v s y j) t) x
    | 4 => fun x ↦ -torusDiv (vecTimeDeriv (fun s y j ↦ Z s y * vTil s y j) t) x
    | 5 => fun x ↦ -torusDiv (vecTimeDeriv (fun s y j ↦ zTil s y * vTil s y j) t) x
    | 6 => fun x ↦ -lam ^ 2 * torusDiv (vecTimeDeriv (fun s y j ↦
        torusDiv (ETil s) y * ETil s y j) t) x
  have hg_sm : ∀ i : Fin 7, IsSmoothTorus (g i) := fun i ↦ by
    fin_cases i
    · exact (hETt_t.scalar_mul hD_sm).torusDiv
    · exact ((hEm.scalar_mul hET_sm.torusDiv).add
        (hET_sm.scalar_mul hEm.torusDiv)).vecTimeDeriv.at_time ht_min |>.torusDiv.smul
        (-lam ^ 2)
    · exact (hEm.scalar_mul hEm.torusDiv).vecTimeDeriv.at_time ht_min |>.torusDiv.smul (-lam ^ 2)
    · exact (hvm.scalar_mul hz_sm).vecTimeDeriv.at_time ht_min |>.torusDiv.neg
    · exact (hvT_sm.scalar_mul hZm).vecTimeDeriv.at_time ht_min |>.torusDiv.neg
    · exact (hvT_sm.scalar_mul hz_sm).vecTimeDeriv.at_time ht_min |>.torusDiv.neg
    · exact (hET_sm.scalar_mul hET_sm.torusDiv).vecTimeDeriv.at_time ht_min |>.torusDiv.smul
        (-lam ^ 2)
  have hpde : ∀ x, timeDeriv (timeDeriv zTil) t x * (-torusLaplacian (timeDeriv zTil t) x) =
      -(torusLaplacian (timeDeriv zTil t) x) ^ 2 +
        ∑ i : Fin 7, g i x * (-torusLaplacian (timeDeriv zTil t) x) := fun x ↦ by
    have hred := reduced_err_z_timeDeriv_eq hSol hLim ht_min x
    have hsplit : torusDiv (fun y j ↦
          torusGrad (timeDeriv zTil t) y j + D y * vecTimeDeriv ETil t y j) x =
        torusLaplacian (timeDeriv zTil t) x + g 0 x := by
      rw [torusDiv_add hzt_t.torusGrad (hETt_t.scalar_mul hD_sm) x, torusDiv_torusGrad]
    have hdiv_d : torusDiv (vecTimeDeriv (fun s y j ↦
          zTil s y * vTil s y j + zTil s y * v s y j) t) x =
        torusDiv (vecTimeDeriv (fun s y j ↦ zTil s y * vTil s y j) t) x +
          torusDiv (vecTimeDeriv (fun s y j ↦ zTil s y * v s y j) t) x := by
      have heq : vecTimeDeriv (fun s y j ↦ zTil s y * vTil s y j + zTil s y * v s y j) t =
          fun y j ↦ vecTimeDeriv (fun s q k ↦ zTil s q * vTil s q k) t y j +
            vecTimeDeriv (fun s q k ↦ zTil s q * v s q k) t y j :=
        funext fun y ↦ funext fun j ↦
          vecTimeDeriv_add (hvT_sm.scalar_mul hz_sm) (hvm.scalar_mul hz_sm) ht_min y j
      rw [heq, torusDiv_add
        ((hvT_sm.scalar_mul hz_sm).vecTimeDeriv.at_time ht_min)
        ((hvm.scalar_mul hz_sm).vecTimeDeriv.at_time ht_min) x]
    have hcomm1 : (fun s y j ↦ E s y j * torusDiv (ETil s) y + ETil s y j * torusDiv (E s) y) =
        fun s y j ↦ torusDiv (ETil s) y * E s y j + torusDiv (E s) y * ETil s y j :=
      funext fun s ↦ funext fun y ↦ funext fun j ↦ by ring
    have hcomm2 : (fun s y j ↦ E s y j * torusDiv (E s) y) =
        fun s y j ↦ torusDiv (E s) y * E s y j :=
      funext fun s ↦ funext fun y ↦ funext fun j ↦ mul_comm _ _
    have hcomm3 : (fun s y j ↦ ETil s y j * torusDiv (ETil s) y) =
        fun s y j ↦ torusDiv (ETil s) y * ETil s y j :=
      funext fun s ↦ funext fun y ↦ funext fun j ↦ mul_comm _ _
    simp only [Fin.sum_univ_seven]
    dsimp only [g, zTil, ETil, vTil, Z] at hred hsplit hdiv_d hcomm1 hcomm2 hcomm3 ⊢
    rw [hred, hsplit, hdiv_d, hcomm1, hcomm2, hcomm3]; ring
  have htest := finset_scalar_test_bound hg_sm hzt_t.torusLaplacian.neg
    (ε := (1 / 14 : ℝ)) (by norm_num)
  rw [torusL2Sq_neg] at htest
  have h4 : (1 : ℝ) / (2 * (1 / 14 : ℝ)) = 7 := by norm_num
  have h14 : 2 * (7 : ℕ) * (1 / 14 : ℝ) = 1 := by norm_num
  rw [h4, h14] at htest
  let W := weightedNormSq lam zTil ETil vTil t
  have hW_nn : 0 ≤ W := weightedNormSq_nonneg lam zTil ETil vTil t
  have hdivE_t_b : ∀ x, |torusDiv (vecTimeDeriv E t) x| ≤ B := fun x ↦ hdivEt_b t ht x
  have hg0 : torusL2Sq (g 0) ≤
      2 * B ^ 2 * torusL2Sq (torusDiv (vecTimeDeriv ETil t)) +
        6 * B ^ 2 * torusVecL2Sq (vecTimeDeriv ETil t) := by
    have heq : g 0 = fun x ↦
        D x * torusDiv (vecTimeDeriv ETil t) x + vecDot (torusGrad D x) (vecTimeDeriv ETil t x) :=
      funext fun x ↦ torusDiv_scalar_mul hD_sm hETt_t x
    rw [heq]
    linarith [torusL2Sq_add_le (hD_sm.mul hETt_t.torusDiv) (hD_sm.torusGrad.vecDot hETt_t),
      torusL2Sq_mul_le_sup_mul hD_sm hETt_t.torusDiv hD_b,
      torusL2Sq_vecDot_le_sup_mul hD_sm.torusGrad hETt_t hgradD_b]
  have hg1 : torusL2Sq (g 1) ≤
      lam ^ 4 * (24 * B ^ 2 * torusVecL2Sq (ETil t) +
        24 * B ^ 2 * torusVecL2Sq (vecTimeDeriv ETil t) +
        32 * B ^ 2 * torusL2Sq (torusDiv (ETil t)) +
        32 * B ^ 2 * torusL2Sq (torusDiv (vecTimeDeriv ETil t)) +
        12 * B ^ 2 * torusVecL2Sq (torusGrad (torusDiv (ETil t))) +
        12 * B ^ 2 * torusVecL2Sq (torusGrad (torusDiv (vecTimeDeriv ETil t)))) := by
    let p₁ : UnitAddTorus (Fin 3) → ℝ := fun x ↦
      2 * (torusDiv (vecTimeDeriv E t) x * torusDiv (ETil t) x) +
        2 * (torusDiv (E t) x * torusDiv (vecTimeDeriv ETil t) x)
    let p₂ : UnitAddTorus (Fin 3) → ℝ := fun x ↦
      vecDot (vecTimeDeriv E t x) (torusGrad (torusDiv (ETil t)) x)
    let p₃ : UnitAddTorus (Fin 3) → ℝ := fun x ↦
      vecDot (E t x) (torusGrad (torusDiv (vecTimeDeriv ETil t)) x)
    let p₄ : UnitAddTorus (Fin 3) → ℝ := fun x ↦
      vecDot (vecTimeDeriv ETil t x) (torusGrad (torusDiv (E t)) x) +
        vecDot (ETil t x) (torusGrad (torusDiv (vecTimeDeriv E t)) x)
    have hp₁_sm : IsSmoothTorus p₁ :=
      ((hEt_t.torusDiv.mul hET_t.torusDiv).smul 2).add
        ((hE_t.torusDiv.mul hETt_t.torusDiv).smul 2)
    have hp₂_sm : IsSmoothTorus p₂ := hEt_t.vecDot hET_t.torusDiv.torusGrad
    have hp₃_sm : IsSmoothTorus p₃ := hE_t.vecDot hETt_t.torusDiv.torusGrad
    have hp₄_sm : IsSmoothTorus p₄ :=
      (hETt_t.vecDot hE_t.torusDiv.torusGrad).add (hET_t.vecDot hEt_t.torusDiv.torusGrad)
    have heq : g 1 = fun x ↦ (-lam ^ 2) * (p₁ x + p₂ x + p₃ x + p₄ x) := funext fun x ↦ by
      dsimp only [g, p₁, p₂, p₃, p₄]
      have hvec : vecTimeDeriv (fun s y j ↦
            torusDiv (ETil s) y * E s y j + torusDiv (E s) y * ETil s y j) t =
          fun y j ↦ torusDiv (ETil t) y * vecTimeDeriv E t y j +
            torusDiv (vecTimeDeriv ETil t) y * E t y j +
            torusDiv (E t) y * vecTimeDeriv ETil t y j +
            torusDiv (vecTimeDeriv E t) y * ETil t y j := funext fun y ↦ funext fun j ↦ by
        rw [vecTimeDeriv_add (hEm.scalar_mul hET_sm.torusDiv) (hET_sm.scalar_mul hEm.torusDiv)
            ht_min y j,
          vecTimeDeriv_scalar_mul hET_sm.torusDiv hEm ht_min y j,
          vecTimeDeriv_scalar_mul hEm.torusDiv hET_sm ht_min y j,
          timeDeriv_torusDiv hET_sm ht_min y, timeDeriv_torusDiv hEm ht_min y]
        ring
      dsimp only [zTil, ETil, vTil, Z] at hvec ⊢
      have hs1 := (hEt_t.scalar_mul hET_t.torusDiv).add (hE_t.scalar_mul hETt_t.torusDiv)
      rw [hvec, torusDiv_add (hs1.add (hETt_t.scalar_mul hE_t.torusDiv))
          (hET_t.scalar_mul hEt_t.torusDiv) x,
        torusDiv_add hs1 (hETt_t.scalar_mul hE_t.torusDiv) x,
        torusDiv_add (hEt_t.scalar_mul hET_t.torusDiv) (hE_t.scalar_mul hETt_t.torusDiv) x,
        torusDiv_scalar_mul hET_t.torusDiv hEt_t x,
        torusDiv_scalar_mul hETt_t.torusDiv hE_t x,
        torusDiv_scalar_mul hE_t.torusDiv hETt_t x,
        torusDiv_scalar_mul hEt_t.torusDiv hET_t x,
        vecDot_comm (torusGrad (torusDiv (ETil t)) x) (vecTimeDeriv E t x),
        vecDot_comm (torusGrad (torusDiv (vecTimeDeriv ETil t)) x) (E t x),
        vecDot_comm (torusGrad (torusDiv (E t)) x) (vecTimeDeriv ETil t x),
        vecDot_comm (torusGrad (torusDiv (vecTimeDeriv E t)) x) (ETil t x)]
      ring
    rw [heq, torusL2Sq_const_mul (-lam ^ 2) _, show (-lam ^ 2) ^ 2 = lam ^ 4 by ring]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hSol.lam_pos.le 4)
    have ha := torusL2Sq_add4_le hp₁_sm hp₂_sm hp₃_sm hp₄_sm
    have hb₁ : torusL2Sq p₁ ≤ 8 * B ^ 2 * torusL2Sq (torusDiv (ETil t)) +
        8 * B ^ 2 * torusL2Sq (torusDiv (vecTimeDeriv ETil t)) := by
      have ha1 := torusL2Sq_add_le
        ((hEt_t.torusDiv.mul hET_t.torusDiv).smul 2)
        ((hE_t.torusDiv.mul hETt_t.torusDiv).smul 2)
      have hm1 : torusL2Sq (fun x ↦ 2 * (torusDiv (vecTimeDeriv E t) x * torusDiv (ETil t) x)) ≤
          4 * (B ^ 2 * torusL2Sq (torusDiv (ETil t))) := by
        rw [torusL2Sq_const_mul 2 _]
        linarith only [mul_le_mul_of_nonneg_left
          (torusL2Sq_mul_le_sup_mul hEt_t.torusDiv hET_t.torusDiv hdivE_t_b)
          (by norm_num : (0 : ℝ) ≤ 4)]
      have hm2 : torusL2Sq (fun x ↦ 2 * (torusDiv (E t) x * torusDiv (vecTimeDeriv ETil t) x)) ≤
          4 * (B ^ 2 * torusL2Sq (torusDiv (vecTimeDeriv ETil t))) := by
        rw [torusL2Sq_const_mul 2 _]
        linarith only [mul_le_mul_of_nonneg_left
          (torusL2Sq_mul_le_sup_mul hE_t.torusDiv hETt_t.torusDiv (hdivE_b t ht))
          (by norm_num : (0 : ℝ) ≤ 4)]
      linarith only [ha1, hm1, hm2]
    have hb₂ : torusL2Sq p₂ ≤ 3 * B ^ 2 * torusVecL2Sq (torusGrad (torusDiv (ETil t))) :=
      torusL2Sq_vecDot_le_sup_mul hEt_t hET_t.torusDiv.torusGrad (hEt_b t ht)
    have hb₃ :
        torusL2Sq p₃ ≤ 3 * B ^ 2 * torusVecL2Sq (torusGrad (torusDiv (vecTimeDeriv ETil t))) :=
      torusL2Sq_vecDot_le_sup_mul hE_t hETt_t.torusDiv.torusGrad (hE_b t ht)
    have hb₄ : torusL2Sq p₄ ≤ 6 * B ^ 2 * torusVecL2Sq (vecTimeDeriv ETil t) +
        6 * B ^ 2 * torusVecL2Sq (ETil t) := by
      linarith [torusL2Sq_add_le (hETt_t.vecDot hE_t.torusDiv.torusGrad)
          (hET_t.vecDot hEt_t.torusDiv.torusGrad),
        torusL2Sq_vecDot_comm_sup_mul hETt_t hE_t.torusDiv.torusGrad (hgraddE_b t ht),
        torusL2Sq_vecDot_comm_sup_mul hET_t hEt_t.torusDiv.torusGrad (hgraddEt_b t ht)]
    linarith only [ha, hb₁, hb₂, hb₃, hb₄]
  have hg2 : torusL2Sq (g 2) ≤ 64 * B ^ 4 * C1 * lam ^ 4 := by
    have heq : g 2 = fun x ↦ (-lam ^ 2) *
        (2 * (torusDiv (vecTimeDeriv E t) x * torusDiv (E t) x) +
          vecDot (vecTimeDeriv E t x) (torusGrad (torusDiv (E t)) x) +
          vecDot (E t x) (torusGrad (torusDiv (vecTimeDeriv E t)) x)) := funext fun x ↦ by
      dsimp only [g]
      have hvec : vecTimeDeriv (fun s y j ↦ torusDiv (E s) y * E s y j) t =
          fun y j ↦ torusDiv (E t) y * vecTimeDeriv E t y j +
            torusDiv (vecTimeDeriv E t) y * E t y j := funext fun y ↦ funext fun j ↦ by
        rw [vecTimeDeriv_scalar_mul hEm.torusDiv hEm ht_min y j, timeDeriv_torusDiv hEm ht_min y]
        ring
      rw [hvec, torusDiv_add (hEt_t.scalar_mul hE_t.torusDiv) (hE_t.scalar_mul hEt_t.torusDiv) x,
        torusDiv_scalar_mul hE_t.torusDiv hEt_t x,
        torusDiv_scalar_mul hEt_t.torusDiv hE_t x,
        vecDot_comm (torusGrad (torusDiv (E t)) x) (vecTimeDeriv E t x),
        vecDot_comm (torusGrad (torusDiv (vecTimeDeriv E t)) x) (E t x)]
      ring
    rw [heq, torusL2Sq_const_mul (-lam ^ 2) _, show (-lam ^ 2) ^ 2 = lam ^ 4 by ring]
    have hpt : ∀ x, |2 * (torusDiv (vecTimeDeriv E t) x * torusDiv (E t) x) +
        vecDot (vecTimeDeriv E t x) (torusGrad (torusDiv (E t)) x) +
        vecDot (E t x) (torusGrad (torusDiv (vecTimeDeriv E t)) x)| ≤ 8 * B ^ 2 := fun x ↦ by
      have ha : |torusDiv (vecTimeDeriv E t) x * torusDiv (E t) x| ≤ B ^ 2 := by
        rw [abs_mul, sq]; exact mul_le_mul (hdivE_t_b x) (hdivE_b t ht x) (abs_nonneg _) hB_nn
      have h2a : |2 * (torusDiv (vecTimeDeriv E t) x * torusDiv (E t) x)| ≤ 2 * B ^ 2 := by
        rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
        linarith only [ha]
      have hb : ∀ j : Fin 3, |vecTimeDeriv E t x j * torusGrad (torusDiv (E t)) x j| ≤ B ^ 2 :=
        fun j ↦ by
          rw [abs_mul, sq]
          exact mul_le_mul (hEt_b t ht x j) (hgraddE_b t ht x j) (abs_nonneg _) hB_nn
      have hc : ∀ j : Fin 3, |E t x j * torusGrad (torusDiv (vecTimeDeriv E t)) x j| ≤ B ^ 2 :=
        fun j ↦ by
          rw [abs_mul, sq]
          exact mul_le_mul (hE_b t ht x j) (hgraddEt_b t ht x j) (abs_nonneg _) hB_nn
      simp only [vecDot_apply, Fin.sum_univ_three]
      linarith only [h2a, hb 0, hb 1, hb 2, hc 0, hc 1, hc 2,
        abs_add_le (2 * (torusDiv (vecTimeDeriv E t) x * torusDiv (E t) x) +
            (vecTimeDeriv E t x 0 * torusGrad (torusDiv (E t)) x 0 +
              vecTimeDeriv E t x 1 * torusGrad (torusDiv (E t)) x 1 +
              vecTimeDeriv E t x 2 * torusGrad (torusDiv (E t)) x 2))
          (E t x 0 * torusGrad (torusDiv (vecTimeDeriv E t)) x 0 +
            E t x 1 * torusGrad (torusDiv (vecTimeDeriv E t)) x 1 +
            E t x 2 * torusGrad (torusDiv (vecTimeDeriv E t)) x 2),
        abs_add_le (2 * (torusDiv (vecTimeDeriv E t) x * torusDiv (E t) x))
          (vecTimeDeriv E t x 0 * torusGrad (torusDiv (E t)) x 0 +
            vecTimeDeriv E t x 1 * torusGrad (torusDiv (E t)) x 1 +
            vecTimeDeriv E t x 2 * torusGrad (torusDiv (E t)) x 2),
        abs_add_le (vecTimeDeriv E t x 0 * torusGrad (torusDiv (E t)) x 0 +
            vecTimeDeriv E t x 1 * torusGrad (torusDiv (E t)) x 1)
          (vecTimeDeriv E t x 2 * torusGrad (torusDiv (E t)) x 2),
        abs_add_le (vecTimeDeriv E t x 0 * torusGrad (torusDiv (E t)) x 0)
          (vecTimeDeriv E t x 1 * torusGrad (torusDiv (E t)) x 1),
        abs_add_le (E t x 0 * torusGrad (torusDiv (vecTimeDeriv E t)) x 0 +
            E t x 1 * torusGrad (torusDiv (vecTimeDeriv E t)) x 1)
          (E t x 2 * torusGrad (torusDiv (vecTimeDeriv E t)) x 2),
        abs_add_le (E t x 0 * torusGrad (torusDiv (vecTimeDeriv E t)) x 0)
          (E t x 1 * torusGrad (torusDiv (vecTimeDeriv E t)) x 1)]
    have hsm_in := ((hEt_t.torusDiv.mul hE_t.torusDiv).smul 2).add
      (hEt_t.vecDot hE_t.torusDiv.torusGrad) |>.add (hE_t.vecDot hEt_t.torusDiv.torusGrad)
    have hsup := torusL2Sq_le_sup_sq hsm_in hpt
    rw [show (8 * B ^ 2) ^ 2 * C1 = 64 * B ^ 4 * C1 by dsimp only [C1]; ring] at hsup
    nlinarith [pow_nonneg hSol.lam_pos.le 4]
  have hg3 : torusL2Sq (g 3) ≤
      6 * B ^ 2 * torusVecL2Sq (torusGrad (timeDeriv zTil t)) +
        6 * B ^ 2 * torusVecL2Sq (torusGrad (zTil t)) := by
    have hdiv_vt : ∀ x, torusDiv (vecTimeDeriv v t) x = 0 := fun x ↦ by
      rw [← timeDeriv_torusDiv hLim.smooth_v ht0 x]
      exact timeDeriv_eq_zero_on_timeInterval hLim.smooth_v.torusDiv
        (fun hs y ↦ hLim.div_vel_eq hs y) ht0 x
    have heq : g 3 = fun x ↦ -(vecDot (torusGrad (timeDeriv zTil t) x) (v t x) +
        vecDot (torusGrad (zTil t) x) (vecTimeDeriv v t x)) := funext fun x ↦ by
      dsimp only [g]
      have hvec : vecTimeDeriv (fun s y j ↦ zTil s y * v s y j) t =
          fun y j ↦ timeDeriv zTil t y * v t y j + zTil t y * vecTimeDeriv v t y j :=
        funext fun y ↦ funext fun j ↦ vecTimeDeriv_scalar_mul hz_sm hvm ht_min y j
      dsimp only [zTil, ETil, vTil, Z] at hvec ⊢
      rw [hvec, torusDiv_add (hv_t.scalar_mul hzt_t) (hvt_t.scalar_mul hz_t) x,
        torusDiv_scalar_mul hzt_t hv_t x, torusDiv_scalar_mul hz_t hvt_t x,
        hLim.div_vel_eq ht0 x, hdiv_vt x]
      ring
    rw [heq, torusL2Sq_neg]
    linarith [torusL2Sq_add_le (hzt_t.torusGrad.vecDot hv_t) (hz_t.torusGrad.vecDot hvt_t),
      torusL2Sq_vecDot_comm_sup_mul hzt_t.torusGrad hv_t (hv_b t ht),
      torusL2Sq_vecDot_comm_sup_mul hz_t.torusGrad hvt_t (hvt_b t ht)]
  have hg4 : torusL2Sq (g 4) ≤
      6 * B ^ 2 * torusVecL2Sq (vTil t) + 6 * B ^ 2 * torusVecL2Sq (vecTimeDeriv vTil t) := by
    have heq : g 4 = fun x ↦ -(vecDot (torusGrad (timeDeriv Z t) x) (vTil t x) +
        vecDot (torusGrad (Z t) x) (vecTimeDeriv vTil t x)) := funext fun x ↦ by
      dsimp only [g]
      have hvec : vecTimeDeriv (fun s y j ↦ Z s y * vTil s y j) t =
          fun y j ↦ timeDeriv Z t y * vTil t y j + Z t y * vecTimeDeriv vTil t y j :=
        funext fun y ↦ funext fun j ↦ vecTimeDeriv_scalar_mul hZm hvT_sm ht_min y j
      dsimp only [zTil, ETil, vTil, Z] at hvec ⊢
      rw [hvec, torusDiv_add (hvT_t.scalar_mul hZt_t) (hvTt_t.scalar_mul hZ_t) x,
        torusDiv_scalar_mul hZt_t hvT_t x, torusDiv_scalar_mul hZ_t hvTt_t x,
        reduced_err_div_vel_eq hSol hLim ht_min x,
        reduced_err_div_vel_timeDeriv_eq hSol hLim ht_min x]
      ring
    rw [heq, torusL2Sq_neg]
    linarith [torusL2Sq_add_le (hZt_t.torusGrad.vecDot hvT_t) (hZ_t.torusGrad.vecDot hvTt_t),
      torusL2Sq_vecDot_le_sup_mul hZt_t.torusGrad hvT_t (hgradZt_b t ht),
      torusL2Sq_vecDot_le_sup_mul hZ_t.torusGrad hvTt_t (hgradZ_b t ht)]
  have hg5 : torusL2Sq (g 5) ≤ 6 * (sobolevSupConst + sobolevProductConst) * W ^ 2 := by
    have heq : g 5 = fun x ↦ -torusDiv (fun y j ↦
        timeDeriv zTil t y * vTil t y j + zTil t y * vecTimeDeriv vTil t y j) x := funext fun x ↦ by
      dsimp only [g]
      have hvec : vecTimeDeriv (fun s y j ↦ zTil s y * vTil s y j) t =
          fun y j ↦ timeDeriv zTil t y * vTil t y j + zTil t y * vecTimeDeriv vTil t y j :=
        funext fun y ↦ funext fun j ↦ vecTimeDeriv_scalar_mul hz_sm hvT_sm ht_min y j
      dsimp only [zTil, ETil, vTil, Z] at hvec ⊢
      rw [hvec]
    rw [heq, torusL2Sq_neg]
    exact nonlin_div_z_v_timeDeriv_le hz_t hzt_t hvT_t hvTt_t
      (reduced_err_div_vel_eq hSol hLim ht_min) (reduced_err_div_vel_timeDeriv_eq hSol hLim ht_min)
  have hg6 : torusL2Sq (g 6) ≤
      (48 * sobolevProductConst + 36 * sobolevSupConst) * lam ^ 2 * W *
        (torusVecH2Sq (vecTimeDeriv ETil t) +
          torusH1Sq (torusDiv (vecTimeDeriv ETil t)) +
          torusVecL2Sq (torusGrad (torusDiv (vecTimeDeriv ETil t)))) := by
    have heq : g 6 = fun x ↦ (-lam ^ 2) * torusDiv (fun y j ↦
        vecTimeDeriv ETil t y j * torusDiv (ETil t) y +
          ETil t y j * torusDiv (vecTimeDeriv ETil t) y) x := funext fun x ↦ by
      dsimp only [g]
      have hvec : vecTimeDeriv (fun s y j ↦ torusDiv (ETil s) y * ETil s y j) t =
          fun y j ↦ vecTimeDeriv ETil t y j * torusDiv (ETil t) y +
            ETil t y j * torusDiv (vecTimeDeriv ETil t) y := funext fun y ↦ funext fun j ↦ by
        rw [vecTimeDeriv_scalar_mul hET_sm.torusDiv hET_sm ht_min y j,
          timeDeriv_torusDiv hET_sm ht_min y]
        ring
      dsimp only [zTil, ETil, vTil, Z] at hvec ⊢
      rw [hvec]
    rw [heq, torusL2Sq_const_mul (-lam ^ 2) _, show (-lam ^ 2) ^ 2 = lam ^ 4 by ring]
    exact nonlin_div_divE_divE_timeDeriv_le hET_t hETt_t
  have hint_split : ∫ x, timeDeriv (timeDeriv zTil) t x * (-torusLaplacian (timeDeriv zTil t) x) =
      -torusL2Sq (torusLaplacian (timeDeriv zTil t)) +
        ∫ x, ∑ i : Fin 7, g i x * (-torusLaplacian (timeDeriv zTil t) x) := by
    have hi0 : Integrable (fun x ↦ -(torusLaplacian (timeDeriv zTil t) x ^ 2)) volume :=
      (integrable_sq_smooth hzt_t.torusLaplacian).neg
    have his := integrable_finsetSum Finset.univ fun i _ ↦
      integrable_of_isSmoothTorus ((hg_sm i).mul hzt_t.torusLaplacian.neg)
    rw [funext hpde, integral_add hi0 his, integral_neg, torusL2Sq_def]
  have hsum_g : 7 * ∑ i : Fin 7, torusL2Sq (g i) ≤
      K * (torusVecL2Sq (vecTimeDeriv ETil t) + torusL2Sq (torusDiv (vecTimeDeriv ETil t))) +
        K * (torusVecL2Sq (torusGrad (zTil t)) + torusVecL2Sq (torusGrad (timeDeriv zTil t)) +
          torusVecL2Sq (vTil t) + torusVecL2Sq (vecTimeDeriv vTil t)) +
        K * lam ^ 4 * (torusVecL2Sq (ETil t) + torusVecL2Sq (vecTimeDeriv ETil t) +
          torusL2Sq (torusDiv (ETil t)) + torusL2Sq (torusDiv (vecTimeDeriv ETil t)) +
          torusVecL2Sq (torusGrad (torusDiv (ETil t))) +
          torusVecL2Sq (torusGrad (torusDiv (vecTimeDeriv ETil t)))) +
        K * W ^ 2 +
        K * lam ^ 2 * W * (torusVecH2Sq (vecTimeDeriv ETil t) +
          torusH1Sq (torusDiv (vecTimeDeriv ETil t)) +
          torusVecL2Sq (torusGrad (torusDiv (vecTimeDeriv ETil t)))) +
        K * lam ^ 4 := by
    simp only [Fin.sum_univ_seven]
    let T1 := torusVecL2Sq (vecTimeDeriv ETil t) + torusL2Sq (torusDiv (vecTimeDeriv ETil t))
    let T2 := torusVecL2Sq (torusGrad (zTil t)) + torusVecL2Sq (torusGrad (timeDeriv zTil t)) +
      torusVecL2Sq (vTil t) + torusVecL2Sq (vecTimeDeriv vTil t)
    let T3 := torusVecL2Sq (ETil t) + torusVecL2Sq (vecTimeDeriv ETil t) +
      torusL2Sq (torusDiv (ETil t)) + torusL2Sq (torusDiv (vecTimeDeriv ETil t)) +
      torusVecL2Sq (torusGrad (torusDiv (ETil t))) +
      torusVecL2Sq (torusGrad (torusDiv (vecTimeDeriv ETil t)))
    let T4 := torusVecH2Sq (vecTimeDeriv ETil t) + torusH1Sq (torusDiv (vecTimeDeriv ETil t)) +
      torusVecL2Sq (torusGrad (torusDiv (vecTimeDeriv ETil t)))
    change 7 * (torusL2Sq (g 0) + torusL2Sq (g 1) + torusL2Sq (g 2) + torusL2Sq (g 3) +
      torusL2Sq (g 4) + torusL2Sq (g 5) + torusL2Sq (g 6)) ≤
      K * T1 + K * T2 + K * lam ^ 4 * T3 + K * W ^ 2 + K * lam ^ 2 * W * T4 + K * lam ^ 4
    have hB2 : 0 ≤ B ^ 2 := sq_nonneg B
    have hlam2 : 0 ≤ lam ^ 2 := sq_nonneg lam
    have hlam4 : 0 ≤ lam ^ 4 := pow_nonneg hSol.lam_pos.le 4
    have hC1 : 0 ≤ C1 := torusL2Sq_nonneg _
    have hsp := sobolevProductConst_pos.le; have hss := sobolevSupConst_pos.le
    have h1 : 0 ≤ 32 * B ^ 2 := by positivity
    have h2 : 0 ≤ 64 * B ^ 4 * C1 := by positivity
    have h3 : 0 ≤ 48 * sobolevProductConst + 36 * sobolevSupConst := by positivity
    have hKa : 7 * (32 * B ^ 2) ≤ K := by dsimp only [K]; linarith only [h2, h3]
    have hKb : 7 * (64 * B ^ 4 * C1) ≤ K := by dsimp only [K]; linarith only [h1, h3]
    have hKc : 7 * (6 * (sobolevSupConst + sobolevProductConst)) ≤ K := by
      dsimp only [K]; linarith only [h1, h2, hsp, hss]
    have hKd : 7 * (48 * sobolevProductConst + 36 * sobolevSupConst) ≤ K := by
      dsimp only [K]; linarith only [h1, h2]
    have hn_E := torusVecL2Sq_nonneg (ETil t)
    have hn_Et := torusVecL2Sq_nonneg (vecTimeDeriv ETil t)
    have hn_dE := torusL2Sq_nonneg (torusDiv (ETil t))
    have hn_dEt := torusL2Sq_nonneg (torusDiv (vecTimeDeriv ETil t))
    have hn_gdE := torusVecL2Sq_nonneg (torusGrad (torusDiv (ETil t)))
    have hn_gdEt := torusVecL2Sq_nonneg (torusGrad (torusDiv (vecTimeDeriv ETil t)))
    have hn_gz := torusVecL2Sq_nonneg (torusGrad (zTil t))
    have hn_gzt := torusVecL2Sq_nonneg (torusGrad (timeDeriv zTil t))
    have hn_v := torusVecL2Sq_nonneg (vTil t)
    have hn_vt := torusVecL2Sq_nonneg (vecTimeDeriv vTil t)
    have hT1_nn : 0 ≤ T1 := add_nonneg hn_Et hn_dEt
    have hT2_nn : 0 ≤ T2 := by dsimp only [T2]; linarith only [hn_gz, hn_gzt, hn_v, hn_vt]
    have hT3_nn : 0 ≤ T3 := by
      dsimp only [T3]; linarith only [hn_E, hn_Et, hn_dE, hn_dEt, hn_gdE, hn_gdEt]
    have hT4_nn : 0 ≤ T4 :=
      add_nonneg (add_nonneg (torusVecH2Sq_nonneg _) (torusH1Sq_nonneg _)) (torusVecL2Sq_nonneg _)
    have ha1 : 6 * B ^ 2 * torusVecL2Sq (vecTimeDeriv ETil t) +
        2 * B ^ 2 * torusL2Sq (torusDiv (vecTimeDeriv ETil t)) ≤ 32 * B ^ 2 * T1 := by
      have hm := mul_le_mul_of_nonneg_left
        (show 6 * torusVecL2Sq (vecTimeDeriv ETil t) +
            2 * torusL2Sq (torusDiv (vecTimeDeriv ETil t)) ≤ 32 * T1 by
          dsimp only [T1]; linarith only [hn_Et, hn_dEt]) hB2
      nlinarith only [hm]
    have ha2 : 6 * B ^ 2 * torusVecL2Sq (torusGrad (zTil t)) +
        6 * B ^ 2 * torusVecL2Sq (torusGrad (timeDeriv zTil t)) +
        6 * B ^ 2 * torusVecL2Sq (vTil t) +
        6 * B ^ 2 * torusVecL2Sq (vecTimeDeriv vTil t) ≤ 32 * B ^ 2 * T2 := by
      have hm := mul_le_mul_of_nonneg_left
        (show 6 * torusVecL2Sq (torusGrad (zTil t)) +
            6 * torusVecL2Sq (torusGrad (timeDeriv zTil t)) +
            6 * torusVecL2Sq (vTil t) + 6 * torusVecL2Sq (vecTimeDeriv vTil t) ≤ 32 * T2 by
          dsimp only [T2]; linarith only [hn_gz, hn_gzt, hn_v, hn_vt]) hB2
      nlinarith only [hm]
    have ha3 : lam ^ 4 * (24 * B ^ 2 * torusVecL2Sq (ETil t) +
        24 * B ^ 2 * torusVecL2Sq (vecTimeDeriv ETil t) +
        32 * B ^ 2 * torusL2Sq (torusDiv (ETil t)) +
        32 * B ^ 2 * torusL2Sq (torusDiv (vecTimeDeriv ETil t)) +
        12 * B ^ 2 * torusVecL2Sq (torusGrad (torusDiv (ETil t))) +
        12 * B ^ 2 * torusVecL2Sq (torusGrad (torusDiv (vecTimeDeriv ETil t)))) ≤
        32 * B ^ 2 * (lam ^ 4 * T3) := by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (show 24 * torusVecL2Sq (ETil t) + 24 * torusVecL2Sq (vecTimeDeriv ETil t) +
            32 * torusL2Sq (torusDiv (ETil t)) + 32 * torusL2Sq (torusDiv (vecTimeDeriv ETil t)) +
            12 * torusVecL2Sq (torusGrad (torusDiv (ETil t))) +
            12 * torusVecL2Sq (torusGrad (torusDiv (vecTimeDeriv ETil t))) ≤ 32 * T3 by
          dsimp only [T3]; linarith only [hn_E, hn_Et, hn_dE, hn_dEt, hn_gdE, hn_gdEt]) hB2) hlam4
      nlinarith only [hm]
    have hsum_bd : torusL2Sq (g 0) + torusL2Sq (g 1) + torusL2Sq (g 2) + torusL2Sq (g 3) +
        torusL2Sq (g 4) + torusL2Sq (g 5) + torusL2Sq (g 6) ≤
        32 * B ^ 2 * T1 + 32 * B ^ 2 * T2 + 32 * B ^ 2 * (lam ^ 4 * T3) +
          6 * (sobolevSupConst + sobolevProductConst) * W ^ 2 +
          (48 * sobolevProductConst + 36 * sobolevSupConst) * lam ^ 2 * W * T4 +
          64 * B ^ 4 * C1 * lam ^ 4 := by
      linarith only [hg0, hg1, hg2, hg3, hg4, hg5, hg6, ha1, ha2, ha3]
    have hmul0 := mul_le_mul_of_nonneg_left hsum_bd (by norm_num : (0 : ℝ) ≤ 7)
    have hdist : 7 * (32 * B ^ 2 * T1 + 32 * B ^ 2 * T2 + 32 * B ^ 2 * (lam ^ 4 * T3) +
          6 * (sobolevSupConst + sobolevProductConst) * W ^ 2 +
          (48 * sobolevProductConst + 36 * sobolevSupConst) * lam ^ 2 * W * T4 +
          64 * B ^ 4 * C1 * lam ^ 4) =
        (7 * (32 * B ^ 2)) * T1 + (7 * (32 * B ^ 2)) * T2 +
        (7 * (32 * B ^ 2)) * (lam ^ 4 * T3) +
        (7 * (6 * (sobolevSupConst + sobolevProductConst))) * W ^ 2 +
        (7 * (48 * sobolevProductConst + 36 * sobolevSupConst)) * (lam ^ 2 * W * T4) +
        (7 * (64 * B ^ 4 * C1)) * lam ^ 4 := by ring
    have ht1 := mul_le_mul_of_nonneg_right hKa hT1_nn
    have ht2 := mul_le_mul_of_nonneg_right hKa hT2_nn
    have ht3 := mul_le_mul_of_nonneg_right hKa (mul_nonneg hlam4 hT3_nn)
    have ht4 := mul_le_mul_of_nonneg_right hKc (sq_nonneg W)
    have ht5 := mul_le_mul_of_nonneg_right hKd (mul_nonneg (mul_nonneg hlam2 hW_nn) hT4_nn)
    have ht6 := mul_le_mul_of_nonneg_right hKb hlam4
    have hassoc1 : K * (lam ^ 4 * T3) = K * lam ^ 4 * T3 := by ring
    have hassoc2 : K * (lam ^ 2 * W * T4) = K * lam ^ 2 * W * T4 := by ring
    linarith only [hmul0, hdist, ht1, ht2, ht3, ht4, ht5, ht6, hassoc1, hassoc2]
  change 2 * (∫ x, timeDeriv (timeDeriv zTil) t x * (-torusLaplacian (timeDeriv zTil t) x)) +
      torusL2Sq (torusLaplacian (timeDeriv zTil t)) ≤ _
  rw [one_mul] at htest
  dsimp only [zTil, ETil, vTil, W] at hint_split hsum_g ⊢
  linarith only [hint_split, htest, hsum_g]

private lemma nonlin_vec_divE_timeDeriv_le {lam : ℝ} {z : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {ETil vTil : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ} {t : ℝ}
    (hET_t : IsSmoothTorusVec (ETil t)) (hETt_t : IsSmoothTorusVec (vecTimeDeriv ETil t)) :
    lam ^ 4 * torusVecL2Sq (fun x k ↦
        torusDiv (ETil t) x * vecTimeDeriv ETil t x k +
          torusDiv (vecTimeDeriv ETil t) x * ETil t x k) ≤
      6 * (sobolevProductConst + sobolevSupConst) *
        (weightedNormSq lam z ETil vTil t) ^ 2 := by
  let W := weightedNormSq lam z ETil vTil t
  have hW_nn : 0 ≤ W := weightedNormSq_nonneg lam z ETil vTil t
  have hlam2 : 0 ≤ lam ^ 2 := sq_nonneg lam
  have hlam4 : 0 ≤ lam ^ 4 := by
    have h4 : lam ^ 4 = (lam ^ 2) ^ 2 := by ring
    rw [h4]; exact sq_nonneg _
  have ha := torusVecL2Sq_add_le
    (hETt_t.scalar_mul hET_t.torusDiv) (hET_t.scalar_mul hETt_t.torusDiv)
  have hb1 : 2 * lam ^ 4 *
      torusVecL2Sq (fun x k ↦ torusDiv (ETil t) x * vecTimeDeriv ETil t x k) ≤
      6 * sobolevProductConst * W ^ 2 := by
    have hprod := mul_le_mul
      (lam_sq_torusH1Sq_divE_le_three_weightedNormSq (z := z) (v := vTil) hET_t)
      (lam_sq_torusVecH1Sq_Et_le_weightedNormSq
        (lam := lam) (z := z) (E := ETil) (v := vTil) (t := t))
      (mul_nonneg hlam2 (torusVecH1Sq_nonneg _)) (by linarith only [hW_nn])
    have h1 := mul_le_mul_of_nonneg_left
      (sobolevProduct_scalar_vec_le hET_t.torusDiv hETt_t) (mul_nonneg zero_le_two hlam4)
    have h2 := mul_le_mul_of_nonneg_left hprod (mul_nonneg zero_le_two sobolevProductConst_pos.le)
    linarith only [h1, h2,
      show 2 * lam ^ 4 * (sobolevProductConst * torusH1Sq (torusDiv (ETil t)) *
          torusVecH1Sq (vecTimeDeriv ETil t)) =
        2 * sobolevProductConst * ((lam ^ 2 * torusH1Sq (torusDiv (ETil t))) *
          (lam ^ 2 * torusVecH1Sq (vecTimeDeriv ETil t))) by ring,
      show 2 * sobolevProductConst * (3 * W * W) = 6 * sobolevProductConst * W ^ 2 by ring]
  have hb2 : 2 * lam ^ 4 *
      torusVecL2Sq (fun x k ↦ torusDiv (vecTimeDeriv ETil t) x * ETil t x k) ≤
      6 * sobolevSupConst * W ^ 2 := by
    have hcomm : (fun x k ↦ torusDiv (vecTimeDeriv ETil t) x * ETil t x k) =
        fun x k ↦ ETil t x k * torusDiv (vecTimeDeriv ETil t) x :=
      funext fun x ↦ funext fun k ↦ mul_comm _ _
    have hprod := mul_le_mul
      (lam_sq_torusVecH2Sq_E_le_weightedNormSq
        (lam := lam) (z := z) (E := ETil) (v := vTil) (t := t))
      (lam_sq_torusL2Sq_divEt_le_three_weightedNormSq (z := z) (v := vTil) hETt_t)
      (mul_nonneg hlam2 (torusL2Sq_nonneg _)) hW_nn
    have h1 := mul_le_mul_of_nonneg_left
      (sobolevSup_vec_scalar_le hET_t hETt_t.torusDiv) (mul_nonneg zero_le_two hlam4)
    have h2 := mul_le_mul_of_nonneg_left hprod (mul_nonneg zero_le_two sobolevSupConst_pos.le)
    rw [hcomm]
    linarith only [h1, h2,
      show 2 * lam ^ 4 * (sobolevSupConst * torusVecH2Sq (ETil t) *
          torusL2Sq (torusDiv (vecTimeDeriv ETil t))) =
        2 * sobolevSupConst * ((lam ^ 2 * torusVecH2Sq (ETil t)) *
          (lam ^ 2 * torusL2Sq (torusDiv (vecTimeDeriv ETil t)))) by ring,
      show 2 * sobolevSupConst * (W * (3 * W)) = 6 * sobolevSupConst * W ^ 2 by ring]
  have hmul4 := mul_le_mul_of_nonneg_left ha hlam4
  linarith only [hmul4, hb1, hb2]

/-- High-order time-derivative differential energy inequality for `‖∇(∂_t ṽ^λ)(t)‖²_{L²}` with
coercivity `μ ‖Δ(∂_t ṽ^λ)(t)‖²_{L²}` and constant `K > 0` independent of `λ` and `t`
(eq. (2.77)). -/
theorem err_vt_laplacian_deriv_le
    {μ : ℝ} {D : UnitAddTorus (Fin 3) → ℝ} {T₀ : WithTop ℝ}
    {n p Φ press : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    {T : ℝ}
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    (hT0 : 0 ≤ T) (hT_lim : (T : WithTop ℝ) < T₀) :
    ∃ K > 0,
      ∀ {lam : ℝ} {TStar : WithTop ℝ}
        {nLam pLam ΦLam pressLam : ℝ → UnitAddTorus (Fin 3) → ℝ}
        {ELam vLam : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ},
        IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam →
        (T : WithTop ℝ) < min T₀ TStar →
        ∀ t ∈ Set.Icc 0 T,
          2 * (∫ x : UnitAddTorus (Fin 3),
              vecDot (vecTimeDeriv (vecTimeDeriv (errVec vLam v)) t x)
                (fun k ↦ -torusVecLaplacian (vecTimeDeriv (errVec vLam v) t) x k)) +
            μ * torusVecL2Sq (torusVecLaplacian (vecTimeDeriv (errVec vLam v) t)) ≤
          K * ((∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ errVec vLam v t x k))) +
            (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦
              vecTimeDeriv (errVec vLam v) t x k))) +
            torusVecL2Sq (errVec vLam v t) +
            torusVecL2Sq (vecTimeDeriv (errVec vLam v) t) +
            torusVecL2Sq (errVec ELam E t) +
            torusVecL2Sq (vecTimeDeriv (errVec ELam E) t)) +
          K * lam ^ 4 * (torusL2Sq (torusDiv (errVec ELam E t)) +
            torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t)) +
            torusVecL2Sq (errVec ELam E t) +
            torusVecL2Sq (vecTimeDeriv (errVec ELam E) t)) +
          K * (weightedNormSq lam (errTotalDensity nLam pLam n p)
            (errVec ELam E) (errVec vLam v) t) ^ 2 +
          K * lam ^ 4 := by
  obtain ⟨bg⟩ := get_localTimeBgBounds hLim hT0 hT_lim
  let B := bg.B
  have hB_nn : 0 ≤ B := le_trans zero_le_one bg.hB
  let hD_b := bg.hD; let hE_b := bg.hE; let hdivE_b := bg.hdE
  let hEt_b := bg.hEt; let hdivEt_b := bg.hdEt
  let hv_b := bg.hv; let hgradv_b := bg.hgradv
  let hvt_b := bg.hvt; let hgradvt_b := bg.hgradvt; let C1 := torusL2Sq (fun _ ↦ 1)
  let K := (8 / μ) * (18 * B ^ 2 + 12 * B ^ 4 * C1 +
    12 * sobolevProductConst + 12 * sobolevSupConst) + 1
  have hK_pos : 0 < K := by
    have := hLim.mu_pos; have : 0 ≤ C1 := torusL2Sq_nonneg _
    have := sobolevProductConst_pos; have := sobolevSupConst_pos; dsimp only [K]; positivity
  refine ⟨K, hK_pos, ?_⟩
  intro lam TStar nLam pLam ΦLam pressLam ELam vLam hSol hT t ht
  have ht_min : t ∈ timeInterval (min T₀ TStar) := Icc_subset_timeInterval hT ht
  obtain ⟨ht0, _⟩ := mem_timeInterval_min_iff.1 ht_min
  let zTil := errTotalDensity nLam pLam n p; let ETil := errVec ELam E
  let vTil := errVec vLam v; let piTil := errScalar pressLam press
  let lapvt := torusVecLaplacian (vecTimeDeriv vTil t)
  have hET_sm := isSmoothVecOnTimeTorus_errVec hSol.smooth_ELam hLim.smooth_E
  have hvT_sm := isSmoothVecOnTimeTorus_errVec hSol.smooth_vLam hLim.smooth_v
  have hpiT_sm := isSmoothOnTimeTorus_errScalar hSol.smooth_pressLam hLim.smooth_press
  have hEm := hLim.smooth_E.mono (min_le_left T₀ TStar)
  have hvm := hLim.smooth_v.mono (min_le_left T₀ TStar)
  have hET_t := hET_sm.at_time ht_min; have hETt_t := hET_sm.vecTimeDeriv.at_time ht_min
  have hvT_t := hvT_sm.at_time ht_min; have hvTt_t := hvT_sm.vecTimeDeriv.at_time ht_min
  have hpit_t := hpiT_sm.timeDeriv.at_time ht_min; have hD_sm := hLim.smooth_D
  have hE_t := hLim.smooth_E.at_time ht0; have hEt_t := hLim.smooth_E.vecTimeDeriv.at_time ht0
  have hv_t := hLim.smooth_v.at_time ht0; have hvt_t := hLim.smooth_v.vecTimeDeriv.at_time ht0
  have hlapvt_sm := hvTt_t.torusVecLaplacian
  have hET_comp := (isSmoothTorusVec_iff _).1 hET_t
  have hETt_comp := (isSmoothTorusVec_iff _).1 hETt_t
  have hE_comp := (isSmoothTorusVec_iff _).1 hE_t
  have hEt_comp := (isSmoothTorusVec_iff _).1 hEt_t
  let F : Fin 8 → UnitAddTorus (Fin 3) → Fin 3 → ℝ := fun i ↦ match i with
    | 0 => fun x k ↦ -vecTimeDeriv (fun s ↦ torusAdvect (v s) (vTil s)) t x k
    | 1 => fun x k ↦ -vecTimeDeriv (fun s ↦ torusAdvect (vTil s) (v s)) t x k
    | 2 => fun x k ↦ lam ^ 2 * vecTimeDeriv (fun s y j ↦ torusDiv (E s) y * ETil s y j) t x k
    | 3 => fun x k ↦ lam ^ 2 * vecTimeDeriv (fun s y j ↦ torusDiv (ETil s) y * E s y j) t x k
    | 4 => fun x k ↦ lam ^ 2 * vecTimeDeriv (fun s y j ↦ torusDiv (E s) y * E s y j) t x k
    | 5 => fun x k ↦ -D x * vecTimeDeriv ETil t x k
    | 6 => fun x k ↦ -vecTimeDeriv (fun s ↦ torusAdvect (vTil s) (vTil s)) t x k
    | 7 => fun x k ↦ lam ^ 2 * vecTimeDeriv (fun s y j ↦ torusDiv (ETil s) y * ETil s y j) t x k
  have hF_sm : ∀ i : Fin 8, IsSmoothTorusVec (F i) := fun i ↦ by
    fin_cases i
    · exact (hvm.torusAdvect hvT_sm).vecTimeDeriv.at_time ht_min |>.neg
    · exact (hvT_sm.torusAdvect hvm).vecTimeDeriv.at_time ht_min |>.neg
    · exact (isSmoothTorusVec_iff _).2 fun k ↦
        ((isSmoothTorusVec_iff _).1
          ((hET_sm.scalar_mul hEm.torusDiv).vecTimeDeriv.at_time ht_min) k).smul (lam ^ 2)
    · exact (isSmoothTorusVec_iff _).2 fun k ↦
        ((isSmoothTorusVec_iff _).1
          ((hEm.scalar_mul hET_sm.torusDiv).vecTimeDeriv.at_time ht_min) k).smul (lam ^ 2)
    · exact (isSmoothTorusVec_iff _).2 fun k ↦
        ((isSmoothTorusVec_iff _).1
          ((hEm.scalar_mul hEm.torusDiv).vecTimeDeriv.at_time ht_min) k).smul (lam ^ 2)
    · exact (isSmoothTorusVec_iff _).2 fun k ↦ hD_sm.neg.mul (hETt_comp k)
    · exact (hvT_sm.torusAdvect hvT_sm).vecTimeDeriv.at_time ht_min |>.neg
    · exact (isSmoothTorusVec_iff _).2 fun k ↦
        ((isSmoothTorusVec_iff _).1
          ((hET_sm.scalar_mul hET_sm.torusDiv).vecTimeDeriv.at_time ht_min) k).smul (lam ^ 2)
  have hpress_zero : ∫ x : UnitAddTorus (Fin 3),
      vecDot (torusGrad (timeDeriv piTil t) x) (fun k ↦ -lapvt x k) = 0 := by
    have heq : (fun x ↦ vecDot (torusGrad (timeDeriv piTil t) x) (fun k ↦ -lapvt x k)) =
        fun x ↦ -vecDot (lapvt x) (torusGrad (timeDeriv piTil t) x) := funext fun x ↦ by
      simp only [vecDot_apply, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [heq, integral_neg,
      integral_vecDot_torusGrad_laplacian_eq_zero_of_div_zero hvTt_t hpit_t
        (reduced_err_div_vel_timeDeriv_eq hSol hLim ht_min), neg_zero]
  have hpde : ∀ x,
      vecDot (vecTimeDeriv (vecTimeDeriv vTil) t x) (fun k ↦ -lapvt x k) =
      -μ * vecSq (lapvt x) - vecDot (torusGrad (timeDeriv piTil t) x) (fun k ↦ -lapvt x k) +
        ∑ i : Fin 8, vecDot (F i x) (fun k ↦ -lapvt x k) := fun x ↦ by
    have hmc : ∀ (A : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ)
        (B : ℝ → UnitAddTorus (Fin 3) → ℝ),
        (fun s y j ↦ A s y j * B s y) = fun s y j ↦ B s y * A s y j :=
      fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ mul_comm _ _
    simp only [Fin.sum_univ_eight, vecDot_apply, vecSq_apply, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmom := reduced_err_vel_timeDeriv_eq hSol hLim ht_min x k
    dsimp only [F, ETil, vTil, piTil, lapvt] at hmom ⊢
    rw [hmc, hmc, hmc, hmc] at hmom
    linear_combination hmom * (-torusVecLaplacian (vecTimeDeriv (errVec vLam v) t) x k)
  have htest := finset_vec_test_bound hF_sm hlapvt_sm.neg (ε := μ / 16)
    (div_pos hLim.mu_pos (by norm_num))
  rw [torusVecL2Sq_neg] at htest
  have h16 : 2 * (8 : ℕ) * (μ / 16) = μ := by
    have := hLim.mu_pos.ne'; norm_num; field_simp
  have hdiv8 : (1 : ℝ) / (2 * (μ / 16)) = 8 / μ := by
    have := hLim.mu_pos.ne'; field_simp; ring
  rw [h16, hdiv8] at htest
  let W := weightedNormSq lam zTil ETil vTil t
  have hW_nn : 0 ≤ W := weightedNormSq_nonneg lam zTil ETil vTil t
  have hdivE_t_b : ∀ x, |torusDiv (vecTimeDeriv E t) x| ≤ B := fun x ↦ hdivEt_b t ht x
  have hF0 : torusVecL2Sq (F 0) ≤
      6 * B ^ 2 * ((∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vTil t x k))) +
        (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv vTil t x k)))) := by
    have heq : F 0 = fun x k ↦
        -(torusAdvect (vecTimeDeriv v t) (vTil t) x k +
          torusAdvect (v t) (vecTimeDeriv vTil t) x k) := funext fun x ↦ funext fun k ↦ by
      dsimp only [F]
      rw [vecTimeDeriv_torusAdvect hvm hvT_sm ht_min x k]
    rw [heq, torusVecL2Sq_neg]
    linarith [torusVecL2Sq_add_le (hvt_t.torusAdvect hvT_t) (hv_t.torusAdvect hvTt_t),
      torusVecL2Sq_advect_bounded_left hvt_t hvT_t (hvt_b t ht),
      torusVecL2Sq_advect_bounded_left hv_t hvTt_t (hv_b t ht)]
  have hF1 : torusVecL2Sq (F 1) ≤
      18 * B ^ 2 * (torusVecL2Sq (vTil t) + torusVecL2Sq (vecTimeDeriv vTil t)) := by
    have heq : F 1 = fun x k ↦
        -(torusAdvect (vecTimeDeriv vTil t) (v t) x k +
          torusAdvect (vTil t) (vecTimeDeriv v t) x k) := funext fun x ↦ funext fun k ↦ by
      dsimp only [F]
      rw [vecTimeDeriv_torusAdvect hvT_sm hvm ht_min x k]
    rw [heq, torusVecL2Sq_neg]
    linarith [torusVecL2Sq_add_le (hvTt_t.torusAdvect hv_t) (hvT_t.torusAdvect hvt_t),
      torusVecL2Sq_advect_bounded_right hvTt_t hv_t (hgradv_b t ht),
      torusVecL2Sq_advect_bounded_right hvT_t hvt_t (hgradvt_b t ht)]
  have hF2 : torusVecL2Sq (F 2) ≤
      lam ^ 4 * (2 * B ^ 2 * (torusVecL2Sq (ETil t) + torusVecL2Sq (vecTimeDeriv ETil t))) := by
    have heq : F 2 = fun x k ↦ lam ^ 2 *
        (torusDiv (E t) x * vecTimeDeriv ETil t x k +
          torusDiv (vecTimeDeriv E t) x * ETil t x k) := funext fun x ↦ funext fun k ↦ by
      dsimp only [F]
      rw [vecTimeDeriv_scalar_mul hEm.torusDiv hET_sm ht_min x k, timeDeriv_torusDiv hEm ht_min x]
      ring
    rw [heq, torusVecL2Sq_const_mul (lam ^ 2) _, show (lam ^ 2) ^ 2 = lam ^ 4 by ring]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hSol.lam_pos.le 4)
    rw [torusVecL2Sq_def, torusVecL2Sq_def, torusVecL2Sq_def, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    linarith [torusL2Sq_add_le (hE_t.torusDiv.mul (hETt_comp k)) (hEt_t.torusDiv.mul (hET_comp k)),
      torusL2Sq_mul_le_sup_mul hE_t.torusDiv (hETt_comp k) (hdivE_b t ht),
      torusL2Sq_mul_le_sup_mul hEt_t.torusDiv (hET_comp k) hdivE_t_b]
  have hF3 : torusVecL2Sq (F 3) ≤
      lam ^ 4 * (6 * B ^ 2 * (torusL2Sq (torusDiv (ETil t)) +
        torusL2Sq (torusDiv (vecTimeDeriv ETil t)))) := by
    have heq : F 3 = fun x k ↦ lam ^ 2 *
        (vecTimeDeriv E t x k * torusDiv (ETil t) x +
          E t x k * torusDiv (vecTimeDeriv ETil t) x) := funext fun x ↦ funext fun k ↦ by
      dsimp only [F]
      rw [vecTimeDeriv_scalar_mul hET_sm.torusDiv hEm ht_min x k,
        timeDeriv_torusDiv hET_sm ht_min x]
      ring
    rw [heq, torusVecL2Sq_const_mul (lam ^ 2) _, show (lam ^ 2) ^ 2 = lam ^ 4 by ring]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hSol.lam_pos.le 4)
    rw [torusVecL2Sq_def]
    have hcomp : ∀ k : Fin 3,
        torusL2Sq (fun x ↦ vecTimeDeriv E t x k * torusDiv (ETil t) x +
          E t x k * torusDiv (vecTimeDeriv ETil t) x) ≤
          2 * B ^ 2 * (torusL2Sq (torusDiv (ETil t)) +
            torusL2Sq (torusDiv (vecTimeDeriv ETil t))) := fun k ↦ by
      linarith [torusL2Sq_add_le ((hEt_comp k).mul hET_t.torusDiv)
          ((hE_comp k).mul hETt_t.torusDiv),
        torusL2Sq_mul_le_sup_mul (hEt_comp k) hET_t.torusDiv (fun x ↦ hEt_b t ht x k),
        torusL2Sq_mul_le_sup_mul (hE_comp k) hETt_t.torusDiv (fun x ↦ hE_b t ht x k)]
    calc ∑ k : Fin 3, torusL2Sq (fun x ↦ vecTimeDeriv E t x k * torusDiv (ETil t) x +
          E t x k * torusDiv (vecTimeDeriv ETil t) x)
        ≤ ∑ _k : Fin 3, 2 * B ^ 2 * (torusL2Sq (torusDiv (ETil t)) +
            torusL2Sq (torusDiv (vecTimeDeriv ETil t))) := Finset.sum_le_sum fun k _ ↦ hcomp k
      _ = 6 * B ^ 2 * (torusL2Sq (torusDiv (ETil t)) +
            torusL2Sq (torusDiv (vecTimeDeriv ETil t))) := by simp; ring
  have hF4 : torusVecL2Sq (F 4) ≤ 12 * B ^ 4 * C1 * lam ^ 4 := by
    have heq : F 4 = fun x k ↦ lam ^ 2 *
        (vecTimeDeriv E t x k * torusDiv (E t) x +
          E t x k * torusDiv (vecTimeDeriv E t) x) := funext fun x ↦ funext fun k ↦ by
      dsimp only [F]
      rw [vecTimeDeriv_scalar_mul hEm.torusDiv hEm ht_min x k, timeDeriv_torusDiv hEm ht_min x]
      ring
    rw [heq, torusVecL2Sq_const_mul (lam ^ 2) _, show (lam ^ 2) ^ 2 = lam ^ 4 by ring,
      torusVecL2Sq_def]
    have hcomp : ∀ k : Fin 3,
        torusL2Sq (fun x ↦ vecTimeDeriv E t x k * torusDiv (E t) x +
          E t x k * torusDiv (vecTimeDeriv E t) x) ≤ 4 * B ^ 4 * C1 := fun k ↦ by
      have hpt : ∀ x, |vecTimeDeriv E t x k * torusDiv (E t) x +
          E t x k * torusDiv (vecTimeDeriv E t) x| ≤ 2 * B ^ 2 := fun x ↦ by
        have ha : |vecTimeDeriv E t x k * torusDiv (E t) x| ≤ B ^ 2 := by
          rw [abs_mul, sq]
          exact mul_le_mul (hEt_b t ht x k) (hdivE_b t ht x) (abs_nonneg _) hB_nn
        have hb : |E t x k * torusDiv (vecTimeDeriv E t) x| ≤ B ^ 2 := by
          rw [abs_mul, sq]
          exact mul_le_mul (hE_b t ht x k) (hdivE_t_b x) (abs_nonneg _) hB_nn
        linarith [abs_add_le (vecTimeDeriv E t x k * torusDiv (E t) x)
          (E t x k * torusDiv (vecTimeDeriv E t) x)]
      have hsup := torusL2Sq_le_sup_sq
        (((hEt_comp k).mul hE_t.torusDiv).add ((hE_comp k).mul hEt_t.torusDiv)) hpt
      rw [show (2 * B ^ 2) ^ 2 * C1 = 4 * B ^ 4 * C1 by dsimp only [C1]; ring] at hsup
      exact hsup
    calc lam ^ 4 * ∑ k : Fin 3, torusL2Sq (fun x ↦ vecTimeDeriv E t x k * torusDiv (E t) x +
          E t x k * torusDiv (vecTimeDeriv E t) x)
        ≤ lam ^ 4 * ∑ _k : Fin 3, 4 * B ^ 4 * C1 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hcomp k)
            (pow_nonneg hSol.lam_pos.le 4)
      _ = 12 * B ^ 4 * C1 * lam ^ 4 := by simp; ring
  have hF5 : torusVecL2Sq (F 5) ≤ B ^ 2 * torusVecL2Sq (vecTimeDeriv ETil t) := by
    rw [torusVecL2Sq_def, torusVecL2Sq_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦
      torusL2Sq_mul_le_sup_mul hD_sm.neg (hETt_comp k) fun x ↦ by rw [abs_neg]; exact hD_b x
  have hF6 : torusVecL2Sq (F 6) ≤ 6 * (sobolevProductConst + sobolevSupConst) * W ^ 2 := by
    have heq : F 6 = fun x k ↦
        -(torusAdvect (vecTimeDeriv vTil t) (vTil t) x k +
          torusAdvect (vTil t) (vecTimeDeriv vTil t) x k) := funext fun x ↦ funext fun k ↦ by
      dsimp only [F]
      rw [vecTimeDeriv_torusAdvect hvT_sm hvT_sm ht_min x k]
    rw [heq, torusVecL2Sq_neg]
    exact nonlin_advect_v_v_timeDeriv_le hvT_t hvTt_t
  have hF7 : torusVecL2Sq (F 7) ≤ 6 * (sobolevProductConst + sobolevSupConst) * W ^ 2 := by
    have heq : F 7 = fun x k ↦ lam ^ 2 *
        (torusDiv (ETil t) x * vecTimeDeriv ETil t x k +
          torusDiv (vecTimeDeriv ETil t) x * ETil t x k) := funext fun x ↦ funext fun k ↦ by
      dsimp only [F]
      rw [vecTimeDeriv_scalar_mul hET_sm.torusDiv hET_sm ht_min x k,
        timeDeriv_torusDiv hET_sm ht_min x]
      ring
    rw [heq, torusVecL2Sq_const_mul (lam ^ 2) _, show (lam ^ 2) ^ 2 = lam ^ 4 by ring]
    exact nonlin_vec_divE_timeDeriv_le hET_t hETt_t
  have hint_split : ∫ x : UnitAddTorus (Fin 3),
      vecDot (vecTimeDeriv (vecTimeDeriv vTil) t x) (fun j ↦ -lapvt x j) =
      -μ * torusVecL2Sq lapvt +
        ∫ x, ∑ i : Fin 8, vecDot (F i x) (fun j ↦ -lapvt x j) := by
    have hi0 := integrable_of_isSmoothTorus hlapvt_sm.vecSq
    have hip := integrable_of_isSmoothTorus (hpit_t.torusGrad.vecDot hlapvt_sm.neg)
    have his := integrable_finsetSum Finset.univ fun i _ ↦
      integrable_of_isSmoothTorus ((hF_sm i).vecDot hlapvt_sm.neg)
    have hfun : (fun x ↦ vecDot (vecTimeDeriv (vecTimeDeriv vTil) t x) (fun j ↦ -lapvt x j)) =
        fun x ↦ (-μ * vecSq (lapvt x) -
          vecDot (torusGrad (timeDeriv piTil t) x) (fun j ↦ -lapvt x j)) +
          ∑ i : Fin 8, vecDot (F i x) (fun j ↦ -lapvt x j) := funext hpde
    rw [hfun]
    dsimp only [ETil, vTil, piTil, lapvt] at hi0 hip his hpress_zero ⊢
    rw [integral_add
        (f := fun x ↦ -μ * vecSq (torusVecLaplacian (vecTimeDeriv (errVec vLam v) t) x) -
          vecDot (torusGrad (timeDeriv (errScalar pressLam press) t) x)
            fun j ↦ -torusVecLaplacian (vecTimeDeriv (errVec vLam v) t) x j)
        ((hi0.const_mul (-μ)).sub hip) his,
      integral_sub (f := fun x ↦ -μ * vecSq (torusVecLaplacian (vecTimeDeriv (errVec vLam v) t) x))
        (hi0.const_mul (-μ)) hip,
      integral_const_mul, ← torusVecL2Sq_eq_integral hlapvt_sm, hpress_zero, sub_zero]
  have hsum_F : (8 / μ) * ∑ i : Fin 8, torusVecL2Sq (F i) ≤
      K * ((∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vTil t x k))) +
          (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv vTil t x k))) +
          torusVecL2Sq (vTil t) + torusVecL2Sq (vecTimeDeriv vTil t) +
          torusVecL2Sq (ETil t) + torusVecL2Sq (vecTimeDeriv ETil t)) +
        K * lam ^ 4 * (torusL2Sq (torusDiv (ETil t)) +
          torusL2Sq (torusDiv (vecTimeDeriv ETil t)) +
          torusVecL2Sq (ETil t) + torusVecL2Sq (vecTimeDeriv ETil t)) +
        K * W ^ 2 + K * lam ^ 4 := by
    simp only [Fin.sum_univ_eight]
    let S1 := (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vTil t x k))) +
      (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv vTil t x k))) +
      torusVecL2Sq (vTil t) + torusVecL2Sq (vecTimeDeriv vTil t) +
      torusVecL2Sq (ETil t) + torusVecL2Sq (vecTimeDeriv ETil t)
    let S2 := torusL2Sq (torusDiv (ETil t)) + torusL2Sq (torusDiv (vecTimeDeriv ETil t)) +
      torusVecL2Sq (ETil t) + torusVecL2Sq (vecTimeDeriv ETil t)
    change (8 / μ) * (torusVecL2Sq (F 0) + torusVecL2Sq (F 1) + torusVecL2Sq (F 2) +
      torusVecL2Sq (F 3) + torusVecL2Sq (F 4) + torusVecL2Sq (F 5) +
      torusVecL2Sq (F 6) + torusVecL2Sq (F 7)) ≤ K * S1 + K * lam ^ 4 * S2 + K * W ^ 2 + K * lam ^ 4
    have := hLim.mu_pos
    have h8μ : 0 ≤ 8 / μ := by positivity
    have hB2 : 0 ≤ B ^ 2 := sq_nonneg B; have hB4 : 0 ≤ B ^ 4 := pow_nonneg hB_nn 4
    have hlam4 : 0 ≤ lam ^ 4 := pow_nonneg hSol.lam_pos.le 4
    have hC1 : 0 ≤ C1 := torusL2Sq_nonneg _
    have hsp := sobolevProductConst_pos.le; have hss := sobolevSupConst_pos.le
    have hKa : (8 / μ) * (18 * B ^ 2) ≤ K := by
      have hmul := mul_le_mul_of_nonneg_left
        (show 18 * B ^ 2 ≤ 18 * B ^ 2 + 12 * B ^ 4 * C1 +
          12 * sobolevProductConst + 12 * sobolevSupConst by
          linarith only [hB4, hC1, hsp, hss, mul_nonneg hB4 hC1]) h8μ
      dsimp only [K]; linarith only [hmul]
    have hKb : (8 / μ) * (12 * B ^ 4 * C1) ≤ K := by
      have hmul := mul_le_mul_of_nonneg_left
        (show 12 * B ^ 4 * C1 ≤ 18 * B ^ 2 + 12 * B ^ 4 * C1 +
          12 * sobolevProductConst + 12 * sobolevSupConst by linarith only [hB2, hsp, hss]) h8μ
      dsimp only [K]; linarith only [hmul]
    have hKc : (8 / μ) * (12 * sobolevProductConst + 12 * sobolevSupConst) ≤ K := by
      have hmul := mul_le_mul_of_nonneg_left
        (show 12 * sobolevProductConst + 12 * sobolevSupConst ≤ 18 * B ^ 2 + 12 * B ^ 4 * C1 +
          12 * sobolevProductConst + 12 * sobolevSupConst by
          linarith only [hB2, hB4, hC1, mul_nonneg hB4 hC1]) h8μ
      dsimp only [K]; linarith only [hmul]
    have hn_v := torusVecL2Sq_nonneg (vTil t)
    have hn_vt := torusVecL2Sq_nonneg (vecTimeDeriv vTil t)
    have hn_gv : 0 ≤ ∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vTil t x k)) :=
      Finset.sum_nonneg fun _ _ ↦ torusVecL2Sq_nonneg _
    have hn_gvt : 0 ≤ ∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv vTil t x k)) :=
      Finset.sum_nonneg fun _ _ ↦ torusVecL2Sq_nonneg _
    have hn_E := torusVecL2Sq_nonneg (ETil t)
    have hn_Et := torusVecL2Sq_nonneg (vecTimeDeriv ETil t)
    have hn_dE := torusL2Sq_nonneg (torusDiv (ETil t))
    have hn_dEt := torusL2Sq_nonneg (torusDiv (vecTimeDeriv ETil t))
    have hS1_nn : 0 ≤ S1 := by
      dsimp only [S1]; linarith only [hn_gv, hn_gvt, hn_v, hn_vt, hn_E, hn_Et]
    have hS2_nn : 0 ≤ S2 := by dsimp only [S2]; linarith only [hn_E, hn_Et, hn_dE, hn_dEt]
    have ha1 : 6 * B ^ 2 * ((∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vTil t x k))) +
          (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv vTil t x k)))) +
        18 * B ^ 2 * (torusVecL2Sq (vTil t) + torusVecL2Sq (vecTimeDeriv vTil t)) +
        B ^ 2 * torusVecL2Sq (vecTimeDeriv ETil t) ≤ 18 * B ^ 2 * S1 := by
      have hm := mul_le_mul_of_nonneg_left
        (show 6 * ((∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vTil t x k))) +
            (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv vTil t x k)))) +
            18 * (torusVecL2Sq (vTil t) + torusVecL2Sq (vecTimeDeriv vTil t)) +
            torusVecL2Sq (vecTimeDeriv ETil t) ≤ 18 * S1 by
          dsimp only [S1]; linarith only [hn_gv, hn_gvt, hn_v, hn_vt, hn_E, hn_Et]) hB2
      nlinarith only [hm]
    have ha2 : lam ^ 4 *
          (2 * B ^ 2 * (torusVecL2Sq (ETil t) + torusVecL2Sq (vecTimeDeriv ETil t))) +
        lam ^ 4 * (6 * B ^ 2 * (torusL2Sq (torusDiv (ETil t)) +
          torusL2Sq (torusDiv (vecTimeDeriv ETil t)))) ≤ 18 * B ^ 2 * (lam ^ 4 * S2) := by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (show 2 * (torusVecL2Sq (ETil t) + torusVecL2Sq (vecTimeDeriv ETil t)) +
            6 * (torusL2Sq (torusDiv (ETil t)) + torusL2Sq (torusDiv (vecTimeDeriv ETil t))) ≤
              18 * S2 by dsimp only [S2]; linarith only [hn_E, hn_Et, hn_dE, hn_dEt]) hB2) hlam4
      nlinarith only [hm]
    have hsum_bd : torusVecL2Sq (F 0) + torusVecL2Sq (F 1) + torusVecL2Sq (F 2) +
        torusVecL2Sq (F 3) + torusVecL2Sq (F 4) + torusVecL2Sq (F 5) +
        torusVecL2Sq (F 6) + torusVecL2Sq (F 7) ≤
        18 * B ^ 2 * S1 + 18 * B ^ 2 * (lam ^ 4 * S2) +
          (12 * sobolevProductConst + 12 * sobolevSupConst) * W ^ 2 +
          12 * B ^ 4 * C1 * lam ^ 4 := by
      linarith only [hF0, hF1, hF2, hF3, hF4, hF5, hF6, hF7, ha1, ha2]
    have hmul0 := mul_le_mul_of_nonneg_left hsum_bd h8μ
    have ht1 := mul_le_mul_of_nonneg_right hKa hS1_nn
    have ht2 := mul_le_mul_of_nonneg_right hKa (mul_nonneg hlam4 hS2_nn)
    have ht3 := mul_le_mul_of_nonneg_right hKc (sq_nonneg W)
    have ht4 := mul_le_mul_of_nonneg_right hKb hlam4
    nlinarith only [hmul0, ht1, ht2, ht3, ht4]
  change 2 * (∫ x, vecDot (vecTimeDeriv (vecTimeDeriv vTil) t x) (fun j ↦ -lapvt x j)) +
      μ * torusVecL2Sq lapvt ≤ _
  dsimp only [zTil, ETil, vTil, lapvt, W] at hint_split hsum_F ⊢
  have h2 : 2 * (∫ x, vecDot (vecTimeDeriv (vecTimeDeriv (errVec vLam v)) t x)
        (fun j ↦ -torusVecLaplacian (vecTimeDeriv (errVec vLam v) t) x j)) =
      -2 * (μ * torusVecL2Sq (torusVecLaplacian (vecTimeDeriv (errVec vLam v) t))) +
        2 * (∫ x, ∑ i : Fin 8, vecDot (F i x)
          (fun j ↦ -torusVecLaplacian (vecTimeDeriv (errVec vLam v) t) x j)) := by
    rw [hint_split]; ring
  linarith only [h2, htest, hsum_F]

end HighOrderTimeDifferentialInequalities

end Papers.arxiv_0905_2893
