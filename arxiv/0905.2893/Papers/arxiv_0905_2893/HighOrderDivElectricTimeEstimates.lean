module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fucai Li, "Quasineutral limit of the electro-diffusion model arising in Electrohydrodynamics",
arXiv:0905.2893 (v1), https://arxiv.org/abs/0905.2893v1 (J. Differential Equations 246 (2009),
3620-3641). Original paper copyright (c) 2009 Fucai Li, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_0905_2893.HighOrderTimeHelpers

/-!
# High-Order Time-Derivative Energy Estimate for Electric Divergence

This module formalizes the high-order time-derivative differential energy inequality for
`λ² ‖div (∂_t Ẽ^λ)(t)‖²_{L²}` on `[0, T] × UnitAddTorus (Fin 3)` (Section 2, Lemma 2.6 of
`arXiv:0905.2893v1`), establishing `err_div_electric_timeDeriv_deriv_le` (eq. (2.73)).

## Main declarations

* `Papers.arxiv_0905_2893.err_div_electric_timeDeriv_deriv_le`:
  differential energy inequality for `λ² ‖div (∂_t Ẽ^λ)(t)‖²_{L²}` with coercivity
  `(3 / 2) λ² ‖∇ div (∂_t Ẽ^λ)(t)‖²_{L²} + κ₀ ‖div (∂_t Ẽ^λ)(t)‖²_{L²}` (eq. (2.73)).

## Source correspondence

* `main.tex` (`arXiv:0905.2893v1`):
  * Eqs. (2.70)–(2.73):
    `Papers.arxiv_0905_2893.err_div_electric_timeDeriv_deriv_le`

-/

public section

noncomputable section

open Filter MeasureTheory Set Topology TauCeti.UnitAddTorus
open scoped ContDiff Real

namespace Papers.arxiv_0905_2893

/-! ### 1. Pointwise-to-`L²`, Bilinear, Nonlinear, and Background Helpers -/

section DivElectricTimeHelpers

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

private lemma seven_scalar_test_bound {g : Fin 7 → UnitAddTorus (Fin 3) → ℝ}
    {φ : UnitAddTorus (Fin 3) → ℝ} (hg : ∀ i, IsSmoothTorus (g i)) (hφ : IsSmoothTorus φ)
    {ε : ℝ} (hε : 0 < ε) :
    2 * (∫ x : UnitAddTorus (Fin 3), ∑ i : Fin 7, g i x * φ x) ≤
      14 * ε * torusL2Sq φ + (1 / (2 * ε)) * ∑ i : Fin 7, torusL2Sq (g i) := by
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_of_isSmoothTorus ((hg i).mul hφ)]
  calc 2 * ∑ i : Fin 7, ∫ x, g i x * φ x
      ≤ ∑ i : Fin 7, (2 * ε * torusL2Sq φ + (1 / (2 * ε)) * torusL2Sq (g i)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hcs := integral_mul_le_eps_add hφ (hg i) hε
        have hcomm : (∫ x, g i x * φ x) = ∫ x, φ x * g i x :=
          integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
        have habs := le_abs_self (∫ x, φ x * g i x)
        have hdiv : 2 * (1 / (4 * ε) * torusL2Sq (g i)) = 1 / (2 * ε) * torusL2Sq (g i) := by ring
        linarith
    _ = 14 * ε * torusL2Sq φ + (1 / (2 * ε)) * ∑ i : Fin 7, torusL2Sq (g i) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Finset.mul_sum, nsmul_eq_mul]; ring

private lemma nonlin_div_z_E_timeDeriv_le {lam : ℝ} {zTil : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {ETil vTil : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ} {t : ℝ}
    (hz_t : IsSmoothTorus (zTil t)) (hzt_t : IsSmoothTorus (timeDeriv zTil t))
    (hET_t : IsSmoothTorusVec (ETil t)) (hETt_t : IsSmoothTorusVec (vecTimeDeriv ETil t)) :
    torusL2Sq (fun x ↦ torusDiv (fun y j ↦
        timeDeriv zTil t y * ETil t y j + zTil t y * vecTimeDeriv ETil t y j) x) ≤
      (12 * sobolevSupConst + 12 * sobolevProductConst) *
        weightedNormSq lam zTil ETil vTil t *
        (torusL2Sq (torusDiv (vecTimeDeriv ETil t)) +
          torusH2Sq (timeDeriv zTil t) +
          torusVecH1Sq (vecTimeDeriv ETil t) +
          torusVecH1Sq (torusGrad (timeDeriv zTil t))) := by
  let W := weightedNormSq lam zTil ETil vTil t
  let dET := torusDiv (ETil t)
  let dETt := torusDiv (vecTimeDeriv ETil t)
  have hW_nn : 0 ≤ W := weightedNormSq_nonneg lam zTil ETil vTil t
  have hsp := sobolevProductConst_pos.le; have hss := sobolevSupConst_pos.le
  have heq : (fun x ↦ torusDiv (fun y j ↦
        timeDeriv zTil t y * ETil t y j + zTil t y * vecTimeDeriv ETil t y j) x) =
      fun x ↦ timeDeriv zTil t x * dET x +
        vecDot (torusGrad (timeDeriv zTil t) x) (ETil t x) +
        zTil t x * dETt x +
        vecDot (torusGrad (zTil t) x) (vecTimeDeriv ETil t x) := funext fun x ↦ by
    rw [torusDiv_add (hET_t.scalar_mul hzt_t) (hETt_t.scalar_mul hz_t) x,
      torusDiv_scalar_mul hzt_t hET_t x, torusDiv_scalar_mul hz_t hETt_t x]
    dsimp only [dET, dETt]; ring
  rw [heq]
  have ha := torusL2Sq_add4_le (hzt_t.mul hET_t.torusDiv) (hzt_t.torusGrad.vecDot hET_t)
    (hz_t.mul hETt_t.torusDiv) (hz_t.torusGrad.vecDot hETt_t)
  have hb1 : 4 * torusL2Sq (fun x ↦ timeDeriv zTil t x * dET x) ≤
      12 * sobolevSupConst * W * torusH2Sq (timeDeriv zTil t) := by
    have hm := torusL2Sq_mul_le_sup_mul hzt_t hET_t.torusDiv
      (M := Real.sqrt (sobolevSupConst * torusH2Sq (timeDeriv zTil t))) fun x ↦ by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (sobolevSup_le hzt_t x)
    rw [Real.sq_sqrt (mul_nonneg hss (torusH2Sq_nonneg _))] at hm
    have hd_W : torusL2Sq dET ≤ 3 * W :=
      (torusL2Sq_div_le_three_mul_torusVecH1Sq hET_t).trans
        (mul_le_mul_of_nonneg_left torusVecH1Sq_E_le_weightedNormSq (by norm_num))
    calc 4 * torusL2Sq (fun x ↦ timeDeriv zTil t x * dET x)
        ≤ 4 * (sobolevSupConst * torusH2Sq (timeDeriv zTil t) * torusL2Sq dET) :=
          mul_le_mul_of_nonneg_left hm (by norm_num)
      _ ≤ 4 * (sobolevSupConst * torusH2Sq (timeDeriv zTil t) * (3 * W)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hd_W (mul_nonneg hss (torusH2Sq_nonneg _))) (by norm_num)
      _ = 12 * sobolevSupConst * W * torusH2Sq (timeDeriv zTil t) := by ring
  have hb2 : 4 * torusL2Sq (fun x ↦ vecDot (torusGrad (timeDeriv zTil t) x) (ETil t x)) ≤
      12 * sobolevProductConst * W * torusVecH1Sq (torusGrad (timeDeriv zTil t)) := by
    calc 4 * torusL2Sq (fun x ↦ vecDot (torusGrad (timeDeriv zTil t) x) (ETil t x))
        ≤ 4 * (3 * sobolevProductConst * torusVecH1Sq (torusGrad (timeDeriv zTil t)) *
            torusVecH1Sq (ETil t)) :=
          mul_le_mul_of_nonneg_left (torusL2Sq_vecDot_sobolevProduct_le hzt_t.torusGrad hET_t)
            (by norm_num)
      _ ≤ 4 * (3 * sobolevProductConst * torusVecH1Sq (torusGrad (timeDeriv zTil t)) * W) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left torusVecH1Sq_E_le_weightedNormSq
              (mul_nonneg (mul_nonneg (by norm_num) hsp) (torusVecH1Sq_nonneg _)))
            (by norm_num)
      _ = 12 * sobolevProductConst * W * torusVecH1Sq (torusGrad (timeDeriv zTil t)) := by ring
  have hb3 : 4 * torusL2Sq (fun x ↦ zTil t x * dETt x) ≤
      4 * sobolevSupConst * W * torusL2Sq dETt := by
    have hm := torusL2Sq_mul_le_sup_mul hz_t hETt_t.torusDiv
      (M := Real.sqrt (sobolevSupConst * torusH2Sq (zTil t))) fun x ↦ by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (sobolevSup_le hz_t x)
    rw [Real.sq_sqrt (mul_nonneg hss (torusH2Sq_nonneg _))] at hm
    calc 4 * torusL2Sq (fun x ↦ zTil t x * dETt x)
        ≤ 4 * (sobolevSupConst * torusH2Sq (zTil t) * torusL2Sq dETt) :=
          mul_le_mul_of_nonneg_left hm (by norm_num)
      _ ≤ 4 * (sobolevSupConst * W * torusL2Sq dETt) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left torusH2Sq_z_le_weightedNormSq hss) (torusL2Sq_nonneg _))
            (by norm_num)
      _ = 4 * sobolevSupConst * W * torusL2Sq dETt := by ring
  have hb4 : 4 * torusL2Sq (fun x ↦ vecDot (torusGrad (zTil t) x) (vecTimeDeriv ETil t x)) ≤
      12 * sobolevProductConst * W * torusVecH1Sq (vecTimeDeriv ETil t) := by
    calc 4 * torusL2Sq (fun x ↦ vecDot (torusGrad (zTil t) x) (vecTimeDeriv ETil t x))
        ≤ 4 * (3 * sobolevProductConst * torusVecH1Sq (torusGrad (zTil t)) *
            torusVecH1Sq (vecTimeDeriv ETil t)) :=
          mul_le_mul_of_nonneg_left (torusL2Sq_vecDot_sobolevProduct_le hz_t.torusGrad hETt_t)
            (by norm_num)
      _ ≤ 4 * (3 * sobolevProductConst * W * torusVecH1Sq (vecTimeDeriv ETil t)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left torusVecH1Sq_grad_z_le_weightedNormSq
              (mul_nonneg (by norm_num) hsp))
            (torusVecH1Sq_nonneg _)) (by norm_num)
      _ = 12 * sobolevProductConst * W * torusVecH1Sq (vecTimeDeriv ETil t) := by ring
  have hn1 := torusL2Sq_nonneg dETt; have hn2 := torusH2Sq_nonneg (timeDeriv zTil t)
  have hn3 := torusVecH1Sq_nonneg (vecTimeDeriv ETil t)
  have hn4 := torusVecH1Sq_nonneg (torusGrad (timeDeriv zTil t))
  have r1 : 0 ≤ (8 * sobolevSupConst + 12 * sobolevProductConst) * W * torusL2Sq dETt := by
    positivity
  have r2 : 0 ≤ 12 * sobolevProductConst * W * torusH2Sq (timeDeriv zTil t) := by positivity
  have r3 : 0 ≤ 12 * sobolevSupConst * W * torusVecH1Sq (vecTimeDeriv ETil t) := by positivity
  have r4 : 0 ≤ 12 * sobolevSupConst * W * torusVecH1Sq (torusGrad (timeDeriv zTil t)) := by
    positivity
  linarith

private lemma nonlin_div_v_divE_timeDeriv_ibp_le {lam : ℝ} {zTil : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {ETil vTil : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ} {t : ℝ}
    (hET_t : IsSmoothTorusVec (ETil t)) (hETt_t : IsSmoothTorusVec (vecTimeDeriv ETil t))
    (hvT_t : IsSmoothTorusVec (vTil t)) (hvTt_t : IsSmoothTorusVec (vecTimeDeriv vTil t))
    (hdiv_v : ∀ x, torusDiv (vTil t) x = 0) :
    -(lam ^ 2 * (2 * ∫ x : UnitAddTorus (Fin 3),
        torusDiv (fun y j ↦ vecTimeDeriv vTil t y j * torusDiv (ETil t) y +
          vTil t y j * torusDiv (vecTimeDeriv ETil t) y) x *
        torusDiv (vecTimeDeriv ETil t) x)) ≤
      (1 / 2 : ℝ) * lam ^ 2 * torusVecL2Sq (torusGrad (torusDiv (vecTimeDeriv ETil t))) +
        6 * sobolevProductConst * (weightedNormSq lam zTil ETil vTil t) ^ 2 := by
  let dET := torusDiv (ETil t)
  let dETt := torusDiv (vecTimeDeriv ETil t)
  have hdET := hET_t.torusDiv
  have hdETt := hETt_t.torusDiv
  have hF1_sm : IsSmoothTorusVec (fun y j ↦ dET y * vecTimeDeriv vTil t y j) :=
    hvTt_t.scalar_mul hdET
  have hF2_sm : IsSmoothTorusVec (fun y j ↦ dETt y * vTil t y j) :=
    hvT_t.scalar_mul hdETt
  have hsplit : (fun x ↦ torusDiv (fun y j ↦ vecTimeDeriv vTil t y j * dET y +
        vTil t y j * dETt y) x * dETt x) =
      fun x ↦ torusDiv (fun y j ↦ dET y * vecTimeDeriv vTil t y j) x * dETt x +
        torusDiv (fun y j ↦ dETt y * vTil t y j) x * dETt x := funext fun x ↦ by
    have hcomm : (fun y j ↦ vecTimeDeriv vTil t y j * dET y + vTil t y j * dETt y) =
        fun y j ↦ dET y * vecTimeDeriv vTil t y j + dETt y * vTil t y j :=
      funext fun y ↦ funext fun j ↦ by ring
    rw [hcomm, torusDiv_add hF1_sm hF2_sm x]; ring
  have hint_zero : ∫ x : UnitAddTorus (Fin 3),
      torusDiv (fun y j ↦ dETt y * vTil t y j) x * dETt x = 0 := by
    have heq : (fun x ↦ torusDiv (fun y j ↦ dETt y * vTil t y j) x * dETt x) =
        fun x ↦ vecDot (vTil t x) (torusGrad dETt x) * dETt x := funext fun x ↦ by
      rw [torusDiv_scalar_mul hdETt hvT_t x, hdiv_v x, mul_zero, zero_add, vecDot_comm]
    have hskew := integral_advect_scalar_mul hvT_t hdETt hdETt hdiv_v
    have hcomm : (fun x ↦ dETt x * vecDot (vTil t x) (torusGrad dETt x)) =
        fun x ↦ vecDot (vTil t x) (torusGrad dETt x) * dETt x := funext fun x ↦ mul_comm _ _
    rw [heq]; rw [hcomm] at hskew; linarith
  have hibp : ∫ x : UnitAddTorus (Fin 3),
      torusDiv (fun y j ↦ dET y * vecTimeDeriv vTil t y j) x * dETt x =
      -∫ x : UnitAddTorus (Fin 3),
        vecDot (torusGrad dETt x) (fun j ↦ dET x * vecTimeDeriv vTil t x j) := by
    have hcomm : (fun x ↦ torusDiv (fun y j ↦ dET y * vecTimeDeriv vTil t y j) x * dETt x) =
        fun x ↦ dETt x * torusDiv (fun y j ↦ dET y * vecTimeDeriv vTil t y j) x :=
      funext fun x ↦ mul_comm _ _
    rw [hcomm]; exact integral_mul_torusDiv hdETt hF1_sm
  have hint_eq : -(lam ^ 2 * (2 * ∫ x : UnitAddTorus (Fin 3),
        torusDiv (fun y j ↦ vecTimeDeriv vTil t y j * dET y + vTil t y j * dETt y) x *
        dETt x)) =
      2 * lam ^ 2 * ∫ x : UnitAddTorus (Fin 3),
        vecDot (torusGrad dETt x) (fun j ↦ dET x * vecTimeDeriv vTil t x j) := by
    rw [hsplit, integral_add (integrable_of_isSmoothTorus (hF1_sm.torusDiv.mul hdETt))
      (integrable_of_isSmoothTorus (hF2_sm.torusDiv.mul hdETt)), hint_zero, add_zero, hibp]
    ring
  have hy := integral_vecDot_le_eps_add hdETt.torusGrad hF1_sm (ε := (1 / 4 : ℝ)) (by norm_num)
  have h4 : (1 : ℝ) / (4 * (1 / 4 : ℝ)) = 1 := by norm_num
  rw [h4, one_mul] at hy
  have habs := (le_abs_self _).trans hy
  have hprod := sobolevProduct_scalar_vec_le hdET hvTt_t
  have hdET_W : lam ^ 2 * torusH1Sq dET ≤ 3 * weightedNormSq lam zTil ETil vTil t :=
    lam_sq_torusH1Sq_divE_le_three_weightedNormSq hET_t
  have hvt_W : torusVecH1Sq (vecTimeDeriv vTil t) ≤ weightedNormSq lam zTil ETil vTil t :=
    torusVecH1Sq_vt_le_weightedNormSq
  have hW_nn := weightedNormSq_nonneg lam zTil ETil vTil t
  have hsp := sobolevProductConst_pos.le
  have hmain_prod : 2 * lam ^ 2 * torusVecL2Sq (fun x j ↦ dET x * vecTimeDeriv vTil t x j) ≤
      6 * sobolevProductConst * (weightedNormSq lam zTil ETil vTil t) ^ 2 := by
    calc 2 * lam ^ 2 * torusVecL2Sq (fun x j ↦ dET x * vecTimeDeriv vTil t x j)
        ≤ 2 * lam ^ 2 * (sobolevProductConst * torusH1Sq dET *
            torusVecH1Sq (vecTimeDeriv vTil t)) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = 2 * sobolevProductConst * (lam ^ 2 * torusH1Sq dET) *
            torusVecH1Sq (vecTimeDeriv vTil t) := by ring
      _ ≤ 2 * sobolevProductConst * (3 * weightedNormSq lam zTil ETil vTil t) *
            weightedNormSq lam zTil ETil vTil t :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdET_W (by positivity)) hvt_W
            (torusVecH1Sq_nonneg _) (by positivity)
      _ = 6 * sobolevProductConst * (weightedNormSq lam zTil ETil vTil t) ^ 2 := by ring
  have hscale := mul_le_mul_of_nonneg_left habs (by positivity : 0 ≤ 2 * lam ^ 2)
  rw [hint_eq]
  linarith only [hscale, hmain_prod,
    show 2 * lam ^ 2 * ((1 / 4 : ℝ) * torusVecL2Sq (torusGrad dETt) +
        torusVecL2Sq (fun x j ↦ dET x * vecTimeDeriv vTil t x j)) =
      (1 / 2 : ℝ) * lam ^ 2 * torusVecL2Sq (torusGrad dETt) +
        2 * lam ^ 2 * torusVecL2Sq (fun x j ↦ dET x * vecTimeDeriv vTil t x j) by ring]

private structure LocalDivEtBgBounds (D : UnitAddTorus (Fin 3) → ℝ)
    (n p : ℝ → UnitAddTorus (Fin 3) → ℝ)
    (E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ) (T : ℝ) where
  B : ℝ
  hB : 1 ≤ B
  hgradD : ∀ x j, |torusGrad D x j| ≤ B
  hgradZ : ∀ t ∈ Set.Icc 0 T, ∀ x j, |torusGrad (totalDensity n p t) x j| ≤ B
  hZt : ∀ t ∈ Set.Icc 0 T, ∀ x, |timeDeriv (totalDensity n p) t x| ≤ B
  hgradZt : ∀ t ∈ Set.Icc 0 T, ∀ x j, |torusGrad (timeDeriv (totalDensity n p) t) x j| ≤ B
  hE : ∀ t ∈ Set.Icc 0 T, ∀ x j, |E t x j| ≤ B
  hdE : ∀ t ∈ Set.Icc 0 T, ∀ x, |torusDiv (E t) x| ≤ B
  hgraddE : ∀ t ∈ Set.Icc 0 T, ∀ x j, |torusGrad (torusDiv (E t)) x j| ≤ B
  hEt : ∀ t ∈ Set.Icc 0 T, ∀ x j, |vecTimeDeriv E t x j| ≤ B
  hdEt : ∀ t ∈ Set.Icc 0 T, ∀ x, |torusDiv (vecTimeDeriv E t) x| ≤ B
  hgraddEt : ∀ t ∈ Set.Icc 0 T, ∀ x j, |torusGrad (torusDiv (vecTimeDeriv E t)) x j| ≤ B
  hdEtt : ∀ t ∈ Set.Icc 0 T, ∀ x, |torusDiv (vecTimeDeriv (vecTimeDeriv E) t) x| ≤ B
  hdlapEt : ∀ t ∈ Set.Icc 0 T, ∀ x, |torusDiv (torusVecLaplacian (vecTimeDeriv E t)) x| ≤ B
  hv : ∀ t ∈ Set.Icc 0 T, ∀ x j, |v t x j| ≤ B
  hvt : ∀ t ∈ Set.Icc 0 T, ∀ x j, |vecTimeDeriv v t x j| ≤ B

private lemma get_localDivEtBgBounds {μ : ℝ} {D : UnitAddTorus (Fin 3) → ℝ} {T₀ : WithTop ℝ}
    {n p Φ press : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    {T : ℝ} (hT0 : 0 ≤ T) (hT : (T : WithTop ℝ) < T₀) :
    Nonempty (LocalDivEtBgBounds D n p E v T) := by
  have hDm := isSmoothOnTimeTorus_of_spatial T₀ hLim.smooth_D
  have hZ := hLim.smooth_n.totalDensity hLim.smooth_p
  obtain ⟨M1, _, h1⟩ := exists_uniform_vec_bound_on_Icc hT0 hT hDm.torusGrad
  obtain ⟨M2, _, h2⟩ := exists_uniform_vec_bound_on_Icc hT0 hT hZ.torusGrad
  obtain ⟨M3, _, h3⟩ := exists_uniform_bound_on_Icc hT0 hT hZ.timeDeriv
  obtain ⟨M4, _, h4⟩ := exists_uniform_vec_bound_on_Icc hT0 hT hZ.timeDeriv.torusGrad
  obtain ⟨M5, _, h5⟩ := exists_uniform_vec_bound_on_Icc hT0 hT hLim.smooth_E
  obtain ⟨M6, _, h6⟩ := exists_uniform_bound_on_Icc hT0 hT hLim.smooth_E.torusDiv
  obtain ⟨M7, _, h7⟩ := exists_uniform_vec_bound_on_Icc hT0 hT hLim.smooth_E.torusDiv.torusGrad
  obtain ⟨M8, _, h8⟩ := exists_uniform_vec_bound_on_Icc hT0 hT hLim.smooth_E.vecTimeDeriv
  obtain ⟨M9, _, h9⟩ := exists_uniform_bound_on_Icc hT0 hT hLim.smooth_E.vecTimeDeriv.torusDiv
  obtain ⟨M10, _, h10⟩ := exists_uniform_vec_bound_on_Icc hT0 hT
    hLim.smooth_E.vecTimeDeriv.torusDiv.torusGrad
  obtain ⟨M11, _, h11⟩ := exists_uniform_bound_on_Icc hT0 hT
    hLim.smooth_E.vecTimeDeriv.vecTimeDeriv.torusDiv
  obtain ⟨M12, _, h12⟩ := exists_uniform_bound_on_Icc hT0 hT
    hLim.smooth_E.vecTimeDeriv.torusVecLaplacian.torusDiv
  obtain ⟨M13, _, h13⟩ := exists_uniform_vec_bound_on_Icc hT0 hT hLim.smooth_v
  obtain ⟨M14, _, h14⟩ := exists_uniform_vec_bound_on_Icc hT0 hT hLim.smooth_v.vecTimeDeriv
  let B1 := max (max M1 M2) (max M3 M4)
  let B2 := max (max M5 M6) (max M7 M8)
  let B3 := max (max M9 M10) (max M11 M12)
  let B := max 1 (max (max B1 B2) (max B3 (max M13 M14)))
  have hB1 : B1 ≤ B :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right 1 _)
  have hB2 : B2 ≤ B :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right 1 _)
  have hB3 : B3 ≤ B :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right 1 _)
  have hB4 : max M13 M14 ≤ B :=
    le_trans (le_max_right B3 (max M13 M14))
      ((le_max_right (max B1 B2) (max B3 (max M13 M14))).trans
        (le_max_right 1 (max (max B1 B2) (max B3 (max M13 M14)))))
  have ht0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT0⟩
  exact ⟨⟨B, le_max_left _ _,
    fun x j ↦ (h1 0 ht0 x j).trans ((le_max_left M1 M2).trans ((le_max_left _ _).trans hB1)),
    fun t ht x j ↦ (h2 t ht x j).trans ((le_max_right M1 M2).trans ((le_max_left _ _).trans hB1)),
    fun t ht x ↦ (h3 t ht x).trans ((le_max_left M3 M4).trans ((le_max_right _ _).trans hB1)),
    fun t ht x j ↦ (h4 t ht x j).trans ((le_max_right M3 M4).trans ((le_max_right _ _).trans hB1)),
    fun t ht x j ↦ (h5 t ht x j).trans ((le_max_left M5 M6).trans ((le_max_left _ _).trans hB2)),
    fun t ht x ↦ (h6 t ht x).trans ((le_max_right M5 M6).trans ((le_max_left _ _).trans hB2)),
    fun t ht x j ↦ (h7 t ht x j).trans ((le_max_left M7 M8).trans ((le_max_right _ _).trans hB2)),
    fun t ht x j ↦ (h8 t ht x j).trans ((le_max_right M7 M8).trans ((le_max_right _ _).trans hB2)),
    fun t ht x ↦ (h9 t ht x).trans ((le_max_left M9 M10).trans ((le_max_left _ _).trans hB3)),
    fun t ht x j ↦ (h10 t ht x j).trans ((le_max_right M9 M10).trans ((le_max_left _ _).trans hB3)),
    fun t ht x ↦ (h11 t ht x).trans ((le_max_left M11 M12).trans ((le_max_right _ _).trans hB3)),
    fun t ht x ↦ (h12 t ht x).trans ((le_max_right M11 M12).trans ((le_max_right _ _).trans hB3)),
    fun t ht x j ↦ (h13 t ht x j).trans ((le_max_left _ _).trans hB4),
    fun t ht x j ↦ (h14 t ht x j).trans ((le_max_right _ _).trans hB4)⟩⟩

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

end DivElectricTimeHelpers

/-! ### 2. Electric-Divergence Time-Derivative Differential Inequality (eq. (2.73)) -/

section DivElectricTimeDifferentialInequality

private lemma divEt_combine_terms_le {κ₀ B C1 lam sE sZ sV gdE W Q1
    h0 h1 h2 h3 h4 h5 h6 : ℝ}
    (hκ₀ : 0 < κ₀) (hB1 : 1 ≤ B) (hC1 : 0 ≤ C1) (hlam : 0 ≤ lam)
    (hsE : 0 ≤ sE) (hsZ : 0 ≤ sZ) (hsV : 0 ≤ sV) (hgdE : 0 ≤ gdE)
    (hW : 0 ≤ W) (hQ1 : 0 ≤ Q1)
    (bh0 : h0 ≤ 12 * B ^ 2 * sE)
    (bh1 : h1 ≤ 4 * B ^ 2 * C1 * lam ^ 4)
    (bh2 : h2 ≤ 12 * B ^ 2 * sZ)
    (bh3 : h3 ≤ 3 * B ^ 2 * sV)
    (bh4 : h4 ≤ lam ^ 4 * (12 * B ^ 2 * sV + 72 * B ^ 4 * C1))
    (bh5 : h5 ≤ lam ^ 4 * (3 * B ^ 2 * gdE))
    (bh6 : h6 ≤ (12 * sobolevSupConst + 12 * sobolevProductConst) * W * Q1) :
    (8 / κ₀) * (h0 + h1 + h2 + h3 + h4 + h5 + h6) ≤
      ((8 / κ₀) * (12 * B ^ 2 + 76 * B ^ 4 * C1 +
        12 * sobolevSupConst + 12 * sobolevProductConst) + 6 * sobolevProductConst + 1) *
        (sE + sZ + sV + lam ^ 4 * (sV + gdE) + W * Q1 + lam ^ 4) := by
  let K := (8 / κ₀) * (12 * B ^ 2 + 76 * B ^ 4 * C1 +
    12 * sobolevSupConst + 12 * sobolevProductConst) + 6 * sobolevProductConst + 1
  change (8 / κ₀) * (h0 + h1 + h2 + h3 + h4 + h5 + h6) ≤
    K * (sE + sZ + sV + lam ^ 4 * (sV + gdE) + W * Q1 + lam ^ 4)
  have h8κ : 0 ≤ 8 / κ₀ := by positivity
  have hB2 : 0 ≤ B ^ 2 := sq_nonneg B
  have hlam4 : 0 ≤ lam ^ 4 := pow_nonneg hlam 4
  have hsp := sobolevProductConst_pos.le; have hss := sobolevSupConst_pos.le
  have hB2_le_B4 : B ^ 2 ≤ B ^ 4 := by
    have h1 : 1 ≤ B ^ 2 := by nlinarith
    have h4 : B ^ 4 = B ^ 2 * B ^ 2 := by ring
    nlinarith
  have hKa : (8 / κ₀) * (12 * B ^ 2) ≤ K := by
    have hpos : 0 ≤ 76 * B ^ 4 * C1 + 12 * sobolevSupConst + 12 * sobolevProductConst := by
      positivity
    have hle : 12 * B ^ 2 ≤ 12 * B ^ 2 + 76 * B ^ 4 * C1 +
        12 * sobolevSupConst + 12 * sobolevProductConst := by linarith only [hpos]
    have hm := mul_le_mul_of_nonneg_left hle h8κ
    dsimp only [K]; linarith only [hm, hsp]
  have hKb : (8 / κ₀) * (76 * B ^ 4 * C1) ≤ K := by
    have hpos : 0 ≤ 12 * B ^ 2 + 12 * sobolevSupConst + 12 * sobolevProductConst := by positivity
    have hle : 76 * B ^ 4 * C1 ≤ 12 * B ^ 2 + 76 * B ^ 4 * C1 +
        12 * sobolevSupConst + 12 * sobolevProductConst := by linarith only [hpos]
    have hm := mul_le_mul_of_nonneg_left hle h8κ
    dsimp only [K]; linarith only [hm, hsp]
  have hKc : (8 / κ₀) * (12 * sobolevSupConst + 12 * sobolevProductConst) ≤ K := by
    have hpos : 0 ≤ 12 * B ^ 2 + 76 * B ^ 4 * C1 := by positivity
    have hle : 12 * sobolevSupConst + 12 * sobolevProductConst ≤
        12 * B ^ 2 + 76 * B ^ 4 * C1 + 12 * sobolevSupConst + 12 * sobolevProductConst := by
      linarith only [hpos]
    have hm := mul_le_mul_of_nonneg_left hle h8κ
    dsimp only [K]; linarith only [hm, hsp]
  have hsum : h0 + h1 + h2 + h3 + h4 + h5 + h6 ≤
      12 * B ^ 2 * (sE + sZ + sV + lam ^ 4 * (sV + gdE)) +
      (12 * sobolevSupConst + 12 * sobolevProductConst) * (W * Q1) +
      76 * B ^ 4 * C1 * lam ^ 4 := by
    have ha3 : 3 * B ^ 2 * sV ≤ 12 * B ^ 2 * sV :=
      mul_le_mul_of_nonneg_right (by linarith) hsV
    have ha45 : h4 + h5 ≤ 12 * B ^ 2 * (lam ^ 4 * (sV + gdE)) + 72 * B ^ 4 * C1 * lam ^ 4 := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (show 12 * sV + 3 * gdE ≤ 12 * (sV + gdE) by linarith) hB2)
        hlam4
      linarith [show lam ^ 4 * (12 * B ^ 2 * sV + 72 * B ^ 4 * C1) + lam ^ 4 * (3 * B ^ 2 * gdE) =
        lam ^ 4 * (B ^ 2 * (12 * sV + 3 * gdE)) + 72 * B ^ 4 * C1 * lam ^ 4 by ring,
        show 12 * B ^ 2 * (lam ^ 4 * (sV + gdE)) = lam ^ 4 * (B ^ 2 * (12 * (sV + gdE))) by ring]
    have ha1 : h1 + 72 * B ^ 4 * C1 * lam ^ 4 ≤ 76 * B ^ 4 * C1 * lam ^ 4 := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hB2_le_B4 (by norm_num : (0 : ℝ) ≤ 4))
        (mul_nonneg hC1 hlam4)
      linarith [show 4 * B ^ 2 * C1 * lam ^ 4 = 4 * B ^ 2 * (C1 * lam ^ 4) by ring,
        show 4 * B ^ 4 * (C1 * lam ^ 4) + 72 * B ^ 4 * C1 * lam ^ 4 =
          76 * B ^ 4 * C1 * lam ^ 4 by ring]
    linarith [show 12 * B ^ 2 * (sE + sZ + sV + lam ^ 4 * (sV + gdE)) =
      12 * B ^ 2 * sE + 12 * B ^ 2 * sZ + 12 * B ^ 2 * sV +
        12 * B ^ 2 * (lam ^ 4 * (sV + gdE)) by ring,
      show (12 * sobolevSupConst + 12 * sobolevProductConst) * (W * Q1) =
        (12 * sobolevSupConst + 12 * sobolevProductConst) * W * Q1 by ring]
  have hmul := mul_le_mul_of_nonneg_left hsum h8κ
  have ht1 := mul_le_mul_of_nonneg_right hKa
    (show 0 ≤ sE + sZ + sV + lam ^ 4 * (sV + gdE) by positivity)
  have ht2 := mul_le_mul_of_nonneg_right hKc (mul_nonneg hW hQ1)
  have ht4 := mul_le_mul_of_nonneg_right hKb hlam4
  linarith [show (8 / κ₀) * (12 * B ^ 2 * (sE + sZ + sV + lam ^ 4 * (sV + gdE)) +
      (12 * sobolevSupConst + 12 * sobolevProductConst) * (W * Q1) + 76 * B ^ 4 * C1 * lam ^ 4) =
    ((8 / κ₀) * (12 * B ^ 2)) * (sE + sZ + sV + lam ^ 4 * (sV + gdE)) +
    ((8 / κ₀) * (12 * sobolevSupConst + 12 * sobolevProductConst)) * (W * Q1) +
    ((8 / κ₀) * (76 * B ^ 4 * C1)) * lam ^ 4 by ring,
    show K * (sE + sZ + sV + lam ^ 4 * (sV + gdE) + W * Q1 + lam ^ 4) =
      K * (sE + sZ + sV + lam ^ 4 * (sV + gdE)) + K * (W * Q1) + K * lam ^ 4 by ring]

private lemma divEt_h0_le {Z : UnitAddTorus (Fin 3) → ℝ} {Zt : UnitAddTorus (Fin 3) → ℝ}
    {ET ETt : UnitAddTorus (Fin 3) → Fin 3 → ℝ} {B : ℝ}
    (hZ : IsSmoothTorus Z) (hZt : IsSmoothTorus Zt)
    (hET : IsSmoothTorusVec ET) (hETt : IsSmoothTorusVec ETt)
    (bZt : ∀ x, |Zt x| ≤ B) (bgradZt : ∀ x j, |torusGrad Zt x j| ≤ B)
    (bgradZ : ∀ x j, |torusGrad Z x j| ≤ B) :
    torusL2Sq (fun x ↦ -torusDiv (fun y j ↦ Zt y * ET y j) x -
        vecDot (torusGrad Z x) (ETt x)) ≤
      12 * B ^ 2 * (torusVecL2Sq ET + torusVecL2Sq ETt + torusL2Sq (torusDiv ET)) := by
  have heq : (fun x ↦ -torusDiv (fun y j ↦ Zt y * ET y j) x - vecDot (torusGrad Z x) (ETt x)) =
      fun x ↦ -(Zt x * torusDiv ET x + vecDot (torusGrad Zt x) (ET x) +
        vecDot (torusGrad Z x) (ETt x)) := funext fun x ↦ by
    rw [torusDiv_scalar_mul hZt hET x]; ring
  rw [heq, torusL2Sq_neg]
  have ha := torusL2Sq_add3_le (hZt.mul hET.torusDiv)
    (hZt.torusGrad.vecDot hET) (hZ.torusGrad.vecDot hETt)
  have hb1 := torusL2Sq_mul_le_sup_mul hZt hET.torusDiv bZt
  have hb2 := torusL2Sq_vecDot_le_sup_mul hZt.torusGrad hET bgradZt
  have hb3 := torusL2Sq_vecDot_le_sup_mul hZ.torusGrad hETt bgradZ
  have hB2 : 0 ≤ B ^ 2 := sq_nonneg B
  have := torusVecL2Sq_nonneg ET; have := torusVecL2Sq_nonneg ETt
  have := torusL2Sq_nonneg (torusDiv ET)
  nlinarith

private lemma divEt_h2_le {z zt : UnitAddTorus (Fin 3) → ℝ}
    {E Et : UnitAddTorus (Fin 3) → Fin 3 → ℝ} {B : ℝ}
    (hz : IsSmoothTorus z) (hzt : IsSmoothTorus zt)
    (hE : IsSmoothTorusVec E) (hEt : IsSmoothTorusVec Et)
    (bdE : ∀ x, |torusDiv E x| ≤ B) (bE : ∀ x j, |E x j| ≤ B)
    (bdEt : ∀ x, |torusDiv Et x| ≤ B) (bEt : ∀ x j, |Et x j| ≤ B) :
    torusL2Sq (fun x ↦ -torusDiv (fun y j ↦ zt y * E y j + z y * Et y j) x) ≤
      12 * B ^ 2 * (torusL2Sq z + torusL2Sq zt +
        torusVecL2Sq (torusGrad z) + torusVecL2Sq (torusGrad zt)) := by
  have heq : (fun x ↦ -torusDiv (fun y j ↦ zt y * E y j + z y * Et y j) x) =
      fun x ↦ -(torusDiv E x * zt x + vecDot (torusGrad zt x) (E x) +
        torusDiv Et x * z x + vecDot (torusGrad z x) (Et x)) := funext fun x ↦ by
    rw [torusDiv_add (hE.scalar_mul hzt) (hEt.scalar_mul hz) x,
      torusDiv_scalar_mul hzt hE x, torusDiv_scalar_mul hz hEt x]; ring
  rw [heq, torusL2Sq_neg]
  have ha := torusL2Sq_add4_le (hE.torusDiv.mul hzt) (hzt.torusGrad.vecDot hE)
    (hEt.torusDiv.mul hz) (hz.torusGrad.vecDot hEt)
  have hb1 := torusL2Sq_mul_le_sup_mul hE.torusDiv hzt bdE
  have hb2 := torusL2Sq_vecDot_comm_sup_mul hzt.torusGrad hE bE
  have hb3 := torusL2Sq_mul_le_sup_mul hEt.torusDiv hz bdEt
  have hb4 := torusL2Sq_vecDot_comm_sup_mul hz.torusGrad hEt bEt
  have hB2 : 0 ≤ B ^ 2 := sq_nonneg B
  have := torusL2Sq_nonneg z; have := torusL2Sq_nonneg zt
  have := torusVecL2Sq_nonneg (torusGrad z); have := torusVecL2Sq_nonneg (torusGrad zt)
  nlinarith

private lemma divEt_h4_le {lam B : ℝ} (hB_nn : 0 ≤ B)
    {dE dEt : UnitAddTorus (Fin 3) → ℝ}
    {vT vTt v vt : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hdE : IsSmoothTorus dE) (hdEt : IsSmoothTorus dEt)
    (hvT : IsSmoothTorusVec vT) (hvTt : IsSmoothTorusVec vTt)
    (hv : IsSmoothTorusVec v) (hvt : IsSmoothTorusVec vt)
    (hdiv_vT : ∀ x, torusDiv vT x = 0) (hdiv_vTt : ∀ x, torusDiv vTt x = 0)
    (hdiv_v : ∀ x, torusDiv v x = 0) (hdiv_vt : ∀ x, torusDiv vt x = 0)
    (bgraddE : ∀ x j, |torusGrad dE x j| ≤ B) (bgraddEt : ∀ x j, |torusGrad dEt x j| ≤ B)
    (bv : ∀ x j, |v x j| ≤ B) (bvt : ∀ x j, |vt x j| ≤ B) :
    torusL2Sq (fun x ↦ -lam ^ 2 * torusDiv (fun y j ↦
        dE y * vTt y j + dEt y * vT y j + dE y * vt y j + dEt y * v y j) x) ≤
      lam ^ 4 * (12 * B ^ 2 * (torusVecL2Sq vT + torusVecL2Sq vTt) +
        72 * B ^ 4 * torusL2Sq (fun _ ↦ 1)) := by
  let q₁ : UnitAddTorus (Fin 3) → ℝ := fun x ↦ vecDot (vTt x) (torusGrad dE x)
  let q₂ : UnitAddTorus (Fin 3) → ℝ := fun x ↦ vecDot (vT x) (torusGrad dEt x)
  let q₃ : UnitAddTorus (Fin 3) → ℝ := fun x ↦ vecDot (vt x) (torusGrad dE x)
  let q₄ : UnitAddTorus (Fin 3) → ℝ := fun x ↦ vecDot (v x) (torusGrad dEt x)
  have hq₁_sm : IsSmoothTorus q₁ := hvTt.vecDot hdE.torusGrad
  have hq₂_sm : IsSmoothTorus q₂ := hvT.vecDot hdEt.torusGrad
  have hq₃_sm : IsSmoothTorus q₃ := hvt.vecDot hdE.torusGrad
  have hq₄_sm : IsSmoothTorus q₄ := hv.vecDot hdEt.torusGrad
  have heq : (fun x ↦ -lam ^ 2 * torusDiv (fun y j ↦
        dE y * vTt y j + dEt y * vT y j + dE y * vt y j + dEt y * v y j) x) =
      fun x ↦ (-lam ^ 2) * (q₁ x + q₂ x + q₃ x + q₄ x) := funext fun x ↦ by
    dsimp only [q₁, q₂, q₃, q₄]
    have hs1 := (hvTt.scalar_mul hdE).add (hvT.scalar_mul hdEt)
    rw [torusDiv_add (hs1.add (hvt.scalar_mul hdE)) (hv.scalar_mul hdEt) x,
      torusDiv_add hs1 (hvt.scalar_mul hdE) x,
      torusDiv_add (hvTt.scalar_mul hdE) (hvT.scalar_mul hdEt) x,
      torusDiv_scalar_mul hdE hvTt x, hdiv_vTt x,
      torusDiv_scalar_mul hdEt hvT x, hdiv_vT x,
      torusDiv_scalar_mul hdE hvt x, hdiv_vt x,
      torusDiv_scalar_mul hdEt hv x, hdiv_v x,
      vecDot_comm (torusGrad dE x) (vTt x), vecDot_comm (torusGrad dEt x) (vT x),
      vecDot_comm (torusGrad dE x) (vt x), vecDot_comm (torusGrad dEt x) (v x)]
    ring
  rw [heq, torusL2Sq_const_mul (-lam ^ 2) _, show (-lam ^ 2) ^ 2 = lam ^ 4 by ring]
  refine mul_le_mul_of_nonneg_left ?_
    (by rw [show lam ^ 4 = (lam ^ 2) ^ 2 by ring]; exact sq_nonneg _)
  have ha := torusL2Sq_add4_le hq₁_sm hq₂_sm hq₃_sm hq₄_sm
  have hb₁ : torusL2Sq q₁ ≤ 3 * B ^ 2 * torusVecL2Sq vTt :=
    torusL2Sq_vecDot_comm_sup_mul hvTt hdE.torusGrad bgraddE
  have hb₂ : torusL2Sq q₂ ≤ 3 * B ^ 2 * torusVecL2Sq vT :=
    torusL2Sq_vecDot_comm_sup_mul hvT hdEt.torusGrad bgraddEt
  have hpt₃ : ∀ x, |q₃ x| ≤ 3 * B ^ 2 := fun x ↦ by
    simp only [q₃, vecDot_apply, Fin.sum_univ_three]
    have hm : ∀ j : Fin 3, |vt x j * torusGrad dE x j| ≤ B ^ 2 := fun j ↦ by
      rw [abs_mul, sq]; exact mul_le_mul (bvt x j) (bgraddE x j) (abs_nonneg _) hB_nn
    linarith [abs_add_le (vt x 0 * torusGrad dE x 0 + vt x 1 * torusGrad dE x 1)
        (vt x 2 * torusGrad dE x 2),
      abs_add_le (vt x 0 * torusGrad dE x 0) (vt x 1 * torusGrad dE x 1), hm 0, hm 1, hm 2]
  have hpt₄ : ∀ x, |q₄ x| ≤ 3 * B ^ 2 := fun x ↦ by
    simp only [q₄, vecDot_apply, Fin.sum_univ_three]
    have hm : ∀ j : Fin 3, |v x j * torusGrad dEt x j| ≤ B ^ 2 := fun j ↦ by
      rw [abs_mul, sq]; exact mul_le_mul (bv x j) (bgraddEt x j) (abs_nonneg _) hB_nn
    linarith [abs_add_le (v x 0 * torusGrad dEt x 0 + v x 1 * torusGrad dEt x 1)
        (v x 2 * torusGrad dEt x 2),
      abs_add_le (v x 0 * torusGrad dEt x 0) (v x 1 * torusGrad dEt x 1), hm 0, hm 1, hm 2]
  have hb₃ := torusL2Sq_le_sup_sq hq₃_sm hpt₃
  have hb₄ := torusL2Sq_le_sup_sq hq₄_sm hpt₄
  rw [show (3 * B ^ 2) ^ 2 * torusL2Sq (fun _ ↦ 1) = 9 * B ^ 4 * torusL2Sq (fun _ ↦ 1) by ring]
    at hb₃ hb₄
  linarith only [ha, hb₁, hb₂, hb₃, hb₄]

/-- High-order time-derivative differential energy inequality for `λ² ‖div (∂_t Ẽ^λ)(t)‖²_{L²}`
with coercivity `(3 / 2) λ² ‖∇ div (∂_t Ẽ^λ)(t)‖²_{L²} + κ₀ ‖div (∂_t Ẽ^λ)(t)‖²_{L²}` and
constant `K > 0` independent of `λ` and `t` (eq. (2.73)). -/
theorem err_div_electric_timeDeriv_deriv_le
    {μ κ₀ : ℝ} {D : UnitAddTorus (Fin 3) → ℝ} {T₀ : WithTop ℝ}
    {n p Φ press : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    (hκ₀ : ∀ s ∈ timeInterval T₀, ∀ x, κ₀ ≤ n s x + p s x)
    (hκ₀_pos : 0 < κ₀)
    {T : ℝ} (hT0 : 0 ≤ T) (hT_lim : (T : WithTop ℝ) < T₀) :
    ∃ K > 0,
      ∀ {lam : ℝ} {TStar : WithTop ℝ}
        {nLam pLam ΦLam pressLam : ℝ → UnitAddTorus (Fin 3) → ℝ}
        {ELam vLam : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ},
        IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam →
        (T : WithTop ℝ) < min T₀ TStar →
        ∀ t ∈ Set.Icc 0 T,
          lam ^ 2 * (2 * ∫ x : UnitAddTorus (Fin 3),
              torusDiv (vecTimeDeriv (errVec ELam E) t) x *
                torusDiv (vecTimeDeriv (vecTimeDeriv (errVec ELam E)) t) x) +
            (3 / 2 : ℝ) * lam ^ 2 *
              torusVecL2Sq (torusGrad (torusDiv (vecTimeDeriv (errVec ELam E) t))) +
            κ₀ * torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t)) ≤
          K * (torusVecL2Sq (errVec ELam E t) +
            torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
            torusL2Sq (torusDiv (errVec ELam E t))) +
          K * (torusL2Sq (errTotalDensity nLam pLam n p t) +
            torusL2Sq (timeDeriv (errTotalDensity nLam pLam n p) t) +
            torusVecL2Sq (torusGrad (errTotalDensity nLam pLam n p t)) +
            torusVecL2Sq (torusGrad (timeDeriv (errTotalDensity nLam pLam n p) t))) +
          K * (torusVecL2Sq (errVec vLam v t) +
            torusVecL2Sq (vecTimeDeriv (errVec vLam v) t)) +
          K * lam ^ 4 * (torusVecL2Sq (errVec vLam v t) +
            torusVecL2Sq (vecTimeDeriv (errVec vLam v) t) +
            torusVecL2Sq (torusGrad (torusDiv (errVec ELam E t)))) +
          K * (weightedNormSq lam (errTotalDensity nLam pLam n p)
            (errVec ELam E) (errVec vLam v) t) ^ 2 +
          K * weightedNormSq lam (errTotalDensity nLam pLam n p)
              (errVec ELam E) (errVec vLam v) t *
            (torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t)) +
              torusH2Sq (timeDeriv (errTotalDensity nLam pLam n p) t) +
              torusVecH1Sq (vecTimeDeriv (errVec ELam E) t) +
              torusVecH1Sq (torusGrad (timeDeriv (errTotalDensity nLam pLam n p) t))) +
          K * lam ^ 4 := by
  obtain ⟨bg⟩ := get_localDivEtBgBounds hLim hT0 hT_lim
  let B := bg.B
  have hB_nn : 0 ≤ B := le_trans zero_le_one bg.hB
  let C1 := torusL2Sq (fun _ ↦ 1)
  let K := (8 / κ₀) * (12 * B ^ 2 + 76 * B ^ 4 * C1 +
    12 * sobolevSupConst + 12 * sobolevProductConst) + 6 * sobolevProductConst + 1
  have hK_pos : 0 < K := by
    have : 0 ≤ C1 := torusL2Sq_nonneg _
    have := sobolevSupConst_pos; have := sobolevProductConst_pos
    dsimp only [K]; positivity
  refine ⟨K, hK_pos, ?_⟩
  intro lam TStar nLam pLam ΦLam pressLam ELam vLam hSol hT t ht
  have ht_min : t ∈ timeInterval (min T₀ TStar) := Icc_subset_timeInterval hT ht
  obtain ⟨ht0, _⟩ := mem_timeInterval_min_iff.1 ht_min
  let zTil := errTotalDensity nLam pLam n p
  let ETil := errVec ELam E
  let vTil := errVec vLam v
  let Z := totalDensity n p
  let dETt := torusDiv (vecTimeDeriv ETil t)
  have hz_sm := isSmoothOnTimeTorus_errTotalDensity hSol.smooth_nLam hSol.smooth_pLam
    hLim.smooth_n hLim.smooth_p
  have hET_sm := isSmoothVecOnTimeTorus_errVec hSol.smooth_ELam hLim.smooth_E
  have hvT_sm := isSmoothVecOnTimeTorus_errVec hSol.smooth_vLam hLim.smooth_v
  have hEm := hLim.smooth_E.mono (min_le_left T₀ TStar)
  have hvm := hLim.smooth_v.mono (min_le_left T₀ TStar)
  have hZm := (hLim.smooth_n.totalDensity hLim.smooth_p).mono (min_le_left T₀ TStar)
  have hz_t := hz_sm.at_time ht_min
  have hzt_t := hz_sm.timeDeriv.at_time ht_min
  have hET_t := hET_sm.at_time ht_min
  have hETt_t := hET_sm.vecTimeDeriv.at_time ht_min
  have hdETt_sm := hETt_t.torusDiv
  have hvT_t := hvT_sm.at_time ht_min
  have hvTt_t := hvT_sm.vecTimeDeriv.at_time ht_min
  have hE_t := hLim.smooth_E.at_time ht0
  have hEt_t := hLim.smooth_E.vecTimeDeriv.at_time ht0
  have hv_t := hLim.smooth_v.at_time ht0
  have hvt_t := hLim.smooth_v.vecTimeDeriv.at_time ht0
  have hZ_t := (hLim.smooth_n.totalDensity hLim.smooth_p).at_time ht0
  have hZt_t := (hLim.smooth_n.totalDensity hLim.smooth_p).timeDeriv.at_time ht0
  have hD_sm := hLim.smooth_D
  let h : Fin 7 → UnitAddTorus (Fin 3) → ℝ := fun i ↦ match i with
    | 0 => fun x ↦ -torusDiv (fun y j ↦ timeDeriv Z t y * ETil t y j) x -
        vecDot (torusGrad (Z t) x) (vecTimeDeriv ETil t x)
    | 1 => fun x ↦ -lam ^ 2 * torusDiv (vecTimeDeriv (fun s y j ↦
        vecTimeDeriv E s y j - torusVecLaplacian (E s) y j) t) x
    | 2 => fun x ↦ -torusDiv (vecTimeDeriv (fun s y j ↦ zTil s y * E s y j) t) x
    | 3 => fun x ↦ torusDiv (fun y j ↦ D y * vecTimeDeriv vTil t y j) x
    | 4 => fun x ↦ -lam ^ 2 * torusDiv (vecTimeDeriv (fun s y j ↦
        torusDiv (E s) y * vTil s y j + torusDiv (E s) y * v s y j) t) x
    | 5 => fun x ↦ -lam ^ 2 * torusDiv (fun y j ↦
        torusDiv (ETil t) y * vecTimeDeriv v t y j) x
    | 6 => fun x ↦ -torusDiv (vecTimeDeriv (fun s y j ↦ zTil s y * ETil s y j) t) x
  have hh_sm : ∀ i : Fin 7, IsSmoothTorus (h i) := fun i ↦ by
    fin_cases i
    · exact (hET_t.scalar_mul hZt_t).torusDiv.neg.sub (hZ_t.torusGrad.vecDot hETt_t)
    · exact (hEm.vecTimeDeriv.sub hEm.torusVecLaplacian).vecTimeDeriv.at_time ht_min
        |>.torusDiv.smul (-lam ^ 2)
    · exact (hEm.scalar_mul hz_sm).vecTimeDeriv.at_time ht_min |>.torusDiv.neg
    · exact (hvTt_t.scalar_mul hD_sm).torusDiv
    · exact ((hvT_sm.scalar_mul hEm.torusDiv).add
        (hvm.scalar_mul hEm.torusDiv)).vecTimeDeriv.at_time ht_min |>.torusDiv.smul (-lam ^ 2)
    · exact (hvt_t.scalar_mul hET_t.torusDiv).torusDiv.smul (-lam ^ 2)
    · exact (hET_sm.scalar_mul hz_sm).vecTimeDeriv.at_time ht_min |>.torusDiv.neg
  have htr_zero : ∫ x : UnitAddTorus (Fin 3),
      torusDiv (fun y j ↦ v t y j * dETt y) x * dETt x = 0 := by
    have hcomm_fn : (fun y j ↦ v t y j * dETt y) = fun y j ↦ dETt y * v t y j :=
      funext fun y ↦ funext fun j ↦ mul_comm _ _
    have heq : (fun x ↦ torusDiv (fun y j ↦ v t y j * dETt y) x * dETt x) =
        fun x ↦ vecDot (v t x) (torusGrad dETt x) * dETt x := funext fun x ↦ by
      rw [hcomm_fn, torusDiv_scalar_mul hdETt_sm hv_t x, hLim.div_vel_eq ht0 x, mul_zero,
        zero_add, vecDot_comm]
    have hskew := integral_advect_scalar_mul hv_t hdETt_sm hdETt_sm (hLim.div_vel_eq ht0)
    have hcomm : (fun x ↦ dETt x * vecDot (v t x) (torusGrad dETt x)) =
        fun x ↦ vecDot (v t x) (torusGrad dETt x) * dETt x := funext fun x ↦ mul_comm _ _
    rw [heq]; rw [hcomm] at hskew; linarith
  have hlap_dir : ∫ x, (-torusDiv (torusGrad dETt) x) * dETt x = torusVecL2Sq (torusGrad dETt) := by
    have heq : (fun x ↦ (-torusDiv (torusGrad dETt) x) * dETt x) =
        fun x ↦ dETt x * (-torusLaplacian dETt x) := funext fun x ↦ by
      rw [torusDiv_torusGrad]; ring
    rw [heq, integral_self_mul_neg_torusLaplacian hdETt_sm]
  have hpde : ∀ x,
      (lam ^ 2 * torusDiv (vecTimeDeriv (vecTimeDeriv ETil) t) x +
        lam ^ 2 * (-torusDiv (torusGrad dETt) x) + Z t x * dETt x) * dETt x =
      (∑ i : Fin 7, h i x * dETt x) -
        lam ^ 2 * (torusDiv (fun y j ↦ v t y j * dETt y) x * dETt x) -
        lam ^ 2 * (torusDiv (fun y j ↦ vecTimeDeriv vTil t y j * torusDiv (ETil t) y +
          vTil t y j * dETt y) x * dETt x) := fun x ↦ by
    have hred := reduced_err_electric_timeDeriv_eq hSol hLim ht_min x
    have hdt_comm : timeDeriv (fun s ↦ torusDiv (vecTimeDeriv ETil s)) t x =
        torusDiv (vecTimeDeriv (vecTimeDeriv ETil) t) x :=
      timeDeriv_torusDiv hET_sm.vecTimeDeriv ht_min x
    have hZE_dt : torusDiv (vecTimeDeriv (fun s y j ↦ Z s y * ETil s y j) t) x =
        torusDiv (fun y j ↦ timeDeriv Z t y * ETil t y j) x +
          Z t x * dETt x + vecDot (torusGrad (Z t) x) (vecTimeDeriv ETil t x) := by
      have hvec : vecTimeDeriv (fun s y j ↦ Z s y * ETil s y j) t =
          fun y j ↦ timeDeriv Z t y * ETil t y j + Z t y * vecTimeDeriv ETil t y j :=
        funext fun y ↦ funext fun j ↦ vecTimeDeriv_scalar_mul hZm hET_sm ht_min y j
      dsimp only [zTil, ETil, vTil, Z, dETt] at hvec ⊢
      rw [hvec, torusDiv_add (hET_t.scalar_mul hZt_t) (hETt_t.scalar_mul hZ_t) x,
        torusDiv_scalar_mul hZ_t hETt_t x]
      ring
    have hcomm_e : (fun s y j ↦ errVec vLam v s y j * torusDiv (E s) y +
          v s y j * torusDiv (E s) y) =
        fun s y j ↦ torusDiv (E s) y * errVec vLam v s y j + torusDiv (E s) y * v s y j :=
      funext fun s ↦ funext fun y ↦ funext fun j ↦ by ring
    have hlast : torusDiv (vecTimeDeriv (fun s y j ↦
          vTil s y j * torusDiv (ETil s) y + v s y j * torusDiv (ETil s) y) t) x =
        torusDiv (fun y j ↦ vecTimeDeriv vTil t y j * torusDiv (ETil t) y +
          vTil t y j * dETt y) x +
        torusDiv (fun y j ↦ torusDiv (ETil t) y * vecTimeDeriv v t y j) x +
        torusDiv (fun y j ↦ v t y j * dETt y) x := by
      have hvec : vecTimeDeriv (fun s y j ↦
            vTil s y j * torusDiv (ETil s) y + v s y j * torusDiv (ETil s) y) t =
          fun y j ↦ (torusDiv (ETil t) y * vecTimeDeriv vTil t y j + dETt y * vTil t y j) +
            torusDiv (ETil t) y * vecTimeDeriv v t y j + dETt y * v t y j :=
        funext fun y ↦ funext fun j ↦ by
          have hc : (fun s q k ↦ vTil s q k * torusDiv (ETil s) q +
                v s q k * torusDiv (ETil s) q) =
              fun s q k ↦ torusDiv (ETil s) q * vTil s q k + torusDiv (ETil s) q * v s q k :=
            funext fun s ↦ funext fun q ↦ funext fun k ↦ by ring
          rw [hc, vecTimeDeriv_add (hvT_sm.scalar_mul hET_sm.torusDiv)
              (hvm.scalar_mul hET_sm.torusDiv) ht_min y j,
            vecTimeDeriv_scalar_mul hET_sm.torusDiv hvT_sm ht_min y j,
            vecTimeDeriv_scalar_mul hET_sm.torusDiv hvm ht_min y j,
            timeDeriv_torusDiv hET_sm ht_min y]
          dsimp only [dETt]; ring
      have hswap1 : (fun y j ↦ torusDiv (ETil t) y * vecTimeDeriv vTil t y j +
            dETt y * vTil t y j) =
          fun y j ↦ vecTimeDeriv vTil t y j * torusDiv (ETil t) y +
            vTil t y j * dETt y := funext fun y ↦ funext fun j ↦ by ring
      have hswap2 : (fun y j ↦ dETt y * v t y j) = fun y j ↦ v t y j * dETt y :=
        funext fun y ↦ funext fun j ↦ by ring
      dsimp only [zTil, ETil, vTil, dETt] at hvec hswap1 hswap2 ⊢
      rw [hvec,
        torusDiv_add (((hvTt_t.scalar_mul hET_t.torusDiv).add
            (hvT_t.scalar_mul hdETt_sm)).add (hvt_t.scalar_mul hET_t.torusDiv))
          (hv_t.scalar_mul hdETt_sm) x,
        torusDiv_add ((hvTt_t.scalar_mul hET_t.torusDiv).add (hvT_t.scalar_mul hdETt_sm))
          (hvt_t.scalar_mul hET_t.torusDiv) x,
        hswap1, hswap2]
    simp only [Fin.sum_univ_seven]
    dsimp only [h, zTil, ETil, vTil, Z, dETt] at hred hdt_comm hZE_dt hcomm_e hlast ⊢
    rw [hdt_comm, hZE_dt, hcomm_e, hlast] at hred
    linear_combination hred * torusDiv (vecTimeDeriv (errVec ELam E) t) x
  have htest := seven_scalar_test_bound hh_sm hdETt_sm (ε := κ₀ / 16) (by positivity)
  have h14_le : 14 * (κ₀ / 16) * torusL2Sq dETt ≤ κ₀ * torusL2Sq dETt :=
    mul_le_mul_of_nonneg_right (by linarith) (torusL2Sq_nonneg _)
  have hdiv8 : (1 : ℝ) / (2 * (κ₀ / 16)) = 8 / κ₀ := by field_simp; ring
  rw [hdiv8] at htest
  have hdiv_vt : ∀ x, torusDiv (vecTimeDeriv v t) x = 0 := fun x ↦ by
    rw [← timeDeriv_torusDiv hLim.smooth_v ht0 x]
    exact timeDeriv_eq_zero_on_timeInterval hLim.smooth_v.torusDiv
      (fun hs y ↦ hLim.div_vel_eq hs y) ht0 x
  have hh0 : torusL2Sq (h 0) ≤
      12 * B ^ 2 * (torusVecL2Sq (ETil t) + torusVecL2Sq (vecTimeDeriv ETil t) +
        torusL2Sq (torusDiv (ETil t))) :=
    divEt_h0_le hZ_t hZt_t hET_t hETt_t (bg.hZt t ht) (bg.hgradZt t ht) (bg.hgradZ t ht)
  have hh1 : torusL2Sq (h 1) ≤ 4 * B ^ 2 * C1 * lam ^ 4 := by
    have heq : h 1 = fun x ↦ (-lam ^ 2) *
        (torusDiv (vecTimeDeriv (vecTimeDeriv E) t) x -
          torusDiv (torusVecLaplacian (vecTimeDeriv E t)) x) := funext fun x ↦ by
      dsimp only [h]
      have hvec : vecTimeDeriv (fun s y j ↦ vecTimeDeriv E s y j - torusVecLaplacian (E s) y j) t =
          fun y j ↦ vecTimeDeriv (vecTimeDeriv E) t y j -
            torusVecLaplacian (vecTimeDeriv E t) y j := funext fun y ↦ funext fun j ↦ by
        rw [vecTimeDeriv_sub hEm.vecTimeDeriv hEm.torusVecLaplacian ht_min y j,
          vecTimeDeriv_torusVecLaplacian hEm ht_min y j]
      rw [hvec, torusDiv_sub (hEm.vecTimeDeriv.vecTimeDeriv.at_time ht_min)
        (hEm.vecTimeDeriv.torusVecLaplacian.at_time ht_min) x]
    rw [heq, torusL2Sq_const_mul (-lam ^ 2) _, show (-lam ^ 2) ^ 2 = lam ^ 4 by ring]
    have hpt : ∀ x, |torusDiv (vecTimeDeriv (vecTimeDeriv E) t) x -
        torusDiv (torusVecLaplacian (vecTimeDeriv E t)) x| ≤ 2 * B := fun x ↦ by
      linarith [abs_sub (torusDiv (vecTimeDeriv (vecTimeDeriv E) t) x)
        (torusDiv (torusVecLaplacian (vecTimeDeriv E t)) x),
        bg.hdEtt t ht x, bg.hdlapEt t ht x]
    have hsup := torusL2Sq_le_sup_sq
      ((hEm.vecTimeDeriv.vecTimeDeriv.at_time ht_min).torusDiv.sub
        (hEm.vecTimeDeriv.torusVecLaplacian.at_time ht_min).torusDiv) hpt
    rw [show (2 * B) ^ 2 * C1 = 4 * B ^ 2 * C1 by dsimp only [C1]; ring] at hsup
    nlinarith [pow_nonneg hSol.lam_pos.le 4]
  have hh2 : torusL2Sq (h 2) ≤
      12 * B ^ 2 * (torusL2Sq (zTil t) + torusL2Sq (timeDeriv zTil t) +
        torusVecL2Sq (torusGrad (zTil t)) + torusVecL2Sq (torusGrad (timeDeriv zTil t))) := by
    have heq : h 2 = fun x ↦ -torusDiv (fun y j ↦
        timeDeriv zTil t y * E t y j + zTil t y * vecTimeDeriv E t y j) x := funext fun x ↦ by
      dsimp only [h]
      have hvec : vecTimeDeriv (fun s y j ↦ zTil s y * E s y j) t =
          fun y j ↦ timeDeriv zTil t y * E t y j + zTil t y * vecTimeDeriv E t y j :=
        funext fun y ↦ funext fun j ↦ vecTimeDeriv_scalar_mul hz_sm hEm ht_min y j
      dsimp only [zTil, ETil, vTil] at hvec ⊢; rw [hvec]
    rw [heq]
    exact divEt_h2_le hz_t hzt_t hE_t hEt_t (bg.hdE t ht) (bg.hE t ht) (bg.hdEt t ht) (bg.hEt t ht)
  have hh3 : torusL2Sq (h 3) ≤ 3 * B ^ 2 * torusVecL2Sq (vecTimeDeriv vTil t) := by
    have heq : h 3 = fun x ↦ vecDot (torusGrad D x) (vecTimeDeriv vTil t x) := funext fun x ↦ by
      dsimp only [h]
      rw [torusDiv_scalar_mul hD_sm hvTt_t x,
        reduced_err_div_vel_timeDeriv_eq hSol hLim ht_min x]; ring
    rw [heq]; exact torusL2Sq_vecDot_le_sup_mul hD_sm.torusGrad hvTt_t bg.hgradD
  have hh4 : torusL2Sq (h 4) ≤
      lam ^ 4 * (12 * B ^ 2 * (torusVecL2Sq (vTil t) + torusVecL2Sq (vecTimeDeriv vTil t)) +
        72 * B ^ 4 * C1) := by
    have heq : h 4 = fun x ↦ -lam ^ 2 * torusDiv (fun y j ↦
        torusDiv (E t) y * vecTimeDeriv vTil t y j +
          torusDiv (vecTimeDeriv E t) y * vTil t y j +
          torusDiv (E t) y * vecTimeDeriv v t y j +
          torusDiv (vecTimeDeriv E t) y * v t y j) x := funext fun x ↦ by
      dsimp only [h]
      have hvec : vecTimeDeriv (fun s y j ↦
            torusDiv (E s) y * vTil s y j + torusDiv (E s) y * v s y j) t =
          fun y j ↦ torusDiv (E t) y * vecTimeDeriv vTil t y j +
            torusDiv (vecTimeDeriv E t) y * vTil t y j +
            torusDiv (E t) y * vecTimeDeriv v t y j +
            torusDiv (vecTimeDeriv E t) y * v t y j := funext fun y ↦ funext fun j ↦ by
        rw [vecTimeDeriv_add (hvT_sm.scalar_mul hEm.torusDiv)
            (hvm.scalar_mul hEm.torusDiv) ht_min y j,
          vecTimeDeriv_scalar_mul hEm.torusDiv hvT_sm ht_min y j,
          vecTimeDeriv_scalar_mul hEm.torusDiv hvm ht_min y j,
          timeDeriv_torusDiv hEm ht_min y]; ring
      dsimp only [zTil, ETil, vTil] at hvec ⊢; rw [hvec]
    rw [heq]
    exact divEt_h4_le hB_nn hE_t.torusDiv hEt_t.torusDiv hvT_t hvTt_t hv_t hvt_t
      (reduced_err_div_vel_eq hSol hLim ht_min) (reduced_err_div_vel_timeDeriv_eq hSol hLim ht_min)
      (hLim.div_vel_eq ht0) hdiv_vt (bg.hgraddE t ht) (bg.hgraddEt t ht)
      (bg.hv t ht) (bg.hvt t ht)
  have hh5 : torusL2Sq (h 5) ≤
      lam ^ 4 * (3 * B ^ 2 * torusVecL2Sq (torusGrad (torusDiv (ETil t)))) := by
    have heq : h 5 = fun x ↦ (-lam ^ 2) *
        vecDot (vecTimeDeriv v t x) (torusGrad (torusDiv (ETil t)) x) := funext fun x ↦ by
      dsimp only [h]
      rw [torusDiv_scalar_mul hET_t.torusDiv hvt_t x, hdiv_vt x,
        vecDot_comm (torusGrad (torusDiv (ETil t)) x) (vecTimeDeriv v t x)]; ring
    rw [heq, torusL2Sq_const_mul (-lam ^ 2) _, show (-lam ^ 2) ^ 2 = lam ^ 4 by ring]
    exact mul_le_mul_of_nonneg_left
      (torusL2Sq_vecDot_le_sup_mul hvt_t hET_t.torusDiv.torusGrad (bg.hvt t ht))
      (pow_nonneg hSol.lam_pos.le 4)
  have hh6 : torusL2Sq (h 6) ≤
      (12 * sobolevSupConst + 12 * sobolevProductConst) *
        weightedNormSq lam zTil ETil vTil t *
        (torusL2Sq dETt + torusH2Sq (timeDeriv zTil t) +
          torusVecH1Sq (vecTimeDeriv ETil t) +
          torusVecH1Sq (torusGrad (timeDeriv zTil t))) := by
    have heq : h 6 = fun x ↦ -torusDiv (fun y j ↦
        timeDeriv zTil t y * ETil t y j + zTil t y * vecTimeDeriv ETil t y j) x := funext fun x ↦ by
      dsimp only [h]
      have hvec : vecTimeDeriv (fun s y j ↦ zTil s y * ETil s y j) t =
          fun y j ↦ timeDeriv zTil t y * ETil t y j + zTil t y * vecTimeDeriv ETil t y j :=
        funext fun y ↦ funext fun j ↦ vecTimeDeriv_scalar_mul hz_sm hET_sm ht_min y j
      dsimp only [zTil, ETil, vTil] at hvec ⊢; rw [hvec]
    rw [heq, torusL2Sq_neg]
    exact nonlin_div_z_E_timeDeriv_le hz_t hzt_t hET_t hETt_t
  have hibp_nl := nonlin_div_v_divE_timeDeriv_ibp_le (lam := lam) (zTil := zTil)
    hET_t hETt_t hvT_t hvTt_t (reduced_err_div_vel_eq hSol hLim ht_min)
  have hinl_sm : IsSmoothTorus (fun x ↦ torusDiv (fun y j ↦
      vecTimeDeriv vTil t y j * torusDiv (ETil t) y +
        vTil t y j * dETt y) x * dETt x) := by
    have hswap : (fun y j ↦ vecTimeDeriv vTil t y j * torusDiv (ETil t) y +
          vTil t y j * dETt y) =
        fun y j ↦ torusDiv (ETil t) y * vecTimeDeriv vTil t y j +
          dETt y * vTil t y j := funext fun y ↦ funext fun j ↦ by ring
    rw [hswap]
    exact ((hvTt_t.scalar_mul hET_t.torusDiv).add
      (hvT_t.scalar_mul hdETt_sm)).torusDiv.mul hdETt_sm
  have hint_split :
      lam ^ 2 * (∫ x, dETt x * torusDiv (vecTimeDeriv (vecTimeDeriv ETil) t) x) +
        lam ^ 2 * torusVecL2Sq (torusGrad dETt) + ∫ x, Z t x * (dETt x) ^ 2 =
      (∫ x, ∑ i : Fin 7, h i x * dETt x) -
        lam ^ 2 * ∫ x, torusDiv (fun y j ↦ vecTimeDeriv vTil t y j * torusDiv (ETil t) y +
          vTil t y j * dETt y) x * dETt x := by
    have hi_a := integrable_of_isSmoothTorus
      ((hET_sm.vecTimeDeriv.vecTimeDeriv.at_time ht_min).torusDiv.mul hdETt_sm)
    have hi_b := integrable_of_isSmoothTorus (hdETt_sm.torusGrad.torusDiv.neg.mul hdETt_sm)
    have hi_c : Integrable (fun x ↦ Z t x * (dETt x) ^ 2) := by
      simpa only [sq, mul_assoc] using
        integrable_of_isSmoothTorus ((hZ_t.mul hdETt_sm).mul hdETt_sm)
    have his := integrable_finsetSum Finset.univ fun i _ ↦
      integrable_of_isSmoothTorus ((hh_sm i).mul hdETt_sm)
    have hitr : Integrable (fun x ↦ torusDiv (fun y j ↦ v t y j * dETt y) x * dETt x) := by
      have hswap : (fun y j ↦ v t y j * dETt y) = fun y j ↦ dETt y * v t y j :=
        funext fun y ↦ funext fun j ↦ mul_comm _ _
      simpa only [hswap] using
        integrable_of_isSmoothTorus ((hv_t.scalar_mul hdETt_sm).torusDiv.mul hdETt_sm)
    have hinl := integrable_of_isSmoothTorus hinl_sm
    have hfun : (fun x ↦ (lam ^ 2 * torusDiv (vecTimeDeriv (vecTimeDeriv ETil) t) x +
          lam ^ 2 * (-torusDiv (torusGrad dETt) x) + Z t x * (dETt x)) * dETt x) =
        fun x ↦ (lam ^ 2 * (torusDiv (vecTimeDeriv (vecTimeDeriv ETil) t) x * dETt x) +
          lam ^ 2 * ((-torusDiv (torusGrad dETt) x) * dETt x)) + Z t x * (dETt x) ^ 2 :=
      funext fun x ↦ by ring
    have hcomm : (∫ x, torusDiv (vecTimeDeriv (vecTimeDeriv ETil) t) x * dETt x) =
        ∫ x, dETt x * torusDiv (vecTimeDeriv (vecTimeDeriv ETil) t) x :=
      congrArg (fun f ↦ ∫ x, f x) (funext fun x ↦ mul_comm _ _)
    have hlhs := congrArg (fun f ↦ ∫ x, f x) (funext hpde)
    rw [hfun] at hlhs
    dsimp only [zTil, ETil, vTil, Z, dETt] at hi_a hi_b hi_c his hitr hinl hlhs ⊢
    rw [integral_add
        (f := fun x ↦ lam ^ 2 * (torusDiv (vecTimeDeriv (vecTimeDeriv (errVec ELam E)) t) x *
            torusDiv (vecTimeDeriv (errVec ELam E) t) x) +
          lam ^ 2 * (-torusDiv (torusGrad (torusDiv (vecTimeDeriv (errVec ELam E) t))) x *
            torusDiv (vecTimeDeriv (errVec ELam E) t) x))
        ((hi_a.const_mul (lam ^ 2)).add (hi_b.const_mul (lam ^ 2))) hi_c,
      integral_add
        (f := fun x ↦ lam ^ 2 * (torusDiv (vecTimeDeriv (vecTimeDeriv (errVec ELam E)) t) x *
          torusDiv (vecTimeDeriv (errVec ELam E) t) x))
        (hi_a.const_mul (lam ^ 2)) (hi_b.const_mul (lam ^ 2)),
      integral_const_mul, integral_const_mul] at hlhs
    rw [integral_sub
        (f := fun x ↦ (∑ i : Fin 7, h i x * torusDiv (vecTimeDeriv (errVec ELam E) t) x) -
          lam ^ 2 * (torusDiv (fun y j ↦ v t y j *
            torusDiv (vecTimeDeriv (errVec ELam E) t) y) x *
            torusDiv (vecTimeDeriv (errVec ELam E) t) x))
        (his.sub (hitr.const_mul (lam ^ 2))) (hinl.const_mul (lam ^ 2)),
      integral_sub
        (f := fun x ↦ ∑ i : Fin 7, h i x * torusDiv (vecTimeDeriv (errVec ELam E) t) x)
        his (hitr.const_mul (lam ^ 2)),
      integral_const_mul, integral_const_mul] at hlhs
    dsimp only [ETil, dETt] at hcomm hlap_dir htr_zero ⊢
    rw [hcomm, hlap_dir, htr_zero, mul_zero, sub_zero] at hlhs
    exact hlhs
  have hsum_h : (8 / κ₀) * ∑ i : Fin 7, torusL2Sq (h i) ≤
      K * (torusVecL2Sq (ETil t) + torusVecL2Sq (vecTimeDeriv ETil t) +
          torusL2Sq (torusDiv (ETil t))) +
        K * (torusL2Sq (zTil t) + torusL2Sq (timeDeriv zTil t) +
          torusVecL2Sq (torusGrad (zTil t)) + torusVecL2Sq (torusGrad (timeDeriv zTil t))) +
        K * (torusVecL2Sq (vTil t) + torusVecL2Sq (vecTimeDeriv vTil t)) +
        K * lam ^ 4 * (torusVecL2Sq (vTil t) + torusVecL2Sq (vecTimeDeriv vTil t) +
          torusVecL2Sq (torusGrad (torusDiv (ETil t)))) +
        K * weightedNormSq lam zTil ETil vTil t * (torusL2Sq dETt + torusH2Sq (timeDeriv zTil t) +
          torusVecH1Sq (vecTimeDeriv ETil t) + torusVecH1Sq (torusGrad (timeDeriv zTil t))) +
        K * lam ^ 4 := by
    simp only [Fin.sum_univ_seven]
    have hh3' : torusL2Sq (h 3) ≤
        3 * B ^ 2 * (torusVecL2Sq (vTil t) + torusVecL2Sq (vecTimeDeriv vTil t)) :=
      hh3.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (torusVecL2Sq_nonneg _))
        (by positivity))
    have hcomb := divEt_combine_terms_le hκ₀_pos bg.hB (torusL2Sq_nonneg _) hSol.lam_pos.le
      (add_nonneg (add_nonneg (torusVecL2Sq_nonneg _) (torusVecL2Sq_nonneg _)) (torusL2Sq_nonneg _))
      (add_nonneg (add_nonneg (add_nonneg (torusL2Sq_nonneg _) (torusL2Sq_nonneg _))
        (torusVecL2Sq_nonneg _)) (torusVecL2Sq_nonneg _))
      (add_nonneg (torusVecL2Sq_nonneg _) (torusVecL2Sq_nonneg _))
      (torusVecL2Sq_nonneg _) (weightedNormSq_nonneg _ _ _ _ _)
      (add_nonneg (add_nonneg (add_nonneg (torusL2Sq_nonneg _) (torusH2Sq_nonneg _))
        (torusVecH1Sq_nonneg _)) (torusVecH1Sq_nonneg _))
      hh0 hh1 hh2 hh3' hh4 hh5 hh6
    dsimp only [K, C1, B, dETt] at hcomb ⊢
    linarith [show K * (torusVecL2Sq (ETil t) + torusVecL2Sq (vecTimeDeriv ETil t) +
          torusL2Sq (torusDiv (ETil t)) +
        (torusL2Sq (zTil t) + torusL2Sq (timeDeriv zTil t) +
          torusVecL2Sq (torusGrad (zTil t)) + torusVecL2Sq (torusGrad (timeDeriv zTil t))) +
        (torusVecL2Sq (vTil t) + torusVecL2Sq (vecTimeDeriv vTil t)) +
        lam ^ 4 * (torusVecL2Sq (vTil t) + torusVecL2Sq (vecTimeDeriv vTil t) +
          torusVecL2Sq (torusGrad (torusDiv (ETil t)))) +
        weightedNormSq lam zTil ETil vTil t * (torusL2Sq dETt + torusH2Sq (timeDeriv zTil t) +
          torusVecH1Sq (vecTimeDeriv ETil t) + torusVecH1Sq (torusGrad (timeDeriv zTil t))) +
        lam ^ 4) =
      K * (torusVecL2Sq (ETil t) + torusVecL2Sq (vecTimeDeriv ETil t) +
        torusL2Sq (torusDiv (ETil t))) +
      K * (torusL2Sq (zTil t) + torusL2Sq (timeDeriv zTil t) +
        torusVecL2Sq (torusGrad (zTil t)) + torusVecL2Sq (torusGrad (timeDeriv zTil t))) +
      K * (torusVecL2Sq (vTil t) + torusVecL2Sq (vecTimeDeriv vTil t)) +
      K * lam ^ 4 * (torusVecL2Sq (vTil t) + torusVecL2Sq (vecTimeDeriv vTil t) +
        torusVecL2Sq (torusGrad (torusDiv (ETil t)))) +
      K * weightedNormSq lam zTil ETil vTil t * (torusL2Sq dETt + torusH2Sq (timeDeriv zTil t) +
        torusVecH1Sq (vecTimeDeriv ETil t) + torusVecH1Sq (torusGrad (timeDeriv zTil t))) +
      K * lam ^ 4 by dsimp only [K, C1, B, dETt]; ring]
  have hW2_nl : 6 * sobolevProductConst * (weightedNormSq lam zTil ETil vTil t) ^ 2 ≤
      K * (weightedNormSq lam zTil ETil vTil t) ^ 2 := by
    have hcoeff : 6 * sobolevProductConst ≤ K := by
      have : 0 ≤ (8 / κ₀) * (12 * B ^ 2 + 76 * B ^ 4 * C1 +
          12 * sobolevSupConst + 12 * sobolevProductConst) := by
        have := torusL2Sq_nonneg (fun _ : UnitAddTorus (Fin 3) ↦ (1 : ℝ))
        have := sobolevSupConst_pos; have := sobolevProductConst_pos
        dsimp only [C1]; positivity
      dsimp only [K]; linarith
    exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
  have hκ₀_Z : ∀ x, κ₀ ≤ totalDensity n p t x := fun x ↦ by
    rw [totalDensity_apply]; exact hκ₀ t ht0 x
  have hcoerc := mul_le_mul_of_nonneg_left
    (coercive_totalDensity_scalar hZ_t hκ₀_Z hdETt_sm) zero_le_two
  change lam ^ 2 * (2 * ∫ x, dETt x * torusDiv (vecTimeDeriv (vecTimeDeriv ETil) t) x) +
      (3 / 2 : ℝ) * lam ^ 2 * torusVecL2Sq (torusGrad dETt) + κ₀ * torusL2Sq dETt ≤ _
  dsimp only [zTil, ETil, vTil, dETt] at hint_split hibp_nl hsum_h hW2_nl ⊢
  linarith only [hint_split, hcoerc, htest, h14_le, hibp_nl, hsum_h, hW2_nl]

end DivElectricTimeDifferentialInequality

end Papers.arxiv_0905_2893
