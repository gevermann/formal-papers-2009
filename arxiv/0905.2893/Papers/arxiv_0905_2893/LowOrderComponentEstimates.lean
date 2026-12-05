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
# Component L² Differential Energy Estimates for the Quasineutral Error System

Formalizes the component `L^2` differential energy inequalities for `(z̃^λ, Ẽ^λ, ṽ^λ)` on
`[0, T] × UnitAddTorus (Fin 3)` (Section 2, Lemma 2.2 of `arXiv:0905.2893v1`), proving
`err_z_l2_deriv_le` (eqs. (2.14)–(2.18)), `err_electric_l2_deriv_le`
(eqs. (2.19)–(2.23)), and `err_vel_l2_deriv_le` (eqs. (2.24)–(2.28)).

## Main declarations

* `Papers.arxiv_0905_2893.err_z_l2_deriv_le`: `L^2` differential inequality for `z̃^λ`.
* `Papers.arxiv_0905_2893.err_electric_l2_deriv_le`: `λ^2`-weighted `L^2` differential
  inequality for `Ẽ^λ` using `Z ≥ κ₀ > 0`.
* `Papers.arxiv_0905_2893.err_vel_l2_deriv_le`: `L^2` differential inequality for `ṽ^λ`.

## Source correspondence

* `main.tex` (`arXiv:0905.2893v1`):
  * Eqs. (2.14)–(2.18): `Papers.arxiv_0905_2893.err_z_l2_deriv_le`
  * Eqs. (2.19)–(2.23): `Papers.arxiv_0905_2893.err_electric_l2_deriv_le`
  * Eqs. (2.24)–(2.28): `Papers.arxiv_0905_2893.err_vel_l2_deriv_le`

-/

public section

noncomputable section

open Filter MeasureTheory Set Topology TauCeti.UnitAddTorus
open scoped ContDiff Real

namespace Papers.arxiv_0905_2893

/-! ### 1. Integral Linearity and `L^∞`–`L²` / Sobolev Product Helpers -/

section ProductAndNonlinearHelpers

private lemma integral_add_smooth {f g : UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothTorus f) (hg : IsSmoothTorus g) :
    ∫ x, (f x + g x) = (∫ x, f x) + ∫ x, g x :=
  integral_add (integrable_of_isSmoothTorus hf) (integrable_of_isSmoothTorus hg)

private lemma integral_sub_smooth {f g : UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothTorus f) (hg : IsSmoothTorus g) :
    ∫ x, (f x - g x) = (∫ x, f x) - ∫ x, g x :=
  integral_sub (integrable_of_isSmoothTorus hf) (integrable_of_isSmoothTorus hg)

private lemma integral_vecDot_add {F G H : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hF : IsSmoothTorusVec F) (hG : IsSmoothTorusVec G) (hH : IsSmoothTorusVec H) :
    (∫ x, vecDot (F x) (fun j ↦ G x j + H x j)) =
      (∫ x, vecDot (F x) (G x)) + ∫ x, vecDot (F x) (H x) := by
  have hpt : (fun x ↦ vecDot (F x) (fun j ↦ G x j + H x j)) =
      fun x ↦ vecDot (F x) (G x) + vecDot (F x) (H x) :=
    funext fun x ↦ by simp only [vecDot_apply, Finset.sum_add_distrib, mul_add]
  rw [hpt, integral_add_smooth (hF.vecDot hG) (hF.vecDot hH)]

private lemma integral_vecDot_le_eps_add' {F G : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hF : IsSmoothTorusVec F) (hG : IsSmoothTorusVec G) {ε : ℝ} (hε : 0 < ε) :
    ∫ x, vecDot (F x) (G x) ≤ ε * torusVecL2Sq F + (1 / (4 * ε)) * torusVecL2Sq G :=
  (le_abs_self _).trans (integral_vecDot_le_eps_add hF hG hε)

private lemma neg_integral_vecDot_le_eps_add {F G : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hF : IsSmoothTorusVec F) (hG : IsSmoothTorusVec G) {ε : ℝ} (hε : 0 < ε) :
    -∫ x, vecDot (F x) (G x) ≤ ε * torusVecL2Sq F + (1 / (4 * ε)) * torusVecL2Sq G :=
  (neg_le_abs _).trans (integral_vecDot_le_eps_add hF hG hε)

private lemma lam_sq_integral_vecDot_le_eps_add {F G : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hF : IsSmoothTorusVec F) (hG : IsSmoothTorusVec G) (lam : ℝ) {ε : ℝ} (hε : 0 < ε) :
    lam ^ 2 * ∫ x, vecDot (F x) (G x) ≤
      ε * torusVecL2Sq F + (1 / (4 * ε)) * (lam ^ 4 * torusVecL2Sq G) := by
  have hraw := integral_vecDot_le_eps_add' hF (hG.scalar_mul (isSmoothTorus_const (lam ^ 2))) hε
  have heq : lam ^ 2 * ∫ x, vecDot (F x) (G x) =
      ∫ x, vecDot (F x) (fun j ↦ lam ^ 2 * G x j) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [vecDot_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsq : torusVecL2Sq (fun x j ↦ lam ^ 2 * G x j) = lam ^ 4 * torusVecL2Sq G := by
    rw [torusVecL2Sq_def, torusVecL2Sq_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [torusL2Sq_def, torusL2Sq_def, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  rw [heq]; rw [hsq] at hraw; exact hraw

private lemma lam_sq_neg_integral_vecDot_le_eps_add {F G : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hF : IsSmoothTorusVec F) (hG : IsSmoothTorusVec G) (lam : ℝ) {ε : ℝ} (hε : 0 < ε) :
    -lam ^ 2 * ∫ x, vecDot (F x) (G x) ≤
      ε * torusVecL2Sq F + (1 / (4 * ε)) * (lam ^ 4 * torusVecL2Sq G) := by
  have hraw := lam_sq_integral_vecDot_le_eps_add hF hG.neg lam hε
  have heq : -lam ^ 2 * ∫ x, vecDot (F x) (G x) =
      lam ^ 2 * ∫ x, vecDot (F x) (fun j ↦ -G x j) := by
    rw [← integral_const_mul, ← integral_const_mul]
    congr 1; funext x; simp only [vecDot_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [torusVecL2Sq_neg] at hraw
  rw [heq]
  exact hraw

private lemma torusVecL2Sq_le_three_sq_of_sup {F : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hF : IsSmoothTorusVec F) {B : ℝ} (hsup : ∀ x j, |F x j| ≤ B) :
    torusVecL2Sq F ≤ 3 * B ^ 2 := by
  rw [torusVecL2Sq_def]
  calc ∑ j : Fin 3, torusL2Sq (fun x ↦ F x j)
      ≤ ∑ _j : Fin 3, B ^ 2 := Finset.sum_le_sum fun j _ ↦ by
        have h1 := torusL2Sq_mul_le_sup_mul ((isSmoothTorusVec_iff F).1 hF j)
          (isSmoothTorus_const 1) (fun x ↦ hsup x j)
        simpa only [mul_one, one_pow, torusL2Sq_def, integral_const, probReal_univ,
          one_smul] using h1
    _ = 3 * B ^ 2 := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

private lemma torusVecL2Sq_scalar_mul_le_sup {f : UnitAddTorus (Fin 3) → ℝ}
    {G : UnitAddTorus (Fin 3) → Fin 3 → ℝ} (hf : IsSmoothTorus f) (hG : IsSmoothTorusVec G)
    {B : ℝ} (hsup : ∀ x, |f x| ≤ B) :
    torusVecL2Sq (fun x j ↦ f x * G x j) ≤ B ^ 2 * torusVecL2Sq G := by
  rw [torusVecL2Sq_def, torusVecL2Sq_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦
    torusL2Sq_mul_le_sup_mul hf ((isSmoothTorusVec_iff G).1 hG j) hsup

private lemma torusVecL2Sq_vec_mul_scalar_le_sup {F : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    {g : UnitAddTorus (Fin 3) → ℝ} (hF : IsSmoothTorusVec F) (hg : IsSmoothTorus g)
    {B : ℝ} (hsup : ∀ x j, |F x j| ≤ B) :
    torusVecL2Sq (fun x j ↦ F x j * g x) ≤ 3 * B ^ 2 * torusL2Sq g := by
  rw [torusVecL2Sq_def]
  calc ∑ j : Fin 3, torusL2Sq (fun x ↦ F x j * g x)
      ≤ ∑ _j : Fin 3, B ^ 2 * torusL2Sq g := Finset.sum_le_sum fun j _ ↦
        torusL2Sq_mul_le_sup_mul ((isSmoothTorusVec_iff F).1 hF j) hg (fun x ↦ hsup x j)
    _ = 3 * B ^ 2 * torusL2Sq g := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_ofNat]; ring

private lemma torusVecL2Sq_advect_right_sup {u v : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hu : IsSmoothTorusVec u) (hv : IsSmoothTorusVec v)
    {B : ℝ} (hsup : ∀ x j k, |torusGrad (fun y ↦ v y k) x j| ≤ B) :
    torusVecL2Sq (torusAdvect u v) ≤ 9 * B ^ 2 * torusVecL2Sq u := by
  have hu' := (isSmoothTorusVec_iff u).1 hu
  have hv' := (isSmoothTorusVec_iff v).1 hv
  have hadv' := (isSmoothTorusVec_iff (torusAdvect u v)).1 (hu.torusAdvect hv)
  rw [torusVecL2Sq_def]
  have hcomp : ∀ k : Fin 3,
      torusL2Sq (fun x ↦ torusAdvect u v x k) ≤ 3 * B ^ 2 * torusVecL2Sq u := fun k ↦ by
    have hpt : ∀ x, (torusAdvect u v x k) ^ 2 ≤
        3 * ∑ j : Fin 3, (torusGrad (fun y ↦ v y k) x j * u x j) ^ 2 := fun x ↦ by
      simp only [torusAdvect_apply, torusGrad_apply, Fin.sum_univ_three]
      nlinarith [sq_nonneg (u x 0 * TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ v y k) 0 x -
          u x 1 * TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ v y k) 1 x),
        sq_nonneg (u x 0 * TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ v y k) 0 x -
          u x 2 * TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ v y k) 2 x),
        sq_nonneg (u x 1 * TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ v y k) 1 x -
          u x 2 * TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ v y k) 2 x)]
    have hterm_int : ∀ j : Fin 3, Integrable (fun x : UnitAddTorus (Fin 3) ↦
        (torusGrad (fun y ↦ v y k) x j * u x j) ^ 2) := fun j ↦ by
      simpa only [sq] using integrable_of_isSmoothTorus
        ((((isSmoothTorusVec_iff _).1 (hv' k).torusGrad j).mul (hu' j)).mul
          (((isSmoothTorusVec_iff _).1 (hv' k).torusGrad j).mul (hu' j)))
    have hint1 : torusL2Sq (fun x ↦ torusAdvect u v x k) ≤
        3 * ∑ j : Fin 3, torusL2Sq (fun x ↦ torusGrad (fun y ↦ v y k) x j * u x j) := by
      simp_rw [torusL2Sq_def]
      rw [← integral_finsetSum Finset.univ fun j _ ↦ hterm_int j, ← integral_const_mul]
      refine integral_mono ?_
        ((integrable_finsetSum Finset.univ fun j _ ↦ hterm_int j).const_mul 3) hpt
      simpa only [sq] using integrable_of_isSmoothTorus ((hadv' k).mul (hadv' k))
    have hsum : ∑ j : Fin 3, torusL2Sq (fun x ↦ torusGrad (fun y ↦ v y k) x j * u x j) ≤
        B ^ 2 * torusVecL2Sq u := by
      rw [torusVecL2Sq_def, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦
        torusL2Sq_mul_le_sup_mul ((isSmoothTorusVec_iff _).1 (hv' k).torusGrad j) (hu' j)
          (fun x ↦ hsup x j k)
    linarith
  calc ∑ k : Fin 3, torusL2Sq (fun x ↦ torusAdvect u v x k)
      ≤ ∑ _k : Fin 3, 3 * B ^ 2 * torusVecL2Sq u := Finset.sum_le_sum fun k _ ↦ hcomp k
    _ = 9 * B ^ 2 * torusVecL2Sq u := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_ofNat]; ring

private lemma lam_pow_four_torusVecL2Sq_errE_div_errE_le {lam : ℝ}
    {z : ℝ → UnitAddTorus (Fin 3) → ℝ} {E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    {t : ℝ} (hE : IsSmoothTorusVec (E t)) :
    lam ^ 4 * torusVecL2Sq (fun x j ↦ E t x j * torusDiv (E t) x) ≤
      3 * sobolevSupConst * (weightedNormSq lam z E v t) ^ 2 := by
  have h1 := sobolevSup_vec_scalar_le hE hE.torusDiv
  have h2 : lam ^ 2 * torusVecH2Sq (E t) ≤ weightedNormSq lam z E v t :=
    lam_sq_torusVecH2Sq_E_le_weightedNormSq
  have h3 : lam ^ 2 * torusL2Sq (torusDiv (E t)) ≤ 3 * weightedNormSq lam z E v t :=
    (mul_le_mul_of_nonneg_left (torusL2Sq_le_torusH1Sq (torusDiv (E t))) (sq_nonneg lam)).trans
      (lam_sq_torusH1Sq_divE_le_three_weightedNormSq hE)
  calc lam ^ 4 * torusVecL2Sq (fun x j ↦ E t x j * torusDiv (E t) x)
      ≤ lam ^ 4 * (sobolevSupConst * torusVecH2Sq (E t) * torusL2Sq (torusDiv (E t))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = sobolevSupConst * ((lam ^ 2 * torusVecH2Sq (E t)) *
          (lam ^ 2 * torusL2Sq (torusDiv (E t)))) := by ring
    _ ≤ sobolevSupConst * (weightedNormSq lam z E v t * (3 * weightedNormSq lam z E v t)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul h2 h3 (mul_nonneg (sq_nonneg lam) (torusL2Sq_nonneg _))
            (weightedNormSq_nonneg _ _ _ _ t)) sobolevSupConst_pos.le
    _ = 3 * sobolevSupConst * (weightedNormSq lam z E v t) ^ 2 := by ring

private lemma torusVecL2Sq_vec_scalar_le_weightedNormSq_sq {lam : ℝ}
    {z : ℝ → UnitAddTorus (Fin 3) → ℝ} {E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    {t : ℝ} (hv : IsSmoothTorusVec (v t)) (hz : IsSmoothTorus (z t)) :
    torusVecL2Sq (fun x j ↦ v t x j * z t x) ≤
      sobolevSupConst * (weightedNormSq lam z E v t) ^ 2 := by
  have h2 : torusVecH2Sq (v t) ≤ weightedNormSq lam z E v t := torusVecH2Sq_v_le_weightedNormSq
  have h3 : torusL2Sq (z t) ≤ weightedNormSq lam z E v t :=
    (torusL2Sq_le_torusH1Sq (z t)).trans ((torusH1Sq_le_torusH2Sq (z t)).trans
      torusH2Sq_z_le_weightedNormSq)
  calc torusVecL2Sq (fun x j ↦ v t x j * z t x)
      ≤ sobolevSupConst * (torusVecH2Sq (v t) * torusL2Sq (z t)) := by
        linarith [sobolevSup_vec_scalar_le hv hz]
    _ ≤ sobolevSupConst * (weightedNormSq lam z E v t * weightedNormSq lam z E v t) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h2 h3 (torusL2Sq_nonneg _)
          (weightedNormSq_nonneg _ _ _ _ t)) sobolevSupConst_pos.le
    _ = sobolevSupConst * (weightedNormSq lam z E v t) ^ 2 := by ring

private lemma torusVecL2Sq_scalar_vec_le_weightedNormSq_sq {lam : ℝ}
    {z : ℝ → UnitAddTorus (Fin 3) → ℝ} {E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    {t : ℝ} (hz : IsSmoothTorus (z t)) (hE : IsSmoothTorusVec (E t)) :
    torusVecL2Sq (fun x j ↦ z t x * E t x j) ≤
      sobolevSupConst * (weightedNormSq lam z E v t) ^ 2 := by
  have h2 : torusH2Sq (z t) ≤ weightedNormSq lam z E v t := torusH2Sq_z_le_weightedNormSq
  have h3 : torusVecL2Sq (E t) ≤ weightedNormSq lam z E v t :=
    (torusVecL2Sq_le_torusVecH1Sq (E t)).trans torusVecH1Sq_E_le_weightedNormSq
  calc torusVecL2Sq (fun x j ↦ z t x * E t x j)
      ≤ sobolevSupConst * (torusH2Sq (z t) * torusVecL2Sq (E t)) := by
        linarith [sobolevSup_scalar_vec_le hz hE]
    _ ≤ sobolevSupConst * (weightedNormSq lam z E v t * weightedNormSq lam z E v t) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h2 h3 (torusVecL2Sq_nonneg _)
          (weightedNormSq_nonneg _ _ _ _ t)) sobolevSupConst_pos.le
    _ = sobolevSupConst * (weightedNormSq lam z E v t) ^ 2 := by ring

private lemma lam_sq_torusVecL2Sq_v_divE_le_weightedNormSq_sq {lam : ℝ}
    {z : ℝ → UnitAddTorus (Fin 3) → ℝ} {E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    {t : ℝ} (hv : IsSmoothTorusVec (v t)) (hE : IsSmoothTorusVec (E t)) :
    lam ^ 2 * torusVecL2Sq (fun x j ↦ v t x j * torusDiv (E t) x) ≤
      3 * sobolevSupConst * (weightedNormSq lam z E v t) ^ 2 := by
  have h2 : torusVecH2Sq (v t) ≤ weightedNormSq lam z E v t := torusVecH2Sq_v_le_weightedNormSq
  have h3 : lam ^ 2 * torusL2Sq (torusDiv (E t)) ≤ 3 * weightedNormSq lam z E v t :=
    (mul_le_mul_of_nonneg_left (torusL2Sq_le_torusH1Sq (torusDiv (E t))) (sq_nonneg lam)).trans
      (lam_sq_torusH1Sq_divE_le_three_weightedNormSq hE)
  calc lam ^ 2 * torusVecL2Sq (fun x j ↦ v t x j * torusDiv (E t) x)
      ≤ lam ^ 2 * (sobolevSupConst * torusVecH2Sq (v t) * torusL2Sq (torusDiv (E t))) :=
        mul_le_mul_of_nonneg_left (sobolevSup_vec_scalar_le hv hE.torusDiv) (sq_nonneg lam)
    _ = sobolevSupConst * (torusVecH2Sq (v t) * (lam ^ 2 * torusL2Sq (torusDiv (E t)))) := by ring
    _ ≤ sobolevSupConst * (weightedNormSq lam z E v t * (3 * weightedNormSq lam z E v t)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul h2 h3 (mul_nonneg (sq_nonneg lam) (torusL2Sq_nonneg _))
            (weightedNormSq_nonneg _ _ _ _ t)) sobolevSupConst_pos.le
    _ = 3 * sobolevSupConst * (weightedNormSq lam z E v t) ^ 2 := by ring

end ProductAndNonlinearHelpers

/-! ### 2. Component `L²` Energy Differential Inequalities -/

section ComponentDifferentialInequalities

private lemma err_z_l2_identity {lam μ : ℝ} {D : UnitAddTorus (Fin 3) → ℝ}
    {T₀ TStar : WithTop ℝ} {nLam pLam ΦLam pressLam n p Φ press : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {ELam vLam E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hSol : IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam)
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    {t : ℝ} (ht : t ∈ timeInterval (min T₀ TStar)) :
    (∫ x, errTotalDensity nLam pLam n p t x * timeDeriv (errTotalDensity nLam pLam n p) t x) +
        torusVecL2Sq (torusGrad (errTotalDensity nLam pLam n p t)) =
      -(∫ x, vecDot (torusGrad (errTotalDensity nLam pLam n p t) x)
          (fun j ↦ D x * errVec ELam E t x j)) +
        lam ^ 2 * (∫ x, vecDot (torusGrad (errTotalDensity nLam pLam n p t) x)
          (fun j ↦ E t x j * torusDiv (errVec ELam E t) x)) +
        lam ^ 2 * (∫ x, vecDot (torusGrad (errTotalDensity nLam pLam n p t) x)
          (fun j ↦ errVec ELam E t x j * torusDiv (E t) x)) +
        lam ^ 2 * (∫ x, vecDot (torusGrad (errTotalDensity nLam pLam n p t) x)
          (fun j ↦ E t x j * torusDiv (E t) x)) +
        (∫ x, vecDot (torusGrad (errTotalDensity nLam pLam n p t) x)
          (fun j ↦ errTotalDensity nLam pLam n p t x * errVec vLam v t x j)) +
        (∫ x, vecDot (torusGrad (errTotalDensity nLam pLam n p t) x)
          (fun j ↦ errTotalDensity nLam pLam n p t x * v t x j)) +
        (∫ x, vecDot (torusGrad (errTotalDensity nLam pLam n p t) x)
          (fun j ↦ totalDensity n p t x * errVec vLam v t x j)) +
        lam ^ 2 * (∫ x, vecDot (torusGrad (errTotalDensity nLam pLam n p t) x)
          (fun j ↦ errVec ELam E t x j * torusDiv (errVec ELam E t) x)) := by
  obtain ⟨ht0, _⟩ := mem_timeInterval_min_iff.1 ht
  have hz := (isSmoothOnTimeTorus_errTotalDensity hSol.smooth_nLam hSol.smooth_pLam
    hLim.smooth_n hLim.smooth_p).at_time ht
  have hETil := (isSmoothVecOnTimeTorus_errVec hSol.smooth_ELam hLim.smooth_E).at_time ht
  have hvTil := (isSmoothVecOnTimeTorus_errVec hSol.smooth_vLam hLim.smooth_v).at_time ht
  have hE := hLim.smooth_E.at_time ht0
  have hv := hLim.smooth_v.at_time ht0
  have hZ := (hLim.smooth_n.totalDensity hLim.smooth_p).at_time ht0
  have hD := hLim.smooth_D
  set zt := errTotalDensity nLam pLam n p t
  set Et := errVec ELam E t
  set vt := errVec vLam v t
  have hE_c := (isSmoothTorusVec_iff _).1 hE
  have hv_c := (isSmoothTorusVec_iff _).1 hv
  have hETil_c := (isSmoothTorusVec_iff _).1 hETil
  have hvTil_c := (isSmoothTorusVec_iff _).1 hvTil
  have sf1 : IsSmoothTorusVec (fun y j ↦ torusGrad zt y j + D y * Et y j) :=
    hz.torusGrad.add (IsSmoothTorusVec.scalar_mul hD hETil)
  have sf2 : IsSmoothTorusVec (fun y j ↦ E t y j * torusDiv Et y + Et y j * torusDiv (E t) y) :=
    ((isSmoothTorusVec_iff _).2 fun j ↦ (hE_c j).mul hETil.torusDiv).add
      ((isSmoothTorusVec_iff _).2 fun j ↦ (hETil_c j).mul hE.torusDiv)
  have sf3 : IsSmoothTorusVec (fun y j ↦ E t y j * torusDiv (E t) y) :=
    (isSmoothTorusVec_iff _).2 fun j ↦ (hE_c j).mul hE.torusDiv
  have sf4 : IsSmoothTorusVec (fun y j ↦ zt y * vt y j + zt y * v t y j) :=
    (IsSmoothTorusVec.scalar_mul hz hvTil).add (IsSmoothTorusVec.scalar_mul hz hv)
  have sf5 : IsSmoothTorusVec (fun y j ↦ totalDensity n p t y * vt y j) :=
    IsSmoothTorusVec.scalar_mul hZ hvTil
  have sf6 : IsSmoothTorusVec (fun y j ↦ Et y j * torusDiv Et y) :=
    (isSmoothTorusVec_iff _).2 fun j ↦ (hETil_c j).mul hETil.torusDiv
  have hpde : (fun x ↦ zt x * timeDeriv (errTotalDensity nLam pLam n p) t x) = fun x ↦
      zt x * torusDiv (fun y j ↦ torusGrad zt y j + D y * Et y j) x -
        lam ^ 2 * (zt x * torusDiv (fun y j ↦
          E t y j * torusDiv Et y + Et y j * torusDiv (E t) y) x) -
        lam ^ 2 * (zt x * torusDiv (fun y j ↦ E t y j * torusDiv (E t) y) x) -
        zt x * torusDiv (fun y j ↦ zt y * vt y j + zt y * v t y j) x -
        zt x * torusDiv (fun y j ↦ totalDensity n p t y * vt y j) x -
        lam ^ 2 * (zt x * torusDiv (fun y j ↦ Et y j * torusDiv Et y) x) :=
    funext fun x ↦ by dsimp only [zt, Et, vt]; rw [reduced_err_z_eq hSol hLim ht x]; ring
  rw [hpde,
    integral_sub_smooth (((((hz.mul sf1.torusDiv).sub ((hz.mul sf2.torusDiv).smul _)).sub
      ((hz.mul sf3.torusDiv).smul _)).sub (hz.mul sf4.torusDiv)).sub (hz.mul sf5.torusDiv))
      ((hz.mul sf6.torusDiv).smul _),
    integral_sub_smooth ((((hz.mul sf1.torusDiv).sub ((hz.mul sf2.torusDiv).smul _)).sub
      ((hz.mul sf3.torusDiv).smul _)).sub (hz.mul sf4.torusDiv)) (hz.mul sf5.torusDiv),
    integral_sub_smooth (((hz.mul sf1.torusDiv).sub ((hz.mul sf2.torusDiv).smul _)).sub
      ((hz.mul sf3.torusDiv).smul _)) (hz.mul sf4.torusDiv),
    integral_sub_smooth ((hz.mul sf1.torusDiv).sub ((hz.mul sf2.torusDiv).smul _))
      ((hz.mul sf3.torusDiv).smul _),
    integral_sub_smooth (hz.mul sf1.torusDiv) ((hz.mul sf2.torusDiv).smul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_mul_torusDiv hz sf1, integral_mul_torusDiv hz sf2, integral_mul_torusDiv hz sf3,
    integral_mul_torusDiv hz sf4, integral_mul_torusDiv hz sf5, integral_mul_torusDiv hz sf6,
    integral_vecDot_add hz.torusGrad hz.torusGrad (IsSmoothTorusVec.scalar_mul hD hETil),
    integral_vecDot_add hz.torusGrad
      ((isSmoothTorusVec_iff _).2 fun j ↦ (hE_c j).mul hETil.torusDiv)
      ((isSmoothTorusVec_iff _).2 fun j ↦ (hETil_c j).mul hE.torusDiv),
    integral_vecDot_add hz.torusGrad
      (IsSmoothTorusVec.scalar_mul hz hvTil) (IsSmoothTorusVec.scalar_mul hz hv),
    torusVecL2Sq_eq_integral hz.torusGrad]
  simp only [vecDot_self]
  dsimp only [zt, Et, vt]
  ring

theorem error_terms_nonneg (lam : ℝ)
    (nLam pLam n p : ℝ → UnitAddTorus (Fin 3) → ℝ)
    (ELam vLam E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ) (t : ℝ) :
    0 ≤ torusL2Sq (errTotalDensity nLam pLam n p t) ∧
      0 ≤ torusVecL2Sq (errVec ELam E t) ∧
      0 ≤ torusVecL2Sq (errVec vLam v t) ∧
      0 ≤ torusL2Sq (torusDiv (errVec ELam E t)) ∧
      0 ≤ (weightedNormSq lam (errTotalDensity nLam pLam n p)
        (errVec ELam E) (errVec vLam v) t) ^ 2 :=
  ⟨torusL2Sq_nonneg _, torusVecL2Sq_nonneg _, torusVecL2Sq_nonneg _,
    torusL2Sq_nonneg _, sq_nonneg _⟩

private structure LocalBgBounds (D : UnitAddTorus (Fin 3) → ℝ)
    (n p : ℝ → UnitAddTorus (Fin 3) → ℝ)
    (E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ) (T : ℝ) where
  B : ℝ
  hB : 1 ≤ B
  hD : ∀ x, |D x| ≤ B
  hZ : ∀ t ∈ Set.Icc 0 T, ∀ x, |totalDensity n p t x| ≤ B
  hE : ∀ t ∈ Set.Icc 0 T, ∀ x j, |E t x j| ≤ B
  hdE : ∀ t ∈ Set.Icc 0 T, ∀ x, |torusDiv (E t) x| ≤ B
  hgraddE : ∀ t ∈ Set.Icc 0 T, ∀ x j, |torusGrad (torusDiv (E t)) x j| ≤ B
  hEt : ∀ t ∈ Set.Icc 0 T, ∀ x j, |vecTimeDeriv E t x j| ≤ B
  hv : ∀ t ∈ Set.Icc 0 T, ∀ x j, |v t x j| ≤ B
  hgradv : ∀ t ∈ Set.Icc 0 T, ∀ x j k, |torusGrad (fun y ↦ v t y k) x j| ≤ B

private lemma get_localBgBounds {μ : ℝ} {D : UnitAddTorus (Fin 3) → ℝ} {T₀ : WithTop ℝ}
    {n p Φ press : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    {T : ℝ} (hT0 : 0 ≤ T) (hT : (T : WithTop ℝ) < T₀) :
    Nonempty (LocalBgBounds D n p E v T) := by
  have hDm := isSmoothOnTimeTorus_of_spatial T₀ hLim.smooth_D
  have hZ := hLim.smooth_n.totalDensity hLim.smooth_p
  have hv_comp := (isSmoothVecOnTimeTorus_iff T₀ v).1 hLim.smooth_v
  obtain ⟨M1, _, h1⟩ := exists_uniform_bound_on_Icc hT0 hT hDm
  obtain ⟨M2, _, h2⟩ := exists_uniform_bound_on_Icc hT0 hT hZ
  obtain ⟨M3, _, h3⟩ := exists_uniform_vec_bound_on_Icc hT0 hT hLim.smooth_E
  obtain ⟨M4, _, h4⟩ := exists_uniform_bound_on_Icc hT0 hT hLim.smooth_E.torusDiv
  obtain ⟨M5, _, h5⟩ := exists_uniform_vec_bound_on_Icc hT0 hT hLim.smooth_E.torusDiv.torusGrad
  obtain ⟨M6, _, h6⟩ := exists_uniform_vec_bound_on_Icc hT0 hT hLim.smooth_E.vecTimeDeriv
  obtain ⟨M7, _, h7⟩ := exists_uniform_vec_bound_on_Icc hT0 hT hLim.smooth_v
  obtain ⟨M8, _, h8⟩ := exists_uniform_vec_bound_on_Icc hT0 hT (hv_comp 0).torusGrad
  obtain ⟨M9, _, h9⟩ := exists_uniform_vec_bound_on_Icc hT0 hT (hv_comp 1).torusGrad
  obtain ⟨M10, _, h10⟩ := exists_uniform_vec_bound_on_Icc hT0 hT (hv_comp 2).torusGrad
  let B := max 1 (max (max (max M1 M2) (max M3 M4))
    (max (max M5 M6) (max (max M7 M8) (max M9 M10))))
  have hle : ∀ x ∈ ({M1, M2, M3, M4, M5, M6, M7, M8, M9, M10} : Finset ℝ), x ≤ B := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only [B] <;> grind
  have ht0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT0⟩
  exact ⟨⟨B, le_max_left _ _,
    fun x ↦ (h1 0 ht0 x).trans (hle _ (by simp)),
    fun t ht x ↦ (h2 t ht x).trans (hle _ (by simp)),
    fun t ht x j ↦ (h3 t ht x j).trans (hle _ (by simp)),
    fun t ht x ↦ (h4 t ht x).trans (hle _ (by simp)),
    fun t ht x j ↦ (h5 t ht x j).trans (hle _ (by simp)),
    fun t ht x j ↦ (h6 t ht x j).trans (hle _ (by simp)),
    fun t ht x j ↦ (h7 t ht x j).trans (hle _ (by simp)),
    fun t ht x j k ↦ by
      fin_cases k
      · exact (h8 t ht x j).trans (hle _ (by simp))
      · exact (h9 t ht x j).trans (hle _ (by simp))
      · exact (h10 t ht x j).trans (hle _ (by simp))⟩⟩

/-- `L^2` differential energy inequality (eq. (2.18)) for the total ionic concentration
error `z̃^λ = ñ^λ + p̃^λ`. -/
theorem err_z_l2_deriv_le {μ : ℝ} {D : UnitAddTorus (Fin 3) → ℝ}
    {T₀ : WithTop ℝ} {n p Φ press : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ} {T : ℝ}
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v) :
    ∃ K > 0, ∀ {lam : ℝ} {TStar : WithTop ℝ}
      {nLam pLam ΦLam pressLam : ℝ → UnitAddTorus (Fin 3) → ℝ}
      {ELam vLam : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ},
      IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam →
      (T : WithTop ℝ) < min T₀ TStar →
      ∀ t ∈ Set.Icc 0 T,
        2 * (∫ x, errTotalDensity nLam pLam n p t x *
            timeDeriv (errTotalDensity nLam pLam n p) t x) +
          torusVecL2Sq (torusGrad (errTotalDensity nLam pLam n p t)) ≤
        K * (torusL2Sq (errTotalDensity nLam pLam n p t) +
          torusVecL2Sq (errVec ELam E t) + torusVecL2Sq (errVec vLam v t)) +
        K * lam ^ 4 * (torusVecL2Sq (errVec ELam E t) +
          torusL2Sq (torusDiv (errVec ELam E t))) +
        K * (weightedNormSq lam (errTotalDensity nLam pLam n p)
          (errVec ELam E) (errVec vLam v) t) ^ 2 +
        K * lam ^ 4 := by
  by_cases hT0 : 0 ≤ T
  · by_cases hT_lim : (T : WithTop ℝ) < T₀
    · obtain ⟨bg⟩ := get_localBgBounds hLim hT0 hT_lim
      let B := bg.B
      have hB_ge : 1 ≤ B := bg.hB
      refine ⟨24 * B ^ 4 + 32 * sobolevSupConst, by have := sobolevSupConst_pos; positivity, ?_⟩
      intro lam TStar nLam pLam ΦLam pressLam ELam vLam hSol hT t ht
      have ht_min : t ∈ timeInterval (min T₀ TStar) := Icc_subset_timeInterval hT ht
      obtain ⟨ht0, _⟩ := mem_timeInterval_min_iff.1 ht_min
      have hz := (isSmoothOnTimeTorus_errTotalDensity hSol.smooth_nLam hSol.smooth_pLam
        hLim.smooth_n hLim.smooth_p).at_time ht_min
      have hETil := (isSmoothVecOnTimeTorus_errVec hSol.smooth_ELam hLim.smooth_E).at_time ht_min
      have hvTil := (isSmoothVecOnTimeTorus_errVec hSol.smooth_vLam hLim.smooth_v).at_time ht_min
      have hE := hLim.smooth_E.at_time ht0
      have hv := hLim.smooth_v.at_time ht0
      have hZ := (hLim.smooth_n.totalDensity hLim.smooth_p).at_time ht0
      have hD := hLim.smooth_D
      have hE_c := (isSmoothTorusVec_iff _).1 hE
      have hETil_c := (isSmoothTorusVec_iff _).1 hETil
      have hB0 : 0 ≤ B := by linarith only [hB_ge]
      have hε : (0 : ℝ) < 1 / 16 := by norm_num
      have h4ε : (1 : ℝ) / (4 * (1 / 16 : ℝ)) = 4 := by norm_num
      have hcomm : ∀ (f : UnitAddTorus (Fin 3) → ℝ) (F : UnitAddTorus (Fin 3) → Fin 3 → ℝ),
          torusVecL2Sq (fun x j ↦ f x * F x j) = torusVecL2Sq (fun x j ↦ F x j * f x) :=
        fun f F ↦ by congr 1; funext x j; ring
      have h1 := neg_integral_vecDot_le_eps_add hz.torusGrad (hETil.scalar_mul hD) hε
      have h1b := torusVecL2Sq_scalar_mul_le_sup hD hETil bg.hD
      have h2 := lam_sq_integral_vecDot_le_eps_add hz.torusGrad
        ((isSmoothTorusVec_iff _).2 fun j ↦ (hE_c j).mul hETil.torusDiv) lam hε
      have h2b := torusVecL2Sq_vec_mul_scalar_le_sup hE hETil.torusDiv (bg.hE t ht)
      have h3 := lam_sq_integral_vecDot_le_eps_add hz.torusGrad
        ((isSmoothTorusVec_iff _).2 fun j ↦ (hETil_c j).mul hE.torusDiv) lam hε
      have h3b := (hcomm (torusDiv (E t)) (errVec ELam E t)).symm.trans_le
        (torusVecL2Sq_scalar_mul_le_sup hE.torusDiv hETil (bg.hdE t ht))
      have h4 := lam_sq_integral_vecDot_le_eps_add hz.torusGrad
        ((isSmoothTorusVec_iff _).2 fun j ↦ (hE_c j).mul hE.torusDiv) lam hε
      have h4b : torusVecL2Sq (fun x j ↦ E t x j * torusDiv (E t) x) ≤ 3 * bg.B ^ 4 := by
        have h4b' := torusVecL2Sq_le_three_sq_of_sup
          ((isSmoothTorusVec_iff _).2 fun j ↦ (hE_c j).mul hE.torusDiv) (B := bg.B ^ 2)
          fun x j ↦ by
            rw [abs_mul, sq]
            exact mul_le_mul (bg.hE t ht x j) (bg.hdE t ht x) (abs_nonneg _) hB0
        linarith only [h4b', show 3 * (bg.B ^ 2) ^ 2 = 3 * bg.B ^ 4 by ring]
      have h5 := integral_vecDot_le_eps_add' hz.torusGrad (hvTil.scalar_mul hz) hε
      have h5b := (hcomm (errTotalDensity nLam pLam n p t) (errVec vLam v t)).trans_le
        (torusVecL2Sq_vec_scalar_le_weightedNormSq_sq
          (lam := lam) (z := errTotalDensity nLam pLam n p)
          (E := errVec ELam E) (v := errVec vLam v)
          hvTil hz)
      have h6 := integral_vecDot_le_eps_add' hz.torusGrad (hv.scalar_mul hz) hε
      have h6b := (hcomm (errTotalDensity nLam pLam n p t) (v t)).trans_le
        (torusVecL2Sq_vec_mul_scalar_le_sup hv hz (bg.hv t ht))
      have h7 := integral_vecDot_le_eps_add' hz.torusGrad (hvTil.scalar_mul hZ) hε
      have h7b := torusVecL2Sq_scalar_mul_le_sup hZ hvTil (bg.hZ t ht)
      have h8 := lam_sq_integral_vecDot_le_eps_add hz.torusGrad
        ((isSmoothTorusVec_iff _).2 fun j ↦ (hETil_c j).mul hETil.torusDiv) lam hε
      rw [h4ε] at h1 h2 h3 h4 h5 h6 h7 h8
      have h8b := lam_pow_four_torusVecL2Sq_errE_div_errE_le
        (lam := lam) (z := errTotalDensity nLam pLam n p) (E := errVec ELam E) (v := errVec vLam v)
        hETil
      have hid := err_z_l2_identity hSol hLim ht_min
      have hB2_ge1 : 1 ≤ bg.B ^ 2 := by nlinarith only [bg.hB]
      have hB2_le : bg.B ^ 2 ≤ bg.B ^ 4 := by
        have hsq : bg.B ^ 4 = bg.B ^ 2 * bg.B ^ 2 := by ring
        nlinarith only [hB2_ge1, sq_nonneg bg.B, hsq]
      have hB4_ge0 : 0 ≤ bg.B ^ 4 := by linarith only [hB2_ge1, hB2_le]
      have hlam4 : 0 ≤ lam ^ 4 := by positivity
      obtain ⟨h_l2z, h_l2E, h_l2v, h_divE, h_W2⟩ :=
        error_terms_nonneg lam nLam pLam n p ELam vLam E v t
      have hS := sobolevSupConst_pos.le
      dsimp only [B]
      set K := 24 * bg.B ^ 4 + 32 * sobolevSupConst
      have hK_24B2 : 24 * bg.B ^ 2 ≤ K := by dsimp only [K]; linarith only [hB2_le, hS]
      have hK_8B2 : 8 * bg.B ^ 2 ≤ K := by dsimp only [K]; linarith only [hB2_le, hB4_ge0, hS]
      have hK_24B4 : 24 * bg.B ^ 4 ≤ K := by dsimp only [K]; linarith only [hS]
      have hb2 := mul_le_mul_of_nonneg_left h2b hlam4
      have hb3 := mul_le_mul_of_nonneg_left h3b hlam4
      have hb4 := mul_le_mul_of_nonneg_left h4b hlam4
      have hc_z := mul_le_mul_of_nonneg_right hK_24B2 h_l2z
      have hc_E := mul_le_mul_of_nonneg_right hK_8B2 h_l2E
      have hc_v := mul_le_mul_of_nonneg_right hK_8B2 h_l2v
      have hc_lE := mul_le_mul_of_nonneg_right hK_8B2 (mul_nonneg hlam4 h_l2E)
      have hc_ldE := mul_le_mul_of_nonneg_right hK_24B2 (mul_nonneg hlam4 h_divE)
      have hc_l4 := mul_le_mul_of_nonneg_right hK_24B4 hlam4
      have hc_W2 := mul_le_mul_of_nonneg_right
        (by dsimp only [K]; linarith only [hB4_ge0] : 32 * sobolevSupConst ≤ K) h_W2
      linarith only [hid, h1, h1b, h2, hb2, h3, hb3, h4, hb4, h5, h5b, h6, h6b, h7, h7b, h8, h8b,
        hc_z, hc_E, hc_v, hc_lE, hc_ldE, hc_l4, hc_W2,
        show K * (torusL2Sq (errTotalDensity nLam pLam n p t) +
            torusVecL2Sq (errVec ELam E t) + torusVecL2Sq (errVec vLam v t)) +
          K * lam ^ 4 * (torusVecL2Sq (errVec ELam E t) +
            torusL2Sq (torusDiv (errVec ELam E t))) +
          K * (weightedNormSq lam (errTotalDensity nLam pLam n p)
            (errVec ELam E) (errVec vLam v) t) ^ 2 + K * lam ^ 4 =
          K * torusL2Sq (errTotalDensity nLam pLam n p t) +
          K * torusVecL2Sq (errVec ELam E t) +
          K * torusVecL2Sq (errVec vLam v t) +
          K * (lam ^ 4 * torusVecL2Sq (errVec ELam E t)) +
          K * (lam ^ 4 * torusL2Sq (torusDiv (errVec ELam E t))) +
          K * (weightedNormSq lam (errTotalDensity nLam pLam n p)
            (errVec ELam E) (errVec vLam v) t) ^ 2 + K * lam ^ 4 by ring]
    · refine ⟨1, zero_lt_one, fun {_ _ _ _ _ _ _ _} _ hT _ _ ↦
        False.elim (hT_lim (lt_of_lt_of_le hT (min_le_left _ _)))⟩
  · refine ⟨1, zero_lt_one, fun {_ _ _ _ _ _ _ _} _ _ _ ht ↦
      False.elim (hT0 (le_trans ht.1 ht.2))⟩

private lemma err_electric_l2_identity {lam μ : ℝ} {D : UnitAddTorus (Fin 3) → ℝ}
    {T₀ TStar : WithTop ℝ} {nLam pLam ΦLam pressLam n p Φ press : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {ELam vLam E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hSol : IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam)
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    {t : ℝ} (ht : t ∈ timeInterval (min T₀ TStar)) :
    lam ^ 2 * (∫ x, vecDot (errVec ELam E t x) (vecTimeDeriv (errVec ELam E) t x)) +
        lam ^ 2 * torusL2Sq (torusDiv (errVec ELam E t)) +
        (∫ x, totalDensity n p t x * vecSq (errVec ELam E t x)) =
      -lam ^ 2 * (∫ x, vecDot (errVec ELam E t x)
          (fun j ↦ vecTimeDeriv E t x j - torusGrad (torusDiv (E t)) x j)) -
        (∫ x, vecDot (errVec ELam E t x) (fun j ↦ errTotalDensity nLam pLam n p t x * E t x j)) -
        (∫ x, vecDot (errVec ELam E t x)
          (fun j ↦ errTotalDensity nLam pLam n p t x * errVec ELam E t x j)) +
        (∫ x, vecDot (errVec ELam E t x) (fun j ↦ D x * errVec vLam v t x j)) -
        lam ^ 2 * (∫ x, vecDot (errVec ELam E t x)
          (fun j ↦ errVec vLam v t x j * torusDiv (E t) x)) -
        lam ^ 2 * (∫ x, vecDot (errVec ELam E t x)
          (fun j ↦ v t x j * torusDiv (E t) x)) -
        lam ^ 2 * (∫ x, vecDot (errVec ELam E t x)
          (fun j ↦ errVec vLam v t x j * torusDiv (errVec ELam E t) x)) -
        lam ^ 2 * (∫ x, vecDot (errVec ELam E t x)
          (fun j ↦ v t x j * torusDiv (errVec ELam E t) x)) := by
  obtain ⟨ht0, _⟩ := mem_timeInterval_min_iff.1 ht
  have hΦTil := (isSmoothOnTimeTorus_errScalar hSol.smooth_ΦLam hLim.smooth_Φ).at_time ht
  have hz := (isSmoothOnTimeTorus_errTotalDensity hSol.smooth_nLam hSol.smooth_pLam
    hLim.smooth_n hLim.smooth_p).at_time ht
  have hETil_time := isSmoothVecOnTimeTorus_errVec hSol.smooth_ELam hLim.smooth_E
  have hETil := hETil_time.at_time ht
  have hvTil := (isSmoothVecOnTimeTorus_errVec hSol.smooth_vLam hLim.smooth_v).at_time ht
  have hE := hLim.smooth_E.at_time ht0
  have hEt := hLim.smooth_E.vecTimeDeriv.at_time ht0
  have hv := hLim.smooth_v.at_time ht0
  have hZ := (hLim.smooth_n.totalDensity hLim.smooth_p).at_time ht0
  have hD := hLim.smooth_D
  have hpot : ∀ x j, errVec ELam E t x j = -torusGrad (errScalar ΦLam Φ t) x j :=
    errElectric_eq_neg_grad_errPot hSol hLim ht
  set Φt := errScalar ΦLam Φ t
  set Et := errVec ELam E t
  set zt := errTotalDensity nLam pLam n p t
  set vt := errVec vLam v t
  have hE_c := (isSmoothTorusVec_iff _).1 hE
  have hv_c := (isSmoothTorusVec_iff _).1 hv
  have hETil_c := (isSmoothTorusVec_iff _).1 hETil
  have hvTil_c := (isSmoothTorusVec_iff _).1 hvTil
  set FL1 : UnitAddTorus (Fin 3) → Fin 3 → ℝ :=
    fun y j ↦ vecTimeDeriv (errVec ELam E) t y j - torusGrad (torusDiv Et) y j
  set FL2 : UnitAddTorus (Fin 3) → Fin 3 → ℝ := fun y j ↦ totalDensity n p t y * Et y j
  set FR1 : UnitAddTorus (Fin 3) → Fin 3 → ℝ :=
    fun y j ↦ vecTimeDeriv E t y j - torusGrad (torusDiv (E t)) y j
  set FR2 : UnitAddTorus (Fin 3) → Fin 3 → ℝ := fun y j ↦ zt y * E t y j
  set FR3 : UnitAddTorus (Fin 3) → Fin 3 → ℝ := fun y j ↦ zt y * Et y j
  set FR4 : UnitAddTorus (Fin 3) → Fin 3 → ℝ := fun y j ↦ D y * vt y j
  set FR5 : UnitAddTorus (Fin 3) → Fin 3 → ℝ :=
    fun y j ↦ vt y j * torusDiv (E t) y + v t y j * torusDiv (E t) y
  set FR6 : UnitAddTorus (Fin 3) → Fin 3 → ℝ :=
    fun y j ↦ vt y j * torusDiv Et y + v t y j * torusDiv Et y
  have sfL1 : IsSmoothTorusVec FL1 :=
    (hETil_time.vecTimeDeriv.at_time ht).sub hETil.torusDiv.torusGrad
  have sfL2 : IsSmoothTorusVec FL2 := IsSmoothTorusVec.scalar_mul hZ hETil
  have sfR1 : IsSmoothTorusVec FR1 := hEt.sub hE.torusDiv.torusGrad
  have sfR2 : IsSmoothTorusVec FR2 := IsSmoothTorusVec.scalar_mul hz hE
  have sfR3 : IsSmoothTorusVec FR3 := IsSmoothTorusVec.scalar_mul hz hETil
  have sfR4 : IsSmoothTorusVec FR4 := IsSmoothTorusVec.scalar_mul hD hvTil
  have sfR5 : IsSmoothTorusVec FR5 :=
    ((isSmoothTorusVec_iff _).2 fun j ↦ (hvTil_c j).mul hE.torusDiv).add
      ((isSmoothTorusVec_iff _).2 fun j ↦ (hv_c j).mul hE.torusDiv)
  have sfR6 : IsSmoothTorusVec FR6 :=
    ((isSmoothTorusVec_iff _).2 fun j ↦ (hvTil_c j).mul hETil.torusDiv).add
      ((isSmoothTorusVec_iff _).2 fun j ↦ (hv_c j).mul hETil.torusDiv)
  have hcomm_E : ∀ x, timeDeriv (fun s ↦ torusDiv (E s)) t x - torusLaplacian (torusDiv (E t)) x =
      torusDiv FR1 x := fun x ↦ by
    rw [timeDeriv_torusDiv hLim.smooth_E ht0 x, ← torusDiv_torusGrad,
      torusDiv_sub hEt hE.torusDiv.torusGrad x]
  have hcomm_Et : ∀ x, timeDeriv (fun s ↦ torusDiv (errVec ELam E s)) t x -
      torusDiv (torusGrad (torusDiv Et)) x = torusDiv FL1 x := fun x ↦ by
    rw [timeDeriv_torusDiv hETil_time ht x, torusDiv_sub (hETil_time.vecTimeDeriv.at_time ht)
      hETil.torusDiv.torusGrad x]
  have hpde : ∀ x, lam ^ 2 * (Φt x * torusDiv FL1 x) + Φt x * torusDiv FL2 x =
      -lam ^ 2 * (Φt x * torusDiv FR1 x) - Φt x * torusDiv FR2 x - Φt x * torusDiv FR3 x +
        Φt x * torusDiv FR4 x - lam ^ 2 * (Φt x * torusDiv FR5 x) -
        lam ^ 2 * (Φt x * torusDiv FR6 x) := fun x ↦ by
    have h1 := reduced_err_electric_eq hSol hLim ht x
    rw [hcomm_Et x, hcomm_E x] at h1
    linear_combination Φt x * h1
  have hint_eq := congrArg (fun f : UnitAddTorus (Fin 3) → ℝ ↦ ∫ x, f x) (funext hpde)
  rw [integral_add_smooth ((hΦTil.mul sfL1.torusDiv).smul _) (hΦTil.mul sfL2.torusDiv),
    integral_sub_smooth ((((((hΦTil.mul sfR1.torusDiv).smul _).sub (hΦTil.mul sfR2.torusDiv)).sub
      (hΦTil.mul sfR3.torusDiv)).add (hΦTil.mul sfR4.torusDiv)).sub
      ((hΦTil.mul sfR5.torusDiv).smul _)) ((hΦTil.mul sfR6.torusDiv).smul _),
    integral_sub_smooth (((((hΦTil.mul sfR1.torusDiv).smul _).sub (hΦTil.mul sfR2.torusDiv)).sub
      (hΦTil.mul sfR3.torusDiv)).add (hΦTil.mul sfR4.torusDiv)) ((hΦTil.mul sfR5.torusDiv).smul _),
    integral_add_smooth ((((hΦTil.mul sfR1.torusDiv).smul _).sub (hΦTil.mul sfR2.torusDiv)).sub
      (hΦTil.mul sfR3.torusDiv)) (hΦTil.mul sfR4.torusDiv),
    integral_sub_smooth (((hΦTil.mul sfR1.torusDiv).smul _).sub (hΦTil.mul sfR2.torusDiv))
      (hΦTil.mul sfR3.torusDiv),
    integral_sub_smooth ((hΦTil.mul sfR1.torusDiv).smul _) (hΦTil.mul sfR2.torusDiv),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_pot_mul_torusDiv_eq hΦTil sfL1 hpot, integral_pot_mul_torusDiv_eq hΦTil sfL2 hpot,
    integral_pot_mul_torusDiv_eq hΦTil sfR1 hpot, integral_pot_mul_torusDiv_eq hΦTil sfR2 hpot,
    integral_pot_mul_torusDiv_eq hΦTil sfR3 hpot, integral_pot_mul_torusDiv_eq hΦTil sfR4 hpot,
    integral_pot_mul_torusDiv_eq hΦTil sfR5 hpot, integral_pot_mul_torusDiv_eq hΦTil sfR6 hpot,
    integral_vecDot_add hETil ((isSmoothTorusVec_iff _).2 fun j ↦ (hvTil_c j).mul hE.torusDiv)
      ((isSmoothTorusVec_iff _).2 fun j ↦ (hv_c j).mul hE.torusDiv),
    integral_vecDot_add hETil ((isSmoothTorusVec_iff _).2 fun j ↦ (hvTil_c j).mul hETil.torusDiv)
      ((isSmoothTorusVec_iff _).2 fun j ↦ (hv_c j).mul hETil.torusDiv)] at hint_eq
  have hL1 : (∫ x, vecDot (Et x) (FL1 x)) =
      (∫ x, vecDot (Et x) (vecTimeDeriv (errVec ELam E) t x)) + torusL2Sq (torusDiv Et) := by
    have hpt : (fun x ↦ vecDot (Et x) (FL1 x)) =
        fun x ↦ vecDot (Et x) (vecTimeDeriv (errVec ELam E) t x) -
          vecDot (torusGrad (torusDiv Et) x) (Et x) := funext fun x ↦ by
      simp only [FL1, vecDot_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpt, integral_sub_smooth (hETil.vecDot (hETil_time.vecTimeDeriv.at_time ht))
      (hETil.torusDiv.torusGrad.vecDot hETil), sub_eq_add_neg,
      ← integral_mul_torusDiv hETil.torusDiv hETil]
    simp only [torusL2Sq_def, sq]
  have hL2 : (∫ x, vecDot (Et x) (FL2 x)) = ∫ x, totalDensity n p t x * vecSq (Et x) := by
    congr 1; funext x
    simp only [FL2, vecDot_apply, vecSq_apply, Finset.mul_sum, sq]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hL1, hL2] at hint_eq
  dsimp only [FR1, FR2, FR3, FR4] at hint_eq
  dsimp only [Et, zt, vt] at hint_eq ⊢
  linear_combination hint_eq

private lemma abs_integral_vecDot_mul_torusDiv_pot_le
    {Φt : UnitAddTorus (Fin 3) → ℝ} {Et vt : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hΦt : IsSmoothTorus Φt) (hEt : IsSmoothTorusVec Et) (hvt : IsSmoothTorusVec vt)
    (hpot : ∀ x j, Et x j = -torusGrad Φt x j) (hdiv : ∀ x, torusDiv vt x = 0)
    {B : ℝ} (hB0 : 0 ≤ B) (hgradv : ∀ x j k, |torusGrad (fun y ↦ vt y k) x j| ≤ B) :
    |∫ x : UnitAddTorus (Fin 3), vecDot (Et x) (fun j ↦ vt x j * torusDiv Et x)| ≤
      3 * B * torusVecL2Sq Et := by
  let w : UnitAddTorus (Fin 3) → ℝ := fun x ↦ vecDot (vt x) (Et x)
  have hw : IsSmoothTorus w := hvt.vecDot hEt
  have heq : (fun x ↦ vecDot (Et x) (fun j ↦ vt x j * torusDiv Et x)) =
      fun x ↦ w x * torusDiv Et x := funext fun x ↦ by
    simp only [w, vecDot_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq, integral_mul_torusDiv hw hEt, abs_neg]
  have hEt_sym : ∀ i j : Fin 3, ∀ x,
      TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ Et y i) j x =
        TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ Et y j) i x := fun i j x ↦ by
    have hi : (fun y ↦ Et y i) = fun y ↦ -TauCeti.UnitAddTorus.torusPartDeriv Φt i y :=
      funext fun y ↦ by rw [hpot y i, torusGrad_apply]
    have hj : (fun y ↦ Et y j) = fun y ↦ -TauCeti.UnitAddTorus.torusPartDeriv Φt j y :=
      funext fun y ↦ by rw [hpot y j, torusGrad_apply]
    rw [hi, hj, torusPartDeriv_neg (hΦt.torusPartDeriv i) j x,
      torusPartDeriv_neg (hΦt.torusPartDeriv j) i x, torusPartDeriv_comm hΦt i j x]
  have hvt_c := (isSmoothTorusVec_iff _).1 hvt
  have hEt_c := (isSmoothTorusVec_iff _).1 hEt
  have hgrad_w : ∀ x j, torusGrad w x j =
      (∑ i : Fin 3, torusGrad (fun y ↦ vt y i) x j * Et x i) +
        (∑ i : Fin 3, vt x i * TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ Et y j) i x) :=
    fun x j ↦ by
      rw [torusGrad_apply]
      dsimp only [w]
      simp only [vecDot_apply]
      rw [torusPartDeriv_finsetSum Finset.univ (fun i _ ↦ (hvt_c i).mul (hEt_c i)) j x,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [torusPartDeriv_mul (hvt_c i).contDiff_one (hEt_c i).contDiff_one j x, torusGrad_apply,
        hEt_sym i j x]
  have hsm_gv : ∀ i j : Fin 3, IsSmoothTorus (fun x ↦ torusGrad (fun y ↦ vt y i) x j) :=
    fun i j ↦ by
      rw [show (fun x ↦ torusGrad (fun y ↦ vt y i) x j) =
        TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ vt y i) j from
        funext fun x ↦ torusGrad_apply (fun y ↦ vt y i) x j]
      exact (hvt_c i).torusPartDeriv j
  have hsplit : (fun x ↦ vecDot (torusGrad w x) (Et x)) = fun x ↦
      (∑ j : Fin 3, ∑ i : Fin 3, torusGrad (fun y ↦ vt y i) x j * (Et x i * Et x j)) +
        ∑ j : Fin 3, vecDot (vt x) (torusGrad (fun y ↦ Et y j) x) * Et x j := funext fun x ↦ by
    simp only [vecDot_apply, hgrad_w, add_mul, Finset.sum_add_distrib, Finset.sum_mul,
      torusGrad_apply]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hsm1 : IsSmoothTorus
      (fun x ↦ ∑ j : Fin 3, ∑ i : Fin 3, torusGrad (fun y ↦ vt y i) x j * (Et x i * Et x j)) :=
    isSmoothTorus_finsetSum Finset.univ fun j _ ↦
      isSmoothTorus_finsetSum Finset.univ fun i _ ↦
        ((hsm_gv i j).mul ((hEt_c i).mul (hEt_c j)))
  have hsm2 : IsSmoothTorus
      (fun x ↦ ∑ j : Fin 3, vecDot (vt x) (torusGrad (fun y ↦ Et y j) x) * Et x j) :=
    isSmoothTorus_finsetSum Finset.univ fun j _ ↦ (hvt.vecDot (hEt_c j).torusGrad).mul (hEt_c j)
  have hadv0 : ∀ j : Fin 3,
      ∫ x : UnitAddTorus (Fin 3), vecDot (vt x) (torusGrad (fun y ↦ Et y j) x) * Et x j = 0 :=
    fun j ↦ by
      have hskew := integral_advect_scalar_mul hvt (hEt_c j) (hEt_c j) hdiv
      have hcomm : (fun x ↦ Et x j * vecDot (vt x) (torusGrad (fun y ↦ Et y j) x)) =
          fun x ↦ vecDot (vt x) (torusGrad (fun y ↦ Et y j) x) * Et x j :=
        funext fun x ↦ mul_comm _ _
      rw [hcomm] at hskew
      linarith only [hskew]
  have hint_zero : ∫ x : UnitAddTorus (Fin 3),
      ∑ j : Fin 3, vecDot (vt x) (torusGrad (fun y ↦ Et y j) x) * Et x j = 0 := by
    rw [integral_finsetSum Finset.univ fun j _ ↦
      integrable_of_isSmoothTorus ((hvt.vecDot (hEt_c j).torusGrad).mul (hEt_c j))]
    exact Finset.sum_eq_zero fun j _ ↦ hadv0 j
  rw [hsplit, integral_add (integrable_of_isSmoothTorus hsm1) (integrable_of_isSmoothTorus hsm2),
    hint_zero, add_zero,
    integral_finsetSum Finset.univ fun j _ ↦ integrable_of_isSmoothTorus
      (isSmoothTorus_finsetSum Finset.univ fun i _ ↦
        ((hsm_gv i j).mul ((hEt_c i).mul (hEt_c j))))]
  have hterm : ∀ i j : Fin 3,
      |∫ x : UnitAddTorus (Fin 3), torusGrad (fun y ↦ vt y i) x j * (Et x i * Et x j)| ≤
        (B / 2) * (torusL2Sq (fun x ↦ Et x i) + torusL2Sq (fun x ↦ Et x j)) := fun i j ↦ by
    have hsm_ij := (hsm_gv i j).mul ((hEt_c i).mul (hEt_c j))
    have hsm_bd := (((hEt_c i).mul (hEt_c i)).add ((hEt_c j).mul (hEt_c j))).smul (B / 2)
    have hpt : ∀ x, |torusGrad (fun y ↦ vt y i) x j * (Et x i * Et x j)| ≤
        (B / 2) * (Et x i * Et x i + Et x j * Et x j) := fun x ↦ by
      rw [abs_mul, abs_mul]
      have h1 : |torusGrad (fun y ↦ vt y i) x j| ≤ B := hgradv x j i
      have h2 : |Et x i| * |Et x j| ≤ (1 / 2 : ℝ) * (Et x i * Et x i + Et x j * Et x j) := by
        have hs : 0 ≤ (|Et x i| - |Et x j|) ^ 2 := sq_nonneg _
        nlinarith only [hs, sq_abs (Et x i), sq_abs (Et x j)]
      have hmul := mul_le_mul h1 h2 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hB0
      linarith only [hmul, show B * ((1 / 2 : ℝ) * (Et x i * Et x i + Et x j * Et x j)) =
        (B / 2) * (Et x i * Et x i + Et x j * Et x j) by ring]
    have hint_le : |∫ x, torusGrad (fun y ↦ vt y i) x j * (Et x i * Et x j)| ≤
        ∫ x, (B / 2) * (Et x i * Et x i + Et x j * Et x j) :=
      abs_integral_le_integral_abs.trans
        (integral_mono (integrable_of_isSmoothTorus hsm_ij).abs
          (integrable_of_isSmoothTorus hsm_bd) hpt)
    have hint_eq : ∫ x, (B / 2) * (Et x i * Et x i + Et x j * Et x j) =
        (B / 2) * (torusL2Sq (fun x ↦ Et x i) + torusL2Sq (fun x ↦ Et x j)) := by
      rw [integral_const_mul,
        integral_add_smooth ((hEt_c i).mul (hEt_c i)) ((hEt_c j).mul (hEt_c j)),
        torusL2Sq_def, torusL2Sq_def]
      simp only [sq]
    linarith only [hint_le, hint_eq]
  have hsum_bd : |∑ j : Fin 3, ∫ x : UnitAddTorus (Fin 3),
        ∑ i : Fin 3, torusGrad (fun y ↦ vt y i) x j * (Et x i * Et x j)| ≤
      ∑ j : Fin 3, ∑ i : Fin 3,
        (B / 2) * (torusL2Sq (fun x ↦ Et x i) + torusL2Sq (fun x ↦ Et x j)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_of_isSmoothTorus ((hsm_gv i j).mul ((hEt_c i).mul (hEt_c j)))]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hterm i j)
  have hsum_eval : (∑ j : Fin 3, ∑ i : Fin 3,
        (B / 2) * (torusL2Sq (fun x ↦ Et x i) + torusL2Sq (fun x ↦ Et x j))) =
      3 * B * torusVecL2Sq Et := by
    simp only [Fin.sum_univ_three, torusVecL2Sq_def]; ring
  linarith only [hsum_bd, hsum_eval]

/-- `λ^2`-weighted `L^2` differential energy inequality (eq. (2.23)) for the electric field
error `Ẽ^λ = E^λ - E`. -/
theorem err_electric_l2_deriv_le {μ κ₀ : ℝ} {D : UnitAddTorus (Fin 3) → ℝ}
    {T₀ : WithTop ℝ} {n p Φ press : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ} {T : ℝ}
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    (hκ₀ : ∀ s ∈ timeInterval T₀, ∀ x, κ₀ ≤ n s x + p s x) (hκ₀_pos : 0 < κ₀) :
    ∃ K > 0, ∃ lam₀ > 0, ∀ {lam : ℝ} {TStar : WithTop ℝ}
      {nLam pLam ΦLam pressLam : ℝ → UnitAddTorus (Fin 3) → ℝ}
      {ELam vLam : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ},
      IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam →
      lam ≤ lam₀ → (T : WithTop ℝ) < min T₀ TStar →
      ∀ t ∈ Set.Icc 0 T,
        lam ^ 2 * (2 * ∫ x, vecDot (errVec ELam E t x) (vecTimeDeriv (errVec ELam E) t x)) +
            2 * lam ^ 2 * torusL2Sq (torusDiv (errVec ELam E t)) +
            κ₀ * torusVecL2Sq (errVec ELam E t) ≤
          K * (torusL2Sq (errTotalDensity nLam pLam n p t) + torusVecL2Sq (errVec vLam v t)) +
          K * (weightedNormSq lam (errTotalDensity nLam pLam n p)
            (errVec ELam E) (errVec vLam v) t) ^ 2 +
          K * lam ^ 4 := by
  by_cases hT0 : 0 ≤ T
  · by_cases hT_lim : (T : WithTop ℝ) < T₀
    · obtain ⟨bg⟩ := get_localBgBounds hLim hT0 hT_lim
      let B := bg.B
      have hB_ge : 1 ≤ B := bg.hB
      refine ⟨(210 * B ^ 4 + 56 * sobolevSupConst) / κ₀,
        by have := sobolevSupConst_pos; positivity,
        min 1 (Real.sqrt (κ₀ / (12 * B ^ 2))),
        lt_min zero_lt_one (Real.sqrt_pos.2 (by positivity)), ?_⟩
      intro lam TStar nLam pLam ΦLam pressLam ELam vLam hSol hlam hT t ht
      have ht_min : t ∈ timeInterval (min T₀ TStar) := Icc_subset_timeInterval hT ht
      obtain ⟨ht0, _⟩ := mem_timeInterval_min_iff.1 ht_min
      have hΦTil := (isSmoothOnTimeTorus_errScalar hSol.smooth_ΦLam hLim.smooth_Φ).at_time ht_min
      have hz := (isSmoothOnTimeTorus_errTotalDensity hSol.smooth_nLam hSol.smooth_pLam
        hLim.smooth_n hLim.smooth_p).at_time ht_min
      have hETil := (isSmoothVecOnTimeTorus_errVec hSol.smooth_ELam hLim.smooth_E).at_time ht_min
      have hvTil := (isSmoothVecOnTimeTorus_errVec hSol.smooth_vLam hLim.smooth_v).at_time ht_min
      have hE := hLim.smooth_E.at_time ht0
      have hEt := hLim.smooth_E.vecTimeDeriv.at_time ht0
      have hv := hLim.smooth_v.at_time ht0
      have hZ := (hLim.smooth_n.totalDensity hLim.smooth_p).at_time ht0
      have hD := hLim.smooth_D
      have hB0 : 0 ≤ B := by linarith only [hB_ge]
      have hε : (0 : ℝ) < κ₀ / 28 := by positivity
      have h4ε : (1 : ℝ) / (4 * (κ₀ / 28)) = 7 / κ₀ := by field_simp; ring
      have hcomm : ∀ (f : UnitAddTorus (Fin 3) → ℝ) (F : UnitAddTorus (Fin 3) → Fin 3 → ℝ),
          torusVecL2Sq (fun x j ↦ f x * F x j) = torusVecL2Sq (fun x j ↦ F x j * f x) :=
        fun f F ↦ by congr 1; funext x j; ring
      have h1 := lam_sq_neg_integral_vecDot_le_eps_add hETil (hEt.sub hE.torusDiv.torusGrad)
        lam hε
      have h1b :
          torusVecL2Sq (fun x j ↦ vecTimeDeriv E t x j - torusGrad (torusDiv (E t)) x j) ≤
            12 * B ^ 2 := by
        have h1b' := torusVecL2Sq_le_three_sq_of_sup (hEt.sub hE.torusDiv.torusGrad)
          (B := 2 * B) fun x j ↦
            (abs_sub _ _).trans (by linarith only [bg.hEt t ht x j, bg.hgraddE t ht x j])
        linarith only [h1b', show 3 * (2 * B) ^ 2 = 12 * B ^ 2 by ring]
      have h2 := neg_integral_vecDot_le_eps_add hETil (hE.scalar_mul hz) hε
      have h2b := (hcomm (errTotalDensity nLam pLam n p t) (E t)).trans_le
        (torusVecL2Sq_vec_mul_scalar_le_sup hE hz (bg.hE t ht))
      have h3 := neg_integral_vecDot_le_eps_add hETil (hETil.scalar_mul hz) hε
      have h3b := torusVecL2Sq_scalar_vec_le_weightedNormSq_sq
        (lam := lam) (z := errTotalDensity nLam pLam n p)
        (E := errVec ELam E) (v := errVec vLam v) hz hETil
      have h4 := integral_vecDot_le_eps_add' hETil (hvTil.scalar_mul hD) hε
      have h4b := torusVecL2Sq_scalar_mul_le_sup hD hvTil bg.hD
      have hvTil_c := (isSmoothTorusVec_iff _).1 hvTil
      have hv_c := (isSmoothTorusVec_iff _).1 hv
      have h5 := neg_integral_vecDot_le_eps_add hETil
        ((isSmoothTorusVec_iff _).2 fun j ↦ (hvTil_c j).mul hE.torusDiv) hε
      have h5b := (hcomm (torusDiv (E t)) (errVec vLam v t)).symm.trans_le
        (torusVecL2Sq_scalar_mul_le_sup hE.torusDiv hvTil (bg.hdE t ht))
      have h6 := lam_sq_neg_integral_vecDot_le_eps_add hETil
        ((isSmoothTorusVec_iff _).2 fun j ↦ (hv_c j).mul hE.torusDiv) lam hε
      have h6b : torusVecL2Sq (fun x j ↦ v t x j * torusDiv (E t) x) ≤ 3 * B ^ 4 := by
        have h6b' := torusVecL2Sq_le_three_sq_of_sup
          ((isSmoothTorusVec_iff _).2 fun j ↦ (hv_c j).mul hE.torusDiv) (B := B ^ 2)
          fun x j ↦ by
            rw [abs_mul, sq]
            exact mul_le_mul (bg.hv t ht x j) (bg.hdE t ht x) (abs_nonneg _) hB0
        linarith only [h6b', show 3 * (B ^ 2) ^ 2 = 3 * B ^ 4 by ring]
      have h7 := neg_integral_vecDot_le_eps_add hETil
        ((isSmoothTorusVec_iff _).2 fun j ↦ (hvTil_c j).mul hETil.torusDiv) hε
      have h7b := lam_sq_torusVecL2Sq_v_divE_le_weightedNormSq_sq
        (lam := lam) (z := errTotalDensity nLam pLam n p)
        (E := errVec ELam E) (v := errVec vLam v) hvTil hETil
      have h8_abs := abs_integral_vecDot_mul_torusDiv_pot_le hΦTil hETil hv
        (errElectric_eq_neg_grad_errPot hSol hLim ht_min) (hLim.div_vel_eq ht0) hB0
        (bg.hgradv t ht)
      have h8 : -∫ x, vecDot (errVec ELam E t x) (fun j ↦ v t x j * torusDiv (errVec ELam E t) x) ≤
          3 * B * torusVecL2Sq (errVec ELam E t) := (neg_le_abs _).trans h8_abs
      rw [h4ε] at h1 h2 h3 h4 h5 h6 h7
      have hcoerc := coercive_totalDensity_vec hZ
        (fun x ↦ by rw [totalDensity_apply]; exact hκ₀ t ht0 x) hETil
      have hid := err_electric_l2_identity hSol hLim ht_min
      have hlam0 : 0 ≤ lam := hSol.lam_pos.le
      have hlam_le1 : lam ≤ 1 := hlam.trans (min_le_left _ _)
      have hlam2_le1 : lam ^ 2 ≤ 1 := by nlinarith only [hlam0, hlam_le1]
      have hlam2 : 0 ≤ lam ^ 2 := sq_nonneg lam
      have hlam4 : 0 ≤ lam ^ 4 := by positivity
      have hlam_sq_le_k : 12 * B ^ 2 * lam ^ 2 ≤ κ₀ := by
        have hpow := pow_le_pow_left₀ hlam0 (hlam.trans (min_le_right _ _)) 2
        rw [Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity)] at hpow
        linarith only [hpow]
      have hB2_ge1 : 1 ≤ B ^ 2 := by nlinarith only [hB_ge]
      have hB2_le : B ^ 2 ≤ B ^ 4 := by
        have hsq : B ^ 4 = B ^ 2 * B ^ 2 := by ring
        nlinarith only [hB2_ge1, sq_nonneg B, hsq]
      have hB_le_B2 : B ≤ B ^ 2 := by nlinarith only [hB_ge]
      have hB4_ge0 : 0 ≤ B ^ 4 := by linarith only [hB2_ge1, hB2_le]
      obtain ⟨h_l2z, h_l2E, h_l2v, _, h_W2⟩ :=
        error_terms_nonneg lam nLam pLam n p ELam vLam E v t
      have hS := sobolevSupConst_pos.le
      set Z2 := torusL2Sq (errTotalDensity nLam pLam n p t)
      set E2 := torusVecL2Sq (errVec ELam E t)
      set V2 := torusVecL2Sq (errVec vLam v t)
      set W2 := (weightedNormSq lam (errTotalDensity nLam pLam n p)
        (errVec ELam E) (errVec vLam v) t) ^ 2
      set K := (210 * B ^ 4 + 56 * sobolevSupConst) / κ₀
      have hκ_ne : κ₀ ≠ 0 := hκ₀_pos.ne'
      have h7κ : (0 : ℝ) ≤ 7 / κ₀ := by positivity
      have hs1 : 2 * (-lam ^ 2 * ∫ x, vecDot (errVec ELam E t x)
            (fun j ↦ vecTimeDeriv E t x j - torusGrad (torusDiv (E t)) x j)) ≤
          (κ₀ / 14) * E2 + (168 * B ^ 2 / κ₀) * lam ^ 4 := by
        have hm1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1b hlam4) h7κ
        have hm2 := mul_le_mul_of_nonneg_left
          (by linarith only [h1, hm1] :
            -lam ^ 2 * ∫ x, vecDot (errVec ELam E t x)
              (fun j ↦ vecTimeDeriv E t x j - torusGrad (torusDiv (E t)) x j) ≤
            (κ₀ / 28) * E2 + (7 / κ₀) * (lam ^ 4 * (12 * B ^ 2))) zero_le_two
        linarith only [hm2,
          show 2 * ((κ₀ / 28) * E2 + (7 / κ₀) * (lam ^ 4 * (12 * B ^ 2))) =
            (κ₀ / 14) * E2 + (168 * B ^ 2 / κ₀) * lam ^ 4 by ring]
      have hs2 : 2 * (-(∫ x, vecDot (errVec ELam E t x)
            (fun j ↦ errTotalDensity nLam pLam n p t x * E t x j))) ≤
          (κ₀ / 14) * E2 + (42 * B ^ 2 / κ₀) * Z2 := by
        have hm0 := mul_le_mul_of_nonneg_left h2b h7κ
        have hm := mul_le_mul_of_nonneg_left
          (by linarith only [h2, hm0] :
            -(∫ x, vecDot (errVec ELam E t x)
              (fun j ↦ errTotalDensity nLam pLam n p t x * E t x j)) ≤
            (κ₀ / 28) * E2 + (7 / κ₀) * (3 * B ^ 2 * Z2)) zero_le_two
        linarith only [hm,
          show 2 * ((κ₀ / 28) * E2 + (7 / κ₀) * (3 * B ^ 2 * Z2)) =
            (κ₀ / 14) * E2 + (42 * B ^ 2 / κ₀) * Z2 by ring]
      have hs3 : 2 * (-(∫ x, vecDot (errVec ELam E t x)
            (fun j ↦ errTotalDensity nLam pLam n p t x * errVec ELam E t x j))) ≤
          (κ₀ / 14) * E2 + (14 * sobolevSupConst / κ₀) * W2 := by
        have hm0 := mul_le_mul_of_nonneg_left h3b h7κ
        have hm := mul_le_mul_of_nonneg_left
          (by linarith only [h3, hm0] :
            -(∫ x, vecDot (errVec ELam E t x)
              (fun j ↦ errTotalDensity nLam pLam n p t x * errVec ELam E t x j)) ≤
            (κ₀ / 28) * E2 + (7 / κ₀) * (sobolevSupConst * W2)) zero_le_two
        linarith only [hm,
          show 2 * ((κ₀ / 28) * E2 + (7 / κ₀) * (sobolevSupConst * W2)) =
            (κ₀ / 14) * E2 + (14 * sobolevSupConst / κ₀) * W2 by ring]
      have hs4 : 2 * (∫ x, vecDot (errVec ELam E t x) (fun j ↦ D x * errVec vLam v t x j)) ≤
          (κ₀ / 14) * E2 + (14 * B ^ 2 / κ₀) * V2 := by
        have hm0 := mul_le_mul_of_nonneg_left h4b h7κ
        have hm := mul_le_mul_of_nonneg_left
          (by linarith only [h4, hm0] :
            ∫ x, vecDot (errVec ELam E t x) (fun j ↦ D x * errVec vLam v t x j) ≤
            (κ₀ / 28) * E2 + (7 / κ₀) * (B ^ 2 * V2)) zero_le_two
        linarith only [hm,
          show 2 * ((κ₀ / 28) * E2 + (7 / κ₀) * (B ^ 2 * V2)) =
            (κ₀ / 14) * E2 + (14 * B ^ 2 / κ₀) * V2 by ring]
      have hs5 : 2 * (-lam ^ 2 * ∫ x, vecDot (errVec ELam E t x)
            (fun j ↦ errVec vLam v t x j * torusDiv (E t) x)) ≤
          (κ₀ / 14) * E2 + (14 * B ^ 2 / κ₀) * V2 := by
        have hm0 := mul_le_mul_of_nonneg_left h5b h7κ
        have hm1 := mul_le_mul_of_nonneg_left
          (by linarith only [h5, hm0] :
            -∫ x, vecDot (errVec ELam E t x) (fun j ↦ errVec vLam v t x j * torusDiv (E t) x) ≤
            (κ₀ / 28) * E2 + (7 / κ₀) * (B ^ 2 * V2)) (mul_nonneg zero_le_two hlam2)
        have hnn : 0 ≤ (κ₀ / 28) * E2 + (7 / κ₀) * (B ^ 2 * V2) := by positivity
        have hm2 := mul_le_mul_of_nonneg_right
          (by linarith only [hlam2_le1] : 2 * lam ^ 2 ≤ 2) hnn
        linarith only [hm1, hm2,
          show 2 * (-lam ^ 2 * ∫ x, vecDot (errVec ELam E t x)
              (fun j ↦ errVec vLam v t x j * torusDiv (E t) x)) =
            2 * lam ^ 2 * (-∫ x, vecDot (errVec ELam E t x)
              (fun j ↦ errVec vLam v t x j * torusDiv (E t) x)) by ring,
          show 2 * ((κ₀ / 28) * E2 + (7 / κ₀) * (B ^ 2 * V2)) =
            (κ₀ / 14) * E2 + (14 * B ^ 2 / κ₀) * V2 by ring]
      have hs6 : 2 * (-lam ^ 2 * ∫ x, vecDot (errVec ELam E t x)
            (fun j ↦ v t x j * torusDiv (E t) x)) ≤
          (κ₀ / 14) * E2 + (42 * B ^ 4 / κ₀) * lam ^ 4 := by
        have hm1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6b hlam4) h7κ
        have hm2 := mul_le_mul_of_nonneg_left
          (by linarith only [h6, hm1] :
            -lam ^ 2 * ∫ x, vecDot (errVec ELam E t x) (fun j ↦ v t x j * torusDiv (E t) x) ≤
            (κ₀ / 28) * E2 + (7 / κ₀) * (lam ^ 4 * (3 * B ^ 4))) zero_le_two
        linarith only [hm2,
          show 2 * ((κ₀ / 28) * E2 + (7 / κ₀) * (lam ^ 4 * (3 * B ^ 4))) =
            (κ₀ / 14) * E2 + (42 * B ^ 4 / κ₀) * lam ^ 4 by ring]
      have hs7 : 2 * (-lam ^ 2 * ∫ x, vecDot (errVec ELam E t x)
            (fun j ↦ errVec vLam v t x j * torusDiv (errVec ELam E t) x)) ≤
          (κ₀ / 14) * E2 + (42 * sobolevSupConst / κ₀) * W2 := by
        have hm1 := mul_le_mul_of_nonneg_left h7 (mul_nonneg zero_le_two hlam2)
        have hm_E : 2 * lam ^ 2 * ((κ₀ / 28) * E2) ≤ (κ₀ / 14) * E2 := by
          have := mul_le_mul_of_nonneg_right
            (by linarith only [hlam2_le1] : 2 * lam ^ 2 ≤ 2)
            (mul_nonneg (by positivity : 0 ≤ κ₀ / 28) h_l2E)
          linarith only [this,
            show 2 * lam ^ 2 * ((κ₀ / 28) * E2) = (2 * lam ^ 2) * ((κ₀ / 28) * E2) by ring,
            show 2 * ((κ₀ / 28) * E2) = (κ₀ / 14) * E2 by ring]
        have hm_W : 2 * lam ^ 2 * ((7 / κ₀) * torusVecL2Sq
              (fun x j ↦ errVec vLam v t x j * torusDiv (errVec ELam E t) x)) ≤
            (42 * sobolevSupConst / κ₀) * W2 := by
          have := mul_le_mul_of_nonneg_left h7b (by positivity : 0 ≤ 14 / κ₀)
          linarith only [this,
            show 2 * lam ^ 2 * ((7 / κ₀) * torusVecL2Sq
                (fun x j ↦ errVec vLam v t x j * torusDiv (errVec ELam E t) x)) =
              (14 / κ₀) * (lam ^ 2 * torusVecL2Sq
                (fun x j ↦ errVec vLam v t x j * torusDiv (errVec ELam E t) x)) by ring,
            show (14 / κ₀) * (3 * sobolevSupConst * W2) =
              (42 * sobolevSupConst / κ₀) * W2 by ring]
        linarith only [hm1, hm_E, hm_W,
          show 2 * (-lam ^ 2 * ∫ x, vecDot (errVec ELam E t x)
              (fun j ↦ errVec vLam v t x j * torusDiv (errVec ELam E t) x)) =
            2 * lam ^ 2 * (-∫ x, vecDot (errVec ELam E t x)
              (fun j ↦ errVec vLam v t x j * torusDiv (errVec ELam E t) x)) by ring,
          show 2 * lam ^ 2 * ((κ₀ / 28) * E2 + (7 / κ₀) * torusVecL2Sq
              (fun x j ↦ errVec vLam v t x j * torusDiv (errVec ELam E t) x)) =
            2 * lam ^ 2 * ((κ₀ / 28) * E2) + 2 * lam ^ 2 * ((7 / κ₀) * torusVecL2Sq
              (fun x j ↦ errVec vLam v t x j * torusDiv (errVec ELam E t) x)) by ring]
      have hs8 : 2 * (-lam ^ 2 * ∫ x, vecDot (errVec ELam E t x)
            (fun j ↦ v t x j * torusDiv (errVec ELam E t) x)) ≤
          (κ₀ / 2) * E2 := by
        have hm1 := mul_le_mul_of_nonneg_left h8 (mul_nonneg zero_le_two hlam2)
        have hm2 := mul_le_mul_of_nonneg_right
          (by linarith only [hB_le_B2] : 6 * B ≤ 6 * B ^ 2) (mul_nonneg hlam2 h_l2E)
        have hm3 := mul_le_mul_of_nonneg_right
          (by linarith only [hlam_sq_le_k] : 6 * B ^ 2 * lam ^ 2 ≤ κ₀ / 2) h_l2E
        linarith only [hm1, hm2, hm3,
          show 2 * (-lam ^ 2 * ∫ x, vecDot (errVec ELam E t x)
              (fun j ↦ v t x j * torusDiv (errVec ELam E t) x)) =
            2 * lam ^ 2 * (-∫ x, vecDot (errVec ELam E t x)
              (fun j ↦ v t x j * torusDiv (errVec ELam E t) x)) by ring,
          show 2 * lam ^ 2 * (3 * B * E2) = (6 * B) * (lam ^ 2 * E2) by ring,
          show (6 * B ^ 2) * (lam ^ 2 * E2) = (6 * B ^ 2 * lam ^ 2) * E2 by ring]
      have hc_z : (42 * B ^ 2 / κ₀) ≤ K := by
        dsimp only [K]; gcongr; linarith only [hB2_le, hB4_ge0, hS]
      have hc_v : (28 * B ^ 2 / κ₀) ≤ K := by
        dsimp only [K]; gcongr; linarith only [hB2_le, hB4_ge0, hS]
      have hc_W2 : (56 * sobolevSupConst / κ₀) ≤ K := by
        dsimp only [K]; gcongr; linarith only [hB4_ge0]
      have hc_lam4 : ((168 * B ^ 2 + 42 * B ^ 4) / κ₀) ≤ K := by
        dsimp only [K]
        exact div_le_div_of_nonneg_right (by linarith only [hB2_le, hB4_ge0, hS]) hκ₀_pos.le
      have hb_z := mul_le_mul_of_nonneg_right hc_z h_l2z
      have hb_v := mul_le_mul_of_nonneg_right hc_v h_l2v
      have hb_W2 := mul_le_mul_of_nonneg_right hc_W2 h_W2
      have hb_lam4 := mul_le_mul_of_nonneg_right hc_lam4 hlam4
      linarith only [hid, hcoerc, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8,
        hb_z, hb_v, hb_W2, hb_lam4,
        show (168 * B ^ 2 / κ₀) * lam ^ 4 + (42 * B ^ 4 / κ₀) * lam ^ 4 =
          ((168 * B ^ 2 + 42 * B ^ 4) / κ₀) * lam ^ 4 by ring,
        show (14 * B ^ 2 / κ₀) * V2 + (14 * B ^ 2 / κ₀) * V2 = (28 * B ^ 2 / κ₀) * V2 by ring,
        show (14 * sobolevSupConst / κ₀) * W2 + (42 * sobolevSupConst / κ₀) * W2 =
          (56 * sobolevSupConst / κ₀) * W2 by ring,
        show 7 * ((κ₀ / 14) * E2) + (κ₀ / 2) * E2 = κ₀ * E2 by ring,
        show K * (Z2 + V2) = K * Z2 + K * V2 by ring]
    · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun {_ _ _ _ _ _ _ _} _ _ hT _ _ ↦
        False.elim (hT_lim (lt_of_lt_of_le hT (min_le_left _ _)))⟩
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun {_ _ _ _ _ _ _ _} _ _ _ _ ht ↦
      False.elim (hT0 (le_trans ht.1 ht.2))⟩

private lemma err_vel_l2_identity {lam μ : ℝ} {D : UnitAddTorus (Fin 3) → ℝ}
    {T₀ TStar : WithTop ℝ} {nLam pLam ΦLam pressLam n p Φ press : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {ELam vLam E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hSol : IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam)
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    {t : ℝ} (ht : t ∈ timeInterval (min T₀ TStar)) :
    (∫ x, vecDot (errVec vLam v t x) (vecTimeDeriv (errVec vLam v) t x)) +
        μ * (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ errVec vLam v t x k))) =
      (-∫ x, vecDot (errVec vLam v t x) (torusAdvect (errVec vLam v t) (v t) x)) +
        lam ^ 2 * (∫ x, vecDot (errVec vLam v t x)
          (fun k ↦ errVec ELam E t x k * torusDiv (E t) x)) +
        lam ^ 2 * (∫ x, vecDot (errVec vLam v t x)
          (fun k ↦ E t x k * torusDiv (errVec ELam E t) x)) +
        lam ^ 2 * (∫ x, vecDot (errVec vLam v t x)
          (fun k ↦ E t x k * torusDiv (E t) x)) -
        (∫ x, vecDot (errVec vLam v t x) (fun k ↦ D x * errVec ELam E t x k)) +
        lam ^ 2 * (∫ x, vecDot (errVec vLam v t x)
          (fun k ↦ errVec ELam E t x k * torusDiv (errVec ELam E t) x)) := by
  obtain ⟨ht0, _⟩ := mem_timeInterval_min_iff.1 ht
  have hvTil_time := isSmoothVecOnTimeTorus_errVec hSol.smooth_vLam hLim.smooth_v
  have hvTil := hvTil_time.at_time ht
  have hvtTil := hvTil_time.vecTimeDeriv.at_time ht
  have hETil := (isSmoothVecOnTimeTorus_errVec hSol.smooth_ELam hLim.smooth_E).at_time ht
  have hpressTil :=
    (isSmoothOnTimeTorus_errScalar hSol.smooth_pressLam hLim.smooth_press).at_time ht
  have hE := hLim.smooth_E.at_time ht0
  have hv := hLim.smooth_v.at_time ht0
  have hD := hLim.smooth_D
  set vt := errVec vLam v t
  set Et := errVec ELam E t
  have hadv1 : ∫ x, vecDot (vt x) (torusAdvect vt vt x) = 0 := by
    rw [show (fun x ↦ vecDot (vt x) (torusAdvect vt vt x)) =
      fun x ↦ vecDot (torusAdvect vt vt x) (vt x) from funext fun x ↦ vecDot_comm _ _]
    exact integral_vecDot_torusAdvect_self_eq_zero hvTil hvTil (err_div_vel_eq hSol hLim ht)
  have hadv2 : ∫ x, vecDot (vt x) (torusAdvect (v t) vt x) = 0 := by
    rw [show (fun x ↦ vecDot (vt x) (torusAdvect (v t) vt x)) =
      fun x ↦ vecDot (torusAdvect (v t) vt x) (vt x) from funext fun x ↦ vecDot_comm _ _]
    exact integral_vecDot_torusAdvect_self_eq_zero hv hvTil (hLim.div_vel_eq ht0)
  have hgrad : ∫ x, vecDot (vt x) (torusGrad (errScalar pressLam press t) x) = 0 :=
    integral_vecDot_torusGrad_eq_zero_of_div_zero hvTil hpressTil (err_div_vel_eq hSol hLim ht)
  have hlap : μ * ∫ x, vecDot (vt x) (fun k ↦ -torusVecLaplacian vt x k) =
      μ * (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vt x k))) := by
    rw [integral_vecDot_neg_torusVecLaplacian hvTil]
  have hpde : (fun x ↦ vecDot (vt x) (vecTimeDeriv (errVec vLam v) t x) +
        μ * vecDot (vt x) (fun k ↦ -torusVecLaplacian vt x k)) =
      fun x ↦ -(vecDot (vt x) (torusAdvect vt vt x) + vecDot (vt x) (torusAdvect (v t) vt x) +
        vecDot (vt x) (torusGrad (errScalar pressLam press t) x)) -
        vecDot (vt x) (torusAdvect vt (v t) x) +
        lam ^ 2 * vecDot (vt x) (fun k ↦ Et x k * torusDiv (E t) x) +
        lam ^ 2 * vecDot (vt x) (fun k ↦ E t x k * torusDiv Et x) +
        lam ^ 2 * vecDot (vt x) (fun k ↦ E t x k * torusDiv (E t) x) -
        vecDot (vt x) (fun k ↦ D x * Et x k) +
        lam ^ 2 * vecDot (vt x) (fun k ↦ Et x k * torusDiv Et x) := funext fun x ↦ by
    simp only [vecDot_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 := reduced_err_vel_eq hSol hLim ht x k
    linear_combination vt x k * h1
  have hint_eq := congrArg (fun f : UnitAddTorus (Fin 3) → ℝ ↦ ∫ x, f x) hpde
  have hE_c := (isSmoothTorusVec_iff _).1 hE
  have hETil_c := (isSmoothTorusVec_iff _).1 hETil
  rw [integral_add_smooth (hvTil.vecDot hvtTil) ((hvTil.vecDot hvTil.torusVecLaplacian.neg).smul μ),
    integral_const_mul, hlap] at hint_eq
  have s0 := ((hvTil.vecDot (hvTil.torusAdvect hvTil)).add
    (hvTil.vecDot (hv.torusAdvect hvTil))).add (hvTil.vecDot hpressTil.torusGrad)
  have s1 := hvTil.vecDot (hvTil.torusAdvect hv)
  have s2 := (hvTil.vecDot ((isSmoothTorusVec_iff _).2 fun k ↦ (hETil_c k).mul hE.torusDiv)).smul
    (lam ^ 2)
  have s3 := (hvTil.vecDot ((isSmoothTorusVec_iff _).2 fun k ↦ (hE_c k).mul hETil.torusDiv)).smul
    (lam ^ 2)
  have s4 := (hvTil.vecDot ((isSmoothTorusVec_iff _).2 fun k ↦ (hE_c k).mul hE.torusDiv)).smul
    (lam ^ 2)
  have s5 := hvTil.vecDot (IsSmoothTorusVec.scalar_mul hD hETil)
  have s6 := (hvTil.vecDot ((isSmoothTorusVec_iff _).2 fun k ↦ (hETil_c k).mul hETil.torusDiv)).smul
    (lam ^ 2)
  rw [integral_add_smooth (((((s0.neg.sub s1).add s2).add s3).add s4).sub s5) s6,
    integral_sub_smooth ((((s0.neg.sub s1).add s2).add s3).add s4) s5,
    integral_add_smooth (((s0.neg.sub s1).add s2).add s3) s4,
    integral_add_smooth ((s0.neg.sub s1).add s2) s3,
    integral_add_smooth (s0.neg.sub s1) s2,
    integral_sub_smooth s0.neg s1, integral_neg,
    integral_add_smooth ((hvTil.vecDot (hvTil.torusAdvect hvTil)).add
      (hvTil.vecDot (hv.torusAdvect hvTil))) (hvTil.vecDot hpressTil.torusGrad),
    integral_add_smooth (hvTil.vecDot (hvTil.torusAdvect hvTil))
      (hvTil.vecDot (hv.torusAdvect hvTil)),
    hadv1, hadv2, hgrad, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul] at hint_eq
  dsimp only [vt, Et] at hint_eq ⊢
  simp only [add_zero, neg_zero, zero_sub] at hint_eq
  exact hint_eq

/-- `L^2` differential energy inequality (eq. (2.28)) for the velocity error
`ṽ^λ = v^λ - v`. -/
theorem err_vel_l2_deriv_le {μ : ℝ} {D : UnitAddTorus (Fin 3) → ℝ}
    {T₀ : WithTop ℝ} {n p Φ press : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ} {T : ℝ}
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v) :
    ∃ K > 0, ∀ {lam : ℝ} {TStar : WithTop ℝ}
      {nLam pLam ΦLam pressLam : ℝ → UnitAddTorus (Fin 3) → ℝ}
      {ELam vLam : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ},
      IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam →
      (T : WithTop ℝ) < min T₀ TStar →
      ∀ t ∈ Set.Icc 0 T,
        2 * (∫ x, vecDot (errVec vLam v t x) (vecTimeDeriv (errVec vLam v) t x)) +
            μ * (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ errVec vLam v t x k))) ≤
          K * (torusVecL2Sq (errVec vLam v t) + torusVecL2Sq (errVec ELam E t)) +
          K * lam ^ 2 *
            (torusVecL2Sq (errVec vLam v t) + torusVecL2Sq (errVec ELam E t) +
              torusL2Sq (torusDiv (errVec ELam E t))) +
          K * (weightedNormSq lam (errTotalDensity nLam pLam n p)
            (errVec ELam E) (errVec vLam v) t) ^ 2 +
          K * lam ^ 4 := by
  by_cases hT0 : 0 ≤ T
  · by_cases hT_lim : (T : WithTop ℝ) < T₀
    · obtain ⟨bg⟩ := get_localBgBounds hLim hT0 hT_lim
      let B := bg.B
      have hB_ge : 1 ≤ B := bg.hB
      refine ⟨13 * B ^ 4 + 3 * sobolevSupConst, by have := sobolevSupConst_pos; positivity, ?_⟩
      intro lam TStar nLam pLam ΦLam pressLam ELam vLam hSol hT t ht
      have ht_min : t ∈ timeInterval (min T₀ TStar) := Icc_subset_timeInterval hT ht
      obtain ⟨ht0, _⟩ := mem_timeInterval_min_iff.1 ht_min
      have hvTil := (isSmoothVecOnTimeTorus_errVec hSol.smooth_vLam hLim.smooth_v).at_time ht_min
      have hETil := (isSmoothVecOnTimeTorus_errVec hSol.smooth_ELam hLim.smooth_E).at_time ht_min
      have hE := hLim.smooth_E.at_time ht0
      have hv := hLim.smooth_v.at_time ht0
      have hD := hLim.smooth_D
      have hB0 : 0 ≤ B := by linarith only [hB_ge]
      have hε : (0 : ℝ) < 1 / 2 := by norm_num
      have h4ε : (1 : ℝ) / (4 * (1 / 2 : ℝ)) = 1 / 2 := by norm_num
      have hETil_c := (isSmoothTorusVec_iff _).1 hETil
      have hE_c := (isSmoothTorusVec_iff _).1 hE
      have hcomm : ∀ (f : UnitAddTorus (Fin 3) → ℝ) (F : UnitAddTorus (Fin 3) → Fin 3 → ℝ),
          torusVecL2Sq (fun x j ↦ f x * F x j) = torusVecL2Sq (fun x j ↦ F x j * f x) :=
        fun f F ↦ by congr 1; funext x j; ring
      have h1 := neg_integral_vecDot_le_eps_add hvTil (hvTil.torusAdvect hv) hε
      have h1b := torusVecL2Sq_advect_right_sup hvTil hv (bg.hgradv t ht)
      have h2 := integral_vecDot_le_eps_add' hvTil
        ((isSmoothTorusVec_iff _).2 fun k ↦ (hETil_c k).mul hE.torusDiv) hε
      have h2b := (hcomm _ _).symm.trans_le
        (torusVecL2Sq_scalar_mul_le_sup hE.torusDiv hETil (bg.hdE t ht))
      have h3 := integral_vecDot_le_eps_add' hvTil
        ((isSmoothTorusVec_iff _).2 fun k ↦ (hE_c k).mul hETil.torusDiv) hε
      have h3b := torusVecL2Sq_vec_mul_scalar_le_sup hE hETil.torusDiv (bg.hE t ht)
      have h4 := lam_sq_integral_vecDot_le_eps_add hvTil
        ((isSmoothTorusVec_iff _).2 fun k ↦ (hE_c k).mul hE.torusDiv) lam hε
      have h4b : torusVecL2Sq (fun x k ↦ E t x k * torusDiv (E t) x) ≤ 3 * bg.B ^ 4 := by
        have h4b' := torusVecL2Sq_le_three_sq_of_sup
          ((isSmoothTorusVec_iff _).2 fun k ↦ (hE_c k).mul hE.torusDiv) (B := bg.B ^ 2)
          fun x k ↦ by
            rw [abs_mul, sq]
            exact mul_le_mul (bg.hE t ht x k) (bg.hdE t ht x) (abs_nonneg _) hB0
        linarith only [h4b', show 3 * (bg.B ^ 2) ^ 2 = 3 * bg.B ^ 4 by ring]
      have h5 := neg_integral_vecDot_le_eps_add hvTil (hETil.scalar_mul hD) hε
      have h5b := torusVecL2Sq_scalar_mul_le_sup hD hETil bg.hD
      have h6 := lam_sq_integral_vecDot_le_eps_add hvTil
        ((isSmoothTorusVec_iff _).2 fun k ↦ (hETil_c k).mul hETil.torusDiv) lam hε
      rw [h4ε] at h1 h2 h3 h4 h5 h6
      have h6b := lam_pow_four_torusVecL2Sq_errE_div_errE_le
        (lam := lam) (z := errTotalDensity nLam pLam n p)
        (E := errVec ELam E) (v := errVec vLam v) hETil
      have hid := err_vel_l2_identity hSol hLim ht_min
      have hB2_ge1 : 1 ≤ bg.B ^ 2 := by nlinarith only [bg.hB]
      have hB2_le : bg.B ^ 2 ≤ bg.B ^ 4 := by
        have h4 : bg.B ^ 4 = bg.B ^ 2 * bg.B ^ 2 := by ring
        nlinarith only [hB2_ge1, sq_nonneg bg.B, h4]
      have hB4_ge0 : 0 ≤ bg.B ^ 4 := by linarith only [hB2_ge1, hB2_le]
      have h_visc :
          0 ≤ μ * (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ errVec vLam v t x k))) :=
        mul_nonneg hSol.mu_pos.le (Finset.sum_nonneg fun _ _ ↦ torusVecL2Sq_nonneg _)
      have hlam2 : 0 ≤ lam ^ 2 := sq_nonneg lam
      have hlam4 : 0 ≤ lam ^ 4 := by positivity
      obtain ⟨_, h_l2E, h_l2v, h_divE, h_W2⟩ :=
        error_terms_nonneg lam nLam pLam n p ELam vLam E v t
      have hS := sobolevSupConst_pos.le
      dsimp only [B]
      set K := 13 * bg.B ^ 4 + 3 * sobolevSupConst
      have hb1 : 2 * (-∫ x, vecDot (errVec vLam v t x) (torusAdvect (errVec vLam v t) (v t) x)) ≤
          (1 + 9 * bg.B ^ 2) * torusVecL2Sq (errVec vLam v t) := by linarith only [h1, h1b]
      have hb2 : 2 * (lam ^ 2 * (∫ x, vecDot (errVec vLam v t x)
            (fun k ↦ errVec ELam E t x k * torusDiv (E t) x))) ≤
          lam ^ 2 * torusVecL2Sq (errVec vLam v t) +
            bg.B ^ 2 * (lam ^ 2 * torusVecL2Sq (errVec ELam E t)) := by
        have h2' : (∫ x, vecDot (errVec vLam v t x)
              (fun k ↦ errVec ELam E t x k * torusDiv (E t) x)) ≤
            (1 / 2) * torusVecL2Sq (errVec vLam v t) +
              (1 / 2) * (bg.B ^ 2 * torusVecL2Sq (errVec ELam E t)) := by linarith only [h2, h2b]
        have hm := mul_le_mul_of_nonneg_left h2' (by positivity : 0 ≤ 2 * lam ^ 2)
        linarith only [hm,
          show 2 * lam ^ 2 * ((1 / 2) * torusVecL2Sq (errVec vLam v t) +
            (1 / 2) * (bg.B ^ 2 * torusVecL2Sq (errVec ELam E t))) =
          lam ^ 2 * torusVecL2Sq (errVec vLam v t) +
            bg.B ^ 2 * (lam ^ 2 * torusVecL2Sq (errVec ELam E t)) by ring]
      have hb3 : 2 * (lam ^ 2 * (∫ x, vecDot (errVec vLam v t x)
            (fun k ↦ E t x k * torusDiv (errVec ELam E t) x))) ≤
          lam ^ 2 * torusVecL2Sq (errVec vLam v t) +
            3 * bg.B ^ 2 * (lam ^ 2 * torusL2Sq (torusDiv (errVec ELam E t))) := by
        have h3' : (∫ x, vecDot (errVec vLam v t x)
              (fun k ↦ E t x k * torusDiv (errVec ELam E t) x)) ≤
            (1 / 2) * torusVecL2Sq (errVec vLam v t) +
              (1 / 2) * (3 * bg.B ^ 2 * torusL2Sq (torusDiv (errVec ELam E t))) := by
          linarith only [h3, h3b]
        have hm := mul_le_mul_of_nonneg_left h3' (by positivity : 0 ≤ 2 * lam ^ 2)
        linarith only [hm,
          show 2 * lam ^ 2 * ((1 / 2) * torusVecL2Sq (errVec vLam v t) +
            (1 / 2) * (3 * bg.B ^ 2 * torusL2Sq (torusDiv (errVec ELam E t)))) =
          lam ^ 2 * torusVecL2Sq (errVec vLam v t) +
            3 * bg.B ^ 2 * (lam ^ 2 * torusL2Sq (torusDiv (errVec ELam E t))) by ring]
      have hb4 : 2 * (lam ^ 2 * (∫ x, vecDot (errVec vLam v t x)
            (fun k ↦ E t x k * torusDiv (E t) x))) ≤
          torusVecL2Sq (errVec vLam v t) + 3 * bg.B ^ 4 * lam ^ 4 := by
        have h4b' := mul_le_mul_of_nonneg_left h4b hlam4
        linarith only [h4, h4b', show lam ^ 4 * (3 * bg.B ^ 4) = 3 * bg.B ^ 4 * lam ^ 4 by ring]
      have hb5 : 2 * (-(∫ x, vecDot (errVec vLam v t x) (fun k ↦ D x * errVec ELam E t x k))) ≤
          torusVecL2Sq (errVec vLam v t) + bg.B ^ 2 * torusVecL2Sq (errVec ELam E t) := by
        linarith only [h5, h5b]
      have hb6 : 2 * (lam ^ 2 * (∫ x, vecDot (errVec vLam v t x)
            (fun k ↦ errVec ELam E t x k * torusDiv (errVec ELam E t) x))) ≤
          torusVecL2Sq (errVec vLam v t) + 3 * sobolevSupConst *
            (weightedNormSq lam (errTotalDensity nLam pLam n p)
              (errVec ELam E) (errVec vLam v) t) ^ 2 := by
        linarith only [h6, h6b]
      have hc1 := mul_le_mul_of_nonneg_right
        (by dsimp only [K]; linarith only [hB2_ge1, hB2_le, hS] : 4 + 9 * bg.B ^ 2 ≤ K) h_l2v
      have hc2 := mul_le_mul_of_nonneg_right
        (by dsimp only [K]; linarith only [hB2_le, hB4_ge0, hS] : bg.B ^ 2 ≤ K) h_l2E
      have hc3 := mul_le_mul_of_nonneg_right
        (by dsimp only [K]; linarith only [hB2_ge1, hB2_le, hS] : (2 : ℝ) ≤ K)
        (mul_nonneg hlam2 h_l2v)
      have hc4 := mul_le_mul_of_nonneg_right
        (by dsimp only [K]; linarith only [hB2_le, hB4_ge0, hS] : bg.B ^ 2 ≤ K)
        (mul_nonneg hlam2 h_l2E)
      have hc5 := mul_le_mul_of_nonneg_right
        (by dsimp only [K]; linarith only [hB2_le, hB4_ge0, hS] : 3 * bg.B ^ 2 ≤ K)
        (mul_nonneg hlam2 h_divE)
      have hc6 := mul_le_mul_of_nonneg_right
        (by dsimp only [K]; linarith only [hB4_ge0] : 3 * sobolevSupConst ≤ K) h_W2
      have hc7 := mul_le_mul_of_nonneg_right
        (by dsimp only [K]; linarith only [hB4_ge0, hS] : 3 * bg.B ^ 4 ≤ K) hlam4
      linarith only [hid, h_visc, hb1, hb2, hb3, hb4, hb5, hb6, hc1, hc2, hc3, hc4, hc5, hc6, hc7,
        show K * (torusVecL2Sq (errVec vLam v t) + torusVecL2Sq (errVec ELam E t)) +
            K * lam ^ 2 * (torusVecL2Sq (errVec vLam v t) + torusVecL2Sq (errVec ELam E t) +
              torusL2Sq (torusDiv (errVec ELam E t))) +
            K * (weightedNormSq lam (errTotalDensity nLam pLam n p)
              (errVec ELam E) (errVec vLam v) t) ^ 2 + K * lam ^ 4 =
            K * torusVecL2Sq (errVec vLam v t) + K * torusVecL2Sq (errVec ELam E t) +
              K * (lam ^ 2 * torusVecL2Sq (errVec vLam v t)) +
              K * (lam ^ 2 * torusVecL2Sq (errVec ELam E t)) +
              K * (lam ^ 2 * torusL2Sq (torusDiv (errVec ELam E t))) +
              K * (weightedNormSq lam (errTotalDensity nLam pLam n p)
                (errVec ELam E) (errVec vLam v) t) ^ 2 + K * lam ^ 4 by ring]
    · refine ⟨1, zero_lt_one, fun {_ _ _ _ _ _ _ _} _ hT _ _ ↦
        False.elim (hT_lim (lt_of_lt_of_le hT (min_le_left _ _)))⟩
  · refine ⟨1, zero_lt_one, fun {_ _ _ _ _ _ _ _} _ _ _ ht ↦
      False.elim (hT0 (le_trans ht.1 ht.2))⟩

end ComponentDifferentialInequalities

end Papers.arxiv_0905_2893
