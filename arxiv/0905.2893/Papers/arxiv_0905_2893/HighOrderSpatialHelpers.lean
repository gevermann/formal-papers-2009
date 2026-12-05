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
# High-Order Spatial Energy Estimate Helpers and Total-Density Laplacian Bound

This module provides reusable pointwise-to-`L²` product and inner-product helpers, multi-term
Young testing bounds, negative-gradient time-derivative integration-by-parts bounds, local
background `L^∞` bounds on `[0, T]`, and the differential energy inequality (eq. (2.55)) for
`‖∇ z̃^λ(t)‖²_{L²}` with coercivity `‖Δ z̃^λ(t)‖²_{L²}` (Section 2, Lemma 2.5 of
`arXiv:0905.2893v1`).

## Main declarations

* `Papers.arxiv_0905_2893.LocalBgBounds`, `Papers.arxiv_0905_2893.get_localBgBounds`:
  uniform `L^∞` bounds on `[0, T] × UnitAddTorus (Fin 3)` for the smooth limiting solution.
* `Papers.arxiv_0905_2893.err_z_laplacian_deriv_le`:
  differential energy inequality for `‖∇ z̃^λ(t)‖²_{L²}` with coercivity `‖Δ z̃^λ(t)‖²_{L²}`.

## Source correspondence

* `main.tex` (`arXiv:0905.2893v1`):
  * Eq. (2.55): `Papers.arxiv_0905_2893.err_z_laplacian_deriv_le`

-/

public section

noncomputable section

open Filter MeasureTheory Set Topology TauCeti.UnitAddTorus
open scoped ContDiff Real

namespace Papers.arxiv_0905_2893

/-! ### 1. Pointwise-to-`L²` Helpers and Background Bounds -/

section SpatialHelpers

/-- The square of a smooth periodic scalar function is integrable. -/
theorem integrable_sq_smooth {f : UnitAddTorus (Fin 3) → ℝ} (hf : IsSmoothTorus f) :
    Integrable (fun x : UnitAddTorus (Fin 3) ↦ (f x) ^ 2) := by
  simpa only [sq] using integrable_of_isSmoothTorus (hf.mul hf)

/-- Uniform pointwise bound `|f(x)| ≤ C` implies `‖f‖_{L²}² ≤ C² ‖1‖_{L²}²`. -/
theorem torusL2Sq_le_sup_sq {f : UnitAddTorus (Fin 3) → ℝ} (hf : IsSmoothTorus f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    torusL2Sq f ≤ C ^ 2 * torusL2Sq (fun _ ↦ 1) := by
  simpa only [mul_one] using torusL2Sq_mul_le_sup_mul hf (isSmoothTorus_const 1) hC

/-- Three-term `L²` triangle inequality
`‖f + g + h‖_{L²}² ≤ 4 ‖f‖_{L²}² + 4 ‖g‖_{L²}² + 2 ‖h‖_{L²}²`. -/
theorem torusL2Sq_add3_le {f g h : UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothTorus f) (hg : IsSmoothTorus g) (hh : IsSmoothTorus h) :
    torusL2Sq (fun x ↦ f x + g x + h x) ≤ 4 * torusL2Sq f + 4 * torusL2Sq g + 2 * torusL2Sq h := by
  have h1 := torusL2Sq_add_le (hf.add hg) hh
  have h2 := torusL2Sq_add_le hf hg
  linarith

/-- Pointwise inner product squared is bounded in `L²` by `3 ∑_j ‖U_j V_j‖_{L²}²`. -/
theorem torusL2Sq_vecDot_le_three_sum {U V : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hU : IsSmoothTorusVec U) (hV : IsSmoothTorusVec V) :
    torusL2Sq (fun x ↦ vecDot (U x) (V x)) ≤
      3 * ∑ j : Fin 3, torusL2Sq (fun x ↦ U x j * V x j) := by
  have hU' := (isSmoothTorusVec_iff U).1 hU
  have hV' := (isSmoothTorusVec_iff V).1 hV
  have hintL := integrable_sq_smooth (hU.vecDot hV)
  have hint_j : ∀ j : Fin 3, Integrable (fun x ↦ (U x j * V x j) ^ 2) := fun j ↦
    integrable_sq_smooth ((hU' j).mul (hV' j))
  rw [torusL2Sq_def]
  calc ∫ x, (vecDot (U x) (V x)) ^ 2
      ≤ ∫ x, 3 * ∑ j : Fin 3, (U x j * V x j) ^ 2 :=
        integral_mono hintL ((integrable_finsetSum Finset.univ fun j _ ↦ hint_j j).const_mul 3)
          fun x ↦ by
            simp only [vecDot_apply, Fin.sum_univ_three]
            nlinarith [sq_nonneg (U x 0 * V x 0 - U x 1 * V x 1),
              sq_nonneg (U x 0 * V x 0 - U x 2 * V x 2),
              sq_nonneg (U x 1 * V x 1 - U x 2 * V x 2)]
    _ = 3 * ∑ j : Fin 3, torusL2Sq (fun x ↦ U x j * V x j) := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
        simp only [torusL2Sq_def]

/-- `L^∞ × L² → L²` bound for the pointwise inner product `U · V`. -/
theorem torusL2Sq_vecDot_le_sup_mul {U V : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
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
    _ = 3 * C ^ 2 * torusVecL2Sq V := by
        rw [← Finset.mul_sum, torusVecL2Sq_def]; ring

/-- `L² × L^∞ → L²` bound for the pointwise inner product `U · V`. -/
theorem torusL2Sq_vecDot_comm_sup_mul {U V : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hU : IsSmoothTorusVec U) (hV : IsSmoothTorusVec V) {C : ℝ} (hC : ∀ x j, |V x j| ≤ C) :
    torusL2Sq (fun x ↦ vecDot (U x) (V x)) ≤ 3 * C ^ 2 * torusVecL2Sq U := by
  have heq : (fun x ↦ vecDot (U x) (V x)) = fun x ↦ vecDot (V x) (U x) :=
    funext fun x ↦ vecDot_comm _ _
  rw [heq]; exact torusL2Sq_vecDot_le_sup_mul hV hU hC

/-- `H² × L² → L²` Sobolev embedding bound for `U · V`. -/
theorem torusL2Sq_vecDot_sobolevSup_le {U V : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hU : IsSmoothTorusVec U) (hV : IsSmoothTorusVec V) :
    torusL2Sq (fun x ↦ vecDot (U x) (V x)) ≤
      3 * sobolevSupConst * torusVecH2Sq U * torusVecL2Sq V := by
  have hU' := (isSmoothTorusVec_iff U).1 hU
  have hV' := (isSmoothTorusVec_iff V).1 hV
  have hsum : ∑ j : Fin 3, torusL2Sq (fun x ↦ U x j * V x j) ≤
      sobolevSupConst * torusVecH2Sq U * torusVecL2Sq V := by
    rw [torusVecH2Sq_def, torusVecL2Sq_def, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hnonneg : 0 ≤ sobolevSupConst * torusH2Sq (fun x ↦ U x j) :=
      mul_nonneg sobolevSupConst_pos.le (torusH2Sq_nonneg _)
    have hbd := torusL2Sq_mul_le_sup_mul (hU' j) (hV' j)
      (M := Real.sqrt (sobolevSupConst * torusH2Sq (fun x ↦ U x j))) fun x ↦ by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (sobolevSup_le (hU' j) x)
    rw [Real.sq_sqrt hnonneg] at hbd
    exact hbd.trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun i ↦ sobolevSupConst * torusH2Sq (fun x ↦ U x i))
        (fun i _ ↦ mul_nonneg sobolevSupConst_pos.le (torusH2Sq_nonneg _)) (Finset.mem_univ j))
      (torusL2Sq_nonneg _))
  have h3 := torusL2Sq_vecDot_le_three_sum hU hV
  linarith

/-- `H¹ × H¹ → L²` Sobolev product bound for `U · V`. -/
theorem torusL2Sq_vecDot_sobolevProduct_le {U V : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hU : IsSmoothTorusVec U) (hV : IsSmoothTorusVec V) :
    torusL2Sq (fun x ↦ vecDot (U x) (V x)) ≤
      3 * sobolevProductConst * torusVecH1Sq U * torusVecH1Sq V := by
  have hU' := (isSmoothTorusVec_iff U).1 hU
  have hV' := (isSmoothTorusVec_iff V).1 hV
  have hsum : ∑ j : Fin 3, torusL2Sq (fun x ↦ U x j * V x j) ≤
      sobolevProductConst * torusVecH1Sq U * torusVecH1Sq V := by
    rw [torusVecH1Sq_def, torusVecH1Sq_def, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact (sobolevProduct_le (hU' j) (hV' j)).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun i ↦ sobolevProductConst * torusH1Sq (fun x ↦ U x i))
        (fun i _ ↦ mul_nonneg sobolevProductConst_pos.le (torusH1Sq_nonneg _)) (Finset.mem_univ j))
      (torusH1Sq_nonneg _))
  have h3 := torusL2Sq_vecDot_le_three_sum hU hV
  linarith

/-- Seven-term scalar Cauchy–Schwarz / Young testing inequality. -/
theorem seven_scalar_test_bound {g : Fin 7 → UnitAddTorus (Fin 3) → ℝ}
    {φ : UnitAddTorus (Fin 3) → ℝ} (hg : ∀ i, IsSmoothTorus (g i)) (hφ : IsSmoothTorus φ)
    {ε : ℝ} (hε : 0 < ε) :
    2 * (∫ x : UnitAddTorus (Fin 3), ∑ i : Fin 7, g i x * φ x) ≤
      14 * ε * torusL2Sq φ + (1 / (2 * ε)) * ∑ i : Fin 7, torusL2Sq (g i) := by
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_of_isSmoothTorus ((hg i).mul hφ)]
  calc 2 * ∑ i : Fin 7, ∫ x, g i x * φ x
      ≤ ∑ i : Fin 7, (2 * ε * torusL2Sq φ + (1 / (2 * ε)) * torusL2Sq (g i)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hcs : |∫ x, g i x * φ x| ≤ ε * torusL2Sq φ + 1 / (4 * ε) * torusL2Sq (g i) := by
          simpa only [mul_comm] using integral_mul_le_eps_add hφ (hg i) hε
        have habs := le_abs_self (∫ x, g i x * φ x)
        have hmul : 2 * (ε * torusL2Sq φ + 1 / (4 * ε) * torusL2Sq (g i)) =
            2 * ε * torusL2Sq φ + (1 / (2 * ε)) * torusL2Sq (g i) := by field_simp; ring
        linarith
    _ = 14 * ε * torusL2Sq φ + (1 / (2 * ε)) * ∑ i : Fin 7, torusL2Sq (g i) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Finset.mul_sum, nsmul_eq_mul]
        ring

/-- Eight-term vector Cauchy–Schwarz / Young testing inequality. -/
theorem eight_vec_test_bound {F : Fin 8 → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    {Ψ : UnitAddTorus (Fin 3) → Fin 3 → ℝ} (hF : ∀ i, IsSmoothTorusVec (F i))
    (hΨ : IsSmoothTorusVec Ψ) {ε : ℝ} (hε : 0 < ε) :
    2 * (∫ x : UnitAddTorus (Fin 3), ∑ i : Fin 8, vecDot (F i x) (Ψ x)) ≤
      16 * ε * torusVecL2Sq Ψ + (1 / (2 * ε)) * ∑ i : Fin 8, torusVecL2Sq (F i) := by
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_of_isSmoothTorus ((hF i).vecDot hΨ)]
  calc 2 * ∑ i : Fin 8, ∫ x, vecDot (F i x) (Ψ x)
      ≤ ∑ i : Fin 8, (2 * ε * torusVecL2Sq Ψ + (1 / (2 * ε)) * torusVecL2Sq (F i)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hcs : |∫ x, vecDot (F i x) (Ψ x)| ≤
            ε * torusVecL2Sq Ψ + 1 / (4 * ε) * torusVecL2Sq (F i) := by
          simpa only [vecDot_comm] using integral_vecDot_le_eps_add hΨ (hF i) hε
        have habs := le_abs_self (∫ x, vecDot (F i x) (Ψ x))
        have hmul : 2 * (ε * torusVecL2Sq Ψ + 1 / (4 * ε) * torusVecL2Sq (F i)) =
            2 * ε * torusVecL2Sq Ψ + (1 / (2 * ε)) * torusVecL2Sq (F i) := by field_simp; ring
        linarith
    _ = 16 * ε * torusVecL2Sq Ψ + (1 / (2 * ε)) * ∑ i : Fin 8, torusVecL2Sq (F i) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Finset.mul_sum, nsmul_eq_mul]
        ring

/-- Upper bound for `-(2 ∫ ∂_t f · (-Δ f))` in terms of `‖∇ f‖²` and `‖∇ ∂_t f‖²`. -/
theorem neg_grad_l2Sq_deriv_le {TMax : WithTop ℝ}
    {f : ℝ → UnitAddTorus (Fin 3) → ℝ} (hf : IsSmoothOnTimeTorus TMax f)
    {t : ℝ} (ht : t ∈ timeInterval TMax) :
    -(2 * ∫ x : UnitAddTorus (Fin 3), timeDeriv f t x * (-torusLaplacian (f t) x)) ≤
      torusVecL2Sq (torusGrad (f t)) + torusVecL2Sq (torusGrad (timeDeriv f t)) := by
  have hibp := integral_mul_torusLaplacian (hf.timeDeriv.at_time ht) (hf.at_time ht)
  have hpt : (fun x ↦ timeDeriv f t x * (-torusLaplacian (f t) x)) =
      fun x ↦ -(timeDeriv f t x * torusLaplacian (f t) x) := funext fun x ↦ by ring
  have hcs := integral_vecDot_le_eps_add (hf.timeDeriv.at_time ht).torusGrad
    (hf.at_time ht).torusGrad (ε := (1 / 2 : ℝ)) (by norm_num)
  have h4 : (1 : ℝ) / (4 * (1 / 2 : ℝ)) = 1 / 2 := by norm_num
  rw [h4] at hcs
  rw [hpt, integral_neg, hibp, neg_neg]
  have habs := neg_abs_le (∫ x, vecDot (torusGrad (timeDeriv f t) x) (torusGrad (f t) x))
  linarith

/-- Componentwise upper bound for `-(2 ∫ ∂_t F · (-Δ F))` in terms of `‖∇ F‖²` and `‖∇ ∂_t F‖²`. -/
theorem neg_vecGrad_l2Sq_deriv_le {TMax : WithTop ℝ}
    {F : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ} (hF : IsSmoothVecOnTimeTorus TMax F)
    {t : ℝ} (ht : t ∈ timeInterval TMax) :
    -(2 * ∫ x : UnitAddTorus (Fin 3),
        vecDot (vecTimeDeriv F t x) (fun k ↦ -torusVecLaplacian (F t) x k)) ≤
      (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ F t x k))) +
        (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv F t x k))) := by
  have hF' := (isSmoothVecOnTimeTorus_iff TMax F).1 hF
  have hint : ∀ k : Fin 3, Integrable (fun x : UnitAddTorus (Fin 3) ↦
      vecTimeDeriv F t x k * (-torusVecLaplacian (F t) x k)) := fun k ↦
    integrable_of_isSmoothTorus
      ((((isSmoothTorusVec_iff _).1 (hF.vecTimeDeriv.at_time ht)) k).mul
        (((isSmoothTorusVec_iff _).1 (hF.torusVecLaplacian.at_time ht)) k).neg)
  simp only [vecDot_apply]
  rw [integral_finsetSum Finset.univ fun k _ ↦ hint k, Finset.mul_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  simpa only [vecTimeDeriv_apply, torusVecLaplacian_apply] using neg_grad_l2Sq_deriv_le (hF' k) ht

/-- Upper bound for `-(2 ∫ div F · div(∂_t F))` in terms of `‖div F‖²` and `‖div ∂_t F‖²`. -/
theorem neg_div_l2Sq_deriv_le {TMax : WithTop ℝ}
    {F : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ} (hF : IsSmoothVecOnTimeTorus TMax F)
    {t : ℝ} (ht : t ∈ timeInterval TMax) :
    -(2 * ∫ x : UnitAddTorus (Fin 3), torusDiv (F t) x * torusDiv (vecTimeDeriv F t) x) ≤
      torusL2Sq (torusDiv (F t)) + torusL2Sq (torusDiv (vecTimeDeriv F t)) := by
  have hcs := integral_mul_le_eps_add (hF.at_time ht).torusDiv (hF.vecTimeDeriv.at_time ht).torusDiv
    (ε := (1 / 2 : ℝ)) (by norm_num)
  have h4 : (1 : ℝ) / (4 * (1 / 2 : ℝ)) = 1 / 2 := by norm_num
  rw [h4] at hcs
  have habs := neg_abs_le (∫ x, torusDiv (F t) x * torusDiv (vecTimeDeriv F t) x)
  linarith

/-- Uniform `L^∞` bounds on `[0, T] × UnitAddTorus (Fin 3)` for the smooth limiting solution. -/
structure LocalBgBounds (D : UnitAddTorus (Fin 3) → ℝ)
    (n p : ℝ → UnitAddTorus (Fin 3) → ℝ)
    (E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ) (T : ℝ) where
  /-- Uniform bound constant `B ≥ 1`. -/
  B : ℝ
  /-- Lower bound `1 ≤ B`. -/
  hB : 1 ≤ B
  /-- `L^∞` bound on the doping profile `D`. -/
  hD : ∀ x, |D x| ≤ B
  /-- `L^∞` bound on `∇D`. -/
  hgradD : ∀ x j, |torusGrad D x j| ≤ B
  /-- `L^∞` bound on `∇Z`. -/
  hgradZ : ∀ t ∈ Set.Icc 0 T, ∀ x j, |torusGrad (totalDensity n p t) x j| ≤ B
  /-- `L^∞` bound on `E`. -/
  hE : ∀ t ∈ Set.Icc 0 T, ∀ x j, |E t x j| ≤ B
  /-- `L^∞` bound on `div E`. -/
  hdE : ∀ t ∈ Set.Icc 0 T, ∀ x, |torusDiv (E t) x| ≤ B
  /-- `L^∞` bound on `∇ div E`. -/
  hgraddE : ∀ t ∈ Set.Icc 0 T, ∀ x j, |torusGrad (torusDiv (E t)) x j| ≤ B
  /-- `L^∞` bound on `div ∂_t E`. -/
  hdEt : ∀ t ∈ Set.Icc 0 T, ∀ x, |torusDiv (vecTimeDeriv E t) x| ≤ B
  /-- `L^∞` bound on `Δ div E`. -/
  hlapdE : ∀ t ∈ Set.Icc 0 T, ∀ x, |torusLaplacian (torusDiv (E t)) x| ≤ B
  /-- `L^∞` bound on `v`. -/
  hv : ∀ t ∈ Set.Icc 0 T, ∀ x j, |v t x j| ≤ B
  /-- `L^∞` bound on `∇v`. -/
  hgradv : ∀ t ∈ Set.Icc 0 T, ∀ x j k, |torusGrad (fun y ↦ v t y k) x j| ≤ B

/-- Existence of local background `L^∞` bounds on `[0, T]` from smoothness of the limit solution. -/
theorem get_localBgBounds {μ : ℝ} {D : UnitAddTorus (Fin 3) → ℝ} {T₀ : WithTop ℝ}
    {n p Φ press : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    {T : ℝ} (hT0 : 0 ≤ T) (hT : (T : WithTop ℝ) < T₀) :
    Nonempty (LocalBgBounds D n p E v T) := by
  have hDm := isSmoothOnTimeTorus_of_spatial T₀ hLim.smooth_D
  have hZ := hLim.smooth_n.totalDensity hLim.smooth_p
  have hv_comp := (isSmoothVecOnTimeTorus_iff T₀ v).1 hLim.smooth_v
  obtain ⟨M1, _, h1⟩ := exists_uniform_bound_on_Icc hT0 hT hDm
  obtain ⟨M2, _, h2⟩ := exists_uniform_vec_bound_on_Icc hT0 hT hDm.torusGrad
  obtain ⟨M3, _, h3⟩ := exists_uniform_vec_bound_on_Icc hT0 hT hZ.torusGrad
  obtain ⟨M4, _, h4⟩ := exists_uniform_vec_bound_on_Icc hT0 hT hLim.smooth_E
  obtain ⟨M5, _, h5⟩ := exists_uniform_bound_on_Icc hT0 hT hLim.smooth_E.torusDiv
  obtain ⟨M6, _, h6⟩ := exists_uniform_vec_bound_on_Icc hT0 hT hLim.smooth_E.torusDiv.torusGrad
  obtain ⟨M7, _, h7⟩ := exists_uniform_bound_on_Icc hT0 hT hLim.smooth_E.vecTimeDeriv.torusDiv
  obtain ⟨M8, _, h8⟩ := exists_uniform_bound_on_Icc hT0 hT hLim.smooth_E.torusDiv.torusLaplacian
  obtain ⟨M9, _, h9⟩ := exists_uniform_vec_bound_on_Icc hT0 hT hLim.smooth_v
  obtain ⟨M10, _, h10⟩ := exists_uniform_vec_bound_on_Icc hT0 hT (hv_comp 0).torusGrad
  obtain ⟨M11, _, h11⟩ := exists_uniform_vec_bound_on_Icc hT0 hT (hv_comp 1).torusGrad
  obtain ⟨M12, _, h12⟩ := exists_uniform_vec_bound_on_Icc hT0 hT (hv_comp 2).torusGrad
  let B := max 1 (max (max (max M1 M2) (max M3 M4))
    (max (max (max M5 M6) (max M7 M8)) (max (max M9 M10) (max M11 M12))))
  have hle : ∀ x ∈ ({M1, M2, M3, M4, M5, M6, M7, M8, M9, M10, M11, M12} : Finset ℝ), x ≤ B := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only [B] <;> grind
  have ht0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT0⟩
  exact ⟨⟨B, le_max_left _ _,
    fun x ↦ (h1 0 ht0 x).trans (hle M1 (by simp)),
    fun x j ↦ (h2 0 ht0 x j).trans (hle M2 (by simp)),
    fun t ht x j ↦ (h3 t ht x j).trans (hle M3 (by simp)),
    fun t ht x j ↦ (h4 t ht x j).trans (hle M4 (by simp)),
    fun t ht x ↦ (h5 t ht x).trans (hle M5 (by simp)),
    fun t ht x j ↦ (h6 t ht x j).trans (hle M6 (by simp)),
    fun t ht x ↦ (h7 t ht x).trans (hle M7 (by simp)),
    fun t ht x ↦ (h8 t ht x).trans (hle M8 (by simp)),
    fun t ht x j ↦ (h9 t ht x j).trans (hle M9 (by simp)),
    fun t ht x j k ↦ by
      fin_cases k
      · exact (h10 t ht x j).trans (hle M10 (by simp))
      · exact (h11 t ht x j).trans (hle M11 (by simp))
      · exact (h12 t ht x j).trans (hle M12 (by simp))⟩⟩

end SpatialHelpers

/-! ### 2. Total-Density Laplacian Differential Energy Inequality -/

section TotalDensityLaplacianInequality

/-- High-order spatial differential energy inequality for `‖∇ z̃^λ(t)‖²_{L²}` with coercivity
`‖Δ z̃^λ(t)‖²_{L²}` and constant `K > 0` independent of `λ` and `t`. -/
theorem err_z_laplacian_deriv_le
    {μ : ℝ} {D : UnitAddTorus (Fin 3) → ℝ} {T₀ : WithTop ℝ}
    {n p Φ press : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    {T : ℝ} (hT0 : 0 ≤ T) (hT_lim : (T : WithTop ℝ) < T₀) :
    ∃ K > 0, ∀ {lam : ℝ} {TStar : WithTop ℝ}
      {nLam pLam ΦLam pressLam : ℝ → UnitAddTorus (Fin 3) → ℝ}
      {ELam vLam : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ},
      IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam →
      (T : WithTop ℝ) < min T₀ TStar →
      ∀ t ∈ Set.Icc 0 T,
        (2 * ∫ x : UnitAddTorus (Fin 3),
          timeDeriv (errTotalDensity nLam pLam n p) t x *
            (-torusLaplacian (errTotalDensity nLam pLam n p t) x)) +
          torusL2Sq (torusLaplacian (errTotalDensity nLam pLam n p t)) ≤
        K * (torusVecL2Sq (errVec ELam E t) + torusL2Sq (torusDiv (errVec ELam E t))) +
        K * lam ^ 4 * (torusVecL2Sq (errVec ELam E t) +
          torusL2Sq (torusDiv (errVec ELam E t)) +
          torusVecL2Sq (torusGrad (torusDiv (errVec ELam E t)))) +
        K * (torusVecL2Sq (torusGrad (errTotalDensity nLam pLam n p t)) +
          torusVecL2Sq (errVec vLam v t)) +
        K * (weightedNormSq lam (errTotalDensity nLam pLam n p)
          (errVec ELam E) (errVec vLam v) t) ^ 2 +
        K * lam ^ 4 := by
  obtain ⟨bg⟩ := get_localBgBounds hLim hT0 hT_lim
  let B := bg.B
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one bg.hB
  let C1 := torusL2Sq (fun _ ↦ 1)
  let K := 7 * (16 * B ^ 2 + 16 * B ^ 4 * C1 +
    18 * sobolevProductConst + 21 * sobolevSupConst) + 1
  have hK_pos : 0 < K := by
    have : 0 ≤ C1 := torusL2Sq_nonneg _
    have := sobolevProductConst_pos; have := sobolevSupConst_pos
    dsimp only [K]; positivity
  refine ⟨K, hK_pos, ?_⟩
  intro lam TStar nLam pLam ΦLam pressLam ELam vLam hSol hT t ht
  have ht_min : t ∈ timeInterval (min T₀ TStar) := Icc_subset_timeInterval hT ht
  obtain ⟨ht0, _⟩ := mem_timeInterval_min_iff.1 ht_min
  have hzTil_sm := (isSmoothOnTimeTorus_errTotalDensity hSol.smooth_nLam hSol.smooth_pLam
    hLim.smooth_n hLim.smooth_p).at_time ht_min
  have hETil_sm := (isSmoothVecOnTimeTorus_errVec hSol.smooth_ELam hLim.smooth_E).at_time ht_min
  have hvTil_sm := (isSmoothVecOnTimeTorus_errVec hSol.smooth_vLam hLim.smooth_v).at_time ht_min
  let zTil := errTotalDensity nLam pLam n p
  let ETil := errVec ELam E
  let vTil := errVec vLam v
  let Z := totalDensity n p
  have hE_sm := hLim.smooth_E.at_time ht0
  have hv_sm := hLim.smooth_v.at_time ht0
  have hZ_sm := (hLim.smooth_n.totalDensity hLim.smooth_p).at_time ht0
  have hD_sm := hLim.smooth_D
  have hE_comp := (isSmoothTorusVec_iff _).1 hE_sm
  have hETil_comp := (isSmoothTorusVec_iff _).1 hETil_sm
  let g : Fin 7 → UnitAddTorus (Fin 3) → ℝ := fun i ↦ match i with
    | 0 => fun x ↦ torusDiv (fun y j ↦ D y * ETil t y j) x
    | 1 => fun x ↦ -lam ^ 2 *
        torusDiv (fun y j ↦ E t y j * torusDiv (ETil t) y + ETil t y j * torusDiv (E t) y) x
    | 2 => fun x ↦ -lam ^ 2 * torusDiv (fun y j ↦ E t y j * torusDiv (E t) y) x
    | 3 => fun x ↦ -torusDiv (fun y j ↦ zTil t y * v t y j) x
    | 4 => fun x ↦ -torusDiv (fun y j ↦ Z t y * vTil t y j) x
    | 5 => fun x ↦ -torusDiv (fun y j ↦ zTil t y * vTil t y j) x
    | 6 => fun x ↦ -lam ^ 2 * torusDiv (fun y j ↦ ETil t y j * torusDiv (ETil t) y) x
  have hg_sm : ∀ i : Fin 7, IsSmoothTorus (g i) := fun i ↦ by
    fin_cases i
    · exact (hETil_sm.scalar_mul hD_sm).torusDiv
    · exact ((isSmoothTorusVec_iff _).2 fun j ↦
        ((hE_comp j).mul hETil_sm.torusDiv).add ((hETil_comp j).mul hE_sm.torusDiv)).torusDiv.smul
        (-lam ^ 2)
    · exact ((isSmoothTorusVec_iff _).2 fun j ↦
        (hE_comp j).mul hE_sm.torusDiv).torusDiv.smul (-lam ^ 2)
    · exact (hv_sm.scalar_mul hzTil_sm).torusDiv.neg
    · exact (hvTil_sm.scalar_mul hZ_sm).torusDiv.neg
    · exact (hvTil_sm.scalar_mul hzTil_sm).torusDiv.neg
    · exact ((isSmoothTorusVec_iff _).2 fun j ↦
        (hETil_comp j).mul hETil_sm.torusDiv).torusDiv.smul (-lam ^ 2)
  have hpde : ∀ x, timeDeriv zTil t x * (-torusLaplacian (zTil t) x) =
      -(torusLaplacian (zTil t) x) ^ 2 + ∑ i : Fin 7, g i x * (-torusLaplacian (zTil t) x) :=
    fun x ↦ by
      have hred := reduced_err_z_eq hSol hLim ht_min x
      have hsplit : torusDiv (fun y j ↦ torusGrad (zTil t) y j + D y * ETil t y j) x =
          torusLaplacian (zTil t) x + g 0 x := by
        rw [torusDiv_add hzTil_sm.torusGrad (hETil_sm.scalar_mul hD_sm) x, torusDiv_torusGrad]
      have hdiv_d : torusDiv (fun y j ↦ zTil t y * vTil t y j + zTil t y * v t y j) x =
          torusDiv (fun y j ↦ zTil t y * vTil t y j) x +
            torusDiv (fun y j ↦ zTil t y * v t y j) x :=
        torusDiv_add (hvTil_sm.scalar_mul hzTil_sm) (hv_sm.scalar_mul hzTil_sm) x
      simp only [Fin.sum_univ_seven]
      dsimp only [g, zTil, ETil, vTil, Z] at hred hsplit hdiv_d ⊢
      rw [hred, hsplit, hdiv_d]; ring
  have htest := seven_scalar_test_bound hg_sm hzTil_sm.torusLaplacian.neg
    (ε := (1 / 14 : ℝ)) (by norm_num)
  rw [torusL2Sq_neg] at htest
  have h4 : (1 : ℝ) / (2 * (1 / 14 : ℝ)) = 7 := by norm_num
  have h14 : 14 * (1 / 14 : ℝ) = 1 := by norm_num
  rw [h4, h14] at htest
  let W := weightedNormSq lam zTil ETil vTil t
  have hW_nn : 0 ≤ W := weightedNormSq_nonneg lam zTil ETil vTil t
  have hg0 : torusL2Sq (g 0) ≤
      2 * B ^ 2 * torusL2Sq (torusDiv (ETil t)) + 6 * B ^ 2 * torusVecL2Sq (ETil t) := by
    have heq : g 0 = fun x ↦ D x * torusDiv (ETil t) x + vecDot (torusGrad D x) (ETil t x) :=
      funext fun x ↦ torusDiv_scalar_mul hD_sm hETil_sm x
    rw [heq]
    linarith [torusL2Sq_add_le (hD_sm.mul hETil_sm.torusDiv) (hD_sm.torusGrad.vecDot hETil_sm),
      torusL2Sq_mul_le_sup_mul hD_sm hETil_sm.torusDiv bg.hD,
      torusL2Sq_vecDot_le_sup_mul hD_sm.torusGrad hETil_sm bg.hgradD]
  have hg1 : torusL2Sq (g 1) ≤
      lam ^ 4 * (16 * B ^ 2 * torusL2Sq (torusDiv (ETil t)) +
        12 * B ^ 2 * torusVecL2Sq (torusGrad (torusDiv (ETil t))) +
        6 * B ^ 2 * torusVecL2Sq (ETil t)) := by
    have heq : g 1 = fun x ↦ (-lam ^ 2) *
        (2 * (torusDiv (E t) x * torusDiv (ETil t) x) +
          vecDot (E t x) (torusGrad (torusDiv (ETil t)) x) +
          vecDot (ETil t x) (torusGrad (torusDiv (E t)) x)) := funext fun x ↦ by
      have hcomm : (fun y j ↦ E t y j * torusDiv (ETil t) y + ETil t y j * torusDiv (E t) y) =
          fun y j ↦ torusDiv (ETil t) y * E t y j + torusDiv (E t) y * ETil t y j :=
        funext fun y ↦ funext fun j ↦ by ring
      have h1 : g 1 x = -lam ^ 2 *
          torusDiv (fun y j ↦ E t y j * torusDiv (ETil t) y + ETil t y j * torusDiv (E t) y) x :=
        rfl
      rw [h1, hcomm,
        torusDiv_add (hE_sm.scalar_mul hETil_sm.torusDiv) (hETil_sm.scalar_mul hE_sm.torusDiv) x,
        torusDiv_scalar_mul hETil_sm.torusDiv hE_sm x,
        torusDiv_scalar_mul hE_sm.torusDiv hETil_sm x,
        vecDot_comm (torusGrad (torusDiv (ETil t)) x) (E t x),
        vecDot_comm (torusGrad (torusDiv (E t)) x) (ETil t x)]
      ring
    rw [heq, torusL2Sq_const_mul (-lam ^ 2) _, show (-lam ^ 2) ^ 2 = lam ^ 4 by ring]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hSol.lam_pos.le 4)
    have ha := torusL2Sq_add3_le ((hE_sm.torusDiv.mul hETil_sm.torusDiv).smul 2)
      (hE_sm.vecDot hETil_sm.torusDiv.torusGrad) (hETil_sm.vecDot hE_sm.torusDiv.torusGrad)
    have hb1 : torusL2Sq (fun x ↦ 2 * (torusDiv (E t) x * torusDiv (ETil t) x)) ≤
        4 * B ^ 2 * torusL2Sq (torusDiv (ETil t)) := by
      rw [torusL2Sq_const_mul 2 _]
      linarith [torusL2Sq_mul_le_sup_mul hE_sm.torusDiv hETil_sm.torusDiv (bg.hdE t ht)]
    linarith [torusL2Sq_vecDot_le_sup_mul hE_sm hETil_sm.torusDiv.torusGrad (bg.hE t ht),
      torusL2Sq_vecDot_comm_sup_mul hETil_sm hE_sm.torusDiv.torusGrad (bg.hgraddE t ht)]
  have hg2 : torusL2Sq (g 2) ≤ 16 * B ^ 4 * C1 * lam ^ 4 := by
    have heq : g 2 = fun x ↦ (-lam ^ 2) *
        (torusDiv (E t) x * torusDiv (E t) x + vecDot (E t x) (torusGrad (torusDiv (E t)) x)) :=
      funext fun x ↦ by
        have hcomm : (fun y j ↦ E t y j * torusDiv (E t) y) =
            fun y j ↦ torusDiv (E t) y * E t y j :=
          funext fun y ↦ funext fun j ↦ mul_comm _ _
        have h1 : g 2 x = -lam ^ 2 * torusDiv (fun y j ↦ E t y j * torusDiv (E t) y) x := rfl
        rw [h1, hcomm, torusDiv_scalar_mul hE_sm.torusDiv hE_sm x, vecDot_comm]
    rw [heq, torusL2Sq_const_mul (-lam ^ 2) _, show (-lam ^ 2) ^ 2 = lam ^ 4 by ring]
    have hpt : ∀ x, |torusDiv (E t) x * torusDiv (E t) x +
        vecDot (E t x) (torusGrad (torusDiv (E t)) x)| ≤ 4 * B ^ 2 := fun x ↦ by
      have hm : ∀ j : Fin 3, |E t x j * torusGrad (torusDiv (E t)) x j| ≤ B ^ 2 := fun j ↦ by
        rw [abs_mul, sq]
        exact mul_le_mul (bg.hE t ht x j) (bg.hgraddE t ht x j) (abs_nonneg _) hB_pos.le
      have h1 : |torusDiv (E t) x * torusDiv (E t) x| ≤ B ^ 2 := by
        rw [abs_mul, ← sq]; exact pow_le_pow_left₀ (abs_nonneg _) (bg.hdE t ht x) 2
      have ha0 := abs_add_le (torusDiv (E t) x * torusDiv (E t) x)
        (vecDot (E t x) (torusGrad (torusDiv (E t)) x))
      simp only [vecDot_apply, Fin.sum_univ_three] at ha0 ⊢
      linarith [ha0,
        abs_add_le (E t x 0 * torusGrad (torusDiv (E t)) x 0 +
          E t x 1 * torusGrad (torusDiv (E t)) x 1) (E t x 2 * torusGrad (torusDiv (E t)) x 2),
        abs_add_le (E t x 0 * torusGrad (torusDiv (E t)) x 0)
          (E t x 1 * torusGrad (torusDiv (E t)) x 1),
        hm 0, hm 1, hm 2]
    have hsup := torusL2Sq_le_sup_sq
      ((hE_sm.torusDiv.mul hE_sm.torusDiv).add (hE_sm.vecDot hE_sm.torusDiv.torusGrad)) hpt
    rw [show (4 * B ^ 2) ^ 2 * C1 = 16 * B ^ 4 * C1 by dsimp only [C1]; ring] at hsup
    nlinarith [pow_nonneg hSol.lam_pos.le 4]
  have hg3 : torusL2Sq (g 3) ≤ 3 * B ^ 2 * torusVecL2Sq (torusGrad (zTil t)) := by
    have heq : g 3 = fun x ↦ -vecDot (torusGrad (zTil t) x) (v t x) := funext fun x ↦ by
      change -torusDiv (fun y j ↦ zTil t y * v t y j) x = _
      rw [torusDiv_scalar_mul hzTil_sm hv_sm x, hLim.div_vel_eq ht0 x]; ring
    rw [heq, torusL2Sq_neg]
    exact torusL2Sq_vecDot_comm_sup_mul hzTil_sm.torusGrad hv_sm (bg.hv t ht)
  have hg4 : torusL2Sq (g 4) ≤ 3 * B ^ 2 * torusVecL2Sq (vTil t) := by
    have heq : g 4 = fun x ↦ -vecDot (torusGrad (Z t) x) (vTil t x) := funext fun x ↦ by
      change -torusDiv (fun y j ↦ Z t y * vTil t y j) x = _
      rw [torusDiv_scalar_mul hZ_sm hvTil_sm x, reduced_err_div_vel_eq hSol hLim ht_min x]; ring
    rw [heq, torusL2Sq_neg]
    exact torusL2Sq_vecDot_le_sup_mul hZ_sm.torusGrad hvTil_sm (bg.hgradZ t ht)
  have hg5 : torusL2Sq (g 5) ≤ 3 * sobolevSupConst * W ^ 2 := by
    have heq : g 5 = fun x ↦ -vecDot (vTil t x) (torusGrad (zTil t) x) := funext fun x ↦ by
      change -torusDiv (fun y j ↦ zTil t y * vTil t y j) x = _
      rw [torusDiv_scalar_mul hzTil_sm hvTil_sm x, reduced_err_div_vel_eq hSol hLim ht_min x,
        vecDot_comm]; ring
    rw [heq, torusL2Sq_neg]
    have h1 := torusL2Sq_vecDot_sobolevSup_le hvTil_sm hzTil_sm.torusGrad
    have h2 : torusVecH2Sq (vTil t) ≤ W := torusVecH2Sq_v_le_weightedNormSq
    have h3 : torusVecL2Sq (torusGrad (zTil t)) ≤ W :=
      ((torusVecL2Sq_grad_le_torusH1Sq (zTil t)).trans (torusH1Sq_le_torusH2Sq (zTil t))).trans
        torusH2Sq_z_le_weightedNormSq
    have hss := sobolevSupConst_pos.le
    have hnn_v := torusVecH2Sq_nonneg (vTil t)
    calc torusL2Sq (fun x ↦ vecDot (vTil t x) (torusGrad (zTil t) x))
        ≤ 3 * sobolevSupConst * torusVecH2Sq (vTil t) * torusVecL2Sq (torusGrad (zTil t)) := h1
      _ ≤ 3 * sobolevSupConst * W * W :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) h3 (torusVecL2Sq_nonneg _)
            (by positivity)
      _ = 3 * sobolevSupConst * W ^ 2 := by ring
  have hg6 : torusL2Sq (g 6) ≤ (18 * sobolevProductConst + 18 * sobolevSupConst) * W ^ 2 := by
    have heq : g 6 = fun x ↦ (-lam ^ 2) *
        (torusDiv (ETil t) x * torusDiv (ETil t) x +
          vecDot (ETil t x) (torusGrad (torusDiv (ETil t)) x)) :=
      funext fun x ↦ by
        have hcomm : (fun y j ↦ ETil t y j * torusDiv (ETil t) y) =
            fun y j ↦ torusDiv (ETil t) y * ETil t y j :=
          funext fun y ↦ funext fun j ↦ mul_comm _ _
        have h1 : g 6 x = -lam ^ 2 * torusDiv (fun y j ↦ ETil t y j * torusDiv (ETil t) y) x := rfl
        rw [h1, hcomm, torusDiv_scalar_mul hETil_sm.torusDiv hETil_sm x, vecDot_comm]
    rw [heq, torusL2Sq_const_mul (-lam ^ 2) _, show (-lam ^ 2) ^ 2 = lam ^ 4 by ring]
    have ha := torusL2Sq_add_le (hETil_sm.torusDiv.mul hETil_sm.torusDiv)
      (hETil_sm.vecDot hETil_sm.torusDiv.torusGrad)
    have hdiv_W : lam ^ 2 * torusH1Sq (torusDiv (ETil t)) ≤ 3 * W :=
      lam_sq_torusH1Sq_divE_le_three_weightedNormSq hETil_sm
    have hE_W : lam ^ 2 * torusVecH2Sq (ETil t) ≤ W := lam_sq_torusVecH2Sq_E_le_weightedNormSq
    have hgrad_div_W : lam ^ 2 * torusVecL2Sq (torusGrad (torusDiv (ETil t))) ≤ 3 * W :=
      (mul_le_mul_of_nonneg_left (torusVecL2Sq_grad_le_torusH1Sq _) (sq_nonneg lam)).trans hdiv_W
    have hsp := sobolevProductConst_pos.le
    have hss := sobolevSupConst_pos.le
    have hlam2 := sq_nonneg lam
    have hp1 : lam ^ 4 * torusL2Sq (fun x ↦ torusDiv (ETil t) x * torusDiv (ETil t) x) ≤
        9 * sobolevProductConst * W ^ 2 := by
      calc lam ^ 4 * torusL2Sq (fun x ↦ torusDiv (ETil t) x * torusDiv (ETil t) x)
          ≤ lam ^ 4 * (sobolevProductConst * torusH1Sq (torusDiv (ETil t)) *
              torusH1Sq (torusDiv (ETil t))) :=
            mul_le_mul_of_nonneg_left (sobolevProduct_le hETil_sm.torusDiv hETil_sm.torusDiv)
              (pow_nonneg hSol.lam_pos.le 4)
        _ = sobolevProductConst * (lam ^ 2 * torusH1Sq (torusDiv (ETil t))) *
              (lam ^ 2 * torusH1Sq (torusDiv (ETil t))) := by ring
        _ ≤ sobolevProductConst * (3 * W) * (3 * W) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hdiv_W hsp) hdiv_W
              (mul_nonneg hlam2 (torusH1Sq_nonneg _)) (by positivity)
        _ = 9 * sobolevProductConst * W ^ 2 := by ring
    have hp2 : lam ^ 4 * torusL2Sq (fun x ↦ vecDot (ETil t x) (torusGrad (torusDiv (ETil t)) x)) ≤
        9 * sobolevSupConst * W ^ 2 := by
      calc lam ^ 4 * torusL2Sq (fun x ↦ vecDot (ETil t x) (torusGrad (torusDiv (ETil t)) x))
          ≤ lam ^ 4 * (3 * sobolevSupConst * torusVecH2Sq (ETil t) *
              torusVecL2Sq (torusGrad (torusDiv (ETil t)))) :=
            mul_le_mul_of_nonneg_left
              (torusL2Sq_vecDot_sobolevSup_le hETil_sm hETil_sm.torusDiv.torusGrad)
              (pow_nonneg hSol.lam_pos.le 4)
        _ = 3 * sobolevSupConst * (lam ^ 2 * torusVecH2Sq (ETil t)) *
              (lam ^ 2 * torusVecL2Sq (torusGrad (torusDiv (ETil t)))) := by ring
        _ ≤ 3 * sobolevSupConst * W * (3 * W) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hE_W (by positivity)) hgrad_div_W
              (mul_nonneg hlam2 (torusVecL2Sq_nonneg _)) (by positivity)
        _ = 9 * sobolevSupConst * W ^ 2 := by ring
    have hmul4 := mul_le_mul_of_nonneg_left ha (pow_nonneg hSol.lam_pos.le 4)
    linarith
  have hint_split : ∫ x, timeDeriv zTil t x * (-torusLaplacian (zTil t) x) =
      -torusL2Sq (torusLaplacian (zTil t)) +
        ∫ x, ∑ i : Fin 7, g i x * (-torusLaplacian (zTil t) x) := by
    have hi0 := integrable_sq_smooth hzTil_sm.torusLaplacian
    have his := integrable_finsetSum Finset.univ fun i _ ↦
      integrable_of_isSmoothTorus ((hg_sm i).mul hzTil_sm.torusLaplacian.neg)
    have hfun : (fun x ↦ timeDeriv zTil t x * (-torusLaplacian (zTil t) x)) =
        fun x ↦ -(torusLaplacian (zTil t) x ^ 2) +
          ∑ i : Fin 7, g i x * (-torusLaplacian (zTil t) x) := funext hpde
    rw [hfun]
    dsimp only [zTil] at hi0 his ⊢
    rw [integral_add (f := fun x ↦ -(torusLaplacian (errTotalDensity nLam pLam n p t) x ^ 2))
      hi0.neg his, integral_neg, torusL2Sq_def]
  have hsum_g : 7 * ∑ i : Fin 7, torusL2Sq (g i) ≤
      K * (torusVecL2Sq (ETil t) + torusL2Sq (torusDiv (ETil t))) +
        K * lam ^ 4 * (torusVecL2Sq (ETil t) + torusL2Sq (torusDiv (ETil t)) +
          torusVecL2Sq (torusGrad (torusDiv (ETil t)))) +
        K * (torusVecL2Sq (torusGrad (zTil t)) + torusVecL2Sq (vTil t)) +
        K * W ^ 2 + K * lam ^ 4 := by
    simp only [Fin.sum_univ_seven]
    have hB2 : 0 ≤ B ^ 2 := sq_nonneg B
    have hlam4 : 0 ≤ lam ^ 4 := pow_nonneg hSol.lam_pos.le 4
    have hC1 : 0 ≤ C1 := torusL2Sq_nonneg _
    have hsp := sobolevProductConst_pos.le; have hss := sobolevSupConst_pos.le
    have hK_exp : K = 7 * (16 * B ^ 2 + 16 * B ^ 4 * C1 +
        18 * sobolevProductConst + 21 * sobolevSupConst) + 1 := rfl
    have hKa : 7 * (6 * B ^ 2) ≤ K := by
      have hle : 6 * B ^ 2 ≤ 16 * B ^ 2 + 16 * B ^ 4 * C1 +
          18 * sobolevProductConst + 21 * sobolevSupConst := by
        have : 0 ≤ 16 * B ^ 4 * C1 := by positivity
        linarith
      linarith
    have hKb : 7 * (16 * B ^ 2) ≤ K := by
      have hle : 16 * B ^ 2 ≤ 16 * B ^ 2 + 16 * B ^ 4 * C1 +
          18 * sobolevProductConst + 21 * sobolevSupConst := by
        have : 0 ≤ 16 * B ^ 4 * C1 := by positivity
        linarith
      linarith
    have hKc : 7 * (16 * B ^ 4 * C1) ≤ K := by
      have hle : 16 * B ^ 4 * C1 ≤ 16 * B ^ 2 + 16 * B ^ 4 * C1 +
          18 * sobolevProductConst + 21 * sobolevSupConst := by linarith
      linarith
    have hKd : 7 * (18 * sobolevProductConst + 21 * sobolevSupConst) ≤ K := by
      have hle : 18 * sobolevProductConst + 21 * sobolevSupConst ≤
          16 * B ^ 2 + 16 * B ^ 4 * C1 + 18 * sobolevProductConst + 21 * sobolevSupConst := by
        have : 0 ≤ 16 * B ^ 4 * C1 := by positivity
        linarith
      linarith
    have hn_E := torusVecL2Sq_nonneg (ETil t); have hn_dE := torusL2Sq_nonneg (torusDiv (ETil t))
    have hn_gdE := torusVecL2Sq_nonneg (torusGrad (torusDiv (ETil t)))
    have hn_gz := torusVecL2Sq_nonneg (torusGrad (zTil t))
    have hn_v := torusVecL2Sq_nonneg (vTil t)
    have hn_W2 : 0 ≤ W ^ 2 := sq_nonneg W
    have t1 : 7 * (6 * B ^ 2 * torusVecL2Sq (ETil t) + 2 * B ^ 2 * torusL2Sq (torusDiv (ETil t))) ≤
        K * (torusVecL2Sq (ETil t) + torusL2Sq (torusDiv (ETil t))) := by
      have hsub : 6 * B ^ 2 * torusVecL2Sq (ETil t) + 2 * B ^ 2 * torusL2Sq (torusDiv (ETil t)) ≤
          6 * B ^ 2 * (torusVecL2Sq (ETil t) + torusL2Sq (torusDiv (ETil t))) := by
        have : 0 ≤ 4 * B ^ 2 * torusL2Sq (torusDiv (ETil t)) := by positivity
        linarith
      calc 7 * (6 * B ^ 2 * torusVecL2Sq (ETil t) + 2 * B ^ 2 * torusL2Sq (torusDiv (ETil t)))
          ≤ 7 * (6 * B ^ 2 * (torusVecL2Sq (ETil t) + torusL2Sq (torusDiv (ETil t)))) := by
            gcongr
        _ = (7 * (6 * B ^ 2)) * (torusVecL2Sq (ETil t) + torusL2Sq (torusDiv (ETil t))) := by ring
        _ ≤ K * (torusVecL2Sq (ETil t) + torusL2Sq (torusDiv (ETil t))) :=
            mul_le_mul_of_nonneg_right hKa (by linarith)
    have t2 : 7 * (lam ^ 4 * (16 * B ^ 2 * torusL2Sq (torusDiv (ETil t)) +
          12 * B ^ 2 * torusVecL2Sq (torusGrad (torusDiv (ETil t))) +
          6 * B ^ 2 * torusVecL2Sq (ETil t))) ≤
        K * lam ^ 4 * (torusVecL2Sq (ETil t) + torusL2Sq (torusDiv (ETil t)) +
          torusVecL2Sq (torusGrad (torusDiv (ETil t)))) := by
      have hlin : 16 * B ^ 2 * torusL2Sq (torusDiv (ETil t)) +
            12 * B ^ 2 * torusVecL2Sq (torusGrad (torusDiv (ETil t))) +
            6 * B ^ 2 * torusVecL2Sq (ETil t) ≤
          16 * B ^ 2 * (torusVecL2Sq (ETil t) + torusL2Sq (torusDiv (ETil t)) +
            torusVecL2Sq (torusGrad (torusDiv (ETil t)))) := by
        have : 0 ≤ 10 * B ^ 2 * torusVecL2Sq (ETil t) := by positivity
        have : 0 ≤ 4 * B ^ 2 * torusVecL2Sq (torusGrad (torusDiv (ETil t))) := by positivity
        linarith
      have hsub : lam ^ 4 * (16 * B ^ 2 * torusL2Sq (torusDiv (ETil t)) +
            12 * B ^ 2 * torusVecL2Sq (torusGrad (torusDiv (ETil t))) +
            6 * B ^ 2 * torusVecL2Sq (ETil t)) ≤
          16 * B ^ 2 * (lam ^ 4 * (torusVecL2Sq (ETil t) + torusL2Sq (torusDiv (ETil t)) +
            torusVecL2Sq (torusGrad (torusDiv (ETil t))))) := by
        calc lam ^ 4 * (16 * B ^ 2 * torusL2Sq (torusDiv (ETil t)) +
                12 * B ^ 2 * torusVecL2Sq (torusGrad (torusDiv (ETil t))) +
                6 * B ^ 2 * torusVecL2Sq (ETil t))
            ≤ lam ^ 4 * (16 * B ^ 2 * (torusVecL2Sq (ETil t) + torusL2Sq (torusDiv (ETil t)) +
                torusVecL2Sq (torusGrad (torusDiv (ETil t))))) :=
              mul_le_mul_of_nonneg_left hlin hlam4
          _ = 16 * B ^ 2 * (lam ^ 4 * (torusVecL2Sq (ETil t) + torusL2Sq (torusDiv (ETil t)) +
                torusVecL2Sq (torusGrad (torusDiv (ETil t))))) := by ring
      calc 7 * (lam ^ 4 * (16 * B ^ 2 * torusL2Sq (torusDiv (ETil t)) +
              12 * B ^ 2 * torusVecL2Sq (torusGrad (torusDiv (ETil t))) +
              6 * B ^ 2 * torusVecL2Sq (ETil t)))
          ≤ 7 * (16 * B ^ 2 * (lam ^ 4 * (torusVecL2Sq (ETil t) + torusL2Sq (torusDiv (ETil t)) +
              torusVecL2Sq (torusGrad (torusDiv (ETil t)))))) := by gcongr
        _ = (7 * (16 * B ^ 2)) * (lam ^ 4 * (torusVecL2Sq (ETil t) +
              torusL2Sq (torusDiv (ETil t)) +
              torusVecL2Sq (torusGrad (torusDiv (ETil t))))) := by ring
        _ ≤ K * (lam ^ 4 * (torusVecL2Sq (ETil t) + torusL2Sq (torusDiv (ETil t)) +
              torusVecL2Sq (torusGrad (torusDiv (ETil t))))) :=
            mul_le_mul_of_nonneg_right hKb (by positivity)
        _ = K * lam ^ 4 * (torusVecL2Sq (ETil t) + torusL2Sq (torusDiv (ETil t)) +
              torusVecL2Sq (torusGrad (torusDiv (ETil t)))) := by ring
    have t3 : 7 * (16 * B ^ 4 * C1 * lam ^ 4) ≤ K * lam ^ 4 := by
      have heq : 7 * (16 * B ^ 4 * C1 * lam ^ 4) = (7 * (16 * B ^ 4 * C1)) * lam ^ 4 := by ring
      rw [heq]; exact mul_le_mul_of_nonneg_right hKc hlam4
    have t4 : 7 * (3 * B ^ 2 * torusVecL2Sq (torusGrad (zTil t)) +
          3 * B ^ 2 * torusVecL2Sq (vTil t)) ≤
        K * (torusVecL2Sq (torusGrad (zTil t)) + torusVecL2Sq (vTil t)) := by
      have heq : 7 * (3 * B ^ 2 * torusVecL2Sq (torusGrad (zTil t)) +
            3 * B ^ 2 * torusVecL2Sq (vTil t)) ≤
          (7 * (6 * B ^ 2)) * (torusVecL2Sq (torusGrad (zTil t)) + torusVecL2Sq (vTil t)) := by
        have : 0 ≤ 3 * B ^ 2 * torusVecL2Sq (torusGrad (zTil t)) := by positivity
        have : 0 ≤ 3 * B ^ 2 * torusVecL2Sq (vTil t) := by positivity
        linarith
      exact heq.trans (mul_le_mul_of_nonneg_right hKa (by linarith))
    have t5 : 7 * ((3 * sobolevSupConst + (18 * sobolevProductConst + 18 * sobolevSupConst)) *
          W ^ 2) ≤ K * W ^ 2 := by
      have heq : 7 * ((3 * sobolevSupConst + (18 * sobolevProductConst + 18 * sobolevSupConst)) *
            W ^ 2) = (7 * (18 * sobolevProductConst + 21 * sobolevSupConst)) * W ^ 2 := by ring
      rw [heq]; exact mul_le_mul_of_nonneg_right hKd hn_W2
    linarith [hg0, hg1, hg2, hg3, hg4, hg5, hg6]
  change (2 * ∫ x, timeDeriv zTil t x * (-torusLaplacian (zTil t) x)) +
      torusL2Sq (torusLaplacian (zTil t)) ≤ _
  linarith [hint_split, htest, hsum_g]

end TotalDensityLaplacianInequality

end Papers.arxiv_0905_2893
