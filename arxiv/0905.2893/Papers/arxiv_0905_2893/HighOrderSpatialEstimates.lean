module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fucai Li, "Quasineutral limit of the electro-diffusion model arising in Electrohydrodynamics",
arXiv:0905.2893 (v1), https://arxiv.org/abs/0905.2893v1 (J. Differential Equations 246 (2009),
3620-3641). Original paper copyright (c) 2009 Fucai Li, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_0905_2893.HighOrderSpatialHelpers

/-!
# High-Order Spatial Derivative Energy Estimates

This module establishes the electric-divergence (eq. (2.59)) and velocity-Laplacian
(eq. (2.63)) differential energy inequalities for the reduced error system
`(z̃^λ, Ẽ^λ, ṽ^λ)` on `[0, T] × UnitAddTorus (Fin 3)`, and combines them with
`Papers.arxiv_0905_2893.err_z_laplacian_deriv_le` (eq. (2.55)) to prove Lemma 2.5
(eqs. (2.50), (2.64) of `arXiv:0905.2893v1`), controlling
`‖Δ z̃^λ(t)‖²_{L²} + ‖Δ ṽ^λ(t)‖²_{L²} + ‖div Ẽ^λ(t)‖²_{L²} + λ² ‖∇ div Ẽ^λ(t)‖²_{L²}`
uniformly for `0 < λ ≤ λ₀` and `t ∈ [0, T]`.

## Main declarations

* `Papers.arxiv_0905_2893.err_div_electric_deriv_le`:
  differential energy inequality for `λ² ‖div Ẽ^λ(t)‖²_{L²}` with coercivity
  `2 λ² ‖∇ div Ẽ^λ(t)‖²_{L²} + κ₀ ‖div Ẽ^λ(t)‖²_{L²}`.
* `Papers.arxiv_0905_2893.err_vel_laplacian_deriv_le`:
  differential energy inequality for `‖∇ ṽ^λ(t)‖²_{L²}` with coercivity `μ ‖Δ ṽ^λ(t)‖²_{L²}`.
* `Papers.arxiv_0905_2893.lemma_2_5_high_order_spatial`:
  uniform-in-`λ` high-order spatial derivative bound controlling `(Δ z̃^λ, Δ ṽ^λ, div Ẽ^λ,`
  `λ ∇ div Ẽ^λ)` in `L²` on `[0, T]`.

## Source correspondence

* `main.tex` (`arXiv:0905.2893v1`):
  * Eq. (2.59): `Papers.arxiv_0905_2893.err_div_electric_deriv_le`
  * Eq. (2.63): `Papers.arxiv_0905_2893.err_vel_laplacian_deriv_le`
  * Lemma 2.5, eqs. (2.50), (2.64):
    `Papers.arxiv_0905_2893.lemma_2_5_high_order_spatial`

-/

public section

noncomputable section

open Filter MeasureTheory Set Topology TauCeti.UnitAddTorus
open scoped ContDiff Real

namespace Papers.arxiv_0905_2893

/-! ### 1. Electric-Divergence and Velocity-Laplacian Differential Energy Inequalities -/

section HighOrderDifferentialInequalities

/-- High-order spatial differential energy inequality for `λ² ‖div Ẽ^λ(t)‖²_{L²}` with coercivity
`2 λ² ‖∇ div Ẽ^λ(t)‖²_{L²} + κ₀ ‖div Ẽ^λ(t)‖²_{L²}` and `K > 0` independent of `λ` and `t`. -/
theorem err_div_electric_deriv_le
    {μ κ₀ : ℝ} {D : UnitAddTorus (Fin 3) → ℝ} {T₀ : WithTop ℝ}
    {n p Φ press : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    (hκ₀ : ∀ s ∈ timeInterval T₀, ∀ x, κ₀ ≤ n s x + p s x)
    (hκ₀_pos : 0 < κ₀)
    {T : ℝ} (hT0 : 0 ≤ T) (hT_lim : (T : WithTop ℝ) < T₀) :
    ∃ K > 0, ∀ {lam : ℝ} {TStar : WithTop ℝ}
      {nLam pLam ΦLam pressLam : ℝ → UnitAddTorus (Fin 3) → ℝ}
      {ELam vLam : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ},
      IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam →
      (T : WithTop ℝ) < min T₀ TStar →
      ∀ t ∈ Set.Icc 0 T,
        lam ^ 2 * (2 * ∫ x : UnitAddTorus (Fin 3),
          torusDiv (errVec ELam E t) x *
            torusDiv (vecTimeDeriv (errVec ELam E) t) x) +
          2 * lam ^ 2 * torusVecL2Sq (torusGrad (torusDiv (errVec ELam E t))) +
          κ₀ * torusL2Sq (torusDiv (errVec ELam E t)) ≤
        K * (torusL2Sq (errTotalDensity nLam pLam n p t) +
          torusVecL2Sq (torusGrad (errTotalDensity nLam pLam n p t)) +
          torusVecL2Sq (errVec ELam E t) + torusVecL2Sq (errVec vLam v t)) +
        K * lam ^ 4 * (torusVecL2Sq (errVec vLam v t) +
          torusVecL2Sq (torusGrad (torusDiv (errVec ELam E t)))) +
        K * (1 + lam ^ 2) * (weightedNormSq lam (errTotalDensity nLam pLam n p)
          (errVec ELam E) (errVec vLam v) t) ^ 2 +
        K * lam ^ 4 := by
  obtain ⟨bg⟩ := get_localBgBounds hLim hT0 hT_lim
  let B := bg.B
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one bg.hB
  let C1 := torusL2Sq (fun _ ↦ 1)
  let K := (7 / κ₀) * (6 * B ^ 2 + 22 * B ^ 4 * C1 +
    6 * sobolevProductConst + 9 * sobolevSupConst) + 1
  have hK_pos : 0 < K := by
    have : 0 ≤ C1 := torusL2Sq_nonneg _
    have := sobolevProductConst_pos; have := sobolevSupConst_pos
    dsimp only [K]; positivity
  refine ⟨K, hK_pos, ?_⟩
  intro lam TStar nLam pLam ΦLam pressLam ELam vLam hSol hT t ht
  have ht_min : t ∈ timeInterval (min T₀ TStar) := Icc_subset_timeInterval hT ht
  obtain ⟨ht0, _⟩ := mem_timeInterval_min_iff.1 ht_min
  let zTil := errTotalDensity nLam pLam n p
  let ETil := errVec ELam E
  let vTil := errVec vLam v
  let Z := totalDensity n p
  let dETil := torusDiv (ETil t)
  let dE := torusDiv (E t)
  have hzTil_sm := (isSmoothOnTimeTorus_errTotalDensity hSol.smooth_nLam hSol.smooth_pLam
    hLim.smooth_n hLim.smooth_p).at_time ht_min
  have hETil_sm := (isSmoothVecOnTimeTorus_errVec hSol.smooth_ELam hLim.smooth_E).at_time ht_min
  have hvTil_sm := (isSmoothVecOnTimeTorus_errVec hSol.smooth_vLam hLim.smooth_v).at_time ht_min
  have hE_sm := hLim.smooth_E.at_time ht0
  have hv_sm := hLim.smooth_v.at_time ht0
  have hZ_sm := (hLim.smooth_n.totalDensity hLim.smooth_p).at_time ht0
  have hD_sm := hLim.smooth_D
  have hdETil_sm := hETil_sm.torusDiv
  have hdE_sm := hE_sm.torusDiv
  have hvTil_comp := (isSmoothTorusVec_iff _).1 hvTil_sm
  have hv_comp := (isSmoothTorusVec_iff _).1 hv_sm
  let h : Fin 7 → UnitAddTorus (Fin 3) → ℝ := fun i ↦ match i with
    | 0 => fun x ↦ -vecDot (torusGrad (Z t) x) (ETil t x)
    | 1 => fun x ↦ -lam ^ 2 * (timeDeriv (fun s ↦ torusDiv (E s)) t x - torusLaplacian dE x)
    | 2 => fun x ↦ -torusDiv (fun y j ↦ zTil t y * E t y j) x
    | 3 => fun x ↦ torusDiv (fun y j ↦ D y * vTil t y j) x
    | 4 => fun x ↦ -lam ^ 2 * torusDiv (fun y j ↦ vTil t y j * dE y + v t y j * dE y) x
    | 5 => fun x ↦ -lam ^ 2 * torusDiv (fun y j ↦ vTil t y j * dETil y) x
    | 6 => fun x ↦ -torusDiv (fun y j ↦ zTil t y * ETil t y j) x
  have hh_sm : ∀ i : Fin 7, IsSmoothTorus (h i) := fun i ↦ by
    fin_cases i
    · exact (hZ_sm.torusGrad.vecDot hETil_sm).neg
    · exact ((hLim.smooth_E.torusDiv.timeDeriv.at_time ht0).sub hdE_sm.torusLaplacian).smul
        (-lam ^ 2)
    · exact (hE_sm.scalar_mul hzTil_sm).torusDiv.neg
    · exact (hvTil_sm.scalar_mul hD_sm).torusDiv
    · exact ((isSmoothTorusVec_iff _).2 fun j ↦
        ((hvTil_comp j).mul hdE_sm).add ((hv_comp j).mul hdE_sm)).torusDiv.smul (-lam ^ 2)
    · exact ((isSmoothTorusVec_iff _).2 fun j ↦
        (hvTil_comp j).mul hdETil_sm).torusDiv.smul (-lam ^ 2)
    · exact (hETil_sm.scalar_mul hzTil_sm).torusDiv.neg
  have htr_zero : ∫ x : UnitAddTorus (Fin 3),
      torusDiv (fun y j ↦ v t y j * dETil y) x * dETil x = 0 := by
    have hcomm_fn : (fun y j ↦ v t y j * dETil y) = fun y j ↦ dETil y * v t y j :=
      funext fun y ↦ funext fun j ↦ mul_comm _ _
    have heq : (fun x ↦ torusDiv (fun y j ↦ v t y j * dETil y) x * dETil x) =
        fun x ↦ vecDot (v t x) (torusGrad dETil x) * dETil x := funext fun x ↦ by
      rw [hcomm_fn, torusDiv_scalar_mul hdETil_sm hv_sm x, hLim.div_vel_eq ht0 x, mul_zero,
        zero_add, vecDot_comm]
    have hskew := integral_advect_scalar_mul hv_sm hdETil_sm hdETil_sm (hLim.div_vel_eq ht0)
    have hcomm : (fun x ↦ dETil x * vecDot (v t x) (torusGrad dETil x)) =
        fun x ↦ vecDot (v t x) (torusGrad dETil x) * dETil x := funext fun x ↦ mul_comm _ _
    rw [heq]; rw [hcomm] at hskew; linarith
  have hlap_dir : ∫ x, (-torusDiv (torusGrad dETil) x) * dETil x = torusVecL2Sq (torusGrad dETil) :=
    by
      have heq : (fun x ↦ (-torusDiv (torusGrad dETil) x) * dETil x) =
          fun x ↦ dETil x * (-torusLaplacian dETil x) := funext fun x ↦ by
        rw [torusDiv_torusGrad]; ring
      rw [heq, integral_self_mul_neg_torusLaplacian hdETil_sm]
  have hpde : ∀ x,
      (lam ^ 2 * torusDiv (vecTimeDeriv ETil t) x +
        lam ^ 2 * (-torusDiv (torusGrad dETil) x) + Z t x * dETil x) * dETil x =
      (∑ i : Fin 7, h i x * dETil x) -
        lam ^ 2 * (torusDiv (fun y j ↦ v t y j * dETil y) x * dETil x) := fun x ↦ by
    have hred := reduced_err_electric_eq hSol hLim ht_min x
    have hdt_comm : timeDeriv (fun s ↦ torusDiv (ETil s)) t x = torusDiv (vecTimeDeriv ETil t) x :=
      timeDeriv_torusDiv (isSmoothVecOnTimeTorus_errVec hSol.smooth_ELam hLim.smooth_E) ht_min x
    have hZE : torusDiv (fun y j ↦ Z t y * ETil t y j) x =
        Z t x * dETil x + vecDot (torusGrad (Z t) x) (ETil t x) :=
      torusDiv_scalar_mul hZ_sm hETil_sm x
    have hlast : torusDiv (fun y j ↦ vTil t y j * dETil y + v t y j * dETil y) x =
        torusDiv (fun y j ↦ vTil t y j * dETil y) x + torusDiv (fun y j ↦ v t y j * dETil y) x :=
      torusDiv_add ((isSmoothTorusVec_iff _).2 fun j ↦ (hvTil_comp j).mul hdETil_sm)
        ((isSmoothTorusVec_iff _).2 fun j ↦ (hv_comp j).mul hdETil_sm) x
    simp only [Fin.sum_univ_seven]
    dsimp only [h, zTil, ETil, vTil, Z, dETil, dE] at hred hdt_comm hZE hlast ⊢
    rw [hdt_comm, hZE, hlast] at hred
    linear_combination hred * torusDiv (errVec ELam E t) x
  have htest := seven_scalar_test_bound hh_sm hdETil_sm (ε := κ₀ / 14) (by positivity)
  have h14 : 14 * (κ₀ / 14) = κ₀ := by field_simp
  have hdiv7 : (1 : ℝ) / (2 * (κ₀ / 14)) = 7 / κ₀ := by field_simp; ring
  rw [h14, hdiv7] at htest
  let W := weightedNormSq lam zTil ETil vTil t
  have hW_nn : 0 ≤ W := weightedNormSq_nonneg lam zTil ETil vTil t
  have hh0 : torusL2Sq (h 0) ≤ 3 * B ^ 2 * torusVecL2Sq (ETil t) := by
    have heq : h 0 = fun x ↦ -vecDot (torusGrad (Z t) x) (ETil t x) := rfl
    rw [heq, torusL2Sq_neg]
    exact torusL2Sq_vecDot_le_sup_mul hZ_sm.torusGrad hETil_sm (bg.hgradZ t ht)
  have hh1 : torusL2Sq (h 1) ≤ 4 * B ^ 4 * C1 * lam ^ 4 := by
    have heq : h 1 = fun x ↦ (-lam ^ 2) *
        (timeDeriv (fun s ↦ torusDiv (E s)) t x - torusLaplacian dE x) := rfl
    rw [heq, torusL2Sq_const_mul (-lam ^ 2) _, show (-lam ^ 2) ^ 2 = lam ^ 4 by ring]
    have hpt : ∀ x, |timeDeriv (fun s ↦ torusDiv (E s)) t x - torusLaplacian dE x| ≤ 2 * B ^ 2 :=
      fun x ↦ by
        rw [timeDeriv_torusDiv hLim.smooth_E ht0 x]
        have hB1 : B ≤ B ^ 2 := by nlinarith [bg.hB]
        linarith [abs_sub (torusDiv (vecTimeDeriv E t) x) (torusLaplacian dE x),
          bg.hdEt t ht x, bg.hlapdE t ht x]
    have hsup := torusL2Sq_le_sup_sq
      ((hLim.smooth_E.torusDiv.timeDeriv.at_time ht0).sub hdE_sm.torusLaplacian) hpt
    rw [show (2 * B ^ 2) ^ 2 * C1 = 4 * B ^ 4 * C1 by dsimp only [C1]; ring] at hsup
    nlinarith [pow_nonneg hSol.lam_pos.le 4]
  have hh2 : torusL2Sq (h 2) ≤
      2 * B ^ 2 * torusL2Sq (zTil t) + 6 * B ^ 2 * torusVecL2Sq (torusGrad (zTil t)) := by
    have heq : h 2 = fun x ↦ -(zTil t x * dE x + vecDot (torusGrad (zTil t) x) (E t x)) :=
      funext fun x ↦ by
        have h1 : h 2 x = -torusDiv (fun y j ↦ zTil t y * E t y j) x := rfl
        rw [h1, torusDiv_scalar_mul hzTil_sm hE_sm x]
    rw [heq, torusL2Sq_neg]
    have hcomm : (fun x ↦ zTil t x * dE x) = fun x ↦ dE x * zTil t x := funext fun x ↦ mul_comm _ _
    have hb1 : torusL2Sq (fun x ↦ zTil t x * dE x) ≤ B ^ 2 * torusL2Sq (zTil t) := by
      rw [hcomm]; exact torusL2Sq_mul_le_sup_mul hdE_sm hzTil_sm (bg.hdE t ht)
    linarith [torusL2Sq_add_le (hzTil_sm.mul hdE_sm) (hzTil_sm.torusGrad.vecDot hE_sm), hb1,
      torusL2Sq_vecDot_comm_sup_mul hzTil_sm.torusGrad hE_sm (bg.hE t ht)]
  have hh3 : torusL2Sq (h 3) ≤ 3 * B ^ 2 * torusVecL2Sq (vTil t) := by
    have heq : h 3 = fun x ↦ vecDot (torusGrad D x) (vTil t x) := funext fun x ↦ by
      have h1 : h 3 x = torusDiv (fun y j ↦ D y * vTil t y j) x := rfl
      rw [h1, torusDiv_scalar_mul hD_sm hvTil_sm x, reduced_err_div_vel_eq hSol hLim ht_min x]; ring
    rw [heq]; exact torusL2Sq_vecDot_le_sup_mul hD_sm.torusGrad hvTil_sm bg.hgradD
  have hh4 : torusL2Sq (h 4) ≤ lam ^ 4 * (6 * B ^ 2 * torusVecL2Sq (vTil t) + 18 * B ^ 4 * C1) :=
    by
      have heq : h 4 = fun x ↦ (-lam ^ 2) *
          (vecDot (vTil t x) (torusGrad dE x) + vecDot (v t x) (torusGrad dE x)) :=
        funext fun x ↦ by
        have hcomm : (fun y j ↦ vTil t y j * dE y + v t y j * dE y) =
            fun y j ↦ dE y * vTil t y j + dE y * v t y j :=
          funext fun y ↦ funext fun j ↦ by ring
        have h1 : h 4 x = -lam ^ 2 * torusDiv (fun y j ↦ vTil t y j * dE y + v t y j * dE y) x :=
          rfl
        rw [h1, hcomm,
          torusDiv_add (hvTil_sm.scalar_mul hdE_sm) (hv_sm.scalar_mul hdE_sm) x,
          torusDiv_scalar_mul hdE_sm hvTil_sm x, reduced_err_div_vel_eq hSol hLim ht_min x,
          torusDiv_scalar_mul hdE_sm hv_sm x, hLim.div_vel_eq ht0 x,
          vecDot_comm (torusGrad (torusDiv (E t)) x) (errVec vLam v t x),
          vecDot_comm (torusGrad (torusDiv (E t)) x) (v t x)]; ring
      rw [heq, torusL2Sq_const_mul (-lam ^ 2) _, show (-lam ^ 2) ^ 2 = lam ^ 4 by ring]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hSol.lam_pos.le 4)
      have hpt2 : ∀ x, |vecDot (v t x) (torusGrad dE x)| ≤ 3 * B ^ 2 := fun x ↦ by
        simp only [vecDot_apply, Fin.sum_univ_three]
        have hm : ∀ j : Fin 3, |v t x j * torusGrad dE x j| ≤ B ^ 2 := fun j ↦ by
          rw [abs_mul, sq]
          exact mul_le_mul (bg.hv t ht x j) (bg.hgraddE t ht x j) (abs_nonneg _) hB_pos.le
        linarith [abs_add_le (v t x 0 * torusGrad dE x 0 + v t x 1 * torusGrad dE x 1)
          (v t x 2 * torusGrad dE x 2),
          abs_add_le (v t x 0 * torusGrad dE x 0) (v t x 1 * torusGrad dE x 1), hm 0, hm 1, hm 2]
      have hb2 := torusL2Sq_le_sup_sq (hv_sm.vecDot hdE_sm.torusGrad) hpt2
      rw [show (3 * B ^ 2) ^ 2 * C1 = 9 * B ^ 4 * C1 by dsimp only [C1]; ring] at hb2
      linarith [torusL2Sq_add_le (hvTil_sm.vecDot hdE_sm.torusGrad) (hv_sm.vecDot hdE_sm.torusGrad),
        torusL2Sq_vecDot_comm_sup_mul hvTil_sm hdE_sm.torusGrad (bg.hgraddE t ht), hb2]
  have hh5 : torusL2Sq (h 5) ≤ 9 * sobolevSupConst * lam ^ 2 * W ^ 2 := by
    have heq : h 5 = fun x ↦ (-lam ^ 2) * vecDot (vTil t x) (torusGrad dETil x) := funext fun x ↦ by
      have hcomm : (fun y j ↦ vTil t y j * dETil y) = fun y j ↦ dETil y * vTil t y j :=
        funext fun y ↦ funext fun j ↦ mul_comm _ _
      have h1 : h 5 x = -lam ^ 2 * torusDiv (fun y j ↦ vTil t y j * dETil y) x := rfl
      rw [h1, hcomm, torusDiv_scalar_mul hdETil_sm hvTil_sm x,
        reduced_err_div_vel_eq hSol hLim ht_min x, vecDot_comm]; ring
    rw [heq, torusL2Sq_const_mul (-lam ^ 2) _, show (-lam ^ 2) ^ 2 = lam ^ 4 by ring]
    have h2 : torusVecH2Sq (vTil t) ≤ W := torusVecH2Sq_v_le_weightedNormSq
    have hdiv_W : lam ^ 2 * torusH1Sq (torusDiv (ETil t)) ≤ 3 * W :=
      lam_sq_torusH1Sq_divE_le_three_weightedNormSq hETil_sm
    have h3 : lam ^ 2 * torusVecL2Sq (torusGrad dETil) ≤ 3 * W :=
      (mul_le_mul_of_nonneg_left (torusVecL2Sq_grad_le_torusH1Sq _) (sq_nonneg lam)).trans hdiv_W
    have hss := sobolevSupConst_pos.le
    have hlam2 := sq_nonneg lam
    calc lam ^ 4 * torusL2Sq (fun x ↦ vecDot (vTil t x) (torusGrad dETil x))
        ≤ lam ^ 4 *
            (3 * sobolevSupConst * torusVecH2Sq (vTil t) * torusVecL2Sq (torusGrad dETil)) :=
          mul_le_mul_of_nonneg_left (torusL2Sq_vecDot_sobolevSup_le hvTil_sm hdETil_sm.torusGrad)
            (pow_nonneg hSol.lam_pos.le 4)
      _ = 3 * sobolevSupConst * lam ^ 2 * torusVecH2Sq (vTil t) *
            (lam ^ 2 * torusVecL2Sq (torusGrad dETil)) := by ring
      _ ≤ 3 * sobolevSupConst * lam ^ 2 * W * (3 * W) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) h3
            (mul_nonneg hlam2 (torusVecL2Sq_nonneg _)) (by positivity)
      _ = 9 * sobolevSupConst * lam ^ 2 * W ^ 2 := by ring
  have hh6 : torusL2Sq (h 6) ≤ (6 * sobolevSupConst + 6 * sobolevProductConst) * W ^ 2 := by
    have heq : h 6 = fun x ↦ -(zTil t x * dETil x + vecDot (torusGrad (zTil t) x) (ETil t x)) :=
      funext fun x ↦ by
        have h1 : h 6 x = -torusDiv (fun y j ↦ zTil t y * ETil t y j) x := rfl
        rw [h1, torusDiv_scalar_mul hzTil_sm hETil_sm x]
    rw [heq, torusL2Sq_neg]
    have hss := sobolevSupConst_pos.le
    have hsp := sobolevProductConst_pos.le
    have hb1 : torusL2Sq (fun x ↦ zTil t x * dETil x) ≤ 3 * sobolevSupConst * W ^ 2 := by
      have hm := torusL2Sq_mul_le_sup_mul hzTil_sm hdETil_sm
        (M := Real.sqrt (sobolevSupConst * torusH2Sq (zTil t))) fun x ↦ by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (sobolevSup_le hzTil_sm x)
      rw [Real.sq_sqrt (mul_nonneg sobolevSupConst_pos.le (torusH2Sq_nonneg _))] at hm
      have hd1 : torusL2Sq dETil ≤ 3 * W :=
        (torusL2Sq_div_le_three_mul_torusVecH1Sq hETil_sm).trans
          (mul_le_mul_of_nonneg_left torusVecH1Sq_E_le_weightedNormSq (by norm_num))
      have hz1 : torusH2Sq (zTil t) ≤ W := torusH2Sq_z_le_weightedNormSq
      calc torusL2Sq (fun x ↦ zTil t x * dETil x)
          ≤ sobolevSupConst * torusH2Sq (zTil t) * torusL2Sq dETil := hm
        _ ≤ sobolevSupConst * W * (3 * W) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hz1 hss) hd1 (torusL2Sq_nonneg _) (by positivity)
        _ = 3 * sobolevSupConst * W ^ 2 := by ring
    have hb2 : torusL2Sq (fun x ↦ vecDot (torusGrad (zTil t) x) (ETil t x)) ≤
        3 * sobolevProductConst * W ^ 2 := by
      have hg1 : torusVecH1Sq (torusGrad (zTil t)) ≤ W := torusVecH1Sq_grad_z_le_weightedNormSq
      have he1 : torusVecH1Sq (ETil t) ≤ W := torusVecH1Sq_E_le_weightedNormSq
      calc torusL2Sq (fun x ↦ vecDot (torusGrad (zTil t) x) (ETil t x))
          ≤ 3 * sobolevProductConst * torusVecH1Sq (torusGrad (zTil t)) * torusVecH1Sq (ETil t) :=
            torusL2Sq_vecDot_sobolevProduct_le hzTil_sm.torusGrad hETil_sm
        _ ≤ 3 * sobolevProductConst * W * W :=
            mul_le_mul (mul_le_mul_of_nonneg_left hg1 (by positivity)) he1
              (torusVecH1Sq_nonneg _) (by positivity)
        _ = 3 * sobolevProductConst * W ^ 2 := by ring
    linarith [torusL2Sq_add_le (hzTil_sm.mul hdETil_sm) (hzTil_sm.torusGrad.vecDot hETil_sm)]
  have hint_eq :
      lam ^ 2 * (∫ x, dETil x * torusDiv (vecTimeDeriv ETil t) x) +
        lam ^ 2 * torusVecL2Sq (torusGrad dETil) + ∫ x, Z t x * (dETil x) ^ 2 =
      ∫ x, ∑ i : Fin 7, h i x * dETil x := by
    have hi_a := integrable_of_isSmoothTorus
      (((isSmoothVecOnTimeTorus_errVec hSol.smooth_ELam hLim.smooth_E).vecTimeDeriv.at_time
        ht_min).torusDiv.mul hdETil_sm)
    have hi_b := integrable_of_isSmoothTorus (hdETil_sm.torusGrad.torusDiv.neg.mul hdETil_sm)
    have hi_c : Integrable (fun x ↦ Z t x * (dETil x) ^ 2) := by
      simpa only [sq, mul_assoc] using
        integrable_of_isSmoothTorus ((hZ_sm.mul hdETil_sm).mul hdETil_sm)
    have his := integrable_finsetSum Finset.univ fun i _ ↦
      integrable_of_isSmoothTorus ((hh_sm i).mul hdETil_sm)
    have hitr : Integrable (fun x ↦ torusDiv (fun y j ↦ v t y j * dETil y) x * dETil x) :=
      integrable_of_isSmoothTorus
        (((isSmoothTorusVec_iff _).2 fun j ↦ (hv_comp j).mul hdETil_sm).torusDiv.mul hdETil_sm)
    have hfun : (fun x ↦ (lam ^ 2 * torusDiv (vecTimeDeriv ETil t) x +
          lam ^ 2 * (-torusDiv (torusGrad dETil) x) + Z t x * dETil x) * dETil x) =
        fun x ↦ (lam ^ 2 * (torusDiv (vecTimeDeriv ETil t) x * dETil x) +
          lam ^ 2 * ((-torusDiv (torusGrad dETil) x) * dETil x)) + Z t x * (dETil x) ^ 2 :=
      funext fun x ↦ by ring
    have hcomm : (∫ x, torusDiv (vecTimeDeriv ETil t) x * dETil x) =
        ∫ x, dETil x * torusDiv (vecTimeDeriv ETil t) x :=
      congrArg (fun f ↦ ∫ x, f x) (funext fun x ↦ mul_comm _ _)
    have hlhs := congrArg (fun f ↦ ∫ x, f x) (funext hpde)
    rw [hfun] at hlhs
    dsimp only [zTil, ETil, vTil, Z, dETil, dE] at hi_a hi_b hi_c his hitr hlhs ⊢
    rw [integral_add
        (f := fun x ↦ lam ^ 2 * (torusDiv (vecTimeDeriv (errVec ELam E) t) x *
          torusDiv (errVec ELam E t) x) +
          lam ^ 2 * (-torusDiv (torusGrad (torusDiv (errVec ELam E t))) x *
            torusDiv (errVec ELam E t) x))
        ((hi_a.const_mul (lam ^ 2)).add (hi_b.const_mul (lam ^ 2))) hi_c,
      integral_add
        (f := fun x ↦ lam ^ 2 * (torusDiv (vecTimeDeriv (errVec ELam E) t) x *
          torusDiv (errVec ELam E t) x))
        (hi_a.const_mul (lam ^ 2)) (hi_b.const_mul (lam ^ 2)),
      integral_const_mul, integral_const_mul] at hlhs
    rw [integral_sub
        (f := fun x ↦ ∑ i : Fin 7, h i x * torusDiv (errVec ELam E t) x)
        his (hitr.const_mul (lam ^ 2)),
      integral_const_mul] at hlhs
    dsimp only [ETil, dETil] at hcomm hlap_dir htr_zero ⊢
    rw [hcomm, hlap_dir, htr_zero, mul_zero, sub_zero] at hlhs
    exact hlhs
  have hsum_h : (7 / κ₀) * ∑ i : Fin 7, torusL2Sq (h i) ≤
      K * (torusL2Sq (zTil t) + torusVecL2Sq (torusGrad (zTil t)) +
          torusVecL2Sq (ETil t) + torusVecL2Sq (vTil t)) +
        K * lam ^ 4 * (torusVecL2Sq (vTil t) + torusVecL2Sq (torusGrad dETil)) +
        K * (1 + lam ^ 2) * W ^ 2 + K * lam ^ 4 := by
    simp only [Fin.sum_univ_seven]
    have h7κ : 0 ≤ 7 / κ₀ := by positivity
    have hB2 : 0 ≤ B ^ 2 := sq_nonneg B
    have hlam2 : 0 ≤ lam ^ 2 := sq_nonneg lam
    have hlam4 : 0 ≤ lam ^ 4 := pow_nonneg hSol.lam_pos.le 4
    have hC1 : 0 ≤ C1 := torusL2Sq_nonneg _
    have hsp := sobolevProductConst_pos.le; have hss := sobolevSupConst_pos.le
    have hK_exp : K = 7 / κ₀ * (6 * B ^ 2 + 22 * B ^ 4 * C1 +
        6 * sobolevProductConst + 9 * sobolevSupConst) + 1 := rfl
    have hKa : (7 / κ₀) * (6 * B ^ 2) ≤ K := by
      have hle : 6 * B ^ 2 ≤ 6 * B ^ 2 + 22 * B ^ 4 * C1 +
          6 * sobolevProductConst + 9 * sobolevSupConst := by
        have : 0 ≤ 22 * B ^ 4 * C1 := by positivity
        linarith
      have := mul_le_mul_of_nonneg_left hle h7κ
      linarith
    have hKb : (7 / κ₀) * (22 * B ^ 4 * C1) ≤ K := by
      have hle : 22 * B ^ 4 * C1 ≤ 6 * B ^ 2 + 22 * B ^ 4 * C1 +
          6 * sobolevProductConst + 9 * sobolevSupConst := by linarith
      have := mul_le_mul_of_nonneg_left hle h7κ
      linarith
    have hKc : (7 / κ₀) * (9 * sobolevSupConst + 6 * sobolevProductConst) ≤ K := by
      have hle : 9 * sobolevSupConst + 6 * sobolevProductConst ≤ 6 * B ^ 2 + 22 * B ^ 4 * C1 +
          6 * sobolevProductConst + 9 * sobolevSupConst := by
        have : 0 ≤ 22 * B ^ 4 * C1 := by positivity
        linarith
      have := mul_le_mul_of_nonneg_left hle h7κ
      linarith
    have hn_z := torusL2Sq_nonneg (zTil t); have hn_gz := torusVecL2Sq_nonneg (torusGrad (zTil t))
    have hn_E := torusVecL2Sq_nonneg (ETil t); have hn_v := torusVecL2Sq_nonneg (vTil t)
    have hn_gdE := torusVecL2Sq_nonneg (torusGrad dETil); have hn_W2 : 0 ≤ W ^ 2 := sq_nonneg W
    have t1 : (7 / κ₀) * (2 * B ^ 2 * torusL2Sq (zTil t) +
          6 * B ^ 2 * torusVecL2Sq (torusGrad (zTil t)) +
          3 * B ^ 2 * torusVecL2Sq (ETil t) + 3 * B ^ 2 * torusVecL2Sq (vTil t)) ≤
        K * (torusL2Sq (zTil t) + torusVecL2Sq (torusGrad (zTil t)) +
          torusVecL2Sq (ETil t) + torusVecL2Sq (vTil t)) := by
      have hsub : 2 * B ^ 2 * torusL2Sq (zTil t) + 6 * B ^ 2 * torusVecL2Sq (torusGrad (zTil t)) +
          3 * B ^ 2 * torusVecL2Sq (ETil t) + 3 * B ^ 2 * torusVecL2Sq (vTil t) ≤
          6 * B ^ 2 * (torusL2Sq (zTil t) + torusVecL2Sq (torusGrad (zTil t)) +
            torusVecL2Sq (ETil t) + torusVecL2Sq (vTil t)) := by
        have : 0 ≤ B ^ 2 * torusL2Sq (zTil t) := mul_nonneg hB2 hn_z
        have : 0 ≤ B ^ 2 * torusVecL2Sq (ETil t) := mul_nonneg hB2 hn_E
        have : 0 ≤ B ^ 2 * torusVecL2Sq (vTil t) := mul_nonneg hB2 hn_v
        linarith
      calc (7 / κ₀) * (2 * B ^ 2 * torusL2Sq (zTil t) +
              6 * B ^ 2 * torusVecL2Sq (torusGrad (zTil t)) +
              3 * B ^ 2 * torusVecL2Sq (ETil t) + 3 * B ^ 2 * torusVecL2Sq (vTil t))
          ≤ (7 / κ₀) * (6 * B ^ 2 * (torusL2Sq (zTil t) + torusVecL2Sq (torusGrad (zTil t)) +
              torusVecL2Sq (ETil t) + torusVecL2Sq (vTil t))) :=
            mul_le_mul_of_nonneg_left hsub h7κ
        _ = ((7 / κ₀) * (6 * B ^ 2)) * (torusL2Sq (zTil t) + torusVecL2Sq (torusGrad (zTil t)) +
              torusVecL2Sq (ETil t) + torusVecL2Sq (vTil t)) := by ring
        _ ≤ K * (torusL2Sq (zTil t) + torusVecL2Sq (torusGrad (zTil t)) +
              torusVecL2Sq (ETil t) + torusVecL2Sq (vTil t)) :=
            mul_le_mul_of_nonneg_right hKa (by linarith)
    have t2 : (7 / κ₀) * (lam ^ 4 * (6 * B ^ 2 * torusVecL2Sq (vTil t))) ≤
        K * lam ^ 4 * (torusVecL2Sq (vTil t) + torusVecL2Sq (torusGrad dETil)) := by
      have hsub : lam ^ 4 * (6 * B ^ 2 * torusVecL2Sq (vTil t)) ≤
          6 * B ^ 2 * (lam ^ 4 * (torusVecL2Sq (vTil t) + torusVecL2Sq (torusGrad dETil))) := by
        have h1 : 0 ≤ 6 * B ^ 2 * (lam ^ 4 * torusVecL2Sq (torusGrad dETil)) := by positivity
        linarith
      calc (7 / κ₀) * (lam ^ 4 * (6 * B ^ 2 * torusVecL2Sq (vTil t)))
          ≤ (7 / κ₀) * (6 * B ^ 2 * (lam ^ 4 *
              (torusVecL2Sq (vTil t) + torusVecL2Sq (torusGrad dETil)))) :=
            mul_le_mul_of_nonneg_left hsub h7κ
        _ = ((7 / κ₀) * (6 * B ^ 2)) *
              (lam ^ 4 * (torusVecL2Sq (vTil t) + torusVecL2Sq (torusGrad dETil))) := by ring
        _ ≤ K * (lam ^ 4 * (torusVecL2Sq (vTil t) + torusVecL2Sq (torusGrad dETil))) :=
            mul_le_mul_of_nonneg_right hKa (by positivity)
        _ = K * lam ^ 4 * (torusVecL2Sq (vTil t) + torusVecL2Sq (torusGrad dETil)) := by ring
    have t3 : (7 / κ₀) * (4 * B ^ 4 * C1 * lam ^ 4 + lam ^ 4 * (18 * B ^ 4 * C1)) ≤
        K * lam ^ 4 := by
      have heq : (7 / κ₀) * (4 * B ^ 4 * C1 * lam ^ 4 + lam ^ 4 * (18 * B ^ 4 * C1)) =
          ((7 / κ₀) * (22 * B ^ 4 * C1)) * lam ^ 4 := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right hKb hlam4
    have t4 : (7 / κ₀) * (9 * sobolevSupConst * lam ^ 2 * W ^ 2 +
          (6 * sobolevSupConst + 6 * sobolevProductConst) * W ^ 2) ≤
        K * (1 + lam ^ 2) * W ^ 2 := by
      have hsub : 9 * sobolevSupConst * lam ^ 2 * W ^ 2 +
          (6 * sobolevSupConst + 6 * sobolevProductConst) * W ^ 2 ≤
          (9 * sobolevSupConst + 6 * sobolevProductConst) * ((1 + lam ^ 2) * W ^ 2) := by
        have h1 : 0 ≤ 6 * sobolevProductConst * lam ^ 2 * W ^ 2 := by positivity
        have h2 : 0 ≤ 3 * sobolevSupConst * W ^ 2 := by positivity
        linarith
      calc (7 / κ₀) * (9 * sobolevSupConst * lam ^ 2 * W ^ 2 +
              (6 * sobolevSupConst + 6 * sobolevProductConst) * W ^ 2)
          ≤ (7 / κ₀) * ((9 * sobolevSupConst + 6 * sobolevProductConst) *
              ((1 + lam ^ 2) * W ^ 2)) :=
            mul_le_mul_of_nonneg_left hsub h7κ
        _ = ((7 / κ₀) * (9 * sobolevSupConst + 6 * sobolevProductConst)) *
              ((1 + lam ^ 2) * W ^ 2) := by ring
        _ ≤ K * ((1 + lam ^ 2) * W ^ 2) :=
            mul_le_mul_of_nonneg_right hKc (by positivity)
        _ = K * (1 + lam ^ 2) * W ^ 2 := by ring
    have hsum_raw :
        torusL2Sq (h 0) + torusL2Sq (h 1) + torusL2Sq (h 2) + torusL2Sq (h 3) +
          torusL2Sq (h 4) + torusL2Sq (h 5) + torusL2Sq (h 6) ≤
        (2 * B ^ 2 * torusL2Sq (zTil t) + 6 * B ^ 2 * torusVecL2Sq (torusGrad (zTil t)) +
          3 * B ^ 2 * torusVecL2Sq (ETil t) + 3 * B ^ 2 * torusVecL2Sq (vTil t)) +
        (lam ^ 4 * (6 * B ^ 2 * torusVecL2Sq (vTil t))) +
        (4 * B ^ 4 * C1 * lam ^ 4 + lam ^ 4 * (18 * B ^ 4 * C1)) +
        (9 * sobolevSupConst * lam ^ 2 * W ^ 2 +
          (6 * sobolevSupConst + 6 * sobolevProductConst) * W ^ 2) := by
      linarith [hh0, hh1, hh2, hh3, hh4, hh5, hh6]
    have hmul := mul_le_mul_of_nonneg_left hsum_raw h7κ
    linarith [hmul, t1, t2, t3, t4]
  have hκ₀_Z : ∀ x, κ₀ ≤ totalDensity n p t x := fun x ↦ by
    rw [totalDensity_apply]; exact hκ₀ t ht0 x
  change lam ^ 2 * (2 * ∫ x, dETil x * torusDiv (vecTimeDeriv ETil t) x) +
      2 * lam ^ 2 * torusVecL2Sq (torusGrad dETil) + κ₀ * torusL2Sq dETil ≤ _
  linarith [hint_eq, coercive_totalDensity_scalar hZ_sm hκ₀_Z hdETil_sm, htest, hsum_h]

/-- High-order spatial differential energy inequality for `‖∇ ṽ^λ(t)‖²_{L²}` with coercivity
`μ ‖Δ ṽ^λ(t)‖²_{L²}` and `K > 0` independent of `λ` and `t`. -/
theorem err_vel_laplacian_deriv_le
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
          vecDot (vecTimeDeriv (errVec vLam v) t x)
            (fun k ↦ -torusVecLaplacian (errVec vLam v t) x k)) +
          μ * torusVecL2Sq (torusVecLaplacian (errVec vLam v t)) ≤
        K * (torusVecL2Sq (errVec vLam v t) +
          (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ errVec vLam v t x k))) +
          torusVecL2Sq (errVec ELam E t)) +
        K * lam ^ 4 * (torusVecL2Sq (errVec ELam E t) +
          torusL2Sq (torusDiv (errVec ELam E t))) +
        K * (weightedNormSq lam (errTotalDensity nLam pLam n p)
          (errVec ELam E) (errVec vLam v) t) ^ 2 +
        K * lam ^ 4 := by
  have hμ := hLim.mu_pos
  obtain ⟨bg⟩ := get_localBgBounds hLim hT0 hT_lim
  let B := bg.B
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one bg.hB
  let C1 := torusL2Sq (fun _ ↦ 1)
  let K := (8 / μ) * (9 * B ^ 2 + 3 * B ^ 4 * C1 + 6 * sobolevSupConst) + 1
  have hK_pos : 0 < K := by
    have : 0 ≤ C1 := torusL2Sq_nonneg _; have := sobolevSupConst_pos
    dsimp only [K]; positivity
  refine ⟨K, hK_pos, ?_⟩
  intro lam TStar nLam pLam ΦLam pressLam ELam vLam hSol hT t ht
  have ht_min : t ∈ timeInterval (min T₀ TStar) := Icc_subset_timeInterval hT ht
  obtain ⟨ht0, _⟩ := mem_timeInterval_min_iff.1 ht_min
  have hETil_sm := (isSmoothVecOnTimeTorus_errVec hSol.smooth_ELam hLim.smooth_E).at_time ht_min
  have hvTil_sm := (isSmoothVecOnTimeTorus_errVec hSol.smooth_vLam hLim.smooth_v).at_time ht_min
  let zTil := errTotalDensity nLam pLam n p
  let ETil := errVec ELam E
  let vTil := errVec vLam v
  let piTil := errScalar pressLam press
  let dETil := torusDiv (ETil t)
  let dE := torusDiv (E t)
  let lapvTil := torusVecLaplacian (vTil t)
  have hpiTil_sm := (isSmoothOnTimeTorus_errScalar hSol.smooth_pressLam hLim.smooth_press).at_time
    ht_min
  have hE_sm := hLim.smooth_E.at_time ht0
  have hv_sm := hLim.smooth_v.at_time ht0
  have hD_sm := hLim.smooth_D
  have hlapvTil_sm := hvTil_sm.torusVecLaplacian
  have hETil_comp := (isSmoothTorusVec_iff _).1 hETil_sm
  have hE_comp := (isSmoothTorusVec_iff _).1 hE_sm
  have hvTil_comp := (isSmoothTorusVec_iff _).1 hvTil_sm
  have hv_comp := (isSmoothTorusVec_iff _).1 hv_sm
  let F : Fin 8 → UnitAddTorus (Fin 3) → Fin 3 → ℝ := fun i ↦ match i with
    | 0 => fun x k ↦ -torusAdvect (v t) (vTil t) x k
    | 1 => fun x k ↦ -torusAdvect (vTil t) (v t) x k
    | 2 => fun x k ↦ lam ^ 2 * (ETil t x k * dE x)
    | 3 => fun x k ↦ lam ^ 2 * (E t x k * dETil x)
    | 4 => fun x k ↦ lam ^ 2 * (E t x k * dE x)
    | 5 => fun x k ↦ -D x * ETil t x k
    | 6 => fun x k ↦ lam ^ 2 * (ETil t x k * dETil x)
    | 7 => fun x k ↦ -torusAdvect (vTil t) (vTil t) x k
  have hF_sm : ∀ i : Fin 8, IsSmoothTorusVec (F i) := fun i ↦ by
    fin_cases i
    · exact (hv_sm.torusAdvect hvTil_sm).neg
    · exact (hvTil_sm.torusAdvect hv_sm).neg
    · exact (isSmoothTorusVec_iff _).2 fun k ↦ ((hETil_comp k).mul hE_sm.torusDiv).smul (lam ^ 2)
    · exact (isSmoothTorusVec_iff _).2 fun k ↦ ((hE_comp k).mul hETil_sm.torusDiv).smul (lam ^ 2)
    · exact (isSmoothTorusVec_iff _).2 fun k ↦ ((hE_comp k).mul hE_sm.torusDiv).smul (lam ^ 2)
    · exact (isSmoothTorusVec_iff _).2 fun k ↦ hD_sm.neg.mul (hETil_comp k)
    · exact (isSmoothTorusVec_iff _).2 fun k ↦
        ((hETil_comp k).mul hETil_sm.torusDiv).smul (lam ^ 2)
    · exact (hvTil_sm.torusAdvect hvTil_sm).neg
  have hpress_zero : ∫ x : UnitAddTorus (Fin 3),
      vecDot (torusGrad (piTil t) x) (fun k ↦ -lapvTil x k) = 0 := by
    have heq : (fun x ↦ vecDot (torusGrad (piTil t) x) (fun k ↦ -lapvTil x k)) =
        fun x ↦ -vecDot (lapvTil x) (torusGrad (piTil t) x) := funext fun x ↦ by
      simp only [vecDot_apply, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [heq, integral_neg,
      integral_vecDot_torusGrad_laplacian_eq_zero_of_div_zero hvTil_sm hpiTil_sm
        (reduced_err_div_vel_eq hSol hLim ht_min), neg_zero]
  have hpde : ∀ x,
      vecDot (vecTimeDeriv vTil t x) (fun k ↦ -lapvTil x k) =
      -μ * vecSq (lapvTil x) - vecDot (torusGrad (piTil t) x) (fun k ↦ -lapvTil x k) +
        ∑ i : Fin 8, vecDot (F i x) (fun k ↦ -lapvTil x k) := fun x ↦ by
    simp only [Fin.sum_univ_eight, vecDot_apply, vecSq_apply, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmom := reduced_err_vel_eq hSol hLim ht_min x k
    dsimp only [F, ETil, vTil, piTil, dETil, dE, lapvTil] at hmom ⊢
    linear_combination hmom * (-torusVecLaplacian (errVec vLam v t) x k)
  have htest := eight_vec_test_bound hF_sm hlapvTil_sm.neg (ε := μ / 16) (by positivity)
  rw [torusVecL2Sq_neg] at htest
  have h16 : 16 * (μ / 16) = μ := by field_simp
  have hdiv8 : (1 : ℝ) / (2 * (μ / 16)) = 8 / μ := by field_simp; ring
  rw [h16, hdiv8] at htest
  let W := weightedNormSq lam zTil ETil vTil t
  have hW_nn : 0 ≤ W := weightedNormSq_nonneg lam zTil ETil vTil t
  have hF0 : torusVecL2Sq (F 0) ≤
      3 * B ^ 2 * ∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vTil t x k)) := by
    have heq : F 0 = fun x k ↦ -torusAdvect (v t) (vTil t) x k := rfl
    rw [heq, torusVecL2Sq_neg, torusVecL2Sq_def (torusAdvect (v t) (vTil t)), Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hdot : (fun x ↦ torusAdvect (v t) (vTil t) x k) =
        fun x ↦ vecDot (v t x) (torusGrad (fun y ↦ vTil t y k) x) :=
      funext fun x ↦ by simp only [torusAdvect_apply, vecDot_apply, torusGrad_apply]
    rw [hdot]; exact torusL2Sq_vecDot_le_sup_mul hv_sm (hvTil_comp k).torusGrad (bg.hv t ht)
  have hF1 : torusVecL2Sq (F 1) ≤ 9 * B ^ 2 * torusVecL2Sq (vTil t) := by
    have heq : F 1 = fun x k ↦ -torusAdvect (vTil t) (v t) x k := rfl
    rw [heq, torusVecL2Sq_neg, torusVecL2Sq_def]
    have hcomp : ∀ k : Fin 3,
        torusL2Sq (fun x ↦ torusAdvect (vTil t) (v t) x k) ≤ 3 * B ^ 2 * torusVecL2Sq (vTil t) :=
      fun k ↦ by
        have hdot : (fun x ↦ torusAdvect (vTil t) (v t) x k) =
            fun x ↦ vecDot (vTil t x) (torusGrad (fun y ↦ v t y k) x) :=
          funext fun x ↦ by simp only [torusAdvect_apply, vecDot_apply, torusGrad_apply]
        rw [hdot]
        exact torusL2Sq_vecDot_comm_sup_mul hvTil_sm (hv_comp k).torusGrad
          (fun x j ↦ bg.hgradv t ht x j k)
    calc ∑ k : Fin 3, torusL2Sq (fun x ↦ torusAdvect (vTil t) (v t) x k)
        ≤ ∑ _k : Fin 3, 3 * B ^ 2 * torusVecL2Sq (vTil t) := Finset.sum_le_sum fun k _ ↦ hcomp k
      _ = 9 * B ^ 2 * torusVecL2Sq (vTil t) := by simp; ring
  have hF2 : torusVecL2Sq (F 2) ≤ lam ^ 4 * B ^ 2 * torusVecL2Sq (ETil t) := by
    rw [torusVecL2Sq_def, torusVecL2Sq_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have heq : (fun x ↦ F 2 x k) = fun x ↦ lam ^ 2 * (dE x * ETil t x k) := funext fun x ↦ by
      have h1 : F 2 x k = lam ^ 2 * (ETil t x k * dE x) := rfl
      rw [h1]; ring
    rw [heq, torusL2Sq_const_mul (lam ^ 2) _, show (lam ^ 2) ^ 2 = lam ^ 4 by ring]
    have hm := torusL2Sq_mul_le_sup_mul hE_sm.torusDiv (hETil_comp k) (bg.hdE t ht)
    nlinarith [pow_nonneg hSol.lam_pos.le 4]
  have hF3 : torusVecL2Sq (F 3) ≤ 3 * lam ^ 4 * B ^ 2 * torusL2Sq dETil := by
    rw [torusVecL2Sq_def]
    have hcomp : ∀ k : Fin 3,
        torusL2Sq (fun x ↦ F 3 x k) ≤ lam ^ 4 * B ^ 2 * torusL2Sq dETil := fun k ↦ by
      have heq : (fun x ↦ F 3 x k) = fun x ↦ lam ^ 2 * (E t x k * dETil x) := rfl
      rw [heq, torusL2Sq_const_mul (lam ^ 2) _, show (lam ^ 2) ^ 2 = lam ^ 4 by ring]
      have hm := torusL2Sq_mul_le_sup_mul (hE_comp k) hETil_sm.torusDiv (fun x ↦ bg.hE t ht x k)
      nlinarith [pow_nonneg hSol.lam_pos.le 4]
    calc ∑ k : Fin 3, torusL2Sq (fun x ↦ F 3 x k)
        ≤ ∑ _k : Fin 3, lam ^ 4 * B ^ 2 * torusL2Sq dETil := Finset.sum_le_sum fun k _ ↦ hcomp k
      _ = 3 * lam ^ 4 * B ^ 2 * torusL2Sq dETil := by simp; ring
  have hF4 : torusVecL2Sq (F 4) ≤ 3 * B ^ 4 * C1 * lam ^ 4 := by
    rw [torusVecL2Sq_def]
    have hcomp : ∀ k : Fin 3, torusL2Sq (fun x ↦ F 4 x k) ≤ B ^ 4 * C1 * lam ^ 4 := fun k ↦ by
      have heq : (fun x ↦ F 4 x k) = fun x ↦ lam ^ 2 * (E t x k * dE x) := rfl
      rw [heq, torusL2Sq_const_mul (lam ^ 2) _, show (lam ^ 2) ^ 2 = lam ^ 4 by ring]
      have hpt : ∀ x, |E t x k * dE x| ≤ B ^ 2 := fun x ↦ by
        rw [abs_mul, sq]
        exact mul_le_mul (bg.hE t ht x k) (bg.hdE t ht x) (abs_nonneg _) hB_pos.le
      have hsup := torusL2Sq_le_sup_sq ((hE_comp k).mul hE_sm.torusDiv) hpt
      rw [show (B ^ 2) ^ 2 * C1 = B ^ 4 * C1 by dsimp only [C1]; ring] at hsup
      nlinarith [pow_nonneg hSol.lam_pos.le 4]
    calc ∑ k : Fin 3, torusL2Sq (fun x ↦ F 4 x k)
        ≤ ∑ _k : Fin 3, B ^ 4 * C1 * lam ^ 4 := Finset.sum_le_sum fun k _ ↦ hcomp k
      _ = 3 * B ^ 4 * C1 * lam ^ 4 := by simp; ring
  have hF5 : torusVecL2Sq (F 5) ≤ B ^ 2 * torusVecL2Sq (ETil t) := by
    rw [torusVecL2Sq_def, torusVecL2Sq_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    exact torusL2Sq_mul_le_sup_mul hD_sm.neg (hETil_comp k)
      fun x ↦ by rw [abs_neg]; exact bg.hD x
  have hF6 : torusVecL2Sq (F 6) ≤ 3 * sobolevSupConst * W ^ 2 := by
    have heq : F 6 = fun x k ↦ lam ^ 2 * (ETil t x k * dETil x) := rfl
    rw [heq, torusVecL2Sq_const_mul (lam ^ 2) _, show (lam ^ 2) ^ 2 = lam ^ 4 by ring]
    have h2 : torusL2Sq dETil ≤ 3 * torusVecH2Sq (ETil t) :=
      (torusL2Sq_div_le_three_mul_torusVecH1Sq hETil_sm).trans
        (mul_le_mul_of_nonneg_left (torusVecH1Sq_le_torusVecH2Sq (ETil t)) (by norm_num))
    have hE_W : lam ^ 2 * torusVecH2Sq (ETil t) ≤ W := lam_sq_torusVecH2Sq_E_le_weightedNormSq
    have hss := sobolevSupConst_pos.le
    have hlam2 := sq_nonneg lam
    calc lam ^ 4 * torusVecL2Sq (fun x k ↦ ETil t x k * dETil x)
        ≤ lam ^ 4 * (sobolevSupConst * torusVecH2Sq (ETil t) * torusL2Sq dETil) :=
          mul_le_mul_of_nonneg_left (sobolevSup_vec_scalar_le hETil_sm hETil_sm.torusDiv)
            (pow_nonneg hSol.lam_pos.le 4)
      _ ≤ lam ^ 4 * (sobolevSupConst * torusVecH2Sq (ETil t) * (3 * torusVecH2Sq (ETil t))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h2 (mul_nonneg hss (torusVecH2Sq_nonneg _)))
            (pow_nonneg hSol.lam_pos.le 4)
      _ = 3 * sobolevSupConst * (lam ^ 2 * torusVecH2Sq (ETil t)) *
            (lam ^ 2 * torusVecH2Sq (ETil t)) := by ring
      _ ≤ 3 * sobolevSupConst * W * W :=
          mul_le_mul (mul_le_mul_of_nonneg_left hE_W (by positivity)) hE_W
            (mul_nonneg hlam2 (torusVecH2Sq_nonneg _)) (by positivity)
      _ = 3 * sobolevSupConst * W ^ 2 := by ring
  have hF7 : torusVecL2Sq (F 7) ≤ 3 * sobolevSupConst * W ^ 2 := by
    have heq : F 7 = fun x k ↦ -torusAdvect (vTil t) (vTil t) x k := rfl
    rw [heq, torusVecL2Sq_neg]
    have hv_W : torusVecH2Sq (vTil t) ≤ W := torusVecH2Sq_v_le_weightedNormSq
    have hgv_W : ∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vTil t x k)) ≤ W :=
      (Finset.sum_le_sum fun k _ ↦
        torusVecL2Sq_le_torusVecH1Sq (torusGrad (fun x ↦ vTil t x k))).trans
        sum_torusVecH1Sq_grad_v_le_weightedNormSq
    have hss := sobolevSupConst_pos.le
    calc torusVecL2Sq (torusAdvect (vTil t) (vTil t))
        ≤ 3 * sobolevSupConst * torusVecH2Sq (vTil t) *
            ∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vTil t x k)) :=
          sobolevSup_advect_le hvTil_sm hvTil_sm
      _ ≤ 3 * sobolevSupConst * W * W :=
          mul_le_mul (mul_le_mul_of_nonneg_left hv_W (by positivity)) hgv_W
            (Finset.sum_nonneg fun _ _ ↦ torusVecL2Sq_nonneg _) (by positivity)
      _ = 3 * sobolevSupConst * W ^ 2 := by ring
  have hint_split :
      ∫ x : UnitAddTorus (Fin 3), vecDot (vecTimeDeriv vTil t x) (fun k ↦ -lapvTil x k) =
      -μ * torusVecL2Sq lapvTil +
        ∫ x, ∑ i : Fin 8, vecDot (F i x) (fun k ↦ -lapvTil x k) := by
    have hi0 := integrable_of_isSmoothTorus hlapvTil_sm.vecSq
    have hip := integrable_of_isSmoothTorus (hpiTil_sm.torusGrad.vecDot hlapvTil_sm.neg)
    have his := integrable_finsetSum Finset.univ fun i _ ↦
      integrable_of_isSmoothTorus ((hF_sm i).vecDot hlapvTil_sm.neg)
    have hfun : (fun x ↦ vecDot (vecTimeDeriv vTil t x) (fun k ↦ -lapvTil x k)) =
        fun x ↦ (-μ * vecSq (lapvTil x) - vecDot (torusGrad (piTil t) x) (fun k ↦ -lapvTil x k)) +
          ∑ i : Fin 8, vecDot (F i x) (fun k ↦ -lapvTil x k) := funext hpde
    rw [hfun]
    dsimp only [ETil, vTil, piTil, lapvTil] at hi0 hip his hpress_zero ⊢
    rw [integral_add
        (f := fun x ↦ -μ * vecSq (torusVecLaplacian (errVec vLam v t) x) -
          vecDot (torusGrad (errScalar pressLam press t) x)
            fun k ↦ -torusVecLaplacian (errVec vLam v t) x k)
        ((hi0.const_mul (-μ)).sub hip) his,
      integral_sub (f := fun x ↦ -μ * vecSq (torusVecLaplacian (errVec vLam v t) x))
        (hi0.const_mul (-μ)) hip,
      integral_const_mul, ← torusVecL2Sq_eq_integral hlapvTil_sm, hpress_zero, sub_zero]
  have hsum_F : (8 / μ) * ∑ i : Fin 8, torusVecL2Sq (F i) ≤
      K * (torusVecL2Sq (vTil t) +
          (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vTil t x k))) + torusVecL2Sq (ETil t)) +
        K * lam ^ 4 * (torusVecL2Sq (ETil t) + torusL2Sq dETil) +
        K * W ^ 2 + K * lam ^ 4 := by
    simp only [Fin.sum_univ_eight]
    have h8μ : 0 ≤ 8 / μ := by positivity
    have hB2 : 0 ≤ B ^ 2 := sq_nonneg B
    have hlam4 : 0 ≤ lam ^ 4 := pow_nonneg hSol.lam_pos.le 4
    have hC1 : 0 ≤ C1 := torusL2Sq_nonneg _
    have hss := sobolevSupConst_pos.le
    have hK_exp : K = (8 / μ) * (9 * B ^ 2 + 3 * B ^ 4 * C1 + 6 * sobolevSupConst) + 1 := rfl
    have hKa : (8 / μ) * (9 * B ^ 2) ≤ K := by
      have hle : 9 * B ^ 2 ≤ 9 * B ^ 2 + 3 * B ^ 4 * C1 + 6 * sobolevSupConst := by
        have : 0 ≤ 3 * B ^ 4 * C1 := by positivity
        linarith
      have := mul_le_mul_of_nonneg_left hle h8μ
      linarith
    have hKb : (8 / μ) * (3 * B ^ 4 * C1) ≤ K := by
      have hle : 3 * B ^ 4 * C1 ≤ 9 * B ^ 2 + 3 * B ^ 4 * C1 + 6 * sobolevSupConst := by linarith
      have := mul_le_mul_of_nonneg_left hle h8μ
      linarith
    have hKc : (8 / μ) * (6 * sobolevSupConst) ≤ K := by
      have hle : 6 * sobolevSupConst ≤ 9 * B ^ 2 + 3 * B ^ 4 * C1 + 6 * sobolevSupConst := by
        have : 0 ≤ 3 * B ^ 4 * C1 := by positivity
        linarith
      have := mul_le_mul_of_nonneg_left hle h8μ
      linarith
    have hn_v := torusVecL2Sq_nonneg (vTil t)
    have hn_gv : 0 ≤ ∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vTil t x k)) :=
      Finset.sum_nonneg fun _ _ ↦ torusVecL2Sq_nonneg _
    have hn_E := torusVecL2Sq_nonneg (ETil t); have hn_dE := torusL2Sq_nonneg dETil
    have hn_W2 : 0 ≤ W ^ 2 := sq_nonneg W
    have t1 : (8 / μ) * (3 * B ^ 2 * (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vTil t x k))) +
          9 * B ^ 2 * torusVecL2Sq (vTil t) + B ^ 2 * torusVecL2Sq (ETil t)) ≤
        K * (torusVecL2Sq (vTil t) +
          (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vTil t x k))) +
          torusVecL2Sq (ETil t)) := by
      have hsub : 3 * B ^ 2 * (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vTil t x k))) +
            9 * B ^ 2 * torusVecL2Sq (vTil t) + B ^ 2 * torusVecL2Sq (ETil t) ≤
          9 * B ^ 2 * (torusVecL2Sq (vTil t) +
            (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vTil t x k))) +
            torusVecL2Sq (ETil t)) := by
        have : 0 ≤ 6 * B ^ 2 * ∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vTil t x k)) := by
          positivity
        have : 0 ≤ 8 * B ^ 2 * torusVecL2Sq (ETil t) := by positivity
        linarith
      calc (8 / μ) * (3 * B ^ 2 * (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vTil t x k))) +
              9 * B ^ 2 * torusVecL2Sq (vTil t) + B ^ 2 * torusVecL2Sq (ETil t))
          ≤ (8 / μ) * (9 * B ^ 2 * (torusVecL2Sq (vTil t) +
              (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vTil t x k))) +
              torusVecL2Sq (ETil t))) := mul_le_mul_of_nonneg_left hsub h8μ
        _ = ((8 / μ) * (9 * B ^ 2)) * (torusVecL2Sq (vTil t) +
              (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vTil t x k))) +
              torusVecL2Sq (ETil t)) := by ring
        _ ≤ K * (torusVecL2Sq (vTil t) +
              (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vTil t x k))) +
              torusVecL2Sq (ETil t)) := mul_le_mul_of_nonneg_right hKa (by linarith)
    have t2 : (8 / μ) * (lam ^ 4 * B ^ 2 * torusVecL2Sq (ETil t) +
          3 * lam ^ 4 * B ^ 2 * torusL2Sq dETil) ≤
        K * lam ^ 4 * (torusVecL2Sq (ETil t) + torusL2Sq dETil) := by
      have hsub : lam ^ 4 * B ^ 2 * torusVecL2Sq (ETil t) +
            3 * lam ^ 4 * B ^ 2 * torusL2Sq dETil ≤
          9 * B ^ 2 * (lam ^ 4 * (torusVecL2Sq (ETil t) + torusL2Sq dETil)) := by
        have : 0 ≤ 8 * B ^ 2 * lam ^ 4 * torusVecL2Sq (ETil t) := by positivity
        have : 0 ≤ 6 * B ^ 2 * lam ^ 4 * torusL2Sq dETil := by positivity
        linarith
      calc (8 / μ) * (lam ^ 4 * B ^ 2 * torusVecL2Sq (ETil t) +
              3 * lam ^ 4 * B ^ 2 * torusL2Sq dETil)
          ≤ (8 / μ) * (9 * B ^ 2 * (lam ^ 4 * (torusVecL2Sq (ETil t) + torusL2Sq dETil))) :=
            mul_le_mul_of_nonneg_left hsub h8μ
        _ = ((8 / μ) * (9 * B ^ 2)) * (lam ^ 4 * (torusVecL2Sq (ETil t) + torusL2Sq dETil)) := by
            ring
        _ ≤ K * (lam ^ 4 * (torusVecL2Sq (ETil t) + torusL2Sq dETil)) :=
            mul_le_mul_of_nonneg_right hKa (by positivity)
        _ = K * lam ^ 4 * (torusVecL2Sq (ETil t) + torusL2Sq dETil) := by ring
    have t3 : (8 / μ) * (3 * B ^ 4 * C1 * lam ^ 4) ≤ K * lam ^ 4 := by
      have heq : (8 / μ) * (3 * B ^ 4 * C1 * lam ^ 4) = ((8 / μ) * (3 * B ^ 4 * C1)) * lam ^ 4 := by
        ring
      rw [heq]; exact mul_le_mul_of_nonneg_right hKb hlam4
    have t4 : (8 / μ) * (3 * sobolevSupConst * W ^ 2 + 3 * sobolevSupConst * W ^ 2) ≤
        K * W ^ 2 := by
      have heq : (8 / μ) * (3 * sobolevSupConst * W ^ 2 + 3 * sobolevSupConst * W ^ 2) =
          ((8 / μ) * (6 * sobolevSupConst)) * W ^ 2 := by ring
      rw [heq]; exact mul_le_mul_of_nonneg_right hKc hn_W2
    have hsum_raw :
        torusVecL2Sq (F 0) + torusVecL2Sq (F 1) + torusVecL2Sq (F 2) + torusVecL2Sq (F 3) +
          torusVecL2Sq (F 4) + torusVecL2Sq (F 5) + torusVecL2Sq (F 6) + torusVecL2Sq (F 7) ≤
        (3 * B ^ 2 * (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vTil t x k))) +
          9 * B ^ 2 * torusVecL2Sq (vTil t) + B ^ 2 * torusVecL2Sq (ETil t)) +
        (lam ^ 4 * B ^ 2 * torusVecL2Sq (ETil t) + 3 * lam ^ 4 * B ^ 2 * torusL2Sq dETil) +
        (3 * B ^ 4 * C1 * lam ^ 4) +
        (3 * sobolevSupConst * W ^ 2 + 3 * sobolevSupConst * W ^ 2) := by
      linarith [hF0, hF1, hF2, hF3, hF4, hF5, hF6, hF7]
    have hmul := mul_le_mul_of_nonneg_left hsum_raw h8μ
    linarith [hmul, t1, t2, t3, t4]
  change (2 * ∫ x, vecDot (vecTimeDeriv vTil t x) (fun k ↦ -lapvTil x k)) +
      μ * torusVecL2Sq lapvTil ≤ _
  linarith [hint_split, htest, hsum_F]

end HighOrderDifferentialInequalities

/-! ### 2. Combined High-Order Spatial Derivative Bound (Lemma 2.5) -/

section Lemma25

private lemma combine_high_order_algebra {μ κ₀ K1 K2 K3 : ℝ}
    (hμ : 0 < μ) (hκ₀ : 0 < κ₀) (hK1 : 0 < K1) (hK2 : 0 < K2) (hK3 : 0 < K3) :
    ∃ K > 0, ∃ lam₀ > 0, ∀ {lam dz dE dv lapz lapv divE gradDivE z gradz gradzt
      v gradv gradvt E divEt W : ℝ},
      0 < lam → lam ≤ lam₀ →
      0 ≤ lapz → 0 ≤ lapv → 0 ≤ divE → 0 ≤ gradDivE →
      0 ≤ z → 0 ≤ gradz → 0 ≤ gradzt → 0 ≤ v → 0 ≤ gradv → 0 ≤ gradvt →
      0 ≤ E → 0 ≤ divEt → 0 ≤ W →
      dz + lapz ≤ K1 * (E + divE) + K1 * lam ^ 4 * (E + divE + gradDivE) +
        K1 * (gradz + v) + K1 * W ^ 2 + K1 * lam ^ 4 →
      lam ^ 2 * dE + 2 * lam ^ 2 * gradDivE + κ₀ * divE ≤
        K2 * (z + gradz + E + v) + K2 * lam ^ 4 * (v + gradDivE) +
        K2 * (1 + lam ^ 2) * W ^ 2 + K2 * lam ^ 4 →
      dv + μ * lapv ≤ K3 * (v + gradv + E) + K3 * lam ^ 4 * (E + divE) +
        K3 * W ^ 2 + K3 * lam ^ 4 →
      -dz ≤ gradz + gradzt →
      -dE ≤ divE + divEt →
      -dv ≤ gradv + gradvt →
      lapz + lapv + divE + lam ^ 2 * gradDivE ≤
        K * (z + gradz + gradzt + v + gradv + gradvt + E) +
        K * lam ^ 2 * divEt + K * W ^ 2 + K * lam ^ 4 := by
  let Kb := max K1 (max K2 K3)
  have hKb_pos : 0 < Kb := lt_of_lt_of_le hK1 (le_max_left _ _)
  have hK1_le : K1 ≤ Kb := le_max_left _ _
  have hK2_le : K2 ≤ Kb := (le_max_left _ _).trans (le_max_right _ _)
  have hK3_le : K3 ≤ Kb := (le_max_right _ _).trans (le_max_right _ _)
  let δ5 : ℝ := min 1 (κ₀ / (6 * Kb))
  let δ6 : ℝ := min 1 (κ₀ / (6 * Kb))
  have hδ5_pos : 0 < δ5 := by positivity
  have hδ6_pos : 0 < δ6 := by positivity
  have hδ5_le1 : δ5 ≤ 1 := min_le_left _ _
  have hδ6_le1 : δ6 ≤ 1 := min_le_left _ _
  let lam₀ : ℝ := min (min 1 (1 / Real.sqrt (2 * Kb))) (Real.sqrt (κ₀ / 4))
  have hlam₀_pos : 0 < lam₀ := by positivity
  let clhs : ℝ := min (min δ5 (δ6 * μ)) (min (κ₀ / 4) 1)
  have hclhs_pos : 0 < clhs := by positivity
  let K : ℝ := (5 * Kb + 2) / clhs + 1
  refine ⟨K, by positivity, lam₀, hlam₀_pos, fun {lam dz dE dv lapz lapv divE gradDivE z gradz
      gradzt v gradv gradvt E divEt W} hlam hlam_le hlapz hlapv hdivE hgradDivE hz hgradz
      hgradzt hv hgradv hgradvt hE hdivEt hW h1 h2 h3 hdtz hdtE hdtv ↦ ?_⟩
  have hlam1 : lam ≤ 1 := hlam_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hl2_1 : lam ^ 2 ≤ 1 := by nlinarith
  have hl4_1 : lam ^ 4 ≤ 1 := by
    have hsq : lam ^ 4 = (lam ^ 2) ^ 2 := by ring
    nlinarith [sq_nonneg lam]
  have hl2_kb : lam ^ 2 ≤ 1 / (2 * Kb) := by
    have hrt := hlam_le.trans ((min_le_left _ _).trans (min_le_right _ _))
    calc lam ^ 2 ≤ (1 / Real.sqrt (2 * Kb)) ^ 2 := pow_le_pow_left₀ hlam.le hrt 2
      _ = 1 / (2 * Kb) := by rw [one_div_pow, Real.sq_sqrt (by positivity)]
  have hl2_κ : lam ^ 2 ≤ κ₀ / 4 := by
    calc lam ^ 2 ≤ (Real.sqrt (κ₀ / 4)) ^ 2 :=
          pow_le_pow_left₀ hlam.le (hlam_le.trans (min_le_right _ _)) 2
      _ = κ₀ / 4 := Real.sq_sqrt (by positivity)
  have hδ5_K1 : δ5 * K1 ≤ κ₀ / 6 := by
    calc δ5 * K1 ≤ (κ₀ / (6 * Kb)) * Kb :=
          mul_le_mul (min_le_right _ _) hK1_le hK1.le (by positivity)
      _ = κ₀ / 6 := by field_simp
  have hδ6_K3 : δ6 * K3 ≤ κ₀ / 6 := by
    calc δ6 * K3 ≤ (κ₀ / (6 * Kb)) * Kb :=
          mul_le_mul (min_le_right _ _) hK3_le hK3.le (by positivity)
      _ = κ₀ / 6 := by field_simp
  have hKb_l2 : 2 * Kb * lam ^ 2 ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left hl2_kb (show (0 : ℝ) ≤ 2 * Kb by positivity)
    have hdiv : 2 * Kb * (1 / (2 * Kb)) = 1 := by field_simp
    linarith
  have h12_sum : δ5 * K1 + K2 ≤ 2 * Kb := by
    have : δ5 * K1 ≤ 1 * Kb := mul_le_mul hδ5_le1 hK1_le hK1.le zero_le_one
    linarith
  have h12_l2 : (δ5 * K1 + K2) * lam ^ 2 ≤ 1 := by
    calc (δ5 * K1 + K2) * lam ^ 2 ≤ (2 * Kb) * lam ^ 2 :=
          mul_le_mul_of_nonneg_right h12_sum (sq_nonneg lam)
      _ ≤ 1 := hKb_l2
  have hl4_nn : 0 ≤ lam ^ 4 := pow_nonneg hlam.le 4
  have hW2 : 0 ≤ W ^ 2 := sq_nonneg W
  have hδ5_K1_l4 : δ5 * K1 * lam ^ 4 ≤ δ5 * K1 := by
    calc δ5 * K1 * lam ^ 4 = (δ5 * K1) * lam ^ 4 := by ring
      _ ≤ (δ5 * K1) * 1 := mul_le_mul_of_nonneg_left hl4_1 (by positivity)
      _ = δ5 * K1 := mul_one _
  have hδ6_K3_l4 : K3 * lam ^ 4 * δ6 ≤ δ6 * K3 := by
    calc K3 * lam ^ 4 * δ6 = (δ6 * K3) * lam ^ 4 := by ring
      _ ≤ (δ6 * K3) * 1 := mul_le_mul_of_nonneg_left hl4_1 (by positivity)
      _ = δ6 * K3 := mul_one _
  have hcomb :
      δ5 * lapz + (δ6 * μ) * lapv + (κ₀ / 4) * divE + lam ^ 2 * gradDivE ≤
      (5 * Kb + 1) * (z + gradz + gradzt + v + gradv + gradvt + E) +
        lam ^ 2 * divEt + (4 * Kb) * W ^ 2 + (3 * Kb) * lam ^ 4 := by
    have hz_m := mul_le_mul_of_nonneg_left h1 hδ5_pos.le
    have hv_m := mul_le_mul_of_nonneg_left h3 hδ6_pos.le
    have hdtz_m := mul_le_mul_of_nonneg_left hdtz hδ5_pos.le
    have hdtE_m := mul_le_mul_of_nonneg_left hdtE (sq_nonneg lam)
    have hdtv_m := mul_le_mul_of_nonneg_left hdtv hδ6_pos.le
    have ha1 : (δ5 * K1 + δ5 * K1 * lam ^ 4 + K3 * lam ^ 4 * δ6 + lam ^ 2) * divE ≤
        (3 * κ₀ / 4) * divE := mul_le_mul_of_nonneg_right (by linarith) hdivE
    have ha2 : (δ5 * K1 * lam ^ 4 + K2 * lam ^ 4) * gradDivE ≤ lam ^ 2 * gradDivE := by
      refine mul_le_mul_of_nonneg_right ?_ hgradDivE
      calc δ5 * K1 * lam ^ 4 + K2 * lam ^ 4 = ((δ5 * K1 + K2) * lam ^ 2) * lam ^ 2 := by ring
        _ ≤ 1 * lam ^ 2 := mul_le_mul_of_nonneg_right h12_l2 (sq_nonneg lam)
        _ = lam ^ 2 := one_mul _
    have hK2_l4 : K2 * lam ^ 4 ≤ Kb := by
      calc K2 * lam ^ 4 ≤ K2 * 1 := mul_le_mul_of_nonneg_left hl4_1 hK2.le
        _ ≤ Kb := by linarith
    have hK3_l4 : K3 * lam ^ 4 ≤ Kb := by
      calc K3 * lam ^ 4 ≤ K3 * 1 := mul_le_mul_of_nonneg_left hl4_1 hK3.le
        _ ≤ Kb := by linarith
    have hδ5_K1_le : δ5 * K1 ≤ Kb := by
      calc δ5 * K1 ≤ 1 * Kb := mul_le_mul hδ5_le1 hK1_le hK1.le zero_le_one
        _ = Kb := one_mul _
    have hδ6_K3_le : δ6 * K3 ≤ Kb := by
      calc δ6 * K3 ≤ 1 * Kb := mul_le_mul hδ6_le1 hK3_le hK3.le zero_le_one
        _ = Kb := one_mul _
    have hc_lin :
        (δ5 * K1 + δ5 * K1 * lam ^ 4 + K2 + δ6 * K3 + δ6 * K3 * lam ^ 4) * E +
        K2 * z +
        (δ5 * K1 + K2 + δ5) * gradz +
        δ5 * gradzt +
        (δ5 * K1 + K2 + K2 * lam ^ 4 + δ6 * K3) * v +
        (δ6 * K3 + δ6) * gradv +
        δ6 * gradvt ≤
        (5 * Kb + 1) * (z + gradz + gradzt + v + gradv + gradvt + E) := by
      have cE := mul_le_mul_of_nonneg_right
        (show δ5 * K1 + δ5 * K1 * lam ^ 4 + K2 + δ6 * K3 + δ6 * K3 * lam ^ 4 ≤
          5 * Kb + 1 by linarith) hE
      have cz := mul_le_mul_of_nonneg_right (show K2 ≤ 5 * Kb + 1 by linarith) hz
      have cgz := mul_le_mul_of_nonneg_right
        (show δ5 * K1 + K2 + δ5 ≤ 5 * Kb + 1 by linarith) hgradz
      have cgzt := mul_le_mul_of_nonneg_right (show δ5 ≤ 5 * Kb + 1 by linarith) hgradzt
      have cv := mul_le_mul_of_nonneg_right (show δ5 * K1 + K2 + K2 * lam ^ 4 + δ6 * K3 ≤
        5 * Kb + 1 by linarith) hv
      have cgv := mul_le_mul_of_nonneg_right (show δ6 * K3 + δ6 ≤ 5 * Kb + 1 by linarith) hgradv
      have cgvt := mul_le_mul_of_nonneg_right (show δ6 ≤ 5 * Kb + 1 by linarith) hgradvt
      linarith
    have hc_W : (δ5 * K1 + K2 * (1 + lam ^ 2) + δ6 * K3) * W ^ 2 ≤ (4 * Kb) * W ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left hl2_1 hK2.le]) hW2
    have hc_l4 : (δ5 * K1 + K2 + δ6 * K3) * lam ^ 4 ≤ (3 * Kb) * lam ^ 4 :=
      mul_le_mul_of_nonneg_right (by linarith) hl4_nn
    have hid :
        δ5 * (K1 * (E + divE) + K1 * lam ^ 4 * (E + divE + gradDivE) +
          K1 * (gradz + v) + K1 * W ^ 2 + K1 * lam ^ 4) +
        (K2 * (z + gradz + E + v) + K2 * lam ^ 4 * (v + gradDivE) +
          K2 * (1 + lam ^ 2) * W ^ 2 + K2 * lam ^ 4) +
        δ6 * (K3 * (v + gradv + E) + K3 * lam ^ 4 * (E + divE) + K3 * W ^ 2 + K3 * lam ^ 4) +
        δ5 * (gradz + gradzt) + δ6 * (gradv + gradvt) =
        ((δ5 * K1 + δ5 * K1 * lam ^ 4 + K2 + δ6 * K3 + δ6 * K3 * lam ^ 4) * E + K2 * z +
          (δ5 * K1 + K2 + δ5) * gradz + δ5 * gradzt +
          (δ5 * K1 + K2 + K2 * lam ^ 4 + δ6 * K3) * v + (δ6 * K3 + δ6) * gradv + δ6 * gradvt) +
        (δ5 * K1 + δ5 * K1 * lam ^ 4 + K3 * lam ^ 4 * δ6) * divE +
        (δ5 * K1 * lam ^ 4 + K2 * lam ^ 4) * gradDivE +
        (δ5 * K1 + K2 * (1 + lam ^ 2) + δ6 * K3) * W ^ 2 +
        (δ5 * K1 + K2 + δ6 * K3) * lam ^ 4 := by ring
    linarith
  have hlow : clhs * (lapz + lapv + divE + lam ^ 2 * gradDivE) ≤
      δ5 * lapz + (δ6 * μ) * lapv + (κ₀ / 4) * divE + lam ^ 2 * gradDivE := by
    have h1_c : clhs ≤ δ5 :=
      (min_le_left (min δ5 (δ6 * μ)) (min (κ₀ / 4) 1)).trans (min_le_left δ5 (δ6 * μ))
    have h2_c : clhs ≤ δ6 * μ :=
      (min_le_left (min δ5 (δ6 * μ)) (min (κ₀ / 4) 1)).trans (min_le_right δ5 (δ6 * μ))
    have h3_c : clhs ≤ κ₀ / 4 :=
      (min_le_right (min δ5 (δ6 * μ)) (min (κ₀ / 4) 1)).trans (min_le_left (κ₀ / 4) 1)
    have h4_c : clhs ≤ 1 :=
      (min_le_right (min δ5 (δ6 * μ)) (min (κ₀ / 4) 1)).trans (min_le_right (κ₀ / 4) 1)
    have c1 := mul_le_mul_of_nonneg_right h1_c hlapz
    have c2 := mul_le_mul_of_nonneg_right h2_c hlapv
    have c3 := mul_le_mul_of_nonneg_right h3_c hdivE
    have c4 := mul_le_mul_of_nonneg_right h4_c (mul_nonneg (sq_nonneg lam) hgradDivE)
    linarith
  have hdiv := (le_div_iff₀' hclhs_pos).2 (hlow.trans hcomb)
  have hK_a : (5 * Kb + 1) / clhs ≤ K := by
    dsimp only [K]; linarith [div_le_div_of_nonneg_right (show 5 * Kb + 1 ≤ 5 * Kb + 2 by linarith)
      hclhs_pos.le]
  have hK_b : 1 / clhs ≤ K := by
    dsimp only [K]; linarith [div_le_div_of_nonneg_right (show (1 : ℝ) ≤ 5 * Kb + 2 by linarith)
      hclhs_pos.le]
  have hK_c : (4 * Kb) / clhs ≤ K := by
    dsimp only [K]; linarith [div_le_div_of_nonneg_right (show 4 * Kb ≤ 5 * Kb + 2 by linarith)
      hclhs_pos.le]
  have hK_d : (3 * Kb) / clhs ≤ K := by
    dsimp only [K]; linarith [div_le_div_of_nonneg_right (show 3 * Kb ≤ 5 * Kb + 2 by linarith)
      hclhs_pos.le]
  have hdiv_exp :
      ((5 * Kb + 1) * (z + gradz + gradzt + v + gradv + gradvt + E) +
        lam ^ 2 * divEt + (4 * Kb) * W ^ 2 + (3 * Kb) * lam ^ 4) / clhs =
      ((5 * Kb + 1) / clhs) * (z + gradz + gradzt + v + gradv + gradvt + E) +
        (1 / clhs) * (lam ^ 2 * divEt) + ((4 * Kb) / clhs) * W ^ 2 +
        ((3 * Kb) / clhs) * lam ^ 4 := by ring
  rw [hdiv_exp] at hdiv
  have s1 := mul_le_mul_of_nonneg_right hK_a (show 0 ≤ z + gradz + gradzt + v + gradv + gradvt + E
    by linarith)
  have s2 := mul_le_mul_of_nonneg_right hK_b (mul_nonneg (sq_nonneg lam) hdivEt)
  have s3 := mul_le_mul_of_nonneg_right hK_c hW2
  have s4 := mul_le_mul_of_nonneg_right hK_d hl4_nn
  have hassoc : K * lam ^ 2 * divEt = K * (lam ^ 2 * divEt) := by ring
  linarith

/-- Uniform-in-`λ` high-order spatial derivative bound controlling
`‖Δ z̃^λ(t)‖²_{L²} + ‖Δ ṽ^λ(t)‖²_{L²} + ‖div Ẽ^λ(t)‖²_{L²} + λ² ‖∇ div Ẽ^λ(t)‖²_{L²}`
for `0 < λ ≤ λ₀` and `t ∈ [0, T]`. -/
theorem lemma_2_5_high_order_spatial
    {μ κ₀ : ℝ} {D : UnitAddTorus (Fin 3) → ℝ} {T₀ : WithTop ℝ}
    {n p Φ press : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    (hκ₀ : ∀ s ∈ timeInterval T₀, ∀ x, κ₀ ≤ n s x + p s x)
    (hκ₀_pos : 0 < κ₀)
    {T : ℝ} (hT0 : 0 ≤ T) (hT_lim : (T : WithTop ℝ) < T₀) :
    ∃ K > 0, ∃ lam₀ > 0, ∀ {lam : ℝ}, 0 < lam → lam ≤ lam₀ →
      ∀ {TStar : WithTop ℝ}
        {nLam pLam ΦLam pressLam : ℝ → UnitAddTorus (Fin 3) → ℝ}
        {ELam vLam : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ},
        IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam →
        (T : WithTop ℝ) < min T₀ TStar →
        ∀ t ∈ Set.Icc 0 T,
          torusL2Sq (torusLaplacian (errTotalDensity nLam pLam n p t)) +
            torusVecL2Sq (torusVecLaplacian (errVec vLam v t)) +
            torusL2Sq (torusDiv (errVec ELam E t)) +
            lam ^ 2 * torusVecL2Sq (torusGrad (torusDiv (errVec ELam E t))) ≤
          K * (torusL2Sq (errTotalDensity nLam pLam n p t) +
            torusVecL2Sq (torusGrad (errTotalDensity nLam pLam n p t)) +
            torusVecL2Sq (torusGrad (timeDeriv (errTotalDensity nLam pLam n p) t)) +
            torusVecL2Sq (errVec vLam v t) +
            (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ errVec vLam v t x k))) +
            (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv (errVec vLam v) t x k))) +
            torusVecL2Sq (errVec ELam E t)) +
          K * lam ^ 2 * torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t)) +
          K * (weightedNormSq lam (errTotalDensity nLam pLam n p)
            (errVec ELam E) (errVec vLam v) t) ^ 2 +
          K * lam ^ 4 := by
  obtain ⟨K1, hK1, hbd_z⟩ := err_z_laplacian_deriv_le hLim hT0 hT_lim
  obtain ⟨K2, hK2, hbd_E⟩ := err_div_electric_deriv_le hLim hκ₀ hκ₀_pos hT0 hT_lim
  obtain ⟨K3, hK3, hbd_v⟩ := err_vel_laplacian_deriv_le hLim hT0 hT_lim
  obtain ⟨K, hK, lam₀, hlam₀, halg⟩ :=
    combine_high_order_algebra hLim.mu_pos hκ₀_pos hK1 hK2 hK3
  refine ⟨K, hK, lam₀, hlam₀, fun {lam} hlam hlam_le {TStar nLam pLam ΦLam pressLam ELam vLam}
      hSol hT t ht ↦ ?_⟩
  have ht_min : t ∈ timeInterval (min T₀ TStar) := Icc_subset_timeInterval hT ht
  have hzTil_sm := isSmoothOnTimeTorus_errTotalDensity hSol.smooth_nLam hSol.smooth_pLam
    hLim.smooth_n hLim.smooth_p
  have hETil_sm := isSmoothVecOnTimeTorus_errVec hSol.smooth_ELam hLim.smooth_E
  have hvTil_sm := isSmoothVecOnTimeTorus_errVec hSol.smooth_vLam hLim.smooth_v
  exact halg hlam hlam_le
    (torusL2Sq_nonneg _) (torusVecL2Sq_nonneg _) (torusL2Sq_nonneg _) (torusVecL2Sq_nonneg _)
    (torusL2Sq_nonneg _) (torusVecL2Sq_nonneg _) (torusVecL2Sq_nonneg _) (torusVecL2Sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ torusVecL2Sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ torusVecL2Sq_nonneg _)
    (torusVecL2Sq_nonneg _) (torusL2Sq_nonneg _) (weightedNormSq_nonneg _ _ _ _ _)
    (hbd_z hSol hT t ht) (hbd_E hSol hT t ht) (hbd_v hSol hT t ht)
    (neg_grad_l2Sq_deriv_le hzTil_sm ht_min)
    (neg_div_l2Sq_deriv_le hETil_sm ht_min)
    (neg_vecGrad_l2Sq_deriv_le hvTil_sm ht_min)

end Lemma25

end Papers.arxiv_0905_2893
