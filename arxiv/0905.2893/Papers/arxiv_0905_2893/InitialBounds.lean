module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fucai Li, "Quasineutral limit of the electro-diffusion model arising in Electrohydrodynamics",
arXiv:0905.2893 (v1), https://arxiv.org/abs/0905.2893v1 (J. Differential Equations 246 (2009),
3620-3641). Original paper copyright (c) 2009 Fucai Li, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_0905_2893.WeightedEnergy

/-!
# Uniform Initial-Data Bounds and Lyapunov/Dissipation Domination Helpers

This module provides a `λ`-independent explicit initial-data constant `initLyapunovConst`
together with uniform `O(λ²)` initial bounds `uniform_initial_lyapunov_bounds` for well-prepared
initial data (eqs. (1.14), (3.10)), as well as Lyapunov and dissipation domination
helpers used in Section 3 (eq. (3.8)) of `arXiv:0905.2893v1`.

## Main declarations

* `Papers.arxiv_0905_2893.initLyapunovConst`:
  explicit `λ`-independent constant `C₀(E, v) ≥ 0` controlling `\bar{Γ}^λ(0)` and `Γ^λ(0)`.
* `Papers.arxiv_0905_2893.uniform_initial_lyapunov_bounds`:
  `initReducedFunctional ≤ initLyapunovConst E v * λ²` and `Γ^λ(0) ≤ initLyapunovConst E v * λ²`
  for all `0 < λ ≤ 1`.
* `Papers.arxiv_0905_2893.dissipation_high_order_vt_bound`:
  control of `‖∂_t ṽ^λ(t)‖²_{H²}` by `2 * Γ^λ(t) + 2 * G^λ(t)`.

## Source correspondence

* `main.tex` (`arXiv:0905.2893v1`):
  * Eqs. (3.9), (3.10):
    `Papers.arxiv_0905_2893.initLyapunovConst`,
    `Papers.arxiv_0905_2893.uniform_initial_lyapunov_bounds`
  * Eqs. (3.3), (3.4), (3.8):
    `Papers.arxiv_0905_2893.dissipation_high_order_vt_bound`,
    `Papers.arxiv_0905_2893.lyapunov_from_components_le`,
    `Papers.arxiv_0905_2893.dissipation_from_components_le`

-/

public section

noncomputable section

open Filter MeasureTheory Set Topology TauCeti.UnitAddTorus
open scoped ContDiff Real

namespace Papers.arxiv_0905_2893

/-! ### 1. Explicit `λ`-Independent Initial Bound for Well-Prepared Initial Data -/

section UniformInitialBounds

/-- Explicit `λ`-independent constant `C₀(E, v) ≥ 0` depending only on the limiting fields
`(E, v)` at `t = 0` such that `\bar{Γ}^λ(0) ≤ C₀ λ²` and `Γ^λ(0) ≤ C₀ λ²` for all
`λ ∈ (0, 1]`. -/
def initLyapunovConst (E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ) : ℝ :=
  5 * torusH2Sq (torusDiv (E 0)) +
    2 * torusH1Sq (fun x ↦ torusLaplacian (torusDiv (E 0)) x -
      torusDiv (fun y j ↦ E 0 y j * torusDiv (E 0) y) x -
      torusDiv (fun y j ↦ torusDiv (E 0) y * v 0 y j) x) +
    (1 / (2 * Real.pi) ^ 2 + 1) * torusL2Sq (fun x ↦ -(timeDeriv (fun s ↦ torusDiv (E s)) 0 x -
      torusLaplacian (torusDiv (E 0)) x +
      torusDiv (fun y j ↦ torusDiv (E 0) y * E 0 y j) x +
      torusDiv (fun y j ↦ v 0 y j * torusDiv (E 0) y) x)) +
    (torusVecL2Sq (fun x k ↦ E 0 x k * torusDiv (E 0) x) +
      ∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ E 0 x k * torusDiv (E 0) x)))

theorem initLyapunovConst_def (E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ) :
    initLyapunovConst E v =
      5 * torusH2Sq (torusDiv (E 0)) +
        2 * torusH1Sq (fun x ↦ torusLaplacian (torusDiv (E 0)) x -
          torusDiv (fun y j ↦ E 0 y j * torusDiv (E 0) y) x -
          torusDiv (fun y j ↦ torusDiv (E 0) y * v 0 y j) x) +
        (1 / (2 * Real.pi) ^ 2 + 1) *
          torusL2Sq (fun x ↦ -(timeDeriv (fun s ↦ torusDiv (E s)) 0 x -
            torusLaplacian (torusDiv (E 0)) x +
            torusDiv (fun y j ↦ torusDiv (E 0) y * E 0 y j) x +
            torusDiv (fun y j ↦ v 0 y j * torusDiv (E 0) y) x)) +
        (torusVecL2Sq (fun x k ↦ E 0 x k * torusDiv (E 0) x) +
          ∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ E 0 x k * torusDiv (E 0) x))) := by
  rfl

/-- Nonnegativity of `initLyapunovConst E v`. -/
theorem initLyapunovConst_nonneg (E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ) :
    0 ≤ initLyapunovConst E v := by
  rw [initLyapunovConst_def]
  have h1 := torusH2Sq_nonneg (torusDiv (E 0))
  have h2 := torusH1Sq_nonneg (fun x ↦ torusLaplacian (torusDiv (E 0)) x -
    torusDiv (fun y j ↦ E 0 y j * torusDiv (E 0) y) x -
    torusDiv (fun y j ↦ torusDiv (E 0) y * v 0 y j) x)
  have h3 := torusL2Sq_nonneg (fun x ↦ -(timeDeriv (fun s ↦ torusDiv (E s)) 0 x -
    torusLaplacian (torusDiv (E 0)) x +
    torusDiv (fun y j ↦ torusDiv (E 0) y * E 0 y j) x +
    torusDiv (fun y j ↦ v 0 y j * torusDiv (E 0) y) x))
  have h4 := torusVecL2Sq_nonneg (fun x k ↦ E 0 x k * torusDiv (E 0) x)
  have h5 : 0 ≤ ∑ k : Fin 3,
      torusVecL2Sq (torusGrad (fun x ↦ E 0 x k * torusDiv (E 0) x)) :=
    Finset.sum_nonneg fun _ _ ↦ torusVecL2Sq_nonneg _
  have hpi : 0 ≤ 1 / (2 * Real.pi) ^ 2 + 1 := by positivity
  nlinarith

private lemma uniform_init_z_and_grad_l2
    {lam μ : ℝ} {D : UnitAddTorus (Fin 3) → ℝ} {T₀ TStar : WithTop ℝ}
    {nLam pLam ΦLam pressLam n p Φ press : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {ELam vLam E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hSol : IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam)
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    (hWP : IsWellPreparedInitialData lam D (n 0) (p 0) (v 0) (nLam 0) (pLam 0) (vLam 0) (E 0)) :
    torusL2Sq (errTotalDensity nLam pLam n p 0) +
      torusVecL2Sq (torusGrad (errTotalDensity nLam pLam n p 0)) +
      torusL2Sq (torusLaplacian (errTotalDensity nLam pLam n p 0)) ≤
      5 * lam ^ 4 * torusH2Sq (torusDiv (E 0)) := by
  have h0_min : (0 : ℝ) ∈ timeInterval (min T₀ TStar) :=
    zero_mem_timeInterval (lt_min hLim.T₀_pos hSol.TStar_pos)
  obtain ⟨ht0, _⟩ := mem_timeInterval_min_iff.1 h0_min
  have hwp := (isWellPreparedInitialData_iff _ _ _ _ _ _ _ _ _).1 hWP
  have hdivE0_sm := (hLim.smooth_E.at_time ht0).torusDiv
  have hz0_eq : errTotalDensity nLam pLam n p 0 = fun x ↦ lam ^ 2 * torusDiv (E 0) x := by
    funext x
    rw [errTotalDensity_apply, errScalar_apply, errScalar_apply, hwp.2.2.1 x, hwp.2.2.2.1 x]
    ring
  have hz0_grad : torusGrad (errTotalDensity nLam pLam n p 0) =
      fun x j ↦ lam ^ 2 * torusGrad (torusDiv (E 0)) x j := by
    funext x j; rw [hz0_eq, torusGrad_const_mul hdivE0_sm (lam ^ 2) x j]
  have hz0_lap : torusLaplacian (errTotalDensity nLam pLam n p 0) =
      fun x ↦ lam ^ 2 * torusLaplacian (torusDiv (E 0)) x := by
    funext x; rw [hz0_eq, torusLaplacian_const_mul hdivE0_sm (lam ^ 2) x]
  have hpow : (lam ^ 2) ^ 2 = lam ^ 4 := by ring
  have hlam4 : 0 ≤ lam ^ 4 := pow_nonneg hSol.lam_pos.le 4
  have h1 : torusL2Sq (errTotalDensity nLam pLam n p 0) ≤ lam ^ 4 * torusH2Sq (torusDiv (E 0)) := by
    rw [hz0_eq, torusL2Sq_const_mul, hpow]
    exact mul_le_mul_of_nonneg_left
      ((torusL2Sq_le_torusH1Sq _).trans (torusH1Sq_le_torusH2Sq _)) hlam4
  have h2 : torusVecL2Sq (torusGrad (errTotalDensity nLam pLam n p 0)) ≤
      lam ^ 4 * torusH2Sq (torusDiv (E 0)) := by
    rw [hz0_grad, torusVecL2Sq_const_mul, hpow]
    exact mul_le_mul_of_nonneg_left
      ((torusVecL2Sq_grad_le_torusH1Sq _).trans (torusH1Sq_le_torusH2Sq _)) hlam4
  have h3 : torusL2Sq (torusLaplacian (errTotalDensity nLam pLam n p 0)) ≤
      3 * lam ^ 4 * torusH2Sq (torusDiv (E 0)) := by
    rw [hz0_lap, torusL2Sq_const_mul, hpow]
    have hl := torusL2Sq_laplacian_le_three_mul_torusH2Sq hdivE0_sm
    nlinarith [mul_le_mul_of_nonneg_left hl hlam4]
  linarith

private lemma uniform_init_vt_l2_and_grad
    {lam μ : ℝ} {D : UnitAddTorus (Fin 3) → ℝ} {T₀ TStar : WithTop ℝ}
    {nLam pLam ΦLam pressLam n p Φ press : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {ELam vLam E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hSol : IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam)
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    (hWP : IsWellPreparedInitialData lam D (n 0) (p 0) (v 0) (nLam 0) (pLam 0) (vLam 0) (E 0)) :
    torusVecL2Sq (vecTimeDeriv (errVec vLam v) 0) +
      (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv (errVec vLam v) 0 x k))) ≤
      lam ^ 4 * (torusVecL2Sq (fun x k ↦ E 0 x k * torusDiv (E 0) x) +
        ∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ E 0 x k * torusDiv (E 0) x))) := by
  have h0_min : (0 : ℝ) ∈ timeInterval (min T₀ TStar) :=
    zero_mem_timeInterval (lt_min hLim.T₀_pos hSol.TStar_pos)
  obtain ⟨ht0, _⟩ := mem_timeInterval_min_iff.1 h0_min
  have hwp := (isWellPreparedInitialData_iff _ _ _ _ _ _ _ _ _).1 hWP
  have hvTil := isSmoothVecOnTimeTorus_errVec hSol.smooth_vLam hLim.smooth_v
  have hπTil := isSmoothOnTimeTorus_errScalar hSol.smooth_pressLam hLim.smooth_press
  have hvt0_sm := hvTil.vecTimeDeriv.at_time h0_min
  have hπ0_sm := hπTil.at_time h0_min
  have hE0_sm := hLim.smooth_E.at_time ht0
  have hdivE0_sm := hE0_sm.torusDiv
  have hEdE_sm : IsSmoothTorusVec (fun x k ↦ E 0 x k * torusDiv (E 0) x) := by
    have heq : (fun x k ↦ E 0 x k * torusDiv (E 0) x) = fun x k ↦ torusDiv (E 0) x * E 0 x k :=
      funext fun x ↦ funext fun k ↦ mul_comm _ _
    rw [heq]; exact hE0_sm.scalar_mul hdivE0_sm
  have hv0_eq : errVec vLam v 0 = fun _ _ ↦ 0 := by
    funext x k; rw [errVec_apply, hwp.2.2.2.2 x k, sub_self]
  have hE0_eq : errVec ELam E 0 = fun _ _ ↦ 0 := by
    funext x j; exact errElectric_init_eq_zero hSol hLim hWP x j
  have hpt_const : ∀ (c : ℝ) (i : Fin 3) (x : UnitAddTorus (Fin 3)),
      TauCeti.UnitAddTorus.torusPartDeriv (fun _ ↦ c) i x = 0 := fun c i x ↦ by
    rw [TauCeti.UnitAddTorus.torusPartDeriv_apply]; exact deriv_const 0 c
  have hdiv_const : ∀ (c : ℝ) (x : UnitAddTorus (Fin 3)),
      torusDiv (fun _ _ ↦ c) x = 0 := fun c x ↦ by
    simp only [torusDiv_apply, hpt_const, Finset.sum_const_zero]
  have hlap_const : ∀ (c : ℝ) (x : UnitAddTorus (Fin 3)),
      torusLaplacian (fun _ ↦ c) x = 0 := fun c x ↦ by
    simp only [torusLaplacian_apply, show TauCeti.UnitAddTorus.torusPartDeriv (fun _ ↦ c) =
      fun _ _ ↦ 0 from funext fun _ ↦ funext fun y ↦ hpt_const c _ y, hpt_const,
      Finset.sum_const_zero]
  have hvt0_div : ∀ x, torusDiv (vecTimeDeriv (errVec vLam v) 0) x = 0 :=
    fun x ↦ reduced_err_div_vel_timeDeriv_eq hSol hLim h0_min x
  have hvt0_eq : ∀ x k, vecTimeDeriv (errVec vLam v) 0 x k +
      torusGrad (errScalar pressLam press 0) x k =
      lam ^ 2 * (E 0 x k * torusDiv (E 0) x) := fun x k ↦ by
    have hred := reduced_err_vel_eq hSol hLim h0_min x k
    rw [hv0_eq, hE0_eq] at hred
    have ha1 : torusAdvect (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ (0 : ℝ)) x k = 0 := by
      simp [torusAdvect_apply]
    have ha2 : torusAdvect (v 0) (fun _ _ ↦ (0 : ℝ)) x k = 0 := by
      simp only [torusAdvect_apply, hpt_const, mul_zero, Finset.sum_const_zero]
    have ha3 : torusAdvect (fun _ _ ↦ (0 : ℝ)) (v 0) x k = 0 := by simp [torusAdvect_apply]
    have hlap : torusVecLaplacian (fun _ _ ↦ (0 : ℝ)) x k = 0 := by
      rw [torusVecLaplacian_apply]; exact hlap_const 0 x
    have hd0 : torusDiv (fun _ _ ↦ (0 : ℝ)) x = 0 := hdiv_const 0 x
    rw [ha1, ha2, ha3, hlap, hd0] at hred; linarith
  have hvt0_L2 : torusVecL2Sq (vecTimeDeriv (errVec vLam v) 0) ≤
      lam ^ 4 * torusVecL2Sq (fun x k ↦ E 0 x k * torusDiv (E 0) x) := by
    have hdot_eq : ∫ x : UnitAddTorus (Fin 3), vecSq (vecTimeDeriv (errVec vLam v) 0 x) =
        ∫ x : UnitAddTorus (Fin 3), vecDot (vecTimeDeriv (errVec vLam v) 0 x)
          (fun k ↦ lam ^ 2 * (E 0 x k * torusDiv (E 0) x)) := by
      have horth := integral_vecDot_torusGrad_eq_zero_of_div_zero hvt0_sm hπ0_sm hvt0_div
      have hsum : (fun x ↦ vecSq (vecTimeDeriv (errVec vLam v) 0 x) +
          vecDot (vecTimeDeriv (errVec vLam v) 0 x) (torusGrad (errScalar pressLam press 0) x)) =
          fun x ↦ vecDot (vecTimeDeriv (errVec vLam v) 0 x)
            (fun k ↦ lam ^ 2 * (E 0 x k * torusDiv (E 0) x)) := funext fun x ↦ by
        simp only [vecSq_apply, vecDot_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [sq, ← mul_add, hvt0_eq x k]
      have hint1 := integrable_of_isSmoothTorus (hvt0_sm.vecDot hvt0_sm)
      have hint2 := integrable_of_isSmoothTorus (hvt0_sm.vecDot hπ0_sm.torusGrad)
      have hi := congrArg (∫ x : UnitAddTorus (Fin 3), · x) hsum
      have hadd_int := integral_add hint1 hint2
      have h1 : (fun x ↦ vecDot (vecTimeDeriv (errVec vLam v) 0 x)
            (vecTimeDeriv (errVec vLam v) 0 x) +
          vecDot (vecTimeDeriv (errVec vLam v) 0 x) (torusGrad (errScalar pressLam press 0) x)) =
          fun x ↦ vecSq (vecTimeDeriv (errVec vLam v) 0 x) +
            vecDot (vecTimeDeriv (errVec vLam v) 0 x)
              (torusGrad (errScalar pressLam press 0) x) := funext fun x ↦ by
        simp only [vecDot_self]
      have h2 : (fun x ↦ vecDot (vecTimeDeriv (errVec vLam v) 0 x)
            (vecTimeDeriv (errVec vLam v) 0 x)) =
          fun x ↦ vecSq (vecTimeDeriv (errVec vLam v) 0 x) := funext fun x ↦ vecDot_self _
      rw [h1, h2] at hadd_int
      rw [hadd_int, horth, add_zero] at hi
      exact hi
    have hcs := integral_vecDot_le_eps_add hvt0_sm
      (hEdE_sm.scalar_mul (isSmoothTorus_const (lam ^ 2))) (ε := (1 / 2 : ℝ)) (by norm_num)
    have h4 : (1 : ℝ) / (4 * (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    rw [h4, torusVecL2Sq_const_mul, show (lam ^ 2) ^ 2 = lam ^ 4 by ring] at hcs
    have hle := (le_abs_self _).trans hcs
    rw [← hdot_eq, ← torusVecL2Sq_eq_integral hvt0_sm] at hle
    linarith
  have hvt0_grad_L2 :
      (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv (errVec vLam v) 0 x k))) ≤
        lam ^ 4 * (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ E 0 x k * torusDiv (E 0) x))) := by
    have hibp_lhs : ∫ x : UnitAddTorus (Fin 3),
        vecDot (fun k ↦ -torusVecLaplacian (vecTimeDeriv (errVec vLam v) 0) x k)
          (vecTimeDeriv (errVec vLam v) 0 x) =
        ∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv (errVec vLam v) 0 x k)) := by
      have hcomm : (fun x ↦ vecDot (fun k ↦ -torusVecLaplacian (vecTimeDeriv (errVec vLam v) 0) x k)
            (vecTimeDeriv (errVec vLam v) 0 x)) =
          fun x ↦ vecDot (vecTimeDeriv (errVec vLam v) 0 x)
            (fun k ↦ -torusVecLaplacian (vecTimeDeriv (errVec vLam v) 0) x k) :=
        funext fun x ↦ vecDot_comm _ _
      rw [hcomm]; exact integral_vecDot_neg_torusVecLaplacian hvt0_sm
    have horth : ∫ x : UnitAddTorus (Fin 3),
        vecDot (fun k ↦ -torusVecLaplacian (vecTimeDeriv (errVec vLam v) 0) x k)
          (torusGrad (errScalar pressLam press 0) x) = 0 := by
      have h0 := integral_vecDot_torusGrad_laplacian_eq_zero_of_div_zero hvt0_sm hπ0_sm hvt0_div
      have hneg : (fun x ↦ vecDot (fun k ↦ -torusVecLaplacian (vecTimeDeriv (errVec vLam v) 0) x k)
            (torusGrad (errScalar pressLam press 0) x)) =
          fun x ↦ -vecDot (torusVecLaplacian (vecTimeDeriv (errVec vLam v) 0) x)
            (torusGrad (errScalar pressLam press 0) x) := funext fun x ↦ by
        simp only [vecDot_apply, neg_mul, Finset.sum_neg_distrib]
      rw [hneg, integral_neg, h0, neg_zero]
    have hdot_eq : (∑ k : Fin 3, torusVecL2Sq
          (torusGrad (fun x ↦ vecTimeDeriv (errVec vLam v) 0 x k))) =
        ∫ x : UnitAddTorus (Fin 3),
          vecDot (fun k ↦ -torusVecLaplacian (vecTimeDeriv (errVec vLam v) 0) x k)
            (fun k ↦ lam ^ 2 * (E 0 x k * torusDiv (E 0) x)) := by
      rw [← hibp_lhs]
      have hsum : (fun x ↦ vecDot (fun k ↦ -torusVecLaplacian (vecTimeDeriv (errVec vLam v) 0) x k)
            (vecTimeDeriv (errVec vLam v) 0 x) +
          vecDot (fun k ↦ -torusVecLaplacian (vecTimeDeriv (errVec vLam v) 0) x k)
            (torusGrad (errScalar pressLam press 0) x)) =
          fun x ↦ vecDot (fun k ↦ -torusVecLaplacian (vecTimeDeriv (errVec vLam v) 0) x k)
            (fun k ↦ lam ^ 2 * (E 0 x k * torusDiv (E 0) x)) := funext fun x ↦ by
        simp only [vecDot_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [← mul_add, hvt0_eq x k]
      have hint1 := integrable_of_isSmoothTorus
        (hvt0_sm.torusVecLaplacian.neg.vecDot hvt0_sm)
      have hint2 := integrable_of_isSmoothTorus
        (hvt0_sm.torusVecLaplacian.neg.vecDot hπ0_sm.torusGrad)
      have hi := congrArg (∫ x : UnitAddTorus (Fin 3), · x) hsum
      rw [integral_add hint1 hint2, horth, add_zero] at hi
      exact hi
    have hdot_grad : ∫ x : UnitAddTorus (Fin 3),
          vecDot (fun k ↦ -torusVecLaplacian (vecTimeDeriv (errVec vLam v) 0) x k)
            (fun k ↦ lam ^ 2 * (E 0 x k * torusDiv (E 0) x)) =
        ∑ k : Fin 3, ∫ x : UnitAddTorus (Fin 3),
          vecDot (torusGrad (fun y ↦ vecTimeDeriv (errVec vLam v) 0 y k) x)
            (torusGrad (fun y ↦ lam ^ 2 * (E 0 y k * torusDiv (E 0) y)) x) := by
      simp only [vecDot_apply, torusVecLaplacian_apply]
      rw [integral_finsetSum Finset.univ fun k _ ↦
        integrable_of_isSmoothTorus
          ((((isSmoothTorusVec_iff _).1 hvt0_sm k).torusLaplacian.neg).mul
            (((isSmoothTorusVec_iff _).1 hEdE_sm k).smul (lam ^ 2)))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hneg : (fun x ↦ -torusLaplacian (fun y ↦ vecTimeDeriv (errVec vLam v) 0 y k) x *
            (lam ^ 2 * (E 0 x k * torusDiv (E 0) x))) =
          fun x ↦ -(lam ^ 2 * (E 0 x k * torusDiv (E 0) x) *
            torusLaplacian (fun y ↦ vecTimeDeriv (errVec vLam v) 0 y k) x) :=
        funext fun x ↦ by ring
      rw [hneg, integral_neg, integral_mul_torusLaplacian
        (((isSmoothTorusVec_iff _).1 hEdE_sm k).smul (lam ^ 2))
        ((isSmoothTorusVec_iff _).1 hvt0_sm k), neg_neg]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [vecDot_apply]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hcs_sum : (∑ k : Fin 3, ∫ x : UnitAddTorus (Fin 3),
          vecDot (torusGrad (fun y ↦ vecTimeDeriv (errVec vLam v) 0 y k) x)
            (torusGrad (fun y ↦ lam ^ 2 * (E 0 y k * torusDiv (E 0) y)) x)) ≤
        (1 / 2 : ℝ) * (∑ k : Fin 3, torusVecL2Sq
            (torusGrad (fun y ↦ vecTimeDeriv (errVec vLam v) 0 y k))) +
          (1 / 2 : ℝ) * lam ^ 4 * (∑ k : Fin 3, torusVecL2Sq
            (torusGrad (fun y ↦ E 0 y k * torusDiv (E 0) y))) := by
      calc (∑ k : Fin 3, ∫ x, vecDot (torusGrad (fun y ↦ vecTimeDeriv (errVec vLam v) 0 y k) x)
              (torusGrad (fun y ↦ lam ^ 2 * (E 0 y k * torusDiv (E 0) y)) x))
          ≤ ∑ k : Fin 3, |∫ x, vecDot (torusGrad (fun y ↦ vecTimeDeriv (errVec vLam v) 0 y k) x)
              (torusGrad (fun y ↦ lam ^ 2 * (E 0 y k * torusDiv (E 0) y)) x)| :=
            Finset.sum_le_sum fun k _ ↦ le_abs_self _
        _ ≤ ∑ k : Fin 3, ((1 / 2 : ℝ) * torusVecL2Sq
              (torusGrad (fun y ↦ vecTimeDeriv (errVec vLam v) 0 y k)) +
              (1 / 2 : ℝ) * torusVecL2Sq
                (torusGrad (fun y ↦ lam ^ 2 * (E 0 y k * torusDiv (E 0) y)))) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hcs := integral_vecDot_le_eps_add
              ((isSmoothTorusVec_iff _).1 hvt0_sm k).torusGrad
              (((isSmoothTorusVec_iff _).1 hEdE_sm k).smul (lam ^ 2)).torusGrad
              (ε := (1 / 2 : ℝ)) (by norm_num)
            have h4 : (1 : ℝ) / (4 * (1 / 2 : ℝ)) = 1 / 2 := by norm_num
            rw [h4] at hcs; exact hcs
        _ = (1 / 2 : ℝ) * (∑ k : Fin 3, torusVecL2Sq
              (torusGrad (fun y ↦ vecTimeDeriv (errVec vLam v) 0 y k))) +
            (1 / 2 : ℝ) * lam ^ 4 * (∑ k : Fin 3, torusVecL2Sq
              (torusGrad (fun y ↦ E 0 y k * torusDiv (E 0) y))) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_assoc]
            congr 2
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hg : torusGrad (fun y ↦ lam ^ 2 * (E 0 y k * torusDiv (E 0) y)) =
                fun x j ↦ lam ^ 2 * torusGrad (fun y ↦ E 0 y k * torusDiv (E 0) y) x j :=
              funext fun x ↦ funext fun j ↦
                torusGrad_const_mul ((isSmoothTorusVec_iff _).1 hEdE_sm k) (lam ^ 2) x j
            rw [hg, torusVecL2Sq_const_mul]; ring
    rw [hdot_eq, hdot_grad] at hcs_sum
    linarith
  linarith [hvt0_L2, hvt0_grad_L2]

/-- Uniform-in-`λ` initial bounds `\bar{Γ}^λ(0) ≤ initLyapunovConst E v * λ²` and
`Γ^λ(0) ≤ initLyapunovConst E v * λ²` for well-prepared initial data and `0 < λ ≤ 1`. -/
theorem uniform_initial_lyapunov_bounds
    {lam μ : ℝ} {D : UnitAddTorus (Fin 3) → ℝ} {T₀ TStar : WithTop ℝ}
    {nLam pLam ΦLam pressLam n p Φ press : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {ELam vLam E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hSol : IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam)
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    (hWP : IsWellPreparedInitialData lam D (n 0) (p 0) (v 0) (nLam 0) (pLam 0) (vLam 0) (E 0))
    (hlam_le : lam ≤ 1) :
    initReducedFunctional lam (errTotalDensity nLam pLam n p)
        (errVec ELam E) (errVec vLam v) ≤ initLyapunovConst E v * lam ^ 2 ∧
      lyapunovFunctional lam (errTotalDensity nLam pLam n p)
        (errVec ELam E) (errVec vLam v) 0 ≤ initLyapunovConst E v * lam ^ 2 := by
  have h0_min : (0 : ℝ) ∈ timeInterval (min T₀ TStar) :=
    zero_mem_timeInterval (lt_min hLim.T₀_pos hSol.TStar_pos)
  obtain ⟨ht0, _⟩ := mem_timeInterval_min_iff.1 h0_min
  have hwp := (isWellPreparedInitialData_iff _ _ _ _ _ _ _ _ _).1 hWP
  have hlam_pos := hSol.lam_pos
  have hETil := isSmoothVecOnTimeTorus_errVec hSol.smooth_ELam hLim.smooth_E
  have hΦTil := isSmoothOnTimeTorus_errScalar hSol.smooth_ΦLam hLim.smooth_Φ
  have hE0_sm := hLim.smooth_E.at_time ht0
  have hdivE0_sm := hE0_sm.torusDiv
  have hv0_sm := hLim.smooth_v.at_time ht0
  have hEdE_sm : IsSmoothTorusVec (fun x k ↦ E 0 x k * torusDiv (E 0) x) := by
    have heq : (fun x k ↦ E 0 x k * torusDiv (E 0) x) = fun x k ↦ torusDiv (E 0) x * E 0 x k :=
      funext fun x ↦ funext fun k ↦ mul_comm _ _
    rw [heq]; exact hE0_sm.scalar_mul hdivE0_sm
  have hz0_eq : errTotalDensity nLam pLam n p 0 = fun x ↦ lam ^ 2 * torusDiv (E 0) x := by
    funext x
    rw [errTotalDensity_apply, errScalar_apply, errScalar_apply, hwp.2.2.1 x, hwp.2.2.2.1 x]
    ring
  have hv0_eq : errVec vLam v 0 = fun _ _ ↦ 0 := by
    funext x k; rw [errVec_apply, hwp.2.2.2.2 x k, sub_self]
  have hE0_eq : errVec ELam E 0 = fun _ _ ↦ 0 := by
    funext x j; exact errElectric_init_eq_zero hSol hLim hWP x j
  have hpt_const : ∀ (c : ℝ) (i : Fin 3) (x : UnitAddTorus (Fin 3)),
      TauCeti.UnitAddTorus.torusPartDeriv (fun _ ↦ c) i x = 0 := fun c i x ↦ by
    rw [TauCeti.UnitAddTorus.torusPartDeriv_apply]; exact deriv_const 0 c
  have hgrad_const : ∀ (c : ℝ) (x : UnitAddTorus (Fin 3)) (j : Fin 3),
      torusGrad (fun _ ↦ c) x j = 0 := fun c x j ↦ by
    rw [torusGrad_apply]; exact hpt_const c j x
  have hdiv_const : ∀ (c : ℝ) (x : UnitAddTorus (Fin 3)),
      torusDiv (fun _ _ ↦ c) x = 0 := fun c x ↦ by
    simp only [torusDiv_apply, hpt_const, Finset.sum_const_zero]
  have hlap_const : ∀ (c : ℝ) (x : UnitAddTorus (Fin 3)),
      torusLaplacian (fun _ ↦ c) x = 0 := fun c x ↦ by
    simp only [torusLaplacian_apply, show TauCeti.UnitAddTorus.torusPartDeriv (fun _ ↦ c) =
      fun _ _ ↦ 0 from funext fun _ ↦ funext fun y ↦ hpt_const c _ y, hpt_const,
      Finset.sum_const_zero]
  have hv0_grad : ∀ k : Fin 3, torusGrad (fun x ↦ errVec vLam v 0 x k) = fun _ _ ↦ 0 := fun k ↦ by
    funext x j; rw [hv0_eq]; exact hgrad_const 0 x j
  have hv0_lap : torusVecLaplacian (errVec vLam v 0) = fun _ _ ↦ 0 := by
    funext x k; rw [hv0_eq, torusVecLaplacian_apply]; exact hlap_const 0 x
  have hdivE0_eq : torusDiv (errVec ELam E 0) = fun _ ↦ 0 := funext fun x ↦ by
    rw [hE0_eq]; exact hdiv_const 0 x
  have hgradDivE0_eq : torusGrad (torusDiv (errVec ELam E 0)) = fun _ _ ↦ 0 := funext fun x ↦
    funext fun j ↦ by rw [hdivE0_eq]; exact hgrad_const 0 x j
  have hzt0_eq : timeDeriv (errTotalDensity nLam pLam n p) 0 = fun x ↦
      lam ^ 2 * (torusLaplacian (torusDiv (E 0)) x -
        torusDiv (fun y j ↦ E 0 y j * torusDiv (E 0) y) x -
        torusDiv (fun y j ↦ torusDiv (E 0) y * v 0 y j) x) := by
    funext x
    have hred := reduced_err_z_eq hSol hLim h0_min x
    rw [hz0_eq, hE0_eq, hv0_eq] at hred
    have h1 : torusDiv (fun y j ↦ torusGrad (fun y ↦ lam ^ 2 * torusDiv (E 0) y) y j +
        D y * (0 : ℝ)) x = lam ^ 2 * torusLaplacian (torusDiv (E 0)) x := by
      have hfun : (fun y j ↦ torusGrad (fun y ↦ lam ^ 2 * torusDiv (E 0) y) y j +
          D y * (0 : ℝ)) = fun y j ↦ lam ^ 2 * torusGrad (torusDiv (E 0)) y j := by
        funext y j; rw [mul_zero, add_zero, torusGrad_const_mul hdivE0_sm (lam ^ 2) y j]
      rw [hfun, torusDiv_const_mul hdivE0_sm.torusGrad (lam ^ 2) x, torusDiv_torusGrad]
    have h2 : torusDiv (fun y j ↦ E 0 y j * torusDiv (fun _ _ ↦ (0 : ℝ)) y +
        (0 : ℝ) * torusDiv (E 0) y) x = 0 := by
      have hfun : (fun y j ↦ E 0 y j * torusDiv (fun _ _ ↦ (0 : ℝ)) y +
          (0 : ℝ) * torusDiv (E 0) y) = fun _ _ ↦ 0 := by
        funext y j; rw [hdiv_const 0 y, mul_zero, zero_mul, add_zero]
      rw [hfun]; exact hdiv_const 0 x
    have h3 : torusDiv (fun y j ↦ (lam ^ 2 * torusDiv (E 0) y) * (0 : ℝ) +
        (lam ^ 2 * torusDiv (E 0) y) * v 0 y j) x =
        lam ^ 2 * torusDiv (fun y j ↦ torusDiv (E 0) y * v 0 y j) x := by
      have hfun : (fun y j ↦ (lam ^ 2 * torusDiv (E 0) y) * (0 : ℝ) +
          (lam ^ 2 * torusDiv (E 0) y) * v 0 y j) =
          fun y j ↦ lam ^ 2 * (torusDiv (E 0) y * v 0 y j) := by funext y j; ring
      rw [hfun, torusDiv_const_mul (hv0_sm.scalar_mul hdivE0_sm) (lam ^ 2) x]
    have h4 : torusDiv (fun y j ↦ totalDensity n p 0 y * (0 : ℝ)) x = 0 := by
      simp only [mul_zero]; exact hdiv_const 0 x
    have h5 : torusDiv (fun y j ↦ (0 : ℝ) * torusDiv (fun _ _ ↦ (0 : ℝ)) y) x = 0 := by
      simp only [zero_mul]; exact hdiv_const 0 x
    rw [h1, h2, h3, h4, h5] at hred; linarith
  have hdivEt0_eq : torusDiv (vecTimeDeriv (errVec ELam E) 0) = fun x ↦
      -(timeDeriv (fun s ↦ torusDiv (E s)) 0 x - torusLaplacian (torusDiv (E 0)) x +
        torusDiv (fun y j ↦ torusDiv (E 0) y * E 0 y j) x +
        torusDiv (fun y j ↦ v 0 y j * torusDiv (E 0) y) x) := by
    funext x
    have hred := reduced_err_electric_eq hSol hLim h0_min x
    rw [← timeDeriv_torusDiv hETil h0_min x]
    have h0a : torusDiv (torusGrad (torusDiv (errVec ELam E 0))) x = 0 := by
      rw [hdivE0_eq]
      have hg : torusGrad (fun _ : UnitAddTorus (Fin 3) ↦ (0 : ℝ)) = fun _ _ ↦ 0 :=
        funext fun y ↦ funext fun j ↦ hgrad_const 0 y j
      rw [hg]; exact hdiv_const 0 x
    have h0b : torusDiv (fun y j ↦ totalDensity n p 0 y * errVec ELam E 0 y j) x = 0 := by
      rw [hE0_eq]; simp only [mul_zero]; exact hdiv_const 0 x
    have h1 : torusDiv (fun y j ↦ errTotalDensity nLam pLam n p 0 y * E 0 y j) x =
        lam ^ 2 * torusDiv (fun y j ↦ torusDiv (E 0) y * E 0 y j) x := by
      have hfun : (fun y j ↦ errTotalDensity nLam pLam n p 0 y * E 0 y j) =
          fun y j ↦ lam ^ 2 * (torusDiv (E 0) y * E 0 y j) := by
        funext y j; rw [hz0_eq]; ring
      rw [hfun, torusDiv_const_mul (hE0_sm.scalar_mul hdivE0_sm) (lam ^ 2) x]
    have h2 : torusDiv (fun y j ↦ errTotalDensity nLam pLam n p 0 y * errVec ELam E 0 y j) x =
        0 := by
      rw [hE0_eq]; simp only [mul_zero]; exact hdiv_const 0 x
    have h3 : torusDiv (fun y j ↦ D y * errVec vLam v 0 y j) x = 0 := by
      rw [hv0_eq]; simp only [mul_zero]; exact hdiv_const 0 x
    have h4 : torusDiv (fun y j ↦
        errVec vLam v 0 y j * torusDiv (E 0) y + v 0 y j * torusDiv (E 0) y) x =
        torusDiv (fun y j ↦ v 0 y j * torusDiv (E 0) y) x := by
      congr 1; funext y j; rw [hv0_eq, zero_mul, zero_add]
    have h5 : torusDiv (fun y j ↦
        errVec vLam v 0 y j * torusDiv (errVec ELam E 0) y +
          v 0 y j * torusDiv (errVec ELam E 0) y) x = 0 := by
      have hfun : (fun y j ↦ errVec vLam v 0 y j * torusDiv (errVec ELam E 0) y +
          v 0 y j * torusDiv (errVec ELam E 0) y) = fun _ _ ↦ 0 := by
        funext y j; rw [hdivE0_eq]; ring
      rw [hfun]; exact hdiv_const 0 x
    rw [h0a, h0b, h1, h2, h3, h4, h5] at hred
    have hmul : lam ^ 2 * timeDeriv (fun s ↦ torusDiv (errVec ELam E s)) 0 x =
        lam ^ 2 * (-(timeDeriv (fun s ↦ torusDiv (E s)) 0 x -
          torusLaplacian (torusDiv (E 0)) x +
          torusDiv (fun y j ↦ torusDiv (E 0) y * E 0 y j) x +
          torusDiv (fun y j ↦ v 0 y j * torusDiv (E 0) y) x)) := by linarith
    exact mul_left_cancel₀ (pow_ne_zero 2 hlam_pos.ne') hmul
  have hEt0_L2 : torusVecL2Sq (vecTimeDeriv (errVec ELam E) 0) ≤
      1 / (2 * Real.pi) ^ 2 * torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) 0)) := by
    have hfun : vecTimeDeriv (errVec ELam E) 0 =
        fun x j ↦ -torusGrad (timeDeriv (errScalar ΦLam Φ) 0) x j :=
      funext fun x ↦ funext fun j ↦ errElectric_timeDeriv_eq_neg_grad hSol hLim h0_min x j
    rw [hfun]; exact torusVecL2Sq_neg_grad_le_div_sq (hΦTil.timeDeriv.at_time h0_min)
  let Mz : ℝ := torusH2Sq (torusDiv (E 0))
  let Mzt : ℝ := torusH1Sq (fun x ↦ torusLaplacian (torusDiv (E 0)) x -
    torusDiv (fun y j ↦ E 0 y j * torusDiv (E 0) y) x -
    torusDiv (fun y j ↦ torusDiv (E 0) y * v 0 y j) x)
  let MdivEt : ℝ := torusL2Sq (fun x ↦ -(timeDeriv (fun s ↦ torusDiv (E s)) 0 x -
    torusLaplacian (torusDiv (E 0)) x +
    torusDiv (fun y j ↦ torusDiv (E 0) y * E 0 y j) x +
    torusDiv (fun y j ↦ v 0 y j * torusDiv (E 0) y) x))
  let Mvt : ℝ := torusVecL2Sq (fun x k ↦ E 0 x k * torusDiv (E 0) x) +
    ∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ E 0 x k * torusDiv (E 0) x))
  have hMz_nn : 0 ≤ Mz := torusH2Sq_nonneg _
  have hMzt_nn : 0 ≤ Mzt := torusH1Sq_nonneg _
  have hMvt_nn : 0 ≤ Mvt := add_nonneg (torusVecL2Sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ torusVecL2Sq_nonneg _)
  have hlam4_le : lam ^ 4 ≤ lam ^ 2 := by
    have : lam ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg lam]
  have hz0_sum := uniform_init_z_and_grad_l2 hSol hLim hWP
  have hz0_l2 : torusL2Sq (errTotalDensity nLam pLam n p 0) ≤ 5 * lam ^ 4 * Mz := by
    have := torusVecL2Sq_nonneg (torusGrad (errTotalDensity nLam pLam n p 0))
    have := torusL2Sq_nonneg (torusLaplacian (errTotalDensity nLam pLam n p 0))
    dsimp only [Mz]; linarith
  have hzt0_h1 : torusH1Sq (timeDeriv (errTotalDensity nLam pLam n p) 0) ≤ lam ^ 4 * Mzt := by
    have hsm : IsSmoothTorus (fun x ↦ torusLaplacian (torusDiv (E 0)) x -
        torusDiv (fun y j ↦ E 0 y j * torusDiv (E 0) y) x -
        torusDiv (fun y j ↦ torusDiv (E 0) y * v 0 y j) x) :=
      (hdivE0_sm.torusLaplacian.sub hEdE_sm.torusDiv).sub (hv0_sm.scalar_mul hdivE0_sm).torusDiv
    rw [hzt0_eq, torusH1Sq_const_mul hsm (lam ^ 2), show (lam ^ 2) ^ 2 = lam ^ 4 by ring]
  have hzt0_l2 : torusL2Sq (timeDeriv (errTotalDensity nLam pLam n p) 0) ≤ lam ^ 4 * Mzt :=
    (torusL2Sq_le_torusH1Sq _).trans hzt0_h1
  have hzt0_grad_l2 : torusVecL2Sq (torusGrad (timeDeriv (errTotalDensity nLam pLam n p) 0)) ≤
      lam ^ 4 * Mzt := (torusVecL2Sq_grad_le_torusH1Sq _).trans hzt0_h1
  have hdivEt0_l2 : torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) 0)) = MdivEt := by
    rw [hdivEt0_eq]
  have hE0_l2 : torusVecL2Sq (errVec ELam E 0) = 0 := by rw [hE0_eq]; exact torusVecL2Sq_zero
  have hdivE0_l2 : torusL2Sq (torusDiv (errVec ELam E 0)) = 0 := by
    rw [hdivE0_eq]; exact torusL2Sq_zero
  have hgradDivE0_l2 : torusVecL2Sq (torusGrad (torusDiv (errVec ELam E 0))) = 0 := by
    rw [hgradDivE0_eq]; exact torusVecL2Sq_zero
  have hv0_l2 : torusVecL2Sq (errVec vLam v 0) = 0 := by rw [hv0_eq]; exact torusVecL2Sq_zero
  have hv0_grad_sum : ∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ errVec vLam v 0 x k)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [hv0_grad k]; exact torusVecL2Sq_zero
  have hv0_lap_l2 : torusVecL2Sq (torusVecLaplacian (errVec vLam v 0)) = 0 := by
    rw [hv0_lap]; exact torusVecL2Sq_zero
  have hEt0_l2' : lam ^ 2 * torusVecL2Sq (vecTimeDeriv (errVec ELam E) 0) ≤
      lam ^ 2 * (1 / (2 * Real.pi) ^ 2 * MdivEt) := by
    rw [← hdivEt0_l2]; exact mul_le_mul_of_nonneg_left hEt0_L2 (sq_nonneg lam)
  have hvt0_sum : torusVecL2Sq (vecTimeDeriv (errVec vLam v) 0) +
      (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv (errVec vLam v) 0 x k))) ≤
      lam ^ 4 * Mvt := uniform_init_vt_l2_and_grad hSol hLim hWP
  have hz0_sum' : torusL2Sq (errTotalDensity nLam pLam n p 0) +
      torusVecL2Sq (torusGrad (errTotalDensity nLam pLam n p 0)) +
      torusL2Sq (torusLaplacian (errTotalDensity nLam pLam n p 0)) ≤
      5 * lam ^ 4 * Mz := hz0_sum
  have hlam_m1 : lam ^ 4 * Mz ≤ lam ^ 2 * Mz := mul_le_mul_of_nonneg_right hlam4_le hMz_nn
  have hlam_m2 : lam ^ 4 * Mzt ≤ lam ^ 2 * Mzt := mul_le_mul_of_nonneg_right hlam4_le hMzt_nn
  have hlam_m3 : lam ^ 4 * Mvt ≤ lam ^ 2 * Mvt := mul_le_mul_of_nonneg_right hlam4_le hMvt_nn
  have hC₀_exp : initLyapunovConst E v * lam ^ 2 =
      5 * (lam ^ 2 * Mz) + 2 * (lam ^ 2 * Mzt) +
        lam ^ 2 * (1 / (2 * Real.pi) ^ 2 * MdivEt) + lam ^ 2 * MdivEt + lam ^ 2 * Mvt := by
    rw [initLyapunovConst_def]; dsimp only [Mz, Mzt, MdivEt, Mvt]; ring
  refine ⟨?_, ?_⟩
  · rw [initReducedFunctional_def, hE0_l2, hv0_l2, hdivEt0_l2, hC₀_exp]
    have := torusVecL2Sq_nonneg (vecTimeDeriv (errVec vLam v) 0)
    have : 0 ≤ ∑ k : Fin 3,
        torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv (errVec vLam v) 0 x k)) :=
      Finset.sum_nonneg fun _ _ ↦ torusVecL2Sq_nonneg _
    linarith [hz0_l2, hzt0_l2, hEt0_l2', hlam_m1, hlam_m2]
  · rw [lyapunovFunctional_def, hE0_l2, hdivE0_l2, hgradDivE0_l2, hdivEt0_l2, hC₀_exp,
      hv0_l2, hv0_grad_sum, hv0_lap_l2]
    linarith [hz0_sum', hzt0_l2, hzt0_grad_l2, hEt0_l2', hvt0_sum, hlam_m1, hlam_m2, hlam_m3]

end UniformInitialBounds

/-! ### 2. Lyapunov and Dissipation Domination Helpers for eq. (3.8) -/

section LyapunovDissipationHelpers

private lemma torus_zv_terms_nonneg (z : ℝ → UnitAddTorus (Fin 3) → ℝ)
    (v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ) (s : ℝ) :
    (0 ≤ torusL2Sq (z s) ∧ 0 ≤ torusVecL2Sq (torusGrad (z s)) ∧
      0 ≤ torusL2Sq (torusLaplacian (z s)) ∧ 0 ≤ torusL2Sq (timeDeriv z s) ∧
      0 ≤ torusVecL2Sq (torusGrad (timeDeriv z s))) ∧
    (0 ≤ torusVecL2Sq (v s) ∧
      (0 ≤ ∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ v s x k))) ∧
      0 ≤ torusVecL2Sq (torusVecLaplacian (v s)) ∧
      0 ≤ torusVecL2Sq (vecTimeDeriv v s) ∧
      0 ≤ ∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv v s x k))) :=
  ⟨⟨torusL2Sq_nonneg _, torusVecL2Sq_nonneg _, torusL2Sq_nonneg _, torusL2Sq_nonneg _,
      torusVecL2Sq_nonneg _⟩,
   ⟨torusVecL2Sq_nonneg _, Finset.sum_nonneg fun _ _ ↦ torusVecL2Sq_nonneg _,
      torusVecL2Sq_nonneg _, torusVecL2Sq_nonneg _,
      Finset.sum_nonneg fun _ _ ↦ torusVecL2Sq_nonneg _⟩⟩

private lemma torus_E_terms_nonneg (lam : ℝ) (E : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ) (s : ℝ) :
    0 ≤ torusVecL2Sq (E s) ∧ 0 ≤ torusL2Sq (torusDiv (E s)) ∧
      0 ≤ torusVecL2Sq (torusGrad (torusDiv (E s))) ∧
      0 ≤ torusVecL2Sq (vecTimeDeriv E s) ∧
      0 ≤ torusL2Sq (torusDiv (vecTimeDeriv E s)) ∧
      0 ≤ lam ^ 2 * (torusVecL2Sq (E s) + torusL2Sq (torusDiv (E s)) +
        torusVecL2Sq (torusGrad (torusDiv (E s))) + torusVecL2Sq (vecTimeDeriv E s) +
        torusL2Sq (torusDiv (vecTimeDeriv E s))) := by
  have h1 := torusVecL2Sq_nonneg (E s)
  have h2 := torusL2Sq_nonneg (torusDiv (E s))
  have h3 := torusVecL2Sq_nonneg (torusGrad (torusDiv (E s)))
  have h4 := torusVecL2Sq_nonneg (vecTimeDeriv E s)
  have h5 := torusL2Sq_nonneg (torusDiv (vecTimeDeriv E s))
  exact ⟨h1, h2, h3, h4, h5, mul_nonneg (sq_nonneg _) (by linarith)⟩

/-- Control of `‖∂_t v(t)‖²_{H²}` by `2 * Γ^λ(t) + 2 * G^λ(t)`. -/
theorem dissipation_high_order_vt_bound
    {lam : ℝ} {z : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ} {t : ℝ}
    (hvt : IsSmoothTorusVec (vecTimeDeriv v t)) :
    torusVecH2Sq (vecTimeDeriv v t) ≤
      2 * lyapunovFunctional lam z E v t + 2 * dissipationFunctional lam z E v t := by
  have h1 := torusVecH2Sq_le_two_mul_l2_add_laplacian hvt
  obtain ⟨⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩⟩ := torus_zv_terms_nonneg z v t
  obtain ⟨_, _, _, _, _, _⟩ := torus_E_terms_nonneg lam E t
  have := torusL2Sq_nonneg (torusLaplacian (timeDeriv z t))
  have := torusVecL2Sq_nonneg (torusVecLaplacian (vecTimeDeriv v t))
  have := mul_nonneg (sq_nonneg lam)
    (torusVecL2Sq_nonneg (torusGrad (torusDiv (vecTimeDeriv E t))))
  rw [lyapunovFunctional_def, dissipationFunctional_def]
  linarith

/-- Domination of the low-order integrand terms of Lemma 2.2/2.3 by `Γ^λ(s)`. -/
theorem lowOrder_integrand_le_lyapunov
    (lam : ℝ) (z : ℝ → UnitAddTorus (Fin 3) → ℝ)
    (E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ) (s : ℝ) :
    torusL2Sq (z s) + torusL2Sq (timeDeriv z s) + torusVecL2Sq (v s) +
      torusVecL2Sq (vecTimeDeriv v s) +
      (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ v s x k))) +
      torusVecL2Sq (E s) + torusL2Sq (torusDiv (E s)) ≤
      lyapunovFunctional lam z E v s := by
  obtain ⟨⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩⟩ := torus_zv_terms_nonneg z v s
  obtain ⟨_, _, _, _, _, _⟩ := torus_E_terms_nonneg lam E s
  rw [lyapunovFunctional_def]
  linarith

/-- Domination of the high-order `(z, v)` integrand terms of Lemma 2.6 by `Γ^λ(s)`. -/
theorem highOrder_zv_integrand_le_lyapunov
    (lam : ℝ) (z : ℝ → UnitAddTorus (Fin 3) → ℝ)
    (E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ) (s : ℝ) :
    torusL2Sq (z s) + torusL2Sq (timeDeriv z s) +
      torusVecL2Sq (torusGrad (z s)) + torusVecL2Sq (torusGrad (timeDeriv z s)) +
      torusVecL2Sq (v s) + torusVecL2Sq (vecTimeDeriv v s) +
      (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ v s x k))) +
      (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv v s x k))) ≤
      lyapunovFunctional lam z E v s := by
  obtain ⟨⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩⟩ := torus_zv_terms_nonneg z v s
  obtain ⟨_, _, _, _, _, _⟩ := torus_E_terms_nonneg lam E s
  rw [lyapunovFunctional_def]
  linarith

/-- Domination of `‖Ẽ‖² + ‖div Ẽ‖² + λ⁴ ‖∇ div Ẽ‖²` by `Γ^λ(s)` when `λ² ≤ 1`. -/
theorem highOrder_E_integrand_le_lyapunov
    {lam : ℝ} (hlam2 : lam ^ 2 ≤ 1) (z : ℝ → UnitAddTorus (Fin 3) → ℝ)
    (E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ) (s : ℝ) :
    torusVecL2Sq (E s) + torusL2Sq (torusDiv (E s)) +
      lam ^ 4 * torusVecL2Sq (torusGrad (torusDiv (E s))) ≤
      lyapunovFunctional lam z E v s := by
  obtain ⟨⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩⟩ := torus_zv_terms_nonneg z v s
  obtain ⟨hE2, hdivE, hgdE, hEt2, hdEt, _⟩ := torus_E_terms_nonneg lam E s
  have hlam2_nn : 0 ≤ lam ^ 2 := sq_nonneg lam
  have hl4 : lam ^ 4 * torusVecL2Sq (torusGrad (torusDiv (E s))) ≤
      lam ^ 2 * torusVecL2Sq (torusGrad (torusDiv (E s))) := by
    have hmul := mul_le_mul_of_nonneg_right hlam2 (mul_nonneg hlam2_nn hgdE)
    nlinarith [show lam ^ 4 * torusVecL2Sq (torusGrad (torusDiv (E s))) =
      lam ^ 2 * (lam ^ 2 * torusVecL2Sq (torusGrad (torusDiv (E s)))) by ring]
  rw [lyapunovFunctional_def]
  have heq : lam ^ 2 * (torusVecL2Sq (E s) + torusL2Sq (torusDiv (E s)) +
        torusVecL2Sq (torusGrad (torusDiv (E s))) + torusVecL2Sq (vecTimeDeriv E s) +
        torusL2Sq (torusDiv (vecTimeDeriv E s))) =
      lam ^ 2 * torusVecL2Sq (E s) + lam ^ 2 * torusL2Sq (torusDiv (E s)) +
        lam ^ 2 * torusVecL2Sq (torusGrad (torusDiv (E s))) +
        lam ^ 2 * torusVecL2Sq (vecTimeDeriv E s) +
        lam ^ 2 * torusL2Sq (torusDiv (vecTimeDeriv E s)) := by ring
  have a1 : 0 ≤ lam ^ 2 * torusVecL2Sq (E s) := mul_nonneg hlam2_nn hE2
  have a2 : 0 ≤ lam ^ 2 * torusL2Sq (torusDiv (E s)) := mul_nonneg hlam2_nn hdivE
  have a3 : 0 ≤ lam ^ 2 * torusVecL2Sq (vecTimeDeriv E s) := mul_nonneg hlam2_nn hEt2
  have a4 : 0 ≤ lam ^ 2 * torusL2Sq (torusDiv (vecTimeDeriv E s)) := mul_nonneg hlam2_nn hdEt
  linarith

/-- Reassemble `c * Γ^λ(t)` from weighted component norms of Lemmas 2.2–2.6. -/
theorem lyapunov_from_components_le
    {lam c w24 w25 w26 : ℝ}
    (hc1 : c ≤ 1 / 2) (hc2 : c ≤ w24 / 2) (hc3 : c ≤ w26 / 2) (hc4 : c ≤ w25)
    (z : ℝ → UnitAddTorus (Fin 3) → ℝ)
    (E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ) (t : ℝ) :
    c * lyapunovFunctional lam z E v t ≤
      (1 / 2 : ℝ) * (torusL2Sq (z t) + torusVecL2Sq (v t) + lam ^ 2 * torusVecL2Sq (E t)) +
      (3 / 4 : ℝ) * (torusL2Sq (timeDeriv z t) + torusVecL2Sq (vecTimeDeriv v t) +
        lam ^ 2 * torusVecL2Sq (vecTimeDeriv E t)) +
      (w24 / 2) * (torusVecL2Sq (torusGrad (z t)) +
        (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ v t x k))) +
        torusVecL2Sq (E t) + lam ^ 2 * torusL2Sq (torusDiv (E t))) +
      w25 * (torusL2Sq (torusLaplacian (z t)) + torusVecL2Sq (torusVecLaplacian (v t)) +
        torusL2Sq (torusDiv (E t)) + lam ^ 2 * torusVecL2Sq (torusGrad (torusDiv (E t)))) +
      (w26 / 2) * (torusVecL2Sq (torusGrad (timeDeriv z t)) +
        lam ^ 2 * torusL2Sq (torusDiv (vecTimeDeriv E t)) +
        ∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv v t x k))) := by
  have hc34 : c ≤ 3 / 4 := hc1.trans (by norm_num)
  have hz2 := torusL2Sq_nonneg (z t); have hgz := torusVecL2Sq_nonneg (torusGrad (z t))
  have hlapz := torusL2Sq_nonneg (torusLaplacian (z t))
  have hzt2 := torusL2Sq_nonneg (timeDeriv z t)
  have hgzt := torusVecL2Sq_nonneg (torusGrad (timeDeriv z t))
  have hv2 := torusVecL2Sq_nonneg (v t)
  have hgv : 0 ≤ ∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ v t x k)) :=
    Finset.sum_nonneg fun _ _ ↦ torusVecL2Sq_nonneg _
  have hlapv := torusVecL2Sq_nonneg (torusVecLaplacian (v t))
  have hvt2 := torusVecL2Sq_nonneg (vecTimeDeriv v t)
  have hgvt : 0 ≤ ∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv v t x k)) :=
    Finset.sum_nonneg fun _ _ ↦ torusVecL2Sq_nonneg _
  have hE2 := torusVecL2Sq_nonneg (E t); have hdivE := torusL2Sq_nonneg (torusDiv (E t))
  have hgdE := torusVecL2Sq_nonneg (torusGrad (torusDiv (E t)))
  have hEt2 := torusVecL2Sq_nonneg (vecTimeDeriv E t)
  have hdEt := torusL2Sq_nonneg (torusDiv (vecTimeDeriv E t))
  have hlam2 := sq_nonneg lam
  have b1 := mul_le_mul_of_nonneg_right hc1 hz2
  have b2 := mul_le_mul_of_nonneg_right hc2 hgz
  have b3 := mul_le_mul_of_nonneg_right hc4 hlapz
  have b4 := mul_le_mul_of_nonneg_right hc34 hzt2
  have b5 := mul_le_mul_of_nonneg_right hc3 hgzt
  have b6 := mul_le_mul_of_nonneg_right hc1 hv2
  have b7 := mul_le_mul_of_nonneg_right hc2 hgv
  have b8 := mul_le_mul_of_nonneg_right hc4 hlapv
  have b9 := mul_le_mul_of_nonneg_right hc34 hvt2
  have b10 := mul_le_mul_of_nonneg_right hc3 hgvt
  have b11 := mul_le_mul_of_nonneg_right hc1 (mul_nonneg hlam2 hE2)
  have b12 := mul_le_mul_of_nonneg_right hc2 (mul_nonneg hlam2 hdivE)
  have b13 := mul_le_mul_of_nonneg_right hc4 (mul_nonneg hlam2 hgdE)
  have b14 := mul_le_mul_of_nonneg_right hc34 (mul_nonneg hlam2 hEt2)
  have b15 := mul_le_mul_of_nonneg_right hc3 (mul_nonneg hlam2 hdEt)
  have b16 := mul_le_mul_of_nonneg_right hc2 hE2
  have b17 := mul_le_mul_of_nonneg_right hc4 hdivE
  rw [lyapunovFunctional_def]
  linarith [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17,
    show c * ((torusL2Sq (z t) + torusVecL2Sq (torusGrad (z t)) +
          torusL2Sq (torusLaplacian (z t)) + torusL2Sq (timeDeriv z t) +
          torusVecL2Sq (torusGrad (timeDeriv z t))) +
        (torusVecL2Sq (v t) + (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ v t x k))) +
          torusVecL2Sq (torusVecLaplacian (v t)) + torusVecL2Sq (vecTimeDeriv v t) +
          (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv v t x k)))) +
        lam ^ 2 * (torusVecL2Sq (E t) + torusL2Sq (torusDiv (E t)) +
          torusVecL2Sq (torusGrad (torusDiv (E t))) + torusVecL2Sq (vecTimeDeriv E t) +
          torusL2Sq (torusDiv (vecTimeDeriv E t))) +
        (torusVecL2Sq (E t) + torusL2Sq (torusDiv (E t)))) =
      c * torusL2Sq (z t) + c * torusVecL2Sq (torusGrad (z t)) +
      c * torusL2Sq (torusLaplacian (z t)) + c * torusL2Sq (timeDeriv z t) +
      c * torusVecL2Sq (torusGrad (timeDeriv z t)) + c * torusVecL2Sq (v t) +
      c * (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ v t x k))) +
      c * torusVecL2Sq (torusVecLaplacian (v t)) + c * torusVecL2Sq (vecTimeDeriv v t) +
      c * (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv v t x k))) +
      c * (lam ^ 2 * torusVecL2Sq (E t)) + c * (lam ^ 2 * torusL2Sq (torusDiv (E t))) +
      c * (lam ^ 2 * torusVecL2Sq (torusGrad (torusDiv (E t)))) +
      c * (lam ^ 2 * torusVecL2Sq (vecTimeDeriv E t)) +
      c * (lam ^ 2 * torusL2Sq (torusDiv (vecTimeDeriv E t))) +
      c * torusVecL2Sq (E t) + c * torusL2Sq (torusDiv (E t)) by ring,
    show (1 / 2 : ℝ) * (torusL2Sq (z t) + torusVecL2Sq (v t) + lam ^ 2 * torusVecL2Sq (E t)) +
      (3 / 4 : ℝ) * (torusL2Sq (timeDeriv z t) + torusVecL2Sq (vecTimeDeriv v t) +
        lam ^ 2 * torusVecL2Sq (vecTimeDeriv E t)) +
      (w24 / 2) * (torusVecL2Sq (torusGrad (z t)) +
        (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ v t x k))) +
        torusVecL2Sq (E t) + lam ^ 2 * torusL2Sq (torusDiv (E t))) +
      w25 * (torusL2Sq (torusLaplacian (z t)) + torusVecL2Sq (torusVecLaplacian (v t)) +
        torusL2Sq (torusDiv (E t)) + lam ^ 2 * torusVecL2Sq (torusGrad (torusDiv (E t)))) +
      (w26 / 2) * (torusVecL2Sq (torusGrad (timeDeriv z t)) +
        lam ^ 2 * torusL2Sq (torusDiv (vecTimeDeriv E t)) +
        ∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv v t x k))) =
      (1 / 2 : ℝ) * torusL2Sq (z t) + (w24 / 2) * torusVecL2Sq (torusGrad (z t)) +
      w25 * torusL2Sq (torusLaplacian (z t)) + (3 / 4 : ℝ) * torusL2Sq (timeDeriv z t) +
      (w26 / 2) * torusVecL2Sq (torusGrad (timeDeriv z t)) + (1 / 2 : ℝ) * torusVecL2Sq (v t) +
      (w24 / 2) * (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ v t x k))) +
      w25 * torusVecL2Sq (torusVecLaplacian (v t)) +
      (3 / 4 : ℝ) * torusVecL2Sq (vecTimeDeriv v t) +
      (w26 / 2) * (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv v t x k))) +
      (1 / 2 : ℝ) * (lam ^ 2 * torusVecL2Sq (E t)) +
      (w24 / 2) * (lam ^ 2 * torusL2Sq (torusDiv (E t))) +
      w25 * (lam ^ 2 * torusVecL2Sq (torusGrad (torusDiv (E t)))) +
      (3 / 4 : ℝ) * (lam ^ 2 * torusVecL2Sq (vecTimeDeriv E t)) +
      (w26 / 2) * (lam ^ 2 * torusL2Sq (torusDiv (vecTimeDeriv E t))) +
      (w24 / 2) * torusVecL2Sq (E t) + w25 * torusL2Sq (torusDiv (E t)) by ring]

/-- Reassemble `cG * G^λ(s)` from the dissipation components of Lemmas 2.3 and 2.6. -/
theorem dissipation_from_components_le
    {lam cG w26 : ℝ} (hc1 : cG ≤ 1 / 2) (hc2 : cG ≤ w26)
    (z : ℝ → UnitAddTorus (Fin 3) → ℝ)
    (E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ) (s : ℝ) :
    cG * dissipationFunctional lam z E v s ≤
      (1 / 2 : ℝ) * torusVecL2Sq (vecTimeDeriv E s) +
      w26 * (torusL2Sq (torusLaplacian (timeDeriv z s)) +
        torusVecL2Sq (torusVecLaplacian (vecTimeDeriv v s)) +
        torusL2Sq (torusDiv (vecTimeDeriv E s)) +
        lam ^ 2 * torusVecL2Sq (torusGrad (torusDiv (vecTimeDeriv E s)))) := by
  have b1 := mul_le_mul_of_nonneg_right hc2 (torusL2Sq_nonneg (torusLaplacian (timeDeriv z s)))
  have b2 := mul_le_mul_of_nonneg_right hc2
    (torusVecL2Sq_nonneg (torusVecLaplacian (vecTimeDeriv v s)))
  have b3 := mul_le_mul_of_nonneg_right hc1 (torusVecL2Sq_nonneg (vecTimeDeriv E s))
  have b4 := mul_le_mul_of_nonneg_right hc2 (torusL2Sq_nonneg (torusDiv (vecTimeDeriv E s)))
  have b5 := mul_le_mul_of_nonneg_right hc2 (mul_nonneg (sq_nonneg lam)
    (torusVecL2Sq_nonneg (torusGrad (torusDiv (vecTimeDeriv E s)))))
  rw [dissipationFunctional_def]
  linarith [b1, b2, b3, b4, b5]

end LyapunovDissipationHelpers

end Papers.arxiv_0905_2893
