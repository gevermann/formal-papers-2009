module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fucai Li, "Quasineutral limit of the electro-diffusion model arising in Electrohydrodynamics",
arXiv:0905.2893 (v1), https://arxiv.org/abs/0905.2893v1 (J. Differential Equations 246 (2009),
3620-3641). Original paper copyright (c) 2009 Fucai Li, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_0905_2893.ElectroDiffusionSystem

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Weighted Lyapunov Functionals, Initial-Data Bounds, and Smooth 3D Torus Witness

This module formalizes the `λ`-weighted Sobolev and Lyapunov-dissipation energy functionals on
`UnitAddTorus (Fin 3)` for the quasineutral limit of the 3D electro-diffusion system, elliptic
equivalence between the Lyapunov functional `Γ^λ(t)` and the full weighted Sobolev norm
`‖(z̃^λ, √λ Ẽ^λ, ṽ^λ)(t)‖_{H²}² + ‖∂_t(z̃^λ, √λ Ẽ^λ, ṽ^λ)(t)‖_{H¹}² + ‖Ẽ^λ(t)‖_{H¹}²`,
control of the final quasineutral convergence error norm, the `O(λ²)` initial-data
bounds from well-prepared initial data (`n^λ_0 = n_0`, `p^λ_0 = p_0 + λ² div E_0`, `v^λ_0 = v_0`),
and an explicit nontrivial smooth 3D torus witness satisfying both the electro-diffusion and
quasineutral limit systems.

## Main declarations

* `Papers.arxiv_0905_2893.weightedNormSq`: full `λ`-weighted Sobolev norm square.
* `Papers.arxiv_0905_2893.lyapunovFunctional`: `λ`-weighted Lyapunov functional `Γ^λ(t)`.
* `Papers.arxiv_0905_2893.dissipationFunctional`: `λ`-weighted dissipation functional `G^λ(t)`.
* `Papers.arxiv_0905_2893.initReducedFunctional`: reduced initial functional `\bar{Γ}^λ(0)`.
* `Papers.arxiv_0905_2893.quasineutralErrorNorm`: full `λ`-weighted quasineutral error norm.
* `Papers.arxiv_0905_2893.lyapunov_equiv_weightedNormSq`:
  `1/2 * weightedNormSq ≤ Γ^λ ≤ 5 * weightedNormSq`.
* `Papers.arxiv_0905_2893.dissipation_high_order_z_bound`: bound on `∂_t z̃^λ` in `H²` and
  `∇∂_t z̃^λ` in `H¹`.
* `Papers.arxiv_0905_2893.dissipation_high_order_electric_bound`: bound on `λ ∂_t Ẽ^λ` in `H²`
and
  `λ div ∂_t Ẽ^λ` in `H¹`.
* `Papers.arxiv_0905_2893.quasineutralErrorNorm_le_of_lyapunov`: control of
`quasineutralErrorNorm`
  by `√Γ^λ + λ² √M`.
* `Papers.arxiv_0905_2893.errElectric_init_eq_zero`: `Ẽ^λ(0) = 0` from well-prepared initial
data.
* `Papers.arxiv_0905_2893.exists_initial_lyapunov_bounds`: `initReducedFunctional ≤ C₀ λ²` and
  `Γ^λ(0) ≤ C₀ λ²` for a constant `C₀ > 0` independent of `λ` and the `λ`-solution.
* `Papers.arxiv_0905_2893.exists_nontrivial_smooth_witness`: explicit smooth non-constant 3D torus
  solution witness.

## Source correspondence

* `main.tex` (`arXiv:0905.2893v1`):
  * Eqs. (1.16), (1.17), (2.11):
    `Papers.arxiv_0905_2893.lyapunovFunctional`, `Papers.arxiv_0905_2893.dissipationFunctional`,
    `Papers.arxiv_0905_2893.weightedNormSq`,
    `Papers.arxiv_0905_2893.lyapunov_equiv_weightedNormSq`
  * Eqs. (3.7), (3.9), (3.10):
    `Papers.arxiv_0905_2893.initReducedFunctional`,
    `Papers.arxiv_0905_2893.errElectric_init_eq_zero`,
    `Papers.arxiv_0905_2893.exists_initial_lyapunov_bounds`
  * Eq. (1.15): `Papers.arxiv_0905_2893.quasineutralErrorNorm`,
    `Papers.arxiv_0905_2893.quasineutralErrorNorm_le_of_lyapunov`
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology TauCeti.UnitAddTorus
open scoped ContDiff Real

namespace Papers.arxiv_0905_2893

/-! ### 1. Weighted Sobolev Norm, Lyapunov Functional, and Dissipation Functional -/

section WeightedEnergyFunctionals

/-- Full `λ`-weighted Sobolev norm square at time `t`:
`‖z(t)‖_{H²}² + λ² ‖E(t)‖_{H²}² + ‖v(t)‖_{H²}² + ‖∂_t z(t)‖_{H¹}² + λ² ‖∂_t E(t)‖_{H¹}²`
`+ ‖∂_t v(t)‖_{H¹}² + ‖E(t)‖_{H¹}²`. -/
def weightedNormSq (lam : ℝ) (z : ℝ → UnitAddTorus (Fin 3) → ℝ)
    (E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ) (t : ℝ) : ℝ :=
  torusH2Sq (z t) + lam ^ 2 * torusVecH2Sq (E t) + torusVecH2Sq (v t) +
    torusH1Sq (timeDeriv z t) + lam ^ 2 * torusVecH1Sq (vecTimeDeriv E t) +
    torusVecH1Sq (vecTimeDeriv v t) + torusVecH1Sq (E t)

theorem weightedNormSq_def (lam : ℝ) (z : ℝ → UnitAddTorus (Fin 3) → ℝ)
    (E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ) (t : ℝ) :
    weightedNormSq lam z E v t =
      torusH2Sq (z t) + lam ^ 2 * torusVecH2Sq (E t) + torusVecH2Sq (v t) +
        torusH1Sq (timeDeriv z t) + lam ^ 2 * torusVecH1Sq (vecTimeDeriv E t) +
        torusVecH1Sq (vecTimeDeriv v t) + torusVecH1Sq (E t) := by rfl

theorem weightedNormSq_nonneg (lam : ℝ) (z : ℝ → UnitAddTorus (Fin 3) → ℝ)
    (E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ) (t : ℝ) :
    0 ≤ weightedNormSq lam z E v t := by
  rw [weightedNormSq_def]
  have := torusH2Sq_nonneg (z t); have := mul_nonneg (sq_nonneg lam) (torusVecH2Sq_nonneg (E t))
  have := torusVecH2Sq_nonneg (v t); have := torusH1Sq_nonneg (timeDeriv z t)
  have := mul_nonneg (sq_nonneg lam) (torusVecH1Sq_nonneg (vecTimeDeriv E t))
  have := torusVecH1Sq_nonneg (vecTimeDeriv v t); have := torusVecH1Sq_nonneg (E t)
  linarith

/-- `λ`-weighted Lyapunov functional `Γ^λ(t)`. -/
def lyapunovFunctional (lam : ℝ) (z : ℝ → UnitAddTorus (Fin 3) → ℝ)
    (E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ) (t : ℝ) : ℝ :=
  (torusL2Sq (z t) + torusVecL2Sq (torusGrad (z t)) + torusL2Sq (torusLaplacian (z t)) +
      torusL2Sq (timeDeriv z t) + torusVecL2Sq (torusGrad (timeDeriv z t))) +
    (torusVecL2Sq (v t) + (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ v t x k))) +
      torusVecL2Sq (torusVecLaplacian (v t)) + torusVecL2Sq (vecTimeDeriv v t) +
      (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv v t x k)))) +
    lam ^ 2 * (torusVecL2Sq (E t) + torusL2Sq (torusDiv (E t)) +
      torusVecL2Sq (torusGrad (torusDiv (E t))) + torusVecL2Sq (vecTimeDeriv E t) +
      torusL2Sq (torusDiv (vecTimeDeriv E t))) +
    (torusVecL2Sq (E t) + torusL2Sq (torusDiv (E t)))

theorem lyapunovFunctional_def (lam : ℝ) (z : ℝ → UnitAddTorus (Fin 3) → ℝ)
    (E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ) (t : ℝ) :
    lyapunovFunctional lam z E v t =
      (torusL2Sq (z t) + torusVecL2Sq (torusGrad (z t)) + torusL2Sq (torusLaplacian (z t)) +
          torusL2Sq (timeDeriv z t) + torusVecL2Sq (torusGrad (timeDeriv z t))) +
        (torusVecL2Sq (v t) + (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ v t x k))) +
          torusVecL2Sq (torusVecLaplacian (v t)) + torusVecL2Sq (vecTimeDeriv v t) +
          (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv v t x k)))) +
        lam ^ 2 * (torusVecL2Sq (E t) + torusL2Sq (torusDiv (E t)) +
          torusVecL2Sq (torusGrad (torusDiv (E t))) + torusVecL2Sq (vecTimeDeriv E t) +
          torusL2Sq (torusDiv (vecTimeDeriv E t))) +
        (torusVecL2Sq (E t) + torusL2Sq (torusDiv (E t))) := by rfl

theorem lyapunovFunctional_nonneg (lam : ℝ) (z : ℝ → UnitAddTorus (Fin 3) → ℝ)
    (E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ) (t : ℝ) :
    0 ≤ lyapunovFunctional lam z E v t := by
  rw [lyapunovFunctional_def]
  have := torusL2Sq_nonneg (z t); have := torusVecL2Sq_nonneg (torusGrad (z t))
  have := torusL2Sq_nonneg (torusLaplacian (z t)); have := torusL2Sq_nonneg (timeDeriv z t)
  have := torusVecL2Sq_nonneg (torusGrad (timeDeriv z t)); have := torusVecL2Sq_nonneg (v t)
  have : 0 ≤ ∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ v t x k)) :=
    Finset.sum_nonneg fun _ _ ↦ torusVecL2Sq_nonneg _
  have := torusVecL2Sq_nonneg (torusVecLaplacian (v t))
  have := torusVecL2Sq_nonneg (vecTimeDeriv v t)
  have : 0 ≤ ∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv v t x k)) :=
    Finset.sum_nonneg fun _ _ ↦ torusVecL2Sq_nonneg _
  have : 0 ≤ lam ^ 2 * (torusVecL2Sq (E t) + torusL2Sq (torusDiv (E t)) +
      torusVecL2Sq (torusGrad (torusDiv (E t))) + torusVecL2Sq (vecTimeDeriv E t) +
      torusL2Sq (torusDiv (vecTimeDeriv E t))) := by
    refine mul_nonneg (sq_nonneg _) ?_
    linarith [torusVecL2Sq_nonneg (E t), torusL2Sq_nonneg (torusDiv (E t)),
      torusVecL2Sq_nonneg (torusGrad (torusDiv (E t))),
      torusVecL2Sq_nonneg (vecTimeDeriv E t), torusL2Sq_nonneg (torusDiv (vecTimeDeriv E t))]
  have := torusVecL2Sq_nonneg (E t); have := torusL2Sq_nonneg (torusDiv (E t))
  linarith

/-- Continuity of `t ↦ lyapunovFunctional lam z E v t` on `[0, T]` for `0 ≤ T < TMax`. -/
theorem continuousOn_lyapunovFunctional {TMax : WithTop ℝ} {T : ℝ}
    (hT0 : 0 ≤ T) (hT : (T : WithTop ℝ) < TMax) (lam : ℝ)
    {z : ℝ → UnitAddTorus (Fin 3) → ℝ} {E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hz : IsSmoothOnTimeTorus TMax z) (hE : IsSmoothVecOnTimeTorus TMax E)
    (hv : IsSmoothVecOnTimeTorus TMax v) :
    ContinuousOn (lyapunovFunctional lam z E v) (Set.Icc 0 T) := by
  have hv' := (isSmoothVecOnTimeTorus_iff TMax v).1 hv
  have hvt' := (isSmoothVecOnTimeTorus_iff TMax (vecTimeDeriv v)).1 hv.vecTimeDeriv
  have hzPart : ContinuousOn (fun t ↦
      torusL2Sq (z t) + torusVecL2Sq (torusGrad (z t)) + torusL2Sq (torusLaplacian (z t)) +
      torusL2Sq (timeDeriv z t) + torusVecL2Sq (torusGrad (timeDeriv z t))) (Set.Icc 0 T) :=
    ((((continuousOn_torusL2Sq hT0 hT hz).add
      (continuousOn_torusVecL2Sq hT0 hT hz.torusGrad)).add
      (continuousOn_torusL2Sq hT0 hT hz.torusLaplacian)).add
      (continuousOn_torusL2Sq hT0 hT hz.timeDeriv)).add
      (continuousOn_torusVecL2Sq hT0 hT hz.timeDeriv.torusGrad)
  have hvPart : ContinuousOn (fun t ↦
      torusVecL2Sq (v t) + (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ v t x k))) +
      torusVecL2Sq (torusVecLaplacian (v t)) + torusVecL2Sq (vecTimeDeriv v t) +
      (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv v t x k)))) (Set.Icc 0 T) :=
    ((((continuousOn_torusVecL2Sq hT0 hT hv).add
      (continuousOn_finsetSum Finset.univ fun k _ ↦
        continuousOn_torusVecL2Sq hT0 hT (hv' k).torusGrad)).add
      (continuousOn_torusVecL2Sq hT0 hT hv.torusVecLaplacian)).add
      (continuousOn_torusVecL2Sq hT0 hT hv.vecTimeDeriv)).add
      (continuousOn_finsetSum Finset.univ fun k _ ↦
        continuousOn_torusVecL2Sq hT0 hT (hvt' k).torusGrad)
  have hEPart : ContinuousOn (fun t ↦
      lam ^ 2 * (torusVecL2Sq (E t) + torusL2Sq (torusDiv (E t)) +
        torusVecL2Sq (torusGrad (torusDiv (E t))) + torusVecL2Sq (vecTimeDeriv E t) +
        torusL2Sq (torusDiv (vecTimeDeriv E t)))) (Set.Icc 0 T) :=
    continuousOn_const.mul
      (((((continuousOn_torusVecL2Sq hT0 hT hE).add
        (continuousOn_torusL2Sq hT0 hT hE.torusDiv)).add
        (continuousOn_torusVecL2Sq hT0 hT hE.torusDiv.torusGrad)).add
        (continuousOn_torusVecL2Sq hT0 hT hE.vecTimeDeriv)).add
        (continuousOn_torusL2Sq hT0 hT hE.vecTimeDeriv.torusDiv))
  have hELow : ContinuousOn (fun t ↦ torusVecL2Sq (E t) + torusL2Sq (torusDiv (E t)))
      (Set.Icc 0 T) :=
    (continuousOn_torusVecL2Sq hT0 hT hE).add (continuousOn_torusL2Sq hT0 hT hE.torusDiv)
  have hfun : lyapunovFunctional lam z E v = fun t ↦
      (torusL2Sq (z t) + torusVecL2Sq (torusGrad (z t)) + torusL2Sq (torusLaplacian (z t)) +
        torusL2Sq (timeDeriv z t) + torusVecL2Sq (torusGrad (timeDeriv z t))) +
      (torusVecL2Sq (v t) + (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ v t x k))) +
        torusVecL2Sq (torusVecLaplacian (v t)) + torusVecL2Sq (vecTimeDeriv v t) +
        (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv v t x k)))) +
      lam ^ 2 * (torusVecL2Sq (E t) + torusL2Sq (torusDiv (E t)) +
        torusVecL2Sq (torusGrad (torusDiv (E t))) + torusVecL2Sq (vecTimeDeriv E t) +
        torusL2Sq (torusDiv (vecTimeDeriv E t))) +
      (torusVecL2Sq (E t) + torusL2Sq (torusDiv (E t))) := rfl
  rw [hfun]
  exact ((hzPart.add hvPart).add hEPart).add hELow

/-- `λ`-weighted dissipation functional `G^λ(t)`:
`‖Δ(∂_t z)(t)‖² + ‖Δ(∂_t v)(t)‖² + ‖∂_t E(t)‖² + ‖div (∂_t E)(t)‖² + λ² ‖∇ div (∂_t E)(t)‖²`. -/
def dissipationFunctional (lam : ℝ) (z : ℝ → UnitAddTorus (Fin 3) → ℝ)
    (E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ) (t : ℝ) : ℝ :=
  torusL2Sq (torusLaplacian (timeDeriv z t)) +
    torusVecL2Sq (torusVecLaplacian (vecTimeDeriv v t)) +
    torusVecL2Sq (vecTimeDeriv E t) +
    torusL2Sq (torusDiv (vecTimeDeriv E t)) +
    lam ^ 2 * torusVecL2Sq (torusGrad (torusDiv (vecTimeDeriv E t)))

theorem dissipationFunctional_def (lam : ℝ) (z : ℝ → UnitAddTorus (Fin 3) → ℝ)
    (E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ) (t : ℝ) :
    dissipationFunctional lam z E v t =
      torusL2Sq (torusLaplacian (timeDeriv z t)) +
        torusVecL2Sq (torusVecLaplacian (vecTimeDeriv v t)) +
        torusVecL2Sq (vecTimeDeriv E t) +
        torusL2Sq (torusDiv (vecTimeDeriv E t)) +
        lam ^ 2 * torusVecL2Sq (torusGrad (torusDiv (vecTimeDeriv E t))) := by rfl

theorem dissipationFunctional_nonneg (lam : ℝ) (z : ℝ → UnitAddTorus (Fin 3) → ℝ)
    (E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ) (t : ℝ) :
    0 ≤ dissipationFunctional lam z E v t := by
  rw [dissipationFunctional_def]
  have := torusL2Sq_nonneg (torusLaplacian (timeDeriv z t))
  have := torusVecL2Sq_nonneg (torusVecLaplacian (vecTimeDeriv v t))
  have := torusVecL2Sq_nonneg (vecTimeDeriv E t)
  have := torusL2Sq_nonneg (torusDiv (vecTimeDeriv E t))
  have := mul_nonneg (sq_nonneg lam)
    (torusVecL2Sq_nonneg (torusGrad (torusDiv (vecTimeDeriv E t))))
  linarith

/-- Continuity of `t ↦ dissipationFunctional lam z E v t` on `[0, T]` for `0 ≤ T < TMax`. -/
theorem continuousOn_dissipationFunctional {TMax : WithTop ℝ} {T : ℝ}
    (hT0 : 0 ≤ T) (hT : (T : WithTop ℝ) < TMax) (lam : ℝ)
    {z : ℝ → UnitAddTorus (Fin 3) → ℝ} {E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hz : IsSmoothOnTimeTorus TMax z) (hE : IsSmoothVecOnTimeTorus TMax E)
    (hv : IsSmoothVecOnTimeTorus TMax v) :
    ContinuousOn (dissipationFunctional lam z E v) (Set.Icc 0 T) := by
  have hfun : dissipationFunctional lam z E v = fun t ↦
      torusL2Sq (torusLaplacian (timeDeriv z t)) +
        torusVecL2Sq (torusVecLaplacian (vecTimeDeriv v t)) +
        torusVecL2Sq (vecTimeDeriv E t) +
        torusL2Sq (torusDiv (vecTimeDeriv E t)) +
        lam ^ 2 * torusVecL2Sq (torusGrad (torusDiv (vecTimeDeriv E t))) := rfl
  rw [hfun]
  exact ((((continuousOn_torusL2Sq hT0 hT hz.timeDeriv.torusLaplacian).add
    (continuousOn_torusVecL2Sq hT0 hT hv.vecTimeDeriv.torusVecLaplacian)).add
    (continuousOn_torusVecL2Sq hT0 hT hE.vecTimeDeriv)).add
    (continuousOn_torusL2Sq hT0 hT hE.vecTimeDeriv.torusDiv)).add
    (continuousOn_const.mul
      (continuousOn_torusVecL2Sq hT0 hT hE.vecTimeDeriv.torusDiv.torusGrad))

/-- Reduced initial functional `\bar{Γ}^λ(0)`. -/
def initReducedFunctional (lam : ℝ) (z : ℝ → UnitAddTorus (Fin 3) → ℝ)
    (E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ) : ℝ :=
  torusL2Sq (z 0) + torusVecL2Sq (v 0) + lam ^ 2 * torusVecL2Sq (E 0) +
    torusL2Sq (timeDeriv z 0) + torusVecL2Sq (vecTimeDeriv v 0) +
    lam ^ 2 * torusVecL2Sq (vecTimeDeriv E 0) +
    torusVecL2Sq (torusGrad (timeDeriv z 0)) +
    lam ^ 2 * torusL2Sq (torusDiv (vecTimeDeriv E 0)) +
    (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv v 0 x k)))

theorem initReducedFunctional_def (lam : ℝ) (z : ℝ → UnitAddTorus (Fin 3) → ℝ)
    (E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ) :
    initReducedFunctional lam z E v =
      torusL2Sq (z 0) + torusVecL2Sq (v 0) + lam ^ 2 * torusVecL2Sq (E 0) +
        torusL2Sq (timeDeriv z 0) + torusVecL2Sq (vecTimeDeriv v 0) +
        lam ^ 2 * torusVecL2Sq (vecTimeDeriv E 0) +
        torusVecL2Sq (torusGrad (timeDeriv z 0)) +
        lam ^ 2 * torusL2Sq (torusDiv (vecTimeDeriv E 0)) +
        (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv v 0 x k))) := by rfl

theorem initReducedFunctional_nonneg (lam : ℝ) (z : ℝ → UnitAddTorus (Fin 3) → ℝ)
    (E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ) :
    0 ≤ initReducedFunctional lam z E v := by
  rw [initReducedFunctional_def]
  have := torusL2Sq_nonneg (z 0); have := torusVecL2Sq_nonneg (v 0)
  have := mul_nonneg (sq_nonneg lam) (torusVecL2Sq_nonneg (E 0))
  have := torusL2Sq_nonneg (timeDeriv z 0); have := torusVecL2Sq_nonneg (vecTimeDeriv v 0)
  have := mul_nonneg (sq_nonneg lam) (torusVecL2Sq_nonneg (vecTimeDeriv E 0))
  have := torusVecL2Sq_nonneg (torusGrad (timeDeriv z 0))
  have := mul_nonneg (sq_nonneg lam) (torusL2Sq_nonneg (torusDiv (vecTimeDeriv E 0)))
  have : 0 ≤ ∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv v 0 x k)) :=
    Finset.sum_nonneg fun _ _ ↦ torusVecL2Sq_nonneg _
  linarith

/-- Full `λ`-weighted quasineutral convergence error norm at time `t`:
`‖(ñ^λ, p̃^λ, Ẽ^λ, ṽ^λ)(t)‖_{H¹} + ‖(∂_t ñ^λ, ∂_t p̃^λ, ∂_t ṽ^λ)(t)‖_{L²}`
`+ λ ‖Ẽ^λ(t)‖_{H²} + λ ‖∂_t Ẽ^λ(t)‖_{H¹}`. -/
def quasineutralErrorNorm (lam : ℝ) (nLam pLam n p : ℝ → UnitAddTorus (Fin 3) → ℝ)
    (ELam vLam E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (torusH1Sq (errScalar nLam n t) + torusH1Sq (errScalar pLam p t) +
      torusVecH1Sq (errVec ELam E t) + torusVecH1Sq (errVec vLam v t)) +
    Real.sqrt (torusL2Sq (timeDeriv (errScalar nLam n) t) +
      torusL2Sq (timeDeriv (errScalar pLam p) t) +
      torusVecL2Sq (vecTimeDeriv (errVec vLam v) t)) +
    lam * torusVecH2Norm (errVec ELam E t) +
    lam * torusVecH1Norm (vecTimeDeriv (errVec ELam E) t)

theorem quasineutralErrorNorm_def (lam : ℝ) (nLam pLam n p : ℝ → UnitAddTorus (Fin 3) → ℝ)
    (ELam vLam E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ) (t : ℝ) :
    quasineutralErrorNorm lam nLam pLam n p ELam vLam E v t =
      Real.sqrt (torusH1Sq (errScalar nLam n t) + torusH1Sq (errScalar pLam p t) +
          torusVecH1Sq (errVec ELam E t) + torusVecH1Sq (errVec vLam v t)) +
        Real.sqrt (torusL2Sq (timeDeriv (errScalar nLam n) t) +
          torusL2Sq (timeDeriv (errScalar pLam p) t) +
          torusVecL2Sq (vecTimeDeriv (errVec vLam v) t)) +
        lam * torusVecH2Norm (errVec ELam E t) +
        lam * torusVecH1Norm (vecTimeDeriv (errVec ELam E) t) := by rfl

/-- Exact algebraic equivalence between `lyapunovFunctional` and `weightedNormSq` when
`E(t) = -∇Φ(t)` and `∂_t E(t) = -∇(∂_t Φ(t))` on `UnitAddTorus (Fin 3)`. -/
theorem lyapunov_equiv_weightedNormSq
    {lam : ℝ} {z : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ} {t : ℝ}
    {φ ψ : UnitAddTorus (Fin 3) → ℝ}
    (hz : IsSmoothTorus (z t)) (hv : IsSmoothTorusVec (v t))
    (hφ : IsSmoothTorus φ) (hψ : IsSmoothTorus ψ)
    (hE_eq : ∀ x j, E t x j = -torusGrad φ x j)
    (hEt_eq : ∀ x j, vecTimeDeriv E t x j = -torusGrad ψ x j) :
    (1 / 2 : ℝ) * weightedNormSq lam z E v t ≤ lyapunovFunctional lam z E v t ∧
      lyapunovFunctional lam z E v t ≤ 5 * weightedNormSq lam z E v t := by
  have hE_fun : E t = fun x j ↦ -torusGrad φ x j := funext fun x ↦ funext fun j ↦ hE_eq x j
  have hEt_fun : vecTimeDeriv E t = fun x j ↦ -torusGrad ψ x j :=
    funext fun x ↦ funext fun j ↦ hEt_eq x j
  have hEH1 : torusVecH1Sq (E t) = torusVecL2Sq (E t) + torusL2Sq (torusDiv (E t)) := by
    rw [hE_fun]; exact torusVecH1Sq_neg_grad_eq hφ
  have hEH2 : torusVecH2Sq (E t) = torusVecL2Sq (E t) + torusH1Sq (torusDiv (E t)) := by
    rw [hE_fun]; exact torusVecH2Sq_neg_grad_eq hφ
  have hEtH1 : torusVecH1Sq (vecTimeDeriv E t) =
      torusVecL2Sq (vecTimeDeriv E t) + torusL2Sq (torusDiv (vecTimeDeriv E t)) := by
    rw [hEt_fun]; exact torusVecH1Sq_neg_grad_eq hψ
  -- Bounds on z terms
  have hz_h2 := torusH2Sq_le_two_mul_l2_add_laplacian hz
  have hz_lap := torusL2Sq_laplacian_le_three_mul_torusH2Sq hz
  have hz_h1 : torusH1Sq (z t) ≤ torusH2Sq (z t) := torusH1Sq_le_torusH2Sq (z t)
  have hz_l2 : torusL2Sq (z t) ≤ torusH2Sq (z t) := (torusL2Sq_le_torusH1Sq (z t)).trans hz_h1
  have hz_grad : torusVecL2Sq (torusGrad (z t)) ≤ torusH2Sq (z t) :=
    (torusVecL2Sq_grad_le_torusH1Sq (z t)).trans hz_h1
  have hz_lower : (1 / 2 : ℝ) * torusH2Sq (z t) ≤
      torusL2Sq (z t) + torusVecL2Sq (torusGrad (z t)) + torusL2Sq (torusLaplacian (z t)) := by
    linarith [torusVecL2Sq_nonneg (torusGrad (z t))]
  have hz_upper :
      torusL2Sq (z t) + torusVecL2Sq (torusGrad (z t)) + torusL2Sq (torusLaplacian (z t)) ≤
        5 * torusH2Sq (z t) := by linarith
  -- Bounds on v terms
  have hv_h2 := torusVecH2Sq_le_two_mul_l2_add_laplacian hv
  have hv_lap : torusVecL2Sq (torusVecLaplacian (v t)) ≤ 3 * torusVecH2Sq (v t) := by
    rw [torusVecL2Sq_def, torusVecH2Sq_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hcomp : (fun x ↦ torusVecLaplacian (v t) x k) = torusLaplacian (fun x ↦ v t x k) :=
      funext fun x ↦ torusVecLaplacian_apply (v t) x k
    rw [hcomp]
    exact torusL2Sq_laplacian_le_three_mul_torusH2Sq ((isSmoothTorusVec_iff _).1 hv k)
  have hv_h1 : torusVecH1Sq (v t) ≤ torusVecH2Sq (v t) := torusVecH1Sq_le_torusVecH2Sq (v t)
  have hv_l2 : torusVecL2Sq (v t) ≤ torusVecH2Sq (v t) :=
    (torusVecL2Sq_le_torusVecH1Sq (v t)).trans hv_h1
  have hv_grad_eq : ∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ v t x k)) ≤
      torusVecH1Sq (v t) := by
    rw [torusVecH1Sq_def]
    exact Finset.sum_le_sum fun k _ ↦ torusVecL2Sq_grad_le_torusH1Sq (fun x ↦ v t x k)
  have hv_grad : ∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ v t x k)) ≤ torusVecH2Sq (v t) :=
    hv_grad_eq.trans hv_h1
  have hv_lower : (1 / 2 : ℝ) * torusVecH2Sq (v t) ≤
      torusVecL2Sq (v t) + (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ v t x k))) +
        torusVecL2Sq (torusVecLaplacian (v t)) := by
    have hg : 0 ≤ ∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ v t x k)) :=
      Finset.sum_nonneg fun _ _ ↦ torusVecL2Sq_nonneg _
    linarith
  have hv_upper :
      torusVecL2Sq (v t) + (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ v t x k))) +
        torusVecL2Sq (torusVecLaplacian (v t)) ≤ 5 * torusVecH2Sq (v t) := by linarith
  -- Exact identity for z_t, v_t, and E terms
  have hzt_eq : torusH1Sq (timeDeriv z t) =
      torusL2Sq (timeDeriv z t) + torusVecL2Sq (torusGrad (timeDeriv z t)) :=
    torusH1Sq_def (timeDeriv z t)
  have hvt_eq : torusVecH1Sq (vecTimeDeriv v t) = torusVecL2Sq (vecTimeDeriv v t) +
      ∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv v t x k)) := by
    rw [torusVecH1Sq_def, torusVecL2Sq_def]; simp_rw [torusH1Sq_def]; exact Finset.sum_add_distrib
  have hE_comb :
      lam ^ 2 * torusVecH2Sq (E t) + lam ^ 2 * torusVecH1Sq (vecTimeDeriv E t) =
        lam ^ 2 * (torusVecL2Sq (E t) + torusL2Sq (torusDiv (E t)) +
          torusVecL2Sq (torusGrad (torusDiv (E t))) + torusVecL2Sq (vecTimeDeriv E t) +
          torusL2Sq (torusDiv (vecTimeDeriv E t))) := by
    rw [hEH2, hEtH1, torusH1Sq_def (torusDiv (E t))]; ring
  have hzt_nn := torusH1Sq_nonneg (timeDeriv z t)
  have hvt_nn := torusVecH1Sq_nonneg (vecTimeDeriv v t)
  have hEH1_nn := torusVecH1Sq_nonneg (E t)
  have hE_comb_nn : 0 ≤ lam ^ 2 * torusVecH2Sq (E t) + lam ^ 2 * torusVecH1Sq (vecTimeDeriv E t) :=
    add_nonneg (mul_nonneg (sq_nonneg _) (torusVecH2Sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (torusVecH1Sq_nonneg _))
  rw [weightedNormSq_def, lyapunovFunctional_def]
  have hlyap_eq :
      (torusL2Sq (z t) + torusVecL2Sq (torusGrad (z t)) + torusL2Sq (torusLaplacian (z t)) +
          torusL2Sq (timeDeriv z t) + torusVecL2Sq (torusGrad (timeDeriv z t))) +
        (torusVecL2Sq (v t) + (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ v t x k))) +
          torusVecL2Sq (torusVecLaplacian (v t)) + torusVecL2Sq (vecTimeDeriv v t) +
          (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv v t x k)))) +
        lam ^ 2 * (torusVecL2Sq (E t) + torusL2Sq (torusDiv (E t)) +
          torusVecL2Sq (torusGrad (torusDiv (E t))) + torusVecL2Sq (vecTimeDeriv E t) +
          torusL2Sq (torusDiv (vecTimeDeriv E t))) +
        (torusVecL2Sq (E t) + torusL2Sq (torusDiv (E t))) =
      (torusL2Sq (z t) + torusVecL2Sq (torusGrad (z t)) + torusL2Sq (torusLaplacian (z t))) +
        torusH1Sq (timeDeriv z t) + (torusVecL2Sq (v t) +
          (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ v t x k))) +
          torusVecL2Sq (torusVecLaplacian (v t))) + torusVecH1Sq (vecTimeDeriv v t) +
        (lam ^ 2 * torusVecH2Sq (E t) + lam ^ 2 * torusVecH1Sq (vecTimeDeriv E t)) +
        torusVecH1Sq (E t) := by rw [hE_comb, hzt_eq, hvt_eq, hEH1]; ring
  rw [hlyap_eq]; constructor <;> linarith

/-- Control of `(‖∂_t z‖²_{H²} + ‖∇ ∂_t z‖²_{H¹} + ‖∂_t E‖²_{H¹} + ‖div ∂_t E‖²)` by
`lyapunovFunctional` + `dissipationFunctional` for gradient fields `∂_t E = -∇ψ`. -/
theorem dissipation_high_order_z_bound
    {lam : ℝ} {z : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ} {t : ℝ}
    {ψ : UnitAddTorus (Fin 3) → ℝ}
    (hzt : IsSmoothTorus (timeDeriv z t)) (hψ : IsSmoothTorus ψ)
    (hEt_eq : ∀ x j, vecTimeDeriv E t x j = -torusGrad ψ x j) :
    torusH2Sq (timeDeriv z t) + torusVecH1Sq (torusGrad (timeDeriv z t)) +
      torusVecH1Sq (vecTimeDeriv E t) + torusL2Sq (torusDiv (vecTimeDeriv E t)) ≤
        4 * lyapunovFunctional lam z E v t + 4 * dissipationFunctional lam z E v t := by
  have hEt_fun : vecTimeDeriv E t = fun x j ↦ -torusGrad ψ x j :=
    funext fun x ↦ funext fun j ↦ hEt_eq x j
  have hEtH1 : torusVecH1Sq (vecTimeDeriv E t) =
      torusVecL2Sq (vecTimeDeriv E t) + torusL2Sq (torusDiv (vecTimeDeriv E t)) := by
    rw [hEt_fun]; exact torusVecH1Sq_neg_grad_eq hψ
  have hzt_h2 := torusH2Sq_le_two_mul_l2_add_laplacian hzt
  have hgrad_zt : torusVecH1Sq (torusGrad (timeDeriv z t)) ≤ torusH2Sq (timeDeriv z t) := by
    rw [torusVecH1Sq_def, torusH2Sq_def, torusH1Sq_def, torusVecL2Sq_def]
    simp_rw [torusH1Sq_def, torusVecL2Sq_def, torusGrad_apply]
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    linarith [torusL2Sq_nonneg (timeDeriv z t)]
  have := torusL2Sq_nonneg (z t); have := torusVecL2Sq_nonneg (torusGrad (z t))
  have := torusL2Sq_nonneg (torusLaplacian (z t)); have := torusL2Sq_nonneg (timeDeriv z t)
  have := torusVecL2Sq_nonneg (torusGrad (timeDeriv z t)); have := torusVecL2Sq_nonneg (v t)
  have : 0 ≤ ∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ v t x k)) :=
    Finset.sum_nonneg fun _ _ ↦ torusVecL2Sq_nonneg _
  have := torusVecL2Sq_nonneg (torusVecLaplacian (v t))
  have := torusVecL2Sq_nonneg (vecTimeDeriv v t)
  have : 0 ≤ ∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv v t x k)) :=
    Finset.sum_nonneg fun _ _ ↦ torusVecL2Sq_nonneg _
  have : 0 ≤ lam ^ 2 * (torusVecL2Sq (E t) + torusL2Sq (torusDiv (E t)) +
      torusVecL2Sq (torusGrad (torusDiv (E t))) + torusVecL2Sq (vecTimeDeriv E t) +
      torusL2Sq (torusDiv (vecTimeDeriv E t))) := by
    refine mul_nonneg (sq_nonneg _) ?_
    linarith [torusVecL2Sq_nonneg (E t), torusL2Sq_nonneg (torusDiv (E t)),
      torusVecL2Sq_nonneg (torusGrad (torusDiv (E t))),
      torusVecL2Sq_nonneg (vecTimeDeriv E t), torusL2Sq_nonneg (torusDiv (vecTimeDeriv E t))]
  have := torusVecL2Sq_nonneg (E t); have := torusL2Sq_nonneg (torusDiv (E t))
  have := torusL2Sq_nonneg (torusLaplacian (timeDeriv z t))
  have := torusVecL2Sq_nonneg (torusVecLaplacian (vecTimeDeriv v t))
  have := torusVecL2Sq_nonneg (vecTimeDeriv E t)
  have := torusL2Sq_nonneg (torusDiv (vecTimeDeriv E t))
  have := mul_nonneg (sq_nonneg lam)
    (torusVecL2Sq_nonneg (torusGrad (torusDiv (vecTimeDeriv E t))))
  rw [lyapunovFunctional_def, dissipationFunctional_def, hEtH1]
  linarith

/-- Control of `λ² (‖∂_t E‖²_{H²} + ‖div ∂_t E‖²_{H¹} + ‖∇ div ∂_t E‖²)` by
`(2 λ² + 3) * dissipationFunctional` for gradient fields `∂_t E = -∇ψ`. -/
theorem dissipation_high_order_electric_bound
    {lam : ℝ} {z : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ} {t : ℝ}
    {ψ : UnitAddTorus (Fin 3) → ℝ}
    (hψ : IsSmoothTorus ψ)
    (hEt_eq : ∀ x j, vecTimeDeriv E t x j = -torusGrad ψ x j) :
    lam ^ 2 * (torusVecH2Sq (vecTimeDeriv E t) + torusH1Sq (torusDiv (vecTimeDeriv E t)) +
        torusVecL2Sq (torusGrad (torusDiv (vecTimeDeriv E t)))) ≤
      (2 * lam ^ 2 + 3) * dissipationFunctional lam z E v t := by
  have hEt_fun : vecTimeDeriv E t = fun x j ↦ -torusGrad ψ x j :=
    funext fun x ↦ funext fun j ↦ hEt_eq x j
  have hEtH2 : torusVecH2Sq (vecTimeDeriv E t) =
      torusVecL2Sq (vecTimeDeriv E t) + torusH1Sq (torusDiv (vecTimeDeriv E t)) := by
    rw [hEt_fun]; exact torusVecH2Sq_neg_grad_eq hψ
  rw [hEtH2, torusH1Sq_def (torusDiv (vecTimeDeriv E t)), dissipationFunctional_def]
  have h1 := torusL2Sq_nonneg (torusLaplacian (timeDeriv z t))
  have h2 := torusVecL2Sq_nonneg (torusVecLaplacian (vecTimeDeriv v t))
  have h3 := torusVecL2Sq_nonneg (vecTimeDeriv E t)
  have h4 := torusL2Sq_nonneg (torusDiv (vecTimeDeriv E t))
  have h5 := torusVecL2Sq_nonneg (torusGrad (torusDiv (vecTimeDeriv E t)))
  have hlam := sq_nonneg lam
  have hmain : lam ^ 2 * (torusVecL2Sq (vecTimeDeriv E t) +
        (torusL2Sq (torusDiv (vecTimeDeriv E t)) +
          torusVecL2Sq (torusGrad (torusDiv (vecTimeDeriv E t)))) +
        (torusL2Sq (torusDiv (vecTimeDeriv E t)) +
          torusVecL2Sq (torusGrad (torusDiv (vecTimeDeriv E t)))) +
        torusVecL2Sq (torusGrad (torusDiv (vecTimeDeriv E t)))) =
      lam ^ 2 * torusVecL2Sq (vecTimeDeriv E t) +
        2 * lam ^ 2 * torusL2Sq (torusDiv (vecTimeDeriv E t)) +
        3 * (lam ^ 2 * torusVecL2Sq (torusGrad (torusDiv (vecTimeDeriv E t)))) := by ring
  have hrhs : (2 * lam ^ 2 + 3) * (torusL2Sq (torusLaplacian (timeDeriv z t)) +
        torusVecL2Sq (torusVecLaplacian (vecTimeDeriv v t)) +
        torusVecL2Sq (vecTimeDeriv E t) + torusL2Sq (torusDiv (vecTimeDeriv E t)) +
        lam ^ 2 * torusVecL2Sq (torusGrad (torusDiv (vecTimeDeriv E t)))) =
      (2 * lam ^ 2 + 3) * (torusL2Sq (torusLaplacian (timeDeriv z t)) +
        torusVecL2Sq (torusVecLaplacian (vecTimeDeriv v t))) +
        (2 * lam ^ 2 + 3) * torusVecL2Sq (vecTimeDeriv E t) +
        (2 * lam ^ 2 + 3) * torusL2Sq (torusDiv (vecTimeDeriv E t)) +
        (2 * lam ^ 2 + 3) * (lam ^ 2 * torusVecL2Sq (torusGrad (torusDiv (vecTimeDeriv E t)))) := by
    ring
  rw [hmain, hrhs]
  have : 0 ≤ (2 * lam ^ 2 + 3) * (torusL2Sq (torusLaplacian (timeDeriv z t)) +
      torusVecL2Sq (torusVecLaplacian (vecTimeDeriv v t))) := by positivity
  have := mul_le_mul_of_nonneg_right (show lam ^ 2 ≤ 2 * lam ^ 2 + 3 by linarith) h3
  have := mul_le_mul_of_nonneg_right (show 2 * lam ^ 2 ≤ 2 * lam ^ 2 + 3 by linarith) h4
  have := mul_le_mul_of_nonneg_right (show (3 : ℝ) ≤ 2 * lam ^ 2 + 3 by linarith)
    (mul_nonneg hlam h5)
  linarith

private lemma sqrt_linear_bound {A B M lam c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hA : A ≤ c₁ ^ 2 * B + (c₂ * lam ^ 2) ^ 2 * M) :
    Real.sqrt A ≤ c₁ * Real.sqrt B + c₂ * lam ^ 2 * Real.sqrt M := by
  have h1nn : 0 ≤ c₁ ^ 2 * B := mul_nonneg (sq_nonneg c₁) hB
  have h2nn : 0 ≤ (c₂ * lam ^ 2) ^ 2 * M := mul_nonneg (sq_nonneg _) hM
  have hsqrt_add : Real.sqrt (c₁ ^ 2 * B + (c₂ * lam ^ 2) ^ 2 * M) ≤
      Real.sqrt (c₁ ^ 2 * B) + Real.sqrt ((c₂ * lam ^ 2) ^ 2 * M) := by
    rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    apply Real.sqrt_le_sqrt
    rw [add_sq, Real.sq_sqrt h1nn, Real.sq_sqrt h2nn]
    linarith [mul_nonneg (Real.sqrt_nonneg (c₁ ^ 2 * B))
      (Real.sqrt_nonneg ((c₂ * lam ^ 2) ^ 2 * M))]
  have hc1B : Real.sqrt (c₁ ^ 2 * B) = c₁ * Real.sqrt B := by
    rw [Real.sqrt_mul (sq_nonneg c₁), Real.sqrt_sq hc₁]
  have hc2M : Real.sqrt ((c₂ * lam ^ 2) ^ 2 * M) = c₂ * lam ^ 2 * Real.sqrt M := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hc₂ (sq_nonneg lam))]
  exact ((Real.sqrt_le_sqrt hA).trans hsqrt_add).trans_eq (by rw [hc1B, hc2M])

private lemma quasineutralError_H1_bound
    {lam μ : ℝ} {D : UnitAddTorus (Fin 3) → ℝ} {T₀ TStar : WithTop ℝ}
    {nLam pLam ΦLam pressLam n p Φ press : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {ELam vLam E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hSol : IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam)
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    {t : ℝ} (ht : t ∈ timeInterval (min T₀ TStar)) {B M : ℝ} (hM : 0 ≤ M)
    (hlam4_le : lam ^ 4 ≤ lam ^ 2)
    (hzH1_le : torusH1Sq (errTotalDensity nLam pLam n p t) ≤ 2 * B)
    (hdivETil_H1_le : lam ^ 2 * torusH1Sq (torusDiv (errVec ELam E t)) ≤ 2 * B)
    (hEH1_le : torusVecH1Sq (errVec ELam E t) ≤ 2 * B)
    (hvH1_le : torusVecH1Sq (errVec vLam v t) ≤ 2 * B)
    (hdivE_H1_le : torusH1Sq (torusDiv (E t)) ≤ M) :
    torusH1Sq (errScalar nLam n t) + torusH1Sq (errScalar pLam p t) +
      torusVecH1Sq (errVec ELam E t) + torusVecH1Sq (errVec vLam v t) ≤
      4 ^ 2 * B + (3 / 2 * lam ^ 2) ^ 2 * M := by
  obtain ⟨ht0, _⟩ := mem_timeInterval_min_iff.1 ht
  have hz_sm := (isSmoothOnTimeTorus_errTotalDensity hSol.smooth_nLam hSol.smooth_pLam
    hLim.smooth_n hLim.smooth_p).at_time ht
  have hdivETil_sm := ((isSmoothVecOnTimeTorus_errVec hSol.smooth_ELam hLim.smooth_E).at_time
    ht).torusDiv
  have hdivE_sm := (hLim.smooth_E.at_time ht0).torusDiv
  have hnTil_fun : errScalar nLam n t = fun x ↦
      (1 / 2 : ℝ) * (errTotalDensity nLam pLam n p t x +
        (-lam ^ 2 * torusDiv (errVec ELam E t) x - lam ^ 2 * torusDiv (E t) x)) :=
    funext fun x ↦ by rw [err_negCharge_decomp hSol hLim ht x]; ring
  have hpTil_fun : errScalar pLam p t = fun x ↦
      (1 / 2 : ℝ) * (errTotalDensity nLam pLam n p t x +
        (lam ^ 2 * torusDiv (errVec ELam E t) x + lam ^ 2 * torusDiv (E t) x)) :=
    funext fun x ↦ by rw [err_posCharge_decomp hSol hLim ht x]; ring
  have hdiff_H1 : torusH1Sq (fun x ↦ lam ^ 2 * torusDiv (errVec ELam E t) x +
        lam ^ 2 * torusDiv (E t) x) ≤
      2 * lam ^ 4 * torusH1Sq (torusDiv (errVec ELam E t)) +
        2 * lam ^ 4 * torusH1Sq (torusDiv (E t)) := by
    have h1 := torusH1Sq_add_le (hdivETil_sm.smul (lam ^ 2)) (hdivE_sm.smul (lam ^ 2))
    rw [torusH1Sq_const_mul hdivETil_sm (lam ^ 2), torusH1Sq_const_mul hdivE_sm (lam ^ 2)] at h1
    nlinarith
  have hneg_H1 : torusH1Sq (fun x ↦ -lam ^ 2 * torusDiv (errVec ELam E t) x -
        lam ^ 2 * torusDiv (E t) x) ≤
      2 * lam ^ 4 * torusH1Sq (torusDiv (errVec ELam E t)) +
        2 * lam ^ 4 * torusH1Sq (torusDiv (E t)) := by
    have heq : (fun x ↦ -lam ^ 2 * torusDiv (errVec ELam E t) x -
          lam ^ 2 * torusDiv (E t) x) =
        fun x ↦ (-1 : ℝ) * (lam ^ 2 * torusDiv (errVec ELam E t) x +
          lam ^ 2 * torusDiv (E t) x) := funext fun x ↦ by ring
    rw [heq, torusH1Sq_const_mul ((hdivETil_sm.smul (lam ^ 2)).add (hdivE_sm.smul (lam ^ 2))) (-1)]
    simpa using hdiff_H1
  have hn_H1 : torusH1Sq (errScalar nLam n t) ≤
      (1 / 2 : ℝ) * torusH1Sq (errTotalDensity nLam pLam n p t) +
        (1 / 2 : ℝ) * torusH1Sq (fun x ↦ -lam ^ 2 * torusDiv (errVec ELam E t) x -
          lam ^ 2 * torusDiv (E t) x) := by
    rw [hnTil_fun, torusH1Sq_const_mul
      (hz_sm.add ((hdivETil_sm.smul (-lam ^ 2)).sub (hdivE_sm.smul (lam ^ 2)))) (1 / 2)]
    have ha := torusH1Sq_add_le hz_sm ((hdivETil_sm.smul (-lam ^ 2)).sub (hdivE_sm.smul (lam ^ 2)))
    nlinarith
  have hp_H1 : torusH1Sq (errScalar pLam p t) ≤
      (1 / 2 : ℝ) * torusH1Sq (errTotalDensity nLam pLam n p t) +
        (1 / 2 : ℝ) * torusH1Sq (fun x ↦ lam ^ 2 * torusDiv (errVec ELam E t) x +
          lam ^ 2 * torusDiv (E t) x) := by
    rw [hpTil_fun, torusH1Sq_const_mul
      (hz_sm.add ((hdivETil_sm.smul (lam ^ 2)).add (hdivE_sm.smul (lam ^ 2)))) (1 / 2)]
    have ha := torusH1Sq_add_le hz_sm ((hdivETil_sm.smul (lam ^ 2)).add (hdivE_sm.smul (lam ^ 2)))
    nlinarith
  have hlam4_divETil : lam ^ 4 * torusH1Sq (torusDiv (errVec ELam E t)) ≤ 2 * B := by
    have h0 := mul_le_mul_of_nonneg_right hlam4_le (torusH1Sq_nonneg (torusDiv (errVec ELam E t)))
    linarith
  have hnp : torusH1Sq (errScalar nLam n t) + torusH1Sq (errScalar pLam p t) ≤
      torusH1Sq (errTotalDensity nLam pLam n p t) +
        2 * (lam ^ 4 * torusH1Sq (torusDiv (errVec ELam E t))) +
        2 * (lam ^ 4 * torusH1Sq (torusDiv (E t))) := by
    linarith [hn_H1, hp_H1, hdiff_H1, hneg_H1]
  have h1 : torusH1Sq (errTotalDensity nLam pLam n p t) +
      2 * (lam ^ 4 * torusH1Sq (torusDiv (errVec ELam E t))) +
      torusVecH1Sq (errVec ELam E t) + torusVecH1Sq (errVec vLam v t) ≤ 10 * B := by
    linarith [hzH1_le, hlam4_divETil, hEH1_le, hvH1_le]
  have hB : 0 ≤ B := by
    have h0 := torusVecH1Sq_nonneg (errVec ELam E t)
    linarith [hEH1_le]
  have h16 : 10 * B ≤ 4 ^ 2 * B := by linarith
  have hm : 2 * (lam ^ 4 * torusH1Sq (torusDiv (E t))) ≤ (3 / 2 * lam ^ 2) ^ 2 * M := by
    have hmul : lam ^ 4 * torusH1Sq (torusDiv (E t)) ≤ lam ^ 4 * M :=
      mul_le_mul_of_nonneg_left hdivE_H1_le (pow_nonneg hSol.lam_pos.le 4)
    have h0 : 0 ≤ lam ^ 4 * M := mul_nonneg (pow_nonneg hSol.lam_pos.le 4) hM
    rw [show (3 / 2 * lam ^ 2) ^ 2 * M = 9 / 4 * (lam ^ 4 * M) by ring]
    linarith
  linarith [hnp, h1, h16, hm]

private lemma quasineutralError_L2_bound
    {lam μ : ℝ} {D : UnitAddTorus (Fin 3) → ℝ} {T₀ TStar : WithTop ℝ}
    {nLam pLam ΦLam pressLam n p Φ press : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {ELam vLam E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hSol : IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam)
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    {t : ℝ} (ht : t ∈ timeInterval (min T₀ TStar)) {B M : ℝ} (hM : 0 ≤ M)
    (hlam4_le : lam ^ 4 ≤ lam ^ 2)
    (hztL2_le : torusL2Sq (timeDeriv (errTotalDensity nLam pLam n p) t) ≤ 2 * B)
    (hdivEtTil_L2_le : lam ^ 2 * torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t)) ≤ 2 * B)
    (hvtL2_le : torusVecL2Sq (vecTimeDeriv (errVec vLam v) t) ≤ 2 * B)
    (hdivEt_L2_le : torusL2Sq (torusDiv (vecTimeDeriv E t)) ≤ M) :
    torusL2Sq (timeDeriv (errScalar nLam n) t) + torusL2Sq (timeDeriv (errScalar pLam p) t) +
      torusVecL2Sq (vecTimeDeriv (errVec vLam v) t) ≤
      3 ^ 2 * B + (3 / 2 * lam ^ 2) ^ 2 * M := by
  have hzt_sm := (isSmoothOnTimeTorus_errTotalDensity hSol.smooth_nLam hSol.smooth_pLam
    hLim.smooth_n hLim.smooth_p).timeDeriv.at_time ht
  have hdivEtTil_sm := ((isSmoothVecOnTimeTorus_errVec hSol.smooth_ELam
    hLim.smooth_E).vecTimeDeriv.at_time ht).torusDiv
  have hdivEt_sm := ((hLim.smooth_E.mono (min_le_left T₀ TStar)).vecTimeDeriv.at_time ht).torusDiv
  have hnt_fun : timeDeriv (errScalar nLam n) t = fun x ↦
      (1 / 2 : ℝ) * (timeDeriv (errTotalDensity nLam pLam n p) t x -
        (lam ^ 2 * torusDiv (vecTimeDeriv (errVec ELam E) t) x +
          lam ^ 2 * torusDiv (vecTimeDeriv E t) x)) :=
    funext fun x ↦ by rw [err_negCharge_timeDeriv_decomp hSol hLim ht x]; ring
  have hpt_fun : timeDeriv (errScalar pLam p) t = fun x ↦
      (1 / 2 : ℝ) * (timeDeriv (errTotalDensity nLam pLam n p) t x +
        (lam ^ 2 * torusDiv (vecTimeDeriv (errVec ELam E) t) x +
          lam ^ 2 * torusDiv (vecTimeDeriv E t) x)) :=
    funext fun x ↦ by rw [err_posCharge_timeDeriv_decomp hSol hLim ht x]; ring
  have hL2_sum : torusL2Sq (timeDeriv (errScalar nLam n) t) +
      torusL2Sq (timeDeriv (errScalar pLam p) t) ≤
      torusL2Sq (timeDeriv (errTotalDensity nLam pLam n p) t) +
        2 * lam ^ 4 * torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t)) +
        2 * lam ^ 4 * torusL2Sq (torusDiv (vecTimeDeriv E t)) := by
    have ha := torusL2Sq_add_le hzt_sm
      ((hdivEtTil_sm.smul (lam ^ 2)).add (hdivEt_sm.smul (lam ^ 2)))
    have hs := torusL2Sq_sub_le hzt_sm
      ((hdivEtTil_sm.smul (lam ^ 2)).add (hdivEt_sm.smul (lam ^ 2)))
    have hdiv_add := torusL2Sq_add_le (hdivEtTil_sm.smul (lam ^ 2)) (hdivEt_sm.smul (lam ^ 2))
    rw [torusL2Sq_const_mul (lam ^ 2) (torusDiv (vecTimeDeriv (errVec ELam E) t)),
      torusL2Sq_const_mul (lam ^ 2) (torusDiv (vecTimeDeriv E t))] at hdiv_add
    rw [hnt_fun, hpt_fun, torusL2Sq_const_mul (1 / 2) _, torusL2Sq_const_mul (1 / 2) _]
    have hpow : (lam ^ 2) ^ 2 = lam ^ 4 := by ring
    have hhalf : (1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
    rw [hpow] at hdiv_add; rw [hhalf]; linarith
  have hlam4_divEtTil :
      lam ^ 4 * torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t)) ≤ 2 * B := by
    have h0 := mul_le_mul_of_nonneg_right hlam4_le
      (torusL2Sq_nonneg (torusDiv (vecTimeDeriv (errVec ELam E) t)))
    linarith
  have h1 : torusL2Sq (timeDeriv (errTotalDensity nLam pLam n p) t) +
      2 * (lam ^ 4 * torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t))) +
      torusVecL2Sq (vecTimeDeriv (errVec vLam v) t) ≤ 8 * B := by
    linarith [hztL2_le, hlam4_divEtTil, hvtL2_le]
  have hB : 0 ≤ B := le_trans (torusL2Sq_nonneg _) hztL2_le |> fun h ↦ by linarith
  have h9 : 8 * B ≤ 3 ^ 2 * B := by linarith
  have hm :
      2 * (lam ^ 4 * torusL2Sq (torusDiv (vecTimeDeriv E t))) ≤ (3 / 2 * lam ^ 2) ^ 2 * M := by
    have hmul : lam ^ 4 * torusL2Sq (torusDiv (vecTimeDeriv E t)) ≤ lam ^ 4 * M :=
      mul_le_mul_of_nonneg_left hdivEt_L2_le (pow_nonneg hSol.lam_pos.le 4)
    have h0 : 0 ≤ lam ^ 4 * M := mul_nonneg (pow_nonneg hSol.lam_pos.le 4) hM
    rw [show (3 / 2 * lam ^ 2) ^ 2 * M = 9 / 4 * (lam ^ 4 * M) by ring]
    linarith
  linarith [hL2_sum, h1, h9, hm]

/-- Pointwise bound from `lyapunovFunctional` to `quasineutralErrorNorm`: if `Γ^λ(t) ≤ B`,
`0 < lam ≤ 1`, and `‖div E(t)‖_{H¹}² + ‖div E_t(t)‖² ≤ M`, then `quasineutralErrorNorm`
is controlled by `10 * √B + 3 * λ² √M`. -/
theorem quasineutralErrorNorm_le_of_lyapunov
    {lam μ : ℝ} {D : UnitAddTorus (Fin 3) → ℝ} {T₀ TStar : WithTop ℝ}
    {nLam pLam ΦLam pressLam n p Φ press : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {ELam vLam E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hSol : IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam)
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    (hlam_le : lam ≤ 1)
    {t : ℝ} (ht : t ∈ timeInterval (min T₀ TStar)) {B M : ℝ} (hM : 0 ≤ M)
    (hΓ : lyapunovFunctional lam (errTotalDensity nLam pLam n p)
      (errVec ELam E) (errVec vLam v) t ≤ B)
    (hE_bd : torusH1Sq (torusDiv (E t)) + torusL2Sq (torusDiv (vecTimeDeriv E t)) ≤ M) :
    quasineutralErrorNorm lam nLam pLam n p ELam vLam E v t ≤
      10 * Real.sqrt B + 3 * lam ^ 2 * Real.sqrt M := by
  have hlam_pos := hSol.lam_pos
  have hzTil := isSmoothOnTimeTorus_errTotalDensity hSol.smooth_nLam hSol.smooth_pLam
    hLim.smooth_n hLim.smooth_p
  have hvTil := isSmoothVecOnTimeTorus_errVec hSol.smooth_vLam hLim.smooth_v
  have hΦTil := isSmoothOnTimeTorus_errScalar hSol.smooth_ΦLam hLim.smooth_Φ
  have hequiv := lyapunov_equiv_weightedNormSq (lam := lam)
    (hzTil.at_time ht) (hvTil.at_time ht)
    (hΦTil.at_time ht) (hΦTil.timeDeriv.at_time ht)
    (errElectric_eq_neg_grad_errPot hSol hLim ht)
    (errElectric_timeDeriv_eq_neg_grad hSol hLim ht)
  have hw_le : weightedNormSq lam (errTotalDensity nLam pLam n p)
      (errVec ELam E) (errVec vLam v) t ≤ 2 * B := by linarith [hequiv.1]
  have hB_nn : 0 ≤ B := le_trans (lyapunovFunctional_nonneg _ _ _ _ _) hΓ
  have h1 := torusH2Sq_nonneg (errTotalDensity nLam pLam n p t)
  have h2 := torusVecH2Sq_nonneg (errVec ELam E t); have h3 := torusVecH2Sq_nonneg (errVec vLam v t)
  have h4 := torusH1Sq_nonneg (timeDeriv (errTotalDensity nLam pLam n p) t)
  have h5 := torusVecH1Sq_nonneg (vecTimeDeriv (errVec ELam E) t)
  have h6 := torusVecH1Sq_nonneg (vecTimeDeriv (errVec vLam v) t)
  have h7 := torusVecH1Sq_nonneg (errVec ELam E t)
  have h2l := mul_nonneg (sq_nonneg lam) h2; have h5l := mul_nonneg (sq_nonneg lam) h5
  have hw := weightedNormSq_def lam (errTotalDensity nLam pLam n p)
    (errVec ELam E) (errVec vLam v) t
  have hzH2_le : torusH2Sq (errTotalDensity nLam pLam n p t) ≤ 2 * B := by linarith
  have hlEH2_le : lam ^ 2 * torusVecH2Sq (errVec ELam E t) ≤ 2 * B := by linarith
  have hvH2_le : torusVecH2Sq (errVec vLam v t) ≤ 2 * B := by linarith
  have hztH1_le : torusH1Sq (timeDeriv (errTotalDensity nLam pLam n p) t) ≤ 2 * B := by linarith
  have hlEtH1_le : lam ^ 2 * torusVecH1Sq (vecTimeDeriv (errVec ELam E) t) ≤ 2 * B := by linarith
  have hvtH1_le : torusVecH1Sq (vecTimeDeriv (errVec vLam v) t) ≤ 2 * B := by linarith
  have hEH1_le : torusVecH1Sq (errVec ELam E t) ≤ 2 * B := by linarith
  have hzH1_le : torusH1Sq (errTotalDensity nLam pLam n p t) ≤ 2 * B :=
    (torusH1Sq_le_torusH2Sq _).trans hzH2_le
  have hdivETil_H1_le : lam ^ 2 * torusH1Sq (torusDiv (errVec ELam E t)) ≤ 2 * B := by
    have hfun : errVec ELam E t = fun x j ↦ -torusGrad (errScalar ΦLam Φ t) x j :=
      funext fun x ↦ funext fun j ↦ errElectric_eq_neg_grad_errPot hSol hLim ht x j
    have hEH2 : torusVecH2Sq (errVec ELam E t) =
        torusVecL2Sq (errVec ELam E t) + torusH1Sq (torusDiv (errVec ELam E t)) := by
      rw [hfun]; exact torusVecH2Sq_neg_grad_eq (hΦTil.at_time ht)
    have hl : lam ^ 2 * torusH1Sq (torusDiv (errVec ELam E t)) ≤
        lam ^ 2 * torusVecH2Sq (errVec ELam E t) := by
      rw [hEH2]; exact mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (torusVecL2Sq_nonneg (errVec ELam E t))) (sq_nonneg lam)
    exact hl.trans hlEH2_le
  have hvH1_le : torusVecH1Sq (errVec vLam v t) ≤ 2 * B :=
    (torusVecH1Sq_le_torusVecH2Sq _).trans hvH2_le
  have hztL2_le : torusL2Sq (timeDeriv (errTotalDensity nLam pLam n p) t) ≤ 2 * B :=
    (torusL2Sq_le_torusH1Sq _).trans hztH1_le
  have hdivEtTil_L2_le :
      lam ^ 2 * torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t)) ≤ 2 * B := by
    have hfun : vecTimeDeriv (errVec ELam E) t =
        fun x j ↦ -torusGrad (timeDeriv (errScalar ΦLam Φ) t) x j :=
      funext fun x ↦ funext fun j ↦ errElectric_timeDeriv_eq_neg_grad hSol hLim ht x j
    have hEtH1 : torusVecH1Sq (vecTimeDeriv (errVec ELam E) t) =
        torusVecL2Sq (vecTimeDeriv (errVec ELam E) t) +
          torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t)) := by
      rw [hfun]; exact torusVecH1Sq_neg_grad_eq (hΦTil.timeDeriv.at_time ht)
    have hl : lam ^ 2 * torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t)) ≤
        lam ^ 2 * torusVecH1Sq (vecTimeDeriv (errVec ELam E) t) := by
      rw [hEtH1]; exact mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (torusVecL2Sq_nonneg (vecTimeDeriv (errVec ELam E) t)))
        (sq_nonneg lam)
    exact hl.trans hlEtH1_le
  have hvtL2_le : torusVecL2Sq (vecTimeDeriv (errVec vLam v) t) ≤ 2 * B :=
    (torusVecL2Sq_le_torusVecH1Sq _).trans hvtH1_le
  have hEH2_norm : lam * torusVecH2Norm (errVec ELam E t) ≤ Real.sqrt (2 * B) := by
    rw [torusVecH2Norm_def, ← Real.sqrt_sq hlam_pos.le,
      ← Real.sqrt_mul (sq_nonneg lam) (torusVecH2Sq (errVec ELam E t))]
    exact Real.sqrt_le_sqrt hlEH2_le
  have hEtH1_norm : lam * torusVecH1Norm (vecTimeDeriv (errVec ELam E) t) ≤ Real.sqrt (2 * B) := by
    rw [torusVecH1Norm_def, ← Real.sqrt_sq hlam_pos.le,
      ← Real.sqrt_mul (sq_nonneg lam) (torusVecH1Sq (vecTimeDeriv (errVec ELam E) t))]
    exact Real.sqrt_le_sqrt hlEtH1_le
  have hlam4_le : lam ^ 4 ≤ lam ^ 2 := by
    have : lam ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg lam]
  have hdivE_H1_le : torusH1Sq (torusDiv (E t)) ≤ M := by
    linarith [torusL2Sq_nonneg (torusDiv (vecTimeDeriv E t))]
  have hdivEt_L2_le : torusL2Sq (torusDiv (vecTimeDeriv E t)) ≤ M := by
    linarith [torusH1Sq_nonneg (torusDiv (E t))]
  have hH1_total := quasineutralError_H1_bound hSol hLim ht hM hlam4_le hzH1_le
    hdivETil_H1_le hEH1_le hvH1_le hdivE_H1_le
  have hL2_total := quasineutralError_L2_bound hSol hLim ht hM hlam4_le hztL2_le
    hdivEtTil_L2_le hvtL2_le hdivEt_L2_le
  have hsqrt1 := sqrt_linear_bound (by norm_num) (by norm_num) hB_nn hM hH1_total
  have hsqrt2 := sqrt_linear_bound (by norm_num) (by norm_num) hB_nn hM hL2_total
  have hsqrt3 : Real.sqrt (2 * B) ≤ 3 / 2 * Real.sqrt B := by
    have h2b : 2 * B ≤ (3 / 2 * Real.sqrt B) ^ 2 := by rw [mul_pow, Real.sq_sqrt hB_nn]; linarith
    exact (Real.sqrt_le_sqrt h2b).trans_eq
      (Real.sqrt_sq (mul_nonneg (by norm_num) (Real.sqrt_nonneg B)))
  rw [quasineutralErrorNorm_def]
  linarith [hsqrt1, hsqrt2, hsqrt3, hEH2_norm, hEtH1_norm]

end WeightedEnergyFunctionals

/-! ### 2. Initial Data Estimates and Explicit 3D Torus Witness -/

section InitialDataEstimates

/-- For well-prepared initial data (`n^λ(0) = n(0)`, `p^λ(0) = p(0) + λ² div E(0)`),
the initial electric field error vanishes identically: `Ẽ^λ(0) = 0`. -/
theorem errElectric_init_eq_zero
    {lam μ : ℝ} {D : UnitAddTorus (Fin 3) → ℝ} {T₀ TStar : WithTop ℝ}
    {nLam pLam ΦLam pressLam n p Φ press : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {ELam vLam E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hSol : IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam)
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    (hWP : IsWellPreparedInitialData lam D (n 0) (p 0) (v 0) (nLam 0) (pLam 0) (vLam 0) (E 0))
    (x : UnitAddTorus (Fin 3)) (j : Fin 3) :
    errVec ELam E 0 x j = 0 := by
  have h0_min : (0 : ℝ) ∈ timeInterval (min T₀ TStar) :=
    zero_mem_timeInterval (lt_min hLim.T₀_pos hSol.TStar_pos)
  have hΦTil := isSmoothOnTimeTorus_errScalar hSol.smooth_ΦLam hLim.smooth_Φ
  have hΦTil0 := hΦTil.at_time h0_min
  have hdiv0 : ∀ y, torusDiv (fun z k ↦ -torusGrad (errScalar ΦLam Φ 0) z k) y = 0 := fun y ↦ by
    have hpoiss := err_poisson_eq hSol hLim h0_min y
    have hE_eq : errVec ELam E 0 = fun z k ↦ -torusGrad (errScalar ΦLam Φ 0) z k :=
      funext fun z ↦ funext fun k ↦ errElectric_eq_neg_grad_errPot hSol hLim h0_min z k
    rw [hE_eq] at hpoiss
    have hwp := (isWellPreparedInitialData_iff _ _ _ _ _ _ _ _ _).1 hWP
    have hn0 : errScalar nLam n 0 y = 0 := by
      rw [errScalar_apply, hwp.2.2.1 y, sub_self]
    have hp0 : errScalar pLam p 0 y = lam ^ 2 * torusDiv (E 0) y := by
      rw [errScalar_apply, hwp.2.2.2.1 y]; ring
    rw [hn0, hp0] at hpoiss
    have hmul : -lam ^ 2 * torusDiv (fun z k ↦ -torusGrad (errScalar ΦLam Φ 0) z k) y = 0 := by
      linarith
    have hne : -lam ^ 2 ≠ 0 := neg_ne_zero.2 (pow_ne_zero 2 hSol.lam_pos.ne')
    exact (mul_eq_zero.1 hmul).resolve_left hne
  have hgrad0 := neg_grad_eq_zero_of_div_eq_zero hΦTil0 hdiv0 x j
  rw [errElectric_eq_neg_grad_errPot hSol hLim h0_min x j, hgrad0]

/-- Initial data bounds for well-prepared initial data: given a quasineutral limit solution
`(n, p, Φ, press, E, v)` on `[0, T₀) × 𝕋³`, there exists a constant `C₀ > 0` independent of
`λ ∈ (0, 1]` and of the `λ`-solution such that `\bar{Γ}^λ(0) ≤ C₀ λ²` and `Γ^λ(0) ≤ C₀ λ²`
for every electro-diffusion solution `(n^λ, p^λ, Φ^λ, press^λ, E^λ, v^λ)` satisfying
well-prepared initial data (1.14) and `λ ≤ 1`. -/
theorem exists_initial_lyapunov_bounds
    {μ : ℝ} {D : UnitAddTorus (Fin 3) → ℝ} {T₀ : WithTop ℝ}
    {n p Φ press : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ {lam : ℝ} {TStar : WithTop ℝ}
        {nLam pLam ΦLam pressLam : ℝ → UnitAddTorus (Fin 3) → ℝ}
        {ELam vLam : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ},
        IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam →
        IsWellPreparedInitialData lam D (n 0) (p 0) (v 0) (nLam 0) (pLam 0) (vLam 0) (E 0) →
        lam ≤ 1 →
        initReducedFunctional lam (errTotalDensity nLam pLam n p)
            (errVec ELam E) (errVec vLam v) ≤ C₀ * lam ^ 2 ∧
          lyapunovFunctional lam (errTotalDensity nLam pLam n p)
            (errVec ELam E) (errVec vLam v) 0 ≤ C₀ * lam ^ 2 := by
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
  have hMdivEt_nn : 0 ≤ MdivEt := torusL2Sq_nonneg _
  have hMvt_nn : 0 ≤ Mvt := add_nonneg (torusVecL2Sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ torusVecL2Sq_nonneg _)
  let C₀ : ℝ := 5 * Mz + 2 * Mzt + (1 / (2 * Real.pi) ^ 2 + 1) * MdivEt + Mvt + 1
  have hC₀_pos : 0 < C₀ := by
    have : 0 ≤ 1 / (2 * Real.pi) ^ 2 + 1 := by positivity
    nlinarith
  refine ⟨C₀, hC₀_pos, ?_⟩
  intro lam TStar nLam pLam ΦLam pressLam ELam vLam hSol hWP hlam_le
  have h0_min : (0 : ℝ) ∈ timeInterval (min T₀ TStar) :=
    zero_mem_timeInterval (lt_min hLim.T₀_pos hSol.TStar_pos)
  obtain ⟨ht0, _⟩ := mem_timeInterval_min_iff.1 h0_min
  have hwp := (isWellPreparedInitialData_iff _ _ _ _ _ _ _ _ _).1 hWP
  have hlam_pos := hSol.lam_pos
  have hETil := isSmoothVecOnTimeTorus_errVec hSol.smooth_ELam hLim.smooth_E
  have hvTil := isSmoothVecOnTimeTorus_errVec hSol.smooth_vLam hLim.smooth_v
  have hE0_sm := hLim.smooth_E.at_time ht0
  have hdivE0_sm := hE0_sm.torusDiv
  have hv0_sm := hLim.smooth_v.at_time ht0
  -- 1. Pointwise initial values of z̃, ṽ, Ẽ
  have hz0_eq : errTotalDensity nLam pLam n p 0 = fun x ↦ lam ^ 2 * torusDiv (E 0) x := by
    funext x
    rw [errTotalDensity_apply, errScalar_apply, errScalar_apply, hwp.2.2.1 x, hwp.2.2.2.1 x]
    ring
  have hv0_eq : errVec vLam v 0 = fun _ _ ↦ 0 := by
    funext x k
    rw [errVec_apply, hwp.2.2.2.2 x k, sub_self]
  have hE0_eq : errVec ELam E 0 = fun _ _ ↦ 0 := by
    funext x j
    exact errElectric_init_eq_zero hSol hLim hWP x j
  -- 2. Spatial derivatives of z̃(0), ṽ(0), Ẽ(0)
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
  have hz0_grad : torusGrad (errTotalDensity nLam pLam n p 0) =
      fun x j ↦ lam ^ 2 * torusGrad (torusDiv (E 0)) x j := by
    funext x j; rw [hz0_eq, torusGrad_const_mul hdivE0_sm (lam ^ 2) x j]
  have hz0_lap : torusLaplacian (errTotalDensity nLam pLam n p 0) =
      fun x ↦ lam ^ 2 * torusLaplacian (torusDiv (E 0)) x := by
    funext x; rw [hz0_eq, torusLaplacian_const_mul hdivE0_sm (lam ^ 2) x]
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
  have hΦTil := isSmoothOnTimeTorus_errScalar hSol.smooth_ΦLam hLim.smooth_Φ
  have hEt0_L2 : torusVecL2Sq (vecTimeDeriv (errVec ELam E) 0) ≤
      1 / (2 * Real.pi) ^ 2 * torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) 0)) := by
    have hfun : vecTimeDeriv (errVec ELam E) 0 =
        fun x j ↦ -torusGrad (timeDeriv (errScalar ΦLam Φ) 0) x j :=
      funext fun x ↦ funext fun j ↦ errElectric_timeDeriv_eq_neg_grad hSol hLim h0_min x j
    rw [hfun]; exact torusVecL2Sq_neg_grad_le_div_sq (hΦTil.timeDeriv.at_time h0_min)
  have hvt0_div : ∀ x, torusDiv (vecTimeDeriv (errVec vLam v) 0) x = 0 :=
    fun x ↦ reduced_err_div_vel_timeDeriv_eq hSol hLim h0_min x
  have hvt0_sm := hvTil.vecTimeDeriv.at_time h0_min
  have hπTil := isSmoothOnTimeTorus_errScalar hSol.smooth_pressLam hLim.smooth_press
  have hπ0_sm := hπTil.at_time h0_min
  have hEdE_sm : IsSmoothTorusVec (fun x k ↦ E 0 x k * torusDiv (E 0) x) := by
    have heq : (fun x k ↦ E 0 x k * torusDiv (E 0) x) = fun x k ↦ torusDiv (E 0) x * E 0 x k :=
      funext fun x ↦ funext fun k ↦ mul_comm _ _
    rw [heq]; exact hE0_sm.scalar_mul hdivE0_sm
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
    have hdot_eq : ∫ x : UnitAddTorus (Fin 3),
        vecSq (vecTimeDeriv (errVec vLam v) 0 x) =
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
      rw [h1] at hadd_int; rw [h2] at hadd_int
      rw [hadd_int, horth, add_zero] at hi
      exact hi
    have hcs := integral_vecDot_le_eps_add hvt0_sm
      (hEdE_sm.scalar_mul (isSmoothTorus_const (lam ^ 2))) (ε := (1 / 2 : ℝ)) (by norm_num)
    have h4 : (1 : ℝ) / (4 * (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    rw [h4, torusVecL2Sq_const_mul, show (lam ^ 2) ^ 2 = lam ^ 4 by ring] at hcs
    have habs : ∫ x, vecDot (vecTimeDeriv (errVec vLam v) 0 x)
        (fun k ↦ lam ^ 2 * (E 0 x k * torusDiv (E 0) x)) ≤
        |∫ x, vecDot (vecTimeDeriv (errVec vLam v) 0 x)
          (fun k ↦ lam ^ 2 * (E 0 x k * torusDiv (E 0) x))| := le_abs_self _
    have hle := habs.trans hcs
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
            rw [h4] at hcs
            exact hcs
        _ = (1 / 2 : ℝ) * (∑ k : Fin 3, torusVecL2Sq
              (torusGrad (fun y ↦ vecTimeDeriv (errVec vLam v) 0 y k))) +
            (1 / 2 : ℝ) * lam ^ 4 * (∑ k : Fin 3, torusVecL2Sq
              (torusGrad (fun y ↦ E 0 y k * torusDiv (E 0) y))) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_assoc]
            congr 2
            have hfun : (∑ k : Fin 3, torusVecL2Sq
                  (torusGrad (fun y ↦ lam ^ 2 * (E 0 y k * torusDiv (E 0) y)))) =
                lam ^ 4 * ∑ k : Fin 3, torusVecL2Sq
                  (torusGrad (fun y ↦ E 0 y k * torusDiv (E 0) y)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              have hg : torusGrad (fun y ↦ lam ^ 2 * (E 0 y k * torusDiv (E 0) y)) =
                  fun x j ↦ lam ^ 2 * torusGrad (fun y ↦ E 0 y k * torusDiv (E 0) y) x j :=
                funext fun x ↦ funext fun j ↦
                  torusGrad_const_mul ((isSmoothTorusVec_iff _).1 hEdE_sm k) (lam ^ 2) x j
              rw [hg, torusVecL2Sq_const_mul]
              ring
            exact hfun
    rw [hdot_eq, hdot_grad] at hcs_sum
    linarith
  have hlam4_le : lam ^ 4 ≤ lam ^ 2 := by
    have : lam ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg lam]
  have hz0_l2 : torusL2Sq (errTotalDensity nLam pLam n p 0) ≤ lam ^ 4 * Mz := by
    rw [hz0_eq, torusL2Sq_const_mul, show (lam ^ 2) ^ 2 = lam ^ 4 by ring]
    exact mul_le_mul_of_nonneg_left
      ((torusL2Sq_le_torusH1Sq _).trans (torusH1Sq_le_torusH2Sq _)) (by positivity)
  have hz0_grad_l2 : torusVecL2Sq (torusGrad (errTotalDensity nLam pLam n p 0)) ≤ lam ^ 4 * Mz := by
    rw [hz0_grad, torusVecL2Sq_const_mul, show (lam ^ 2) ^ 2 = lam ^ 4 by ring]
    exact mul_le_mul_of_nonneg_left
      ((torusVecL2Sq_grad_le_torusH1Sq _).trans (torusH1Sq_le_torusH2Sq _)) (by positivity)
  have hz0_lap_l2 : torusL2Sq (torusLaplacian (errTotalDensity nLam pLam n p 0)) ≤
      3 * lam ^ 4 * Mz := by
    rw [hz0_lap, torusL2Sq_const_mul, show (lam ^ 2) ^ 2 = lam ^ 4 by ring]
    have hl := torusL2Sq_laplacian_le_three_mul_torusH2Sq hdivE0_sm
    nlinarith [pow_nonneg hlam_pos.le 4]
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
      lam ^ 4 * Mvt := by linarith [hvt0_L2, hvt0_grad_L2]
  have hlam_m1 : lam ^ 4 * Mz ≤ lam ^ 2 * Mz := mul_le_mul_of_nonneg_right hlam4_le hMz_nn
  have hlam_m2 : lam ^ 4 * Mzt ≤ lam ^ 2 * Mzt := mul_le_mul_of_nonneg_right hlam4_le hMzt_nn
  have hlam_m3 : lam ^ 4 * Mvt ≤ lam ^ 2 * Mvt := mul_le_mul_of_nonneg_right hlam4_le hMvt_nn
  have hC₀_exp : C₀ * lam ^ 2 = 5 * (lam ^ 2 * Mz) + 2 * (lam ^ 2 * Mzt) +
      lam ^ 2 * (1 / (2 * Real.pi) ^ 2 * MdivEt) + lam ^ 2 * MdivEt + lam ^ 2 * Mvt +
      lam ^ 2 := by
    dsimp only [C₀]; ring
  have hlam2_nn : 0 ≤ lam ^ 2 := sq_nonneg lam
  refine ⟨?_, ?_⟩
  · rw [initReducedFunctional_def, hE0_l2, hv0_l2, hdivEt0_l2, hC₀_exp]
    have := torusVecL2Sq_nonneg (vecTimeDeriv (errVec vLam v) 0)
    have : 0 ≤ ∑ k : Fin 3,
        torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv (errVec vLam v) 0 x k)) :=
      Finset.sum_nonneg fun _ _ ↦ torusVecL2Sq_nonneg _
    have : 0 ≤ lam ^ 2 * Mz := by positivity
    linarith
  · rw [lyapunovFunctional_def, hE0_l2, hdivE0_l2, hgradDivE0_l2, hv0_l2, hv0_grad_sum,
      hv0_lap_l2, hdivEt0_l2, hC₀_exp]
    linarith

end InitialDataEstimates

/-! ### 3. Explicit Smooth Nontrivial 3D Torus Witness -/

section SmoothTorusWitness

private def witnessWave (x : UnitAddTorus (Fin 3)) : ℝ := (AddCircle.toCircle (x 0) : ℂ).im
private def witnessCos (x : UnitAddTorus (Fin 3)) : ℝ := (AddCircle.toCircle (x 0) : ℂ).re

private lemma witnessWave_comp_coe (y : Fin 3 → ℝ) :
    witnessWave (fun i ↦ (y i : UnitAddCircle)) = Real.sin (2 * Real.pi * y 0) := by
  have h := fourier_coe_apply (T := (1 : ℝ)) (n := (1 : ℤ)) (x := y 0)
  rw [fourier_one] at h
  rw [witnessWave, show (AddCircle.toCircle (y 0 : UnitAddCircle) : ℂ) =
      Complex.exp ((2 * Real.pi * y 0 : ℝ) * Complex.I) by rw [h]; congr 1; push_cast; ring,
    Complex.exp_ofReal_mul_I_im]

private lemma witnessCos_comp_coe (y : Fin 3 → ℝ) :
    witnessCos (fun i ↦ (y i : UnitAddCircle)) = Real.cos (2 * Real.pi * y 0) := by
  have h := fourier_coe_apply (T := (1 : ℝ)) (n := (1 : ℤ)) (x := y 0)
  rw [fourier_one] at h
  rw [witnessCos, show (AddCircle.toCircle (y 0 : UnitAddCircle) : ℂ) =
      Complex.exp ((2 * Real.pi * y 0 : ℝ) * Complex.I) by rw [h]; congr 1; push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

private lemma isSmoothTorus_witnessWave : IsSmoothTorus witnessWave := by
  rw [isSmoothTorus_iff]
  rw [show torusLift witnessWave = fun y : Fin 3 → ℝ ↦ Real.sin (2 * Real.pi * y 0) from
    funext fun y ↦ by rw [torusLift_apply]; exact witnessWave_comp_coe y]
  exact Real.contDiff_sin.comp (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0))

private lemma isSmoothTorus_witnessCos : IsSmoothTorus witnessCos := by
  rw [isSmoothTorus_iff]
  rw [show torusLift witnessCos = fun y : Fin 3 → ℝ ↦ Real.cos (2 * Real.pi * y 0) from
    funext fun y ↦ by rw [torusLift_apply]; exact witnessCos_comp_coe y]
  exact Real.contDiff_cos.comp (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0))

private lemma torusPartDeriv_witnessWave (i : Fin 3) (x : UnitAddTorus (Fin 3)) :
    TauCeti.UnitAddTorus.torusPartDeriv witnessWave i x =
      if i = 0 then 2 * Real.pi * witnessCos x else 0 := by
  obtain ⟨y, rfl⟩ := surjective_coe x
  rw [TauCeti.UnitAddTorus.torusPartDeriv_coe]
  have hcomp : (fun s : ℝ ↦ torusLift witnessWave (Function.update y i s)) =
      fun s : ℝ ↦ Real.sin (2 * Real.pi * (if i = 0 then s else y 0)) := by
    funext s
    rw [torusLift_apply, witnessWave_comp_coe]
    split_ifs with hi
    · subst hi; simp
    · simp [Function.update_of_ne (Ne.symm hi)]
  have hderiv : HasDerivAt (fun s : ℝ ↦ torusLift witnessWave (Function.update y i s))
      (if i = 0 then 2 * Real.pi * Real.cos (2 * Real.pi * y 0) else 0) (y i) := by
    rw [hcomp]; split_ifs with hi
    · subst hi
      have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) (y 0) := by
        simpa using (hasDerivAt_id (y 0)).const_mul (2 * Real.pi)
      have hd : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.pi * s))
          (Real.cos (2 * Real.pi * y 0) * (2 * Real.pi)) (y 0) :=
        (Real.hasDerivAt_sin (2 * Real.pi * y 0)).comp (y 0) hlin
      simpa [mul_comm] using hd
    · simpa using hasDerivAt_const (y i) (Real.sin (2 * Real.pi * y 0))
  rw [hderiv.deriv]; split_ifs with hi
  · rw [witnessCos_comp_coe]
  · rfl

private lemma torusPartDeriv_witnessCos (i : Fin 3) (x : UnitAddTorus (Fin 3)) :
    TauCeti.UnitAddTorus.torusPartDeriv witnessCos i x =
      if i = 0 then -(2 * Real.pi * witnessWave x) else 0 := by
  obtain ⟨y, rfl⟩ := surjective_coe x
  rw [TauCeti.UnitAddTorus.torusPartDeriv_coe]
  have hcomp : (fun s : ℝ ↦ torusLift witnessCos (Function.update y i s)) =
      fun s : ℝ ↦ Real.cos (2 * Real.pi * (if i = 0 then s else y 0)) := by
    funext s
    rw [torusLift_apply, witnessCos_comp_coe]
    split_ifs with hi
    · subst hi; simp
    · simp [Function.update_of_ne (Ne.symm hi)]
  have hderiv : HasDerivAt (fun s : ℝ ↦ torusLift witnessCos (Function.update y i s))
      (if i = 0 then -(2 * Real.pi * Real.sin (2 * Real.pi * y 0)) else 0) (y i) := by
    rw [hcomp]; split_ifs with hi
    · subst hi
      have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) (y 0) := by
        simpa using (hasDerivAt_id (y 0)).const_mul (2 * Real.pi)
      have hd : HasDerivAt (fun s : ℝ ↦ Real.cos (2 * Real.pi * s))
          (-Real.sin (2 * Real.pi * y 0) * (2 * Real.pi)) (y 0) :=
        (Real.hasDerivAt_cos (2 * Real.pi * y 0)).comp (y 0) hlin
      simpa [mul_comm] using hd
    · simpa using hasDerivAt_const (y i) (Real.cos (2 * Real.pi * y 0))
  rw [hderiv.deriv]; split_ifs with hi
  · rw [witnessWave_comp_coe]
  · rfl

private lemma torusLaplacian_witnessWave (x : UnitAddTorus (Fin 3)) :
    torusLaplacian witnessWave x = -(4 * Real.pi ^ 2) * witnessWave x := by
  have hpt_const : ∀ (c : ℝ) (i : Fin 3) (z : UnitAddTorus (Fin 3)),
      TauCeti.UnitAddTorus.torusPartDeriv (fun _ ↦ c) i z = 0 := fun c i z ↦ by
    rw [TauCeti.UnitAddTorus.torusPartDeriv_apply]; exact deriv_const 0 c
  rw [torusLaplacian_apply, Fin.sum_univ_three]
  have h0 : TauCeti.UnitAddTorus.torusPartDeriv
      (TauCeti.UnitAddTorus.torusPartDeriv witnessWave 0) 0 x =
      -(4 * Real.pi ^ 2) * witnessWave x := by
    rw [show TauCeti.UnitAddTorus.torusPartDeriv witnessWave 0 =
        fun y ↦ (2 * Real.pi) * witnessCos y from
      funext fun y ↦ by rw [torusPartDeriv_witnessWave 0 y]; simp,
      torusPartDeriv_const_mul isSmoothTorus_witnessCos (2 * Real.pi) 0 x,
      torusPartDeriv_witnessCos 0 x]
    simp only [↓reduceIte]; ring
  have h1 : TauCeti.UnitAddTorus.torusPartDeriv
      (TauCeti.UnitAddTorus.torusPartDeriv witnessWave 1) 1 x = 0 := by
    rw [show TauCeti.UnitAddTorus.torusPartDeriv witnessWave 1 = fun _ ↦ 0 from
      funext fun y ↦ by rw [torusPartDeriv_witnessWave 1 y]; simp, hpt_const]
  have h2 : TauCeti.UnitAddTorus.torusPartDeriv
      (TauCeti.UnitAddTorus.torusPartDeriv witnessWave 2) 2 x = 0 := by
    rw [show TauCeti.UnitAddTorus.torusPartDeriv witnessWave 2 = fun _ ↦ 0 from
      funext fun y ↦ by rw [torusPartDeriv_witnessWave 2 y]; simp, hpt_const]
  rw [h0, h1, h2]; ring

/-- Explicit nontrivial smooth 3D torus flow witness satisfying both `IsElectroDiffusionSolution`
and `IsQuasineutralLimitSolution` on `[0, ⊤) × UnitAddTorus (Fin 3)` with well-prepared initial
data (`n 0 x` non-constant). -/
theorem exists_nontrivial_smooth_witness :
    ∃ (lam μ : ℝ) (D : UnitAddTorus (Fin 3) → ℝ)
      (nLam pLam ΦLam pressLam n p Φ press : ℝ → UnitAddTorus (Fin 3) → ℝ)
      (ELam vLam E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ),
      IsElectroDiffusionSolution lam μ D ⊤ nLam pLam ΦLam pressLam ELam vLam ∧
      IsQuasineutralLimitSolution μ D ⊤ n p Φ press E v ∧
      IsWellPreparedInitialData lam D (n 0) (p 0) (v 0) (nLam 0) (pLam 0) (vLam 0) (E 0) ∧
      (∃ x y, n 0 x ≠ n 0 y) := by
  let lam : ℝ := 1; let μ : ℝ := 1
  let D : UnitAddTorus (Fin 3) → ℝ := fun _ ↦ 0
  let n : ℝ → UnitAddTorus (Fin 3) → ℝ :=
    fun t x ↦ Real.exp (-(4 * Real.pi ^ 2) * t) * witnessWave x + 2
  let Φ : ℝ → UnitAddTorus (Fin 3) → ℝ := fun _ _ ↦ 0
  let E : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ := fun _ _ _ ↦ 0
  let v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ := fun _ _ _ ↦ 0
  have hpt_const : ∀ (c : ℝ) (i : Fin 3) (x : UnitAddTorus (Fin 3)),
      TauCeti.UnitAddTorus.torusPartDeriv (fun _ ↦ c) i x = 0 := fun c i x ↦ by
    rw [TauCeti.UnitAddTorus.torusPartDeriv_apply]; exact deriv_const 0 c
  have hgrad0 : ∀ x j, torusGrad (fun _ : UnitAddTorus (Fin 3) ↦ (0 : ℝ)) x j = 0 :=
    fun x j ↦ by rw [torusGrad_apply]; exact hpt_const 0 j x
  have hdiv0 : ∀ x, torusDiv (fun (_ : UnitAddTorus (Fin 3)) (_ : Fin 3) ↦ (0 : ℝ)) x = 0 :=
    fun x ↦ by rw [torusDiv_apply]; exact Finset.sum_eq_zero fun j _ ↦ hpt_const 0 j x
  have hlap_const : ∀ (c : ℝ) (x : UnitAddTorus (Fin 3)),
      torusLaplacian (fun _ ↦ c) x = 0 := fun c x ↦ by
    simp only [torusLaplacian_apply, show TauCeti.UnitAddTorus.torusPartDeriv (fun _ ↦ c) =
      fun _ _ ↦ 0 from funext fun _ ↦ funext fun y ↦ hpt_const c _ y, hpt_const,
      Finset.sum_const_zero]
  have hn_sm : IsSmoothOnTimeTorus ⊤ n := by
    rw [isSmoothOnTimeTorus_iff]
    have hfun : (fun p : ℝ × (Fin 3 → ℝ) ↦ n p.1 (fun i ↦ (p.2 i : UnitAddCircle))) =
        fun p : ℝ × (Fin 3 → ℝ) ↦
          Real.exp (-(4 * Real.pi ^ 2) * p.1) * Real.sin (2 * Real.pi * p.2 0) + 2 := by
      funext p; dsimp only [n]; rw [witnessWave_comp_coe]
    rw [hfun]
    have hexp : ContDiff ℝ ∞ Real.exp := Real.contDiff_exp
    have hsin : ContDiff ℝ ∞ Real.sin := Real.contDiff_sin
    have h1 := hexp.comp ((contDiff_const : ContDiff ℝ ∞ fun _ : ℝ × (Fin 3 → ℝ) ↦
      -(4 * Real.pi ^ 2)).mul contDiff_fst)
    have h2 := hsin.comp ((contDiff_const : ContDiff ℝ ∞ fun _ : ℝ × (Fin 3 → ℝ) ↦
      2 * Real.pi).mul ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0).comp contDiff_snd))
    exact ((h1.mul h2).add contDiff_const).contDiffOn
  have h0_sm : IsSmoothOnTimeTorus ⊤ (fun _ _ ↦ (0 : ℝ)) := isSmoothOnTimeTorus_const ⊤ 0
  have hV0_sm : IsSmoothVecOnTimeTorus ⊤ (fun _ _ _ ↦ (0 : ℝ)) :=
    (isSmoothVecOnTimeTorus_iff _ _).2 fun _ ↦ h0_sm
  have hD_sm : IsSmoothTorus D := isSmoothTorus_const 0
  have hn_dt : ∀ t ∈ timeInterval (⊤ : WithTop ℝ), ∀ x,
      timeDeriv n t x = -(4 * Real.pi ^ 2) * Real.exp (-(4 * Real.pi ^ 2) * t) * witnessWave x :=
    fun t ht x ↦ by
      have hderiv : HasDerivWithinAt (fun s ↦ n s x)
          (-(4 * Real.pi ^ 2) * Real.exp (-(4 * Real.pi ^ 2) * t) * witnessWave x)
          (Set.Ici 0) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(4 * Real.pi ^ 2) * s))
            (-(4 * Real.pi ^ 2) * Real.exp (-(4 * Real.pi ^ 2) * t)) t := by
          have hlin : HasDerivAt (fun s : ℝ ↦ -(4 * Real.pi ^ 2) * s) (-(4 * Real.pi ^ 2)) t := by
            simpa using (hasDerivAt_id t).const_mul (-(4 * Real.pi ^ 2))
          have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-(4 * Real.pi ^ 2) * s))
              (Real.exp (-(4 * Real.pi ^ 2) * t) * -(4 * Real.pi ^ 2)) t :=
            (Real.hasDerivAt_exp (-(4 * Real.pi ^ 2) * t)).comp t hlin
          simpa [mul_comm] using hd
        have h2 := ((h1.mul_const (witnessWave x)).add_const 2).hasDerivWithinAt
          (s := Set.Ici 0)
        simpa [n, mul_assoc] using h2
      have hdt := (hasDerivWithinAt_timeDeriv hn_sm ht x).derivWithin
        (uniqueDiffOn_Ici 0 t (mem_timeInterval_iff.1 ht).1)
      have hdt2 := hderiv.derivWithin (uniqueDiffOn_Ici 0 t (mem_timeInterval_iff.1 ht).1)
      exact hdt.symm.trans hdt2
  have hn_lap : ∀ t : ℝ, ∀ x,
      torusLaplacian (n t) x =
        -(4 * Real.pi ^ 2) * Real.exp (-(4 * Real.pi ^ 2) * t) * witnessWave x := fun t x ↦ by
    have hfun : n t = fun y ↦ Real.exp (-(4 * Real.pi ^ 2) * t) * witnessWave y + 2 := rfl
    rw [hfun, torusLaplacian_add (isSmoothTorus_witnessWave.smul _) (isSmoothTorus_const 2) x,
      torusLaplacian_const_mul isSmoothTorus_witnessWave _ x, hlap_const 2 x,
      torusLaplacian_witnessWave x]; ring
  refine ⟨lam, μ, D, n, n, Φ, Φ, n, n, Φ, Φ, E, v, E, v, ?_, ?_, ?_, ?_⟩
  · rw [isElectroDiffusionSolution_iff]
    refine ⟨⟨by norm_num, by norm_num, by simp⟩, hD_sm,
      ⟨hn_sm, hn_sm, h0_sm, h0_sm, hV0_sm, hV0_sm⟩, fun _ _ _ _ ↦ by simp [E, Φ], ?_,
      ?_, fun _ _ _ ↦ by simp [lam, Φ, D], ?_, fun _ _ _ ↦ by simp [v]⟩
    · intro t ht x
      rw [show (fun y j ↦ torusGrad (n t) y j - n t y * torusGrad (Φ t) y j -
          n t y * v t y j) = torusGrad (n t) from funext fun _ ↦ funext fun _ ↦ by simp [Φ, v],
        torusDiv_torusGrad, hn_dt t ht x, hn_lap t x]
    · intro t ht x
      rw [show (fun y j ↦ torusGrad (n t) y j + n t y * torusGrad (Φ t) y j -
          n t y * v t y j) = torusGrad (n t) from funext fun _ ↦ funext fun _ ↦ by simp [Φ, v],
        torusDiv_torusGrad, hn_dt t ht x, hn_lap t x]
    · intro t ht x k
      rw [vecTimeDeriv_apply, timeDeriv_of_spatial (fun _ ↦ 0) (mem_timeInterval_iff.1 ht).1 x,
        torusVecLaplacian_apply, hlap_const 0 x, hgrad0 x k]
      simp [torusAdvect_apply, v]
  · rw [isQuasineutralLimitSolution_iff]
    refine ⟨⟨by norm_num, by simp⟩, hD_sm,
      ⟨hn_sm, hn_sm, h0_sm, h0_sm, hV0_sm, hV0_sm⟩, fun _ _ _ _ ↦ by simp [E, Φ], ?_,
      ?_, fun _ _ _ ↦ by simp [D], ?_, fun _ _ _ ↦ by simp [v]⟩
    · intro t ht x
      rw [show (fun y j ↦ torusGrad (n t) y j + n t y * E t y j -
          n t y * v t y j) = torusGrad (n t) from funext fun _ ↦ funext fun _ ↦ by simp [E, v],
        torusDiv_torusGrad, hn_dt t ht x, hn_lap t x]
    · intro t ht x
      rw [show (fun y j ↦ torusGrad (n t) y j - n t y * E t y j -
          n t y * v t y j) = torusGrad (n t) from funext fun _ ↦ funext fun _ ↦ by simp [E, v],
        torusDiv_torusGrad, hn_dt t ht x, hn_lap t x]
    · intro t ht x k
      rw [vecTimeDeriv_apply, timeDeriv_of_spatial (fun _ ↦ 0) (mem_timeInterval_iff.1 ht).1 x,
        torusVecLaplacian_apply, hlap_const 0 x, hgrad0 x k]
      simp [torusAdvect_apply, v, E]
  · rw [isWellPreparedInitialData_iff]
    exact ⟨by simp [D], fun _ ↦ by simp [v], fun _ ↦ rfl,
      fun x ↦ by dsimp only [E]; rw [hdiv0 x, mul_zero, add_zero], fun _ _ ↦ rfl⟩
  · refine ⟨0, fun i ↦ if i = 0 then ((1 / 4 : ℝ) : UnitAddCircle) else 0, ?_⟩
    have h0val : n 0 0 = 2 := by
      dsimp only [n]
      rw [show (0 : UnitAddTorus (Fin 3)) = fun i ↦ ((0 : ℝ) : UnitAddCircle) from rfl,
        witnessWave_comp_coe (fun _ ↦ 0)]; simp
    have h1val : n 0 (fun i ↦ if i = 0 then ((1 / 4 : ℝ) : UnitAddCircle) else 0) = 3 := by
      dsimp only [n]
      rw [show (fun i : Fin 3 ↦ if i = 0 then ((1 / 4 : ℝ) : UnitAddCircle) else 0) =
          fun i : Fin 3 ↦ ((if i = 0 then (1 / 4 : ℝ) else 0 : ℝ) : UnitAddCircle) from
        funext fun i ↦ by split_ifs <;> simp, witnessWave_comp_coe]
      simp only [↓reduceIte, mul_zero, Real.exp_zero, one_mul]
      rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]; norm_num
    rw [h0val, h1val]; norm_num

end SmoothTorusWitness

end Papers.arxiv_0905_2893
