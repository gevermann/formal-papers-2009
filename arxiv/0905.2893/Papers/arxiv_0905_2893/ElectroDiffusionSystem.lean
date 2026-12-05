module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fucai Li, "Quasineutral limit of the electro-diffusion model arising in Electrohydrodynamics",
arXiv:0905.2893 (v1), https://arxiv.org/abs/0905.2893v1 (J. Differential Equations 246 (2009),
3620-3641). Original paper copyright (c) 2009 Fucai Li, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_0905_2893.TorusSobolev
public import Papers.arxiv_0905_2893.TorusTimeCalculus

/-!
# Coupled Electro-Diffusion System and Reduced Error Equations

This module formalizes the 3D periodic Nernst–Planck–Poisson–Navier–Stokes electro-diffusion
system, its formal quasineutral limit (`λ = 0`) and reduced `(Z, v, E)` formulation, and the raw
and equivalent reduced error PDE systems (together with their first time-differentiated forms).
The `λ`-weighted Lyapunov functionals, initial-data bounds, and explicit 3D torus witnesses live
in `Papers.arxiv-0905.2893.WeightedEnergy`.

## Main declarations

* **Electro-diffusion and quasineutral limit systems**:
  `Papers.arxiv_0905_2893.IsElectroDiffusionSolution`,
  `Papers.arxiv_0905_2893.IsElectroDiffusionSolution.int_charge_init_eq_zero`,
  `Papers.arxiv_0905_2893.IsQuasineutralLimitSolution`,
  `Papers.arxiv_0905_2893.totalDensity`,
  `Papers.arxiv_0905_2893.quasineutral_totalDensity_eq`,
  `Papers.arxiv_0905_2893.quasineutral_ohms_law_eq`,
  `Papers.arxiv_0905_2893.quasineutral_momentum_eq`,
  `Papers.arxiv_0905_2893.IsWellPreparedInitialData`.
* **Error variables and equivalent reduced error system**:
  `Papers.arxiv_0905_2893.errScalar`, `Papers.arxiv_0905_2893.errVec`,
  `Papers.arxiv_0905_2893.errTotalDensity`,
  `Papers.arxiv_0905_2893.errElectric_eq_neg_grad_errPot`,
  `Papers.arxiv_0905_2893.errElectric_timeDeriv_eq_neg_grad`,
  `Papers.arxiv_0905_2893.err_negCharge_eq`, `Papers.arxiv_0905_2893.err_posCharge_eq`,
  `Papers.arxiv_0905_2893.err_poisson_eq`, `Papers.arxiv_0905_2893.err_momentum_raw_eq`,
  `Papers.arxiv_0905_2893.err_div_vel_eq`,
  `Papers.arxiv_0905_2893.err_negCharge_decomp`, `Papers.arxiv_0905_2893.err_posCharge_decomp`,
  `Papers.arxiv_0905_2893.err_negCharge_timeDeriv_decomp`,
  `Papers.arxiv_0905_2893.err_posCharge_timeDeriv_decomp`,
  `Papers.arxiv_0905_2893.reduced_err_z_eq`, `Papers.arxiv_0905_2893.reduced_err_electric_eq`,
  `Papers.arxiv_0905_2893.reduced_err_vel_eq`, `Papers.arxiv_0905_2893.reduced_err_div_vel_eq`,
  `Papers.arxiv_0905_2893.reduced_err_z_timeDeriv_eq`,
  `Papers.arxiv_0905_2893.reduced_err_electric_timeDeriv_eq`,
  `Papers.arxiv_0905_2893.reduced_err_vel_timeDeriv_eq`,
  `Papers.arxiv_0905_2893.reduced_err_div_vel_timeDeriv_eq`.

## Source correspondence

* `main.tex` (`arXiv:0905.2893v1`):
  * Eqs. (1.1)–(1.6), (1.13):
    `Papers.arxiv_0905_2893.IsElectroDiffusionSolution`,
    `Papers.arxiv_0905_2893.IsElectroDiffusionSolution.int_charge_init_eq_zero`
  * Eqs. (1.7)–(1.11) and reduced `(Z, v, E)` equations (Section 2):
    `Papers.arxiv_0905_2893.IsQuasineutralLimitSolution`,
    `Papers.arxiv_0905_2893.quasineutral_totalDensity_eq`,
    `Papers.arxiv_0905_2893.quasineutral_ohms_law_eq`,
    `Papers.arxiv_0905_2893.quasineutral_momentum_eq`
  * Eq. (1.14): `Papers.arxiv_0905_2893.IsWellPreparedInitialData`
  * Eqs. (2.1)–(2.5): `Papers.arxiv_0905_2893.err_negCharge_eq`,
    `Papers.arxiv_0905_2893.err_posCharge_eq`, `Papers.arxiv_0905_2893.err_poisson_eq`,
    `Papers.arxiv_0905_2893.err_momentum_raw_eq`, `Papers.arxiv_0905_2893.err_div_vel_eq`
  * Eqs. (2.6)–(2.10): `Papers.arxiv_0905_2893.err_negCharge_decomp`,
    `Papers.arxiv_0905_2893.err_posCharge_decomp`, `Papers.arxiv_0905_2893.reduced_err_z_eq`,
    `Papers.arxiv_0905_2893.reduced_err_electric_eq`,
    `Papers.arxiv_0905_2893.reduced_err_vel_eq`,
    `Papers.arxiv_0905_2893.reduced_err_div_vel_eq`

-/

public section

noncomputable section

open Filter MeasureTheory Set Topology TauCeti.UnitAddTorus
open scoped ContDiff Real

namespace Papers.arxiv_0905_2893

/-! ### 1. Coupled Electro-Diffusion System and Quasineutral Limit System -/

section ElectroDiffusionAndLimit

/-- Classical smooth local/global solution `(n^λ, p^λ, Φ^λ, press^λ, E^λ, v^λ)` on
`[0, TStar) × UnitAddTorus (Fin 3)` to the rescaled Nernst–Planck–Poisson–Navier–Stokes
electro-diffusion system with Debye length `lam > 0`, viscosity `μ > 0`, and smooth doping profile
`D`. -/
def IsElectroDiffusionSolution (lam μ : ℝ) (D : UnitAddTorus (Fin 3) → ℝ)
    (TStar : WithTop ℝ) (nLam pLam ΦLam pressLam : ℝ → UnitAddTorus (Fin 3) → ℝ)
    (ELam vLam : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ) : Prop :=
  (0 < lam ∧ 0 < μ ∧ 0 < TStar) ∧
    IsSmoothTorus D ∧
    (IsSmoothOnTimeTorus TStar nLam ∧ IsSmoothOnTimeTorus TStar pLam ∧
      IsSmoothOnTimeTorus TStar ΦLam ∧ IsSmoothOnTimeTorus TStar pressLam ∧
      IsSmoothVecOnTimeTorus TStar ELam ∧ IsSmoothVecOnTimeTorus TStar vLam) ∧
    (∀ t ∈ timeInterval TStar, ∀ x j, ELam t x j = -torusGrad (ΦLam t) x j) ∧
    (∀ t ∈ timeInterval TStar, ∀ x,
      timeDeriv nLam t x = torusDiv (fun y j ↦
        torusGrad (nLam t) y j - nLam t y * torusGrad (ΦLam t) y j -
          nLam t y * vLam t y j) x) ∧
    (∀ t ∈ timeInterval TStar, ∀ x,
      timeDeriv pLam t x = torusDiv (fun y j ↦
        torusGrad (pLam t) y j + pLam t y * torusGrad (ΦLam t) y j -
          pLam t y * vLam t y j) x) ∧
    (∀ t ∈ timeInterval TStar, ∀ x,
      lam ^ 2 * torusLaplacian (ΦLam t) x = nLam t x - pLam t x - D x) ∧
    (∀ t ∈ timeInterval TStar, ∀ x k,
      vecTimeDeriv vLam t x k + torusAdvect (vLam t) (vLam t) x k +
        torusGrad (pressLam t) x k - μ * torusVecLaplacian (vLam t) x k =
          (nLam t x - pLam t x) * torusGrad (ΦLam t) x k) ∧
    (∀ t ∈ timeInterval TStar, ∀ x, torusDiv (vLam t) x = 0)

theorem IsElectroDiffusionSolution_def (lam μ : ℝ) (D : UnitAddTorus (Fin 3) → ℝ)
    (TStar : WithTop ℝ) (nLam pLam ΦLam pressLam : ℝ → UnitAddTorus (Fin 3) → ℝ)
    (ELam vLam : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ) :
    IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam =
      ((0 < lam ∧ 0 < μ ∧ 0 < TStar) ∧ IsSmoothTorus D ∧
        (IsSmoothOnTimeTorus TStar nLam ∧ IsSmoothOnTimeTorus TStar pLam ∧
          IsSmoothOnTimeTorus TStar ΦLam ∧ IsSmoothOnTimeTorus TStar pressLam ∧
          IsSmoothVecOnTimeTorus TStar ELam ∧ IsSmoothVecOnTimeTorus TStar vLam) ∧
        (∀ t ∈ timeInterval TStar, ∀ x j, ELam t x j = -torusGrad (ΦLam t) x j) ∧
        (∀ t ∈ timeInterval TStar, ∀ x, timeDeriv nLam t x = torusDiv (fun y j ↦
          torusGrad (nLam t) y j - nLam t y * torusGrad (ΦLam t) y j - nLam t y * vLam t y j) x) ∧
        (∀ t ∈ timeInterval TStar, ∀ x, timeDeriv pLam t x = torusDiv (fun y j ↦
          torusGrad (pLam t) y j + pLam t y * torusGrad (ΦLam t) y j - pLam t y * vLam t y j) x) ∧
        (∀ t ∈ timeInterval TStar, ∀ x,
          lam ^ 2 * torusLaplacian (ΦLam t) x = nLam t x - pLam t x - D x) ∧
        (∀ t ∈ timeInterval TStar, ∀ x k,
          vecTimeDeriv vLam t x k + torusAdvect (vLam t) (vLam t) x k +
            torusGrad (pressLam t) x k - μ * torusVecLaplacian (vLam t) x k =
              (nLam t x - pLam t x) * torusGrad (ΦLam t) x k) ∧
        (∀ t ∈ timeInterval TStar, ∀ x, torusDiv (vLam t) x = 0)) := by rfl

@[simp, grind =]
theorem isElectroDiffusionSolution_iff (lam μ : ℝ) (D : UnitAddTorus (Fin 3) → ℝ)
    (TStar : WithTop ℝ) (nLam pLam ΦLam pressLam : ℝ → UnitAddTorus (Fin 3) → ℝ)
    (ELam vLam : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ) :
    IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam ↔
      (0 < lam ∧ 0 < μ ∧ 0 < TStar) ∧ IsSmoothTorus D ∧
        (IsSmoothOnTimeTorus TStar nLam ∧ IsSmoothOnTimeTorus TStar pLam ∧
          IsSmoothOnTimeTorus TStar ΦLam ∧ IsSmoothOnTimeTorus TStar pressLam ∧
          IsSmoothVecOnTimeTorus TStar ELam ∧ IsSmoothVecOnTimeTorus TStar vLam) ∧
        (∀ t ∈ timeInterval TStar, ∀ x j, ELam t x j = -torusGrad (ΦLam t) x j) ∧
        (∀ t ∈ timeInterval TStar, ∀ x, timeDeriv nLam t x = torusDiv (fun y j ↦
          torusGrad (nLam t) y j - nLam t y * torusGrad (ΦLam t) y j - nLam t y * vLam t y j) x) ∧
        (∀ t ∈ timeInterval TStar, ∀ x, timeDeriv pLam t x = torusDiv (fun y j ↦
          torusGrad (pLam t) y j + pLam t y * torusGrad (ΦLam t) y j - pLam t y * vLam t y j) x) ∧
        (∀ t ∈ timeInterval TStar, ∀ x,
          lam ^ 2 * torusLaplacian (ΦLam t) x = nLam t x - pLam t x - D x) ∧
        (∀ t ∈ timeInterval TStar, ∀ x k,
          vecTimeDeriv vLam t x k + torusAdvect (vLam t) (vLam t) x k +
            torusGrad (pressLam t) x k - μ * torusVecLaplacian (vLam t) x k =
              (nLam t x - pLam t x) * torusGrad (ΦLam t) x k) ∧
        (∀ t ∈ timeInterval TStar, ∀ x, torusDiv (vLam t) x = 0) := by rfl

section SolProjections
variable {lam μ : ℝ} {D : UnitAddTorus (Fin 3) → ℝ} {TStar : WithTop ℝ}
  {nLam pLam ΦLam pressLam : ℝ → UnitAddTorus (Fin 3) → ℝ}
  {ELam vLam : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}

/-- Projections for `IsElectroDiffusionSolution`. -/
theorem IsElectroDiffusionSolution.lam_pos
    (h : IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam) :
    0 < lam := h.1.1
theorem IsElectroDiffusionSolution.mu_pos
    (h : IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam) :
    0 < μ := h.1.2.1
theorem IsElectroDiffusionSolution.TStar_pos
    (h : IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam) :
    0 < TStar := h.1.2.2
theorem IsElectroDiffusionSolution.smooth_D
    (h : IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam) :
    IsSmoothTorus D := h.2.1
theorem IsElectroDiffusionSolution.smooth_nLam
    (h : IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam) :
    IsSmoothOnTimeTorus TStar nLam := h.2.2.1.1
theorem IsElectroDiffusionSolution.smooth_pLam
    (h : IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam) :
    IsSmoothOnTimeTorus TStar pLam := h.2.2.1.2.1
theorem IsElectroDiffusionSolution.smooth_ΦLam
    (h : IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam) :
    IsSmoothOnTimeTorus TStar ΦLam := h.2.2.1.2.2.1
theorem IsElectroDiffusionSolution.smooth_pressLam
    (h : IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam) :
    IsSmoothOnTimeTorus TStar pressLam := h.2.2.1.2.2.2.1
theorem IsElectroDiffusionSolution.smooth_ELam
    (h : IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam) :
    IsSmoothVecOnTimeTorus TStar ELam := h.2.2.1.2.2.2.2.1
theorem IsElectroDiffusionSolution.smooth_vLam
    (h : IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam) :
    IsSmoothVecOnTimeTorus TStar vLam := h.2.2.1.2.2.2.2.2
theorem IsElectroDiffusionSolution.electric_eq
    (h : IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam)
    {t : ℝ} (ht : t ∈ timeInterval TStar) (x : UnitAddTorus (Fin 3)) (j : Fin 3) :
    ELam t x j = -torusGrad (ΦLam t) x j := h.2.2.2.1 t ht x j
theorem IsElectroDiffusionSolution.negCharge_eq
    (h : IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam)
    {t : ℝ} (ht : t ∈ timeInterval TStar) (x : UnitAddTorus (Fin 3)) :
    timeDeriv nLam t x = torusDiv (fun y j ↦
      torusGrad (nLam t) y j - nLam t y * torusGrad (ΦLam t) y j - nLam t y * vLam t y j) x :=
  h.2.2.2.2.1 t ht x
theorem IsElectroDiffusionSolution.posCharge_eq
    (h : IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam)
    {t : ℝ} (ht : t ∈ timeInterval TStar) (x : UnitAddTorus (Fin 3)) :
    timeDeriv pLam t x = torusDiv (fun y j ↦
      torusGrad (pLam t) y j + pLam t y * torusGrad (ΦLam t) y j - pLam t y * vLam t y j) x :=
  h.2.2.2.2.2.1 t ht x
theorem IsElectroDiffusionSolution.poisson_eq
    (h : IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam)
    {t : ℝ} (ht : t ∈ timeInterval TStar) (x : UnitAddTorus (Fin 3)) :
    lam ^ 2 * torusLaplacian (ΦLam t) x = nLam t x - pLam t x - D x :=
  h.2.2.2.2.2.2.1 t ht x
theorem IsElectroDiffusionSolution.momentum_eq
    (h : IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam)
    {t : ℝ} (ht : t ∈ timeInterval TStar) (x : UnitAddTorus (Fin 3)) (k : Fin 3) :
    vecTimeDeriv vLam t x k + torusAdvect (vLam t) (vLam t) x k +
      torusGrad (pressLam t) x k - μ * torusVecLaplacian (vLam t) x k =
        (nLam t x - pLam t x) * torusGrad (ΦLam t) x k := h.2.2.2.2.2.2.2.1 t ht x k
theorem IsElectroDiffusionSolution.div_vel_eq
    (h : IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam)
    {t : ℝ} (ht : t ∈ timeInterval TStar) (x : UnitAddTorus (Fin 3)) :
    torusDiv (vLam t) x = 0 := h.2.2.2.2.2.2.2.2 t ht x

/-- Divergence form of the Poisson equation: `-λ² div E^λ = n^λ - p^λ - D`. -/
theorem IsElectroDiffusionSolution.poisson_div_eq
    (h : IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam)
    {t : ℝ} (ht : t ∈ timeInterval TStar) (x : UnitAddTorus (Fin 3)) :
    -lam ^ 2 * torusDiv (ELam t) x = nLam t x - pLam t x - D x := by
  have hE : ELam t = fun y j ↦ -torusGrad (ΦLam t) y j :=
    funext fun y ↦ funext fun j ↦ h.electric_eq ht y j
  rw [hE, torusDiv_neg (h.smooth_ΦLam.at_time ht).torusGrad x, torusDiv_torusGrad]
  linarith [h.poisson_eq ht x]

/-- Global charge neutrality at `t = 0` (`∫ (n^λ(0) - p^λ(0) - D) = 0`) follows from the
periodic Poisson equation on `UnitAddTorus (Fin 3)`. -/
theorem IsElectroDiffusionSolution.int_charge_init_eq_zero
    (h : IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam) :
    ∫ x : UnitAddTorus (Fin 3), (nLam 0 x - pLam 0 x - D x) = 0 := by
  have h0 : (0 : ℝ) ∈ timeInterval TStar := zero_mem_timeInterval h.TStar_pos
  have heq : (fun x ↦ nLam 0 x - pLam 0 x - D x) =
      fun x ↦ lam ^ 2 * torusDiv (torusGrad (ΦLam 0)) x :=
    funext fun x ↦ by rw [torusDiv_torusGrad]; exact (h.poisson_eq h0 x).symm
  rw [heq, integral_const_mul, integral_torusDiv_eq_zero (h.smooth_ΦLam.at_time h0).torusGrad,
    mul_zero]

end SolProjections

/-- Classical smooth local/global solution `(n, p, Φ, press, E, v)` on
`[0, T₀) × UnitAddTorus (Fin 3)` to the quasineutral Nernst–Planck–Navier–Stokes limit system
(`λ = 0`) with viscosity `μ > 0` and smooth doping profile `D`. -/
def IsQuasineutralLimitSolution (μ : ℝ) (D : UnitAddTorus (Fin 3) → ℝ)
    (T₀ : WithTop ℝ) (n p Φ press : ℝ → UnitAddTorus (Fin 3) → ℝ)
    (E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ) : Prop :=
  (0 < μ ∧ 0 < T₀) ∧
    IsSmoothTorus D ∧
    (IsSmoothOnTimeTorus T₀ n ∧ IsSmoothOnTimeTorus T₀ p ∧
      IsSmoothOnTimeTorus T₀ Φ ∧ IsSmoothOnTimeTorus T₀ press ∧
      IsSmoothVecOnTimeTorus T₀ E ∧ IsSmoothVecOnTimeTorus T₀ v) ∧
    (∀ t ∈ timeInterval T₀, ∀ x j, E t x j = -torusGrad (Φ t) x j) ∧
    (∀ t ∈ timeInterval T₀, ∀ x,
      timeDeriv n t x = torusDiv (fun y j ↦
        torusGrad (n t) y j + n t y * E t y j - n t y * v t y j) x) ∧
    (∀ t ∈ timeInterval T₀, ∀ x,
      timeDeriv p t x = torusDiv (fun y j ↦
        torusGrad (p t) y j - p t y * E t y j - p t y * v t y j) x) ∧
    (∀ t ∈ timeInterval T₀, ∀ x, n t x - p t x - D x = 0) ∧
    (∀ t ∈ timeInterval T₀, ∀ x k,
      vecTimeDeriv v t x k + torusAdvect (v t) (v t) x k +
        torusGrad (press t) x k - μ * torusVecLaplacian (v t) x k =
          -(n t x - p t x) * E t x k) ∧
    (∀ t ∈ timeInterval T₀, ∀ x, torusDiv (v t) x = 0)

theorem IsQuasineutralLimitSolution_def (μ : ℝ) (D : UnitAddTorus (Fin 3) → ℝ)
    (T₀ : WithTop ℝ) (n p Φ press : ℝ → UnitAddTorus (Fin 3) → ℝ)
    (E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ) :
    IsQuasineutralLimitSolution μ D T₀ n p Φ press E v =
      ((0 < μ ∧ 0 < T₀) ∧ IsSmoothTorus D ∧
        (IsSmoothOnTimeTorus T₀ n ∧ IsSmoothOnTimeTorus T₀ p ∧
          IsSmoothOnTimeTorus T₀ Φ ∧ IsSmoothOnTimeTorus T₀ press ∧
          IsSmoothVecOnTimeTorus T₀ E ∧ IsSmoothVecOnTimeTorus T₀ v) ∧
        (∀ t ∈ timeInterval T₀, ∀ x j, E t x j = -torusGrad (Φ t) x j) ∧
        (∀ t ∈ timeInterval T₀, ∀ x, timeDeriv n t x = torusDiv (fun y j ↦
          torusGrad (n t) y j + n t y * E t y j - n t y * v t y j) x) ∧
        (∀ t ∈ timeInterval T₀, ∀ x, timeDeriv p t x = torusDiv (fun y j ↦
          torusGrad (p t) y j - p t y * E t y j - p t y * v t y j) x) ∧
        (∀ t ∈ timeInterval T₀, ∀ x, n t x - p t x - D x = 0) ∧
        (∀ t ∈ timeInterval T₀, ∀ x k,
          vecTimeDeriv v t x k + torusAdvect (v t) (v t) x k +
            torusGrad (press t) x k - μ * torusVecLaplacian (v t) x k =
              -(n t x - p t x) * E t x k) ∧
        (∀ t ∈ timeInterval T₀, ∀ x, torusDiv (v t) x = 0)) := by rfl

@[simp, grind =]
theorem isQuasineutralLimitSolution_iff (μ : ℝ) (D : UnitAddTorus (Fin 3) → ℝ)
    (T₀ : WithTop ℝ) (n p Φ press : ℝ → UnitAddTorus (Fin 3) → ℝ)
    (E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ) :
    IsQuasineutralLimitSolution μ D T₀ n p Φ press E v ↔
      (0 < μ ∧ 0 < T₀) ∧ IsSmoothTorus D ∧
        (IsSmoothOnTimeTorus T₀ n ∧ IsSmoothOnTimeTorus T₀ p ∧
          IsSmoothOnTimeTorus T₀ Φ ∧ IsSmoothOnTimeTorus T₀ press ∧
          IsSmoothVecOnTimeTorus T₀ E ∧ IsSmoothVecOnTimeTorus T₀ v) ∧
        (∀ t ∈ timeInterval T₀, ∀ x j, E t x j = -torusGrad (Φ t) x j) ∧
        (∀ t ∈ timeInterval T₀, ∀ x, timeDeriv n t x = torusDiv (fun y j ↦
          torusGrad (n t) y j + n t y * E t y j - n t y * v t y j) x) ∧
        (∀ t ∈ timeInterval T₀, ∀ x, timeDeriv p t x = torusDiv (fun y j ↦
          torusGrad (p t) y j - p t y * E t y j - p t y * v t y j) x) ∧
        (∀ t ∈ timeInterval T₀, ∀ x, n t x - p t x - D x = 0) ∧
        (∀ t ∈ timeInterval T₀, ∀ x k,
          vecTimeDeriv v t x k + torusAdvect (v t) (v t) x k +
            torusGrad (press t) x k - μ * torusVecLaplacian (v t) x k =
              -(n t x - p t x) * E t x k) ∧
        (∀ t ∈ timeInterval T₀, ∀ x, torusDiv (v t) x = 0) := by rfl

section LimProjections
variable {μ : ℝ} {D : UnitAddTorus (Fin 3) → ℝ} {T₀ : WithTop ℝ}
  {n p Φ press : ℝ → UnitAddTorus (Fin 3) → ℝ}
  {E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}

/-- Projections for `IsQuasineutralLimitSolution`. -/
theorem IsQuasineutralLimitSolution.mu_pos
    (h : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v) : 0 < μ := h.1.1
theorem IsQuasineutralLimitSolution.T₀_pos
    (h : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v) : 0 < T₀ := h.1.2
theorem IsQuasineutralLimitSolution.smooth_D
    (h : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v) : IsSmoothTorus D := h.2.1
theorem IsQuasineutralLimitSolution.smooth_n
    (h : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v) :
    IsSmoothOnTimeTorus T₀ n := h.2.2.1.1
theorem IsQuasineutralLimitSolution.smooth_p
    (h : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v) :
    IsSmoothOnTimeTorus T₀ p := h.2.2.1.2.1
theorem IsQuasineutralLimitSolution.smooth_Φ
    (h : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v) :
    IsSmoothOnTimeTorus T₀ Φ := h.2.2.1.2.2.1
theorem IsQuasineutralLimitSolution.smooth_press
    (h : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v) :
    IsSmoothOnTimeTorus T₀ press := h.2.2.1.2.2.2.1
theorem IsQuasineutralLimitSolution.smooth_E
    (h : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v) :
    IsSmoothVecOnTimeTorus T₀ E := h.2.2.1.2.2.2.2.1
theorem IsQuasineutralLimitSolution.smooth_v
    (h : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v) :
    IsSmoothVecOnTimeTorus T₀ v := h.2.2.1.2.2.2.2.2
theorem IsQuasineutralLimitSolution.electric_eq
    (h : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    {t : ℝ} (ht : t ∈ timeInterval T₀) (x : UnitAddTorus (Fin 3)) (j : Fin 3) :
    E t x j = -torusGrad (Φ t) x j := h.2.2.2.1 t ht x j
theorem IsQuasineutralLimitSolution.negCharge_eq
    (h : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    {t : ℝ} (ht : t ∈ timeInterval T₀) (x : UnitAddTorus (Fin 3)) :
    timeDeriv n t x = torusDiv (fun y j ↦
      torusGrad (n t) y j + n t y * E t y j - n t y * v t y j) x := h.2.2.2.2.1 t ht x
theorem IsQuasineutralLimitSolution.posCharge_eq
    (h : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    {t : ℝ} (ht : t ∈ timeInterval T₀) (x : UnitAddTorus (Fin 3)) :
    timeDeriv p t x = torusDiv (fun y j ↦
      torusGrad (p t) y j - p t y * E t y j - p t y * v t y j) x := h.2.2.2.2.2.1 t ht x
theorem IsQuasineutralLimitSolution.neutrality_eq
    (h : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    {t : ℝ} (ht : t ∈ timeInterval T₀) (x : UnitAddTorus (Fin 3)) :
    n t x - p t x - D x = 0 := h.2.2.2.2.2.2.1 t ht x
theorem IsQuasineutralLimitSolution.momentum_eq
    (h : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    {t : ℝ} (ht : t ∈ timeInterval T₀) (x : UnitAddTorus (Fin 3)) (k : Fin 3) :
    vecTimeDeriv v t x k + torusAdvect (v t) (v t) x k +
      torusGrad (press t) x k - μ * torusVecLaplacian (v t) x k =
        -(n t x - p t x) * E t x k := h.2.2.2.2.2.2.2.1 t ht x k
theorem IsQuasineutralLimitSolution.div_vel_eq
    (h : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    {t : ℝ} (ht : t ∈ timeInterval T₀) (x : UnitAddTorus (Fin 3)) :
    torusDiv (v t) x = 0 := h.2.2.2.2.2.2.2.2 t ht x

end LimProjections

/-- Total ionic concentration `Z = n + p` on `ℝ × UnitAddTorus (Fin 3)`. -/
def totalDensity (n p : ℝ → UnitAddTorus (Fin 3) → ℝ)
    (t : ℝ) (x : UnitAddTorus (Fin 3)) : ℝ :=
  n t x + p t x

theorem totalDensity_def (n p : ℝ → UnitAddTorus (Fin 3) → ℝ) :
    totalDensity n p = fun t x ↦ n t x + p t x := by rfl

@[simp, grind =]
theorem totalDensity_apply (n p : ℝ → UnitAddTorus (Fin 3) → ℝ)
    (t : ℝ) (x : UnitAddTorus (Fin 3)) :
    totalDensity n p t x = n t x + p t x := by rfl

/-- Smoothness of `totalDensity n p` when `n` and `p` are smooth on `[0, TMax)`. -/
theorem IsSmoothOnTimeTorus.totalDensity {TMax : WithTop ℝ}
    {n p : ℝ → UnitAddTorus (Fin 3) → ℝ}
    (hn : IsSmoothOnTimeTorus TMax n) (hp : IsSmoothOnTimeTorus TMax p) :
    IsSmoothOnTimeTorus TMax (totalDensity n p) :=
  hn.add hp

private lemma timeInterval_mem_nhdsWithin_Ici {TMax : WithTop ℝ} {t : ℝ}
    (ht : t ∈ timeInterval TMax) :
    timeInterval TMax ∈ 𝓝[Set.Ici 0] t := by
  rw [mem_timeInterval_iff] at ht
  cases TMax with
  | top =>
    have heq : timeInterval (⊤ : WithTop ℝ) = Set.Ici 0 := by
      ext s; simp [mem_timeInterval_iff]
    rw [heq]
    exact self_mem_nhdsWithin
  | coe b =>
    have htb : t < b := WithTop.coe_lt_coe.1 ht.2
    refine mem_nhdsWithin.2 ⟨Set.Iio b, isOpen_Iio, htb, fun s hs ↦ ?_⟩
    rw [mem_timeInterval_iff]
    exact ⟨hs.2, WithTop.coe_lt_coe.2 hs.1⟩

private lemma timeDeriv_eq_of_eventuallyEq {TMax : WithTop ℝ} {f g : ℝ → UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothOnTimeTorus TMax f) (hg : IsSmoothOnTimeTorus TMax g)
    {t : ℝ} (ht : t ∈ timeInterval TMax) (x : UnitAddTorus (Fin 3))
    (heq : ∀ s ∈ timeInterval TMax, f s x = g s x) :
    timeDeriv f t x = timeDeriv g t x := by
  have h1 := hasDerivWithinAt_timeDeriv hf ht x
  have h2 := hasDerivWithinAt_timeDeriv hg ht x
  have h1' : HasDerivWithinAt (fun s ↦ g s x) (timeDeriv f t x) (Set.Ici 0) t := by
    refine h1.congr_of_eventuallyEq ?_ (heq t ht).symm
    filter_upwards [timeInterval_mem_nhdsWithin_Ici ht] with s hs
    exact (heq s hs).symm
  exact (h1'.derivWithin (uniqueDiffOn_Ici 0 t (mem_timeInterval_iff.1 ht).1)).symm.trans
    (h2.derivWithin (uniqueDiffOn_Ici 0 t (mem_timeInterval_iff.1 ht).1))

/-- Reduced quasineutral evolution equation for the total ionic concentration `Z = n + p`:
`∂_t Z = div (∇Z + D E - Z v)`. -/
theorem quasineutral_totalDensity_eq
    {μ : ℝ} {D : UnitAddTorus (Fin 3) → ℝ} {T₀ : WithTop ℝ}
    {n p Φ press : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (h : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    {t : ℝ} (ht : t ∈ timeInterval T₀) (x : UnitAddTorus (Fin 3)) :
    timeDeriv (totalDensity n p) t x =
      torusDiv (fun y j ↦
        torusGrad (totalDensity n p t) y j + D y * E t y j -
          totalDensity n p t y * v t y j) x := by
  have hn_sm := h.smooth_n.at_time ht
  have hp_sm := h.smooth_p.at_time ht
  have hE_sm := h.smooth_E.at_time ht
  have hv_sm := h.smooth_v.at_time ht
  rw [totalDensity_def, timeDeriv_add h.smooth_n h.smooth_p ht x,
    h.negCharge_eq ht x, h.posCharge_eq ht x,
    ← torusDiv_add
      ((hn_sm.torusGrad.add (hE_sm.scalar_mul hn_sm)).sub (hv_sm.scalar_mul hn_sm))
      ((hp_sm.torusGrad.sub (hE_sm.scalar_mul hp_sm)).sub (hv_sm.scalar_mul hp_sm)) x]
  congr 1
  funext y j
  have hD : n t y - p t y = D y := sub_eq_zero.1 (h.neutrality_eq ht y)
  rw [torusGrad_add hn_sm hp_sm y j, ← hD]
  ring

/-- Reduced quasineutral elliptic Ohm-law constraint `0 = div (∇D + Z E - D v)`. -/
theorem quasineutral_ohms_law_eq
    {μ : ℝ} {D : UnitAddTorus (Fin 3) → ℝ} {T₀ : WithTop ℝ}
    {n p Φ press : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (h : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    {t : ℝ} (ht : t ∈ timeInterval T₀) (x : UnitAddTorus (Fin 3)) :
    0 = torusDiv (fun y j ↦
      torusGrad D y j + totalDensity n p t y * E t y j - D y * v t y j) x := by
  have hn_sm := h.smooth_n.at_time ht
  have hp_sm := h.smooth_p.at_time ht
  have hE_sm := h.smooth_E.at_time ht
  have hv_sm := h.smooth_v.at_time ht
  have hderiv0 : timeDeriv (fun s y ↦ n s y - p s y) t x =
      timeDeriv (fun _ y ↦ D y) t x :=
    timeDeriv_eq_of_eventuallyEq (h.smooth_n.sub h.smooth_p)
      (isSmoothOnTimeTorus_of_spatial T₀ h.smooth_D) ht x fun s hs ↦
      sub_eq_zero.1 (h.neutrality_eq hs x)
  rw [timeDeriv_of_spatial D (mem_timeInterval_iff.1 ht).1 x] at hderiv0
  have hlhs : timeDeriv n t x - timeDeriv p t x = 0 := by
    rw [← timeDeriv_sub h.smooth_n h.smooth_p ht x, hderiv0]
  rw [h.negCharge_eq ht x, h.posCharge_eq ht x,
    ← torusDiv_sub
      ((hn_sm.torusGrad.add (hE_sm.scalar_mul hn_sm)).sub (hv_sm.scalar_mul hn_sm))
      ((hp_sm.torusGrad.sub (hE_sm.scalar_mul hp_sm)).sub (hv_sm.scalar_mul hp_sm)) x] at hlhs
  rw [← hlhs]
  congr 1
  funext y j
  have hD_fun : D = fun z ↦ n t z - p t z :=
    funext fun z ↦ (sub_eq_zero.1 (h.neutrality_eq ht z)).symm
  have hgradD : torusGrad D y j = torusGrad (n t) y j - torusGrad (p t) y j := by
    rw [hD_fun, torusGrad_sub hn_sm hp_sm y j]
  have hDy : D y = n t y - p t y := (sub_eq_zero.1 (h.neutrality_eq ht y)).symm
  rw [hgradD, totalDensity_apply, hDy]
  ring

/-- Reduced quasineutral Navier–Stokes momentum equation `v_t + (v · ∇) v = -∇π + μ Δv - D E`. -/
theorem quasineutral_momentum_eq
    {μ : ℝ} {D : UnitAddTorus (Fin 3) → ℝ} {T₀ : WithTop ℝ}
    {n p Φ press : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (h : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    {t : ℝ} (ht : t ∈ timeInterval T₀) (x : UnitAddTorus (Fin 3)) (k : Fin 3) :
    vecTimeDeriv v t x k + torusAdvect (v t) (v t) x k =
      -torusGrad (press t) x k + μ * torusVecLaplacian (v t) x k - D x * E t x k := by
  have hmom := h.momentum_eq ht x k
  have hD : n t x - p t x = D x := sub_eq_zero.1 (h.neutrality_eq ht x)
  rw [hD] at hmom
  linarith

/-- Well-prepared initial data compatibility between `(n^λ_0, p^λ_0, v^λ_0)` and the limiting
initial state `(n_0, p_0, v_0, E_0)`: global charge neutrality, zero mean velocity, and the
second-order Poisson compatibility `p^λ_0 = p_0 + λ² div E_0`. -/
def IsWellPreparedInitialData (lam : ℝ) (D n₀ p₀ : UnitAddTorus (Fin 3) → ℝ)
    (v₀ : UnitAddTorus (Fin 3) → Fin 3 → ℝ) (nLam0 pLam0 : UnitAddTorus (Fin 3) → ℝ)
    (vLam0 : UnitAddTorus (Fin 3) → Fin 3 → ℝ)
    (E0 : UnitAddTorus (Fin 3) → Fin 3 → ℝ) : Prop :=
  (∫ x, (nLam0 x - pLam0 x - D x) = 0) ∧
    (∀ j : Fin 3, ∫ x, vLam0 x j = 0) ∧
    (∀ x, nLam0 x = n₀ x) ∧
    (∀ x, pLam0 x = p₀ x + lam ^ 2 * torusDiv E0 x) ∧
    (∀ x j, vLam0 x j = v₀ x j)

theorem IsWellPreparedInitialData_def (lam : ℝ) (D n₀ p₀ : UnitAddTorus (Fin 3) → ℝ)
    (v₀ : UnitAddTorus (Fin 3) → Fin 3 → ℝ) (nLam0 pLam0 : UnitAddTorus (Fin 3) → ℝ)
    (vLam0 : UnitAddTorus (Fin 3) → Fin 3 → ℝ)
    (E0 : UnitAddTorus (Fin 3) → Fin 3 → ℝ) :
    IsWellPreparedInitialData lam D n₀ p₀ v₀ nLam0 pLam0 vLam0 E0 =
      ((∫ x, (nLam0 x - pLam0 x - D x) = 0) ∧
        (∀ j : Fin 3, ∫ x, vLam0 x j = 0) ∧
        (∀ x, nLam0 x = n₀ x) ∧
        (∀ x, pLam0 x = p₀ x + lam ^ 2 * torusDiv E0 x) ∧
        (∀ x j, vLam0 x j = v₀ x j)) := by rfl

@[simp, grind =]
theorem isWellPreparedInitialData_iff (lam : ℝ) (D n₀ p₀ : UnitAddTorus (Fin 3) → ℝ)
    (v₀ : UnitAddTorus (Fin 3) → Fin 3 → ℝ) (nLam0 pLam0 : UnitAddTorus (Fin 3) → ℝ)
    (vLam0 : UnitAddTorus (Fin 3) → Fin 3 → ℝ)
    (E0 : UnitAddTorus (Fin 3) → Fin 3 → ℝ) :
    IsWellPreparedInitialData lam D n₀ p₀ v₀ nLam0 pLam0 vLam0 E0 ↔
      (∫ x, (nLam0 x - pLam0 x - D x) = 0) ∧
        (∀ j : Fin 3, ∫ x, vLam0 x j = 0) ∧
        (∀ x, nLam0 x = n₀ x) ∧
        (∀ x, pLam0 x = p₀ x + lam ^ 2 * torusDiv E0 x) ∧
        (∀ x j, vLam0 x j = v₀ x j) := by rfl

end ElectroDiffusionAndLimit

/-! ### 2. Error Variables and Equivalent Reduced Error System -/

section ErrorVariablesAndReducedSystem

/-- Membership in `timeInterval (min T₁ T₂)` splits into membership in both intervals. -/
@[grind =]
theorem mem_timeInterval_min_iff {T₁ T₂ : WithTop ℝ} {t : ℝ} :
    t ∈ timeInterval (min T₁ T₂) ↔ t ∈ timeInterval T₁ ∧ t ∈ timeInterval T₂ := by
  simp only [mem_timeInterval_iff, lt_min_iff]
  tauto

/-- Pointwise scalar error `f̃^λ(t, x) = f^λ(t, x) - f(t, x)` between the `λ`-dependent field and
its quasineutral limit. -/
def errScalar (fLam f : ℝ → UnitAddTorus (Fin 3) → ℝ)
    (t : ℝ) (x : UnitAddTorus (Fin 3)) : ℝ :=
  fLam t x - f t x

theorem errScalar_def (fLam f : ℝ → UnitAddTorus (Fin 3) → ℝ) :
    errScalar fLam f = fun t x ↦ fLam t x - f t x := by rfl

@[simp, grind =]
theorem errScalar_apply (fLam f : ℝ → UnitAddTorus (Fin 3) → ℝ)
    (t : ℝ) (x : UnitAddTorus (Fin 3)) :
    errScalar fLam f t x = fLam t x - f t x := by rfl

/-- Pointwise vector error `F̃^λ(t, x, j) = F^λ(t, x, j) - F(t, x, j)` between a `λ`-dependent 3D
vector field and its quasineutral limit. -/
def errVec (FLam F : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ)
    (t : ℝ) (x : UnitAddTorus (Fin 3)) (j : Fin 3) : ℝ :=
  FLam t x j - F t x j

theorem errVec_def (FLam F : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ) :
    errVec FLam F = fun t x j ↦ FLam t x j - F t x j := by rfl

@[simp, grind =]
theorem errVec_apply (FLam F : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ)
    (t : ℝ) (x : UnitAddTorus (Fin 3)) (j : Fin 3) :
    errVec FLam F t x j = FLam t x j - F t x j := by rfl

/-- Total ionic concentration error `z̃^λ = ñ^λ + p̃^λ`. -/
def errTotalDensity (nLam pLam n p : ℝ → UnitAddTorus (Fin 3) → ℝ)
    (t : ℝ) (x : UnitAddTorus (Fin 3)) : ℝ :=
  errScalar nLam n t x + errScalar pLam p t x

theorem errTotalDensity_def (nLam pLam n p : ℝ → UnitAddTorus (Fin 3) → ℝ) :
    errTotalDensity nLam pLam n p =
      fun t x ↦ errScalar nLam n t x + errScalar pLam p t x := by rfl

@[simp, grind =]
theorem errTotalDensity_apply (nLam pLam n p : ℝ → UnitAddTorus (Fin 3) → ℝ)
    (t : ℝ) (x : UnitAddTorus (Fin 3)) :
    errTotalDensity nLam pLam n p t x = errScalar nLam n t x + errScalar pLam p t x := by rfl

/-- Smoothness of `errScalar fLam f` on the joint existence interval `[0, min T₀ TStar)`. -/
theorem isSmoothOnTimeTorus_errScalar {T₀ TStar : WithTop ℝ}
    {fLam f : ℝ → UnitAddTorus (Fin 3) → ℝ}
    (hfLam : IsSmoothOnTimeTorus TStar fLam) (hf : IsSmoothOnTimeTorus T₀ f) :
    IsSmoothOnTimeTorus (min T₀ TStar) (errScalar fLam f) :=
  (hfLam.mono (min_le_right T₀ TStar)).sub (hf.mono (min_le_left T₀ TStar))

/-- Smoothness of `errVec FLam F` on the joint existence interval `[0, min T₀ TStar)`. -/
theorem isSmoothVecOnTimeTorus_errVec {T₀ TStar : WithTop ℝ}
    {FLam F : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hFLam : IsSmoothVecOnTimeTorus TStar FLam) (hF : IsSmoothVecOnTimeTorus T₀ F) :
    IsSmoothVecOnTimeTorus (min T₀ TStar) (errVec FLam F) :=
  (hFLam.mono (min_le_right T₀ TStar)).sub (hF.mono (min_le_left T₀ TStar))

/-- Smoothness of `errTotalDensity nLam pLam n p` on `[0, min T₀ TStar)`. -/
theorem isSmoothOnTimeTorus_errTotalDensity {T₀ TStar : WithTop ℝ}
    {nLam pLam n p : ℝ → UnitAddTorus (Fin 3) → ℝ}
    (hnLam : IsSmoothOnTimeTorus TStar nLam) (hpLam : IsSmoothOnTimeTorus TStar pLam)
    (hn : IsSmoothOnTimeTorus T₀ n) (hp : IsSmoothOnTimeTorus T₀ p) :
    IsSmoothOnTimeTorus (min T₀ TStar) (errTotalDensity nLam pLam n p) :=
  (isSmoothOnTimeTorus_errScalar hnLam hn).add (isSmoothOnTimeTorus_errScalar hpLam hp)

/-- Divergence commutes with the vector Laplacian for smooth vector fields on
`UnitAddTorus (Fin 3)`. -/
theorem torusDiv_torusVecLaplacian {F : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hF : IsSmoothTorusVec F) (x : UnitAddTorus (Fin 3)) :
    torusDiv (torusVecLaplacian F) x = torusLaplacian (torusDiv F) x := by
  have hF' := (isSmoothTorusVec_iff F).1 hF
  rw [torusDiv_apply, torusLaplacian_apply]
  simp_rw [torusVecLaplacian_apply, torusLaplacian_def]
  have hstep : ∀ j : Fin 3,
      TauCeti.UnitAddTorus.torusPartDeriv
          (fun y ↦ ∑ k : Fin 3, TauCeti.UnitAddTorus.torusPartDeriv
            (TauCeti.UnitAddTorus.torusPartDeriv (fun z ↦ F z j) k) k y) j x =
        ∑ k : Fin 3, TauCeti.UnitAddTorus.torusPartDeriv
          (TauCeti.UnitAddTorus.torusPartDeriv
            (TauCeti.UnitAddTorus.torusPartDeriv (fun z ↦ F z j) k) k) j x := fun j ↦
    torusPartDeriv_finsetSum Finset.univ
      (fun k _ ↦ ((hF' j).torusPartDeriv k).torusPartDeriv k) j x
  simp_rw [hstep]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : TauCeti.UnitAddTorus.torusPartDeriv (torusDiv F) k =
      fun y ↦ ∑ j : Fin 3, TauCeti.UnitAddTorus.torusPartDeriv
        (TauCeti.UnitAddTorus.torusPartDeriv (fun z ↦ F z j) j) k y := funext fun y ↦ by
    rw [torusDiv_def]
    exact torusPartDeriv_finsetSum Finset.univ (fun j _ ↦ (hF' j).torusPartDeriv j) k y
  rw [h1, torusPartDeriv_finsetSum Finset.univ
    (fun j _ ↦ ((hF' j).torusPartDeriv j).torusPartDeriv k) k x]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [torusPartDeriv_comm ((hF' j).torusPartDeriv k) k j x]
  have hinner : TauCeti.UnitAddTorus.torusPartDeriv
        (TauCeti.UnitAddTorus.torusPartDeriv (fun z ↦ F z j) k) j =
      TauCeti.UnitAddTorus.torusPartDeriv
        (TauCeti.UnitAddTorus.torusPartDeriv (fun z ↦ F z j) j) k :=
    funext fun y ↦ torusPartDeriv_comm (hF' j) k j y
  rw [hinner]

section ErrorSystemEquations
variable {lam μ : ℝ} {D : UnitAddTorus (Fin 3) → ℝ} {T₀ TStar : WithTop ℝ}
  {nLam pLam ΦLam pressLam n p Φ press : ℝ → UnitAddTorus (Fin 3) → ℝ}
  {ELam vLam E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}

/-- Potential representation of the electric field error: `Ẽ^λ = -∇Φ̃^λ`. -/
theorem errElectric_eq_neg_grad_errPot
    (hSol : IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam)
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    {t : ℝ} (ht : t ∈ timeInterval (min T₀ TStar)) (x : UnitAddTorus (Fin 3)) (j : Fin 3) :
    errVec ELam E t x j = -torusGrad (errScalar ΦLam Φ t) x j := by
  obtain ⟨ht0, htS⟩ := mem_timeInterval_min_iff.1 ht
  rw [errVec_apply, hSol.electric_eq htS x j, hLim.electric_eq ht0 x j,
    errScalar_def, torusGrad_sub (hSol.smooth_ΦLam.at_time htS) (hLim.smooth_Φ.at_time ht0) x j]
  ring

/-- Potential representation of the time-differentiated electric field error:
`∂_t Ẽ^λ = -∇(∂_t Φ̃^λ)`. -/
theorem errElectric_timeDeriv_eq_neg_grad
    (hSol : IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam)
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    {t : ℝ} (ht : t ∈ timeInterval (min T₀ TStar)) (x : UnitAddTorus (Fin 3)) (j : Fin 3) :
    vecTimeDeriv (errVec ELam E) t x j =
      -torusGrad (timeDeriv (errScalar ΦLam Φ) t) x j := by
  have hΦTil := isSmoothOnTimeTorus_errScalar hSol.smooth_ΦLam hLim.smooth_Φ
  have hETil := isSmoothVecOnTimeTorus_errVec hSol.smooth_ELam hLim.smooth_E
  have heq := timeDeriv_eq_of_eventuallyEq ((isSmoothVecOnTimeTorus_iff _ _).1 hETil j)
    ((isSmoothVecOnTimeTorus_iff _ _).1 hΦTil.torusGrad.neg j) ht x
    fun s hs ↦ errElectric_eq_neg_grad_errPot hSol hLim hs x j
  rw [vecTimeDeriv_apply, heq,
    timeDeriv_neg ((isSmoothVecOnTimeTorus_iff _ _).1 hΦTil.torusGrad j) ht x,
    ← vecTimeDeriv_apply (fun s ↦ torusGrad (errScalar ΦLam Φ s)),
    timeDeriv_torusGrad hΦTil ht x j]

/-- Raw negative-charge error equation:
`∂_t ñ^λ = div (∇ñ^λ + n Ẽ^λ + ñ^λ (Ẽ^λ + E) - ñ^λ (ṽ^λ + v) - n ṽ^λ)`. -/
theorem err_negCharge_eq
    (hSol : IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam)
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    {t : ℝ} (ht : t ∈ timeInterval (min T₀ TStar)) (x : UnitAddTorus (Fin 3)) :
    timeDeriv (errScalar nLam n) t x =
      torusDiv (fun y j ↦
        torusGrad (errScalar nLam n t) y j +
          n t y * errVec ELam E t y j +
          errScalar nLam n t y * (errVec ELam E t y j + E t y j) -
          errScalar nLam n t y * (errVec vLam v t y j + v t y j) -
          n t y * errVec vLam v t y j) x := by
  obtain ⟨ht0, htS⟩ := mem_timeInterval_min_iff.1 ht
  have hnL := hSol.smooth_nLam.at_time htS
  have hΦL := hSol.smooth_ΦLam.at_time htS
  have hvL := hSol.smooth_vLam.at_time htS
  have hn0 := hLim.smooth_n.at_time ht0
  have hE0 := hLim.smooth_E.at_time ht0
  have hv0 := hLim.smooth_v.at_time ht0
  rw [errScalar_def, timeDeriv_sub (hSol.smooth_nLam.mono (min_le_right _ _))
    (hLim.smooth_n.mono (min_le_left _ _)) ht x,
    hSol.negCharge_eq htS x, hLim.negCharge_eq ht0 x,
    ← torusDiv_sub
      ((hnL.torusGrad.sub (hΦL.torusGrad.scalar_mul hnL)).sub (hvL.scalar_mul hnL))
      ((hn0.torusGrad.add (hE0.scalar_mul hn0)).sub (hv0.scalar_mul hn0)) x]
  congr 1
  funext y j
  have hEL := hSol.electric_eq htS y j
  have hgrad := torusGrad_sub hnL hn0 y j
  simp only [errVec_apply] at hgrad ⊢
  rw [hgrad]
  linarith [congrArg (fun z ↦ nLam t y * z) hEL]

/-- Raw positive-charge error equation:
`∂_t p̃^λ = div (∇p̃^λ - p Ẽ^λ - p̃^λ (Ẽ^λ + E) - p̃^λ (ṽ^λ + v) - p ṽ^λ)`. -/
theorem err_posCharge_eq
    (hSol : IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam)
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    {t : ℝ} (ht : t ∈ timeInterval (min T₀ TStar)) (x : UnitAddTorus (Fin 3)) :
    timeDeriv (errScalar pLam p) t x =
      torusDiv (fun y j ↦
        torusGrad (errScalar pLam p t) y j -
          p t y * errVec ELam E t y j -
          errScalar pLam p t y * (errVec ELam E t y j + E t y j) -
          errScalar pLam p t y * (errVec vLam v t y j + v t y j) -
          p t y * errVec vLam v t y j) x := by
  obtain ⟨ht0, htS⟩ := mem_timeInterval_min_iff.1 ht
  have hpL := hSol.smooth_pLam.at_time htS
  have hΦL := hSol.smooth_ΦLam.at_time htS
  have hvL := hSol.smooth_vLam.at_time htS
  have hp0 := hLim.smooth_p.at_time ht0
  have hE0 := hLim.smooth_E.at_time ht0
  have hv0 := hLim.smooth_v.at_time ht0
  rw [errScalar_def, timeDeriv_sub (hSol.smooth_pLam.mono (min_le_right _ _))
    (hLim.smooth_p.mono (min_le_left _ _)) ht x,
    hSol.posCharge_eq htS x, hLim.posCharge_eq ht0 x,
    ← torusDiv_sub
      ((hpL.torusGrad.add (hΦL.torusGrad.scalar_mul hpL)).sub (hvL.scalar_mul hpL))
      ((hp0.torusGrad.sub (hE0.scalar_mul hp0)).sub (hv0.scalar_mul hp0)) x]
  congr 1
  funext y j
  have hEL := hSol.electric_eq htS y j
  have hgrad := torusGrad_sub hpL hp0 y j
  simp only [errVec_apply] at hgrad ⊢
  rw [hgrad]
  linarith [congrArg (fun z ↦ pLam t y * z) hEL]

/-- Raw Poisson error equation: `-λ² div Ẽ^λ = ñ^λ - p̃^λ + λ² div E`. -/
theorem err_poisson_eq
    (hSol : IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam)
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    {t : ℝ} (ht : t ∈ timeInterval (min T₀ TStar)) (x : UnitAddTorus (Fin 3)) :
    -lam ^ 2 * torusDiv (errVec ELam E t) x =
      errScalar nLam n t x - errScalar pLam p t x + lam ^ 2 * torusDiv (E t) x := by
  obtain ⟨ht0, htS⟩ := mem_timeInterval_min_iff.1 ht
  rw [errVec_def, torusDiv_sub (hSol.smooth_ELam.at_time htS) (hLim.smooth_E.at_time ht0) x]
  have hp := hSol.poisson_div_eq htS x
  have hn := hLim.neutrality_eq ht0 x
  simp only [errScalar_apply]
  linarith

/-- Raw momentum error equation for `ṽ^λ = v^λ - v`. -/
theorem err_momentum_raw_eq
    (hSol : IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam)
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    {t : ℝ} (ht : t ∈ timeInterval (min T₀ TStar)) (x : UnitAddTorus (Fin 3)) (k : Fin 3) :
    vecTimeDeriv (errVec vLam v) t x k +
      torusAdvect (errVec vLam v t) (errVec vLam v t) x k +
      torusAdvect (v t) (errVec vLam v t) x k +
      torusAdvect (errVec vLam v t) (v t) x k +
      torusGrad (errScalar pressLam press t) x k -
      μ * torusVecLaplacian (errVec vLam v t) x k =
        -(errScalar nLam n t x - errScalar pLam p t x) *
          (errVec ELam E t x k + E t x k) -
        (n t x - p t x) * errVec ELam E t x k := by
  obtain ⟨ht0, htS⟩ := mem_timeInterval_min_iff.1 ht
  have hvL := hSol.smooth_vLam.at_time htS
  have hv0 := hLim.smooth_v.at_time ht0
  have hvt : vecTimeDeriv (errVec vLam v) t x k =
      vecTimeDeriv vLam t x k - vecTimeDeriv v t x k :=
    vecTimeDeriv_sub (hSol.smooth_vLam.mono (min_le_right _ _))
      (hLim.smooth_v.mono (min_le_left _ _)) ht x k
  have hadv : torusAdvect (errVec vLam v t) (errVec vLam v t) x k +
        torusAdvect (v t) (errVec vLam v t) x k +
        torusAdvect (errVec vLam v t) (v t) x k =
      torusAdvect (vLam t) (vLam t) x k - torusAdvect (v t) (v t) x k := by
    simp only [torusAdvect_apply, errVec_def]
    have hsum : ∀ j : Fin 3,
        TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ vLam t y k - v t y k) j x =
          TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ vLam t y k) j x -
            TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ v t y k) j x := fun j ↦
      torusPartDeriv_sub ((isSmoothTorusVec_iff _).1 hvL k)
        ((isSmoothTorusVec_iff _).1 hv0 k) j x
    simp_rw [hsum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hπ : torusGrad (errScalar pressLam press t) x k =
      torusGrad (pressLam t) x k - torusGrad (press t) x k :=
    torusGrad_sub (hSol.smooth_pressLam.at_time htS) (hLim.smooth_press.at_time ht0) x k
  have hlap : torusVecLaplacian (errVec vLam v t) x k =
      torusVecLaplacian (vLam t) x k - torusVecLaplacian (v t) x k := by
    simp only [torusVecLaplacian_apply, errVec_def]
    exact torusLaplacian_sub ((isSmoothTorusVec_iff _).1 hvL k)
      ((isSmoothTorusVec_iff _).1 hv0 k) x
  have hEL := hSol.electric_eq htS x k
  have hmL := hSol.momentum_eq htS x k
  have hm0 := hLim.momentum_eq ht0 x k
  have hadv' : vecTimeDeriv vLam t x k - vecTimeDeriv v t x k +
      (torusAdvect (errVec vLam v t) (errVec vLam v t) x k +
        torusAdvect (v t) (errVec vLam v t) x k +
        torusAdvect (errVec vLam v t) (v t) x k) =
      vecTimeDeriv vLam t x k - vecTimeDeriv v t x k +
        (torusAdvect (vLam t) (vLam t) x k - torusAdvect (v t) (v t) x k) := by rw [hadv]
  rw [hvt, add_assoc (vecTimeDeriv vLam t x k - vecTimeDeriv v t x k),
    add_assoc (vecTimeDeriv vLam t x k - vecTimeDeriv v t x k), hadv', hπ, hlap]
  simp only [errScalar_apply, errVec_apply]
  have hforce : (nLam t x - pLam t x) * torusGrad (ΦLam t) x k =
      -(nLam t x - pLam t x) * ELam t x k := by rw [hEL]; ring
  linarith

/-- Incompressibility of the velocity error: `div ṽ^λ = 0`. -/
theorem err_div_vel_eq
    (hSol : IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam)
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    {t : ℝ} (ht : t ∈ timeInterval (min T₀ TStar)) (x : UnitAddTorus (Fin 3)) :
    torusDiv (errVec vLam v t) x = 0 := by
  obtain ⟨ht0, htS⟩ := mem_timeInterval_min_iff.1 ht
  rw [errVec_def, torusDiv_sub (hSol.smooth_vLam.at_time htS) (hLim.smooth_v.at_time ht0) x,
    hSol.div_vel_eq htS x, hLim.div_vel_eq ht0 x, sub_self]

/-- Algebraic reconstruction of `ñ^λ` from `(z̃^λ, div Ẽ^λ, div E)`. -/
theorem err_negCharge_decomp
    (hSol : IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam)
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    {t : ℝ} (ht : t ∈ timeInterval (min T₀ TStar)) (x : UnitAddTorus (Fin 3)) :
    errScalar nLam n t x =
      (errTotalDensity nLam pLam n p t x - lam ^ 2 * torusDiv (errVec ELam E t) x -
        lam ^ 2 * torusDiv (E t) x) / 2 := by
  have hp := err_poisson_eq hSol hLim ht x
  rw [errTotalDensity_apply]
  linarith

/-- Algebraic reconstruction of `p̃^λ` from `(z̃^λ, div Ẽ^λ, div E)`. -/
theorem err_posCharge_decomp
    (hSol : IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam)
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    {t : ℝ} (ht : t ∈ timeInterval (min T₀ TStar)) (x : UnitAddTorus (Fin 3)) :
    errScalar pLam p t x =
      (errTotalDensity nLam pLam n p t x + lam ^ 2 * torusDiv (errVec ELam E t) x +
        lam ^ 2 * torusDiv (E t) x) / 2 := by
  have hp := err_poisson_eq hSol hLim ht x
  rw [errTotalDensity_apply]
  linarith

/-- Time-differentiated algebraic reconstruction for `∂_t ñ^λ`. -/
theorem err_negCharge_timeDeriv_decomp
    (hSol : IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam)
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    {t : ℝ} (ht : t ∈ timeInterval (min T₀ TStar)) (x : UnitAddTorus (Fin 3)) :
    timeDeriv (errScalar nLam n) t x =
      (timeDeriv (errTotalDensity nLam pLam n p) t x -
        lam ^ 2 * torusDiv (vecTimeDeriv (errVec ELam E) t) x -
        lam ^ 2 * torusDiv (vecTimeDeriv E t) x) / 2 := by
  have hnTil := isSmoothOnTimeTorus_errScalar hSol.smooth_nLam hLim.smooth_n
  have hzTil := isSmoothOnTimeTorus_errTotalDensity hSol.smooth_nLam hSol.smooth_pLam
    hLim.smooth_n hLim.smooth_p
  have hETil := isSmoothVecOnTimeTorus_errVec hSol.smooth_ELam hLim.smooth_E
  have hEm := hLim.smooth_E.mono (min_le_left T₀ TStar)
  let R : ℝ → UnitAddTorus (Fin 3) → ℝ := fun s y ↦
    (1 / 2 : ℝ) * (errTotalDensity nLam pLam n p s y -
      lam ^ 2 * torusDiv (errVec ELam E s) y - lam ^ 2 * torusDiv (E s) y)
  have hR_sm : IsSmoothOnTimeTorus (min T₀ TStar) R :=
    ((hzTil.sub (hETil.torusDiv.smul (lam ^ 2))).sub (hEm.torusDiv.smul (lam ^ 2))).smul (1 / 2)
  have heq := timeDeriv_eq_of_eventuallyEq hnTil hR_sm ht x fun s hs ↦ by
    rw [err_negCharge_decomp hSol hLim hs x]; dsimp only [R]; ring
  rw [heq]
  dsimp only [R]
  rw [timeDeriv_const_mul
      ((hzTil.sub (hETil.torusDiv.smul (lam ^ 2))).sub (hEm.torusDiv.smul (lam ^ 2))) (1 / 2) ht x,
    timeDeriv_sub (hzTil.sub (hETil.torusDiv.smul (lam ^ 2))) (hEm.torusDiv.smul (lam ^ 2)) ht x,
    timeDeriv_sub hzTil (hETil.torusDiv.smul (lam ^ 2)) ht x,
    timeDeriv_const_mul hETil.torusDiv (lam ^ 2) ht x,
    timeDeriv_const_mul hEm.torusDiv (lam ^ 2) ht x,
    timeDeriv_torusDiv hETil ht x, timeDeriv_torusDiv hEm ht x]
  ring

/-- Time-differentiated algebraic reconstruction for `∂_t p̃^λ`. -/
theorem err_posCharge_timeDeriv_decomp
    (hSol : IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam)
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    {t : ℝ} (ht : t ∈ timeInterval (min T₀ TStar)) (x : UnitAddTorus (Fin 3)) :
    timeDeriv (errScalar pLam p) t x =
      (timeDeriv (errTotalDensity nLam pLam n p) t x +
        lam ^ 2 * torusDiv (vecTimeDeriv (errVec ELam E) t) x +
        lam ^ 2 * torusDiv (vecTimeDeriv E t) x) / 2 := by
  have hnTil := isSmoothOnTimeTorus_errScalar hSol.smooth_nLam hLim.smooth_n
  have hpTil := isSmoothOnTimeTorus_errScalar hSol.smooth_pLam hLim.smooth_p
  have hz : timeDeriv (errTotalDensity nLam pLam n p) t x =
      timeDeriv (errScalar nLam n) t x + timeDeriv (errScalar pLam p) t x :=
    timeDeriv_add hnTil hpTil ht x
  have hn_t := err_negCharge_timeDeriv_decomp hSol hLim ht x
  linarith

private lemma isSmoothTorusVec_scalar_mul_right {F : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    {f : UnitAddTorus (Fin 3) → ℝ} (hF : IsSmoothTorusVec F) (hf : IsSmoothTorus f) :
    IsSmoothTorusVec (fun x j ↦ F x j * f x) := by
  have hfun : (fun x j ↦ F x j * f x) = fun x j ↦ f x * F x j :=
    funext fun x ↦ funext fun j ↦ mul_comm _ _
  rw [hfun]; exact hF.scalar_mul hf

private lemma isSmoothVecOnTimeTorus_scalar_mul_right {TMax : WithTop ℝ}
    {F : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ} {f : ℝ → UnitAddTorus (Fin 3) → ℝ}
    (hF : IsSmoothVecOnTimeTorus TMax F) (hf : IsSmoothOnTimeTorus TMax f) :
    IsSmoothVecOnTimeTorus TMax (fun t x j ↦ F t x j * f t x) := by
  have hfun : (fun t x j ↦ F t x j * f t x) = fun t x j ↦ f t x * F t x j :=
    funext fun t ↦ funext fun x ↦ funext fun j ↦ mul_comm _ _
  rw [hfun]; exact hF.scalar_mul hf

/-- Equivalent reduced error equation for the total ionic concentration error
`z̃^λ = ñ^λ + p̃^λ`. -/
theorem reduced_err_z_eq
    (hSol : IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam)
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    {t : ℝ} (ht : t ∈ timeInterval (min T₀ TStar)) (x : UnitAddTorus (Fin 3)) :
    timeDeriv (errTotalDensity nLam pLam n p) t x =
      torusDiv (fun y j ↦
        torusGrad (errTotalDensity nLam pLam n p t) y j +
          D y * errVec ELam E t y j) x -
      lam ^ 2 * torusDiv (fun y j ↦
        E t y j * torusDiv (errVec ELam E t) y +
          errVec ELam E t y j * torusDiv (E t) y) x -
      lam ^ 2 * torusDiv (fun y j ↦ E t y j * torusDiv (E t) y) x -
      torusDiv (fun y j ↦
        errTotalDensity nLam pLam n p t y * errVec vLam v t y j +
          errTotalDensity nLam pLam n p t y * v t y j) x -
      torusDiv (fun y j ↦ totalDensity n p t y * errVec vLam v t y j) x -
      lam ^ 2 * torusDiv (fun y j ↦
        errVec ELam E t y j * torusDiv (errVec ELam E t) y) x := by
  obtain ⟨ht0, _⟩ := mem_timeInterval_min_iff.1 ht
  have hnTil_sm := (isSmoothOnTimeTorus_errScalar hSol.smooth_nLam hLim.smooth_n).at_time ht
  have hpTil_sm := (isSmoothOnTimeTorus_errScalar hSol.smooth_pLam hLim.smooth_p).at_time ht
  have hzTil_sm := hnTil_sm.add hpTil_sm
  have hETil_sm := (isSmoothVecOnTimeTorus_errVec hSol.smooth_ELam hLim.smooth_E).at_time ht
  have hvTil_sm := (isSmoothVecOnTimeTorus_errVec hSol.smooth_vLam hLim.smooth_v).at_time ht
  have hn_sm := hLim.smooth_n.at_time ht0
  have hp_sm := hLim.smooth_p.at_time ht0
  have hE_sm := hLim.smooth_E.at_time ht0
  have hv_sm := hLim.smooth_v.at_time ht0
  have hD_sm := hLim.smooth_D
  rw [errTotalDensity_def,
    timeDeriv_add (isSmoothOnTimeTorus_errScalar hSol.smooth_nLam hLim.smooth_n)
      (isSmoothOnTimeTorus_errScalar hSol.smooth_pLam hLim.smooth_p) ht x,
    err_negCharge_eq hSol hLim ht x, err_posCharge_eq hSol hLim ht x,
    ← torusDiv_add
      ((((hnTil_sm.torusGrad.add (hETil_sm.scalar_mul hn_sm)).add
        ((hETil_sm.add hE_sm).scalar_mul hnTil_sm)).sub
        ((hvTil_sm.add hv_sm).scalar_mul hnTil_sm)).sub (hvTil_sm.scalar_mul hn_sm))
      ((((hpTil_sm.torusGrad.sub (hETil_sm.scalar_mul hp_sm)).sub
        ((hETil_sm.add hE_sm).scalar_mul hpTil_sm)).sub
        ((hvTil_sm.add hv_sm).scalar_mul hpTil_sm)).sub (hvTil_sm.scalar_mul hp_sm)) x]
  have sfA : IsSmoothTorusVec (fun y j ↦
      torusGrad (errTotalDensity nLam pLam n p t) y j + D y * errVec ELam E t y j) :=
    hzTil_sm.torusGrad.add (hETil_sm.scalar_mul hD_sm)
  have sfB : IsSmoothTorusVec (fun y j ↦
      E t y j * torusDiv (errVec ELam E t) y + errVec ELam E t y j * torusDiv (E t) y) :=
    (isSmoothTorusVec_scalar_mul_right hE_sm hETil_sm.torusDiv).add
      (isSmoothTorusVec_scalar_mul_right hETil_sm hE_sm.torusDiv)
  have sfC : IsSmoothTorusVec (fun y j ↦ E t y j * torusDiv (E t) y) :=
    isSmoothTorusVec_scalar_mul_right hE_sm hE_sm.torusDiv
  have sfD : IsSmoothTorusVec (fun y j ↦
      errTotalDensity nLam pLam n p t y * errVec vLam v t y j +
        errTotalDensity nLam pLam n p t y * v t y j) :=
    (hvTil_sm.scalar_mul hzTil_sm).add (hv_sm.scalar_mul hzTil_sm)
  have sfE : IsSmoothTorusVec (fun y j ↦ totalDensity n p t y * errVec vLam v t y j) :=
    hvTil_sm.scalar_mul (hn_sm.add hp_sm)
  have sfF : IsSmoothTorusVec (fun y j ↦ errVec ELam E t y j * torusDiv (errVec ELam E t) y) :=
    isSmoothTorusVec_scalar_mul_right hETil_sm hETil_sm.torusDiv
  have h1 : lam ^ 2 * torusDiv (fun y j ↦
        E t y j * torusDiv (errVec ELam E t) y + errVec ELam E t y j * torusDiv (E t) y) x =
      torusDiv (fun y j ↦ lam ^ 2 * (E t y j * torusDiv (errVec ELam E t) y +
        errVec ELam E t y j * torusDiv (E t) y)) x := (torusDiv_const_mul sfB (lam ^ 2) x).symm
  have h2 : lam ^ 2 * torusDiv (fun y j ↦ E t y j * torusDiv (E t) y) x =
      torusDiv (fun y j ↦ lam ^ 2 * (E t y j * torusDiv (E t) y)) x :=
    (torusDiv_const_mul sfC (lam ^ 2) x).symm
  have h3 : lam ^ 2 * torusDiv (fun y j ↦ errVec ELam E t y j * torusDiv (errVec ELam E t) y) x =
      torusDiv (fun y j ↦ lam ^ 2 * (errVec ELam E t y j * torusDiv (errVec ELam E t) y)) x :=
    (torusDiv_const_mul sfF (lam ^ 2) x).symm
  rw [h1, h2, h3]
  have hrhs_div :
      torusDiv (fun y j ↦ torusGrad (errTotalDensity nLam pLam n p t) y j +
          D y * errVec ELam E t y j) x -
        torusDiv (fun y j ↦ lam ^ 2 * (E t y j * torusDiv (errVec ELam E t) y +
          errVec ELam E t y j * torusDiv (E t) y)) x -
        torusDiv (fun y j ↦ lam ^ 2 * (E t y j * torusDiv (E t) y)) x -
        torusDiv (fun y j ↦ errTotalDensity nLam pLam n p t y * errVec vLam v t y j +
          errTotalDensity nLam pLam n p t y * v t y j) x -
        torusDiv (fun y j ↦ totalDensity n p t y * errVec vLam v t y j) x -
        torusDiv (fun y j ↦ lam ^ 2 * (errVec ELam E t y j * torusDiv (errVec ELam E t) y)) x =
      torusDiv (fun y j ↦
        (torusGrad (errTotalDensity nLam pLam n p t) y j + D y * errVec ELam E t y j) -
        lam ^ 2 * (E t y j * torusDiv (errVec ELam E t) y +
          errVec ELam E t y j * torusDiv (E t) y) -
        lam ^ 2 * (E t y j * torusDiv (E t) y) -
        (errTotalDensity nLam pLam n p t y * errVec vLam v t y j +
          errTotalDensity nLam pLam n p t y * v t y j) -
        totalDensity n p t y * errVec vLam v t y j -
        lam ^ 2 * (errVec ELam E t y j * torusDiv (errVec ELam E t) y)) x := by
    have sB' := sfB.scalar_mul (isSmoothTorus_const (lam ^ 2))
    have sC' := sfC.scalar_mul (isSmoothTorus_const (lam ^ 2))
    have sF' := sfF.scalar_mul (isSmoothTorus_const (lam ^ 2))
    exact (torusDiv_sub sfA sB' x).symm ▸ (torusDiv_sub (sfA.sub sB') sC' x).symm ▸
      (torusDiv_sub ((sfA.sub sB').sub sC') sfD x).symm ▸
      (torusDiv_sub (((sfA.sub sB').sub sC').sub sfD) sfE x).symm ▸
      (torusDiv_sub ((((sfA.sub sB').sub sC').sub sfD).sub sfE) sF' x).symm ▸ rfl
  simp only [errTotalDensity_def] at hrhs_div
  rw [hrhs_div]
  congr 1; funext y j
  have hgrad := torusGrad_add hnTil_sm hpTil_sm y j
  have hpoisson := err_poisson_eq hSol hLim ht y
  have hDy : n t y - p t y = D y := sub_eq_zero.1 (hLim.neutrality_eq ht0 y)
  have hdiff : errScalar nLam n t y - errScalar pLam p t y =
      -lam ^ 2 * torusDiv (errVec ELam E t) y - lam ^ 2 * torusDiv (E t) y := by linarith
  rw [hgrad, totalDensity_apply]
  have hprod : (errScalar nLam n t y - errScalar pLam p t y) * (errVec ELam E t y j + E t y j) =
      (-lam ^ 2 * torusDiv (errVec ELam E t) y - lam ^ 2 * torusDiv (E t) y) *
        (errVec ELam E t y j + E t y j) := by rw [hdiff]
  have hDeq : (n t y - p t y) * errVec ELam E t y j = D y * errVec ELam E t y j := by rw [hDy]
  linarith

/-- Equivalent reduced electric-field divergence evolution equation for `Ẽ^λ`. -/
theorem reduced_err_electric_eq
    (hSol : IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam)
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    {t : ℝ} (ht : t ∈ timeInterval (min T₀ TStar)) (x : UnitAddTorus (Fin 3)) :
    lam ^ 2 * (timeDeriv (fun s ↦ torusDiv (errVec ELam E s)) t x -
        torusDiv (torusGrad (torusDiv (errVec ELam E t))) x) +
      torusDiv (fun y j ↦ totalDensity n p t y * errVec ELam E t y j) x =
      -lam ^ 2 * (timeDeriv (fun s ↦ torusDiv (E s)) t x -
          torusLaplacian (torusDiv (E t)) x) -
        torusDiv (fun y j ↦ errTotalDensity nLam pLam n p t y * E t y j) x -
        torusDiv (fun y j ↦ errTotalDensity nLam pLam n p t y * errVec ELam E t y j) x +
        torusDiv (fun y j ↦ D y * errVec vLam v t y j) x -
        lam ^ 2 * torusDiv (fun y j ↦
          errVec vLam v t y j * torusDiv (E t) y + v t y j * torusDiv (E t) y) x -
        lam ^ 2 * torusDiv (fun y j ↦
          errVec vLam v t y j * torusDiv (errVec ELam E t) y +
            v t y j * torusDiv (errVec ELam E t) y) x := by
  obtain ⟨ht0, _⟩ := mem_timeInterval_min_iff.1 ht
  have hnTil := isSmoothOnTimeTorus_errScalar hSol.smooth_nLam hLim.smooth_n
  have hpTil := isSmoothOnTimeTorus_errScalar hSol.smooth_pLam hLim.smooth_p
  have hETil := isSmoothVecOnTimeTorus_errVec hSol.smooth_ELam hLim.smooth_E
  have hEm := hLim.smooth_E.mono (min_le_left T₀ TStar)
  have hnTil_sm := hnTil.at_time ht
  have hpTil_sm := hpTil.at_time ht
  have hzTil_sm := hnTil_sm.add hpTil_sm
  have hETil_sm := hETil.at_time ht
  have hvTil_sm := (isSmoothVecOnTimeTorus_errVec hSol.smooth_vLam hLim.smooth_v).at_time ht
  have hn_sm := hLim.smooth_n.at_time ht0
  have hp_sm := hLim.smooth_p.at_time ht0
  have hE_sm := hLim.smooth_E.at_time ht0
  have hv_sm := hLim.smooth_v.at_time ht0
  have hD_sm := hLim.smooth_D
  have hnt_sub_pt : timeDeriv (errScalar nLam n) t x - timeDeriv (errScalar pLam p) t x =
      -lam ^ 2 * timeDeriv (fun s ↦ torusDiv (errVec ELam E s)) t x -
        lam ^ 2 * timeDeriv (fun s ↦ torusDiv (E s)) t x := by
    rw [err_negCharge_timeDeriv_decomp hSol hLim ht x,
      err_posCharge_timeDeriv_decomp hSol hLim ht x,
      timeDeriv_torusDiv hETil ht x, timeDeriv_torusDiv hEm ht x]
    ring
  have hrhs_diff : timeDeriv (errScalar nLam n) t x - timeDeriv (errScalar pLam p) t x =
      torusDiv (fun y j ↦
        (torusGrad (errScalar nLam n t) y j - torusGrad (errScalar pLam p t) y j) +
          totalDensity n p t y * errVec ELam E t y j +
          errTotalDensity nLam pLam n p t y * E t y j +
          errTotalDensity nLam pLam n p t y * errVec ELam E t y j -
          (errScalar nLam n t y - errScalar pLam p t y) * (errVec vLam v t y j + v t y j) -
          D y * errVec vLam v t y j) x := by
    rw [err_negCharge_eq hSol hLim ht x, err_posCharge_eq hSol hLim ht x,
      ← torusDiv_sub
        ((((hnTil_sm.torusGrad.add (hETil_sm.scalar_mul hn_sm)).add
          ((hETil_sm.add hE_sm).scalar_mul hnTil_sm)).sub
          ((hvTil_sm.add hv_sm).scalar_mul hnTil_sm)).sub (hvTil_sm.scalar_mul hn_sm))
        ((((hpTil_sm.torusGrad.sub (hETil_sm.scalar_mul hp_sm)).sub
          ((hETil_sm.add hE_sm).scalar_mul hpTil_sm)).sub
          ((hvTil_sm.add hv_sm).scalar_mul hpTil_sm)).sub (hvTil_sm.scalar_mul hp_sm)) x]
    congr 1; funext y j
    have hDy : n t y - p t y = D y := sub_eq_zero.1 (hLim.neutrality_eq ht0 y)
    rw [totalDensity_apply, errTotalDensity_apply, ← hDy]
    ring
  have hgrad_np : ∀ y j,
      torusGrad (errScalar nLam n t) y j - torusGrad (errScalar pLam p t) y j =
        -lam ^ 2 * torusGrad (torusDiv (errVec ELam E t)) y j -
          lam ^ 2 * torusGrad (torusDiv (E t)) y j := fun y j ↦ by
    rw [← torusGrad_sub hnTil_sm hpTil_sm y j]
    have hfun : (fun z ↦ errScalar nLam n t z - errScalar pLam p t z) =
        fun z ↦ (-lam ^ 2) * torusDiv (errVec ELam E t) z -
          lam ^ 2 * torusDiv (E t) z :=
      funext fun z ↦ by linarith [err_poisson_eq hSol hLim ht z]
    rw [hfun, torusGrad_sub (hETil_sm.torusDiv.smul (-lam ^ 2))
      (hE_sm.torusDiv.smul (lam ^ 2)) y j,
      torusGrad_const_mul hETil_sm.torusDiv (-lam ^ 2) y j,
      torusGrad_const_mul hE_sm.torusDiv (lam ^ 2) y j]
  have hval_np : ∀ y,
      errScalar nLam n t y - errScalar pLam p t y =
        -lam ^ 2 * torusDiv (errVec ELam E t) y - lam ^ 2 * torusDiv (E t) y :=
    fun y ↦ by linarith [err_poisson_eq hSol hLim ht y]
  have s1 := hETil_sm.torusDiv.torusGrad.scalar_mul (isSmoothTorus_const (-lam ^ 2))
  have s2 := hE_sm.torusDiv.torusGrad.scalar_mul (isSmoothTorus_const (-lam ^ 2))
  have s3 : IsSmoothTorusVec (fun y j ↦ totalDensity n p t y * errVec ELam E t y j) :=
    hETil_sm.scalar_mul (hn_sm.add hp_sm)
  have s4 : IsSmoothTorusVec (fun y j ↦ errTotalDensity nLam pLam n p t y * E t y j) :=
    hE_sm.scalar_mul hzTil_sm
  have s5 : IsSmoothTorusVec (fun y j ↦ errTotalDensity nLam pLam n p t y * errVec ELam E t y j) :=
    hETil_sm.scalar_mul hzTil_sm
  have s6 := ((isSmoothTorusVec_scalar_mul_right hvTil_sm hE_sm.torusDiv).add
    (isSmoothTorusVec_scalar_mul_right hv_sm hE_sm.torusDiv)).scalar_mul
    (isSmoothTorus_const (lam ^ 2))
  have s7 := ((isSmoothTorusVec_scalar_mul_right hvTil_sm hETil_sm.torusDiv).add
    (isSmoothTorusVec_scalar_mul_right hv_sm hETil_sm.torusDiv)).scalar_mul
    (isSmoothTorus_const (lam ^ 2))
  have s8 := hvTil_sm.scalar_mul hD_sm
  have hvec_eq : (fun y j ↦
        (torusGrad (errScalar nLam n t) y j - torusGrad (errScalar pLam p t) y j) +
          totalDensity n p t y * errVec ELam E t y j +
          errTotalDensity nLam pLam n p t y * E t y j +
          errTotalDensity nLam pLam n p t y * errVec ELam E t y j -
          (errScalar nLam n t y - errScalar pLam p t y) * (errVec vLam v t y j + v t y j) -
          D y * errVec vLam v t y j) =
      fun y j ↦
        (-lam ^ 2 * torusGrad (torusDiv (errVec ELam E t)) y j +
          -lam ^ 2 * torusGrad (torusDiv (E t)) y j +
          totalDensity n p t y * errVec ELam E t y j +
          errTotalDensity nLam pLam n p t y * E t y j +
          errTotalDensity nLam pLam n p t y * errVec ELam E t y j +
          lam ^ 2 * (errVec vLam v t y j * torusDiv (E t) y + v t y j * torusDiv (E t) y) +
          lam ^ 2 * (errVec vLam v t y j * torusDiv (errVec ELam E t) y +
            v t y j * torusDiv (errVec ELam E t) y)) - D y * errVec vLam v t y j := by
    funext y j; rw [hgrad_np y j, hval_np y]; ring
  rw [hvec_eq,
    torusDiv_sub ((((((s1.add s2).add s3).add s4).add s5).add s6).add s7) s8 x,
    torusDiv_add (((((s1.add s2).add s3).add s4).add s5).add s6) s7 x,
    torusDiv_add ((((s1.add s2).add s3).add s4).add s5) s6 x,
    torusDiv_add (((s1.add s2).add s3).add s4) s5 x,
    torusDiv_add ((s1.add s2).add s3) s4 x,
    torusDiv_add (s1.add s2) s3 x,
    torusDiv_add s1 s2 x] at hrhs_diff
  have hs1 : torusDiv (fun y j ↦ (-lam ^ 2) * torusGrad (torusDiv (errVec ELam E t)) y j) x =
      -lam ^ 2 * torusDiv (torusGrad (torusDiv (errVec ELam E t))) x :=
    torusDiv_const_mul hETil_sm.torusDiv.torusGrad (-lam ^ 2) x
  have hs2 : torusDiv (fun y j ↦ (-lam ^ 2) * torusGrad (torusDiv (E t)) y j) x =
      -lam ^ 2 * torusLaplacian (torusDiv (E t)) x := by
    rw [torusDiv_const_mul hE_sm.torusDiv.torusGrad (-lam ^ 2) x, torusDiv_torusGrad]
  have hs6 : torusDiv (fun y j ↦ lam ^ 2 * (errVec vLam v t y j * torusDiv (E t) y +
      v t y j * torusDiv (E t) y)) x =
      lam ^ 2 * torusDiv (fun y j ↦
        errVec vLam v t y j * torusDiv (E t) y + v t y j * torusDiv (E t) y) x :=
    torusDiv_const_mul ((isSmoothTorusVec_scalar_mul_right hvTil_sm hE_sm.torusDiv).add
      (isSmoothTorusVec_scalar_mul_right hv_sm hE_sm.torusDiv)) (lam ^ 2) x
  have hs7 : torusDiv (fun y j ↦ lam ^ 2 * (errVec vLam v t y j * torusDiv (errVec ELam E t) y +
      v t y j * torusDiv (errVec ELam E t) y)) x =
      lam ^ 2 * torusDiv (fun y j ↦ errVec vLam v t y j * torusDiv (errVec ELam E t) y +
        v t y j * torusDiv (errVec ELam E t) y) x :=
    torusDiv_const_mul ((isSmoothTorusVec_scalar_mul_right hvTil_sm hETil_sm.torusDiv).add
      (isSmoothTorusVec_scalar_mul_right hv_sm hETil_sm.torusDiv)) (lam ^ 2) x
  rw [hs1, hs2, hs6, hs7] at hrhs_diff
  linarith

/-- Equivalent reduced velocity error equation for `ṽ^λ = v^λ - v`. -/
theorem reduced_err_vel_eq
    (hSol : IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam)
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    {t : ℝ} (ht : t ∈ timeInterval (min T₀ TStar)) (x : UnitAddTorus (Fin 3)) (k : Fin 3) :
    vecTimeDeriv (errVec vLam v) t x k +
      torusAdvect (errVec vLam v t) (errVec vLam v t) x k +
      torusAdvect (v t) (errVec vLam v t) x k +
      torusAdvect (errVec vLam v t) (v t) x k +
      torusGrad (errScalar pressLam press t) x k -
      μ * torusVecLaplacian (errVec vLam v t) x k =
        lam ^ 2 * (errVec ELam E t x k * torusDiv (E t) x) +
        lam ^ 2 * (E t x k * torusDiv (errVec ELam E t) x) +
        lam ^ 2 * (E t x k * torusDiv (E t) x) -
        D x * errVec ELam E t x k +
        lam ^ 2 * (errVec ELam E t x k * torusDiv (errVec ELam E t) x) := by
  obtain ⟨ht0, _⟩ := mem_timeInterval_min_iff.1 ht
  rw [err_momentum_raw_eq hSol hLim ht x k]
  have hpoisson := err_poisson_eq hSol hLim ht x
  have hDx : n t x - p t x = D x := sub_eq_zero.1 (hLim.neutrality_eq ht0 x)
  have hnp : -(errScalar nLam n t x - errScalar pLam p t x) =
      lam ^ 2 * torusDiv (errVec ELam E t) x + lam ^ 2 * torusDiv (E t) x := by linarith
  rw [hnp, hDx]; ring

/-- Incompressibility in the reduced error system (`div ṽ^λ = 0`). -/
theorem reduced_err_div_vel_eq
    (hSol : IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam)
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    {t : ℝ} (ht : t ∈ timeInterval (min T₀ TStar)) (x : UnitAddTorus (Fin 3)) :
    torusDiv (errVec vLam v t) x = 0 :=
  err_div_vel_eq hSol hLim ht x

/-- Time-differentiated reduced error equation for `∂_t z̃^λ`. -/
theorem reduced_err_z_timeDeriv_eq
    (hSol : IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam)
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    {t : ℝ} (ht : t ∈ timeInterval (min T₀ TStar)) (x : UnitAddTorus (Fin 3)) :
    timeDeriv (timeDeriv (errTotalDensity nLam pLam n p)) t x =
      torusDiv (fun y j ↦
        torusGrad (timeDeriv (errTotalDensity nLam pLam n p) t) y j +
          D y * vecTimeDeriv (errVec ELam E) t y j) x -
      lam ^ 2 * torusDiv (vecTimeDeriv (fun s y j ↦
        E s y j * torusDiv (errVec ELam E s) y +
          errVec ELam E s y j * torusDiv (E s) y) t) x -
      lam ^ 2 * torusDiv (vecTimeDeriv (fun s y j ↦
        E s y j * torusDiv (E s) y) t) x -
      torusDiv (vecTimeDeriv (fun s y j ↦
        errTotalDensity nLam pLam n p s y * errVec vLam v s y j +
          errTotalDensity nLam pLam n p s y * v s y j) t) x -
      torusDiv (vecTimeDeriv (fun s y j ↦
        totalDensity n p s y * errVec vLam v s y j) t) x -
      lam ^ 2 * torusDiv (vecTimeDeriv (fun s y j ↦
        errVec ELam E s y j * torusDiv (errVec ELam E s) y) t) x := by
  have hz := isSmoothOnTimeTorus_errTotalDensity hSol.smooth_nLam hSol.smooth_pLam
    hLim.smooth_n hLim.smooth_p
  have hET := isSmoothVecOnTimeTorus_errVec hSol.smooth_ELam hLim.smooth_E
  have hvT := isSmoothVecOnTimeTorus_errVec hSol.smooth_vLam hLim.smooth_v
  have hEm := hLim.smooth_E.mono (min_le_left T₀ TStar)
  have hvm := hLim.smooth_v.mono (min_le_left T₀ TStar)
  have hZm := (hLim.smooth_n.totalDensity hLim.smooth_p).mono (min_le_left T₀ TStar)
  have hDm := isSmoothOnTimeTorus_of_spatial (min T₀ TStar) hLim.smooth_D
  have sA := hz.torusGrad.add (hET.scalar_mul hDm)
  have sB := (isSmoothVecOnTimeTorus_scalar_mul_right hEm hET.torusDiv).add
    (isSmoothVecOnTimeTorus_scalar_mul_right hET hEm.torusDiv)
  have sC := isSmoothVecOnTimeTorus_scalar_mul_right hEm hEm.torusDiv
  have sD := (hvT.scalar_mul hz).add (hvm.scalar_mul hz)
  have sE := hvT.scalar_mul hZm
  have sF := isSmoothVecOnTimeTorus_scalar_mul_right hET hET.torusDiv
  let R : ℝ → UnitAddTorus (Fin 3) → ℝ := fun s y ↦
    torusDiv (fun q j ↦ torusGrad (errTotalDensity nLam pLam n p s) q j +
      D q * errVec ELam E s q j) y -
    lam ^ 2 * torusDiv (fun q j ↦ E s q j * torusDiv (errVec ELam E s) q +
      errVec ELam E s q j * torusDiv (E s) q) y -
    lam ^ 2 * torusDiv (fun q j ↦ E s q j * torusDiv (E s) q) y -
    torusDiv (fun q j ↦ errTotalDensity nLam pLam n p s q * errVec vLam v s q j +
      errTotalDensity nLam pLam n p s q * v s q j) y -
    torusDiv (fun q j ↦ totalDensity n p s q * errVec vLam v s q j) y -
    lam ^ 2 * torusDiv (fun q j ↦ errVec ELam E s q j * torusDiv (errVec ELam E s) q) y
  have hR_sm : IsSmoothOnTimeTorus (min T₀ TStar) R :=
    (((((sA.torusDiv.sub (sB.torusDiv.smul (lam ^ 2))).sub (sC.torusDiv.smul (lam ^ 2))).sub
      sD.torusDiv).sub sE.torusDiv).sub (sF.torusDiv.smul (lam ^ 2)))
  have heq := timeDeriv_eq_of_eventuallyEq hz.timeDeriv hR_sm ht x fun s hs ↦
    reduced_err_z_eq hSol hLim hs x
  rw [heq]; dsimp only [R]
  rw [timeDeriv_sub
      ((((sA.torusDiv.sub (sB.torusDiv.smul (lam ^ 2))).sub (sC.torusDiv.smul (lam ^ 2))).sub
        sD.torusDiv).sub sE.torusDiv) (sF.torusDiv.smul (lam ^ 2)) ht x,
    timeDeriv_sub
      (((sA.torusDiv.sub (sB.torusDiv.smul (lam ^ 2))).sub (sC.torusDiv.smul (lam ^ 2))).sub
        sD.torusDiv) sE.torusDiv ht x,
    timeDeriv_sub ((sA.torusDiv.sub (sB.torusDiv.smul (lam ^ 2))).sub
      (sC.torusDiv.smul (lam ^ 2))) sD.torusDiv ht x,
    timeDeriv_sub (sA.torusDiv.sub (sB.torusDiv.smul (lam ^ 2)))
      (sC.torusDiv.smul (lam ^ 2)) ht x,
    timeDeriv_sub sA.torusDiv (sB.torusDiv.smul (lam ^ 2)) ht x,
    timeDeriv_const_mul sB.torusDiv (lam ^ 2) ht x,
    timeDeriv_const_mul sC.torusDiv (lam ^ 2) ht x,
    timeDeriv_const_mul sF.torusDiv (lam ^ 2) ht x,
    timeDeriv_torusDiv sA ht x, timeDeriv_torusDiv sB ht x, timeDeriv_torusDiv sC ht x,
    timeDeriv_torusDiv sD ht x, timeDeriv_torusDiv sE ht x, timeDeriv_torusDiv sF ht x]
  have hsA_eq : vecTimeDeriv (fun s y j ↦
      torusGrad (errTotalDensity nLam pLam n p s) y j + D y * errVec ELam E s y j) t =
      fun y j ↦ torusGrad (timeDeriv (errTotalDensity nLam pLam n p) t) y j +
        D y * vecTimeDeriv (errVec ELam E) t y j := by
    funext y j
    rw [vecTimeDeriv_add hz.torusGrad (hET.scalar_mul hDm) ht y j,
      timeDeriv_torusGrad hz ht y j, vecTimeDeriv_scalar_mul hDm hET ht y j,
      timeDeriv_of_spatial D (mem_timeInterval_iff.1 ht).1 y, zero_mul, zero_add]
  rw [hsA_eq]

/-- Time-differentiated reduced electric-field divergence evolution equation for `∂_t Ẽ^λ`. -/
theorem reduced_err_electric_timeDeriv_eq
    (hSol : IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam)
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    {t : ℝ} (ht : t ∈ timeInterval (min T₀ TStar)) (x : UnitAddTorus (Fin 3)) :
    lam ^ 2 * (timeDeriv (fun s ↦ torusDiv (vecTimeDeriv (errVec ELam E) s)) t x -
        torusDiv (torusGrad (torusDiv (vecTimeDeriv (errVec ELam E) t))) x) +
      torusDiv (vecTimeDeriv (fun s y j ↦
        totalDensity n p s y * errVec ELam E s y j) t) x =
      -lam ^ 2 * torusDiv (vecTimeDeriv (fun s y j ↦
          vecTimeDeriv E s y j - torusVecLaplacian (E s) y j) t) x -
        torusDiv (vecTimeDeriv (fun s y j ↦
          errTotalDensity nLam pLam n p s y * E s y j) t) x -
        torusDiv (vecTimeDeriv (fun s y j ↦
          errTotalDensity nLam pLam n p s y * errVec ELam E s y j) t) x +
        torusDiv (fun y j ↦ D y * vecTimeDeriv (errVec vLam v) t y j) x -
        lam ^ 2 * torusDiv (vecTimeDeriv (fun s y j ↦
          errVec vLam v s y j * torusDiv (E s) y + v s y j * torusDiv (E s) y) t) x -
        lam ^ 2 * torusDiv (vecTimeDeriv (fun s y j ↦
          errVec vLam v s y j * torusDiv (errVec ELam E s) y +
            v s y j * torusDiv (errVec ELam E s) y) t) x := by
  have hz := isSmoothOnTimeTorus_errTotalDensity hSol.smooth_nLam hSol.smooth_pLam
    hLim.smooth_n hLim.smooth_p
  have hET := isSmoothVecOnTimeTorus_errVec hSol.smooth_ELam hLim.smooth_E
  have hvT := isSmoothVecOnTimeTorus_errVec hSol.smooth_vLam hLim.smooth_v
  have hEm := hLim.smooth_E.mono (min_le_left T₀ TStar)
  have hvm := hLim.smooth_v.mono (min_le_left T₀ TStar)
  have hZm := (hLim.smooth_n.totalDensity hLim.smooth_p).mono (min_le_left T₀ TStar)
  have hDm := isSmoothOnTimeTorus_of_spatial (min T₀ TStar) hLim.smooth_D
  have sZ := hET.scalar_mul hZm
  have sE0 := hEm.vecTimeDeriv.sub hEm.torusVecLaplacian
  have s1 := hEm.scalar_mul hz
  have s2 := hET.scalar_mul hz
  have s3 := hvT.scalar_mul hDm
  have s4 := (isSmoothVecOnTimeTorus_scalar_mul_right hvT hEm.torusDiv).add
    (isSmoothVecOnTimeTorus_scalar_mul_right hvm hEm.torusDiv)
  have s5 := (isSmoothVecOnTimeTorus_scalar_mul_right hvT hET.torusDiv).add
    (isSmoothVecOnTimeTorus_scalar_mul_right hvm hET.torusDiv)
  let L : ℝ → UnitAddTorus (Fin 3) → ℝ := fun s y ↦
    lam ^ 2 * (timeDeriv (fun r ↦ torusDiv (errVec ELam E r)) s y -
      torusDiv (torusGrad (torusDiv (errVec ELam E s))) y) +
    torusDiv (fun q j ↦ totalDensity n p s q * errVec ELam E s q j) y
  let R : ℝ → UnitAddTorus (Fin 3) → ℝ := fun s y ↦
    (-lam ^ 2) * torusDiv (fun q j ↦ vecTimeDeriv E s q j - torusVecLaplacian (E s) q j) y -
    torusDiv (fun q j ↦ errTotalDensity nLam pLam n p s q * E s q j) y -
    torusDiv (fun q j ↦ errTotalDensity nLam pLam n p s q * errVec ELam E s q j) y +
    torusDiv (fun q j ↦ D q * errVec vLam v s q j) y -
    lam ^ 2 * torusDiv (fun q j ↦
      errVec vLam v s q j * torusDiv (E s) q + v s q j * torusDiv (E s) q) y -
    lam ^ 2 * torusDiv (fun q j ↦
      errVec vLam v s q j * torusDiv (errVec ELam E s) q +
        v s q j * torusDiv (errVec ELam E s) q) y
  have hL_sm : IsSmoothOnTimeTorus (min T₀ TStar) L :=
    ((hET.torusDiv.timeDeriv.sub hET.torusDiv.torusGrad.torusDiv).smul (lam ^ 2)).add sZ.torusDiv
  have hR_sm : IsSmoothOnTimeTorus (min T₀ TStar) R :=
    (((((sE0.torusDiv.smul (-lam ^ 2)).sub s1.torusDiv).sub s2.torusDiv).add s3.torusDiv).sub
      (s4.torusDiv.smul (lam ^ 2))).sub (s5.torusDiv.smul (lam ^ 2))
  have hLR_pt : ∀ s ∈ timeInterval (min T₀ TStar), L s x = R s x := fun s hs ↦ by
    have hred := reduced_err_electric_eq hSol hLim hs x
    have hdt_E := timeDeriv_torusDiv hEm hs x
    have hdiv_E0 : torusDiv (fun q j ↦ vecTimeDeriv E s q j - torusVecLaplacian (E s) q j) x =
        timeDeriv (fun r ↦ torusDiv (E r)) s x - torusLaplacian (torusDiv (E s)) x := by
      rw [torusDiv_sub (hEm.vecTimeDeriv.at_time hs) (hEm.torusVecLaplacian.at_time hs) x,
        hdt_E, torusDiv_torusVecLaplacian (hEm.at_time hs) x]
    dsimp only [L, R]; rw [hdiv_E0]; linarith
  have hdt := timeDeriv_eq_of_eventuallyEq hL_sm hR_sm ht x hLR_pt
  dsimp only [L, R] at hdt
  rw [timeDeriv_add ((hET.torusDiv.timeDeriv.sub hET.torusDiv.torusGrad.torusDiv).smul (lam ^ 2))
      sZ.torusDiv ht x,
    timeDeriv_const_mul (hET.torusDiv.timeDeriv.sub hET.torusDiv.torusGrad.torusDiv)
      (lam ^ 2) ht x,
    timeDeriv_sub hET.torusDiv.timeDeriv hET.torusDiv.torusGrad.torusDiv ht x,
    timeDeriv_torusDiv hET.torusDiv.torusGrad ht x, timeDeriv_torusDiv sZ ht x] at hdt
  have hdiv_dt_comm : timeDeriv (fun s ↦ timeDeriv (fun r ↦ torusDiv (errVec ELam E r)) s) t x =
      timeDeriv (fun s ↦ torusDiv (vecTimeDeriv (errVec ELam E) s)) t x :=
    timeDeriv_eq_of_eventuallyEq hET.torusDiv.timeDeriv hET.vecTimeDeriv.torusDiv ht x
      fun s hs ↦ timeDeriv_torusDiv hET hs x
  have hgrad_div_comm : vecTimeDeriv (fun s ↦ torusGrad (torusDiv (errVec ELam E s))) t =
      torusGrad (torusDiv (vecTimeDeriv (errVec ELam E) t)) := by
    funext y j
    rw [timeDeriv_torusGrad hET.torusDiv ht y j]
    have hfun : timeDeriv (fun s ↦ torusDiv (errVec ELam E s)) t =
        torusDiv (vecTimeDeriv (errVec ELam E) t) :=
      funext fun z ↦ timeDeriv_torusDiv hET ht z
    rw [hfun]
  rw [hdiv_dt_comm, hgrad_div_comm] at hdt
  rw [timeDeriv_sub ((((sE0.torusDiv.smul (-lam ^ 2)).sub s1.torusDiv).sub s2.torusDiv).add
      s3.torusDiv |>.sub (s4.torusDiv.smul (lam ^ 2))) (s5.torusDiv.smul (lam ^ 2)) ht x,
    timeDeriv_sub ((((sE0.torusDiv.smul (-lam ^ 2)).sub s1.torusDiv).sub s2.torusDiv).add
      s3.torusDiv) (s4.torusDiv.smul (lam ^ 2)) ht x,
    timeDeriv_add (((sE0.torusDiv.smul (-lam ^ 2)).sub s1.torusDiv).sub s2.torusDiv)
      s3.torusDiv ht x,
    timeDeriv_sub ((sE0.torusDiv.smul (-lam ^ 2)).sub s1.torusDiv) s2.torusDiv ht x,
    timeDeriv_sub (sE0.torusDiv.smul (-lam ^ 2)) s1.torusDiv ht x,
    timeDeriv_const_mul sE0.torusDiv (-lam ^ 2) ht x,
    timeDeriv_const_mul s4.torusDiv (lam ^ 2) ht x,
    timeDeriv_const_mul s5.torusDiv (lam ^ 2) ht x,
    timeDeriv_torusDiv sE0 ht x, timeDeriv_torusDiv s1 ht x, timeDeriv_torusDiv s2 ht x,
    timeDeriv_torusDiv s3 ht x, timeDeriv_torusDiv s4 ht x, timeDeriv_torusDiv s5 ht x] at hdt
  have hs3_eq : vecTimeDeriv (fun s y j ↦ D y * errVec vLam v s y j) t =
      fun y j ↦ D y * vecTimeDeriv (errVec vLam v) t y j := by
    funext y j
    rw [vecTimeDeriv_scalar_mul hDm hvT ht y j,
      timeDeriv_of_spatial D (mem_timeInterval_iff.1 ht).1 y, zero_mul, zero_add]
  rw [hs3_eq] at hdt; linarith

/-- Time-differentiated reduced velocity error equation for `∂_t ṽ^λ`. -/
theorem reduced_err_vel_timeDeriv_eq
    (hSol : IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam)
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    {t : ℝ} (ht : t ∈ timeInterval (min T₀ TStar)) (x : UnitAddTorus (Fin 3)) (k : Fin 3) :
    vecTimeDeriv (vecTimeDeriv (errVec vLam v)) t x k +
      vecTimeDeriv (fun s ↦ torusAdvect (errVec vLam v s) (errVec vLam v s)) t x k +
      vecTimeDeriv (fun s ↦ torusAdvect (v s) (errVec vLam v s)) t x k +
      vecTimeDeriv (fun s ↦ torusAdvect (errVec vLam v s) (v s)) t x k +
      torusGrad (timeDeriv (errScalar pressLam press) t) x k -
      μ * torusVecLaplacian (vecTimeDeriv (errVec vLam v) t) x k =
        lam ^ 2 * vecTimeDeriv (fun s y j ↦ errVec ELam E s y j * torusDiv (E s) y) t x k +
        lam ^ 2 * vecTimeDeriv (fun s y j ↦ E s y j * torusDiv (errVec ELam E s) y) t x k +
        lam ^ 2 * vecTimeDeriv (fun s y j ↦ E s y j * torusDiv (E s) y) t x k -
        D x * vecTimeDeriv (errVec ELam E) t x k +
        lam ^ 2 * vecTimeDeriv (fun s y j ↦
          errVec ELam E s y j * torusDiv (errVec ELam E s) y) t x k := by
  have hvT := isSmoothVecOnTimeTorus_errVec hSol.smooth_vLam hLim.smooth_v
  have hET := isSmoothVecOnTimeTorus_errVec hSol.smooth_ELam hLim.smooth_E
  have hπT := isSmoothOnTimeTorus_errScalar hSol.smooth_pressLam hLim.smooth_press
  have hEm := hLim.smooth_E.mono (min_le_left T₀ TStar)
  have hvm := hLim.smooth_v.mono (min_le_left T₀ TStar)
  have hDm := isSmoothOnTimeTorus_of_spatial (min T₀ TStar) hLim.smooth_D
  let L : ℝ → UnitAddTorus (Fin 3) → ℝ := fun s y ↦
    vecTimeDeriv (errVec vLam v) s y k +
    torusAdvect (errVec vLam v s) (errVec vLam v s) y k +
    torusAdvect (v s) (errVec vLam v s) y k +
    torusAdvect (errVec vLam v s) (v s) y k +
    torusGrad (errScalar pressLam press s) y k -
    μ * torusVecLaplacian (errVec vLam v s) y k
  let R : ℝ → UnitAddTorus (Fin 3) → ℝ := fun s y ↦
    lam ^ 2 * (errVec ELam E s y k * torusDiv (E s) y) +
    lam ^ 2 * (E s y k * torusDiv (errVec ELam E s) y) +
    lam ^ 2 * (E s y k * torusDiv (E s) y) -
    D y * errVec ELam E s y k +
    lam ^ 2 * (errVec ELam E s y k * torusDiv (errVec ELam E s) y)
  have l1 := (isSmoothVecOnTimeTorus_iff _ _).1 hvT.vecTimeDeriv k
  have l2 := (isSmoothVecOnTimeTorus_iff _ _).1 (hvT.torusAdvect hvT) k
  have l3 := (isSmoothVecOnTimeTorus_iff _ _).1 (hvm.torusAdvect hvT) k
  have l4 := (isSmoothVecOnTimeTorus_iff _ _).1 (hvT.torusAdvect hvm) k
  have l5 := (isSmoothVecOnTimeTorus_iff _ _).1 hπT.torusGrad k
  have l6 := (isSmoothVecOnTimeTorus_iff _ _).1 hvT.torusVecLaplacian k
  have r1 := (isSmoothVecOnTimeTorus_iff _ _).1
    (isSmoothVecOnTimeTorus_scalar_mul_right hET hEm.torusDiv) k
  have r2 := (isSmoothVecOnTimeTorus_iff _ _).1
    (isSmoothVecOnTimeTorus_scalar_mul_right hEm hET.torusDiv) k
  have r3 := (isSmoothVecOnTimeTorus_iff _ _).1
    (isSmoothVecOnTimeTorus_scalar_mul_right hEm hEm.torusDiv) k
  have r4 := (isSmoothVecOnTimeTorus_iff _ _).1 (hET.scalar_mul hDm) k
  have r5 := (isSmoothVecOnTimeTorus_iff _ _).1
    (isSmoothVecOnTimeTorus_scalar_mul_right hET hET.torusDiv) k
  have hL_sm : IsSmoothOnTimeTorus (min T₀ TStar) L :=
    ((((l1.add l2).add l3).add l4).add l5).sub (l6.smul μ)
  have hR_sm : IsSmoothOnTimeTorus (min T₀ TStar) R :=
    ((((r1.smul (lam ^ 2)).add (r2.smul (lam ^ 2))).add (r3.smul (lam ^ 2))).sub r4).add
      (r5.smul (lam ^ 2))
  have hdt := timeDeriv_eq_of_eventuallyEq hL_sm hR_sm ht x fun s hs ↦
    reduced_err_vel_eq hSol hLim hs x k
  dsimp only [L, R] at hdt
  rw [timeDeriv_sub ((((l1.add l2).add l3).add l4).add l5) (l6.smul μ) ht x,
    timeDeriv_add (((l1.add l2).add l3).add l4) l5 ht x,
    timeDeriv_add ((l1.add l2).add l3) l4 ht x,
    timeDeriv_add (l1.add l2) l3 ht x, timeDeriv_add l1 l2 ht x,
    timeDeriv_const_mul l6 μ ht x] at hdt
  rw [timeDeriv_add ((((r1.smul (lam ^ 2)).add (r2.smul (lam ^ 2))).add
      (r3.smul (lam ^ 2))).sub r4) (r5.smul (lam ^ 2)) ht x,
    timeDeriv_sub (((r1.smul (lam ^ 2)).add (r2.smul (lam ^ 2))).add (r3.smul (lam ^ 2)))
      r4 ht x,
    timeDeriv_add ((r1.smul (lam ^ 2)).add (r2.smul (lam ^ 2))) (r3.smul (lam ^ 2)) ht x,
    timeDeriv_add (r1.smul (lam ^ 2)) (r2.smul (lam ^ 2)) ht x,
    timeDeriv_const_mul r1 (lam ^ 2) ht x, timeDeriv_const_mul r2 (lam ^ 2) ht x,
    timeDeriv_const_mul r3 (lam ^ 2) ht x, timeDeriv_const_mul r5 (lam ^ 2) ht x,
    timeDeriv_mul hDm ((isSmoothVecOnTimeTorus_iff _ _).1 hET k) ht x,
    timeDeriv_of_spatial D (mem_timeInterval_iff.1 ht).1 x, zero_mul, zero_add] at hdt
  have hπ_comm := timeDeriv_torusGrad hπT ht x k
  have hlap_comm := vecTimeDeriv_torusVecLaplacian hvT ht x k
  simp only [vecTimeDeriv_apply] at hπ_comm hlap_comm ⊢
  rw [← hπ_comm, ← hlap_comm]
  simpa only [vecTimeDeriv_apply] using hdt

/-- Divergence-free property of the time-differentiated velocity error (`div ṽ^λ_t = 0`). -/
theorem reduced_err_div_vel_timeDeriv_eq
    (hSol : IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam)
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    {t : ℝ} (ht : t ∈ timeInterval (min T₀ TStar)) (x : UnitAddTorus (Fin 3)) :
    torusDiv (vecTimeDeriv (errVec vLam v) t) x = 0 := by
  have hvT := isSmoothVecOnTimeTorus_errVec hSol.smooth_vLam hLim.smooth_v
  rw [← timeDeriv_torusDiv hvT ht x,
    timeDeriv_eq_of_eventuallyEq hvT.torusDiv (isSmoothOnTimeTorus_const _ 0) ht x
      (fun s hs ↦ reduced_err_div_vel_eq hSol hLim hs x),
    timeDeriv_of_spatial (fun _ ↦ 0) (mem_timeInterval_iff.1 ht).1 x]

end ErrorSystemEquations

end ErrorVariablesAndReducedSystem

end Papers.arxiv_0905_2893
