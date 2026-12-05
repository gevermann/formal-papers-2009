module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Rezaei Akbarieh, Hossein Motavalli,
   "The Klein-Gordon Equation for the Coulomb Potential in Non-commutative Space",
   arXiv:0911.4929 (v1), https://arxiv.org/abs/0911.4929. Public domain dedication under CC
   Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct
public import TauCeti.RingTheory.MvPolynomial.Harmonic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.Analysis.MvPolynomial.Laplacian

/-!
# Stationary Radial Non-Commutative Klein-Gordon Reduction

This module formalizes the stationary Klein-Gordon equation with equal vector and scalar
potentials, its 3D spherical harmonic separation of variables, the Bopp-shift first-order
expansion for radial potentials, the non-commutative Coulomb radial differential equation, and
both the corrected and compiled dimensionless rescalings.

## Main declarations

- `Papers.«arxiv-0911.4929».kleinGordonOp`, `kleinGordonEqualPotentialOp`,
  `kleinGordonOp_eq_equalPotential`: stationary Klein-Gordon operator and equal-potential
  reduction.
- `Papers.«arxiv-0911.4929».radialEffEnergy`, `radialEffPotential`, `radialKGResidual`,
  `sphericalAnsatz`, `laplacian_sphericalAnsatz`,
  `kleinGordonEqualPotentialOp_sphericalAnsatz`: 3D spherical separation of variables on
  harmonic polynomials.
- `Papers.«arxiv-0911.4929».angMom`, `boppShiftPos`, `dotProduct_crossProduct_self_right`,
  `hasDerivAt_radial_boppShift`: Bopp shift and first-order radial expansion.
- `Papers.«arxiv-0911.4929».coulombPot`, `ncRadialKGResidual`, `paperVarsigma`,
  `correctedVarsigma`, `paperScaledKGResidual`, `correctedScaledKGResidual`,
  `corrected_eq10_rescaling`, `eq10_rescaling_disproof`: Coulomb radial equation, corrected
  dimensionless rescaling, and disproof of the compiled dimensionless rescaling.

## Source correspondence

- `arXiv:0911.4929v1`, `main.tex` lines 86-156 (Eqs. (2)-(10)).

## Formalization notes

- In `main.tex:150-156` (compiled Eq. (10)), the dimensionless equation under the change of
  variables `ρ = 2 * r * √(M ^ 2 - E ^ 2)` introduces a spurious factor of `1 / M` in both
  `ς = (Z * α / M) * √(1 + 2 * E / (M - E))` and the non-commutative coefficient
  `2 * (1 + E / M) * √E_eff * Z * α / ρ ^ 3`. The exact rescaling holds with `correctedVarsigma`
  and `2 * (M + E)` (`corrected_eq10_rescaling`), while the compiled form fails
  (`eq10_rescaling_disproof`).

All proved results hold under standard Lean axioms.
-/

public section

namespace Papers.arxiv_0911_4929

open InnerProductSpace MvPolynomial
open scoped Gradient Laplacian Topology

/-! ### Stationary Klein-Gordon Equal-Potential Reduction -/

/-- Stationary three-dimensional Klein-Gordon differential operator with vector potential `V`
and scalar potential `S` for a particle of rest mass `M` and energy `E`. -/
noncomputable def kleinGordonOp (M E : ℝ) (V S ψ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Δ ψ x + ((V x - E) ^ 2 - (S x + M) ^ 2) * ψ x

theorem kleinGordonOp_def :
    kleinGordonOp =
      fun M E V S (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) x ↦
        Δ ψ x + ((V x - E) ^ 2 - (S x + M) ^ 2) * ψ x := by
  rfl

@[simp]
theorem kleinGordonOp_apply (M E : ℝ) (V S ψ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    kleinGordonOp M E V S ψ x = Δ ψ x + ((V x - E) ^ 2 - (S x + M) ^ 2) * ψ x := by
  rfl

/-- Reduced stationary Klein-Gordon operator under equal vector and scalar potentials. -/
noncomputable def kleinGordonEqualPotentialOp (M E : ℝ) (V ψ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Δ ψ x + (E ^ 2 - M ^ 2 - 2 * (E + M) * V x) * ψ x

theorem kleinGordonEqualPotentialOp_def :
    kleinGordonEqualPotentialOp =
      fun M E V (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) x ↦
        Δ ψ x + (E ^ 2 - M ^ 2 - 2 * (E + M) * V x) * ψ x := by
  rfl

@[simp]
theorem kleinGordonEqualPotentialOp_apply (M E : ℝ) (V ψ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    kleinGordonEqualPotentialOp M E V ψ x =
      Δ ψ x + (E ^ 2 - M ^ 2 - 2 * (E + M) * V x) * ψ x := by
  rfl

/-- When the scalar and vector potentials coincide at `x`, `kleinGordonOp` reduces to
`kleinGordonEqualPotentialOp`. -/
theorem kleinGordonOp_eq_equalPotential (M E : ℝ) (V S ψ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (hVS : S x = V x) :
    kleinGordonOp M E V S ψ x = kleinGordonEqualPotentialOp M E V ψ x := by
  simp only [kleinGordonOp_apply, kleinGordonEqualPotentialOp_apply, hVS]
  ring

/-! ### 3D Spherical Separation of Variables -/

/-- Effective relativistic energy parameter `M ^ 2 - E ^ 2`. -/
def radialEffEnergy (M E : ℝ) : ℝ := M ^ 2 - E ^ 2

theorem radialEffEnergy_def : radialEffEnergy = fun M E ↦ M ^ 2 - E ^ 2 := by
  rfl

@[simp]
theorem radialEffEnergy_apply (M E : ℝ) : radialEffEnergy M E = M ^ 2 - E ^ 2 := by
  rfl

/-- Effective radial potential `2 * (M + E) * V r + ℓ * (ℓ + 1) / r ^ 2`. -/
noncomputable def radialEffPotential (M E : ℝ) (V : ℝ → ℝ) (ℓ : ℕ) (r : ℝ) : ℝ :=
  2 * (M + E) * V r + (ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2

theorem radialEffPotential_def :
    radialEffPotential =
      fun M E (V : ℝ → ℝ) (ℓ : ℕ) r ↦
        2 * (M + E) * V r + (ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2 := by
  rfl

@[simp]
theorem radialEffPotential_apply (M E : ℝ) (V : ℝ → ℝ) (ℓ : ℕ) (r : ℝ) :
    radialEffPotential M E V ℓ r =
      2 * (M + E) * V r + (ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2 := by
  rfl

/-- Radial Klein-Gordon differential operator residual for radial wavefunction `R`. -/
noncomputable def radialKGResidual (M E : ℝ) (V R : ℝ → ℝ) (ℓ : ℕ) (r : ℝ) : ℝ :=
  iteratedDeriv 2 R r - (radialEffEnergy M E + radialEffPotential M E V ℓ r) * R r

theorem radialKGResidual_def :
    radialKGResidual = fun M E (V R : ℝ → ℝ) (ℓ : ℕ) r ↦
      iteratedDeriv 2 R r - (radialEffEnergy M E + radialEffPotential M E V ℓ r) * R r := by
  rfl

theorem radialKGResidual_apply (M E : ℝ) (V R : ℝ → ℝ) (ℓ : ℕ) (r : ℝ) :
    radialKGResidual M E V R ℓ r =
      iteratedDeriv 2 R r - (radialEffEnergy M E + radialEffPotential M E V ℓ r) * R r := by
  rfl

/-- Three-dimensional spherical separation ansatz formed from a degree-`ℓ` solid harmonic
polynomial `p` and radial factor `R`. -/
noncomputable def sphericalAnsatz (p : MvPolynomial (Fin 3) ℝ) (ℓ : ℕ) (R : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (p.eval (x : Fin 3 → ℝ) / ‖x‖ ^ ℓ) * (R ‖x‖ / ‖x‖)

theorem sphericalAnsatz_def :
    sphericalAnsatz = fun p ℓ R x ↦ (p.eval (x : Fin 3 → ℝ) / ‖x‖ ^ ℓ) * (R ‖x‖ / ‖x‖) := by
  rfl

@[simp]
theorem sphericalAnsatz_apply (p : MvPolynomial (Fin 3) ℝ) (ℓ : ℕ) (R : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    sphericalAnsatz p ℓ R x = (p.eval (x : Fin 3 → ℝ) / ‖x‖ ^ ℓ) * (R ‖x‖ / ‖x‖) := by
  rfl

private lemma contDiff_mvPolynomial_eval_euclidean (p : MvPolynomial (Fin 3) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin 3) ↦ p.eval (y : Fin 3 → ℝ)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      simpa [MvPolynomial.eval_C] using
        (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) fun _ : EuclideanSpace ℝ (Fin 3) ↦ a)
  | add p q hp hq =>
      simpa [MvPolynomial.eval_add] using hp.add hq
  | mul_X p i hp =>
      have hi : ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
      simpa [MvPolynomial.eval_mul, MvPolynomial.eval_X] using hp.mul hi

private lemma inner_gradient_mvPolynomial_eval_self {p : MvPolynomial (Fin 3) ℝ} {ℓ : ℕ}
    (hp : p.IsHomogeneous ℓ) (x : EuclideanSpace ℝ (Fin 3)) :
    ⟪∇ (fun y : EuclideanSpace ℝ (Fin 3) ↦ p.eval (y : Fin 3 → ℝ)) x, x⟫_ℝ =
      (ℓ : ℝ) * p.eval (x : Fin 3 → ℝ) := by
  rw [inner_gradient_left, MvPolynomial.fderiv_eval_euclidean_apply p x x]
  have heuler := congrArg (MvPolynomial.eval (x : Fin 3 → ℝ)) hp.sum_X_mul_pderiv
  simpa [map_sum, MvPolynomial.eval_mul, MvPolynomial.eval_X, mul_comm, nsmul_eq_mul] using
    heuler

private lemma gradient_comp_norm_of_ne {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ≠ 0) (hf : DifferentiableAt ℝ f ‖x‖) :
    ∇ (fun y : EuclideanSpace ℝ (Fin 3) ↦ f ‖y‖) x = (deriv f ‖x‖ / ‖x‖) • x := by
  have hnorm_fderiv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖)
      (‖x‖⁻¹ • innerSL ℝ x) x := TauCeti.hasFDerivAt_norm_of_ne hx
  have hnorm_grad : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) (‖x‖⁻¹ • x) x := by
    have hg := hasFDerivAt_iff_hasGradientAt.mp hnorm_fderiv
    have heq : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm
        (‖x‖⁻¹ • innerSL ℝ x) = ‖x‖⁻¹ • x := by
      apply ext_inner_right ℝ
      intro v
      rw [InnerProductSpace.toDual_symm_apply, FunLike.coe_smul, Pi.smul_apply,
        innerSL_apply_apply, smul_eq_mul, real_inner_smul_left, real_inner_comm]
    rwa [heq] at hg
  have hcomp := hf.hasDerivAt.comp_hasGradientAt hnorm_grad
  change ∇ (f ∘ norm) x = _
  rw [hcomp.gradient, smul_smul, div_eq_mul_inv]

private lemma sphericalAnsatz_eventuallyEq_mul (p : MvPolynomial (Fin 3) ℝ) (ℓ : ℕ)
    (R : ℝ → ℝ) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    sphericalAnsatz p ℓ R =ᶠ[𝓝 x]
      fun y ↦ p.eval (y : Fin 3 → ℝ) * (R ‖y‖ / ‖y‖ ^ (ℓ + 1)) := by
  filter_upwards [isOpen_ne.mem_nhds hx] with y _
  simp only [sphericalAnsatz_apply, pow_succ]
  ring

private lemma radial_quot_derivs {R : ℝ → ℝ} (ℓ : ℕ) {r₀ : ℝ} (hr₀ : r₀ ≠ 0)
    (hR : ContDiffAt ℝ 2 R r₀) :
    deriv (fun r ↦ R r / r ^ (ℓ + 1)) r₀ =
      deriv R r₀ / r₀ ^ (ℓ + 1) - ((ℓ : ℝ) + 1) * R r₀ / r₀ ^ (ℓ + 2) ∧
    deriv (deriv (fun r ↦ R r / r ^ (ℓ + 1))) r₀ =
      iteratedDeriv 2 R r₀ / r₀ ^ (ℓ + 1) -
        2 * ((ℓ : ℝ) + 1) * deriv R r₀ / r₀ ^ (ℓ + 2) +
        ((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 2) * R r₀ / r₀ ^ (ℓ + 3) := by
  let g : ℝ → ℝ := fun r ↦ R r / r ^ (ℓ + 1)
  have hg_deriv : ∀ r, DifferentiableAt ℝ R r → r ≠ 0 →
      deriv g r = deriv R r / r ^ (ℓ + 1) - ((ℓ : ℝ) + 1) * R r / r ^ (ℓ + 2) := by
    intro r hRr hr
    have hpow : DifferentiableAt ℝ (fun s : ℝ ↦ s ^ (ℓ + 1)) r :=
      (hasDerivAt_pow (ℓ + 1) r).differentiableAt
    have hd : deriv g r =
        (deriv R r * r ^ (ℓ + 1) - R r * deriv (fun s : ℝ ↦ s ^ (ℓ + 1)) r) /
          (r ^ (ℓ + 1)) ^ 2 :=
      deriv_div hRr hpow (pow_ne_zero (ℓ + 1) hr)
    rw [hd, deriv_pow_field]
    push_cast
    have hr_pow : r ^ (ℓ + 1) ≠ 0 := pow_ne_zero _ hr
    have hpow_succ : r ^ (ℓ + 2) = r ^ (ℓ + 1) * r := by ring
    have hpow_pred : r ^ (ℓ + 1) = r ^ ℓ * r := by ring
    rw [hpow_succ]
    field_simp [hr, hr_pow]
    rw [hpow_pred]
    ring
  have hR_diff0 : DifferentiableAt ℝ R r₀ := hR.differentiableAt (by decide)
  refine ⟨hg_deriv r₀ hR_diff0 hr₀, ?_⟩
  have hev_diff : ∀ᶠ r in 𝓝 r₀, DifferentiableAt ℝ R r :=
    hR.eventually_differentiableAt (by decide)
  have hev_ne : ∀ᶠ r in 𝓝 r₀, r ≠ 0 := isOpen_ne.mem_nhds hr₀
  have hev : deriv g =ᶠ[𝓝 r₀]
      fun r ↦ deriv R r / r ^ (ℓ + 1) - ((ℓ : ℝ) + 1) * R r / r ^ (ℓ + 2) := by
    filter_upwards [hev_diff, hev_ne] with r hRr hr
    exact hg_deriv r hRr hr
  rw [hev.deriv_eq]
  have hdR : DifferentiableAt ℝ (deriv R) r₀ := hR.differentiableAt_deriv_two
  have hpow1 : DifferentiableAt ℝ (fun r : ℝ ↦ r ^ (ℓ + 1)) r₀ :=
    (hasDerivAt_pow (ℓ + 1) r₀).differentiableAt
  have hpow2 : DifferentiableAt ℝ (fun r : ℝ ↦ r ^ (ℓ + 2)) r₀ :=
    (hasDerivAt_pow (ℓ + 2) r₀).differentiableAt
  have hf1 : DifferentiableAt ℝ (fun r : ℝ ↦ deriv R r / r ^ (ℓ + 1)) r₀ :=
    hdR.div hpow1 (pow_ne_zero _ hr₀)
  have hf2 : DifferentiableAt ℝ (fun r : ℝ ↦ ((ℓ : ℝ) + 1) * R r / r ^ (ℓ + 2)) r₀ :=
    (hR_diff0.const_mul ((ℓ : ℝ) + 1)).div hpow2 (pow_ne_zero _ hr₀)
  change deriv ((fun r ↦ deriv R r / r ^ (ℓ + 1)) -
    (fun r ↦ ((ℓ : ℝ) + 1) * R r / r ^ (ℓ + 2))) r₀ = _
  rw [deriv_sub hf1 hf2]
  change deriv (deriv R / fun r ↦ r ^ (ℓ + 1)) r₀ -
    deriv ((fun r ↦ ((ℓ : ℝ) + 1) * R r) / fun r ↦ r ^ (ℓ + 2)) r₀ = _
  have hd2_eq : deriv (deriv R) r₀ = iteratedDeriv 2 R r₀ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [deriv_div hdR hpow1 (pow_ne_zero _ hr₀),
    deriv_div (hR_diff0.const_mul _) hpow2 (pow_ne_zero _ hr₀),
    deriv_const_mul _ hR_diff0, deriv_pow_field, deriv_pow_field, hd2_eq]
  push_cast
  have hr_pow1 : r₀ ^ (ℓ + 1) ≠ 0 := pow_ne_zero _ hr₀
  have hr_pow2 : r₀ ^ (ℓ + 2) ≠ 0 := pow_ne_zero _ hr₀
  have hpow3 : r₀ ^ (ℓ + 3) = r₀ ^ (ℓ + 1) * r₀ ^ 2 := by ring
  have hpow2' : r₀ ^ (ℓ + 2) = r₀ ^ (ℓ + 1) * r₀ := by ring
  have hpow1' : r₀ ^ (ℓ + 1) = r₀ ^ ℓ * r₀ := by ring
  rw [hpow3, hpow2']
  field_simp [hr₀, hr_pow1, hr_pow2]
  rw [hpow1']
  ring

/-- The 3D Laplacian of the spherical harmonic ansatz separates into the solid harmonic factor
times the radial operator `R'' - ℓ(ℓ + 1) R / r ^ 2`. -/
theorem laplacian_sphericalAnsatz {ℓ : ℕ} {p : MvPolynomial (Fin 3) ℝ}
    (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ ℓ) {R : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) (hR : ContDiffAt ℝ 2 R ‖x‖) :
    Δ (sphericalAnsatz p ℓ R) x =
      (p.eval (x : Fin 3 → ℝ) / ‖x‖ ^ (ℓ + 1)) *
        (iteratedDeriv 2 R ‖x‖ - (ℓ : ℝ) * ((ℓ : ℝ) + 1) / ‖x‖ ^ 2 * R ‖x‖) := by
  have hx_norm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  obtain ⟨hp_hom, hp_lap⟩ := MvPolynomial.mem_harmonicSubmodule_iff.mp hp
  let u : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ p.eval (y : Fin 3 → ℝ)
  let f : ℝ → ℝ := fun r ↦ R r / r ^ (ℓ + 1)
  let v : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ f ‖y‖
  have hu : ContDiffAt ℝ 2 u x :=
    (contDiff_mvPolynomial_eval_euclidean p).contDiffAt.of_le (by decide)
  have hf : ContDiffAt ℝ 2 f ‖x‖ :=
    hR.div (contDiffAt_id.pow (ℓ + 1)) (pow_ne_zero (ℓ + 1) hx_norm)
  have hv : ContDiffAt ℝ 2 v x := hf.comp x (contDiffAt_norm ℝ hx)
  rw [(InnerProductSpace.laplacian_congr_nhds
    (sphericalAnsatz_eventuallyEq_mul p ℓ R hx)).eq_of_nhds]
  change Δ (fun y ↦ u y * v y) x = _
  rw [hu.laplacian_fun_mul hv]
  have hΔu : Δ u x = 0 := by
    have h := congrFun (MvPolynomial.laplacian_eval_euclidean p) x
    rw [hp_lap, map_zero] at h
    exact h
  have hΔv : Δ v x = deriv (deriv f) ‖x‖ + 2 * deriv f ‖x‖ / ‖x‖ := by
    have h := hf.laplacian_comp_norm hx
    have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) = 3 := by
      simp
    rw [hdim] at h
    norm_num at h
    exact h
  have hgrad_v : ∇ v x = (deriv f ‖x‖ / ‖x‖) • x :=
    gradient_comp_norm_of_ne hx (hf.differentiableAt (by decide))
  have hinner : ⟪∇ u x, ∇ v x⟫_ℝ = (deriv f ‖x‖ / ‖x‖) * ((ℓ : ℝ) * u x) := by
    rw [hgrad_v, inner_smul_right, inner_gradient_mvPolynomial_eval_self hp_hom x]
  obtain ⟨hf1, hf2⟩ := radial_quot_derivs ℓ hx_norm hR
  rw [hΔu, hΔv, hinner, hf1, hf2]
  simp only [u, f, v]
  rw [mul_zero, add_zero]
  have hpow3 : ‖x‖ ^ (ℓ + 3) = ‖x‖ ^ (ℓ + 1) * ‖x‖ ^ 2 := by ring
  have hpow2 : ‖x‖ ^ (ℓ + 2) = ‖x‖ ^ (ℓ + 1) * ‖x‖ := by ring
  have hpow1 : ‖x‖ ^ (ℓ + 1) ≠ 0 := pow_ne_zero _ hx_norm
  rw [hpow3, hpow2]
  field_simp [hx_norm, hpow1]
  ring

/-- On the spherical separation ansatz, `kleinGordonEqualPotentialOp` for a radial potential
`fun y ↦ V ‖y‖` reduces to the radial residual `radialKGResidual`. -/
theorem kleinGordonEqualPotentialOp_sphericalAnsatz (M E : ℝ) (V R : ℝ → ℝ) {ℓ : ℕ}
    {p : MvPolynomial (Fin 3) ℝ} (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ ℓ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) (hR : ContDiffAt ℝ 2 R ‖x‖) :
    kleinGordonEqualPotentialOp M E (fun y ↦ V ‖y‖) (sphericalAnsatz p ℓ R) x =
      (p.eval (x : Fin 3 → ℝ) / ‖x‖ ^ (ℓ + 1)) * radialKGResidual M E V R ℓ ‖x‖ := by
  rw [kleinGordonEqualPotentialOp_apply, laplacian_sphericalAnsatz hp hx hR,
    sphericalAnsatz_apply, radialKGResidual_apply, radialEffEnergy_apply,
    radialEffPotential_apply]
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [pow_succ]
  field_simp [hnorm]
  ring

/-- At any point `x ≠ 0` where the solid harmonic `p` does not vanish, the equal-potential
Klein-Gordon equation on `sphericalAnsatz p ℓ R` holds iff `radialKGResidual M E V R ℓ ‖x‖ = 0`.
-/
theorem kleinGordonEqualPotentialOp_sphericalAnsatz_eq_zero_iff (M E : ℝ) (V R : ℝ → ℝ)
    {ℓ : ℕ} {p : MvPolynomial (Fin 3) ℝ} (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ ℓ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) (hp0 : p.eval (x : Fin 3 → ℝ) ≠ 0)
    (hR : ContDiffAt ℝ 2 R ‖x‖) :
    kleinGordonEqualPotentialOp M E (fun y ↦ V ‖y‖) (sphericalAnsatz p ℓ R) x = 0 ↔
      radialKGResidual M E V R ℓ ‖x‖ = 0 := by
  rw [kleinGordonEqualPotentialOp_sphericalAnsatz M E V R hp hx hR, mul_eq_zero]
  have hne : p.eval (x : Fin 3 → ℝ) / ‖x‖ ^ (ℓ + 1) ≠ 0 :=
    div_ne_zero hp0 (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))
  simp [hne]

/-- The constant polynomial `1` is a degree-`0` 3D harmonic polynomial. -/
theorem one_mem_harmonicSubmodule_zero :
    (1 : MvPolynomial (Fin 3) ℝ) ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ 0 := by
  rw [MvPolynomial.mem_harmonicSubmodule_iff]
  exact ⟨MvPolynomial.isHomogeneous_one (Fin 3) ℝ,
    by simpa using MvPolynomial.laplacian_C (1 : ℝ)⟩

/-- The coordinate polynomial `X 2` is a degree-`1` 3D harmonic polynomial. -/
theorem xTwo_mem_harmonicSubmodule_one :
    (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) ℝ) ∈
      MvPolynomial.harmonicSubmodule (Fin 3) ℝ 1 := by
  rw [MvPolynomial.mem_harmonicSubmodule_iff]
  exact ⟨MvPolynomial.isHomogeneous_X ℝ (2 : Fin 3), MvPolynomial.laplacian_X (2 : Fin 3)⟩

/-- The polynomial `X 0 ^ 2 - X 1 ^ 2` is a degree-`2` 3D harmonic polynomial. -/
theorem xZeroSqSubXOneSq_mem_harmonicSubmodule_two :
    (MvPolynomial.X (0 : Fin 3) ^ 2 - MvPolynomial.X (1 : Fin 3) ^ 2 : MvPolynomial (Fin 3) ℝ) ∈
      MvPolynomial.harmonicSubmodule (Fin 3) ℝ 2 := by
  rw [MvPolynomial.mem_harmonicSubmodule_iff]
  refine ⟨?_, ?_⟩
  · exact (MvPolynomial.isHomogeneous_X ℝ (0 : Fin 3)).pow 2 |>.sub
      ((MvPolynomial.isHomogeneous_X ℝ (1 : Fin 3)).pow 2)
  · rw [map_sub, MvPolynomial.laplacian_apply, MvPolynomial.laplacian_apply,
      Fin.sum_univ_three, Fin.sum_univ_three]
    have hx : ∀ i j : Fin 3,
        MvPolynomial.pderiv i (MvPolynomial.X j ^ 2 : MvPolynomial (Fin 3) ℝ) =
          2 * MvPolynomial.X j * MvPolynomial.pderiv i (MvPolynomial.X j) := by
      intro i j
      rw [MvPolynomial.pderiv_pow]
      ring
    have hp2 : ∀ (i : Fin 3) (q : MvPolynomial (Fin 3) ℝ),
        MvPolynomial.pderiv i (2 * q) = 2 * MvPolynomial.pderiv i q := by
      intro i q
      have h2 : (2 : MvPolynomial (Fin 3) ℝ) = MvPolynomial.C 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, map_add, map_one, one_add_one_eq_two]
      rw [h2, MvPolynomial.pderiv_C_mul]
    simp [hx, hp2, MvPolynomial.pderiv_X]

/-! ### Bopp Shift & First-Order Radial Expansion -/

/-- Classical orbital angular momentum `r × p` in `ℝ ^ 3`. -/
def angMom (r p : Fin 3 → ℝ) : Fin 3 → ℝ := crossProduct r p

theorem angMom_def : angMom = fun r p ↦ crossProduct r p := by
  rfl

@[simp]
theorem angMom_apply (r p : Fin 3 → ℝ) : angMom r p = crossProduct r p := by
  rfl

/-- Bopp shift of the position coordinate: `r + (1 / 2) • (θ × p)`. -/
noncomputable def boppShiftPos (θ r p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  r + (1 / 2 : ℝ) • crossProduct θ p

theorem boppShiftPos_def :
    boppShiftPos = fun θ r p ↦ r + (1 / 2 : ℝ) • crossProduct θ p := by
  rfl

@[simp]
theorem boppShiftPos_apply (θ r p : Fin 3 → ℝ) :
    boppShiftPos θ r p = r + (1 / 2 : ℝ) • crossProduct θ p := by
  rfl

/-- Scaling the non-commutativity vector `θ` by `t` in `boppShiftPos`. -/
theorem boppShiftPos_smul (t : ℝ) (θ r p : Fin 3 → ℝ) :
    boppShiftPos (t • θ) r p = r + (t / 2 : ℝ) • crossProduct θ p := by
  simp only [boppShiftPos_apply, map_smul, LinearMap.smul_apply, smul_smul]
  ring_nf

/-- Cyclic permutation identity `(θ × p) · r = -(θ · (r × p))`. -/
theorem dotProduct_crossProduct_self_right (θ r p : Fin 3 → ℝ) :
    crossProduct θ p ⬝ᵥ r = -(θ ⬝ᵥ angMom r p) := by
  rw [dotProduct_comm, triple_product_permutation, ← cross_anticomm r p,
    dotProduct_neg, angMom_apply]

/-- First-order radial Taylor derivative under the Bopp shift `r + (t / 2) • (θ × p)` at
`t = 0`. -/
theorem hasDerivAt_radial_boppShift {V : ℝ → ℝ} {V' : ℝ} {r p θ : EuclideanSpace ℝ (Fin 3)}
    (hr : r ≠ 0) (hV : HasDerivAt V V' ‖r‖) :
    HasDerivAt
      (fun t : ℝ ↦
        V ‖WithLp.toLp 2 (r.ofLp + (t / 2 : ℝ) • crossProduct θ.ofLp p.ofLp)‖)
      (-(θ.ofLp ⬝ᵥ angMom r.ofLp p.ofLp) / (2 * ‖r‖) * V') 0 := by
  let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (crossProduct θ.ofLp p.ofLp)
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ r + (t / 2 : ℝ) • w
  have hγ_eq :
      (fun t : ℝ ↦
        V ‖WithLp.toLp 2 (r.ofLp + (t / 2 : ℝ) • crossProduct θ.ofLp p.ofLp)‖) =
        V ∘ (fun y ↦ ‖y‖) ∘ γ := by
    ext t
    simp [γ, w, WithLp.toLp_add, WithLp.toLp_smul, WithLp.toLp_ofLp]
  rw [hγ_eq]
  have hγ_deriv : HasDerivAt γ ((1 / 2 : ℝ) • w) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2 : ℝ) 0 :=
      (hasDerivAt_id (0 : ℝ)).div_const 2
    simpa [γ] using (h1.smul_const w).const_add r
  have hγ0 : γ 0 = r := by simp [γ]
  have hnorm_fderiv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖)
      (‖r‖⁻¹ • innerSL ℝ r) (γ 0) := by
    rw [hγ0]
    exact TauCeti.hasFDerivAt_norm_of_ne hr
  have hnorm_deriv : HasDerivAt ((fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) ∘ γ)
      ((‖r‖⁻¹ • innerSL ℝ r) ((1 / 2 : ℝ) • w)) 0 :=
    hnorm_fderiv.comp_hasDerivAt 0 hγ_deriv
  have hV_at : HasDerivAt V V' (((fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) ∘ γ) 0) := by
    simpa [hγ0] using hV
  have hcomp := hV_at.comp 0 hnorm_deriv
  have hinner : inner ℝ r w = -(θ.ofLp ⬝ᵥ angMom r.ofLp p.ofLp) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, w]
    exact dotProduct_crossProduct_self_right θ.ofLp r.ofLp p.ofLp
  have hval : V' * (‖r‖⁻¹ • innerSL ℝ r) ((1 / 2 : ℝ) • w) =
      -(θ.ofLp ⬝ᵥ angMom r.ofLp p.ofLp) / (2 * ‖r‖) * V' := by
    have h1 : (‖r‖⁻¹ • innerSL ℝ r) ((1 / 2 : ℝ) • w) = 2⁻¹ * (‖r‖⁻¹ * inner ℝ r w) := by
      simp
    rw [h1, hinner]
    ring
  rw [hval] at hcomp
  exact hcomp

/-! ### Non-Commutative Coulomb Radial ODE & Eq. (10) Rescaling -/

/-- Attractive Coulomb potential `-(Z * α) / r`. -/
noncomputable def coulombPot (Z α r : ℝ) : ℝ := -(Z * α) / r

theorem coulombPot_def : coulombPot = fun Z α r ↦ -(Z * α) / r := by
  rfl

@[simp]
theorem coulombPot_apply (Z α r : ℝ) : coulombPot Z α r = -(Z * α) / r := by
  rfl

/-- Non-commutative Coulomb radial Klein-Gordon ODE residual (`Eq. (9)` of `arXiv:0911.4929v1`
with angular momentum projection `m : ℤ`). -/
noncomputable def ncRadialKGResidual (M E Z α θ : ℝ) (ℓ : ℕ) (m : ℤ) (R : ℝ → ℝ) (r : ℝ) : ℝ :=
  iteratedDeriv 2 R r -
    ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2 - 2 * (E + M) * (Z * α) / r + (M ^ 2 - E ^ 2) +
      (m : ℝ) * θ / (2 * r) *
        (2 * (ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 3 - 2 * (E + M) * (Z * α) / r ^ 2)) * R r

theorem ncRadialKGResidual_def :
    ncRadialKGResidual = fun M E Z α θ (ℓ : ℕ) (m : ℤ) (R : ℝ → ℝ) r ↦
      iteratedDeriv 2 R r -
        ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2 - 2 * (E + M) * (Z * α) / r + (M ^ 2 - E ^ 2) +
          (m : ℝ) * θ / (2 * r) *
            (2 * (ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 3 - 2 * (E + M) * (Z * α) / r ^ 2)) *
          R r := by
  rfl

theorem ncRadialKGResidual_apply (M E Z α θ : ℝ) (ℓ : ℕ) (m : ℤ) (R : ℝ → ℝ) (r : ℝ) :
    ncRadialKGResidual M E Z α θ ℓ m R r =
      iteratedDeriv 2 R r -
        ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2 - 2 * (E + M) * (Z * α) / r + (M ^ 2 - E ^ 2) +
          (m : ℝ) * θ / (2 * r) *
            (2 * (ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 3 - 2 * (E + M) * (Z * α) / r ^ 2)) *
          R r := by
  rfl

/-- Radial derivative of `radialEffPotential M E (coulombPot Z α) ℓ`. -/
theorem hasDerivAt_radialEffPotential_coulomb (M E Z α : ℝ) (ℓ : ℕ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (radialEffPotential M E (coulombPot Z α) ℓ)
      (2 * (E + M) * (Z * α) / r ^ 2 - 2 * (ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 3) r := by
  have heq : radialEffPotential M E (coulombPot Z α) ℓ =
      fun s : ℝ ↦ (2 * (M + E) * (-(Z * α))) * s⁻¹ + ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) * (s ^ 2)⁻¹ := by
    ext s
    simp [radialEffPotential_apply, coulombPot_apply, div_eq_mul_inv]
    ring
  rw [heq]
  have h1 : HasDerivAt (fun s : ℝ ↦ s⁻¹) (-(r ^ 2)⁻¹) r := hasDerivAt_inv hr
  have h2 : HasDerivAt (fun s : ℝ ↦ (s ^ 2)⁻¹) (-((2 : ℕ) * r ^ (2 - 1)) / (r ^ 2) ^ 2) r :=
    (hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr)
  convert (h1.const_mul (2 * (M + E) * (-(Z * α)))).add
    (h2.const_mul ((ℓ : ℝ) * ((ℓ : ℝ) + 1))) using 1
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp [hr]
  ring

/-- `ncRadialKGResidual` equals the commutative Coulomb radial residual `radialKGResidual` plus
the first-order Bopp-shift perturbation proportional to `deriv (radialEffPotential ...) r`. -/
theorem ncRadialKGResidual_eq_coulomb_perturbation (M E Z α θ : ℝ) (ℓ : ℕ) (m : ℤ)
    (R : ℝ → ℝ) {r : ℝ} (hr : r ≠ 0) :
    ncRadialKGResidual M E Z α θ ℓ m R r =
      radialKGResidual M E (coulombPot Z α) R ℓ r +
        ((m : ℝ) * θ / (2 * r)) *
          deriv (radialEffPotential M E (coulombPot Z α) ℓ) r * R r := by
  rw [(hasDerivAt_radialEffPotential_coulomb M E Z α ℓ hr).deriv,
    ncRadialKGResidual_apply, radialKGResidual_apply, radialEffEnergy_apply,
    radialEffPotential_apply, coulombPot_apply]
  field_simp [hr]
  ring

/-- Paper's printed parameter `ς = (Z * α / M) * √(1 + 2 * E / (M - E))`. -/
noncomputable def paperVarsigma (M E Z α : ℝ) : ℝ :=
  (Z * α / M) * Real.sqrt (1 + 2 * E / (M - E))

theorem paperVarsigma_def :
    paperVarsigma = fun M E Z α ↦ (Z * α / M) * Real.sqrt (1 + 2 * E / (M - E)) := by
  rfl

@[simp]
theorem paperVarsigma_apply (M E Z α : ℝ) :
    paperVarsigma M E Z α = (Z * α / M) * Real.sqrt (1 + 2 * E / (M - E)) := by
  rfl

/-- Corrected dimensionless Coulomb coupling `ς = Z * α * √(1 + 2 * E / (M - E))`. -/
noncomputable def correctedVarsigma (M E Z α : ℝ) : ℝ :=
  Z * α * Real.sqrt (1 + 2 * E / (M - E))

theorem correctedVarsigma_def :
    correctedVarsigma = fun M E Z α ↦ Z * α * Real.sqrt (1 + 2 * E / (M - E)) := by
  rfl

@[simp]
theorem correctedVarsigma_apply (M E Z α : ℝ) :
    correctedVarsigma M E Z α = Z * α * Real.sqrt (1 + 2 * E / (M - E)) := by
  rfl

/-- Paper's compiled dimensionless radial Klein-Gordon ODE residual (`Eq. (10)`). -/
noncomputable def paperScaledKGResidual (M E Z α θ : ℝ) (ℓ : ℕ) (m : ℤ) (u : ℝ → ℝ)
    (ρ : ℝ) : ℝ :=
  iteratedDeriv 2 u ρ +
    (-(ℓ : ℝ) * ((ℓ : ℝ) + 1) / ρ ^ 2 + paperVarsigma M E Z α / ρ - 1 / 4 -
      (m : ℝ) * θ *
        (4 * (ℓ : ℝ) * ((ℓ : ℝ) + 1) * (M ^ 2 - E ^ 2) / ρ ^ 4 -
          2 * (1 + E / M) * Real.sqrt (M ^ 2 - E ^ 2) * (Z * α) / ρ ^ 3)) * u ρ

theorem paperScaledKGResidual_def :
    paperScaledKGResidual = fun M E Z α θ (ℓ : ℕ) (m : ℤ) (u : ℝ → ℝ) ρ ↦
      iteratedDeriv 2 u ρ +
        (-(ℓ : ℝ) * ((ℓ : ℝ) + 1) / ρ ^ 2 + paperVarsigma M E Z α / ρ - 1 / 4 -
          (m : ℝ) * θ *
            (4 * (ℓ : ℝ) * ((ℓ : ℝ) + 1) * (M ^ 2 - E ^ 2) / ρ ^ 4 -
              2 * (1 + E / M) * Real.sqrt (M ^ 2 - E ^ 2) * (Z * α) / ρ ^ 3)) * u ρ := by
  rfl

theorem paperScaledKGResidual_apply (M E Z α θ : ℝ) (ℓ : ℕ) (m : ℤ) (u : ℝ → ℝ) (ρ : ℝ) :
    paperScaledKGResidual M E Z α θ ℓ m u ρ =
      iteratedDeriv 2 u ρ +
        (-(ℓ : ℝ) * ((ℓ : ℝ) + 1) / ρ ^ 2 + paperVarsigma M E Z α / ρ - 1 / 4 -
          (m : ℝ) * θ *
            (4 * (ℓ : ℝ) * ((ℓ : ℝ) + 1) * (M ^ 2 - E ^ 2) / ρ ^ 4 -
              2 * (1 + E / M) * Real.sqrt (M ^ 2 - E ^ 2) * (Z * α) / ρ ^ 3)) * u ρ := by
  rfl

/-- Repaired dimensionless radial Klein-Gordon ODE residual after removing the spurious `1 / M`
factors in `ς` and the non-commutative `1 / ρ ^ 3` coefficient. -/
noncomputable def correctedScaledKGResidual (M E Z α θ : ℝ) (ℓ : ℕ) (m : ℤ) (u : ℝ → ℝ)
    (ρ : ℝ) : ℝ :=
  iteratedDeriv 2 u ρ +
    (-(ℓ : ℝ) * ((ℓ : ℝ) + 1) / ρ ^ 2 + correctedVarsigma M E Z α / ρ - 1 / 4 -
      (m : ℝ) * θ *
        (4 * (ℓ : ℝ) * ((ℓ : ℝ) + 1) * (M ^ 2 - E ^ 2) / ρ ^ 4 -
          2 * (M + E) * Real.sqrt (M ^ 2 - E ^ 2) * (Z * α) / ρ ^ 3)) * u ρ

theorem correctedScaledKGResidual_def :
    correctedScaledKGResidual = fun M E Z α θ (ℓ : ℕ) (m : ℤ) (u : ℝ → ℝ) ρ ↦
      iteratedDeriv 2 u ρ +
        (-(ℓ : ℝ) * ((ℓ : ℝ) + 1) / ρ ^ 2 + correctedVarsigma M E Z α / ρ - 1 / 4 -
          (m : ℝ) * θ *
            (4 * (ℓ : ℝ) * ((ℓ : ℝ) + 1) * (M ^ 2 - E ^ 2) / ρ ^ 4 -
              2 * (M + E) * Real.sqrt (M ^ 2 - E ^ 2) * (Z * α) / ρ ^ 3)) * u ρ := by
  rfl

theorem correctedScaledKGResidual_apply (M E Z α θ : ℝ) (ℓ : ℕ) (m : ℤ) (u : ℝ → ℝ) (ρ : ℝ) :
    correctedScaledKGResidual M E Z α θ ℓ m u ρ =
      iteratedDeriv 2 u ρ +
        (-(ℓ : ℝ) * ((ℓ : ℝ) + 1) / ρ ^ 2 + correctedVarsigma M E Z α / ρ - 1 / 4 -
          (m : ℝ) * θ *
            (4 * (ℓ : ℝ) * ((ℓ : ℝ) + 1) * (M ^ 2 - E ^ 2) / ρ ^ 4 -
              2 * (M + E) * Real.sqrt (M ^ 2 - E ^ 2) * (Z * α) / ρ ^ 3)) * u ρ := by
  rfl

private lemma iteratedDeriv_two_comp_div_const {R : ℝ → ℝ} {c ρ : ℝ}
    (hR : ContDiffAt ℝ 2 R (ρ / c)) :
    iteratedDeriv 2 (fun t ↦ R (t / c)) ρ = (c⁻¹ * c⁻¹) * iteratedDeriv 2 R (ρ / c) := by
  let γ : ℝ → ℝ := fun t ↦ t / c
  have hγ : ContDiffAt ℝ 2 γ ρ := contDiffAt_id.div_const c
  have hγ_deriv_fn : deriv γ = fun _ ↦ c⁻¹ := by
    ext t
    have hid : deriv (fun x : ℝ ↦ x) t = 1 := (hasDerivAt_id t).deriv
    change deriv (fun x : ℝ ↦ x / c) t = c⁻¹
    rw [deriv_div_const, hid, one_div]
  have hγ_deriv : deriv γ ρ = c⁻¹ := congrFun hγ_deriv_fn ρ
  have hγ_deriv2 : iteratedDeriv 2 γ ρ = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hγ_deriv_fn, deriv_const']
  change iteratedDeriv 2 (R ∘ γ) ρ = _
  rw [TauCeti.iteratedDeriv_two_comp (f := R) (γ := γ) hR hγ, hγ_deriv2, map_zero, add_zero,
    TauCeti.fderiv_fderiv_apply_eq_smul_iteratedDeriv, hγ_deriv, smul_eq_mul]

/-- Exact dimensionless rescaling identity transforming `ncRadialKGResidual` into
`4 * (M ^ 2 - E ^ 2) * correctedScaledKGResidual` under `ρ = 2 * r * √(M ^ 2 - E ^ 2)`. -/
theorem corrected_eq10_rescaling {M E Z α θ : ℝ} {ℓ : ℕ} {m : ℤ} {R : ℝ → ℝ} {r : ℝ}
    (hE : |E| < M) (hr : 0 < r) (hR : ContDiffAt ℝ 2 R r) :
    ncRadialKGResidual M E Z α θ ℓ m R r =
      4 * (M ^ 2 - E ^ 2) *
        correctedScaledKGResidual M E Z α θ ℓ m
          (fun ρ ↦ R (ρ / (2 * Real.sqrt (M ^ 2 - E ^ 2))))
          (2 * r * Real.sqrt (M ^ 2 - E ^ 2)) := by
  obtain ⟨hE1, hE2⟩ := abs_lt.mp hE
  have hME_pos : 0 < M ^ 2 - E ^ 2 := by nlinarith
  have hME_sub : 0 < M - E := by linarith
  have hME_add : 0 < M + E := by linarith
  let s : ℝ := Real.sqrt (M ^ 2 - E ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hME_pos
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs_sq : s ^ 2 = M ^ 2 - E ^ 2 := Real.sq_sqrt hME_pos.le
  have hdiv_r : (2 * r * s) / (2 * s) = r := by
    field_simp [hs_ne]
  have hR_at : ContDiffAt ℝ 2 R ((2 * r * s) / (2 * s)) := by
    rw [hdiv_r]
    exact hR
  have hd2 : iteratedDeriv 2 (fun ρ ↦ R (ρ / (2 * s))) (2 * r * s) =
      ((2 * s)⁻¹ * (2 * s)⁻¹) * iteratedDeriv 2 R r := by
    simpa [hdiv_r] using iteratedDeriv_two_comp_div_const hR_at
  have hsqrt_prod : Real.sqrt (1 + 2 * E / (M - E)) * s = M + E := by
    have hfrac : 1 + 2 * E / (M - E) = (M + E) / (M - E) := by
      field_simp [hME_sub.ne']
      ring
    rw [hfrac, ← Real.sqrt_mul (div_nonneg hME_add.le hME_sub.le)]
    have hmul : (M + E) / (M - E) * (M ^ 2 - E ^ 2) = (M + E) ^ 2 := by
      field_simp [hME_sub.ne']
      ring
    rw [hmul, Real.sqrt_sq hME_add.le]
  have hsqrt_eq : Real.sqrt (1 + 2 * E / (M - E)) = (M + E) / s := by
    rw [← hsqrt_prod, mul_div_cancel_right₀ _ hs_ne]
  rw [ncRadialKGResidual_apply, correctedScaledKGResidual_apply, correctedVarsigma_apply]
  change _ = 4 * (M ^ 2 - E ^ 2) *
    (iteratedDeriv 2 (fun ρ ↦ R (ρ / (2 * s))) (2 * r * s) +
      (-(ℓ : ℝ) * ((ℓ : ℝ) + 1) / (2 * r * s) ^ 2 +
        Z * α * Real.sqrt (1 + 2 * E / (M - E)) / (2 * r * s) - 1 / 4 -
        (m : ℝ) * θ *
          (4 * (ℓ : ℝ) * ((ℓ : ℝ) + 1) * (M ^ 2 - E ^ 2) / (2 * r * s) ^ 4 -
            2 * (M + E) * s * (Z * α) / (2 * r * s) ^ 3)) *
        R ((2 * r * s) / (2 * s)))
  rw [hd2, hdiv_r, hsqrt_eq, ← hs_sq]
  have hr_ne : r ≠ 0 := hr.ne'
  field_simp [hr_ne, hs_ne]
  ring

/-- Equivalence of the vanishing of `ncRadialKGResidual` and `correctedScaledKGResidual` under
the bound-state regime `|E| < M`. -/
theorem corrected_eq10_rescaling_eq_zero_iff {M E Z α θ : ℝ} {ℓ : ℕ} {m : ℤ} {R : ℝ → ℝ}
    {r : ℝ} (hE : |E| < M) (hr : 0 < r) (hR : ContDiffAt ℝ 2 R r) :
    ncRadialKGResidual M E Z α θ ℓ m R r = 0 ↔
      correctedScaledKGResidual M E Z α θ ℓ m
        (fun ρ ↦ R (ρ / (2 * Real.sqrt (M ^ 2 - E ^ 2))))
        (2 * r * Real.sqrt (M ^ 2 - E ^ 2)) = 0 := by
  rw [corrected_eq10_rescaling hE hr hR, mul_eq_zero]
  have hME : 0 < M ^ 2 - E ^ 2 := by
    obtain ⟨h1, h2⟩ := abs_lt.mp hE
    nlinarith
  have h4 : 4 * (M ^ 2 - E ^ 2) ≠ 0 := by positivity
  simp [h4]

/-- Disproof of the compiled dimensionless rescaling equivalence (`Eq. (10)` of
`arXiv:0911.4929v1`), caused by the spurious `1 / M` factor in `paperVarsigma`. -/
theorem eq10_rescaling_disproof :
    ¬ (∀ (M E Z α θ : ℝ) (ℓ : ℕ) (m : ℤ) (R : ℝ → ℝ) (r : ℝ),
      0 < M → |E| < M → 0 < Z * α → 0 < r → ContDiffAt ℝ 2 R r →
      (ncRadialKGResidual M E Z α θ ℓ m R r = 0 ↔
        paperScaledKGResidual M E Z α θ ℓ m
          (fun ρ ↦ R (ρ / (2 * Real.sqrt (M ^ 2 - E ^ 2))))
          (2 * r * Real.sqrt (M ^ 2 - E ^ 2)) = 0)) := by
  intro hall
  let R : ℝ → ℝ := fun _ ↦ 1
  have hR_cd : ContDiff ℝ 2 R := contDiff_const
  have h := hall 2 0 1 1 0 0 0 R 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hR_cd.contDiffAt
  have hd2_const : ∀ x : ℝ, iteratedDeriv 2 (fun _ : ℝ ↦ (1 : ℝ)) x = 0 := by
    intro x
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    simp [deriv_const]
  have hnc : ncRadialKGResidual 2 0 1 1 0 0 0 R 1 = 0 := by
    rw [ncRadialKGResidual_apply]
    change iteratedDeriv 2 (fun _ : ℝ ↦ (1 : ℝ)) 1 - _ = 0
    rw [hd2_const]
    norm_num
  have hpaper := h.mp hnc
  have hsqrt4 : Real.sqrt ((2 : ℝ) ^ 2 - 0 ^ 2) = 2 := by
    have : (2 : ℝ) ^ 2 - 0 ^ 2 = 2 ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  have hsqrt1 : Real.sqrt (1 + 2 * (0 : ℝ) / (2 - 0)) = 1 := by norm_num
  have hρ : 2 * (1 : ℝ) * Real.sqrt ((2 : ℝ) ^ 2 - 0 ^ 2) = 4 := by linarith
  have hfun : (fun ρ : ℝ ↦ R (ρ / (2 * Real.sqrt ((2 : ℝ) ^ 2 - 0 ^ 2)))) =
      fun _ : ℝ ↦ (1 : ℝ) := rfl
  rw [hfun, hρ, paperScaledKGResidual_apply, paperVarsigma_apply, hsqrt1, hd2_const] at hpaper
  norm_num at hpaper

end Papers.arxiv_0911_4929
