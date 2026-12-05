module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Rezaei Akbarieh, Hossein Motavalli,
   "The Klein-Gordon Equation for the Coulomb Potential in Non-commutative Space",
   arXiv:0911.4929 (v1), https://arxiv.org/abs/0911.4929. Public domain dedication under CC
   Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Finset.Interval
public import Papers.arxiv_0911_4929.RadialIntegrals
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Card
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.ContDiff.Differentiable

/-!
# First-Order Non-Commutative Energy Shift, Degeneracy Breaking, and Disproof

Formalizes the `O(θ)` linearization of the non-commutative Coulomb radial Klein-Gordon ODE,
Wronskian self-adjointness on `(0, ∞)`, the exact shift `trueDeltaE`, `2 * ℓ + 1` degeneracy
breaking, 3D Bopp-shift comparison `trueDeltaE3D`, joint non-vacuity
(`standing_hypotheses_nonvacuous`), and disproofs of `paperDeltaE` (`main.tex:215-218`).

## Main declarations

- `Papers.«arxiv-0911.4929».ncFirstOrderSource`,
  `Papers.«arxiv-0911.4929».hasDerivAt_ncRadialKGResidual_at_zero`,
  `Papers.«arxiv-0911.4929».integral_Ioi_mul_unperturbed_eq_zero`,
  `Papers.«arxiv-0911.4929».rayleighQuotient_denom_eq`: `O(θ)` linearization and Wronskian
  orthogonality.
- `Papers.«arxiv-0911.4929».trueDeltaECoeff`, `Papers.«arxiv-0911.4929».trueDeltaE`,
  `Papers.«arxiv-0911.4929».trueDeltaECoeff_eq_expectation`,
  `Papers.«arxiv-0911.4929».fredholm_linearized_shift_eq_trueDeltaECoeff`,
  `Papers.«arxiv-0911.4929».splitting_poly_pos`, `Papers.«arxiv-0911.4929».trueDeltaECoeff_pos`,
  `Papers.«arxiv-0911.4929».trueDeltaECoeff_nonzero`,
  `Papers.«arxiv-0911.4929».degeneracy_broken_injOn`,
  `Papers.«arxiv-0911.4929».card_energy_levels_eq_two_mul_add_one`: Fredholm solvability and
  `2ℓ + 1` degeneracy lifting.
- `Papers.«arxiv-0911.4929».trueDeltaE3D`,
  `Papers.«arxiv-0911.4929».trueDeltaE3D_eq_coulomb_bopp_expectation`,
  `Papers.«arxiv-0911.4929».standing_hypotheses_nonvacuous`: 3D Coulomb Bopp-shift comparison and
  explicit joint non-vacuity witness.
- `Papers.«arxiv-0911.4929».paperDeltaE`,
  `Papers.«arxiv-0911.4929».paperDeltaE_vanishes_at_witness`,
  `Papers.«arxiv-0911.4929».deltaE_NC_disproof`: printed `ΔE_NC` formula and public disproof.

## Source correspondence

- `arXiv:0911.4929v1`, `main.tex` lines 196-244.

## Formalization notes

- In `main.tex:215-218`, printed `paperDeltaE` inherits unscaled `ρ`-moments, omits Jacobian and
  Rayleigh-denominator factors, uses `paperEnergy`, allows invalid `n = 0` / `ℓ = 0` indices, and
  can vanish for `m, θ ≠ 0` (`paperDeltaE_vanishes_at_witness`, `deltaE_NC_disproof`).

All proved results hold under standard Lean axioms.
-/

public section

namespace Papers.arxiv_0911_4929

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Linearized `O(θ)` Perturbation Derivative & Fredholm Self-Adjointness -/

/-- First-order `O(θ)` perturbative source coefficient multiplying `R₀`. -/
noncomputable def ncFirstOrderSource (M E Z α : ℝ) (ℓ : ℕ) (m : ℤ) (E1 r : ℝ) : ℝ :=
  -(2 * E + 2 * (Z * α) / r) * E1 +
    (m : ℝ) * ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 4 - (E + M) * (Z * α) / r ^ 3)

theorem ncFirstOrderSource_def : ncFirstOrderSource = fun (M E Z α : ℝ) (ℓ : ℕ) (m : ℤ) E1 r ↦
    -(2 * E + 2 * (Z * α) / r) * E1 +
      (m : ℝ) * ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 4 - (E + M) * (Z * α) / r ^ 3) := by rfl

@[simp] theorem ncFirstOrderSource_apply (M E Z α : ℝ) (ℓ : ℕ) (m : ℤ) (E1 r : ℝ) :
    ncFirstOrderSource M E Z α ℓ m E1 r = -(2 * E + 2 * (Z * α) / r) * E1 +
      (m : ℝ) * ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 4 - (E + M) * (Z * α) / r ^ 3) := by rfl

/-- Exact `θ = 0` derivative of `ncRadialKGResidual M (E θ) Z α θ ℓ m (R θ) r`. -/
theorem hasDerivAt_ncRadialKGResidual_at_zero {M Z α r : ℝ} {ℓ : ℕ} {m : ℤ}
    {E : ℝ → ℝ} {E0 E1 : ℝ} {R : ℝ → ℝ → ℝ} {R0 R1 : ℝ → ℝ}
    (hr : r ≠ 0) (hE : HasDerivAt E E1 0) (hE0 : E 0 = E0) (hR0 : R 0 = R0)
    (hR1 : HasDerivAt (fun θ ↦ R θ r) (R1 r) 0)
    (hR2 : HasDerivAt (fun θ ↦ iteratedDeriv 2 (R θ) r) (iteratedDeriv 2 R1 r) 0) :
    HasDerivAt (fun θ ↦ ncRadialKGResidual M (E θ) Z α θ ℓ m (R θ) r)
      (ncRadialKGResidual M E0 Z α 0 ℓ m R1 r -
        ncFirstOrderSource M E0 Z α ℓ m E1 r * R0 r) 0 := by
  let A : ℝ → ℝ := fun θ ↦
    (ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2 - 2 * (E θ + M) * (Z * α) / r + (M ^ 2 - E θ ^ 2)
  let B : ℝ → ℝ := fun θ ↦ (m : ℝ) * θ / (2 * r)
  let C : ℝ → ℝ := fun θ ↦
    2 * (ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 3 - 2 * (E θ + M) * (Z * α) / r ^ 2
  have hsq : HasDerivAt (fun θ ↦ E θ ^ 2) (2 * E0 * E1) 0 := by
    simpa [sq] using (hE.fun_mul hE).congr_deriv (by rw [hE0]; ring)
  have hA : HasDerivAt A (-(2 * E0 + 2 * (Z * α) / r) * E1) 0 :=
    (((((hE.add_const M).const_mul 2).mul_const (Z * α)).div_const r).const_sub
      ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2)).add (hsq.const_sub (M ^ 2)) |>.congr_deriv (by ring)
  have hB : HasDerivAt B ((m : ℝ) / (2 * r)) 0 := by
    simpa [B] using ((hasDerivAt_id (0 : ℝ)).const_mul (m : ℝ)).div_const (2 * r)
  have hC : HasDerivAt C (-2 * E1 * (Z * α) / r ^ 2) 0 :=
    (((((hE.add_const M).const_mul 2).mul_const (Z * α)).div_const (r ^ 2)).const_sub
      (2 * (ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 3)).congr_deriv (by ring)
  have hBC : HasDerivAt (fun θ ↦ B θ * C θ)
      ((m : ℝ) * ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 4 - (E0 + M) * (Z * α) / r ^ 3)) 0 := by
    refine (hB.fun_mul hC).congr_deriv ?_
    simp [B, C, hE0, zero_mul, add_zero]; field_simp [hr]
  have hABC : HasDerivAt (fun θ ↦ A θ + B θ * C θ)
      (ncFirstOrderSource M E0 Z α ℓ m E1 r) 0 :=
    (hA.add hBC).congr_deriv (by rw [ncFirstOrderSource_apply])
  have hprod : HasDerivAt (fun θ ↦ (A θ + B θ * C θ) * R θ r)
      (ncFirstOrderSource M E0 Z α ℓ m E1 r * R0 r + A 0 * R1 r) 0 := by
    simpa [show A 0 + B 0 * C 0 = A 0 by simp [B], hR0] using hABC.fun_mul hR1
  rw [show (fun θ ↦ ncRadialKGResidual M (E θ) Z α θ ℓ m (R θ) r) =
      fun θ ↦ iteratedDeriv 2 (R θ) r - (A θ + B θ * C θ) * R θ r from
    funext fun θ ↦ by simp only [ncRadialKGResidual_apply, A, B, C]]
  exact (hR2.sub hprod).congr_deriv (by simp only [ncRadialKGResidual_apply, A, hE0]; ring)

private lemma contDiff_correctedRadialSol (M Z α : ℝ) (n ℓ : ℕ) :
    ContDiff ℝ 2 (correctedRadialSol M Z α n ℓ) := by
  have hprof : ContDiff ℝ 2 (paperRadialSol n ℓ (correctedNormConst M (Z * α) n ℓ)) := by
    simpa only [paperRadialSol_def] using
      contDiff_const.mul (contDiff_radialLaguerreProfile n ℓ)
  have hlin : ContDiff ℝ 2
      (fun r : ℝ ↦ 2 * r * Real.sqrt (M ^ 2 - correctedEnergy M (Z * α) n ^ 2)) :=
    (contDiff_const.mul contDiff_id).mul contDiff_const
  simpa only [correctedRadialSol_def, Function.comp_def] using hprof.comp hlin

private lemma wronskian_hasDerivAt_of_pos {M Z α : ℝ} {n ℓ : ℕ}
    (hM : 0 < M) (hZα : 0 < Z * α) (hnl : ℓ + 1 ≤ n)
    {R1 : ℝ → ℝ} (hR1 : ∀ r > 0, ContDiffAt ℝ 2 R1 r) {r : ℝ} (hr : 0 < r) :
    HasDerivAt
      (fun t ↦ correctedRadialSol M Z α n ℓ t * deriv R1 t -
        deriv (correctedRadialSol M Z α n ℓ) t * R1 t)
      (correctedRadialSol M Z α n ℓ r *
        ncRadialKGResidual M (correctedEnergy M (Z * α) n) Z α 0 ℓ 0 R1 r) r := by
  let R0 := correctedRadialSol M Z α n ℓ
  have h0 : ContDiffAt ℝ 2 R0 r := (contDiff_correctedRadialSol M Z α n ℓ).contDiffAt
  have h1 : ContDiffAt ℝ 2 R1 r := hR1 r hr
  have hdd0 : HasDerivAt (deriv R0) (iteratedDeriv 2 R0 r) r := by
    simpa [iteratedDeriv_succ', iteratedDeriv_one] using h0.differentiableAt_deriv_two.hasDerivAt
  have hdd1 : HasDerivAt (deriv R1) (iteratedDeriv 2 R1 r) r := by
    simpa [iteratedDeriv_succ', iteratedDeriv_one] using h1.differentiableAt_deriv_two.hasDerivAt
  have hsol := correctedRadialSol_solves_ode hM hZα hnl hr
  refine (((h0.differentiableAt (by decide)).hasDerivAt.fun_mul hdd1).sub
    (hdd0.fun_mul (h1.differentiableAt (by decide)).hasDerivAt)).congr_deriv ?_
  rw [ncRadialKGResidual_apply] at hsol ⊢; linear_combination -(R1 r) * hsol

/-- Integration-by-parts orthogonality for the unperturbed commutative radial Klein-Gordon
operator on `(0, ∞)` when the Wronskian vanishes at `0+` and `+∞`. -/
theorem integral_Ioi_mul_unperturbed_eq_zero {M Z α : ℝ} {n ℓ : ℕ}
    (hM : 0 < M) (hZα : 0 < Z * α) (hnl : ℓ + 1 ≤ n)
    {R1 : ℝ → ℝ} (hR1 : ∀ r > 0, ContDiffAt ℝ 2 R1 r)
    (hInt : IntegrableOn (fun r ↦ correctedRadialSol M Z α n ℓ r *
      ncRadialKGResidual M (correctedEnergy M (Z * α) n) Z α 0 ℓ 0 R1 r) (Set.Ioi 0))
    (hW0 : Tendsto (fun r ↦ correctedRadialSol M Z α n ℓ r * deriv R1 r -
      deriv (correctedRadialSol M Z α n ℓ) r * R1 r) (𝓝[>] 0) (𝓝 0))
    (hWtop : Tendsto (fun r ↦ correctedRadialSol M Z α n ℓ r * deriv R1 r -
      deriv (correctedRadialSol M Z α n ℓ) r * R1 r) atTop (𝓝 0)) :
    ∫ r in Set.Ioi (0 : ℝ), correctedRadialSol M Z α n ℓ r *
      ncRadialKGResidual M (correctedEnergy M (Z * α) n) Z α 0 ℓ 0 R1 r = 0 := by
  let W : ℝ → ℝ := fun r ↦ correctedRadialSol M Z α n ℓ r * deriv R1 r -
    deriv (correctedRadialSol M Z α n ℓ) r * R1 r
  let g : ℝ → ℝ := fun r ↦ correctedRadialSol M Z α n ℓ r *
    ncRadialKGResidual M (correctedEnergy M (Z * α) n) Z α 0 ℓ 0 R1 r
  have htail : ∀ k : ℕ, ∫ r in Set.Ioi (1 / ((k : ℝ) + 1)), g r = -W (1 / ((k : ℝ) + 1)) := by
    intro k
    have hd : ∀ x ∈ Set.Ici (1 / ((k : ℝ) + 1)), HasDerivAt W (g x) x := fun x hx ↦
      wronskian_hasDerivAt_of_pos hM hZα hnl hR1 (lt_of_lt_of_le (by positivity) hx)
    simpa [zero_sub] using MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hd
      (hInt.mono_set (Set.Ioi_subset_Ioi (by positivity))) hWtop
  let F : ℕ → ℝ → ℝ := fun k r ↦ (Set.Ioi (1 / ((k : ℝ) + 1))).indicator g r
  have hlim : ∀ᵐ r ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      Tendsto (fun k ↦ F k r) atTop (𝓝 (g r)) := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun r (hr : 0 < r) ↦ ?_)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
    exact (Set.indicator_of_mem (Set.mem_Ioi.mpr <| lt_of_le_of_lt
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1))
      hN) g).symm
  have htend_int : Tendsto (fun k ↦ ∫ r in Set.Ioi (0 : ℝ), F k r) atTop
      (𝓝 (∫ r in Set.Ioi (0 : ℝ), g r)) :=
    MeasureTheory.tendsto_integral_of_dominated_convergence (fun r ↦ ‖g r‖)
      (fun k ↦ hInt.aestronglyMeasurable.indicator measurableSet_Ioi) hInt.norm
      (fun k ↦ ae_of_all _ fun r ↦ norm_indicator_le_norm_self g r) hlim
  have hFeq : (fun k : ℕ ↦ ∫ r in Set.Ioi (0 : ℝ), F k r) =
      fun k : ℕ ↦ -W (1 / ((k : ℝ) + 1)) := funext fun k ↦ by
    rw [← htail k]
    simp only [F, MeasureTheory.setIntegral_indicator measurableSet_Ioi,
      Set.Ioi_inter_Ioi, max_eq_right (by positivity : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1))]
  have hseq : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall fun k ↦ Set.mem_Ioi.mpr (by positivity))
  exact tendsto_nhds_unique htend_int (by rw [hFeq, ← neg_zero]; exact (hW0.comp hseq).neg)

/-- Rayleigh-quotient denominator identity:
`2 * E₀ * ∫ R₀² + 2 * (Z * α) * ∫ (R₀² / r) = 2 * M`. -/
theorem rayleighQuotient_denom_eq {M Z α : ℝ} {n ℓ : ℕ}
    (hM : 0 < M) (hZα : 0 < Z * α) (hnl : ℓ + 1 ≤ n) :
    2 * correctedEnergy M (Z * α) n *
        (∫ r in Set.Ioi (0 : ℝ), correctedRadialSol M Z α n ℓ r ^ 2) +
      2 * (Z * α) *
        (∫ r in Set.Ioi (0 : ℝ), correctedRadialSol M Z α n ℓ r ^ 2 * r⁻¹) = 2 * M := by
  have hn : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hden : (n : ℝ) ^ 2 + (Z * α) ^ 2 ≠ 0 := by positivity
  rw [integral_correctedRadialSol_sq hM hZα hnl,
    integral_correctedRadialSol_sq_mul_inv hM hZα hnl,
    sqrt_eff_correctedEnergy hM hZα hn, correctedEnergy_apply]
  field_simp [hn0.ne', hden]; ring

/-! ### 2. Exact First-Order Energy Shift (`trueDeltaE`) & Degeneracy Breaking -/

/-- Exact first-order `O(θ)` energy-shift coefficient `E₁` such that `ΔE = θ * E₁`. -/
noncomputable def trueDeltaECoeff (M Z α : ℝ) (n ℓ : ℕ) (m : ℤ) : ℝ :=
  16 * (m : ℝ) * M ^ 3 * (n : ℝ) ^ 3 * (Z * α) ^ 4 *
      ((2 * (ℓ : ℝ) ^ 2 + 2 * (ℓ : ℝ) + 3) * (n : ℝ) ^ 2 -
        2 * (ℓ : ℝ) ^ 2 * ((ℓ : ℝ) + 1) ^ 2) /
    ((ℓ : ℝ) * ((ℓ : ℝ) + 1) * (2 * (ℓ : ℝ) - 1) * (2 * (ℓ : ℝ) + 1) *
      (2 * (ℓ : ℝ) + 3) * ((n : ℝ) ^ 2 + (Z * α) ^ 2) ^ 4)

theorem trueDeltaECoeff_def : trueDeltaECoeff = fun (M Z α : ℝ) (n ℓ : ℕ) (m : ℤ) ↦
    16 * (m : ℝ) * M ^ 3 * (n : ℝ) ^ 3 * (Z * α) ^ 4 *
        ((2 * (ℓ : ℝ) ^ 2 + 2 * (ℓ : ℝ) + 3) * (n : ℝ) ^ 2 -
          2 * (ℓ : ℝ) ^ 2 * ((ℓ : ℝ) + 1) ^ 2) /
      ((ℓ : ℝ) * ((ℓ : ℝ) + 1) * (2 * (ℓ : ℝ) - 1) * (2 * (ℓ : ℝ) + 1) *
        (2 * (ℓ : ℝ) + 3) * ((n : ℝ) ^ 2 + (Z * α) ^ 2) ^ 4) := by rfl

theorem trueDeltaECoeff_apply (M Z α : ℝ) (n ℓ : ℕ) (m : ℤ) :
    trueDeltaECoeff M Z α n ℓ m = 16 * (m : ℝ) * M ^ 3 * (n : ℝ) ^ 3 * (Z * α) ^ 4 *
        ((2 * (ℓ : ℝ) ^ 2 + 2 * (ℓ : ℝ) + 3) * (n : ℝ) ^ 2 -
          2 * (ℓ : ℝ) ^ 2 * ((ℓ : ℝ) + 1) ^ 2) /
      ((ℓ : ℝ) * ((ℓ : ℝ) + 1) * (2 * (ℓ : ℝ) - 1) * (2 * (ℓ : ℝ) + 1) *
        (2 * (ℓ : ℝ) + 3) * ((n : ℝ) ^ 2 + (Z * α) ^ 2) ^ 4) := by rfl

/-- Exact first-order non-commutative Coulomb Klein-Gordon energy shift `θ * trueDeltaECoeff`. -/
noncomputable def trueDeltaE (M Z α θ : ℝ) (n ℓ : ℕ) (m : ℤ) : ℝ :=
  θ * trueDeltaECoeff M Z α n ℓ m

theorem trueDeltaE_def : trueDeltaE = fun (M Z α θ : ℝ) (n ℓ : ℕ) (m : ℤ) ↦
    θ * trueDeltaECoeff M Z α n ℓ m := by rfl

theorem trueDeltaE_apply (M Z α θ : ℝ) (n ℓ : ℕ) (m : ℤ) :
    trueDeltaE M Z α θ n ℓ m = θ * trueDeltaECoeff M Z α n ℓ m := by rfl

/-- Exact equality between the radial perturbation expectation integral and `trueDeltaECoeff`. -/
theorem trueDeltaECoeff_eq_expectation {M Z α : ℝ} {n ℓ : ℕ} (m : ℤ)
    (hM : 0 < M) (hZα : 0 < Z * α) (hℓ : 1 ≤ ℓ) (hnl : ℓ + 1 ≤ n) :
    (m : ℝ) / (2 * M) *
        ((ℓ : ℝ) * ((ℓ : ℝ) + 1) *
            (∫ r in Set.Ioi (0 : ℝ), correctedRadialSol M Z α n ℓ r ^ 2 * (r ^ 4)⁻¹) -
          (correctedEnergy M (Z * α) n + M) * (Z * α) *
            (∫ r in Set.Ioi (0 : ℝ), correctedRadialSol M Z α n ℓ r ^ 2 * (r ^ 3)⁻¹)) =
      trueDeltaECoeff M Z α n ℓ m := by
  have hn : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hden : (n : ℝ) ^ 2 + (Z * α) ^ 2 ≠ 0 := by positivity
  rw [integral_correctedRadialSol_sq_mul_inv_four hM hZα hℓ hnl,
    integral_correctedRadialSol_sq_mul_inv_cube hM hZα hℓ hnl,
    sqrt_eff_correctedEnergy hM hZα hn, correctedEnergy_apply, trueDeltaECoeff_apply]
  have hsq : M ^ 2 - (M * (((n : ℝ) ^ 2 - (Z * α) ^ 2) / ((n : ℝ) ^ 2 + (Z * α) ^ 2))) ^ 2 =
      4 * M ^ 2 * (n : ℝ) ^ 2 * (Z * α) ^ 2 / ((n : ℝ) ^ 2 + (Z * α) ^ 2) ^ 2 := by
    field_simp [hden]; ring
  rw [hsq]
  field_simp [hM.ne', hZα.ne', hn0.ne', hden, (by linarith : (ℓ : ℝ) ≠ 0),
    (by linarith : (ℓ : ℝ) + 1 ≠ 0), (by linarith : 2 * (ℓ : ℝ) - 1 ≠ 0),
    (by linarith : 2 * (ℓ : ℝ) + 1 ≠ 0), (by linarith : 2 * (ℓ : ℝ) + 3 ≠ 0)]
  ring

/-- Fredholm / solvability theorem: any `C²` first-order perturbation `(E₁, R₁)` satisfying the
linearized ODE with vanishing Wronskian at `0+` and `+∞` forces `E₁ = trueDeltaECoeff`. -/
theorem fredholm_linearized_shift_eq_trueDeltaECoeff {M Z α E1 : ℝ} {n ℓ : ℕ} {m : ℤ}
    {R1 : ℝ → ℝ} (hM : 0 < M) (hZα : 0 < Z * α) (hℓ : 1 ≤ ℓ) (hnl : ℓ + 1 ≤ n)
    (hR1 : ∀ r > 0, ContDiffAt ℝ 2 R1 r)
    (hInt : IntegrableOn (fun r ↦ correctedRadialSol M Z α n ℓ r *
      ncRadialKGResidual M (correctedEnergy M (Z * α) n) Z α 0 ℓ 0 R1 r) (Set.Ioi 0))
    (hW0 : Tendsto (fun r ↦ correctedRadialSol M Z α n ℓ r * deriv R1 r -
      deriv (correctedRadialSol M Z α n ℓ) r * R1 r) (𝓝[>] 0) (𝓝 0))
    (hWtop : Tendsto (fun r ↦ correctedRadialSol M Z α n ℓ r * deriv R1 r -
      deriv (correctedRadialSol M Z α n ℓ) r * R1 r) atTop (𝓝 0))
    (hODE : ∀ r > 0,
      ncRadialKGResidual M (correctedEnergy M (Z * α) n) Z α 0 ℓ m R1 r =
        ncFirstOrderSource M (correctedEnergy M (Z * α) n) Z α ℓ m E1 r *
          correctedRadialSol M Z α n ℓ r) :
    E1 = trueDeltaECoeff M Z α n ℓ m := by
  let E0 := correctedEnergy M (Z * α) n
  let R0 := correctedRadialSol M Z α n ℓ
  have horth := integral_Ioi_mul_unperturbed_eq_zero hM hZα hnl hR1 hInt hW0 hWtop
  have hi := fun k hk ↦ integrableOn_correctedRadialSol_sq_mul_inv_pow hM hZα hnl k hk
  let c0 := -(2 * E0 * E1); let c1 := -(2 * (Z * α) * E1)
  let c4 := (m : ℝ) * ((ℓ : ℝ) * ((ℓ : ℝ) + 1)); let c3 := -((m : ℝ) * ((E0 + M) * (Z * α)))
  have hcongr : ∫ r in Set.Ioi (0 : ℝ), R0 r * ncRadialKGResidual M E0 Z α 0 ℓ 0 R1 r =
      ∫ r in Set.Ioi (0 : ℝ),
        ((c0 * (R0 r ^ 2 * (r ^ 0)⁻¹) + c1 * (R0 r ^ 2 * (r ^ 1)⁻¹)) +
          c4 * (R0 r ^ 2 * (r ^ 4)⁻¹)) + c3 * (R0 r ^ 2 * (r ^ 3)⁻¹) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    have hm0 : ncRadialKGResidual M E0 Z α 0 ℓ 0 R1 r =
        ncRadialKGResidual M E0 Z α 0 ℓ m R1 r := by simp only [ncRadialKGResidual_apply]; ring
    rw [hm0, hODE r hr, ncFirstOrderSource_apply]
    simp only [c0, c1, c4, c3]; field_simp [hr.ne']; ring
  have h12 := ((hi 0 (by omega)).const_mul c0).fun_add ((hi 1 (by omega)).const_mul c1)
  rw [hcongr, integral_add (h12.fun_add ((hi 4 (by omega)).const_mul c4))
      ((hi 3 (by omega)).const_mul c3),
    integral_add h12 ((hi 4 (by omega)).const_mul c4),
    integral_add ((hi 0 (by omega)).const_mul c0) ((hi 1 (by omega)).const_mul c1)] at horth
  simp only [integral_const_mul, pow_zero, pow_one, inv_one, mul_one] at horth
  have hlin : 2 * M * E1 = (m : ℝ) * ((ℓ : ℝ) * ((ℓ : ℝ) + 1) *
      (∫ r in Set.Ioi (0 : ℝ), R0 r ^ 2 * (r ^ 4)⁻¹) -
      (E0 + M) * (Z * α) * (∫ r in Set.Ioi (0 : ℝ), R0 r ^ 2 * (r ^ 3)⁻¹)) := by
    dsimp only [c0, c1, c4, c3, E0, R0] at horth
    linear_combination -horth - E1 * rayleighQuotient_denom_eq hM hZα hnl
  rw [← trueDeltaECoeff_eq_expectation m hM hZα hℓ hnl,
    show E1 = (2 * M * E1) / (2 * M) by field_simp [hM.ne'], hlin]; ring

/-- Positivity lower bound on the radial splitting numerator polynomial for `ℓ + 1 ≤ n`. -/
theorem splitting_poly_pos {n ℓ : ℕ} (hnl : ℓ + 1 ≤ n) :
    (2 * (ℓ : ℝ) + 3) * ((ℓ : ℝ) + 1) ^ 2 ≤
      (2 * (ℓ : ℝ) ^ 2 + 2 * (ℓ : ℝ) + 3) * (n : ℝ) ^ 2 -
        2 * (ℓ : ℝ) ^ 2 * ((ℓ : ℝ) + 1) ^ 2 := by
  have h : ((ℓ : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hnl
  have hle : ((ℓ : ℝ) + 1) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
  have hc : 0 ≤ 2 * (ℓ : ℝ) ^ 2 + 2 * (ℓ : ℝ) + 3 := by positivity
  nlinarith

/-- Strict positivity of the unit-`m` first-order energy-shift coefficient `trueDeltaECoeff`. -/
theorem trueDeltaECoeff_pos {M Z α : ℝ} {n ℓ : ℕ}
    (hM : 0 < M) (hZα : 0 < Z * α) (hℓ : 1 ≤ ℓ) (hnl : ℓ + 1 ≤ n) :
    0 < trueDeltaECoeff M Z α n ℓ 1 := by
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hn1 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have hpoly : 0 < (2 * (ℓ : ℝ) ^ 2 + 2 * (ℓ : ℝ) + 3) * (n : ℝ) ^ 2 -
      2 * (ℓ : ℝ) ^ 2 * ((ℓ : ℝ) + 1) ^ 2 :=
    lt_of_lt_of_le (by positivity) (splitting_poly_pos hnl)
  have h2l : 0 < 2 * (ℓ : ℝ) - 1 := by linarith
  rw [trueDeltaECoeff_apply]; refine div_pos ?_ (by positivity); norm_num; positivity

/-- Nonvanishing of the unit-`m` first-order energy-shift coefficient `trueDeltaECoeff`. -/
theorem trueDeltaECoeff_nonzero {M Z α : ℝ} {n ℓ : ℕ}
    (hM : 0 < M) (hZα : 0 < Z * α) (hℓ : 1 ≤ ℓ) (hnl : ℓ + 1 ≤ n) :
    trueDeltaECoeff M Z α n ℓ 1 ≠ 0 :=
  (trueDeltaECoeff_pos hM hZα hℓ hnl).ne'

/-- Injectivity of the first-order shifted energy levels on `m ∈ [-ℓ, ℓ]` for `θ ≠ 0` and
`1 ≤ ℓ`. -/
theorem degeneracy_broken_injOn {M Z α θ : ℝ} {n ℓ : ℕ}
    (hθ : θ ≠ 0) (hM : 0 < M) (hZα : 0 < Z * α) (hℓ : 1 ≤ ℓ) (hnl : ℓ + 1 ≤ n) :
    Set.InjOn (fun m : ℤ ↦ correctedEnergy M (Z * α) n + trueDeltaE M Z α θ n ℓ m)
      (Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ) : Set ℤ) := by
  intro m₁ _ m₂ _ h
  have hc := mul_ne_zero hθ (trueDeltaECoeff_nonzero hM hZα hℓ hnl)
  have hmul : ∀ m : ℤ, trueDeltaE M Z α θ n ℓ m = (m : ℝ) * (θ * trueDeltaECoeff M Z α n ℓ 1) :=
    fun m ↦ by simp only [trueDeltaE_apply, trueDeltaECoeff_apply, Int.cast_one]; ring
  rw [add_left_cancel_iff, hmul m₁, hmul m₂] at h
  exact Int.cast_injective (mul_right_cancel₀ hc h)

/-- Each orbital level `ℓ ≥ 1` splits into `2 * ℓ + 1` distinct first-order sublevels for
`θ ≠ 0`. -/
theorem card_energy_levels_eq_two_mul_add_one {M Z α θ : ℝ} {n ℓ : ℕ}
    (hθ : θ ≠ 0) (hM : 0 < M) (hZα : 0 < Z * α) (hℓ : 1 ≤ ℓ) (hnl : ℓ + 1 ≤ n) :
    ((Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ)).image
      (fun m : ℤ ↦ correctedEnergy M (Z * α) n + trueDeltaE M Z α θ n ℓ m)).card =
      2 * ℓ + 1 := by
  rw [Finset.card_image_of_injOn (degeneracy_broken_injOn hθ hM hZα hℓ hnl), Int.card_Icc]; omega

/-- Pure 3D Coulomb Bopp-shift contribution `trueDeltaE3D`. -/
noncomputable def trueDeltaE3D (M Z α θ : ℝ) (n ℓ : ℕ) (m : ℤ) : ℝ :=
  -(16 * (m : ℝ) * θ * M ^ 3 * (n : ℝ) ^ 5 * (Z * α) ^ 4) /
    ((ℓ : ℝ) * ((ℓ : ℝ) + 1) * (2 * (ℓ : ℝ) + 1) * ((n : ℝ) ^ 2 + (Z * α) ^ 2) ^ 4)

theorem trueDeltaE3D_def : trueDeltaE3D = fun (M Z α θ : ℝ) (n ℓ : ℕ) (m : ℤ) ↦
    -(16 * (m : ℝ) * θ * M ^ 3 * (n : ℝ) ^ 5 * (Z * α) ^ 4) /
      ((ℓ : ℝ) * ((ℓ : ℝ) + 1) * (2 * (ℓ : ℝ) + 1) * ((n : ℝ) ^ 2 + (Z * α) ^ 2) ^ 4) := by rfl

@[simp] theorem trueDeltaE3D_apply (M Z α θ : ℝ) (n ℓ : ℕ) (m : ℤ) :
    trueDeltaE3D M Z α θ n ℓ m = -(16 * (m : ℝ) * θ * M ^ 3 * (n : ℝ) ^ 5 * (Z * α) ^ 4) /
      ((ℓ : ℝ) * ((ℓ : ℝ) + 1) * (2 * (ℓ : ℝ) + 1) * ((n : ℝ) ^ 2 + (Z * α) ^ 2) ^ 4) := by rfl

/-- `trueDeltaE3D` equals the expectation value of the 3D Coulomb Bopp-shift term alone. -/
theorem trueDeltaE3D_eq_coulomb_bopp_expectation {M Z α θ : ℝ} {n ℓ : ℕ} (m : ℤ)
    (hM : 0 < M) (hZα : 0 < Z * α) (hℓ : 1 ≤ ℓ) (hnl : ℓ + 1 ≤ n) :
    trueDeltaE3D M Z α θ n ℓ m =
      θ * (-(m : ℝ) * (correctedEnergy M (Z * α) n + M) * (Z * α) / (2 * M) *
        (∫ r in Set.Ioi (0 : ℝ), correctedRadialSol M Z α n ℓ r ^ 2 * (r ^ 3)⁻¹)) := by
  have hn : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hden : (n : ℝ) ^ 2 + (Z * α) ^ 2 ≠ 0 := by positivity
  rw [integral_correctedRadialSol_sq_mul_inv_cube hM hZα hℓ hnl,
    sqrt_eff_correctedEnergy hM hZα hn, correctedEnergy_apply, trueDeltaE3D_apply]
  field_simp [hM.ne', hZα.ne', hn0.ne', hden, (by linarith : (ℓ : ℝ) ≠ 0),
    (by linarith : (ℓ : ℝ) + 1 ≠ 0), (by linarith : 2 * (ℓ : ℝ) + 1 ≠ 0)]
  ring

/-! ### 3. Explicit Joint Non-Vacuity Witness for Standing and Fredholm Hypotheses -/

private noncomputable def witnessG (ρ : ℝ) : ℝ :=
  -64 / 25 - (32 / 25) * ρ + (32 / 75) * ρ ^ 2 * Real.log ρ + (8 / 125) * ρ ^ 3

private noncomputable def witnessG' (ρ : ℝ) : ℝ :=
  -32 / 25 + (32 / 75) * (2 * ρ * Real.log ρ + ρ) + 3 * (8 / 125) * ρ ^ 2

private noncomputable def witnessG'' (ρ : ℝ) : ℝ :=
  (32 / 75) * (2 * Real.log ρ + 3) + 6 * (8 / 125) * ρ

private noncomputable def witnessProfile (ρ : ℝ) : ℝ := witnessG ρ * Real.exp (-ρ / 2)

private noncomputable def witnessR1 (r : ℝ) : ℝ :=
  correctedNormConst 1 1 2 1 * witnessProfile ((8 / 5) * r)

private lemma witnessProfile_derivs {ρ : ℝ} (hρ : 0 < ρ) :
    ContDiffAt ℝ 2 witnessProfile ρ ∧
    deriv witnessProfile ρ = (witnessG' ρ - 1 / 2 * witnessG ρ) * Real.exp (-ρ / 2) ∧
    iteratedDeriv 2 witnessProfile ρ =
      (witnessG'' ρ - witnessG' ρ + 1 / 4 * witnessG ρ) * Real.exp (-ρ / 2) := by
  have hcd : ContDiffAt ℝ 2 witnessProfile ρ :=
    (((contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).add
      ((contDiffAt_const.mul (contDiffAt_id.pow 2)).mul (Real.contDiffAt_log.mpr hρ.ne'))).add
      (contDiffAt_const.mul (contDiffAt_id.pow 3))).mul
      ((contDiffAt_id.neg.div_const 2).exp : ContDiffAt ℝ 2 _ ρ)
  have hg_d : ∀ t > 0, HasDerivAt witnessG (witnessG' t) t := fun t ht ↦ by
    have h1 := ((hasDerivAt_id' t).const_mul (32 / 25 : ℝ)).const_sub (-64 / 25 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ ↦ (32 / 75) * x ^ 2 * Real.log x)
        ((32 / 75) * (2 * t * Real.log t + t)) t :=
      (((hasDerivAt_pow 2 t).const_mul (32 / 75 : ℝ)).fun_mul
        (Real.hasDerivAt_log ht.ne')).congr_deriv (by simp [pow_one]; field_simp [ht.ne'])
    exact ((h1.fun_add h2).fun_add
      ((hasDerivAt_pow 3 t).const_mul (8 / 125 : ℝ))).congr_deriv (by simp [witnessG']; ring)
  have hg'_d : HasDerivAt witnessG' (witnessG'' ρ) ρ := by
    have ha : HasDerivAt (fun x : ℝ ↦ 2 * x * Real.log x) (2 * Real.log ρ + 2) ρ :=
      (((hasDerivAt_id' ρ).const_mul (2 : ℝ)).fun_mul
        (Real.hasDerivAt_log hρ.ne')).congr_deriv (by field_simp [hρ.ne'])
    have h2 : HasDerivAt (fun x : ℝ ↦ (32 / 75) * (2 * x * Real.log x + x))
        ((32 / 75) * (2 * Real.log ρ + 3)) ρ :=
      ((ha.fun_add (hasDerivAt_id' ρ)).const_mul (32 / 75 : ℝ)).congr_deriv (by ring)
    exact ((h2.const_add _).fun_add
      ((hasDerivAt_pow 2 ρ).const_mul (3 * (8 / 125) : ℝ))).congr_deriv
      (by simp [witnessG'']; ring)
  have hexp (t : ℝ) : HasDerivAt (fun x : ℝ ↦ Real.exp (-x / 2))
      (Real.exp (-t / 2) * (-1 / 2)) t := by
    simpa [neg_div] using ((hasDerivAt_id' t).neg.div_const 2).exp
  have hprof : ∀ t > 0, HasDerivAt witnessProfile
      ((witnessG' t - 1 / 2 * witnessG t) * Real.exp (-t / 2)) t := fun t ht ↦
    ((hg_d t ht).fun_mul (hexp t)).congr_deriv (by ring)
  have hev : deriv witnessProfile =ᶠ[𝓝 ρ]
      fun t ↦ (witnessG' t - 1 / 2 * witnessG t) * Real.exp (-t / 2) := by
    filter_upwards [isOpen_Ioi.mem_nhds hρ] with t ht using (hprof t ht).deriv
  have hcomb : HasDerivAt (fun t ↦ (witnessG' t - 1 / 2 * witnessG t) * Real.exp (-t / 2))
      ((witnessG'' ρ - witnessG' ρ + 1 / 4 * witnessG ρ) * Real.exp (-ρ / 2)) ρ :=
    ((hg'_d.fun_sub ((hg_d ρ hρ).const_mul (1 / 2))).fun_mul (hexp ρ)).congr_deriv (by ring)
  refine ⟨hcd, (hprof ρ hρ).deriv, ?_⟩
  rw [iteratedDeriv_succ', iteratedDeriv_one, hev.deriv_eq, hcomb.deriv]

private lemma witnessR1_derivs {r : ℝ} (hr : 0 < r) :
    ContDiffAt ℝ 2 witnessR1 r ∧
    deriv witnessR1 r = (8 / 5) * correctedNormConst 1 1 2 1 *
      deriv witnessProfile ((8 / 5) * r) ∧
    iteratedDeriv 2 witnessR1 r = (64 / 25) * correctedNormConst 1 1 2 1 *
      iteratedDeriv 2 witnessProfile ((8 / 5) * r) := by
  let c := correctedNormConst 1 1 2 1
  have hl (t : ℝ) : HasDerivAt (fun x : ℝ ↦ (8 / 5) * x) (8 / 5) t := by
    simpa using (hasDerivAt_id' t).const_mul (8 / 5 : ℝ)
  have hd : ∀ t > 0, deriv witnessR1 t = (8 / 5) * c * deriv witnessProfile ((8 / 5) * t) :=
    fun t ht ↦ by
      have ht_cd := (witnessProfile_derivs (by positivity : 0 < (8 / 5 : ℝ) * t)).1
      exact ((((ht_cd.differentiableAt (by decide)).hasDerivAt.comp t
        (hl t)).const_mul c).congr_deriv (by ring)).deriv
  obtain ⟨hcd, _, _⟩ := witnessProfile_derivs (by positivity : 0 < (8 / 5 : ℝ) * r)
  have hev : deriv witnessR1 =ᶠ[𝓝 r]
      fun t ↦ (8 / 5) * c * deriv witnessProfile ((8 / 5) * t) := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with t ht using hd t ht
  have h2 := ((hcd.differentiableAt_deriv_two).hasDerivAt.comp r (hl r)).const_mul ((8 / 5) * c)
  rw [Function.comp_def] at h2
  refine ⟨contDiffAt_const.mul (hcd.comp r (contDiffAt_const.mul contDiffAt_id)), hd r hr, ?_⟩
  rw [iteratedDeriv_succ', iteratedDeriv_one, hev.deriv_eq, h2.deriv,
    iteratedDeriv_succ', iteratedDeriv_one]; ring

private lemma correctedRadialSol_witness_eq (r : ℝ) :
    correctedRadialSol 1 1 1 2 1 r =
      correctedNormConst 1 1 2 1 *
        (((8 / 5 : ℝ) * r) ^ 2 * Real.exp (-((8 / 5 : ℝ) * r) / 2)) := by
  have hE : correctedEnergy 1 1 2 = 3 / 5 := by rw [correctedEnergy_apply]; norm_num
  have hs : Real.sqrt (1 ^ 2 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
    rw [show (1 : ℝ) ^ 2 - (3 / 5 : ℝ) ^ 2 = (4 / 5 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hc : (((0 : ℕ).factorial : ℝ) / ((2 + 1).factorial : ℝ)) *
      ((2 * 1 + 1).factorial : ℝ) = 1 := by norm_num [Nat.factorial]
  rw [correctedRadialSol_apply, paperRadialSol_apply, radialLaguerreProfile_apply,
    show (1 : ℝ) * 1 = 1 by norm_num, hE, hs, show (2 - 1 - 1 : ℕ) = 0 by rfl,
    Polynomial.genLaguerre_zero, Polynomial.eval_one,
    show (2 : ℝ) * r * (4 / 5) = (8 / 5) * r by ring]
  congr 1; linear_combination (((8 / 5 : ℝ) * r) ^ 2 * Real.exp (-((8 / 5 : ℝ) * r) / 2)) * hc

private lemma witnessR1_ode {r : ℝ} (hr : 0 < r) :
    ncRadialKGResidual 1 (correctedEnergy 1 (1 * 1) 2) 1 1 0 1 1 witnessR1 r =
      ncFirstOrderSource 1 (correctedEnergy 1 (1 * 1) 2) 1 1 1 1 (256 / 1875) r *
        correctedRadialSol 1 1 1 2 1 r := by
  have hE : correctedEnergy 1 (1 * 1) 2 = 3 / 5 := by rw [correctedEnergy_apply]; norm_num
  obtain ⟨_, _, hd2_prof⟩ := witnessProfile_derivs (by positivity : 0 < (8 / 5 : ℝ) * r)
  obtain ⟨_, _, hd2_R1⟩ := witnessR1_derivs hr
  rw [ncRadialKGResidual_apply, hd2_R1, hd2_prof, hE, ncFirstOrderSource_apply,
    correctedRadialSol_witness_eq]
  simp only [witnessR1, witnessProfile, witnessG, witnessG', witnessG'', Nat.cast_one,
    Int.cast_one]
  field_simp [hr.ne']; ring

private lemma witnessR1_wronskian_eq {r : ℝ} (hr : 0 < r) :
    correctedRadialSol 1 1 1 2 1 r * deriv witnessR1 r -
      deriv (correctedRadialSol 1 1 1 2 1) r * witnessR1 r =
      (8 / 5) * correctedNormConst 1 1 2 1 ^ 2 *
        ((128 / 25) * ((8 / 5) * r) + (32 / 25) * ((8 / 5) * r) ^ 2 +
          (32 / 75) * ((8 / 5) * r) ^ 3 + (8 / 125) * ((8 / 5) * r) ^ 4) *
        Real.exp (-((8 / 5) * r)) := by
  have hd_R0 : deriv (correctedRadialSol 1 1 1 2 1) r = (8 / 5) * correctedNormConst 1 1 2 1 *
      ((2 * ((8 / 5 : ℝ) * r) - 1 / 2 * ((8 / 5 : ℝ) * r) ^ 2) *
        Real.exp (-((8 / 5 : ℝ) * r) / 2)) := by
    rw [show correctedRadialSol 1 1 1 2 1 = fun t : ℝ ↦ correctedNormConst 1 1 2 1 *
        (((8 / 5 : ℝ) * t) ^ 2 * Real.exp (-((8 / 5 : ℝ) * t) / 2))
      from funext correctedRadialSol_witness_eq]
    have hl : HasDerivAt (fun t : ℝ ↦ (8 / 5) * t) (8 / 5) r := by
      simpa using (hasDerivAt_id' r).const_mul (8 / 5 : ℝ)
    exact ((((hl.fun_pow 2).fun_mul (hl.neg.div_const 2).exp).const_mul
      (correctedNormConst 1 1 2 1)).congr_deriv (by simp [pow_one]; ring)).deriv
  obtain ⟨_, hd1_prof, _⟩ := witnessProfile_derivs (by positivity : 0 < (8 / 5 : ℝ) * r)
  obtain ⟨_, hd1_R1, _⟩ := witnessR1_derivs hr
  have hexp : Real.exp (-((8 / 5) * r)) =
      Real.exp (-((8 / 5 : ℝ) * r) / 2) * Real.exp (-((8 / 5 : ℝ) * r) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [correctedRadialSol_witness_eq, hd_R0, hd1_R1, hd1_prof, hexp]
  simp only [witnessR1, witnessProfile, witnessG, witnessG']; ring

private lemma integrableOn_pow_mul_exp_neg_witness (k : ℕ) (c : ℝ) :
    IntegrableOn (fun r : ℝ ↦ c * r ^ k * Real.exp (-((8 / 5 : ℝ) * r))) (Set.Ioi 0) := by
  have hbase : IntegrableOn (fun r : ℝ ↦ r ^ (k : ℝ) * Real.exp (-(8 / 5 : ℝ) * r ^ (1 : ℝ)))
      (Set.Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : (-1 : ℝ) < k) (by positivity)
      (by positivity)
  refine IntegrableOn.congr_fun (hbase.const_mul c) (fun r _ ↦ ?_) measurableSet_Ioi
  rw [Real.rpow_natCast, Real.rpow_one, neg_mul]; ring

/-- Joint non-vacuity of all standing and Fredholm hypotheses at `(M, Z, α, n, ℓ, m, θ) =
(1, 1, 1, 2, 1, 1, 1)`. -/
theorem standing_hypotheses_nonvacuous :
    ∃ R1 : ℝ → ℝ,
      (∀ r > 0, ContDiffAt ℝ 2 R1 r) ∧
      IntegrableOn (fun r ↦ correctedRadialSol 1 1 1 2 1 r *
        ncRadialKGResidual 1 (correctedEnergy 1 (1 * 1) 2) 1 1 0 1 0 R1 r) (Set.Ioi 0) ∧
      Tendsto (fun r ↦ correctedRadialSol 1 1 1 2 1 r * deriv R1 r -
        deriv (correctedRadialSol 1 1 1 2 1) r * R1 r) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun r ↦ correctedRadialSol 1 1 1 2 1 r * deriv R1 r -
        deriv (correctedRadialSol 1 1 1 2 1) r * R1 r) atTop (𝓝 0) ∧
      (∀ r > 0, ncRadialKGResidual 1 (correctedEnergy 1 (1 * 1) 2) 1 1 0 1 1 R1 r =
        ncFirstOrderSource 1 (correctedEnergy 1 (1 * 1) 2) 1 1 1 1 (256 / 1875) r *
          correctedRadialSol 1 1 1 2 1 r) ∧
      trueDeltaE 1 1 1 1 2 1 1 = 256 / 1875 ∧
      trueDeltaE 1 1 1 1 2 1 1 ≠ 0 ∧
      ((Finset.Icc (-1 : ℤ) 1).image
        (fun m : ℤ ↦ correctedEnergy 1 (1 * 1) 2 + trueDeltaE 1 1 1 1 2 1 m)).card = 3 := by
  refine ⟨witnessR1, fun _ hr ↦ (witnessR1_derivs hr).1, ?_, ?_, ?_, fun _ hr ↦ witnessR1_ode hr,
    ?_, ?_, ?_⟩
  · let c := correctedNormConst 1 1 2 1
    have hsum : IntegrableOn (fun r : ℝ ↦
        (c ^ 2 * (8192 / 625)) * r ^ 0 * Real.exp (-((8 / 5 : ℝ) * r)) +
        (-(c ^ 2 * (32768 / 3125))) * r ^ 1 * Real.exp (-((8 / 5 : ℝ) * r)) +
        (-(c ^ 2 * (2097152 / 1171875))) * r ^ 3 * Real.exp (-((8 / 5 : ℝ) * r)) +
        (-(c ^ 2 * (2097152 / 1953125))) * r ^ 4 * Real.exp (-((8 / 5 : ℝ) * r)))
        (Set.Ioi 0) :=
      (((integrableOn_pow_mul_exp_neg_witness 0 _).add
        (integrableOn_pow_mul_exp_neg_witness 1 _)).add
        (integrableOn_pow_mul_exp_neg_witness 3 _)).add
        (integrableOn_pow_mul_exp_neg_witness 4 _)
    refine IntegrableOn.congr_fun hsum (fun r (hr : 0 < r) ↦ ?_) measurableSet_Ioi
    have hm0 : ncRadialKGResidual 1 (correctedEnergy 1 (1 * 1) 2) 1 1 0 1 0 witnessR1 r =
        ncRadialKGResidual 1 (correctedEnergy 1 (1 * 1) 2) 1 1 0 1 1 witnessR1 r := by
      simp only [ncRadialKGResidual_apply]; ring
    have hexp : Real.exp (-((8 / 5 : ℝ) * r)) =
        Real.exp (-((8 / 5 : ℝ) * r) / 2) * Real.exp (-((8 / 5 : ℝ) * r) / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hm0, witnessR1_ode hr, show correctedEnergy 1 (1 * 1) 2 = 3 / 5 by
        rw [correctedEnergy_apply]; norm_num,
      ncFirstOrderSource_apply, correctedRadialSol_witness_eq, hexp]
    simp only [Nat.cast_one, Int.cast_one]; dsimp only [c]; field_simp [hr.ne']; ring
  · let g : ℝ → ℝ := fun r ↦ (8 / 5) * correctedNormConst 1 1 2 1 ^ 2 *
        ((128 / 25) * ((8 / 5) * r) + (32 / 25) * ((8 / 5) * r) ^ 2 +
          (32 / 75) * ((8 / 5) * r) ^ 3 + (8 / 125) * ((8 / 5) * r) ^ 4) *
        Real.exp (-((8 / 5) * r))
    have hg0 : Tendsto g (𝓝 0) (𝓝 0) := by
      simpa [g] using ((by fun_prop : Continuous g).continuousAt (x := 0)).tendsto
    exact (hg0.mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ (witnessR1_wronskian_eq hr).symm)
  · let a := (8 / 5 : ℝ) * correctedNormConst 1 1 2 1 ^ 2
    let P : ℝ → ℝ := fun ρ ↦
      (a * (128 / 25)) * (ρ ^ 1 * Real.exp (-ρ)) + (a * (32 / 25)) * (ρ ^ 2 * Real.exp (-ρ)) +
      (a * (32 / 75)) * (ρ ^ 3 * Real.exp (-ρ)) + (a * (8 / 125)) * (ρ ^ 4 * Real.exp (-ρ))
    have hP : Tendsto P atTop (𝓝 0) := by
      simpa [P] using ((((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul _).add
        ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul _)).add
        ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).const_mul _)).add
        ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).const_mul _)
    refine (hP.comp (tendsto_const_nhds.pos_mul_atTop (by norm_num : (0 : ℝ) < 8 / 5)
      tendsto_id)).congr' (eventually_atTop.mpr ⟨1, fun r hr ↦ by
        dsimp [P]; rw [witnessR1_wronskian_eq (by linarith)]; ring⟩)
  · rw [trueDeltaE_apply, trueDeltaECoeff_apply]; norm_num
  · rw [trueDeltaE_apply, trueDeltaECoeff_apply]; norm_num
  · simpa using card_energy_levels_eq_two_mul_add_one (M := 1) (Z := 1) (α := 1) (θ := 1)
      (n := 2) (ℓ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ### 4. Public Disproof of `main.tex:215-218` (`paperDeltaE`) -/

/-- Compiled first-order non-commutative energy shift formula printed in `main.tex:215-218`. -/
noncomputable def paperDeltaE (M Zα θ : ℝ) (n ℓ : ℕ) (m : ℤ) : ℝ :=
  (m : ℝ) * θ / (4 * (2 * (ℓ : ℝ) + 1) * |paperEnergy M Zα n ℓ|) *
    ((3 * (n : ℝ) ^ 2 - (ℓ : ℝ) * ((ℓ : ℝ) + 1)) /
      ((n : ℝ) * (2 * (ℓ : ℝ) - 1) * (2 * (ℓ : ℝ) + 3)) -
     2 * ((n : ℝ) - (ℓ : ℝ)) ^ 2 * Zα /
      ((ℓ : ℝ) * ((ℓ : ℝ) + 1) * (((n : ℝ) - (ℓ : ℝ)) ^ 2 + (Zα / M) ^ 2)))

theorem paperDeltaE_def : paperDeltaE = fun (M Zα θ : ℝ) (n ℓ : ℕ) (m : ℤ) ↦
    (m : ℝ) * θ / (4 * (2 * (ℓ : ℝ) + 1) * |paperEnergy M Zα n ℓ|) *
      ((3 * (n : ℝ) ^ 2 - (ℓ : ℝ) * ((ℓ : ℝ) + 1)) /
        ((n : ℝ) * (2 * (ℓ : ℝ) - 1) * (2 * (ℓ : ℝ) + 3)) -
       2 * ((n : ℝ) - (ℓ : ℝ)) ^ 2 * Zα /
        ((ℓ : ℝ) * ((ℓ : ℝ) + 1) * (((n : ℝ) - (ℓ : ℝ)) ^ 2 + (Zα / M) ^ 2))) := by rfl

@[simp] theorem paperDeltaE_apply (M Zα θ : ℝ) (n ℓ : ℕ) (m : ℤ) :
    paperDeltaE M Zα θ n ℓ m = (m : ℝ) * θ / (4 * (2 * (ℓ : ℝ) + 1) * |paperEnergy M Zα n ℓ|) *
      ((3 * (n : ℝ) ^ 2 - (ℓ : ℝ) * ((ℓ : ℝ) + 1)) /
        ((n : ℝ) * (2 * (ℓ : ℝ) - 1) * (2 * (ℓ : ℝ) + 3)) -
       2 * ((n : ℝ) - (ℓ : ℝ)) ^ 2 * Zα /
        ((ℓ : ℝ) * ((ℓ : ℝ) + 1) * (((n : ℝ) - (ℓ : ℝ)) ^ 2 + (Zα / M) ^ 2))) := by rfl

/-- Witness showing `paperDeltaE` can vanish at a nonzero energy (`paperEnergy = -3 / 2 ≠ 0`)
for `(M, Z * α, θ, n, ℓ, m) = (5 / 2, 5 / 4, 1, 2, 1, 1)`. -/
theorem paperDeltaE_vanishes_at_witness :
    paperEnergy (5 / 2) (5 / 4) 2 1 ≠ 0 ∧ paperDeltaE (5 / 2) (5 / 4) 1 2 1 1 = 0 := by
  rw [paperDeltaE_apply, paperEnergy_apply]; constructor <;> norm_num

/-- Public disproof of `main.tex:215-218` (`paperDeltaE`) against the exact radial expectation. -/
theorem deltaE_NC_disproof :
    ¬ (∀ (M Z α θ : ℝ) (n ℓ : ℕ) (m : ℤ),
      0 < M → 0 < Z * α → 1 ≤ ℓ → ℓ + 1 ≤ n → paperEnergy M (Z * α) n ℓ ≠ 0 →
      let E0 := correctedEnergy M (Z * α) n
      let R0 := correctedRadialSol M Z α n ℓ
      paperDeltaE M (Z * α) θ n ℓ m =
        θ * ((m : ℝ) / (2 * M) *
          ((ℓ : ℝ) * ((ℓ : ℝ) + 1) * (∫ r in Set.Ioi (0 : ℝ), R0 r ^ 2 * (r ^ 4)⁻¹) -
            (E0 + M) * (Z * α) * (∫ r in Set.Ioi (0 : ℝ), R0 r ^ 2 * (r ^ 3)⁻¹)))) := by
  intro hall
  have hpe : paperEnergy 2 (1 * 1) 2 1 ≠ 0 := by rw [paperEnergy_apply]; norm_num
  have hw := hall 2 1 1 1 2 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hpe
  dsimp only at hw
  rw [trueDeltaECoeff_eq_expectation 1 (M := 2) (Z := 1) (α := 1) (n := 2) (ℓ := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    paperDeltaE_apply, paperEnergy_apply, trueDeltaECoeff_apply] at hw
  norm_num at hw

end Papers.arxiv_0911_4929
