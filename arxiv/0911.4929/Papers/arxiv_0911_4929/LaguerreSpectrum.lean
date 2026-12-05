module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Rezaei Akbarieh, Hossein Motavalli,
   "The Klein-Gordon Equation for the Coulomb Potential in Non-commutative Space",
   arXiv:0911.4929 (v1), https://arxiv.org/abs/0911.4929. Public domain dedication under CC
   Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Moments
public import Papers.arxiv_0911_4929.KleinGordonRadial
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unperturbed Laguerre Spectrum and Exact Coulomb Energy Levels

Formalizes the commutative (`θ = 0`) specialization of the dimensionless radial Klein-Gordon
equation, its Nikiforov-Uvarov formulation, the generalized Laguerre eigenfunctions, the exact
bound-state energy spectrum, and disproofs of the compiled Eq. (16) energy formula.

## Main declarations

- `Papers.«arxiv-0911.4929».unperturbedScaledResidual`, `nuSigma`, `nuTauTilde`, `nuSigmaTilde`,
  `nuResidual`, `correctedScaled_theta_zero`, `unperturbed_eq_nuResidual`, `nuPi`, `nuTau`,
  `nuLambda`, `nuLambdaQuant`, `nuPi_discriminant_eq`, `nuGauge_ode_reduction`,
  `nuLambda_eq_nuLambdaQuant_iff`: unperturbed ODE and Nikiforov-Uvarov gauge polynomial reduction
  (`Eqs. (11)-(16)`).
- `Papers.«arxiv-0911.4929».radialLaguerreProfile`, `paperRadialSol`,
  `radialLaguerreProfile_eq_laguerreFun`, `unperturbedScaledResidual_radialLaguerreProfile`,
  `paperRadialSol_solves_unperturbed_iff`: Laguerre eigenfunctions (`Eq. (14)`) and `ς = n`.
- `Papers.«arxiv-0911.4929».paperNormConst`, `paperEnergy`, `correctedEnergy`,
  `correctedNormConst`, `correctedRadialSol`, `abs_correctedEnergy_lt`,
  `sqrt_eff_correctedEnergy`, `correctedVarsigma_eq_nat_iff`, `correctedRadialSol_solves_ode`:
  repaired energy eigenvalues and radial solutions of the commutative Klein-Gordon equation.
- `Papers.«arxiv-0911.4929».eq16_unperturbed_energy_disproof`,
  `eq16_even_with_correctedVarsigma_disproof`: disproofs of the compiled Eq. (16) energy.

## Source correspondence

- `arXiv:0911.4929v1`, `main.tex` lines 158-195 (Eqs. (11)-(16)).

## Formalization notes

- In `main.tex:194` (compiled Eq. (16)), the printed energy `paperEnergy` replaces `n` by `n - ℓ`
  and reverses the sign of `((n ^ 2 - (Z * α) ^ 2) / (n ^ 2 + (Z * α) ^ 2))`, failing both with
  `paperVarsigma` (`eq16_unperturbed_energy_disproof`) and with `correctedVarsigma`
  (`eq16_even_with_correctedVarsigma_disproof`).

All proved results hold under standard Lean axioms.
-/

public section

namespace Papers.arxiv_0911_4929

open scoped Nat

/-! ### Unperturbed ODE and Nikiforov-Uvarov Equivalence -/

/-- Unperturbed (`θ = 0`) dimensionless radial Klein-Gordon ODE residual (`Eq. (11)`). -/
noncomputable def unperturbedScaledResidual (ς : ℝ) (ℓ : ℕ) (u : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  iteratedDeriv 2 u ρ + (-(ℓ : ℝ) * ((ℓ : ℝ) + 1) / ρ ^ 2 + ς / ρ - 1 / 4) * u ρ

theorem unperturbedScaledResidual_def : unperturbedScaledResidual =
    fun (ς : ℝ) (ℓ : ℕ) (u : ℝ → ℝ) (ρ : ℝ) ↦
      iteratedDeriv 2 u ρ + (-(ℓ : ℝ) * ((ℓ : ℝ) + 1) / ρ ^ 2 + ς / ρ - 1 / 4) * u ρ := by rfl

theorem unperturbedScaledResidual_apply (ς : ℝ) (ℓ : ℕ) (u : ℝ → ℝ) (ρ : ℝ) :
    unperturbedScaledResidual ς ℓ u ρ =
      iteratedDeriv 2 u ρ + (-(ℓ : ℝ) * ((ℓ : ℝ) + 1) / ρ ^ 2 + ς / ρ - 1 / 4) * u ρ := by rfl

/-- Nikiforov-Uvarov denominator function `σ(ρ) = 2ρ` (`Eq. (13)`). -/
def nuSigma (ρ : ℝ) : ℝ := 2 * ρ

theorem nuSigma_def : nuSigma = fun (ρ : ℝ) ↦ 2 * ρ := by rfl

@[simp] theorem nuSigma_apply (ρ : ℝ) : nuSigma ρ = 2 * ρ := by rfl

/-- Nikiforov-Uvarov first-order coefficient `τ̃(ρ) = 0` (`Eq. (13)`). -/
def nuTauTilde (_ : ℝ) : ℝ := 0

theorem nuTauTilde_def : nuTauTilde = fun _ : ℝ ↦ (0 : ℝ) := by rfl

@[simp] theorem nuTauTilde_apply (ρ : ℝ) : nuTauTilde ρ = 0 := by rfl

/-- Nikiforov-Uvarov potential polynomial `σ̃(ρ) = -4ℓ(ℓ + 1) - ρ² + 4ςρ` (`Eq. (13)`). -/
def nuSigmaTilde (ς : ℝ) (ℓ : ℕ) (ρ : ℝ) : ℝ :=
  -4 * (ℓ : ℝ) * ((ℓ : ℝ) + 1) - ρ ^ 2 + 4 * ς * ρ

theorem nuSigmaTilde_def : nuSigmaTilde =
    fun (ς : ℝ) (ℓ : ℕ) (ρ : ℝ) ↦ -4 * (ℓ : ℝ) * ((ℓ : ℝ) + 1) - ρ ^ 2 + 4 * ς * ρ := by rfl

@[simp] theorem nuSigmaTilde_apply (ς : ℝ) (ℓ : ℕ) (ρ : ℝ) :
    nuSigmaTilde ς ℓ ρ = -4 * (ℓ : ℝ) * ((ℓ : ℝ) + 1) - ρ ^ 2 + 4 * ς * ρ := by rfl

/-- Nikiforov-Uvarov generalized hypergeometric-type ODE residual (`Eq. (12)`). -/
noncomputable def nuResidual (ς : ℝ) (ℓ : ℕ) (u : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  iteratedDeriv 2 u ρ + (nuTauTilde ρ / nuSigma ρ) * deriv u ρ +
    (nuSigmaTilde ς ℓ ρ / (nuSigma ρ) ^ 2) * u ρ

theorem nuResidual_def : nuResidual = fun (ς : ℝ) (ℓ : ℕ) (u : ℝ → ℝ) (ρ : ℝ) ↦
    iteratedDeriv 2 u ρ + (nuTauTilde ρ / nuSigma ρ) * deriv u ρ +
      (nuSigmaTilde ς ℓ ρ / (nuSigma ρ) ^ 2) * u ρ := by rfl

theorem nuResidual_apply (ς : ℝ) (ℓ : ℕ) (u : ℝ → ℝ) (ρ : ℝ) :
    nuResidual ς ℓ u ρ = iteratedDeriv 2 u ρ + (nuTauTilde ρ / nuSigma ρ) * deriv u ρ +
      (nuSigmaTilde ς ℓ ρ / (nuSigma ρ) ^ 2) * u ρ := by rfl

/-- At `θ = 0`, `correctedScaledKGResidual` specializes to `unperturbedScaledResidual`. -/
theorem correctedScaled_theta_zero (M E Z α : ℝ) (ℓ : ℕ) (m : ℤ) (u : ℝ → ℝ) (ρ : ℝ) :
    correctedScaledKGResidual M E Z α 0 ℓ m u ρ =
      unperturbedScaledResidual (correctedVarsigma M E Z α) ℓ u ρ := by
  simp only [correctedScaledKGResidual_apply, unperturbedScaledResidual_apply]; ring

/-- For `ρ ≠ 0`, `unperturbedScaledResidual` equals the Nikiforov-Uvarov residual `nuResidual`.
-/
theorem unperturbed_eq_nuResidual (ς : ℝ) (ℓ : ℕ) (u : ℝ → ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    unperturbedScaledResidual ς ℓ u ρ = nuResidual ς ℓ u ρ := by
  simp only [unperturbedScaledResidual_apply, nuResidual_apply, nuTauTilde_apply, nuSigma_apply,
    nuSigmaTilde_apply]
  field_simp [hρ]; ring

/-- Nikiforov-Uvarov gauge polynomial `π(ρ) = 2(ℓ + 1) - ρ` (`main.tex:165-186`). -/
def nuPi (ℓ : ℕ) (ρ : ℝ) : ℝ := 2 * ((ℓ : ℝ) + 1) - ρ

theorem nuPi_def : nuPi = fun (ℓ : ℕ) (ρ : ℝ) ↦ 2 * ((ℓ : ℝ) + 1) - ρ := by rfl

@[simp] theorem nuPi_apply (ℓ : ℕ) (ρ : ℝ) : nuPi ℓ ρ = 2 * ((ℓ : ℝ) + 1) - ρ := by rfl

/-- Nikiforov-Uvarov transformed first-order polynomial `τ(ρ) = τ̃(ρ) + 2π(ρ)`. -/
def nuTau (ℓ : ℕ) (ρ : ℝ) : ℝ := nuTauTilde ρ + 2 * nuPi ℓ ρ

theorem nuTau_def : nuTau = fun (ℓ : ℕ) (ρ : ℝ) ↦ nuTauTilde ρ + 2 * nuPi ℓ ρ := by rfl

@[simp] theorem nuTau_apply (ℓ : ℕ) (ρ : ℝ) : nuTau ℓ ρ = nuTauTilde ρ + 2 * nuPi ℓ ρ := by rfl

/-- Nikiforov-Uvarov separation parameter `λ = k + π'(ρ) = 2(ς - ℓ - 1)`. -/
def nuLambda (ς : ℝ) (ℓ : ℕ) : ℝ := 2 * (ς - (ℓ : ℝ) - 1)

theorem nuLambda_def : nuLambda = fun (ς : ℝ) (ℓ : ℕ) ↦ 2 * (ς - (ℓ : ℝ) - 1) := by rfl

@[simp] theorem nuLambda_apply (ς : ℝ) (ℓ : ℕ) : nuLambda ς ℓ = 2 * (ς - (ℓ : ℝ) - 1) := by rfl

/-- Nikiforov-Uvarov quantized eigenvalue sequence `λ_m = -m τ' - m(m - 1) σ'' / 2 = 2m`. -/
def nuLambdaQuant (m : ℕ) : ℝ := 2 * (m : ℝ)

theorem nuLambdaQuant_def : nuLambdaQuant = fun (m : ℕ) ↦ 2 * (m : ℝ) := by rfl

@[simp] theorem nuLambdaQuant_apply (m : ℕ) : nuLambdaQuant m = 2 * (m : ℝ) := by rfl

/-- Nikiforov-Uvarov polynomial discriminant identity
`(π(ρ) - (σ' - τ̃)/2)² = ((σ' - τ̃)/2)² - σ̃(ρ) + k σ(ρ)` with `k = 2ς - (2ℓ + 1)`. -/
theorem nuPi_discriminant_eq (ς : ℝ) (ℓ : ℕ) (ρ : ℝ) :
    (nuPi ℓ ρ - 1) ^ 2 =
      1 - nuSigmaTilde ς ℓ ρ + (2 * ς - (2 * (ℓ : ℝ) + 1)) * nuSigma ρ := by
  simp only [nuPi_apply, nuSigmaTilde_apply, nuSigma_apply]; ring

private lemma hasDerivAt_nuGauge (ℓ : ℕ) (t : ℝ) :
    HasDerivAt (fun s ↦ s ^ (ℓ + 1) * Real.exp (-s / 2))
      ((((ℓ : ℝ) + 1) * t ^ ℓ - (1 / 2 : ℝ) * t ^ (ℓ + 1)) * Real.exp (-t / 2)) t := by
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ (ℓ + 1)) (((ℓ : ℝ) + 1) * t ^ ℓ) t := by
    simpa [Nat.cast_add, Nat.cast_one] using hasDerivAt_pow (ℓ + 1) t
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s / 2)) (Real.exp (-t / 2) * (-1 / 2)) t := by
    simpa [neg_div] using ((hasDerivAt_id t).neg.div_const 2).exp
  exact (hpow.mul hexp).congr_deriv (by ring)

private lemma deriv_deriv_nuGauge (ℓ : ℕ) (ρ : ℝ) :
    deriv (deriv (fun s ↦ s ^ (ℓ + 1) * Real.exp (-s / 2))) ρ =
      (((ℓ : ℝ) + 1) * ((ℓ : ℝ) * ρ ^ (ℓ - 1)) - ((ℓ : ℝ) + 1) * ρ ^ ℓ +
        (1 / 4 : ℝ) * ρ ^ (ℓ + 1)) * Real.exp (-ρ / 2) := by
  have hpow1 : HasDerivAt (fun s : ℝ ↦ s ^ (ℓ + 1)) (((ℓ : ℝ) + 1) * ρ ^ ℓ) ρ := by
    simpa [Nat.cast_add, Nat.cast_one] using hasDerivAt_pow (ℓ + 1) ρ
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s / 2)) (Real.exp (-ρ / 2) * (-1 / 2)) ρ := by
    simpa [neg_div] using ((hasDerivAt_id ρ).neg.div_const 2).exp
  have hg : HasDerivAt (fun t ↦ ((ℓ : ℝ) + 1) * t ^ ℓ - (1 / 2 : ℝ) * t ^ (ℓ + 1))
      (((ℓ : ℝ) + 1) * ((ℓ : ℝ) * ρ ^ (ℓ - 1)) -
        (1 / 2 : ℝ) * (((ℓ : ℝ) + 1) * ρ ^ ℓ)) ρ :=
    ((hasDerivAt_pow ℓ ρ).const_mul ((ℓ : ℝ) + 1)).sub (hpow1.const_mul (1 / 2 : ℝ))
  rw [show deriv (fun s ↦ s ^ (ℓ + 1) * Real.exp (-s / 2)) =
      fun t ↦ (((ℓ : ℝ) + 1) * t ^ ℓ - (1 / 2 : ℝ) * t ^ (ℓ + 1)) * Real.exp (-t / 2) from
    funext fun t ↦ (hasDerivAt_nuGauge ℓ t).deriv]
  exact ((hg.mul hexp).congr_deriv (by ring)).deriv

/-- Substituting `R^{(0)}(ρ) = ρ^{ℓ+1} e^{-ρ/2} y(ρ)` reduces the unperturbed ODE (`Eq. (11)`)
to the generalized Laguerre ODE `ρ y'' + (2ℓ + 2 - ρ) y' + (λ / 2) y = 0`. -/
theorem nuGauge_ode_reduction (ς : ℝ) (ℓ : ℕ) {y : ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hy : ContDiffAt ℝ 2 y ρ) :
    unperturbedScaledResidual ς ℓ (fun t ↦ t ^ (ℓ + 1) * Real.exp (-t / 2) * y t) ρ =
      ρ ^ ℓ * Real.exp (-ρ / 2) *
        (ρ * iteratedDeriv 2 y ρ + (2 * (ℓ : ℝ) + 2 - ρ) * deriv y ρ +
          (nuLambda ς ℓ / 2) * y ρ) := by
  let gauge : ℝ → ℝ := fun t ↦ t ^ (ℓ + 1) * Real.exp (-t / 2)
  have hgauge : ContDiff ℝ ⊤ gauge :=
    (contDiff_id.pow (ℓ + 1)).mul ((contDiff_id.neg).div_const 2).exp
  have hd1_eq : deriv (fun t ↦ gauge t * y t) =ᶠ[nhds ρ]
      fun t ↦ deriv gauge t * y t + gauge t * deriv y t :=
    ((hy.eventually (by decide)).mono fun t ht ↦ ht.differentiableAt (by decide)).mono
      fun t ht ↦ deriv_mul ((hgauge.differentiable (by decide)) t) ht
  have hg2 : DifferentiableAt ℝ (deriv gauge) ρ :=
    (hgauge.of_le (by decide)).differentiable_deriv_two ρ
  have hg0 : DifferentiableAt ℝ gauge ρ := (hgauge.differentiable (by decide)) ρ
  have hy1 : DifferentiableAt ℝ (deriv y) ρ :=
    (hy.derivWithin (m := 1) (by decide)).differentiableAt_one
  have hd_add : deriv (fun t ↦ deriv gauge t * y t + gauge t * deriv y t) ρ =
      deriv (deriv gauge) ρ * y ρ + deriv gauge ρ * deriv y ρ +
        (deriv gauge ρ * deriv y ρ + gauge ρ * deriv (deriv y) ρ) :=
    ((hg2.hasDerivAt.mul (hy.differentiableAt (by decide)).hasDerivAt).add
      (hg0.hasDerivAt.mul hy1.hasDerivAt)).deriv
  have hd2 : iteratedDeriv 2 (fun t ↦ gauge t * y t) ρ =
      deriv (deriv gauge) ρ * y ρ + deriv gauge ρ * deriv y ρ +
        (deriv gauge ρ * deriv y ρ + gauge ρ * iteratedDeriv 2 y ρ) := by
    rw [iteratedDeriv_succ', iteratedDeriv_one, hd1_eq.deriv_eq, hd_add]
    simp only [iteratedDeriv_succ', iteratedDeriv_zero]
  have hpow_sub : (ℓ : ℝ) * ρ ^ (ℓ - 1) = (ℓ : ℝ) * ρ ^ ℓ / ρ := by
    cases ℓ with
    | zero => simp
    | succ m =>
      simp only [Nat.add_one_sub_one, Nat.cast_add, Nat.cast_one]; field_simp [hρ.ne']; ring
  rw [unperturbedScaledResidual_apply, nuLambda_apply, hd2, (hasDerivAt_nuGauge ℓ ρ).deriv,
    deriv_deriv_nuGauge ℓ ρ, hpow_sub, pow_succ ρ ℓ]
  dsimp only [gauge]
  rw [pow_succ ρ ℓ]; field_simp [hρ.ne']; ring

/-- Nikiforov-Uvarov quantization condition `λ = λ_{n - ℓ - 1}` yields `ς = n` for `ℓ + 1 ≤ n`. -/
theorem nuLambda_eq_nuLambdaQuant_iff (ς : ℝ) {n ℓ : ℕ} (hnl : ℓ + 1 ≤ n) :
    nuLambda ς ℓ = nuLambdaQuant (n - ℓ - 1) ↔ ς = (n : ℝ) := by
  have hsub : ((n - ℓ - 1 : ℕ) : ℝ) = (n : ℝ) - (ℓ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  rw [nuLambda_apply, nuLambdaQuant_apply, hsub]
  constructor <;> intro h <;> linarith

/-! ### Laguerre Eigenfunctions and Exact Coupling Spectrum -/

/-- Unnormalized generalized Laguerre radial profile from `Eq. (14)` of `arXiv:0911.4929v1`. -/
noncomputable def radialLaguerreProfile (n ℓ : ℕ) (ρ : ℝ) : ℝ :=
  ρ ^ (ℓ + 1) * (((n - ℓ - 1)! : ℝ) / ((n + ℓ)! : ℝ)) * (((2 * ℓ + 1)! : ℝ)) *
    (Polynomial.genLaguerre ℝ (2 * (ℓ : ℝ) + 1) (n - ℓ - 1)).eval ρ * Real.exp (-ρ / 2)

theorem radialLaguerreProfile_def : radialLaguerreProfile = fun (n ℓ : ℕ) (ρ : ℝ) ↦
    ρ ^ (ℓ + 1) * (((n - ℓ - 1)! : ℝ) / ((n + ℓ)! : ℝ)) * (((2 * ℓ + 1)! : ℝ)) *
      (Polynomial.genLaguerre ℝ (2 * (ℓ : ℝ) + 1) (n - ℓ - 1)).eval ρ *
        Real.exp (-ρ / 2) := by rfl

theorem radialLaguerreProfile_apply (n ℓ : ℕ) (ρ : ℝ) :
    radialLaguerreProfile n ℓ ρ = ρ ^ (ℓ + 1) * (((n - ℓ - 1)! : ℝ) / ((n + ℓ)! : ℝ)) *
      (((2 * ℓ + 1)! : ℝ)) *
      (Polynomial.genLaguerre ℝ (2 * (ℓ : ℝ) + 1) (n - ℓ - 1)).eval ρ *
        Real.exp (-ρ / 2) := by rfl

/-- Paper's unperturbed radial wavefunction `R^{(0)}(ρ) = N * radialLaguerreProfile n ℓ ρ`
(`Eq. (14)`). -/
noncomputable def paperRadialSol (n ℓ : ℕ) (N ρ : ℝ) : ℝ := N * radialLaguerreProfile n ℓ ρ

theorem paperRadialSol_def :
    paperRadialSol = fun (n ℓ : ℕ) (N ρ : ℝ) ↦ N * radialLaguerreProfile n ℓ ρ := by rfl

@[simp] theorem paperRadialSol_apply (n ℓ : ℕ) (N ρ : ℝ) :
    paperRadialSol n ℓ N ρ = N * radialLaguerreProfile n ℓ ρ := by rfl

/-- Relation between `radialLaguerreProfile` and `Real.laguerreFun` for `ℓ + 1 ≤ n` and
`0 < ρ`. -/
theorem radialLaguerreProfile_eq_laguerreFun {n ℓ : ℕ} (hnl : ℓ + 1 ≤ n) {ρ : ℝ} (hρ : 0 < ρ) :
    radialLaguerreProfile n ℓ ρ =
      ((2 * ℓ + 1)! : ℝ) * Real.sqrt (((n - ℓ - 1)! : ℝ) / ((n + ℓ)! : ℝ)) * Real.sqrt ρ *
        Real.laguerreFun (2 * (ℓ : ℝ) + 1) (n - ℓ - 1) ρ := by
  have hgam : Real.Gamma (((n - ℓ - 1 : ℕ) : ℝ) + (2 * (ℓ : ℝ) + 1) + 1) =
      ((n + ℓ)! : ℝ) := by
    have hsub : ((n - ℓ - 1 : ℕ) : ℝ) = (n : ℝ) - (ℓ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    have hnat : ((n - ℓ - 1 : ℕ) : ℝ) + (2 * (ℓ : ℝ) + 1) + 1 = ((n + ℓ : ℕ) : ℝ) + 1 := by
      push_cast; linarith
    rw [hnat, Real.Gamma_nat_eq_factorial]
  rw [radialLaguerreProfile_apply, Real.laguerreFun_def, Polynomial.unitLaguerrePoly_def,
    Polynomial.eval_mul, Polynomial.eval_C, hgam]
  have hsq : Real.sqrt (((n - ℓ - 1)! : ℝ) / ((n + ℓ)! : ℝ)) ^ 2 =
      ((n - ℓ - 1)! : ℝ) / ((n + ℓ)! : ℝ) := Real.sq_sqrt (by positivity)
  have hpow : Real.sqrt ρ * ρ ^ ((2 * (ℓ : ℝ) + 1) / 2) = ρ ^ (ℓ + 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hρ,
      show (1 / 2 : ℝ) + (2 * (ℓ : ℝ) + 1) / 2 = ((ℓ + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  calc ρ ^ (ℓ + 1) * (((n - ℓ - 1)! : ℝ) / ((n + ℓ)! : ℝ)) * ((2 * ℓ + 1)! : ℝ) *
        (Polynomial.genLaguerre ℝ (2 * (ℓ : ℝ) + 1) (n - ℓ - 1)).eval ρ * Real.exp (-ρ / 2)
      = ((2 * ℓ + 1)! : ℝ) * (Real.sqrt (((n - ℓ - 1)! : ℝ) / ((n + ℓ)! : ℝ)) ^ 2) *
          (Real.sqrt ρ * ρ ^ ((2 * (ℓ : ℝ) + 1) / 2)) *
          (Polynomial.genLaguerre ℝ (2 * (ℓ : ℝ) + 1) (n - ℓ - 1)).eval ρ *
          Real.exp (-ρ / 2) := by rw [hsq, hpow]; ring
    _ = _ := by ring

/-- `radialLaguerreProfile n ℓ` is `C²` on all of `ℝ`. -/
theorem contDiff_radialLaguerreProfile (n ℓ : ℕ) :
    ContDiff ℝ 2 (radialLaguerreProfile n ℓ) := by
  let P := Polynomial.genLaguerre ℝ (2 * (ℓ : ℝ) + 1) (n - ℓ - 1)
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun ρ : ℝ ↦
      ρ ^ (ℓ + 1) * (((n - ℓ - 1)! : ℝ) / ((n + ℓ)! : ℝ)) * (((2 * ℓ + 1)! : ℝ))) :=
    ((contDiff_id.pow (ℓ + 1)).mul contDiff_const).mul contDiff_const
  have h2 : ContDiff ℝ (⊤ : ℕ∞)
      (fun ρ : ℝ ↦ (Polynomial.genLaguerre ℝ (2 * (ℓ : ℝ) + 1) (n - ℓ - 1)).eval ρ) := by
    rw [show (fun x : ℝ ↦ (Polynomial.genLaguerre ℝ (2 * (ℓ : ℝ) + 1) (n - ℓ - 1)).eval x) =
        fun x ↦ ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * x ^ i
        from funext fun x ↦ P.eval_eq_sum_range x]
    exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow i)
  have htop : ContDiff ℝ (⊤ : ℕ∞) (radialLaguerreProfile n ℓ) := by
    rw [radialLaguerreProfile_def]
    exact (h1.mul h2).mul ((contDiff_id.neg).div_const 2).exp
  exact htop.of_le (by decide)

private lemma hasDerivAt_radialLaguerreProfile (n ℓ : ℕ) (x : ℝ) :
    let P := Polynomial.genLaguerre ℝ (2 * (ℓ : ℝ) + 1) (n - ℓ - 1)
    let c : ℝ := (((n - ℓ - 1)! : ℝ) / ((n + ℓ)! : ℝ)) * (((2 * ℓ + 1)! : ℝ))
    HasDerivAt (radialLaguerreProfile n ℓ)
      (c * ((((ℓ : ℝ) + 1) * x ^ ℓ * P.eval x + x ^ (ℓ + 1) * P.derivative.eval x -
        (1 / 2 : ℝ) * x ^ (ℓ + 1) * P.eval x) * Real.exp (-x / 2))) x := by
  intro P c
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (ℓ + 1)) (((ℓ : ℝ) + 1) * x ^ ℓ) x := by
    simpa [Nat.cast_add, Nat.cast_one] using hasDerivAt_pow (ℓ + 1) x
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t / 2)) (Real.exp (-x / 2) * (-1 / 2)) x := by
    simpa [neg_div] using ((hasDerivAt_id x).neg.div_const 2).exp
  rw [show radialLaguerreProfile n ℓ = fun t ↦ c * (t ^ (ℓ + 1) * P.eval t * Real.exp (-t / 2))
    from funext fun t ↦ by simp only [radialLaguerreProfile_apply, c, P]; ring]
  exact (((hpow.mul (P.hasDerivAt x)).mul hexp).const_mul c).congr_deriv
    (by simp only [Pi.mul_apply]; ring)

/-- Action of `unperturbedScaledResidual ς ℓ` on `radialLaguerreProfile n ℓ` for `ℓ + 1 ≤ n`
and `0 < ρ`. -/
theorem unperturbedScaledResidual_radialLaguerreProfile {n ℓ : ℕ} (hnl : ℓ + 1 ≤ n)
    (ς : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    unperturbedScaledResidual ς ℓ (radialLaguerreProfile n ℓ) ρ =
      ((ς - (n : ℝ)) / ρ) * radialLaguerreProfile n ℓ ρ := by
  let P := Polynomial.genLaguerre ℝ (2 * (ℓ : ℝ) + 1) (n - ℓ - 1)
  let c : ℝ := (((n - ℓ - 1)! : ℝ) / ((n + ℓ)! : ℝ)) * (((2 * ℓ + 1)! : ℝ))
  let g : ℝ → ℝ := fun t ↦ ((ℓ : ℝ) + 1) * t ^ ℓ * P.eval t +
    t ^ (ℓ + 1) * P.derivative.eval t - (1 / 2 : ℝ) * t ^ (ℓ + 1) * P.eval t
  have hd1 : deriv (radialLaguerreProfile n ℓ) = fun t ↦ c * (g t * Real.exp (-t / 2)) :=
    funext fun t ↦ (hasDerivAt_radialLaguerreProfile n ℓ t).deriv
  have hpow1 : HasDerivAt (fun t : ℝ ↦ t ^ (ℓ + 1)) (((ℓ : ℝ) + 1) * ρ ^ ℓ) ρ := by
    simpa [Nat.cast_add, Nat.cast_one] using hasDerivAt_pow (ℓ + 1) ρ
  have hg : HasDerivAt g
      ((((ℓ : ℝ) + 1) * ((ℓ : ℝ) * ρ ^ (ℓ - 1)) * P.eval ρ +
          ((ℓ : ℝ) + 1) * ρ ^ ℓ * P.derivative.eval ρ) +
        (((ℓ : ℝ) + 1) * ρ ^ ℓ * P.derivative.eval ρ +
          ρ ^ (ℓ + 1) * P.derivative.derivative.eval ρ) -
        ((1 / 2 : ℝ) * (((ℓ : ℝ) + 1) * ρ ^ ℓ) * P.eval ρ +
          (1 / 2 : ℝ) * ρ ^ (ℓ + 1) * P.derivative.eval ρ)) ρ :=
    (((hasDerivAt_pow ℓ ρ).const_mul ((ℓ : ℝ) + 1)).mul (P.hasDerivAt ρ)).add
      (hpow1.mul (P.derivative.hasDerivAt ρ)) |>.sub
      ((hpow1.const_mul (1 / 2 : ℝ)).mul (P.hasDerivAt ρ))
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t / 2)) (Real.exp (-ρ / 2) * (-1 / 2)) ρ := by
    simpa [neg_div] using ((hasDerivAt_id ρ).neg.div_const 2).exp
  have hd2 : iteratedDeriv 2 (radialLaguerreProfile n ℓ) ρ =
      c * (((((ℓ : ℝ) + 1) * ((ℓ : ℝ) * ρ ^ (ℓ - 1)) * P.eval ρ +
          ((ℓ : ℝ) + 1) * ρ ^ ℓ * P.derivative.eval ρ) +
        (((ℓ : ℝ) + 1) * ρ ^ ℓ * P.derivative.eval ρ +
          ρ ^ (ℓ + 1) * P.derivative.derivative.eval ρ) -
        ((1 / 2 : ℝ) * (((ℓ : ℝ) + 1) * ρ ^ ℓ) * P.eval ρ +
          (1 / 2 : ℝ) * ρ ^ (ℓ + 1) * P.derivative.eval ρ)) * Real.exp (-ρ / 2) +
        g ρ * (Real.exp (-ρ / 2) * (-1 / 2))) := by
    rw [iteratedDeriv_succ', iteratedDeriv_one, hd1]
    simpa only [Pi.mul_apply] using ((hg.mul hexp).const_mul c).deriv
  have hode := congrArg (Polynomial.eval ρ)
    (Polynomial.genLaguerre_ode ℝ (2 * (ℓ : ℝ) + 1) (n - ℓ - 1))
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_zero] at hode
  have hsub : ((n - ℓ - 1 : ℕ) : ℝ) = (n : ℝ) - (ℓ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hpow_sub : (ℓ : ℝ) * ρ ^ (ℓ - 1) = (ℓ : ℝ) * ρ ^ ℓ / ρ := by
    cases ℓ with
    | zero => simp
    | succ m =>
      simp only [Nat.add_one_sub_one, Nat.cast_add, Nat.cast_one]; field_simp [hρ.ne']; ring
  have hpow_succ : ρ ^ (ℓ + 1) = ρ ^ ℓ * ρ := by ring
  have hprof : radialLaguerreProfile n ℓ ρ =
      c * (ρ ^ (ℓ + 1) * P.eval ρ * Real.exp (-ρ / 2)) := by
    simp only [radialLaguerreProfile_apply, c, P]; ring
  have halg : unperturbedScaledResidual ς ℓ (radialLaguerreProfile n ℓ) ρ =
      c * ρ ^ ℓ * Real.exp (-ρ / 2) *
        (ρ * P.derivative.derivative.eval ρ + (2 * (ℓ : ℝ) + 2 - ρ) * P.derivative.eval ρ +
          (-(ℓ : ℝ) - 1 + ς) * P.eval ρ) := by
    rw [unperturbedScaledResidual_apply, hd2, hprof]
    dsimp [g]; rw [hpow_sub, hpow_succ]; field_simp [hρ.ne']; ring
  have hode' : ρ * P.derivative.derivative.eval ρ +
      (2 * (ℓ : ℝ) + 2 - ρ) * P.derivative.eval ρ = -((n : ℝ) - (ℓ : ℝ) - 1) * P.eval ρ := by
    rw [← hsub]; linear_combination hode
  rw [halg, hode', hprof, hpow_succ]; field_simp [hρ.ne']; ring

/-- Every `radialLaguerreProfile n ℓ` is nonzero at some `ρ > 0`. -/
theorem exists_pos_radialLaguerreProfile_ne_zero (n ℓ : ℕ) :
    ∃ ρ > 0, radialLaguerreProfile n ℓ ρ ≠ 0 := by
  let P := Polynomial.genLaguerre ℝ (2 * (ℓ : ℝ) + 1) (n - ℓ - 1)
  have hP_ne : P ≠ 0 := Polynomial.genLaguerre_ne_zero ℝ (2 * (ℓ : ℝ) + 1) (n - ℓ - 1)
  obtain ⟨ρ, hρ_pos, hρ_not⟩ :=
    (Set.Ioi_infinite (0 : ℝ)).exists_notMem_finset P.roots.toFinset
  have hρ_eval : P.eval ρ ≠ 0 := fun h0 ↦
    hρ_not (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr h0))
  refine ⟨ρ, Set.mem_Ioi.mp hρ_pos, ?_⟩
  rw [radialLaguerreProfile_apply]
  have hpow : ρ ^ (ℓ + 1) ≠ 0 := pow_ne_zero _ (Set.mem_Ioi.mp hρ_pos).ne'
  have hf1 : ((n - ℓ - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : ((n + ℓ)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf3 : ((2 * ℓ + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hpow (div_ne_zero hf1 hf2))
    hf3) hρ_eval) (Real.exp_ne_zero _)

private lemma unperturbedScaledResidual_paperRadialSol (ς : ℝ) (n ℓ : ℕ) (N ρ : ℝ) :
    unperturbedScaledResidual ς ℓ (paperRadialSol n ℓ N) ρ =
      N * unperturbedScaledResidual ς ℓ (radialLaguerreProfile n ℓ) ρ := by
  have hcd := contDiff_radialLaguerreProfile n ℓ
  have hd1 : deriv (paperRadialSol n ℓ N) = fun x ↦ N * deriv (radialLaguerreProfile n ℓ) x :=
    funext fun x ↦ deriv_const_mul N ((hcd.differentiable (by decide)) x)
  have hd2 : iteratedDeriv 2 (paperRadialSol n ℓ N) ρ =
      N * iteratedDeriv 2 (radialLaguerreProfile n ℓ) ρ := by
    rw [iteratedDeriv_succ', iteratedDeriv_one, hd1,
      deriv_const_mul N (hcd.differentiable_deriv_two ρ), ← iteratedDeriv_one,
      ← iteratedDeriv_succ']
  rw [unperturbedScaledResidual_apply, hd2, paperRadialSol_apply, unperturbedScaledResidual_apply]
  ring

/-- For `ℓ + 1 ≤ n` and `N ≠ 0`, `paperRadialSol n ℓ N` solves the unperturbed ODE on `(0, ∞)`
if and only if `ς = n`. -/
theorem paperRadialSol_solves_unperturbed_iff {n ℓ : ℕ} (hnl : ℓ + 1 ≤ n) {N : ℝ}
    (hN : N ≠ 0) (ς : ℝ) :
    (∀ ρ > 0, unperturbedScaledResidual ς ℓ (paperRadialSol n ℓ N) ρ = 0) ↔ ς = (n : ℝ) := by
  constructor
  · intro h
    obtain ⟨ρ, hρ, hprof⟩ := exists_pos_radialLaguerreProfile_ne_zero n ℓ
    have h0 := h ρ hρ
    rw [unperturbedScaledResidual_paperRadialSol,
      unperturbedScaledResidual_radialLaguerreProfile hnl ς hρ] at h0
    have hfac : (ς - (n : ℝ)) / ρ = 0 := by
      rcases mul_eq_zero.mp h0 with hN0 | hrest
      · exact absurd hN0 hN
      · exact (mul_eq_zero.mp hrest).resolve_right hprof
    linarith [(div_eq_zero_iff.mp hfac).resolve_right hρ.ne']
  · intro hς ρ hρ
    rw [unperturbedScaledResidual_paperRadialSol,
      unperturbedScaledResidual_radialLaguerreProfile hnl ς hρ, hς, sub_self, zero_div, zero_mul,
      mul_zero]

/-! ### Paper vs. Corrected Energy Spectrum and Radial Solutions -/

/-- Normalization constant printed in `Eq. (15)` of `arXiv:0911.4929v1`. -/
noncomputable def paperNormConst (n ℓ : ℕ) (E0 : ℝ) : ℝ :=
  Real.sqrt (((n + ℓ)! : ℝ) / (2 * |E0| * (n : ℝ) * ((n - ℓ - 1)! : ℝ))) / (((2 * ℓ + 1)! : ℝ))

theorem paperNormConst_def : paperNormConst = fun (n ℓ : ℕ) (E0 : ℝ) ↦
    Real.sqrt (((n + ℓ)! : ℝ) / (2 * |E0| * (n : ℝ) * ((n - ℓ - 1)! : ℝ))) /
      (((2 * ℓ + 1)! : ℝ)) := by rfl

theorem paperNormConst_apply (n ℓ : ℕ) (E0 : ℝ) : paperNormConst n ℓ E0 =
    Real.sqrt (((n + ℓ)! : ℝ) / (2 * |E0| * (n : ℝ) * ((n - ℓ - 1)! : ℝ))) /
      (((2 * ℓ + 1)! : ℝ)) := by rfl

/-- Energy formula printed in `Eq. (16)` of `arXiv:0911.4929v1`. -/
noncomputable def paperEnergy (M Zα : ℝ) (n ℓ : ℕ) : ℝ :=
  ((Zα ^ 2 - ((n : ℝ) - (ℓ : ℝ)) ^ 2 * M ^ 2) /
    (Zα ^ 2 + ((n : ℝ) - (ℓ : ℝ)) ^ 2 * M ^ 2)) * M

theorem paperEnergy_def : paperEnergy = fun (M Zα : ℝ) (n ℓ : ℕ) ↦
    ((Zα ^ 2 - ((n : ℝ) - (ℓ : ℝ)) ^ 2 * M ^ 2) /
      (Zα ^ 2 + ((n : ℝ) - (ℓ : ℝ)) ^ 2 * M ^ 2)) * M := by rfl

theorem paperEnergy_apply (M Zα : ℝ) (n ℓ : ℕ) : paperEnergy M Zα n ℓ =
    ((Zα ^ 2 - ((n : ℝ) - (ℓ : ℝ)) ^ 2 * M ^ 2) /
      (Zα ^ 2 + ((n : ℝ) - (ℓ : ℝ)) ^ 2 * M ^ 2)) * M := by rfl

/-- Exact relativistic Coulomb energy eigenvalue `E_n = M * (n² - (Zα)²) / (n² + (Zα)²)`. -/
noncomputable def correctedEnergy (M Zα : ℝ) (n : ℕ) : ℝ :=
  M * (((n : ℝ) ^ 2 - Zα ^ 2) / ((n : ℝ) ^ 2 + Zα ^ 2))

theorem correctedEnergy_def : correctedEnergy = fun (M Zα : ℝ) (n : ℕ) ↦
    M * (((n : ℝ) ^ 2 - Zα ^ 2) / ((n : ℝ) ^ 2 + Zα ^ 2)) := by rfl

theorem correctedEnergy_apply (M Zα : ℝ) (n : ℕ) :
    correctedEnergy M Zα n = M * (((n : ℝ) ^ 2 - Zα ^ 2) / ((n : ℝ) ^ 2 + Zα ^ 2)) := by rfl

/-- Corrected `L²(0, ∞)` normalization constant for the radial wavefunction `R^{(0)}(r)`. -/
noncomputable def correctedNormConst (M Zα : ℝ) (n ℓ : ℕ) : ℝ :=
  Real.sqrt (Real.sqrt (M ^ 2 - correctedEnergy M Zα n ^ 2) * ((n + ℓ)! : ℝ) /
    ((n : ℝ) * ((n - ℓ - 1)! : ℝ))) / (((2 * ℓ + 1)! : ℝ))

theorem correctedNormConst_def : correctedNormConst = fun (M Zα : ℝ) (n ℓ : ℕ) ↦
    Real.sqrt (Real.sqrt (M ^ 2 - correctedEnergy M Zα n ^ 2) * ((n + ℓ)! : ℝ) /
      ((n : ℝ) * ((n - ℓ - 1)! : ℝ))) / (((2 * ℓ + 1)! : ℝ)) := by rfl

theorem correctedNormConst_apply (M Zα : ℝ) (n ℓ : ℕ) : correctedNormConst M Zα n ℓ =
    Real.sqrt (Real.sqrt (M ^ 2 - correctedEnergy M Zα n ^ 2) * ((n + ℓ)! : ℝ) /
      ((n : ℝ) * ((n - ℓ - 1)! : ℝ))) / (((2 * ℓ + 1)! : ℝ)) := by rfl

/-- Exact unperturbed (`θ = 0`) normalized radial solution as a function of `r`. -/
noncomputable def correctedRadialSol (M Z α : ℝ) (n ℓ : ℕ) (r : ℝ) : ℝ :=
  paperRadialSol n ℓ (correctedNormConst M (Z * α) n ℓ)
    (2 * r * Real.sqrt (M ^ 2 - correctedEnergy M (Z * α) n ^ 2))

theorem correctedRadialSol_def : correctedRadialSol = fun (M Z α : ℝ) (n ℓ : ℕ) (r : ℝ) ↦
    paperRadialSol n ℓ (correctedNormConst M (Z * α) n ℓ)
      (2 * r * Real.sqrt (M ^ 2 - correctedEnergy M (Z * α) n ^ 2)) := by rfl

theorem correctedRadialSol_apply (M Z α : ℝ) (n ℓ : ℕ) (r : ℝ) :
    correctedRadialSol M Z α n ℓ r = paperRadialSol n ℓ (correctedNormConst M (Z * α) n ℓ)
      (2 * r * Real.sqrt (M ^ 2 - correctedEnergy M (Z * α) n ^ 2)) := by rfl

/-- Bound-state condition `|correctedEnergy M Zα n| < M` for `0 < M`, `0 < Zα`, `1 ≤ n`. -/
theorem abs_correctedEnergy_lt {M Zα : ℝ} {n : ℕ} (hM : 0 < M) (hZα : 0 < Zα) (hn : 1 ≤ n) :
    |correctedEnergy M Zα n| < M := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hden : 0 < (n : ℝ) ^ 2 + Zα ^ 2 := by positivity
  rw [correctedEnergy_apply, abs_lt]
  have h1 : -1 < ((n : ℝ) ^ 2 - Zα ^ 2) / ((n : ℝ) ^ 2 + Zα ^ 2) := by
    rw [lt_div_iff₀ hden]; nlinarith
  have h2 : ((n : ℝ) ^ 2 - Zα ^ 2) / ((n : ℝ) ^ 2 + Zα ^ 2) < 1 := by
    rw [div_lt_iff₀ hden]; nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

/-- Exact closed form for `√(M² - E_n²)` at `E_n = correctedEnergy M Zα n`. -/
theorem sqrt_eff_correctedEnergy {M Zα : ℝ} {n : ℕ} (hM : 0 < M) (hZα : 0 < Zα) (hn : 1 ≤ n) :
    Real.sqrt (M ^ 2 - correctedEnergy M Zα n ^ 2) =
      2 * M * (n : ℝ) * Zα / ((n : ℝ) ^ 2 + Zα ^ 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hden : (n : ℝ) ^ 2 + Zα ^ 2 ≠ 0 := by positivity
  have hid : M ^ 2 - correctedEnergy M Zα n ^ 2 =
      (2 * M * (n : ℝ) * Zα / ((n : ℝ) ^ 2 + Zα ^ 2)) ^ 2 := by
    rw [correctedEnergy_apply]; field_simp [hden]; ring
  rw [hid, Real.sqrt_sq (by positivity)]

/-- Quantization equivalence `correctedVarsigma M E Z α = n ↔ E = correctedEnergy M (Z * α) n`
in the bound-state regime `|E| < M`. -/
theorem correctedVarsigma_eq_nat_iff {M E Z α : ℝ} {n : ℕ} (hZα : 0 < Z * α)
    (hn : 1 ≤ n) (hE : |E| < M) :
    correctedVarsigma M E Z α = (n : ℝ) ↔ E = correctedEnergy M (Z * α) n := by
  obtain ⟨hE1, hE2⟩ := abs_lt.mp hE
  have hME_sub : 0 < M - E := by linarith
  have hME_add : 0 < M + E := by linarith
  have harg : 1 + 2 * E / (M - E) = (M + E) / (M - E) := by field_simp [hME_sub.ne']; ring
  have hden : (n : ℝ) ^ 2 + (Z * α) ^ 2 ≠ 0 := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  rw [correctedVarsigma_apply, harg, mul_comm (Z * α), ← eq_div_iff hZα.ne',
    Real.sqrt_eq_iff_eq_sq (div_nonneg hME_add.le hME_sub.le)
      (div_nonneg (Nat.cast_nonneg n) hZα.le),
    div_pow, div_eq_div_iff hME_sub.ne' (pow_ne_zero 2 hZα.ne'), correctedEnergy_apply]
  exact ⟨fun h ↦ mul_right_cancel₀ hden (by field_simp [hden]; linear_combination h),
    fun h ↦ by rw [h]; field_simp [hden]; ring⟩

/-- The corrected radial wavefunction `correctedRadialSol` solves the commutative (`θ = 0`)
radial Klein-Gordon equation `ncRadialKGResidual` for all `r > 0`. -/
theorem correctedRadialSol_solves_ode {M Z α : ℝ} {n ℓ : ℕ} (hM : 0 < M) (hZα : 0 < Z * α)
    (hnl : ℓ + 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    ncRadialKGResidual M (correctedEnergy M (Z * α) n) Z α 0 ℓ 0
      (correctedRadialSol M Z α n ℓ) r = 0 := by
  have hn : 1 ≤ n := by omega
  let E := correctedEnergy M (Z * α) n
  have hE : |E| < M := abs_correctedEnergy_lt hM hZα hn
  have hs_pos : 0 < Real.sqrt (M ^ 2 - E ^ 2) := by
    obtain ⟨_, _⟩ := abs_lt.mp hE; exact Real.sqrt_pos.mpr (by nlinarith)
  have hprof_cd : ContDiff ℝ 2 (paperRadialSol n ℓ (correctedNormConst M (Z * α) n ℓ)) := by
    simpa only [paperRadialSol_def] using
      (contDiff_const.mul (contDiff_radialLaguerreProfile n ℓ))
  have hR_cd : ContDiff ℝ 2 (correctedRadialSol M Z α n ℓ) :=
    hprof_cd.comp ((contDiff_const.mul contDiff_id).mul contDiff_const)
  rw [corrected_eq10_rescaling_eq_zero_iff hE hr hR_cd.contDiffAt]
  have hfun :
      (fun ρ ↦ correctedRadialSol M Z α n ℓ (ρ / (2 * Real.sqrt (M ^ 2 - E ^ 2)))) =
        paperRadialSol n ℓ (correctedNormConst M (Z * α) n ℓ) := by
    ext ρ; simp only [correctedRadialSol_apply]; dsimp only [E] at hs_pos ⊢
    congr 1; field_simp [hs_pos.ne']
  rw [hfun, correctedScaled_theta_zero, (correctedVarsigma_eq_nat_iff hZα hn hE).mpr rfl,
    unperturbedScaledResidual_paperRadialSol,
    unperturbedScaledResidual_radialLaguerreProfile hnl (n : ℝ) (by positivity),
    sub_self, zero_div, zero_mul, mul_zero]

/-! ### Disproofs of Compiled Eq. (16) Energy Formula -/

private lemma eq16_witness_disproof {ς : ℝ} (hς_eq : ς = 1 / 4)
    (h : ∀ ρ > 0, unperturbedScaledResidual ς 1
      (paperRadialSol 2 1 (paperNormConst 2 1 (paperEnergy 1 ((1 / 2 : ℝ) * 1) 2 1))) ρ = 0) :
    False := by
  have hN : paperNormConst 2 1 (paperEnergy 1 ((1 / 2 : ℝ) * 1) 2 1) ≠ 0 := by
    have hE : paperEnergy 1 ((1 / 2 : ℝ) * 1) 2 1 = -3 / 5 := by rw [paperEnergy_apply]; norm_num
    rw [paperNormConst_apply, hE]; norm_num [Nat.factorial]
  have hsol := (paperRadialSol_solves_unperturbed_iff (n := 2) (ℓ := 1) (by norm_num) hN ς).mp h
  rw [hς_eq] at hsol; norm_num at hsol

private lemma witness_sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Disproof of the compiled Eq. (16) energy formula with the paper's `paperVarsigma`. -/
theorem eq16_unperturbed_energy_disproof :
    ¬ (∀ (M Z α : ℝ) (n ℓ : ℕ), 0 < M → 0 < Z * α → ℓ + 1 ≤ n →
      let E0 := paperEnergy M (Z * α) n ℓ
      E0 ≠ 0 → |E0| < M ∧
        (∀ ρ > 0, unperturbedScaledResidual (paperVarsigma M E0 Z α) ℓ
          (paperRadialSol n ℓ (paperNormConst n ℓ E0)) ρ = 0)) := by
  intro hall
  have hE : paperEnergy 1 ((1 / 2 : ℝ) * 1) 2 1 = -3 / 5 := by rw [paperEnergy_apply]; norm_num
  have hE_ne : paperEnergy 1 ((1 / 2 : ℝ) * 1) 2 1 ≠ 0 := by rw [hE]; norm_num
  have hw := hall 1 (1 / 2) 1 2 1 (by norm_num) (by norm_num) (by norm_num) hE_ne
  refine eq16_witness_disproof ?_ hw.2
  rw [hE, paperVarsigma_apply]; norm_num [witness_sqrt_four]

/-- Disproof of the compiled Eq. (16) energy formula even after repairing `ς` to
`correctedVarsigma`. -/
theorem eq16_even_with_correctedVarsigma_disproof :
    ¬ (∀ (M Z α : ℝ) (n ℓ : ℕ), 0 < M → 0 < Z * α → ℓ + 1 ≤ n →
      let E0 := paperEnergy M (Z * α) n ℓ
      E0 ≠ 0 → |E0| < M ∧
        (∀ ρ > 0, unperturbedScaledResidual (correctedVarsigma M E0 Z α) ℓ
          (paperRadialSol n ℓ (paperNormConst n ℓ E0)) ρ = 0)) := by
  intro hall
  have hE : paperEnergy 1 ((1 / 2 : ℝ) * 1) 2 1 = -3 / 5 := by rw [paperEnergy_apply]; norm_num
  have hE_ne : paperEnergy 1 ((1 / 2 : ℝ) * 1) 2 1 ≠ 0 := by rw [hE]; norm_num
  have hw := hall 1 (1 / 2) 1 2 1 (by norm_num) (by norm_num) (by norm_num) hE_ne
  refine eq16_witness_disproof ?_ hw.2
  rw [hE, correctedVarsigma_apply]; norm_num [witness_sqrt_four]

end Papers.arxiv_0911_4929
