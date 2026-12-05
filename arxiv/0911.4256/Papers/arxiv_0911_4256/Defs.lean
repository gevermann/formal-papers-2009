module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. V. Kudryashov, V. I. Reshetnyak,
   "Improved variational approach for the Cornell potential", arXiv:0911.4256 (v1),
   https://arxiv.org/abs/0911.4256v1. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.ODE.CrumDarboux
public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import PaperLib.Analysis.Real.CardanoCubic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variational Approach for the Cornell Potential: Definitions and Cardano Cubic Reduction

Definitions for the radial Schrödinger operator with the Cornell and Coulomb potentials, the
two-parameter generalized-Laguerre radial trial wavefunctions `ψ_{l,n}(a, b, r)`, the scaling
integrals `u_2(b)` and `u_3(b)`, the explicit Cardano virial parameter `a_0(b)`, the reduced
energy expectations `E^(1)` and `E^(2)`, the integral and local discrepancies `d_{l,n}(b)` and
`D_{l,n}(b, r)`, and the radial kinetic expectation `⟨v^2⟩_{l,n}`, together with the algebraic
Cardano cubic root theorems for `a^3 = k u_2(b) a^2 + u_3(b)`.

## Main declarations

* `cornellPotential`, `coulombPotential`, `radialEffectivePotential`, `radialSchrodingerOp`,
  `cornellSchrodingerOp`, `coulombSchrodingerOp`, `virialOp`, `coreKineticOp`: radial potentials
  and differential operators on `(0, ∞)`.
* `trialCore`, `coreL2NormSq`, `trialNormConst`, `trialWave`: normalized two-parameter radial
  trial functions `ψ_{l,n}(a, b, r) = N * √a * G_{l,n}(b, a * r)`.
* `coreKineticInt`, `coreInvMoment`, `coreLinMoment`, `u2`, `u3`: `a`-independent scaling
  integrals and ratios entering the virial cubic equation.
* `virialScaleParam`, `virialScaleParam_eq_cardanoRoot`, `virialScaleParam_pos`,
  `virialScaleParam_cubic`, `cubic_eq_iff_eq_virialCubicRoot`: Cardano solution `a_0(b)` and
  uniqueness among real roots when `0 ≤ k`, `0 ≤ u_2`, and `0 < u_3`.
* `reducedWave`, `trialEnergy`, `virialExpectation`, `energyFirst`, `hamiltonianSqExpectation`,
  `energySecond`, `integralDiscrepancy`, `localDiscrepancy`, `kineticExpectation`,
  `IsMinimalDiscrepancyPoint`, `IsMinimalSensitivityPoint`: variational observables and
  stationarity predicates.

## Source correspondence

* `main.tex` (`arXiv:0911.4256v1`):
  - Equations (1)–(2): `radialSchrodingerOp`, `cornellPotential`, `cornellSchrodingerOp`.
  - Equations (3)–(4): `trialCore`, `trialNormConst`, `trialWave`.
  - Equation (5) and unnumbered `u_2(b), u_3(b)`: `virialOp`, `virialExpectation`, `u2`, `u3`.
  - Equations (6)–(7): `virialScaleParam`, `virialScaleParam_cubic`,
    `cubic_eq_iff_eq_virialCubicRoot`.
  - Equations (9)–(16): `reducedWave`, `energyFirst`, `hamiltonianSqExpectation`,
    `energySecond`, `integralDiscrepancy`, `localDiscrepancy`, `IsMinimalDiscrepancyPoint`,
    `IsMinimalSensitivityPoint`, `kineticExpectation`.
-/

public section

noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_0911_4256

/-! ### Radial potentials and Schrödinger / virial operators -/

/-- Cornell potential `V(r) = -k / r + r` (Equation (2) of `arXiv:0911.4256v1`). -/
def cornellPotential (k r : ℝ) : ℝ :=
  -k / r + r

theorem cornellPotential_def (k r : ℝ) : cornellPotential k r = -k / r + r := by rfl

@[simp] theorem cornellPotential_zero (r : ℝ) : cornellPotential 0 r = r := by
  simp [cornellPotential_def]

/-- Pure Coulomb potential `V(r) = -k / r` for the `b = 1` specialization. -/
def coulombPotential (k r : ℝ) : ℝ :=
  -k / r

theorem coulombPotential_def (k r : ℝ) : coulombPotential k r = -k / r := by rfl

/-- Centrifugal plus potential term `l * (l + 1) / r ^ 2 + V r` for angular momentum `l`. -/
def radialEffectivePotential (l : ℕ) (V : ℝ → ℝ) (r : ℝ) : ℝ :=
  (l : ℝ) * ((l : ℝ) + 1) / r ^ 2 + V r

theorem radialEffectivePotential_def (l : ℕ) (V : ℝ → ℝ) (r : ℝ) :
    radialEffectivePotential l V r = (l : ℝ) * ((l : ℝ) + 1) / r ^ 2 + V r := by rfl

/-- Radial Schrödinger operator `-d²/dr² + l(l+1)/r² + V(r)` (Equation (1)),
instantiated via `ODE.schrodingerOp`. -/
def radialSchrodingerOp (l : ℕ) (V ψ : ℝ → ℝ) (r : ℝ) : ℝ :=
  ODE.schrodingerOp (radialEffectivePotential l V) ψ r

theorem radialSchrodingerOp_def (l : ℕ) (V ψ : ℝ → ℝ) (r : ℝ) :
    radialSchrodingerOp l V ψ r = ODE.schrodingerOp (radialEffectivePotential l V) ψ r := by rfl

@[simp] theorem radialSchrodingerOp_apply (l : ℕ) (V ψ : ℝ → ℝ) (r : ℝ) :
    radialSchrodingerOp l V ψ r =
      -deriv (deriv ψ) r + ((l : ℝ) * ((l : ℝ) + 1) / r ^ 2 + V r) * ψ r := by
  rw [radialSchrodingerOp_def, ODE.schrodingerOp_apply, radialEffectivePotential_def]

/-- Cornell radial Schrödinger operator `-d²/dr² + l(l+1)/r² - k/r + r`. -/
def cornellSchrodingerOp (l : ℕ) (k : ℝ) (ψ : ℝ → ℝ) (r : ℝ) : ℝ :=
  radialSchrodingerOp l (cornellPotential k) ψ r

theorem cornellSchrodingerOp_def (l : ℕ) (k : ℝ) (ψ : ℝ → ℝ) (r : ℝ) :
    cornellSchrodingerOp l k ψ r = radialSchrodingerOp l (cornellPotential k) ψ r := by rfl

@[simp] theorem cornellSchrodingerOp_apply (l : ℕ) (k : ℝ) (ψ : ℝ → ℝ) (r : ℝ) :
    cornellSchrodingerOp l k ψ r =
      -deriv (deriv ψ) r + ((l : ℝ) * ((l : ℝ) + 1) / r ^ 2 + (-k / r + r)) * ψ r := by
  rw [cornellSchrodingerOp_def, radialSchrodingerOp_apply, cornellPotential_def]

/-- Coulomb radial Schrödinger operator `-d²/dr² + l(l+1)/r² - k/r`. -/
def coulombSchrodingerOp (l : ℕ) (k : ℝ) (ψ : ℝ → ℝ) (r : ℝ) : ℝ :=
  radialSchrodingerOp l (coulombPotential k) ψ r

theorem coulombSchrodingerOp_def (l : ℕ) (k : ℝ) (ψ : ℝ → ℝ) (r : ℝ) :
    coulombSchrodingerOp l k ψ r = radialSchrodingerOp l (coulombPotential k) ψ r := by rfl

@[simp] theorem coulombSchrodingerOp_apply (l : ℕ) (k : ℝ) (ψ : ℝ → ℝ) (r : ℝ) :
    coulombSchrodingerOp l k ψ r =
      -deriv (deriv ψ) r + ((l : ℝ) * ((l : ℝ) + 1) / r ^ 2 + (-k / r)) * ψ r := by
  rw [coulombSchrodingerOp_def, radialSchrodingerOp_apply, coulombPotential_def]

/-- Pure kinetic-plus-centrifugal radial operator `-d²/dx² + l(l+1)/x²`. -/
def coreKineticOp (l : ℕ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ODE.schrodingerOp (fun y ↦ (l : ℝ) * ((l : ℝ) + 1) / y ^ 2) g x

theorem coreKineticOp_def (l : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    coreKineticOp l g x = ODE.schrodingerOp (fun y ↦ (l : ℝ) * ((l : ℝ) + 1) / y ^ 2) g x := by rfl

@[simp] theorem coreKineticOp_apply (l : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    coreKineticOp l g x = -deriv (deriv g) x + (l : ℝ) * ((l : ℝ) + 1) / x ^ 2 * g x := by
  rw [coreKineticOp_def, ODE.schrodingerOp_apply]

/-- Virial differential operator `-d²/dr² + l(l+1)/r² - (1/2) * (k/r) - (1/2) * r`
appearing in Equation (5) of `arXiv:0911.4256v1`. -/
def virialOp (l : ℕ) (k : ℝ) (ψ : ℝ → ℝ) (r : ℝ) : ℝ :=
  ODE.schrodingerOp
    (fun y ↦ (l : ℝ) * ((l : ℝ) + 1) / y ^ 2 - (1 / 2 : ℝ) * (k / y) - (1 / 2 : ℝ) * y) ψ r

theorem virialOp_def (l : ℕ) (k : ℝ) (ψ : ℝ → ℝ) (r : ℝ) :
    virialOp l k ψ r =
      ODE.schrodingerOp
        (fun y ↦ (l : ℝ) * ((l : ℝ) + 1) / y ^ 2 - (1 / 2 : ℝ) * (k / y) - (1 / 2 : ℝ) * y)
        ψ r := by rfl

@[simp] theorem virialOp_apply (l : ℕ) (k : ℝ) (ψ : ℝ → ℝ) (r : ℝ) :
    virialOp l k ψ r =
      -deriv (deriv ψ) r +
        ((l : ℝ) * ((l : ℝ) + 1) / r ^ 2 - (1 / 2 : ℝ) * (k / r) - (1 / 2 : ℝ) * r) * ψ r := by
  rw [virialOp_def, ODE.schrodingerOp_apply]

/-! ### Trial wavefunctions and scaling integrals -/

/-- Unnormalized generalized-Laguerre radial core `G_{l,n}(b, x)` from Equation (4):
`x ^ (l + 1) * exp (-x ^ b) * (Polynomial.genLaguerre ℝ ((2 * l + 1) / b) n).eval (2 * x ^ b)`. -/
def trialCore (l n : ℕ) (b x : ℝ) : ℝ :=
  x ^ (l + 1) * Real.exp (-(x ^ b)) *
    (Polynomial.genLaguerre ℝ ((2 * (l : ℝ) + 1) / b) n).eval (2 * x ^ b)

theorem trialCore_def (l n : ℕ) (b x : ℝ) :
    trialCore l n b x =
      x ^ (l + 1) * Real.exp (-(x ^ b)) *
        (Polynomial.genLaguerre ℝ ((2 * (l : ℝ) + 1) / b) n).eval (2 * x ^ b) := by rfl

/-- Squared `L²((0, ∞))` norm of the trial core `G_{l,n}(b, ·)`. -/
def coreL2NormSq (l n : ℕ) (b : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), trialCore l n b x ^ 2

theorem coreL2NormSq_def (l n : ℕ) (b : ℝ) :
    coreL2NormSq l n b = ∫ x in Ioi (0 : ℝ), trialCore l n b x ^ 2 := by rfl

/-- Normalization constant `N = (∫₀^∞ G_{l,n}(b, x)² dx)⁻¹ᐟ²` from Equation (3). -/
def trialNormConst (l n : ℕ) (b : ℝ) : ℝ :=
  (√(coreL2NormSq l n b))⁻¹

theorem trialNormConst_def (l n : ℕ) (b : ℝ) :
    trialNormConst l n b = (√(coreL2NormSq l n b))⁻¹ := by rfl

/-- Normalized two-parameter radial trial wavefunction `ψ_{l,n}(a, b, r) = N √a G_{l,n}(b, a r)`
from Equation (3). -/
def trialWave (l n : ℕ) (a b r : ℝ) : ℝ :=
  trialNormConst l n b * √a * trialCore l n b (a * r)

theorem trialWave_def (l n : ℕ) (a b r : ℝ) :
    trialWave l n a b r = trialNormConst l n b * √a * trialCore l n b (a * r) := by rfl

/-- Kinetic-plus-centrifugal core integral
`∫₀^∞ G_{l,n}(b, x) (-d²/dx² + l(l+1)/x²) G_{l,n}(b, x) dx`. -/
def coreKineticInt (l n : ℕ) (b : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), trialCore l n b x * coreKineticOp l (trialCore l n b) x

theorem coreKineticInt_def (l n : ℕ) (b : ℝ) :
    coreKineticInt l n b =
      ∫ x in Ioi (0 : ℝ), trialCore l n b x * coreKineticOp l (trialCore l n b) x := by rfl

/-- Inverse-radius core moment `∫₀^∞ G_{l,n}(b, x)² x⁻¹ dx`. -/
def coreInvMoment (l n : ℕ) (b : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), trialCore l n b x ^ 2 * x⁻¹

theorem coreInvMoment_def (l n : ℕ) (b : ℝ) :
    coreInvMoment l n b = ∫ x in Ioi (0 : ℝ), trialCore l n b x ^ 2 * x⁻¹ := by rfl

/-- Linear-radius core moment `∫₀^∞ G_{l,n}(b, x)² x dx`. -/
def coreLinMoment (l n : ℕ) (b : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), trialCore l n b x ^ 2 * x

theorem coreLinMoment_def (l n : ℕ) (b : ℝ) :
    coreLinMoment l n b = ∫ x in Ioi (0 : ℝ), trialCore l n b x ^ 2 * x := by rfl

/-- Virial cubic coefficient `u₂(b)` from the unnumbered display following Equation (6). -/
def u2 (l n : ℕ) (b : ℝ) : ℝ :=
  coreInvMoment l n b / (2 * coreKineticInt l n b)

theorem u2_def (l n : ℕ) (b : ℝ) :
    u2 l n b = coreInvMoment l n b / (2 * coreKineticInt l n b) := by rfl

/-- Virial cubic constant term `u₃(b)` from the unnumbered display following Equation (6). -/
def u3 (l n : ℕ) (b : ℝ) : ℝ :=
  coreLinMoment l n b / (2 * coreKineticInt l n b)

theorem u3_def (l n : ℕ) (b : ℝ) :
    u3 l n b = coreLinMoment l n b / (2 * coreKineticInt l n b) := by rfl

/-! ### Cardano virial scaling parameter `a₀(b)` -/

/-- Pure algebraic Cardano formula solving `a ^ 3 = c₂ * a ^ 2 + c₀` for `c₂, c₀ ≥ 0`,
matching Equation (7) of `arXiv:0911.4256v1`. -/
def virialCubicRoot (c₂ c₀ : ℝ) : ℝ :=
  let mid := c₂ ^ 3 / 27 + c₀ / 2
  let rad := √(c₂ ^ 3 * c₀ / 27 + c₀ ^ 2 / 4)
  c₂ / 3 + (mid + rad) ^ ((1 : ℝ) / 3) + (mid - rad) ^ ((1 : ℝ) / 3)

theorem virialCubicRoot_def (c₂ c₀ : ℝ) :
    virialCubicRoot c₂ c₀ =
      c₂ / 3 +
        (c₂ ^ 3 / 27 + c₀ / 2 + √(c₂ ^ 3 * c₀ / 27 + c₀ ^ 2 / 4)) ^ ((1 : ℝ) / 3) +
        (c₂ ^ 3 / 27 + c₀ / 2 - √(c₂ ^ 3 * c₀ / 27 + c₀ ^ 2 / 4)) ^ ((1 : ℝ) / 3) := by rfl

/-- Virial scaling parameter `a₀(b)` defined by Cardano's formula in Equation (7). -/
def virialScaleParam (l n : ℕ) (k b : ℝ) : ℝ :=
  virialCubicRoot (k * u2 l n b) (u3 l n b)

theorem virialScaleParam_def (l n : ℕ) (k b : ℝ) :
    virialScaleParam l n k b = virialCubicRoot (k * u2 l n b) (u3 l n b) := by rfl

/-- For `0 ≤ c₂` and `0 ≤ c₀`, the Cardano square-root radicand is nonnegative and both cube-root
radicands are nonnegative. -/
theorem virialCubicRoot_radicands_nonneg {c₂ c₀ : ℝ} (hc₂ : 0 ≤ c₂) (hc₀ : 0 ≤ c₀) :
    0 ≤ c₂ ^ 3 * c₀ / 27 + c₀ ^ 2 / 4 ∧
      0 ≤ c₂ ^ 3 / 27 + c₀ / 2 + √(c₂ ^ 3 * c₀ / 27 + c₀ ^ 2 / 4) ∧
      0 ≤ c₂ ^ 3 / 27 + c₀ / 2 - √(c₂ ^ 3 * c₀ / 27 + c₀ ^ 2 / 4) := by
  have hD : 0 ≤ c₂ ^ 3 * c₀ / 27 + c₀ ^ 2 / 4 := by positivity
  have hmid : 0 ≤ c₂ ^ 3 / 27 + c₀ / 2 := by positivity
  have hrad_nn : 0 ≤ √(c₂ ^ 3 * c₀ / 27 + c₀ ^ 2 / 4) := Real.sqrt_nonneg _
  have hsq : √(c₂ ^ 3 * c₀ / 27 + c₀ ^ 2 / 4) ^ 2 ≤ (c₂ ^ 3 / 27 + c₀ / 2) ^ 2 := by
    rw [Real.sq_sqrt hD]
    have hdiff : (c₂ ^ 3 / 27 + c₀ / 2) ^ 2 - (c₂ ^ 3 * c₀ / 27 + c₀ ^ 2 / 4) =
        (c₂ ^ 3 / 27) ^ 2 := by ring
    linarith [sq_nonneg (c₂ ^ 3 / 27)]
  have hle : √(c₂ ^ 3 * c₀ / 27 + c₀ ^ 2 / 4) ≤ c₂ ^ 3 / 27 + c₀ / 2 := by
    nlinarith
  exact ⟨hD, by linarith, by linarith⟩

/-- Bridge equating `virialCubicRoot c₂ c₀` (for `0 ≤ c₂, 0 ≤ c₀`) to the depressed-cubic Cardano
formula `c₂ / 3 + Real.cardanoRoot (-(c₂ ^ 2 / 3)) (-(2 * c₂ ^ 3 / 27 + c₀))`. -/
theorem virialCubicRoot_eq_cardanoRoot {c₂ c₀ : ℝ} (hc₂ : 0 ≤ c₂) (hc₀ : 0 ≤ c₀) :
    virialCubicRoot c₂ c₀ =
      c₂ / 3 + Real.cardanoRoot (-(c₂ ^ 2 / 3)) (-(2 * c₂ ^ 3 / 27 + c₀)) := by
  obtain ⟨_, hplus, hminus⟩ := virialCubicRoot_radicands_nonneg hc₂ hc₀
  have hrad : Real.depressedCubicRadicand (-(c₂ ^ 2 / 3)) (-(2 * c₂ ^ 3 / 27 + c₀)) =
      c₂ ^ 3 * c₀ / 27 + c₀ ^ 2 / 4 := by
    rw [Real.depressedCubicRadicand_def]
    ring
  have hmid : -(-(2 * c₂ ^ 3 / 27 + c₀)) / 2 = c₂ ^ 3 / 27 + c₀ / 2 := by ring
  rw [virialCubicRoot_def, Real.cardanoRoot_def, hrad, hmid,
    Real.signedCbrt_of_nonneg hplus, Real.signedCbrt_of_nonneg hminus]
  ring

/-- `virialScaleParam l n k b` expressed via `Real.cardanoRoot`. -/
theorem virialScaleParam_eq_cardanoRoot {l n : ℕ} {k b : ℝ}
    (hku : 0 ≤ k * u2 l n b) (hu3 : 0 ≤ u3 l n b) :
    virialScaleParam l n k b =
      k * u2 l n b / 3 +
        Real.cardanoRoot (-((k * u2 l n b) ^ 2 / 3))
          (-(2 * (k * u2 l n b) ^ 3 / 27 + u3 l n b)) := by
  rw [virialScaleParam_def, virialCubicRoot_eq_cardanoRoot hku hu3]

/-- `virialCubicRoot c₂ c₀` satisfies `a ^ 3 = c₂ * a ^ 2 + c₀` for all `c₂, c₀ ≥ 0`. -/
theorem virialCubicRoot_cubic {c₂ c₀ : ℝ} (hc₂ : 0 ≤ c₂) (hc₀ : 0 ≤ c₀) :
    virialCubicRoot c₂ c₀ ^ 3 = c₂ * virialCubicRoot c₂ c₀ ^ 2 + c₀ := by
  rw [virialCubicRoot_eq_cardanoRoot hc₂ hc₀]
  set p := -(c₂ ^ 2 / 3)
  set q := -(2 * c₂ ^ 3 / 27 + c₀)
  have hΔ : Real.depressedCubicDiscriminant p q ≤ 0 := by
    rw [Real.depressedCubicDiscriminant_def]
    have h4 : 4 * p ^ 3 + 27 * q ^ 2 = 4 * c₂ ^ 3 * c₀ + 27 * c₀ ^ 2 := by
      simp only [p, q]
      ring
    linarith [show 0 ≤ 4 * c₂ ^ 3 * c₀ + 27 * c₀ ^ 2 by positivity]
  have hdep := Real.depressedCubic_cardanoRoot hΔ
  rw [Real.depressedCubic_def] at hdep
  have hid : (c₂ / 3 + Real.cardanoRoot p q) ^ 3 - c₂ * (c₂ / 3 + Real.cardanoRoot p q) ^ 2 - c₀ =
      Real.cardanoRoot p q ^ 3 + p * Real.cardanoRoot p q + q := by
    simp only [p, q]
    ring
  linarith

/-- Whenever `0 ≤ c₂` and `0 < c₀`, `virialCubicRoot c₂ c₀` is strictly positive. -/
theorem virialCubicRoot_pos {c₂ c₀ : ℝ} (hc₂ : 0 ≤ c₂) (hc₀ : 0 < c₀) :
    0 < virialCubicRoot c₂ c₀ := by
  obtain ⟨_, hplus, hminus⟩ := virialCubicRoot_radicands_nonneg hc₂ hc₀.le
  have hpos1 : 0 < c₂ ^ 3 / 27 + c₀ / 2 + √(c₂ ^ 3 * c₀ / 27 + c₀ ^ 2 / 4) := by positivity
  have hr1 : 0 < (c₂ ^ 3 / 27 + c₀ / 2 + √(c₂ ^ 3 * c₀ / 27 + c₀ ^ 2 / 4)) ^ ((1 : ℝ) / 3) :=
    Real.rpow_pos_of_pos hpos1 _
  have hr2 : 0 ≤ (c₂ ^ 3 / 27 + c₀ / 2 - √(c₂ ^ 3 * c₀ / 27 + c₀ ^ 2 / 4)) ^ ((1 : ℝ) / 3) :=
    Real.rpow_nonneg hminus _
  rw [virialCubicRoot_def]
  linarith

/-- Whenever `0 ≤ c₂` and `0 < c₀`, `virialCubicRoot c₂ c₀` is the unique real solution of
`a ^ 3 = c₂ * a ^ 2 + c₀`. -/
theorem cubic_eq_iff_eq_virialCubicRoot {c₂ c₀ a : ℝ} (hc₂ : 0 ≤ c₂) (hc₀ : 0 < c₀) :
    a ^ 3 = c₂ * a ^ 2 + c₀ ↔ a = virialCubicRoot c₂ c₀ := by
  rw [virialCubicRoot_eq_cardanoRoot hc₂ hc₀.le]
  set p := -(c₂ ^ 2 / 3)
  set q := -(2 * c₂ ^ 3 / 27 + c₀)
  have hΔ : Real.depressedCubicDiscriminant p q < 0 := by
    rw [Real.depressedCubicDiscriminant_def]
    have h4 : 4 * p ^ 3 + 27 * q ^ 2 = 4 * c₂ ^ 3 * c₀ + 27 * c₀ ^ 2 := by
      simp only [p, q]
      ring
    have hpos : 0 < 4 * c₂ ^ 3 * c₀ + 27 * c₀ ^ 2 := by positivity
    linarith
  have hiff := Real.depressedCubic_eq_zero_iff_eq_cardanoRoot_of_discriminant_neg hΔ (a - c₂ / 3)
  rw [Real.depressedCubic_def] at hiff
  have hid : (a - c₂ / 3) ^ 3 + p * (a - c₂ / 3) + q = a ^ 3 - c₂ * a ^ 2 - c₀ := by
    simp only [p, q]
    ring
  rw [hid] at hiff
  constructor
  · intro ha
    have hsub : a - c₂ / 3 = Real.cardanoRoot p q := hiff.mp (by linarith)
    linarith
  · intro ha
    have hzero : a ^ 3 - c₂ * a ^ 2 - c₀ = 0 := hiff.mpr (by linarith)
    linarith

/-! ### Variational expectations, discrepancies, and parameter selection -/

/-- One-parameter virial-reduced trial wavefunction `ψ⁰_{l,n}(b, r) = ψ_{l,n}(a₀(b), b, r)`. -/
def reducedWave (l n : ℕ) (k b r : ℝ) : ℝ :=
  trialWave l n (virialScaleParam l n k b) b r

theorem reducedWave_def (l n : ℕ) (k b r : ℝ) :
    reducedWave l n k b r = trialWave l n (virialScaleParam l n k b) b r := by rfl

/-- Trial energy expectation `⟨ψ_{l,n}(a, b) | H | ψ_{l,n}(a, b)⟩` on `(0, ∞)`. -/
def trialEnergy (l n : ℕ) (k a b : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), trialWave l n a b r * cornellSchrodingerOp l k (trialWave l n a b) r

theorem trialEnergy_def (l n : ℕ) (k a b : ℝ) :
    trialEnergy l n k a b =
      ∫ r in Ioi (0 : ℝ), trialWave l n a b r * cornellSchrodingerOp l k (trialWave l n a b) r := by
  rfl

/-- Virial expectation value from Equation (5):
`⟨ψ_{l,n}(a, b) | -d²/dr² + l(l+1)/r² - (1/2) k/r - (1/2) r | ψ_{l,n}(a, b)⟩`. -/
def virialExpectation (l n : ℕ) (k a b : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), trialWave l n a b r * virialOp l k (trialWave l n a b) r

theorem virialExpectation_def (l n : ℕ) (k a b : ℝ) :
    virialExpectation l n k a b =
      ∫ r in Ioi (0 : ℝ), trialWave l n a b r * virialOp l k (trialWave l n a b) r := by rfl

/-- Reduced energy expectation `E^(1)_{l,n}(b) = ⟨ψ⁰_{l,n}(b) | H | ψ⁰_{l,n}(b)⟩`
from Equation (9). -/
def energyFirst (l n : ℕ) (k b : ℝ) : ℝ :=
  trialEnergy l n k (virialScaleParam l n k b) b

theorem energyFirst_def (l n : ℕ) (k b : ℝ) :
    energyFirst l n k b = trialEnergy l n k (virialScaleParam l n k b) b := by rfl

/-- Squared-Hamiltonian expectation `⟨ψ⁰_{l,n}(b) | H² | ψ⁰_{l,n}(b)⟩ = ‖H ψ⁰_{l,n}(b)‖²`
on `L²((0, ∞))`, appearing in Equations (10) and (11). -/
def hamiltonianSqExpectation (l n : ℕ) (k b : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), cornellSchrodingerOp l k (reducedWave l n k b) r ^ 2

theorem hamiltonianSqExpectation_def (l n : ℕ) (k b : ℝ) :
    hamiltonianSqExpectation l n k b =
      ∫ r in Ioi (0 : ℝ), cornellSchrodingerOp l k (reducedWave l n k b) r ^ 2 := by rfl

/-- Root-mean-square Hamiltonian expectation `E^(2)_{l,n}(b) = √⟨ψ⁰ | H² | ψ⁰⟩`
from Equation (10). -/
def energySecond (l n : ℕ) (k b : ℝ) : ℝ :=
  √(hamiltonianSqExpectation l n k b)

theorem energySecond_def (l n : ℕ) (k b : ℝ) :
    energySecond l n k b = √(hamiltonianSqExpectation l n k b) := by rfl

/-- Integral discrepancy `d_{l,n}(b) = ⟨ψ⁰ | H² | ψ⁰⟩ / (E^(1)_{l,n}(b))² - 1`
from Equation (11). -/
def integralDiscrepancy (l n : ℕ) (k b : ℝ) : ℝ :=
  hamiltonianSqExpectation l n k b / energyFirst l n k b ^ 2 - 1

theorem integralDiscrepancy_def (l n : ℕ) (k b : ℝ) :
    integralDiscrepancy l n k b =
      hamiltonianSqExpectation l n k b / energyFirst l n k b ^ 2 - 1 := by rfl

/-- Local discrepancy function `D_{l,n}(b, r) = H ψ⁰_{l,n}(b, r) / E^(1)_{l,n}(b) - ψ⁰_{l,n}(b, r)`
from Equation (12). -/
def localDiscrepancy (l n : ℕ) (k b r : ℝ) : ℝ :=
  cornellSchrodingerOp l k (reducedWave l n k b) r / energyFirst l n k b - reducedWave l n k b r

theorem localDiscrepancy_def (l n : ℕ) (k b r : ℝ) :
    localDiscrepancy l n k b r =
      cornellSchrodingerOp l k (reducedWave l n k b) r / energyFirst l n k b -
        reducedWave l n k b r := by rfl

/-- Kinetic expectation `⟨v²⟩_{l,n} = ∫₀^∞ (d/dr ψ⁰_{l,n}(b, r))² dr` from Equation (16). -/
def kineticExpectation (l n : ℕ) (k b : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), deriv (reducedWave l n k b) r ^ 2

theorem kineticExpectation_def (l n : ℕ) (k b : ℝ) :
    kineticExpectation l n k b = ∫ r in Ioi (0 : ℝ), deriv (reducedWave l n k b) r ^ 2 := by rfl

/-- Stationarity condition `(d/db) d_{l,n}(b) = 0` for the integral discrepancy (Equation (14)). -/
def IsMinimalDiscrepancyPoint (l n : ℕ) (k b : ℝ) : Prop :=
  deriv (integralDiscrepancy l n k) b = 0

theorem isMinimalDiscrepancyPoint_iff (l n : ℕ) (k b : ℝ) :
    IsMinimalDiscrepancyPoint l n k b ↔ deriv (integralDiscrepancy l n k) b = 0 := by rfl

/-- Minimal sensitivity stationarity condition `(d/db) E^(1)_{l,n}(b) = 0` (Equation (15)). -/
def IsMinimalSensitivityPoint (l n : ℕ) (k b : ℝ) : Prop :=
  deriv (energyFirst l n k) b = 0

theorem isMinimalSensitivityPoint_iff (l n : ℕ) (k b : ℝ) :
    IsMinimalSensitivityPoint l n k b ↔ deriv (energyFirst l n k) b = 0 := by rfl

end Papers.arxiv_0911_4256
