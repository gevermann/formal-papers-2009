module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Motamed, Olof Runborg, "Taylor
   Expansion and Discretization Errors in Gaussian Beam Superposition", arXiv:0908.3416v2,
   https://arxiv.org/abs/0908.3416. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_0908_3416.Prelims
public import Papers.arxiv_0908_3416.Setup
public import Papers.arxiv_0908_3416.TaylorBounds
public import Papers.arxiv_0908_3416.TaylorDefs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Constant-Coefficient Gaussian Beam Equations and Leading Coefficients

Formalization of the first part of Section 5 (`\label{const_coeff}`) of Motamed and Runborg
(2010): constant-coefficient ($c \equiv 1$) straight-line rays, ray-centered ODE solutions,
closed-form Taylor error coefficients $a_2(0), b_2(0), c_1(0), C^*(0)$, straight-line
cancellation ($y_0''(0) = 0$), and small- and large-$Q_0$ asymptotics ($y_0''(0) = -1$). Relative
error bounds, optimal beam width at $Q_0 = y^*$, the genuine constant-coefficient carrier, and
source discrepancy counterexamples follow in `ConstCoeffModel.lean`.

## Main declarations

* `theta0`, `xRay`, `yRay`, `travelTime`, `XConst`, `ray_solves_rayeqs2_const`,
  `ray_solves_rayeqs_const`, `yRay_travelTime`, `xRay_travelTime`, `travelTime_eq_sqrt`,
  `deriv_theta0_zero`, `deriv_XConst_zero`, `deriv_inv_XConst_zero`: rays & central-ray Jacobian.
* `phi2Sol`–`a2Sol`, `hasDerivAt_phi2Sol`–`hasDerivAt_a2Sol`, `phi2Sol_ode`–`a2Sol_ode`: ODE sols.
* `constCoeffA2`–`constCoeffCStar`, `constCoeff_line_e12_add_e22`,
  `constCoeffCStar_line`, `constCoeff_circle_tendsto_atTop`, `constCoeff_circle_large_Q0_remainder`,
  `constCoeff_circle_tendsto_zero`, `constCoeff_circle_small_Q0_remainder`: closed-form Taylor
  coefficients and asymptotics.

## Source correspondence

* `gb_arXiv2.tex` (`arXiv:0908.3416v2`, §5): Eqs. (45)–(48),
  Eqs. (53)–(59), and the six ray-centered Taylor ODEs.

## Formalization notes

* Eqs. (58) and (59) print $e^{-i\omega y^*}$ instead of $e^{+i\omega y^*}$ (consistent with
  Eq. (37)); verified in `ConstCoeffModel.lean`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_0908_3416

open Filter MeasureTheory Set Real Complex
open scoped Real Topology

private lemma cpow_ne_zero' {w : ℂ} (hw : w ≠ 0) (s : ℂ) : w ^ s ≠ 0 :=
  mt (Complex.cpow_eq_zero_iff ..).mp (by simp [hw])

private lemma cpow_add_nat' {w : ℂ} (hw : w ≠ 0) (n : ℕ) (r : ℂ) :
    w ^ (((n : ℕ) : ℂ) + r) = w ^ n * w ^ r := by
  rw [Complex.cpow_add _ _ hw, Complex.cpow_natCast]

/-! ### 1. Constant-Coefficient Straight-Line Rays -/

section StraightLineRays

/-- Orthogonal initial angle $\theta_0(s) = \pi/2 + \arctan(y_0'(s))$ along $(s, y_0(s))$. -/
def theta0 (y₀ : ℝ → ℝ) (s : ℝ) : ℝ := Real.pi / 2 + Real.arctan (deriv y₀ s)
/-- Definitional unfolding of `theta0`. -/
theorem theta0_def (y₀ : ℝ → ℝ) (s : ℝ) :
    theta0 y₀ s = Real.pi / 2 + Real.arctan (deriv y₀ s) := rfl

/-- First coordinate of the straight-line ray from $(s, y_0(s))$ with angle `theta0`. -/
def xRay (y₀ : ℝ → ℝ) (s t : ℝ) : ℝ := s + t * Real.cos (theta0 y₀ s)
/-- Definitional unfolding of `xRay`. -/
theorem xRay_def (y₀ : ℝ → ℝ) (s t : ℝ) : xRay y₀ s t = s + t * Real.cos (theta0 y₀ s) := rfl

/-- Second coordinate of the straight-line ray from $(s, y_0(s))$ with angle `theta0`. -/
def yRay (y₀ : ℝ → ℝ) (s t : ℝ) : ℝ := y₀ s + t * Real.sin (theta0 y₀ s)
/-- Definitional unfolding of `yRay`. -/
theorem yRay_def (y₀ : ℝ → ℝ) (s t : ℝ) : yRay y₀ s t = y₀ s + t * Real.sin (theta0 y₀ s) := rfl

/-- Travel time $t(s) = (y^* - y_0(s)) \sqrt{1 + y_0'(s)^2}$ from $(s, y_0(s))$ to $y = y^*$. -/
def travelTime (y₀ : ℝ → ℝ) (yStar s : ℝ) : ℝ :=
  (yStar - y₀ s) * Real.sqrt (1 + deriv y₀ s ^ 2)
/-- Definitional unfolding of `travelTime`. -/
theorem travelTime_def (y₀ : ℝ → ℝ) (yStar s : ℝ) :
    travelTime y₀ yStar s = (yStar - y₀ s) * Real.sqrt (1 + deriv y₀ s ^ 2) := rfl

/-- Receiver-line central-ray map $X(s) = s - y_0'(s) (y^* - y_0(s))$ at $y = y^*$. -/
def XConst (y₀ : ℝ → ℝ) (yStar s : ℝ) : ℝ := s - deriv y₀ s * (yStar - y₀ s)
/-- Definitional unfolding of `XConst`. -/
theorem XConst_def (y₀ : ℝ → ℝ) (yStar s : ℝ) :
    XConst y₀ yStar s = s - deriv y₀ s * (yStar - y₀ s) := rfl

/-- Cosine of the orthogonal angle `theta0 y₀ s`. -/
theorem cos_theta0 (y₀ : ℝ → ℝ) (s : ℝ) :
    Real.cos (theta0 y₀ s) = -deriv y₀ s / Real.sqrt (1 + deriv y₀ s ^ 2) := by
  rw [theta0_def, add_comm, Real.cos_add_pi_div_two, Real.sin_arctan, neg_div]

/-- Sine of the orthogonal angle `theta0 y₀ s`. -/
theorem sin_theta0 (y₀ : ℝ → ℝ) (s : ℝ) :
    Real.sin (theta0 y₀ s) = 1 / Real.sqrt (1 + deriv y₀ s ^ 2) := by
  rw [theta0_def, add_comm, Real.sin_add_pi_div_two, Real.cos_arctan]

/-- Orthogonality of $(\cos\theta_0(s), \sin\theta_0(s))$ to $(1, y_0'(s))$. -/
theorem orthog_ray_source (y₀ : ℝ → ℝ) (s : ℝ) :
    1 * Real.cos (theta0 y₀ s) + deriv y₀ s * Real.sin (theta0 y₀ s) = 0 := by
  rw [cos_theta0, sin_theta0]; ring

/-- Straight-line rays solve the angle-parameterized ray tracing ODEs for `c ≡ 1`. -/
theorem ray_solves_rayeqs2_const (y₀ : ℝ → ℝ) (s t : ℝ) :
    let c : ℝ × ℝ → ℝ := fun _ ↦ 1
    HasDerivAt (xRay y₀ s) (c (xRay y₀ s t, yRay y₀ s t) * Real.cos (theta0 y₀ s)) t ∧
      HasDerivAt (yRay y₀ s) (c (xRay y₀ s t, yRay y₀ s t) * Real.sin (theta0 y₀ s)) t ∧
      HasDerivAt (fun _ : ℝ ↦ theta0 y₀ s)
        (partialFst c (xRay y₀ s t, yRay y₀ s t) * Real.sin (theta0 y₀ s) -
          partialSnd c (xRay y₀ s t, yRay y₀ s t) * Real.cos (theta0 y₀ s)) t := by
  intro c
  refine ⟨?_, ?_, by
    simpa [c, partialFst_def, partialSnd_def] using hasDerivAt_const t (theta0 y₀ s)⟩
  · rw [show xRay y₀ s = fun τ ↦ s + τ * Real.cos (theta0 y₀ s) from funext (xRay_def y₀ s)]
    simpa [c] using (hasDerivAt_id t).mul_const (Real.cos (theta0 y₀ s)) |>.const_add s
  · rw [show yRay y₀ s = fun τ ↦ y₀ s + τ * Real.sin (theta0 y₀ s) from funext (yRay_def y₀ s)]
    simpa [c] using (hasDerivAt_id t).mul_const (Real.sin (theta0 y₀ s)) |>.const_add (y₀ s)

/-- Straight-line rays solve the slowness-vector ray tracing ODEs for `c ≡ 1`. -/
theorem ray_solves_rayeqs_const (y₀ : ℝ → ℝ) (s t : ℝ) :
    let c : ℝ × ℝ → ℝ := fun _ ↦ 1
    let px : ℝ → ℝ := fun τ ↦ Real.cos (theta0 y₀ s) / c (xRay y₀ s τ, yRay y₀ s τ)
    let py : ℝ → ℝ := fun τ ↦ Real.sin (theta0 y₀ s) / c (xRay y₀ s τ, yRay y₀ s τ)
    HasDerivAt (xRay y₀ s) (c (xRay y₀ s t, yRay y₀ s t) ^ 2 * px t) t ∧
      HasDerivAt (yRay y₀ s) (c (xRay y₀ s t, yRay y₀ s t) ^ 2 * py t) t ∧
      HasDerivAt px
        (-partialFst c (xRay y₀ s t, yRay y₀ s t) / c (xRay y₀ s t, yRay y₀ s t)) t ∧
      HasDerivAt py
        (-partialSnd c (xRay y₀ s t, yRay y₀ s t) / c (xRay y₀ s t, yRay y₀ s t)) t := by
  have h2 := ray_solves_rayeqs2_const y₀ s t
  exact rayeqs2_implies_rayeqs isOpen_univ contDiffOn_const (mem_univ _) one_ne_zero
    h2.1 h2.2.1 h2.2.2

/-- Evaluating `yRay y₀ s` at `travelTime y₀ yStar s` hits `yStar`. -/
theorem yRay_travelTime (y₀ : ℝ → ℝ) (yStar s : ℝ) :
    yRay y₀ s (travelTime y₀ yStar s) = yStar := by
  rw [yRay_def, travelTime_def, sin_theta0]
  field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 1 + deriv y₀ s ^ 2)).ne']; ring

/-- Evaluating `xRay y₀ s` at `travelTime y₀ yStar s` gives `XConst y₀ yStar s`. -/
theorem xRay_travelTime (y₀ : ℝ → ℝ) (yStar s : ℝ) :
    xRay y₀ s (travelTime y₀ yStar s) = XConst y₀ yStar s := by
  rw [xRay_def, travelTime_def, cos_theta0, XConst_def]
  field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 1 + deriv y₀ s ^ 2)).ne']; ring

/-- Euclidean travel-time identity for `y₀ s ≤ yStar`: `t(s) = √((X(s) - s)² + (y* - y₀(s))²)`. -/
theorem travelTime_eq_sqrt (y₀ : ℝ → ℝ) {yStar s : ℝ} (hle : y₀ s ≤ yStar) :
    travelTime y₀ yStar s = Real.sqrt ((XConst y₀ yStar s - s) ^ 2 + (yStar - y₀ s) ^ 2) := by
  rw [travelTime_def, XConst_def, show (s - deriv y₀ s * (yStar - y₀ s) - s) ^ 2 +
      (yStar - y₀ s) ^ 2 = (yStar - y₀ s) ^ 2 * (1 + deriv y₀ s ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sub_nonneg.mpr hle)]

/-- When `y₀ 0 = 0` and `y₀'(0) = 0`, `XConst y₀ yStar 0 = 0`. -/
theorem XConst_zero {y₀ : ℝ → ℝ} (yStar : ℝ) (hy0 : y₀ 0 = 0) (hyd : deriv y₀ 0 = 0) :
    XConst y₀ yStar 0 = 0 := by simp [XConst_def, hy0, hyd]

/-- When `y₀ 0 = 0` and `y₀'(0) = 0`, `travelTime y₀ yStar 0 = yStar`. -/
theorem travelTime_zero {y₀ : ℝ → ℝ} (yStar : ℝ) (hy0 : y₀ 0 = 0) (hyd : deriv y₀ 0 = 0) :
    travelTime y₀ yStar 0 = yStar := by simp [travelTime_def, hy0, hyd]

/-- Derivative of `theta0 y₀` at `0` equals `y₀''(0)` when `y₀` is `C^2` at `0` with `y₀'(0)=0`. -/
theorem hasDerivAt_theta0_zero {y₀ : ℝ → ℝ} (hy₀ : ContDiffAt ℝ 2 y₀ 0) (hyd : deriv y₀ 0 = 0) :
    HasDerivAt (theta0 y₀) (deriv (deriv y₀) 0) 0 := by
  have hd1 : ContDiffAt ℝ (1 : ℕ) (deriv y₀) 0 :=
    hy₀.derivWithin (by norm_num : ((1 : ℕ) : WithTop ℕ∞) + 1 ≤ 2)
  have harctan := (hd1.hasStrictDerivAt_deriv (by norm_num)).hasDerivAt.arctan
  rw [hyd] at harctan
  rw [show theta0 y₀ = fun s ↦ Real.pi / 2 + Real.arctan (deriv y₀ s) from funext (theta0_def y₀)]
  convert harctan.const_add (Real.pi / 2) using 1; ring

/-- `deriv (theta0 y₀) 0 = deriv (deriv y₀) 0`. -/
theorem deriv_theta0_zero {y₀ : ℝ → ℝ} (hy₀ : ContDiffAt ℝ 2 y₀ 0) (hyd : deriv y₀ 0 = 0) :
    deriv (theta0 y₀) 0 = deriv (deriv y₀) 0 := (hasDerivAt_theta0_zero hy₀ hyd).deriv

/-- Derivative of `XConst y₀ yStar` at `0` equals `1 - yStar * y₀''(0)`. -/
theorem hasDerivAt_XConst_zero {y₀ : ℝ → ℝ} (yStar : ℝ) (hy₀ : ContDiffAt ℝ 2 y₀ 0)
    (hy0 : y₀ 0 = 0) (hyd : deriv y₀ 0 = 0) :
    HasDerivAt (XConst y₀ yStar) (1 - yStar * deriv (deriv y₀) 0) 0 := by
  have hd1 : ContDiffAt ℝ (1 : ℕ) (deriv y₀) 0 :=
    hy₀.derivWithin (by norm_num : ((1 : ℕ) : WithTop ℕ∞) + 1 ≤ 2)
  have hX := (hasDerivAt_id (0 : ℝ)).fun_sub
    ((hd1.hasStrictDerivAt_deriv (by norm_num)).hasDerivAt.fun_mul
      ((hasDerivAt_const 0 yStar).fun_sub (hy₀.differentiableAt (by norm_num)).hasDerivAt))
  convert hX using 1
  · ext s; simp [XConst_def]
  · simp [hy0, hyd, mul_comm]

/-- `deriv (XConst y₀ yStar) 0 = 1 - yStar * deriv (deriv y₀) 0`. -/
theorem deriv_XConst_zero {y₀ : ℝ → ℝ} (yStar : ℝ) (hy₀ : ContDiffAt ℝ 2 y₀ 0)
    (hy0 : y₀ 0 = 0) (hyd : deriv y₀ 0 = 0) :
    deriv (XConst y₀ yStar) 0 = 1 - yStar * deriv (deriv y₀) 0 :=
  (hasDerivAt_XConst_zero yStar hy₀ hy0 hyd).deriv

/-- Derivative of any local inverse `m` of `XConst y₀ yStar` at `0`. -/
theorem deriv_inv_XConst_zero {y₀ m : ℝ → ℝ} {yStar : ℝ} (hy₀ : ContDiffAt ℝ 2 y₀ 0)
    (hy0 : y₀ 0 = 0) (hyd : deriv y₀ 0 = 0) (hne : 1 - yStar * deriv (deriv y₀) 0 ≠ 0)
    (hm0 : m 0 = 0) (hm_diff : DifferentiableAt ℝ m 0)
    (hinv : (fun x ↦ XConst y₀ yStar (m x)) =ᶠ[𝓝 0] id) :
    deriv m 0 = (1 - yStar * deriv (deriv y₀) 0)⁻¹ := by
  have hX : HasDerivAt (XConst y₀ yStar) (1 - yStar * deriv (deriv y₀) 0) (m 0) := by
    rw [hm0]; exact hasDerivAt_XConst_zero yStar hy₀ hy0 hyd
  have hc := (hX.comp 0 hm_diff.hasDerivAt).unique
    ((hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq hinv)
  exact (mul_eq_one_iff_eq_inv₀ hne).mp (by rw [mul_comm]; exact hc)

/-- Specialization of `deriv_inv_XConst_zero` to a global right inverse `m`. -/
theorem deriv_globalInv_XConst_zero {y₀ m : ℝ → ℝ} {yStar : ℝ} (hy₀ : ContDiffAt ℝ 2 y₀ 0)
    (hy0 : y₀ 0 = 0) (hyd : deriv y₀ 0 = 0) (hne : 1 - yStar * deriv (deriv y₀) 0 ≠ 0)
    (hm0 : m 0 = 0) (hm_diff : DifferentiableAt ℝ m 0)
    (hinv : ∀ x : ℝ, XConst y₀ yStar (m x) = x) :
    deriv m 0 = (1 - yStar * deriv (deriv y₀) 0)⁻¹ :=
  deriv_inv_XConst_zero hy₀ hy0 hyd hne hm0 hm_diff (Eventually.of_forall hinv)

end StraightLineRays

/-! ### 2. Ray-Centered ODE Solutions -/

section RayCenteredODEs

/-- Second phase coefficient $\phi^{(2)}(t) = i / (Q_0 + i t)$ in ray-centered coordinates. -/
def phi2Sol (Q₀ t : ℝ) : ℂ := Complex.I / ((Q₀ : ℂ) + Complex.I * (t : ℂ))
/-- Definitional unfolding of `phi2Sol`. -/
theorem phi2Sol_def (Q₀ t : ℝ) :
    phi2Sol Q₀ t = Complex.I / ((Q₀ : ℂ) + Complex.I * (t : ℂ)) := rfl

/-- Third phase coefficient $\phi^{(3)}(t) = 0$. -/
def phi3Sol (_ _ : ℝ) : ℂ := 0
/-- Definitional unfolding of `phi3Sol`. -/
theorem phi3Sol_def (Q₀ t : ℝ) : phi3Sol Q₀ t = 0 := rfl

/-- Fourth phase coefficient $\phi^{(4)}(t) = -3 t / (Q_0 + i t)^4$. -/
def phi4Sol (Q₀ t : ℝ) : ℂ := -3 * (t : ℂ) / ((Q₀ : ℂ) + Complex.I * (t : ℂ)) ^ 4
/-- Definitional unfolding of `phi4Sol`. -/
theorem phi4Sol_def (Q₀ t : ℝ) :
    phi4Sol Q₀ t = -3 * (t : ℂ) / ((Q₀ : ℂ) + Complex.I * (t : ℂ)) ^ 4 := rfl

/-- Zeroth amplitude coefficient $A^{(0)}(t) = Q_0^{1/2} / (Q_0 + i t)^{1/2}$. -/
def a0Sol (Q₀ t : ℝ) : ℂ :=
  ((Q₀ : ℂ) ^ (1 / 2 : ℂ)) / ((Q₀ : ℂ) + Complex.I * (t : ℂ)) ^ (1 / 2 : ℂ)
/-- Definitional unfolding of `a0Sol`. -/
theorem a0Sol_def (Q₀ t : ℝ) :
    a0Sol Q₀ t = ((Q₀ : ℂ) ^ (1 / 2 : ℂ)) / ((Q₀ : ℂ) + Complex.I * (t : ℂ)) ^ (1 / 2 : ℂ) := rfl

/-- First amplitude coefficient $A^{(1)}(t) = 0$. -/
def a1Sol (_ _ : ℝ) : ℂ := 0
/-- Definitional unfolding of `a1Sol`. -/
theorem a1Sol_def (Q₀ t : ℝ) : a1Sol Q₀ t = 0 := rfl

/-- Second amplitude coefficient $A^{(2)}(t) = 3 i Q_0^{1/2} t / (2 (Q_0 + i t)^{7/2})$. -/
def a2Sol (Q₀ t : ℝ) : ℂ :=
  (3 * Complex.I * (Q₀ : ℂ) ^ (1 / 2 : ℂ) * (t : ℂ)) /
    (2 * ((Q₀ : ℂ) + Complex.I * (t : ℂ)) ^ (7 / 2 : ℂ))
/-- Definitional unfolding of `a2Sol`. -/
theorem a2Sol_def (Q₀ t : ℝ) :
    a2Sol Q₀ t = (3 * Complex.I * (Q₀ : ℂ) ^ (1 / 2 : ℂ) * (t : ℂ)) /
      (2 * ((Q₀ : ℂ) + Complex.I * (t : ℂ)) ^ (7 / 2 : ℂ)) := rfl

private lemma qAddIt_mem_slitPlane {Q₀ : ℝ} (hQ₀ : 0 < Q₀) (t : ℝ) :
    ((Q₀ : ℂ) + Complex.I * (t : ℂ)) ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hQ₀]))

private lemma qAddIt_ne_zero {Q₀ : ℝ} (hQ₀ : 0 < Q₀) (t : ℝ) :
    ((Q₀ : ℂ) + Complex.I * (t : ℂ)) ≠ 0 :=
  Complex.slitPlane_ne_zero (qAddIt_mem_slitPlane hQ₀ t)

private lemma hasDerivAt_qAddIt (Q₀ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (Q₀ : ℂ) + Complex.I * (s : ℂ)) Complex.I t := by
  simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I |>.const_add (Q₀ : ℂ)

private lemma hasDerivAt_qAddIt_cpow {Q₀ : ℝ} (hQ₀ : 0 < Q₀) (r : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ((Q₀ : ℂ) + Complex.I * (s : ℂ)) ^ r)
      (r * ((Q₀ : ℂ) + Complex.I * (t : ℂ)) ^ (r - 1) * Complex.I) t := by
  simpa [Function.comp_def, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using
    (Complex.hasStrictDerivAt_cpow_const
      (qAddIt_mem_slitPlane hQ₀ t)).hasDerivAt.scomp t (hasDerivAt_qAddIt Q₀ t)

/-- Real part of `phi2Sol Q₀ t`: `t / (Q₀² + t²)`. -/
theorem phi2Sol_re (Q₀ t : ℝ) : (phi2Sol Q₀ t).re = t / (Q₀ ^ 2 + t ^ 2) := by
  rw [phi2Sol_def, Complex.div_re, show Complex.normSq ((Q₀ : ℂ) + Complex.I * (t : ℂ)) =
    Q₀ ^ 2 + t ^ 2 by rw [Complex.normSq_apply]; simp; ring]; simp

/-- Imaginary part of `phi2Sol Q₀ t`: `Q₀ / (Q₀² + t²)`. -/
theorem phi2Sol_im (Q₀ t : ℝ) : (phi2Sol Q₀ t).im = Q₀ / (Q₀ ^ 2 + t ^ 2) := by
  rw [phi2Sol_def, Complex.div_im, show Complex.normSq ((Q₀ : ℂ) + Complex.I * (t : ℂ)) =
    Q₀ ^ 2 + t ^ 2 by rw [Complex.normSq_apply]; simp; ring]; simp

/-- Initial condition `phi2Sol Q₀ 0 = i / Q₀`. -/
theorem phi2Sol_zero (Q₀ : ℝ) : phi2Sol Q₀ 0 = Complex.I / (Q₀ : ℂ) := by simp [phi2Sol_def]
/-- Initial condition `phi3Sol Q₀ 0 = 0`. -/
theorem phi3Sol_zero (Q₀ : ℝ) : phi3Sol Q₀ 0 = 0 := rfl
/-- Initial condition `phi4Sol Q₀ 0 = 0`. -/
theorem phi4Sol_zero (Q₀ : ℝ) : phi4Sol Q₀ 0 = 0 := by simp [phi4Sol_def]
/-- Initial condition `a0Sol Q₀ 0 = 1` when `Q₀ > 0`. -/
theorem a0Sol_zero {Q₀ : ℝ} (hQ₀ : 0 < Q₀) : a0Sol Q₀ 0 = 1 := by
  rw [a0Sol_def]; simp [div_self (cpow_ne_zero' (Complex.ofReal_ne_zero.mpr hQ₀.ne') _)]
/-- Initial condition `a1Sol Q₀ 0 = 0`. -/
theorem a1Sol_zero (Q₀ : ℝ) : a1Sol Q₀ 0 = 0 := rfl
/-- Initial condition `a2Sol Q₀ 0 = 0`. -/
theorem a2Sol_zero (Q₀ : ℝ) : a2Sol Q₀ 0 = 0 := by simp [a2Sol_def]

/-- Ray-centered ODE for $\phi^{(2)}$: $\frac{d}{dt}\phi^{(2)} + (\phi^{(2)})^2 = 0$. -/
theorem hasDerivAt_phi2Sol {Q₀ : ℝ} (hQ₀ : 0 < Q₀) (t : ℝ) :
    HasDerivAt (phi2Sol Q₀) (-(phi2Sol Q₀ t) ^ 2) t := by
  have hd := (hasDerivAt_const t Complex.I).div (hasDerivAt_qAddIt Q₀ t) (qAddIt_ne_zero hQ₀ t)
  convert hd using 1
  · ext s; simp [phi2Sol_def]
  · rw [phi2Sol_def]; field_simp [qAddIt_ne_zero hQ₀ t]; rw [Complex.I_sq]; ring

/-- Derivative form of the ray-centered ODE for $\phi^{(2)}$. -/
theorem phi2Sol_ode {Q₀ : ℝ} (hQ₀ : 0 < Q₀) (t : ℝ) :
    deriv (phi2Sol Q₀) t + (phi2Sol Q₀ t) ^ 2 = 0 := by
  rw [(hasDerivAt_phi2Sol hQ₀ t).deriv, neg_add_cancel]

/-- Ray-centered ODE for $\phi^{(3)}$: $\frac{d}{dt}\phi^{(3)} + 3 \phi^{(2)} \phi^{(3)} = 0$. -/
theorem hasDerivAt_phi3Sol (Q₀ t : ℝ) :
    HasDerivAt (phi3Sol Q₀) (-(3 * phi2Sol Q₀ t * phi3Sol Q₀ t)) t := by
  rw [show -(3 * phi2Sol Q₀ t * phi3Sol Q₀ t) = 0 by simp [phi3Sol_def]]
  exact hasDerivAt_const t 0

/-- Derivative form of the ray-centered ODE for $\phi^{(3)}$. -/
theorem phi3Sol_ode (Q₀ t : ℝ) :
    deriv (phi3Sol Q₀) t + 3 * phi2Sol Q₀ t * phi3Sol Q₀ t = 0 := by
  rw [(hasDerivAt_phi3Sol Q₀ t).deriv, neg_add_cancel]

/-- Ray-centered ODE for $\phi^{(4)}$. -/
theorem hasDerivAt_phi4Sol {Q₀ : ℝ} (hQ₀ : 0 < Q₀) (t : ℝ) :
    HasDerivAt (phi4Sol Q₀)
      (-(4 * phi2Sol Q₀ t * phi4Sol Q₀ t + 3 * phi2Sol Q₀ t ^ 4 + 3 * phi3Sol Q₀ t ^ 2)) t := by
  have hnum : HasDerivAt (fun s : ℝ ↦ -3 * (s : ℂ)) (-3 : ℂ) t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-3 : ℂ)
  have hd := hnum.div ((hasDerivAt_qAddIt Q₀ t).fun_pow 4) (pow_ne_zero 4 (qAddIt_ne_zero hQ₀ t))
  convert hd using 1
  · ext s; simp [phi4Sol_def]
  · rw [phi2Sol_def, phi3Sol_def, phi4Sol_def, show (4 - 1 : ℕ) = 3 by norm_num]
    have hI5 : (Complex.I : ℂ) ^ 5 = Complex.I := by rw [pow_succ, Complex.I_pow_four, one_mul]
    field_simp [qAddIt_ne_zero hQ₀ t]
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero]
    push_cast; ring_nf; rw [Complex.I_pow_four, hI5]; ring

/-- Derivative form of the ray-centered ODE for $\phi^{(4)}$. -/
theorem phi4Sol_ode {Q₀ : ℝ} (hQ₀ : 0 < Q₀) (t : ℝ) :
    deriv (phi4Sol Q₀) t + 4 * phi2Sol Q₀ t * phi4Sol Q₀ t +
      3 * phi2Sol Q₀ t ^ 4 + 3 * phi3Sol Q₀ t ^ 2 = 0 := by
  rw [(hasDerivAt_phi4Sol hQ₀ t).deriv]; ring

/-- Ray-centered ODE for $A^{(0)}$: $\frac{d}{dt}A^{(0)} + \frac{1}{2} \phi^{(2)} A^{(0)} = 0$. -/
theorem hasDerivAt_a0Sol {Q₀ : ℝ} (hQ₀ : 0 < Q₀) (t : ℝ) :
    HasDerivAt (a0Sol Q₀) (-(1 / 2 * phi2Sol Q₀ t * a0Sol Q₀ t)) t := by
  have hd := (hasDerivAt_qAddIt_cpow hQ₀ (-(1 / 2 : ℂ)) t).const_mul ((Q₀ : ℂ) ^ (1 / 2 : ℂ))
  convert hd using 1
  · ext s; rw [a0Sol_def, Complex.cpow_neg, div_eq_mul_inv]
  · rw [phi2Sol_def, a0Sol_def]; have hz := qAddIt_ne_zero hQ₀ t
    rw [show -(1 / 2 : ℂ) - 1 = -(1 : ℂ) + -(1 / 2 : ℂ) by ring,
      Complex.cpow_add _ _ hz, Complex.cpow_neg_one, Complex.cpow_neg]
    field_simp [hz, cpow_ne_zero' hz (1 / 2 : ℂ)]

/-- Derivative form of the ray-centered ODE for $A^{(0)}$. -/
theorem a0Sol_ode {Q₀ : ℝ} (hQ₀ : 0 < Q₀) (t : ℝ) :
    deriv (a0Sol Q₀) t + 1 / 2 * phi2Sol Q₀ t * a0Sol Q₀ t = 0 := by
  rw [(hasDerivAt_a0Sol hQ₀ t).deriv, neg_add_cancel]

/-- Ray-centered ODE for $A^{(1)}$. -/
theorem hasDerivAt_a1Sol (Q₀ t : ℝ) :
    HasDerivAt (a1Sol Q₀)
      (-(3 / 2 * phi2Sol Q₀ t * a1Sol Q₀ t + 1 / 2 * phi3Sol Q₀ t * a0Sol Q₀ t)) t := by
  rw [show -(3 / 2 * phi2Sol Q₀ t * a1Sol Q₀ t + 1 / 2 * phi3Sol Q₀ t * a0Sol Q₀ t) = 0 by
    simp [a1Sol_def, phi3Sol_def]]
  exact hasDerivAt_const t 0

/-- Derivative form of the ray-centered ODE for $A^{(1)}$. -/
theorem a1Sol_ode (Q₀ t : ℝ) :
    deriv (a1Sol Q₀) t + 3 / 2 * phi2Sol Q₀ t * a1Sol Q₀ t +
      1 / 2 * phi3Sol Q₀ t * a0Sol Q₀ t = 0 := by
  rw [(hasDerivAt_a1Sol Q₀ t).deriv]; ring

/-- Ray-centered ODE for $A^{(2)}$. -/
theorem hasDerivAt_a2Sol {Q₀ : ℝ} (hQ₀ : 0 < Q₀) (t : ℝ) :
    HasDerivAt (a2Sol Q₀)
      (-(5 / 2 * phi2Sol Q₀ t * a2Sol Q₀ t + 2 * phi3Sol Q₀ t * a1Sol Q₀ t +
        1 / 2 * phi4Sol Q₀ t * a0Sol Q₀ t + 3 / 2 * phi2Sol Q₀ t ^ 3 * a0Sol Q₀ t)) t := by
  let c : ℂ := 3 * Complex.I * (Q₀ : ℂ) ^ (1 / 2 : ℂ) / 2
  have hd := ((Complex.ofRealCLM.hasDerivAt (x := t)).fun_mul
    (hasDerivAt_qAddIt_cpow hQ₀ (-(7 / 2 : ℂ)) t)).const_mul c
  convert hd using 1
  · ext s; simp [a2Sol_def, Complex.cpow_neg, c]; ring
  · rw [phi2Sol_def, phi3Sol_def, phi4Sol_def, a0Sol_def, a1Sol_def, a2Sol_def]
    let z : ℂ := (Q₀ : ℂ) + Complex.I * (t : ℂ); have hz := qAddIt_ne_zero hQ₀ t
    have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    change _ = c * (1 * z ^ (-(7 / 2 : ℂ)) +
      (t : ℂ) * (-(7 / 2 : ℂ) * z ^ (-(7 / 2 : ℂ) - 1) * Complex.I))
    rw [show -(7 / 2 : ℂ) - 1 = -(((4 : ℕ) : ℂ) + (1 / 2 : ℂ)) by norm_num, Complex.cpow_neg,
      Complex.cpow_neg, cpow_add_nat' hz,
      show (7 / 2 : ℂ) = ((3 : ℕ) : ℂ) + (1 / 2 : ℂ) by norm_num, cpow_add_nat' hz]
    dsimp only [c]; field_simp [hz, cpow_ne_zero' hz (1 / 2 : ℂ)]
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero]
    rw [hI3]; ring_nf; rw [Complex.I_sq]; ring

/-- Derivative form of the ray-centered ODE for $A^{(2)}$. -/
theorem a2Sol_ode {Q₀ : ℝ} (hQ₀ : 0 < Q₀) (t : ℝ) :
    deriv (a2Sol Q₀) t + 5 / 2 * phi2Sol Q₀ t * a2Sol Q₀ t +
      2 * phi3Sol Q₀ t * a1Sol Q₀ t + 1 / 2 * phi4Sol Q₀ t * a0Sol Q₀ t +
      3 / 2 * phi2Sol Q₀ t ^ 3 * a0Sol Q₀ t = 0 := by
  rw [(hasDerivAt_a2Sol hQ₀ t).deriv]; ring

end RayCenteredODEs

/-! ### 3. Constant-Coefficient Taylor Coefficients and Asymptotic Error Formulas -/

section ConstCoeffFormulas

/-- Closed-form second amplitude error coefficient $a_2(0)$ for $c \equiv 1$. -/
def constCoeffA2 (Q₀ yStar y0pp : ℝ) : ℂ :=
  Complex.I * (3 * (Q₀ : ℂ) ^ (1 / 2 : ℂ) * (yStar : ℂ) -
      2 * (Q₀ : ℂ) ^ (1 / 2 : ℂ) * ((Q₀ : ℂ) + Complex.I * (yStar : ℂ)) ^ 2 *
        (((1 - yStar * y0pp)⁻¹ : ℝ) : ℂ) * (y0pp : ℂ)) /
    (4 * ((Q₀ : ℂ) + Complex.I * (yStar : ℂ)) ^ (7 / 2 : ℂ))
/-- Definitional unfolding of `constCoeffA2`. -/
theorem constCoeffA2_def (Q₀ yStar y0pp : ℝ) :
    constCoeffA2 Q₀ yStar y0pp = Complex.I * (3 * (Q₀ : ℂ) ^ (1 / 2 : ℂ) * (yStar : ℂ) -
        2 * (Q₀ : ℂ) ^ (1 / 2 : ℂ) * ((Q₀ : ℂ) + Complex.I * (yStar : ℂ)) ^ 2 *
          (((1 - yStar * y0pp)⁻¹ : ℝ) : ℂ) * (y0pp : ℂ)) /
      (4 * ((Q₀ : ℂ) + Complex.I * (yStar : ℂ)) ^ (7 / 2 : ℂ)) := rfl

/-- Closed-form second phase error coefficient $b_2(0)$ for $c \equiv 1$. -/
def constCoeffB2 (Q₀ yStar y0pp : ℝ) : ℂ :=
  Complex.I * (((Q₀ ^ 2 + yStar ^ 2 : ℝ) : ℂ) * (-(yStar : ℂ) +
      4 * ((Q₀ : ℂ) + Complex.I * (yStar : ℂ)) ^ 2 *
        (((1 - yStar * y0pp)⁻¹ : ℝ) : ℂ) * (y0pp : ℂ))) /
    (8 * (Q₀ : ℂ) * ((Q₀ : ℂ) + Complex.I * (yStar : ℂ)) ^ 4)
/-- Definitional unfolding of `constCoeffB2`. -/
theorem constCoeffB2_def (Q₀ yStar y0pp : ℝ) :
    constCoeffB2 Q₀ yStar y0pp = Complex.I * (((Q₀ ^ 2 + yStar ^ 2 : ℝ) : ℂ) * (-(yStar : ℂ) +
        4 * ((Q₀ : ℂ) + Complex.I * (yStar : ℂ)) ^ 2 *
          (((1 - yStar * y0pp)⁻¹ : ℝ) : ℂ) * (y0pp : ℂ))) /
      (8 * (Q₀ : ℂ) * ((Q₀ : ℂ) + Complex.I * (yStar : ℂ)) ^ 4) := rfl

/-- Closed-form quadratic phase real coefficient $c_1(0)$ for $c \equiv 1$. -/
def constCoeffC1 (Q₀ yStar y0pp : ℝ) : ℝ :=
  (yStar + (Q₀ ^ 2 + yStar ^ 2) * (1 - yStar * y0pp)⁻¹ * y0pp) / (2 * Q₀)
/-- Definitional unfolding of `constCoeffC1`. -/
theorem constCoeffC1_def (Q₀ yStar y0pp : ℝ) : constCoeffC1 Q₀ yStar y0pp =
    (yStar + (Q₀ ^ 2 + yStar ^ 2) * (1 - yStar * y0pp)⁻¹ * y0pp) / (2 * Q₀) := rfl

/-- Closed-form central-ray amplitude $A(0, 0) = a^{(0)}(y^*)$. -/
def constCoeffA0 (Q₀ yStar : ℝ) : ℂ := a0Sol Q₀ yStar
/-- Definitional unfolding of `constCoeffA0`. -/
theorem constCoeffA0_def (Q₀ yStar : ℝ) : constCoeffA0 Q₀ yStar = a0Sol Q₀ yStar := rfl

/-- Closed-form local Gaussian beam width $\eta(0) = \sqrt{(Q_0^2 + {y^*}^2) / (\omega Q_0)}$. -/
def constCoeffBeamWidth (Q₀ yStar ω : ℝ) : ℝ := Real.sqrt ((Q₀ ^ 2 + yStar ^ 2) / (ω * Q₀))
/-- Definitional unfolding of `constCoeffBeamWidth`. -/
theorem constCoeffBeamWidth_def (Q₀ yStar ω : ℝ) :
    constCoeffBeamWidth Q₀ yStar ω = Real.sqrt ((Q₀ ^ 2 + yStar ^ 2) / (ω * Q₀)) := rfl

/-- Closed-form amplitude Gaussian-moment error term $e_{12}(0) = m'(0) a_2(0) d_2(c_1(0))$. -/
def constCoeffE12 (Q₀ yStar y0pp : ℝ) : ℂ :=
  (((1 - yStar * y0pp)⁻¹ : ℝ) : ℂ) * constCoeffA2 Q₀ yStar y0pp *
    gaussianMoment 2 (constCoeffC1 Q₀ yStar y0pp)
/-- Definitional unfolding of `constCoeffE12`. -/
theorem constCoeffE12_def (Q₀ yStar y0pp : ℝ) : constCoeffE12 Q₀ yStar y0pp =
    (((1 - yStar * y0pp)⁻¹ : ℝ) : ℂ) * constCoeffA2 Q₀ yStar y0pp *
      gaussianMoment 2 (constCoeffC1 Q₀ yStar y0pp) := rfl

/-- Closed-form phase Gaussian-moment error term $e_{22}(0) = m'(0) A(0, 0) b_2(0) d_4(c_1(0))$. -/
def constCoeffE22 (Q₀ yStar y0pp : ℝ) : ℂ :=
  (((1 - yStar * y0pp)⁻¹ : ℝ) : ℂ) * constCoeffA0 Q₀ yStar * constCoeffB2 Q₀ yStar y0pp *
    gaussianMoment 4 (constCoeffC1 Q₀ yStar y0pp)
/-- Definitional unfolding of `constCoeffE22`. -/
theorem constCoeffE22_def (Q₀ yStar y0pp : ℝ) : constCoeffE22 Q₀ yStar y0pp =
    (((1 - yStar * y0pp)⁻¹ : ℝ) : ℂ) * constCoeffA0 Q₀ yStar * constCoeffB2 Q₀ yStar y0pp *
      gaussianMoment 4 (constCoeffC1 Q₀ yStar y0pp) := rfl

/-- Exact leading Taylor error coefficient $C^*(0) = e^{i \omega y^*} (e_{12}(0) + e_{22}(0))$. -/
def constCoeffCStar (Q₀ yStar y0pp ω : ℝ) : ℂ :=
  Complex.exp (Complex.I * (ω : ℂ) * (yStar : ℂ)) *
    (constCoeffE12 Q₀ yStar y0pp + constCoeffE22 Q₀ yStar y0pp)
/-- Definitional unfolding of `constCoeffCStar`. -/
theorem constCoeffCStar_def (Q₀ yStar y0pp ω : ℝ) : constCoeffCStar Q₀ yStar y0pp ω =
    Complex.exp (Complex.I * (ω : ℂ) * (yStar : ℂ)) *
      (constCoeffE12 Q₀ yStar y0pp + constCoeffE22 Q₀ yStar y0pp) := rfl

/-- Exact straight-line leading constant $n_0 = 3 i \sqrt{2\pi} / 8$. -/
def constN0 : ℂ := 3 * Complex.I * (Real.sqrt (2 * Real.pi) : ℂ) / 8
/-- Definitional unfolding of `constN0`. -/
theorem constN0_def : constN0 = 3 * Complex.I * (Real.sqrt (2 * Real.pi) : ℂ) / 8 := rfl

/-- Exact small-$Q_0$ circle constant $n_1 = -3 i \sqrt{\pi} / (4 \sqrt{2})$. -/
def constN1 : ℂ := -3 * Complex.I * (Real.sqrt Real.pi : ℂ) / (4 * (Real.sqrt 2 : ℂ))
/-- Definitional unfolding of `constN1`. -/
theorem constN1_def :
    constN1 = -3 * Complex.I * (Real.sqrt Real.pi : ℂ) / (4 * (Real.sqrt 2 : ℂ)) := rfl

/-- Exact small-$Q_0$ circle constant $n_2 = -i \sqrt{2\pi}$. -/
def constN2 : ℂ := -Complex.I * (Real.sqrt (2 * Real.pi) : ℂ)
/-- Definitional unfolding of `constN2`. -/
theorem constN2_def : constN2 = -Complex.I * (Real.sqrt (2 * Real.pi) : ℂ) := rfl

/-- Exact small-$Q_0$ circle constant $n_3 = -9 i \sqrt{\pi} / (4 \sqrt{2})$. -/
def constN3 : ℂ := -9 * Complex.I * (Real.sqrt Real.pi : ℂ) / (4 * (Real.sqrt 2 : ℂ))
/-- Definitional unfolding of `constN3`. -/
theorem constN3_def :
    constN3 = -9 * Complex.I * (Real.sqrt Real.pi : ℂ) / (4 * (Real.sqrt 2 : ℂ)) := rfl

/-- Exact large-$Q_0$ circle constant $n_4 = (\sqrt{\pi} / 2) (1 - i)$. -/
def constN4 : ℂ := ((Real.sqrt Real.pi / 2 : ℝ) : ℂ) * (1 - Complex.I)
/-- Definitional unfolding of `constN4`. -/
theorem constN4_def : constN4 = ((Real.sqrt Real.pi / 2 : ℝ) : ℂ) * (1 - Complex.I) := rfl

/-- Derivation of `constCoeffA2` from `a2Sol`, `a0Sol`, and `phi2Sol` at `t = yStar`. -/
theorem constCoeffA2_eq_rayCentered {Q₀ yStar y0pp : ℝ} (hQ₀ : 0 < Q₀) :
    constCoeffA2 Q₀ yStar y0pp = a2Sol Q₀ yStar / 2 -
      (1 / 2 : ℂ) * a0Sol Q₀ yStar * phi2Sol Q₀ yStar *
        (((1 - yStar * y0pp)⁻¹ : ℝ) : ℂ) * (y0pp : ℂ) := by
  rw [constCoeffA2_def, a2Sol_def, a0Sol_def, phi2Sol_def]; have hz := qAddIt_ne_zero hQ₀ yStar
  rw [show (7 / 2 : ℂ) = ((3 : ℕ) : ℂ) + (1 / 2 : ℂ) by norm_num, cpow_add_nat' hz]
  field_simp [hz, cpow_ne_zero' hz (1 / 2 : ℂ)]; ring

/-- Derivation of `constCoeffB2` from `phi4Sol` and `phi2Sol` at `t = yStar`. -/
theorem constCoeffB2_eq_rayCentered {Q₀ yStar y0pp : ℝ} (hQ₀ : 0 < Q₀) :
    constCoeffB2 Q₀ yStar y0pp = Complex.I * (phi4Sol Q₀ yStar / 24 -
        (phi2Sol Q₀ yStar ^ 2 / 2) * (((1 - yStar * y0pp)⁻¹ : ℝ) : ℂ) * (y0pp : ℂ)) /
      ((phi2Sol Q₀ yStar).im : ℂ) := by
  rw [constCoeffB2_def, phi4Sol_def, phi2Sol_im, phi2Sol_def]; push_cast
  field_simp [qAddIt_ne_zero hQ₀ yStar, Complex.ofReal_ne_zero.mpr hQ₀.ne',
    Complex.ofReal_ne_zero.mpr (by positivity : 0 < Q₀ ^ 2 + yStar ^ 2).ne']
  rw [Complex.I_sq]; ring

/-- Derivation of `constCoeffC1` from `phi2Sol` at `t = yStar`. -/
theorem constCoeffC1_eq_rayCentered {Q₀ yStar y0pp : ℝ} (hQ₀ : 0 < Q₀) :
    constCoeffC1 Q₀ yStar y0pp =
      ((phi2Sol Q₀ yStar).re + (1 - yStar * y0pp)⁻¹ * y0pp) / (2 * (phi2Sol Q₀ yStar).im) := by
  rw [constCoeffC1_def, phi2Sol_re, phi2Sol_im]
  field_simp [hQ₀.ne', (by positivity : 0 < Q₀ ^ 2 + yStar ^ 2).ne']

/-- Derivation of `constCoeffBeamWidth` from `(phi2Sol Q₀ yStar).im` and `ω`. -/
theorem constCoeffBeamWidth_eq_rayCentered {Q₀ yStar ω : ℝ} (hQ₀ : 0 < Q₀) (hω : 0 < ω) :
    constCoeffBeamWidth Q₀ yStar ω = (Real.sqrt (ω * (phi2Sol Q₀ yStar).im))⁻¹ := by
  rw [constCoeffBeamWidth_def, phi2Sol_im, ← Real.sqrt_inv]
  congr 1; field_simp [hQ₀.ne', hω.ne', (by positivity : 0 < Q₀ ^ 2 + yStar ^ 2).ne']

private lemma sqrt_two_pi_cpow :
    (2 * Real.pi : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt (2 * Real.pi) : ℂ) := by
  rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow (by positivity), Real.sqrt_eq_rpow]

private lemma gaussianMoment_two (c₁ : ℝ) : gaussianMoment 2 c₁ =
    (Real.sqrt (2 * Real.pi) : ℂ) * (1 - 2 * Complex.I * (c₁ : ℂ)) ^ (-(3 / 2 : ℂ)) := by
  have hg := gaussianMoment_even 1 c₁
  rw [show Nat.doubleFactorial (2 * 1 - 1) = 1 from rfl,
    show -(((2 * 1 + 1 : ℕ) : ℂ) / 2) = -(3 / 2 : ℂ) by norm_num, sqrt_two_pi_cpow] at hg
  simpa only [Nat.cast_one, one_mul] using hg

private lemma gaussianMoment_four (c₁ : ℝ) : gaussianMoment 4 c₁ =
    3 * (Real.sqrt (2 * Real.pi) : ℂ) * (1 - 2 * Complex.I * (c₁ : ℂ)) ^ (-(5 / 2 : ℂ)) := by
  have hg := gaussianMoment_even 2 c₁
  rw [show Nat.doubleFactorial (2 * 2 - 1) = 3 from rfl,
    show -(((2 * 2 + 1 : ℕ) : ℂ) / 2) = -(5 / 2 : ℂ) by norm_num, sqrt_two_pi_cpow] at hg
  simpa only [Nat.cast_ofNat] using hg

private lemma ofReal_mul_cpow {a : ℝ} (ha : 0 < a) (w s : ℂ) (hw : w ≠ 0) :
    ((a : ℂ) * w) ^ s = (a : ℂ) ^ s * w ^ s := by
  have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero ha_c hw), Complex.cpow_def_of_ne_zero ha_c,
    Complex.cpow_def_of_ne_zero hw, Complex.log_ofReal_mul ha hw, Complex.ofReal_log ha.le,
    add_mul, Complex.exp_add]

private lemma cpow_div_ofReal {a : ℝ} (ha : 0 < a) (w s : ℂ) (hw : w ≠ 0) :
    (w / (a : ℂ)) ^ s = w ^ s / (a : ℂ) ^ s := by
  rw [div_eq_mul_inv, mul_comm, ← Complex.ofReal_inv, ofReal_mul_cpow (inv_pos.mpr ha) w s hw,
    Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg ha.le]; ring

private lemma ofReal_cpow_nat_add_half {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (x : ℂ) ^ (((n : ℕ) : ℂ) + 1 / 2) = (x : ℂ) ^ n * (Real.sqrt x : ℂ) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · have hne : ((n : ℂ) + 1 / 2 : ℂ) ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith
    rw [Complex.ofReal_zero, Complex.zero_cpow hne, Real.sqrt_zero, Complex.ofReal_zero, mul_zero]
  · rw [cpow_add_nat' (Complex.ofReal_ne_zero.mpr hx_pos.ne'),
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hx,
      Real.sqrt_eq_rpow]

private lemma ofReal_div_cpow_neg_nat_add_half {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    ((a / b : ℝ) : ℂ) ^ (-(((n : ℕ) : ℂ) + 1 / 2)) =
      (b : ℂ) ^ n * (Real.sqrt b : ℂ) / (a : ℂ) ^ (((n : ℕ) : ℂ) + 1 / 2) := by
  push_cast
  rw [cpow_div_ofReal hb (a : ℂ) _ (Complex.ofReal_ne_zero.mpr ha.ne'), Complex.cpow_neg,
    Complex.cpow_neg, div_inv_eq_mul, mul_comm, ofReal_cpow_nat_add_half hb.le n, div_eq_mul_inv]
  ring

private lemma qAdd_mul_qSub_cpow {Q₀ yStar : ℝ} (hQ₀ : 0 < Q₀) (r : ℝ) :
    (((Q₀ : ℂ) + Complex.I * (yStar : ℂ)) ^ (r : ℂ)) *
        (((Q₀ : ℂ) - Complex.I * (yStar : ℂ)) ^ (r : ℂ)) =
      ((Q₀ ^ 2 + yStar ^ 2 : ℝ) : ℂ) ^ (r : ℂ) := by
  let z : ℂ := (Q₀ : ℂ) + Complex.I * (yStar : ℂ)
  have hz_re : 0 < z.re := by dsimp only [z]; simp [hQ₀]
  have hz_arg : z.arg ≠ Real.pi := by
    linarith [abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz_re)), Real.pi_pos]
  have hns : Complex.normSq z = Q₀ ^ 2 + yStar ^ 2 := by
    rw [Complex.normSq_apply]; dsimp only [z]; simp; ring
  rw [show (Q₀ : ℂ) - Complex.I * (yStar : ℂ) = starRingEnd ℂ z from by
      simp [z, Complex.conj_ofReal, Complex.conj_I]; ring,
    show starRingEnd ℂ z ^ (r : ℂ) = starRingEnd ℂ (z ^ (r : ℂ)) by
      rw [Complex.conj_cpow z (r : ℂ) hz_arg, Complex.conj_ofReal],
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_cpow_real,
    ← Real.rpow_natCast (‖z‖ ^ r) 2, ← Real.rpow_mul (norm_nonneg z), mul_comm,
    Real.rpow_mul (norm_nonneg z), Real.rpow_natCast, ← Complex.normSq_eq_norm_sq,
    Complex.ofReal_cpow (Complex.normSq_nonneg z), hns]

/-- Non-vanishing of `constN0`. -/
theorem constN0_ne_zero : constN0 ≠ 0 := by
  rw [constN0_def]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')) (by norm_num)

/-- Exact straight-line ($y_0''(0) = 0$) cancellation identity for $e_{12}(0) + e_{22}(0)$. -/
theorem constCoeff_line_e12_add_e22 {Q₀ : ℝ} (hQ₀ : 0 < Q₀) (yStar : ℝ) :
    constCoeffE12 Q₀ yStar 0 + constCoeffE22 Q₀ yStar 0 = constN0 * (yStar : ℂ) * (Q₀ : ℂ) ^ 2 /
      (((Q₀ : ℂ) + Complex.I * (yStar : ℂ)) ^ 2 *
        ((Q₀ ^ 2 + yStar ^ 2 : ℝ) : ℂ) ^ (3 / 2 : ℂ)) := by
  rw [constCoeffE12_def, constCoeffE22_def, constCoeffA2_def, constCoeffA0_def, a0Sol_def,
    constCoeffB2_def, constCoeffC1_def, constN0_def,
    show (yStar + (Q₀ ^ 2 + yStar ^ 2) * (1 - yStar * 0)⁻¹ * 0) / (2 * Q₀) = yStar / (2 * Q₀)
      by simp, gaussianMoment_two, gaussianMoment_four]
  have hz_ne0 := qAddIt_ne_zero hQ₀ yStar
  set z : ℂ := (Q₀ : ℂ) + Complex.I * (yStar : ℂ)
  set zc : ℂ := (Q₀ : ℂ) - Complex.I * (yStar : ℂ); set r : ℝ := Q₀ ^ 2 + yStar ^ 2
  have hz_ne : z ≠ 0 := hz_ne0
  have hzc_ne : zc ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [zc] at this; linarith
  have hQ_ne : (Q₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hQ₀.ne'
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity : 0 < r).ne'
  have hzc_neg (k : ℝ) : (zc / (Q₀ : ℂ)) ^ (-(k : ℂ)) =
      (Q₀ : ℂ) ^ (k : ℂ) * z ^ (k : ℂ) / (r : ℂ) ^ (k : ℂ) := by
    rw [cpow_div_ofReal hQ₀ zc _ hzc_ne, Complex.cpow_neg, Complex.cpow_neg]
    have hmul := @qAdd_mul_qSub_cpow Q₀ yStar hQ₀ k
    change z ^ (k : ℂ) * zc ^ (k : ℂ) = (r : ℂ) ^ (k : ℂ) at hmul
    rw [← hmul]; field_simp [cpow_ne_zero' hQ_ne (k : ℂ), cpow_ne_zero' hzc_ne (k : ℂ)]
    rw [div_self (cpow_ne_zero' hz_ne (k : ℂ))]
  have hzc32 : (zc / (Q₀ : ℂ)) ^ (-(3 / 2 : ℂ)) =
      (Q₀ : ℂ) ^ (3 / 2 : ℂ) * z ^ (3 / 2 : ℂ) / (r : ℂ) ^ (3 / 2 : ℂ) := by
    simpa [show ((3 / 2 : ℝ) : ℂ) = 3 / 2 by push_cast; rfl] using hzc_neg (3 / 2)
  have hzc52 : (zc / (Q₀ : ℂ)) ^ (-(5 / 2 : ℂ)) =
      (Q₀ : ℂ) ^ (5 / 2 : ℂ) * z ^ (5 / 2 : ℂ) / (r : ℂ) ^ (5 / 2 : ℂ) := by
    simpa [show ((5 / 2 : ℝ) : ℂ) = 5 / 2 by push_cast; rfl] using hzc_neg (5 / 2)
  rw [show 1 - 2 * Complex.I * ((yStar / (2 * Q₀) : ℝ) : ℂ) = zc / (Q₀ : ℂ) by
      dsimp only [zc]; push_cast; field_simp [hQ_ne],
    hzc32, hzc52, show (((1 - yStar * 0)⁻¹ : ℝ) : ℂ) = 1 by simp, show ((0 : ℝ) : ℂ) = 0 by simp]
  simp only [mul_zero, sub_zero, one_mul, add_zero]
  have hQ32 : (Q₀ : ℂ) ^ (1 / 2 : ℂ) * (Q₀ : ℂ) ^ (3 / 2 : ℂ) = (Q₀ : ℂ) ^ 2 := by
    rw [← Complex.cpow_add _ _ hQ_ne, show (1 / 2 : ℂ) + (3 / 2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num,
      Complex.cpow_natCast]
  have hQ52 : (Q₀ : ℂ) ^ (1 / 2 : ℂ) * (Q₀ : ℂ) ^ (5 / 2 : ℂ) = (Q₀ : ℂ) ^ 3 := by
    rw [← Complex.cpow_add _ _ hQ_ne, show (1 / 2 : ℂ) + (5 / 2 : ℂ) = ((3 : ℕ) : ℂ) by norm_num,
      Complex.cpow_natCast]
  have hz92 : z ^ 4 * z ^ (1 / 2 : ℂ) = z ^ 2 * z ^ (5 / 2 : ℂ) := by
    rw [← Complex.cpow_natCast z 4, ← Complex.cpow_add _ _ hz_ne,
      show ((4 : ℕ) : ℂ) + (1 / 2 : ℂ) = ((2 : ℕ) : ℂ) + (5 / 2 : ℂ) by norm_num,
      cpow_add_nat' hz_ne]
  rw [show z ^ (7 / 2 : ℂ) = z ^ 2 * z ^ (3 / 2 : ℂ) by
      rw [show (7 / 2 : ℂ) = ((2 : ℕ) : ℂ) + (3 / 2 : ℂ) by norm_num, cpow_add_nat' hz_ne],
    show (r : ℂ) ^ (5 / 2 : ℂ) = (r : ℂ) * (r : ℂ) ^ (3 / 2 : ℂ) by
      rw [show (5 / 2 : ℂ) = ((1 : ℕ) : ℂ) + (3 / 2 : ℂ) by norm_num, cpow_add_nat' hr_ne, pow_one]]
  let N := Complex.I * (Real.sqrt (2 * Real.pi) : ℂ) * (yStar : ℂ) * (Q₀ : ℂ) ^ 2
  let D := 8 * (z ^ 2 * (r : ℂ) ^ (3 / 2 : ℂ))
  have hz2_ne : z ^ 2 ≠ 0 := pow_ne_zero 2 hz_ne
  have hz32_ne : z ^ (3 / 2 : ℂ) ≠ 0 := cpow_ne_zero' hz_ne (3 / 2 : ℂ)
  have hz52_ne : z ^ (5 / 2 : ℂ) ≠ 0 := cpow_ne_zero' hz_ne (5 / 2 : ℂ)
  have hr32_ne : (r : ℂ) ^ (3 / 2 : ℂ) ≠ 0 := cpow_ne_zero' hr_ne (3 / 2 : ℂ)
  refine (congrArg₂ (· + ·) (?_ : _ = 6 * N / D) (?_ : _ = (-3) * N / D)).trans ?_
  · calc _ = (3 * Complex.I * (Real.sqrt (2 * Real.pi) : ℂ) * (yStar : ℂ) *
          ((Q₀ : ℂ) ^ (1 / 2 : ℂ) * (Q₀ : ℂ) ^ (3 / 2 : ℂ)) * z ^ (3 / 2 : ℂ)) /
          (4 * z ^ 2 * z ^ (3 / 2 : ℂ) * (r : ℂ) ^ (3 / 2 : ℂ)) := by
            field_simp [hz2_ne, hz32_ne, hr32_ne]
      _ = _ := by
          rw [hQ32]; dsimp only [N, D]
          field_simp [hz2_ne, hz32_ne, hr32_ne]; ring
  · calc _ = (-3 * Complex.I * (Real.sqrt (2 * Real.pi) : ℂ) * (yStar : ℂ) *
          ((Q₀ : ℂ) ^ (1 / 2 : ℂ) * (Q₀ : ℂ) ^ (5 / 2 : ℂ)) * ((r : ℂ) * z ^ (5 / 2 : ℂ))) /
          (8 * (Q₀ : ℂ) * (r : ℂ) * (z ^ 4 * z ^ (1 / 2 : ℂ)) * (r : ℂ) ^ (3 / 2 : ℂ)) := by
            field_simp [hQ_ne, hr_ne, pow_ne_zero 4 hz_ne, cpow_ne_zero' hz_ne (1 / 2 : ℂ),
              hr32_ne]
      _ = _ := by
          rw [hQ52, hz92]; dsimp only [N, D]
          field_simp [hQ_ne, hr_ne, hz2_ne, hz52_ne, hr32_ne]
  · dsimp only [N, D]; field_simp [hz2_ne, hr32_ne]; ring

/-- Straight-line ($y_0''(0) = 0$) expression for `constCoeffCStar`. -/
theorem constCoeffCStar_line {Q₀ : ℝ} (hQ₀ : 0 < Q₀) (yStar ω : ℝ) :
    constCoeffCStar Q₀ yStar 0 ω =
      Complex.exp (Complex.I * (ω : ℂ) * (yStar : ℂ)) *
        (constN0 * (yStar : ℂ) * (Q₀ : ℂ) ^ 2 / (((Q₀ : ℂ) + Complex.I * (yStar : ℂ)) ^ 2 *
          ((Q₀ ^ 2 + yStar ^ 2 : ℝ) : ℂ) ^ (3 / 2 : ℂ))) := by
  rw [constCoeffCStar_def, constCoeff_line_e12_add_e22 hQ₀ yStar]

private lemma sqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'

private lemma cos_three_pi_div_four : Real.cos (3 * Real.pi / 4) = -1 / Real.sqrt 2 := by
  rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four,
    Real.sqrt_div_self]; ring

private lemma sin_three_pi_div_four : Real.sin (3 * Real.pi / 4) = 1 / Real.sqrt 2 := by
  rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four,
    Real.sqrt_div_self, one_div]

private lemma cpow_I_neg_three_halves :
    Complex.I ^ (-(3 / 2 : ℂ)) = -(1 + Complex.I) / (Real.sqrt 2 : ℂ) := by
  rw [Complex.cpow_def_of_ne_zero Complex.I_ne_zero, Complex.log_I,
    show (Real.pi / 2 * Complex.I) * -(3 / 2 : ℂ) =
      ((-3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    show (-3 * Real.pi / 4 : ℝ) = -(3 * Real.pi / 4) by ring, Real.cos_neg, Real.sin_neg,
    cos_three_pi_div_four, sin_three_pi_div_four]
  push_cast; field_simp [sqrt2_ne]; ring

private lemma cpow_I_neg_half :
    Complex.I ^ (-(1 / 2 : ℂ)) = (1 - Complex.I) / (Real.sqrt 2 : ℂ) := by
  rw [show -(1 / 2 : ℂ) = (1 : ℂ) + -(3 / 2 : ℂ) by norm_num,
    Complex.cpow_add _ _ Complex.I_ne_zero, Complex.cpow_one, cpow_I_neg_three_halves]
  field_simp [sqrt2_ne]; linear_combination -Complex.I_sq

private lemma cpow_I_seven_halves :
    Complex.I ^ (7 / 2 : ℂ) = (1 - Complex.I) / (Real.sqrt 2 : ℂ) := by
  have h4 : (Complex.I ^ 4 : ℂ) = 1 := by
    rw [show (4 : ℕ) = 2 + 2 by norm_num, pow_add, Complex.I_sq]; norm_num
  rw [show (7 / 2 : ℂ) = ((4 : ℕ) : ℂ) + -(1 / 2 : ℂ) by norm_num,
    cpow_add_nat' Complex.I_ne_zero, cpow_I_neg_half, h4, one_mul]

private lemma cpow_neg_I_neg_three_halves :
    (-Complex.I) ^ (-(3 / 2 : ℂ)) = (-1 + Complex.I) / (Real.sqrt 2 : ℂ) := by
  rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero), Complex.log_neg_I,
    show (-(Real.pi / 2) * Complex.I) * -(3 / 2 : ℂ) =
      ((3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_three_pi_div_four, sin_three_pi_div_four]
  push_cast; field_simp [sqrt2_ne]

private lemma cpow_neg_I_neg_five_halves :
    (-Complex.I) ^ (-(5 / 2 : ℂ)) = -(1 + Complex.I) / (Real.sqrt 2 : ℂ) := by
  rw [show -(5 / 2 : ℂ) = (-1 : ℂ) + -(3 / 2 : ℂ) by norm_num,
    Complex.cpow_add _ _ (neg_ne_zero.mpr Complex.I_ne_zero), Complex.cpow_neg_one, inv_neg,
    Complex.inv_I, neg_neg, cpow_neg_I_neg_three_halves]
  field_simp [sqrt2_ne]; linear_combination Complex.I_sq

private def circleRescaledAtZero (yStar Q₀ : ℝ) : ℂ :=
  let u : ℝ := 1 + yStar; let z : ℂ := (Q₀ : ℂ) + Complex.I * (yStar : ℂ)
  let v : ℂ := (Q₀ : ℂ) - Complex.I * ((yStar : ℂ) / (u : ℂ) - (Q₀ : ℂ) ^ 2 / (u : ℂ))
  (u : ℂ)⁻¹ * (Complex.I * (3 * (yStar : ℂ) + 2 * z ^ 2 / (u : ℂ)) / (4 * z ^ (7 / 2 : ℂ))) *
      ((Real.sqrt (2 * Real.pi) : ℂ) * v ^ (-(3 / 2 : ℂ))) +
    (u : ℂ)⁻¹ * (z ^ (-(1 / 2 : ℂ))) * (Complex.I * (((Q₀ ^ 2 + yStar ^ 2 : ℝ) : ℂ) *
        (-(yStar : ℂ) - 4 * z ^ 2 / (u : ℂ))) / (8 * z ^ 4)) *
      (3 * (Real.sqrt (2 * Real.pi) : ℂ) * v ^ (-(5 / 2 : ℂ)))

private lemma circleRescaledAtZero_eq {yStar : ℝ} (hyStar : 0 < yStar) {Q₀ : ℝ} (hQ₀ : 0 < Q₀) :
    (constCoeffE12 Q₀ yStar (-1) + constCoeffE22 Q₀ yStar (-1)) / (Q₀ : ℂ) ^ 2 =
      circleRescaledAtZero yStar Q₀ := by
  dsimp only [circleRescaledAtZero]
  rw [constCoeffE12_def, constCoeffE22_def, constCoeffA2_def, constCoeffA0_def, a0Sol_def,
    constCoeffB2_def, constCoeffC1_def, gaussianMoment_two, gaussianMoment_four]
  have hu_pos : 0 < 1 + yStar := by linarith
  have hu1 : (1 + (yStar : ℂ)) ≠ 0 := by exact_mod_cast hu_pos.ne'
  have hQ_ne : (Q₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hQ₀.ne'
  rw [show 1 - yStar * (-1 : ℝ) = 1 + yStar by ring]
  have hz_ne0 := qAddIt_ne_zero hQ₀ yStar
  set z : ℂ := (Q₀ : ℂ) + Complex.I * (yStar : ℂ)
  have hz_ne : z ≠ 0 := hz_ne0
  let v : ℂ := (Q₀ : ℂ) - Complex.I * ((yStar : ℂ) / ((1 + yStar : ℝ) : ℂ) -
    (Q₀ : ℂ) ^ 2 / ((1 + yStar : ℝ) : ℂ))
  have hv_re : v.re = Q₀ := by
    dsimp only [v]
    rw [show (yStar : ℂ) / ((1 + yStar : ℝ) : ℂ) - (Q₀ : ℂ) ^ 2 / ((1 + yStar : ℝ) : ℂ) =
      (((yStar - Q₀ ^ 2) / (1 + yStar) : ℝ) : ℂ) by push_cast; ring]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im]; ring
  have hv_ne : v ≠ 0 := fun h ↦ hQ₀.ne' (hv_re ▸ congrArg Complex.re h)
  have hv_neg (k : ℂ) : (v / (Q₀ : ℂ)) ^ (-k) = v ^ (-k) * (Q₀ : ℂ) ^ k := by
    rw [cpow_div_ofReal hQ₀ v _ hv_ne, Complex.cpow_neg, Complex.cpow_neg, div_inv_eq_mul]
  rw [show 1 - 2 * Complex.I * (((yStar + (Q₀ ^ 2 + yStar ^ 2) * (1 + yStar)⁻¹ * (-1)) /
      (2 * Q₀) : ℝ) : ℂ) = v / (Q₀ : ℂ) by
      simp only [v]; push_cast; field_simp [hQ_ne, hu1]; ring,
    hv_neg (3 / 2 : ℂ), hv_neg (5 / 2 : ℂ), Complex.cpow_neg z (1 / 2 : ℂ)]
  have hQ2_1 : (Q₀ : ℂ) ^ (1 / 2 : ℂ) * (Q₀ : ℂ) ^ (3 / 2 : ℂ) = (Q₀ : ℂ) ^ 2 := by
    rw [← Complex.cpow_add _ _ hQ_ne, show (1 / 2 : ℂ) + (3 / 2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num,
      Complex.cpow_natCast]
  have hQ2_2 : (Q₀ : ℂ) ^ (1 / 2 : ℂ) * (Q₀ : ℂ) ^ (5 / 2 : ℂ) = (Q₀ : ℂ) ^ 3 := by
    rw [← Complex.cpow_add _ _ hQ_ne, show (1 / 2 : ℂ) + (5 / 2 : ℂ) = ((3 : ℕ) : ℂ) by norm_num,
      Complex.cpow_natCast]
  push_cast; rw [add_div]; refine congrArg₂ (· + ·) ?_ ?_
  · calc _ = ((1 + (yStar : ℂ))⁻¹ * (Complex.I * (3 * (yStar : ℂ) + 2 * z ^ 2 / (1 + (yStar : ℂ))) /
          (4 * z ^ (7 / 2 : ℂ))) * ((Real.sqrt (2 * Real.pi) : ℂ) * v ^ (-(3 / 2 : ℂ)))) *
          (((Q₀ : ℂ) ^ (1 / 2 : ℂ) * (Q₀ : ℂ) ^ (3 / 2 : ℂ)) / (Q₀ : ℂ) ^ 2) := by
          dsimp only [v]; field_simp [hu1, cpow_ne_zero' hz_ne (7 / 2 : ℂ), hQ_ne]; ring
      _ = _ := by
          rw [hQ2_1, div_self (pow_ne_zero 2 hQ_ne), mul_one]; dsimp only [v]; push_cast; rfl
  · calc _ = ((1 + (yStar : ℂ))⁻¹ * (z ^ (1 / 2 : ℂ))⁻¹ * (Complex.I *
          (((Q₀ : ℂ) ^ 2 + (yStar : ℂ) ^ 2) * (-(yStar : ℂ) - 4 * z ^ 2 / (1 + (yStar : ℂ)))) /
          (8 * z ^ 4)) * (3 * (Real.sqrt (2 * Real.pi) : ℂ) * v ^ (-(5 / 2 : ℂ)))) *
          (((Q₀ : ℂ) ^ (1 / 2 : ℂ) * (Q₀ : ℂ) ^ (5 / 2 : ℂ)) / (Q₀ : ℂ) ^ 3) := by
          dsimp only [v]; push_cast
          field_simp [hu1, hz_ne, cpow_ne_zero' hz_ne (1 / 2 : ℂ), hQ_ne]; ring
      _ = _ := by
          rw [hQ2_2, div_self (pow_ne_zero 3 hQ_ne), mul_one]; dsimp only [v]; push_cast; rfl

private def circleRescaledAtTop (yStar eps : ℝ) : ℂ :=
  let u : ℝ := 1 + yStar; let w1 : ℂ := 1 + Complex.I * (yStar : ℂ) * (eps : ℂ)
  let w2 : ℂ :=
    Complex.I / (u : ℂ) + (eps : ℂ) - Complex.I * ((yStar : ℂ) / (u : ℂ)) * (eps : ℂ) ^ 2
  (u : ℂ)⁻¹ * (Complex.I * (3 * (yStar : ℂ) * (eps : ℂ) ^ 2 + 2 * w1 ^ 2 / (u : ℂ)) /
      (4 * w1 ^ (7 / 2 : ℂ))) * ((Real.sqrt (2 * Real.pi) : ℂ) * w2 ^ (-(3 / 2 : ℂ))) +
    (u : ℂ)⁻¹ * (w1 ^ (-(1 / 2 : ℂ))) * (Complex.I * ((1 + (yStar : ℂ) ^ 2 * (eps : ℂ) ^ 2) *
        (-(yStar : ℂ) * (eps : ℂ) ^ 2 - 4 * w1 ^ 2 / (u : ℂ))) / (8 * w1 ^ 4)) *
      (3 * (Real.sqrt (2 * Real.pi) : ℂ) * w2 ^ (-(5 / 2 : ℂ))) * (eps : ℂ)

private lemma circleRescaledAtTop_eq {yStar : ℝ} (hyStar : 0 < yStar) {Q₀ : ℝ} (hQ₀ : 0 < Q₀) :
    (constCoeffE12 Q₀ yStar (-1) + constCoeffE22 Q₀ yStar (-1)) * (Q₀ : ℂ) ^ (5 / 2 : ℂ) =
      circleRescaledAtTop yStar Q₀⁻¹ := by
  have hQ_ne : (Q₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hQ₀.ne'
  rw [← mul_div_cancel₀ (constCoeffE12 Q₀ yStar (-1) + constCoeffE22 Q₀ yStar (-1))
      (pow_ne_zero 2 hQ_ne), circleRescaledAtZero_eq hyStar hQ₀]
  dsimp only [circleRescaledAtZero, circleRescaledAtTop]
  have hu_pos : 0 < 1 + yStar := by linarith
  have hu1 : (1 + (yStar : ℂ)) ≠ 0 := by exact_mod_cast hu_pos.ne'
  let eps : ℝ := Q₀⁻¹
  let w1 : ℂ := 1 + Complex.I * (yStar : ℂ) * (eps : ℂ)
  let w2 : ℂ := Complex.I / ((1 + yStar : ℝ) : ℂ) + (eps : ℂ) -
    Complex.I * ((yStar : ℂ) / ((1 + yStar : ℝ) : ℂ)) * (eps : ℂ) ^ 2
  have hw1_ne : w1 ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [w1] at this
  have hw2_re : w2.re = Q₀⁻¹ := by
    dsimp only [w2, eps]
    rw [show Complex.I / ((1 + yStar : ℝ) : ℂ) = Complex.I * (((1 + yStar)⁻¹ : ℝ) : ℂ) by
        push_cast; ring,
      show Complex.I * ((yStar : ℂ) / ((1 + yStar : ℝ) : ℂ)) * ((Q₀⁻¹ : ℝ) : ℂ) ^ 2 =
        Complex.I * (((yStar / (1 + yStar) * (Q₀⁻¹) ^ 2 : ℝ) : ℂ)) by push_cast; ring]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  have hw2_ne : w2 ≠ 0 := fun h ↦ by
    have h0 : Q₀⁻¹ = 0 := by rw [← hw2_re, h, Complex.zero_re]
    exact (inv_pos.mpr hQ₀).ne' h0
  have hQ2_cpow (s : ℂ) : ((Q₀ ^ 2 : ℝ) : ℂ) ^ s = (Q₀ : ℂ) ^ (2 * s) := by
    rw [show ((Q₀ ^ 2 : ℝ) : ℂ) = (Q₀ : ℂ) * (Q₀ : ℂ) by push_cast; ring,
      ofReal_mul_cpow hQ₀ (Q₀ : ℂ) s hQ_ne, ← Complex.cpow_add _ _ hQ_ne, two_mul]
  rw [show (Q₀ : ℂ) + Complex.I * (yStar : ℂ) = (Q₀ : ℂ) * w1 by
      simp only [w1, eps, Complex.ofReal_inv]; field_simp [hQ_ne],
    show (Q₀ : ℂ) - Complex.I * ((yStar : ℂ) / ((1 + yStar : ℝ) : ℂ) -
      (Q₀ : ℂ) ^ 2 / ((1 + yStar : ℝ) : ℂ)) = ((Q₀ ^ 2 : ℝ) : ℂ) * w2 by
      simp only [w2, eps, Complex.ofReal_inv]; push_cast; field_simp [hQ_ne, hu1]; ring,
    ofReal_mul_cpow hQ₀ w1 (7 / 2 : ℂ) hw1_ne, ofReal_mul_cpow hQ₀ w1 (-(1 / 2 : ℂ)) hw1_ne,
    ofReal_mul_cpow (sq_pos_of_pos hQ₀) w2 (-(3 / 2 : ℂ)) hw2_ne,
    ofReal_mul_cpow (sq_pos_of_pos hQ₀) w2 (-(5 / 2 : ℂ)) hw2_ne, hQ2_cpow, hQ2_cpow]
  have hQ_p1 : (Q₀ : ℂ) ^ 2 * (Q₀ : ℂ) ^ (5 / 2 : ℂ) * (Q₀ : ℂ) ^ (2 * -(3 / 2 : ℂ)) *
      ((Q₀ : ℂ) ^ (7 / 2 : ℂ))⁻¹ = (Q₀ : ℂ) ^ (-2 : ℤ) := by
    rw [← Complex.cpow_natCast (Q₀ : ℂ) 2, ← Complex.cpow_neg, ← Complex.cpow_add _ _ hQ_ne,
      ← Complex.cpow_add _ _ hQ_ne, ← Complex.cpow_add _ _ hQ_ne,
      show ((2 : ℕ) : ℂ) + 5 / 2 + 2 * -(3 / 2) + -(7 / 2) = ((-2 : ℤ) : ℂ) by norm_num,
      Complex.cpow_intCast]
  have hQ_p2 : (Q₀ : ℂ) ^ 2 * (Q₀ : ℂ) ^ (5 / 2 : ℂ) * (Q₀ : ℂ) ^ (-(1 / 2 : ℂ)) *
      (Q₀ : ℂ) ^ (2 * -(5 / 2 : ℂ)) = (Q₀ : ℂ) ^ (-1 : ℤ) := by
    rw [← Complex.cpow_natCast (Q₀ : ℂ) 2, ← Complex.cpow_add _ _ hQ_ne,
      ← Complex.cpow_add _ _ hQ_ne, ← Complex.cpow_add _ _ hQ_ne,
      show ((2 : ℕ) : ℂ) + 5 / 2 + -(1 / 2) + 2 * -(5 / 2) = ((-1 : ℤ) : ℂ) by norm_num,
      Complex.cpow_intCast]
  have hw1_72 := cpow_ne_zero' hw1_ne (7 / 2 : ℂ)
  push_cast [eps]
  rw [mul_add, add_mul]
  refine congrArg₂ (· + ·) ?_ ?_
  · calc _ = ((1 + (yStar : ℂ))⁻¹ * (Complex.I * (3 * (yStar : ℂ) + 2 * ((Q₀ : ℂ) * w1) ^ 2 /
          (1 + (yStar : ℂ))) / (4 * w1 ^ (7 / 2 : ℂ))) * ((Real.sqrt (2 * Real.pi) : ℂ) *
          w2 ^ (-(3 / 2 : ℂ)))) * ((Q₀ : ℂ) ^ 2 * (Q₀ : ℂ) ^ (5 / 2 : ℂ) *
          (Q₀ : ℂ) ^ (2 * -(3 / 2 : ℂ)) * ((Q₀ : ℂ) ^ (7 / 2 : ℂ))⁻¹) := by
          field_simp [hu1, hw1_72, cpow_ne_zero' hQ_ne (7 / 2 : ℂ)]
      _ = _ := by
          rw [hQ_p1, show (-2 : ℤ) = -((2 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
          dsimp only [w1, w2, eps]; push_cast
          field_simp [hu1, hw1_72, hQ_ne]
  · calc _ = ((1 + (yStar : ℂ))⁻¹ * w1 ^ (-(1 / 2 : ℂ)) * (Complex.I * (((Q₀ : ℂ) ^ 2 +
            (yStar : ℂ) ^ 2) * (-(yStar : ℂ) - 4 * ((Q₀ : ℂ) * w1) ^ 2 / (1 + (yStar : ℂ)))) /
            (8 * ((Q₀ : ℂ) * w1) ^ 4)) * (3 * (Real.sqrt (2 * Real.pi) : ℂ) *
            w2 ^ (-(5 / 2 : ℂ)))) * ((Q₀ : ℂ) ^ 2 * (Q₀ : ℂ) ^ (5 / 2 : ℂ) *
          (Q₀ : ℂ) ^ (-(1 / 2 : ℂ)) * (Q₀ : ℂ) ^ (2 * -(5 / 2 : ℂ))) := by ring
      _ = _ := by
          rw [hQ_p2, zpow_neg_one]; dsimp only [w1, w2, eps]; push_cast
          field_simp [hu1, hw1_ne, hQ_ne]

private lemma circleRescaledAtTop_zero {yStar : ℝ} (hyStar : 0 < yStar) :
    circleRescaledAtTop yStar 0 = constN4 / (Real.sqrt (1 + yStar) : ℂ) := by
  dsimp only [circleRescaledAtTop]
  have hu_pos : 0 < 1 + yStar := by linarith
  simp only [Complex.ofReal_zero, mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0),
    one_pow, mul_one, Complex.one_cpow, zero_add, sub_zero]
  rw [show Complex.I / ((1 + yStar : ℝ) : ℂ) = (((1 + yStar)⁻¹ : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    ofReal_mul_cpow (inv_pos.mpr hu_pos) Complex.I _ Complex.I_ne_zero, Complex.ofReal_inv,
    Complex.inv_cpow_ofReal_nonneg hu_pos.le, Complex.cpow_neg ((1 + yStar : ℝ) : ℂ) (3 / 2 : ℂ),
    inv_inv, cpow_I_neg_three_halves, show (3 / 2 : ℂ) = ((1 : ℕ) : ℂ) + 1 / 2 by norm_num,
    ofReal_cpow_nat_add_half hu_pos.le 1, pow_one, Real.sqrt_mul (by norm_num) Real.pi, constN4_def]
  have hsu : (Real.sqrt (1 + yStar) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hu_pos).ne'
  have hu_sq : ((1 + yStar : ℝ) : ℂ) = (Real.sqrt (1 + yStar) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hu_pos.le]
  rw [hu_sq]; push_cast
  field_simp [sqrt2_ne, hsu]; linear_combination -4 * Complex.I_sq

private lemma differentiableAt_circleRescaledAtTop_zero {yStar : ℝ} (hyStar : 0 < yStar) :
    DifferentiableAt ℝ (circleRescaledAtTop yStar) 0 := by
  let u : ℝ := 1 + yStar; have hu_pos : 0 < u := by dsimp only [u]; linarith
  let w1Fn : ℝ → ℂ := fun eps ↦ 1 + Complex.I * (yStar : ℂ) * (eps : ℂ)
  let w2Fn : ℝ → ℂ := fun eps ↦
    Complex.I / (u : ℂ) + (eps : ℂ) - Complex.I * ((yStar : ℂ) / (u : ℂ)) * (eps : ℂ) ^ 2
  have hof : DifferentiableAt ℝ (fun eps : ℝ ↦ (eps : ℂ)) 0 := Complex.ofRealCLM.differentiableAt
  have hw1 : DifferentiableAt ℝ w1Fn 0 :=
    (differentiableAt_const _).add ((differentiableAt_const _).mul hof)
  have hw2 : DifferentiableAt ℝ w2Fn 0 :=
    ((differentiableAt_const _).add hof).sub ((differentiableAt_const _).mul (hof.pow 2))
  have hc1 (c : ℂ) : DifferentiableAt ℝ (fun eps : ℝ ↦ w1Fn eps ^ c) 0 :=
    ((Complex.hasStrictDerivAt_cpow_const
      (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [w1Fn])))).hasDerivAt.scomp 0
      hw1.hasDerivAt).differentiableAt
  have hw2_im : 0 < (w2Fn 0).im := by
    dsimp only [w2Fn]
    simp only [Complex.ofReal_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero, add_zero]
    rw [show Complex.I / (u : ℂ) = Complex.I * (((u⁻¹ : ℝ) : ℂ)) by push_cast; ring,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    linarith [inv_pos.mpr hu_pos]
  have hs2 : w2Fn 0 ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hw2_im.ne')
  have hc2 (c : ℂ) : DifferentiableAt ℝ (fun eps : ℝ ↦ w2Fn eps ^ c) 0 :=
    ((Complex.hasStrictDerivAt_cpow_const hs2).hasDerivAt.scomp 0
      hw2.hasDerivAt).differentiableAt
  let num1 : ℝ → ℂ := fun eps ↦
    Complex.I * (3 * (yStar : ℂ) * (eps : ℂ) ^ 2 + 2 * w1Fn eps ^ 2 / (u : ℂ))
  let den1 : ℝ → ℂ := fun eps ↦ 4 * w1Fn eps ^ (7 / 2 : ℂ)
  let term1 : ℝ → ℂ := fun eps ↦
    (u : ℂ)⁻¹ * (num1 eps / den1 eps) * ((Real.sqrt (2 * Real.pi) : ℂ) * w2Fn eps ^ (-(3 / 2 : ℂ)))
  let num2 : ℝ → ℂ := fun eps ↦ Complex.I * ((1 + (yStar : ℂ) ^ 2 * (eps : ℂ) ^ 2) *
    (-(yStar : ℂ) * (eps : ℂ) ^ 2 - 4 * w1Fn eps ^ 2 / (u : ℂ)))
  let den2 : ℝ → ℂ := fun eps ↦ 8 * w1Fn eps ^ 4
  let term2 : ℝ → ℂ := fun eps ↦
    (u : ℂ)⁻¹ * w1Fn eps ^ (-(1 / 2 : ℂ)) * (num2 eps / den2 eps) *
      (3 * (Real.sqrt (2 * Real.pi) : ℂ) * w2Fn eps ^ (-(5 / 2 : ℂ))) * (eps : ℂ)
  have hnum1 : DifferentiableAt ℝ num1 0 :=
    (differentiableAt_const _).mul (((differentiableAt_const _).mul (hof.pow 2)).add
      (((differentiableAt_const _).mul (hw1.pow 2)).div_const _))
  have hden1 : DifferentiableAt ℝ den1 0 := (differentiableAt_const _).mul (hc1 (7 / 2 : ℂ))
  have hnum2 : DifferentiableAt ℝ num2 0 :=
    (differentiableAt_const _).mul
      (((differentiableAt_const _).add ((differentiableAt_const _).mul (hof.pow 2))).mul
        (((differentiableAt_const _).mul (hof.pow 2)).sub
          (((differentiableAt_const _).mul (hw1.pow 2)).div_const _)))
  have hden2 : DifferentiableAt ℝ den2 0 := (differentiableAt_const _).mul (hw1.pow 4)
  have hterm1 : DifferentiableAt ℝ term1 0 :=
    ((differentiableAt_const _).mul (hnum1.div hden1 (by simp [den1, w1Fn]))).mul
      ((differentiableAt_const _).mul (hc2 (-(3 / 2 : ℂ))))
  have hterm2 : DifferentiableAt ℝ term2 0 :=
    ((((differentiableAt_const _).mul (hc1 (-(1 / 2 : ℂ)))).mul
      (hnum2.div hden2 (by simp [den2, w1Fn]))).mul
      ((differentiableAt_const _).mul (hc2 (-(5 / 2 : ℂ))))).mul hof
  change DifferentiableAt ℝ (fun eps ↦ term1 eps + term2 eps) 0
  exact hterm1.add hterm2

/-- Large-$Q_0$ asymptotic limit of $e_{12}(0) + e_{22}(0)$ in the curved case $y_0''(0) = -1$. -/
theorem constCoeff_circle_tendsto_atTop {yStar : ℝ} (hyStar : 0 < yStar) :
    Filter.Tendsto (fun Q₀ : ℝ ↦
        (constCoeffE12 Q₀ yStar (-1) + constCoeffE22 Q₀ yStar (-1)) * (Q₀ : ℂ) ^ (5 / 2 : ℂ))
      Filter.atTop (𝓝 (constN4 / (Real.sqrt (1 + yStar) : ℂ))) := by
  have ht : Filter.Tendsto (fun Q₀ : ℝ ↦ circleRescaledAtTop yStar Q₀⁻¹)
      Filter.atTop (𝓝 (constN4 / (Real.sqrt (1 + yStar) : ℂ))) := by
    rw [← circleRescaledAtTop_zero hyStar]
    exact (differentiableAt_circleRescaledAtTop_zero hyStar).continuousAt.tendsto.comp
      tendsto_inv_atTop_zero
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Q₀ hQ₀
  exact (circleRescaledAtTop_eq hyStar hQ₀).symm

/-- Explicit $O(Q_0^{-7/2})$ large-$Q_0$ remainder bound in the curved case $y_0''(0) = -1$. -/
theorem constCoeff_circle_large_Q0_remainder {yStar : ℝ} (hyStar : 0 < yStar) :
    ∃ R > 0, ∃ C > 0, ∀ Q₀ : ℝ, R ≤ Q₀ →
      ‖(constCoeffE12 Q₀ yStar (-1) + constCoeffE22 Q₀ yStar (-1)) -
          (constN4 / (Real.sqrt (1 + yStar) : ℂ)) * (Q₀ : ℂ) ^ (-(5 / 2 : ℂ))‖ ≤
        C * Q₀ ^ (-(7 / 2 : ℝ)) := by
  obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp
    (differentiableAt_circleRescaledAtTop_zero hyStar).isBigO_sub
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp (tendsto_inv_atTop_zero.eventually hc)
  refine ⟨max R₀ 1, by positivity, max c 1, by positivity, fun Q₀ hQ₀ ↦ ?_⟩
  have hQ₀_pos : 0 < Q₀ := lt_of_lt_of_le (by positivity) ((le_max_right R₀ 1).trans hQ₀)
  have hbound : ‖circleRescaledAtTop yStar Q₀⁻¹ - circleRescaledAtTop yStar 0‖ ≤
      max c 1 * Q₀⁻¹ := by
    have h1 := hR₀ Q₀ ((le_max_left R₀ 1).trans hQ₀)
    simp only [sub_zero, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hQ₀_pos)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left c 1) (inv_nonneg.mpr hQ₀_pos.le))
  rw [show (constCoeffE12 Q₀ yStar (-1) + constCoeffE22 Q₀ yStar (-1)) -
      (constN4 / (Real.sqrt (1 + yStar) : ℂ)) * (Q₀ : ℂ) ^ (-(5 / 2 : ℂ)) =
      (circleRescaledAtTop yStar Q₀⁻¹ - circleRescaledAtTop yStar 0) * (Q₀ : ℂ) ^ (-(5 / 2 : ℂ))
      by rw [circleRescaledAtTop_zero hyStar, ← circleRescaledAtTop_eq hyStar hQ₀_pos, sub_mul,
          mul_assoc, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hQ₀_pos.ne')]; simp,
    norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hQ₀_pos]
  norm_num; calc _ ≤ (max c 1 * Q₀⁻¹) * Q₀ ^ (-(5 / 2 : ℝ)) := by gcongr
    _ = max c 1 * Q₀ ^ (-(7 / 2 : ℝ)) := by
        rw [mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hQ₀_pos]; norm_num

private lemma circleRescaledAtZero_zero {yStar : ℝ} (hyStar : 0 < yStar) :
    circleRescaledAtZero yStar 0 =
      (constN1 + constN2 * (yStar : ℂ) + constN3 * (yStar : ℂ) ^ 2) /
        ((yStar : ℂ) ^ 4 * (Real.sqrt (1 + yStar) : ℂ)) := by
  dsimp only [circleRescaledAtZero]; let u : ℝ := 1 + yStar
  have hu_pos : 0 < u := by dsimp only [u]; linarith
  have hy_ne : (yStar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hyStar.ne'
  simp only [Complex.ofReal_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, sub_zero, zero_sub]
  rw [mul_comm Complex.I (yStar : ℂ),
    show -(Complex.I * ((yStar : ℂ) / (u : ℂ))) = ((yStar / u : ℝ) : ℂ) * (-Complex.I) by
      push_cast; ring,
    ofReal_mul_cpow hyStar Complex.I (7 / 2 : ℂ) Complex.I_ne_zero,
    ofReal_mul_cpow hyStar Complex.I (-(1 / 2 : ℂ)) Complex.I_ne_zero,
    ofReal_mul_cpow (div_pos hyStar hu_pos) (-Complex.I) (-(3 / 2 : ℂ))
      (neg_ne_zero.mpr Complex.I_ne_zero),
    ofReal_mul_cpow (div_pos hyStar hu_pos) (-Complex.I) (-(5 / 2 : ℂ))
      (neg_ne_zero.mpr Complex.I_ne_zero),
    cpow_I_seven_halves, cpow_I_neg_half, cpow_neg_I_neg_three_halves, cpow_neg_I_neg_five_halves,
    show -(3 / 2 : ℂ) = -(((1 : ℕ) : ℂ) + 1 / 2) by norm_num,
    show -(5 / 2 : ℂ) = -(((2 : ℕ) : ℂ) + 1 / 2) by norm_num,
    ofReal_div_cpow_neg_nat_add_half hyStar hu_pos 1,
    ofReal_div_cpow_neg_nat_add_half hyStar hu_pos 2, pow_one,
    show ((yStar : ℂ) * Complex.I) ^ 2 = -((yStar : ℂ) ^ 2) by rw [mul_pow, Complex.I_sq]; ring,
    show ((yStar : ℂ) * Complex.I) ^ 4 = (yStar : ℂ) ^ 4 by
      rw [mul_pow, show (Complex.I : ℂ) ^ 4 = 1 by
        rw [show (4 : ℕ) = 2 + 2 by norm_num, pow_add, Complex.I_sq]; norm_num, mul_one],
    Real.sqrt_mul (by norm_num) Real.pi, constN1_def, constN2_def, constN3_def]
  have hsu : (Real.sqrt (1 + yStar) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hu_pos).ne'
  have hs2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hu_sq : 1 + (yStar : ℂ) = (Real.sqrt (1 + yStar) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hu_pos.le]; dsimp only [u]; push_cast; rfl
  have hu1 : 1 + (yStar : ℂ) ≠ 0 := by exact_mod_cast hu_pos.ne'
  have h1mI : (1 - Complex.I : ℂ) ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this
  have hy5 : (yStar : ℂ) ^ (7 / 2 : ℂ) * (yStar : ℂ) ^ (((1 : ℕ) : ℂ) + 1 / 2) =
      (yStar : ℂ) ^ 5 := by
    rw [← Complex.cpow_add _ _ hy_ne, show (7 / 2 : ℂ) + (((1 : ℕ) : ℂ) + 1 / 2) =
      ((5 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
  have hy3 : (yStar : ℂ) ^ (-(1 / 2 : ℂ)) / (yStar : ℂ) ^ (((2 : ℕ) : ℂ) + 1 / 2) =
      ((yStar : ℂ) ^ 3)⁻¹ := by
    rw [div_eq_mul_inv, ← Complex.cpow_neg, ← Complex.cpow_add _ _ hy_ne,
      show -(1 / 2 : ℂ) + -(((2 : ℕ) : ℂ) + 1 / 2) = ((-3 : ℤ) : ℂ) by norm_num,
      Complex.cpow_intCast, show (-3 : ℤ) = -((3 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
  dsimp only [u]; push_cast; push_cast at hy5 hy3
  let D := 4 * (Real.sqrt 2 : ℂ) * (yStar : ℂ) ^ 4 * (Real.sqrt (1 + yStar) : ℂ)
  let K := Complex.I * (Real.sqrt Real.pi : ℂ)
  trans ((-2 * K * (3 + (yStar : ℂ))) / D +
    (-3 * K * (-1 + 3 * (yStar : ℂ)) * (1 + (yStar : ℂ))) / D)
  · refine congrArg₂ (· + ·) ?_ ?_
    · rw [show 3 * (yStar : ℂ) + 2 * -((yStar : ℂ) ^ 2) / (1 + (yStar : ℂ)) = (yStar : ℂ) *
          (3 + (yStar : ℂ)) / (1 + (yStar : ℂ)) by field_simp [hu1]; ring,
        show (-1 + Complex.I : ℂ) = -(1 - Complex.I) by ring]
      calc _ = (K * (Real.sqrt 2 : ℂ) * (yStar : ℂ) * (3 + (yStar : ℂ)) *
            (Real.sqrt (1 + yStar) : ℂ) * -(1 - Complex.I)) /
            (4 * ((yStar : ℂ) ^ (7 / 2 : ℂ) * (yStar : ℂ) ^ ((1 : ℂ) + 1 / 2)) *
              (1 + (yStar : ℂ)) * (1 - Complex.I)) := by
            dsimp only [K]
            field_simp [hu1, cpow_ne_zero' hy_ne (7 / 2 : ℂ),
              cpow_ne_zero' hy_ne ((1 : ℂ) + 1 / 2), sqrt2_ne, h1mI]
        _ = _ := by
            rw [hy5, hu_sq]
            dsimp only [K, D]
            field_simp [hy_ne, hsu, sqrt2_ne, h1mI]
            ring_nf; rw [hs2_sq]; ring
    · rw [show -(yStar : ℂ) - 4 * -((yStar : ℂ) ^ 2) / (1 + (yStar : ℂ)) = (yStar : ℂ) *
          (-1 + 3 * (yStar : ℂ)) / (1 + (yStar : ℂ)) by field_simp [hu1]; ring]
      calc _ = ((yStar : ℂ) ^ (-(1 / 2 : ℂ)) / (yStar : ℂ) ^ ((2 : ℂ) + 1 / 2)) *
            (3 * K * (Real.sqrt (1 + yStar) : ℂ) * ((1 - Complex.I) * -(1 + Complex.I)) *
              (yStar : ℂ) ^ 3 * (-1 + 3 * (yStar : ℂ))) /
            (8 * (Real.sqrt 2 : ℂ) * (yStar : ℂ) ^ 4) := by
            dsimp only [K]
            field_simp [hu1, hy_ne, sqrt2_ne, cpow_ne_zero' hy_ne ((2 : ℂ) + 1 / 2)]
        _ = _ := by
            rw [hy3, show (1 - Complex.I : ℂ) * -(1 + Complex.I) = -2 by
              linear_combination Complex.I_sq, hu_sq]
            dsimp only [K, D]; field_simp [hy_ne, hsu, sqrt2_ne]; ring
  · dsimp only [K, D]; field_simp [sqrt2_ne, hy_ne, hsu]
    rw [Real.sqrt_mul (by norm_num) Real.pi, Complex.ofReal_mul]
    ring_nf; rw [hs2_sq]; ring

private lemma differentiableAt_circleRescaledAtZero_zero {yStar : ℝ} (hyStar : 0 < yStar) :
    DifferentiableAt ℝ (circleRescaledAtZero yStar) 0 := by
  let u : ℝ := 1 + yStar; have hu_pos : 0 < u := by dsimp only [u]; linarith
  let zFn : ℝ → ℂ := fun Q₀ ↦ (Q₀ : ℂ) + Complex.I * (yStar : ℂ)
  let vFn : ℝ → ℂ := fun Q₀ ↦
    (Q₀ : ℂ) - Complex.I * ((yStar : ℂ) / (u : ℂ) - (Q₀ : ℂ) ^ 2 / (u : ℂ))
  have hof : DifferentiableAt ℝ (fun Q₀ : ℝ ↦ (Q₀ : ℂ)) 0 := Complex.ofRealCLM.differentiableAt
  have hz : DifferentiableAt ℝ zFn 0 := hof.add (differentiableAt_const _)
  have hv : DifferentiableAt ℝ vFn 0 :=
    hof.sub ((differentiableAt_const _).mul
      ((differentiableAt_const _).sub ((hof.pow 2).div_const _)))
  have hzs : zFn 0 ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [zFn, hyStar.ne']))
  have hv0_im : (vFn 0).im = -(yStar / u) := by
    dsimp only [vFn]
    simp only [Complex.ofReal_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero, zero_sub]
    rw [show -(Complex.I * ((yStar : ℂ) / (u : ℂ))) = Complex.I * ((-(yStar / u) : ℝ) : ℂ) by
        push_cast; ring,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hvs_ne : (vFn 0).im ≠ 0 := by
    rw [hv0_im]; exact neg_ne_zero.mpr (div_ne_zero hyStar.ne' hu_pos.ne')
  have hvs : vFn 0 ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hvs_ne)
  have hz0 : zFn 0 ≠ 0 := Complex.slitPlane_ne_zero hzs
  have hcz (c : ℂ) : DifferentiableAt ℝ (fun Q₀ ↦ zFn Q₀ ^ c) 0 :=
    ((Complex.hasStrictDerivAt_cpow_const hzs).hasDerivAt.scomp 0 hz.hasDerivAt).differentiableAt
  have hcv (c : ℂ) : DifferentiableAt ℝ (fun Q₀ ↦ vFn Q₀ ^ c) 0 :=
    ((Complex.hasStrictDerivAt_cpow_const hvs).hasDerivAt.scomp 0 hv.hasDerivAt).differentiableAt
  have hq : DifferentiableAt ℝ (fun Q₀ : ℝ ↦ ((Q₀ ^ 2 + yStar ^ 2 : ℝ) : ℂ)) 0 :=
    Complex.ofRealCLM.differentiableAt.comp 0
      ((differentiableAt_id.pow 2).add (differentiableAt_const _))
  let num1 : ℝ → ℂ := fun Q₀ ↦ Complex.I * (3 * (yStar : ℂ) + 2 * zFn Q₀ ^ 2 / (u : ℂ))
  let den1 : ℝ → ℂ := fun Q₀ ↦ 4 * zFn Q₀ ^ (7 / 2 : ℂ)
  let term1 : ℝ → ℂ := fun Q₀ ↦ (u : ℂ)⁻¹ * (num1 Q₀ / den1 Q₀) *
    ((Real.sqrt (2 * Real.pi) : ℂ) * vFn Q₀ ^ (-(3 / 2 : ℂ)))
  let num2 : ℝ → ℂ := fun Q₀ ↦ Complex.I * (((Q₀ ^ 2 + yStar ^ 2 : ℝ) : ℂ) *
    (-(yStar : ℂ) - 4 * zFn Q₀ ^ 2 / (u : ℂ)))
  let den2 : ℝ → ℂ := fun Q₀ ↦ 8 * zFn Q₀ ^ 4
  let term2 : ℝ → ℂ := fun Q₀ ↦ (u : ℂ)⁻¹ * zFn Q₀ ^ (-(1 / 2 : ℂ)) * (num2 Q₀ / den2 Q₀) *
    (3 * (Real.sqrt (2 * Real.pi) : ℂ) * vFn Q₀ ^ (-(5 / 2 : ℂ)))
  have hnum1 : DifferentiableAt ℝ num1 0 :=
    (differentiableAt_const _).mul ((differentiableAt_const _).add
      (((differentiableAt_const _).mul (hz.pow 2)).div_const _))
  have hden1 : DifferentiableAt ℝ den1 0 := (differentiableAt_const _).mul (hcz (7 / 2 : ℂ))
  have hden1_ne : den1 0 ≠ 0 := mul_ne_zero (by norm_num) (cpow_ne_zero' hz0 (7 / 2 : ℂ))
  have hnum2 : DifferentiableAt ℝ num2 0 :=
    (differentiableAt_const _).mul (hq.mul ((differentiableAt_const _).sub
      (((differentiableAt_const _).mul (hz.pow 2)).div_const _)))
  have hden2 : DifferentiableAt ℝ den2 0 := (differentiableAt_const _).mul (hz.pow 4)
  have hden2_ne : den2 0 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 4 hz0)
  have hterm1 : DifferentiableAt ℝ term1 0 :=
    ((differentiableAt_const _).mul (hnum1.div hden1 hden1_ne)).mul
      ((differentiableAt_const _).mul (hcv (-(3 / 2 : ℂ))))
  have hterm2 : DifferentiableAt ℝ term2 0 :=
    (((differentiableAt_const _).mul (hcz (-(1 / 2 : ℂ)))).mul
      (hnum2.div hden2 hden2_ne)).mul ((differentiableAt_const _).mul (hcv (-(5 / 2 : ℂ))))
  change DifferentiableAt ℝ (fun Q₀ ↦ term1 Q₀ + term2 Q₀) 0
  exact hterm1.add hterm2

/-- Small-$Q_0$ asymptotic limit of $e_{12}(0) + e_{22}(0)$ in the curved case $y_0''(0) = -1$. -/
theorem constCoeff_circle_tendsto_zero {yStar : ℝ} (hyStar : 0 < yStar) :
    Filter.Tendsto
      (fun Q₀ : ℝ ↦ (constCoeffE12 Q₀ yStar (-1) + constCoeffE22 Q₀ yStar (-1)) /
        (Q₀ : ℂ) ^ 2) (𝓝[>] 0)
      (𝓝 ((constN1 + constN2 * (yStar : ℂ) + constN3 * (yStar : ℂ) ^ 2) /
        ((yStar : ℂ) ^ 4 * (Real.sqrt (1 + yStar) : ℂ)))) := by
  have ht : Filter.Tendsto (circleRescaledAtZero yStar) (𝓝[>] 0)
      (𝓝 ((constN1 + constN2 * (yStar : ℂ) + constN3 * (yStar : ℂ) ^ 2) /
        ((yStar : ℂ) ^ 4 * (Real.sqrt (1 + yStar) : ℂ)))) := by
    rw [← circleRescaledAtZero_zero hyStar]
    exact (differentiableAt_circleRescaledAtZero_zero
      hyStar).continuousAt.continuousWithinAt.tendsto
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Q₀ hQ₀
  exact (circleRescaledAtZero_eq hyStar hQ₀).symm

/-- Explicit $O(Q_0^3)$ small-$Q_0$ remainder bound in the curved case $y_0''(0) = -1$. -/
theorem constCoeff_circle_small_Q0_remainder {yStar : ℝ} (hyStar : 0 < yStar) :
    ∃ R > 0, ∃ C > 0, ∀ Q₀ : ℝ, 0 < Q₀ → Q₀ ≤ R →
      ‖(constCoeffE12 Q₀ yStar (-1) + constCoeffE22 Q₀ yStar (-1)) -
          ((constN1 + constN2 * (yStar : ℂ) + constN3 * (yStar : ℂ) ^ 2) /
            ((yStar : ℂ) ^ 4 * (Real.sqrt (1 + yStar) : ℂ))) * (Q₀ : ℂ) ^ 2‖ ≤
        C * Q₀ ^ 3 := by
  obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp
    (differentiableAt_circleRescaledAtZero_zero hyStar).isBigO_sub
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hc
  refine ⟨r / 2, half_pos hr_pos, max c 1, by positivity, fun Q₀ hQ₀ hQ₀_le ↦ ?_⟩
  have hdist : dist Q₀ 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hQ₀]; exact hQ₀_le.trans_lt (half_lt_self hr_pos)
  have hbound : ‖circleRescaledAtZero yStar Q₀ - circleRescaledAtZero yStar 0‖ ≤
      max c 1 * Q₀ := by
    have h1 := hr hdist
    simp only [sub_zero, Real.norm_eq_abs, abs_of_pos hQ₀] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left c 1) hQ₀.le)
  have hQ_ne : (Q₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hQ₀.ne'
  rw [show (constCoeffE12 Q₀ yStar (-1) + constCoeffE22 Q₀ yStar (-1)) -
      ((constN1 + constN2 * (yStar : ℂ) + constN3 * (yStar : ℂ) ^ 2) /
        ((yStar : ℂ) ^ 4 * (Real.sqrt (1 + yStar) : ℂ))) * (Q₀ : ℂ) ^ 2 =
      (circleRescaledAtZero yStar Q₀ - circleRescaledAtZero yStar 0) * (Q₀ : ℂ) ^ 2 by
        rw [circleRescaledAtZero_zero hyStar, ← circleRescaledAtZero_eq hyStar hQ₀, sub_mul,
          div_mul_cancel₀ _ (pow_ne_zero 2 hQ_ne)],
    norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hQ₀]
  calc ‖circleRescaledAtZero yStar Q₀ - circleRescaledAtZero yStar 0‖ * Q₀ ^ 2
      ≤ (max c 1 * Q₀) * Q₀ ^ 2 := by gcongr
    _ = max c 1 * Q₀ ^ 3 := by ring

end ConstCoeffFormulas

end Papers.arxiv_0908_3416
