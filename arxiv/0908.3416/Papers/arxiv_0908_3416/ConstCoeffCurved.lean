module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Motamed, Olof Runborg, "Taylor
   Expansion and Discretization Errors in Gaussian Beam Superposition", arXiv:0908.3416v2,
   https://arxiv.org/abs/0908.3416. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_0908_3416.ConstCoeff
public import Papers.arxiv_0908_3416.Prelims
public import Papers.arxiv_0908_3416.Setup
public import Papers.arxiv_0908_3416.TaylorBounds
public import Papers.arxiv_0908_3416.TaylorDefs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Ray-Centered Coordinate Transformation and Jet Derivation

Formalization of the ray-centered-to-receiver `(x, s)` coordinate transformation and central-ray
jet derivations in Section 5 of Motamed and Runborg (2010), `arXiv:0908.3416v2`
(`gb_arXiv2.tex`). The globally valid curved-source
($y_0''(0) = -1$) witness, relative error bridges, and formalization-note counterexamples follow
in `ConstCoeffCurvedModel.lean`.

## Main declarations

* `Papers.«arxiv-0908.3416».rayCoordT`, `Papers.«arxiv-0908.3416».rayCoordT_def`,
  `Papers.«arxiv-0908.3416».rayCoordN`, `Papers.«arxiv-0908.3416».rayCoordN_def`,
  `Papers.«arxiv-0908.3416».xRay_add_rayCoordN_sin`,
  `Papers.«arxiv-0908.3416».yRay_sub_rayCoordN_cos`,
  `Papers.«arxiv-0908.3416».rayCoordN_eq_sub_XConst`,
  `Papers.«arxiv-0908.3416».rayCoordT_eq_travelTime_add`: orthogonal ray-centered coordinates
  `(t, n)` of a receiver point `(x, y*)` relative to the ray launched from `(s, y₀(s))`.
* `Papers.«arxiv-0908.3416».rayCenteredBeamPhase`,
  `Papers.«arxiv-0908.3416».rayCenteredBeamPhase_def`,
  `Papers.«arxiv-0908.3416».rayCenteredBeamAmp`,
  `Papers.«arxiv-0908.3416».rayCenteredBeamAmp_def`: constant-coefficient ray-centered Gaussian
  beam transformed into `(x, s)` coordinates.
* `Papers.«arxiv-0908.3416».contDiff_phi2Sol`, `Papers.«arxiv-0908.3416».contDiff_phi4Sol`,
  `Papers.«arxiv-0908.3416».contDiff_a0Sol`, `Papers.«arxiv-0908.3416».contDiff_a2Sol`,
  `Papers.«arxiv-0908.3416».contDiff_theta0`, `Papers.«arxiv-0908.3416».contDiff_travelTime`,
  `Papers.«arxiv-0908.3416».contDiff_XConst`,
  `Papers.«arxiv-0908.3416».hasDerivAt_travelTime_sub_XConst_cos`: global smoothness of the
  ray-centered ODE solutions and central-ray coordinate maps.
* `Papers.«arxiv-0908.3416».rayCentered_amp_zero`,
  `Papers.«arxiv-0908.3416».rayCentered_phase_zero`,
  `Papers.«arxiv-0908.3416».rayCentered_imPhiXX`,
  `Papers.«arxiv-0908.3416».rayCentered_beamWidth`,
  `Papers.«arxiv-0908.3416».rayCentered_coeffA1`, `Papers.«arxiv-0908.3416».rayCentered_bTilde1`,
  `Papers.«arxiv-0908.3416».rayCentered_coeffA2`, `Papers.«arxiv-0908.3416».rayCentered_coeffB1`,
  `Papers.«arxiv-0908.3416».rayCentered_coeffB2`, `Papers.«arxiv-0908.3416».rayCentered_coeffC1`,
  `Papers.«arxiv-0908.3416».rayCentered_coeffC2`, `Papers.«arxiv-0908.3416».rayCentered_termE12`,
  `Papers.«arxiv-0908.3416».rayCentered_termE22`, `Papers.«arxiv-0908.3416».rayCentered_cBar`,
  `Papers.«arxiv-0908.3416».rayCentered_cStar`: derivation of `\label{a2_0}`, `\label{b2_0}`,
  `\label{c1_0}`, and $C^*(0)$ directly from `(x, s)` jets of any beam agreeing near `(0, 0)` with
  `rayCenteredBeam*` (establishing that $C^*(0)$ depends only on $Q_0$, $y^*$, and $y_0''(0)$).

## Source correspondence

* `gb_arXiv2.tex` (`arXiv:0908.3416v2`, lines 1403–1438):
  transformation from ray-centered `(t, n)` to receiver `(x, s)` coordinates and derivation of
  Eqs. (53)–(55), $A(0, 0)$, $\eta(0)$, and $C^*(0)$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_0908_3416

open Filter MeasureTheory Set Real Complex
open scoped Real Topology

/-! ### 1. Ray-Centered Coordinates and Coordinate Transformation Identities -/

section RayCenteredCoords

/-- Tangential ray-centered coordinate `t(x, s)` of `(x, y*)` relative to the ray from
`(s, y₀(s))` at orthogonal angle `theta0 y₀ s`. -/
def rayCoordT (y₀ : ℝ → ℝ) (yStar : ℝ) (p : ℝ × ℝ) : ℝ :=
  (p.1 - p.2) * Real.cos (theta0 y₀ p.2) + (yStar - y₀ p.2) * Real.sin (theta0 y₀ p.2)

/-- Definitional unfolding of `rayCoordT`. -/
theorem rayCoordT_def (y₀ : ℝ → ℝ) (yStar : ℝ) (p : ℝ × ℝ) :
    rayCoordT y₀ yStar p =
      (p.1 - p.2) * Real.cos (theta0 y₀ p.2) + (yStar - y₀ p.2) * Real.sin (theta0 y₀ p.2) := rfl

/-- Normal ray-centered coordinate `n(x, s)` of `(x, y*)` relative to the ray from
`(s, y₀(s))` at orthogonal angle `theta0 y₀ s`. -/
def rayCoordN (y₀ : ℝ → ℝ) (yStar : ℝ) (p : ℝ × ℝ) : ℝ :=
  (p.1 - p.2) * Real.sin (theta0 y₀ p.2) - (yStar - y₀ p.2) * Real.cos (theta0 y₀ p.2)

/-- Definitional unfolding of `rayCoordN`. -/
theorem rayCoordN_def (y₀ : ℝ → ℝ) (yStar : ℝ) (p : ℝ × ℝ) :
    rayCoordN y₀ yStar p =
      (p.1 - p.2) * Real.sin (theta0 y₀ p.2) - (yStar - y₀ p.2) * Real.cos (theta0 y₀ p.2) := rfl

/-- Geometric x-reconstruction: `xRay y₀ s t(x, s) + n(x, s) sin(θ₀(s)) = x`. -/
theorem xRay_add_rayCoordN_sin (y₀ : ℝ → ℝ) (yStar x s : ℝ) :
    xRay y₀ s (rayCoordT y₀ yStar (x, s)) +
      rayCoordN y₀ yStar (x, s) * Real.sin (theta0 y₀ s) = x := by
  rw [xRay_def, rayCoordT_def, rayCoordN_def]
  have h1 := Real.sin_sq_add_cos_sq (theta0 y₀ s)
  linear_combination (x - s) * h1

/-- Geometric y-reconstruction: `yRay y₀ s t(x, s) - n(x, s) cos(θ₀(s)) = yStar`. -/
theorem yRay_sub_rayCoordN_cos (y₀ : ℝ → ℝ) (yStar x s : ℝ) :
    yRay y₀ s (rayCoordT y₀ yStar (x, s)) -
      rayCoordN y₀ yStar (x, s) * Real.cos (theta0 y₀ s) = yStar := by
  rw [yRay_def, rayCoordT_def, rayCoordN_def]
  have h1 := Real.sin_sq_add_cos_sq (theta0 y₀ s)
  linear_combination (yStar - y₀ s) * h1

/-- Central-ray simplification for the normal coordinate:
`rayCoordN y₀ yStar (x, s) = (x - XConst y₀ yStar s) * sin(θ₀(s))`. -/
theorem rayCoordN_eq_sub_XConst (y₀ : ℝ → ℝ) (yStar x s : ℝ) :
    rayCoordN y₀ yStar (x, s) = (x - XConst y₀ yStar s) * Real.sin (theta0 y₀ s) := by
  rw [rayCoordN_def, XConst_def, sin_theta0, cos_theta0]
  have hs : Real.sqrt (1 + deriv y₀ s ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hs]; ring

/-- Central-ray simplification for the tangential coordinate:
`rayCoordT y₀ yStar (x, s) = travelTime y₀ yStar s + (x - XConst y₀ yStar s) * cos(θ₀(s))`. -/
theorem rayCoordT_eq_travelTime_add (y₀ : ℝ → ℝ) (yStar x s : ℝ) :
    rayCoordT y₀ yStar (x, s) =
      travelTime y₀ yStar s + (x - XConst y₀ yStar s) * Real.cos (theta0 y₀ s) := by
  rw [rayCoordT_def, travelTime_def, XConst_def, sin_theta0, cos_theta0]
  have hpos : (0 : ℝ) < 1 + deriv y₀ s ^ 2 := by positivity
  have hs : Real.sqrt (1 + deriv y₀ s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq : Real.sqrt (1 + deriv y₀ s ^ 2) ^ 2 = 1 + deriv y₀ s ^ 2 := Real.sq_sqrt hpos.le
  field_simp [hs]
  linear_combination -(yStar - y₀ s) * hsq

/-- Transformed constant-coefficient ray-centered Gaussian beam phase in `(x, s)` coordinates. -/
def rayCenteredBeamPhase (Q₀ : ℝ) (y₀ : ℝ → ℝ) (yStar : ℝ) (p : ℝ × ℝ) : ℂ :=
  let t := rayCoordT y₀ yStar p
  let n := rayCoordN y₀ yStar p
  (t : ℂ) + (n : ℂ) ^ 2 * phi2Sol Q₀ t / 2 + (n : ℂ) ^ 4 * phi4Sol Q₀ t / 24

/-- Definitional unfolding of `rayCenteredBeamPhase`. -/
theorem rayCenteredBeamPhase_def (Q₀ : ℝ) (y₀ : ℝ → ℝ) (yStar : ℝ) (p : ℝ × ℝ) :
    rayCenteredBeamPhase Q₀ y₀ yStar p =
      (rayCoordT y₀ yStar p : ℂ) +
        (rayCoordN y₀ yStar p : ℂ) ^ 2 * phi2Sol Q₀ (rayCoordT y₀ yStar p) / 2 +
        (rayCoordN y₀ yStar p : ℂ) ^ 4 * phi4Sol Q₀ (rayCoordT y₀ yStar p) / 24 := rfl

/-- Transformed constant-coefficient ray-centered Gaussian beam amplitude in `(x, s)`
coordinates. -/
def rayCenteredBeamAmp (Q₀ : ℝ) (y₀ : ℝ → ℝ) (yStar : ℝ) (k : ℕ) (p : ℝ × ℝ) : ℂ :=
  if k = 0 then
    let t := rayCoordT y₀ yStar p
    let n := rayCoordN y₀ yStar p
    a0Sol Q₀ t + (n : ℂ) ^ 2 * a2Sol Q₀ t / 2
  else 0

/-- Definitional unfolding of `rayCenteredBeamAmp`. -/
theorem rayCenteredBeamAmp_def (Q₀ : ℝ) (y₀ : ℝ → ℝ) (yStar : ℝ) (k : ℕ) (p : ℝ × ℝ) :
    rayCenteredBeamAmp Q₀ y₀ yStar k p =
      if k = 0 then
        a0Sol Q₀ (rayCoordT y₀ yStar p) +
          (rayCoordN y₀ yStar p : ℂ) ^ 2 * a2Sol Q₀ (rayCoordT y₀ yStar p) / 2
      else 0 := rfl

end RayCenteredCoords

/-! ### 2. Smoothness of Ray-Centered ODE Solutions and 1D Jet Derivation at `(0, 0)` -/

section RayCenteredJets

private lemma contDiff_deriv_of_succ' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {k : ℕ} (hf : ContDiff ℝ (k + 1 : ℕ) f) : ContDiff ℝ (k : ℕ) (deriv f) := by
  have hf' : ContDiff ℝ ((k : WithTop ℕ∞) + 1) f := by exact_mod_cast hf
  exact hf'.deriv'

private lemma contDiff_deriv_infty {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hf : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ (⊤ : ℕ∞) (deriv f) :=
  (contDiff_infty_iff_deriv.mp hf).2

private lemma contDiff_qAddIt (Q₀ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ (Q₀ : ℂ) + Complex.I * (t : ℂ)) :=
  contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff)

private lemma qAddIt_mem_slitPlane' {Q₀ : ℝ} (hQ₀ : 0 < Q₀) (t : ℝ) :
    ((Q₀ : ℂ) + Complex.I * (t : ℂ)) ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hQ₀]))

private lemma qAddIt_ne_zero' {Q₀ : ℝ} (hQ₀ : 0 < Q₀) (t : ℝ) :
    ((Q₀ : ℂ) + Complex.I * (t : ℂ)) ≠ 0 :=
  Complex.slitPlane_ne_zero (qAddIt_mem_slitPlane' hQ₀ t)

private lemma contDiff_qAddIt_cpow {Q₀ : ℝ} (hQ₀ : 0 < Q₀) (r : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ ((Q₀ : ℂ) + Complex.I * (t : ℂ)) ^ r) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  have hlog : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun s : ℝ ↦ Complex.log ((Q₀ : ℂ) + Complex.I * (s : ℂ))) t :=
    ((Complex.contDiffAt_log (qAddIt_mem_slitPlane' hQ₀ t)).restrict_scalars ℝ).fun_comp t
      (contDiff_qAddIt Q₀).contDiffAt
  have hexp : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun s : ℝ ↦ Complex.exp (Complex.log ((Q₀ : ℂ) + Complex.I * (s : ℂ)) * r)) t :=
    ((Complex.contDiff_exp (𝕜 := ℂ) (n := (⊤ : ℕ∞))).contDiffAt.restrict_scalars ℝ).fun_comp t
      (hlog.mul contDiffAt_const)
  exact hexp.congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ Complex.cpow_def_of_ne_zero (qAddIt_ne_zero' hQ₀ s) r)

/-- Smoothness of `phi2Sol Q₀` on `ℝ` when `Q₀ > 0`. -/
theorem contDiff_phi2Sol {Q₀ : ℝ} (hQ₀ : 0 < Q₀) : ContDiff ℝ (⊤ : ℕ∞) (phi2Sol Q₀) := by
  have heq : phi2Sol Q₀ = fun t : ℝ ↦
      Complex.I * ((Q₀ : ℂ) + Complex.I * (t : ℂ)) ^ (-(1 : ℂ)) := by
    ext t; rw [phi2Sol_def, Complex.cpow_neg_one, div_eq_mul_inv]
  rw [heq]; exact contDiff_const.mul (contDiff_qAddIt_cpow hQ₀ _)

/-- Smoothness of `phi4Sol Q₀` on `ℝ` when `Q₀ > 0`. -/
theorem contDiff_phi4Sol {Q₀ : ℝ} (hQ₀ : 0 < Q₀) : ContDiff ℝ (⊤ : ℕ∞) (phi4Sol Q₀) := by
  have heq : phi4Sol Q₀ = fun t : ℝ ↦
      (-3 * (t : ℂ)) * ((Q₀ : ℂ) + Complex.I * (t : ℂ)) ^ (-(4 : ℂ)) := by
    ext t
    rw [phi4Sol_def, show -(4 : ℂ) = -((4 : ℕ) : ℂ) by norm_num, Complex.cpow_neg,
      Complex.cpow_natCast, div_eq_mul_inv]
  rw [heq]; exact (contDiff_const.mul Complex.ofRealCLM.contDiff).mul (contDiff_qAddIt_cpow hQ₀ _)

/-- Smoothness of `a0Sol Q₀` on `ℝ` when `Q₀ > 0`. -/
theorem contDiff_a0Sol {Q₀ : ℝ} (hQ₀ : 0 < Q₀) : ContDiff ℝ (⊤ : ℕ∞) (a0Sol Q₀) := by
  have heq : a0Sol Q₀ = fun t : ℝ ↦
      ((Q₀ : ℂ) ^ (1 / 2 : ℂ)) * ((Q₀ : ℂ) + Complex.I * (t : ℂ)) ^ (-(1 / 2 : ℂ)) := by
    ext t; rw [a0Sol_def, Complex.cpow_neg, div_eq_mul_inv]
  rw [heq]; exact contDiff_const.mul (contDiff_qAddIt_cpow hQ₀ _)

/-- Smoothness of `a2Sol Q₀` on `ℝ` when `Q₀ > 0`. -/
theorem contDiff_a2Sol {Q₀ : ℝ} (hQ₀ : 0 < Q₀) : ContDiff ℝ (⊤ : ℕ∞) (a2Sol Q₀) := by
  have heq : a2Sol Q₀ = fun t : ℝ ↦
      ((3 * Complex.I * (Q₀ : ℂ) ^ (1 / 2 : ℂ) / 2) * (t : ℂ)) *
        ((Q₀ : ℂ) + Complex.I * (t : ℂ)) ^ (-(7 / 2 : ℂ)) := by
    ext t; rw [a2Sol_def, Complex.cpow_neg]; ring
  rw [heq]
  exact (contDiff_const.mul Complex.ofRealCLM.contDiff).mul (contDiff_qAddIt_cpow hQ₀ _)

private lemma iteratedDeriv_ofReal_comp {f : ℝ → ℝ} {n : ℕ} (hf : ContDiff ℝ (n : ℕ) f)
    (k : ℕ) (hk : k ≤ n) (z : ℝ) :
    iteratedDeriv k (fun w : ℝ ↦ (f w : ℂ)) z = ((iteratedDeriv k f z : ℝ) : ℂ) := by
  induction n generalizing f k z with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h1 : deriv (fun w : ℝ ↦ (f w : ℂ)) = fun w : ℝ ↦ ((deriv f w : ℝ) : ℂ) :=
        funext fun w ↦ by
          have hd := (hf.differentiable (by exact_mod_cast Nat.succ_ne_zero n) w).hasDerivAt
          simpa [Function.comp_def] using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt w hd).deriv
      rw [iteratedDeriv_succ', iteratedDeriv_succ', h1]
      exact ih (contDiff_deriv_of_succ' hf) k (by omega) z

private lemma iteratedDeriv_ofReal_pow_zero (k m : ℕ) :
    iteratedDeriv k (fun u : ℝ ↦ (u : ℂ) ^ m) 0 =
      if k = m then ((m.factorial : ℝ) : ℂ) else 0 := by
  have hcd : ContDiff ℝ (k : ℕ) (fun u : ℝ ↦ u ^ m) :=
    (contDiff_id.pow m).of_le (WithTop.coe_le_coe.mpr le_top)
  have heq : (fun u : ℝ ↦ (u : ℂ) ^ m) = fun u : ℝ ↦ ((u ^ m : ℝ) : ℂ) := by
    ext u; push_cast; rfl
  rw [heq, iteratedDeriv_ofReal_comp hcd k le_rfl 0, iteratedDeriv_fun_pow_zero]
  split_ifs <;> simp

private lemma iteratedDeriv_pow_mul_zero {g : ℝ → ℂ} {k m : ℕ}
    (hg : ContDiffAt ℝ (k : ℕ) g 0) :
    iteratedDeriv k (fun u : ℝ ↦ (u : ℂ) ^ m * g u) 0 =
      if m ≤ k then ((k.choose m * m.factorial : ℝ) : ℂ) * iteratedDeriv (k - m) g 0 else 0 := by
  have hof : ContDiffAt ℝ (k : ℕ) (fun u : ℝ ↦ (u : ℂ) ^ m) 0 :=
    ((Complex.ofRealCLM.contDiff.pow m).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  rw [iteratedDeriv_fun_mul hof hg, Finset.sum_congr rfl fun i (_ : i ∈ Finset.range (k + 1)) ↦
    show (k.choose i : ℂ) * iteratedDeriv i (fun u : ℝ ↦ (u : ℂ) ^ m) 0 *
        iteratedDeriv (k - i) g 0 =
      if i = m then ((k.choose m * m.factorial : ℝ) : ℂ) * iteratedDeriv (k - m) g 0 else 0
    by rw [iteratedDeriv_ofReal_pow_zero]; split_ifs with h <;> simp [h, mul_assoc],
    Finset.sum_ite_eq']
  by_cases hm : m ≤ k <;> simp [hm]

private lemma iteratedDeriv_comp_add_left {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ) (f : ℝ → F) (a x : ℝ) :
    iteratedDeriv n (fun u : ℝ ↦ f (a + u)) x = iteratedDeriv n f (a + x) := by
  have heq : (fun u : ℝ ↦ f (a + u)) = fun u : ℝ ↦ f (u + a) := by ext u; rw [add_comm]
  rw [heq, iteratedDeriv_comp_add_const, add_comm]

private lemma rayCenteredBeamAmp_slice_deriv1 {Q₀ : ℝ} (hQ₀ : 0 < Q₀)
    (y₀ : ℝ → ℝ) (yStar s : ℝ) :
    deriv (fun u : ℝ ↦ rayCenteredBeamAmp Q₀ y₀ yStar 0 (u, s)) (XConst y₀ yStar s) =
      (Real.cos (theta0 y₀ s) : ℂ) * deriv (a0Sol Q₀) (travelTime y₀ yStar s) := by
  let T := travelTime y₀ yStar s; let c := Real.cos (theta0 y₀ s)
  let σ := Real.sin (theta0 y₀ s)
  have hshift : (fun u : ℝ ↦ rayCenteredBeamAmp Q₀ y₀ yStar 0 (XConst y₀ yStar s + u, s)) =
      fun u : ℝ ↦ a0Sol Q₀ (T + u * c) +
        (u : ℂ) ^ 2 * ((σ : ℂ) ^ 2 * a2Sol Q₀ (T + u * c) / 2) := by
    ext u
    simp only [rayCenteredBeamAmp_def, ↓reduceIte, rayCoordT_eq_travelTime_add,
      rayCoordN_eq_sub_XConst, add_sub_cancel_left, T, c, σ]; push_cast; ring
  have hd_lin : HasDerivAt (fun u : ℝ ↦ T + u * c) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).const_add T
  have hd1 : HasDerivAt (fun u : ℝ ↦ a0Sol Q₀ (T + u * c)) (c • deriv (a0Sol Q₀) T) 0 := by
    have ha := ((contDiff_a0Sol hQ₀).differentiable (by simp) (T + 0 * c)).hasDerivAt.scomp 0 hd_lin
    simpa [Function.comp_def] using ha
  have hd2 : HasDerivAt
      (fun u : ℝ ↦ (u : ℂ) ^ 2 * ((σ : ℂ) ^ 2 * a2Sol Q₀ (T + u * c) / 2)) 0 0 := by
    have hsq : HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ 2) 0 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).fun_pow 2
    have hg : DifferentiableAt ℝ (fun u : ℝ ↦ (σ : ℂ) ^ 2 * a2Sol Q₀ (T + u * c) / 2) 0 :=
      ((((contDiff_a2Sol hQ₀).differentiable (by simp) _).comp 0
        hd_lin.differentiableAt).const_mul _).div_const 2
    simpa using hsq.fun_mul hg.hasDerivAt
  have hcomp := iteratedDeriv_comp_add_left 1
    (fun v ↦ rayCenteredBeamAmp Q₀ y₀ yStar 0 (v, s)) (XConst y₀ yStar s) 0
  rw [add_zero] at hcomp
  rw [← iteratedDeriv_one, ← hcomp, iteratedDeriv_one, hshift, (hd1.fun_add hd2).deriv]
  dsimp only [c, T]; simp [Complex.real_smul]

/-- First three `x`-derivatives of `rayCenteredBeamPhase` along the central ray `XConst y₀ yStar s`.
-/
theorem rayCenteredBeamPhase_slice_derivs {Q₀ : ℝ} (hQ₀ : 0 < Q₀)
    (y₀ : ℝ → ℝ) (yStar s : ℝ) :
    deriv (fun u : ℝ ↦ rayCenteredBeamPhase Q₀ y₀ yStar (u, s)) (XConst y₀ yStar s) =
        (Real.cos (theta0 y₀ s) : ℂ) ∧
      iteratedDeriv 2 (fun u : ℝ ↦ rayCenteredBeamPhase Q₀ y₀ yStar (u, s)) (XConst y₀ yStar s) =
        (Real.sin (theta0 y₀ s) : ℂ) ^ 2 * phi2Sol Q₀ (travelTime y₀ yStar s) ∧
      iteratedDeriv 3 (fun u : ℝ ↦ rayCenteredBeamPhase Q₀ y₀ yStar (u, s)) (XConst y₀ yStar s) =
        3 * (Real.sin (theta0 y₀ s) : ℂ) ^ 2 * (Real.cos (theta0 y₀ s) : ℂ) *
          deriv (phi2Sol Q₀) (travelTime y₀ yStar s) := by
  let T := travelTime y₀ yStar s; let c := Real.cos (theta0 y₀ s)
  let σ := Real.sin (theta0 y₀ s)
  let f1 : ℝ → ℂ := fun u ↦ (T : ℂ) + (u : ℂ) * (c : ℂ)
  let g2 : ℝ → ℂ := fun u ↦ (σ : ℂ) ^ 2 * phi2Sol Q₀ (T + u * c) / 2
  let g4 : ℝ → ℂ := fun u ↦ (σ : ℂ) ^ 4 * phi4Sol Q₀ (T + u * c) / 24
  have hshift : (fun u : ℝ ↦ rayCenteredBeamPhase Q₀ y₀ yStar (XConst y₀ yStar s + u, s)) =
      fun u ↦ (f1 u + (u : ℂ) ^ 2 * g2 u) + (u : ℂ) ^ 4 * g4 u := by
    ext u
    simp only [rayCenteredBeamPhase_def, rayCoordT_eq_travelTime_add, rayCoordN_eq_sub_XConst,
      add_sub_cancel_left, f1, g2, g4, T, c, σ]; push_cast; ring
  have hlin_cd : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ T + u * c) :=
    contDiff_const.add (contDiff_id.mul contDiff_const)
  have htop (k : ℕ) : ((k : ℕ∞) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hf1_cd (k : ℕ) : ContDiffAt ℝ k f1 0 :=
    ((contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)).of_le (htop k)).contDiffAt
  have hg2_cd (k : ℕ) : ContDiffAt ℝ k g2 0 :=
    (((contDiff_const.mul ((contDiff_phi2Sol hQ₀).comp hlin_cd)).div_const 2).of_le
      (htop k)).contDiffAt
  have hg4_cd (k : ℕ) : ContDiffAt ℝ k g4 0 :=
    (((contDiff_const.mul ((contDiff_phi4Sol hQ₀).comp hlin_cd)).div_const 24).of_le
      (htop k)).contDiffAt
  have ht2_cd (k : ℕ) : ContDiffAt ℝ k (fun u : ℝ ↦ (u : ℂ) ^ 2 * g2 u) 0 :=
    ((Complex.ofRealCLM.contDiff.pow 2).of_le (htop k)).contDiffAt.mul (hg2_cd k)
  have ht4_cd (k : ℕ) : ContDiffAt ℝ k (fun u : ℝ ↦ (u : ℂ) ^ 4 * g4 u) 0 :=
    ((Complex.ofRealCLM.contDiff.pow 4).of_le (htop k)).contDiffAt.mul (hg4_cd k)
  have hdf1 : deriv f1 = fun _ : ℝ ↦ (c : ℂ) := funext fun u ↦ by
    simpa [f1] using ((hasDerivAt_const u (T : ℂ)).fun_add
      (Complex.ofRealCLM.hasDerivAt.mul_const (c : ℂ))).deriv
  have hcomp (k : ℕ) :
      iteratedDeriv k (fun v ↦ rayCenteredBeamPhase Q₀ y₀ yStar (v, s)) (XConst y₀ yStar s) =
        iteratedDeriv k (fun u ↦ (f1 u + (u : ℂ) ^ 2 * g2 u) + (u : ℂ) ^ 4 * g4 u) 0 := by
    have hc := iteratedDeriv_comp_add_left k
      (fun v ↦ rayCenteredBeamPhase Q₀ y₀ yStar (v, s)) (XConst y₀ yStar s) 0
    rw [add_zero] at hc; rw [← hc, hshift]
  refine ⟨?_, ?_, ?_⟩
  · rw [← iteratedDeriv_one, hcomp 1, iteratedDeriv_fun_add ((hf1_cd 1).add (ht2_cd 1)) (ht4_cd 1),
      iteratedDeriv_fun_add (hf1_cd 1) (ht2_cd 1),
      iteratedDeriv_pow_mul_zero (k := 1) (m := 2) (hg2_cd 1),
      iteratedDeriv_pow_mul_zero (k := 1) (m := 4) (hg4_cd 1), iteratedDeriv_one, hdf1]
    dsimp only [c]; simp
  · rw [hcomp 2, iteratedDeriv_fun_add ((hf1_cd 2).add (ht2_cd 2)) (ht4_cd 2),
      iteratedDeriv_fun_add (hf1_cd 2) (ht2_cd 2),
      iteratedDeriv_pow_mul_zero (k := 2) (m := 2) (hg2_cd 2),
      iteratedDeriv_pow_mul_zero (k := 2) (m := 4) (hg4_cd 2),
      show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', hdf1, iteratedDeriv_const]
    norm_num [g2, T, c, σ]; ring
  · have hg2_d1 : deriv g2 0 = (σ : ℂ) ^ 2 * ((c : ℂ) * deriv (phi2Sol Q₀) T) / 2 := by
      have hd_lin : HasDerivAt (fun u : ℝ ↦ T + u * c) c 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).const_add T
      have hphi :=
        ((contDiff_phi2Sol hQ₀).differentiable (by simp) (T + 0 * c)).hasDerivAt.scomp 0 hd_lin
      have hg2_h : HasDerivAt g2 ((σ : ℂ) ^ 2 * (c • deriv (phi2Sol Q₀) T) / 2) 0 := by
        simpa [g2, Function.comp_def] using (hphi.const_mul ((σ : ℂ) ^ 2)).div_const 2
      rw [hg2_h.deriv, Complex.real_smul]
    rw [hcomp 3, iteratedDeriv_fun_add ((hf1_cd 3).add (ht2_cd 3)) (ht4_cd 3),
      iteratedDeriv_fun_add (hf1_cd 3) (ht2_cd 3),
      iteratedDeriv_pow_mul_zero (k := 3) (m := 2) (hg2_cd 3),
      iteratedDeriv_pow_mul_zero (k := 3) (m := 4) (hg4_cd 3),
      show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ', hdf1, iteratedDeriv_const]
    dsimp only [c, σ, T] at hg2_d1 ⊢
    norm_num [iteratedDeriv_one, hg2_d1]; ring

private lemma rayCenteredBeamAmp_slice_zero_eq (Q₀ : ℝ) {y₀ : ℝ → ℝ} (yStar : ℝ)
    (hy0 : y₀ 0 = 0) (hyd : deriv y₀ 0 = 0) :
    (fun u : ℝ ↦ rayCenteredBeamAmp Q₀ y₀ yStar 0 (u, 0)) =
      fun u : ℝ ↦ a0Sol Q₀ yStar + (u : ℂ) ^ 2 * (a2Sol Q₀ yStar / 2) := by
  ext u
  simp only [rayCenteredBeamAmp_def, ↓reduceIte, rayCoordT_eq_travelTime_add,
    rayCoordN_eq_sub_XConst, travelTime_zero yStar hy0 hyd, XConst_zero yStar hy0 hyd,
    cos_theta0, sin_theta0, hyd]
  norm_num; ring

private lemma rayCenteredBeamPhase_slice_zero_eq (Q₀ : ℝ) {y₀ : ℝ → ℝ} (yStar : ℝ)
    (hy0 : y₀ 0 = 0) (hyd : deriv y₀ 0 = 0) :
    (fun u : ℝ ↦ rayCenteredBeamPhase Q₀ y₀ yStar (u, 0)) =
      fun u : ℝ ↦ ((yStar : ℂ) + (u : ℂ) ^ 2 * (phi2Sol Q₀ yStar / 2)) +
        (u : ℂ) ^ 4 * (phi4Sol Q₀ yStar / 24) := by
  ext u
  simp only [rayCenteredBeamPhase_def, rayCoordT_eq_travelTime_add, rayCoordN_eq_sub_XConst,
    travelTime_zero yStar hy0 hyd, XConst_zero yStar hy0 hyd, cos_theta0, sin_theta0, hyd]
  norm_num; ring

private lemma iteratedDeriv_rayCenteredBeamAmp_zero (Q₀ : ℝ) {y₀ : ℝ → ℝ} (yStar : ℝ)
    (hy0 : y₀ 0 = 0) (hyd : deriv y₀ 0 = 0) :
    iteratedDeriv 2 (fun u : ℝ ↦ rayCenteredBeamAmp Q₀ y₀ yStar 0 (u, 0)) 0 = a2Sol Q₀ yStar := by
  rw [rayCenteredBeamAmp_slice_zero_eq Q₀ yStar hy0 hyd,
    iteratedDeriv_const_add (by norm_num),
    iteratedDeriv_pow_mul_zero (k := 2) (m := 2) contDiffAt_const]
  norm_num; ring

private lemma iteratedDeriv_rayCenteredBeamPhase_zero (Q₀ : ℝ) {y₀ : ℝ → ℝ} (yStar : ℝ)
    (hy0 : y₀ 0 = 0) (hyd : deriv y₀ 0 = 0) :
    iteratedDeriv 2 (fun u : ℝ ↦ rayCenteredBeamPhase Q₀ y₀ yStar (u, 0)) 0 = phi2Sol Q₀ yStar ∧
      iteratedDeriv 4 (fun u : ℝ ↦ rayCenteredBeamPhase Q₀ y₀ yStar (u, 0)) 0 =
        phi4Sol Q₀ yStar := by
  rw [rayCenteredBeamPhase_slice_zero_eq Q₀ yStar hy0 hyd]
  have hcd2 : ContDiffAt ℝ 4 (fun u : ℝ ↦ (u : ℂ) ^ 2 * (phi2Sol Q₀ yStar / 2)) 0 :=
    ((Complex.ofRealCLM.contDiff.pow 2).mul contDiff_const).of_le
      (WithTop.coe_le_coe.mpr le_top) |>.contDiffAt
  have hcd4 : ContDiffAt ℝ 4 (fun u : ℝ ↦ (u : ℂ) ^ 4 * (phi4Sol Q₀ yStar / 24)) 0 :=
    ((Complex.ofRealCLM.contDiff.pow 4).mul contDiff_const).of_le
      (WithTop.coe_le_coe.mpr le_top) |>.contDiffAt
  refine ⟨?_, ?_⟩
  · rw [iteratedDeriv_fun_add (contDiffAt_const.add (hcd2.of_le (by norm_num)))
        (hcd4.of_le (by norm_num)),
      iteratedDeriv_const_add (by norm_num),
      iteratedDeriv_pow_mul_zero (k := 2) (m := 2) contDiffAt_const,
      iteratedDeriv_pow_mul_zero (k := 2) (m := 4) contDiffAt_const]
    norm_num; ring
  · rw [iteratedDeriv_fun_add (contDiffAt_const.add hcd2) hcd4,
      iteratedDeriv_const_add (by norm_num),
      iteratedDeriv_pow_mul_zero (k := 4) (m := 2) contDiffAt_const,
      iteratedDeriv_pow_mul_zero (k := 4) (m := 4) contDiffAt_const]
    simp [iteratedDeriv_const, Nat.factorial]; ring

private lemma slice_eventuallyEq_of_nhds {F : Type*} {f g : ℝ × ℝ → F} {m : ℝ → ℝ}
    (hfg : f =ᶠ[𝓝 (0, 0)] g) (hm0 : m 0 = 0) (hm_cont : ContinuousAt m 0) :
    (∀ᶠ x in 𝓝 (0 : ℝ), (fun u : ℝ ↦ f (u, m x)) =ᶠ[𝓝 x] (fun u : ℝ ↦ g (u, m x))) ∧
      (fun z : ℝ ↦ f (0, m z)) =ᶠ[𝓝 0] (fun z : ℝ ↦ g (0, m z)) := by
  rw [nhds_prod_eq] at hfg
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.eventually_prod_iff.mp hfg
  have hU_open : ∀ᶠ x in 𝓝 (0 : ℝ), ∀ᶠ u in 𝓝 x, U u := eventually_eventually_nhds.mpr hU
  have hV_m : ∀ᶠ x in 𝓝 (0 : ℝ), V (m x) := hm_cont.eventually (by rwa [hm0])
  refine ⟨?_, ?_⟩
  · filter_upwards [hU_open, hV_m] with x hxU hxV
    filter_upwards [hxU] with u hu
    exact hUV hu hxV
  · have h0U : U 0 := hU.self_of_nhds
    filter_upwards [hV_m] with z hzV
    exact hUV h0U hzV

/-- Central-ray travel-time derivative identity:
`deriv (travelTime y₀ yStar) s = deriv (XConst y₀ yStar) s * cos (theta0 y₀ s)`. -/
theorem hasDerivAt_travelTime_sub_XConst_cos {y₀ : ℝ → ℝ} (yStar : ℝ)
    (hy₀ : ContDiff ℝ 3 y₀) (s : ℝ) :
    HasDerivAt (travelTime y₀ yStar)
        (deriv (XConst y₀ yStar) s * Real.cos (theta0 y₀ s)) s := by
  have hy1 : ContDiff ℝ 2 (deriv y₀) := contDiff_deriv_of_succ' hy₀
  have hd0 : HasDerivAt y₀ (deriv y₀ s) s := (hy₀.differentiable (by norm_num) s).hasDerivAt
  have hd1 : HasDerivAt (deriv y₀) (deriv (deriv y₀) s) s :=
    (hy1.differentiable (by norm_num) s).hasDerivAt
  have hpos : (0 : ℝ) < 1 + deriv y₀ s ^ 2 := by positivity
  have hsq : HasDerivAt (fun τ ↦ 1 + deriv y₀ τ ^ 2) (2 * deriv y₀ s * deriv (deriv y₀) s) s := by
    have h := (hd1.fun_pow 2).const_add 1
    convert h using 1; ring
  have hsqrt : HasDerivAt (fun τ ↦ Real.sqrt (1 + deriv y₀ τ ^ 2))
      (deriv y₀ s * deriv (deriv y₀) s / Real.sqrt (1 + deriv y₀ s ^ 2)) s := by
    have h := hsq.sqrt hpos.ne'
    convert h using 1; ring
  have hT := ((hasDerivAt_const s yStar).fun_sub hd0).fun_mul hsqrt
  have hX : HasDerivAt (XConst y₀ yStar)
      (1 - (deriv (deriv y₀) s * (yStar - y₀ s) + deriv y₀ s * (-deriv y₀ s))) s := by
    have h := (hasDerivAt_id s).fun_sub (hd1.fun_mul ((hasDerivAt_const s yStar).fun_sub hd0))
    convert h using 1
    · ext τ; simp [XConst_def]
    · ring
  have hs_ne : Real.sqrt (1 + deriv y₀ s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq_eq : Real.sqrt (1 + deriv y₀ s ^ 2) ^ 2 = 1 + deriv y₀ s ^ 2 := Real.sq_sqrt hpos.le
  convert hT using 1
  · ext τ; simp [travelTime_def]
  · rw [hX.deriv, cos_theta0]; field_simp [hs_ne]
    linear_combination deriv y₀ s * hsq_eq

/-- Regularity of the orthogonal launch angle `theta0 y₀`. -/
theorem contDiff_theta0 {y₀ : ℝ → ℝ} {n : ℕ} (hy₀ : ContDiff ℝ (n + 1 : ℕ) y₀) :
    ContDiff ℝ (n : ℕ) (theta0 y₀) := by
  have hd1 : ContDiff ℝ (n : ℕ) (deriv y₀) := contDiff_deriv_of_succ' hy₀
  have heq : theta0 y₀ = fun s ↦ Real.pi / 2 + Real.arctan (deriv y₀ s) := funext (theta0_def y₀)
  rw [heq]; exact contDiff_const.add (Real.contDiff_arctan.comp hd1)

/-- Regularity of the constant-coefficient travel time `travelTime y₀ yStar`. -/
theorem contDiff_travelTime {y₀ : ℝ → ℝ} (yStar : ℝ) {n : ℕ}
    (hy₀ : ContDiff ℝ (n + 1 : ℕ) y₀) : ContDiff ℝ (n : ℕ) (travelTime y₀ yStar) := by
  have hd1 : ContDiff ℝ (n : ℕ) (deriv y₀) := contDiff_deriv_of_succ' hy₀
  have heq : travelTime y₀ yStar = fun s ↦ (yStar - y₀ s) * Real.sqrt (1 + deriv y₀ s ^ 2) :=
    funext (travelTime_def y₀ yStar)
  rw [heq]
  exact (contDiff_const.sub (hy₀.of_le (by exact_mod_cast Nat.le_succ n))).mul
    ((contDiff_const.add (hd1.pow 2)).sqrt (fun s ↦ by positivity))

/-- Regularity of the receiver-line central-ray map `XConst y₀ yStar`. -/
theorem contDiff_XConst {y₀ : ℝ → ℝ} (yStar : ℝ) {n : ℕ}
    (hy₀ : ContDiff ℝ (n + 1 : ℕ) y₀) : ContDiff ℝ (n : ℕ) (XConst y₀ yStar) := by
  have hd1 : ContDiff ℝ (n : ℕ) (deriv y₀) := contDiff_deriv_of_succ' hy₀
  have heq : XConst y₀ yStar = fun s ↦ s - deriv y₀ s * (yStar - y₀ s) :=
    funext (XConst_def y₀ yStar)
  rw [heq]
  exact contDiff_id.sub (hd1.mul (contDiff_const.sub (hy₀.of_le (by exact_mod_cast Nat.le_succ n))))

private lemma hasDerivAt_rayCoordT_zero_m {y₀ m : ℝ → ℝ} {yStar : ℝ}
    (hy₀ : ContDiff ℝ 3 y₀) (hm : ContDiff ℝ 2 m)
    (hinv : ∀ᶠ z in 𝓝 (0 : ℝ), XConst y₀ yStar (m z) = z) :
    (fun z : ℝ ↦ deriv (fun w : ℝ ↦ rayCoordT y₀ yStar (0, m w)) z) =ᶠ[𝓝 0]
      fun z : ℝ ↦ -z * deriv (fun w : ℝ ↦ Real.cos (theta0 y₀ (m w))) z := by
  have hX_cd : ContDiff ℝ 2 (XConst y₀ yStar) := contDiff_XConst yStar hy₀
  have hth_cd : ContDiff ℝ 2 (theta0 y₀) := contDiff_theta0 hy₀
  have hcos_cd : ContDiff ℝ 2 (fun w ↦ Real.cos (theta0 y₀ (m w))) :=
    (Real.contDiff_cos.of_le (WithTop.coe_le_coe.mpr le_top)).comp (hth_cd.comp hm)
  have hinv_eq : (fun z : ℝ ↦ XConst y₀ yStar (m z)) =ᶠ[𝓝 0] id := hinv
  have hXm_deriv : ∀ᶠ z in 𝓝 (0 : ℝ), deriv (fun w ↦ XConst y₀ yStar (m w)) z = 1 := by
    filter_upwards [hinv_eq.deriv] with z hz
    simpa using hz
  have hT_eq : (fun w : ℝ ↦ rayCoordT y₀ yStar (0, m w)) =ᶠ[𝓝 0]
      (fun w : ℝ ↦ travelTime y₀ yStar (m w) - w * Real.cos (theta0 y₀ (m w))) := by
    filter_upwards [hinv] with w hw
    rw [rayCoordT_eq_travelTime_add, hw]; ring
  have hT_ev : ∀ᶠ z in 𝓝 (0 : ℝ),
      (fun w : ℝ ↦ rayCoordT y₀ yStar (0, m w)) =ᶠ[𝓝 z]
        (fun w : ℝ ↦ travelTime y₀ yStar (m w) - w * Real.cos (theta0 y₀ (m w))) :=
    eventually_eventually_nhds.mpr hT_eq
  filter_upwards [hT_ev, hXm_deriv] with z hzT hzXm
  rw [hzT.deriv_eq]
  have hm_d : HasDerivAt m (deriv m z) z := (hm.differentiable (by norm_num) z).hasDerivAt
  have hT_d : HasDerivAt (fun w ↦ travelTime y₀ yStar (m w))
      (deriv (XConst y₀ yStar) (m z) * Real.cos (theta0 y₀ (m z)) * deriv m z) z :=
    (hasDerivAt_travelTime_sub_XConst_cos yStar hy₀ (m z)).comp z hm_d
  have hX_d : HasDerivAt (fun w ↦ XConst y₀ yStar (m w))
      (deriv (XConst y₀ yStar) (m z) * deriv m z) z :=
    ((hX_cd.differentiable (by norm_num) (m z)).hasDerivAt).comp z hm_d
  have hprod_one : deriv (XConst y₀ yStar) (m z) * deriv m z = 1 := by
    rw [← hX_d.deriv]; exact hzXm
  have hcos_d : HasDerivAt (fun w ↦ Real.cos (theta0 y₀ (m w)))
      (deriv (fun w ↦ Real.cos (theta0 y₀ (m w))) z) z :=
    (hcos_cd.differentiable (by norm_num) z).hasDerivAt
  have hwcos : HasDerivAt (fun w ↦ w * Real.cos (theta0 y₀ (m w)))
      (1 * Real.cos (theta0 y₀ (m z)) +
        z * deriv (fun w ↦ Real.cos (theta0 y₀ (m w))) z) z :=
    (hasDerivAt_id z).fun_mul hcos_d
  rw [(hT_d.fun_sub hwcos).deriv]
  calc deriv (XConst y₀ yStar) (m z) * Real.cos (theta0 y₀ (m z)) * deriv m z -
        (1 * Real.cos (theta0 y₀ (m z)) +
          z * deriv (fun w ↦ Real.cos (theta0 y₀ (m w))) z)
      = (deriv (XConst y₀ yStar) (m z) * deriv m z) * Real.cos (theta0 y₀ (m z)) -
          Real.cos (theta0 y₀ (m z)) -
          z * deriv (fun w ↦ Real.cos (theta0 y₀ (m w))) z := by ring
    _ = -z * deriv (fun w ↦ Real.cos (theta0 y₀ (m w))) z := by rw [hprod_one]; ring

private lemma hasDerivAt_neg_cos_theta0_m {y₀ m : ℝ → ℝ} {y0pp : ℝ}
    (hy₀ : ContDiff ℝ 5 y₀) (hyd : deriv y₀ 0 = 0) (hydd : deriv (deriv y₀) 0 = y0pp)
    (hm : ContDiff ℝ 3 m) (hm0 : m 0 = 0) :
    HasDerivAt (fun x : ℝ ↦ -(Real.cos (theta0 y₀ (m x)) : ℂ))
      ((y0pp * deriv m 0 : ℝ) : ℂ) 0 := by
  have hth0 : theta0 y₀ (m 0) = Real.pi / 2 := by rw [hm0, theta0_def, hyd]; simp
  have hd_th : HasDerivAt (theta0 y₀) y0pp (m 0) := by
    rw [hm0, ← hydd]
    exact hasDerivAt_theta0_zero (hy₀.of_le (by norm_num)).contDiffAt hyd
  have hd_m : HasDerivAt m (deriv m 0) 0 := (hm.differentiable (by norm_num) 0).hasDerivAt
  have hd_real : HasDerivAt (fun x : ℝ ↦ -Real.cos (theta0 y₀ (m x))) (y0pp * deriv m 0) 0 := by
    have h := ((Real.hasDerivAt_cos (theta0 y₀ (m 0))).comp 0 (hd_th.comp 0 hd_m)).fun_neg
    simpa [Function.comp_def, hth0, Real.sin_pi_div_two] using h
  simpa [Function.comp_def] using
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hd_real)

private lemma rayCoordT_zero_m_jets {y₀ m : ℝ → ℝ} {yStar y0pp : ℝ}
    (hy₀ : ContDiff ℝ 5 y₀) (hy0 : y₀ 0 = 0) (hyd : deriv y₀ 0 = 0)
    (hydd : deriv (deriv y₀) 0 = y0pp)
    (hm : ContDiff ℝ 3 m) (hm0 : m 0 = 0)
    (hinv : ∀ᶠ z in 𝓝 (0 : ℝ), XConst y₀ yStar (m z) = z) :
    rayCoordT y₀ yStar (0, m 0) = yStar ∧
      deriv (fun z : ℝ ↦ rayCoordT y₀ yStar (0, m z)) 0 = 0 ∧
      iteratedDeriv 2 (fun z : ℝ ↦ rayCoordT y₀ yStar (0, m z)) 0 = y0pp * deriv m 0 := by
  have hy3 : ContDiff ℝ 3 y₀ := hy₀.of_le (by norm_num)
  have hm2 : ContDiff ℝ 2 m := hm.of_le (by norm_num)
  have hval : rayCoordT y₀ yStar (0, m 0) = yStar := by
    rw [hm0, rayCoordT_eq_travelTime_add, travelTime_zero yStar hy0 hyd,
      XConst_zero yStar hy0 hyd]; simp
  have hderiv_ev := hasDerivAt_rayCoordT_zero_m hy3 hm2 hinv
  have hd1 : deriv (fun z : ℝ ↦ rayCoordT y₀ yStar (0, m z)) 0 = 0 := by
    have h0 := hderiv_ev.self_of_nhds; simpa using h0
  have hth_cd : ContDiff ℝ 2 (theta0 y₀) := contDiff_theta0 hy3
  have hcos_cd : ContDiff ℝ 2 (fun w ↦ Real.cos (theta0 y₀ (m w))) :=
    (Real.contDiff_cos.of_le (WithTop.coe_le_coe.mpr le_top)).comp (hth_cd.comp hm2)
  have hcos_d0 : deriv (fun w ↦ Real.cos (theta0 y₀ (m w))) 0 = -y0pp * deriv m 0 := by
    have hth0 : theta0 y₀ (m 0) = Real.pi / 2 := by rw [hm0, theta0_def, hyd]; simp
    have hd_th : HasDerivAt (theta0 y₀) y0pp (m 0) := by
      rw [hm0, ← hydd]
      exact hasDerivAt_theta0_zero (hy3.of_le (by norm_num)).contDiffAt hyd
    have hd_m : HasDerivAt m (deriv m 0) 0 := (hm2.differentiable (by norm_num) 0).hasDerivAt
    have hd_c : HasDerivAt (fun w ↦ Real.cos (theta0 y₀ (m w)))
        (-Real.sin (theta0 y₀ (m 0)) * (y0pp * deriv m 0)) 0 := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_cos (theta0 y₀ (m 0))).comp 0 (hd_th.comp 0 hd_m)
    rw [hd_c.deriv, hth0, Real.sin_pi_div_two]; ring
  have hd2 : iteratedDeriv 2 (fun z : ℝ ↦ rayCoordT y₀ yStar (0, m z)) 0 = y0pp * deriv m 0 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
      hderiv_ev.deriv_eq]
    have hcd1 : ContDiff ℝ 1 (deriv (fun w ↦ Real.cos (theta0 y₀ (m w)))) :=
      contDiff_deriv_of_succ' hcos_cd
    have hprod : HasDerivAt (fun z : ℝ ↦ -z * deriv (fun w ↦ Real.cos (theta0 y₀ (m w))) z)
        (-1 * deriv (fun w ↦ Real.cos (theta0 y₀ (m w))) 0 +
          (-0) * deriv (deriv (fun w ↦ Real.cos (theta0 y₀ (m w)))) 0) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).fun_neg.fun_mul
        ((hcd1.differentiable (by norm_num) 0).hasDerivAt)
    rw [hprod.deriv, hcos_d0]; ring
  exact ⟨hval, hd1, hd2⟩

private lemma rayCoordN_zero_m_jets {y₀ m : ℝ → ℝ} {yStar : ℝ}
    (hy₀ : ContDiff ℝ 5 y₀) (hyd : deriv y₀ 0 = 0)
    (hm : ContDiff ℝ 3 m) (hm0 : m 0 = 0)
    (hinv : ∀ᶠ z in 𝓝 (0 : ℝ), XConst y₀ yStar (m z) = z) :
    (fun z : ℝ ↦ rayCoordN y₀ yStar (0, m z)) =ᶠ[𝓝 0]
      (fun z : ℝ ↦ -z * Real.sin (theta0 y₀ (m z))) ∧
    deriv (fun z : ℝ ↦ Real.sin (theta0 y₀ (m z))) 0 = 0 ∧
    Real.sin (theta0 y₀ (m 0)) = 1 := by
  have hy3 : ContDiff ℝ 3 y₀ := hy₀.of_le (by norm_num)
  have hth0 : theta0 y₀ (m 0) = Real.pi / 2 := by rw [hm0, theta0_def, hyd]; simp
  refine ⟨?_, ?_, by rw [hth0, Real.sin_pi_div_two]⟩
  · filter_upwards [hinv] with z hz
    rw [rayCoordN_eq_sub_XConst, hz]; ring
  · have hth_cd : ContDiff ℝ 2 (theta0 y₀) := contDiff_theta0 hy3
    have hd_th : HasDerivAt (theta0 y₀) (deriv (theta0 y₀) (m 0)) (m 0) :=
      (hth_cd.differentiable (by norm_num) (m 0)).hasDerivAt
    have hd_m : HasDerivAt m (deriv m 0) 0 := (hm.differentiable (by norm_num) 0).hasDerivAt
    have hd_s : HasDerivAt (fun z ↦ Real.sin (theta0 y₀ (m z)))
        (Real.cos (theta0 y₀ (m 0)) * (deriv (theta0 y₀) (m 0) * deriv m 0)) 0 := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_sin (theta0 y₀ (m 0))).comp 0 (hd_th.comp 0 hd_m)
    rw [hd_s.deriv, hth0, Real.cos_pi_div_two]; ring

private lemma contDiff_theta0_m {y₀ m : ℝ → ℝ} (k : ℕ)
    (hy₀ : ContDiff ℝ (k + 1 : ℕ) y₀) (hm : ContDiff ℝ k m) :
    ContDiff ℝ k (fun w ↦ theta0 y₀ (m w)) :=
  (contDiff_theta0 hy₀).comp hm

private lemma contDiff_rayCoordT_zero_m {y₀ m : ℝ → ℝ} (yStar : ℝ) (k : ℕ)
    (hy₀ : ContDiff ℝ (k + 1 : ℕ) y₀) (hm : ContDiff ℝ k m) :
    ContDiff ℝ k (fun z ↦ rayCoordT y₀ yStar (0, m z)) := by
  have hth := contDiff_theta0_m k hy₀ hm
  have h' : (fun z ↦ rayCoordT y₀ yStar (0, m z)) = fun z ↦
      (0 - m z) * Real.cos (theta0 y₀ (m z)) + (yStar - y₀ (m z)) * Real.sin (theta0 y₀ (m z)) := by
    ext z; simp [rayCoordT_def]
  rw [h']
  exact ((contDiff_const.sub hm).mul
      ((Real.contDiff_cos.of_le (WithTop.coe_le_coe.mpr le_top)).comp hth)).add
    ((contDiff_const.sub ((hy₀.of_le (by exact_mod_cast Nat.le_succ k)).comp hm)).mul
      ((Real.contDiff_sin.of_le (WithTop.coe_le_coe.mpr le_top)).comp hth))

private lemma contDiff_phi_quad_quart_zero_m {Q₀ yStar : ℝ} (hQ₀ : 0 < Q₀)
    {y₀ m : ℝ → ℝ} (hy₀ : ContDiff ℝ 5 y₀) (hm : ContDiff ℝ 3 m) :
    ContDiff ℝ 3 (fun z ↦ (Real.sin (theta0 y₀ (m z)) : ℂ) ^ 2 *
        phi2Sol Q₀ (rayCoordT y₀ yStar (0, m z)) / 2) ∧
      ContDiff ℝ 3 (fun z ↦ (Real.sin (theta0 y₀ (m z)) : ℂ) ^ 4 *
        phi4Sol Q₀ (rayCoordT y₀ yStar (0, m z)) / 24) := by
  have htop : ((3 : ℕ∞) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hsin : ContDiff ℝ 3 (fun z ↦ Real.sin (theta0 y₀ (m z))) :=
    (Real.contDiff_sin.of_le htop).comp (contDiff_theta0_m 3 (hy₀.of_le (by norm_num)) hm)
  have hT := contDiff_rayCoordT_zero_m yStar 3 (hy₀.of_le (by norm_num)) hm
  have hsinC := (Complex.ofRealCLM.contDiff.of_le htop).comp hsin
  exact ⟨((hsinC.pow 2).mul (((contDiff_phi2Sol hQ₀).of_le htop).comp hT)).div_const 2,
    ((hsinC.pow 4).mul (((contDiff_phi4Sol hQ₀).of_le htop).comp hT)).div_const 24⟩

private lemma deriv_m_zero_of_inv {y₀ m : ℝ → ℝ} {yStar y0pp : ℝ}
    (hy₀ : ContDiff ℝ 5 y₀) (hy0 : y₀ 0 = 0) (hyd : deriv y₀ 0 = 0)
    (hydd : deriv (deriv y₀) 0 = y0pp) (hm : ContDiff ℝ 3 m) (hm0 : m 0 = 0)
    (hinv : ∀ᶠ z in 𝓝 (0 : ℝ), XConst y₀ yStar (m z) = z) (hnd : 1 - yStar * y0pp ≠ 0) :
    deriv m 0 = (1 - yStar * y0pp)⁻¹ := by
  rw [← hydd]
  exact deriv_inv_XConst_zero (hy₀.of_le (by norm_num)).contDiffAt hy0 hyd
    (by rwa [hydd]) hm0 (hm.differentiable (by norm_num) 0) hinv

/-- Value of any beam amplitude agreeing with `rayCenteredBeamAmp` near `(0, 0)` at `(0, m 0)`. -/
theorem rayCentered_amp_zero {Q₀ yStar : ℝ} {y₀ m : ℝ → ℝ} {A : ℕ → ℝ × ℝ → ℂ}
    (hy0 : y₀ 0 = 0) (hyd : deriv y₀ 0 = 0) (hm0 : m 0 = 0)
    (hA : A 0 =ᶠ[𝓝 (0, 0)] rayCenteredBeamAmp Q₀ y₀ yStar 0) :
    A 0 (0, m 0) = constCoeffA0 Q₀ yStar := by
  rw [hm0, hA.self_of_nhds, rayCenteredBeamAmp_def]
  simp only [↓reduceIte, rayCoordT_eq_travelTime_add, rayCoordN_eq_sub_XConst,
    travelTime_zero yStar hy0 hyd, XConst_zero yStar hy0 hyd, constCoeffA0_def]
  simp

/-- Value of any beam phase agreeing with `rayCenteredBeamPhase` near `(0, 0)` at `(0, m 0)`. -/
theorem rayCentered_phase_zero {Q₀ yStar : ℝ} {y₀ m : ℝ → ℝ} {ϕ : ℝ × ℝ → ℂ}
    (hy0 : y₀ 0 = 0) (hyd : deriv y₀ 0 = 0) (hm0 : m 0 = 0)
    (hϕ : ϕ =ᶠ[𝓝 (0, 0)] rayCenteredBeamPhase Q₀ y₀ yStar) :
    ϕ (0, m 0) = (yStar : ℂ) := by
  rw [hm0, hϕ.self_of_nhds, rayCenteredBeamPhase_def,
    rayCoordT_eq_travelTime_add, rayCoordN_eq_sub_XConst, travelTime_zero yStar hy0 hyd,
    XConst_zero yStar hy0 hyd]
  simp

/-- `imPhiXX` at `0` equals `Q₀ / (Q₀² + y*²)` for any phase agreeing near `(0, 0)` with
`rayCenteredBeamPhase`. -/
theorem rayCentered_imPhiXX {Q₀ yStar : ℝ} {y₀ m : ℝ → ℝ} {ϕ : ℝ × ℝ → ℂ}
    (hy0 : y₀ 0 = 0) (hyd : deriv y₀ 0 = 0) (hm0 : m 0 = 0) (hm_cont : ContinuousAt m 0)
    (hϕ : ϕ =ᶠ[𝓝 (0, 0)] rayCenteredBeamPhase Q₀ y₀ yStar) :
    imPhiXX ϕ m 0 = Q₀ / (Q₀ ^ 2 + yStar ^ 2) := by
  have hslice := (slice_eventuallyEq_of_nhds hϕ hm0 hm_cont).1.self_of_nhds
  rw [imPhiXX_def, hslice.iteratedDeriv_eq 2, hm0,
    (iteratedDeriv_rayCenteredBeamPhase_zero Q₀ yStar hy0 hyd).1, phi2Sol_im]

/-- `beamWidth` at `0` equals `constCoeffBeamWidth Q₀ yStar ω`. -/
theorem rayCentered_beamWidth {Q₀ yStar ω : ℝ} {y₀ m : ℝ → ℝ} {ϕ : ℝ × ℝ → ℂ}
    (hQ₀ : 0 < Q₀) (hω : 0 < ω) (hy0 : y₀ 0 = 0) (hyd : deriv y₀ 0 = 0)
    (hm0 : m 0 = 0) (hm_cont : ContinuousAt m 0)
    (hϕ : ϕ =ᶠ[𝓝 (0, 0)] rayCenteredBeamPhase Q₀ y₀ yStar) :
    beamWidth ϕ m ω 0 = constCoeffBeamWidth Q₀ yStar ω := by
  rw [beamWidth_def, rayCentered_imPhiXX hy0 hyd hm0 hm_cont hϕ, ← phi2Sol_im,
    constCoeffBeamWidth_eq_rayCentered hQ₀ hω]

/-- `coeffA1` at `0` vanishes for any amplitude agreeing near `(0, 0)` with
`rayCenteredBeamAmp`. -/
theorem rayCentered_coeffA1 {Q₀ yStar : ℝ} {y₀ m : ℝ → ℝ} {A : ℕ → ℝ × ℝ → ℂ}
    (hQ₀ : 0 < Q₀) (hy0 : y₀ 0 = 0) (hyd : deriv y₀ 0 = 0)
    (hm0 : m 0 = 0) (hm_cont : ContinuousAt m 0)
    (hA : A 0 =ᶠ[𝓝 (0, 0)] rayCenteredBeamAmp Q₀ y₀ yStar 0) :
    coeffA1 (A 0) m 0 0 = 0 := by
  have hslice := (slice_eventuallyEq_of_nhds hA hm0 hm_cont).1.self_of_nhds
  have hd0 := rayCenteredBeamAmp_slice_deriv1 hQ₀ y₀ yStar 0
  rw [XConst_zero yStar hy0 hyd, cos_theta0, hyd] at hd0
  rw [coeffA1_def, aTilde_def, zero_add, hslice.iteratedDeriv_eq 1, hm0, iteratedDeriv_one]
  simpa using hd0

/-- `bTilde 1` at `0` vanishes for any amplitude agreeing near `(0, 0)` with
`rayCenteredBeamAmp`. -/
theorem rayCentered_bTilde1 {Q₀ yStar y0pp : ℝ} {y₀ m : ℝ → ℝ} {A : ℕ → ℝ × ℝ → ℂ}
    (hQ₀ : 0 < Q₀) (hy₀ : ContDiff ℝ 5 y₀) (hy0 : y₀ 0 = 0) (hyd : deriv y₀ 0 = 0)
    (hydd : deriv (deriv y₀) 0 = y0pp) (hm : ContDiff ℝ 3 m) (hm0 : m 0 = 0)
    (hinv : ∀ᶠ z in 𝓝 (0 : ℝ), XConst y₀ yStar (m z) = z)
    (hA : A 0 =ᶠ[𝓝 (0, 0)] rayCenteredBeamAmp Q₀ y₀ yStar 0) :
    bTilde (A 0) m 1 0 = 0 := by
  have hslice := (slice_eventuallyEq_of_nhds hA hm0 hm.continuous.continuousAt).2
  have ht_jets := rayCoordT_zero_m_jets hy₀ hy0 hyd hydd hm hm0 hinv
  have hn_jets := rayCoordN_zero_m_jets hy₀ hyd hm hm0 hinv
  have hy3 : ContDiff ℝ 3 y₀ := hy₀.of_le (by norm_num)
  have hm2 : ContDiff ℝ 2 m := hm.of_le (by norm_num)
  have hT_cd := contDiff_rayCoordT_zero_m yStar 2 hy3 hm2
  have hN_cd : ContDiff ℝ 2 (fun z ↦ rayCoordN y₀ yStar (0, m z)) := by
    have hth := contDiff_theta0_m 2 hy3 hm2
    have h' : (fun z ↦ rayCoordN y₀ yStar (0, m z)) = fun z ↦
        (0 - m z) * Real.sin (theta0 y₀ (m z)) - (yStar - y₀ (m z)) * Real.cos (theta0 y₀ (m z)) :=
      by ext z; simp [rayCoordN_def]
    rw [h']
    exact ((contDiff_const.sub hm2).mul
        ((Real.contDiff_sin.of_le (WithTop.coe_le_coe.mpr le_top)).comp hth)).sub
      ((contDiff_const.sub ((hy3.of_le (by norm_num)).comp hm2)).mul
        ((Real.contDiff_cos.of_le (WithTop.coe_le_coe.mpr le_top)).comp hth))
  have hT_hd : HasDerivAt (fun z ↦ rayCoordT y₀ yStar (0, m z)) 0 0 := by
    simpa [ht_jets.2.1] using (hT_cd.differentiable (by norm_num) 0).hasDerivAt
  have ha0_d : HasDerivAt (fun z ↦ a0Sol Q₀ (rayCoordT y₀ yStar (0, m z))) 0 0 := by
    simpa [Function.comp_def] using
      ((contDiff_a0Sol hQ₀).differentiable (by simp) _).hasDerivAt.scomp 0 hT_hd
  have hN0 : rayCoordN y₀ yStar (0, m 0) = 0 := by simpa using hn_jets.1.self_of_nhds
  have hNsq_d : HasDerivAt (fun z ↦ (rayCoordN y₀ yStar (0, m z) : ℂ) ^ 2) 0 0 := by
    have h1 : HasDerivAt (fun z ↦ (rayCoordN y₀ yStar (0, m z) : ℂ))
        ((deriv (fun z ↦ rayCoordN y₀ yStar (0, m z)) 0 : ℝ) : ℂ) 0 := by
      simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
        ((hN_cd.differentiable (by norm_num) 0).hasDerivAt)
    simpa [hN0] using h1.fun_pow 2
  have ha2_diff : DifferentiableAt ℝ (fun z ↦ a2Sol Q₀ (rayCoordT y₀ yStar (0, m z)) / 2) 0 :=
    (((contDiff_a2Sol hQ₀).differentiable (by simp) _).comp 0 hT_hd.differentiableAt).div_const 2
  have hfn_eq : (fun z : ℝ ↦ rayCenteredBeamAmp Q₀ y₀ yStar 0 (0, m z)) =
      fun z : ℝ ↦ a0Sol Q₀ (rayCoordT y₀ yStar (0, m z)) +
        (rayCoordN y₀ yStar (0, m z) : ℂ) ^ 2 *
          (a2Sol Q₀ (rayCoordT y₀ yStar (0, m z)) / 2) := by
    ext z; simp only [rayCenteredBeamAmp_def, ↓reduceIte]; ring
  rw [bTilde_def, show (fun z : ℝ ↦ A 0 (0, m (0 + z))) = fun z : ℝ ↦ A 0 (0, m z)
      from by ext z; rw [zero_add],
    iteratedDeriv_one, hslice.deriv_eq, hfn_eq,
    (ha0_d.fun_add (by simpa [hN0] using hNsq_d.fun_mul ha2_diff.hasDerivAt)).deriv]
  simp

/-- Derivation of `\label{a2_0}` directly from the `(x, s)` jets of any beam agreeing near
`(0, 0)` with `rayCenteredBeamAmp`. -/
theorem rayCentered_coeffA2 {Q₀ yStar y0pp : ℝ} {y₀ m : ℝ → ℝ} {A : ℕ → ℝ × ℝ → ℂ}
    (hQ₀ : 0 < Q₀) (hy₀ : ContDiff ℝ 5 y₀) (hy0 : y₀ 0 = 0) (hyd : deriv y₀ 0 = 0)
    (hydd : deriv (deriv y₀) 0 = y0pp) (hnd : 1 - yStar * y0pp ≠ 0)
    (hm : ContDiff ℝ 3 m) (hm0 : m 0 = 0)
    (hinv : ∀ᶠ z in 𝓝 (0 : ℝ), XConst y₀ yStar (m z) = z)
    (hA : A 0 =ᶠ[𝓝 (0, 0)] rayCenteredBeamAmp Q₀ y₀ yStar 0) :
    coeffA2 (A 0) m 0 0 = constCoeffA2 Q₀ yStar y0pp := by
  have hm_cont := hm.continuous.continuousAt (x := (0 : ℝ))
  have hslice_ev := (slice_eventuallyEq_of_nhds hA hm0 hm_cont).1
  have ha1_ev : aTilde (A 0) m 1 =ᶠ[𝓝 0]
      fun x : ℝ ↦ -(Real.cos (theta0 y₀ (m x)) : ℂ) *
        deriv (a0Sol Q₀) (travelTime y₀ yStar (m x)) := by
    filter_upwards [hslice_ev, hinv] with x hx hix
    have hd := rayCenteredBeamAmp_slice_deriv1 hQ₀ y₀ yStar (m x)
    rw [hix] at hd; rw [aTilde_def, hx.iteratedDeriv_eq 1, iteratedDeriv_one, hd]; simp
  have ha2_0 : aTilde (A 0) m 2 0 = a2Sol Q₀ yStar / 2 := by
    rw [aTilde_def, hslice_ev.self_of_nhds.iteratedDeriv_eq 2, hm0,
      iteratedDeriv_rayCenteredBeamAmp_zero Q₀ yStar hy0 hyd]
    norm_num [div_eq_mul_inv, mul_comm]
  have hm'_0 := deriv_m_zero_of_inv hy₀ hy0 hyd hydd hm hm0 hinv hnd
  have ha0d_diff : DifferentiableAt ℝ
      (fun x : ℝ ↦ deriv (a0Sol Q₀) (travelTime y₀ yStar (m x))) 0 := by
    have hda0 : deriv (a0Sol Q₀) = fun t ↦ -(1 / 2 * phi2Sol Q₀ t * a0Sol Q₀ t) :=
      funext fun t ↦ (hasDerivAt_a0Sol hQ₀ t).deriv
    rw [hda0]
    have hcd : ContDiff ℝ 2 (fun t ↦ -(1 / 2 * phi2Sol Q₀ t * a0Sol Q₀ t)) :=
      (((contDiff_const.mul (contDiff_phi2Sol hQ₀)).mul (contDiff_a0Sol hQ₀)).neg).of_le
        (WithTop.coe_le_coe.mpr le_top)
    have hT_cd := contDiff_travelTime yStar (n := 2) (hy₀.of_le (by norm_num))
    exact ((hcd.comp (hT_cd.comp (hm.of_le (by norm_num)))).differentiable (by norm_num)) 0
  have hcos0 : -(Real.cos (theta0 y₀ (m 0)) : ℂ) = 0 := by rw [hm0, cos_theta0, hyd]; simp
  have hda1_0 : deriv (aTilde (A 0) m 1) 0 =
      ((y0pp * deriv m 0 : ℝ) : ℂ) * deriv (a0Sol Q₀) yStar := by
    rw [ha1_ev.deriv_eq, ((hasDerivAt_neg_cos_theta0_m hy₀ hyd hydd hm hm0).fun_mul
      ha0d_diff.hasDerivAt).deriv, hcos0, zero_mul, add_zero, hm0, travelTime_zero yStar hy0 hyd]
  rw [coeffA2_def, zero_add, zero_add, ha2_0, hda1_0, hm'_0,
    (hasDerivAt_a0Sol hQ₀ yStar).deriv, constCoeffA2_eq_rayCentered hQ₀]
  push_cast; ring

/-- `coeffB1` at `0` vanishes for any phase agreeing near `(0, 0)` with
`rayCenteredBeamPhase`. -/
theorem rayCentered_coeffB1 {Q₀ yStar : ℝ} {y₀ m : ℝ → ℝ} {ϕ : ℝ × ℝ → ℂ}
    (hQ₀ : 0 < Q₀) (hy0 : y₀ 0 = 0) (hyd : deriv y₀ 0 = 0)
    (hm0 : m 0 = 0) (hm_cont : ContinuousAt m 0)
    (hϕ : ϕ =ᶠ[𝓝 (0, 0)] rayCenteredBeamPhase Q₀ y₀ yStar) :
    coeffB1 ϕ m 0 0 = 0 := by
  have hslice := (slice_eventuallyEq_of_nhds hϕ hm0 hm_cont).1.self_of_nhds
  have hd3 := (rayCenteredBeamPhase_slice_derivs hQ₀ y₀ yStar 0).2.2
  rw [XConst_zero yStar hy0 hyd, cos_theta0, hyd] at hd3
  rw [coeffB1_def, pTilde_def, zero_add, hslice.iteratedDeriv_eq 3, hm0, hd3]
  simp

/-- Derivation of `\label{b2_0}` directly from the `(x, s)` jets of any phase agreeing near
`(0, 0)` with `rayCenteredBeamPhase`. -/
theorem rayCentered_coeffB2 {Q₀ yStar y0pp : ℝ} {y₀ m : ℝ → ℝ} {ϕ : ℝ × ℝ → ℂ}
    (hQ₀ : 0 < Q₀) (hy₀ : ContDiff ℝ 5 y₀) (hy0 : y₀ 0 = 0) (hyd : deriv y₀ 0 = 0)
    (hydd : deriv (deriv y₀) 0 = y0pp) (hnd : 1 - yStar * y0pp ≠ 0)
    (hm : ContDiff ℝ 3 m) (hm0 : m 0 = 0)
    (hinv : ∀ᶠ z in 𝓝 (0 : ℝ), XConst y₀ yStar (m z) = z)
    (hϕ : ϕ =ᶠ[𝓝 (0, 0)] rayCenteredBeamPhase Q₀ y₀ yStar) :
    coeffB2 ϕ m 0 0 = constCoeffB2 Q₀ yStar y0pp := by
  have hm_cont := hm.continuous.continuousAt (x := (0 : ℝ))
  have hslice_ev := (slice_eventuallyEq_of_nhds hϕ hm0 hm_cont).1
  have hp3_ev : pTilde ϕ m 3 =ᶠ[𝓝 0]
      fun x : ℝ ↦ (-(Real.cos (theta0 y₀ (m x)) : ℂ)) *
        ((1 / 2 : ℂ) * (Real.sin (theta0 y₀ (m x)) : ℂ) ^ 2 *
          deriv (phi2Sol Q₀) (travelTime y₀ yStar (m x))) := by
    filter_upwards [hslice_ev, hinv] with x hx hix
    have hd := (rayCenteredBeamPhase_slice_derivs hQ₀ y₀ yStar (m x)).2.2
    rw [hix] at hd; rw [pTilde_def, hx.iteratedDeriv_eq 3, hd]; norm_num; ring
  have hp4_0 : pTilde ϕ m 4 0 = phi4Sol Q₀ yStar / 24 := by
    rw [pTilde_def, hslice_ev.self_of_nhds.iteratedDeriv_eq 4, hm0,
      (iteratedDeriv_rayCenteredBeamPhase_zero Q₀ yStar hy0 hyd).2]
    norm_num [div_eq_mul_inv, mul_comm]
  have hm'_0 := deriv_m_zero_of_inv hy₀ hy0 hyd hydd hm hm0 hinv hnd
  have hrest_diff : DifferentiableAt ℝ
      (fun x : ℝ ↦ (1 / 2 : ℂ) * (Real.sin (theta0 y₀ (m x)) : ℂ) ^ 2 *
        deriv (phi2Sol Q₀) (travelTime y₀ yStar (m x))) 0 := by
    have hdphi : deriv (phi2Sol Q₀) = fun t ↦ -(phi2Sol Q₀ t) ^ 2 :=
      funext fun t ↦ (hasDerivAt_phi2Sol hQ₀ t).deriv
    rw [hdphi]
    have hT_cd := contDiff_travelTime yStar (n := 2) (hy₀.of_le (by norm_num))
    have hm2 : ContDiff ℝ 2 m := hm.of_le (by norm_num)
    have hsin_cd : ContDiff ℝ 2 (fun x : ℝ ↦ (Real.sin (theta0 y₀ (m x)) : ℂ) ^ 2) :=
      ((Complex.ofRealCLM.contDiff.comp Real.contDiff_sin).of_le
        (WithTop.coe_le_coe.mpr le_top)).comp
          (contDiff_theta0_m 2 (hy₀.of_le (by norm_num)) hm2) |>.pow 2
    have hphi_cd : ContDiff ℝ 2 (fun x : ℝ ↦ -(phi2Sol Q₀ (travelTime y₀ yStar (m x))) ^ 2) :=
      ((((contDiff_phi2Sol hQ₀).pow 2).neg).of_le
        (WithTop.coe_le_coe.mpr le_top)).comp (hT_cd.comp hm2)
    exact ((contDiff_const.mul hsin_cd).mul hphi_cd).differentiable (by norm_num) 0
  have hcos0 : -(Real.cos (theta0 y₀ (m 0)) : ℂ) = 0 := by rw [hm0, cos_theta0, hyd]; simp
  have hdp3_0 : deriv (pTilde ϕ m 3) 0 =
      ((y0pp * deriv m 0 : ℝ) : ℂ) * ((1 / 2 : ℂ) * deriv (phi2Sol Q₀) yStar) := by
    rw [hp3_ev.deriv_eq, ((hasDerivAt_neg_cos_theta0_m hy₀ hyd hydd hm hm0).fun_mul
      hrest_diff.hasDerivAt).deriv, hcos0, zero_mul, add_zero, hm0,
      travelTime_zero yStar hy0 hyd, sin_theta0, hyd]
    simp
  rw [coeffB2_def, zero_add, zero_add, hp4_0, hdp3_0, hm'_0,
    (hasDerivAt_phi2Sol hQ₀ yStar).deriv, rayCentered_imPhiXX hy0 hyd hm0 hm_cont hϕ,
    ← phi2Sol_im, constCoeffB2_eq_rayCentered hQ₀]
  push_cast; ring

private lemma zSlice_phase_iteratedDeriv {Q₀ yStar : ℝ} (hQ₀ : 0 < Q₀)
    {y₀ m : ℝ → ℝ} {ϕ : ℝ × ℝ → ℂ} (hy₀ : ContDiff ℝ 5 y₀) (hyd : deriv y₀ 0 = 0)
    (hm : ContDiff ℝ 3 m) (hm0 : m 0 = 0)
    (hinv : ∀ᶠ z in 𝓝 (0 : ℝ), XConst y₀ yStar (m z) = z)
    (hϕ : ϕ =ᶠ[𝓝 (0, 0)] rayCenteredBeamPhase Q₀ y₀ yStar) {k : ℕ} (hk : k ≤ 3) :
    let g2 : ℝ → ℂ := fun z ↦
      (Real.sin (theta0 y₀ (m z)) : ℂ) ^ 2 * phi2Sol Q₀ (rayCoordT y₀ yStar (0, m z)) / 2
    iteratedDeriv k (fun z : ℝ ↦ ϕ (0, m (0 + z))) 0 =
      ((iteratedDeriv k (fun z : ℝ ↦ rayCoordT y₀ yStar (0, m z)) 0 : ℝ) : ℂ) +
        iteratedDeriv k (fun z : ℝ ↦ (z : ℂ) ^ 2 * g2 z) 0 := by
  intro g2
  have hslice_z := (slice_eventuallyEq_of_nhds hϕ hm0 hm.continuous.continuousAt).2
  have hn_jets := rayCoordN_zero_m_jets hy₀ hyd hm hm0 hinv
  have hT_cd := contDiff_rayCoordT_zero_m yStar 3 (hy₀.of_le (by norm_num)) hm
  obtain ⟨hg2_cd, hg4_cd⟩ := contDiff_phi_quad_quart_zero_m hQ₀ hy₀ hm
  let g4 : ℝ → ℂ := fun z ↦
    (Real.sin (theta0 y₀ (m z)) : ℂ) ^ 4 * phi4Sol Q₀ (rayCoordT y₀ yStar (0, m z)) / 24
  let t0 : ℝ → ℂ := fun z ↦ (rayCoordT y₀ yStar (0, m z) : ℂ)
  let t2 : ℝ → ℂ := fun z ↦ (z : ℂ) ^ 2 * g2 z
  let t4 : ℝ → ℂ := fun z ↦ (z : ℂ) ^ 4 * g4 z
  have hfn_ev : (fun z : ℝ ↦ ϕ (0, m (0 + z))) =ᶠ[𝓝 0] fun z : ℝ ↦ (t0 z + t2 z) + t4 z := by
    filter_upwards [hslice_z, hn_jets.1] with z hz hnz
    simp only [zero_add, hz, rayCenteredBeamPhase_def, hnz, t0, t2, t4, g2, g4]; push_cast; ring
  have htop : ((k : ℕ∞) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hk3 : (k : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hk
  have hT_cdC : ContDiffAt ℝ k t0 0 :=
    ((Complex.ofRealCLM.contDiff.of_le htop).comp (hT_cd.of_le hk3)).contDiffAt
  have ht2_cd : ContDiffAt ℝ k t2 0 :=
    ((Complex.ofRealCLM.contDiff.pow 2).of_le htop).contDiffAt.mul (hg2_cd.of_le hk3).contDiffAt
  have ht4_cd : ContDiffAt ℝ k t4 0 :=
    ((Complex.ofRealCLM.contDiff.pow 4).of_le htop).contDiffAt.mul (hg4_cd.of_le hk3).contDiffAt
  have ht4_dk : iteratedDeriv k t4 0 = 0 := by
    have h := iteratedDeriv_pow_mul_zero (g := g4) (k := k) (m := 4) (hg4_cd.of_le hk3).contDiffAt
    simpa [t4, show ¬ (4 ≤ k) by omega] using h
  rw [hfn_ev.iteratedDeriv_eq k, iteratedDeriv_fun_add (hT_cdC.add ht2_cd) ht4_cd,
    iteratedDeriv_fun_add hT_cdC ht2_cd, iteratedDeriv_ofReal_comp hT_cd k hk 0, ht4_dk, add_zero]

/-- Derivation of `\label{c1_0}` directly from the `(x, s)` jets of any phase agreeing near
`(0, 0)` with `rayCenteredBeamPhase`. -/
theorem rayCentered_coeffC1 {Q₀ yStar y0pp : ℝ} {y₀ m : ℝ → ℝ} {ϕ : ℝ × ℝ → ℂ}
    (hQ₀ : 0 < Q₀) (hy₀ : ContDiff ℝ 5 y₀) (hy0 : y₀ 0 = 0) (hyd : deriv y₀ 0 = 0)
    (hydd : deriv (deriv y₀) 0 = y0pp) (hnd : 1 - yStar * y0pp ≠ 0)
    (hm : ContDiff ℝ 3 m) (hm0 : m 0 = 0)
    (hinv : ∀ᶠ z in 𝓝 (0 : ℝ), XConst y₀ yStar (m z) = z)
    (hϕ : ϕ =ᶠ[𝓝 (0, 0)] rayCenteredBeamPhase Q₀ y₀ yStar) :
    coeffC1 ϕ m 0 = constCoeffC1 Q₀ yStar y0pp := by
  have hm_cont := hm.continuous.continuousAt (x := (0 : ℝ))
  have ht_jets := rayCoordT_zero_m_jets hy₀ hy0 hyd hydd hm hm0 hinv
  have hn_jets := rayCoordN_zero_m_jets hy₀ hyd hm hm0 hinv
  have hm'_0 := deriv_m_zero_of_inv hy₀ hy0 hyd hydd hm hm0 hinv hnd
  obtain ⟨hg2_cd, _⟩ := contDiff_phi_quad_quart_zero_m hQ₀ (yStar := yStar) hy₀ hm
  have hz2 := zSlice_phase_iteratedDeriv hQ₀ hy₀ hyd hm hm0 hinv hϕ (k := 2) (by norm_num)
  have ht2_d2 := iteratedDeriv_pow_mul_zero
    (g := fun z ↦ (Real.sin (theta0 y₀ (m z)) : ℂ) ^ 2 *
      phi2Sol Q₀ (rayCoordT y₀ yStar (0, m z)) / 2)
    (k := 2) (m := 2) (hg2_cd.of_le (by norm_num)).contDiffAt
  have hr2 : rTilde ϕ m 2 0 = (((y0pp * deriv m 0 : ℝ) : ℂ) + phi2Sol Q₀ yStar) / 2 := by
    rw [rTilde_def, hz2, ht_jets.2.2, ht2_d2]
    simp only [le_rfl, ↓reduceIte, Nat.sub_self, iteratedDeriv_zero, hn_jets.2.2, ht_jets.1,
      Complex.ofReal_one, one_pow, one_mul, Nat.choose_self, Nat.factorial_two, Nat.cast_one,
      Nat.cast_ofNat]
    norm_num [div_eq_mul_inv, mul_comm]; ring
  rw [coeffC1_def, hr2, rayCentered_imPhiXX hy0 hyd hm0 hm_cont hϕ, ← phi2Sol_im,
    constCoeffC1_eq_rayCentered hQ₀, hm'_0]
  have hre : ((((y0pp * (1 - yStar * y0pp)⁻¹ : ℝ) : ℂ) + phi2Sol Q₀ yStar) / 2).re =
      ((phi2Sol Q₀ yStar).re + (1 - yStar * y0pp)⁻¹ * y0pp) / 2 := by
    rw [Complex.div_ofNat_re, Complex.add_re, Complex.ofReal_re]; ring
  rw [hre]; ring

/-- Under the symmetry condition `iteratedDeriv 3 y₀ 0 = 0`, both `rTilde ϕ m 3 0` and
`coeffC2 ϕ m 0 0` vanish. -/
theorem rayCentered_coeffC2 {Q₀ yStar y0pp : ℝ} {y₀ m : ℝ → ℝ} {ϕ : ℝ × ℝ → ℂ}
    (hQ₀ : 0 < Q₀) (hy₀ : ContDiff ℝ 5 y₀) (hy0 : y₀ 0 = 0) (hyd : deriv y₀ 0 = 0)
    (hydd : deriv (deriv y₀) 0 = y0pp) (hyddd : iteratedDeriv 3 y₀ 0 = 0)
    (hm : ContDiff ℝ 3 m) (hm0 : m 0 = 0)
    (hinv : ∀ᶠ z in 𝓝 (0 : ℝ), XConst y₀ yStar (m z) = z)
    (hϕ : ϕ =ᶠ[𝓝 (0, 0)] rayCenteredBeamPhase Q₀ y₀ yStar) :
    rTilde ϕ m 3 0 = 0 ∧ coeffC2 ϕ m 0 0 = 0 := by
  have hm_cont := hm.continuous.continuousAt (x := (0 : ℝ))
  have hslice_ev := slice_eventuallyEq_of_nhds hϕ hm0 hm_cont
  have ht_jets := rayCoordT_zero_m_jets hy₀ hy0 hyd hydd hm hm0 hinv
  have hn_jets := rayCoordN_zero_m_jets hy₀ hyd hm hm0 hinv
  have hth_cd : ContDiff ℝ 4 (theta0 y₀) := contDiff_theta0 (n := 4) hy₀
  have hT_cd := contDiff_rayCoordT_zero_m yStar 3 (hy₀.of_le (by norm_num)) hm
  have hth_m_cd : ContDiff ℝ 3 (fun w ↦ theta0 y₀ (m w)) := (hth_cd.of_le (by norm_num)).comp hm
  have hsin_cd : ContDiff ℝ 3 (fun z ↦ Real.sin (theta0 y₀ (m z))) :=
    (Real.contDiff_sin.of_le (WithTop.coe_le_coe.mpr le_top)).comp hth_m_cd
  have hcos_cd : ContDiff ℝ 3 (fun z ↦ Real.cos (theta0 y₀ (m z))) :=
    (Real.contDiff_cos.of_le (WithTop.coe_le_coe.mpr le_top)).comp hth_m_cd
  have hy1 : ContDiff ℝ 4 (deriv y₀) := contDiff_deriv_of_succ' hy₀
  have hy2 : ContDiff ℝ 3 (deriv (deriv y₀)) := contDiff_deriv_of_succ' hy1
  have hy3_0 : deriv (deriv (deriv y₀)) 0 = 0 := by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using hyddd
  have hd0 : HasDerivAt y₀ 0 0 := by
    simpa [hyd] using (hy₀.differentiable (by norm_num) 0).hasDerivAt
  have hd1 : HasDerivAt (deriv y₀) y0pp 0 := by
    simpa [hydd] using (hy1.differentiable (by norm_num) 0).hasDerivAt
  have hd2 : HasDerivAt (deriv (deriv y₀)) 0 0 := by
    simpa [hy3_0] using (hy2.differentiable (by norm_num) 0).hasDerivAt
  have hX_d2 : deriv (deriv (XConst y₀ yStar)) 0 = 0 := by
    have hX1 : deriv (XConst y₀ yStar) = fun s ↦
        1 - deriv (deriv y₀) s * (yStar - y₀ s) + deriv y₀ s ^ 2 := funext fun s ↦ by
      have hX := (hasDerivAt_id s).fun_sub ((hy1.differentiable (by norm_num) s).hasDerivAt.fun_mul
        ((hasDerivAt_const s yStar).fun_sub (hy₀.differentiable (by norm_num) s).hasDerivAt))
      change deriv (fun τ ↦ id τ - deriv y₀ τ * (yStar - y₀ τ)) s = _
      rw [hX.deriv]; ring
    rw [hX1, (((hasDerivAt_const (0 : ℝ) 1).fun_sub
      (hd2.fun_mul ((hasDerivAt_const 0 yStar).fun_sub hd0))).fun_add (hd1.fun_pow 2)).deriv,
      hy0, hyd]; ring
  have hm_d2 : deriv (deriv m) 0 = 0 := by
    have hX_cd := contDiff_XConst yStar (n := 4) hy₀
    have hinv_eq : (fun z : ℝ ↦ XConst y₀ yStar (m z)) =ᶠ[𝓝 0] id := hinv
    have h1 : (fun z : ℝ ↦ deriv (XConst y₀ yStar) (m z) * deriv m z) =ᶠ[𝓝 0] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hinv_eq.deriv] with z hz
      have hcomp := ((hX_cd.differentiable (by norm_num) (m z)).hasDerivAt.comp z
        (hm.differentiable (by norm_num) z).hasDerivAt).deriv
      change deriv (fun w : ℝ ↦ XConst y₀ yStar (m w)) z = _ at hcomp
      rw [← hcomp]; simpa using hz
    have h2 := h1.deriv.self_of_nhds
    have hdX' : HasDerivAt (fun z ↦ deriv (XConst y₀ yStar) (m z)) 0 0 := by
      simpa [Function.comp_def, hm0, hX_d2] using
        (((contDiff_deriv_of_succ' hX_cd).differentiable (by norm_num) (m 0)).hasDerivAt).comp 0
          (hm.differentiable (by norm_num) 0).hasDerivAt
    have hdm' := ((contDiff_deriv_of_succ' hm).differentiable (by norm_num) 0).hasDerivAt
    rw [(hdX'.fun_mul hdm').deriv, deriv_const'] at h2; simp only [zero_mul, zero_add] at h2
    exact (mul_eq_zero.mp h2).resolve_left fun h ↦ by have h10 := h1.self_of_nhds; simp [h] at h10
  have hcos_d2 : deriv (deriv (fun w ↦ Real.cos (theta0 y₀ (m w)))) 0 = 0 := by
    have h1 : deriv (fun w ↦ Real.cos (theta0 y₀ (m w))) =
        fun w ↦ -Real.sin (theta0 y₀ (m w)) * (deriv (theta0 y₀) (m w) * deriv m w) :=
      funext fun w ↦ by
        simpa [Function.comp_def] using ((Real.hasDerivAt_cos (theta0 y₀ (m w))).comp w
          ((hth_cd.differentiable (by norm_num) (m w)).hasDerivAt.comp w
            (hm.differentiable (by norm_num) w).hasDerivAt)).deriv
    have hth''_0 : deriv (deriv (theta0 y₀)) 0 = 0 := by
      have hth1 : deriv (theta0 y₀) = fun s ↦ deriv (deriv y₀) s / (1 + deriv y₀ s ^ 2) :=
        funext fun s ↦ by
          have hd :=
            ((hy1.differentiable (by norm_num) s).hasDerivAt.arctan).const_add (Real.pi / 2)
          change deriv (fun τ ↦ Real.pi / 2 + Real.arctan (deriv y₀ τ)) s = _
          rw [hd.deriv]; ring
      have hd_den : HasDerivAt (fun s ↦ 1 + deriv y₀ s ^ 2) 0 0 := by
        simpa [hyd] using (hd1.fun_pow 2).const_add 1
      rw [hth1, (hd2.fun_div hd_den (by positivity : 1 + deriv y₀ 0 ^ 2 ≠ 0)).deriv]; simp
    have hnsin_d : HasDerivAt (fun w ↦ -Real.sin (theta0 y₀ (m w))) 0 0 := by
      simpa [hn_jets.2.1] using (hsin_cd.differentiable (by norm_num) 0).hasDerivAt.fun_neg
    have h1d : HasDerivAt (fun w ↦ deriv (theta0 y₀) (m w)) 0 0 := by
      simpa [Function.comp_def, hm0, hth''_0] using
        (((contDiff_deriv_of_succ' hth_cd).differentiable (by norm_num) (m 0)).hasDerivAt).comp 0
          (hm.differentiable (by norm_num) 0).hasDerivAt
    have h2d : HasDerivAt (deriv m) 0 0 := by
      simpa [hm_d2] using ((contDiff_deriv_of_succ' hm).differentiable (by norm_num) 0).hasDerivAt
    rw [h1]; simpa using (hnsin_d.fun_mul (h1d.fun_mul h2d)).deriv
  have hT_d3 : iteratedDeriv 3 (fun z ↦ rayCoordT y₀ yStar (0, m z)) 0 = 0 := by
    have hderiv_ev := hasDerivAt_rayCoordT_zero_m (hy₀.of_le (by norm_num))
      (hm.of_le (by norm_num)) hinv
    have hneg_cd : ContDiffAt ℝ 2 (fun z : ℝ ↦ -z) 0 :=
      (contDiff_id.neg.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ', hderiv_ev.iteratedDeriv_eq 2,
      show (fun z : ℝ ↦ -z * deriv (fun w ↦ Real.cos (theta0 y₀ (m w))) z) =
        (fun z : ℝ ↦ -z) * deriv (fun w ↦ Real.cos (theta0 y₀ (m w))) from rfl,
      iteratedDeriv_mul hneg_cd (contDiff_deriv_of_succ' hcos_cd).contDiffAt]
    have hneg1 : deriv (fun z : ℝ ↦ -z) = fun _ : ℝ ↦ (-1 : ℝ) :=
      funext fun z ↦ (hasDerivAt_id z).fun_neg.deriv
    have hneg2 : iteratedDeriv 2 (fun z : ℝ ↦ -z) 0 = 0 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hneg1]; simp
    simp [Finset.sum_range_succ, iteratedDeriv_one, hneg2, hcos_d2]
  obtain ⟨hg2_cd, _⟩ := contDiff_phi_quad_quart_zero_m hQ₀ hy₀ hm
  have hz3 := zSlice_phase_iteratedDeriv hQ₀ hy₀ hyd hm hm0 hinv hϕ (k := 3) le_rfl
  let g2 : ℝ → ℂ := fun z ↦
    (Real.sin (theta0 y₀ (m z)) : ℂ) ^ 2 * phi2Sol Q₀ (rayCoordT y₀ yStar (0, m z)) / 2
  have hg2_d1 : deriv g2 0 = 0 := by
    have hs_d : HasDerivAt (fun z ↦ (Real.sin (theta0 y₀ (m z)) : ℂ) ^ 2) 0 0 := by
      have h1 : HasDerivAt (fun z ↦ (Real.sin (theta0 y₀ (m z)) : ℂ)) 0 0 := by
        simpa [Function.comp_def, hn_jets.2.1] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
          ((hsin_cd.differentiable (by norm_num) 0).hasDerivAt)
      simpa using h1.fun_pow 2
    have hp_d : HasDerivAt (fun z ↦ phi2Sol Q₀ (rayCoordT y₀ yStar (0, m z))) 0 0 := by
      have hT_d : HasDerivAt (fun z ↦ rayCoordT y₀ yStar (0, m z)) 0 0 := by
        simpa [ht_jets.2.1] using (hT_cd.differentiable (by norm_num) 0).hasDerivAt
      simpa [Function.comp_def] using
        ((contDiff_phi2Sol hQ₀).differentiable (by simp) _).hasDerivAt.scomp 0 hT_d
    simpa [g2] using ((hs_d.fun_mul hp_d).div_const 2).deriv
  have ht2_d3 : iteratedDeriv 3 (fun z : ℝ ↦ (z : ℂ) ^ 2 * g2 z) 0 = 0 := by
    simpa [hg2_d1] using iteratedDeriv_pow_mul_zero (g := g2) (k := 3) (m := 2) hg2_cd.contDiffAt
  have hr3 : rTilde ϕ m 3 0 = 0 := by
    rw [rTilde_def, hz3, hT_d3, ht2_d3]; simp
  have hp3 : pTilde ϕ m 3 0 = 0 := by
    have hd3 := (rayCenteredBeamPhase_slice_derivs hQ₀ y₀ yStar 0).2.2
    rw [XConst_zero yStar hy0 hyd, cos_theta0, hyd] at hd3
    rw [pTilde_def, hslice_ev.1.self_of_nhds.iteratedDeriv_eq 3, hm0, hd3]; simp
  refine ⟨hr3, ?_⟩; rw [coeffC2_def, hr3, hp3]; simp

/-- `termE12` at `0` matches `constCoeffE12 Q₀ yStar y0pp` unconditionally from
`y₀(0) = y₀'(0) = 0, y₀''(0) = y0pp` (no assumption on `y₀'''(0)` needed). -/
theorem rayCentered_termE12 {Q₀ yStar y0pp : ℝ} {y₀ m : ℝ → ℝ}
    {A : ℕ → ℝ × ℝ → ℂ} {ϕ : ℝ × ℝ → ℂ}
    (hQ₀ : 0 < Q₀) (hy₀ : ContDiff ℝ 5 y₀) (hy0 : y₀ 0 = 0) (hyd : deriv y₀ 0 = 0)
    (hydd : deriv (deriv y₀) 0 = y0pp) (hnd : 1 - yStar * y0pp ≠ 0)
    (hm : ContDiff ℝ 3 m) (hm0 : m 0 = 0)
    (hinv : ∀ᶠ z in 𝓝 (0 : ℝ), XConst y₀ yStar (m z) = z)
    (hA : A 0 =ᶠ[𝓝 (0, 0)] rayCenteredBeamAmp Q₀ y₀ yStar 0)
    (hϕ : ϕ =ᶠ[𝓝 (0, 0)] rayCenteredBeamPhase Q₀ y₀ yStar) :
    termE12 (A 0) ϕ m 0 0 0 = constCoeffE12 Q₀ yStar y0pp := by
  have hm_cont := hm.continuous.continuousAt (x := (0 : ℝ))
  rw [termE12_def, rayCentered_coeffA1 hQ₀ hy0 hyd hm0 hm_cont hA,
    rayCentered_coeffA2 hQ₀ hy₀ hy0 hyd hydd hnd hm hm0 hinv hA,
    rayCentered_coeffC1 hQ₀ hy₀ hy0 hyd hydd hnd hm hm0 hinv hϕ,
    deriv_m_zero_of_inv hy₀ hy0 hyd hydd hm hm0 hinv hnd, constCoeffE12_def]
  ring

/-- `termE22` at `0` matches `constCoeffE22 Q₀ yStar y0pp` unconditionally from
`y₀(0) = y₀'(0) = 0, y₀''(0) = y0pp`. -/
theorem rayCentered_termE22 {Q₀ yStar y0pp : ℝ} {y₀ m : ℝ → ℝ}
    {A : ℕ → ℝ × ℝ → ℂ} {ϕ : ℝ × ℝ → ℂ}
    (hQ₀ : 0 < Q₀) (hy₀ : ContDiff ℝ 5 y₀) (hy0 : y₀ 0 = 0) (hyd : deriv y₀ 0 = 0)
    (hydd : deriv (deriv y₀) 0 = y0pp) (hnd : 1 - yStar * y0pp ≠ 0)
    (hm : ContDiff ℝ 3 m) (hm0 : m 0 = 0)
    (hinv : ∀ᶠ z in 𝓝 (0 : ℝ), XConst y₀ yStar (m z) = z)
    (hA : A 0 =ᶠ[𝓝 (0, 0)] rayCenteredBeamAmp Q₀ y₀ yStar 0)
    (hϕ : ϕ =ᶠ[𝓝 (0, 0)] rayCenteredBeamPhase Q₀ y₀ yStar) :
    termE22 (A 0) ϕ m 0 0 = constCoeffE22 Q₀ yStar y0pp := by
  have hm_cont := hm.continuous.continuousAt (x := (0 : ℝ))
  rw [termE22_def, rayCentered_amp_zero hy0 hyd hm0 hA,
    rayCentered_coeffB1 hQ₀ hy0 hyd hm0 hm_cont hϕ,
    rayCentered_coeffB2 hQ₀ hy₀ hy0 hyd hydd hnd hm hm0 hinv hϕ,
    rayCentered_coeffC1 hQ₀ hy₀ hy0 hyd hydd hnd hm hm0 hinv hϕ,
    deriv_m_zero_of_inv hy₀ hy0 hyd hydd hm hm0 hinv hnd, constCoeffE22_def]
  ring

/-- `cBar` at `0` matches `constCoeffCStar Q₀ yStar y0pp ω` unconditionally. -/
theorem rayCentered_cBar {Q₀ yStar y0pp ω : ℝ} {y₀ m : ℝ → ℝ}
    {A : ℕ → ℝ × ℝ → ℂ} {ϕ : ℝ × ℝ → ℂ}
    (hQ₀ : 0 < Q₀) (hy₀ : ContDiff ℝ 5 y₀) (hy0 : y₀ 0 = 0) (hyd : deriv y₀ 0 = 0)
    (hydd : deriv (deriv y₀) 0 = y0pp) (hnd : 1 - yStar * y0pp ≠ 0)
    (hm : ContDiff ℝ 3 m) (hm0 : m 0 = 0)
    (hinv : ∀ᶠ z in 𝓝 (0 : ℝ), XConst y₀ yStar (m z) = z)
    (hA : A 0 =ᶠ[𝓝 (0, 0)] rayCenteredBeamAmp Q₀ y₀ yStar 0)
    (hϕ : ϕ =ᶠ[𝓝 (0, 0)] rayCenteredBeamPhase Q₀ y₀ yStar) :
    cBar (A 0) ϕ m 0 0 ω 0 = constCoeffCStar Q₀ yStar y0pp ω := by
  simp only [cBar_def, show Even (0 : ℕ) from ⟨0, rfl⟩, ↓reduceIte,
    rayCentered_phase_zero hy0 hyd hm0 hϕ,
    rayCentered_termE12 hQ₀ hy₀ hy0 hyd hydd hnd hm hm0 hinv hA hϕ,
    rayCentered_termE22 hQ₀ hy₀ hy0 hyd hydd hnd hm hm0 hinv hA hϕ,
    constCoeffCStar_def]

/-- `cStar` at `0` matches `constCoeffCStar Q₀ yStar y0pp ω` for any beam agreeing near `(0, 0)`
with `rayCenteredBeam*`, proving that `C*(0)` depends only on `Q₀`, `y*`, and `y₀''(0)`
(`gb_arXiv2.tex:1437`). -/
theorem rayCentered_cStar {Q₀ yStar y0pp ω : ℝ} {y₀ m : ℝ → ℝ}
    {A : ℕ → ℝ × ℝ → ℂ} {ϕ : ℝ × ℝ → ℂ}
    (hQ₀ : 0 < Q₀) (hy₀ : ContDiff ℝ 5 y₀) (hy0 : y₀ 0 = 0) (hyd : deriv y₀ 0 = 0)
    (hydd : deriv (deriv y₀) 0 = y0pp) (hnd : 1 - yStar * y0pp ≠ 0)
    (hm : ContDiff ℝ 3 m) (hm0 : m 0 = 0)
    (hinv : ∀ᶠ z in 𝓝 (0 : ℝ), XConst y₀ yStar (m z) = z)
    (hA : A 0 =ᶠ[𝓝 (0, 0)] rayCenteredBeamAmp Q₀ y₀ yStar 0)
    (hϕ : ϕ =ᶠ[𝓝 (0, 0)] rayCenteredBeamPhase Q₀ y₀ yStar) :
    cStar A ϕ m 0 ω 0 = constCoeffCStar Q₀ yStar y0pp ω := by
  rw [cStar_def]; simp only [Nat.zero_div, zero_add, Finset.sum_range_one, Nat.cast_zero,
    neg_zero, zpow_zero, mul_zero, Nat.sub_zero, one_mul]
  exact rayCentered_cBar hQ₀ hy₀ hy0 hyd hydd hnd hm hm0 hinv hA hϕ

end RayCenteredJets

end Papers.arxiv_0908_3416
