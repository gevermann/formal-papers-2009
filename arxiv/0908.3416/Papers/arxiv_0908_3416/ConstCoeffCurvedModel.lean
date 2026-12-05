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
public import Papers.arxiv_0908_3416.ConstCoeffCurved
public import Papers.arxiv_0908_3416.ConstCoeffModel
public import Papers.arxiv_0908_3416.MainTheorem
public import Papers.arxiv_0908_3416.Prelims
public import Papers.arxiv_0908_3416.Setup
public import Papers.arxiv_0908_3416.TaylorBounds
public import Papers.arxiv_0908_3416.TaylorDefs

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Globally Valid Curved-Source Model, Relative Error Bridges, and Formalization Notes

Formalization of a globally valid curved-source ($y_0''(0) = -1$) Gaussian beam model in Section 5
of Motamed and Runborg (2010), `arXiv:0908.3416v2` (`gb_arXiv2.tex`),
together with bridges to `constCoeffCStar`, `constCoeffBeamWidth`, `constRelError`, `main_thm`,
and genuine-carrier counterexamples to the curved-source statement discrepancies.

## Main declarations

* `Papers.«arxiv-0908.3416».constCurvedY0`, `Papers.«arxiv-0908.3416».constCurvedY0_def`,
  `Papers.«arxiv-0908.3416».constCurvedX`, `Papers.«arxiv-0908.3416».constCurvedX_def`,
  `Papers.«arxiv-0908.3416».constCurvedY0_central_jets`:
  compactly supported smooth concave-at-0 curve `y₀` with `y₀(0) = y₀'(0) = 0`, `y₀''(0) = -1`,
  `y₀'''(0) = 0`, and global non-caustic ray map `X(s) = XConst y₀ y* s` (`X'(s) ≥ 1/16`).
* `Papers.«arxiv-0908.3416».constCurvedPhase`, `Papers.«arxiv-0908.3416».constCurvedPhase_def`,
  `Papers.«arxiv-0908.3416».constCurvedAmp`, `Papers.«arxiv-0908.3416».constCurvedAmp_def`:
  globally bounded and tempered Gaussian beam amplitude and phase agreeing with
  `rayCenteredBeam*` near the central ray.
* `Papers.«arxiv-0908.3416».constCurved_assumpA1`,
  `Papers.«arxiv-0908.3416».constCurved_assumpA2`,
  `Papers.«arxiv-0908.3416».constCurvedX_assumpA3`,
  `Papers.«arxiv-0908.3416».constCurved_assumpA4`,
  `Papers.«arxiv-0908.3416».constCurved_isCentralRayPhase`,
  `Papers.«arxiv-0908.3416».constCurved_intendedDomain_witness`:
  verification of all standing assumptions `(A1)`–`(A5)` and `IsCentralRayPhase`.
* `Papers.«arxiv-0908.3416».constCurved_cStar`,
  `Papers.«arxiv-0908.3416».constCurved_beamWidth`,
  `Papers.«arxiv-0908.3416».constCurved_relError`:
  exact evaluation of `cStar`, `beamWidth`, and relative Taylor error against `constCoeffCStar`,
  `constCoeffBeamWidth`, and `constRelError`.
* `Papers.«arxiv-0908.3416».constCurved_erratum_E_even_2_phase_sign`,
  `Papers.«arxiv-0908.3416».constCurved_erratum_E_rel_c_missing_modulus`,
  `Papers.«arxiv-0908.3416».constCurved_main_thm_nonvacuous`:
  genuine curved-source discrepancy disproofs and joint non-vacuity of `main_thm`.

## Source correspondence

* `gb_arXiv2.tex` (`arXiv:0908.3416v2`, lines 1439–1511):
  curved-source case $y_0''(0) = -1$, Eq. (59), and $|E_{\rm rel}^{\rm c}|$.

## Formalization notes

* Eq. (59) (`gb_arXiv2.tex`, lines 1453–1457) writes $e^{-i \omega y^*}$ instead of
  $e^{+i \omega y^*}$ consistent with Eq. (37); verified on the genuine curved carrier by
  `constCurved_erratum_E_even_2_phase_sign`.
* §5 $|E_{\rm rel}^{\rm c}|$ (`gb_arXiv2.tex`, lines 1473–1479) omits modulus bars around the
  non-real complex numerators; verified by `constCurved_erratum_E_rel_c_missing_modulus`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_0908_3416

open Filter MeasureTheory Set Real Complex
open scoped Real Topology

/-! ### 1. Compactly Supported Concave-at-Zero Curve and Global Non-Caustic Map -/

section CurvedSourceModel

/-- Uniform $C^1$ norm bound on the unit radial cutoff `smoothRadialCutoff 1`. -/
def cutoffK1 : ℝ :=
  sSup ((fun u : ℝ ↦ |deriv (smoothRadialCutoff 1) u|) '' Set.Icc (-1) 1)

/-- Uniform $C^2$ norm bound on the unit radial cutoff `smoothRadialCutoff 1`. -/
def cutoffK2 : ℝ :=
  sSup ((fun u : ℝ ↦ |iteratedDeriv 2 (smoothRadialCutoff 1) u|) '' Set.Icc (-1) 1)

private lemma smoothRadialCutoff_nonneg {α : ℝ} (t : ℝ) : 0 ≤ smoothRadialCutoff α t := by
  rw [smoothRadialCutoff_def]; exact Real.smoothTransition.nonneg _

private lemma smoothRadialCutoff_le_one {α : ℝ} (t : ℝ) : smoothRadialCutoff α t ≤ 1 := by
  rw [smoothRadialCutoff_def]; exact Real.smoothTransition.le_one _

private lemma smoothRadialCutoff_even (α t : ℝ) :
    smoothRadialCutoff α (-t) = smoothRadialCutoff α t := by
  simp only [smoothRadialCutoff_def, neg_sq]

private lemma smoothRadialCutoff_scale {R : ℝ} (hR : 0 < R) (s : ℝ) :
    smoothRadialCutoff R s = smoothRadialCutoff 1 (s / R) := by
  rw [smoothRadialCutoff_def, smoothRadialCutoff_def]; congr 1; field_simp [hR.ne']

private lemma smoothRadialCutoff_deriv_bound {R : ℝ} (hR : 1 ≤ R) (s : ℝ) :
    |deriv (smoothRadialCutoff R) s| ≤ max cutoffK1 0 / R ∧
      |iteratedDeriv 2 (smoothRadialCutoff R) s| ≤ max cutoffK2 0 / R ^ 2 := by
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hA5 := assumpA5_smoothRadialCutoff zero_lt_one
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (smoothRadialCutoff 1) := hA5.2.1
  have hcd1 : ContDiff ℝ (⊤ : ℕ∞) (deriv (smoothRadialCutoff 1)) :=
    (contDiff_infty_iff_deriv.mp hcd).2
  have hcd2 : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv (smoothRadialCutoff 1))) :=
    (contDiff_infty_iff_deriv.mp hcd1).2
  have h2eq : iteratedDeriv 2 (smoothRadialCutoff 1) = deriv (deriv (smoothRadialCutoff 1)) := by
    ext u; rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hzero : ∀ u : ℝ, 1 < |u| →
      deriv (smoothRadialCutoff 1) u = 0 ∧ iteratedDeriv 2 (smoothRadialCutoff 1) u = 0 := by
    intro u hu
    have hev : smoothRadialCutoff 1 =ᶠ[𝓝 u] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hu] with v hv
      exact hA5.2.2.2 v hv
    refine ⟨by rw [hev.deriv_eq]; simp, ?_⟩
    rw [hev.iteratedDeriv_eq 2, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
      iteratedDeriv_one, deriv_const']; simp
  have hk_bound {g : ℝ → ℝ} (hg : Continuous fun u : ℝ ↦ |g u|)
      (hz : ∀ u : ℝ, 1 < |u| → g u = 0) (u : ℝ) :
      |g u| ≤ max (sSup ((fun x : ℝ ↦ |g x|) '' Set.Icc (-1) 1)) 0 := by
    rcases le_or_gt |u| 1 with hu | hu
    · exact (le_csSup (isCompact_Icc.image hg).bddAbove ⟨u, abs_le.mp hu, rfl⟩).trans
        (le_max_left _ _)
    · rw [hz u hu, abs_zero]; exact le_max_right _ _
  have hk1 := hk_bound hcd1.continuous.abs (fun u hu ↦ (hzero u hu).1)
  have hk2 := hk_bound (by rw [h2eq]; exact hcd2.continuous.abs) (fun u hu ↦ (hzero u hu).2)
  have hscale : smoothRadialCutoff R = fun x ↦ smoothRadialCutoff 1 (x / R) :=
    funext (smoothRadialCutoff_scale hR_pos)
  have hd1 : deriv (smoothRadialCutoff R) =
      fun x : ℝ ↦ R⁻¹ * deriv (smoothRadialCutoff 1) (x / R) := by
    ext x; rw [hscale]
    have hdiv : HasDerivAt (fun τ : ℝ ↦ τ / R) R⁻¹ x := by
      simpa using (hasDerivAt_id x).div_const R
    simpa [Function.comp_def, mul_comm] using
      ((hcd.differentiable (by simp) (x / R)).hasDerivAt.comp x hdiv).deriv
  have hd2 : iteratedDeriv 2 (smoothRadialCutoff R) =
      fun x : ℝ ↦ R⁻¹ ^ 2 * iteratedDeriv 2 (smoothRadialCutoff 1) (x / R) := by
    ext x
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1, h2eq]
    have hdiv : HasDerivAt (fun τ : ℝ ↦ τ / R) R⁻¹ x := by
      simpa using (hasDerivAt_id x).div_const R
    have hc := (((hcd1.differentiable (by simp) (x / R)).hasDerivAt.comp x hdiv).const_mul
      R⁻¹).deriv
    dsimp only [Function.comp_def] at hc; rw [hc]; ring
  refine ⟨?_, ?_⟩
  · rw [hd1, abs_mul, abs_of_pos (inv_pos.mpr hR_pos), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hk1 (s / R)) hR_pos.le
  · rw [hd2, abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hR_pos), inv_pow, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hk2 (s / R)) (sq_nonneg R)

/-- Compact-support cutoff radius `R(y*)` ensuring a global non-caustic Jacobian `X'(s) ≥ 1/16`. -/
def constCurvedR (yStar : ℝ) : ℝ :=
  max 4 (48 * (max cutoffK1 0 + max cutoffK2 0 + 1) * (yStar + 1))

/-- Smooth concave-at-zero base profile `-2 y* (1 - exp(-(√(1+s²)-1)/(2 y*)))`. -/
def constCurvedY0Base (yStar s : ℝ) : ℝ :=
  -(2 * yStar) * (1 - Real.exp (-((Real.sqrt (1 + s ^ 2) - 1) / (2 * yStar))))

/-- Smooth, compactly supported concave-at-0 curve `y₀` with `y₀(0) = 0`, `y₀'(0) = 0`,
and `y₀''(0) = -1` (`gb_arXiv2.tex:1444`). -/
def constCurvedY0 (yStar s : ℝ) : ℝ :=
  smoothRadialCutoff (constCurvedR yStar) s * constCurvedY0Base yStar s

/-- Definitional unfolding of `constCurvedY0`. -/
theorem constCurvedY0_def (yStar s : ℝ) :
    constCurvedY0 yStar s =
      smoothRadialCutoff (constCurvedR yStar) s * constCurvedY0Base yStar s := rfl

/-- Receiver-line central-ray map `X(s) = XConst (constCurvedY0 yStar) yStar s` for the
curved-source model (`y₀''(0) = -1`). -/
def constCurvedX (yStar s : ℝ) : ℝ := XConst (constCurvedY0 yStar) yStar s

/-- Definitional unfolding of `constCurvedX`. -/
theorem constCurvedX_def (yStar s : ℝ) :
    constCurvedX yStar s = XConst (constCurvedY0 yStar) yStar s := rfl

private lemma constCurvedR_ge {yStar : ℝ} (_hyStar : 0 < yStar) :
    4 ≤ constCurvedR yStar ∧
      48 * (max cutoffK1 0 + max cutoffK2 0 + 1) * (yStar + 1) ≤ constCurvedR yStar :=
  ⟨le_max_left _ _, le_max_right _ _⟩

private lemma constCurvedY0Base_contDiff (yStar : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (constCurvedY0Base yStar) := by
  have heq : constCurvedY0Base yStar = fun s : ℝ ↦
      -(2 * yStar) * (1 - Real.exp (-((Real.sqrt (1 + s ^ 2) - 1) / (2 * yStar)))) := rfl
  rw [heq]
  have hsq : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ Real.sqrt (1 + s ^ 2)) :=
    (contDiff_const.add (contDiff_id.pow 2)).sqrt (fun s ↦ by positivity)
  exact contDiff_const.mul
    (contDiff_const.sub (Real.contDiff_exp.comp (((hsq.sub contDiff_const).div_const _).neg)))

private lemma constCurvedY0_contDiff {yStar : ℝ} (hyStar : 0 < yStar) :
    ContDiff ℝ (⊤ : ℕ∞) (constCurvedY0 yStar) := by
  have heq : constCurvedY0 yStar =
      fun s ↦ smoothRadialCutoff (constCurvedR yStar) s * constCurvedY0Base yStar s := rfl
  rw [heq]
  have hRpos : 0 < constCurvedR yStar := lt_of_lt_of_le (by norm_num) (constCurvedR_ge hyStar).1
  exact (assumpA5_smoothRadialCutoff hRpos).2.1.mul (constCurvedY0Base_contDiff yStar)

private lemma constCurvedY0_even (yStar s : ℝ) :
    constCurvedY0 yStar (-s) = constCurvedY0 yStar s := by
  simp only [constCurvedY0_def, constCurvedY0Base, smoothRadialCutoff_even, neg_sq]

private lemma constCurvedY0_eq_base_near_zero {yStar : ℝ} (hyStar : 0 < yStar) :
    constCurvedY0 yStar =ᶠ[𝓝 0] constCurvedY0Base yStar := by
  have hRge := (constCurvedR_ge hyStar).1
  have hA5 := assumpA5_smoothRadialCutoff (lt_of_lt_of_le (by norm_num) hRge)
  filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds
    (by norm_num : |(0 : ℝ)| < 2)] with s hs
  rw [constCurvedY0_def, hA5.2.2.1 s (by linarith), one_mul]

private lemma constCurvedY0_eq_zero_of_gt {yStar s : ℝ} (hyStar : 0 < yStar)
    (hs : constCurvedR yStar < |s|) : constCurvedY0 yStar s = 0 := by
  have hA5 := assumpA5_smoothRadialCutoff (lt_of_lt_of_le (by norm_num) (constCurvedR_ge hyStar).1)
  rw [constCurvedY0_def, hA5.2.2.2 s hs, zero_mul]

private lemma constCurvedY0Base_derivs {yStar : ℝ} (hyStar : 0 < yStar) (s : ℝ) :
    let u := Real.sqrt (1 + s ^ 2)
    let w := (u - 1) / (2 * yStar)
    0 ≤ w ∧
      constCurvedY0Base yStar s = -(2 * yStar) * (1 - Real.exp (-w)) ∧
      deriv (constCurvedY0Base yStar) s = -(s / u) * Real.exp (-w) ∧
      deriv (deriv (constCurvedY0Base yStar)) s =
        -(1 / u ^ 3) * Real.exp (-w) + (s ^ 2 / (2 * yStar * u ^ 2)) * Real.exp (-w) := by
  let u : ℝ → ℝ := fun τ ↦ Real.sqrt (1 + τ ^ 2)
  let w : ℝ → ℝ := fun τ ↦ (u τ - 1) / (2 * yStar)
  have hu_ge : ∀ τ : ℝ, 1 ≤ u τ := fun τ ↦ Real.one_le_sqrt.mpr (by linarith [sq_nonneg τ])
  have hu_pos : ∀ τ : ℝ, 0 < u τ := fun τ ↦ lt_of_lt_of_le zero_lt_one (hu_ge τ)
  have hu_d : ∀ τ : ℝ, HasDerivAt u (τ / u τ) τ := fun τ ↦ by
    have hsq : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * τ) τ := by
      simpa using ((hasDerivAt_id τ).fun_pow 2).const_add 1
    convert hsq.sqrt (by positivity : (1 + τ ^ 2 : ℝ) ≠ 0) using 1; ring
  have hw_d : ∀ τ : ℝ, HasDerivAt w (τ / (2 * yStar * u τ)) τ := fun τ ↦ by
    convert ((hu_d τ).sub_const 1).div_const (2 * yStar) using 1; ring
  have hexp_d : ∀ τ : ℝ,
      HasDerivAt (fun t : ℝ ↦ Real.exp (-w t)) (-(τ / (2 * yStar * u τ)) * Real.exp (-w τ)) τ :=
    fun τ ↦ by convert (hw_d τ).fun_neg.exp using 1; ring
  have hd1_fn : deriv (constCurvedY0Base yStar) = fun τ : ℝ ↦ -(τ / u τ) * Real.exp (-w τ) := by
    ext τ
    have hd := ((hasDerivAt_const τ (1 : ℝ)).fun_sub (hexp_d τ)).const_mul (-(2 * yStar))
    have heq : constCurvedY0Base yStar = fun t ↦ -(2 * yStar) * (1 - Real.exp (-w t)) := rfl
    rw [heq, hd.deriv]; field_simp [hyStar.ne', (hu_pos τ).ne']; ring
  have hd2_s : deriv (deriv (constCurvedY0Base yStar)) s =
      -(1 / u s ^ 3) * Real.exp (-w s) + (s ^ 2 / (2 * yStar * u s ^ 2)) * Real.exp (-w s) := by
    rw [hd1_fn]
    have hq : HasDerivAt (fun τ : ℝ ↦ -(τ / u τ)) (-(1 / u s ^ 3)) s := by
      refine (((hasDerivAt_id s).fun_div (hu_d s) (hu_pos s).ne').fun_neg).congr_deriv ?_
      have hsq : u s ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
      rw [show (u s : ℝ) ^ 3 = u s * u s ^ 2 by ring, hsq]
      field_simp [(hu_pos s).ne']
      dsimp only [id_eq]; rw [hsq]; ring
    rw [(hq.fun_mul (hexp_d s)).deriv]; ring
  exact ⟨div_nonneg (sub_nonneg.mpr (hu_ge s)) (by positivity), rfl, by rw [hd1_fn], hd2_s⟩

/-- Central-ray jets of `constCurvedY0` and `constCurvedX` at `s = 0`:
`y₀(0) = 0`, `y₀'(0) = 0`, `y₀''(0) = -1`, `y₀'''(0) = 0`, and `X(0) = 0`. -/
theorem constCurvedY0_central_jets {yStar : ℝ} (hyStar : 0 < yStar) :
    constCurvedY0 yStar 0 = 0 ∧ deriv (constCurvedY0 yStar) 0 = 0 ∧
      deriv (deriv (constCurvedY0 yStar)) 0 = -1 ∧
      iteratedDeriv 3 (constCurvedY0 yStar) 0 = 0 ∧ constCurvedX yStar 0 = 0 := by
  have hev := constCurvedY0_eq_base_near_zero hyStar
  have hd0 := constCurvedY0Base_derivs hyStar 0
  have h2 : iteratedDeriv 2 (constCurvedY0 yStar) 0 =
      iteratedDeriv 2 (constCurvedY0Base yStar) 0 := hev.iteratedDeriv_eq 2
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    iteratedDeriv_succ, iteratedDeriv_one] at h2
  have hd3 : iteratedDeriv 3 (constCurvedY0 yStar) 0 = 0 := by
    have heven_fn : (fun s : ℝ ↦ constCurvedY0 yStar (-s)) = constCurvedY0 yStar :=
      funext (constCurvedY0_even yStar)
    have h3 : iteratedDeriv 3 (fun s : ℝ ↦ constCurvedY0 yStar (-s)) 0 =
        iteratedDeriv 3 (constCurvedY0 yStar) 0 := by rw [heven_fn]
    rw [iteratedDeriv_comp_neg 3 (constCurvedY0 yStar) 0, neg_zero] at h3
    rw [show ((-1 : ℝ) ^ 3 : ℝ) = -1 by norm_num, neg_one_smul] at h3
    exact eq_zero_of_neg_eq h3
  have hy00 : constCurvedY0 yStar 0 = 0 := by rw [hev.self_of_nhds, constCurvedY0Base]; simp
  have hy10 : deriv (constCurvedY0 yStar) 0 = 0 := by rw [hev.deriv_eq]; simpa using hd0.2.2.1
  have hy20 : deriv (deriv (constCurvedY0 yStar)) 0 = -1 := by rw [h2]; simpa using hd0.2.2.2
  exact ⟨hy00, hy10, hy20, hd3, by rw [constCurvedX_def]; exact XConst_zero yStar hy00 hy10⟩

private lemma constCurvedX_deriv_eq {yStar : ℝ} (hyStar : 0 < yStar) (s : ℝ) :
    deriv (constCurvedX yStar) s =
      1 - deriv (deriv (constCurvedY0 yStar)) s * (yStar - constCurvedY0 yStar s) +
        deriv (constCurvedY0 yStar) s ^ 2 := by
  have hy0_cd := constCurvedY0_contDiff hyStar
  have hy1_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv (constCurvedY0 yStar)) :=
    (contDiff_infty_iff_deriv.mp hy0_cd).2
  have hd0 := (hy0_cd.differentiable (by simp) s).hasDerivAt
  have hd1 := (hy1_cd.differentiable (by simp) s).hasDerivAt
  have hX := (hasDerivAt_id s).fun_sub (hd1.fun_mul ((hasDerivAt_const s yStar).fun_sub hd0))
  dsimp only [id_eq] at hX
  have heq : constCurvedX yStar = fun τ ↦ τ - deriv (constCurvedY0 yStar) τ *
      (yStar - constCurvedY0 yStar τ) := funext fun τ ↦ by rw [constCurvedX_def, XConst_def]
  rw [heq, hX.deriv]; ring

private lemma constCurvedY0_pointwise_bounds {yStar : ℝ} (hyStar : 0 < yStar) (s : ℝ) :
    0 ≤ yStar - constCurvedY0 yStar s ∧ yStar - constCurvedY0 yStar s ≤ 3 * yStar ∧
      |deriv (constCurvedY0 yStar) s| ≤ 1 + 1 / 12 ∧
      |constCurvedX yStar s - s| ≤ 4 * yStar ∧ 1 / 16 ≤ deriv (constCurvedX yStar) s := by
  have hR := constCurvedR_ge hyStar
  have hR_pos : 0 < constCurvedR yStar := lt_of_lt_of_le (by norm_num) hR.1
  have hR_ge1 : 1 ≤ constCurvedR yStar := le_trans (by norm_num) hR.1
  set R := constCurvedR yStar; set χ := smoothRadialCutoff R; set b := constCurvedY0Base yStar
  have hy0_cd := constCurvedY0_contDiff hyStar; have hb_cd := constCurvedY0Base_contDiff yStar
  have hχ_cd := (assumpA5_smoothRadialCutoff hR_pos).2.1
  have hb_info := constCurvedY0Base_derivs hyStar s
  set u := Real.sqrt (1 + s ^ 2); set w := (u - 1) / (2 * yStar)
  have hu_ge1 : 1 ≤ u := Real.one_le_sqrt.mpr (by linarith [sq_nonneg s])
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu_ge1
  have hexp_le1 : Real.exp (-w) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hb_info.1])
  have hexp_pos : 0 < Real.exp (-w) := Real.exp_pos _
  have hb_eq : b s = -(2 * yStar) * (1 - Real.exp (-w)) := hb_info.2.1
  have hb_nonpos : b s ≤ 0 :=
    hb_eq ▸ mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have hb_abs : |b s| ≤ 2 * yStar := by
    rw [hb_eq, abs_mul, abs_neg, abs_of_pos (by linarith), abs_of_nonneg (by linarith)]
    nlinarith
  have hy0_abs : |constCurvedY0 yStar s| ≤ 2 * yStar := by
    rw [constCurvedY0_def, abs_mul, abs_of_nonneg (smoothRadialCutoff_nonneg s)]
    exact (mul_le_mul_of_nonneg_right (smoothRadialCutoff_le_one s) (abs_nonneg _)).trans
      (by simpa using hb_abs)
  have hb1_abs : |deriv b s| ≤ 1 := by
    have hb1 : deriv b s = -(s / u) * Real.exp (-w) := hb_info.2.2.1
    rw [hb1, abs_mul, abs_neg, abs_of_pos hexp_pos]
    have hsu : |s / u| ≤ 1 := by
      rw [abs_div, abs_of_pos hu_pos, div_le_one hu_pos, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
    nlinarith [mul_le_mul hsu hexp_le1 hexp_pos.le zero_le_one]
  have hχ_bd := smoothRadialCutoff_deriv_bound hR_ge1 s
  have hk1_pos : 0 ≤ max cutoffK1 0 := le_max_right _ _
  have hk2_pos : 0 ≤ max cutoffK2 0 := le_max_right _ _
  have hχ1_bd : |deriv χ s| * (2 * yStar) ≤ 1 / 24 := by
    have h2 : max cutoffK1 0 * (2 * yStar) ≤ R / 24 := by nlinarith [hR.2]
    calc |deriv χ s| * (2 * yStar) ≤ (max cutoffK1 0 / R) * (2 * yStar) :=
          mul_le_mul_of_nonneg_right hχ_bd.1 (by positivity)
      _ = (max cutoffK1 0 * (2 * yStar)) / R := by ring
      _ ≤ (R / 24) / R := div_le_div_of_nonneg_right h2 hR_pos.le
      _ = 1 / 24 := by field_simp [hR_pos.ne']
  have hχ2_bd : |iteratedDeriv 2 χ s| * (6 * yStar ^ 2) ≤ 1 / 16 := by
    have hR2 : 16 * max cutoffK2 0 * (6 * yStar ^ 2) ≤ R ^ 2 := by
      have hA : 48 * max cutoffK2 0 * (yStar + 1) ≤ R := by nlinarith [hR.2]
      have hB : 4 * (yStar + 1) ≤ R := by nlinarith [hR.2]
      nlinarith [sq_nonneg yStar]
    calc |iteratedDeriv 2 χ s| * (6 * yStar ^ 2)
        ≤ (max cutoffK2 0 / R ^ 2) * (6 * yStar ^ 2) :=
          mul_le_mul_of_nonneg_right hχ_bd.2 (by positivity)
      _ = (max cutoffK2 0 * (6 * yStar ^ 2)) / R ^ 2 := by ring
      _ ≤ (R ^ 2 / 16) / R ^ 2 := div_le_div_of_nonneg_right (by linarith) (sq_nonneg R)
      _ = 1 / 16 := by field_simp [hR_pos.ne']
  have hχ1_b1 : 2 * |deriv χ s| * (3 * yStar) ≤ 1 / 8 := by linarith
  have heq_y0 : constCurvedY0 yStar = fun τ ↦ χ τ * b τ := funext (constCurvedY0_def yStar)
  have hd_eq : deriv (constCurvedY0 yStar) s = deriv χ s * b s + χ s * deriv b s := by
    rw [heq_y0, (((hχ_cd.differentiable (by simp)) s).hasDerivAt.fun_mul
      ((hb_cd.differentiable (by simp)) s).hasDerivAt).deriv]
  have hy1_abs : |deriv (constCurvedY0 yStar) s| ≤ 1 + 1 / 12 := by
    rw [hd_eq]
    calc |deriv χ s * b s + χ s * deriv b s|
        ≤ |deriv χ s * b s| + |χ s * deriv b s| := abs_add_le _ _
      _ = |deriv χ s| * |b s| + |χ s| * |deriv b s| := by simp only [abs_mul]
      _ ≤ |deriv χ s| * (2 * yStar) + 1 * 1 := by
          gcongr
          rw [abs_of_nonneg (smoothRadialCutoff_nonneg s)]
          exact smoothRadialCutoff_le_one s
      _ ≤ 1 + 1 / 12 := by linarith
  have hχ_dcd : ContDiff ℝ (⊤ : ℕ∞) (deriv χ) := (contDiff_infty_iff_deriv.mp hχ_cd).2
  have hb_dcd : ContDiff ℝ (⊤ : ℕ∞) (deriv b) := (contDiff_infty_iff_deriv.mp hb_cd).2
  have hd2_eq : deriv (deriv (constCurvedY0 yStar)) s =
      iteratedDeriv 2 χ s * b s + 2 * (deriv χ s * deriv b s) + χ s * deriv (deriv b) s := by
    have hfn : deriv (constCurvedY0 yStar) = fun τ ↦ deriv χ τ * b τ + χ τ * deriv b τ := by
      ext τ; rw [heq_y0, (((hχ_cd.differentiable (by simp)) τ).hasDerivAt.fun_mul
        ((hb_cd.differentiable (by simp)) τ).hasDerivAt).deriv]
    rw [hfn]
    have h1 := ((hχ_dcd.differentiable (by simp) s).hasDerivAt).fun_mul
      ((hb_cd.differentiable (by simp) s).hasDerivAt)
    have h2 := ((hχ_cd.differentiable (by simp) s).hasDerivAt).fun_mul
      ((hb_dcd.differentiable (by simp) s).hasDerivAt)
    rw [(h1.fun_add h2).deriv, iteratedDeriv_succ, iteratedDeriv_one]; ring
  have hyStar_sub_y0 : 0 ≤ yStar - constCurvedY0 yStar s ∧
      yStar - constCurvedY0 yStar s ≤ 3 * yStar := by
    have h1 : constCurvedY0 yStar s ≤ 0 :=
      constCurvedY0_def yStar s ▸ mul_nonpos_of_nonneg_of_nonpos (smoothRadialCutoff_nonneg s)
        hb_nonpos
    have h2 : -constCurvedY0 yStar s ≤ 2 * yStar := (neg_le_abs _).trans hy0_abs
    exact ⟨by linarith, by linarith⟩
  have h3_upper : χ s * deriv (deriv b) s * (yStar - constCurvedY0 yStar s) ≤ 3 / 4 := by
    have hy_sub_le : yStar - constCurvedY0 yStar s ≤ yStar * (1 + 2 * (1 - Real.exp (-w))) := by
      rw [constCurvedY0_def]
      have h1 : (1 - χ s) * b s ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith [smoothRadialCutoff_le_one (α := R) s])
          hb_nonpos
      rw [show yStar * (1 + 2 * (1 - Real.exp (-w))) = yStar - b s by rw [hb_eq]; ring]
      linarith
    have hpos_part : 0 ≤ (1 / u ^ 3) * Real.exp (-w) * (yStar - constCurvedY0 yStar s) := by
      have := hyStar_sub_y0.1; positivity
    have hneg_part : (s ^ 2 / (2 * yStar * u ^ 2)) * Real.exp (-w) *
        (yStar - constCurvedY0 yStar s) ≤ 3 / 4 := by
      have hsu : s ^ 2 / u ^ 2 ≤ 1 := by
        rw [div_le_one (sq_pos_of_pos hu_pos), Real.sq_sqrt (by positivity)]; linarith
      have h1 : Real.exp (-w) * (1 / 2 + (1 - Real.exp (-w))) ≤ 3 / 4 := by
        nlinarith [sq_nonneg (Real.exp (-w) - 3 / 4), hexp_le1, hexp_pos]
      calc (s ^ 2 / (2 * yStar * u ^ 2)) * Real.exp (-w) * (yStar - constCurvedY0 yStar s)
          ≤ (s ^ 2 / (2 * yStar * u ^ 2)) * Real.exp (-w) *
              (yStar * (1 + 2 * (1 - Real.exp (-w)))) := by gcongr
        _ = (s ^ 2 / u ^ 2) * (Real.exp (-w) * (1 / 2 + (1 - Real.exp (-w)))) := by
            field_simp [hyStar.ne', hu_pos.ne']
        _ ≤ 1 * (3 / 4) := mul_le_mul hsu h1 (mul_nonneg hexp_pos.le (by linarith)) zero_le_one
        _ = 3 / 4 := by ring
    have hb_up : deriv (deriv b) s * (yStar - constCurvedY0 yStar s) ≤ 3 / 4 := by
      rw [hb_info.2.2.2, add_mul, neg_mul]; linarith
    rw [show χ s * deriv (deriv b) s * (yStar - constCurvedY0 yStar s) =
        χ s * (deriv (deriv b) s * (yStar - constCurvedY0 yStar s)) by ring]
    rcases le_total 0 (deriv (deriv b) s * (yStar - constCurvedY0 yStar s)) with hnn | hnp
    · exact (mul_le_mul_of_nonneg_right (smoothRadialCutoff_le_one s) hnn).trans
        (by simpa using hb_up)
    · exact (mul_nonpos_of_nonneg_of_nonpos (smoothRadialCutoff_nonneg s) hnp).trans (by norm_num)
  have hy2_upper : deriv (deriv (constCurvedY0 yStar)) s * (yStar - constCurvedY0 yStar s) ≤
      3 / 4 + 1 / 16 + 1 / 8 := by
    have hys : |yStar - constCurvedY0 yStar s| ≤ 3 * yStar := by
      rw [abs_of_nonneg hyStar_sub_y0.1]; exact hyStar_sub_y0.2
    have h1 : iteratedDeriv 2 χ s * b s * (yStar - constCurvedY0 yStar s) ≤ 1 / 16 := by
      calc iteratedDeriv 2 χ s * b s * (yStar - constCurvedY0 yStar s)
          ≤ |iteratedDeriv 2 χ s| * |b s| * |yStar - constCurvedY0 yStar s| := by
            simpa only [abs_mul] using
              le_abs_self (iteratedDeriv 2 χ s * b s * (yStar - constCurvedY0 yStar s))
        _ ≤ |iteratedDeriv 2 χ s| * (2 * yStar) * (3 * yStar) := by gcongr
        _ = |iteratedDeriv 2 χ s| * (6 * yStar ^ 2) := by ring
        _ ≤ 1 / 16 := hχ2_bd
    have h2 : 2 * (deriv χ s * deriv b s) * (yStar - constCurvedY0 yStar s) ≤ 1 / 8 := by
      calc 2 * (deriv χ s * deriv b s) * (yStar - constCurvedY0 yStar s)
          ≤ |2 * (deriv χ s * deriv b s) * (yStar - constCurvedY0 yStar s)| := le_abs_self _
        _ = 2 * (|deriv χ s| * |deriv b s|) * |yStar - constCurvedY0 yStar s| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 2 * (|deriv χ s| * 1) * (3 * yStar) := by gcongr
        _ = 2 * |deriv χ s| * (3 * yStar) := by ring
        _ ≤ 1 / 8 := hχ1_b1
    rw [hd2_eq, add_mul, add_mul]; linarith
  have hX_sub : |constCurvedX yStar s - s| ≤ 4 * yStar := by
    rw [constCurvedX_def, XConst_def, show s - deriv (constCurvedY0 yStar) s *
        (yStar - constCurvedY0 yStar s) - s =
        -(deriv (constCurvedY0 yStar) s * (yStar - constCurvedY0 yStar s)) by ring,
      abs_neg, abs_mul, abs_of_nonneg hyStar_sub_y0.1]
    nlinarith [hy1_abs, hyStar_sub_y0.2]
  refine ⟨hyStar_sub_y0.1, hyStar_sub_y0.2, hy1_abs, hX_sub, ?_⟩
  rw [constCurvedX_deriv_eq hyStar s]
  linarith [sq_nonneg (deriv (constCurvedY0 yStar) s)]

private lemma constCurvedY0_outside {yStar s : ℝ} (hyStar : 0 < yStar)
    (hs : constCurvedR yStar < |s|) :
    constCurvedY0 yStar s = 0 ∧ deriv (constCurvedY0 yStar) s = 0 ∧
      deriv (deriv (constCurvedY0 yStar)) s = 0 ∧
      constCurvedX yStar s = s ∧ travelTime (constCurvedY0 yStar) yStar s = yStar ∧
      theta0 (constCurvedY0 yStar) s = Real.pi / 2 ∧
      Real.cos (theta0 (constCurvedY0 yStar) s) = 0 ∧
      Real.sin (theta0 (constCurvedY0 yStar) s) = 1 := by
  have hev : constCurvedY0 yStar =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hs] with t ht
    exact constCurvedY0_eq_zero_of_gt hyStar ht
  have h0 : constCurvedY0 yStar s = 0 := hev.self_of_nhds
  have h1 : deriv (constCurvedY0 yStar) s = 0 := by rw [hev.deriv_eq]; simp
  have h2 : deriv (deriv (constCurvedY0 yStar)) s = 0 := by
    have h2' := hev.iteratedDeriv_eq 2
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
      iteratedDeriv_succ, iteratedDeriv_one, deriv_const'] at h2'
    simpa using h2'
  have hX : constCurvedX yStar s = s := by simp [constCurvedX_def, XConst_def, h0, h1]
  have hT : travelTime (constCurvedY0 yStar) yStar s = yStar := by simp [travelTime_def, h0, h1]
  have hth : theta0 (constCurvedY0 yStar) s = Real.pi / 2 := by simp [theta0_def, h1]
  refine ⟨h0, h1, h2, hX, hT, hth, ?_, ?_⟩
  · rw [hth, Real.cos_pi_div_two]
  · rw [hth, Real.sin_pi_div_two]

private lemma constCurvedX_contDiff {yStar : ℝ} (hyStar : 0 < yStar) :
    ContDiff ℝ (⊤ : ℕ∞) (constCurvedX yStar) := by
  have hy0_cd := constCurvedY0_contDiff hyStar
  have hy1_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv (constCurvedY0 yStar)) :=
    (contDiff_infty_iff_deriv.mp hy0_cd).2
  have heq : constCurvedX yStar = fun s ↦ s - deriv (constCurvedY0 yStar) s *
      (yStar - constCurvedY0 yStar s) := funext fun s ↦ by rw [constCurvedX_def, XConst_def]
  rw [heq]; exact contDiff_id.sub (hy1_cd.mul (contDiff_const.sub hy0_cd))

/-- The curved-source central-ray map `constCurvedX yStar` satisfies `AssumpA3` globally with
lower bound `1 / 16`. -/
theorem constCurvedX_assumpA3 {yStar : ℝ} (hyStar : 0 < yStar) :
    ∃ c₁X > 0, AssumpA3 (constCurvedX yStar) (1 / 16) c₁X := by
  have hX_cd := constCurvedX_contDiff hyStar
  have hXd_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv (constCurvedX yStar)) :=
    (contDiff_infty_iff_deriv.mp hX_cd).2
  set R := constCurvedR yStar
  set B : ℝ := max 1 (sSup ((fun s ↦ |deriv (constCurvedX yStar) s|) '' Set.Icc (-R - 1) (R + 1)))
  refine ⟨B, by positivity, by norm_num,
    fun s ↦ ⟨(constCurvedY0_pointwise_bounds hyStar s).2.2.2.2, ?_⟩⟩
  rcases le_or_gt |s| (R + 1) with hs | hs
  · have hbdd := ((isCompact_Icc (a := -R - 1) (b := R + 1)).image hXd_cd.continuous.abs).bddAbove
    have hs_mem : s ∈ Set.Icc (-R - 1) (R + 1) := by
      have := abs_le.mp hs; constructor <;> linarith
    exact (le_abs_self _).trans ((le_csSup hbdd ⟨s, hs_mem, rfl⟩).trans (le_max_right _ _))
  · have hout := constCurvedY0_outside hyStar (by linarith : R < |s|)
    rw [constCurvedX_deriv_eq hyStar s, hout.2.1, hout.2.2.1]; norm_num; exact le_max_left _ _

end CurvedSourceModel

/-! ### 2. Globally Bounded Curved-Source Gaussian Beam Carrier and Standing Assumptions -/

section CurvedBeamWitness

/-- Globally tempered curved-source Gaussian beam phase agreeing with `rayCenteredBeamPhase`
on the open neighborhood `{|x - constCurvedX yStar s| < 1}` of the central ray. -/
def constCurvedPhase (Q₀ yStar : ℝ) (p : ℝ × ℝ) : ℂ :=
  let u := p.1 - constCurvedX yStar p.2
  let uSat := u * smoothRadialCutoff 2 u
  let tSat := travelTime (constCurvedY0 yStar) yStar p.2 +
    uSat * Real.cos (theta0 (constCurvedY0 yStar) p.2)
  let nLin := u * Real.sin (theta0 (constCurvedY0 yStar) p.2)
  let nSat := uSat * Real.sin (theta0 (constCurvedY0 yStar) p.2)
  (tSat : ℂ) + (nLin : ℂ) ^ 2 * phi2Sol Q₀ tSat / 2 + (nSat : ℂ) ^ 4 * phi4Sol Q₀ tSat / 24

/-- Definitional unfolding of `constCurvedPhase`. -/
theorem constCurvedPhase_def (Q₀ yStar : ℝ) (p : ℝ × ℝ) :
    constCurvedPhase Q₀ yStar p =
      let u := p.1 - constCurvedX yStar p.2
      let uSat := u * smoothRadialCutoff 2 u
      let tSat := travelTime (constCurvedY0 yStar) yStar p.2 +
        uSat * Real.cos (theta0 (constCurvedY0 yStar) p.2)
      let nLin := u * Real.sin (theta0 (constCurvedY0 yStar) p.2)
      let nSat := uSat * Real.sin (theta0 (constCurvedY0 yStar) p.2)
      (tSat : ℂ) + (nLin : ℂ) ^ 2 * phi2Sol Q₀ tSat / 2 +
        (nSat : ℂ) ^ 4 * phi4Sol Q₀ tSat / 24 := rfl

/-- Globally bounded curved-source Gaussian beam amplitude agreeing with `rayCenteredBeamAmp`
on `{|x - constCurvedX yStar s| < 1}`. -/
def constCurvedAmp (Q₀ yStar : ℝ) (k : ℕ) (p : ℝ × ℝ) : ℂ :=
  if k = 0 then
    let u := p.1 - constCurvedX yStar p.2
    let uSat := u * smoothRadialCutoff 2 u
    let tSat := travelTime (constCurvedY0 yStar) yStar p.2 +
      uSat * Real.cos (theta0 (constCurvedY0 yStar) p.2)
    let nSat := uSat * Real.sin (theta0 (constCurvedY0 yStar) p.2)
    (smoothRadialCutoff 2 u : ℂ) * (a0Sol Q₀ tSat + (nSat : ℂ) ^ 2 * a2Sol Q₀ tSat / 2)
  else 0

/-- Definitional unfolding of `constCurvedAmp`. -/
theorem constCurvedAmp_def (Q₀ yStar : ℝ) (k : ℕ) (p : ℝ × ℝ) :
    constCurvedAmp Q₀ yStar k p =
      if k = 0 then
        let u := p.1 - constCurvedX yStar p.2
        let uSat := u * smoothRadialCutoff 2 u
        let tSat := travelTime (constCurvedY0 yStar) yStar p.2 +
          uSat * Real.cos (theta0 (constCurvedY0 yStar) p.2)
        let nSat := uSat * Real.sin (theta0 (constCurvedY0 yStar) p.2)
        (smoothRadialCutoff 2 u : ℂ) * (a0Sol Q₀ tSat + (nSat : ℂ) ^ 2 * a2Sol Q₀ tSat / 2)
      else 0 := rfl

private lemma constCurvedPhase_eq_rayCentered_along_slice {Q₀ yStar : ℝ} (s : ℝ) :
    (fun u : ℝ ↦ constCurvedPhase Q₀ yStar (u, s)) =ᶠ[𝓝 (constCurvedX yStar s)]
      fun u : ℝ ↦ rayCenteredBeamPhase Q₀ (constCurvedY0 yStar) yStar (u, s) := by
  have hA5 := assumpA5_smoothRadialCutoff (by norm_num : (0 : ℝ) < 2)
  have hopen : IsOpen {u : ℝ | |u - constCurvedX yStar s| < 1} :=
    isOpen_lt (continuous_id.sub continuous_const).abs continuous_const
  filter_upwards [hopen.mem_nhds (by simp : constCurvedX yStar s ∈ _)] with u hu
  have hc1 := hA5.2.2.1 (u - constCurvedX yStar s) (by linarith)
  rw [constCurvedX_def] at hc1
  simp only [constCurvedPhase_def, rayCenteredBeamPhase_def, rayCoordT_eq_travelTime_add,
    rayCoordN_eq_sub_XConst, constCurvedX_def, hc1, mul_one]

private lemma constCurved_eq_rayCentered_near (Q₀ yStar : ℝ) (hyStar : 0 < yStar) :
    constCurvedAmp Q₀ yStar 0 =ᶠ[𝓝 (0, 0)]
      rayCenteredBeamAmp Q₀ (constCurvedY0 yStar) yStar 0 ∧
      constCurvedPhase Q₀ yStar =ᶠ[𝓝 (0, 0)]
        rayCenteredBeamPhase Q₀ (constCurvedY0 yStar) yStar := by
  have hX0 : constCurvedX yStar 0 = 0 := (constCurvedY0_central_jets hyStar).2.2.2.2
  have hX_cont : Continuous (constCurvedX yStar) := (constCurvedX_contDiff hyStar).continuous
  have hcont : Continuous (fun p : ℝ × ℝ ↦ |p.1 - constCurvedX yStar p.2|) :=
    (continuous_fst.sub (hX_cont.comp continuous_snd)).abs
  have hopen : IsOpen {p : ℝ × ℝ | |p.1 - constCurvedX yStar p.2| < 1} :=
    isOpen_lt hcont continuous_const
  have hmem : ((0 : ℝ), (0 : ℝ)) ∈ {p : ℝ × ℝ | |p.1 - constCurvedX yStar p.2| < 1} := by
    simp [hX0]
  have hA5 := assumpA5_smoothRadialCutoff (by norm_num : (0 : ℝ) < 2)
  refine ⟨?_, ?_⟩ <;> filter_upwards [hopen.mem_nhds hmem] with p hp
  · rcases p with ⟨x, s⟩
    have hc1 := hA5.2.2.1 (x - constCurvedX yStar s) (by linarith)
    rw [constCurvedX_def] at hc1
    simp only [constCurvedAmp_def, rayCenteredBeamAmp_def, ↓reduceIte, rayCoordT_eq_travelTime_add,
      rayCoordN_eq_sub_XConst, constCurvedX_def, hc1, mul_one, Complex.ofReal_one, one_mul]
  · rcases p with ⟨x, s⟩
    have hc1 := hA5.2.2.1 (x - constCurvedX yStar s) (by linarith)
    rw [constCurvedX_def] at hc1
    simp only [constCurvedPhase_def, rayCenteredBeamPhase_def, rayCoordT_eq_travelTime_add,
      rayCoordN_eq_sub_XConst, constCurvedX_def, hc1, mul_one]

private lemma constCurved_aux_contDiff {yStar : ℝ} (hyStar : 0 < yStar) :
    ContDiff ℝ (⊤ : ℕ∞) (constCurvedX yStar) ∧
      ContDiff ℝ (⊤ : ℕ∞) (travelTime (constCurvedY0 yStar) yStar) ∧
      ContDiff ℝ (⊤ : ℕ∞) (theta0 (constCurvedY0 yStar)) ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ p.1 - constCurvedX yStar p.2) ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦
        (p.1 - constCurvedX yStar p.2) * smoothRadialCutoff 2 (p.1 - constCurvedX yStar p.2)) ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦
        travelTime (constCurvedY0 yStar) yStar p.2 +
          (p.1 - constCurvedX yStar p.2) * smoothRadialCutoff 2 (p.1 - constCurvedX yStar p.2) *
            Real.cos (theta0 (constCurvedY0 yStar) p.2)) := by
  have hy0_cd := constCurvedY0_contDiff hyStar
  have hy1_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv (constCurvedY0 yStar)) :=
    (contDiff_infty_iff_deriv.mp hy0_cd).2
  have hX_cd := constCurvedX_contDiff hyStar
  have hT_cd : ContDiff ℝ (⊤ : ℕ∞) (travelTime (constCurvedY0 yStar) yStar) := by
    have heq : travelTime (constCurvedY0 yStar) yStar = fun s ↦
        (yStar - constCurvedY0 yStar s) * Real.sqrt (1 + deriv (constCurvedY0 yStar) s ^ 2) :=
      funext (travelTime_def _ _)
    rw [heq]; exact (contDiff_const.sub hy0_cd).mul
      ((contDiff_const.add (hy1_cd.pow 2)).sqrt (fun s ↦ by positivity))
  have hth_cd : ContDiff ℝ (⊤ : ℕ∞) (theta0 (constCurvedY0 yStar)) := by
    have heq : theta0 (constCurvedY0 yStar) = fun s ↦ Real.pi / 2 +
        Real.arctan (deriv (constCurvedY0 yStar) s) := funext (theta0_def _)
    rw [heq]; exact contDiff_const.add (Real.contDiff_arctan.comp hy1_cd)
  have hu_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ p.1 - constCurvedX yStar p.2) :=
    contDiff_fst.sub (hX_cd.comp contDiff_snd)
  have huSat_cd := hu_cd.mul
    ((assumpA5_smoothRadialCutoff (by norm_num : (0 : ℝ) < 2)).2.1.comp hu_cd)
  have hcos_cd := Real.contDiff_cos.comp (hth_cd.comp (contDiff_snd (E := ℝ)))
  exact ⟨hX_cd, hT_cd, hth_cd, hu_cd, huSat_cd,
    (hT_cd.comp (contDiff_snd (E := ℝ))).add (huSat_cd.mul hcos_cd)⟩

private lemma constCurved_contDiff {Q₀ yStar : ℝ} (hQ₀ : 0 < Q₀) (hyStar : 0 < yStar) :
    ContDiff ℝ (⊤ : ℕ∞) (constCurvedAmp Q₀ yStar 0) ∧
      ContDiff ℝ (⊤ : ℕ∞) (constCurvedPhase Q₀ yStar) := by
  obtain ⟨_, _, hth_cd, hu_cd, huSat_cd, htSat_cd⟩ := constCurved_aux_contDiff hyStar
  have hsin_cd := Real.contDiff_sin.comp (hth_cd.comp (contDiff_snd (E := ℝ)))
  have hχ_cd := (assumpA5_smoothRadialCutoff (by norm_num : (0 : ℝ) < 2)).2.1.comp hu_cd
  have hof : ∀ {g : ℝ × ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) g →
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ (g p : ℂ)) :=
    fun hg ↦ Complex.ofRealCLM.contDiff.comp hg
  refine ⟨?_, ?_⟩
  · have heq : constCurvedAmp Q₀ yStar 0 = fun p : ℝ × ℝ ↦
        let u := p.1 - constCurvedX yStar p.2
        let uSat := u * smoothRadialCutoff 2 u
        let tSat := travelTime (constCurvedY0 yStar) yStar p.2 +
          uSat * Real.cos (theta0 (constCurvedY0 yStar) p.2)
        (smoothRadialCutoff 2 u : ℂ) * (a0Sol Q₀ tSat +
          ((uSat * Real.sin (theta0 (constCurvedY0 yStar) p.2) : ℝ) : ℂ) ^ 2 *
            a2Sol Q₀ tSat / 2) := rfl
    rw [heq]
    exact (hof hχ_cd).mul (((contDiff_a0Sol hQ₀).comp htSat_cd).add
      ((((hof (huSat_cd.mul hsin_cd)).pow 2).mul ((contDiff_a2Sol hQ₀).comp htSat_cd)).div_const 2))
  · have heq : constCurvedPhase Q₀ yStar = fun p : ℝ × ℝ ↦
        let u := p.1 - constCurvedX yStar p.2
        let uSat := u * smoothRadialCutoff 2 u
        let tSat := travelTime (constCurvedY0 yStar) yStar p.2 +
          uSat * Real.cos (theta0 (constCurvedY0 yStar) p.2)
        (tSat : ℂ) + ((u * Real.sin (theta0 (constCurvedY0 yStar) p.2) : ℝ) : ℂ) ^ 2 *
            phi2Sol Q₀ tSat / 2 +
          ((uSat * Real.sin (theta0 (constCurvedY0 yStar) p.2) : ℝ) : ℂ) ^ 4 *
            phi4Sol Q₀ tSat / 24 := rfl
    rw [heq]
    exact ((hof htSat_cd).add
      ((((hof (hu_cd.mul hsin_cd)).pow 2).mul
        ((contDiff_phi2Sol hQ₀).comp htSat_cd)).div_const 2)).add
      ((((hof (huSat_cd.mul hsin_cd)).pow 4).mul
        ((contDiff_phi4Sol hQ₀).comp htSat_cd)).div_const 24)

private def curvedDiffCLM : ℝ × ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ

private lemma curvedDiffCLM_apply (p : ℝ × ℝ) : curvedDiffCLM p = p.1 - p.2 := rfl

private lemma norm_curvedDiffCLM_le : ‖curvedDiffCLM‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound curvedDiffCLM (by norm_num) fun p ↦ ?_
  calc ‖curvedDiffCLM p‖ = |p.1 - p.2| := by simp [curvedDiffCLM, Real.norm_eq_abs]
    _ ≤ |p.1| + |p.2| := abs_sub _ _
    _ ≤ 2 * ‖p‖ := by linarith [
        show |p.1| ≤ ‖p‖ from by simpa [Real.norm_eq_abs] using norm_fst_le p,
        show |p.2| ≤ ‖p‖ from by simpa [Real.norm_eq_abs] using norm_snd_le p]

private lemma norm_sndCLM_le : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
    simpa [Real.norm_eq_abs] using norm_snd_le p

private lemma norm_iteratedFDeriv_const_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : F) (j : ℕ) (p : E) :
    ‖iteratedFDeriv ℝ j (fun _ : E ↦ c) p‖ ≤ ‖c‖ := by
  by_cases hj : j = 0
  · subst hj; simp
  · rw [iteratedFDeriv_const_of_ne hj, Pi.zero_apply, norm_zero]; exact norm_nonneg _

private lemma bounded_of_compact_box_support {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {R₁ R₂ : ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hzero : ∀ p : ℝ × ℝ, R₁ < |p.1| ∨ R₂ < |p.2| → f p = 0) (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ j f p‖ ≤ B := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦ ‖iteratedFDeriv ℝ j f p‖) :=
    (hf.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).norm
  have hcomp : IsCompact (Set.Icc (-R₁ - 1) (R₁ + 1) ×ˢ Set.Icc (-R₂ - 1) (R₂ + 1)) :=
    isCompact_Icc.prod isCompact_Icc
  refine ⟨max 0 (sSup ((fun p : ℝ × ℝ ↦ ‖iteratedFDeriv ℝ j f p‖) ''
      (Set.Icc (-R₁ - 1) (R₁ + 1) ×ˢ Set.Icc (-R₂ - 1) (R₂ + 1)))), le_max_left _ _, fun p ↦ ?_⟩
  rcases le_or_gt |p.1| (R₁ + 1) with hx | hx <;> rcases le_or_gt |p.2| (R₂ + 1) with hy | hy
  · have hp : p ∈ Set.Icc (-R₁ - 1) (R₁ + 1) ×ˢ Set.Icc (-R₂ - 1) (R₂ + 1) :=
      ⟨⟨by linarith [(abs_le.mp hx).1], by linarith [(abs_le.mp hx).2]⟩,
        ⟨by linarith [(abs_le.mp hy).1], by linarith [(abs_le.mp hy).2]⟩⟩
    exact (le_csSup (hcomp.image hcont).bddAbove ⟨p, hp, rfl⟩).trans (le_max_right _ _)
  all_goals
  · have hev : f =ᶠ[𝓝 p] fun _ ↦ (0 : F) := by
      have hopen : IsOpen {q : ℝ × ℝ | R₁ < |q.1| ∨ R₂ < |q.2|} :=
        (isOpen_lt continuous_const continuous_fst.abs).union
          (isOpen_lt continuous_const continuous_snd.abs)
      have hmem : p ∈ {q : ℝ × ℝ | R₁ < |q.1| ∨ R₂ < |q.2|} := by
        rcases lt_or_ge R₁ |p.1| with h1 | _
        · exact Or.inl h1
        · exact Or.inr (by linarith)
      filter_upwards [hopen.mem_nhds hmem] with q hq
      exact hzero q hq
    rw [(hev.iteratedFDeriv ℝ j).self_of_nhds]
    exact (norm_iteratedFDeriv_const_le (0 : F) j p).trans (by simp)

private lemma bounded_comp_clm_of_compact_support {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] ℝ) {M R : ℝ} (hM_nn : 0 ≤ M) (hL : ‖L‖ ≤ M)
    {g : ℝ → F} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hzero : ∀ u : ℝ, R < |u| → g u = 0) (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p : E, ‖iteratedFDeriv ℝ j (g ∘ L) p‖ ≤ B := by
  have hcont : Continuous (fun u : ℝ ↦ ‖iteratedDeriv j g u‖) :=
    (hg.continuous_iteratedDeriv j (WithTop.coe_le_coe.mpr le_top)).norm
  set B₁ : ℝ := max 0 (sSup ((fun u : ℝ ↦ ‖iteratedDeriv j g u‖) '' Set.Icc (-R - 1) (R + 1)))
  refine ⟨B₁ * M ^ j, by positivity, fun p ↦ ?_⟩
  rw [L.iteratedFDeriv_comp_right hg p (WithTop.coe_le_coe.mpr le_top)]
  have hprod : ∏ _ : Fin j, ‖L‖ ≤ M ^ j := by
    simpa using pow_le_pow_left₀ (norm_nonneg L) hL j
  have hB1_bd : ‖iteratedDeriv j g (L p)‖ ≤ B₁ := by
    rcases le_or_gt |L p| (R + 1) with hu | hu
    · have hmem : L p ∈ Set.Icc (-R - 1) (R + 1) := by
        have := abs_le.mp hu; constructor <;> linarith
      exact (le_csSup (isCompact_Icc.image hcont).bddAbove ⟨L p, hmem, rfl⟩).trans
        (le_max_right _ _)
    · have hev : g =ᶠ[𝓝 (L p)] fun _ ↦ (0 : F) := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds
          (by linarith : R < |L p|)] with v hv
        exact hzero v hv
      rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, (hev.iteratedFDeriv ℝ j).self_of_nhds]
      exact (norm_iteratedFDeriv_const_le (0 : F) j (L p)).trans (by simp [B₁])
  calc ‖(iteratedFDeriv ℝ j g (L p)).compContinuousLinearMap fun _ ↦ L‖
      ≤ ‖iteratedFDeriv ℝ j g (L p)‖ * ∏ _ : Fin j, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = ‖iteratedDeriv j g (L p)‖ * ∏ _ : Fin j, ‖L‖ := by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    _ ≤ B₁ * M ^ j := mul_le_mul hB1_bd hprod (by positivity) (le_max_left _ _)

private lemma norm_iteratedFDeriv_clm_ge_two {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {j : ℕ} (hj : 2 ≤ j) (p : E) :
    iteratedFDeriv ℝ j L p = 0 := by
  rw [← norm_eq_zero, show j = (j - 1) + 1 by omega, ← norm_iteratedFDeriv_fderiv]
  have hf : fderiv ℝ (L : E → F) = fun _ ↦ L := funext fun _ ↦ L.fderiv
  rw [hf, iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero]

private lemma constCurved_far_x_bounds {yStar R : ℝ} (hyStar : 0 < yStar) {p : ℝ × ℝ}
    (hp2 : |p.2| ≤ R) (hp1 : R + 4 * yStar + 3 < |p.1|) :
    2 < |p.1 - constCurvedX yStar p.2| ∧ 2 < |curvedDiffCLM p| := by
  have hXbd : |constCurvedX yStar p.2| ≤ R + 4 * yStar := by
    have hx := (constCurvedY0_pointwise_bounds hyStar p.2).2.2.2.1
    calc |constCurvedX yStar p.2| = |(constCurvedX yStar p.2 - p.2) + p.2| := by ring_nf
      _ ≤ |constCurvedX yStar p.2 - p.2| + |p.2| := abs_add_le _ _
      _ ≤ 4 * yStar + R := by linarith
      _ = R + 4 * yStar := by ring
  refine ⟨?_, ?_⟩
  · linarith [abs_sub_abs_le_abs_sub p.1 (constCurvedX yStar p.2)]
  · rw [curvedDiffCLM_apply]; linarith [abs_sub_abs_le_abs_sub p.1 p.2]

/-- The curved-source Gaussian beam amplitude, phase, and `constCurvedX yStar` satisfy
`AssumpA1 A ϕ X 2 0`. -/
theorem constCurved_assumpA1 {Q₀ yStar : ℝ} (hQ₀ : 0 < Q₀) (hyStar : 0 < yStar) :
    AssumpA1 (constCurvedAmp Q₀ yStar) (constCurvedPhase Q₀ yStar) (constCurvedX yStar) 2 0 := by
  obtain ⟨hX_cd, _, _, _, _, _⟩ := constCurved_aux_contDiff hyStar
  obtain ⟨hA0_cd, hϕ_cd⟩ := constCurved_contDiff hQ₀ hyStar
  have htop : ∀ n : ℕ, ((n : ℕ∞) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := fun _ ↦ WithTop.coe_le_coe.mpr le_top
  set R := constCurvedR yStar
  have hA5 := assumpA5_smoothRadialCutoff (by norm_num : (0 : ℝ) < 2)
  let tailAmp : ℝ → ℂ := fun u ↦ (smoothRadialCutoff 2 u : ℂ) *
    (a0Sol Q₀ yStar + (u * smoothRadialCutoff 2 u : ℂ) ^ 2 * a2Sol Q₀ yStar / 2)
  have huSat_c : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ ((u * smoothRadialCutoff 2 u : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_id.mul hA5.2.1)
  have htail_cd : ContDiff ℝ (⊤ : ℕ∞) tailAmp := by
    have heq : tailAmp = fun u : ℝ ↦ (smoothRadialCutoff 2 u : ℂ) *
        (a0Sol Q₀ yStar + ((u * smoothRadialCutoff 2 u : ℝ) : ℂ) ^ 2 * a2Sol Q₀ yStar / 2) := by
      ext u; push_cast; rfl
    rw [heq]
    exact (Complex.ofRealCLM.contDiff.comp hA5.2.1).mul
      (contDiff_const.add (((huSat_c.pow 2).mul contDiff_const).div_const 2))
  have htail_0 : ∀ u : ℝ, 2 < |u| → tailAmp u = 0 := fun u hu ↦ by
    simp [tailAmp, hA5.2.2.2 u hu]
  let diffAmp : ℝ × ℝ → ℂ := constCurvedAmp Q₀ yStar 0 - tailAmp ∘ curvedDiffCLM
  have hdiff_cd : ContDiff ℝ (⊤ : ℕ∞) diffAmp :=
    hA0_cd.sub (htail_cd.comp curvedDiffCLM.contDiff)
  have hdiff_0 : ∀ p : ℝ × ℝ, R + 4 * yStar + 3 < |p.1| ∨ R < |p.2| → diffAmp p = 0 := by
    intro p hp
    rcases hp with hx | hs
    · rcases le_or_gt |p.2| R with hsR | hsR
      · have hfar := constCurved_far_x_bounds hyStar hsR hx
        simp [diffAmp, constCurvedAmp_def, hA5.2.2.2 _ hfar.1, htail_0 _ hfar.2]
      · have hout := constCurvedY0_outside hyStar hsR
        simp only [diffAmp, Pi.sub_apply, Function.comp_apply, constCurvedAmp_def, ↓reduceIte,
          tailAmp, curvedDiffCLM_apply, hout.2.2.2.1, hout.2.2.2.2.1,
          hout.2.2.2.2.2.2.1, hout.2.2.2.2.2.2.2, mul_zero, add_zero, mul_one]
        push_cast; ring
    · have hout := constCurvedY0_outside hyStar hs
      simp only [diffAmp, Pi.sub_apply, Function.comp_apply, constCurvedAmp_def, ↓reduceIte,
        tailAmp, curvedDiffCLM_apply, hout.2.2.2.1, hout.2.2.2.2.1,
        hout.2.2.2.2.2.2.1, hout.2.2.2.2.2.2.2, mul_zero, add_zero, mul_one]
      push_cast; ring
  refine ⟨le_rfl, ?_, hϕ_cd.of_le (htop 6), hX_cd.of_le (htop 3), ?_⟩
  · intro k hk
    obtain rfl : k = 0 := by omega
    refine ⟨hA0_cd.of_le (htop 4), fun j hj ↦ ?_⟩
    obtain ⟨B₁, _, hB₁⟩ := bounded_of_compact_box_support hdiff_cd hdiff_0 j
    obtain ⟨B₂, _, hB₂⟩ := bounded_comp_clm_of_compact_support curvedDiffCLM
      (by norm_num : (0 : ℝ) ≤ 2) norm_curvedDiffCLM_le htail_cd htail_0 j
    refine ⟨B₁ + B₂, fun z ↦ ?_⟩
    have heq : constCurvedAmp Q₀ yStar 0 = diffAmp + tailAmp ∘ curvedDiffCLM := by
      ext p; simp [diffAmp]
    rw [heq, iteratedFDeriv_add_apply ((hdiff_cd.of_le (htop j)).contDiffAt)
      (((htail_cd.comp curvedDiffCLM.contDiff).of_le (htop j)).contDiffAt)]
    exact (norm_add_le _ _).trans (add_le_add (hB₁ z) (hB₂ z))
  · intro j hj1 hj3
    let dx : ℝ → ℝ := fun s ↦ constCurvedX yStar s - s
    have hdx_cd : ContDiff ℝ (⊤ : ℕ∞) dx := hX_cd.sub contDiff_id
    have hdx_0 : ∀ s : ℝ, R < |s| → dx s = 0 := fun s hs ↦ by
      dsimp only [dx]; rw [(constCurvedY0_outside hyStar hs).2.2.2.1, sub_self]
    obtain ⟨B₁, _, hB₁⟩ := bounded_comp_clm_of_compact_support (ContinuousLinearMap.id ℝ ℝ)
      zero_le_one (by simp) hdx_cd hdx_0 j
    refine ⟨1 + B₁, fun s ↦ ?_⟩
    have heq : constCurvedX yStar = id + dx := by ext τ; simp [dx]
    have hadd : iteratedDeriv j (constCurvedX yStar) s =
        iteratedDeriv j id s + iteratedDeriv j dx s := by
      rw [heq]
      exact iteratedDeriv_fun_add ((contDiff_id.of_le (htop j)).contDiffAt)
        ((hdx_cd.of_le (htop j)).contDiffAt)
    have hid : |iteratedDeriv j id s| ≤ 1 := by
      rcases j with _ | _ | k
      · omega
      · simp
      · rw [iteratedDeriv_succ', show deriv (id : ℝ → ℝ) = fun _ ↦ (1 : ℝ) from funext fun _ ↦ by
          simp, iteratedDeriv_const]; norm_num
    have hdx_bd : |iteratedDeriv j dx s| ≤ B₁ := by
      simpa only [Function.comp_id, ContinuousLinearMap.coe_id',
        norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] using hB₁ s
    rw [hadd]; exact (abs_add_le _ _).trans (add_le_add hid hdx_bd)

/-- `constCurvedPhase Q₀ yStar` satisfies `AssumpA2` with `p = 2`, `q = 0`, and `pbar = 2`. -/
theorem constCurved_assumpA2 {Q₀ yStar : ℝ} (hQ₀ : 0 < Q₀) (hyStar : 0 < yStar) :
    ∃ C > 0, AssumpA2 (constCurvedPhase Q₀ yStar) (constCurvedX yStar) 2 0 2 C := by
  obtain ⟨hX_cd, hT_cd, hth_cd, huR_cd, huSat_cd, htSat_cd⟩ := constCurved_aux_contDiff hyStar
  have htop : ∀ n : ℕ, ((n : ℕ∞) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := fun _ ↦ WithTop.coe_le_coe.mpr le_top
  set R := constCurvedR yStar
  have hA5 := assumpA5_smoothRadialCutoff (by norm_num : (0 : ℝ) < 2)
  have hof : ∀ {g : ℝ × ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) g →
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ (g p : ℂ)) :=
    fun hg ↦ Complex.ofRealCLM.contDiff.comp hg
  have hsin_cd := Real.contDiff_sin.comp (hth_cd.comp (contDiff_snd (E := ℝ)))
  let uFn : ℝ × ℝ → ℂ := fun p ↦ ((p.1 - constCurvedX yStar p.2 : ℝ) : ℂ)
  let restFn : ℝ × ℝ → ℂ := fun p ↦
    let u := p.1 - constCurvedX yStar p.2
    let uSat := u * smoothRadialCutoff 2 u
    let tSat := travelTime (constCurvedY0 yStar) yStar p.2 +
      uSat * Real.cos (theta0 (constCurvedY0 yStar) p.2)
    let nSat := uSat * Real.sin (theta0 (constCurvedY0 yStar) p.2)
    (tSat : ℂ) + (nSat : ℂ) ^ 4 * phi4Sol Q₀ tSat / 24
  let G : ℝ × ℝ → ℂ := fun p ↦
    let u := p.1 - constCurvedX yStar p.2
    let uSat := u * smoothRadialCutoff 2 u
    let tSat := travelTime (constCurvedY0 yStar) yStar p.2 +
      uSat * Real.cos (theta0 (constCurvedY0 yStar) p.2)
    (Real.sin (theta0 (constCurvedY0 yStar) p.2) : ℂ) ^ 2 * phi2Sol Q₀ tSat / 2
  have huFn_cd : ContDiff ℝ (⊤ : ℕ∞) uFn := hof huR_cd
  have hrest_cd : ContDiff ℝ (⊤ : ℕ∞) restFn :=
    (hof htSat_cd).add ((((hof (huSat_cd.mul hsin_cd)).pow 4).mul
      ((contDiff_phi4Sol hQ₀).comp htSat_cd)).div_const 24)
  have hG_cd : ContDiff ℝ (⊤ : ℕ∞) G :=
    (((hof hsin_cd).pow 2).mul ((contDiff_phi2Sol hQ₀).comp htSat_cd)).div_const 2
  have hϕ_eq : constCurvedPhase Q₀ yStar = restFn + (uFn * uFn) * G := by
    ext p; dsimp only [Pi.add_apply, Pi.mul_apply, constCurvedPhase, restFn, uFn, G]
    push_cast; ring
  have hrest_j : ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ j restFn p‖ ≤ B := by
    intro j
    let constRest : ℝ × ℝ → ℂ := fun _ ↦ (yStar : ℂ)
    let tailRest : ℝ → ℂ := fun u ↦ (u * smoothRadialCutoff 2 u : ℂ) ^ 4 * phi4Sol Q₀ yStar / 24
    let sndRest : ℝ → ℂ := fun s ↦ ((travelTime (constCurvedY0 yStar) yStar s - yStar : ℝ) : ℂ)
    let tailSnd : ℝ × ℝ → ℂ := constRest + tailRest ∘ curvedDiffCLM +
      sndRest ∘ ContinuousLinearMap.snd ℝ ℝ ℝ
    let diffRest : ℝ × ℝ → ℂ := restFn - tailSnd
    have huSat1_c : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ ((u * smoothRadialCutoff 2 u : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_id.mul hA5.2.1)
    have htail_cd : ContDiff ℝ (⊤ : ℕ∞) tailRest := by
      have heq : tailRest = fun u : ℝ ↦
          ((u * smoothRadialCutoff 2 u : ℝ) : ℂ) ^ 4 * phi4Sol Q₀ yStar / 24 := by
        ext u; push_cast; rfl
      rw [heq]; exact ((huSat1_c.pow 4).mul contDiff_const).div_const 24
    have htail_0 : ∀ u : ℝ, 2 < |u| → tailRest u = 0 := fun u hu ↦ by
      simp [tailRest, hA5.2.2.2 u hu]
    have hsnd_cd : ContDiff ℝ (⊤ : ℕ∞) sndRest :=
      Complex.ofRealCLM.contDiff.comp (hT_cd.sub contDiff_const)
    have hsnd_0 : ∀ s : ℝ, R < |s| → sndRest s = 0 := fun s hs ↦ by
      simp [sndRest, (constCurvedY0_outside hyStar hs).2.2.2.2.1]
    have htailSnd_cd : ContDiff ℝ (⊤ : ℕ∞) tailSnd :=
      (contDiff_const.add (htail_cd.comp curvedDiffCLM.contDiff)).add
        (hsnd_cd.comp (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff)
    have hdiff_cd : ContDiff ℝ (⊤ : ℕ∞) diffRest := hrest_cd.sub htailSnd_cd
    have hdiff_0 : ∀ p : ℝ × ℝ, R + 4 * yStar + 3 < |p.1| ∨ R < |p.2| → diffRest p = 0 := by
      intro p hp
      have hout_eq (hR_gt : R < |p.2|) : diffRest p = 0 := by
        have hout := constCurvedY0_outside hyStar hR_gt
        simp only [diffRest, tailSnd, Pi.sub_apply, Pi.add_apply, Function.comp_apply,
          ContinuousLinearMap.coe_snd', restFn, constRest, tailRest, sndRest,
          curvedDiffCLM_apply, hout.2.2.2.1, hout.2.2.2.2.1, hout.2.2.2.2.2.2.1,
          hout.2.2.2.2.2.2.2, mul_zero, add_zero, mul_one, sub_self, Complex.ofReal_zero]
        push_cast; ring
      rcases hp with hx | hs
      · rcases le_or_gt |p.2| R with hsR | hsR
        · have hfar := constCurved_far_x_bounds hyStar hsR hx
          simp [diffRest, tailSnd, restFn, constRest, tailRest, sndRest, hA5.2.2.2 _ hfar.1,
            htail_0 _ hfar.2]
        · exact hout_eq hsR
      · exact hout_eq hs
    obtain ⟨B₁, _, hB₁⟩ := bounded_of_compact_box_support hdiff_cd hdiff_0 j
    obtain ⟨B₂, _, hB₂⟩ := bounded_comp_clm_of_compact_support curvedDiffCLM
      (by norm_num : (0 : ℝ) ≤ 2) norm_curvedDiffCLM_le htail_cd htail_0 j
    obtain ⟨B₃, _, hB₃⟩ := bounded_comp_clm_of_compact_support (ContinuousLinearMap.snd ℝ ℝ ℝ)
      zero_le_one norm_sndCLM_le hsnd_cd hsnd_0 j
    refine ⟨B₁ + ‖(yStar : ℂ)‖ + B₂ + B₃, by positivity, fun p ↦ ?_⟩
    have heq : restFn = diffRest + tailSnd := by ext q; simp [diffRest]
    have hadd1 := iteratedFDeriv_add_apply (x := p) ((hdiff_cd.of_le (htop j)).contDiffAt)
      ((htailSnd_cd.of_le (htop j)).contDiffAt)
    have hadd2 := iteratedFDeriv_add_apply (x := p) (f := constRest + tailRest ∘ curvedDiffCLM)
      (g := sndRest ∘ ContinuousLinearMap.snd ℝ ℝ ℝ) (i := j)
      (((contDiff_const (c := (yStar : ℂ))).add
        (htail_cd.comp curvedDiffCLM.contDiff)).of_le (htop j)).contDiffAt
      ((hsnd_cd.comp (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff).of_le (htop j)).contDiffAt
    have hadd3 := iteratedFDeriv_add_apply (x := p) (f := constRest)
      (g := tailRest ∘ curvedDiffCLM) (i := j) contDiffAt_const
      ((htail_cd.comp curvedDiffCLM.contDiff).of_le (htop j)).contDiffAt
    rw [heq, hadd1, show tailSnd = (constRest + tailRest ∘ curvedDiffCLM) +
      sndRest ∘ ContinuousLinearMap.snd ℝ ℝ ℝ from rfl, hadd2, hadd3]
    have h1 := norm_add_le (iteratedFDeriv ℝ j diffRest p)
      ((iteratedFDeriv ℝ j constRest p + iteratedFDeriv ℝ j (tailRest ∘ curvedDiffCLM) p) +
        iteratedFDeriv ℝ j (sndRest ∘ ContinuousLinearMap.snd ℝ ℝ ℝ) p)
    have h2 := norm_add_le (iteratedFDeriv ℝ j constRest p +
        iteratedFDeriv ℝ j (tailRest ∘ curvedDiffCLM) p)
      (iteratedFDeriv ℝ j (sndRest ∘ ContinuousLinearMap.snd ℝ ℝ ℝ) p)
    have h3 := norm_add_le (iteratedFDeriv ℝ j constRest p)
      (iteratedFDeriv ℝ j (tailRest ∘ curvedDiffCLM) p)
    linarith [hB₁ p, hB₂ p, hB₃ p, norm_iteratedFDeriv_const_le (E := ℝ × ℝ) (yStar : ℂ) j p]
  have hG_j : ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ j G p‖ ≤ B := by
    intro j
    let constG : ℝ × ℝ → ℂ := fun _ ↦ phi2Sol Q₀ yStar / 2
    let sndG : ℝ → ℂ := fun s ↦
      (Real.sin (theta0 (constCurvedY0 yStar) s) : ℂ) ^ 2 *
        phi2Sol Q₀ (travelTime (constCurvedY0 yStar) yStar s) / 2 - phi2Sol Q₀ yStar / 2
    let baseG : ℝ × ℝ → ℂ := constG + sndG ∘ ContinuousLinearMap.snd ℝ ℝ ℝ
    let diffG : ℝ × ℝ → ℂ := G - baseG
    have hsndG_cd : ContDiff ℝ (⊤ : ℕ∞) sndG :=
      ((((Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp hth_cd)).pow 2).mul
        ((contDiff_phi2Sol hQ₀).comp hT_cd)).div_const 2).sub contDiff_const
    have hsndG_0 : ∀ s : ℝ, R < |s| → sndG s = 0 := fun s hs ↦ by
      have hout := constCurvedY0_outside hyStar hs
      simp only [sndG, hout.2.2.2.2.1, hout.2.2.2.2.2.2.2, Complex.ofReal_one, one_pow, one_mul,
        sub_self]
    have hbaseG_cd : ContDiff ℝ (⊤ : ℕ∞) baseG :=
      contDiff_const.add (hsndG_cd.comp (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff)
    have hdiffG_cd : ContDiff ℝ (⊤ : ℕ∞) diffG := hG_cd.sub hbaseG_cd
    have hdiffG_0 : ∀ p : ℝ × ℝ, R + 4 * yStar + 3 < |p.1| ∨ R < |p.2| → diffG p = 0 := by
      intro p hp
      have hout_eq (hR_gt : R < |p.2|) : diffG p = 0 := by
        have hout := constCurvedY0_outside hyStar hR_gt
        simp only [diffG, baseG, Pi.sub_apply, Pi.add_apply, Function.comp_apply,
          ContinuousLinearMap.coe_snd', G, constG, sndG, hout.2.2.2.2.1,
          hout.2.2.2.2.2.2.1, hout.2.2.2.2.2.2.2, mul_zero, add_zero, Complex.ofReal_one,
          one_pow, one_mul]
        ring
      rcases hp with hx | hs
      · rcases le_or_gt |p.2| R with hsR | hsR
        · have hfar := constCurved_far_x_bounds hyStar hsR hx
          simp [diffG, baseG, G, constG, sndG, hA5.2.2.2 _ hfar.1]
        · exact hout_eq hsR
      · exact hout_eq hs
    obtain ⟨B₁, _, hB₁⟩ := bounded_of_compact_box_support hdiffG_cd hdiffG_0 j
    obtain ⟨B₂, _, hB₂⟩ := bounded_comp_clm_of_compact_support (ContinuousLinearMap.snd ℝ ℝ ℝ)
      zero_le_one norm_sndCLM_le hsndG_cd hsndG_0 j
    refine ⟨B₁ + ‖phi2Sol Q₀ yStar / 2‖ + B₂, by positivity, fun p ↦ ?_⟩
    have heq : G = diffG + baseG := by ext q; simp [diffG]
    have hadd1 := iteratedFDeriv_add_apply (x := p) ((hdiffG_cd.of_le (htop j)).contDiffAt)
      ((hbaseG_cd.of_le (htop j)).contDiffAt)
    have hadd2 := iteratedFDeriv_add_apply (x := p) (f := constG)
      (g := sndG ∘ ContinuousLinearMap.snd ℝ ℝ ℝ) (i := j) contDiffAt_const
      ((hsndG_cd.comp (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff).of_le (htop j)).contDiffAt
    rw [heq, hadd1, show baseG = constG + sndG ∘ ContinuousLinearMap.snd ℝ ℝ ℝ from rfl, hadd2]
    have h1 := norm_add_le (iteratedFDeriv ℝ j diffG p) (iteratedFDeriv ℝ j constG p +
        iteratedFDeriv ℝ j (sndG ∘ ContinuousLinearMap.snd ℝ ℝ ℝ) p)
    have h2 := norm_add_le (iteratedFDeriv ℝ j constG p)
      (iteratedFDeriv ℝ j (sndG ∘ ContinuousLinearMap.snd ℝ ℝ ℝ) p)
    linarith [hB₁ p, hB₂ p, norm_iteratedFDeriv_const_le (E := ℝ × ℝ) (phi2Sol Q₀ yStar / 2) j p]
  have hu_pos_fin : ∀ j : Fin 7,
      ∃ B : ℝ, 0 ≤ B ∧ (1 ≤ j.1 → ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ j.1 uFn p‖ ≤ B) := by
    intro j
    by_cases hj1 : 1 ≤ j.1
    · let diffCLM_C : ℝ × ℝ →L[ℝ] ℂ := Complex.ofRealCLM.comp curvedDiffCLM
      let uX : ℝ → ℂ := fun s ↦ ((constCurvedX yStar s - s : ℝ) : ℂ)
      have huX_cd : ContDiff ℝ (⊤ : ℕ∞) uX :=
        Complex.ofRealCLM.contDiff.comp (hX_cd.sub contDiff_id)
      have huX_0 : ∀ s : ℝ, R < |s| → uX s = 0 := fun s hs ↦ by
        simp [uX, (constCurvedY0_outside hyStar hs).2.2.2.1]
      obtain ⟨B₁, hB₁_nn, hB₁⟩ := bounded_comp_clm_of_compact_support
        (ContinuousLinearMap.snd ℝ ℝ ℝ) zero_le_one norm_sndCLM_le huX_cd huX_0 j.1
      refine ⟨‖diffCLM_C‖ + B₁, by positivity, fun _ p ↦ ?_⟩
      have heq : uFn = (diffCLM_C : ℝ × ℝ → ℂ) - uX ∘ ContinuousLinearMap.snd ℝ ℝ ℝ := by
        ext q; simp [uFn, diffCLM_C, curvedDiffCLM_apply, uX]
      rw [heq, iteratedFDeriv_sub_apply (diffCLM_C.contDiff.of_le (htop j.1)).contDiffAt
        ((huX_cd.comp (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff).of_le (htop j.1)).contDiffAt]
      have hL : ‖iteratedFDeriv ℝ j.1 diffCLM_C p‖ ≤ ‖diffCLM_C‖ := by
        rcases eq_or_lt_of_le hj1 with hj_eq | hj2
        · rw [← hj_eq, norm_iteratedFDeriv_one, diffCLM_C.fderiv]
        · rw [norm_iteratedFDeriv_clm_ge_two diffCLM_C hj2 p, norm_zero]; exact norm_nonneg _
      exact (norm_sub_le _ _).trans (add_le_add hL (hB₁ p))
    · exact ⟨0, le_rfl, fun h ↦ absurd h hj1⟩
  choose fRest hfRest using fun j : Fin 7 ↦ hrest_j j.1
  choose fG hfG using fun j : Fin 7 ↦ hG_j j.1
  choose fU hfU using hu_pos_fin
  let B_rest : ℝ := ∑ j : Fin 7, fRest j; let B_G : ℝ := ∑ j : Fin 7, fG j
  let B_u : ℝ := 1 + ∑ j : Fin 7, fU j
  have hB_rest_nn : 0 ≤ B_rest := Finset.sum_nonneg fun j _ ↦ (hfRest j).1
  have hB_G_nn : 0 ≤ B_G := Finset.sum_nonneg fun j _ ↦ (hfG j).1
  have hB_u_ge1 : 1 ≤ B_u := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ (hfU j).1)
  have hRest_bd : ∀ j ≤ 6, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ j restFn p‖ ≤ B_rest := fun j hj p ↦
    ((hfRest ⟨j, by omega⟩).2 p).trans
      (Finset.single_le_sum (fun i _ ↦ (hfRest i).1) (Finset.mem_univ _))
  have hG_bd : ∀ j ≤ 6, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ j G p‖ ≤ B_G := fun j hj p ↦
    ((hfG ⟨j, by omega⟩).2 p).trans
      (Finset.single_le_sum (fun i _ ↦ (hfG i).1) (Finset.mem_univ _))
  have hu_bd : ∀ j ≤ 6, ∀ x s : ℝ,
      ‖iteratedFDeriv ℝ j uFn (x, s)‖ ≤ B_u * (1 + |x - constCurvedX yStar s|) := by
    intro j hj x s
    rcases eq_or_ne j 0 with rfl | hj0
    · rw [norm_iteratedFDeriv_zero]
      have hu_norm : ‖uFn (x, s)‖ = |x - constCurvedX yStar s| := by
        dsimp only [uFn]; rw [Complex.norm_real, Real.norm_eq_abs]
      rw [hu_norm]
      calc |x - constCurvedX yStar s| ≤ 1 + |x - constCurvedX yStar s| :=
            le_add_of_nonneg_left zero_le_one
        _ = 1 * (1 + |x - constCurvedX yStar s|) := (one_mul _).symm
        _ ≤ B_u * (1 + |x - constCurvedX yStar s|) :=
            mul_le_mul_of_nonneg_right hB_u_ge1 (by positivity)
    · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
      let jf : Fin 7 := ⟨j, by omega⟩
      have hfU_le : fU jf ≤ B_u :=
        (Finset.single_le_sum (fun i _ ↦ (hfU i).1) (Finset.mem_univ jf)).trans
          (le_add_of_nonneg_left zero_le_one)
      exact ((hfU jf).2 hj1 (x, s)).trans (hfU_le.trans
        (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (abs_nonneg _))))
  let C_sq : ℝ := 2 ^ 6 * B_u ^ 2 * 2; let C : ℝ := B_rest + 2 ^ 6 * C_sq * B_G + 1
  refine ⟨C, by positivity, by norm_num, by positivity, fun j hj x s ↦ ?_⟩
  set r : ℝ := |x - constCurvedX yStar s|
  have h1r2 : 1 ≤ 1 + r ^ 2 := le_add_of_nonneg_right (sq_nonneg r)
  have hsq_r : (1 + r) ^ 2 ≤ 2 * (1 + r ^ 2) := by nlinarith [sq_nonneg (1 - r)]
  have husq_bd : ∀ i ≤ 6, ‖iteratedFDeriv ℝ i (uFn * uFn) (x, s)‖ ≤ C_sq * (1 + r ^ 2) := by
    intro i hi
    refine (norm_iteratedFDeriv_mul_le huFn_cd huFn_cd (x, s) (n := i) (htop i)).trans ?_
    have hsum : ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * ‖iteratedFDeriv ℝ k uFn (x, s)‖ *
          ‖iteratedFDeriv ℝ (i - k) uFn (x, s)‖ ≤
        (∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ)) * (B_u ^ 2 * (1 + r) ^ 2) := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk6 : k ≤ 6 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hi
      have h1 := hu_bd k hk6 x s; have h2 := hu_bd (i - k) (by omega) x s
      calc (i.choose k : ℝ) * ‖iteratedFDeriv ℝ k uFn (x, s)‖ *
              ‖iteratedFDeriv ℝ (i - k) uFn (x, s)‖
          ≤ (i.choose k : ℝ) * (B_u * (1 + r)) * (B_u * (1 + r)) := by gcongr
        _ = (i.choose k : ℝ) * (B_u ^ 2 * (1 + r) ^ 2) := by ring
    have hch : ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) = (2 : ℝ) ^ i := by
      exact_mod_cast Nat.sum_range_choose i
    have hpow2 : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ 6 := pow_le_pow_right₀ (by norm_num) hi
    calc ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * ‖iteratedFDeriv ℝ k uFn (x, s)‖ *
            ‖iteratedFDeriv ℝ (i - k) uFn (x, s)‖
        ≤ (2 : ℝ) ^ i * (B_u ^ 2 * (1 + r) ^ 2) := hch ▸ hsum
      _ ≤ (2 : ℝ) ^ 6 * (B_u ^ 2 * (2 * (1 + r ^ 2))) := by gcongr
      _ = C_sq * (1 + r ^ 2) := by dsimp only [C_sq]; ring
  have hprod_bd : ‖iteratedFDeriv ℝ j ((uFn * uFn) * G) (x, s)‖ ≤
      2 ^ 6 * C_sq * B_G * (1 + r ^ 2) := by
    refine (norm_iteratedFDeriv_mul_le (huFn_cd.mul huFn_cd) hG_cd (x, s) (n := j)
      (htop j)).trans ?_
    have hsum : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (uFn * uFn) (x, s)‖ * ‖iteratedFDeriv ℝ (j - i) G (x, s)‖ ≤
        (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) * (C_sq * (1 + r ^ 2) * B_G) := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i hi ↦ ?_
      have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h1 := husq_bd i (hij.trans hj); have h2 := hG_bd (j - i) (by omega) (x, s)
      have hCsq : 0 ≤ C_sq := by dsimp only [C_sq]; positivity
      calc (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (uFn * uFn) (x, s)‖ *
              ‖iteratedFDeriv ℝ (j - i) G (x, s)‖
          ≤ (j.choose i : ℝ) * (C_sq * (1 + r ^ 2)) * B_G := by gcongr
        _ = (j.choose i : ℝ) * (C_sq * (1 + r ^ 2) * B_G) := by ring
    have hch : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) = (2 : ℝ) ^ j := by
      exact_mod_cast Nat.sum_range_choose j
    have hpow2 : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ 6 := pow_le_pow_right₀ (by norm_num) hj
    have hCsq : 0 ≤ C_sq := by dsimp only [C_sq]; positivity
    calc ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (uFn * uFn) (x, s)‖ * ‖iteratedFDeriv ℝ (j - i) G (x, s)‖
        ≤ (2 : ℝ) ^ j * (C_sq * (1 + r ^ 2) * B_G) := hch ▸ hsum
      _ ≤ (2 : ℝ) ^ 6 * (C_sq * (1 + r ^ 2) * B_G) := by gcongr
      _ = 2 ^ 6 * C_sq * B_G * (1 + r ^ 2) := by ring
  have hadd := iteratedFDeriv_add_apply (x := (x, s)) (f := restFn) (g := (uFn * uFn) * G)
    (i := j) ((hrest_cd.of_le (htop j)).contDiffAt)
    ((((huFn_cd.mul huFn_cd).mul hG_cd).of_le (htop j)).contDiffAt)
  rw [hϕ_eq, hadd, show |x - constCurvedX yStar s| ^ (2 : ℝ) = r ^ 2 by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
  have hr1 : ‖iteratedFDeriv ℝ j restFn (x, s)‖ ≤ B_rest * (1 + r ^ 2) :=
    (hRest_bd j hj (x, s)).trans (le_mul_of_one_le_right hB_rest_nn h1r2)
  exact (norm_add_le _ _).trans (by dsimp only [C]; linarith)

/-- `constCurvedPhase Q₀ yStar` satisfies `AssumpA4` with explicit positive lower and upper
bounds `Q₀ / (5 * (Q₀² + 81 * y*²))` and `Q₀⁻¹`. -/
theorem constCurved_assumpA4 {Q₀ yStar : ℝ} (hQ₀ : 0 < Q₀) (hyStar : 0 < yStar) :
    AssumpA4 (constCurvedPhase Q₀ yStar) (constCurvedX yStar)
      (Q₀ / (5 * (Q₀ ^ 2 + 81 * yStar ^ 2))) Q₀⁻¹ := by
  refine ⟨by positivity, fun s ↦ ?_⟩
  have hslice := constCurvedPhase_eq_rayCentered_along_slice (Q₀ := Q₀) (yStar := yStar) s
  rw [hslice.iteratedDeriv_eq 2, constCurvedX_def,
    (rayCenteredBeamPhase_slice_derivs hQ₀ _ yStar s).2.1]
  have him_eq : ((Real.sin (theta0 (constCurvedY0 yStar) s) : ℂ) ^ 2 *
      phi2Sol Q₀ (travelTime (constCurvedY0 yStar) yStar s)).im =
      Real.sin (theta0 (constCurvedY0 yStar) s) ^ 2 *
        (Q₀ / (Q₀ ^ 2 + travelTime (constCurvedY0 yStar) yStar s ^ 2)) := by
    rw [show (Real.sin (theta0 (constCurvedY0 yStar) s) : ℂ) ^ 2 =
        ((Real.sin (theta0 (constCurvedY0 yStar) s) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.im_ofReal_mul, phi2Sol_im]
  rw [him_eq]
  have hbd := constCurvedY0_pointwise_bounds hyStar s
  set d := 1 + deriv (constCurvedY0 yStar) s ^ 2
  have hd_ge1 : 1 ≤ d := by dsimp only [d]; linarith [sq_nonneg (deriv (constCurvedY0 yStar) s)]
  have hd_le5 : d ≤ 5 := by
    have h1 : deriv (constCurvedY0 yStar) s ^ 2 ≤ 4 := by
      have := abs_le.mp hbd.2.2.1; nlinarith
    dsimp only [d]; linarith
  have hsin_sq : Real.sin (theta0 (constCurvedY0 yStar) s) ^ 2 = d⁻¹ := by
    rw [sin_theta0, div_pow, one_pow, Real.sq_sqrt (by positivity), one_div]
  have hT_bd : travelTime (constCurvedY0 yStar) yStar s ^ 2 ≤ 81 * yStar ^ 2 := by
    rw [travelTime_def]
    have hsqrt_le : Real.sqrt d ≤ 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hT_le : (yStar - constCurvedY0 yStar s) * Real.sqrt d ≤ 9 * yStar :=
      calc (yStar - constCurvedY0 yStar s) * Real.sqrt d
          ≤ (3 * yStar) * 3 := mul_le_mul hbd.2.1 hsqrt_le (Real.sqrt_nonneg _) (by linarith)
        _ = 9 * yStar := by ring
    have hT_nn : 0 ≤ (yStar - constCurvedY0 yStar s) * Real.sqrt d :=
      mul_nonneg hbd.1 (Real.sqrt_nonneg _)
    nlinarith
  rw [hsin_sq]
  refine ⟨?_, ?_⟩
  · have hinv : (1 / 5 : ℝ) ≤ d⁻¹ := by
      rw [one_div]; exact inv_anti₀ (by linarith) hd_le5
    have hq : Q₀ / (Q₀ ^ 2 + 81 * yStar ^ 2) ≤
        Q₀ / (Q₀ ^ 2 + travelTime (constCurvedY0 yStar) yStar s ^ 2) :=
      div_le_div_of_nonneg_left hQ₀.le (by positivity) (by linarith)
    calc Q₀ / (5 * (Q₀ ^ 2 + 81 * yStar ^ 2))
        = (1 / 5) * (Q₀ / (Q₀ ^ 2 + 81 * yStar ^ 2)) := by field_simp
      _ ≤ d⁻¹ * (Q₀ / (Q₀ ^ 2 + travelTime (constCurvedY0 yStar) yStar s ^ 2)) :=
          mul_le_mul hinv hq (by positivity) (by positivity)
  · have hq_le : Q₀ / (Q₀ ^ 2 + travelTime (constCurvedY0 yStar) yStar s ^ 2) ≤ Q₀⁻¹ := by
      calc Q₀ / (Q₀ ^ 2 + travelTime (constCurvedY0 yStar) yStar s ^ 2)
          ≤ Q₀ / Q₀ ^ 2 := div_le_div_of_nonneg_left hQ₀.le (sq_pos_of_pos hQ₀)
              (le_add_of_nonneg_right (sq_nonneg _))
        _ = Q₀⁻¹ := by field_simp [hQ₀.ne']
    calc d⁻¹ * (Q₀ / (Q₀ ^ 2 + travelTime (constCurvedY0 yStar) yStar s ^ 2))
        ≤ 1 * Q₀⁻¹ :=
          mul_le_mul ((inv_le_one₀ (by positivity)).mpr hd_ge1) hq_le (by positivity) zero_le_one
      _ = Q₀⁻¹ := one_mul _

/-- `constCurvedPhase Q₀ yStar` satisfies `IsCentralRayPhase` for `constCurvedX yStar`. -/
theorem constCurved_isCentralRayPhase {Q₀ yStar : ℝ} (hQ₀ : 0 < Q₀) (hyStar : 0 < yStar) :
    IsCentralRayPhase (constCurvedPhase Q₀ yStar) (constCurvedX yStar) := by
  rw [IsCentralRayPhase_def]
  intro s
  have hval : (constCurvedPhase Q₀ yStar (constCurvedX yStar s, s)).im = 0 := by
    simp [constCurvedPhase_def]
  have hfst : (partialFst (constCurvedPhase Q₀ yStar) (constCurvedX yStar s, s)).im = 0 := by
    rw [partialFst_def, (constCurvedPhase_eq_rayCentered_along_slice s).deriv_eq,
      constCurvedX_def, (rayCenteredBeamPhase_slice_derivs hQ₀ _ yStar s).1]
    simp
  have hsnd : partialSnd (constCurvedPhase Q₀ yStar) (constCurvedX yStar s, s) = 0 := by
    rw [partialSnd_def]
    obtain ⟨hX_cd, _, hth_cd, _, _, _⟩ := constCurved_aux_contDiff hyStar
    have hA5 := assumpA5_smoothRadialCutoff (by norm_num : (0 : ℝ) < 2)
    let x := constCurvedX yStar s
    have hcont : Continuous (fun t : ℝ ↦ |x - constCurvedX yStar t|) :=
      (continuous_const.sub hX_cd.continuous).abs
    have hopen : IsOpen {t : ℝ | |x - constCurvedX yStar t| < 1} := isOpen_lt hcont continuous_const
    have hev : (fun t : ℝ ↦ constCurvedPhase Q₀ yStar (x, t)) =ᶠ[𝓝 s]
        fun t : ℝ ↦ rayCenteredBeamPhase Q₀ (constCurvedY0 yStar) yStar (x, t) := by
      filter_upwards [hopen.mem_nhds (by simp [x] : s ∈ _)] with t ht
      have hc1 := hA5.2.2.1 (x - constCurvedX yStar t) (by linarith)
      rw [constCurvedX_def] at hc1
      simp only [constCurvedPhase_def, rayCenteredBeamPhase_def, rayCoordT_eq_travelTime_add,
        rayCoordN_eq_sub_XConst, constCurvedX_def, hc1, mul_one]
    rw [hev.deriv_eq]
    let uFn : ℝ → ℝ := fun t ↦ x - constCurvedX yStar t
    let tFn : ℝ → ℝ := fun t ↦ travelTime (constCurvedY0 yStar) yStar t +
      uFn t * Real.cos (theta0 (constCurvedY0 yStar) t)
    let nFn : ℝ → ℝ := fun t ↦ uFn t * Real.sin (theta0 (constCurvedY0 yStar) t)
    have hu_0 : uFn s = 0 := sub_self x
    have hn_0 : nFn s = 0 := by simp [nFn, hu_0]
    have hu_d : HasDerivAt uFn (-deriv (constCurvedX yStar) s) s :=
      ((hasDerivAt_const s x).sub ((hX_cd.differentiable (by simp) s).hasDerivAt)).congr_deriv
        (by ring)
    have hcos_d := (Real.contDiff_cos.comp hth_cd).differentiable (by simp) s |>.hasDerivAt
    have hsin_d := (Real.contDiff_sin.comp hth_cd).differentiable (by simp) s |>.hasDerivAt
    have hy0_cd := constCurvedY0_contDiff hyStar
    have hT_d := hasDerivAt_travelTime_sub_XConst_cos yStar (hy0_cd.of_le (by norm_num)) s
    have ht_d : HasDerivAt tFn 0 s := by
      have huc := hu_d.mul hcos_d
      rw [hu_0, zero_mul, add_zero] at huc
      exact (hT_d.add huc).congr_deriv (by
        simp only [Function.comp_apply]
        rw [show constCurvedX yStar = XConst (constCurvedY0 yStar) yStar from
          funext (constCurvedX_def yStar)]
        ring)
    obtain ⟨dn, hn_d⟩ : ∃ dn : ℝ, HasDerivAt nFn dn s := ⟨_, hu_d.mul hsin_d⟩
    have hnC_d : HasDerivAt (fun t ↦ (nFn t : ℂ)) (dn : ℂ) s := by
      simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hn_d
    have hn2_d : HasDerivAt (fun t ↦ (nFn t : ℂ) ^ 2) 0 s := by simpa [hn_0] using hnC_d.fun_pow 2
    have hn4_d : HasDerivAt (fun t ↦ (nFn t : ℂ) ^ 4) 0 s := by simpa [hn_0] using hnC_d.fun_pow 4
    have hphi2_diff : DifferentiableAt ℝ (fun t ↦ phi2Sol Q₀ (tFn t) / 2) s :=
      (((contDiff_phi2Sol hQ₀).differentiable (by simp) (tFn s)).comp s
        ht_d.differentiableAt).div_const 2
    have hphi4_diff : DifferentiableAt ℝ (fun t ↦ phi4Sol Q₀ (tFn t) / 24) s :=
      (((contDiff_phi4Sol hQ₀).differentiable (by simp) (tFn s)).comp s
        ht_d.differentiableAt).div_const 24
    have hterm2_d : HasDerivAt (fun t ↦ (nFn t : ℂ) ^ 2 * (phi2Sol Q₀ (tFn t) / 2)) 0 s := by
      simpa [hn_0] using hn2_d.fun_mul hphi2_diff.hasDerivAt
    have hterm4_d : HasDerivAt (fun t ↦ (nFn t : ℂ) ^ 4 * (phi4Sol Q₀ (tFn t) / 24)) 0 s := by
      simpa [hn_0] using hn4_d.fun_mul hphi4_diff.hasDerivAt
    have htC_d : HasDerivAt (fun t ↦ (tFn t : ℂ)) 0 s := by
      simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s ht_d
    have heq : (fun t : ℝ ↦ rayCenteredBeamPhase Q₀ (constCurvedY0 yStar) yStar (x, t)) =
        fun t : ℝ ↦ (tFn t : ℂ) + (nFn t : ℂ) ^ 2 * (phi2Sol Q₀ (tFn t) / 2) +
          (nFn t : ℂ) ^ 4 * (phi4Sol Q₀ (tFn t) / 24) := by
      ext t; simp only [rayCenteredBeamPhase_def, rayCoordT_eq_travelTime_add,
        rayCoordN_eq_sub_XConst, constCurvedX_def, tFn, nFn, uFn]; ring
    rw [heq]; simpa using ((htC_d.fun_add hterm2_d).fun_add hterm4_d).deriv
  exact ⟨hval, hfst, hsnd⟩

/-- Joint intended-domain witness theorem for the genuine curved-source (`y₀''(0) = -1`)
Gaussian beam carrier. -/
theorem constCurved_intendedDomain_witness {Q₀ yStar α : ℝ}
    (hQ₀ : 0 < Q₀) (hyStar : 0 < yStar) (hα : 0 < α) :
    AssumpA1 (constCurvedAmp Q₀ yStar) (constCurvedPhase Q₀ yStar) (constCurvedX yStar) 2 0 ∧
      (∃ C > 0, AssumpA2 (constCurvedPhase Q₀ yStar) (constCurvedX yStar) 2 0 2 C) ∧
      (∃ c₁X > 0, AssumpA3 (constCurvedX yStar) (1 / 16) c₁X) ∧
      AssumpA4 (constCurvedPhase Q₀ yStar) (constCurvedX yStar)
        (Q₀ / (5 * (Q₀ ^ 2 + 81 * yStar ^ 2))) Q₀⁻¹ ∧
      IsCentralRayPhase (constCurvedPhase Q₀ yStar) (constCurvedX yStar) ∧
      AssumpA5 α (smoothRadialCutoff α) :=
  ⟨constCurved_assumpA1 hQ₀ hyStar, constCurved_assumpA2 hQ₀ hyStar,
    constCurvedX_assumpA3 hyStar, constCurved_assumpA4 hQ₀ hyStar,
    constCurved_isCentralRayPhase hQ₀ hyStar, assumpA5_smoothRadialCutoff hα⟩

end CurvedBeamWitness

/-! ### 3. Curved-Source Bridges, Errata Disproofs, and Non-Vacuity of `main_thm` -/

section CurvedBridgesAndErrata

private lemma curved_diffeo_inv_props {yStar c₁X : ℝ} (hyStar : 0 < yStar)
    (hA3 : AssumpA3 (constCurvedX yStar) (1 / 16) c₁X)
    (hX_cd : ContDiff ℝ (2 + 1 : ℕ) (constCurvedX yStar)) :
    let m : ℝ → ℝ := (contDiffDiffeomorph_of_deriv_bounds hA3.1 hX_cd hA3.2).symm
    ContDiff ℝ 3 m ∧ m 0 = 0 ∧ (∀ z : ℝ, constCurvedX yStar (m z) = z) := by
  intro m; let e := contDiffDiffeomorph_of_deriv_bounds hA3.1 hX_cd hA3.2
  have hm0 : m 0 = 0 := calc m 0 = m (e 0) := by rw [show e 0 = 0 from
      (constCurvedY0_central_jets hyStar).2.2.2.2]
    _ = 0 := e.symm_apply_apply 0
  exact ⟨contDiff_contDiffDiffeomorph_of_deriv_bounds_symm hA3.1 hX_cd hA3.2,
    hm0, fun z ↦ e.apply_symm_apply z⟩

/-- `cStar` at `0` for the curved-source model with any local `C^3` inverse `m` equals
`constCoeffCStar Q₀ yStar (-1) ω`. -/
theorem constCurved_cStar_of_inv {Q₀ yStar ω : ℝ} (hQ₀ : 0 < Q₀) (hyStar : 0 < yStar)
    {m : ℝ → ℝ} (hm : ContDiff ℝ 3 m) (hm0 : m 0 = 0)
    (hinv : ∀ᶠ z in 𝓝 (0 : ℝ), constCurvedX yStar (m z) = z) :
    cStar (constCurvedAmp Q₀ yStar) (constCurvedPhase Q₀ yStar) m 0 ω 0 =
      constCoeffCStar Q₀ yStar (-1) ω := by
  have hyjets := constCurvedY0_central_jets hyStar
  have hnear := constCurved_eq_rayCentered_near Q₀ yStar hyStar
  have hy0_cd : ContDiff ℝ 5 (constCurvedY0 yStar) :=
    (constCurvedY0_contDiff hyStar).of_le (by simp)
  have hinv' : ∀ᶠ z in 𝓝 (0 : ℝ), XConst (constCurvedY0 yStar) yStar (m z) = z := by
    simpa only [constCurvedX_def] using hinv
  exact rayCentered_cStar hQ₀ hy0_cd hyjets.1 hyjets.2.1 hyjets.2.2.1
    (by linarith : 1 - yStar * (-1 : ℝ) ≠ 0) hm hm0 hinv' hnear.1 hnear.2

/-- `beamWidth` at `0` for the curved-source model with any continuous inverse `m` fixing `0`
equals `constCoeffBeamWidth Q₀ yStar ω`. -/
theorem constCurved_beamWidth_of_inv {Q₀ yStar ω : ℝ} (hQ₀ : 0 < Q₀) (hyStar : 0 < yStar)
    (hω : 0 < ω) {m : ℝ → ℝ} (hm0 : m 0 = 0) (hm_cont : ContinuousAt m 0) :
    beamWidth (constCurvedPhase Q₀ yStar) m ω 0 = constCoeffBeamWidth Q₀ yStar ω := by
  have hyjets := constCurvedY0_central_jets hyStar
  have hnear := constCurved_eq_rayCentered_near Q₀ yStar hyStar
  exact rayCentered_beamWidth hQ₀ hω hyjets.1 hyjets.2.1 hm0 hm_cont hnear.2

/-- `cStar` at `0` for the genuine curved-source model with its canonical global inverse `m`
matches `constCoeffCStar Q₀ yStar (-1) ω`. -/
theorem constCurved_cStar {Q₀ yStar ω c₁X : ℝ} (hQ₀ : 0 < Q₀) (hyStar : 0 < yStar)
    (hA3 : AssumpA3 (constCurvedX yStar) (1 / 16) c₁X)
    (hX_cd : ContDiff ℝ (2 + 1 : ℕ) (constCurvedX yStar)) :
    let m : ℝ → ℝ := (contDiffDiffeomorph_of_deriv_bounds hA3.1 hX_cd hA3.2).symm
    cStar (constCurvedAmp Q₀ yStar) (constCurvedPhase Q₀ yStar) m 0 ω 0 =
      constCoeffCStar Q₀ yStar (-1) ω := by
  intro m
  obtain ⟨hm_cd, hm0, hinv⟩ := curved_diffeo_inv_props hyStar hA3 hX_cd
  exact constCurved_cStar_of_inv hQ₀ hyStar hm_cd hm0 (Eventually.of_forall hinv)

/-- `beamWidth` at `0` for the genuine curved-source model with its canonical global inverse `m`
matches `constCoeffBeamWidth Q₀ yStar ω`. -/
theorem constCurved_beamWidth {Q₀ yStar ω c₁X : ℝ} (hQ₀ : 0 < Q₀) (hyStar : 0 < yStar)
    (hω : 0 < ω) (hA3 : AssumpA3 (constCurvedX yStar) (1 / 16) c₁X)
    (hX_cd : ContDiff ℝ (2 + 1 : ℕ) (constCurvedX yStar)) :
    let m : ℝ → ℝ := (contDiffDiffeomorph_of_deriv_bounds hA3.1 hX_cd hA3.2).symm
    beamWidth (constCurvedPhase Q₀ yStar) m ω 0 = constCoeffBeamWidth Q₀ yStar ω := by
  intro m
  obtain ⟨hm_cd, hm0, _⟩ := curved_diffeo_inv_props hyStar hA3 hX_cd
  exact constCurved_beamWidth_of_inv hQ₀ hyStar hω hm0 hm_cd.continuous.continuousAt

/-- Exact bridge equating the genuine curved-source relative Taylor error coefficient at `0` to
`constRelError Q₀ yStar (-1) ω`. -/
theorem constCurved_relError {Q₀ yStar ω c₁X : ℝ} (hQ₀ : 0 < Q₀) (hyStar : 0 < yStar)
    (hω : 0 < ω) (hA3 : AssumpA3 (constCurvedX yStar) (1 / 16) c₁X)
    (hX_cd : ContDiff ℝ (2 + 1 : ℕ) (constCurvedX yStar)) :
    let m : ℝ → ℝ := (contDiffDiffeomorph_of_deriv_bounds hA3.1 hX_cd hA3.2).symm
    Real.sqrt ω * beamWidth (constCurvedPhase Q₀ yStar) m ω 0 ^ 3 *
        ‖cStar (constCurvedAmp Q₀ yStar) (constCurvedPhase Q₀ yStar) m 0 ω 0‖ *
        Real.sqrt |1 - yStar * (-1 : ℝ)| =
      constRelError Q₀ yStar (-1) ω := by
  intro m
  rw [constCurved_beamWidth hQ₀ hyStar hω hA3 hX_cd, constCurved_cStar hQ₀ hyStar hA3 hX_cd,
    constRelError_def]

/-- Genuine-carrier disproof of `\label{OR:eq:E_even_2}`'s `-i ω y*` phase sign: for the
standing-assumption-satisfying curved-source carrier `constCurved*` (with `y* = 1`), the large-`Q₀`
limit of `cStar * Q₀^(5/2)` carries `exp (+i ω)`, not `exp (-i ω)`. -/
theorem constCurved_erratum_E_even_2_phase_sign :
    ∃ (c₁X : ℝ) (hA3 : AssumpA3 (constCurvedX 1) (1 / 16) c₁X)
      (hX_cd : ContDiff ℝ (2 + 1 : ℕ) (constCurvedX 1)),
      let m : ℝ → ℝ := (contDiffDiffeomorph_of_deriv_bounds hA3.1 hX_cd hA3.2).symm
      (∀ Q₀ : ℝ, 0 < Q₀ →
        AssumpA1 (constCurvedAmp Q₀ 1) (constCurvedPhase Q₀ 1) (constCurvedX 1) 2 0 ∧
        (∃ C > 0, AssumpA2 (constCurvedPhase Q₀ 1) (constCurvedX 1) 2 0 2 C) ∧
        AssumpA4 (constCurvedPhase Q₀ 1) (constCurvedX 1)
          (Q₀ / (5 * (Q₀ ^ 2 + 81))) Q₀⁻¹ ∧
        IsCentralRayPhase (constCurvedPhase Q₀ 1) (constCurvedX 1)) ∧
      (∀ ω : ℝ, Filter.Tendsto (fun Q₀ : ℝ ↦
          cStar (constCurvedAmp Q₀ 1) (constCurvedPhase Q₀ 1) m 0 ω 0 * (Q₀ : ℂ) ^ (5 / 2 : ℂ))
        Filter.atTop (𝓝 (Complex.exp (Complex.I * (ω : ℂ) * (1 : ℂ)) *
          (constN4 / (Real.sqrt (1 + 1) : ℂ))))) ∧
      ¬ ∃ n : ℂ, ∀ ω ≥ (1 : ℝ),
        Filter.Tendsto (fun Q₀ : ℝ ↦
          cStar (constCurvedAmp Q₀ 1) (constCurvedPhase Q₀ 1) m 0 ω 0 * (Q₀ : ℂ) ^ (5 / 2 : ℂ))
        Filter.atTop (𝓝 (Complex.exp (-Complex.I * (ω : ℂ) * (1 : ℂ)) * n)) := by
  obtain ⟨c₁X, _, hA3⟩ := constCurvedX_assumpA3 one_pos
  have hX_cd : ContDiff ℝ (2 + 1 : ℕ) (constCurvedX 1) :=
    (constCurved_assumpA1 one_pos one_pos).2.2.2.1
  let m : ℝ → ℝ := (contDiffDiffeomorph_of_deriv_bounds hA3.1 hX_cd hA3.2).symm
  have hlim : ∀ ω : ℝ, Filter.Tendsto (fun Q₀ : ℝ ↦
      cStar (constCurvedAmp Q₀ 1) (constCurvedPhase Q₀ 1) m 0 ω 0 * (Q₀ : ℂ) ^ (5 / 2 : ℂ))
      Filter.atTop (𝓝 (Complex.exp (Complex.I * (ω : ℂ) * (1 : ℂ)) *
        (constN4 / (Real.sqrt (1 + 1) : ℂ)))) := by
    intro ω
    refine (erratum_E_even_2_phase_sign.2.2.1 one_pos ω).1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Q₀ hQ₀
    rw [constCurved_cStar hQ₀ one_pos hA3 hX_cd]
  refine ⟨c₁X, hA3, hX_cd, fun Q₀ hQ₀ ↦ ?_, hlim, ?_⟩
  · have hw := constCurved_intendedDomain_witness hQ₀ one_pos one_pos
    exact ⟨hw.1, hw.2.1, by simpa using hw.2.2.2.1, hw.2.2.2.2.1⟩
  · rintro ⟨n, hn⟩
    refine erratum_E_even_2_phase_sign.2.2.2 ⟨n, fun ω hω ↦ ?_⟩
    exact (hn ω hω).congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with Q₀ hQ₀
      rw [constCurved_cStar hQ₀ one_pos hA3 hX_cd])

/-- Genuine-carrier disproof of the un-modulused curved-source formulas for `|E_rel^c|`:
while the actual curved-source relative error is a non-negative real quantity obeying the modulused
small- and large-`Q₀` asymptotics, the un-modulused source right-hand sides have strictly negative
imaginary part. -/
theorem constCurved_erratum_E_rel_c_missing_modulus {yStar ω : ℝ}
    (hyStar : 0 < yStar) (hω : 0 < ω) :
    ∃ (c₁X : ℝ) (hA3 : AssumpA3 (constCurvedX yStar) (1 / 16) c₁X)
      (hX_cd : ContDiff ℝ (2 + 1 : ℕ) (constCurvedX yStar)),
      let m : ℝ → ℝ := (contDiffDiffeomorph_of_deriv_bounds hA3.1 hX_cd hA3.2).symm
      (∀ Q₀ : ℝ, 0 < Q₀ →
        Real.sqrt ω * beamWidth (constCurvedPhase Q₀ yStar) m ω 0 ^ 3 *
          ‖cStar (constCurvedAmp Q₀ yStar) (constCurvedPhase Q₀ yStar) m 0 ω 0‖ *
          Real.sqrt |1 - yStar * (-1 : ℝ)| = constRelError Q₀ yStar (-1) ω) ∧
      (∀ Q₀ : ℝ, 0 < Q₀ →
        (((ω : ℂ)⁻¹ * constN4 / (Q₀ : ℂ))).im < 0 ∧
        (((ω : ℂ)⁻¹ * (constN1 + constN2 * (yStar : ℂ) + constN3 * (yStar : ℂ) ^ 2) /
          (yStar : ℂ) * (Real.sqrt Q₀ : ℂ))).im < 0) := by
  obtain ⟨c₁X, _, hA3⟩ := constCurvedX_assumpA3 hyStar
  have hX_cd : ContDiff ℝ (2 + 1 : ℕ) (constCurvedX yStar) :=
    (constCurved_assumpA1 one_pos hyStar).2.2.2.1
  refine ⟨c₁X, hA3, hX_cd, fun Q₀ hQ₀ ↦ constCurved_relError hQ₀ hyStar hω hA3 hX_cd,
    fun Q₀ hQ₀ ↦ ⟨(erratum_E_rel_c_missing_modulus.2.1 ω Q₀ hω hQ₀).1,
      (erratum_E_rel_c_missing_modulus.2.2 yStar hyStar).2 ω Q₀ hω hQ₀ |>.1⟩⟩

/-- **Curved-source joint non-vacuous instantiation of `main_thm`**: constructs explicit smooth
cutoffs `smoothRadialCutoff α` and applies `main_thm` to the curved-source model `(constCurvedAmp
1 1, constCurvedPhase 1 1, constCurvedX 1)`, matching `constCoeffCStar 1 1 (-1) ω` and `y₀''(0) =
-1`. -/
theorem constCurved_main_thm_nonvacuous :
    ∃ (α c₁X : ℝ) (C_A2 : ℝ),
      0 < α ∧ 0 < c₁X ∧ 0 < C_A2 ∧ AssumpA5 α (smoothRadialCutoff α) ∧
      AssumpA1 (constCurvedAmp 1 1) (constCurvedPhase 1 1) (constCurvedX 1) 2 0 ∧
      AssumpA2 (constCurvedPhase 1 1) (constCurvedX 1) 2 0 2 C_A2 ∧
      ∃ hA3 : AssumpA3 (constCurvedX 1) (1 / 16) c₁X,
        AssumpA4 (constCurvedPhase 1 1) (constCurvedX 1) (1 / 410) 1 ∧
        IsCentralRayPhase (constCurvedPhase 1 1) (constCurvedX 1) ∧
        constCurvedY0 1 0 = 0 ∧ deriv (constCurvedY0 1) 0 = 0 ∧
        deriv (deriv (constCurvedY0 1)) 0 = -1 ∧
        let m : ℝ → ℝ := (contDiffDiffeomorph_of_deriv_bounds hA3.1
          (constCurved_assumpA1 one_pos one_pos).2.2.2.1 hA3.2).symm
        (∀ ω : ℝ, cStar (constCurvedAmp 1 1) (constCurvedPhase 1 1) m 0 ω 0 =
          constCoeffCStar 1 1 (-1) ω) ∧
        ∃ C₁ > 0, ∃ C₂ > 0, ∃ C' > 0, ∀ ω h x : ℝ, 1 ≤ ω → 0 < h →
          let η : ℝ := beamWidth (constCurvedPhase 1 1) m ω x
          ‖uSup (constCurvedAmp 1 1) (constCurvedPhase 1 1) (constCurvedX 1)
              (smoothRadialCutoff α) 0 ω x -
            uTildeDisc (constCurvedAmp 1 1) (constCurvedPhase 1 1) (constCurvedX 1)
              (smoothRadialCutoff α) 0 ω h x‖ ≤ C₁ * ω⁻¹ + C₂ * (h / η) ^ 2 ∧
          ‖taylorError (constCurvedAmp 1 1) (constCurvedPhase 1 1) (constCurvedX 1)
              (smoothRadialCutoff α) 0 ω x -
            cStar (constCurvedAmp 1 1) (constCurvedPhase 1 1) m 0 ω x *
              (Real.sqrt ω : ℂ) * (η : ℂ) ^ 3‖ ≤ C' * Real.sqrt ω * η ^ 4 := by
  have hw := constCurved_intendedDomain_witness (Q₀ := 1) (yStar := 1) (α := 1)
    one_pos one_pos one_pos
  obtain ⟨C_A2, hCA2_pos, hA2⟩ := hw.2.1
  obtain ⟨c₁X, hc₁X_pos, hA3⟩ := hw.2.2.1
  have hA4 : AssumpA4 (constCurvedPhase 1 1) (constCurvedX 1) (1 / 410) 1 := by
    convert hw.2.2.2.1 using 2 <;> norm_num
  obtain ⟨α₀, hα₀_pos, hmain⟩ := main_thm hw.1 hA2 hA3 hA4 hw.2.2.2.2.1 one_pos
  let α : ℝ := min α₀ 1
  have hα_pos : 0 < α := lt_min hα₀_pos one_pos
  have hA5 := assumpA5_smoothRadialCutoff hα_pos
  obtain ⟨C₁, hC₁_pos, C₂, hC₂_pos, C', hC'_pos, hbd⟩ :=
    hmain α (smoothRadialCutoff α) hα_pos (min_le_left _ _) hA5
  have hyjets := constCurvedY0_central_jets one_pos
  refine ⟨α, c₁X, C_A2, hα_pos, hc₁X_pos, hCA2_pos, hA5, hw.1, hA2, hA3, hA4, hw.2.2.2.2.1,
    hyjets.1, hyjets.2.1, hyjets.2.2.1, fun ω ↦ constCurved_cStar one_pos one_pos hA3 hw.1.2.2.2.1,
    C₁, hC₁_pos, C₂, hC₂_pos, C', hC'_pos, fun ω h x hω hh ↦ ?_⟩
  obtain ⟨_, _, _, ha, hcomb⟩ := hbd ω h x hω hh
  have hq0 : qStar 0 = 2 := by simp [qStar_def]
  have hω_pos : 0 < ω := lt_of_lt_of_le one_pos hω
  have hrpow : ω ^ (-(qStar 0 : ℝ) / 2) = ω⁻¹ := by
    rw [hq0]; norm_num; exact Real.rpow_neg_one ω
  rw [hrpow] at hcomb
  rw [hq0] at ha
  exact ⟨hcomb, ha⟩

end CurvedBridgesAndErrata

end Papers.arxiv_0908_3416
