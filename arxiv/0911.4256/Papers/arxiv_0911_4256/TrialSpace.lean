module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. V. Kudryashov, V. I. Reshetnyak,
   "Improved variational approach for the Cornell potential", arXiv:0911.4256 (v1),
   https://arxiv.org/abs/0911.4256v1. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_0911_4256.Defs
public import Mathlib.MeasureTheory.Function.L2Space

import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Trial Wavefunction Space, Regularity, Integrability, and Scaling Identities

Analytic foundations for the radial trial wavefunctions `trialWave l n a b r` of
`arXiv:0911.4256v1`: smoothness and exact derivatives on `(0, ∞)`, exact centrifugal cancellation
in `coreKineticOp l (trialCore l n b)`, integrability and `L²((0, ∞))` membership of the trial
core, its derivative, and `cornellSchrodingerOp l k (trialWave l n a b)` (under
`1 < 2 * l + 2 * b`), integration-by-parts positivity of `coreKineticInt`, `u2`, and `u3`, unit
`L²` normalization `‖trialWaveL2‖ = 1`, and scaling laws under `r ↦ a * r`.

## Main declarations

* `integrableOn_rpow_mul_exp_neg_rpow_Ioi`: general `(0, ∞)` integrability for
  `x ^ q * exp (-c x ^ b)`.
* `memLp_trialCore`, `coreL2NormSq_pos`, `trialNormConst_pos`, `memLp_trialWave`, `trialWaveL2`,
  `integral_sq_trialWave_eq_one`, `norm_trialWaveL2_eq_one`: `L²((0, ∞))` normalization.
* `integrableOn_coreKinetic`, `coreKineticInt_eq_integral_deriv_sq`, `coreKineticInt_pos`,
  `coreInvMoment_pos`, `coreLinMoment_pos`, `u2_pos`, `u3_pos`: IBP identity and strict positivity.
* `integral_trialWave_kinetic`, `integral_trialWave_invRadius`, `integral_trialWave_linRadius`,
  `integral_deriv_trialWave_sq`, `memLp_cornellSchrodingerOp_trialWave`: scaling identities and
  `L²` regularity of `H ψ`.

## Source correspondence

* `main.tex` (`arXiv:0911.4256v1`):
  - Equations (3)–(4): `memLp_trialWave`, `trialWaveL2`, `integral_sq_trialWave_eq_one`.
  - Equations (5)–(6) and unnumbered `u_2(b), u_3(b)`: `coreKineticInt_pos`, `u2_pos`, `u3_pos`,
    `integral_trialWave_kinetic`, `integral_trialWave_invRadius`, `integral_trialWave_linRadius`.
  - Equations (10)–(12) domain regularity: `memLp_cornellSchrodingerOp_trialWave`.
  - Equation (16): `integral_deriv_trialWave_sq`.
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial Set
open scoped Topology

namespace Papers.arxiv_0911_4256

/-! ### Power-exponential integrability and asymptotics on `(0, ∞)` -/

section PowerExpIntegrability

/-- For `q > -1`, `b > 0`, and `c > 0`, `x ↦ x ^ q * exp (-(c * x ^ b))` is integrable on
`(0, ∞)`. -/
theorem integrableOn_rpow_mul_exp_neg_rpow_Ioi {q b c : ℝ}
    (hq : -1 < q) (hb : 0 < b) (hc : 0 < c) :
    IntegrableOn (fun x : ℝ ↦ x ^ q * Real.exp (-(c * x ^ b))) (Ioi 0) := by
  have hα : 0 < (q + 1) / b := div_pos (by linarith) hb
  let f : ℝ → ℝ := fun u ↦ u ^ ((q + 1) / b - 1) * Real.exp (-(c * u))
  have hf : IntegrableOn f (Ioi 0) :=
    TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hα hc
  have hcomp : IntegrableOn (fun x : ℝ ↦ x ^ (b - 1) • f (x ^ b)) (Ioi 0) :=
    (integrableOn_Ioi_comp_rpow_iff' f hb.ne').mpr hf
  refine hcomp.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  have hxpos : 0 < x := hx
  have hxb_pos : 0 < x ^ b := Real.rpow_pos_of_pos hxpos b
  dsimp only [f, smul_eq_mul]
  rw [← Real.rpow_mul hxpos.le, mul_sub, mul_one, mul_div_cancel₀ _ hb.ne']
  have hpow : x ^ (b - 1) * x ^ (q + 1 - b) = x ^ q := by
    rw [← Real.rpow_add hxpos]
    congr 1
    ring
  rw [← mul_assoc, hpow]

/-- Polynomial times `x ^ q * exp (-(c * x ^ b))` is integrable on `(0, ∞)` for `q > -1`,
`b > 0`, `c > 0`. -/
theorem integrableOn_rpow_mul_exp_neg_rpow_mul_poly_Ioi {q b c : ℝ}
    (hq : -1 < q) (hb : 0 < b) (hc : 0 < c) (P : ℝ[X]) :
    IntegrableOn (fun x : ℝ ↦ x ^ q * Real.exp (-(c * x ^ b)) * P.eval (2 * x ^ b)) (Ioi 0) := by
  have hsum : IntegrableOn
      (fun x : ℝ ↦ ∑ i ∈ Finset.range (P.natDegree + 1),
        (P.coeff i * 2 ^ i) * (x ^ (q + (i : ℝ) * b) * Real.exp (-(c * x ^ b)))) (Ioi 0) := by
    refine integrable_finsetSum _ fun i _ ↦ ?_
    have hqi : -1 < q + (i : ℝ) * b := by
      have hib : 0 ≤ (i : ℝ) * b := by positivity
      linarith
    exact (integrableOn_rpow_mul_exp_neg_rpow_Ioi hqi hb hc).const_mul _
  refine hsum.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  have hxpos : 0 < x := hx
  rw [eval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_pow, ← Real.rpow_natCast (x ^ b) i, ← Real.rpow_mul hxpos.le, Real.rpow_add hxpos,
    mul_comm b (i : ℝ)]
  ring

/-- `x ^ q * exp (-(c * x ^ b))` tends to `0` as `x → ∞` for any `q : ℝ`, `b > 0`, `c > 0`. -/
theorem tendsto_rpow_mul_exp_neg_rpow_atTop (q : ℝ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ x ^ q * Real.exp (-(c * x ^ b))) atTop (𝓝 0) := by
  have hcomp : Tendsto (fun x : ℝ ↦ (x ^ b) ^ (q / b) * Real.exp (-c * (x ^ b))) atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (q / b) c hc).comp (tendsto_rpow_atTop hb)
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [← Real.rpow_mul hx.le, mul_div_cancel₀ _ hb.ne', neg_mul]

/-- Polynomial times `x ^ q * exp (-(c * x ^ b))` tends to `0` as `x → ∞` for `b > 0`, `c > 0`. -/
theorem tendsto_rpow_mul_exp_neg_rpow_mul_poly_atTop (q : ℝ) {b c : ℝ}
    (hb : 0 < b) (hc : 0 < c) (P : ℝ[X]) :
    Tendsto (fun x : ℝ ↦ x ^ q * Real.exp (-(c * x ^ b)) * P.eval (2 * x ^ b)) atTop (𝓝 0) := by
  have hsum : Tendsto
      (fun x : ℝ ↦ ∑ i ∈ Finset.range (P.natDegree + 1),
        (P.coeff i * 2 ^ i) * (x ^ (q + (i : ℝ) * b) * Real.exp (-(c * x ^ b))))
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _i ∈ Finset.range (P.natDegree + 1), (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finsetSum _ fun i _ ↦ ?_
    simpa only [mul_zero] using
      (tendsto_rpow_mul_exp_neg_rpow_atTop (q + (i : ℝ) * b) hb hc).const_mul _
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [eval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_pow, ← Real.rpow_natCast (x ^ b) i, ← Real.rpow_mul hx.le, Real.rpow_add hx,
    mul_comm b (i : ℝ)]
  ring

private lemma integral_Ioi_pos_of_continuousOn_nonneg {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Ioi 0)) (hint : IntegrableOn f (Ioi 0))
    (hnn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f x) (hpos : ∃ x ∈ Ioi (0 : ℝ), 0 < f x) :
    0 < ∫ x in Ioi (0 : ℝ), f x := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono hnn) hint]
  obtain ⟨x₀, hx₀, hfx₀⟩ := hpos
  have hopen : IsOpen (Ioi (0 : ℝ) ∩ {x | 0 < f x}) :=
    hcont.isOpen_inter_preimage isOpen_Ioi isOpen_Ioi
  have hx₀_mem : x₀ ∈ Ioi (0 : ℝ) ∩ {x | 0 < f x} := ⟨hx₀, hfx₀⟩
  have hpos_meas : 0 < volume (Ioi (0 : ℝ) ∩ {x | 0 < f x}) :=
    hopen.measure_pos volume ⟨x₀, hx₀_mem⟩
  have hsub : Ioi (0 : ℝ) ∩ {x | 0 < f x} ⊆ Function.support f ∩ Ioi 0 := by
    intro x ⟨hx, hfx⟩
    exact ⟨hfx.ne', hx⟩
  exact lt_of_lt_of_le hpos_meas (measure_mono hsub)

end PowerExpIntegrability

/-! ### Derivatives, smoothness, and centrifugal cancellation for `trialCore` -/

section TrialCoreDerivatives

private def polyExp (P : ℝ[X]) (t : ℝ) : ℝ :=
  Real.exp (-t) * P.eval (2 * t)

private def polyExpStep (P : ℝ[X]) : ℝ[X] :=
  -P + C 2 * P.derivative

private lemma continuous_polyExp (P : ℝ[X]) : Continuous (polyExp P) :=
  (Real.continuous_exp.comp continuous_neg).mul
    (P.continuous.comp (continuous_const.mul continuous_id))

private lemma hasDerivAt_polyExp (P : ℝ[X]) (t : ℝ) :
    HasDerivAt (polyExp P) (polyExp (polyExpStep P) t) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  have hpoly : HasDerivAt (fun s : ℝ ↦ P.eval (2 * s)) (2 * P.derivative.eval (2 * t)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    simpa [mul_comm, Function.comp_def] using HasDerivAt.comp t (P.hasDerivAt (2 * t)) hlin
  refine (hexp.mul hpoly).congr_deriv ?_
  simp only [polyExp, polyExpStep, eval_add, eval_neg, eval_mul, eval_C]
  ring

private def laguerreParam (l : ℕ) (b : ℝ) : ℝ :=
  (2 * (l : ℝ) + 1) / b

private def trialLaguerre (l n : ℕ) (b : ℝ) : ℝ[X] :=
  genLaguerre ℝ (laguerreParam l b) n

private lemma trialCore_eq_polyExp (l n : ℕ) (b x : ℝ) :
    trialCore l n b x = x ^ (l + 1) * polyExp (trialLaguerre l n b) (x ^ b) := by
  rw [trialCore_def, polyExp, trialLaguerre, laguerreParam, mul_assoc]

private def trialCoreDeriv (l n : ℕ) (b x : ℝ) : ℝ :=
  ((l : ℝ) + 1) * x ^ l * polyExp (trialLaguerre l n b) (x ^ b) +
    b * (x ^ l * x ^ b) * polyExp (polyExpStep (trialLaguerre l n b)) (x ^ b)

private lemma continuousOn_trialCoreDeriv {l n : ℕ} {b : ℝ} (hb : 0 < b) :
    ContinuousOn (trialCoreDeriv l n b) (Ici 0) := by
  have hrpow : ContinuousOn (fun x : ℝ ↦ x ^ b) (Ici 0) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr hb.le
  have hf0 : ContinuousOn (fun x : ℝ ↦ polyExp (trialLaguerre l n b) (x ^ b)) (Ici 0) :=
    (continuous_polyExp _).comp_continuousOn hrpow
  have hf1 : ContinuousOn (fun x : ℝ ↦ polyExp (polyExpStep (trialLaguerre l n b)) (x ^ b))
      (Ici 0) :=
    (continuous_polyExp _).comp_continuousOn hrpow
  have hpow : ContinuousOn (fun x : ℝ ↦ x ^ l) (Ici 0) := (continuous_pow l).continuousOn
  exact ((continuousOn_const.mul hpow).mul hf0).add
    ((continuousOn_const.mul (hpow.mul hrpow)).mul hf1)

private lemma hasDerivAt_trialCore {l n : ℕ} {b x : ℝ} (hx : 0 < x) :
    HasDerivAt (trialCore l n b) (trialCoreDeriv l n b x) x := by
  have hcongr : trialCore l n b = fun y ↦ y ^ (l + 1) * polyExp (trialLaguerre l n b) (y ^ b) :=
    funext (trialCore_eq_polyExp l n b)
  rw [hcongr]
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ (l + 1)) (((l + 1 : ℕ) : ℝ) * x ^ l) x := by
    simpa using hasDerivAt_pow (l + 1) x
  have hrpow : HasDerivAt (fun y : ℝ ↦ y ^ b) (b * x ^ (b - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hcomp : HasDerivAt (fun y : ℝ ↦ polyExp (trialLaguerre l n b) (y ^ b))
      (polyExp (polyExpStep (trialLaguerre l n b)) (x ^ b) * (b * x ^ (b - 1))) x := by
    simpa only [Function.comp_def] using
      (hasDerivAt_polyExp (trialLaguerre l n b) (x ^ b)).comp x hrpow
  refine (hpow.mul hcomp).congr_deriv ?_
  have hxb : x ^ (l + 1) * x ^ (b - 1) = x ^ l * x ^ b := by
    have h1 : x ^ (1 : ℝ) * x ^ (b - 1) = x ^ b := by
      rw [← Real.rpow_add hx]
      congr 1
      ring
    calc
      x ^ (l + 1) * x ^ (b - 1) = x ^ l * (x ^ (1 : ℝ) * x ^ (b - 1)) := by
        rw [pow_succ, Real.rpow_one]
        ring
      _ = x ^ l * x ^ b := by rw [h1]
  rw [trialCoreDeriv]
  push_cast
  calc
    (↑l + 1) * x ^ l * polyExp (trialLaguerre l n b) (x ^ b) +
        x ^ (l + 1) * (polyExp (polyExpStep (trialLaguerre l n b)) (x ^ b) * (b * x ^ (b - 1)))
        = (↑l + 1) * x ^ l * polyExp (trialLaguerre l n b) (x ^ b) +
            b * (x ^ (l + 1) * x ^ (b - 1)) *
              polyExp (polyExpStep (trialLaguerre l n b)) (x ^ b) := by ring
    _ = (↑l + 1) * x ^ l * polyExp (trialLaguerre l n b) (x ^ b) +
            b * (x ^ l * x ^ b) * polyExp (polyExpStep (trialLaguerre l n b)) (x ^ b) := by
        rw [hxb]

/-- Explicit derivative of `trialCore l n b` on `(0, ∞)`. -/
theorem deriv_trialCore {l n : ℕ} {b x : ℝ} (hx : 0 < x) :
    deriv (trialCore l n b) x =
      ((l : ℝ) + 1) * x ^ l * Real.exp (-(x ^ b)) *
          (genLaguerre ℝ ((2 * (l : ℝ) + 1) / b) n).eval (2 * x ^ b) +
        b * (x ^ l * x ^ b) * Real.exp (-(x ^ b)) *
          (-(genLaguerre ℝ ((2 * (l : ℝ) + 1) / b) n) +
            C 2 * (genLaguerre ℝ ((2 * (l : ℝ) + 1) / b) n).derivative).eval (2 * x ^ b) := by
  rw [(hasDerivAt_trialCore hx).deriv, trialCoreDeriv, polyExp, polyExp, polyExpStep,
    trialLaguerre, laguerreParam]
  ring

/-- Continuity of `trialCore l n b` on `[0, ∞)` for `b > 0`. -/
theorem continuousOn_trialCore {l n : ℕ} {b : ℝ} (hb : 0 < b) :
    ContinuousOn (trialCore l n b) (Ici 0) := by
  have hcongr : trialCore l n b = fun y ↦ y ^ (l + 1) * polyExp (trialLaguerre l n b) (y ^ b) :=
    funext (trialCore_eq_polyExp l n b)
  rw [hcongr]
  have hrpow : ContinuousOn (fun y : ℝ ↦ y ^ b) (Ici 0) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr hb.le
  exact (continuous_pow (l + 1)).continuousOn.mul ((continuous_polyExp _).comp_continuousOn hrpow)

/-- Continuity of `deriv (trialCore l n b)` on `(0, ∞)` for `b > 0`. -/
theorem continuousOn_deriv_trialCore {l n : ℕ} {b : ℝ} (hb : 0 < b) :
    ContinuousOn (deriv (trialCore l n b)) (Ioi 0) := by
  refine ContinuousOn.congr
    ((continuousOn_trialCoreDeriv (l := l) (n := n) hb).mono Ioi_subset_Ici_self)
    fun x hx ↦ ?_
  exact (hasDerivAt_trialCore hx).deriv

private lemma hasDerivAt_deriv_trialCore {l n : ℕ} {b x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (trialCore l n b))
      ((l : ℝ) * ((l : ℝ) + 1) / x ^ 2 * trialCore l n b x +
        b * (2 * (l : ℝ) + b + 1) * x ^ ((l : ℝ) + b - 1) *
          polyExp (polyExpStep (trialLaguerre l n b)) (x ^ b) +
        b ^ 2 * x ^ ((l : ℝ) + 2 * b - 1) *
          polyExp (polyExpStep (polyExpStep (trialLaguerre l n b))) (x ^ b)) x := by
  have hev : deriv (trialCore l n b) =ᶠ[𝓝 x] trialCoreDeriv l n b := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact (hasDerivAt_trialCore hy).deriv
  have hrpow : HasDerivAt (fun y : ℝ ↦ y ^ b) (b * x ^ (b - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hd1 : HasDerivAt (fun y : ℝ ↦ ((l : ℝ) + 1) * y ^ l * polyExp (trialLaguerre l n b) (y ^ b))
      (((l : ℝ) + 1) * ((l : ℝ) * x ^ (l - 1)) * polyExp (trialLaguerre l n b) (x ^ b) +
        ((l : ℝ) + 1) * x ^ l *
          (polyExp (polyExpStep (trialLaguerre l n b)) (x ^ b) * (b * x ^ (b - 1)))) x := by
    have hpow : HasDerivAt (fun y : ℝ ↦ ((l : ℝ) + 1) * y ^ l)
        (((l : ℝ) + 1) * ((l : ℝ) * x ^ (l - 1))) x :=
      (hasDerivAt_pow l x).const_mul _
    have hcomp : HasDerivAt (fun y : ℝ ↦ polyExp (trialLaguerre l n b) (y ^ b))
        (polyExp (polyExpStep (trialLaguerre l n b)) (x ^ b) * (b * x ^ (b - 1))) x := by
      simpa only [Function.comp_def] using
        (hasDerivAt_polyExp (trialLaguerre l n b) (x ^ b)).comp x hrpow
    exact hpow.mul hcomp
  have hd2_base : HasDerivAt (fun y : ℝ ↦ y ^ ((l : ℝ) + b))
      (((l : ℝ) + b) * x ^ ((l : ℝ) + b - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hd2_pow : HasDerivAt (fun y : ℝ ↦ y ^ l * y ^ b)
      (((l : ℝ) + b) * x ^ ((l : ℝ) + b - 1)) x := by
    refine hd2_base.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    have hypos : 0 < y := hy
    rw [Real.rpow_add hypos, Real.rpow_natCast]
  have hd2 : HasDerivAt
      (fun y : ℝ ↦ b * (y ^ l * y ^ b) * polyExp (polyExpStep (trialLaguerre l n b)) (y ^ b))
      (b * (((l : ℝ) + b) * x ^ ((l : ℝ) + b - 1)) *
          polyExp (polyExpStep (trialLaguerre l n b)) (x ^ b) +
        b * (x ^ l * x ^ b) *
          (polyExp (polyExpStep (polyExpStep (trialLaguerre l n b))) (x ^ b) *
            (b * x ^ (b - 1)))) x := by
    have hcomp : HasDerivAt (fun y : ℝ ↦ polyExp (polyExpStep (trialLaguerre l n b)) (y ^ b))
        (polyExp (polyExpStep (polyExpStep (trialLaguerre l n b))) (x ^ b) *
          (b * x ^ (b - 1))) x := by
      simpa only [Function.comp_def] using
        (hasDerivAt_polyExp (polyExpStep (trialLaguerre l n b)) (x ^ b)).comp x hrpow
    exact (hd2_pow.const_mul b).mul hcomp
  refine (hd1.add hd2).congr_of_eventuallyEq hev |>.congr_deriv ?_
  have hcent : ((l : ℝ) + 1) * ((l : ℝ) * x ^ (l - 1)) =
      (l : ℝ) * ((l : ℝ) + 1) / x ^ 2 * x ^ (l + 1) := by
    rcases l with _ | k
    · simp
    · simp only [Nat.succ_sub_succ_eq_sub, tsub_zero, Nat.cast_add, Nat.cast_one]
      have hxne : x ≠ 0 := hx.ne'
      field_simp
      ring
  have hp1 : x ^ ((l : ℝ) + b - 1) = x ^ l * x ^ (b - 1) := by
    rw [← Real.rpow_natCast x l, ← Real.rpow_add hx]
    congr 1
    ring
  have hp2 : x ^ ((l : ℝ) + 2 * b - 1) = x ^ l * x ^ b * x ^ (b - 1) := by
    rw [← Real.rpow_natCast x l, ← Real.rpow_add hx, ← Real.rpow_add hx]
    congr 1
    ring
  rw [hp1, hp2, hcent, trialCore_eq_polyExp]
  ring

/-- Exact **centrifugal cancellation formula** for `coreKineticOp l (trialCore l n b)` on
`(0, ∞)`: the `l(l+1)/x²` centrifugal singularity cancels identically. -/
private lemma coreKineticOp_trialCore_eq {l n : ℕ} {b x : ℝ} (hx : 0 < x) :
    coreKineticOp l (trialCore l n b) x =
      -(b * (2 * (l : ℝ) + b + 1) * x ^ ((l : ℝ) + b - 1) *
          polyExp (polyExpStep (trialLaguerre l n b)) (x ^ b) +
        b ^ 2 * x ^ ((l : ℝ) + 2 * b - 1) *
          polyExp (polyExpStep (polyExpStep (trialLaguerre l n b))) (x ^ b)) := by
  rw [coreKineticOp_apply, (hasDerivAt_deriv_trialCore hx).deriv]
  ring

end TrialCoreDerivatives

/-! ### `L²((0, ∞))` membership, normalization, and positivity of core integrals -/

section CoreIntegrals

private lemma aesm_on_Ioi_of_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) :
    AEStronglyMeasurable f (volume.restrict (Ioi 0)) :=
  (hf.aestronglyMeasurable measurableSet_Ioi)

/-- `trialCore l n b` lies in `L²((0, ∞))` for all `l, n` and `b > 0`. -/
theorem memLp_trialCore (l n : ℕ) {b : ℝ} (hb : 0 < b) :
    MemLp (trialCore l n b) 2 (volume.restrict (Ioi 0)) := by
  have haesm : AEStronglyMeasurable (trialCore l n b) (volume.restrict (Ioi 0)) :=
    aesm_on_Ioi_of_continuousOn ((continuousOn_trialCore hb).mono Ioi_subset_Ici_self)
  rw [memLp_two_iff_integrable_sq haesm]
  have hsq : IntegrableOn
      (fun x : ℝ ↦ x ^ (2 * (l : ℝ) + 2) * Real.exp (-(2 * x ^ b)) *
        (trialLaguerre l n b ^ 2).eval (2 * x ^ b)) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_rpow_mul_poly_Ioi
      (by linarith [Nat.cast_nonneg (α := ℝ) l]) hb (by norm_num) _
  refine hsq.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  have hxpos : 0 < x := hx
  have hxpow : (x ^ (l + 1)) ^ 2 = x ^ (2 * (l : ℝ) + 2) := by
    rw [← Real.rpow_natCast x (l + 1), ← Real.rpow_natCast _ 2, ← Real.rpow_mul hxpos.le]
    congr 1
    push_cast
    ring
  have hexp2 : Real.exp (-(x ^ b)) ^ 2 = Real.exp (-(2 * x ^ b)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  dsimp only
  rw [trialCore_eq_polyExp, polyExp, mul_pow, mul_pow, hxpow, hexp2, eval_pow]
  ring

/-- `trialCore l n b ^ 2` is integrable on `(0, ∞)` for `b > 0`. -/
theorem integrableOn_trialCore_sq (l n : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun x : ℝ ↦ trialCore l n b x ^ 2) (Ioi 0) :=
  (memLp_two_iff_integrable_sq
    (aesm_on_Ioi_of_continuousOn ((continuousOn_trialCore hb).mono Ioi_subset_Ici_self))).mp
    (memLp_trialCore l n hb)

/-- There exists `x > 0` where `trialCore l n b x ≠ 0`. -/
theorem exists_trialCore_ne_zero (l n : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ x ∈ Ioi (0 : ℝ), trialCore l n b x ≠ 0 := by
  have hPne : trialLaguerre l n b ≠ 0 := genLaguerre_ne_zero ℝ (laguerreParam l b) n
  have hinf : ((fun x : ℝ ↦ 2 * x ^ b) '' Ioi 0).Infinite := by
    refine Set.Infinite.image ?_ (Ioi_infinite (0 : ℝ))
    intro x hx y hy hxy
    have hxb : x ^ b = y ^ b := by linarith
    exact (Real.strictMonoOn_rpow_Ici_of_exponent_pos hb).injOn (le_of_lt hx) (le_of_lt hy) hxb
  obtain ⟨u, ⟨x, hx, rfl⟩, hu⟩ := hinf.exists_notMem_finset (trialLaguerre l n b).roots.toFinset
  have heval : (trialLaguerre l n b).eval (2 * x ^ b) ≠ 0 := by
    intro h0
    exact hu (Multiset.mem_toFinset.mpr ((mem_roots hPne).mpr h0))
  refine ⟨x, hx, ?_⟩
  rw [trialCore_eq_polyExp, polyExp]
  have hx0 : x ^ (l + 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hx)
  exact mul_ne_zero hx0 (mul_ne_zero (Real.exp_pos _).ne' heval)

/-- Strict positivity `0 < ∫₀^∞ G_{l,n}(b, x)² dx` for all `l, n` and `b > 0`. -/
theorem coreL2NormSq_pos (l n : ℕ) {b : ℝ} (hb : 0 < b) : 0 < coreL2NormSq l n b := by
  rw [coreL2NormSq_def]
  obtain ⟨x, hx, hne⟩ := exists_trialCore_ne_zero l n hb
  exact integral_Ioi_pos_of_continuousOn_nonneg
    (((continuousOn_trialCore hb).mono Ioi_subset_Ici_self).pow 2)
    (integrableOn_trialCore_sq l n hb)
    (fun y _ ↦ sq_nonneg _) ⟨x, hx, sq_pos_of_ne_zero hne⟩

/-- Strict positivity `0 < trialNormConst l n b` for all `l, n` and `b > 0`. -/
theorem trialNormConst_pos (l n : ℕ) {b : ℝ} (hb : 0 < b) : 0 < trialNormConst l n b := by
  rw [trialNormConst_def]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (coreL2NormSq_pos l n hb))

/-- `trialWave l n a b` lies in `L²((0, ∞))` for `0 < a`, `0 < b`. -/
theorem memLp_trialWave (l n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    MemLp (trialWave l n a b) 2 (volume.restrict (Ioi 0)) := by
  have hcomp : MemLp (fun r : ℝ ↦ trialCore l n b (a * r)) 2 (volume.restrict (Ioi 0)) := by
    have haesm : AEStronglyMeasurable (fun r : ℝ ↦ trialCore l n b (a * r))
        (volume.restrict (Ioi 0)) := by
      refine aesm_on_Ioi_of_continuousOn ?_
      refine ((continuousOn_trialCore hb).mono Ioi_subset_Ici_self).comp
        (continuousOn_const.mul continuousOn_id) fun r (hr : r ∈ Ioi (0 : ℝ)) ↦ ?_
      exact mul_pos ha hr
    rw [memLp_two_iff_integrable_sq haesm]
    have hmul := (integrableOn_Ioi_comp_mul_left_iff
      (fun x : ℝ ↦ trialCore l n b x ^ 2) 0 ha).mpr
    rw [mul_zero] at hmul
    exact hmul (integrableOn_trialCore_sq l n hb)
  have hsmul := hcomp.const_smul (trialNormConst l n b * √a)
  refine hsmul.ae_eq (Eventually.of_forall fun r ↦ ?_)
  rw [trialWave_def, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- Canonical `L²((0, ∞))` representative of `trialWave l n a b`. -/
def trialWaveL2 (l n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ))) :=
  (memLp_trialWave l n ha hb).toLp (trialWave l n a b)

theorem coeFn_trialWaveL2 (l n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (trialWaveL2 l n ha hb : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)] trialWave l n a b :=
  MemLp.coeFn_toLp _

/-- Unit `L²` integral normalization `∫₀^∞ ψ_{l,n}(a, b, r)² dr = 1` (Equation (3)). -/
theorem integral_sq_trialWave_eq_one (l n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ r in Ioi (0 : ℝ), trialWave l n a b r ^ 2 = 1 := by
  have hcongr : (fun r : ℝ ↦ trialWave l n a b r ^ 2) =
      fun r : ℝ ↦ (trialNormConst l n b ^ 2 * a) * trialCore l n b (a * r) ^ 2 := by
    funext r
    rw [trialWave_def, mul_pow, mul_pow, Real.sq_sqrt ha.le]
  rw [hcongr, integral_const_mul,
    integral_comp_mul_left_Ioi (fun x : ℝ ↦ trialCore l n b x ^ 2) 0 ha, mul_zero,
    smul_eq_mul, ← coreL2NormSq_def]
  have hpos := coreL2NormSq_pos l n hb
  rw [trialNormConst_def, inv_pow, Real.sq_sqrt hpos.le]
  field_simp [ha.ne', hpos.ne']

/-- Unit Hilbert-space norm `‖trialWaveL2 l n ha hb‖ = 1` in `L²((0, ∞))`. -/
theorem norm_trialWaveL2_eq_one (l n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ‖trialWaveL2 l n ha hb‖ = 1 := by
  have hsq : ‖trialWaveL2 l n ha hb‖ ^ 2 = 1 := by
    rw [trialWaveL2, MemLp.norm_toLp_sq]
    simpa [Real.norm_eq_abs, sq_abs] using integral_sq_trialWave_eq_one l n ha hb
  have hnn : 0 ≤ ‖trialWaveL2 l n ha hb‖ := norm_nonneg _
  nlinarith

/-- Integrability of `G_{l,n}(b, x) * (-G'' + l(l+1)/x² G)` on `(0, ∞)` for `b > 0`. -/
theorem integrableOn_coreKinetic (l n : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun x : ℝ ↦ trialCore l n b x * coreKineticOp l (trialCore l n b) x) (Ioi 0) := by
  have h1 : IntegrableOn
      (fun x : ℝ ↦ -(b * (2 * (l : ℝ) + b + 1)) *
        (x ^ (2 * (l : ℝ) + b) * Real.exp (-(2 * x ^ b)) *
          (trialLaguerre l n b * polyExpStep (trialLaguerre l n b)).eval (2 * x ^ b)))
      (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_rpow_mul_poly_Ioi
      (by linarith [Nat.cast_nonneg (α := ℝ) l]) hb (by norm_num) _).const_mul _
  have h2 : IntegrableOn
      (fun x : ℝ ↦ -(b ^ 2) *
        (x ^ (2 * (l : ℝ) + 2 * b) * Real.exp (-(2 * x ^ b)) *
          (trialLaguerre l n b * polyExpStep (polyExpStep (trialLaguerre l n b))).eval
            (2 * x ^ b)))
      (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_rpow_mul_poly_Ioi
      (by linarith [Nat.cast_nonneg (α := ℝ) l]) hb (by norm_num) _).const_mul _
  refine (h1.add h2).congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  have hxpos : 0 < x := hx
  have hp1 : (x ^ (l + 1) : ℝ) * x ^ ((l : ℝ) + b - 1) = x ^ (2 * (l : ℝ) + b) := by
    rw [← Real.rpow_natCast x (l + 1), ← Real.rpow_add hxpos]
    congr 1
    push_cast
    ring
  have hp2 : (x ^ (l + 1) : ℝ) * x ^ ((l : ℝ) + 2 * b - 1) = x ^ (2 * (l : ℝ) + 2 * b) := by
    rw [← Real.rpow_natCast x (l + 1), ← Real.rpow_add hxpos]
    congr 1
    push_cast
    ring
  have hexp2 : Real.exp (-(x ^ b)) * Real.exp (-(x ^ b)) = Real.exp (-(2 * x ^ b)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [Pi.add_apply]
  rw [coreKineticOp_trialCore_eq hxpos, trialCore_eq_polyExp]
  simp only [polyExp, eval_mul]
  rw [← hp1, ← hp2, ← hexp2]
  ring

/-- Integrability of `(G')²` on `(0, ∞)` for `b > 0`. -/
theorem integrableOn_deriv_trialCore_sq (l n : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun x : ℝ ↦ deriv (trialCore l n b) x ^ 2) (Ioi 0) := by
  have h1 : IntegrableOn
      (fun x : ℝ ↦ ((l : ℝ) + 1) ^ 2 *
        (x ^ (2 * (l : ℝ)) * Real.exp (-(2 * x ^ b)) *
          (trialLaguerre l n b ^ 2).eval (2 * x ^ b))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_rpow_mul_poly_Ioi
      (by linarith [Nat.cast_nonneg (α := ℝ) l]) hb (by norm_num) _).const_mul _
  have h2 : IntegrableOn
      (fun x : ℝ ↦ (2 * ((l : ℝ) + 1) * b) *
        (x ^ (2 * (l : ℝ) + b) * Real.exp (-(2 * x ^ b)) *
          (trialLaguerre l n b * polyExpStep (trialLaguerre l n b)).eval (2 * x ^ b))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_rpow_mul_poly_Ioi
      (by linarith [Nat.cast_nonneg (α := ℝ) l]) hb (by norm_num) _).const_mul _
  have h3 : IntegrableOn
      (fun x : ℝ ↦ b ^ 2 *
        (x ^ (2 * (l : ℝ) + 2 * b) * Real.exp (-(2 * x ^ b)) *
          (polyExpStep (trialLaguerre l n b) ^ 2).eval (2 * x ^ b))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_rpow_mul_poly_Ioi
      (by linarith [Nat.cast_nonneg (α := ℝ) l]) hb (by norm_num) _).const_mul _
  refine ((h1.add h2).add h3).congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  have hxpos : 0 < x := hx
  have hp0 : (x ^ l : ℝ) ^ 2 = x ^ (2 * (l : ℝ)) := by
    rw [← Real.rpow_natCast x l, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hxpos.le]
    congr 1
    ring
  have hp1 : (x ^ l : ℝ) * (x ^ l * x ^ b) = x ^ (2 * (l : ℝ) + b) := by
    rw [← Real.rpow_natCast x l, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
    congr 1
    ring
  have hp2 : (x ^ l * x ^ b) ^ 2 = x ^ (2 * (l : ℝ) + 2 * b) := by
    have hxb : (x ^ b) ^ 2 = x ^ (2 * b) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hxpos.le]
      congr 1
      ring
    rw [mul_pow, hp0, hxb, ← Real.rpow_add hxpos]
  have hexp2 : Real.exp (-(x ^ b)) * Real.exp (-(x ^ b)) = Real.exp (-(2 * x ^ b)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [Pi.add_apply]
  rw [(hasDerivAt_trialCore hxpos).deriv, trialCoreDeriv]
  simp only [polyExp, eval_pow, eval_mul]
  rw [← hp0, ← hp1, ← hp2, ← hexp2]
  ring

/-- Integrability of `G_{l,n}(b, x)² * x⁻¹` on `(0, ∞)` for `b > 0`. -/
theorem integrableOn_coreInvMoment (l n : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun x : ℝ ↦ trialCore l n b x ^ 2 * x⁻¹) (Ioi 0) := by
  have h : IntegrableOn
      (fun x : ℝ ↦ x ^ (2 * (l : ℝ) + 1) * Real.exp (-(2 * x ^ b)) *
        (trialLaguerre l n b ^ 2).eval (2 * x ^ b)) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_rpow_mul_poly_Ioi
      (by linarith [Nat.cast_nonneg (α := ℝ) l]) hb (by norm_num) _
  refine h.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  have hxpos : 0 < x := hx
  have hp : (x ^ (l + 1) : ℝ) ^ 2 * x⁻¹ = x ^ (2 * (l : ℝ) + 1) := by
    rw [← Real.rpow_natCast x (l + 1), ← Real.rpow_natCast _ 2, ← Real.rpow_mul hxpos.le,
      ← Real.rpow_neg_one x, ← Real.rpow_add hxpos]
    congr 1
    push_cast
    ring
  have hexp2 : Real.exp (-(x ^ b)) ^ 2 = Real.exp (-(2 * x ^ b)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  dsimp only
  rw [trialCore_eq_polyExp, polyExp, mul_pow, mul_pow, eval_pow, hexp2]
  rw [← hp]
  ring

/-- Integrability of `G_{l,n}(b, x)² * x` on `(0, ∞)` for `b > 0`. -/
theorem integrableOn_coreLinMoment (l n : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun x : ℝ ↦ trialCore l n b x ^ 2 * x) (Ioi 0) := by
  have h : IntegrableOn
      (fun x : ℝ ↦ x ^ (2 * (l : ℝ) + 3) * Real.exp (-(2 * x ^ b)) *
        (trialLaguerre l n b ^ 2).eval (2 * x ^ b)) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_rpow_mul_poly_Ioi
      (by linarith [Nat.cast_nonneg (α := ℝ) l]) hb (by norm_num) _
  refine h.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  have hxpos : 0 < x := hx
  have hp : (x ^ (l + 1) : ℝ) ^ 2 * x = x ^ (2 * (l : ℝ) + 3) := by
    have hsq : (x ^ (l + 1) : ℝ) ^ 2 = x ^ (2 * (l : ℝ) + 2) := by
      rw [← Real.rpow_natCast x (l + 1), ← Real.rpow_natCast _ 2, ← Real.rpow_mul hxpos.le]
      congr 1
      push_cast
      ring
    rw [hsq, ← Real.rpow_add_one hxpos.ne']
    congr 1
    ring
  have hexp2 : Real.exp (-(x ^ b)) ^ 2 = Real.exp (-(2 * x ^ b)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  dsimp only
  rw [trialCore_eq_polyExp, polyExp, mul_pow, mul_pow, eval_pow, hexp2, ← hp]
  ring

/-- Integrability of the centrifugal term `l (l + 1) / x² * G_{l,n}(b, x)²` on `(0, ∞)`. -/
theorem integrableOn_centrifugal_trialCore_sq (l n : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun x : ℝ ↦ (l : ℝ) * ((l : ℝ) + 1) / x ^ 2 * trialCore l n b x ^ 2)
      (Ioi 0) := by
  have h : IntegrableOn
      (fun x : ℝ ↦ ((l : ℝ) * ((l : ℝ) + 1)) *
        (x ^ (2 * (l : ℝ)) * Real.exp (-(2 * x ^ b)) *
          (trialLaguerre l n b ^ 2).eval (2 * x ^ b))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_rpow_mul_poly_Ioi
      (by linarith [Nat.cast_nonneg (α := ℝ) l]) hb (by norm_num) _).const_mul _
  refine h.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  have hxpos : 0 < x := hx
  have hxne : x ≠ 0 := hxpos.ne'
  have hp : (x ^ (l + 1) : ℝ) ^ 2 / x ^ 2 = x ^ (2 * (l : ℝ)) := by
    rw [pow_succ x l, mul_pow, mul_div_cancel_right₀ _ (pow_ne_zero 2 hxne),
      ← Real.rpow_natCast x l, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hxpos.le]
    congr 1
    ring
  have hexp2 : Real.exp (-(x ^ b)) ^ 2 = Real.exp (-(2 * x ^ b)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  dsimp only
  rw [trialCore_eq_polyExp, polyExp, mul_pow, mul_pow, eval_pow, hexp2, ← hp]
  ring

/-- Integration-by-parts identity for `coreKineticInt`:
`∫₀^∞ G (-G'' + l(l+1)/x² G) dx = ∫₀^∞ ((G')² + l(l+1)/x² G²) dx`. -/
theorem coreKineticInt_eq_integral_deriv_sq (l n : ℕ) {b : ℝ} (hb : 0 < b) :
    coreKineticInt l n b =
      ∫ x in Ioi (0 : ℝ),
        (deriv (trialCore l n b) x ^ 2 +
          (l : ℝ) * ((l : ℝ) + 1) / x ^ 2 * trialCore l n b x ^ 2) := by
  let F : ℝ → ℝ := fun x ↦ trialCore l n b x * trialCoreDeriv l n b x
  have hcont : ContinuousWithinAt F (Ici 0) 0 :=
    ((continuousOn_trialCore hb).mul (continuousOn_trialCoreDeriv hb)).continuousWithinAt
      (mem_Ici.mpr le_rfl)
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt F
      (deriv (trialCore l n b) x ^ 2 +
        trialCore l n b x * deriv (deriv (trialCore l n b)) x) x := by
    intro x hx
    have h1 := hasDerivAt_trialCore (l := l) (n := n) (b := b) hx
    have h2 : HasDerivAt (trialCoreDeriv l n b) (deriv (deriv (trialCore l n b)) x) x := by
      have hev : trialCoreDeriv l n b =ᶠ[𝓝 x] deriv (trialCore l n b) := by
        filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
        exact (hasDerivAt_trialCore hy).deriv.symm
      have hdd : HasDerivAt (deriv (trialCore l n b)) _ x := hasDerivAt_deriv_trialCore hx
      exact (hdd.congr_of_eventuallyEq hev).congr_deriv hdd.deriv.symm
    refine (h1.mul h2).congr_deriv ?_
    rw [h1.deriv]
    ring
  have hint_prod : IntegrableOn
      (fun x : ℝ ↦ trialCore l n b x * deriv (deriv (trialCore l n b)) x) (Ioi 0) := by
    have hdiff := (integrableOn_centrifugal_trialCore_sq l n hb).sub
      (integrableOn_coreKinetic l n hb)
    refine hdiff.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    simp only [Pi.sub_apply]
    rw [coreKineticOp_apply]
    ring
  have hint : IntegrableOn
      (fun x : ℝ ↦ deriv (trialCore l n b) x ^ 2 +
        trialCore l n b x * deriv (deriv (trialCore l n b)) x) (Ioi 0) :=
    (integrableOn_deriv_trialCore_sq l n hb).add hint_prod
  have htend : Tendsto F atTop (𝓝 0) := by
    have ht0 : Tendsto (trialCore l n b) atTop (𝓝 0) := by
      refine (tendsto_rpow_mul_exp_neg_rpow_mul_poly_atTop ((l : ℝ) + 1) hb one_pos
        (trialLaguerre l n b)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [trialCore_eq_polyExp, polyExp, Real.rpow_add hx, Real.rpow_natCast, Real.rpow_one,
        one_mul]
      ring
    have ht1 : Tendsto (trialCoreDeriv l n b) atTop (𝓝 0) := by
      have hsum : Tendsto (fun x : ℝ ↦
          ((l : ℝ) + 1) * (x ^ (l : ℝ) * Real.exp (-(1 * x ^ b)) *
            (trialLaguerre l n b).eval (2 * x ^ b)) +
          b * (x ^ ((l : ℝ) + b) * Real.exp (-(1 * x ^ b)) *
            (polyExpStep (trialLaguerre l n b)).eval (2 * x ^ b))) atTop (𝓝 0) := by
        simpa only [mul_zero, add_zero] using
          ((tendsto_rpow_mul_exp_neg_rpow_mul_poly_atTop (l : ℝ) hb one_pos
            (trialLaguerre l n b)).const_mul _).add
            ((tendsto_rpow_mul_exp_neg_rpow_mul_poly_atTop ((l : ℝ) + b) hb one_pos
              (polyExpStep (trialLaguerre l n b))).const_mul _)
      refine hsum.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [trialCoreDeriv, polyExp, polyExp, Real.rpow_add hx, Real.rpow_natCast, one_mul]
      ring
    simpa [F] using ht0.mul ht1
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htend
  have hF0 : F 0 = 0 := by
    simp [F, trialCore_eq_polyExp, zero_pow (Nat.succ_ne_zero l)]
  rw [hF0, sub_zero, integral_add (integrableOn_deriv_trialCore_sq l n hb) hint_prod] at hftc
  rw [coreKineticInt_def]
  have hcongr : (fun x : ℝ ↦ trialCore l n b x * coreKineticOp l (trialCore l n b) x) =
      fun x : ℝ ↦ -(trialCore l n b x * deriv (deriv (trialCore l n b)) x) +
        (l : ℝ) * ((l : ℝ) + 1) / x ^ 2 * trialCore l n b x ^ 2 := by
    funext x
    rw [coreKineticOp_apply]
    ring
  have hint_neg : IntegrableOn
      (fun x : ℝ ↦ -(trialCore l n b x * deriv (deriv (trialCore l n b)) x)) (Ioi 0) :=
    hint_prod.neg
  have hneg : ∫ x in Ioi (0 : ℝ), -(trialCore l n b x * deriv (deriv (trialCore l n b)) x) =
      -∫ x in Ioi (0 : ℝ), trialCore l n b x * deriv (deriv (trialCore l n b)) x :=
    integral_neg _
  rw [hcongr, integral_add hint_neg (integrableOn_centrifugal_trialCore_sq l n hb), hneg,
    integral_add (integrableOn_deriv_trialCore_sq l n hb)
      (integrableOn_centrifugal_trialCore_sq l n hb)]
  linarith

/-- Strict positivity `0 < ∫₀^∞ (G')² dx` for all `l, n` and `b > 0`. -/
theorem integral_deriv_trialCore_sq_pos (l n : ℕ) {b : ℝ} (hb : 0 < b) :
    0 < ∫ x in Ioi (0 : ℝ), deriv (trialCore l n b) x ^ 2 := by
  have hpos_ex : ∃ x ∈ Ioi (0 : ℝ), 0 < deriv (trialCore l n b) x ^ 2 := by
    by_contra hnone
    push Not at hnone
    have hderiv0 : ∀ x ∈ Ioi (0 : ℝ), deriv (trialCore l n b) x = 0 := fun x hx ↦
      sq_eq_zero_iff.mp (le_antisymm (hnone x hx) (sq_nonneg _))
    have hconst : ∀ x ∈ Ioi (0 : ℝ), ∀ y ∈ Ioi (0 : ℝ),
        trialCore l n b x = trialCore l n b y := fun x hx y hy ↦
      isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
        (fun z hz ↦ (hasDerivAt_trialCore hz).differentiableAt.differentiableWithinAt)
        hderiv0 hx hy
    obtain ⟨x₀, hx₀, hne⟩ := exists_trialCore_ne_zero l n hb
    have hlim : Tendsto (trialCore l n b) atTop (𝓝 0) := by
      refine (tendsto_rpow_mul_exp_neg_rpow_mul_poly_atTop ((l : ℝ) + 1) hb one_pos
        (trialLaguerre l n b)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [trialCore_eq_polyExp, polyExp, Real.rpow_add hx, Real.rpow_natCast, Real.rpow_one,
        one_mul]
      ring
    have hlim_c : Tendsto (trialCore l n b) atTop (𝓝 (trialCore l n b x₀)) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
        exact hconst x₀ hx₀ y hy)
    exact hne (tendsto_nhds_unique hlim_c hlim)
  exact integral_Ioi_pos_of_continuousOn_nonneg ((continuousOn_deriv_trialCore hb).pow 2)
    (integrableOn_deriv_trialCore_sq l n hb) (fun _ _ ↦ sq_nonneg _) hpos_ex

/-- Strict positivity `0 < coreKineticInt l n b` for all `l, n` and `b > 0`. -/
theorem coreKineticInt_pos (l n : ℕ) {b : ℝ} (hb : 0 < b) : 0 < coreKineticInt l n b := by
  rw [coreKineticInt_eq_integral_deriv_sq l n hb,
    integral_add (integrableOn_deriv_trialCore_sq l n hb)
      (integrableOn_centrifugal_trialCore_sq l n hb)]
  have h1 := integral_deriv_trialCore_sq_pos l n hb
  have h2 : 0 ≤ ∫ x in Ioi (0 : ℝ),
      (l : ℝ) * ((l : ℝ) + 1) / x ^ 2 * trialCore l n b x ^ 2 :=
    setIntegral_nonneg measurableSet_Ioi fun x hx ↦ by
      have hxpos : 0 < x := hx
      positivity
  linarith

/-- Strict positivity `0 < coreInvMoment l n b` for all `l, n` and `b > 0`. -/
theorem coreInvMoment_pos (l n : ℕ) {b : ℝ} (hb : 0 < b) : 0 < coreInvMoment l n b := by
  rw [coreInvMoment_def]
  obtain ⟨x, hx, hne⟩ := exists_trialCore_ne_zero l n hb
  have hcont : ContinuousOn (fun y : ℝ ↦ trialCore l n b y ^ 2 * y⁻¹) (Ioi 0) :=
    (((continuousOn_trialCore hb).mono Ioi_subset_Ici_self).pow 2).mul
      (continuousOn_id.inv₀ fun y hy ↦ ne_of_gt hy)
  exact integral_Ioi_pos_of_continuousOn_nonneg hcont (integrableOn_coreInvMoment l n hb)
    (fun y hy ↦ mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (le_of_lt hy)))
    ⟨x, hx, mul_pos (sq_pos_of_ne_zero hne) (inv_pos.mpr hx)⟩

/-- Strict positivity `0 < coreLinMoment l n b` for all `l, n` and `b > 0`. -/
theorem coreLinMoment_pos (l n : ℕ) {b : ℝ} (hb : 0 < b) : 0 < coreLinMoment l n b := by
  rw [coreLinMoment_def]
  obtain ⟨x, hx, hne⟩ := exists_trialCore_ne_zero l n hb
  have hcont : ContinuousOn (fun y : ℝ ↦ trialCore l n b y ^ 2 * y) (Ioi 0) :=
    (((continuousOn_trialCore hb).mono Ioi_subset_Ici_self).pow 2).mul continuousOn_id
  exact integral_Ioi_pos_of_continuousOn_nonneg hcont (integrableOn_coreLinMoment l n hb)
    (fun y hy ↦ mul_nonneg (sq_nonneg _) (le_of_lt hy))
    ⟨x, hx, mul_pos (sq_pos_of_ne_zero hne) hx⟩

/-- Strict positivity `0 < u2 l n b` for all `l, n` and `b > 0`. -/
theorem u2_pos (l n : ℕ) {b : ℝ} (hb : 0 < b) : 0 < u2 l n b := by
  rw [u2_def]
  exact div_pos (coreInvMoment_pos l n hb) (mul_pos two_pos (coreKineticInt_pos l n hb))

/-- Strict positivity `0 < u3 l n b` for all `l, n` and `b > 0`. -/
theorem u3_pos (l n : ℕ) {b : ℝ} (hb : 0 < b) : 0 < u3 l n b := by
  rw [u3_def]
  exact div_pos (coreLinMoment_pos l n hb) (mul_pos two_pos (coreKineticInt_pos l n hb))

end CoreIntegrals

/-! ### Scaling identities for `trialWave` and `L²` regularity of `H ψ` -/

section ScalingAndRegularity

private lemma hasDerivAt_trialWave {l n : ℕ} {a b r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    HasDerivAt (trialWave l n a b)
      (trialNormConst l n b * √a * a * trialCoreDeriv l n b (a * r)) r := by
  have hcongr : trialWave l n a b = fun y ↦ trialNormConst l n b * √a * trialCore l n b (a * y) :=
    funext (trialWave_def l n a b)
  rw [hcongr]
  have har : 0 < a * r := mul_pos ha hr
  have hlin : HasDerivAt (fun y : ℝ ↦ a * y) a r := by
    simpa using (hasDerivAt_id r).const_mul a
  refine (((hasDerivAt_trialCore har).comp r hlin).const_mul _).congr_deriv ?_
  ring

/-- Derivative scaling of `trialWave` on `(0, ∞)`. -/
theorem deriv_trialWave {l n : ℕ} {a b r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    deriv (trialWave l n a b) r =
      trialNormConst l n b * √a * a * deriv (trialCore l n b) (a * r) := by
  rw [(hasDerivAt_trialWave ha hr).deriv, (hasDerivAt_trialCore (mul_pos ha hr)).deriv]

/-- Second-derivative scaling of `trialWave` on `(0, ∞)`. -/
theorem deriv_deriv_trialWave {l n : ℕ} {a b r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    deriv (deriv (trialWave l n a b)) r =
      trialNormConst l n b * √a * a ^ 2 * deriv (deriv (trialCore l n b)) (a * r) := by
  have hev : deriv (trialWave l n a b) =ᶠ[𝓝 r]
      fun y ↦ trialNormConst l n b * √a * a * deriv (trialCore l n b) (a * y) := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with y hy
    exact deriv_trialWave ha hy
  have har : 0 < a * r := mul_pos ha hr
  have hlin : HasDerivAt (fun y : ℝ ↦ a * y) a r := by
    simpa using (hasDerivAt_id r).const_mul a
  have hdd : HasDerivAt (deriv (trialCore l n b)) _ (a * r) :=
    hasDerivAt_deriv_trialCore (l := l) (n := n) (b := b) har
  have h2 : HasDerivAt (fun y ↦ trialNormConst l n b * √a * a * deriv (trialCore l n b) (a * y))
      (trialNormConst l n b * √a * a * (deriv (deriv (trialCore l n b)) (a * r) * a)) r :=
    ((hdd.congr_deriv hdd.deriv.symm).comp r hlin).const_mul _
  rw [(h2.congr_of_eventuallyEq hev).deriv]
  ring

/-- Scaling of `coreKineticOp l (trialWave l n a b)` under `r ↦ a * r`. -/
theorem coreKineticOp_trialWave {l n : ℕ} {a b r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    coreKineticOp l (trialWave l n a b) r =
      trialNormConst l n b * √a * a ^ 2 * coreKineticOp l (trialCore l n b) (a * r) := by
  rw [coreKineticOp_apply, coreKineticOp_apply, deriv_deriv_trialWave ha hr, trialWave_def]
  have hane : a ≠ 0 := ha.ne'
  field_simp

/-- Scaling of the kinetic-plus-centrifugal expectation of `trialWave`:
`∫₀^∞ ψ (-ψ'' + l(l+1)/r² ψ) dr = a² * N² * coreKineticInt`. -/
theorem integral_trialWave_kinetic (l n : ℕ) {a b : ℝ} (ha : 0 < a) :
    ∫ r in Ioi (0 : ℝ), trialWave l n a b r * coreKineticOp l (trialWave l n a b) r =
      a ^ 2 * trialNormConst l n b ^ 2 * coreKineticInt l n b := by
  have hsq : √a * √a = a := Real.mul_self_sqrt ha.le
  have hcongr : Set.EqOn
      (fun r : ℝ ↦ trialWave l n a b r * coreKineticOp l (trialWave l n a b) r)
      (fun r : ℝ ↦ (trialNormConst l n b ^ 2 * a * a ^ 2) *
        (trialCore l n b (a * r) * coreKineticOp l (trialCore l n b) (a * r))) (Ioi 0) := by
    intro r hr
    dsimp only
    rw [trialWave_def, coreKineticOp_trialWave ha hr]
    linear_combination
      (trialNormConst l n b ^ 2 * a ^ 2 * trialCore l n b (a * r) *
        coreKineticOp l (trialCore l n b) (a * r)) * hsq
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_comp_mul_left_Ioi
      (fun x : ℝ ↦ trialCore l n b x * coreKineticOp l (trialCore l n b) x) 0 ha,
    mul_zero, smul_eq_mul, ← coreKineticInt_def]
  have hane : a ≠ 0 := ha.ne'
  field_simp

/-- Scaling of the inverse-radius expectation of `trialWave`:
`∫₀^∞ ψ² r⁻¹ dr = a * N² * coreInvMoment`. -/
theorem integral_trialWave_invRadius (l n : ℕ) {a b : ℝ} (ha : 0 < a) :
    ∫ r in Ioi (0 : ℝ), trialWave l n a b r ^ 2 * r⁻¹ =
      a * trialNormConst l n b ^ 2 * coreInvMoment l n b := by
  have hcongr : Set.EqOn
      (fun r : ℝ ↦ trialWave l n a b r ^ 2 * r⁻¹)
      (fun r : ℝ ↦ (trialNormConst l n b ^ 2 * a * a) *
        (trialCore l n b (a * r) ^ 2 * (a * r)⁻¹)) (Ioi 0) := by
    intro r hr
    have hane : a ≠ 0 := ha.ne'
    have hrne : r ≠ 0 := ne_of_gt hr
    dsimp only
    rw [trialWave_def, mul_pow, mul_pow, Real.sq_sqrt ha.le]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_comp_mul_left_Ioi (fun x : ℝ ↦ trialCore l n b x ^ 2 * x⁻¹) 0 ha,
    mul_zero, smul_eq_mul, ← coreInvMoment_def]
  have hane : a ≠ 0 := ha.ne'
  field_simp

/-- Scaling of the linear-radius expectation of `trialWave`:
`∫₀^∞ ψ² r dr = a⁻¹ * N² * coreLinMoment`. -/
theorem integral_trialWave_linRadius (l n : ℕ) {a b : ℝ} (ha : 0 < a) :
    ∫ r in Ioi (0 : ℝ), trialWave l n a b r ^ 2 * r =
      a⁻¹ * trialNormConst l n b ^ 2 * coreLinMoment l n b := by
  have hcongr : Set.EqOn
      (fun r : ℝ ↦ trialWave l n a b r ^ 2 * r)
      (fun r : ℝ ↦ (trialNormConst l n b ^ 2) *
        (trialCore l n b (a * r) ^ 2 * (a * r))) (Ioi 0) := by
    intro r _
    dsimp only
    rw [trialWave_def, mul_pow, mul_pow, Real.sq_sqrt ha.le]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_comp_mul_left_Ioi (fun x : ℝ ↦ trialCore l n b x ^ 2 * x) 0 ha,
    mul_zero, smul_eq_mul, ← coreLinMoment_def]
  ring

/-- Integrability of `(dψ/dr)²` on `(0, ∞)` for `a > 0`, `b > 0`. -/
theorem integrableOn_deriv_trialWave_sq (l n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun r : ℝ ↦ deriv (trialWave l n a b) r ^ 2) (Ioi 0) := by
  have hmul := (integrableOn_Ioi_comp_mul_left_iff
    (fun x : ℝ ↦ deriv (trialCore l n b) x ^ 2) 0 ha).mpr
  rw [mul_zero] at hmul
  refine IntegrableOn.congr_fun
    ((hmul (integrableOn_deriv_trialCore_sq l n hb)).const_mul
      (trialNormConst l n b ^ 2 * a * a ^ 2))
    (fun r hr ↦ ?_) measurableSet_Ioi
  rw [deriv_trialWave ha hr, mul_pow, mul_pow, mul_pow, Real.sq_sqrt ha.le]

/-- Scaling of the squared-derivative expectation `∫₀^∞ (dψ/dr)² dr = a² * N² * ∫₀^∞ (G')² dx`. -/
theorem integral_deriv_trialWave_sq (l n : ℕ) {a b : ℝ} (ha : 0 < a) :
    ∫ r in Ioi (0 : ℝ), deriv (trialWave l n a b) r ^ 2 =
      a ^ 2 * trialNormConst l n b ^ 2 * ∫ x in Ioi (0 : ℝ), deriv (trialCore l n b) x ^ 2 := by
  have hcongr : Set.EqOn
      (fun r : ℝ ↦ deriv (trialWave l n a b) r ^ 2)
      (fun r : ℝ ↦ (trialNormConst l n b ^ 2 * a * a ^ 2) * deriv (trialCore l n b) (a * r) ^ 2)
      (Ioi 0) := by
    intro r hr
    dsimp only
    rw [deriv_trialWave ha hr, mul_pow, mul_pow, mul_pow, Real.sq_sqrt ha.le]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_comp_mul_left_Ioi (fun x : ℝ ↦ deriv (trialCore l n b) x ^ 2) 0 ha,
    mul_zero, smul_eq_mul]
  have hane : a ≠ 0 := ha.ne'
  field_simp

/-- Integrability of `trialWave * coreKineticOp (trialWave)` on `(0, ∞)`. -/
theorem integrableOn_trialWave_kinetic (l n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun r : ℝ ↦ trialWave l n a b r * coreKineticOp l (trialWave l n a b) r)
      (Ioi 0) := by
  have hsq : √a * √a = a := Real.mul_self_sqrt ha.le
  have hmul := (integrableOn_Ioi_comp_mul_left_iff
    (fun x : ℝ ↦ trialCore l n b x * coreKineticOp l (trialCore l n b) x) 0 ha).mpr
  rw [mul_zero] at hmul
  refine IntegrableOn.congr_fun
    ((hmul (integrableOn_coreKinetic l n hb)).const_mul (trialNormConst l n b ^ 2 * a * a ^ 2))
    (fun r hr ↦ ?_) measurableSet_Ioi
  rw [trialWave_def, coreKineticOp_trialWave ha hr]
  linear_combination
    -(trialNormConst l n b ^ 2 * a ^ 2 * trialCore l n b (a * r) *
      coreKineticOp l (trialCore l n b) (a * r)) * hsq

/-- Integrability of `trialWave² * r⁻¹` on `(0, ∞)`. -/
theorem integrableOn_trialWave_invRadius (l n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun r : ℝ ↦ trialWave l n a b r ^ 2 * r⁻¹) (Ioi 0) := by
  have hmul := (integrableOn_Ioi_comp_mul_left_iff
    (fun x : ℝ ↦ trialCore l n b x ^ 2 * x⁻¹) 0 ha).mpr
  rw [mul_zero] at hmul
  refine IntegrableOn.congr_fun
    ((hmul (integrableOn_coreInvMoment l n hb)).const_mul (trialNormConst l n b ^ 2 * a * a))
    (fun r hr ↦ ?_) measurableSet_Ioi
  have hane : a ≠ 0 := ha.ne'
  have hrne : r ≠ 0 := ne_of_gt hr
  rw [trialWave_def, mul_pow, mul_pow, Real.sq_sqrt ha.le]
  field_simp

/-- Integrability of `trialWave² * r` on `(0, ∞)`. -/
theorem integrableOn_trialWave_linRadius (l n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun r : ℝ ↦ trialWave l n a b r ^ 2 * r) (Ioi 0) := by
  have hmul := (integrableOn_Ioi_comp_mul_left_iff
    (fun x : ℝ ↦ trialCore l n b x ^ 2 * x) 0 ha).mpr
  rw [mul_zero] at hmul
  refine IntegrableOn.congr_fun
    ((hmul (integrableOn_coreLinMoment l n hb)).const_mul (trialNormConst l n b ^ 2))
    (fun r _ ↦ ?_) measurableSet_Ioi
  rw [trialWave_def, mul_pow, mul_pow, Real.sq_sqrt ha.le]
  ring

/-- Continuity of `trialWave l n a b` on `(0, ∞)` for `0 < a`, `0 < b`. -/
theorem continuousOn_trialWave (l n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (trialWave l n a b) (Ioi 0) := by
  have hcont : ContinuousOn (fun r : ℝ ↦ trialNormConst l n b * √a * trialCore l n b (a * r))
      (Ioi 0) :=
    ((continuousOn_trialCore hb).comp (continuousOn_const.mul continuousOn_id)
      fun r (hr : r ∈ Ioi (0 : ℝ)) ↦ (mul_pos ha hr).le).const_mul _
  exact hcont.congr fun r _ ↦ trialWave_def l n a b r

/-- Continuity of `coreKineticOp l (trialCore l n b)` on `(0, ∞)` for `b > 0`. -/
theorem continuousOn_coreKineticOp_trialCore (l n : ℕ) {b : ℝ} (hb : 0 < b) :
    ContinuousOn (coreKineticOp l (trialCore l n b)) (Ioi 0) := by
  have hcont_rhs : ContinuousOn (fun x : ℝ ↦
      -(b * (2 * (l : ℝ) + b + 1) * x ^ ((l : ℝ) + b - 1) *
          polyExp (polyExpStep (trialLaguerre l n b)) (x ^ b) +
        b ^ 2 * x ^ ((l : ℝ) + 2 * b - 1) *
          polyExp (polyExpStep (polyExpStep (trialLaguerre l n b))) (x ^ b))) (Ioi 0) := by
    have hrpow_b : ContinuousOn (fun x : ℝ ↦ x ^ b) (Ioi 0) :=
      continuousOn_id.rpow_const fun _ _ ↦ Or.inr hb.le
    have hr1 : ContinuousOn (fun x : ℝ ↦ x ^ ((l : ℝ) + b - 1)) (Ioi 0) :=
      continuousOn_id.rpow_const fun _ hx ↦ Or.inl (ne_of_gt hx)
    have hr2 : ContinuousOn (fun x : ℝ ↦ x ^ ((l : ℝ) + 2 * b - 1)) (Ioi 0) :=
      continuousOn_id.rpow_const fun _ hx ↦ Or.inl (ne_of_gt hx)
    exact (((continuousOn_const.mul hr1).mul ((continuous_polyExp _).comp_continuousOn hrpow_b)).add
      ((continuousOn_const.mul hr2).mul ((continuous_polyExp _).comp_continuousOn hrpow_b))).neg
  exact hcont_rhs.congr fun x hx ↦ coreKineticOp_trialCore_eq hx

/-- Under the regularity condition `1 < 2 * l + 2 * b` (i.e. `1 ≤ l` or `1 / 2 < b`),
`coreKineticOp l (trialCore l n b)` lies in `L²((0, ∞))`. -/
theorem memLp_coreKineticOp_trialCore (l n : ℕ) {b : ℝ} (hb : 0 < b)
    (hlb : 1 < 2 * (l : ℝ) + 2 * b) :
    MemLp (coreKineticOp l (trialCore l n b)) 2 (volume.restrict (Ioi 0)) := by
  rw [memLp_two_iff_integrable_sq
    (aesm_on_Ioi_of_continuousOn (continuousOn_coreKineticOp_trialCore l n hb))]
  have h1 : IntegrableOn
      (fun x : ℝ ↦ (b * (2 * (l : ℝ) + b + 1)) ^ 2 *
        (x ^ (2 * (l : ℝ) + 2 * b - 2) * Real.exp (-(2 * x ^ b)) *
          (polyExpStep (trialLaguerre l n b) ^ 2).eval (2 * x ^ b))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_rpow_mul_poly_Ioi (by linarith) hb (by norm_num) _).const_mul _
  have h2 : IntegrableOn
      (fun x : ℝ ↦ (2 * b ^ 3 * (2 * (l : ℝ) + b + 1)) *
        (x ^ (2 * (l : ℝ) + 3 * b - 2) * Real.exp (-(2 * x ^ b)) *
          (polyExpStep (trialLaguerre l n b) *
            polyExpStep (polyExpStep (trialLaguerre l n b))).eval (2 * x ^ b))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_rpow_mul_poly_Ioi (by linarith) hb (by norm_num) _).const_mul _
  have h3 : IntegrableOn
      (fun x : ℝ ↦ b ^ 4 *
        (x ^ (2 * (l : ℝ) + 4 * b - 2) * Real.exp (-(2 * x ^ b)) *
          (polyExpStep (polyExpStep (trialLaguerre l n b)) ^ 2).eval (2 * x ^ b))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_rpow_mul_poly_Ioi (by linarith) hb (by norm_num) _).const_mul _
  refine ((h1.add h2).add h3).congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  have hxpos : 0 < x := hx
  have hp1 : (x ^ ((l : ℝ) + b - 1)) ^ 2 = x ^ (2 * (l : ℝ) + 2 * b - 2) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hxpos.le]
    congr 1
    ring
  have hp2 : x ^ ((l : ℝ) + b - 1) * x ^ ((l : ℝ) + 2 * b - 1) = x ^ (2 * (l : ℝ) + 3 * b - 2) := by
    rw [← Real.rpow_add hxpos]
    congr 1
    ring
  have hp3 : (x ^ ((l : ℝ) + 2 * b - 1)) ^ 2 = x ^ (2 * (l : ℝ) + 4 * b - 2) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hxpos.le]
    congr 1
    ring
  have hexp2 : Real.exp (-(x ^ b)) * Real.exp (-(x ^ b)) = Real.exp (-(2 * x ^ b)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [Pi.add_apply]
  rw [coreKineticOp_trialCore_eq hxpos]
  simp only [polyExp, eval_pow, eval_mul]
  rw [← hp1, ← hp2, ← hp3, ← hexp2]
  ring

/-- Under `0 < a`, `0 < b`, and `1 < 2 * l + 2 * b`, `cornellSchrodingerOp l k (trialWave l n a b)`
lies in `L²((0, ∞))`. -/
theorem memLp_cornellSchrodingerOp_trialWave (l n : ℕ) (k : ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hlb : 1 < 2 * (l : ℝ) + 2 * b) :
    MemLp (cornellSchrodingerOp l k (trialWave l n a b)) 2 (volume.restrict (Ioi 0)) := by
  have hkin : MemLp (coreKineticOp l (trialWave l n a b)) 2 (volume.restrict (Ioi 0)) := by
    have hcomp : MemLp (fun r : ℝ ↦ coreKineticOp l (trialCore l n b) (a * r)) 2
        (volume.restrict (Ioi 0)) := by
      have hk := memLp_coreKineticOp_trialCore l n hb hlb
      have haesm : AEStronglyMeasurable (fun r : ℝ ↦ coreKineticOp l (trialCore l n b) (a * r))
          (volume.restrict (Ioi 0)) := by
        refine aesm_on_Ioi_of_continuousOn ?_
        exact (continuousOn_coreKineticOp_trialCore l n hb).comp
          (continuousOn_const.mul continuousOn_id) fun r (hr : r ∈ Ioi (0 : ℝ)) ↦ mul_pos ha hr
      rw [memLp_two_iff_integrable_sq haesm]
      have hmul := (integrableOn_Ioi_comp_mul_left_iff
        (fun x : ℝ ↦ coreKineticOp l (trialCore l n b) x ^ 2) 0 ha).mpr
      rw [mul_zero] at hmul
      exact hmul ((memLp_two_iff_integrable_sq hk.aestronglyMeasurable).mp hk)
    refine (hcomp.const_smul (trialNormConst l n b * √a * a ^ 2)).ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact (coreKineticOp_trialWave ha hr).symm
  have hinv : MemLp (fun r : ℝ ↦ (-k / r) * trialWave l n a b r) 2 (volume.restrict (Ioi 0)) := by
    have haesm : AEStronglyMeasurable (fun r : ℝ ↦ (-k / r) * trialWave l n a b r)
        (volume.restrict (Ioi 0)) := by
      refine aesm_on_Ioi_of_continuousOn ?_
      exact (continuousOn_const.div continuousOn_id fun r hr ↦ ne_of_gt hr).mul
        (continuousOn_trialWave l n ha hb)
    rw [memLp_two_iff_integrable_sq haesm]
    have hmul := (integrableOn_Ioi_comp_mul_left_iff
      (fun x : ℝ ↦ x ^ (2 * (l : ℝ)) * Real.exp (-(2 * x ^ b)) *
        (trialLaguerre l n b ^ 2).eval (2 * x ^ b)) 0 ha).mpr
    rw [mul_zero] at hmul
    have hint_core := hmul (integrableOn_rpow_mul_exp_neg_rpow_mul_poly_Ioi
      (by linarith [Nat.cast_nonneg (α := ℝ) l]) hb (by norm_num) (trialLaguerre l n b ^ 2))
    refine IntegrableOn.congr_fun
      (hint_core.const_mul (k ^ 2 * trialNormConst l n b ^ 2 * a * a ^ 2))
      (fun r hr ↦ ?_) measurableSet_Ioi
    have hrpos : 0 < r := hr
    have har : 0 < a * r := mul_pos ha hrpos
    have hp : (a * r) ^ (2 * (l : ℝ)) = ((a * r) ^ (l + 1)) ^ 2 / (a * r) ^ 2 := by
      rw [← Real.rpow_natCast (a * r) (l + 1), ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul har.le, div_eq_mul_inv, ← Real.rpow_natCast (a * r) 2,
        ← Real.rpow_neg har.le, ← Real.rpow_add har]
      congr 1
      push_cast
      ring
    have hexp2 : Real.exp (-((a * r) ^ b)) ^ 2 = Real.exp (-(2 * (a * r) ^ b)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [trialWave_def, trialCore_eq_polyExp, polyExp]
    simp only [eval_pow]
    rw [hp, ← hexp2]
    have hane : a ≠ 0 := ha.ne'
    have hrne : r ≠ 0 := hrpos.ne'
    have hsq_eq : (√a) ^ 2 = a := Real.sq_sqrt ha.le
    rw [show (-k / r * (trialNormConst l n b * √a *
        ((a * r) ^ (l + 1) * (Real.exp (-((a * r) ^ b)) *
          (trialLaguerre l n b).eval (2 * (a * r) ^ b))))) ^ 2 =
        k ^ 2 * trialNormConst l n b ^ 2 * (√a) ^ 2 *
          (((a * r) ^ (l + 1)) ^ 2 / r ^ 2 * Real.exp (-((a * r) ^ b)) ^ 2 *
            (trialLaguerre l n b).eval (2 * (a * r) ^ b) ^ 2) by ring, hsq_eq]
    field_simp
  have hlin : MemLp (fun r : ℝ ↦ r * trialWave l n a b r) 2 (volume.restrict (Ioi 0)) := by
    have haesm : AEStronglyMeasurable (fun r : ℝ ↦ r * trialWave l n a b r)
        (volume.restrict (Ioi 0)) := by
      refine aesm_on_Ioi_of_continuousOn ?_
      exact continuousOn_id.mul (continuousOn_trialWave l n ha hb)
    rw [memLp_two_iff_integrable_sq haesm]
    have hmul := (integrableOn_Ioi_comp_mul_left_iff
      (fun x : ℝ ↦ x ^ (2 * (l : ℝ) + 4) * Real.exp (-(2 * x ^ b)) *
        (trialLaguerre l n b ^ 2).eval (2 * x ^ b)) 0 ha).mpr
    rw [mul_zero] at hmul
    have hint_core := hmul (integrableOn_rpow_mul_exp_neg_rpow_mul_poly_Ioi
      (by linarith [Nat.cast_nonneg (α := ℝ) l]) hb (by norm_num) (trialLaguerre l n b ^ 2))
    refine IntegrableOn.congr_fun (hint_core.const_mul (trialNormConst l n b ^ 2 * a / a ^ 2))
      (fun r hr ↦ ?_) measurableSet_Ioi
    have hrpos : 0 < r := hr
    have har : 0 < a * r := mul_pos ha hrpos
    have hp : (a * r) ^ (2 * (l : ℝ) + 4) = ((a * r) ^ (l + 1)) ^ 2 * (a * r) ^ 2 := by
      rw [← Real.rpow_natCast (a * r) (l + 1), ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul har.le, ← Real.rpow_natCast (a * r) 2, ← Real.rpow_add har]
      congr 1
      push_cast
      ring
    have hexp2 : Real.exp (-((a * r) ^ b)) ^ 2 = Real.exp (-(2 * (a * r) ^ b)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [trialWave_def, trialCore_eq_polyExp, polyExp]
    simp only [eval_pow]
    rw [hp, ← hexp2]
    have hane : a ≠ 0 := ha.ne'
    have hsq_eq : (√a) ^ 2 = a := Real.sq_sqrt ha.le
    rw [show (r * (trialNormConst l n b * √a *
        ((a * r) ^ (l + 1) * (Real.exp (-((a * r) ^ b)) *
          (trialLaguerre l n b).eval (2 * (a * r) ^ b))))) ^ 2 =
        trialNormConst l n b ^ 2 * (√a) ^ 2 * r ^ 2 * ((a * r) ^ (l + 1)) ^ 2 *
          Real.exp (-((a * r) ^ b)) ^ 2 *
          (trialLaguerre l n b).eval (2 * (a * r) ^ b) ^ 2 by ring, hsq_eq]
    field_simp
  refine ((hkin.add hinv).add hlin).ae_eq (Eventually.of_forall fun r ↦ ?_)
  simp only [Pi.add_apply, cornellSchrodingerOp_apply, coreKineticOp_apply]
  ring

end ScalingAndRegularity

end Papers.arxiv_0911_4256
