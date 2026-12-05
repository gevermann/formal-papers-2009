module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Harremoës, "Maximum Entropy on
   Compact Groups", arXiv:0901.0015 (2009-03-29 revision), https://arxiv.org/abs/0901.0015, DOI:
   https://doi.org/10.3390/e11020222. Original paper copyright (c) 2009 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0901_0015.RateDistortionComparison
public import TauCeti.Analysis.SpecialFunctions.BesselI

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Kernel.Composition.ParallelComp
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Papers.arxiv_0901_0015.Haar
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.OptimalTransport.Gluing
import TauCeti.Probability.Kernel.Composition.ParallelComp

/-!
# SO(2) Rate-Distortion Parameterization, Covering Witness, and Theorem 13

This module formalizes the remaining results of Section 4 (`compgr6.tex:528-623`) together with
the `SO(2)` counterexample to the literal unconstrained finite-covering claim
(`compgr6.tex:441-443`) of Peter Harremoës, "Maximum Entropy on Compact Groups"
(`arXiv:0901.0015`, staged 2009-03-29 revision).

## Main declarations

- `partitionFun_so2Distortion`, `rateDistortionConj_so2Distortion`, `gibbsDistortion_so2Distortion`,
  `toReal_rateDistortion_so2Distortion_gibbsDistortion`, `dCrit_so2Distortion`,
  `dMax_so2Distortion`: exact modified-Bessel parameterization of `SO(2)` rate-distortion
  (Example 12, `compgr6.tex:528-570`, Figure 2).
- `rateDistortion_so2Distortion_erratum_counterexample`: genuine counterexample on `SO(2)` at
  `δ = 3.9 > dCrit = 2` where two distortion balls cover `SO(2)` yet `R_U(3.9) > log 2`.
- `strictAntiOn_rateDistortion_haarProbMeasure`,
  `strictAntiOn_toReal_rateDistortion_haarProbMeasure`,
  `convexOn_toReal_rateDistortion`, `continuousOn_toReal_rateDistortion`: strict decrease of
  `R_U` on `(0, d_crit]` and convexity/continuity on `(0, d_max)`.
- `distortionRate`, `distortionRate_nonneg`, `distortionRate_antitone`, `distortionRate_le_dCrit`,
  `distortionRate_le_haarProbMeasure`, `distortionRate_haarProbMeasure_rateDistortion`: the
  distortion-rate function `R_P⁻¹` and exact inversion on `(0, d_crit]`.
- `distortionRate_inverse_bounds`, `distortionRate_inverse_bounds_le_dCrit`: Theorem 13
  (Eq. (8), `compgr6.tex:581-623`).

## Source correspondence

- `compgr6.tex:441-443`: `rateDistortion_so2Distortion_erratum_counterexample`.
- `compgr6.tex:528-570` (Example 12, Figure 2): `partitionFun_so2Distortion`
  through `dMax_so2Distortion`.
- `compgr6.tex:575-580`: monotonicity, convexity, continuity, and `distortionRate` inversion.
- `compgr6.tex:581-623` (Theorem 13, Eq. (8)): `distortionRate_inverse_bounds`,
  `distortionRate_inverse_bounds_le_dCrit`.

## Formalization notes

- `compgr6.tex:441-443`: `R_P(δ) ≤ log k` holds for `rateDistortionLe` on all `δ > 0` and for
  equality-constrained `rateDistortion` on `0 < δ ≤ dCrit d` (`RateDistortion.lean`), while
  failing for equality-constrained `rateDistortion` above `dCrit` (witnessed by
  `rateDistortion_so2Distortion_erratum_counterexample`).
- `compgr6.tex:584-588` (Theorem 13, Eq. (8)): the displayed inequality uses `δ` for the rate
  argument; `distortionRate_inverse_bounds` proves the full sandwich for all rates `R : ℝ≥0∞` and
  `distortionRate_inverse_bounds_le_dCrit` specializes to `R = rateDistortion d U δ` for
  `δ ∈ (0, d_crit]`.
-/

public section

namespace Papers.arxiv_0901_0015

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. SO(2) Rate-Distortion Parameterization (Example 12, `compgr6.tex:528-570`, Figure 2) -/

section SO2BesselExample

private lemma intervalIntegral_exp_mul_cos (κ : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (κ * Real.cos θ) =
      2 * Real.pi * Real.besselI 0 κ := by
  have hper : Function.Periodic (fun θ : ℝ ↦ Real.exp (κ * Real.cos θ)) (2 * Real.pi) :=
    fun θ ↦ by simp [Real.cos_add_two_pi]
  have hshift := hper.intervalIntegral_add_eq 0 (-Real.pi)
  rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hshift
  rw [hshift]
  simpa using Real.integral_exp_mul_cos_mul_cos κ 0

private lemma intervalIntegral_exp_mul_cos_mul_cos_one (κ : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (κ * Real.cos θ) * Real.cos θ =
      2 * Real.pi * Real.besselI 1 κ := by
  have hper : Function.Periodic (fun θ : ℝ ↦ Real.exp (κ * Real.cos θ) * Real.cos θ)
      (2 * Real.pi) := fun θ ↦ by simp [Real.cos_add_two_pi]
  have hshift := hper.intervalIntegral_add_eq 0 (-Real.pi)
  rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hshift
  rw [hshift]
  simpa using Real.integral_exp_mul_cos_mul_cos κ 1

/-- **SO(2) partition function (`compgr6.tex:532-540`)**:
`Z(β) = exp (2 * β) * I₀ (-2 * β)`. -/
theorem partitionFun_so2Distortion (β : ℝ) :
    partitionFun so2Distortion β = Real.exp (2 * β) * Real.besselI 0 (-2 * β) := by
  rw [partitionFun_def, haarProbMeasure_so2_eq,
    Matrix.SpecialOrthogonalGroup.integral_haarProbMeasure_fin_two]
  simp only [smul_eq_mul, ← Matrix.SpecialOrthogonalGroup.so2Rotation_zero,
    so2Distortion_so2Rotation_eq_two_sub_two_cos, sub_zero]
  have hexp : (fun θ : ℝ ↦ Real.exp (β * (2 - 2 * Real.cos θ))) =
      fun θ ↦ Real.exp (2 * β) * Real.exp ((-2 * β) * Real.cos θ) := by
    ext θ; rw [← Real.exp_add]; congr 1; ring
  rw [hexp, intervalIntegral.integral_const_mul, intervalIntegral_exp_mul_cos (-2 * β)]
  field_simp [Real.pi_ne_zero]

/-- **SO(2) conjugate rate-distortion (`compgr6.tex:541-542`)**:
`R_U^*(β) = 2 * β + log (I₀ (-2 * β))`. -/
theorem rateDistortionConj_so2Distortion (β : ℝ) :
    rateDistortionConj so2Distortion
        (Measure.haarProbMeasure (Matrix.specialOrthogonalGroup (Fin 2) ℝ)) β =
      2 * β + Real.log (Real.besselI 0 (-2 * β)) := by
  rw [rateDistortionConj_haarProbMeasure isContinuousDistortion_so2Distortion
      isRightInvariantDistortion_so2Distortion β,
    partitionFun_so2Distortion,
    Real.log_mul (Real.exp_pos _).ne' (Real.besselI_zero_left_pos _).ne', Real.log_exp]

/-- **SO(2) Gibbs distortion (`compgr6.tex:543-546`)**:
`δ(β) = 2 - 2 * (I₁ (-2 * β) / I₀ (-2 * β))`. -/
theorem gibbsDistortion_so2Distortion (β : ℝ) :
    gibbsDistortion so2Distortion β =
      2 - 2 * (Real.besselI 1 (-2 * β) / Real.besselI 0 (-2 * β)) := by
  rw [gibbsDistortion_eq_div, haarProbMeasure_so2_eq,
    Matrix.SpecialOrthogonalGroup.integral_haarProbMeasure_fin_two]
  simp only [smul_eq_mul, ← Matrix.SpecialOrthogonalGroup.so2Rotation_zero,
    so2Distortion_so2Rotation_eq_two_sub_two_cos, sub_zero]
  have hnum_fun : (fun θ : ℝ ↦ (2 - 2 * Real.cos θ) * Real.exp (β * (2 - 2 * Real.cos θ))) =
      fun θ ↦ (2 * Real.exp (2 * β)) * Real.exp ((-2 * β) * Real.cos θ) -
        (2 * Real.exp (2 * β)) * (Real.exp ((-2 * β) * Real.cos θ) * Real.cos θ) := by
    ext θ
    rw [show β * (2 - 2 * Real.cos θ) = 2 * β + (-2 * β) * Real.cos θ by ring, Real.exp_add]
    ring
  have hc1 : Continuous fun θ : ℝ ↦ (2 * Real.exp (2 * β)) * Real.exp ((-2 * β) * Real.cos θ) := by
    fun_prop
  have hc2 : Continuous fun θ : ℝ ↦
      (2 * Real.exp (2 * β)) * (Real.exp ((-2 * β) * Real.cos θ) * Real.cos θ) := by
    fun_prop
  rw [hnum_fun, intervalIntegral.integral_sub (hc1.intervalIntegrable _ _)
      (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral_exp_mul_cos (-2 * β), intervalIntegral_exp_mul_cos_mul_cos_one (-2 * β),
    partitionFun_so2Distortion]
  have hexp : Real.exp (2 * β) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [Real.pi_ne_zero, hexp]
  rw [sub_div, div_self (Real.besselI_zero_left_pos _).ne']

/-- **SO(2) rate-distortion curve (`compgr6.tex:547-553`)**:
`R_U(δ(β)).toReal = -2 * β * (I₁ (-2 * β) / I₀ (-2 * β)) - log (I₀ (-2 * β))`. -/
theorem toReal_rateDistortion_so2Distortion_gibbsDistortion (β : ℝ) :
    (rateDistortion so2Distortion
        (Measure.haarProbMeasure (Matrix.specialOrthogonalGroup (Fin 2) ℝ))
        (gibbsDistortion so2Distortion β)).toReal =
      -(2 * β) * (Real.besselI 1 (-2 * β) / Real.besselI 0 (-2 * β)) -
        Real.log (Real.besselI 0 (-2 * β)) := by
  rw [rateDistortion_haarProbMeasure_gibbsDistortion isContinuousDistortion_so2Distortion
      isRightInvariantDistortion_so2Distortion β,
    toReal_klDiv_gibbsMeasure isContinuousDistortion_so2Distortion β,
    gibbsDistortion_so2Distortion, partitionFun_so2Distortion,
    Real.log_mul (Real.exp_pos _).ne' (Real.besselI_zero_left_pos _).ne', Real.log_exp]
  ring

/-- **SO(2) critical distortion (`compgr6.tex:566`)**: `d_crit = 2`. -/
@[simp]
theorem dCrit_so2Distortion : dCrit so2Distortion = 2 := by
  rw [← gibbsDistortion_zero, gibbsDistortion_so2Distortion, mul_zero,
    Real.besselI_zero 1, Real.besselI_zero 0]
  norm_num

/-- **SO(2) maximum distortion (`compgr6.tex:567`)**: `d_max = 4`. -/
@[simp]
theorem dMax_so2Distortion : dMax so2Distortion = 4 := by
  rw [dMax_eq_iSup_one isContinuousDistortion_so2Distortion
    isRightInvariantDistortion_so2Distortion]
  refine le_antisymm (ciSup_le fun g ↦ so2Distortion_le_four g 1) ?_
  rw [← so2Distortion_so2Rotation_pi_one]
  exact le_ciSup (f := fun g ↦ so2Distortion (g, 1))
    ⟨4, by rintro _ ⟨g, rfl⟩; exact so2Distortion_le_four g 1⟩ _

end SO2BesselExample

/-! ### 2. Counterexample for Unconstrained Covering Bound (`compgr6.tex:441-443`) -/

section CoveringBoundCounterexample

private lemma partitionFun_so2Distortion_five_le :
    partitionFun so2Distortion 5 ≤ Real.exp 20 / (2 * Real.sqrt (2 * Real.pi)) := by
  rw [partitionFun_def, haarProbMeasure_so2_eq,
    Matrix.SpecialOrthogonalGroup.integral_haarProbMeasure_fin_two]
  simp only [smul_eq_mul, ← Matrix.SpecialOrthogonalGroup.so2Rotation_zero,
    so2Distortion_so2Rotation_eq_two_sub_two_cos, sub_zero]
  have hshift_fun : (fun θ : ℝ ↦ Real.exp ((5 : ℝ) * (2 - 2 * Real.cos θ))) =
      fun θ ↦ Real.exp ((5 : ℝ) * (2 + 2 * Real.cos (θ - Real.pi))) := by
    ext θ; rw [Real.cos_sub_pi]; congr 2; ring
  have hshift := intervalIntegral.integral_comp_sub_right
    (fun u : ℝ ↦ Real.exp ((5 : ℝ) * (2 + 2 * Real.cos u))) Real.pi (a := 0) (b := 2 * Real.pi)
  rw [zero_sub, show 2 * Real.pi - Real.pi = Real.pi by ring] at hshift
  rw [hshift_fun, hshift]
  have hpt : ∀ u ∈ Set.Icc (-Real.pi) Real.pi,
      Real.exp ((5 : ℝ) * (2 + 2 * Real.cos u)) ≤ Real.exp 20 * Real.exp (-2 * u ^ 2) := by
    intro u hu
    rw [← Real.exp_add, Real.exp_le_exp]
    have hcos_sin : 2 + 2 * Real.cos u = 4 - 4 * Real.sin (u / 2) ^ 2 := by
      have h1 := Real.cos_two_mul (u / 2)
      rw [show 2 * (u / 2) = u by ring] at h1
      linarith [Real.cos_sq_add_sin_sq (u / 2)]
    have hsin_sq : u ^ 2 / Real.pi ^ 2 ≤ Real.sin (u / 2) ^ 2 := by
      by_cases h0 : 0 ≤ u
      · have hle : (2 / Real.pi) * (u / 2) ≤ Real.sin (u / 2) :=
          Real.mul_le_sin (by positivity) (by linarith [hu.2])
        have hsq := pow_le_pow_left₀ (by positivity) hle 2
        refine le_trans ?_ hsq
        have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp [hpi0]
        rfl
      · push Not at h0
        have hneg_u : 0 ≤ -u := by linarith
        have hle : (2 / Real.pi) * (-u / 2) ≤ Real.sin (-u / 2) :=
          Real.mul_le_sin (by positivity) (by linarith [hu.1])
        have hsq := pow_le_pow_left₀ (by positivity) hle 2
        rw [show -u / 2 = -(u / 2) by ring, Real.sin_neg, neg_sq] at hsq
        refine le_trans ?_ hsq
        have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp [hpi0]
        ring_nf; rfl
    have hpi2 : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
    have h10 : u ^ 2 / 10 ≤ Real.sin (u / 2) ^ 2 :=
      (div_le_div_of_nonneg_left (sq_nonneg u) (by positivity) hpi2).trans hsin_sq
    rw [hcos_sin]
    linarith
  have hint_l : IntervalIntegrable
      (fun u : ℝ ↦ Real.exp ((5 : ℝ) * (2 + 2 * Real.cos u))) volume (-Real.pi) Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hint_r : IntervalIntegrable
      (fun u : ℝ ↦ Real.exp 20 * Real.exp (-2 * u ^ 2)) volume (-Real.pi) Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hmono1 := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) hint_l hint_r hpt
  rw [intervalIntegral.integral_const_mul] at hmono1
  have hmono2 : ∫ u in (-Real.pi)..Real.pi, Real.exp (-2 * u ^ 2) ≤
      Real.sqrt (Real.pi / 2) := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have h := setIntegral_le_integral (s := Set.Ioc (-Real.pi) Real.pi)
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2))
      (ae_of_all _ fun u ↦ (Real.exp_pos _).le)
    rwa [integral_gaussian 2] at h
  have hcomb : (2 * Real.pi)⁻¹ * (Real.exp 20 * Real.sqrt (Real.pi / 2)) =
      Real.exp 20 / (2 * Real.sqrt (2 * Real.pi)) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsqrt_id : Real.sqrt (Real.pi / 2) * Real.sqrt (2 * Real.pi) = Real.pi := by
      rw [← Real.sqrt_mul (by positivity),
        show (Real.pi / 2) * (2 * Real.pi) = Real.pi ^ 2 by ring, Real.sqrt_sq hpi.le]
    have hs2pi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hpi.ne', hs2pi]
    nlinarith [hsqrt_id]
  calc (2 * Real.pi)⁻¹ * ∫ u in (-Real.pi)..Real.pi, Real.exp ((5 : ℝ) * (2 + 2 * Real.cos u))
      ≤ (2 * Real.pi)⁻¹ * (Real.exp 20 * Real.sqrt (Real.pi / 2)) := by
        gcongr; exact hmono1.trans (mul_le_mul_of_nonneg_left hmono2 (Real.exp_pos _).le)
    _ = Real.exp 20 / (2 * Real.sqrt (2 * Real.pi)) := hcomb

/-- **Counterexample for `compgr6.tex:441-443`**: on `SO(2)`, two `3.9`-distortion balls
cover `SO(2)` (so `log k = log 2`), yet at `δ = 3.9 > dCrit = 2`, the equality-constrained rate
satisfies `ENNReal.ofReal (Real.log 2) < rateDistortion so2Distortion U 3.9`. -/
theorem rateDistortion_so2Distortion_erratum_counterexample :
    ∃ s : Finset (Matrix.specialOrthogonalGroup (Fin 2) ℝ),
      s.card = 2 ∧ (∀ g : Matrix.specialOrthogonalGroup (Fin 2) ℝ,
        ∃ y ∈ s, so2Distortion (g, y) < 3.9) ∧
      ENNReal.ofReal (Real.log 2) <
        rateDistortion so2Distortion
          (Measure.haarProbMeasure (Matrix.specialOrthogonalGroup (Fin 2) ℝ)) 3.9 := by
  classical
  let s : Finset (Matrix.specialOrthogonalGroup (Fin 2) ℝ) :=
    {1, Matrix.SpecialOrthogonalGroup.so2Rotation Real.pi}
  have hcard : s.card = 2 := by
    rw [Finset.card_pair Matrix.SpecialOrthogonalGroup.so2Rotation_pi_ne_one.symm]
  have hcov : ∀ g : Matrix.specialOrthogonalGroup (Fin 2) ℝ,
      ∃ y ∈ s, so2Distortion (g, y) < 3.9 := fun g ↦ by
    obtain ⟨θ, rfl⟩ := Matrix.SpecialOrthogonalGroup.so2Rotation_surjective g
    by_cases hcos : -0.95 < Real.cos θ
    · refine ⟨1, by simp [s], ?_⟩
      rw [← Matrix.SpecialOrthogonalGroup.so2Rotation_zero,
        so2Distortion_so2Rotation_eq_two_sub_two_cos, sub_zero]
      linarith
    · refine ⟨Matrix.SpecialOrthogonalGroup.so2Rotation Real.pi, by simp [s], ?_⟩
      rw [so2Distortion_so2Rotation_eq_two_sub_two_cos, Real.cos_sub_pi]
      linarith
  have hIoo : (3.9 : ℝ) ∈ Set.Ioo 0 (dMax so2Distortion) := by
    rw [dMax_so2Distortion]; norm_num
  have : Nontrivial (Matrix.specialOrthogonalGroup (Fin 2) ℝ) :=
    ⟨⟨Matrix.SpecialOrthogonalGroup.so2Rotation Real.pi, 1,
      Matrix.SpecialOrthogonalGroup.so2Rotation_pi_ne_one⟩⟩
  obtain ⟨hfin, -, hiSup⟩ := rateDistortion_haarProbMeasure_eq_iSup
    isContinuousDistortion_so2Distortion isRightInvariantDistortion_so2Distortion hIoo
  have hlog_pos : 1 < Real.log (2 * Real.pi) := by
    have hgt : Real.exp 1 < 2 * Real.pi := by
      linarith [Real.exp_one_lt_d9, Real.pi_gt_three]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hgt
  have hZpos : 0 < partitionFun so2Distortion 5 :=
    partitionFun_pos isContinuousDistortion_so2Distortion 5
  have hlogZ : Real.log (partitionFun so2Distortion 5) ≤
      20 - Real.log 2 - (1 / 2 : ℝ) * Real.log (2 * Real.pi) := by
    have hle := Real.log_le_log hZpos partitionFun_so2Distortion_five_le
    rw [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp,
      Real.log_mul (by norm_num) (Real.sqrt_pos.mpr (by positivity)).ne',
      Real.log_sqrt (by positivity)] at hle
    linarith
  have h5_gt : Real.log 2 < 5 * (3.9 : ℝ) - Real.log (partitionFun so2Distortion 5) := by
    linarith
  have hbdd : BddAbove
      (Set.range fun β : ℝ ↦ β * (3.9 : ℝ) - Real.log (partitionFun so2Distortion β)) := by
    by_contra hnb
    have : (rateDistortion so2Distortion
        (Measure.haarProbMeasure (Matrix.specialOrthogonalGroup (Fin 2) ℝ)) 3.9).toReal = 0 := by
      rw [hiSup, Real.iSup_of_not_bddAbove hnb]
    have hpos := rateDistortion_haarProbMeasure_pos_of_ne_dCrit
      isContinuousDistortion_so2Distortion isRightInvariantDistortion_so2Distortion hIoo
      (by rw [dCrit_so2Distortion]; norm_num)
    have hpos_r : 0 < (rateDistortion so2Distortion
        (Measure.haarProbMeasure (Matrix.specialOrthogonalGroup (Fin 2) ℝ)) 3.9).toReal :=
      ENNReal.toReal_pos hpos.ne' hfin
    linarith
  have hlt_toReal : Real.log 2 < (rateDistortion so2Distortion
      (Measure.haarProbMeasure (Matrix.specialOrthogonalGroup (Fin 2) ℝ)) 3.9).toReal :=
    h5_gt.trans_le (by rw [hiSup]; exact le_ciSup hbdd 5)
  have hlt_enn : ENNReal.ofReal (Real.log 2) <
      rateDistortion so2Distortion
        (Measure.haarProbMeasure (Matrix.specialOrthogonalGroup (Fin 2) ℝ)) 3.9 := by
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos
      (ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two) |>.trans_le
        (by rw [← ENNReal.ofReal_toReal hfin]; exact ENNReal.ofReal_le_ofReal hlt_toReal.le)).ne'
      hfin) |>.mpr hlt_toReal
  exact ⟨s, hcard, hcov, hlt_enn⟩

end CoveringBoundCounterexample

private noncomputable def diffEquivDR (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] :
    G × G ≃ᵐ G × G where
  toFun p := (p.1 * p.2⁻¹, p.2)
  invFun p := (p.1 * p.2, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  measurable_toFun := (continuous_fst.mul continuous_snd.inv).measurable.prodMk measurable_snd
  measurable_invFun := (continuous_fst.mul continuous_snd).measurable.prodMk measurable_snd

/-! ### 3. Monotonicity, Continuity, and Distortion-Rate Function (`compgr6.tex:575-580`) -/

section DistortionRateFunction

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- `R_U` is strictly decreasing on `(0, d_crit]` (`compgr6.tex:576`). -/
theorem strictAntiOn_rateDistortion_haarProbMeasure [Nontrivial G] {d : G × G → ℝ}
    (hd : IsContinuousDistortion d) (hr : IsRightInvariantDistortion d) :
    StrictAntiOn (rateDistortion d (Measure.haarProbMeasure G)) (Set.Ioc 0 (dCrit d)) := by
  intro δ₁ hδ₁ δ₂ hδ₂ hlt
  have hcrit_lt : dCrit d < dMax d := dCrit_lt_dMax_of_nontrivial hd
  have hδ₁_Ioo : δ₁ ∈ Set.Ioo 0 (dMax d) := ⟨hδ₁.1, hlt.trans (hδ₂.2.trans_lt hcrit_lt)⟩
  have hfin₁ : rateDistortion d (Measure.haarProbMeasure G) δ₁ ≠ ⊤ :=
    (rateDistortion_haarProbMeasure_eq_iSup hd hr hδ₁_Ioo).1
  have hpos₁ : 0 < rateDistortion d (Measure.haarProbMeasure G) δ₁ :=
    rateDistortion_haarProbMeasure_pos_of_ne_dCrit hd hr hδ₁_Ioo
      (hlt.trans_le hδ₂.2).ne
  rcases eq_or_lt_of_le hδ₂.2 with rfl | hδ₂_lt
  · simpa [rateDistortion_dCrit_eq_zero hd hr] using hpos₁
  · have hdenom : 0 < dCrit d - δ₁ := by linarith
    let t : ℝ := (δ₂ - δ₁) / (dCrit d - δ₁)
    have ht0 : 0 < t := div_pos (by linarith) hdenom
    have ht1 : t < 1 := (div_lt_one hdenom).mpr (by linarith)
    let a : ℝ≥0 := ⟨1 - t, sub_nonneg.mpr ht1.le⟩
    let b : ℝ≥0 := ⟨t, ht0.le⟩
    have hab : a + b = 1 := by apply NNReal.eq; change (1 - t) + t = 1; ring
    have hcomb : (a : ℝ) * δ₁ + (b : ℝ) * dCrit d = δ₂ := by
      change (1 - t) * δ₁ + t * dCrit d = δ₂
      dsimp [t]; field_simp [hdenom.ne']; ring
    have hconv := rateDistortion_convex d (Measure.haarProbMeasure G)
      (δ₁ := δ₁) (δ₂ := dCrit d) hab
    rw [hcomb, rateDistortion_dCrit_eq_zero hd hr, mul_zero, add_zero] at hconv
    have ha1 : (a : ℝ≥0∞) < 1 :=
      ENNReal.coe_lt_one_iff.mpr (by exact_mod_cast (by linarith : 1 - t < 1))
    calc rateDistortion d (Measure.haarProbMeasure G) δ₂
        ≤ (a : ℝ≥0∞) * rateDistortion d (Measure.haarProbMeasure G) δ₁ := hconv
      _ < 1 * rateDistortion d (Measure.haarProbMeasure G) δ₁ := by
          rw [mul_comm (a : ℝ≥0∞), mul_comm (1 : ℝ≥0∞)]
          exact ENNReal.mul_lt_mul_right hpos₁.ne' hfin₁ ha1
      _ = rateDistortion d (Measure.haarProbMeasure G) δ₁ := one_mul _

/-- Real-valued `R_U` is strictly decreasing on `(0, d_crit]`. -/
theorem strictAntiOn_toReal_rateDistortion_haarProbMeasure [Nontrivial G] {d : G × G → ℝ}
    (hd : IsContinuousDistortion d) (hr : IsRightInvariantDistortion d) :
    StrictAntiOn (fun δ : ℝ ↦ (rateDistortion d (Measure.haarProbMeasure G) δ).toReal)
      (Set.Ioc 0 (dCrit d)) := by
  intro δ₁ hδ₁ δ₂ hδ₂ hlt
  have hcrit_lt : dCrit d < dMax d := dCrit_lt_dMax_of_nontrivial hd
  have hδ₁_Ioo : δ₁ ∈ Set.Ioo 0 (dMax d) := ⟨hδ₁.1, hlt.trans (hδ₂.2.trans_lt hcrit_lt)⟩
  have hfin₁ := (rateDistortion_haarProbMeasure_eq_iSup hd hr hδ₁_Ioo).1
  exact ENNReal.toReal_strict_mono hfin₁
    (strictAntiOn_rateDistortion_haarProbMeasure hd hr hδ₁ hδ₂ hlt)

/-- Real-valued `R_P` is convex on `(0, d_max)`. -/
theorem convexOn_toReal_rateDistortion [Nontrivial G] {d : G × G → ℝ}
    (hd : IsContinuousDistortion d) (hr : IsRightInvariantDistortion d)
    (P : Measure G) [IsProbabilityMeasure P] :
    ConvexOn ℝ (Set.Ioo 0 (dMax d)) (fun δ : ℝ ↦ (rateDistortion d P δ).toReal) := by
  refine ⟨convex_Ioo 0 (dMax d), fun δ₁ hδ₁ δ₂ hδ₂ a b ha hb hab ↦ ?_⟩
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  have hab0 : a + b = 1 := NNReal.eq hab
  have hfin1 := rateDistortion_ne_top_of_mem_Ioo hd hr P hδ₁
  have hfin2 := rateDistortion_ne_top_of_mem_Ioo hd hr P hδ₂
  have hconv := rateDistortion_convex d P (δ₁ := δ₁) (δ₂ := δ₂) hab0
  have hmono := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top hfin1,
      ENNReal.mul_ne_top ENNReal.coe_ne_top hfin2⟩) hconv
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin1)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin2),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal] at hmono
  simpa only [smul_eq_mul, NNReal.smul_def] using hmono

/-- Real-valued `R_P` is continuous on `(0, d_max)`. -/
theorem continuousOn_toReal_rateDistortion [Nontrivial G] {d : G × G → ℝ}
    (hd : IsContinuousDistortion d) (hr : IsRightInvariantDistortion d)
    (P : Measure G) [IsProbabilityMeasure P] :
    ContinuousOn (fun δ : ℝ ↦ (rateDistortion d P δ).toReal) (Set.Ioo 0 (dMax d)) :=
  (convexOn_toReal_rateDistortion hd hr P).continuousOn isOpen_Ioo

/-- The distortion-rate function `R_P⁻¹(R) = inf { E_π[d] | π.fst = P, I(π) ≤ R }`
(`compgr6.tex:576-588`). -/
noncomputable def distortionRate {C : Type*} [MeasurableSpace C]
    (d : C × C → ℝ) (P : Measure C) (R : ℝ≥0∞) : ℝ :=
  sInf {δ : ℝ | ∃ π : Measure (C × C), IsProbabilityMeasure π ∧ Integrable d π ∧
    π.fst = P ∧ ∫ p, d p ∂π = δ ∧ mutualInfo π ≤ R}

/-- Definitional unfolding of `distortionRate`. -/
theorem distortionRate_def {C : Type*} [MeasurableSpace C]
    (d : C × C → ℝ) (P : Measure C) (R : ℝ≥0∞) :
    distortionRate d P R = sInf {δ : ℝ | ∃ π : Measure (C × C), IsProbabilityMeasure π ∧
      Integrable d π ∧ π.fst = P ∧ ∫ p, d p ∂π = δ ∧ mutualInfo π ≤ R} := by
  rfl

private lemma bddBelow_distortionRate_set {C : Type*} [TopologicalSpace C] [MeasurableSpace C]
    {d : C × C → ℝ} (hd : IsContinuousDistortion d) (P : Measure C) (R : ℝ≥0∞) :
    BddBelow {δ : ℝ | ∃ π : Measure (C × C), IsProbabilityMeasure π ∧ Integrable d π ∧
      π.fst = P ∧ ∫ p, d p ∂π = δ ∧ mutualInfo π ≤ R} := by
  refine ⟨0, ?_⟩
  rintro δ ⟨π, -, -, -, rfl, -⟩
  exact integral_nonneg fun p ↦ hd.nonneg p.1 p.2

private lemma nonempty_distortionRate_set {d : G × G → ℝ}
    (hd : IsContinuousDistortion d) (hr : IsRightInvariantDistortion d)
    (P : Measure G) [IsProbabilityMeasure P] (R : ℝ≥0∞) :
    {δ : ℝ | ∃ π : Measure (G × G), IsProbabilityMeasure π ∧ Integrable d π ∧
      π.fst = P ∧ ∫ p, d p ∂π = δ ∧ mutualInfo π ≤ R}.Nonempty := by
  have : SecondCountableTopology G := secondCountableTopology_of_isContinuousDistortion hd
  refine ⟨dCrit d, P.prod (Measure.haarProbMeasure G), inferInstance,
    integrable_d_of_compact hd _, by simp, ?_, by simp⟩
  have hint := integrable_d_of_compact hd (P.prod (Measure.haarProbMeasure G))
  rw [integral_prod _ hint]
  have hinner : ∀ x : G, ∫ y, d (x, y) ∂(Measure.haarProbMeasure G) = dCrit d := fun x ↦ by
    have hmap : Measure.map (fun y : G ↦ x * y⁻¹) (Measure.haarProbMeasure G) =
        Measure.haarProbMeasure G := by
      have hm : (fun y : G ↦ x * y⁻¹) = (x * ·) ∘ Inv.inv := rfl
      rw [hm, ← Measure.map_map (continuous_const_mul x).measurable continuous_inv.measurable,
        Measure.map_inv_eq_self, MeasureTheory.map_mul_left_eq_self]
    have hcont : Continuous fun g : G ↦ d (g, 1) :=
      hd.continuous_d.comp (continuous_id.prodMk continuous_const)
    calc ∫ y, d (x, y) ∂(Measure.haarProbMeasure G)
        = ∫ y, d (x * y⁻¹, 1) ∂(Measure.haarProbMeasure G) := by
          congr 1; ext y; exact eq_mul_inv_one_of_isRightInvariant hr x y
      _ = ∫ g, d (g, 1) ∂(Measure.map (fun y : G ↦ x * y⁻¹) (Measure.haarProbMeasure G)) :=
          (integral_map (by fun_prop) hcont.aestronglyMeasurable).symm
      _ = dCrit d := by rw [hmap, dCrit_def]
  simp_rw [hinner, integral_const, probReal_univ, one_smul]

theorem distortionRate_nonneg {C : Type*} [TopologicalSpace C] [MeasurableSpace C]
    {d : C × C → ℝ} (hd : IsContinuousDistortion d) (P : Measure C) (R : ℝ≥0∞) :
    0 ≤ distortionRate d P R :=
  Real.sInf_nonneg <| by
    rintro _ ⟨_, _, _, _, rfl, _⟩
    exact integral_nonneg fun p ↦ hd.nonneg p.1 p.2

theorem distortionRate_le_dCrit {d : G × G → ℝ}
    (hd : IsContinuousDistortion d) (hr : IsRightInvariantDistortion d)
    (P : Measure G) [IsProbabilityMeasure P] (R : ℝ≥0∞) :
    distortionRate d P R ≤ dCrit d := by
  have hd_mem : dCrit d ∈ {δ : ℝ | ∃ π : Measure (G × G), IsProbabilityMeasure π ∧
      Integrable d π ∧ π.fst = P ∧ ∫ p, d p ∂π = δ ∧ mutualInfo π ≤ R} := by
    have : SecondCountableTopology G := secondCountableTopology_of_isContinuousDistortion hd
    refine ⟨P.prod (Measure.haarProbMeasure G), inferInstance, integrable_d_of_compact hd _,
      by simp, ?_, by simp⟩
    have h1 := integrable_d_of_compact hd (P.prod (Measure.haarProbMeasure G))
    rw [integral_prod _ h1]
    have hinner : ∀ x : G, ∫ y, d (x, y) ∂(Measure.haarProbMeasure G) = dCrit d := fun x ↦ by
      have hmap : Measure.map (fun y : G ↦ x * y⁻¹) (Measure.haarProbMeasure G) =
          Measure.haarProbMeasure G := by
        have hm : (fun y : G ↦ x * y⁻¹) = (x * ·) ∘ Inv.inv := rfl
        rw [hm, ← Measure.map_map (continuous_const_mul x).measurable continuous_inv.measurable,
          Measure.map_inv_eq_self, MeasureTheory.map_mul_left_eq_self]
      have hcont : Continuous fun g : G ↦ d (g, 1) :=
        hd.continuous_d.comp (continuous_id.prodMk continuous_const)
      calc ∫ y, d (x, y) ∂(Measure.haarProbMeasure G)
          = ∫ y, d (x * y⁻¹, 1) ∂(Measure.haarProbMeasure G) := by
            congr 1; ext y; exact eq_mul_inv_one_of_isRightInvariant hr x y
        _ = ∫ g, d (g, 1) ∂(Measure.map (fun y : G ↦ x * y⁻¹) (Measure.haarProbMeasure G)) :=
            (integral_map (by fun_prop) hcont.aestronglyMeasurable).symm
        _ = dCrit d := by rw [hmap, dCrit_def]
    simp_rw [hinner, integral_const, probReal_univ, one_smul]
  exact csInf_le (bddBelow_distortionRate_set hd P R) hd_mem

theorem distortionRate_antitone {d : G × G → ℝ}
    (hd : IsContinuousDistortion d) (hr : IsRightInvariantDistortion d)
    (P : Measure G) [IsProbabilityMeasure P] : Antitone (distortionRate d P) := by
  intro R₁ R₂ hle
  refine csInf_le_csInf (bddBelow_distortionRate_set hd P R₂)
    (nonempty_distortionRate_set hd hr P R₁) ?_
  rintro δ ⟨π, hπ, hint, hfst, rfl, hmi⟩
  exact ⟨π, hπ, hint, hfst, rfl, hmi.trans hle⟩

private lemma klDiv_map_measurableEquivDR {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

private lemma mutualInfo_map_swap {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure (X × Y)) [IsFiniteMeasure μ] :
    mutualInfo (μ.map Prod.swap) = mutualInfo μ := by
  have hfst : (μ.map Prod.swap).fst = μ.snd := by
    rw [Measure.fst, Measure.map_map measurable_fst measurable_swap]; rfl
  have hsnd : (μ.map Prod.swap).snd = μ.fst := by
    rw [Measure.snd, Measure.map_map measurable_snd measurable_swap]; rfl
  rw [mutualInfo_def, mutualInfo_def, hfst, hsnd, ← Measure.prod_swap]
  exact klDiv_map_measurableEquivDR μ (μ.fst.prod μ.snd) MeasurableEquiv.prodComm

/-- Right inequality of Theorem `inverse`: `distortionRate d P R ≤ distortionRate d U R` for every
`P` and every `R : ℝ≥0∞`. -/
theorem distortionRate_le_haarProbMeasure {d : G × G → ℝ}
    (hd : IsContinuousDistortion d) (hr : IsRightInvariantDistortion d)
    (P : Measure G) [IsProbabilityMeasure P] (R : ℝ≥0∞) :
    distortionRate d P R ≤ distortionRate d (Measure.haarProbMeasure G) R := by
  have : SecondCountableTopology G := secondCountableTopology_of_isContinuousDistortion hd
  refine csInf_le_csInf (bddBelow_distortionRate_set hd P R)
    (nonempty_distortionRate_set hd hr (Measure.haarProbMeasure G) R) ?_
  rintro δ ⟨σ, hσ, hintσ, hfstσ, hδσ, hmiσ⟩
  let μ : Measure G := σ.map (fun p : G × G ↦ p.1 * p.2⁻¹)
  have hm : Measurable (fun p : G × G ↦ p.1 * p.2⁻¹) :=
    (continuous_fst.mul continuous_snd.inv).measurable
  have hμ_prob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  let invEquiv : G × G ≃ᵐ G × G :=
    { toFun p := (p.1, p.2⁻¹ * p.1)
      invFun p := (p.1, p.1 * p.2⁻¹)
      left_inv p := by ext <;> simp
      right_inv p := by ext <;> simp
      measurable_toFun :=
        measurable_fst.prodMk (continuous_snd.inv.mul continuous_fst).measurable
      measurable_invFun :=
        measurable_fst.prodMk (continuous_fst.mul continuous_snd.inv).measurable }
  let U := Measure.haarProbMeasure G
  let π : Measure (G × G) := (P.prod μ).map invEquiv
  have hπ_prob : IsProbabilityMeasure π :=
    (Measure.isProbabilityMeasure_map_iff invEquiv.measurable.aemeasurable).2 inferInstance
  have hπ_fst : π.fst = P := by
    dsimp only [π]
    rw [Measure.fst, Measure.map_map measurable_fst invEquiv.measurable]
    change (P.prod μ).map Prod.fst = P
    simp
  have hπ_dist : ∫ p, d p ∂π = δ := by
    dsimp only [π]
    rw [integral_map invEquiv.measurable.aemeasurable hd.continuous_d.aestronglyMeasurable]
    have hd_eq : (fun q : G × G ↦ d (invEquiv q)) = fun q : G × G ↦ d (q.2, 1) := by
      funext ⟨x, z⟩
      have h1 := (isRightInvariantDistortion_iff d).mp hr z 1 (z⁻¹ * x)
      simpa [invEquiv, mul_assoc] using h1
    rw [hd_eq]
    have hint_prod : Integrable (fun q : G × G ↦ d (q.2, 1)) (P.prod μ) :=
      (hd.continuous_d.comp (continuous_snd.prodMk
        continuous_const)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_prod _ hint_prod]
    dsimp only
    rw [integral_const]
    simp only [probReal_univ, one_smul]
    dsimp only [μ]
    have hcont : Continuous fun g : G ↦ d (g, 1) :=
      hd.continuous_d.comp (continuous_id.prodMk continuous_const)
    rw [integral_map hm.aemeasurable hcont.aestronglyMeasurable]
    have heq : (fun p : G × G ↦ d (p.1 * p.2⁻¹, 1)) = d :=
      funext fun p ↦ (eq_mul_inv_one_of_isRightInvariant hr p.1 p.2).symm
    rwa [heq]
  have hmap_PU : (P.prod U).map invEquiv = P.prod U := by
    classical
    refine (Measure.ext_prod fun {s t} hs ht ↦ ?_).symm
    rw [Measure.prod_prod, Measure.map_apply invEquiv.measurable (hs.prod ht),
      Measure.prod_apply ((hs.prod ht).preimage invEquiv.measurable)]
    have hfib : ∀ x : G, U (Prod.mk x ⁻¹' (invEquiv ⁻¹' (s ×ˢ t))) =
        s.indicator (fun _ ↦ U t) x := fun x ↦ by
      by_cases hx : x ∈ s
      · have hpre : Prod.mk x ⁻¹' (invEquiv ⁻¹' (s ×ˢ t)) =
            Inv.inv ⁻¹' ((fun z : G ↦ z * x) ⁻¹' t) := by
          ext z; simp [invEquiv, hx]
        rw [Set.indicator_of_mem hx, hpre, ← Measure.map_apply continuous_inv.measurable
            (ht.preimage (continuous_mul_const x).measurable),
          Measure.map_inv_eq_self, MeasureTheory.measure_preimage_mul_right]
      · have hpre : Prod.mk x ⁻¹' (invEquiv ⁻¹' (s ×ˢ t)) = ∅ := by
          ext z; simp [invEquiv, hx]
        rw [Set.indicator_of_notMem hx, hpre, measure_empty]
    rw [lintegral_congr hfib, lintegral_indicator hs, setLIntegral_const, mul_comm]
  have hmi_π : mutualInfo π ≤ klDiv μ U := by
    calc mutualInfo π ≤ klDiv π (P.prod U) :=
          (mutualInfo_le_klDiv_fst_prod π U).trans_eq (by rw [hπ_fst])
      _ = klDiv ((P.prod μ).map invEquiv) ((P.prod U).map invEquiv) := by rw [hmap_PU]
      _ = klDiv (P.prod μ) (P.prod U) := by
          refine le_antisymm (klDiv_map_le _ _ invEquiv.measurable) ?_
          have h := klDiv_map_le ((P.prod μ).map invEquiv) ((P.prod U).map invEquiv)
            invEquiv.symm.measurable
          rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h
      _ = klDiv μ U := by rw [klDiv_prod_eq_mutualInfo_add]; simp
  have hmap_UU : (U.prod σ.snd).map (diffEquivDR G) = U.prod σ.snd := by
    classical
    refine (Measure.ext_prod fun {s t} hs ht ↦ ?_).symm
    rw [Measure.prod_prod, Measure.map_apply (diffEquivDR G).measurable (hs.prod ht),
      Measure.prod_apply_symm ((hs.prod ht).preimage (diffEquivDR G).measurable)]
    have hfib : ∀ y : G, U ((fun x : G ↦ (x, y)) ⁻¹' ((diffEquivDR G) ⁻¹' (s ×ˢ t))) =
        t.indicator (fun _ ↦ U s) y := fun y ↦ by
      by_cases hy : y ∈ t
      · have hpre : (fun x : G ↦ (x, y)) ⁻¹' ((diffEquivDR G) ⁻¹' (s ×ˢ t)) =
            (fun x : G ↦ x * y⁻¹) ⁻¹' s := by
          ext x; simp [diffEquivDR, hy]
        rw [Set.indicator_of_mem hy, hpre, MeasureTheory.measure_preimage_mul_right]
      · have hpre : (fun x : G ↦ (x, y)) ⁻¹' ((diffEquivDR G) ⁻¹' (s ×ˢ t)) = ∅ := by
          ext x; simp [diffEquivDR, hy]
        rw [Set.indicator_of_notMem hy, hpre, measure_empty]
    rw [lintegral_congr hfib, lintegral_indicator ht, setLIntegral_const, mul_comm]
  have hkl_μ : klDiv μ U ≤ mutualInfo σ := by
    let ρ : Measure (G × G) := σ.map (diffEquivDR G)
    have hρ_prob : IsProbabilityMeasure ρ :=
      (Measure.isProbabilityMeasure_map_iff (diffEquivDR G).measurable.aemeasurable).2
        inferInstance
    have hρ_fst : ρ.fst = μ := by
      dsimp only [ρ, μ]
      rw [Measure.fst, Measure.map_map measurable_fst (diffEquivDR G).measurable]; rfl
    have hρ_snd : ρ.snd = σ.snd := by
      dsimp only [ρ]
      rw [Measure.snd, Measure.map_map measurable_snd (diffEquivDR G).measurable]; rfl
    have hkl_eq : klDiv σ (U.prod σ.snd) = klDiv ρ (U.prod σ.snd) := by
      conv_rhs => rw [← hmap_UU]
      exact (klDiv_map_measurableEquivDR σ (U.prod σ.snd) (diffEquivDR G)).symm
    calc klDiv μ U = klDiv ρ.fst U := by rw [hρ_fst]
      _ ≤ mutualInfo ρ + klDiv ρ.fst U := le_add_self
      _ = klDiv ρ (U.prod σ.snd) := by rw [← hρ_snd, klDiv_prod_snd_eq_mutualInfo_add]
      _ = klDiv σ (U.prod σ.snd) := hkl_eq.symm
      _ = mutualInfo σ := by rw [klDiv_prod_snd_eq_mutualInfo_add, hfstσ]; simp [U]
  exact ⟨π, hπ_prob, integrable_d_of_compact hd π, hπ_fst, hπ_dist, hmi_π.trans (hkl_μ.trans hmiσ)⟩

/-- Exact inversion `distortionRate d U (rateDistortion d U δ) = δ` for `δ ∈ (0, d_crit]`
(`compgr6.tex:576-578`). -/
theorem distortionRate_haarProbMeasure_rateDistortion [Nontrivial G] {d : G × G → ℝ}
    (hd : IsContinuousDistortion d) (hr : IsRightInvariantDistortion d)
    {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 (dCrit d)) :
    distortionRate d (Measure.haarProbMeasure G)
        (rateDistortion d (Measure.haarProbMeasure G) δ) = δ := by
  have : SecondCountableTopology G := secondCountableTopology_of_isContinuousDistortion hd
  have : MeasurableMul₂ G := ContinuousMul.measurableMul₂
  let U := Measure.haarProbMeasure G
  rcases eq_or_lt_of_le hδ.2 with rfl | hδ_lt
  · rw [rateDistortion_dCrit_eq_zero hd hr]
    refine le_antisymm (distortionRate_le_dCrit hd hr U 0) ?_
    refine le_csInf (nonempty_distortionRate_set hd hr U 0) ?_
    rintro δ' ⟨π, hπ, hint, hfst, rfl, hmi0⟩
    have hmi_eq : mutualInfo π = 0 := le_bot_iff.mp hmi0
    have hπ_prod : π = U.prod π.snd := by
      have h0 : π = π.fst.prod π.snd :=
        klDiv_eq_zero_iff.mp (by rw [← mutualInfo_def]; exact hmi_eq)
      rwa [hfst] at h0
    have hdist_eq : ∫ p, d p ∂π = dCrit d := by
      rw [hπ_prod, integral_prod _ (integrable_d_of_compact hd _)]
      have hcont : Continuous fun g : G ↦ d (g, 1) :=
        hd.continuous_d.comp (continuous_id.prodMk continuous_const)
      have houter : ∫ y, (∫ x, d (x, y) ∂U) ∂π.snd = dCrit d := by
        have hfix : ∀ y : G, ∫ x, d (x, y) ∂U = dCrit d := fun y ↦ by
          have hmap : Measure.map (fun x : G ↦ x * y⁻¹) U = U := by
            ext s hs
            rw [Measure.map_apply (continuous_mul_const y⁻¹).measurable hs,
              MeasureTheory.measure_preimage_mul_right]
          calc ∫ x, d (x, y) ∂U = ∫ x, d (x * y⁻¹, 1) ∂U := by
                congr 1; ext x; exact eq_mul_inv_one_of_isRightInvariant hr x y
            _ = ∫ g, d (g, 1) ∂(Measure.map (fun x : G ↦ x * y⁻¹) U) :=
                (integral_map (continuous_mul_const y⁻¹).measurable.aemeasurable
                  hcont.aestronglyMeasurable).symm
            _ = dCrit d := by rw [hmap, dCrit_def]
        simp_rw [hfix, integral_const, probReal_univ, one_smul]
      have hswap2 : ∫ x, (∫ y, d (x, y) ∂π.snd) ∂U =
          ∫ y, (∫ x, d (x, y) ∂U) ∂π.snd :=
        integral_integral_swap (integrable_d_of_compact hd _)
      rwa [hswap2]
    linarith
  · have hδ_Ioo : δ ∈ Set.Ioo 0 (dMax d) := ⟨hδ.1, hδ_lt.trans (dCrit_lt_dMax_of_nontrivial hd)⟩
    obtain ⟨β₀, hβ₀, hrate_eq⟩ := (rateDistortion_haarProbMeasure_eq_iSup hd hr hδ_Ioo).2.1
    have hβ₀_neg : β₀ < 0 := by
      by_contra hge
      push Not at hge
      have h1 : dCrit d ≤ gibbsDistortion d β₀ := by
        rw [← gibbsDistortion_zero]
        exact (strictMono_gibbsDistortion hd).monotone hge
      linarith
    have hub : distortionRate d U (rateDistortion d U δ) ≤ δ := by
      refine csInf_le (bddBelow_distortionRate_set hd U _) ?_
      let π : Measure (G × G) := ((gibbsMeasure d β₀).prod U).map (diffEquivDR G).symm
      have : IsProbabilityMeasure (gibbsMeasure d β₀) := isProbabilityMeasure_gibbsMeasure hd β₀
      have hprob : IsProbabilityMeasure π :=
        (Measure.isProbabilityMeasure_map_iff (diffEquivDR G).symm.measurable.aemeasurable).2
          inferInstance
      have hfst : π.fst = U := by
        dsimp only [π]
        rw [Measure.fst, Measure.map_map measurable_fst (diffEquivDR G).symm.measurable]
        have hm : (Prod.fst ∘ (diffEquivDR G).symm : G × G → G) = fun p ↦ p.1 * p.2 := by
          ext p; simp [diffEquivDR]
        rw [hm]
        exact mconv_haarProbMeasure_right (gibbsMeasure d β₀)
      have hsnd : π.snd = U := by
        dsimp only [π]
        rw [Measure.snd, Measure.map_map measurable_snd (diffEquivDR G).symm.measurable]
        have hm : (Prod.snd ∘ (diffEquivDR G).symm : G × G → G) = Prod.snd := by
          ext p; simp [diffEquivDR]
        rw [hm, Measure.map_snd_prod, measure_univ, one_smul]
      have hdist : ∫ p, d p ∂π = δ := by
        dsimp only [π]
        rw [integral_map (diffEquivDR G).symm.measurable.aemeasurable
            hd.continuous_d.aestronglyMeasurable]
        have hd_eq : (fun q : G × G ↦ d ((diffEquivDR G).symm q)) = fun q : G × G ↦ d (q.1, 1) := by
          funext ⟨z, y⟩
          have h1 := (isRightInvariantDistortion_iff d).mp hr z 1 y
          simpa [diffEquivDR] using h1
        rw [hd_eq]
        have hint_prod : Integrable (fun q : G × G ↦ d (q.1, 1)) ((gibbsMeasure d β₀).prod U) :=
          (hd.continuous_d.comp (continuous_fst.prodMk
            continuous_const)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        rw [integral_prod _ hint_prod]
        simpa [integral_const, gibbsDistortion_def] using hβ₀
      have hmap_UU : (U.prod U).map (diffEquivDR G) = U.prod U := by
        classical
        refine (Measure.ext_prod fun {s t} hs ht ↦ ?_).symm
        rw [Measure.prod_prod, Measure.map_apply (diffEquivDR G).measurable (hs.prod ht),
          Measure.prod_apply_symm ((hs.prod ht).preimage (diffEquivDR G).measurable)]
        have hfib : ∀ y : G, U ((fun x : G ↦ (x, y)) ⁻¹' ((diffEquivDR G) ⁻¹' (s ×ˢ t))) =
            t.indicator (fun _ ↦ U s) y := fun y ↦ by
          by_cases hy : y ∈ t
          · have hpre : (fun x : G ↦ (x, y)) ⁻¹' ((diffEquivDR G) ⁻¹' (s ×ˢ t)) =
                (fun x : G ↦ x * y⁻¹) ⁻¹' s := by
              ext x; simp [diffEquivDR, hy]
            rw [Set.indicator_of_mem hy, hpre, MeasureTheory.measure_preimage_mul_right]
          · have hpre : (fun x : G ↦ (x, y)) ⁻¹' ((diffEquivDR G) ⁻¹' (s ×ˢ t)) = ∅ := by
              ext x; simp [diffEquivDR, hy]
            rw [Set.indicator_of_notMem hy, hpre, measure_empty]
        rw [lintegral_congr hfib, lintegral_indicator ht, setLIntegral_const, mul_comm]
      have hsymm : (U.prod U).map (diffEquivDR G).symm = U.prod U := by
        conv_lhs => rw [← hmap_UU]
        rw [MeasurableEquiv.map_symm_map]
      have hmi : mutualInfo π = klDiv (gibbsMeasure d β₀) U := by
        rw [mutualInfo_def, hfst, hsnd, ← hsymm]
        have hmap_eq : klDiv (((gibbsMeasure d β₀).prod U).map (diffEquivDR G).symm)
            ((U.prod U).map (diffEquivDR G).symm) =
            klDiv ((gibbsMeasure d β₀).prod U) (U.prod U) :=
          klDiv_map_measurableEquivDR ((gibbsMeasure d β₀).prod U) (U.prod U) (diffEquivDR G).symm
        rw [hmap_eq, klDiv_prod_eq_mutualInfo_add]
        simp [U]
      exact ⟨π, hprob, integrable_d_of_compact hd π, hfst, hdist, hmi.le.trans hrate_eq.ge⟩
    have hlb : δ ≤ distortionRate d U (rateDistortion d U δ) := by
      refine le_csInf (nonempty_distortionRate_set hd hr U _) ?_
      rintro δ' ⟨π, hπ, hint, hfst, rfl, hmi_le⟩
      have hrate_le_mi : rateDistortion d U (∫ p, d p ∂π) ≤ mutualInfo π :=
        rateDistortion_le_mutualInfo hint hfst rfl
      have hdv : ENNReal.ofReal (β₀ * (∫ p, d p ∂π) - Real.log (partitionFun d β₀)) ≤
          mutualInfo π := by
        have hmu : IsProbabilityMeasure (π.map (fun p : G × G ↦ p.1 * p.2⁻¹)) :=
          (Measure.isProbabilityMeasure_map_iff
            (continuous_fst.mul continuous_snd.inv).measurable.aemeasurable).2 inferInstance
        let μ := π.map (fun p : G × G ↦ p.1 * p.2⁻¹)
        have hdist_μ : ∫ g, d (g, 1) ∂μ = ∫ p, d p ∂π := by
          have hm : Measurable (fun p : G × G ↦ p.1 * p.2⁻¹) :=
            (continuous_fst.mul continuous_snd.inv).measurable
          have hcont : Continuous fun g : G ↦ d (g, 1) :=
            hd.continuous_d.comp (continuous_id.prodMk continuous_const)
          rw [integral_map hm.aemeasurable hcont.aestronglyMeasurable]
          congr 1; ext p; exact (eq_mul_inv_one_of_isRightInvariant hr p.1 p.2).symm
        have hdv0 := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv (μ := μ) (ν := U)
          (f := fun g : G ↦ β₀ * d (g, 1)) ((integrable_d_one hd μ).const_mul β₀)
          (integrable_exp_mul_d_one hd β₀)
        rw [integral_const_mul, hdist_μ, ← partitionFun_def] at hdv0
        have hmap_UU : (U.prod π.snd).map (diffEquivDR G) = U.prod π.snd := by
          classical
          refine (Measure.ext_prod fun {s t} hs ht ↦ ?_).symm
          rw [Measure.prod_prod, Measure.map_apply (diffEquivDR G).measurable (hs.prod ht),
            Measure.prod_apply_symm ((hs.prod ht).preimage (diffEquivDR G).measurable)]
          have hfib : ∀ y : G, U ((fun x : G ↦ (x, y)) ⁻¹' ((diffEquivDR G) ⁻¹' (s ×ˢ t))) =
              t.indicator (fun _ ↦ U s) y := fun y ↦ by
            by_cases hy : y ∈ t
            · have hpre : (fun x : G ↦ (x, y)) ⁻¹' ((diffEquivDR G) ⁻¹' (s ×ˢ t)) =
                  (fun x : G ↦ x * y⁻¹) ⁻¹' s := by
                ext x; simp [diffEquivDR, hy]
              rw [Set.indicator_of_mem hy, hpre, MeasureTheory.measure_preimage_mul_right]
            · have hpre : (fun x : G ↦ (x, y)) ⁻¹' ((diffEquivDR G) ⁻¹' (s ×ˢ t)) = ∅ := by
                ext x; simp [diffEquivDR, hy]
              rw [Set.indicator_of_notMem hy, hpre, measure_empty]
          rw [lintegral_congr hfib, lintegral_indicator ht, setLIntegral_const, mul_comm]
        let ρ := π.map (diffEquivDR G)
        have hρ_prob : IsProbabilityMeasure ρ :=
          (Measure.isProbabilityMeasure_map_iff (diffEquivDR G).measurable.aemeasurable).2
            inferInstance
        have hρ_fst : ρ.fst = μ := by
          dsimp only [ρ, μ]
          rw [Measure.fst, Measure.map_map measurable_fst (diffEquivDR G).measurable]; rfl
        have hρ_snd : ρ.snd = π.snd := by
          dsimp only [ρ]
          rw [Measure.snd, Measure.map_map measurable_snd (diffEquivDR G).measurable]; rfl
        have hkl_μ : klDiv μ U ≤ mutualInfo π := by
          have hkl_eq : klDiv π (U.prod π.snd) = klDiv ρ (U.prod π.snd) := by
            conv_rhs => rw [← hmap_UU]
            exact (klDiv_map_measurableEquivDR π (U.prod π.snd) (diffEquivDR G)).symm
          calc klDiv μ U = klDiv ρ.fst U := by rw [hρ_fst]
            _ ≤ mutualInfo ρ + klDiv ρ.fst U := le_add_self
            _ = klDiv ρ (U.prod π.snd) := by rw [← hρ_snd, klDiv_prod_snd_eq_mutualInfo_add]
            _ = klDiv π (U.prod π.snd) := hkl_eq.symm
            _ = mutualInfo π := by rw [klDiv_prod_snd_eq_mutualInfo_add, hfst]; simp [U]
        exact hdv0.trans hkl_μ
      have hfin_rate : rateDistortion d U δ ≠ ⊤ :=
        (rateDistortion_haarProbMeasure_eq_iSup hd hr hδ_Ioo).1
      have hmi_fin : mutualInfo π ≠ ⊤ := ne_top_of_le_ne_top hfin_rate hmi_le
      have hdv_r := (ENNReal.ofReal_le_iff_le_toReal hmi_fin).mp hdv
      have hle_r := ENNReal.toReal_mono hfin_rate hmi_le
      have hrate_r : (rateDistortion d U δ).toReal =
          β₀ * δ - Real.log (partitionFun d β₀) := by
        rw [hrate_eq, toReal_klDiv_gibbsMeasure hd β₀, hβ₀]
      nlinarith
    exact le_antisymm hub hlb

end DistortionRateFunction

/-! ### 4. Theorem 13: Distortion-Rate Comparison (Eq. (8), `compgr6.tex:581-623`) -/

section TheoremInverse

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

private lemma distortionRate_left_sub_le {d : G × G → ℝ}
    (hd : IsContinuousDistortion d) (hr : IsRightInvariantDistortion d)
    {f₁ : ℝ → ℝ} (hf1c : Continuous f₁) (hf1m : Monotone f₁) (hf10 : f₁ 0 = 0)
    (hf1nn : ∀ t, 0 ≤ f₁ t) (hbound : ∀ x y z : G, |d (z, y) - d (x, y)| ≤ f₁ (d (x, z)))
    (P : ProbabilityMeasure G) (R : ℝ≥0∞) :
    let f₂ : ℝ → ℝ := fun t ↦ f₁ (Real.sqrt (max 0 t)) + f₁ (dMax d) * Real.sqrt (max 0 t)
    distortionRate d (Measure.haarProbMeasure G) R -
        f₂ (distortionOT d P ⟨Measure.haarProbMeasure G, inferInstance⟩) ≤
      distortionRate d P.toMeasure R := by
  intro f₂
  have : SecondCountableTopology G := secondCountableTopology_of_isContinuousDistortion hd
  have : StandardBorelSpace G := standardBorelSpace_of_isContinuousDistortion hd
  let U := Measure.haarProbMeasure G
  let UP : ProbabilityMeasure G := ⟨U, inferInstance⟩
  obtain ⟨σopt, -, hintσ⟩ := exists_optimal_coupling_distortionOT hd P UP
  let σ : Measure (G × G) := (σopt : ProbabilityMeasure (G × G)).toMeasure
  have hσ_fst : σ.fst = P.toMeasure := σopt.2.fst_eq
  have hσ_snd : σ.snd = U := σopt.2.snd_eq
  let κ : Kernel G G := σ.condKernel
  have hκ_comp : κ ∘ₘ P.toMeasure = U := by
    rw [← hσ_fst, ← Measure.snd_compProd, σ.disintegrate κ, hσ_snd]
  refine le_csInf (nonempty_distortionRate_set hd hr P.toMeasure R) ?_
  rintro δ ⟨π, hπ, hintπ, hfstπ, rfl, hmiπ⟩
  let π_swap : Measure (G × G) := π.map Prod.swap
  have hπ_swap_prob : IsProbabilityMeasure π_swap :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  have hπ_swap_fst : π_swap.fst = π.snd := by
    dsimp only [π_swap]; rw [Measure.fst, Measure.map_map measurable_fst measurable_swap]; rfl
  have hπ_swap_snd : π_swap.snd = σ.fst := by
    dsimp only [π_swap]; rw [Measure.snd, Measure.map_map measurable_snd measurable_swap]
    rw [hσ_fst]; exact hfstπ
  let γ : Measure (G × G × G) := MeasureTheory.Measure.glue π_swap κ
  have hγ_12 : γ.map (Prod.map id Prod.fst) = π_swap :=
    MeasureTheory.Measure.map_prodMap_id_fst_glue π_swap κ
  have hγ_23 : γ.snd = σ := MeasureTheory.Measure.snd_glue_condKernel π_swap σ hπ_swap_snd
  let m13 : G × G × G → G × G := fun q ↦ (q.1, q.2.2)
  let m31 : G × G × G → G × G := fun q ↦ (q.2.2, q.1)
  have hm13 : Measurable m13 := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hm31 : Measurable m31 := (measurable_snd.comp measurable_snd).prodMk measurable_fst
  let τ : Measure (G × G) := γ.map m31
  have hτ_prob : IsProbabilityMeasure τ :=
    (Measure.isProbabilityMeasure_map_iff hm31.aemeasurable).2 inferInstance
  have hτ_fst : τ.fst = U := by
    dsimp only [τ, m31]
    rw [Measure.fst, Measure.map_map measurable_fst hm31,
      show Prod.fst ∘ m31 = Prod.snd ∘ Prod.snd from rfl,
      ← Measure.map_map measurable_snd measurable_snd, ← Measure.snd, ← Measure.snd, hγ_23,
      hσ_snd]
  have hτ_snd : τ.snd = π.snd := by
    dsimp only [τ, m31]
    rw [Measure.snd, Measure.map_map measurable_snd hm31,
      show Prod.snd ∘ m31 = Prod.fst from rfl,
      show γ.map Prod.fst = (γ.map (Prod.map id Prod.fst)).map Prod.fst from by
        rw [Measure.map_map measurable_fst (measurable_id.prodMap measurable_fst)]; rfl,
      hγ_12, ← Measure.fst, hπ_swap_fst]
  have hmap_13 : γ.map m13 = (Kernel.id ∥ₖ κ) ∘ₘ π_swap := by
    ext s hs
    rw [Measure.map_apply hm13 hs, MeasureTheory.Measure.glue_apply _ _ (hs.preimage hm13),
      Measure.bind_apply hs (Kernel.aemeasurable _)]
    congr 1 with w
    rw [Kernel.parallelComp_apply, Kernel.id_apply, Measure.prod_apply hs,
      lintegral_dirac' _ (measurable_measure_prodMk_left hs)]
    rfl
  have hτ_swap : τ.map Prod.swap = (Kernel.id ∥ₖ κ) ∘ₘ π_swap := by
    dsimp only [τ]
    rw [Measure.map_map measurable_swap hm31]
    exact hmap_13
  have hprod_eq : (Kernel.id ∥ₖ κ) ∘ₘ (π_swap.fst.prod P.toMeasure) = π_swap.fst.prod U := by
    rw [Measure.parallelComp_comp_prod, Measure.id_comp, hκ_comp]
  have hmi_τ : mutualInfo τ ≤ R := by
    have hswap_fst : (τ.map Prod.swap).fst = π_swap.fst := by
      rw [Measure.fst, Measure.map_map measurable_fst measurable_swap]
      change τ.snd = π_swap.fst
      rw [hτ_snd, hπ_swap_fst]
    have hswap_snd : (τ.map Prod.swap).snd = U := by
      rw [Measure.snd, Measure.map_map measurable_snd measurable_swap]
      change τ.fst = U
      exact hτ_fst
    have hmi_le : mutualInfo τ ≤ mutualInfo π := by
      calc mutualInfo τ
          = mutualInfo (τ.map Prod.swap) := (mutualInfo_map_swap τ).symm
        _ = klDiv ((Kernel.id ∥ₖ κ) ∘ₘ π_swap)
              ((Kernel.id ∥ₖ κ) ∘ₘ (π_swap.fst.prod P.toMeasure)) := by
            rw [mutualInfo_def, hprod_eq, ← hτ_swap, hswap_fst, hswap_snd]
        _ ≤ klDiv π_swap (π_swap.fst.prod P.toMeasure) :=
            klDiv_comp_right_le π_swap (π_swap.fst.prod P.toMeasure) (Kernel.id ∥ₖ κ)
        _ = mutualInfo π := by
            rw [← hσ_fst, ← hπ_swap_snd, ← mutualInfo_def, mutualInfo_map_swap]
    exact hmi_le.trans hmiπ
  have hDR_le : distortionRate d U R ≤ ∫ p, d p ∂τ :=
    csInf_le (bddBelow_distortionRate_set hd U R)
      ⟨τ, hτ_prob, integrable_d_of_compact hd τ, hτ_fst, rfl, hmi_τ⟩
  have hτ_int : ∫ p, d p ∂τ = ∫ q : G × G × G, d (q.2.2, q.1) ∂γ := by
    dsimp only [τ, m31]
    exact integral_map hm31.aemeasurable hd.continuous_d.aestronglyMeasurable
  have hπ_int : ∫ p, d p ∂π = ∫ q : G × G × G, d (q.2.1, q.1) ∂γ := by
    have h1 : (fun q : G × G × G ↦ d (q.2.1, q.1)) =
        fun q ↦ (d ∘ Prod.swap) (Prod.map id Prod.fst q) := rfl
    rw [h1, ← integral_map (measurable_id.prodMap measurable_fst).aemeasurable
        (hd.continuous_d.comp continuous_swap).aestronglyMeasurable, hγ_12]
    dsimp only [π_swap]
    rw [integral_map measurable_swap.aemeasurable
        (hd.continuous_d.comp continuous_swap).aestronglyMeasurable]
    rfl
  have hσ_int : ∫ q : G × G × G, d (q.2.1, q.2.2) ∂γ = distortionOT d P UP := by
    have h1 : (fun q : G × G × G ↦ d (q.2.1, q.2.2)) = fun q ↦ d (Prod.snd q) := rfl
    rw [h1, ← integral_map measurable_snd.aemeasurable hd.continuous_d.aestronglyMeasurable,
      ← Measure.snd, hγ_23]
    exact hintσ
  have hint1 : Integrable (fun q : G × G × G ↦ d (q.2.2, q.1)) γ :=
    (hd.continuous_d.comp (continuous_snd.snd.prodMk
      continuous_fst)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun q : G × G × G ↦ d (q.2.1, q.1)) γ :=
    (hd.continuous_d.comp (continuous_snd.fst.prodMk
      continuous_fst)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let ψ : G × G × G → ℝ := fun q ↦ d (q.2.1, q.2.2)
  have hψc : Continuous ψ := hd.continuous_d.comp (continuous_snd.fst.prodMk continuous_snd.snd)
  have hfψint : Integrable (fun q : G × G × G ↦ f₁ (ψ q)) γ :=
    (hf1c.comp hψc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdiff : ∫ q : G × G × G, d (q.2.2, q.1) ∂γ - ∫ q : G × G × G, d (q.2.1, q.1) ∂γ ≤
      ∫ q : G × G × G, f₁ (ψ q) ∂γ := by
    rw [← integral_sub hint1 hint2]
    refine integral_mono (hint1.sub hint2) hfψint fun q ↦ ?_
    exact (le_abs_self _).trans (hbound q.2.1 q.1 q.2.2)
  let u : ℝ := ∫ q : G × G × G, ψ q ∂γ
  have hu_eq : u = distortionOT d P UP := hσ_int
  have hu_nn : 0 ≤ u := integral_nonneg fun q ↦ hd.nonneg q.2.1 q.2.2
  have hf2_int : ∫ q : G × G × G, f₁ (ψ q) ∂γ ≤ f₂ (distortionOT d P UP) := by
    rw [← hu_eq]
    dsimp only [f₂]
    rw [max_eq_right hu_nn]
    rcases eq_or_lt_of_le hu_nn with hu0 | hu_pos
    · have hψint : Integrable ψ γ :=
        hψc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hae : ψ =ᵐ[γ] 0 := (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun q : G × G × G ↦ hd.nonneg q.2.1 q.2.2) hψint).mp hu0.symm
      have hae_f : (fun q ↦ f₁ (ψ q)) =ᵐ[γ] fun _ ↦ 0 := by
        filter_upwards [hae] with q hq; simp [hq, hf10]
      rw [integral_congr_ae hae_f, integral_zero, ← hu0, Real.sqrt_zero, hf10, mul_zero, add_zero]
    · set δu : ℝ := Real.sqrt u
      have hδu_pos : 0 < δu := Real.sqrt_pos.mpr hu_pos
      let M₁ : ℝ := f₁ (dMax d)
      have hM₁_nn : 0 ≤ M₁ := hf1nn _
      have hpt : ∀ q : G × G × G, f₁ (ψ q) ≤ f₁ δu + (M₁ / δu) * ψ q := fun q ↦ by
        by_cases hq : ψ q ≤ δu
        · exact (hf1m hq).trans (le_add_of_nonneg_right
            (mul_nonneg (div_nonneg hM₁_nn hδu_pos.le) (hd.nonneg q.2.1 q.2.2)))
        · push Not at hq
          have h1 : 1 ≤ ψ q / δu := (one_le_div hδu_pos).mpr hq.le
          have hle1 : f₁ (ψ q) ≤ M₁ := hf1m (le_dMax hd q.2.1 q.2.2)
          have hle2 : M₁ ≤ (M₁ / δu) * ψ q := by
            calc M₁ = M₁ * 1 := (mul_one M₁).symm
              _ ≤ M₁ * (ψ q / δu) := mul_le_mul_of_nonneg_left h1 hM₁_nn
              _ = (M₁ / δu) * ψ q := by ring
          exact (hle1.trans hle2).trans (le_add_of_nonneg_left (hf1nn δu))
      have hψint : Integrable ψ γ :=
        hψc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      calc ∫ q, f₁ (ψ q) ∂γ
          ≤ ∫ q, (f₁ δu + (M₁ / δu) * ψ q) ∂γ :=
            integral_mono hfψint ((integrable_const _).add (hψint.const_mul _)) hpt
        _ = f₁ δu + (M₁ / δu) * u := by
            rw [integral_add (integrable_const _) (hψint.const_mul _), integral_const,
              probReal_univ, one_smul, integral_const_mul]
        _ = f₁ δu + M₁ * δu := by
            have hsq : δu * δu = u := Real.mul_self_sqrt hu_nn
            rw [← hsq]
            field_simp [hδu_pos.ne']
  linarith

/-- **Theorem 13 (Eq. (8), `compgr6.tex:581-623`)**:
there exists a continuous monotone increasing function `f₂ : ℝ → ℝ` with `f₂ 0 = 0` and `0 ≤ f₂`
such that for every probability measure `P` on `G` and every rate `R : ℝ≥0∞`,
`distortionRate d U R - f₂ (distortionOT d P U) ≤ distortionRate d P R ≤ distortionRate d U R`. -/
theorem distortionRate_inverse_bounds {d : G × G → ℝ}
    (hd : IsContinuousDistortion d) (hr : IsRightInvariantDistortion d) :
    ∃ f₂ : ℝ → ℝ, Continuous f₂ ∧ Monotone f₂ ∧ f₂ 0 = 0 ∧ (∀ t : ℝ, 0 ≤ f₂ t) ∧
      ∀ (P : ProbabilityMeasure G) (R : ℝ≥0∞),
        distortionRate d (Measure.haarProbMeasure G) R -
            f₂ (distortionOT d P ⟨Measure.haarProbMeasure G, inferInstance⟩) ≤
          distortionRate d P.toMeasure R ∧
        distortionRate d P.toMeasure R ≤
          distortionRate d (Measure.haarProbMeasure G) R := by
  obtain ⟨f₁, hf1c, hf1m, hf10, hf1nn, hbound⟩ := lemmaUnif_repaired hd
  let M₁ : ℝ := f₁ (dMax d)
  let f₂ : ℝ → ℝ := fun t ↦ f₁ (Real.sqrt (max 0 t)) + M₁ * Real.sqrt (max 0 t)
  refine ⟨f₂, ?_, ?_, ?_, ?_, fun P R ↦ ?_⟩
  · exact (hf1c.comp (Real.continuous_sqrt.comp (continuous_const.max continuous_id))).add
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.max continuous_id)))
  · intro a b hab
    have hsqrt : Real.sqrt (max 0 a) ≤ Real.sqrt (max 0 b) :=
      Real.sqrt_le_sqrt (max_le_max_left 0 hab)
    exact add_le_add (hf1m hsqrt) (mul_le_mul_of_nonneg_left hsqrt (hf1nn _))
  · simp [f₂, hf10]
  · intro t
    exact add_nonneg (hf1nn _) (mul_nonneg (hf1nn _) (Real.sqrt_nonneg _))
  · exact ⟨distortionRate_left_sub_le hd hr hf1c hf1m hf10 hf1nn
        (fun x y z ↦ (hbound z y x).1) P R,
      distortionRate_le_haarProbMeasure hd hr P.toMeasure R⟩

/-- Corollary of Theorem 13 specialized at `R = rateDistortion d U δ` for
`δ ∈ Set.Ioc 0 (dCrit d)` (Eq. (8), `compgr6.tex:584-588`). -/
theorem distortionRate_inverse_bounds_le_dCrit [Nontrivial G] {d : G × G → ℝ}
    (hd : IsContinuousDistortion d) (hr : IsRightInvariantDistortion d) :
    ∃ f₂ : ℝ → ℝ, Continuous f₂ ∧ Monotone f₂ ∧ f₂ 0 = 0 ∧ (∀ t : ℝ, 0 ≤ f₂ t) ∧
      ∀ (P : ProbabilityMeasure G) {δ : ℝ}, δ ∈ Set.Ioc 0 (dCrit d) →
        δ - f₂ (distortionOT d P ⟨Measure.haarProbMeasure G, inferInstance⟩) ≤
          distortionRate d P.toMeasure (rateDistortion d (Measure.haarProbMeasure G) δ) ∧
        distortionRate d P.toMeasure (rateDistortion d (Measure.haarProbMeasure G) δ) ≤ δ := by
  obtain ⟨f₂, hf2c, hf2m, hf20, hf2nn, hinv⟩ := distortionRate_inverse_bounds hd hr
  refine ⟨f₂, hf2c, hf2m, hf20, hf2nn, fun P {δ} hδ ↦ ?_⟩
  have h1 := hinv P (rateDistortion d (Measure.haarProbMeasure G) δ)
  rwa [distortionRate_haarProbMeasure_rateDistortion hd hr hδ] at h1

end TheoremInverse

end Papers.arxiv_0901_0015
