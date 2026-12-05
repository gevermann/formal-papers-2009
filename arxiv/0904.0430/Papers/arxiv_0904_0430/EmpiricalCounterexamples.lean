module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elmar Diederichs, Anatoli Juditsky,
   Vladimir Spokoiny, Christof Schuette, "Sparse NonGaussian Component Analysis",
   arXiv:0904.0430 (v1), https://arxiv.org/abs/0904.0430. Public domain dedication under CC Public
   Domain (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_0904_0430.Algorithms
public import Papers.arxiv_0904_0430.EmpiricalProcess
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Sharpness Counterexamples for NGCA Empirical Concentration and Sampling

This module formalizes counterexamples demonstrating the necessity of uniform boundedness and
positive scale-parameter bounds (`λ > 0`) in Lemma 1 and Theorem 2 of `arXiv:0904.0430v1`, together
with the i.i.d. uniform cube direction alignment bound and counterexample for Appendix C, under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-0904.0430».exists_heavyNGCA_not_integrable_exp` — smooth `L²` function under
  Model (A) with `Var[g] ≤ 1` whose centered exponential moment diverges for every `λ > 0`.
* `Papers.«arxiv-0904.0430».exists_bounded_unit_variance_mgf_gt` — bounded centered unit-variance
  random variable violating the sub-Gaussian quadratic MGF bound when `λ > λ*`.
* `Papers.«arxiv-0904.0430».not_bddBelow_deltaN_unconstrained` — unboundedness below of the `δ_N`
  objective when negative `λ` are permitted.
* `Papers.«arxiv-0904.0430».lemma1_tail_fails_of_neg_lam` — failure of the Lemma 1 tail bound for
  `λ < 0`.
* `Papers.«arxiv-0904.0430».uniformCubeMeasure`,
  `Papers.«arxiv-0904.0430».prob_abs_normalizeDirection_coord_ge_le`, and
  `Papers.«arxiv-0904.0430».uniformCubeMeasure_prob_lt_inv_sqrt_of_d25` — product uniform measure
  `U[-1, 1]^d` built from `TauCeti.Probability.uniformMeasure (-1) 1`, sharp `(τ² d)⁻¹` alignment
  bound for normalized directions, and `d = 25` counterexample to the `(√d)⁻¹` identity in
  Appendix C (line 1908).

## Source correspondence

* `arXiv:0904.0430v1`, Appendix B.1, Lemma 1 and Section 2.2, Theorem 2: sharpness counterexamples
  for uniform envelope hypotheses and `λ > 0` range guards.
* `arXiv:0904.0430v1`, Appendix C, Choice of parameters (i) (lines 1903–1909): `uniformCubeMeasure`,
  `prob_abs_normalizeDirection_coord_ge_le`, `uniformCubeMeasure_prob_lt_inv_sqrt_of_d25`.

## Formalization notes

* In `arXiv:0904.0430v1`, second-moment bounds alone do not yield exponential concentration without
  uniform envelope hypotheses (`exists_heavyNGCA_not_integrable_exp`,
  `exists_bounded_unit_variance_mgf_gt`), `λ ≤ λ*_1 √N` requires positivity `λ > 0`
  (`not_bddBelow_deltaN_unconstrained`, `lemma1_tail_fails_of_neg_lam`), and for i.i.d.
  `ω_i ~ U[-1, 1]` normalized to unit length, `P(|⟨normalizeDirection ω, e_1⟩| ≥ 0.5) ≤ 4 / d`
  rather than `= (√d)⁻¹` (`uniformCubeMeasure_prob_lt_inv_sqrt_of_d25`). See
  `Papers/arxiv-0904.0430/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real InnerProductSpace
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Gradient Matrix

namespace Papers.arxiv_0904_0430

/-! ### 5. Sharpness Counterexamples for Boundedness and Range Hypotheses -/

/-- Without uniform boundedness `|g(x)| ≤ M`, there exists a valid non-Gaussian NGCA measure
(`isNGCADensity_modelA_fin2`) and a smooth `L²` function `g` with `Var[g] ≤ 1` whose centered
exponential moment `𝔼[exp(λ (g(X) - 𝔼[g(X)]))]` diverges for every `λ > 0`. -/
theorem exists_heavyNGCA_not_integrable_exp :
    let μ := ngcaMeasure (1 : Matrix (Fin 2) (Fin 2) ℝ) modelAT modelAQ
    IsNGCADensity (1 : Matrix (Fin 2) (Fin 2) ℝ) modelAT modelAQ ∧
    ∃ g : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ ⊤ g ∧
      MemLp g 2 μ ∧ ProbabilityTheory.variance g μ ≤ 1 ∧
      ∀ lam > 0, ¬ Integrable (fun x ↦ Real.exp (lam * (g x - ∫ y, g y ∂μ))) μ := by
  intro μ
  let hngca := isNGCADensity_modelA_fin2
  let _ : IsProbabilityMeasure μ := hngca.isProbabilityMeasure
  refine ⟨hngca, ?_⟩
  let g₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.exp (x 0 ^ 2 / 8)
  have hg₀_cd : ContDiff ℝ ⊤ g₀ := Real.contDiff_exp.comp
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).div_const 8)
  have hg₀_sq_int : Integrable (fun x ↦ g₀ x ^ 2) μ := by
    dsimp only [μ]
    rw [ngcaMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
      hngca.continuous_ngcaDensity.measurable.aemeasurable
      (ae_of_all _ hngca.ngcaDensity_nonneg)]
    let S4 : Matrix (Fin 2) (Fin 2) ℝ := (4 : ℝ) • 1
    have hS4_pd : S4.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 4)
    have hS4_int : Integrable (TauCeti.Probability.multivariateGaussianPDFReal 0 S4) volume := by
      have hd_eq : ProbabilityTheory.multivariateGaussian 0 S4 = volume.withDensity
          (fun x ↦ ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal 0 S4 x)) := by
        rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS4_pd 0,
          TauCeti.Probability.multivariateGaussianPDF_def]
      exact TauCeti.Probability.integrable_of_eq_withDensity hd_eq
        (TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 S4).aemeasurable
        (ae_of_all volume (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 S4))
    have hdet4 : S4.det = 16 := by simp [S4]; norm_num
    have hinv4 : ∀ x : EuclideanSpace ℝ (Fin 2),
        ⟪x, S4⁻¹.toEuclideanLin x⟫ = ‖x‖ ^ 2 / 4 := fun x ↦ by
      have hS4_inv : S4⁻¹ = (4⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        refine Matrix.inv_eq_right_inv ?_
        ext i j; simp only [S4, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> norm_num
      rw [hS4_inv, map_smul, LinearMap.smul_apply, Matrix.toLpLin_one,
        LinearMap.id_apply, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
    set K4 := 4 * Real.exp (18 - 9 / 2)
    refine (hS4_int.const_mul K4).mono'
      (hngca.continuous_ngcaDensity.aestronglyMeasurable.mul
        (hg₀_cd.continuous.pow 2).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_of_nonneg (hngca.ngcaDensity_nonneg x),
      abs_of_nonneg (sq_nonneg _), ngcaDensity_apply, modelAQ_apply,
      TauCeti.Probability.multivariateGaussianPDFReal_def,
      TauCeti.Probability.multivariateGaussianPDFReal_def]
    simp only [Fintype.card_fin, Nat.cast_ofNat, sub_zero, inv_one,
      Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq, Matrix.det_one,
      Real.one_rpow, mul_one, hdet4, hinv4]
    have hdet_rpow : (16 : ℝ) ^ (-(1 : ℝ) / 2) = 4⁻¹ := by
      rw [show (16 : ℝ) = 4 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hdet_rpow]
    have hx0_le : x 0 ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      linarith [sq_nonneg ‖x 1‖]
    have hxm : (modelAT.toEuclideanLin x) 0 = x 0 := by
      have hlp : (modelAT.toEuclideanLin x).ofLp = modelAT.mulVec x.ofLp :=
        Matrix.ofLp_toLpLin 2 2 modelAT x
      change (modelAT.toEuclideanLin x).ofLp 0 = x.ofLp 0
      rw [hlp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp [modelAT_apply]
    rw [hxm]
    have hcosh : Real.cosh (3 * x 0) ≤ Real.exp (3 * |x 0|) := by
      rw [Real.cosh_eq]
      have h1 : Real.exp (3 * x 0) ≤ Real.exp (3 * |x 0|) :=
        Real.exp_le_exp.mpr (by linarith [le_abs_self (x 0)])
      have h2 : Real.exp (-(3 * x 0)) ≤ Real.exp (3 * |x 0|) :=
        Real.exp_le_exp.mpr (by linarith [neg_le_abs (x 0)])
      linarith
    have hsq_exp : g₀ x ^ 2 = Real.exp (x 0 ^ 2 / 4) := by
      simp only [g₀, ← Real.exp_nat_mul]; congr 1; ring
    rw [hsq_exp]
    have hprod_le : Real.exp (-‖x‖ ^ 2 / 2) * (Real.exp (-9 / 2) * Real.cosh (3 * x 0)) *
        Real.exp (x 0 ^ 2 / 4) ≤
        Real.exp (18 - 9 / 2) * Real.exp (-(‖x‖ ^ 2 / 4) / 2) := by
      calc Real.exp (-‖x‖ ^ 2 / 2) * (Real.exp (-9 / 2) * Real.cosh (3 * x 0)) *
            Real.exp (x 0 ^ 2 / 4)
          ≤ Real.exp (-‖x‖ ^ 2 / 2) * (Real.exp (-9 / 2) * Real.exp (3 * |x 0|)) *
              Real.exp (x 0 ^ 2 / 4) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hcosh (Real.exp_pos _).le)
                (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = Real.exp (-‖x‖ ^ 2 / 2 - 9 / 2 + 3 * |x 0| + x 0 ^ 2 / 4) := by
            simp only [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp ((18 - 9 / 2) + -(‖x‖ ^ 2 / 4) / 2) := by
            refine Real.exp_le_exp.mpr ?_
            have hcmp : 0 ≤ (|x 0| / 2 - 6) ^ 2 := sq_nonneg _
            have habs2 : |x 0| ^ 2 = x 0 ^ 2 := sq_abs _
            have hrem : x 0 ^ 2 ≤ ‖x‖ ^ 2 := hx0_le
            nlinarith
        _ = Real.exp (18 - 9 / 2) * Real.exp (-(‖x‖ ^ 2 / 4) / 2) := Real.exp_add _ _
    have hc2pi : 0 ≤ (2 * π) ^ (-(2 : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
    calc (2 * π) ^ (-(2 : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2) *
          (Real.exp (-9 / 2) * Real.cosh (3 * x 0)) * Real.exp (x 0 ^ 2 / 4)
        = (2 * π) ^ (-(2 : ℝ) / 2) *
            (Real.exp (-‖x‖ ^ 2 / 2) * (Real.exp (-9 / 2) * Real.cosh (3 * x 0)) *
              Real.exp (x 0 ^ 2 / 4)) := by ring
      _ ≤ (2 * π) ^ (-(2 : ℝ) / 2) *
            (Real.exp (18 - 9 / 2) * Real.exp (-(‖x‖ ^ 2 / 4) / 2)) :=
          mul_le_mul_of_nonneg_left hprod_le hc2pi
      _ = K4 * ((2 * π) ^ (-(2 : ℝ) / 2) * 4⁻¹ * Real.exp (-(‖x‖ ^ 2 / 4) / 2)) := by
          simp only [K4]; ring
  have hg₀_mem : MemLp g₀ 2 μ :=
    (memLp_two_iff_integrable_sq hg₀_cd.continuous.aestronglyMeasurable).mpr hg₀_sq_int
  set scale := (Real.sqrt (ProbabilityTheory.variance g₀ μ + 1))⁻¹
  have hscale_pos : 0 < scale :=
    inv_pos.mpr (Real.sqrt_pos.mpr (by linarith [ProbabilityTheory.variance_nonneg g₀ μ]))
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ scale * g₀ x
  have hg_cd : ContDiff ℝ ⊤ g := contDiff_const.mul hg₀_cd
  have hg_mem : MemLp g 2 μ := hg₀_mem.const_mul scale
  have hg_var : ProbabilityTheory.variance g μ ≤ 1 := by
    change ProbabilityTheory.variance (fun x ↦ scale * g₀ x) μ ≤ 1
    rw [ProbabilityTheory.variance_const_mul, inv_pow,
      Real.sq_sqrt (by linarith [ProbabilityTheory.variance_nonneg g₀ μ]), inv_mul_eq_div,
      div_le_one (by linarith [ProbabilityTheory.variance_nonneg g₀ μ])]
    linarith
  refine ⟨g, hg_cd, hg_mem, hg_var, fun lam hlam hint ↦ ?_⟩
  set m_val := ∫ y, g y ∂μ
  set F_int : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ ngcaDensity (1 : Matrix (Fin 2) (Fin 2) ℝ) modelAT modelAQ x *
      Real.exp (lam * (g x - m_val))
  have hint_F : Integrable F_int volume := by
    dsimp only [μ] at hint
    rw [ngcaMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
      hngca.continuous_ngcaDensity.measurable.aemeasurable
      (ae_of_all _ hngca.ngcaDensity_nonneg)] at hint
    simpa only [F_int, smul_eq_mul] using hint
  have hF_nn : ∀ x, 0 ≤ F_int x := fun x ↦
    mul_nonneg (hngca.ngcaDensity_nonneg x) (Real.exp_pos _).le
  set V1 := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal
  have hV1_pos : 0 < V1 := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  set c_dens := (2 * π) ^ (-(2 : ℝ) / 2) * Real.exp (-9 / 2 - 1 / 2)
  have hcd_pos : 0 < c_dens := mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)
  set I_tot := ∫ z, F_int z
  have hI_nn : 0 ≤ I_tot := integral_nonneg hF_nn
  set L_tgt := |lam * m_val| + max 0 (Real.log ((I_tot + 1) / (c_dens * V1))) + 1
  set K_big := max 4 (max (128 / (lam * scale)) (2 * L_tgt))
  set center : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (K_big + 1)
  have hvol_c : (volume (Metric.ball center 1)).toReal = V1 := by
    rw [Measure.addHaar_ball_of_pos volume center zero_lt_one]; simp [V1]
  have hball_lb : ∀ x ∈ Metric.ball center 1, (I_tot + 1) / V1 ≤ F_int x := fun x hx ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hx0_diff : |x 0 - (K_big + 1)| < 1 := by
      have hle := (PiLp.norm_apply_le (x - center) 0).trans_lt hx
      simpa [center, Real.norm_eq_abs] using hle
    have hx1_lt : |x 1| < 1 := by
      have hle := (PiLp.norm_apply_le (x - center) 1).trans_lt hx
      simpa [center, Real.norm_eq_abs] using hle
    have hx0_ge : K_big ≤ x 0 := by linarith [(abs_lt.mp hx0_diff).1]
    have hx0_ge4 : 4 ≤ x 0 := le_trans (le_max_left _ _) hx0_ge
    have hx1_sq : x 1 ^ 2 ≤ 1 := by nlinarith [abs_lt.mp hx1_lt]
    have hnorm_sq : ‖x‖ ^ 2 ≤ x 0 ^ 2 + 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs]
      linarith
    have hexp_q : (x 0 ^ 2 / 8) ^ 2 / 2 ≤ g₀ x := by
      simp only [g₀]
      have h := Real.sum_le_exp_of_nonneg (show 0 ≤ x 0 ^ 2 / 8 by positivity) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial,
        Nat.cast_one, div_one, zero_add, pow_one, Nat.cast_mul] at h
      linarith [show 0 ≤ x 0 ^ 2 / 8 by positivity]
    have hK_ls : 128 ≤ lam * scale * K_big := by
      have h1 : 128 / (lam * scale) ≤ K_big := (le_max_left _ _).trans (le_max_right _ _)
      have h2 := (div_le_iff₀ (mul_pos hlam hscale_pos)).mp h1
      linarith
    have hx4 : K_big * x 0 ^ 2 ≤ x 0 ^ 4 := by
      have hx2_K : K_big ≤ x 0 ^ 2 := by nlinarith [hx0_ge, hx0_ge4]
      nlinarith [sq_nonneg (x 0)]
    have hlg : x 0 ^ 2 ≤ lam * g x := by
      change x 0 ^ 2 ≤ lam * (scale * g₀ x)
      have hls_nn : 0 ≤ lam * scale := (mul_pos hlam hscale_pos).le
      have hx4' : lam * scale * (K_big * x 0 ^ 2) ≤ lam * scale * x 0 ^ 4 :=
        mul_le_mul_of_nonneg_left hx4 hls_nn
      calc x 0 ^ 2 = (128 * x 0 ^ 2) / 128 := by ring
        _ ≤ (lam * scale * K_big * x 0 ^ 2) / 128 :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hK_ls (sq_nonneg _)) (by norm_num)
        _ ≤ (lam * scale * x 0 ^ 4) / 128 := by linarith
        _ = lam * scale * ((x 0 ^ 2 / 8) ^ 2 / 2) := by ring
        _ ≤ lam * (scale * g₀ x) := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hexp_q hls_nn
    have hL_le : L_tgt ≤ x 0 ^ 2 / 2 := by
      have h2L : 2 * L_tgt ≤ K_big := (le_max_right _ _).trans (le_max_right _ _)
      nlinarith [hx0_ge, hx0_ge4]
    have hlam_sub : x 0 ^ 2 / 2 + (L_tgt - |lam * m_val|) ≤ lam * (g x - m_val) := by
      rw [mul_sub]; linarith [le_abs_self (lam * m_val)]
    have hdens_lb : c_dens * Real.exp (-x 0 ^ 2 / 2) ≤
        ngcaDensity (1 : Matrix (Fin 2) (Fin 2) ℝ) modelAT modelAQ x := by
      rw [ngcaDensity_apply, modelAQ_apply, TauCeti.Probability.multivariateGaussianPDFReal_def]
      simp only [Fintype.card_fin, Nat.cast_ofNat, sub_zero, inv_one,
        Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq, Matrix.det_one,
        Real.one_rpow, mul_one, c_dens]
      have hcosh1 : 1 ≤ Real.cosh (3 * (modelAT.toEuclideanLin x) 0) := Real.one_le_cosh _
      have hexp_n : Real.exp (-(x 0 ^ 2 + 1) / 2) ≤ Real.exp (-‖x‖ ^ 2 / 2) :=
        Real.exp_le_exp.mpr (by linarith)
      have hc2pi : 0 ≤ (2 * π) ^ (-(2 : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
      have hmul_c : (2 * π) ^ (-(2 : ℝ) / 2) * Real.exp (-9 / 2 - 1 / 2) * Real.exp (-x 0 ^ 2 / 2) =
          (2 * π) ^ (-(2 : ℝ) / 2) * Real.exp (-(x 0 ^ 2 + 1) / 2) *
            (Real.exp (-9 / 2) * 1) := by
        rw [mul_one, mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
        congr 1; congr 1; ring
      calc (2 * π) ^ (-(2 : ℝ) / 2) * Real.exp (-9 / 2 - 1 / 2) * Real.exp (-x 0 ^ 2 / 2)
          = (2 * π) ^ (-(2 : ℝ) / 2) * Real.exp (-(x 0 ^ 2 + 1) / 2) *
              (Real.exp (-9 / 2) * 1) := hmul_c
        _ ≤ (2 * π) ^ (-(2 : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2) *
              (Real.exp (-9 / 2) * Real.cosh (3 * (modelAT.toEuclideanLin x) 0)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp_n hc2pi)
              (mul_le_mul_of_nonneg_left hcosh1 (Real.exp_pos _).le)
              (mul_nonneg (Real.exp_pos _).le zero_le_one)
              (mul_nonneg hc2pi (Real.exp_pos _).le)
    have hexp_tgt : (I_tot + 1) / (c_dens * V1) ≤ Real.exp (L_tgt - |lam * m_val|) := by
      have hlog_le : Real.log ((I_tot + 1) / (c_dens * V1)) ≤ L_tgt - |lam * m_val| := by
        simp only [L_tgt]; linarith [le_max_right (0 : ℝ) (Real.log ((I_tot + 1) / (c_dens * V1)))]
      exact (Real.exp_log (div_pos (by linarith) (mul_pos hcd_pos hV1_pos))).symm.trans_le
        (Real.exp_le_exp.mpr hlog_le)
    have hsplit_e : c_dens * Real.exp (L_tgt - |lam * m_val|) =
        (c_dens * Real.exp (-x 0 ^ 2 / 2)) *
          Real.exp (x 0 ^ 2 / 2 + (L_tgt - |lam * m_val|)) := by
      calc c_dens * Real.exp (L_tgt - |lam * m_val|)
          = c_dens * (Real.exp (-x 0 ^ 2 / 2) *
              Real.exp (x 0 ^ 2 / 2 + (L_tgt - |lam * m_val|))) := by
            rw [← Real.exp_add]; congr 2; ring
        _ = (c_dens * Real.exp (-x 0 ^ 2 / 2)) *
              Real.exp (x 0 ^ 2 / 2 + (L_tgt - |lam * m_val|)) := (mul_assoc _ _ _).symm
    calc (I_tot + 1) / V1
        = c_dens * ((I_tot + 1) / (c_dens * V1)) := by field_simp [hcd_pos.ne', hV1_pos.ne']
      _ ≤ c_dens * Real.exp (L_tgt - |lam * m_val|) :=
          mul_le_mul_of_nonneg_left hexp_tgt hcd_pos.le
      _ = (c_dens * Real.exp (-x 0 ^ 2 / 2)) *
            Real.exp (x 0 ^ 2 / 2 + (L_tgt - |lam * m_val|)) := hsplit_e
      _ ≤ F_int x := mul_le_mul hdens_lb (Real.exp_le_exp.mpr hlam_sub)
          (Real.exp_pos _).le (hngca.ngcaDensity_nonneg x)
  have hset_le : ∫ x in Metric.ball center 1, F_int x ≤ I_tot :=
    setIntegral_le_integral hint_F (ae_of_all _ hF_nn)
  have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (I_tot + 1) / V1)
      (Metric.ball center 1) volume :=
    integrableOn_const (hs := measure_ball_lt_top.ne)
  have hset_ge : I_tot + 1 ≤ ∫ x in Metric.ball center 1, F_int x := by
    calc I_tot + 1 = V1 * ((I_tot + 1) / V1) := by field_simp [hV1_pos.ne']
      _ = ∫ _ in Metric.ball center 1, (I_tot + 1) / V1 := by
          rw [setIntegral_const, Measure.real, hvol_c, smul_eq_mul]
      _ ≤ ∫ x in Metric.ball center 1, F_int x :=
          setIntegral_mono_on hconst_int hint_F.integrableOn measurableSet_ball hball_lb
  linarith

/-- Without the range restriction `λ ≤ λ*` (`bernsteinLambdaStar`), for any fixed `λ > 0` and
`n₀ > 1` there exists a centered unit-variance bounded random variable whose cumulant generating
function strictly exceeds the sub-Gaussian quadratic bound `n₀ λ^2 / 2`. -/
theorem exists_bounded_unit_variance_mgf_gt {n₀ lam : ℝ} (hn₀ : 1 < n₀) (hlam : 0 < lam) :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (Z : Bool → ℝ) (M : ℝ),
      0 < M ∧ (∀ b, |Z b| ≤ M) ∧ ∫ b, Z b ∂P = 0 ∧ ProbabilityTheory.variance Z P = 1 ∧
      n₀ * lam ^ 2 / 2 < Real.log (∫ b, Real.exp (lam * Z b) ∂P) := by
  have hn₀_pos : 0 < n₀ := zero_lt_one.trans hn₀
  set A := max 1 (54 * Real.exp (n₀ * lam ^ 2 / 2) / lam ^ 3 + 1)
  have hA1 : 1 ≤ A := le_max_left _ _
  have hA_pos : 0 < A := zero_lt_one.trans_le hA1
  set p := (A ^ 2 + 1)⁻¹
  have hp_pos : 0 < p := by positivity
  have hp_lt1 : p < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
  let P : Measure Bool :=
    ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one,
      ← ENNReal.ofReal_add hp_pos.le (sub_nonneg.mpr hp_lt1.le)]
    ring_nf; exact ENNReal.ofReal_one
  have hint_P : ∀ f : Bool → ℝ, Integrable f P ∧
      ∫ b, f b ∂P = p * f true + (1 - p) * f false := fun f ↦ by
    let _ := hP_prob
    have hm : AEStronglyMeasurable f P := (measurable_of_countable f).aestronglyMeasurable
    have hi : Integrable f P :=
      (MemLp.of_bound hm (max |f true| |f false|) (ae_of_all _ fun b ↦ by
        rw [Real.norm_eq_abs]; cases b <;> simp)).integrable one_le_two
    have hi1 : Integrable f (ENNReal.ofReal p • Measure.dirac true) :=
      hi.mono_measure (Measure.le_add_right le_rfl)
    have hi2 : Integrable f (ENNReal.ofReal (1 - p) • Measure.dirac false) :=
      hi.mono_measure (Measure.le_add_left le_rfl)
    refine ⟨hi, ?_⟩
    rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, ENNReal.toReal_ofReal hp_pos.le,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hp_lt1.le), smul_eq_mul, smul_eq_mul]
  let Z : Bool → ℝ := fun b ↦ if b then A else -A⁻¹
  have hZ_bdd : ∀ b, |Z b| ≤ A := fun b ↦ by
    cases b
    · simp only [Z, Bool.false_eq_true, ↓reduceIte, abs_neg, abs_of_pos (inv_pos.mpr hA_pos)]
      exact (inv_le_one_of_one_le₀ hA1).trans hA1
    · simp [Z, abs_of_pos hA_pos]
  have h1mp : 1 - p = A ^ 2 * p := by
    simp only [p]; field_simp [(show (0 : ℝ) < A ^ 2 + 1 by positivity).ne']; ring
  have hZ_mean : ∫ b, Z b ∂P = 0 := by
    rw [(hint_P Z).2]; simp only [Z, ↓reduceIte, Bool.false_eq_true, h1mp]
    field_simp [hA_pos.ne']; ring
  have hZ_var : ProbabilityTheory.variance Z P = 1 := by
    let _ := hP_prob
    rw [ProbabilityTheory.variance_eq_integral (measurable_of_countable Z).aemeasurable,
      hZ_mean, (hint_P fun b ↦ (Z b - 0) ^ 2).2]
    simp only [Z, sub_zero, ↓reduceIte, Bool.false_eq_true, h1mp, neg_sq, inv_pow]
    have hA2 : A ^ 2 * (A ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_pos hA_pos 2).ne'
    calc p * A ^ 2 + A ^ 2 * p * (A ^ 2)⁻¹ = p * (A ^ 2 + A ^ 2 * (A ^ 2)⁻¹) := by ring
      _ = p * (A ^ 2 + 1) := by rw [hA2]
      _ = 1 := inv_mul_cancel₀ (by positivity)
  refine ⟨P, hP_prob, Z, A, hA_pos, hZ_bdd, hZ_mean, hZ_var, ?_⟩
  have hmgf_eq := (hint_P fun b ↦ Real.exp (lam * Z b)).2
  dsimp only [Z] at hmgf_eq
  simp only [↓reduceIte, Bool.false_eq_true] at hmgf_eq
  have hexp_cube : (lam * A) ^ 3 / 27 ≤ Real.exp (lam * A) := by
    have h1 : lam * A / 3 ≤ Real.exp (lam * A / 3) :=
      by linarith [Real.add_one_le_exp (lam * A / 3)]
    have h3 : (lam * A / 3) ^ 3 ≤ (Real.exp (lam * A / 3)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) h1 3
    have hexp3 : (Real.exp (lam * A / 3)) ^ 3 = Real.exp (lam * A) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hexp3] at h3; linarith [show (lam * A) ^ 3 / 27 = (lam * A / 3) ^ 3 by ring]
  have hp_lb : (2 * A ^ 2)⁻¹ ≤ p :=
    inv_anti₀ (by positivity) (by nlinarith [hA1] : A ^ 2 + 1 ≤ 2 * A ^ 2)
  have hA_gt : 54 * Real.exp (n₀ * lam ^ 2 / 2) / lam ^ 3 < A :=
    lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hmgf_gt : Real.exp (n₀ * lam ^ 2 / 2) < ∫ b, Real.exp (lam * Z b) ∂P := by
    rw [hmgf_eq]
    have hrem_pos : 0 < (1 - p) * Real.exp (lam * -A⁻¹) :=
      mul_pos (sub_pos.mpr hp_lt1) (Real.exp_pos _)
    have hmain : Real.exp (n₀ * lam ^ 2 / 2) < p * Real.exp (lam * A) := by
      calc Real.exp (n₀ * lam ^ 2 / 2)
          < lam ^ 3 * A / 54 := by
            have hmul := (div_lt_iff₀ (pow_pos hlam 3)).mp hA_gt
            linarith
        _ = (2 * A ^ 2)⁻¹ * ((lam * A) ^ 3 / 27) := by field_simp [hA_pos.ne']; ring
        _ ≤ p * Real.exp (lam * A) :=
            mul_le_mul hp_lb hexp_cube (by positivity) hp_pos.le
    linarith
  exact (Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) hmgf_gt)).mpr hmgf_gt

/-- Without the positivity guard `0 < λ` on the optimization domain in `deltaN`, the objective
`λ ↦ 5 n₀ f₁* λ + 2 λ⁻¹ C` (`C > 0`) is unbounded below on `(-∞, Λ] \ {0}`. -/
theorem not_bddBelow_deltaN_unconstrained {n₀ f₁_star Λ C : ℝ} (hC : 0 < C) (hΛ : 0 < Λ) :
    ¬ BddBelow ((fun lam ↦ 5 * n₀ * f₁_star * lam + 2 * lam⁻¹ * C) ''
      {lam : ℝ | lam ≤ Λ ∧ lam ≠ 0}) := by
  rintro ⟨B, hB⟩
  set δ := min 1 ((2 * C) / (|B| + |5 * n₀ * f₁_star| + 1))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hmem : -δ ∈ {lam : ℝ | lam ≤ Λ ∧ lam ≠ 0} := ⟨by linarith, by linarith⟩
  have hle : B ≤ 5 * n₀ * f₁_star * (-δ) + 2 * (-δ)⁻¹ * C := hB ⟨-δ, hmem, rfl⟩
  have hterm1 : 5 * n₀ * f₁_star * (-δ) ≤ |5 * n₀ * f₁_star| := by
    calc 5 * n₀ * f₁_star * (-δ) ≤ |5 * n₀ * f₁_star * (-δ)| := le_abs_self _
      _ = |5 * n₀ * f₁_star| * δ := by rw [abs_mul, abs_neg, abs_of_pos hδ_pos]
      _ ≤ |5 * n₀ * f₁_star| * 1 := mul_le_mul_of_nonneg_left hδ1 (abs_nonneg _)
      _ = |5 * n₀ * f₁_star| := mul_one _
  have hterm2 : |B| + |5 * n₀ * f₁_star| + 1 ≤ 2 * δ⁻¹ * C := by
    have hδ_le : δ ≤ (2 * C) / (|B| + |5 * n₀ * f₁_star| + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at hδ_le
    rw [show 2 * δ⁻¹ * C = (2 * C) / δ by ring, le_div_iff₀ hδ_pos]
    linarith
  have heq : 5 * n₀ * f₁_star * (-δ) + 2 * (-δ)⁻¹ * C =
      -(5 * n₀ * f₁_star * δ) - 2 * δ⁻¹ * C := by
    rw [inv_neg]; ring
  rw [heq] at hle
  linarith [neg_abs_le B, neg_abs_le (5 * n₀ * f₁_star * δ)]

/-- For negative `λ < 0` and small `ε ∈ (0, 1)`, the tail formula
`2 λ⁻¹ [𝔷(λ) + log ε⁻¹]` of `prob_sup_empiricalZeta_ge_le` becomes strictly negative while the
supremum over `unitBall d` is non-negative (`ζ(0) = 0` for `q = 0`), so the event holds with
probability `1 > ε`. -/
theorem lemma1_tail_fails_of_neg_lam {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (X : Fin N → Ω → EuclideanSpace ℝ (Fin d))
    {n₀ q_star lam eps : ℝ} (hn₀ : 1 < n₀) (hq_star : 0 < q_star)
    (hlam : lam < 0) (heps0 : 0 < eps) (heps1 : eps < 1) :
    let q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun _ _ ↦ 0
    eps < P.real {a | 2 * lam⁻¹ * (empiricalZetaBound n₀ q_star d lam + Real.log eps⁻¹) ≤
      sSup ((fun w ↦ empiricalProcessOfFintype μ (fun i ↦ X i a) (q w)) '' unitBall d)} := by
  intro q
  have hz_nn : 0 ≤ empiricalZetaBound n₀ q_star d lam := by
    rw [empiricalZetaBound_def]
    exact add_nonneg (mul_nonneg (mul_nonneg (zero_lt_one.trans hn₀).le (by linarith))
      (sq_nonneg lam)) (chainingEntropyConst_nonneg d)
  have hlog_pos : 0 < Real.log eps⁻¹ := Real.log_pos ((one_lt_inv₀ heps0).mpr heps1)
  have hθ_neg : 2 * lam⁻¹ * (empiricalZetaBound n₀ q_star d lam + Real.log eps⁻¹) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg zero_lt_two (inv_lt_zero.mpr hlam)) (by linarith)
  have hsup0 :
      ∀ a, sSup ((fun w ↦ empiricalProcessOfFintype μ (fun i ↦ X i a) (q w)) '' unitBall d) = 0 :=
      fun a ↦ by
    have h0 : ∀ w, empiricalProcessOfFintype μ (fun i ↦ X i a) (q w) = 0 := fun w ↦
      empiricalProcessOfFintype_zero μ (fun i ↦ X i a)
    simp_rw [h0]
    have himg : ((fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) '' unitBall d) = {0} :=
      Set.Nonempty.image_const ⟨0, zero_mem_unitBall d⟩ 0
    rw [himg, csSup_singleton]
  have hev : {a | 2 * lam⁻¹ * (empiricalZetaBound n₀ q_star d lam + Real.log eps⁻¹) ≤
      sSup ((fun w ↦ empiricalProcessOfFintype μ (fun i ↦ X i a) (q w)) '' unitBall d)} =
      Set.univ := by
    ext a; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, hsup0 a]; exact hθ_neg.le
  rw [hev, probReal_univ]; exact heps1

/-- Product uniform probability measure `U[-1, 1]^d` on `EuclideanSpace ℝ (Fin d)` built from the
canonical interval uniform measure `TauCeti.Probability.uniformMeasure (-1) 1`, modeling
Monte-Carlo direction sampling before unit-sphere normalization. -/
def uniformCubeMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  Measure.map (EuclideanSpace.equiv (Fin d) ℝ).symm
    (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure (-1) 1)

theorem uniformCubeMeasure_def (d : ℕ) :
    uniformCubeMeasure d = Measure.map (EuclideanSpace.equiv (Fin d) ℝ).symm
      (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure (-1) 1) := (rfl)

/-- `uniformCubeMeasure d` is a probability measure on `EuclideanSpace ℝ (Fin d)`. -/
instance isProbabilityMeasure_uniformCubeMeasure (d : ℕ) :
    IsProbabilityMeasure (uniformCubeMeasure d) where
  measure_univ := by
    let _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-1) 1) :=
      TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
    rw [uniformCubeMeasure_def,
      Measure.map_apply (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable
        MeasurableSet.univ,
      Set.preimage_univ, measure_univ]

/-- **Monte-Carlo normalized direction alignment bound**: for any ambient dimension `1 ≤ d`,
threshold `0 < τ`, and coordinate `j : Fin d`, a random vector `x ~ U[-1, 1]^d` normalized via
`normalizeDirection` satisfies
`(uniformCubeMeasure d).real {x | τ ≤ |normalizeDirection x j|} ≤ (τ ^ 2 * d)⁻¹`. -/
theorem prob_abs_normalizeDirection_coord_ge_le {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ)
    (j : Fin d) :
    (uniformCubeMeasure d).real {x | τ ≤ |normalizeDirection x j|} ≤
      (τ ^ 2 * (d : ℝ))⁻¹ := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-1) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  let ν : Measure (Fin d → ℝ) :=
    Measure.pi fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure (-1) 1
  let S : Fin d → Set (EuclideanSpace ℝ (Fin d)) := fun k ↦ {x | τ ≤ |normalizeDirection x k|}
  let E : Fin d → Set (Fin d → ℝ) := fun k ↦ (EuclideanSpace.equiv (Fin d) ℝ).symm ⁻¹' S k
  have hS_meas : ∀ k : Fin d, MeasurableSet (S k) := fun k ↦ by
    have hS_eq : S k = {x : EuclideanSpace ℝ (Fin d) | τ * ‖x‖ ≤ |x k|} \ {0} := by
      ext x
      simp only [S, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff,
        normalizeDirection_def, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_norm]
      by_cases hx : x = 0
      · subst hx; simp [not_le.mpr hτ]
      · have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
        refine ⟨fun h ↦ ⟨?_, hx⟩, fun ⟨h, _⟩ ↦ ?_⟩
        · calc τ * ‖x‖ ≤ (‖x‖⁻¹ * |x k|) * ‖x‖ := mul_le_mul_of_nonneg_right h hn.le
            _ = |x k| := by field_simp [hn.ne']
        · calc τ = ‖x‖⁻¹ * (τ * ‖x‖) := by field_simp [hn.ne']
            _ ≤ ‖x‖⁻¹ * |x k| := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hn.le)
    rw [hS_eq]
    exact (isClosed_le (continuous_const.mul continuous_norm)
      (continuous_abs.comp (EuclideanSpace.proj k).continuous)).measurableSet.diff
        isClosed_singleton.measurableSet
  have hE_meas : ∀ k : Fin d, MeasurableSet (E k) := fun k ↦
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable (hS_meas k)
  have hmap_real : (uniformCubeMeasure d).real (S j) = ν.real (E j) := by
    rw [measureReal_def, measureReal_def, uniformCubeMeasure_def,
      Measure.map_apply (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable (hS_meas j)]
  have hsymm : ∀ k : Fin d, ν.real (E k) = ν.real (E j) := fun k ↦ by
    let σ := Equiv.swap k j
    have hmp := MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure (-1) 1) σ
    have hpre : (MeasurableEquiv.piCongrLeft (fun _ : Fin d ↦ ℝ) σ) ⁻¹' (E j) = E k := by
      ext z
      let u := (EuclideanSpace.equiv (Fin d) ℝ).symm
        ((MeasurableEquiv.piCongrLeft (fun _ : Fin d ↦ ℝ) σ) z)
      let v := (EuclideanSpace.equiv (Fin d) ℝ).symm z
      have hu_apply : ∀ l : Fin d, u l = v (σ.symm l) := fun l ↦ by
        change (Equiv.piCongrLeft (fun _ : Fin d ↦ ℝ) σ z) l = z (σ.symm l)
        conv_lhs => rw [← σ.apply_symm_apply l]
        exact Equiv.piCongrLeft_apply_apply (fun _ : Fin d ↦ ℝ) σ z (σ.symm l)
      have hnorm_eq : ‖u‖ = ‖v‖ := by
        have hsq : ‖u‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]; simp_rw [hu_apply]
          exact Equiv.sum_comp σ.symm (fun l ↦ ‖v l‖ ^ 2)
        nlinarith [norm_nonneg u, norm_nonneg v]
      have huj : u j = v k := by rw [hu_apply j]; simp [σ]
      simp only [E, S, Set.mem_preimage, Set.mem_ofPred_eq, normalizeDirection_def,
        PiLp.smul_apply, smul_eq_mul]
      change τ ≤ |‖u‖⁻¹ * u j| ↔ τ ≤ |‖v‖⁻¹ * v k|; rw [hnorm_eq, huj]
    rw [measureReal_def, measureReal_def, ← hmp.measure_preimage (hE_meas j).nullMeasurableSet,
      hpre]
  have hpt : ∀ z : Fin d → ℝ,
      (∑ k : Fin d, (E k).indicator (1 : (Fin d → ℝ) → ℝ) z) ≤ (τ ^ 2)⁻¹ := fun z ↦ by
    let v : EuclideanSpace ℝ (Fin d) := (EuclideanSpace.equiv (Fin d) ℝ).symm z
    by_cases hv : v = 0
    · have hzero : ∀ k : Fin d, (E k).indicator (1 : (Fin d → ℝ) → ℝ) z = 0 := fun k ↦
        Set.indicator_of_notMem (by
          change ¬ (τ ≤ |normalizeDirection v k|)
          rw [hv, normalizeDirection_def, smul_zero]; simp [not_le.mpr hτ]) _
      simp_rw [hzero]; rw [Finset.sum_const_zero]; positivity
    · have hunit : ∑ k : Fin d, |normalizeDirection v k| ^ 2 = 1 := by
        have hsq : ‖normalizeDirection v‖ ^ 2 = 1 := by rw [norm_normalizeDirection hv, one_pow]
        simpa [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs] using hsq
      have hterm : ∀ k : Fin d,
          τ ^ 2 * (E k).indicator (1 : (Fin d → ℝ) → ℝ) z ≤ |normalizeDirection v k| ^ 2 :=
        fun k ↦ by
          by_cases hmem : z ∈ E k
          · rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
            exact pow_le_pow_left₀ hτ.le hmem 2
          · rw [Set.indicator_of_notMem hmem, mul_zero]; positivity
      have hsum : τ ^ 2 * (∑ k : Fin d, (E k).indicator (1 : (Fin d → ℝ) → ℝ) z) ≤ 1 := by
        rw [Finset.mul_sum]; exact (Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq hunit
      have hpos2 : 0 < τ ^ 2 := pow_pos hτ 2
      calc (∑ k : Fin d, (E k).indicator (1 : (Fin d → ℝ) → ℝ) z)
          = (τ ^ 2)⁻¹ * (τ ^ 2 * ∑ k : Fin d, (E k).indicator (1 : (Fin d → ℝ) → ℝ) z) := by
            field_simp [hpos2.ne']
        _ ≤ (τ ^ 2)⁻¹ * 1 := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos2.le)
        _ = (τ ^ 2)⁻¹ := mul_one _
  have hint_k : ∀ k : Fin d, Integrable ((E k).indicator (1 : (Fin d → ℝ) → ℝ)) ν := fun k ↦
    (integrable_const (1 : ℝ)).indicator (hE_meas k)
  have hint_le :
      (∫ z, (∑ k : Fin d, (E k).indicator (1 : (Fin d → ℝ) → ℝ) z) ∂ν) ≤ (τ ^ 2)⁻¹ :=
    (integral_mono_of_nonneg
      (ae_of_all ν fun z ↦ Finset.sum_nonneg fun k _ ↦
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z)
      (integrable_const _) (ae_of_all ν hpt)).trans_eq (by simp)
  have hsum_eq : (∫ z, (∑ k : Fin d, (E k).indicator (1 : (Fin d → ℝ) → ℝ) z) ∂ν) =
      (d : ℝ) * ν.real (E j) := by
    rw [integral_finsetSum Finset.univ fun k _ ↦ hint_k k]
    have heach : ∀ k : Fin d, ∫ z, (E k).indicator (1 : (Fin d → ℝ) → ℝ) z ∂ν = ν.real (E j) :=
      fun k ↦ by rw [integral_indicator_one (hE_meas k), hsymm k]
    simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hmap_real]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hmul_le : (d : ℝ) * ν.real (E j) ≤ (τ ^ 2)⁻¹ := hsum_eq ▸ hint_le
  calc ν.real (E j)
      = (d : ℝ)⁻¹ * ((d : ℝ) * ν.real (E j)) := by field_simp [hd_pos.ne']
    _ ≤ (d : ℝ)⁻¹ * (τ ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hmul_le (inv_nonneg.mpr hd_pos.le)
    _ = (τ ^ 2 * (d : ℝ))⁻¹ := by rw [← mul_inv, mul_comm]

/-- Concrete `d = 25` counterexample refuting the identity
`P(|⟨normalizeDirection x, e_1⟩| ≥ 0.5) = (√d)⁻¹`: under `uniformCubeMeasure 25`, the alignment
probability is at most `4 / 25 = 0.16`, strictly below `(√25)⁻¹ = 1 / 5 = 0.2`. -/
theorem uniformCubeMeasure_prob_lt_inv_sqrt_of_d25 :
    (uniformCubeMeasure 25).real {x | (1 / 2 : ℝ) ≤ |normalizeDirection x 0|} ≤ 4 / 25 ∧
    (uniformCubeMeasure 25).real {x | (1 / 2 : ℝ) ≤ |normalizeDirection x 0|} <
      (Real.sqrt 25)⁻¹ := by
  have hle := prob_abs_normalizeDirection_coord_ge_le (by norm_num : 1 ≤ 25)
    (by norm_num : (0 : ℝ) < 1 / 2) (0 : Fin 25)
  norm_num at hle
  have hsqrt : (Real.sqrt 25)⁻¹ = (1 / 5 : ℝ) := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]; norm_num
  exact ⟨hle, hle.trans_lt (by rw [hsqrt]; norm_num)⟩

end Papers.arxiv_0904_0430
