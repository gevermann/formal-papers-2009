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

public import Papers.arxiv_0901_0015.ConvolutionOperators
public import Papers.arxiv_0901_0015.DistortionRate

import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Kernel.Composition.ParallelComp
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import TauCeti.InformationTheory.KullbackLeibler.Convex
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.MeasureTheory.OptimalTransport.Gluing
import TauCeti.Probability.Kernel.Composition.ParallelComp

/-!
# Convergence of Convolution Powers (Section 5)

This module formalizes Section 5 convergence theorems (`compgr6.tex:711-824`) of Peter Harremoës,
"Maximum Entropy on Compact Groups" (`arXiv:0901.0015`, staged 2009-03-29 revision), proved
unconditionally without depending on the refuted Theorem 15 (`MainCounterexample.lean`).

## Main declarations

- `tendsto_klDiv_mconvPow_mconv_zero`, `tendsto_klDiv_mconvPow_mconv_zero_of_secondCountable`,
  `tendsto_klDiv_mconv_mconvPow_zero`: Theorem 17 (`compgr6.tex:711-749`), proving
  `D(P^{*n} * S ‖ U) → 0` and `D(S * P^{*n} ‖ U) → 0` whenever `D(S ‖ U) < ∞`.
- `tendsto_klDiv_mconvPow_zero`, `tendsto_klDiv_mconvPow_zero_of_secondCountable`: Corollary 18
  (`compgr6.tex:753-759`), `D(P^{*n} ‖ U) → 0` when `D(P ‖ U) < ∞`.
- `uniform_rateDistortion_mconvPow_bounds`, `tendsto_toReal_rateDistortion_mconvPow_uniform`:
  Corollary 19 (`compgr6.tex:764-770`), uniform convergence of `R_{P^{*n}}` to `R_U`.
- `distortionOT_mconv_left_le_gibbsDistortion`, `tendsto_distortionOT_mconvPow_haarProbMeasure`,
  `tendsto_mconvPow_haarProbMeasure`: Corollary 20 (`compgr6.tex:774-806`),
  `d(P^{*n}, U) → 0` and weak convergence `P^{*n} → U` without requiring `D(P ‖ U) < ∞`.
- `tendsto_toReal_rateDistortion_mconvPow_haarProbMeasure`,
  `tendsto_rateDistortion_mconvPow_haarProbMeasure`: Corollary 21 (`compgr6.tex:808-824`),
  pointwise convergence `R_{P^{*n}}(δ) → R_U(δ)` on `(0, d_max)`.

## Source correspondence

- `compgr6.tex:711-749` (Theorem 17): `tendsto_klDiv_mconvPow_mconv_zero`,
  `tendsto_klDiv_mconv_mconvPow_zero`, `tendsto_klDiv_mconvPow_mconv_zero_of_secondCountable`.
- `compgr6.tex:753-759` (Corollary 18): `tendsto_klDiv_mconvPow_zero`,
  `tendsto_klDiv_mconvPow_zero_of_secondCountable`.
- `compgr6.tex:764-770` (Corollary 19):
  `uniform_rateDistortion_mconvPow_bounds`, `tendsto_toReal_rateDistortion_mconvPow_uniform`.
- `compgr6.tex:774-806` (Corollary 20):
  `distortionOT_mconv_left_le_gibbsDistortion`, `tendsto_distortionOT_mconvPow_haarProbMeasure`,
  `tendsto_mconvPow_haarProbMeasure` (right-convolution counterexample in
  `WeakConvergenceCounterexample.lean`).
- `compgr6.tex:808-824` (Corollary 21):
  `tendsto_toReal_rateDistortion_mconvPow_haarProbMeasure`,
  `tendsto_rateDistortion_mconvPow_haarProbMeasure`.

## Formalization notes

- `compgr6.tex:718-749` originally invoked the refuted Theorem 15 (`MainCounterexample.lean`),
  and `compgr6.tex:795-798` wrote `d(P^{*n} * P_β, P^{*n}) ≤ d(P_β, e)` with `P_β` on the right
  (refuted on `Equiv.Perm (Fin 3)` in `WeakConvergenceCounterexample.lean`, while placing `P_β` on
  the left in `distortionOT_mconv_left_le_gibbsDistortion` holds under right-invariance). The
  module proves all convergence statements directly without Theorem 15, and Corollary 21
  (`compgr6.tex:808-824`) is proved without requiring `D(P ‖ U) < ∞`.
-/

public section

namespace Papers.arxiv_0901_0015

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Pointwise Topology

/-! ### 1. Theorem 17: Convergence in KL divergence (`compgr6.tex:711-749`) -/

section TheoremKonvergens

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G]

private lemma tendsto_klDiv_mconvPow_mconv_zero_of_bdd (P : Measure G) [IsProbabilityMeasure P]
    [P.Regular] (hsupp : HasNonCosetSupport P) {g : G → ℝ} (hg_meas : Measurable g)
    (hg_nn : ∀ x, 0 ≤ g x) {M : ℝ} (hg_bd : ∀ x, |g x| ≤ M)
    (hg_int : ∫ x, g x ∂Measure.haarProbMeasure G = 1) :
    Tendsto (fun n : ℕ ↦ klDiv
        (mconvPow P n ∗ₘ (Measure.haarProbMeasure G).withDensity (fun x ↦ ENNReal.ofReal (g x)))
        (Measure.haarProbMeasure G))
      atTop (𝓝 0) := by
  let U := Measure.haarProbMeasure G
  let S := U.withDensity (fun x ↦ ENNReal.ofReal (g x))
  let u₁ : G → ℝ := fun x ↦ g x - 1
  have hu₁_meas : Measurable u₁ := hg_meas.sub measurable_const
  have hu₁_bd : ∀ x, |u₁ x| ≤ M + 1 := fun x ↦ by
    calc |g x - 1| ≤ |g x| + |1| := abs_sub _ _
      _ ≤ M + 1 := by linarith [hg_bd x, show |(1 : ℝ)| = 1 by norm_num]
  have hu₁_int0 : ∫ z, u₁ z ∂U = 0 := by
    have hint_g : Integrable g U :=
      Integrable.of_bound hg_meas.aestronglyMeasurable M
        (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hg_bd x)
    rw [show u₁ = fun x ↦ g x - 1 from rfl, integral_sub hint_g (integrable_const 1), hg_int,
      integral_const, probReal_univ, one_smul, sub_self]
  have hu₁_memLp : MemLp u₁ 2 U :=
    MemLp.of_bound hu₁_meas.aestronglyMeasurable (M + 1)
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hu₁_bd x)
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  obtain ⟨r, -, hr_pos, hr_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  rw [ENNReal.ofReal_pos] at hr_pos
  let δ : ℝ := Real.sqrt (r / 16)
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have hδ_enn : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.mpr hδ_pos).ne'
  obtain ⟨h, hh_eLp, -⟩ :=
    hu₁_memLp.exists_boundedContinuous_eLpNorm_sub_le (p := 2) ENNReal.ofNat_ne_top hδ_enn
  let c₀ : ℝ := ∫ z, h z ∂U
  let h₀ : C(G, ℝ) := h.toContinuousMap - ContinuousMap.const G c₀
  have hh₀_int0 : ∫ z, h₀ z ∂U = 0 := by
    have hch : Integrable (fun z ↦ h z) U :=
      Integrable.of_bound h.continuous.aestronglyMeasurable ‖h‖
        (ae_of_all _ fun z ↦ h.norm_coe_le_norm z)
    change ∫ z, (h z - c₀) ∂U = 0
    rw [integral_sub hch (integrable_const c₀), integral_const, probReal_univ, one_smul,
      sub_self]
  have hdiff_mem : MemLp (fun z ↦ u₁ z - h z) 2 U := by
    have hm2 : MemLp (fun z : G ↦ (h : G → ℝ) z) 2 U :=
      MemLp.of_bound h.continuous.aestronglyMeasurable ‖h‖
        (ae_of_all _ fun z ↦ h.norm_coe_le_norm z)
    simpa only [Pi.sub_def] using hu₁_memLp.sub hm2
  have hdiff_mem' : MemLp (fun z ↦ u₁ z - h z) (ENNReal.ofReal 2) U := by
    simpa only [ENNReal.ofReal_ofNat] using hdiff_mem
  have heLp_eq := hdiff_mem'.eLpNorm_eq_integral_rpow_norm
    (ENNReal.ofReal_pos.mpr (by norm_num)).ne' ENNReal.ofReal_ne_top
  have hh_eLp' : ENNReal.ofReal ((∫ z, (u₁ z - h z) ^ 2 ∂U) ^ (1 / 2 : ℝ)) ≤
      ENNReal.ofReal δ := by
    have h1 := heLp_eq.symm.trans_le
      (by simpa only [ENNReal.ofReal_ofNat, Pi.sub_def] using hh_eLp)
    simpa only [Real.norm_eq_abs, sq_abs, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_two, one_div] using h1
  have hsq_le : ∫ z, (u₁ z - h z) ^ 2 ∂U ≤ δ ^ 2 := by
    have hnonneg : 0 ≤ ∫ z, (u₁ z - h z) ^ 2 ∂U := integral_nonneg fun _ ↦ sq_nonneg _
    have hr1 : (∫ z, (u₁ z - h z) ^ 2 ∂U) ^ (1 / 2 : ℝ) ≤ δ :=
      (ENNReal.ofReal_le_ofReal_iff hδ_pos.le).mp hh_eLp'
    have hr2 := Real.rpow_le_rpow (Real.rpow_nonneg hnonneg _) hr1 (by norm_num : (0 : ℝ) ≤ 2)
    rw [← Real.rpow_mul hnonneg] at hr2
    simpa using hr2
  have hc₀_abs : |c₀| ≤ δ := by
    have hc₀_eq : c₀ = ∫ z, (h z - u₁ z) ∂U := by
      have hch : Integrable (fun z ↦ h z) U :=
        Integrable.of_bound h.continuous.aestronglyMeasurable ‖h‖
          (ae_of_all _ fun z ↦ h.norm_coe_le_norm z)
      have hcu : Integrable u₁ U := hu₁_memLp.integrable (by norm_num)
      rw [integral_sub hch hcu, hu₁_int0, sub_zero]
    have hdiff_int : Integrable (fun z ↦ h z - u₁ z) U :=
      (Integrable.of_bound h.continuous.aestronglyMeasurable ‖h‖
        (ae_of_all _ fun z ↦ h.norm_coe_le_norm z)).sub (hu₁_memLp.integrable (by norm_num))
    have hj : (∫ z, (h z - u₁ z) ∂U) ^ 2 ≤ ∫ z, (u₁ z - h z) ^ 2 ∂U := by
      have h0 : 0 ≤ ∫ z, ((h z - u₁ z) - c₀) ^ 2 ∂U := integral_nonneg fun _ ↦ sq_nonneg _
      have hdiff2 : Integrable (fun z ↦ (h z - u₁ z) ^ 2) U := by
        simpa only [show ∀ z, (h z - u₁ z) ^ 2 = (u₁ z - h z) ^ 2 from fun z ↦ by ring] using
          hdiff_mem.integrable_sq
      have hid : (fun z : G ↦ ((h z - u₁ z) - c₀) ^ 2) =
          fun z ↦ (h z - u₁ z) ^ 2 - (2 * c₀) * (h z - u₁ z) + c₀ ^ 2 := by
        ext z; ring
      rw [hid, integral_add (f := fun z ↦ (h z - u₁ z) ^ 2 - (2 * c₀) * (h z - u₁ z))
          (g := fun _ ↦ c₀ ^ 2)
          (hdiff2.sub (hdiff_int.const_mul (2 * c₀))) (integrable_const _),
        integral_sub (f := fun z ↦ (h z - u₁ z) ^ 2) (g := fun z ↦ (2 * c₀) * (h z - u₁ z))
          hdiff2 (hdiff_int.const_mul (2 * c₀)),
        integral_const_mul, ← hc₀_eq, integral_const, probReal_univ, one_smul] at h0
      have hsub_sq : ∫ z, (h z - u₁ z) ^ 2 ∂U = ∫ z, (u₁ z - h z) ^ 2 ∂U :=
        integral_congr_ae (ae_of_all _ fun z ↦ by ring)
      rw [hsub_sq] at h0
      rw [← hc₀_eq]
      linarith
    rw [← hc₀_eq] at hj
    exact abs_le.mpr (abs_le_of_sq_le_sq' (hj.trans hsq_le) hδ_pos.le)
  have h_u1_h0_sq : ∫ z, (u₁ z - h₀ z) ^ 2 ∂U ≤ 4 * δ ^ 2 := by
    have hint1 : Integrable (fun z ↦ (u₁ z - h z) ^ 2) U := hdiff_mem.integrable_sq
    have hint2 : Integrable (fun z ↦ (u₁ z - h₀ z) ^ 2) U := by
      have hm0 : MemLp (fun z : G ↦ h₀ z) 2 U :=
        MemLp.of_bound h₀.continuous.aestronglyMeasurable ‖h₀‖
          (ae_of_all _ fun z ↦ h₀.norm_coe_le_norm z)
      exact (hu₁_memLp.sub hm0).integrable_sq
    have hpt : ∀ z : G, (u₁ z - h₀ z) ^ 2 ≤ 2 * (u₁ z - h z) ^ 2 + 2 * c₀ ^ 2 := fun z ↦ by
      have heq : u₁ z - h₀ z = (u₁ z - h z) + c₀ := by
        change u₁ z - (h z - c₀) = _
        ring
      rw [heq]
      nlinarith [sq_nonneg ((u₁ z - h z) - c₀)]
    have hint_rhs : Integrable (fun z ↦ 2 * (u₁ z - h z) ^ 2 + 2 * c₀ ^ 2) U :=
      (hint1.const_mul 2).add (integrable_const _)
    calc ∫ z, (u₁ z - h₀ z) ^ 2 ∂U
        ≤ ∫ z, (2 * (u₁ z - h z) ^ 2 + 2 * c₀ ^ 2) ∂U :=
          integral_mono (f := fun z ↦ (u₁ z - h₀ z) ^ 2)
            (g := fun z ↦ 2 * (u₁ z - h z) ^ 2 + 2 * c₀ ^ 2) hint2 hint_rhs hpt
      _ = 2 * (∫ z, (u₁ z - h z) ^ 2 ∂U) + 2 * c₀ ^ 2 := by
          rw [integral_add (f := fun z ↦ 2 * (u₁ z - h z) ^ 2) (g := fun _ ↦ 2 * c₀ ^ 2)
              (hint1.const_mul 2) (integrable_const _),
            integral_const_mul, integral_const, probReal_univ, one_smul]
      _ ≤ 2 * δ ^ 2 + 2 * δ ^ 2 := by
          have hc0sq : c₀ ^ 2 ≤ δ ^ 2 := by nlinarith [abs_le.mp hc₀_abs]
          linarith
      _ = 4 * δ ^ 2 := by ring
  have hlim_h₀ := tendsto_integral_sq_convStep_zero_of_continuous P hsupp h₀ hh₀_int0
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hlim_h₀.eventually (gt_mem_nhds (by positivity : 0 < r / 4)))
  have hS_prob : IsProbabilityMeasure S := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hint_g : Integrable g U :=
      Integrable.of_bound hg_meas.aestronglyMeasurable M
        (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hg_bd x)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_g (ae_of_all _ hg_nn), hg_int,
      ENNReal.ofReal_one]⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  have : IsProbabilityMeasure (mconvPow P n) := instIsProbabilityMeasureMconvPow P n
  let φn : G → ℝ := (convStep P)^[n] g
  obtain ⟨hφn_meas, hφn_bd⟩ := iterate_convStep_bdd P hg_meas hg_bd n
  have hφn_nn : ∀ x, 0 ≤ φn x := iterate_convStep_nonneg P hg_nn n
  have hS_eq : mconvPow P n ∗ₘ S = U.withDensity (fun z ↦ ENNReal.ofReal (φn z)) :=
    mconvPow_mconv_withDensity_haarProbMeasure P hg_meas hg_nn hg_bd n
  have hac : mconvPow P n ∗ₘ S ≪ U := hS_eq ▸ withDensity_absolutelyContinuous U _
  have hrn : (mconvPow P n ∗ₘ S).rnDeriv U =ᵐ[U] fun z ↦ ENNReal.ofReal (φn z) :=
    hS_eq ▸ Measure.rnDeriv_withDensity U hφn_meas.ennreal_ofReal
  have hkl_chi : klDiv (mconvPow P n ∗ₘ S) U ≤
      ENNReal.ofReal (∫ z, (φn z - 1) ^ 2 ∂U) := by
    refine (klDiv_le_chiSqDiv (mconvPow P n ∗ₘ S) U).trans ?_
    rw [chiSqDiv_of_ac hac]
    have hae : (fun z ↦ ENNReal.ofReal ((((mconvPow P n ∗ₘ S).rnDeriv U z).toReal - 1) ^ 2)) =ᵐ[U]
        fun z ↦ ENNReal.ofReal ((φn z - 1) ^ 2) :=
      hrn.mono fun z hz ↦ by dsimp only; rw [hz, ENNReal.toReal_ofReal (hφn_nn z)]
    rw [lintegral_congr_ae hae]
    have hint_phi : Integrable (fun z ↦ (φn z - 1) ^ 2) U := by
      have hm_phi : MemLp (fun z ↦ φn z - 1) 2 U :=
        MemLp.of_bound (hφn_meas.sub measurable_const).aestronglyMeasurable (M + 1)
          (ae_of_all _ fun z ↦ by
            rw [Real.norm_eq_abs]
            exact (abs_sub _ _).trans (by linarith [hφn_bd z, show |(1 : ℝ)| = 1 by norm_num]))
      exact hm_phi.integrable_sq
    rw [ofReal_integral_eq_lintegral_ofReal hint_phi (ae_of_all _ fun _ ↦ sq_nonneg _)]
  have hdiff_eq : (fun z ↦ φn z - 1) = (convStep P)^[n] u₁ :=
    (iterate_convStep_sub_one P hg_meas hg_bd n).symm
  have hsplit_fn : (convStep P)^[n] u₁ =
      fun z ↦ (convStep P)^[n] (fun x ↦ u₁ x - h₀ x) z + (convStep P)^[n] ⇑h₀ z := by
    ext z
    have hs := iterate_convStep_sub P hu₁_meas hu₁_bd h₀.continuous.measurable
      (fun x ↦ h₀.norm_coe_le_norm x) n
    have hval := congrFun hs z
    linarith
  have hw_meas : Measurable (fun x ↦ u₁ x - h₀ x) := hu₁_meas.sub h₀.continuous.measurable
  have hw_bd : ∀ x, |u₁ x - h₀ x| ≤ (M + 1) + ‖h₀‖ :=
    fun x ↦ (abs_sub _ _).trans (add_le_add (hu₁_bd x) (h₀.norm_coe_le_norm x))
  have hm_a : MemLp ((convStep P)^[n] (fun x ↦ u₁ x - h₀ x)) 2 U := by
    obtain ⟨hm, hbd⟩ := iterate_convStep_bdd P hw_meas hw_bd n
    exact MemLp.of_bound hm.aestronglyMeasurable ((M + 1) + ‖h₀‖)
      (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using hbd z)
  have hm_b : MemLp ((convStep P)^[n] ⇑h₀) 2 U := by
    obtain ⟨hm, hbd⟩ := iterate_convStep_bdd P h₀.continuous.measurable
      (fun x ↦ h₀.norm_coe_le_norm x) n
    exact MemLp.of_bound hm.aestronglyMeasurable ‖h₀‖
      (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using hbd z)
  have hint_sq_phi : ∫ z, (φn z - 1) ^ 2 ∂U ≤
      2 * (∫ z, ((convStep P)^[n] (fun x ↦ u₁ x - h₀ x) z) ^ 2 ∂U) +
        2 * (∫ z, ((convStep P)^[n] ⇑h₀ z) ^ 2 ∂U) := by
    simp_rw [congrFun hdiff_eq, congrFun hsplit_fn]
    have hmono : ∫ z, ((convStep P)^[n] (fun x ↦ u₁ x - h₀ x) z + (convStep P)^[n] ⇑h₀ z) ^ 2 ∂U ≤
        ∫ z, (2 * ((convStep P)^[n] (fun x ↦ u₁ x - h₀ x) z) ^ 2 +
          2 * ((convStep P)^[n] ⇑h₀ z) ^ 2) ∂U := by
      refine integral_mono (hm_a.add hm_b).integrable_sq
        ((hm_a.integrable_sq.const_mul 2).add (hm_b.integrable_sq.const_mul 2)) fun z ↦ ?_
      nlinarith [sq_nonneg (((convStep P)^[n] (fun x ↦ u₁ x - h₀ x) z) - (convStep P)^[n] ⇑h₀ z)]
    refine hmono.trans_eq ?_
    rw [integral_add (f := fun z ↦ 2 * ((convStep P)^[n] (fun x ↦ u₁ x - h₀ x) z) ^ 2)
        (g := fun z ↦ 2 * ((convStep P)^[n] ⇑h₀ z) ^ 2)
        (hm_a.integrable_sq.const_mul 2) (hm_b.integrable_sq.const_mul 2),
      integral_const_mul, integral_const_mul]
  have hcontract := integral_sq_iterate_convStep_le P hw_meas hw_bd n
  have hδ_sq : δ ^ 2 = r / 16 := Real.sq_sqrt (by positivity)
  have hN_lt : ∫ z, ((convStep P)^[n] ⇑h₀ z) ^ 2 ∂U < r / 4 := hN n hn
  have htot : ∫ z, (φn z - 1) ^ 2 ∂U < r := by
    calc ∫ z, (φn z - 1) ^ 2 ∂U
        ≤ 2 * (∫ z, ((convStep P)^[n] (fun x ↦ u₁ x - h₀ x) z) ^ 2 ∂U) +
            2 * (∫ z, ((convStep P)^[n] ⇑h₀ z) ^ 2 ∂U) := hint_sq_phi
      _ ≤ 2 * (∫ z, (u₁ z - h₀ z) ^ 2 ∂U) +
            2 * (∫ z, ((convStep P)^[n] ⇑h₀ z) ^ 2 ∂U) := by linarith
      _ ≤ 2 * (4 * δ ^ 2) + 2 * (∫ z, ((convStep P)^[n] ⇑h₀ z) ^ 2 ∂U) := by linarith
      _ < 2 * (4 * (r / 16)) + 2 * (r / 4) := by rw [hδ_sq]; linarith
      _ = r := by ring
  exact (hkl_chi.trans_lt ((ENNReal.ofReal_le_ofReal htot.le).trans_lt hr_lt)).le

/-- **Theorem 17 (`compgr6.tex:711-749`)**: if the support of `P`
is not contained in any coset of a proper closed subgroup of `G` and `D(S ‖ U) < ∞`, then
`D(P^{*n} * S ‖ U) → 0` as `n → ∞` (proved unconditionally without Theorem 15). -/
theorem tendsto_klDiv_mconvPow_mconv_zero {P S : Measure G} [IsProbabilityMeasure P]
    [IsProbabilityMeasure S] [P.Regular] (hsupp : HasNonCosetSupport P)
    (hfin : klDiv S (Measure.haarProbMeasure G) ≠ ⊤) :
    Tendsto (fun n : ℕ ↦ klDiv (mconvPow P n ∗ₘ S) (Measure.haarProbMeasure G)) atTop (𝓝 0) := by
  let U := Measure.haarProbMeasure G
  obtain ⟨hac, hllr⟩ := klDiv_ne_top_iff.mp hfin
  have hS_eq : U.withDensity (S.rnDeriv U) = S := Measure.withDensity_rnDeriv_eq S U hac
  let f : G → ℝ := fun x ↦ (S.rnDeriv U x).toReal
  have hf_meas : Measurable f := (Measure.measurable_rnDeriv S U).ennreal_toReal
  have hf_nn : ∀ x, 0 ≤ f x := fun _ ↦ ENNReal.toReal_nonneg
  have hf_int : Integrable f U := Measure.integrable_toReal_rnDeriv
  have hf_ae : (fun x ↦ ENNReal.ofReal (f x)) =ᵐ[U] S.rnDeriv U := by
    filter_upwards [Measure.rnDeriv_lt_top S U] with x hx
    exact ENNReal.ofReal_toReal hx.ne
  have hS_ofReal : S = U.withDensity (fun x ↦ ENNReal.ofReal (f x)) := by
    rw [← hS_eq]; exact withDensity_congr_ae hf_ae.symm
  have hS_eval : ∀ {s : Set G}, MeasurableSet s → S.real s = ∫ x in s, f x ∂U := fun {s} hs ↦ by
    rw [Measure.real_def, ← hS_eq, withDensity_apply _ hs]
    have hint_on : IntegrableOn f s U := hf_int.integrableOn
    rw [lintegral_congr_ae (ae_restrict_of_ae hf_ae.symm),
      ← ofReal_integral_eq_lintegral_ofReal hint_on (ae_of_all _ fun _ ↦ hf_nn _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ hf_nn _)]
  have hf_univ : ∫ x, f x ∂U = 1 := by
    simpa [probReal_univ] using (hS_eval MeasurableSet.univ).symm
  have hkl_int : Integrable (fun x ↦ klFun (f x)) U :=
    (integrable_klFun_rnDeriv_iff hac).mpr hllr
  have hflog_int : Integrable (fun x ↦ f x * Real.log (f x)) U := by
    have heq : (fun x ↦ f x * Real.log (f x)) = fun x ↦ klFun (f x) - (1 - f x) := by
      ext x; rw [klFun_apply]; ring
    rw [heq]
    exact hkl_int.sub ((integrable_const 1).sub hf_int)
  let B : ℕ → Set G := fun M ↦ {x : G | f x ≤ (M : ℝ)}
  have hB_meas : ∀ M : ℕ, MeasurableSet (B M) := fun M ↦ measurableSet_le hf_meas measurable_const
  have hBc_anti : Antitone (fun M : ℕ ↦ (B M)ᶜ) := fun M₁ M₂ hM x hx ↦ by
    simp only [B, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx ⊢
    exact (Nat.cast_le.mpr hM).trans_lt hx
  have hBc_inter : ⋂ M : ℕ, (B M)ᶜ = ∅ := by
    ext x; simp only [Set.mem_iInter, Set.mem_compl_iff, B, Set.mem_ofPred_eq, not_le,
      Set.mem_empty_iff_false, iff_false, not_forall, not_lt]
    exact exists_nat_ge (f x)
  have hq_lim : Tendsto (fun M : ℕ ↦ S.real (B M)ᶜ) atTop (𝓝 0) := by
    have hS_lim := tendsto_measure_iInter_atTop (fun M ↦ (hB_meas M).compl.nullMeasurableSet)
      hBc_anti ⟨0, measure_ne_top S _⟩
    rw [hBc_inter, measure_empty] at hS_lim
    have h1 : Tendsto (fun M : ℕ ↦ (S (B M)ᶜ).toReal) atTop (𝓝 (0 : ℝ≥0∞).toReal) :=
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hS_lim
    simpa [Measure.real_def] using h1
  have hint_tail_lim :
      Tendsto (fun M : ℕ ↦ ∫ x, (B M)ᶜ.indicator (fun y ↦ f y * Real.log (f y)) x ∂U)
        atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ x, (0 : ℝ) ∂U := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x * Real.log (f x)‖)
      (fun M ↦ hflog_int.aestronglyMeasurable.indicator (hB_meas M).compl) hflog_int.norm
      (fun M ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · by_cases hx : x ∈ (B M)ᶜ
      · simp only [Set.indicator_of_mem hx, le_rfl]
      · simp only [Set.indicator_of_notMem hx, norm_zero, norm_nonneg]
    · obtain ⟨M₀, hM₀⟩ := exists_nat_ge (f x)
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨M₀, fun M hM ↦ ?_⟩)
      have hnot : x ∉ (B M)ᶜ := by
        simp only [B, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, not_lt]
        exact hM₀.trans (Nat.cast_le.mpr hM)
      simp [hnot]
  have hqlog_lim :
      Tendsto (fun M : ℕ ↦ -(S.real (B M)ᶜ * Real.log (S.real (B M)ᶜ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℕ ↦ -(S.real (B M)ᶜ * Real.log (S.real (B M)ᶜ))) atTop
        (𝓝 (-(0 * Real.log 0))) :=
      (Real.continuous_mul_log.tendsto 0).neg.comp hq_lim
    simpa using h1
  have htail_tot_lim : Tendsto (fun M : ℕ ↦
      (∫ x, (B M)ᶜ.indicator (fun y ↦ f y * Real.log (f y)) x ∂U) -
        S.real (B M)ᶜ * Real.log (S.real (B M)ᶜ)) atTop (𝓝 0) := by
    simpa [sub_eq_add_neg] using hint_tail_lim.add hqlog_lim
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  obtain ⟨r, -, hr_pos, hr_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  rw [ENNReal.ofReal_pos] at hr_pos
  have hball : {y : ℝ | |y| < r / 3} ∈ 𝓝 (0 : ℝ) := by
    simpa [Metric.ball, Real.dist_eq] using
      Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < r / 3)
  have hev_M : ∀ᶠ M : ℕ in atTop,
      2 ≤ M ∧ S.real (B M)ᶜ < 1 / 2 ∧
        |(∫ x, (B M)ᶜ.indicator (fun y ↦ f y * Real.log (f y)) x ∂U) -
          S.real (B M)ᶜ * Real.log (S.real (B M)ᶜ)| < r / 3 :=
    (eventually_ge_atTop 2).and
      ((hq_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
        (htail_tot_lim.eventually hball))
  obtain ⟨M, hM2, hq_half, htail_bd⟩ := hev_M.exists
  let pM : ℝ := S.real (B M)
  let qM : ℝ := S.real (B M)ᶜ
  have hpq : pM + qM = 1 := by
    dsimp [pM, qM]
    rw [measureReal_add_measureReal_compl (hB_meas M), probReal_univ]
  have hp_pos : 0 < pM := by linarith
  by_cases hq0 : qM = 0
  · have hp1 : pM = 1 := by linarith
    have hSB_zero : S (B M)ᶜ = 0 := by
      by_contra hne
      have h0 : (S (B M)ᶜ).toReal = 0 := hq0
      exact (ENNReal.toReal_pos hne (measure_ne_top S _)).ne' h0
    have hS_ind : S = U.withDensity (fun x ↦ ENNReal.ofReal ((B M).indicator f x)) := by
      rw [hS_ofReal]
      refine withDensity_congr_ae ?_
      have hint_zero : ∫ x in (B M)ᶜ, f x ∂U = 0 := by
        simpa [Measure.real_def, hSB_zero] using (hS_eval (hB_meas M).compl).symm
      have hae_zero : ∀ᵐ x ∂U, x ∈ (B M)ᶜ → f x = 0 := by
        have h1 : (B M)ᶜ.indicator f =ᵐ[U] 0 := by
          rw [← integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x ↦ by
              by_cases hx : x ∈ (B M)ᶜ <;> simp [hx, hf_nn x])
            (hf_int.indicator (hB_meas M).compl), integral_indicator (hB_meas M).compl]
          exact hint_zero
        filter_upwards [h1] with x hx hxc
        simpa [hxc] using hx
      filter_upwards [hae_zero] with x hx
      by_cases hxB : x ∈ B M
      · simp [hxB]
      · simp [hxB, hx hxB]
    have hbd_g : ∀ x : G, |(B M).indicator f x| ≤ (M : ℝ) := fun x ↦ by
      by_cases hx : x ∈ B M
      · rw [Set.indicator_of_mem hx, abs_of_nonneg (hf_nn x)]
        exact hx
      · simp [hx]
    have hint_g : ∫ x, (B M).indicator f x ∂U = 1 := by
      rw [integral_indicator (hB_meas M), ← hS_eval (hB_meas M)]
      exact hp1
    have ht1 := tendsto_klDiv_mconvPow_mconv_zero_of_bdd P hsupp
      (hf_meas.indicator (hB_meas M)) (fun x ↦ Set.indicator_nonneg (fun _ _ ↦ hf_nn _) x)
      hbd_g hint_g
    rw [← hS_ind] at ht1
    exact ENNReal.tendsto_atTop_zero.mp ht1 ε hε
  · have hq_pos : 0 < qM := lt_of_le_of_ne measureReal_nonneg (Ne.symm hq0)
    let p_nn : ℝ≥0 := ⟨pM, hp_pos.le⟩
    let q_nn : ℝ≥0 := ⟨qM, hq_pos.le⟩
    have hpq_nn : p_nn + q_nn = 1 := NNReal.eq hpq
    let g₁ : G → ℝ := fun x ↦ pM⁻¹ * (B M).indicator f x
    let g₂ : G → ℝ := fun x ↦ qM⁻¹ * (B M)ᶜ.indicator f x
    have hg₁_meas : Measurable g₁ := measurable_const.mul (hf_meas.indicator (hB_meas M))
    have hg₂_meas : Measurable g₂ := measurable_const.mul (hf_meas.indicator (hB_meas M).compl)
    have hg₁_nn : ∀ x, 0 ≤ g₁ x := fun x ↦
      mul_nonneg (inv_nonneg.mpr hp_pos.le) (Set.indicator_nonneg (fun _ _ ↦ hf_nn _) x)
    have hg₂_nn : ∀ x, 0 ≤ g₂ x := fun x ↦
      mul_nonneg (inv_nonneg.mpr hq_pos.le) (Set.indicator_nonneg (fun _ _ ↦ hf_nn _) x)
    have hg₁_bd : ∀ x, |g₁ x| ≤ pM⁻¹ * (M : ℝ) := fun x ↦ by
      rw [abs_of_nonneg (hg₁_nn x)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hp_pos.le)
      by_cases hx : x ∈ B M
      · simpa [Set.indicator_of_mem hx, B] using hx
      · simp [Set.indicator_of_notMem hx]
    have hg₁_int : ∫ x, g₁ x ∂U = 1 := by
      dsimp [g₁]
      rw [integral_const_mul, integral_indicator (hB_meas M), ← hS_eval (hB_meas M)]
      exact inv_mul_cancel₀ hp_pos.ne'
    have hg₂_int : ∫ x, g₂ x ∂U = 1 := by
      dsimp [g₂]
      rw [integral_const_mul, integral_indicator (hB_meas M).compl, ← hS_eval (hB_meas M).compl]
      exact inv_mul_cancel₀ hq_pos.ne'
    let S₁ : Measure G := U.withDensity (fun x ↦ ENNReal.ofReal (g₁ x))
    let S₂ : Measure G := U.withDensity (fun x ↦ ENNReal.ofReal (g₂ x))
    have hS₁_prob : IsProbabilityMeasure S₁ := ⟨by
      rw [withDensity_apply _ .univ, setLIntegral_univ]
      have hint1 : Integrable g₁ U :=
        Integrable.of_bound hg₁_meas.aestronglyMeasurable (pM⁻¹ * M)
          (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hg₁_bd x)
      rw [← ofReal_integral_eq_lintegral_ofReal hint1 (ae_of_all _ hg₁_nn), hg₁_int,
        ENNReal.ofReal_one]⟩
    have hS₂_prob : IsProbabilityMeasure S₂ := ⟨by
      rw [withDensity_apply _ .univ, setLIntegral_univ]
      have hint2 : Integrable g₂ U := (hf_int.indicator (hB_meas M).compl).const_mul qM⁻¹
      rw [← ofReal_integral_eq_lintegral_ofReal hint2 (ae_of_all _ hg₂_nn), hg₂_int,
        ENNReal.ofReal_one]⟩
    have hS_split : S = p_nn • S₁ + q_nn • S₂ := by
      rw [hS_ofReal]
      ext s hs
      rw [withDensity_apply _ hs, add_apply, Measure.coe_nnreal_smul_apply,
        Measure.coe_nnreal_smul_apply]
      calc ∫⁻ a in s, ENNReal.ofReal (f a) ∂U
          = ∫⁻ a in s, ((p_nn : ℝ≥0∞) * ENNReal.ofReal (g₁ a) +
              (q_nn : ℝ≥0∞) * ENNReal.ofReal (g₂ a)) ∂U := by
            refine setLIntegral_congr_fun hs fun x _ ↦ ?_
            have h1 : (p_nn : ℝ≥0∞) * ENNReal.ofReal (g₁ x) =
                ENNReal.ofReal ((B M).indicator f x) := by
              rw [ENNReal.coe_nnreal_eq, show (p_nn : ℝ) = pM from rfl,
                ← ENNReal.ofReal_mul hp_pos.le]
              dsimp [g₁]
              rw [mul_inv_cancel_left₀ hp_pos.ne']
            have h2 : (q_nn : ℝ≥0∞) * ENNReal.ofReal (g₂ x) =
                ENNReal.ofReal ((B M)ᶜ.indicator f x) := by
              rw [ENNReal.coe_nnreal_eq, show (q_nn : ℝ) = qM from rfl,
                ← ENNReal.ofReal_mul hq_pos.le]
              dsimp [g₂]
              rw [mul_inv_cancel_left₀ hq_pos.ne']
            rw [h1, h2, ← ENNReal.ofReal_add (Set.indicator_nonneg (fun _ _ ↦ hf_nn _) x)
              (Set.indicator_nonneg (fun _ _ ↦ hf_nn _) x)]
            by_cases hx : x ∈ B M <;> simp [hx]
        _ = (∫⁻ a in s, (p_nn : ℝ≥0∞) * ENNReal.ofReal (g₁ a) ∂U) +
              (∫⁻ a in s, (q_nn : ℝ≥0∞) * ENNReal.ofReal (g₂ a) ∂U) :=
            lintegral_add_left (measurable_const.mul hg₁_meas.ennreal_ofReal) _
        _ = (p_nn : ℝ≥0∞) * S₁ s + (q_nn : ℝ≥0∞) * S₂ s := by
            rw [lintegral_const_mul _ hg₁_meas.ennreal_ofReal,
              lintegral_const_mul _ hg₂_meas.ennreal_ofReal,
              withDensity_apply _ hs, withDensity_apply _ hs]
    have hS₂_kl_aux :
        (klDiv S₂ U ≠ ⊤) ∧
          qM * (klDiv S₂ U).toReal ≤
            (∫ x, (B M)ᶜ.indicator (fun y ↦ f y * Real.log (f y)) x ∂U) - qM * Real.log qM := by
      have hac₂ : S₂ ≪ U := withDensity_absolutelyContinuous U _
      have hrn₂ : S₂.rnDeriv U =ᵐ[U] fun x ↦ ENNReal.ofReal (g₂ x) :=
        Measure.rnDeriv_withDensity U hg₂_meas.ennreal_ofReal
      have hkl_ae : (fun x ↦ klFun ((S₂.rnDeriv U x).toReal)) =ᵐ[U] fun x ↦ klFun (g₂ x) :=
        hrn₂.mono fun x hx ↦ by
          dsimp only at hx ⊢
          rw [hx, ENNReal.toReal_ofReal (hg₂_nn x)]
      have hg₂_int' : Integrable g₂ U := (hf_int.indicator (hB_meas M).compl).const_mul qM⁻¹
      have hg₂log_eq : (fun x ↦ g₂ x * Real.log (g₂ x)) =
          fun x ↦ qM⁻¹ * (B M)ᶜ.indicator (fun y ↦ f y * Real.log (f y)) x -
            (qM⁻¹ * Real.log qM) * (B M)ᶜ.indicator f x := by
        ext x
        by_cases hx : x ∈ (B M)ᶜ
        · have hfx_pos : 0 < f x := by
            have hxgt : (M : ℝ) < f x := by simpa [B] using hx
            have h2le : (2 : ℝ) ≤ M := by exact_mod_cast hM2
            linarith
          simp only [g₂, Set.indicator_of_mem hx, Real.log_mul (inv_pos.mpr hq_pos).ne' hfx_pos.ne',
            Real.log_inv]
          ring
        · simp [g₂, hx]
      have hg₂log_int : Integrable (fun x ↦ g₂ x * Real.log (g₂ x)) U := by
        rw [hg₂log_eq]
        exact ((hflog_int.indicator (hB_meas M).compl).const_mul _).sub
          ((hf_int.indicator (hB_meas M).compl).const_mul _)
      have hkl₂_int : Integrable (fun x ↦ klFun (g₂ x)) U := by
        have heq : (fun x ↦ klFun (g₂ x)) = fun x ↦ g₂ x * Real.log (g₂ x) + (1 - g₂ x) := by
          ext x; rw [klFun_apply]; ring
        rw [heq]
        exact hg₂log_int.add ((integrable_const 1).sub hg₂_int')
      have hllr₂ : Integrable (llr S₂ U) S₂ :=
        (integrable_klFun_rnDeriv_iff hac₂).mp (hkl₂_int.congr hkl_ae.symm)
      have hfin₂ : klDiv S₂ U ≠ ⊤ := klDiv_ne_top_iff.mpr ⟨hac₂, hllr₂⟩
      refine ⟨hfin₂, ?_⟩
      rw [toReal_klDiv_eq_integral_klFun hac₂, integral_congr_ae hkl_ae]
      have hval : ∫ x, klFun (g₂ x) ∂U =
          qM⁻¹ * (∫ x, (B M)ᶜ.indicator (fun y ↦ f y * Real.log (f y)) x ∂U) - Real.log qM := by
        have h1 : (fun x ↦ klFun (g₂ x)) = fun x ↦ g₂ x * Real.log (g₂ x) + (1 - g₂ x) := by
          ext x; rw [klFun_apply]; ring
        have hint_1sub : ∫ x, (1 - g₂ x) ∂U = 0 := by
          rw [integral_sub (integrable_const 1) hg₂_int', integral_const, probReal_univ, one_smul,
            hg₂_int, sub_self]
        have hint_g2log : ∫ x, g₂ x * Real.log (g₂ x) ∂U =
            qM⁻¹ * (∫ x, (B M)ᶜ.indicator (fun y ↦ f y * Real.log (f y)) x ∂U) -
              Real.log qM := by
          rw [hg₂log_eq, integral_sub
              (f := fun x ↦ qM⁻¹ * (B M)ᶜ.indicator (fun y ↦ f y * Real.log (f y)) x)
              (g := fun x ↦ (qM⁻¹ * Real.log qM) * (B M)ᶜ.indicator f x)
              ((hflog_int.indicator (hB_meas M).compl).const_mul _)
              ((hf_int.indicator (hB_meas M).compl).const_mul _),
            integral_const_mul, integral_const_mul,
            integral_indicator (hB_meas M).compl, integral_indicator (hB_meas M).compl,
            ← hS_eval (hB_meas M).compl]
          change qM⁻¹ * _ - (qM⁻¹ * Real.log qM) * qM = _
          rw [mul_assoc, mul_comm (Real.log qM) qM, ← mul_assoc, inv_mul_cancel₀ hq_pos.ne',
            one_mul]
        rw [h1, integral_add (f := fun x ↦ g₂ x * Real.log (g₂ x)) (g := fun x ↦ 1 - g₂ x)
          hg₂log_int ((integrable_const 1).sub hg₂_int'), hint_1sub, add_zero, hint_g2log]
      rw [hval, mul_sub, ← mul_assoc, mul_inv_cancel₀ hq_pos.ne', one_mul]
    have hq_kl_le : (q_nn : ℝ≥0∞) * klDiv S₂ U ≤ ENNReal.ofReal (r / 3) := by
      have h_eq : (q_nn : ℝ≥0∞) * klDiv S₂ U = ENNReal.ofReal (qM * (klDiv S₂ U).toReal) := by
        conv_lhs => rw [← ENNReal.ofReal_toReal hS₂_kl_aux.1, ENNReal.coe_nnreal_eq]
        change ENNReal.ofReal qM * ENNReal.ofReal (klDiv S₂ U).toReal = _
        rw [← ENNReal.ofReal_mul hq_pos.le]
      rw [h_eq]
      exact ENNReal.ofReal_le_ofReal (hS₂_kl_aux.2.trans (abs_le.mp htail_bd.le).2)
    have ht1 := tendsto_klDiv_mconvPow_mconv_zero_of_bdd P hsupp hg₁_meas hg₁_nn hg₁_bd hg₁_int
    obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.mp ht1 (ENNReal.ofReal (r / 3))
      (ENNReal.ofReal_pos.mpr (by positivity))
    refine ⟨N, fun n hn ↦ ?_⟩
    have : IsProbabilityMeasure (mconvPow P n) := instIsProbabilityMeasureMconvPow P n
    have hsmul_coe : ∀ (c : ℝ≥0) (ν : Measure G), c • ν = (c : ℝ≥0∞) • ν := fun c ν ↦ by
      ext s _; simp
    have hconv_split : mconvPow P n ∗ₘ S =
        p_nn • (mconvPow P n ∗ₘ S₁) + q_nn • (mconvPow P n ∗ₘ S₂) := by
      rw [hS_split, Measure.mconv_add, hsmul_coe p_nn S₁, hsmul_coe q_nn S₂,
        Measure.mconv_smul_right, Measure.mconv_smul_right, ← hsmul_coe p_nn, ← hsmul_coe q_nn]
    have hkl_conv : klDiv (mconvPow P n ∗ₘ S) U ≤
        (p_nn : ℝ≥0∞) * klDiv (mconvPow P n ∗ₘ S₁) U +
          (q_nn : ℝ≥0∞) * klDiv (mconvPow P n ∗ₘ S₂) U := by
      rw [hconv_split]
      exact TauCeti.klDiv_smul_add_smul_le hpq_nn
    have hcontract₂ : klDiv (mconvPow P n ∗ₘ S₂) U ≤ klDiv S₂ U :=
      klDiv_mconv_haarProbMeasure_le_right (mconvPow P n) S₂
    have h1 : (p_nn : ℝ≥0∞) * klDiv (mconvPow P n ∗ₘ S₁) U ≤ ENNReal.ofReal (r / 3) := by
      calc (p_nn : ℝ≥0∞) * klDiv (mconvPow P n ∗ₘ S₁) U
          ≤ 1 * klDiv (mconvPow P n ∗ₘ S₁) U := by
            gcongr; exact ENNReal.coe_le_one_iff.mpr (by change pM ≤ 1; linarith)
        _ = klDiv (mconvPow P n ∗ₘ S₁) U := one_mul _
        _ ≤ ENNReal.ofReal (r / 3) := hN n hn
    have h2 : (q_nn : ℝ≥0∞) * klDiv (mconvPow P n ∗ₘ S₂) U ≤ ENNReal.ofReal (r / 3) :=
      (by gcongr : (q_nn : ℝ≥0∞) * klDiv (mconvPow P n ∗ₘ S₂) U ≤
        (q_nn : ℝ≥0∞) * klDiv S₂ U).trans hq_kl_le
    refine le_of_lt ?_
    calc klDiv (mconvPow P n ∗ₘ S) U
        ≤ ENNReal.ofReal (r / 3) + ENNReal.ofReal (r / 3) := hkl_conv.trans (add_le_add h1 h2)
      _ = ENNReal.ofReal (2 * r / 3) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
      _ < ε := ((ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr (by linarith)).trans hr_lt

/-- Right-convolution form of Theorem `konvergens` (`compgr6.tex:711-750`):
`D(S * P^{*n} ‖ U) → 0` as `n → ∞`. -/
theorem tendsto_klDiv_mconv_mconvPow_zero {S P : Measure G} [IsProbabilityMeasure S]
    [IsProbabilityMeasure P] [P.Regular] (hsupp : HasNonCosetSupport P)
    (hfin : klDiv S (Measure.haarProbMeasure G) ≠ ⊤) :
    Tendsto (fun n : ℕ ↦ klDiv (S ∗ₘ mconvPow P n) (Measure.haarProbMeasure G)) atTop (𝓝 0) := by
  have : IsProbabilityMeasure P.inv :=
    ⟨by rw [Measure.inv_def, Measure.map_apply continuous_inv.measurable .univ]; simp⟩
  have : IsProbabilityMeasure S.inv :=
    ⟨by rw [Measure.inv_def, Measure.map_apply continuous_inv.measurable .univ]; simp⟩
  have : P.inv.Regular := by
    change (P.map (Homeomorph.inv G)).Regular
    exact Measure.Regular.map (Homeomorph.inv G)
  have hfin_inv : klDiv S.inv (Measure.haarProbMeasure G) ≠ ⊤ := by
    rwa [klDiv_inv_haarProbMeasure]
  have ht := tendsto_klDiv_mconvPow_mconv_zero (hasNonCosetSupport_inv hsupp) hfin_inv
  refine ht.congr fun n ↦ ?_
  have : IsProbabilityMeasure (mconvPow P n) := instIsProbabilityMeasureMconvPow P n
  rw [← klDiv_inv_haarProbMeasure (S ∗ₘ mconvPow P n), mconv_inv_haar, mconvPow_inv]

/-- Second-countable variant of Theorem 17 (`compgr6.tex:711-749`), where
`MeasurableMul₂ G` and `P.Regular` hold automatically. -/
theorem tendsto_klDiv_mconvPow_mconv_zero_of_secondCountable {H : Type*} [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {P S : Measure H}
    [IsProbabilityMeasure P] [IsProbabilityMeasure S] (hsupp : HasNonCosetSupport P)
    (hfin : klDiv S (Measure.haarProbMeasure H) ≠ ⊤) :
    Tendsto (fun n : ℕ ↦ klDiv (mconvPow P n ∗ₘ S) (Measure.haarProbMeasure H)) atTop (𝓝 0) := by
  have : MeasurableMul₂ H := ContinuousMul.measurableMul₂
  have : P.Regular := inferInstance
  exact tendsto_klDiv_mconvPow_mconv_zero hsupp hfin

end TheoremKonvergens

/-! ### 2. Corollaries of Theorem 17 (Corollaries 18–21, `compgr6.tex:753-824`) -/

section Corollaries

/-- **Corollary 18 (`compgr6.tex:753-759`)**:
`D(P^{*n} ‖ U) → 0` when `P` has non-coset support and `D(P ‖ U) < ∞`. -/
theorem tendsto_klDiv_mconvPow_zero {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableMul₂ G] {P : Measure G} [IsProbabilityMeasure P] [P.Regular]
    (hsupp : HasNonCosetSupport P) (hfin : klDiv P (Measure.haarProbMeasure G) ≠ ⊤) :
    Tendsto (fun n : ℕ ↦ klDiv (mconvPow P n) (Measure.haarProbMeasure G)) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  refine (tendsto_klDiv_mconvPow_mconv_zero hsupp hfin).congr fun n ↦ ?_
  rw [mconvPow_succ_right]

/-- Second-countable variant of Corollary 18 (`compgr6.tex:753-759`). -/
theorem tendsto_klDiv_mconvPow_zero_of_secondCountable {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {P : Measure G} [IsProbabilityMeasure P]
    (hsupp : HasNonCosetSupport P) (hfin : klDiv P (Measure.haarProbMeasure G) ≠ ⊤) :
    Tendsto (fun n : ℕ ↦ klDiv (mconvPow P n) (Measure.haarProbMeasure G)) atTop (𝓝 0) := by
  have : MeasurableMul₂ G := ContinuousMul.measurableMul₂
  have : P.Regular := inferInstance
  exact tendsto_klDiv_mconvPow_zero hsupp hfin

/-- **Uniform rate-distortion bound (`compgr6.tex:764-770`)**: when `P` has non-coset support and
`D(P ‖ U) < ∞`, `|(R_{P^{*n}}(δ)).toReal - (R_U(δ)).toReal| ≤ (D(P^{*n} ‖ U)).toReal → 0`
for all `1 ≤ n` and all `δ` where `R_U(δ) < ∞` (in particular on `(0, d_max)`). -/
theorem uniform_rateDistortion_mconvPow_bounds {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {d : G × G → ℝ} (hd : IsContinuousDistortion d) (hr : IsRightInvariantDistortion d)
    {P : Measure G} [IsProbabilityMeasure P] (hsupp : HasNonCosetSupport P)
    (hfin : klDiv P (Measure.haarProbMeasure G) ≠ ⊤) :
    (∀ {n : ℕ}, 1 ≤ n → ∀ {δ : ℝ}, rateDistortion d (Measure.haarProbMeasure G) δ ≠ ⊤ →
      |(rateDistortion d (mconvPow P n) δ).toReal -
          (rateDistortion d (Measure.haarProbMeasure G) δ).toReal| ≤
        (klDiv (mconvPow P n) (Measure.haarProbMeasure G)).toReal) ∧
    Tendsto (fun n : ℕ ↦ (klDiv (mconvPow P n) (Measure.haarProbMeasure G)).toReal)
      atTop (𝓝 0) := by
  have : T2Space G := t2Space_of_isContinuousDistortion hd
  have : SecondCountableTopology G := secondCountableTopology_of_isContinuousDistortion hd
  have : MeasurableMul₂ G := ContinuousMul.measurableMul₂
  refine ⟨fun {n} hn1 {δ} hfinU ↦ ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn1
    have : IsProbabilityMeasure (mconvPow P (k + 1)) := instIsProbabilityMeasureMconvPow P (k + 1)
    have : IsProbabilityMeasure (mconvPow P k) := instIsProbabilityMeasureMconvPow P k
    have hP_fin : klDiv (mconvPow P (k + 1)) (Measure.haarProbMeasure G) ≠ ⊤ := by
      rw [mconvPow_succ_right]
      exact ((klDiv_mconv_haarProbMeasure_le_right (mconvPow P k) P).trans_lt hfin.lt_top).ne
    have hsub := toReal_rateDistortion_sub_klDiv_le hd hr (mconvPow P (k + 1)) hfinU hP_fin
    exact abs_le.mpr ⟨by linarith [hsub.1], by linarith [hsub.2]⟩
  · have hkl : Tendsto (fun n : ℕ ↦ (klDiv (mconvPow P n) (Measure.haarProbMeasure G)).toReal)
        atTop (𝓝 (0 : ℝ≥0∞).toReal) :=
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
        (tendsto_klDiv_mconvPow_zero_of_secondCountable hsupp hfin)
    simpa using hkl

/-- **Uniform rate-distortion convergence (`compgr6.tex:764-770`)**: when `P` has non-coset
support and `D(P ‖ U) < ∞`, `R_{P^{*n}}` converges uniformly to `R_U` across all `δ` where
`R_U(δ) ≠ ⊤` (in particular on `(0, d_max)`). -/
theorem tendsto_toReal_rateDistortion_mconvPow_uniform {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {d : G × G → ℝ} (hd : IsContinuousDistortion d) (hr : IsRightInvariantDistortion d)
    {P : Measure G} [IsProbabilityMeasure P] (hsupp : HasNonCosetSupport P)
    (hfin : klDiv P (Measure.haarProbMeasure G) ≠ ⊤) :
    ∀ ε > 0, ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ {δ : ℝ},
      rateDistortion d (Measure.haarProbMeasure G) δ ≠ ⊤ →
        |(rateDistortion d (mconvPow P n) δ).toReal -
            (rateDistortion d (Measure.haarProbMeasure G) δ).toReal| < ε := by
  intro ε hε
  obtain ⟨hbd, hlim⟩ := uniform_rateDistortion_mconvPow_bounds hd hr hsupp hfin
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
  refine ⟨max N₀ 1, le_max_right _ _, fun n hn {δ} hfinU ↦ ?_⟩
  exact (hbd ((le_max_right N₀ 1).trans hn) hfinU).trans_lt (hN₀ n ((le_max_left N₀ 1).trans hn))

/-- Left convolution with a Gibbs measure satisfies `d(P_β ∗ Q, Q) ≤ gibbsDistortion d β` for
right-invariant continuous distortions `d` (`compgr6.tex:798`, corrected left placement). -/
theorem distortionOT_mconv_left_le_gibbsDistortion {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G]
    {d : G × G → ℝ} (hd : IsContinuousDistortion d) (hr : IsRightInvariantDistortion d)
    (β : ℝ) (Q : Measure G) [IsProbabilityMeasure Q] :
    have : IsProbabilityMeasure (gibbsMeasure d β) := isProbabilityMeasure_gibbsMeasure hd β
    distortionOT d ⟨gibbsMeasure d β ∗ₘ Q, inferInstance⟩ ⟨Q, inferInstance⟩ ≤
      gibbsDistortion d β := by
  have : SecondCountableTopology G := secondCountableTopology_of_isContinuousDistortion hd
  have : IsProbabilityMeasure (gibbsMeasure d β) := isProbabilityMeasure_gibbsMeasure hd β
  let S := gibbsMeasure d β
  let m : G × G → G × G := fun q ↦ (q.1 * q.2, q.2)
  have hm : Measurable m := measurable_mul.prodMk measurable_snd
  let π : Measure (G × G) := (S.prod Q).map m
  have hπ_prob : IsProbabilityMeasure π :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hπ_coup : TauCeti.IsCoupling π (S ∗ₘ Q) Q := by
    refine ⟨?_, ?_⟩
    · dsimp only [π]
      rw [Measure.fst, Measure.map_map measurable_fst hm]
      rfl
    · dsimp only [π]
      rw [Measure.snd, Measure.map_map measurable_snd hm]
      change (S.prod Q).map Prod.snd = Q
      simp
  refine (distortionOT_le_integral hd hπ_coup).trans_eq ?_
  dsimp only [π]
  rw [integral_map hm.aemeasurable hd.continuous_d.aestronglyMeasurable]
  have hd_eq : (fun q : G × G ↦ d (m q)) = fun q : G × G ↦ d (q.1, 1) := by
    funext ⟨x, y⟩
    have h1 := (isRightInvariantDistortion_iff d).mp hr x 1 y
    simpa [m] using h1
  rw [hd_eq]
  have hint : Integrable (fun q : G × G ↦ d (q.1, 1)) (S.prod Q) :=
    (hd.continuous_d.comp (continuous_fst.prodMk
      continuous_const)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_prod _ hint]
  simp [integral_const, gibbsDistortion_def, S]

/-- **Corollary 20 (`compgr6.tex:774-806`), OT-distance form**:
if `P` has non-coset support (without requiring `D(P ‖ U) < ∞`), then
`d(P^{*n}, U) → 0` as `n → ∞`. -/
theorem tendsto_distortionOT_mconvPow_haarProbMeasure {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {d : G × G → ℝ} (hd : IsContinuousDistortion d) (hr : IsRightInvariantDistortion d)
    {P : Measure G} [IsProbabilityMeasure P] (hsupp : HasNonCosetSupport P) :
    Tendsto (fun n : ℕ ↦
        distortionOT d ⟨mconvPow P n, instIsProbabilityMeasureMconvPow P n⟩
          ⟨Measure.haarProbMeasure G, inferInstance⟩)
      atTop (𝓝 0) := by
  have : T2Space G := t2Space_of_isContinuousDistortion hd
  have : SecondCountableTopology G := secondCountableTopology_of_isContinuousDistortion hd
  have : MeasurableMul₂ G := ContinuousMul.measurableMul₂
  have : P.Regular := inferInstance
  let U := Measure.haarProbMeasure G
  let UP : ProbabilityMeasure G := ⟨U, inferInstance⟩
  let μ : ℕ → ProbabilityMeasure G := fun n ↦ ⟨mconvPow P n, instIsProbabilityMeasureMconvPow P n⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨f₂, hf2c, -, hf20, -, htri⟩ := exists_distortionOT_triangle_substitute hd
  have hf2_contAt : ContinuousAt f₂ 0 := hf2c.continuousAt
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hf2_contAt (ε / 2) (half_pos hε)
  obtain ⟨β, hβ⟩ := eventually_atBot.mp
    ((Metric.tendsto_nhds.mp (tendsto_gibbsDistortion_atBot hd)) η hη_pos)
  let β₀ := β
  have hβ_lt : gibbsDistortion d β₀ < η := by
    have h1 := hβ β₀ le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (gibbsDistortion_nonneg hd β₀)] at h1
  let S := gibbsMeasure d β₀
  have : IsProbabilityMeasure S := isProbabilityMeasure_gibbsMeasure hd β₀
  have hkl_fin : klDiv S U ≠ ⊤ := klDiv_gibbsMeasure_ne_top hd β₀
  have hkl_lim := tendsto_klDiv_mconv_mconvPow_zero hsupp hkl_fin
  let δ₁ : ℝ := (ε / 2) / (dMax d + 1)
  have hδ₁_pos : 0 < δ₁ := div_pos (half_pos hε) (by linarith [dMax_nonneg hd])
  have hkl_ev := (ENNReal.tendsto_atTop_zero.mp hkl_lim) (ENNReal.ofReal (δ₁ ^ 2 / 4))
    (ENNReal.ofReal_pos.mpr (by positivity))
  obtain ⟨N, hN⟩ := hkl_ev
  refine ⟨N, fun n hn ↦ ?_⟩
  have : IsProbabilityMeasure (mconvPow P n) := instIsProbabilityMeasureMconvPow P n
  let νn : ProbabilityMeasure G := ⟨S ∗ₘ mconvPow P n, inferInstance⟩
  have hleft_ot : distortionOT d νn (μ n) < η :=
    (distortionOT_mconv_left_le_gibbsDistortion hd hr β₀ (mconvPow P n)).trans_lt hβ_lt
  have hf2_lt : f₂ (distortionOT d νn (μ n)) < ε / 2 := by
    have hd_abs : |distortionOT d νn (μ n) - 0| < η := by
      rw [sub_zero, abs_of_nonneg (distortionOT_nonneg νn (μ n))]
      exact hleft_ot
    have hf_abs := hη hd_abs
    rw [hf20, Real.dist_eq, sub_zero] at hf_abs
    exact (le_abs_self _).trans_lt hf_abs
  have hetv_sq : etvDist νn.toMeasure U ^ 2 ≤ 2 * klDiv νn.toMeasure U :=
    TauCeti.etvDist_sq_le_two_mul_klDiv
  have hkl_lt : 2 * klDiv νn.toMeasure U < (ENNReal.ofReal δ₁) ^ 2 := by
    calc 2 * klDiv νn.toMeasure U
        ≤ 2 * ENNReal.ofReal (δ₁ ^ 2 / 4) := by gcongr; exact hN n hn
      _ = ENNReal.ofReal (δ₁ ^ 2 / 2) := by
          rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
      _ < ENNReal.ofReal (δ₁ ^ 2) :=
          (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hδ₁_pos)).mpr
            (by linarith [sq_pos_of_pos hδ₁_pos])
      _ = (ENNReal.ofReal δ₁) ^ 2 := by rw [sq, ENNReal.ofReal_mul hδ₁_pos.le, ← sq]
  have hetv_lt : etvDist νn.toMeasure U < ENNReal.ofReal δ₁ := by
    by_contra hge
    push Not at hge
    exact (pow_le_pow_left' hge 2).not_gt (hetv_sq.trans_lt hkl_lt)
  have htv_le : tvDist νn.toMeasure U ≤ δ₁ := by
    rw [tvDist]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hetv_lt.le).trans_eq
      (ENNReal.toReal_ofReal hδ₁_pos.le)
  have hot_U_lt : distortionOT d νn UP < ε / 2 := by
    calc distortionOT d νn UP
        ≤ (dMax d / 2) * tvDist νn.toMeasure U := distortionOT_le_dMax_mul_half_tvDist hd νn UP
      _ ≤ (dMax d / 2) * δ₁ := mul_le_mul_of_nonneg_left htv_le (by linarith [dMax_nonneg hd])
      _ < ε / 2 := by
          dsimp only [δ₁]
          rw [mul_div_assoc', div_lt_iff₀ (by linarith [dMax_nonneg hd])]
          nlinarith [dMax_nonneg hd]
  have htri_bd : |distortionOT d (μ n) UP - distortionOT d νn UP| ≤ f₂ (distortionOT d νn (μ n)) :=
    (htri (μ n) UP νn).1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (distortionOT_nonneg (μ n) UP)]
  linarith [(abs_le.mp htri_bd).2]

/-- **Corollary 20 (`compgr6.tex:774-806`), weak-convergence form**:
if `P` has non-coset support (without requiring `D(P ‖ U) < ∞`), then `P^{*n} → U` in the weak
topology on `ProbabilityMeasure G`. -/
theorem tendsto_mconvPow_haarProbMeasure {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {d : G × G → ℝ} (hd : IsContinuousDistortion d) (hr : IsRightInvariantDistortion d)
    {P : Measure G} [IsProbabilityMeasure P] (hsupp : HasNonCosetSupport P) :
    Tendsto (fun n : ℕ ↦ (mconvPow P n).toProbabilityMeasure)
      atTop (𝓝 (Measure.haarProbMeasure G).toProbabilityMeasure) := by
  let UP : ProbabilityMeasure G := (Measure.haarProbMeasure G).toProbabilityMeasure
  let μ : ℕ → ProbabilityMeasure G := fun n ↦ (mconvPow P n).toProbabilityMeasure
  change Tendsto μ atTop (𝓝 UP)
  rw [tendsto_nhds]
  intro B hB hUP
  obtain ⟨r, hr_pos, hr_sub⟩ := (isOpen_probabilityMeasure_iff_distortionOT hd B).mp hB UP hUP
  have hot := tendsto_distortionOT_mconvPow_haarProbMeasure hd hr hsupp
  filter_upwards [hot.eventually (gt_mem_nhds hr_pos)] with n hn
  exact hr_sub hn

private lemma exists_haar_coupling_near_distortion {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {d : G × G → ℝ} (hd : IsContinuousDistortion d)
    {f₁ : ℝ → ℝ} (hf1c : Continuous f₁) (hf1m : Monotone f₁) (hf10 : f₁ 0 = 0)
    (hf1nn : ∀ t, 0 ≤ f₁ t) (hbound : ∀ x y z : G, |d (x, y) - d (z, y)| ≤ f₁ (d (z, x)))
    (P : ProbabilityMeasure G) {π : Measure (G × G)} [IsProbabilityMeasure π]
    (hfstπ : π.fst = P.toMeasure) :
    let f₂ : ℝ → ℝ := fun t ↦ f₁ (Real.sqrt (max 0 t)) + f₁ (dMax d) * Real.sqrt (max 0 t)
    ∃ τ : Measure (G × G), IsProbabilityMeasure τ ∧ Integrable d τ ∧
      τ.fst = Measure.haarProbMeasure G ∧ mutualInfo τ ≤ mutualInfo π ∧
      |∫ p, d p ∂τ - ∫ p, d p ∂π| ≤
        f₂ (distortionOT d P ⟨Measure.haarProbMeasure G, inferInstance⟩) := by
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
  have hmi_τ : mutualInfo τ ≤ mutualInfo π := by
    have hswap_fst : (τ.map Prod.swap).fst = π_swap.fst := by
      rw [Measure.fst, Measure.map_map measurable_fst measurable_swap]
      change τ.snd = π_swap.fst
      rw [hτ_snd, hπ_swap_fst]
    have hswap_snd : (τ.map Prod.swap).snd = U := by
      rw [Measure.snd, Measure.map_map measurable_snd measurable_swap]
      change τ.fst = U
      exact hτ_fst
    have hswap_eq : ∀ (μ : Measure (G × G)) [IsFiniteMeasure μ],
        mutualInfo (μ.map Prod.swap) = mutualInfo μ := by
      intro μ _
      have hf' : (μ.map Prod.swap).fst = μ.snd := by
        rw [Measure.fst, Measure.map_map measurable_fst measurable_swap]; rfl
      have hs' : (μ.map Prod.swap).snd = μ.fst := by
        rw [Measure.snd, Measure.map_map measurable_snd measurable_swap]; rfl
      rw [mutualInfo_def, mutualInfo_def, hf', hs', ← Measure.prod_swap]
      refine le_antisymm (klDiv_map_le _ _ MeasurableEquiv.prodComm.measurable) ?_
      have h := klDiv_map_le (μ.map MeasurableEquiv.prodComm)
        ((μ.fst.prod μ.snd).map MeasurableEquiv.prodComm) MeasurableEquiv.prodComm.symm.measurable
      rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h
    calc mutualInfo τ
        = mutualInfo (τ.map Prod.swap) := (hswap_eq τ).symm
      _ = klDiv ((Kernel.id ∥ₖ κ) ∘ₘ π_swap)
            ((Kernel.id ∥ₖ κ) ∘ₘ (π_swap.fst.prod P.toMeasure)) := by
          rw [mutualInfo_def, hprod_eq, ← hτ_swap, hswap_fst, hswap_snd]
      _ ≤ klDiv π_swap (π_swap.fst.prod P.toMeasure) :=
          klDiv_comp_right_le π_swap (π_swap.fst.prod P.toMeasure) (Kernel.id ∥ₖ κ)
      _ = mutualInfo π := by
          rw [← hσ_fst, ← hπ_swap_snd, ← mutualInfo_def]
          exact hswap_eq π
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
  have hdiff : |∫ q : G × G × G, d (q.2.2, q.1) ∂γ - ∫ q : G × G × G, d (q.2.1, q.1) ∂γ| ≤
      ∫ q : G × G × G, f₁ (ψ q) ∂γ := by
    rw [← integral_sub hint1 hint2, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono (hint1.sub hint2).norm hfψint fun q ↦ ?_
    rw [Real.norm_eq_abs]
    exact hbound q.2.2 q.1 q.2.1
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
  exact ⟨τ, hτ_prob, integrable_d_of_compact hd τ, hτ_fst, hmi_τ,
    by rw [hτ_int, hπ_int]; exact hdiff.trans hf2_int⟩

/-- **Corollary 21 (`compgr6.tex:808-824`), real-valued form**:
if `P` has non-coset support (even without assuming `D(P ‖ U) < ∞`), then
`R_{P^{*n}}(δ).toReal → R_U(δ).toReal` pointwise for every `δ ∈ (0, d_max)`. -/
theorem tendsto_toReal_rateDistortion_mconvPow_haarProbMeasure {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] {d : G × G → ℝ} (hd : IsContinuousDistortion d)
    (hr : IsRightInvariantDistortion d) {P : Measure G} [IsProbabilityMeasure P]
    (hsupp : HasNonCosetSupport P) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 (dMax d)) :
    Tendsto (fun n : ℕ ↦ (rateDistortion d (mconvPow P n) δ).toReal) atTop
      (𝓝 (rateDistortion d (Measure.haarProbMeasure G) δ).toReal) := by
  have : Nontrivial G := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have hd0 : dMax d = 0 := by
      rw [dMax_def]
      refine le_antisymm (ciSup_le fun (x, y) ↦ by
        rw [Subsingleton.elim x y, (hd.eq_zero_iff y y).mpr rfl])
        (le_ciSup_of_le (bddAbove_range_dist hd) (1, 1) (hd.nonneg 1 1))
    linarith [hδ.1, hδ.2]
  let U := Measure.haarProbMeasure G
  have hfinU : rateDistortion d U δ ≠ ⊤ := (rateDistortion_haarProbMeasure_eq_iSup hd hr hδ).1
  have hcontAt : ContinuousAt (fun x ↦ (rateDistortion d U x).toReal) δ :=
    (continuousOn_toReal_rateDistortion hd hr U).continuousAt (isOpen_Ioo.mem_nhds hδ)
  obtain ⟨f₁, hf1c, hf1m, hf10, hf1nn, hbound⟩ := lemmaUnif_repaired hd
  let f₂ : ℝ → ℝ := fun t ↦ f₁ (Real.sqrt (max 0 t)) + f₁ (dMax d) * Real.sqrt (max 0 t)
  have hf2c : Continuous f₂ :=
    (hf1c.comp (Real.continuous_sqrt.comp (continuous_const.max continuous_id))).add
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.max continuous_id)))
  have hf20 : f₂ 0 = 0 := by simp [f₂, hf10]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := Metric.continuousAt_iff.mp hcontAt (ε / 2) (half_pos hε)
  let η : ℝ := min (η₀ / 2) (min (δ / 2) ((dMax d - δ) / 2))
  have hη_pos : 0 < η := lt_min (half_pos hη₀_pos)
    (lt_min (half_pos hδ.1) (half_pos (sub_pos.mpr hδ.2)))
  have hf2_lim : Tendsto (fun n : ℕ ↦ f₂ (distortionOT d
      ⟨mconvPow P n, instIsProbabilityMeasureMconvPow P n⟩ ⟨U, inferInstance⟩))
      atTop (𝓝 0) := by
    rw [← hf20]
    exact hf2c.continuousAt.tendsto.comp
      (tendsto_distortionOT_mconvPow_haarProbMeasure hd hr hsupp)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hf2_lim.eventually (gt_mem_nhds hη_pos))
  refine ⟨N, fun n hn ↦ ?_⟩
  have : IsProbabilityMeasure (mconvPow P n) := instIsProbabilityMeasureMconvPow P n
  let Pn : ProbabilityMeasure G := ⟨mconvPow P n, inferInstance⟩
  have hf2_lt : f₂ (distortionOT d Pn ⟨U, inferInstance⟩) < η := hN n hn
  have hle_U : rateDistortion d (mconvPow P n) δ ≤ rateDistortion d U δ :=
    rateDistortion_le_haarProbMeasure hd hr (mconvPow P n) δ
  have hfin_Pn : rateDistortion d (mconvPow P n) δ ≠ ⊤ := ne_top_of_le_ne_top hfinU hle_U
  have hlow_enn : ENNReal.ofReal ((rateDistortion d U δ).toReal - ε / 2) ≤
      rateDistortion d (mconvPow P n) δ := by
    conv_rhs => rw [rateDistortion_def]
    refine le_iInf₂ fun π hπ ↦ le_iInf fun ⟨hintπ, hfstπ, hδπ⟩ ↦ ?_
    obtain ⟨τ, hτ_prob, hintτ, hfstτ, hmi_le, hdist_bd⟩ :=
      exists_haar_coupling_near_distortion hd hf1c hf1m hf10 hf1nn
        (fun x y z ↦ (hbound x y z).1) Pn hfstπ
    let δτ : ℝ := ∫ p, d p ∂τ
    have hdiff_lt : |δτ - δ| < η := by
      change |∫ p, d p ∂τ - δ| < η
      rw [← hδπ]
      exact hdist_bd.trans_lt hf2_lt
    have hδτ_Ioo : δτ ∈ Set.Ioo 0 (dMax d) := by
      have h1 := abs_lt.mp hdiff_lt
      have h2 : η ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have h3 : η ≤ (dMax d - δ) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
    have hdiff_η₀ : |δτ - δ| < η₀ := hdiff_lt.trans_le
      ((min_le_left _ _).trans (half_le_self hη₀_pos.le))
    have hr_close := hη₀ hdiff_η₀
    rw [Real.dist_eq] at hr_close
    have hr_low : (rateDistortion d U δ).toReal - ε / 2 ≤ (rateDistortion d U δτ).toReal := by
      linarith [(abs_lt.mp hr_close).1]
    have hτ_ge : rateDistortion d U δτ ≤ mutualInfo τ :=
      rateDistortion_le_mutualInfo hintτ hfstτ rfl
    calc ENNReal.ofReal ((rateDistortion d U δ).toReal - ε / 2)
        ≤ ENNReal.ofReal ((rateDistortion d U δτ).toReal) := ENNReal.ofReal_le_ofReal hr_low
      _ = rateDistortion d U δτ :=
          ENNReal.ofReal_toReal (rateDistortion_haarProbMeasure_eq_iSup hd hr hδτ_Ioo).1
      _ ≤ mutualInfo τ := hτ_ge
      _ ≤ mutualInfo π := hmi_le
  have hlow_r : (rateDistortion d U δ).toReal - ε / 2 ≤
      (rateDistortion d (mconvPow P n) δ).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hfin_Pn).mp hlow_enn
  have hup_r : (rateDistortion d (mconvPow P n) δ).toReal ≤ (rateDistortion d U δ).toReal :=
    ENNReal.toReal_mono hfinU hle_U
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Corollary 21 (`compgr6.tex:808-824`), `ℝ≥0∞` form**:
if `P` has non-coset support (even without assuming `D(P ‖ U) < ∞`), then
`rateDistortion d (mconvPow P n) δ → rateDistortion d U δ` pointwise for every `δ ∈ (0, d_max)`. -/
theorem tendsto_rateDistortion_mconvPow_haarProbMeasure {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {d : G × G → ℝ} (hd : IsContinuousDistortion d) (hr : IsRightInvariantDistortion d)
    {P : Measure G} [IsProbabilityMeasure P] (hsupp : HasNonCosetSupport P)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 (dMax d)) :
    Tendsto (fun n : ℕ ↦ rateDistortion d (mconvPow P n) δ) atTop
      (𝓝 (rateDistortion d (Measure.haarProbMeasure G) δ)) := by
  have : Nontrivial G := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have hd0 : dMax d = 0 := by
      rw [dMax_def]
      refine le_antisymm (ciSup_le fun (x, y) ↦ by
        rw [Subsingleton.elim x y, (hd.eq_zero_iff y y).mpr rfl])
        (le_ciSup_of_le (bddAbove_range_dist hd) (1, 1) (hd.nonneg 1 1))
    linarith [hδ.1, hδ.2]
  have hfinU : rateDistortion d (Measure.haarProbMeasure G) δ ≠ ⊤ :=
    (rateDistortion_haarProbMeasure_eq_iSup hd hr hδ).1
  have hlim := ENNReal.tendsto_ofReal
    (tendsto_toReal_rateDistortion_mconvPow_haarProbMeasure hd hr hsupp hδ)
  rw [ENNReal.ofReal_toReal hfinU] at hlim
  refine hlim.congr fun n ↦ ?_
  have : IsProbabilityMeasure (mconvPow P n) := instIsProbabilityMeasureMconvPow P n
  exact ENNReal.ofReal_toReal (rateDistortion_ne_top_of_mem_Ioo hd hr (mconvPow P n) hδ)

end Corollaries

end Papers.arxiv_0901_0015
