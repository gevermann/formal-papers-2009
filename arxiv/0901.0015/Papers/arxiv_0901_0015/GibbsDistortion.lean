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

public import Mathlib.MeasureTheory.Measure.Tilted
public import Papers.arxiv_0901_0015.RateDistortion

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Gibbs Family, Partition Function, and Critical Distortion Limits

This module formalizes the exponentially tilted Gibbs family `P_β`, partition function `Z(β)`,
and expected distortion `δ(β)` from Section 4 (`compgr6.tex:471-511`, `572-576`) of
Peter Harremoës, "Maximum Entropy on Compact Groups" (`arXiv:0901.0015`, staged 2009-03-29
revision).

## Main declarations

- `partitionFun`, `gibbsMeasure`, `gibbsDistortion`: partition function `Z(β)`, tilted Gibbs
  probability measure `P_β`, and expected Gibbs distortion `δ(β)`.
- `klDiv_gibbsMeasure_haarProbMeasure`, `toReal_klDiv_gibbsMeasure`: closed-form divergence
  `D(P_β ‖ U) = β * δ(β) - log Z(β)`.
- `hasDerivAt_partitionFun`, `hasDerivAt_gibbsDistortion`, `strictMono_gibbsDistortion`,
  `continuous_gibbsDistortion`: smoothness, variance derivative `δ'(β) = Var_{P_β}(d(·, 1))`,
  and strict monotonicity on nontrivial compact groups.
- `dMax_pos_of_nontrivial`, `dCrit_pos_of_nontrivial`, `dCrit_lt_dMax_of_nontrivial`,
  `tendsto_gibbsDistortion_atBot`, `tendsto_gibbsDistortion_atTop`, `range_gibbsDistortion`:
  limits `δ(-∞) = 0`, `δ(+∞) = d_max`, and bijection `Set.range (gibbsDistortion d) = (0, d_max)`.
- `distortionOT_gibbsMeasure_dirac_one_le`: bound `d(P_β, δ_1) ≤ δ(β)`.

## Source correspondence

- `compgr6.tex:471-511` (Theorem 11): `partitionFun`, `gibbsMeasure`,
  `gibbsDistortion`, `klDiv_gibbsMeasure_haarProbMeasure`, `hasDerivAt_partitionFun`,
  `hasDerivAt_gibbsDistortion`, `strictMono_gibbsDistortion`, `tendsto_gibbsDistortion_atBot`,
  `tendsto_gibbsDistortion_atTop`, `range_gibbsDistortion`.
- `compgr6.tex:574-576`: `gibbsDistortion_zero`, `dCrit_pos_of_nontrivial`,
  `dCrit_lt_dMax_of_nontrivial`.
- `compgr6.tex:798`: `distortionOT_gibbsMeasure_dirac_one_le`.
-/

public section

namespace Papers.arxiv_0901_0015

open Filter InformationTheory MeasureTheory Set
open scoped ENNReal NNReal Topology

section GibbsFamily

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- Partition function `Z(β) = ∫ exp(β * d(g, 1)) dU(g)` (`compgr6.tex:473-474`). -/
noncomputable def partitionFun (d : G × G → ℝ) (β : ℝ) : ℝ :=
  ∫ g, Real.exp (β * d (g, 1)) ∂(Measure.haarProbMeasure G)

/-- Definitional unfolding of `partitionFun`. -/
theorem partitionFun_def (d : G × G → ℝ) (β : ℝ) :
    partitionFun d β = ∫ g, Real.exp (β * d (g, 1)) ∂(Measure.haarProbMeasure G) := by
  rfl

/-- Exponentially tilted Gibbs measure `P_β` (`compgr6.tex:507-508`). -/
noncomputable def gibbsMeasure (d : G × G → ℝ) (β : ℝ) : Measure G :=
  (Measure.haarProbMeasure G).tilted fun g ↦ β * d (g, 1)

/-- Definitional unfolding of `gibbsMeasure`. -/
theorem gibbsMeasure_def (d : G × G → ℝ) (β : ℝ) :
    gibbsMeasure d β = (Measure.haarProbMeasure G).tilted fun g ↦ β * d (g, 1) := by
  rfl

/-- Expected distortion `δ(β) = E_{P_β}[d(g, 1)]` (`compgr6.tex:510-511`). -/
noncomputable def gibbsDistortion (d : G × G → ℝ) (β : ℝ) : ℝ :=
  ∫ g, d (g, 1) ∂(gibbsMeasure d β)

/-- Definitional unfolding of `gibbsDistortion`. -/
theorem gibbsDistortion_def (d : G × G → ℝ) (β : ℝ) :
    gibbsDistortion d β = ∫ g, d (g, 1) ∂(gibbsMeasure d β) := by
  rfl

/-- Integrability of `g ↦ exp (β * d (g, 1))` against Haar probability measure. -/
theorem integrable_exp_mul_d_one {d : G × G → ℝ} (hd : IsContinuousDistortion d)
    (β : ℝ) : Integrable (fun g : G ↦ Real.exp (β * d (g, 1))) (Measure.haarProbMeasure G) := by
  have : SecondCountableTopology G := secondCountableTopology_of_isContinuousDistortion hd
  have hcont : Continuous fun g : G ↦ Real.exp (β * d (g, 1)) :=
    Real.continuous_exp.comp (continuous_const.mul (hd.continuous_d.comp
      (continuous_id.prodMk continuous_const)))
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem partitionFun_pos {d : G × G → ℝ} (hd : IsContinuousDistortion d) (β : ℝ) :
    0 < partitionFun d β :=
  integral_exp_pos (integrable_exp_mul_d_one hd β)

@[simp]
theorem partitionFun_zero (d : G × G → ℝ) : partitionFun (G := G) d 0 = 1 := by
  simp [partitionFun]

@[simp]
theorem gibbsMeasure_zero (d : G × G → ℝ) :
    gibbsMeasure (G := G) d 0 = Measure.haarProbMeasure G := by
  simp [gibbsMeasure]

@[simp]
theorem gibbsDistortion_zero (d : G × G → ℝ) : gibbsDistortion (G := G) d 0 = dCrit d := by
  rw [gibbsDistortion_def, gibbsMeasure_zero, dCrit_def]

theorem isProbabilityMeasure_gibbsMeasure {d : G × G → ℝ} (hd : IsContinuousDistortion d)
    (β : ℝ) : IsProbabilityMeasure (gibbsMeasure d β) :=
  isProbabilityMeasure_tilted (integrable_exp_mul_d_one hd β)

theorem gibbsDistortion_eq_div (d : G × G → ℝ) (β : ℝ) :
    gibbsDistortion d β =
      (∫ g, d (g, 1) * Real.exp (β * d (g, 1)) ∂(Measure.haarProbMeasure G)) /
        partitionFun d β := by
  rw [gibbsDistortion_def, gibbsMeasure_def, integral_tilted]
  simp_rw [smul_eq_mul, partitionFun_def]
  have hfun : (fun g : G ↦ (Real.exp (β * d (g, 1)) /
        (∫ x, Real.exp (β * d (x, 1)) ∂(Measure.haarProbMeasure G))) * d (g, 1)) =
      fun g : G ↦ (d (g, 1) * Real.exp (β * d (g, 1))) /
        ∫ x, Real.exp (β * d (x, 1)) ∂(Measure.haarProbMeasure G) := by
    ext g; ring
  rw [hfun, integral_div]

theorem klDiv_gibbsMeasure_haarProbMeasure {d : G × G → ℝ} (hd : IsContinuousDistortion d)
    (β : ℝ) :
    klDiv (gibbsMeasure d β) (Measure.haarProbMeasure G) =
      ENNReal.ofReal (β * gibbsDistortion d β - Real.log (partitionFun d β)) := by
  have : IsProbabilityMeasure (gibbsMeasure d β) := isProbabilityMeasure_gibbsMeasure hd β
  let U := Measure.haarProbMeasure G
  have hac : gibbsMeasure d β ≪ U := tilted_absolutelyContinuous U _
  have hlog_ae : llr (gibbsMeasure d β) U =ᵐ[gibbsMeasure d β]
      fun g ↦ β * d (g, 1) - Real.log (partitionFun d β) := by
    refine hac.ae_le ?_
    filter_upwards [log_rnDeriv_tilted_left_self (integrable_exp_mul_d_one hd β)] with g hg
    simpa [MeasureTheory.llr_def, gibbsMeasure, partitionFun] using hg
  have hint : Integrable (llr (gibbsMeasure d β) U) (gibbsMeasure d β) :=
    ((integrable_d_one hd (gibbsMeasure d β)).const_mul β |>.sub
      (integrable_const _)).congr hlog_ae.symm
  rw [klDiv_of_ac_of_integrable hac hint, integral_congr_ae hlog_ae,
    integral_sub ((integrable_d_one hd (gibbsMeasure d β)).const_mul β) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul, probReal_univ,
    ← gibbsDistortion_def]
  simp

theorem klDiv_gibbsMeasure_ne_top {d : G × G → ℝ} (hd : IsContinuousDistortion d) (β : ℝ) :
    klDiv (gibbsMeasure d β) (Measure.haarProbMeasure G) ≠ ⊤ := by
  rw [klDiv_gibbsMeasure_haarProbMeasure hd β]
  exact ENNReal.ofReal_ne_top

theorem toReal_klDiv_gibbsMeasure {d : G × G → ℝ} (hd : IsContinuousDistortion d) (β : ℝ) :
    (klDiv (gibbsMeasure d β) (Measure.haarProbMeasure G)).toReal =
      β * gibbsDistortion d β - Real.log (partitionFun d β) := by
  have : IsProbabilityMeasure (gibbsMeasure d β) := isProbabilityMeasure_gibbsMeasure hd β
  let U := Measure.haarProbMeasure G
  have hac : gibbsMeasure d β ≪ U := tilted_absolutelyContinuous U _
  have hlog_ae : llr (gibbsMeasure d β) U =ᵐ[gibbsMeasure d β]
      fun g ↦ β * d (g, 1) - Real.log (partitionFun d β) := by
    refine hac.ae_le ?_
    filter_upwards [log_rnDeriv_tilted_left_self (integrable_exp_mul_d_one hd β)] with g hg
    simpa [MeasureTheory.llr_def, gibbsMeasure, partitionFun] using hg
  have hint : Integrable (llr (gibbsMeasure d β) U) (gibbsMeasure d β) :=
    ((integrable_d_one hd (gibbsMeasure d β)).const_mul β |>.sub
      (integrable_const _)).congr hlog_ae.symm
  have hnn : 0 ≤ β * gibbsDistortion d β - Real.log (partitionFun d β) := by
    have h1 := integral_llr_add_sub_measure_univ_nonneg hac hint
    simp only [probReal_univ, add_sub_cancel_right] at h1
    rwa [integral_congr_ae hlog_ae,
      integral_sub ((integrable_d_one hd (gibbsMeasure d β)).const_mul β) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul,
      ← gibbsDistortion_def] at h1
  rw [klDiv_gibbsMeasure_haarProbMeasure hd β, ENNReal.toReal_ofReal hnn]

theorem hasDerivAt_partitionFun {d : G × G → ℝ} (hd : IsContinuousDistortion d) (β : ℝ) :
    HasDerivAt (partitionFun d)
      (∫ g, d (g, 1) * Real.exp (β * d (g, 1)) ∂(Measure.haarProbMeasure G)) β := by
  have : SecondCountableTopology G := secondCountableTopology_of_isContinuousDistortion hd
  let U := Measure.haarProbMeasure G
  let M : ℝ := dMax d
  let B : ℝ := M * Real.exp ((|β| + 1) * M)
  let F : ℝ → G → ℝ := fun x g ↦ Real.exp (x * d (g, 1))
  let F' : ℝ → G → ℝ := fun x g ↦ d (g, 1) * Real.exp (x * d (g, 1))
  have hcont_d1 : Continuous fun g : G ↦ d (g, 1) :=
    hd.continuous_d.comp (continuous_id.prodMk continuous_const)
  have hF_meas : ∀ᶠ x in 𝓝 β, AEStronglyMeasurable (F x) U :=
    Eventually.of_forall fun x ↦ (Real.continuous_exp.comp (continuous_const.mul
      hcont_d1)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' β) U :=
    (hcont_d1.mul (Real.continuous_exp.comp (continuous_const.mul
      hcont_d1))).aestronglyMeasurable
  have hbound : ∀ᵐ g ∂U, ∀ x ∈ Metric.ball β 1, ‖F' x g‖ ≤ B :=
    ae_of_all _ fun g x hx ↦ by
      have hxabs : x ≤ |β| + 1 := by
        have := (abs_sub_lt_iff.mp (Metric.mem_ball.mp hx)).1
        linarith [le_abs_self β]
      have hd_nn : 0 ≤ d (g, 1) := hd.nonneg g 1
      have hd_le : d (g, 1) ≤ M := le_dMax hd g 1
      rw [Real.norm_of_nonneg (mul_nonneg hd_nn (Real.exp_pos _).le)]
      exact mul_le_mul hd_le (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hxabs hd_nn |>.trans
        (mul_le_mul_of_nonneg_left hd_le (by positivity)))) (Real.exp_pos _).le (dMax_nonneg hd)
  have hdiff : ∀ᵐ g ∂U, ∀ x ∈ Metric.ball β 1, HasDerivAt (F · g) (F' x g) x :=
    ae_of_all _ fun g x _ ↦ by
      have hl : HasDerivAt (fun t : ℝ ↦ t * d (g, 1)) (d (g, 1)) x := by
        simpa using (hasDerivAt_id x).mul_const (d (g, 1))
      exact hl.exp.congr_deriv (by ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (Metric.ball_mem_nhds β zero_lt_one) hF_meas (integrable_exp_mul_d_one hd β) hF'_meas
    hbound (integrable_const B) hdiff).2

theorem hasDerivAt_gibbsDistortion {d : G × G → ℝ} (hd : IsContinuousDistortion d) (β : ℝ) :
    HasDerivAt (gibbsDistortion d)
      (∫ g, (d (g, 1) - gibbsDistortion d β) ^ 2 ∂(gibbsMeasure d β)) β := by
  have : SecondCountableTopology G := secondCountableTopology_of_isContinuousDistortion hd
  have : IsProbabilityMeasure (gibbsMeasure d β) := isProbabilityMeasure_gibbsMeasure hd β
  let U := Measure.haarProbMeasure G
  let M : ℝ := dMax d
  let B : ℝ := M ^ 2 * Real.exp ((|β| + 1) * M)
  let F : ℝ → G → ℝ := fun x g ↦ d (g, 1) * Real.exp (x * d (g, 1))
  let F' : ℝ → G → ℝ := fun x g ↦ d (g, 1) ^ 2 * Real.exp (x * d (g, 1))
  let Z' : ℝ → ℝ := fun x ↦ ∫ g, F x g ∂U
  have hcont_d1 : Continuous fun g : G ↦ d (g, 1) :=
    hd.continuous_d.comp (continuous_id.prodMk continuous_const)
  have hF_meas : ∀ᶠ x in 𝓝 β, AEStronglyMeasurable (F x) U :=
    Eventually.of_forall fun x ↦ (hcont_d1.mul (Real.continuous_exp.comp
      (continuous_const.mul hcont_d1))).aestronglyMeasurable
  have hF_int : Integrable (F β) U :=
    (hcont_d1.mul (Real.continuous_exp.comp (continuous_const.mul
      hcont_d1))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hF'_meas : AEStronglyMeasurable (F' β) U :=
    ((hcont_d1.pow 2).mul (Real.continuous_exp.comp (continuous_const.mul
      hcont_d1))).aestronglyMeasurable
  have hbound : ∀ᵐ g ∂U, ∀ x ∈ Metric.ball β 1, ‖F' x g‖ ≤ B :=
    ae_of_all _ fun g x hx ↦ by
      have hxabs : x ≤ |β| + 1 := by
        have := (abs_sub_lt_iff.mp (Metric.mem_ball.mp hx)).1
        linarith [le_abs_self β]
      have hd_nn : 0 ≤ d (g, 1) := hd.nonneg g 1
      have hd_le : d (g, 1) ≤ M := le_dMax hd g 1
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
      exact mul_le_mul (pow_le_pow_left₀ hd_nn hd_le 2)
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hxabs hd_nn |>.trans
          (mul_le_mul_of_nonneg_left hd_le (by positivity)))) (Real.exp_pos _).le
        (sq_nonneg _)
  have hdiff : ∀ᵐ g ∂U, ∀ x ∈ Metric.ball β 1, HasDerivAt (F · g) (F' x g) x :=
    ae_of_all _ fun g x _ ↦ by
      have hl : HasDerivAt (fun t : ℝ ↦ t * d (g, 1)) (d (g, 1)) x := by
        simpa using (hasDerivAt_id x).mul_const (d (g, 1))
      exact (hl.exp.const_mul (d (g, 1))).congr_deriv (by ring)
  have hZ' : HasDerivAt Z' (∫ g, F' β g ∂U) β :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
      (Metric.ball_mem_nhds β zero_lt_one) hF_meas hF_int hF'_meas hbound
      (integrable_const B) hdiff).2
  have hdiv := hZ'.div (hasDerivAt_partitionFun hd β) (partitionFun_pos hd β).ne'
  have heq : Z' / partitionFun d = gibbsDistortion d :=
    funext fun x ↦ (gibbsDistortion_eq_div d x).symm
  rw [heq] at hdiv
  refine hdiv.congr_deriv ?_
  let c : ℝ := gibbsDistortion d β
  have hZpos : 0 < partitionFun d β := partitionFun_pos hd β
  have h_sq_tilted : ∫ g, d (g, 1) ^ 2 ∂(gibbsMeasure d β) =
      (∫ g, F' β g ∂U) / partitionFun d β := by
    rw [gibbsMeasure_def, integral_tilted]
    simp_rw [smul_eq_mul, partitionFun_def]
    have hf : (fun g : G ↦ (Real.exp (β * d (g, 1)) /
          (∫ x, Real.exp (β * d (x, 1)) ∂U)) * d (g, 1) ^ 2) =
        fun g : G ↦ F' β g / ∫ x, Real.exp (β * d (x, 1)) ∂U := by
      ext g; dsimp only [F']; ring
    rw [hf, integral_div]
  have hint_d : Integrable (fun g : G ↦ d (g, 1)) (gibbsMeasure d β) := integrable_d_one hd _
  have hint_d2 : Integrable (fun g : G ↦ d (g, 1) ^ 2) (gibbsMeasure d β) :=
    (hcont_d1.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hvar : ∫ g, (d (g, 1) - c) ^ 2 ∂(gibbsMeasure d β) =
      ∫ g, d (g, 1) ^ 2 ∂(gibbsMeasure d β) - c ^ 2 := by
    have hexp : (fun g : G ↦ (d (g, 1) - c) ^ 2) =
        fun g ↦ d (g, 1) ^ 2 - (2 * c) * d (g, 1) + c ^ 2 := by ext g; ring
    rw [hexp, integral_add (f := fun g ↦ d (g, 1) ^ 2 - (2 * c) * d (g, 1))
        (g := fun _ ↦ c ^ 2) (hint_d2.sub (hint_d.const_mul (2 * c))) (integrable_const _),
      integral_sub (f := fun g ↦ d (g, 1) ^ 2) (g := fun g ↦ (2 * c) * d (g, 1))
        hint_d2 (hint_d.const_mul (2 * c)),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    change _ - 2 * c * c + c ^ 2 = _
    ring
  have hc_eq : Z' β = c * partitionFun d β := by
    have hc_div : c = Z' β / partitionFun d β := gibbsDistortion_eq_div d β
    exact ((eq_div_iff hZpos.ne').mp hc_div).symm
  have hZ_eq : ∫ g, d (g, 1) * Real.exp (β * d (g, 1)) ∂U = c * partitionFun d β := hc_eq
  rw [hvar, h_sq_tilted, hc_eq,
    show (∫ g, d (g, 1) * Real.exp (β * d (g, 1)) ∂Measure.haarProbMeasure G) =
      c * partitionFun d β from hZ_eq]
  field_simp [hZpos.ne']

theorem strictMono_gibbsDistortion [Nontrivial G] {d : G × G → ℝ}
    (hd : IsContinuousDistortion d) : StrictMono (gibbsDistortion d) := by
  have : SecondCountableTopology G := secondCountableTopology_of_isContinuousDistortion hd
  refine strictMono_of_deriv_pos fun β ↦ ?_
  have hderiv := hasDerivAt_gibbsDistortion hd β
  rw [hderiv.deriv]
  have : IsProbabilityMeasure (gibbsMeasure d β) := isProbabilityMeasure_gibbsMeasure hd β
  let c : ℝ := gibbsDistortion d β
  have hint : Integrable (fun g : G ↦ (d (g, 1) - c) ^ 2) (gibbsMeasure d β) :=
    (((hd.continuous_d.comp (continuous_id.prodMk continuous_const)).sub
      continuous_const).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) fun h0 ↦ ?_
  have hae : (fun g : G ↦ (d (g, 1) - c) ^ 2) =ᵐ[gibbsMeasure d β] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hint).mp h0.symm
  have hac : Measure.haarProbMeasure G ≪ gibbsMeasure d β :=
    absolutelyContinuous_tilted (integrable_exp_mul_d_one hd β)
  have haeU : ∀ᵐ g ∂(Measure.haarProbMeasure G), d (g, 1) = c := by
    filter_upwards [hac.ae_le hae] with g hg
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hg)
  have hall : ∀ g : G, d (g, 1) = c := fun g ↦ by
    by_contra hne
    have hopen : IsOpen {x : G | d (x, 1) ≠ c} :=
      isOpen_compl_singleton.preimage (hd.continuous_d.comp (continuous_id.prodMk continuous_const))
    have hpos := hopen.measure_pos (Measure.haarProbMeasure G) ⟨g, hne⟩
    exact hpos.ne' (ae_iff.mp haeU)
  obtain ⟨g₀, hg₀⟩ := exists_ne (1 : G)
  have h1 := hall 1
  have hg := hall g₀
  rw [(hd.eq_zero_iff 1 1).mpr rfl] at h1
  rw [← h1, hd.eq_zero_iff] at hg
  exact hg₀ hg

theorem continuous_gibbsDistortion {d : G × G → ℝ} (hd : IsContinuousDistortion d) :
    Continuous (gibbsDistortion d) :=
  continuous_iff_continuousAt.mpr fun β ↦ (hasDerivAt_gibbsDistortion hd β).continuousAt

theorem gibbsDistortion_nonneg {d : G × G → ℝ} (hd : IsContinuousDistortion d) (β : ℝ) :
    0 ≤ gibbsDistortion d β :=
  integral_nonneg fun g ↦ hd.nonneg g 1

theorem gibbsDistortion_le_dMax {d : G × G → ℝ} (hd : IsContinuousDistortion d) (β : ℝ) :
    gibbsDistortion d β ≤ dMax d := by
  have : IsProbabilityMeasure (gibbsMeasure d β) := isProbabilityMeasure_gibbsMeasure hd β
  calc gibbsDistortion d β = ∫ g, d (g, 1) ∂(gibbsMeasure d β) := rfl
    _ ≤ ∫ _, dMax d ∂(gibbsMeasure d β) :=
        integral_mono (integrable_d_one hd _) (integrable_const _) fun g ↦ le_dMax hd g 1
    _ = dMax d := by simp

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
theorem dMax_pos_of_nontrivial [Nontrivial G] {d : G × G → ℝ} (hd : IsContinuousDistortion d) :
    0 < dMax d := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have hpos : 0 < d (g, 1) :=
    lt_of_le_of_ne (hd.nonneg g 1) (Ne.symm ((hd.eq_zero_iff g 1).not.mpr hg))
  exact hpos.trans_le (le_dMax hd g 1)

theorem dCrit_pos_of_nontrivial [Nontrivial G] {d : G × G → ℝ} (hd : IsContinuousDistortion d) :
    0 < dCrit d := by
  have : SecondCountableTopology G := secondCountableTopology_of_isContinuousDistortion hd
  obtain ⟨g₀, hg₀⟩ := exists_ne (1 : G)
  rw [dCrit_def]
  exact MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero
    (μ := Measure.haarProbMeasure G)
    (hd.continuous_d.comp (continuous_id.prodMk continuous_const))
    (integrable_d_one hd (Measure.haarProbMeasure G))
    (fun g ↦ hd.nonneg g 1) ((hd.eq_zero_iff g₀ 1).not.mpr hg₀)

theorem dCrit_lt_dMax_of_nontrivial [Nontrivial G] {d : G × G → ℝ}
    (hd : IsContinuousDistortion d) : dCrit d < dMax d := by
  rw [← gibbsDistortion_zero]
  have hlt : gibbsDistortion d 0 < gibbsDistortion d 1 := strictMono_gibbsDistortion hd zero_lt_one
  exact hlt.trans_le (gibbsDistortion_le_dMax hd 1)

/-- `δ(β) → 0` as `β → -∞` (`compgr6.tex:510-511`). -/
theorem tendsto_gibbsDistortion_atBot {d : G × G → ℝ} (hd : IsContinuousDistortion d) :
    Tendsto (gibbsDistortion d) atBot (𝓝 0) := by
  have : SecondCountableTopology G := secondCountableTopology_of_isContinuousDistortion hd
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [eventually_atBot]
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  let V : Set G := {g : G | d (g, 1) < δ / 2}
  have hVo : IsOpen V := isOpen_distortionBall hd 1 (δ / 2)
  have h1V : (1 : G) ∈ V := by simp [V, (hd.eq_zero_iff 1 1).mpr rfl, hδ]
  let U := Measure.haarProbMeasure G
  have hUV : 0 < U.real V :=
    ENNReal.toReal_pos (hVo.measure_pos _ ⟨1, h1V⟩).ne' (measure_ne_top _ _)
  let A : Set G := {g : G | δ < d (g, 1)}
  have hAm : MeasurableSet A := measurableSet_lt measurable_const
    (hd.continuous_d.comp (continuous_id.prodMk continuous_const)).measurable
  let M : ℝ := dMax d
  have hM : 0 ≤ M := dMax_nonneg hd
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ β ≤ R, M * (U.real V)⁻¹ * Real.exp (β * (δ / 2)) < δ := by
    have hexp_lim : Tendsto (fun β : ℝ ↦ Real.exp (β * (δ / 2))) atBot (𝓝 0) := by
      have hmul : Tendsto (fun β : ℝ ↦ β * (δ / 2)) atBot atBot :=
        Tendsto.atBot_mul_const (by positivity : 0 < δ / 2) tendsto_id
      exact Real.tendsto_exp_atBot.comp hmul
    have hprod_lim : Tendsto (fun β : ℝ ↦ M * (U.real V)⁻¹ * Real.exp (β * (δ / 2)))
        atBot (𝓝 0) := by
      simpa using hexp_lim.const_mul (M * (U.real V)⁻¹)
    obtain ⟨R, hR⟩ := eventually_atBot.mp ((Metric.tendsto_nhds.mp hprod_lim) δ hδ)
    refine ⟨R, fun β hβ ↦ ?_⟩
    have h1 := hR β hβ
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
  refine ⟨min R (-1), fun β hβ ↦ ?_⟩
  have hβneg : β < 0 := (hβ.trans (min_le_right _ _)).trans_lt (by norm_num)
  have : IsProbabilityMeasure (gibbsMeasure d β) := isProbabilityMeasure_gibbsMeasure hd β
  have hZ_ge : U.real V * Real.exp (β * (δ / 2)) ≤ partitionFun d β := by
    have hV_mono : ∫ g, V.indicator (fun _ ↦ Real.exp (β * (δ / 2))) g ∂U ≤
        ∫ g, Real.exp (β * d (g, 1)) ∂U := by
      refine integral_mono ((integrable_const _).indicator hVo.measurableSet)
        (integrable_exp_mul_d_one hd β) fun g ↦ ?_
      by_cases hg : g ∈ V
      · simp only [Set.indicator_of_mem hg, Real.exp_le_exp]
        exact mul_le_mul_of_nonpos_left (le_of_lt hg) hβneg.le
      · simp [Set.indicator_of_notMem hg, (Real.exp_pos _).le]
    have hV_int : ∫ g, V.indicator (fun _ ↦ Real.exp (β * (δ / 2))) g ∂U =
        U.real V * Real.exp (β * (δ / 2)) := by
      rw [integral_indicator hVo.measurableSet, setIntegral_const, smul_eq_mul]
    rw [← hV_int]
    exact hV_mono
  have hnum_le : ∫ g in A, Real.exp (β * d (g, 1)) ∂U ≤ Real.exp (β * δ) := by
    calc ∫ g in A, Real.exp (β * d (g, 1)) ∂U
        ≤ ∫ _ in A, Real.exp (β * δ) ∂U := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
            (integrableOn_const (hs := measure_ne_top U A)) ?_
          filter_upwards [ae_restrict_mem hAm] with g hg
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hg.le hβneg.le)
      _ = U.real A * Real.exp (β * δ) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * Real.exp (β * δ) := mul_le_mul_of_nonneg_right measureReal_le_one (Real.exp_pos _).le
      _ = Real.exp (β * δ) := one_mul _
  have hPA : (gibbsMeasure d β).real A ≤ (U.real V)⁻¹ * Real.exp (β * (δ / 2)) := by
    rw [Measure.real_def, gibbsMeasure_def, tilted_apply_eq_ofReal_integral' _ hAm,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦
        div_nonneg (Real.exp_pos _).le (integral_exp_pos (integrable_exp_mul_d_one hd β)).le),
      integral_div, ← partitionFun_def]
    calc (∫ g in A, Real.exp (β * d (g, 1)) ∂U) / partitionFun d β
        ≤ Real.exp (β * δ) / (U.real V * Real.exp (β * (δ / 2))) :=
          div_le_div₀ (Real.exp_pos _).le hnum_le (mul_pos hUV (Real.exp_pos _)) hZ_ge
      _ = (U.real V)⁻¹ * Real.exp (β * (δ / 2)) := by
          rw [show β * δ = β * (δ / 2) + β * (δ / 2) by ring, Real.exp_add]
          field_simp [hUV.ne', (Real.exp_pos (β * (δ / 2))).ne']
  have hsplit : gibbsDistortion d β ≤
      δ + M * (gibbsMeasure d β).real A := by
    calc gibbsDistortion d β = ∫ g, d (g, 1) ∂(gibbsMeasure d β) := rfl
      _ ≤ ∫ g, (δ + A.indicator (fun _ ↦ M) g) ∂(gibbsMeasure d β) := by
          refine integral_mono (integrable_d_one hd _)
            ((integrable_const δ).add ((integrable_const M).indicator hAm)) fun g ↦ ?_
          by_cases hg : g ∈ A
          · simp only [Set.indicator_of_mem hg]
            linarith [le_dMax hd g 1]
          · simp only [Set.indicator_of_notMem hg, add_zero, A, Set.mem_ofPred_eq, not_lt]
              at hg ⊢
            exact hg
      _ = δ + M * (gibbsMeasure d β).real A := by
          rw [integral_add (integrable_const δ) ((integrable_const M).indicator hAm),
            integral_const, probReal_univ, one_smul, integral_indicator hAm, setIntegral_const,
            smul_eq_mul, mul_comm]
  have hbound_ε : gibbsDistortion d β < 2 * δ := by
    have hmul := mul_le_mul_of_nonneg_left hPA hM
    have hRβ := hR β (hβ.trans (min_le_left _ _))
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (gibbsDistortion_nonneg hd β)]
  dsimp only [δ] at hbound_ε
  linarith

/-- `δ(β) → d_max` as `β → +∞` (`compgr6.tex:510-511`). -/
theorem tendsto_gibbsDistortion_atTop {d : G × G → ℝ} (hd : IsContinuousDistortion d)
    (hr : IsRightInvariantDistortion d) :
    Tendsto (gibbsDistortion d) atTop (𝓝 (dMax d)) := by
  have : SecondCountableTopology G := secondCountableTopology_of_isContinuousDistortion hd
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  obtain ⟨⟨x₀, y₀⟩, hmax⟩ := exists_eq_dMax hd
  let g₀ : G := x₀ * y₀⁻¹
  have hg₀ : d (g₀, 1) = dMax d := by
    rw [← eq_mul_inv_one_of_isRightInvariant hr x₀ y₀]; exact hmax
  let M : ℝ := dMax d
  let W : Set G := {g : G | M - δ / 2 < d (g, 1)}
  have hWo : IsOpen W :=
    isOpen_Ioi.preimage (hd.continuous_d.comp (continuous_id.prodMk continuous_const))
  have hg₀W : g₀ ∈ W := by simp [W, M, hg₀, hδ]
  let U := Measure.haarProbMeasure G
  have hUW : 0 < U.real W :=
    ENNReal.toReal_pos (hWo.measure_pos _ ⟨g₀, hg₀W⟩).ne' (measure_ne_top _ _)
  let A : Set G := {g : G | d (g, 1) < M - δ}
  have hAm : MeasurableSet A :=
    measurableSet_lt (hd.continuous_d.comp (continuous_id.prodMk continuous_const)).measurable
      measurable_const
  have hM : 0 ≤ M := dMax_nonneg hd
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ β ≥ R, M * (U.real W)⁻¹ * Real.exp (-β * (δ / 2)) < δ := by
    have hexp_lim : Tendsto (fun β : ℝ ↦ Real.exp (-β * (δ / 2))) atTop (𝓝 0) := by
      have hmul : Tendsto (fun β : ℝ ↦ -β * (δ / 2)) atTop atBot := by
        simpa [neg_mul] using
          (tendsto_neg_atTop_atBot.comp tendsto_id).atBot_mul_const (by positivity : 0 < δ / 2)
      exact Real.tendsto_exp_atBot.comp hmul
    have hprod_lim : Tendsto (fun β : ℝ ↦ M * (U.real W)⁻¹ * Real.exp (-β * (δ / 2)))
        atTop (𝓝 0) := by
      simpa using hexp_lim.const_mul (M * (U.real W)⁻¹)
    rw [Metric.tendsto_atTop] at hprod_lim
    obtain ⟨R, hR⟩ := hprod_lim δ hδ
    refine ⟨R, fun β hβ ↦ ?_⟩
    have h1 := hR β hβ
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
  refine ⟨max R 1, fun β hβ ↦ ?_⟩
  have hβpos : 0 < β := (by norm_num : (0 : ℝ) < 1).trans_le ((le_max_right R 1).trans hβ)
  have : IsProbabilityMeasure (gibbsMeasure d β) := isProbabilityMeasure_gibbsMeasure hd β
  have hZ_ge : U.real W * Real.exp (β * (M - δ / 2)) ≤ partitionFun d β := by
    have hW_mono : ∫ g, W.indicator (fun _ ↦ Real.exp (β * (M - δ / 2))) g ∂U ≤
        ∫ g, Real.exp (β * d (g, 1)) ∂U := by
      refine integral_mono ((integrable_const _).indicator hWo.measurableSet)
        (integrable_exp_mul_d_one hd β) fun g ↦ ?_
      by_cases hg : g ∈ W
      · simp only [Set.indicator_of_mem hg, Real.exp_le_exp]
        exact mul_le_mul_of_nonneg_left (le_of_lt hg) hβpos.le
      · simp [Set.indicator_of_notMem hg, (Real.exp_pos _).le]
    have hW_int : ∫ g, W.indicator (fun _ ↦ Real.exp (β * (M - δ / 2))) g ∂U =
        U.real W * Real.exp (β * (M - δ / 2)) := by
      rw [integral_indicator hWo.measurableSet, setIntegral_const, smul_eq_mul]
    rw [← hW_int]
    exact hW_mono
  have hnum_le : ∫ g in A, Real.exp (β * d (g, 1)) ∂U ≤ Real.exp (β * (M - δ)) := by
    calc ∫ g in A, Real.exp (β * d (g, 1)) ∂U
        ≤ ∫ _ in A, Real.exp (β * (M - δ)) ∂U := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
            (integrableOn_const (hs := measure_ne_top U A)) ?_
          filter_upwards [ae_restrict_mem hAm] with g hg
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hg.le hβpos.le)
      _ = U.real A * Real.exp (β * (M - δ)) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * Real.exp (β * (M - δ)) :=
          mul_le_mul_of_nonneg_right measureReal_le_one (Real.exp_pos _).le
      _ = Real.exp (β * (M - δ)) := one_mul _
  have hPA : (gibbsMeasure d β).real A ≤ (U.real W)⁻¹ * Real.exp (-β * (δ / 2)) := by
    rw [Measure.real_def, gibbsMeasure_def, tilted_apply_eq_ofReal_integral' _ hAm,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦
        div_nonneg (Real.exp_pos _).le (integral_exp_pos (integrable_exp_mul_d_one hd β)).le),
      integral_div, ← partitionFun_def]
    calc (∫ g in A, Real.exp (β * d (g, 1)) ∂U) / partitionFun d β
        ≤ Real.exp (β * (M - δ)) / (U.real W * Real.exp (β * (M - δ / 2))) :=
          div_le_div₀ (Real.exp_pos _).le hnum_le (mul_pos hUW (Real.exp_pos _)) hZ_ge
      _ = (U.real W)⁻¹ * Real.exp (-β * (δ / 2)) := by
          rw [show β * (M - δ) = β * (M - δ / 2) + (-β * (δ / 2)) by ring, Real.exp_add]
          field_simp [hUW.ne', (Real.exp_pos (β * (M - δ / 2))).ne']
  have hdiff_le : M - gibbsDistortion d β ≤ δ + M * (gibbsMeasure d β).real A := by
    have hint_diff : Integrable (fun g : G ↦ M - d (g, 1)) (gibbsMeasure d β) :=
      (integrable_const M).sub (integrable_d_one hd _)
    calc M - gibbsDistortion d β = ∫ g, (M - d (g, 1)) ∂(gibbsMeasure d β) := by
          rw [integral_sub (integrable_const M) (integrable_d_one hd _), integral_const,
            probReal_univ, one_smul]; rfl
      _ ≤ ∫ g, (δ + A.indicator (fun _ ↦ M) g) ∂(gibbsMeasure d β) := by
          refine integral_mono hint_diff
            ((integrable_const δ).add ((integrable_const M).indicator hAm)) fun g ↦ ?_
          by_cases hg : g ∈ A
          · simp only [Set.indicator_of_mem hg]
            linarith [hd.nonneg g 1]
          · simp only [Set.indicator_of_notMem hg, add_zero, A, Set.mem_ofPred_eq, not_lt]
              at hg ⊢
            linarith
      _ = δ + M * (gibbsMeasure d β).real A := by
          rw [integral_add (integrable_const δ) ((integrable_const M).indicator hAm),
            integral_const, probReal_univ, one_smul, integral_indicator hAm, setIntegral_const,
            smul_eq_mul, mul_comm]
  have hbound_ε : M - gibbsDistortion d β < 2 * δ := by
    have hmul := mul_le_mul_of_nonneg_left hPA hM
    have hRβ := hR β ((le_max_left R 1).trans hβ)
    linarith
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (gibbsDistortion_le_dMax hd β))]
  dsimp only [M, δ] at hbound_ε
  linarith

theorem range_gibbsDistortion [Nontrivial G] {d : G × G → ℝ}
    (hd : IsContinuousDistortion d) (hr : IsRightInvariantDistortion d) :
    Set.range (gibbsDistortion d) = Set.Ioo 0 (dMax d) := by
  ext δ
  constructor
  · rintro ⟨β, rfl⟩
    refine ⟨?_, ?_⟩
    · have hlt := strictMono_gibbsDistortion hd (show β - 1 < β by linarith)
      exact (gibbsDistortion_nonneg hd (β - 1)).trans_lt hlt
    · have hlt := strictMono_gibbsDistortion hd (show β < β + 1 by linarith)
      exact hlt.trans_le (gibbsDistortion_le_dMax hd (β + 1))
  · rintro ⟨h0, hM⟩
    obtain ⟨β₁, hβ₁⟩ := eventually_atBot.mp
      ((Metric.tendsto_nhds.mp (tendsto_gibbsDistortion_atBot hd)) δ h0)
    have h1 : gibbsDistortion d β₁ < δ := by
      have h := hβ₁ β₁ le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (gibbsDistortion_nonneg hd β₁)] at h
    obtain ⟨β₂, hβ₂⟩ := (Metric.tendsto_atTop.mp (tendsto_gibbsDistortion_atTop hd hr)
      (dMax d - δ) (sub_pos.mpr hM))
    have h2 : δ < gibbsDistortion d β₂ := by
      have h := hβ₂ β₂ le_rfl
      rw [Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (gibbsDistortion_le_dMax hd β₂))] at h
      linarith
    have hle : β₁ ≤ β₂ := by
      by_contra hlt
      push Not at hlt
      linarith [strictMono_gibbsDistortion hd hlt]
    obtain ⟨β, -, hβ⟩ := intermediate_value_Icc hle (continuous_gibbsDistortion hd).continuousOn
      ⟨h1.le, h2.le⟩
    exact ⟨β, hβ⟩

theorem distortionOT_gibbsMeasure_dirac_one_le {d : G × G → ℝ}
    (hd : IsContinuousDistortion d) (β : ℝ) :
    distortionOT d ⟨gibbsMeasure d β, isProbabilityMeasure_gibbsMeasure hd β⟩
      ⟨Measure.dirac 1, inferInstance⟩ ≤ gibbsDistortion d β := by
  have : SecondCountableTopology G := secondCountableTopology_of_isContinuousDistortion hd
  have : IsProbabilityMeasure (gibbsMeasure d β) := isProbabilityMeasure_gibbsMeasure hd β
  have hprod : TauCeti.IsCoupling ((gibbsMeasure d β).prod (Measure.dirac (1 : G)))
      (gibbsMeasure d β) (Measure.dirac (1 : G)) :=
    TauCeti.isCoupling_prod (gibbsMeasure d β) (Measure.dirac (1 : G))
  have hpair : Measurable (fun x : G ↦ (x, (1 : G))) := measurable_id.prodMk measurable_const
  refine (distortionOT_le_integral hd hprod).trans_eq ?_
  rw [Measure.prod_dirac, integral_map hpair.aemeasurable hd.continuous_d.aestronglyMeasurable]
  rfl

end GibbsFamily

end Papers.arxiv_0901_0015
