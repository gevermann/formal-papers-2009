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

public import Papers.arxiv_0901_0015.GibbsDistortion
public import Papers.arxiv_0901_0015.RateDistortion

import Mathlib.MeasureTheory.Group.Measure
import Papers.arxiv_0901_0015.Haar
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Theorem 11: Comparison with Uniform Distribution and Conjugate Duality

This module formalizes Theorem 11 (Eq. (4), `compgr6.tex:465-526`, and biconjugate recovery
`compgr6.tex:458-462`) of Peter Harremoës, "Maximum Entropy on Compact Groups" (`arXiv:0901.0015`,
staged 2009-03-29 revision).

## Main declarations

- `rateDistortion_le_haarProbMeasure`, `rateDistortion_haarProbMeasure_le_add_klDiv`:
  sandwich `R_U(δ) - D(P ‖ U) ≤ R_P(δ) ≤ R_U(δ)` (Eq. (4)).
- `rateDistortionLe_le_haarProbMeasure`, `rateDistortionLe_haarProbMeasure_le_add_klDiv`,
  `toReal_rateDistortion_sub_klDiv_le`: inequality-constrained and real-valued bounds.
- `rateDistortion_haarProbMeasure_gibbsDistortion`,
  `rateDistortionLe_haarProbMeasure_gibbsDistortion_of_nonpos`: exact Gibbs attainment
  `R_U(δ(β)) = D(P_β ‖ U)`.
- `rateDistortionConj_haarProbMeasure`: convex conjugate `R_U^*(β) = log Z(β)`.
- `rateDistortion_haarProbMeasure_eq_iSup`, `rateDistortion_ne_top_of_mem_Ioo`,
  `rateDistortion_haarProbMeasure_pos_of_ne_dCrit`: biconjugate representation on `(0, d_max)`,
  finiteness for every `P`, and strict positivity away from `d_crit`.

## Source correspondence

- `compgr6.tex:458-462`: `rateDistortion_haarProbMeasure_eq_iSup`.
- `compgr6.tex:465-526` (Theorem 11, Eq. (4)): all remaining declarations.
-/

public section

namespace Papers.arxiv_0901_0015

open Filter InformationTheory MeasureTheory Set
open scoped ENNReal NNReal Topology

section RateDistComparison

private def diffEquiv (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] : G × G ≃ᵐ G × G where
  toFun p := (p.1 * p.2⁻¹, p.2)
  invFun p := (p.1 * p.2, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  measurable_toFun := (continuous_fst.mul continuous_snd.inv).measurable.prodMk measurable_snd
  measurable_invFun := (continuous_fst.mul continuous_snd).measurable.prodMk measurable_snd

private def invTranslateEquiv (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] : G × G ≃ᵐ G × G where
  toFun p := (p.1, p.2⁻¹ * p.1)
  invFun p := (p.1, p.1 * p.2⁻¹)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  measurable_toFun :=
    measurable_fst.prodMk (continuous_snd.inv.mul continuous_fst).measurable
  measurable_invFun :=
    measurable_fst.prodMk (continuous_fst.mul continuous_snd.inv).measurable

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

private lemma klDiv_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

private lemma map_diffEquiv_haar_prod [SecondCountableTopology G]
    {P : Measure G} [IsProbabilityMeasure P] :
    ((Measure.haarProbMeasure G).prod P).map (diffEquiv G) =
      (Measure.haarProbMeasure G).prod P := by
  classical
  let U := Measure.haarProbMeasure G
  refine (Measure.ext_prod fun {s t} hs ht ↦ ?_).symm
  rw [Measure.prod_prod, Measure.map_apply (diffEquiv G).measurable (hs.prod ht),
    Measure.prod_apply_symm ((hs.prod ht).preimage (diffEquiv G).measurable)]
  have hfib : ∀ y : G, U ((fun x : G ↦ (x, y)) ⁻¹' ((diffEquiv G) ⁻¹' (s ×ˢ t))) =
      t.indicator (fun _ ↦ U s) y := fun y ↦ by
    by_cases hy : y ∈ t
    · have hpre : (fun x : G ↦ (x, y)) ⁻¹' ((diffEquiv G) ⁻¹' (s ×ˢ t)) =
          (fun x : G ↦ x * y⁻¹) ⁻¹' s := by
        ext x; simp [diffEquiv, hy]
      rw [Set.indicator_of_mem hy, hpre, MeasureTheory.measure_preimage_mul_right]
    · have hpre : (fun x : G ↦ (x, y)) ⁻¹' ((diffEquiv G) ⁻¹' (s ×ˢ t)) = ∅ := by
        ext x; simp [diffEquiv, hy]
      rw [Set.indicator_of_notMem hy, hpre, measure_empty]
  rw [lintegral_congr hfib]
  rw [lintegral_indicator ht, setLIntegral_const, mul_comm]

private lemma map_invTranslateEquiv_prod_haar [SecondCountableTopology G]
    {P : Measure G} [IsProbabilityMeasure P] :
    (P.prod (Measure.haarProbMeasure G)).map (invTranslateEquiv G) =
      P.prod (Measure.haarProbMeasure G) := by
  classical
  let U := Measure.haarProbMeasure G
  refine (Measure.ext_prod fun {s t} hs ht ↦ ?_).symm
  rw [Measure.prod_prod, Measure.map_apply (invTranslateEquiv G).measurable (hs.prod ht),
    Measure.prod_apply ((hs.prod ht).preimage (invTranslateEquiv G).measurable)]
  have hfib : ∀ x : G, U (Prod.mk x ⁻¹' ((invTranslateEquiv G) ⁻¹' (s ×ˢ t))) =
      s.indicator (fun _ ↦ U t) x := fun x ↦ by
    by_cases hx : x ∈ s
    · have hpre : Prod.mk x ⁻¹' ((invTranslateEquiv G) ⁻¹' (s ×ˢ t)) =
          Inv.inv ⁻¹' ((fun z : G ↦ z * x) ⁻¹' t) := by
        ext z; simp [invTranslateEquiv, hx]
      rw [Set.indicator_of_mem hx, hpre, ← Measure.map_apply continuous_inv.measurable
          (ht.preimage (continuous_mul_const x).measurable),
        Measure.map_inv_eq_self, MeasureTheory.measure_preimage_mul_right]
    · have hpre : Prod.mk x ⁻¹' ((invTranslateEquiv G) ⁻¹' (s ×ˢ t)) = ∅ := by
        ext z; simp [invTranslateEquiv, hx]
      rw [Set.indicator_of_notMem hx, hpre, measure_empty]
  rw [lintegral_congr hfib]
  rw [lintegral_indicator hs, setLIntegral_const, mul_comm]

private lemma klDiv_diff_le_mutualInfo {d : G × G → ℝ} (hd : IsContinuousDistortion d)
    {P : Measure G} {π : Measure (G × G)} [IsProbabilityMeasure π] (hfst : π.fst = P) :
    let μ : Measure G := π.map (fun p : G × G ↦ p.1 * p.2⁻¹)
    klDiv μ (Measure.haarProbMeasure G) ≤ mutualInfo π + klDiv P (Measure.haarProbMeasure G) := by
  have : SecondCountableTopology G := secondCountableTopology_of_isContinuousDistortion hd
  let U := Measure.haarProbMeasure G
  let ρ : Measure (G × G) := π.map (diffEquiv G)
  have hρ_prob : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff (diffEquiv G).measurable.aemeasurable).2 inferInstance
  have hρ_fst : ρ.fst = π.map (fun p : G × G ↦ p.1 * p.2⁻¹) := by
    dsimp only [ρ]
    rw [Measure.fst, Measure.map_map measurable_fst (diffEquiv G).measurable]; rfl
  have hρ_snd : ρ.snd = π.snd := by
    dsimp only [ρ]
    rw [Measure.snd, Measure.map_map measurable_snd (diffEquiv G).measurable]; rfl
  have hkl1 : klDiv π (U.prod π.snd) = mutualInfo π + klDiv P U := by
    rw [klDiv_prod_snd_eq_mutualInfo_add, hfst]
  have hkl2 : klDiv π (U.prod π.snd) = klDiv ρ (U.prod π.snd) := by
    have hmap : (U.prod π.snd).map (diffEquiv G) = U.prod π.snd := map_diffEquiv_haar_prod
    rw [← klDiv_map_measurableEquiv π (U.prod π.snd) (diffEquiv G), hmap]
  have hkl3 : klDiv ρ (U.prod π.snd) = mutualInfo ρ + klDiv ρ.fst U := by
    rw [← hρ_snd, klDiv_prod_snd_eq_mutualInfo_add]
  rw [← hρ_fst]
  calc klDiv ρ.fst U ≤ mutualInfo ρ + klDiv ρ.fst U := le_add_self
    _ = mutualInfo π + klDiv P U := by rw [← hkl3, ← hkl2, hkl1]

private lemma exists_shiftCoupling_of_diff {d : G × G → ℝ} (hd : IsContinuousDistortion d)
    (hr : IsRightInvariantDistortion d) (P μ : Measure G) [IsProbabilityMeasure P]
    [IsProbabilityMeasure μ] :
    ∃ π' : Measure (G × G), IsProbabilityMeasure π' ∧ Integrable d π' ∧ π'.fst = P ∧
      ∫ p, d p ∂π' = ∫ g, d (g, 1) ∂μ ∧ mutualInfo π' ≤ klDiv μ (Measure.haarProbMeasure G) := by
  have : SecondCountableTopology G := secondCountableTopology_of_isContinuousDistortion hd
  let U := Measure.haarProbMeasure G
  let π' : Measure (G × G) := (P.prod μ).map (invTranslateEquiv G)
  have hprob : IsProbabilityMeasure π' :=
    (Measure.isProbabilityMeasure_map_iff
      (invTranslateEquiv G).measurable.aemeasurable).2 inferInstance
  have hint : Integrable d π' := integrable_d_of_compact hd π'
  have hfst : π'.fst = P := by
    dsimp only [π']
    rw [Measure.fst, Measure.map_map measurable_fst (invTranslateEquiv G).measurable]
    change (P.prod μ).map Prod.fst = P
    simp
  have hdist : ∫ p, d p ∂π' = ∫ g, d (g, 1) ∂μ := by
    dsimp only [π']
    rw [integral_map (invTranslateEquiv G).measurable.aemeasurable
        hd.continuous_d.aestronglyMeasurable]
    have hd_eq : (fun q : G × G ↦ d (invTranslateEquiv G q)) = fun q : G × G ↦ d (q.2, 1) := by
      funext ⟨x, z⟩
      change d (x, z⁻¹ * x) = d (z, 1)
      have h1 := (isRightInvariantDistortion_iff d).mp hr z 1 (z⁻¹ * x)
      simpa [mul_assoc] using h1
    rw [hd_eq]
    have hint_prod : Integrable (fun q : G × G ↦ d (q.2, 1)) (P.prod μ) :=
      ((hd.continuous_d.comp (continuous_snd.prodMk
        continuous_const)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    rw [integral_prod _ hint_prod]
    simp [integral_const]
  have hmi : mutualInfo π' ≤ klDiv μ U := by
    calc mutualInfo π' ≤ klDiv π' (P.prod U) := (mutualInfo_le_klDiv_fst_prod π' U).trans_eq
          (by rw [hfst])
      _ = klDiv ((P.prod μ).map (invTranslateEquiv G)) ((P.prod U).map (invTranslateEquiv G)) := by
          rw [map_invTranslateEquiv_prod_haar (P := P)]
      _ = klDiv (P.prod μ) (P.prod U) :=
          klDiv_map_measurableEquiv (P.prod μ) (P.prod U) (invTranslateEquiv G)
      _ = klDiv μ U := by rw [klDiv_prod_eq_mutualInfo_add]; simp
  exact ⟨π', hprob, hint, hfst, hdist, hmi⟩

private lemma integral_diff_one {d : G × G → ℝ} (hd : IsContinuousDistortion d)
    (hr : IsRightInvariantDistortion d) (σ : Measure (G × G)) :
    ∫ g, d (g, 1) ∂(σ.map (fun p : G × G ↦ p.1 * p.2⁻¹)) = ∫ p, d p ∂σ := by
  have : SecondCountableTopology G := secondCountableTopology_of_isContinuousDistortion hd
  have hm : Measurable (fun p : G × G ↦ p.1 * p.2⁻¹) :=
    (continuous_fst.mul continuous_snd.inv).measurable
  have hcont : Continuous fun g : G ↦ d (g, 1) :=
    hd.continuous_d.comp (continuous_id.prodMk continuous_const)
  rw [integral_map hm.aemeasurable hcont.aestronglyMeasurable]
  congr 1
  ext p
  exact (eq_mul_inv_one_of_isRightInvariant hr p.1 p.2).symm

omit [CompactSpace G] in
private lemma isProbabilityMeasure_diffMap [SecondCountableTopology G]
    (σ : Measure (G × G)) [IsProbabilityMeasure σ] :
    IsProbabilityMeasure (σ.map (fun p : G × G ↦ p.1 * p.2⁻¹)) :=
  (Measure.isProbabilityMeasure_map_iff
    (continuous_fst.mul continuous_snd.inv).measurable.aemeasurable).2 inferInstance

/-- **Right inequality of Theorem 11 (Eq. (4), `compgr6.tex:478`)**:
`R_P(δ) ≤ R_U(δ)` for every probability measure `P` on `G` and every distortion level `δ`. -/
theorem rateDistortion_le_haarProbMeasure {d : G × G → ℝ}
    (hd : IsContinuousDistortion d) (hr : IsRightInvariantDistortion d)
    (P : Measure G) [IsProbabilityMeasure P] (δ : ℝ) :
    rateDistortion d P δ ≤ rateDistortion d (Measure.haarProbMeasure G) δ := by
  have : SecondCountableTopology G := secondCountableTopology_of_isContinuousDistortion hd
  conv_rhs => rw [rateDistortion_def]
  refine le_iInf₂ fun σ hσ ↦ le_iInf fun ⟨hint, hfst, hδ⟩ ↦ ?_
  let μ : Measure G := σ.map (fun p : G × G ↦ p.1 * p.2⁻¹)
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_diffMap σ
  have hμ_dist : ∫ g, d (g, 1) ∂μ = δ := (integral_diff_one hd hr σ).trans hδ
  obtain ⟨π', hπ', hint', hfst', hδ', hmi'⟩ := exists_shiftCoupling_of_diff hd hr P μ
  rw [hμ_dist] at hδ'
  have hkl : klDiv μ (Measure.haarProbMeasure G) ≤ mutualInfo σ := by
    simpa using klDiv_diff_le_mutualInfo hd hfst
  exact (rateDistortion_le_mutualInfo hint' hfst' hδ').trans (hmi'.trans hkl)

/-- **Left inequality of Theorem 11 (Eq. (4), `compgr6.tex:478`)**:
`R_U(δ) ≤ R_P(δ) + D(P ‖ U)` for every measure `P` on `G` (in particular every probability
measure) and every `δ`. -/
theorem rateDistortion_haarProbMeasure_le_add_klDiv {d : G × G → ℝ}
    (hd : IsContinuousDistortion d) (hr : IsRightInvariantDistortion d)
    (P : Measure G) (δ : ℝ) :
    rateDistortion d (Measure.haarProbMeasure G) δ ≤
      rateDistortion d P δ + klDiv P (Measure.haarProbMeasure G) := by
  have : SecondCountableTopology G := secondCountableTopology_of_isContinuousDistortion hd
  conv_rhs => rw [rateDistortion_def, ENNReal.iInf₂_add]
  refine le_iInf₂ fun π hπ ↦ ?_
  conv_rhs => rw [ENNReal.iInf_add]
  refine le_iInf fun ⟨hint, hfst, hδ⟩ ↦ ?_
  let μ : Measure G := π.map (fun p : G × G ↦ p.1 * p.2⁻¹)
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_diffMap π
  have hμ_dist : ∫ g, d (g, 1) ∂μ = δ := (integral_diff_one hd hr π).trans hδ
  obtain ⟨π', hπ', hint', hfst', hδ', hmi'⟩ :=
    exists_shiftCoupling_of_diff hd hr (Measure.haarProbMeasure G) μ
  rw [hμ_dist] at hδ'
  exact (rateDistortion_le_mutualInfo hint' hfst' hδ').trans
    (hmi'.trans (klDiv_diff_le_mutualInfo hd hfst))

/-- Inequality-constrained version of `rateDistortion_le_haarProbMeasure`. -/
theorem rateDistortionLe_le_haarProbMeasure {d : G × G → ℝ}
    (hd : IsContinuousDistortion d) (hr : IsRightInvariantDistortion d)
    (P : Measure G) [IsProbabilityMeasure P] (δ : ℝ) :
    rateDistortionLe d P δ ≤ rateDistortionLe d (Measure.haarProbMeasure G) δ := by
  have : SecondCountableTopology G := secondCountableTopology_of_isContinuousDistortion hd
  conv_rhs => rw [rateDistortionLe_def]
  refine le_iInf₂ fun σ hσ ↦ le_iInf fun ⟨hint, hfst, hδ⟩ ↦ ?_
  let μ : Measure G := σ.map (fun p : G × G ↦ p.1 * p.2⁻¹)
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_diffMap σ
  have hμ_dist : ∫ g, d (g, 1) ∂μ ≤ δ := (integral_diff_one hd hr σ).symm ▸ hδ
  obtain ⟨π', hπ', hint', hfst', hδ', hmi'⟩ := exists_shiftCoupling_of_diff hd hr P μ
  rw [← hδ'] at hμ_dist
  have hkl : klDiv μ (Measure.haarProbMeasure G) ≤ mutualInfo σ := by
    simpa using klDiv_diff_le_mutualInfo hd hfst
  exact (rateDistortionLe_le_mutualInfo hint' hfst' hμ_dist).trans (hmi'.trans hkl)

/-- Inequality-constrained version of `rateDistortion_haarProbMeasure_le_add_klDiv`. -/
theorem rateDistortionLe_haarProbMeasure_le_add_klDiv {d : G × G → ℝ}
    (hd : IsContinuousDistortion d) (hr : IsRightInvariantDistortion d)
    (P : Measure G) (δ : ℝ) :
    rateDistortionLe d (Measure.haarProbMeasure G) δ ≤
      rateDistortionLe d P δ + klDiv P (Measure.haarProbMeasure G) := by
  have : SecondCountableTopology G := secondCountableTopology_of_isContinuousDistortion hd
  conv_rhs => rw [rateDistortionLe_def, ENNReal.iInf₂_add]
  refine le_iInf₂ fun π hπ ↦ ?_
  conv_rhs => rw [ENNReal.iInf_add]
  refine le_iInf fun ⟨hint, hfst, hδ⟩ ↦ ?_
  let μ : Measure G := π.map (fun p : G × G ↦ p.1 * p.2⁻¹)
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_diffMap π
  have hμ_dist : ∫ g, d (g, 1) ∂μ ≤ δ := (integral_diff_one hd hr π).symm ▸ hδ
  obtain ⟨π', hπ', hint', hfst', hδ', hmi'⟩ :=
    exists_shiftCoupling_of_diff hd hr (Measure.haarProbMeasure G) μ
  rw [← hδ'] at hμ_dist
  exact (rateDistortionLe_le_mutualInfo hint' hfst' hμ_dist).trans
    (hmi'.trans (klDiv_diff_le_mutualInfo hd hfst))

/-- Real-valued sandwich (`compgr6.tex:478`): when `R_U(δ) < ∞` and `D(P ‖ U) < ∞`,
`(R_U(δ)).toReal - (D(P ‖ U)).toReal ≤ (R_P(δ)).toReal ≤ (R_U(δ)).toReal`. -/
theorem toReal_rateDistortion_sub_klDiv_le {d : G × G → ℝ}
    (hd : IsContinuousDistortion d) (hr : IsRightInvariantDistortion d)
    (P : Measure G) [IsProbabilityMeasure P] {δ : ℝ}
    (hfinU : rateDistortion d (Measure.haarProbMeasure G) δ ≠ ⊤)
    (hfinP : klDiv P (Measure.haarProbMeasure G) ≠ ⊤) :
    (rateDistortion d (Measure.haarProbMeasure G) δ).toReal -
        (klDiv P (Measure.haarProbMeasure G)).toReal ≤ (rateDistortion d P δ).toReal ∧
      (rateDistortion d P δ).toReal ≤
        (rateDistortion d (Measure.haarProbMeasure G) δ).toReal := by
  have hleU := rateDistortion_le_haarProbMeasure hd hr P δ
  have hfinRP : rateDistortion d P δ ≠ ⊤ := ne_top_of_le_ne_top hfinU hleU
  have hlow := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfinRP, hfinP⟩)
    (rateDistortion_haarProbMeasure_le_add_klDiv hd hr P δ)
  rw [ENNReal.toReal_add hfinRP hfinP] at hlow
  exact ⟨by linarith, ENNReal.toReal_mono hfinU hleU⟩

end RateDistComparison

section GibbsDuality

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

private lemma d_coupling_lower_bound {d : G × G → ℝ} (hd : IsContinuousDistortion d)
    (hr : IsRightInvariantDistortion d) {π : Measure (G × G)} [IsProbabilityMeasure π]
    (hfst : π.fst = Measure.haarProbMeasure G) (β : ℝ) :
    ENNReal.ofReal (β * (∫ p, d p ∂π) - Real.log (partitionFun d β)) ≤ mutualInfo π := by
  have : SecondCountableTopology G := secondCountableTopology_of_isContinuousDistortion hd
  let U := Measure.haarProbMeasure G
  let μ : Measure G := π.map (fun p : G × G ↦ p.1 * p.2⁻¹)
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_diffMap π
  have hdist : ∫ g, d (g, 1) ∂μ = ∫ p, d p ∂π := integral_diff_one hd hr π
  have hkl : klDiv μ U ≤ mutualInfo π := by
    simpa [hfst] using klDiv_diff_le_mutualInfo hd hfst
  have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv (μ := μ) (ν := U)
    (f := fun g : G ↦ β * d (g, 1)) ((integrable_d_one hd μ).const_mul β)
    (integrable_exp_mul_d_one hd β)
  rw [integral_const_mul, hdist, ← partitionFun_def] at hdv
  exact hdv.trans hkl

/-- **Gibbs rate-distortion formula (`compgr6.tex:504-518`)**:
`R_U(δ(β)) = D(P_β ‖ U)` and `R_U(δ(β)).toReal = β * δ(β) - log Z(β)`. -/
theorem rateDistortion_haarProbMeasure_gibbsDistortion {d : G × G → ℝ}
    (hd : IsContinuousDistortion d) (hr : IsRightInvariantDistortion d) (β : ℝ) :
    rateDistortion d (Measure.haarProbMeasure G) (gibbsDistortion d β) =
      klDiv (gibbsMeasure d β) (Measure.haarProbMeasure G) := by
  have : SecondCountableTopology G := secondCountableTopology_of_isContinuousDistortion hd
  have : MeasurableMul₂ G := ContinuousMul.measurableMul₂
  have : IsProbabilityMeasure (gibbsMeasure d β) := isProbabilityMeasure_gibbsMeasure hd β
  let U := Measure.haarProbMeasure G
  refine le_antisymm ?_ ?_
  · let π : Measure (G × G) := ((gibbsMeasure d β).prod U).map (diffEquiv G).symm
    have hprob : IsProbabilityMeasure π :=
      (Measure.isProbabilityMeasure_map_iff (diffEquiv G).symm.measurable.aemeasurable).2
        inferInstance
    have hint : Integrable d π := integrable_d_of_compact hd π
    have hfst : π.fst = U := by
      dsimp only [π]
      rw [Measure.fst, Measure.map_map measurable_fst (diffEquiv G).symm.measurable]
      have hm : (Prod.fst ∘ (diffEquiv G).symm : G × G → G) = fun p ↦ p.1 * p.2 := by
        ext p; simp [diffEquiv]
      rw [hm]
      exact mconv_haarProbMeasure_right (gibbsMeasure d β)
    have hsnd : π.snd = U := by
      dsimp only [π]
      rw [Measure.snd, Measure.map_map measurable_snd (diffEquiv G).symm.measurable]
      have hm : (Prod.snd ∘ (diffEquiv G).symm : G × G → G) = Prod.snd := by
        ext p; simp [diffEquiv]
      rw [hm, Measure.map_snd_prod, measure_univ, one_smul]
    have hdist : ∫ p, d p ∂π = gibbsDistortion d β := by
      dsimp only [π]
      rw [integral_map (diffEquiv G).symm.measurable.aemeasurable
          hd.continuous_d.aestronglyMeasurable]
      have hd_eq : (fun q : G × G ↦ d ((diffEquiv G).symm q)) = fun q : G × G ↦ d (q.1, 1) := by
        funext ⟨z, y⟩
        have h1 := (isRightInvariantDistortion_iff d).mp hr z 1 y
        simpa [diffEquiv] using h1
      rw [hd_eq]
      have hint_prod : Integrable (fun q : G × G ↦ d (q.1, 1)) ((gibbsMeasure d β).prod U) :=
        (hd.continuous_d.comp (continuous_fst.prodMk
          continuous_const)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [integral_prod _ hint_prod]
      simp [integral_const, gibbsDistortion_def]
    have hsymm : (U.prod U).map (diffEquiv G).symm = U.prod U := by
      conv_lhs => rw [← map_diffEquiv_haar_prod (P := U)]
      rw [MeasurableEquiv.map_symm_map]
    have hmi : mutualInfo π = klDiv (gibbsMeasure d β) U := by
      rw [mutualInfo_def, hfst, hsnd, ← hsymm,
        klDiv_map_measurableEquiv ((gibbsMeasure d β).prod U) (U.prod U) (diffEquiv G).symm,
        klDiv_prod_eq_mutualInfo_add]
      simp
    exact (rateDistortion_le_mutualInfo hint hfst hdist).trans_eq hmi
  · rw [rateDistortion_def, klDiv_gibbsMeasure_haarProbMeasure hd β]
    refine le_iInf₂ fun π _ ↦ le_iInf fun ⟨_, hfst, hδ⟩ ↦ ?_
    simpa [hδ] using d_coupling_lower_bound hd hr hfst β

/-- For `β ≤ 0` (`δ(β) ≤ d_crit`), `rateDistortionLe d U (δ(β)) = klDiv (gibbsMeasure d β) U`. -/
theorem rateDistortionLe_haarProbMeasure_gibbsDistortion_of_nonpos {d : G × G → ℝ}
    (hd : IsContinuousDistortion d) (hr : IsRightInvariantDistortion d)
    {β : ℝ} (hβ : β ≤ 0) :
    rateDistortionLe d (Measure.haarProbMeasure G) (gibbsDistortion d β) =
      klDiv (gibbsMeasure d β) (Measure.haarProbMeasure G) := by
  refine le_antisymm ?_ ?_
  · exact (rateDistortionLe_le_rateDistortion d (Measure.haarProbMeasure G)
      (gibbsDistortion d β)).trans_eq
      (rateDistortion_haarProbMeasure_gibbsDistortion hd hr β)
  · rw [rateDistortionLe_def, klDiv_gibbsMeasure_haarProbMeasure hd β]
    refine le_iInf₂ fun π _ ↦ le_iInf fun ⟨_, hfst, hδ⟩ ↦ ?_
    have hmul : β * gibbsDistortion d β ≤ β * (∫ p, d p ∂π) :=
      mul_le_mul_of_nonpos_left hδ hβ
    exact (ENNReal.ofReal_le_ofReal (by linarith)).trans (d_coupling_lower_bound hd hr hfst β)

/-- **Theorem `RateDistThm`, first part (`compgr6.tex:469-470`)**:
`R_U^*(β) = log Z(β)` for every `β : ℝ`. -/
theorem rateDistortionConj_haarProbMeasure {d : G × G → ℝ}
    (hd : IsContinuousDistortion d) (hr : IsRightInvariantDistortion d) (β : ℝ) :
    rateDistortionConj d (Measure.haarProbMeasure G) β = Real.log (partitionFun d β) := by
  let U := Measure.haarProbMeasure G
  let S : Set ℝ := {r : ℝ | ∃ δ : ℝ, rateDistortion d U δ ≠ ⊤ ∧
    r = β * δ - (rateDistortion d U δ).toReal}
  rw [rateDistortionConj_def]
  have hmem : Real.log (partitionFun d β) ∈ S := by
    refine ⟨gibbsDistortion d β, ?_, ?_⟩
    · rw [rateDistortion_haarProbMeasure_gibbsDistortion hd hr β]
      exact klDiv_gibbsMeasure_ne_top hd β
    · rw [rateDistortion_haarProbMeasure_gibbsDistortion hd hr β,
        toReal_klDiv_gibbsMeasure hd β]
      ring
  have hub : ∀ δ : ℝ, rateDistortion d U δ ≠ ⊤ →
      β * δ - (rateDistortion d U δ).toReal ≤ Real.log (partitionFun d β) := by
    intro δ hfin
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let ε0 : ℝ≥0 := ⟨ε, hε.le⟩
    have hε0 : (ε0 : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (NNReal.coe_ne_zero.mp hε.ne')
    have hlt : rateDistortion d U δ < rateDistortion d U δ + (ε0 : ℝ≥0∞) :=
      ENNReal.lt_add_right hfin hε0
    nth_rw 1 [rateDistortion_def] at hlt
    rw [iInf_lt_iff] at hlt
    obtain ⟨π, hlt⟩ := hlt
    rw [iInf_lt_iff] at hlt
    obtain ⟨hπ, hlt⟩ := hlt
    rw [iInf_lt_iff] at hlt
    obtain ⟨⟨hint, hfst, hδ⟩, hmi⟩ := hlt
    have hadd_ne : rateDistortion d U δ + (ε0 : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.coe_ne_top⟩
    have hmi_fin : mutualInfo π ≠ ⊤ := hmi.ne_top
    have hlow := (ENNReal.ofReal_le_iff_le_toReal hmi_fin).mp
      (by simpa [hδ] using d_coupling_lower_bound hd hr hfst β)
    have hmi_le : (mutualInfo π).toReal ≤ (rateDistortion d U δ).toReal + ε := by
      have h1 := ENNReal.toReal_mono hadd_ne hmi.le
      rwa [ENNReal.toReal_add hfin ENNReal.coe_ne_top, ENNReal.coe_toReal] at h1
    linarith
  refine le_antisymm
    (csSup_le ⟨_, hmem⟩ (by rintro _ ⟨δ, hfin, rfl⟩; exact hub δ hfin))
    (le_csSup ⟨Real.log (partitionFun d β),
      by rintro _ ⟨δ, hfin, rfl⟩; exact hub δ hfin⟩ hmem)

/-- **Biconjugate recovery (`compgr6.tex:458-462`)**: for `[Nontrivial G]` and `δ ∈ (0, d_max)`,
`rateDistortion d U δ` is finite, attained by `gibbsMeasure d β` with `gibbsDistortion d β = δ`,
and `(rateDistortion d U δ).toReal = ⨆ β : ℝ, β * δ - Real.log (partitionFun d β)`. -/
theorem rateDistortion_haarProbMeasure_eq_iSup [Nontrivial G] {d : G × G → ℝ}
    (hd : IsContinuousDistortion d) (hr : IsRightInvariantDistortion d)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 (dMax d)) :
    rateDistortion d (Measure.haarProbMeasure G) δ ≠ ⊤ ∧
      (∃ β : ℝ, gibbsDistortion d β = δ ∧
        rateDistortion d (Measure.haarProbMeasure G) δ =
          klDiv (gibbsMeasure d β) (Measure.haarProbMeasure G)) ∧
      (rateDistortion d (Measure.haarProbMeasure G) δ).toReal =
        ⨆ β : ℝ, β * δ - Real.log (partitionFun d β) := by
  have hmem : δ ∈ Set.range (gibbsDistortion d) := by rwa [range_gibbsDistortion hd hr]
  obtain ⟨β₀, hβ₀⟩ := hmem
  have hrate_eq : rateDistortion d (Measure.haarProbMeasure G) δ =
      klDiv (gibbsMeasure d β₀) (Measure.haarProbMeasure G) := by
    rw [← hβ₀]
    exact rateDistortion_haarProbMeasure_gibbsDistortion hd hr β₀
  have hfin : rateDistortion d (Measure.haarProbMeasure G) δ ≠ ⊤ := by
    rw [hrate_eq]
    exact klDiv_gibbsMeasure_ne_top hd β₀
  have htoReal : (rateDistortion d (Measure.haarProbMeasure G) δ).toReal =
      β₀ * δ - Real.log (partitionFun d β₀) := by
    rw [hrate_eq, toReal_klDiv_gibbsMeasure hd β₀, hβ₀]
  have hub : ∀ β : ℝ, β * δ - Real.log (partitionFun d β) ≤
      (rateDistortion d (Measure.haarProbMeasure G) δ).toReal := fun β ↦ by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let ε0 : ℝ≥0 := ⟨ε, hε.le⟩
    have hε0 : (ε0 : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (NNReal.coe_ne_zero.mp hε.ne')
    have hlt : rateDistortion d (Measure.haarProbMeasure G) δ <
        rateDistortion d (Measure.haarProbMeasure G) δ + (ε0 : ℝ≥0∞) :=
      ENNReal.lt_add_right hfin hε0
    nth_rw 1 [rateDistortion_def] at hlt
    rw [iInf_lt_iff] at hlt
    obtain ⟨π, hlt⟩ := hlt
    rw [iInf_lt_iff] at hlt
    obtain ⟨hπ, hlt⟩ := hlt
    rw [iInf_lt_iff] at hlt
    obtain ⟨⟨hint, hfst, hδπ⟩, hmi⟩ := hlt
    have hadd_ne : rateDistortion d (Measure.haarProbMeasure G) δ + (ε0 : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.coe_ne_top⟩
    have hmi_fin : mutualInfo π ≠ ⊤ := hmi.ne_top
    have hlow := (ENNReal.ofReal_le_iff_le_toReal hmi_fin).mp
      (by simpa [hδπ] using d_coupling_lower_bound hd hr hfst β)
    have hmi_le : (mutualInfo π).toReal ≤
        (rateDistortion d (Measure.haarProbMeasure G) δ).toReal + ε := by
      have h1 := ENNReal.toReal_mono hadd_ne hmi.le
      rwa [ENNReal.toReal_add hfin ENNReal.coe_ne_top, ENNReal.coe_toReal] at h1
    linarith
  have hbdd : BddAbove (Set.range fun β : ℝ ↦ β * δ - Real.log (partitionFun d β)) :=
    ⟨_, by rintro _ ⟨β, rfl⟩; exact hub β⟩
  have hiSup : (rateDistortion d (Measure.haarProbMeasure G) δ).toReal =
      ⨆ β : ℝ, β * δ - Real.log (partitionFun d β) :=
    le_antisymm (by rw [htoReal]; exact le_ciSup hbdd β₀) (ciSup_le hub)
  exact ⟨hfin, ⟨β₀, hβ₀, hrate_eq⟩, hiSup⟩

theorem rateDistortion_ne_top_of_mem_Ioo [Nontrivial G] {d : G × G → ℝ}
    (hd : IsContinuousDistortion d) (hr : IsRightInvariantDistortion d)
    (P : Measure G) [IsProbabilityMeasure P] {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 (dMax d)) :
    rateDistortion d P δ ≠ ⊤ :=
  ne_top_of_le_ne_top (rateDistortion_haarProbMeasure_eq_iSup hd hr hδ).1
    (rateDistortion_le_haarProbMeasure hd hr P δ)

theorem rateDistortion_haarProbMeasure_pos_of_ne_dCrit [Nontrivial G] {d : G × G → ℝ}
    (hd : IsContinuousDistortion d) (hr : IsRightInvariantDistortion d)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 (dMax d)) (hne : δ ≠ dCrit d) :
    0 < rateDistortion d (Measure.haarProbMeasure G) δ := by
  obtain ⟨β, hβ, hrate⟩ := (rateDistortion_haarProbMeasure_eq_iSup hd hr hδ).2.1
  rw [hrate]
  have hβ0 : β ≠ 0 := by rintro rfl; simp at hβ; exact hne hβ.symm
  have : IsProbabilityMeasure (gibbsMeasure d β) := isProbabilityMeasure_gibbsMeasure hd β
  refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
  have heqU : gibbsMeasure d β = Measure.haarProbMeasure G := klDiv_eq_zero_iff.mp h0
  have : SecondCountableTopology G := secondCountableTopology_of_isContinuousDistortion hd
  have hZpos : 0 < partitionFun d β := partitionFun_pos hd β
  have hae_m : AEMeasurable (fun g : G ↦ β * d (g, 1)) (Measure.haarProbMeasure G) :=
    (continuous_const.mul (hd.continuous_d.comp
      (continuous_id.prodMk continuous_const))).measurable.aemeasurable
  have hrn : (fun g : G ↦ ENNReal.ofReal (Real.exp (β * d (g, 1)) / partitionFun d β)) =ᵐ[
      Measure.haarProbMeasure G] 1 := by
    filter_upwards [rnDeriv_tilted_left_self hae_m,
      Measure.rnDeriv_self (Measure.haarProbMeasure G)] with g hg1 hg2
    rw [← gibbsMeasure_def, heqU] at hg1
    rw [hg2] at hg1
    simpa [partitionFun_def] using hg1.symm
  have hae : ∀ᵐ g ∂(Measure.haarProbMeasure G), β * d (g, 1) = Real.log (partitionFun d β) := by
    filter_upwards [hrn] with g hg
    have h1 : Real.exp (β * d (g, 1)) / partitionFun d β = 1 := ENNReal.ofReal_eq_one.mp hg
    have h2 : Real.exp (β * d (g, 1)) = partitionFun d β := (div_eq_one_iff_eq hZpos.ne').mp h1
    simpa [Real.log_exp] using congrArg Real.log h2
  have hae_d : ∀ᵐ g ∂(Measure.haarProbMeasure G), d (g, 1) = Real.log (partitionFun d β) / β := by
    filter_upwards [hae] with g hg
    exact (eq_div_iff hβ0).mpr (by linarith)
  have hall : ∀ g : G, d (g, 1) = Real.log (partitionFun d β) / β := fun g ↦ by
    by_contra hne_d
    have hopen : IsOpen {x : G | d (x, 1) ≠ Real.log (partitionFun d β) / β} :=
      isOpen_compl_singleton.preimage
        (hd.continuous_d.comp (continuous_id.prodMk continuous_const))
    exact (hopen.measure_pos (Measure.haarProbMeasure G) ⟨g, hne_d⟩).ne' (ae_iff.mp hae_d)
  obtain ⟨g₀, hg₀⟩ := exists_ne (1 : G)
  have h1 := hall 1
  have hg := hall g₀
  rw [(hd.eq_zero_iff 1 1).mpr rfl] at h1
  rw [← h1, hd.eq_zero_iff] at hg
  exact hg₀ hg

end GibbsDuality

end Papers.arxiv_0901_0015
