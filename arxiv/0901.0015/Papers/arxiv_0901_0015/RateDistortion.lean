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

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.MeasureTheory.Group.MultiTranslate
public import Papers.arxiv_0901_0015.Distortion

import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
import Mathlib.MeasureTheory.Group.Measure
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Rate-Distortion Functions, Joint Convexity, and Finite-Covering Bounds

This module formalizes the foundational Section 4 definitions, convexity properties, and
finite-covering bounds (`compgr6.tex:438-463`, `574-575`) of Peter Harremoës,
"Maximum Entropy on Compact Groups" (`arXiv:0901.0015`, staged 2009-03-29 revision).

## Main declarations

- `rateDistortion`, `rateDistortionLe`, `rateDistortionConj`, `dCrit`: equality-constrained
  and inequality-constrained rate-distortion functions, convex conjugate `R_P^*`, and critical
  distortion `d_crit = ∫ d(g, 1) dU`.
- `klDiv_smul_add_smul_le_joint`, `mutualInfo_smul_add_smul_le`, `rateDistortion_convex`,
  `rateDistortionLe_convex`: joint convexity of `klDiv`, convexity of `mutualInfo` for fixed first
  marginal, and convexity of `rateDistortion` and `rateDistortionLe`.
- `exists_finset_cover_distortionBall`, `rateDistortionLe_le_log_card`,
  `rateDistortion_dCrit_eq_zero`, `rateDistortionLe_eq_zero_of_dCrit_le`,
  `rateDistortion_le_log_card_of_le_dCrit`: finite-covering bounds (`compgr6.tex:439-443`).

## Source correspondence

- `compgr6.tex:438-463`: `rateDistortion`, `rateDistortionLe`, `rateDistortionConj`,
  `exists_finset_cover_distortionBall`, `rateDistortionLe_le_log_card`,
  `rateDistortion_le_log_card_of_le_dCrit`.
- `compgr6.tex:574-575`: `dCrit`, `rateDistortion_dCrit_eq_zero`.

## Formalization notes

- For `compgr6.tex:441-443` (`R_P(δ) ≤ log k`), equality-constrained `rateDistortion` obeys the
  bound for `0 < δ ≤ dCrit d`, while on `SO(2)` at `δ = 3.9 > dCrit` two balls cover `SO(2)`
  yet `R_U(3.9) > log 2` (see `DistortionRate.lean`); `rateDistortionLe` satisfies `≤ log k`
  for all `δ > 0`.
-/

public section

namespace Papers.arxiv_0901_0015

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Rate-distortion definitions and monotonicity -/

section Definitions

/-- Equality-constrained rate-distortion function `R_P(δ) = inf {I(π) | π.fst = P, E_π[d] = δ}`
(`compgr6.tex:486-487` and Figure 2). -/
noncomputable def rateDistortion {C : Type*} [MeasurableSpace C]
    (d : C × C → ℝ) (P : Measure C) (δ : ℝ) : ℝ≥0∞ :=
  ⨅ (π : Measure (C × C)) (_ : IsProbabilityMeasure π)
    (_ : Integrable d π ∧ π.fst = P ∧ ∫ p, d p ∂π = δ), mutualInfo π

/-- Definitional unfolding of `rateDistortion`. -/
theorem rateDistortion_def {C : Type*} [MeasurableSpace C]
    (d : C × C → ℝ) (P : Measure C) (δ : ℝ) :
    rateDistortion d P δ =
      ⨅ (π : Measure (C × C)) (_ : IsProbabilityMeasure π)
        (_ : Integrable d π ∧ π.fst = P ∧ ∫ p, d p ∂π = δ), mutualInfo π := by
  rfl

/-- Inequality-constrained rate-distortion function
`R_P^≤(δ) = inf {I(π) | π.fst = P, E_π[d] ≤ δ}`. -/
noncomputable def rateDistortionLe {C : Type*} [MeasurableSpace C]
    (d : C × C → ℝ) (P : Measure C) (δ : ℝ) : ℝ≥0∞ :=
  ⨅ (π : Measure (C × C)) (_ : IsProbabilityMeasure π)
    (_ : Integrable d π ∧ π.fst = P ∧ ∫ p, d p ∂π ≤ δ), mutualInfo π

/-- Definitional unfolding of `rateDistortionLe`. -/
theorem rateDistortionLe_def {C : Type*} [MeasurableSpace C]
    (d : C × C → ℝ) (P : Measure C) (δ : ℝ) :
    rateDistortionLe d P δ =
      ⨅ (π : Measure (C × C)) (_ : IsProbabilityMeasure π)
        (_ : Integrable d π ∧ π.fst = P ∧ ∫ p, d p ∂π ≤ δ), mutualInfo π := by
  rfl

/-- Convex conjugate `R_P^*(β) = sup_{δ : R_P(δ) < ∞} (β * δ - R_P(δ).toReal)`
(`compgr6.tex:454-457`). -/
noncomputable def rateDistortionConj {C : Type*} [MeasurableSpace C]
    (d : C × C → ℝ) (P : Measure C) (β : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ δ : ℝ, rateDistortion d P δ ≠ ⊤ ∧
    r = β * δ - (rateDistortion d P δ).toReal}

/-- Definitional unfolding of `rateDistortionConj`. -/
theorem rateDistortionConj_def {C : Type*} [MeasurableSpace C]
    (d : C × C → ℝ) (P : Measure C) (β : ℝ) :
    rateDistortionConj d P β =
      sSup {r : ℝ | ∃ δ : ℝ, rateDistortion d P δ ≠ ⊤ ∧
        r = β * δ - (rateDistortion d P δ).toReal} := by
  rfl

/-- Critical distortion `d_crit = ∫ g, d(g, 1) dU` on a compact group (`compgr6.tex:574-575`). -/
noncomputable def dCrit {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (d : G × G → ℝ) : ℝ :=
  ∫ g, d (g, 1) ∂(Measure.haarProbMeasure G)

/-- Definitional unfolding of `dCrit`. -/
theorem dCrit_def {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (d : G × G → ℝ) :
    dCrit d = ∫ g, d (g, 1) ∂(Measure.haarProbMeasure G) := by
  rfl

theorem rateDistortionLe_le_rateDistortion {C : Type*} [MeasurableSpace C]
    (d : C × C → ℝ) (P : Measure C) (δ : ℝ) :
    rateDistortionLe d P δ ≤ rateDistortion d P δ := by
  rw [rateDistortionLe_def, rateDistortion_def]
  refine le_iInf₂ fun π hπ ↦ le_iInf fun ⟨hint, hfst, heq⟩ ↦ ?_
  exact iInf₂_le_of_le π hπ (iInf_le_of_le ⟨hint, hfst, heq.le⟩ le_rfl)

theorem rateDistortion_le_mutualInfo {C : Type*} [MeasurableSpace C]
    {d : C × C → ℝ} {P : Measure C} {δ : ℝ} {π : Measure (C × C)}
    [IsProbabilityMeasure π] (hint : Integrable d π) (hfst : π.fst = P)
    (hδ : ∫ p, d p ∂π = δ) : rateDistortion d P δ ≤ mutualInfo π :=
  iInf₂_le_of_le π inferInstance (iInf_le_of_le ⟨hint, hfst, hδ⟩ le_rfl)

theorem rateDistortionLe_le_mutualInfo {C : Type*} [MeasurableSpace C]
    {d : C × C → ℝ} {P : Measure C} {δ : ℝ} {π : Measure (C × C)}
    [IsProbabilityMeasure π] (hint : Integrable d π) (hfst : π.fst = P)
    (hδ : ∫ p, d p ∂π ≤ δ) : rateDistortionLe d P δ ≤ mutualInfo π :=
  iInf₂_le_of_le π inferInstance (iInf_le_of_le ⟨hint, hfst, hδ⟩ le_rfl)

theorem rateDistortionLe_antitone {C : Type*} [MeasurableSpace C]
    (d : C × C → ℝ) (P : Measure C) : Antitone (rateDistortionLe d P) := fun δ₁ δ₂ hle ↦ by
  rw [rateDistortionLe_def, rateDistortionLe_def]
  refine le_iInf₂ fun π hπ ↦ le_iInf fun ⟨hint, hfst, hδ⟩ ↦ ?_
  exact iInf₂_le_of_le π hπ (iInf_le_of_le ⟨hint, hfst, hδ.trans hle⟩ le_rfl)

end Definitions

/-! ### 2. Joint convexity of KL divergence and convexity of rate-distortion functions -/

section JointConvexity

private lemma isFiniteMeasure_nnreal_smul {α : Type*} [MeasurableSpace α]
    (c : ℝ≥0) (ρ : Measure α) [IsFiniteMeasure ρ] : IsFiniteMeasure (c • ρ) :=
  ⟨by
    rw [← Measure.coe_nnreal_smul, smul_apply]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top ρ _)⟩

/-- **Joint convexity of relative entropy** in both measure arguments for finite measures. -/
theorem klDiv_smul_add_smul_le_joint {α : Type*} [MeasurableSpace α]
    {μ₁ μ₂ ν₁ ν₂ : Measure α} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] {a b : ℝ≥0} :
    klDiv (a • μ₁ + b • μ₂) (a • ν₁ + b • ν₂) ≤
      (a : ℝ≥0∞) * klDiv μ₁ ν₁ + (b : ℝ≥0∞) * klDiv μ₂ ν₂ := by
  have := isFiniteMeasure_nnreal_smul a μ₁
  have := isFiniteMeasure_nnreal_smul b μ₂
  have := isFiniteMeasure_nnreal_smul a ν₁
  have := isFiniteMeasure_nnreal_smul b ν₂
  rw [TauCeti.klDiv_eq_iSup_integral_sub_integral_exp_sub_one]
  refine iSup₂_le fun f hf ↦ iSup_le fun ⟨M, hM⟩ ↦ ?_
  have hint_m : ∀ (ρ : Measure α), [IsFiniteMeasure ρ] → Integrable f ρ := fun ρ _ ↦
    Integrable.of_bound hf.aestronglyMeasurable M (ae_of_all _ fun x ↦ by
      simpa [Real.norm_eq_abs] using hM x)
  have hexp_m : ∀ (ρ : Measure α), [IsFiniteMeasure ρ] →
      Integrable (fun x ↦ Real.exp (f x) - 1) ρ := fun ρ _ ↦
    Integrable.of_bound ((hf.exp.sub_const 1).aestronglyMeasurable) (Real.exp M + 1)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]
        have hfx := (abs_le.mp (hM x)).2
        have hep : Real.exp (f x) ≤ Real.exp M := Real.exp_le_exp.mpr hfx
        have hexp_nn : 0 < Real.exp (f x) := Real.exp_pos _
        exact abs_le.mpr ⟨by linarith [Real.exp_pos M], by linarith⟩)
  have hexp_n : ∀ (ρ : Measure α), [IsFiniteMeasure ρ] →
      Integrable (fun x ↦ Real.exp (f x)) ρ := fun ρ _ ↦
    ((hexp_m ρ).add (integrable_const 1)).congr (ae_of_all _ fun x ↦ by
      simp only [Pi.add_apply, sub_add_cancel])
  simp only [← Measure.coe_nnreal_smul]
  rw [integral_add_measure ((hint_m μ₁).smul_measure ENNReal.coe_ne_top)
      ((hint_m μ₂).smul_measure ENNReal.coe_ne_top),
    integral_add_measure ((hexp_m ν₁).smul_measure ENNReal.coe_ne_top)
      ((hexp_m ν₂).smul_measure ENNReal.coe_ne_top),
    integral_smul_measure, integral_smul_measure, integral_smul_measure, integral_smul_measure]
  simp only [ENNReal.coe_toReal, smul_eq_mul]
  have hid : (a : ℝ) * (∫ x, f x ∂μ₁) + (b : ℝ) * (∫ x, f x ∂μ₂) -
      ((a : ℝ) * (∫ x, Real.exp (f x) - 1 ∂ν₁) + (b : ℝ) * (∫ x, Real.exp (f x) - 1 ∂ν₂)) =
      (a : ℝ) * (∫ x, f x ∂μ₁ - ∫ x, Real.exp (f x) - 1 ∂ν₁) +
      (b : ℝ) * (∫ x, f x ∂μ₂ - ∫ x, Real.exp (f x) - 1 ∂ν₂) := by ring
  rw [hid]
  refine ENNReal.ofReal_add_le.trans ?_
  rw [ENNReal.ofReal_mul a.coe_nonneg, ENNReal.ofReal_mul b.coe_nonneg,
    ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
  gcongr
  · exact TauCeti.ofReal_integral_sub_integral_exp_sub_one_le_klDiv (hint_m μ₁) (hexp_n ν₁)
  · exact TauCeti.ofReal_integral_sub_integral_exp_sub_one_le_klDiv (hint_m μ₂) (hexp_n ν₂)

private lemma fst_smul_add {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure α} {π₁ π₂ : Measure (α × β)} (h₁ : π₁.fst = P) (h₂ : π₂.fst = P)
    {a b : ℝ≥0} (hab : a + b = 1) :
    (a • π₁ + b • π₂).fst = P := by
  rw [Measure.fst, Measure.map_add _ _ measurable_fst, ← Measure.coe_nnreal_smul,
    ← Measure.coe_nnreal_smul, Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_smul _ measurable_fst.aemeasurable, ← Measure.fst, ← Measure.fst,
    h₁, h₂, ← add_smul, ← ENNReal.coe_add, hab, ENNReal.coe_one, one_smul]

/-- Convexity of mutual information in couplings sharing the same first marginal `P`. -/
theorem mutualInfo_smul_add_smul_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure α} {π₁ π₂ : Measure (α × β)} [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    (h₁ : π₁.fst = P) (h₂ : π₂.fst = P) {a b : ℝ≥0} (hab : a + b = 1) :
    mutualInfo (a • π₁ + b • π₂) ≤
      (a : ℝ≥0∞) * mutualInfo π₁ + (b : ℝ≥0∞) * mutualInfo π₂ := by
  have : SFinite P := h₁ ▸ inferInstance
  let π : Measure (α × β) := a • π₁ + b • π₂
  have hfst : π.fst = P := fst_smul_add h₁ h₂ hab
  have hsnd : π.snd = (a : ℝ≥0∞) • π₁.snd + (b : ℝ≥0∞) • π₂.snd := by
    dsimp only [π]
    rw [Measure.snd, Measure.map_add _ _ measurable_snd, ← Measure.coe_nnreal_smul,
      ← Measure.coe_nnreal_smul, Measure.map_smul _ measurable_snd.aemeasurable,
      Measure.map_smul _ measurable_snd.aemeasurable]; rfl
  have hprod : π.fst.prod π.snd = a • (π₁.fst.prod π₁.snd) + b • (π₂.fst.prod π₂.snd) := by
    rw [hfst, hsnd, Measure.prod_add, Measure.prod_smul_right, Measure.prod_smul_right,
      h₁, h₂, Measure.coe_nnreal_smul, Measure.coe_nnreal_smul]
  simp only [mutualInfo_def]
  rw [hprod]
  exact klDiv_smul_add_smul_le_joint

private lemma isProbabilityMeasure_smul_add {α : Type*} [MeasurableSpace α]
    {μ₁ μ₂ : Measure α} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {a b : ℝ≥0} (hab : a + b = 1) :
    IsProbabilityMeasure (a • μ₁ + b • μ₂) where
  measure_univ := by
    rw [add_apply, Measure.coe_nnreal_smul_apply, Measure.coe_nnreal_smul_apply,
      measure_univ, measure_univ, mul_one, mul_one, ← ENNReal.coe_add, hab, ENNReal.coe_one]

/-- Convexity of `rateDistortion d P` in `δ`. -/
theorem rateDistortion_convex {C : Type*} [MeasurableSpace C]
    (d : C × C → ℝ) (P : Measure C) {δ₁ δ₂ : ℝ} {a b : ℝ≥0} (hab : a + b = 1) :
    rateDistortion d P ((a : ℝ) * δ₁ + (b : ℝ) * δ₂) ≤
      (a : ℝ≥0∞) * rateDistortion d P δ₁ + (b : ℝ≥0∞) * rateDistortion d P δ₂ := by
  rcases eq_or_ne a 0 with rfl | ha
  · have hb : b = 1 := by simpa using hab
    subst hb; simp
  rcases eq_or_ne b 0 with rfl | hb
  · have ha1 : a = 1 := by simpa using hab
    subst ha1; simp
  by_cases htop1 : rateDistortion d P δ₁ = ⊤
  · rw [htop1, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr ha), top_add]; exact le_top
  by_cases htop2 : rateDistortion d P δ₂ = ⊤
  · rw [htop2, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hb), add_top]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hlt1 : rateDistortion d P δ₁ < rateDistortion d P δ₁ + (ε : ℝ≥0∞) :=
    ENNReal.lt_add_right htop1 (ENNReal.coe_ne_zero.mpr hε.ne')
  have hlt2 : rateDistortion d P δ₂ < rateDistortion d P δ₂ + (ε : ℝ≥0∞) :=
    ENNReal.lt_add_right htop2 (ENNReal.coe_ne_zero.mpr hε.ne')
  nth_rw 1 [rateDistortion_def] at hlt1 hlt2
  rw [iInf_lt_iff] at hlt1 hlt2
  obtain ⟨π₁, hlt1⟩ := hlt1
  obtain ⟨π₂, hlt2⟩ := hlt2
  rw [iInf_lt_iff] at hlt1 hlt2
  obtain ⟨hπ₁, hlt1⟩ := hlt1
  obtain ⟨hπ₂, hlt2⟩ := hlt2
  rw [iInf_lt_iff] at hlt1 hlt2
  obtain ⟨⟨hint₁, hfst₁, hδ₁⟩, hmi₁⟩ := hlt1
  obtain ⟨⟨hint₂, hfst₂, hδ₂⟩, hmi₂⟩ := hlt2
  let π : Measure (C × C) := a • π₁ + b • π₂
  have hprob : IsProbabilityMeasure π := isProbabilityMeasure_smul_add hab
  have hint : Integrable d π := by
    dsimp only [π]
    rw [← Measure.coe_nnreal_smul, ← Measure.coe_nnreal_smul]
    exact (hint₁.smul_measure ENNReal.coe_ne_top).add_measure
      (hint₂.smul_measure ENNReal.coe_ne_top)
  have hfst : π.fst = P := fst_smul_add hfst₁ hfst₂ hab
  have hdist : ∫ p, d p ∂π = (a : ℝ) * δ₁ + (b : ℝ) * δ₂ := by
    dsimp only [π]
    simp only [← Measure.coe_nnreal_smul]
    rw [integral_add_measure (hint₁.smul_measure ENNReal.coe_ne_top)
        (hint₂.smul_measure ENNReal.coe_ne_top),
      integral_smul_measure, integral_smul_measure]
    simp only [ENNReal.coe_toReal, smul_eq_mul, hδ₁, hδ₂]
  have hle_mi := (rateDistortion_le_mutualInfo hint hfst hdist).trans
    (mutualInfo_smul_add_smul_le hfst₁ hfst₂ hab)
  calc rateDistortion d P ((a : ℝ) * δ₁ + (b : ℝ) * δ₂)
      ≤ (a : ℝ≥0∞) * mutualInfo π₁ + (b : ℝ≥0∞) * mutualInfo π₂ := hle_mi
    _ ≤ (a : ℝ≥0∞) * (rateDistortion d P δ₁ + ε) +
          (b : ℝ≥0∞) * (rateDistortion d P δ₂ + ε) := by
        gcongr
    _ = (a : ℝ≥0∞) * rateDistortion d P δ₁ + (b : ℝ≥0∞) * rateDistortion d P δ₂ + ε := by
        rw [mul_add, mul_add]
        have hab_e : (a : ℝ≥0∞) * (ε : ℝ≥0∞) + (b : ℝ≥0∞) * (ε : ℝ≥0∞) = (ε : ℝ≥0∞) := by
          rw [← add_mul, ← ENNReal.coe_add, hab, ENNReal.coe_one, one_mul]
        calc (a : ℝ≥0∞) * rateDistortion d P δ₁ + (a : ℝ≥0∞) * (ε : ℝ≥0∞) +
              ((b : ℝ≥0∞) * rateDistortion d P δ₂ + (b : ℝ≥0∞) * (ε : ℝ≥0∞))
            = (a : ℝ≥0∞) * rateDistortion d P δ₁ + (b : ℝ≥0∞) * rateDistortion d P δ₂ +
                ((a : ℝ≥0∞) * (ε : ℝ≥0∞) + (b : ℝ≥0∞) * (ε : ℝ≥0∞)) := by ac_rfl
          _ = _ := by rw [hab_e]

/-- Convexity of `rateDistortionLe d P` in `δ`. -/
theorem rateDistortionLe_convex {C : Type*} [MeasurableSpace C]
    (d : C × C → ℝ) (P : Measure C) {δ₁ δ₂ : ℝ} {a b : ℝ≥0} (hab : a + b = 1) :
    rateDistortionLe d P ((a : ℝ) * δ₁ + (b : ℝ) * δ₂) ≤
      (a : ℝ≥0∞) * rateDistortionLe d P δ₁ + (b : ℝ≥0∞) * rateDistortionLe d P δ₂ := by
  rcases eq_or_ne a 0 with rfl | ha
  · have hb : b = 1 := by simpa using hab
    subst hb; simp
  rcases eq_or_ne b 0 with rfl | hb
  · have ha1 : a = 1 := by simpa using hab
    subst ha1; simp
  by_cases htop1 : rateDistortionLe d P δ₁ = ⊤
  · rw [htop1, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr ha), top_add]; exact le_top
  by_cases htop2 : rateDistortionLe d P δ₂ = ⊤
  · rw [htop2, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hb), add_top]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hlt1 : rateDistortionLe d P δ₁ < rateDistortionLe d P δ₁ + (ε : ℝ≥0∞) :=
    ENNReal.lt_add_right htop1 (ENNReal.coe_ne_zero.mpr hε.ne')
  have hlt2 : rateDistortionLe d P δ₂ < rateDistortionLe d P δ₂ + (ε : ℝ≥0∞) :=
    ENNReal.lt_add_right htop2 (ENNReal.coe_ne_zero.mpr hε.ne')
  nth_rw 1 [rateDistortionLe_def] at hlt1 hlt2
  rw [iInf_lt_iff] at hlt1 hlt2
  obtain ⟨π₁, hlt1⟩ := hlt1
  obtain ⟨π₂, hlt2⟩ := hlt2
  rw [iInf_lt_iff] at hlt1 hlt2
  obtain ⟨hπ₁, hlt1⟩ := hlt1
  obtain ⟨hπ₂, hlt2⟩ := hlt2
  rw [iInf_lt_iff] at hlt1 hlt2
  obtain ⟨⟨hint₁, hfst₁, hδ₁⟩, hmi₁⟩ := hlt1
  obtain ⟨⟨hint₂, hfst₂, hδ₂⟩, hmi₂⟩ := hlt2
  let π : Measure (C × C) := a • π₁ + b • π₂
  have hprob : IsProbabilityMeasure π := isProbabilityMeasure_smul_add hab
  have hint : Integrable d π := by
    dsimp only [π]
    rw [← Measure.coe_nnreal_smul, ← Measure.coe_nnreal_smul]
    exact (hint₁.smul_measure ENNReal.coe_ne_top).add_measure
      (hint₂.smul_measure ENNReal.coe_ne_top)
  have hfst : π.fst = P := fst_smul_add hfst₁ hfst₂ hab
  have hdist : ∫ p, d p ∂π ≤ (a : ℝ) * δ₁ + (b : ℝ) * δ₂ := by
    dsimp only [π]
    simp only [← Measure.coe_nnreal_smul]
    rw [integral_add_measure (hint₁.smul_measure ENNReal.coe_ne_top)
        (hint₂.smul_measure ENNReal.coe_ne_top),
      integral_smul_measure, integral_smul_measure]
    simp only [ENNReal.coe_toReal, smul_eq_mul]
    gcongr
  have hle_mi := (rateDistortionLe_le_mutualInfo hint hfst hdist).trans
    (mutualInfo_smul_add_smul_le hfst₁ hfst₂ hab)
  calc rateDistortionLe d P ((a : ℝ) * δ₁ + (b : ℝ) * δ₂)
      ≤ (a : ℝ≥0∞) * mutualInfo π₁ + (b : ℝ≥0∞) * mutualInfo π₂ := hle_mi
    _ ≤ (a : ℝ≥0∞) * (rateDistortionLe d P δ₁ + ε) +
          (b : ℝ≥0∞) * (rateDistortionLe d P δ₂ + ε) := by
        gcongr
    _ = (a : ℝ≥0∞) * rateDistortionLe d P δ₁ + (b : ℝ≥0∞) * rateDistortionLe d P δ₂ + ε := by
        rw [mul_add, mul_add]
        have hab_e : (a : ℝ≥0∞) * (ε : ℝ≥0∞) + (b : ℝ≥0∞) * (ε : ℝ≥0∞) = (ε : ℝ≥0∞) := by
          rw [← add_mul, ← ENNReal.coe_add, hab, ENNReal.coe_one, one_mul]
        calc (a : ℝ≥0∞) * rateDistortionLe d P δ₁ + (a : ℝ≥0∞) * (ε : ℝ≥0∞) +
              ((b : ℝ≥0∞) * rateDistortionLe d P δ₂ + (b : ℝ≥0∞) * (ε : ℝ≥0∞))
            = (a : ℝ≥0∞) * rateDistortionLe d P δ₁ + (b : ℝ≥0∞) * rateDistortionLe d P δ₂ +
                ((a : ℝ≥0∞) * (ε : ℝ≥0∞) + (b : ℝ≥0∞) * (ε : ℝ≥0∞)) := by ac_rfl
          _ = _ := by rw [hab_e]

end JointConvexity

/-! ### 3. Integrability helpers and finite-covering logarithmic bounds -/

section FiniteCoveringBounds

/-- Any continuous distortion is integrable wrt every finite Borel measure on `C × C`. -/
theorem integrable_d_of_compact {C : Type*} [TopologicalSpace C] [CompactSpace C]
    [MeasurableSpace C] [BorelSpace C] {d : C × C → ℝ} (hd : IsContinuousDistortion d)
    (π : Measure (C × C)) [IsFiniteMeasure π] : Integrable d π := by
  have : SecondCountableTopology C := secondCountableTopology_of_isContinuousDistortion hd
  exact hd.continuous_d.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- `g ↦ d (g, 1)` is integrable wrt every finite Borel measure on `G`. -/
theorem integrable_d_one {G : Type*} [One G] [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] {d : G × G → ℝ} (hd : IsContinuousDistortion d)
    (μ : Measure G) [IsFiniteMeasure μ] : Integrable (fun g ↦ d (g, 1)) μ := by
  have : SecondCountableTopology G := secondCountableTopology_of_isContinuousDistortion hd
  have hcont : Continuous fun g : G ↦ d (g, 1) :=
    hd.continuous_d.comp (continuous_id.prodMk continuous_const)
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private noncomputable def pickBallCenter {C : Type*} (d : C × C → ℝ) (δ : ℝ) (c₀ : C) :
    List C → C → C
  | [], _ => c₀
  | y :: ys, x => if d (x, y) < δ then y else pickBallCenter d δ c₀ ys x

private lemma measurable_pickBallCenter {C : Type*} [TopologicalSpace C] [MeasurableSpace C]
    [BorelSpace C] {d : C × C → ℝ} (hd : IsContinuousDistortion d) (δ : ℝ) (c₀ : C) :
    ∀ l : List C, Measurable (pickBallCenter d δ c₀ l)
  | [] => measurable_const
  | y :: ys =>
      Measurable.ite (isOpen_distortionBall hd y δ).measurableSet measurable_const
        (measurable_pickBallCenter hd δ c₀ ys)

private lemma pickBallCenter_spec {C : Type*} {d : C × C → ℝ} {δ : ℝ} {c₀ : C} :
    ∀ (l : List C) {x : C}, (∃ y ∈ l, d (x, y) < δ) →
      pickBallCenter d δ c₀ l x ∈ l ∧ d (x, pickBallCenter d δ c₀ l x) < δ
  | [], _, ⟨_, hy, _⟩ => by cases hy
  | y :: ys, x, ⟨z, hz, hdz⟩ => by
      dsimp only [pickBallCenter]
      split_ifs with hxy
      · exact ⟨List.mem_cons_self, hxy⟩
      · have hys : ∃ w ∈ ys, d (x, w) < δ := by
          rcases List.mem_cons.mp hz with rfl | hmem
          · exact absurd hdz hxy
          · exact ⟨z, hmem, hdz⟩
        obtain ⟨hm, hd'⟩ := pickBallCenter_spec ys hys
        exact ⟨List.mem_cons_of_mem y hm, hd'⟩

private lemma klDiv_dirac_le_of_singleton_ge {C : Type*} [MeasurableSpace C]
    [MeasurableSingletonClass C] {ν : Measure C} [IsProbabilityMeasure ν]
    {y : C} {m : ℕ} (hm : 0 < m) (hν : (m : ℝ≥0∞)⁻¹ ≤ ν {y}) :
    klDiv (Measure.dirac y) ν ≤ ENNReal.ofReal (Real.log m) := by
  rw [TauCeti.klDiv_eq_iSup_integral_sub_log_integral_exp]
  refine iSup₂_le fun f hf ↦ iSup_le fun ⟨M, hM⟩ ↦ ?_
  have hf_int : Integrable (fun x ↦ Real.exp (f x)) ν :=
    Integrable.of_bound hf.exp.aestronglyMeasurable (Real.exp M)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (abs_le.mp (hM x)).2)
  have hdirac_f : ∫ x, f x ∂Measure.dirac y = f y := integral_dirac' f y hf.stronglyMeasurable
  have hind : ({y} : Set C).indicator (fun x ↦ Real.exp (f x)) ≤ fun x ↦ Real.exp (f x) :=
    fun x ↦ by by_cases hx : x ∈ ({y} : Set C) <;> simp [hx, (Real.exp_pos _).le]
  have hmono : ∫ x in ({y} : Set C), Real.exp (f x) ∂ν ≤ ∫ x, Real.exp (f x) ∂ν := by
    rw [← integral_indicator (measurableSet_singleton y)]
    exact integral_mono (hf_int.indicator (measurableSet_singleton y)) hf_int hind
  have hsing : ∫ x in ({y} : Set C), Real.exp (f x) ∂ν = Real.exp (f y) * ν.real {y} := by
    rw [Measure.restrict_singleton, integral_smul_measure, integral_dirac, smul_eq_mul,
      Measure.real_def, mul_comm]
  have hν_real : (m : ℝ)⁻¹ ≤ ν.real {y} := by
    have h1 := ENNReal.toReal_mono (measure_ne_top ν {y}) hν
    simpa [Measure.real_def] using h1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlow : Real.exp (f y) * (m : ℝ)⁻¹ ≤ ∫ x, Real.exp (f x) ∂ν :=
    (mul_le_mul_of_nonneg_left hν_real (Real.exp_pos _).le).trans (hsing ▸ hmono)
  have hlog : f y - Real.log m ≤ Real.log (∫ x, Real.exp (f x) ∂ν) := by
    calc f y - Real.log m = Real.log (Real.exp (f y) * (m : ℝ)⁻¹) := by
          rw [Real.log_mul (Real.exp_pos _).ne' (inv_ne_zero hm_pos.ne'), Real.log_exp,
            Real.log_inv, sub_eq_add_neg]
      _ ≤ Real.log (∫ x, Real.exp (f x) ∂ν) :=
          Real.log_le_log (by positivity) hlow
  rw [hdirac_f]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Existence of a finite covering by `δ`-distortion balls on a compact space
(`compgr6.tex:439-441`). -/
theorem exists_finset_cover_distortionBall {C : Type*} [TopologicalSpace C] [CompactSpace C]
    {d : C × C → ℝ} (hd : IsContinuousDistortion d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : Finset C, ∀ x : C, ∃ y ∈ s, d (x, y) < δ := by
  have hcov : (Set.univ : Set C) ⊆ ⋃ y : C, {x : C | d (x, y) < δ} := fun x _ ↦
    Set.mem_iUnion.mpr ⟨x, by simpa [(hd.eq_zero_iff x x).mpr rfl] using hδ⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun y : C ↦ {x : C | d (x, y) < δ})
    (fun y ↦ isOpen_distortionBall hd y δ) hcov
  exact ⟨s, fun x ↦ by
    simpa only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] using hs (Set.mem_univ x)⟩

private lemma exists_ballCoverCoupling {C : Type*} [TopologicalSpace C] [CompactSpace C]
    [MeasurableSpace C] [BorelSpace C] {d : C × C → ℝ} (hd : IsContinuousDistortion d)
    (P : Measure C) [IsProbabilityMeasure P] {δ : ℝ} {s : Finset C}
    (hcov : ∀ x : C, ∃ y ∈ s, d (x, y) < δ) :
    ∃ π : Measure (C × C), IsProbabilityMeasure π ∧ Integrable d π ∧ π.fst = P ∧
      (∀ᵐ p ∂π, d p < δ) ∧ mutualInfo π ≤ ENNReal.ofReal (Real.log s.card) := by
  have : T2Space C := t2Space_of_isContinuousDistortion hd
  have : SecondCountableTopology C := secondCountableTopology_of_isContinuousDistortion hd
  obtain ⟨x₀⟩ : Nonempty C := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h01 : (0 : ℝ≥0∞) = 1 := by
      simpa [Set.univ_eq_empty_iff.mpr hne] using (measure_univ (μ := P)).symm
    norm_num at h01
  obtain ⟨y₀, hy₀, _⟩ := hcov x₀
  have hm_pos : 0 < s.card := Finset.card_pos.mpr ⟨y₀, hy₀⟩
  let φ : C → C := pickBallCenter d δ y₀ s.toList
  have hφ_meas : Measurable φ := measurable_pickBallCenter hd δ y₀ s.toList
  have hφ_spec : ∀ x : C, φ x ∈ s ∧ d (x, φ x) < δ := fun x ↦ by
    obtain ⟨y, hy, hdy⟩ := hcov x
    obtain ⟨hmem, hd'⟩ := pickBallCenter_spec s.toList ⟨y, Finset.mem_toList.mpr hy, hdy⟩
    exact ⟨Finset.mem_toList.mp hmem, hd'⟩
  let π : Measure (C × C) := P.map (fun x ↦ (x, φ x))
  have hpair : Measurable (fun x : C ↦ (x, φ x)) := measurable_id.prodMk hφ_meas
  have hprob : IsProbabilityMeasure π :=
    (Measure.isProbabilityMeasure_map_iff hpair.aemeasurable).2 inferInstance
  have hint : Integrable d π := integrable_d_of_compact hd π
  have hfst : π.fst = P := by
    dsimp only [π]
    rw [Measure.fst, Measure.map_map measurable_fst hpair]
    change P.map id = P
    exact Measure.map_id
  have hae : ∀ᵐ p ∂π, d p < δ := by
    dsimp only [π]
    rw [ae_map_iff hpair.aemeasurable
      (measurableSet_lt hd.continuous_d.measurable measurable_const)]
    exact ae_of_all _ fun x ↦ (hφ_spec x).2
  let U_s : Measure C := (s.card : ℝ≥0∞)⁻¹ • Measure.sum (fun y : s ↦ Measure.dirac y.1)
  have hU_s_prob : IsProbabilityMeasure U_s := ⟨by
    simp only [U_s, smul_apply, Measure.sum_apply _ MeasurableSet.univ, measure_univ,
      tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
      mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hm_pos.ne') (ENNReal.natCast_ne_top _)⟩
  have hmi : mutualInfo π ≤ ENNReal.ofReal (Real.log s.card) := by
    rw [show π = P ⊗ₘ Kernel.deterministic φ hφ_meas from
        (Measure.compProd_deterministic hφ_meas).symm,
      ← channelMutualInfo_def]
    refine channelMutualInfo_le_of_ae_klDiv_le (ν := U_s) (ae_of_all _ fun x ↦ ?_)
    rw [Kernel.deterministic_apply]
    refine klDiv_dirac_le_of_singleton_ge hm_pos ?_
    have hy_mem : φ x ∈ s := (hφ_spec x).1
    have hle_sum : (1 : ℝ≥0∞) ≤ Measure.sum (fun y : s ↦ Measure.dirac y.1) {φ x} := by
      have h1 := Measure.le_sum (fun y : s ↦ Measure.dirac y.1) ⟨φ x, hy_mem⟩
        (s := ({φ x} : Set C))
      simpa using h1
    calc (s.card : ℝ≥0∞)⁻¹ = (s.card : ℝ≥0∞)⁻¹ * 1 := (mul_one _).symm
      _ ≤ (s.card : ℝ≥0∞)⁻¹ * Measure.sum (fun y : s ↦ Measure.dirac y.1) {φ x} := by gcongr
      _ = U_s {φ x} := by simp [U_s, smul_apply]
  exact ⟨π, hprob, hint, hfst, hae, hmi⟩

/-- **Finite-covering bound (`compgr6.tex:441-443`)** for `rateDistortionLe`:
for any `δ > 0` and finite covering `s` of `C` by `δ`-distortion balls,
`rateDistortionLe d P δ ≤ ENNReal.ofReal (Real.log s.card)`. -/
theorem rateDistortionLe_le_log_card {C : Type*} [TopologicalSpace C] [CompactSpace C]
    [MeasurableSpace C] [BorelSpace C] {d : C × C → ℝ} (hd : IsContinuousDistortion d)
    (P : Measure C) [IsProbabilityMeasure P] {δ : ℝ} {s : Finset C}
    (hcov : ∀ x : C, ∃ y ∈ s, d (x, y) < δ) :
    rateDistortionLe d P δ ≤ ENNReal.ofReal (Real.log s.card) := by
  obtain ⟨π, hprob, hint, hfst, hae, hmi⟩ := exists_ballCoverCoupling hd P hcov
  have hle : ∫ p, d p ∂π ≤ δ :=
    (integral_mono_ae hint (integrable_const δ) (hae.mono fun _ h ↦ h.le)).trans_eq (by simp)
  exact (rateDistortionLe_le_mutualInfo hint hfst hle).trans hmi

private lemma integral_d_prod_haarProbMeasure {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {d : G × G → ℝ} (hd : IsContinuousDistortion d) (hr : IsRightInvariantDistortion d)
    (P : Measure G) [IsProbabilityMeasure P] :
    ∫ p, d p ∂(P.prod (Measure.haarProbMeasure G)) = dCrit d := by
  have : SecondCountableTopology G := secondCountableTopology_of_isContinuousDistortion hd
  have hint : Integrable d (P.prod (Measure.haarProbMeasure G)) := integrable_d_of_compact hd _
  rw [integral_prod _ hint]
  have hinner : ∀ x : G, ∫ y, d (x, y) ∂(Measure.haarProbMeasure G) = dCrit d := fun x ↦ by
    have hmap : Measure.map (fun y : G ↦ x * y⁻¹) (Measure.haarProbMeasure G) =
        Measure.haarProbMeasure G := by
      have hm : (fun y : G ↦ x * y⁻¹) = (x * ·) ∘ Inv.inv := rfl
      rw [hm, ← Measure.map_map (continuous_const_mul x).measurable continuous_inv.measurable,
        Measure.map_inv_eq_self, MeasureTheory.map_mul_left_eq_self]
    have hcont : Continuous (fun g : G ↦ d (g, 1)) :=
      hd.continuous_d.comp (continuous_id.prodMk continuous_const)
    calc ∫ y, d (x, y) ∂(Measure.haarProbMeasure G)
        = ∫ y, d (x * y⁻¹, 1) ∂(Measure.haarProbMeasure G) := by
          congr 1; ext y; exact eq_mul_inv_one_of_isRightInvariant hr x y
      _ = ∫ g, d (g, 1) ∂(Measure.map (fun y : G ↦ x * y⁻¹) (Measure.haarProbMeasure G)) :=
          (integral_map (by fun_prop) hcont.aestronglyMeasurable).symm
      _ = dCrit d := by rw [hmap, dCrit_def]
  simp_rw [hinner, integral_const, probReal_univ, one_smul]

/-- **Critical distortion rate vanishes**: `rateDistortion d P (dCrit d) = 0`. -/
theorem rateDistortion_dCrit_eq_zero {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {d : G × G → ℝ} (hd : IsContinuousDistortion d) (hr : IsRightInvariantDistortion d)
    (P : Measure G) [IsProbabilityMeasure P] :
    rateDistortion d P (dCrit d) = 0 := by
  have : SecondCountableTopology G := secondCountableTopology_of_isContinuousDistortion hd
  refine le_antisymm ?_ bot_le
  have hle := rateDistortion_le_mutualInfo (d := d) (P := P) (δ := dCrit d)
    (π := P.prod (Measure.haarProbMeasure G)) (integrable_d_of_compact hd _)
    (by simp) (integral_d_prod_haarProbMeasure hd hr P)
  simpa using hle

/-- For `δ ≥ dCrit d`, `rateDistortionLe d P δ = 0`. -/
theorem rateDistortionLe_eq_zero_of_dCrit_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {d : G × G → ℝ} (hd : IsContinuousDistortion d) (hr : IsRightInvariantDistortion d)
    (P : Measure G) [IsProbabilityMeasure P] {δ : ℝ} (hδ : dCrit d ≤ δ) :
    rateDistortionLe d P δ = 0 :=
  le_antisymm
    ((rateDistortionLe_antitone d P hδ).trans
      ((rateDistortionLe_le_rateDistortion d P (dCrit d)).trans
        (le_of_eq (rateDistortion_dCrit_eq_zero hd hr P))))
    bot_le

/-- **Finite-covering bound (`compgr6.tex:441-443`)** for equality-constrained `rateDistortion`:
for `0 < δ ≤ dCrit d` on a compact group with right-invariant distortion,
`rateDistortion d P δ ≤ ENNReal.ofReal (Real.log s.card)`. -/
theorem rateDistortion_le_log_card_of_le_dCrit {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {d : G × G → ℝ} (hd : IsContinuousDistortion d) (hr : IsRightInvariantDistortion d)
    (P : Measure G) [IsProbabilityMeasure P] {δ : ℝ} (hδc : δ ≤ dCrit d)
    {s : Finset G} (hcov : ∀ x : G, ∃ y ∈ s, d (x, y) < δ) :
    rateDistortion d P δ ≤ ENNReal.ofReal (Real.log s.card) := by
  have : SecondCountableTopology G := secondCountableTopology_of_isContinuousDistortion hd
  obtain ⟨π₀, hprob₀, hint₀, hfst₀, hae₀, hmi₀⟩ := exists_ballCoverCoupling hd P hcov
  let δ₀ : ℝ := ∫ p, d p ∂π₀
  have hδ₀_lt : δ₀ < δ := by
    have hpos : 0 < ∫ p, (δ - d p) ∂π₀ := by
      refine (integral_pos_iff_support_of_nonneg_ae
        (hae₀.mono fun p hp ↦ sub_nonneg.mpr hp.le)
        ((integrable_const δ).sub hint₀)).mpr ?_
      have hsupp : π₀ (Function.support fun p ↦ δ - d p) = 1 := by
        have hm : Measurable (fun p ↦ δ - d p) := measurable_const.sub hd.continuous_d.measurable
        have hcomp : π₀ (Function.support fun p ↦ δ - d p)ᶜ = 0 := by
          rw [show (Function.support fun p ↦ δ - d p)ᶜ = {p | ¬ (δ - d p ≠ 0)} by ext p; simp]
          exact ae_iff.mp (hae₀.mono fun p hp ↦ (sub_pos.mpr hp).ne')
        exact (prob_compl_eq_zero_iff (measurableSet_support hm)).mp hcomp
      simp [hsupp]
    rw [integral_sub (integrable_const δ) hint₀, integral_const, probReal_univ, one_smul] at hpos
    linarith
  have hdenom : 0 < dCrit d - δ₀ := by linarith
  let t : ℝ := (δ - δ₀) / (dCrit d - δ₀)
  have ht0 : 0 < t := div_pos (by linarith) hdenom
  have ht1 : t ≤ 1 := (div_le_one hdenom).mpr (by linarith)
  let a : ℝ≥0 := ⟨1 - t, sub_nonneg.mpr ht1⟩
  let b : ℝ≥0 := ⟨t, ht0.le⟩
  have hab : a + b = 1 := by apply NNReal.eq; change (1 - t) + t = 1; ring
  have hcomb : (a : ℝ) * δ₀ + (b : ℝ) * dCrit d = δ := by
    change (1 - t) * δ₀ + t * dCrit d = δ
    dsimp [t]; field_simp [hdenom.ne']; ring
  have hconv := rateDistortion_convex d P (δ₁ := δ₀) (δ₂ := dCrit d) hab
  rw [hcomb, rateDistortion_dCrit_eq_zero hd hr P, mul_zero, add_zero] at hconv
  have hπ₀_le : rateDistortion d P δ₀ ≤ ENNReal.ofReal (Real.log s.card) :=
    (rateDistortion_le_mutualInfo hint₀ hfst₀ rfl).trans hmi₀
  calc rateDistortion d P δ ≤ (a : ℝ≥0∞) * rateDistortion d P δ₀ := hconv
    _ ≤ 1 * rateDistortion d P δ₀ := by
        gcongr
        exact_mod_cast (show (a : ℝ) ≤ 1 by change 1 - t ≤ 1; linarith)
    _ = rateDistortion d P δ₀ := one_mul _
    _ ≤ ENNReal.ofReal (Real.log s.card) := hπ₀_le

end FiniteCoveringBounds

end Papers.arxiv_0901_0015
