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

public import PaperLib.MeasureTheory.Group.MultiTranslate
public import PaperLib.MeasureTheory.Group.SpecialOrthogonal
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import Mathlib.Topology.Instances.AddCircle.Defs

import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Haar Probability Measure, Theorem 9, Closed Subgroups, and Examples

Formalization of Sections 1 & 3 of Peter Harremoës, "Maximum Entropy on Compact Groups"
(`arXiv:0901.0015`, staged 2009-03-29 revision): Haar probability measures, convolution powers,
Theorem 9 (`compgr6.tex:371-390`), closed subgroup KL index formula (Eq. (3)), die rotations
(Example 1), `SO(2) ≃ₜ* ℝ / 2πℤ` (Example 2), and Fourier densities (Examples 8 and 10).

## Main declarations & source correspondence
- `compgr6.tex:107-120` (Examples 1–2): `faceEquiv`, `faceVec`, `dieRotGroup`, `dieRotToSO3`,
  `dieRotToSO3_injective`, `dieRotEquiv`, `card_dieRotGroup`, `card_dieRotGroup_lt_perm_fin6`,
  `exists_perm_not_mem_dieRotGroup`, `exists_so3_not_perm_faceVec`, `dieRotGroup_transitive`,
  `uniformFin6Measure`, `eq_uniformFin6Measure_of_dieRotInvariant`, `so2EquivAddCircle`,
  `so2_mul_comm`, `compactSpace_so2`, `infinite_so2`, `infinite_so3`, `haarProbMeasure_so2_eq`.
- `compgr6.tex:327-390` (Definition 7, Example 8 / Eq. (2), Theorem 9): `IsLeftHaarProb`,
  `IsRightHaarProb`, `IsHaarProb`, `mconvPow`, `thm1_tfae`, `thm1_tfae_of_secondCountable`,
  `fourierDensity`, `fourierDensitySO2`, `fourierProbMeasure`, `dirac_mconv_fourierProbMeasure`,
  `isLeftHaarProb_fourierProbMeasure_tfae`.
- `compgr6.tex:415-434` (Example 10 & Eq. (3)): `klDiv_fourierProbMeasure_eq`,
  `fourier_quad_integral_eq`, `toReal_klDiv_fourierProbMeasure_le`,
  `abs_toReal_klDiv_fourierProbMeasure_sub_le`, `subgroupHaarProbMeasure`,
  `haarProbMeasure_closedSubgroup_of_finiteIndex`,
  `klDiv_subgroupHaarProbMeasure_of_finiteIndex`,
  `haarProbMeasure_closedSubgroup_eq_zero_of_infiniteIndex`,
  `klDiv_subgroupHaarProbMeasure_of_infiniteIndex`, `klDiv_subgroupHaarProbMeasure_ne_top_iff`.

## Formalization notes
- Example 10 (`compgr6.tex:415-424`): `fourier_quad_integral_eq` and
  `toReal_klDiv_fourierProbMeasure_le` establish the exact chi-squared upper bound
  `D(P) ≤ (1/2) ∑ a_n^2`, while `abs_toReal_klDiv_fourierProbMeasure_sub_le` establishes the
  quadratic Taylor asymptotic `|D(P) - (1/4) ∑ a_n^2| ≤ 2 (∑ |a_n|)^3`.
- Theorem 9 (`compgr6.tex:371-390`): prose mentions "four conditions" before listing five bullets;
  `thm1_tfae` proves the six-way equivalence with `U = Measure.haarProbMeasure G`.
-/

public section

namespace Papers.arxiv_0901_0015

open Filter InformationTheory MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology

/-! ### 1. Haar probability measures and convolution powers (`compgr6.tex:327-341`) -/

section HaarPredicates

variable {G : Type*} [Group G] [MeasurableSpace G]

/-- A measure `P` on `G` is a left Haar probability measure. -/
def IsLeftHaarProb (P : Measure G) : Prop := IsProbabilityMeasure P ∧ P.IsMulLeftInvariant

/-- Definitional unfolding of `IsLeftHaarProb`. -/
theorem isLeftHaarProb_def (P : Measure G) :
    IsLeftHaarProb P = (IsProbabilityMeasure P ∧ P.IsMulLeftInvariant) := by rfl

@[simp]
theorem isLeftHaarProb_iff (P : Measure G) :
    IsLeftHaarProb P ↔ IsProbabilityMeasure P ∧ P.IsMulLeftInvariant := by rfl

/-- A measure `P` on `G` is a right Haar probability measure. -/
def IsRightHaarProb (P : Measure G) : Prop := IsProbabilityMeasure P ∧ P.IsMulRightInvariant

/-- Definitional unfolding of `IsRightHaarProb`. -/
theorem isRightHaarProb_def (P : Measure G) :
    IsRightHaarProb P = (IsProbabilityMeasure P ∧ P.IsMulRightInvariant) := by rfl

@[simp]
theorem isRightHaarProb_iff (P : Measure G) :
    IsRightHaarProb P ↔ IsProbabilityMeasure P ∧ P.IsMulRightInvariant := by rfl

/-- A measure `P` on `G` is a Haar probability measure if it is both left- and right-invariant. -/
def IsHaarProb (P : Measure G) : Prop := IsLeftHaarProb P ∧ IsRightHaarProb P

/-- Definitional unfolding of `IsHaarProb`. -/
theorem isHaarProb_def (P : Measure G) :
    IsHaarProb P = (IsLeftHaarProb P ∧ IsRightHaarProb P) := by rfl

@[simp]
theorem isHaarProb_iff (P : Measure G) :
    IsHaarProb P ↔ IsProbabilityMeasure P ∧ P.IsMulLeftInvariant ∧ P.IsMulRightInvariant :=
  ⟨fun ⟨hL, hR⟩ ↦ ⟨hL.1, hL.2, hR.2⟩, fun ⟨hP, hL, hR⟩ ↦ ⟨⟨hP, hL⟩, ⟨hP, hR⟩⟩⟩

/-- A probability measure `P` is left-invariant iff `Measure.dirac g ∗ₘ P = P` for all `g : G`. -/
theorem forall_dirac_mconv_eq_self_iff [MeasurableMul₂ G] (P : Measure G) [IsProbabilityMeasure P] :
    (∀ g : G, Measure.dirac g ∗ₘ P = P) ↔ P.IsMulLeftInvariant :=
  ⟨fun h ↦ ⟨fun g ↦ by simpa [Measure.dirac_mconv] using h g⟩,
    fun _ g ↦ by rw [Measure.dirac_mconv]; exact MeasureTheory.map_mul_left_eq_self P g⟩

/-- A probability measure `P` is right-invariant iff `P ∗ₘ Measure.dirac g = P` for all `g : G`. -/
theorem forall_mconv_dirac_eq_self_iff [MeasurableMul₂ G] (P : Measure G) [IsProbabilityMeasure P] :
    (∀ g : G, P ∗ₘ Measure.dirac g = P) ↔ P.IsMulRightInvariant :=
  ⟨fun h ↦ ⟨fun g ↦ by simpa [Measure.mconv_dirac] using h g⟩,
    fun _ g ↦ by rw [Measure.mconv_dirac]; exact MeasureTheory.map_mul_right_eq_self P g⟩

/-- Convolution characterization of `IsLeftHaarProb`. -/
theorem isLeftHaarProb_iff_dirac_mconv [MeasurableMul₂ G] (P : Measure G) :
    IsLeftHaarProb P ↔ IsProbabilityMeasure P ∧ ∀ g : G, Measure.dirac g ∗ₘ P = P :=
  (isLeftHaarProb_iff P).trans <|
    and_congr_right fun hP ↦ let _ := hP; (forall_dirac_mconv_eq_self_iff P).symm

/-- Convolution characterization of `IsRightHaarProb`. -/
theorem isRightHaarProb_iff_mconv_dirac [MeasurableMul₂ G] (P : Measure G) :
    IsRightHaarProb P ↔ IsProbabilityMeasure P ∧ ∀ g : G, P ∗ₘ Measure.dirac g = P :=
  (isRightHaarProb_iff P).trans <|
    and_congr_right fun hP ↦ let _ := hP; (forall_mconv_dirac_eq_self_iff P).symm

end HaarPredicates

section CompactHaarPredicates

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- Normalized compact Haar measure satisfies `IsLeftHaarProb`. -/
theorem isLeftHaarProb_haarProbMeasure :
    IsLeftHaarProb (Measure.haarProbMeasure G) := ⟨inferInstance, inferInstance⟩

/-- Normalized compact Haar measure satisfies `IsRightHaarProb`. -/
theorem isRightHaarProb_haarProbMeasure :
    IsRightHaarProb (Measure.haarProbMeasure G) := ⟨inferInstance, inferInstance⟩

/-- Normalized compact Haar measure satisfies `IsHaarProb`. -/
theorem isHaarProb_haarProbMeasure : IsHaarProb (Measure.haarProbMeasure G) :=
  ⟨isLeftHaarProb_haarProbMeasure, isRightHaarProb_haarProbMeasure⟩

end CompactHaarPredicates

section MconvPow

/-- The `n`-fold multiplicative convolution power `P^{\ast n}` on a measurable monoid. -/
noncomputable def mconvPow {G : Type*} [Monoid G] [MeasurableSpace G] (P : Measure G) :
    ℕ → Measure G
  | 0 => Measure.dirac 1
  | n + 1 => P ∗ₘ mconvPow P n

/-- Definitional characterization of `mconvPow`. -/
theorem mconvPow_def {G : Type*} [Monoid G] [MeasurableSpace G] (P : Measure G) :
    mconvPow P 0 = Measure.dirac 1 ∧ ∀ n : ℕ, mconvPow P (n + 1) = P ∗ₘ mconvPow P n :=
  ⟨by rfl, fun _ ↦ by rfl⟩

@[simp]
theorem mconvPow_zero {G : Type*} [Monoid G] [MeasurableSpace G] (P : Measure G) :
    mconvPow P 0 = Measure.dirac 1 := by rfl

/-- Recursive step `mconvPow P (n + 1) = P ∗ₘ mconvPow P n`. -/
theorem mconvPow_succ {G : Type*} [Monoid G] [MeasurableSpace G] (P : Measure G) (n : ℕ) :
    mconvPow P (n + 1) = P ∗ₘ mconvPow P n := by rfl

/-- Each convolution power of an `SFinite` measure is `SFinite`. -/
instance instSFiniteMconvPow {G : Type*} [Monoid G] [MeasurableSpace G] (P : Measure G)
    [SFinite P] : ∀ n : ℕ, SFinite (mconvPow P n)
  | 0 => by rw [mconvPow_zero]; infer_instance
  | n + 1 => by rw [mconvPow_succ]; let _ := instSFiniteMconvPow P n; infer_instance

/-- Each convolution power of a probability measure is a probability measure. -/
instance instIsProbabilityMeasureMconvPow {G : Type*} [Monoid G] [MeasurableSpace G]
    (P : Measure G) [IsProbabilityMeasure P] : ∀ n : ℕ, IsProbabilityMeasure (mconvPow P n)
  | 0 => by rw [mconvPow_zero]; infer_instance
  | n + 1 => by rw [mconvPow_succ]; let _ := instIsProbabilityMeasureMconvPow P n; infer_instance

@[simp]
theorem mconvPow_one {G : Type*} [Monoid G] [MeasurableSpace G] [MeasurableMul₂ G]
    (P : Measure G) [SFinite P] : mconvPow P 1 = P := by
  rw [mconvPow_succ, mconvPow_zero, Measure.mconv_dirac_one]

/-- Right-associative step `mconvPow P (n + 1) = mconvPow P n ∗ₘ P`. -/
theorem mconvPow_succ_right {G : Type*} [Monoid G] [MeasurableSpace G] [MeasurableMul₂ G]
    (P : Measure G) [SFinite P] (n : ℕ) : mconvPow P (n + 1) = mconvPow P n ∗ₘ P := by
  induction n with
  | zero => rw [mconvPow_zero, mconvPow_one, Measure.dirac_one_mconv]
  | succ k ih =>
      conv_lhs => rw [mconvPow_succ P (k + 1), ih, ← Measure.mconv_assoc, ← mconvPow_succ P k]

/-- Additivity law `mconvPow P (m + n) = mconvPow P m ∗ₘ mconvPow P n`. -/
theorem mconvPow_add {G : Type*} [Monoid G] [MeasurableSpace G] [MeasurableMul₂ G]
    (P : Measure G) [SFinite P] (m n : ℕ) : mconvPow P (m + n) = mconvPow P m ∗ₘ mconvPow P n := by
  induction m with
  | zero => rw [zero_add, mconvPow_zero, Measure.dirac_one_mconv]
  | succ k ih => rw [Nat.succ_add, mconvPow_succ, ih, ← Measure.mconv_assoc, ← mconvPow_succ]

/-- Left convolution with `Measure.haarProbMeasure G` absorbs any probability measure. -/
@[simp]
theorem haarProbMeasure_mconv_left {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G]
    (P : Measure G) [IsProbabilityMeasure P] :
    Measure.haarProbMeasure G ∗ₘ P = Measure.haarProbMeasure G := by
  ext s hs; rw [Measure.mconv, Measure.map_apply measurable_mul hs,
    Measure.prod_apply_symm (hs.preimage measurable_mul)]
  simp_rw [show ∀ y : G, Measure.haarProbMeasure G
      ((fun x : G ↦ (x, y)) ⁻¹' ((fun p : G × G ↦ p.1 * p.2) ⁻¹' s)) =
    Measure.haarProbMeasure G s from fun y ↦
      MeasureTheory.measure_preimage_mul_right _ y s, lintegral_const, measure_univ, mul_one]

/-- Right convolution with `Measure.haarProbMeasure G` absorbs any probability measure. -/
@[simp]
theorem mconv_haarProbMeasure_right {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G]
    (P : Measure G) [IsProbabilityMeasure P] :
    P ∗ₘ Measure.haarProbMeasure G = Measure.haarProbMeasure G := by
  ext s hs; rw [Measure.mconv, Measure.map_apply measurable_mul hs,
    Measure.prod_apply (hs.preimage measurable_mul)]
  simp_rw [show ∀ x : G, Measure.haarProbMeasure G
      (Prod.mk x ⁻¹' ((fun p : G × G ↦ p.1 * p.2) ⁻¹' s)) = Measure.haarProbMeasure G s from
    fun x ↦ MeasureTheory.measure_preimage_mul _ x s, lintegral_const, measure_univ, mul_one]

/-- Positive convolution powers of `Measure.haarProbMeasure G` equal `Measure.haarProbMeasure G`. -/
theorem mconvPow_haarProbMeasure {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G] {n : ℕ} (hn : 1 ≤ n) :
    mconvPow (Measure.haarProbMeasure G) n = Measure.haarProbMeasure G := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ _ _ ih => rw [mconvPow_succ, ih, haarProbMeasure_mconv_left]

end MconvPow

/-! ### 2. Theorem 9: Characterization of Haar measure (`compgr6.tex:371-390`) -/

section TheoremOne

private lemma continuous_integral_mul_right {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
    (U : Measure G) [IsFiniteMeasure U] (f : C(G, ℝ)) :
    Continuous fun x : G ↦ ∫ y, f (x * y) ∂U := by
  let Φ : C(G, C(G, ℝ)) := ContinuousMap.curry ⟨fun p : G × G ↦ f (p.1 * p.2), by fun_prop⟩
  have hc : ∀ ψ : C(G, ℝ), Integrable ψ U :=
    fun ψ ↦ ψ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let L : C(G, ℝ) →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun ψ := ∫ y, ψ y ∂U, map_add' ψ₁ ψ₂ := integral_add (hc ψ₁) (hc ψ₂),
      map_smul' c ψ := integral_smul c ψ } (U.real Set.univ) fun ψ ↦
    (norm_integral_le_integral_norm _).trans <| (integral_mono (hc ψ).norm (integrable_const _)
      fun y ↦ ψ.norm_coe_le_norm y).trans_eq (by simp [smul_eq_mul])
  exact (L.continuous.comp Φ.continuous).congr fun _ ↦ rfl

private lemma integral_mul_left_eq_of_mconv_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G]
    {P U : Measure G} [IsProbabilityMeasure P] [IsProbabilityMeasure U]
    (hPpos : P.IsOpenPosMeasure) (hm : P ∗ₘ U = U) (f : C(G, ℝ)) (g : G) :
    ∫ y, f (g * y) ∂U = ∫ y, f y ∂U := by
  let F : G → ℝ := fun x ↦ ∫ y, f (x * y) ∂U
  have hFc : Continuous F := continuous_integral_mul_right U f
  have hF_avg : ∀ x : G, F x = ∫ p, F (x * p) ∂P := fun x ↦ by
    have hcf : Continuous fun z : G ↦ f (x * z) := f.continuous.comp (continuous_const_mul x)
    have hint_prod : Integrable (fun q : G × G ↦ f (x * (q.1 * q.2))) (P.prod U) :=
      ⟨(f.continuous.measurable.comp ((measurable_const_mul x).comp
        measurable_mul)).stronglyMeasurable.aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (Eventually.of_forall fun _ ↦ f.norm_coe_le_norm _)⟩
    calc F x = ∫ z, f (x * z) ∂(P ∗ₘ U) := by rw [hm]
      _ = ∫ q : G × G, f (x * (q.1 * q.2)) ∂(P.prod U) := by
          rw [Measure.mconv, integral_map measurable_mul.aemeasurable hcf.aestronglyMeasurable]
      _ = ∫ p, ∫ y, f (x * (p * y)) ∂U ∂P := integral_prod _ hint_prod
      _ = ∫ p, F (x * p) ∂P :=
          integral_congr_ae (Eventually.of_forall fun p ↦ by simp [F, mul_assoc])
  obtain ⟨x₀, -, hx₀_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hFc.continuousOn
  have hF_const : ∀ p : G, F (x₀ * p) = F x₀ := fun p ↦ by
    by_contra hne
    have hpos : 0 < F x₀ - F (x₀ * p) := sub_pos.mpr (lt_of_le_of_ne (hx₀_max (Set.mem_univ _)) hne)
    let δ : ℝ := (F x₀ - F (x₀ * p)) / 2; have hδ : 0 < δ := half_pos hpos
    let V : Set G := {q : G | δ < F x₀ - F (x₀ * q)}
    have hFcq : Continuous fun q : G ↦ F (x₀ * q) := hFc.comp (continuous_const_mul x₀)
    have hVo : IsOpen V := isOpen_lt continuous_const (continuous_const.sub hFcq)
    have hPV : 0 < P.real V := ENNReal.toReal_pos_iff.mpr
      ⟨hVo.measure_pos P ⟨p, half_lt_self hpos⟩, measure_lt_top P V⟩
    have hint_q : Integrable (fun q : G ↦ F (x₀ * q)) P :=
      hFcq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_rhs : Integrable (fun q : G ↦ F x₀ - F (x₀ * q)) P := (integrable_const _).sub hint_q
    have h_int_0 : ∫ q, (F x₀ - F (x₀ * q)) ∂P = 0 := by
      rw [integral_sub (integrable_const _) hint_q, integral_const, probReal_univ, smul_eq_mul,
        one_mul, ← hF_avg x₀, sub_self]
    have h_le : δ * P.real V ≤ ∫ q, (F x₀ - F (x₀ * q)) ∂P := by
      rw [← mul_comm (P.real V), ← smul_eq_mul, ← integral_indicator_const _ hVo.measurableSet]
      refine integral_mono (IntegrableOn.integrable_indicator integrableOn_const hVo.measurableSet)
        hint_rhs fun q ↦ ?_
      by_cases hq : q ∈ V
      · simpa [V, Set.indicator_of_mem hq] using (show δ < F x₀ - F (x₀ * q) from hq).le
      · simp only [Set.indicator_of_notMem hq, sub_nonneg]; exact hx₀_max (Set.mem_univ _)
    rw [h_int_0] at h_le; linarith [mul_pos hδ hPV]
  have h1 := hF_const (x₀⁻¹ * g); have h2 := hF_const x₀⁻¹
  simp only [mul_inv_cancel_left, mul_inv_cancel] at h1 h2; simpa [F] using h1.trans h2.symm

private lemma isLeftHaarProb_of_mconv_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableMul₂ G] {P U : Measure G} [IsProbabilityMeasure P] [IsProbabilityMeasure U]
    [U.Regular] (hPpos : P.IsOpenPosMeasure) (hm : P ∗ₘ U = U) : IsLeftHaarProb U := by
  refine ⟨inferInstance, ⟨fun g ↦ ?_⟩⟩
  have : (U.map (g * ·)).Regular := Measure.Regular.map (Homeomorph.mulLeft g)
  exact Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ by
    change ∫ x, f.toContinuousMap x ∂(U.map (g * ·)) = ∫ x, f.toContinuousMap x ∂U
    rw [integral_map (continuous_const_mul g).aemeasurable
      f.toContinuousMap.continuous.aestronglyMeasurable]
    exact integral_mul_left_eq_of_mconv_eq hPpos hm f.toContinuousMap g

private lemma mconv_inv_eq {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G] (μ ν : Measure G) [SFinite μ]
    [SFinite ν] : (μ ∗ₘ ν).inv = ν.inv ∗ₘ μ.inv := by
  have hi : Measurable (Inv.inv : G → G) := continuous_inv.measurable
  rw [Measure.inv_def, Measure.mconv, Measure.mconv, Measure.map_map hi measurable_mul,
    show ((fun x : G ↦ x⁻¹) ∘ fun p : G × G ↦ p.1 * p.2) = (fun p : G × G ↦ p.1 * p.2) ∘
      Prod.swap ∘ Prod.map Inv.inv Inv.inv from funext fun ⟨_, _⟩ ↦ mul_inv_rev _ _,
    ← Measure.map_map measurable_mul (measurable_swap.comp (hi.prodMap hi)),
    ← Measure.map_map measurable_swap (hi.prodMap hi),
    ← Measure.map_prod_map μ ν hi hi, Measure.prod_swap, ← Measure.inv_def, ← Measure.inv_def]

private theorem isRightHaarProb_of_mconv_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableMul₂ G] {P U : Measure G} [IsProbabilityMeasure P] [IsProbabilityMeasure U]
    [U.Regular] (hPpos : P.IsOpenPosMeasure) (hm : U ∗ₘ P = U) : IsRightHaarProb U := by
  have hm_inv : P.inv ∗ₘ U.inv = U.inv := by rw [← mconv_inv_eq, hm]
  have hprob : ∀ μ : Measure G, [IsProbabilityMeasure μ] → IsProbabilityMeasure μ.inv :=
    fun μ _ ↦ ⟨by rw [Measure.inv_def, Measure.map_apply continuous_inv.measurable .univ]; simp⟩
  have _ := hprob P; have _ := hprob U
  have hpos_P : P.inv.IsOpenPosMeasure := ⟨fun V hVo ⟨x, hx⟩ ↦ by
    rw [Measure.inv_def, Measure.map_apply continuous_inv.measurable hVo.measurableSet]
    exact ((hVo.preimage continuous_inv).measure_pos P ⟨x⁻¹, by simpa using hx⟩).ne'⟩
  have _ : U.inv.Regular := by
    change (U.map (Homeomorph.inv G)).Regular; exact Measure.Regular.map (Homeomorph.inv G)
  have hU_inv : U.inv = Measure.haarProbMeasure G :=
    let _ := (isLeftHaarProb_of_mconv_eq hpos_P hm_inv).2
    Measure.eq_haarProbMeasure_of_isMulLeftInvariant U.inv
  rw [show U = Measure.haarProbMeasure G by rw [← Measure.inv_inv U, hU_inv, Measure.inv_eq_self]]
  exact isRightHaarProb_haarProbMeasure

/-- Any right-invariant Borel probability measure equals `Measure.haarProbMeasure G`. -/
theorem haarProbMeasure_unique_of_isRightHaarProb {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (U : Measure G) [IsProbabilityMeasure U] [U.IsMulRightInvariant] :
    U = Measure.haarProbMeasure G := by
  have _ : IsProbabilityMeasure U.inv :=
    ⟨by rw [Measure.inv_def, Measure.map_apply continuous_inv.measurable .univ]; simp⟩
  rw [← Measure.inv_inv U, Measure.eq_haarProbMeasure_of_isMulLeftInvariant U.inv,
    Measure.inv_eq_self]

/-- **Theorem 9 (`compgr6.tex:371-390`)**: six-way Haar characterization. -/
theorem thm1_tfae {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G]
    (U : Measure G) [IsProbabilityMeasure U] [U.Regular] :
    List.TFAE [IsLeftHaarProb U, IsRightHaarProb U, U.IsOpenPosMeasure ∧ U ∗ₘ U = U,
      ∃ P : Measure G, IsProbabilityMeasure P ∧ P.IsOpenPosMeasure ∧ P ∗ₘ U = U,
      ∃ P : Measure G, IsProbabilityMeasure P ∧ P.IsOpenPosMeasure ∧ U ∗ₘ P = U,
      U = Measure.haarProbMeasure G] := by
  tfae_have 1 → 6 := fun ⟨_, hL⟩ ↦ let _ := hL; Measure.eq_haarProbMeasure_of_isMulLeftInvariant U
  tfae_have 2 → 6 := fun ⟨_, hR⟩ ↦ let _ := hR; haarProbMeasure_unique_of_isRightHaarProb U
  tfae_have 6 → 1 := fun h ↦ h ▸ isLeftHaarProb_haarProbMeasure
  tfae_have 6 → 2 := fun h ↦ h ▸ isRightHaarProb_haarProbMeasure
  tfae_have 6 → 3 := fun h ↦ h ▸ ⟨inferInstance, haarProbMeasure_mconv_left _⟩
  tfae_have 3 → 4 := fun ⟨hpos, hid⟩ ↦ ⟨U, inferInstance, hpos, hid⟩
  tfae_have 3 → 5 := fun ⟨hpos, hid⟩ ↦ ⟨U, inferInstance, hpos, hid⟩
  tfae_have 4 → 1 := fun ⟨_, hP, hPpos, hm⟩ ↦ let _ := hP; isLeftHaarProb_of_mconv_eq hPpos hm
  tfae_have 5 → 2 := fun ⟨_, hP, hPpos, hm⟩ ↦ let _ := hP; isRightHaarProb_of_mconv_eq hPpos hm
  tfae_finish

/-- **Theorem 9 (`compgr6.tex:371-390`)**: second-countable version (`U.Regular` automatic). -/
theorem thm1_tfae_of_secondCountable {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (U : Measure G) [IsProbabilityMeasure U] :
    List.TFAE [IsLeftHaarProb U, IsRightHaarProb U, U.IsOpenPosMeasure ∧ U ∗ₘ U = U,
      ∃ P : Measure G, IsProbabilityMeasure P ∧ P.IsOpenPosMeasure ∧ P ∗ₘ U = U,
      ∃ P : Measure G, IsProbabilityMeasure P ∧ P.IsOpenPosMeasure ∧ U ∗ₘ P = U,
      U = Measure.haarProbMeasure G] := by
  have : MeasurableMul₂ G := ContinuousMul.measurableMul₂
  have : U.Regular := inferInstance; exact thm1_tfae U

end TheoremOne

/-! ### 3. Closed Subgroup Index Formula (Eq. (3), `compgr6.tex:426-434`) -/

section ClosedSubgroupIndex

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

scoped instance instIsTopologicalGroupClosedSubgroup (F : ClosedSubgroup G) :
    IsTopologicalGroup F :=
  Topology.IsInducing.subtypeVal.isTopologicalGroup (F : Subgroup G).subtype

/-- The Haar probability measure `U_F` on `F : ClosedSubgroup G`, pushed forward to `G`. -/
noncomputable def subgroupHaarProbMeasure (F : ClosedSubgroup G) : Measure G :=
  (Measure.haarProbMeasure F).map Subtype.val

/-- Definitional characterization of `subgroupHaarProbMeasure`. -/
theorem subgroupHaarProbMeasure_def (F : ClosedSubgroup G) :
    subgroupHaarProbMeasure F = (Measure.haarProbMeasure F).map Subtype.val := by rfl

@[simp]
theorem subgroupHaarProbMeasure_apply (F : ClosedSubgroup G) (s : Set G) :
    subgroupHaarProbMeasure F s = Measure.haarProbMeasure F (Subtype.val ⁻¹' s) := by
  have hemb : MeasurableEmbedding (Subtype.val : F → G) :=
    MeasurableEmbedding.subtype_coe F.isClosed'.measurableSet
  rw [subgroupHaarProbMeasure_def, hemb.map_apply]

/-- `subgroupHaarProbMeasure F` is a Borel probability measure on `G`. -/
instance instIsProbabilityMeasureSubgroupHaarProbMeasure (F : ClosedSubgroup G) :
    IsProbabilityMeasure (subgroupHaarProbMeasure F) where measure_univ := by simp

/-- `subgroupHaarProbMeasure F` assigns measure `1` to `F`. -/
theorem subgroupHaarProbMeasure_coe (F : ClosedSubgroup G) :
    subgroupHaarProbMeasure F (F : Set G) = 1 := by
  rw [subgroupHaarProbMeasure_apply,
    show (Subtype.val ⁻¹' (F : Set G) : Set F) = Set.univ from by ext x; simp, measure_univ]

/-- `subgroupHaarProbMeasure F` assigns measure `0` to `Fᶜ`. -/
theorem subgroupHaarProbMeasure_compl_coe (F : ClosedSubgroup G) :
    subgroupHaarProbMeasure F (F : Set G)ᶜ = 0 :=
  (prob_compl_eq_zero_iff F.isClosed'.measurableSet).mpr (subgroupHaarProbMeasure_coe F)

private lemma eq_of_mul_eq_one_helper {a b : ℝ≥0∞} (ha0 : a ≠ 0) (hat : a ≠ ∞)
    (h : a * b = 1) : b = a⁻¹ := by
  rw [← one_mul b, ← ENNReal.inv_mul_cancel ha0 hat, mul_assoc, h, mul_one]

/-- On a compact group, a finite-index closed subgroup `F` has Haar measure `([G : F] : ℝ≥0∞)⁻¹`. -/
theorem haarProbMeasure_closedSubgroup_of_finiteIndex (F : ClosedSubgroup G)
    [(F : Subgroup G).FiniteIndex] :
    Measure.haarProbMeasure G (F : Set G) = ((F : Subgroup G).index : ℝ≥0∞)⁻¹ := by
  have hmul := Subgroup.index_mul_measure (F : Subgroup G) F.isClosed'.measurableSet
    (Measure.haarProbMeasure G)
  rw [measure_univ] at hmul
  exact eq_of_mul_eq_one_helper (Nat.cast_ne_zero.mpr Subgroup.index_ne_zero_of_finite)
    (ENNReal.natCast_ne_top _) hmul

/-- Finite-index `F : ClosedSubgroup G` has density `[G : F] • 1_F` wrt `haarProbMeasure G`. -/
theorem subgroupHaarProbMeasure_eq_withDensity_of_finiteIndex (F : ClosedSubgroup G)
    [(F : Subgroup G).FiniteIndex] :
    subgroupHaarProbMeasure F = (Measure.haarProbMeasure G).withDensity
      ((F : Set G).indicator fun _ ↦ ((F : Subgroup G).index : ℝ≥0∞)) := by
  let U := Measure.haarProbMeasure G; let n : ℕ := (F : Subgroup G).index
  have hF_meas : MeasurableSet (F : Set G) := F.isClosed'.measurableSet
  have hemb : MeasurableEmbedding (Subtype.val : F → G) := MeasurableEmbedding.subtype_coe hF_meas
  have hUF_mul : (n : ℝ≥0∞) * U (F : Set G) = 1 := by
    have hmul := Subgroup.index_mul_measure (F : Subgroup G) hF_meas U; rwa [measure_univ] at hmul
  have : (U.comap (Subtype.val : F → G)).IsMulLeftInvariant :=
    Measure.IsMulLeftInvariant.comap U (f := (F : Subgroup G).subtype) hemb
  let ν : Measure F := (n : ℝ≥0∞) • U.comap (Subtype.val : F → G)
  have : IsProbabilityMeasure ν := ⟨by
    change (n : ℝ≥0∞) * (U.comap (Subtype.val : F → G)) Set.univ = 1
    rw [hemb.comap_apply, Set.image_univ, Subtype.range_coe]; exact hUF_mul⟩
  have hmap : subgroupHaarProbMeasure F = (n : ℝ≥0∞) • U.restrict (F : Set G) := by
    rw [subgroupHaarProbMeasure_def, ← Measure.eq_haarProbMeasure_of_isMulLeftInvariant ν]
    dsimp [ν]; rw [Measure.map_smul (n : ℝ≥0∞) continuous_subtype_val.aemeasurable,
      hemb.map_comap, Subtype.range_coe]
  rw [hmap]; ext s hs; rw [smul_apply, smul_eq_mul, Measure.restrict_apply hs,
    withDensity_apply _ hs, ← lintegral_indicator hs, Set.indicator_indicator,
    lintegral_indicator (hs.inter hF_meas), setLIntegral_const]

/-- **Closed subgroup formula (Eq. (3), finite index)**: `D(U_F ‖ U) = log([G : F])`. -/
theorem klDiv_subgroupHaarProbMeasure_of_finiteIndex (F : ClosedSubgroup G)
    [(F : Subgroup G).FiniteIndex] :
    klDiv (subgroupHaarProbMeasure F) (Measure.haarProbMeasure G) =
      ENNReal.ofReal (Real.log (F : Subgroup G).index) := by
  let U := Measure.haarProbMeasure G; let U_F := subgroupHaarProbMeasure F
  let n : ℕ := (F : Subgroup G).index
  let f : G → ℝ≥0∞ := (F : Set G).indicator fun _ ↦ (n : ℝ≥0∞)
  have hf_meas : Measurable f := measurable_const.indicator F.isClosed'.measurableSet
  have hUF_eq : U_F = U.withDensity f := subgroupHaarProbMeasure_eq_withDensity_of_finiteIndex F
  have hac : U_F ≪ U := hUF_eq ▸ withDensity_absolutelyContinuous U f
  have hllr_ae : llr U_F U =ᵐ[U_F] fun _ ↦ Real.log (n : ℝ) := by
    filter_upwards [hac.ae_le (hUF_eq ▸ Measure.rnDeriv_withDensity U hf_meas),
      mem_ae_iff.mpr (subgroupHaarProbMeasure_compl_coe F)] with x hx hFx
    rw [MeasureTheory.llr, hx]; simp [f, hFx]
  rw [klDiv_of_ac_of_integrable hac ((integrable_const _).congr hllr_ae.symm),
    integral_congr_ae hllr_ae, integral_const, probReal_univ, one_smul, probReal_univ]; simp [n]

/-- An infinite-index closed subgroup `F` of compact `G` has Haar measure `0`. -/
theorem haarProbMeasure_closedSubgroup_eq_zero_of_infiniteIndex (F : ClosedSubgroup G)
    (hinf : ¬ (F : Subgroup G).FiniteIndex) : Measure.haarProbMeasure G (F : Set G) = 0 := by
  by_contra hne0
  have hqinf : Infinite (G ⧸ (F : Subgroup G)) := not_finite_iff_infinite.mp fun _ ↦
    hinf ⟨by rw [Subgroup.index_eq_card]; exact Nat.card_pos.ne'⟩
  let e : ℕ ↪ G ⧸ (F : Subgroup G) := Infinite.natEmbedding _
  let r : ℕ → G := fun n ↦ Quotient.out (e n); let A : ℕ → Set G := fun n ↦ (r n) • (F : Set G)
  have hAdisj : Pairwise fun m n ↦ Disjoint (A m) (A n) := fun m n hmn ↦ by
    dsimp only; rw [Set.disjoint_left]; rintro x ⟨a, haF, rfl⟩ ⟨b, hbF, hxb⟩
    have hxb' : r n * b = r m * a := hxb
    have hcos : (r m : G ⧸ (F : Subgroup G)) = r n := (QuotientGroup.eq).mpr (by
      have heq : (r n)⁻¹ * r m = b * a⁻¹ :=
        eq_mul_inv_of_mul_eq (by rw [mul_assoc, ← hxb', inv_mul_cancel_left])
      rw [heq]; exact F.mul_mem hbF (F.inv_mem haF)) |>.symm
    exact hmn (e.injective (by simpa [r] using hcos))
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hne0 ENNReal.one_ne_top
  have hle : (N : ℝ≥0∞) * Measure.haarProbMeasure G (F : Set G) ≤ 1 := calc
    (N : ℝ≥0∞) * Measure.haarProbMeasure G (F : Set G)
        = ∑ i ∈ Finset.range N, Measure.haarProbMeasure G (A i) := by simp [A, measure_smul]
      _ = Measure.haarProbMeasure G (⋃ i ∈ Finset.range N, A i) :=
          (measure_biUnion_finset (Set.PairwiseDisjoint.subset (hAdisj.set_pairwise _)
            (Set.subset_univ _)) fun i _ ↦ F.isClosed'.measurableSet.const_smul (r i)).symm
      _ ≤ 1 := (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  exact (lt_of_lt_of_le hN hle).false

/-- **Closed subgroup formula (Eq. (3), infinite index)**: `D(U_F ‖ U) = ∞`. -/
theorem klDiv_subgroupHaarProbMeasure_of_infiniteIndex (F : ClosedSubgroup G)
    (hinf : ¬ (F : Subgroup G).FiniteIndex) :
    klDiv (subgroupHaarProbMeasure F) (Measure.haarProbMeasure G) = ⊤ :=
  klDiv_of_not_ac fun hac ↦ one_ne_zero <| by
    rw [← subgroupHaarProbMeasure_coe F]
    exact hac (haarProbMeasure_closedSubgroup_eq_zero_of_infiniteIndex F hinf)

/-- `D(U_F ‖ U) < ∞` if and only if `[G : F]` is finite (`compgr6.tex:432-434`). -/
theorem klDiv_subgroupHaarProbMeasure_ne_top_iff (F : ClosedSubgroup G) :
    klDiv (subgroupHaarProbMeasure F) (Measure.haarProbMeasure G) ≠ ⊤ ↔
      (F : Subgroup G).FiniteIndex :=
  ⟨fun hne ↦ by_contra fun hinf ↦ hne (klDiv_subgroupHaarProbMeasure_of_infiniteIndex F hinf),
    fun _ ↦ by rw [klDiv_subgroupHaarProbMeasure_of_finiteIndex F]; exact ENNReal.ofReal_ne_top⟩

/-- `D(U_F ‖ U) < ∞` if and only if `(F : Subgroup G).index ≠ 0`. -/
theorem klDiv_subgroupHaarProbMeasure_ne_top_iff_index_ne_zero (F : ClosedSubgroup G) :
    klDiv (subgroupHaarProbMeasure F) (Measure.haarProbMeasure G) ≠ ⊤ ↔
      (F : Subgroup G).index ≠ 0 :=
  (klDiv_subgroupHaarProbMeasure_ne_top_iff F).trans
    ⟨fun _ ↦ Subgroup.index_ne_zero, Subgroup.FiniteIndex.mk⟩

end ClosedSubgroupIndex

/-! ### 4. Example: The Die Rotation Group (`compgr6.tex:107-114`) -/

section DieRotationExample

/-- Identification `Fin 3 × Bool ≃ Fin 6` (`false` = `+eᵢ`, `true` = `-eᵢ`). -/
def faceEquiv : Fin 3 × Bool ≃ Fin 6 where
  toFun p := if p.2 then ⟨p.1.1 + 3, by omega⟩ else ⟨p.1.1, by omega⟩
  invFun k := if hk : k.1 < 3 then (⟨k.1, hk⟩, false) else (⟨k.1 - 3, by omega⟩, true)
  left_inv p := by rcases p with ⟨⟨i, hi⟩, b⟩; cases b <;> simp [hi]
  right_inv k := by
    by_cases hk : k.1 < 3
    · simp [hk]
    · simp only [hk, ↓reduceDIte, ↓reduceIte, Fin.ext_iff]; omega

/-- Definitional unfolding of `faceEquiv`. -/
theorem faceEquiv_def (p : Fin 3 × Bool) :
    faceEquiv p = if p.2 then ⟨p.1.1 + 3, by omega⟩ else ⟨p.1.1, by omega⟩ := by rfl

/-- Evaluation of `faceEquiv` on `(i, false)` and `(i, true)`. -/
theorem faceEquiv_apply (i : Fin 3) (b : Bool) :
    faceEquiv (i, b) = if b then ⟨i.1 + 3, by omega⟩ else ⟨i.1, by omega⟩ := by rfl

/-- Unit normal vector in `ℝ³` corresponding to die face `k : Fin 6`. -/
def faceVec (k : Fin 6) : Fin 3 → ℝ :=
  let p := faceEquiv.symm k; fun j ↦ if j = p.1 then (if p.2 then -1 else 1) else 0

/-- Definitional unfolding of `faceVec`. -/
theorem faceVec_def (k : Fin 6) :
    faceVec k = let p := faceEquiv.symm k
      fun j ↦ if j = p.1 then (if p.2 then -1 else 1) else 0 := by rfl

@[simp]
theorem faceVec_faceEquiv (i : Fin 3) (b : Bool) (j : Fin 3) :
    faceVec (faceEquiv (i, b)) j = if j = i then (if b then -1 else 1) else 0 := by
  rw [faceVec, faceEquiv.symm_apply_apply]

/-- Negating the face sign negates `faceVec`. -/
theorem faceVec_neg_bool (i : Fin 3) (b : Bool) :
    faceVec (faceEquiv (i, !b)) = -faceVec (faceEquiv (i, b)) := by
  ext j; cases b <;> by_cases hj : j = i <;> simp [hj]

/-- `faceVec` embeds the 6 die faces injectively into `ℝ³`. -/
theorem faceVec_injective : Function.Injective faceVec := by
  rintro k₁ k₂ h; obtain ⟨⟨i₁, b₁⟩, rfl⟩ := faceEquiv.surjective k₁
  obtain ⟨⟨i₂, b₂⟩, rfl⟩ := faceEquiv.surjective k₂
  have hi := congrFun h i₁; simp only [faceVec_faceEquiv, ↓reduceIte] at hi
  by_cases heq : i₁ = i₂
  · subst heq; cases b₁ <;> cases b₂ <;> first | rfl | norm_num at hi
  · cases b₁ <;> simp [heq] at hi

/-- The die rotation group (`compgr6.tex:107-114`): permutations of `Fin 6` realized by `SO(3)`. -/
def dieRotGroup : Subgroup (Equiv.Perm (Fin 6)) where
  carrier := {π | ∃ g : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    ∀ k : Fin 6, faceVec (π k) = (g : Matrix (Fin 3) (Fin 3) ℝ).mulVec (faceVec k)}
  one_mem' := ⟨1, fun k ↦ by simp⟩
  mul_mem' := by rintro π₁ π₂ ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩; exact ⟨g₁ * g₂, fun k ↦ by
    rw [Equiv.Perm.mul_apply, hg₁ (π₂ k), hg₂ k, Submonoid.coe_mul, Matrix.mulVec_mulVec]⟩
  inv_mem' := by
    rintro π ⟨g, hg⟩; refine ⟨g⁻¹, fun k ↦ ?_⟩
    have h1 := hg (π⁻¹ k); have hinv : π (π⁻¹ k) = k := π.apply_symm_apply k
    rw [hinv] at h1
    have h2 := congrArg ((g⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ).mulVec h1
    rw [Matrix.mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one,
      Matrix.one_mulVec] at h2; exact h2.symm

@[simp]
theorem mem_dieRotGroup_iff (π : Equiv.Perm (Fin 6)) :
    π ∈ dieRotGroup ↔ ∃ g : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ k : Fin 6, faceVec (π k) = (g : Matrix (Fin 3) (Fin 3) ℝ).mulVec (faceVec k) := by rfl

/-- The `3 × 3` matrix determined by the image of the three positive faces under `π`. -/
def dieRotMatrix (π : Equiv.Perm (Fin 6)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ faceVec (π (faceEquiv (j, false))) i

/-- Definitional unfolding of `dieRotMatrix`. -/
theorem dieRotMatrix_def (π : Equiv.Perm (Fin 6)) :
    dieRotMatrix π = Matrix.of fun i j ↦ faceVec (π (faceEquiv (j, false))) i := by rfl

@[simp]
theorem dieRotMatrix_apply (π : Equiv.Perm (Fin 6)) (i j : Fin 3) :
    dieRotMatrix π i j = faceVec (π (faceEquiv (j, false))) i := by rfl

private lemma mulVec_faceVec_false (A : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    A.mulVec (faceVec (faceEquiv (j, false))) i = A i j := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · simp
  · intro m _ hm; simp [hm]

private lemma dieRotMatrix_eq_of_spec {π : Equiv.Perm (Fin 6)}
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : ∀ k : Fin 6, faceVec (π k) = A.mulVec (faceVec k)) :
    dieRotMatrix π = A := by
  ext i j; rw [dieRotMatrix_apply, hA (faceEquiv (j, false)), mulVec_faceVec_false]

/-- Injective group homomorphism `dieRotToSO3 : dieRotGroup →* SO(3)`. -/
def dieRotToSO3 : dieRotGroup →* Matrix.specialOrthogonalGroup (Fin 3) ℝ where
  toFun π :=
    ⟨dieRotMatrix π.1, by obtain ⟨g, hg⟩ := π.2; rw [dieRotMatrix_eq_of_spec hg]; exact g.2⟩
  map_one' := by
    ext i j
    change dieRotMatrix (1 : Equiv.Perm (Fin 6)) i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j
    rw [dieRotMatrix_eq_of_spec (A := 1) fun k ↦ by simp]
  map_mul' π₁ π₂ := by
    obtain ⟨g₁, hg₁⟩ := π₁.2; obtain ⟨g₂, hg₂⟩ := π₂.2; ext i j
    have h12 : ∀ k : Fin 6, faceVec ((π₁.1 * π₂.1) k) =
        ((g₁ : Matrix (Fin 3) (Fin 3) ℝ) * (g₂ : Matrix (Fin 3) (Fin 3) ℝ)).mulVec
          (faceVec k) := fun k ↦ by
      rw [Equiv.Perm.mul_apply, hg₁ (π₂.1 k), hg₂ k, Matrix.mulVec_mulVec]
    change dieRotMatrix (π₁.1 * π₂.1) i j = (dieRotMatrix π₁.1 * dieRotMatrix π₂.1) i j
    rw [dieRotMatrix_eq_of_spec h12, dieRotMatrix_eq_of_spec hg₁, dieRotMatrix_eq_of_spec hg₂]

@[simp]
theorem coe_dieRotToSO3 (π : dieRotGroup) :
    ((dieRotToSO3 π : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      dieRotMatrix π.1 := by rfl

/-- `dieRotToSO3` is injective: distinct die rotations induce distinct elements of `SO(3)`. -/
theorem dieRotToSO3_injective : Function.Injective dieRotToSO3 := by
  intro π₁ π₂ h; obtain ⟨g₁, hg₁⟩ := π₁.2; obtain ⟨g₂, hg₂⟩ := π₂.2
  have hm : (g₁ : Matrix (Fin 3) (Fin 3) ℝ) = (g₂ : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [← dieRotMatrix_eq_of_spec hg₁, ← dieRotMatrix_eq_of_spec hg₂]; exact congrArg Subtype.val h
  exact Subtype.ext (Equiv.Perm.ext fun k ↦ faceVec_injective (by rw [hg₁ k, hg₂ k, hm]))

private def boolSign (b : Bool) : ℝ := if b then -1 else 1
private lemma boolSign_injective : Function.Injective boolSign := by
  intro a b h; cases a <;> cases b <;> first | rfl | norm_num [boolSign] at h
private def dieThirdSign (σ : Equiv.Perm (Fin 3)) (b₀ b₁ : Bool) : Bool :=
  xor (xor b₀ b₁) (decide (Equiv.Perm.sign σ = -1))
private def dieSignTuple (σ : Equiv.Perm (Fin 3)) (b₀ b₁ : Bool) : Fin 3 → Bool :=
  ![b₀, b₁, dieThirdSign σ b₀ b₁]

private lemma dieSignTuple_prod (σ : Equiv.Perm (Fin 3)) (b₀ b₁ : Bool) :
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j : Fin 3, boolSign (dieSignTuple σ b₀ b₁ j) = 1 := by
  rw [Fin.prod_univ_three]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
    cases b₀ <;> cases b₁ <;> norm_num [dieSignTuple, dieThirdSign, boolSign, h]

private def signedPermMatrix (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = σ j then boolSign (s j) else 0

private lemma signedPermMatrix_submatrix (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    signedPermMatrix σ s = (Matrix.diagonal fun j ↦ boolSign (s j)).submatrix σ.symm id := by
  ext i j; by_cases h : i = σ j <;> [ (subst h; simp [signedPermMatrix]);
    simp [signedPermMatrix, h, Equiv.symm_apply_eq] ]

private def signedPermFin6 (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) : Equiv.Perm (Fin 6) where
  toFun k := let p := faceEquiv.symm k; faceEquiv (σ p.1, xor p.2 (s p.1))
  invFun k := let p := faceEquiv.symm k; faceEquiv (σ⁻¹ p.1, xor p.2 (s (σ⁻¹ p.1)))
  left_inv k := by obtain ⟨⟨i, b⟩, rfl⟩ := faceEquiv.surjective k; simp
  right_inv k := by obtain ⟨⟨i, b⟩, rfl⟩ := faceEquiv.surjective k; simp

private lemma signedPermFin6_apply (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (i : Fin 3)
    (b : Bool) : signedPermFin6 σ s (faceEquiv (i, b)) = faceEquiv (σ i, xor b (s i)) := by
  dsimp [signedPermFin6]; rw [faceEquiv.symm_apply_apply]

private lemma signedPermMatrix_mem_so3 (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (hs : ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j : Fin 3, boolSign (s j) = 1) :
    signedPermMatrix σ s ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  refine ⟨?_, by rwa [signedPermMatrix_submatrix, Matrix.det_permute, Matrix.det_diagonal,
    Equiv.Perm.sign_symm]⟩
  ext j₁ j₂; rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply, signedPermMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single_of_mem (σ j₁) (Finset.mem_univ _)]
  · by_cases hj : j₁ = j₂
    · subst hj; cases s j₁ <;> simp [boolSign]
    · simp [hj, σ.injective.ne hj]
  · intro i _ hi; simp [hi]

private lemma faceVec_signedPermFin6 (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (k : Fin 6) :
    faceVec (signedPermFin6 σ s k) = (signedPermMatrix σ s).mulVec (faceVec k) := by
  obtain ⟨⟨j, b⟩, rfl⟩ := faceEquiv.surjective k; ext i
  rw [Matrix.mulVec, dotProduct, signedPermFin6_apply,
    Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · simp only [signedPermMatrix, Matrix.of_apply, faceVec_faceEquiv, ↓reduceIte]
    by_cases hi : i = σ j
    · subst hi; cases b <;> cases s j <;> simp [boolSign]
    · simp [hi]
  · intro m _ hm; simp [hm]

private def dieRotAxis (π : Equiv.Perm (Fin 6)) (j : Fin 3) : Fin 3 :=
  (faceEquiv.symm (π (faceEquiv (j, false)))).1
private def dieRotSign (π : Equiv.Perm (Fin 6)) (j : Fin 3) : Bool :=
  (faceEquiv.symm (π (faceEquiv (j, false)))).2

private lemma dieRotAxis_injective (π : dieRotGroup) : Function.Injective (dieRotAxis π.1) := by
  obtain ⟨g, hg⟩ := π.2; intro j₁ j₂ hσ; by_contra hj
  have hdot0 : ((g : Matrix (Fin 3) (Fin 3) ℝ).transpose *
      (g : Matrix (Fin 3) (Fin 3) ℝ)) j₁ j₂ = 0 := by
    rw [(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp g.2.1, Matrix.one_apply_ne hj]
  have hcol : ∀ j i : Fin 3, (g : Matrix (Fin 3) (Fin 3) ℝ) i j =
      faceVec (faceEquiv (dieRotAxis π.1 j, dieRotSign π.1 j)) i := fun j i ↦ by
    rw [← mulVec_faceVec_false (g : Matrix (Fin 3) (Fin 3) ℝ) i j, ← hg (faceEquiv (j, false))]
    exact congrFun (congrArg faceVec (faceEquiv.apply_symm_apply _).symm) i
  rw [Matrix.mul_apply] at hdot0
  simp_rw [Matrix.transpose_apply, hcol, faceVec_faceEquiv, hσ] at hdot0
  rw [Finset.sum_eq_single_of_mem (dieRotAxis π.1 j₂) (Finset.mem_univ _)] at hdot0
  · cases h1 : dieRotSign π.1 j₁ <;> cases h2 : dieRotSign π.1 j₂ <;> simp [h1, h2] at hdot0
  · intro i _ hi; simp [hi]

private def mkSignedDieRot (σ : Equiv.Perm (Fin 3)) (b₀ b₁ : Bool) : dieRotGroup :=
  ⟨signedPermFin6 σ (dieSignTuple σ b₀ b₁), ⟨⟨signedPermMatrix σ (dieSignTuple σ b₀ b₁),
    signedPermMatrix_mem_so3 σ _ (dieSignTuple_prod σ b₀ b₁)⟩,
    faceVec_signedPermFin6 σ (dieSignTuple σ b₀ b₁)⟩⟩

/-- Bijection `dieRotGroup ≃ Perm (Fin 3) × Bool × Bool` (`24` cube rotations). -/
noncomputable def dieRotEquiv : dieRotGroup ≃ Equiv.Perm (Fin 3) × Bool × Bool where
  toFun π := (Equiv.ofBijective (dieRotAxis π.1)
      (Finite.injective_iff_bijective.mp (dieRotAxis_injective π)),
    dieRotSign π.1 0, dieRotSign π.1 1)
  invFun q := mkSignedDieRot q.1 q.2.1 q.2.2
  left_inv π := by
    let σ := Equiv.ofBijective (dieRotAxis π.1)
      (Finite.injective_iff_bijective.mp (dieRotAxis_injective π))
    let s := dieRotSign π.1; obtain ⟨g, hg⟩ := π.2
    have hm_eq : (g : Matrix (Fin 3) (Fin 3) ℝ) = signedPermMatrix σ s := by
      have hp : ∀ j : Fin 3, π.1 (faceEquiv (j, false)) = faceEquiv (σ j, s j) := fun j ↦
        (faceEquiv.apply_symm_apply _).symm
      ext i j; rw [← mulVec_faceVec_false (g : Matrix (Fin 3) (Fin 3) ℝ) i j,
        ← hg (faceEquiv (j, false)), hp j, faceVec_faceEquiv]
      simp [signedPermMatrix, boolSign, σ, s]
    have hdet : ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j : Fin 3, boolSign (s j) = 1 := by
      have hdet_g : (g : Matrix (Fin 3) (Fin 3) ℝ).det = 1 := g.2.2
      rwa [hm_eq, signedPermMatrix_submatrix, Matrix.det_permute, Matrix.det_diagonal,
        Equiv.Perm.sign_symm] at hdet_g
    have hdet' := dieSignTuple_prod σ (s 0) (s 1); rw [Fin.prod_univ_three] at hdet hdet'
    have hne : ((Equiv.Perm.sign σ : ℤ) : ℝ) * (boolSign (s 0) * boolSign (s 1)) ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr (Units.ne_zero _))
        (mul_ne_zero (by cases s 0 <;> norm_num [boolSign])
          (by cases s 1 <;> norm_num [boolSign]))
    have hs2 : s 2 = dieThirdSign σ (s 0) (s 1) := boolSign_injective <| mul_left_cancel₀ hne <| by
      rw [mul_assoc, hdet, ← hdet']; simp [dieSignTuple]; ring
    have hs_eq : s = dieSignTuple σ (s 0) (s 1) := by
      ext j; fin_cases j <;> simp [dieSignTuple, hs2]
    apply dieRotToSO3_injective; ext i j
    change dieRotMatrix (signedPermFin6 σ (dieSignTuple σ (s 0) (s 1))) i j = dieRotMatrix π.1 i j
    rw [dieRotMatrix_eq_of_spec (faceVec_signedPermFin6 σ _), dieRotMatrix_eq_of_spec hg, hm_eq]
    exact congrArg (fun t ↦ signedPermMatrix σ t i j) hs_eq.symm
  right_inv q := by
    rcases q with ⟨σ, b₀, b₁⟩
    have hmatch : ∀ j : Fin 3,
        faceEquiv.symm ((mkSignedDieRot σ b₀ b₁).1 (faceEquiv (j, false))) =
          (σ j, dieSignTuple σ b₀ b₁ j) := fun j ↦ by
      change faceEquiv.symm (signedPermFin6 σ (dieSignTuple σ b₀ b₁)
        (faceEquiv (j, false))) = _
      rw [signedPermFin6_apply, faceEquiv.symm_apply_apply]; simp
    refine Prod.ext (Equiv.Perm.ext fun j ↦ congrArg Prod.fst (hmatch j)) (Prod.ext ?_ ?_)
    · dsimp only; unfold dieRotSign; rw [hmatch 0]; rfl
    · dsimp only; unfold dieRotSign; rw [hmatch 1]; rfl

/-- `Fintype` instance for `dieRotGroup`. -/
noncomputable instance instFintypeDieRotGroup : Fintype dieRotGroup :=
  Fintype.ofEquiv _ dieRotEquiv.symm

/-- The die rotation group has cardinality `24`. -/
theorem card_dieRotGroup : Fintype.card dieRotGroup = 24 := by
  rw [Fintype.card_congr dieRotEquiv, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_perm, Fintype.card_fin, Fintype.card_bool]; norm_num

/-- `24 = |dieRotGroup| < |Perm (Fin 6)| = 720` (`compgr6.tex:109`). -/
theorem card_dieRotGroup_lt_perm_fin6 :
    Fintype.card dieRotGroup < Fintype.card (Equiv.Perm (Fin 6)) := by
  rw [card_dieRotGroup, Fintype.card_perm, Fintype.card_fin]; norm_num

/-- Explicit witness that not all permutations can be realized as rotations (`compgr6.tex:109`). -/
theorem exists_perm_not_mem_dieRotGroup : ∃ π : Equiv.Perm (Fin 6), π ∉ dieRotGroup := by
  refine ⟨Equiv.swap 0 1, fun ⟨g, hg⟩ ↦ ?_⟩
  have h0 := hg (faceEquiv (0, false)); have h3 := hg (faceEquiv (0, true))
  have hneg : faceVec (faceEquiv (0, true)) = -faceVec (faceEquiv (0, false)) :=
    faceVec_neg_bool 0 false
  rw [hneg, Matrix.mulVec_neg, ← h0] at h3; have hval := congrFun h3 1
  change faceVec ((Equiv.swap (0 : Fin 6) 1) 3) 1 =
    -faceVec ((Equiv.swap (0 : Fin 6) 1) 0) 1 at hval
  rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), Equiv.swap_apply_left] at hval
  change faceVec (faceEquiv (0, true)) 1 = -faceVec (faceEquiv (1, false)) 1 at hval
  simp only [faceVec_faceEquiv] at hval; norm_num at hval

/-- `SO(3)` rotation (`π/4` in `(0, 1)`-plane) inducing no face permutation (`compgr6.tex:109`). -/
theorem exists_so3_not_perm_faceVec :
    ∃ g : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ¬ ∃ π : Equiv.Perm (Fin 6), ∀ k : Fin 6,
        faceVec (π k) = (g : Matrix (Fin 3) (Fin 3) ℝ).mulVec (faceVec k) := by
  let g := Matrix.SpecialOrthogonalGroup.stabilizerEmb (by omega : 2 ≤ 3)
    (Matrix.SpecialOrthogonalGroup.so2Rotation (Real.pi / 4))
  refine ⟨g, fun ⟨π, hπ⟩ ↦ ?_⟩
  have h0 := congrFun (hπ (faceEquiv (0, false))) 0
  rw [mulVec_faceVec_false, show (g : Matrix (Fin 3) (Fin 3) ℝ) 0 0 = Real.cos (Real.pi / 4) by
    simpa [g] using Matrix.SpecialOrthogonalGroup.stabilizerEmb_castLE (by omega : 2 ≤ 3)
      (Matrix.SpecialOrthogonalGroup.so2Rotation (Real.pi / 4)) 0 0, Real.cos_pi_div_four] at h0
  obtain ⟨⟨i, b⟩, hpi⟩ := faceEquiv.surjective (π (faceEquiv (0, false)))
  rw [← hpi, faceVec_faceEquiv] at h0; have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  by_cases hi : (0 : Fin 3) = i
  · cases b <;> simp [hi] at h0 <;> nlinarith
  · simp [hi] at h0; nlinarith

/-- `dieRotGroup` acts transitively on the 6 die faces `Fin 6`. -/
theorem dieRotGroup_transitive (k₁ k₂ : Fin 6) : ∃ π ∈ dieRotGroup, π k₁ = k₂ := by
  obtain ⟨⟨i₁, b₁⟩, rfl⟩ := faceEquiv.surjective k₁
  obtain ⟨⟨i₂, b₂⟩, rfl⟩ := faceEquiv.surjective k₂
  let σ : Equiv.Perm (Fin 3) := Equiv.swap i₁ i₂
  fin_cases i₁
  · refine ⟨_, (mkSignedDieRot σ (xor b₁ b₂) false).2, ?_⟩
    simp [mkSignedDieRot, signedPermFin6_apply, dieSignTuple, σ]
  · refine ⟨_, (mkSignedDieRot σ false (xor b₁ b₂)).2, ?_⟩
    simp [mkSignedDieRot, signedPermFin6_apply, dieSignTuple, σ]
  · let b₀ : Bool := xor (xor b₁ b₂) (decide (Equiv.Perm.sign σ = -1))
    refine ⟨_, (mkSignedDieRot σ b₀ false).2, ?_⟩
    change signedPermFin6 σ (dieSignTuple σ b₀ false) (faceEquiv (2, b₁)) = _
    rw [signedPermFin6_apply, show dieSignTuple σ b₀ false 2 = dieThirdSign σ b₀ false from rfl,
      show σ 2 = i₂ from Equiv.swap_apply_left (2 : Fin 3) i₂]
    congr 1; ext <;> cases b₁ <;> cases b₂ <;>
      cases decide (Equiv.Perm.sign σ = -1) <;> simp [dieThirdSign, b₀]

/-- The uniform probability measure `(6 : ℝ≥0∞)⁻¹ • Measure.count` on the 6 die faces. -/
noncomputable def uniformFin6Measure : Measure (Fin 6) := (6 : ℝ≥0∞)⁻¹ • Measure.count

/-- Definitional unfolding of `uniformFin6Measure`. -/
theorem uniformFin6Measure_def : uniformFin6Measure = (6 : ℝ≥0∞)⁻¹ • Measure.count := by rfl

@[simp]
theorem uniformFin6Measure_singleton (k : Fin 6) : uniformFin6Measure {k} = (6 : ℝ≥0∞)⁻¹ := by
  rw [uniformFin6Measure_def, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one]

/-- `uniformFin6Measure` is a probability measure on `Fin 6`. -/
instance instIsProbabilityMeasureUniformFin6Measure : IsProbabilityMeasure uniformFin6Measure where
  measure_univ := by rw [← Finset.coe_univ, ← sum_measure_singleton]; simp [ENNReal.mul_inv_cancel]

/-- `uniformFin6Measure` is invariant under every permutation in `Equiv.Perm (Fin 6)`. -/
theorem uniformFin6Measure_map_dieRot (π : Equiv.Perm (Fin 6)) :
    uniformFin6Measure.map π = uniformFin6Measure := by
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [Measure.map_apply (measurable_of_finite π) (MeasurableSet.singleton k),
    show π ⁻¹' ({k} : Set (Fin 6)) = {π⁻¹ k} by ext a; simp [Equiv.eq_symm_apply],
    uniformFin6Measure_singleton, uniformFin6Measure_singleton]

/-- **Die rotation uniqueness (`compgr6.tex:111-113`)**: unique `dieRotGroup`-invariant law. -/
theorem eq_uniformFin6Measure_of_dieRotInvariant (P : Measure (Fin 6)) [IsProbabilityMeasure P]
    (hinv : ∀ π ∈ dieRotGroup, P.map π = P) : P = uniformFin6Measure := by
  have hsing : ∀ k : Fin 6, P {k} = P {0} := fun k ↦ by
    obtain ⟨π, hπ, hπ0⟩ := dieRotGroup_transitive k 0
    have hpre : (π ⁻¹' ({0} : Set (Fin 6))) = {k} := by
      ext a; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun ha ↦ π.injective (ha.trans hπ0.symm), fun ha ↦ ha ▸ hπ0⟩
    rw [← hpre, ← Measure.map_apply (measurable_of_finite π) (MeasurableSet.singleton 0), hinv π hπ]
  have huniv : (6 : ℝ≥0∞) * P {0} = 1 := calc
    (6 : ℝ≥0∞) * P {0} = ∑ k ∈ (Finset.univ : Finset (Fin 6)), P {k} := by simp [hsing]
    _ = 1 := by rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
  exact Measure.ext_of_singleton fun k ↦ by
    rw [hsing k, eq_of_mul_eq_one_helper (by norm_num) (by norm_num) huniv,
      uniformFin6Measure_singleton]

end DieRotationExample

/-! ### 5. Example: `SO(2) ≃ₜ* ℝ / 2πℤ` (`compgr6.tex:116-120`) -/

section SO2EquivAddCircle

private lemma so2Rotation_coe_eq_of_addCircle {γ₁ γ₂ : ℝ}
    (h : (γ₁ : AddCircle (2 * Real.pi)) = (γ₂ : AddCircle (2 * Real.pi))) :
    Matrix.SpecialOrthogonalGroup.so2Rotation γ₁ =
      Matrix.SpecialOrthogonalGroup.so2Rotation γ₂ := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at h; obtain ⟨k, hk⟩ := h
  have hk' : γ₂ = γ₁ + (k : ℝ) * (2 * Real.pi) := by
    linarith [show -γ₁ + γ₂ = (k : ℝ) * (2 * Real.pi) from by simpa [zsmul_eq_mul] using hk.symm]
  rw [hk', (Matrix.SpecialOrthogonalGroup.so2Rotation_periodic.int_mul k) γ₁]

private lemma so2Rotation_eq_one_iff (γ : ℝ) :
    Matrix.SpecialOrthogonalGroup.so2Rotation γ = 1 ↔ (γ : AddCircle (2 * Real.pi)) = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff γ).mp
      (by simpa using congrFun (congrFun (congrArg Subtype.val h) 0) 0)
    rw [AddCircle.coe_eq_zero_iff]; exact ⟨n, by simpa [zsmul_eq_mul] using hn⟩
  · rw [so2Rotation_coe_eq_of_addCircle (h : (γ : AddCircle (2 * Real.pi)) = (0 : ℝ)),
      Matrix.SpecialOrthogonalGroup.so2Rotation_zero]

private noncomputable def so2AddCircleFun (x : AddCircle (2 * Real.pi)) :
    Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
  Matrix.SpecialOrthogonalGroup.so2Rotation_periodic.lift x

private lemma so2AddCircleFun_coe (γ : ℝ) :
    so2AddCircleFun (γ : AddCircle (2 * Real.pi)) = Matrix.SpecialOrthogonalGroup.so2Rotation γ :=
  Function.Periodic.lift_coe Matrix.SpecialOrthogonalGroup.so2Rotation_periodic γ

private lemma so2AddCircleFun_bijective : Function.Bijective so2AddCircleFun := by
  refine ⟨fun x y hxy ↦ ?_, fun h ↦ ?_⟩
  · induction x using QuotientAddGroup.induction_on with | _ a
    induction y using QuotientAddGroup.induction_on with | _ b
    change so2AddCircleFun (a : AddCircle (2 * Real.pi)) =
      so2AddCircleFun (b : AddCircle (2 * Real.pi)) at hxy
    rw [so2AddCircleFun_coe, so2AddCircleFun_coe] at hxy
    have h0 := (so2Rotation_eq_one_iff (a - b)).mp
      (by rw [Matrix.SpecialOrthogonalGroup.so2Rotation_sub, hxy, mul_inv_cancel])
    rwa [AddCircle.coe_sub, sub_eq_zero] at h0
  · obtain ⟨γ, rfl⟩ := Matrix.SpecialOrthogonalGroup.so2Rotation_surjective h
    exact ⟨γ, so2AddCircleFun_coe γ⟩

/-- Topological group isomorphism `Multiplicative (AddCircle (2 * Real.pi)) ≃ₜ* SO(2)`. -/
noncomputable def so2EquivAddCircle :
    Multiplicative (AddCircle (2 * Real.pi)) ≃ₜ* Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
  let : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let hMult : AddCircle (2 * Real.pi) ≃ₜ Multiplicative (AddCircle (2 * Real.pi)) :=
    ⟨⟨Multiplicative.ofAdd, Multiplicative.toAdd, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      continuous_ofAdd, continuous_toAdd⟩
  let _ : CompactSpace (Multiplicative (AddCircle (2 * Real.pi))) := hMult.compactSpace
  let hm : Multiplicative (AddCircle (2 * Real.pi)) →* Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
    { toFun x := so2AddCircleFun x.toAdd
      map_one' := by
        change so2AddCircleFun ((0 : ℝ) : AddCircle (2 * Real.pi)) = 1
        rw [so2AddCircleFun_coe, Matrix.SpecialOrthogonalGroup.so2Rotation_zero]
      map_mul' x y := by
        obtain ⟨a, ha⟩ := QuotientAddGroup.mk'_surjective _ x.toAdd
        obtain ⟨b, hb⟩ := QuotientAddGroup.mk'_surjective _ y.toAdd
        change so2AddCircleFun (x.toAdd + y.toAdd) =
          so2AddCircleFun x.toAdd * so2AddCircleFun y.toAdd
        rw [← ha, ← hb, QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply,
          ← AddCircle.coe_add, so2AddCircleFun_coe, so2AddCircleFun_coe,
          so2AddCircleFun_coe, Matrix.SpecialOrthogonalGroup.so2Rotation_add] }
  let eMul := MulEquiv.ofBijective hm ⟨fun _ _ h ↦ Multiplicative.toAdd.injective
    (so2AddCircleFun_bijective.1 h), so2AddCircleFun_bijective.2⟩
  let hcont : Continuous so2AddCircleFun :=
    Matrix.SpecialOrthogonalGroup.continuous_so2Rotation.quotient_lift fun a b hab ↦
      so2Rotation_coe_eq_of_addCircle (QuotientAddGroup.eq.mpr
        (by simpa [QuotientAddGroup.leftRel_apply] using hab))
  ContinuousMulEquiv.mk' (Continuous.homeoOfEquivCompactToT2 (f := eMul.toEquiv)
    (hcont.comp continuous_toAdd)) eMul.map_mul

/-- Definitional unfolding of `so2EquivAddCircle`. -/
theorem so2EquivAddCircle_def (x : Multiplicative (AddCircle (2 * Real.pi))) :
    so2EquivAddCircle x = Matrix.SpecialOrthogonalGroup.so2Rotation_periodic.lift x.toAdd := by rfl

@[simp]
theorem so2EquivAddCircle_apply (γ : ℝ) :
    so2EquivAddCircle (Multiplicative.ofAdd (γ : AddCircle (2 * Real.pi))) =
      Matrix.SpecialOrthogonalGroup.so2Rotation γ := so2AddCircleFun_coe γ

@[simp]
theorem so2EquivAddCircle_symm_so2Rotation (γ : ℝ) :
    so2EquivAddCircle.symm (Matrix.SpecialOrthogonalGroup.so2Rotation γ) =
      Multiplicative.ofAdd (γ : AddCircle (2 * Real.pi)) := by
  rw [← so2EquivAddCircle_apply γ, ContinuousMulEquiv.symm_apply_apply]

/-- `SO(2)` is commutative (`compgr6.tex:117`). -/
theorem so2_mul_comm (g₁ g₂ : Matrix.specialOrthogonalGroup (Fin 2) ℝ) : g₁ * g₂ = g₂ * g₁ := by
  obtain ⟨γ₁, rfl⟩ := Matrix.SpecialOrthogonalGroup.so2Rotation_surjective g₁
  obtain ⟨γ₂, rfl⟩ := Matrix.SpecialOrthogonalGroup.so2Rotation_surjective g₂
  simp_rw [← Matrix.SpecialOrthogonalGroup.so2Rotation_add, add_comm]

/-- `SO(2)` is compact (`compgr6.tex:119`). -/
theorem compactSpace_so2 : CompactSpace (Matrix.specialOrthogonalGroup (Fin 2) ℝ) := inferInstance

/-- `SO(2)` is infinite (`compgr6.tex:119`). -/
theorem infinite_so2 : Infinite (Matrix.specialOrthogonalGroup (Fin 2) ℝ) := by
  refine Infinite.of_injective (fun n : ℕ ↦
      Matrix.SpecialOrthogonalGroup.so2Rotation (Real.pi / (n + 2 : ℝ))) fun m n h ↦ ?_
  have hcos : Real.cos (Real.pi / (m + 2 : ℝ)) = Real.cos (Real.pi / (n + 2 : ℝ)) := by
    simpa using congrFun (congrFun (congrArg Subtype.val h) 0) 0
  have heq : Real.pi / (m + 2 : ℝ) = Real.pi / (n + 2 : ℝ) := Real.strictAntiOn_cos.injOn
    ⟨by positivity, div_le_self Real.pi_pos.le (by linarith)⟩
    ⟨by positivity, div_le_self Real.pi_pos.le (by linarith)⟩ hcos
  rw [div_eq_div_iff (by positivity) (by positivity)] at heq
  exact Nat.cast_injective (by linarith [mul_left_cancel₀ Real.pi_pos.ne' heq] : (m : ℝ) = n)

/-- `SO(3)` is infinite (`compgr6.tex:109`). -/
theorem infinite_so3 : Infinite (Matrix.specialOrthogonalGroup (Fin 3) ℝ) :=
  let _ := infinite_so2
  Infinite.of_injective _ (Matrix.SpecialOrthogonalGroup.stabilizerEmb_injective (by omega : 2 ≤ 3))

/-- Canonical `Measure.haarProbMeasure` on `SO(2)` equals `so2` Haar probability measure. -/
theorem haarProbMeasure_so2_eq :
    Measure.haarProbMeasure (Matrix.specialOrthogonalGroup (Fin 2) ℝ) =
      Matrix.SpecialOrthogonalGroup.haarProbMeasure 2 :=
  (Matrix.SpecialOrthogonalGroup.eq_haarProbMeasure_of_isMulLeftInvariant 2
    (Measure.haarProbMeasure (Matrix.specialOrthogonalGroup (Fin 2) ℝ))).symm

end SO2EquivAddCircle

/-! ### 6. Example 8: Fourier Trigonometric Density (Eq. (2), `compgr6.tex:343-364`) -/

section FourierExample

/-- Fourier density `1 + ∑' n, a (n + 1) * cos ((n + 1) * (x + φ (n + 1)))` (`compgr6.tex:348`). -/
noncomputable def fourierDensity (a φ : ℕ → ℝ) (x : ℝ) : ℝ :=
  1 + ∑' n : ℕ, a (n + 1) * Real.cos ((n + 1 : ℝ) * (x + φ (n + 1)))

/-- Definitional unfolding of `fourierDensity`. -/
theorem fourierDensity_def (a φ : ℕ → ℝ) (x : ℝ) :
    fourierDensity a φ x =
      1 + ∑' n : ℕ, a (n + 1) * Real.cos ((n + 1 : ℝ) * (x + φ (n + 1))) := by rfl

/-- `fourierDensity a φ` is `2 * π`-periodic. -/
theorem fourierDensity_periodic (a φ : ℕ → ℝ) :
    Function.Periodic (fourierDensity a φ) (2 * Real.pi) := fun x ↦ by
  dsimp only [fourierDensity]; congr 1; refine tsum_congr fun n ↦ ?_
  rw [show (n + 1 : ℝ) * (x + 2 * Real.pi + φ (n + 1)) = (n + 1 : ℝ) * (x + φ (n + 1)) +
      ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring, (Real.cos_periodic.nat_mul _) _]

/-- Translating `fourierDensity a φ` by `y` shifts `φ n ↦ φ n - y` (`compgr6.tex:356-360`). -/
theorem fourierDensity_sub (a φ : ℕ → ℝ) (x y : ℝ) :
    fourierDensity a φ (x - y) = fourierDensity a (fun n ↦ φ n - y) x := by
  simp [fourierDensity, sub_add_eq_add_sub, add_sub_assoc]

private lemma abs_fourier_term_le (a φ : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    ‖a (n + 1) * Real.cos ((n + 1 : ℝ) * (x + φ (n + 1)))‖ ≤ |a (n + 1)| := by
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

private lemma summable_fourier_terms (a φ : ℕ → ℝ) (ha : Summable fun n : ℕ ↦ |a (n + 1)|)
    (x : ℝ) : Summable fun n : ℕ ↦ a (n + 1) * Real.cos ((n + 1 : ℝ) * (x + φ (n + 1))) :=
  ha.of_norm_bounded (abs_fourier_term_le a φ · x)

private lemma continuous_fourierSum (a φ : ℕ → ℝ) (ha : Summable fun n : ℕ ↦ |a (n + 1)|) :
    Continuous fun x : ℝ ↦ ∑' n : ℕ, a (n + 1) * Real.cos ((n + 1 : ℝ) * (x + φ (n + 1))) :=
  continuous_tsum (fun _ ↦ by fun_prop) ha (abs_fourier_term_le a φ)

/-- Uniform bound `|f(x) - 1| ≤ ∑' n, |a (n + 1)|`. -/
theorem abs_fourierDensity_sub_one_le (a φ : ℕ → ℝ)
    (ha : Summable fun n : ℕ ↦ |a (n + 1)|) (x : ℝ) :
    |fourierDensity a φ x - 1| ≤ ∑' n : ℕ, |a (n + 1)| := by
  rw [fourierDensity_def, add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm (summable_fourier_terms a φ ha x).norm).trans
    ((summable_fourier_terms a φ ha x).norm.tsum_le_tsum (abs_fourier_term_le a φ · x) ha)

/-- Sufficient condition `∑' n, |a (n + 1)| ≤ 1 → 0 ≤ fourierDensity a φ x` (`compgr6.tex:354`). -/
theorem fourierDensity_nonneg_of_tsum_abs_le_one (a φ : ℕ → ℝ)
    (ha : Summable fun n : ℕ ↦ |a (n + 1)|) (hsum : ∑' n : ℕ, |a (n + 1)| ≤ 1) (x : ℝ) :
    0 ≤ fourierDensity a φ x := by
  linarith [(abs_le.mp (abs_fourierDensity_sub_one_le a φ ha x)).1]

/-- Continuity of `fourierDensity a φ` when `∑ |a (n + 1)| < ∞`. -/
theorem continuous_fourierDensity (a φ : ℕ → ℝ) (ha : Summable fun n : ℕ ↦ |a (n + 1)|) :
    Continuous (fourierDensity a φ) :=
  continuous_const.add (continuous_fourierSum a φ ha)

private lemma intervalIntegral_cos_int_mul_add (k : ℤ) (hk : k ≠ 0) (c : ℝ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos ((k : ℝ) * x + c) = 0 := by
  have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t ↦ Real.sin ((k : ℝ) * t + c) / (k : ℝ))
        (Real.cos ((k : ℝ) * x + c)) x := fun x _ ↦ by
    have hlin : HasDerivAt (fun t ↦ (k : ℝ) * t + c) (k : ℝ) x := by
      simpa using ((hasDerivAt_id x).const_mul (k : ℝ)).add_const c
    simpa only [Function.comp_def, show Real.cos ((k : ℝ) * x + c) * (k : ℝ) / (k : ℝ) =
      Real.cos ((k : ℝ) * x + c) by field_simp [hk']] using
      ((Real.hasDerivAt_sin ((k : ℝ) * x + c)).comp x hlin).div_const (k : ℝ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun x : ℝ ↦ Real.cos ((k : ℝ) * x + c)).intervalIntegrable _ _)]
  simp [show Real.sin ((k : ℝ) * (2 * Real.pi) + c) = Real.sin c by simp [add_comm]]

private lemma intervalIntegral_cos_mode (n : ℕ) (φ : ℝ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos ((n + 1 : ℝ) * (x + φ)) = 0 := by
  simp_rw [show ∀ x : ℝ, (n + 1 : ℝ) * (x + φ) =
    ((n + 1 : ℤ) : ℝ) * x + (n + 1 : ℝ) * φ from fun x ↦ by push_cast; ring]
  exact intervalIntegral_cos_int_mul_add (n + 1 : ℤ) (by omega) _

private lemma intervalIntegral_cos_prod_eq (m n : ℕ) (φ : ℕ → ℝ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi),
        Real.cos ((m + 1 : ℝ) * (x + φ (m + 1))) * Real.cos ((n + 1 : ℝ) * (x + φ (n + 1))) =
      if m = n then Real.pi else 0 := by
  let α : ℝ → ℝ := fun x ↦ (m + 1 : ℝ) * (x + φ (m + 1))
  let β : ℝ → ℝ := fun x ↦ (n + 1 : ℝ) * (x + φ (n + 1))
  have hsplit : (fun x ↦ Real.cos (α x) * Real.cos (β x)) =
      fun x ↦ (1 / 2 : ℝ) * Real.cos (α x - β x) + (1 / 2 : ℝ) * Real.cos (α x + β x) := by
    ext x; linarith [Real.two_mul_cos_mul_cos (α x) (β x)]
  have hc1 : Continuous fun x ↦ (1 / 2 : ℝ) * Real.cos (α x - β x) := by fun_prop
  have hc2 : Continuous fun x ↦ (1 / 2 : ℝ) * Real.cos (α x + β x) := by fun_prop
  have hadd : ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos (α x + β x) = 0 := by
    simp_rw [show ∀ x, α x + β x = ((m + n + 2 : ℤ) : ℝ) * x +
      ((m + 1 : ℝ) * φ (m + 1) + (n + 1 : ℝ) * φ (n + 1)) from fun x ↦ by push_cast; ring]
    exact intervalIntegral_cos_int_mul_add (m + n + 2 : ℤ) (by omega) _
  rw [hsplit, intervalIntegral.integral_add (hc1.intervalIntegrable _ _)
      (hc2.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hadd, mul_zero, add_zero]
  split_ifs with hmn
  · subst hmn; simp [α, β]
  · simp_rw [show ∀ x, α x - β x = (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * x +
      ((m + 1 : ℝ) * φ (m + 1) - (n + 1 : ℝ) * φ (n + 1)) from fun x ↦ by
        simp only [α, β, Int.cast_sub, Int.cast_natCast]; ring]
    rw [intervalIntegral_cos_int_mul_add ((m : ℤ) - n) (by omega) _, mul_zero]

private lemma intervalIntegral_tsum_fourier {a : ℕ → ℝ} (ha : Summable fun n : ℕ ↦ |a (n + 1)|)
    {g : ℕ → ℝ → ℝ} (M : ℝ) (hgc : ∀ n, Continuous (g n)) (hgb : ∀ n x, |g n x| ≤ M) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), (∑' n : ℕ, a (n + 1) * g n x) =
      ∑' n : ℕ, a (n + 1) * ∫ x in (0 : ℝ)..(2 * Real.pi), g n x := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  simp_rw [intervalIntegral.integral_of_le h2pi]
  have hint : ∀ n : ℕ, Integrable (fun x ↦ a (n + 1) * g n x)
      (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    fun n ↦ (continuous_const.mul (hgc n)).integrableOn_Ioc
  have hsum : Summable fun n : ℕ ↦ ∫ x in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖a (n + 1) * g n x‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (ha.mul_left (2 * Real.pi * M))
    calc ∫ x in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖a (n + 1) * g n x‖
        ≤ ∫ _ in Set.Ioc (0 : ℝ) (2 * Real.pi), |a (n + 1)| * M :=
          integral_mono (hint n).norm (integrableOn_const (hs := measure_Ioc_lt_top.ne))
            fun x ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul_of_nonneg_left (hgb n x) (abs_nonneg _)
      _ = 2 * Real.pi * M * |a (n + 1)| := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le h2pi, sub_zero, smul_eq_mul]; ring
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hint hsum]
  exact tsum_congr fun n ↦ integral_const_mul _ _

private lemma intervalIntegral_fourierSum_zero (a φ : ℕ → ℝ)
    (ha : Summable fun n : ℕ ↦ |a (n + 1)|) :
    ∫ x in (0 : ℝ)..(2 * Real.pi),
      ∑' n : ℕ, a (n + 1) * Real.cos ((n + 1 : ℝ) * (x + φ (n + 1))) = 0 := by
  rw [intervalIntegral_tsum_fourier ha 1 (fun _ ↦ by fun_prop) (fun _ _ ↦ Real.abs_cos_le_one _)]
  simp_rw [intervalIntegral_cos_mode, mul_zero, tsum_zero]

private lemma intervalIntegral_fourierSum_mul_cos (a φ : ℕ → ℝ)
    (ha : Summable fun n : ℕ ↦ |a (n + 1)|) (k : ℕ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi),
        (∑' n : ℕ, a (n + 1) * Real.cos ((n + 1 : ℝ) * (x + φ (n + 1)))) *
          Real.cos ((k + 1 : ℝ) * (x + φ (k + 1))) = a (k + 1) * Real.pi := by
  have hsplit : (fun x ↦ (∑' n : ℕ, a (n + 1) * Real.cos ((n + 1 : ℝ) * (x + φ (n + 1)))) *
        Real.cos ((k + 1 : ℝ) * (x + φ (k + 1)))) = fun x ↦ ∑' n : ℕ, a (n + 1) *
      (Real.cos ((n + 1 : ℝ) * (x + φ (n + 1))) * Real.cos ((k + 1 : ℝ) * (x + φ (k + 1)))) := by
    ext x; rw [← (summable_fourier_terms a φ ha x).tsum_mul_right]; exact tsum_congr fun n ↦ by ring
  rw [hsplit, intervalIntegral_tsum_fourier ha 1 (fun _ ↦ by fun_prop) fun n x ↦
    (abs_mul _ _).trans_le ((mul_le_of_le_one_left (abs_nonneg _)
      (Real.abs_cos_le_one _)).trans (Real.abs_cos_le_one _))]
  simp_rw [intervalIntegral_cos_prod_eq]; rw [tsum_eq_single k (fun n hn ↦ by simp [hn])]; simp

/-- Normalized integral of `fourierDensity a φ` over `[0, 2π]` equals `1`. -/
theorem intervalIntegral_fourierDensity_eq (a φ : ℕ → ℝ)
    (ha : Summable fun n : ℕ ↦ |a (n + 1)|) :
    (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), fourierDensity a φ x = 1 := by
  simp only [fourierDensity]
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
    ((continuous_fourierSum a φ ha).intervalIntegrable _ _),
    intervalIntegral_fourierSum_zero a φ ha, add_zero, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, mul_one, inv_mul_cancel₀ (by positivity)]

/-- Orthogonality projection picking out the `(k + 1)`-st Fourier coefficient `a (k + 1) / 2`. -/
theorem intervalIntegral_fourierDensity_mul_cos_eq (a φ : ℕ → ℝ)
    (ha : Summable fun n : ℕ ↦ |a (n + 1)|) (k : ℕ) :
    (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi),
        fourierDensity a φ x * Real.cos ((k + 1 : ℝ) * (x + φ (k + 1))) = a (k + 1) / 2 := by
  let c : ℝ → ℝ := fun x ↦ Real.cos ((k + 1 : ℝ) * (x + φ (k + 1)))
  have hc : Continuous c := by fun_prop
  have hsplit : (fun x ↦ fourierDensity a φ x * c x) = fun x ↦ c x +
      (∑' n : ℕ, a (n + 1) * Real.cos ((n + 1 : ℝ) * (x + φ (n + 1)))) * c x := by
    ext x; simp [fourierDensity, add_mul]
  have hprod_int : IntervalIntegrable (fun x ↦
      (∑' n : ℕ, a (n + 1) * Real.cos ((n + 1 : ℝ) * (x + φ (n + 1)))) * c x)
      volume 0 (2 * Real.pi) := ((continuous_fourierSum a φ ha).mul hc).intervalIntegrable _ _
  rw [hsplit, intervalIntegral.integral_add (hc.intervalIntegrable _ _) hprod_int,
    intervalIntegral_cos_mode, zero_add, intervalIntegral_fourierSum_mul_cos a φ ha k]
  field_simp [Real.pi_ne_zero]

/-- Pullback of `fourierDensity a φ` to `SO(2)` via `so2EquivAddCircle`. -/
noncomputable def fourierDensitySO2 (a φ : ℕ → ℝ)
    (h : Matrix.specialOrthogonalGroup (Fin 2) ℝ) : ℝ :=
  (fourierDensity_periodic a φ).lift (Multiplicative.toAdd (so2EquivAddCircle.symm h))

/-- Definitional unfolding of `fourierDensitySO2`. -/
theorem fourierDensitySO2_def (a φ : ℕ → ℝ) (h : Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    fourierDensitySO2 a φ h =
      (fourierDensity_periodic a φ).lift (Multiplicative.toAdd (so2EquivAddCircle.symm h)) := by rfl

@[simp]
theorem fourierDensitySO2_so2Rotation (a φ : ℕ → ℝ) (γ : ℝ) :
    fourierDensitySO2 a φ (Matrix.SpecialOrthogonalGroup.so2Rotation γ) = fourierDensity a φ γ := by
  rw [fourierDensitySO2_def, so2EquivAddCircle_symm_so2Rotation, toAdd_ofAdd,
    Function.Periodic.lift_coe]

/-- Left translation by `(so2Rotation y)⁻¹` on `SO(2)` shifts `φ n` to `φ n - y`. -/
theorem fourierDensitySO2_inv_mul_so2Rotation (a φ : ℕ → ℝ) (y : ℝ)
    (h : Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    fourierDensitySO2 a φ ((Matrix.SpecialOrthogonalGroup.so2Rotation y)⁻¹ * h) =
      fourierDensitySO2 a (fun n ↦ φ n - y) h := by
  obtain ⟨x, rfl⟩ := Matrix.SpecialOrthogonalGroup.so2Rotation_surjective h
  rw [← Matrix.SpecialOrthogonalGroup.so2Rotation_neg,
    ← Matrix.SpecialOrthogonalGroup.so2Rotation_add, neg_add_eq_sub,
    fourierDensitySO2_so2Rotation, fourierDensitySO2_so2Rotation, fourierDensity_sub]

/-- Continuity of `fourierDensitySO2 a φ`. -/
theorem continuous_fourierDensitySO2 (a φ : ℕ → ℝ)
    (ha : Summable fun n : ℕ ↦ |a (n + 1)|) : Continuous (fourierDensitySO2 a φ) := by
  let : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  exact ((continuous_fourierDensity a φ ha).quotient_lift _).comp
    (continuous_toAdd.comp so2EquivAddCircle.symm.continuous)

/-- Measure on `SO(2)` with Fourier density `fourierDensitySO2 a φ` (`compgr6.tex:347-354`). -/
noncomputable def fourierProbMeasure (a φ : ℕ → ℝ) :
    Measure (Matrix.specialOrthogonalGroup (Fin 2) ℝ) :=
  (Matrix.SpecialOrthogonalGroup.haarProbMeasure 2).withDensity
    fun h ↦ ENNReal.ofReal (fourierDensitySO2 a φ h)

/-- Definitional unfolding of `fourierProbMeasure`. -/
theorem fourierProbMeasure_def (a φ : ℕ → ℝ) :
    fourierProbMeasure a φ = (Matrix.SpecialOrthogonalGroup.haarProbMeasure 2).withDensity
      fun h ↦ ENNReal.ofReal (fourierDensitySO2 a φ h) := by rfl

@[simp]
theorem fourierProbMeasure_apply (a φ : ℕ → ℝ) {s : Set (Matrix.specialOrthogonalGroup (Fin 2) ℝ)}
    (hs : MeasurableSet s) :
    fourierProbMeasure a φ s = ∫⁻ h in s, ENNReal.ofReal (fourierDensitySO2 a φ h)
      ∂Matrix.SpecialOrthogonalGroup.haarProbMeasure 2 := withDensity_apply _ hs

/-- When `fourierDensity a φ ≥ 0` and `∑ |a (n + 1)| < ∞`, `fourierProbMeasure a φ` is a prob. -/
theorem isProbabilityMeasure_fourierProbMeasure (a φ : ℕ → ℝ)
    (ha : Summable fun n : ℕ ↦ |a (n + 1)|) (hn : ∀ x : ℝ, 0 ≤ fourierDensity a φ x) :
    IsProbabilityMeasure (fourierProbMeasure a φ) := ⟨by
  rw [fourierProbMeasure_apply a φ .univ, setLIntegral_univ, ← ofReal_integral_eq_lintegral_ofReal
      ((continuous_fourierDensitySO2 a φ ha).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (Eventually.of_forall fun h ↦ by
          obtain ⟨γ, rfl⟩ := Matrix.SpecialOrthogonalGroup.so2Rotation_surjective h
          simpa using hn γ),
    Matrix.SpecialOrthogonalGroup.integral_haarProbMeasure_fin_two]
  simp_rw [fourierDensitySO2_so2Rotation, smul_eq_mul,
    intervalIntegral_fourierDensity_eq a φ ha, ENNReal.ofReal_one]⟩

/-- Left convolution by `dirac (so2Rotation y)` shifts `φ n ↦ φ n - y` (`compgr6.tex:356-360`). -/
theorem dirac_mconv_fourierProbMeasure (a φ : ℕ → ℝ)
    (ha : Summable fun n : ℕ ↦ |a (n + 1)|) (y : ℝ) :
    Measure.dirac (Matrix.SpecialOrthogonalGroup.so2Rotation y) ∗ₘ fourierProbMeasure a φ =
      fourierProbMeasure a (fun n ↦ φ n - y) := by
  let g := Matrix.SpecialOrthogonalGroup.so2Rotation y
  have : IsFiniteMeasure (fourierProbMeasure a φ) := isFiniteMeasure_withDensity_ofReal
    ((continuous_fourierDensitySO2 a φ ha).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).hasFiniteIntegral
  rw [Measure.dirac_mconv]; ext s hs
  rw [Measure.map_apply (continuous_const_mul g).measurable hs,
    fourierProbMeasure_apply a φ (hs.preimage (continuous_const_mul g).measurable),
    fourierProbMeasure_apply a (fun n ↦ φ n - y) hs]
  have hmp := (measurePreserving_mul_left (Matrix.SpecialOrthogonalGroup.haarProbMeasure 2)
    g).setLIntegral_comp_preimage_emb (MeasurableEquiv.mulLeft g).measurableEmbedding
    (fun h ↦ ENNReal.ofReal (fourierDensitySO2 a φ (g⁻¹ * h))) s
  dsimp only [g] at hmp
  simpa only [inv_mul_cancel_left, fourierDensitySO2_inv_mul_so2Rotation] using hmp

/-- **Invariance (`compgr6.tex:361-363`)**: `fourierProbMeasure` is Haar iff `f = 1` iff `a = 0`. -/
theorem isLeftHaarProb_fourierProbMeasure_tfae (a φ : ℕ → ℝ)
    (ha : Summable fun n : ℕ ↦ |a (n + 1)|) (hn : ∀ x : ℝ, 0 ≤ fourierDensity a φ x) :
    List.TFAE [IsLeftHaarProb (fourierProbMeasure a φ),
      fourierProbMeasure a φ = Matrix.SpecialOrthogonalGroup.haarProbMeasure 2,
      ∀ x : ℝ, fourierDensity a φ x = 1, ∀ n : ℕ, 1 ≤ n → a n = 0] := by
  let : IsProbabilityMeasure (fourierProbMeasure a φ) :=
    isProbabilityMeasure_fourierProbMeasure a φ ha hn
  let U := Matrix.SpecialOrthogonalGroup.haarProbMeasure 2
  tfae_have 1 → 2 := fun ⟨_, hL⟩ ↦
    let _ := hL; Matrix.SpecialOrthogonalGroup.eq_haarProbMeasure_of_isMulLeftInvariant 2 _
  tfae_have 2 → 3 := fun heq x ↦ by
    have hrn := Measure.rnDeriv_withDensity U
      ((continuous_fourierDensitySO2 a φ ha).measurable.ennreal_ofReal)
    change (fourierProbMeasure a φ).rnDeriv U =ᵐ[U] _ at hrn
    have hae : (fun h ↦ fourierDensitySO2 a φ h) =ᵐ[U] 1 := by
      filter_upwards [hrn, Measure.rnDeriv_self U] with h hh hself
      rw [heq, hself] at hh; exact ENNReal.ofReal_eq_one.mp hh.symm
    by_contra hne
    have hpos : 0 < U ((fourierDensitySO2 a φ) ⁻¹' ({(1 : ℝ)}ᶜ)) :=
      (isOpen_compl_singleton.preimage (continuous_fourierDensitySO2 a φ ha)).measure_pos U
        ⟨Matrix.SpecialOrthogonalGroup.so2Rotation x, by simpa using hne⟩
    exact hpos.ne' (ae_iff.mp hae)
  tfae_have 3 → 4 := fun hf n hn1 ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn1
    have hint := intervalIntegral_fourierDensity_mul_cos_eq a φ ha k
    simp_rw [hf, one_mul, intervalIntegral_cos_mode, mul_zero] at hint; linarith
  tfae_have 4 → 1 := fun ha0 ↦ by
    have hf1 : (fun h ↦ ENNReal.ofReal (fourierDensitySO2 a φ h)) = 1 := funext fun h ↦ by
      obtain ⟨γ, rfl⟩ := Matrix.SpecialOrthogonalGroup.so2Rotation_surjective h
      simp [fourierDensity, ha0 _ (Nat.succ_pos _)]
    rw [show fourierProbMeasure a φ = U from by rw [fourierProbMeasure_def, hf1, withDensity_one]]
    dsimp [U]; rw [← haarProbMeasure_so2_eq]; exact isLeftHaarProb_haarProbMeasure
  tfae_finish

private lemma intervalIntegral_klFun_fourierDensity (a φ : ℕ → ℝ)
    (ha : Summable fun n : ℕ ↦ |a (n + 1)|) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), klFun (fourierDensity a φ x) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), fourierDensity a φ x * Real.log (fourierDensity a φ x) := by
  have h2 : ∫ x in (0 : ℝ)..(2 * Real.pi), fourierDensity a φ x = 2 * Real.pi := by
    have hi := intervalIntegral_fourierDensity_eq a φ ha
    rwa [inv_mul_eq_iff_eq_mul₀ (by positivity), mul_one] at hi
  have h0 : ∫ x in (0 : ℝ)..(2 * Real.pi), (1 - fourierDensity a φ x) = 0 := by
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      ((continuous_fourierDensity a φ ha).intervalIntegrable _ _)]; simp [h2]
  have hi1 : IntervalIntegrable
      (fun x ↦ fourierDensity a φ x * Real.log (fourierDensity a φ x)) volume 0 (2 * Real.pi) :=
    (Real.continuous_mul_log.comp (continuous_fourierDensity a φ ha)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x ↦ 1 - fourierDensity a φ x) volume 0 (2 * Real.pi) :=
    (continuous_const.sub (continuous_fourierDensity a φ ha)).intervalIntegrable _ _
  rw [show (fun x ↦ klFun (fourierDensity a φ x)) = fun x ↦ fourierDensity a φ x *
      Real.log (fourierDensity a φ x) + (1 - fourierDensity a φ x) from by
    ext x; rw [klFun_apply]; ring, intervalIntegral.integral_add hi1 hi2, h0, add_zero]

/-- **KL divergence (`compgr6.tex:418-419`)**: `D(P ‖ U) = (2π)⁻¹ ∫₀^{2π} f(x) log f(x) dx`. -/
theorem klDiv_fourierProbMeasure_eq (a φ : ℕ → ℝ)
    (ha : Summable fun n : ℕ ↦ |a (n + 1)|) (hn : ∀ x : ℝ, 0 ≤ fourierDensity a φ x) :
    klDiv (fourierProbMeasure a φ) (Matrix.SpecialOrthogonalGroup.haarProbMeasure 2) =
      ENNReal.ofReal ((2 * Real.pi)⁻¹ *
        ∫ x in (0 : ℝ)..(2 * Real.pi), fourierDensity a φ x * Real.log (fourierDensity a φ x)) := by
  let : IsProbabilityMeasure (fourierProbMeasure a φ) :=
    isProbabilityMeasure_fourierProbMeasure a φ ha hn
  let U := Matrix.SpecialOrthogonalGroup.haarProbMeasure 2
  have hac : fourierProbMeasure a φ ≪ U := withDensity_absolutelyContinuous U _
  have hkl_ae : (fun h ↦ klFun ((fourierProbMeasure a φ).rnDeriv U h).toReal) =ᵐ[U]
      fun h ↦ klFun (fourierDensitySO2 a φ h) := by
    filter_upwards [Measure.rnDeriv_withDensity U
      ((continuous_fourierDensitySO2 a φ ha).measurable.ennreal_ofReal)] with h hh
    obtain ⟨γ, rfl⟩ := Matrix.SpecialOrthogonalGroup.so2Rotation_surjective h
    rw [← fourierProbMeasure_def] at hh; rw [hh, ENNReal.toReal_ofReal (by simpa using hn γ)]
  have hint_llr := (integrable_klFun_rnDeriv_iff hac).mp
    (((continuous_klFun.comp (continuous_fourierDensitySO2 a φ ha)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).congr hkl_ae.symm)
  rw [klDiv_eq_integral_klFun]; split_ifs with h_if
  · rw [integral_congr_ae hkl_ae, Matrix.SpecialOrthogonalGroup.integral_haarProbMeasure_fin_two]
    simp_rw [fourierDensitySO2_so2Rotation, smul_eq_mul,
      intervalIntegral_klFun_fourierDensity a φ ha]
  · exact (h_if ⟨hac, hint_llr⟩).elim

/-- **`L²` identity (`compgr6.tex:420-422`)**: `(2π)⁻¹ ∫₀^{2π} f(f - 1) = (1/2) ∑' n, a(n+1)^2`. -/
theorem fourier_quad_integral_eq (a φ : ℕ → ℝ) (ha : Summable fun n : ℕ ↦ |a (n + 1)|) :
    (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi),
        fourierDensity a φ x * (fourierDensity a φ x - 1) =
      (1 / 2 : ℝ) * ∑' n : ℕ, a (n + 1) ^ 2 := by
  let g : ℝ → ℝ := fun x ↦ ∑' n : ℕ, a (n + 1) * Real.cos ((n + 1 : ℝ) * (x + φ (n + 1)))
  let S : ℝ := ∑' n : ℕ, |a (n + 1)|
  have hgc : Continuous g := continuous_fourierSum a φ ha
  have hgb : ∀ x, |g x| ≤ S := fun x ↦ by
    simpa [fourierDensity, g, S] using abs_fourierDensity_sub_one_le a φ ha x
  have hterm : ∀ (n : ℕ) (x : ℝ), |g x * Real.cos ((n + 1 : ℝ) * (x + φ (n + 1)))| ≤ S :=
    fun n x ↦ (abs_mul _ _).trans_le ((mul_le_of_le_one_right (abs_nonneg _)
      (Real.abs_cos_le_one _)).trans (hgb x))
  have hsplit : (fun x ↦ fourierDensity a φ x * (fourierDensity a φ x - 1)) =
      fun x ↦ g x + ∑' n : ℕ, a (n + 1) * (g x * Real.cos ((n + 1 : ℝ) * (x + φ (n + 1)))) := by
    ext x; rw [show fourierDensity a φ x = 1 + g x from rfl, add_sub_cancel_left, one_add_mul]
    congr 1; simp only [g]; rw [← (summable_fourier_terms a φ ha x).tsum_mul_left]
    exact tsum_congr fun n ↦ by ring
  have hsum_prod : Continuous fun x ↦
      ∑' n : ℕ, a (n + 1) * (g x * Real.cos ((n + 1 : ℝ) * (x + φ (n + 1)))) :=
    continuous_tsum (fun n ↦ by fun_prop) (ha.mul_right S) fun n x ↦ by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hterm n x) (abs_nonneg _)
  have hquad : ∫ x in (0 : ℝ)..(2 * Real.pi),
      ∑' n : ℕ, a (n + 1) * (g x * Real.cos ((n + 1 : ℝ) * (x + φ (n + 1)))) =
      Real.pi * ∑' n : ℕ, a (n + 1) ^ 2 := by
    rw [intervalIntegral_tsum_fourier ha S (fun n ↦ by fun_prop) hterm]
    simp_rw [g, intervalIntegral_fourierSum_mul_cos a φ ha, ← tsum_mul_left]
    exact tsum_congr fun n ↦ by ring
  rw [hsplit, intervalIntegral.integral_add (hgc.intervalIntegrable _ _)
    (hsum_prod.intervalIntegrable _ _), intervalIntegral_fourierSum_zero a φ ha, zero_add, hquad]
  field_simp [Real.pi_ne_zero]

/-- **Chi-squared bound (`compgr6.tex:420-422`)**: `D(P ‖ U).toReal ≤ (1/2) ∑' n, a (n + 1)^2`. -/
theorem toReal_klDiv_fourierProbMeasure_le (a φ : ℕ → ℝ)
    (ha : Summable fun n : ℕ ↦ |a (n + 1)|) (hn : ∀ x : ℝ, 0 ≤ fourierDensity a φ x) :
    (klDiv (fourierProbMeasure a φ) (Matrix.SpecialOrthogonalGroup.haarProbMeasure 2)).toReal ≤
      (1 / 2 : ℝ) * ∑' n : ℕ, a (n + 1) ^ 2 := by
  have hle : ∫ x in (0 : ℝ)..(2 * Real.pi), fourierDensity a φ x * Real.log (fourierDensity a φ x) ≤
      ∫ x in (0 : ℝ)..(2 * Real.pi), fourierDensity a φ x * (fourierDensity a φ x - 1) := by
    refine intervalIntegral.integral_mono_on (by positivity)
      ((Real.continuous_mul_log.comp (continuous_fourierDensity a φ ha)).intervalIntegrable _ _)
      (((continuous_fourierDensity a φ ha).mul ((continuous_fourierDensity a φ ha).sub
        continuous_const)).intervalIntegrable _ _) fun x _ ↦ ?_
    rcases eq_or_lt_of_le (hn x) with h0 | hpos
    · simp [← h0]
    · exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hpos) hpos.le
  rw [klDiv_fourierProbMeasure_eq a φ ha hn, ENNReal.toReal_ofReal']
  refine max_le ?_ (mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ sq_nonneg _))
  rw [← fourier_quad_integral_eq a φ ha]; exact mul_le_mul_of_nonneg_left hle (by positivity)

/-- **Quadratic KL asymptotic (`compgr6.tex:420-422`)**: `|D(P ‖ U) - (1/4) ∑ a_n^2| ≤ 2 S^3`. -/
theorem abs_toReal_klDiv_fourierProbMeasure_sub_le (a φ : ℕ → ℝ)
    (ha : Summable fun n : ℕ ↦ |a (n + 1)|) (hS : ∑' n : ℕ, |a (n + 1)| ≤ 1 / 2) :
    |(klDiv (fourierProbMeasure a φ) (Matrix.SpecialOrthogonalGroup.haarProbMeasure 2)).toReal -
        (1 / 4 : ℝ) * ∑' n : ℕ, a (n + 1) ^ 2| ≤ 2 * (∑' n : ℕ, |a (n + 1)|) ^ 3 := by
  let S : ℝ := ∑' n : ℕ, |a (n + 1)|; have hS0 : 0 ≤ S := tsum_nonneg fun _ ↦ abs_nonneg _
  have hn := fourierDensity_nonneg_of_tsum_abs_le_one a φ ha (hS.trans (by norm_num))
  let u : ℝ → ℝ := fun x ↦ fourierDensity a φ x - 1
  let g : ℝ → ℝ := fun t ↦ klFun (1 + t) - t ^ 2 / 2
  let g' : ℝ → ℝ := fun t ↦ Real.log (1 + t) - t; let g'' : ℝ → ℝ := fun t ↦ (1 + t)⁻¹ - 1
  have hIcc : ∀ t ∈ Set.Icc (-S) S, (1 / 2 : ℝ) ≤ 1 + t := fun _ ht ↦ by linarith [ht.1, hS]
  have h0m : (0 : ℝ) ∈ Set.Icc (-S) S := ⟨by linarith, hS0⟩
  have hdg' : ∀ t ∈ Set.Icc (-S) S, HasDerivAt g' (g'' t) t := fun t ht ↦ by
    simpa [g', g''] using ((Real.hasDerivAt_log (by dsimp; linarith [hIcc t ht])).comp t
      ((hasDerivAt_id t).const_add 1)).fun_sub (hasDerivAt_id t)
  have hg''_bd : ∀ t ∈ Set.Icc (-S) S, ‖g'' t‖ ≤ 2 * S := fun t ht ↦ by
    have hp : 0 < 1 + t := by linarith [hIcc t ht]
    rw [Real.norm_eq_abs, show g'' t = -t / (1 + t) by dsimp [g'']; field_simp [hp.ne']; ring,
      abs_div, abs_neg, abs_of_pos hp]
    exact (div_le_div₀ hS0 (abs_le.mpr ht) (by norm_num) (hIcc t ht)).trans_eq (by ring)
  have hg'_bd : ∀ t ∈ Set.Icc (-S) S, ‖g' t‖ ≤ 2 * S ^ 2 := fun t ht ↦ by
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hdg' s hs).hasDerivWithinAt) hg''_bd (convex_Icc (-S) S) h0m ht
    simp only [show g' 0 = 0 from by simp [g'], sub_zero, Real.norm_eq_abs] at hm
    exact hm.trans (by nlinarith [abs_le.mpr ht])
  have hdg : ∀ t ∈ Set.Icc (-S) S, HasDerivAt g (g' t) t := fun t ht ↦ by
    simpa [g'] using ((InformationTheory.hasDerivAt_klFun (by dsimp; linarith [hIcc t ht])).comp t
      ((hasDerivAt_id t).const_add 1)).fun_sub ((hasDerivAt_pow 2 t).div_const 2)
  have hg_bd : ∀ t ∈ Set.Icc (-S) S, |g t| ≤ 2 * S ^ 3 := fun t ht ↦ by
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hdg s hs).hasDerivWithinAt) hg'_bd (convex_Icc (-S) S) h0m ht
    simp only [show g 0 = 0 from by simp [g, klFun_one], sub_zero, Real.norm_eq_abs] at hm
    exact hm.trans (by nlinarith [abs_le.mpr ht, sq_nonneg S])
  have hkl_toReal : (klDiv (fourierProbMeasure a φ)
      (Matrix.SpecialOrthogonalGroup.haarProbMeasure 2)).toReal =
      (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), klFun (1 + u x) := by
    rw [klDiv_fourierProbMeasure_eq a φ ha hn, ← intervalIntegral_klFun_fourierDensity a φ ha,
      ENNReal.toReal_ofReal (mul_nonneg (by positivity)
        (intervalIntegral.integral_nonneg (by positivity) fun x _ ↦ klFun_nonneg (hn x)))]
    simp_rw [show ∀ x, 1 + u x = fourierDensity a φ x from fun x ↦ by simp [u]]
  have hu_eq : u = fun x ↦ ∑' n : ℕ, a (n + 1) * Real.cos ((n + 1 : ℝ) * (x + φ (n + 1))) :=
    funext fun x ↦ by simp [u, fourierDensity]
  have hu_c : Continuous u := hu_eq ▸ continuous_fourierSum a φ ha
  have hu_sq : (1 / 4 : ℝ) * ∑' n : ℕ, a (n + 1) ^ 2 =
      (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), (u x) ^ 2 / 2 := by
    have hquad := fourier_quad_integral_eq a φ ha
    have hu2_int : IntervalIntegrable (fun x ↦ u x ^ 2) volume 0 (2 * Real.pi) :=
      (hu_c.pow 2).intervalIntegrable _ _
    have hu0_int : ∫ x in (0 : ℝ)..(2 * Real.pi), u x = 0 :=
      hu_eq ▸ intervalIntegral_fourierSum_zero a φ ha
    rw [show (fun x ↦ fourierDensity a φ x * (fourierDensity a φ x - 1)) =
        fun x ↦ u x + u x ^ 2 from by ext x; simp [u]; ring,
      intervalIntegral.integral_add (hu_c.intervalIntegrable _ _) hu2_int,
      hu0_int, zero_add] at hquad
    rw [intervalIntegral.integral_div, show (1 / 4 : ℝ) * ∑' n : ℕ, a (n + 1) ^ 2 =
      (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ∑' n : ℕ, a (n + 1) ^ 2) by ring, ← hquad]; ring
  have h1u_c : Continuous fun x ↦ klFun (1 + u x) :=
    continuous_klFun.comp (continuous_const.add hu_c)
  have hu2_c : Continuous fun x ↦ u x ^ 2 / 2 := ((continuous_pow 2).comp hu_c).div_const 2
  rw [hkl_toReal, hu_sq, ← mul_sub,
    ← intervalIntegral.integral_sub (h1u_c.intervalIntegrable _ _) (hu2_c.intervalIntegrable _ _),
    abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹)]
  calc (2 * Real.pi)⁻¹ * |∫ x in (0 : ℝ)..(2 * Real.pi), g (u x)|
      ≤ (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), |g (u x)| :=
        mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using
          (intervalIntegral.norm_integral_le_integral_norm (by positivity) :
            ‖∫ x in (0 : ℝ)..(2 * Real.pi), g (u x)‖ ≤ _)) (by positivity)
    _ ≤ (2 * Real.pi)⁻¹ * ∫ _ in (0 : ℝ)..(2 * Real.pi), (2 * S ^ 3 : ℝ) :=
        mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (by positivity)
          ((h1u_c.sub hu2_c).abs.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
          fun x _ ↦ hg_bd (u x) (abs_le.mp (abs_fourierDensity_sub_one_le a φ ha x)))
          (by positivity)
    _ = 2 * S ^ 3 := by simp; field_simp [Real.pi_ne_zero]

end FourierExample

end Papers.arxiv_0901_0015
