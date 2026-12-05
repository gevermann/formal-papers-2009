module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hichem Hajaiej, "Balls are Maximizers of
   the Riesz-Type Functionals with Supermodular Integrands", arXiv:0903.2821 (v1),
   https://arxiv.org/abs/0903.2821. Original paper copyright (c) 2009 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0903_2821.Defs

import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Two-Point Polarization and Radial Monotonicity of Riesz Convolutions

Formalizes Definition 2.2, equation (2.1), and Lemma 2.3 (`\label{lem21}`) from Section 2 of
Hichem Hajaiej, *"Balls are maximizers of the Riesz-type functionals with supermodular integrands"*
(`arXiv:0903.2821v1`):

1. **Canonical hyperplane reflections and two-point polarization (`[c7, Lemma 2.8]`)**:
   Constructs hyperplane reflections `HalfSpaceReflection.ofUnitVec` across `{y | ⟪y, e⟫ = c}`
   (`c > 0`, `‖e‖ = 1`), proves measure preservation and half-space integral decomposition, and
   characterizes radially nonincreasing functions via invariance under two-point polarization
   (`twoPointRearr_eq_self_of_radial_antitone`, `radial_antitone_of_forall_twoPointRearr_eq`).
2. **Radiality and radial monotonicity of Riesz convolutions (`\label{lem21}`)**:
   Proves that for a nonnegative nonincreasing kernel `j` and a nonnegative radially nonincreasing
   function `h`, the convolution `ν(x) = ∫ y, j ‖x - y‖ * h y` is radial and radially
   nonincreasing, and strictly radially decreasing when `j` is strictly decreasing and `h ∈ F_n`
   is not almost everywhere zero.

## Main declarations

* `Papers.«arxiv-0903.2821».HalfSpaceReflection.ofUnitVec`: explicit hyperplane reflection across
  `{y | ⟪y, e⟫ = c}` for `‖e‖ = 1` and `0 < c`.
* `Papers.«arxiv-0903.2821».twoPointRearr_eq_self_of_radial_antitone` and
  `Papers.«arxiv-0903.2821».radial_antitone_of_forall_twoPointRearr_eq`: characterization of
  radially nonincreasing functions by polarization invariance.
* `Papers.«arxiv-0903.2821».lintegral_kernel_radial_antitone`,
  `Papers.«arxiv-0903.2821».integral_kernel_radial_antitone`, and
  `Papers.«arxiv-0903.2821».integral_kernel_strictRadialAnti`: Lemma 2.3.

## Source correspondence

* Section 2, Definition 2.2, equation (2.1), and Lemma 2.3 (`\label{lem21}`)
  (`main.tex`, lines 81–110).

## Formalization notes

In `integral_kernel_strictRadialAnti`, the hypothesis `¬ (h =ᵐ[volume] 0)` is recorded explicitly
since the identically zero function is Schwarz symmetric yet produces a constant convolution.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_0903_2821

open MeasureTheory Metric Set
open scoped ENNReal RealInnerProductSpace

section ReflectionsAndPolarization

/-- Formula for the reflection of `x : E` across the affine hyperplane `{y | ⟪y, e⟫ = c}`. -/
def reflectPlaneFun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : E) (c : ℝ) (x : E) : E :=
  x - (2 * (⟪x, e⟫ - c)) • e

/-- Inner product of `reflectPlaneFun e c x` with unit vector `e`. -/
theorem inner_reflectPlaneFun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : E} (he : ‖e‖ = 1) (c : ℝ) (x : E) :
    ⟪reflectPlaneFun e c x, e⟫ = 2 * c - ⟪x, e⟫ := by
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  simp only [reflectPlaneFun, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hee, mul_one]
  ring

/-- `reflectPlaneFun e c` is involutive when `‖e‖ = 1`. -/
theorem reflectPlaneFun_involutive {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : E} (he : ‖e‖ = 1) (c : ℝ) (x : E) :
    reflectPlaneFun e c (reflectPlaneFun e c x) = x := by
  rw [reflectPlaneFun, inner_reflectPlaneFun he c x, reflectPlaneFun]
  have hscal : 2 * (2 * c - ⟪x, e⟫ - c) = -(2 * (⟪x, e⟫ - c)) := by ring
  rw [hscal, neg_smul, sub_neg_eq_add, sub_add_cancel]

/-- Squared-distance identity for `reflectPlaneFun e c`. -/
theorem norm_sub_reflectPlaneFun_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : E} (he : ‖e‖ = 1) (c : ℝ) (x x' : E) :
    ‖x - reflectPlaneFun e c x'‖ ^ 2 =
      ‖x - x'‖ ^ 2 + 4 * (⟪x', e⟫ - c) * (⟪x, e⟫ - c) := by
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hvec : x - reflectPlaneFun e c x' = (x - x') + (2 * (⟪x', e⟫ - c)) • e := by
    simp only [reflectPlaneFun]; abel
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hvec]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    real_inner_comm x' x, real_inner_comm e x, real_inner_comm e x', hee]
  ring

/-- `reflectPlaneFun e c` preserves distances when `‖e‖ = 1`. -/
theorem dist_reflectPlaneFun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : E} (he : ‖e‖ = 1) (c : ℝ) (x y : E) :
    dist (reflectPlaneFun e c x) (reflectPlaneFun e c y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_sub_reflectPlaneFun_sq he c, inner_reflectPlaneFun he c x]
  have hsq : ‖reflectPlaneFun e c x - y‖ ^ 2 = ‖y - reflectPlaneFun e c x‖ ^ 2 := by
    rw [norm_sub_rev]
  rw [hsq, norm_sub_reflectPlaneFun_sq he c y x, norm_sub_rev x y]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- Canonical hyperplane reflection across `{y | ⟪y, e⟫ = c}` for a unit vector `e` and `c > 0`. -/
def HalfSpaceReflection.ofUnitVec {e : E} (he : ‖e‖ = 1) {c : ℝ} (hc : 0 < c) :
    HalfSpaceReflection E where
  toEquiv :=
    { toFun := reflectPlaneFun e c
      invFun := reflectPlaneFun e c
      left_inv := reflectPlaneFun_involutive he c
      right_inv := reflectPlaneFun_involutive he c
      isometry_toFun := Isometry.of_dist_eq (dist_reflectPlaneFun he c) }
  involutive := reflectPlaneFun_involutive he c
  halfSpacePos := {x : E | ⟪x, e⟫ < c}
  halfSpaceNeg := {x : E | c < ⟪x, e⟫}
  fixedHyperplane := {x : E | ⟪x, e⟫ = c}
  measurableSet_halfSpacePos :=
    measurableSet_lt (continuous_id.inner continuous_const).measurable measurable_const
  measurableSet_halfSpaceNeg :=
    measurableSet_lt measurable_const (continuous_id.inner continuous_const).measurable
  volume_fixedHyperplane := by
    let f : E →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ ⟪x, e⟫
        map_add' := fun x y ↦ inner_add_left x y e
        map_smul' := fun r x ↦ by simp [inner_smul_left] }
    have hker : LinearMap.ker f ≠ ⊤ := by
      intro htop
      have he_mem : e ∈ LinearMap.ker f := htop ▸ Submodule.mem_top
      rw [LinearMap.mem_ker] at he_mem
      change ⟪e, e⟫ = 0 at he_mem
      rw [real_inner_self_eq_norm_sq, he, one_pow] at he_mem
      exact one_ne_zero he_mem
    have hsub : {x : E | ⟪x, e⟫ = c} = (fun x ↦ x + c • e) '' (LinearMap.ker f : Set E) := by
      ext x
      simp only [mem_ofPred_eq, mem_image, SetLike.mem_coe, LinearMap.mem_ker]
      change ⟪x, e⟫ = c ↔ ∃ y : E, ⟪y, e⟫ = 0 ∧ y + c • e = x
      constructor
      · intro hx
        refine ⟨x - c • e, ?_, sub_add_cancel x (c • e)⟩
        rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real,
          real_inner_self_eq_norm_sq, he, one_pow, mul_one, sub_eq_zero]
        exact hx
      · rintro ⟨y, hy, rfl⟩
        rw [inner_add_left, hy, zero_add, inner_smul_left, RCLike.conj_to_real,
          real_inner_self_eq_norm_sq, he, one_pow, mul_one]
    rw [hsub, image_add_right, measure_preimage_add_right]
    exact Measure.addHaar_submodule volume (LinearMap.ker f) hker
  zero_mem_halfSpacePos := by simp [hc]
  fixed_on_hyperplane {x} hx := by
    change ⟪x, e⟫ = c at hx
    simp [reflectPlaneFun, hx]
  partition x := by
    rcases lt_trichotomy ⟪x, e⟫ c with hlt | heq | hgt
    · exact Or.inl ⟨hlt, hlt.ne, not_lt.mpr hlt.le⟩
    · exact Or.inr (Or.inl ⟨not_lt.mpr heq.ge, heq, not_lt.mpr heq.le⟩)
    · exact Or.inr (Or.inr ⟨not_lt.mpr hgt.le, hgt.ne', hgt⟩)
  symm_halfSpace x := by
    change ⟪x, e⟫ < c ↔ c < ⟪reflectPlaneFun e c x, e⟫
    rw [inner_reflectPlaneFun he c x]
    constructor <;> intro h <;> linarith
  norm_sub_lt_of_mem_halfSpacePos {x x'} hx hx' := by
    change ⟪x, e⟫ < c at hx
    change ⟪x', e⟫ < c at hx'
    change ‖x - x'‖ < ‖x - reflectPlaneFun e c x'‖
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_reflectPlaneFun_sq he c]
    have hprod : 0 < 4 * (⟪x', e⟫ - c) * (⟪x, e⟫ - c) :=
      mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr hx'))
        (sub_neg.mpr hx)
    linarith

private lemma ofUnitVec_toEquiv_apply {e : E} (he : ‖e‖ = 1) {c : ℝ} (hc : 0 < c) (x : E) :
    (HalfSpaceReflection.ofUnitVec he hc).toEquiv x = reflectPlaneFun e c x :=
  rfl

private lemma mem_ofUnitVec_halfSpacePos {e : E} (he : ‖e‖ = 1) {c : ℝ} (hc : 0 < c) (x : E) :
    x ∈ (HalfSpaceReflection.ofUnitVec he hc).halfSpacePos ↔ ⟪x, e⟫ < c :=
  Iff.rfl

/-- Any `HalfSpaceReflection` satisfies `‖y‖ < ‖σ y‖` for `y ∈ H₊`. -/
theorem HalfSpaceReflection.norm_lt_reflection {σ : HalfSpaceReflection E} {y : E}
    (hy : y ∈ σ.halfSpacePos) :
    ‖y‖ < ‖σ.toEquiv y‖ := by
  have h := σ.norm_sub_lt_of_mem_halfSpacePos σ.zero_mem_halfSpacePos hy
  simpa only [zero_sub, norm_neg] using h

private lemma isometryEquiv_measurePreserving (φ : E ≃ᵢ E) :
    MeasurePreserving φ volume volume := by
  let L : E ≃ₗᵢ[ℝ] E := φ.toRealLinearIsometryEquiv
  have hφ : (φ : E → E) = fun x ↦ L x + φ 0 := by
    ext x
    rw [φ.toRealLinearIsometryEquiv_apply, sub_add_cancel]
  rw [hφ]
  exact (measurePreserving_add_right volume (φ 0)).comp L.measurePreserving

/-- The `IsometryEquiv` of a `HalfSpaceReflection` preserves Lebesgue measure `volume`. -/
theorem HalfSpaceReflection.measurePreserving (σ : HalfSpaceReflection E) :
    MeasurePreserving σ.toEquiv volume volume :=
  isometryEquiv_measurePreserving σ.toEquiv

/-- Integral splitting over `H₊` for a reflection `σ` (used in the proof of Lemma 2.3). -/
theorem HalfSpaceReflection.lintegral_eq_halfSpace (σ : HalfSpaceReflection E)
    {Φ : E → ℝ≥0∞} (hΦ : Measurable Φ) :
    (∫⁻ y : E, Φ y) = ∫⁻ y in σ.halfSpacePos, (Φ y + Φ (σ.toEquiv y)) := by
  have hmp : MeasurePreserving σ.toEquiv volume volume := σ.measurePreserving
  have hemb : MeasurableEmbedding σ.toEquiv :=
    (Isometry.isClosedEmbedding σ.toEquiv.isometry).measurableEmbedding
  have hpos_neg : σ.halfSpaceNeg = σ.toEquiv '' σ.halfSpacePos := by
    ext y
    simp only [mem_image]
    constructor
    · intro hy
      refine ⟨σ.toEquiv y, ?_, σ.involutive y⟩
      rw [σ.symm_halfSpace, σ.involutive]
      exact hy
    · rintro ⟨x, hx, rfl⟩
      exact (σ.symm_halfSpace x).mp hx
  have hneg_eq : (∫⁻ y in σ.halfSpaceNeg, Φ y) = ∫⁻ y in σ.halfSpacePos, Φ (σ.toEquiv y) := by
    rw [hpos_neg]
    have hpre : σ.toEquiv ⁻¹' (σ.toEquiv '' σ.halfSpacePos) = σ.halfSpacePos :=
      σ.toEquiv.preimage_image σ.halfSpacePos
    calc (∫⁻ y in σ.toEquiv '' σ.halfSpacePos, Φ y)
        = ∫⁻ y in σ.toEquiv ⁻¹' (σ.toEquiv '' σ.halfSpacePos), Φ (σ.toEquiv y) :=
          (hmp.setLIntegral_comp_preimage_emb hemb Φ _).symm
      _ = ∫⁻ y in σ.halfSpacePos, Φ (σ.toEquiv y) := by rw [hpre]
  have hunion : (univ : Set E) = σ.halfSpacePos ∪ (σ.fixedHyperplane ∪ σ.halfSpaceNeg) := by
    ext x
    simp only [mem_univ, mem_union, true_iff]
    rcases σ.partition x with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, h3⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  have hdisj1 : Disjoint σ.halfSpacePos (σ.fixedHyperplane ∪ σ.halfSpaceNeg) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rcases σ.partition x with ⟨_, hn0, hnneg⟩ | ⟨hnpos, _, _⟩ | ⟨hnpos, _, _⟩
    · rcases hx2 with h0 | hneg
      · exact hn0 h0
      · exact hnneg hneg
    · exact hnpos hx1
    · exact hnpos hx1
  have hdisj2 : Disjoint σ.fixedHyperplane σ.halfSpaceNeg := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rcases σ.partition x with ⟨_, hn0, _⟩ | ⟨_, _, hnneg⟩ | ⟨_, hn0, _⟩
    · exact hn0 hx1
    · exact hnneg hx2
    · exact hn0 hx1
  have h0_meas : MeasurableSet σ.fixedHyperplane := by
    have heq : σ.fixedHyperplane = (σ.halfSpacePos ∪ σ.halfSpaceNeg)ᶜ := by
      ext x
      simp only [mem_compl_iff, mem_union]
      rcases σ.partition x with ⟨h1, hn0, _⟩ | ⟨hn1, h2, hn3⟩ | ⟨_, hn0, h3⟩
      · simp [h1, hn0]
      · simp [hn1, h2, hn3]
      · simp [h3, hn0]
    rw [heq]
    exact (σ.measurableSet_halfSpacePos.union σ.measurableSet_halfSpaceNeg).compl
  rw [← setLIntegral_univ, hunion,
    lintegral_union (h0_meas.union σ.measurableSet_halfSpaceNeg) hdisj1,
    lintegral_union σ.measurableSet_halfSpaceNeg hdisj2,
    setLIntegral_measure_zero σ.fixedHyperplane Φ σ.volume_fixedHyperplane, zero_add, hneg_eq,
    ← lintegral_add_left hΦ]

/-- Bochner integral splitting over `H₊` for a reflection `σ`. -/
theorem HalfSpaceReflection.integral_eq_halfSpace (σ : HalfSpaceReflection E)
    {Φ : E → ℝ} (hΦ : Integrable Φ volume) :
    (∫ y : E, Φ y) = ∫ y in σ.halfSpacePos, (Φ y + Φ (σ.toEquiv y)) := by
  have hmp : MeasurePreserving σ.toEquiv volume volume := σ.measurePreserving
  have hemb : MeasurableEmbedding σ.toEquiv :=
    (Isometry.isClosedEmbedding σ.toEquiv.isometry).measurableEmbedding
  have hpos_neg : σ.halfSpaceNeg = σ.toEquiv '' σ.halfSpacePos := by
    ext y
    simp only [mem_image]
    constructor
    · intro hy
      refine ⟨σ.toEquiv y, ?_, σ.involutive y⟩
      rw [σ.symm_halfSpace, σ.involutive]
      exact hy
    · rintro ⟨x, hx, rfl⟩
      exact (σ.symm_halfSpace x).mp hx
  have hneg_eq : (∫ y in σ.halfSpaceNeg, Φ y) = ∫ y in σ.halfSpacePos, Φ (σ.toEquiv y) := by
    rw [hpos_neg]
    have hpre : σ.toEquiv ⁻¹' (σ.toEquiv '' σ.halfSpacePos) = σ.halfSpacePos :=
      σ.toEquiv.preimage_image σ.halfSpacePos
    calc (∫ y in σ.toEquiv '' σ.halfSpacePos, Φ y)
        = ∫ y in σ.toEquiv ⁻¹' (σ.toEquiv '' σ.halfSpacePos), Φ (σ.toEquiv y) :=
          (hmp.setIntegral_preimage_emb hemb Φ _).symm
      _ = ∫ y in σ.halfSpacePos, Φ (σ.toEquiv y) := by rw [hpre]
  have hunion : (univ : Set E) = σ.halfSpacePos ∪ (σ.fixedHyperplane ∪ σ.halfSpaceNeg) := by
    ext x
    simp only [mem_univ, mem_union, true_iff]
    rcases σ.partition x with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, h3⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  have hdisj1 : Disjoint σ.halfSpacePos (σ.fixedHyperplane ∪ σ.halfSpaceNeg) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rcases σ.partition x with ⟨_, hn0, hnneg⟩ | ⟨hnpos, _, _⟩ | ⟨hnpos, _, _⟩
    · rcases hx2 with h0 | hneg
      · exact hn0 h0
      · exact hnneg hneg
    · exact hnpos hx1
    · exact hnpos hx1
  have hdisj2 : Disjoint σ.fixedHyperplane σ.halfSpaceNeg := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rcases σ.partition x with ⟨_, hn0, _⟩ | ⟨_, _, hnneg⟩ | ⟨_, hn0, _⟩
    · exact hn0 hx1
    · exact hnneg hx2
    · exact hn0 hx1
  have h0_meas : MeasurableSet σ.fixedHyperplane := by
    have heq : σ.fixedHyperplane = (σ.halfSpacePos ∪ σ.halfSpaceNeg)ᶜ := by
      ext x
      simp only [mem_compl_iff, mem_union]
      rcases σ.partition x with ⟨h1, hn0, _⟩ | ⟨hn1, h2, hn3⟩ | ⟨_, hn0, h3⟩
      · simp [h1, hn0]
      · simp [hn1, h2, hn3]
      · simp [h3, hn0]
    rw [heq]
    exact (σ.measurableSet_halfSpacePos.union σ.measurableSet_halfSpaceNeg).compl
  have hzero : ∫ x in σ.fixedHyperplane, Φ x = 0 :=
    setIntegral_measure_zero Φ σ.volume_fixedHyperplane
  rw [← setIntegral_univ, hunion,
    setIntegral_union hdisj1 (h0_meas.union σ.measurableSet_halfSpaceNeg)
      hΦ.integrableOn hΦ.integrableOn,
    setIntegral_union hdisj2 σ.measurableSet_halfSpaceNeg
      hΦ.integrableOn hΦ.integrableOn,
    hzero, zero_add, hneg_eq]
  exact (integral_add hΦ.integrableOn (hmp.integrable_comp_of_integrable hΦ).integrableOn).symm

private lemma twoPointRearr_apply_eq (σ : HalfSpaceReflection E) (u : E → ℝ) (x : E) :
    twoPointRearr σ u x = by
      classical
      exact if x ∈ σ.halfSpaceNeg then min (u x) (u (σ.toEquiv x))
        else max (u x) (u (σ.toEquiv x)) :=
  rfl

private lemma exists_reflection_map_lt {x₁ x₂ : E} (hlt : ‖x₁‖ < ‖x₂‖) :
    ∃ σ : HalfSpaceReflection E, x₁ ∈ σ.halfSpacePos ∧ σ.toEquiv x₁ = x₂ := by
  have hv_ne : x₂ - x₁ ≠ 0 := by
    intro h0
    rw [sub_eq_zero.mp h0] at hlt
    exact lt_irrefl _ hlt
  have hv_pos : 0 < ‖x₂ - x₁‖ := norm_pos_iff.mpr hv_ne
  let e : E := ‖x₂ - x₁‖⁻¹ • (x₂ - x₁)
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  let c : ℝ := (‖x₂‖ ^ 2 - ‖x₁‖ ^ 2) / (2 * ‖x₂ - x₁‖)
  have hc : 0 < c := by
    have hnum : 0 < ‖x₂‖ ^ 2 - ‖x₁‖ ^ 2 := by
      have hfac : ‖x₂‖ ^ 2 - ‖x₁‖ ^ 2 = (‖x₂‖ - ‖x₁‖) * (‖x₂‖ + ‖x₁‖) := by ring
      rw [hfac]
      exact mul_pos (sub_pos.mpr hlt) (by linarith [norm_nonneg x₁])
    exact div_pos hnum (by positivity)
  let σ := HalfSpaceReflection.ofUnitVec he hc
  have hinner_diff : ⟪x₂ - x₁, e⟫ = ‖x₂ - x₁‖ := by
    simp only [e, inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ hv_pos.ne', one_mul]
  have hsum : ⟪x₂ + x₁, e⟫ = (‖x₂‖ ^ 2 - ‖x₁‖ ^ 2) / ‖x₂ - x₁‖ := by
    simp only [e, inner_smul_right]
    have hsq : ⟪x₂ + x₁, x₂ - x₁⟫ = ‖x₂‖ ^ 2 - ‖x₁‖ ^ 2 := by
      rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_comm x₁ x₂,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      ring
    rw [hsq, div_eq_inv_mul]
  have h1 : ⟪x₂, e⟫ - ⟪x₁, e⟫ = ‖x₂ - x₁‖ := by rw [← inner_sub_left, hinner_diff]
  have h2 : ⟪x₂, e⟫ + ⟪x₁, e⟫ = 2 * c := by rw [← inner_add_left, hsum]; dsimp only [c]; ring
  refine ⟨σ, ?_, ?_⟩
  · rw [mem_ofUnitVec_halfSpacePos]
    linarith
  · have h2c : 2 * (⟪x₁, e⟫ - c) = -‖x₂ - x₁‖ := by linarith
    rw [ofUnitVec_toEquiv_apply]
    unfold reflectPlaneFun
    rw [h2c]
    dsimp only [e]
    rw [neg_smul, sub_neg_eq_add, smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul, add_sub_cancel]

/-- Any radially nonincreasing function `u : E → ℝ` is invariant under two-point polarization
`u^σ = u` for every reflection `σ` (forward direction of `[c7, Lemma 2.8]`). -/
theorem twoPointRearr_eq_self_of_radial_antitone {u : E → ℝ}
    (hu : ∀ ⦃x y : E⦄, ‖x‖ ≤ ‖y‖ → u y ≤ u x) (σ : HalfSpaceReflection E) (x : E) :
    twoPointRearr σ u x = u x := by
  rw [twoPointRearr_apply_eq]
  rcases σ.partition x with ⟨hpos, _, hnneg⟩ | ⟨_, h0, hnneg⟩ | ⟨_, _, hneg⟩
  · simp only [hnneg, ↓reduceIte, max_eq_left_iff]
    exact hu (σ.norm_lt_reflection hpos).le
  · simp only [hnneg, ↓reduceIte, σ.fixed_on_hyperplane h0, max_self]
  · simp only [hneg, ↓reduceIte, min_eq_left_iff]
    have hpos' : σ.toEquiv x ∈ σ.halfSpacePos := by
      rw [σ.symm_halfSpace, σ.involutive]
      exact hneg
    have hlt := σ.norm_lt_reflection hpos'
    rw [σ.involutive] at hlt
    exact hu hlt.le

/-- Any function invariant under two-point polarization `u^σ = u` for all reflections `σ` is
radially nonincreasing (`‖x₁‖ < ‖x₂‖ → u x₂ ≤ u x₁`). -/
theorem radial_antitone_of_forall_twoPointRearr_eq {u : E → ℝ}
    (hu : ∀ (σ : HalfSpaceReflection E) (x : E), twoPointRearr σ u x = u x)
    {x₁ x₂ : E} (hlt : ‖x₁‖ < ‖x₂‖) :
    u x₂ ≤ u x₁ := by
  classical
  obtain ⟨σ, hx1_pos, hrefl_x1⟩ := exists_reflection_map_lt hlt
  have h_eq := hu σ x₁
  have hx1_nneg : x₁ ∉ σ.halfSpaceNeg := by
    rcases σ.partition x₁ with ⟨_, _, hnneg⟩ | ⟨hnpos, _, _⟩ | ⟨hnpos, _, _⟩
    · exact hnneg
    · exact absurd hx1_pos hnpos
    · exact absurd hx1_pos hnpos
  rw [twoPointRearr_apply_eq, ite_eq_right_iff.mpr (absurd · hx1_nneg), hrefl_x1] at h_eq
  exact (le_max_right (u x₁) (u x₂)).trans_eq h_eq

end ReflectionsAndPolarization

section Lemma23

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- **Lemma 2.3 (non-strict radial monotonicity, extended-real form)**: for a Riesz kernel `j`
(`0 ≤ j` and `AntitoneOn j (Ici 0)`) and a nonnegative measurable radially nonincreasing `h`,
`ν(x) = ∫⁻ y, ENNReal.ofReal (j ‖x - y‖ * h y)` is radial and radially nonincreasing. -/
theorem lintegral_kernel_radial_antitone {j : ℝ → ℝ} (hj : IsRieszKernel j) {h : E → ℝ}
    (hh_meas : Measurable h) (hh_nn : ∀ x : E, 0 ≤ h x)
    (hh_anti : ∀ ⦃x y : E⦄, ‖x‖ ≤ ‖y‖ → h y ≤ h x) {x₁ x₂ : E} (hx : ‖x₁‖ ≤ ‖x₂‖) :
    (∫⁻ y : E, ENNReal.ofReal (j ‖x₂ - y‖ * h y)) ≤
      ∫⁻ y : E, ENNReal.ofReal (j ‖x₁ - y‖ * h y) := by
  have hj_anti : Antitone fun r : ℝ ↦ j (max r 0) := fun a b hab ↦
    hj.2 (le_max_right a 0) (le_max_right b 0) (max_le_max hab le_rfl)
  have hj_meas : Measurable fun r : ℝ ↦ j (max r 0) := hj_anti.measurable
  have hΦ_meas : ∀ x : E, Measurable fun y : E ↦ ENNReal.ofReal (j ‖x - y‖ * h y) := fun x ↦ by
    have h1 : Measurable fun y : E ↦ j ‖x - y‖ := by
      have : (fun y : E ↦ j ‖x - y‖) = fun y : E ↦ j (max ‖x - y‖ 0) :=
        funext fun y ↦ by rw [max_eq_left (norm_nonneg _)]
      rw [this]
      exact hj_meas.comp (measurable_const.sub measurable_id).norm
    exact ENNReal.measurable_ofReal.comp (h1.mul hh_meas)
  rcases eq_or_lt_of_le hx with hnorm_eq | hnorm_lt
  · by_cases hx_eq : x₁ = x₂
    · rw [hx_eq]
    · have hw_ne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx_eq
      have hw_pos : 0 < ‖x₁ - x₂‖ := norm_pos_iff.mpr hw_ne
      let e : E := ‖x₁ - x₂‖⁻¹ • (x₁ - x₂)
      have he : ‖e‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
      let U : E ≃ᵢ E :=
        { toFun := reflectPlaneFun e 0
          invFun := reflectPlaneFun e 0
          left_inv := reflectPlaneFun_involutive he 0
          right_inv := reflectPlaneFun_involutive he 0
          isometry_toFun := Isometry.of_dist_eq (dist_reflectPlaneFun he 0) }
      have hU_x1 : U x₁ = x₂ := by
        have hsq : ⟪x₁ + x₂, x₁ - x₂⟫ = 0 := by
          rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_comm x₂ x₁,
            real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hnorm_eq]
          ring
        have hsum : ⟪x₁, e⟫ + ⟪x₂, e⟫ = 0 := by
          rw [← inner_add_left]
          simp only [e, inner_smul_right, hsq, mul_zero]
        have hdiff : ⟪x₁, e⟫ - ⟪x₂, e⟫ = ‖x₁ - x₂‖ := by
          rw [← inner_sub_left]
          simp only [e, inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
            inv_mul_cancel₀ hw_pos.ne', one_mul]
        have h2 : 2 * (⟪x₁, e⟫ - 0) = ‖x₁ - x₂‖ := by linarith
        change reflectPlaneFun e 0 x₁ = x₂
        unfold reflectPlaneFun
        rw [h2]
        dsimp only [e]
        rw [smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul, sub_sub_cancel]
      have hU_zero : U 0 = 0 := by simp [U, reflectPlaneFun]
      have hmp := isometryEquiv_measurePreserving U
      have hemb : MeasurableEmbedding U :=
        (Isometry.isClosedEmbedding U.isometry).measurableEmbedding
      rw [← hmp.lintegral_comp_emb hemb]
      refine lintegral_mono fun y ↦ ?_
      have hnorm_y : ‖U y‖ = ‖y‖ := by
        simpa only [dist_eq_norm, hU_zero, sub_zero] using U.dist_eq y 0
      have hnorm_diff : ‖x₂ - U y‖ = ‖x₁ - y‖ := by
        rw [← hU_x1]
        simpa only [dist_eq_norm] using U.dist_eq x₁ y
      simp only [hnorm_diff, (hh_anti hnorm_y.le).antisymm (hh_anti hnorm_y.ge)]
      exact le_rfl
  · obtain ⟨σ, hx1_pos, hσ_x1⟩ := exists_reflection_map_lt hnorm_lt
    rw [σ.lintegral_eq_halfSpace (hΦ_meas x₂), σ.lintegral_eq_halfSpace (hΦ_meas x₁)]
    refine setLIntegral_mono' σ.measurableSet_halfSpacePos fun y hy ↦ ?_
    have hy_norm : ‖y‖ ≤ ‖σ.toEquiv y‖ := (σ.norm_lt_reflection hy).le
    have hdiff1 : ‖x₁ - σ.toEquiv y‖ = ‖x₂ - y‖ := by
      rw [← hσ_x1]
      simpa only [dist_eq_norm, σ.involutive] using (σ.toEquiv.dist_eq x₁ (σ.toEquiv y)).symm
    have hdiff2 : ‖x₂ - σ.toEquiv y‖ = ‖x₁ - y‖ := by
      rw [← hσ_x1]
      simpa only [dist_eq_norm] using σ.toEquiv.dist_eq x₁ y
    have hdist_lt : ‖x₁ - y‖ ≤ ‖x₂ - y‖ := by
      rw [← hdiff1]
      exact (σ.norm_sub_lt_of_mem_halfSpacePos hx1_pos hy).le
    have hj_le : j ‖x₂ - y‖ ≤ j ‖x₁ - y‖ := hj.2 (norm_nonneg _) (norm_nonneg _) hdist_lt
    have hh_le : h (σ.toEquiv y) ≤ h y := hh_anti hy_norm
    have hj1_nn : 0 ≤ j ‖x₁ - y‖ := hj.1 _ (norm_nonneg _)
    have hj2_nn : 0 ≤ j ‖x₂ - y‖ := hj.1 _ (norm_nonneg _)
    have hh1_nn : 0 ≤ h y := hh_nn y
    have hh2_nn : 0 ≤ h (σ.toEquiv y) := hh_nn (σ.toEquiv y)
    rw [hdiff2, hdiff1,
      ← ENNReal.ofReal_add (mul_nonneg hj2_nn hh1_nn) (mul_nonneg hj1_nn hh2_nn),
      ← ENNReal.ofReal_add (mul_nonneg hj1_nn hh1_nn) (mul_nonneg hj2_nn hh2_nn)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith

/-- **Lemma 2.3 (Bochner integral form)**: `ν(x) = ∫ y, j ‖x - y‖ * h y` is radial and radially
nonincreasing when integrable. -/
theorem integral_kernel_radial_antitone {j : ℝ → ℝ} (hj : IsRieszKernel j) {h : E → ℝ}
    (hh_meas : Measurable h) (hh_nn : ∀ x : E, 0 ≤ h x)
    (hh_anti : ∀ ⦃x y : E⦄, ‖x‖ ≤ ‖y‖ → h y ≤ h x) {x₁ x₂ : E} (hx : ‖x₁‖ ≤ ‖x₂‖)
    (hint₁ : Integrable (fun y : E ↦ j ‖x₁ - y‖ * h y) volume)
    (hint₂ : Integrable (fun y : E ↦ j ‖x₂ - y‖ * h y) volume) :
    (∫ y : E, j ‖x₂ - y‖ * h y) ≤ ∫ y : E, j ‖x₁ - y‖ * h y := by
  have h1_nn : ∀ y : E, 0 ≤ j ‖x₁ - y‖ * h y := fun y ↦
    mul_nonneg (hj.1 _ (norm_nonneg _)) (hh_nn y)
  have h2_nn : ∀ y : E, 0 ≤ j ‖x₂ - y‖ * h y := fun y ↦
    mul_nonneg (hj.1 _ (norm_nonneg _)) (hh_nn y)
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall h2_nn) hint₂.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (.of_forall h1_nn) hint₁.aestronglyMeasurable]
  have hfin₁ : (∫⁻ y : E, ENNReal.ofReal (j ‖x₁ - y‖ * h y)) ≠ ⊤ :=
    ((hasFiniteIntegral_iff_ofReal (.of_forall h1_nn)).mp hint₁.hasFiniteIntegral).ne
  exact ENNReal.toReal_mono hfin₁ (lintegral_kernel_radial_antitone hj hh_meas hh_nn hh_anti hx)

/-- **Lemma 2.3 (strict radial decrease)**: when `j` is strictly decreasing on `[0, ∞)` and
`h ∈ F_n` (`VanishesAtInfinity h`) is radially nonincreasing and not almost everywhere zero,
`ν(x) = ∫ y, j ‖x - y‖ * h y` is strictly radially decreasing (`‖x₁‖ < ‖x₂‖ → ν(x₂) < ν(x₁)`). -/
theorem integral_kernel_strictRadialAnti [Nontrivial E] {j : ℝ → ℝ} (hj : IsStrictRieszKernel j)
    {h : E → ℝ} (hh_van : VanishesAtInfinity h)
    (hh_anti : ∀ ⦃x y : E⦄, ‖x‖ ≤ ‖y‖ → h y ≤ h x)
    (hh_ne_zero : ¬ (h =ᵐ[volume] 0)) {x₁ x₂ : E} (hx : ‖x₁‖ < ‖x₂‖)
    (hint₁ : Integrable (fun y : E ↦ j ‖x₁ - y‖ * h y) volume)
    (hint₂ : Integrable (fun y : E ↦ j ‖x₂ - y‖ * h y) volume) :
    (∫ y : E, j ‖x₂ - y‖ * h y) < ∫ y : E, j ‖x₁ - y‖ * h y := by
  have hv_ne : x₂ - x₁ ≠ 0 := by
    intro h0; rw [sub_eq_zero.mp h0] at hx; exact lt_irrefl _ hx
  have hv_pos : 0 < ‖x₂ - x₁‖ := norm_pos_iff.mpr hv_ne
  let e : E := ‖x₂ - x₁‖⁻¹ • (x₂ - x₁)
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  let c : ℝ := (‖x₂‖ ^ 2 - ‖x₁‖ ^ 2) / (2 * ‖x₂ - x₁‖)
  have hc : 0 < c := by
    have hnum : 0 < ‖x₂‖ ^ 2 - ‖x₁‖ ^ 2 := by
      have hfac : ‖x₂‖ ^ 2 - ‖x₁‖ ^ 2 = (‖x₂‖ - ‖x₁‖) * (‖x₂‖ + ‖x₁‖) := by ring
      rw [hfac]
      exact mul_pos (sub_pos.mpr hx) (by linarith [norm_nonneg x₁])
    exact div_pos hnum (by positivity)
  let σ := HalfSpaceReflection.ofUnitVec he hc
  have hinner_diff : ⟪x₂ - x₁, e⟫ = ‖x₂ - x₁‖ := by
    simp only [e, inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ hv_pos.ne', one_mul]
  have hsum : ⟪x₂ + x₁, e⟫ = (‖x₂‖ ^ 2 - ‖x₁‖ ^ 2) / ‖x₂ - x₁‖ := by
    simp only [e, inner_smul_right]
    have hsq : ⟪x₂ + x₁, x₂ - x₁⟫ = ‖x₂‖ ^ 2 - ‖x₁‖ ^ 2 := by
      rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_comm x₁ x₂,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      ring
    rw [hsq, div_eq_inv_mul]
  have h1 : ⟪x₂, e⟫ - ⟪x₁, e⟫ = ‖x₂ - x₁‖ := by rw [← inner_sub_left, hinner_diff]
  have h2 : ⟪x₂, e⟫ + ⟪x₁, e⟫ = 2 * c := by rw [← inner_add_left, hsum]; dsimp only [c]; ring
  have hx1_pos : x₁ ∈ σ.halfSpacePos := by
    rw [mem_ofUnitVec_halfSpacePos]; linarith
  have hσ_x1 : σ.toEquiv x₁ = x₂ := by
    have h2c : 2 * (⟪x₁, e⟫ - c) = -‖x₂ - x₁‖ := by linarith
    rw [ofUnitVec_toEquiv_apply]
    unfold reflectPlaneFun
    rw [h2c]
    dsimp only [e]
    rw [neg_smul, sub_neg_eq_add, smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul,
      add_sub_cancel]
  rw [σ.integral_eq_halfSpace hint₂, σ.integral_eq_halfSpace hint₁]
  let f₂ : E → ℝ := fun y ↦ j ‖x₂ - y‖ * h y + j ‖x₂ - σ.toEquiv y‖ * h (σ.toEquiv y)
  let f₁ : E → ℝ := fun y ↦ j ‖x₁ - y‖ * h y + j ‖x₁ - σ.toEquiv y‖ * h (σ.toEquiv y)
  have hf₂_int : IntegrableOn f₂ σ.halfSpacePos volume :=
    hint₂.integrableOn.add (σ.measurePreserving.integrable_comp_of_integrable hint₂).integrableOn
  have hf₁_int : IntegrableOn f₁ σ.halfSpacePos volume :=
    hint₁.integrableOn.add (σ.measurePreserving.integrable_comp_of_integrable hint₁).integrableOn
  have hle_on : ∀ y ∈ σ.halfSpacePos, f₂ y ≤ f₁ y := fun y hy ↦ by
    have hy_norm : ‖y‖ ≤ ‖σ.toEquiv y‖ := (σ.norm_lt_reflection hy).le
    have hdiff1 : ‖x₁ - σ.toEquiv y‖ = ‖x₂ - y‖ := by
      rw [← hσ_x1]
      simpa only [dist_eq_norm, σ.involutive] using (σ.toEquiv.dist_eq x₁ (σ.toEquiv y)).symm
    have hdiff2 : ‖x₂ - σ.toEquiv y‖ = ‖x₁ - y‖ := by
      rw [← hσ_x1]
      simpa only [dist_eq_norm] using σ.toEquiv.dist_eq x₁ y
    have hdist_le : ‖x₁ - y‖ ≤ ‖x₂ - y‖ := by
      rw [← hdiff1]
      exact (σ.norm_sub_lt_of_mem_halfSpacePos hx1_pos hy).le
    have hj_le : j ‖x₂ - y‖ ≤ j ‖x₁ - y‖ :=
      hj.isRieszKernel.2 (norm_nonneg _) (norm_nonneg _) hdist_le
    have hh_le : h (σ.toEquiv y) ≤ h y := hh_anti hy_norm
    dsimp only [f₂, f₁]
    rw [hdiff2, hdiff1]
    nlinarith [hj.1 _ (norm_nonneg (x₁ - y)), hj.1 _ (norm_nonneg (x₂ - y)),
      hh_van.2.1 y, hh_van.2.1 (σ.toEquiv y)]
  -- Find a threshold `t > 0` where `0 < volume {y | t < h y} < ⊤`
  have hex_t : ∃ t : ℝ, 0 < t ∧ 0 < volume {y : E | t < h y} := by
    by_contra! hall
    apply hh_ne_zero
    have hnull : volume {y : E | 0 < h y} = 0 := by
      have hunion : {y : E | 0 < h y} = ⋃ n : ℕ, {y : E | (1 / (n + 1 : ℝ)) < h y} := by
        ext y
        simp only [mem_ofPred_eq, mem_iUnion]
        exact ⟨fun hy ↦ exists_nat_one_div_lt hy, fun ⟨n, hn⟩ ↦ lt_trans (by positivity) hn⟩
      rw [hunion]
      exact measure_iUnion_null fun n ↦ le_antisymm (hall _ (by positivity)) zero_le
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun y hy ↦ ?_) hnull
    simp only [Pi.zero_apply, mem_ofPred_eq] at hy ⊢
    exact lt_of_le_of_ne (hh_van.2.1 y) (Ne.symm hy)
  obtain ⟨t, ht_pos, hvol_pos⟩ := hex_t
  -- Choose a jump/decay radius `R₁ > 0` for `{y | t < h y}`
  let S : Set ℝ := {r : ℝ | 0 ≤ r ∧ ∀ y : E, ‖y‖ ≤ r → t < h y}
  have hS_ne : S.Nonempty := by
    have hdiff_pos : 0 < volume ({y : E | t < h y} \ {0}) := by
      rw [measure_sdiff_null (measure_singleton (0 : E))]
      exact hvol_pos
    obtain ⟨y₀, hy₀, _⟩ := nonempty_of_measure_ne_zero hdiff_pos.ne'
    refine ⟨‖y₀‖, norm_nonneg y₀, fun y hy ↦ ?_⟩
    exact lt_of_lt_of_le hy₀ (hh_anti hy)
  have hS_bdd : BddAbove S := by
    by_contra hnbdd
    rw [not_bddAbove_iff] at hnbdd
    have huniv : {y : E | t < h y} = univ := by
      ext y
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      obtain ⟨r, hrS, hlt_r⟩ := hnbdd ‖y‖
      exact hrS.2 y hlt_r.le
    have hfin := hh_van.2.2 t ht_pos
    rw [huniv, measure_univ_of_isAddLeftInvariant] at hfin
    exact lt_irrefl ⊤ hfin
  let R₁ : ℝ := sSup S
  have hR₁_pos : 0 < R₁ := by
    have hdiff_pos : 0 < volume ({y : E | t < h y} \ {0}) := by
      rw [measure_sdiff_null (measure_singleton (0 : E))]
      exact hvol_pos
    obtain ⟨y₀, hy₀, hy₀_ne⟩ := nonempty_of_measure_ne_zero hdiff_pos.ne'
    have hmem : ‖y₀‖ ∈ S := ⟨norm_nonneg y₀, fun y hy ↦ lt_of_lt_of_le hy₀ (hh_anti hy)⟩
    exact (norm_pos_iff.mpr hy₀_ne).trans_le (le_csSup hS_bdd hmem)
  -- Construct an open ball `U` inside `σ.halfSpacePos` where `f₂ y < f₁ y`
  let δ : ℝ := min (R₁ / 4) (c / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ_le_R : δ ≤ R₁ / 4 := min_le_left _ _
  have hδ_le_c : δ ≤ c / 2 := min_le_right _ _
  let y₀ : E := (-(R₁ - δ)) • e
  have hy₀_inner : ⟪y₀, e⟫ = -(R₁ - δ) := by
    simp only [y₀, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, he]
    ring
  have hy₀_norm : ‖y₀‖ = R₁ - δ := by
    have hnonpos : -(R₁ - δ) ≤ 0 := by linarith
    rw [norm_smul, Real.norm_of_nonpos hnonpos, neg_neg, he, mul_one]
  have hy₀_refl_norm : ‖σ.toEquiv y₀‖ = 2 * c + R₁ - δ := by
    have hrefl : reflectPlaneFun e c y₀ = (2 * c + R₁ - δ) • e := by
      change y₀ - (2 * (⟪y₀, e⟫ - c)) • e = (2 * c + R₁ - δ) • e
      rw [hy₀_inner]
      dsimp only [y₀]
      module
    have hnonneg : 0 ≤ 2 * c + R₁ - δ := by linarith
    rw [ofUnitVec_toEquiv_apply, hrefl, norm_smul, Real.norm_of_nonneg hnonneg, he, mul_one]
  have hnot_mem : R₁ + δ / 2 ∉ S := fun hm ↦ by linarith [le_csSup hS_bdd hm]
  have hex_out : ∃ r_out : ℝ, R₁ < r_out ∧ r_out < 2 * c + R₁ - δ ∧
      ∀ z : E, r_out ≤ ‖z‖ → h z ≤ t := by
    refine ⟨R₁ + δ / 2, by linarith, by linarith, fun z hz ↦ ?_⟩
    have hnot_all : ¬ ∀ w : E, ‖w‖ ≤ R₁ + δ / 2 → t < h w := fun hall ↦
      hnot_mem ⟨by linarith, hall⟩
    push Not at hnot_all
    obtain ⟨w, hw_norm, hw_le⟩ := hnot_all
    exact (hh_anti (hw_norm.trans hz)).trans hw_le
  obtain ⟨r_out, hr_out_gt, hr_out_lt, h_out⟩ := hex_out
  let U : Set E :=
    σ.halfSpacePos ∩ (Metric.ball 0 (R₁ - δ / 2) ∩ {y : E | r_out < ‖σ.toEquiv y‖})
  have hU_open : IsOpen U := by
    change IsOpen ({x : E | ⟪x, e⟫ < c} ∩
      (Metric.ball 0 (R₁ - δ / 2) ∩ {y : E | r_out < ‖σ.toEquiv y‖}))
    refine IsOpen.inter ?_ (IsOpen.inter Metric.isOpen_ball ?_)
    · exact isOpen_lt (continuous_id.inner continuous_const) continuous_const
    · exact isOpen_lt continuous_const (continuous_norm.comp σ.toEquiv.continuous)
  have hy₀_mem_U : y₀ ∈ U := by
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_ofUnitVec_halfSpacePos, hy₀_inner]; linarith
    · rw [Metric.mem_ball, dist_zero_right, hy₀_norm]; linarith
    · simp only [mem_ofPred_eq, hy₀_refl_norm]; exact hr_out_lt
  have hU_sub : U ⊆ σ.halfSpacePos := inter_subset_left
  have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨y₀, hy₀_mem_U⟩
  have hlt_on_U : ∀ y ∈ U, f₂ y < f₁ y := fun y hy ↦ by
    rcases hy with ⟨hy_pos, hy_ball, hy_refl⟩
    rw [Metric.mem_ball, dist_zero_right] at hy_ball
    simp only [mem_ofPred_eq] at hy_refl
    obtain ⟨r_in, hr_in_S, hr_in_gt⟩ := exists_lt_of_lt_csSup hS_ne (by linarith : R₁ - δ / 2 < R₁)
    have hhy_gt : t < h y := hr_in_S.2 y (hy_ball.trans hr_in_gt).le
    have hhσ_le : h (σ.toEquiv y) ≤ t := h_out (σ.toEquiv y) hy_refl.le
    have hh_strict : h (σ.toEquiv y) < h y := hhσ_le.trans_lt hhy_gt
    have hdiff1 : ‖x₁ - σ.toEquiv y‖ = ‖x₂ - y‖ := by
      rw [← hσ_x1]
      simpa only [dist_eq_norm, σ.involutive] using (σ.toEquiv.dist_eq x₁ (σ.toEquiv y)).symm
    have hdiff2 : ‖x₂ - σ.toEquiv y‖ = ‖x₁ - y‖ := by
      rw [← hσ_x1]
      simpa only [dist_eq_norm] using σ.toEquiv.dist_eq x₁ y
    have hdist_lt : ‖x₁ - y‖ < ‖x₂ - y‖ := by
      rw [← hdiff1]
      exact σ.norm_sub_lt_of_mem_halfSpacePos hx1_pos hy_pos
    have hj_strict : j ‖x₂ - y‖ < j ‖x₁ - y‖ := hj.2 (norm_nonneg _) (norm_nonneg _) hdist_lt
    dsimp only [f₂, f₁]
    rw [hdiff2, hdiff1]
    nlinarith [hh_van.2.1 (σ.toEquiv y)]
  have hU_meas : MeasurableSet U := hU_open.measurableSet
  have hsplit : σ.halfSpacePos = U ∪ (σ.halfSpacePos \ U) := (union_sdiff_cancel hU_sub).symm
  rw [hsplit,
    setIntegral_union disjoint_sdiff_self_right (σ.measurableSet_halfSpacePos.diff hU_meas)
      (hf₂_int.mono_set hU_sub) (hf₂_int.mono_set sdiff_subset),
    setIntegral_union disjoint_sdiff_self_right (σ.measurableSet_halfSpacePos.diff hU_meas)
      (hf₁_int.mono_set hU_sub) (hf₁_int.mono_set sdiff_subset)]
  refine add_lt_add_of_lt_of_le ?_ ?_
  · rw [← sub_pos, ← integral_sub (hf₁_int.mono_set hU_sub) (hf₂_int.mono_set hU_sub),
      setIntegral_pos_iff_support_of_nonneg_ae]
    · exact hU_pos.trans_le
        (measure_mono fun y hy ↦ ⟨sub_ne_zero.mpr (hlt_on_U y hy).ne', hy⟩)
    · rw [Pi.zero_def, Filter.EventuallyLE, ae_restrict_iff' hU_meas]
      exact .of_forall fun y hy ↦ sub_nonneg.mpr (hle_on y (hU_sub hy))
    · exact (hf₁_int.mono_set hU_sub).sub (hf₂_int.mono_set hU_sub)
  · exact setIntegral_mono_on (hf₂_int.mono_set sdiff_subset) (hf₁_int.mono_set sdiff_subset)
      (σ.measurableSet_halfSpacePos.diff hU_meas) fun y hy ↦ hle_on y hy.1

end Lemma23

end Papers.arxiv_0903_2821
