module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhang Shifang, Zhong Huaijie, Wu Junde,
   "Spectra of Upper-triangular Operator Matrix", arXiv:0906.5055,
   https://arxiv.org/abs/0906.5055. Original paper copyright (c) 2009 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0906_5055.Defs
public import Papers.arxiv_0906_5055.DrazinAscentDescent
public import Papers.arxiv_0906_5055.PolynomialHullAndHoles
public import Papers.arxiv_0906_5055.SVEPAndPoles
public import Papers.arxiv_0906_5055.SemiFredholmBlocks
public import Papers.arxiv_0906_5055.SpectraStructure

import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Filling-in-Hole Problems for Upper-Triangular Operator Matrices (Section 4, Part I)

Formalization of Equations (10)–(12) and Theorem 4.1 under standard Lean axioms.

## Source correspondence (`main.tex` §1 & §4)

* Filled-hull boundary equality without closedness of `K`: `filledHull_eq_of_frontier_subset`.
* Equation (10) (`main.tex:344-360, 906-911`): `hasFillingInHole_spec`,
  `hasFillingInHole_essentialSpec`, `hasFillingInHole_weylSpec`, `hasFillingInHole_browderSpec`,
  `hasFillingInHole_drazinSpec`.
* Equation (11) (`main.tex:364-368`): `hasGeneralizedFillingInHole_approxPointSpec`,
  `hasGeneralizedFillingInHole_upperSemiFredholmSpec`,
  `hasGeneralizedFillingInHole_lowerSemiFredholmSpec`,
  `hasGeneralizedFillingInHole_upperSemiBrowderSpec`,
  `hasGeneralizedFillingInHole_lowerSemiBrowderSpec`.
* Equation (12) (`main.tex:379-380`): `hasConvexFillingInHole_semiRegularSpec`.
* Theorem 4.1 (`main.tex:918-1001`): `theorem4_1_i`, `theorem4_1_ii`, `theorem4_1_tfae`,
  `theorem4_1`.
-/

namespace Papers.arxiv_0906_5055

open ContinuousLinearMap Set Submodule Module.End Filter
open scoped Topology

public noncomputable section

/-! ### 0. Topological and Spectral Helpers -/

section TopologicalHelpers

/-- If $K \subseteq L \subseteq \mathbb{C}$ with $L$ compact and $\partial L \subseteq K$, then
`TauCeti.filledHull K = TauCeti.filledHull L`, without assuming $K$ is closed. -/
theorem filledHull_eq_of_frontier_subset {K L : Set ℂ} (hL : IsCompact L) (hKL : K ⊆ L)
    (hfr : frontier L ⊆ K) : TauCeti.filledHull K = TauCeti.filledHull L := by
  refine Subset.antisymm (TauCeti.filledHull_mono hKL) fun z hzL ↦ ?_
  by_contra hzK
  have hUnbdd : ¬ Bornology.IsBounded (connectedComponentIn Kᶜ z) := by
    rwa [TauCeti.mem_filledHull_iff] at hzK
  have hzKc : z ∈ Kᶜ := fun hz ↦ hzK (TauCeti.subset_filledHull hz)
  have hsub : connectedComponentIn Kᶜ z ⊆ interior L ∪ (closure L)ᶜ := by
    intro w hw
    have hwK : w ∉ K := connectedComponentIn_subset Kᶜ z hw
    by_cases hwcl : w ∈ closure L
    · left
      by_contra hwnint
      exact hwK (hfr ⟨hwcl, hwnint⟩)
    · exact Or.inr hwcl
  have hdisj : Disjoint (interior L) (closure L)ᶜ :=
    disjoint_compl_right.mono_left (interior_subset.trans subset_closure)
  have hne : (connectedComponentIn Kᶜ z ∩ (closure L)ᶜ).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsubCl : connectedComponentIn Kᶜ z ⊆ closure L := fun w hw ↦ by
      by_contra hwcl
      exact Set.eq_empty_iff_forall_notMem.mp hemp w ⟨hw, hwcl⟩
    exact hUnbdd (hL.isBounded.closure.subset hsubCl)
  have hsubCompl : connectedComponentIn Kᶜ z ⊆ (closure L)ᶜ :=
    isPreconnected_connectedComponentIn.subset_right_of_subset_union isOpen_interior
      isClosed_closure.isOpen_compl hdisj hsub hne
  have hsubLc : connectedComponentIn Kᶜ z ⊆ Lᶜ :=
    hsubCompl.trans (compl_subset_compl.mpr subset_closure)
  have hcc : connectedComponentIn Kᶜ z ⊆ connectedComponentIn Lᶜ z :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hzKc)
      hsubLc
  rw [TauCeti.mem_filledHull_iff] at hzL
  exact hUnbdd (hzL.subset hcc)

/-- Congruence of `Complex.polynomialHull` under set unions. -/
lemma polynomialHull_union_congr {A₁ A₂ B₁ B₂ : Set ℂ}
    (hA : Complex.polynomialHull A₁ = Complex.polynomialHull A₂)
    (hB : Complex.polynomialHull B₁ = Complex.polynomialHull B₂) :
    Complex.polynomialHull (A₁ ∪ B₁) = Complex.polynomialHull (A₂ ∪ B₂) := by
  refine Subset.antisymm ?_ ?_
  · have hsub : A₁ ∪ B₁ ⊆ Complex.polynomialHull (A₂ ∪ B₂) :=
      union_subset
        ((Complex.subset_polynomialHull A₁).trans
          (hA ▸ Complex.polynomialHull_mono subset_union_left))
        ((Complex.subset_polynomialHull B₁).trans
          (hB ▸ Complex.polynomialHull_mono subset_union_right))
    exact (Complex.polynomialHull_mono hsub).trans (polynomialHull_polynomialHull _).subset
  · have hsub : A₂ ∪ B₂ ⊆ Complex.polynomialHull (A₁ ∪ B₁) :=
      union_subset
        ((Complex.subset_polynomialHull A₂).trans
          (hA.symm ▸ Complex.polynomialHull_mono subset_union_left))
        ((Complex.subset_polynomialHull B₂).trans
          (hB.symm ▸ Complex.polynomialHull_mono subset_union_right))
    exact (Complex.polynomialHull_mono hsub).trans (polynomialHull_polynomialHull _).subset

/-- Transfer `HasGeneralizedFillingInHole` from a compact superset whose frontier lies in `SM`. -/
lemma hasGeneralizedFillingInHole_of_frontier_subset {SA SB SM LA LB LM : Set ℂ}
    (hMsub : SM ⊆ SA ∪ SB) (hA : SA ⊆ LA) (hB : SB ⊆ LB) (hM : SM ⊆ LM)
    (hLM_comp : IsCompact LM) (hfr : frontier LM ⊆ SM) (hL : HasFillingInHole LA LB LM) :
    HasGeneralizedFillingInHole SA SB SM := by
  rw [hasGeneralizedFillingInHole_iff, fillingDefect_def]
  rw [hasFillingInHole_iff] at hL
  refine ⟨(Set.union_sdiff_cancel hMsub).symm, fun z ⟨hzU, hzM⟩ ↦ ?_⟩
  rw [mem_holes_iff, filledHull_eq_of_frontier_subset hLM_comp hM hfr]
  refine ⟨?_, hzM⟩
  have hzL : z ∈ LA ∪ LB := Set.union_subset_union hA hB hzU
  rw [hL.1] at hzL
  rcases hzL with h1 | h2
  · exact TauCeti.subset_filledHull h1
  · exact (mem_holes_iff.mp ((isUnionOfHoles_iff.mp hL.2.1).1 h2)).1

private lemma isPreconnected_punctured_ball (μ : ℂ) {ε : ℝ} (_hε : 0 < ε) :
    IsPreconnected (Metric.ball μ ε \ {μ}) := by
  intro u v hu hv hsub ⟨x, hx, hxu⟩ ⟨y, hy, hyv⟩
  have hxne : x - μ ≠ 0 := sub_ne_zero.mpr hx.2
  have hyne : y - μ ≠ 0 := sub_ne_zero.mpr hy.2
  have hxpos : 0 < ‖x - μ‖ := norm_pos_iff.mpr hxne
  have hypos : 0 < ‖y - μ‖ := norm_pos_iff.mpr hyne
  have hxlt : ‖x - μ‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hx.1
  have hylt : ‖y - μ‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hy.1
  let r : unitInterval → ℝ := fun t ↦ (1 - (t : ℝ)) * ‖x - μ‖ + (t : ℝ) * ‖y - μ‖
  let θ : unitInterval → ℝ := fun t ↦
    (1 - (t : ℝ)) * Complex.arg (x - μ) + (t : ℝ) * Complex.arg (y - μ)
  let γ : unitInterval → ℂ := fun t ↦ μ + (r t : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I)
  have hcont_r : Continuous r := by fun_prop
  have hcont_θ : Continuous θ := by fun_prop
  have hcont_γ : Continuous γ := by fun_prop
  have hr_pos : ∀ t : unitInterval, 0 < r t := by
    intro t
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    by_cases h0 : (t : ℝ) = 0
    · simp [r, h0, hxpos]
    · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm h0)
      have h1 : 0 ≤ (1 - (t : ℝ)) * ‖x - μ‖ := mul_nonneg (by linarith) hxpos.le
      have h2 : 0 < (t : ℝ) * ‖y - μ‖ := mul_pos htpos hypos
      linarith
  have hr_lt : ∀ t : unitInterval, r t < ε := by
    intro t
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    dsimp [r]
    by_cases h1 : (t : ℝ) = 1
    · simp [h1, hylt]
    · have h1pos : 0 < 1 - (t : ℝ) := by linarith [lt_of_le_of_ne ht1 h1]
      have ha : (1 - (t : ℝ)) * ‖x - μ‖ < (1 - (t : ℝ)) * ε :=
        mul_lt_mul_of_pos_left hxlt h1pos
      have hb : (t : ℝ) * ‖y - μ‖ ≤ (t : ℝ) * ε := mul_le_mul_of_nonneg_left hylt.le ht0
      linarith
  have hγ_mem : ∀ t : unitInterval, γ t ∈ Metric.ball μ ε \ {μ} := by
    intro t
    have hnorm : ‖γ t - μ‖ = r t := by
      simp only [γ, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hr_pos t), Complex.norm_exp_ofReal_mul_I, mul_one]
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, hnorm]
      exact hr_lt t
    · intro heq
      have h0 : ‖γ t - μ‖ = 0 := by rw [heq, sub_self, norm_zero]
      linarith [hr_pos t]
  have hγ0 : γ 0 = x := by
    simp only [γ, r, θ, Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
    rw [Complex.norm_mul_exp_arg_mul_I (x - μ), add_sub_cancel]
  have hγ1 : γ 1 = y := by
    simp only [γ, r, θ, Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
    rw [Complex.norm_mul_exp_arg_mul_I (y - μ), add_sub_cancel]
  obtain ⟨t, _, ht⟩ := isPreconnected_univ (γ ⁻¹' u) (γ ⁻¹' v) (hu.preimage hcont_γ)
    (hv.preimage hcont_γ) (fun t _ ↦ hsub (hγ_mem t)) ⟨0, trivial, by simp [hγ0, hxu]⟩
    ⟨1, trivial, by simp [hγ1, hyv]⟩
  exact ⟨γ t, hγ_mem t, ht⟩

end TopologicalHelpers

/-! ### 1. Operator Perturbation Helpers and Equations (10), (11), (12) -/

section Equations10To12

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

omit [CompleteSpace X] in
/-- Precomposition commutes with subtracting a scalar multiple of the identity. -/
lemma precomp_sub_smul_id (T : X →L[ℂ] X) (μ : ℂ) :
    (precomp ℂ (T - μ • ContinuousLinearMap.id ℂ X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) =
      (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) -
        μ • ContinuousLinearMap.id ℂ (StrongDual ℂ X) := by
  ext φ x
  simp

private lemma isFredholm_and_index_zero_of_isUpperSemiFredholm_of_extendedIndex_eq_zero
    {T : X →L[ℂ] X} (hu : T.IsUpperSemiFredholm) (hidx : T.extendedIndex = 0) :
    T.IsFredholm ∧ T.index = 0 := by
  have hcoker : T.range.CoFG := by
    by_contra hnc
    have hbot : T.extendedIndex = ⊥ := (ContinuousLinearMap.extendedIndex_eq_bot_iff T).mpr
      ⟨hu.finite_ker, hnc⟩
    rw [hbot] at hidx
    exact EReal.bot_ne_zero hidx
  have hfred : T.IsFredholm :=
    (ContinuousLinearMap.isFredholm_iff_isUpperSemiFredholm_and_hasClosedFiniteCoker T).mpr
      ⟨hu, .of_cofg_range T hcoker⟩
  have hreal : ((T.index : ℝ) : EReal) = 0 := by
    rw [← ContinuousLinearMap.extendedIndex_of_isFredholm hfred, hidx]
  have hi : T.index = 0 := by
    have : (T.index : ℝ) = 0 := EReal.coe_eq_zero.mp hreal
    exact_mod_cast this
  exact ⟨hfred, hi⟩

private lemma isUnit_of_injective_of_isFredholm_of_index_zero {T : X →L[ℂ] X}
    (hinj : Function.Injective T) (hfred : T.IsFredholm) (hi : T.index = 0) : IsUnit T := by
  rw [isUnit_iff_bijective]
  refine ⟨hinj, ?_⟩
  have : FiniteDimensional ℂ T.ker := hfred.isUpperSemiFredholm.finite_ker
  have : FiniteDimensional ℂ (X ⧸ T.range) := hfred.isLowerSemiFredholm.finite_coker
  have hker : T.ker = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  have hn : Module.finrank ℂ T.ker = 0 := by rw [hker, finrank_bot]
  have hd : Module.finrank ℂ (X ⧸ T.range) = 0 := by
    have hdef : T.index = (Module.finrank ℂ T.ker : ℤ) - (Module.finrank ℂ (X ⧸ T.range) : ℤ) := by
      rw [ContinuousLinearMap.index_def, LinearMap.index_eq_toNat_nullity_sub_toNat_deficiency,
        LinearMap.toNat_nullity_eq_finrank, LinearMap.toNat_deficiency_eq_finrank]
    omega
  have hsub : Subsingleton (X ⧸ T.range) := Module.finrank_zero_iff.mp hd
  intro y
  have hq : Submodule.Quotient.mk (p := T.range) y = 0 := Subsingleton.elim _ _
  exact (Submodule.Quotient.mk_eq_zero T.range).mp hq

private lemma isUnit_of_surjective_of_isFredholm_of_index_zero {T : X →L[ℂ] X}
    (hsurj : Function.Surjective T) (hfred : T.IsFredholm) (hi : T.index = 0) : IsUnit T := by
  rw [isUnit_iff_bijective]
  refine ⟨?_, hsurj⟩
  have : FiniteDimensional ℂ T.ker := hfred.isUpperSemiFredholm.finite_ker
  have : FiniteDimensional ℂ (X ⧸ T.range) := hfred.isLowerSemiFredholm.finite_coker
  have hran : T.range = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hsub : Subsingleton (X ⧸ T.range) := by
    rw [hran]
    infer_instance
  have hd : Module.finrank ℂ (X ⧸ T.range) = 0 := Module.finrank_zero_of_subsingleton
  have hn : Module.finrank ℂ T.ker = 0 := by
    have hdef : T.index = (Module.finrank ℂ T.ker : ℤ) - (Module.finrank ℂ (X ⧸ T.range) : ℤ) := by
      rw [ContinuousLinearMap.index_def, LinearMap.index_eq_toNat_nullity_sub_toNat_deficiency,
        LinearMap.toNat_nullity_eq_finrank, LinearMap.toNat_deficiency_eq_finrank]
    omega
  have hker_sub : Subsingleton T.ker := Module.finrank_zero_iff.mp hn
  have hker : T.ker = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : T.ker) 0)
  exact LinearMap.ker_eq_bot.mp hker

private lemma isUnit_of_isUpperSemiFredholm_of_injective_of_extendedIndex_eq_zero {T : X →L[ℂ] X}
    (hu : T.IsUpperSemiFredholm) (hinj : Function.Injective T) (hidx : T.extendedIndex = 0) :
    IsUnit T := by
  obtain ⟨hfred, hi⟩ :=
    isFredholm_and_index_zero_of_isUpperSemiFredholm_of_extendedIndex_eq_zero hu hidx
  exact isUnit_of_injective_of_isFredholm_of_index_zero hinj hfred hi

omit [CompleteSpace X] in
/-- A Weyl operator has extended Fredholm index zero. -/
lemma extendedIndex_eq_zero_of_isWeyl {T : X →L[ℂ] X} (hw : T.IsWeyl) :
    T.extendedIndex = 0 := by
  rw [ContinuousLinearMap.extendedIndex_of_isFredholm hw.isFredholm, hw.index_eq_zero]
  simp

private lemma isUnit_of_isDrazinInvertible_of_injective {T : X →L[ℂ] X}
    (hd : IsDrazinInvertible T) (hinj : Function.Injective T) : IsUnit T := by
  obtain ⟨hasc, hdsc⟩ :=
    ContinuousLinearMap.isDrazinInvertible_iff_hasFiniteAscent_and_hasFiniteDescent.mp hd
  have hasc0 : ascent T.toLinearMap = 0 :=
    (ascent_eq_zero_iff _).mpr (LinearMap.ker_eq_bot.mpr hinj)
  have hdsc0 : descent T.toLinearMap = 0 :=
    (ascent_eq_descent hasc hdsc).symm.trans hasc0
  exact isUnit_iff_bijective.mpr
    ⟨hinj, LinearMap.range_eq_top.mp ((descent_eq_zero_iff _).mp hdsc0)⟩

private lemma exists_punctured_ball_disjoint_spec_of_notMem_drazinSpec {T : X →L[ℂ] X} {μ : ℂ}
    (hμ : μ ∉ drazinSpec T) :
    ∃ ε > 0, ∀ ν ∈ Metric.ball μ ε, ν ≠ μ → IsUnit (T - ν • ContinuousLinearMap.id ℂ X) := by
  rw [mem_drazinSpec_iff, not_not] at hμ
  obtain ⟨ε, hε, hball⟩ := hμ.isGeneralizedDrazinInvertible.exists_isUnit_smul_sub
  refine ⟨ε, hε, fun ν hν hne ↦ ?_⟩
  have hc_pos : 0 < ‖ν - μ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hc_lt : ‖ν - μ‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hν
  have hu := hball (ν - μ) hc_pos hc_lt
  have heq : (ν - μ) • (1 : X →L[ℂ] X) - (T - μ • ContinuousLinearMap.id ℂ X) =
      -(T - ν • ContinuousLinearMap.id ℂ X) := by
    ext x; simp [sub_smul]
  rw [heq, IsUnit.neg_iff] at hu
  exact hu

omit [CompleteSpace X] in
private lemma norm_sub_smul_id_le (T : X →L[ℂ] X) (μ ν : ℂ) :
    ‖(T - ν • ContinuousLinearMap.id ℂ X) - (T - μ • ContinuousLinearMap.id ℂ X)‖ ≤ ‖μ - ν‖ := by
  have heq : (T - ν • ContinuousLinearMap.id ℂ X) - (T - μ • ContinuousLinearMap.id ℂ X) =
      (μ - ν) • ContinuousLinearMap.id ℂ X := by
    ext x; simp [sub_smul]
  rw [heq, norm_smul]
  calc ‖μ - ν‖ * ‖ContinuousLinearMap.id ℂ X‖
      ≤ ‖μ - ν‖ * 1 := mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le) (norm_nonneg _)
    _ = ‖μ - ν‖ := mul_one _

omit [CompleteSpace X] in
/-- A Fredholm operator of index zero with finite ascent is Browder. -/
lemma isBrowder_of_isFredholm_of_index_zero_of_hasFiniteAscent {T : X →L[ℂ] X}
    (hfred : T.IsFredholm) (hi : T.index = 0) (hasc : HasFiniteAscent T.toLinearMap) :
    T.IsBrowder := by
  have hnull_lt : T.nullity < ⊤ := (ContinuousLinearMap.nullity_lt_top_iff T).mpr hfred.finite_ker
  have hf : T.toLinearMap.IsFredholmLinearMap :=
    (LinearMap.isFredholmLinearMap_iff _).mpr
      ⟨(LinearMap.hasFiniteKernel_iff _).mpr hfred.finite_ker,
        (LinearMap.hasFiniteCokernel_iff _).mpr hfred.finite_coker⟩
  have hdef_eq : T.deficiency = T.nullity := by
    rw [ContinuousLinearMap.index_def] at hi
    rw [ContinuousLinearMap.deficiency_def, ContinuousLinearMap.nullity_def]
    exact (hf.index_eq_zero_iff.mp hi).symm
  have hdsc : HasFiniteDescent T.toLinearMap :=
    (descent_lt_top_iff _).mp
      ((lemma2_8_iv hdef_eq hnull_lt (Or.inl hasc)).symm ▸ (ascent_lt_top_iff _).mpr hasc)
  exact ContinuousLinearMap.isBrowder_iff.mpr ⟨hfred, hasc, hdsc⟩

omit [CompleteSpace X] in
/-- A Fredholm operator of index zero with finite descent is Browder. -/
lemma isBrowder_of_isFredholm_of_index_zero_of_hasFiniteDescent {T : X →L[ℂ] X}
    (hfred : T.IsFredholm) (hi : T.index = 0) (hdsc : HasFiniteDescent T.toLinearMap) :
    T.IsBrowder := by
  have hnull_lt : T.nullity < ⊤ := (ContinuousLinearMap.nullity_lt_top_iff T).mpr hfred.finite_ker
  have hf : T.toLinearMap.IsFredholmLinearMap :=
    (LinearMap.isFredholmLinearMap_iff _).mpr
      ⟨(LinearMap.hasFiniteKernel_iff _).mpr hfred.finite_ker,
        (LinearMap.hasFiniteCokernel_iff _).mpr hfred.finite_coker⟩
  have hdef_eq : T.deficiency = T.nullity := by
    rw [ContinuousLinearMap.index_def] at hi
    rw [ContinuousLinearMap.deficiency_def, ContinuousLinearMap.nullity_def]
    exact (hf.index_eq_zero_iff.mp hi).symm
  have hasc : HasFiniteAscent T.toLinearMap :=
    (ascent_lt_top_iff _).mp
      ((lemma2_8_iv hdef_eq hnull_lt (Or.inr hdsc)) ▸ (descent_lt_top_iff _).mpr hdsc)
  exact ContinuousLinearMap.isBrowder_iff.mpr ⟨hfred, hasc, hdsc⟩

/-- **Equation (10)** for the spectrum $\sigma$ (`main.tex:344-347, 906-911`):
$\sigma(A) \cup \sigma(B) = \sigma(M_C) \cup W_\sigma(A, B, C)$ where $W_\sigma(A, B, C)$ is a
union of holes in $\sigma(M_C)$ contained in $\sigma(A) \cap \sigma(B)$. -/
theorem hasFillingInHole_spec (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    HasFillingInHole (spec A) (spec B) (spec (upperTriangularBlock A B C)) := by
  rw [hasFillingInHole_iff, fillingDefect_def]
  set M := upperTriangularBlock A B C
  have hMsub : spec M ⊆ spec A ∪ spec B := spec_upperTriangularBlock_subset A B C
  have heq : spec A ∪ spec B = spec M ∪ (spec A ∪ spec B) \ spec M :=
    (Set.union_sdiff_cancel hMsub).symm
  have hinter : (spec A ∪ spec B) \ spec M ⊆ spec A ∩ spec B := by
    intro μ ⟨hU, hM⟩
    rw [mem_spec_iff, not_not, upperTriangularBlock_sub_smul_id] at hM
    refine ⟨mem_spec_iff.mpr fun hA ↦ ?_, mem_spec_iff.mpr fun hB ↦ ?_⟩
    · exact hU.elim (fun h ↦ (mem_spec_iff.mp h) hA) fun hB ↦
        (mem_spec_iff.mp hB) ((lemma2_4_i _ _ C).2.1 hA hM)
    · exact hU.elim (fun hA ↦ (mem_spec_iff.mp hA) ((lemma2_4_i _ _ C).2.2 hB hM)) fun h ↦
        (mem_spec_iff.mp h) hB
  refine ⟨heq, isUnionOfHoles_of_isOpen_of_isClosed_union disjoint_sdiff_self_left ?_ ?_ ?_, hinter⟩
  · rw [Metric.isOpen_iff]
    intro μ hμ
    have hμA : μ ∈ spec A := (hinter hμ).1
    have hμM : μ ∉ spec M := hμ.2
    have hMunit : IsUnit (upperTriangularBlock (A - μ • ContinuousLinearMap.id ℂ X)
        (B - μ • ContinuousLinearMap.id ℂ Y) C) := by
      rwa [mem_spec_iff, not_not, upperTriangularBlock_sub_smul_id] at hμM
    have hAleft : (A - μ • ContinuousLinearMap.id ℂ X).HasLeftInverse :=
      (hasLeftInverse_and_hasRightInverse_of_isUnit_upperTriangularBlock hMunit).1
    have hAinj : Function.Injective (A - μ • ContinuousLinearMap.id ℂ X) := by
      obtain ⟨L, hL⟩ := hAleft
      exact hL.injective
    have hAup : (A - μ • ContinuousLinearMap.id ℂ X).IsUpperSemiFredholm := by
      have hbb : IsBoundedBelowOp (A - μ • ContinuousLinearMap.id ℂ X) := by
        obtain ⟨L, hL⟩ := hAleft
        rw [isBoundedBelowOp_iff_exists_pos_norm_le]
        set c := (max ‖L‖ 1)⁻¹
        refine ⟨c, inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _)), fun x ↦ ?_⟩
        have hMpos : 0 < max ‖L‖ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        rw [inv_mul_le_iff₀ hMpos]
        calc ‖x‖ = ‖L ((A - μ • ContinuousLinearMap.id ℂ X) x)‖ := by rw [hL x]
          _ ≤ ‖L‖ * ‖(A - μ • ContinuousLinearMap.id ℂ X) x‖ := L.le_opNorm _
          _ ≤ max ‖L‖ 1 * ‖(A - μ • ContinuousLinearMap.id ℂ X) x‖ :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      have hker : (A - μ • ContinuousLinearMap.id ℂ X).ker = ⊥ := LinearMap.ker_eq_bot.mpr hAinj
      have : FiniteDimensional ℂ (A - μ • ContinuousLinearMap.id ℂ X).ker := by
        rw [hker]; infer_instance
      exact .of_isClosed_range_of_finite_ker _ (isBoundedBelowOp_iff.mp hbb).2 inferInstance
    have hidx_ne : (A - μ • ContinuousLinearMap.id ℂ X).extendedIndex ≠ 0 := fun h0 ↦
      (mem_spec_iff.mp hμA)
        (isUnit_of_isUpperSemiFredholm_of_injective_of_extendedIndex_eq_zero hAup hAinj h0)
    obtain ⟨ε₁, hε₁, hpert⟩ := hAup.exists_pos_norm_sub_lt
    obtain ⟨ε₂, hε₂, hballM⟩ :=
      Metric.isOpen_iff.mp (isClosed_spec M).isOpen_compl μ hμ.2
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ν hν ↦ ?_⟩
    have hν1 : ‖μ - ν‖ < ε₁ := by
      have : dist ν μ < ε₁ := lt_of_lt_of_le (Metric.mem_ball.mp hν) (min_le_left _ _)
      rwa [dist_comm, dist_eq_norm] at this
    have hν2 : ν ∉ spec M := hballM (Metric.ball_subset_ball (min_le_right _ _) hν)
    have hidxν := (hpert (A - ν • ContinuousLinearMap.id ℂ X)
      (lt_of_le_of_lt (norm_sub_smul_id_le A μ ν) hν1)).2.2
    refine ⟨Or.inl (mem_spec_iff.mpr fun hunit ↦ hidx_ne ?_), hν2⟩
    rw [← hidxν]
    exact extendedIndex_eq_zero_of_isWeyl hunit.isWeyl
  · exact ((isCompact_spec A).union (isCompact_spec B)).isBounded.subset sdiff_subset
  · rw [union_comm, ← heq]
    exact (isClosed_spec A).union (isClosed_spec B)

/-- **Equation (10)** for the essential spectrum $\sigma_e$ (`main.tex:357-360, 906-911`). -/
theorem hasFillingInHole_essentialSpec (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    HasFillingInHole (essentialSpec A) (essentialSpec B)
      (essentialSpec (upperTriangularBlock A B C)) := by
  rw [hasFillingInHole_iff, fillingDefect_def]
  set M := upperTriangularBlock A B C
  have hMsub : essentialSpec M ⊆ essentialSpec A ∪ essentialSpec B :=
    essentialSpec_upperTriangularBlock_subset A B C
  have heq : essentialSpec A ∪ essentialSpec B =
      essentialSpec M ∪ (essentialSpec A ∪ essentialSpec B) \ essentialSpec M :=
    (Set.union_sdiff_cancel hMsub).symm
  have hinter : (essentialSpec A ∪ essentialSpec B) \ essentialSpec M ⊆
      essentialSpec A ∩ essentialSpec B := by
    intro μ ⟨hU, hM⟩
    rw [mem_essentialSpec_iff, not_not, upperTriangularBlock_sub_smul_id] at hM
    refine ⟨mem_essentialSpec_iff.mpr fun hA ↦ ?_, mem_essentialSpec_iff.mpr fun hB ↦ ?_⟩
    · exact hU.elim (fun h ↦ (mem_essentialSpec_iff.mp h) hA) fun hB ↦
        (mem_essentialSpec_iff.mp hB) ((lemma2_4_ii _ _ C).2.1 hA hM)
    · exact hU.elim (fun hA ↦ (mem_essentialSpec_iff.mp hA) ((lemma2_4_ii _ _ C).2.2 hB hM))
        fun h ↦ (mem_essentialSpec_iff.mp h) hB
  refine ⟨heq, isUnionOfHoles_of_isOpen_of_isClosed_union disjoint_sdiff_self_left ?_ ?_ ?_, hinter⟩
  · rw [Metric.isOpen_iff]
    intro μ hμ
    have hμA : μ ∈ essentialSpec A := (hinter hμ).1
    have hMfred : (upperTriangularBlock (A - μ • ContinuousLinearMap.id ℂ X)
        (B - μ • ContinuousLinearMap.id ℂ Y) C).IsFredholm := by
      have h := hμ.2
      rwa [mem_essentialSpec_iff, not_not, upperTriangularBlock_sub_smul_id] at h
    have hAup : (A - μ • ContinuousLinearMap.id ℂ X).IsUpperSemiFredholm :=
      isUpperSemiFredholm_left_of_upperTriangularBlock hMfred.isUpperSemiFredholm
    have hAnc : ¬ (A - μ • ContinuousLinearMap.id ℂ X).range.CoFG := fun hc ↦
      (mem_essentialSpec_iff.mp hμA)
        ((ContinuousLinearMap.isFredholm_iff_isUpperSemiFredholm_and_hasClosedFiniteCoker _).mpr
          ⟨hAup, .of_cofg_range _ hc⟩)
    have hidx_bot : (A - μ • ContinuousLinearMap.id ℂ X).extendedIndex = ⊥ :=
      (ContinuousLinearMap.extendedIndex_eq_bot_iff _).mpr ⟨hAup.finite_ker, hAnc⟩
    obtain ⟨ε₁, hε₁, hpert⟩ := hAup.exists_pos_norm_sub_lt
    obtain ⟨ε₂, hε₂, hballM⟩ :=
      Metric.isOpen_iff.mp (isClosed_essentialSpec M).isOpen_compl μ hμ.2
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ν hν ↦ ?_⟩
    have hν1 : ‖μ - ν‖ < ε₁ := by
      have : dist ν μ < ε₁ := lt_of_lt_of_le (Metric.mem_ball.mp hν) (min_le_left _ _)
      rwa [dist_comm, dist_eq_norm] at this
    have hν2 : ν ∉ essentialSpec M := hballM (Metric.ball_subset_ball (min_le_right _ _) hν)
    have hidxν := (hpert (A - ν • ContinuousLinearMap.id ℂ X)
      (lt_of_le_of_lt (norm_sub_smul_id_le A μ ν) hν1)).2.2
    refine ⟨Or.inl (mem_essentialSpec_iff.mpr fun hfred ↦ ?_), hν2⟩
    have h1 : (((A - ν • ContinuousLinearMap.id ℂ X).index : ℝ) : EReal) = ⊥ := by
      rw [← ContinuousLinearMap.extendedIndex_of_isFredholm hfred, hidxν, hidx_bot]
    exact EReal.coe_ne_bot _ h1
  · exact ((isCompact_essentialSpec A).union (isCompact_essentialSpec B)).isBounded.subset
      sdiff_subset
  · rw [union_comm, ← heq]
    exact (isClosed_essentialSpec A).union (isClosed_essentialSpec B)

/-- **Equation (10)** for the Weyl spectrum $\sigma_w$ (`main.tex:357-360, 906-911`). -/
theorem hasFillingInHole_weylSpec (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    HasFillingInHole (weylSpec A) (weylSpec B) (weylSpec (upperTriangularBlock A B C)) := by
  rw [hasFillingInHole_iff, fillingDefect_def]
  set M := upperTriangularBlock A B C
  have hMsub : weylSpec M ⊆ weylSpec A ∪ weylSpec B := weylSpec_upperTriangularBlock_subset A B C
  have heq : weylSpec A ∪ weylSpec B =
      weylSpec M ∪ (weylSpec A ∪ weylSpec B) \ weylSpec M :=
    (Set.union_sdiff_cancel hMsub).symm
  have hinter : (weylSpec A ∪ weylSpec B) \ weylSpec M ⊆
      weylSpec A ∩ weylSpec B := by
    intro μ ⟨hU, hM⟩
    rw [mem_weylSpec_iff, not_not, upperTriangularBlock_sub_smul_id] at hM
    refine ⟨mem_weylSpec_iff.mpr fun hA ↦ ?_, mem_weylSpec_iff.mpr fun hB ↦ ?_⟩
    · exact hU.elim (fun h ↦ (mem_weylSpec_iff.mp h) hA) fun hB ↦
        (mem_weylSpec_iff.mp hB) ((lemma2_4_iii _ _ C).2.1 hA hM)
    · exact hU.elim (fun hA ↦ (mem_weylSpec_iff.mp hA) ((lemma2_4_iii _ _ C).2.2 hB hM))
        fun h ↦ (mem_weylSpec_iff.mp h) hB
  refine ⟨heq, isUnionOfHoles_of_isOpen_of_isClosed_union disjoint_sdiff_self_left ?_ ?_ ?_, hinter⟩
  · rw [Metric.isOpen_iff]
    intro μ hμ
    have hμA : μ ∈ weylSpec A := (hinter hμ).1
    have hMweyl : (upperTriangularBlock (A - μ • ContinuousLinearMap.id ℂ X)
        (B - μ • ContinuousLinearMap.id ℂ Y) C).IsWeyl := by
      have h := hμ.2
      rwa [mem_weylSpec_iff, not_not, upperTriangularBlock_sub_smul_id] at h
    have hAup : (A - μ • ContinuousLinearMap.id ℂ X).IsUpperSemiFredholm :=
      isUpperSemiFredholm_left_of_upperTriangularBlock hMweyl.isFredholm.isUpperSemiFredholm
    have hidx_ne : (A - μ • ContinuousLinearMap.id ℂ X).extendedIndex ≠ 0 := fun h0 ↦
      (mem_weylSpec_iff.mp hμA) (ContinuousLinearMap.isWeyl_iff.mpr
        (isFredholm_and_index_zero_of_isUpperSemiFredholm_of_extendedIndex_eq_zero hAup h0))
    obtain ⟨ε₁, hε₁, hpert⟩ := hAup.exists_pos_norm_sub_lt
    obtain ⟨ε₂, hε₂, hballM⟩ :=
      Metric.isOpen_iff.mp (isClosed_weylSpec M).isOpen_compl μ hμ.2
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ν hν ↦ ?_⟩
    have hν1 : ‖μ - ν‖ < ε₁ := by
      have : dist ν μ < ε₁ := lt_of_lt_of_le (Metric.mem_ball.mp hν) (min_le_left _ _)
      rwa [dist_comm, dist_eq_norm] at this
    have hν2 : ν ∉ weylSpec M := hballM (Metric.ball_subset_ball (min_le_right _ _) hν)
    have hidxν := (hpert (A - ν • ContinuousLinearMap.id ℂ X)
      (lt_of_le_of_lt (norm_sub_smul_id_le A μ ν) hν1)).2.2
    refine ⟨Or.inl (mem_weylSpec_iff.mpr fun hw ↦ hidx_ne ?_), hν2⟩
    rw [← hidxν]
    exact extendedIndex_eq_zero_of_isWeyl hw
  · exact ((isCompact_weylSpec A).union (isCompact_weylSpec B)).isBounded.subset sdiff_subset
  · rw [union_comm, ← heq]
    exact (isClosed_weylSpec A).union (isClosed_weylSpec B)

/-- **Equation (10)** for the Browder spectrum $\sigma_b$ (`main.tex:357-360, 906-911`). -/
theorem hasFillingInHole_browderSpec (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    HasFillingInHole (browderSpec A) (browderSpec B)
      (browderSpec (upperTriangularBlock A B C)) := by
  rw [hasFillingInHole_iff, fillingDefect_def]
  set M := upperTriangularBlock A B C
  have hMsub : browderSpec M ⊆ browderSpec A ∪ browderSpec B :=
    browderSpec_upperTriangularBlock_subset A B C
  have heq : browderSpec A ∪ browderSpec B =
      browderSpec M ∪ (browderSpec A ∪ browderSpec B) \ browderSpec M :=
    (Set.union_sdiff_cancel hMsub).symm
  have hinter : (browderSpec A ∪ browderSpec B) \ browderSpec M ⊆
      browderSpec A ∩ browderSpec B := by
    intro μ ⟨hU, hM⟩
    rw [mem_browderSpec_iff, not_not, upperTriangularBlock_sub_smul_id] at hM
    refine ⟨mem_browderSpec_iff.mpr fun hA ↦ ?_, mem_browderSpec_iff.mpr fun hB ↦ ?_⟩
    · exact hU.elim (fun h ↦ (mem_browderSpec_iff.mp h) hA) fun hB ↦
        (mem_browderSpec_iff.mp hB) ((lemma2_4_v _ _ C).2.1 hA hM)
    · exact hU.elim (fun hA ↦ (mem_browderSpec_iff.mp hA) ((lemma2_4_v _ _ C).2.2 hB hM))
        fun h ↦ (mem_browderSpec_iff.mp h) hB
  refine ⟨heq, isUnionOfHoles_of_isOpen_of_isClosed_union disjoint_sdiff_self_left ?_ ?_ ?_, hinter⟩
  · rw [Metric.isOpen_iff]
    intro μ hμ
    have hμA : μ ∈ browderSpec A := (hinter hμ).1
    have hMbrow : (upperTriangularBlock (A - μ • ContinuousLinearMap.id ℂ X)
        (B - μ • ContinuousLinearMap.id ℂ Y) C).IsBrowder := by
      have h := hμ.2
      rwa [mem_browderSpec_iff, not_not, upperTriangularBlock_sub_smul_id] at h
    have hAup : (A - μ • ContinuousLinearMap.id ℂ X).IsUpperSemiFredholm :=
      isUpperSemiFredholm_left_of_upperTriangularBlock hMbrow.isFredholm.isUpperSemiFredholm
    have hAasc : HasFiniteAscent (A - μ • ContinuousLinearMap.id ℂ X).toLinearMap :=
      hasFiniteAscent_left_of_upperTriangularBlock hMbrow.hasFiniteAscent
    have hidx_ne : (A - μ • ContinuousLinearMap.id ℂ X).extendedIndex ≠ 0 := by
      intro h0
      obtain ⟨hfred, hi⟩ :=
        isFredholm_and_index_zero_of_isUpperSemiFredholm_of_extendedIndex_eq_zero hAup h0
      exact (mem_browderSpec_iff.mp hμA)
        (isBrowder_of_isFredholm_of_index_zero_of_hasFiniteAscent hfred hi hAasc)
    obtain ⟨ε₁, hε₁, hpert⟩ := hAup.exists_pos_norm_sub_lt
    obtain ⟨ε₂, hε₂, hballM⟩ :=
      Metric.isOpen_iff.mp (isClosed_browderSpec M).isOpen_compl μ hμ.2
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ν hν ↦ ?_⟩
    have hν1 : ‖μ - ν‖ < ε₁ := by
      have : dist ν μ < ε₁ := lt_of_lt_of_le (Metric.mem_ball.mp hν) (min_le_left _ _)
      rwa [dist_comm, dist_eq_norm] at this
    have hν2 : ν ∉ browderSpec M := hballM (Metric.ball_subset_ball (min_le_right _ _) hν)
    have hidxν := (hpert (A - ν • ContinuousLinearMap.id ℂ X)
      (lt_of_le_of_lt (norm_sub_smul_id_le A μ ν) hν1)).2.2
    refine ⟨Or.inl (mem_browderSpec_iff.mpr fun hb ↦ hidx_ne ?_), hν2⟩
    rw [← hidxν]
    exact extendedIndex_eq_zero_of_isWeyl hb.isWeyl
  · exact ((isCompact_browderSpec A).union (isCompact_browderSpec B)).isBounded.subset sdiff_subset
  · rw [union_comm, ← heq]
    exact (isClosed_browderSpec A).union (isClosed_browderSpec B)

/-- **Equation (10)** for the Drazin spectrum $\sigma_D$ (`main.tex:357-360, 906-911`). -/
theorem hasFillingInHole_drazinSpec (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    HasFillingInHole (drazinSpec A) (drazinSpec B)
      (drazinSpec (upperTriangularBlock A B C)) := by
  rw [hasFillingInHole_iff, fillingDefect_def]
  set M := upperTriangularBlock A B C
  have hMsub : drazinSpec M ⊆ drazinSpec A ∪ drazinSpec B :=
    drazinSpec_upperTriangularBlock_subset_union A B C
  have heq : drazinSpec A ∪ drazinSpec B =
      drazinSpec M ∪ (drazinSpec A ∪ drazinSpec B) \ drazinSpec M :=
    (Set.union_sdiff_cancel hMsub).symm
  have hinter : (drazinSpec A ∪ drazinSpec B) \ drazinSpec M ⊆
      drazinSpec A ∩ drazinSpec B := by
    intro μ ⟨hU, hM⟩
    rw [mem_drazinSpec_iff, not_not, upperTriangularBlock_sub_smul_id] at hM
    refine ⟨mem_drazinSpec_iff.mpr fun hA ↦ ?_, mem_drazinSpec_iff.mpr fun hB ↦ ?_⟩
    · exact hU.elim (fun h ↦ (mem_drazinSpec_iff.mp h) hA) fun hB ↦
        (mem_drazinSpec_iff.mp hB) ((lemma2_4_iv _ _ C).2.1 hA hM)
    · exact hU.elim (fun hA ↦ (mem_drazinSpec_iff.mp hA) ((lemma2_4_iv _ _ C).2.2 hB hM))
        fun h ↦ (mem_drazinSpec_iff.mp h) hB
  refine ⟨heq, isUnionOfHoles_of_isOpen_of_isClosed_union disjoint_sdiff_self_left ?_ ?_ ?_, hinter⟩
  · rw [Metric.isOpen_iff]
    intro μ hμ
    have hμA : μ ∈ drazinSpec A := (hinter hμ).1
    have hMdraz : IsDrazinInvertible (upperTriangularBlock (A - μ • ContinuousLinearMap.id ℂ X)
        (B - μ • ContinuousLinearMap.id ℂ Y) C) := by
      have h := hμ.2
      rwa [mem_drazinSpec_iff, not_not, upperTriangularBlock_sub_smul_id] at h
    obtain ⟨ε, hε, hball⟩ := exists_punctured_ball_disjoint_spec_of_notMem_drazinSpec hμ.2
    have hA_inj_up : ∀ ν ∈ Metric.ball μ ε \ {μ},
        Function.Injective (A - ν • ContinuousLinearMap.id ℂ X) ∧
          (A - ν • ContinuousLinearMap.id ℂ X).IsUpperSemiFredholm := by
      intro ν ⟨hνb, hνne⟩
      have hMunit : IsUnit (upperTriangularBlock (A - ν • ContinuousLinearMap.id ℂ X)
          (B - ν • ContinuousLinearMap.id ℂ Y) C) := by
        have := hball ν hνb hνne
        rwa [upperTriangularBlock_sub_smul_id] at this
      have hAleft := (hasLeftInverse_and_hasRightInverse_of_isUnit_upperTriangularBlock hMunit).1
      have hAinj : Function.Injective (A - ν • ContinuousLinearMap.id ℂ X) := by
        obtain ⟨L, hL⟩ := hAleft
        exact hL.injective
      have hAup : (A - ν • ContinuousLinearMap.id ℂ X).IsUpperSemiFredholm := by
        have hbb : IsBoundedBelowOp (A - ν • ContinuousLinearMap.id ℂ X) := by
          obtain ⟨L, hL⟩ := hAleft
          rw [isBoundedBelowOp_iff_exists_pos_norm_le]
          set c := (max ‖L‖ 1)⁻¹
          refine ⟨c, inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _)), fun x ↦ ?_⟩
          have hMpos : 0 < max ‖L‖ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
          rw [inv_mul_le_iff₀ hMpos]
          calc ‖x‖ = ‖L ((A - ν • ContinuousLinearMap.id ℂ X) x)‖ := by rw [hL x]
            _ ≤ ‖L‖ * ‖(A - ν • ContinuousLinearMap.id ℂ X) x‖ := L.le_opNorm _
            _ ≤ max ‖L‖ 1 * ‖(A - ν • ContinuousLinearMap.id ℂ X) x‖ :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
        have hker : (A - ν • ContinuousLinearMap.id ℂ X).ker = ⊥ := LinearMap.ker_eq_bot.mpr hAinj
        have : FiniteDimensional ℂ (A - ν • ContinuousLinearMap.id ℂ X).ker := by
          rw [hker]; infer_instance
        exact .of_isClosed_range_of_finite_ker _ (isBoundedBelowOp_iff.mp hbb).2 inferInstance
      exact ⟨hAinj, hAup⟩
    have hidx_const : ∀ ν ∈ Metric.ball μ ε \ {μ}, ∀ ν₀ ∈ Metric.ball μ ε \ {μ},
        (A - ν • ContinuousLinearMap.id ℂ X).extendedIndex =
          (A - ν₀ • ContinuousLinearMap.id ℂ X).extendedIndex := by
      let S : Set ℂ := Metric.ball μ ε \ {μ}
      have : PreconnectedSpace S :=
        isPreconnected_iff_preconnectedSpace.mp (isPreconnected_punctured_ball μ hε)
      let f : S → EReal := fun w ↦ (A - (w : ℂ) • ContinuousLinearMap.id ℂ X).extendedIndex
      have hloc : IsLocallyConstant f := by
        rw [IsLocallyConstant.iff_eventually_eq]
        intro w
        obtain ⟨δ, hδ, hpert⟩ := (hA_inj_up w.1 w.2).2.exists_pos_norm_sub_lt
        have hopen : IsOpen {v : S | dist (v : ℂ) (w : ℂ) < δ} :=
          isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const
        have hmem : w ∈ {v : S | dist (v : ℂ) (w : ℂ) < δ} := by simp [hδ]
        filter_upwards [hopen.mem_nhds hmem] with v hv
        have hnorm : ‖(A - (v : ℂ) • ContinuousLinearMap.id ℂ X) -
            (A - (w : ℂ) • ContinuousLinearMap.id ℂ X)‖ < δ := by
          refine lt_of_le_of_lt (norm_sub_smul_id_le A w.1 v.1) ?_
          simpa [dist_comm, dist_eq_norm] using hv
        exact (hpert _ hnorm).2.2
      intro ν hν ν₀ hν₀
      by_contra hne
      obtain ⟨z, _, hz1, hz2⟩ := PreconnectedSpace.isPreconnected_univ
        (f ⁻¹' {f ⟨ν, hν⟩}) (f ⁻¹' ({f ⟨ν, hν⟩}ᶜ)) (hloc _) (hloc _) (fun z _ ↦ em _)
        ⟨⟨ν, hν⟩, trivial, rfl⟩ ⟨⟨ν₀, hν₀⟩, trivial, Ne.symm hne⟩
      exact hz2 hz1
    have hidx_ne : ∀ ν ∈ Metric.ball μ ε \ {μ},
        (A - ν • ContinuousLinearMap.id ℂ X).extendedIndex ≠ 0 := by
      intro ν₀ hν₀ h0
      have hall0 : ∀ ν ∈ Metric.ball μ ε \ {μ},
          (A - ν • ContinuousLinearMap.id ℂ X).extendedIndex = 0 := fun ν hν ↦
        (hidx_const ν hν ν₀ hν₀).trans h0
      have hallUnit : ∀ ν ∈ Metric.ball μ ε \ {μ},
          IsUnit (A - ν • ContinuousLinearMap.id ℂ X) := fun ν hν ↦
        isUnit_of_isUpperSemiFredholm_of_injective_of_extendedIndex_eq_zero
          (hA_inj_up ν hν).2 (hA_inj_up ν hν).1 (hall0 ν hν)
      have heig : ∀ U ∈ 𝓝 μ, ∃ ν ∈ U,
          ¬ HasEigenvalue (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X).toLinearMap ν := by
        intro U hU
        obtain ⟨δ, hδ, hUball⟩ := Metric.mem_nhds_iff.mp hU
        set r := min δ ε / 2
        have hr : 0 < r := half_pos (lt_min hδ hε)
        refine ⟨μ + (r : ℂ), ?_, ?_⟩
        · apply hUball
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hr]
          exact lt_of_lt_of_le (half_lt_self (lt_min hδ hε)) (min_le_left _ _)
        · have hmem : μ + (r : ℂ) ∈ Metric.ball μ ε \ {μ} := by
            refine ⟨?_, ?_⟩
            · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
                Real.norm_eq_abs, abs_of_pos hr]
              exact lt_of_lt_of_le (half_lt_self (lt_min hδ hε)) (min_le_right _ _)
            · intro heq
              have h0' : (r : ℂ) = 0 := by simpa using sub_eq_zero.mpr heq
              exact hr.ne' (Complex.ofReal_eq_zero.mp h0')
          have huA : IsUnit (A - (μ + (r : ℂ)) • ContinuousLinearMap.id ℂ X) := hallUnit _ hmem
          have huA' : IsUnit ((precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) -
              (μ + (r : ℂ)) • ContinuousLinearMap.id ℂ (StrongDual ℂ X)) := by
            have hnot : μ + (r : ℂ) ∉ spec (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) := by
              rw [spec_precomp, mem_spec_iff, not_not]; exact huA
            rwa [mem_spec_iff, not_not] at hnot
          intro hev
          obtain ⟨φ, hφ_mem, hφ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hev
          rw [mem_eigenspace_iff] at hφ_mem
          have h0' : ((precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) -
              (μ + (r : ℂ)) • ContinuousLinearMap.id ℂ (StrongDual ℂ X)) φ = 0 := by
            change (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X).toLinearMap φ -
              (μ + (r : ℂ)) • φ = 0
            rw [hφ_mem, sub_self]
          exact hφ_ne ((isUnit_iff_bijective.mp huA').1 (h0'.trans (map_zero _).symm))
      have hdscA' : HasFiniteDescent
          ((precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) -
            μ • ContinuousLinearMap.id ℂ (StrongDual ℂ X)).toLinearMap := by
        rw [← precomp_sub_smul_id]
        exact (lemma2_2 hMdraz).2.1
      have hAD' := lemma2_10_sub heig hdscA'
      rw [← precomp_sub_smul_id, isDrazinInvertible_precomp_iff] at hAD'
      exact (mem_drazinSpec_iff.mp hμA) hAD'
    refine ⟨ε, hε, fun ν hν ↦ ?_⟩
    by_cases hEq : ν = μ
    · exact hEq ▸ hμ
    · have hνs : ν ∈ Metric.ball μ ε \ {μ} := ⟨hν, hEq⟩
      refine ⟨Or.inl (mem_drazinSpec_iff.mpr fun hD ↦ ?_), fun hDM ↦
        (mem_drazinSpec_iff.mp hDM) (hball ν hν hEq).isDrazinInvertible⟩
      have huA := isUnit_of_isDrazinInvertible_of_injective hD (hA_inj_up ν hνs).1
      exact hidx_ne ν hνs (extendedIndex_eq_zero_of_isWeyl huA.isBrowder.isWeyl)
  · exact ((isCompact_drazinSpec A).union (isCompact_drazinSpec B)).isBounded.subset sdiff_subset
  · rw [union_comm, ← heq]
    exact (isClosed_drazinSpec A).union (isClosed_drazinSpec B)

/-- **Equation (11)** for $\sigma_a$ (`main.tex:364-368`). -/
theorem hasGeneralizedFillingInHole_approxPointSpec (A : X →L[ℂ] X) (B : Y →L[ℂ] Y)
    (C : Y →L[ℂ] X) :
    HasGeneralizedFillingInHole (approxPointSpec A) (approxPointSpec B)
      (approxPointSpec (upperTriangularBlock A B C)) :=
  hasGeneralizedFillingInHole_of_frontier_subset (approxPointSpec_upperTriangularBlock_subset A B C)
    ((approxPointSpec_subset_leftSpec A).trans (leftSpec_subset_spec A))
    ((approxPointSpec_subset_leftSpec B).trans (leftSpec_subset_spec B))
    ((approxPointSpec_subset_leftSpec _).trans (leftSpec_subset_spec _))
    (isCompact_spec _)
    ((frontier_spec_subset_approxPointSpec_inter_defectSpec _).trans Set.inter_subset_left)
    (hasFillingInHole_spec A B C)

/-- **Equation (11)** for $\sigma_{SF+}$ (`main.tex:364-368`). -/
theorem hasGeneralizedFillingInHole_upperSemiFredholmSpec (A : X →L[ℂ] X) (B : Y →L[ℂ] Y)
    (C : Y →L[ℂ] X) :
    HasGeneralizedFillingInHole (upperSemiFredholmSpec A) (upperSemiFredholmSpec B)
      (upperSemiFredholmSpec (upperTriangularBlock A B C)) :=
  hasGeneralizedFillingInHole_of_frontier_subset
    (upperSemiFredholmSpec_upperTriangularBlock_subset A B C)
    ((upperSemiFredholmSpec_subset_upperSemiWeylSpec A).trans
      ((upperSemiWeylSpec_subset_upperSemiBrowderSpec A).trans
        (upperSemiBrowderSpec_subset_browderSpec A)))
    ((upperSemiFredholmSpec_subset_upperSemiWeylSpec B).trans
      ((upperSemiWeylSpec_subset_upperSemiBrowderSpec B).trans
        (upperSemiBrowderSpec_subset_browderSpec B)))
    ((upperSemiFredholmSpec_subset_upperSemiWeylSpec _).trans
      ((upperSemiWeylSpec_subset_upperSemiBrowderSpec _).trans
        (upperSemiBrowderSpec_subset_browderSpec _)))
    (isCompact_browderSpec _)
    ((frontier_browderSpec_subset_katoSpec _).trans (katoSpec_subset_upperSemiFredholmSpec _))
    (hasFillingInHole_browderSpec A B C)

/-- **Equation (11)** for $\sigma_{SF-}$ (`main.tex:364-368`). -/
theorem hasGeneralizedFillingInHole_lowerSemiFredholmSpec (A : X →L[ℂ] X) (B : Y →L[ℂ] Y)
    (C : Y →L[ℂ] X) :
    HasGeneralizedFillingInHole (lowerSemiFredholmSpec A) (lowerSemiFredholmSpec B)
      (lowerSemiFredholmSpec (upperTriangularBlock A B C)) :=
  hasGeneralizedFillingInHole_of_frontier_subset
    (lowerSemiFredholmSpec_upperTriangularBlock_subset A B C)
    ((lowerSemiFredholmSpec_subset_lowerSemiWeylSpec A).trans
      ((lowerSemiWeylSpec_subset_lowerSemiBrowderSpec A).trans
        (lowerSemiBrowderSpec_subset_browderSpec A)))
    ((lowerSemiFredholmSpec_subset_lowerSemiWeylSpec B).trans
      ((lowerSemiWeylSpec_subset_lowerSemiBrowderSpec B).trans
        (lowerSemiBrowderSpec_subset_browderSpec B)))
    ((lowerSemiFredholmSpec_subset_lowerSemiWeylSpec _).trans
      ((lowerSemiWeylSpec_subset_lowerSemiBrowderSpec _).trans
        (lowerSemiBrowderSpec_subset_browderSpec _)))
    (isCompact_browderSpec _)
    ((frontier_browderSpec_subset_katoSpec _).trans (katoSpec_subset_lowerSemiFredholmSpec _))
    (hasFillingInHole_browderSpec A B C)

/-- **Equation (11)** for $\sigma_{ab}$ (`main.tex:364-368`). -/
theorem hasGeneralizedFillingInHole_upperSemiBrowderSpec (A : X →L[ℂ] X) (B : Y →L[ℂ] Y)
    (C : Y →L[ℂ] X) :
    HasGeneralizedFillingInHole (upperSemiBrowderSpec A) (upperSemiBrowderSpec B)
      (upperSemiBrowderSpec (upperTriangularBlock A B C)) :=
  hasGeneralizedFillingInHole_of_frontier_subset
    (upperSemiBrowderSpec_upperTriangularBlock_subset A B C)
    (upperSemiBrowderSpec_subset_browderSpec A)
    (upperSemiBrowderSpec_subset_browderSpec B)
    (upperSemiBrowderSpec_subset_browderSpec _)
    (isCompact_browderSpec _)
    ((frontier_browderSpec_subset_katoSpec _).trans
      ((katoSpec_subset_upperSemiFredholmSpec _).trans
        ((upperSemiFredholmSpec_subset_upperSemiWeylSpec _).trans
          (upperSemiWeylSpec_subset_upperSemiBrowderSpec _))))
    (hasFillingInHole_browderSpec A B C)

/-- **Equation (11)** for $\sigma_{sb}$ (`main.tex:364-368`). -/
theorem hasGeneralizedFillingInHole_lowerSemiBrowderSpec (A : X →L[ℂ] X) (B : Y →L[ℂ] Y)
    (C : Y →L[ℂ] X) :
    HasGeneralizedFillingInHole (lowerSemiBrowderSpec A) (lowerSemiBrowderSpec B)
      (lowerSemiBrowderSpec (upperTriangularBlock A B C)) :=
  hasGeneralizedFillingInHole_of_frontier_subset
    (lowerSemiBrowderSpec_upperTriangularBlock_subset A B C)
    (lowerSemiBrowderSpec_subset_browderSpec A)
    (lowerSemiBrowderSpec_subset_browderSpec B)
    (lowerSemiBrowderSpec_subset_browderSpec _)
    (isCompact_browderSpec _)
    ((frontier_browderSpec_subset_katoSpec _).trans
      ((katoSpec_subset_lowerSemiFredholmSpec _).trans
        ((lowerSemiFredholmSpec_subset_lowerSemiWeylSpec _).trans
          (lowerSemiWeylSpec_subset_lowerSemiBrowderSpec _))))
    (hasFillingInHole_browderSpec A B C)

/-- **Equation (12)** for the semi-regular spectrum $\sigma_{se}$ (`main.tex:379-380`). -/
theorem hasConvexFillingInHole_semiRegularSpec (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    HasConvexFillingInHole (semiRegularSpec A) (semiRegularSpec B)
      (semiRegularSpec (upperTriangularBlock A B C)) := by
  rw [hasConvexFillingInHole_iff]
  have hspec := hasConvexFillingInHole_of_hasGeneralizedFillingInHole
    (isCompact_spec (upperTriangularBlock A B C))
    (hasGeneralizedFillingInHole_of_hasFillingInHole (hasFillingInHole_spec A B C))
  rw [hasConvexFillingInHole_iff] at hspec
  rw [polynomialHull_union_congr (proposition4_2_i A).2.2.2.2.2.2 (proposition4_2_i B).2.2.2.2.2.2,
    hspec, ← (proposition4_2_i (upperTriangularBlock A B C)).2.2.2.2.2.2]

end Equations10To12

/-! ### 2. Theorem 4.1 (`main.tex:918-1001`) -/

section Theorem4_1

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

/-- **Theorem 4.1(i)** (`main.tex:922`):
$W_\sigma(A, B, C) \subseteq W_{\sigma_b}(A, B, C) \subseteq W_{\sigma_D}(A, B, C)$. -/
theorem theorem4_1_i (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    fillingDefect (spec A) (spec B) (spec (upperTriangularBlock A B C)) ⊆
        fillingDefect (browderSpec A) (browderSpec B) (browderSpec (upperTriangularBlock A B C)) ∧
      fillingDefect (browderSpec A) (browderSpec B) (browderSpec (upperTriangularBlock A B C)) ⊆
        fillingDefect (drazinSpec A) (drazinSpec B) (drazinSpec (upperTriangularBlock A B C)) := by
  simp only [fillingDefect_def]
  set M := upperTriangularBlock A B C
  refine ⟨?_, ?_⟩
  · intro μ ⟨hU, hM⟩
    refine ⟨?_, fun hMb ↦ hM (browderSpec_subset_spec M hMb)⟩
    by_contra hnot
    rw [mem_union, not_or, mem_browderSpec_iff, not_not, mem_browderSpec_iff, not_not] at hnot
    rw [mem_spec_iff, not_not, upperTriangularBlock_sub_smul_id] at hM
    obtain ⟨hAL, hBR⟩ := hasLeftInverse_and_hasRightInverse_of_isUnit_upperTriangularBlock hM
    have hAinj : Function.Injective (A - μ • ContinuousLinearMap.id ℂ X) := by
      obtain ⟨L, hL⟩ := hAL
      exact hL.injective
    have hBsurj : Function.Surjective (B - μ • ContinuousLinearMap.id ℂ Y) := by
      obtain ⟨R, hR⟩ := hBR
      exact hR.surjective
    have hAunit := isUnit_of_injective_of_isFredholm_of_index_zero
      hAinj hnot.1.isFredholm hnot.1.index_eq_zero
    have hBunit := isUnit_of_surjective_of_isFredholm_of_index_zero
      hBsurj hnot.2.isFredholm hnot.2.index_eq_zero
    exact hU.elim (fun h ↦ (mem_spec_iff.mp h) hAunit) (fun h ↦ (mem_spec_iff.mp h) hBunit)
  · intro μ ⟨hU, hM⟩
    refine ⟨?_, fun hMd ↦ hM (drazinSpec_subset_browderSpec M hMd)⟩
    by_contra hnot
    rw [mem_union, not_or, mem_drazinSpec_iff, not_not, mem_drazinSpec_iff, not_not] at hnot
    rw [mem_browderSpec_iff, not_not, upperTriangularBlock_sub_smul_id] at hM
    have hBlow : (B - μ • ContinuousLinearMap.id ℂ Y).IsLowerSemiFredholm :=
      isLowerSemiFredholm_right_of_upperTriangularBlock hM.isFredholm.isLowerSemiFredholm
    obtain ⟨hBasc, hBdsc⟩ :=
      ContinuousLinearMap.isDrazinInvertible_iff_hasFiniteAscent_and_hasFiniteDescent.mp hnot.2
    have heq_ad : ascent (B - μ • ContinuousLinearMap.id ℂ Y).toLinearMap =
        descent (B - μ • ContinuousLinearMap.id ℂ Y).toLinearMap :=
      ascent_eq_descent hBasc hBdsc
    have hdef_eq : (B - μ • ContinuousLinearMap.id ℂ Y).deficiency =
        (B - μ • ContinuousLinearMap.id ℂ Y).nullity :=
      lemma2_8_iii heq_ad ((descent_lt_top_iff _).mpr hBdsc)
    have hfin_ker : FiniteDimensional ℂ (B - μ • ContinuousLinearMap.id ℂ Y).ker := by
      rw [← ContinuousLinearMap.nullity_lt_top_iff, ← hdef_eq,
        ContinuousLinearMap.deficiency_lt_top_iff]
      exact hBlow.finite_coker
    have hBfred : (B - μ • ContinuousLinearMap.id ℂ Y).IsFredholm :=
      (ContinuousLinearMap.isFredholm_iff_isUpperSemiFredholm_and_isLowerSemiFredholm _).mpr
        ⟨.of_isClosed_range_of_finite_ker _ hBlow.isClosed_range hfin_ker, hBlow⟩
    have hBbrow : (B - μ • ContinuousLinearMap.id ℂ Y).IsBrowder :=
      ContinuousLinearMap.isBrowder_iff.mpr ⟨hBfred, hBasc, hBdsc⟩
    have hAbrow : (A - μ • ContinuousLinearMap.id ℂ X).IsBrowder :=
      (lemma2_4_v _ _ C).2.2 hBbrow hM
    exact hU.elim (fun h ↦ (mem_browderSpec_iff.mp h) hAbrow)
      (fun h ↦ (mem_browderSpec_iff.mp h) hBbrow)

/-- **Theorem 4.1(ii)** (`main.tex:926`):
$W_{\sigma_b}(A, B, C) \subseteq W_{\sigma_w}(A, B, C)$. -/
theorem theorem4_1_ii (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    fillingDefect (browderSpec A) (browderSpec B) (browderSpec (upperTriangularBlock A B C)) ⊆
      fillingDefect (weylSpec A) (weylSpec B) (weylSpec (upperTriangularBlock A B C)) := by
  simp only [fillingDefect_def]
  set M := upperTriangularBlock A B C
  intro μ ⟨hU, hM⟩
  refine ⟨?_, fun hMw ↦ hM (weylSpec_subset_browderSpec M hMw)⟩
  by_contra hnot
  rw [mem_union, not_or, mem_weylSpec_iff, not_not, mem_weylSpec_iff, not_not] at hnot
  rw [mem_browderSpec_iff, not_not, upperTriangularBlock_sub_smul_id] at hM
  have hAasc : HasFiniteAscent (A - μ • ContinuousLinearMap.id ℂ X).toLinearMap :=
    hasFiniteAscent_left_of_upperTriangularBlock hM.hasFiniteAscent
  have hAbrow : (A - μ • ContinuousLinearMap.id ℂ X).IsBrowder :=
    isBrowder_of_isFredholm_of_index_zero_of_hasFiniteAscent
      hnot.1.isFredholm hnot.1.index_eq_zero hAasc
  have hBbrow : (B - μ • ContinuousLinearMap.id ℂ Y).IsBrowder :=
    (lemma2_4_v _ _ C).2.1 hAbrow hM
  exact hU.elim (fun h ↦ (mem_browderSpec_iff.mp h) hAbrow)
    (fun h ↦ (mem_browderSpec_iff.mp h) hBbrow)

/-- **Theorem 4.1(a)–(c)** (`main.tex:930-942`): vanishing of the filling-in-hole defect sets is
equivalent for $\sigma$, $\sigma_b$, and $\sigma_D$. -/
theorem theorem4_1_tfae (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    List.TFAE [
      fillingDefect (spec A) (spec B) (spec (upperTriangularBlock A B C)) = ∅,
      fillingDefect (browderSpec A) (browderSpec B) (browderSpec (upperTriangularBlock A B C)) = ∅,
      fillingDefect (drazinSpec A) (drazinSpec B) (drazinSpec (upperTriangularBlock A B C)) = ∅
    ] := by
  set M := upperTriangularBlock A B C
  obtain ⟨h1, h2⟩ := theorem4_1_i A B C
  tfae_have 3 → 2 := fun h3 ↦ Set.eq_empty_of_subset h2 h3
  tfae_have 2 → 1 := fun h2' ↦ Set.eq_empty_of_subset h1 h2'
  tfae_have 1 → 3 := by
    intro h1'
    by_contra hne
    obtain ⟨μ, hμ⟩ := Set.nonempty_iff_ne_empty.mpr hne
    rw [mem_fillingDefect_iff] at hμ
    obtain ⟨ε, hε, hball⟩ := exists_punctured_ball_disjoint_spec_of_notMem_drazinSpec hμ.2
    have hμB_svep : μ ∈ svepSet B := by
      have hmem : μ ∈ drazinSpec M ∪
          (svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ∩ svepSet B) := by
        rw [theorem3_1 A B C]
        exact hμ.1
      exact (hmem.resolve_left hμ.2).2
    rw [mem_svepSet_iff, ContinuousLinearMap.hasSVEPAt_iff] at hμB_svep
    push Not at hμB_svep
    obtain ⟨V, hVopen, hVsub, f, hf_an, hfeq, μ₀, hμ₀V, hfμ₀⟩ := hμB_svep ε hε
    have hfcont : ContinuousAt f μ₀ := (hf_an μ₀ hμ₀V).continuousAt
    have hUnhds : V ∩ {ν : ℂ | f ν ≠ 0} ∈ 𝓝 μ₀ :=
      Filter.inter_mem (hVopen.mem_nhds hμ₀V) (hfcont.eventually_ne hfμ₀)
    obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hUnhds
    have hex : ∃ μ₁ ∈ Metric.ball μ₀ δ, μ₁ ≠ μ := by
      by_cases hEq : μ₀ = μ
      · refine ⟨μ₀ + ((δ / 2 : ℝ) : ℂ), ?_, ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
          exact half_lt_self hδ
        · rw [hEq]
          intro h
          have h0 : ((δ / 2 : ℝ) : ℂ) = 0 := by simpa using sub_eq_zero.mpr h
          linarith [Complex.ofReal_eq_zero.mp h0]
      · exact ⟨μ₀, Metric.mem_ball_self hδ, hEq⟩
    obtain ⟨μ₁, hμ₁ball, hμ₁ne⟩ := hex
    obtain ⟨hμ₁V, hfμ₁⟩ := hδsub hμ₁ball
    have hμ₁M : μ₁ ∉ spec M := fun h ↦ (mem_spec_iff.mp h) (hball μ₁ (hVsub hμ₁V) hμ₁ne)
    have hμ₁B : μ₁ ∈ spec B := by
      rw [mem_spec_iff]
      intro hu
      have hinj := (isUnit_iff_bijective.mp hu).1
      have h0 : (B - μ₁ • ContinuousLinearMap.id ℂ Y) (f μ₁) =
          (B - μ₁ • ContinuousLinearMap.id ℂ Y) 0 := by
        rw [hfeq μ₁ hμ₁V, map_zero]
      exact hfμ₁ (hinj h0)
    have hmemW : μ₁ ∈ fillingDefect (spec A) (spec B) (spec M) :=
      mem_fillingDefect_iff.mpr ⟨Or.inr hμ₁B, hμ₁M⟩
    rw [h1'] at hmemW
    exact hmemW
  tfae_finish

/-- **Theorem 4.1** (`main.tex:918-942`): combined inclusion chain and vanishing equivalence for
$W_\sigma$, $W_{\sigma_b}$, $W_{\sigma_D}$, and $W_{\sigma_w}$. -/
theorem theorem4_1 (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    (fillingDefect (spec A) (spec B) (spec (upperTriangularBlock A B C)) ⊆
        fillingDefect (browderSpec A) (browderSpec B) (browderSpec (upperTriangularBlock A B C)) ∧
      fillingDefect (browderSpec A) (browderSpec B) (browderSpec (upperTriangularBlock A B C)) ⊆
        fillingDefect (drazinSpec A) (drazinSpec B) (drazinSpec (upperTriangularBlock A B C))) ∧
      fillingDefect (browderSpec A) (browderSpec B) (browderSpec (upperTriangularBlock A B C)) ⊆
        fillingDefect (weylSpec A) (weylSpec B) (weylSpec (upperTriangularBlock A B C)) ∧
      List.TFAE [
        fillingDefect (spec A) (spec B) (spec (upperTriangularBlock A B C)) = ∅,
        fillingDefect (browderSpec A) (browderSpec B)
          (browderSpec (upperTriangularBlock A B C)) = ∅,
        fillingDefect (drazinSpec A) (drazinSpec B)
          (drazinSpec (upperTriangularBlock A B C)) = ∅
      ] :=
  ⟨theorem4_1_i A B C, theorem4_1_ii A B C, theorem4_1_tfae A B C⟩

end Theorem4_1

end

end Papers.arxiv_0906_5055
