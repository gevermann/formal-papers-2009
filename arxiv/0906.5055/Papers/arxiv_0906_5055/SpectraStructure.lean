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
public import Papers.arxiv_0906_5055.SVEPAndPoles
public import Papers.arxiv_0906_5055.SemiFredholmBlocks
import PaperLib.Analysis.Fredholm.EssentialSpectrum
import PaperLib.Analysis.Fredholm.SemiFredholm
import PaperLib.Algebra.Module.AscentDescent
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

/-!
# Spectral Structure of Upper-Triangular Operator Matrices

This module proves the remaining Browder and semi-Browder block lemmas from Section 2, the
six classical spectral structure identities from the introduction, and all 20 spectral structure
theorems of Section 3 for upper-triangular operator matrices `M_C = upperTriangularBlock A B C`
on complex Banach spaces, under standard Lean axioms.

## Main Results

- `lemma2_4_v`, `lemma2_7_iii`, `lemma2_7_iv`: two-out-of-three Browder property and
  semi-Browder transfer lemmas for `M_C`, together with the semi-Browder spectral inclusions.
- `eq1_spec`–`eq6_upperSemiWeylSpec`: spectral structure equations for `σ`, `σ_e`, `σ_w`,
  `σ_{su}`, `σ_a`, and `σ_{aw}`.
- `theorem3_1`–`theorem3_7_eq9`: spectral structure of `M_C` for the 20 spectra `σ_D`, `σ_b`,
  `σ_{des}`, `σ_r`, `σ_{rb}`, `σ_{sb}`, `σ_{re}`, `σ_{SF-}`, `σ_l`, `σ_{lb}`, `σ_{ab}`,
  `σ_{le}`, `σ_{SF+}`, `σ_{lw}`, `σ_{sw}`, `σ_{rw}`, `σ_K`, `σ_{K_3}`, `σ_{SF0}`, and `σ_{lr}`.
-/

namespace Papers.arxiv_0906_5055

open ContinuousLinearMap Module.End

public noncomputable section

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

/-! ### 0. Private SVEP, Fredholm, Browder, and Invertibility Helpers -/

omit [CompleteSpace X] in
private lemma precomp_sub_smul_id (T : X →L[ℂ] X) (μ : ℂ) :
    (precomp ℂ (T - μ • ContinuousLinearMap.id ℂ X) :
        StrongDual ℂ X →L[ℂ] StrongDual ℂ X) =
      (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) -
        μ • ContinuousLinearMap.id ℂ (StrongDual ℂ X) := by
  ext φ x
  simp [ContinuousLinearMap.precomp_apply]

private lemma isDrazinInvertible_of_isBrowder {T : X →L[ℂ] X} (hT : T.IsBrowder) :
    IsDrazinInvertible T :=
  ContinuousLinearMap.isDrazinInvertible_iff_hasFiniteAscent_and_hasFiniteDescent.mpr
    ⟨(isBrowder_iff.mp hT).2.1, (isBrowder_iff.mp hT).2.2⟩

private lemma isBrowder_iff_isFredholm_and_isDrazinInvertible {T : X →L[ℂ] X} :
    T.IsBrowder ↔ T.IsFredholm ∧ IsDrazinInvertible T := by
  rw [isBrowder_iff,
    ContinuousLinearMap.isDrazinInvertible_iff_hasFiniteAscent_and_hasFiniteDescent]

private lemma svepSet_precomp_subset_drazinSpec (T : X →L[ℂ] X) :
    svepSet (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ⊆ drazinSpec T := by
  intro μ hμ
  have hD := svepSet_subset_drazinSpec
    (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) hμ
  rw [mem_drazinSpec_iff] at hD ⊢
  rw [← precomp_sub_smul_id, isDrazinInvertible_precomp_iff] at hD
  exact hD

private lemma isFredholm_of_isUpperSemiFredholm_of_zero_le_extendedIndex {T : X →L[ℂ] X}
    (hU : T.IsUpperSemiFredholm) (h0 : 0 ≤ T.extendedIndex) : T.IsFredholm := by
  rw [isFredholm_iff_isUpperSemiFredholm_and_hasClosedFiniteCoker]
  refine ⟨hU, .of_cofg_range T ?_⟩
  by_contra hnot
  have hbot := (extendedIndex_eq_bot_iff T).mpr ⟨hU.finite_ker, hnot⟩
  rw [hbot] at h0
  exact EReal.zero_ne_bot (le_bot_iff.mp h0)

private lemma isFredholm_of_hasClosedFiniteCoker_of_extendedIndex_le_zero {T : X →L[ℂ] X}
    (hC : T.HasClosedFiniteCoker) (h0 : T.extendedIndex ≤ 0) : T.IsFredholm := by
  rw [isFredholm_iff_isUpperSemiFredholm_and_hasClosedFiniteCoker]
  refine ⟨.of_isClosed_range_of_finite_ker T hC.isClosed_range ?_, hC⟩
  by_contra hnot
  have htop := (extendedIndex_eq_top_iff T).mpr ⟨hnot, hC.finite_coker⟩
  rw [htop] at h0
  exact EReal.zero_ne_top (top_le_iff.mp h0)

private lemma isFredholm_and_zero_le_index_of_isUpperSemiFredholm_of_hasSVEPAt_precomp
    {T : X →L[ℂ] X} {μ : ℂ}
    (hU : (T - μ • ContinuousLinearMap.id ℂ X).IsUpperSemiFredholm)
    (hsvep : (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X).HasSVEPAt μ) :
    (T - μ • ContinuousLinearMap.id ℂ X).IsFredholm ∧
      0 ≤ (T - μ • ContinuousLinearMap.id ℂ X).index := by
  have h0 : 0 ≤ (T - μ • ContinuousLinearMap.id ℂ X).extendedIndex :=
    lemma2_9_ii_sub (Or.inl hU) hsvep
  have hF := isFredholm_of_isUpperSemiFredholm_of_zero_le_extendedIndex hU h0
  rw [extendedIndex_of_isFredholm hF] at h0
  exact ⟨hF, by exact_mod_cast h0⟩

private lemma isFredholm_and_index_le_zero_of_hasClosedFiniteCoker_of_hasSVEPAt
    {T : X →L[ℂ] X} {μ : ℂ}
    (hC : (T - μ • ContinuousLinearMap.id ℂ X).HasClosedFiniteCoker)
    (hsvep : T.HasSVEPAt μ) :
    (T - μ • ContinuousLinearMap.id ℂ X).IsFredholm ∧
      (T - μ • ContinuousLinearMap.id ℂ X).index ≤ 0 := by
  have h0 : (T - μ • ContinuousLinearMap.id ℂ X).extendedIndex ≤ 0 :=
    lemma2_9_i_sub (Or.inr hC) hsvep
  have hF := isFredholm_of_hasClosedFiniteCoker_of_extendedIndex_le_zero hC h0
  rw [extendedIndex_of_isFredholm hF] at h0
  exact ⟨hF, by exact_mod_cast h0⟩

private lemma isUnit_of_isBoundedBelowOp_of_hasSVEPAt_precomp {T : X →L[ℂ] X} {μ : ℂ}
    (hB : IsBoundedBelowOp (T - μ • ContinuousLinearMap.id ℂ X))
    (hsvep : (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X).HasSVEPAt μ) :
    IsUnit (T - μ • ContinuousLinearMap.id ℂ X) := by
  set S := T - μ • ContinuousLinearMap.id ℂ X
  obtain ⟨hinj, hcl⟩ := isBoundedBelowOp_iff.mp hB
  have hker : FiniteDimensional ℂ S.ker := by
    rw [LinearMap.ker_eq_bot.mpr hinj]
    infer_instance
  have hU : S.IsUpperSemiFredholm := .of_isClosed_range_of_finite_ker S hcl hker
  obtain ⟨hF, hidx⟩ :=
    isFredholm_and_zero_le_index_of_isUpperSemiFredholm_of_hasSVEPAt_precomp hU hsvep
  change 0 ≤ S.index at hidx
  have : FiniteDimensional ℂ (X ⧸ S.range) := hF.finite_coker
  have hidx_eq : S.index = -(Module.finrank ℂ (X ⧸ S.range) : ℤ) := S.index_of_injective hinj
  have hidx0 : S.index = 0 := by omega
  exact isUnit_iff_bijective.mpr (S.bijective_of_injective_of_index_eq_zero hinj hidx0)

private lemma isUnit_of_surjective_of_hasSVEPAt {T : X →L[ℂ] X} {μ : ℂ}
    (hS : Function.Surjective (T - μ • ContinuousLinearMap.id ℂ X))
    (hsvep : T.HasSVEPAt μ) :
    IsUnit (T - μ • ContinuousLinearMap.id ℂ X) := by
  set S := T - μ • ContinuousLinearMap.id ℂ X
  have hcoker : S.range.CoFG := by
    change Module.Finite ℂ (X ⧸ S.range)
    rw [LinearMap.range_eq_top.mpr hS]
    infer_instance
  have hC : S.HasClosedFiniteCoker := .of_cofg_range S hcoker
  obtain ⟨hF, hidx⟩ :=
    isFredholm_and_index_le_zero_of_hasClosedFiniteCoker_of_hasSVEPAt hC hsvep
  change S.index ≤ 0 at hidx
  have hidx_eq : S.index = (Module.finrank ℂ S.ker : ℤ) := S.index_of_surjective hS
  have hidx0 : S.index = 0 := by omega
  exact isUnit_iff_bijective.mpr
    (S.bijective_of_surjective_of_index_eq_zero hF.finite_ker hS hidx0)

private lemma isBrowder_of_isUpperSemiFredholm_of_hasFiniteAscent_of_hasSVEPAt_precomp
    {T : X →L[ℂ] X} {μ : ℂ}
    (hU : (T - μ • ContinuousLinearMap.id ℂ X).IsUpperSemiFredholm)
    (hasc : HasFiniteAscent (T - μ • ContinuousLinearMap.id ℂ X).toLinearMap)
    (hsvep : (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X).HasSVEPAt μ) :
    (T - μ • ContinuousLinearMap.id ℂ X).IsBrowder := by
  set S := T - μ • ContinuousLinearMap.id ℂ X
  obtain ⟨hF, hidx⟩ :=
    isFredholm_and_zero_le_index_of_isUpperSemiFredholm_of_hasSVEPAt_precomp hU hsvep
  have hFL : S.toLinearMap.IsFredholmLinearMap :=
    (LinearMap.isFredholmLinearMap_iff _).mpr ⟨hF.finite_ker, hF.finite_coker⟩
  have hidxL : 0 ≤ S.toLinearMap.index := by rwa [← ContinuousLinearMap.index_def]
  have hdsc : HasFiniteDescent S.toLinearMap :=
    (descent_lt_top_iff _).mp
      ((hFL.descent_le_ascent_of_index_nonneg hidxL).trans_lt ((ascent_lt_top_iff _).mpr hasc))
  exact isBrowder_iff.mpr ⟨hF, hasc, hdsc⟩

private lemma isBrowder_of_hasClosedFiniteCoker_of_hasFiniteDescent_of_hasSVEPAt
    {T : X →L[ℂ] X} {μ : ℂ}
    (hC : (T - μ • ContinuousLinearMap.id ℂ X).HasClosedFiniteCoker)
    (hdsc : HasFiniteDescent (T - μ • ContinuousLinearMap.id ℂ X).toLinearMap)
    (hsvep : T.HasSVEPAt μ) :
    (T - μ • ContinuousLinearMap.id ℂ X).IsBrowder := by
  set S := T - μ • ContinuousLinearMap.id ℂ X
  obtain ⟨hF, hidx⟩ :=
    isFredholm_and_index_le_zero_of_hasClosedFiniteCoker_of_hasSVEPAt hC hsvep
  have hFL : S.toLinearMap.IsFredholmLinearMap :=
    (LinearMap.isFredholmLinearMap_iff _).mpr ⟨hF.finite_ker, hF.finite_coker⟩
  have hidxL : S.toLinearMap.index ≤ 0 := by rwa [← ContinuousLinearMap.index_def]
  have hasc : HasFiniteAscent S.toLinearMap :=
    (ascent_lt_top_iff _).mp
      ((hFL.ascent_le_descent_of_index_nonpos hidxL).trans_lt ((descent_lt_top_iff _).mpr hdsc))
  exact isBrowder_iff.mpr ⟨hF, hasc, hdsc⟩

private lemma isUnit_of_isSF0_of_hasSVEPAt_of_hasSVEPAt_precomp {T : X →L[ℂ] X} {μ : ℂ}
    (hSF0 : IsSF0 (T - μ • ContinuousLinearMap.id ℂ X))
    (hsvep : T.HasSVEPAt μ)
    (hsvep' : (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X).HasSVEPAt μ) :
    IsUnit (T - μ • ContinuousLinearMap.id ℂ X) := by
  set S := T - μ • ContinuousLinearMap.id ℂ X
  obtain ⟨hsf, hks⟩ := isSF0_iff.mp hSF0
  have hW : S.IsWeyl := isWeyl_of_semiFredholm_of_hasSVEPAt_of_hasSVEPAt_precomp hsf hsvep hsvep'
  have : FiniteDimensional ℂ (X ⧸ S.range) := hW.isFredholm.finite_coker
  rcases hks with hker | hran
  · exact isUnit_iff_bijective.mpr
      (S.bijective_of_injective_of_index_eq_zero (LinearMap.ker_eq_bot.mp hker) hW.index_eq_zero)
  · exact isUnit_iff_bijective.mpr
      (S.bijective_of_surjective_of_index_eq_zero hW.isFredholm.finite_ker
        (LinearMap.range_eq_top.mp hran) hW.index_eq_zero)

private lemma isSF0_of_isUnit {T : X →L[ℂ] X} (hU : IsUnit T) : IsSF0 T :=
  isSF0_iff.mpr ⟨Or.inl hU.isBrowder.isFredholm.isUpperSemiFredholm,
    Or.inl (LinearMap.ker_eq_bot.mpr (isUnit_iff_bijective.mp hU).1)⟩

omit [CompleteSpace X] in
private lemma isOneSidedInvertible_of_isUnit {T : X →L[ℂ] X} (hU : IsUnit T) :
    IsOneSidedInvertible T := by
  obtain ⟨u, rfl⟩ := hU
  exact isOneSidedInvertible_iff.mpr (Or.inl ⟨u.inv, fun x ↦ DFunLike.congr_fun u.inv_val x⟩)

omit [CompleteSpace X] in
private lemma isLeftSemiWeyl_of_isWeyl {T : X →L[ℂ] X} (hW : T.IsWeyl) : IsLeftSemiWeyl T :=
  isLeftSemiWeyl_iff.mpr
    ⟨isLeftSemiFredholm_iff.mpr ⟨hW.isFredholm.closedComplemented_range, hW.isFredholm.finite_ker⟩,
      by rw [extendedIndex_of_isFredholm hW.isFredholm, hW.index_eq_zero]; simp⟩

omit [CompleteSpace X] in
private lemma isRightSemiWeyl_of_isWeyl {T : X →L[ℂ] X} (hW : T.IsWeyl) : IsRightSemiWeyl T :=
  isRightSemiWeyl_iff.mpr ⟨hW.isFredholm.isLowerSemiFredholm,
    by rw [extendedIndex_of_isFredholm hW.isFredholm, hW.index_eq_zero]; simp⟩

omit [CompleteSpace X] in
private lemma isUpperSemiWeyl_of_isWeyl {T : X →L[ℂ] X} (hW : T.IsWeyl) : IsUpperSemiWeyl T :=
  isUpperSemiWeyl_iff.mpr ⟨hW.isFredholm.isUpperSemiFredholm,
    by rw [extendedIndex_of_isFredholm hW.isFredholm, hW.index_eq_zero]; simp⟩

omit [CompleteSpace X] in
private lemma isLowerSemiWeyl_of_isWeyl {T : X →L[ℂ] X} (hW : T.IsWeyl) : IsLowerSemiWeyl T :=
  isLowerSemiWeyl_iff.mpr ⟨hW.isFredholm.hasClosedFiniteCoker,
    by rw [extendedIndex_of_isFredholm hW.isFredholm, hW.index_eq_zero]; simp⟩

omit [CompleteSpace X] in
private lemma index_eq_zero_of_isFredholm_of_extendedIndex_eq_zero {T : X →L[ℂ] X}
    (hF : T.IsFredholm) (h0 : T.extendedIndex = 0) : T.index = 0 := by
  rw [extendedIndex_of_isFredholm hF] at h0
  exact_mod_cast h0

private lemma isWeyl_and_isWeyl_of_isUpperSemiFredholm_of_extendedIndex_le_zero
    {A : X →L[ℂ] X} {B : Y →L[ℂ] Y} {C : Y →L[ℂ] X} {μ : ℂ}
    (hMU : (upperTriangularBlock (A - μ • ContinuousLinearMap.id ℂ X)
      (B - μ • ContinuousLinearMap.id ℂ Y) C).IsUpperSemiFredholm)
    (hMidx : (upperTriangularBlock (A - μ • ContinuousLinearMap.id ℂ X)
      (B - μ • ContinuousLinearMap.id ℂ Y) C).extendedIndex ≤ 0)
    (hAs : (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X).HasSVEPAt μ)
    (hBs : (precomp ℂ B : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y).HasSVEPAt μ) :
    (A - μ • ContinuousLinearMap.id ℂ X).IsWeyl ∧
      (B - μ • ContinuousLinearMap.id ℂ Y).IsWeyl := by
  have hAU := isUpperSemiFredholm_left_of_upperTriangularBlock hMU
  obtain ⟨hAF, hAidx⟩ :=
    isFredholm_and_zero_le_index_of_isUpperSemiFredholm_of_hasSVEPAt_precomp hAU hAs
  have hMs := hasSVEPAt_precomp_upperTriangularBlock (C := C) hAs hBs
  have hM0 : 0 ≤ (upperTriangularBlock A B C -
      μ • ContinuousLinearMap.id ℂ (X × Y)).extendedIndex :=
    lemma2_9_ii_sub (Or.inl (by rwa [upperTriangularBlock_sub_smul_id])) hMs
  rw [upperTriangularBlock_sub_smul_id] at hM0
  have hMF := isFredholm_of_isUpperSemiFredholm_of_zero_le_extendedIndex hMU hM0
  have hBF := (lemma2_4_ii _ _ C).2.1 hAF hMF
  have hBidx := (isFredholm_and_zero_le_index_of_isUpperSemiFredholm_of_hasSVEPAt_precomp
    hBF.isUpperSemiFredholm hBs).2
  have hMeq := index_eq_zero_of_isFredholm_of_extendedIndex_eq_zero hMF (le_antisymm hMidx hM0)
  have hsum : (A - μ • ContinuousLinearMap.id ℂ X).index +
      (B - μ • ContinuousLinearMap.id ℂ Y).index = 0 := by
    rw [← index_upperTriangularBlock hAF hBF C, hMeq]
  exact ⟨isWeyl_iff.mpr ⟨hAF, by omega⟩, isWeyl_iff.mpr ⟨hBF, by omega⟩⟩

private lemma isWeyl_and_isWeyl_of_hasClosedFiniteCoker_of_zero_le_extendedIndex
    {A : X →L[ℂ] X} {B : Y →L[ℂ] Y} {C : Y →L[ℂ] X} {μ : ℂ}
    (hMC : (upperTriangularBlock (A - μ • ContinuousLinearMap.id ℂ X)
      (B - μ • ContinuousLinearMap.id ℂ Y) C).HasClosedFiniteCoker)
    (hMidx : 0 ≤ (upperTriangularBlock (A - μ • ContinuousLinearMap.id ℂ X)
      (B - μ • ContinuousLinearMap.id ℂ Y) C).extendedIndex)
    (hA : A.HasSVEPAt μ) (hBs : B.HasSVEPAt μ) :
    (A - μ • ContinuousLinearMap.id ℂ X).IsWeyl ∧
      (B - μ • ContinuousLinearMap.id ℂ Y).IsWeyl := by
  have hBC := hasClosedFiniteCoker_right_of_upperTriangularBlock hMC
  obtain ⟨hBF, hBidx⟩ :=
    isFredholm_and_index_le_zero_of_hasClosedFiniteCoker_of_hasSVEPAt hBC hBs
  have hMs := hasSVEPAt_upperTriangularBlock (C := C) hA hBs
  have hM0 : (upperTriangularBlock A B C -
      μ • ContinuousLinearMap.id ℂ (X × Y)).extendedIndex ≤ 0 :=
    lemma2_9_i_sub (Or.inr (by rwa [upperTriangularBlock_sub_smul_id])) hMs
  rw [upperTriangularBlock_sub_smul_id] at hM0
  have hMF := isFredholm_of_hasClosedFiniteCoker_of_extendedIndex_le_zero hMC hM0
  have hAF := (lemma2_4_ii _ _ C).2.2 hBF hMF
  have hAidx := (isFredholm_and_index_le_zero_of_hasClosedFiniteCoker_of_hasSVEPAt
    hAF.hasClosedFiniteCoker hA).2
  have hMeq := index_eq_zero_of_isFredholm_of_extendedIndex_eq_zero hMF (le_antisymm hM0 hMidx)
  have hsum : (A - μ • ContinuousLinearMap.id ℂ X).index +
      (B - μ • ContinuousLinearMap.id ℂ Y).index = 0 := by
    rw [← index_upperTriangularBlock hAF hBF C, hMeq]
  exact ⟨isWeyl_iff.mpr ⟨hAF, by omega⟩, isWeyl_iff.mpr ⟨hBF, by omega⟩⟩

/-! ### 1. Remaining Section 2 Browder and Semi-Browder Block Lemmas -/

/-- Two-out-of-three Browder property for upper-triangular operator matrices: if any two of
`A`, `B`, and `M_C` are Browder on complex Banach spaces, then so is the third. -/
theorem lemma2_4_v (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    (A.IsBrowder → B.IsBrowder → (upperTriangularBlock A B C).IsBrowder) ∧
      (A.IsBrowder → (upperTriangularBlock A B C).IsBrowder → B.IsBrowder) ∧
      (B.IsBrowder → (upperTriangularBlock A B C).IsBrowder → A.IsBrowder) := by
  obtain ⟨hF1, hF2, hF3⟩ := lemma2_4_ii A B C
  obtain ⟨hD1, hD2, hD3⟩ := lemma2_4_iv A B C
  refine ⟨fun hA hB ↦ isBrowder_iff_isFredholm_and_isDrazinInvertible.mpr
      ⟨hF1 hA.isFredholm hB.isFredholm,
        hD1 (isDrazinInvertible_of_isBrowder hA) (isDrazinInvertible_of_isBrowder hB)⟩,
    fun hA hM ↦ isBrowder_iff_isFredholm_and_isDrazinInvertible.mpr
      ⟨hF2 hA.isFredholm hM.isFredholm,
        hD2 (isDrazinInvertible_of_isBrowder hA) (isDrazinInvertible_of_isBrowder hM)⟩,
    fun hB hM ↦ isBrowder_iff_isFredholm_and_isDrazinInvertible.mpr
      ⟨hF3 hB.isFredholm hM.isFredholm,
        hD3 (isDrazinInvertible_of_isBrowder hB) (isDrazinInvertible_of_isBrowder hM)⟩⟩

/-- The Browder spectrum of `M_C` is contained in `σ_b(A) ∪ σ_b(B)`. -/
theorem browderSpec_upperTriangularBlock_subset (A : X →L[ℂ] X) (B : Y →L[ℂ] Y)
    (C : Y →L[ℂ] X) :
    browderSpec (upperTriangularBlock A B C) ⊆ browderSpec A ∪ browderSpec B := by
  intro μ hμ; by_contra hnot
  rw [Set.mem_union, not_or, mem_browderSpec_iff, mem_browderSpec_iff, not_not, not_not] at hnot
  rw [mem_browderSpec_iff, upperTriangularBlock_sub_smul_id] at hμ
  exact hμ ((lemma2_4_v _ _ C).1 hnot.1 hnot.2)

/-- Semi-Browder equivalences between `M_C` and `B` when `A` is Browder. -/
theorem lemma2_7_iii {A : X →L[ℂ] X} (hA : A.IsBrowder) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    (IsLeftSemiBrowder (upperTriangularBlock A B C) ↔ IsLeftSemiBrowder B) ∧
      (IsRightSemiBrowder (upperTriangularBlock A B C) ↔ IsRightSemiBrowder B) ∧
      (IsUpperSemiBrowder (upperTriangularBlock A B C) ↔ IsUpperSemiBrowder B) ∧
      (IsLowerSemiBrowder (upperTriangularBlock A B C) ↔ IsLowerSemiBrowder B) := by
  obtain ⟨hl, hr, hu, hc, _⟩ := lemma2_7_v hA.isFredholm B C
  obtain ⟨hasc, hdsc⟩ := lemma2_7_i C (isDrazinInvertible_of_isBrowder hA)
  exact ⟨by rw [isLeftSemiBrowder_iff, isLeftSemiBrowder_iff, hl, hasc],
    by rw [isRightSemiBrowder_iff, isRightSemiBrowder_iff, hr, hdsc],
    by rw [isUpperSemiBrowder_iff, isUpperSemiBrowder_iff, hu, hasc],
    by rw [isLowerSemiBrowder_iff, isLowerSemiBrowder_iff, hc, hdsc]⟩

/-- Semi-Browder equivalences between `M_C` and `A` when `B` is Browder. -/
theorem lemma2_7_iv {B : Y →L[ℂ] Y} (A : X →L[ℂ] X) (hB : B.IsBrowder) (C : Y →L[ℂ] X) :
    (IsLeftSemiBrowder (upperTriangularBlock A B C) ↔ IsLeftSemiBrowder A) ∧
      (IsRightSemiBrowder (upperTriangularBlock A B C) ↔ IsRightSemiBrowder A) ∧
      (IsUpperSemiBrowder (upperTriangularBlock A B C) ↔ IsUpperSemiBrowder A) ∧
      (IsLowerSemiBrowder (upperTriangularBlock A B C) ↔ IsLowerSemiBrowder A) := by
  obtain ⟨hl, hr, hu, hc, _⟩ := lemma2_7_vi A hB.isFredholm C
  obtain ⟨hdsc, hasc⟩ := lemma2_7_ii C (isDrazinInvertible_of_isBrowder hB)
  exact ⟨by rw [isLeftSemiBrowder_iff, isLeftSemiBrowder_iff, hl, hasc],
    by rw [isRightSemiBrowder_iff, isRightSemiBrowder_iff, hr, hdsc],
    by rw [isUpperSemiBrowder_iff, isUpperSemiBrowder_iff, hu, hasc],
    by rw [isLowerSemiBrowder_iff, isLowerSemiBrowder_iff, hc, hdsc]⟩

/-- Inclusion `σ_{rb}(B) ⊆ σ_{rb}(M_C)`. -/
theorem rightSemiBrowderSpec_right_subset_upperTriangularBlock (A : X →L[ℂ] X) (B : Y →L[ℂ] Y)
    (C : Y →L[ℂ] X) :
    rightSemiBrowderSpec B ⊆ rightSemiBrowderSpec (upperTriangularBlock A B C) := by
  intro μ hB
  rw [mem_rightSemiBrowderSpec_iff] at hB ⊢
  intro hM
  rw [upperTriangularBlock_sub_smul_id, isRightSemiBrowder_iff] at hM
  exact hB (isRightSemiBrowder_iff.mpr
    ⟨isLowerSemiFredholm_right_of_upperTriangularBlock hM.1,
      hasFiniteDescent_right_of_upperTriangularBlock hM.2⟩)

/-- Inclusion `σ_{rb}(M_C) ⊆ σ_{rb}(A) ∪ σ_{rb}(B)`. -/
theorem rightSemiBrowderSpec_upperTriangularBlock_subset (A : X →L[ℂ] X) (B : Y →L[ℂ] Y)
    (C : Y →L[ℂ] X) :
    rightSemiBrowderSpec (upperTriangularBlock A B C) ⊆
      rightSemiBrowderSpec A ∪ rightSemiBrowderSpec B := by
  intro μ hM; by_contra hnot
  rw [Set.mem_union, not_or, mem_rightSemiBrowderSpec_iff, mem_rightSemiBrowderSpec_iff,
    not_not, not_not, isRightSemiBrowder_iff, isRightSemiBrowder_iff] at hnot
  have hSF :
      (upperTriangularBlock A B C -
        μ • ContinuousLinearMap.id ℂ (X × Y)).IsLowerSemiFredholm := by
    by_contra h
    have hmem := rightSemiFredholmSpec_upperTriangularBlock_subset A B C
      (mem_rightSemiFredholmSpec_iff.mpr h)
    rcases hmem with hA | hB
    · exact (mem_rightSemiFredholmSpec_iff.mp hA) hnot.1.1
    · exact (mem_rightSemiFredholmSpec_iff.mp hB) hnot.2.1
  rw [upperTriangularBlock_sub_smul_id] at hSF
  rw [mem_rightSemiBrowderSpec_iff, upperTriangularBlock_sub_smul_id] at hM
  exact hM (isRightSemiBrowder_iff.mpr
    ⟨hSF, hasFiniteDescent_upperTriangularBlock C hnot.1.2 hnot.2.2⟩)

/-- Inclusion `σ_{sb}(B) ⊆ σ_{sb}(M_C)`. -/
theorem lowerSemiBrowderSpec_right_subset_upperTriangularBlock (A : X →L[ℂ] X) (B : Y →L[ℂ] Y)
    (C : Y →L[ℂ] X) :
    lowerSemiBrowderSpec B ⊆ lowerSemiBrowderSpec (upperTriangularBlock A B C) := by
  intro μ hB
  rw [mem_lowerSemiBrowderSpec_iff] at hB ⊢
  intro hM
  rw [upperTriangularBlock_sub_smul_id, isLowerSemiBrowder_iff] at hM
  exact hB (isLowerSemiBrowder_iff.mpr
    ⟨hasClosedFiniteCoker_right_of_upperTriangularBlock hM.1,
      hasFiniteDescent_right_of_upperTriangularBlock hM.2⟩)

/-- Inclusion `σ_{sb}(M_C) ⊆ σ_{sb}(A) ∪ σ_{sb}(B)`. -/
theorem lowerSemiBrowderSpec_upperTriangularBlock_subset (A : X →L[ℂ] X) (B : Y →L[ℂ] Y)
    (C : Y →L[ℂ] X) :
    lowerSemiBrowderSpec (upperTriangularBlock A B C) ⊆
      lowerSemiBrowderSpec A ∪ lowerSemiBrowderSpec B := by
  intro μ hM; by_contra hnot
  rw [Set.mem_union, not_or, mem_lowerSemiBrowderSpec_iff, mem_lowerSemiBrowderSpec_iff,
    not_not, not_not, isLowerSemiBrowder_iff, isLowerSemiBrowder_iff] at hnot
  have hSF :
      (upperTriangularBlock A B C -
        μ • ContinuousLinearMap.id ℂ (X × Y)).HasClosedFiniteCoker := by
    by_contra h
    have hmem := lowerSemiFredholmSpec_upperTriangularBlock_subset A B C
      (mem_lowerSemiFredholmSpec_iff.mpr h)
    rcases hmem with hA | hB
    · exact (mem_lowerSemiFredholmSpec_iff.mp hA) hnot.1.1
    · exact (mem_lowerSemiFredholmSpec_iff.mp hB) hnot.2.1
  rw [upperTriangularBlock_sub_smul_id] at hSF
  rw [mem_lowerSemiBrowderSpec_iff, upperTriangularBlock_sub_smul_id] at hM
  exact hM (isLowerSemiBrowder_iff.mpr
    ⟨hSF, hasFiniteDescent_upperTriangularBlock C hnot.1.2 hnot.2.2⟩)

/-- Inclusion `σ_{lb}(A) ⊆ σ_{lb}(M_C)`. -/
theorem leftSemiBrowderSpec_left_subset_upperTriangularBlock (A : X →L[ℂ] X) (B : Y →L[ℂ] Y)
    (C : Y →L[ℂ] X) :
    leftSemiBrowderSpec A ⊆ leftSemiBrowderSpec (upperTriangularBlock A B C) := by
  intro μ hA
  rw [mem_leftSemiBrowderSpec_iff] at hA ⊢
  intro hM
  rw [upperTriangularBlock_sub_smul_id, isLeftSemiBrowder_iff] at hM
  exact hA (isLeftSemiBrowder_iff.mpr
    ⟨isLeftSemiFredholm_left_of_upperTriangularBlock hM.1,
      hasFiniteAscent_left_of_upperTriangularBlock hM.2⟩)

/-- Inclusion `σ_{lb}(M_C) ⊆ σ_{lb}(A) ∪ σ_{lb}(B)`. -/
theorem leftSemiBrowderSpec_upperTriangularBlock_subset (A : X →L[ℂ] X) (B : Y →L[ℂ] Y)
    (C : Y →L[ℂ] X) :
    leftSemiBrowderSpec (upperTriangularBlock A B C) ⊆
      leftSemiBrowderSpec A ∪ leftSemiBrowderSpec B := by
  intro μ hM; by_contra hnot
  rw [Set.mem_union, not_or, mem_leftSemiBrowderSpec_iff, mem_leftSemiBrowderSpec_iff,
    not_not, not_not, isLeftSemiBrowder_iff, isLeftSemiBrowder_iff] at hnot
  have hSF :
      IsLeftSemiFredholm (upperTriangularBlock A B C - μ • ContinuousLinearMap.id ℂ (X × Y)) := by
    by_contra h
    have hmem := leftSemiFredholmSpec_upperTriangularBlock_subset A B C
      (mem_leftSemiFredholmSpec_iff.mpr h)
    rcases hmem with hA | hB
    · exact (mem_leftSemiFredholmSpec_iff.mp hA) hnot.1.1
    · exact (mem_leftSemiFredholmSpec_iff.mp hB) hnot.2.1
  rw [upperTriangularBlock_sub_smul_id] at hSF
  rw [mem_leftSemiBrowderSpec_iff, upperTriangularBlock_sub_smul_id] at hM
  exact hM (isLeftSemiBrowder_iff.mpr
    ⟨hSF, hasFiniteAscent_upperTriangularBlock C hnot.1.2 hnot.2.2⟩)

/-- Inclusion `σ_{ab}(A) ⊆ σ_{ab}(M_C)`. -/
theorem upperSemiBrowderSpec_left_subset_upperTriangularBlock (A : X →L[ℂ] X) (B : Y →L[ℂ] Y)
    (C : Y →L[ℂ] X) :
    upperSemiBrowderSpec A ⊆ upperSemiBrowderSpec (upperTriangularBlock A B C) := by
  intro μ hA
  rw [mem_upperSemiBrowderSpec_iff] at hA ⊢
  intro hM
  rw [upperTriangularBlock_sub_smul_id, isUpperSemiBrowder_iff] at hM
  exact hA (isUpperSemiBrowder_iff.mpr
    ⟨isUpperSemiFredholm_left_of_upperTriangularBlock hM.1,
      hasFiniteAscent_left_of_upperTriangularBlock hM.2⟩)

/-- Inclusion `σ_{ab}(M_C) ⊆ σ_{ab}(A) ∪ σ_{ab}(B)`. -/
theorem upperSemiBrowderSpec_upperTriangularBlock_subset (A : X →L[ℂ] X) (B : Y →L[ℂ] Y)
    (C : Y →L[ℂ] X) :
    upperSemiBrowderSpec (upperTriangularBlock A B C) ⊆
      upperSemiBrowderSpec A ∪ upperSemiBrowderSpec B := by
  intro μ hM; by_contra hnot
  rw [Set.mem_union, not_or, mem_upperSemiBrowderSpec_iff, mem_upperSemiBrowderSpec_iff,
    not_not, not_not, isUpperSemiBrowder_iff, isUpperSemiBrowder_iff] at hnot
  have hSF :
      (upperTriangularBlock A B C - μ • ContinuousLinearMap.id ℂ (X × Y)).IsUpperSemiFredholm := by
    by_contra h
    have hmem := upperSemiFredholmSpec_upperTriangularBlock_subset A B C
      (mem_upperSemiFredholmSpec_iff.mpr h)
    rcases hmem with hA | hB
    · exact (mem_upperSemiFredholmSpec_iff.mp hA) hnot.1.1
    · exact (mem_upperSemiFredholmSpec_iff.mp hB) hnot.2.1
  rw [upperTriangularBlock_sub_smul_id] at hSF
  rw [mem_upperSemiBrowderSpec_iff, upperTriangularBlock_sub_smul_id] at hM
  exact hM (isUpperSemiBrowder_iff.mpr
    ⟨hSF, hasFiniteAscent_upperTriangularBlock C hnot.1.2 hnot.2.2⟩)

/-! ### 2. Introduction Spectral Structure Equations (1)–(6) -/

/-- Equation (1): `σ(M_C) ∪ (S(A*) ∩ S(B)) = σ(A) ∪ σ(B)`. -/
theorem eq1_spec (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    spec (upperTriangularBlock A B C) ∪
        (svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ∩ svepSet B) =
      spec A ∪ spec B := by
  refine Set.Subset.antisymm
    (Set.union_subset (spec_upperTriangularBlock_subset A B C) fun μ hμ ↦
      Or.inr (svepSet_subset_spec B hμ.2)) fun μ hμ ↦ ?_
  by_contra hnot
  rw [Set.mem_union, not_or, mem_spec_iff, not_not, upperTriangularBlock_sub_smul_id] at hnot
  have ⟨hM, hS⟩ := hnot
  obtain ⟨hAL, hBR⟩ := hasLeftInverse_and_hasRightInverse_of_isUnit_upperTriangularBlock hM
  have hA_bb : IsBoundedBelowOp (A - μ • ContinuousLinearMap.id ℂ X) := by
    by_contra h
    exact (mem_leftSpec_iff.mp (approxPointSpec_subset_leftSpec A (mem_approxPointSpec_iff.mpr h)))
      hAL
  have hB_surj : Function.Surjective (B - μ • ContinuousLinearMap.id ℂ Y) :=
    let ⟨S, hS'⟩ := hBR; fun y ↦ ⟨S y, hS' y⟩
  have hAB : IsUnit (A - μ • ContinuousLinearMap.id ℂ X) ∧
      IsUnit (B - μ • ContinuousLinearMap.id ℂ Y) := by
    rw [Set.mem_inter_iff, not_and_or, mem_svepSet_iff, mem_svepSet_iff, not_not, not_not] at hS
    rcases hS with hAs | hBs
    · have hAu := isUnit_of_isBoundedBelowOp_of_hasSVEPAt_precomp hA_bb hAs
      exact ⟨hAu, (lemma2_4_i _ _ C).2.1 hAu hM⟩
    · have hBu := isUnit_of_surjective_of_hasSVEPAt hB_surj hBs
      exact ⟨(lemma2_4_i _ _ C).2.2 hBu hM, hBu⟩
  rcases hμ with hA | hB
  · exact (mem_spec_iff.mp hA) hAB.1
  · exact (mem_spec_iff.mp hB) hAB.2

/-- Equation (2): `σ_e(M_C) ∪ (S(A*) ∩ S(B)) = σ_e(A) ∪ σ_e(B) ∪ (S(A*) ∩ S(B))`. -/
theorem eq2_essentialSpec (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    essentialSpec (upperTriangularBlock A B C) ∪
        (svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ∩ svepSet B) =
      essentialSpec A ∪ essentialSpec B ∪
        (svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ∩ svepSet B) := by
  refine Set.Subset.antisymm
    (Set.union_subset_union_left _ (essentialSpec_upperTriangularBlock_subset A B C))
    (Set.union_subset (fun μ hμ ↦ ?_) Set.subset_union_right)
  by_contra hnot
  rw [Set.mem_union, not_or, mem_essentialSpec_iff, not_not,
    upperTriangularBlock_sub_smul_id] at hnot
  have ⟨hM, hS⟩ := hnot
  have hAU := isUpperSemiFredholm_left_of_upperTriangularBlock hM.isUpperSemiFredholm
  have hBC := hasClosedFiniteCoker_right_of_upperTriangularBlock hM.hasClosedFiniteCoker
  rw [Set.mem_inter_iff, not_and_or, mem_svepSet_iff, mem_svepSet_iff, not_not, not_not] at hS
  have hAB : (A - μ • ContinuousLinearMap.id ℂ X).IsFredholm ∧
      (B - μ • ContinuousLinearMap.id ℂ Y).IsFredholm := by
    rcases hS with hAs | hBs
    · have hAF := (isFredholm_and_zero_le_index_of_isUpperSemiFredholm_of_hasSVEPAt_precomp
        hAU hAs).1
      exact ⟨hAF, (lemma2_4_ii _ _ C).2.1 hAF hM⟩
    · have hBF := (isFredholm_and_index_le_zero_of_hasClosedFiniteCoker_of_hasSVEPAt hBC hBs).1
      exact ⟨(lemma2_4_ii _ _ C).2.2 hBF hM, hBF⟩
  rcases hμ with hA | hB
  · exact (mem_essentialSpec_iff.mp hA) hAB.1
  · exact (mem_essentialSpec_iff.mp hB) hAB.2

/-- Equation (3): `σ_w(M_C) ∪ (S(A) ∩ S(B*)) ∪ (S(A*) ∩ S(B)) =
σ_w(A) ∪ σ_w(B) ∪ (S(A) ∩ S(B*)) ∪ (S(A*) ∩ S(B))`. -/
theorem eq3_weylSpec (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    weylSpec (upperTriangularBlock A B C) ∪
        (svepSet A ∩ svepSet (precomp ℂ B : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y)) ∪
        (svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ∩ svepSet B) =
      weylSpec A ∪ weylSpec B ∪
        (svepSet A ∩ svepSet (precomp ℂ B : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y)) ∪
        (svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ∩ svepSet B) := by
  refine Set.Subset.antisymm
    (Set.union_subset_union_left _
      (Set.union_subset_union_left _ (weylSpec_upperTriangularBlock_subset A B C)))
    (Set.union_subset (Set.union_subset (fun μ hμ ↦ ?_)
      (Set.subset_union_of_subset_left Set.subset_union_right _)) Set.subset_union_right)
  by_contra hnot
  rw [Set.mem_union, not_or, Set.mem_union, not_or, mem_weylSpec_iff, not_not,
    upperTriangularBlock_sub_smul_id] at hnot
  obtain ⟨⟨hMW, hS1⟩, hS2⟩ := hnot
  have hMF : (upperTriangularBlock (A - μ • ContinuousLinearMap.id ℂ X)
      (B - μ • ContinuousLinearMap.id ℂ Y) C).IsFredholm := hMW.isFredholm
  have hAU := isUpperSemiFredholm_left_of_upperTriangularBlock hMF.isUpperSemiFredholm
  have hBC := hasClosedFiniteCoker_right_of_upperTriangularBlock hMF.hasClosedFiniteCoker
  rw [Set.mem_inter_iff, not_and_or, mem_svepSet_iff, mem_svepSet_iff, not_not, not_not] at hS1 hS2
  have hAF_BF : (A - μ • ContinuousLinearMap.id ℂ X).IsFredholm ∧
      (B - μ • ContinuousLinearMap.id ℂ Y).IsFredholm := by
    rcases hS2 with hAs | hBs
    · have hAF := (isFredholm_and_zero_le_index_of_isUpperSemiFredholm_of_hasSVEPAt_precomp
        hAU hAs).1
      exact ⟨hAF, (lemma2_4_ii _ _ C).2.1 hAF hMF⟩
    · have hBF := (isFredholm_and_index_le_zero_of_hasClosedFiniteCoker_of_hasSVEPAt hBC hBs).1
      exact ⟨(lemma2_4_ii _ _ C).2.2 hBF hMF, hBF⟩
  obtain ⟨hAF, hBF⟩ := hAF_BF
  have hsum : (A - μ • ContinuousLinearMap.id ℂ X).index +
      (B - μ • ContinuousLinearMap.id ℂ Y).index = 0 := by
    rw [← index_upperTriangularBlock hAF hBF C, hMW.index_eq_zero]
  have hAW_BW : (A - μ • ContinuousLinearMap.id ℂ X).IsWeyl ∧
      (B - μ • ContinuousLinearMap.id ℂ Y).IsWeyl := by
    rcases hS1 with hA | hBs' <;> rcases hS2 with hAs' | hB
    · have hAW := isWeyl_of_semiFredholm_of_hasSVEPAt_of_hasSVEPAt_precomp
        (Or.inl hAU) hA hAs'
      exact ⟨hAW, (lemma2_4_iii _ _ C).2.1 hAW hMW⟩
    · have hiA := (isFredholm_and_index_le_zero_of_hasClosedFiniteCoker_of_hasSVEPAt
        hAF.hasClosedFiniteCoker hA).2
      have hiB := (isFredholm_and_index_le_zero_of_hasClosedFiniteCoker_of_hasSVEPAt hBC hB).2
      exact ⟨isWeyl_iff.mpr ⟨hAF, by omega⟩, isWeyl_iff.mpr ⟨hBF, by omega⟩⟩
    · have hiA := (isFredholm_and_zero_le_index_of_isUpperSemiFredholm_of_hasSVEPAt_precomp
        hAU hAs').2
      have hiB := (isFredholm_and_zero_le_index_of_isUpperSemiFredholm_of_hasSVEPAt_precomp
        hBF.isUpperSemiFredholm hBs').2
      exact ⟨isWeyl_iff.mpr ⟨hAF, by omega⟩, isWeyl_iff.mpr ⟨hBF, by omega⟩⟩
    · have hBW := isWeyl_of_semiFredholm_of_hasSVEPAt_of_hasSVEPAt_precomp
        (Or.inr hBC) hB hBs'
      exact ⟨(lemma2_4_iii _ _ C).2.2 hBW hMW, hBW⟩
  rcases hμ with hA | hB
  · exact (mem_weylSpec_iff.mp hA) hAW_BW.1
  · exact (mem_weylSpec_iff.mp hB) hAW_BW.2

omit [CompleteSpace X] in
/-- Equation (4): `σ_{su}(M_C) ∪ S(B) = σ_{su}(A) ∪ σ_{su}(B) ∪ S(B)`. -/
theorem eq4_defectSpec (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    defectSpec (upperTriangularBlock A B C) ∪ svepSet B =
      defectSpec A ∪ defectSpec B ∪ svepSet B := by
  refine Set.Subset.antisymm
    (Set.union_subset_union_left _ (defectSpec_upperTriangularBlock_subset A B C))
    (Set.union_subset (fun μ hμ ↦ ?_) Set.subset_union_right)
  by_contra hnot
  rw [Set.mem_union, not_or, mem_defectSpec_iff, not_not, mem_svepSet_iff, not_not,
    upperTriangularBlock_sub_smul_id] at hnot
  obtain ⟨hM, hBs⟩ := hnot
  have hBsurj := surjective_right_of_upperTriangularBlock hM
  have hBu := isUnit_of_surjective_of_hasSVEPAt hBsurj hBs
  have hAsurj := (lemma2_7_xii _ hBu C).1.mp hM
  rcases hμ with hA | hB
  · exact (mem_defectSpec_iff.mp hA) hAsurj
  · exact (mem_defectSpec_iff.mp hB) hBsurj

/-- Equation (5): `σ_a(M_C) ∪ S(A*) = σ_a(A) ∪ σ_a(B) ∪ S(A*)`. -/
theorem eq5_approxPointSpec (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    approxPointSpec (upperTriangularBlock A B C) ∪
        svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) =
      approxPointSpec A ∪ approxPointSpec B ∪
        svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) := by
  refine Set.Subset.antisymm
    (Set.union_subset_union_left _ (approxPointSpec_upperTriangularBlock_subset A B C))
    (Set.union_subset (fun μ hμ ↦ ?_) Set.subset_union_right)
  by_contra hnot
  rw [Set.mem_union, not_or, mem_approxPointSpec_iff, not_not, mem_svepSet_iff, not_not,
    upperTriangularBlock_sub_smul_id] at hnot
  obtain ⟨hM, hAs⟩ := hnot
  have hAbb := isBoundedBelowOp_left_of_upperTriangularBlock hM
  have hAu := isUnit_of_isBoundedBelowOp_of_hasSVEPAt_precomp hAbb hAs
  have hBbb := (lemma2_7_xi hAu _ C).1.mp hM
  rcases hμ with hA | hB
  · exact (mem_approxPointSpec_iff.mp hA) hAbb
  · exact (mem_approxPointSpec_iff.mp hB) hBbb

/-- Equation (6): `σ_{aw}(M_C) ∪ (S(A) ∩ S(B*)) ∪ S(A*) =
σ_{aw}(A) ∪ σ_{aw}(B) ∪ (S(A) ∩ S(B*)) ∪ S(A*)`. -/
theorem eq6_upperSemiWeylSpec (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    upperSemiWeylSpec (upperTriangularBlock A B C) ∪
        (svepSet A ∩ svepSet (precomp ℂ B : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y)) ∪
        svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) =
      upperSemiWeylSpec A ∪ upperSemiWeylSpec B ∪
        (svepSet A ∩ svepSet (precomp ℂ B : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y)) ∪
        svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) := by
  refine Set.Subset.antisymm
    (Set.union_subset_union_left _
      (Set.union_subset_union_left _ (upperSemiWeylSpec_upperTriangularBlock_subset A B C)))
    (Set.union_subset (Set.union_subset (fun μ hμ ↦ ?_)
      (Set.subset_union_of_subset_left Set.subset_union_right _)) Set.subset_union_right)
  by_contra hnot
  rw [Set.mem_union, not_or, Set.mem_union, not_or, mem_upperSemiWeylSpec_iff, not_not,
    mem_svepSet_iff, not_not, upperTriangularBlock_sub_smul_id] at hnot
  obtain ⟨⟨hM, hS1⟩, hAs⟩ := hnot
  obtain ⟨hMU, hMidx⟩ := isUpperSemiWeyl_iff.mp hM
  have hAU := isUpperSemiFredholm_left_of_upperTriangularBlock hMU
  rw [Set.mem_inter_iff, not_and_or, mem_svepSet_iff, mem_svepSet_iff, not_not, not_not] at hS1
  have hAB : IsUpperSemiWeyl (A - μ • ContinuousLinearMap.id ℂ X) ∧
      IsUpperSemiWeyl (B - μ • ContinuousLinearMap.id ℂ Y) := by
    rcases hS1 with hA | hBs
    · have hAW := isWeyl_of_semiFredholm_of_hasSVEPAt_of_hasSVEPAt_precomp (Or.inl hAU) hA hAs
      exact ⟨isUpperSemiWeyl_of_isWeyl hAW, (lemma2_7_vii hAW _ C).2.2.1.mp hM⟩
    · obtain ⟨hAW, hBW⟩ :=
        isWeyl_and_isWeyl_of_isUpperSemiFredholm_of_extendedIndex_le_zero hMU hMidx hAs hBs
      exact ⟨isUpperSemiWeyl_of_isWeyl hAW, isUpperSemiWeyl_of_isWeyl hBW⟩
  rcases hμ with hA | hB
  · exact (mem_upperSemiWeylSpec_iff.mp hA) hAB.1
  · exact (mem_upperSemiWeylSpec_iff.mp hB) hAB.2

/-! ### 3. Section 3 Main Theorems (20 Spectra) -/

/-- Theorem 3.1: `σ_D(M_C) ∪ (S(A*) ∩ S(B)) = σ_D(A) ∪ σ_D(B)`. -/
theorem theorem3_1 (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    drazinSpec (upperTriangularBlock A B C) ∪
        (svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ∩ svepSet B) =
      drazinSpec A ∪ drazinSpec B := by
  refine Set.Subset.antisymm
    (Set.union_subset (drazinSpec_upperTriangularBlock_subset_union A B C) fun μ hμ ↦
      Or.inr (svepSet_subset_drazinSpec B hμ.2)) fun μ hμ ↦ ?_
  by_contra hnot
  rw [Set.mem_union, not_or, mem_drazinSpec_iff, not_not, upperTriangularBlock_sub_smul_id] at hnot
  obtain ⟨hM, hS⟩ := hnot
  obtain ⟨⟨hdscB, _⟩, ⟨hdscA', _⟩⟩ := lemma2_2 hM
  rw [Set.mem_inter_iff, not_and_or, mem_svepSet_iff, mem_svepSet_iff, not_not, not_not] at hS
  have hAB : IsDrazinInvertible (A - μ • ContinuousLinearMap.id ℂ X) ∧
      IsDrazinInvertible (B - μ • ContinuousLinearMap.id ℂ Y) := by
    rcases hS with hAs | hBs
    · rw [precomp_sub_smul_id] at hdscA'
      have hAD' := isDrazinInvertible_of_hasSVEPAt_of_hasFiniteDescent hAs hdscA'
      rw [← precomp_sub_smul_id, isDrazinInvertible_precomp_iff] at hAD'
      exact ⟨hAD', (lemma2_4_iv _ _ C).2.1 hAD' hM⟩
    · have hBD := isDrazinInvertible_of_hasSVEPAt_of_hasFiniteDescent hBs hdscB
      exact ⟨(lemma2_4_iv _ _ C).2.2 hBD hM, hBD⟩
  rcases hμ with hA | hB
  · exact (mem_drazinSpec_iff.mp hA) hAB.1
  · exact (mem_drazinSpec_iff.mp hB) hAB.2

/-- Theorem 3.2: `σ_b(M_C) ∪ (S(A*) ∩ S(B)) = σ_b(A) ∪ σ_b(B)`. -/
theorem theorem3_2 (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    browderSpec (upperTriangularBlock A B C) ∪
        (svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ∩ svepSet B) =
      browderSpec A ∪ browderSpec B := by
  refine Set.Subset.antisymm
    (Set.union_subset (browderSpec_upperTriangularBlock_subset A B C) fun μ hμ ↦
      Or.inr (drazinSpec_subset_browderSpec B (svepSet_subset_drazinSpec B hμ.2))) fun μ hμ ↦ ?_
  by_contra hnot
  rw [Set.mem_union, not_or, mem_browderSpec_iff, not_not] at hnot
  obtain ⟨hM, hS⟩ := hnot
  have hnotF : μ ∉ essentialSpec A ∪ essentialSpec B := by
    intro hF
    have hmem : μ ∈ essentialSpec (upperTriangularBlock A B C) ∪
        (svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ∩ svepSet B) := by
      rw [eq2_essentialSpec A B C]
      exact Or.inl hF
    rcases hmem with hMe | hSe
    · exact (mem_essentialSpec_iff.mp hMe) hM.isFredholm
    · exact hS hSe
  have hnotD : μ ∉ drazinSpec A ∪ drazinSpec B := by
    intro hD
    have hmem : μ ∈ drazinSpec (upperTriangularBlock A B C) ∪
        (svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ∩ svepSet B) := by
      rw [theorem3_1 A B C]
      exact hD
    rcases hmem with hMd | hSd
    · exact (mem_drazinSpec_iff.mp hMd) (isDrazinInvertible_of_isBrowder hM)
    · exact hS hSd
  rw [Set.mem_union, not_or, mem_essentialSpec_iff, mem_essentialSpec_iff,
    not_not, not_not] at hnotF
  rw [Set.mem_union, not_or, mem_drazinSpec_iff, mem_drazinSpec_iff, not_not, not_not] at hnotD
  rcases hμ with hA | hB
  · exact (mem_browderSpec_iff.mp hA)
      (isBrowder_iff_isFredholm_and_isDrazinInvertible.mpr ⟨hnotF.1, hnotD.1⟩)
  · exact (mem_browderSpec_iff.mp hB)
      (isBrowder_iff_isFredholm_and_isDrazinInvertible.mpr ⟨hnotF.2, hnotD.2⟩)

omit [CompleteSpace X] in
/-- Theorem 3.3 (`σ_{des}`): `σ_{des}(M_C) ∪ S(B) = σ_{des}(A) ∪ σ_{des}(B) ∪ S(B)`. -/
theorem theorem3_3_descentSpec (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    descentSpec (upperTriangularBlock A B C) ∪ svepSet B =
      descentSpec A ∪ descentSpec B ∪ svepSet B := by
  refine Set.Subset.antisymm
    (Set.union_subset_union_left _ (descentSpec_upperTriangularBlock_subset_union A B C))
    (Set.union_subset (fun μ hμ ↦ ?_) Set.subset_union_right)
  by_contra hnot
  rw [Set.mem_union, not_or, mem_descentSpec_iff, not_not, mem_svepSet_iff, not_not,
    upperTriangularBlock_sub_smul_id] at hnot
  obtain ⟨hM, hBs⟩ := hnot
  have hBdsc := hasFiniteDescent_right_of_upperTriangularBlock hM
  have hBD := isDrazinInvertible_of_hasSVEPAt_of_hasFiniteDescent hBs hBdsc
  have hAdsc := (lemma2_7_ii C hBD).1.mp hM
  rcases hμ with hA | hB
  · exact (mem_descentSpec_iff.mp hA) hAdsc
  · exact (mem_descentSpec_iff.mp hB) hBdsc

/-- Theorem 3.3 (`σ_r`): `σ_r(M_C) ∪ S(B) = σ_r(A) ∪ σ_r(B) ∪ S(B)`. -/
theorem theorem3_3_rightSpec (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    rightSpec (upperTriangularBlock A B C) ∪ svepSet B =
      rightSpec A ∪ rightSpec B ∪ svepSet B := by
  refine Set.Subset.antisymm
    (Set.union_subset_union_left _ (rightSpec_upperTriangularBlock_subset A B C))
    (Set.union_subset (fun μ hμ ↦ ?_) Set.subset_union_right)
  by_contra hnot
  rw [Set.mem_union, not_or, mem_rightSpec_iff, not_not, mem_svepSet_iff, not_not,
    upperTriangularBlock_sub_smul_id] at hnot
  obtain ⟨hM, hBs⟩ := hnot
  have hBR := hasRightInverse_right_of_upperTriangularBlock hM
  have hBsurj : Function.Surjective (B - μ • ContinuousLinearMap.id ℂ Y) :=
    let ⟨S, hS⟩ := hBR; fun y ↦ ⟨S y, hS y⟩
  have hBu := isUnit_of_surjective_of_hasSVEPAt hBsurj hBs
  have hAR := (lemma2_7_x _ hBu C).2.1.mp hM
  rcases hμ with hA | hB
  · exact (mem_rightSpec_iff.mp hA) hAR
  · exact (mem_rightSpec_iff.mp hB) hBR

/-- Theorem 3.3 (`σ_{rb}`): `σ_{rb}(M_C) ∪ S(B) = σ_{rb}(A) ∪ σ_{rb}(B) ∪ S(B)`. -/
theorem theorem3_3_rightSemiBrowderSpec (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    rightSemiBrowderSpec (upperTriangularBlock A B C) ∪ svepSet B =
      rightSemiBrowderSpec A ∪ rightSemiBrowderSpec B ∪ svepSet B := by
  refine Set.Subset.antisymm
    (Set.union_subset_union_left _ (rightSemiBrowderSpec_upperTriangularBlock_subset A B C))
    (Set.union_subset (fun μ hμ ↦ ?_) Set.subset_union_right)
  by_contra hnot
  rw [Set.mem_union, not_or, mem_rightSemiBrowderSpec_iff, not_not, mem_svepSet_iff, not_not,
    upperTriangularBlock_sub_smul_id] at hnot
  obtain ⟨hM, hBs⟩ := hnot
  obtain ⟨hMl, hMdsc⟩ := isRightSemiBrowder_iff.mp hM
  have hBl := isLowerSemiFredholm_right_of_upperTriangularBlock hMl
  have hBdsc := hasFiniteDescent_right_of_upperTriangularBlock hMdsc
  have hBb := isBrowder_of_hasClosedFiniteCoker_of_hasFiniteDescent_of_hasSVEPAt
    hBl.hasClosedFiniteCoker hBdsc hBs
  have hArb := (lemma2_7_iv _ hBb C).2.1.mp hM
  rcases hμ with hA | hB
  · exact (mem_rightSemiBrowderSpec_iff.mp hA) hArb
  · exact (mem_rightSemiBrowderSpec_iff.mp hB) (isRightSemiBrowder_iff.mpr ⟨hBl, hBdsc⟩)

/-- Theorem 3.3 (`σ_{sb}`): `σ_{sb}(M_C) ∪ S(B) = σ_{sb}(A) ∪ σ_{sb}(B) ∪ S(B)`. -/
theorem theorem3_3_lowerSemiBrowderSpec (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    lowerSemiBrowderSpec (upperTriangularBlock A B C) ∪ svepSet B =
      lowerSemiBrowderSpec A ∪ lowerSemiBrowderSpec B ∪ svepSet B := by
  refine Set.Subset.antisymm
    (Set.union_subset_union_left _ (lowerSemiBrowderSpec_upperTriangularBlock_subset A B C))
    (Set.union_subset (fun μ hμ ↦ ?_) Set.subset_union_right)
  by_contra hnot
  rw [Set.mem_union, not_or, mem_lowerSemiBrowderSpec_iff, not_not, mem_svepSet_iff, not_not,
    upperTriangularBlock_sub_smul_id] at hnot
  obtain ⟨hM, hBs⟩ := hnot
  obtain ⟨hMc, hMdsc⟩ := isLowerSemiBrowder_iff.mp hM
  have hBc := hasClosedFiniteCoker_right_of_upperTriangularBlock hMc
  have hBdsc := hasFiniteDescent_right_of_upperTriangularBlock hMdsc
  have hBb := isBrowder_of_hasClosedFiniteCoker_of_hasFiniteDescent_of_hasSVEPAt hBc hBdsc hBs
  have hAsb := (lemma2_7_iv _ hBb C).2.2.2.mp hM
  rcases hμ with hA | hB
  · exact (mem_lowerSemiBrowderSpec_iff.mp hA) hAsb
  · exact (mem_lowerSemiBrowderSpec_iff.mp hB) (isLowerSemiBrowder_iff.mpr ⟨hBc, hBdsc⟩)

/-- Theorem 3.3 (`σ_{re}`): `σ_{re}(M_C) ∪ S(B) = σ_{re}(A) ∪ σ_{re}(B) ∪ S(B)`. -/
theorem theorem3_3_rightSemiFredholmSpec (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    rightSemiFredholmSpec (upperTriangularBlock A B C) ∪ svepSet B =
      rightSemiFredholmSpec A ∪ rightSemiFredholmSpec B ∪ svepSet B := by
  refine Set.Subset.antisymm
    (Set.union_subset_union_left _ (rightSemiFredholmSpec_upperTriangularBlock_subset A B C))
    (Set.union_subset (fun μ hμ ↦ ?_) Set.subset_union_right)
  by_contra hnot
  rw [Set.mem_union, not_or, mem_rightSemiFredholmSpec_iff, not_not, mem_svepSet_iff, not_not,
    upperTriangularBlock_sub_smul_id] at hnot
  obtain ⟨hM, hBs⟩ := hnot
  have hBl := isLowerSemiFredholm_right_of_upperTriangularBlock hM
  have hBF := (isFredholm_and_index_le_zero_of_hasClosedFiniteCoker_of_hasSVEPAt
    hBl.hasClosedFiniteCoker hBs).1
  have hAl := (lemma2_7_vi _ hBF C).2.1.mp hM
  rcases hμ with hA | hB
  · exact (mem_rightSemiFredholmSpec_iff.mp hA) hAl
  · exact (mem_rightSemiFredholmSpec_iff.mp hB) hBl

/-- Theorem 3.3 (`σ_{SF-}`): `σ_{SF-}(M_C) ∪ S(B) = σ_{SF-}(A) ∪ σ_{SF-}(B) ∪ S(B)`. -/
theorem theorem3_3_lowerSemiFredholmSpec (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    lowerSemiFredholmSpec (upperTriangularBlock A B C) ∪ svepSet B =
      lowerSemiFredholmSpec A ∪ lowerSemiFredholmSpec B ∪ svepSet B := by
  refine Set.Subset.antisymm
    (Set.union_subset_union_left _ (lowerSemiFredholmSpec_upperTriangularBlock_subset A B C))
    (Set.union_subset (fun μ hμ ↦ ?_) Set.subset_union_right)
  by_contra hnot
  rw [Set.mem_union, not_or, mem_lowerSemiFredholmSpec_iff, not_not, mem_svepSet_iff, not_not,
    upperTriangularBlock_sub_smul_id] at hnot
  obtain ⟨hM, hBs⟩ := hnot
  have hBc := hasClosedFiniteCoker_right_of_upperTriangularBlock hM
  have hBF := (isFredholm_and_index_le_zero_of_hasClosedFiniteCoker_of_hasSVEPAt hBc hBs).1
  have hAc := (lemma2_7_vi _ hBF C).2.2.2.1.mp hM
  rcases hμ with hA | hB
  · exact (mem_lowerSemiFredholmSpec_iff.mp hA) hAc
  · exact (mem_lowerSemiFredholmSpec_iff.mp hB) hBc

/-- Theorem 3.3 (combined): equation (4) form for `σ_{des}`, `σ_r`, `σ_{rb}`, `σ_{sb}`,
`σ_{re}`, and `σ_{SF-}`. -/
theorem theorem3_3 (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    (descentSpec (upperTriangularBlock A B C) ∪ svepSet B =
        descentSpec A ∪ descentSpec B ∪ svepSet B) ∧
      (rightSpec (upperTriangularBlock A B C) ∪ svepSet B =
        rightSpec A ∪ rightSpec B ∪ svepSet B) ∧
      (rightSemiBrowderSpec (upperTriangularBlock A B C) ∪ svepSet B =
        rightSemiBrowderSpec A ∪ rightSemiBrowderSpec B ∪ svepSet B) ∧
      (lowerSemiBrowderSpec (upperTriangularBlock A B C) ∪ svepSet B =
        lowerSemiBrowderSpec A ∪ lowerSemiBrowderSpec B ∪ svepSet B) ∧
      (rightSemiFredholmSpec (upperTriangularBlock A B C) ∪ svepSet B =
        rightSemiFredholmSpec A ∪ rightSemiFredholmSpec B ∪ svepSet B) ∧
      (lowerSemiFredholmSpec (upperTriangularBlock A B C) ∪ svepSet B =
        lowerSemiFredholmSpec A ∪ lowerSemiFredholmSpec B ∪ svepSet B) :=
  ⟨theorem3_3_descentSpec A B C, theorem3_3_rightSpec A B C,
    theorem3_3_rightSemiBrowderSpec A B C, theorem3_3_lowerSemiBrowderSpec A B C,
    theorem3_3_rightSemiFredholmSpec A B C, theorem3_3_lowerSemiFredholmSpec A B C⟩

/-- Theorem 3.4 (`σ_l`): `σ_l(M_C) ∪ S(A*) = σ_l(A) ∪ σ_l(B) ∪ S(A*)`. -/
theorem theorem3_4_leftSpec (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    leftSpec (upperTriangularBlock A B C) ∪
        svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) =
      leftSpec A ∪ leftSpec B ∪
        svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) := by
  refine Set.Subset.antisymm
    (Set.union_subset_union_left _ (leftSpec_upperTriangularBlock_subset A B C))
    (Set.union_subset (fun μ hμ ↦ ?_) Set.subset_union_right)
  by_contra hnot
  rw [Set.mem_union, not_or, mem_leftSpec_iff, not_not, mem_svepSet_iff, not_not,
    upperTriangularBlock_sub_smul_id] at hnot
  obtain ⟨hM, hAs⟩ := hnot
  have hAL := hasLeftInverse_left_of_upperTriangularBlock hM
  have hAbb : IsBoundedBelowOp (A - μ • ContinuousLinearMap.id ℂ X) := by
    by_contra h
    exact (mem_leftSpec_iff.mp (approxPointSpec_subset_leftSpec A (mem_approxPointSpec_iff.mpr h)))
      hAL
  have hAu := isUnit_of_isBoundedBelowOp_of_hasSVEPAt_precomp hAbb hAs
  have hBL := (lemma2_7_ix hAu _ C).1.mp hM
  rcases hμ with hA | hB
  · exact (mem_leftSpec_iff.mp hA) hAL
  · exact (mem_leftSpec_iff.mp hB) hBL

/-- Theorem 3.4 (`σ_{lb}`): `σ_{lb}(M_C) ∪ S(A*) = σ_{lb}(A) ∪ σ_{lb}(B) ∪ S(A*)`. -/
theorem theorem3_4_leftSemiBrowderSpec (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    leftSemiBrowderSpec (upperTriangularBlock A B C) ∪
        svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) =
      leftSemiBrowderSpec A ∪ leftSemiBrowderSpec B ∪
        svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) := by
  refine Set.Subset.antisymm
    (Set.union_subset_union_left _ (leftSemiBrowderSpec_upperTriangularBlock_subset A B C))
    (Set.union_subset (fun μ hμ ↦ ?_) Set.subset_union_right)
  by_contra hnot
  rw [Set.mem_union, not_or, mem_leftSemiBrowderSpec_iff, not_not, mem_svepSet_iff, not_not,
    upperTriangularBlock_sub_smul_id] at hnot
  obtain ⟨hM, hAs⟩ := hnot
  obtain ⟨hMl, hMasc⟩ := isLeftSemiBrowder_iff.mp hM
  have hAl := isLeftSemiFredholm_left_of_upperTriangularBlock hMl
  have hAasc := hasFiniteAscent_left_of_upperTriangularBlock hMasc
  have hAb := isBrowder_of_isUpperSemiFredholm_of_hasFiniteAscent_of_hasSVEPAt_precomp
    (isLeftSemiFredholm_iff_isUpperSemiFredholm_and_closedComplemented_range.mp hAl).1 hAasc hAs
  have hBlb := (lemma2_7_iii hAb _ C).1.mp hM
  rcases hμ with hA | hB
  · exact (mem_leftSemiBrowderSpec_iff.mp hA) (isLeftSemiBrowder_iff.mpr ⟨hAl, hAasc⟩)
  · exact (mem_leftSemiBrowderSpec_iff.mp hB) hBlb

/-- Theorem 3.4 (`σ_{ab}`): `σ_{ab}(M_C) ∪ S(A*) = σ_{ab}(A) ∪ σ_{ab}(B) ∪ S(A*)`. -/
theorem theorem3_4_upperSemiBrowderSpec (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    upperSemiBrowderSpec (upperTriangularBlock A B C) ∪
        svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) =
      upperSemiBrowderSpec A ∪ upperSemiBrowderSpec B ∪
        svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) := by
  refine Set.Subset.antisymm
    (Set.union_subset_union_left _ (upperSemiBrowderSpec_upperTriangularBlock_subset A B C))
    (Set.union_subset (fun μ hμ ↦ ?_) Set.subset_union_right)
  by_contra hnot
  rw [Set.mem_union, not_or, mem_upperSemiBrowderSpec_iff, not_not, mem_svepSet_iff, not_not,
    upperTriangularBlock_sub_smul_id] at hnot
  obtain ⟨hM, hAs⟩ := hnot
  obtain ⟨hMu, hMasc⟩ := isUpperSemiBrowder_iff.mp hM
  have hAu := isUpperSemiFredholm_left_of_upperTriangularBlock hMu
  have hAasc := hasFiniteAscent_left_of_upperTriangularBlock hMasc
  have hAb := isBrowder_of_isUpperSemiFredholm_of_hasFiniteAscent_of_hasSVEPAt_precomp
    hAu hAasc hAs
  have hBub := (lemma2_7_iii hAb _ C).2.2.1.mp hM
  rcases hμ with hA | hB
  · exact (mem_upperSemiBrowderSpec_iff.mp hA) (isUpperSemiBrowder_iff.mpr ⟨hAu, hAasc⟩)
  · exact (mem_upperSemiBrowderSpec_iff.mp hB) hBub

/-- Theorem 3.4 (`σ_{le}`): `σ_{le}(M_C) ∪ S(A*) = σ_{le}(A) ∪ σ_{le}(B) ∪ S(A*)`. -/
theorem theorem3_4_leftSemiFredholmSpec (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    leftSemiFredholmSpec (upperTriangularBlock A B C) ∪
        svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) =
      leftSemiFredholmSpec A ∪ leftSemiFredholmSpec B ∪
        svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) := by
  refine Set.Subset.antisymm
    (Set.union_subset_union_left _ (leftSemiFredholmSpec_upperTriangularBlock_subset A B C))
    (Set.union_subset (fun μ hμ ↦ ?_) Set.subset_union_right)
  by_contra hnot
  rw [Set.mem_union, not_or, mem_leftSemiFredholmSpec_iff, not_not, mem_svepSet_iff, not_not,
    upperTriangularBlock_sub_smul_id] at hnot
  obtain ⟨hM, hAs⟩ := hnot
  have hAl := isLeftSemiFredholm_left_of_upperTriangularBlock hM
  have hAF := (isFredholm_and_zero_le_index_of_isUpperSemiFredholm_of_hasSVEPAt_precomp
    (isLeftSemiFredholm_iff_isUpperSemiFredholm_and_closedComplemented_range.mp hAl).1 hAs).1
  have hBl := (lemma2_7_v hAF _ C).1.mp hM
  rcases hμ with hA | hB
  · exact (mem_leftSemiFredholmSpec_iff.mp hA) hAl
  · exact (mem_leftSemiFredholmSpec_iff.mp hB) hBl

/-- Theorem 3.4 (`σ_{SF+}`): `σ_{SF+}(M_C) ∪ S(A*) = σ_{SF+}(A) ∪ σ_{SF+}(B) ∪ S(A*)`. -/
theorem theorem3_4_upperSemiFredholmSpec (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    upperSemiFredholmSpec (upperTriangularBlock A B C) ∪
        svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) =
      upperSemiFredholmSpec A ∪ upperSemiFredholmSpec B ∪
        svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) := by
  refine Set.Subset.antisymm
    (Set.union_subset_union_left _ (upperSemiFredholmSpec_upperTriangularBlock_subset A B C))
    (Set.union_subset (fun μ hμ ↦ ?_) Set.subset_union_right)
  by_contra hnot
  rw [Set.mem_union, not_or, mem_upperSemiFredholmSpec_iff, not_not, mem_svepSet_iff, not_not,
    upperTriangularBlock_sub_smul_id] at hnot
  obtain ⟨hM, hAs⟩ := hnot
  have hAu := isUpperSemiFredholm_left_of_upperTriangularBlock hM
  have hAF := (isFredholm_and_zero_le_index_of_isUpperSemiFredholm_of_hasSVEPAt_precomp hAu hAs).1
  have hBu := (lemma2_7_v hAF _ C).2.2.1.mp hM
  rcases hμ with hA | hB
  · exact (mem_upperSemiFredholmSpec_iff.mp hA) hAu
  · exact (mem_upperSemiFredholmSpec_iff.mp hB) hBu

/-- Theorem 3.4 (combined): equation (5) form for `σ_l`, `σ_{lb}`, `σ_{ab}`, `σ_{le}`,
and `σ_{SF+}`. -/
theorem theorem3_4 (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    (leftSpec (upperTriangularBlock A B C) ∪
          svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) =
        leftSpec A ∪ leftSpec B ∪
          svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X)) ∧
      (leftSemiBrowderSpec (upperTriangularBlock A B C) ∪
          svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) =
        leftSemiBrowderSpec A ∪ leftSemiBrowderSpec B ∪
          svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X)) ∧
      (upperSemiBrowderSpec (upperTriangularBlock A B C) ∪
          svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) =
        upperSemiBrowderSpec A ∪ upperSemiBrowderSpec B ∪
          svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X)) ∧
      (leftSemiFredholmSpec (upperTriangularBlock A B C) ∪
          svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) =
        leftSemiFredholmSpec A ∪ leftSemiFredholmSpec B ∪
          svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X)) ∧
      (upperSemiFredholmSpec (upperTriangularBlock A B C) ∪
          svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) =
        upperSemiFredholmSpec A ∪ upperSemiFredholmSpec B ∪
          svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X)) :=
  ⟨theorem3_4_leftSpec A B C, theorem3_4_leftSemiBrowderSpec A B C,
    theorem3_4_upperSemiBrowderSpec A B C, theorem3_4_leftSemiFredholmSpec A B C,
    theorem3_4_upperSemiFredholmSpec A B C⟩

/-- Theorem 3.5: `σ_{lw}(M_C) ∪ (S(A) ∩ S(B*)) ∪ S(A*) =
σ_{lw}(A) ∪ σ_{lw}(B) ∪ (S(A) ∩ S(B*)) ∪ S(A*)`. -/
theorem theorem3_5 (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    leftSemiWeylSpec (upperTriangularBlock A B C) ∪
        (svepSet A ∩ svepSet (precomp ℂ B : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y)) ∪
        svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) =
      leftSemiWeylSpec A ∪ leftSemiWeylSpec B ∪
        (svepSet A ∩ svepSet (precomp ℂ B : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y)) ∪
        svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) := by
  refine Set.Subset.antisymm
    (Set.union_subset_union_left _
      (Set.union_subset_union_left _ (leftSemiWeylSpec_upperTriangularBlock_subset A B C)))
    (Set.union_subset (Set.union_subset (fun μ hμ ↦ ?_)
      (Set.subset_union_of_subset_left Set.subset_union_right _)) Set.subset_union_right)
  by_contra hnot
  rw [Set.mem_union, not_or, Set.mem_union, not_or, mem_leftSemiWeylSpec_iff, not_not,
    mem_svepSet_iff, not_not, upperTriangularBlock_sub_smul_id] at hnot
  obtain ⟨⟨hM, hS1⟩, hAs⟩ := hnot
  obtain ⟨hML, hMidx⟩ := isLeftSemiWeyl_iff.mp hM
  have hMU := (isLeftSemiFredholm_iff_isUpperSemiFredholm_and_closedComplemented_range.mp hML).1
  have hAU := isUpperSemiFredholm_left_of_upperTriangularBlock hMU
  rw [Set.mem_inter_iff, not_and_or, mem_svepSet_iff, mem_svepSet_iff, not_not, not_not] at hS1
  have hAB : IsLeftSemiWeyl (A - μ • ContinuousLinearMap.id ℂ X) ∧
      IsLeftSemiWeyl (B - μ • ContinuousLinearMap.id ℂ Y) := by
    rcases hS1 with hA | hBs
    · have hAW := isWeyl_of_semiFredholm_of_hasSVEPAt_of_hasSVEPAt_precomp (Or.inl hAU) hA hAs
      exact ⟨isLeftSemiWeyl_of_isWeyl hAW, (lemma2_7_vii hAW _ C).1.mp hM⟩
    · obtain ⟨hAW, hBW⟩ :=
        isWeyl_and_isWeyl_of_isUpperSemiFredholm_of_extendedIndex_le_zero hMU hMidx hAs hBs
      exact ⟨isLeftSemiWeyl_of_isWeyl hAW, isLeftSemiWeyl_of_isWeyl hBW⟩
  rcases hμ with hA | hB
  · exact (mem_leftSemiWeylSpec_iff.mp hA) hAB.1
  · exact (mem_leftSemiWeylSpec_iff.mp hB) hAB.2

/-- Theorem 3.6 (`σ_{sw}`): `σ_{sw}(M_C) ∪ (S(A) ∩ S(B*)) ∪ S(B) =
σ_{sw}(A) ∪ σ_{sw}(B) ∪ (S(A) ∩ S(B*)) ∪ S(B)`. -/
theorem theorem3_6_lowerSemiWeylSpec (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    lowerSemiWeylSpec (upperTriangularBlock A B C) ∪
        (svepSet A ∩ svepSet (precomp ℂ B : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y)) ∪
        svepSet B =
      lowerSemiWeylSpec A ∪ lowerSemiWeylSpec B ∪
        (svepSet A ∩ svepSet (precomp ℂ B : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y)) ∪
        svepSet B := by
  refine Set.Subset.antisymm
    (Set.union_subset_union_left _
      (Set.union_subset_union_left _ (lowerSemiWeylSpec_upperTriangularBlock_subset A B C)))
    (Set.union_subset (Set.union_subset (fun μ hμ ↦ ?_)
      (Set.subset_union_of_subset_left Set.subset_union_right _)) Set.subset_union_right)
  by_contra hnot
  rw [Set.mem_union, not_or, Set.mem_union, not_or, mem_lowerSemiWeylSpec_iff, not_not,
    mem_svepSet_iff, not_not, upperTriangularBlock_sub_smul_id] at hnot
  obtain ⟨⟨hM, hS1⟩, hBs⟩ := hnot
  obtain ⟨hMC, hMidx⟩ := isLowerSemiWeyl_iff.mp hM
  have hBC := hasClosedFiniteCoker_right_of_upperTriangularBlock hMC
  rw [Set.mem_inter_iff, not_and_or, mem_svepSet_iff, mem_svepSet_iff, not_not, not_not] at hS1
  have hAB : IsLowerSemiWeyl (A - μ • ContinuousLinearMap.id ℂ X) ∧
      IsLowerSemiWeyl (B - μ • ContinuousLinearMap.id ℂ Y) := by
    rcases hS1 with hA | hBs'
    · obtain ⟨hAW, hBW⟩ :=
        isWeyl_and_isWeyl_of_hasClosedFiniteCoker_of_zero_le_extendedIndex hMC hMidx hA hBs
      exact ⟨isLowerSemiWeyl_of_isWeyl hAW, isLowerSemiWeyl_of_isWeyl hBW⟩
    · have hBW := isWeyl_of_semiFredholm_of_hasSVEPAt_of_hasSVEPAt_precomp (Or.inr hBC) hBs hBs'
      exact ⟨(lemma2_7_viii _ hBW C).2.2.2.mp hM, isLowerSemiWeyl_of_isWeyl hBW⟩
  rcases hμ with hA | hB
  · exact (mem_lowerSemiWeylSpec_iff.mp hA) hAB.1
  · exact (mem_lowerSemiWeylSpec_iff.mp hB) hAB.2

/-- Theorem 3.6 (`σ_{rw}`): `σ_{rw}(M_C) ∪ (S(A) ∩ S(B*)) ∪ S(B) =
σ_{rw}(A) ∪ σ_{rw}(B) ∪ (S(A) ∩ S(B*)) ∪ S(B)`. -/
theorem theorem3_6_rightSemiWeylSpec (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    rightSemiWeylSpec (upperTriangularBlock A B C) ∪
        (svepSet A ∩ svepSet (precomp ℂ B : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y)) ∪
        svepSet B =
      rightSemiWeylSpec A ∪ rightSemiWeylSpec B ∪
        (svepSet A ∩ svepSet (precomp ℂ B : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y)) ∪
        svepSet B := by
  refine Set.Subset.antisymm
    (Set.union_subset_union_left _
      (Set.union_subset_union_left _ (rightSemiWeylSpec_upperTriangularBlock_subset A B C)))
    (Set.union_subset (Set.union_subset (fun μ hμ ↦ ?_)
      (Set.subset_union_of_subset_left Set.subset_union_right _)) Set.subset_union_right)
  by_contra hnot
  rw [Set.mem_union, not_or, Set.mem_union, not_or, mem_rightSemiWeylSpec_iff, not_not,
    mem_svepSet_iff, not_not, upperTriangularBlock_sub_smul_id] at hnot
  obtain ⟨⟨hM, hS1⟩, hBs⟩ := hnot
  obtain ⟨hML, hMidx⟩ := isRightSemiWeyl_iff.mp hM
  have hMC := hML.hasClosedFiniteCoker
  have hBC := hasClosedFiniteCoker_right_of_upperTriangularBlock hMC
  rw [Set.mem_inter_iff, not_and_or, mem_svepSet_iff, mem_svepSet_iff, not_not, not_not] at hS1
  have hAB : IsRightSemiWeyl (A - μ • ContinuousLinearMap.id ℂ X) ∧
      IsRightSemiWeyl (B - μ • ContinuousLinearMap.id ℂ Y) := by
    rcases hS1 with hA | hBs'
    · obtain ⟨hAW, hBW⟩ :=
        isWeyl_and_isWeyl_of_hasClosedFiniteCoker_of_zero_le_extendedIndex hMC hMidx hA hBs
      exact ⟨isRightSemiWeyl_of_isWeyl hAW, isRightSemiWeyl_of_isWeyl hBW⟩
    · have hBW := isWeyl_of_semiFredholm_of_hasSVEPAt_of_hasSVEPAt_precomp (Or.inr hBC) hBs hBs'
      exact ⟨(lemma2_7_viii _ hBW C).2.1.mp hM, isRightSemiWeyl_of_isWeyl hBW⟩
  rcases hμ with hA | hB
  · exact (mem_rightSemiWeylSpec_iff.mp hA) hAB.1
  · exact (mem_rightSemiWeylSpec_iff.mp hB) hAB.2

/-- Theorem 3.6 (combined): equation (7) form for `σ_{sw}` and `σ_{rw}`. -/
theorem theorem3_6 (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    (lowerSemiWeylSpec (upperTriangularBlock A B C) ∪
          (svepSet A ∩ svepSet (precomp ℂ B : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y)) ∪
          svepSet B =
        lowerSemiWeylSpec A ∪ lowerSemiWeylSpec B ∪
          (svepSet A ∩ svepSet (precomp ℂ B : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y)) ∪
          svepSet B) ∧
      (rightSemiWeylSpec (upperTriangularBlock A B C) ∪
          (svepSet A ∩ svepSet (precomp ℂ B : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y)) ∪
          svepSet B =
        rightSemiWeylSpec A ∪ rightSemiWeylSpec B ∪
          (svepSet A ∩ svepSet (precomp ℂ B : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y)) ∪
          svepSet B) :=
  ⟨theorem3_6_lowerSemiWeylSpec A B C, theorem3_6_rightSemiWeylSpec A B C⟩

/-! #### Theorem 3.7: Kato, Third Kato, `SF_0`, and One-Sided Invertibility Spectra -/

private lemma katoSpec_rev {A : X →L[ℂ] X} {B : Y →L[ℂ] Y} {C : Y →L[ℂ] X} {μ : ℂ}
    (hM : μ ∉ katoSpec (upperTriangularBlock A B C))
    (hAs : (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X).HasSVEPAt μ)
    (hBs : B.HasSVEPAt μ) :
    μ ∉ katoSpec A ∪ katoSpec B := by
  rw [mem_katoSpec_iff, not_not, upperTriangularBlock_sub_smul_id] at hM
  rw [Set.mem_union, not_or, mem_katoSpec_iff, mem_katoSpec_iff, not_not, not_not]
  rcases hM with hMU | hMC
  · have hAU := isUpperSemiFredholm_left_of_upperTriangularBlock hMU
    have hAF := (isFredholm_and_zero_le_index_of_isUpperSemiFredholm_of_hasSVEPAt_precomp
      hAU hAs).1
    exact ⟨Or.inl hAU, Or.inl ((lemma2_7_v hAF _ C).2.2.1.mp hMU)⟩
  · have hBC := hasClosedFiniteCoker_right_of_upperTriangularBlock hMC
    have hBF := (isFredholm_and_index_le_zero_of_hasClosedFiniteCoker_of_hasSVEPAt hBC hBs).1
    exact ⟨Or.inr ((lemma2_7_vi _ hBF C).2.2.2.1.mp hMC), Or.inr hBC⟩

private lemma thirdKatoSpec_rev {A : X →L[ℂ] X} {B : Y →L[ℂ] Y} {C : Y →L[ℂ] X} {μ : ℂ}
    (hM : μ ∉ thirdKatoSpec (upperTriangularBlock A B C))
    (hAs : (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X).HasSVEPAt μ)
    (hBs : B.HasSVEPAt μ) :
    μ ∉ thirdKatoSpec A ∪ thirdKatoSpec B := by
  rw [mem_thirdKatoSpec_iff, not_not, upperTriangularBlock_sub_smul_id] at hM
  rw [Set.mem_union, not_or, mem_thirdKatoSpec_iff, mem_thirdKatoSpec_iff, not_not, not_not]
  rcases hM with hML | hMR
  · have hAL := isLeftSemiFredholm_left_of_upperTriangularBlock hML
    have hAF := (isFredholm_and_zero_le_index_of_isUpperSemiFredholm_of_hasSVEPAt_precomp
      (isLeftSemiFredholm_iff_isUpperSemiFredholm_and_closedComplemented_range.mp hAL).1 hAs).1
    exact ⟨Or.inl hAL, Or.inl ((lemma2_7_v hAF _ C).1.mp hML)⟩
  · have hBR := isLowerSemiFredholm_right_of_upperTriangularBlock hMR
    have hBF := (isFredholm_and_index_le_zero_of_hasClosedFiniteCoker_of_hasSVEPAt
      hBR.hasClosedFiniteCoker hBs).1
    exact ⟨Or.inr ((lemma2_7_vi _ hBF C).2.1.mp hMR), Or.inr hBR⟩

private lemma sf0Spec_rev {A : X →L[ℂ] X} {B : Y →L[ℂ] Y} {C : Y →L[ℂ] X} {μ : ℂ}
    (hM : μ ∉ sf0Spec (upperTriangularBlock A B C))
    (hAs : (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X).HasSVEPAt μ)
    (hBs : B.HasSVEPAt μ) :
    μ ∉ sf0Spec A ∪ sf0Spec B := by
  rw [mem_sf0Spec_iff, not_not, upperTriangularBlock_sub_smul_id] at hM
  rw [Set.mem_union, not_or, mem_sf0Spec_iff, mem_sf0Spec_iff, not_not, not_not]
  obtain ⟨hMsf, hMks⟩ := isSF0_iff.mp hM
  rcases hMks with hker | hran
  · have hMcl : IsClosed ((upperTriangularBlock (A - μ • ContinuousLinearMap.id ℂ X)
        (B - μ • ContinuousLinearMap.id ℂ Y) C).range : Set (X × Y)) :=
      hMsf.elim (fun h ↦ h.isClosed_range) (fun h ↦ h.isClosed_range)
    have hMbb : IsBoundedBelowOp (upperTriangularBlock (A - μ • ContinuousLinearMap.id ℂ X)
        (B - μ • ContinuousLinearMap.id ℂ Y) C) :=
      isBoundedBelowOp_iff.mpr ⟨LinearMap.ker_eq_bot.mp hker, hMcl⟩
    have hAu := isUnit_of_isBoundedBelowOp_of_hasSVEPAt_precomp
      (isBoundedBelowOp_left_of_upperTriangularBlock hMbb) hAs
    exact ⟨isSF0_of_isUnit hAu, (lemma2_7_ix hAu _ C).2.2.1.mp hM⟩
  · have hBu := isUnit_of_surjective_of_hasSVEPAt
      (surjective_right_of_upperTriangularBlock (LinearMap.range_eq_top.mp hran)) hBs
    exact ⟨(lemma2_7_x _ hBu C).2.2.1.mp hM, isSF0_of_isUnit hBu⟩

private lemma lrSpec_rev {A : X →L[ℂ] X} {B : Y →L[ℂ] Y} {C : Y →L[ℂ] X} {μ : ℂ}
    (hM : μ ∉ lrSpec (upperTriangularBlock A B C))
    (hAs : (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X).HasSVEPAt μ)
    (hBs : B.HasSVEPAt μ) :
    μ ∉ lrSpec A ∪ lrSpec B := by
  rw [mem_lrSpec_iff, not_not, upperTriangularBlock_sub_smul_id] at hM
  rw [Set.mem_union, not_or, mem_lrSpec_iff, mem_lrSpec_iff, not_not, not_not]
  rcases isOneSidedInvertible_iff.mp hM with hML | hMR
  · have hAL := hasLeftInverse_left_of_upperTriangularBlock hML
    have hAbb : IsBoundedBelowOp (A - μ • ContinuousLinearMap.id ℂ X) := by
      by_contra h
      exact (mem_leftSpec_iff.mp
        (approxPointSpec_subset_leftSpec A (mem_approxPointSpec_iff.mpr h))) hAL
    have hAu := isUnit_of_isBoundedBelowOp_of_hasSVEPAt_precomp hAbb hAs
    exact ⟨isOneSidedInvertible_of_isUnit hAu, (lemma2_7_ix hAu _ C).2.2.2.mp hM⟩
  · have hBR := hasRightInverse_right_of_upperTriangularBlock hMR
    have hBsurj : Function.Surjective (B - μ • ContinuousLinearMap.id ℂ Y) :=
      let ⟨S, hS⟩ := hBR; fun y ↦ ⟨S y, hS y⟩
    have hBu := isUnit_of_surjective_of_hasSVEPAt hBsurj hBs
    exact ⟨(lemma2_7_x _ hBu C).2.2.2.mp hM, isOneSidedInvertible_of_isUnit hBu⟩

private lemma union_eq_of_off {α : Type*} {S₁ S₂ E₁ E₂ E₃ : Set α}
    (h : ∀ x, x ∉ E₁ → x ∉ E₂ → x ∉ E₃ → (x ∈ S₁ ↔ x ∈ S₂)) :
    S₁ ∪ E₁ ∪ E₂ ∪ E₃ = S₂ ∪ E₁ ∪ E₂ ∪ E₃ := by
  ext x
  simp only [Set.mem_union]
  by_cases h1 : x ∈ E₁
  · simp [h1]
  by_cases h2 : x ∈ E₂
  · simp [h2]
  by_cases h3 : x ∈ E₃
  · simp [h3]
  simp [h1, h2, h3, h x h1 h2 h3]

/-- Theorem 3.7 (equation (8) for `σ_K`): `σ_K(M_C) ∪ S(A*) ∪ S(A) ∪ S(B) =
σ_K(A) ∪ σ_K(B) ∪ S(A*) ∪ S(A) ∪ S(B)`. -/
theorem theorem3_7_katoSpec_eq8 (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    katoSpec (upperTriangularBlock A B C) ∪
        svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ∪
        svepSet A ∪ svepSet B =
      katoSpec A ∪ katoSpec B ∪
        svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ∪
        svepSet A ∪ svepSet B := by
  refine union_eq_of_off fun μ hAs hA hB ↦ ?_
  rw [mem_svepSet_iff, not_not] at hAs hA hB
  refine ⟨fun hM ↦ ?_, fun hAB ↦ by_contra fun hM ↦ katoSpec_rev hM hAs hB hAB⟩
  by_contra hnot
  rw [Set.mem_union, not_or, mem_katoSpec_iff, mem_katoSpec_iff, not_not, not_not] at hnot
  have hAF :=
    (isWeyl_of_semiFredholm_of_hasSVEPAt_of_hasSVEPAt_precomp hnot.1 hA hAs).isFredholm
  rw [mem_katoSpec_iff, upperTriangularBlock_sub_smul_id] at hM
  exact hM (hnot.2.imp (lemma2_7_v hAF _ C).2.2.1.mpr (lemma2_7_v hAF _ C).2.2.2.1.mpr)

/-- Theorem 3.7 (equation (9) for `σ_K`): `σ_K(M_C) ∪ S(A*) ∪ S(B) ∪ S(B*) =
σ_K(A) ∪ σ_K(B) ∪ S(A*) ∪ S(B) ∪ S(B*)`. -/
theorem theorem3_7_katoSpec_eq9 (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    katoSpec (upperTriangularBlock A B C) ∪
        svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ∪
        svepSet B ∪ svepSet (precomp ℂ B : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y) =
      katoSpec A ∪ katoSpec B ∪
        svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ∪
        svepSet B ∪ svepSet (precomp ℂ B : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y) := by
  refine union_eq_of_off fun μ hAs hB hBs ↦ ?_
  rw [mem_svepSet_iff, not_not] at hAs hB hBs
  refine ⟨fun hM ↦ ?_, fun hAB ↦ by_contra fun hM ↦ katoSpec_rev hM hAs hB hAB⟩
  by_contra hnot
  rw [Set.mem_union, not_or, mem_katoSpec_iff, mem_katoSpec_iff, not_not, not_not] at hnot
  have hBF :=
    (isWeyl_of_semiFredholm_of_hasSVEPAt_of_hasSVEPAt_precomp hnot.2 hB hBs).isFredholm
  rw [mem_katoSpec_iff, upperTriangularBlock_sub_smul_id] at hM
  exact hM (hnot.1.imp (lemma2_7_vi _ hBF C).2.2.1.mpr (lemma2_7_vi _ hBF C).2.2.2.1.mpr)

/-- Theorem 3.7 (equation (8) for `σ_{K_3}`): `σ_{K_3}(M_C) ∪ S(A*) ∪ S(A) ∪ S(B) =
σ_{K_3}(A) ∪ σ_{K_3}(B) ∪ S(A*) ∪ S(A) ∪ S(B)`. -/
theorem theorem3_7_thirdKatoSpec_eq8 (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    thirdKatoSpec (upperTriangularBlock A B C) ∪
        svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ∪
        svepSet A ∪ svepSet B =
      thirdKatoSpec A ∪ thirdKatoSpec B ∪
        svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ∪
        svepSet A ∪ svepSet B := by
  refine union_eq_of_off fun μ hAs hA hB ↦ ?_
  rw [mem_svepSet_iff, not_not] at hAs hA hB
  refine ⟨fun hM ↦ ?_, fun hAB ↦ by_contra fun hM ↦ thirdKatoSpec_rev hM hAs hB hAB⟩
  by_contra hnot
  rw [Set.mem_union, not_or, mem_thirdKatoSpec_iff, mem_thirdKatoSpec_iff,
    not_not, not_not] at hnot
  have hAsf := hnot.1.imp
    (fun h ↦ (isLeftSemiFredholm_iff_isUpperSemiFredholm_and_closedComplemented_range.mp h).1)
    (fun h ↦ h.hasClosedFiniteCoker)
  have hAF :=
    (isWeyl_of_semiFredholm_of_hasSVEPAt_of_hasSVEPAt_precomp hAsf hA hAs).isFredholm
  rw [mem_thirdKatoSpec_iff, upperTriangularBlock_sub_smul_id] at hM
  exact hM (hnot.2.imp (lemma2_7_v hAF _ C).1.mpr (lemma2_7_v hAF _ C).2.1.mpr)

/-- Theorem 3.7 (equation (9) for `σ_{K_3}`): `σ_{K_3}(M_C) ∪ S(A*) ∪ S(B) ∪ S(B*) =
σ_{K_3}(A) ∪ σ_{K_3}(B) ∪ S(A*) ∪ S(B) ∪ S(B*)`. -/
theorem theorem3_7_thirdKatoSpec_eq9 (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    thirdKatoSpec (upperTriangularBlock A B C) ∪
        svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ∪
        svepSet B ∪ svepSet (precomp ℂ B : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y) =
      thirdKatoSpec A ∪ thirdKatoSpec B ∪
        svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ∪
        svepSet B ∪ svepSet (precomp ℂ B : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y) := by
  refine union_eq_of_off fun μ hAs hB hBs ↦ ?_
  rw [mem_svepSet_iff, not_not] at hAs hB hBs
  refine ⟨fun hM ↦ ?_, fun hAB ↦ by_contra fun hM ↦ thirdKatoSpec_rev hM hAs hB hAB⟩
  by_contra hnot
  rw [Set.mem_union, not_or, mem_thirdKatoSpec_iff, mem_thirdKatoSpec_iff,
    not_not, not_not] at hnot
  have hBsf := hnot.2.imp
    (fun h ↦ (isLeftSemiFredholm_iff_isUpperSemiFredholm_and_closedComplemented_range.mp h).1)
    (fun h ↦ h.hasClosedFiniteCoker)
  have hBF :=
    (isWeyl_of_semiFredholm_of_hasSVEPAt_of_hasSVEPAt_precomp hBsf hB hBs).isFredholm
  rw [mem_thirdKatoSpec_iff, upperTriangularBlock_sub_smul_id] at hM
  exact hM (hnot.1.imp (lemma2_7_vi _ hBF C).1.mpr (lemma2_7_vi _ hBF C).2.1.mpr)

/-- Theorem 3.7 (equation (8) for `σ_{SF0}`): `σ_{SF0}(M_C) ∪ S(A*) ∪ S(A) ∪ S(B) =
σ_{SF0}(A) ∪ σ_{SF0}(B) ∪ S(A*) ∪ S(A) ∪ S(B)`. -/
theorem theorem3_7_sf0Spec_eq8 (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    sf0Spec (upperTriangularBlock A B C) ∪
        svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ∪
        svepSet A ∪ svepSet B =
      sf0Spec A ∪ sf0Spec B ∪
        svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ∪
        svepSet A ∪ svepSet B := by
  refine union_eq_of_off fun μ hAs hA hB ↦ ?_
  rw [mem_svepSet_iff, not_not] at hAs hA hB
  refine ⟨fun hM ↦ ?_, fun hAB ↦ by_contra fun hM ↦ sf0Spec_rev hM hAs hB hAB⟩
  by_contra hnot
  rw [Set.mem_union, not_or, mem_sf0Spec_iff, mem_sf0Spec_iff, not_not, not_not] at hnot
  have hAu := isUnit_of_isSF0_of_hasSVEPAt_of_hasSVEPAt_precomp hnot.1 hA hAs
  rw [mem_sf0Spec_iff, upperTriangularBlock_sub_smul_id] at hM
  exact hM ((lemma2_7_ix hAu _ C).2.2.1.mpr hnot.2)

/-- Theorem 3.7 (equation (9) for `σ_{SF0}`): `σ_{SF0}(M_C) ∪ S(A*) ∪ S(B) ∪ S(B*) =
σ_{SF0}(A) ∪ σ_{SF0}(B) ∪ S(A*) ∪ S(B) ∪ S(B*)`. -/
theorem theorem3_7_sf0Spec_eq9 (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    sf0Spec (upperTriangularBlock A B C) ∪
        svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ∪
        svepSet B ∪ svepSet (precomp ℂ B : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y) =
      sf0Spec A ∪ sf0Spec B ∪
        svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ∪
        svepSet B ∪ svepSet (precomp ℂ B : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y) := by
  refine union_eq_of_off fun μ hAs hB hBs ↦ ?_
  rw [mem_svepSet_iff, not_not] at hAs hB hBs
  refine ⟨fun hM ↦ ?_, fun hAB ↦ by_contra fun hM ↦ sf0Spec_rev hM hAs hB hAB⟩
  by_contra hnot
  rw [Set.mem_union, not_or, mem_sf0Spec_iff, mem_sf0Spec_iff, not_not, not_not] at hnot
  have hBu := isUnit_of_isSF0_of_hasSVEPAt_of_hasSVEPAt_precomp hnot.2 hB hBs
  rw [mem_sf0Spec_iff, upperTriangularBlock_sub_smul_id] at hM
  exact hM ((lemma2_7_x _ hBu C).2.2.1.mpr hnot.1)

/-- Theorem 3.7 (equation (8) for `σ_{lr}`): `σ_{lr}(M_C) ∪ S(A*) ∪ S(A) ∪ S(B) =
σ_{lr}(A) ∪ σ_{lr}(B) ∪ S(A*) ∪ S(A) ∪ S(B)`. -/
theorem theorem3_7_lrSpec_eq8 (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    lrSpec (upperTriangularBlock A B C) ∪
        svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ∪
        svepSet A ∪ svepSet B =
      lrSpec A ∪ lrSpec B ∪
        svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ∪
        svepSet A ∪ svepSet B := by
  refine union_eq_of_off fun μ hAs hA hB ↦ ?_
  rw [mem_svepSet_iff, not_not] at hAs hA hB
  refine ⟨fun hM ↦ ?_, fun hAB ↦ by_contra fun hM ↦ lrSpec_rev hM hAs hB hAB⟩
  by_contra hnot
  rw [Set.mem_union, not_or, mem_lrSpec_iff, mem_lrSpec_iff, not_not, not_not] at hnot
  have hAu : IsUnit (A - μ • ContinuousLinearMap.id ℂ X) := by
    rcases isOneSidedInvertible_iff.mp hnot.1 with hAL | hAR
    · have hAbb : IsBoundedBelowOp (A - μ • ContinuousLinearMap.id ℂ X) := by
        by_contra h
        exact (mem_leftSpec_iff.mp
          (approxPointSpec_subset_leftSpec A (mem_approxPointSpec_iff.mpr h))) hAL
      exact isUnit_of_isBoundedBelowOp_of_hasSVEPAt_precomp hAbb hAs
    · exact isUnit_of_surjective_of_hasSVEPAt (let ⟨S, hS⟩ := hAR; fun x ↦ ⟨S x, hS x⟩) hA
  rw [mem_lrSpec_iff, upperTriangularBlock_sub_smul_id] at hM
  exact hM ((lemma2_7_ix hAu _ C).2.2.2.mpr hnot.2)

/-- Theorem 3.7 (equation (9) for `σ_{lr}`): `σ_{lr}(M_C) ∪ S(A*) ∪ S(B) ∪ S(B*) =
σ_{lr}(A) ∪ σ_{lr}(B) ∪ S(A*) ∪ S(B) ∪ S(B*)`. -/
theorem theorem3_7_lrSpec_eq9 (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    lrSpec (upperTriangularBlock A B C) ∪
        svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ∪
        svepSet B ∪ svepSet (precomp ℂ B : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y) =
      lrSpec A ∪ lrSpec B ∪
        svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ∪
        svepSet B ∪ svepSet (precomp ℂ B : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y) := by
  refine union_eq_of_off fun μ hAs hB hBs ↦ ?_
  rw [mem_svepSet_iff, not_not] at hAs hB hBs
  refine ⟨fun hM ↦ ?_, fun hAB ↦ by_contra fun hM ↦ lrSpec_rev hM hAs hB hAB⟩
  by_contra hnot
  rw [Set.mem_union, not_or, mem_lrSpec_iff, mem_lrSpec_iff, not_not, not_not] at hnot
  have hBu : IsUnit (B - μ • ContinuousLinearMap.id ℂ Y) := by
    rcases isOneSidedInvertible_iff.mp hnot.2 with hBL | hBR
    · have hBbb : IsBoundedBelowOp (B - μ • ContinuousLinearMap.id ℂ Y) := by
        by_contra h
        exact (mem_leftSpec_iff.mp
          (approxPointSpec_subset_leftSpec B (mem_approxPointSpec_iff.mpr h))) hBL
      exact isUnit_of_isBoundedBelowOp_of_hasSVEPAt_precomp hBbb hBs
    · exact isUnit_of_surjective_of_hasSVEPAt (let ⟨S, hS⟩ := hBR; fun y ↦ ⟨S y, hS y⟩) hB
  rw [mem_lrSpec_iff, upperTriangularBlock_sub_smul_id] at hM
  exact hM ((lemma2_7_x _ hBu C).2.2.2.mpr hnot.1)

/-- Theorem 3.7 (combined equation (8) form for `σ_K`, `σ_{K_3}`, `σ_{SF0}`, and `σ_{lr}`). -/
theorem theorem3_7_eq8 (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    (katoSpec (upperTriangularBlock A B C) ∪
          svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ∪
          svepSet A ∪ svepSet B =
        katoSpec A ∪ katoSpec B ∪
          svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ∪
          svepSet A ∪ svepSet B) ∧
      (thirdKatoSpec (upperTriangularBlock A B C) ∪
          svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ∪
          svepSet A ∪ svepSet B =
        thirdKatoSpec A ∪ thirdKatoSpec B ∪
          svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ∪
          svepSet A ∪ svepSet B) ∧
      (sf0Spec (upperTriangularBlock A B C) ∪
          svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ∪
          svepSet A ∪ svepSet B =
        sf0Spec A ∪ sf0Spec B ∪
          svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ∪
          svepSet A ∪ svepSet B) ∧
      (lrSpec (upperTriangularBlock A B C) ∪
          svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ∪
          svepSet A ∪ svepSet B =
        lrSpec A ∪ lrSpec B ∪
          svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ∪
          svepSet A ∪ svepSet B) :=
  ⟨theorem3_7_katoSpec_eq8 A B C, theorem3_7_thirdKatoSpec_eq8 A B C,
    theorem3_7_sf0Spec_eq8 A B C, theorem3_7_lrSpec_eq8 A B C⟩

/-- Theorem 3.7 (combined equation (9) form for `σ_K`, `σ_{K_3}`, `σ_{SF0}`, and `σ_{lr}`). -/
theorem theorem3_7_eq9 (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    (katoSpec (upperTriangularBlock A B C) ∪
          svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ∪
          svepSet B ∪ svepSet (precomp ℂ B : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y) =
        katoSpec A ∪ katoSpec B ∪
          svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ∪
          svepSet B ∪ svepSet (precomp ℂ B : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y)) ∧
      (thirdKatoSpec (upperTriangularBlock A B C) ∪
          svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ∪
          svepSet B ∪ svepSet (precomp ℂ B : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y) =
        thirdKatoSpec A ∪ thirdKatoSpec B ∪
          svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ∪
          svepSet B ∪ svepSet (precomp ℂ B : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y)) ∧
      (sf0Spec (upperTriangularBlock A B C) ∪
          svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ∪
          svepSet B ∪ svepSet (precomp ℂ B : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y) =
        sf0Spec A ∪ sf0Spec B ∪
          svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ∪
          svepSet B ∪ svepSet (precomp ℂ B : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y)) ∧
      (lrSpec (upperTriangularBlock A B C) ∪
          svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ∪
          svepSet B ∪ svepSet (precomp ℂ B : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y) =
        lrSpec A ∪ lrSpec B ∪
          svepSet (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ∪
          svepSet B ∪ svepSet (precomp ℂ B : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y)) :=
  ⟨theorem3_7_katoSpec_eq9 A B C, theorem3_7_thirdKatoSpec_eq9 A B C,
    theorem3_7_sf0Spec_eq9 A B C, theorem3_7_lrSpec_eq9 A B C⟩

end

end Papers.arxiv_0906_5055
