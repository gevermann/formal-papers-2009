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
public import Papers.arxiv_0906_5055.ExamplesHelpers
public import Papers.arxiv_0906_5055.FillingInHoles
public import Papers.arxiv_0906_5055.PolynomialHullAndHoles
public import Papers.arxiv_0906_5055.SVEPAndPoles
public import Papers.arxiv_0906_5055.SemiFredholmBlocks
public import Papers.arxiv_0906_5055.SpectraStructure

import PaperLib.Analysis.GeneralizedFrame.Shift

/-!
# Filling-in-Hole Problems and Polynomial Hulls (Section 4, Part II)

Formalization of Theorems 4.3, 4.4, and 4.5, together with the unilateral-shift counterexamples
and sharp repairs for Theorem 4.3(iii) and Theorem 4.4(ii), under standard Lean axioms.

## Source correspondence (`main.tex` §4)

* Theorem 4.3 (`main.tex:1080-1161`) and sharp repair of (iii): `theorem4_3_i`, `theorem4_3_ii`,
  `theorem4_3_iii_erratum_counterexample`, `theorem4_3_iii_repaired`.
* Theorem 4.4 (`main.tex:1167-1184`) and sharp repair of (ii): `theorem4_4_i`,
  `theorem4_4_ii_erratum_counterexample`, `theorem4_4_ii_repaired`.
* Theorem 4.5 (`main.tex:1187-1198`): `theorem4_5`.
-/

namespace Papers.arxiv_0906_5055

open ContinuousLinearMap Set Submodule Module.End Filter
open scoped Topology InnerProductSpace

public noncomputable section

/-! ### 3. Shift Fredholm Computations for Erratum 5 Counterexamples -/

section ShiftFredholmHelpers

private lemma isFredholm_lpRightShift : (InnerProductSpace.lpRightShift ℂ ℂ).IsFredholm := by
  set S : L2 →L[ℂ] L2 := InnerProductSpace.lpRightShift ℂ ℂ
  have hker : S.ker = ⊥ := InnerProductSpace.ker_lpRightShift
  have : FiniteDimensional ℂ S.ker := by rw [hker]; infer_instance
  have hup : S.IsUpperSemiFredholm :=
    .of_isClosed_range_of_finite_ker S InnerProductSpace.isClosed_range_lpRightShift inferInstance
  let ev0 : L2 →ₗ[ℂ] ℂ :=
    { toFun := fun c ↦ c 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker_ev0 : LinearMap.ker ev0 = S.range := by
    ext c
    exact (InnerProductSpace.mem_range_lpRightShift_iff c).symm
  have hsurj_ev0 : Function.Surjective ev0 := fun z ↦
    ⟨lp.single 2 0 z, by change (lp.single 2 0 z : L2) 0 = z; simp⟩
  let e : (L2 ⧸ S.range) ≃ₗ[ℂ] ℂ :=
    (Submodule.quotEquivOfEq S.range (LinearMap.ker ev0) hker_ev0.symm).trans
      (ev0.quotKerEquivOfSurjective hsurj_ev0)
  have hcofg : S.range.CoFG := Module.Finite.equiv e.symm
  exact (ContinuousLinearMap.isFredholm_iff_isUpperSemiFredholm_and_hasClosedFiniteCoker S).mpr
    ⟨hup, .of_cofg_range S hcofg⟩

private lemma index_lpRightShift : (InnerProductSpace.lpRightShift ℂ ℂ).index = -1 := by
  set S : L2 →L[ℂ] L2 := InnerProductSpace.lpRightShift ℂ ℂ
  have hker : S.ker = ⊥ := InnerProductSpace.ker_lpRightShift
  have hn : Module.finrank ℂ S.ker = 0 := by rw [hker, finrank_bot]
  let ev0 : L2 →ₗ[ℂ] ℂ :=
    { toFun := fun c ↦ c 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker_ev0 : LinearMap.ker ev0 = S.range := by
    ext c
    exact (InnerProductSpace.mem_range_lpRightShift_iff c).symm
  have hsurj_ev0 : Function.Surjective ev0 := fun z ↦
    ⟨lp.single 2 0 z, by change (lp.single 2 0 z : L2) 0 = z; simp⟩
  let e : (L2 ⧸ S.range) ≃ₗ[ℂ] ℂ :=
    (Submodule.quotEquivOfEq S.range (LinearMap.ker ev0) hker_ev0.symm).trans
      (ev0.quotKerEquivOfSurjective hsurj_ev0)
  have hd : Module.finrank ℂ (L2 ⧸ S.range) = 1 := by
    rw [e.finrank_eq, Module.finrank_self]
  have : FiniteDimensional ℂ S.ker := isFredholm_lpRightShift.finite_ker
  have : FiniteDimensional ℂ (L2 ⧸ S.range) := isFredholm_lpRightShift.finite_coker
  rw [ContinuousLinearMap.index_def, LinearMap.index_eq_toNat_nullity_sub_toNat_deficiency,
    LinearMap.toNat_nullity_eq_finrank, LinearMap.toNat_deficiency_eq_finrank, hn, hd]
  norm_num

private lemma isFredholm_lpLeftShift : (InnerProductSpace.lpLeftShift ℂ ℂ).IsFredholm := by
  rw [← InnerProductSpace.adjoint_lpRightShift]
  exact (ContinuousLinearMap.isFredholm_iff_isUpperSemiFredholm_and_isLowerSemiFredholm _).mpr
    ⟨(ContinuousLinearMap.isUpperSemiFredholm_adjoint_iff _).mpr
        isFredholm_lpRightShift.isLowerSemiFredholm,
      (ContinuousLinearMap.isLowerSemiFredholm_adjoint_iff _).mpr
        isFredholm_lpRightShift.isUpperSemiFredholm⟩

private lemma index_lpLeftShift : (InnerProductSpace.lpLeftShift ℂ ℂ).index = 1 := by
  have hcl : IsClosed ((InnerProductSpace.lpRightShift ℂ ℂ).range : Set L2) :=
    isFredholm_lpRightShift.isUpperSemiFredholm.isClosed_range
  have h1 : (InnerProductSpace.lpLeftShift ℂ ℂ).extendedIndex = 1 := by
    rw [← InnerProductSpace.adjoint_lpRightShift,
      ContinuousLinearMap.extendedIndex_adjoint _ hcl,
      ContinuousLinearMap.extendedIndex_of_isFredholm isFredholm_lpRightShift, index_lpRightShift]
    norm_num
  rw [ContinuousLinearMap.extendedIndex_of_isFredholm isFredholm_lpLeftShift] at h1
  have h2 : ((InnerProductSpace.lpLeftShift ℂ ℂ).index : ℝ) = (1 : ℝ) := by
    exact_mod_cast h1
  exact_mod_cast h2

private lemma isFredholm_and_index_sq {T : L2 →L[ℂ] L2} (hT : T.IsFredholm) :
    (T ^ 2).IsFredholm ∧ (T ^ 2).index = 2 * T.index := by
  have hsq : T ^ 2 = T.comp T := by rw [pow_two, ContinuousLinearMap.mul_def]
  have hf : (T ^ 2).IsFredholm := by
    rw [hsq]
    exact (ContinuousLinearMap.isFredholm_iff_isUpperSemiFredholm_and_isLowerSemiFredholm _).mpr
      ⟨hT.isUpperSemiFredholm.comp hT.isUpperSemiFredholm,
        hT.isLowerSemiFredholm.comp hT.isLowerSemiFredholm⟩
  have hidx : (T ^ 2).extendedIndex = T.extendedIndex + T.extendedIndex := by
    rw [hsq]
    exact extendedIndex_comp_of_isFredholm_left hT (Or.inl hT.isUpperSemiFredholm)
  rw [ContinuousLinearMap.extendedIndex_of_isFredholm hf,
    ContinuousLinearMap.extendedIndex_of_isFredholm hT, ← EReal.coe_add] at hidx
  have hr : ((T ^ 2).index : ℝ) = (T.index : ℝ) + (T.index : ℝ) := EReal.coe_eq_coe_iff.mp hidx
  have hi : (T ^ 2).index = 2 * T.index := by
    have : ((T ^ 2).index : ℝ) = ((2 * T.index : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  exact ⟨hf, hi⟩

private lemma isLeftSemiFredholm_of_isFredholm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {T : E →L[ℂ] E} (hT : T.IsFredholm) :
    IsLeftSemiFredholm T :=
  isLeftSemiFredholm_iff.mpr ⟨hT.closedComplemented_range, hT.finite_ker⟩

end ShiftFredholmHelpers

/-! ### 4. Theorem 4.3 (`main.tex:1080-1161`) and Erratum 5 for (iii) -/

section Theorem4_3

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

/-- **Theorem 4.3(i)** (`main.tex:1080-1092`): the descent spectrum $\sigma_{des}$ has the
generalized filling-in-hole property, and
$W_{\sigma_{des}}(A, B, C) \subseteq (\sigma_{des}(A) \cap \sigma_{asc}(B)) \setminus
\sigma_{des}(B)$ is contained in the union of all holes of $\sigma_{des}(B)$. -/
theorem theorem4_3_i (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    HasGeneralizedFillingInHole (descentSpec A) (descentSpec B)
        (descentSpec (upperTriangularBlock A B C)) ∧
      fillingDefect (descentSpec A) (descentSpec B) (descentSpec (upperTriangularBlock A B C)) ⊆
        (descentSpec A ∩ ascentSpec B) \ descentSpec B ∧
      fillingDefect (descentSpec A) (descentSpec B) (descentSpec (upperTriangularBlock A B C)) ⊆
        holes (descentSpec B) := by
  set M := upperTriangularBlock A B C
  have hgen : HasGeneralizedFillingInHole (descentSpec A) (descentSpec B) (descentSpec M) :=
    hasGeneralizedFillingInHole_of_frontier_subset
      (descentSpec_upperTriangularBlock_subset_union A B C)
      (by rw [drazinSpec_eq_union]; exact Set.subset_union_right)
      (by rw [drazinSpec_eq_union]; exact Set.subset_union_right)
      (by rw [drazinSpec_eq_union]; exact Set.subset_union_right)
      (isCompact_drazinSpec M) (frontier_drazinSpec_subset_descentSpec M)
      (hasFillingInHole_drazinSpec A B C)
  have hsub : fillingDefect (descentSpec A) (descentSpec B) (descentSpec M) ⊆
      (descentSpec A ∩ ascentSpec B) \ descentSpec B := by
    intro μ hμ
    obtain ⟨hU, hM⟩ := mem_fillingDefect_iff.mp hμ
    have hnotB : μ ∉ descentSpec B :=
      fun hB ↦ hM (descentSpec_right_subset_upperTriangularBlock A B C hB)
    have hA : μ ∈ descentSpec A := hU.resolve_right hnotB
    refine ⟨⟨hA, mem_ascentSpec_iff.mpr fun hascB ↦ ?_⟩, hnotB⟩
    have hdrazB : IsDrazinInvertible (B - μ • ContinuousLinearMap.id ℂ Y) := by
      have h : μ ∉ drazinSpec B := by
        rw [drazinSpec_eq_union, mem_union, not_or]
        exact ⟨mem_ascentSpec_iff.not.mpr (not_not.mpr hascB), hnotB⟩
      rwa [mem_drazinSpec_iff, not_not] at h
    rw [mem_descentSpec_iff, not_not, upperTriangularBlock_sub_smul_id] at hM
    exact (mem_descentSpec_iff.mp hA) ((lemma2_7_ii C hdrazB).1.mp hM)
  refine ⟨hgen, hsub, fun μ hμ ↦ ?_⟩
  obtain ⟨⟨_, hascB⟩, hnotB⟩ := hsub hμ
  rw [mem_holes_iff]
  refine ⟨?_, hnotB⟩
  rw [filledHull_eq_of_frontier_subset (isCompact_drazinSpec B)
    (by rw [drazinSpec_eq_union]; exact Set.subset_union_right)
    (frontier_drazinSpec_subset_descentSpec B)]
  exact TauCeti.subset_filledHull (by rw [drazinSpec_eq_union]; exact Or.inl hascB)

/-- **Theorem 4.3(ii)** (`main.tex:1096-1099`): for $\sigma_* \in \{\sigma_{su}, \sigma_r,
\sigma_{rb}, \sigma_{re}\}$, $\sigma_*$ has the generalized filling-in-hole property and
$W_{\sigma_*}(A, B, C) \subseteq (\sigma_*(A) \cap \sigma_*(B^*)) \setminus \sigma_*(B)$ is
contained in the union of all holes of $\sigma_*(B)$. -/
theorem theorem4_3_ii (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    (HasGeneralizedFillingInHole (defectSpec A) (defectSpec B)
        (defectSpec (upperTriangularBlock A B C)) ∧
      fillingDefect (defectSpec A) (defectSpec B) (defectSpec (upperTriangularBlock A B C)) ⊆
        (defectSpec A ∩ defectSpec (precomp ℂ B : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y)) \
          defectSpec B ∧
      fillingDefect (defectSpec A) (defectSpec B) (defectSpec (upperTriangularBlock A B C)) ⊆
        holes (defectSpec B)) ∧
    (HasGeneralizedFillingInHole (rightSpec A) (rightSpec B)
        (rightSpec (upperTriangularBlock A B C)) ∧
      fillingDefect (rightSpec A) (rightSpec B) (rightSpec (upperTriangularBlock A B C)) ⊆
        (rightSpec A ∩ rightSpec (precomp ℂ B : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y)) \
          rightSpec B ∧
      fillingDefect (rightSpec A) (rightSpec B) (rightSpec (upperTriangularBlock A B C)) ⊆
        holes (rightSpec B)) ∧
    (HasGeneralizedFillingInHole (rightSemiBrowderSpec A) (rightSemiBrowderSpec B)
        (rightSemiBrowderSpec (upperTriangularBlock A B C)) ∧
      fillingDefect (rightSemiBrowderSpec A) (rightSemiBrowderSpec B)
          (rightSemiBrowderSpec (upperTriangularBlock A B C)) ⊆
        (rightSemiBrowderSpec A ∩
          rightSemiBrowderSpec (precomp ℂ B : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y)) \
          rightSemiBrowderSpec B ∧
      fillingDefect (rightSemiBrowderSpec A) (rightSemiBrowderSpec B)
          (rightSemiBrowderSpec (upperTriangularBlock A B C)) ⊆
        holes (rightSemiBrowderSpec B)) ∧
    (HasGeneralizedFillingInHole (rightSemiFredholmSpec A) (rightSemiFredholmSpec B)
        (rightSemiFredholmSpec (upperTriangularBlock A B C)) ∧
      fillingDefect (rightSemiFredholmSpec A) (rightSemiFredholmSpec B)
          (rightSemiFredholmSpec (upperTriangularBlock A B C)) ⊆
        (rightSemiFredholmSpec A ∩
          rightSemiFredholmSpec (precomp ℂ B : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y)) \
          rightSemiFredholmSpec B ∧
      fillingDefect (rightSemiFredholmSpec A) (rightSemiFredholmSpec B)
          (rightSemiFredholmSpec (upperTriangularBlock A B C)) ⊆
        holes (rightSemiFredholmSpec B)) := by
  set M := upperTriangularBlock A B C
  set B' : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y := precomp ℂ B
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- defectSpec
    have hgen := hasGeneralizedFillingInHole_of_frontier_subset
      (defectSpec_upperTriangularBlock_subset A B C)
      ((defectSpec_subset_rightSpec A).trans (rightSpec_subset_spec A))
      ((defectSpec_subset_rightSpec B).trans (rightSpec_subset_spec B))
      ((defectSpec_subset_rightSpec M).trans (rightSpec_subset_spec M))
      (isCompact_spec M)
      ((frontier_spec_subset_approxPointSpec_inter_defectSpec M).trans Set.inter_subset_right)
      (hasFillingInHole_spec A B C)
    have hsub : fillingDefect (defectSpec A) (defectSpec B) (defectSpec M) ⊆
        (defectSpec A ∩ defectSpec B') \ defectSpec B := by
      intro μ hμ
      obtain ⟨hU, hM⟩ := mem_fillingDefect_iff.mp hμ
      have hnotB : μ ∉ defectSpec B :=
        fun hB ↦ hM (defectSpec_right_subset_upperTriangularBlock A B C hB)
      have hA : μ ∈ defectSpec A := hU.resolve_right hnotB
      refine ⟨⟨hA, ?_⟩, hnotB⟩
      rw [defectSpec_precomp B, mem_approxPointSpec_iff]
      intro hna
      have hunitB : IsUnit (B - μ • ContinuousLinearMap.id ℂ Y) := by
        have hns : μ ∉ spec B := by
          rw [spec_eq_approxPointSpec_union_defectSpec, mem_union, not_or]
          exact ⟨mem_approxPointSpec_iff.not.mpr (not_not.mpr hna), hnotB⟩
        rwa [mem_spec_iff, not_not] at hns
      rw [mem_defectSpec_iff, not_not, upperTriangularBlock_sub_smul_id] at hM
      exact (mem_defectSpec_iff.mp hA) ((lemma2_7_xii _ hunitB C).1.mp hM)
    refine ⟨hgen, hsub, fun μ hμ ↦ ?_⟩
    obtain ⟨⟨_, hB'⟩, hnotB⟩ := hsub hμ
    rw [defectSpec_precomp B] at hB'
    rw [mem_holes_iff]
    refine ⟨?_, hnotB⟩
    rw [filledHull_eq_of_frontier_subset (isCompact_spec B)
      ((defectSpec_subset_rightSpec B).trans (rightSpec_subset_spec B))
      ((frontier_spec_subset_approxPointSpec_inter_defectSpec B).trans Set.inter_subset_right)]
    exact TauCeti.subset_filledHull ((approxPointSpec_subset_leftSpec B).trans
      (leftSpec_subset_spec B) hB')
  · -- rightSpec
    have hgen := hasGeneralizedFillingInHole_of_frontier_subset
      (rightSpec_upperTriangularBlock_subset A B C)
      (rightSpec_subset_spec A) (rightSpec_subset_spec B) (rightSpec_subset_spec M)
      (isCompact_spec M)
      ((frontier_spec_subset_approxPointSpec_inter_defectSpec M).trans
        (approxPointSpec_inter_defectSpec_subset_rightSpec M))
      (hasFillingInHole_spec A B C)
    have hsub : fillingDefect (rightSpec A) (rightSpec B) (rightSpec M) ⊆
        (rightSpec A ∩ rightSpec B') \ rightSpec B := by
      intro μ hμ
      obtain ⟨hU, hM⟩ := mem_fillingDefect_iff.mp hμ
      have hnotB : μ ∉ rightSpec B :=
        fun hB ↦ hM (rightSpec_right_subset_upperTriangularBlock A B C hB)
      have hA : μ ∈ rightSpec A := hU.resolve_right hnotB
      refine ⟨⟨hA, mem_rightSpec_iff.mpr fun hB'r ↦ ?_⟩, hnotB⟩
      rw [← precomp_sub_smul_id] at hB'r
      have hsurjB' : Function.Surjective
          (precomp ℂ (B - μ • ContinuousLinearMap.id ℂ Y) :
            StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y) := by
        obtain ⟨R, hR⟩ := hB'r
        exact hR.surjective
      have hbbB : IsBoundedBelowOp (B - μ • ContinuousLinearMap.id ℂ Y) :=
        (surjective_precomp_iff _).mp hsurjB'
      have hsurjB : Function.Surjective (B - μ • ContinuousLinearMap.id ℂ Y) := by
        rw [mem_rightSpec_iff, not_not] at hnotB
        obtain ⟨R, hR⟩ := hnotB
        exact hR.surjective
      have hunitB : IsUnit (B - μ • ContinuousLinearMap.id ℂ Y) :=
        isUnit_iff_bijective.mpr ⟨(isBoundedBelowOp_iff.mp hbbB).1, hsurjB⟩
      rw [mem_rightSpec_iff, not_not, upperTriangularBlock_sub_smul_id] at hM
      exact (mem_rightSpec_iff.mp hA) ((lemma2_7_x _ hunitB C).2.1.mp hM)
    refine ⟨hgen, hsub, fun μ hμ ↦ ?_⟩
    obtain ⟨⟨_, hB'⟩, hnotB⟩ := hsub hμ
    rw [mem_holes_iff]
    refine ⟨?_, hnotB⟩
    rw [filledHull_eq_of_frontier_subset (isCompact_spec B) (rightSpec_subset_spec B)
      ((frontier_spec_subset_approxPointSpec_inter_defectSpec B).trans
        (approxPointSpec_inter_defectSpec_subset_rightSpec B))]
    exact TauCeti.subset_filledHull
      ((rightSpec_precomp_subset_leftSpec B).trans (leftSpec_subset_spec B) hB')
  · -- rightSemiBrowderSpec
    have hgen := hasGeneralizedFillingInHole_of_frontier_subset
      (rightSemiBrowderSpec_upperTriangularBlock_subset A B C)
      (rightSemiBrowderSpec_subset_browderSpec A)
      (rightSemiBrowderSpec_subset_browderSpec B)
      (rightSemiBrowderSpec_subset_browderSpec M)
      (isCompact_browderSpec M)
      ((frontier_browderSpec_subset_katoSpec M).trans
        ((katoSpec_subset_thirdKatoSpec M).trans
          ((thirdKatoSpec_subset_rightSemiFredholmSpec M).trans
            ((rightSemiFredholmSpec_subset_rightSemiWeylSpec M).trans
              (rightSemiWeylSpec_subset_rightSemiBrowderSpec M)))))
      (hasFillingInHole_browderSpec A B C)
    have hsub : fillingDefect (rightSemiBrowderSpec A) (rightSemiBrowderSpec B)
          (rightSemiBrowderSpec M) ⊆
        (rightSemiBrowderSpec A ∩ rightSemiBrowderSpec B') \ rightSemiBrowderSpec B := by
      intro μ hμ
      obtain ⟨hU, hM⟩ := mem_fillingDefect_iff.mp hμ
      have hnotB : μ ∉ rightSemiBrowderSpec B :=
        fun hB ↦ hM (rightSemiBrowderSpec_right_subset_upperTriangularBlock A B C hB)
      have hA : μ ∈ rightSemiBrowderSpec A := hU.resolve_right hnotB
      refine ⟨⟨hA, mem_rightSemiBrowderSpec_iff.mpr fun hB'rb ↦ ?_⟩, hnotB⟩
      rw [mem_rightSemiBrowderSpec_iff, not_not, isRightSemiBrowder_iff] at hnotB
      rw [← precomp_sub_smul_id, isRightSemiBrowder_iff] at hB'rb
      have hBup : (B - μ • ContinuousLinearMap.id ℂ Y).IsUpperSemiFredholm := by
        have h1 : μ ∉ lowerSemiFredholmSpec B' := by
          rw [mem_lowerSemiFredholmSpec_iff, not_not, ← precomp_sub_smul_id]
          exact hB'rb.1.hasClosedFiniteCoker
        rw [lowerSemiFredholmSpec_precomp B, mem_upperSemiFredholmSpec_iff, not_not] at h1
        exact h1
      have hBfred : (B - μ • ContinuousLinearMap.id ℂ Y).IsFredholm :=
        (ContinuousLinearMap.isFredholm_iff_isUpperSemiFredholm_and_isLowerSemiFredholm _).mpr
          ⟨hBup, hnotB.1⟩
      have hB'fred : (precomp ℂ (B - μ • ContinuousLinearMap.id ℂ Y) :
          StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y).IsFredholm :=
        (ContinuousLinearMap.IsFredholm.precomp_iff _).mpr hBfred
      have hle1 : (B - μ • ContinuousLinearMap.id ℂ Y).deficiency ≤
          (B - μ • ContinuousLinearMap.id ℂ Y).nullity := lemma2_8_ii hnotB.2
      have hle2 : (precomp ℂ (B - μ • ContinuousLinearMap.id ℂ Y) :
          StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y).deficiency ≤
          (precomp ℂ (B - μ • ContinuousLinearMap.id ℂ Y) :
            StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y).nullity := lemma2_8_ii hB'rb.2
      have hidx_ge : 0 ≤ (B - μ • ContinuousLinearMap.id ℂ Y).index := by
        have : FiniteDimensional ℂ (B - μ • ContinuousLinearMap.id ℂ Y).ker :=
          hBfred.isUpperSemiFredholm.finite_ker
        have : FiniteDimensional ℂ (Y ⧸ (B - μ • ContinuousLinearMap.id ℂ Y).range) :=
          hBfred.isLowerSemiFredholm.finite_coker
        have hfin : Module.finrank ℂ (Y ⧸ (B - μ • ContinuousLinearMap.id ℂ Y).range) ≤
            Module.finrank ℂ (B - μ • ContinuousLinearMap.id ℂ Y).ker := by
          rw [ContinuousLinearMap.deficiency_def, ContinuousLinearMap.nullity_def,
            LinearMap.deficiency_def, LinearMap.nullity_def] at hle1
          have hrk1 : Module.rank ℂ (Y ⧸ LinearMap.range
              (B - μ • ContinuousLinearMap.id ℂ Y).toLinearMap) =
              (Module.finrank ℂ (Y ⧸ (B - μ • ContinuousLinearMap.id ℂ Y).range) : Cardinal) :=
            (Module.finrank_eq_rank _ _).symm
          have hrk2 : Module.rank ℂ (LinearMap.ker
              (B - μ • ContinuousLinearMap.id ℂ Y).toLinearMap) =
              (Module.finrank ℂ (B - μ • ContinuousLinearMap.id ℂ Y).ker : Cardinal) :=
            (Module.finrank_eq_rank _ _).symm
          rw [hrk1, hrk2, Cardinal.toENat_nat, Cardinal.toENat_nat] at hle1
          exact_mod_cast hle1
        rw [ContinuousLinearMap.index_def, LinearMap.index_eq_toNat_nullity_sub_toNat_deficiency,
          LinearMap.toNat_nullity_eq_finrank, LinearMap.toNat_deficiency_eq_finrank]
        exact sub_nonneg.mpr (Nat.cast_le.mpr hfin)
      have hidx'_ge : 0 ≤ (precomp ℂ (B - μ • ContinuousLinearMap.id ℂ Y) :
          StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y).index := by
        set T' : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y :=
          precomp ℂ (B - μ • ContinuousLinearMap.id ℂ Y)
        have : FiniteDimensional ℂ T'.ker := hB'fred.isUpperSemiFredholm.finite_ker
        have : FiniteDimensional ℂ (StrongDual ℂ Y ⧸ T'.range) :=
          hB'fred.isLowerSemiFredholm.finite_coker
        have hfin : Module.finrank ℂ (StrongDual ℂ Y ⧸ T'.range) ≤
            Module.finrank ℂ T'.ker := by
          rw [ContinuousLinearMap.deficiency_def, ContinuousLinearMap.nullity_def,
            LinearMap.deficiency_def, LinearMap.nullity_def] at hle2
          have hrk1 : Module.rank ℂ (StrongDual ℂ Y ⧸ LinearMap.range T'.toLinearMap) =
              (Module.finrank ℂ (StrongDual ℂ Y ⧸ T'.range) : Cardinal) :=
            (Module.finrank_eq_rank _ _).symm
          have hrk2 : Module.rank ℂ (LinearMap.ker T'.toLinearMap) =
              (Module.finrank ℂ T'.ker : Cardinal) :=
            (Module.finrank_eq_rank _ _).symm
          rw [hrk1, hrk2, Cardinal.toENat_nat, Cardinal.toENat_nat] at hle2
          exact_mod_cast hle2
        rw [ContinuousLinearMap.index_def, LinearMap.index_eq_toNat_nullity_sub_toNat_deficiency,
          LinearMap.toNat_nullity_eq_finrank, LinearMap.toNat_deficiency_eq_finrank]
        exact sub_nonneg.mpr (Nat.cast_le.mpr hfin)
      have hidx_neg : (precomp ℂ (B - μ • ContinuousLinearMap.id ℂ Y) :
          StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y).index =
          -(B - μ • ContinuousLinearMap.id ℂ Y).index := by
        have he := ContinuousLinearMap.extendedIndex_precomp
          (B - μ • ContinuousLinearMap.id ℂ Y) hBfred.isUpperSemiFredholm.isClosed_range
        rw [ContinuousLinearMap.extendedIndex_of_isFredholm hB'fred,
          ContinuousLinearMap.extendedIndex_of_isFredholm hBfred, ← EReal.coe_neg] at he
        have hr : ((precomp ℂ (B - μ • ContinuousLinearMap.id ℂ Y) :
            StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y).index : ℝ) =
            -((B - μ • ContinuousLinearMap.id ℂ Y).index : ℝ) := EReal.coe_eq_coe_iff.mp he
        exact_mod_cast hr
      have hidx0 : (B - μ • ContinuousLinearMap.id ℂ Y).index = 0 := by omega
      have hBbrow : (B - μ • ContinuousLinearMap.id ℂ Y).IsBrowder :=
        isBrowder_of_isFredholm_of_index_zero_of_hasFiniteDescent hBfred hidx0 hnotB.2
      rw [mem_rightSemiBrowderSpec_iff, not_not, upperTriangularBlock_sub_smul_id] at hM
      exact (mem_rightSemiBrowderSpec_iff.mp hA) ((lemma2_7_iv _ hBbrow C).2.1.mp hM)
    refine ⟨hgen, hsub, fun μ hμ ↦ ?_⟩
    have hnotB : μ ∉ rightSemiBrowderSpec B := (hsub hμ).2
    rw [mem_holes_iff]
    refine ⟨?_, hnotB⟩
    rw [filledHull_eq_of_frontier_subset (isCompact_browderSpec B)
      (rightSemiBrowderSpec_subset_browderSpec B)
      ((frontier_browderSpec_subset_katoSpec B).trans
        ((katoSpec_subset_thirdKatoSpec B).trans
          ((thirdKatoSpec_subset_rightSemiFredholmSpec B).trans
            ((rightSemiFredholmSpec_subset_rightSemiWeylSpec B).trans
              (rightSemiWeylSpec_subset_rightSemiBrowderSpec B)))))]
    apply TauCeti.subset_filledHull
    rw [mem_browderSpec_iff]
    intro hBbrow
    have hM := (mem_fillingDefect_iff.mp hμ).2
    rw [mem_rightSemiBrowderSpec_iff, not_not, upperTriangularBlock_sub_smul_id] at hM
    exact (mem_rightSemiBrowderSpec_iff.mp (hsub hμ).1.1)
      ((lemma2_7_iv _ hBbrow C).2.1.mp hM)
  · -- rightSemiFredholmSpec
    have hgen := hasGeneralizedFillingInHole_of_frontier_subset
      (rightSemiFredholmSpec_upperTriangularBlock_subset A B C)
      ((rightSemiFredholmSpec_subset_rightSemiWeylSpec A).trans
        ((rightSemiWeylSpec_subset_rightSemiBrowderSpec A).trans
          (rightSemiBrowderSpec_subset_browderSpec A)))
      ((rightSemiFredholmSpec_subset_rightSemiWeylSpec B).trans
        ((rightSemiWeylSpec_subset_rightSemiBrowderSpec B).trans
          (rightSemiBrowderSpec_subset_browderSpec B)))
      ((rightSemiFredholmSpec_subset_rightSemiWeylSpec M).trans
        ((rightSemiWeylSpec_subset_rightSemiBrowderSpec M).trans
          (rightSemiBrowderSpec_subset_browderSpec M)))
      (isCompact_browderSpec M)
      ((frontier_browderSpec_subset_katoSpec M).trans
        ((katoSpec_subset_thirdKatoSpec M).trans (thirdKatoSpec_subset_rightSemiFredholmSpec M)))
      (hasFillingInHole_browderSpec A B C)
    have hsub : fillingDefect (rightSemiFredholmSpec A) (rightSemiFredholmSpec B)
          (rightSemiFredholmSpec M) ⊆
        (rightSemiFredholmSpec A ∩ rightSemiFredholmSpec B') \ rightSemiFredholmSpec B := by
      intro μ hμ
      obtain ⟨hU, hM⟩ := mem_fillingDefect_iff.mp hμ
      have hnotB : μ ∉ rightSemiFredholmSpec B :=
        fun hB ↦ hM (rightSemiFredholmSpec_right_subset_upperTriangularBlock A B C hB)
      have hA : μ ∈ rightSemiFredholmSpec A := hU.resolve_right hnotB
      refine ⟨⟨hA, mem_rightSemiFredholmSpec_iff.mpr fun hB'r ↦ ?_⟩, hnotB⟩
      have hBup : (B - μ • ContinuousLinearMap.id ℂ Y).IsUpperSemiFredholm := by
        have h1 : μ ∉ lowerSemiFredholmSpec B' := by
          rw [mem_lowerSemiFredholmSpec_iff, not_not, ← precomp_sub_smul_id]
          rw [← precomp_sub_smul_id] at hB'r
          exact hB'r.hasClosedFiniteCoker
        rw [lowerSemiFredholmSpec_precomp B, mem_upperSemiFredholmSpec_iff, not_not] at h1
        exact h1
      rw [mem_rightSemiFredholmSpec_iff, not_not] at hnotB
      have hBfred : (B - μ • ContinuousLinearMap.id ℂ Y).IsFredholm :=
        (ContinuousLinearMap.isFredholm_iff_isUpperSemiFredholm_and_isLowerSemiFredholm _).mpr
          ⟨hBup, hnotB⟩
      rw [mem_rightSemiFredholmSpec_iff, not_not, upperTriangularBlock_sub_smul_id] at hM
      exact (mem_rightSemiFredholmSpec_iff.mp hA) ((lemma2_7_vi _ hBfred C).2.1.mp hM)
    refine ⟨hgen, hsub, fun μ hμ ↦ ?_⟩
    obtain ⟨⟨_, hB'⟩, hnotB⟩ := hsub hμ
    rw [mem_holes_iff]
    refine ⟨?_, hnotB⟩
    rw [filledHull_eq_of_frontier_subset (isCompact_browderSpec B)
      ((rightSemiFredholmSpec_subset_rightSemiWeylSpec B).trans
        ((rightSemiWeylSpec_subset_rightSemiBrowderSpec B).trans
          (rightSemiBrowderSpec_subset_browderSpec B)))
      ((frontier_browderSpec_subset_katoSpec B).trans
        ((katoSpec_subset_thirdKatoSpec B).trans (thirdKatoSpec_subset_rightSemiFredholmSpec B)))]
    exact TauCeti.subset_filledHull
      ((rightSemiFredholmSpec_precomp_subset_leftSemiFredholmSpec B).trans
        ((leftSemiFredholmSpec_subset_leftSemiWeylSpec B).trans
          ((leftSemiWeylSpec_subset_leftSemiBrowderSpec B).trans
            (leftSemiBrowderSpec_subset_browderSpec B))) hB')

/-- Counterexample to the literal statements in **Theorem 4.3(iii)** (`main.tex:1103-1105`):
on $X = Y = \ell^2(\mathbb{N}, \mathbb{C})$ with $L = \mathrm{lpLeftShift}$,
$R = \mathrm{lpRightShift}$, $A = L^2$, $B = R$, and $C = 0$, the point
$\mu = 0$ lies in $W_{\sigma_{rw}}(A, B, 0)$ and $W_{\sigma_{sw}}(A, B, 0)$, yet lies in neither
$(\sigma_*(A) \cup \sigma_*(B^*)) \setminus \sigma_{SF-}(B)$ nor the holes of $\sigma_*(B)$
(since $0 \in \sigma_*(B)$). -/
theorem theorem4_3_iii_erratum_counterexample :
    let A : L2 →L[ℂ] L2 := (InnerProductSpace.lpLeftShift ℂ ℂ) ^ 2
    let B : L2 →L[ℂ] L2 := InnerProductSpace.lpRightShift ℂ ℂ
    let M : L2 × L2 →L[ℂ] L2 × L2 := upperTriangularBlock A B 0
    (0 : ℂ) ∈ fillingDefect (rightSemiWeylSpec A) (rightSemiWeylSpec B) (rightSemiWeylSpec M) ∧
      (0 : ℂ) ∈ fillingDefect (lowerSemiWeylSpec A) (lowerSemiWeylSpec B) (lowerSemiWeylSpec M) ∧
      (0 : ℂ) ∉ (rightSemiWeylSpec A ∪
        rightSemiWeylSpec (precomp ℂ B : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2)) \
          lowerSemiFredholmSpec B ∧
      (0 : ℂ) ∉ (lowerSemiWeylSpec A ∪
        lowerSemiWeylSpec (precomp ℂ B : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2)) \
          lowerSemiFredholmSpec B ∧
      (0 : ℂ) ∉ holes (rightSemiWeylSpec B) ∧
      (0 : ℂ) ∉ holes (lowerSemiWeylSpec B) := by
  intro A B M
  obtain ⟨hAf, hAi⟩ := isFredholm_and_index_sq isFredholm_lpLeftShift
  have hAi2 : A.index = 2 := by rw [hAi, index_lpLeftShift]; norm_num
  have hBf : B.IsFredholm := isFredholm_lpRightShift
  have hBi : B.index = -1 := index_lpRightShift
  have hMf : M.IsFredholm := (lemma2_4_ii A B 0).1 hAf hBf
  have hMi : M.index = 1 := by rw [index_upperTriangularBlock hAf hBf 0, hAi2, hBi]; norm_num
  have hMext : (0 : EReal) ≤ M.extendedIndex := by
    rw [ContinuousLinearMap.extendedIndex_of_isFredholm hMf, hMi]; norm_num
  have hAext : (0 : EReal) ≤ A.extendedIndex := by
    rw [ContinuousLinearMap.extendedIndex_of_isFredholm hAf, hAi2]; norm_num
  have hBext : ¬ ((0 : EReal) ≤ B.extendedIndex) := by
    rw [ContinuousLinearMap.extendedIndex_of_isFredholm hBf, hBi]; norm_num
  have hB'f : (precomp ℂ B : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2).IsFredholm :=
    (ContinuousLinearMap.IsFredholm.precomp_iff B).mpr hBf
  have hB'ext : (0 : EReal) ≤
      (precomp ℂ B : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2).extendedIndex := by
    rw [ContinuousLinearMap.extendedIndex_precomp B hBf.isUpperSemiFredholm.isClosed_range,
      ContinuousLinearMap.extendedIndex_of_isFredholm hBf, hBi]
    norm_num
  have h0B_rw : (0 : ℂ) ∈ rightSemiWeylSpec B := by
    simp only [mem_rightSemiWeylSpec_iff, zero_smul, sub_zero, isRightSemiWeyl_iff]
    exact fun h ↦ hBext h.2
  have h0B_sw : (0 : ℂ) ∈ lowerSemiWeylSpec B := by
    simp only [mem_lowerSemiWeylSpec_iff, zero_smul, sub_zero, isLowerSemiWeyl_iff]
    exact fun h ↦ hBext h.2
  have h0M_rw : (0 : ℂ) ∉ rightSemiWeylSpec M := by
    simp only [mem_rightSemiWeylSpec_iff, not_not, zero_smul, sub_zero, isRightSemiWeyl_iff]
    exact ⟨hMf.isLowerSemiFredholm, hMext⟩
  have h0M_sw : (0 : ℂ) ∉ lowerSemiWeylSpec M := by
    simp only [mem_lowerSemiWeylSpec_iff, not_not, zero_smul, sub_zero, isLowerSemiWeyl_iff]
    exact ⟨hMf.hasClosedFiniteCoker, hMext⟩
  have h0A_rw : (0 : ℂ) ∉ rightSemiWeylSpec A := by
    simp only [mem_rightSemiWeylSpec_iff, not_not, zero_smul, sub_zero, isRightSemiWeyl_iff]
    exact ⟨hAf.isLowerSemiFredholm, hAext⟩
  have h0A_sw : (0 : ℂ) ∉ lowerSemiWeylSpec A := by
    simp only [mem_lowerSemiWeylSpec_iff, not_not, zero_smul, sub_zero, isLowerSemiWeyl_iff]
    exact ⟨hAf.hasClosedFiniteCoker, hAext⟩
  have h0B'_rw : (0 : ℂ) ∉ rightSemiWeylSpec
      (precomp ℂ B : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) := by
    simp only [mem_rightSemiWeylSpec_iff, not_not, zero_smul, sub_zero, isRightSemiWeyl_iff]
    exact ⟨hB'f.isLowerSemiFredholm, hB'ext⟩
  have h0B'_sw : (0 : ℂ) ∉ lowerSemiWeylSpec
      (precomp ℂ B : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) := by
    simp only [mem_lowerSemiWeylSpec_iff, not_not, zero_smul, sub_zero, isLowerSemiWeyl_iff]
    exact ⟨hB'f.hasClosedFiniteCoker, hB'ext⟩
  exact ⟨mem_fillingDefect_iff.mpr ⟨Or.inr h0B_rw, h0M_rw⟩,
    mem_fillingDefect_iff.mpr ⟨Or.inr h0B_sw, h0M_sw⟩,
    fun h ↦ h.1.elim h0A_rw h0B'_rw, fun h ↦ h.1.elim h0A_sw h0B'_sw,
    fun h ↦ (mem_holes_iff.mp h).2 h0B_rw, fun h ↦ (mem_holes_iff.mp h).2 h0B_sw⟩

/-- Sharp repair of **Theorem 4.3(iii)** (`main.tex:1080-1086, 1103-1105`): both $\sigma_{rw}$ and
$\sigma_{sw}$ have the generalized filling-in-hole property, with the dual semi-Weyl spectra
$\sigma_{lw}(B^*)$ / $\sigma_{aw}(B^*)$ in the defect inclusion and $\eta(\sigma_*(B))$ replacing
the holes of $\sigma_*(B)$. -/
theorem theorem4_3_iii_repaired (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    (HasGeneralizedFillingInHole (rightSemiWeylSpec A) (rightSemiWeylSpec B)
        (rightSemiWeylSpec (upperTriangularBlock A B C)) ∧
      fillingDefect (rightSemiWeylSpec A) (rightSemiWeylSpec B)
          (rightSemiWeylSpec (upperTriangularBlock A B C)) ⊆
        (rightSemiWeylSpec A ∪
          leftSemiWeylSpec (precomp ℂ B : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y)) \
          lowerSemiFredholmSpec B ∧
      fillingDefect (rightSemiWeylSpec A) (rightSemiWeylSpec B)
          (rightSemiWeylSpec (upperTriangularBlock A B C)) ⊆
        Complex.polynomialHull (rightSemiWeylSpec B)) ∧
    (HasGeneralizedFillingInHole (lowerSemiWeylSpec A) (lowerSemiWeylSpec B)
        (lowerSemiWeylSpec (upperTriangularBlock A B C)) ∧
      fillingDefect (lowerSemiWeylSpec A) (lowerSemiWeylSpec B)
          (lowerSemiWeylSpec (upperTriangularBlock A B C)) ⊆
        (lowerSemiWeylSpec A ∪
          upperSemiWeylSpec (precomp ℂ B : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y)) \
          lowerSemiFredholmSpec B ∧
      fillingDefect (lowerSemiWeylSpec A) (lowerSemiWeylSpec B)
          (lowerSemiWeylSpec (upperTriangularBlock A B C)) ⊆
        Complex.polynomialHull (lowerSemiWeylSpec B)) := by
  set M := upperTriangularBlock A B C
  set B' : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y := precomp ℂ B
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact hasGeneralizedFillingInHole_of_frontier_subset
      (rightSemiWeylSpec_upperTriangularBlock_subset A B C)
      ((rightSemiWeylSpec_subset_rightSemiBrowderSpec A).trans
        (rightSemiBrowderSpec_subset_browderSpec A))
      ((rightSemiWeylSpec_subset_rightSemiBrowderSpec B).trans
        (rightSemiBrowderSpec_subset_browderSpec B))
      ((rightSemiWeylSpec_subset_rightSemiBrowderSpec M).trans
        (rightSemiBrowderSpec_subset_browderSpec M))
      (isCompact_browderSpec M)
      ((frontier_browderSpec_subset_katoSpec M).trans
        ((katoSpec_subset_thirdKatoSpec M).trans
          ((thirdKatoSpec_subset_rightSemiFredholmSpec M).trans
            (rightSemiFredholmSpec_subset_rightSemiWeylSpec M))))
      (hasFillingInHole_browderSpec A B C)
  · intro μ hμ
    obtain ⟨hU, hM⟩ := mem_fillingDefect_iff.mp hμ
    rw [mem_rightSemiWeylSpec_iff, not_not, upperTriangularBlock_sub_smul_id,
      isRightSemiWeyl_iff] at hM
    have hBlow : (B - μ • ContinuousLinearMap.id ℂ Y).IsLowerSemiFredholm :=
      isLowerSemiFredholm_right_of_upperTriangularBlock hM.1
    refine ⟨?_, fun hBsf ↦ (mem_lowerSemiFredholmSpec_iff.mp hBsf) hBlow.hasClosedFiniteCoker⟩
    by_contra hnot
    rw [mem_union, not_or] at hnot
    have hBlw : IsLeftSemiWeyl
        (precomp ℂ (B - μ • ContinuousLinearMap.id ℂ Y) : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y) := by
      have h := hnot.2
      rwa [mem_leftSemiWeylSpec_iff, not_not, ← precomp_sub_smul_id] at h
    have hBext : 0 ≤ (B - μ • ContinuousLinearMap.id ℂ Y).extendedIndex := by
      have hle := (isLeftSemiWeyl_iff.mp hBlw).2
      rw [ContinuousLinearMap.extendedIndex_precomp _ hBlow.isClosed_range] at hle
      induction hx : (B - μ • ContinuousLinearMap.id ℂ Y).extendedIndex using EReal.rec <;>
        simp_all
    exact hU.elim hnot.1 fun hBrw ↦
      (mem_rightSemiWeylSpec_iff.mp hBrw) (isRightSemiWeyl_iff.mpr ⟨hBlow, hBext⟩)
  · intro μ hμ
    obtain ⟨hU, hM⟩ := mem_fillingDefect_iff.mp hμ
    by_contra hnot
    rw [(proposition4_2_ii B).2.2.2.2.2.2.2.1] at hnot
    have hBbrow : (B - μ • ContinuousLinearMap.id ℂ Y).IsBrowder := by
      have : μ ∉ browderSpec B := fun h ↦ hnot (Complex.subset_polynomialHull _ h)
      rwa [mem_browderSpec_iff, not_not] at this
    have hBweyl : (B - μ • ContinuousLinearMap.id ℂ Y).IsWeyl := hBbrow.isWeyl
    rw [mem_rightSemiWeylSpec_iff, not_not, upperTriangularBlock_sub_smul_id] at hM
    have hArw : IsRightSemiWeyl (A - μ • ContinuousLinearMap.id ℂ X) :=
      (lemma2_7_viii _ hBweyl C).2.1.mp hM
    have hBrw : IsRightSemiWeyl (B - μ • ContinuousLinearMap.id ℂ Y) :=
      isRightSemiWeyl_iff.mpr ⟨hBweyl.isFredholm.isLowerSemiFredholm,
        (extendedIndex_eq_zero_of_isWeyl hBweyl).symm.le⟩
    exact hU.elim (fun h ↦ (mem_rightSemiWeylSpec_iff.mp h) hArw)
      (fun h ↦ (mem_rightSemiWeylSpec_iff.mp h) hBrw)
  · exact hasGeneralizedFillingInHole_of_frontier_subset
      (lowerSemiWeylSpec_upperTriangularBlock_subset A B C)
      ((lowerSemiWeylSpec_subset_lowerSemiBrowderSpec A).trans
        (lowerSemiBrowderSpec_subset_browderSpec A))
      ((lowerSemiWeylSpec_subset_lowerSemiBrowderSpec B).trans
        (lowerSemiBrowderSpec_subset_browderSpec B))
      ((lowerSemiWeylSpec_subset_lowerSemiBrowderSpec M).trans
        (lowerSemiBrowderSpec_subset_browderSpec M))
      (isCompact_browderSpec M)
      ((frontier_browderSpec_subset_katoSpec M).trans
        ((katoSpec_subset_lowerSemiFredholmSpec M).trans
          (lowerSemiFredholmSpec_subset_lowerSemiWeylSpec M)))
      (hasFillingInHole_browderSpec A B C)
  · intro μ hμ
    obtain ⟨hU, hM⟩ := mem_fillingDefect_iff.mp hμ
    rw [mem_lowerSemiWeylSpec_iff, not_not, upperTriangularBlock_sub_smul_id,
      isLowerSemiWeyl_iff] at hM
    have hBcoker : (B - μ • ContinuousLinearMap.id ℂ Y).HasClosedFiniteCoker :=
      hasClosedFiniteCoker_right_of_upperTriangularBlock hM.1
    refine ⟨?_, fun hBsf ↦ (mem_lowerSemiFredholmSpec_iff.mp hBsf) hBcoker⟩
    rw [upperSemiWeylSpec_precomp B]
    exact hU
  · intro μ hμ
    obtain ⟨hU, hM⟩ := mem_fillingDefect_iff.mp hμ
    by_contra hnot
    rw [(proposition4_2_ii B).2.2.2.2.2.2.1] at hnot
    have hBbrow : (B - μ • ContinuousLinearMap.id ℂ Y).IsBrowder := by
      have : μ ∉ browderSpec B := fun h ↦ hnot (Complex.subset_polynomialHull _ h)
      rwa [mem_browderSpec_iff, not_not] at this
    have hBweyl : (B - μ • ContinuousLinearMap.id ℂ Y).IsWeyl := hBbrow.isWeyl
    rw [mem_lowerSemiWeylSpec_iff, not_not, upperTriangularBlock_sub_smul_id] at hM
    have hAsw : IsLowerSemiWeyl (A - μ • ContinuousLinearMap.id ℂ X) :=
      (lemma2_7_viii _ hBweyl C).2.2.2.mp hM
    have hBsw : IsLowerSemiWeyl (B - μ • ContinuousLinearMap.id ℂ Y) :=
      isLowerSemiWeyl_iff.mpr ⟨hBweyl.isFredholm.hasClosedFiniteCoker,
        (extendedIndex_eq_zero_of_isWeyl hBweyl).symm.le⟩
    exact hU.elim (fun h ↦ (mem_lowerSemiWeylSpec_iff.mp h) hAsw)
      (fun h ↦ (mem_lowerSemiWeylSpec_iff.mp h) hBsw)

end Theorem4_3

/-! ### 5. Theorem 4.4 (`main.tex:1167-1184`) and Erratum 5 for (ii) -/

section Theorem4_4

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

/-- **Theorem 4.4(i)** (`main.tex:1167-1177`): for $\sigma_* \in \{\sigma_l, \sigma_{lb},
\sigma_{le}\}$, $\sigma_*$ has the generalized filling-in-hole property and
$W_{\sigma_*}(A, B, C) \subseteq (\sigma_*(B) \cap \sigma_*(A^*)) \setminus \sigma_*(A)$ is
contained in the union of all holes of $\sigma_*(A)$. -/
theorem theorem4_4_i (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    (HasGeneralizedFillingInHole (leftSpec A) (leftSpec B)
        (leftSpec (upperTriangularBlock A B C)) ∧
      fillingDefect (leftSpec A) (leftSpec B) (leftSpec (upperTriangularBlock A B C)) ⊆
        (leftSpec B ∩ leftSpec (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X)) \
          leftSpec A ∧
      fillingDefect (leftSpec A) (leftSpec B) (leftSpec (upperTriangularBlock A B C)) ⊆
        holes (leftSpec A)) ∧
    (HasGeneralizedFillingInHole (leftSemiBrowderSpec A) (leftSemiBrowderSpec B)
        (leftSemiBrowderSpec (upperTriangularBlock A B C)) ∧
      fillingDefect (leftSemiBrowderSpec A) (leftSemiBrowderSpec B)
          (leftSemiBrowderSpec (upperTriangularBlock A B C)) ⊆
        (leftSemiBrowderSpec B ∩
          leftSemiBrowderSpec (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X)) \
          leftSemiBrowderSpec A ∧
      fillingDefect (leftSemiBrowderSpec A) (leftSemiBrowderSpec B)
          (leftSemiBrowderSpec (upperTriangularBlock A B C)) ⊆
        holes (leftSemiBrowderSpec A)) ∧
    (HasGeneralizedFillingInHole (leftSemiFredholmSpec A) (leftSemiFredholmSpec B)
        (leftSemiFredholmSpec (upperTriangularBlock A B C)) ∧
      fillingDefect (leftSemiFredholmSpec A) (leftSemiFredholmSpec B)
          (leftSemiFredholmSpec (upperTriangularBlock A B C)) ⊆
        (leftSemiFredholmSpec B ∩
          leftSemiFredholmSpec (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X)) \
          leftSemiFredholmSpec A ∧
      fillingDefect (leftSemiFredholmSpec A) (leftSemiFredholmSpec B)
          (leftSemiFredholmSpec (upperTriangularBlock A B C)) ⊆
        holes (leftSemiFredholmSpec A)) := by
  set M := upperTriangularBlock A B C
  set A' : StrongDual ℂ X →L[ℂ] StrongDual ℂ X := precomp ℂ A
  refine ⟨?_, ?_, ?_⟩
  · -- leftSpec
    have hgen := hasGeneralizedFillingInHole_of_frontier_subset
      (leftSpec_upperTriangularBlock_subset A B C)
      (leftSpec_subset_spec A) (leftSpec_subset_spec B) (leftSpec_subset_spec M)
      (isCompact_spec M)
      ((frontier_spec_subset_approxPointSpec_inter_defectSpec M).trans
        (approxPointSpec_inter_defectSpec_subset_leftSpec M))
      (hasFillingInHole_spec A B C)
    have hsub : fillingDefect (leftSpec A) (leftSpec B) (leftSpec M) ⊆
        (leftSpec B ∩ leftSpec A') \ leftSpec A := by
      intro μ hμ
      obtain ⟨hU, hM⟩ := mem_fillingDefect_iff.mp hμ
      have hnotA : μ ∉ leftSpec A :=
        fun hA ↦ hM (leftSpec_left_subset_upperTriangularBlock A B C hA)
      have hB : μ ∈ leftSpec B := hU.resolve_left hnotA
      refine ⟨⟨hB, mem_leftSpec_iff.mpr fun hA'l ↦ ?_⟩, hnotA⟩
      rw [← precomp_sub_smul_id] at hA'l
      have hbbA' : IsBoundedBelowOp
          (precomp ℂ (A - μ • ContinuousLinearMap.id ℂ X) :
            StrongDual ℂ X →L[ℂ] StrongDual ℂ X) := by
        obtain ⟨L, hL⟩ := hA'l
        rw [isBoundedBelowOp_iff_exists_pos_norm_le]
        set c := (max ‖L‖ 1)⁻¹
        refine ⟨c, inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _)), fun φ ↦ ?_⟩
        have hMpos : 0 < max ‖L‖ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        rw [inv_mul_le_iff₀ hMpos]
        calc ‖φ‖ = ‖L ((precomp ℂ (A - μ • ContinuousLinearMap.id ℂ X) :
                StrongDual ℂ X →L[ℂ] StrongDual ℂ X) φ)‖ := by rw [hL φ]
          _ ≤ ‖L‖ * ‖(precomp ℂ (A - μ • ContinuousLinearMap.id ℂ X) :
                StrongDual ℂ X →L[ℂ] StrongDual ℂ X) φ‖ := L.le_opNorm _
          _ ≤ max ‖L‖ 1 * ‖(precomp ℂ (A - μ • ContinuousLinearMap.id ℂ X) :
                StrongDual ℂ X →L[ℂ] StrongDual ℂ X) φ‖ :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      have hsurjA : Function.Surjective (A - μ • ContinuousLinearMap.id ℂ X) :=
        (isBoundedBelowOp_precomp_iff _).mp hbbA'
      have hinjA : Function.Injective (A - μ • ContinuousLinearMap.id ℂ X) := by
        rw [mem_leftSpec_iff, not_not] at hnotA
        obtain ⟨L, hL⟩ := hnotA
        exact hL.injective
      have hunitA : IsUnit (A - μ • ContinuousLinearMap.id ℂ X) :=
        isUnit_iff_bijective.mpr ⟨hinjA, hsurjA⟩
      rw [mem_leftSpec_iff, not_not, upperTriangularBlock_sub_smul_id] at hM
      exact (mem_leftSpec_iff.mp hB) ((lemma2_7_ix hunitA _ C).1.mp hM)
    refine ⟨hgen, hsub, fun μ hμ ↦ ?_⟩
    obtain ⟨⟨_, hA'⟩, hnotA⟩ := hsub hμ
    rw [mem_holes_iff]
    refine ⟨?_, hnotA⟩
    rw [filledHull_eq_of_frontier_subset (isCompact_spec A) (leftSpec_subset_spec A)
      ((frontier_spec_subset_approxPointSpec_inter_defectSpec A).trans
        (approxPointSpec_inter_defectSpec_subset_leftSpec A))]
    exact TauCeti.subset_filledHull
      ((leftSpec_precomp_subset_rightSpec A).trans (rightSpec_subset_spec A) hA')
  · -- leftSemiBrowderSpec
    have hgen := hasGeneralizedFillingInHole_of_frontier_subset
      (leftSemiBrowderSpec_upperTriangularBlock_subset A B C)
      (leftSemiBrowderSpec_subset_browderSpec A)
      (leftSemiBrowderSpec_subset_browderSpec B)
      (leftSemiBrowderSpec_subset_browderSpec M)
      (isCompact_browderSpec M)
      ((frontier_browderSpec_subset_katoSpec M).trans
        ((katoSpec_subset_thirdKatoSpec M).trans
          ((thirdKatoSpec_subset_leftSemiFredholmSpec M).trans
            ((leftSemiFredholmSpec_subset_leftSemiWeylSpec M).trans
              (leftSemiWeylSpec_subset_leftSemiBrowderSpec M)))))
      (hasFillingInHole_browderSpec A B C)
    have hsub : fillingDefect (leftSemiBrowderSpec A) (leftSemiBrowderSpec B)
          (leftSemiBrowderSpec M) ⊆
        (leftSemiBrowderSpec B ∩ leftSemiBrowderSpec A') \ leftSemiBrowderSpec A := by
      intro μ hμ
      obtain ⟨hU, hM⟩ := mem_fillingDefect_iff.mp hμ
      have hnotA : μ ∉ leftSemiBrowderSpec A :=
        fun hA ↦ hM (leftSemiBrowderSpec_left_subset_upperTriangularBlock A B C hA)
      have hB : μ ∈ leftSemiBrowderSpec B := hU.resolve_left hnotA
      refine ⟨⟨hB, mem_leftSemiBrowderSpec_iff.mpr fun hA'lb ↦ ?_⟩, hnotA⟩
      rw [mem_leftSemiBrowderSpec_iff, not_not, isLeftSemiBrowder_iff] at hnotA
      rw [← precomp_sub_smul_id, isLeftSemiBrowder_iff] at hA'lb
      have hAup : (A - μ • ContinuousLinearMap.id ℂ X).IsUpperSemiFredholm :=
        (isLeftSemiFredholm_iff_isUpperSemiFredholm_and_closedComplemented_range.mp hnotA.1).1
      have hAcoker : (A - μ • ContinuousLinearMap.id ℂ X).HasClosedFiniteCoker := by
        have h1 : μ ∉ upperSemiFredholmSpec A' := by
          rw [mem_upperSemiFredholmSpec_iff, not_not, ← precomp_sub_smul_id]
          exact (isLeftSemiFredholm_iff_isUpperSemiFredholm_and_closedComplemented_range.mp
            hA'lb.1).1
        rw [upperSemiFredholmSpec_precomp A, mem_lowerSemiFredholmSpec_iff, not_not] at h1
        exact h1
      have hAfred : (A - μ • ContinuousLinearMap.id ℂ X).IsFredholm :=
        (ContinuousLinearMap.isFredholm_iff_isUpperSemiFredholm_and_hasClosedFiniteCoker _).mpr
          ⟨hAup, hAcoker⟩
      have hA'fred : (precomp ℂ (A - μ • ContinuousLinearMap.id ℂ X) :
          StrongDual ℂ X →L[ℂ] StrongDual ℂ X).IsFredholm :=
        (ContinuousLinearMap.IsFredholm.precomp_iff _).mpr hAfred
      have hle1 : (A - μ • ContinuousLinearMap.id ℂ X).nullity ≤
          (A - μ • ContinuousLinearMap.id ℂ X).deficiency := lemma2_8_i hnotA.2
      have hle2 : (precomp ℂ (A - μ • ContinuousLinearMap.id ℂ X) :
          StrongDual ℂ X →L[ℂ] StrongDual ℂ X).nullity ≤
          (precomp ℂ (A - μ • ContinuousLinearMap.id ℂ X) :
            StrongDual ℂ X →L[ℂ] StrongDual ℂ X).deficiency := lemma2_8_i hA'lb.2
      have hidx_le : (A - μ • ContinuousLinearMap.id ℂ X).index ≤ 0 := by
        have : FiniteDimensional ℂ (A - μ • ContinuousLinearMap.id ℂ X).ker :=
          hAfred.isUpperSemiFredholm.finite_ker
        have : FiniteDimensional ℂ (X ⧸ (A - μ • ContinuousLinearMap.id ℂ X).range) :=
          hAfred.isLowerSemiFredholm.finite_coker
        have hfin : Module.finrank ℂ (A - μ • ContinuousLinearMap.id ℂ X).ker ≤
            Module.finrank ℂ (X ⧸ (A - μ • ContinuousLinearMap.id ℂ X).range) := by
          rw [ContinuousLinearMap.deficiency_def, ContinuousLinearMap.nullity_def,
            LinearMap.deficiency_def, LinearMap.nullity_def] at hle1
          have hrk1 : Module.rank ℂ (X ⧸ LinearMap.range
              (A - μ • ContinuousLinearMap.id ℂ X).toLinearMap) =
              (Module.finrank ℂ (X ⧸ (A - μ • ContinuousLinearMap.id ℂ X).range) : Cardinal) :=
            (Module.finrank_eq_rank _ _).symm
          have hrk2 : Module.rank ℂ (LinearMap.ker
              (A - μ • ContinuousLinearMap.id ℂ X).toLinearMap) =
              (Module.finrank ℂ (A - μ • ContinuousLinearMap.id ℂ X).ker : Cardinal) :=
            (Module.finrank_eq_rank _ _).symm
          rw [hrk1, hrk2, Cardinal.toENat_nat, Cardinal.toENat_nat] at hle1
          exact_mod_cast hle1
        rw [ContinuousLinearMap.index_def, LinearMap.index_eq_toNat_nullity_sub_toNat_deficiency,
          LinearMap.toNat_nullity_eq_finrank, LinearMap.toNat_deficiency_eq_finrank]
        exact sub_nonpos.mpr (Nat.cast_le.mpr hfin)
      have hidx'_le : (precomp ℂ (A - μ • ContinuousLinearMap.id ℂ X) :
          StrongDual ℂ X →L[ℂ] StrongDual ℂ X).index ≤ 0 := by
        set T' : StrongDual ℂ X →L[ℂ] StrongDual ℂ X :=
          precomp ℂ (A - μ • ContinuousLinearMap.id ℂ X)
        have : FiniteDimensional ℂ T'.ker := hA'fred.isUpperSemiFredholm.finite_ker
        have : FiniteDimensional ℂ (StrongDual ℂ X ⧸ T'.range) :=
          hA'fred.isLowerSemiFredholm.finite_coker
        have hfin : Module.finrank ℂ T'.ker ≤
            Module.finrank ℂ (StrongDual ℂ X ⧸ T'.range) := by
          rw [ContinuousLinearMap.deficiency_def, ContinuousLinearMap.nullity_def,
            LinearMap.deficiency_def, LinearMap.nullity_def] at hle2
          have hrk1 : Module.rank ℂ (StrongDual ℂ X ⧸ LinearMap.range T'.toLinearMap) =
              (Module.finrank ℂ (StrongDual ℂ X ⧸ T'.range) : Cardinal) :=
            (Module.finrank_eq_rank _ _).symm
          have hrk2 : Module.rank ℂ (LinearMap.ker T'.toLinearMap) =
              (Module.finrank ℂ T'.ker : Cardinal) :=
            (Module.finrank_eq_rank _ _).symm
          rw [hrk1, hrk2, Cardinal.toENat_nat, Cardinal.toENat_nat] at hle2
          exact_mod_cast hle2
        rw [ContinuousLinearMap.index_def, LinearMap.index_eq_toNat_nullity_sub_toNat_deficiency,
          LinearMap.toNat_nullity_eq_finrank, LinearMap.toNat_deficiency_eq_finrank]
        exact sub_nonpos.mpr (Nat.cast_le.mpr hfin)
      have hidx_neg : (precomp ℂ (A - μ • ContinuousLinearMap.id ℂ X) :
          StrongDual ℂ X →L[ℂ] StrongDual ℂ X).index =
          -(A - μ • ContinuousLinearMap.id ℂ X).index := by
        have he := ContinuousLinearMap.extendedIndex_precomp
          (A - μ • ContinuousLinearMap.id ℂ X) hAfred.isUpperSemiFredholm.isClosed_range
        rw [ContinuousLinearMap.extendedIndex_of_isFredholm hA'fred,
          ContinuousLinearMap.extendedIndex_of_isFredholm hAfred, ← EReal.coe_neg] at he
        have hr : ((precomp ℂ (A - μ • ContinuousLinearMap.id ℂ X) :
            StrongDual ℂ X →L[ℂ] StrongDual ℂ X).index : ℝ) =
            -((A - μ • ContinuousLinearMap.id ℂ X).index : ℝ) := EReal.coe_eq_coe_iff.mp he
        exact_mod_cast hr
      have hidx0 : (A - μ • ContinuousLinearMap.id ℂ X).index = 0 := by omega
      have hAbrow : (A - μ • ContinuousLinearMap.id ℂ X).IsBrowder :=
        isBrowder_of_isFredholm_of_index_zero_of_hasFiniteAscent hAfred hidx0 hnotA.2
      rw [mem_leftSemiBrowderSpec_iff, not_not, upperTriangularBlock_sub_smul_id] at hM
      exact (mem_leftSemiBrowderSpec_iff.mp hB) ((lemma2_7_iii hAbrow _ C).1.mp hM)
    refine ⟨hgen, hsub, fun μ hμ ↦ ?_⟩
    have hnotA : μ ∉ leftSemiBrowderSpec A := (hsub hμ).2
    rw [mem_holes_iff]
    refine ⟨?_, hnotA⟩
    rw [filledHull_eq_of_frontier_subset (isCompact_browderSpec A)
      (leftSemiBrowderSpec_subset_browderSpec A)
      ((frontier_browderSpec_subset_katoSpec A).trans
        ((katoSpec_subset_thirdKatoSpec A).trans
          ((thirdKatoSpec_subset_leftSemiFredholmSpec A).trans
            ((leftSemiFredholmSpec_subset_leftSemiWeylSpec A).trans
              (leftSemiWeylSpec_subset_leftSemiBrowderSpec A)))))]
    apply TauCeti.subset_filledHull
    rw [mem_browderSpec_iff]
    intro hAbrow
    have hM := (mem_fillingDefect_iff.mp hμ).2
    rw [mem_leftSemiBrowderSpec_iff, not_not, upperTriangularBlock_sub_smul_id] at hM
    exact (mem_leftSemiBrowderSpec_iff.mp (hsub hμ).1.1)
      ((lemma2_7_iii hAbrow _ C).1.mp hM)
  · -- leftSemiFredholmSpec
    have hgen := hasGeneralizedFillingInHole_of_frontier_subset
      (leftSemiFredholmSpec_upperTriangularBlock_subset A B C)
      ((leftSemiFredholmSpec_subset_leftSemiWeylSpec A).trans
        ((leftSemiWeylSpec_subset_leftSemiBrowderSpec A).trans
          (leftSemiBrowderSpec_subset_browderSpec A)))
      ((leftSemiFredholmSpec_subset_leftSemiWeylSpec B).trans
        ((leftSemiWeylSpec_subset_leftSemiBrowderSpec B).trans
          (leftSemiBrowderSpec_subset_browderSpec B)))
      ((leftSemiFredholmSpec_subset_leftSemiWeylSpec M).trans
        ((leftSemiWeylSpec_subset_leftSemiBrowderSpec M).trans
          (leftSemiBrowderSpec_subset_browderSpec M)))
      (isCompact_browderSpec M)
      ((frontier_browderSpec_subset_katoSpec M).trans
        ((katoSpec_subset_thirdKatoSpec M).trans (thirdKatoSpec_subset_leftSemiFredholmSpec M)))
      (hasFillingInHole_browderSpec A B C)
    have hsub : fillingDefect (leftSemiFredholmSpec A) (leftSemiFredholmSpec B)
          (leftSemiFredholmSpec M) ⊆
        (leftSemiFredholmSpec B ∩ leftSemiFredholmSpec A') \ leftSemiFredholmSpec A := by
      intro μ hμ
      obtain ⟨hU, hM⟩ := mem_fillingDefect_iff.mp hμ
      have hnotA : μ ∉ leftSemiFredholmSpec A :=
        fun hA ↦ hM (leftSemiFredholmSpec_left_subset_upperTriangularBlock A B C hA)
      have hB : μ ∈ leftSemiFredholmSpec B := hU.resolve_left hnotA
      refine ⟨⟨hB, mem_leftSemiFredholmSpec_iff.mpr fun hA'l ↦ ?_⟩, hnotA⟩
      have hAcoker : (A - μ • ContinuousLinearMap.id ℂ X).HasClosedFiniteCoker := by
        have h1 : μ ∉ upperSemiFredholmSpec A' := by
          rw [mem_upperSemiFredholmSpec_iff, not_not, ← precomp_sub_smul_id]
          rw [← precomp_sub_smul_id] at hA'l
          exact (isLeftSemiFredholm_iff_isUpperSemiFredholm_and_closedComplemented_range.mp hA'l).1
        rw [upperSemiFredholmSpec_precomp A, mem_lowerSemiFredholmSpec_iff, not_not] at h1
        exact h1
      rw [mem_leftSemiFredholmSpec_iff, not_not] at hnotA
      have hAup :=
        (isLeftSemiFredholm_iff_isUpperSemiFredholm_and_closedComplemented_range.mp hnotA).1
      have hAfred : (A - μ • ContinuousLinearMap.id ℂ X).IsFredholm :=
        (ContinuousLinearMap.isFredholm_iff_isUpperSemiFredholm_and_hasClosedFiniteCoker _).mpr
          ⟨hAup, hAcoker⟩
      rw [mem_leftSemiFredholmSpec_iff, not_not, upperTriangularBlock_sub_smul_id] at hM
      exact (mem_leftSemiFredholmSpec_iff.mp hB) ((lemma2_7_v hAfred _ C).1.mp hM)
    refine ⟨hgen, hsub, fun μ hμ ↦ ?_⟩
    obtain ⟨⟨_, hA'⟩, hnotA⟩ := hsub hμ
    rw [mem_holes_iff]
    refine ⟨?_, hnotA⟩
    rw [filledHull_eq_of_frontier_subset (isCompact_browderSpec A)
      ((leftSemiFredholmSpec_subset_leftSemiWeylSpec A).trans
        ((leftSemiWeylSpec_subset_leftSemiBrowderSpec A).trans
          (leftSemiBrowderSpec_subset_browderSpec A)))
      ((frontier_browderSpec_subset_katoSpec A).trans
        ((katoSpec_subset_thirdKatoSpec A).trans (thirdKatoSpec_subset_leftSemiFredholmSpec A)))]
    exact TauCeti.subset_filledHull
      ((leftSemiFredholmSpec_precomp_subset_rightSemiFredholmSpec A).trans
        ((rightSemiFredholmSpec_subset_rightSemiWeylSpec A).trans
          ((rightSemiWeylSpec_subset_rightSemiBrowderSpec A).trans
            (rightSemiBrowderSpec_subset_browderSpec A))) hA')

/-- Counterexample to the literal statements in **Theorem 4.4(ii)** (`main.tex:1181-1183`):
on $X = Y = \ell^2(\mathbb{N}, \mathbb{C})$ with $L = \mathrm{lpLeftShift}$,
$R = \mathrm{lpRightShift}$, $A = L$, $B = R^2$, and $C = 0$, the point
$\mu = 0$ lies in $W_{\sigma_{aw}}(A, B, 0)$ and $W_{\sigma_{lw}}(A, B, 0)$, yet lies in neither
$(\sigma_*(B) \cup \sigma_*(A^*)) \setminus \sigma_{SF+}(A)$ nor the holes of $\sigma_*(A)$
(since $0 \in \sigma_*(A)$). -/
theorem theorem4_4_ii_erratum_counterexample :
    let A : L2 →L[ℂ] L2 := InnerProductSpace.lpLeftShift ℂ ℂ
    let B : L2 →L[ℂ] L2 := (InnerProductSpace.lpRightShift ℂ ℂ) ^ 2
    let M : L2 × L2 →L[ℂ] L2 × L2 := upperTriangularBlock A B 0
    (0 : ℂ) ∈ fillingDefect (upperSemiWeylSpec A) (upperSemiWeylSpec B) (upperSemiWeylSpec M) ∧
      (0 : ℂ) ∈ fillingDefect (leftSemiWeylSpec A) (leftSemiWeylSpec B) (leftSemiWeylSpec M) ∧
      (0 : ℂ) ∉ (upperSemiWeylSpec B ∪
        upperSemiWeylSpec (precomp ℂ A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2)) \
          upperSemiFredholmSpec A ∧
      (0 : ℂ) ∉ (leftSemiWeylSpec B ∪
        leftSemiWeylSpec (precomp ℂ A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2)) \
          upperSemiFredholmSpec A ∧
      (0 : ℂ) ∉ holes (upperSemiWeylSpec A) ∧
      (0 : ℂ) ∉ holes (leftSemiWeylSpec A) := by
  intro A B M
  have hAf : A.IsFredholm := isFredholm_lpLeftShift
  have hAi : A.index = 1 := index_lpLeftShift
  obtain ⟨hBf, hBi⟩ := isFredholm_and_index_sq isFredholm_lpRightShift
  have hBi2 : B.index = -2 := by rw [hBi, index_lpRightShift]; norm_num
  have hMf : M.IsFredholm := (lemma2_4_ii A B 0).1 hAf hBf
  have hMi : M.index = -1 := by rw [index_upperTriangularBlock hAf hBf 0, hAi, hBi2]; norm_num
  have hMext : M.extendedIndex ≤ 0 := by
    rw [ContinuousLinearMap.extendedIndex_of_isFredholm hMf, hMi]; norm_num
  have hBext : B.extendedIndex ≤ 0 := by
    rw [ContinuousLinearMap.extendedIndex_of_isFredholm hBf, hBi2]; norm_num
  have hAext : ¬ (A.extendedIndex ≤ 0) := by
    rw [ContinuousLinearMap.extendedIndex_of_isFredholm hAf, hAi]; norm_num
  have hA'f : (precomp ℂ A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2).IsFredholm :=
    (ContinuousLinearMap.IsFredholm.precomp_iff A).mpr hAf
  have hA'ext : (precomp ℂ A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2).extendedIndex ≤ 0 := by
    rw [ContinuousLinearMap.extendedIndex_precomp A hAf.isUpperSemiFredholm.isClosed_range,
      ContinuousLinearMap.extendedIndex_of_isFredholm hAf, hAi]
    norm_num
  have h0A_aw : (0 : ℂ) ∈ upperSemiWeylSpec A := by
    simp only [mem_upperSemiWeylSpec_iff, zero_smul, sub_zero, isUpperSemiWeyl_iff]
    exact fun h ↦ hAext h.2
  have h0A_lw : (0 : ℂ) ∈ leftSemiWeylSpec A := by
    simp only [mem_leftSemiWeylSpec_iff, zero_smul, sub_zero, isLeftSemiWeyl_iff]
    exact fun h ↦ hAext h.2
  have h0M_aw : (0 : ℂ) ∉ upperSemiWeylSpec M := by
    simp only [mem_upperSemiWeylSpec_iff, not_not, zero_smul, sub_zero, isUpperSemiWeyl_iff]
    exact ⟨hMf.isUpperSemiFredholm, hMext⟩
  have h0M_lw : (0 : ℂ) ∉ leftSemiWeylSpec M := by
    simp only [mem_leftSemiWeylSpec_iff, not_not, zero_smul, sub_zero, isLeftSemiWeyl_iff]
    exact ⟨isLeftSemiFredholm_of_isFredholm hMf, hMext⟩
  have h0B_aw : (0 : ℂ) ∉ upperSemiWeylSpec B := by
    simp only [mem_upperSemiWeylSpec_iff, not_not, zero_smul, sub_zero, isUpperSemiWeyl_iff]
    exact ⟨hBf.isUpperSemiFredholm, hBext⟩
  have h0B_lw : (0 : ℂ) ∉ leftSemiWeylSpec B := by
    simp only [mem_leftSemiWeylSpec_iff, not_not, zero_smul, sub_zero, isLeftSemiWeyl_iff]
    exact ⟨isLeftSemiFredholm_of_isFredholm hBf, hBext⟩
  have h0A'_aw : (0 : ℂ) ∉ upperSemiWeylSpec
      (precomp ℂ A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) := by
    simp only [mem_upperSemiWeylSpec_iff, not_not, zero_smul, sub_zero, isUpperSemiWeyl_iff]
    exact ⟨hA'f.isUpperSemiFredholm, hA'ext⟩
  have h0A'_lw : (0 : ℂ) ∉ leftSemiWeylSpec
      (precomp ℂ A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) := by
    simp only [mem_leftSemiWeylSpec_iff, not_not, zero_smul, sub_zero, isLeftSemiWeyl_iff]
    exact ⟨isLeftSemiFredholm_of_isFredholm hA'f, hA'ext⟩
  exact ⟨mem_fillingDefect_iff.mpr ⟨Or.inl h0A_aw, h0M_aw⟩,
    mem_fillingDefect_iff.mpr ⟨Or.inl h0A_lw, h0M_lw⟩,
    fun h ↦ h.1.elim h0B_aw h0A'_aw, fun h ↦ h.1.elim h0B_lw h0A'_lw,
    fun h ↦ (mem_holes_iff.mp h).2 h0A_aw, fun h ↦ (mem_holes_iff.mp h).2 h0A_lw⟩

/-- Sharp repair of **Theorem 4.4(ii)** (`main.tex:1167-1171, 1181-1183`): both $\sigma_{aw}$ and
$\sigma_{lw}$ have the generalized filling-in-hole property, with the dual semi-Weyl spectra
$\sigma_{sw}(A^*)$ / $\sigma_{rw}(A^*)$ in the defect inclusion and $\eta(\sigma_*(A))$ replacing
the holes of $\sigma_*(A)$. -/
theorem theorem4_4_ii_repaired (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    (HasGeneralizedFillingInHole (upperSemiWeylSpec A) (upperSemiWeylSpec B)
        (upperSemiWeylSpec (upperTriangularBlock A B C)) ∧
      fillingDefect (upperSemiWeylSpec A) (upperSemiWeylSpec B)
          (upperSemiWeylSpec (upperTriangularBlock A B C)) ⊆
        (upperSemiWeylSpec B ∪
          lowerSemiWeylSpec (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X)) \
          upperSemiFredholmSpec A ∧
      fillingDefect (upperSemiWeylSpec A) (upperSemiWeylSpec B)
          (upperSemiWeylSpec (upperTriangularBlock A B C)) ⊆
        Complex.polynomialHull (upperSemiWeylSpec A)) ∧
    (HasGeneralizedFillingInHole (leftSemiWeylSpec A) (leftSemiWeylSpec B)
        (leftSemiWeylSpec (upperTriangularBlock A B C)) ∧
      fillingDefect (leftSemiWeylSpec A) (leftSemiWeylSpec B)
          (leftSemiWeylSpec (upperTriangularBlock A B C)) ⊆
        (leftSemiWeylSpec B ∪
          rightSemiWeylSpec (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X)) \
          upperSemiFredholmSpec A ∧
      fillingDefect (leftSemiWeylSpec A) (leftSemiWeylSpec B)
          (leftSemiWeylSpec (upperTriangularBlock A B C)) ⊆
        Complex.polynomialHull (leftSemiWeylSpec A)) := by
  set M := upperTriangularBlock A B C
  set A' : StrongDual ℂ X →L[ℂ] StrongDual ℂ X := precomp ℂ A
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact hasGeneralizedFillingInHole_of_frontier_subset
      (upperSemiWeylSpec_upperTriangularBlock_subset A B C)
      ((upperSemiWeylSpec_subset_upperSemiBrowderSpec A).trans
        (upperSemiBrowderSpec_subset_browderSpec A))
      ((upperSemiWeylSpec_subset_upperSemiBrowderSpec B).trans
        (upperSemiBrowderSpec_subset_browderSpec B))
      ((upperSemiWeylSpec_subset_upperSemiBrowderSpec M).trans
        (upperSemiBrowderSpec_subset_browderSpec M))
      (isCompact_browderSpec M)
      ((frontier_browderSpec_subset_katoSpec M).trans
        ((katoSpec_subset_upperSemiFredholmSpec M).trans
          (upperSemiFredholmSpec_subset_upperSemiWeylSpec M)))
      (hasFillingInHole_browderSpec A B C)
  · intro μ hμ
    obtain ⟨hU, hM⟩ := mem_fillingDefect_iff.mp hμ
    rw [mem_upperSemiWeylSpec_iff, not_not, upperTriangularBlock_sub_smul_id,
      isUpperSemiWeyl_iff] at hM
    have hAup : (A - μ • ContinuousLinearMap.id ℂ X).IsUpperSemiFredholm :=
      isUpperSemiFredholm_left_of_upperTriangularBlock hM.1
    refine ⟨?_, fun hAsf ↦ (mem_upperSemiFredholmSpec_iff.mp hAsf) hAup⟩
    rw [lowerSemiWeylSpec_precomp A, union_comm]
    exact hU
  · intro μ hμ
    obtain ⟨hU, hM⟩ := mem_fillingDefect_iff.mp hμ
    by_contra hnot
    rw [(proposition4_2_ii A).2.2.2.2.1] at hnot
    have hAbrow : (A - μ • ContinuousLinearMap.id ℂ X).IsBrowder := by
      have : μ ∉ browderSpec A := fun h ↦ hnot (Complex.subset_polynomialHull _ h)
      rwa [mem_browderSpec_iff, not_not] at this
    have hAweyl : (A - μ • ContinuousLinearMap.id ℂ X).IsWeyl := hAbrow.isWeyl
    rw [mem_upperSemiWeylSpec_iff, not_not, upperTriangularBlock_sub_smul_id] at hM
    have hBaw : IsUpperSemiWeyl (B - μ • ContinuousLinearMap.id ℂ Y) :=
      (lemma2_7_vii hAweyl _ C).2.2.1.mp hM
    have hAaw : IsUpperSemiWeyl (A - μ • ContinuousLinearMap.id ℂ X) :=
      isUpperSemiWeyl_iff.mpr
        ⟨hAweyl.isFredholm.isUpperSemiFredholm, (extendedIndex_eq_zero_of_isWeyl hAweyl).le⟩
    exact hU.elim (fun h ↦ (mem_upperSemiWeylSpec_iff.mp h) hAaw)
      (fun h ↦ (mem_upperSemiWeylSpec_iff.mp h) hBaw)
  · exact hasGeneralizedFillingInHole_of_frontier_subset
      (leftSemiWeylSpec_upperTriangularBlock_subset A B C)
      ((leftSemiWeylSpec_subset_leftSemiBrowderSpec A).trans
        (leftSemiBrowderSpec_subset_browderSpec A))
      ((leftSemiWeylSpec_subset_leftSemiBrowderSpec B).trans
        (leftSemiBrowderSpec_subset_browderSpec B))
      ((leftSemiWeylSpec_subset_leftSemiBrowderSpec M).trans
        (leftSemiBrowderSpec_subset_browderSpec M))
      (isCompact_browderSpec M)
      ((frontier_browderSpec_subset_katoSpec M).trans
        ((katoSpec_subset_thirdKatoSpec M).trans
          ((thirdKatoSpec_subset_leftSemiFredholmSpec M).trans
            (leftSemiFredholmSpec_subset_leftSemiWeylSpec M))))
      (hasFillingInHole_browderSpec A B C)
  · intro μ hμ
    obtain ⟨hU, hM⟩ := mem_fillingDefect_iff.mp hμ
    rw [mem_leftSemiWeylSpec_iff, not_not, upperTriangularBlock_sub_smul_id,
      isLeftSemiWeyl_iff] at hM
    have hAlsf : IsLeftSemiFredholm (A - μ • ContinuousLinearMap.id ℂ X) :=
      isLeftSemiFredholm_left_of_upperTriangularBlock hM.1
    have hAup : (A - μ • ContinuousLinearMap.id ℂ X).IsUpperSemiFredholm :=
      (isLeftSemiFredholm_iff_isUpperSemiFredholm_and_closedComplemented_range.mp hAlsf).1
    refine ⟨?_, fun hAsf ↦ (mem_upperSemiFredholmSpec_iff.mp hAsf) hAup⟩
    by_contra hnot
    rw [mem_union, not_or] at hnot
    have hArw : IsRightSemiWeyl
        (precomp ℂ (A - μ • ContinuousLinearMap.id ℂ X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) := by
      have h := hnot.2
      rwa [mem_rightSemiWeylSpec_iff, not_not, ← precomp_sub_smul_id] at h
    have hAext : (A - μ • ContinuousLinearMap.id ℂ X).extendedIndex ≤ 0 := by
      have hge := (isRightSemiWeyl_iff.mp hArw).2
      rw [ContinuousLinearMap.extendedIndex_precomp _ hAup.isClosed_range] at hge
      induction hx : (A - μ • ContinuousLinearMap.id ℂ X).extendedIndex using EReal.rec <;>
        simp_all
    exact hU.elim (fun hAlw ↦
      (mem_leftSemiWeylSpec_iff.mp hAlw) (isLeftSemiWeyl_iff.mpr ⟨hAlsf, hAext⟩)) hnot.1
  · intro μ hμ
    obtain ⟨hU, hM⟩ := mem_fillingDefect_iff.mp hμ
    by_contra hnot
    rw [(proposition4_2_ii A).2.2.2.2.2.1] at hnot
    have hAbrow : (A - μ • ContinuousLinearMap.id ℂ X).IsBrowder := by
      have : μ ∉ browderSpec A := fun h ↦ hnot (Complex.subset_polynomialHull _ h)
      rwa [mem_browderSpec_iff, not_not] at this
    have hAweyl : (A - μ • ContinuousLinearMap.id ℂ X).IsWeyl := hAbrow.isWeyl
    rw [mem_leftSemiWeylSpec_iff, not_not, upperTriangularBlock_sub_smul_id] at hM
    have hBlw : IsLeftSemiWeyl (B - μ • ContinuousLinearMap.id ℂ Y) :=
      (lemma2_7_vii hAweyl _ C).1.mp hM
    have hAlw : IsLeftSemiWeyl (A - μ • ContinuousLinearMap.id ℂ X) :=
      isLeftSemiWeyl_iff.mpr
        ⟨isLeftSemiFredholm_of_isFredholm hAweyl.isFredholm,
          (extendedIndex_eq_zero_of_isWeyl hAweyl).le⟩
    exact hU.elim (fun h ↦ (mem_leftSemiWeylSpec_iff.mp h) hAlw)
      (fun h ↦ (mem_leftSemiWeylSpec_iff.mp h) hBlw)

end Theorem4_4

/-! ### 6. Theorem 4.5 (`main.tex:1187-1198`) -/

section Theorem4_5

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

/-- **Theorem 4.5** (`main.tex:1187-1198`): all six spectra $\sigma_{lD}$, $\sigma_{rD}$,
$\sigma_{lr}$, $\sigma_{K_3}$, $\sigma_K$, and $\sigma_{SF_0}$ have the polynomially convex
filling-in-hole property $\eta(\sigma_*(A) \cup \sigma_*(B)) = \eta(\sigma_*(M_C))$. -/
theorem theorem4_5 (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    HasConvexFillingInHole (leftDrazinSpec A) (leftDrazinSpec B)
        (leftDrazinSpec (upperTriangularBlock A B C)) ∧
      HasConvexFillingInHole (rightDrazinSpec A) (rightDrazinSpec B)
        (rightDrazinSpec (upperTriangularBlock A B C)) ∧
      HasConvexFillingInHole (lrSpec A) (lrSpec B)
        (lrSpec (upperTriangularBlock A B C)) ∧
      HasConvexFillingInHole (thirdKatoSpec A) (thirdKatoSpec B)
        (thirdKatoSpec (upperTriangularBlock A B C)) ∧
      HasConvexFillingInHole (katoSpec A) (katoSpec B)
        (katoSpec (upperTriangularBlock A B C)) ∧
      HasConvexFillingInHole (sf0Spec A) (sf0Spec B)
        (sf0Spec (upperTriangularBlock A B C)) := by
  set M := upperTriangularBlock A B C
  have hspec : Complex.polynomialHull (spec A ∪ spec B) = Complex.polynomialHull (spec M) :=
    hasConvexFillingInHole_iff.mp
      (hasConvexFillingInHole_of_hasGeneralizedFillingInHole (isCompact_spec M)
        (hasGeneralizedFillingInHole_of_hasFillingInHole (hasFillingInHole_spec A B C)))
  have hbrow : Complex.polynomialHull (browderSpec A ∪ browderSpec B) =
      Complex.polynomialHull (browderSpec M) :=
    hasConvexFillingInHole_iff.mp
      (hasConvexFillingInHole_of_hasGeneralizedFillingInHole (isCompact_browderSpec M)
        (hasGeneralizedFillingInHole_of_hasFillingInHole (hasFillingInHole_browderSpec A B C)))
  have hdraz : Complex.polynomialHull (drazinSpec A ∪ drazinSpec B) =
      Complex.polynomialHull (drazinSpec M) :=
    hasConvexFillingInHole_iff.mp
      (hasConvexFillingInHole_of_hasGeneralizedFillingInHole (isCompact_drazinSpec M)
        (hasGeneralizedFillingInHole_of_hasFillingInHole (hasFillingInHole_drazinSpec A B C)))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hasConvexFillingInHole_iff,
      polynomialHull_union_congr (proposition4_2_iii A).2.2.symm (proposition4_2_iii B).2.2.symm,
      hdraz, (proposition4_2_iii M).2.2]
  · rw [hasConvexFillingInHole_iff,
      polynomialHull_union_congr (proposition4_2_iii A).2.1.symm (proposition4_2_iii B).2.1.symm,
      hdraz, (proposition4_2_iii M).2.1]
  · rw [hasConvexFillingInHole_iff,
      polynomialHull_union_congr (proposition4_2_i A).1 (proposition4_2_i B).1,
      hspec, ← (proposition4_2_i M).1]
  · rw [hasConvexFillingInHole_iff,
      polynomialHull_union_congr
        (proposition4_2_ii A).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        (proposition4_2_ii B).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      hbrow, ← (proposition4_2_ii M).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  · rw [hasConvexFillingInHole_iff,
      polynomialHull_union_congr
        (proposition4_2_ii A).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (proposition4_2_ii B).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hbrow, ← (proposition4_2_ii M).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  · rw [hasConvexFillingInHole_iff,
      polynomialHull_union_congr (proposition4_2_i A).2.1 (proposition4_2_i B).2.1,
      hspec, ← (proposition4_2_i M).2.1]

end Theorem4_5

end

end Papers.arxiv_0906_5055
