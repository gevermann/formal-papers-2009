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

public import PaperLib.Analysis.GeneralizedFrame.Shift
public import Papers.arxiv_0906_5055.Defs
public import Papers.arxiv_0906_5055.ExamplesHelpers
public import Papers.arxiv_0906_5055.PolynomialHullAndHoles

import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Papers.arxiv_0906_5055.DrazinAscentDescent
import Papers.arxiv_0906_5055.SVEPAndPoles
import Papers.arxiv_0906_5055.SemiFredholmBlocks

/-!
# Counterexamples and Sharpness Results (Section 5, Examples 5.4–5.5 & Erratum 6)

Concrete Hilbert-space counterexamples on $\ell^2(\mathbb{N}, \mathbb{C})$ demonstrating the
failure of equations (4)–(5) for the semi-Weyl spectra $\sigma_{aw}, \sigma_{lw}, \sigma_{sw},
\sigma_{rw}$ and for the Kato/one-sided-invertibility spectra $\sigma_K, \sigma_{K_3},
\sigma_{SF0}, \sigma_{lr}$ (as well as the generalized filling-in-hole property), together with
the counterexample and sharp repair for Example 5.4(i), formalized under standard Lean axioms.

## Source correspondence (`main.tex` §5)

* Example 5.4 (`main.tex:1330-1358`): counterexample showing the literal definition of $S$ in
  `main.tex:1333` fails Part (i) (`example5_4_i_erratum_counterexample`), repaired Part (i) with
  the unilateral backward shift (`example5_4_i_repaired`), and Part (ii) for both the literal $S$
  and the backward shift (`example5_4_ii`, `example5_4_ii_leftShift`).
* Example 5.5 (`main.tex:1369-1381`): failure of equations (4)–(5) and the generalized
  filling-in-hole property for $\sigma_K, \sigma_{K_3}, \sigma_{SF0}, \sigma_{lr}$
  (`example5_5`).
-/

namespace Papers.arxiv_0906_5055

open ContinuousLinearMap Set Submodule Module.End Filter
open scoped Topology ENNReal InnerProductSpace InnerProduct ComplexOrder

public noncomputable section

/-! ### 1. Example 5.4 (`main.tex:1330-1358`) and Erratum 6 -/

private theorem lpRightShift_isFredholm_and_index (μ : ℂ) (hμ : ‖μ‖ < 1) :
    (InnerProductSpace.lpRightShift ℂ ℂ - μ • ContinuousLinearMap.id ℂ L2).IsFredholm ∧
      (InnerProductSpace.lpRightShift ℂ ℂ - μ • ContinuousLinearMap.id ℂ L2).index = -1 := by
  have hw := ContinuousLinearMap.lpRightShift_svep_witness
  have hstep := extendedIndex_sub_eq_of_isometry
    (InnerProductSpace.norm_lpRightShift_apply (𝕜 := ℂ) (E := ℂ)) hμ
  rw [hw.2.2.2.1] at hstep
  have hcoker :
      (InnerProductSpace.lpRightShift ℂ ℂ - μ • ContinuousLinearMap.id ℂ L2).range.CoFG := by
    by_contra hnc
    have hbot := (ContinuousLinearMap.extendedIndex_eq_bot_iff _).mpr ⟨hstep.1.finite_ker, hnc⟩
    rw [hbot] at hstep
    exact EReal.coe_ne_bot (-1 : ℝ) (by simpa using hstep.2.symm)
  have hfred :
      (InnerProductSpace.lpRightShift ℂ ℂ - μ • ContinuousLinearMap.id ℂ L2).IsFredholm :=
    (ContinuousLinearMap.isFredholm_iff_isUpperSemiFredholm_and_hasClosedFiniteCoker _).mpr
      ⟨hstep.1, .of_cofg_range _ hcoker⟩
  have hind :
      (InnerProductSpace.lpRightShift ℂ ℂ - μ • ContinuousLinearMap.id ℂ L2).index = -1 := by
    have hcoe := hstep.2
    rw [ContinuousLinearMap.extendedIndex_of_isFredholm hfred] at hcoe
    have hreal : ((InnerProductSpace.lpRightShift ℂ ℂ -
        μ • ContinuousLinearMap.id ℂ L2).index : ℝ) = ((-1 : ℤ) : ℝ) :=
      EReal.coe_injective (by simpa using hcoe)
    exact Int.cast_injective hreal
  exact ⟨hfred, hind⟩

private theorem lpRightShift_sq_isFredholm_and_index (μ : ℂ) (hμ : ‖μ‖ < 1) :
    ((InnerProductSpace.lpRightShift ℂ ℂ) ^ 2 - μ • ContinuousLinearMap.id ℂ L2).IsFredholm ∧
      ((InnerProductSpace.lpRightShift ℂ ℂ) ^ 2 - μ • ContinuousLinearMap.id ℂ L2).index = -2 := by
  have hw := ContinuousLinearMap.lpRightShift_svep_witness
  have hV2_iso : ∀ x : L2, ‖((InnerProductSpace.lpRightShift ℂ ℂ) ^ 2) x‖ = ‖x‖ :=
    InnerProductSpace.norm_lpRightShift_pow_apply 2
  have hV2_fred : ((InnerProductSpace.lpRightShift ℂ ℂ) ^ 2).IsFredholm := by
    rw [pow_two, ContinuousLinearMap.mul_def]; exact hw.2.2.1.comp hw.2.2.1
  have hV2_idx : ((InnerProductSpace.lpRightShift ℂ ℂ) ^ 2).index = -2 := by
    have hind1 : (InnerProductSpace.lpRightShift ℂ ℂ).index = -1 := by
      have h := hw.2.2.2.1
      rw [ContinuousLinearMap.extendedIndex_of_isFredholm hw.2.2.1] at h
      have hreal : ((InnerProductSpace.lpRightShift ℂ ℂ).index : ℝ) = ((-1 : ℤ) : ℝ) :=
        EReal.coe_injective (by simpa using h)
      exact Int.cast_injective hreal
    have hcomp : ((InnerProductSpace.lpRightShift ℂ ℂ).comp
        (InnerProductSpace.lpRightShift ℂ ℂ)).index =
        (InnerProductSpace.lpRightShift ℂ ℂ).index +
          (InnerProductSpace.lpRightShift ℂ ℂ).index := by
      simpa only [ContinuousLinearMap.index_def, ContinuousLinearMap.toLinearMap_comp] using
        hw.2.2.1.index_comp hw.2.2.1
    rw [pow_two, ContinuousLinearMap.mul_def, hcomp, hind1]
    norm_num
  have hstep := extendedIndex_sub_eq_of_isometry hV2_iso hμ
  rw [ContinuousLinearMap.extendedIndex_of_isFredholm hV2_fred, hV2_idx] at hstep
  have hcoker : ((InnerProductSpace.lpRightShift ℂ ℂ) ^ 2 -
      μ • ContinuousLinearMap.id ℂ L2).range.CoFG := by
    by_contra hnc
    have hbot := (ContinuousLinearMap.extendedIndex_eq_bot_iff _).mpr ⟨hstep.1.finite_ker, hnc⟩
    rw [hbot] at hstep
    exact EReal.coe_ne_bot (-2 : ℝ) (by simpa using hstep.2.symm)
  have hfred : ((InnerProductSpace.lpRightShift ℂ ℂ) ^ 2 -
      μ • ContinuousLinearMap.id ℂ L2).IsFredholm :=
    (ContinuousLinearMap.isFredholm_iff_isUpperSemiFredholm_and_hasClosedFiniteCoker _).mpr
      ⟨hstep.1, .of_cofg_range _ hcoker⟩
  have hind : ((InnerProductSpace.lpRightShift ℂ ℂ) ^ 2 -
      μ • ContinuousLinearMap.id ℂ L2).index = -2 := by
    have hcoe := hstep.2
    rw [ContinuousLinearMap.extendedIndex_of_isFredholm hfred] at hcoe
    have hreal : (((InnerProductSpace.lpRightShift ℂ ℂ) ^ 2 -
        μ • ContinuousLinearMap.id ℂ L2).index : ℝ) = ((-2 : ℤ) : ℝ) :=
      EReal.coe_injective (by simpa using hcoe)
    exact Int.cast_injective hreal
  exact ⟨hfred, hind⟩

private theorem lpLeftShift_isFredholm_and_index (μ : ℂ) (hμ : ‖μ‖ < 1) :
    (InnerProductSpace.lpLeftShift ℂ ℂ - μ • ContinuousLinearMap.id ℂ L2).IsFredholm ∧
      (InnerProductSpace.lpLeftShift ℂ ℂ - μ • ContinuousLinearMap.id ℂ L2).index = 1 := by
  have hstar : ‖star μ‖ < 1 := by simpa using hμ
  obtain ⟨hf, hi⟩ := lpRightShift_isFredholm_and_index (star μ) hstar
  have heq : (InnerProductSpace.lpRightShift ℂ ℂ - star μ • ContinuousLinearMap.id ℂ L2)† =
      InnerProductSpace.lpLeftShift ℂ ℂ - μ • ContinuousLinearMap.id ℂ L2 := by
    rw [adjoint_sub_smul_id, InnerProductSpace.adjoint_lpRightShift, star_star]
  have hfred : (InnerProductSpace.lpLeftShift ℂ ℂ - μ • ContinuousLinearMap.id ℂ L2).IsFredholm :=
    by
      rw [← heq]
      exact (ContinuousLinearMap.isFredholm_iff_isUpperSemiFredholm_and_isLowerSemiFredholm _).mpr
        ⟨(ContinuousLinearMap.isUpperSemiFredholm_adjoint_iff _).mpr hf.isLowerSemiFredholm,
         (ContinuousLinearMap.isLowerSemiFredholm_adjoint_iff _).mpr hf.isUpperSemiFredholm⟩
  have hind : (InnerProductSpace.lpLeftShift ℂ ℂ - μ • ContinuousLinearMap.id ℂ L2).index = 1 := by
    have he := ContinuousLinearMap.extendedIndex_adjoint _ hf.isUpperSemiFredholm.isClosed_range
    rw [heq, ContinuousLinearMap.extendedIndex_of_isFredholm hfred,
      ContinuousLinearMap.extendedIndex_of_isFredholm hf, hi] at he
    have hreal : ((InnerProductSpace.lpLeftShift ℂ ℂ -
        μ • ContinuousLinearMap.id ℂ L2).index : ℝ) = 1 := by
      have : (((InnerProductSpace.lpLeftShift ℂ ℂ -
          μ • ContinuousLinearMap.id ℂ L2).index : ℝ) : EReal) = ((1 : ℝ) : EReal) := by
        simpa using he
      exact_mod_cast this
    exact_mod_cast hreal
  exact ⟨hfred, hind⟩

private theorem lpLeftShift_sq_isFredholm_and_index (μ : ℂ) (hμ : ‖μ‖ < 1) :
    ((InnerProductSpace.lpLeftShift ℂ ℂ) ^ 2 - μ • ContinuousLinearMap.id ℂ L2).IsFredholm ∧
      ((InnerProductSpace.lpLeftShift ℂ ℂ) ^ 2 - μ • ContinuousLinearMap.id ℂ L2).index = 2 := by
  have hstar : ‖star μ‖ < 1 := by simpa using hμ
  obtain ⟨hf, hi⟩ := lpRightShift_sq_isFredholm_and_index (star μ) hstar
  have hadj2 : ((InnerProductSpace.lpRightShift ℂ ℂ) ^ 2)† =
      (InnerProductSpace.lpLeftShift ℂ ℂ) ^ 2 := by
    rw [pow_two, pow_two, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.adjoint_comp, InnerProductSpace.adjoint_lpRightShift]
  have heq : ((InnerProductSpace.lpRightShift ℂ ℂ) ^ 2 - star μ • ContinuousLinearMap.id ℂ L2)† =
      (InnerProductSpace.lpLeftShift ℂ ℂ) ^ 2 - μ • ContinuousLinearMap.id ℂ L2 := by
    rw [adjoint_sub_smul_id, hadj2, star_star]
  have hfred : ((InnerProductSpace.lpLeftShift ℂ ℂ) ^ 2 -
      μ • ContinuousLinearMap.id ℂ L2).IsFredholm := by
    rw [← heq]
    exact (ContinuousLinearMap.isFredholm_iff_isUpperSemiFredholm_and_isLowerSemiFredholm _).mpr
      ⟨(ContinuousLinearMap.isUpperSemiFredholm_adjoint_iff _).mpr hf.isLowerSemiFredholm,
       (ContinuousLinearMap.isLowerSemiFredholm_adjoint_iff _).mpr hf.isUpperSemiFredholm⟩
  have hind : ((InnerProductSpace.lpLeftShift ℂ ℂ) ^ 2 -
      μ • ContinuousLinearMap.id ℂ L2).index = 2 := by
    have he := ContinuousLinearMap.extendedIndex_adjoint _ hf.isUpperSemiFredholm.isClosed_range
    rw [heq, ContinuousLinearMap.extendedIndex_of_isFredholm hfred,
      ContinuousLinearMap.extendedIndex_of_isFredholm hf, hi] at he
    have hreal : (((InnerProductSpace.lpLeftShift ℂ ℂ) ^ 2 -
        μ • ContinuousLinearMap.id ℂ L2).index : ℝ) = 2 := by
      have : ((((InnerProductSpace.lpLeftShift ℂ ℂ) ^ 2 -
          μ • ContinuousLinearMap.id ℂ L2).index : ℝ) : EReal) = ((2 : ℝ) : EReal) := by
        simpa using he
      exact_mod_cast this
    exact_mod_cast hreal
  exact ⟨hfred, hind⟩

/-- Erratum counterexample for Example 5.4(i) (`main.tex:1333-1344`): with the literal definition
$S\{x_1, x_2, x_3, \dots\} = \{x_2, x_4, x_6, \dots\}$ (`evenExtractShift`), $A = S$, $B = T^2$,
$C = 0$, the kernel of $M_0$ is infinite-dimensional, so $0 \in \sigma_{aw}(M_0)$ and
$0 \in \sigma_{lw}(M_0)$, refuting
$\sigma_{aw}(M_0) = \sigma_{lw}(M_0) = \{\lambda : |\lambda| = 1\}$. -/
theorem example5_4_i_erratum_counterexample :
    let M := upperTriangularBlock evenExtractShift ((InnerProductSpace.lpRightShift ℂ ℂ) ^ 2) 0
    (0 : ℂ) ∈ upperSemiWeylSpec M ∧ (0 : ℂ) ∈ leftSemiWeylSpec M ∧
      upperSemiWeylSpec M ≠ Metric.sphere (0 : ℂ) 1 ∧
      leftSemiWeylSpec M ≠ Metric.sphere (0 : ℂ) 1 := by
  dsimp only
  let M := upperTriangularBlock evenExtractShift ((InnerProductSpace.lpRightShift ℂ ℂ) ^ 2) 0
  have hnot_usf_S : ¬ evenExtractShift.IsUpperSemiFredholm := by
    rw [evenExtractShift_def, ContinuousLinearMap.isUpperSemiFredholm_adjoint_iff,
      ContinuousLinearMap.isLowerSemiFredholm_iff_cofg_range]
    exact not_cofg_oddSlotIsometry
  have hnot_usf_M : ¬ M.IsUpperSemiFredholm := by
    change ¬ (upperTriangularBlock evenExtractShift
      ((InnerProductSpace.lpRightShift ℂ ℂ) ^ 2) 0).IsUpperSemiFredholm
    rw [upperTriangularBlock_zero_corner, isUpperSemiFredholm_prodMap_iff]
    exact fun h ↦ hnot_usf_S h.1
  have h0_usf : (0 : ℂ) ∈ upperSemiFredholmSpec M := by
    rw [mem_upperSemiFredholmSpec_iff, zero_smul, sub_zero]; exact hnot_usf_M
  have h0_aw : (0 : ℂ) ∈ upperSemiWeylSpec M :=
    upperSemiFredholmSpec_subset_upperSemiWeylSpec M h0_usf
  have h0_lw : (0 : ℂ) ∈ leftSemiWeylSpec M :=
    leftSemiFredholmSpec_subset_leftSemiWeylSpec M
      (upperSemiFredholmSpec_subset_leftSemiFredholmSpec M h0_usf)
  have h0ns : (0 : ℂ) ∉ Metric.sphere (0 : ℂ) 1 := by simp
  exact ⟨h0_aw, h0_lw, fun h ↦ h0ns (h ▸ h0_aw), fun h ↦ h0ns (h ▸ h0_lw)⟩

private lemma spec_subset_closedBall_of_norm_le_one {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℂ Z] [CompleteSpace Z] {T : Z →L[ℂ] Z} (h : ‖T‖ ≤ 1) :
    spec T ⊆ Metric.closedBall (0 : ℂ) 1 := fun μ hμ ↦ by
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  exact (mem_spec_iff.mp hμ) (isUnit_sub_of_norm_le_one h (not_le.mp hgt))

private lemma union_eq_closedBall_of_left {SA SB : Set ℂ}
    (h1 : Metric.ball (0 : ℂ) 1 ⊆ SA) (h2 : Metric.sphere (0 : ℂ) 1 ⊆ SA)
    (h3 : SA ⊆ Metric.closedBall (0 : ℂ) 1) (h4 : SB ⊆ Metric.closedBall (0 : ℂ) 1) :
    SA ∪ SB = Metric.closedBall (0 : ℂ) 1 := by
  have hSA : SA = Metric.closedBall (0 : ℂ) 1 := by
    refine Set.Subset.antisymm h3 fun z hz ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rcases lt_or_eq_of_le hz with hlt | heq
    · exact h1 (by simpa [Metric.mem_ball] using hlt)
    · exact h2 (by simpa [Metric.mem_sphere] using heq)
  exact Set.Subset.antisymm (Set.union_subset h3 h4) (hSA ▸ Set.subset_union_left)

private lemma closedBall_sphere_svep_eqs {A B : L2 →L[ℂ] L2} {SA SB SM : Set ℂ}
    (hSAs : svepSet (precomp ℂ A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) = ∅)
    (hSB : svepSet B = ∅)
    (hU : SA ∪ SB = Metric.closedBall (0 : ℂ) 1)
    (hSM : SM = Metric.sphere (0 : ℂ) 1) :
    SA ∪ SB ∪ svepSet (precomp ℂ A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) ∪ svepSet B =
      Metric.closedBall (0 : ℂ) 1 ∧
    SM ∪ svepSet (precomp ℂ A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) ∪ svepSet B =
      Metric.sphere (0 : ℂ) 1 ∧
    SA ∪ SB =
      SA ∪ SB ∪ svepSet (precomp ℂ A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) ∪ svepSet B ∧
    SM ∪ svepSet (precomp ℂ A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) ∪ svepSet B = SM ∧
    SA ∪ SB ∪ svepSet (precomp ℂ A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) ∪ svepSet B ≠
      SM ∪ svepSet (precomp ℂ A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) ∪ svepSet B := by
  rw [hSAs, hSB, Set.union_empty, Set.union_empty, Set.union_empty, Set.union_empty, hU, hSM]
  refine ⟨rfl, rfl, rfl, rfl, fun heq ↦ ?_⟩
  have h0 : (0 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := heq ▸ by simp [Metric.mem_closedBall]
  simp at h0

/-- Repaired Example 5.4(i) (`main.tex:1336-1344`): with the unilateral backward shift
$A = S_{\mathrm{shift}}$ (`lpLeftShift`), $B = T^2$, $C = 0$, both $A^*$ and $B$ have SVEP and
for $\sigma_* \in \{\sigma_{aw}, \sigma_{lw}\}$ we have
$\sigma_*(A) \cup \sigma_*(B) = \overline{\mathbb{D}}$ while
$\sigma_*(M_0) = \partial\mathbb{D}$. -/
theorem example5_4_i_repaired :
    let A : L2 →L[ℂ] L2 := InnerProductSpace.lpLeftShift ℂ ℂ
    let B : L2 →L[ℂ] L2 := (InnerProductSpace.lpRightShift ℂ ℂ) ^ 2
    let M := upperTriangularBlock A B 0
    svepSet (precomp ℂ A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) = ∅ ∧ svepSet B = ∅ ∧
      ∀ σ ∈ ([upperSemiWeylSpec, leftSemiWeylSpec] :
          List (∀ {Z : Type}, [NormedAddCommGroup Z] → [NormedSpace ℂ Z] → (Z →L[ℂ] Z) → Set ℂ)),
        σ A ∪ σ B ∪ svepSet (precomp ℂ A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) ∪ svepSet B =
          Metric.closedBall (0 : ℂ) 1 ∧
        σ M ∪ svepSet (precomp ℂ A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) ∪ svepSet B =
          Metric.sphere (0 : ℂ) 1 ∧
        σ A ∪ σ B =
          σ A ∪ σ B ∪ svepSet (precomp ℂ A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) ∪ svepSet B ∧
        σ M ∪ svepSet (precomp ℂ A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) ∪ svepSet B = σ M ∧
        σ A ∪ σ B ∪ svepSet (precomp ℂ A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) ∪ svepSet B ≠
          σ M ∪ svepSet (precomp ℂ A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) ∪ svepSet B := by
  dsimp only
  let A : L2 →L[ℂ] L2 := InnerProductSpace.lpLeftShift ℂ ℂ
  let B : L2 →L[ℂ] L2 := (InnerProductSpace.lpRightShift ℂ ℂ) ^ 2
  let M := upperTriangularBlock A B 0
  have hSAs : svepSet (precomp ℂ A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) = ∅ := by
    have hA : A = (InnerProductSpace.lpRightShift ℂ ℂ)† :=
      InnerProductSpace.adjoint_lpRightShift.symm
    rw [hA]
    exact svepSet_precomp_adjoint_eq_empty_of_isometry
      (InnerProductSpace.norm_lpRightShift_apply (𝕜 := ℂ) (E := ℂ))
  have hSB : svepSet B = ∅ :=
    svepSet_eq_empty_of_isometry (InnerProductSpace.norm_lpRightShift_pow_apply 2)
  have hspecA : spec A ⊆ Metric.closedBall (0 : ℂ) 1 :=
    spec_subset_closedBall_of_norm_le_one InnerProductSpace.opNorm_lpLeftShift_le
  have hspecB : spec B ⊆ Metric.closedBall (0 : ℂ) 1 :=
    spec_subset_closedBall_of_norm_le_one
      (norm_le_one_of_isometry (InnerProductSpace.norm_lpRightShift_pow_apply 2))
  have hspecM : spec M ⊆ Metric.closedBall (0 : ℂ) 1 :=
    (spec_upperTriangularBlock_subset A B 0).trans (Set.union_subset hspecA hspecB)
  have hball_M_weyl : Metric.ball (0 : ℂ) 1 ⊆ weylSpec M := by
    intro μ hμ
    rw [mem_weylSpec_iff]
    intro hweyl
    obtain ⟨hfA, hiA⟩ := lpLeftShift_isFredholm_and_index μ (by simpa [Metric.mem_ball] using hμ)
    obtain ⟨hfB, hiB⟩ :=
      lpRightShift_sq_isFredholm_and_index μ (by simpa [Metric.mem_ball] using hμ)
    have hidx : (M - μ • ContinuousLinearMap.id ℂ (L2 × L2)).index = -1 := by
      rw [upperTriangularBlock_sub_smul_id, index_upperTriangularBlock hfA hfB 0, hiA, hiB]
      norm_num
    have h0 := hweyl.index_eq_zero
    omega
  have hsphere_M : Metric.sphere (0 : ℂ) 1 ⊆ katoSpec M :=
    sphere_subset_katoSpec_of_weylSpec hball_M_weyl hspecM
  have hball_A_weyl : Metric.ball (0 : ℂ) 1 ⊆ weylSpec A := by
    intro μ hμ
    rw [mem_weylSpec_iff]
    intro hweyl
    obtain ⟨_, hiA⟩ := lpLeftShift_isFredholm_and_index μ (by simpa [Metric.mem_ball] using hμ)
    have h0 : (InnerProductSpace.lpLeftShift ℂ ℂ - μ • ContinuousLinearMap.id ℂ L2).index = 0 :=
      hweyl.index_eq_zero
    omega
  have hsphere_A : Metric.sphere (0 : ℂ) 1 ⊆ katoSpec A :=
    sphere_subset_katoSpec_of_weylSpec hball_A_weyl hspecA
  have hball_A_aw : Metric.ball (0 : ℂ) 1 ⊆ upperSemiWeylSpec A := by
    intro μ hμ
    rw [mem_upperSemiWeylSpec_iff]
    intro haw
    obtain ⟨hfA, hiA⟩ := lpLeftShift_isFredholm_and_index μ (by simpa [Metric.mem_ball] using hμ)
    have hle := (isUpperSemiWeyl_iff.mp haw).2
    rw [ContinuousLinearMap.extendedIndex_of_isFredholm hfA, hiA] at hle
    have : (1 : ℝ) ≤ 0 := by exact_mod_cast hle
    linarith
  have hM_lw_sub : leftSemiWeylSpec M ⊆ Metric.sphere (0 : ℂ) 1 := by
    intro μ hμ
    rw [Metric.mem_sphere, dist_zero_right]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨hfA, hiA⟩ := lpLeftShift_isFredholm_and_index μ hlt
      obtain ⟨hfB, hiB⟩ := lpRightShift_sq_isFredholm_and_index μ hlt
      have hfM : (M - μ • ContinuousLinearMap.id ℂ (L2 × L2)).IsFredholm := by
        rw [upperTriangularBlock_sub_smul_id, upperTriangularBlock_zero_corner]
        exact (isFredholm_prodMap_iff' _ _).mpr ⟨hfA, hfB⟩
      have hiM : (M - μ • ContinuousLinearMap.id ℂ (L2 × L2)).index = -1 := by
        rw [upperTriangularBlock_sub_smul_id, index_upperTriangularBlock hfA hfB 0, hiA, hiB]
        norm_num
      apply mem_leftSemiWeylSpec_iff.mp hμ
      rw [isLeftSemiWeyl_iff, isLeftSemiFredholm_iff]
      refine ⟨⟨hfM.closedComplemented_range, hfM.isUpperSemiFredholm.finite_ker⟩, ?_⟩
      rw [ContinuousLinearMap.extendedIndex_of_isFredholm hfM, hiM]
      exact_mod_cast (by norm_num : (-1 : ℝ) ≤ 0)
    · have hnot : μ ∉ spec M := fun hm ↦ by
        have hle := hspecM hm
        rw [Metric.mem_closedBall, dist_zero_right] at hle
        linarith
      rw [mem_spec_iff, not_not] at hnot
      exact (mem_browderSpec_iff.mp (leftSemiBrowderSpec_subset_browderSpec M
        (leftSemiWeylSpec_subset_leftSemiBrowderSpec M hμ))) hnot.isBrowder
  have huw_sub_lw : ∀ {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
      (U : Z →L[ℂ] Z), upperSemiWeylSpec U ⊆ leftSemiWeylSpec U := fun U μ hμ ↦
    mem_leftSemiWeylSpec_iff.mpr fun hlw ↦ by
      obtain ⟨hlsf, hidx⟩ := isLeftSemiWeyl_iff.mp hlw
      exact (mem_upperSemiWeylSpec_iff.mp hμ) (isUpperSemiWeyl_iff.mpr
        ⟨(isLeftSemiFredholm_iff_isUpperSemiFredholm_and_closedComplemented_range.mp hlsf).1, hidx⟩)
  refine ⟨hSAs, hSB, fun σ hσ ↦ ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
  rcases hσ with rfl | rfl
  · exact closedBall_sphere_svep_eqs hSAs hSB
      (union_eq_closedBall_of_left hball_A_aw
        (hsphere_A.trans ((katoSpec_subset_upperSemiFredholmSpec _).trans
          (upperSemiFredholmSpec_subset_upperSemiWeylSpec _)))
        ((upperSemiWeylSpec_subset_upperSemiBrowderSpec _).trans
          ((upperSemiBrowderSpec_subset_browderSpec _).trans
            ((browderSpec_subset_spec _).trans hspecA)))
        ((upperSemiWeylSpec_subset_upperSemiBrowderSpec _).trans
          ((upperSemiBrowderSpec_subset_browderSpec _).trans
            ((browderSpec_subset_spec _).trans hspecB))))
      (Set.Subset.antisymm ((huw_sub_lw M).trans hM_lw_sub)
        (hsphere_M.trans ((katoSpec_subset_upperSemiFredholmSpec _).trans
          (upperSemiFredholmSpec_subset_upperSemiWeylSpec _))))
  · exact closedBall_sphere_svep_eqs hSAs hSB
      (union_eq_closedBall_of_left (hball_A_aw.trans (huw_sub_lw A))
        (hsphere_A.trans ((katoSpec_subset_thirdKatoSpec _).trans
          ((thirdKatoSpec_subset_leftSemiFredholmSpec _).trans
            (leftSemiFredholmSpec_subset_leftSemiWeylSpec _))))
        ((leftSemiWeylSpec_subset_leftSemiBrowderSpec _).trans
          ((leftSemiBrowderSpec_subset_browderSpec _).trans
            ((browderSpec_subset_spec _).trans hspecA)))
        ((leftSemiWeylSpec_subset_leftSemiBrowderSpec _).trans
          ((leftSemiBrowderSpec_subset_browderSpec _).trans
            ((browderSpec_subset_spec _).trans hspecB))))
      (Set.Subset.antisymm hM_lw_sub
        (hsphere_M.trans ((katoSpec_subset_thirdKatoSpec _).trans
          ((thirdKatoSpec_subset_leftSemiFredholmSpec _).trans
            (leftSemiFredholmSpec_subset_leftSemiWeylSpec _)))))

private lemma example5_4_ii_common (A : L2 →L[ℂ] L2)
    (hnormA : ‖A‖ ≤ 1)
    (hball_M_weyl :
      Metric.ball (0 : ℂ) 1 ⊆
        weylSpec (upperTriangularBlock A (InnerProductSpace.lpRightShift ℂ ℂ) 0))
    (hM_rw_sub :
      rightSemiWeylSpec (upperTriangularBlock A (InnerProductSpace.lpRightShift ℂ ℂ) 0) ⊆
        Metric.sphere (0 : ℂ) 1) :
    let B : L2 →L[ℂ] L2 := InnerProductSpace.lpRightShift ℂ ℂ
    let M := upperTriangularBlock A B 0
    svepSet B = ∅ ∧
      lowerSemiWeylSpec A ∪ lowerSemiWeylSpec B = Metric.closedBall (0 : ℂ) 1 ∧
      rightSemiWeylSpec A ∪ rightSemiWeylSpec B = Metric.closedBall (0 : ℂ) 1 ∧
      lowerSemiWeylSpec M = Metric.sphere (0 : ℂ) 1 ∧
      rightSemiWeylSpec M = Metric.sphere (0 : ℂ) 1 := by
  dsimp only
  let B : L2 →L[ℂ] L2 := InnerProductSpace.lpRightShift ℂ ℂ
  let M := upperTriangularBlock A B 0
  have hSB : svepSet B = ∅ :=
    svepSet_eq_empty_of_isometry (InnerProductSpace.norm_lpRightShift_apply (𝕜 := ℂ) (E := ℂ))
  have hspecA : spec A ⊆ Metric.closedBall (0 : ℂ) 1 :=
    spec_subset_closedBall_of_norm_le_one hnormA
  have hspecB : spec B ⊆ Metric.closedBall (0 : ℂ) 1 :=
    spec_subset_closedBall_of_norm_le_one InnerProductSpace.opNorm_lpRightShift_le
  have hspecM : spec M ⊆ Metric.closedBall (0 : ℂ) 1 :=
    (spec_upperTriangularBlock_subset A B 0).trans (Set.union_subset hspecA hspecB)
  have hsphere_M : Metric.sphere (0 : ℂ) 1 ⊆ katoSpec M :=
    sphere_subset_katoSpec_of_weylSpec hball_M_weyl hspecM
  have hball_B_weyl : Metric.ball (0 : ℂ) 1 ⊆ weylSpec B := by
    intro μ hμ
    rw [mem_weylSpec_iff]
    intro hweyl
    obtain ⟨_, hiB⟩ := lpRightShift_isFredholm_and_index μ (by simpa [Metric.mem_ball] using hμ)
    have h0 : (InnerProductSpace.lpRightShift ℂ ℂ - μ • ContinuousLinearMap.id ℂ L2).index = 0 :=
      hweyl.index_eq_zero
    omega
  have hsphere_B : Metric.sphere (0 : ℂ) 1 ⊆ katoSpec B :=
    sphere_subset_katoSpec_of_weylSpec hball_B_weyl hspecB
  have hball_B_sw : Metric.ball (0 : ℂ) 1 ⊆ lowerSemiWeylSpec B := by
    intro μ hμ
    rw [mem_lowerSemiWeylSpec_iff]
    intro hsw
    obtain ⟨hfB, hiB⟩ := lpRightShift_isFredholm_and_index μ (by simpa [Metric.mem_ball] using hμ)
    have hge := (isLowerSemiWeyl_iff.mp hsw).2
    rw [ContinuousLinearMap.extendedIndex_of_isFredholm hfB, hiB] at hge
    have : (0 : ℝ) ≤ -1 := by exact_mod_cast hge
    linarith
  have hsw_sub_rw : ∀ {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
      (U : Z →L[ℂ] Z), lowerSemiWeylSpec U ⊆ rightSemiWeylSpec U := fun U μ hμ ↦
    mem_rightSemiWeylSpec_iff.mpr fun hrw ↦ by
      obtain ⟨hlsf, hidx⟩ := isRightSemiWeyl_iff.mp hrw
      exact (mem_lowerSemiWeylSpec_iff.mp hμ)
        (isLowerSemiWeyl_iff.mpr ⟨hlsf.hasClosedFiniteCoker, hidx⟩)
  refine ⟨hSB, ?_, ?_, ?_, ?_⟩
  · rw [Set.union_comm]
    exact union_eq_closedBall_of_left hball_B_sw
      (hsphere_B.trans ((katoSpec_subset_lowerSemiFredholmSpec _).trans
        (lowerSemiFredholmSpec_subset_lowerSemiWeylSpec _)))
      ((lowerSemiWeylSpec_subset_lowerSemiBrowderSpec _).trans
        ((lowerSemiBrowderSpec_subset_browderSpec _).trans
          ((browderSpec_subset_spec _).trans hspecB)))
      ((lowerSemiWeylSpec_subset_lowerSemiBrowderSpec _).trans
        ((lowerSemiBrowderSpec_subset_browderSpec _).trans
          ((browderSpec_subset_spec _).trans hspecA)))
  · rw [Set.union_comm]
    exact union_eq_closedBall_of_left (hball_B_sw.trans (hsw_sub_rw B))
      (hsphere_B.trans ((katoSpec_subset_thirdKatoSpec _).trans
        ((thirdKatoSpec_subset_rightSemiFredholmSpec _).trans
          (rightSemiFredholmSpec_subset_rightSemiWeylSpec _))))
      ((rightSemiWeylSpec_subset_rightSemiBrowderSpec _).trans
        ((rightSemiBrowderSpec_subset_browderSpec _).trans
          ((browderSpec_subset_spec _).trans hspecB)))
      ((rightSemiWeylSpec_subset_rightSemiBrowderSpec _).trans
        ((rightSemiBrowderSpec_subset_browderSpec _).trans
          ((browderSpec_subset_spec _).trans hspecA)))
  · exact Set.Subset.antisymm ((hsw_sub_rw M).trans hM_rw_sub)
      (hsphere_M.trans ((katoSpec_subset_lowerSemiFredholmSpec _).trans
        (lowerSemiFredholmSpec_subset_lowerSemiWeylSpec _)))
  · exact Set.Subset.antisymm hM_rw_sub
      (hsphere_M.trans ((katoSpec_subset_thirdKatoSpec _).trans
        ((thirdKatoSpec_subset_rightSemiFredholmSpec _).trans
          (rightSemiFredholmSpec_subset_rightSemiWeylSpec _))))

/-- Example 5.4(ii) (`main.tex:1348-1358`, literal $S$ = `evenExtractShift`): for $A = S^2$,
$B = T$, $C = 0$, both $A^*$ and $B$ have SVEP, and for $\sigma_* \in \{\sigma_{sw}, \sigma_{rw}\}$,
$\sigma_*(A) \cup \sigma_*(B) = \overline{\mathbb{D}}$ while
$\sigma_*(M_0) = \partial\mathbb{D}$. -/
theorem example5_4_ii :
    let A : L2 →L[ℂ] L2 := evenExtractShift ^ 2
    let B : L2 →L[ℂ] L2 := InnerProductSpace.lpRightShift ℂ ℂ
    let M := upperTriangularBlock A B 0
    svepSet (precomp ℂ A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) = ∅ ∧ svepSet B = ∅ ∧
      ∀ σ ∈ ([lowerSemiWeylSpec, rightSemiWeylSpec] :
          List (∀ {Z : Type}, [NormedAddCommGroup Z] → [NormedSpace ℂ Z] → (Z →L[ℂ] Z) → Set ℂ)),
        σ A ∪ σ B ∪ svepSet (precomp ℂ A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) ∪ svepSet B =
          Metric.closedBall (0 : ℂ) 1 ∧
        σ M ∪ svepSet (precomp ℂ A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) ∪ svepSet B =
          Metric.sphere (0 : ℂ) 1 ∧
        σ A ∪ σ B =
          σ A ∪ σ B ∪ svepSet (precomp ℂ A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) ∪ svepSet B ∧
        σ M ∪ svepSet (precomp ℂ A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) ∪ svepSet B = σ M ∧
        σ A ∪ σ B ∪ svepSet (precomp ℂ A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) ∪ svepSet B ≠
          σ M ∪ svepSet (precomp ℂ A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) ∪ svepSet B := by
  dsimp only
  let A : L2 →L[ℂ] L2 := evenExtractShift ^ 2
  let B : L2 →L[ℂ] L2 := InnerProductSpace.lpRightShift ℂ ℂ
  let M := upperTriangularBlock A B 0
  have hV2_iso : ∀ x : L2, ‖(oddSlotIsometry ^ 2) x‖ = ‖x‖ := fun x ↦ by
    rw [pow_two, ContinuousLinearMap.mul_def, comp_apply, norm_oddSlotIsometry,
      norm_oddSlotIsometry]
  have hA_adj : A = (oddSlotIsometry ^ 2)† := by
    dsimp [A]
    rw [pow_two, pow_two, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.adjoint_comp, adjoint_oddSlotIsometry]
  have hSAs : svepSet (precomp ℂ A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) = ∅ := by
    rw [hA_adj]; exact svepSet_precomp_adjoint_eq_empty_of_isometry hV2_iso
  have hnormA : ‖A‖ ≤ 1 := by
    rw [hA_adj, ContinuousLinearMap.adjoint.norm_map]; exact norm_le_one_of_isometry hV2_iso
  have hspecM : spec M ⊆ Metric.closedBall (0 : ℂ) 1 :=
    (spec_upperTriangularBlock_subset A B 0).trans
      (Set.union_subset (spec_subset_closedBall_of_norm_le_one hnormA)
        (spec_subset_closedBall_of_norm_le_one InnerProductSpace.opNorm_lpRightShift_le))
  have hA_lsf_inf : ∀ μ : ℂ, ‖μ‖ < 1 →
      (A - μ • ContinuousLinearMap.id ℂ L2).IsLowerSemiFredholm ∧
      ¬ (A - μ • ContinuousLinearMap.id ℂ L2).IsUpperSemiFredholm := by
    intro μ hμ
    have hstar : ‖star μ‖ < 1 := by simpa using hμ
    have heq : (oddSlotIsometry ^ 2 - star μ • ContinuousLinearMap.id ℂ L2)† =
        A - μ • ContinuousLinearMap.id ℂ L2 := by
      rw [adjoint_sub_smul_id, ← hA_adj, star_star]
    have hstep := extendedIndex_sub_eq_of_isometry hV2_iso hstar
    have hker2 : FiniteDimensional ℂ (oddSlotIsometry ^ 2).ker := by
      have hbb0 := isBoundedBelowOp_sub_of_isometry hV2_iso (μ := 0) (by simp)
      rw [zero_smul, sub_zero, isBoundedBelowOp_iff] at hbb0
      rw [LinearMap.ker_eq_bot.mpr hbb0.1]
      infer_instance
    have hbot : (oddSlotIsometry ^ 2 - star μ • ContinuousLinearMap.id ℂ L2).extendedIndex = ⊥ :=
      hstep.2.trans ((ContinuousLinearMap.extendedIndex_eq_bot_iff _).mpr
        ⟨hker2, not_cofg_oddSlotIsometry_sq⟩)
    have hnot_lsf :
        ¬ (oddSlotIsometry ^ 2 - star μ • ContinuousLinearMap.id ℂ L2).IsLowerSemiFredholm := by
      intro hlsf
      have hfin := ContinuousLinearMap.extendedIndex_of_finite_ker_coker hstep.1.finite_ker
        hlsf.finite_coker
      rw [hbot] at hfin
      exact EReal.coe_ne_bot _ hfin.symm
    rw [← heq]
    exact ⟨(ContinuousLinearMap.isLowerSemiFredholm_adjoint_iff _).mpr hstep.1,
      fun husf ↦ hnot_lsf ((ContinuousLinearMap.isUpperSemiFredholm_adjoint_iff _).mp husf)⟩
  have hball_M_weyl : Metric.ball (0 : ℂ) 1 ⊆ weylSpec M := by
    intro μ hμ
    rw [mem_weylSpec_iff]
    intro hweyl
    have hnotA := (hA_lsf_inf μ (by simpa [Metric.mem_ball] using hμ)).2
    have husfM := hweyl.isFredholm.isUpperSemiFredholm
    rw [upperTriangularBlock_sub_smul_id, upperTriangularBlock_zero_corner,
      isUpperSemiFredholm_prodMap_iff] at husfM
    exact hnotA husfM.1
  have hM_rw_sub : rightSemiWeylSpec M ⊆ Metric.sphere (0 : ℂ) 1 := by
    intro μ hμ
    rw [Metric.mem_sphere, dist_zero_right]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨hlsfA, hnot_usfA⟩ := hA_lsf_inf μ hlt
      obtain ⟨hfB, _⟩ := lpRightShift_isFredholm_and_index μ hlt
      have hlsfM : (M - μ • ContinuousLinearMap.id ℂ (L2 × L2)).IsLowerSemiFredholm := by
        rw [upperTriangularBlock_sub_smul_id, upperTriangularBlock_zero_corner]
        exact (isLowerSemiFredholm_prodMap_iff _ _).mpr ⟨hlsfA, hfB.isLowerSemiFredholm⟩
      have hnot_kerM :
          ¬ FiniteDimensional ℂ (M - μ • ContinuousLinearMap.id ℂ (L2 × L2)).ker := by
        intro hfin
        have husfM : (M - μ • ContinuousLinearMap.id ℂ (L2 × L2)).IsUpperSemiFredholm :=
          .of_isClosed_range_of_finite_ker _ hlsfM.isClosed_range hfin
        rw [upperTriangularBlock_sub_smul_id, upperTriangularBlock_zero_corner,
          isUpperSemiFredholm_prodMap_iff] at husfM
        exact hnot_usfA husfM.1
      have htop : (M - μ • ContinuousLinearMap.id ℂ (L2 × L2)).extendedIndex = ⊤ :=
        (ContinuousLinearMap.extendedIndex_eq_top_iff _).mpr ⟨hnot_kerM, hlsfM.finite_coker⟩
      exact (mem_rightSemiWeylSpec_iff.mp hμ) (isRightSemiWeyl_iff.mpr ⟨hlsfM, htop ▸ le_top⟩)
    · have hnot : μ ∉ spec M := fun hm ↦ by
        have hle := hspecM hm
        rw [Metric.mem_closedBall, dist_zero_right] at hle; linarith
      rw [mem_spec_iff, not_not] at hnot
      exact (mem_browderSpec_iff.mp (rightSemiBrowderSpec_subset_browderSpec M
        (rightSemiWeylSpec_subset_rightSemiBrowderSpec M hμ))) hnot.isBrowder
  obtain ⟨hSB, hU_sw, hU_rw, hM_sw, hM_rw⟩ :=
    example5_4_ii_common A hnormA hball_M_weyl hM_rw_sub
  refine ⟨hSAs, hSB, fun σ hσ ↦ ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
  rcases hσ with rfl | rfl
  · exact closedBall_sphere_svep_eqs hSAs hSB hU_sw hM_sw
  · exact closedBall_sphere_svep_eqs hSAs hSB hU_rw hM_rw

/-- Example 5.4(ii) with the unilateral backward shift $S_{\mathrm{shift}}$ (`lpLeftShift`):
for $A = S_{\mathrm{shift}}^2$, $B = T$, $C = 0$, both $A^*$ and $B$ have SVEP and
$\sigma_{sw}(A) \cup \sigma_{sw}(B) = \sigma_{rw}(A) \cup \sigma_{rw}(B) = \overline{\mathbb{D}}$
while $\sigma_{sw}(M_0) = \sigma_{rw}(M_0) = \partial\mathbb{D}$. -/
theorem example5_4_ii_leftShift :
    let A : L2 →L[ℂ] L2 := (InnerProductSpace.lpLeftShift ℂ ℂ) ^ 2
    let B : L2 →L[ℂ] L2 := InnerProductSpace.lpRightShift ℂ ℂ
    let M := upperTriangularBlock A B 0
    svepSet (precomp ℂ A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) = ∅ ∧
      svepSet B = ∅ ∧
      lowerSemiWeylSpec A ∪ lowerSemiWeylSpec B = Metric.closedBall (0 : ℂ) 1 ∧
      rightSemiWeylSpec A ∪ rightSemiWeylSpec B = Metric.closedBall (0 : ℂ) 1 ∧
      lowerSemiWeylSpec M = Metric.sphere (0 : ℂ) 1 ∧
      rightSemiWeylSpec M = Metric.sphere (0 : ℂ) 1 := by
  dsimp only
  let A : L2 →L[ℂ] L2 := (InnerProductSpace.lpLeftShift ℂ ℂ) ^ 2
  let B : L2 →L[ℂ] L2 := InnerProductSpace.lpRightShift ℂ ℂ
  let M := upperTriangularBlock A B 0
  have hA_adj : A = ((InnerProductSpace.lpRightShift ℂ ℂ) ^ 2)† := by
    dsimp [A]
    rw [pow_two, pow_two, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.adjoint_comp, InnerProductSpace.adjoint_lpRightShift]
  have hSAs : svepSet (precomp ℂ A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) = ∅ := by
    rw [hA_adj]
    exact svepSet_precomp_adjoint_eq_empty_of_isometry
      (InnerProductSpace.norm_lpRightShift_pow_apply 2)
  have hnormA : ‖A‖ ≤ 1 := by
    rw [hA_adj, ContinuousLinearMap.adjoint.norm_map]
    exact norm_le_one_of_isometry (InnerProductSpace.norm_lpRightShift_pow_apply 2)
  have hspecM : spec M ⊆ Metric.closedBall (0 : ℂ) 1 :=
    (spec_upperTriangularBlock_subset A B 0).trans
      (Set.union_subset (spec_subset_closedBall_of_norm_le_one hnormA)
        (spec_subset_closedBall_of_norm_le_one InnerProductSpace.opNorm_lpRightShift_le))
  have hball_M_weyl : Metric.ball (0 : ℂ) 1 ⊆ weylSpec M := by
    intro μ hμ
    rw [mem_weylSpec_iff]
    intro hweyl
    obtain ⟨hfA, hiA⟩ :=
      lpLeftShift_sq_isFredholm_and_index μ (by simpa [Metric.mem_ball] using hμ)
    obtain ⟨hfB, hiB⟩ := lpRightShift_isFredholm_and_index μ (by simpa [Metric.mem_ball] using hμ)
    have hidx : (M - μ • ContinuousLinearMap.id ℂ (L2 × L2)).index = 1 := by
      rw [upperTriangularBlock_sub_smul_id, index_upperTriangularBlock hfA hfB 0, hiA, hiB]
      norm_num
    have h0 := hweyl.index_eq_zero; omega
  have hM_rw_sub : rightSemiWeylSpec M ⊆ Metric.sphere (0 : ℂ) 1 := by
    intro μ hμ
    rw [Metric.mem_sphere, dist_zero_right]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨hfA, hiA⟩ := lpLeftShift_sq_isFredholm_and_index μ hlt
      obtain ⟨hfB, hiB⟩ := lpRightShift_isFredholm_and_index μ hlt
      have hfM : (M - μ • ContinuousLinearMap.id ℂ (L2 × L2)).IsFredholm := by
        rw [upperTriangularBlock_sub_smul_id, upperTriangularBlock_zero_corner]
        exact (isFredholm_prodMap_iff' _ _).mpr ⟨hfA, hfB⟩
      have hiM : (M - μ • ContinuousLinearMap.id ℂ (L2 × L2)).index = 1 := by
        rw [upperTriangularBlock_sub_smul_id, index_upperTriangularBlock hfA hfB 0, hiA, hiB]
        norm_num
      apply mem_rightSemiWeylSpec_iff.mp hμ
      rw [isRightSemiWeyl_iff]
      refine ⟨hfM.isLowerSemiFredholm, ?_⟩
      rw [ContinuousLinearMap.extendedIndex_of_isFredholm hfM, hiM]
      exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1)
    · have hnot : μ ∉ spec M := fun hm ↦ by
        have hle := hspecM hm
        rw [Metric.mem_closedBall, dist_zero_right] at hle; linarith
      rw [mem_spec_iff, not_not] at hnot
      exact (mem_browderSpec_iff.mp (rightSemiBrowderSpec_subset_browderSpec M
        (rightSemiWeylSpec_subset_rightSemiBrowderSpec M hμ))) hnot.isBrowder
  exact ⟨hSAs, example5_4_ii_common A hnormA hball_M_weyl hM_rw_sub⟩

/-! ### 2. Example 5.5 (`main.tex:1369-1381`) -/

/-- Example 5.5 upper-left block $A$: even-coordinate extraction coisometry on $\ell^2$. -/
def ex5_5_A : L2 →L[ℂ] L2 := evenExtractShift
/-- Example 5.5 lower-right block $B$: odd-slot isometry on $\ell^2$. -/
def ex5_5_B : L2 →L[ℂ] L2 := oddSlotIsometry
/-- The $2 \times 2$ block operator $M_0$ of Example 5.5. -/
def ex5_5_M : (L2 × L2) →L[ℂ] (L2 × L2) := upperTriangularBlock ex5_5_A ex5_5_B 0

/-- Example 5.5 (`main.tex:1369-1381`): $A^*$ and $B$ have SVEP, and for
$\sigma_* \in \{\sigma_K, \sigma_{K_3}, \sigma_{SF0}, \sigma_{lr}\}$,
$\sigma_*(A) \cup \sigma_*(B) = \partial\mathbb{D}$ while $\sigma_*(M_0) = \overline{\mathbb{D}}$,
so equations (4)–(5) and the generalized filling-in-hole property fail. -/
theorem example5_5 :
    svepSet (precomp ℂ ex5_5_A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) = ∅ ∧
      svepSet ex5_5_B = ∅ ∧
      ∀ σ ∈ ([katoSpec, thirdKatoSpec, sf0Spec, lrSpec] :
          List (∀ {Z : Type}, [NormedAddCommGroup Z] → [NormedSpace ℂ Z] → (Z →L[ℂ] Z) → Set ℂ)),
        σ ex5_5_A ∪ σ ex5_5_B = Metric.sphere (0 : ℂ) 1 ∧
        σ ex5_5_M = Metric.closedBall (0 : ℂ) 1 ∧
        σ ex5_5_A ∪ σ ex5_5_B ∪
            svepSet (precomp ℂ ex5_5_A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) ∪
            svepSet ex5_5_B ≠
          σ ex5_5_M ∪
            svepSet (precomp ℂ ex5_5_A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) ∪
            svepSet ex5_5_B ∧
        ¬ (σ ex5_5_M ⊆ σ ex5_5_A ∪ σ ex5_5_B) ∧
        ¬ HasGeneralizedFillingInHole (σ ex5_5_A) (σ ex5_5_B) (σ ex5_5_M) := by
  have hSAs : svepSet (precomp ℂ ex5_5_A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) = ∅ := by
    rw [ex5_5_A, ← adjoint_oddSlotIsometry]
    exact svepSet_precomp_adjoint_eq_empty_of_isometry norm_oddSlotIsometry
  have hSB_svep : svepSet ex5_5_B = ∅ := by
    rw [ex5_5_B]; exact svepSet_eq_empty_of_isometry norm_oddSlotIsometry
  have hA := adjoint_isometry_right_spectra_eq_sphere norm_oddSlotIsometry not_cofg_oddSlotIsometry
  have hB := isometry_left_spectra_eq_sphere norm_oddSlotIsometry not_cofg_oddSlotIsometry
  have hnormA : ‖ex5_5_A‖ ≤ 1 := by
    rw [ex5_5_A, ← adjoint_oddSlotIsometry, ContinuousLinearMap.adjoint.norm_map]
    exact norm_le_one_of_isometry norm_oddSlotIsometry
  have hnormB : ‖ex5_5_B‖ ≤ 1 := norm_le_one_of_isometry norm_oddSlotIsometry
  have hspecM : spec ex5_5_M ⊆ Metric.closedBall (0 : ℂ) 1 := by
    refine (spec_upperTriangularBlock_subset ex5_5_A ex5_5_B 0).trans (Set.union_subset ?_ ?_)
    · intro μ hμ; rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
      exact (mem_spec_iff.mp hμ) (isUnit_sub_of_norm_le_one hnormA (not_le.mp hgt))
    · intro μ hμ; rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
      exact (mem_spec_iff.mp hμ) (isUnit_sub_of_norm_le_one hnormB (not_le.mp hgt))
  have hball_M_kato : Metric.ball (0 : ℂ) 1 ⊆ katoSpec ex5_5_M := by
    intro μ hμ
    have hlt : ‖μ‖ < 1 := by simpa [Metric.mem_ball] using hμ
    have hstar : ‖star μ‖ < 1 := by simpa using hlt
    have hkerB : FiniteDimensional ℂ oddSlotIsometry.ker := by
      have hbb0 := isBoundedBelowOp_sub_of_isometry norm_oddSlotIsometry (μ := 0) (by simp)
      rw [zero_smul, sub_zero, isBoundedBelowOp_iff] at hbb0
      rw [LinearMap.ker_eq_bot.mpr hbb0.1]
      infer_instance
    have hbot : ∀ z : ℂ, ‖z‖ < 1 →
        ¬ (oddSlotIsometry - z • ContinuousLinearMap.id ℂ L2).HasClosedFiniteCoker := by
      intro z hz hcoker
      have hstep := extendedIndex_sub_eq_of_isometry norm_oddSlotIsometry hz
      have hfin := ContinuousLinearMap.extendedIndex_of_finite_ker_coker hstep.1.finite_ker
        hcoker.finite_coker
      rw [hstep.2, (ContinuousLinearMap.extendedIndex_eq_bot_iff _).mpr
        ⟨hkerB, not_cofg_oddSlotIsometry⟩] at hfin
      exact EReal.coe_ne_bot _ hfin.symm
    have hnot_usf_A : ¬ (ex5_5_A - μ • ContinuousLinearMap.id ℂ L2).IsUpperSemiFredholm := by
      have heq : (oddSlotIsometry - star μ • ContinuousLinearMap.id ℂ L2)† =
          ex5_5_A - μ • ContinuousLinearMap.id ℂ L2 := by
        rw [adjoint_sub_smul_id, adjoint_oddSlotIsometry, star_star]; rfl
      rw [← heq, ContinuousLinearMap.isUpperSemiFredholm_adjoint_iff,
        ContinuousLinearMap.isLowerSemiFredholm_iff_hasClosedFiniteCoker]
      exact hbot (star μ) hstar
    rw [katoSpec_eq_inter, Set.mem_inter_iff, mem_upperSemiFredholmSpec_iff,
      mem_lowerSemiFredholmSpec_iff, ex5_5_M, upperTriangularBlock_sub_smul_id,
      upperTriangularBlock_zero_corner, isUpperSemiFredholm_prodMap_iff,
      hasClosedFiniteCoker_prodMap_iff]
    exact ⟨fun h ↦ hnot_usf_A h.1, fun h ↦ hbot μ hlt h.2⟩
  have hsphere_M : Metric.sphere (0 : ℂ) 1 ⊆ katoSpec ex5_5_M :=
    sphere_subset_katoSpec_of_weylSpec
      (hball_M_kato.trans
        ((katoSpec_subset_essentialSpec _).trans (essentialSpec_subset_weylSpec _)))
      hspecM
  have hclosed_M_kato : Metric.closedBall (0 : ℂ) 1 ⊆ katoSpec ex5_5_M := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rcases lt_or_eq_of_le hz with hlt | heq
    · exact hball_M_kato (by simpa [Metric.mem_ball] using hlt)
    · exact hsphere_M (by simpa [Metric.mem_sphere] using heq)
  have hfinish : ∀ (SA SB SM : Set ℂ),
      SA = Metric.sphere (0 : ℂ) 1 → SB = Metric.sphere (0 : ℂ) 1 →
      katoSpec ex5_5_M ⊆ SM → SM ⊆ spec ex5_5_M →
      SA ∪ SB = Metric.sphere (0 : ℂ) 1 ∧
      SM = Metric.closedBall (0 : ℂ) 1 ∧
      SA ∪ SB ∪ svepSet (precomp ℂ ex5_5_A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) ∪
          svepSet ex5_5_B ≠
        SM ∪ svepSet (precomp ℂ ex5_5_A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) ∪
          svepSet ex5_5_B ∧
      ¬ (SM ⊆ SA ∪ SB) ∧
      ¬ HasGeneralizedFillingInHole SA SB SM := by
    intro SA SB SM hSA hSB h1 h2
    have hSM : SM = Metric.closedBall (0 : ℂ) 1 :=
      Set.Subset.antisymm (h2.trans hspecM) (hclosed_M_kato.trans h1)
    rw [hSA, hSB, hSM, Set.union_self, hSAs, hSB_svep, Set.union_empty, Set.union_empty,
      Set.union_empty, Set.union_empty]
    have h0ns : (0 : ℂ) ∉ Metric.sphere (0 : ℂ) 1 := by simp
    have h0b : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
    refine ⟨rfl, rfl, fun heq ↦ h0ns (heq ▸ h0b), fun hsub ↦ h0ns (hsub h0b), fun hg ↦ ?_⟩
    have hsub : Metric.closedBall (0 : ℂ) 1 ⊆ Metric.sphere (0 : ℂ) 1 := by
      have heq := (hasGeneralizedFillingInHole_iff.mp hg).1
      rw [Set.union_self] at heq
      rw [heq]
      exact Set.subset_union_left
    exact h0ns (hsub h0b)
  have hlr_sub_spec : lrSpec ex5_5_M ⊆ spec ex5_5_M := fun μ hμ ↦
    mem_spec_iff.mpr fun hu ↦ by
      apply mem_lrSpec_iff.mp hμ
      rw [isOneSidedInvertible_iff]
      refine Or.inl ?_
      obtain ⟨u, hu⟩ := hu
      refine ⟨(↑u⁻¹ : (L2 × L2) →L[ℂ] (L2 × L2)), fun p ↦ ?_⟩
      have h1 : ((↑u⁻¹ : (L2 × L2) →L[ℂ] (L2 × L2)) *
          (↑u : (L2 × L2) →L[ℂ] (L2 × L2))) p = p := by
        rw [Units.inv_mul]; rfl
      rw [← hu]
      exact h1
  refine ⟨hSAs, hSB_svep, fun σ hσ ↦ ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
  rcases hσ with rfl | rfl | rfl | rfl <;> dsimp only
  · exact hfinish _ _ _
      (by rw [ex5_5_A, ← adjoint_oddSlotIsometry]; exact hA.2.2.2.2.2.2.2.2.1)
      (by rw [ex5_5_B]; exact hB.2.2.2.2.2.2.2.2.1) Set.Subset.rfl
      ((katoSpec_subset_essentialSpec _).trans ((essentialSpec_subset_weylSpec _).trans
        ((weylSpec_subset_browderSpec _).trans (browderSpec_subset_spec _))))
  · exact hfinish _ _ _
      (by rw [ex5_5_A, ← adjoint_oddSlotIsometry]; exact hA.2.2.2.2.2.2.2.2.2.1)
      (by rw [ex5_5_B]; exact hB.2.2.2.2.2.2.2.2.2.1)
      (katoSpec_subset_thirdKatoSpec _)
      ((thirdKatoSpec_subset_leftSemiFredholmSpec _).trans
        ((leftSemiFredholmSpec_subset_leftSemiWeylSpec _).trans
          ((leftSemiWeylSpec_subset_leftSemiBrowderSpec _).trans
            ((leftSemiBrowderSpec_subset_browderSpec _).trans (browderSpec_subset_spec _)))))
  · exact hfinish _ _ _
      (by rw [ex5_5_A, ← adjoint_oddSlotIsometry]; exact hA.2.2.2.2.2.2.2.2.2.2.1)
      (by rw [ex5_5_B]; exact hB.2.2.2.2.2.2.2.2.2.2.1)
      (katoSpec_subset_sf0Spec _) ((sf0Spec_subset_lrSpec _).trans hlr_sub_spec)
  · exact hfinish _ _ _
      (by rw [ex5_5_A, ← adjoint_oddSlotIsometry]; exact hA.2.2.2.2.2.2.2.2.2.2.2)
      (by rw [ex5_5_B]; exact hB.2.2.2.2.2.2.2.2.2.2.2)
      ((katoSpec_subset_sf0Spec _).trans (sf0Spec_subset_lrSpec _)) hlr_sub_spec

end

end Papers.arxiv_0906_5055
