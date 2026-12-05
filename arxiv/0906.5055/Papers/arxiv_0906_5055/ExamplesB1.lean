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
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_0906_5055.Defs
public import Papers.arxiv_0906_5055.ExamplesHelpers
public import Papers.arxiv_0906_5055.PolynomialHullAndHoles
public import Papers.arxiv_0906_5055.SemiFredholmBlocks
public import Papers.arxiv_0906_5055.SpectraStructure

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Papers.arxiv_0906_5055.DrazinAscentDescent

/-!
# Section 5 Counterexamples: Strict Defect Inclusions and Non-Inclusion Relations

Formalization of the unilateral/bilateral shift and even/odd-slot counterexamples showing that
the spectral filling-in-hole defect inclusions can be strict, together with the zero-dimensional
boundary counterexample and the pairwise non-inclusion relations among essential, Weyl, and Drazin
filling-in-hole defect sets, under standard Lean axioms.
-/

namespace Papers.arxiv_0906_5055

open ContinuousLinearMap Set Submodule Module.End Filter
open scoped Topology ENNReal InnerProductSpace InnerProduct

public noncomputable section

/-! ### 1. General Direct-Sum, Adjoint, and Shift Spectral Helpers -/

private abbrev shiftT : L2 →L[ℂ] L2 := InnerProductSpace.lpRightShift ℂ ℂ

private abbrev shiftS : L2 →L[ℂ] L2 := InnerProductSpace.lpLeftShift ℂ ℂ

/-- The rank-one orthogonal projection $C_3 = I - T S$ on $\ell^2(\mathbb{N}, \mathbb{C})$ onto
the first coordinate. -/
def ex5_6_C3 : L2 →L[ℂ] L2 :=
  ContinuousLinearMap.id ℂ L2 -
    (InnerProductSpace.lpRightShift ℂ ℂ).comp (InnerProductSpace.lpLeftShift ℂ ℂ)

theorem ex5_6_C3_def :
    ex5_6_C3 = ContinuousLinearMap.id ℂ L2 -
      (InnerProductSpace.lpRightShift ℂ ℂ).comp (InnerProductSpace.lpLeftShift ℂ ℂ) := by
  rfl

theorem ex5_6_C3_apply (y : L2) : ex5_6_C3 y = lp.single 2 0 (y 0) := by
  rw [ex5_6_C3_def]
  have h := InnerProductSpace.lpRightShift_lpLeftShift_add_single_zero (𝕜 := ℂ) y
  calc (ContinuousLinearMap.id ℂ L2 -
          (InnerProductSpace.lpRightShift ℂ ℂ).comp (InnerProductSpace.lpLeftShift ℂ ℂ)) y
      = y - InnerProductSpace.lpRightShift ℂ ℂ (InnerProductSpace.lpLeftShift ℂ ℂ y) := by
        simp [ContinuousLinearMap.comp_apply]
    _ = lp.single 2 0 (y 0) := (eq_sub_of_add_eq' h).symm

@[simp] theorem ex5_6_C3_apply_zero (y : L2) : ex5_6_C3 y 0 = y 0 := by
  rw [ex5_6_C3_apply, lp.single_apply_self]

@[simp] theorem ex5_6_C3_apply_succ (y : L2) (n : ℕ) : ex5_6_C3 y (n + 1) = 0 := by
  rw [ex5_6_C3_apply, lp.single_apply, Pi.single_eq_of_ne (Nat.succ_ne_zero n)]

private lemma norm_shiftT (x : L2) : ‖shiftT x‖ = ‖x‖ := by
  have h := InnerProductSpace.norm_lpRightShift_pow_apply (𝕜 := ℂ) 1 x
  rwa [pow_one] at h

private lemma shiftT_isFredholm_and_index : shiftT.IsFredholm ∧ shiftT.index = -1 := by
  have hinj : Function.Injective shiftT := by
    intro x y hxy
    have h0 : ‖shiftT (x - y)‖ = 0 := by rw [map_sub, hxy, sub_self, norm_zero]
    rw [norm_shiftT, norm_eq_zero, sub_eq_zero] at h0
    exact h0
  have hker_bot : shiftT.ker = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  have hfin_ker : FiniteDimensional ℂ shiftT.ker := by rw [hker_bot]; infer_instance
  let ev0 : L2 →ₗ[ℂ] ℂ :=
    { toFun := fun x ↦ x 0
      map_add' := fun x y ↦ by simp
      map_smul' := fun c x ↦ by simp }
  have hker_ev0 : LinearMap.ker ev0 = shiftT.range := by
    ext x
    change x 0 = 0 ↔ x ∈ LinearMap.range shiftT.toLinearMap
    exact (InnerProductSpace.mem_range_lpRightShift_iff x).symm
  have hsurj_ev0 : Function.Surjective ev0 := fun c ↦
    ⟨lp.single 2 0 c, by change (lp.single 2 0 c : L2) 0 = c; simp⟩
  let qEquiv : (L2 ⧸ shiftT.range) ≃ₗ[ℂ] ℂ :=
    (Submodule.quotEquivOfEq shiftT.range (LinearMap.ker ev0) hker_ev0.symm).trans
      (ev0.quotKerEquivOfSurjective hsurj_ev0)
  have hcofg : shiftT.range.CoFG := by
    change FiniteDimensional ℂ (L2 ⧸ shiftT.range)
    exact qEquiv.symm.finiteDimensional
  have hclosed : IsClosed (shiftT.range : Set L2) := by
    simpa [LinearMap.coe_range] using
      InnerProductSpace.isClosed_range_lpRightShift (𝕜 := ℂ) (E := ℂ)
  have husf : shiftT.IsUpperSemiFredholm := .of_isClosed_range_of_finite_ker shiftT hclosed hfin_ker
  have hfred : shiftT.IsFredholm :=
    (ContinuousLinearMap.isFredholm_iff_isUpperSemiFredholm_and_hasClosedFiniteCoker _).mpr
      ⟨husf, .of_cofg_range shiftT hcofg⟩
  have hfinrank : Module.finrank ℂ (L2 ⧸ shiftT.range) = 1 := by
    rw [qEquiv.finrank_eq, Module.finrank_self]
  have hind : shiftT.index = -1 := by
    rw [ContinuousLinearMap.index_of_injective shiftT hinj, hfinrank]
    norm_num
  exact ⟨hfred, hind⟩

private lemma shiftT_sub_isFredholm_and_index {μ : ℂ} (hμ : ‖μ‖ < 1) :
    (shiftT - μ • ContinuousLinearMap.id ℂ L2).IsFredholm ∧
      (shiftT - μ • ContinuousLinearMap.id ℂ L2).index = -1 := by
  obtain ⟨husf, hidx⟩ := extendedIndex_sub_eq_of_isometry norm_shiftT hμ
  obtain ⟨hfred0, hind0⟩ := shiftT_isFredholm_and_index
  have hidx0 : shiftT.extendedIndex = ((-1 : ℤ) : ℝ) := by
    rw [ContinuousLinearMap.extendedIndex_of_isFredholm hfred0, hind0]
  rw [hidx0] at hidx
  have hcoker : (shiftT - μ • ContinuousLinearMap.id ℂ L2).range.CoFG := by
    by_contra hnc
    have hbot := (ContinuousLinearMap.extendedIndex_eq_bot_iff _).mpr ⟨husf.finite_ker, hnc⟩
    rw [hbot] at hidx
    exact EReal.coe_ne_bot _ hidx.symm
  have hfred : (shiftT - μ • ContinuousLinearMap.id ℂ L2).IsFredholm :=
    (ContinuousLinearMap.isFredholm_iff_isUpperSemiFredholm_and_hasClosedFiniteCoker _).mpr
      ⟨husf, .of_cofg_range _ hcoker⟩
  rw [ContinuousLinearMap.extendedIndex_of_isFredholm hfred] at hidx
  have hind : (shiftT - μ • ContinuousLinearMap.id ℂ L2).index = -1 := by
    have hreal : ((shiftT - μ • ContinuousLinearMap.id ℂ L2).index : ℝ) = ((-1 : ℤ) : ℝ) :=
      EReal.coe_injective hidx
    exact_mod_cast hreal
  exact ⟨hfred, hind⟩

private lemma isUnit_of_isDrazinInvertible_of_injective {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {A : E →L[ℂ] E} (hD : IsDrazinInvertible A)
    (hinj : Function.Injective A) : IsUnit A := by
  obtain ⟨hasc, hdsc⟩ :=
    ContinuousLinearMap.isDrazinInvertible_iff_hasFiniteAscent_and_hasFiniteDescent.mp hD
  have hasc0 : ascent A.toLinearMap = 0 :=
    (ascent_eq_zero_iff _).mpr (LinearMap.ker_eq_bot.mpr hinj)
  have hdsc0 : descent A.toLinearMap = 0 :=
    (ascent_eq_descent hasc hdsc).symm.trans hasc0
  exact isUnit_iff_bijective.mpr
    ⟨hinj, LinearMap.range_eq_top.mp ((descent_eq_zero_iff _).mp hdsc0)⟩

private lemma shiftT_spectra :
    essentialSpec shiftT = Metric.sphere (0 : ℂ) 1 ∧
      weylSpec shiftT = Metric.closedBall (0 : ℂ) 1 ∧
      browderSpec shiftT = Metric.closedBall (0 : ℂ) 1 ∧
      drazinSpec shiftT = Metric.closedBall (0 : ℂ) 1 ∧
      spec shiftT = Metric.closedBall (0 : ℂ) 1 := by
  have hspec_sub : spec shiftT ⊆ Metric.closedBall (0 : ℂ) 1 := by
    intro μ hμ
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    exact (mem_spec_iff.mp hμ)
      (isUnit_sub_of_norm_le_one (norm_le_one_of_isometry norm_shiftT) (not_le.mp hgt))
  have hball_weyl : Metric.ball (0 : ℂ) 1 ⊆ weylSpec shiftT := by
    intro μ hμ
    rw [mem_weylSpec_iff]
    intro hw
    have hind := (shiftT_sub_isFredholm_and_index (by simpa [Metric.mem_ball] using hμ)).2
    have h0 := hw.index_eq_zero
    omega
  have hball_drazin : Metric.ball (0 : ℂ) 1 ⊆ drazinSpec shiftT := by
    intro μ hμ
    rw [mem_drazinSpec_iff]
    intro hD
    have hμ' : ‖μ‖ < 1 := by simpa [Metric.mem_ball] using hμ
    have hinj := (isBoundedBelowOp_iff.mp (isBoundedBelowOp_sub_of_isometry norm_shiftT hμ')).1
    have hu := isUnit_of_isDrazinInvertible_of_injective hD hinj
    exact (mem_weylSpec_iff.mp (hball_weyl hμ)) hu.isBrowder.isWeyl
  have hweyl_eq : weylSpec shiftT = Metric.closedBall (0 : ℂ) 1 := by
    refine Set.Subset.antisymm ((weylSpec_subset_browderSpec shiftT).trans
      ((browderSpec_subset_spec shiftT).trans hspec_sub)) ?_
    rw [← closure_ball (0 : ℂ) one_ne_zero]
    exact (isClosed_weylSpec shiftT).closure_subset_iff.mpr hball_weyl
  have hbrowder_eq : browderSpec shiftT = Metric.closedBall (0 : ℂ) 1 :=
    Set.Subset.antisymm ((browderSpec_subset_spec shiftT).trans hspec_sub)
      (hweyl_eq ▸ weylSpec_subset_browderSpec shiftT)
  have hspec_eq : spec shiftT = Metric.closedBall (0 : ℂ) 1 :=
    Set.Subset.antisymm hspec_sub (hbrowder_eq ▸ browderSpec_subset_spec shiftT)
  have hdrazin_eq : drazinSpec shiftT = Metric.closedBall (0 : ℂ) 1 := by
    refine Set.Subset.antisymm ((drazinSpec_subset_browderSpec shiftT).trans
      (hbrowder_eq.subset)) ?_
    rw [← closure_ball (0 : ℂ) one_ne_zero]
    exact (isClosed_drazinSpec shiftT).closure_subset_iff.mpr hball_drazin
  have hess_eq : essentialSpec shiftT = Metric.sphere (0 : ℂ) 1 := by
    refine Set.Subset.antisymm ?_
      ((sphere_subset_katoSpec_of_weylSpec hball_weyl hspec_sub).trans
        (katoSpec_subset_essentialSpec shiftT))
    intro μ hμ
    rw [Metric.mem_sphere, dist_zero_right]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (mem_essentialSpec_iff.mp hμ) (shiftT_sub_isFredholm_and_index hlt).1
    · exact (mem_spec_iff.mp (essentialSpec_subset_weylSpec shiftT
          (weylSpec_subset_browderSpec shiftT |> fun _ ↦ hμ) |> fun h ↦
          browderSpec_subset_spec shiftT (weylSpec_subset_browderSpec shiftT h)))
        (isUnit_sub_of_norm_le_one (norm_le_one_of_isometry norm_shiftT) hgt)
  exact ⟨hess_eq, hweyl_eq, hbrowder_eq, hdrazin_eq, hspec_eq⟩

private lemma isUnit_adjoint_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) :
    IsUnit (A†) ↔ IsUnit A := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨⟨A, (↑u⁻¹ : H →L[ℂ] H)†, ?_, ?_⟩, rfl⟩
    · have h1 : (↑u⁻¹ : H →L[ℂ] H) * A† = 1 := by rw [← hu, Units.inv_mul]
      have h2 := congrArg (fun B : H →L[ℂ] H ↦ B†) h1
      simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id] using h2
    · have h1 : A† * (↑u⁻¹ : H →L[ℂ] H) = 1 := by rw [← hu, Units.mul_inv]
      have h2 := congrArg (fun B : H →L[ℂ] H ↦ B†) h1
      simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id] using h2
  · rintro ⟨u, hu⟩
    refine ⟨⟨A†, (↑u⁻¹ : H →L[ℂ] H)†, ?_, ?_⟩, rfl⟩
    · have h1 : (↑u⁻¹ : H →L[ℂ] H) * A = 1 := by rw [← hu, Units.inv_mul]
      have h2 := congrArg (fun B : H →L[ℂ] H ↦ B†) h1
      simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id] using h2
    · have h1 : A * (↑u⁻¹ : H →L[ℂ] H) = 1 := by rw [← hu, Units.mul_inv]
      have h2 := congrArg (fun B : H →L[ℂ] H ↦ B†) h1
      simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id] using h2

private lemma adjoint_pow_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (k : ℕ) :
    (A ^ k)† = (A†) ^ k := by
  induction k with
  | zero =>
    change (ContinuousLinearMap.id ℂ H)† = ContinuousLinearMap.id ℂ H
    exact ContinuousLinearMap.adjoint_id
  | succ n ih =>
    rw [pow_succ', pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp, ih]
    rfl

private lemma adjoint_mul_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A B : H →L[ℂ] H) :
    (A * B)† = B† * A† := by
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.mul_def]

private lemma isDrazinInvertible_adjoint_of {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H} (hA : IsDrazinInvertible A) :
    IsDrazinInvertible (A†) := by
  obtain ⟨X, k, hcomm, hXAX, hpow⟩ := hA
  have hcomm' : Commute (A†) (X†) := by
    rw [commute_iff_eq]
    have h := congrArg (fun B : H →L[ℂ] H ↦ B†) hcomm.eq
    rw [adjoint_mul_eq, adjoint_mul_eq] at h
    exact h.symm
  refine ⟨X†, k, hcomm', ?_, ?_⟩
  · have h := congrArg (fun B : H →L[ℂ] H ↦ B†) hXAX
    rw [adjoint_mul_eq, adjoint_mul_eq, ← mul_assoc] at h
    exact h
  · have h := congrArg (fun B : H →L[ℂ] H ↦ B†) hpow
    rw [adjoint_mul_eq, adjoint_mul_eq, adjoint_pow_eq] at h
    calc (A†) ^ k * X† * A†
        = X† * (A†) ^ k * A† := by rw [(hcomm'.pow_left k).eq]
      _ = X† * ((A†) ^ k * A†) := mul_assoc _ _ _
      _ = X† * (A† * (A†) ^ k) := by rw [← pow_succ, ← pow_succ']
      _ = (X† * A†) * (A†) ^ k := (mul_assoc _ _ _).symm
      _ = (A† * X†) * (A†) ^ k := by rw [hcomm'.eq]
      _ = A† * (X† * (A†) ^ k) := mul_assoc _ _ _
      _ = (A†) ^ k := h

private lemma isFredholm_adjoint_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) :
    (A†).IsFredholm ↔ A.IsFredholm := by
  rw [ContinuousLinearMap.isFredholm_iff_isUpperSemiFredholm_and_isLowerSemiFredholm,
    ContinuousLinearMap.isFredholm_iff_isUpperSemiFredholm_and_isLowerSemiFredholm,
    ContinuousLinearMap.isUpperSemiFredholm_adjoint_iff,
    ContinuousLinearMap.isLowerSemiFredholm_adjoint_iff, and_comm]

private lemma shiftS_sub_isFredholm_and_index {μ : ℂ} (hμ : ‖μ‖ < 1) :
    (shiftS - μ • ContinuousLinearMap.id ℂ L2).IsFredholm ∧
      (shiftS - μ • ContinuousLinearMap.id ℂ L2).index = 1 := by
  have hstar : ‖star μ‖ < 1 := by simpa using hμ
  obtain ⟨hfredT, hindT⟩ := shiftT_sub_isFredholm_and_index hstar
  have hadj : (shiftT - star μ • ContinuousLinearMap.id ℂ L2)† =
      shiftS - μ • ContinuousLinearMap.id ℂ L2 := by
    rw [adjoint_sub_smul_id, star_star]
    congr 1
    exact InnerProductSpace.adjoint_lpRightShift
  have hfredS : (shiftS - μ • ContinuousLinearMap.id ℂ L2).IsFredholm := by
    rw [← hadj]
    exact (isFredholm_adjoint_iff _).mpr hfredT
  have hext := ContinuousLinearMap.extendedIndex_adjoint
    (shiftT - star μ • ContinuousLinearMap.id ℂ L2) hfredT.isUpperSemiFredholm.isClosed_range
  rw [hadj, ContinuousLinearMap.extendedIndex_of_isFredholm hfredS,
    ContinuousLinearMap.extendedIndex_of_isFredholm hfredT, hindT] at hext
  have hreal : ((shiftS - μ • ContinuousLinearMap.id ℂ L2).index : ℝ) = ((1 : ℤ) : ℝ) := by
    have h1 : ((((shiftS - μ • ContinuousLinearMap.id ℂ L2).index : ℤ) : ℝ) : EReal) =
        (((1 : ℤ) : ℝ) : EReal) := by
      simpa using hext
    exact EReal.coe_injective h1
  exact ⟨hfredS, by exact_mod_cast hreal⟩

private lemma shiftS_spectra :
    essentialSpec shiftS = Metric.sphere (0 : ℂ) 1 ∧
      weylSpec shiftS = Metric.closedBall (0 : ℂ) 1 ∧
      browderSpec shiftS = Metric.closedBall (0 : ℂ) 1 ∧
      drazinSpec shiftS = Metric.closedBall (0 : ℂ) 1 ∧
      spec shiftS = Metric.closedBall (0 : ℂ) 1 := by
  obtain ⟨hTe, hTw, _, hTD, hTs⟩ := shiftT_spectra
  have hadj_eq : ∀ μ : ℂ, shiftS - μ • ContinuousLinearMap.id ℂ L2 =
      (shiftT - star μ • ContinuousLinearMap.id ℂ L2)† := fun μ ↦ by
    rw [adjoint_sub_smul_id, star_star]
    congr 1
    exact (InnerProductSpace.adjoint_lpRightShift (𝕜 := ℂ) (E := ℂ)).symm
  have hspecS : spec shiftS = Metric.closedBall (0 : ℂ) 1 := by
    ext μ
    rw [mem_spec_iff, hadj_eq, isUnit_adjoint_iff, ← mem_spec_iff, hTs]
    simp [Metric.mem_closedBall]
  have hessS : essentialSpec shiftS = Metric.sphere (0 : ℂ) 1 := by
    ext μ
    rw [mem_essentialSpec_iff, hadj_eq, isFredholm_adjoint_iff, ← mem_essentialSpec_iff, hTe]
    simp
  have hdrazinS : drazinSpec shiftS = Metric.closedBall (0 : ℂ) 1 := by
    ext μ
    rw [mem_drazinSpec_iff, hadj_eq]
    have hiff : IsDrazinInvertible ((shiftT - star μ • ContinuousLinearMap.id ℂ L2)†) ↔
        IsDrazinInvertible (shiftT - star μ • ContinuousLinearMap.id ℂ L2) :=
      ⟨fun h ↦ by simpa using isDrazinInvertible_adjoint_of h, isDrazinInvertible_adjoint_of⟩
    rw [hiff, ← mem_drazinSpec_iff, hTD]
    simp [Metric.mem_closedBall]
  have hweylS : weylSpec shiftS = Metric.closedBall (0 : ℂ) 1 := by
    ext μ
    rw [mem_weylSpec_iff, hadj_eq]
    have hiff : ((shiftT - star μ • ContinuousLinearMap.id ℂ L2)†).IsWeyl ↔
        (shiftT - star μ • ContinuousLinearMap.id ℂ L2).IsWeyl :=
      ⟨fun h ↦ by simpa using h.adjoint, fun h ↦ h.adjoint⟩
    rw [hiff, ← mem_weylSpec_iff, hTw]
    simp [Metric.mem_closedBall]
  have hbrowderS : browderSpec shiftS = Metric.closedBall (0 : ℂ) 1 :=
    Set.Subset.antisymm ((browderSpec_subset_spec shiftS).trans hspecS.subset)
      (hweylS ▸ weylSpec_subset_browderSpec shiftS)
  exact ⟨hessS, hweylS, hbrowderS, hdrazinS, hspecS⟩

private lemma prodMap_sub_smul_id {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (A : E →L[ℂ] E) (B : F →L[ℂ] F) (μ : ℂ) :
    A.prodMap B - μ • ContinuousLinearMap.id ℂ (E × F) =
      (A - μ • ContinuousLinearMap.id ℂ E).prodMap (B - μ • ContinuousLinearMap.id ℂ F) :=
  ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ Prod.ext (by simp) (by simp)

private lemma spec_prodMap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (A : E →L[ℂ] E) (B : F →L[ℂ] F) :
    spec (A.prodMap B) = spec A ∪ spec B := by
  ext μ
  simp only [mem_spec_iff, Set.mem_union, prodMap_sub_smul_id, isUnit_prodMap_iff, not_and_or]

private lemma essentialSpec_prodMap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (A : E →L[ℂ] E) (B : F →L[ℂ] F) :
    essentialSpec (A.prodMap B) = essentialSpec A ∪ essentialSpec B := by
  ext μ
  simp only [mem_essentialSpec_iff, Set.mem_union, prodMap_sub_smul_id,
    isFredholm_prodMap_iff', not_and_or]

private lemma isDrazinInvertible_prodMap_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (A : E →L[ℂ] E) (B : F →L[ℂ] F) :
    IsDrazinInvertible (A.prodMap B) ↔ IsDrazinInvertible A ∧ IsDrazinInvertible B := by
  have heq : A.prodMap B = upperTriangularBlock A B 0 :=
    (upperTriangularBlock_zero_corner A B).symm
  rw [heq]
  constructor
  · intro h
    obtain ⟨hasc, hdsc⟩ :=
      ContinuousLinearMap.isDrazinInvertible_iff_hasFiniteAscent_and_hasFiniteDescent.mp h
    have hascA := hasFiniteAscent_left_of_upperTriangularBlock hasc
    have hdscB := hasFiniteDescent_right_of_upperTriangularBlock hdsc
    have hswap : (ContinuousLinearEquiv.prodComm ℂ E F).conjContinuousAlgEquiv
        (upperTriangularBlock A B 0) = upperTriangularBlock B A 0 :=
      ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ Prod.ext
        (by simp [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply])
        (by simp [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply])
    have hDswap : IsDrazinInvertible (upperTriangularBlock B A 0) := by
      rw [← hswap]
      obtain ⟨X, k, hXk⟩ := h
      exact ⟨(ContinuousLinearEquiv.prodComm ℂ E F).conjContinuousAlgEquiv X, k,
        hXk.map (ContinuousLinearEquiv.prodComm ℂ E F).conjContinuousAlgEquiv⟩
    obtain ⟨hasc', hdsc'⟩ :=
      ContinuousLinearMap.isDrazinInvertible_iff_hasFiniteAscent_and_hasFiniteDescent.mp hDswap
    have hascB := hasFiniteAscent_left_of_upperTriangularBlock hasc'
    have hdscA := hasFiniteDescent_right_of_upperTriangularBlock hdsc'
    exact ⟨ContinuousLinearMap.isDrazinInvertible_iff_hasFiniteAscent_and_hasFiniteDescent.mpr
        ⟨hascA, hdscA⟩,
      ContinuousLinearMap.isDrazinInvertible_iff_hasFiniteAscent_and_hasFiniteDescent.mpr
        ⟨hascB, hdscB⟩⟩
  · rintro ⟨hA, hB⟩
    exact isDrazinInvertible_upperTriangularBlock_of_left_right 0 hA hB

private lemma drazinSpec_prodMap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (A : E →L[ℂ] E) (B : F →L[ℂ] F) :
    drazinSpec (A.prodMap B) = drazinSpec A ∪ drazinSpec B := by
  ext μ
  simp only [mem_drazinSpec_iff, Set.mem_union, prodMap_sub_smul_id,
    isDrazinInvertible_prodMap_iff, not_and_or]

private lemma isBrowder_iff_isFredholm_and_isDrazinInvertible {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {T : E →L[ℂ] E} :
    T.IsBrowder ↔ T.IsFredholm ∧ IsDrazinInvertible T := by
  rw [ContinuousLinearMap.isBrowder_iff,
    ContinuousLinearMap.isDrazinInvertible_iff_hasFiniteAscent_and_hasFiniteDescent]

private lemma isBrowder_prodMap_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (A : E →L[ℂ] E) (B : F →L[ℂ] F) :
    (A.prodMap B).IsBrowder ↔ A.IsBrowder ∧ B.IsBrowder := by
  rw [isBrowder_iff_isFredholm_and_isDrazinInvertible,
    isBrowder_iff_isFredholm_and_isDrazinInvertible,
    isBrowder_iff_isFredholm_and_isDrazinInvertible,
    isFredholm_prodMap_iff', isDrazinInvertible_prodMap_iff]
  tauto

private lemma browderSpec_prodMap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (A : E →L[ℂ] E) (B : F →L[ℂ] F) :
    browderSpec (A.prodMap B) = browderSpec A ∪ browderSpec B := by
  ext μ
  simp only [mem_browderSpec_iff, Set.mem_union, prodMap_sub_smul_id,
    isBrowder_prodMap_iff, not_and_or]

private def prodAssocEquiv (X Y Z : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z] :
    (X × (Y × Z)) ≃L[ℂ] ((X × Y) × Z) :=
  ContinuousLinearEquiv.equivOfInverse
    (((ContinuousLinearMap.fst ℂ X (Y × Z)).prod
        ((ContinuousLinearMap.fst ℂ Y Z).comp (ContinuousLinearMap.snd ℂ X (Y × Z)))).prod
      ((ContinuousLinearMap.snd ℂ Y Z).comp (ContinuousLinearMap.snd ℂ X (Y × Z))))
    (((ContinuousLinearMap.fst ℂ X Y).comp (ContinuousLinearMap.fst ℂ (X × Y) Z)).prod
      (((ContinuousLinearMap.snd ℂ X Y).comp (ContinuousLinearMap.fst ℂ (X × Y) Z)).prod
        (ContinuousLinearMap.snd ℂ (X × Y) Z)))
    (fun ⟨_, _, _⟩ ↦ rfl) (fun ⟨⟨_, _⟩, _⟩ ↦ rfl)

private lemma conj_prodAssoc_upperTriangularBlock {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (R : Z →L[ℂ] Z) (C : Y →L[ℂ] X) :
    (prodAssocEquiv X Y Z).conjContinuousAlgEquiv
      (upperTriangularBlock A (B.prodMap R) (C.comp (ContinuousLinearMap.fst ℂ Y Z))) =
      (upperTriangularBlock A B C).prodMap R :=
  ContinuousLinearMap.ext fun ⟨⟨_, _⟩, _⟩ ↦ Prod.ext
    (Prod.ext
      (by simp [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply, prodAssocEquiv])
      (by simp [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply, prodAssocEquiv]))
    (by simp [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply, prodAssocEquiv])

/-! ### 2. The Bilateral Unitary Shift $U = M_{C_3}(T, S)$ -/

private def bilateralU : (L2 × L2) →L[ℂ] (L2 × L2) :=
  upperTriangularBlock shiftT shiftS ex5_6_C3

private def bilateralUInv : (L2 × L2) →L[ℂ] (L2 × L2) :=
  (shiftS.comp (ContinuousLinearMap.fst ℂ L2 L2)).prod
    (ex5_6_C3.comp (ContinuousLinearMap.fst ℂ L2 L2) +
      shiftT.comp (ContinuousLinearMap.snd ℂ L2 L2))

private lemma bilateralU_mul_inv : bilateralU * bilateralUInv = 1 := by
  refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
  change bilateralU (shiftS u, ex5_6_C3 u + shiftT v) = (u, v)
  rw [bilateralU, upperTriangularBlock_apply]
  refine Prod.ext ?_ ?_
  · change shiftT (shiftS u) + ex5_6_C3 (ex5_6_C3 u + shiftT v) = u
    have h0 : shiftT v 0 = 0 := by
      have := InnerProductSpace.lpRightShift_pow_apply_of_lt (𝕜 := ℂ) (k := 1) (n := 0) v
        Nat.zero_lt_one
      rwa [pow_one] at this
    rw [map_add, ex5_6_C3_apply (ex5_6_C3 u), ex5_6_C3_apply_zero, ex5_6_C3_apply (shiftT v),
      h0, lp.single_zero, add_zero,
      InnerProductSpace.lpRightShift_lpLeftShift_add_single_zero (𝕜 := ℂ) u]
  · change shiftS (ex5_6_C3 u + shiftT v) = v
    rw [map_add, ex5_6_C3_apply, InnerProductSpace.lpLeftShift_single_zero, zero_add,
      InnerProductSpace.lpLeftShift_lpRightShift]

private lemma bilateralUInv_mul : bilateralUInv * bilateralU = 1 := by
  refine ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ ?_
  change bilateralUInv (bilateralU (x, y)) = (x, y)
  rw [bilateralU, upperTriangularBlock_apply]
  change (shiftS (shiftT x + ex5_6_C3 y),
    ex5_6_C3 (shiftT x + ex5_6_C3 y) + shiftT (shiftS y)) = (x, y)
  refine Prod.ext ?_ ?_
  · change shiftS (shiftT x + ex5_6_C3 y) = x
    rw [map_add, ex5_6_C3_apply, InnerProductSpace.lpLeftShift_single_zero, add_zero,
      InnerProductSpace.lpLeftShift_lpRightShift]
  · change ex5_6_C3 (shiftT x + ex5_6_C3 y) + shiftT (shiftS y) = y
    have h0 : shiftT x 0 = 0 := by
      have := InnerProductSpace.lpRightShift_pow_apply_of_lt (𝕜 := ℂ) (k := 1) (n := 0) x
        Nat.zero_lt_one
      rwa [pow_one] at this
    rw [map_add, ex5_6_C3_apply (shiftT x), h0, lp.single_zero, zero_add,
      ex5_6_C3_apply (ex5_6_C3 y), ex5_6_C3_apply_zero, add_comm,
      InnerProductSpace.lpRightShift_lpLeftShift_add_single_zero (𝕜 := ℂ) y]

private lemma norm_bilateralU_lp2 (p : WithLp 2 (L2 × L2)) :
    ‖(prodWithLp2Equiv L2 L2).symm.conjContinuousAlgEquiv bilateralU p‖ = ‖p‖ := by
  rcases p with ⟨x, y⟩
  have happ : (prodWithLp2Equiv L2 L2).symm.conjContinuousAlgEquiv bilateralU
      (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (shiftT x + ex5_6_C3 y, shiftS y) := by
    simp [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply, bilateralU]
  rw [happ, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  have hfirst : ‖shiftT x + ex5_6_C3 y‖ ^ 2 = ‖x‖ ^ 2 + ‖y 0‖ ^ 2 := by
    have horth : ⟪shiftT x, ex5_6_C3 y⟫_ℂ = 0 := by
      rw [ex5_6_C3_apply, lp.inner_eq_tsum, tsum_eq_single 0]
      · have h0 : shiftT x 0 = 0 := by
          have := InnerProductSpace.lpRightShift_pow_apply_of_lt (𝕜 := ℂ) (k := 1) (n := 0) x
            Nat.zero_lt_one
          rwa [pow_one] at this
        simp [h0]
      · intro n hn; simp [lp.single_apply, hn]
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (shiftT x) (ex5_6_C3 y) horth
    simp_rw [sq]
    rw [hpyth, norm_shiftT, ex5_6_C3_apply, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  have hsecond : ‖y‖ ^ 2 = ‖y 0‖ ^ 2 + ‖shiftS y‖ ^ 2 :=
    InnerProductSpace.norm_sq_eq_norm_zero_sq_add_norm_lpLeftShift_sq y
  change ‖shiftT x + ex5_6_C3 y‖ ^ 2 + ‖shiftS y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2
  linarith

private lemma sphere_subset_derivedSet_sphere :
    Metric.sphere (0 : ℂ) 1 ⊆ derivedSet (Metric.sphere (0 : ℂ) 1) := by
  intro μ hμ
  rw [mem_derivedSet, accPt_iff_frequently_nhdsNE]
  have hμ1 : ‖μ‖ = 1 := by simpa [Metric.mem_sphere] using hμ
  let θ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hθ_pos : ∀ n : ℕ, 0 < θ n := fun n ↦ inv_pos.mpr (by positivity)
  have hθ_le : ∀ n : ℕ, θ n ≤ 1 := fun n ↦
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have htend : Tendsto (fun n : ℕ ↦ Complex.exp ((θ n : ℂ) * Complex.I) * μ)
      atTop (𝓝[≠] μ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
    · have hθ0 : Tendsto θ atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
      have h1 : Tendsto (fun n : ℕ ↦ Complex.exp ((θ n : ℂ) * Complex.I) * μ)
          atTop (𝓝 (Complex.exp (((0 : ℝ) : ℂ) * Complex.I) * μ)) :=
        ((Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp continuous_id).mul continuous_const)).mul
          continuous_const).continuousAt.tendsto.comp hθ0
      simpa using h1
    · rw [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro heq
      have hμne : μ ≠ 0 := by intro h0; rw [h0, norm_zero] at hμ1; norm_num at hμ1
      have hexp1 : Complex.exp ((θ n : ℂ) * Complex.I) = 1 :=
        mul_right_cancel₀ hμne (by simpa using heq)
      rw [Complex.exp_eq_one_iff] at hexp1
      obtain ⟨k, hk⟩ := hexp1
      have hre : θ n = (k : ℝ) * (2 * Real.pi) := by
        have hmulI := congrArg (fun z : ℂ ↦ (z * (-Complex.I)).re) hk
        have hlhs : (((θ n : ℂ) * Complex.I) * (-Complex.I)).re = θ n := by
          rw [mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, mul_one, Complex.ofReal_re]
        have hrhs : (((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) * (-Complex.I)).re =
            (k : ℝ) * (2 * Real.pi) := by
          have hc : ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) * (-Complex.I) =
              (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
            push_cast
            calc (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * -Complex.I
                = (k : ℂ) * (2 * (Real.pi : ℂ)) * (Complex.I * -Complex.I) := by ring
              _ = (k : ℂ) * (2 * (Real.pi : ℂ)) := by
                  rw [mul_neg, Complex.I_mul_I, neg_neg, mul_one]
          rw [hc, Complex.ofReal_re]
        linarith
      have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      have hkpos : (0 : ℝ) < k := by nlinarith [hθ_pos n]
      have hk1 : (1 : ℤ) ≤ k := Int.cast_pos.mp hkpos
      have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      nlinarith [hθ_le n]
  exact htend.frequently ((Eventually.of_forall fun n ↦ by
    rw [Metric.mem_sphere, dist_zero_right, norm_mul, Complex.norm_exp_ofReal_mul_I,
      one_mul, hμ1]).frequently)

private lemma bilateralU_spectra :
    essentialSpec bilateralU = Metric.sphere (0 : ℂ) 1 ∧
      weylSpec bilateralU = Metric.sphere (0 : ℂ) 1 ∧
      browderSpec bilateralU = Metric.sphere (0 : ℂ) 1 ∧
      drazinSpec bilateralU = Metric.sphere (0 : ℂ) 1 ∧
      spec bilateralU = Metric.sphere (0 : ℂ) 1 := by
  let e := (prodWithLp2Equiv L2 L2).symm
  let U2 := e.conjContinuousAlgEquiv bilateralU
  let U2inv := e.conjContinuousAlgEquiv bilateralUInv
  have hmul : U2 * U2inv = 1 := by
    rw [← map_mul, bilateralU_mul_inv, map_one]
  have hmul' : U2inv * U2 = 1 := by
    rw [← map_mul, bilateralUInv_mul, map_one]
  have hU2_unit : IsUnit U2 := ⟨⟨U2, U2inv, hmul, hmul'⟩, rfl⟩
  have hU2_norm : ∀ p, ‖U2 p‖ = ‖p‖ := norm_bilateralU_lp2
  have hU2inv_norm : ∀ p, ‖U2inv p‖ = ‖p‖ := fun p ↦ by
    have h1 := hU2_norm (U2inv p)
    have h2 : U2 (U2inv p) = p := DFunLike.congr_fun hmul p
    rw [h2] at h1
    exact h1.symm
  have hspec_sub : spec bilateralU ⊆ Metric.sphere (0 : ℂ) 1 := by
    rw [← spec_conjContinuousAlgEquiv e bilateralU]
    intro μ hμ
    rw [Metric.mem_sphere, dist_zero_right]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · apply mem_spec_iff.mp hμ
      have hnorm : ‖μ • U2inv‖ < 1 := by
        rw [norm_smul]
        calc ‖μ‖ * ‖U2inv‖ ≤ ‖μ‖ * 1 :=
              mul_le_mul_of_nonneg_left (norm_le_one_of_isometry hU2inv_norm) (norm_nonneg _)
          _ = ‖μ‖ := mul_one _
          _ < 1 := hlt
      have h1 : IsUnit ((1 : WithLp 2 (L2 × L2) →L[ℂ] WithLp 2 (L2 × L2)) - μ • U2inv) :=
        isUnit_one_sub_of_norm_lt_one hnorm
      have hfac : U2 - μ • ContinuousLinearMap.id ℂ (WithLp 2 (L2 × L2)) =
          U2 * (1 - μ • U2inv) := by
        rw [mul_sub, mul_one, mul_smul_comm, hmul]; rfl
      rw [hfac]
      exact hU2_unit.mul h1
    · exact (mem_spec_iff.mp hμ)
        (isUnit_sub_of_norm_le_one (norm_le_one_of_isometry hU2_norm) hgt)
  have hsphere_ess : Metric.sphere (0 : ℂ) 1 ⊆ essentialSpec bilateralU := by
    intro μ hμ
    rw [mem_essentialSpec_iff]
    intro hfred
    rw [bilateralU, upperTriangularBlock_sub_smul_id] at hfred
    have husf := isUpperSemiFredholm_left_of_upperTriangularBlock hfred.isUpperSemiFredholm
    have hT_kato : μ ∈ katoSpec shiftT := by
      have hball_weyl : Metric.ball (0 : ℂ) 1 ⊆ weylSpec shiftT := by
        rw [shiftT_spectra.2.1]; exact Metric.ball_subset_closedBall
      exact sphere_subset_katoSpec_of_weylSpec hball_weyl shiftT_spectra.2.2.2.2.subset hμ
    exact (mem_upperSemiFredholmSpec_iff.mp (katoSpec_subset_upperSemiFredholmSpec shiftT hT_kato))
      husf
  have hess_eq : essentialSpec bilateralU = Metric.sphere (0 : ℂ) 1 :=
    Set.Subset.antisymm
      ((essentialSpec_subset_weylSpec bilateralU).trans
        ((weylSpec_subset_browderSpec bilateralU).trans
          ((browderSpec_subset_spec bilateralU).trans hspec_sub)))
      hsphere_ess
  have hweyl_eq : weylSpec bilateralU = Metric.sphere (0 : ℂ) 1 :=
    Set.Subset.antisymm
      ((weylSpec_subset_browderSpec bilateralU).trans
        ((browderSpec_subset_spec bilateralU).trans hspec_sub))
      (hess_eq ▸ essentialSpec_subset_weylSpec bilateralU)
  have hbrowder_eq : browderSpec bilateralU = Metric.sphere (0 : ℂ) 1 :=
    Set.Subset.antisymm ((browderSpec_subset_spec bilateralU).trans hspec_sub)
      (hweyl_eq ▸ weylSpec_subset_browderSpec bilateralU)
  have hspec_eq : spec bilateralU = Metric.sphere (0 : ℂ) 1 :=
    Set.Subset.antisymm hspec_sub (hbrowder_eq ▸ browderSpec_subset_spec bilateralU)
  have hdrazin_eq : drazinSpec bilateralU = Metric.sphere (0 : ℂ) 1 :=
    Set.Subset.antisymm ((drazinSpec_subset_browderSpec bilateralU).trans hbrowder_eq.subset)
      (sphere_subset_derivedSet_sphere.trans (hspec_eq ▸ acc_spec_subset_drazinSpec bilateralU))
  exact ⟨hess_eq, hweyl_eq, hbrowder_eq, hdrazin_eq, hspec_eq⟩

private lemma zero_finiteDim_spectra (n : ℕ) :
    browderSpec (0 : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) = ∅ ∧
      drazinSpec (0 : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) = ∅ ∧
      (0 < n → spec (0 : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) = {0}) ∧
      (n = 0 → spec (0 : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) = ∅) := by
  have hD : drazinSpec (0 : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) = ∅ :=
    drazinSpec_zero
  have hB : browderSpec (0 : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) = ∅ := by
    ext μ
    simp only [mem_browderSpec_iff, Set.mem_empty_iff_false, iff_false, not_not]
    rw [isBrowder_iff_isFredholm_and_isDrazinInvertible]
    refine ⟨?_, ?_⟩
    · have hclosed : IsClosed
          (((0 : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) -
              μ • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n))).range :
            Set (EuclideanSpace ℂ (Fin n))) :=
        Submodule.isClosed_of_finiteDimensional _
      have hker : FiniteDimensional ℂ
          (((0 : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) -
              μ • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n))).ker) :=
        inferInstance
      have hcoker : (((0 : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) -
              μ • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n))).range).CoFG :=
        inferInstance
      exact (ContinuousLinearMap.isFredholm_iff_isUpperSemiFredholm_and_hasClosedFiniteCoker _).mpr
        ⟨.of_isClosed_range_of_finite_ker _ hclosed hker, .of_cofg_range _ hcoker⟩
    · have hnot : μ ∉ drazinSpec
          (0 : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) := by
        rw [hD]; exact Set.notMem_empty μ
      exact not_not.mp (mt mem_drazinSpec_iff.mpr hnot)
  refine ⟨hB, hD, ?_, ?_⟩
  · intro hn
    refine Set.Subset.antisymm spec_zero_subset ?_
    rw [Set.singleton_subset_iff, mem_spec_iff, zero_smul, sub_zero]
    intro hu
    have hinj := (isUnit_iff_bijective.mp hu).1
    have hv : EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℂ) = 0 := hinj (by simp)
    have h10 := congrArg (fun v : EuclideanSpace ℂ (Fin n) ↦ v ⟨0, hn⟩) hv
    simp at h10
  · intro hn
    subst hn
    ext μ
    simp only [mem_spec_iff, Set.mem_empty_iff_false, iff_false, not_not]
    exact isUnit_of_subsingleton _

private lemma zero_L2_spectra :
    essentialSpec (0 : L2 →L[ℂ] L2) = {0} ∧
      weylSpec (0 : L2 →L[ℂ] L2) = {0} ∧
      browderSpec (0 : L2 →L[ℂ] L2) = {0} ∧
      drazinSpec (0 : L2 →L[ℂ] L2) = ∅ ∧
      spec (0 : L2 →L[ℂ] L2) = {0} := by
  have h0e : (0 : ℂ) ∈ essentialSpec (0 : L2 →L[ℂ] L2) :=
    katoSpec_subset_essentialSpec _ zero_mem_katoSpec_zero_L2
  have hess : essentialSpec (0 : L2 →L[ℂ] L2) = {0} :=
    Set.Subset.antisymm
      ((essentialSpec_subset_weylSpec _).trans
        ((weylSpec_subset_browderSpec _).trans
          ((browderSpec_subset_spec _).trans spec_zero_subset)))
      (Set.singleton_subset_iff.mpr h0e)
  have hweyl : weylSpec (0 : L2 →L[ℂ] L2) = {0} :=
    Set.Subset.antisymm
      ((weylSpec_subset_browderSpec _).trans ((browderSpec_subset_spec _).trans spec_zero_subset))
      (hess ▸ essentialSpec_subset_weylSpec _)
  have hbrowder : browderSpec (0 : L2 →L[ℂ] L2) = {0} :=
    Set.Subset.antisymm ((browderSpec_subset_spec _).trans spec_zero_subset)
      (hweyl ▸ weylSpec_subset_browderSpec _)
  have hspec : spec (0 : L2 →L[ℂ] L2) = {0} :=
    Set.Subset.antisymm spec_zero_subset (hbrowder ▸ browderSpec_subset_spec _)
  exact ⟨hess, hweyl, hbrowder, drazinSpec_zero, hspec⟩

/-! ### 3. Example 5.6 and Zero-Dimensional Erratum -/

/-- Zero-dimensional boundary counterexample to Example 5.6(i): when $n = 0$, the space
$X_0 = \mathbb{C}^0$ is trivial, so $0 \notin \sigma(0_{X_0})$ and both filling-in-hole defect sets
equal the open unit disc, violating $W_\sigma(A, B, C) \neq W_{\sigma_b}(A, B, C)$. -/
theorem example5_6_i_zero_dim_erratum :
    let X0 := EuclideanSpace ℂ (Fin 0)
    let A : L2 →L[ℂ] L2 := InnerProductSpace.lpRightShift ℂ ℂ
    let B : (L2 × X0) →L[ℂ] (L2 × X0) := (InnerProductSpace.lpLeftShift ℂ ℂ).prodMap 0
    let C : (L2 × X0) →L[ℂ] L2 := ex5_6_C3.comp (ContinuousLinearMap.fst ℂ L2 X0)
    let M := upperTriangularBlock A B C
    fillingDefect (spec A) (spec B) (spec M) = Metric.ball (0 : ℂ) 1 ∧
      fillingDefect (browderSpec A) (browderSpec B) (browderSpec M) = Metric.ball (0 : ℂ) 1 ∧
      fillingDefect (spec A) (spec B) (spec M) =
        fillingDefect (browderSpec A) (browderSpec B) (browderSpec M) := by
  intro X0 A B C M
  have hU_def : upperTriangularBlock shiftT shiftS ex5_6_C3 = bilateralU := rfl
  have hconj := conj_prodAssoc_upperTriangularBlock shiftT shiftS (0 : X0 →L[ℂ] X0) ex5_6_C3
  have hspecM : spec M = Metric.sphere (0 : ℂ) 1 := by
    rw [← spec_conjContinuousAlgEquiv (prodAssocEquiv L2 L2 X0) M, hconj, spec_prodMap, hU_def,
      bilateralU_spectra.2.2.2.2, (zero_finiteDim_spectra 0).2.2.2 rfl, Set.union_empty]
  have hbrowderM : browderSpec M = Metric.sphere (0 : ℂ) 1 := by
    rw [← browderSpec_conjContinuousAlgEquiv (prodAssocEquiv L2 L2 X0) M, hconj,
      browderSpec_prodMap, hU_def, bilateralU_spectra.2.2.1, (zero_finiteDim_spectra 0).1,
      Set.union_empty]
  have hspecB : spec B = Metric.closedBall (0 : ℂ) 1 := by
    rw [spec_prodMap, shiftS_spectra.2.2.2.2, (zero_finiteDim_spectra 0).2.2.2 rfl, Set.union_empty]
  have hbrowderB : browderSpec B = Metric.closedBall (0 : ℂ) 1 := by
    rw [browderSpec_prodMap, shiftS_spectra.2.2.1, (zero_finiteDim_spectra 0).1, Set.union_empty]
  have hdiff : Metric.closedBall (0 : ℂ) 1 \ Metric.sphere (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
    ext μ; simp only [Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_sphere, Metric.mem_ball]
    constructor
    · rintro ⟨hle, hne⟩; exact lt_of_le_of_ne hle hne
    · intro hlt; exact ⟨hlt.le, ne_of_lt hlt⟩
  have h1 : fillingDefect (spec A) (spec B) (spec M) = Metric.ball (0 : ℂ) 1 := by
    rw [fillingDefect_def, shiftT_spectra.2.2.2.2, hspecB, Set.union_self, hspecM, hdiff]
  have h2 : fillingDefect (browderSpec A) (browderSpec B) (browderSpec M) =
      Metric.ball (0 : ℂ) 1 := by
    rw [fillingDefect_def, shiftT_spectra.2.2.1, hbrowderB, Set.union_self, hbrowderM, hdiff]
  exact ⟨h1, h2, h1.trans h2.symm⟩

/-- Strict inclusion $W_\sigma(A, B, C) \subsetneq W_{\sigma_b}(A, B, C)$ for any positive finite
dimension $n > 0$. -/
theorem example5_6_i (n : ℕ) (hn : 0 < n) :
    let Xn := EuclideanSpace ℂ (Fin n)
    let A : L2 →L[ℂ] L2 := InnerProductSpace.lpRightShift ℂ ℂ
    let B : (L2 × Xn) →L[ℂ] (L2 × Xn) := (InnerProductSpace.lpLeftShift ℂ ℂ).prodMap 0
    let C : (L2 × Xn) →L[ℂ] L2 := ex5_6_C3.comp (ContinuousLinearMap.fst ℂ L2 Xn)
    let M := upperTriangularBlock A B C
    fillingDefect (spec A) (spec B) (spec M) = {μ : ℂ | 0 < ‖μ‖ ∧ ‖μ‖ < 1} ∧
      fillingDefect (browderSpec A) (browderSpec B) (browderSpec M) = {μ : ℂ | ‖μ‖ < 1} ∧
      fillingDefect (spec A) (spec B) (spec M) ≠
        fillingDefect (browderSpec A) (browderSpec B) (browderSpec M) := by
  intro Xn A B C M
  have hU_def : upperTriangularBlock shiftT shiftS ex5_6_C3 = bilateralU := rfl
  have hconj := conj_prodAssoc_upperTriangularBlock shiftT shiftS (0 : Xn →L[ℂ] Xn) ex5_6_C3
  have hspecM : spec M = Metric.sphere (0 : ℂ) 1 ∪ {0} := by
    rw [← spec_conjContinuousAlgEquiv (prodAssocEquiv L2 L2 Xn) M, hconj, spec_prodMap, hU_def,
      bilateralU_spectra.2.2.2.2, (zero_finiteDim_spectra n).2.2.1 hn]
  have hbrowderM : browderSpec M = Metric.sphere (0 : ℂ) 1 := by
    rw [← browderSpec_conjContinuousAlgEquiv (prodAssocEquiv L2 L2 Xn) M, hconj,
      browderSpec_prodMap, hU_def, bilateralU_spectra.2.2.1, (zero_finiteDim_spectra n).1,
      Set.union_empty]
  have hspecB : spec B = Metric.closedBall (0 : ℂ) 1 := by
    rw [spec_prodMap, shiftS_spectra.2.2.2.2, (zero_finiteDim_spectra n).2.2.1 hn,
      Set.union_eq_left.mpr (by simp [Metric.mem_closedBall])]
  have hbrowderB : browderSpec B = Metric.closedBall (0 : ℂ) 1 := by
    rw [browderSpec_prodMap, shiftS_spectra.2.2.1, (zero_finiteDim_spectra n).1, Set.union_empty]
  have h1 : fillingDefect (spec A) (spec B) (spec M) = {μ : ℂ | 0 < ‖μ‖ ∧ ‖μ‖ < 1} := by
    rw [fillingDefect_def, shiftT_spectra.2.2.2.2, hspecB, Set.union_self, hspecM]
    ext μ
    simp only [Set.mem_sdiff, Metric.mem_closedBall, dist_zero_right, Set.mem_union,
      Metric.mem_sphere, Set.mem_singleton_iff, Set.mem_ofPred_eq, not_or]
    constructor
    · rintro ⟨hle, hne1, hne0⟩
      exact ⟨norm_pos_iff.mpr hne0, lt_of_le_of_ne hle hne1⟩
    · rintro ⟨hpos, hlt⟩
      exact ⟨hlt.le, ne_of_lt hlt, norm_pos_iff.mp hpos⟩
  have h2 : fillingDefect (browderSpec A) (browderSpec B) (browderSpec M) = {μ : ℂ | ‖μ‖ < 1} := by
    rw [fillingDefect_def, shiftT_spectra.2.2.1, hbrowderB, Set.union_self, hbrowderM]
    ext μ
    simp only [Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_sphere, dist_zero_right,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle hne, fun hlt ↦ ⟨hlt.le, ne_of_lt hlt⟩⟩
  have hne : fillingDefect (spec A) (spec B) (spec M) ≠
      fillingDefect (browderSpec A) (browderSpec B) (browderSpec M) := by
    rw [h1, h2]
    intro heq
    have h0 : (0 : ℂ) ∈ {μ : ℂ | 0 < ‖μ‖ ∧ ‖μ‖ < 1} := by
      rw [heq]; simp
    simp at h0
  exact ⟨h1, h2, hne⟩

/-- Strict inclusion $W_{\sigma_b}(A, B, C) \subsetneq W_{\sigma_D}(A, B, C)$ on $\ell^2$. -/
theorem example5_6_ii :
    let A : L2 →L[ℂ] L2 := InnerProductSpace.lpRightShift ℂ ℂ
    let B : (L2 × L2) →L[ℂ] (L2 × L2) := (InnerProductSpace.lpLeftShift ℂ ℂ).prodMap 0
    let C : (L2 × L2) →L[ℂ] L2 := ex5_6_C3.comp (ContinuousLinearMap.fst ℂ L2 L2)
    let M := upperTriangularBlock A B C
    fillingDefect (browderSpec A) (browderSpec B) (browderSpec M) =
        {μ : ℂ | 0 < ‖μ‖ ∧ ‖μ‖ < 1} ∧
      fillingDefect (drazinSpec A) (drazinSpec B) (drazinSpec M) = {μ : ℂ | ‖μ‖ < 1} ∧
      fillingDefect (browderSpec A) (browderSpec B) (browderSpec M) ≠
        fillingDefect (drazinSpec A) (drazinSpec B) (drazinSpec M) := by
  intro A B C M
  have hU_def : upperTriangularBlock shiftT shiftS ex5_6_C3 = bilateralU := rfl
  have hconj := conj_prodAssoc_upperTriangularBlock shiftT shiftS (0 : L2 →L[ℂ] L2) ex5_6_C3
  have hbrowderM : browderSpec M = Metric.sphere (0 : ℂ) 1 ∪ {0} := by
    rw [← browderSpec_conjContinuousAlgEquiv (prodAssocEquiv L2 L2 L2) M, hconj,
      browderSpec_prodMap, hU_def, bilateralU_spectra.2.2.1, zero_L2_spectra.2.2.1]
  have hdrazinM : drazinSpec M = Metric.sphere (0 : ℂ) 1 := by
    rw [← drazinSpec_conjContinuousAlgEquiv (prodAssocEquiv L2 L2 L2) M, hconj,
      drazinSpec_prodMap, hU_def, bilateralU_spectra.2.2.2.1, zero_L2_spectra.2.2.2.1,
      Set.union_empty]
  have hbrowderB : browderSpec B = Metric.closedBall (0 : ℂ) 1 := by
    rw [browderSpec_prodMap, shiftS_spectra.2.2.1, zero_L2_spectra.2.2.1,
      Set.union_eq_left.mpr (by simp [Metric.mem_closedBall])]
  have hdrazinB : drazinSpec B = Metric.closedBall (0 : ℂ) 1 := by
    rw [drazinSpec_prodMap, shiftS_spectra.2.2.2.1, zero_L2_spectra.2.2.2.1, Set.union_empty]
  have h1 : fillingDefect (browderSpec A) (browderSpec B) (browderSpec M) =
      {μ : ℂ | 0 < ‖μ‖ ∧ ‖μ‖ < 1} := by
    rw [fillingDefect_def, shiftT_spectra.2.2.1, hbrowderB, Set.union_self, hbrowderM]
    ext μ
    simp only [Set.mem_sdiff, Metric.mem_closedBall, dist_zero_right, Set.mem_union,
      Metric.mem_sphere, Set.mem_singleton_iff, Set.mem_ofPred_eq, not_or]
    constructor
    · rintro ⟨hle, hne1, hne0⟩
      exact ⟨norm_pos_iff.mpr hne0, lt_of_le_of_ne hle hne1⟩
    · rintro ⟨hpos, hlt⟩
      exact ⟨hlt.le, ne_of_lt hlt, norm_pos_iff.mp hpos⟩
  have h2 : fillingDefect (drazinSpec A) (drazinSpec B) (drazinSpec M) = {μ : ℂ | ‖μ‖ < 1} := by
    rw [fillingDefect_def, shiftT_spectra.2.2.2.1, hdrazinB, Set.union_self, hdrazinM]
    ext μ
    simp only [Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_sphere, dist_zero_right,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle hne, fun hlt ↦ ⟨hlt.le, ne_of_lt hlt⟩⟩
  have hne : fillingDefect (browderSpec A) (browderSpec B) (browderSpec M) ≠
      fillingDefect (drazinSpec A) (drazinSpec B) (drazinSpec M) := by
    rw [h1, h2]
    intro heq
    have h0 : (0 : ℂ) ∈ {μ : ℂ | 0 < ‖μ‖ ∧ ‖μ‖ < 1} := by
      rw [heq]; simp
    simp at h0
  exact ⟨h1, h2, hne⟩

/-- Strict inclusion $W_{\sigma_b}(T, S, 0) \subsetneq W_{\sigma_w}(T, S, 0)$ for the unilateral
shifts $T$ and $S$ with zero corner. -/
theorem example5_6_iii :
    let A : L2 →L[ℂ] L2 := InnerProductSpace.lpRightShift ℂ ℂ
    let B : L2 →L[ℂ] L2 := InnerProductSpace.lpLeftShift ℂ ℂ
    let M := upperTriangularBlock A B 0
    fillingDefect (browderSpec A) (browderSpec B) (browderSpec M) = ∅ ∧
      fillingDefect (weylSpec A) (weylSpec B) (weylSpec M) = {μ : ℂ | ‖μ‖ < 1} ∧
      fillingDefect (browderSpec A) (browderSpec B) (browderSpec M) ≠
        fillingDefect (weylSpec A) (weylSpec B) (weylSpec M) := by
  intro A B M
  have hM : M = shiftT.prodMap shiftS := upperTriangularBlock_zero_corner shiftT shiftS
  have hbrowderM : browderSpec M = Metric.closedBall (0 : ℂ) 1 := by
    rw [hM, browderSpec_prodMap, shiftT_spectra.2.2.1, shiftS_spectra.2.2.1, Set.union_self]
  have hweylM : weylSpec M = Metric.sphere (0 : ℂ) 1 := by
    refine Set.Subset.antisymm ?_ ?_
    · intro μ hμ
      rw [Metric.mem_sphere, dist_zero_right]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · apply mem_weylSpec_iff.mp hμ
        rw [hM, prodMap_sub_smul_id]
        obtain ⟨hfredT, hindT⟩ := shiftT_sub_isFredholm_and_index hlt
        obtain ⟨hfredS, hindS⟩ := shiftS_sub_isFredholm_and_index hlt
        have hfred : ((shiftT - μ • ContinuousLinearMap.id ℂ L2).prodMap
            (shiftS - μ • ContinuousLinearMap.id ℂ L2)).IsFredholm :=
          (isFredholm_prodMap_iff' _ _).mpr ⟨hfredT, hfredS⟩
        have hind : ((shiftT - μ • ContinuousLinearMap.id ℂ L2).prodMap
            (shiftS - μ • ContinuousLinearMap.id ℂ L2)).index = 0 := by
          rw [← upperTriangularBlock_zero_corner, index_upperTriangularBlock hfredT hfredS 0,
            hindT, hindS]
          norm_num
        exact ContinuousLinearMap.isWeyl_iff.mpr ⟨hfred, hind⟩
      · have hnot : μ ∉ browderSpec M := by
          rw [hbrowderM, Metric.mem_closedBall, dist_zero_right]; linarith
        exact hnot (weylSpec_subset_browderSpec M hμ)
    · have hessM : essentialSpec M = Metric.sphere (0 : ℂ) 1 := by
        rw [hM, essentialSpec_prodMap, shiftT_spectra.1, shiftS_spectra.1, Set.union_self]
      rw [← hessM]
      exact essentialSpec_subset_weylSpec M
  have h1 : fillingDefect (browderSpec A) (browderSpec B) (browderSpec M) = ∅ := by
    rw [fillingDefect_def, shiftT_spectra.2.2.1, shiftS_spectra.2.2.1, Set.union_self, hbrowderM,
      Set.sdiff_self]
  have h2 : fillingDefect (weylSpec A) (weylSpec B) (weylSpec M) = {μ : ℂ | ‖μ‖ < 1} := by
    rw [fillingDefect_def, shiftT_spectra.2.1, shiftS_spectra.2.1, Set.union_self, hweylM]
    ext μ
    simp only [Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_sphere, dist_zero_right,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle hne, fun hlt ↦ ⟨hlt.le, ne_of_lt hlt⟩⟩
  have hne : fillingDefect (browderSpec A) (browderSpec B) (browderSpec M) ≠
      fillingDefect (weylSpec A) (weylSpec B) (weylSpec M) := by
    rw [h1, h2]
    intro heq
    have h0 : (0 : ℂ) ∈ (∅ : Set ℂ) := by rw [heq]; simp
    exact Set.notMem_empty _ h0
  exact ⟨h1, h2, hne⟩

/-! ### 4. Example 5.7: Non-Inclusion Relations among $W_{\sigma_e}$, $W_{\sigma_w}$, and
$W_{\sigma_D}$ -/

/-- Orthogonal projection $C_1$ onto the even-indexed coordinates (0-based) of $\ell^2$:
$(x_0, x_1, x_2, \dots) \mapsto (x_0, 0, x_2, 0, \dots)$. -/
def ex5_7_C1 : L2 →L[ℂ] L2 :=
  evenSlotIsometry.comp (evenSlotIsometry†)

theorem ex5_7_C1_def : ex5_7_C1 = evenSlotIsometry.comp (evenSlotIsometry†) := by rfl

@[simp] theorem ex5_7_C1_apply_even (x : L2) (k : ℕ) : ex5_7_C1 x (2 * k) = x (2 * k) := by
  rw [ex5_7_C1_def, comp_apply, evenSlotIsometry_apply_even, oddExtractShift_apply]

@[simp] theorem ex5_7_C1_apply_odd (x : L2) (k : ℕ) : ex5_7_C1 x (2 * k + 1) = 0 := by
  rw [ex5_7_C1_def, comp_apply, evenSlotIsometry_apply_odd]

/-- Shifted even-coordinate operator $C_2$ on $\ell^2$:
$(x_0, x_1, x_2, \dots) \mapsto (0, 0, x_0, 0, x_2, 0, \dots)$. -/
def ex5_7_C2 : L2 →L[ℂ] L2 :=
  (lpInject (fun k : ℕ ↦ 2 * k + 2) (fun _ _ h ↦ by dsimp at h; omega)).comp (evenSlotIsometry†)

theorem ex5_7_C2_def :
    ex5_7_C2 =
      (lpInject (fun k : ℕ ↦ 2 * k + 2) (fun _ _ h ↦ by dsimp at h; omega)).comp
        (evenSlotIsometry†) := by
  rfl

@[simp] theorem ex5_7_C2_apply_zero (x : L2) : ex5_7_C2 x 0 = 0 := by
  rw [ex5_7_C2_def, comp_apply]
  exact lpInject_apply_not_mem (fun k : ℕ ↦ 2 * k + 2) (fun _ _ h ↦ by dsimp at h; omega) _
    (fun _ ↦ by dsimp; omega)

@[simp] theorem ex5_7_C2_apply_one (x : L2) : ex5_7_C2 x 1 = 0 := by
  rw [ex5_7_C2_def, comp_apply]
  exact lpInject_apply_not_mem (fun k : ℕ ↦ 2 * k + 2) (fun _ _ h ↦ by dsimp at h; omega) _
    (fun _ ↦ by dsimp; omega)

@[simp] theorem ex5_7_C2_apply_even_succ (x : L2) (k : ℕ) :
    ex5_7_C2 x (2 * k + 2) = x (2 * k) := by
  rw [ex5_7_C2_def, comp_apply,
    lpInject_apply_image (fun j : ℕ ↦ 2 * j + 2) (fun _ _ h ↦ by dsimp at h; omega),
    oddExtractShift_apply]

@[simp] theorem ex5_7_C2_apply_odd_succ (x : L2) (k : ℕ) : ex5_7_C2 x (2 * k + 3) = 0 := by
  rw [ex5_7_C2_def, comp_apply]
  exact lpInject_apply_not_mem (fun j : ℕ ↦ 2 * j + 2) (fun _ _ h ↦ by dsimp at h; omega) _
    (fun _ ↦ by dsimp; omega)

private lemma zero_mem_essentialSpec_oddSlotIsometry :
    (0 : ℂ) ∈ essentialSpec oddSlotIsometry := by
  rw [mem_essentialSpec_iff, zero_smul, sub_zero]
  intro hfred
  exact not_cofg_oddSlotIsometry hfred.isLowerSemiFredholm.finite_coker

private lemma isUnit_block_T1_S1_C1 :
    IsUnit (upperTriangularBlock oddSlotIsometry evenExtractShift ex5_7_C1) := by
  let U1 := upperTriangularBlock oddSlotIsometry evenExtractShift ex5_7_C1
  let U1inv : (L2 × L2) →L[ℂ] (L2 × L2) :=
    (evenExtractShift.comp (ContinuousLinearMap.fst ℂ L2 L2)).prod
      (ex5_7_C1.comp (ContinuousLinearMap.fst ℂ L2 L2) +
        oddSlotIsometry.comp (ContinuousLinearMap.snd ℂ L2 L2))
  refine ⟨⟨U1, U1inv, ?_, ?_⟩, rfl⟩
  · refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
    change U1 (evenExtractShift u, ex5_7_C1 u + oddSlotIsometry v) = (u, v)
    rw [upperTriangularBlock_apply]
    refine Prod.ext ?_ ?_
    · ext n
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [← two_mul]; simp
      · simp
    · ext k; simp
  · refine ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ ?_
    change U1inv (U1 (x, y)) = (x, y)
    rw [upperTriangularBlock_apply]
    change (evenExtractShift (oddSlotIsometry x + ex5_7_C1 y),
      ex5_7_C1 (oddSlotIsometry x + ex5_7_C1 y) + oddSlotIsometry (evenExtractShift y)) = (x, y)
    refine Prod.ext ?_ ?_
    · ext k; simp
    · ext n
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [← two_mul]; simp
      · simp

private lemma block_T1_S1_C2_isFredholm_and_index :
    let M := upperTriangularBlock oddSlotIsometry evenExtractShift ex5_7_C2
    M.IsFredholm ∧ M.index = -1 := by
  intro M
  have hinj : Function.Injective M := by
    intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
    have hsub : M (x₁ - x₂, y₁ - y₂) = 0 := by
      change M ((x₁, y₁) - (x₂, y₂)) = 0
      rw [map_sub, h, sub_self]
    have h1 : oddSlotIsometry (x₁ - x₂) + ex5_7_C2 (y₁ - y₂) = 0 := by
      simpa [M] using congrArg Prod.fst hsub
    have h2 : evenExtractShift (y₁ - y₂) = 0 := by
      simpa [M] using congrArg Prod.snd hsub
    have hy_odd : ∀ k : ℕ, (y₁ - y₂) (2 * k + 1) = 0 := fun k ↦ by
      have hk := congrArg (fun z : L2 ↦ z k) h2
      simpa using hk
    have hx : x₁ - x₂ = 0 := by
      ext k
      have hk := congrArg (fun z : L2 ↦ z (2 * k + 1)) h1
      simp only [lp.coeFn_add, Pi.add_apply, lp.coeFn_zero, Pi.zero_apply,
        oddSlotIsometry_apply_odd] at hk
      rcases k with _ | k
      · simpa using hk
      · have h2k : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
        rw [h2k, ex5_7_C2_apply_odd_succ, add_zero] at hk
        exact hk
    have hy_even : ∀ k : ℕ, (y₁ - y₂) (2 * k) = 0 := fun k ↦ by
      have hk := congrArg (fun z : L2 ↦ z (2 * k + 2)) h1
      have h2k : 2 * k + 2 = 2 * (k + 1) := by omega
      simp only [lp.coeFn_add, Pi.add_apply, lp.coeFn_zero, Pi.zero_apply] at hk
      rw [ex5_7_C2_apply_even_succ, h2k, oddSlotIsometry_apply_even, zero_add] at hk
      exact hk
    have hy : y₁ - y₂ = 0 := by
      ext n
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [← two_mul]; exact hy_even k
      · exact hy_odd k
    exact Prod.ext (sub_eq_zero.mp hx) (sub_eq_zero.mp hy)
  let ev0 : (L2 × L2) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun p ↦ p.1 0
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp }
      1 fun p ↦ by
        rw [one_mul]
        exact (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) p.1 0).trans
          (le_max_left ‖p.1‖ ‖p.2‖)
  have hker_ev0 : ev0.ker = M.range := by
    ext ⟨u, v⟩
    constructor
    · intro hu0
      change u 0 = 0 at hu0
      let x : L2 := evenExtractShift u
      let y : L2 := evenSlotIsometry (shiftS ((evenSlotIsometry†) u)) + oddSlotIsometry v
      refine ⟨(x, y), ?_⟩
      change M (x, y) = (u, v)
      rw [upperTriangularBlock_apply]
      apply Prod.ext
      · ext n
        simp only [lp.coeFn_add, Pi.add_apply]
        rcases n with _ | n
        · have h00 : oddSlotIsometry x 0 = 0 := oddSlotIsometry_apply_even x 0
          simp [h00, hu0]
        · rcases Nat.even_or_odd (n + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
          · rcases k with _ | k
            · omega
            · have hne : n + 1 = 2 * k + 2 := by omega
              rw [hne]
              have h2k : 2 * k + 2 = 2 * (k + 1) := by omega
              rw [ex5_7_C2_apply_even_succ, h2k, oddSlotIsometry_apply_even, zero_add]
              simp only [y, lp.coeFn_add, Pi.add_apply, evenSlotIsometry_apply_even,
                oddSlotIsometry_apply_even, add_zero, InnerProductSpace.lpLeftShift_apply,
                oddExtractShift_apply]
          · rw [hk, oddSlotIsometry_apply_odd]
            rcases k with _ | k
            · simp [x]
            · have h2k : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
              rw [h2k, ex5_7_C2_apply_odd_succ, add_zero]
              simp [x, h2k]
      · ext k
        simp [y]
    · rintro ⟨⟨x, y⟩, hxy⟩
      change u 0 = 0
      have h0 := congrArg (fun p : L2 × L2 ↦ p.1 0) hxy
      have h00 : oddSlotIsometry x 0 = 0 := oddSlotIsometry_apply_even x 0
      simpa [M, h00] using h0.symm
  have hclosed : IsClosed (M.range : Set (L2 × L2)) := by
    rw [← hker_ev0]
    exact isClosed_singleton.preimage ev0.continuous
  have hsurj_ev0 : Function.Surjective ev0.toLinearMap := fun c ↦
    ⟨(lp.single 2 0 c, 0), by change (lp.single 2 0 c : L2) 0 = c; simp⟩
  let qEquiv : ((L2 × L2) ⧸ M.range) ≃ₗ[ℂ] ℂ :=
    (Submodule.quotEquivOfEq M.range (LinearMap.ker ev0.toLinearMap) hker_ev0.symm).trans
      (ev0.toLinearMap.quotKerEquivOfSurjective hsurj_ev0)
  have hcofg : M.range.CoFG := by
    change FiniteDimensional ℂ ((L2 × L2) ⧸ M.range)
    exact qEquiv.symm.finiteDimensional
  have hfin_ker : FiniteDimensional ℂ M.ker := by
    rw [LinearMap.ker_eq_bot.mpr hinj]; infer_instance
  have hfred : M.IsFredholm :=
    (ContinuousLinearMap.isFredholm_iff_isUpperSemiFredholm_and_hasClosedFiniteCoker M).mpr
      ⟨.of_isClosed_range_of_finite_ker M hclosed hfin_ker, .of_cofg_range M hcofg⟩
  have hfinrank : Module.finrank ℂ ((L2 × L2) ⧸ M.range) = 1 := by
    rw [qEquiv.finrank_eq, Module.finrank_self]
  have hind : M.index = -1 := by
    rw [ContinuousLinearMap.index_of_injective M hinj, hfinrank]
    norm_num
  exact ⟨hfred, hind⟩

/-- Non-inclusion $W_{\sigma_w}(T, S, C_3) \not\subseteq W_{\sigma_e}(T, S, C_3)$. -/
theorem example5_7_i :
    let A : L2 →L[ℂ] L2 := InnerProductSpace.lpRightShift ℂ ℂ
    let B : L2 →L[ℂ] L2 := InnerProductSpace.lpLeftShift ℂ ℂ
    let C : L2 →L[ℂ] L2 := ex5_6_C3
    let M := upperTriangularBlock A B C
    ¬ (fillingDefect (weylSpec A) (weylSpec B) (weylSpec M) ⊆
        fillingDefect (essentialSpec A) (essentialSpec B) (essentialSpec M)) := by
  intro A B C M hsub
  have hM : M = bilateralU := rfl
  have h0w : (0 : ℂ) ∈ fillingDefect (weylSpec A) (weylSpec B) (weylSpec M) := by
    rw [mem_fillingDefect_iff, hM, shiftT_spectra.2.1, shiftS_spectra.2.1, bilateralU_spectra.2.1]
    simp [Metric.mem_closedBall]
  have h0e := hsub h0w
  rw [mem_fillingDefect_iff, shiftT_spectra.1, shiftS_spectra.1] at h0e
  simp at h0e

/-- Non-inclusion $W_{\sigma_w}(T, S, 0) \not\subseteq W_{\sigma_D}(T, S, 0)$. -/
theorem example5_7_ii :
    let A : L2 →L[ℂ] L2 := InnerProductSpace.lpRightShift ℂ ℂ
    let B : L2 →L[ℂ] L2 := InnerProductSpace.lpLeftShift ℂ ℂ
    let M := upperTriangularBlock A B 0
    ¬ (fillingDefect (weylSpec A) (weylSpec B) (weylSpec M) ⊆
        fillingDefect (drazinSpec A) (drazinSpec B) (drazinSpec M)) := by
  intro A B M hsub
  have h0w : (0 : ℂ) ∈ fillingDefect (weylSpec A) (weylSpec B) (weylSpec M) := by
    rw [example5_6_iii.2.1]; simp
  have h0D := hsub h0w
  rw [mem_fillingDefect_iff] at h0D
  apply h0D.2
  dsimp only [M]
  rw [upperTriangularBlock_zero_corner, drazinSpec_prodMap, shiftT_spectra.2.2.2.1]
  exact Or.inl (by simp [Metric.mem_closedBall])

/-- Non-inclusion $W_{\sigma_e}(A, B, C) \not\subseteq W_{\sigma_D}(A, B, C)$ for
$A = T_1$, $B = S_1 \oplus S$, and $C = (C_1, 0)$. -/
theorem example5_7_iii :
    let A : L2 →L[ℂ] L2 := oddSlotIsometry
    let B : (L2 × L2) →L[ℂ] (L2 × L2) :=
      evenExtractShift.prodMap (InnerProductSpace.lpLeftShift ℂ ℂ)
    let C : (L2 × L2) →L[ℂ] L2 := ex5_7_C1.comp (ContinuousLinearMap.fst ℂ L2 L2)
    let M := upperTriangularBlock A B C
    ¬ (fillingDefect (essentialSpec A) (essentialSpec B) (essentialSpec M) ⊆
        fillingDefect (drazinSpec A) (drazinSpec B) (drazinSpec M)) := by
  intro A B C M hsub
  have hconj := conj_prodAssoc_upperTriangularBlock oddSlotIsometry evenExtractShift shiftS ex5_7_C1
  have h0e : (0 : ℂ) ∈ fillingDefect (essentialSpec A) (essentialSpec B) (essentialSpec M) := by
    rw [mem_fillingDefect_iff]
    refine ⟨Or.inl zero_mem_essentialSpec_oddSlotIsometry, ?_⟩
    rw [← essentialSpec_conjContinuousAlgEquiv (prodAssocEquiv L2 L2 L2) M, hconj,
      essentialSpec_prodMap]
    rintro (hU | hS)
    · rw [mem_essentialSpec_iff, zero_smul, sub_zero] at hU
      exact hU isUnit_block_T1_S1_C1.isBrowder.isFredholm
    · rw [shiftS_spectra.1] at hS
      simp at hS
  have h0D := hsub h0e
  rw [mem_fillingDefect_iff] at h0D
  apply h0D.2
  rw [← drazinSpec_conjContinuousAlgEquiv (prodAssocEquiv L2 L2 L2) M, hconj,
    drazinSpec_prodMap, shiftS_spectra.2.2.2.1]
  exact Or.inr (by simp [Metric.mem_closedBall])

/-- Non-inclusion $W_{\sigma_e}(T_1, S_1, C_2) \not\subseteq W_{\sigma_w}(T_1, S_1, C_2)$. -/
theorem example5_7_iv :
    let A : L2 →L[ℂ] L2 := oddSlotIsometry
    let B : L2 →L[ℂ] L2 := evenExtractShift
    let C : L2 →L[ℂ] L2 := ex5_7_C2
    let M := upperTriangularBlock A B C
    ¬ (fillingDefect (essentialSpec A) (essentialSpec B) (essentialSpec M) ⊆
        fillingDefect (weylSpec A) (weylSpec B) (weylSpec M)) := by
  intro A B C M hsub
  obtain ⟨hfred, hind⟩ := block_T1_S1_C2_isFredholm_and_index
  have h0e : (0 : ℂ) ∈ fillingDefect (essentialSpec A) (essentialSpec B) (essentialSpec M) := by
    rw [mem_fillingDefect_iff]
    refine ⟨Or.inl zero_mem_essentialSpec_oddSlotIsometry, ?_⟩
    rw [mem_essentialSpec_iff, zero_smul, sub_zero]
    exact not_not.mpr hfred
  have h0w := hsub h0e
  rw [mem_fillingDefect_iff] at h0w
  apply h0w.2
  rw [mem_weylSpec_iff, zero_smul, sub_zero]
  intro hw
  have h0 := hw.index_eq_zero
  dsimp only [M, A, B, C] at h0
  omega

/-- Non-inclusions $W_{\sigma_D}(A, B, C) \not\subseteq W_{\sigma_e}(A, B, C)$ and
$W_{\sigma_D}(A, B, C) \not\subseteq W_{\sigma_w}(A, B, C)$ for $A = T$, $B = S \oplus 0$,
and $C = (C_3, 0)$. -/
theorem example5_7_v :
    let A : L2 →L[ℂ] L2 := InnerProductSpace.lpRightShift ℂ ℂ
    let B : (L2 × L2) →L[ℂ] (L2 × L2) := (InnerProductSpace.lpLeftShift ℂ ℂ).prodMap 0
    let C : (L2 × L2) →L[ℂ] L2 := ex5_6_C3.comp (ContinuousLinearMap.fst ℂ L2 L2)
    let M := upperTriangularBlock A B C
    ¬ (fillingDefect (drazinSpec A) (drazinSpec B) (drazinSpec M) ⊆
        fillingDefect (essentialSpec A) (essentialSpec B) (essentialSpec M)) ∧
      ¬ (fillingDefect (drazinSpec A) (drazinSpec B) (drazinSpec M) ⊆
        fillingDefect (weylSpec A) (weylSpec B) (weylSpec M)) := by
  intro A B C M
  have hconj := conj_prodAssoc_upperTriangularBlock shiftT shiftS (0 : L2 →L[ℂ] L2) ex5_6_C3
  have h0D : (0 : ℂ) ∈ fillingDefect (drazinSpec A) (drazinSpec B) (drazinSpec M) := by
    rw [example5_6_ii.2.1]; simp
  have h0eM : (0 : ℂ) ∈ essentialSpec M := by
    rw [← essentialSpec_conjContinuousAlgEquiv (prodAssocEquiv L2 L2 L2) M, hconj,
      essentialSpec_prodMap, zero_L2_spectra.1]
    exact Or.inr rfl
  refine ⟨fun hsub ↦ (mem_fillingDefect_iff.mp (hsub h0D)).2 h0eM,
    fun hsub ↦ (mem_fillingDefect_iff.mp (hsub h0D)).2 (essentialSpec_subset_weylSpec M h0eM)⟩

end

end Papers.arxiv_0906_5055
