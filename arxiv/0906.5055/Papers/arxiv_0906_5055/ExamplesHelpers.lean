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

public import PaperLib.Analysis.Fredholm.SemiFredholm
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_0906_5055.Defs

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Papers.arxiv_0906_5055.DrazinAscentDescent
import Papers.arxiv_0906_5055.SVEPAndPoles
import Papers.arxiv_0906_5055.SemiFredholmBlocks

/-!
# Hilbert-Space, Isometry, Quasinilpotent, and Shift Helpers for Section 5 Examples

Shared complex $\ell^2$ spaces (`L2`, `L2Prod`), spectral and SVEP lemmas for Hilbert-space
isometries, coisometries, zero operators, and factorial-decay quasinilpotent operators, together
with concrete injective embeddings and shift/extraction operators on $\ell^2$, formalized under
standard Lean axioms.
-/

namespace Papers.arxiv_0906_5055

open ContinuousLinearMap Set Submodule Module.End Filter
open scoped Topology ENNReal InnerProductSpace InnerProduct ComplexOrder

public noncomputable section

/-! ### 1. Spaces and General Hilbert-Space / Isometry / Quasinilpotent Helpers -/

/-- The complex Hilbert space $\ell^2(\mathbb{N}, \mathbb{C})$. -/
abbrev L2 : Type := lp (fun _ : ℕ ↦ ℂ) 2

/-- The complex Hilbert space $\ell^2(\mathbb{N} \times \mathbb{N}, \mathbb{C})$, canonically
isometric to the $\ell^2$-direct sum of countably many copies of
$\ell^2(\mathbb{N}, \mathbb{C})$. -/
abbrev L2Prod : Type := lp (fun _ : ℕ × ℕ ↦ ℂ) 2

theorem not_finiteDimensional_L2 : ¬ FiniteDimensional ℂ L2 := by
  intro hfin
  have hli : LinearIndependent ℂ (fun n : ℕ ↦ (lp.single 2 n (1 : ℂ) : L2)) := by
    rw [linearIndependent_iff']
    intro s g hsum i hi
    have hfin_eval : ∀ t : Finset ℕ, (∑ j ∈ t, g j • (lp.single 2 j (1 : ℂ) : L2)) i =
        ∑ j ∈ t, g j * (lp.single 2 j (1 : ℂ) : L2) i := by
      intro t
      induction t using Finset.cons_induction with
      | empty => simp
      | cons a s' ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul,
          Pi.smul_apply, smul_eq_mul, ih]
    have heval := congrArg (fun x : L2 ↦ x i) hsum
    simp only [lp.coeFn_zero, Pi.zero_apply] at heval
    rw [hfin_eval s] at heval
    have hterm : ∑ j ∈ s, g j * (lp.single 2 j (1 : ℂ) : L2) i = g i := by
      rw [Finset.sum_eq_single i]
      · simp [lp.single_apply]
      · intro j _ hji
        simp [lp.single_apply, hji]
      · intro hni; exact (hni hi).elim
    rw [hterm] at heval
    exact heval
  have : Finite ℕ := hli.finite
  exact _root_.not_finite ℕ

theorem not_cofg_of_surjective_comp_eq_zero {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] {T : H →L[ℂ] H} {Q : H →L[ℂ] L2} (hQ : Function.Surjective Q)
    (hQT : Q.comp T = 0) : ¬ T.range.CoFG := by
  intro hcofg
  have hfin : FiniteDimensional ℂ (H ⧸ T.range) := hcofg
  have hle : T.range ≤ LinearMap.ker Q.toLinearMap := by
    rintro _ ⟨x, rfl⟩
    change Q (T x) = 0
    have h0 := DFunLike.congr_fun hQT x
    simpa [comp_apply] using h0
  let liftQ : (H ⧸ T.range) →ₗ[ℂ] L2 := T.range.liftQ Q.toLinearMap hle
  have hsurj : Function.Surjective liftQ := by
    intro y
    obtain ⟨x, rfl⟩ := hQ y
    exact ⟨Submodule.Quotient.mk x, rfl⟩
  have : FiniteDimensional ℂ L2 := Module.Finite.of_surjective liftQ hsurj
  exact not_finiteDimensional_L2 this

/-- Continuous linear equivalence between the $\ell^2$-product `WithLp 2 (X × Y)` and `X × Y`. -/
def prodWithLp2Equiv (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] :
    WithLp 2 (X × Y) ≃L[ℂ] X × Y :=
  let toL : WithLp 2 (X × Y) →ₗ[ℂ] X × Y :=
    { toFun := WithLp.ofLp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let invL : X × Y →ₗ[ℂ] WithLp 2 (X × Y) :=
    { toFun := WithLp.toLp 2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  ContinuousLinearEquiv.equivOfInverse
    (toL.mkContinuous 1 fun x ↦ by
      rw [one_mul, Prod.norm_def]
      have hsq : ‖x‖ ^ 2 = ‖(WithLp.ofLp x).1‖ ^ 2 + ‖(WithLp.ofLp x).2‖ ^ 2 := by
        simpa using WithLp.prod_norm_sq_eq_of_L2 x
      change max ‖(WithLp.ofLp x).1‖ ‖(WithLp.ofLp x).2‖ ≤ ‖x‖
      refine max_le ?_ ?_
      · nlinarith [norm_nonneg x, norm_nonneg (WithLp.ofLp x).1, norm_nonneg (WithLp.ofLp x).2]
      · nlinarith [norm_nonneg x, norm_nonneg (WithLp.ofLp x).1, norm_nonneg (WithLp.ofLp x).2])
    (invL.mkContinuous 2 fun x ↦ by
      change ‖WithLp.toLp 2 x‖ ≤ 2 * ‖x‖
      have h1 : ‖WithLp.toLp 2 x‖ ≤ ‖x.1‖ + ‖x.2‖ := by
        have hsq : ‖WithLp.toLp 2 x‖ ^ 2 = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
        nlinarith [norm_nonneg (WithLp.toLp 2 x), norm_nonneg x.1, norm_nonneg x.2]
      have h2 : ‖x.1‖ + ‖x.2‖ ≤ 2 * max ‖x.1‖ ‖x.2‖ := by
        linarith [le_max_left ‖x.1‖ ‖x.2‖, le_max_right ‖x.1‖ ‖x.2‖]
      rw [Prod.norm_def]
      exact h1.trans h2)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

@[simp] theorem prodWithLp2Equiv_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (p : WithLp 2 (X × Y)) :
    prodWithLp2Equiv X Y p = WithLp.ofLp p := by rfl

@[simp] theorem prodWithLp2Equiv_symm_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (p : X × Y) :
    (prodWithLp2Equiv X Y).symm p = WithLp.toLp 2 p := by rfl

/-- Swapped continuous linear equivalence between `WithLp 2 (X × Y)` and `Y × X`. -/
def prodSwapWithLp2Equiv (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] :
    WithLp 2 (X × Y) ≃L[ℂ] Y × X :=
  (prodWithLp2Equiv X Y).trans (ContinuousLinearEquiv.prodComm ℂ X Y)

@[simp] theorem prodSwapWithLp2Equiv_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (p : WithLp 2 (X × Y)) :
    prodSwapWithLp2Equiv X Y p = ((WithLp.ofLp p).2, (WithLp.ofLp p).1) := by rfl

@[simp] theorem prodSwapWithLp2Equiv_symm_apply {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y] (p : Y × X) :
    (prodSwapWithLp2Equiv X Y).symm p = WithLp.toLp 2 (p.2, p.1) := by rfl

theorem hasSVEP_of_ker_eq_bot_of_norm_ne_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {U : E →L[ℂ] E}
    (hker : ∀ μ : ℂ, ‖μ‖ ≠ 1 → (U - μ • ContinuousLinearMap.id ℂ E).ker = ⊥) :
    U.HasSVEP := by
  rw [ContinuousLinearMap.hasSVEP_iff]
  intro z₀
  rw [ContinuousLinearMap.hasSVEPAt_iff]
  refine ⟨1, zero_lt_one, fun V hV _ f hf hzero μ hμ ↦ ?_⟩
  by_cases hnorm : ‖μ‖ = 1
  · let g : ℝ → ℂ := fun t ↦ ((1 + t : ℝ) : ℂ) * μ
    have hg_cont : Continuous g := by fun_prop
    have hg_tend : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 μ) := by
      have h0 : g 0 = μ := by simp [g]
      have ht : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (g 0)) :=
        (hg_cont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      rwa [h0] at ht
    have hf_cont : ContinuousAt f μ := (hf μ hμ).continuousAt
    have hfg : Tendsto (f ∘ g) (𝓝[>] (0 : ℝ)) (𝓝 (f μ)) := hf_cont.tendsto.comp hg_tend
    have hev : (f ∘ g) =ᶠ[𝓝[>] (0 : ℝ)] (fun _ ↦ (0 : E)) := by
      have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t ∈ V := hg_tend.eventually (hV.mem_nhds hμ)
      filter_upwards [hmem, self_mem_nhdsWithin] with t htV htpos
      have hgt_norm : ‖g t‖ ≠ 1 := by
        simp only [g, norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm, mul_one]
        rw [abs_of_pos (by linarith [Set.mem_Ioi.mp htpos])]
        linarith [Set.mem_Ioi.mp htpos]
      have hmemk : f (g t) ∈ (U - g t • ContinuousLinearMap.id ℂ E).ker := hzero (g t) htV
      rw [hker (g t) hgt_norm, Submodule.mem_bot] at hmemk
      exact hmemk
    have hzero_tend : Tendsto (f ∘ g) (𝓝[>] (0 : ℝ)) (𝓝 (0 : E)) :=
      tendsto_const_nhds.congr' hev.symm
    exact tendsto_nhds_unique hfg hzero_tend
  · have hmemk : f μ ∈ (U - μ • ContinuousLinearMap.id ℂ E).ker := hzero μ hμ
    rw [hker μ hnorm, Submodule.mem_bot] at hmemk
    exact hmemk

theorem isBoundedBelowOp_sub_of_isometry {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] [CompleteSpace H] {V : H →L[ℂ] H} (hV : ∀ x, ‖V x‖ = ‖x‖)
    {μ : ℂ} (hμ : ‖μ‖ < 1) :
    IsBoundedBelowOp (V - μ • ContinuousLinearMap.id ℂ H) := by
  rw [isBoundedBelowOp_iff_exists_pos_norm_le]
  refine ⟨1 - ‖μ‖, sub_pos.mpr hμ, fun x ↦ ?_⟩
  have h1 : ‖V x‖ - ‖μ • x‖ ≤ ‖V x - μ • x‖ := norm_sub_norm_le (V x) (μ • x)
  rw [hV x, norm_smul] at h1
  simpa [sub_mul] using h1

theorem norm_le_one_of_isometry {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {V : H →L[ℂ] H} (hV : ∀ x, ‖V x‖ = ‖x‖) : ‖V‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by rw [one_mul, hV]

theorem isUnit_sub_of_norm_le_one {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) {μ : ℂ} (hμ : 1 < ‖μ‖) :
    IsUnit (T - μ • ContinuousLinearMap.id ℂ H) := by
  by_cases hH : Nontrivial H
  · by_contra hnu
    have hmem : μ ∈ spectrum ℂ T := by
      rw [← spec_eq_spectrum, mem_spec_iff]; exact hnu
    have hle : ‖μ‖ ≤ ‖T‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using spectrum.subset_closedBall_norm T hmem
    linarith
  · rw [not_nontrivial_iff_subsingleton] at hH
    exact isUnit_of_subsingleton _

theorem hasSVEP_of_isometry {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [CompleteSpace H] {V : H →L[ℂ] H} (hV : ∀ x, ‖V x‖ = ‖x‖) :
    V.HasSVEP := by
  refine hasSVEP_of_ker_eq_bot_of_norm_ne_one fun μ hμ ↦ ?_
  rcases lt_or_gt_of_ne hμ with hlt | hgt
  · exact LinearMap.ker_eq_bot.mpr
      (isBoundedBelowOp_iff.mp (isBoundedBelowOp_sub_of_isometry hV hlt)).1
  · exact LinearMap.ker_eq_bot.mpr
      (isUnit_iff_bijective.mp (isUnit_sub_of_norm_le_one (norm_le_one_of_isometry hV) hgt)).1

theorem svepSet_eq_empty_of_isometry {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [CompleteSpace H] {V : H →L[ℂ] H} (hV : ∀ x, ‖V x‖ = ‖x‖) :
    svepSet V = ∅ := by
  rw [svepSet_def, ← ContinuousLinearMap.hasSVEP_iff_svepDefectSet_eq_empty]
  exact hasSVEP_of_isometry hV

theorem precomp_adjoint_toDual {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) (μ : ℂ) (y : H) :
    ((precomp ℂ (T†) : StrongDual ℂ H →L[ℂ] StrongDual ℂ H) -
        μ • ContinuousLinearMap.id ℂ (StrongDual ℂ H))
        (InnerProductSpace.toDual ℂ H y) =
      InnerProductSpace.toDual ℂ H ((T - star μ • ContinuousLinearMap.id ℂ H) y) := by
  ext x
  simp only [sub_apply, precomp_apply, ContinuousLinearMap.comp_apply, smul_apply, id_apply,
    InnerProductSpace.toDual_apply_apply, map_sub, inner_smul_left,
    ContinuousLinearMap.adjoint_inner_right, starRingEnd_apply, star_star, smul_eq_mul]

theorem hasSVEP_precomp_adjoint_of_isometry {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {V : H →L[ℂ] H} (hV : ∀ x, ‖V x‖ = ‖x‖) :
    (precomp ℂ (V†) : StrongDual ℂ H →L[ℂ] StrongDual ℂ H).HasSVEP := by
  refine hasSVEP_of_ker_eq_bot_of_norm_ne_one fun μ hμ ↦ ?_
  rw [Submodule.eq_bot_iff]
  intro φ hφ
  set y : H := (InnerProductSpace.toDual ℂ H).symm φ
  have hφy : φ = InnerProductSpace.toDual ℂ H y := by simp [y]
  rw [hφy] at hφ ⊢
  change ((precomp ℂ (V†) : StrongDual ℂ H →L[ℂ] StrongDual ℂ H) -
    μ • ContinuousLinearMap.id ℂ (StrongDual ℂ H))
    (InnerProductSpace.toDual ℂ H y) = 0 at hφ
  rw [precomp_adjoint_toDual] at hφ
  have hy0 : (V - star μ • ContinuousLinearMap.id ℂ H) y = 0 :=
    (InnerProductSpace.toDual ℂ H).injective (by simpa using hφ)
  have hstar_ne : ‖star μ‖ ≠ 1 := by simpa using hμ
  have hker : (V - star μ • ContinuousLinearMap.id ℂ H).ker = ⊥ := by
    rcases lt_or_gt_of_ne hstar_ne with hlt | hgt
    · exact LinearMap.ker_eq_bot.mpr
        (isBoundedBelowOp_iff.mp (isBoundedBelowOp_sub_of_isometry hV hlt)).1
    · exact LinearMap.ker_eq_bot.mpr
        (isUnit_iff_bijective.mp (isUnit_sub_of_norm_le_one (norm_le_one_of_isometry hV) hgt)).1
  have hy : y = 0 := by
    have hmem : y ∈ (V - star μ • ContinuousLinearMap.id ℂ H).ker := hy0
    rwa [hker, Submodule.mem_bot] at hmem
  simp [hy]

theorem svepSet_precomp_adjoint_eq_empty_of_isometry {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {V : H →L[ℂ] H} (hV : ∀ x, ‖V x‖ = ‖x‖) :
    svepSet (precomp ℂ (V†) : StrongDual ℂ H →L[ℂ] StrongDual ℂ H) = ∅ := by
  rw [svepSet_def, ← ContinuousLinearMap.hasSVEP_iff_svepDefectSet_eq_empty]
  exact hasSVEP_precomp_adjoint_of_isometry hV

theorem hasLeftInverse_of_isBoundedBelowOp_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : IsBoundedBelowOp T) :
    T.HasLeftInverse := by
  obtain ⟨hinj, hclosed⟩ := isBoundedBelowOp_iff.mp hT
  have : CompleteSpace T.range := hclosed.completeSpace_coe
  let e : H ≃L[ℂ] T.range := ContinuousLinearEquiv.ofBijective T.rangeRestrict
    (LinearMap.ker_eq_bot.mpr fun x y hxy ↦ hinj (congrArg Subtype.val hxy))
    (LinearMap.range_eq_top.mpr T.surjective_rangeRestrict)
  let P : H →L[ℂ] T.range :=
    T.range.starProjection.codRestrict T.range (Submodule.starProjection_apply_mem T.range)
  refine ⟨(e.symm : T.range →L[ℂ] H).comp P, fun x ↦ ?_⟩
  have hmem : T x ∈ T.range := ⟨x, rfl⟩
  have hproj : P (T x) = ⟨T x, hmem⟩ := by
    apply Subtype.ext
    exact Submodule.starProjection_eq_self_iff.mpr hmem
  change e.symm (P (T x)) = x
  rw [hproj]
  exact e.symm_apply_apply x

theorem extendedIndex_le_zero_of_injective {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] {T : H →L[ℂ] H} (hinj : Function.Injective T) :
    T.extendedIndex ≤ 0 := by
  have hker_bot : T.ker = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  have hfin_ker : FiniteDimensional ℂ T.ker := by rw [hker_bot]; infer_instance
  by_cases hcoker : T.range.CoFG
  · rw [ContinuousLinearMap.extendedIndex_of_finite_ker_coker hfin_ker hcoker]
    have hind : T.index ≤ 0 := by
      rw [ContinuousLinearMap.index_of_injective T hinj]
      omega
    exact_mod_cast (Int.cast_nonpos.mpr hind : (T.index : ℝ) ≤ 0)
  · rw [(ContinuousLinearMap.extendedIndex_eq_bot_iff T).mpr ⟨hfin_ker, hcoker⟩]
    exact bot_le

theorem extendedIndex_sub_eq_of_isometry {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] [CompleteSpace H] {V : H →L[ℂ] H} (hV : ∀ x, ‖V x‖ = ‖x‖)
    {μ : ℂ} (hμ : ‖μ‖ < 1) :
    (V - μ • ContinuousLinearMap.id ℂ H).IsUpperSemiFredholm ∧
      (V - μ • ContinuousLinearMap.id ℂ H).extendedIndex = V.extendedIndex := by
  have husf : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (V - z • ContinuousLinearMap.id ℂ H).IsUpperSemiFredholm := fun z hz ↦ by
    obtain ⟨hinj, hclosed⟩ := isBoundedBelowOp_iff.mp
      (isBoundedBelowOp_sub_of_isometry hV (by simpa [Metric.mem_ball] using hz))
    have hker : FiniteDimensional ℂ (V - z • ContinuousLinearMap.id ℂ H).ker := by
      rw [LinearMap.ker_eq_bot.mpr hinj]; infer_instance
    exact .of_isClosed_range_of_finite_ker _ hclosed hker
  have hopen : ∀ c : EReal, IsOpen {z : Metric.ball (0 : ℂ) 1 |
      (V - z.1 • ContinuousLinearMap.id ℂ H).extendedIndex = c} := by
    intro c
    rw [Metric.isOpen_iff]
    rintro ⟨z, hz⟩ hzc
    obtain ⟨ε, hε, hball⟩ := (husf z hz).exists_pos_norm_sub_lt
    refine ⟨ε, hε, fun ⟨w, hw⟩ hdist ↦ ?_⟩
    have hnorm : ‖(V - w • ContinuousLinearMap.id ℂ H) -
        (V - z • ContinuousLinearMap.id ℂ H)‖ < ε := by
      have heq : (V - w • ContinuousLinearMap.id ℂ H) - (V - z • ContinuousLinearMap.id ℂ H) =
          (z - w) • ContinuousLinearMap.id ℂ H := by
        ext x; simp [sub_smul]
      rw [heq, norm_smul]
      calc ‖z - w‖ * ‖ContinuousLinearMap.id ℂ H‖
          ≤ ‖z - w‖ * 1 := mul_le_mul_of_nonneg_left norm_id_le (norm_nonneg _)
        _ = dist w z := by rw [mul_one, dist_comm, Complex.dist_eq]
        _ < ε := hdist
    exact (hball _ hnorm).2.2.trans hzc
  have hclopen : IsClopen {z : Metric.ball (0 : ℂ) 1 |
      (V - z.1 • ContinuousLinearMap.id ℂ H).extendedIndex = V.extendedIndex} := by
    refine ⟨?_, hopen V.extendedIndex⟩
    rw [← isOpen_compl_iff]
    have hcompl : ({z : Metric.ball (0 : ℂ) 1 |
        (V - z.1 • ContinuousLinearMap.id ℂ H).extendedIndex = V.extendedIndex})ᶜ =
        ⋃ (c : EReal) (_ : c ≠ V.extendedIndex), {z : Metric.ball (0 : ℂ) 1 |
          (V - z.1 • ContinuousLinearMap.id ℂ H).extendedIndex = c} := by
      ext z; simp [eq_comm]
    rw [hcompl]
    exact isOpen_iUnion fun c ↦ isOpen_iUnion fun _ ↦ hopen c
  have hconn : PreconnectedSpace (Metric.ball (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_ball (0 : ℂ) 1).isPreconnected
  have h0mem : (⟨0, by simp⟩ : Metric.ball (0 : ℂ) 1) ∈ {z : Metric.ball (0 : ℂ) 1 |
      (V - z.1 • ContinuousLinearMap.id ℂ H).extendedIndex = V.extendedIndex} := by
    simp
  have hall := hclopen.eq_univ ⟨⟨0, by simp⟩, h0mem⟩
  have hμb : μ ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball] using hμ
  have hmem : (⟨μ, hμb⟩ : Metric.ball (0 : ℂ) 1) ∈ Set.univ := Set.mem_univ _
  rw [← hall] at hmem
  exact ⟨husf μ hμb, hmem⟩

theorem sphere_subset_katoSpec_of_weylSpec {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H}
    (hball : Metric.ball (0 : ℂ) 1 ⊆ weylSpec T)
    (hspec : spec T ⊆ Metric.closedBall (0 : ℂ) 1) :
    Metric.sphere (0 : ℂ) 1 ⊆ katoSpec T := by
  have hweyl_closed : IsClosed (weylSpec T) := by
    rw [weylSpec_eq_weylSpectrum]; exact ContinuousLinearMap.isClosed_weylSpectrum T
  have hweyl_eq : weylSpec T = Metric.closedBall (0 : ℂ) 1 := by
    refine Set.Subset.antisymm ((weylSpec_subset_browderSpec T).trans
      ((browderSpec_subset_spec T).trans hspec)) ?_
    rw [← closure_ball (0 : ℂ) one_ne_zero]
    exact hweyl_closed.closure_subset_iff.mpr hball
  have hfront : Metric.sphere (0 : ℂ) 1 ⊆ frontier (weylSpec T) := by
    rw [hweyl_eq, frontier_closedBall (0 : ℂ) one_ne_zero]
  exact hfront.trans ((frontier_weylSpec_subset_frontier_essentialSpec T).trans
    (frontier_essentialSpec_subset_katoSpec T))

theorem katoSpec_subset_sf0Spec {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) : katoSpec T ⊆ sf0Spec T := by
  intro μ hμ
  rw [mem_sf0Spec_iff]
  intro hsf0
  rw [isSF0_iff] at hsf0
  rw [katoSpec_eq_inter, Set.mem_inter_iff, mem_upperSemiFredholmSpec_iff,
    mem_lowerSemiFredholmSpec_iff] at hμ
  exact hsf0.1.elim hμ.1 hμ.2

theorem sf0Spec_subset_lrSpec {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) : sf0Spec T ⊆ lrSpec T := by
  intro μ hμ
  rw [mem_lrSpec_iff]
  intro hlr
  rw [mem_sf0Spec_iff, isSF0_iff] at hμ
  apply hμ
  rcases isOneSidedInvertible_iff.mp hlr with hl | hr
  · have hker : (T - μ • ContinuousLinearMap.id ℂ H).ker = ⊥ :=
      LinearMap.ker_eq_bot.mpr hl.injective
    have hfin : FiniteDimensional ℂ (T - μ • ContinuousLinearMap.id ℂ H).ker := by
      rw [hker]; infer_instance
    exact ⟨Or.inl (.of_isClosed_range_of_finite_ker _ hl.closedComplemented_range.isClosed hfin),
      Or.inl hker⟩
  · have hran : (T - μ • ContinuousLinearMap.id ℂ H).range = ⊤ :=
      LinearMap.range_eq_top.mpr hr.surjective
    have hcofg : (T - μ • ContinuousLinearMap.id ℂ H).range.CoFG := by
      rw [hran]; exact Submodule.CoFG.top
    exact ⟨Or.inr (.of_cofg_range _ hcofg), Or.inr hran⟩

theorem isometry_left_spectra_eq_sphere {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {V : H →L[ℂ] H}
    (hV : ∀ x, ‖V x‖ = ‖x‖) (hdef : ¬ V.range.CoFG) :
    approxPointSpec V = Metric.sphere (0 : ℂ) 1 ∧
      leftSpec V = Metric.sphere (0 : ℂ) 1 ∧
      upperSemiFredholmSpec V = Metric.sphere (0 : ℂ) 1 ∧
      leftSemiFredholmSpec V = Metric.sphere (0 : ℂ) 1 ∧
      upperSemiWeylSpec V = Metric.sphere (0 : ℂ) 1 ∧
      leftSemiWeylSpec V = Metric.sphere (0 : ℂ) 1 ∧
      upperSemiBrowderSpec V = Metric.sphere (0 : ℂ) 1 ∧
      leftSemiBrowderSpec V = Metric.sphere (0 : ℂ) 1 ∧
      katoSpec V = Metric.sphere (0 : ℂ) 1 ∧
      thirdKatoSpec V = Metric.sphere (0 : ℂ) 1 ∧
      sf0Spec V = Metric.sphere (0 : ℂ) 1 ∧
      lrSpec V = Metric.sphere (0 : ℂ) 1 := by
  have hkerV : FiniteDimensional ℂ V.ker := by
    have hbb0 := isBoundedBelowOp_sub_of_isometry hV (μ := 0) (by simp)
    rw [zero_smul, sub_zero, isBoundedBelowOp_iff] at hbb0
    rw [LinearMap.ker_eq_bot.mpr hbb0.1]
    infer_instance
  have hindV : V.extendedIndex = ⊥ :=
    (ContinuousLinearMap.extendedIndex_eq_bot_iff V).mpr ⟨hkerV, hdef⟩
  have hball_weyl : Metric.ball (0 : ℂ) 1 ⊆ weylSpec V := by
    intro μ hμ
    rw [mem_weylSpec_iff]
    intro hweyl
    have hidx := (extendedIndex_sub_eq_of_isometry hV (by simpa [Metric.mem_ball] using hμ)).2
    rw [hindV, ContinuousLinearMap.extendedIndex_of_isFredholm hweyl.isFredholm] at hidx
    exact EReal.coe_ne_bot _ hidx
  have hspec_sub : spec V ⊆ Metric.closedBall (0 : ℂ) 1 := by
    intro μ hμ
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    exact (mem_spec_iff.mp hμ)
      (isUnit_sub_of_norm_le_one (norm_le_one_of_isometry hV) (not_le.mp hgt))
  have hsphere_kato : Metric.sphere (0 : ℂ) 1 ⊆ katoSpec V :=
    sphere_subset_katoSpec_of_weylSpec hball_weyl hspec_sub
  have hnot_ball : ∀ μ : ℂ, ‖μ‖ < 1 →
      (V - μ • ContinuousLinearMap.id ℂ H).HasLeftInverse ∧
      IsLeftSemiBrowder (V - μ • ContinuousLinearMap.id ℂ H) ∧
      IsLeftSemiWeyl (V - μ • ContinuousLinearMap.id ℂ H) := by
    intro μ hμ
    have hbb := isBoundedBelowOp_sub_of_isometry hV hμ
    obtain ⟨hinj, _⟩ := isBoundedBelowOp_iff.mp hbb
    have hli := hasLeftInverse_of_isBoundedBelowOp_hilbert hbb
    have hker : FiniteDimensional ℂ (V - μ • ContinuousLinearMap.id ℂ H).ker := by
      rw [LinearMap.ker_eq_bot.mpr hinj]; infer_instance
    have hlsf : IsLeftSemiFredholm (V - μ • ContinuousLinearMap.id ℂ H) :=
      isLeftSemiFredholm_iff.mpr ⟨hli.closedComplemented_range, hker⟩
    exact ⟨hli, isLeftSemiBrowder_iff.mpr ⟨hlsf, .of_injective hinj⟩,
      isLeftSemiWeyl_iff.mpr ⟨hlsf, extendedIndex_le_zero_of_injective hinj⟩⟩
  have hsub_sphere_l : leftSpec V ⊆ Metric.sphere (0 : ℂ) 1 := by
    intro μ hμ
    rw [Metric.mem_sphere, dist_zero_right]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (mem_leftSpec_iff.mp hμ) (hnot_ball μ hlt).1
    · exact (mem_spec_iff.mp (leftSpec_subset_spec V hμ))
        (isUnit_sub_of_norm_le_one (norm_le_one_of_isometry hV) hgt)
  have hsub_sphere_lb : leftSemiBrowderSpec V ⊆ Metric.sphere (0 : ℂ) 1 := by
    intro μ hμ
    rw [Metric.mem_sphere, dist_zero_right]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (mem_leftSemiBrowderSpec_iff.mp hμ) (hnot_ball μ hlt).2.1
    · exact (mem_browderSpec_iff.mp (leftSemiBrowderSpec_subset_browderSpec V hμ))
        (isUnit_sub_of_norm_le_one (norm_le_one_of_isometry hV) hgt).isBrowder
  have hsub_sphere_lw : leftSemiWeylSpec V ⊆ Metric.sphere (0 : ℂ) 1 := by
    intro μ hμ
    rw [Metric.mem_sphere, dist_zero_right]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (mem_leftSemiWeylSpec_iff.mp hμ) (hnot_ball μ hlt).2.2
    · exact (mem_browderSpec_iff.mp (leftSemiBrowderSpec_subset_browderSpec V
          (leftSemiWeylSpec_subset_leftSemiBrowderSpec V hμ)))
        (isUnit_sub_of_norm_le_one (norm_le_one_of_isometry hV) hgt).isBrowder
  have husf_sub_ap : upperSemiFredholmSpec V ⊆ approxPointSpec V := by
    intro μ hμ
    rw [mem_approxPointSpec_iff]
    intro hbb
    obtain ⟨hinj, hclosed⟩ := isBoundedBelowOp_iff.mp hbb
    have hker : FiniteDimensional ℂ (V - μ • ContinuousLinearMap.id ℂ H).ker := by
      rw [LinearMap.ker_eq_bot.mpr hinj]; infer_instance
    exact (mem_upperSemiFredholmSpec_iff.mp hμ) (.of_isClosed_range_of_finite_ker _ hclosed hker)
  have hlr_sub_l : lrSpec V ⊆ leftSpec V := fun μ hμ ↦
    mem_leftSpec_iff.mpr fun hl ↦
      (mem_lrSpec_iff.mp hμ) (isOneSidedInvertible_iff.mpr (Or.inl hl))
  have h3k_sub_lsf := thirdKatoSpec_subset_leftSemiFredholmSpec V
  have hlsf_sub_lw := leftSemiFredholmSpec_subset_leftSemiWeylSpec V
  have hlw_sub_lb := leftSemiWeylSpec_subset_leftSemiBrowderSpec V
  have husf_sub_lsf := upperSemiFredholmSpec_subset_leftSemiFredholmSpec V
  have huw_sub_lw : upperSemiWeylSpec V ⊆ leftSemiWeylSpec V := fun μ hμ ↦
    mem_leftSemiWeylSpec_iff.mpr fun hlw ↦ by
      obtain ⟨hlsf, hidx⟩ := isLeftSemiWeyl_iff.mp hlw
      exact (mem_upperSemiWeylSpec_iff.mp hμ) (isUpperSemiWeyl_iff.mpr
        ⟨(isLeftSemiFredholm_iff_isUpperSemiFredholm_and_closedComplemented_range.mp hlsf).1, hidx⟩)
  have hub_sub_lb : upperSemiBrowderSpec V ⊆ leftSemiBrowderSpec V := fun μ hμ ↦
    mem_leftSemiBrowderSpec_iff.mpr fun hlb ↦ by
      obtain ⟨hlsf, hasc⟩ := isLeftSemiBrowder_iff.mp hlb
      exact (mem_upperSemiBrowderSpec_iff.mp hμ) (isUpperSemiBrowder_iff.mpr
        ⟨(isLeftSemiFredholm_iff_isUpperSemiFredholm_and_closedComplemented_range.mp hlsf).1, hasc⟩)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Set.Subset.antisymm ((approxPointSpec_subset_leftSpec V).trans hsub_sphere_l)
      (hsphere_kato.trans ((katoSpec_subset_upperSemiFredholmSpec V).trans husf_sub_ap))
  · exact Set.Subset.antisymm hsub_sphere_l
      (hsphere_kato.trans ((katoSpec_subset_upperSemiFredholmSpec V).trans
        (husf_sub_ap.trans (approxPointSpec_subset_leftSpec V))))
  · exact Set.Subset.antisymm (husf_sub_lsf.trans (hlsf_sub_lw.trans hsub_sphere_lw))
      (hsphere_kato.trans (katoSpec_subset_upperSemiFredholmSpec V))
  · exact Set.Subset.antisymm (hlsf_sub_lw.trans hsub_sphere_lw)
      (hsphere_kato.trans ((katoSpec_subset_upperSemiFredholmSpec V).trans husf_sub_lsf))
  · exact Set.Subset.antisymm (huw_sub_lw.trans hsub_sphere_lw)
      (hsphere_kato.trans ((katoSpec_subset_upperSemiFredholmSpec V).trans
        (upperSemiFredholmSpec_subset_upperSemiWeylSpec V)))
  · exact Set.Subset.antisymm hsub_sphere_lw
      (hsphere_kato.trans ((katoSpec_subset_thirdKatoSpec V).trans
        (h3k_sub_lsf.trans hlsf_sub_lw)))
  · exact Set.Subset.antisymm (hub_sub_lb.trans hsub_sphere_lb)
      (hsphere_kato.trans ((katoSpec_subset_upperSemiFredholmSpec V).trans
        ((upperSemiFredholmSpec_subset_upperSemiWeylSpec V).trans
          (upperSemiWeylSpec_subset_upperSemiBrowderSpec V))))
  · exact Set.Subset.antisymm hsub_sphere_lb
      (hsphere_kato.trans ((katoSpec_subset_thirdKatoSpec V).trans
        (h3k_sub_lsf.trans (hlsf_sub_lw.trans hlw_sub_lb))))
  · exact Set.Subset.antisymm ((katoSpec_subset_sf0Spec V).trans
      ((sf0Spec_subset_lrSpec V).trans (hlr_sub_l.trans hsub_sphere_l))) hsphere_kato
  · exact Set.Subset.antisymm (h3k_sub_lsf.trans (hlsf_sub_lw.trans hsub_sphere_lw))
      (hsphere_kato.trans (katoSpec_subset_thirdKatoSpec V))
  · exact Set.Subset.antisymm ((sf0Spec_subset_lrSpec V).trans (hlr_sub_l.trans hsub_sphere_l))
      (hsphere_kato.trans (katoSpec_subset_sf0Spec V))
  · exact Set.Subset.antisymm (hlr_sub_l.trans hsub_sphere_l)
      (hsphere_kato.trans ((katoSpec_subset_sf0Spec V).trans (sf0Spec_subset_lrSpec V)))

theorem adjoint_sub_smul_id {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) (μ : ℂ) :
    (T - μ • ContinuousLinearMap.id ℂ H)† =
      T† - star μ • ContinuousLinearMap.id ℂ H := by
  rw [map_sub, map_smulₛₗ, ContinuousLinearMap.adjoint_id]; rfl

theorem hasRightInverse_adjoint_of_hasLeftInverse {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : T.HasLeftInverse) :
    (T†).HasRightInverse := by
  obtain ⟨L, hL⟩ := hT
  refine ⟨L†, fun x ↦ ?_⟩
  have hcomp : L.comp T = ContinuousLinearMap.id ℂ H := ContinuousLinearMap.ext hL
  have hadj : (T†).comp (L†) = ContinuousLinearMap.id ℂ H := by
    rw [← ContinuousLinearMap.adjoint_comp, hcomp, ContinuousLinearMap.adjoint_id]
  exact DFunLike.congr_fun hadj x

theorem adjoint_isometry_right_spectra_eq_sphere {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {V : H →L[ℂ] H}
    (hV : ∀ x, ‖V x‖ = ‖x‖) (hdef : ¬ V.range.CoFG) :
    defectSpec (V†) = Metric.sphere (0 : ℂ) 1 ∧
      rightSpec (V†) = Metric.sphere (0 : ℂ) 1 ∧
      lowerSemiFredholmSpec (V†) = Metric.sphere (0 : ℂ) 1 ∧
      rightSemiFredholmSpec (V†) = Metric.sphere (0 : ℂ) 1 ∧
      lowerSemiWeylSpec (V†) = Metric.sphere (0 : ℂ) 1 ∧
      rightSemiWeylSpec (V†) = Metric.sphere (0 : ℂ) 1 ∧
      lowerSemiBrowderSpec (V†) = Metric.sphere (0 : ℂ) 1 ∧
      rightSemiBrowderSpec (V†) = Metric.sphere (0 : ℂ) 1 ∧
      katoSpec (V†) = Metric.sphere (0 : ℂ) 1 ∧
      thirdKatoSpec (V†) = Metric.sphere (0 : ℂ) 1 ∧
      sf0Spec (V†) = Metric.sphere (0 : ℂ) 1 ∧
      lrSpec (V†) = Metric.sphere (0 : ℂ) 1 := by
  have hnorm_adj : ‖V†‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]; exact norm_le_one_of_isometry hV
  have hkerV : FiniteDimensional ℂ V.ker := by
    have hbb0 := isBoundedBelowOp_sub_of_isometry hV (μ := 0) (by simp)
    rw [zero_smul, sub_zero, isBoundedBelowOp_iff] at hbb0
    rw [LinearMap.ker_eq_bot.mpr hbb0.1]
    infer_instance
  have hindV : V.extendedIndex = ⊥ :=
    (ContinuousLinearMap.extendedIndex_eq_bot_iff V).mpr ⟨hkerV, hdef⟩
  have hball_weyl : Metric.ball (0 : ℂ) 1 ⊆ weylSpec (V†) := by
    intro μ hμ
    rw [mem_weylSpec_iff]
    intro hweyl
    have hstar : ‖star μ‖ < 1 := by simpa [Metric.mem_ball] using hμ
    have hidx := (extendedIndex_sub_eq_of_isometry hV hstar).2
    have hadj_w : (V - star μ • ContinuousLinearMap.id ℂ H).IsWeyl := by
      have heq : (V† - μ • ContinuousLinearMap.id ℂ H)† =
          V - star μ • ContinuousLinearMap.id ℂ H := by
        rw [adjoint_sub_smul_id, ContinuousLinearMap.adjoint_adjoint]
      rw [← heq]; exact hweyl.adjoint
    rw [hindV, ContinuousLinearMap.extendedIndex_of_isFredholm hadj_w.isFredholm] at hidx
    exact EReal.coe_ne_bot _ hidx
  have hspec_sub : spec (V†) ⊆ Metric.closedBall (0 : ℂ) 1 := by
    intro μ hμ
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    exact (mem_spec_iff.mp hμ) (isUnit_sub_of_norm_le_one hnorm_adj (not_le.mp hgt))
  have hsphere_kato : Metric.sphere (0 : ℂ) 1 ⊆ katoSpec (V†) :=
    sphere_subset_katoSpec_of_weylSpec hball_weyl hspec_sub
  have hnot_ball : ∀ μ : ℂ, ‖μ‖ < 1 →
      (V† - μ • ContinuousLinearMap.id ℂ H).HasRightInverse ∧
      IsRightSemiBrowder (V† - μ • ContinuousLinearMap.id ℂ H) ∧
      IsRightSemiWeyl (V† - μ • ContinuousLinearMap.id ℂ H) := by
    intro μ hμ
    have hstar : ‖star μ‖ < 1 := by simpa using hμ
    have hbb := isBoundedBelowOp_sub_of_isometry hV hstar
    obtain ⟨hinj, hclosed⟩ := isBoundedBelowOp_iff.mp hbb
    have hli := hasLeftInverse_of_isBoundedBelowOp_hilbert hbb
    have heq : (V - star μ • ContinuousLinearMap.id ℂ H)† =
        V† - μ • ContinuousLinearMap.id ℂ H := by
      rw [adjoint_sub_smul_id, star_star]
    have hri : (V† - μ • ContinuousLinearMap.id ℂ H).HasRightInverse := by
      rw [← heq]; exact hasRightInverse_adjoint_of_hasLeftInverse hli
    have hsurj : Function.Surjective (V† - μ • ContinuousLinearMap.id ℂ H) := hri.surjective
    have hran : (V† - μ • ContinuousLinearMap.id ℂ H).range = ⊤ :=
      LinearMap.range_eq_top.mpr hsurj
    have hlsf : (V† - μ • ContinuousLinearMap.id ℂ H).IsLowerSemiFredholm := by
      rw [ContinuousLinearMap.isLowerSemiFredholm_iff_cofg_range, hran]
      exact Submodule.CoFG.top
    have hidx : 0 ≤ (V† - μ • ContinuousLinearMap.id ℂ H).extendedIndex := by
      rw [← heq, ContinuousLinearMap.extendedIndex_adjoint _ hclosed]
      exact EReal.neg_nonneg.mpr (extendedIndex_le_zero_of_injective hinj)
    exact ⟨hri, isRightSemiBrowder_iff.mpr ⟨hlsf, .of_surjective hsurj⟩,
      isRightSemiWeyl_iff.mpr ⟨hlsf, hidx⟩⟩
  have hsub_sphere_r : rightSpec (V†) ⊆ Metric.sphere (0 : ℂ) 1 := by
    intro μ hμ
    rw [Metric.mem_sphere, dist_zero_right]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (mem_rightSpec_iff.mp hμ) (hnot_ball μ hlt).1
    · exact (mem_spec_iff.mp (rightSpec_subset_spec (V†) hμ))
        (isUnit_sub_of_norm_le_one hnorm_adj hgt)
  have hsub_sphere_rb : rightSemiBrowderSpec (V†) ⊆ Metric.sphere (0 : ℂ) 1 := by
    intro μ hμ
    rw [Metric.mem_sphere, dist_zero_right]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (mem_rightSemiBrowderSpec_iff.mp hμ) (hnot_ball μ hlt).2.1
    · exact (mem_browderSpec_iff.mp (rightSemiBrowderSpec_subset_browderSpec (V†) hμ))
        (isUnit_sub_of_norm_le_one hnorm_adj hgt).isBrowder
  have hsub_sphere_rw : rightSemiWeylSpec (V†) ⊆ Metric.sphere (0 : ℂ) 1 := by
    intro μ hμ
    rw [Metric.mem_sphere, dist_zero_right]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (mem_rightSemiWeylSpec_iff.mp hμ) (hnot_ball μ hlt).2.2
    · exact (mem_browderSpec_iff.mp (rightSemiBrowderSpec_subset_browderSpec (V†)
          (rightSemiWeylSpec_subset_rightSemiBrowderSpec (V†) hμ)))
        (isUnit_sub_of_norm_le_one hnorm_adj hgt).isBrowder
  have hlsf_sub_def : lowerSemiFredholmSpec (V†) ⊆ defectSpec (V†) := by
    intro μ hμ
    rw [mem_defectSpec_iff]
    intro hsurj
    apply mem_lowerSemiFredholmSpec_iff.mp hμ
    refine .of_cofg_range _ ?_
    rw [LinearMap.range_eq_top.mpr hsurj]; exact Submodule.CoFG.top
  have hlr_sub_r : lrSpec (V†) ⊆ rightSpec (V†) := fun μ hμ ↦
    mem_rightSpec_iff.mpr fun hr ↦
      (mem_lrSpec_iff.mp hμ) (isOneSidedInvertible_iff.mpr (Or.inr hr))
  have hlw_sub_rw : lowerSemiWeylSpec (V†) ⊆ rightSemiWeylSpec (V†) := fun μ hμ ↦
    mem_rightSemiWeylSpec_iff.mpr fun hrw ↦ by
      obtain ⟨hlsf, hidx⟩ := isRightSemiWeyl_iff.mp hrw
      exact (mem_lowerSemiWeylSpec_iff.mp hμ)
        (isLowerSemiWeyl_iff.mpr ⟨hlsf.hasClosedFiniteCoker, hidx⟩)
  have hlb_sub_rb : lowerSemiBrowderSpec (V†) ⊆ rightSemiBrowderSpec (V†) := fun μ hμ ↦
    mem_rightSemiBrowderSpec_iff.mpr fun hrb ↦ by
      obtain ⟨hlsf, hdesc⟩ := isRightSemiBrowder_iff.mp hrb
      exact (mem_lowerSemiBrowderSpec_iff.mp hμ)
        (isLowerSemiBrowder_iff.mpr ⟨hlsf.hasClosedFiniteCoker, hdesc⟩)
  have h3k_sub_rsf := thirdKatoSpec_subset_rightSemiFredholmSpec (V†)
  have hrsf_sub_rw := rightSemiFredholmSpec_subset_rightSemiWeylSpec (V†)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Set.Subset.antisymm ((defectSpec_subset_rightSpec (V†)).trans hsub_sphere_r)
      (hsphere_kato.trans ((katoSpec_subset_lowerSemiFredholmSpec (V†)).trans hlsf_sub_def))
  · exact Set.Subset.antisymm hsub_sphere_r
      (hsphere_kato.trans ((katoSpec_subset_lowerSemiFredholmSpec (V†)).trans
        (hlsf_sub_def.trans (defectSpec_subset_rightSpec (V†)))))
  · exact Set.Subset.antisymm ((lowerSemiFredholmSpec_subset_rightSemiFredholmSpec (V†)).trans
      (hrsf_sub_rw.trans hsub_sphere_rw))
      (hsphere_kato.trans (katoSpec_subset_lowerSemiFredholmSpec (V†)))
  · exact Set.Subset.antisymm (hrsf_sub_rw.trans hsub_sphere_rw)
      (hsphere_kato.trans ((katoSpec_subset_lowerSemiFredholmSpec (V†)).trans
        (lowerSemiFredholmSpec_subset_rightSemiFredholmSpec (V†))))
  · exact Set.Subset.antisymm (hlw_sub_rw.trans hsub_sphere_rw)
      (hsphere_kato.trans ((katoSpec_subset_lowerSemiFredholmSpec (V†)).trans
        (lowerSemiFredholmSpec_subset_lowerSemiWeylSpec (V†))))
  · exact Set.Subset.antisymm hsub_sphere_rw
      (hsphere_kato.trans ((katoSpec_subset_thirdKatoSpec (V†)).trans
        (h3k_sub_rsf.trans hrsf_sub_rw)))
  · exact Set.Subset.antisymm (hlb_sub_rb.trans hsub_sphere_rb)
      (hsphere_kato.trans ((katoSpec_subset_lowerSemiFredholmSpec (V†)).trans
        ((lowerSemiFredholmSpec_subset_lowerSemiWeylSpec (V†)).trans
          (lowerSemiWeylSpec_subset_lowerSemiBrowderSpec (V†)))))
  · exact Set.Subset.antisymm hsub_sphere_rb
      (hsphere_kato.trans ((katoSpec_subset_thirdKatoSpec (V†)).trans
        (h3k_sub_rsf.trans (hrsf_sub_rw.trans
          (rightSemiWeylSpec_subset_rightSemiBrowderSpec (V†))))))
  · exact Set.Subset.antisymm ((katoSpec_subset_sf0Spec (V†)).trans
      ((sf0Spec_subset_lrSpec (V†)).trans (hlr_sub_r.trans hsub_sphere_r))) hsphere_kato
  · exact Set.Subset.antisymm (h3k_sub_rsf.trans (hrsf_sub_rw.trans hsub_sphere_rw))
      (hsphere_kato.trans (katoSpec_subset_thirdKatoSpec (V†)))
  · exact Set.Subset.antisymm ((sf0Spec_subset_lrSpec (V†)).trans (hlr_sub_r.trans hsub_sphere_r))
      (hsphere_kato.trans (katoSpec_subset_sf0Spec (V†)))
  · exact Set.Subset.antisymm (hlr_sub_r.trans hsub_sphere_r)
      (hsphere_kato.trans ((katoSpec_subset_sf0Spec (V†)).trans (sf0Spec_subset_lrSpec (V†))))

theorem isUnit_zero_sub_smul {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {μ : ℂ} (hμ : μ ≠ 0) :
    IsUnit ((0 : H →L[ℂ] H) - μ • ContinuousLinearMap.id ℂ H) := by
  refine ⟨⟨-μ • ContinuousLinearMap.id ℂ H, (-μ)⁻¹ • ContinuousLinearMap.id ℂ H, ?_, ?_⟩, ?_⟩
  · ext x
    simp only [ContinuousLinearMap.mul_def, comp_apply, smul_apply, id_apply,
      ContinuousLinearMap.one_def, smul_smul, mul_inv_cancel₀ (neg_ne_zero.mpr hμ), one_smul]
  · ext x
    simp only [ContinuousLinearMap.mul_def, comp_apply, smul_apply, id_apply,
      ContinuousLinearMap.one_def, smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hμ), one_smul]
  · ext x; simp

theorem spec_zero_subset {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] :
    spec (0 : H →L[ℂ] H) ⊆ {0} := by
  intro μ hμ
  rw [Set.mem_singleton_iff]
  by_contra hne
  exact (mem_spec_iff.mp hμ) (isUnit_zero_sub_smul hne)

theorem svepSet_eq_empty_of_spec_subset_zero {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] {T : H →L[ℂ] H} (hsub : spec T ⊆ {0}) :
    svepSet T = ∅ := by
  rw [svepSet_def, ← ContinuousLinearMap.hasSVEP_iff_svepDefectSet_eq_empty,
    ContinuousLinearMap.hasSVEP_iff]
  intro z₀
  refine ContinuousLinearMap.hasSVEPAt_of_not_accPt_spectrum ?_
  intro hacc
  rw [← spec_eq_spectrum] at hacc
  have hacc0 : AccPt z₀ (𝓟 ({0} : Set ℂ)) := hacc.mono (Filter.principal_mono.mpr hsub)
  rw [accPt_principal_iff_clusterPt] at hacc0
  by_cases hz : z₀ = 0
  · subst hz
    rw [Set.sdiff_self, Filter.principal_empty] at hacc0
    have hnb : (𝓝 (0 : ℂ) ⊓ ⊥).NeBot := hacc0.neBot
    rw [inf_bot_eq] at hnb
    exact hnb.ne rfl
  · have hsing : ({0} \ {z₀} : Set ℂ) = {0} := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_singleton_iff, and_iff_left_iff_imp]
      rintro rfl
      exact Ne.symm hz
    rw [hsing, ← mem_closure_iff_clusterPt, closure_singleton, Set.mem_singleton_iff] at hacc0
    exact hz hacc0

theorem svepSet_zero {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] :
    svepSet (0 : H →L[ℂ] H) = ∅ :=
  svepSet_eq_empty_of_spec_subset_zero spec_zero_subset

theorem zero_mem_katoSpec_zero_L2 : (0 : ℂ) ∈ katoSpec (0 : L2 →L[ℂ] L2) := by
  rw [katoSpec_eq_inter, Set.mem_inter_iff, mem_upperSemiFredholmSpec_iff,
    mem_lowerSemiFredholmSpec_iff, zero_smul, sub_zero]
  refine ⟨fun husf ↦ ?_, fun hlsf ↦ ?_⟩
  · have hker : (0 : L2 →L[ℂ] L2).ker = ⊤ := LinearMap.ker_zero
    have hfin : FiniteDimensional ℂ (⊤ : Submodule ℂ L2) := hker ▸ husf.finite_ker
    have : FiniteDimensional ℂ L2 :=
      (Submodule.topEquiv : (⊤ : Submodule ℂ L2) ≃ₗ[ℂ] L2).finiteDimensional
    exact not_finiteDimensional_L2 this
  · have hran : (0 : L2 →L[ℂ] L2).range = ⊥ := LinearMap.range_zero
    have hcofg : (⊥ : Submodule ℂ L2).CoFG := hran ▸ hlsf.finite_coker
    have hfin : FiniteDimensional ℂ (L2 ⧸ (⊥ : Submodule ℂ L2)) := hcofg
    have : FiniteDimensional ℂ L2 := (Submodule.quotEquivOfEqBot ⊥ rfl).finiteDimensional
    exact not_finiteDimensional_L2 this

theorem drazinSpec_zero {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] :
    drazinSpec (0 : H →L[ℂ] H) = ∅ := by
  ext μ
  simp only [mem_drazinSpec_iff, Set.mem_empty_iff_false, iff_false, not_not]
  by_cases hμ : μ = 0
  · subst hμ
    simp only [zero_smul, sub_zero]
    exact ⟨0, 1, by simp, by simp, by simp⟩
  · exact (isUnit_zero_sub_smul hμ).isDrazinInvertible

theorem spec_subset_zero_of_norm_pow_le_inv_factorial {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H}
    (hpow : ∀ n : ℕ, ‖T ^ n‖ ≤ ((n.factorial : ℝ))⁻¹) :
    spec T ⊆ {0} := by
  intro μ hμ
  rw [Set.mem_singleton_iff]
  by_contra hne
  apply mem_spec_iff.mp hμ
  set S : H →L[ℂ] H := μ⁻¹ • T
  have htend : Tendsto (fun n : ℕ ↦ ‖μ⁻¹‖ ^ n / (n.factorial : ℝ)) atTop (𝓝 0) :=
    (NormedSpace.expSeries_div_hasSum_exp ‖μ⁻¹‖).summable.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := (htend.eventually (Iio_mem_nhds zero_lt_one)).exists_forall_of_atTop
  have hN1 : ‖S ^ (N + 1)‖ < 1 := by
    have hle : ‖S ^ (N + 1)‖ ≤ ‖μ⁻¹‖ ^ (N + 1) / ((N + 1).factorial : ℝ) := by
      rw [smul_pow, norm_smul, norm_pow, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (hpow (N + 1)) (pow_nonneg (norm_nonneg _) _)
    exact hle.trans_lt (hN (N + 1) (Nat.le_succ N))
  have hu_pow : IsUnit ((1 : H →L[ℂ] H) - S ^ (N + 1)) :=
    isUnit_one_sub_of_norm_lt_one hN1
  have hgeom : (1 - S) * (∑ k ∈ Finset.range (N + 1), S ^ k) = 1 - S ^ (N + 1) := by
    have h := mul_geom_sum S (N + 1)
    calc (1 - S) * (∑ k ∈ Finset.range (N + 1), S ^ k)
        = -((S - 1) * (∑ k ∈ Finset.range (N + 1), S ^ k)) := by rw [← neg_mul, neg_sub]
      _ = -(S ^ (N + 1) - 1) := by rw [h]
      _ = 1 - S ^ (N + 1) := neg_sub _ _
  have hcomm : Commute (1 - S) (∑ k ∈ Finset.range (N + 1), S ^ k) := by
    have h1 := geom_sum_mul S (N + 1)
    have h2 := mul_geom_sum S (N + 1)
    rw [Commute, SemiconjBy]
    calc (1 - S) * (∑ k ∈ Finset.range (N + 1), S ^ k)
        = -((S - 1) * (∑ k ∈ Finset.range (N + 1), S ^ k)) := by rw [← neg_mul, neg_sub]
      _ = -((∑ k ∈ Finset.range (N + 1), S ^ k) * (S - 1)) := by rw [h2, ← h1]
      _ = (∑ k ∈ Finset.range (N + 1), S ^ k) * (1 - S) := by rw [← mul_neg, neg_sub]
  have hu_sub : IsUnit (1 - S) := by
    rw [← hgeom] at hu_pow
    exact (hcomm.isUnit_mul_iff.mp hu_pow).1
  have heq : T - μ • ContinuousLinearMap.id ℂ H = (-μ) • (1 - S) := by
    ext x
    simp only [sub_apply, smul_apply, id_apply, ContinuousLinearMap.one_def, S]
    rw [smul_sub, smul_smul, neg_mul, mul_inv_cancel₀ hne]
    module
  rw [heq]
  obtain ⟨u, hu⟩ := hu_sub
  refine ⟨⟨(-μ) • (u : H →L[ℂ] H), (-μ)⁻¹ • (↑u⁻¹ : H →L[ℂ] H), ?_, ?_⟩, ?_⟩
  · rw [smul_mul_smul_comm, mul_inv_cancel₀ (neg_ne_zero.mpr hne), Units.mul_inv, one_smul]
  · rw [smul_mul_smul_comm, inv_mul_cancel₀ (neg_ne_zero.mpr hne), Units.inv_mul, one_smul]
  · simp [hu]

/-! ### 2. Concrete Shift and Embedding Operators on $\ell^2$ -/

/-- Isometric pushforward $\ell^2(\alpha, \mathbb{C}) \to \ell^2(\beta, \mathbb{C})$ induced by
an injective map $f : \alpha \to \beta$, extending by zero outside $\mathrm{range}(f)$. -/
def lpInject {α β : Type*} (f : α → β) (hf : Function.Injective f) :
    lp (fun _ : α ↦ ℂ) 2 →L[ℂ] lp (fun _ : β ↦ ℂ) 2 := by
  classical
  have hmem_fn : ∀ x : lp (fun _ : α ↦ ℂ) 2,
      Memℓp (fun b : β ↦ if h : ∃ a, f a = b then x h.choose else 0) 2 := by
    intro x
    have hmem : Memℓp (x : α → ℂ) 2 := lp.memℓp x
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hmem ⊢
    rw [← hf.summable_iff]
    · convert hmem using 1
      funext a
      change ‖if h : ∃ a', f a' = f a then x h.choose else 0‖ ^ (2 : ℝ≥0∞).toReal =
        ‖x a‖ ^ (2 : ℝ≥0∞).toReal
      have hex : ∃ a', f a' = f a := ⟨a, rfl⟩
      rw [dite_eq_left hex, hf hex.choose_spec]
    · intro b hb
      have hnot : ¬ ∃ a, f a = b := fun ⟨a, ha⟩ ↦ hb ⟨a, ha⟩
      simp [hnot]
  have hnorm_eq : ∀ x : lp (fun _ : α ↦ ℂ) 2,
      ‖(⟨fun b : β ↦ if h : ∃ a, f a = b then x h.choose else 0, hmem_fn x⟩ :
        lp (fun _ : β ↦ ℂ) 2)‖ = ‖x‖ := by
    intro x
    rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal),
      lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    congr 1
    rw [← hf.tsum_eq]
    · congr 1; funext a
      have hex : ∃ a', f a' = f a := ⟨a, rfl⟩
      change ‖if h : ∃ a', f a' = f a then x h.choose else 0‖ ^ (2 : ℝ≥0∞).toReal =
        ‖x a‖ ^ (2 : ℝ≥0∞).toReal
      rw [dite_eq_left hex, hf hex.choose_spec]
    · intro b hb
      by_contra hnot
      have h0 : ‖(if h : ∃ a, f a = b then x h.choose else 0)‖ ^ (2 : ℝ≥0∞).toReal = 0 := by
        have hne : ¬ ∃ a, f a = b := fun ⟨a, ha⟩ ↦ hnot ⟨a, ha⟩
        simp [hne]
      exact hb h0
  let L : lp (fun _ : α ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : β ↦ ℂ) 2 :=
    { toFun := fun x ↦ ⟨fun b ↦ if h : ∃ a, f a = b then x h.choose else 0, hmem_fn x⟩
      map_add' := fun x y ↦ by
        ext b; simp only [lp.coeFn_add, Pi.add_apply]
        split_ifs with h <;> simp
      map_smul' := fun c x ↦ by
        ext b; simp only [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply]
        split_ifs with h <;> simp }
  exact L.mkContinuous 1 fun x ↦ by rw [one_mul]; exact (hnorm_eq x).le

theorem lpInject_apply_image {α β : Type*} (f : α → β) (hf : Function.Injective f)
    (x : lp (fun _ : α ↦ ℂ) 2) (a : α) : lpInject f hf x (f a) = x a := by
  classical
  change (if h : ∃ a', f a' = f a then x h.choose else 0) = x a
  have hex : ∃ a', f a' = f a := ⟨a, rfl⟩
  rw [dite_eq_left hex, hf hex.choose_spec]

theorem lpInject_apply_not_mem {α β : Type*} (f : α → β) (hf : Function.Injective f)
    (x : lp (fun _ : α ↦ ℂ) 2) {b : β} (hb : ∀ a, f a ≠ b) : lpInject f hf x b = 0 := by
  classical
  change (if h : ∃ a', f a' = b then x h.choose else 0) = 0
  have hnot : ¬ ∃ a', f a' = b := fun ⟨a, ha⟩ ↦ hb a ha
  simp [hnot]

theorem norm_lpInject {α β : Type*} (f : α → β) (hf : Function.Injective f)
    (x : lp (fun _ : α ↦ ℂ) 2) : ‖lpInject f hf x‖ = ‖x‖ := by
  classical
  rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal),
    lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  congr 1
  rw [← hf.tsum_eq]
  · congr 1; funext a; rw [lpInject_apply_image]
  · intro b hb
    by_contra hnot
    have h0 : ‖lpInject f hf x b‖ ^ (2 : ℝ≥0∞).toReal = 0 := by
      rw [lpInject_apply_not_mem f hf x (fun a ha ↦ hnot ⟨a, ha⟩)]
      simp
    exact hb h0

theorem lpInject_single {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (a : α) (c : ℂ) :
    lpInject f hf (lp.single 2 a c) = lp.single 2 (f a) c := by
  ext b
  by_cases h : b = f a
  · subst h; rw [lpInject_apply_image, lp.single_apply_self, lp.single_apply_self]
  · simp only [lp.single_apply, Pi.single_eq_of_ne h]
    by_cases hex : ∃ a', f a' = b
    · obtain ⟨a', rfl⟩ := hex
      have hne : a' ≠ a := fun ha ↦ h (congrArg f ha)
      rw [lpInject_apply_image]
      simp [lp.single_apply, hne]
    · exact lpInject_apply_not_mem f hf _ (fun a' ha' ↦ hex ⟨a', ha'⟩)

/-- The even-slot isometry on $\ell^2$: $(x_0, x_1, \dots) \mapsto (x_0, 0, x_1, 0, \dots)$
(1-based: $\{x_1, x_2, \dots\} \mapsto \{x_1, 0, x_2, 0, \dots\}$). -/
def evenSlotIsometry : L2 →L[ℂ] L2 :=
  lpInject (fun i : ℕ ↦ 2 * i) (fun _ _ h ↦ by dsimp at h; omega)

@[simp] theorem evenSlotIsometry_apply_even (x : L2) (i : ℕ) :
    evenSlotIsometry x (2 * i) = x i :=
  lpInject_apply_image (fun j : ℕ ↦ 2 * j) (fun _ _ h ↦ by dsimp at h; omega) x i

@[simp] theorem evenSlotIsometry_apply_odd (x : L2) (i : ℕ) :
    evenSlotIsometry x (2 * i + 1) = 0 :=
  lpInject_apply_not_mem (fun j : ℕ ↦ 2 * j) (fun _ _ h ↦ by dsimp at h; omega) x
    (fun _ ↦ by dsimp; omega)

theorem norm_evenSlotIsometry (x : L2) : ‖evenSlotIsometry x‖ = ‖x‖ :=
  norm_lpInject (fun j : ℕ ↦ 2 * j) (fun _ _ h ↦ by dsimp at h; omega) x

theorem evenSlotIsometry_single (i : ℕ) (c : ℂ) :
    evenSlotIsometry (lp.single 2 i c) = lp.single 2 (2 * i) c :=
  lpInject_single (fun j : ℕ ↦ 2 * j) (fun _ _ h ↦ by dsimp at h; omega) i c

/-- The odd-slot isometry on $\ell^2$: $(x_0, x_1, \dots) \mapsto (0, x_0, 0, x_1, \dots)$
(1-based: $\{x_1, x_2, \dots\} \mapsto \{0, x_1, 0, x_2, \dots\}$). -/
def oddSlotIsometry : L2 →L[ℂ] L2 :=
  lpInject (fun i : ℕ ↦ 2 * i + 1) (fun _ _ h ↦ by dsimp at h; omega)

@[simp] theorem oddSlotIsometry_apply_even (x : L2) (i : ℕ) :
    oddSlotIsometry x (2 * i) = 0 :=
  lpInject_apply_not_mem (fun j : ℕ ↦ 2 * j + 1) (fun _ _ h ↦ by dsimp at h; omega) x
    (fun _ ↦ by dsimp; omega)

@[simp] theorem oddSlotIsometry_apply_odd (x : L2) (i : ℕ) :
    oddSlotIsometry x (2 * i + 1) = x i :=
  lpInject_apply_image (fun j : ℕ ↦ 2 * j + 1) (fun _ _ h ↦ by dsimp at h; omega) x i

theorem norm_oddSlotIsometry (x : L2) : ‖oddSlotIsometry x‖ = ‖x‖ :=
  norm_lpInject (fun j : ℕ ↦ 2 * j + 1) (fun _ _ h ↦ by dsimp at h; omega) x

theorem oddSlotIsometry_single (i : ℕ) (c : ℂ) :
    oddSlotIsometry (lp.single 2 i c) = lp.single 2 (2 * i + 1) c :=
  lpInject_single (fun j : ℕ ↦ 2 * j + 1) (fun _ _ h ↦ by dsimp at h; omega) i c

/-- The even-coordinate extraction coisometry $S = \mathrm{oddSlotIsometry}^\dagger$ on $\ell^2$:
$(x_0, x_1, x_2, \dots) \mapsto (x_1, x_3, x_5, \dots)$ (1-based:
$\{x_1, x_2, x_3, \dots\} \mapsto \{x_2, x_4, x_6, \dots\}$). -/
def evenExtractShift : L2 →L[ℂ] L2 := oddSlotIsometry†

theorem evenExtractShift_def : evenExtractShift = oddSlotIsometry† := by rfl

@[simp] theorem adjoint_oddSlotIsometry : oddSlotIsometry† = evenExtractShift := by rfl

@[simp] theorem adjoint_evenExtractShift : evenExtractShift† = oddSlotIsometry :=
  ContinuousLinearMap.adjoint_adjoint oddSlotIsometry

theorem lp_apply_eq_inner_single {α : Type*} [DecidableEq α]
    (x : lp (fun _ : α ↦ ℂ) 2) (a : α) :
    x a = ⟪lp.single 2 a (1 : ℂ), x⟫_ℂ := by
  rw [lp.inner_eq_tsum, tsum_eq_single a]
  · simp
  · intro b hb; simp [lp.single_apply, hb]

@[simp] theorem evenExtractShift_apply (x : L2) (i : ℕ) :
    evenExtractShift x i = x (2 * i + 1) := by
  rw [lp_apply_eq_inner_single, evenExtractShift_def,
    ContinuousLinearMap.adjoint_inner_right, oddSlotIsometry_single,
    ← lp_apply_eq_inner_single]

theorem oddExtractShift_apply (x : L2) (i : ℕ) :
    (evenSlotIsometry†) x i = x (2 * i) := by
  rw [lp_apply_eq_inner_single, ContinuousLinearMap.adjoint_inner_right,
    evenSlotIsometry_single, ← lp_apply_eq_inner_single]

theorem surjective_evenExtractShift : Function.Surjective evenExtractShift := by
  intro y
  refine ⟨oddSlotIsometry y, ?_⟩
  ext i; simp

theorem surjective_oddExtractShift : Function.Surjective (evenSlotIsometry†) := by
  intro y
  refine ⟨evenSlotIsometry y, ?_⟩
  ext i; rw [oddExtractShift_apply, evenSlotIsometry_apply_even]

theorem not_cofg_evenSlotIsometry : ¬ evenSlotIsometry.range.CoFG :=
  not_cofg_of_surjective_comp_eq_zero surjective_evenExtractShift
    (ContinuousLinearMap.ext fun x ↦ by ext i; simp)

theorem not_cofg_oddSlotIsometry : ¬ oddSlotIsometry.range.CoFG :=
  not_cofg_of_surjective_comp_eq_zero surjective_oddExtractShift
    (ContinuousLinearMap.ext fun x ↦ by
      ext i; rw [comp_apply, oddExtractShift_apply, oddSlotIsometry_apply_even]; simp)

theorem not_cofg_oddSlotIsometry_sq : ¬ (oddSlotIsometry ^ 2).range.CoFG :=
  not_cofg_of_surjective_comp_eq_zero surjective_oddExtractShift
    (ContinuousLinearMap.ext fun x ↦ by
      ext i
      rw [comp_apply, pow_two, ContinuousLinearMap.mul_def, comp_apply,
        oddExtractShift_apply, oddSlotIsometry_apply_even]
      simp)

end

end Papers.arxiv_0906_5055
