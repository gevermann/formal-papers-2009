module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shifang Zhang, Huaijie Zhong, and Junde Wu, "Fredholm Perturbation of Spectra of 2x2 Upper
Triangular Matrix", arXiv:0906.5056 (v1), https://arxiv.org/abs/0906.5056.
Original paper copyright (c) 2009 the authors, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.Fredholm.SemiWeylSpectra
public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.Analysis.InnerProductSpace.OrthogonalSum

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint

/-!
# Upper Triangular `2 × 2` Operator Matrices and Preliminary Structural Lemmas

This module defines the `2 × 2` upper triangular operator matrix
`M_C = [[A, C], [0, B]]` on the Hilbert direct sum `WithLp 2 (H × K)` using
`ContinuousLinearMap.blockOp`, establishes its algebraic, adjoint, shift, kernel, range,
semi-Fredholm, Fredholm, and compact-block properties, and proves Lemma 4 of
Shifang Zhang, Huaijie Zhong, and Junde Wu, *Fredholm Perturbation of Spectra of `2 × 2`
Upper Triangular Matrix* (`arXiv:0906.5056v1`).

## Main declarations

- `Papers.«arxiv-0906.5056».upperTriangularOp`: the upper triangular `2 × 2` operator matrix
  $M_C = \begin{pmatrix} A & C \\ 0 & B \end{pmatrix}$ on `WithLp 2 (H × K)`.
- `Papers.«arxiv-0906.5056».upperTriangularOp_sub_smul_one`:
  $M_C - \lambda I = \begin{pmatrix} A - \lambda I & C \\ 0 & B - \lambda I \end{pmatrix}$.
- `Papers.«arxiv-0906.5056».adjoint_upperTriangularOp_conj`: unitary conjugation identifying
  $(M_C)^*$ with $\begin{pmatrix} B^* & C^* \\ 0 & A^* \end{pmatrix}$.
- `Papers.«arxiv-0906.5056».isUpperSemiFredholm_left_of_upperTriangularOp`,
  `Papers.«arxiv-0906.5056».isLowerSemiFredholm_right_of_upperTriangularOp`,
  `Papers.«arxiv-0906.5056».isLeftInvertible_left_of_upperTriangularOp`,
  `Papers.«arxiv-0906.5056».isRightInvertible_right_of_upperTriangularOp`:
  inheritance of upper/lower semi-Fredholm and one-sided invertibility by diagonal blocks.
- `Papers.«arxiv-0906.5056».isFredholm_upperTriangularOp_of_both`,
  `Papers.«arxiv-0906.5056».index_upperTriangularOp_of_both`,
  `Papers.«arxiv-0906.5056».isFredholm_upperTriangularOp_iff_right_of_isFredholm_left`,
  `Papers.«arxiv-0906.5056».isFredholm_upperTriangularOp_iff_left_of_isFredholm_right`,
  `Papers.«arxiv-0906.5056».isUpperSemiFredholm_upperTriangularOp_iff_right_of_isFredholm_left`,
  `Papers.«arxiv-0906.5056».isLowerSemiFredholm_upperTriangularOp_iff_left_of_isFredholm_right`:
  block Fredholm and semi-Fredholm transfer properties.
- `Papers.«arxiv-0906.5056».not_isSemiFredholm_upperTriangularOp_of_isCompactOperator`: Lemma 4.

## Source correspondence

`main.tex` (`arXiv:0906.5056v1`):
- Section 1 (lines 116–117): `upperTriangularOp`, `upperTriangularOp_def`,
  `upperTriangularOp_apply`, `upperTriangularOp_sub_smul_one`.
- Section 2, Lemma 4 (lines 381–404):
  `not_isSemiFredholm_upperTriangularOp_of_isCompactOperator_right`,
  `not_isSemiFredholm_upperTriangularOp_of_isCompactOperator_left`,
  `not_isSemiFredholm_upperTriangularOp_of_isCompactOperator`.
-/

open ContinuousLinearMap Module Set Submodule
open scoped ENNReal InnerProduct InnerProductSpace

namespace Papers.arxiv_0906_5056
public noncomputable section

/-! ### 1. Definition and Basic Calculus of Upper Triangular Operator Matrices -/

section UpperTriangularDef

variable {𝕜 H K : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup H] [NormedSpace 𝕜 H]
  [SeminormedAddCommGroup K] [NormedSpace 𝕜 K]

/-- The `2 × 2` upper triangular operator matrix $M_C = \begin{pmatrix} A & C \\ 0 & B
\end{pmatrix}$ on the `L²` Hilbert direct sum `WithLp 2 (H × K)`. -/
@[expose] def upperTriangularOp (A : H →L[𝕜] H) (B : K →L[𝕜] K) (C : K →L[𝕜] H) :
    WithLp 2 (H × K) →L[𝕜] WithLp 2 (H × K) :=
  blockOp A C 0 B

/-- Definitional unfolding of `upperTriangularOp`. -/
theorem upperTriangularOp_def (A : H →L[𝕜] H) (B : K →L[𝕜] K) (C : K →L[𝕜] H) :
    upperTriangularOp A B C = blockOp A C 0 B := rfl

/-- Pointwise evaluation of `upperTriangularOp`. -/
@[simp, grind =] theorem upperTriangularOp_apply (A : H →L[𝕜] H) (B : K →L[𝕜] K) (C : K →L[𝕜] H)
    (x : WithLp 2 (H × K)) :
    upperTriangularOp A B C x = WithLp.toLp 2 (A x.fst + C x.snd, B x.snd) := by
  simp [upperTriangularOp, blockOp_apply]

/-- Spectral shift of an upper triangular operator matrix:
$M_C - \lambda I = \begin{pmatrix} A - \lambda I & C \\ 0 & B - \lambda I \end{pmatrix}$. -/
@[simp, grind =] theorem upperTriangularOp_sub_smul_one (A : H →L[𝕜] H) (B : K →L[𝕜] K)
    (C : K →L[𝕜] H) (μ : 𝕜) :
    upperTriangularOp A B C - μ • (1 : WithLp 2 (H × K) →L[𝕜] WithLp 2 (H × K)) =
      upperTriangularOp (A - μ • (1 : H →L[𝕜] H)) (B - μ • (1 : K →L[𝕜] K)) C := by
  ext x
  apply WithLp.ofLp_injective 2
  refine Prod.ext ?_ ?_
  · simp only [sub_apply, upperTriangularOp_apply, smul_apply, one_apply_eq_self, WithLp.ofLp_sub,
      WithLp.ofLp_smul, WithLp.ofLp_toLp, Prod.fst_sub, Prod.smul_fst]
    abel
  · simp

end UpperTriangularDef

section ProdL2Swap

/-- The coordinate-swap linear isometry equivalence `WithLp 2 (H × K) ≃ₗᵢ[𝕜] WithLp 2 (K × H)`. -/
@[expose] def prodL2Swap (𝕜 H K : Type*) [Semiring 𝕜]
    [SeminormedAddCommGroup H] [SeminormedAddCommGroup K]
    [Module 𝕜 H] [Module 𝕜 K] :
    WithLp 2 (H × K) ≃ₗᵢ[𝕜] WithLp 2 (K × H) where
  toFun x := WithLp.toLp 2 (x.snd, x.fst)
  invFun y := WithLp.toLp 2 (y.snd, y.fst)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    change ‖WithLp.toLp 2 (x.snd, x.fst)‖ = ‖x‖
    rw [WithLp.prod_norm_eq_add (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal),
      WithLp.prod_norm_eq_add (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    change (‖x.snd‖ ^ (2 : ℝ≥0∞).toReal + ‖x.fst‖ ^ (2 : ℝ≥0∞).toReal) ^ (1 / (2 : ℝ≥0∞).toReal) =
      (‖x.fst‖ ^ (2 : ℝ≥0∞).toReal + ‖x.snd‖ ^ (2 : ℝ≥0∞).toReal) ^ (1 / (2 : ℝ≥0∞).toReal)
    rw [add_comm]

@[simp, grind =] theorem prodL2Swap_apply {𝕜 H K : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup H] [SeminormedAddCommGroup K]
    [Module 𝕜 H] [Module 𝕜 K] (x : WithLp 2 (H × K)) :
    prodL2Swap 𝕜 H K x = WithLp.toLp 2 (x.snd, x.fst) := rfl

@[simp, grind =] theorem prodL2Swap_symm_apply {𝕜 H K : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup H] [SeminormedAddCommGroup K]
    [Module 𝕜 H] [Module 𝕜 K] (y : WithLp 2 (K × H)) :
    (prodL2Swap 𝕜 H K).symm y = WithLp.toLp 2 (y.snd, y.fst) := rfl

end ProdL2Swap

/-! ### 2. Adjoint Duality, Block Compactness, and Semi-Fredholm Inheritance -/

section BlockStructure

variable {𝕜 H K : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

/-- Conjugating `(upperTriangularOp A B C)†` by the coordinate swap produces
`upperTriangularOp (B†) (A†) (C†)`. -/
theorem adjoint_upperTriangularOp_conj (A : H →L[𝕜] H) (B : K →L[𝕜] K) (C : K →L[𝕜] H) :
    ((prodL2Swap 𝕜 H K).toContinuousLinearEquiv : WithLp 2 (H × K) →L[𝕜] WithLp 2 (K × H)).comp
      ((upperTriangularOp A B C)†.comp
        ((prodL2Swap 𝕜 H K).symm.toContinuousLinearEquiv :
          WithLp 2 (K × H) →L[𝕜] WithLp 2 (H × K))) =
      upperTriangularOp (B†) (A†) (C†) := by
  rw [upperTriangularOp_def, upperTriangularOp_def, adjoint_blockOp, map_zero]
  ext x
  simp [add_comm]

/-- Block compactness: `blockOp A B C D` is compact if all four blocks are compact. -/
theorem isCompactOperator_blockOp {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
    [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
    {A : E₁ →L[𝕜] F₁} {B : E₂ →L[𝕜] F₁} {C : E₁ →L[𝕜] F₂} {D : E₂ →L[𝕜] F₂}
    (hA : IsCompactOperator A) (hB : IsCompactOperator B)
    (hC : IsCompactOperator C) (hD : IsCompactOperator D) :
    IsCompactOperator (blockOp A B C D) := by
  rw [blockOp_def]
  have hAB : IsCompactOperator
      ((A ∘L WithLp.fstL 2 𝕜 E₁ E₂ + B ∘L WithLp.sndL 2 𝕜 E₁ E₂ :
        WithLp 2 (E₁ × E₂) →L[𝕜] F₁) : WithLp 2 (E₁ × E₂) → F₁) :=
    (hA.comp_clm _).add (hB.comp_clm _)
  have hCD : IsCompactOperator
      ((C ∘L WithLp.fstL 2 𝕜 E₁ E₂ + D ∘L WithLp.sndL 2 𝕜 E₁ E₂ :
        WithLp 2 (E₁ × E₂) →L[𝕜] F₂) : WithLp 2 (E₁ × E₂) → F₂) :=
    (hC.comp_clm _).add (hD.comp_clm _)
  let T₁ : WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (F₁ × F₂) :=
    WithLp.inlL 2 𝕜 F₁ F₂ ∘L (A ∘L WithLp.fstL 2 𝕜 E₁ E₂ + B ∘L WithLp.sndL 2 𝕜 E₁ E₂)
  let T₂ : WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (F₁ × F₂) :=
    WithLp.inrL 2 𝕜 F₁ F₂ ∘L (C ∘L WithLp.fstL 2 𝕜 E₁ E₂ + D ∘L WithLp.sndL 2 𝕜 E₁ E₂)
  have h1 : IsCompactOperator (T₁ : WithLp 2 (E₁ × E₂) → WithLp 2 (F₁ × F₂)) :=
    hAB.clm_comp (WithLp.inlL 2 𝕜 F₁ F₂)
  have h2 : IsCompactOperator (T₂ : WithLp 2 (E₁ × E₂) → WithLp 2 (F₁ × F₂)) :=
    hCD.clm_comp (WithLp.inrL 2 𝕜 F₁ F₂)
  change IsCompactOperator ⇑(T₁ + T₂)
  rw [FunLike.coe_add]
  exact h1.add h2

/-- If $M_C \in \Phi_+(H \oplus K)$, then $A \in \Phi_+(H)$. -/
theorem isUpperSemiFredholm_left_of_upperTriangularOp {A : H →L[𝕜] H} {B : K →L[𝕜] K}
    {C : K →L[𝕜] H} (hM : (upperTriangularOp A B C).IsUpperSemiFredholm) :
    A.IsUpperSemiFredholm := by
  rw [isUpperSemiFredholm_iff_isClosed_range_and_finite_ker]
  refine ⟨?_, ?_⟩
  · have hinj_emb : IsClosed ((WithLp.inlL 2 𝕜 H K).range : Set (WithLp 2 (H × K))) := by
      have hker : ((WithLp.inlL 2 𝕜 H K).range : Set (WithLp 2 (H × K))) =
          ((WithLp.sndL 2 𝕜 H K).ker : Set (WithLp 2 (H × K))) := by
        ext x
        simp only [SetLike.mem_coe, LinearMap.mem_range, coe_coe, WithLp.inlL_apply,
          LinearMap.mem_ker, WithLp.sndL_apply]
        refine ⟨fun ⟨h, hh⟩ ↦ by rw [← hh]; rfl, fun hx ↦ ⟨x.fst, ?_⟩⟩
        exact WithLp.ofLp_injective 2 (Prod.ext rfl hx.symm)
      rw [hker]
      exact (WithLp.sndL 2 𝕜 H K).isClosed_ker
    have hcomp_closed : IsClosed
        (((upperTriangularOp A B C).comp (WithLp.inlL 2 𝕜 H K)).range :
          Set (WithLp 2 (H × K))) := by
      have hinl_up : (WithLp.inlL 2 𝕜 H K).IsUpperSemiFredholm := by
        rw [isUpperSemiFredholm_iff_isClosed_range_and_finite_ker]
        refine ⟨hinj_emb, ?_⟩
        have hker0 : (WithLp.inlL 2 𝕜 H K).ker = ⊥ := by
          rw [Submodule.eq_bot_iff]
          intro h hh
          have h1 := congrArg (fun p : WithLp 2 (H × K) ↦ p.fst) (LinearMap.mem_ker.mp hh)
          simpa using h1
        rw [hker0]; infer_instance
      exact (hM.comp hinl_up).isClosed_range
    have hpre : (A.range : Set H) =
        (WithLp.inlL 2 𝕜 H K) ⁻¹'
          (((upperTriangularOp A B C).comp (WithLp.inlL 2 𝕜 H K)).range :
            Set (WithLp 2 (H × K))) := by
      ext y
      simp only [SetLike.mem_coe, LinearMap.mem_range, coe_coe, Set.mem_preimage,
        comp_apply, WithLp.inlL_apply, upperTriangularOp_apply]
      refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, by simp [hx]⟩, fun ⟨x, hx⟩ ↦ ⟨x, ?_⟩⟩
      simpa using congrArg (fun p : WithLp 2 (H × K) ↦ p.fst) hx
    rw [hpre]
    exact hcomp_closed.preimage (WithLp.inlL 2 𝕜 H K).continuous
  · have : FiniteDimensional 𝕜 (upperTriangularOp A B C).ker := hM.finite_ker
    let ι : A.ker →ₗ[𝕜] (upperTriangularOp A B C).ker :=
      { toFun := fun x ↦ ⟨WithLp.toLp 2 (x.1, 0), by
          rw [LinearMap.mem_ker]; simp⟩
        map_add' := fun _ _ ↦ Subtype.ext (WithLp.ofLp_injective 2 (by simp))
        map_smul' := fun _ _ ↦ Subtype.ext (WithLp.ofLp_injective 2 (by simp)) }
    have hinj : Function.Injective ι := fun x y hxy ↦
      Subtype.ext (by
        simpa [ι] using congrArg (fun p : (upperTriangularOp A B C).ker ↦ p.1.fst) hxy)
    exact FiniteDimensional.of_injective ι hinj

/-- If $M_C \in \Phi_-(H \oplus K)$, then $B \in \Phi_-(K)$. -/
theorem isLowerSemiFredholm_right_of_upperTriangularOp {A : H →L[𝕜] H} {B : K →L[𝕜] K}
    {C : K →L[𝕜] H} (hM : (upperTriangularOp A B C).IsLowerSemiFredholm) :
    B.IsLowerSemiFredholm := by
  have hM' : ((upperTriangularOp A B C)†).IsUpperSemiFredholm :=
    (isUpperSemiFredholm_adjoint_iff _).mpr hM
  have hconj : (upperTriangularOp (B†) (A†) (C†)).IsUpperSemiFredholm := by
    rw [← adjoint_upperTriangularOp_conj]
    exact (hM'.comp_equiv (prodL2Swap 𝕜 H K).symm.toContinuousLinearEquiv).equiv_comp
      (prodL2Swap 𝕜 H K).toContinuousLinearEquiv
  exact (isUpperSemiFredholm_adjoint_iff B).mp
    (isUpperSemiFredholm_left_of_upperTriangularOp hconj)

omit [CompleteSpace H] [CompleteSpace K] in
/-- If $M_C \in G_l(H \oplus K)$, then $A \in G_l(H)$. -/
theorem isLeftInvertible_left_of_upperTriangularOp {A : H →L[𝕜] H} {B : K →L[𝕜] K}
    {C : K →L[𝕜] H} (hM : (upperTriangularOp A B C).IsLeftInvertible) :
    A.IsLeftInvertible := by
  obtain ⟨L, hL⟩ := hM
  refine ⟨WithLp.fstL 2 𝕜 H K ∘L L ∘L WithLp.inlL 2 𝕜 H K, ?_⟩
  ext x
  have hx := DFunLike.congr_fun hL (WithLp.toLp 2 (x, (0 : K)))
  have hfst := congrArg (fun p : WithLp 2 (H × K) ↦ p.fst) hx
  simpa using hfst

omit [CompleteSpace H] [CompleteSpace K] in
/-- If $M_C \in G_r(H \oplus K)$, then $B \in G_r(K)$. -/
theorem isRightInvertible_right_of_upperTriangularOp {A : H →L[𝕜] H} {B : K →L[𝕜] K}
    {C : K →L[𝕜] H} (hM : (upperTriangularOp A B C).IsRightInvertible) :
    B.IsRightInvertible := by
  obtain ⟨R, hR⟩ := hM
  refine ⟨WithLp.sndL 2 𝕜 H K ∘L R ∘L WithLp.inrL 2 𝕜 H K, ?_⟩
  ext y
  have hy := DFunLike.congr_fun hR (WithLp.toLp 2 ((0 : H), y))
  have hsnd := congrArg (fun p : WithLp 2 (H × K) ↦ p.snd) hy
  simpa using hsnd

omit [CompleteSpace H] [CompleteSpace K] in
/-- Block diagonal operator `blockOp A 0 0 B` has nullity `A.nullity + B.nullity`. -/
theorem nullity_blockOp_diag (A : H →L[𝕜] H) (B : K →L[𝕜] K) :
    (blockOp A 0 0 B).nullity = A.nullity + B.nullity := by
  let e : (blockOp A 0 0 B).ker ≃ₗ[𝕜] A.ker × B.ker :=
    { toFun := fun x ↦
        (⟨x.1.fst, by
          have h : blockOp A 0 0 B x.1 = 0 := LinearMap.mem_ker.mp x.2
          have hf := congrArg (fun p : WithLp 2 (H × K) ↦ p.fst) h
          simp only [blockOp_apply, zero_apply, add_zero, WithLp.toLp_fst, WithLp.zero_fst] at hf
          exact LinearMap.mem_ker.mpr hf⟩,
         ⟨x.1.snd, by
          have h : blockOp A 0 0 B x.1 = 0 := LinearMap.mem_ker.mp x.2
          have hs := congrArg (fun p : WithLp 2 (H × K) ↦ p.snd) h
          simp only [blockOp_apply, zero_apply, zero_add, WithLp.toLp_snd, WithLp.zero_snd] at hs
          exact LinearMap.mem_ker.mpr hs⟩)
      invFun := fun p ↦ ⟨WithLp.toLp 2 (p.1.1, p.2.1), by
        rw [LinearMap.mem_ker]; apply WithLp.ofLp_injective 2
        refine Prod.ext ?_ ?_ <;> simp⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (WithLp.ofLp_injective 2 rfl)
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [nullity_def, nullity_def, nullity_def, LinearMap.nullity_def, LinearMap.nullity_def,
    LinearMap.nullity_def]
  have h1 := congrArg Cardinal.toENat e.lift_rank_eq
  rw [Cardinal.toENat_lift, Cardinal.toENat_lift] at h1
  rw [h1, rank_prod, map_add, Cardinal.toENat_lift, Cardinal.toENat_lift]

omit [CompleteSpace H] [CompleteSpace K] in
/-- Block diagonal operator `blockOp A 0 0 B` has deficiency `A.deficiency + B.deficiency`. -/
theorem deficiency_blockOp_diag (A : H →L[𝕜] H) (B : K →L[𝕜] K) :
    (blockOp A 0 0 B).deficiency = A.deficiency + B.deficiency := by
  let f : WithLp 2 (H × K) →ₗ[𝕜] (H ⧸ A.range) × (K ⧸ B.range) :=
    (A.range.mkQ.comp (WithLp.fstL 2 𝕜 H K).toLinearMap).prod
      (B.range.mkQ.comp (WithLp.sndL 2 𝕜 H K).toLinearMap)
  have hsurj : Function.Surjective f := by
    rintro ⟨q₁, q₂⟩
    obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
    obtain ⟨k, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
    exact ⟨WithLp.toLp 2 (h, k), rfl⟩
  have hker : LinearMap.ker f = (blockOp A 0 0 B).range := by
    ext x
    rw [LinearMap.mem_ker]
    have hprod : f x = 0 ↔ A.range.mkQ x.fst = 0 ∧ B.range.mkQ x.snd = 0 := Prod.ext_iff
    rw [hprod, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.Quotient.mk_eq_zero]
    simp only [LinearMap.mem_range, coe_coe, blockOp_apply, zero_apply, add_zero, zero_add]
    refine ⟨fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨WithLp.toLp 2 (a, b), ?_⟩, fun ⟨y, hy⟩ ↦ ?_⟩
    · exact WithLp.ofLp_injective 2 (Prod.ext ha hb)
    · exact ⟨⟨y.fst, by simpa using congrArg (fun p : WithLp 2 (H × K) ↦ p.fst) hy⟩,
        ⟨y.snd, by simpa using congrArg (fun p : WithLp 2 (H × K) ↦ p.snd) hy⟩⟩
  let eqv : (WithLp 2 (H × K) ⧸ (blockOp A 0 0 B).range) ≃ₗ[𝕜] (H ⧸ A.range) × (K ⧸ B.range) :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans (LinearMap.quotKerEquivOfSurjective f hsurj)
  rw [deficiency_def, deficiency_def, deficiency_def, LinearMap.deficiency_def,
    LinearMap.deficiency_def, LinearMap.deficiency_def]
  have h1 := congrArg Cardinal.toENat eqv.lift_rank_eq
  rw [Cardinal.toENat_lift, Cardinal.toENat_lift] at h1
  rw [h1, rank_prod, map_add, Cardinal.toENat_lift, Cardinal.toENat_lift]

omit [CompleteSpace H] [CompleteSpace K] in
/-- A block diagonal operator `blockOp A 0 0 B` has closed range iff both `A` and `B` do. -/
theorem isClosed_range_blockOp_diag_iff (A : H →L[𝕜] H) (B : K →L[𝕜] K) :
    IsClosed ((blockOp A 0 0 B).range : Set (WithLp 2 (H × K))) ↔
      IsClosed (A.range : Set H) ∧ IsClosed (B.range : Set K) := by
  let homeo := (WithLp.prodContinuousLinearEquiv 2 𝕜 H K).toHomeomorph
  have hset : ((blockOp A 0 0 B).range : Set (WithLp 2 (H × K))) =
      homeo ⁻¹' ((A.range : Set H) ×ˢ (B.range : Set K)) := by
    ext x
    simp only [SetLike.mem_coe, LinearMap.mem_range, coe_coe, blockOp_apply, zero_apply,
      add_zero, zero_add, Set.mem_preimage, Set.mem_prod]
    refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ?_⟩
    · refine ⟨⟨y.fst, ?_⟩, ⟨y.snd, ?_⟩⟩
      · change A y.fst = x.fst
        simpa using congrArg (fun p : WithLp 2 (H × K) ↦ p.fst) hy
      · change B y.snd = x.snd
        simpa using congrArg (fun p : WithLp 2 (H × K) ↦ p.snd) hy
    · exact ⟨WithLp.toLp 2 (a, b), WithLp.ofLp_injective 2 (Prod.ext ha hb)⟩
  rw [hset, homeo.isClosed_preimage]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hA, hB⟩ ↦ hA.prod hB⟩
  · have hpre : (A.range : Set H) =
        (fun h ↦ (h, (0 : K))) ⁻¹' ((A.range : Set H) ×ˢ (B.range : Set K)) := by
      ext h; simp [B.range.zero_mem]
    rw [hpre]; exact h.preimage (continuous_id.prodMk continuous_const)
  · have hpre : (B.range : Set K) =
        (fun k ↦ ((0 : H), k)) ⁻¹' ((A.range : Set H) ×ˢ (B.range : Set K)) := by
      ext k; simp [A.range.zero_mem]
    rw [hpre]; exact h.preimage (continuous_const.prodMk continuous_id)

/-- `blockOp A 0 0 B` is upper semi-Fredholm iff both `A` and `B` are. -/
theorem isUpperSemiFredholm_blockOp_diag_iff (A : H →L[𝕜] H) (B : K →L[𝕜] K) :
    (blockOp A 0 0 B).IsUpperSemiFredholm ↔ A.IsUpperSemiFredholm ∧ B.IsUpperSemiFredholm := by
  rw [isUpperSemiFredholm_iff_isClosed_range_and_finite_ker,
    isUpperSemiFredholm_iff_isClosed_range_and_finite_ker,
    isUpperSemiFredholm_iff_isClosed_range_and_finite_ker,
    isClosed_range_blockOp_diag_iff, ← nullity_lt_top_iff, ← nullity_lt_top_iff,
    ← nullity_lt_top_iff, nullity_blockOp_diag, ENat.add_lt_top]
  tauto

/-- `blockOp A 0 0 B` is lower semi-Fredholm iff both `A` and `B` are. -/
theorem isLowerSemiFredholm_blockOp_diag_iff (A : H →L[𝕜] H) (B : K →L[𝕜] K) :
    (blockOp A 0 0 B).IsLowerSemiFredholm ↔ A.IsLowerSemiFredholm ∧ B.IsLowerSemiFredholm := by
  rw [isLowerSemiFredholm_iff_cofg_range, isLowerSemiFredholm_iff_cofg_range,
    isLowerSemiFredholm_iff_cofg_range, ← deficiency_lt_top_iff, ← deficiency_lt_top_iff,
    ← deficiency_lt_top_iff, deficiency_blockOp_diag, ENat.add_lt_top]

/-- `blockOp A 0 0 B` is Fredholm iff both `A` and `B` are, with additive index. -/
theorem isFredholm_blockOp_diag_iff (A : H →L[𝕜] H) (B : K →L[𝕜] K) :
    (blockOp A 0 0 B).IsFredholm ↔ A.IsFredholm ∧ B.IsFredholm := by
  rw [isFredholm_iff_isUpperSemiFredholm_and_isLowerSemiFredholm,
    isFredholm_iff_isUpperSemiFredholm_and_isLowerSemiFredholm,
    isFredholm_iff_isUpperSemiFredholm_and_isLowerSemiFredholm,
    isUpperSemiFredholm_blockOp_diag_iff, isLowerSemiFredholm_blockOp_diag_iff]
  tauto

omit [CompleteSpace H] [CompleteSpace K] in
/-- Index of a block diagonal Fredholm operator: `index (blockOp A 0 0 B) = index A + index B`. -/
theorem index_blockOp_diag {A : H →L[𝕜] H} {B : K →L[𝕜] K}
    (hA : A.IsFredholm) (hB : B.IsFredholm) :
    (blockOp A 0 0 B).index = A.index + B.index := by
  have hna : A.nullity < ⊤ := (nullity_lt_top_iff A).mpr hA.finite_ker
  have hnb : B.nullity < ⊤ := (nullity_lt_top_iff B).mpr hB.finite_ker
  have hda : A.deficiency < ⊤ := (deficiency_lt_top_iff A).mpr hA.finite_coker
  have hdb : B.deficiency < ⊤ := (deficiency_lt_top_iff B).mpr hB.finite_coker
  rw [index_def, index_def, index_def, LinearMap.index_eq_toNat_nullity_sub_toNat_deficiency,
    LinearMap.index_eq_toNat_nullity_sub_toNat_deficiency,
    LinearMap.index_eq_toNat_nullity_sub_toNat_deficiency]
  change ((blockOp A 0 0 B).nullity.toNat : ℤ) - ((blockOp A 0 0 B).deficiency.toNat : ℤ) =
    (A.nullity.toNat : ℤ) - (A.deficiency.toNat : ℤ) +
      ((B.nullity.toNat : ℤ) - (B.deficiency.toNat : ℤ))
  rw [nullity_blockOp_diag, deficiency_blockOp_diag, ENat.toNat_add hna.ne hnb.ne,
    ENat.toNat_add hda.ne hdb.ne]
  push_cast
  ring

omit [CompleteSpace H] [CompleteSpace K] in
private lemma upperTriangularOp_comp_upperBlockShear_of_isFredholm {A : H →L[𝕜] H}
    (hA : A.IsFredholm) (B : K →L[𝕜] K) (C : K →L[𝕜] H) :
    ∃ (U : WithLp 2 (H × K) ≃L[𝕜] WithLp 2 (H × K))
      (K₀ : WithLp 2 (H × K) →L[𝕜] WithLp 2 (H × K)),
      IsCompactOperator K₀ ∧
        upperTriangularOp A B C ∘L (U : WithLp 2 (H × K) →L[𝕜] WithLp 2 (H × K)) =
          blockOp A 0 0 B + K₀ := by
  obtain ⟨A₁, _, hA₁R⟩ := hA.exists_isCompactOperator_comp_sub_one
  refine ⟨upperBlockShear (-A₁ ∘L C), blockOp 0 (-(A ∘L A₁ - 1) ∘L C) 0 0, ?_, ?_⟩
  · exact isCompactOperator_blockOp isCompactOperator_zero
      (hA₁R.neg.comp_clm C) isCompactOperator_zero isCompactOperator_zero
  · rw [upperTriangularOp_def, toContinuousLinearMap_upperBlockShear, blockOp_comp_blockOp,
      ← blockOp_add, blockOp_eq_iff]
    refine ⟨by ext; simp, ?_, by ext; simp, by ext; simp⟩
    ext k
    simp only [comp_apply, neg_apply, add_apply, sub_apply, one_apply_eq_self, zero_add, map_neg]
    abel

/-- Factorization of `upperTriangularOp A B C` when `A` has a left or right inverse modulo
compact operators: if `A ∈ Φ(H)`, then `M_C` is upper/lower semi-Fredholm (or Fredholm) iff
`B` is, and `M_C` is Fredholm with `index M_C = index A + index B` when both are Fredholm. -/
theorem isFredholm_upperTriangularOp_iff_right_of_isFredholm_left {A : H →L[𝕜] H}
    (hA : A.IsFredholm) (B : K →L[𝕜] K) (C : K →L[𝕜] H) :
    (upperTriangularOp A B C).IsFredholm ↔ B.IsFredholm := by
  obtain ⟨U, K₀, hK, hprod⟩ := upperTriangularOp_comp_upperBlockShear_of_isFredholm hA B C
  have hiff1 : (upperTriangularOp A B C).IsFredholm ↔
      (upperTriangularOp A B C ∘L (U : WithLp 2 (H × K) →L[𝕜] WithLp 2 (H × K))).IsFredholm :=
    ⟨fun h ↦ h.comp_equiv U, fun h ↦ by
      have h' := h.comp_equiv U.symm
      convert h' using 1; ext x; simp⟩
  rw [hiff1, hprod]
  have hiff2 : (blockOp A 0 0 B + K₀).IsFredholm ↔ (blockOp A 0 0 B).IsFredholm := by
    refine ⟨fun h ↦ ?_, fun h ↦ h.add_of_isCompactOperator hK⟩
    have hneg : IsCompactOperator (-K₀) := by simpa only [FunLike.coe_neg] using hK.neg
    simpa [add_assoc] using h.add_of_isCompactOperator hneg
  rw [hiff2, isFredholm_blockOp_diag_iff, and_iff_right hA]

/-- Dual version: if `B ∈ Φ(K)`, then `M_C` is Fredholm iff `A` is. -/
theorem isFredholm_upperTriangularOp_iff_left_of_isFredholm_right (A : H →L[𝕜] H) {B : K →L[𝕜] K}
    (hB : B.IsFredholm) (C : K →L[𝕜] H) :
    (upperTriangularOp A B C).IsFredholm ↔ A.IsFredholm := by
  have h1 : (upperTriangularOp A B C).IsFredholm ↔
      (upperTriangularOp (B†) (A†) (C†)).IsFredholm := by
    rw [← adjoint_upperTriangularOp_conj]
    refine ⟨fun h ↦ (h.adjoint.comp_equiv _).equiv_comp _, fun h ↦ ?_⟩
    have h' : ((upperTriangularOp A B C)†).IsFredholm := by
      have h1 := (h.equiv_comp (prodL2Swap 𝕜 H K).symm.toContinuousLinearEquiv).comp_equiv
        (prodL2Swap 𝕜 H K).toContinuousLinearEquiv
      convert h1 using 1
      ext x; rfl
    simpa using h'.adjoint
  rw [h1, isFredholm_upperTriangularOp_iff_right_of_isFredholm_left hB.adjoint]
  exact ⟨fun h ↦ by simpa using h.adjoint, IsFredholm.adjoint⟩

/-- If `A ∈ Φ(H)` and `B ∈ Φ(K)`, then `M_C ∈ Φ(H ⊕ K)` for every `C`, with
`index M_C = index A + index B`. -/
theorem isFredholm_upperTriangularOp_of_both {A : H →L[𝕜] H} {B : K →L[𝕜] K}
    (hA : A.IsFredholm) (hB : B.IsFredholm) (C : K →L[𝕜] H) :
    (upperTriangularOp A B C).IsFredholm :=
  (isFredholm_upperTriangularOp_iff_right_of_isFredholm_left hA B C).mpr hB

/-- Index additivity for `upperTriangularOp A B C` when both `A` and `B` are Fredholm. -/
theorem index_upperTriangularOp_of_both {A : H →L[𝕜] H} {B : K →L[𝕜] K}
    (hA : A.IsFredholm) (hB : B.IsFredholm) (C : K →L[𝕜] H) :
    (upperTriangularOp A B C).index = A.index + B.index := by
  obtain ⟨U, K₀, hK, hprod⟩ := upperTriangularOp_comp_upperBlockShear_of_isFredholm hA B C
  have hdiag : (blockOp A 0 0 B).IsFredholm := (isFredholm_blockOp_diag_iff A B).mpr ⟨hA, hB⟩
  calc (upperTriangularOp A B C).index
      = (upperTriangularOp A B C ∘L (U : WithLp 2 (H × K) →L[𝕜] WithLp 2 (H × K))).index :=
        (index_comp_equiv _ U).symm
    _ = (blockOp A 0 0 B + K₀).index := by rw [hprod]
    _ = (blockOp A 0 0 B).index := index_add_of_isCompactOperator hdiag hK
    _ = A.index + B.index := index_blockOp_diag hA hB

/-- If `A ∈ Φ(H)`, then `M_C ∈ Φ_+(H ⊕ K) ↔ B ∈ Φ_+(K)` and `extendedIndex M_C` matches
`blockOp A 0 0 B`. -/
theorem isUpperSemiFredholm_upperTriangularOp_iff_right_of_isFredholm_left {A : H →L[𝕜] H}
    (hA : A.IsFredholm) (B : K →L[𝕜] K) (C : K →L[𝕜] H) :
    (upperTriangularOp A B C).IsUpperSemiFredholm ↔ B.IsUpperSemiFredholm := by
  obtain ⟨U, K₀, hK, hprod⟩ := upperTriangularOp_comp_upperBlockShear_of_isFredholm hA B C
  have hiff1 : (upperTriangularOp A B C).IsUpperSemiFredholm ↔
      (upperTriangularOp A B C ∘L
        (U : WithLp 2 (H × K) →L[𝕜] WithLp 2 (H × K))).IsUpperSemiFredholm :=
    ⟨fun h ↦ h.comp_equiv U, fun h ↦ by
      have h' := h.comp_equiv U.symm
      convert h' using 1; ext x; simp⟩
  rw [hiff1, hprod]
  have hiff2 : (blockOp A 0 0 B + K₀).IsUpperSemiFredholm ↔
      (blockOp A 0 0 B).IsUpperSemiFredholm := by
    refine ⟨fun h ↦ ?_, fun h ↦ h.add_of_isCompactOperator hK⟩
    have hneg : IsCompactOperator (-K₀) := by simpa only [FunLike.coe_neg] using hK.neg
    simpa [add_assoc] using h.add_of_isCompactOperator hneg
  rw [hiff2, isUpperSemiFredholm_blockOp_diag_iff, and_iff_right hA.isUpperSemiFredholm]

/-- If `A ∈ Φ(H)` and `B ∈ Φ_+(K)`, then `M_C` has the same extended index as `blockOp A 0 0 B`. -/
theorem extendedIndex_upperTriangularOp_eq_blockOp_diag_of_isFredholm_left {A : H →L[𝕜] H}
    (hA : A.IsFredholm) {B : K →L[𝕜] K} (hB : B.IsUpperSemiFredholm) (C : K →L[𝕜] H) :
    (upperTriangularOp A B C).extendedIndex = (blockOp A 0 0 B).extendedIndex := by
  obtain ⟨U, K₀, hK, hprod⟩ := upperTriangularOp_comp_upperBlockShear_of_isFredholm hA B C
  have hdiag : (blockOp A 0 0 B).IsUpperSemiFredholm :=
    (isUpperSemiFredholm_blockOp_diag_iff A B).mpr ⟨hA.isUpperSemiFredholm, hB⟩
  calc (upperTriangularOp A B C).extendedIndex
      = (upperTriangularOp A B C ∘L (U : WithLp 2 (H × K) →L[𝕜] WithLp 2 (H × K))).extendedIndex :=
        (extendedIndex_comp_equiv _ U).symm
    _ = (blockOp A 0 0 B + K₀).extendedIndex := by rw [hprod]
    _ = (blockOp A 0 0 B).extendedIndex :=
        extendedIndex_add_of_isUpperSemiFredholm_of_isCompactOperator hdiag hK

/-- Dual version: if `B ∈ Φ(K)`, then `M_C ∈ Φ_-(H ⊕ K) ↔ A ∈ Φ_-(H)`. -/
theorem isLowerSemiFredholm_upperTriangularOp_iff_left_of_isFredholm_right (A : H →L[𝕜] H)
    {B : K →L[𝕜] K} (hB : B.IsFredholm) (C : K →L[𝕜] H) :
    (upperTriangularOp A B C).IsLowerSemiFredholm ↔ A.IsLowerSemiFredholm := by
  have h1 : (upperTriangularOp A B C).IsLowerSemiFredholm ↔
      (upperTriangularOp (B†) (A†) (C†)).IsUpperSemiFredholm := by
    rw [← adjoint_upperTriangularOp_conj]
    refine ⟨fun h ↦ (((isUpperSemiFredholm_adjoint_iff _).mpr h).comp_equiv _).equiv_comp _,
      fun h ↦ ?_⟩
    have h' : ((upperTriangularOp A B C)†).IsUpperSemiFredholm := by
      have h1 := (h.equiv_comp (prodL2Swap 𝕜 H K).symm.toContinuousLinearEquiv).comp_equiv
        (prodL2Swap 𝕜 H K).toContinuousLinearEquiv
      convert h1 using 1
      ext x; rfl
    exact (isUpperSemiFredholm_adjoint_iff _).mp h'
  rw [h1, isUpperSemiFredholm_upperTriangularOp_iff_right_of_isFredholm_left hB.adjoint,
    isUpperSemiFredholm_adjoint_iff]

/-- If `B ∈ Φ(K)` and `A ∈ Φ_-(H)`, then `M_C` has the same extended index as `blockOp A 0 0 B`. -/
theorem extendedIndex_upperTriangularOp_eq_blockOp_diag_of_isFredholm_right {A : H →L[𝕜] H}
    (hA : A.IsLowerSemiFredholm) {B : K →L[𝕜] K} (hB : B.IsFredholm) (C : K →L[𝕜] H) :
    (upperTriangularOp A B C).extendedIndex = (blockOp A 0 0 B).extendedIndex := by
  have hM_low : (upperTriangularOp A B C).IsLowerSemiFredholm :=
    (isLowerSemiFredholm_upperTriangularOp_iff_left_of_isFredholm_right A hB C).mpr hA
  have hdiag_low : (blockOp A 0 0 B).IsLowerSemiFredholm :=
    (isLowerSemiFredholm_blockOp_diag_iff A B).mpr ⟨hA, hB.isLowerSemiFredholm⟩
  have h1 : (upperTriangularOp (B†) (A†) (C†)).extendedIndex =
      -(upperTriangularOp A B C).extendedIndex := by
    rw [← adjoint_upperTriangularOp_conj, extendedIndex_equiv_comp, extendedIndex_comp_equiv,
      extendedIndex_adjoint _ hM_low.isClosed_range]
  have h2 : (blockOp (B†) 0 0 (A†)).extendedIndex = -(blockOp A 0 0 B).extendedIndex := by
    have hconj : ((prodL2Swap 𝕜 H K).toContinuousLinearEquiv :
          WithLp 2 (H × K) →L[𝕜] WithLp 2 (K × H)).comp
        ((blockOp A 0 0 B)†.comp
          ((prodL2Swap 𝕜 H K).symm.toContinuousLinearEquiv :
            WithLp 2 (K × H) →L[𝕜] WithLp 2 (H × K))) = blockOp (B†) 0 0 (A†) := by
      simpa [upperTriangularOp_def] using adjoint_upperTriangularOp_conj A B 0
    rw [← hconj, extendedIndex_equiv_comp, extendedIndex_comp_equiv,
      extendedIndex_adjoint _ hdiag_low.isClosed_range]
  have heq := extendedIndex_upperTriangularOp_eq_blockOp_diag_of_isFredholm_left hB.adjoint
    ((isUpperSemiFredholm_adjoint_iff A).mpr hA) (C†)
  rw [h1, h2] at heq
  exact neg_inj.mp heq

/-- If `A ∈ Φ(H)`, then `M_C ∈ Φ_+^-(H ⊕ K)` iff `blockOp A 0 0 B ∈ Φ_+^-(H ⊕ K)`. -/
theorem isUpperSemiWeyl_upperTriangularOp_iff_of_isFredholm_left {A : H →L[𝕜] H}
    (hA : A.IsFredholm) (B : K →L[𝕜] K) (C : K →L[𝕜] H) :
    (upperTriangularOp A B C).IsUpperSemiWeyl ↔ (blockOp A 0 0 B).IsUpperSemiWeyl := by
  rw [isUpperSemiWeyl_iff, isUpperSemiWeyl_iff,
    isUpperSemiFredholm_upperTriangularOp_iff_right_of_isFredholm_left hA B C,
    isUpperSemiFredholm_blockOp_diag_iff, and_iff_right hA.isUpperSemiFredholm]
  refine ⟨fun ⟨hB, hle⟩ ↦ ⟨hB, ?_⟩, fun ⟨hB, hle⟩ ↦ ⟨hB, ?_⟩⟩
  · rwa [extendedIndex_upperTriangularOp_eq_blockOp_diag_of_isFredholm_left hA hB C] at hle
  · rwa [extendedIndex_upperTriangularOp_eq_blockOp_diag_of_isFredholm_left hA hB C]

/-- Dual version: if `B ∈ Φ(K)`, then `M_C ∈ Φ_-^+(H ⊕ K)` iff `blockOp A 0 0 B ∈ Φ_-^+(H ⊕ K)`. -/
theorem isLowerSemiWeyl_upperTriangularOp_iff_of_isFredholm_right (A : H →L[𝕜] H) {B : K →L[𝕜] K}
    (hB : B.IsFredholm) (C : K →L[𝕜] H) :
    (upperTriangularOp A B C).IsLowerSemiWeyl ↔ (blockOp A 0 0 B).IsLowerSemiWeyl := by
  rw [isLowerSemiWeyl_iff, isLowerSemiWeyl_iff,
    isLowerSemiFredholm_upperTriangularOp_iff_left_of_isFredholm_right A hB C,
    isLowerSemiFredholm_blockOp_diag_iff, and_iff_left hB.isLowerSemiFredholm]
  refine ⟨fun ⟨hA, hge⟩ ↦ ⟨hA, ?_⟩, fun ⟨hA, hge⟩ ↦ ⟨hA, ?_⟩⟩
  · rwa [extendedIndex_upperTriangularOp_eq_blockOp_diag_of_isFredholm_right hA hB C] at hge
  · rwa [extendedIndex_upperTriangularOp_eq_blockOp_diag_of_isFredholm_right hA hB C]

omit [CompleteSpace H] [CompleteSpace K] in
/-- If $M_C$ is surjective (right invertible), then $\beta(A) \le \alpha(B)$ in
$\mathbb{N}_\infty$. -/
theorem deficiency_left_le_nullity_right_of_isRightInvertible_upperTriangularOp
    {A : H →L[𝕜] H} {B : K →L[𝕜] K} {C : K →L[𝕜] H}
    (hM : (upperTriangularOp A B C).IsRightInvertible) :
    A.deficiency ≤ B.nullity := by
  have hsurj : Function.Surjective (upperTriangularOp A B C) := hM.surjective
  let φ : B.ker →ₗ[𝕜] H ⧸ A.range := A.range.mkQ.comp (C.toLinearMap.comp B.ker.subtype)
  have hφ_surj : Function.Surjective φ := by
    intro q
    obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨x, hx⟩ := hsurj (WithLp.toLp 2 (h, 0))
    have hfst : A x.fst + C x.snd = h := by
      simpa using congrArg (fun p : WithLp 2 (H × K) ↦ p.fst) hx
    have hsnd : B x.snd = 0 := by
      simpa using congrArg (fun p : WithLp 2 (H × K) ↦ p.snd) hx
    refine ⟨⟨x.snd, LinearMap.mem_ker.mpr hsnd⟩, ?_⟩
    change Submodule.Quotient.mk (C x.snd) = Submodule.Quotient.mk h
    rw [Submodule.Quotient.eq]
    refine ⟨-x.fst, ?_⟩
    simp [← hfst]
  rw [deficiency_def, nullity_def, LinearMap.deficiency_def, LinearMap.nullity_def]
  have hle := LinearMap.lift_rank_le_of_surjective φ hφ_surj
  have hle' := OrderHomClass.mono Cardinal.toENat hle
  rwa [Cardinal.toENat_lift, Cardinal.toENat_lift] at hle'

omit [CompleteSpace H] [CompleteSpace K] in
/-- Dual version: if $M_C$ is left invertible, then $\alpha(B) \le \beta(A)$ in
$\mathbb{N}_\infty$. -/
theorem nullity_right_le_deficiency_left_of_isLeftInvertible_upperTriangularOp
    {A : H →L[𝕜] H} {B : K →L[𝕜] K} {C : K →L[𝕜] H}
    (hM : (upperTriangularOp A B C).IsLeftInvertible) :
    B.nullity ≤ A.deficiency := by
  let ψ : B.ker →ₗ[𝕜] H ⧸ A.range := A.range.mkQ.comp (C.toLinearMap.comp B.ker.subtype)
  have hψ_inj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨k, hk⟩ hψk
    have hmem : C k ∈ A.range :=
      (Submodule.Quotient.mk_eq_zero A.range).mp (LinearMap.mem_ker.mp hψk)
    obtain ⟨h, hh⟩ := hmem
    have hAh : A h = C k := hh
    have hBk : B k = 0 := LinearMap.mem_ker.mp hk
    have hM0 : upperTriangularOp A B C (WithLp.toLp 2 (-h, k)) = 0 := by
      rw [upperTriangularOp_apply]
      apply WithLp.ofLp_injective 2
      refine Prod.ext ?_ ?_
      · simp [hAh]
      · simp [hBk]
    have hzero : WithLp.toLp 2 (-h, k) = 0 := hM.injective (hM0.trans (map_zero _).symm)
    exact Subtype.ext (by simpa using congrArg (fun p : WithLp 2 (H × K) ↦ p.snd) hzero)
  rw [nullity_def, deficiency_def, LinearMap.nullity_def, LinearMap.deficiency_def]
  have hle := LinearMap.lift_rank_le_of_injective ψ hψ_inj
  have hle' := OrderHomClass.mono Cardinal.toENat hle
  rwa [Cardinal.toENat_lift, Cardinal.toENat_lift] at hle'

end BlockStructure

/-! ### 3. Lemma 4: Compact Diagonal Block Obstruction for Fredholm Perturbations -/

section Lemma4

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [CompleteSpace H] [CompleteSpace K] in
/-- On infinite-dimensional Hilbert spaces, `blockOp 0 C₀ 0 0` is never semi-Fredholm: its kernel
contains `H × {0}` (infinite-dimensional) and its range is contained in `H × {0}` (infinite
codimension). -/
private lemma not_isSemiFredholm_blockOp_upperRight (hH : ¬ FiniteDimensional ℂ H)
    (hK : ¬ FiniteDimensional ℂ K) (C₀ : K →L[ℂ] H) :
    ¬ (blockOp (0 : H →L[ℂ] H) C₀ 0 (0 : K →L[ℂ] K)).IsSemiFredholm := by
  rintro (hup | hlow)
  · have : FiniteDimensional ℂ (blockOp (0 : H →L[ℂ] H) C₀ 0 (0 : K →L[ℂ] K)).ker :=
      hup.finite_ker
    let ι : H →ₗ[ℂ] (blockOp (0 : H →L[ℂ] H) C₀ 0 (0 : K →L[ℂ] K)).ker :=
      { toFun := fun h ↦ ⟨WithLp.toLp 2 (h, 0), by
          rw [LinearMap.mem_ker]; apply WithLp.ofLp_injective 2; ext <;> simp⟩
        map_add' := fun _ _ ↦ Subtype.ext (WithLp.ofLp_injective 2 (by simp))
        map_smul' := fun _ _ ↦ Subtype.ext (WithLp.ofLp_injective 2 (by simp)) }
    have hinj : Function.Injective ι := fun h₁ h₂ h12 ↦ by
      simpa [ι] using congrArg (fun p : (blockOp (0 : H →L[ℂ] H) C₀ 0 (0 : K →L[ℂ] K)).ker ↦
        p.1.fst) h12
    exact hH (FiniteDimensional.of_injective ι hinj)
  · have : FiniteDimensional ℂ
        (WithLp 2 (H × K) ⧸ (blockOp (0 : H →L[ℂ] H) C₀ 0 (0 : K →L[ℂ] K)).range) :=
      hlow.finite_coker
    let q : K →ₗ[ℂ]
        WithLp 2 (H × K) ⧸ (blockOp (0 : H →L[ℂ] H) C₀ 0 (0 : K →L[ℂ] K)).range :=
      (blockOp (0 : H →L[ℂ] H) C₀ 0 (0 : K →L[ℂ] K)).range.mkQ.comp
        (WithLp.inrL 2 ℂ H K).toLinearMap
    have hinj : Function.Injective q := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro k hk
      have hmem : WithLp.toLp 2 ((0 : H), k) ∈
          (blockOp (0 : H →L[ℂ] H) C₀ 0 (0 : K →L[ℂ] K)).range :=
        (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp hk)
      obtain ⟨x, hx⟩ := hmem
      simpa using (congrArg (fun p : WithLp 2 (H × K) ↦ p.snd) hx).symm
    exact hK (FiniteDimensional.of_injective q hinj)

/-- **Lemma 4 (right compact block)**: if $B$ is compact on infinite-dimensional complex Hilbert
spaces $H$ and $K$, then for every Fredholm operator $C \in \Phi(K, H)$, $M_C$ is not
semi-Fredholm. -/
theorem not_isSemiFredholm_upperTriangularOp_of_isCompactOperator_right
    (hH : ¬ FiniteDimensional ℂ H) (hK : ¬ FiniteDimensional ℂ K)
    (A : H →L[ℂ] H) {B : K →L[ℂ] K} (hB : IsCompactOperator B)
    {C : K →L[ℂ] H} (hC : C.IsFredholm) :
    ¬ (upperTriangularOp A B C).IsSemiFredholm := by
  intro hM
  obtain ⟨C₁, _, hCC₁⟩ := hC.exists_isCompactOperator_comp_sub_one
  let S : WithLp 2 (H × K) ≃L[ℂ] WithLp 2 (H × K) := lowerBlockShear (-C₁ ∘L A)
  have hprod : upperTriangularOp A B C ∘L (S : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)) =
      blockOp (-(C ∘L C₁ - 1) ∘L A) C (-B ∘L C₁ ∘L A) B := by
    rw [upperTriangularOp_def, toContinuousLinearMap_lowerBlockShear, blockOp_comp_blockOp,
      blockOp_eq_iff]
    refine ⟨?_, by ext; simp, ?_, by ext; simp⟩
    · ext h
      simp only [comp_apply, add_apply, neg_apply, sub_apply, one_apply_eq_self, id_apply, map_neg]
      abel
    · ext h
      simp
  have hSF1 : (blockOp (-(C ∘L C₁ - 1) ∘L A) C (-B ∘L C₁ ∘L A) B).IsSemiFredholm := by
    rw [← hprod]; exact hM.comp_equiv S
  have hcomp_err : IsCompactOperator
      (blockOp ((C ∘L C₁ - 1) ∘L A) (0 : K →L[ℂ] H) (B ∘L C₁ ∘L A) (-B)) :=
    isCompactOperator_blockOp (hCC₁.comp_clm A) isCompactOperator_zero
      (hB.comp_clm (C₁ ∘L A)) (by simpa only [FunLike.coe_neg] using hB.neg)
  have hsum : blockOp (-(C ∘L C₁ - 1) ∘L A) C (-B ∘L C₁ ∘L A) B +
      blockOp ((C ∘L C₁ - 1) ∘L A) 0 (B ∘L C₁ ∘L A) (-B) =
      blockOp (0 : H →L[ℂ] H) C 0 (0 : K →L[ℂ] K) := by
    rw [← blockOp_add, blockOp_eq_iff]
    refine ⟨?_, by ext; simp, ?_, by ext; simp⟩
    · ext h; simp
    · ext h; simp
  have hSF0 : (blockOp (0 : H →L[ℂ] H) C 0 (0 : K →L[ℂ] K)).IsSemiFredholm := by
    rw [← hsum]; exact hSF1.add_of_isCompactOperator hcomp_err
  exact not_isSemiFredholm_blockOp_upperRight hH hK C hSF0

/-- **Lemma 4 (left compact block)**: if $A$ is compact on infinite-dimensional complex Hilbert
spaces $H$ and $K$, then for every Fredholm operator $C \in \Phi(K, H)$, $M_C$ is not
semi-Fredholm. -/
theorem not_isSemiFredholm_upperTriangularOp_of_isCompactOperator_left
    (hH : ¬ FiniteDimensional ℂ H) (hK : ¬ FiniteDimensional ℂ K)
    {A : H →L[ℂ] H} (hA : IsCompactOperator A) (B : K →L[ℂ] K)
    {C : K →L[ℂ] H} (hC : C.IsFredholm) :
    ¬ (upperTriangularOp A B C).IsSemiFredholm := by
  intro hM
  have hM' : (upperTriangularOp (B†) (A†) (C†)).IsSemiFredholm := by
    rw [← adjoint_upperTriangularOp_conj]
    exact (((isSemiFredholm_adjoint_iff _).mpr hM).comp_equiv _).equiv_comp _
  exact not_isSemiFredholm_upperTriangularOp_of_isCompactOperator_right hK hH (B†) hA.adjoint
    hC.adjoint hM'

/-- **Lemma 4**: for a given pair $(A, B) \in B(H) \times B(K)$ on infinite-dimensional complex
Hilbert spaces $H$ and $K$, if either $A$ or $B$ is compact, then for every Fredholm operator
$C \in \Phi(K, H)$, $M_C$ is not a semi-Fredholm operator. -/
theorem not_isSemiFredholm_upperTriangularOp_of_isCompactOperator
    (hH : ¬ FiniteDimensional ℂ H) (hK : ¬ FiniteDimensional ℂ K)
    (A : H →L[ℂ] H) (B : K →L[ℂ] K)
    (hcomp : IsCompactOperator A ∨ IsCompactOperator B)
    {C : K →L[ℂ] H} (hC : C.IsFredholm) :
    ¬ (upperTriangularOp A B C).IsSemiFredholm :=
  hcomp.elim
    (fun hA ↦ not_isSemiFredholm_upperTriangularOp_of_isCompactOperator_left hH hK hA B hC)
    (fun hB ↦ not_isSemiFredholm_upperTriangularOp_of_isCompactOperator_right hH hK A hB hC)

end Lemma4

end
end Papers.arxiv_0906_5056
