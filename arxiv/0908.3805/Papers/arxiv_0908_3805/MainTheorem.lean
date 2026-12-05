module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Savchuk and Konrad Schmüdgen,
   "A noncommutative version of the Fejér-Riesz theorem", arXiv:0908.3805 (v1),
   https://arxiv.org/abs/0908.3805 (published in Proc. Amer. Math. Soc. 138 (2010), no. 4,
   1243–1248). Original paper copyright (c) 2009 the authors, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5–6
   of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.FejerRiesz.BlockCholesky
public import PaperLib.Analysis.Fourier.FejerRiesz.LaurentToeplitz
public import PaperLib.Analysis.Fourier.FejerRiesz.Rosenblum
public import PaperLib.Analysis.Fourier.FejerRiesz.Scalar
public import Papers.arxiv_0908_3805.ToeplitzDecomposition

import PaperLib.Analysis.InnerProductSpace.BlockPositivity

/-!
# The Noncommutative Fejér–Riesz Theorem and its Operator-Valued Generalization

This module proves the main results of Savchuk and Schmüdgen (`arXiv:0908.3805v1`):

1. **Main Noncommutative Fejér–Riesz Theorem (Theorem 1, Sections 1–2)**: for any element $x$ of
   the universal unital isometry $*$-algebra
   $\mathcal{A} = \mathbb{C}\langle s, s^* \mid s^* s = 1 \rangle$, the following assertions are
   equivalent across arbitrary Hilbert-space universes:
   - (i) $x = y^* y$ for some $y \in \mathcal{A}$ (and $y$ can be chosen so that $\pi_0(y)$ has a
     lower-triangular matrix with respect to the standard orthonormal basis of
     $\ell^2(\mathbb{N}_0)$);
   - (ii) $\pi(x) \ge 0$ for every unital $*$-representation $\pi$ of $\mathcal{A}$ on a complex
     Hilbert space;
   - (iii) $\pi_0(x) \ge 0$ on $\ell^2(\mathbb{N}_0)$, where $\pi_0(s) = S$ is the unilateral
     right shift.
2. **Single-Square Positivstellensatz Sharpening (Section 3, Remark 2)**: on the unilateral-shift
   $*$-algebra $\mathcal{X} = \pi_0(\mathcal{A})$, nonnegativity in the Loewner order,
   representation as a finite sum of Hermitian squares in $\mathcal{X}$, representation as a
   single Hermitian square $Y^* Y$ in $\mathcal{X}$, and representation as a lower-triangular
   Hermitian square in $\mathcal{X}$ are all equivalent.
3. **Operator-Valued Noncommutative Fejér–Riesz Theorem (Section 3, Remark 3)**: for any complete
   complex Hilbert space $\mathcal{H}$ and any positive operator $X \in \mathcal{X}_{\mathcal{H}}$
   on $\ell^2(\mathbb{N}_0, \mathcal{H})$, there exists a block lower-triangular operator
   $Y \in \mathcal{X}_{\mathcal{H}}$ such that $X = Y^* Y$, together with an explicit
   infinite-dimensional witness on $\mathcal{H} = \ell^2(\mathbb{N}_0)$ having a non-self-adjoint
   unilateral-shift off-diagonal block.

## Main declarations

* `Papers.«arxiv-0908.3805».exists_isLowerTriangularSeqOp_star_mul_self_of_nonneg`: existence of a
  lower-triangular Hermitian square root $y \in \mathcal{A}$ whenever $\pi_0(x) \ge 0$.
* `Papers.«arxiv-0908.3805».noncomm_fejerRiesz_tfae`,
  `Papers.«arxiv-0908.3805».noncomm_fejerRiesz_full_tfae`,
  `Papers.«arxiv-0908.3805».noncomm_fejerRiesz_selfAdjoint_tfae`: universe-polymorphic
  equivalences (`List.TFAE`) formalizing Theorem 1 (i)–(iii), the lower-triangular refinement, and
  the quadratic-form criterion for self-adjoint elements.
* `exists_isLowerTriangularSeqOp_star_mul_self_of_mem_toeplitzShiftStarAlg`,
  `Papers.«arxiv-0908.3805».mem_toeplitzShiftStarAlg_nonneg_tfae`: operator-algebra form on
  $\mathcal{X} = \pi_0(\mathcal{A})$ and equivalence between finite sums of Hermitian squares and a
  single lower-triangular Hermitian square (Section 3, Remark 2).
* `Papers.«arxiv-0908.3805».exists_isLowerBlockTriangularSeqOp_star_mul_self_of_nonneg`,
  `Papers.«arxiv-0908.3805».operator_noncomm_fejerRiesz_iff`,
  `Papers.«arxiv-0908.3805».exists_infiniteDim_operator_fejerRiesz_witness`: the operator-valued
  noncommutative Fejér–Riesz theorem on $\mathcal{X}_{\mathcal{H}}$ (Section 3, Remark 3) and an
  infinite-dimensional witness on $\ell^2(\mathbb{N}_0, \ell^2(\mathbb{N}_0))$.

## Source correspondence

- `arXiv:0908.3805v1`, Section 1 (Theorem 1) & Section 2 (Proof of `(iii) → (i)`):
  `Papers.«arxiv-0908.3805».exists_isLowerTriangularSeqOp_star_mul_self_of_nonneg`,
  `Papers.«arxiv-0908.3805».noncomm_fejerRiesz_tfae`,
  `Papers.«arxiv-0908.3805».noncomm_fejerRiesz_full_tfae`,
  `Papers.«arxiv-0908.3805».noncomm_fejerRiesz_selfAdjoint_tfae`.
- `arXiv:0908.3805v1`, Section 3, Remark 2:
  `exists_isLowerTriangularSeqOp_star_mul_self_of_mem_toeplitzShiftStarAlg`,
  `Papers.«arxiv-0908.3805».mem_toeplitzShiftStarAlg_nonneg_tfae`.
- `arXiv:0908.3805v1`, Section 3, Remark 3:
  `Papers.«arxiv-0908.3805».exists_isLowerBlockTriangularSeqOp_star_mul_self_of_nonneg`,
  `Papers.«arxiv-0908.3805».operator_noncomm_fejerRiesz_iff`,
  `Papers.«arxiv-0908.3805».exists_infiniteDim_operator_fejerRiesz_witness`.
-/

public section
noncomputable section

open PaperLib Polynomial
open scoped ENNReal InnerProduct InnerProductSpace LaurentPolynomial PaperLib.AddGroupStarAlgebra

universe u

namespace Papers.arxiv_0908_3805

/-! ### 1. Proof of `(iii) → (i)` with Lower-Triangular Witness (Section 2) -/

private lemma lpOpEntry_complex_eq_zero_of_inner
    {F : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2}
    {i j : ℕ} (h : ⟪l2NatBasis i, F (l2NatBasis j)⟫_ℂ = 0) :
    lpOpEntry F i j = 0 := by
  refine ContinuousLinearMap.ext fun z ↦ ?_
  have h1 : lpOpEntry F i j 1 = 0 := by
    rwa [l2NatBasis_def, l2NatBasis_def, ← inner_lpOpEntry, RCLike.inner_apply,
      starRingEnd_apply, star_one, mul_one] at h
  have hz : lpOpEntry F i j z = z • lpOpEntry F i j 1 := by
    simpa using map_smul (lpOpEntry F i j) z (1 : ℂ)
  rw [hz, h1, smul_zero, zero_apply]

private lemma nonneg_blockEntry22_of_nonneg {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    {M : WithLp 2 (E₁ × E₂) →L[ℂ] WithLp 2 (E₁ × E₂)} (hM : 0 ≤ M) :
    0 ≤ M.blockEntry22 := by
  have hblk : ContinuousLinearMap.blockOp M.blockEntry11 M.blockEntry12 M.blockEntry21
      M.blockEntry22 = M := ContinuousLinearMap.blockOp_blockEntries M
  have hsa : IsSelfAdjoint (ContinuousLinearMap.blockOp M.blockEntry11 M.blockEntry12
      M.blockEntry21 M.blockEntry22) :=
    hblk.symm ▸ (ContinuousLinearMap.nonneg_iff_isPositive.mp hM).isSelfAdjoint
  have h12 : M.blockEntry12 = (M.blockEntry21)† :=
    (ContinuousLinearMap.isSelfAdjoint_blockOp_iff.mp hsa).2.2
  have hpos : 0 ≤ ContinuousLinearMap.blockOp M.blockEntry11 ((M.blockEntry21)†)
      M.blockEntry21 M.blockEntry22 := by rwa [← h12, hblk]
  exact ContinuousLinearMap.nonneg_right_of_blockOp_nonneg hpos

/-- **Operator-level noncommutative Fejér–Riesz factorization on $\mathcal{X}$** (Section 2,
lines 185–240): for every $X \in \mathcal{X} = \pi_0(\mathcal{A})$ satisfying $0 \le X$ on
$\ell^2(\mathbb{N}_0)$, there exists $Y \in \mathcal{X}$ such that $X = Y^* Y$ and $Y$ is
lower-triangular with respect to $\{e_k\}_{k \ge 0}$. -/
theorem exists_isLowerTriangularSeqOp_star_mul_self_of_mem_toeplitzShiftStarAlg
    {X : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2}
    (hX_mem : X ∈ toeplitzShiftStarAlg) (hX_pos : 0 ≤ X) :
    ∃ Y ∈ toeplitzShiftStarAlg, X = star Y * Y ∧ IsLowerTriangularSeqOp Y := by
  obtain ⟨p, F, hF_mem, hX_eq⟩ :=
    (mem_toeplitzShiftStarAlg_iff_exists_toeplitz_add_finite X).mp hX_mem
  obtain ⟨kF, hkF⟩ := (mem_finiteMatrixOps_iff' F).mp hF_mem
  let n : ℕ := max kF p.laurentNatDegree
  have hp_supp : ∀ k : ℤ, (n : ℤ) < |k| → p.coeff k = 0 := fun k hk ↦
    LaurentPolynomial.coeff_eq_zero_of_laurentNatDegree_lt_abs
      (lt_of_le_of_lt (Nat.cast_le.mpr (le_max_right kF p.laurentNatDegree)) hk)
  have hF : ∀ i j : ℕ, (n < i ∨ n < j) → ⟪l2NatBasis i, F (l2NatBasis j)⟫_ℂ = 0 :=
    fun i j hij ↦ hkF i j (hij.imp (lt_of_le_of_lt (le_max_left _ _))
      (lt_of_le_of_lt (le_max_left _ _)))
  have hF_op : ∀ i j : ℕ, (n < i ∨ n < j) → lpOpEntry F i j = 0 :=
    fun i j hij ↦ lpOpEntry_complex_eq_zero_of_inner (hF i j hij)
  have hConj_pos : 0 ≤ lpSplitConj ℂ n X := (nonneg_lpSplitConj_iff n X).mpr hX_pos
  by_cases hp0 : p = 0
  · -- Case 1 (`p = 0`, Section 2 line 234): `X = F` has only a finite upper-left corner `A`.
    have hXF : X = F := by rw [hX_eq, hp0, map_zero, zero_add]
    set A := ContinuousLinearMap.piBlockOp fun i j : Fin (n + 1) ↦ lpOpEntry F i.1 j.1
    have hsplit : lpSplitConj ℂ n X = ContinuousLinearMap.blockOp A 0 0 0 := by
      rw [hXF]; exact lpSplitConj_eq_blockOp_of_finite_corner n hF_op
    have hA_pos : 0 ≤ A := by
      have h0 : 0 ≤ ContinuousLinearMap.blockOp A ((0 : _ →L[ℂ] _)†) 0
          (0 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) := by
        simpa [map_zero] using hsplit ▸ hConj_pos
      exact ContinuousLinearMap.nonneg_left_of_blockOp_nonneg h0
    obtain ⟨U, hU_tri, hU_eq⟩ :=
      (ContinuousLinearMap.pos_iff_exists_isLowerOpBlockTriangular_adjoint_comp_self A).mp hA_pos
    let Y := lpSplitUnconj ℂ n (ContinuousLinearMap.blockOp U 0 0 0)
    have hY_props : Y ∈ toeplitzShiftStarAlg ∧ IsLowerTriangularSeqOp Y := by
      have h0_mem := lpSplitUnconj_blockOp_scalar_mem_toeplitzShiftStarAlg_and_lowerTriangular
        n hU_tri (q := (0 : ℂ[X])) (by simp)
      have hW0 : (0 : ℂ[X]).toLaurent.scalarToeplitzSeqOp = 0 := by simp
      have hV0 :
          (lpSplitConj ℂ n (0 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)).blockEntry21 =
            0 := by ext x m; simp [lpSplitConj_def]
      simpa only [hW0, hV0] using h0_mem
    have hXY : X = star Y * Y := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def]
      dsimp only [Y]
      rw [adjoint_lpSplitUnconj, ← lpSplitUnconj_comp, ContinuousLinearMap.adjoint_blockOp,
        ContinuousLinearMap.blockOp_comp_blockOp]
      simp only [map_zero, ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp, add_zero,
        ← hU_eq, ← hsplit, lpSplitUnconj_lpSplitConj]
    exact ⟨Y, hY_props.1, hXY, hY_props.2⟩
  · -- Case 2 (`p ≠ 0`, Section 2 lines 236–240): outer scalar Fejér–Riesz + Lemma 2 + Lemma 3.
    have hp_tail : (lpSplitConj ℂ n X).blockEntry22 = p.scalarToeplitzSeqOp := by
      let pOp : (ℂ →L[ℂ] ℂ)[T;T⁻¹] :=
        ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
          LaurentPolynomial.C (p.coeff k • (1 : ℂ →L[ℂ] ℂ)) * LaurentPolynomial.T k
      have hpOp_eq : pOp.toeplitzSeqOp = p.scalarToeplitzSeqOp := by
        rw [lpOpEntry_ext_iff]; intro i j
        refine ContinuousLinearMap.ext fun w ↦ ext_inner_left ℂ fun v ↦ ?_
        rw [inner_lpOpEntry, inner_lpOpEntry, LaurentPolynomial.inner_single_toeplitzSeqOp_single,
          LaurentPolynomial.inner_single_scalarToeplitzSeqOp_single]
        have hc : pOp.coeff ((i : ℤ) - (j : ℤ)) = p.coeff ((i : ℤ) - (j : ℤ)) • 1 := by
          simp_rw [pOp, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_sum,
            AddMonoidAlgebra.coeff_single, Finset.sum_apply', Finsupp.single_apply]
          rw [Finset.sum_ite_eq' (Finset.Icc (-(n : ℤ)) n) ((i : ℤ) - (j : ℤ))
            (fun k ↦ p.coeff k • (1 : ℂ →L[ℂ] ℂ))]
          split_ifs with hm
          · rfl
          · have hgt : (n : ℤ) < |(i : ℤ) - (j : ℤ)| := by
              rw [Finset.mem_Icc, not_and_or] at hm; rw [lt_abs]
              rcases hm with h1 | h2 <;> [right; left] <;> omega
            simp [hp_supp _ hgt]
        rw [hc]; rfl
      rw [hX_eq, lpSplitConj_add, lpSplitConj_eq_blockOp_of_finite_corner n hF_op, ← hpOp_eq]
      conv_lhs =>
        rw [← ContinuousLinearMap.blockOp_blockEntries (lpSplitConj ℂ n pOp.toeplitzSeqOp)]
      rw [← ContinuousLinearMap.blockOp_add, ContinuousLinearMap.blockEntry22_blockOp, add_zero,
        blockEntry22_lpSplitConj_toeplitzSeqOp]
    have hp_nonneg : 0 ≤ p.scalarToeplitzSeqOp :=
      hp_tail ▸ nonneg_blockEntry22_of_nonneg hConj_pos
    have hp_circle : ∀ z : ℂ, ‖z‖ = 1 →
        (p.unitCircleEval z).im = 0 ∧ 0 ≤ (p.unitCircleEval z).re :=
      (LaurentPolynomial.scalarToeplitzSeqOp_nonneg_iff p).mp hp_nonneg
    obtain ⟨q, hq_deg, hq_fac, hq_nz, -, -⟩ :=
      LaurentPolynomial.exists_outer_fejerRiesz_of_coeff_eq_zero hp_supp hp0 hp_circle
    let W := q.toLaurent.scalarToeplitzSeqOp
    let V := (lpSplitConj ℂ n W).blockEntry21
    set A := (lpSplitConj ℂ n X).blockEntry11
    have hsplit : lpSplitConj ℂ n X =
        ContinuousLinearMap.blockOp A (V† ∘L W) (W† ∘L V) (W† ∘L W) :=
      lpSplitConj_eq_blockOp_of_eq_star_toLaurent_mul_self_scalar n q hF (hq_fac ▸ hX_eq)
    have hW_dense : DenseRange W :=
      LaurentPolynomial.denseRange_scalarToeplitzSeqOp_of_eval_ne_zero hq_nz
    have hPW_one : W.range.topologicalClosure.starProjection = 1 := by
      ext ξ : 1
      rw [one_apply_eq_self, Submodule.starProjection_eq_self_iff,
        ← SetLike.mem_coe, Submodule.topologicalClosure_coe]
      exact hW_dense ξ
    have hblk_pos : 0 ≤ ContinuousLinearMap.blockOp A (V† ∘L W) (W† ∘L V) (W† ∘L W) :=
      hsplit ▸ hConj_pos
    obtain ⟨hSchur_le, hFactor⟩ :=
      ContinuousLinearMap.starProjection_range_le_and_blockOp_factor_of_nonneg hblk_pos
    obtain ⟨U, hU_tri, hU_eq⟩ :=
      (ContinuousLinearMap.pos_iff_exists_isLowerOpBlockTriangular_adjoint_comp_self
        (A - V† ∘L W.range.topologicalClosure.starProjection ∘L V)).mp (sub_nonneg.mpr hSchur_le)
    have hfac_blk := hFactor U hU_eq
    rw [hPW_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp] at hfac_blk
    let Y := lpSplitUnconj ℂ n (ContinuousLinearMap.blockOp U 0 V W)
    have hY_props : Y ∈ toeplitzShiftStarAlg ∧ IsLowerTriangularSeqOp Y :=
      lpSplitUnconj_blockOp_scalar_mem_toeplitzShiftStarAlg_and_lowerTriangular n hU_tri hq_deg
    have hXY : X = star Y * Y := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def]
      dsimp only [Y]
      rw [adjoint_lpSplitUnconj, ← lpSplitUnconj_comp, ← hfac_blk, ← hsplit,
        lpSplitUnconj_lpSplitConj]
    exact ⟨Y, hY_props.1, hXY, hY_props.2⟩

/-- **Algebraic implication `(iii) → (i)` with lower-triangularity** (Theorem 1, lines 103–107):
for any $x \in \mathcal{A}$ with $0 \le \pi_0(x)$ on $\ell^2(\mathbb{N}_0)$, there exists
$y \in \mathcal{A}$ such that $x = y^* y$ and $\pi_0(y)$ is lower-triangular. -/
theorem exists_isLowerTriangularSeqOp_star_mul_self_of_nonneg {x : IsometryStarAlgebra}
    (hx : 0 ≤ unilateralShiftRep x) :
    ∃ y : IsometryStarAlgebra, x = star y * y ∧ IsLowerTriangularSeqOp (unilateralShiftRep y) := by
  obtain ⟨Y, hY_mem, hXY, hY_tri⟩ :=
    exists_isLowerTriangularSeqOp_star_mul_self_of_mem_toeplitzShiftStarAlg
      ((mem_toeplitzShiftStarAlg_iff _).mpr ⟨x, rfl⟩) hx
  obtain ⟨y, rfl⟩ := (mem_toeplitzShiftStarAlg_iff Y).mp hY_mem
  refine ⟨y, unilateralShiftRep_injective ?_, hY_tri⟩
  rw [map_mul, map_star, ← hXY]

/-! ### 2. Universe-Polymorphic Theorem 1 and Remark 2 -/

section MainTheoremTFAE

private abbrev ULiftL2 : Type u :=
  lp (fun _ : ULift.{u} ℕ ↦ ℂ) 2

private def uLiftL2Equiv : ULiftL2.{u} ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun f := ⟨fun n ↦ f ⟨n⟩,
    memℓp_gen ⟨‖f‖ ^ (2 : ℝ≥0∞).toReal,
      Equiv.ulift.symm.hasSum_iff.mpr (lp.hasSum_norm (by norm_num) f)⟩⟩
  invFun g := ⟨fun k ↦ g k.down,
    memℓp_gen ⟨‖g‖ ^ (2 : ℝ≥0∞).toReal,
      Equiv.ulift.hasSum_iff.mpr (lp.hasSum_norm (by norm_num) g)⟩⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  left_inv _ := by ext ⟨_⟩; rfl
  right_inv _ := by ext; rfl
  norm_map' f := by
    have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    exact (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) hp.ne').mp
      ((lp.hasSum_norm hp _).unique (Equiv.ulift.symm.hasSum_iff.mpr (lp.hasSum_norm hp f)))

private def uLiftShiftRep : IsometryStarAlgebra →⋆ₐ[ℂ] (ULiftL2.{u} →L[ℂ] ULiftL2.{u}) where
  toFun a := (uLiftL2Equiv.{u}.symm : _ →L[ℂ] _) ∘L unilateralShiftRep a ∘L
    (uLiftL2Equiv.{u} : _ →L[ℂ] _)
  map_one' := by ext f ⟨n⟩; simp
  map_mul' a b := by
    ext f ⟨n⟩
    simp only [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    rfl
  map_zero' := by ext f ⟨n⟩; simp
  map_add' a b := by
    ext f ⟨n⟩
    simp only [map_add, add_apply, ContinuousLinearMap.comp_apply]
  commutes' c := by
    ext f ⟨n⟩
    change (unilateralShiftRep (algebraMap ℂ IsometryStarAlgebra c) (uLiftL2Equiv.{u} f)) n =
      ((algebraMap ℂ (ULiftL2.{u} →L[ℂ] ULiftL2.{u}) c) f) ⟨n⟩
    rw [AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    rfl
  map_star' a := by
    have he1 : ((uLiftL2Equiv.{u} : ULiftL2.{u} →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2))† =
        (uLiftL2Equiv.{u}.symm : _ →L[ℂ] _) := uLiftL2Equiv.{u}.adjoint_eq_symm
    have he2 : ((uLiftL2Equiv.{u}.symm : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] ULiftL2.{u}))† =
        (uLiftL2Equiv.{u} : _ →L[ℂ] _) := uLiftL2Equiv.{u}.symm.adjoint_eq_symm
    rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, he1, he2,
      ContinuousLinearMap.comp_assoc]

private lemma unilateralShiftRep_nonneg_of_uLift {x : IsometryStarAlgebra}
    (h : 0 ≤ uLiftShiftRep.{u} x) : 0 ≤ unilateralShiftRep x := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive] at h ⊢
  have hconj := h.adjoint_conj (uLiftL2Equiv.{u}.symm : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] ULiftL2.{u})
  have he2 : ((uLiftL2Equiv.{u}.symm : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] ULiftL2.{u}))† =
      (uLiftL2Equiv.{u} : _ →L[ℂ] _) := uLiftL2Equiv.{u}.symm.adjoint_eq_symm
  rw [he2] at hconj
  have hid : (uLiftL2Equiv.{u} : ULiftL2.{u} →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ∘L
      uLiftShiftRep.{u} x ∘L (uLiftL2Equiv.{u}.symm : _ →L[ℂ] _) = unilateralShiftRep x := by
    ext ξ n; rfl
  rwa [hid] at hconj

/-- **Theorem 1 — Main Noncommutative Fejér–Riesz Theorem** (`arXiv:0908.3805v1`, Section 1,
lines 102–106): for any element $x \in \mathcal{A}$, the following statements are equivalent:
1. $x = y^* y$ for some $y \in \mathcal{A}$;
2. $0 \le \pi(x)$ for every unital $*$-representation $\pi$ of $\mathcal{A}$ on a complex Hilbert
   space $H$ in universe `u`;
3. $0 \le \pi_0(x)$ on $\ell^2(\mathbb{N}_0)$. -/
theorem noncomm_fejerRiesz_tfae (x : IsometryStarAlgebra) :
    [∃ y : IsometryStarAlgebra, x = star y * y,
     ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
       (π : IsometryStarAlgebra →⋆ₐ[ℂ] (H →L[ℂ] H)), 0 ≤ π x,
     0 ≤ unilateralShiftRep x].TFAE := by
  tfae_have 1 → 2 := by
    rintro ⟨y, rfl⟩ H _ _ _ π
    rw [map_mul, map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def]
    exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (ContinuousLinearMap.isPositive_adjoint_comp_self (π y))
  tfae_have 2 → 3 := fun h ↦ unilateralShiftRep_nonneg_of_uLift (h ULiftL2.{u} uLiftShiftRep.{u})
  tfae_have 3 → 1 := fun h ↦
    let ⟨y, hy, _⟩ := exists_isLowerTriangularSeqOp_star_mul_self_of_nonneg h
    ⟨y, hy⟩
  tfae_finish

/-- **Full Noncommutative Fejér–Riesz Theorem with Lower-Triangular Witness** (`arXiv:0908.3805v1`,
Theorem 1, lines 102–108): equivalence of (1) $x = y^* y$ with $\pi_0(y)$ lower-triangular,
(2) $x = y^* y$, (3) $0 \le \pi(x)$ in all Hilbert-space $*$-representations in universe `u`, and
(4) $0 \le \pi_0(x)$ on $\ell^2(\mathbb{N}_0)$. -/
theorem noncomm_fejerRiesz_full_tfae (x : IsometryStarAlgebra) :
    [∃ y : IsometryStarAlgebra, x = star y * y ∧ IsLowerTriangularSeqOp (unilateralShiftRep y),
     ∃ y : IsometryStarAlgebra, x = star y * y,
     ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
       (π : IsometryStarAlgebra →⋆ₐ[ℂ] (H →L[ℂ] H)), 0 ≤ π x,
     0 ≤ unilateralShiftRep x].TFAE := by
  have ht := noncomm_fejerRiesz_tfae.{u} x
  tfae_have 1 → 2 := fun ⟨y, hy, _⟩ ↦ ⟨y, hy⟩
  tfae_have 2 → 3 := (ht.out 1 2).mp
  tfae_have 3 → 4 := (ht.out 2 3).mp
  tfae_have 4 → 1 := exists_isLowerTriangularSeqOp_star_mul_self_of_nonneg
  tfae_finish

/-- **Self-Adjoint Quadratic-Form Version of Theorem 1**: when $x = x^*$ in $\mathcal{A}$, the four
conditions of `noncomm_fejerRiesz_full_tfae` are also equivalent to pointwise nonnegativity of the
quadratic form $\mathrm{Re}\,\langle \xi, \pi_0(x)\xi \rangle \ge 0$ on $\ell^2(\mathbb{N}_0)$. -/
theorem noncomm_fejerRiesz_selfAdjoint_tfae {x : IsometryStarAlgebra} (hx : IsSelfAdjoint x) :
    [∃ y : IsometryStarAlgebra, x = star y * y ∧ IsLowerTriangularSeqOp (unilateralShiftRep y),
     ∃ y : IsometryStarAlgebra, x = star y * y,
     ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
       (π : IsometryStarAlgebra →⋆ₐ[ℂ] (H →L[ℂ] H)), 0 ≤ π x,
     0 ≤ unilateralShiftRep x,
     ∀ ξ : lp (fun _ : ℕ ↦ ℂ) 2, 0 ≤ RCLike.re ⟪ξ, unilateralShiftRep x ξ⟫_ℂ].TFAE := by
  have ht := noncomm_fejerRiesz_full_tfae.{u} x
  tfae_have 1 ↔ 4 := ht.out 1 4
  tfae_have 2 ↔ 4 := ht.out 2 4
  tfae_have 3 ↔ 4 := ht.out 3 4
  tfae_have 4 → 5 := fun hpos ξ ↦
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hpos).re_inner_nonneg_right ξ
  tfae_have 5 → 4 := fun hre ↦ by
    have hsa : IsSelfAdjoint (unilateralShiftRep x) :=
      (isSelfAdjoint_unilateralShiftRep_iff x).mpr hx
    have hadj : (unilateralShiftRep x)† = unilateralShiftRep x := hsa.adjoint_eq
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
    refine ⟨hsa, fun ξ ↦ ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf, ← ContinuousLinearMap.adjoint_inner_right, hadj]
    exact hre ξ
  tfae_finish

/-- **Section 3, Remark 2 — Single Square vs. Finite Sums of Squares in $\mathcal{X}$**: for any
$X \in \mathcal{X} = \pi_0(\mathcal{A})$, Loewner positivity $0 \le X$, existence of a
lower-triangular Hermitian square root in $\mathcal{X}$, existence of a single Hermitian square root
in $\mathcal{X}$, and representation as a finite sum $\sum_{i=1}^m Y_i^* Y_i$ in $\mathcal{X}$ are
all equivalent. -/
theorem mem_toeplitzShiftStarAlg_nonneg_tfae
    {X : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2}
    (hX_mem : X ∈ toeplitzShiftStarAlg) :
    [0 ≤ X,
     ∃ Y ∈ toeplitzShiftStarAlg, X = star Y * Y ∧ IsLowerTriangularSeqOp Y,
     ∃ Y ∈ toeplitzShiftStarAlg, X = star Y * Y,
     ∃ (m : ℕ) (Y : Fin m → lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2),
       (∀ i, Y i ∈ toeplitzShiftStarAlg) ∧ X = ∑ i, star (Y i) * Y i].TFAE := by
  tfae_have 1 → 2 :=
    exists_isLowerTriangularSeqOp_star_mul_self_of_mem_toeplitzShiftStarAlg hX_mem
  tfae_have 2 → 3 := fun ⟨Y, hY, hXY, _⟩ ↦ ⟨Y, hY, hXY⟩
  tfae_have 3 → 4 := fun ⟨Y, hY, hXY⟩ ↦
    ⟨1, fun _ ↦ Y, fun _ ↦ hY, by rw [Fin.sum_univ_one]; exact hXY⟩
  tfae_have 4 → 1 := by
    rintro ⟨m, Y, -, rfl⟩
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def]
    exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (ContinuousLinearMap.isPositive_adjoint_comp_self (Y i))
  tfae_finish

end MainTheoremTFAE

/-! ### 3. Operator-Valued Noncommutative Fejér–Riesz Theorem (Section 3, Remark 3) -/

section OperatorVersion

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Section 3, Remark 3 — Operator-Valued Noncommutative Fejér–Riesz Theorem**
(`arXiv:0908.3805v1`, lines 296–303): for any complete complex Hilbert space $\mathcal{H}$ and any
operator $X \in \mathcal{X}_{\mathcal{H}}$ satisfying $0 \le X$ on $\ell^2(\mathbb{N}_0,
\mathcal{H})$, there exists $Y \in \mathcal{X}_{\mathcal{H}}$ such that $X = Y^* Y$ and $Y$ is
block lower-triangular. -/
theorem exists_isLowerBlockTriangularSeqOp_star_mul_self_of_nonneg
    {X : lp (fun _ : ℕ ↦ H) 2 →L[ℂ] lp (fun _ : ℕ ↦ H) 2}
    (hX_mem : X ∈ operatorToeplitzStarAlg H) (hX_pos : 0 ≤ X) :
    ∃ Y ∈ operatorToeplitzStarAlg H, X = star Y * Y ∧ IsLowerBlockTriangularSeqOp Y := by
  obtain ⟨n, p, F, hp_supp, hF, hX_eq⟩ :=
    (mem_operatorToeplitzStarAlg_iff_exists_toeplitzSeqOp_add_finite X).mp hX_mem
  have hConj_pos : 0 ≤ lpSplitConj H n X := (nonneg_lpSplitConj_iff n X).mpr hX_pos
  have hp_tail : (lpSplitConj H n X).blockEntry22 = p.toeplitzSeqOp := by
    rw [hX_eq, lpSplitConj_add, lpSplitConj_eq_blockOp_of_finite_corner n hF]
    conv_lhs =>
      rw [← ContinuousLinearMap.blockOp_blockEntries (lpSplitConj H n p.toeplitzSeqOp)]
    rw [← ContinuousLinearMap.blockOp_add, ContinuousLinearMap.blockEntry22_blockOp, add_zero,
      blockEntry22_lpSplitConj_toeplitzSeqOp]
  have hp_nonneg : 0 ≤ p.toeplitzSeqOp := hp_tail ▸ nonneg_blockEntry22_of_nonneg hConj_pos
  obtain ⟨q, G, hq_deg, hq_outer, hq_fac⟩ :=
    LaurentPolynomial.exists_outer_operator_fejerRiesz_of_toeplitzSeqOp_nonneg n hp_supp hp_nonneg
  let _ : CompleteSpace ↥G := hq_outer.completeSpace
  let W := q.toLaurent.toeplitzSeqOp
  let V := (lpSplitConj H n W).blockEntry21
  set A := (lpSplitConj H n X).blockEntry11
  have hsplit : lpSplitConj H n X =
      ContinuousLinearMap.blockOp A (V† ∘L W) (W† ∘L V) (W† ∘L W) :=
    lpSplitConj_eq_blockOp_of_eq_star_toLaurent_mul_self n q hF (hq_fac ▸ hX_eq)
  have hblk_pos : 0 ≤ ContinuousLinearMap.blockOp A (V† ∘L W) (W† ∘L V) (W† ∘L W) :=
    hsplit ▸ hConj_pos
  let P_W := W.range.topologicalClosure.starProjection
  obtain ⟨hSchur_le, hFactor⟩ :=
    ContinuousLinearMap.starProjection_range_le_and_blockOp_factor_of_nonneg hblk_pos
  obtain ⟨U, hU_tri, hU_eq⟩ :=
    (ContinuousLinearMap.pos_iff_exists_isLowerOpBlockTriangular_adjoint_comp_self
      (A - V† ∘L P_W ∘L V)).mp (sub_nonneg.mpr hSchur_le)
  have hfac_blk := hFactor U hU_eq
  let Y := lpSplitUnconj H n (ContinuousLinearMap.blockOp U 0 (P_W ∘L V) W)
  have hP_coord : ∀ (η : lp (fun _ : ℕ ↦ H) 2) (m : ℕ), P_W η m = G.starProjection (η m) :=
    fun η m ↦ hq_outer.starProjection_closure_range_toeplitzSeqOp_apply η m
  have hP₀_fix : ∀ k : ℕ, G.starProjection ∘L q.coeff k = q.coeff k := fun k ↦ by
    ext v : 1
    exact Submodule.starProjection_eq_self_iff.mpr (hq_outer.range_coeff_le k ⟨v, rfl⟩)
  have hY_props : Y ∈ operatorToeplitzStarAlg H ∧ IsLowerBlockTriangularSeqOp Y :=
    lpSplitUnconj_blockOp_mem_operatorToeplitzStarAlg_and_lowerTriangular
      n hU_tri hq_deg hP_coord hP₀_fix rfl
  have hXY : X = star Y * Y := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def]
    dsimp only [Y]
    rw [adjoint_lpSplitUnconj, ← lpSplitUnconj_comp, ← hfac_blk, ← hsplit,
      lpSplitUnconj_lpSplitConj]
  exact ⟨Y, hY_props.1, hXY, hY_props.2⟩

/-- **Positivity characterization in $\mathcal{X}_{\mathcal{H}}$** (Section 3, Remark 3): an
operator $X \in \mathcal{X}_{\mathcal{H}}$ satisfies $0 \le X$ if and only if $X = Y^* Y$ for some
block lower-triangular operator $Y \in \mathcal{X}_{\mathcal{H}}$. -/
theorem operator_noncomm_fejerRiesz_iff
    {X : lp (fun _ : ℕ ↦ H) 2 →L[ℂ] lp (fun _ : ℕ ↦ H) 2}
    (hX_mem : X ∈ operatorToeplitzStarAlg H) :
    0 ≤ X ↔ ∃ Y ∈ operatorToeplitzStarAlg H, X = star Y * Y ∧ IsLowerBlockTriangularSeqOp Y := by
  refine ⟨exists_isLowerBlockTriangularSeqOp_star_mul_self_of_nonneg hX_mem, ?_⟩
  rintro ⟨Y, -, rfl, -⟩
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def]
  exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.isPositive_adjoint_comp_self Y)

end OperatorVersion

/-! ### 4. Infinite-Dimensional Non-Vacuity Witness for Remark 3 -/

section InfiniteDimWitness

/-- **Infinite-dimensional intended-domain witness for Section 3, Remark 3**: on the
infinite-dimensional Hilbert space $H = \ell^2(\mathbb{N}_0)$, there exists a positive operator
$X \in \mathcal{X}_H$ on $\ell^2(\mathbb{N}_0, H)$ whose $(1, 0)$ operator block is the
non-self-adjoint unilateral shift `lp.unilateralShift`, and which admits a block lower-triangular
factorization $X = Y^* Y$ with $Y \in \mathcal{X}_H$. -/
theorem exists_infiniteDim_operator_fejerRiesz_witness :
    ∃ X : lp (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ ℂ) 2) 2 →L[ℂ]
        lp (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ ℂ) 2) 2,
      X ∈ operatorToeplitzStarAlg (lp (fun _ : ℕ ↦ ℂ) 2) ∧
      0 ≤ X ∧
      lpOpEntry X 1 0 = lp.unilateralShift ∧
      ¬ IsSelfAdjoint (lpOpEntry X 1 0) ∧
      ∃ Y ∈ operatorToeplitzStarAlg (lp (fun _ : ℕ ↦ ℂ) 2),
        X = star Y * Y ∧ IsLowerBlockTriangularSeqOp Y := by
  let H₀ := lp (fun _ : ℕ ↦ ℂ) 2
  let S₀ : H₀ →L[ℂ] H₀ := lp.unilateralShift
  let q₀ : (H₀ →L[ℂ] H₀)[T;T⁻¹] :=
    1 + LaurentPolynomial.C S₀ * LaurentPolynomial.T 1
  let p₀ : (H₀ →L[ℂ] H₀)[T;T⁻¹] := star q₀ * q₀
  let X₀ : lp (fun _ : ℕ ↦ H₀) 2 →L[ℂ] lp (fun _ : ℕ ↦ H₀) 2 := p₀.toeplitzSeqOp
  have hq₀_neg : ∀ k : ℤ, k < 0 → q₀.coeff k = 0 := fun k hk ↦ by
    dsimp only [q₀]
    rw [← LaurentPolynomial.T_zero, ← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, LaurentPolynomial.T_apply,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    simp [show (0 : ℤ) ≠ k by omega, show (1 : ℤ) ≠ k by omega]
  have hX_mem : X₀ ∈ operatorToeplitzStarAlg H₀ :=
    toeplitzSeqOp_mem_operatorToeplitzStarAlg p₀
  have hX_pos : 0 ≤ X₀ := by
    have hcomp : X₀ = (q₀.toeplitzSeqOp)† ∘L q₀.toeplitzSeqOp := by
      dsimp only [X₀, p₀]
      rw [← LaurentPolynomial.toeplitzSeqOp_star_comp_self_of_coeff_neg_eq_zero hq₀_neg,
        LaurentPolynomial.adjoint_toeplitzSeqOp]
    rw [hcomp]
    exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (ContinuousLinearMap.isPositive_adjoint_comp_self q₀.toeplitzSeqOp)
  have hX_10 : lpOpEntry X₀ 1 0 = lp.unilateralShift := by
    dsimp only [X₀]
    rw [lpOpEntry_toeplitzSeqOp]
    have hexpand : p₀ = (1 + LaurentPolynomial.C (star S₀) * LaurentPolynomial.T (-1)) *
        (1 + LaurentPolynomial.C S₀ * LaurentPolynomial.T 1) := by
      dsimp only [p₀, q₀]
      rw [star_add, star_one, star_mul, LaurentPolynomial.star_T, LaurentPolynomial.star_C,
        LaurentPolynomial.T_mul]
    have hprod : p₀ = AddMonoidAlgebra.single 0 (1 : H₀ →L[ℂ] H₀) +
        AddMonoidAlgebra.single 1 S₀ +
        AddMonoidAlgebra.single (-1) (star S₀) +
        AddMonoidAlgebra.single 0 (star S₀ * S₀) := by
      rw [hexpand, add_mul, one_mul, mul_add, mul_one]
      have hterm : (LaurentPolynomial.C (star S₀) * LaurentPolynomial.T (-1)) *
          (LaurentPolynomial.C S₀ * LaurentPolynomial.T 1) =
          AddMonoidAlgebra.single 0 (star S₀ * S₀) := by
        rw [← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
          AddMonoidAlgebra.single_mul_single, show (-1 : ℤ) + 1 = 0 by omega]
      rw [hterm, ← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
        ← add_assoc]
      rfl
    rw [show ((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) = 1 by omega, hprod]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    simp [S₀]
  have hnot_sa : ¬ IsSelfAdjoint (lpOpEntry X₀ 1 0) := by
    rw [hX_10, isSelfAdjoint_iff, lp.star_unilateralShift]
    intro h
    have hev := congrArg (fun T : H₀ →L[ℂ] H₀ ↦ T (l2NatBasis 0) 1) h
    rw [unilateralLeftShift_l2NatBasis, unilateralShift_l2NatBasis] at hev
    simp at hev
  exact ⟨X₀, hX_mem, hX_pos, hX_10, hnot_sa,
    exists_isLowerBlockTriangularSeqOp_star_mul_self_of_nonneg hX_mem hX_pos⟩

end InfiniteDimWitness

end Papers.arxiv_0908_3805

end

