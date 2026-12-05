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
public import Papers.arxiv_0908_3805.IsometryAlgebra

import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
import TauCeti.Analysis.Normed.Lp.Reindex

/-!
# Toeplitz-Plus-Finite-Matrix Decomposition and Finite/Tail Block Splitting

This module formalizes the structural Toeplitz-plus-finite-rank decomposition of the unilateral
shift $*$-algebra $\mathcal{X} = \pi_0(\mathcal{A}) \subseteq \mathcal{B}(\ell^2(\mathbb{N}_0))$,
its infinite-matrix characterization, its operator-valued generalization on
$\ell^2(\mathbb{N}_0, \mathcal{H})$, and the finite/tail Hilbert direct-sum block splitting from
Savchuk and Schmüdgen (`arXiv:0908.3805v1`):

1. **Toeplitz-plus-finite-matrix decomposition**: $\mathcal{X} = \mathcal{T}_p + \mathcal{F}$,
   where $\mathcal{T}_p$ consists of Toeplitz operators with Laurent polynomial symbols and
   $\mathcal{F}$ consists of bounded operators with finite-corner matrices, together with the
   explicit corner-plus-Toeplitz matrix characterization of membership in $\mathcal{X}$.
2. **Operator-valued block-matrix $*$-algebra**: for any complex Hilbert space $\mathcal{H}$,
   the set $\mathcal{X}_{\mathcal{H}}$ of bounded operators on $\ell^2(\mathbb{N}_0, \mathcal{H})$
   having finite $(n + 1) \times (n + 1)$ upper-left operator block corners and finitely supported
   block-Toeplitz diagonals outside the corner, its equivalence with operator-valued Toeplitz
   operators plus finite-corner operators, and block lower-triangularity.
3. **Finite/tail Hilbert direct-sum splitting**: the unitary equivalence
   $\ell^2(\mathbb{N}_0, \mathcal{H}) \simeq \mathcal{H}^{n+1} \oplus_2
   \ell^2(\mathbb{N}_0, \mathcal{H})$ separating coordinates $\{0, \dots, n\}$ from the shifted
   tail $\{n + 1, n + 2, \dots\}$, and the $2 \times 2$ block decompositions of finite-corner
   operators, analytic Toeplitz operators, Hermitian Toeplitz squares, and lower-triangular
   Cholesky reconstructions.

## Main declarations

* `Papers.«arxiv-0908.3805».laurentToeplitzOps`,
  `Papers.«arxiv-0908.3805».laurentToeplitzHardyOps`,
  `Papers.«arxiv-0908.3805».mem_laurentToeplitzOps_iff_conj_hardy`: scalar Laurent-polynomial
  Toeplitz operators on $\ell^2(\mathbb{N}_0)$ and boundary Hardy space $H^2(\mathbb{T})$.
* `Papers.«arxiv-0908.3805».laurentToeplitzOps_subset_toeplitzShiftStarAlg`,
  `Papers.«arxiv-0908.3805».star_unilateralShift_mul_scalarToeplitzSeqOp`,
  `Papers.«arxiv-0908.3805».unilateralShift_mul_mem_laurentToeplitzOps_add_finiteMatrixOps`,
  `Papers.«arxiv-0908.3805».star_unilateralShift_mul_mem_laurentToeplitzOps_add_finiteMatrixOps`:
  inclusion $\mathcal{T}_p \subseteq \mathcal{X}$ and shift-absorption relations
  $S \cdot \mathcal{T}_p \subseteq \mathcal{T}_p + \mathcal{F}$ and
  $S^* \cdot \mathcal{T}_p \subseteq \mathcal{T}_p + \mathcal{F}$.
* `Papers.«arxiv-0908.3805».toeplitzShiftStarAlg_eq_laurentToeplitzOps_add_finiteMatrixOps`,
  `Papers.«arxiv-0908.3805».mem_toeplitzShiftStarAlg_iff_exists_toeplitz_add_finite`,
  `Papers.«arxiv-0908.3805».mem_toeplitzShiftStarAlg_iff_matrixRep`:
  $\mathcal{X} = \mathcal{T}_p + \mathcal{F}$ and the corner-plus-Toeplitz matrix characterization.
* `Papers.«arxiv-0908.3805».lpOpEntry`, `Papers.«arxiv-0908.3805».IsLowerBlockTriangularSeqOp`,
  `Papers.«arxiv-0908.3805».operatorToeplitzStarAlg`,
  `Papers.«arxiv-0908.3805».mem_operatorToeplitzStarAlg_iff_exists_toeplitzSeqOp_add_finite`,
  `Papers.«arxiv-0908.3805».mem_operatorToeplitzStarAlg_complex_iff`: operator-valued block
  entries, block lower-triangularity, and the operator-valued algebra $\mathcal{X}_{\mathcal{H}}$.
* `Papers.«arxiv-0908.3805».lpSplitEquiv`, `Papers.«arxiv-0908.3805».lpSplitConj`,
  `Papers.«arxiv-0908.3805».lpSplitUnconj`,
  `Papers.«arxiv-0908.3805».lpSplitConj_eq_blockOp_of_finite_corner`,
  `Papers.«arxiv-0908.3805».lpSplitConj_toLaurent_toeplitzSeqOp`,
  `Papers.«arxiv-0908.3805».lpSplitConj_eq_blockOp_of_eq_star_toLaurent_mul_self`,
  `Papers.«arxiv-0908.3805».lpSplitUnconj_blockOp_mem_operatorToeplitzStarAlg_and_lowerTriangular`,
  `Papers.«arxiv-0908.3805».lpSplitUnconj_blockOp_mem_toeplitzShiftStarAlg_and_lowerTriangular`:
  finite/tail Hilbert direct-sum splitting and $2 \times 2$ block decompositions.

## Source correspondence

- `arXiv:0908.3805v1`, Section 2 (Lemma 1):
  `Papers.«arxiv-0908.3805».laurentToeplitzOps`,
  `Papers.«arxiv-0908.3805».laurentToeplitzHardyOps`,
  `Papers.«arxiv-0908.3805».mem_laurentToeplitzOps_iff_conj_hardy`,
  `Papers.«arxiv-0908.3805».laurentToeplitzOps_subset_toeplitzShiftStarAlg`,
  `Papers.«arxiv-0908.3805».star_unilateralShift_mul_scalarToeplitzSeqOp`,
  `Papers.«arxiv-0908.3805».unilateralShift_mul_mem_laurentToeplitzOps_add_finiteMatrixOps`,
  `Papers.«arxiv-0908.3805».star_unilateralShift_mul_mem_laurentToeplitzOps_add_finiteMatrixOps`,
  `Papers.«arxiv-0908.3805».toeplitzShiftStarAlg_eq_laurentToeplitzOps_add_finiteMatrixOps`,
  `Papers.«arxiv-0908.3805».mem_toeplitzShiftStarAlg_iff_exists_toeplitz_add_finite`.
- `arXiv:0908.3805v1`, Section 2 (Eq. (4), Eq. (5), Eq. (6)):
  `Papers.«arxiv-0908.3805».mem_toeplitzShiftStarAlg_iff_matrixRep`,
  `Papers.«arxiv-0908.3805».lpSplitEquiv`, `Papers.«arxiv-0908.3805».lpSplitConj`,
  `Papers.«arxiv-0908.3805».lpSplitUnconj`,
  `Papers.«arxiv-0908.3805».lpSplitConj_eq_blockOp_of_finite_corner`,
  `Papers.«arxiv-0908.3805».lpSplitConj_toLaurent_toeplitzSeqOp`,
  `Papers.«arxiv-0908.3805».lpSplitConj_eq_blockOp_of_eq_star_toLaurent_mul_self`,
  `Papers.«arxiv-0908.3805».lpSplitConj_eq_blockOp_of_eq_star_toLaurent_mul_self_scalar`,
  `Papers.«arxiv-0908.3805».lpSplitUnconj_blockOp_mem_toeplitzShiftStarAlg_and_lowerTriangular`,
  `lpSplitUnconj_blockOp_scalar_mem_toeplitzShiftStarAlg_and_lowerTriangular`.
- `arXiv:0908.3805v1`, Section 3, Remark 3:
  `Papers.«arxiv-0908.3805».lpOpEntry`, `Papers.«arxiv-0908.3805».IsLowerBlockTriangularSeqOp`,
  `Papers.«arxiv-0908.3805».operatorToeplitzStarAlg`,
  `Papers.«arxiv-0908.3805».mem_operatorToeplitzStarAlg_iff_exists_toeplitzSeqOp_add_finite`,
  `Papers.«arxiv-0908.3805».mem_operatorToeplitzStarAlg_complex_iff`,
  `Papers.«arxiv-0908.3805».diag_comp_blockEntry21_toLaurent_toeplitzSeqOp`,
  `Papers.«arxiv-0908.3805».lpSplitUnconj_blockOp_mem_operatorToeplitzStarAlg_and_lowerTriangular`.
-/

public section
noncomputable section

open PaperLib Polynomial
open scoped ENNReal InnerProduct InnerProductSpace LaurentPolynomial PaperLib.AddGroupStarAlgebra
  Pointwise

universe u

namespace Papers.arxiv_0908_3805

/-! ### 1. Toeplitz-Plus-Finite-Matrix Decomposition and Matrix Representation -/

/-- The set $\mathcal{T}_p$ of Toeplitz sequence operators on $\ell^2(\mathbb{N}_0)$ with scalar
Laurent-polynomial symbols $p \in \mathbb{C}[T; T^{-1}]$. -/
def laurentToeplitzOps : Set (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :=
  Set.range LaurentPolynomial.scalarToeplitzSeqOp

/-- Explicit definitional formula for `laurentToeplitzOps`. -/
theorem laurentToeplitzOps_def :
    laurentToeplitzOps = Set.range LaurentPolynomial.scalarToeplitzSeqOp := (rfl)

@[grind =] theorem mem_laurentToeplitzOps_iff
    (T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :
    T ∈ laurentToeplitzOps ↔ ∃ p : ℂ[T;T⁻¹], p.scalarToeplitzSeqOp = T := (Iff.rfl)

/-- The set of Toeplitz operators on boundary Hardy space $H^2(\mathbb{T})$ (`TauCeti.HardySpace`)
with trigonometric-polynomial symbols associated to $p \in \mathbb{C}[T; T^{-1}]$. -/
def laurentToeplitzHardyOps : Set (TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :=
  {T | ∃ p : ℂ[T;T⁻¹], T = TauCeti.toeplitz p.laurentToCircleLinf}

/-- Explicit definitional formula for `laurentToeplitzHardyOps`. -/
theorem laurentToeplitzHardyOps_def :
    laurentToeplitzHardyOps =
      {T | ∃ p : ℂ[T;T⁻¹], T = TauCeti.toeplitz p.laurentToCircleLinf} := (rfl)

@[grind =] theorem mem_laurentToeplitzHardyOps_iff
    (T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :
    T ∈ laurentToeplitzHardyOps ↔ ∃ p : ℂ[T;T⁻¹], T = TauCeti.toeplitz p.laurentToCircleLinf :=
  (Iff.rfl)

/-- Unitary intertwining between `laurentToeplitzHardyOps` on $H^2(\mathbb{T})$ and
`laurentToeplitzOps` on $\ell^2(\mathbb{N}_0)$ via `TauCeti.hardyBasis.repr`. -/
theorem mem_laurentToeplitzOps_iff_conj_hardy
    (T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :
    TauCeti.hardyBasis.repr.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
        TauCeti.hardyBasis.repr.symm.toLinearIsometry.toContinuousLinearMap ∈ laurentToeplitzOps ↔
      T ∈ laurentToeplitzHardyOps := by
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨p, ?_⟩, fun ⟨p, hp⟩ ↦ ⟨p, ?_⟩⟩
  · have hconj := (LaurentPolynomial.conj_hardyBasis_repr_toeplitz_laurentToCircleLinf p).trans hp
    refine ContinuousLinearMap.ext fun f ↦ TauCeti.hardyBasis.repr.injective ?_
    have hf := DFunLike.congr_fun hconj (TauCeti.hardyBasis.repr f)
    simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.symm_apply_apply] using hf.symm
  · rw [hp, LaurentPolynomial.conj_hardyBasis_repr_toeplitz_laurentToCircleLinf]

/-- Every Laurent-polynomial Toeplitz operator belongs to $\mathcal{X} = \pi_0(\mathcal{A})$. -/
theorem scalarToeplitzSeqOp_mem_toeplitzShiftStarAlg (p : ℂ[T;T⁻¹]) :
    p.scalarToeplitzSeqOp ∈ toeplitzShiftStarAlg := by
  induction p using LaurentPolynomial.induction_on' with
  | add _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
  | C_mul_T k c =>
    rw [← LaurentPolynomial.smul_eq_C_mul, map_smul]
    refine Subalgebra.smul_mem toeplitzShiftStarAlg.toSubalgebra ?_ c
    change _ ∈ toeplitzShiftStarAlg
    rw [mem_toeplitzShiftStarAlg_iff]
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · rw [LaurentPolynomial.scalarToeplitzSeqOp_T_natCast]
      exact ⟨isometryGen ^ n, by simp⟩
    · rw [LaurentPolynomial.scalarToeplitzSeqOp_T_neg_natCast]
      exact ⟨(star isometryGen) ^ n, by simp [map_star]⟩

/-- Inclusion $\mathcal{T}_p \subseteq \mathcal{X}$ of Laurent-polynomial Toeplitz operators into
the unilateral shift $*$-algebra. -/
theorem laurentToeplitzOps_subset_toeplitzShiftStarAlg :
    laurentToeplitzOps ⊆
      (toeplitzShiftStarAlg : Set (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) := by
  rintro _ ⟨p, rfl⟩; exact scalarToeplitzSeqOp_mem_toeplitzShiftStarAlg p

private lemma inner_l2NatBasis_scalarToeplitzSeqOp (p : ℂ[T;T⁻¹]) (i j : ℕ) :
    ⟪l2NatBasis i, p.scalarToeplitzSeqOp (l2NatBasis j)⟫_ℂ = p.coeff ((i : ℤ) - (j : ℤ)) := by
  rw [l2NatBasis_def, l2NatBasis_def, LaurentPolynomial.inner_single_scalarToeplitzSeqOp_single]
  simp [RCLike.inner_apply]

/-- Left multiplication by $S^*$ shifts the Laurent symbol by $T^{-1}$:
$S^* T_p = T_{T(-1) \cdot p}$. -/
theorem star_unilateralShift_mul_scalarToeplitzSeqOp (p : ℂ[T;T⁻¹]) :
    star lp.unilateralShift * p.scalarToeplitzSeqOp =
      (LaurentPolynomial.T (-1) * p).scalarToeplitzSeqOp := by
  have h1 : lp.unilateralShift = (LaurentPolynomial.T 1 : ℂ[T;T⁻¹]).scalarToeplitzSeqOp := by
    simpa using (LaurentPolynomial.scalarToeplitzSeqOp_T_natCast 1).symm
  have hneg : ∀ k : ℤ, k < 0 → (LaurentPolynomial.T (1 : ℤ) : ℂ[T;T⁻¹]).coeff k = 0 :=
    fun k hk ↦ by rw [LaurentPolynomial.T_apply]; exact ite_eq_right (by omega)
  apply star_injective
  rw [star_mul, star_star, LaurentPolynomial.star_scalarToeplitzSeqOp,
    LaurentPolynomial.star_scalarToeplitzSeqOp, h1, star_mul, LaurentPolynomial.star_T, neg_neg]
  exact LaurentPolynomial.scalarToeplitzSeqOp_comp_of_coeff_neg_eq_zero (star p) hneg

/-- Shift absorption on the left by $S^*$: for every $p \in \mathbb{C}[T; T^{-1}]$,
$S^* T_p \in \mathcal{T}_p + \mathcal{F}$. -/
theorem star_unilateralShift_mul_mem_laurentToeplitzOps_add_finiteMatrixOps (p : ℂ[T;T⁻¹]) :
    star lp.unilateralShift * p.scalarToeplitzSeqOp ∈ laurentToeplitzOps + finiteMatrixOps := by
  rw [star_unilateralShift_mul_scalarToeplitzSeqOp]
  exact ⟨_, ⟨LaurentPolynomial.T (-1) * p, rfl⟩, 0, zero_mem_finiteMatrixOps, add_zero _⟩

/-- Shift absorption on the left by $S$: for every $p \in \mathbb{C}[T; T^{-1}]$,
$S T_p \in \mathcal{T}_p + \mathcal{F}$. -/
theorem unilateralShift_mul_mem_laurentToeplitzOps_add_finiteMatrixOps (p : ℂ[T;T⁻¹]) :
    lp.unilateralShift * p.scalarToeplitzSeqOp ∈ laurentToeplitzOps + finiteMatrixOps := by
  set F := lp.unilateralShift * p.scalarToeplitzSeqOp -
    (LaurentPolynomial.T 1 * p).scalarToeplitzSeqOp
  refine ⟨(LaurentPolynomial.T 1 * p).scalarToeplitzSeqOp, ⟨LaurentPolynomial.T 1 * p, rfl⟩,
    F, ?_, by simp [F]⟩
  rw [mem_finiteMatrixOps_iff']
  refine ⟨p.coeff.support.sup Int.natAbs, fun i j hij ↦ ?_⟩
  simp only [F, sub_apply, inner_sub_right, inner_l2NatBasis_scalarToeplitzSeqOp]
  rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left, lp.adjoint_unilateralShift]
  cases i with
  | zero =>
    rw [unilateralLeftShift_l2NatBasis]
    simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, inner_zero_left, zero_sub, neg_eq_zero]
    have hj : p.coeff.support.sup Int.natAbs < j := hij.resolve_left (Nat.not_lt_zero _)
    have hcoeff : (LaurentPolynomial.T 1 * p).coeff (((0 : ℕ) : ℤ) - (j : ℤ)) =
        p.coeff (-(j : ℤ) - 1) := by
      rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (-(j : ℤ) - 1)
        (fun m _ ↦ by omega), one_mul]
    rw [hcoeff]
    apply Finsupp.notMem_support_iff.mp
    intro hmem
    have hle : (-(j : ℤ) - 1).natAbs ≤ p.coeff.support.sup Int.natAbs := Finset.le_sup hmem
    omega
  | succ m =>
    simp only [unilateralLeftShift_l2NatBasis, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
    rw [inner_l2NatBasis_scalarToeplitzSeqOp]
    have hcoeff : (LaurentPolynomial.T 1 * p).coeff (((m + 1 : ℕ) : ℤ) - (j : ℤ)) =
        p.coeff ((m : ℤ) - (j : ℤ)) := by
      rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff ((m : ℤ) - (j : ℤ))
        (fun m' _ ↦ by omega), one_mul]
    rw [hcoeff, sub_self]

/-- **Toeplitz-plus-finite-matrix decomposition** (Lemma 1): the unilateral shift
$*$-algebra $\mathcal{X} = \pi_0(\mathcal{A})$ equals $\mathcal{T}_p + \mathcal{F}$. -/
theorem toeplitzShiftStarAlg_eq_laurentToeplitzOps_add_finiteMatrixOps :
    (toeplitzShiftStarAlg : Set (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) =
      laurentToeplitzOps + finiteMatrixOps := by
  let Yset : Set (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :=
    laurentToeplitzOps + finiteMatrixOps
  have hadd : ∀ {A B}, A ∈ Yset → B ∈ Yset → A + B ∈ Yset := by
    rintro _ _ ⟨_, ⟨p₁, rfl⟩, F₁, hF₁, rfl⟩ ⟨_, ⟨p₂, rfl⟩, F₂, hF₂, rfl⟩
    refine ⟨(p₁ + p₂).scalarToeplitzSeqOp, ⟨p₁ + p₂, rfl⟩, F₁ + F₂,
      add_mem_finiteMatrixOps hF₁ hF₂, ?_⟩
    rw [map_add]; exact add_add_add_comm _ _ _ _
  have hsmul : ∀ (c : ℂ) {A}, A ∈ Yset → c • A ∈ Yset := by
    rintro c _ ⟨_, ⟨p, rfl⟩, F, hF, rfl⟩
    refine ⟨(c • p).scalarToeplitzSeqOp, ⟨c • p, rfl⟩, c • F, smul_mem_finiteMatrixOps c hF, ?_⟩
    rw [map_smul, smul_add]
  have hzero : (0 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ∈ Yset :=
    ⟨0, ⟨0, map_zero _⟩, 0, zero_mem_finiteMatrixOps, add_zero 0⟩
  have hone : (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ∈ Yset :=
    ⟨1, ⟨1, by simpa using LaurentPolynomial.scalarToeplitzSeqOp_T_natCast 0⟩,
      0, zero_mem_finiteMatrixOps, add_zero 1⟩
  have hS : ∀ {A}, A ∈ Yset → lp.unilateralShift * A ∈ Yset := by
    rintro _ ⟨_, ⟨p, rfl⟩, F, hF, rfl⟩
    rw [mul_add]
    exact hadd (unilateralShift_mul_mem_laurentToeplitzOps_add_finiteMatrixOps p)
      ⟨0, ⟨0, map_zero _⟩, lp.unilateralShift * F, unilateralShift_mul_mem_finiteMatrixOps hF,
        zero_add _⟩
  have hSstar : ∀ {A}, A ∈ Yset → star lp.unilateralShift * A ∈ Yset := by
    rintro _ ⟨_, ⟨p, rfl⟩, F, hF, rfl⟩
    rw [mul_add]
    exact hadd (star_unilateralShift_mul_mem_laurentToeplitzOps_add_finiteMatrixOps p)
      ⟨0, ⟨0, map_zero _⟩, star lp.unilateralShift * F,
        star_unilateralShift_mul_mem_finiteMatrixOps hF, zero_add _⟩
  have hword : ∀ i j : ℕ,
      lp.unilateralShift ^ i * (star lp.unilateralShift) ^ j ∈ Yset := by
    intro i j
    have hj : (star lp.unilateralShift) ^ j ∈ Yset := by
      induction j with
      | zero => simpa using hone
      | succ m ih => rw [pow_succ']; exact hSstar ih
    induction i with
    | zero => simpa using hj
    | succ m ih => rw [pow_succ', mul_assoc]; exact hS ih
  refine Set.Subset.antisymm ?_ ?_
  · intro A hA
    obtain ⟨x, rfl⟩ := (mem_toeplitzShiftStarAlg_iff A).mp hA
    obtain ⟨c, rfl⟩ := exists_finsupp_eq_sum_isometryGen_pow x
    rw [Finsupp.sum, map_sum]
    have hsum : ∀ s : Finset (ℕ × ℕ),
        (∑ p ∈ s, unilateralShiftRep (c p • (isometryGen ^ p.1 * (star isometryGen) ^ p.2))) ∈
          Yset := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using hzero
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, map_smul, map_mul, map_pow, map_pow, map_star,
          unilateralShiftRep_isometryGen]
        exact hadd (hsmul (c a) (hword a.1 a.2)) ih
    exact hsum c.support
  · rintro _ ⟨T, hT, F, hF, rfl⟩
    exact add_mem (laurentToeplitzOps_subset_toeplitzShiftStarAlg hT)
      (finiteMatrixOps_subset_toeplitzShiftStarAlg hF)

/-- Elementwise form of `toeplitzShiftStarAlg_eq_laurentToeplitzOps_add_finiteMatrixOps`. -/
@[grind =] theorem mem_toeplitzShiftStarAlg_iff_exists_toeplitz_add_finite
    (X : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :
    X ∈ toeplitzShiftStarAlg ↔
      ∃ (p : ℂ[T;T⁻¹]) (F : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2),
        F ∈ finiteMatrixOps ∧ X = p.scalarToeplitzSeqOp + F := by
  change X ∈ (toeplitzShiftStarAlg : Set _) ↔ _
  rw [toeplitzShiftStarAlg_eq_laurentToeplitzOps_add_finiteMatrixOps, Set.mem_add]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨p, rfl⟩, F, hF, hX⟩; exact ⟨p, F, hF, hX.symm⟩
  · rintro ⟨p, F, hF, rfl⟩; exact ⟨p.scalarToeplitzSeqOp, ⟨p, rfl⟩, F, hF, rfl⟩

private lemma coeff_sum_Icc_C_mul_T {R : Type*} [Semiring R] {n : ℕ} {d : ℤ → R}
    (hd : ∀ k : ℤ, (n : ℤ) < |k| → d k = 0) (m : ℤ) :
    (∑ k ∈ Finset.Icc (-(n : ℤ)) n, LaurentPolynomial.C (d k) * LaurentPolynomial.T k).coeff m =
      d m := by
  simp_rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_sum,
    AddMonoidAlgebra.coeff_single, Finset.sum_apply', Finsupp.single_apply]
  rw [Finset.sum_ite_eq' (Finset.Icc (-(n : ℤ)) n) m d]
  split_ifs with hm
  · rfl
  · have hgt : (n : ℤ) < |m| := by
      rw [Finset.mem_Icc, not_and_or] at hm
      rw [lt_abs]
      rcases hm with h1 | h2 <;> [right; left] <;> omega
    exact (hd m hgt).symm

/-- **Infinite-matrix representation of $\mathcal{X}$** (Eq. (4)): a bounded operator $X$
on $\ell^2(\mathbb{N}_0)$ belongs to $\mathcal{X} = \pi_0(\mathcal{A})$ if and only if its matrix in
the standard basis $\{e_k\}_{k \ge 0}$ consists of an $(n + 1) \times (n + 1)$ upper-left corner
`xCorner` together with constant Toeplitz diagonals `xDiag (i - j)` supported on $|k| \le n$ outside
the corner. -/
theorem mem_toeplitzShiftStarAlg_iff_matrixRep
    (X : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :
    X ∈ toeplitzShiftStarAlg ↔
      ∃ (n : ℕ) (xCorner : Fin (n + 1) → Fin (n + 1) → ℂ) (xDiag : ℤ → ℂ),
        (∀ k : ℤ, (n : ℤ) < |k| → xDiag k = 0) ∧
          ∀ i j : ℕ,
            ⟪l2NatBasis i, X (l2NatBasis j)⟫_ℂ =
              if h : i ≤ n ∧ j ≤ n then
                xCorner ⟨i, Nat.lt_succ_of_le h.1⟩ ⟨j, Nat.lt_succ_of_le h.2⟩
              else
                xDiag ((i : ℤ) - (j : ℤ)) := by
  rw [mem_toeplitzShiftStarAlg_iff_exists_toeplitz_add_finite]
  refine ⟨?_, ?_⟩
  · rintro ⟨p, F, hF, rfl⟩
    obtain ⟨kF, hkF⟩ := (mem_finiteMatrixOps_iff' F).mp hF
    let kp : ℕ := p.coeff.support.sup Int.natAbs
    let n : ℕ := max kF kp
    refine ⟨n, fun i j ↦ ⟪l2NatBasis i.1, (p.scalarToeplitzSeqOp + F) (l2NatBasis j.1)⟫_ℂ,
      fun k ↦ p.coeff k, fun k hk ↦ ?_, fun i j ↦ ?_⟩
    · apply Finsupp.notMem_support_iff.mp
      intro hmem
      have hle : k.natAbs ≤ n := le_trans (Finset.le_sup hmem) (le_max_right kF kp)
      have hle' : |k| ≤ (n : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hle
      exact not_lt_of_ge hle' hk
    · split_ifs with h
      · rfl
      · have hij : kF < i ∨ kF < j := by
          rw [not_and_or] at h
          exact h.imp (fun hi ↦ lt_of_le_of_lt (le_max_left kF kp) (not_le.mp hi))
            (fun hj ↦ lt_of_le_of_lt (le_max_left kF kp) (not_le.mp hj))
        rw [add_apply, inner_add_right, hkF i j hij, add_zero,
          inner_l2NatBasis_scalarToeplitzSeqOp]
  · rintro ⟨n, xCorner, xDiag, hsupp, hmat⟩
    let p : ℂ[T;T⁻¹] :=
      ∑ k ∈ Finset.Icc (-(n : ℤ)) n, LaurentPolynomial.C (xDiag k) * LaurentPolynomial.T k
    have hp_coeff : ∀ m : ℤ, p.coeff m = xDiag m := coeff_sum_Icc_C_mul_T hsupp
    refine ⟨p, X - p.scalarToeplitzSeqOp, ?_, by abel⟩
    rw [mem_finiteMatrixOps_iff']
    refine ⟨n, fun i j hij ↦ ?_⟩
    have hnot : ¬ (i ≤ n ∧ j ≤ n) := by omega
    rw [sub_apply, inner_sub_right, hmat i j]
    simp only [hnot, ↓reduceDIte, inner_l2NatBasis_scalarToeplitzSeqOp, hp_coeff, sub_self]

/-! ### 2. Operator-Valued Block-Matrix Algebra $\mathcal{X}_{\mathcal{H}}$ (Remark 3) -/

section OperatorToeplitzStarAlg
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma adjoint_singleCLM_eq_evalCLM (i : ℕ) :
    (lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ H) 2 i)† =
      lp.evalCLM ℂ (fun _ : ℕ ↦ H) 2 i := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro η v
  change ⟪η i, v⟫_ℂ = ⟪η, lp.single 2 i v⟫_ℂ
  rw [lp.inner_single_right]

/-- The `(i, j)` operator block entry `H →L[ℂ] H` of a bounded operator `X` on
`lp (fun _ : ℕ ↦ H) 2`. -/
def lpOpEntry (X : lp (fun _ : ℕ ↦ H) 2 →L[ℂ] lp (fun _ : ℕ ↦ H) 2) (i j : ℕ) : H →L[ℂ] H :=
  (lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ H) 2 i)† ∘L X ∘L
    lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ H) 2 j

/-- Definitional formula for `lpOpEntry`. -/
theorem lpOpEntry_def (X : lp (fun _ : ℕ ↦ H) 2 →L[ℂ] lp (fun _ : ℕ ↦ H) 2) (i j : ℕ) :
    lpOpEntry X i j =
      (lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ H) 2 i)† ∘L X ∘L
        lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ H) 2 j := (rfl)

@[simp, grind =] theorem lpOpEntry_apply
    (X : lp (fun _ : ℕ ↦ H) 2 →L[ℂ] lp (fun _ : ℕ ↦ H) 2) (i j : ℕ) (w : H) :
    lpOpEntry X i j w = X (lp.single 2 j w) i := by
  rw [lpOpEntry_def, adjoint_singleCLM_eq_evalCLM]; rfl

/-- Inner-product characterization of the `(i, j)` block entry `lpOpEntry X i j`. -/
@[grind =] theorem inner_lpOpEntry
    (X : lp (fun _ : ℕ ↦ H) 2 →L[ℂ] lp (fun _ : ℕ ↦ H) 2) (i j : ℕ) (v w : H) :
    ⟪v, lpOpEntry X i j w⟫_ℂ = ⟪lp.single 2 i v, X (lp.single 2 j w)⟫_ℂ := by
  rw [lpOpEntry_apply, lp.inner_single_left]

/-- Two bounded operators on `lp (fun _ : ℕ ↦ H) 2` are equal if and only if all of their
`(i, j)` block entries coincide. -/
theorem lpOpEntry_ext_iff {X Y : lp (fun _ : ℕ ↦ H) 2 →L[ℂ] lp (fun _ : ℕ ↦ H) 2} :
    X = Y ↔ ∀ i j : ℕ, lpOpEntry X i j = lpOpEntry Y i j := by
  refine ⟨fun h _ _ ↦ h ▸ rfl, fun h ↦ ContinuousLinearMap.ext fun ξ ↦ ?_⟩
  have hhasSum := lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ξ
  refine (hhasSum.mapL X).unique ((hhasSum.mapL Y).congr_fun fun j ↦ ?_)
  ext i
  simpa only [lpOpEntry_apply] using DFunLike.congr_fun (h i j) (ξ j)

@[simp] theorem lpOpEntry_zero (i j : ℕ) :
    lpOpEntry (0 : lp (fun _ : ℕ ↦ H) 2 →L[ℂ] lp (fun _ : ℕ ↦ H) 2) i j = 0 := by ext; simp

@[simp] theorem lpOpEntry_add
    (X Y : lp (fun _ : ℕ ↦ H) 2 →L[ℂ] lp (fun _ : ℕ ↦ H) 2) (i j : ℕ) :
    lpOpEntry (X + Y) i j = lpOpEntry X i j + lpOpEntry Y i j := by ext; simp

@[simp] theorem lpOpEntry_sub
    (X Y : lp (fun _ : ℕ ↦ H) 2 →L[ℂ] lp (fun _ : ℕ ↦ H) 2) (i j : ℕ) :
    lpOpEntry (X - Y) i j = lpOpEntry X i j - lpOpEntry Y i j := by ext; simp

@[simp] theorem lpOpEntry_smul (c : ℂ)
    (X : lp (fun _ : ℕ ↦ H) 2 →L[ℂ] lp (fun _ : ℕ ↦ H) 2) (i j : ℕ) :
    lpOpEntry (c • X) i j = c • lpOpEntry X i j := by ext; simp

@[simp] theorem lpOpEntry_adjoint
    (X : lp (fun _ : ℕ ↦ H) 2 →L[ℂ] lp (fun _ : ℕ ↦ H) 2) (i j : ℕ) :
    lpOpEntry (X†) i j = (lpOpEntry X j i)† := by
  rw [lpOpEntry_def, lpOpEntry_def, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_assoc]

@[simp] theorem lpOpEntry_toeplitzSeqOp (p : (H →L[ℂ] H)[T;T⁻¹]) (i j : ℕ) :
    lpOpEntry p.toeplitzSeqOp i j = p.coeff ((i : ℤ) - (j : ℤ)) := by
  refine ContinuousLinearMap.ext fun w ↦ ext_inner_left ℂ fun v ↦ ?_
  rw [inner_lpOpEntry, LaurentPolynomial.inner_single_toeplitzSeqOp_single]

/-- A bounded operator `Y` on `lp (fun _ : ℕ ↦ H) 2` is **block lower-triangular** if
`lpOpEntry Y i j = 0` whenever `i < j`. -/
def IsLowerBlockTriangularSeqOp
    (Y : lp (fun _ : ℕ ↦ H) 2 →L[ℂ] lp (fun _ : ℕ ↦ H) 2) : Prop :=
  ∀ i j : ℕ, i < j → lpOpEntry Y i j = 0

/-- Definitional formula for `IsLowerBlockTriangularSeqOp`. -/
theorem isLowerBlockTriangularSeqOp_def
    (Y : lp (fun _ : ℕ ↦ H) 2 →L[ℂ] lp (fun _ : ℕ ↦ H) 2) :
    IsLowerBlockTriangularSeqOp Y = (∀ i j : ℕ, i < j → lpOpEntry Y i j = 0) := (rfl)

@[grind =] theorem isLowerBlockTriangularSeqOp_iff
    (Y : lp (fun _ : ℕ ↦ H) 2 →L[ℂ] lp (fun _ : ℕ ↦ H) 2) :
    IsLowerBlockTriangularSeqOp Y ↔ ∀ i j : ℕ, i < j → lpOpEntry Y i j = 0 := (Iff.rfl)

@[simp] theorem isLowerBlockTriangularSeqOp_zero :
    IsLowerBlockTriangularSeqOp (0 : lp (fun _ : ℕ ↦ H) 2 →L[ℂ] lp (fun _ : ℕ ↦ H) 2) := by
  intro _ _ _; exact lpOpEntry_zero _ _

/-- On scalar sequence space `H = ℂ`, `IsLowerBlockTriangularSeqOp` agrees with
`IsLowerTriangularSeqOp`. -/
theorem isLowerBlockTriangularSeqOp_iff_isLowerTriangularSeqOp
    (Y : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :
    IsLowerBlockTriangularSeqOp Y ↔ IsLowerTriangularSeqOp Y := by
  rw [isLowerBlockTriangularSeqOp_iff, isLowerTriangularSeqOp_iff]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_
  refine ⟨fun h ↦ ?_, fun h ↦ ContinuousLinearMap.ext fun z ↦ ?_⟩
  · rw [l2NatBasis_def, l2NatBasis_def, ← inner_lpOpEntry, h, zero_apply, inner_zero_right]
  · have h1 : lpOpEntry Y i j 1 = 0 := by
      have hi := h
      rwa [l2NatBasis_def, l2NatBasis_def, ← inner_lpOpEntry, RCLike.inner_apply,
        starRingEnd_apply, star_one, mul_one] at hi
    have hz : lpOpEntry Y i j z = z • lpOpEntry Y i j 1 := by
      simpa using map_smul (lpOpEntry Y i j) z (1 : ℂ)
    rw [hz, h1, smul_zero, zero_apply]

variable (H) in
/-- The operator-valued Toeplitz-plus-corner set $\mathcal{X}_{\mathcal{H}}$ of Section 3,
Remark 3: bounded operators `X` on `lp (fun _ : ℕ ↦ H) 2` whose `(i, j)` block entries consist of
an `(n + 1) × (n + 1)` upper-left operator corner `xCorner` and constant Toeplitz diagonals
`xDiag (i - j)` supported on `|k| ≤ n` outside the corner. -/
def operatorToeplitzStarAlg : Set (lp (fun _ : ℕ ↦ H) 2 →L[ℂ] lp (fun _ : ℕ ↦ H) 2) :=
  {X | ∃ (n : ℕ) (xCorner : Fin (n + 1) → Fin (n + 1) → (H →L[ℂ] H))
      (xDiag : ℤ → (H →L[ℂ] H)),
      (∀ k : ℤ, (n : ℤ) < |k| → xDiag k = 0) ∧
        ∀ i j : ℕ,
          lpOpEntry X i j =
            if h : i ≤ n ∧ j ≤ n then
              xCorner ⟨i, Nat.lt_succ_of_le h.1⟩ ⟨j, Nat.lt_succ_of_le h.2⟩
            else
              xDiag ((i : ℤ) - (j : ℤ))}

/-- Definitional formula for `operatorToeplitzStarAlg`. -/
theorem operatorToeplitzStarAlg_def :
    operatorToeplitzStarAlg H =
      {X | ∃ (n : ℕ) (xCorner : Fin (n + 1) → Fin (n + 1) → (H →L[ℂ] H))
          (xDiag : ℤ → (H →L[ℂ] H)),
          (∀ k : ℤ, (n : ℤ) < |k| → xDiag k = 0) ∧
            ∀ i j : ℕ,
              lpOpEntry X i j =
                if h : i ≤ n ∧ j ≤ n then
                  xCorner ⟨i, Nat.lt_succ_of_le h.1⟩ ⟨j, Nat.lt_succ_of_le h.2⟩
                else
                  xDiag ((i : ℤ) - (j : ℤ))} := (rfl)

@[grind =] theorem mem_operatorToeplitzStarAlg_iff
    (X : lp (fun _ : ℕ ↦ H) 2 →L[ℂ] lp (fun _ : ℕ ↦ H) 2) :
    X ∈ operatorToeplitzStarAlg H ↔
      ∃ (n : ℕ) (xCorner : Fin (n + 1) → Fin (n + 1) → (H →L[ℂ] H))
        (xDiag : ℤ → (H →L[ℂ] H)),
        (∀ k : ℤ, (n : ℤ) < |k| → xDiag k = 0) ∧
          ∀ i j : ℕ,
            lpOpEntry X i j =
              if h : i ≤ n ∧ j ≤ n then
                xCorner ⟨i, Nat.lt_succ_of_le h.1⟩ ⟨j, Nat.lt_succ_of_le h.2⟩
              else
                xDiag ((i : ℤ) - (j : ℤ)) := (Iff.rfl)

/-- Operator-valued Toeplitz-plus-finite-corner characterization of `operatorToeplitzStarAlg H`. -/
theorem mem_operatorToeplitzStarAlg_iff_exists_toeplitzSeqOp_add_finite
    (X : lp (fun _ : ℕ ↦ H) 2 →L[ℂ] lp (fun _ : ℕ ↦ H) 2) :
    X ∈ operatorToeplitzStarAlg H ↔
      ∃ (n : ℕ) (p : (H →L[ℂ] H)[T;T⁻¹])
        (F : lp (fun _ : ℕ ↦ H) 2 →L[ℂ] lp (fun _ : ℕ ↦ H) 2),
        (∀ k : ℤ, (n : ℤ) < |k| → p.coeff k = 0) ∧
          (∀ i j : ℕ, (n < i ∨ n < j) → lpOpEntry F i j = 0) ∧
            X = p.toeplitzSeqOp + F := by
  rw [mem_operatorToeplitzStarAlg_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨n, xCorner, xDiag, hsupp, hmat⟩
    let p : (H →L[ℂ] H)[T;T⁻¹] :=
      ∑ k ∈ Finset.Icc (-(n : ℤ)) n, LaurentPolynomial.C (xDiag k) * LaurentPolynomial.T k
    have hp_coeff : ∀ m : ℤ, p.coeff m = xDiag m := coeff_sum_Icc_C_mul_T hsupp
    refine ⟨n, p, X - p.toeplitzSeqOp, fun k hk ↦ by rw [hp_coeff, hsupp k hk],
      fun i j hij ↦ ?_, by abel⟩
    have hnot : ¬ (i ≤ n ∧ j ≤ n) := by omega
    rw [lpOpEntry_sub, hmat i j]
    simp only [hnot, ↓reduceDIte, lpOpEntry_toeplitzSeqOp, hp_coeff, sub_self]
  · rintro ⟨n, p, F, hp, hF, rfl⟩
    refine ⟨n, fun i j ↦ lpOpEntry (p.toeplitzSeqOp + F) i.1 j.1, fun k ↦ p.coeff k, hp,
      fun i j ↦ ?_⟩
    split_ifs with h
    · rfl
    · have hij : n < i ∨ n < j := by omega
      rw [lpOpEntry_add, hF i j hij, add_zero, lpOpEntry_toeplitzSeqOp]

/-- Every operator-valued Laurent Toeplitz operator belongs to `operatorToeplitzStarAlg H`. -/
theorem toeplitzSeqOp_mem_operatorToeplitzStarAlg (p : (H →L[ℂ] H)[T;T⁻¹]) :
    p.toeplitzSeqOp ∈ operatorToeplitzStarAlg H := by
  rw [mem_operatorToeplitzStarAlg_iff_exists_toeplitzSeqOp_add_finite]
  let K : ℕ := p.coeff.support.sup Int.natAbs
  refine ⟨K, p, 0, fun k hk ↦ ?_, fun _ _ _ ↦ lpOpEntry_zero _ _, (add_zero _).symm⟩
  apply Finsupp.notMem_support_iff.mp
  intro hmem
  have hle : |k| ≤ (K : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast Finset.le_sup hmem
  exact not_lt_of_ge hle hk

/-- In the scalar case `H = ℂ`, `operatorToeplitzStarAlg ℂ` coincides with
`toeplitzShiftStarAlg`. -/
theorem mem_operatorToeplitzStarAlg_complex_iff
    (X : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :
    X ∈ operatorToeplitzStarAlg ℂ ↔ X ∈ toeplitzShiftStarAlg := by
  rw [mem_operatorToeplitzStarAlg_iff, mem_toeplitzShiftStarAlg_iff_matrixRep]
  refine ⟨?_, ?_⟩
  · rintro ⟨n, xCorner, xDiag, hsupp, hmat⟩
    refine ⟨n, fun i j ↦ xCorner i j 1, fun k ↦ xDiag k 1, fun k hk ↦ by simp [hsupp k hk],
      fun i j ↦ ?_⟩
    have hij := DFunLike.congr_fun (hmat i j) 1
    rw [l2NatBasis_def, l2NatBasis_def, ← inner_lpOpEntry, RCLike.inner_apply, starRingEnd_apply,
      star_one, mul_one, hij]
    split_ifs <;> rfl
  · rintro ⟨n, xCorner, xDiag, hsupp, hmat⟩
    refine ⟨n, fun i j ↦ xCorner i j • 1, fun k ↦ xDiag k • 1,
      fun k hk ↦ by simp [hsupp k hk], fun i j ↦ ContinuousLinearMap.ext fun z ↦ ?_⟩
    have hij := hmat i j
    rw [l2NatBasis_def, l2NatBasis_def, ← inner_lpOpEntry, RCLike.inner_apply, starRingEnd_apply,
      star_one, mul_one] at hij
    have hz : lpOpEntry X i j z = z • lpOpEntry X i j 1 := by
      simpa using (map_smul (lpOpEntry X i j) z (1 : ℂ))
    rw [hz, hij]
    split_ifs <;> simp [mul_comm]

end OperatorToeplitzStarAlg

/-! ### 3. Finite/Tail Hilbert Direct-Sum Splitting (Eq. (6)) -/

section LpSplit

private lemma memℓp_tail {H : Type u} [NormedAddCommGroup H] (n : ℕ)
    (ξ : lp (fun _ : ℕ ↦ H) 2) : Memℓp (fun m : ℕ ↦ ξ (n + 1 + m)) 2 := by
  simpa only [Set.indicator_univ, Function.comp_def] using
    (lp.memℓp ξ).indicator_comp (s := Set.univ) (add_right_injective (n + 1)).injOn

private lemma memℓp_join {H : Type u} [NormedAddCommGroup H] (n : ℕ)
    (z : WithLp 2 (PiLp 2 (fun _ : Fin (n + 1) ↦ H) × lp (fun _ : ℕ ↦ H) 2)) :
    Memℓp (fun k : ℕ ↦ if h : k < n + 1 then z.fst ⟨k, h⟩ else z.snd (k - (n + 1))) 2 := by
  have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff hpos, ← summable_nat_add_iff (n + 1)]
  have heq : (fun m : ℕ ↦
      ‖(if h : m + (n + 1) < n + 1 then z.fst ⟨m + (n + 1), h⟩ else
        z.snd (m + (n + 1) - (n + 1)))‖ ^ (2 : ℝ≥0∞).toReal) =
      fun m : ℕ ↦ ‖z.snd m‖ ^ (2 : ℝ≥0∞).toReal := by
    ext m
    have hnot : ¬ (m + (n + 1) < n + 1) := by omega
    simp [hnot]
  rw [heq]
  exact (memℓp_gen_iff hpos).mp (lp.memℓp z.snd)

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma norm_lpSplit_toFun (n : ℕ) (ξ : lp (fun _ : ℕ ↦ H) 2) :
    ‖WithLp.toLp 2 (WithLp.toLp 2 (fun i : Fin (n + 1) ↦ ξ i.1),
      (⟨fun m : ℕ ↦ ξ (n + 1 + m), memℓp_tail n ξ⟩ : lp (fun _ : ℕ ↦ H) 2))‖ = ‖ξ‖ := by
  let head : PiLp 2 (fun _ : Fin (n + 1) ↦ H) := WithLp.toLp 2 (fun i : Fin (n + 1) ↦ ξ i.1)
  let tail : lp (fun _ : ℕ ↦ H) 2 := ⟨fun m : ℕ ↦ ξ (n + 1 + m), memℓp_tail n ξ⟩
  change ‖WithLp.toLp 2 (head, tail)‖ = ‖ξ‖
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℂ),
    norm_sq_eq_re_inner (𝕜 := ℂ), WithLp.prod_inner_apply, map_add, PiLp.inner_apply, map_sum]
  have hξ : HasSum (fun k : ℕ ↦ RCLike.re ⟪ξ k, ξ k⟫_ℂ) (RCLike.re ⟪ξ, ξ⟫_ℂ) :=
    (RCLike.reCLM (K := ℂ)).hasSum (lp.hasSum_inner (𝕜 := ℂ) ξ ξ)
  have ht : HasSum (fun m : ℕ ↦ RCLike.re ⟪tail m, tail m⟫_ℂ) (RCLike.re ⟪tail, tail⟫_ℂ) :=
    (RCLike.reCLM (K := ℂ)).hasSum (lp.hasSum_inner (𝕜 := ℂ) tail tail)
  have htail : HasSum (fun m : ℕ ↦ RCLike.re ⟪ξ (m + (n + 1)), ξ (m + (n + 1))⟫_ℂ)
      (RCLike.re ⟪tail, tail⟫_ℂ) :=
    ht.congr_fun fun m ↦ congrArg (fun k ↦ RCLike.re ⟪ξ k, ξ k⟫_ℂ) (Nat.add_comm m (n + 1))
  have hsplit := (hasSum_nat_add_iff
    (f := fun k : ℕ ↦ RCLike.re ⟪ξ k, ξ k⟫_ℂ) (n + 1)).mp htail
  change (∑ i : Fin (n + 1), RCLike.re ⟪ξ i.1, ξ i.1⟫_ℂ) + RCLike.re ⟪tail, tail⟫_ℂ =
    RCLike.re ⟪ξ, ξ⟫_ℂ
  rw [hξ.unique hsplit, Fin.sum_univ_eq_sum_range (fun k ↦ RCLike.re ⟪ξ k, ξ k⟫_ℂ) (n + 1),
    add_comm]

variable (H) in
/-- Canonical unitary splitting of `lp (fun _ : ℕ ↦ H) 2` into its first `n + 1` coordinates
`PiLp 2 (fun _ : Fin (n + 1) ↦ H)` and the shifted tail `lp (fun _ : ℕ ↦ H) 2` starting at
`n + 1` (Eq. (6)). -/
def lpSplitEquiv (n : ℕ) :
    lp (fun _ : ℕ ↦ H) 2 ≃ₗᵢ[ℂ]
      WithLp 2 (PiLp 2 (fun _ : Fin (n + 1) ↦ H) × lp (fun _ : ℕ ↦ H) 2) where
  toFun ξ := WithLp.toLp 2
    (WithLp.toLp 2 (fun i : Fin (n + 1) ↦ ξ i.1), ⟨fun m : ℕ ↦ ξ (n + 1 + m), memℓp_tail n ξ⟩)
  invFun z := ⟨fun k : ℕ ↦ if h : k < n + 1 then z.fst ⟨k, h⟩ else z.snd (k - (n + 1)),
    memℓp_join n z⟩
  map_add' _ _ := WithLp.ofLp_injective 2 <| Prod.ext (by ext; rfl) (by ext; rfl)
  map_smul' _ _ := WithLp.ofLp_injective 2 <| Prod.ext (by ext; rfl) (by ext; rfl)
  left_inv ξ := by
    ext k; dsimp only
    split_ifs with hk
    · rfl
    · exact congrArg (⇑ξ) (Nat.add_sub_of_le (not_lt.mp hk))
  right_inv z := by
    refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
    · ext i
      change (if h : i.1 < n + 1 then z.fst ⟨i.1, h⟩ else z.snd (i.1 - (n + 1))) = z.fst i
      simp only [i.2, ↓reduceDIte]
    · ext m
      have hnot : ¬ (n + 1 + m < n + 1) := by omega
      change (if h : n + 1 + m < n + 1 then z.fst ⟨n + 1 + m, h⟩ else
        z.snd (n + 1 + m - (n + 1))) = z.snd m
      simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
  norm_map' := norm_lpSplit_toFun n

@[simp, grind =] theorem lpSplitEquiv_fst_apply (n : ℕ)
    (ξ : lp (fun _ : ℕ ↦ H) 2) (i : Fin (n + 1)) :
    (lpSplitEquiv H n ξ).fst i = ξ i.1 := (rfl)

@[simp, grind =] theorem lpSplitEquiv_snd_apply (n : ℕ)
    (ξ : lp (fun _ : ℕ ↦ H) 2) (m : ℕ) :
    (lpSplitEquiv H n ξ).snd m = ξ (n + 1 + m) := (rfl)

@[simp] theorem lpSplitEquiv_symm_apply_lt (n : ℕ)
    (z : WithLp 2 (PiLp 2 (fun _ : Fin (n + 1) ↦ H) × lp (fun _ : ℕ ↦ H) 2))
    {k : ℕ} (hk : k < n + 1) :
    (lpSplitEquiv H n).symm z k = z.fst ⟨k, hk⟩ := by
  change (if h : k < n + 1 then z.fst ⟨k, h⟩ else z.snd (k - (n + 1))) = _
  simp only [hk, ↓reduceDIte]

@[simp] theorem lpSplitEquiv_symm_apply_add (n : ℕ)
    (z : WithLp 2 (PiLp 2 (fun _ : Fin (n + 1) ↦ H) × lp (fun _ : ℕ ↦ H) 2)) (m : ℕ) :
    (lpSplitEquiv H n).symm z (n + 1 + m) = z.snd m := by
  change (if h : n + 1 + m < n + 1 then z.fst ⟨n + 1 + m, h⟩ else z.snd (n + 1 + m - (n + 1))) = _
  have hnot : ¬ (n + 1 + m < n + 1) := by omega
  simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]

/-- For a head index `k < n + 1`, `lpSplitEquiv H n` maps `lp.single 2 k v` to the first-summand
basis vector `WithLp.toLp 2 (PiLp.single 2 ⟨k, hk⟩ v, 0)`. -/
theorem lpSplitEquiv_single_lt (n : ℕ) {k : ℕ} (hk : k < n + 1) (v : H) :
    lpSplitEquiv H n (lp.single 2 k v) =
      WithLp.toLp 2 (PiLp.single 2 ⟨k, hk⟩ v, 0) := by
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
  · ext ⟨i, hi⟩
    change (lpSplitEquiv H n (lp.single 2 k v)).fst ⟨i, hi⟩ =
      (PiLp.single (β := fun _ : Fin (n + 1) ↦ H) 2 ⟨k, hk⟩ v) ⟨i, hi⟩
    simp only [lpSplitEquiv_fst_apply, lp.coeFn_single, PiLp.single_apply,
      Pi.single_apply, Fin.mk.injEq]
  · ext m
    change (lpSplitEquiv H n (lp.single 2 k v)).snd m = 0
    rw [lpSplitEquiv_snd_apply, lp.coeFn_single]
    have hne : n + 1 + m ≠ k := by omega
    exact Pi.single_eq_of_ne (M := fun _ : ℕ ↦ H) hne v

/-- For a tail index `n + 1 + m`, `lpSplitEquiv H n` maps `lp.single 2 (n + 1 + m) v` to the
second-summand basis vector `WithLp.toLp 2 (0, lp.single 2 m v)`. -/
theorem lpSplitEquiv_single_add (n m : ℕ) (v : H) :
    lpSplitEquiv H n (lp.single 2 (n + 1 + m) v) =
      WithLp.toLp 2 (0, lp.single 2 m v) := by
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
  · ext ⟨i, hi⟩
    change (lpSplitEquiv H n (lp.single 2 (n + 1 + m) v)).fst ⟨i, hi⟩ = 0
    rw [lpSplitEquiv_fst_apply, lp.coeFn_single]
    have hne : i ≠ n + 1 + m := by omega
    exact Pi.single_eq_of_ne (M := fun _ : ℕ ↦ H) hne v
  · ext r
    change (lpSplitEquiv H n (lp.single 2 (n + 1 + m) v)).snd r =
      (lp.single (E := fun _ : ℕ ↦ H) 2 m v) r
    simp only [lpSplitEquiv_snd_apply, lp.coeFn_single, Pi.single_apply,
      Nat.add_left_cancel_iff]

variable (H) in
/-- Conjugate a bounded operator on `lp (fun _ : ℕ ↦ H) 2` into a `2 × 2` operator on
`WithLp 2 (PiLp 2 (fun _ : Fin (n + 1) ↦ H) × lp (fun _ : ℕ ↦ H) 2)` via `lpSplitEquiv H n`. -/
def lpSplitConj (n : ℕ)
    (X : lp (fun _ : ℕ ↦ H) 2 →L[ℂ] lp (fun _ : ℕ ↦ H) 2) :
    WithLp 2 (PiLp 2 (fun _ : Fin (n + 1) ↦ H) × lp (fun _ : ℕ ↦ H) 2) →L[ℂ]
      WithLp 2 (PiLp 2 (fun _ : Fin (n + 1) ↦ H) × lp (fun _ : ℕ ↦ H) 2) :=
  (lpSplitEquiv H n).toLinearIsometry.toContinuousLinearMap ∘L X ∘L
    (lpSplitEquiv H n).symm.toLinearIsometry.toContinuousLinearMap

variable (H) in
/-- Inverse conjugation transporting a `2 × 2` operator on the split space back to
`lp (fun _ : ℕ ↦ H) 2` via `lpSplitEquiv H n`. -/
def lpSplitUnconj (n : ℕ)
    (M : WithLp 2 (PiLp 2 (fun _ : Fin (n + 1) ↦ H) × lp (fun _ : ℕ ↦ H) 2) →L[ℂ]
      WithLp 2 (PiLp 2 (fun _ : Fin (n + 1) ↦ H) × lp (fun _ : ℕ ↦ H) 2)) :
    lp (fun _ : ℕ ↦ H) 2 →L[ℂ] lp (fun _ : ℕ ↦ H) 2 :=
  (lpSplitEquiv H n).symm.toLinearIsometry.toContinuousLinearMap ∘L M ∘L
    (lpSplitEquiv H n).toLinearIsometry.toContinuousLinearMap

/-- Definitional formula for `lpSplitConj`. -/
theorem lpSplitConj_def (n : ℕ) (X : lp (fun _ : ℕ ↦ H) 2 →L[ℂ] lp (fun _ : ℕ ↦ H) 2) :
    lpSplitConj H n X =
      (lpSplitEquiv H n).toLinearIsometry.toContinuousLinearMap ∘L X ∘L
        (lpSplitEquiv H n).symm.toLinearIsometry.toContinuousLinearMap := (rfl)

/-- Definitional formula for `lpSplitUnconj`. -/
theorem lpSplitUnconj_def (n : ℕ)
    (M : WithLp 2 (PiLp 2 (fun _ : Fin (n + 1) ↦ H) × lp (fun _ : ℕ ↦ H) 2) →L[ℂ]
      WithLp 2 (PiLp 2 (fun _ : Fin (n + 1) ↦ H) × lp (fun _ : ℕ ↦ H) 2)) :
    lpSplitUnconj H n M =
      (lpSplitEquiv H n).symm.toLinearIsometry.toContinuousLinearMap ∘L M ∘L
        (lpSplitEquiv H n).toLinearIsometry.toContinuousLinearMap := (rfl)

@[simp] theorem lpSplitUnconj_lpSplitConj (n : ℕ)
    (X : lp (fun _ : ℕ ↦ H) 2 →L[ℂ] lp (fun _ : ℕ ↦ H) 2) :
    lpSplitUnconj H n (lpSplitConj H n X) = X := by
  ext ξ k
  change (lpSplitEquiv H n).symm (lpSplitEquiv H n
    (X ((lpSplitEquiv H n).symm (lpSplitEquiv H n ξ)))) k = X ξ k
  simp

@[simp] theorem lpSplitConj_lpSplitUnconj (n : ℕ)
    (M : WithLp 2 (PiLp 2 (fun _ : Fin (n + 1) ↦ H) × lp (fun _ : ℕ ↦ H) 2) →L[ℂ]
      WithLp 2 (PiLp 2 (fun _ : Fin (n + 1) ↦ H) × lp (fun _ : ℕ ↦ H) 2)) :
    lpSplitConj H n (lpSplitUnconj H n M) = M := by
  ext z
  change lpSplitEquiv H n ((lpSplitEquiv H n).symm
    (M (lpSplitEquiv H n ((lpSplitEquiv H n).symm z)))) = M z
  simp

/-- `lpSplitConj H n` distributes over operator addition. -/
theorem lpSplitConj_add (n : ℕ)
    (X Y : lp (fun _ : ℕ ↦ H) 2 →L[ℂ] lp (fun _ : ℕ ↦ H) 2) :
    lpSplitConj H n (X + Y) = lpSplitConj H n X + lpSplitConj H n Y := by
  simp [lpSplitConj_def, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp]

/-- `lpSplitUnconj H n` distributes over operator addition. -/
theorem lpSplitUnconj_add (n : ℕ)
    (M₁ M₂ : WithLp 2 (PiLp 2 (fun _ : Fin (n + 1) ↦ H) × lp (fun _ : ℕ ↦ H) 2) →L[ℂ]
      WithLp 2 (PiLp 2 (fun _ : Fin (n + 1) ↦ H) × lp (fun _ : ℕ ↦ H) 2)) :
    lpSplitUnconj H n (M₁ + M₂) = lpSplitUnconj H n M₁ + lpSplitUnconj H n M₂ := by
  simp [lpSplitUnconj_def, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp]

/-- `lpSplitConj H n` commutes with operator composition `∘L`. -/
theorem lpSplitConj_comp (n : ℕ)
    (X Y : lp (fun _ : ℕ ↦ H) 2 →L[ℂ] lp (fun _ : ℕ ↦ H) 2) :
    lpSplitConj H n (X ∘L Y) = lpSplitConj H n X ∘L lpSplitConj H n Y := by
  ext z
  change lpSplitEquiv H n (X (Y ((lpSplitEquiv H n).symm z))) =
    lpSplitEquiv H n (X ((lpSplitEquiv H n).symm
      (lpSplitEquiv H n (Y ((lpSplitEquiv H n).symm z)))))
  simp

/-- `lpSplitUnconj H n` commutes with operator composition `∘L`. -/
theorem lpSplitUnconj_comp (n : ℕ)
    (M₁ M₂ : WithLp 2 (PiLp 2 (fun _ : Fin (n + 1) ↦ H) × lp (fun _ : ℕ ↦ H) 2) →L[ℂ]
      WithLp 2 (PiLp 2 (fun _ : Fin (n + 1) ↦ H) × lp (fun _ : ℕ ↦ H) 2)) :
    lpSplitUnconj H n (M₁ ∘L M₂) = lpSplitUnconj H n M₁ ∘L lpSplitUnconj H n M₂ := by
  ext ξ k
  change (lpSplitEquiv H n).symm (M₁ (M₂ (lpSplitEquiv H n ξ))) k =
    (lpSplitEquiv H n).symm (M₁ (lpSplitEquiv H n
      ((lpSplitEquiv H n).symm (M₂ (lpSplitEquiv H n ξ))))) k
  simp

section CompleteSpace
variable [CompleteSpace H]

@[simp] theorem adjoint_lpSplitConj (n : ℕ)
    (X : lp (fun _ : ℕ ↦ H) 2 →L[ℂ] lp (fun _ : ℕ ↦ H) 2) :
    (lpSplitConj H n X)† = lpSplitConj H n (X†) := by
  rw [lpSplitConj_def, lpSplitConj_def, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp]
  have h1 : ((lpSplitEquiv H n).toLinearIsometry.toContinuousLinearMap)† =
      (lpSplitEquiv H n).symm.toLinearIsometry.toContinuousLinearMap :=
    (lpSplitEquiv H n).adjoint_eq_symm
  have h2 : ((lpSplitEquiv H n).symm.toLinearIsometry.toContinuousLinearMap)† =
      (lpSplitEquiv H n).toLinearIsometry.toContinuousLinearMap :=
    (lpSplitEquiv H n).symm.adjoint_eq_symm
  rw [h1, h2, ContinuousLinearMap.comp_assoc]

@[simp] theorem adjoint_lpSplitUnconj (n : ℕ)
    (M : WithLp 2 (PiLp 2 (fun _ : Fin (n + 1) ↦ H) × lp (fun _ : ℕ ↦ H) 2) →L[ℂ]
      WithLp 2 (PiLp 2 (fun _ : Fin (n + 1) ↦ H) × lp (fun _ : ℕ ↦ H) 2)) :
    (lpSplitUnconj H n M)† = lpSplitUnconj H n (M†) := by
  apply (fun h ↦ by simpa using congrArg (lpSplitUnconj H n) h :
    lpSplitConj H n ((lpSplitUnconj H n M)†) = lpSplitConj H n (lpSplitUnconj H n (M†)) → _)
  rw [← adjoint_lpSplitConj, lpSplitConj_lpSplitUnconj, lpSplitConj_lpSplitUnconj]

/-- `lpSplitConj H n` preserves and reflects operator nonnegativity in the Loewner order. -/
theorem nonneg_lpSplitConj_iff (n : ℕ)
    (X : lp (fun _ : ℕ ↦ H) 2 →L[ℂ] lp (fun _ : ℕ ↦ H) 2) :
    0 ≤ lpSplitConj H n X ↔ 0 ≤ X := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← lpSplitUnconj_lpSplitConj n X, lpSplitUnconj_def]
    rw [ContinuousLinearMap.nonneg_iff_isPositive] at h ⊢
    have hadj : (lpSplitEquiv H n).symm.toLinearIsometry.toContinuousLinearMap =
        ((lpSplitEquiv H n).toLinearIsometry.toContinuousLinearMap)† :=
      (lpSplitEquiv H n).adjoint_eq_symm.symm
    rw [hadj]
    exact h.adjoint_conj _
  · rw [lpSplitConj_def]
    rw [ContinuousLinearMap.nonneg_iff_isPositive] at h ⊢
    have hadj : (lpSplitEquiv H n).toLinearIsometry.toContinuousLinearMap =
        ((lpSplitEquiv H n).symm.toLinearIsometry.toContinuousLinearMap)† :=
      (lpSplitEquiv H n).symm.adjoint_eq_symm.symm
    rw [hadj]
    exact h.adjoint_conj _

private lemma lpOpEntry_lpSplitUnconj_blockOp (n : ℕ)
    (A : PiLp 2 (fun _ : Fin (n + 1) ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin (n + 1) ↦ H))
    (B : lp (fun _ : ℕ ↦ H) 2 →L[ℂ] PiLp 2 (fun _ : Fin (n + 1) ↦ H))
    (C : PiLp 2 (fun _ : Fin (n + 1) ↦ H) →L[ℂ] lp (fun _ : ℕ ↦ H) 2)
    (D : lp (fun _ : ℕ ↦ H) 2 →L[ℂ] lp (fun _ : ℕ ↦ H) 2)
    (i j : ℕ) (w : H) :
    lpOpEntry (lpSplitUnconj H n (ContinuousLinearMap.blockOp A B C D)) i j w =
      if hi : i < n + 1 then
        if hj : j < n + 1 then
          A.piBlockEntry ⟨i, hi⟩ ⟨j, hj⟩ w
        else
          B (lp.single 2 (j - (n + 1)) w) ⟨i, hi⟩
      else
        if hj : j < n + 1 then
          C (PiLp.single 2 ⟨j, hj⟩ w) (i - (n + 1))
        else
          lpOpEntry D (i - (n + 1)) (j - (n + 1)) w := by
  rw [lpOpEntry_apply, lpSplitUnconj_def]
  change (lpSplitEquiv H n).symm (ContinuousLinearMap.blockOp A B C D
    (lpSplitEquiv H n (lp.single 2 j w))) i = _
  by_cases hj : j < n + 1
  · rw [lpSplitEquiv_single_lt n hj]
    by_cases hi : i < n + 1
    · simp only [hi, hj, ↓reduceDIte]
      rw [lpSplitEquiv_symm_apply_lt n _ hi]; simp
    · have hi_eq : i = n + 1 + (i - (n + 1)) := (Nat.add_sub_of_le (not_lt.mp hi)).symm
      simp only [hi, hj, ↓reduceDIte]
      conv_lhs => rw [hi_eq]
      rw [lpSplitEquiv_symm_apply_add]; simp
  · have hj_eq : j = n + 1 + (j - (n + 1)) := (Nat.add_sub_of_le (not_lt.mp hj)).symm
    conv_lhs => rw [hj_eq]
    rw [lpSplitEquiv_single_add]
    by_cases hi : i < n + 1
    · simp only [hi, hj, ↓reduceDIte]
      rw [lpSplitEquiv_symm_apply_lt n _ hi]; simp
    · have hi_eq : i = n + 1 + (i - (n + 1)) := (Nat.add_sub_of_le (not_lt.mp hi)).symm
      simp only [hi, hj, ↓reduceDIte]
      conv_lhs => rw [hi_eq]
      rw [lpSplitEquiv_symm_apply_add]; simp

/-- **Block decomposition of finite-corner operators**: any bounded operator `F` on
`lp (fun _ : ℕ ↦ H) 2` whose block entries vanish outside `{0, …, n}²` conjugates under
`lpSplitEquiv H n` to `blockOp A₀ 0 0 0`. -/
theorem lpSplitConj_eq_blockOp_of_finite_corner (n : ℕ)
    {F : lp (fun _ : ℕ ↦ H) 2 →L[ℂ] lp (fun _ : ℕ ↦ H) 2}
    (hF : ∀ i j : ℕ, (n < i ∨ n < j) → lpOpEntry F i j = 0) :
    lpSplitConj H n F =
      ContinuousLinearMap.blockOp
        (ContinuousLinearMap.piBlockOp fun i j : Fin (n + 1) ↦ lpOpEntry F i.1 j.1) 0 0 0 := by
  let A₀ := ContinuousLinearMap.piBlockOp fun i j : Fin (n + 1) ↦ lpOpEntry F i.1 j.1
  suffices h : F = lpSplitUnconj H n (ContinuousLinearMap.blockOp A₀ 0 0 0) by
    change lpSplitConj H n F = ContinuousLinearMap.blockOp A₀ 0 0 0
    rw [h, lpSplitConj_lpSplitUnconj]
  rw [lpOpEntry_ext_iff]
  intro i j; ext w
  rw [lpOpEntry_lpSplitUnconj_blockOp]
  by_cases hi : i < n + 1
  · by_cases hj : j < n + 1
    · simp only [hi, hj, ↓reduceDIte, A₀, ContinuousLinearMap.piBlockEntry_piBlockOp]
    · simp only [hi, hj, ↓reduceDIte, hF i j (Or.inr (by omega)), zero_apply, PiLp.zero_apply]
  · simp only [hi, ↓reduceDIte, hF i j (Or.inl (by omega)), zero_apply]
    split_ifs <;> simp

/-- For every operator-valued Laurent polynomial `p : (H →L[ℂ] H)[T;T⁻¹]`, the `(2, 2)` tail block
of `lpSplitConj H n p.toeplitzSeqOp` is literally `p.toeplitzSeqOp` itself. -/
@[simp] theorem blockEntry22_lpSplitConj_toeplitzSeqOp (n : ℕ) (p : (H →L[ℂ] H)[T;T⁻¹]) :
    (lpSplitConj H n p.toeplitzSeqOp).blockEntry22 = p.toeplitzSeqOp := by
  rw [lpOpEntry_ext_iff]
  intro m₁ m₂
  refine ContinuousLinearMap.ext fun w ↦ ?_
  have hsymm : (lpSplitEquiv H n).symm (WithLp.toLp 2 (0, lp.single 2 m₂ w)) =
      lp.single 2 (n + 1 + m₂) w := by
    apply (lpSplitEquiv H n).injective
    rw [LinearIsometryEquiv.apply_symm_apply, lpSplitEquiv_single_add]
  rw [lpOpEntry_apply, ContinuousLinearMap.blockEntry22_apply]
  change (lpSplitEquiv H n (p.toeplitzSeqOp
    ((lpSplitEquiv H n).symm (WithLp.toLp 2 (0, lp.single 2 m₂ w))))).snd m₁ =
    lpOpEntry p.toeplitzSeqOp m₁ m₂ w
  rw [hsymm, lpSplitEquiv_snd_apply, ← lpOpEntry_apply, lpOpEntry_toeplitzSeqOp,
    lpOpEntry_toeplitzSeqOp]
  have hsub : ((n + 1 + m₁ : ℕ) : ℤ) - ((n + 1 + m₂ : ℕ) : ℤ) = (m₁ : ℤ) - (m₂ : ℤ) := by omega
  rw [hsub]

/-- **Block decomposition of analytic Toeplitz operators**: for every operator polynomial
`q : (H →L[ℂ] H)[X]` and every `n : ℕ`, `lpSplitConj H n q.toLaurent.toeplitzSeqOp` is block
lower-triangular with `(1, 2)` block `0` and `(2, 2)` tail block equal to
`q.toLaurent.toeplitzSeqOp`. -/
theorem lpSplitConj_toLaurent_toeplitzSeqOp (n : ℕ) (q : (H →L[ℂ] H)[X]) :
    lpSplitConj H n q.toLaurent.toeplitzSeqOp =
      ContinuousLinearMap.blockOp
        (lpSplitConj H n q.toLaurent.toeplitzSeqOp).blockEntry11
        0
        (lpSplitConj H n q.toLaurent.toeplitzSeqOp).blockEntry21
        q.toLaurent.toeplitzSeqOp := by
  conv_lhs => rw [← ContinuousLinearMap.blockOp_blockEntries
    (lpSplitConj H n q.toLaurent.toeplitzSeqOp)]
  rw [ContinuousLinearMap.blockOp_eq_iff]
  refine ⟨rfl, ?_, rfl, blockEntry22_lpSplitConj_toeplitzSeqOp n q.toLaurent⟩
  have h12 : ∀ (m : ℕ) (w : H) (i : Fin (n + 1)),
      ((lpSplitConj H n q.toLaurent.toeplitzSeqOp).blockEntry12 (lp.single 2 m w)) i = 0 := by
    intro m w i
    have hsymm : (lpSplitEquiv H n).symm (WithLp.toLp 2 (0, lp.single 2 m w)) =
        lp.single 2 (n + 1 + m) w := by
      apply (lpSplitEquiv H n).injective
      rw [LinearIsometryEquiv.apply_symm_apply, lpSplitEquiv_single_add]
    change (lpSplitEquiv H n (q.toLaurent.toeplitzSeqOp
      ((lpSplitEquiv H n).symm (WithLp.toLp 2 (0, lp.single 2 m w))))).fst i = 0
    rw [hsymm, lpSplitEquiv_fst_apply, ← lpOpEntry_apply, lpOpEntry_toeplitzSeqOp]
    have hneg : q.toLaurent.coeff ((i.1 : ℤ) - ((n + 1 + m : ℕ) : ℤ)) = 0 := by
      rw [← Finsupp.notMem_support_iff, LaurentPolynomial.support_coeff_toLaurent]
      rintro hmem
      rcases Finset.mem_map.mp hmem with ⟨d, _, hd⟩
      change (d : ℤ) = (i.1 : ℤ) - ((n + 1 + m : ℕ) : ℤ) at hd
      have hi := i.2
      omega
    rw [hneg, zero_apply]
  refine ContinuousLinearMap.ext fun η ↦ ?_
  have hhasSum := lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) η
  refine (hhasSum.mapL _).unique ((hhasSum.mapL 0).congr_fun fun m ↦ ?_)
  ext i
  exact h12 m (η m) i

/-- **Block decomposition of `X = (star q.toLaurent * q.toLaurent).toeplitzSeqOp + F`**
(Eq. (6), Section 2 & Section 3 Remark 3): if `F` is supported in the upper-left
`(n + 1) × (n + 1)` corner, then `lpSplitConj H n X` has the exact singular block-factorization
shape `blockOp A (V† ∘L W) (W† ∘L V) (W† ∘L W)` with `V = (lpSplitConj H n W).blockEntry21` and
`W = q.toLaurent.toeplitzSeqOp`. -/
theorem lpSplitConj_eq_blockOp_of_eq_star_toLaurent_mul_self (n : ℕ)
    (q : (H →L[ℂ] H)[X]) {F X : lp (fun _ : ℕ ↦ H) 2 →L[ℂ] lp (fun _ : ℕ ↦ H) 2}
    (hF : ∀ i j : ℕ, (n < i ∨ n < j) → lpOpEntry F i j = 0)
    (hX : X = (star q.toLaurent * q.toLaurent).toeplitzSeqOp + F) :
    let W := q.toLaurent.toeplitzSeqOp
    let V := (lpSplitConj H n W).blockEntry21
    lpSplitConj H n X =
      ContinuousLinearMap.blockOp (lpSplitConj H n X).blockEntry11
        (V† ∘L W) (W† ∘L V) (W† ∘L W) := by
  intro W V
  set U₀ := (lpSplitConj H n W).blockEntry11
  have hW_split : lpSplitConj H n W = ContinuousLinearMap.blockOp U₀ 0 V W :=
    lpSplitConj_toLaurent_toeplitzSeqOp n q
  have hprod : lpSplitConj H n (star q.toLaurent * q.toLaurent).toeplitzSeqOp =
      ContinuousLinearMap.blockOp (U₀† ∘L U₀ + V† ∘L V) (V† ∘L W) (W† ∘L V) (W† ∘L W) := by
    rw [← LaurentPolynomial.toeplitzSeqOp_toLaurent_star_comp_self,
      ← LaurentPolynomial.adjoint_toeplitzSeqOp, lpSplitConj_comp, ← adjoint_lpSplitConj,
      hW_split, ContinuousLinearMap.adjoint_blockOp, ContinuousLinearMap.blockOp_comp_blockOp]
    simp
  have hF_split := lpSplitConj_eq_blockOp_of_finite_corner n hF
  set A₀ := ContinuousLinearMap.piBlockOp fun i j : Fin (n + 1) ↦ lpOpEntry F i.1 j.1
  have hX_split : lpSplitConj H n X =
      ContinuousLinearMap.blockOp (U₀† ∘L U₀ + V† ∘L V + A₀) (V† ∘L W) (W† ∘L V) (W† ∘L W) := by
    rw [hX, lpSplitConj_add, hprod, hF_split, ← ContinuousLinearMap.blockOp_add]
    simp
  rw [hX_split, ContinuousLinearMap.blockEntry11_blockOp]

private lemma coeff_toLaurent_natCast {R : Type*} [Semiring R] (q : R[X]) (d : ℕ) :
    q.toLaurent.coeff (d : ℤ) = q.coeff d := by
  induction q using Polynomial.induction_on' with
  | add _ _ h₁ h₂ =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
      Polynomial.coeff_add, h₁, h₂]
  | monomial m a =>
    rw [Polynomial.toLaurent_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Polynomial.coeff_monomial,
      Finsupp.single_apply]
    simp [Nat.cast_inj]

/-- If a bounded operator `P` on `lp (fun _ : ℕ ↦ H) 2` acts coordinatewise by `P₀ : H →L[ℂ] H` and
`P₀ ∘L q.coeff k = q.coeff k` for all `k : ℕ`, then `P` fixes the `(2, 1)` block `V` of
`lpSplitConj H n q.toLaurent.toeplitzSeqOp` (`P ∘L V = V`, Remark 3 line 302). -/
theorem diag_comp_blockEntry21_toLaurent_toeplitzSeqOp (n : ℕ) (q : (H →L[ℂ] H)[X])
    {P : lp (fun _ : ℕ ↦ H) 2 →L[ℂ] lp (fun _ : ℕ ↦ H) 2} {P₀ : H →L[ℂ] H}
    (hP : ∀ (η : lp (fun _ : ℕ ↦ H) 2) (m : ℕ), P η m = P₀ (η m))
    (hP₀ : ∀ k : ℕ, P₀ ∘L q.coeff k = q.coeff k) :
    P ∘L (lpSplitConj H n q.toLaurent.toeplitzSeqOp).blockEntry21 =
      (lpSplitConj H n q.toLaurent.toeplitzSeqOp).blockEntry21 := by
  set V := (lpSplitConj H n q.toLaurent.toeplitzSeqOp).blockEntry21
  have hsingle : ∀ (j : Fin (n + 1)) (w : H) (m : ℕ),
      (P (V (PiLp.single 2 j w))) m = (V (PiLp.single 2 j w)) m := by
    intro j w m
    rw [hP]
    have hsymm : (lpSplitEquiv H n).symm (WithLp.toLp 2 (PiLp.single 2 j w, 0)) =
        lp.single 2 j.1 w := by
      apply (lpSplitEquiv H n).injective
      rw [LinearIsometryEquiv.apply_symm_apply, lpSplitEquiv_single_lt n j.2]
    have hVm : V (PiLp.single 2 j w) m = q.coeff (n + 1 + m - j.1) w := by
      change (lpSplitEquiv H n (q.toLaurent.toeplitzSeqOp
        ((lpSplitEquiv H n).symm (WithLp.toLp 2 (PiLp.single 2 j w, 0))))).snd m = _
      rw [hsymm, lpSplitEquiv_snd_apply, ← lpOpEntry_apply, lpOpEntry_toeplitzSeqOp]
      have hsub : ((n + 1 + m : ℕ) : ℤ) - (j.1 : ℤ) = ((n + 1 + m - j.1 : ℕ) : ℤ) := by
        have hj := j.2; omega
      rw [hsub, coeff_toLaurent_natCast]
    rw [hVm, ← ContinuousLinearMap.comp_apply, hP₀]
  ext x m
  have hx : x = ∑ j : Fin (n + 1), PiLp.single 2 j (x j) := by
    ext i
    symm
    change PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin (n + 1) ↦ H) i
      (∑ j : Fin (n + 1), PiLp.single 2 j (x j)) = x i
    rw [map_sum, Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp
  conv_lhs => rw [hx]
  conv_rhs => rw [hx]
  simp only [ContinuousLinearMap.comp_apply, map_sum, lp.coeFn_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ hsingle j (x j) m

/-- **Reconstruction of lower-block-triangular Cholesky factors in $\mathcal{X}_{\mathcal{H}}$**
(Eq. (5), Eq. (6), and Section 3 Remark 3): if `U` is lower operator-block triangular on
`PiLp 2 (fun _ : Fin (n + 1) ↦ H)`, `q : (H →L[ℂ] H)[X]` satisfies `q.natDegree ≤ n`, and
`V' = P ∘L V` where `P` acts coordinatewise by `P₀` fixing `q.coeff k` (for example `P = 1` and
`P₀ = 1`), then transporting `blockOp U 0 V' q.toLaurent.toeplitzSeqOp` back along
`lpSplitEquiv H n` produces an operator `Y ∈ operatorToeplitzStarAlg H` satisfying
`IsLowerBlockTriangularSeqOp Y`. -/
theorem lpSplitUnconj_blockOp_mem_operatorToeplitzStarAlg_and_lowerTriangular (n : ℕ)
    {U : PiLp 2 (fun _ : Fin (n + 1) ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin (n + 1) ↦ H)}
    (hU : U.IsLowerOpBlockTriangular)
    {q : (H →L[ℂ] H)[X]} (hq : q.natDegree ≤ n)
    {V' : PiLp 2 (fun _ : Fin (n + 1) ↦ H) →L[ℂ] lp (fun _ : ℕ ↦ H) 2}
    {P : lp (fun _ : ℕ ↦ H) 2 →L[ℂ] lp (fun _ : ℕ ↦ H) 2} {P₀ : H →L[ℂ] H}
    (hP : ∀ (η : lp (fun _ : ℕ ↦ H) 2) (m : ℕ), P η m = P₀ (η m))
    (hP₀ : ∀ k : ℕ, P₀ ∘L q.coeff k = q.coeff k)
    (hV' : V' = P ∘L (lpSplitConj H n q.toLaurent.toeplitzSeqOp).blockEntry21) :
    let Y := lpSplitUnconj H n
      (ContinuousLinearMap.blockOp U 0 V' q.toLaurent.toeplitzSeqOp)
    Y ∈ operatorToeplitzStarAlg H ∧ IsLowerBlockTriangularSeqOp Y := by
  intro Y
  have hV_eq : V' = (lpSplitConj H n q.toLaurent.toeplitzSeqOp).blockEntry21 :=
    hV'.trans (diag_comp_blockEntry21_toLaurent_toeplitzSeqOp n q hP hP₀)
  set U₀ := (lpSplitConj H n q.toLaurent.toeplitzSeqOp).blockEntry11
  set V := (lpSplitConj H n q.toLaurent.toeplitzSeqOp).blockEntry21
  have hY_eq : Y = q.toLaurent.toeplitzSeqOp +
      lpSplitUnconj H n (ContinuousLinearMap.blockOp (U - U₀) 0 0 0) := by
    have hblk : ContinuousLinearMap.blockOp U 0 V' q.toLaurent.toeplitzSeqOp =
        lpSplitConj H n q.toLaurent.toeplitzSeqOp +
          ContinuousLinearMap.blockOp (U - U₀) 0 0 0 := by
      rw [hV_eq, lpSplitConj_toLaurent_toeplitzSeqOp n q, ← ContinuousLinearMap.blockOp_add]
      simp [U₀, V]
    change lpSplitUnconj H n (ContinuousLinearMap.blockOp U 0 V' q.toLaurent.toeplitzSeqOp) = _
    rw [hblk, lpSplitUnconj_add, lpSplitUnconj_lpSplitConj]
  refine ⟨?_, ?_⟩
  · rw [mem_operatorToeplitzStarAlg_iff_exists_toeplitzSeqOp_add_finite]
    refine ⟨n, q.toLaurent, lpSplitUnconj H n (ContinuousLinearMap.blockOp (U - U₀) 0 0 0),
      fun k hk ↦ ?_, fun i j hij ↦ ?_, hY_eq⟩
    · by_cases hk0 : k < 0
      · rw [← Finsupp.notMem_support_iff, LaurentPolynomial.support_coeff_toLaurent]
        rintro hmem
        rcases Finset.mem_map.mp hmem with ⟨d, _, hd⟩
        change (d : ℤ) = k at hd
        omega
      · obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hk0)
        have hdn : n < d := by rw [abs_of_nonneg (Nat.cast_nonneg d)] at hk; exact_mod_cast hk
        rw [coeff_toLaurent_natCast]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hdn)
    · ext w
      rw [lpOpEntry_lpSplitUnconj_blockOp]
      by_cases hi : i < n + 1
      · have hj : ¬ (j < n + 1) := by omega
        simp only [hi, hj, ↓reduceDIte, zero_apply, PiLp.zero_apply]
      · simp only [hi, ↓reduceDIte, zero_apply]; split_ifs <;> simp
  · rw [isLowerBlockTriangularSeqOp_iff]
    intro i j hij; ext w
    change lpOpEntry (lpSplitUnconj H n
      (ContinuousLinearMap.blockOp U 0 V' q.toLaurent.toeplitzSeqOp)) i j w = 0
    rw [lpOpEntry_lpSplitUnconj_blockOp]
    by_cases hi : i < n + 1
    · by_cases hj : j < n + 1
      · simp only [hi, hj, ↓reduceDIte]
        rw [hU ⟨i, hi⟩ ⟨j, hj⟩ (by exact_mod_cast hij), zero_apply]
      · simp only [hi, hj, ↓reduceDIte, zero_apply, PiLp.zero_apply]
    · have hj : ¬ (j < n + 1) := by omega
      simp only [hi, hj, ↓reduceDIte, lpOpEntry_toeplitzSeqOp]
      have h0 : q.toLaurent.coeff (((i - (n + 1) : ℕ) : ℤ) - ((j - (n + 1) : ℕ) : ℤ)) = 0 := by
        rw [← Finsupp.notMem_support_iff, LaurentPolynomial.support_coeff_toLaurent]
        rintro hmem
        rcases Finset.mem_map.mp hmem with ⟨d, _, hd⟩
        change (d : ℤ) = _ at hd
        omega
      rw [h0, zero_apply]

/-- Scalar specialization (`H = ℂ`) of
`lpSplitUnconj_blockOp_mem_operatorToeplitzStarAlg_and_lowerTriangular`: transporting
`blockOp U 0 V q.toLaurent.toeplitzSeqOp` back along `lpSplitEquiv ℂ n` produces an operator
`Y ∈ toeplitzShiftStarAlg` satisfying `IsLowerTriangularSeqOp Y`. -/
theorem lpSplitUnconj_blockOp_mem_toeplitzShiftStarAlg_and_lowerTriangular (n : ℕ)
    {U : PiLp 2 (fun _ : Fin (n + 1) ↦ ℂ) →L[ℂ] PiLp 2 (fun _ : Fin (n + 1) ↦ ℂ)}
    (hU : U.IsLowerOpBlockTriangular)
    {q : (ℂ →L[ℂ] ℂ)[X]} (hq : q.natDegree ≤ n) :
    let V := (lpSplitConj ℂ n q.toLaurent.toeplitzSeqOp).blockEntry21
    let Y := lpSplitUnconj ℂ n
      (ContinuousLinearMap.blockOp U 0 V q.toLaurent.toeplitzSeqOp)
    Y ∈ toeplitzShiftStarAlg ∧ IsLowerTriangularSeqOp Y := by
  intro V Y
  have hmain := lpSplitUnconj_blockOp_mem_operatorToeplitzStarAlg_and_lowerTriangular
    (H := ℂ) n hU hq (P := ContinuousLinearMap.id ℂ _) (P₀ := ContinuousLinearMap.id ℂ ℂ)
    (fun _ _ ↦ rfl) (fun _ ↦ ContinuousLinearMap.id_comp _)
    (ContinuousLinearMap.id_comp V).symm
  exact ⟨(mem_operatorToeplitzStarAlg_complex_iff Y).mp hmain.1,
    (isLowerBlockTriangularSeqOp_iff_isLowerTriangularSeqOp Y).mp hmain.2⟩

private lemma toeplitzSeqOp_map_algebraMap_toLaurent (q : ℂ[X]) :
    ((q.map (algebraMap ℂ (ℂ →L[ℂ] ℂ))).toLaurent).toeplitzSeqOp =
      q.toLaurent.scalarToeplitzSeqOp := by
  rw [lpOpEntry_ext_iff]
  intro i j
  refine ContinuousLinearMap.ext fun w ↦ ext_inner_left ℂ fun v ↦ ?_
  rw [inner_lpOpEntry, inner_lpOpEntry, LaurentPolynomial.inner_single_toeplitzSeqOp_single,
    LaurentPolynomial.inner_single_scalarToeplitzSeqOp_single]
  by_cases hk : (i : ℤ) - (j : ℤ) < 0
  · have hneg1 : ((q.map (algebraMap ℂ (ℂ →L[ℂ] ℂ))).toLaurent).coeff ((i : ℤ) - (j : ℤ)) = 0 := by
      rw [← Finsupp.notMem_support_iff, LaurentPolynomial.support_coeff_toLaurent]
      rintro hmem; rcases Finset.mem_map.mp hmem with ⟨d, _, hd⟩
      change (d : ℤ) = _ at hd; omega
    have hneg2 : q.toLaurent.coeff ((i : ℤ) - (j : ℤ)) = 0 := by
      rw [← Finsupp.notMem_support_iff, LaurentPolynomial.support_coeff_toLaurent]
      rintro hmem; rcases Finset.mem_map.mp hmem with ⟨d, _, hd⟩
      change (d : ℤ) = _ at hd; omega
    rw [hneg1, hneg2]; simp
  · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hk)
    rw [hd, coeff_toLaurent_natCast, coeff_toLaurent_natCast, Polynomial.coeff_map,
      Algebra.algebraMap_eq_smul_one]
    rfl

/-- Scalar polynomial specialization (`q : ℂ[X]`) of
`lpSplitConj_eq_blockOp_of_eq_star_toLaurent_mul_self` (Eq. (6), Section 2). -/
theorem lpSplitConj_eq_blockOp_of_eq_star_toLaurent_mul_self_scalar (n : ℕ)
    (q : ℂ[X]) {F X : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2}
    (hF : ∀ i j : ℕ, (n < i ∨ n < j) → ⟪l2NatBasis i, F (l2NatBasis j)⟫_ℂ = 0)
    (hX : X = (star q.toLaurent * q.toLaurent).scalarToeplitzSeqOp + F) :
    let W := q.toLaurent.scalarToeplitzSeqOp
    let V := (lpSplitConj ℂ n W).blockEntry21
    lpSplitConj ℂ n X =
      ContinuousLinearMap.blockOp (lpSplitConj ℂ n X).blockEntry11
        (V† ∘L W) (W† ∘L V) (W† ∘L W) := by
  intro W V
  let qOp : (ℂ →L[ℂ] ℂ)[X] := q.map (algebraMap ℂ (ℂ →L[ℂ] ℂ))
  have hW : qOp.toLaurent.toeplitzSeqOp = W := toeplitzSeqOp_map_algebraMap_toLaurent q
  have hsq : (star qOp.toLaurent * qOp.toLaurent).toeplitzSeqOp =
      (star q.toLaurent * q.toLaurent).scalarToeplitzSeqOp := by
    rw [← LaurentPolynomial.toeplitzSeqOp_toLaurent_star_comp_self,
      ← LaurentPolynomial.adjoint_toeplitzSeqOp, hW,
      LaurentPolynomial.adjoint_scalarToeplitzSeqOp,
      LaurentPolynomial.scalarToeplitzSeqOp_toLaurent_star_comp_self]
  have hF' : ∀ i j : ℕ, (n < i ∨ n < j) → lpOpEntry F i j = 0 := fun i j hij ↦ by
    refine ContinuousLinearMap.ext fun z ↦ ?_
    have h1 : lpOpEntry F i j 1 = 0 := by
      have h0 := hF i j hij
      rwa [l2NatBasis_def, l2NatBasis_def, ← inner_lpOpEntry, RCLike.inner_apply,
        starRingEnd_apply, star_one, mul_one] at h0
    have hz : lpOpEntry F i j z = z • lpOpEntry F i j 1 := by
      simpa using map_smul (lpOpEntry F i j) z (1 : ℂ)
    rw [hz, h1, smul_zero, zero_apply]
  have hmain := lpSplitConj_eq_blockOp_of_eq_star_toLaurent_mul_self
    (H := ℂ) n qOp hF' (hsq ▸ hX)
  simpa only [hW] using hmain

/-- Scalar polynomial specialization (`q : ℂ[X]`) of
`lpSplitUnconj_blockOp_mem_toeplitzShiftStarAlg_and_lowerTriangular` (Eq. (5), Eq. (6)). -/
theorem lpSplitUnconj_blockOp_scalar_mem_toeplitzShiftStarAlg_and_lowerTriangular (n : ℕ)
    {U : PiLp 2 (fun _ : Fin (n + 1) ↦ ℂ) →L[ℂ] PiLp 2 (fun _ : Fin (n + 1) ↦ ℂ)}
    (hU : U.IsLowerOpBlockTriangular)
    {q : ℂ[X]} (hq : q.natDegree ≤ n) :
    let W := q.toLaurent.scalarToeplitzSeqOp
    let V := (lpSplitConj ℂ n W).blockEntry21
    let Y := lpSplitUnconj ℂ n (ContinuousLinearMap.blockOp U 0 V W)
    Y ∈ toeplitzShiftStarAlg ∧ IsLowerTriangularSeqOp Y := by
  intro W V Y
  let qOp : (ℂ →L[ℂ] ℂ)[X] := q.map (algebraMap ℂ (ℂ →L[ℂ] ℂ))
  have hW : qOp.toLaurent.toeplitzSeqOp = W := toeplitzSeqOp_map_algebraMap_toLaurent q
  have hdeg : qOp.natDegree ≤ n := le_trans Polynomial.natDegree_map_le hq
  have hmain := lpSplitUnconj_blockOp_mem_toeplitzShiftStarAlg_and_lowerTriangular n hU hdeg
  simpa only [hW] using hmain

end CompleteSpace

end LpSplit

end Papers.arxiv_0908_3805

end
