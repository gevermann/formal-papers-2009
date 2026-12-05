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

public import Papers.arxiv_0908_3805.IsometryAlgebra

import TauCeti.Analysis.Normed.Lp.MapCLM

/-!
# Explicit Infinite-Matrix LU vs. UL Cholesky Comparison in the Shift $*$-Algebra

This module formalizes Section 3, Remark 1 of Savchuk and Schmüdgen (`arXiv:0908.3805v1`),
exhibiting an explicit positive element $X = Y_1^* Y_1$ in the unilateral-shift $*$-algebra
$\mathcal{X} = \pi_0(\mathcal{A}) \subseteq \mathcal{B}(\ell^2(\mathbb{N}_0))$ for which:

1. Every operator $T \in \mathcal{X}$ has an eventually constant main diagonal
   $\langle e_m, T e_m \rangle$ for $m \gg 0$ (`eventually_diag_const_of_mem_toeplitzShiftStarAlg`).
2. Applying the row-by-row LU Cholesky algorithm produces a bounded upper-triangular operator
   $Y_2 \in \mathcal{B}(\ell^2(\mathbb{N}_0))$ satisfying $Y_2^* Y_2 = X$, whose main diagonal
   $\langle e_{m+1}, Y_2 e_{m+1} \rangle = \sqrt{(m + 11) / (m + 10)}$ is never eventually
   constant, so $Y_2 \notin \mathcal{X}$ (`remk1OpY2_notMem_toeplitzShiftStarAlg`).
3. By contrast, the UL Cholesky construction produces a lower-triangular factor
   $Y = \pi_0(y) \in \mathcal{X}$ with $Y^* Y = X$ and hence $y^* y = x$ in
   `IsometryStarAlgebra` (`star_remk1ElemY_mul_self`).

## Main declarations

* `Papers.«arxiv-0908.3805».eventually_diag_const_of_mem_toeplitzShiftStarAlg`: eventual constancy
  of the main diagonal $\langle e_m, T e_m \rangle$ for every $T \in \mathcal{X}$.
* `Papers.«arxiv-0908.3805».IsUpperTriangularSeqOp`: upper-triangularity predicate with respect to
  the standard basis $\{e_k\}_{k \ge 0}$ of $\ell^2(\mathbb{N}_0)$.
* `Papers.«arxiv-0908.3805».remk1ElemY1`, `Papers.«arxiv-0908.3805».remk1OpY1`,
  `Papers.«arxiv-0908.3805».remk1ElemX`, `Papers.«arxiv-0908.3805».remk1OpX`: the explicit
  generator expressions $y_1 \in \mathcal{A}$, $Y_1 = \pi_0(y_1) \in \mathcal{X}$,
  $x = y_1^* y_1 \in \mathcal{A}$, and $X = \pi_0(x) = Y_1^* Y_1 \ge 0$, together with their
  infinite matrix entries.
* `Papers.«arxiv-0908.3805».remk1OpY2`,
  `Papers.«arxiv-0908.3805».isUpperTriangularSeqOp_remk1OpY2`,
  `Papers.«arxiv-0908.3805».star_remk1OpY2_mul_self`,
  `Papers.«arxiv-0908.3805».remk1OpY2_notMem_toeplitzShiftStarAlg`: the row-by-row LU Cholesky
  factor $Y_2$ satisfying $Y_2^* Y_2 = X$ and $Y_2 \notin \mathcal{X}$.
* `Papers.«arxiv-0908.3805».remk1ElemY`, `Papers.«arxiv-0908.3805».remk1OpY`,
  `Papers.«arxiv-0908.3805».isLowerTriangularSeqOp_remk1OpY`,
  `Papers.«arxiv-0908.3805».star_remk1OpY_mul_self`,
  `Papers.«arxiv-0908.3805».star_remk1ElemY_mul_self`,
  `Papers.«arxiv-0908.3805».remk1_cholesky_comparison`: the lower-triangular UL Cholesky factor
  $Y = \pi_0(y) \in \mathcal{X}$ satisfying $Y^* Y = X$ and $y^* y = x$ in $\mathcal{A}$.

## Source correspondence

- `arXiv:0908.3805v1`, Section 3, Remark 1 (pp. 5–6):
  `Papers.«arxiv-0908.3805».eventually_diag_const_of_mem_toeplitzShiftStarAlg`,
  `Papers.«arxiv-0908.3805».IsUpperTriangularSeqOp`, `Papers.«arxiv-0908.3805».remk1ElemY1`,
  `Papers.«arxiv-0908.3805».remk1OpY1`, `Papers.«arxiv-0908.3805».remk1ElemX`,
  `Papers.«arxiv-0908.3805».remk1OpX`, `Papers.«arxiv-0908.3805».remk1OpY2`,
  `Papers.«arxiv-0908.3805».isUpperTriangularSeqOp_remk1OpY2`,
  `Papers.«arxiv-0908.3805».star_remk1OpY2_mul_self`,
  `Papers.«arxiv-0908.3805».remk1OpY2_notMem_toeplitzShiftStarAlg`,
  `Papers.«arxiv-0908.3805».remk1ElemY`, `Papers.«arxiv-0908.3805».remk1OpY`,
  `Papers.«arxiv-0908.3805».isLowerTriangularSeqOp_remk1OpY`,
  `Papers.«arxiv-0908.3805».star_remk1OpY_mul_self`,
  `Papers.«arxiv-0908.3805».star_remk1ElemY_mul_self`,
  `Papers.«arxiv-0908.3805».remk1_cholesky_comparison`.
-/

public section
noncomputable section

open scoped ENNReal InnerProduct InnerProductSpace

namespace Papers.arxiv_0908_3805

/-! ### 1. Eventually-Constant Diagonal Obstruction & Upper-Triangularity -/

private lemma inner_l2NatBasis_apply (k : ℕ) (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    ⟪l2NatBasis k, f⟫_ℂ = f k := by
  rw [l2NatBasis_def, lp.inner_single_left]
  simp [RCLike.inner_apply]

private lemma rankOne_l2NatBasis_apply (i j : ℕ) (ξ : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    InnerProductSpace.rankOne ℂ (l2NatBasis i) (l2NatBasis j) ξ n =
      if n = i then ξ j else 0 := by
  rw [InnerProductSpace.rankOne_apply, inner_l2NatBasis_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, l2NatBasis_apply]
  split_ifs <;> ring

private lemma star_rankOne_l2NatBasis (i j : ℕ) :
    star (InnerProductSpace.rankOne ℂ (l2NatBasis i) (l2NatBasis j)) =
      InnerProductSpace.rankOne ℂ (l2NatBasis j) (l2NatBasis i) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro x y
  simp [InnerProductSpace.rankOne_apply, inner_smul_left, inner_smul_right, mul_comm]

/-- Every operator $T$ in the unilateral-shift $*$-algebra $\mathcal{X} = \pi_0(\mathcal{A})$ has
an eventually constant main diagonal with respect to the standard basis $\{e_m\}_{m \ge 0}$. -/
theorem eventually_diag_const_of_mem_toeplitzShiftStarAlg
    {T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2} (hT : T ∈ toeplitzShiftStarAlg) :
    ∃ (M : ℕ) (c : ℂ), ∀ m : ℕ, M ≤ m → ⟪l2NatBasis m, T (l2NatBasis m)⟫_ℂ = c := by
  obtain ⟨x, rfl⟩ := (mem_toeplitzShiftStarAlg_iff T).mp hT
  obtain ⟨c, rfl⟩ := exists_finsupp_eq_sum_isometryGen_pow x
  refine ⟨c.support.sup Prod.snd, ∑ p ∈ c.support, if p.1 = p.2 then c p else 0, fun m hm ↦ ?_⟩
  rw [Finsupp.sum, map_sum, sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp2 : p.2 ≤ m := (Finset.le_sup (f := Prod.snd) hp).trans hm
  simp only [map_smul, map_mul, map_pow, map_star, unilateralShiftRep_isometryGen,
    lp.star_unilateralShift, smul_apply, mul_apply_eq_comp, inner_smul_right,
    unilateralLeftShift_pow_l2NatBasis, hp2, ↓reduceIte, unilateralShift_pow_l2NatBasis,
    inner_l2NatBasis]
  by_cases hp12 : p.1 = p.2
  · simp [hp12, Nat.sub_add_cancel hp2]
  · have hm_ne : m ≠ m - p.2 + p.1 := by omega
    simp [hp12, hm_ne]

/-- An operator $T \in \mathcal{B}(\ell^2(\mathbb{N}_0))$ is upper-triangular with respect to the
standard orthonormal basis $\{e_k\}_{k \ge 0}$ if $\langle e_i, T e_j \rangle = 0$ whenever
$j < i$. -/
def IsUpperTriangularSeqOp (T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) : Prop :=
  ∀ i j : ℕ, j < i → ⟪l2NatBasis i, T (l2NatBasis j)⟫_ℂ = 0

/-- Explicit definitional formula for `IsUpperTriangularSeqOp`. -/
theorem isUpperTriangularSeqOp_def (T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :
    IsUpperTriangularSeqOp T = ∀ i j : ℕ, j < i → ⟪l2NatBasis i, T (l2NatBasis j)⟫_ℂ = 0 :=
  (rfl)

@[grind =]
theorem isUpperTriangularSeqOp_iff (T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :
    IsUpperTriangularSeqOp T ↔ ∀ i j : ℕ, j < i → ⟪l2NatBasis i, T (l2NatBasis j)⟫_ℂ = 0 :=
  (Iff.rfl)

/-! ### 2. Explicit Operators $Y_1$ and $X = Y_1^* Y_1 \in \mathcal{X}$ -/

/-- The element $y_1 = 1 + s + 2(1 - s s^*) + 2(1 - s s^*) s^* \in \mathcal{A}$ of Remark 1. -/
def remk1ElemY1 : IsometryStarAlgebra :=
  1 + isometryGen + (2 : ℂ) • (1 - isometryGen * star isometryGen) +
    (2 : ℂ) • ((1 - isometryGen * star isometryGen) * star isometryGen)

theorem remk1ElemY1_def :
    remk1ElemY1 =
      1 + isometryGen + (2 : ℂ) • (1 - isometryGen * star isometryGen) +
        (2 : ℂ) • ((1 - isometryGen * star isometryGen) * star isometryGen) := (rfl)

/-- The operator $Y_1 = \pi_0(y_1) \in \mathcal{X}$ on $\ell^2(\mathbb{N}_0)$ of Remark 1. -/
def remk1OpY1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  unilateralShiftRep remk1ElemY1

theorem remk1OpY1_def : remk1OpY1 = unilateralShiftRep remk1ElemY1 := (rfl)

/-- `remk1OpY1` belongs to $\mathcal{X} = \pi_0(\mathcal{A})$. -/
theorem remk1OpY1_mem_toeplitzShiftStarAlg : remk1OpY1 ∈ toeplitzShiftStarAlg :=
  (mem_toeplitzShiftStarAlg_iff _).mpr ⟨remk1ElemY1, rfl⟩

private lemma remk1OpY1_eq_rankOne :
    remk1OpY1 =
      1 + lp.unilateralShift +
        (2 : ℂ) • InnerProductSpace.rankOne ℂ (l2NatBasis 0) (l2NatBasis 0) +
        (2 : ℂ) • InnerProductSpace.rankOne ℂ (l2NatBasis 0) (l2NatBasis 1) := by
  have h00 := unilateralShiftRep_matrixUnit 0 0
  have h01 := unilateralShiftRep_matrixUnit 0 1
  simp only [pow_zero, one_mul, mul_one, pow_one] at h00 h01
  rw [remk1OpY1_def, remk1ElemY1_def]
  simp only [map_add, map_one, map_smul, unilateralShiftRep_isometryGen, h00, h01]

private lemma remk1OpY1_apply_zero (ξ : lp (fun _ : ℕ ↦ ℂ) 2) :
    remk1OpY1 ξ 0 = 3 * ξ 0 + 2 * ξ 1 := by
  rw [remk1OpY1_eq_rankOne]
  simp only [add_apply, one_apply_eq_self, smul_apply, lp.coeFn_add, Pi.add_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.unilateralShift_apply_zero,
    rankOne_l2NatBasis_apply, ↓reduceIte]
  ring

private lemma remk1OpY1_apply_succ (ξ : lp (fun _ : ℕ ↦ ℂ) 2) (m : ℕ) :
    remk1OpY1 ξ (m + 1) = ξ m + ξ (m + 1) := by
  rw [remk1OpY1_eq_rankOne]
  simp only [add_apply, one_apply_eq_self, smul_apply, lp.coeFn_add, Pi.add_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.unilateralShift_apply_succ,
    rankOne_l2NatBasis_apply, Nat.succ_ne_zero, ↓reduceIte]
  ring

private lemma star_remk1OpY1_eq :
    star remk1OpY1 =
      1 + lp.unilateralLeftShift +
        (2 : ℂ) • InnerProductSpace.rankOne ℂ (l2NatBasis 0) (l2NatBasis 0) +
        (2 : ℂ) • InnerProductSpace.rankOne ℂ (l2NatBasis 1) (l2NatBasis 0) := by
  rw [remk1OpY1_eq_rankOne]
  have hstar2 : star (2 : ℂ) = 2 := by simp
  simp only [star_add, star_one, lp.star_unilateralShift, star_smul, hstar2,
    star_rankOne_l2NatBasis]

private lemma star_remk1OpY1_apply_zero (η : lp (fun _ : ℕ ↦ ℂ) 2) :
    (star remk1OpY1) η 0 = 3 * η 0 + η 1 := by
  rw [star_remk1OpY1_eq]
  simp only [add_apply, one_apply_eq_self, smul_apply, lp.coeFn_add, Pi.add_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.unilateralLeftShift_apply,
    rankOne_l2NatBasis_apply, ↓reduceIte, zero_ne_one]
  ring

private lemma star_remk1OpY1_apply_one (η : lp (fun _ : ℕ ↦ ℂ) 2) :
    (star remk1OpY1) η 1 = 2 * η 0 + η 1 + η 2 := by
  rw [star_remk1OpY1_eq]
  simp only [add_apply, one_apply_eq_self, smul_apply, lp.coeFn_add, Pi.add_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.unilateralLeftShift_apply,
    rankOne_l2NatBasis_apply, ↓reduceIte, one_ne_zero]
  ring

private lemma star_remk1OpY1_apply_add_two (η : lp (fun _ : ℕ ↦ ℂ) 2) (r : ℕ) :
    (star remk1OpY1) η (r + 2) = η (r + 2) + η (r + 3) := by
  rw [star_remk1OpY1_eq]
  have h0 : r + 2 ≠ 0 := by omega
  have h1 : r + 2 ≠ 1 := by omega
  simp only [add_apply, one_apply_eq_self, smul_apply, lp.coeFn_add, Pi.add_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.unilateralLeftShift_apply,
    rankOne_l2NatBasis_apply, h0, h1, ↓reduceIte]
  ring

/-- Complete matrix-entry formula for $Y_1$ with respect to $\{e_k\}_{k \ge 0}$. -/
theorem inner_l2NatBasis_remk1OpY1 (i j : ℕ) :
    ⟪l2NatBasis i, remk1OpY1 (l2NatBasis j)⟫_ℂ =
      if i = 0 ∧ j = 0 then 3
      else if i = 0 ∧ j = 1 then 2
      else if (i = j ∧ 1 ≤ i) ∨ i = j + 1 then 1
      else 0 := by
  rw [inner_l2NatBasis_apply]
  rcases i with _ | m
  · rw [remk1OpY1_apply_zero]
    rcases j with _ | _ | r <;> simp
  · rw [remk1OpY1_apply_succ, l2NatBasis_apply, l2NatBasis_apply]
    by_cases h1 : m = j
    · subst h1; simp
    · by_cases h2 : m + 1 = j
      · subst h2; simp
      · simp [h1, h2]

@[simp] theorem inner_remk1OpY1_zero_zero :
    ⟪l2NatBasis 0, remk1OpY1 (l2NatBasis 0)⟫_ℂ = 3 := by
  rw [inner_l2NatBasis_remk1OpY1]; simp
@[simp] theorem inner_remk1OpY1_zero_one :
    ⟪l2NatBasis 0, remk1OpY1 (l2NatBasis 1)⟫_ℂ = 2 := by
  rw [inner_l2NatBasis_remk1OpY1]; simp
@[simp] theorem inner_remk1OpY1_diag_succ (k : ℕ) :
    ⟪l2NatBasis (k + 1), remk1OpY1 (l2NatBasis (k + 1))⟫_ℂ = 1 := by
  rw [inner_l2NatBasis_remk1OpY1]; simp
@[simp] theorem inner_remk1OpY1_subdiag (k : ℕ) :
    ⟪l2NatBasis (k + 1), remk1OpY1 (l2NatBasis k)⟫_ℂ = 1 := by
  rw [inner_l2NatBasis_remk1OpY1]; simp

/-- The positive element $x = y_1^* y_1 \in \mathcal{A}$ of Remark 1. -/
def remk1ElemX : IsometryStarAlgebra :=
  star remk1ElemY1 * remk1ElemY1

theorem remk1ElemX_def : remk1ElemX = star remk1ElemY1 * remk1ElemY1 := (rfl)

/-- `remk1ElemX` is self-adjoint in `IsometryStarAlgebra`. -/
theorem isSelfAdjoint_remk1ElemX : IsSelfAdjoint remk1ElemX := by
  rw [isSelfAdjoint_iff, remk1ElemX_def, star_mul, star_star]

/-- The positive operator $X = \pi_0(x) \in \mathcal{X}$ on $\ell^2(\mathbb{N}_0)$ of Remark 1. -/
def remk1OpX : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  unilateralShiftRep remk1ElemX

theorem remk1OpX_def : remk1OpX = unilateralShiftRep remk1ElemX := (rfl)

/-- Operator factorization $X = Y_1^* Y_1$ on $\ell^2(\mathbb{N}_0)$. -/
theorem remk1OpX_eq_star_mul_self : remk1OpX = star remk1OpY1 * remk1OpY1 := by
  rw [remk1OpX_def, remk1ElemX_def, map_mul, map_star, remk1OpY1_def]

/-- `remk1OpX` is nonnegative in the Loewner order on $\mathcal{B}(\ell^2(\mathbb{N}_0))$. -/
theorem remk1OpX_nonneg : 0 ≤ remk1OpX := by
  rw [remk1OpX_eq_star_mul_self, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.mul_def]
  exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.isPositive_adjoint_comp_self remk1OpY1)

/-- `remk1OpX` belongs to $\mathcal{X} = \pi_0(\mathcal{A})$. -/
theorem remk1OpX_mem_toeplitzShiftStarAlg : remk1OpX ∈ toeplitzShiftStarAlg :=
  (mem_toeplitzShiftStarAlg_iff _).mpr ⟨remk1ElemX, rfl⟩

private lemma remk1OpX_apply_zero (ξ : lp (fun _ : ℕ ↦ ℂ) 2) :
    remk1OpX ξ 0 = 10 * ξ 0 + 7 * ξ 1 := by
  rw [remk1OpX_eq_star_mul_self, mul_apply_eq_comp, star_remk1OpY1_apply_zero,
    remk1OpY1_apply_zero, remk1OpY1_apply_succ]
  ring

private lemma remk1OpX_apply_one (ξ : lp (fun _ : ℕ ↦ ℂ) 2) :
    remk1OpX ξ 1 = 7 * ξ 0 + 6 * ξ 1 + ξ 2 := by
  rw [remk1OpX_eq_star_mul_self, mul_apply_eq_comp, star_remk1OpY1_apply_one,
    remk1OpY1_apply_zero, remk1OpY1_apply_succ, remk1OpY1_apply_succ]
  ring

private lemma remk1OpX_apply_add_two (ξ : lp (fun _ : ℕ ↦ ℂ) 2) (r : ℕ) :
    remk1OpX ξ (r + 2) = ξ (r + 1) + 2 * ξ (r + 2) + ξ (r + 3) := by
  rw [remk1OpX_eq_star_mul_self, mul_apply_eq_comp, star_remk1OpY1_apply_add_two,
    remk1OpY1_apply_succ, remk1OpY1_apply_succ]
  ring

/-- Complete matrix-entry formula for $X = Y_1^* Y_1$ with respect to $\{e_k\}_{k \ge 0}$. -/
theorem inner_l2NatBasis_remk1OpX (i j : ℕ) :
    ⟪l2NatBasis i, remk1OpX (l2NatBasis j)⟫_ℂ =
      if i = 0 ∧ j = 0 then 10
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 7
      else if i = 1 ∧ j = 1 then 6
      else if i = j ∧ 2 ≤ i then 2
      else if (j = i + 1 ∧ 1 ≤ i) ∨ (i = j + 1 ∧ 1 ≤ j) then 1
      else 0 := by
  rw [inner_l2NatBasis_apply]
  rcases i with _ | _ | r
  · rw [remk1OpX_apply_zero]
    rcases j with _ | _ | s <;> simp
  · rw [remk1OpX_apply_one]
    rcases j with _ | _ | _ | s <;> simp
  · rw [remk1OpX_apply_add_two, l2NatBasis_apply, l2NatBasis_apply, l2NatBasis_apply]
    by_cases hj1 : j = r + 1
    · subst hj1; simp
    · by_cases hj2 : j = r + 2
      · subst hj2; simp
      · by_cases hj3 : j = r + 3
        · subst hj3; simp
        · have h1 : r + 1 ≠ j := Ne.symm hj1
          have h2 : r + 2 ≠ j := Ne.symm hj2
          have h3 : r + 3 ≠ j := Ne.symm hj3
          simp [hj3, h1, h2, h3]

@[simp] theorem inner_remk1OpX_zero_zero :
    ⟪l2NatBasis 0, remk1OpX (l2NatBasis 0)⟫_ℂ = 10 := by
  rw [inner_l2NatBasis_remk1OpX]; simp
@[simp] theorem inner_remk1OpX_zero_one :
    ⟪l2NatBasis 0, remk1OpX (l2NatBasis 1)⟫_ℂ = 7 := by
  rw [inner_l2NatBasis_remk1OpX]; simp
@[simp] theorem inner_remk1OpX_one_zero :
    ⟪l2NatBasis 1, remk1OpX (l2NatBasis 0)⟫_ℂ = 7 := by
  rw [inner_l2NatBasis_remk1OpX]; simp
@[simp] theorem inner_remk1OpX_one_one :
    ⟪l2NatBasis 1, remk1OpX (l2NatBasis 1)⟫_ℂ = 6 := by
  rw [inner_l2NatBasis_remk1OpX]; simp
@[simp] theorem inner_remk1OpX_diag_add_two (k : ℕ) :
    ⟪l2NatBasis (k + 2), remk1OpX (l2NatBasis (k + 2))⟫_ℂ = 2 := by
  rw [inner_l2NatBasis_remk1OpX]; simp
@[simp] theorem inner_remk1OpX_superdiag_succ (k : ℕ) :
    ⟪l2NatBasis (k + 1), remk1OpX (l2NatBasis (k + 2))⟫_ℂ = 1 := by
  rw [inner_l2NatBasis_remk1OpX]; rcases k with _ | r <;> simp
@[simp] theorem inner_remk1OpX_subdiag_succ (k : ℕ) :
    ⟪l2NatBasis (k + 2), remk1OpX (l2NatBasis (k + 1))⟫_ℂ = 1 := by
  rw [inner_l2NatBasis_remk1OpX]; rcases k with _ | r <;> simp

/-! ### 3. Row-by-Row LU Cholesky Factor $Y_2$ Escaping $\mathcal{X}$ -/

private def realDiagCLM (d : ℕ → ℝ)
    (hd : ∀ n, ‖(d n : ℂ) • ContinuousLinearMap.id ℂ ℂ‖ ≤ 4) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  lp.mapCLM 2 (fun n ↦ (d n : ℂ) • ContinuousLinearMap.id ℂ ℂ) (by norm_num) hd

@[simp]
private lemma realDiagCLM_apply (d : ℕ → ℝ) (hd) (ξ : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    realDiagCLM d hd ξ n = (d n : ℂ) * ξ n := by
  simp [realDiagCLM]

@[simp]
private lemma star_realDiagCLM (d : ℕ → ℝ) (hd) :
    star (realDiagCLM d hd) = realDiagCLM d hd := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1; ext n
  simp only [realDiagCLM_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

private def remk1Diag0 : ℕ → ℝ
  | 0 => Real.sqrt 10
  | m + 1 => Real.sqrt (((m : ℝ) + 11) / ((m : ℝ) + 10))

private def remk1Diag1 : ℕ → ℝ
  | 0 => 7 / Real.sqrt 10
  | m + 1 => Real.sqrt (((m : ℝ) + 10) / ((m : ℝ) + 11))

private lemma norm_remk1Diag0_le (n : ℕ) :
    ‖(remk1Diag0 n : ℂ) • ContinuousLinearMap.id ℂ ℂ‖ ≤ 4 := by
  rw [norm_smul]
  have hid : ‖ContinuousLinearMap.id ℂ ℂ‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h4 : ‖(remk1Diag0 n : ℂ)‖ ≤ 4 := by
    rcases n with _ | m
    · simp only [remk1Diag0, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    · simp only [remk1Diag0, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      rw [div_le_iff₀ (by positivity)]; linarith
  nlinarith [norm_nonneg (remk1Diag0 n : ℂ), norm_nonneg (ContinuousLinearMap.id ℂ ℂ)]

private lemma norm_remk1Diag1_le (n : ℕ) :
    ‖(remk1Diag1 n : ℂ) • ContinuousLinearMap.id ℂ ℂ‖ ≤ 4 := by
  rw [norm_smul]
  have hid : ‖ContinuousLinearMap.id ℂ ℂ‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h4 : ‖(remk1Diag1 n : ℂ)‖ ≤ 4 := by
    rcases n with _ | m
    · have h0 : 0 ≤ (7 : ℝ) / Real.sqrt 10 := by positivity
      simp only [remk1Diag1, Complex.norm_real, Real.norm_of_nonneg h0]
      have h3 : (3 : ℝ) ≤ Real.sqrt 10 := Real.le_sqrt_of_sq_le (by norm_num)
      rw [div_le_iff₀ (by positivity)]; linarith
    · simp only [remk1Diag1, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      rw [div_le_iff₀ (by positivity)]; linarith
  nlinarith [norm_nonneg (remk1Diag1 n : ℂ), norm_nonneg (ContinuousLinearMap.id ℂ ℂ)]

/-- The bounded row-by-row LU Cholesky operator $Y_2 \in \mathcal{B}(\ell^2(\mathbb{N}_0))$ of
Section 3, Remark 1. -/
def remk1OpY2 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  realDiagCLM remk1Diag0 norm_remk1Diag0_le +
    realDiagCLM remk1Diag1 norm_remk1Diag1_le * lp.unilateralLeftShift

/-- Coordinate formula for `remk1OpY2` on $\ell^2(\mathbb{N}_0)$. -/
theorem remk1OpY2_def (ξ : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    remk1OpY2 ξ n =
      match n with
      | 0 => (Real.sqrt 10 : ℂ) * ξ 0 + ((7 / Real.sqrt 10 : ℝ) : ℂ) * ξ 1
      | m + 1 =>
          (Real.sqrt (((m : ℝ) + 11) / ((m : ℝ) + 10)) : ℂ) * ξ (m + 1) +
            (Real.sqrt (((m : ℝ) + 10) / ((m : ℝ) + 11)) : ℂ) * ξ (m + 2) := by
  rcases n with _ | m <;> simp [remk1OpY2, mul_apply_eq_comp, remk1Diag0, remk1Diag1]

@[simp, grind =]
theorem remk1OpY2_apply_zero (ξ : lp (fun _ : ℕ ↦ ℂ) 2) :
    remk1OpY2 ξ 0 = (Real.sqrt 10 : ℂ) * ξ 0 + ((7 / Real.sqrt 10 : ℝ) : ℂ) * ξ 1 :=
  remk1OpY2_def ξ 0

@[simp, grind =]
theorem remk1OpY2_apply_succ (ξ : lp (fun _ : ℕ ↦ ℂ) 2) (m : ℕ) :
    remk1OpY2 ξ (m + 1) =
      (Real.sqrt (((m : ℝ) + 11) / ((m : ℝ) + 10)) : ℂ) * ξ (m + 1) +
        (Real.sqrt (((m : ℝ) + 10) / ((m : ℝ) + 11)) : ℂ) * ξ (m + 2) :=
  remk1OpY2_def ξ (m + 1)

private lemma star_remk1OpY2_eq :
    star remk1OpY2 =
      realDiagCLM remk1Diag0 norm_remk1Diag0_le +
        lp.unilateralShift * realDiagCLM remk1Diag1 norm_remk1Diag1_le := by
  rw [remk1OpY2, star_add, star_mul, star_realDiagCLM, star_realDiagCLM,
    lp.star_unilateralLeftShift]

private lemma star_remk1OpY2_apply_zero (η : lp (fun _ : ℕ ↦ ℂ) 2) :
    (star remk1OpY2) η 0 = (Real.sqrt 10 : ℂ) * η 0 := by
  rw [star_remk1OpY2_eq]
  simp [mul_apply_eq_comp, remk1Diag0]

private lemma star_remk1OpY2_apply_succ (η : lp (fun _ : ℕ ↦ ℂ) 2) (m : ℕ) :
    (star remk1OpY2) η (m + 1) =
      (remk1Diag0 (m + 1) : ℂ) * η (m + 1) + (remk1Diag1 m : ℂ) * η m := by
  rw [star_remk1OpY2_eq]
  simp [mul_apply_eq_comp]

/-- Complete matrix-entry formula for $Y_2$ with respect to $\{e_k\}_{k \ge 0}$. -/
theorem inner_l2NatBasis_remk1OpY2 (i j : ℕ) :
    ⟪l2NatBasis i, remk1OpY2 (l2NatBasis j)⟫_ℂ =
      if i = 0 ∧ j = 0 then (Real.sqrt 10 : ℂ)
      else if i = 0 ∧ j = 1 then ((7 / Real.sqrt 10 : ℝ) : ℂ)
      else if i = j ∧ 1 ≤ i then (Real.sqrt (((i : ℝ) + 10) / ((i : ℝ) + 9)) : ℂ)
      else if j = i + 1 ∧ 1 ≤ i then (Real.sqrt (((i : ℝ) + 9) / ((i : ℝ) + 10)) : ℂ)
      else 0 := by
  rw [inner_l2NatBasis_apply]
  rcases i with _ | m
  · rw [remk1OpY2_apply_zero]
    rcases j with _ | _ | r <;> simp
  · rw [remk1OpY2_apply_succ, l2NatBasis_apply, l2NatBasis_apply]
    by_cases hj1 : j = m + 1
    · subst hj1
      have hne : m + 2 ≠ m + 1 := by omega
      simp only [hne, ↓reduceIte, mul_one, mul_zero, add_zero, Nat.succ_ne_zero, false_and,
        Nat.le_add_left, and_self]
      push_cast; ring_nf
    · by_cases hj2 : j = m + 2
      · subst hj2
        have hne : m + 1 ≠ m + 2 := by omega
        simp only [hne, ↓reduceIte, mul_zero, mul_one, zero_add, Nat.succ_ne_zero, false_and,
          Nat.le_add_left, and_self]
        push_cast; ring_nf
      · have h1 : m + 1 ≠ j := Ne.symm hj1
        have h2 : m + 2 ≠ j := Ne.symm hj2
        simp [hj2, h1, h2]

@[simp] theorem inner_remk1OpY2_zero_zero :
    ⟪l2NatBasis 0, remk1OpY2 (l2NatBasis 0)⟫_ℂ = (Real.sqrt 10 : ℂ) := by
  rw [inner_l2NatBasis_remk1OpY2]; simp
@[simp] theorem inner_remk1OpY2_zero_one :
    ⟪l2NatBasis 0, remk1OpY2 (l2NatBasis 1)⟫_ℂ = ((7 / Real.sqrt 10 : ℝ) : ℂ) := by
  rw [inner_l2NatBasis_remk1OpY2]; simp
@[simp] theorem inner_remk1OpY2_diag_succ (m : ℕ) :
    ⟪l2NatBasis (m + 1), remk1OpY2 (l2NatBasis (m + 1))⟫_ℂ =
      (Real.sqrt (((m : ℝ) + 11) / ((m : ℝ) + 10)) : ℂ) := by
  rw [inner_l2NatBasis_remk1OpY2]
  simp only [Nat.succ_ne_zero, false_and, ↓reduceIte, Nat.le_add_left, and_self]
  push_cast; ring_nf
@[simp] theorem inner_remk1OpY2_superdiag_succ (m : ℕ) :
    ⟪l2NatBasis (m + 1), remk1OpY2 (l2NatBasis (m + 2))⟫_ℂ =
      (Real.sqrt (((m : ℝ) + 10) / ((m : ℝ) + 11)) : ℂ) := by
  rw [inner_l2NatBasis_remk1OpY2]
  have hne : m + 1 ≠ m + 2 := by omega
  simp only [Nat.succ_ne_zero, false_and, hne, ↓reduceIte, Nat.le_add_left, and_self]
  push_cast; ring_nf

/-- `remk1OpY2` is upper-triangular with respect to $\{e_k\}_{k \ge 0}$. -/
theorem isUpperTriangularSeqOp_remk1OpY2 : IsUpperTriangularSeqOp remk1OpY2 := by
  intro i j hij
  rw [inner_l2NatBasis_remk1OpY2]
  have hc1 : ¬(i = 0 ∧ j = 0) := by omega
  have hc2 : ¬(i = 0 ∧ j = 1) := by omega
  have hc3 : ¬(i = j ∧ 1 ≤ i) := by omega
  have hc4 : ¬(j = i + 1 ∧ 1 ≤ i) := by omega
  simp [hc1, hc2, hc3, hc4]

/-- Row-by-row LU Cholesky factorization $Y_2^* Y_2 = X$ on $\ell^2(\mathbb{N}_0)$. -/
theorem star_remk1OpY2_mul_self : star remk1OpY2 * remk1OpY2 = remk1OpX := by
  ext ξ (_ | _ | r)
  · rw [mul_apply_eq_comp, star_remk1OpY2_apply_zero, remk1OpY2_apply_zero, remk1OpX_apply_zero]
    have h10 : ((Real.sqrt 10 : ℝ) : ℂ) * (Real.sqrt 10 : ℂ) = 10 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 10)
    have h7 : ((Real.sqrt 10 : ℝ) : ℂ) * ((7 / Real.sqrt 10 : ℝ) : ℂ) = 7 := by
      exact_mod_cast mul_div_cancel₀ 7 (Real.sqrt_ne_zero'.mpr (by norm_num))
    linear_combination h10 * ξ 0 + h7 * ξ 1
  · rw [mul_apply_eq_comp, star_remk1OpY2_apply_succ, remk1OpY2_apply_zero,
      remk1OpY2_apply_succ, remk1OpX_apply_one]
    simp only [Nat.zero_add, Nat.cast_zero]
    have h7 : (remk1Diag1 0 : ℂ) * (Real.sqrt 10 : ℂ) = 7 := by
      dsimp [remk1Diag1]
      exact_mod_cast div_mul_cancel₀ 7 (Real.sqrt_ne_zero'.mpr (by norm_num))
    have h6 : (remk1Diag0 1 : ℂ) * (Real.sqrt (((0 : ℝ) + 11) / ((0 : ℝ) + 10)) : ℂ) +
        (remk1Diag1 0 : ℂ) * ((7 / Real.sqrt 10 : ℝ) : ℂ) = 6 := by
      dsimp [remk1Diag0, remk1Diag1]
      have h_re : Real.sqrt ((0 + 11) / (0 + 10)) * Real.sqrt ((0 + 11) / (0 + 10)) +
          7 / Real.sqrt 10 * (7 / Real.sqrt 10) = 6 := by
        rw [Real.mul_self_sqrt (by norm_num), div_mul_div_comm,
          Real.mul_self_sqrt (by norm_num)]
        norm_num
      exact_mod_cast h_re
    have h1 : (remk1Diag0 1 : ℂ) * (Real.sqrt (((0 : ℝ) + 10) / ((0 : ℝ) + 11)) : ℂ) = 1 := by
      dsimp [remk1Diag0]
      have h_re : Real.sqrt ((0 + 11) / (0 + 10)) * Real.sqrt ((0 + 10) / (0 + 11)) = 1 := by
        rw [← Real.sqrt_mul (by norm_num)]; norm_num
      exact_mod_cast h_re
    linear_combination h7 * ξ 0 + h6 * ξ 1 + h1 * ξ 2
  · rw [mul_apply_eq_comp, star_remk1OpY2_apply_succ, remk1OpY2_apply_succ,
      remk1OpY2_apply_succ, remk1OpX_apply_add_two]
    have h_prev : (remk1Diag1 (r + 1) : ℂ) *
        (Real.sqrt (((r : ℝ) + 11) / ((r : ℝ) + 10)) : ℂ) = 1 := by
      dsimp [remk1Diag1]
      have h_re : Real.sqrt (((r : ℝ) + 10) / ((r : ℝ) + 11)) *
          Real.sqrt (((r : ℝ) + 11) / ((r : ℝ) + 10)) = 1 := by
        rw [← Real.sqrt_mul (by positivity)]
        have hm : (((r : ℝ) + 10) / ((r : ℝ) + 11)) * (((r : ℝ) + 11) / ((r : ℝ) + 10)) = 1 := by
          field_simp
        rw [hm, Real.sqrt_one]
      exact_mod_cast h_re
    have h_mid : (remk1Diag0 (r + 2) : ℂ) *
          (Real.sqrt ((((r + 1 : ℕ) : ℝ) + 11) / (((r + 1 : ℕ) : ℝ) + 10)) : ℂ) +
        (remk1Diag1 (r + 1) : ℂ) *
          (Real.sqrt (((r : ℝ) + 10) / ((r : ℝ) + 11)) : ℂ) = 2 := by
      dsimp [remk1Diag0, remk1Diag1]
      have h_re : Real.sqrt ((((r + 1 : ℕ) : ℝ) + 11) / (((r + 1 : ℕ) : ℝ) + 10)) *
            Real.sqrt ((((r + 1 : ℕ) : ℝ) + 11) / (((r + 1 : ℕ) : ℝ) + 10)) +
          Real.sqrt (((r : ℝ) + 10) / ((r : ℝ) + 11)) *
            Real.sqrt (((r : ℝ) + 10) / ((r : ℝ) + 11)) = 2 := by
        rw [Real.mul_self_sqrt (by positivity), Real.mul_self_sqrt (by positivity)]
        push_cast; field_simp; ring
      exact_mod_cast h_re
    have h_next : (remk1Diag0 (r + 2) : ℂ) *
        (Real.sqrt ((((r + 1 : ℕ) : ℝ) + 10) / (((r + 1 : ℕ) : ℝ) + 11)) : ℂ) = 1 := by
      dsimp [remk1Diag0]
      have h_re : Real.sqrt ((((r + 1 : ℕ) : ℝ) + 11) / (((r + 1 : ℕ) : ℝ) + 10)) *
          Real.sqrt ((((r + 1 : ℕ) : ℝ) + 10) / (((r + 1 : ℕ) : ℝ) + 11)) = 1 := by
        rw [← Real.sqrt_mul (by positivity)]
        have hm : ((((r + 1 : ℕ) : ℝ) + 11) / (((r + 1 : ℕ) : ℝ) + 10)) *
            ((((r + 1 : ℕ) : ℝ) + 10) / (((r + 1 : ℕ) : ℝ) + 11)) = 1 := by
          field_simp
        rw [hm, Real.sqrt_one]
      exact_mod_cast h_re
    linear_combination h_prev * ξ (r + 1) + h_mid * ξ (r + 2) + h_next * ξ (r + 3)

/-- **Main obstruction of Remark 1**: the row-by-row LU Cholesky factor $Y_2$ does not belong to
the unilateral-shift $*$-algebra $\mathcal{X} = \pi_0(\mathcal{A})$. -/
theorem remk1OpY2_notMem_toeplitzShiftStarAlg : remk1OpY2 ∉ toeplitzShiftStarAlg := by
  intro hmem
  obtain ⟨M, c, hc⟩ := eventually_diag_const_of_mem_toeplitzShiftStarAlg hmem
  have h1 := hc (M + 1) (by omega)
  have h2 := hc (M + 1 + 1) (by omega)
  rw [inner_remk1OpY2_diag_succ, ← h2, inner_remk1OpY2_diag_succ] at h1
  have hre : Real.sqrt (((M : ℝ) + 11) / ((M : ℝ) + 10)) =
      Real.sqrt ((((M + 1 : ℕ) : ℝ) + 11) / (((M + 1 : ℕ) : ℝ) + 10)) :=
    Complex.ofReal_inj.mp h1
  have hsq : (((M : ℝ) + 11) / ((M : ℝ) + 10)) =
      ((((M + 1 : ℕ) : ℝ) + 11) / (((M + 1 : ℕ) : ℝ) + 10)) := by
    have hs := congrArg (fun x : ℝ ↦ x ^ 2) hre
    simpa only [Real.sq_sqrt (by positivity : 0 ≤ (((M : ℝ) + 11) / ((M : ℝ) + 10))),
      Real.sq_sqrt (by positivity : 0 ≤ ((((M + 1 : ℕ) : ℝ) + 11) / (((M + 1 : ℕ) : ℝ) + 10)))]
      using hs
  have hd1 : ((M : ℝ) + 10) ≠ 0 := by positivity
  have hd2 : (((M + 1 : ℕ) : ℝ) + 10) ≠ 0 := by positivity
  rw [div_eq_div_iff hd1 hd2] at hsq
  push_cast at hsq
  linarith

/-! ### 4. Lower-Triangular UL Cholesky Factor $Y = \pi_0(y) \in \mathcal{X}$ -/

/-- The algebraic UL Cholesky factor $y \in \mathcal{A}$ of Section 3, Remark 1. -/
def remk1ElemY : IsometryStarAlgebra :=
  1 + isometryGen +
    ((1 / Real.sqrt 5 - 1 : ℝ) : ℂ) • (1 - isometryGen * star isometryGen) +
    ((7 / Real.sqrt 5 - 1 : ℝ) : ℂ) • (isometryGen * (1 - isometryGen * star isometryGen)) +
    ((Real.sqrt 5 - 1 : ℝ) : ℂ) •
      (isometryGen * (1 - isometryGen * star isometryGen) * star isometryGen)

theorem remk1ElemY_def :
    remk1ElemY =
      1 + isometryGen +
        ((1 / Real.sqrt 5 - 1 : ℝ) : ℂ) • (1 - isometryGen * star isometryGen) +
        ((7 / Real.sqrt 5 - 1 : ℝ) : ℂ) • (isometryGen * (1 - isometryGen * star isometryGen)) +
        ((Real.sqrt 5 - 1 : ℝ) : ℂ) •
          (isometryGen * (1 - isometryGen * star isometryGen) * star isometryGen) := (rfl)

/-- The lower-triangular UL Cholesky operator $Y = \pi_0(y) \in \mathcal{X}$ of Remark 1. -/
def remk1OpY : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  unilateralShiftRep remk1ElemY

theorem remk1OpY_def : remk1OpY = unilateralShiftRep remk1ElemY := (rfl)

/-- `remk1OpY` belongs to $\mathcal{X} = \pi_0(\mathcal{A})$. -/
theorem remk1OpY_mem_toeplitzShiftStarAlg : remk1OpY ∈ toeplitzShiftStarAlg :=
  (mem_toeplitzShiftStarAlg_iff _).mpr ⟨remk1ElemY, rfl⟩

private lemma remk1OpY_eq_rankOne :
    remk1OpY =
      1 + lp.unilateralShift +
        ((1 / Real.sqrt 5 - 1 : ℝ) : ℂ) •
          InnerProductSpace.rankOne ℂ (l2NatBasis 0) (l2NatBasis 0) +
        ((7 / Real.sqrt 5 - 1 : ℝ) : ℂ) •
          InnerProductSpace.rankOne ℂ (l2NatBasis 1) (l2NatBasis 0) +
        ((Real.sqrt 5 - 1 : ℝ) : ℂ) •
          InnerProductSpace.rankOne ℂ (l2NatBasis 1) (l2NatBasis 1) := by
  have h00 := unilateralShiftRep_matrixUnit 0 0
  have h10 := unilateralShiftRep_matrixUnit 1 0
  have h11 := unilateralShiftRep_matrixUnit 1 1
  simp only [pow_zero, pow_one, one_mul, mul_one] at h00 h10 h11
  rw [remk1OpY_def, remk1ElemY_def]
  simp only [map_add, map_one, map_smul, unilateralShiftRep_isometryGen, h00, h10, h11]

private lemma remk1OpY_apply_zero (ξ : lp (fun _ : ℕ ↦ ℂ) 2) :
    remk1OpY ξ 0 = ((1 / Real.sqrt 5 : ℝ) : ℂ) * ξ 0 := by
  rw [remk1OpY_eq_rankOne]
  simp only [add_apply, one_apply_eq_self, smul_apply, lp.coeFn_add, Pi.add_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.unilateralShift_apply_zero,
    rankOne_l2NatBasis_apply, ↓reduceIte, zero_ne_one]
  push_cast; ring

private lemma remk1OpY_apply_one (ξ : lp (fun _ : ℕ ↦ ℂ) 2) :
    remk1OpY ξ 1 = ((7 / Real.sqrt 5 : ℝ) : ℂ) * ξ 0 + (Real.sqrt 5 : ℂ) * ξ 1 := by
  rw [remk1OpY_eq_rankOne]
  simp only [add_apply, one_apply_eq_self, smul_apply, lp.coeFn_add, Pi.add_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.unilateralShift_apply_succ,
    rankOne_l2NatBasis_apply, ↓reduceIte, one_ne_zero]
  push_cast; ring

private lemma remk1OpY_apply_add_two (ξ : lp (fun _ : ℕ ↦ ℂ) 2) (r : ℕ) :
    remk1OpY ξ (r + 2) = ξ (r + 1) + ξ (r + 2) := by
  rw [remk1OpY_eq_rankOne]
  have h0 : r + 2 ≠ 0 := by omega
  have h1 : r + 2 ≠ 1 := by omega
  simp only [add_apply, one_apply_eq_self, smul_apply, lp.coeFn_add, Pi.add_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.unilateralShift_apply_succ,
    rankOne_l2NatBasis_apply, h0, h1, ↓reduceIte]
  ring

private lemma star_remk1OpY_eq :
    star remk1OpY =
      1 + lp.unilateralLeftShift +
        ((1 / Real.sqrt 5 - 1 : ℝ) : ℂ) •
          InnerProductSpace.rankOne ℂ (l2NatBasis 0) (l2NatBasis 0) +
        ((7 / Real.sqrt 5 - 1 : ℝ) : ℂ) •
          InnerProductSpace.rankOne ℂ (l2NatBasis 0) (l2NatBasis 1) +
        ((Real.sqrt 5 - 1 : ℝ) : ℂ) •
          InnerProductSpace.rankOne ℂ (l2NatBasis 1) (l2NatBasis 1) := by
  rw [remk1OpY_eq_rankOne]
  have hs (a : ℝ) : star (a : ℂ) = (a : ℂ) := by simp [RCLike.star_def]
  simp only [star_add, star_one, lp.star_unilateralShift, star_smul, hs, star_rankOne_l2NatBasis]

private lemma star_remk1OpY_apply_zero (η : lp (fun _ : ℕ ↦ ℂ) 2) :
    (star remk1OpY) η 0 =
      ((1 / Real.sqrt 5 : ℝ) : ℂ) * η 0 + ((7 / Real.sqrt 5 : ℝ) : ℂ) * η 1 := by
  rw [star_remk1OpY_eq]
  simp only [add_apply, one_apply_eq_self, smul_apply, lp.coeFn_add, Pi.add_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.unilateralLeftShift_apply,
    rankOne_l2NatBasis_apply, ↓reduceIte, zero_ne_one]
  push_cast; ring

private lemma star_remk1OpY_apply_one (η : lp (fun _ : ℕ ↦ ℂ) 2) :
    (star remk1OpY) η 1 = (Real.sqrt 5 : ℂ) * η 1 + η 2 := by
  rw [star_remk1OpY_eq]
  simp only [add_apply, one_apply_eq_self, smul_apply, lp.coeFn_add, Pi.add_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.unilateralLeftShift_apply,
    rankOne_l2NatBasis_apply, ↓reduceIte, one_ne_zero]
  push_cast; ring

private lemma star_remk1OpY_apply_add_two (η : lp (fun _ : ℕ ↦ ℂ) 2) (r : ℕ) :
    (star remk1OpY) η (r + 2) = η (r + 2) + η (r + 3) := by
  rw [star_remk1OpY_eq]
  have h0 : r + 2 ≠ 0 := by omega
  have h1 : r + 2 ≠ 1 := by omega
  simp only [add_apply, one_apply_eq_self, smul_apply, lp.coeFn_add, Pi.add_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.unilateralLeftShift_apply,
    rankOne_l2NatBasis_apply, h0, h1, ↓reduceIte]
  ring

/-- Complete matrix-entry formula for $Y$ with respect to $\{e_k\}_{k \ge 0}$. -/
theorem inner_l2NatBasis_remk1OpY (i j : ℕ) :
    ⟪l2NatBasis i, remk1OpY (l2NatBasis j)⟫_ℂ =
      if i = 0 ∧ j = 0 then ((1 / Real.sqrt 5 : ℝ) : ℂ)
      else if i = 1 ∧ j = 0 then ((7 / Real.sqrt 5 : ℝ) : ℂ)
      else if i = 1 ∧ j = 1 then (Real.sqrt 5 : ℂ)
      else if (i = j ∧ 2 ≤ i) ∨ (i = j + 1 ∧ 1 ≤ j) then 1
      else 0 := by
  rw [inner_l2NatBasis_apply]
  rcases i with _ | _ | r
  · rw [remk1OpY_apply_zero]
    rcases j with _ | s <;> simp
  · rw [remk1OpY_apply_one]
    rcases j with _ | _ | s <;> simp
  · rw [remk1OpY_apply_add_two, l2NatBasis_apply, l2NatBasis_apply]
    by_cases hj1 : j = r + 1
    · subst hj1; simp
    · by_cases hj2 : j = r + 2
      · subst hj2; simp
      · have h1 : r + 1 ≠ j := Ne.symm hj1
        have h2 : r + 2 ≠ j := Ne.symm hj2
        simp [h1, h2]

@[simp] theorem inner_remk1OpY_zero_zero :
    ⟪l2NatBasis 0, remk1OpY (l2NatBasis 0)⟫_ℂ = ((1 / Real.sqrt 5 : ℝ) : ℂ) := by
  rw [inner_l2NatBasis_remk1OpY]; simp
@[simp] theorem inner_remk1OpY_one_zero :
    ⟪l2NatBasis 1, remk1OpY (l2NatBasis 0)⟫_ℂ = ((7 / Real.sqrt 5 : ℝ) : ℂ) := by
  rw [inner_l2NatBasis_remk1OpY]; simp
@[simp] theorem inner_remk1OpY_one_one :
    ⟪l2NatBasis 1, remk1OpY (l2NatBasis 1)⟫_ℂ = (Real.sqrt 5 : ℂ) := by
  rw [inner_l2NatBasis_remk1OpY]; simp
@[simp] theorem inner_remk1OpY_diag_add_two (k : ℕ) :
    ⟪l2NatBasis (k + 2), remk1OpY (l2NatBasis (k + 2))⟫_ℂ = 1 := by
  rw [inner_l2NatBasis_remk1OpY]; simp
@[simp] theorem inner_remk1OpY_subdiag_succ (k : ℕ) :
    ⟪l2NatBasis (k + 2), remk1OpY (l2NatBasis (k + 1))⟫_ℂ = 1 := by
  rw [inner_l2NatBasis_remk1OpY]; rcases k with _ | r <;> simp

/-- `remk1OpY` is lower-triangular with respect to $\{e_k\}_{k \ge 0}$. -/
theorem isLowerTriangularSeqOp_remk1OpY : IsLowerTriangularSeqOp remk1OpY := by
  rw [isLowerTriangularSeqOp_iff]; intro i j hij
  rw [inner_l2NatBasis_remk1OpY]
  have hc1 : ¬(i = 0 ∧ j = 0) := by omega
  have hc2 : ¬(i = 1 ∧ j = 0) := by omega
  have hc3 : ¬(i = 1 ∧ j = 1) := by omega
  have hc4 : ¬((i = j ∧ 2 ≤ i) ∨ (i = j + 1 ∧ 1 ≤ j)) := by omega
  simp [hc1, hc2, hc3, hc4]

/-- UL Cholesky operator factorization $Y^* Y = X$ inside $\mathcal{X}$. -/
theorem star_remk1OpY_mul_self : star remk1OpY * remk1OpY = remk1OpX := by
  ext ξ (_ | _ | r)
  · rw [mul_apply_eq_comp, star_remk1OpY_apply_zero, remk1OpY_apply_zero, remk1OpY_apply_one,
      remk1OpX_apply_zero]
    have h10 : ((1 / Real.sqrt 5 : ℝ) : ℂ) * ((1 / Real.sqrt 5 : ℝ) : ℂ) +
        ((7 / Real.sqrt 5 : ℝ) : ℂ) * ((7 / Real.sqrt 5 : ℝ) : ℂ) = 10 := by
      have h_re : 1 / Real.sqrt 5 * (1 / Real.sqrt 5) + 7 / Real.sqrt 5 * (7 / Real.sqrt 5) =
          10 := by
        rw [div_mul_div_comm, div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
        norm_num
      exact_mod_cast h_re
    have h7 : ((7 / Real.sqrt 5 : ℝ) : ℂ) * (Real.sqrt 5 : ℂ) = 7 := by
      exact_mod_cast div_mul_cancel₀ 7 (Real.sqrt_ne_zero'.mpr (by norm_num))
    linear_combination h10 * ξ 0 + h7 * ξ 1
  · rw [mul_apply_eq_comp, star_remk1OpY_apply_one, remk1OpY_apply_one,
      remk1OpY_apply_add_two, remk1OpX_apply_one]
    have h7 : ((Real.sqrt 5 : ℝ) : ℂ) * ((7 / Real.sqrt 5 : ℝ) : ℂ) = 7 := by
      exact_mod_cast mul_div_cancel₀ 7 (Real.sqrt_ne_zero'.mpr (by norm_num))
    have h6 : ((Real.sqrt 5 : ℝ) : ℂ) * (Real.sqrt 5 : ℂ) + 1 = 6 := by
      have h_re : Real.sqrt 5 * Real.sqrt 5 + 1 = 6 := by
        rw [Real.mul_self_sqrt (by norm_num)]; norm_num
      exact_mod_cast h_re
    linear_combination h7 * ξ 0 + h6 * ξ 1
  · rw [mul_apply_eq_comp, star_remk1OpY_apply_add_two, remk1OpY_apply_add_two,
      remk1OpY_apply_add_two, remk1OpX_apply_add_two]
    ring

/-- Algebraic Fejér–Riesz factorization $y^* y = x$ in `IsometryStarAlgebra` with lower-triangular
shift image $\pi_0(y) = Y$. -/
theorem star_remk1ElemY_mul_self : star remk1ElemY * remk1ElemY = remk1ElemX := by
  apply unilateralShiftRep_injective
  rw [map_mul, map_star, ← remk1OpY_def, ← remk1OpX_def, star_remk1OpY_mul_self]

/-- **Section 3, Remark 1 summary**: for $X = \pi_0(x) \ge 0$ in $\mathcal{X}$, the row-by-row LU
Cholesky factor $Y_2$ satisfies $Y_2^* Y_2 = X$ with $Y_2 \notin \mathcal{X}$, whereas the UL
Cholesky factor $y \in \mathcal{A}$ satisfies $y^* y = x$ with $\pi_0(y) \in \mathcal{X}$
lower-triangular. -/
theorem remk1_cholesky_comparison :
    0 ≤ remk1OpX ∧ remk1OpX ∈ toeplitzShiftStarAlg ∧
      (IsUpperTriangularSeqOp remk1OpY2 ∧ star remk1OpY2 * remk1OpY2 = remk1OpX ∧
        remk1OpY2 ∉ toeplitzShiftStarAlg) ∧
      (IsLowerTriangularSeqOp (unilateralShiftRep remk1ElemY) ∧
        star remk1ElemY * remk1ElemY = remk1ElemX) :=
  ⟨remk1OpX_nonneg, remk1OpX_mem_toeplitzShiftStarAlg,
    ⟨isUpperTriangularSeqOp_remk1OpY2, star_remk1OpY2_mul_self,
      remk1OpY2_notMem_toeplitzShiftStarAlg⟩,
    ⟨isLowerTriangularSeqOp_remk1OpY, star_remk1ElemY_mul_self⟩⟩

end Papers.arxiv_0908_3805

end
