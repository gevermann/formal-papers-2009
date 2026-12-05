module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewout van den Berg, Michael P. Friedlander,
   "Joint-sparse recovery from multiple measurements", arXiv:0904.2051 (v1),
   https://arxiv.org/abs/0904.2051v1, DOI: https://doi.org/10.1109/TIT.2010.2043876. Original
   paper copyright (c) 2009 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HadamardProduct
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_0904_2051.SumOfRowNorms

import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $\ell_{1,2}$ Matrix Duality, KKT Optimality, and Sufficient Recovery Conditions

Formalizes Subsection 3.1.1 of Ewout van den Berg and
Michael P. Friedlander, *Joint-sparse recovery from multiple measurements* (`arXiv:0904.2051v1`),
built on canonical `Mathlib` and `PaperLib` carriers (`Matrix.rowL2L1Norm`,
`Matrix.maxRowEuclideanNorm`, `Matrix.nonzeroRowFinset`, `Matrix.row`, `Matrix.col`, and
`Matrix.frobeniusSeminormedAddCommGroup`):

1. **The $\ell_{1,2}$ mixed norm and problem formulation (`\label{Eq:L12}`,
   `vdBergFriedlander09.tex:481–485`)**:
   - `l12Norm X := Matrix.rowL2L1Norm X` (`l12Norm_eq_sumOfRowNorms`), `IsL12Minimizer`,
     `UniqueL12Recovery`, and `UniformL12RecoveryOn`.
2. **Trace inner product, Lagrangian, Fenchel conjugate, and dual problem
   (`\label{Eq:LagrangeL12}`, `vdBergFriedlander09.tex:513–570`)**:
   - `matrixInner V W := (Vᵀ * W).trace` (linked to `Matrix.frobeniusSeminormedAddCommGroup` via
     `matrixInner_self_eq_frobenius_sq`), `l12Lagrangian`, and `l12Lagrangian_eq_matrixInner_sub`.
   - `IsL12DualFeasible A Y := Matrix.maxRowEuclideanNorm (Aᵀ * Y) ≤ 1`, characterized row-wise
     via `isL12DualFeasible_iff_forall_row` and via the Fenchel conjugate bound
     `isL12DualFeasible_iff_forall_matrixInner_le`.
   - Rowwise subdifferential `l12RowSubdiff` and weak duality
     `matrixInner_le_l12Norm_of_isL12DualFeasible`.
3. **Necessary and sufficient primal-dual optimality conditions and Theorem 3.3
   (`\label{Eq:NSCL12}`, `vdBergFriedlander09.tex:570–628`)**:
   - `IsL12PrimalDualOptimal`, `isL12PrimalDualOptimal_iff_mem_l12RowSubdiff`, and
     `isL12Minimizer_iff_exists_primalDualOptimal` (`\label{Eq:NSCL12a}`–`\label{Eq:NSCL12c}`).
   - **Theorem 3.3** (`uniqueL12Recovery_of_suffCond`, `\label{Eq:SuffL12a}`–`\label{Eq:SuffL12d}`):
     sufficient conditions for $X \in \mathbb{R}^{n \times r}$ to be the unique minimizer of
     `\eqref{Eq:L12}`.

## Main declarations

- `Papers.arxiv_0904_2051.l12Norm`, `Papers.arxiv_0904_2051.l12Norm_eq_sumOfRowNorms`,
  `Papers.arxiv_0904_2051.IsL12Minimizer`, `Papers.arxiv_0904_2051.UniqueL12Recovery`,
  `Papers.arxiv_0904_2051.UniformL12RecoveryOn`
- `Papers.arxiv_0904_2051.matrixInner`, `Papers.arxiv_0904_2051.l12Lagrangian`,
  `Papers.arxiv_0904_2051.l12Lagrangian_eq_matrixInner_sub`,
  `Papers.arxiv_0904_2051.l12RowSubdiff`, `Papers.arxiv_0904_2051.IsL12DualFeasible`,
  `Papers.arxiv_0904_2051.isL12DualFeasible_iff_forall_matrixInner_le`
- `Papers.arxiv_0904_2051.IsL12PrimalDualOptimal`,
  `Papers.arxiv_0904_2051.isL12PrimalDualOptimal_iff_mem_l12RowSubdiff`,
  `Papers.arxiv_0904_2051.isL12Minimizer_iff_exists_primalDualOptimal`,
  `Papers.arxiv_0904_2051.uniqueL12Recovery_of_suffCond`

## Source correspondence

- `\label{Eq:L12}` (`vdBergFriedlander09.tex:481–485`):
  `l12Norm`, `l12Norm_eq_sumOfRowNorms`, `IsL12Minimizer`, `UniqueL12Recovery`,
  `UniformL12RecoveryOn`.
- `\label{Sec:OptimalityL12}`, `\label{Eq:L12MatrixDual}` (`vdBergFriedlander09.tex:503–570`):
  `matrixInner`, `matrixInner_self_eq_frobenius_sq`, `l12Lagrangian`,
  `l12Lagrangian_eq_matrixInner_sub`, `l12RowSubdiff`, `IsL12DualFeasible`,
  `isL12DualFeasible_iff_forall_row`, `isL12DualFeasible_iff_forall_matrixInner_le`,
  `matrixInner_le_l12Norm_of_isL12DualFeasible`.
- `\label{Eq:NSCL12}`, `\label{Eq:NSCL12c}`
  (`vdBergFriedlander09.tex:570–589`):
  `IsL12PrimalDualOptimal`, `isL12PrimalDualOptimal_iff_mem_l12RowSubdiff`,
  `isL12Minimizer_iff_exists_primalDualOptimal`.
- `\label{Eq:SuffL12}`,
  `\label{Eq:SuffL12d}` (`vdBergFriedlander09.tex:591–628`):
  `uniqueL12Recovery_of_suffCond`.

## Formalization Notes

None in Subsection 3.1.1.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_0904_2051

section L12DualityAndOptimality

variable {m n r : ℕ}

/-- The $\ell_{1,2}$ mixed norm $\|X\|_{1,2} = \sum_{j=1}^n \|X^{j\rightarrow}\|_2$ of a matrix
$X \in \mathbb{R}^{n \times r}$ (`\label{Eq:L12}`, `vdBergFriedlander09.tex:483`), defined as
`Matrix.rowL2L1Norm X`. -/
noncomputable def l12Norm (X : Matrix (Fin n) (Fin r) ℝ) : ℝ :=
  X.rowL2L1Norm

lemma l12Norm_def (X : Matrix (Fin n) (Fin r) ℝ) :
    l12Norm X = X.rowL2L1Norm := by
  unfold l12Norm; rfl

/-- `l12Norm X` agrees with `sumOfRowNorms l2Seminorm X`. -/
theorem l12Norm_eq_sumOfRowNorms (X : Matrix (Fin n) (Fin r) ℝ) :
    l12Norm X = sumOfRowNorms l2Seminorm X := by
  rw [l12Norm_def, Matrix.rowL2L1Norm_def, sumOfRowNorms_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.rowL2Norm_def, l2Seminorm_eq_sqrt]
  rfl

lemma l12Norm_eq_sum_l2Norm (X : Matrix (Fin n) (Fin r) ℝ) :
    l12Norm X = ∑ j : Fin n, ‖WithLp.toLp 2 (X.row j)‖ := by
  rw [l12Norm_eq_sumOfRowNorms, sumOfRowNorms_def]
  simp [l2Seminorm_apply]

/-- A matrix $X^*$ is a minimizer of the $\ell_{1,2}$ problem `\eqref{Eq:L12}` for $(A, B)$. -/
def IsL12Minimizer (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin m) (Fin r) ℝ)
    (XStar : Matrix (Fin n) (Fin r) ℝ) : Prop :=
  IsRowNormMinimizer l2Seminorm A B XStar

lemma isL12Minimizer_def (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin m) (Fin r) ℝ)
    (XStar : Matrix (Fin n) (Fin r) ℝ) :
    IsL12Minimizer A B XStar ↔ IsRowNormMinimizer l2Seminorm A B XStar := Iff.rfl

/-- Unique recovery of $X_0 \in \mathbb{R}^{n \times r}$ from $B = AX_0$ using $\ell_{1,2}$
minimization `\eqref{Eq:L12}`. -/
def UniqueL12Recovery (A : Matrix (Fin m) (Fin n) ℝ) (X₀ : Matrix (Fin n) (Fin r) ℝ) : Prop :=
  UniqueRowNormRecovery l2Seminorm A X₀

lemma uniqueL12Recovery_def (A : Matrix (Fin m) (Fin n) ℝ) (X₀ : Matrix (Fin n) (Fin r) ℝ) :
    UniqueL12Recovery A X₀ ↔ UniqueRowNormRecovery l2Seminorm A X₀ := Iff.rfl

/-- Uniform recovery on row support $\mathcal{I}$ using $\ell_{1,2}$ minimization. -/
def UniformL12RecoveryOn (A : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin n)) : Prop :=
  UniformRowNormRecoveryOn (l2Seminorm : Seminorm ℝ (Fin r → ℝ)) A I

lemma uniformL12RecoveryOn_def (A : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin n)) :
    UniformL12RecoveryOn (r := r) A I ↔
      UniformRowNormRecoveryOn (l2Seminorm : Seminorm ℝ (Fin r → ℝ)) A I := Iff.rfl

/-- The trace inner product $\langle V, W \rangle := \mathrm{trace}(V^T W)$ over real matrices
(`vdBergFriedlander09.tex:517`). -/
def matrixInner (V W : Matrix (Fin m) (Fin r) ℝ) : ℝ :=
  (Vᵀ * W).trace

lemma matrixInner_def (V W : Matrix (Fin m) (Fin r) ℝ) :
    matrixInner V W = (Vᵀ * W).trace := by
  unfold matrixInner; rfl

lemma matrixInner_comm (V W : Matrix (Fin m) (Fin r) ℝ) :
    matrixInner V W = matrixInner W V := by
  rw [matrixInner_def, matrixInner_def, ← Matrix.trace_transpose (Vᵀ * W),
    Matrix.transpose_mul, Matrix.transpose_transpose]

lemma matrixInner_eq_sum_row_dotProduct (V W : Matrix (Fin m) (Fin r) ℝ) :
    matrixInner V W = ∑ i : Fin m, V.row i ⬝ᵥ W.row i := by
  simp only [matrixInner_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, dotProduct, Matrix.row_apply]
  exact Finset.sum_comm

/-- $\langle V, V \rangle = \|V\|_F^2$ in the canonical Frobenius norm
`Matrix.frobeniusSeminormedAddCommGroup`. -/
lemma matrixInner_self_eq_frobenius_sq (V : Matrix (Fin m) (Fin r) ℝ) :
    matrixInner V V = (@norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm V) ^ 2 := by
  let _ : SeminormedAddCommGroup (Matrix (Fin m) (Fin r) ℝ) :=
    Matrix.frobeniusSeminormedAddCommGroup
  have hsum_nn : 0 ≤ ∑ i : Fin m, ∑ j : Fin r, ‖V i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hnorm_sq : ‖V‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin r, V i j ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt hsum_nn]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [hnorm_sq, matrixInner_eq_sum_row_dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [dotProduct, sq]

lemma matrixInner_mul_right (A : Matrix (Fin m) (Fin n) ℝ)
    (Y : Matrix (Fin m) (Fin r) ℝ) (X : Matrix (Fin n) (Fin r) ℝ) :
    matrixInner Y (A * X) = matrixInner (Aᵀ * Y) X := by
  rw [matrixInner_def, matrixInner_def, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc]

/-- The Lagrangian $\mathcal{L}(X, Y) = \|X\|_{1,2} - \langle Y, AX - B \rangle$ for the
$\ell_{1,2}$ problem (`\label{Eq:LagrangeL12}`, `vdBergFriedlander09.tex:515`). -/
noncomputable def l12Lagrangian (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin m) (Fin r) ℝ)
    (X : Matrix (Fin n) (Fin r) ℝ) (Y : Matrix (Fin m) (Fin r) ℝ) : ℝ :=
  l12Norm X - matrixInner Y (A * X - B)

lemma l12Lagrangian_def (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin m) (Fin r) ℝ)
    (X : Matrix (Fin n) (Fin r) ℝ) (Y : Matrix (Fin m) (Fin r) ℝ) :
    l12Lagrangian A B X Y = l12Norm X - matrixInner Y (A * X - B) := by
  unfold l12Lagrangian; rfl

/-- Algebraic rearrangement `\eqref{Eq:ytbsup}` of the $\ell_{1,2}$ Lagrangian:
$\mathcal{L}(X, Y) = \langle B, Y \rangle - (\langle A^T Y, X \rangle - \|X\|_{1,2})$
(`vdBergFriedlander09.tex:520–523`). -/
theorem l12Lagrangian_eq_matrixInner_sub (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin r) ℝ) (X : Matrix (Fin n) (Fin r) ℝ)
    (Y : Matrix (Fin m) (Fin r) ℝ) :
    l12Lagrangian A B X Y = matrixInner B Y - (matrixInner (Aᵀ * Y) X - l12Norm X) := by
  rw [l12Lagrangian_def, matrixInner_comm B Y, ← matrixInner_mul_right]
  simp only [matrixInner_def, Matrix.mul_sub, Matrix.trace_sub]
  ring

/-- The rowwise subdifferential $\partial_{X^{j\rightarrow}} \|X\|_{1,2}$ (`\label{eq:1}`,
`vdBergFriedlander09.tex:558`): equal to $\{X^{j\rightarrow} / \|X^{j\rightarrow}\|_2\}$ when
$\|X^{j\rightarrow}\|_2 > 0$, and the closed unit Euclidean ball
$\mathcal{B}_{\ell_2}^r = \{v \in \mathbb{R}^r \mid \|v\|_2 \le 1\}$ otherwise. -/
noncomputable def l12RowSubdiff (v : Fin r → ℝ) : Set (Fin r → ℝ) :=
  if v ≠ 0 then {(‖WithLp.toLp 2 v‖)⁻¹ • v} else {u | ‖WithLp.toLp 2 u‖ ≤ 1}

lemma l12RowSubdiff_def (v : Fin r → ℝ) :
    l12RowSubdiff v =
      if v ≠ 0 then {(‖WithLp.toLp 2 v‖)⁻¹ • v} else {u | ‖WithLp.toLp 2 u‖ ≤ 1} := by
  unfold l12RowSubdiff; rfl

@[simp]
lemma mem_l12RowSubdiff_iff {v u : Fin r → ℝ} :
    u ∈ l12RowSubdiff v ↔
      (v ≠ 0 → u = (‖WithLp.toLp 2 v‖)⁻¹ • v) ∧ ‖WithLp.toLp 2 u‖ ≤ 1 := by
  by_cases hv : v = 0
  · subst hv
    simp [l12RowSubdiff_def]
  · simp only [l12RowSubdiff_def, Ne, hv, not_false_eq_true, ↓reduceIte, Set.mem_singleton_iff,
      forall_true_left, iff_self_and]
    rintro rfl
    have hpos : 0 < ‖WithLp.toLp 2 v‖ := by
      rw [← l2Seminorm_apply]
      exact lt_of_le_of_ne (apply_nonneg _ _)
        (Ne.symm (mt isDefinite_l2Seminorm.eq_zero_iff.mp hv))
    have hsmul : ‖WithLp.toLp 2 ((‖WithLp.toLp 2 v‖)⁻¹ • v)‖ =
        |‖WithLp.toLp 2 v‖⁻¹| * ‖WithLp.toLp 2 v‖ := by
      rw [← l2Seminorm_apply, map_smul_eq_mul, Real.norm_eq_abs, l2Seminorm_apply]
    rw [hsmul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

/-- Dual feasibility $\|A^T Y\|_{\infty, 2} \le 1$ for the $\ell_{1,2}$ dual problem
`\eqref{Eq:L12MatrixDual}` (`\label{eq:2}`,
`vdBergFriedlander09.tex:546`, `568`, `577`), stated via `Matrix.maxRowEuclideanNorm`. -/
noncomputable def IsL12DualFeasible (A : Matrix (Fin m) (Fin n) ℝ)
    (Y : Matrix (Fin m) (Fin r) ℝ) : Prop :=
  (Aᵀ * Y).maxRowEuclideanNorm ≤ 1

lemma isL12DualFeasible_def (A : Matrix (Fin m) (Fin n) ℝ) (Y : Matrix (Fin m) (Fin r) ℝ) :
    IsL12DualFeasible A Y ↔ (Aᵀ * Y).maxRowEuclideanNorm ≤ 1 := Iff.rfl

/-- Rowwise characterization of dual feasibility:
$\|A^T Y\|_{\infty, 2} \le 1 \iff \forall j,\ \|(A^T Y)^{j\rightarrow}\|_2 \le 1$. -/
lemma isL12DualFeasible_iff_forall_row {A : Matrix (Fin m) (Fin n) ℝ}
    {Y : Matrix (Fin m) (Fin r) ℝ} :
    IsL12DualFeasible A Y ↔ ∀ j : Fin n, ‖WithLp.toLp 2 ((Aᵀ * Y).row j)‖ ≤ 1 := by
  rw [isL12DualFeasible_def, Matrix.maxRowEuclideanNorm_le_iff _ zero_le_one]
  refine forall_congr' fun j ↦ ?_
  rw [← l2Seminorm_apply, l2Seminorm_eq_sqrt]
  simp [Real.norm_eq_abs, sq_abs]

/-- **Fenchel conjugate characterization `\eqref{Eq:ytbsup}` / `\eqref{eq:2}`**
(`vdBergFriedlander09.tex:528–548`): $\|A^T Y\|_{\infty, 2} \le 1$ if and only if
$\langle A^T Y, X \rangle \le \|X\|_{1,2}$ for all $X \in \mathbb{R}^{n \times r}$ (so that
$\sup_X \{\langle A^T Y, X \rangle - \|X\|_{1,2}\} = 0$ rather than $+\infty$). -/
theorem isL12DualFeasible_iff_forall_matrixInner_le {A : Matrix (Fin m) (Fin n) ℝ}
    {Y : Matrix (Fin m) (Fin r) ℝ} :
    IsL12DualFeasible A Y ↔
      ∀ X : Matrix (Fin n) (Fin r) ℝ, matrixInner (Aᵀ * Y) X ≤ l12Norm X := by
  rw [isL12DualFeasible_iff_forall_row]
  constructor
  · intro hY X
    rw [matrixInner_eq_sum_row_dotProduct, l12Norm_eq_sum_l2Norm]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    calc
      (Aᵀ * Y).row j ⬝ᵥ X.row j
        ≤ ‖WithLp.toLp 2 ((Aᵀ * Y).row j)‖ * ‖WithLp.toLp 2 (X.row j)‖ :=
          dotProduct_le_norm_toLp_two_mul _ _
      _ ≤ 1 * ‖WithLp.toLp 2 (X.row j)‖ :=
          mul_le_mul_of_nonneg_right (hY j) (norm_nonneg _)
      _ = ‖WithLp.toLp 2 (X.row j)‖ := one_mul _
  · intro hsup j
    let u : Fin r → ℝ := (Aᵀ * Y).row j
    let E : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun i k ↦ if i = j then u k else 0
    have hrowE : E.row j = u := by ext k; simp [E]
    have hrowE_ne : ∀ i ≠ j, E.row i = 0 := fun i hij ↦ by ext k; simp [E, hij]
    have hinnerE : matrixInner (Aᵀ * Y) E = ‖WithLp.toLp 2 u‖ ^ 2 := by
      rw [matrixInner_eq_sum_row_dotProduct,
        Finset.sum_eq_single j (fun i _ hij ↦ by rw [hrowE_ne i hij, dotProduct_zero]) (by simp),
        hrowE, ← l2Seminorm_apply, l2Seminorm_sq, dotProduct]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hnormE : l12Norm E = ‖WithLp.toLp 2 u‖ := by
      rw [l12Norm_eq_sum_l2Norm,
        Finset.sum_eq_single j (fun i _ hij ↦ by rw [hrowE_ne i hij]; simp) (by simp),
        hrowE]
    have hle := hsup E
    rw [hinnerE, hnormE] at hle
    rcases eq_or_lt_of_le (norm_nonneg (WithLp.toLp 2 u)) with h0 | hpos
    · linarith
    · exact le_of_mul_le_mul_left (by simpa [sq] using hle) hpos

/-- Weak duality between `\eqref{Eq:L12}` and `\eqref{Eq:L12MatrixDual}`: for any $X$ and dual
feasible $Y$ with $\|A^T Y\|_{\infty, 2} \le 1$, $\mathrm{trace}((AX)^T Y) \le \|X\|_{1,2}$
(`vdBergFriedlander09.tex:538–548`, `567–568`). -/
theorem matrixInner_le_l12Norm_of_isL12DualFeasible {A : Matrix (Fin m) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin r) ℝ} {Y : Matrix (Fin m) (Fin r) ℝ}
    (hY : IsL12DualFeasible A Y) :
    matrixInner (A * X) Y ≤ l12Norm X := by
  rw [matrixInner_comm, matrixInner_mul_right]
  exact isL12DualFeasible_iff_forall_matrixInner_le.mp hY X

/-- Necessary and sufficient primal-dual optimality conditions `\eqref{Eq:NSCL12}`
(`\eqref{Eq:NSCL12a}`, `\eqref{Eq:NSCL12b}`,
`vdBergFriedlander09.tex:573–582`):
(a) primal feasibility $AX^* = B$,
(b) dual feasibility $\|A^T Y^*\|_{\infty, 2} \le 1$, and
(c) zero duality gap $\|X^*\|_{1,2} = \mathrm{trace}(B^T Y^*)$. -/
def IsL12PrimalDualOptimal (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin m) (Fin r) ℝ)
    (XStar : Matrix (Fin n) (Fin r) ℝ) (YStar : Matrix (Fin m) (Fin r) ℝ) : Prop :=
  A * XStar = B ∧ IsL12DualFeasible A YStar ∧ l12Norm XStar = matrixInner B YStar

lemma isL12PrimalDualOptimal_def (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin m) (Fin r) ℝ)
    (XStar : Matrix (Fin n) (Fin r) ℝ) (YStar : Matrix (Fin m) (Fin r) ℝ) :
    IsL12PrimalDualOptimal A B XStar YStar ↔
      A * XStar = B ∧ IsL12DualFeasible A YStar ∧ l12Norm XStar = matrixInner B YStar :=
  Iff.rfl

private lemma dotProduct_eq_norm_toLp_two_iff {u v : Fin r → ℝ}
    (hu : ‖WithLp.toLp 2 u‖ ≤ 1) (hv : v ≠ 0) :
    u ⬝ᵥ v = ‖WithLp.toLp 2 v‖ ↔ u = (‖WithLp.toLp 2 v‖)⁻¹ • v := by
  have hv_pos : 0 < ‖WithLp.toLp 2 v‖ := by
    rw [← l2Seminorm_apply]
    exact lt_of_le_of_ne (apply_nonneg _ _)
      (Ne.symm (mt isDefinite_l2Seminorm.eq_zero_iff.mp hv))
  constructor
  · intro hdot
    have hdiff_sq : ∑ k : Fin r, (u k - (‖WithLp.toLp 2 v‖)⁻¹ * v k) ^ 2 = 0 := by
      have hexp : (∑ k : Fin r, (u k - (‖WithLp.toLp 2 v‖)⁻¹ * v k) ^ 2) =
          (∑ k : Fin r, u k ^ 2) - 2 * (‖WithLp.toLp 2 v‖)⁻¹ * (u ⬝ᵥ v) +
            (‖WithLp.toLp 2 v‖)⁻¹ ^ 2 * (∑ k : Fin r, v k ^ 2) := by
        simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hu_sq : ∑ k : Fin r, u k ^ 2 ≤ 1 := by
        rw [← l2Seminorm_sq, l2Seminorm_apply]
        nlinarith [norm_nonneg (WithLp.toLp 2 u)]
      have hnonneg : 0 ≤ ∑ k : Fin r, (u k - (‖WithLp.toLp 2 v‖)⁻¹ * v k) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hle0 : ∑ k : Fin r, (u k - (‖WithLp.toLp 2 v‖)⁻¹ * v k) ^ 2 ≤ 0 := by
        rw [hexp, hdot, ← l2Seminorm_sq v, l2Seminorm_apply]
        have h1 : 2 * (‖WithLp.toLp 2 v‖)⁻¹ * ‖WithLp.toLp 2 v‖ = 2 := by
          rw [mul_assoc, inv_mul_cancel₀ hv_pos.ne', mul_one]
        have h2 : (‖WithLp.toLp 2 v‖)⁻¹ ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2 = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ hv_pos.ne', one_pow]
        linarith
      exact le_antisymm hle0 hnonneg
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hdiff_sq
    ext k
    have hk := sq_eq_zero_iff.mp (hall k (Finset.mem_univ k))
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  · rintro rfl
    have h1 : ((‖WithLp.toLp 2 v‖)⁻¹ • v) ⬝ᵥ v =
        (‖WithLp.toLp 2 v‖)⁻¹ * (∑ k : Fin r, v k ^ 2) := by
      simp [dotProduct, Finset.mul_sum, sq, mul_assoc]
    rw [h1, ← l2Seminorm_sq v, l2Seminorm_apply, sq, ← mul_assoc,
      inv_mul_cancel₀ hv_pos.ne', one_mul]

/-- The primal-dual conditions `\eqref{Eq:NSCL12}` hold if and only if $AX^* = B$ and every row of
$A^T Y^*$ belongs to the subdifferential `\eqref{eq:1}` of the corresponding row of $X^*$. -/
theorem isL12PrimalDualOptimal_iff_mem_l12RowSubdiff (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin r) ℝ) (XStar : Matrix (Fin n) (Fin r) ℝ)
    (YStar : Matrix (Fin m) (Fin r) ℝ) :
    IsL12PrimalDualOptimal A B XStar YStar ↔
      A * XStar = B ∧ ∀ j : Fin n, (Aᵀ * YStar).row j ∈ l12RowSubdiff (XStar.row j) := by
  rw [isL12PrimalDualOptimal_def, isL12DualFeasible_iff_forall_row]
  constructor
  · rintro ⟨hAX, hY, hgap⟩
    refine ⟨hAX, fun j ↦ ?_⟩
    rw [mem_l12RowSubdiff_iff]
    refine ⟨fun hj ↦ ?_, hY j⟩
    have hsum_eq : ∑ k : Fin n, (Aᵀ * YStar).row k ⬝ᵥ XStar.row k =
        ∑ k : Fin n, ‖WithLp.toLp 2 (XStar.row k)‖ := by
      rw [← matrixInner_eq_sum_row_dotProduct, ← matrixInner_mul_right, hAX,
        matrixInner_comm, ← hgap, l12Norm_eq_sum_l2Norm]
    have hterm_le : ∀ k : Fin n,
        (Aᵀ * YStar).row k ⬝ᵥ XStar.row k ≤ ‖WithLp.toLp 2 (XStar.row k)‖ := fun k ↦
      (dotProduct_le_norm_toLp_two_mul _ _).trans
        ((mul_le_mul_of_nonneg_right (hY k) (norm_nonneg _)).trans (one_mul _).le)
    have hterm_eq := (Finset.sum_eq_sum_iff_of_le fun k _ ↦ hterm_le k).mp hsum_eq
    exact (dotProduct_eq_norm_toLp_two_iff (hY j) hj).mp (hterm_eq j (Finset.mem_univ j))
  · rintro ⟨hAX, hsub⟩
    have hY : ∀ j : Fin n, ‖WithLp.toLp 2 ((Aᵀ * YStar).row j)‖ ≤ 1 :=
      fun j ↦ (mem_l12RowSubdiff_iff.mp (hsub j)).2
    refine ⟨hAX, hY, ?_⟩
    rw [← hAX, matrixInner_comm, matrixInner_mul_right, matrixInner_eq_sum_row_dotProduct,
      l12Norm_eq_sum_l2Norm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : XStar.row j = 0
    · simp [hj]
    · have hrow := (mem_l12RowSubdiff_iff.mp (hsub j)).1 hj
      rw [(dotProduct_eq_norm_toLp_two_iff (hY j) hj).mpr hrow]

private def matrixMulLinear (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin n) (Fin r) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin r) ℝ where
  toFun X := A * X
  map_add' := Matrix.mul_add A
  map_smul' c X := by simp [Matrix.mul_smul]

private lemma exists_dual_matrix_of_ker_le {A : Matrix (Fin m) (Fin n) ℝ}
    (g : Matrix (Fin n) (Fin r) ℝ →ₗ[ℝ] ℝ)
    (hker : ∀ Z : Matrix (Fin n) (Fin r) ℝ, A * Z = 0 → g Z = 0) :
    ∃ Y : Matrix (Fin m) (Fin r) ℝ, ∀ X : Matrix (Fin n) (Fin r) ℝ,
      g X = matrixInner (A * X) Y := by
  let L : Matrix (Fin n) (Fin r) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin r) ℝ := matrixMulLinear A
  have hle : LinearMap.ker L ≤ LinearMap.ker g := fun Z hZ ↦ hker Z hZ
  let fRange : LinearMap.range L →ₗ[ℝ] ℝ :=
    (LinearMap.ker L).liftQ g hle ∘ₗ (L.quotKerEquivRange).symm.toLinearMap
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range L)
  let hFull : Matrix (Fin m) (Fin r) ℝ →ₗ[ℝ] ℝ :=
    fRange ∘ₗ (LinearMap.range L).projectionOnto C hC
  let Y : Matrix (Fin m) (Fin r) ℝ := fun i k ↦ hFull (Matrix.single i k 1)
  refine ⟨Y, fun X ↦ ?_⟩
  have hgX : g X = hFull (A * X) := by
    have hproj : (LinearMap.range L).projectionOnto C hC (L X) =
        ⟨L X, LinearMap.mem_range_self L X⟩ :=
      Submodule.projectionOnto_apply_left hC ⟨L X, LinearMap.mem_range_self L X⟩
    have h1 : hFull (A * X) = fRange ((LinearMap.range L).projectionOnto C hC (L X)) := rfl
    rw [h1, hproj]
    dsimp [fRange]
    have hq : L.quotKerEquivRange.symm ⟨L X, LinearMap.mem_range_self L X⟩ =
        Submodule.Quotient.mk X := by
      apply L.quotKerEquivRange.injective
      simp
    rw [hq, Submodule.liftQ_apply]
  rw [hgX]
  have hsum : A * X = ∑ i : Fin m, ∑ k : Fin r, (A * X) i k • Matrix.single i k (1 : ℝ) := by
    ext i k
    simp [Matrix.sum_apply, Matrix.single, ite_and, Finset.sum_ite_eq']
  conv_lhs => rw [hsum]
  rw [map_sum]
  simp_rw [map_sum, map_smul, smul_eq_mul]
  rw [matrixInner_eq_sum_row_dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.row_apply]; rfl

/-- **Necessary and sufficient optimality conditions for $\ell_{1,2}$ recovery**
(`\label{Eq:NSCL12}`, `vdBergFriedlander09.tex:570–586`):
$X^*$ is an optimal solution of `\eqref{Eq:L12}` if and only if there exists a dual matrix
$Y^* \in \mathbb{R}^{m \times r}$ satisfying `IsL12PrimalDualOptimal A B XStar YStar`. -/
theorem isL12Minimizer_iff_exists_primalDualOptimal (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin r) ℝ) (XStar : Matrix (Fin n) (Fin r) ℝ) :
    IsL12Minimizer A B XStar ↔
      ∃ YStar : Matrix (Fin m) (Fin r) ℝ, IsL12PrimalDualOptimal A B XStar YStar := by
  rw [isL12Minimizer_def, isRowNormMinimizer_def]
  simp_rw [← l12Norm_eq_sumOfRowNorms]
  constructor
  · rintro ⟨hAX, hmin⟩
    let K : Submodule ℝ (Matrix (Fin n) (Fin r) ℝ) := LinearMap.ker (matrixMulLinear A)
    by_cases hXK : XStar ∈ K
    · have hB0 : B = 0 := hAX.symm.trans hXK
      have hX0 : l12Norm XStar ≤ 0 := by
        simpa [l12Norm_def, Matrix.rowL2L1Norm_zero] using hmin 0 (by simp [hB0])
      have hzero : l12Norm XStar = 0 := by
        rw [l12Norm_def] at hX0 ⊢
        exact le_antisymm hX0 XStar.rowL2L1Norm_nonneg
      refine ⟨0, hAX, ?_, by simp [hzero, matrixInner_def]⟩
      rw [isL12DualFeasible_def]
      simp [Matrix.maxRowEuclideanNorm_zero]
    · let p0 : Matrix (Fin n) (Fin r) ℝ →ₗ.[ℝ] ℝ := ⟨K, 0⟩
      let p : Matrix (Fin n) (Fin r) ℝ →ₗ.[ℝ] ℝ := p0.supSpanSingleton XStar (l12Norm XStar) hXK
      have hp_le : ∀ U : p.domain, p U ≤ l12Norm (U : Matrix (Fin n) (Fin r) ℝ) := by
        rintro ⟨U, hU⟩
        rcases Submodule.mem_sup.mp hU with ⟨Z, hZ, W, hW, rfl⟩
        rcases Submodule.mem_span_singleton.mp hW with ⟨c, rfl⟩
        rw [LinearPMap.supSpanSingleton_apply_mk p0 XStar (l12Norm XStar) hXK Z hZ c]
        change (0 : K →ₗ[ℝ] ℝ) ⟨Z, hZ⟩ + c * l12Norm XStar ≤ l12Norm (Z + c • XStar)
        rw [LinearMap.zero_apply, zero_add]
        rcases le_or_gt c 0 with hc | hc
        · rw [l12Norm_def]
          exact (mul_nonpos_of_nonpos_of_nonneg hc XStar.rowL2L1Norm_nonneg).trans
            (Z + c • XStar).rowL2L1Norm_nonneg
        · have hcinv : A * (XStar + c⁻¹ • Z) = B := by
            have hZA : A * Z = 0 := hZ
            rw [Matrix.mul_add, hAX, Matrix.mul_smul, hZA, smul_zero, add_zero]
          have hle : l12Norm XStar ≤ l12Norm (XStar + c⁻¹ • Z) := hmin (XStar + c⁻¹ • Z) hcinv
          have hsmul : c • (XStar + c⁻¹ • Z) = Z + c • XStar := by
            rw [smul_add, smul_smul, mul_inv_cancel₀ hc.ne', one_smul, add_comm]
          have h1 : l12Norm (Z + c • XStar) = c * l12Norm (XStar + c⁻¹ • Z) := by
            rw [← hsmul, l12Norm_def, l12Norm_def, Matrix.rowL2L1Norm_smul, abs_of_pos hc]
          linarith [mul_le_mul_of_nonneg_left hle hc.le]
      obtain ⟨g, hg_ext, hg_le⟩ :=
        exists_extension_of_le_sublinear p l12Norm
          (fun c hc X ↦ by rw [l12Norm_def, l12Norm_def, Matrix.rowL2L1Norm_smul, abs_of_pos hc])
          (fun X Y ↦ by rw [l12Norm_def, l12Norm_def, l12Norm_def]; exact X.rowL2L1Norm_add_le Y)
          hp_le
      have hg_ker : ∀ Z : Matrix (Fin n) (Fin r) ℝ, A * Z = 0 → g Z = 0 := fun Z hZ ↦
        (hg_ext ⟨Z, Submodule.mem_sup_left hZ⟩).trans
          (LinearPMap.supSpanSingleton_apply_mk_of_mem p0 (l12Norm XStar) hXK hZ)
      have hg_XStar : g XStar = l12Norm XStar := by
        have h01 : (0 : Matrix (Fin n) (Fin r) ℝ) + (1 : ℝ) • XStar = XStar := by simp
        have hmem : (0 : Matrix (Fin n) (Fin r) ℝ) + (1 : ℝ) • XStar ∈ p.domain :=
          Submodule.add_mem_sup K.zero_mem
            (Submodule.smul_mem _ (1 : ℝ) (Submodule.mem_span_singleton_self XStar))
        have h1 := hg_ext ⟨(0 : Matrix (Fin n) (Fin r) ℝ) + (1 : ℝ) • XStar, hmem⟩
        have h2 := LinearPMap.supSpanSingleton_apply_mk p0 XStar
          (l12Norm XStar) hXK (0 : Matrix (Fin n) (Fin r) ℝ) K.zero_mem 1
        simpa [p0, h01] using h1.trans h2
      obtain ⟨YStar, hYStar⟩ := exists_dual_matrix_of_ker_le g hg_ker
      refine ⟨YStar, hAX, ?_, by rw [← hAX, ← hYStar XStar, hg_XStar]⟩
      rw [isL12DualFeasible_iff_forall_row]
      intro j
      let u : Fin r → ℝ := (Aᵀ * YStar).row j
      let E : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun i k ↦ if i = j then u k else 0
      have hrowE : E.row j = u := by ext k; simp [E]
      have hrowE_ne : ∀ i ≠ j, E.row i = 0 := fun i hij ↦ by ext k; simp [E, hij]
      have hgE : g E = ‖WithLp.toLp 2 u‖ ^ 2 := by
        rw [hYStar E, matrixInner_comm, matrixInner_mul_right, matrixInner_eq_sum_row_dotProduct,
          Finset.sum_eq_single j (fun i _ hij ↦ by rw [hrowE_ne i hij, dotProduct_zero]) (by simp),
          hrowE, ← l2Seminorm_apply, l2Seminorm_sq, dotProduct]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      have hnormE : l12Norm E = ‖WithLp.toLp 2 u‖ := by
        rw [l12Norm_eq_sum_l2Norm,
          Finset.sum_eq_single j (fun i _ hij ↦ by rw [hrowE_ne i hij]; simp) (by simp),
          hrowE]
      have hle_u : ‖WithLp.toLp 2 u‖ ^ 2 ≤ ‖WithLp.toLp 2 u‖ := by
        have := hg_le E; rwa [hgE, hnormE] at this
      rcases eq_or_lt_of_le (norm_nonneg (WithLp.toLp 2 u)) with h0 | hpos
      · linarith
      · exact le_of_mul_le_mul_left (by simpa [sq] using hle_u) hpos
  · rintro ⟨YStar, hAX, hY, hgap⟩
    exact ⟨hAX, fun X hX ↦ hgap.trans_le (hX ▸ matrixInner_le_l12Norm_of_isL12DualFeasible hY)⟩

/-- **Theorem 3.3** (`\label{Eq:SuffL12}`, `vdBergFriedlander09.tex:591–628`):
Sufficient conditions for $X \in \mathbb{R}^{n \times r}$ to be the unique minimizer of the
$\ell_{1,2}$ problem `\eqref{Eq:L12}` with Lagrange multiplier $Y \in \mathbb{R}^{m \times r}$
and row support $\mathcal{I} = \mathrm{Supp}_{\mathrm{row}}(X)$:
- `\eqref{Eq:SuffL12a}`: $AX = B$,
- `\eqref{Eq:SuffL12b}`: $(A^T Y)^{j\rightarrow} = X^{j\rightarrow} / \|X^{j\rightarrow}\|_2$
  for $j \in \mathcal{I}$,
- `\eqref{Eq:SuffL12c}`: $\|(A^T Y)^{j\rightarrow}\|_2 < 1$ for $j \notin \mathcal{I}$, and
- `\eqref{Eq:SuffL12d}`: the columns of $A$ on $\mathcal{I}$ are linearly independent
  ($\mathrm{rank}(A_{\mathcal{I}}) = |\mathcal{I}|$). -/
theorem uniqueL12Recovery_of_suffCond {A : Matrix (Fin m) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin r) ℝ} {Y : Matrix (Fin m) (Fin r) ℝ}
    (hOn : ∀ j ∈ X.nonzeroRowFinset,
      (Aᵀ * Y).row j = (‖WithLp.toLp 2 (X.row j)‖)⁻¹ • X.row j)
    (hOff : ∀ j ∉ X.nonzeroRowFinset, ‖WithLp.toLp 2 ((Aᵀ * Y).row j)‖ < 1)
    (hLI : LinearIndependent ℝ (fun j : X.nonzeroRowFinset ↦ A.col j.1)) :
    UniqueL12Recovery A X := by
  have hsub : ∀ j : Fin n, (Aᵀ * Y).row j ∈ l12RowSubdiff (X.row j) := by
    intro j
    rw [mem_l12RowSubdiff_iff]
    by_cases hj : j ∈ X.nonzeroRowFinset
    · have hrow := hOn j hj
      have hne : X.row j ≠ 0 := (Matrix.mem_nonzeroRowFinset_iff_row_ne_zero X j).mp hj
      have hpos : 0 < ‖WithLp.toLp 2 (X.row j)‖ := by
        rw [← l2Seminorm_apply]
        exact lt_of_le_of_ne (apply_nonneg _ _)
          (Ne.symm (mt isDefinite_l2Seminorm.eq_zero_iff.mp hne))
      refine ⟨fun _ ↦ hrow, ?_⟩
      have hsmul : ‖WithLp.toLp 2 ((‖WithLp.toLp 2 (X.row j)‖)⁻¹ • X.row j)‖ =
          |‖WithLp.toLp 2 (X.row j)‖⁻¹| * ‖WithLp.toLp 2 (X.row j)‖ := by
        rw [← l2Seminorm_apply, map_smul_eq_mul, Real.norm_eq_abs, l2Seminorm_apply]
      rw [hrow, hsmul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    · exact ⟨fun hne ↦ (hj ((Matrix.mem_nonzeroRowFinset_iff_row_ne_zero X j).mpr hne)).elim,
        (hOff j hj).le⟩
  have hpd := (isL12PrimalDualOptimal_iff_mem_l12RowSubdiff A (A * X) X Y).mpr ⟨rfl, hsub⟩
  rw [uniqueL12Recovery_def, uniqueRowNormRecovery_def]
  simp_rw [← l12Norm_eq_sumOfRowNorms]
  intro X' hX' hne
  have hle : l12Norm X ≤ l12Norm X' := by
    have hmin := (isL12Minimizer_iff_exists_primalDualOptimal A (A * X) X).mpr ⟨Y, hpd⟩
    rw [isL12Minimizer_def, isRowNormMinimizer_def] at hmin
    simp_rw [← l12Norm_eq_sumOfRowNorms] at hmin
    exact hmin.2 X' hX'
  refine lt_of_le_of_ne hle fun heq ↦ hne ?_
  have hY_rows : ∀ j : Fin n, ‖WithLp.toLp 2 ((Aᵀ * Y).row j)‖ ≤ 1 :=
    isL12DualFeasible_iff_forall_row.mp hpd.2.1
  have hsum_eq : ∑ j : Fin n, (Aᵀ * Y).row j ⬝ᵥ X'.row j =
      ∑ j : Fin n, ‖WithLp.toLp 2 (X'.row j)‖ := by
    rw [← matrixInner_eq_sum_row_dotProduct, ← matrixInner_mul_right, hX',
      matrixInner_comm, ← hpd.2.2, heq, l12Norm_eq_sum_l2Norm]
  have hterm_le : ∀ j : Fin n,
      (Aᵀ * Y).row j ⬝ᵥ X'.row j ≤ ‖WithLp.toLp 2 (X'.row j)‖ := fun j ↦
    (dotProduct_le_norm_toLp_two_mul _ _).trans
      ((mul_le_mul_of_nonneg_right (hY_rows j) (norm_nonneg _)).trans (one_mul _).le)
  have hterm_eq := (Finset.sum_eq_sum_iff_of_le fun j _ ↦ hterm_le j).mp hsum_eq
  have hX'_off : ∀ j ∉ X.nonzeroRowFinset, X'.row j = 0 := by
    intro j hj
    by_contra hrow_ne
    have hpos : 0 < ‖WithLp.toLp 2 (X'.row j)‖ := by
      rw [← l2Seminorm_apply]
      exact lt_of_le_of_ne (apply_nonneg _ _)
        (Ne.symm (mt isDefinite_l2Seminorm.eq_zero_iff.mp hrow_ne))
    have hlt : (Aᵀ * Y).row j ⬝ᵥ X'.row j < ‖WithLp.toLp 2 (X'.row j)‖ :=
      (dotProduct_le_norm_toLp_two_mul _ _).trans_lt
        ((mul_lt_mul_of_pos_right (hOff j hj) hpos).trans_eq (one_mul _))
    exact hlt.ne (hterm_eq j (Finset.mem_univ j))
  ext j k
  have hcol_diff : A.mulVec (X'.col k - X.col k) = 0 := by
    rw [Matrix.mulVec_sub, ← col_mul, ← col_mul, hX', sub_self]
  have hsum_col : ∑ j : X.nonzeroRowFinset, (X' j.1 k - X j.1 k) • A.col j.1 = 0 := by
    ext i
    have hi := congr_fun hcol_diff i
    simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Matrix.col_apply, Pi.zero_apply] at hi
    have hi' : ∑ j : Fin n, (X' j k - X j k) * A i j = 0 := by simpa [mul_comm] using hi
    rw [Finset.sum_apply, Pi.zero_apply]
    simp only [Pi.smul_apply, Matrix.col_apply, smul_eq_mul]
    rw [Finset.sum_coe_sort X.nonzeroRowFinset (fun j ↦ (X' j k - X j k) * A i j), ← hi']
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    have h1 := congr_fun (hX'_off j hj) k
    have h2 : X.row j = 0 := by
      by_contra hne
      exact hj ((Matrix.mem_nonzeroRowFinset_iff_row_ne_zero X j).mpr hne)
    have h2k := congr_fun h2 k
    simp only [Matrix.row_apply, Pi.zero_apply] at h1 h2k
    simp [h1, h2k]
  have hall := (Fintype.linearIndependent_iff.mp hLI) (fun j ↦ X' j.1 k - X j.1 k) hsum_col
  by_cases hj : j ∈ X.nonzeroRowFinset
  · exact sub_eq_zero.mp (hall ⟨j, hj⟩)
  · have h1 := congr_fun (hX'_off j hj) k
    have h2 : X.row j = 0 := by
      by_contra hne
      exact hj ((Matrix.mem_nonzeroRowFinset_iff_row_ne_zero X j).mpr hne)
    have h2k := congr_fun h2 k
    simp only [Matrix.row_apply, Pi.zero_apply] at h1 h2k
    rw [h1, h2k]

/-- **Theorem 3.3 (`\label{Eq:SuffL12}`, `vdBergFriedlander09.tex:591–607`, explicit $B$ form)**:
under `\eqref{Eq:SuffL12a}`–`\eqref{Eq:SuffL12d}` with $AX = B$, $X$ is an $\ell_{1,2}$ minimizer
(`IsL12Minimizer A B X`) and is the unique matrix achieving the minimum $\ell_{1,2}$ objective
subject to $A X' = B$. -/
theorem unique_isL12Minimizer_of_suffCond {A : Matrix (Fin m) (Fin n) ℝ}
    {B : Matrix (Fin m) (Fin r) ℝ} {X : Matrix (Fin n) (Fin r) ℝ}
    {Y : Matrix (Fin m) (Fin r) ℝ}
    (hAX : A * X = B)
    (hOn : ∀ j ∈ X.nonzeroRowFinset,
      (Aᵀ * Y).row j = (‖WithLp.toLp 2 (X.row j)‖)⁻¹ • X.row j)
    (hOff : ∀ j ∉ X.nonzeroRowFinset, ‖WithLp.toLp 2 ((Aᵀ * Y).row j)‖ < 1)
    (hLI : LinearIndependent ℝ (fun j : X.nonzeroRowFinset ↦ A.col j.1)) :
    IsL12Minimizer A B X ∧ ∀ X' : Matrix (Fin n) (Fin r) ℝ, IsL12Minimizer A B X' → X' = X := by
  have huniq : UniqueL12Recovery A X := uniqueL12Recovery_of_suffCond hOn hOff hLI
  have hmin : IsL12Minimizer A B X := hAX ▸ huniq.isRowNormMinimizer
  refine ⟨hmin, fun X' hX' ↦ ?_⟩
  rw [isL12Minimizer_def, isRowNormMinimizer_def] at hX'
  by_contra hne
  have hlt := ((uniqueRowNormRecovery_def l2Seminorm A X).mp huniq) X'
    (hX'.1.trans hAX.symm) hne
  exact hlt.not_ge (hX'.2 X hAX)

/-- **Unconditional non-degenerate $\ell_{1,2}$ uniform recovery witness
(`vdBergFriedlander09.tex:540–607`)**:
for $A = \begin{bmatrix} 1 & 0 & 1/3 \\ 0 & 1 & 1/3 \end{bmatrix} \in \mathbb{R}^{2 \times 3}$,
row support $\mathcal{I} = \{0\}$, and $r = 2$ measurements, `UniformL12RecoveryOn (r := 2) A {0}`
holds unconditionally. -/
theorem exists_uniformL12RecoveryOn_witness :
    ∃ (A : Matrix (Fin 2) (Fin 3) ℝ) (I : Finset (Fin 3)),
      I.Nonempty ∧ UniformL12RecoveryOn (r := 2) A I := by
  obtain ⟨A, I, hI, hunif, _⟩ := exists_uniformRowNormRecoveryOn_witness
  exact ⟨A, I, hI, hunif l2Seminorm isDefinite_l2Seminorm⟩

end L12DualityAndOptimality

end Papers.arxiv_0904_2051
