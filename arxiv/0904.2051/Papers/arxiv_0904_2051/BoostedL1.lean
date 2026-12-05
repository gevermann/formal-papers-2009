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

public import Papers.arxiv_0904_2051.SumOfRowNorms

import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boosted $\ell_1$ Recovery for Multiple Measurement Vectors

Formalizes Section 4 of Ewout van den Berg and Michael P. Friedlander,
*Joint-sparse recovery from multiple measurements* (`arXiv:0904.2051v1`):

1. **$\ell_{1,1}$ recovery probability and invariance of uniform recovery
   (`vdBergFriedlander09.tex:761–786`)**:
   - `recoverableMatrixSignPatterns` and `l11RecoveryProb`: under i.i.d. uniform random sign
     patterns on $\mathcal{I}$ across $r$ columns,
     $$P_{\ell_{1,1}}(A, \mathcal{I}, r) = \bigl[P_{\ell_1}(A, \mathcal{I})\bigr]^r$$
     (`l11RecoveryProb_eq_pow`).
   - Monotone degradation of $\ell_{1,1}$ recovery probability as $r$ grows
     (`l11RecoveryProb_anti_in_r`, `l11RecoveryProb_strictAnti_in_r`) and invariance of uniform
     recovery across all $r \ge 1$ (`uniformL11RecoveryOn_iff_uniformL11RecoveryOn_one`).
2. **Column restriction $A_{\mathcal{I}}$ and the restricted system $A_{\mathcal{I}} \bar{X} = B$
   (`\label{Eq:AIXB}`, `vdBergFriedlander09.tex:794–808`)**:
   - `submatrixCols` (`A.submatrix id Subtype.val`), `restrictRows`
     (`X.submatrix Subtype.val id`), and `extendRows` with Frobenius least-squares equivalence
     `frobeniusResidual_eq_zero_iff_submatrixCols_mul_eq` and exact reconstruction
     `eq_restrictRows_of_submatrixCols_mul_eq` when the columns of $A_{\mathcal{I}}$ are linearly
     independent.
3. **Boosted $\ell_1$ algorithm (`\label{Alg:BoostedL1}`, `vdBergFriedlander09.tex:798–808`,
   `842–868`)**:
   - `BoostedL1StepSuccess`, `BoostedL1LoopSucceeds`, and `BoostedL1Succeeds`: iterating
     sequentially over columns $k = 1, \ldots, r$, solving `\eqref{Eq:L1}` with
     $b_k = B^{\downarrow k}$ to obtain $x$, testing $|\mathrm{Supp}(x)| < m / 2$ (encoded cleanly
     as $2 |\mathrm{Supp}(x)| < m$), and solving `\eqref{Eq:AIXB}` ($A_{\mathcal{I}} \bar{X} = B$)
     for $\mathcal{I} = \mathrm{Supp}(x)$.
   - Exactness and recovery guarantees (`boostedL1_reconstructs_exact`,
     `boostedL1_recovers_of_col_uniqueL1Recovery`): whenever $A$ has columns in general linear
     position (`Matrix.InGeneralLinearPosition A`), $|\mathrm{Supp}_{\mathrm{row}}(X_0)| < m / 2$,
     and at least one column $X_0^{\downarrow k}$ with
     $\mathrm{Supp}(X_0^{\downarrow k}) = \mathrm{Supp}_{\mathrm{row}}(X_0)$ is uniquely recovered
     by $\ell_1$, Boosted $\ell_1$ succeeds and reconstructs $X^* = X_0$.
4. **Boosted $\ell_1$ recovery probability
   (`\label{Eq:PBoostedL1}`, `vdBergFriedlander09.tex:810–818`)**:
   - `boostedL1FailSignPatterns` and `boostedL1RecoveryProb`: since Boosted $\ell_1$ fails on a
     tuple of $r$ sign patterns if and only if every column fails $\ell_1$ recovery,
     $$P_{\ell_1^B}(A, \mathcal{I}, r) = 1 - \bigl[1 - P_{\ell_1}(A, \mathcal{I})\bigr]^r$$
     (`boostedL1RecoveryProb_eq`), which increases monotonically with $r$
     (`boostedL1RecoveryProb_mono_r`) and dominates $P_{\ell_{1,1}}(A, \mathcal{I}, r)$ for all
     $r \ge 1$ (`l11RecoveryProb_le_boostedL1RecoveryProb`).

## Main declarations

- `Papers.arxiv_0904_2051.recoverableMatrixSignPatterns`,
  `Papers.arxiv_0904_2051.l11RecoveryProb`,
  `Papers.arxiv_0904_2051.l11RecoveryProb_eq_pow`,
  `Papers.arxiv_0904_2051.l11RecoveryProb_anti_in_r`,
  `Papers.arxiv_0904_2051.uniformL11RecoveryOn_iff_uniformL11RecoveryOn_one`
- `Papers.arxiv_0904_2051.submatrixCols`, `Papers.arxiv_0904_2051.restrictRows`,
  `Papers.arxiv_0904_2051.extendRows`,
  `Papers.arxiv_0904_2051.frobeniusResidual_eq_zero_iff_submatrixCols_mul_eq`,
  `Papers.arxiv_0904_2051.eq_restrictRows_of_submatrixCols_mul_eq`
- `Papers.arxiv_0904_2051.BoostedL1StepSuccess`,
  `Papers.arxiv_0904_2051.BoostedL1LoopSucceeds`,
  `Papers.arxiv_0904_2051.BoostedL1Succeeds`,
  `Papers.arxiv_0904_2051.boostedL1_reconstructs_exact`,
  `Papers.arxiv_0904_2051.boostedL1_recovers_of_col_uniqueL1Recovery`
- `Papers.arxiv_0904_2051.boostedL1FailSignPatterns`,
  `Papers.arxiv_0904_2051.boostedL1RecoveryProb`,
  `Papers.arxiv_0904_2051.boostedL1RecoveryProb_eq`,
  `Papers.arxiv_0904_2051.boostedL1RecoveryProb_mono_r`,
  `Papers.arxiv_0904_2051.l11RecoveryProb_le_boostedL1RecoveryProb`

## Source correspondence

- Section 4, $\ell_{1,1}$ rate $P_{\ell_{1,1}}(A, \mathcal{I}, r) = [P_{\ell_1}(A, \mathcal{I})]^r$
  (`vdBergFriedlander09.tex:761–786`):
  `recoverableMatrixSignPatterns`, `l11RecoveryProb`, `l11RecoveryProb_eq_pow`,
  `l11RecoveryProb_anti_in_r`, `l11RecoveryProb_strictAnti_in_r`,
  `uniformL11RecoveryOn_iff_uniformL11RecoveryOn_one`
- `\label{Eq:AIXB}` and `\label{Alg:BoostedL1}` (`vdBergFriedlander09.tex:794–808`, `842–868`):
  `submatrixCols`, `restrictRows`, `extendRows`,
  `frobeniusResidual_eq_zero_iff_submatrixCols_mul_eq`,
  `eq_restrictRows_of_submatrixCols_mul_eq`,
  `BoostedL1StepSuccess`, `BoostedL1LoopSucceeds`, `BoostedL1Succeeds`,
  `boostedL1_reconstructs_exact`, `boostedL1_recovers_of_col_uniqueL1Recovery`
- `\label{Eq:PBoostedL1}` (`vdBergFriedlander09.tex:810–818`):
  `boostedL1FailSignPatterns`, `boostedL1RecoveryProb`, `boostedL1RecoveryProb_eq`,
  `boostedL1RecoveryProb_mono_r`, `l11RecoveryProb_le_boostedL1RecoveryProb`

## Formalization Notes

None in Section 4 (`vdBergFriedlander09.tex:778` has a minor typographical argument name $k$ on
the left-hand side of
$P_{\ell_{1,1}}(A, \mathcal{I}, k) = [P_{\ell_1}(A, \mathcal{I})]^r$,
where $r$ is the number of observations; formalized with $r$ on both sides).
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_0904_2051

section L11Probability

variable {m n : ℕ}

/-- The set of $r$-tuples of sign patterns on support $\mathcal{I}$ for which every column
is uniquely recovered by $\ell_1$ basis pursuit (`vdBergFriedlander09.tex:773–775`). -/
noncomputable def recoverableMatrixSignPatterns (A : Matrix (Fin m) (Fin n) ℝ)
    (I : Finset (Fin n)) (r : ℕ) : Finset (Fin r → (I → Bool)) := by
  classical
  exact Fintype.piFinset fun _ ↦ recoverableSignPatterns A I

@[simp]
lemma mem_recoverableMatrixSignPatterns_iff {A : Matrix (Fin m) (Fin n) ℝ}
    {I : Finset (Fin n)} {r : ℕ} {σ : Fin r → (I → Bool)} :
    σ ∈ recoverableMatrixSignPatterns A I r ↔
      ∀ k : Fin r, σ k ∈ recoverableSignPatterns A I := by
  classical
  simp [recoverableMatrixSignPatterns]

/-- Exact probability $P_{\ell_{1,1}}(A, \mathcal{I}, r)$ of recovering an $n \times r$ matrix
with row support $\mathcal{I}$ and independent uniform sign patterns using $\ell_{1,1}$
minimization (`vdBergFriedlander09.tex:768–779`). -/
noncomputable def l11RecoveryProb (A : Matrix (Fin m) (Fin n) ℝ)
    (I : Finset (Fin n)) (r : ℕ) : ℝ :=
  ((recoverableMatrixSignPatterns A I r).card : ℝ) / (2 ^ (r * I.card) : ℝ)

lemma l11RecoveryProb_def (A : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin n)) (r : ℕ) :
    l11RecoveryProb A I r =
      ((recoverableMatrixSignPatterns A I r).card : ℝ) / (2 ^ (r * I.card) : ℝ) := by
  unfold l11RecoveryProb; rfl

/-- **Factorization of $\ell_{1,1}$ recovery probability** (`vdBergFriedlander09.tex:778`):
$$P_{\ell_{1,1}}(A, \mathcal{I}, r) = \bigl[P_{\ell_1}(A, \mathcal{I})\bigr]^r.$$ -/
theorem l11RecoveryProb_eq_pow (A : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin n)) (r : ℕ) :
    l11RecoveryProb A I r = l1RecoveryProb A I ^ r := by
  rw [l11RecoveryProb_def, l1RecoveryProb_def]
  have hcard : (recoverableMatrixSignPatterns A I r).card =
      (recoverableSignPatterns A I).card ^ r := by
    classical
    simp [recoverableMatrixSignPatterns]
  rw [hcard, Nat.cast_pow, pow_mul', ← div_pow]

/-- Increasing the number of measurements $r$ degrades (or keeps constant) the $\ell_{1,1}$
recovery probability (`vdBergFriedlander09.tex:780–786`). -/
theorem l11RecoveryProb_anti_in_r (A : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin n))
    {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    l11RecoveryProb A I r₂ ≤ l11RecoveryProb A I r₁ := by
  rw [l11RecoveryProb_eq_pow, l11RecoveryProb_eq_pow]
  exact pow_le_pow_of_le_one (l1RecoveryProb_nonneg A I) (l1RecoveryProb_le_one A I) hr

/-- Whenever $0 < P_{\ell_1}(A, \mathcal{I}) < 1$, the $\ell_{1,1}$ recovery probability is
strictly decreasing in the number of measurements $r$. -/
theorem l11RecoveryProb_strictAnti_in_r (A : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin n))
    (hpos : 0 < l1RecoveryProb A I) (hlt1 : l1RecoveryProb A I < 1)
    {r₁ r₂ : ℕ} (hr : r₁ < r₂) :
    l11RecoveryProb A I r₂ < l11RecoveryProb A I r₁ := by
  rw [l11RecoveryProb_eq_pow, l11RecoveryProb_eq_pow]
  exact pow_lt_pow_right_of_lt_one₀ hpos hlt1 hr

/-- Uniform recovery on $\mathcal{I}$ using $\ell_{1,1}$ is completely invariant under the number
of observations $r \ge 1$ (`vdBergFriedlander09.tex:780–783`). -/
theorem uniformL11RecoveryOn_iff_uniformL11RecoveryOn_one
    (A : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin n)) {r : ℕ} (hr : 0 < r) :
    UniformL11RecoveryOn (r := r) A I ↔ UniformL11RecoveryOn (r := 1) A I := by
  rw [uniformL11RecoveryOn_iff_uniformL1RecoveryOn A I hr,
    uniformL11RecoveryOn_iff_uniformL1RecoveryOn A I Nat.zero_lt_one]

end L11Probability

section SubmatrixRestriction

variable {m n r : ℕ}

/-- Column restriction $A_{\mathcal{I}} \in \mathbb{R}^{m \times |\mathcal{I}|}$ of
$A \in \mathbb{R}^{m \times n}$ to columns indexed by $\mathcal{I} \subseteq \{1, \ldots, n\}$
via `Matrix.submatrix` (`vdBergFriedlander09.tex:794–797`). -/
def submatrixCols (A : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin n)) : Matrix (Fin m) I ℝ :=
  A.submatrix id Subtype.val

@[simp]
lemma submatrixCols_apply (A : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin n))
    (i : Fin m) (j : I) :
    submatrixCols A I i j = A i j.1 := by
  unfold submatrixCols; rfl

/-- Restriction $\bar{X} \in \mathbb{R}^{|\mathcal{I}| \times r}$ of $X \in \mathbb{R}^{n \times r}$
to rows indexed by $\mathcal{I}$ via `Matrix.submatrix` (`vdBergFriedlander09.tex:794`). -/
def restrictRows (X : Matrix (Fin n) (Fin r) ℝ) (I : Finset (Fin n)) : Matrix I (Fin r) ℝ :=
  X.submatrix Subtype.val id

@[simp]
lemma restrictRows_apply (X : Matrix (Fin n) (Fin r) ℝ) (I : Finset (Fin n))
    (j : I) (k : Fin r) :
    restrictRows X I j k = X j.1 k := by
  unfold restrictRows; rfl

/-- Zero-padded embedding of $\bar{X} \in \mathbb{R}^{|\mathcal{I}| \times r}$ into
$\mathbb{R}^{n \times r}$ supported on rows in $\mathcal{I}$ (`vdBergFriedlander09.tex:801–802`). -/
def extendRows (I : Finset (Fin n)) (XBar : Matrix I (Fin r) ℝ) : Matrix (Fin n) (Fin r) ℝ :=
  Matrix.of fun j k ↦ if hj : j ∈ I then XBar ⟨j, hj⟩ k else 0

@[simp]
lemma extendRows_apply_of_mem {I : Finset (Fin n)} (XBar : Matrix I (Fin r) ℝ)
    {j : Fin n} (hj : j ∈ I) (k : Fin r) :
    extendRows I XBar j k = XBar ⟨j, hj⟩ k := by
  unfold extendRows; simp [hj]

@[simp]
lemma extendRows_apply_of_notMem {I : Finset (Fin n)} (XBar : Matrix I (Fin r) ℝ)
    {j : Fin n} (hj : j ∉ I) (k : Fin r) :
    extendRows I XBar j k = 0 := by
  unfold extendRows; simp [hj]

lemma nonzeroRowFinset_extendRows_subset (I : Finset (Fin n)) (XBar : Matrix I (Fin r) ℝ) :
    Matrix.nonzeroRowFinset (extendRows I XBar) ⊆ I := by
  intro j hj
  rw [Matrix.mem_nonzeroRowFinset_iff_row_ne_zero] at hj
  by_contra hnot
  exact hj (by ext k; simp [hnot])

lemma mul_extendRows_eq_submatrixCols_mul (A : Matrix (Fin m) (Fin n) ℝ)
    (I : Finset (Fin n)) (XBar : Matrix I (Fin r) ℝ) :
    A * extendRows I XBar = submatrixCols A I * XBar := by
  ext i k
  simp only [Matrix.mul_apply, submatrixCols_apply]
  rw [← Finset.sum_subset (Finset.subset_univ I) fun j _ hj ↦ by
    rw [extendRows_apply_of_notMem XBar hj, mul_zero]]
  rw [← Finset.sum_coe_sort I (fun j ↦ A i j * extendRows I XBar j k)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [extendRows_apply_of_mem XBar j.2]

lemma extendRows_restrictRows_of_nonzeroRowFinset_subset {X₀ : Matrix (Fin n) (Fin r) ℝ}
    {I : Finset (Fin n)} (hsupp : Matrix.nonzeroRowFinset X₀ ⊆ I) :
    extendRows I (restrictRows X₀ I) = X₀ := by
  ext j k
  by_cases hj : j ∈ I
  · rw [extendRows_apply_of_mem _ hj, restrictRows_apply]
  · rw [extendRows_apply_of_notMem _ hj]
    have hnot : j ∉ Matrix.nonzeroRowFinset X₀ := fun hmem ↦ hj (hsupp hmem)
    rw [Matrix.mem_nonzeroRowFinset_iff_row_ne_zero, not_not] at hnot
    exact (congr_fun hnot k).symm

lemma submatrixCols_mul_restrictRows_of_nonzeroRowFinset_subset (A : Matrix (Fin m) (Fin n) ℝ)
    {X₀ : Matrix (Fin n) (Fin r) ℝ} {I : Finset (Fin n)}
    (hsupp : Matrix.nonzeroRowFinset X₀ ⊆ I) :
    submatrixCols A I * restrictRows X₀ I = A * X₀ := by
  rw [← mul_extendRows_eq_submatrixCols_mul,
    extendRows_restrictRows_of_nonzeroRowFinset_subset hsupp]

/-- **Frobenius least-squares zero-residual criterion (`\label{Eq:AIXB}`,
`vdBergFriedlander09.tex:795–801`)**: for the restricted least-squares problem
$\min_{\bar{X}} \|A_{\mathcal{I}} \bar{X} - B\|_F$, the Frobenius residual vanishes (and hence
$\bar{X}$ is a global Frobenius minimizer) if and only if $A_{\mathcal{I}} \bar{X} = B$. -/
theorem frobeniusResidual_eq_zero_iff_submatrixCols_mul_eq
    (A : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin n))
    (XBar : Matrix I (Fin r) ℝ) (B : Matrix (Fin m) (Fin r) ℝ) :
    @norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm (submatrixCols A I * XBar - B) = 0 ↔
      submatrixCols A I * XBar = B := by
  let _ : SeminormedAddCommGroup (Matrix (Fin m) (Fin r) ℝ) :=
    Matrix.frobeniusSeminormedAddCommGroup
  constructor
  · intro h0
    ext i k
    have hsq : ‖submatrixCols A I * XBar - B‖ ^ (2 : ℝ) = 0 := by
      rw [h0, Real.zero_rpow (by norm_num)]
    rw [Matrix.frobenius_norm_def] at hsq
    have hhalf : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
    rw [hhalf, Real.rpow_inv_rpow] at hsq
    · have hsum_i : ∑ i' : Fin m, ∑ k' : Fin r, ‖(submatrixCols A I * XBar - B) i' k'‖ ^ (2 : ℝ) =
          0 := by simpa using hsq
      have hi : ∑ k' : Fin r, ‖(submatrixCols A I * XBar - B) i k'‖ ^ (2 : ℝ) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
          Finset.sum_nonneg fun k' _ ↦ Real.rpow_nonneg (norm_nonneg _) _).mp
          hsum_i i (Finset.mem_univ i)
      have hik : ‖(submatrixCols A I * XBar - B) i k‖ ^ (2 : ℝ) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦
          Real.rpow_nonneg (norm_nonneg _) _).mp hi k (Finset.mem_univ k)
      have hnorm0 : ‖(submatrixCols A I * XBar - B) i k‖ = 0 := by
        by_contra hne
        have hpos : 0 < ‖(submatrixCols A I * XBar - B) i k‖ :=
          lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
        exact (Real.rpow_pos_of_pos hpos 2).ne' hik
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    · exact Finset.sum_nonneg fun i' _ ↦
        Finset.sum_nonneg fun k' _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    · norm_num
  · intro heq
    rw [heq, sub_self, norm_zero]

/-- When the columns of $A_{\mathcal{I}}$ are linearly independent and
$\mathrm{Supp}_{\mathrm{row}}(X_0) \subseteq \mathcal{I}$, the restricted system
$A_{\mathcal{I}} \bar{X} = AX_0$ (`\eqref{Eq:AIXB}`) has the unique solution
$\bar{X} = \mathrm{restrictRows}\ X_0\ \mathcal{I}$, so zero-padding reconstructs $X_0$. -/
theorem eq_restrictRows_of_submatrixCols_mul_eq {A : Matrix (Fin m) (Fin n) ℝ}
    {I : Finset (Fin n)} (hLI : LinearIndependent ℝ (fun j : I ↦ A.col j.1))
    {X₀ : Matrix (Fin n) (Fin r) ℝ} (hsupp : Matrix.nonzeroRowFinset X₀ ⊆ I)
    {XBar : Matrix I (Fin r) ℝ} (hsol : submatrixCols A I * XBar = A * X₀) :
    XBar = restrictRows X₀ I ∧ extendRows I XBar = X₀ := by
  have hcol : ∀ k : Fin r, ∀ j : I, XBar j k = restrictRows X₀ I j k := by
    intro k
    have hmul : A.mulVec ((extendRows I XBar).col k) = A.mulVec (X₀.col k) := by
      rw [← col_mul, ← col_mul, mul_extendRows_eq_submatrixCols_mul, hsol]
    have hsum : ∑ j : I, (XBar j k - restrictRows X₀ I j k) • A.col j.1 = 0 := by
      ext i
      have hi := congr_fun hmul i
      simp only [Matrix.mulVec, dotProduct, Matrix.col_apply] at hi
      rw [Finset.sum_apply, Pi.zero_apply]
      simp only [Pi.smul_apply, Matrix.col_apply, smul_eq_mul, restrictRows_apply]
      have hsplit : ∑ j : Fin n, A i j * extendRows I XBar j k =
          ∑ j : I, A i j.1 * XBar j k := by
        rw [← Finset.sum_subset (Finset.subset_univ I) fun j _ hj ↦ by
          rw [extendRows_apply_of_notMem XBar hj, mul_zero]]
        rw [← Finset.sum_coe_sort I (fun j ↦ A i j * extendRows I XBar j k)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [extendRows_apply_of_mem XBar j.2]
      rw [hsplit] at hi
      have hsplit0 : ∑ j : Fin n, A i j * X₀ j k = ∑ j : I, A i j.1 * X₀ j.1 k := by
        rw [← Finset.sum_subset (Finset.subset_univ I) fun j _ hj ↦ ?_]
        · rw [← Finset.sum_coe_sort I (fun j ↦ A i j * X₀ j k)]
        · have hnot : j ∉ Matrix.nonzeroRowFinset X₀ := fun hmem ↦ hj (hsupp hmem)
          rw [Matrix.mem_nonzeroRowFinset_iff_row_ne_zero, not_not] at hnot
          have h0 := congr_fun hnot k
          rw [Matrix.row_apply, Pi.zero_apply] at h0
          rw [h0, mul_zero]
      rw [hsplit0] at hi
      have hsub_sum : ∑ j : I, (XBar j k - X₀ j.1 k) * A i j.1 =
          (∑ j : I, A i j.1 * XBar j k) - ∑ j : I, A i j.1 * X₀ j.1 k := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsub_sum, hi, sub_self]
    have hall := (Fintype.linearIndependent_iff.mp hLI)
      (fun j ↦ XBar j k - restrictRows X₀ I j k) hsum
    intro j
    exact sub_eq_zero.mp (hall j)
  have hXBar : XBar = restrictRows X₀ I := by
    ext j k
    exact hcol k j
  exact ⟨hXBar, hXBar ▸ extendRows_restrictRows_of_nonzeroRowFinset_subset hsupp⟩

end SubmatrixRestriction

section BoostedL1Algorithm

variable {m n r : ℕ}

/-- Acceptance condition of one iteration of the Boosted $\ell_1$ algorithm
(`\label{Alg:BoostedL1}`, `vdBergFriedlander09.tex:851–857`): given candidate single-measurement
solution $x^*$ with support $\mathcal{I} = \mathrm{Supp}(x^*)$, check $|\mathcal{I}| < m / 2$
(i.e. $2 |\mathcal{I}| < m$) and existence of $\bar{X}$ solving $A_{\mathcal{I}} \bar{X} = B$. -/
def BoostedL1StepSuccess (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin m) (Fin r) ℝ)
    (xStar : Fin n → ℝ) : Prop :=
  2 * (vecSupport xStar).card < m ∧
    ∃ XBar : Matrix (vecSupport xStar) (Fin r) ℝ,
      submatrixCols A (vecSupport xStar) * XBar = B

lemma boostedL1StepSuccess_def (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin m) (Fin r) ℝ)
    (xStar : Fin n → ℝ) :
    BoostedL1StepSuccess A B xStar ↔
      2 * (vecSupport xStar).card < m ∧
        ∃ XBar : Matrix (vecSupport xStar) (Fin r) ℝ,
          submatrixCols A (vecSupport xStar) * XBar = B :=
  Iff.rfl

/-- Boosted $\ell_1$ succeeds on $B = AX_0$ if some column
$k \in \{1, \ldots, r\}$ admits an $\ell_1$ minimizer $x^*$ of `\eqref{Eq:L1i}` satisfying
`BoostedL1StepSuccess A B xStar`. -/
def BoostedL1Succeeds (A : Matrix (Fin m) (Fin n) ℝ) (X₀ : Matrix (Fin n) (Fin r) ℝ) : Prop :=
  ∃ k : Fin r, ∃ xStar : Fin n → ℝ,
    IsL1Minimizer A ((A * X₀).col k) xStar ∧
    BoostedL1StepSuccess A (A * X₀) xStar

lemma boostedL1Succeeds_def (A : Matrix (Fin m) (Fin n) ℝ) (X₀ : Matrix (Fin n) (Fin r) ℝ) :
    BoostedL1Succeeds A X₀ ↔
      ∃ k : Fin r, ∃ xStar : Fin n → ℝ,
        IsL1Minimizer A ((A * X₀).col k) xStar ∧
        BoostedL1StepSuccess A (A * X₀) xStar :=
  Iff.rfl

/-- Sequential `for k = 1, ..., r` execution of `\label{Alg:BoostedL1}`
(`vdBergFriedlander09.tex:848–860`): scanning columns $0, 1, \ldots, s - 1$ in order returns
success as soon as the first step $k < s$ achieves `BoostedL1StepSuccess`. -/
def BoostedL1LoopSucceeds (A : Matrix (Fin m) (Fin n) ℝ) (X₀ : Matrix (Fin n) (Fin r) ℝ) :
    ℕ → Prop
  | 0 => False
  | s + 1 =>
      BoostedL1LoopSucceeds A X₀ s ∨
        ∃ hk : s < r, ∃ xStar : Fin n → ℝ,
          IsL1Minimizer A ((A * X₀).col ⟨s, hk⟩) xStar ∧
          BoostedL1StepSuccess A (A * X₀) xStar

lemma boostedL1LoopSucceeds_iff_exists_lt (A : Matrix (Fin m) (Fin n) ℝ)
    (X₀ : Matrix (Fin n) (Fin r) ℝ) (s : ℕ) :
    BoostedL1LoopSucceeds A X₀ s ↔
      ∃ k : Fin r, k.1 < s ∧ ∃ xStar : Fin n → ℝ,
        IsL1Minimizer A ((A * X₀).col k) xStar ∧
        BoostedL1StepSuccess A (A * X₀) xStar := by
  induction s with
  | zero => simp [BoostedL1LoopSucceeds]
  | succ s ih =>
      simp only [BoostedL1LoopSucceeds, ih]
      constructor
      · rintro (⟨k, hlt, xStar, hmin, hstep⟩ | ⟨hk, xStar, hmin, hstep⟩)
        · exact ⟨k, Nat.lt_succ_of_lt hlt, xStar, hmin, hstep⟩
        · exact ⟨⟨s, hk⟩, Nat.lt_succ_self s, xStar, hmin, hstep⟩
      · rintro ⟨k, hlt, xStar, hmin, hstep⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
        · exact Or.inl ⟨k, hlt', xStar, hmin, hstep⟩
        · exact Or.inr ⟨k.2, xStar, hmin, hstep⟩

/-- The sequential `for k = 1, ..., r` loop in `\label{Alg:BoostedL1}` succeeds if and only
if `BoostedL1Succeeds A X₀` holds. -/
theorem boostedL1LoopSucceeds_iff_boostedL1Succeeds
    (A : Matrix (Fin m) (Fin n) ℝ) (X₀ : Matrix (Fin n) (Fin r) ℝ) :
    BoostedL1LoopSucceeds A X₀ r ↔ BoostedL1Succeeds A X₀ := by
  rw [boostedL1LoopSucceeds_iff_exists_lt, boostedL1Succeeds_def]
  exact ⟨fun ⟨k, _, h⟩ ↦ ⟨k, h⟩, fun ⟨k, h⟩ ↦ ⟨k, k.2, h⟩⟩

/-- **Exactness of Boosted $\ell_1$ reconstruction** (`vdBergFriedlander09.tex:798–802`, `851–857`):
whenever $A$ has columns in general linear position (`Matrix.InGeneralLinearPosition A`),
$|\mathrm{Supp}_{\mathrm{row}}(X_0)| < m / 2$, and any step with $|\mathrm{Supp}(x^*)| < m / 2$
solves $A_{\mathrm{Supp}(x^*)} \bar{X} = AX_0$, the zero-padded matrix
$X^* = \mathrm{extendRows}\ (\mathrm{Supp}(x^*))\ \bar{X}$ is guaranteed to equal $X_0$. -/
theorem boostedL1_reconstructs_exact {A : Matrix (Fin m) (Fin n) ℝ}
    (hgp : A.InGeneralLinearPosition)
    {X₀ : Matrix (Fin n) (Fin r) ℝ} (hsupp₀ : 2 * (Matrix.nonzeroRowFinset X₀).card < m)
    {xStar : Fin n → ℝ} (hcard : 2 * (vecSupport xStar).card < m)
    {XBar : Matrix (vecSupport xStar) (Fin r) ℝ}
    (hsol : submatrixCols A (vecSupport xStar) * XBar = A * X₀) :
    extendRows (vecSupport xStar) XBar = X₀ := by
  let U : Finset (Fin n) := vecSupport xStar ∪ Matrix.nonzeroRowFinset X₀
  have hU_card : U.card ≤ m := by
    calc
      U.card ≤ (vecSupport xStar).card + (Matrix.nonzeroRowFinset X₀).card :=
        Finset.card_union_le _ _
      _ ≤ m := by omega
  have hLI : LinearIndependent ℝ (fun j : U ↦ A.col j.1) :=
    (Matrix.inGeneralLinearPosition_iff A).mp hgp U (by simpa using hU_card)
  have hsub1 : Matrix.nonzeroRowFinset (extendRows (vecSupport xStar) XBar) ⊆ U :=
    (nonzeroRowFinset_extendRows_subset _ _).trans Finset.subset_union_left
  have hsub2 : Matrix.nonzeroRowFinset X₀ ⊆ U := Finset.subset_union_right
  have hAX : A * extendRows (vecSupport xStar) XBar = A * X₀ := by
    rw [mul_extendRows_eq_submatrixCols_mul, hsol]
  have heq1 := (eq_restrictRows_of_submatrixCols_mul_eq hLI hsub1
    (by rw [← mul_extendRows_eq_submatrixCols_mul,
      extendRows_restrictRows_of_nonzeroRowFinset_subset hsub1, hAX])).2
  have heq2 := (eq_restrictRows_of_submatrixCols_mul_eq hLI hsub2
    (submatrixCols_mul_restrictRows_of_nonzeroRowFinset_subset A hsub2)).2
  have hrest_eq : restrictRows (extendRows (vecSupport xStar) XBar) U = restrictRows X₀ U := by
    exact (eq_restrictRows_of_submatrixCols_mul_eq hLI hsub2
      (by rw [← mul_extendRows_eq_submatrixCols_mul,
        extendRows_restrictRows_of_nonzeroRowFinset_subset hsub1, hAX])).1
  rw [← heq1, ← heq2, hrest_eq]

/-- **Sufficient condition for Boosted $\ell_1$ recovery** (`vdBergFriedlander09.tex:790–808`):
if $A$ has columns in general linear position, $|\mathrm{Supp}_{\mathrm{row}}(X_0)| < m / 2$, and at
least one column $X_0^{\downarrow k}$ has full row support
$\mathrm{Supp}(X_0^{\downarrow k}) = \mathrm{Supp}_{\mathrm{row}}(X_0)$ and is uniquely recovered
by $\ell_1$, then Boosted $\ell_1$ succeeds on column $k$ and reconstructs $X^* = X_0$. -/
theorem boostedL1_recovers_of_col_uniqueL1Recovery {A : Matrix (Fin m) (Fin n) ℝ}
    (hgp : A.InGeneralLinearPosition)
    {X₀ : Matrix (Fin n) (Fin r) ℝ} (hsupp₀ : 2 * (Matrix.nonzeroRowFinset X₀).card < m)
    {k : Fin r} (hcol_supp : vecSupport (X₀.col k) = Matrix.nonzeroRowFinset X₀)
    (huniq : UniqueL1Recovery A (X₀.col k)) :
    BoostedL1Succeeds A X₀ ∧
      ∀ (xStar : Fin n → ℝ), IsL1Minimizer A ((A * X₀).col k) xStar →
        BoostedL1StepSuccess A (A * X₀) xStar ∧
          ∀ XBar : Matrix (vecSupport xStar) (Fin r) ℝ,
            submatrixCols A (vecSupport xStar) * XBar = A * X₀ →
            extendRows (vecSupport xStar) XBar = X₀ := by
  have hstep_col : BoostedL1StepSuccess A (A * X₀) (X₀.col k) := by
    refine ⟨hcol_supp ▸ hsupp₀, restrictRows X₀ (vecSupport (X₀.col k)), ?_⟩
    exact submatrixCols_mul_restrictRows_of_nonzeroRowFinset_subset A
      (hcol_supp ▸ Finset.Subset.refl _)
  have hall_min : ∀ (xStar : Fin n → ℝ), IsL1Minimizer A ((A * X₀).col k) xStar →
      BoostedL1StepSuccess A (A * X₀) xStar ∧
        ∀ XBar : Matrix (vecSupport xStar) (Fin r) ℝ,
          submatrixCols A (vecSupport xStar) * XBar = A * X₀ →
          extendRows (vecSupport xStar) XBar = X₀ := by
    intro xStar hxStar
    rw [isL1Minimizer_def] at hxStar
    have hx_eq : xStar = X₀.col k := by
      by_contra hne
      have hlt := ((uniqueL1Recovery_def A (X₀.col k)).mp huniq) xStar
        (col_mul A X₀ k ▸ hxStar.1) hne
      exact hlt.not_ge (hxStar.2 (X₀.col k) (col_mul A X₀ k).symm)
    subst hx_eq
    refine ⟨hstep_col, fun XBar hsol ↦ ?_⟩
    exact boostedL1_reconstructs_exact hgp hsupp₀ (hcol_supp ▸ hsupp₀) hsol
  exact ⟨⟨k, X₀.col k,
    (col_mul A X₀ k).symm ▸ huniq.isL1Minimizer, hstep_col⟩, hall_min⟩

end BoostedL1Algorithm

section BoostedL1Probability

variable {m n : ℕ}

/-- The set of $r$-tuples of sign patterns on $\mathcal{I}$ for which every column fails
$\ell_1$ recovery (`vdBergFriedlander09.tex:811–812`). -/
noncomputable def boostedL1FailSignPatterns (A : Matrix (Fin m) (Fin n) ℝ)
    (I : Finset (Fin n)) (r : ℕ) : Finset (Fin r → (I → Bool)) := by
  classical
  exact Fintype.piFinset fun _ ↦ (Finset.univ \ recoverableSignPatterns A I)

@[simp]
lemma mem_boostedL1FailSignPatterns_iff {A : Matrix (Fin m) (Fin n) ℝ}
    {I : Finset (Fin n)} {r : ℕ} {σ : Fin r → (I → Bool)} :
    σ ∈ boostedL1FailSignPatterns A I r ↔
      ∀ k : Fin r, σ k ∉ recoverableSignPatterns A I := by
  classical
  simp [boostedL1FailSignPatterns]

/-- Expected recovery rate $P_{\ell_1^B}(A, \mathcal{I}, r)$ of Boosted $\ell_1$ for an
$n \times r$ matrix supported on $\mathcal{I}$ with independent uniform random signs
(`\label{Eq:PBoostedL1}`, `vdBergFriedlander09.tex:816–818`). -/
noncomputable def boostedL1RecoveryProb (A : Matrix (Fin m) (Fin n) ℝ)
    (I : Finset (Fin n)) (r : ℕ) : ℝ :=
  1 - ((boostedL1FailSignPatterns A I r).card : ℝ) / (2 ^ (r * I.card) : ℝ)

lemma boostedL1RecoveryProb_def (A : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin n)) (r : ℕ) :
    boostedL1RecoveryProb A I r =
      1 - ((boostedL1FailSignPatterns A I r).card : ℝ) / (2 ^ (r * I.card) : ℝ) := by
  unfold boostedL1RecoveryProb; rfl

/-- **Boosted $\ell_1$ recovery probability formula** (`\label{Eq:PBoostedL1}`,
`vdBergFriedlander09.tex:817`):
$$P_{\ell_1^B}(A, \mathcal{I}, r) = 1 - \bigl[1 - P_{\ell_1}(A, \mathcal{I})\bigr]^r.$$ -/
theorem boostedL1RecoveryProb_eq (A : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin n)) (r : ℕ) :
    boostedL1RecoveryProb A I r = 1 - (1 - l1RecoveryProb A I) ^ r := by
  rw [boostedL1RecoveryProb_def, l1RecoveryProb_def]
  congr 1
  have hfail_card : (boostedL1FailSignPatterns A I r).card =
      (2 ^ I.card - (recoverableSignPatterns A I).card) ^ r := by
    classical
    have hsdiff : (Finset.univ \ recoverableSignPatterns A I).card =
        2 ^ I.card - (recoverableSignPatterns A I).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_pi]
      simp
    simp [boostedL1FailSignPatterns, hsdiff]
  have hle : (recoverableSignPatterns A I).card ≤ 2 ^ I.card := by
    calc
      (recoverableSignPatterns A I).card ≤ Fintype.card (I → Bool) := Finset.card_le_univ _
      _ = 2 ^ I.card := by simp [Fintype.card_pi]
  rw [hfail_card, Nat.cast_pow, Nat.cast_sub hle, pow_mul', Nat.cast_pow, ← div_pow, sub_div,
    Nat.cast_ofNat, div_self (by positivity)]

/-- Boosted $\ell_1$ recovery probability increases monotonically with the number of
observations $r$ (`vdBergFriedlander09.tex:810–818`, `1369–1372`). -/
theorem boostedL1RecoveryProb_mono_r (A : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin n))
    {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    boostedL1RecoveryProb A I r₁ ≤ boostedL1RecoveryProb A I r₂ := by
  rw [boostedL1RecoveryProb_eq, boostedL1RecoveryProb_eq]
  have h0 : 0 ≤ 1 - l1RecoveryProb A I := sub_nonneg.mpr (l1RecoveryProb_le_one A I)
  have h1 : 1 - l1RecoveryProb A I ≤ 1 := sub_le_self _ (l1RecoveryProb_nonneg A I)
  linarith [pow_le_pow_of_le_one h0 h1 hr]

private lemma pow_add_one_sub_pow_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ {r : ℕ}, 1 ≤ r → p ^ r + (1 - p) ^ r ≤ 1
  | 0, hr => by omega
  | 1, _ => by ring_nf; exact le_rfl
  | r + 2, _ => by
      have ih := pow_add_one_sub_pow_le_one hp0 hp1 (r := r + 1) (by omega)
      have h1 : p ^ (r + 2) ≤ p ^ (r + 1) := by
        rw [pow_succ]
        exact mul_le_of_le_one_right (pow_nonneg hp0 _) hp1
      have h2 : (1 - p) ^ (r + 2) ≤ (1 - p) ^ (r + 1) := by
        rw [pow_succ]
        exact mul_le_of_le_one_right (pow_nonneg (sub_nonneg.mpr hp1) _)
          (sub_le_self _ hp0)
      linarith

/-- For every number of observations $r \ge 1$, Boosted $\ell_1$ achieves recovery probability
at least that of $\ell_{1,1}$ (`vdBergFriedlander09.tex:810–818`). -/
theorem l11RecoveryProb_le_boostedL1RecoveryProb (A : Matrix (Fin m) (Fin n) ℝ)
    (I : Finset (Fin n)) {r : ℕ} (hr : 1 ≤ r) :
    l11RecoveryProb A I r ≤ boostedL1RecoveryProb A I r := by
  rw [l11RecoveryProb_eq_pow, boostedL1RecoveryProb_eq]
  have h := pow_add_one_sub_pow_le_one (l1RecoveryProb_nonneg A I) (l1RecoveryProb_le_one A I) hr
  linarith

end BoostedL1Probability

end Papers.arxiv_0904_2051
