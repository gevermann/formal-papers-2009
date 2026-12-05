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

public import Papers.arxiv_0904_2051.Basic

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovery Using Sums of Row Norms and Mixed $\ell_{1,1}$ Decomposition

Formalizes Section 3 (up to Subsection 3.1.1) of Ewout van den Berg and Michael P. Friedlander,
*Joint-sparse recovery from multiple measurements* (`arXiv:0904.2051v1`), built directly on
canonical `Mathlib` and `PaperLib` carriers (`Seminorm.IsDefinite`, `Matrix.nonzeroRowFinset`,
`Matrix.row`, `Matrix.col`, `LinearMap.ker A.mulVecLin`, and `Matrix.entryL1Norm`):

1. **Sum-of-row-norms MMV formulation and row support (`vdBergFriedlander09.tex:360–374`)**:
   - `mem_nonzeroRowFinset_iff_seminorm_ne_zero`: for any definite vector norm $\nu$ on
     $\mathbb{R}^r$ (`ν.IsDefinite`), the row support $\{j \mid \nu(X^{j\rightarrow}) \neq 0\}$
     coincides with `Matrix.nonzeroRowFinset X`.
   - `sumOfRowNorms`, `IsRowNormMinimizer`, `UniqueRowNormRecovery`, and
     `UniformRowNormRecoveryOn`.
2. **Null-space characterization for sums of row norms (`vdBergFriedlander09.tex:376–417`)**:
   - **Theorem 3.1** (`uniformRowNormRecoveryOn_iff_nullSpace`): necessary and sufficient
     null-space condition for uniform
     MMV recovery under an arbitrary definite vector norm $\nu$ (quantifying over all nonzero
     $Z$ with $AZ = 0$), together with `nullSpace_all_nonzero_cols_of_uniformRowNormRecoveryOn`
     and the full-rank $4 \times 7$, $r = 4$ counterexample
     `thm31_all_nonzero_cols_counterexample` showing that restricting the quantifier to matrices
     with every column nonzero does not suffice for general vector norms.
3. **Separability of $\ell_{1,1}$ and implication theorem (`vdBergFriedlander09.tex:419–466`)**:
   - `l11Norm` (`l11Norm_eq_entryL1Norm`, `l11Norm_eq_sum_col_l1Norm`), `IsL11Minimizer`,
     `UniqueL11Recovery`, `UniformL11RecoveryOn`,
     `uniqueL11Recovery_iff_forall_col_uniqueL1Recovery`, and
     `uniformL11RecoveryOn_iff_uniformL1RecoveryOn`.
   - **Theorem 3.2** (`uniformL11RecoveryOn_of_uniformRowNormRecoveryOn`): uniform recovery on
     $\mathcal{I}$ using sums of row norms for any definite vector norm implies uniform recovery on
     $\mathcal{I}$ using $\ell_{1,1}$.

## Main declarations

- `Papers.arxiv_0904_2051.sumOfRowNorms`,
  `Papers.arxiv_0904_2051.IsRowNormMinimizer`,
  `Papers.arxiv_0904_2051.UniqueRowNormRecovery`,
  `Papers.arxiv_0904_2051.UniformRowNormRecoveryOn`
- `Papers.arxiv_0904_2051.uniformRowNormRecoveryOn_iff_nullSpace`,
  `Papers.arxiv_0904_2051.nullSpace_all_nonzero_cols_of_uniformRowNormRecoveryOn`,
  `Papers.arxiv_0904_2051.thm31_all_nonzero_cols_counterexample`
- `Papers.arxiv_0904_2051.l11Norm`, `Papers.arxiv_0904_2051.l11Norm_eq_entryL1Norm`,
  `Papers.arxiv_0904_2051.IsL11Minimizer`, `Papers.arxiv_0904_2051.UniqueL11Recovery`,
  `Papers.arxiv_0904_2051.UniformL11RecoveryOn`,
  `Papers.arxiv_0904_2051.uniqueL11Recovery_iff_forall_col_uniqueL1Recovery`,
  `Papers.arxiv_0904_2051.uniformL11RecoveryOn_iff_uniformL1RecoveryOn`,
  `Papers.arxiv_0904_2051.uniformL11RecoveryOn_of_uniformRowNormRecoveryOn`

## Source correspondence

- `\label{Sec:SumOfRowNorms}`, `\label{Eq:SumOfNorms}` (`vdBergFriedlander09.tex:360–372`):
  `mem_nonzeroRowFinset_iff_seminorm_ne_zero`, `sumOfRowNorms`, `IsRowNormMinimizer`,
  `UniqueRowNormRecovery`, `UniformRowNormRecoveryOn`.
- `\label{Thm:NullSpaceMMV}`, `\label{Eq:NullSpaceCond}` (`vdBergFriedlander09.tex:376–417`):
  `uniformRowNormRecoveryOn_iff_nullSpace`,
  `nullSpace_all_nonzero_cols_of_uniformRowNormRecoveryOn`,
  `thm31_all_nonzero_cols_counterexample`.
- `\label{Thm:SumNormsImplication}` (`vdBergFriedlander09.tex:419–466`):
  `l11Norm`, `l11Norm_eq_entryL1Norm`, `l11Norm_eq_sum_col_l1Norm`,
  `uniqueL11Recovery_iff_forall_col_uniqueL1Recovery`,
  `uniformL11RecoveryOn_iff_uniformL1RecoveryOn`,
  `uniformL11RecoveryOn_of_uniformRowNormRecoveryOn`.

## Formalization Notes

- **Theorem 3.1 (`\label{Thm:NullSpaceMMV}`, `vdBergFriedlander09.tex:376–388`)**: states the
  null-space condition `\eqref{Eq:NullSpaceCond}` as holding "for all $Z$ with columns
  $Z^{\downarrow k} \in \mathrm{Ker}(A) \setminus \{0\}$" (and writes "$k$ be a positive integer"
  in line 377 for the column count $r$). For general vector norms $\nu$ on $\mathbb{R}^r$,
  excluding matrices $Z \neq 0$ with $AZ = 0$ that have some identically zero columns is too weak
  for the sufficiency direction: in `thm31_all_nonzero_cols_counterexample` ($m = 4$, $n = 7$,
  $r = 4$, full row rank $4$, $\mathcal{I} = \{0, 1, 2\}$), `\eqref{Eq:NullSpaceCond}` holds
  strictly for every $Z$ whose columns all lie in $\mathrm{Ker}(A) \setminus \{0\}$, yet uniform
  recovery on $\mathcal{I}$ fails because $X_0 = \mathrm{diag}(1, 1, 1)$ padded with a zero column
  and $4$ zero rows is tied with $X_0 - Z_0$ where column $4$ of $Z_0$ is zero. Quantifying over
  all $Z \neq 0$ with $AZ = 0$ gives the exact characterization
  `uniformRowNormRecoveryOn_iff_nullSpace`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_0904_2051

section SumOfRowNorms

variable {m n r : ℕ}

/-- For any definite vector norm $\nu$ on $\mathbb{R}^r$ (`ν.IsDefinite`), the row support
$\{j \mid \nu(X^{j\rightarrow}) \neq 0\}$ (`vdBergFriedlander09.tex:371`) coincides with
`Matrix.nonzeroRowFinset X`. -/
lemma mem_nonzeroRowFinset_iff_seminorm_ne_zero {ν : Seminorm ℝ (Fin r → ℝ)}
    (hν : ν.IsDefinite) (X : Matrix (Fin n) (Fin r) ℝ) (j : Fin n) :
    j ∈ X.nonzeroRowFinset ↔ ν (X.row j) ≠ 0 := by
  rw [Matrix.mem_nonzeroRowFinset_iff_row_ne_zero, not_iff_not, hν.eq_zero_iff]

/-- The sum-of-row-norms objective $\sum_{j=1}^n \|X^{j\rightarrow}\|$ for a vector norm $\nu$
on $\mathbb{R}^r$ (`\label{Eq:SumOfNorms}`, `vdBergFriedlander09.tex:366`). -/
def sumOfRowNorms (ν : Seminorm ℝ (Fin r → ℝ)) (X : Matrix (Fin n) (Fin r) ℝ) : ℝ :=
  ∑ j : Fin n, ν (X.row j)

lemma sumOfRowNorms_def (ν : Seminorm ℝ (Fin r → ℝ)) (X : Matrix (Fin n) (Fin r) ℝ) :
    sumOfRowNorms ν X = ∑ j : Fin n, ν (X.row j) := by
  unfold sumOfRowNorms; rfl

@[simp]
lemma sumOfRowNorms_zero (ν : Seminorm ℝ (Fin r → ℝ)) :
    sumOfRowNorms ν (0 : Matrix (Fin n) (Fin r) ℝ) = 0 := by
  have hrow0 : ∀ j : Fin n, (0 : Matrix (Fin n) (Fin r) ℝ).row j = 0 := fun _ ↦ by
    ext k; simp [Matrix.row_apply]
  simp [sumOfRowNorms_def, hrow0]

@[simp]
lemma sumOfRowNorms_neg (ν : Seminorm ℝ (Fin r → ℝ)) (X : Matrix (Fin n) (Fin r) ℝ) :
    sumOfRowNorms ν (-X) = sumOfRowNorms ν X := by
  rw [sumOfRowNorms_def, sumOfRowNorms_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hneg : (-X).row j = -X.row j := rfl
  rw [hneg, map_neg_eq_map]

lemma sumOfRowNorms_nonneg (ν : Seminorm ℝ (Fin r → ℝ)) (X : Matrix (Fin n) (Fin r) ℝ) :
    0 ≤ sumOfRowNorms ν X :=
  Finset.sum_nonneg fun j _ ↦ apply_nonneg ν (X.row j)

lemma sumOfRowNorms_smul (ν : Seminorm ℝ (Fin r → ℝ)) (c : ℝ) (X : Matrix (Fin n) (Fin r) ℝ) :
    sumOfRowNorms ν (c • X) = |c| * sumOfRowNorms ν X := by
  rw [sumOfRowNorms_def, sumOfRowNorms_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsmul : (c • X).row j = c • X.row j := rfl
  rw [hsmul, map_smul_eq_mul, Real.norm_eq_abs]

lemma sumOfRowNorms_add_le (ν : Seminorm ℝ (Fin r → ℝ)) (X Y : Matrix (Fin n) (Fin r) ℝ) :
    sumOfRowNorms ν (X + Y) ≤ sumOfRowNorms ν X + sumOfRowNorms ν Y := by
  rw [sumOfRowNorms_def, sumOfRowNorms_def, sumOfRowNorms_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦ map_add_le_add ν (X.row j) (Y.row j)

/-- A matrix $X^*$ is a minimizer of the sum-of-row-norms problem `\eqref{Eq:SumOfNorms}`
if $AX^* = B$ and $\sum_j \nu((X^*)^{j\rightarrow}) \le \sum_j \nu(X^{j\rightarrow})$ for all
$X$ with $AX = B$. -/
def IsRowNormMinimizer (ν : Seminorm ℝ (Fin r → ℝ)) (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin r) ℝ) (XStar : Matrix (Fin n) (Fin r) ℝ) : Prop :=
  A * XStar = B ∧ ∀ X : Matrix (Fin n) (Fin r) ℝ, A * X = B →
    sumOfRowNorms ν XStar ≤ sumOfRowNorms ν X

lemma isRowNormMinimizer_def (ν : Seminorm ℝ (Fin r → ℝ)) (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin r) ℝ) (XStar : Matrix (Fin n) (Fin r) ℝ) :
    IsRowNormMinimizer ν A B XStar ↔
      A * XStar = B ∧ ∀ X : Matrix (Fin n) (Fin r) ℝ, A * X = B →
        sumOfRowNorms ν XStar ≤ sumOfRowNorms ν X := Iff.rfl

/-- A matrix $X_0 \in \mathbb{R}^{n \times r}$ is uniquely recovered from $B = AX_0$ using the
sum-of-row-norms problem `\eqref{Eq:SumOfNorms}` if every $X \neq X_0$ with $AX = AX_0$ has
strictly larger objective value. -/
def UniqueRowNormRecovery (ν : Seminorm ℝ (Fin r → ℝ)) (A : Matrix (Fin m) (Fin n) ℝ)
    (X₀ : Matrix (Fin n) (Fin r) ℝ) : Prop :=
  ∀ X : Matrix (Fin n) (Fin r) ℝ, A * X = A * X₀ → X ≠ X₀ →
    sumOfRowNorms ν X₀ < sumOfRowNorms ν X

lemma uniqueRowNormRecovery_def (ν : Seminorm ℝ (Fin r → ℝ)) (A : Matrix (Fin m) (Fin n) ℝ)
    (X₀ : Matrix (Fin n) (Fin r) ℝ) :
    UniqueRowNormRecovery ν A X₀ ↔
      ∀ X : Matrix (Fin n) (Fin r) ℝ, A * X = A * X₀ → X ≠ X₀ →
        sumOfRowNorms ν X₀ < sumOfRowNorms ν X := Iff.rfl

lemma uniqueRowNormRecovery_iff_ker {ν : Seminorm ℝ (Fin r → ℝ)}
    {A : Matrix (Fin m) (Fin n) ℝ} {X₀ : Matrix (Fin n) (Fin r) ℝ} :
    UniqueRowNormRecovery ν A X₀ ↔
      ∀ Z : Matrix (Fin n) (Fin r) ℝ, A * Z = 0 → Z ≠ 0 →
        sumOfRowNorms ν X₀ < sumOfRowNorms ν (X₀ + Z) := by
  rw [uniqueRowNormRecovery_def]
  constructor
  · intro h Z hAZ hZne
    refine h (X₀ + Z) ?_ (fun heq ↦ hZne (by simpa using congr_arg (· - X₀) heq))
    rw [Matrix.mul_add, hAZ, add_zero]
  · intro h X hAX hne
    have hAZ : A * (X - X₀) = 0 := by rw [Matrix.mul_sub, hAX, sub_self]
    simpa using h (X - X₀) hAZ (sub_ne_zero.mpr hne)

lemma UniqueRowNormRecovery.isRowNormMinimizer {ν : Seminorm ℝ (Fin r → ℝ)}
    {A : Matrix (Fin m) (Fin n) ℝ} {X₀ : Matrix (Fin n) (Fin r) ℝ}
    (h : UniqueRowNormRecovery ν A X₀) : IsRowNormMinimizer ν A (A * X₀) X₀ := by
  refine ⟨rfl, fun X hX ↦ ?_⟩
  by_cases hne : X = X₀
  · subst hne; exact le_rfl
  · exact (h X hX hne).le

/-- Uniform recovery of all $X_0 \in \mathbb{R}^{n \times r}$ with
$\mathrm{Supp}_{\mathrm{row}}(X_0) \subseteq \mathcal{I}$ using the sum-of-row-norms problem
`\eqref{Eq:SumOfNorms}` (`vdBergFriedlander09.tex:379–382`). -/
def UniformRowNormRecoveryOn (ν : Seminorm ℝ (Fin r → ℝ)) (A : Matrix (Fin m) (Fin n) ℝ)
    (I : Finset (Fin n)) : Prop :=
  ∀ X₀ : Matrix (Fin n) (Fin r) ℝ, X₀.nonzeroRowFinset ⊆ I → UniqueRowNormRecovery ν A X₀

lemma uniformRowNormRecoveryOn_def (ν : Seminorm ℝ (Fin r → ℝ)) (A : Matrix (Fin m) (Fin n) ℝ)
    (I : Finset (Fin n)) :
    UniformRowNormRecoveryOn ν A I ↔
      ∀ X₀ : Matrix (Fin n) (Fin r) ℝ, X₀.nonzeroRowFinset ⊆ I → UniqueRowNormRecovery ν A X₀ :=
  Iff.rfl

lemma mul_eq_zero_iff_forall_col_mem_ker (A : Matrix (Fin m) (Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin r) ℝ) :
    A * Z = 0 ↔ ∀ k : Fin r, Z.col k ∈ LinearMap.ker A.mulVecLin := by
  constructor
  · intro h k
    rw [LinearMap.mem_ker]
    ext i
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.col_apply] using
      congr_fun (congr_fun h i) k
  · intro h
    ext i k
    have hk : A.mulVec (Z.col k) = 0 := LinearMap.mem_ker.mp (h k)
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.col_apply] using congr_fun hk i

/-- **Theorem 3.1** (`\label{Thm:NullSpaceMMV}`,
`vdBergFriedlander09.tex:376–417`):
All $X_0 \in \mathbb{R}^{n \times r}$ with $\mathrm{Supp}_{\mathrm{row}}(X_0) \subseteq \mathcal{I}$
can be uniquely recovered from $B = AX_0$ using `\eqref{Eq:SumOfNorms}` if and only if for all
nonzero $Z \in \mathbb{R}^{n \times r}$ with columns in $\mathrm{Ker}(A)$ ($AZ = 0$),
$\sum_{j \in \mathcal{I}} \|Z^{j\rightarrow}\| < \sum_{j \notin \mathcal{I}} \|Z^{j\rightarrow}\|$.
-/
theorem uniformRowNormRecoveryOn_iff_nullSpace (ν : Seminorm ℝ (Fin r → ℝ))
    (A : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin n)) :
    UniformRowNormRecoveryOn ν A I ↔
      ∀ Z : Matrix (Fin n) (Fin r) ℝ, A * Z = 0 → Z ≠ 0 →
        ∑ j ∈ I, ν (Z.row j) < ∑ j ∈ Iᶜ, ν (Z.row j) := by
  rw [uniformRowNormRecoveryOn_def]
  constructor
  · intro hunif Z hAZ hZne
    let X : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun j k ↦ if j ∈ I then Z j k else 0
    have hX_supp : X.nonzeroRowFinset ⊆ I := by
      intro j hj
      rw [Matrix.mem_nonzeroRowFinset_iff_row_ne_zero] at hj
      by_contra hnot
      exact hj (by ext k; simp [X, hnot])
    have hrec := (uniqueRowNormRecovery_iff_ker.mp (hunif X hX_supp)) (-Z)
      (by rw [Matrix.mul_neg, hAZ, neg_zero]) (neg_ne_zero.mpr hZne)
    have hlhs : sumOfRowNorms ν X = ∑ j ∈ I, ν (Z.row j) := by
      rw [sumOfRowNorms_def, ← Finset.sum_add_sum_compl I]
      have h1 : ∑ j ∈ I, ν (X.row j) = ∑ j ∈ I, ν (Z.row j) :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [show X.row j = Z.row j by ext k; simp [X, hj]]
      have h2 : ∑ j ∈ Iᶜ, ν (X.row j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [show X.row j = 0 by ext k; simp [X, Finset.mem_compl.mp hj], map_zero]
      linarith
    have hrhs : sumOfRowNorms ν (X + -Z) = ∑ j ∈ Iᶜ, ν (Z.row j) := by
      rw [sumOfRowNorms_def, ← Finset.sum_add_sum_compl I]
      have h1 : ∑ j ∈ I, ν ((X + -Z).row j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hrow : (X + -Z).row j = 0 := by
            ext k; simp [X, hj]
          rw [hrow, map_zero]
      have h2 : ∑ j ∈ Iᶜ, ν ((X + -Z).row j) = ∑ j ∈ Iᶜ, ν (Z.row j) :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hrow : (X + -Z).row j = -Z.row j := by
            ext k; simp [X, Finset.mem_compl.mp hj]
          rw [hrow, map_neg_eq_map]
      linarith
    linarith
  · intro hns X hx_supp
    rw [uniqueRowNormRecovery_iff_ker]
    intro Z hAZ hZne
    have hlt := hns Z hAZ hZne
    have hI : ∑ j ∈ I, ν (X.row j) - ∑ j ∈ I, ν (Z.row j) ≤
        ∑ j ∈ I, ν ((X + Z).row j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hrow : X.row j = (X + Z).row j + -Z.row j := by ext k; simp
      have htri := map_add_le_add ν ((X + Z).row j) (-Z.row j)
      rw [← hrow, map_neg_eq_map] at htri
      linarith
    have hIc_X : ∑ j ∈ Iᶜ, ν (X.row j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hrow0 : X.row j = 0 := by
          by_contra hne
          exact Finset.mem_compl.mp hj
            (hx_supp ((Matrix.mem_nonzeroRowFinset_iff_row_ne_zero X j).mpr hne))
        rw [hrow0, map_zero]
    have hIc_XZ : ∑ j ∈ Iᶜ, ν ((X + Z).row j) = ∑ j ∈ Iᶜ, ν (Z.row j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hrow0 : X.row j = 0 := by
        by_contra hne
        exact Finset.mem_compl.mp hj
          (hx_supp ((Matrix.mem_nonzeroRowFinset_iff_row_ne_zero X j).mpr hne))
      have hrow : (X + Z).row j = Z.row j := by
        ext k; have hk := congr_fun hrow0 k; simp at hk ⊢; linarith
      rw [hrow]
    have hX_sum : sumOfRowNorms ν X = ∑ j ∈ I, ν (X.row j) := by
      rw [sumOfRowNorms_def, ← Finset.sum_add_sum_compl I, hIc_X, add_zero]
    have hXZ_sum : sumOfRowNorms ν (X + Z) =
        ∑ j ∈ I, ν ((X + Z).row j) + ∑ j ∈ Iᶜ, ν (Z.row j) := by
      rw [sumOfRowNorms_def, ← Finset.sum_add_sum_compl I, hIc_XZ]
    linarith

/-- Columnwise-nonzero specialization of Theorem 3.1 (`vdBergFriedlander09.tex:382–387`):
when $r \ge 1$ and uniform recovery holds on $\mathcal{I}$, every matrix $Z$ whose columns satisfy
$Z^{\downarrow k} \in \mathrm{Ker}(A) \setminus \{0\}$ satisfies `\eqref{Eq:NullSpaceCond}`. -/
theorem nullSpace_all_nonzero_cols_of_uniformRowNormRecoveryOn
    {ν : Seminorm ℝ (Fin r → ℝ)} {A : Matrix (Fin m) (Fin n) ℝ} {I : Finset (Fin n)}
    (hr : 0 < r) (hunif : UniformRowNormRecoveryOn ν A I)
    (Z : Matrix (Fin n) (Fin r) ℝ)
    (hcols : ∀ k : Fin r, Z.col k ∈ LinearMap.ker A.mulVecLin ∧ Z.col k ≠ 0) :
    ∑ j ∈ I, ν (Z.row j) < ∑ j ∈ Iᶜ, ν (Z.row j) := by
  have hAZ : A * Z = 0 :=
    (mul_eq_zero_iff_forall_col_mem_ker A Z).mpr fun k ↦ (hcols k).1
  have hZne : Z ≠ 0 := fun h0 ↦
    (hcols ⟨0, hr⟩).2 (by ext j; simp [h0])
  exact (uniformRowNormRecoveryOn_iff_nullSpace ν A I).mp hunif Z hAZ hZne

private noncomputable def thm31CounterNorm : Seminorm ℝ (Fin 4 → ℝ) where
  toFun v := max |v 0| (max |v 1| |v 2|) + |v 3|
  map_zero' := by simp
  add_le' u v := by
    have h0 : |u 0 + v 0| ≤ max |u 0| (max |u 1| |u 2|) + max |v 0| (max |v 1| |v 2|) :=
      (abs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
    have h1 : |u 1 + v 1| ≤ max |u 0| (max |u 1| |u 2|) + max |v 0| (max |v 1| |v 2|) :=
      (abs_add_le _ _).trans (add_le_add ((le_max_left _ _).trans (le_max_right _ _))
        ((le_max_left _ _).trans (le_max_right _ _)))
    have h2 : |u 2 + v 2| ≤ max |u 0| (max |u 1| |u 2|) + max |v 0| (max |v 1| |v 2|) :=
      (abs_add_le _ _).trans (add_le_add ((le_max_right _ _).trans (le_max_right _ _))
        ((le_max_right _ _).trans (le_max_right _ _)))
    have hmax : max |u 0 + v 0| (max |u 1 + v 1| |u 2 + v 2|) ≤
        max |u 0| (max |u 1| |u 2|) + max |v 0| (max |v 1| |v 2|) :=
      max_le h0 (max_le h1 h2)
    have h3 : |u 3 + v 3| ≤ |u 3| + |v 3| := abs_add_le _ _
    simp only [Pi.add_apply]
    linarith
  neg' v := by simp
  smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, Real.norm_eq_abs, mul_add]
    congr 1
    rw [← mul_max_of_nonneg _ _ (abs_nonneg c), ← mul_max_of_nonneg _ _ (abs_nonneg c)]

private lemma max3_bound_of_ker (a b c : Fin 3 → ℝ) :
    max |a 0| (max |a 1| |a 2|) + max |b 0| (max |b 1| |b 2|) + max |c 0| (max |c 1| |c 2|) ≤
      (3 / 4 : ℝ) * (
        max |a 0 + b 0 + c 0| (max |a 1 + b 1 + c 1| |a 2 + b 2 + c 2|) +
        max |a 0 + b 0 - c 0| (max |a 1 + b 1 - c 1| |a 2 + b 2 - c 2|) +
        max |a 0 - b 0 + c 0| (max |a 1 - b 1 + c 1| |a 2 - b 2 + c 2|) +
        max |-a 0 + b 0 + c 0| (max |-a 1 + b 1 + c 1| |-a 2 + b 2 + c 2|)) := by
  let M₀ := max |a 0 + b 0 + c 0| (max |a 1 + b 1 + c 1| |a 2 + b 2 + c 2|)
  let M₁ := max |a 0 + b 0 - c 0| (max |a 1 + b 1 - c 1| |a 2 + b 2 - c 2|)
  let M₂ := max |a 0 - b 0 + c 0| (max |a 1 - b 1 + c 1| |a 2 - b 2 + c 2|)
  let M₃ := max |-a 0 + b 0 + c 0| (max |-a 1 + b 1 + c 1| |-a 2 + b 2 + c 2|)
  have hM₀ : ∀ i : Fin 3, |a i + b i + c i| ≤ M₀ := fun i ↦ by
    fin_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hM₁ : ∀ i : Fin 3, |a i + b i - c i| ≤ M₁ := fun i ↦ by
    fin_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hM₂ : ∀ i : Fin 3, |a i - b i + c i| ≤ M₂ := fun i ↦ by
    fin_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hM₃ : ∀ i : Fin 3, |-a i + b i + c i| ≤ M₃ := fun i ↦ by
    fin_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have htriple : ∀ i j k : Fin 3, 4 * (|a i| + |b j| + |c k|) ≤ 3 * (M₀ + M₁ + M₂ + M₃) := by
    intro i j k
    let sa : ℝ := if 0 ≤ a i then 1 else -1
    let sb : ℝ := if 0 ≤ b j then 1 else -1
    let sc : ℝ := if 0 ≤ c k then 1 else -1
    have ha : |a i| = sa * a i := by
      dsimp [sa]; split_ifs with h
      · rw [abs_of_nonneg h, one_mul]
      · rw [abs_of_neg (not_le.mp h), neg_one_mul]
    have hb : |b j| = sb * b j := by
      dsimp [sb]; split_ifs with h
      · rw [abs_of_nonneg h, one_mul]
      · rw [abs_of_neg (not_le.mp h), neg_one_mul]
    have hc : |c k| = sc * c k := by
      dsimp [sc]; split_ifs with h
      · rw [abs_of_nonneg h, one_mul]
      · rw [abs_of_neg (not_le.mp h), neg_one_mul]
    have hsa : |sa| = 1 := by dsimp [sa]; split_ifs <;> norm_num
    have hsb : |sb| = 1 := by dsimp [sb]; split_ifs <;> norm_num
    have hsc : |sc| = 1 := by dsimp [sc]; split_ifs <;> norm_num
    have hsign_le : ∀ {s x M : ℝ}, |s| = 1 → |x| ≤ M → s * x ≤ M ∧ -s * x ≤ M := by
      intro s x M hs hx
      refine ⟨(le_abs_self _).trans (by rwa [abs_mul, hs, one_mul]),
        (le_abs_self _).trans (by rwa [abs_mul, abs_neg, hs, one_mul])⟩
    have hid : 4 * (sa * a i + sb * b j + sc * c k) =
        (sa * (a i + b i + c i) + sb * (a j + b j + c j) + sc * (a k + b k + c k)) +
        (sa * (a i + b i - c i) + sb * (a j + b j - c j) + -sc * (a k + b k - c k)) +
        (sa * (a i - b i + c i) + -sb * (a j - b j + c j) + sc * (a k - b k + c k)) +
        (-sa * (-a i + b i + c i) + sb * (-a j + b j + c j) + sc * (-a k + b k + c k)) := by ring
    rw [ha, hb, hc, hid]
    linarith [(hsign_le hsa (hM₀ i)).1, (hsign_le hsb (hM₀ j)).1, (hsign_le hsc (hM₀ k)).1,
      (hsign_le hsa (hM₁ i)).1, (hsign_le hsb (hM₁ j)).1, (hsign_le hsc (hM₁ k)).2,
      (hsign_le hsa (hM₂ i)).1, (hsign_le hsb (hM₂ j)).2, (hsign_le hsc (hM₂ k)).1,
      (hsign_le hsa (hM₃ i)).2, (hsign_le hsb (hM₃ j)).1, (hsign_le hsc (hM₃ k)).1]
  have hmax_i : ∃ i : Fin 3, max |a 0| (max |a 1| |a 2|) = |a i| := by
    rcases le_total |a 1| |a 2| with h12 | h21
    · rcases le_total |a 0| |a 2| with h02 | h20
      · exact ⟨2, by rw [max_eq_right h12, max_eq_right h02]⟩
      · exact ⟨0, by rw [max_eq_right h12, max_eq_left h20]⟩
    · rcases le_total |a 0| |a 1| with h01 | h10
      · exact ⟨1, by rw [max_eq_left h21, max_eq_right h01]⟩
      · exact ⟨0, by rw [max_eq_left h21, max_eq_left h10]⟩
  have hmax_j : ∃ j : Fin 3, max |b 0| (max |b 1| |b 2|) = |b j| := by
    rcases le_total |b 1| |b 2| with h12 | h21
    · rcases le_total |b 0| |b 2| with h02 | h20
      · exact ⟨2, by rw [max_eq_right h12, max_eq_right h02]⟩
      · exact ⟨0, by rw [max_eq_right h12, max_eq_left h20]⟩
    · rcases le_total |b 0| |b 1| with h01 | h10
      · exact ⟨1, by rw [max_eq_left h21, max_eq_right h01]⟩
      · exact ⟨0, by rw [max_eq_left h21, max_eq_left h10]⟩
  have hmax_k : ∃ k : Fin 3, max |c 0| (max |c 1| |c 2|) = |c k| := by
    rcases le_total |c 1| |c 2| with h12 | h21
    · rcases le_total |c 0| |c 2| with h02 | h20
      · exact ⟨2, by rw [max_eq_right h12, max_eq_right h02]⟩
      · exact ⟨0, by rw [max_eq_right h12, max_eq_left h20]⟩
    · rcases le_total |c 0| |c 1| with h01 | h10
      · exact ⟨1, by rw [max_eq_left h21, max_eq_right h01]⟩
      · exact ⟨0, by rw [max_eq_left h21, max_eq_left h10]⟩
  obtain ⟨i, hi⟩ := hmax_i
  obtain ⟨j, hj⟩ := hmax_j
  obtain ⟨k, hk⟩ := hmax_k
  rw [hi, hj, hk]
  linarith [htriple i j k]

/-- **Counterexample to the literal all-nonzero-columns quantifier in Theorem 3.1
(`\label{Thm:NullSpaceMMV}`, `vdBergFriedlander09.tex:376–388`)**:
There exist a full-row-rank $4 \times 7$ matrix $A$ ($\mathrm{rank}(A) = 4$), row support
$\mathcal{I} = \{0, 1, 2\}$, and a definite vector norm $\nu$ on $\mathbb{R}^4$ (`ν.IsDefinite`)
such that `\eqref{Eq:NullSpaceCond}` holds strictly for every $Z \in \mathbb{R}^{7 \times 4}$ whose
columns all lie in $\mathrm{Ker}(A) \setminus \{0\}$, yet `UniformRowNormRecoveryOn ν A I` fails. -/
theorem thm31_all_nonzero_cols_counterexample :
    ∃ (A : Matrix (Fin 4) (Fin 7) ℝ) (I : Finset (Fin 7)) (ν : Seminorm ℝ (Fin 4 → ℝ)),
      Module.finrank ℝ (LinearMap.range A.mulVecLin) = 4 ∧
      I.Nonempty ∧
      ν.IsDefinite ∧
      (∀ Z : Matrix (Fin 7) (Fin 4) ℝ,
        (∀ k : Fin 4, Z.col k ∈ LinearMap.ker A.mulVecLin ∧ Z.col k ≠ 0) →
        ∑ j ∈ I, ν (Z.row j) < ∑ j ∈ Iᶜ, ν (Z.row j)) ∧
      ¬UniformRowNormRecoveryOn ν A I := by
  let A : Matrix (Fin 4) (Fin 7) ℝ :=
    !![ 3,  3,  3, -4,  0,  0,  0;
        3,  3, -3,  0, -4,  0,  0;
        3, -3,  3,  0,  0, -4,  0;
       -3,  3,  3,  0,  0,  0, -4]
  let I : Finset (Fin 7) := {0, 1, 2}
  have hIc : Iᶜ = ({3, 4, 5, 6} : Finset (Fin 7)) := by
    ext j; fin_cases j <;> simp [I]
  have hker : ∀ z : Fin 7 → ℝ, z ∈ LinearMap.ker A.mulVecLin ↔
      z 3 = (3 / 4) * (z 0 + z 1 + z 2) ∧
      z 4 = (3 / 4) * (z 0 + z 1 - z 2) ∧
      z 5 = (3 / 4) * (z 0 - z 1 + z 2) ∧
      z 6 = (3 / 4) * (-z 0 + z 1 + z 2) := by
    intro z
    rw [LinearMap.mem_ker]
    constructor
    · intro hz
      have h0 := congr_fun hz 0
      have h1 := congr_fun hz 1
      have h2 := congr_fun hz 2
      have h3 := congr_fun hz 3
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, A] at h0 h1 h2 h3
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨hz3, hz4, hz5, hz6⟩
      ext i
      fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, A] <;>
        linarith
  have hsurj : Function.Surjective A.mulVecLin := by
    intro b
    refine ⟨![0, 0, 0, -b 0 / 4, -b 1 / 4, -b 2 / 4, -b 3 / 4], ?_⟩
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, A] <;>
      ring
  have hrank : Module.finrank ℝ (LinearMap.range A.mulVecLin) = 4 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, Fintype.card_fin]
  have hdef : thm31CounterNorm.IsDefinite := by
    rw [Seminorm.isDefinite_iff]
    intro v hv
    change max |v 0| (max |v 1| |v 2|) + |v 3| = 0 at hv
    have hm_nn : 0 ≤ max |v 0| (max |v 1| |v 2|) := (abs_nonneg _).trans (le_max_left _ _)
    have h3_nn : 0 ≤ |v 3| := abs_nonneg _
    have hm0 : max |v 0| (max |v 1| |v 2|) = 0 := by linarith
    have hv3 : |v 3| = 0 := by linarith
    have hv0 : |v 0| ≤ 0 := (le_max_left _ _).trans hm0.le
    have hv1 : |v 1| ≤ 0 := ((le_max_left _ _).trans (le_max_right _ _)).trans hm0.le
    have hv2 : |v 2| ≤ 0 := ((le_max_right _ _).trans (le_max_right _ _)).trans hm0.le
    ext k
    fin_cases k
    · exact abs_eq_zero.mp (le_antisymm hv0 (abs_nonneg _))
    · exact abs_eq_zero.mp (le_antisymm hv1 (abs_nonneg _))
    · exact abs_eq_zero.mp (le_antisymm hv2 (abs_nonneg _))
    · exact abs_eq_zero.mp hv3
  have hsingle_strict : ∀ w : Fin 7 → ℝ, w ∈ LinearMap.ker A.mulVecLin → w ≠ 0 →
      |w 0| + |w 1| + |w 2| < |w 3| + |w 4| + |w 5| + |w 6| := by
    intro w hw hwne
    obtain ⟨hw3, hw4, hw5, hw6⟩ := (hker w).mp hw
    have hpos : 0 < |w 0| + |w 1| + |w 2| := by
      by_contra hle
      have h0 : |w 0| = 0 := by linarith [abs_nonneg (w 0), abs_nonneg (w 1), abs_nonneg (w 2)]
      have h1 : |w 1| = 0 := by linarith [abs_nonneg (w 0), abs_nonneg (w 1), abs_nonneg (w 2)]
      have h2 : |w 2| = 0 := by linarith [abs_nonneg (w 0), abs_nonneg (w 1), abs_nonneg (w 2)]
      have wz0 := abs_eq_zero.mp h0
      have wz1 := abs_eq_zero.mp h1
      have wz2 := abs_eq_zero.mp h2
      apply hwne
      ext j
      fin_cases j <;> simp [wz0, wz1, wz2, hw3, hw4, hw5, hw6]
    have hsum2 : 2 * (|w 0| + |w 1| + |w 2|) ≤
        |w 0 + w 1 + w 2| + |w 0 + w 1 - w 2| + |w 0 - w 1 + w 2| + |-w 0 + w 1 + w 2| := by
      have b0p := le_abs_self (w 0 + w 1 + w 2)
      have b0n := neg_le_abs (w 0 + w 1 + w 2)
      have b1p := le_abs_self (w 0 + w 1 - w 2)
      have b1n := neg_le_abs (w 0 + w 1 - w 2)
      have b2p := le_abs_self (w 0 - w 1 + w 2)
      have b2n := neg_le_abs (w 0 - w 1 + w 2)
      have b3p := le_abs_self (-w 0 + w 1 + w 2)
      have b3n := neg_le_abs (-w 0 + w 1 + w 2)
      rcases le_total 0 (w 0) with s0 | s0 <;>
        rcases le_total 0 (w 1) with s1 | s1 <;>
        rcases le_total 0 (w 2) with s2 | s2 <;>
        simp only [abs_of_nonneg, abs_of_nonpos, s0, s1, s2] <;>
        linarith
    have habs3 : |w 3| = (3 / 4) * |w 0 + w 1 + w 2| := by
      rw [hw3, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
    have habs4 : |w 4| = (3 / 4) * |w 0 + w 1 - w 2| := by
      rw [hw4, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
    have habs5 : |w 5| = (3 / 4) * |w 0 - w 1 + w 2| := by
      rw [hw5, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
    have habs6 : |w 6| = (3 / 4) * |-w 0 + w 1 + w 2| := by
      rw [hw6, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
    linarith
  refine ⟨A, I, thm31CounterNorm, hrank, ⟨0, by simp [I]⟩, hdef, ?_, ?_⟩
  · intro Z hcols
    have hI_sum : ∑ j ∈ I, thm31CounterNorm (Z.row j) =
        (max |Z 0 0| (max |Z 0 1| |Z 0 2|) +
         max |Z 1 0| (max |Z 1 1| |Z 1 2|) +
         max |Z 2 0| (max |Z 2 1| |Z 2 2|)) +
        (|Z 0 3| + |Z 1 3| + |Z 2 3|) := by
      have hI_eq : ∑ j ∈ I, thm31CounterNorm (Z.row j) =
          thm31CounterNorm (Z.row 0) + thm31CounterNorm (Z.row 1) +
            thm31CounterNorm (Z.row 2) := by
        simp [I, add_assoc]
      rw [hI_eq]
      change (max |Z 0 0| (max |Z 0 1| |Z 0 2|) + |Z 0 3|) +
        (max |Z 1 0| (max |Z 1 1| |Z 1 2|) + |Z 1 3|) +
        (max |Z 2 0| (max |Z 2 1| |Z 2 2|) + |Z 2 3|) = _
      ring
    have hIc_sum : ∑ j ∈ Iᶜ, thm31CounterNorm (Z.row j) =
        (max |Z 3 0| (max |Z 3 1| |Z 3 2|) +
         max |Z 4 0| (max |Z 4 1| |Z 4 2|) +
         max |Z 5 0| (max |Z 5 1| |Z 5 2|) +
         max |Z 6 0| (max |Z 6 1| |Z 6 2|)) +
        (|Z 3 3| + |Z 4 3| + |Z 5 3| + |Z 6 3|) := by
      rw [hIc]
      have hIc_eq : ∑ j ∈ ({3, 4, 5, 6} : Finset (Fin 7)), thm31CounterNorm (Z.row j) =
          thm31CounterNorm (Z.row 3) + thm31CounterNorm (Z.row 4) +
            thm31CounterNorm (Z.row 5) + thm31CounterNorm (Z.row 6) := by
        simp [add_assoc]
      rw [hIc_eq]
      change (max |Z 3 0| (max |Z 3 1| |Z 3 2|) + |Z 3 3|) +
        (max |Z 4 0| (max |Z 4 1| |Z 4 2|) + |Z 4 3|) +
        (max |Z 5 0| (max |Z 5 1| |Z 5 2|) + |Z 5 3|) +
        (max |Z 6 0| (max |Z 6 1| |Z 6 2|) + |Z 6 3|) = _
      ring
    have hk0 := (hker (Z.col 0)).mp (hcols 0).1
    have hk1 := (hker (Z.col 1)).mp (hcols 1).1
    have hk2 := (hker (Z.col 2)).mp (hcols 2).1
    simp only [Matrix.col_apply] at hk0 hk1 hk2
    have hrow3 : max |Z 3 0| (max |Z 3 1| |Z 3 2|) =
        (3 / 4) * max |Z 0 0 + Z 1 0 + Z 2 0|
          (max |Z 0 1 + Z 1 1 + Z 2 1| |Z 0 2 + Z 1 2 + Z 2 2|) := by
      rw [hk0.1, hk1.1, hk2.1]
      simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
      rw [← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3 / 4),
        ← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    have hrow4 : max |Z 4 0| (max |Z 4 1| |Z 4 2|) =
        (3 / 4) * max |Z 0 0 + Z 1 0 - Z 2 0|
          (max |Z 0 1 + Z 1 1 - Z 2 1| |Z 0 2 + Z 1 2 - Z 2 2|) := by
      rw [hk0.2.1, hk1.2.1, hk2.2.1]
      simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
      rw [← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3 / 4),
        ← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    have hrow5 : max |Z 5 0| (max |Z 5 1| |Z 5 2|) =
        (3 / 4) * max |Z 0 0 - Z 1 0 + Z 2 0|
          (max |Z 0 1 - Z 1 1 + Z 2 1| |Z 0 2 - Z 1 2 + Z 2 2|) := by
      rw [hk0.2.2.1, hk1.2.2.1, hk2.2.2.1]
      simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
      rw [← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3 / 4),
        ← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    have hrow6 : max |Z 6 0| (max |Z 6 1| |Z 6 2|) =
        (3 / 4) * max |-Z 0 0 + Z 1 0 + Z 2 0|
          (max |-Z 0 1 + Z 1 1 + Z 2 1| |-Z 0 2 + Z 1 2 + Z 2 2|) := by
      rw [hk0.2.2.2, hk1.2.2.2, hk2.2.2.2]
      simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
      rw [← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3 / 4),
        ← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    have hmax_le := max3_bound_of_ker (fun l : Fin 3 ↦ Z 0 ⟨l.1, by omega⟩)
      (fun l : Fin 3 ↦ Z 1 ⟨l.1, by omega⟩) (fun l : Fin 3 ↦ Z 2 ⟨l.1, by omega⟩)
    have hcol3 := hsingle_strict (Z.col 3) (hcols 3).1 (hcols 3).2
    simp only [Matrix.col_apply] at hcol3
    rw [hI_sum, hIc_sum, hrow3, hrow4, hrow5, hrow6]
    dsimp at hmax_le
    linarith
  · rw [uniformRowNormRecoveryOn_iff_nullSpace]
    push Not
    let Z₀ : Matrix (Fin 7) (Fin 4) ℝ :=
      !![ 4,  0,  0, 0;
          0,  4,  0, 0;
          0,  0,  4, 0;
          3,  3,  3, 0;
          3,  3, -3, 0;
          3, -3,  3, 0;
         -3,  3,  3, 0]
    refine ⟨Z₀, ?_, ?_, ?_⟩
    · ext i k
      fin_cases i <;> fin_cases k <;>
        simp [Matrix.mul_apply, Fin.sum_univ_succ, A, Z₀] <;>
        norm_num
    · intro h0
      have := congr_fun (congr_fun h0 0) 0
      norm_num [Z₀] at this
    · rw [hIc]
      have hI_val : ∑ j ∈ I, thm31CounterNorm (Z₀.row j) = 12 := by
        have : ∑ j ∈ I, thm31CounterNorm (Z₀.row j) =
            thm31CounterNorm (Z₀.row 0) + thm31CounterNorm (Z₀.row 1) +
              thm31CounterNorm (Z₀.row 2) := by simp [I, add_assoc]
        rw [this]
        change (max |Z₀ 0 0| (max |Z₀ 0 1| |Z₀ 0 2|) + |Z₀ 0 3|) +
          (max |Z₀ 1 0| (max |Z₀ 1 1| |Z₀ 1 2|) + |Z₀ 1 3|) +
          (max |Z₀ 2 0| (max |Z₀ 2 1| |Z₀ 2 2|) + |Z₀ 2 3|) = 12
        norm_num [Z₀]
      have hIc_val : ∑ j ∈ ({3, 4, 5, 6} : Finset (Fin 7)), thm31CounterNorm (Z₀.row j) = 12 := by
        have : ∑ j ∈ ({3, 4, 5, 6} : Finset (Fin 7)), thm31CounterNorm (Z₀.row j) =
            thm31CounterNorm (Z₀.row 3) + thm31CounterNorm (Z₀.row 4) +
              thm31CounterNorm (Z₀.row 5) + thm31CounterNorm (Z₀.row 6) := by simp [add_assoc]
        rw [this]
        change (max |Z₀ 3 0| (max |Z₀ 3 1| |Z₀ 3 2|) + |Z₀ 3 3|) +
          (max |Z₀ 4 0| (max |Z₀ 4 1| |Z₀ 4 2|) + |Z₀ 4 3|) +
          (max |Z₀ 5 0| (max |Z₀ 5 1| |Z₀ 5 2|) + |Z₀ 5 3|) +
          (max |Z₀ 6 0| (max |Z₀ 6 1| |Z₀ 6 2|) + |Z₀ 6 3|) = 12
        norm_num [Z₀]
      linarith

end SumOfRowNorms

section L11AndImplication

variable {m n r : ℕ}

/-- The $\ell_{1,1}$ mixed norm $\|X\|_{1,1} = \sum_{j=1}^n \|X^{j\rightarrow}\|_1$ of a matrix
$X \in \mathbb{R}^{n \times r}$ (`vdBergFriedlander09.tex:419`). -/
noncomputable def l11Norm (X : Matrix (Fin n) (Fin r) ℝ) : ℝ :=
  sumOfRowNorms l1Seminorm X

lemma l11Norm_def (X : Matrix (Fin n) (Fin r) ℝ) :
    l11Norm X = sumOfRowNorms l1Seminorm X := by
  unfold l11Norm; rfl

/-- $\|X\|_{1,1}$ equals the canonical entrywise $\ell_1$ norm `Matrix.entryL1Norm X`. -/
theorem l11Norm_eq_entryL1Norm (X : Matrix (Fin n) (Fin r) ℝ) :
    l11Norm X = X.entryL1Norm := by
  rw [l11Norm_def, sumOfRowNorms_def, Matrix.entryL1Norm_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [l1Seminorm_eq_sum_abs]
  rfl

/-- Summing the $\ell_1$ norms of the rows of $X$ is equal to summing the $\ell_1$ norms of the
columns of $X$ (`vdBergFriedlander09.tex:419–425`). -/
theorem l11Norm_eq_sum_col_l1Norm (X : Matrix (Fin n) (Fin r) ℝ) :
    l11Norm X = ∑ k : Fin r, ‖WithLp.toLp 1 (X.col k)‖ := by
  rw [l11Norm_def, sumOfRowNorms_def]
  simp only [l1Seminorm_eq_sum_abs, PiLp.norm_eq_of_L1, Real.norm_eq_abs, Matrix.row_apply,
    Matrix.col_apply]
  exact Finset.sum_comm

/-- A matrix $X^*$ is a minimizer of the $\ell_{1,1}$ recovery problem for $(A, B)$. -/
def IsL11Minimizer (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin m) (Fin r) ℝ)
    (XStar : Matrix (Fin n) (Fin r) ℝ) : Prop :=
  IsRowNormMinimizer l1Seminorm A B XStar

lemma isL11Minimizer_def (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin m) (Fin r) ℝ)
    (XStar : Matrix (Fin n) (Fin r) ℝ) :
    IsL11Minimizer A B XStar ↔ IsRowNormMinimizer l1Seminorm A B XStar := Iff.rfl

/-- Unique recovery of $X_0 \in \mathbb{R}^{n \times r}$ from $B = AX_0$ using $\ell_{1,1}$
minimization. -/
def UniqueL11Recovery (A : Matrix (Fin m) (Fin n) ℝ) (X₀ : Matrix (Fin n) (Fin r) ℝ) : Prop :=
  UniqueRowNormRecovery l1Seminorm A X₀

lemma uniqueL11Recovery_def (A : Matrix (Fin m) (Fin n) ℝ) (X₀ : Matrix (Fin n) (Fin r) ℝ) :
    UniqueL11Recovery A X₀ ↔ UniqueRowNormRecovery l1Seminorm A X₀ := Iff.rfl

/-- Uniform recovery on row support $\mathcal{I}$ using $\ell_{1,1}$ minimization. -/
def UniformL11RecoveryOn (A : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin n)) : Prop :=
  UniformRowNormRecoveryOn (l1Seminorm : Seminorm ℝ (Fin r → ℝ)) A I

lemma uniformL11RecoveryOn_def (A : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin n)) :
    UniformL11RecoveryOn (r := r) A I ↔
      UniformRowNormRecoveryOn (l1Seminorm : Seminorm ℝ (Fin r → ℝ)) A I := Iff.rfl

lemma col_mul (A : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin r) ℝ) (k : Fin r) :
    (A * X).col k = A.mulVec (X.col k) := by
  ext i; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Because the $\ell_{1,1}$ objective is separable across columns, $\ell_{1,1}$ uniquely recovers
$X_0$ from $B = AX_0$ if and only if each individual column $X_0^{\downarrow k}$ is uniquely
recovered from $B^{\downarrow k} = A X_0^{\downarrow k}$ by $\ell_1$ basis pursuit
(`vdBergFriedlander09.tex:427–429`, `773–775`). -/
theorem uniqueL11Recovery_iff_forall_col_uniqueL1Recovery
    (A : Matrix (Fin m) (Fin n) ℝ) (X₀ : Matrix (Fin n) (Fin r) ℝ) :
    UniqueL11Recovery A X₀ ↔ ∀ k : Fin r, UniqueL1Recovery A (X₀.col k) := by
  rw [uniqueL11Recovery_def, uniqueRowNormRecovery_def]
  simp_rw [uniqueL1Recovery_def]
  constructor
  · intro h k x hx hne
    let X : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun j l ↦ if l = k then x j else X₀ j l
    have hAX : A * X = A * X₀ := by
      ext i l
      simp only [Matrix.mul_apply]
      dsimp [X]
      by_cases hlk : l = k
      · subst hlk
        have hi := congr_fun hx i
        simp only [Matrix.mulVec, dotProduct, Matrix.col_apply] at hi
        simpa using hi
      · simp [hlk]
    have hXne : X ≠ X₀ := fun h0 ↦
      hne (by ext j; simpa [X] using congr_fun (congr_fun h0 j) k)
    have hlt : l11Norm X₀ < l11Norm X := h X hAX hXne
    rw [l11Norm_eq_sum_col_l1Norm X₀, l11Norm_eq_sum_col_l1Norm X] at hlt
    have hsum_X : ∑ l : Fin r, ‖WithLp.toLp 1 (X.col l)‖ =
        (∑ l ∈ Finset.univ.erase k, ‖WithLp.toLp 1 (X₀.col l)‖) + ‖WithLp.toLp 1 x‖ := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
      congr 1
      · refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hlk : l ≠ k := (Finset.mem_erase.mp hl).1
        rw [show X.col l = X₀.col l by ext j; simp [X, hlk]]
      · rw [show X.col k = x by ext j; simp [X]]
    have hsum_X₀ : ∑ l : Fin r, ‖WithLp.toLp 1 (X₀.col l)‖ =
        (∑ l ∈ Finset.univ.erase k, ‖WithLp.toLp 1 (X₀.col l)‖) +
          ‖WithLp.toLp 1 (X₀.col k)‖ :=
      (Finset.sum_erase_add _ _ (Finset.mem_univ k)).symm
    linarith
  · intro hcols X hAX hXne
    change l11Norm X₀ < l11Norm X
    rw [l11Norm_eq_sum_col_l1Norm X₀, l11Norm_eq_sum_col_l1Norm X]
    have hex : ∃ k : Fin r, X.col k ≠ X₀.col k := by
      by_contra hall; push Not at hall
      exact hXne (by ext j k; exact congr_fun (hall k) j)
    obtain ⟨k₀, hk₀⟩ := hex
    have hcol_eq : ∀ k : Fin r, A.mulVec (X.col k) = A.mulVec (X₀.col k) := fun k ↦ by
      rw [← col_mul, ← col_mul, hAX]
    have hle : ∀ k ∈ (Finset.univ : Finset (Fin r)),
        ‖WithLp.toLp 1 (X₀.col k)‖ ≤ ‖WithLp.toLp 1 (X.col k)‖ := fun k _ ↦ by
      by_cases hk : X.col k = X₀.col k
      · rw [hk]
      · exact (hcols k (X.col k) (hcol_eq k) hk).le
    exact Finset.sum_lt_sum hle ⟨k₀, Finset.mem_univ k₀, hcols k₀ (X.col k₀) (hcol_eq k₀) hk₀⟩

/-- For any positive number of measurements $r \ge 1$, uniform recovery on $\mathcal{I}$ using
$\ell_{1,1}$ is equivalent to uniform recovery on $\mathcal{I}$ using $\ell_1$
(`vdBergFriedlander09.tex:456–458`, `780–783`). -/
theorem uniformL11RecoveryOn_iff_uniformL1RecoveryOn
    (A : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin n)) (hr : 0 < r) :
    UniformL11RecoveryOn (r := r) A I ↔ UniformL1RecoveryOn A I := by
  rw [uniformL11RecoveryOn_def, uniformRowNormRecoveryOn_def, uniformL1RecoveryOn_def]
  constructor
  · intro hunif x₀ hx₀
    let X₀ : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun j _ ↦ x₀ j
    have hsupp : X₀.nonzeroRowFinset ⊆ I := by
      intro j hj
      rw [Matrix.mem_nonzeroRowFinset_iff_row_ne_zero] at hj
      exact hx₀ (mem_vecSupport_iff.mpr fun h0 ↦
        hj (by ext k; simp [X₀, h0]))
    exact (uniqueL11Recovery_iff_forall_col_uniqueL1Recovery A X₀).mp (hunif X₀ hsupp) ⟨0, hr⟩
  · intro hunif X₀ hX₀
    rw [← uniqueL11Recovery_def, uniqueL11Recovery_iff_forall_col_uniqueL1Recovery]
    intro k
    refine hunif (X₀.col k) fun j hj ↦ hX₀ ?_
    rw [Matrix.mem_nonzeroRowFinset_iff_row_ne_zero]
    intro h0
    exact (mem_vecSupport_iff.mp hj) (congr_fun h0 k)

/-- **Theorem 3.2** (`\label{Thm:SumNormsImplication}`, `vdBergFriedlander09.tex:433–459`):
For any $m \times n$ matrix $A$, positive integer $r$, fixed index set
$\mathcal{I} \subseteq \{1, \ldots, n\}$, and any definite vector norm $\nu$ on $\mathbb{R}^r$,
uniform recovery of all $X \in \mathbb{R}^{n \times r}$ with
$\mathrm{Supp}_{\mathrm{row}}(X) \subseteq \mathcal{I}$ using sums of norms `\eqref{Eq:SumOfNorms}`
implies uniform recovery on $\mathcal{I}$ using $\ell_{1,1}$. -/
theorem uniformL11RecoveryOn_of_uniformRowNormRecoveryOn
    {ν : Seminorm ℝ (Fin r → ℝ)} (hν : ν.IsDefinite)
    (A : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin n)) (hr : 0 < r)
    (hunif : UniformRowNormRecoveryOn ν A I) :
    UniformL11RecoveryOn (r := r) A I := by
  rw [uniformL11RecoveryOn_iff_uniformL1RecoveryOn A I hr,
    uniformL1RecoveryOn_iff_nullSpace]
  intro zBar hzBar hzBar_ne
  let Z : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun j _ ↦ zBar j
  have hcols : ∀ k : Fin r, Z.col k ∈ LinearMap.ker A.mulVecLin ∧ Z.col k ≠ 0 :=
    fun _ ↦ ⟨hzBar, hzBar_ne⟩
  have hlt := nullSpace_all_nonzero_cols_of_uniformRowNormRecoveryOn hr hunif Z hcols
  let ones : Fin r → ℝ := fun _ ↦ 1
  have hones_ne : ones ≠ 0 := by
    intro h0
    have := congr_fun h0 ⟨0, hr⟩
    norm_num [ones] at this
  have hones_pos : 0 < ν ones :=
    lt_of_le_of_ne (apply_nonneg ν ones) (Ne.symm (mt hν.eq_zero_iff.mp hones_ne))
  have hrow : ∀ j : Fin n, ν (Z.row j) = |zBar j| * ν ones := by
    intro j
    have heq : Z.row j = zBar j • ones := by ext k; simp [Z, ones]
    rw [heq, map_smul_eq_mul, Real.norm_eq_abs]
  simp_rw [hrow, ← Finset.sum_mul] at hlt
  exact lt_of_mul_lt_mul_right hlt hones_pos.le

/-- **Unconditional non-degenerate MMV uniform recovery witness
(`vdBergFriedlander09.tex:376–459`)**:
for $A = \begin{bmatrix} 1 & 0 & 1/3 \\ 0 & 1 & 1/3 \end{bmatrix} \in \mathbb{R}^{2 \times 3}$,
support $\mathcal{I} = \{0\}$, and $r = 2$ measurements:
- `UniformRowNormRecoveryOn ν A {0}` holds for **every** definite norm `ν` on `ℝ²`
  (because every $Z \neq 0$ with $AZ = 0$ satisfies $Z^{0\rightarrow} = -\frac{1}{3}
  Z^{2\rightarrow}$,
  hence $\nu(Z^{0\rightarrow}) = \frac{1}{3}\nu(Z^{2\rightarrow}) < \nu(Z^{1\rightarrow}) +
  \nu(Z^{2\rightarrow})$), and
- in particular `UniformL11RecoveryOn (r := 2) A {0}` holds. -/
theorem exists_uniformRowNormRecoveryOn_witness :
    ∃ (A : Matrix (Fin 2) (Fin 3) ℝ) (I : Finset (Fin 3)),
      I.Nonempty ∧
      (∀ ν : Seminorm ℝ (Fin 2 → ℝ), ν.IsDefinite → UniformRowNormRecoveryOn ν A I) ∧
      UniformL11RecoveryOn (r := 2) A I := by
  let A : Matrix (Fin 2) (Fin 3) ℝ :=
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 else if j = 1 then 0 else 1 / 3)
      else (if j = 0 then 0 else if j = 1 then 1 else 1 / 3)
  let I : Finset (Fin 3) := {0}
  have hunif : ∀ ν : Seminorm ℝ (Fin 2 → ℝ), ν.IsDefinite → UniformRowNormRecoveryOn ν A I := by
    intro ν hν
    rw [uniformRowNormRecoveryOn_iff_nullSpace]
    intro Z hAZ hZne
    have hrow0 : Z.row 0 = (-1 / 3 : ℝ) • Z.row 2 := by
      ext k
      have h0k := congr_fun (congr_fun hAZ 0) k
      simp only [Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_three] at h0k
      have h0k' : Z 0 k + (1 / 3 : ℝ) * Z 2 k = 0 := by
        simpa [A] using h0k
      simp only [Pi.smul_apply, Matrix.row_apply, smul_eq_mul]
      linarith
    have hrow1 : Z.row 1 = (-1 / 3 : ℝ) • Z.row 2 := by
      ext k
      have h1k := congr_fun (congr_fun hAZ 1) k
      simp only [Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_three] at h1k
      have h1k' : Z 1 k + (1 / 3 : ℝ) * Z 2 k = 0 := by
        simpa [A] using h1k
      simp only [Pi.smul_apply, Matrix.row_apply, smul_eq_mul]
      linarith
    have hZ2_ne : Z.row 2 ≠ 0 := by
      intro h2
      apply hZne
      ext j k
      fin_cases j
      · have := congr_fun hrow0 k
        simpa [h2] using this
      · have := congr_fun hrow1 k
        simpa [h2] using this
      · exact congr_fun h2 k
    have hZ2_pos : 0 < ν (Z.row 2) :=
      lt_of_le_of_ne (apply_nonneg ν (Z.row 2)) (Ne.symm (mt hν.eq_zero_iff.mp hZ2_ne))
    have hIc : Iᶜ = ({1, 2} : Finset (Fin 3)) := by decide
    have hn0 : ν (Z.row 0) = (1 / 3 : ℝ) * ν (Z.row 2) := by
      rw [hrow0, map_smul_eq_mul, Real.norm_eq_abs]
      norm_num
    have hn1 : ν (Z.row 1) = (1 / 3 : ℝ) * ν (Z.row 2) := by
      rw [hrow1, map_smul_eq_mul, Real.norm_eq_abs]
      norm_num
    rw [Finset.sum_singleton, hIc, Finset.sum_insert (by decide), Finset.sum_singleton, hn0, hn1]
    linarith
  exact ⟨A, I, ⟨0, Finset.mem_singleton_self 0⟩, hunif,
    uniformL11RecoveryOn_of_uniformRowNormRecoveryOn isDefinite_l1Seminorm A I (by decide)
      (hunif l1Seminorm isDefinite_l1Seminorm)⟩

end L11AndImplication

end Papers.arxiv_0904_2051
