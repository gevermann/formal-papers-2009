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

public import Papers.arxiv_0904_2051.L12Optimality

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples and Magnitude Dependence of $\ell_{1,2}$ Recovery

Formalizes Subsection 3.2 of Ewout van den Berg and Michael P. Friedlander,
*Joint-sparse recovery from multiple measurements* (`arXiv:0904.2051v1`), built on canonical
`Mathlib` and `PaperLib` carriers (`Matrix.nonzeroRowFinset`, `Matrix.row`, `Matrix.col`,
`LinearMap.ker A.mulVecLin`, `Matrix.diagonal`, and `WithLp`):

1. **Construction 1 (`uniqueL11Recovery_and_not_isL12Minimizer_diagonal`,
   `uniqueL11Recovery_and_not_isL12Minimizer_reduced`, `exists_construction1_witness`,
   `vdBergFriedlander09.tex:637–656`)**:
   - For any $m \times n$ matrix $A$ with $m < n$ and unit $\ell_2$-norm columns that are not
     scalar multiples of each other ($|\langle A^{\downarrow i}, A^{\downarrow j}\rangle| < 1$
     for $i \neq j$), and any $x \in \mathbb{R}^n$ with at least $m + 1$ nonzero entries, both
     the full diagonal matrix $X_0 = \mathrm{diag}(x) \in \mathbb{R}^{n \times n}$ and the
     zero-columns-removed matrix `reducedDiagonalSignal x`
     $\in \mathbb{R}^{n \times |\mathrm{Supp}(x)|}$ are uniquely recovered from $B = AX_0$ using
     $\ell_{1,1}$, whereas neither is a minimizer of the $\ell_{1,2}$ problem `\eqref{Eq:L12}`.
   - `exists_construction1_witness` provides a concrete $2 \times 3$ rational matrix $A$ and
     $x \in \mathbb{R}^3$ satisfying all hypotheses of Construction 1.
2. **Construction 2 (`twoColSignal`, `not_uniqueL11Recovery_twoColSignal`,
   `exists_pos_uniqueL12Recovery_and_not_uniqueL11Recovery`, `vdBergFriedlander09.tex:658–695`)**:
   - For $s, f \in \mathbb{R}^n$ with $\mathrm{Supp}(f) \subseteq \mathcal{I} = \mathrm{Supp}(s)$
     such that $\ell_1$ recovery fails for $f$ while $s$ admits a strict dual certificate
     $y \in \mathbb{R}^m$ with $\mathrm{rank}(A_{\mathcal{I}}) = |\mathcal{I}|$, the 2-column family
     $X_0(\gamma) = [(1 - \gamma) s,\ \gamma f]$ fails $\ell_{1,1}$ recovery for every
     $\gamma \neq 0$, is uniquely recovered by $\ell_{1,2}$ for sufficiently small
     $\gamma \in (0, 1)$, and fails $\ell_{1,2}$ recovery for $\gamma \in (0, 1)$ sufficiently
     close to $1$ whenever $f$ is not an $\ell_1$ minimizer.
3. **Corollary 3.4 (`exists_same_nonzeroRowFinset_and_signPattern_l12_sep`,
   `vdBergFriedlander09.tex:696–700`)**:
   - Explicit $A \in \mathbb{R}^{2 \times 3}$ and $X_1, X_2 \in \mathbb{R}^{3 \times 2}$ sharing
     the exact same row support `Matrix.nonzeroRowFinset` and entrywise sign pattern such that
     $\ell_{1,2}$ uniquely recovers $X_1$ from $AX_1$, whereas $X_2$ is not even an $\ell_{1,2}$
     minimizer for $AX_2$.

## Main declarations

- `Papers.arxiv_0904_2051.reducedDiagonalSignal`,
  `Papers.arxiv_0904_2051.uniqueL11Recovery_and_not_isL12Minimizer_diagonal`,
  `Papers.arxiv_0904_2051.uniqueL11Recovery_and_not_isL12Minimizer_reduced`,
  `Papers.arxiv_0904_2051.exists_construction1_witness`
- `Papers.arxiv_0904_2051.twoColSignal`,
  `Papers.arxiv_0904_2051.not_uniqueL11Recovery_twoColSignal`,
  `Papers.arxiv_0904_2051.exists_pos_uniqueL12Recovery_and_not_uniqueL11Recovery`
- `Papers.arxiv_0904_2051.exists_same_nonzeroRowFinset_and_signPattern_l12_sep`

## Source correspondence

- Subsection 3.2, Construction 1 (`vdBergFriedlander09.tex:637–656`):
  `reducedDiagonalSignal`, `uniqueL11Recovery_and_not_isL12Minimizer_diagonal`,
  `uniqueL11Recovery_and_not_isL12Minimizer_reduced`, `exists_construction1_witness`.
- Subsection 3.2, Construction 2 (`vdBergFriedlander09.tex:658–695`):
  `twoColSignal`, `nonzeroRowFinset_twoColSignal_eq`, `realSign_twoColSignal_eq`,
  `not_uniqueL11Recovery_twoColSignal`,
  `exists_pos_uniqueL12Recovery_and_not_uniqueL11Recovery`.
- Corollary 3.4 (`vdBergFriedlander09.tex:696–700`):
  `exists_same_nonzeroRowFinset_and_signPattern_l12_sep`.

## Formalization Notes

None in Subsection 3.2.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_0904_2051

section Counterexamples

variable {m n : ℕ}

private lemma l2Norm_single_one (j : Fin n) :
    ‖WithLp.toLp 2 (Pi.single j (1 : ℝ) : Fin n → ℝ)‖ = 1 := by
  rw [← l2Seminorm_apply, l2Seminorm_eq_sqrt, Finset.sum_eq_single j]
  · simp
  · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
  · simp

private lemma l2Norm_smul_real (c : ℝ) (v : Fin n → ℝ) :
    ‖WithLp.toLp 2 (c • v)‖ = |c| * ‖WithLp.toLp 2 v‖ := by
  rw [← l2Seminorm_apply, map_smul_eq_mul, Real.norm_eq_abs, l2Seminorm_apply]

/-- **Subsection 3.2, Construction 1 (full diagonal matrix)** (`vdBergFriedlander09.tex:637–656`):
Let $A \in \mathbb{R}^{m \times n}$ with $m < n$ have unit $\ell_2$-norm columns that are not
scalar multiples of each other ($|\langle A^{\downarrow i}, A^{\downarrow j}\rangle| < 1$ for
$i \neq j$), and let $x \in \mathbb{R}^n$ have at least $m + 1$ nonzero entries. Then
$X_0 = \mathrm{diag}(x) \in \mathbb{R}^{n \times n}$ can be uniquely recovered from $B = AX_0$
using $\ell_{1,1}$, but is not a solution of the $\ell_{1,2}$ problem `\eqref{Eq:L12}`. -/
theorem uniqueL11Recovery_and_not_isL12Minimizer_diagonal
    {A : Matrix (Fin m) (Fin n) ℝ} {x : Fin n → ℝ}
    (hUnit : ∀ j : Fin n, ‖WithLp.toLp 2 (A.col j)‖ = 1)
    (hAngle : ∀ i j : Fin n, i ≠ j → |A.col i ⬝ᵥ A.col j| < 1)
    (hSupp : m + 1 ≤ (Function.support x).ncard) :
    UniqueL11Recovery A (Matrix.diagonal x) ∧
      ¬IsL12Minimizer A (A * Matrix.diagonal x) (Matrix.diagonal x) := by
  let X₀ : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal x
  constructor
  · rw [uniqueL11Recovery_iff_forall_col_uniqueL1Recovery]
    intro k
    by_cases hxk : x k = 0
    · have hcol0 : X₀.col k = 0 := by
        ext j
        simp only [Matrix.col_apply, X₀, Matrix.diagonal_apply, Pi.zero_apply]
        split_ifs with hjk
        · subst hjk; exact hxk
        · rfl
      rw [hcol0, uniqueL1Recovery_def]
      intro v _ hne
      have h0 : ‖WithLp.toLp 1 (0 : Fin n → ℝ)‖ = 0 := by simp
      rw [h0, ← l1Seminorm_apply]
      exact lt_of_le_of_ne (apply_nonneg _ _)
        (Ne.symm (mt isDefinite_l1Seminorm.eq_zero_iff.mp hne))
    · let y : Fin m → ℝ := realSign (x k) • A.col k
      have hsupp_k : vecSupport (X₀.col k) = {k} := by
        ext j
        simp only [mem_vecSupport_iff, Matrix.col_apply, X₀, Matrix.diagonal_apply,
          Finset.mem_singleton]
        by_cases hjk : j = k
        · subst hjk; simp [hxk]
        · simp [hjk]
      refine uniqueL1Recovery_of_strictDualCertificate (y := y) ?_ ?_ ?_
      · intro j hj
        rw [hsupp_k, Finset.mem_singleton] at hj
        subst j
        have hdot : Aᵀ.mulVec y k = A.col k ⬝ᵥ y := by
          simp [Matrix.mulVec, dotProduct, Matrix.col_apply]
        rw [hdot]
        dsimp [y, X₀]
        rw [dotProduct_smul, smul_eq_mul, Matrix.diagonal_apply_eq]
        have hnorm_sq : A.col k ⬝ᵥ A.col k = 1 := by
          have := l2Seminorm_sq (A.col k)
          rw [l2Seminorm_apply, hUnit k, one_pow] at this
          simpa [dotProduct, sq] using this.symm
        rw [hnorm_sq, mul_one]
      · intro j hj
        rw [hsupp_k, Finset.mem_singleton] at hj
        have hdot : Aᵀ.mulVec y j = A.col j ⬝ᵥ y := by
          simp [Matrix.mulVec, dotProduct, Matrix.col_apply]
        rw [hdot]
        dsimp [y]
        rw [dotProduct_smul, smul_eq_mul, abs_mul, abs_realSign_eq_one hxk, one_mul]
        exact hAngle j k hj
      · rw [Fintype.linearIndependent_iff]
        intro c hc j
        have hj_eq : j.1 = k := Finset.mem_singleton.mp (hsupp_k ▸ j.2)
        have hcol_ne : A.col k ≠ 0 := fun h0 ↦ by
          have := hUnit k; rw [h0] at this; simp at this
        have hsingle : (∑ i : vecSupport (X₀.col k), c i • A.col i.1) = c j • A.col k := by
          rw [Finset.sum_eq_single j]
          · rw [hj_eq]
          · intro i _ hij
            exact (hij (Subtype.ext
              ((Finset.mem_singleton.mp (hsupp_k ▸ i.2)).trans hj_eq.symm))).elim
          · simp
        rw [hsingle] at hc
        exact (smul_eq_zero.mp hc).resolve_right hcol_ne
  · intro hmin
    obtain ⟨Y, hpd⟩ := (isL12Minimizer_iff_exists_primalDualOptimal A (A * X₀) X₀).mp hmin
    have hsub := ((isL12PrimalDualOptimal_iff_mem_l12RowSubdiff A (A * X₀) X₀ Y).mp hpd).2
    have hnot_li : ¬LinearIndependent ℝ (fun j : vecSupport x ↦ A.col j.1) := by
      intro hli
      have hcard := hli.fintype_card_le_finrank
      rw [Fintype.card_coe, card_vecSupport_eq_ncard_support, Module.finrank_pi,
        Fintype.card_fin] at hcard
      omega
    rw [Fintype.linearIndependent_iff] at hnot_li
    push Not at hnot_li
    obtain ⟨c, hc_sum, j₀, hj₀⟩ := hnot_li
    have hrow_on : ∀ j : vecSupport x,
        (Aᵀ * Y).row j.1 = realSign (x j.1) • (Pi.single j.1 (1 : ℝ) : Fin n → ℝ) := by
      intro j
      have hxj : x j.1 ≠ 0 := mem_vecSupport_iff.mp j.2
      have hXrow : X₀.row j.1 = x j.1 • (Pi.single j.1 (1 : ℝ) : Fin n → ℝ) := by
        ext k; simp [Matrix.row_apply, X₀, Matrix.diagonal_apply, Pi.single_apply, eq_comm]
      have hXrow_ne : X₀.row j.1 ≠ 0 := fun h0 ↦ by
        have := congr_fun h0 j.1; simp [Matrix.row_apply, X₀, hxj] at this
      have hnorm : ‖WithLp.toLp 2 (X₀.row j.1)‖ = |x j.1| := by
        rw [hXrow, l2Norm_smul_real, l2Norm_single_one, mul_one]
      have hmem := (mem_l12RowSubdiff_iff.mp (hsub j.1)).1 hXrow_ne
      rw [hmem, hnorm, hXrow, smul_smul, inv_abs_mul_self hxj]
    have hsum_zero : ∑ j : vecSupport x, c j * (Aᵀ * Y).row j.1 j₀.1 = 0 := by
      have h1 : ∑ j : vecSupport x, c j * (Aᵀ * Y).row j.1 j₀.1 =
          ∑ i : Fin m, (∑ j : vecSupport x, c j • A.col j.1) i * Y i j₀.1 := by
        simp only [Matrix.row_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_apply,
          Pi.smul_apply, Matrix.col_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h1, hc_sum]; simp
    have hsum_val : ∑ j : vecSupport x, c j * (Aᵀ * Y).row j.1 j₀.1 =
        c j₀ * realSign (x j₀.1) := by
      rw [Finset.sum_eq_single j₀]
      · rw [hrow_on j₀, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      · intro j _ hjj₀
        have hne : j₀.1 ≠ j.1 := fun h ↦ hjj₀ (Subtype.ext h.symm)
        rw [hrow_on j, Pi.smul_apply, Pi.single_eq_of_ne hne, smul_eq_mul, mul_zero, mul_zero]
      · simp
    rw [hsum_val] at hsum_zero
    have hsign_ne : realSign (x j₀.1) ≠ 0 := fun h0 ↦ by
      have := abs_realSign_eq_one (mem_vecSupport_iff.mp j₀.2); simp [h0] at this
    exact hj₀ ((mul_eq_zero.mp hsum_zero).resolve_right hsign_ne)

/-- Zero-columns-removed diagonal matrix $\tilde{X}_0 \in \mathbb{R}^{n \times |\mathrm{Supp}(x)|}$
obtained by retaining only the nonzero columns of $\mathrm{diag}(x)$
(`vdBergFriedlander09.tex:640–641`). -/
noncomputable def reducedDiagonalSignal (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin (vecSupport x).card) ℝ :=
  Matrix.of fun j k ↦ if j = ((Finset.equivFin (vecSupport x)).symm k).1 then x j else 0

@[simp]
lemma reducedDiagonalSignal_apply (x : Fin n → ℝ) (j : Fin n) (k : Fin (vecSupport x).card) :
    reducedDiagonalSignal x j k =
      if j = ((Finset.equivFin (vecSupport x)).symm k).1 then x j else 0 := by
  unfold reducedDiagonalSignal; rfl

/-- **Subsection 3.2, Construction 1 (with identically zero columns removed)**
(`vdBergFriedlander09.tex:640–656`):
Removing all identically zero columns from $\mathrm{diag}(x)$ yields
`reducedDiagonalSignal x` $\in \mathbb{R}^{n \times |\mathrm{Supp}(x)|}$, which is still
uniquely recovered from $B = A \tilde{X}_0$ by $\ell_{1,1}$, while failing to be an
$\ell_{1,2}$ minimizer whenever $|\mathrm{Supp}(x)| \ge m + 1$. -/
theorem uniqueL11Recovery_and_not_isL12Minimizer_reduced
    {A : Matrix (Fin m) (Fin n) ℝ} {x : Fin n → ℝ}
    (hUnit : ∀ j : Fin n, ‖WithLp.toLp 2 (A.col j)‖ = 1)
    (hAngle : ∀ i j : Fin n, i ≠ j → |A.col i ⬝ᵥ A.col j| < 1)
    (hSupp : m + 1 ≤ (Function.support x).ncard) :
    UniqueL11Recovery A (reducedDiagonalSignal x) ∧
      ¬IsL12Minimizer A (A * reducedDiagonalSignal x) (reducedDiagonalSignal x) := by
  let e : vecSupport x ≃ Fin (vecSupport x).card := Finset.equivFin (vecSupport x)
  let X₀ : Matrix (Fin n) (Fin (vecSupport x).card) ℝ := reducedDiagonalSignal x
  constructor
  · rw [uniqueL11Recovery_iff_forall_col_uniqueL1Recovery]
    intro k
    let k' : vecSupport x := e.symm k
    have hxk : x k'.1 ≠ 0 := mem_vecSupport_iff.mp k'.2
    let y : Fin m → ℝ := realSign (x k'.1) • A.col k'.1
    have hsupp_k : vecSupport (X₀.col k) = {k'.1} := by
      ext j
      simp only [mem_vecSupport_iff, Matrix.col_apply, X₀, reducedDiagonalSignal_apply,
        Finset.mem_singleton]
      by_cases hjk : j = k'.1
      · subst hjk; simp [e, k', hxk]
      · simp [e, k', hjk]
    refine uniqueL1Recovery_of_strictDualCertificate (y := y) ?_ ?_ ?_
    · intro j hj
      rw [hsupp_k, Finset.mem_singleton] at hj
      subst j
      have hdot : Aᵀ.mulVec y k'.1 = A.col k'.1 ⬝ᵥ y := by
        simp [Matrix.mulVec, dotProduct, Matrix.col_apply]
      rw [hdot]
      dsimp [y, X₀]
      rw [dotProduct_smul, smul_eq_mul, reducedDiagonalSignal_apply]
      change realSign (x k'.1) * (A.col k'.1 ⬝ᵥ A.col k'.1) =
        realSign (if k'.1 = k'.1 then x k'.1 else 0)
      simp only [↓reduceIte]
      have hnorm_sq : A.col k'.1 ⬝ᵥ A.col k'.1 = 1 := by
        have := l2Seminorm_sq (A.col k'.1)
        rw [l2Seminorm_apply, hUnit k'.1, one_pow] at this
        simpa [dotProduct, sq] using this.symm
      rw [hnorm_sq, mul_one]
    · intro j hj
      rw [hsupp_k, Finset.mem_singleton] at hj
      have hdot : Aᵀ.mulVec y j = A.col j ⬝ᵥ y := by
        simp [Matrix.mulVec, dotProduct, Matrix.col_apply]
      rw [hdot]
      dsimp [y]
      rw [dotProduct_smul, smul_eq_mul, abs_mul, abs_realSign_eq_one hxk, one_mul]
      exact hAngle j k'.1 hj
    · rw [Fintype.linearIndependent_iff]
      intro c hc j
      have hj_eq : j.1 = k'.1 := Finset.mem_singleton.mp (hsupp_k ▸ j.2)
      have hcol_ne : A.col k'.1 ≠ 0 := fun h0 ↦ by
        have := hUnit k'.1; rw [h0] at this; simp at this
      have hsingle : (∑ i : vecSupport (X₀.col k), c i • A.col i.1) = c j • A.col k'.1 := by
        rw [Finset.sum_eq_single j]
        · rw [hj_eq]
        · intro i _ hij
          exact (hij (Subtype.ext
            ((Finset.mem_singleton.mp (hsupp_k ▸ i.2)).trans hj_eq.symm))).elim
        · simp
      rw [hsingle] at hc
      exact (smul_eq_zero.mp hc).resolve_right hcol_ne
  · intro hmin
    obtain ⟨Y, hpd⟩ := (isL12Minimizer_iff_exists_primalDualOptimal A (A * X₀) X₀).mp hmin
    have hsub := ((isL12PrimalDualOptimal_iff_mem_l12RowSubdiff A (A * X₀) X₀ Y).mp hpd).2
    have hnot_li : ¬LinearIndependent ℝ (fun j : vecSupport x ↦ A.col j.1) := by
      intro hli
      have hcard := hli.fintype_card_le_finrank
      rw [Fintype.card_coe, card_vecSupport_eq_ncard_support, Module.finrank_pi,
        Fintype.card_fin] at hcard
      omega
    rw [Fintype.linearIndependent_iff] at hnot_li
    push Not at hnot_li
    obtain ⟨c, hc_sum, j₀, hj₀⟩ := hnot_li
    have hrow_on : ∀ j : vecSupport x,
        (Aᵀ * Y).row j.1 =
          realSign (x j.1) • (Pi.single (e j) (1 : ℝ) : Fin (vecSupport x).card → ℝ) := by
      intro j
      have hxj : x j.1 ≠ 0 := mem_vecSupport_iff.mp j.2
      have hXrow : X₀.row j.1 =
          x j.1 • (Pi.single (e j) (1 : ℝ) : Fin (vecSupport x).card → ℝ) := by
        ext k
        simp only [Matrix.row_apply, X₀, reducedDiagonalSignal_apply,
          Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        by_cases hjk : e j = k
        · subst hjk
          have hsymm : ((Finset.equivFin (vecSupport x)).symm (e j)).1 = j.1 :=
            congr_arg Subtype.val (e.symm_apply_apply j)
          simp [hsymm]
        · have hne_sub : j ≠ (Finset.equivFin (vecSupport x)).symm k :=
            fun h ↦ hjk ((e.eq_symm_apply).mp h)
          have hval : j.1 ≠ ((Finset.equivFin (vecSupport x)).symm k).1 :=
            fun h ↦ hne_sub (Subtype.ext h)
          simp [hval, Ne.symm hjk]
      have hXrow_ne : X₀.row j.1 ≠ 0 := fun h0 ↦ by
        have := congr_fun h0 (e j)
        have hsymm : ((Finset.equivFin (vecSupport x)).symm (e j)).1 = j.1 :=
          congr_arg Subtype.val (e.symm_apply_apply j)
        simp [Matrix.row_apply, X₀, reducedDiagonalSignal_apply, hsymm, hxj] at this
      have hnorm : ‖WithLp.toLp 2 (X₀.row j.1)‖ = |x j.1| := by
        rw [hXrow, l2Norm_smul_real, l2Norm_single_one, mul_one]
      have hmem := (mem_l12RowSubdiff_iff.mp (hsub j.1)).1 hXrow_ne
      rw [hmem, hnorm, hXrow, smul_smul, inv_abs_mul_self hxj]
    have hsum_zero : ∑ j : vecSupport x, c j * (Aᵀ * Y).row j.1 (e j₀) = 0 := by
      have h1 : ∑ j : vecSupport x, c j * (Aᵀ * Y).row j.1 (e j₀) =
          ∑ i : Fin m, (∑ j : vecSupport x, c j • A.col j.1) i * Y i (e j₀) := by
        simp only [Matrix.row_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_apply,
          Pi.smul_apply, Matrix.col_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h1, hc_sum]; simp
    have hsum_val : ∑ j : vecSupport x, c j * (Aᵀ * Y).row j.1 (e j₀) =
        c j₀ * realSign (x j₀.1) := by
      rw [Finset.sum_eq_single j₀]
      · rw [hrow_on j₀, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      · intro j _ hjj₀
        have he_ne : e j₀ ≠ e j := e.injective.ne hjj₀.symm
        rw [hrow_on j, Pi.smul_apply, Pi.single_eq_of_ne he_ne, smul_eq_mul, mul_zero,
          mul_zero]
      · simp
    rw [hsum_val] at hsum_zero
    have hsign_ne : realSign (x j₀.1) ≠ 0 := fun h0 ↦ by
      have := abs_realSign_eq_one (mem_vecSupport_iff.mp j₀.2); simp [h0] at this
    exact hj₀ ((mul_eq_zero.mp hsum_zero).resolve_right hsign_ne)

/-- Concrete non-vacuity witness for Construction 1 (`m = 2 < n = 3`):
$A = \begin{bmatrix} 1 & 0 & 3/5 \\ 0 & 1 & 4/5 \end{bmatrix}$ and $x = (1, 1, 1)^T$. -/
theorem exists_construction1_witness :
    ∃ (A : Matrix (Fin 2) (Fin 3) ℝ) (x : Fin 3 → ℝ),
      (∀ j : Fin 3, ‖WithLp.toLp 2 (A.col j)‖ = 1) ∧
      (∀ i j : Fin 3, i ≠ j → |A.col i ⬝ᵥ A.col j| < 1) ∧
      2 + 1 ≤ (Function.support x).ncard := by
  let A : Matrix (Fin 2) (Fin 3) ℝ := !![1, 0, 3 / 5; 0, 1, 4 / 5]
  let x : Fin 3 → ℝ := ![1, 1, 1]
  refine ⟨A, x, ?_, ?_, ?_⟩
  · intro j
    rw [← l2Seminorm_apply, l2Seminorm_eq_sqrt, Fin.sum_univ_two]
    fin_cases j <;> simp [A, Matrix.col_apply]
    norm_num
  · intro i j hij
    simp only [dotProduct, Fin.sum_univ_two, Matrix.col_apply]
    fin_cases i <;> fin_cases j <;> simp [A] at hij ⊢ <;> norm_num
  · rw [← card_vecSupport_eq_ncard_support]
    have hsupp : vecSupport x = Finset.univ := by
      ext j; fin_cases j <;> simp [x]
    simp [hsupp]

/-- The 2-column matrix $X_0(\gamma) = [(1 - \gamma) s,\ \gamma f] \in \mathbb{R}^{n \times 2}$
used in Subsection 3.2 to compare $\ell_{1,2}$ and $\ell_{1,1}$ recovery
(`vdBergFriedlander09.tex:672`). -/
def twoColSignal (s f : Fin n → ℝ) (γ : ℝ) : Matrix (Fin n) (Fin 2) ℝ :=
  Matrix.of fun j k ↦ if k = 0 then (1 - γ) * s j else γ * f j

lemma twoColSignal_def (s f : Fin n → ℝ) (γ : ℝ) :
    twoColSignal s f γ = Matrix.of fun j k ↦ if k = 0 then (1 - γ) * s j else γ * f j := by
  unfold twoColSignal; rfl

@[simp]
lemma twoColSignal_zero (s f : Fin n → ℝ) (γ : ℝ) (j : Fin n) :
    twoColSignal s f γ j 0 = (1 - γ) * s j := by
  unfold twoColSignal; rfl

@[simp]
lemma twoColSignal_one (s f : Fin n → ℝ) (γ : ℝ) (j : Fin n) :
    twoColSignal s f γ j 1 = γ * f j := by
  unfold twoColSignal; rfl

@[simp]
lemma col_twoColSignal_zero (s f : Fin n → ℝ) (γ : ℝ) :
    (twoColSignal s f γ).col 0 = (1 - γ) • s := by
  ext j; simp

@[simp]
lemma col_twoColSignal_one (s f : Fin n → ℝ) (γ : ℝ) :
    (twoColSignal s f γ).col 1 = γ • f := by
  ext j; simp

lemma nonzeroRowFinset_twoColSignal_eq {s f : Fin n → ℝ} {γ : ℝ}
    (hγ1 : γ < 1) (hsupp : vecSupport f ⊆ vecSupport s) :
    (twoColSignal s f γ).nonzeroRowFinset = vecSupport s := by
  ext j
  rw [Matrix.mem_nonzeroRowFinset_iff_row_ne_zero, mem_vecSupport_iff]
  constructor
  · intro hj hsj
    apply hj
    have hfj : f j = 0 := by
      by_contra hne
      exact (mem_vecSupport_iff.mp (hsupp (mem_vecSupport_iff.mpr hne))) hsj
    ext k; fin_cases k <;> simp [hsj, hfj]
  · intro hsj hrow
    have h0 := congr_fun hrow 0
    simp only [Matrix.row_apply, twoColSignal_zero, Pi.zero_apply] at h0
    exact hsj ((mul_eq_zero.mp h0).resolve_left (by linarith))

lemma realSign_twoColSignal_eq (s f : Fin n → ℝ) {γ₁ γ₂ : ℝ}
    (hγ₁0 : 0 < γ₁) (hγ₁1 : γ₁ < 1) (hγ₂0 : 0 < γ₂) (hγ₂1 : γ₂ < 1)
    (j : Fin n) (k : Fin 2) :
    realSign (twoColSignal s f γ₁ j k) = realSign (twoColSignal s f γ₂ j k) := by
  fin_cases k
  · simp only [Fin.zero_eta, twoColSignal_zero]
    rw [realSign_mul_pos (sub_pos.mpr hγ₁1), realSign_mul_pos (sub_pos.mpr hγ₂1)]
  · simp only [Fin.mk_one, twoColSignal_one]
    rw [realSign_mul_pos hγ₁0, realSign_mul_pos hγ₂0]

/-- For every $\gamma \neq 0$, if individual $\ell_1$ recovery fails for $f$, then $\ell_{1,1}$
recovery fails for $X_0(\gamma) = [(1-\gamma)s, \gamma f]$ (`vdBergFriedlander09.tex:674–676`). -/
theorem not_uniqueL11Recovery_twoColSignal {A : Matrix (Fin m) (Fin n) ℝ}
    {s f : Fin n → ℝ} {γ : ℝ} (hγ : γ ≠ 0) (hf : ¬UniqueL1Recovery A f) :
    ¬UniqueL11Recovery A (twoColSignal s f γ) := by
  intro h11
  have hcol1 := (uniqueL11Recovery_iff_forall_col_uniqueL1Recovery A (twoColSignal s f γ)).mp h11 1
  rw [col_twoColSignal_one] at hcol1
  apply hf
  rw [uniqueL1Recovery_iff_ker] at hcol1 ⊢
  intro z hz hzne
  have hγz_ker : γ • z ∈ LinearMap.ker A.mulVecLin := by
    rw [LinearMap.mem_ker, map_smul, LinearMap.mem_ker.mp hz, smul_zero]
  have hlt := hcol1 (γ • z) hγz_ker (smul_ne_zero hγ hzne)
  rw [← smul_add, ← l1Seminorm_apply, ← l1Seminorm_apply, map_smul_eq_mul, map_smul_eq_mul,
    l1Seminorm_apply, l1Seminorm_apply] at hlt
  exact lt_of_mul_lt_mul_left hlt (norm_nonneg γ)

private lemma exists_dual_basis_of_linearIndependent {A : Matrix (Fin m) (Fin n) ℝ}
    {I : Finset (Fin n)} (hLI : LinearIndependent ℝ (fun j : I ↦ A.col j.1)) (i : I) :
    ∃ yBar : Fin m → ℝ, ∀ j : I, Aᵀ.mulVec yBar j.1 = if j = i then 1 else 0 := by
  let S := Submodule.span ℝ (Set.range (fun j : I ↦ A.col j.1))
  let b : Module.Basis I ℝ S := Module.Basis.span hLI
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl S
  let φ : (Fin m → ℝ) →ₗ[ℝ] ℝ := (b.coord i) ∘ₗ S.projectionOnto C hC
  let yBar : Fin m → ℝ := fun l ↦ φ (Pi.single l (1 : ℝ))
  refine ⟨yBar, fun j ↦ ?_⟩
  have hmem : A.col j.1 ∈ S := Submodule.subset_span ⟨j, rfl⟩
  have hproj : S.projectionOnto C hC (A.col j.1) = ⟨A.col j.1, hmem⟩ :=
    Submodule.projectionOnto_apply_left hC ⟨A.col j.1, hmem⟩
  have hbj : (⟨A.col j.1, hmem⟩ : S) = b j := (Module.Basis.span_apply hLI j).symm
  have hφ : φ (A.col j.1) = if j = i then 1 else 0 := by
    change (b.coord i) (S.projectionOnto C hC (A.col j.1)) = _
    rw [hproj, hbj, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  have hdot : Aᵀ.mulVec yBar j.1 = φ (A.col j.1) := by
    have hsum : A.col j.1 = ∑ l : Fin m, A.col j.1 l • Pi.single l (1 : ℝ) := by
      ext l; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hsum]
    rw [map_sum]
    simp [Matrix.mulVec, dotProduct, Matrix.col_apply, yBar]
  rw [hdot, hφ]

/-- **Subsection 3.2, Construction 2: Recovery using $\ell_{1,2}$ where $\ell_{1,1}$ fails**
(`vdBergFriedlander09.tex:658–695`):
Let $s, f \in \mathbb{R}^n$ have $\mathrm{Supp}(f) \subseteq \mathcal{I} = \mathrm{Supp}(s)$ such
that $\ell_1$ recovery fails for $f$ while $s$ has a strict dual certificate $y \in \mathbb{R}^m$
with $\mathrm{rank}(A_{\mathcal{I}}) = |\mathcal{I}|$. Then for sufficiently small
$\gamma \in (0, 1)$, $X_0(\gamma) = [(1-\gamma)s, \gamma f]$ is uniquely recovered by $\ell_{1,2}$
while failing $\ell_{1,1}$ recovery; and if $f$ is not an $\ell_1$ minimizer, then for
$\gamma \in (0, 1)$ sufficiently close to $1$, $\ell_{1,2}$ recovery of $X_0(\gamma)$ also fails. -/
theorem exists_pos_uniqueL12Recovery_and_not_uniqueL11Recovery
    {A : Matrix (Fin m) (Fin n) ℝ} {s f : Fin n → ℝ} {y : Fin m → ℝ}
    (hsupp : vecSupport f ⊆ vecSupport s)
    (hf : ¬UniqueL1Recovery A f)
    (hOn : ∀ j ∈ vecSupport s, Aᵀ.mulVec y j = realSign (s j))
    (hOff : ∀ j ∉ vecSupport s, |Aᵀ.mulVec y j| < 1)
    (hLI : LinearIndependent ℝ (fun j : vecSupport s ↦ A.col j.1)) :
    (∃ γ₀ > 0, γ₀ < 1 ∧ ∀ γ, 0 < γ → γ < γ₀ →
      UniqueL12Recovery A (twoColSignal s f γ) ∧
        ¬UniqueL11Recovery A (twoColSignal s f γ)) ∧
      (¬IsL1Minimizer A (A.mulVec f) f →
        ∃ γ₁ > 0, γ₁ < 1 ∧ ∀ γ, γ₁ < γ → γ < 1 →
          ¬IsL12Minimizer A (A * twoColSignal s f γ) (twoColSignal s f γ)) := by
  let I : Finset (Fin n) := vecSupport s
  choose yBar hyBar using exists_dual_basis_of_linearIndependent (I := I) hLI
  constructor
  · let M : ℝ := 1 + ∑ j : Fin n, ∑ i : I, (2 * |f i.1| / |s i.1|) * |Aᵀ.mulVec (yBar i) j|
    have hM_pos : 1 ≤ M :=
      le_add_of_nonneg_right
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
    let δ : ℝ := 1 / (1 + ∑ j ∈ Iᶜ, 1 / (1 - |Aᵀ.mulVec y j|))
    have hδ_pos : 0 < δ := by
      have hsum_nonneg : 0 ≤ ∑ j ∈ Iᶜ, 1 / (1 - |Aᵀ.mulVec y j|) :=
        Finset.sum_nonneg fun j hj ↦ by
          have := hOff j (Finset.mem_compl.mp hj); positivity
      dsimp [δ]; positivity
    have hδ_le : ∀ j ∉ I, |Aᵀ.mulVec y j| + δ ≤ 1 := by
      intro j hj
      have hjc : j ∈ Iᶜ := Finset.mem_compl.mpr hj
      have hlt : 0 < 1 - |Aᵀ.mulVec y j| := sub_pos.mpr (hOff j hj)
      have h1 : 1 / (1 - |Aᵀ.mulVec y j|) ≤ ∑ k ∈ Iᶜ, 1 / (1 - |Aᵀ.mulVec y k|) :=
        Finset.single_le_sum (f := fun k ↦ 1 / (1 - |Aᵀ.mulVec y k|))
          (fun k hk ↦ by have := sub_pos.mpr (hOff k (Finset.mem_compl.mp hk)); positivity) hjc
      have hterm : 1 / (1 - |Aᵀ.mulVec y j|) ≤ 1 + ∑ k ∈ Iᶜ, 1 / (1 - |Aᵀ.mulVec y k|) := by
        linarith
      have hden_pos : 0 < 1 + ∑ k ∈ Iᶜ, 1 / (1 - |Aᵀ.mulVec y k|) :=
        lt_of_lt_of_le (div_pos one_pos hlt) hterm
      have hδ_bound : δ ≤ 1 - |Aᵀ.mulVec y j| := by
        change 1 / (1 + ∑ k ∈ Iᶜ, 1 / (1 - |Aᵀ.mulVec y k|)) ≤ 1 - |Aᵀ.mulVec y j|
        rw [div_le_iff₀ hden_pos]
        exact ((div_le_iff₀ hlt).mp hterm).trans_eq (mul_comm _ _)
      linarith
    let γ₀ : ℝ := min (1 / 2) (δ / (2 * M))
    have hγ₀_pos : 0 < γ₀ := lt_min (by norm_num) (by positivity)
    have hγ₀_lt_one : γ₀ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    refine ⟨γ₀, hγ₀_pos, hγ₀_lt_one, fun γ hγ0 hγγ₀ ↦ ?_⟩
    have hγ_half : γ < 1 / 2 := hγγ₀.trans_le (min_le_left _ _)
    have hγ_one : γ < 1 := hγ_half.trans (by norm_num)
    refine ⟨?_, not_uniqueL11Recovery_twoColSignal hγ0.ne' hf⟩
    let X₀ := twoColSignal s f γ
    have hrow_supp : X₀.nonzeroRowFinset = I := nonzeroRowFinset_twoColSignal_eq hγ_one hsupp
    let u₁ : I → ℝ := fun i ↦ (‖WithLp.toLp 2 (X₀.row i.1)‖)⁻¹ * ((1 - γ) * s i.1)
    let u₂ : I → ℝ := fun i ↦ (‖WithLp.toLp 2 (X₀.row i.1)‖)⁻¹ * (γ * f i.1)
    let Y : Matrix (Fin m) (Fin 2) ℝ := Matrix.of fun l k ↦
      if k = 0 then y l + ∑ i : I, (u₁ i - realSign (s i.1)) * yBar i l
      else ∑ i : I, u₂ i * yBar i l
    have hY0 (l : Fin m) : Y l 0 = y l + ∑ i : I, (u₁ i - realSign (s i.1)) * yBar i l := rfl
    have hY1 (l : Fin m) : Y l 1 = ∑ i : I, u₂ i * yBar i l := rfl
    have hATY0 : ∀ j : Fin n,
        (Aᵀ * Y).row j 0 =
          Aᵀ.mulVec y j + ∑ i : I, (u₁ i - realSign (s i.1)) * Aᵀ.mulVec (yBar i) j := by
      intro j
      simp only [Matrix.row_apply, Matrix.mul_apply, hY0, mul_add, Finset.sum_add_distrib,
        Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    have hATY1 : ∀ j : Fin n,
        (Aᵀ * Y).row j 1 = ∑ i : I, u₂ i * Aᵀ.mulVec (yBar i) j := by
      intro j
      simp only [Matrix.row_apply, Matrix.mul_apply, hY1, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    refine uniqueL12Recovery_of_suffCond (Y := Y) ?_ ?_ (hrow_supp ▸ hLI)
    · intro j hj
      have hjI : j ∈ I := hrow_supp ▸ hj
      ext k
      fin_cases k
      · simp only [Fin.zero_eta, hATY0 j, hOn j hjI, hyBar _ ⟨j, hjI⟩, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
        rw [Matrix.row_apply]
        simp [u₁, X₀]
      · simp only [Fin.mk_one, hATY1 j, hyBar _ ⟨j, hjI⟩, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
        rw [Matrix.row_apply]
        simp [u₂, X₀]
    · intro j hj
      have hjI : j ∉ I := hrow_supp ▸ hj
      have hubound : ∀ i : I,
          |u₁ i - realSign (s i.1)| ≤ (2 * |f i.1| / |s i.1|) * γ ∧
            |u₂ i| ≤ (2 * |f i.1| / |s i.1|) * γ := by
        intro i
        have hsi : s i.1 ≠ 0 := mem_vecSupport_iff.mp i.2
        have hsi_pos : 0 < |s i.1| := abs_pos.mpr hsi
        have h1γ_pos : 1 / 2 < 1 - γ := by linarith
        have hN_nn : 0 ≤ ‖WithLp.toLp 2 (X₀.row i.1)‖ := norm_nonneg _
        have hN_ge : (1 - γ) * |s i.1| ≤ ‖WithLp.toLp 2 (X₀.row i.1)‖ := by
          have hsq : ((1 - γ) * |s i.1|) ^ 2 ≤ ‖WithLp.toLp 2 (X₀.row i.1)‖ ^ 2 := by
            rw [← l2Seminorm_apply, l2Seminorm_sq, Fin.sum_univ_two]
            simp only [Matrix.row_apply, X₀, twoColSignal_zero, twoColSignal_one, mul_pow, sq_abs]
            have h0 : 0 ≤ γ ^ 2 * f i.1 ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
            linarith
          exact nonneg_le_nonneg_of_sq_le_sq hN_nn (by simpa [sq] using hsq)
        have hN_pos : 0 < ‖WithLp.toLp 2 (X₀.row i.1)‖ := lt_of_lt_of_le (by positivity) hN_ge
        have hN_le : ‖WithLp.toLp 2 (X₀.row i.1)‖ ≤ (1 - γ) * |s i.1| + γ * |f i.1| := by
          have hsq : ‖WithLp.toLp 2 (X₀.row i.1)‖ ^ 2 ≤
              ((1 - γ) * |s i.1| + γ * |f i.1|) ^ 2 := by
            rw [← l2Seminorm_apply, l2Seminorm_sq, Fin.sum_univ_two]
            simp only [Matrix.row_apply, X₀, twoColSignal_zero, twoColSignal_one]
            have hnn : 0 ≤ 2 * ((1 - γ) * |s i.1|) * (γ * |f i.1|) := by positivity
            have h1s : ((1 - γ) * s i.1) ^ 2 = ((1 - γ) * |s i.1|) ^ 2 := by
              rw [mul_pow, mul_pow, sq_abs]
            have h2f : (γ * f i.1) ^ 2 = (γ * |f i.1|) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
            linarith
          have hrhs_nn : 0 ≤ (1 - γ) * |s i.1| + γ * |f i.1| :=
            add_nonneg (mul_nonneg (sub_nonneg.mpr hγ_one.le) (abs_nonneg _))
              (mul_nonneg hγ0.le (abs_nonneg _))
          exact nonneg_le_nonneg_of_sq_le_sq hrhs_nn (by simpa [sq] using hsq)
        have hquot_le : (γ * |f i.1|) / ‖WithLp.toLp 2 (X₀.row i.1)‖ ≤
            (2 * |f i.1| / |s i.1|) * γ := by
          have h1 : (γ * |f i.1|) / ‖WithLp.toLp 2 (X₀.row i.1)‖ ≤
              (γ * |f i.1|) / ((1 - γ) * |s i.1|) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hN_ge
          have h2 : (γ * |f i.1|) / ((1 - γ) * |s i.1|) ≤
              (γ * |f i.1|) / ((1 / 2) * |s i.1|) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_right h1γ_pos.le hsi_pos.le)
          have h3 : (γ * |f i.1|) / ((1 / 2) * |s i.1|) = (2 * |f i.1| / |s i.1|) * γ := by
            field_simp
          exact h1.trans (h2.trans_eq h3)
        refine ⟨?_, ?_⟩
        · have hu₁_eq : u₁ i - realSign (s i.1) =
              realSign (s i.1) * (((1 - γ) * |s i.1| - ‖WithLp.toLp 2 (X₀.row i.1)‖) /
                ‖WithLp.toLp 2 (X₀.row i.1)‖) := by
            dsimp [u₁]
            have h1 : (1 - γ) * s i.1 = realSign (s i.1) * ((1 - γ) * |s i.1|) := by
              conv_lhs => rw [self_eq_realSign_mul_abs (s i.1)]
              ring
            rw [h1]
            field_simp
          rw [hu₁_eq, abs_mul, abs_realSign_eq_one hsi, one_mul, abs_div,
            abs_of_pos hN_pos, abs_of_nonpos (sub_nonpos.mpr hN_ge), neg_sub]
          have hdiff : ‖WithLp.toLp 2 (X₀.row i.1)‖ - (1 - γ) * |s i.1| ≤ γ * |f i.1| := by
            linarith
          exact (div_le_div_of_nonneg_right hdiff hN_pos.le).trans hquot_le
        · dsimp [u₂]
          rw [← div_eq_inv_mul, abs_div, abs_of_pos hN_pos, abs_mul, abs_of_pos hγ0]
          exact hquot_le
      have hsum_bound : ∀ w : I → ℝ, (∀ i : I, |w i| ≤ (2 * |f i.1| / |s i.1|) * γ) →
          |∑ i : I, w i * Aᵀ.mulVec (yBar i) j| ≤ M * γ := by
        intro w hw
        calc
          |∑ i : I, w i * Aᵀ.mulVec (yBar i) j|
            ≤ ∑ i : I, |w i * Aᵀ.mulVec (yBar i) j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : I, ((2 * |f i.1| / |s i.1|) * γ) * |Aᵀ.mulVec (yBar i) j| :=
              Finset.sum_le_sum fun i _ ↦ by
                rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hw i) (abs_nonneg _)
          _ = (∑ i : I, (2 * |f i.1| / |s i.1|) * |Aᵀ.mulVec (yBar i) j|) * γ := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
          _ ≤ M * γ := by
              refine mul_le_mul_of_nonneg_right ?_ hγ0.le
              have hle_j : (∑ i : I, (2 * |f i.1| / |s i.1|) * |Aᵀ.mulVec (yBar i) j|) ≤
                  ∑ k : Fin n, ∑ i : I, (2 * |f i.1| / |s i.1|) * |Aᵀ.mulVec (yBar i) k| :=
                Finset.single_le_sum
                  (f := fun k ↦ ∑ i : I, (2 * |f i.1| / |s i.1|) * |Aᵀ.mulVec (yBar i) k|)
                  (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ j)
              exact le_add_of_nonneg_of_le zero_le_one hle_j
      have hcol0_bound : |(Aᵀ * Y).row j 0| ≤ |Aᵀ.mulVec y j| + M * γ := by
        rw [hATY0 j]
        exact (abs_add_le _ _).trans (add_le_add_right (hsum_bound _ fun i ↦ (hubound i).1) _)
      have hcol1_bound : |(Aᵀ * Y).row j 1| ≤ M * γ := by
        rw [hATY1 j]
        exact hsum_bound _ fun i ↦ (hubound i).2
      have hl2_le_l1 : ‖WithLp.toLp 2 ((Aᵀ * Y).row j)‖ ≤
          |(Aᵀ * Y).row j 0| + |(Aᵀ * Y).row j 1| := by
        have hsq : ‖WithLp.toLp 2 ((Aᵀ * Y).row j)‖ ^ 2 ≤
            (|(Aᵀ * Y).row j 0| + |(Aᵀ * Y).row j 1|) ^ 2 := by
          rw [← l2Seminorm_apply, l2Seminorm_sq, Fin.sum_univ_two]
          have hnn : 0 ≤ 2 * |(Aᵀ * Y).row j 0| * |(Aᵀ * Y).row j 1| := by positivity
          linarith [sq_abs ((Aᵀ * Y).row j 0), sq_abs ((Aᵀ * Y).row j 1)]
        exact nonneg_le_nonneg_of_sq_le_sq (add_nonneg (abs_nonneg _) (abs_nonneg _))
          (by simpa [sq] using hsq)
      have hMγ_lt : 2 * (M * γ) < δ := by
        have hγ_lt : γ < δ / (2 * M) := hγγ₀.trans_le (min_le_right _ _)
        have := (lt_div_iff₀ (by positivity : 0 < 2 * M)).mp hγ_lt
        linarith
      linarith [hδ_le j hjI]
  · intro hf_not_min
    rw [isL1Minimizer_def] at hf_not_min
    push Not at hf_not_min
    obtain ⟨f', hf'_eq, hf'_lt⟩ := hf_not_min rfl
    let Δ : ℝ := ‖WithLp.toLp 1 f‖ - ‖WithLp.toLp 1 f'‖
    have hΔ_pos : 0 < Δ := sub_pos.mpr hf'_lt
    let γ₁ : ℝ := (1 + ‖WithLp.toLp 1 s‖) / (1 + ‖WithLp.toLp 1 s‖ + Δ)
    have hγ₁_pos : 0 < γ₁ := by have := norm_nonneg (WithLp.toLp 1 s); dsimp [γ₁]; positivity
    have hγ₁_lt_one : γ₁ < 1 := by
      have := norm_nonneg (WithLp.toLp 1 s); dsimp [γ₁]; rw [div_lt_one (by positivity)]; linarith
    refine ⟨γ₁, hγ₁_pos, hγ₁_lt_one, fun γ hγ₁γ hγ1 hmin ↦ ?_⟩
    let X' : Matrix (Fin n) (Fin 2) ℝ := twoColSignal s f' γ
    have hAX' : A * X' = A * twoColSignal s f γ := by
      ext i k
      fin_cases k
      · simp [Matrix.mul_apply, X']
      · have hi := congr_fun hf'_eq i
        simp only [Matrix.mulVec, dotProduct] at hi
        simp only [Fin.mk_one, Matrix.mul_apply, X', twoColSignal_one]
        calc
          ∑ j : Fin n, A i j * (γ * f' j) = γ * ∑ j : Fin n, A i j * f' j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
          _ = γ * ∑ j : Fin n, A i j * f j := by rw [hi]
          _ = ∑ j : Fin n, A i j * (γ * f j) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [isL12Minimizer_def, isRowNormMinimizer_def] at hmin
    simp_rw [← l12Norm_eq_sumOfRowNorms] at hmin
    have hle : l12Norm (twoColSignal s f γ) ≤ l12Norm X' := hmin.2 X' hAX'
    have hlow : γ * ‖WithLp.toLp 1 f‖ ≤ l12Norm (twoColSignal s f γ) := by
      rw [l12Norm_eq_sum_l2Norm, ← l1Seminorm_apply, l1Seminorm_eq_sum_abs, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hsq : (γ * |f j|) ^ 2 ≤ ‖WithLp.toLp 2 ((twoColSignal s f γ).row j)‖ ^ 2 := by
        rw [← l2Seminorm_apply, l2Seminorm_sq, Fin.sum_univ_two]
        simp only [Matrix.row_apply, twoColSignal_zero, twoColSignal_one, mul_pow, sq_abs]
        have h0 : 0 ≤ (1 - γ) ^ 2 * s j ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
        linarith
      exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq)
    have hhigh : l12Norm X' ≤ (1 - γ) * ‖WithLp.toLp 1 s‖ + γ * ‖WithLp.toLp 1 f'‖ := by
      rw [l12Norm_eq_sum_l2Norm, ← l1Seminorm_apply, ← l1Seminorm_apply, l1Seminorm_eq_sum_abs,
        l1Seminorm_eq_sum_abs, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hγ0 : 0 < γ := hγ₁_pos.trans hγ₁γ
      have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
      have hsq : ‖WithLp.toLp 2 (X'.row j)‖ ^ 2 ≤
          ((1 - γ) * |s j| + γ * |f' j|) ^ 2 := by
        rw [← l2Seminorm_apply, l2Seminorm_sq, Fin.sum_univ_two]
        simp only [Matrix.row_apply, X', twoColSignal_zero, twoColSignal_one]
        have hnn : 0 ≤ 2 * ((1 - γ) * |s j|) * (γ * |f' j|) := by positivity
        have h1s : ((1 - γ) * s j) ^ 2 = ((1 - γ) * |s j|) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
        have h2f : (γ * f' j) ^ 2 = (γ * |f' j|) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
        linarith
      have hrhs_nn : 0 ≤ (1 - γ) * |s j| + γ * |f' j| :=
        add_nonneg (mul_nonneg h1γ.le (abs_nonneg _)) (mul_nonneg hγ0.le (abs_nonneg _))
      exact nonneg_le_nonneg_of_sq_le_sq hrhs_nn (by simpa [sq] using hsq)
    have hstrict : (1 - γ) * ‖WithLp.toLp 1 s‖ + γ * ‖WithLp.toLp 1 f'‖ <
        γ * ‖WithLp.toLp 1 f‖ := by
      have hs_nn := norm_nonneg (WithLp.toLp 1 s)
      have h1 : (1 + ‖WithLp.toLp 1 s‖) < γ * (1 + ‖WithLp.toLp 1 s‖ + Δ) :=
        (div_lt_iff₀ (by positivity)).mp hγ₁γ
      have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
      dsimp [Δ] at h1; linarith
    linarith

/-- **Corollary 3.4** (`vdBergFriedlander09.tex:696–700`):
Recovery using $\ell_{1,2}$ is not characterized solely by the row support and the sign pattern of
the nonzero entries of $X_0$, but also depends on the relative magnitudes of the nonzero entries:
there exist a measurement matrix $A \in \mathbb{R}^{2 \times 3}$ and two matrices
$X_1, X_2 \in \mathbb{R}^{3 \times 2}$ with identical row support `Matrix.nonzeroRowFinset` and
identical entrywise sign pattern such that $\ell_{1,2}$ uniquely recovers $X_1$ from $AX_1$,
whereas $X_2$ is not even an $\ell_{1,2}$ minimizer for $AX_2$. -/
theorem exists_same_nonzeroRowFinset_and_signPattern_l12_sep :
    ∃ (A : Matrix (Fin 2) (Fin 3) ℝ) (X₁ X₂ : Matrix (Fin 3) (Fin 2) ℝ),
      X₁.nonzeroRowFinset = X₂.nonzeroRowFinset ∧
      (∀ j k, realSign (X₁ j k) = realSign (X₂ j k)) ∧
      UniqueL12Recovery A X₁ ∧
      ¬IsL12Minimizer A (A * X₂) X₂ := by
  let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun i j ↦
    if (j : ℕ) = 0 then (if (i : ℕ) = 0 then 1 else 0)
    else if (j : ℕ) = 1 then (if (i : ℕ) = 1 then 1 else 0)
    else 4 / 5
  let s : Fin 3 → ℝ := fun j ↦ if (j : ℕ) = 0 then 1 else if (j : ℕ) = 1 then -1 else 0
  let f : Fin 3 → ℝ := fun j ↦ if (j : ℕ) = 0 then 1 else if (j : ℕ) = 1 then 1 else 0
  let y : Fin 2 → ℝ := fun i ↦ if (i : ℕ) = 0 then 1 else -1
  have hsupp_s : vecSupport s = {0, 1} := by ext j; fin_cases j <;> simp [s]
  have hsupp_f : vecSupport f ⊆ vecSupport s := by
    intro j hj; rw [hsupp_s]; fin_cases j <;> simp [f] at hj ⊢
  have hf_not_min : ¬IsL1Minimizer A (A.mulVec f) f := by
    rw [isL1Minimizer_def]; push Not; intro _
    refine ⟨fun j ↦ if (j : ℕ) = 2 then 5 / 4 else 0, ?_, ?_⟩
    · ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, A, f]
    · simp [← l1Seminorm_apply, l1Seminorm_eq_sum_abs, Fin.sum_univ_three, f]; norm_num
  have hf_not_uniq : ¬UniqueL1Recovery A f := fun h ↦ hf_not_min h.isL1Minimizer
  have hOn : ∀ j ∈ vecSupport s, Aᵀ.mulVec y j = realSign (s j) := by
    intro j hj; rw [hsupp_s] at hj
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply]
    fin_cases j
    · simp [A, y, s, realSign_of_pos]
    · simp [A, y, s, realSign_of_neg]
    · simp at hj
  have hOff : ∀ j ∉ vecSupport s, |Aᵀ.mulVec y j| < 1 := by
    intro j hj; rw [hsupp_s] at hj
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply]
    fin_cases j
    · simp at hj
    · simp at hj
    · simp [A, y]
  have hLI : LinearIndependent ℝ (fun j : vecSupport s ↦ A.col j.1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    let l : Fin 2 := if (j.1 : ℕ) = 0 then 0 else 1
    have hA_delta : ∀ i : vecSupport s, A.col i.1 l = if i = j then 1 else 0 := by
      rintro ⟨i, hi⟩
      rcases j with ⟨j, hj⟩
      rw [hsupp_s] at hi hj
      fin_cases i <;> fin_cases j <;> simp at hi hj <;> simp [A, l]
    have hcj := congr_fun hc l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hA_delta, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at hcj
    exact hcj
  obtain ⟨⟨γ₀, hγ₀_pos, hγ₀_lt, hsmall⟩, hlarge_imp⟩ :=
    exists_pos_uniqueL12Recovery_and_not_uniqueL11Recovery hsupp_f hf_not_uniq hOn hOff hLI
  obtain ⟨γ₁, hγ₁_pos, hγ₁_lt, hlarge⟩ := hlarge_imp hf_not_min
  let g₁ : ℝ := γ₀ / 2
  let g₂ : ℝ := (γ₁ + 1) / 2
  have hg₁0 : 0 < g₁ := by dsimp [g₁]; linarith
  have hg₁_lt_γ₀ : g₁ < γ₀ := by dsimp [g₁]; linarith
  have hg₁1 : g₁ < 1 := hg₁_lt_γ₀.trans hγ₀_lt
  have hg₂_gt_γ₁ : γ₁ < g₂ := by dsimp [g₂]; linarith
  have hg₂1 : g₂ < 1 := by dsimp [g₂]; linarith
  have hg₂0 : 0 < g₂ := hγ₁_pos.trans hg₂_gt_γ₁
  refine ⟨A, twoColSignal s f g₁, twoColSignal s f g₂, ?_, ?_,
    (hsmall g₁ hg₁0 hg₁_lt_γ₀).1, hlarge g₂ hg₂_gt_γ₁ hg₂1⟩
  · rw [nonzeroRowFinset_twoColSignal_eq hg₁1 hsupp_f,
      nonzeroRowFinset_twoColSignal_eq hg₂1 hsupp_f]
  · exact realSign_twoColSignal_eq s f hg₁0 hg₁1 hg₂0 hg₂1

end Counterexamples

end Papers.arxiv_0904_2051
