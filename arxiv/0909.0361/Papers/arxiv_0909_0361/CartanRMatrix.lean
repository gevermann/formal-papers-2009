module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Gekhtman, Michael Shapiro,
   Alexander Stolin, Alek Vainshtein, "Poisson structures compatible with the cluster algebra
   structure in Grassmannians", arXiv:0909.0361 (arXiv:0909.0361v1),
   https://arxiv.org/abs/0909.0361, DOI: https://doi.org/10.1007/s11005-012-0547-8. Original paper
   copyright (c) 2009 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6 of
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_0909_0361.ClassicalRMatrix

import TauCeti.Algebra.Lie.GeneralLinear.Basic

/-!
# Trace-Skew Cartan Operators and Belavin-Drinfeld $R$-Matrices $R_S$

Formalization of trace-skew operators $S$ on the diagonal Cartan subalgebra of $\mathfrak{sl}_n(K)$,
their parametrization by zero-row-sum skew-symmetric $n \times n$ matrices and $(n - 1) \times
(n - 1)$ skew-symmetric submatrices, the classical $R$-matrices $R_S = R_0 + S\pi_0$ and
$c R_0 + S\pi_0$, and their extension to full $n \times n$ matrices from Section 3 of Gekhtman,
Shapiro, Stolin, and Vainshtein (`arXiv:0909.0361v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-0909.0361».IsZeroRowSumSkew`,
  `Papers.«arxiv-0909.0361».skewSymmMatrixSubmodule`,
  `Papers.«arxiv-0909.0361».traceSkewCartanEnd`.
- `Papers.«arxiv-0909.0361».CartanSkewMatrix`: bundled zero-row-sum skew-symmetric $n \times n$
  matrices, with `toEnd`, `toCartanEnd`, `submatrixEquiv`, `cartanEndEquiv`, and `map`.
- `Papers.«arxiv-0909.0361».bdTrivialRMatrix`, `Papers.«arxiv-0909.0361».scaledBdRMatrix`,
  `Papers.«arxiv-0909.0361».isScaledClassicalRMatrix_scaledBdRMatrix`,
  `Papers.«arxiv-0909.0361».isClassicalRMatrix_bdTrivialRMatrix`,
  `Papers.«arxiv-0909.0361».isClassicalRMatrix_stdRMatrix`.
- `Papers.«arxiv-0909.0361».glScaledBdEnd`: extension of $c R_0 + S \pi_0$ to full $n \times n$
  matrices, restricting to `scaledBdRMatrix`, vanishing on `1`, and trace-skew-symmetric.

## Source correspondence

- `poisongrass2.tex`:
  - Section 3, Eq. (3.7) (lines 535–551):
    `Papers.«arxiv-0909.0361».IsZeroRowSumSkew`, `Papers.«arxiv-0909.0361».CartanSkewMatrix`,
    `Papers.«arxiv-0909.0361».CartanSkewMatrix.submatrixEquiv`,
    `Papers.«arxiv-0909.0361».CartanSkewMatrix.cartanEndEquiv`,
    `Papers.«arxiv-0909.0361».bdTrivialRMatrix`, `Papers.«arxiv-0909.0361».scaledBdRMatrix`,
    `Papers.«arxiv-0909.0361».isScaledClassicalRMatrix_scaledBdRMatrix`,
    `Papers.«arxiv-0909.0361».isClassicalRMatrix_bdTrivialRMatrix`,
    `Papers.«arxiv-0909.0361».isClassicalRMatrix_stdRMatrix`,
    `Papers.«arxiv-0909.0361».glScaledBdEnd`.
-/

public section

namespace Papers.arxiv_0909_0361

open scoped Matrix
open LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Zero-Row-Sum Skew Matrices and Trace-Skew Cartan Operators -/

/-- An $n \times n$ matrix $s$ over `K` is skew-symmetric with zero row sums if $s^{\mathsf{T}} =
-s$ and $(1, \dots, 1)$ lies in its right kernel ($\sum_j s_{ij} = 0$ for all $i$). -/
def IsZeroRowSumSkew {K : Type*} [CommRing K] {n : ℕ} (s : Matrix (Fin n) (Fin n) K) : Prop :=
  sᵀ = -s ∧ ∀ i : Fin n, ∑ j : Fin n, s i j = 0

theorem isZeroRowSumSkew_def {K : Type*} [CommRing K] {n : ℕ} :
    IsZeroRowSumSkew (K := K) (n := n) =
      fun s ↦ sᵀ = -s ∧ ∀ i : Fin n, ∑ j : Fin n, s i j = 0 := by rfl

@[simp, grind =] theorem isZeroRowSumSkew_iff {K : Type*} [CommRing K] {n : ℕ}
    (s : Matrix (Fin n) (Fin n) K) :
    IsZeroRowSumSkew s ↔ sᵀ = -s ∧ ∀ i : Fin n, ∑ j : Fin n, s i j = 0 := by rfl

/-- Submodule of $r \times r$ skew-symmetric matrices ($V^{\mathsf{T}} = -V$) over `K`. -/
def skewSymmMatrixSubmodule (K : Type*) [CommRing K] (r : ℕ) :
    Submodule K (Matrix (Fin r) (Fin r) K) where
  carrier := { V | Vᵀ = -V }
  zero_mem' := by simp
  add_mem' {A B} hA hB := by change (A + B)ᵀ = -(A + B); rw [Matrix.transpose_add, hA, hB, neg_add]
  smul_mem' c {A} hA := by change (c • A)ᵀ = -(c • A); rw [Matrix.transpose_smul, hA, smul_neg]

@[simp, grind =] theorem mem_skewSymmMatrixSubmodule_iff {K : Type*} [CommRing K] {r : ℕ}
    {V : Matrix (Fin r) (Fin r) K} :
    V ∈ skewSymmMatrixSubmodule K r ↔ Vᵀ = -V := by rfl

/-- Submodule of `Module.End K (diagonalCartan (Fin n) K)` consisting of linear operators skew
with respect to `slTraceForm K n`. -/
def traceSkewCartanEnd (K : Type*) [CommRing K] (n : ℕ) :
    Submodule K (Module.End K (diagonalCartan (Fin n) K)) where
  carrier := { f | ∀ ξ η : diagonalCartan (Fin n) K,
    slTraceForm K n (f ξ).1 η.1 = -slTraceForm K n ξ.1 (f η).1 }
  zero_mem' _ _ := by simp
  add_mem' {f g} hf hg ξ η := by
    change slTraceForm K n ((f ξ).1 + (g ξ).1) η.1 = -slTraceForm K n ξ.1 ((f η).1 + (g η).1)
    rw [map_add, LinearMap.add_apply, map_add, hf ξ η, hg ξ η, neg_add]
  smul_mem' c {f} hf ξ η := by
    change slTraceForm K n (c • (f ξ).1) η.1 = -slTraceForm K n ξ.1 (c • (f η).1)
    rw [map_smul, LinearMap.smul_apply, map_smul, hf ξ η, smul_neg]

@[simp, grind =] theorem mem_traceSkewCartanEnd_iff {K : Type*} [CommRing K] {n : ℕ}
    {f : Module.End K (diagonalCartan (Fin n) K)} :
    f ∈ traceSkewCartanEnd K n ↔
      ∀ ξ η : diagonalCartan (Fin n) K,
        slTraceForm K n (f ξ).1 η.1 = -slTraceForm K n ξ.1 (f η).1 := by rfl

/-- Bundled $n \times n$ skew-symmetric matrix over `K` with zero row sums, parametrizing
trace-skew operators $S$ on the diagonal Cartan subalgebra of $\mathfrak{sl}_n(K)$. -/
@[ext] structure CartanSkewMatrix (K : Type*) [CommRing K] (n : ℕ) where
  /-- Underlying $n \times n$ matrix $s = (s_{ij})$. -/
  matrix : Matrix (Fin n) (Fin n) K
  /-- Skew-symmetry $s^{\mathsf{T}} = -s$. -/
  transpose_eq_neg : matrixᵀ = -matrix
  /-- Vanishing of every row sum $\sum_j s_{ij} = 0$. -/
  sum_row_eq_zero : ∀ i : Fin n, ∑ j : Fin n, matrix i j = 0

namespace CartanSkewMatrix

section CommRing

variable {K : Type*} [CommRing K] {n : ℕ}

/-- Entrywise skew-symmetry $s_{ji} = -s_{ij}$ of `S : CartanSkewMatrix K n`. -/
theorem apply_swap (S : CartanSkewMatrix K n) (i j : Fin n) :
    S.matrix j i = -S.matrix i j := by
  simpa only [Matrix.transpose_apply, Matrix.neg_apply] using
    congrFun (congrFun S.transpose_eq_neg i) j

/-- Every column sum $\sum_i s_{ij}$ of `S : CartanSkewMatrix K n` vanishes. -/
theorem sum_col_eq_zero (S : CartanSkewMatrix K n) (j : Fin n) :
    ∑ i : Fin n, S.matrix i j = 0 := by
  rw [show ∑ i : Fin n, S.matrix i j = ∑ i : Fin n, (-S.matrix j i) from
    Finset.sum_congr rfl fun i _ ↦ S.apply_swap j i, Finset.sum_neg_distrib,
    S.sum_row_eq_zero j, neg_zero]

/-- Diagonal entries of `S : CartanSkewMatrix K n` vanish over any additive-torsion-free ring. -/
@[simp]
theorem matrix_diag_eq_zero [IsAddTorsionFree K] (S : CartanSkewMatrix K n) (i : Fin n) :
    S.matrix i i = 0 := by
  have h2 : (2 : ℕ) • S.matrix i i = 0 := by
    rw [two_nsmul]; exact add_eq_zero_iff_eq_neg.mpr (S.apply_swap i i)
  exact (nsmul_eq_zero_iff_right (by norm_num : (2 : ℕ) ≠ 0)).mp h2

instance instZero : Zero (CartanSkewMatrix K n) := ⟨⟨0, by simp, fun _ ↦ by simp⟩⟩
instance instInhabited : Inhabited (CartanSkewMatrix K n) := ⟨0⟩

instance instAdd : Add (CartanSkewMatrix K n) :=
  ⟨fun S₁ S₂ ↦ ⟨S₁.matrix + S₂.matrix,
    by rw [Matrix.transpose_add, S₁.transpose_eq_neg, S₂.transpose_eq_neg, neg_add],
    fun i ↦ by simp [Finset.sum_add_distrib, S₁.sum_row_eq_zero i, S₂.sum_row_eq_zero i]⟩⟩

instance instNeg : Neg (CartanSkewMatrix K n) :=
  ⟨fun S ↦ ⟨-S.matrix, by rw [Matrix.transpose_neg, S.transpose_eq_neg, neg_neg],
    fun i ↦ by simp [S.sum_row_eq_zero i]⟩⟩

instance instSub : Sub (CartanSkewMatrix K n) :=
  ⟨fun S₁ S₂ ↦ ⟨S₁.matrix - S₂.matrix,
    by rw [Matrix.transpose_sub, S₁.transpose_eq_neg, S₂.transpose_eq_neg]; abel,
    fun i ↦ by simp [Finset.sum_sub_distrib, S₁.sum_row_eq_zero i, S₂.sum_row_eq_zero i]⟩⟩

instance instSMulNat : SMul ℕ (CartanSkewMatrix K n) :=
  ⟨fun m S ↦ ⟨m • S.matrix, Matrix.ext fun i j ↦ by
      change m • S.matrix j i = -(m • S.matrix i j); rw [S.apply_swap i j, smul_neg],
    fun i ↦ by simp only [Matrix.smul_apply, nsmul_eq_mul, ← Finset.mul_sum,
      S.sum_row_eq_zero i, mul_zero]⟩⟩

instance instSMulInt : SMul ℤ (CartanSkewMatrix K n) :=
  ⟨fun z S ↦ ⟨z • S.matrix, Matrix.ext fun i j ↦ by
      change z • S.matrix j i = -(z • S.matrix i j); rw [S.apply_swap i j, smul_neg],
    fun i ↦ by simp only [Matrix.smul_apply, zsmul_eq_mul, ← Finset.mul_sum,
      S.sum_row_eq_zero i, mul_zero]⟩⟩

instance instSMul : SMul K (CartanSkewMatrix K n) :=
  ⟨fun c S ↦ ⟨c • S.matrix, by rw [Matrix.transpose_smul, S.transpose_eq_neg, smul_neg],
    fun i ↦ by simp [← Finset.mul_sum, S.sum_row_eq_zero i]⟩⟩

/-- Matrix of the zero `CartanSkewMatrix`. -/
@[simp, grind =] theorem zero_matrix : (0 : CartanSkewMatrix K n).matrix = 0 := by rfl
/-- Matrix of the sum of two `CartanSkewMatrix` values. -/
@[simp, grind =] theorem add_matrix (S₁ S₂ : CartanSkewMatrix K n) :
    (S₁ + S₂).matrix = S₁.matrix + S₂.matrix := by rfl
/-- Matrix of the negation of a `CartanSkewMatrix`. -/
@[simp, grind =] theorem neg_matrix (S : CartanSkewMatrix K n) : (-S).matrix = -S.matrix := by rfl
/-- Matrix of the difference of two `CartanSkewMatrix` values. -/
@[simp, grind =] theorem sub_matrix (S₁ S₂ : CartanSkewMatrix K n) :
    (S₁ - S₂).matrix = S₁.matrix - S₂.matrix := by rfl
/-- Matrix of a `ℕ`-multiple of a `CartanSkewMatrix`. -/
@[simp] theorem nsmul_matrix (m : ℕ) (S : CartanSkewMatrix K n) :
    (m • S).matrix = m • S.matrix := by rfl
/-- Matrix of a `ℤ`-multiple of a `CartanSkewMatrix`. -/
@[simp] theorem zsmul_matrix (z : ℤ) (S : CartanSkewMatrix K n) :
    (z • S).matrix = z • S.matrix := by rfl
/-- Matrix of a `K`-scalar multiple of a `CartanSkewMatrix`. -/
@[simp, grind =] theorem smul_matrix (c : K) (S : CartanSkewMatrix K n) :
    (c • S).matrix = c • S.matrix := by rfl

instance instAddCommGroup : AddCommGroup (CartanSkewMatrix K n) :=
  Function.Injective.addCommGroup CartanSkewMatrix.matrix (fun _ _ h ↦ CartanSkewMatrix.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule : Module K (CartanSkewMatrix K n) :=
  Function.Injective.module K
    { toFun := CartanSkewMatrix.matrix, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ CartanSkewMatrix.ext h) (fun _ _ ↦ rfl)

/-- Base-change a `CartanSkewMatrix K n` along a ring homomorphism `φ : K →+* A`. -/
def map {A : Type*} [CommRing A] (φ : K →+* A) (S : CartanSkewMatrix K n) :
    CartanSkewMatrix A n where
  matrix := S.matrix.map φ
  transpose_eq_neg := by ext i j; simp [S.apply_swap i j]
  sum_row_eq_zero i := by simp only [Matrix.map_apply, ← map_sum, S.sum_row_eq_zero i, map_zero]

/-- Underlying matrix of `S.map φ`. -/
@[simp, grind =]
theorem map_matrix {A : Type*} [CommRing A] (φ : K →+* A) (S : CartanSkewMatrix K n) :
    (S.map φ).matrix = S.matrix.map φ := by rfl

/-- The linear endomorphism $S \pi_0 \in \mathrm{End}_K(\mathfrak{sl}_n(K))$ sending $\xi$ to
$\mathrm{diag}(\sum_j s_{1j} \xi_{jj}, \dots, \sum_j s_{nj} \xi_{jj})$. -/
def toEnd (S : CartanSkewMatrix K n) : Module.End K (sl (Fin n) K) where
  toFun ξ := ⟨Matrix.diagonal fun i ↦ ∑ j : Fin n, S.matrix i j * ξ.val j j, by
    rw [mem_sl_iff, Matrix.trace_diagonal, Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.sum_mul, S.sum_col_eq_zero j, zero_mul]⟩
  map_add' ξ η := Subtype.ext <| Matrix.ext fun i j ↦ by
    simp only [AddMemClass.coe_add, Matrix.add_apply, Matrix.diagonal_apply]
    split_ifs <;> simp [mul_add, Finset.sum_add_distrib]
  map_smul' c ξ := Subtype.ext <| Matrix.ext fun i j ↦ by
    simp only [SetLike.val_smul, RingHom.id_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply]
    split_ifs
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    · simp

/-- Underlying diagonal matrix of `CartanSkewMatrix.toEnd`. -/
theorem toEnd_def (S : CartanSkewMatrix K n) (ξ : sl (Fin n) K) :
    (S.toEnd ξ).val = Matrix.diagonal fun i ↦ ∑ j : Fin n, S.matrix i j * ξ.val j j := by
  rfl

/-- Matrix entries of `CartanSkewMatrix.toEnd`. -/
@[simp, grind =]
theorem toEnd_val_apply (S : CartanSkewMatrix K n) (ξ : sl (Fin n) K) (i j : Fin n) :
    (S.toEnd ξ).val i j = if i = j then ∑ k : Fin n, S.matrix i k * ξ.val k k else 0 := by
  rw [toEnd_def, Matrix.diagonal_apply]

/-- `S.toEnd` lands in the diagonal Cartan subalgebra `diagonalCartan (Fin n) K`. -/
theorem toEnd_mem_diagonalCartan (S : CartanSkewMatrix K n) (ξ : sl (Fin n) K) :
    S.toEnd ξ ∈ diagonalCartan (Fin n) K :=
  mem_diagonalCartan_iff.mpr (Matrix.isDiag_diagonal _)

/-- `S.toEnd` factors through the diagonal projection `diagPart` ($S \pi_0 \circ \pi_0 = S \pi_0$).
-/
@[simp]
theorem toEnd_comp_diagPart (S : CartanSkewMatrix K n) :
    S.toEnd ∘ₗ diagPart = S.toEnd := by
  ext ξ : 1; exact Subtype.ext (Matrix.ext fun i j ↦ by simp [toEnd_val_apply])

/-- `S.toEnd` vanishes on `strictUpperPart`. -/
@[simp]
theorem toEnd_strictUpperPart (S : CartanSkewMatrix K n) (ξ : sl (Fin n) K) :
    S.toEnd (strictUpperPart ξ) = 0 :=
  Subtype.ext <| Matrix.ext fun i j ↦ by simp [toEnd_val_apply]

/-- `S.toEnd` vanishes on `strictLowerPart`. -/
@[simp]
theorem toEnd_strictLowerPart (S : CartanSkewMatrix K n) (ξ : sl (Fin n) K) :
    S.toEnd (strictLowerPart ξ) = 0 :=
  Subtype.ext <| Matrix.ext fun i j ↦ by simp [toEnd_val_apply]

/-- `toEnd` of `0` is `0`. -/
@[simp]
theorem toEnd_zero : (0 : CartanSkewMatrix K n).toEnd = 0 := by
  ext ξ : 1; exact Subtype.ext <| Matrix.ext fun i j ↦ by simp [toEnd_val_apply]

/-- `S.toEnd` is skew-symmetric with respect to `slTraceForm K n`. -/
theorem slTraceForm_toEnd_skew (S : CartanSkewMatrix K n) (ξ η : sl (Fin n) K) :
    slTraceForm K n (S.toEnd ξ) η = -slTraceForm K n ξ (S.toEnd η) := by
  simp only [slTraceForm_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, toEnd_val_apply]
  have h1 : (∑ i : Fin n, ∑ k : Fin n,
      (if i = k then ∑ j : Fin n, S.matrix i j * ξ.val j j else 0) * η.val k i) =
      ∑ i : Fin n, ∑ j : Fin n, S.matrix i j * ξ.val j j * η.val i i :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki.symm]) (by simp)]
      simp [Finset.sum_mul]
  have h2 : (∑ j : Fin n, ∑ k : Fin n,
      ξ.val j k * (if k = j then ∑ i : Fin n, S.matrix k i * η.val i i else 0)) =
      ∑ j : Fin n, ∑ i : Fin n, ξ.val j j * (S.matrix j i * η.val i i) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj]) (by simp)]
      simp [Finset.mul_sum]
  rw [h1, h2, Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [S.apply_swap j i]; ring

/-- Restricted endomorphism of `diagonalCartan (Fin n) K` induced by `S : CartanSkewMatrix K n`. -/
def toCartanEnd (S : CartanSkewMatrix K n) : Module.End K (diagonalCartan (Fin n) K) where
  toFun ξ := ⟨S.toEnd ξ.1, S.toEnd_mem_diagonalCartan ξ.1⟩
  map_add' ξ η := Subtype.ext (map_add S.toEnd ξ.1 η.1)
  map_smul' c ξ := Subtype.ext (map_smul S.toEnd c ξ.1)

/-- Coercion of `S.toCartanEnd` back to `sl (Fin n) K`. -/
@[simp, grind =]
theorem coe_toCartanEnd_apply (S : CartanSkewMatrix K n) (ξ : diagonalCartan (Fin n) K) :
    (S.toCartanEnd ξ : sl (Fin n) K) = S.toEnd ξ.1 := by rfl

end CommRing

private def ofSubmatrix {K : Type*} [CommRing K] {r : ℕ} (V : skewSymmMatrixSubmodule K r) :
    CartanSkewMatrix K (r + 1) where
  matrix := Matrix.of fun i j ↦
    Fin.lastCases
      (Fin.lastCases (∑ a : Fin r, ∑ b : Fin r, V.1 a b) (fun b ↦ -∑ a : Fin r, V.1 a b) j)
      (fun a ↦ Fin.lastCases (-∑ b : Fin r, V.1 a b) (fun b ↦ V.1 a b) j) i
  transpose_eq_neg := by
    have hswap : ∀ a b : Fin r, V.1 b a = -V.1 a b := fun a b ↦ by
      simpa only [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun V.2 a) b
    ext i j; simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
    refine Fin.lastCases ?_ (fun a ↦ ?_) i <;> refine Fin.lastCases ?_ (fun b ↦ ?_) j
    · simp only [Fin.lastCases_last]
      calc
        ∑ a : Fin r, ∑ b : Fin r, V.1 a b = ∑ b : Fin r, ∑ a : Fin r, V.1 a b := Finset.sum_comm
        _ = ∑ a : Fin r, ∑ b : Fin r, (-V.1 a b) :=
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ hswap a b
        _ = -∑ a : Fin r, ∑ b : Fin r, V.1 a b := by simp only [Finset.sum_neg_distrib]
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc, neg_neg]
      rw [show (∑ x : Fin r, V.1 b x) = ∑ x : Fin r, (-V.1 x b) from
        Finset.sum_congr rfl fun x _ ↦ hswap x b, Finset.sum_neg_distrib, neg_neg]
    · simp only [Fin.lastCases_castSucc, Fin.lastCases_last, neg_neg]
      rw [show (∑ x : Fin r, V.1 x a) = ∑ x : Fin r, (-V.1 a x) from
        Finset.sum_congr rfl fun x _ ↦ hswap a x, Finset.sum_neg_distrib, neg_neg]
    · simp only [Fin.lastCases_castSucc, hswap a b]
  sum_row_eq_zero i := by
    rw [Fin.sum_univ_castSucc]
    refine Fin.lastCases ?_ (fun a ↦ by simp [Matrix.of_apply, add_neg_cancel]) i
    simp only [Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, Finset.sum_neg_distrib]
    rw [Finset.sum_comm, neg_add_cancel]

/-- Explicit $K$-linear equivalence between $n \times n$ zero-row-sum skew-symmetric matrices
($n = r + 1$) and $(n - 1) \times (n - 1)$ skew-symmetric matrices (`skewSymmMatrixSubmodule K r`),
extending $V = (s_{ij})_{i,j < r}$ via $s_{in} = -\sum_{j=1}^{n-1} s_{ij}$ and
$s_{nj} = -\sum_{i=1}^{n-1} s_{ij}$. -/
def submatrixEquiv (K : Type*) [CommRing K] (r : ℕ) :
    CartanSkewMatrix K (r + 1) ≃ₗ[K] skewSymmMatrixSubmodule K r where
  toFun S := ⟨Matrix.of fun a b ↦ S.matrix a.castSucc b.castSucc, by
    ext a b; simp [S.apply_swap a.castSucc b.castSucc]⟩
  map_add' _ _ := Subtype.ext <| Matrix.ext fun _ _ ↦ rfl
  map_smul' _ _ := Subtype.ext <| Matrix.ext fun _ _ ↦ rfl
  invFun := ofSubmatrix
  left_inv S := by
    ext i j; simp only [ofSubmatrix, Matrix.of_apply]
    refine Fin.lastCases ?_ (fun a ↦ ?_) i <;> refine Fin.lastCases ?_ (fun b ↦ ?_) j
    · simp only [Fin.lastCases_last]
      have hlast := S.sum_row_eq_zero (Fin.last r)
      rw [Fin.sum_univ_castSucc] at hlast
      have hcol : ∀ b : Fin r, S.matrix (Fin.last r) b.castSucc =
          -∑ a : Fin r, S.matrix a.castSucc b.castSucc := fun b ↦ by
        have hc := S.sum_col_eq_zero b.castSucc
        rw [Fin.sum_univ_castSucc] at hc; exact eq_neg_of_add_eq_zero_right hc
      rw [show ∑ b : Fin r, S.matrix (Fin.last r) b.castSucc =
          -∑ a : Fin r, ∑ b : Fin r, S.matrix a.castSucc b.castSucc by
        rw [Finset.sum_congr rfl fun b _ ↦ hcol b, Finset.sum_neg_distrib, Finset.sum_comm]]
        at hlast
      exact neg_add_eq_zero.mp hlast
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      have hc := S.sum_col_eq_zero b.castSucc
      rw [Fin.sum_univ_castSucc] at hc; exact (eq_neg_of_add_eq_zero_right hc).symm
    · simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
      have hr := S.sum_row_eq_zero a.castSucc
      rw [Fin.sum_univ_castSucc] at hr; exact (eq_neg_of_add_eq_zero_right hr).symm
    · simp only [Fin.lastCases_castSucc]
  right_inv V := Subtype.ext <| Matrix.ext fun a b ↦ by simp [ofSubmatrix]

/-- Entries of the leading $r \times r$ submatrix extracted by `submatrixEquiv`. -/
@[simp, grind =]
theorem coe_submatrixEquiv_apply {K : Type*} [CommRing K] (r : ℕ) (S : CartanSkewMatrix K (r + 1))
    (a b : Fin r) :
    (submatrixEquiv K r S).1 a b = S.matrix a.castSucc b.castSucc := by rfl

/-- Leading $(r \times r)$ entries of `(submatrixEquiv K r).symm V`. -/
@[simp, grind =]
theorem submatrixEquiv_symm_matrix_castSucc_castSucc {K : Type*} [CommRing K] (r : ℕ)
    (V : skewSymmMatrixSubmodule K r) (a b : Fin r) :
    ((submatrixEquiv K r).symm V).matrix a.castSucc b.castSucc = V.1 a b := by
  simp [submatrixEquiv, ofSubmatrix]

/-- Last-column entries $s_{in} = -\sum_b V_{ab}$ of `(submatrixEquiv K r).symm V`. -/
@[simp, grind =]
theorem submatrixEquiv_symm_matrix_castSucc_last {K : Type*} [CommRing K] (r : ℕ)
    (V : skewSymmMatrixSubmodule K r) (a : Fin r) :
    ((submatrixEquiv K r).symm V).matrix a.castSucc (Fin.last r) = -∑ b : Fin r, V.1 a b := by
  simp [submatrixEquiv, ofSubmatrix]

/-- Last-row entries $s_{nj} = -\sum_a V_{ab}$ of `(submatrixEquiv K r).symm V`. -/
@[simp, grind =]
theorem submatrixEquiv_symm_matrix_last_castSucc {K : Type*} [CommRing K] (r : ℕ)
    (V : skewSymmMatrixSubmodule K r) (b : Fin r) :
    ((submatrixEquiv K r).symm V).matrix (Fin.last r) b.castSucc = -∑ a : Fin r, V.1 a b := by
  simp [submatrixEquiv, ofSubmatrix]

section FieldCharZero

private noncomputable def ofCartanEnd {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (f : traceSkewCartanEnd K n) : CartanSkewMatrix K n := by
  by_cases hn : n = 0
  · subst hn; exact 0
  · have hu : IsUnit (Fintype.card (Fin n) : K) := by
      rw [Fintype.card_fin]; exact Ne.isUnit (Nat.cast_ne_zero.mpr hn)
    let e : Fin n → diagonalCartan (Fin n) K :=
      fun j ↦ ⟨tracelessDiagUnit hu j, tracelessDiagUnit_mem_diagonalCartan hu j⟩
    have hpair : ∀ (η : diagonalCartan (Fin n) K) (i : Fin n),
        slTraceForm K n η.1 (e i).1 = η.1.val i i := fun η i ↦ by
      simp only [slTraceForm_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, e]
      have hdiag : ∀ a : Fin n, ∑ b : Fin n, η.1.val a b * (tracelessDiagUnit hu i).val b a =
          η.1.val a a * ((if i = a then (1 : K) else 0) - hu.unit.inv) := fun a ↦ by
        rw [Finset.sum_eq_single a
          (fun b _ hba ↦ by rw [mem_diagonalCartan_iff_apply.mp η.2 a b hba.symm, zero_mul])
          (by simp), tracelessDiagUnit_apply_diag]
      have htr : ∑ a : Fin n, η.1.val a a = 0 := mem_sl_iff.mp η.1.2
      simp_rw [hdiag, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, htr, zero_mul, sub_zero,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine ⟨Matrix.of fun i j ↦ (f.1 (e j)).1.val i i, ?_, ?_⟩
    · ext i j; simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
      rw [← hpair (f.1 (e i)) j, ← hpair (f.1 (e j)) i, f.2 (e j) (e i), neg_neg,
        (isSymm_slTraceForm K n).eq]
    · intro i; simp only [Matrix.of_apply]
      have hsum_e : ∑ j : Fin n, e j = 0 := Subtype.ext <| by
        change (diagonalCartan (Fin n) K).incl (∑ j : Fin n, e j) = 0
        rw [map_sum]; exact sum_tracelessDiagUnit hu
      have hval : ∀ x : Fin n → diagonalCartan (Fin n) K,
          (∑ j : Fin n, x j).1.val i i = ∑ j : Fin n, (x j).1.val i i := fun x ↦ by
        change ((diagonalCartan (Fin n) K).incl (∑ j : Fin n, x j)).val i i = _
        rw [map_sum]; change ((sl (Fin n) K).incl (∑ j : Fin n, (x j).1)) i i = _
        rw [map_sum, Matrix.sum_apply]; rfl
      rw [← hval (fun j ↦ f.1 (e j)), ← map_sum f.1, hsum_e, map_zero]; rfl

/-- Over a field of characteristic zero, `CartanSkewMatrix K n` is $K$-linearly equivalent to the
submodule `traceSkewCartanEnd K n` of trace-skew linear endomorphisms of `diagonalCartan (Fin n) K`.
-/
noncomputable def cartanEndEquiv (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    CartanSkewMatrix K n ≃ₗ[K] traceSkewCartanEnd K n where
  toFun S := ⟨S.toCartanEnd, fun ξ η ↦ S.slTraceForm_toEnd_skew ξ.1 η.1⟩
  map_add' S₁ S₂ := Subtype.ext <| LinearMap.ext fun ξ ↦ Subtype.ext <| Subtype.ext <|
    Matrix.ext fun i j ↦ by
      simp only [LinearMap.add_apply, AddMemClass.coe_add, Matrix.add_apply,
        coe_toCartanEnd_apply, toEnd_val_apply, add_matrix]
      split_ifs <;> simp [add_mul, Finset.sum_add_distrib]
  map_smul' c S := Subtype.ext <| LinearMap.ext fun ξ ↦ Subtype.ext <| Subtype.ext <|
    Matrix.ext fun i j ↦ by
      simp only [SetLike.val_smul, RingHom.id_apply, LinearMap.smul_apply, Matrix.smul_apply,
        smul_eq_mul, coe_toCartanEnd_apply, toEnd_val_apply, smul_matrix]
      split_ifs <;> simp [mul_assoc, Finset.mul_sum]
  invFun := ofCartanEnd
  left_inv S := by
    by_cases hn : n = 0
    · subst hn; ext i; exact Fin.elim0 i
    · ext i j
      simp only [ofCartanEnd, hn, dite_false, Matrix.of_apply, coe_toCartanEnd_apply,
        toEnd_val_apply, ite_true, tracelessDiagUnit_apply_diag]
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, S.sum_row_eq_zero i,
        zero_mul, sub_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true]
  right_inv f := by
    by_cases hn : n = 0
    · subst hn; exact Subtype.ext <| LinearMap.ext fun _ ↦ Subtype.ext <| Subtype.ext <|
        Matrix.ext fun i _ ↦ Fin.elim0 i
    · have hu : IsUnit (Fintype.card (Fin n) : K) := by
        rw [Fintype.card_fin]; exact Ne.isUnit (Nat.cast_ne_zero.mpr hn)
      let e : Fin n → diagonalCartan (Fin n) K :=
        fun j ↦ ⟨tracelessDiagUnit hu j, tracelessDiagUnit_mem_diagonalCartan hu j⟩
      refine Subtype.ext <| LinearMap.ext fun ξ ↦ ?_
      have hdecomp : ξ = ∑ j : Fin n, ξ.1.val j j • e j := by
        refine Subtype.ext <| Subtype.ext <| Matrix.ext fun a b ↦ ?_
        have hrhs : (∑ j : Fin n, ξ.1.val j j • e j).1.val a b =
            ∑ j : Fin n, ξ.1.val j j * (e j).1.val a b := by
          change ((sl (Fin n) K).incl ((diagonalCartan (Fin n) K).incl _)) a b = _
          simp [map_sum, Matrix.sum_apply]
        rw [hrhs]
        by_cases hab : a = b
        · subst hab
          have htr : ∑ j : Fin n, ξ.1.val j j = 0 := mem_sl_iff.mp ξ.1.2
          simp only [e, tracelessDiagUnit_apply_diag, mul_sub, Finset.sum_sub_distrib,
            ← Finset.sum_mul, htr, zero_mul, sub_zero, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        · rw [mem_diagonalCartan_iff_apply.mp ξ.2 a b hab]; symm
          exact Finset.sum_eq_zero fun j _ ↦ by
            rw [show (e j).1.val a b = 0 from tracelessDiagUnit_apply_of_ne hu j hab, mul_zero]
      refine Subtype.ext <| Subtype.ext <| Matrix.ext fun a b ↦ ?_
      by_cases hab : a = b
      · subst hab
        simp only [ofCartanEnd, hn, dite_false, coe_toCartanEnd_apply, toEnd_val_apply, ite_true,
          Matrix.of_apply]
        conv_rhs => rw [hdecomp, map_sum]
        have hrhs : (∑ j : Fin n, f.1 (ξ.1.val j j • e j)).1.val a a =
            ∑ j : Fin n, ξ.1.val j j * (f.1 (e j)).1.val a a := by
          change ((sl (Fin n) K).incl ((diagonalCartan (Fin n) K).incl _)) a a = _
          simp [map_sum, Matrix.sum_apply]
        rw [hrhs]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      · rw [coe_toCartanEnd_apply, toEnd_val_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hab,
          mem_diagonalCartan_iff_apply.mp (f.1 ξ).2 a b hab]

/-- Evaluation of `cartanEndEquiv` on a diagonal Cartan element. -/
@[simp, grind =]
theorem coe_cartanEndEquiv_apply {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (S : CartanSkewMatrix K n) (ξ : diagonalCartan (Fin n) K) :
    ((cartanEndEquiv K n S).1 ξ : sl (Fin n) K) = S.toEnd ξ.1 := by rfl

/-- Entries of `(cartanEndEquiv K n).symm f` when `0 < n`. -/
@[simp]
theorem cartanEndEquiv_symm_matrix_of_pos {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 0 < n) (f : traceSkewCartanEnd K n) (i j : Fin n) :
    let hu : IsUnit (Fintype.card (Fin n) : K) := by
      rw [Fintype.card_fin]; exact Ne.isUnit (Nat.cast_ne_zero.mpr hn.ne')
    ((cartanEndEquiv K n).symm f).matrix i j =
      (f.1 ⟨tracelessDiagUnit hu j, tracelessDiagUnit_mem_diagonalCartan hu j⟩).1.val i i := by
  simp [cartanEndEquiv, ofCartanEnd, hn.ne']

end FieldCharZero

end CartanSkewMatrix

/-! ### 2. Belavin-Drinfeld Classical $R$-Matrices $R_S$ and $c R_0 + S \pi_0$ -/

/-- The Belavin-Drinfeld trivial-triple classical $R$-matrix $R_S = R_0 + S \pi_0$ on
`sl (Fin n) K`. -/
def bdTrivialRMatrix {K : Type*} [CommRing K] {n : ℕ} (S : CartanSkewMatrix K n) :
    Module.End K (sl (Fin n) K) :=
  stdRMatrix K n + S.toEnd

/-- Definitional formula `bdTrivialRMatrix S = stdRMatrix K n + S.toEnd`. -/
theorem bdTrivialRMatrix_def {K : Type*} [CommRing K] {n : ℕ} (S : CartanSkewMatrix K n) :
    bdTrivialRMatrix S = stdRMatrix K n + S.toEnd := by rfl

/-- Evaluation of `bdTrivialRMatrix S`. -/
@[simp, grind =]
theorem bdTrivialRMatrix_apply {K : Type*} [CommRing K] {n : ℕ} (S : CartanSkewMatrix K n)
    (ξ : sl (Fin n) K) :
    bdTrivialRMatrix S ξ = stdRMatrix K n ξ + S.toEnd ξ := by rfl

/-- At `S = 0`, `bdTrivialRMatrix 0` reduces to `stdRMatrix K n`. -/
@[simp]
theorem bdTrivialRMatrix_zero {K : Type*} [CommRing K] {n : ℕ} :
    bdTrivialRMatrix (0 : CartanSkewMatrix K n) = stdRMatrix K n := by simp [bdTrivialRMatrix_def]

/-- The scaled Belavin-Drinfeld $R$-matrix $c R_0 + S \pi_0$ on `sl (Fin n) K`. -/
def scaledBdRMatrix {K : Type*} [CommRing K] {n : ℕ} (c : K) (S : CartanSkewMatrix K n) :
    Module.End K (sl (Fin n) K) :=
  c • stdRMatrix K n + S.toEnd

/-- Definitional formula `scaledBdRMatrix c S = c • stdRMatrix K n + S.toEnd`. -/
theorem scaledBdRMatrix_def {K : Type*} [CommRing K] {n : ℕ} (c : K) (S : CartanSkewMatrix K n) :
    scaledBdRMatrix c S = c • stdRMatrix K n + S.toEnd := by rfl

/-- Evaluation of `scaledBdRMatrix c S`. -/
@[simp, grind =]
theorem scaledBdRMatrix_apply {K : Type*} [CommRing K] {n : ℕ} (c : K) (S : CartanSkewMatrix K n)
    (ξ : sl (Fin n) K) :
    scaledBdRMatrix c S ξ = c • stdRMatrix K n ξ + S.toEnd ξ := by rfl

/-- At `c = 1`, `scaledBdRMatrix 1 S` coincides with `bdTrivialRMatrix S`. -/
@[simp]
theorem scaledBdRMatrix_one {K : Type*} [CommRing K] {n : ℕ} (S : CartanSkewMatrix K n) :
    scaledBdRMatrix (1 : K) S = bdTrivialRMatrix S := by
  simp [scaledBdRMatrix_def, bdTrivialRMatrix_def]

/-- At `S = 0`, `scaledBdRMatrix c 0` reduces to `c • stdRMatrix K n`. -/
@[simp]
theorem scaledBdRMatrix_zero_right {K : Type*} [CommRing K] {n : ℕ} (c : K) :
    scaledBdRMatrix c (0 : CartanSkewMatrix K n) = c • stdRMatrix K n := by
  simp [scaledBdRMatrix_def]

private lemma isStrictUpper_lie {K : Type*} [CommRing K] {n : ℕ} {u v : sl (Fin n) K}
    (hu : ∀ i j : Fin n, ¬ i < j → u.val i j = 0)
    (hv : ∀ i j : Fin n, ¬ i < j → v.val i j = 0) :
    ∀ i j : Fin n, ¬ i < j → ⁅u, v⁆.val i j = 0 := by
  intro i j hij
  rw [sl_bracket, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  have hm : ∀ (A B : sl (Fin n) K), (∀ a b, ¬ a < b → A.val a b = 0) →
      (∀ a b, ¬ a < b → B.val a b = 0) → ∑ k : Fin n, A.val i k * B.val k j = 0 :=
    fun A B hA hB ↦ Finset.sum_eq_zero fun k _ ↦ by
      by_cases hik : i < k
      · rw [hB k j fun hkj ↦ hij (hik.trans hkj), mul_zero]
      · rw [hA i k hik, zero_mul]
  rw [hm u v hu hv, hm v u hv hu, sub_self]

private lemma isStrictLower_lie {K : Type*} [CommRing K] {n : ℕ} {u v : sl (Fin n) K}
    (hu : ∀ i j : Fin n, ¬ j < i → u.val i j = 0)
    (hv : ∀ i j : Fin n, ¬ j < i → v.val i j = 0) :
    ∀ i j : Fin n, ¬ j < i → ⁅u, v⁆.val i j = 0 := by
  intro i j hij
  rw [sl_bracket, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  have hm : ∀ (A B : sl (Fin n) K), (∀ a b, ¬ b < a → A.val a b = 0) →
      (∀ a b, ¬ b < a → B.val a b = 0) → ∑ k : Fin n, A.val i k * B.val k j = 0 :=
    fun A B hA hB ↦ Finset.sum_eq_zero fun k _ ↦ by
      by_cases hki : k < i
      · rw [hB k j fun hjk ↦ hij (hjk.trans hki), mul_zero]
      · rw [hA i k hki, zero_mul]
  rw [hm u v hu hv, hm v u hv hu, sub_self]

private lemma scaledBdRMatrix_apply_of_strictUpper {K : Type*} [CommRing K] {n : ℕ} (c : K)
    (S : CartanSkewMatrix K n) {u : sl (Fin n) K}
    (hu : ∀ i j : Fin n, ¬ i < j → u.val i j = 0) :
    scaledBdRMatrix c S u = c • u := by
  refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
  change c * (stdRMatrix K n u).val i j + (S.toEnd u).val i j = c * u.val i j
  rw [stdRMatrix_val_apply, CartanSkewMatrix.toEnd_val_apply,
    show ∑ k : Fin n, S.matrix i k * u.val k k = 0 from
      Finset.sum_eq_zero fun k _ ↦ by rw [hu k k (lt_irrefl k), mul_zero],
    ite_self, add_zero]
  by_cases hij : i < j
  · rw [intSign_of_pos (sub_pos.mpr (Nat.cast_lt.mpr (Fin.lt_def.mp hij))), one_mul]
  · rw [hu i j hij, mul_zero, mul_zero]

private lemma scaledBdRMatrix_apply_of_strictLower {K : Type*} [CommRing K] {n : ℕ} (c : K)
    (S : CartanSkewMatrix K n) {u : sl (Fin n) K}
    (hu : ∀ i j : Fin n, ¬ j < i → u.val i j = 0) :
    scaledBdRMatrix c S u = -(c • u) := by
  refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
  change c * (stdRMatrix K n u).val i j + (S.toEnd u).val i j = -(c * u.val i j)
  rw [stdRMatrix_val_apply, CartanSkewMatrix.toEnd_val_apply,
    show ∑ k : Fin n, S.matrix i k * u.val k k = 0 from
      Finset.sum_eq_zero fun k _ ↦ by rw [hu k k (lt_irrefl k), mul_zero],
    ite_self, add_zero]
  by_cases hji : j < i
  · rw [intSign_of_neg (sub_neg.mpr (Nat.cast_lt.mpr (Fin.lt_def.mp hji)))]; ring
  · rw [hu i j hji, mul_zero, mul_zero, neg_zero]

private lemma scaledBdRMatrix_apply_of_diag {K : Type*} [CommRing K] {n : ℕ} (c : K)
    (S : CartanSkewMatrix K n) {u : sl (Fin n) K} (hu : u ∈ diagonalCartan (Fin n) K) :
    scaledBdRMatrix c S u = S.toEnd u := by
  refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
  change c * (stdRMatrix K n u).val i j + (S.toEnd u).val i j = (S.toEnd u).val i j
  rw [stdRMatrix_val_apply]
  by_cases hij : i = j
  · subst hij; simp
  · rw [mem_diagonalCartan_iff_apply.mp hu i j hij, mul_zero, mul_zero, zero_add]

private lemma slTraceForm_stdRMatrix_skew {K : Type*} [CommRing K] {n : ℕ}
    (ξ η : sl (Fin n) K) :
    slTraceForm K n (stdRMatrix K n ξ) η = -slTraceForm K n ξ (stdRMatrix K n η) := by
  simp only [slTraceForm_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    stdRMatrix_val_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (j : ℤ) - (i : ℤ) = -((i : ℤ) - (j : ℤ)) by ring, intSign_neg]
  ring

/-- For any `c : K` and `S : CartanSkewMatrix K n`, `scaledBdRMatrix c S = c • R_0 + S.toEnd` is a
scaled classical $R$-matrix on `sl (Fin n) K` with parameter `c ^ 2` with respect to
`slTraceForm K n`. -/
theorem isScaledClassicalRMatrix_scaledBdRMatrix {K : Type*} [CommRing K] {n : ℕ}
    (c : K) (S : CartanSkewMatrix K n) :
    IsScaledClassicalRMatrix (slTraceForm K n) (c ^ 2) (scaledBdRMatrix c S) := by
  rw [isScaledClassicalRMatrix_iff]
  refine ⟨fun ξ η ↦ ?_, ?_⟩
  · simp only [scaledBdRMatrix_apply, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, slTraceForm_stdRMatrix_skew, S.slTraceForm_toEnd_skew, smul_neg,
      neg_add]
  · let P_pos : Submodule K (sl (Fin n) K) :=
      { carrier := { u | ∀ i j : Fin n, ¬ i < j → u.val i j = 0 }
        add_mem' := fun {u v} hu hv i j h ↦ by
          change u.val i j + v.val i j = 0; rw [hu i j h, hv i j h, add_zero]
        zero_mem' := fun _ _ _ ↦ rfl
        smul_mem' := fun r {u} hu i j h ↦ by change r * u.val i j = 0; rw [hu i j h, mul_zero] }
    let P_neg : Submodule K (sl (Fin n) K) :=
      { carrier := { u | ∀ i j : Fin n, ¬ j < i → u.val i j = 0 }
        add_mem' := fun {u v} hu hv i j h ↦ by
          change u.val i j + v.val i j = 0; rw [hu i j h, hv i j h, add_zero]
        zero_mem' := fun _ _ _ ↦ rfl
        smul_mem' := fun r {u} hu i j h ↦ by change r * u.val i j = 0; rw [hu i j h, mul_zero] }
    exact isMYBE_of_triangular
      (L_neg := P_neg) (L_zero := (diagonalCartan (Fin n) K).toSubmodule) (L_pos := P_pos)
      c (scaledBdRMatrix c S)
      (fun x ↦ ⟨strictLowerPart x, fun i j h ↦ by simp [h],
        diagPart x, diagPart_mem_diagonalCartan x,
        strictUpperPart x, fun i j h ↦ by simp [h],
        strictLowerPart_add_diagPart_add_strictUpperPart x⟩)
      (fun _ hu _ hv ↦ isStrictLower_lie hu hv) (fun _ hu _ hv ↦ isStrictUpper_lie hu hv)
      (fun _ hu _ hv ↦ lie_eq_zero_of_mem_diagonalCartan hu hv)
      (fun _ hu v hv i j hij ↦ by
        rw [lie_apply_of_mem_diagonalCartan hu v i j, hv i j hij, mul_zero])
      (fun _ hu v hv i j hij ↦ by
        rw [lie_apply_of_mem_diagonalCartan hu v i j, hv i j hij, mul_zero])
      (fun _ hu ↦ scaledBdRMatrix_apply_of_strictLower c S hu)
      (fun u hu ↦ scaledBdRMatrix_apply_of_diag c S hu ▸ S.toEnd_mem_diagonalCartan u)
      (fun _ hu ↦ scaledBdRMatrix_apply_of_strictUpper c S hu)

/-- For any `S : CartanSkewMatrix K n`, `bdTrivialRMatrix S = R_0 + S \pi_0` is a classical
$R$-matrix on `sl (Fin n) K` with respect to `slTraceForm K n`. -/
theorem isClassicalRMatrix_bdTrivialRMatrix {K : Type*} [CommRing K] {n : ℕ}
    (S : CartanSkewMatrix K n) :
    IsClassicalRMatrix (slTraceForm K n) (bdTrivialRMatrix S) := by
  rw [isClassicalRMatrix_iff_isScaledClassicalRMatrix_one]
  have h := isScaledClassicalRMatrix_scaledBdRMatrix (1 : K) S
  rwa [one_pow, scaledBdRMatrix_one] at h

/-- The standard $R$-matrix `stdRMatrix K n` ($R_0 = \pi_+ - \pi_-$) is a classical $R$-matrix on
`sl (Fin n) K` with respect to `slTraceForm K n`. -/
theorem isClassicalRMatrix_stdRMatrix (K : Type*) [CommRing K] (n : ℕ) :
    IsClassicalRMatrix (slTraceForm K n) (stdRMatrix K n) := by
  rw [← bdTrivialRMatrix_zero]; exact isClassicalRMatrix_bdTrivialRMatrix 0

/-! ### 3. Extension of $c R_0 + S \pi_0$ to Full $n \times n$ Matrices -/

section GlExtension

variable {A : Type*} [CommRing A] {n : ℕ}

/-- Extension of the operator $c R_0 + S \pi_0$ from $\mathfrak{sl}_n(A)$ to full $n \times n$
matrices `Matrix (Fin n) (Fin n) A`:
`(glScaledBdEnd c S M) i j = c * (intSign (j - i) * M i j) + if i = j then ∑ k, s_{ik} * M_{kk}
else 0`. -/
def glScaledBdEnd (c : A) (S : CartanSkewMatrix A n) :
    Module.End A (Matrix (Fin n) (Fin n) A) where
  toFun M := Matrix.of fun (i j : Fin n) ↦
    c * (intSign ((j : ℤ) - (i : ℤ)) * M i j) +
      if i = j then ∑ k : Fin n, S.matrix i k * M k k else 0
  map_add' M N := Matrix.ext fun i j ↦ by
    simp only [Matrix.of_apply, Matrix.add_apply]
    split_ifs
    · simp_rw [mul_add, Finset.sum_add_distrib]; ring
    · ring
  map_smul' r M := Matrix.ext fun i j ↦ by
    simp only [RingHom.id_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs
    · rw [mul_add, Finset.mul_sum]; congr 1
      · ring
      · exact Finset.sum_congr rfl fun k _ ↦ by ring
    · ring

/-- Matrix formula for `glScaledBdEnd c S M`. -/
theorem glScaledBdEnd_def (c : A) (S : CartanSkewMatrix A n) (M : Matrix (Fin n) (Fin n) A) :
    glScaledBdEnd c S M = Matrix.of fun (i j : Fin n) ↦
      c * (intSign ((j : ℤ) - (i : ℤ)) * M i j) +
        if i = j then ∑ k : Fin n, S.matrix i k * M k k else 0 := by rfl

/-- Entrywise formula for `glScaledBdEnd c S M`. -/
@[simp, grind =]
theorem glScaledBdEnd_apply (c : A) (S : CartanSkewMatrix A n) (M : Matrix (Fin n) (Fin n) A)
    (i j : Fin n) :
    glScaledBdEnd c S M i j =
      c * (intSign ((j : ℤ) - (i : ℤ)) * M i j) +
        if i = j then ∑ k : Fin n, S.matrix i k * M k k else 0 := by rfl

/-- `glScaledBdEnd c S` restricts to `scaledBdRMatrix c S` on `sl (Fin n) A`. -/
theorem glScaledBdEnd_coe_sl (c : A) (S : CartanSkewMatrix A n) (ξ : sl (Fin n) A) :
    glScaledBdEnd c S ξ.val = (scaledBdRMatrix c S ξ).val := by
  ext i j
  change glScaledBdEnd c S ξ.val i j = c * (stdRMatrix A n ξ).val i j + (S.toEnd ξ).val i j
  rw [glScaledBdEnd_apply, stdRMatrix_val_apply, CartanSkewMatrix.toEnd_val_apply]

/-- `glScaledBdEnd c S` annihilates the identity matrix `1` ($R(I_n) = 0$) because
`intSign 0 = 0` and every row sum of `S` vanishes. -/
@[simp]
theorem glScaledBdEnd_one (c : A) (S : CartanSkewMatrix A n) :
    glScaledBdEnd c S (1 : Matrix (Fin n) (Fin n) A) = 0 := by
  ext i j; rw [glScaledBdEnd_apply, Matrix.zero_apply]
  by_cases hij : i = j
  · subst hij
    simp only [sub_self, intSign_zero, mul_zero, zero_add, ite_true, Matrix.one_apply_eq,
      mul_one, S.sum_row_eq_zero i]
  · simp [Matrix.one_apply_ne hij, hij]

/-- `glScaledBdEnd c S` is skew-symmetric with respect to the full matrix trace pairing
$(M, N) \mapsto \mathrm{Tr}(M N)$. -/
theorem trace_glScaledBdEnd_mul (c : A) (S : CartanSkewMatrix A n)
    (M N : Matrix (Fin n) (Fin n) A) :
    Matrix.trace (glScaledBdEnd c S M * N) = -Matrix.trace (M * glScaledBdEnd c S N) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, glScaledBdEnd_apply]
  have hlhs : (∑ i : Fin n, ∑ j : Fin n,
      (c * (intSign ((j : ℤ) - (i : ℤ)) * M i j) +
        if i = j then ∑ k : Fin n, S.matrix i k * M k k else 0) * N j i) =
      (∑ i : Fin n, ∑ j : Fin n, c * (intSign ((j : ℤ) - (i : ℤ)) * M i j) * N j i) +
        ∑ i : Fin n, ∑ k : Fin n, S.matrix i k * M k k * N i i := by
    simp_rw [add_mul, Finset.sum_add_distrib]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm]) (by simp)]; simp [Finset.sum_mul]
  have hrhs : (∑ i : Fin n, ∑ j : Fin n,
      M i j * (c * (intSign ((i : ℤ) - (j : ℤ)) * N j i) +
        if j = i then ∑ k : Fin n, S.matrix j k * N k k else 0)) =
      (∑ i : Fin n, ∑ j : Fin n, M i j * (c * (intSign ((i : ℤ) - (j : ℤ)) * N j i))) +
        ∑ k : Fin n, ∑ i : Fin n, M k k * (S.matrix k i * N i i) := by
    simp_rw [mul_add, Finset.sum_add_distrib]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk]) (by simp)]; simp [Finset.mul_sum]
  rw [hlhs, hrhs, neg_add]; congr 1
  · rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (j : ℤ) - (i : ℤ) = -((i : ℤ) - (j : ℤ)) by ring, intSign_neg]; ring
  · rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [S.apply_swap k i]; ring

end GlExtension

end Papers.arxiv_0909_0361
