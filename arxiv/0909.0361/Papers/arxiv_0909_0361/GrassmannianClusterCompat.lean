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

public import PaperLib.RingTheory.Poisson.Polynomial.Biderivation
public import Papers.arxiv_0909_0361.ClassicalRMatrix
public import Papers.arxiv_0909_0361.GrassmannianGridQuiver

import PaperLib.RingTheory.Derivation.Ideal
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Localization.Away.Basic
import TauCeti.RingTheory.Derivation.Determinant

/-!
# Log-Canonicity and Cluster Compatibility of the Standard Grassmannian Bracket

This module formalizes the polynomial open-cell presentation of the standard Grassmannian Poisson
homogeneous bracket $\{\cdot, \cdot\}_0^{Gr}$ on $K[y_{ij}]$, proves weak separation of all initial
cluster column index sets $I_{ij}$, establishes log-canonicity of the initial cluster polynomials
$x(i, j) / x_{[k]}$ with explicit skew-symmetric exponent matrix $\Omega_0$, and proves the
exchange-matrix orthogonality relation $\widetilde{B} \Omega_0 = [-I \mid 0]$ on mutable rows,
proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-0909.0361».grassmannianStdPolyBracket`,
  `Papers.«arxiv-0909.0361».grassmannianStdPolyBracket_def`,
  `Papers.«arxiv-0909.0361».grassmannianStdPolyBracket_X_X`: standard Grassmannian polynomial
  biderivation on `OpenCellPoly K k n`.
- `Papers.«arxiv-0909.0361».intervalShift`, `Papers.«arxiv-0909.0361».twoStdClusterOmega`,
  `Papers.«arxiv-0909.0361».stdClusterOmega`,
  `Papers.«arxiv-0909.0361».transpose_twoStdClusterOmega`,
  `Papers.«arxiv-0909.0361».transpose_stdClusterOmega`: explicit integer and field-valued
  log-canonical matrices and their skew-symmetry.
- `Papers.«arxiv-0909.0361».IsWeaklySeparated`,
  `Papers.«arxiv-0909.0361».isWeaklySeparated_grassmannianClusterIndexSet`,
  `Papers.«arxiv-0909.0361».grassmannianStdPolyBracket_initClusterPoly`: weak separation of
  `grassmannianClusterIndexSet` and log-canonicity of `initClusterPoly`.
- `Papers.«arxiv-0909.0361».grassmannianExchangeMatrix_mul_twoStdClusterOmega`,
  `Papers.«arxiv-0909.0361».grassmannianExchangeMatrix_mul_stdClusterOmega`: exact orthogonality
  identities $\widetilde{B} (2 \Omega_0) = [-2 I \mid 0]$ and
  $\widetilde{B} \Omega_0 = [-I \mid 0]$.

## Source correspondence

- `poisongrass2.tex`:
  - Section 4.1, Eq. (4.1) (lines 630–633, with Section 3 sign convention):
    `Papers.«arxiv-0909.0361».grassmannianStdPolyBracket`,
    `Papers.«arxiv-0909.0361».grassmannianStdPolyBracket_X_X`.
  - Section 4.2, proof of Theorem 4.3 (lines 789–790, `[GSV3, Theorem 5.4]`):
    `Papers.«arxiv-0909.0361».intervalShift`, `Papers.«arxiv-0909.0361».twoStdClusterOmega`,
    `Papers.«arxiv-0909.0361».stdClusterOmega`, `Papers.«arxiv-0909.0361».IsWeaklySeparated`,
    `Papers.«arxiv-0909.0361».isWeaklySeparated_grassmannianClusterIndexSet`,
    `Papers.«arxiv-0909.0361».grassmannianStdPolyBracket_initClusterPoly`,
    `Papers.«arxiv-0909.0361».grassmannianExchangeMatrix_mul_twoStdClusterOmega`,
    `Papers.«arxiv-0909.0361».grassmannianExchangeMatrix_mul_stdClusterOmega`.
-/

public section

namespace Papers.arxiv_0909_0361

/-- Polynomial biderivation on `OpenCellPoly K k n` representing the standard Grassmannian Poisson
homogeneous bracket $\{y_{ij}, y_{\alpha\beta}\}_0^{Gr}$. -/
noncomputable def grassmannianStdPolyBracket (K : Type*) [Field K] (k n : ℕ) :
    OpenCellPoly K k n →ₗ[K] OpenCellPoly K k n →ₗ[K] OpenCellPoly K k n :=
  MvPolynomial.polyBiderivation fun p q ↦
    MvPolynomial.C
      (((intSign ((q.2 : ℤ) - (p.2 : ℤ)) - intSign ((q.1 : ℤ) - (p.1 : ℤ))) / 2 : K)) *
      MvPolynomial.X (p.1, q.2) * MvPolynomial.X (q.1, p.2)

/-- Definitional equation for `grassmannianStdPolyBracket`. -/
theorem grassmannianStdPolyBracket_def (K : Type*) [Field K] (k n : ℕ) :
    grassmannianStdPolyBracket K k n = MvPolynomial.polyBiderivation fun p q ↦
      MvPolynomial.C
        (((intSign ((q.2 : ℤ) - (p.2 : ℤ)) - intSign ((q.1 : ℤ) - (p.1 : ℤ))) / 2 : K)) *
        MvPolynomial.X (p.1, q.2) * MvPolynomial.X (q.1, p.2) := by rfl

/-- Evaluation of `grassmannianStdPolyBracket` on affine coordinate indeterminates. -/
@[simp, grind =]
theorem grassmannianStdPolyBracket_X_X (K : Type*) [Field K] {k n : ℕ}
    (p q : Fin k × Fin (n - k)) :
    grassmannianStdPolyBracket K k n (MvPolynomial.X p) (MvPolynomial.X q) =
      MvPolynomial.C
        (((intSign ((q.2 : ℤ) - (p.2 : ℤ)) - intSign ((q.1 : ℤ) - (p.1 : ℤ))) / 2 : K)) *
        MvPolynomial.X (p.1, q.2) * MvPolynomial.X (q.1, p.2) := by
  rw [grassmannianStdPolyBracket_def, MvPolynomial.polyBiderivation_X_X]

/-- Signed overlap-shift integer attached to two half-open intervals $[u_1, v_1)$ and
$[u_2, v_2)$. -/
def intervalShift (u₁ v₁ u₂ v₂ : ℕ) : ℤ :=
  if u₁ < u₂ ∧ v₁ < v₂ then ((min (min v₁ u₂ - u₁) (v₂ - max v₁ u₂) : ℕ) : ℤ)
  else if u₂ < u₁ ∧ v₂ < v₁ then -((min (min v₂ u₁ - u₂) (v₁ - max v₂ u₁) : ℕ) : ℤ) else 0

/-- Definitional equation for `intervalShift`. -/
theorem intervalShift_def (u₁ v₁ u₂ v₂ : ℕ) :
    intervalShift u₁ v₁ u₂ v₂ =
      if u₁ < u₂ ∧ v₁ < v₂ then ((min (min v₁ u₂ - u₁) (v₂ - max v₁ u₂) : ℕ) : ℤ)
      else if u₂ < u₁ ∧ v₂ < v₁ then -((min (min v₂ u₁ - u₂) (v₁ - max v₂ u₁) : ℕ) : ℤ)
      else 0 := by rfl

/-- Skew-symmetry of `intervalShift` under swapping the two intervals. -/
theorem intervalShift_swap (u₁ v₁ u₂ v₂ : ℕ) :
    intervalShift u₂ v₂ u₁ v₁ = -intervalShift u₁ v₁ u₂ v₂ := by
  rw [intervalShift_def, intervalShift_def]; split_ifs <;> omega

/-- Twice the log-canonical exponent matrix $2 \Omega_0$ of `grassmannianStdPolyBracket` on the
initial Grassmannian cluster variables. -/
def twoStdClusterOmega (k n : ℕ) : Matrix (Fin k × Fin (n - k)) (Fin k × Fin (n - k)) ℤ :=
  Matrix.of fun p q ↦
    let l₁ := solidMinorSize k n p.1 p.2; let l₂ := solidMinorSize k n q.1 q.2
    intervalShift p.2.1 (p.2.1 + l₁) q.2.1 (q.2.1 + l₂) -
      intervalShift (p.1.1 + 1 - l₁) (p.1.1 + 1) (q.1.1 + 1 - l₂) (q.1.1 + 1)

/-- Definitional equation for `twoStdClusterOmega`. -/
theorem twoStdClusterOmega_def (k n : ℕ) :
    twoStdClusterOmega k n = Matrix.of fun p q ↦
      let l₁ := solidMinorSize k n p.1 p.2; let l₂ := solidMinorSize k n q.1 q.2
      intervalShift p.2.1 (p.2.1 + l₁) q.2.1 (q.2.1 + l₂) -
        intervalShift (p.1.1 + 1 - l₁) (p.1.1 + 1) (q.1.1 + 1 - l₂) (q.1.1 + 1) := by rfl

/-- Entrywise evaluation of `twoStdClusterOmega`. -/
@[simp, grind =]
theorem twoStdClusterOmega_apply (k n : ℕ) (p q : Fin k × Fin (n - k)) :
    twoStdClusterOmega k n p q =
      let l₁ := solidMinorSize k n p.1 p.2; let l₂ := solidMinorSize k n q.1 q.2
      intervalShift p.2.1 (p.2.1 + l₁) q.2.1 (q.2.1 + l₂) -
        intervalShift (p.1.1 + 1 - l₁) (p.1.1 + 1) (q.1.1 + 1 - l₂) (q.1.1 + 1) := by rfl

/-- Skew-symmetry `(twoStdClusterOmega k n)ᵀ = -twoStdClusterOmega k n`. -/
@[simp]
theorem transpose_twoStdClusterOmega (k n : ℕ) :
    (twoStdClusterOmega k n).transpose = -twoStdClusterOmega k n := by
  ext p q; simp only [Matrix.transpose_apply, Matrix.neg_apply, twoStdClusterOmega_apply]
  rw [intervalShift_swap p.2.1, intervalShift_swap (p.1.1 + 1 - _)]; ring

/-- Field-valued log-canonical coefficient matrix $\Omega_0 = \frac{1}{2}(2 \Omega_0)$. -/
noncomputable def stdClusterOmega (K : Type*) [Field K] (k n : ℕ) :
    Matrix (Fin k × Fin (n - k)) (Fin k × Fin (n - k)) K :=
  (twoStdClusterOmega k n).map fun m ↦ (m : K) / 2

/-- Definitional equation for `stdClusterOmega`. -/
theorem stdClusterOmega_def (K : Type*) [Field K] (k n : ℕ) :
    stdClusterOmega K k n = (twoStdClusterOmega k n).map fun m ↦ (m : K) / 2 := by rfl

/-- Entrywise evaluation of `stdClusterOmega`. -/
@[simp, grind =]
theorem stdClusterOmega_apply (K : Type*) [Field K] (k n : ℕ) (p q : Fin k × Fin (n - k)) :
    stdClusterOmega K k n p q = (twoStdClusterOmega k n p q : K) / 2 := by rfl

/-- Skew-symmetry `(stdClusterOmega K k n)ᵀ = -stdClusterOmega K k n`. -/
@[simp]
theorem transpose_stdClusterOmega (K : Type*) [Field K] (k n : ℕ) :
    (stdClusterOmega K k n).transpose = -stdClusterOmega K k n := by
  ext p q; have h := congrFun (congrFun (transpose_twoStdClusterOmega k n) p) q
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at h ⊢
  rw [stdClusterOmega_apply, stdClusterOmega_apply, h, Int.cast_neg, neg_div]

/-- Weak separation of finite subsets $I, J$ of a linearly ordered type. -/
def IsWeaklySeparated {α : Type*} [LinearOrder α] (I J : Finset α) : Prop :=
  (∀ p₁ ∈ I \ J, ∀ p₂ ∈ I \ J, ∀ q ∈ J \ I, ¬ (p₁ < q ∧ q < p₂)) ∨
    (∀ q₁ ∈ J \ I, ∀ q₂ ∈ J \ I, ∀ p ∈ I \ J, ¬ (q₁ < p ∧ p < q₂))

/-- Unapplied definitional equation for `IsWeaklySeparated`. -/
theorem isWeaklySeparated_def {α : Type*} [LinearOrder α] :
    IsWeaklySeparated (α := α) = fun I J ↦
      (∀ p₁ ∈ I \ J, ∀ p₂ ∈ I \ J, ∀ q ∈ J \ I, ¬ (p₁ < q ∧ q < p₂)) ∨
        (∀ q₁ ∈ J \ I, ∀ q₂ ∈ J \ I, ∀ p ∈ I \ J, ¬ (q₁ < p ∧ p < q₂)) := by rfl

/-- Characterization of `IsWeaklySeparated`. -/
@[simp, grind =]
theorem isWeaklySeparated_iff {α : Type*} [LinearOrder α] {I J : Finset α} :
    IsWeaklySeparated I J ↔
      (∀ p₁ ∈ I \ J, ∀ p₂ ∈ I \ J, ∀ q ∈ J \ I, ¬ (p₁ < q ∧ q < p₂)) ∨
        (∀ q₁ ∈ J \ I, ∀ q₂ ∈ J \ I, ∀ p ∈ I \ J, ¬ (q₁ < p ∧ p < q₂)) := by rfl

/-- Every pair of initial Grassmannian cluster column index sets $I_{i_1 j_1}$ and $I_{i_2 j_2}$ is
weakly separated. -/
theorem isWeaklySeparated_grassmannianClusterIndexSet {k n : ℕ} (hkn : k < n)
    (i₁ i₂ : Fin k) (j₁ j₂ : Fin (n - k)) :
    IsWeaklySeparated (grassmannianClusterIndexSet k n i₁ j₁)
      (grassmannianClusterIndexSet k n i₂ j₂) := by
  rw [isWeaklySeparated_iff]; by_contra hnot; push Not at hnot
  obtain ⟨⟨p₁, hp₁, p₂, hp₂, q, hq, hp₁q, hqp₂⟩, ⟨q₁, hq₁, q₂, hq₂, p, hp, hq₁p, hpq₂⟩⟩ := hnot
  simp only [Finset.mem_sdiff, mem_grassmannianClusterIndexSet_iff_solid hkn,
    solidMinorSize_def] at hp₁ hp₂ hq hq₁ hq₂ hp
  change p₁.1 < q.1 at hp₁q; change q.1 < p₂.1 at hqp₂
  change q₁.1 < p.1 at hq₁p; change p.1 < q₂.1 at hpq₂
  have := i₁.2; have := i₂.2; have := j₁.2; have := j₂.2
  have := p₁.2; have := p₂.2; have := q.2; have := q₁.2; have := q₂.2; have := p.2; omega

/-! ### Sylvester determinant exchange identity and Plücker minor brackets -/

private abbrev RectPoly (K : Type*) [CommSemiring K] (k n : ℕ) : Type _ :=
  MvPolynomial (Fin k × Fin n) K
private noncomputable def rectGenericMatrix (K : Type*) [CommSemiring K] (k n : ℕ) :
    Matrix (Fin k) (Fin n) (RectPoly K k n) := Matrix.of fun r c ↦ MvPolynomial.X (r, c)
private noncomputable def twoRectColGen (K : Type*) [CommRing K] (k n : ℕ)
    (p q : Fin k × Fin n) : RectPoly K k n :=
  MvPolynomial.C (intSign ((q.2 : ℤ) - (p.2 : ℤ)) : K) *
    MvPolynomial.X (p.1, q.2) * MvPolynomial.X (q.1, p.2)
private noncomputable def twoRectColBideriv (K : Type*) [CommRing K] (k n : ℕ) :
    RectPoly K k n →ₗ[K] RectPoly K k n →ₗ[K] RectPoly K k n :=
  MvPolynomial.polyBiderivation (twoRectColGen K k n)

private lemma twoRectColBideriv_skew {K : Type*} [CommRing K] {k n : ℕ}
    (f g : RectPoly K k n) : twoRectColBideriv K k n f g = -twoRectColBideriv K k n g f := by
  have hgen : ∀ p q : Fin k × Fin n, twoRectColGen K k n p q = -twoRectColGen K k n q p := by
    intro p q; dsimp [twoRectColGen]
    rw [show ((p.2 : ℤ) - (q.2 : ℤ)) = -((q.2 : ℤ) - (p.2 : ℤ)) by ring, intSign_neg,
      MvPolynomial.C_neg]; ring
  rw [twoRectColBideriv, MvPolynomial.polyBiderivation_eq_sum,
    MvPolynomial.polyBiderivation_eq_sum, Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [hgen p q]; ring

private noncomputable def colSwapMinor {K : Type*} [CommRing K] {k n : ℕ}
    (I : Fin k ↪o Fin n) (p q : Fin n) : RectPoly K k n :=
  ∑ r : Fin k, MvPolynomial.pderiv (r, p) ((rectGenericMatrix K k n).pluckerMinor I) *
    MvPolynomial.X (r, q)

private lemma pderiv_rectPluckerMinor {K : Type*} [CommRing K] {k n : ℕ}
    (I : Fin k ↪o Fin n) (r : Fin k) (p : Fin n) :
    MvPolynomial.pderiv (r, p) ((rectGenericMatrix K k n).pluckerMinor I) =
      ∑ u : Fin k,
        if I u = p then ((rectGenericMatrix K k n).pluckerSubmatrix I).adjugate u r else 0 := by
  let M := (rectGenericMatrix K k n).pluckerSubmatrix I
  change MvPolynomial.pderiv (r, p) M.det = _; rw [Derivation.leibniz_det, Matrix.trace]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single r]
  · simp only [M, Matrix.map_apply, Matrix.pluckerSubmatrix_apply, rectGenericMatrix,
      Matrix.of_apply, MvPolynomial.pderiv_X, Pi.single_apply, Prod.mk.injEq, true_and]
    by_cases hIu : I u = p <;> simp [hIu]
  · intro s _ hsr; simp [M, Matrix.pluckerSubmatrix_apply, rectGenericMatrix, MvPolynomial.pderiv_X,
      hsr]
  · simp

private lemma colSwapMinor_of_notMem {K : Type*} [CommRing K] {k n : ℕ}
    {I : Fin k ↪o Fin n} {p : Fin n} (hp : p ∉ Finset.univ.map I.toEmbedding) (q : Fin n) :
    colSwapMinor (K := K) I p q = 0 := by
  refine Finset.sum_eq_zero fun r _ ↦ ?_; rw [pderiv_rectPluckerMinor]
  have hz : (∑ u : Fin k, if I u = p then
      ((rectGenericMatrix K k n).pluckerSubmatrix I).adjugate u r else 0) = 0 :=
    Finset.sum_eq_zero fun u _ ↦ ite_eq_right_iff.mpr fun hIu ↦
      absurd (Finset.mem_map.mpr ⟨u, Finset.mem_univ u, hIu⟩) hp
  rw [hz, zero_mul]

private lemma colSwapMinor_apply_emb {K : Type*} [CommRing K] {k n : ℕ}
    (I : Fin k ↪o Fin n) (u : Fin k) (q : Fin n) :
    colSwapMinor (K := K) I (I u) q =
      ∑ r : Fin k,
        ((rectGenericMatrix K k n).pluckerSubmatrix I).adjugate u r * MvPolynomial.X (r, q) := by
  refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [pderiv_rectPluckerMinor, Finset.sum_eq_single u]
  · simp
  · intro v _ hvu; exact ite_eq_right_iff.mpr fun h ↦ absurd (I.injective h) hvu
  · simp

private lemma colSwapMinor_apply_emb_emb {K : Type*} [CommRing K] {k n : ℕ}
    (I : Fin k ↪o Fin n) (u v : Fin k) :
    colSwapMinor (K := K) I (I u) (I v) =
      if u = v then (rectGenericMatrix K k n).pluckerMinor I else 0 := by
  rw [colSwapMinor_apply_emb]
  have h := congrFun (congrFun (Matrix.adjugate_mul ((rectGenericMatrix K k n).pluckerSubmatrix I))
    u) v
  simp only [Matrix.mul_apply, Matrix.pluckerSubmatrix_apply, rectGenericMatrix, Matrix.of_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Matrix.pluckerMinor_def] at h ⊢; exact h

private lemma sylvester_colSwapMinor_right {K : Type*} [CommRing K] {k n : ℕ}
    (I J : Fin k ↪o Fin n) {p : Fin n}
    (hp : p ∈ Finset.univ.map I.toEmbedding \ Finset.univ.map J.toEmbedding) :
    ∑ q ∈ Finset.univ.map J.toEmbedding \ Finset.univ.map I.toEmbedding,
        colSwapMinor (K := K) I p q * colSwapMinor (K := K) J q p =
      (rectGenericMatrix K k n).pluckerMinor I * (rectGenericMatrix K k n).pluckerMinor J := by
  obtain ⟨hpI, hpJ⟩ := Finset.mem_sdiff.mp hp; obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp hpI
  change ∑ q ∈ Finset.univ.map J.toEmbedding \ Finset.univ.map I.toEmbedding,
      colSwapMinor (K := K) I (I u) q * colSwapMinor (K := K) J q (I u) = _
  have hmap : (∑ q ∈ Finset.univ.map J.toEmbedding,
      colSwapMinor (K := K) I (I u) q * colSwapMinor (K := K) J q (I u)) =
      ∑ v : Fin k, colSwapMinor (K := K) I (I u) (J v) * colSwapMinor (K := K) J (J v) (I u) := by
    rw [Finset.sum_map]; rfl
  have hsub : (∑ q ∈ Finset.univ.map J.toEmbedding \ Finset.univ.map I.toEmbedding,
        colSwapMinor (K := K) I (I u) q * colSwapMinor (K := K) J q (I u)) =
      ∑ v : Fin k, colSwapMinor (K := K) I (I u) (J v) * colSwapMinor (K := K) J (J v) (I u) := by
    rw [← hmap]; refine Finset.sum_subset Finset.sdiff_subset fun q hqJ hqnot ↦ ?_
    have hqI : q ∈ Finset.univ.map I.toEmbedding := by
      by_contra hni; exact hqnot (Finset.mem_sdiff.mpr ⟨hqJ, hni⟩)
    obtain ⟨w, -, rfl⟩ := Finset.mem_map.mp hqI
    change colSwapMinor (K := K) I (I u) (I w) * colSwapMinor (K := K) J (I w) (I u) = 0
    rw [colSwapMinor_apply_emb_emb,
      ite_eq_right_iff.mpr (fun h : u = w ↦ absurd (h ▸ hqJ) hpJ), zero_mul]
  let MI := (rectGenericMatrix K k n).pluckerSubmatrix I
  let MJ := (rectGenericMatrix K k n).pluckerSubmatrix J
  have hre : (∑ v : Fin k,
        colSwapMinor (K := K) I (I u) (J v) * colSwapMinor (K := K) J (J v) (I u)) =
      ∑ r : Fin k, ∑ s : Fin k, MI.adjugate u r * (MJ * MJ.adjugate) r s * MI s u := by
    simp_rw [colSwapMinor_apply_emb, Finset.sum_mul, Finset.mul_sum, Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm.trans (Finset.sum_congr rfl fun s _ ↦ ?_)
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ ↦ by
      simp only [MI, MJ, Matrix.pluckerSubmatrix_apply, rectGenericMatrix, Matrix.of_apply]; ring
  rw [hsub, hre]
  calc ∑ r : Fin k, ∑ s : Fin k, MI.adjugate u r * (MJ * MJ.adjugate) r s * MI s u =
        (∑ r : Fin k, MI.adjugate u r * MI r u) * MJ.det := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_eq_single r]
          · simp [Matrix.mul_adjugate]; ring
          · intro s _ hsr; simp [Matrix.mul_adjugate, Ne.symm hsr]
          · simp
    _ = (rectGenericMatrix K k n).pluckerMinor I * (rectGenericMatrix K k n).pluckerMinor J := by
      have hadj := congrFun (congrFun (Matrix.adjugate_mul MI) u) u
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul,
        mul_one] at hadj; rw [hadj]; rfl

private lemma sylvester_colSwapMinor_left {K : Type*} [CommRing K] {k n : ℕ}
    (I J : Fin k ↪o Fin n) {q : Fin n}
    (hq : q ∈ Finset.univ.map J.toEmbedding \ Finset.univ.map I.toEmbedding) :
    ∑ p ∈ Finset.univ.map I.toEmbedding \ Finset.univ.map J.toEmbedding,
        colSwapMinor (K := K) I p q * colSwapMinor (K := K) J q p =
      (rectGenericMatrix K k n).pluckerMinor I * (rectGenericMatrix K k n).pluckerMinor J := by
  have h := sylvester_colSwapMinor_right (K := K) J I hq; simp only [mul_comm] at h ⊢; exact h

private lemma twoRectColBideriv_pluckerMinor_eq_sum {K : Type*} [CommRing K] {k n : ℕ}
    (I J : Fin k ↪o Fin n) :
    twoRectColBideriv K k n ((rectGenericMatrix K k n).pluckerMinor I)
        ((rectGenericMatrix K k n).pluckerMinor J) =
      ∑ p ∈ Finset.univ.map I.toEmbedding \ Finset.univ.map J.toEmbedding,
        ∑ q ∈ Finset.univ.map J.toEmbedding \ Finset.univ.map I.toEmbedding,
          MvPolynomial.C (intSign ((q : ℤ) - (p : ℤ)) : K) *
            colSwapMinor I p q * colSwapMinor J q p := by
  have hfull : twoRectColBideriv K k n ((rectGenericMatrix K k n).pluckerMinor I)
      ((rectGenericMatrix K k n).pluckerMinor J) = ∑ p : Fin n, ∑ q : Fin n,
        MvPolynomial.C (intSign ((q : ℤ) - (p : ℤ)) : K) *
          colSwapMinor I p q * colSwapMinor J q p := by
    rw [twoRectColBideriv, MvPolynomial.polyBiderivation_eq_sum]
    simp_rw [Fintype.sum_prod_type, twoRectColGen, colSwapMinor, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    calc (∑ r : Fin k, ∑ s : Fin k, ∑ q : Fin n, _) =
          ∑ r : Fin k, ∑ q : Fin n, ∑ s : Fin k, _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ q : Fin n, ∑ r : Fin k, ∑ s : Fin k, _ := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun q _ ↦ Finset.sum_comm.trans
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [hfull, ← Finset.sum_subset (Finset.subset_univ _)]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_; rw [← Finset.sum_subset (Finset.subset_univ _)]
    intro q _ hq; by_cases hqJ : q ∈ Finset.univ.map J.toEmbedding
    · have hqI : q ∈ Finset.univ.map I.toEmbedding := by
        by_contra hni; exact hq (Finset.mem_sdiff.mpr ⟨hqJ, hni⟩)
      obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_sdiff.mp hp).1
      obtain ⟨v, -, rfl⟩ := Finset.mem_map.mp hqI
      change MvPolynomial.C _ * colSwapMinor I (I u) (I v) * colSwapMinor J (I v) (I u) = 0
      rw [colSwapMinor_apply_emb_emb,
        ite_eq_right_iff.mpr (fun h : u = v ↦ absurd (h ▸ hqJ) (Finset.mem_sdiff.mp hp).2),
        mul_zero, zero_mul]
    · rw [colSwapMinor_of_notMem hqJ, mul_zero]
  · intro p _ hp; refine Finset.sum_eq_zero fun q _ ↦ ?_
    by_cases hpI : p ∈ Finset.univ.map I.toEmbedding
    · have hpJ : p ∈ Finset.univ.map J.toEmbedding := by
        by_contra hni; exact hp (Finset.mem_sdiff.mpr ⟨hpI, hni⟩)
      by_cases hqJ : q ∈ Finset.univ.map J.toEmbedding
      · by_cases hqp : q = p; · subst hqp; simp
        obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp hqJ; obtain ⟨v, -, rfl⟩ := Finset.mem_map.mp hpJ
        change MvPolynomial.C _ * colSwapMinor I (J v) (J u) * colSwapMinor J (J u) (J v) = 0
        rw [colSwapMinor_apply_emb_emb,
          ite_eq_right_iff.mpr (fun h : u = v ↦ absurd (congrArg J h) hqp), mul_zero]
      · rw [colSwapMinor_of_notMem hqJ, mul_zero]
    · rw [colSwapMinor_of_notMem hpI, mul_zero, zero_mul]

private lemma twoRectColBideriv_pluckerMinor_of_wsA {K : Type*} [CommRing K] {k n : ℕ}
    {I J : Fin k ↪o Fin n}
    (hA : ∀ p₁ ∈ Finset.univ.map I.toEmbedding \ Finset.univ.map J.toEmbedding,
      ∀ p₂ ∈ Finset.univ.map I.toEmbedding \ Finset.univ.map J.toEmbedding,
      ∀ q ∈ Finset.univ.map J.toEmbedding \ Finset.univ.map I.toEmbedding, ¬ (p₁ < q ∧ q < p₂))
    {c : ℤ} (hc0 : Finset.univ.map I.toEmbedding \ Finset.univ.map J.toEmbedding = ∅ → c = 0)
    (hc : ∑ p ∈ Finset.univ.map I.toEmbedding \ Finset.univ.map J.toEmbedding,
            ∑ q ∈ Finset.univ.map J.toEmbedding \ Finset.univ.map I.toEmbedding,
              (intSign ((q : ℤ) - (p : ℤ)) : ℤ) =
          ((Finset.univ.map I.toEmbedding \ Finset.univ.map J.toEmbedding).card : ℤ) * c) :
    twoRectColBideriv K k n ((rectGenericMatrix K k n).pluckerMinor I)
        ((rectGenericMatrix K k n).pluckerMinor J) =
      MvPolynomial.C (c : K) * (rectGenericMatrix K k n).pluckerMinor I *
        (rectGenericMatrix K k n).pluckerMinor J := by
  let sI := Finset.univ.map I.toEmbedding; let sJ := Finset.univ.map J.toEmbedding
  rw [twoRectColBideriv_pluckerMinor_eq_sum]
  by_cases hne : (sI \ sJ).Nonempty
  · have hd_pos : (0 : ℤ) < ((sI \ sJ).card : ℤ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    have hcast_sign : ∀ m : ℤ, (intSign m : K) = ((intSign m : ℤ) : K) := fun m ↦ by
      rw [intSign_def, intSign_def]; split_ifs <;> simp
    obtain ⟨p₀, hp₀⟩ := hne
    have hsign : ∀ p ∈ sI \ sJ, ∀ q ∈ sJ \ sI,
        (intSign ((q : ℤ) - (p : ℤ)) : ℤ) = intSign ((q : ℤ) - (p₀ : ℤ)) := fun p hp q hq ↦ by
      have hqp : q ≠ p := fun h ↦ (Finset.mem_sdiff.mp hp).2 (h ▸ (Finset.mem_sdiff.mp hq).1)
      have hqp₀ : q ≠ p₀ := fun h ↦ (Finset.mem_sdiff.mp hp₀).2 (h ▸ (Finset.mem_sdiff.mp hq).1)
      rcases lt_or_gt_of_ne hqp₀ with hlt | hgt
      · have hlt' := lt_of_le_of_ne (le_of_not_gt fun hpq ↦ hA p hp p₀ hp₀ q hq ⟨hpq, hlt⟩) hqp
        change q.1 < p.1 at hlt'; change q.1 < p₀.1 at hlt
        rw [intSign_of_neg (by omega), intSign_of_neg (by omega)]
      · have hgt' := lt_of_le_of_ne (le_of_not_gt fun hqp' ↦ hA p₀ hp₀ p hp q hq ⟨hgt, hqp'⟩)
          hqp.symm
        change p.1 < q.1 at hgt'; change p₀.1 < q.1 at hgt
        rw [intSign_of_pos (by omega), intSign_of_pos (by omega)]
    have hc_eq : ∑ q ∈ sJ \ sI, (intSign ((q : ℤ) - (p₀ : ℤ)) : ℤ) = c := by
      have hsum_int : (∑ p ∈ sI \ sJ, ∑ q ∈ sJ \ sI, (intSign ((q : ℤ) - (p : ℤ)) : ℤ)) =
          ((sI \ sJ).card : ℤ) * ∑ q ∈ sJ \ sI, (intSign ((q : ℤ) - (p₀ : ℤ)) : ℤ) := by
        rw [Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun q hq ↦ hsign p hp q hq,
          Finset.sum_const, nsmul_eq_mul]
      exact mul_left_cancel₀ (ne_of_gt hd_pos) (hsum_int.symm.trans hc)
    rw [Finset.sum_comm]
    calc (∑ q ∈ sJ \ sI, ∑ p ∈ sI \ sJ, MvPolynomial.C (intSign ((q : ℤ) - (p : ℤ)) : K) *
            colSwapMinor I p q * colSwapMinor J q p) =
          ∑ q ∈ sJ \ sI, MvPolynomial.C (((intSign ((q : ℤ) - (p₀ : ℤ)) : ℤ) : K)) *
            ((rectGenericMatrix K k n).pluckerMinor I *
              (rectGenericMatrix K k n).pluckerMinor J) := Finset.sum_congr rfl fun q hq ↦ by
            rw [← sylvester_colSwapMinor_left I J hq, Finset.mul_sum]
            exact Finset.sum_congr rfl fun p hp ↦ by rw [hcast_sign, hsign p hp q hq, mul_assoc]
      _ = _ := by rw [← Finset.sum_mul, ← map_sum, ← Int.cast_sum, hc_eq, mul_assoc]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    change ∑ p ∈ sI \ sJ, _ = _; rw [hne, hc0 hne, Finset.sum_empty]; simp

private lemma twoRectColBideriv_pluckerMinor_of_weaklySeparated {K : Type*} [CommRing K]
    {k n : ℕ} {I J : Fin k ↪o Fin n}
    (hws : IsWeaklySeparated (Finset.univ.map I.toEmbedding) (Finset.univ.map J.toEmbedding))
    {c : ℤ} (hc0 : Finset.univ.map I.toEmbedding \ Finset.univ.map J.toEmbedding = ∅ → c = 0)
    (hc : ∑ p ∈ Finset.univ.map I.toEmbedding \ Finset.univ.map J.toEmbedding,
            ∑ q ∈ Finset.univ.map J.toEmbedding \ Finset.univ.map I.toEmbedding,
              (intSign ((q : ℤ) - (p : ℤ)) : ℤ) =
          ((Finset.univ.map I.toEmbedding \ Finset.univ.map J.toEmbedding).card : ℤ) * c) :
    twoRectColBideriv K k n ((rectGenericMatrix K k n).pluckerMinor I)
        ((rectGenericMatrix K k n).pluckerMinor J) =
      MvPolynomial.C (c : K) * (rectGenericMatrix K k n).pluckerMinor I *
        (rectGenericMatrix K k n).pluckerMinor J := by
  rcases isWeaklySeparated_iff.mp hws with hA | hB
  · exact twoRectColBideriv_pluckerMinor_of_wsA hA hc0 hc
  · have hcard : (Finset.univ.map J.toEmbedding \ Finset.univ.map I.toEmbedding).card =
        (Finset.univ.map I.toEmbedding \ Finset.univ.map J.toEmbedding).card := by
      have h₁ := Finset.card_sdiff_add_card_inter (Finset.univ.map J.toEmbedding)
        (Finset.univ.map I.toEmbedding)
      have h₂ := Finset.card_sdiff_add_card_inter (Finset.univ.map I.toEmbedding)
        (Finset.univ.map J.toEmbedding)
      rw [Finset.inter_comm] at h₁
      simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin] at h₁ h₂; omega
    have hc' : (∑ q ∈ Finset.univ.map J.toEmbedding \ Finset.univ.map I.toEmbedding,
        ∑ p ∈ Finset.univ.map I.toEmbedding \ Finset.univ.map J.toEmbedding,
          (intSign ((p : ℤ) - (q : ℤ)) : ℤ)) =
        ((Finset.univ.map J.toEmbedding \ Finset.univ.map I.toEmbedding).card : ℤ) * (-c) := by
      rw [Finset.sum_comm, hcard, mul_neg, ← hc, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ by
        rw [show ((p : ℤ) - (q : ℤ)) = -((q : ℤ) - (p : ℤ)) by ring, intSign_neg]
    have hswap := twoRectColBideriv_pluckerMinor_of_wsA (K := K) hB
      (fun hempty ↦ neg_eq_zero.mpr (hc0 (Finset.card_eq_zero.mp
        (hcard ▸ Finset.card_eq_zero.mpr hempty)))) hc'
    rw [twoRectColBideriv_skew, hswap, Int.cast_neg, MvPolynomial.C_neg]; ring

private def finInterval (n u v : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n ↦ u ≤ x.1 ∧ x.1 < v

private lemma card_finInterval {n u v : ℕ} (hv : v ≤ n) :
    (finInterval n u v).card = v - u := by
  rw [← Fintype.card_fin (v - u), ← Finset.card_univ]; symm
  refine Finset.card_bij (fun (t : Fin (v - u)) _ ↦ (⟨u + t.1, by omega⟩ : Fin n))
    (fun t _ ↦ by simp only [finInterval, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
    (fun a _ b _ h ↦ by ext; have := congrArg Fin.val h; dsimp at this; omega) fun x hx ↦ ?_
  simp only [finInterval, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  exact ⟨⟨x.1 - u, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩

private lemma card_sdiff_finInterval {n u₁ v₁ u₂ v₂ : ℕ} (hv₁ : v₁ ≤ n) :
    (finInterval n u₁ v₁ \ finInterval n u₂ v₂).card =
      (v₁ - u₁) - (min v₁ v₂ - max u₁ u₂) := by
  have hinter : finInterval n u₁ v₁ ∩ finInterval n u₂ v₂ =
      finInterval n (max u₁ u₂) (min v₁ v₂) := by
    ext x; simp only [Finset.mem_inter, finInterval, Finset.mem_filter, Finset.mem_univ,
      true_and]; omega
  have hcard := Finset.card_sdiff_add_card_inter (finInterval n u₁ v₁) (finInterval n u₂ v₂)
  rw [hinter, card_finInterval (le_trans (Nat.min_le_left _ _) hv₁), card_finInterval hv₁] at hcard
  omega

private lemma card_sdiff_finInterval_add {n k u₁ l₁ u₂ l₂ : ℕ} (hv₁ : k + u₁ + l₁ ≤ n) :
    (finInterval n (k + u₁) (k + u₁ + l₁) \ finInterval n (k + u₂) (k + u₂ + l₂)).card =
      l₁ - (min (u₁ + l₁) (u₂ + l₂) - max u₁ u₂) := by
  rw [card_sdiff_finInterval hv₁]; omega

private def intervalDir (u₁ v₁ u₂ v₂ : ℕ) : ℤ :=
  if u₁ < u₂ ∧ v₁ < v₂ then 1 else if u₂ < u₁ ∧ v₂ < v₁ then -1 else 0

private lemma sum_intSign_of_lt {n : ℕ} {S₁ S₂ : Finset (Fin n)}
    (hlt : ∀ p ∈ S₁, ∀ q ∈ S₂, p.1 < q.1) :
    (∑ p ∈ S₁, ∑ q ∈ S₂, (intSign ((q : ℤ) - (p : ℤ)) : ℤ)) = (S₁.card : ℤ) * (S₂.card : ℤ) := by
  have h1 : ∀ p ∈ S₁, ∀ q ∈ S₂, (intSign ((q : ℤ) - (p : ℤ)) : ℤ) = 1 := fun p hp q hq ↦ by
    have := hlt p hp q hq; exact intSign_of_pos (by omega)
  rw [Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun q hq ↦ h1 p hp q hq]; simp

private lemma sum_intSign_of_gt {n : ℕ} {S₁ S₂ : Finset (Fin n)}
    (hgt : ∀ p ∈ S₁, ∀ q ∈ S₂, q.1 < p.1) :
    (∑ p ∈ S₁, ∑ q ∈ S₂, (intSign ((q : ℤ) - (p : ℤ)) : ℤ)) = -(S₁.card : ℤ) * (S₂.card : ℤ) := by
  have h1 : ∀ p ∈ S₁, ∀ q ∈ S₂, (intSign ((q : ℤ) - (p : ℤ)) : ℤ) = -1 := fun p hp q hq ↦ by
    have := hgt p hp q hq; exact intSign_of_neg (by omega)
  rw [Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun q hq ↦ h1 p hp q hq]
  simp only [Finset.sum_const, nsmul_eq_mul]; ring

private lemma sum_intSign_sdiff_finInterval {n u₁ v₁ u₂ v₂ : ℕ} (hv₁ : v₁ ≤ n) (hv₂ : v₂ ≤ n) :
    (∑ p ∈ finInterval n u₁ v₁ \ finInterval n u₂ v₂,
      ∑ q ∈ finInterval n u₂ v₂ \ finInterval n u₁ v₁, (intSign ((q : ℤ) - (p : ℤ)) : ℤ)) =
      intervalDir u₁ v₁ u₂ v₂ * ((finInterval n u₁ v₁ \ finInterval n u₂ v₂).card : ℤ) *
        ((finInterval n u₂ v₂ \ finInterval n u₁ v₁).card : ℤ) := by
  dsimp only [intervalDir]; split_ifs with h₁ h₂
  · rw [sum_intSign_of_lt]; · ring
    intro p hp q hq
    simp only [Finset.mem_sdiff, finInterval, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    omega
  · rw [sum_intSign_of_gt]; · ring
    intro p hp q hq
    simp only [Finset.mem_sdiff, finInterval, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    omega
  · rcases (show (finInterval n u₁ v₁ \ finInterval n u₂ v₂).card = 0 ∨
        (finInterval n u₂ v₂ \ finInterval n u₁ v₁).card = 0 by
      rw [card_sdiff_finInterval hv₁, card_sdiff_finInterval hv₂]; omega) with he | he <;>
      · rw [Finset.card_eq_zero.mp he]; simp

private lemma sdiff_clusterIndexSet {k n : ℕ} (hkn : k < n) (i₁ i₂ : Fin k) (j₁ j₂ : Fin (n - k)) :
    grassmannianClusterIndexSet k n i₁ j₁ \ grassmannianClusterIndexSet k n i₂ j₂ =
      (finInterval n (i₂.1 + 1 - solidMinorSize k n i₂ j₂) (i₂.1 + 1) \
        finInterval n (i₁.1 + 1 - solidMinorSize k n i₁ j₁) (i₁.1 + 1)) ∪
      (finInterval n (k + j₁.1) (k + j₁.1 + solidMinorSize k n i₁ j₁) \
        finInterval n (k + j₂.1) (k + j₂.1 + solidMinorSize k n i₂ j₂)) := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_union, mem_grassmannianClusterIndexSet_iff_solid
    hkn, finInterval, Finset.mem_filter, Finset.mem_univ, true_and, solidMinorSize_def]
  have := i₁.2; have := i₂.2; have := j₁.2; have := j₂.2; have := x.2; omega

private lemma solid_omega_compat {m x₁ x₂ j₁ j₂ l₁ l₂ : ℕ}
    (hl₁ : l₁ = min x₁ (m - j₁)) (hl₂ : l₂ = min x₂ (m - j₂)) (hle : l₁ ≤ l₂)
    (ha : x₁ - (x₁ - l₁) - (min x₁ x₂ - max (x₁ - l₁) (x₂ - l₂)) ≠ 0)
    (hb : l₁ - (min (j₁ + l₁) (j₂ + l₂) - max j₁ j₂) ≠ 0) :
    intervalDir j₁ (j₁ + l₁) j₂ (j₂ + l₂) = intervalDir (x₁ - l₁) x₁ (x₂ - l₂) x₂ := by
  have hmin₁ : l₁ = x₁ ∨ l₁ = m - j₁ := min_choice x₁ (m - j₁) |>.imp (hl₁.trans ·) (hl₁.trans ·)
  have hmin₂ : l₂ = x₂ ∨ l₂ = m - j₂ := min_choice x₂ (m - j₂) |>.imp (hl₂.trans ·) (hl₂.trans ·)
  have h1 : l₁ ≤ x₁ ∧ l₁ ≤ m - j₁ ∧ l₂ ≤ x₂ ∧ l₂ ≤ m - j₂ := by
    rw [hl₁, hl₂]; exact ⟨min_le_left _ _, min_le_right _ _, min_le_left _ _, min_le_right _ _⟩
  have ha_ne : ¬ (x₂ - l₂ ≤ x₁ - l₁ ∧ x₁ ≤ x₂) := by
    intro ⟨hlo, hhi⟩; apply ha
    rw [min_eq_left hhi, max_eq_left hlo]; omega
  have hb_ne : ¬ (j₂ ≤ j₁ ∧ j₁ + l₁ ≤ j₂ + l₂) := by
    intro ⟨hlo, hhi⟩; apply hb
    rw [min_eq_left hhi, max_eq_left hlo]; omega
  dsimp only [intervalDir]
  split_ifs with h₁ h₂ h₃ h₄ <;>
    rcases hmin₁ with rfl | h1m <;> rcases hmin₂ with rfl | h2m <;> omega

private lemma solid_omega_identity {k m x₁ x₂ j₁ j₂ l₁ l₂ : ℕ}
    (hl₁ : l₁ = min x₁ (m - j₁)) (hl₂ : l₂ = min x₂ (m - j₂)) (hle : l₁ ≤ l₂)
    (hl₁_pos : 1 ≤ l₁) :
    let a₁ := x₁ - (x₁ - l₁) - (min x₁ x₂ - max (x₁ - l₁) (x₂ - l₂))
    let a₂ := x₂ - (x₂ - l₂) - (min x₂ x₁ - max (x₂ - l₂) (x₁ - l₁))
    let b₁ := l₁ - (min (j₁ + l₁) (j₂ + l₂) - max j₁ j₂)
    let b₂ := l₂ - (min (j₂ + l₂) (j₁ + l₁) - max j₂ j₁)
    (a₂ + b₁ = 0 →
      intervalShift j₁ (j₁ + l₁) j₂ (j₂ + l₂) - intervalShift (x₁ - l₁) x₁ (x₂ - l₂) x₂ -
        (l₁ : ℤ) + (l₂ : ℤ) = 0) ∧
    (intervalDir (x₂ - l₂) x₂ (x₁ - l₁) x₁ * (a₂ : ℤ) * (a₁ : ℤ) + (a₂ : ℤ) * (b₂ : ℤ)) +
      (-(b₁ : ℤ) * (a₁ : ℤ) +
        intervalDir (k + j₁) (k + j₁ + l₁) (k + j₂) (k + j₂ + l₂) * (b₁ : ℤ) * (b₂ : ℤ)) =
      ((a₂ : ℤ) + (b₁ : ℤ)) *
        (intervalShift j₁ (j₁ + l₁) j₂ (j₂ + l₂) - intervalShift (x₁ - l₁) x₁ (x₂ - l₂) x₂ -
          (l₁ : ℤ) + (l₂ : ℤ)) := by
  intro a₁ a₂ b₁ b₂
  have h1 : l₁ ≤ x₁ ∧ l₁ ≤ m - j₁ ∧ l₂ ≤ x₂ ∧ l₂ ≤ m - j₂ := by
    rw [hl₁, hl₂]; exact ⟨min_le_left _ _, min_le_right _ _, min_le_left _ _, min_le_right _ _⟩
  constructor
  · intro h0
    have ha₂ : a₂ = 0 := by omega
    have hb₁ : b₁ = 0 := by omega
    dsimp only [a₂] at ha₂; dsimp only [b₁] at hb₁
    have hl_eq : l₁ = l₂ := by
      rcases le_total x₂ x₁ with hx | hx <;> rcases le_total (x₂ - l₂) (x₁ - l₁) with hxl | hxl
      · rw [min_eq_left hx, max_eq_right hxl] at ha₂; omega
      · rw [min_eq_left hx, max_eq_left hxl] at ha₂; omega
      · rw [min_eq_right hx, max_eq_right hxl] at ha₂; omega
      · rw [min_eq_right hx, max_eq_left hxl] at ha₂; omega
    subst hl_eq
    have hj_eq : j₁ = j₂ := by
      rcases le_total j₁ j₂ with hj | hj
      · have hj' : j₁ + l₁ ≤ j₂ + l₁ := by omega
        rw [min_eq_left hj', max_eq_right hj] at hb₁; omega
      · have hj' : j₂ + l₁ ≤ j₁ + l₁ := by omega
        rw [min_eq_right hj', max_eq_left hj] at hb₁; omega
    have hx_eq : x₁ = x₂ := by
      rcases le_total x₂ x₁ with hx | hx
      · have hxl : x₂ - l₁ ≤ x₁ - l₁ := by omega
        rw [min_eq_left hx, max_eq_right hxl] at ha₂; omega
      · have hxl : x₁ - l₁ ≤ x₂ - l₁ := by omega
        rw [min_eq_right hx, max_eq_left hxl] at ha₂; omega
    subst hj_eq hx_eq
    rw [intervalShift_def, intervalShift_def]; split_ifs <;> omega
  · have hdirR : intervalDir (x₂ - l₂) x₂ (x₁ - l₁) x₁ =
        -intervalDir (x₁ - l₁) x₁ (x₂ - l₂) x₂ := by
      dsimp only [intervalDir]; split_ifs <;> omega
    have hdirC : intervalDir (k + j₁) (k + j₁ + l₁) (k + j₂) (k + j₂ + l₂) =
        intervalDir j₁ (j₁ + l₁) j₂ (j₂ + l₂) := by
      dsimp only [intervalDir]; split_ifs <;> omega
    have hadiff : (a₂ : ℤ) = (a₁ : ℤ) - l₁ + l₂ := by
      dsimp only [a₁, a₂]; rw [Nat.min_comm x₂, Nat.max_comm (x₂ - l₂)]
      rcases le_total x₁ x₂ with hx | hx <;> rcases le_total (x₁ - l₁) (x₂ - l₂) with hxl | hxl
      · rw [min_eq_left hx, max_eq_right hxl]; omega
      · rw [min_eq_left hx, max_eq_left hxl]; omega
      · rw [min_eq_right hx, max_eq_right hxl]; omega
      · rw [min_eq_right hx, max_eq_left hxl]; omega
    have hbdiff : (b₂ : ℤ) = (b₁ : ℤ) - l₁ + l₂ := by
      dsimp only [b₁, b₂]; rw [Nat.min_comm (j₂ + l₂), Nat.max_comm j₂]
      rcases le_total (j₁ + l₁) (j₂ + l₂) with hj | hj <;> rcases le_total j₁ j₂ with hjl | hjl
      · rw [min_eq_left hj, max_eq_right hjl]; omega
      · rw [min_eq_left hj, max_eq_left hjl]; omega
      · rw [min_eq_right hj, max_eq_right hjl]; omega
      · rw [min_eq_right hj, max_eq_left hjl]; omega
    have hshC : intervalShift j₁ (j₁ + l₁) j₂ (j₂ + l₂) =
        intervalDir j₁ (j₁ + l₁) j₂ (j₂ + l₂) * (b₁ : ℤ) := by
      dsimp only [b₁, intervalDir]; rw [intervalShift_def]
      split_ifs with h₁ h₂
      · rw [min_eq_left h₁.2.le, max_eq_right h₁.1.le, one_mul]
        congr 1; rcases le_total (j₁ + l₁) j₂ with h | h
        · rw [min_eq_left h, max_eq_right h, min_eq_left (by omega)]; omega
        · rw [min_eq_right h, max_eq_left h, min_eq_left (by omega)]; omega
      · rw [min_eq_right h₂.2.le, max_eq_left h₂.1.le]
        suffices hnat : min (min (j₂ + l₂) j₁ - j₂) (j₁ + l₁ - max (j₂ + l₂) j₁) =
            l₁ - (j₂ + l₂ - j₁) by rw [hnat]; ring
        rcases le_total (j₂ + l₂) j₁ with h | h
        · rw [min_eq_left h, max_eq_right h, min_eq_right (by omega)]; omega
        · rw [min_eq_right h, max_eq_left h, min_eq_right (by omega)]; omega
      · rw [zero_mul]
    have hshR : intervalShift (x₁ - l₁) x₁ (x₂ - l₂) x₂ =
        intervalDir (x₁ - l₁) x₁ (x₂ - l₂) x₂ * (a₁ : ℤ) := by
      dsimp only [a₁, intervalDir]; rw [intervalShift_def]
      split_ifs with h₁ h₂
      · rw [min_eq_left h₁.2.le, max_eq_right h₁.1.le, one_mul]
        congr 1; rcases le_total x₁ (x₂ - l₂) with h | h
        · rw [min_eq_left h, max_eq_right h, min_eq_left (by omega)]; omega
        · rw [min_eq_right h, max_eq_left h, min_eq_left (by omega)]; omega
      · rw [min_eq_right h₂.2.le, max_eq_left h₂.1.le]
        suffices hnat : min (min x₂ (x₁ - l₁) - (x₂ - l₂)) (x₁ - max x₂ (x₁ - l₁)) =
            x₁ - (x₁ - l₁) - (x₂ - (x₁ - l₁)) by rw [hnat]; ring
        rcases le_total x₂ (x₁ - l₁) with h | h
        · rw [min_eq_left h, max_eq_right h, min_eq_right (by omega)]; omega
        · rw [min_eq_right h, max_eq_left h, min_eq_right (by omega)]; omega
      · rw [zero_mul]
    have hcompat : (intervalDir j₁ (j₁ + l₁) j₂ (j₂ + l₂) -
        intervalDir (x₁ - l₁) x₁ (x₂ - l₂) x₂) * (a₁ : ℤ) * (b₁ : ℤ) = 0 := by
      by_cases ha : a₁ = 0; · simp [ha]
      by_cases hb : b₁ = 0; · simp [hb]
      rw [solid_omega_compat hl₁ hl₂ hle ha hb, sub_self, zero_mul, zero_mul]
    rw [hdirR, hdirC, hshC, hshR, hadiff, hbdiff]; linear_combination -hcompat

private lemma twoRectColBideriv_clusterEmb_of_le {K : Type*} [CommRing K] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) {p q : Fin k × Fin (n - k)}
    (hle : solidMinorSize k n p.1 p.2 ≤ solidMinorSize k n q.1 q.2) :
    twoRectColBideriv K k n
        ((rectGenericMatrix K k n).pluckerMinor (grassmannianClusterEmb hk hkn p.1 p.2))
        ((rectGenericMatrix K k n).pluckerMinor (grassmannianClusterEmb hk hkn q.1 q.2)) =
      MvPolynomial.C ((twoStdClusterOmega k n p q -
          (solidMinorSize k n p.1 p.2 : ℤ) + (solidMinorSize k n q.1 q.2 : ℤ) : ℤ) : K) *
        (rectGenericMatrix K k n).pluckerMinor (grassmannianClusterEmb hk hkn p.1 p.2) *
        (rectGenericMatrix K k n).pluckerMinor (grassmannianClusterEmb hk hkn q.1 q.2) := by
  set l₁ := solidMinorSize k n p.1 p.2; set l₂ := solidMinorSize k n q.1 q.2
  have hl₁_col : l₁ ≤ n - k - p.2.1 := solidMinorSize_le_col p.1 p.2
  have hl₂_col : l₂ ≤ n - k - q.2.1 := solidMinorSize_le_col q.1 q.2
  set R₁ := finInterval n (p.1.1 + 1 - l₁) (p.1.1 + 1)
  set R₂ := finInterval n (q.1.1 + 1 - l₂) (q.1.1 + 1)
  set C₁ := finInterval n (k + p.2.1) (k + p.2.1 + l₁)
  set C₂ := finInterval n (k + q.2.1) (k + q.2.1 + l₂)
  have hdisj₁ : Disjoint (R₂ \ R₁) (C₁ \ C₂) := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    simp only [R₂, C₁, Finset.mem_sdiff, finInterval, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx₁ hx₂; have := q.1.2; omega
  have hdisj₂ : Disjoint (R₁ \ R₂) (C₂ \ C₁) := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    simp only [R₁, C₂, Finset.mem_sdiff, finInterval, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx₁ hx₂; have := p.1.2; omega
  have hv₁ : k + p.2.1 + l₁ ≤ n := by omega
  have hv₂ : k + q.2.1 + l₂ ≤ n := by omega
  obtain ⟨hid0, hid⟩ := solid_omega_identity (k := k) (solidMinorSize_def k n p.1 p.2)
    (solidMinorSize_def k n q.1 q.2) hle (one_le_solidMinorSize p.1 p.2)
  apply twoRectColBideriv_pluckerMinor_of_weaklySeparated
  · rw [map_grassmannianClusterEmb, map_grassmannianClusterEmb]
    exact isWeaklySeparated_grassmannianClusterIndexSet hkn p.1 q.1 p.2 q.2
  · rw [map_grassmannianClusterEmb, map_grassmannianClusterEmb, sdiff_clusterIndexSet hkn,
      twoStdClusterOmega_apply]
    intro hemp; apply hid0
    rw [← card_sdiff_finInterval (n := n) (by have := q.1.2; omega),
      ← card_sdiff_finInterval_add hv₁, ← Finset.card_union_of_disjoint hdisj₁]
    exact Finset.card_eq_zero.mpr hemp
  · rw [map_grassmannianClusterEmb, map_grassmannianClusterEmb,
      sdiff_clusterIndexSet hkn p.1 q.1 p.2 q.2, sdiff_clusterIndexSet hkn q.1 p.1 q.2 p.2,
      Finset.card_union_of_disjoint hdisj₁, Finset.sum_union hdisj₁,
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_union hdisj₂,
      Finset.sum_congr rfl (s₁ := C₁ \ C₂) fun _ _ ↦ Finset.sum_union hdisj₂,
      Finset.sum_add_distrib, Finset.sum_add_distrib,
      sum_intSign_sdiff_finInterval (by have := q.1.2; omega) (by have := p.1.2; omega),
      sum_intSign_sdiff_finInterval hv₁ hv₂,
      sum_intSign_of_lt (S₁ := R₂ \ R₁) (S₂ := C₂ \ C₁) (fun x hx y hy ↦ by
        simp only [R₂, C₂, Finset.mem_sdiff, finInterval, Finset.mem_filter, Finset.mem_univ,
          true_and] at hx hy; have := q.1.2; omega),
      sum_intSign_of_gt (S₁ := C₁ \ C₂) (S₂ := R₁ \ R₂) (fun x hx y hy ↦ by
        simp only [C₁, R₁, Finset.mem_sdiff, finInterval, Finset.mem_filter, Finset.mem_univ,
          true_and] at hx hy; have := p.1.2; omega),
      Nat.cast_add, twoStdClusterOmega_apply,
      card_sdiff_finInterval (show p.1.1 + 1 ≤ n by have := p.1.2; omega),
      card_sdiff_finInterval (show q.1.1 + 1 ≤ n by have := q.1.2; omega),
      card_sdiff_finInterval_add hv₁, card_sdiff_finInterval_add hv₂]
    exact hid

private lemma twoRectColBideriv_clusterEmb {K : Type*} [CommRing K] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (p q : Fin k × Fin (n - k)) :
    twoRectColBideriv K k n
        ((rectGenericMatrix K k n).pluckerMinor (grassmannianClusterEmb hk hkn p.1 p.2))
        ((rectGenericMatrix K k n).pluckerMinor (grassmannianClusterEmb hk hkn q.1 q.2)) =
      MvPolynomial.C ((twoStdClusterOmega k n p q -
          (solidMinorSize k n p.1 p.2 : ℤ) + (solidMinorSize k n q.1 q.2 : ℤ) : ℤ) : K) *
        (rectGenericMatrix K k n).pluckerMinor (grassmannianClusterEmb hk hkn p.1 p.2) *
        (rectGenericMatrix K k n).pluckerMinor (grassmannianClusterEmb hk hkn q.1 q.2) := by
  rcases le_total (solidMinorSize k n p.1 p.2) (solidMinorSize k n q.1 q.2) with hle | hge
  · exact twoRectColBideriv_clusterEmb_of_le hk hkn hle
  · have hswap := congrFun (congrFun (transpose_twoStdClusterOmega k n) p) q
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hswap
    rw [twoRectColBideriv_skew, twoRectColBideriv_clusterEmb_of_le hk hkn hge, hswap,
      show ((-twoStdClusterOmega k n p q - (solidMinorSize k n q.1 q.2 : ℤ) +
        (solidMinorSize k n p.1 p.2 : ℤ) : ℤ) : K) =
        -(((twoStdClusterOmega k n p q - (solidMinorSize k n p.1 p.2 : ℤ) +
          (solidMinorSize k n q.1 q.2 : ℤ) : ℤ) : K)) by push_cast; ring,
      MvPolynomial.C_neg]; ring

private lemma twoRectColBideriv_stdPluckerEmb {K : Type*} [CommRing K] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (p : Fin k × Fin (n - k)) :
    twoRectColBideriv K k n
        ((rectGenericMatrix K k n).pluckerMinor (stdPluckerEmb hkn.le))
        ((rectGenericMatrix K k n).pluckerMinor (grassmannianClusterEmb hk hkn p.1 p.2)) =
      MvPolynomial.C (solidMinorSize k n p.1 p.2 : K) *
        (rectGenericMatrix K k n).pluckerMinor (stdPluckerEmb hkn.le) *
        (rectGenericMatrix K k n).pluckerMinor (grassmannianClusterEmb hk hkn p.1 p.2) := by
  let l := solidMinorSize k n p.1 p.2
  have hl1 := one_le_solidMinorSize p.1 p.2
  have hl_row := solidMinorSize_le_row p.1 p.2; have hl_col := solidMinorSize_le_col p.1 p.2
  have hs₁ : Finset.univ.map (stdPluckerEmb hkn.le).toEmbedding \
      grassmannianClusterIndexSet k n p.1 p.2 = finInterval n (p.1.1 + 1 - l) (p.1.1 + 1) := by
    ext x; simp only [Finset.mem_sdiff, map_stdPluckerEmb, Finset.mem_filter, Finset.mem_univ,
      true_and, mem_grassmannianClusterIndexSet_iff_solid hkn, finInterval, l]
    have := p.1.2; omega
  have hs₂ : grassmannianClusterIndexSet k n p.1 p.2 \
      Finset.univ.map (stdPluckerEmb hkn.le).toEmbedding =
      finInterval n (k + p.2.1) (k + p.2.1 + l) := by
    ext x; simp only [Finset.mem_sdiff, map_stdPluckerEmb, Finset.mem_filter, Finset.mem_univ,
      true_and, mem_grassmannianClusterIndexSet_iff_solid hkn, finInterval, l]; omega
  have hc₁ : (finInterval n (p.1.1 + 1 - l) (p.1.1 + 1)).card = l := by
    rw [card_finInterval (by have := p.1.2; omega)]; omega
  have hc₂ : (finInterval n (k + p.2.1) (k + p.2.1 + l)).card = l := by
    rw [card_finInterval (by omega)]; omega
  have hres := twoRectColBideriv_pluckerMinor_of_wsA (K := K)
    (I := stdPluckerEmb hkn.le) (J := grassmannianClusterEmb hk hkn p.1 p.2) (c := (l : ℤ))
    (by rw [map_grassmannianClusterEmb, hs₁, hs₂]; intro x₁ hx₁ x₂ hx₂ y hy
        simp only [finInterval, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂ hy
        change ¬ (x₁.1 < y.1 ∧ y.1 < x₂.1); have := p.1.2; omega)
    (by rw [map_grassmannianClusterEmb, hs₁]; intro hemp; rw [hemp, Finset.card_empty] at hc₁
        omega)
    (by rw [map_grassmannianClusterEmb, hs₁, hs₂, sum_intSign_of_lt, hc₁, hc₂]
        intro x hx y hy; simp only [finInterval, Finset.mem_filter, Finset.mem_univ, true_and]
          at hx hy; have := p.1.2; omega)
  rwa [Int.cast_natCast] at hres

private lemma twoRectColBideriv_self {K : Type*} [CommRing K] {k n : ℕ} (I : Fin k ↪o Fin n) :
    twoRectColBideriv K k n ((rectGenericMatrix K k n).pluckerMinor I)
      ((rectGenericMatrix K k n).pluckerMinor I) = 0 := by
  rw [twoRectColBideriv_pluckerMinor_eq_sum]; simp

/-! ### Localization to the standard Plücker chart and log-canonicity of `initClusterPoly` -/

private def evalRightDer {K T : Type*} [CommRing K] [CommRing T] [Algebra K T]
    (D : Derivation K T (Derivation K T T)) (v : T) : Derivation K T T :=
  Derivation.mk'
    { toFun := fun u ↦ D u v, map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
    fun _ _ ↦ by simp

private noncomputable def twoRectLocDer (K : Type*) [CommRing K] {k n : ℕ} (hkn : k ≤ n) :
    let Δ₀ := (rectGenericMatrix K k n).pluckerMinor (stdPluckerEmb hkn)
    Derivation K (Localization.Away Δ₀)
      (Derivation K (Localization.Away Δ₀) (Localization.Away Δ₀)) :=
  let Δ₀ := (rectGenericMatrix K k n).pluckerMinor (stdPluckerEmb hkn)
  let S := Submonoid.powers Δ₀; let T := Localization.Away Δ₀
  let D₀ : Derivation K (RectPoly K k n) (Derivation K (RectPoly K k n) (RectPoly K k n)) :=
    MvPolynomial.mkDerivation K fun p ↦ MvPolynomial.mkDerivation K (twoRectColGen K k n p)
  (Derivation.mk'
    { toFun := fun f ↦ (D₀ f).localization S T
      map_add' := fun _ _ ↦ by rw [map_add, Derivation.localization_add]
      map_smul' := fun c f ↦ by
        rw [D₀.map_smul c f, Derivation.localization_smul_of_tower, RingHom.id_apply] }
    fun f₁ f₂ ↦ by
      change (D₀ (f₁ * f₂)).localization S T =
        f₁ • (D₀ f₂).localization S T + f₂ • (D₀ f₁).localization S T
      rw [D₀.leibniz, Derivation.localization_add, Derivation.localization_smul,
        Derivation.localization_smul, algebraMap_smul, algebraMap_smul]).extendOfIsLocalization S

private lemma twoRectLocDer_algebraMap (K : Type*) [CommRing K] {k n : ℕ} (hkn : k ≤ n)
    (f g : RectPoly K k n) :
    twoRectLocDer K hkn
        (algebraMap (RectPoly K k n)
          (Localization.Away ((rectGenericMatrix K k n).pluckerMinor (stdPluckerEmb hkn))) f)
        (algebraMap (RectPoly K k n)
          (Localization.Away ((rectGenericMatrix K k n).pluckerMinor (stdPluckerEmb hkn))) g) =
      algebraMap (RectPoly K k n)
        (Localization.Away ((rectGenericMatrix K k n).pluckerMinor (stdPluckerEmb hkn)))
        (twoRectColBideriv K k n f g) := by
  let Δ₀ := (rectGenericMatrix K k n).pluckerMinor (stdPluckerEmb hkn)
  rw [twoRectColBideriv, MvPolynomial.polyBiderivation_def]; dsimp [twoRectLocDer]
  rw [Derivation.extendOfIsLocalization_algebraMap]
  exact Derivation.localization_algebraMap (R := K) (Submonoid.powers Δ₀) (Localization.Away Δ₀) _ g

private lemma derivation_mul_inv_of_mul_eq_one {K T : Type*} [CommRing K] [CommRing T]
    [Algebra K T] (D : Derivation K T T) {d u₀ : T} (hdu : d * u₀ = 1) (x : T) :
    D (x * u₀) = u₀ * D x - x * u₀ ^ 2 * D d := by
  have h1 : d * D u₀ + u₀ * D d = 0 := by
    have hl := (D.leibniz d u₀).symm
    rw [hdu, D.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at hl; exact hl
  have hu₀ : D u₀ = -(u₀ ^ 2 * D d) := by
    calc D u₀ = u₀ * (d * D u₀ + u₀ * D d) - u₀ ^ 2 * D d := by linear_combination -D u₀ * hdu
      _ = -(u₀ ^ 2 * D d) := by rw [h1, mul_zero, zero_sub]
  have hx := D.leibniz x u₀; rw [smul_eq_mul, smul_eq_mul, hu₀] at hx; rw [hx]; ring

/-- Log-canonicity of the initial Grassmannian cluster polynomials with respect to the standard
Grassmannian Poisson homogeneous bracket `{·, ·}_0^{Gr}` and explicit skew-symmetric matrix
`stdClusterOmega K k n`. -/
theorem grassmannianStdPolyBracket_initClusterPoly (K : Type*) [Field K] [CharZero K]
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) (p q : Fin k × Fin (n - k)) :
    grassmannianStdPolyBracket K k n (initClusterPoly K hk hkn p.1 p.2)
        (initClusterPoly K hk hkn q.1 q.2) =
      MvPolynomial.C (stdClusterOmega K k n p q) *
        initClusterPoly K hk hkn p.1 p.2 * initClusterPoly K hk hkn q.1 q.2 := by
  let Z := rectGenericMatrix K k n; let Δ₀ := Z.pluckerMinor (stdPluckerEmb hkn.le)
  let T := Localization.Away Δ₀; let ι := IsScalarTower.toAlgHom K (RectPoly K k n) T
  let u₀ : T := IsLocalization.Away.invSelf Δ₀
  have hdu : ι Δ₀ * u₀ = 1 := IsLocalization.Away.mul_invSelf Δ₀
  let cL : Fin k → Fin n := stdPluckerEmb hkn.le
  let cR : Fin (n - k) → Fin n := fun j ↦ ⟨k + j.1, by omega⟩
  let APoly := Z.pluckerSubmatrix (stdPluckerEmb hkn.le)
  let ALoc : Matrix (Fin k) (Fin k) T := ι.toRingHom.mapMatrix APoly
  let AInv : Matrix (Fin k) (Fin k) T := u₀ • ALoc.adjugate
  let ZLoc : Matrix (Fin k) (Fin n) T := Z.map ι.toRingHom
  let BLoc : Matrix (Fin k) (Fin (n - k)) T := Matrix.of fun r j ↦ ZLoc r (cR j)
  let YLoc : Matrix (Fin k) (Fin (n - k)) T := AInv * BLoc
  let L : Matrix (Fin k) (Fin n) T := AInv * ZLoc
  have hdet_ALoc : ALoc.det = ι Δ₀ := (RingHom.map_det ι.toRingHom APoly).symm
  have hAInv_mul : AInv * ALoc = 1 := by
    dsimp [AInv]; rw [Matrix.smul_mul, Matrix.adjugate_mul, hdet_ALoc, smul_smul, mul_comm, hdu,
      one_smul]
  have hALoc_mul : ALoc * AInv = 1 := by
    dsimp [AInv]; rw [Matrix.mul_smul, Matrix.mul_adjugate, hdet_ALoc, smul_smul, mul_comm, hdu,
      one_smul]
  have hdet_AInv : AInv.det = u₀ := by
    have hdet1 : AInv.det * ι Δ₀ = 1 := by
      have h : (AInv * ALoc).det = 1 := by rw [hAInv_mul, Matrix.det_one]
      rwa [Matrix.det_mul, hdet_ALoc] at h
    linear_combination u₀ * hdet1 - AInv.det * hdu
  have hopen_YLoc : openCellLift YLoc = L := by
    ext r c; rw [openCellLift_apply]
    have hcol : ∀ hc : c.1 < k, L r c = (AInv * ALoc) r ⟨c.1, hc⟩ := fun hc ↦ by
      simp only [L, Matrix.mul_apply, ALoc, APoly, ZLoc, RingHom.mapMatrix_apply, Matrix.map_apply,
        Matrix.pluckerSubmatrix_apply]
      exact Finset.sum_congr rfl fun s _ ↦ congrArg (AInv r s * ·)
        (congrArg (fun t ↦ ι.toRingHom (Z s t))
          (Fin.ext (coe_stdPluckerEmb_val hkn.le ⟨c.1, hc⟩).symm))
    split_ifs with hc hr
    · rw [hcol hc, hAInv_mul, Matrix.one_apply, ite_eq_left_iff.mpr fun h ↦ absurd (Fin.ext hr) h]
    · rw [hcol hc, hAInv_mul, Matrix.one_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Fin.val h) hr]
    · simp only [L, YLoc, BLoc, Matrix.mul_apply, Matrix.of_apply, cR]
      exact Finset.sum_congr rfl fun s _ ↦ congrArg (AInv r s * ZLoc s ·)
        (Fin.ext (by dsimp; omega))
  let φ : OpenCellPoly K k n →ₐ[K] T := MvPolynomial.aeval fun x ↦ YLoc x.1 x.2
  have hφ_inj : Function.Injective φ := by
    let evalOC : RectPoly K k n →ₐ[K] OpenCellPoly K k n :=
      MvPolynomial.aeval fun x ↦ genericOpenCellMatrix K k n hkn.le x.1 x.2
    have hAPoly_map : evalOC.toRingHom.mapMatrix APoly = 1 := by
      have hsub : evalOC.toRingHom.mapMatrix APoly =
          (genericOpenCellMatrix K k n hkn.le).pluckerSubmatrix (stdPluckerEmb hkn.le) := by
        ext r c; simp [APoly, Z, rectGenericMatrix, evalOC, Matrix.pluckerSubmatrix_apply]
      rw [hsub, genericOpenCellMatrix_def, openCellLift_pluckerSubmatrix_stdPluckerEmb]
    have heval_Δ₀ : evalOC.toRingHom Δ₀ = 1 := by
      change evalOC.toRingHom APoly.det = 1; rw [RingHom.map_det, hAPoly_map, Matrix.det_one]
    let ψ : T →+* OpenCellPoly K k n :=
      IsLocalization.Away.lift Δ₀ (g := evalOC.toRingHom) (heval_Δ₀.symm ▸ isUnit_one)
    have hψ_ι : ∀ f : RectPoly K k n, ψ (ι f) = evalOC f := IsLocalization.Away.lift_eq Δ₀ _
    have hψ_u₀ : ψ u₀ = 1 := by
      have h1 := congrArg ψ hdu; rw [map_mul, map_one, hψ_ι Δ₀] at h1
      change evalOC.toRingHom Δ₀ * ψ u₀ = 1 at h1; rwa [heval_Δ₀, one_mul] at h1
    have hψ_ALoc : ψ.mapMatrix ALoc = 1 := by
      rw [← hAPoly_map]; exact Matrix.ext fun r c ↦ hψ_ι (APoly r c)
    have hψ_AInv : ∀ u v : Fin k, ψ (AInv u v) = if u = v then 1 else 0 := fun u v ↦ by
      have hm := RingHom.map_adjugate ψ ALoc; rw [hψ_ALoc, Matrix.adjugate_one] at hm
      have h := congrFun (congrFun hm u) v
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.one_apply] at h
      simp only [AInv, Matrix.smul_apply, smul_eq_mul, map_mul, hψ_u₀, one_mul, h]
    refine Function.LeftInverse.injective (g := ψ) fun f ↦ ?_
    change (ψ.comp φ.toRingHom) f = (RingHom.id _) f
    refine DFunLike.congr_fun (MvPolynomial.ringHom_ext ?_ ?_) f
    · intro r; change ψ (φ (algebraMap K _ r)) = _; rw [AlgHom.commutes]
      change ψ (ι (algebraMap K _ r)) = _; rw [hψ_ι, AlgHom.commutes]; rfl
    · rintro ⟨r, c⟩
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.id_apply,
        φ, MvPolynomial.aeval_X, YLoc, BLoc, Matrix.mul_apply, Matrix.of_apply, map_sum, map_mul,
        hψ_AInv, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ZLoc,
        Matrix.map_apply, hψ_ι, Z, rectGenericMatrix, evalOC, genericOpenCellMatrix_apply, cR]
      split_ifs with h₁ h₂
      · exact absurd h₁ (by omega)
      · exact absurd h₁ (by omega)
      · exact congrArg MvPolynomial.X (Prod.ext rfl (Fin.ext (by dsimp; omega)))
  have hφ_cluster : ∀ (i : Fin k) (j : Fin (n - k)),
      φ (initClusterPoly K hk hkn i j) =
        ι (Z.pluckerMinor (grassmannianClusterEmb hk hkn i j)) * u₀ := fun i j ↦ by
    let I := grassmannianClusterEmb hk hkn i j
    have hmap_gen : (genericOpenCellMatrix K k n hkn.le).map φ.toRingHom = L := by
      rw [genericOpenCellMatrix_def, openCellLift_map, ← hopen_YLoc]; congr 1; ext r c; simp [φ]
    have hsub : L.pluckerSubmatrix I = AInv * ZLoc.pluckerSubmatrix I := by
      ext r c; simp [L, Matrix.pluckerSubmatrix_apply, Matrix.mul_apply]
    rw [initClusterPoly_def, openCellPlucker_def, Matrix.pluckerMinor_def]
    change φ.toRingHom ((genericOpenCellMatrix K k n hkn.le).pluckerSubmatrix I).det = _
    rw [RingHom.map_det, RingHom.mapMatrix_apply,
      show ((genericOpenCellMatrix K k n hkn.le).pluckerSubmatrix I).map φ.toRingHom =
        L.pluckerSubmatrix I by rw [← hmap_gen]; ext r c; rfl,
      hsub, Matrix.det_mul, hdet_AInv, mul_comm u₀]
    congr 1; exact (RingHom.map_det ι.toRingHom (Z.pluckerSubmatrix I)).symm
  let DLoc := twoRectLocDer K hkn.le
  let rowSum (i : Fin k) : (Fin k → T) →ₗ[T] T :=
    { toFun := fun f ↦ ∑ r : Fin k, AInv i r * f r
      map_add' := fun _ _ ↦ by
        simp only [Pi.add_apply, mul_add]; exact Finset.sum_add_distrib
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  have hder_row : ∀ (D : Derivation K T T) (i : Fin k) (j : Fin (n - k)),
      D (YLoc i j) = rowSum i (fun r ↦ D (ZLoc r (cR j)) -
        ∑ u : Fin k, YLoc u j • D (ZLoc r (cL u))) := fun D i j ↦ by
    have hAY : ALoc * YLoc = BLoc := by
      dsimp [YLoc]; rw [← Matrix.mul_assoc, hALoc_mul, Matrix.one_mul]
    have hdiff := congrArg (fun M : Matrix (Fin k) (Fin (n - k)) T ↦ AInv * M.map D) hAY
    rw [D.map_matrix_mul, Matrix.mul_add, ← Matrix.mul_assoc AInv ALoc, hAInv_mul,
      Matrix.one_mul] at hdiff
    have hent := congrFun (congrFun (show YLoc.map D = AInv * (BLoc.map D - ALoc.map D * YLoc) by
      rw [Matrix.mul_sub, ← hdiff]; abel) i) j
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.sub_apply, BLoc, ALoc, APoly, ZLoc,
      RingHom.mapMatrix_apply, Matrix.of_apply, Matrix.pluckerSubmatrix_apply] at hent
    rw [hent]; refine Finset.sum_congr rfl fun r _ ↦ congrArg (AInv i r * ·)
      (congrArg (_ - ·) (Finset.sum_congr rfl fun u _ ↦ mul_comm _ _))
  have hL_cL : ∀ i v : Fin k, L i (cL v) = if i = v then 1 else 0 := fun i v ↦ by
    have h := congrFun (congrFun hAInv_mul i) v
    simp only [L, Matrix.mul_apply, Matrix.one_apply, ALoc, APoly, ZLoc, RingHom.mapMatrix_apply,
      Matrix.map_apply, Matrix.pluckerSubmatrix_apply, cL] at h ⊢; exact h
  have hXX : ∀ x y : Fin k × Fin (n - k),
      DLoc (φ (MvPolynomial.X x)) (φ (MvPolynomial.X y)) =
        φ (MvPolynomial.C 2 * grassmannianStdPolyBracket K k n (MvPolynomial.X x)
          (MvPolynomial.X y)) := by
    rintro ⟨i, j⟩ ⟨α, β⟩; simp only [φ, MvPolynomial.aeval_X]
    have hZ_bideriv : ∀ (r : Fin k) (c d : Fin n),
        (fun s ↦ DLoc (ZLoc r c) (ZLoc s d)) =
          (algebraMap K T (intSign ((d : ℤ) - (c : ℤ))) * ZLoc r d) • fun s ↦ ZLoc s c := by
      intro r c d; ext s
      have hr : ZLoc r c = algebraMap (RectPoly K k n) T (MvPolynomial.X (r, c)) := rfl
      have hs : ZLoc s d = algebraMap (RectPoly K k n) T (MvPolynomial.X (s, d)) := rfl
      have hr' : ZLoc r d = algebraMap (RectPoly K k n) T (MvPolynomial.X (r, d)) := rfl
      have hs' : ZLoc s c = algebraMap (RectPoly K k n) T (MvPolynomial.X (s, c)) := rfl
      simp only [Pi.smul_apply, smul_eq_mul, hr, hs, hr', hs']; dsimp only [DLoc]
      rw [twoRectLocDer_algebraMap, twoRectColBideriv, MvPolynomial.polyBiderivation_X_X,
        twoRectColGen, map_mul, map_mul]; rfl
    have hrow_Z : ∀ (w : Fin k) (c : Fin n), rowSum w (fun s ↦ ZLoc s c) = L w c := fun _ _ ↦ rfl
    have hDY : ∀ c : Fin n, (fun r ↦ DLoc (ZLoc r c) (YLoc α β)) =
        L α c • ((algebraMap K T (intSign ((cR β : ℤ) - (c : ℤ))) • fun r ↦ ZLoc r (cR β)) -
          ∑ v : Fin k, (algebraMap K T (intSign ((cL v : ℤ) - (c : ℤ))) * YLoc v β) •
            fun r ↦ ZLoc r (cL v)) := fun c ↦ by
      ext r
      have hrw := hder_row (DLoc (ZLoc r c)) α β
      have hsub : (fun s ↦ DLoc (ZLoc r c) (ZLoc s (cR β)) -
            ∑ u : Fin k, YLoc u β • DLoc (ZLoc r c) (ZLoc s (cL u))) =
          (fun s ↦ DLoc (ZLoc r c) (ZLoc s (cR β))) -
            ∑ u : Fin k, YLoc u β • fun s ↦ DLoc (ZLoc r c) (ZLoc s (cL u)) := by
        ext s; simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply]
      rw [hrw, hsub, map_sub, map_sum]; simp only [LinearMap.map_smul, hZ_bideriv, hrow_Z]
      simp only [smul_eq_mul, Pi.smul_apply, Pi.sub_apply, Finset.sum_apply]
      rw [mul_sub, Finset.mul_sum]
      exact congrArg₂ (· - ·) (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)
    have hmid : ∀ c : Fin n, rowSum i (fun r ↦ DLoc (ZLoc r c) (YLoc α β)) =
        (algebraMap K T (intSign ((cR β : ℤ) - (c : ℤ))) -
          algebraMap K T (intSign ((cL i : ℤ) - (c : ℤ)))) * YLoc i β * L α c := fun c ↦ by
      rw [hDY c, LinearMap.map_smul, map_sub, map_sum]
      simp only [LinearMap.map_smul, hrow_Z, show L i (cR β) = YLoc i β from rfl, hL_cL,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      ring
    have hlhs : DLoc (YLoc i j) (YLoc α β) =
        rowSum i (fun r ↦ DLoc (ZLoc r (cR j)) (YLoc α β)) -
          ∑ u : Fin k, YLoc u j * rowSum i (fun r ↦ DLoc (ZLoc r (cL u)) (YLoc α β)) := by
      have h := hder_row (evalRightDer DLoc (YLoc α β)) i j
      have hev : ∀ u : T, evalRightDer DLoc (YLoc α β) u = DLoc u (YLoc α β) := fun _ ↦ rfl
      simp only [hev] at h
      have hsub : (fun r ↦ DLoc (ZLoc r (cR j)) (YLoc α β) -
            ∑ u : Fin k, YLoc u j • DLoc (ZLoc r (cL u)) (YLoc α β)) =
          (fun r ↦ DLoc (ZLoc r (cR j)) (YLoc α β)) -
            ∑ u : Fin k, YLoc u j • fun r ↦ DLoc (ZLoc r (cL u)) (YLoc α β) := by
        ext r; simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply]
      rw [h, hsub, map_sub, map_sum]; simp only [LinearMap.map_smul, smul_eq_mul]
    have hsum_u : (∑ u : Fin k, YLoc u j * rowSum i (fun r ↦ DLoc (ZLoc r (cL u)) (YLoc α β))) =
        YLoc α j * ((algebraMap K T (intSign ((cR β : ℤ) - (cL α : ℤ))) -
          algebraMap K T (intSign ((cL i : ℤ) - (cL α : ℤ)))) * YLoc i β) := by
      have hterm : ∀ u : Fin k, YLoc u j * rowSum i (fun r ↦ DLoc (ZLoc r (cL u)) (YLoc α β)) =
          if α = u then YLoc u j * ((algebraMap K T (intSign ((cR β : ℤ) - (cL u : ℤ))) -
            algebraMap K T (intSign ((cL i : ℤ) - (cL u : ℤ)))) * YLoc i β) else 0 := fun u ↦ by
        rw [hmid (cL u), hL_cL α u]; split_ifs with h
        · rw [mul_one, mul_left_comm]
        · simp
      simp_rw [hterm]; rw [Finset.sum_ite_eq Finset.univ α]; simp
    rw [hlhs, hmid (cR j), show L α (cR j) = YLoc α j from rfl, hsum_u]
    have hcL_val : ∀ w : Fin k, ((cL w : ℕ) : ℤ) = (w : ℤ) := fun w ↦ by
      dsimp [cL]; rw [coe_stdPluckerEmb_val]
    have hcR_val : ∀ w : Fin (n - k), ((cR w : ℕ) : ℤ) = (k : ℤ) + (w : ℤ) :=
      fun w ↦ Nat.cast_add k w.1
    rw [hcR_val β, hcR_val j, hcL_val i, hcL_val α,
      show ((k : ℤ) + β - ((k : ℤ) + j)) = (β : ℤ) - (j : ℤ) by ring,
      intSign_of_neg (show ((i : ℤ) - ((k : ℤ) + j)) < 0 by have := i.2; omega),
      intSign_of_pos (show (0 : ℤ) < (k : ℤ) + β - α by have := α.2; omega),
      show ((i : ℤ) - (α : ℤ)) = -((α : ℤ) - (i : ℤ)) by ring, intSign_neg,
      grassmannianStdPolyBracket_X_X, map_mul, map_mul, map_mul]
    simp only [MvPolynomial.aeval_X, MvPolynomial.aeval_C]
    have hs : (algebraMap K T (intSign ((β : ℤ) - (j : ℤ))) - algebraMap K T (-1)) -
        (algebraMap K T 1 - algebraMap K T (-intSign ((α : ℤ) - (i : ℤ)))) =
        algebraMap K T 2 *
          algebraMap K T ((intSign ((β : ℤ) - (j : ℤ)) - intSign ((α : ℤ) - (i : ℤ))) / 2) := by
      rw [← map_sub, ← map_sub, ← map_sub, ← map_mul]
      exact congrArg (algebraMap K T) (by
        rw [mul_div_cancel₀ _ (two_ne_zero : (2 : K) ≠ 0)]; ring)
    change (algebraMap K T (intSign ((β : ℤ) - (j : ℤ))) - algebraMap K T (-1)) *
        YLoc i β * YLoc α j -
      YLoc α j * ((algebraMap K T 1 - algebraMap K T (-intSign ((α : ℤ) - (i : ℤ)))) * YLoc i β) =
      algebraMap K T 2 * (algebraMap K T
        ((intSign ((β : ℤ) - (j : ℤ)) - intSign ((α : ℤ) - (i : ℤ))) / 2) * YLoc i β * YLoc α j)
    linear_combination YLoc i β * YLoc α j * hs
  have hφ_all : ∀ f g : OpenCellPoly K k n,
      DLoc (φ f) (φ g) = φ (MvPolynomial.C 2 * grassmannianStdPolyBracket K k n f g) := by
    have hX : ∀ (x : Fin k × Fin (n - k)) (g : OpenCellPoly K k n),
        DLoc (φ (MvPolynomial.X x)) (φ g) =
          φ (MvPolynomial.C 2 * grassmannianStdPolyBracket K k n (MvPolynomial.X x) g) := by
      intro x g; induction g using MvPolynomial.induction_on with
      | C r =>
        rw [grassmannianStdPolyBracket_def, MvPolynomial.polyBiderivation_C_right, mul_zero,
          map_zero, show φ (MvPolynomial.C r) = algebraMap K T r from AlgHom.commutes φ r]
        exact (DLoc (φ (MvPolynomial.X x))).map_algebraMap r
      | add _ _ ih₁ ih₂ => simp only [map_add, mul_add, ih₁, ih₂]
      | mul_X _ y ih =>
        rw [map_mul, (DLoc (φ (MvPolynomial.X x))).leibniz, smul_eq_mul, smul_eq_mul, ih, hXX x y,
          grassmannianStdPolyBracket_def, MvPolynomial.polyBiderivation_mul_right,
          ← grassmannianStdPolyBracket_def]; simp only [mul_add, map_add, map_mul]; ring
    intro f g; induction f using MvPolynomial.induction_on with
    | C r =>
      rw [grassmannianStdPolyBracket_def, MvPolynomial.polyBiderivation_C_left, mul_zero, map_zero,
        show φ (MvPolynomial.C r) = algebraMap K T r from AlgHom.commutes φ r]
      exact (evalRightDer DLoc (φ g)).map_algebraMap r
    | add _ _ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, add_apply, mul_add, ih₁, ih₂]
    | mul_X f₁ x ih =>
      have hl := (evalRightDer DLoc (φ g)).leibniz (φ f₁) (φ (MvPolynomial.X x))
      change DLoc (φ f₁ * φ (MvPolynomial.X x)) (φ g) =
        φ f₁ * DLoc (φ (MvPolynomial.X x)) (φ g) + φ (MvPolynomial.X x) * DLoc (φ f₁) (φ g) at hl
      rw [map_mul, hl, ih, hX x g, grassmannianStdPolyBracket_def,
        MvPolynomial.polyBiderivation_mul_left, ← grassmannianStdPolyBracket_def]
      simp only [mul_add, map_add, map_mul]; ring
  let I := grassmannianClusterEmb hk hkn p.1 p.2; let J := grassmannianClusterEmb hk hkn q.1 q.2
  let l₁ := solidMinorSize k n p.1 p.2; let l₂ := solidMinorSize k n q.1 q.2
  let a : T := ι (Z.pluckerMinor I); let b : T := ι (Z.pluckerMinor J); let d : T := ι Δ₀
  have h_ab : DLoc a b = algebraMap K T (twoStdClusterOmega k n p q - (l₁ : ℤ) + (l₂ : ℤ) : ℤ) *
      a * b := by
    change twoRectLocDer K hkn.le (algebraMap _ T _) (algebraMap _ T _) = _
    rw [twoRectLocDer_algebraMap, twoRectColBideriv_clusterEmb hk hkn p q]
    simp only [a, b, ι, IsScalarTower.coe_toAlgHom', map_mul]; rfl
  have h_ad : DLoc a d = -(algebraMap K T (l₁ : ℤ) * d * a) := by
    change twoRectLocDer K hkn.le (algebraMap _ T _) (algebraMap _ T _) = _
    rw [twoRectLocDer_algebraMap, twoRectColBideriv_skew, twoRectColBideriv_stdPluckerEmb hk hkn p]
    simp only [d, a, l₁, ι, IsScalarTower.coe_toAlgHom', map_neg, map_mul, Int.cast_natCast]; rfl
  have h_db : DLoc d b = algebraMap K T (l₂ : ℤ) * d * b := by
    change twoRectLocDer K hkn.le (algebraMap _ T _) (algebraMap _ T _) = _
    rw [twoRectLocDer_algebraMap, twoRectColBideriv_stdPluckerEmb hk hkn q]
    simp only [d, b, l₂, ι, IsScalarTower.coe_toAlgHom', map_mul, Int.cast_natCast]; rfl
  have h_dd : DLoc d d = 0 := by
    change twoRectLocDer K hkn.le (algebraMap _ T _) (algebraMap _ T _) = 0
    rw [twoRectLocDer_algebraMap, twoRectColBideriv_self, map_zero]
  have hquot : DLoc (a * u₀) (b * u₀) =
      algebraMap K T (twoStdClusterOmega k n p q : ℤ) * (a * u₀) * (b * u₀) := by
    have h1 := derivation_mul_inv_of_mul_eq_one (DLoc (a * u₀)) hdu b
    have h2 := derivation_mul_inv_of_mul_eq_one (evalRightDer DLoc b) hdu a
    have h3 := derivation_mul_inv_of_mul_eq_one (evalRightDer DLoc d) hdu a
    have hev : ∀ v u : T, evalRightDer DLoc v u = DLoc u v := fun _ _ ↦ rfl
    simp only [hev, show ι Δ₀ = d from rfl] at h1 h2 h3
    rw [h_ab, h_db] at h2; rw [h_ad, h_dd, mul_zero, sub_zero] at h3
    rw [h1, h2, h3, show algebraMap K T (twoStdClusterOmega k n p q - (l₁ : ℤ) + (l₂ : ℤ) : ℤ) =
      algebraMap K T (twoStdClusterOmega k n p q : ℤ) - algebraMap K T (l₁ : ℤ) +
        algebraMap K T (l₂ : ℤ) by simp only [Int.cast_add, Int.cast_sub, map_add, map_sub]]
    have hd_u₀ : d * u₀ = 1 := hdu
    linear_combination (algebraMap K T (l₁ : ℤ) * a * b * u₀ ^ 2 -
      algebraMap K T (l₂ : ℤ) * a * b * u₀ ^ 2) * hd_u₀
  apply mul_left_cancel₀ (MvPolynomial.C_ne_zero.mpr (two_ne_zero : (2 : K) ≠ 0))
  apply hφ_inj
  rw [← hφ_all, hφ_cluster, hφ_cluster,
    show DLoc (ι (Z.pluckerMinor I) * u₀) (ι (Z.pluckerMinor J) * u₀) = _ from hquot]
  have h2 : (MvPolynomial.C (2 : K) : OpenCellPoly K k n) *
        MvPolynomial.C (stdClusterOmega K k n p q) =
      MvPolynomial.C (twoStdClusterOmega k n p q : K) := by
    rw [stdClusterOmega_apply, ← MvPolynomial.C_mul, mul_div_cancel₀ _ (two_ne_zero : (2 : K) ≠ 0)]
  rw [show MvPolynomial.C (2 : K) * (MvPolynomial.C (stdClusterOmega K k n p q) *
      initClusterPoly K hk hkn p.1 p.2 * initClusterPoly K hk hkn q.1 q.2) =
      (MvPolynomial.C (2 : K) * MvPolynomial.C (stdClusterOmega K k n p q)) *
      initClusterPoly K hk hkn p.1 p.2 * initClusterPoly K hk hkn q.1 q.2 by ring,
    h2, map_mul, map_mul, hφ_cluster, hφ_cluster]
  dsimp only [φ]; rw [MvPolynomial.aeval_C]

/-! ### Exchange-matrix orthogonality $\widetilde{B} \Omega_0 = [-I \mid 0]$ -/

private def extOmega (m a j a₂ j₂ : ℕ) : ℤ :=
  let l₁ := min a (m - j); let l₂ := min a₂ (m - j₂)
  intervalShift j (j + l₁) j₂ (j₂ + l₂) - intervalShift (a - l₁) a (a₂ - l₂) a₂

private lemma intervalShift_empty_left (x u₂ v₂ : ℕ) : intervalShift x x u₂ v₂ = 0 := by
  rw [intervalShift_def]; split_ifs <;> omega

private lemma extOmega_zero_row (m j a₂ j₂ : ℕ) : extOmega m 0 j a₂ j₂ = 0 := by
  simp [extOmega, intervalShift_empty_left]

private lemma extOmega_bound_col (m a a₂ j₂ : ℕ) : extOmega m a m a₂ j₂ = 0 := by
  simp [extOmega, intervalShift_empty_left]

private lemma extOmega_of_le {m a j a₂ j₂ : ℕ} (h : a ≤ m - j) :
    extOmega m a j a₂ j₂ = intervalShift j (j + a) j₂ (j₂ + min a₂ (m - j₂)) -
      intervalShift 0 a (a₂ - min a₂ (m - j₂)) a₂ := by
  dsimp [extOmega]; rw [Nat.min_eq_left h, Nat.sub_self]

private lemma extOmega_of_ge {m a j a₂ j₂ : ℕ} (hj : j ≤ m) (h : m - j ≤ a) :
    extOmega m a j a₂ j₂ = intervalShift j m j₂ (j₂ + min a₂ (m - j₂)) -
      intervalShift (a - (m - j)) a (a₂ - min a₂ (m - j₂)) a₂ := by
  dsimp [extOmega]; rw [Nat.min_eq_right h, Nat.add_sub_of_le hj]

private lemma intervalShift_succ_left {a b u₂ v₂ : ℕ} (hab : a < b) (hu₂ : u₂ < v₂) :
    intervalShift (a + 1) b u₂ v₂ - intervalShift a b u₂ v₂ =
      if a < u₂ ∧ b < v₂ ∧ b - a ≤ v₂ - u₂ then -1
      else if u₂ ≤ a ∧ a < v₂ ∧ v₂ < b ∧ v₂ - u₂ < b - a then -1
      else if v₂ ≤ a ∧ b - a ≤ v₂ - u₂ then 1 else 0 := by
  rw [intervalShift_def, intervalShift_def]; split_ifs <;> omega

private lemma intervalShift_second_diff {a b u₂ v₂ : ℕ} (hab : a < b) (hu₂ : u₂ < v₂) :
    (intervalShift (a + 1) (b + 1) u₂ v₂ - intervalShift a (b + 1) u₂ v₂) -
      (intervalShift (a + 1) b u₂ v₂ - intervalShift a b u₂ v₂) =
      if b - a = v₂ - u₂ then (if u₂ ≤ a then -1 else 1) else 0 := by
  rw [intervalShift_succ_left (by omega) hu₂, intervalShift_succ_left hab hu₂]; split_ifs <;> omega

private lemma intervalShift_stencil {x y u₂ v₂ : ℕ} (hx : 1 ≤ x) (hxy : x < y) (hu₂ : u₂ < v₂) :
    intervalShift (x - 1) y u₂ v₂ + intervalShift (x + 1) (y + 1) u₂ v₂ +
      intervalShift x (y - 1) u₂ v₂ -
      (intervalShift (x + 1) y u₂ v₂ + intervalShift (x - 1) (y - 1) u₂ v₂ +
        intervalShift x (y + 1) u₂ v₂) =
      if u₂ = x ∧ v₂ = y then -2 else 0 := by
  have h1 := intervalShift_second_diff hxy hu₂
  have h2 := intervalShift_second_diff (a := x - 1) (b := y - 1) (by omega) hu₂
  rw [show x - 1 + 1 = x by omega, show y - 1 + 1 = y by omega] at h2
  calc _ = (if y - x = v₂ - u₂ then if u₂ ≤ x then -1 else 1 else 0) -
        (if y - 1 - (x - 1) = v₂ - u₂ then if u₂ ≤ x - 1 then -1 else 1 else 0) := by
        linear_combination h1 - h2
    _ = _ := by split_ifs <;> omega

private lemma intervalShift_diag_row {a r₂ a₂ : ℕ} (ha : 1 ≤ a) (hra : r₂ < a₂) :
    intervalShift 0 (a + 1) r₂ a₂ + intervalShift 1 a r₂ a₂ -
      intervalShift 0 a r₂ a₂ - intervalShift 1 (a + 1) r₂ a₂ =
      if r₂ = 0 ∧ a₂ = a then 1 else if 1 ≤ r₂ ∧ a₂ - r₂ = a then -1 else 0 := by
  have h := intervalShift_second_diff (a := 0) (b := a) ha hra
  calc _ = -(if a - 0 = a₂ - r₂ then if r₂ ≤ 0 then -1 else 1 else 0) := by linear_combination -h
    _ = _ := by split_ifs <;> omega

private lemma intervalShift_diag_col {j m j₂ v₂ : ℕ} (hj : 1 ≤ j) (hjm : j < m)
    (hjv : j₂ < v₂) (hvm : v₂ ≤ m) :
    intervalShift (j - 1) m j₂ v₂ + intervalShift j (m - 1) j₂ v₂ -
      intervalShift (j - 1) (m - 1) j₂ v₂ - intervalShift j m j₂ v₂ =
      if v₂ = m ∧ j₂ = j then -1 else if v₂ < m ∧ v₂ - j₂ = m - j then 1 else 0 := by
  by_cases hj1 : j + 1 = m
  · subst hj1
    have h1 := intervalShift_succ_left (a := j - 1) (b := j) (by omega) hjv
    have h2 := intervalShift_succ_left (a := j - 1) (b := j + 1) (by omega) hjv
    rw [show j - 1 + 1 = j by omega] at h1 h2; rw [show j + 1 - 1 = j by omega]
    calc _ = (intervalShift j j j₂ v₂ - intervalShift (j - 1) j j₂ v₂) -
          (intervalShift j (j + 1) j₂ v₂ - intervalShift (j - 1) (j + 1) j₂ v₂) := by ring
      _ = _ := by rw [h1, h2]; split_ifs <;> omega
  · have h := intervalShift_second_diff (a := j - 1) (b := m - 1) (by omega) hjv
    rw [show j - 1 + 1 = j by omega, show m - 1 + 1 = m by omega] at h
    calc _ = -(if m - 1 - (j - 1) = v₂ - j₂ then if j₂ ≤ j - 1 then -1 else 1 else 0) := by
          linear_combination -h
      _ = _ := by split_ifs <;> omega

private lemma extOmega_stencil {m a j a₂ j₂ : ℕ} (ha : 1 ≤ a) (hj : 1 ≤ j) (hjm : j < m)
    (ha₂ : 1 ≤ a₂) (hj₂ : j₂ < m) :
    (extOmega m (a + 1) (j - 1) a₂ j₂ + extOmega m a (j + 1) a₂ j₂ +
        extOmega m (a - 1) j a₂ j₂) -
      (extOmega m (a - 1) (j + 1) a₂ j₂ + extOmega m a (j - 1) a₂ j₂ +
        extOmega m (a + 1) j a₂ j₂) =
      if a₂ = a ∧ j₂ = j then -2 else 0 := by
  set l₂ := min a₂ (m - j₂)
  have hl₂_le : l₂ ≤ a₂ ∧ l₂ ≤ m - j₂ := ⟨min_le_left _ _, min_le_right _ _⟩
  have hl₂_eq : l₂ = a₂ ∨ l₂ = m - j₂ := min_choice a₂ (m - j₂)
  have hl₂_pos : 1 ≤ l₂ := by rcases hl₂_eq with h | h <;> omega
  rcases lt_trichotomy a (m - j) with hab | hab | hab
  · rw [extOmega_of_le (by omega), extOmega_of_le (by omega), extOmega_of_le (by omega),
      extOmega_of_le (by omega), extOmega_of_le (by omega), extOmega_of_le (by omega),
      show j - 1 + (a + 1) = j + a by omega, show j + 1 + a = j + a + 1 by omega,
      show j + (a - 1) = j + a - 1 by omega, show j + 1 + (a - 1) = j + a by omega,
      show j - 1 + a = j + a - 1 by omega, show j + (a + 1) = j + a + 1 by omega]
    have hst := intervalShift_stencil hj (show j < j + a by omega) (show j₂ < j₂ + l₂ by omega)
    calc _ = if j₂ = j ∧ j₂ + l₂ = j + a then -2 else 0 := by linear_combination hst
      _ = _ := by
        congr 1; exact propext ⟨fun ⟨h₁, h₂⟩ ↦ ⟨by rcases hl₂_eq with h | h <;> omega, h₁⟩,
          fun ⟨h₁, h₂⟩ ↦ ⟨h₂, by subst h₁ h₂; dsimp [l₂]; omega⟩⟩
  · rw [extOmega_of_le (by omega), extOmega_of_ge (by omega) (by omega),
      extOmega_of_le (by omega), extOmega_of_ge (by omega) (by omega),
      extOmega_of_le (by omega), extOmega_of_ge (by omega) (by omega),
      show j - 1 + (a + 1) = m by omega, show a - (m - (j + 1)) = 1 by omega,
      show j + (a - 1) = m - 1 by omega, show a - 1 - (m - (j + 1)) = 0 by omega,
      show j - 1 + a = m - 1 by omega, show a + 1 - (m - j) = 1 by omega]
    have hdc := intervalShift_diag_col hj hjm (show j₂ < j₂ + l₂ by omega) (by omega)
    have hdr := intervalShift_diag_row ha (show a₂ - l₂ < a₂ by omega)
    calc _ = (if j₂ + l₂ = m ∧ j₂ = j then -1 else if j₂ + l₂ < m ∧ j₂ + l₂ - j₂ = m - j then 1
          else 0) - (if a₂ - l₂ = 0 ∧ a₂ = a then 1
          else if 1 ≤ a₂ - l₂ ∧ a₂ - (a₂ - l₂) = a then -1 else 0) := by
          linear_combination hdc - hdr
      _ = _ := by rcases hl₂_eq with h | h <;> split_ifs <;> omega
  · set r := a - (m - j); have hr_pos : 1 ≤ r := by omega
    rw [extOmega_of_ge (by omega) (by omega), extOmega_of_ge (by omega) (by omega),
      extOmega_of_ge (by omega) (by omega), extOmega_of_ge (by omega) (by omega),
      extOmega_of_ge (by omega) (by omega), extOmega_of_ge (by omega) (by omega),
      show a + 1 - (m - (j - 1)) = r by omega,
      show a - (m - (j + 1)) = r + 1 by omega,
      show a - 1 - (m - j) = r - 1 by omega,
      show a - 1 - (m - (j + 1)) = r by omega,
      show a - (m - (j - 1)) = r - 1 by omega,
      show a + 1 - (m - j) = r + 1 by omega]
    have hst := intervalShift_stencil hr_pos (show r < a by omega) (show a₂ - l₂ < a₂ by omega)
    calc _ = if a₂ - l₂ = r ∧ a₂ = a then -2 else 0 := by linear_combination hst
      _ = _ := by
        congr 1; exact propext ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₂, by rcases hl₂_eq with h | h <;> omega⟩,
          fun ⟨h₁, h₂⟩ ↦ ⟨by subst h₁ h₂; dsimp [l₂, r]; omega, h₁⟩⟩

/-- Exact integer matrix product $\widetilde{B} (2 \Omega_0) = [-2 I \mid 0]$ on mutable rows
`u : MutableGridIndex k n` and all grid columns `q : Fin k × Fin (n - k)`. -/
theorem grassmannianExchangeMatrix_mul_twoStdClusterOmega {k n : ℕ} (_hk : 1 ≤ k) (_hkn : k < n)
    (u : MutableGridIndex k n) (q : Fin k × Fin (n - k)) :
    (grassmannianExchangeMatrix k n * twoStdClusterOmega k n) u q =
      if q = u.1 then -2 else 0 := by
  rw [Matrix.mul_apply]
  have hsum := sum_grassmannianExchangeMatrix_zsmul u (fun v ↦ twoStdClusterOmega k n v q)
  simp only [smul_eq_mul] at hsum; rw [hsum]
  let m := n - k; let a := u.1.1.1 + 1; let j := u.1.2.1; let a₂ := q.1.1 + 1; let j₂ := q.2.1
  have hu := isMutableGridVertex_iff.mp u.2
  have ha_pos : 1 ≤ a := by dsimp [a]; omega
  have hj_pos : 1 ≤ j := hu.2; have hj_lt : j < m := u.1.2.2; have hj₂_lt : j₂ < m := q.2.2
  have hext : ∀ v : Fin k × Fin (n - k),
      twoStdClusterOmega k n v q = extOmega m (v.1.1 + 1) v.2.1 a₂ j₂ := fun v ↦ by
    rw [twoStdClusterOmega_apply, solidMinorSize_def, solidMinorSize_def]; rfl
  have h_j1 : (if hj : u.1.2.1 + 1 < n - k then
      twoStdClusterOmega k n (u.1.1, ⟨u.1.2.1 + 1, hj⟩) q else 0) =
      extOmega m a (j + 1) a₂ j₂ := by
    split_ifs with hj; · exact hext _
    rw [show j + 1 = m by dsimp [j, m]; omega, extOmega_bound_col]
  have h_i1 : (if hi : 0 < u.1.1.1 then
      twoStdClusterOmega k n (⟨u.1.1.1 - 1, by omega⟩, u.1.2) q else 0) =
      extOmega m (a - 1) j a₂ j₂ := by
    split_ifs with hi; · rw [hext]; congr 2; dsimp [a]; omega
    rw [show a - 1 = 0 by dsimp [a]; omega, extOmega_zero_row]
  have h_ij : (if hij : 0 < u.1.1.1 ∧ u.1.2.1 + 1 < n - k then
      twoStdClusterOmega k n (⟨u.1.1.1 - 1, by omega⟩, ⟨u.1.2.1 + 1, hij.2⟩) q else 0) =
      extOmega m (a - 1) (j + 1) a₂ j₂ := by
    split_ifs with hij; · rw [hext]; congr 2; dsimp [a]; omega
    by_cases hi : 0 < u.1.1.1
    · rw [show j + 1 = m by dsimp [j, m]; omega, extOmega_bound_col]
    · rw [show a - 1 = 0 by dsimp [a]; omega, extOmega_zero_row]
  rw [h_j1, h_i1, h_ij]; simp only [hext]
  have hst := extOmega_stencil ha_pos hj_pos hj_lt (show 1 ≤ a₂ by dsimp [a₂]; omega) hj₂_lt
  simpa only [show (q = u.1) ↔ (a₂ = a ∧ j₂ = j) by
    rw [Prod.ext_iff, Fin.ext_iff, Fin.ext_iff]; dsimp [a₂, a, j₂, j]; omega] using hst

/-- Field-valued exchange-matrix orthogonality $\widetilde{B} \Omega_0 = [-I \mid 0]$ over any
field of characteristic zero. -/
theorem grassmannianExchangeMatrix_mul_stdClusterOmega (K : Type*) [Field K] [CharZero K]
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (u : MutableGridIndex k n) (q : Fin k × Fin (n - k)) :
    ((grassmannianExchangeMatrix k n).map (Int.cast : ℤ → K) * stdClusterOmega K k n) u q =
      if q = u.1 then -1 else 0 := by
  have h := congrArg (fun m : ℤ ↦ (m : K) / 2)
    (grassmannianExchangeMatrix_mul_twoStdClusterOmega hk hkn u q)
  rw [Matrix.mul_apply] at h ⊢; simp only [Matrix.map_apply, stdClusterOmega_apply]
  calc
    (∑ v : Fin k × Fin (n - k),
        (grassmannianExchangeMatrix k n u v : K) * ((twoStdClusterOmega k n v q : K) / 2)) =
      ((∑ v : Fin k × Fin (n - k),
        grassmannianExchangeMatrix k n u v * twoStdClusterOmega k n v q : ℤ) : K) / 2 := by
      rw [Int.cast_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
    _ = if q = u.1 then -1 else 0 := by
      rw [h]; split_ifs
      · push_cast; exact (div_eq_iff (two_ne_zero : (2 : K) ≠ 0)).mpr (by ring)
      · simp

end Papers.arxiv_0909_0361
