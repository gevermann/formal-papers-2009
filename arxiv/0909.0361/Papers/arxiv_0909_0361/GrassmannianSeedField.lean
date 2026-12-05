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

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Papers.arxiv_0909_0361.GrassmannianSeedMinors

import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Birational Equivalence and Rational Field Generation for the Grassmannian Cluster Seed

This module establishes Laplace-expansion inversion of the contiguous solid boundary minors on the
open Schubert cell $G_k^0(n)$ for $1 \le k < n$, constructing the explicit birational $K$-algebra
automorphism of `GrassmannianRatField K k n` sending each affine coordinate $y_{ij}$ to the
initial cluster Plücker ratio $x(i, j) / x_{[k]}$ and proving that the initial cluster variables
generate the ambient rational function field over $K$, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-0909.0361».gridRank`,
  `Papers.«arxiv-0909.0361».solidMinorRemainder`,
  `Papers.«arxiv-0909.0361».invClusterRat`: lexicographic grid rank, bottom-row Laplace remainder,
  and well-founded recursive rational inversion formula expressing $y_{ij}$ in terms of initial
  cluster variables.
- `Papers.«arxiv-0909.0361».clusterPolyEnd`,
  `Papers.«arxiv-0909.0361».clusterPolyEnd_injective`,
  `Papers.«arxiv-0909.0361».clusterRatForward`,
  `Papers.«arxiv-0909.0361».clusterRatInverse`,
  `Papers.«arxiv-0909.0361».grassmannianClusterFieldEquiv`,
  `Papers.«arxiv-0909.0361».grassmannianClusterFieldEquiv_algebraMap_X`: injective polynomial
  seed endomorphism and mutually inverse $K$-algebra automorphisms of `GrassmannianRatField K k n`.
- `Papers.«arxiv-0909.0361».adjoin_initClusterPoly_eq_top`,
  `Papers.«arxiv-0909.0361».algebraMap_X_mem_adjoin_initClusterPoly`: rational function field
  generation by the initial cluster variables $\{x(i, j) / x_{[k]}\}$.

## Source correspondence

- `poisongrass2.tex`:
  - Section 4.2, Eq. (4.3):
    `Papers.«arxiv-0909.0361».gridRank`,
    `Papers.«arxiv-0909.0361».solidMinorRemainder`,
    `Papers.«arxiv-0909.0361».invClusterRat`,
    `Papers.«arxiv-0909.0361».clusterPolyEnd`,
    `Papers.«arxiv-0909.0361».clusterPolyEnd_injective`,
    `Papers.«arxiv-0909.0361».clusterRatForward`,
    `Papers.«arxiv-0909.0361».clusterRatInverse`,
    `Papers.«arxiv-0909.0361».grassmannianClusterFieldEquiv`,
    `Papers.«arxiv-0909.0361».grassmannianClusterFieldEquiv_algebraMap_X`,
    `Papers.«arxiv-0909.0361».adjoin_initClusterPoly_eq_top`,
    `Papers.«arxiv-0909.0361».algebraMap_X_mem_adjoin_initClusterPoly`.
-/

public section

namespace Papers.arxiv_0909_0361

/-! ### Laplace cofactor inversion and rational field generation -/

section FieldGeneration

/-- Lexicographic rank on `Fin k × Fin (n - k)` used for well-founded recursion in
`invClusterRat`. -/
def gridRank (k n : ℕ) (p : Fin k × Fin (n - k)) : ℕ :=
  p.1.1 * (n - k) + (n - k - 1 - p.2.1)

/-- Definitional equation for `gridRank`. -/
theorem gridRank_def (k n : ℕ) (p : Fin k × Fin (n - k)) :
    gridRank k n p = p.1.1 * (n - k) + (n - k - 1 - p.2.1) := by
  rfl

/-- Laplace-expansion remainder of `solidBoundaryMinor Y i j` along the bottom row away from
column $0$. -/
def solidMinorRemainder {R : Type*} [CommRing R] {k n : ℕ}
    (Y : Matrix (Fin k) (Fin (n - k)) R) (i : Fin k) (j : Fin (n - k))
    (hl : 2 ≤ solidMinorSize k n i j) : R :=
  let l := solidMinorSize k n i j
  let m := l - 1
  let e : Fin (m + 1) ≃ Fin l := finCongr (by dsimp [m, l]; omega)
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) R := (solidBoundarySubmatrix Y i j).submatrix e e
  ∑ v : Fin m,
    (-1) ^ (m + (v.1 + 1)) * A (Fin.last m) v.succ *
      (A.submatrix Fin.castSucc v.succ.succAbove).det

/-- Definitional equation for `solidMinorRemainder`. -/
theorem solidMinorRemainder_def {R : Type*} [CommRing R] {k n : ℕ}
    (Y : Matrix (Fin k) (Fin (n - k)) R) (i : Fin k) (j : Fin (n - k))
    (hl : 2 ≤ solidMinorSize k n i j) :
    solidMinorRemainder Y i j hl =
      let l := solidMinorSize k n i j
      let m := l - 1
      let e : Fin (m + 1) ≃ Fin l := finCongr (by dsimp [m, l]; omega)
      let A : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
        (solidBoundarySubmatrix Y i j).submatrix e e
      ∑ v : Fin m,
        (-1) ^ (m + (v.1 + 1)) * A (Fin.last m) v.succ *
          (A.submatrix Fin.castSucc v.succ.succAbove).det := by
  rfl

private theorem solidBoundaryMinor_eq_bottomLeft_add {R : Type*} [CommRing R] {k n : ℕ}
    (Y : Matrix (Fin k) (Fin (n - k)) R) (i : Fin k) (j : Fin (n - k))
    (hl : 2 ≤ solidMinorSize k n i j) :
    solidBoundaryMinor Y i j =
      (-1) ^ (solidMinorSize k n i j - 1) * Y i j *
        solidBoundaryMinor Y
          ⟨i.1 - 1, by omega⟩
          ⟨j.1 + 1, by have := solidMinorSize_le_col i j; omega⟩ +
      solidMinorRemainder Y i j hl := by
  let l := solidMinorSize k n i j
  let m := l - 1
  let e : Fin (m + 1) ≃ Fin l := finCongr (by dsimp [m, l]; omega)
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) R := (solidBoundarySubmatrix Y i j).submatrix e e
  have hdet : solidBoundaryMinor Y i j = A.det := by
    rw [solidBoundaryMinor_def]
    exact (Matrix.det_submatrix_equiv_self e (solidBoundarySubmatrix Y i j)).symm
  rw [hdet, Matrix.det_succ_row A (Fin.last m), Fin.sum_univ_succ]
  have hsucc : (Fin.last m).succAbove = Fin.castSucc := Fin.succAbove_last
  refine congrArg₂ (· + ·) ?_ ?_
  · have hA0 : A (Fin.last m) 0 = Y i j := by
      change (solidBoundarySubmatrix Y i j) (e (Fin.last m)) (e 0) = Y i j
      rw [solidBoundarySubmatrix_apply]
      have hli : l ≤ i.1 + 1 := solidMinorSize_le_row i j
      have he_last : (e (Fin.last m)).1 = m := rfl
      have he_zero : (e 0).1 = 0 := rfl
      exact congrArg₂ Y
        (Fin.ext (by
          change i.1 + 1 - solidMinorSize k n i j + (e (Fin.last m)).1 = i.1
          rw [he_last]; dsimp [m, l] at *; omega))
        (Fin.ext (by
          change j.1 + (e 0).1 = j.1
          rw [he_zero, add_zero]))
    let i' : Fin k := ⟨i.1 - 1, by omega⟩
    let j' : Fin (n - k) := ⟨j.1 + 1, by have := solidMinorSize_le_col i j; omega⟩
    have hl' : solidMinorSize k n i' j' = m := by
      have hl_val : 2 ≤ min (i.1 + 1) (n - k - j.1) := by rwa [solidMinorSize_def] at hl
      rw [solidMinorSize_def]
      dsimp [i', j', m, l]
      rw [solidMinorSize_def]
      omega
    let e' : Fin m ≃ Fin (solidMinorSize k n i' j') := finCongr hl'.symm
    have hsub : A.submatrix (Fin.last m).succAbove (Fin.succAbove 0) =
        (solidBoundarySubmatrix Y i' j').submatrix e' e' := by
      ext u v
      rw [hsucc, Fin.succAbove_zero]
      change (solidBoundarySubmatrix Y i j) (e u.castSucc) (e v.succ) =
        (solidBoundarySubmatrix Y i' j') (e' u) (e' v)
      rw [solidBoundarySubmatrix_apply, solidBoundarySubmatrix_apply]
      have hli : l ≤ i.1 + 1 := solidMinorSize_le_row i j
      have heu : (e u.castSucc).1 = u.1 := rfl
      have hev : (e v.succ).1 = v.1 + 1 := rfl
      have heu' : (e' u).1 = u.1 := rfl
      have hev' : (e' v).1 = v.1 := rfl
      exact congrArg₂ Y
        (Fin.ext (by
          change i.1 + 1 - l + (e u.castSucc).1 = i'.1 + 1 - solidMinorSize k n i' j' + (e' u).1
          rw [heu, heu', hl']
          dsimp [i', m, l] at *; omega))
        (Fin.ext (by
          change j.1 + (e v.succ).1 = j'.1 + (e' v).1
          rw [hev, hev']
          dsimp [j']; omega))
    rw [hA0, hsub, Matrix.det_submatrix_equiv_self e', ← solidBoundaryMinor_def]
    simp only [Fin.val_last, Fin.val_zero, add_zero]
    rfl
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [hsucc]
    rfl

private theorem solidMinorRemainder_map {R S : Type*} [CommRing R] [CommRing S] {k n : ℕ}
    (Y : Matrix (Fin k) (Fin (n - k)) R) (i : Fin k) (j : Fin (n - k))
    (hl : 2 ≤ solidMinorSize k n i j) (φ : R →+* S) :
    solidMinorRemainder (Y.map φ) i j hl = φ (solidMinorRemainder Y i j hl) := by
  have hsub : solidBoundarySubmatrix (Y.map φ) i j = (solidBoundarySubmatrix Y i j).map φ := by
    ext u v; simp
  dsimp [solidMinorRemainder]
  rw [hsub, map_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [map_mul, map_mul, map_pow, map_neg, map_one, RingHom.map_det]
  rfl

private theorem solidMinorRemainder_congr {R : Type*} [CommRing R] {k n : ℕ}
    {Y₁ Y₂ : Matrix (Fin k) (Fin (n - k)) R} {i : Fin k} {j : Fin (n - k)}
    (hl : 2 ≤ solidMinorSize k n i j)
    (h : ∀ p : Fin k × Fin (n - k), gridRank k n p < gridRank k n (i, j) →
      Y₁ p.1 p.2 = Y₂ p.1 p.2) :
    solidMinorRemainder Y₁ i j hl = solidMinorRemainder Y₂ i j hl := by
  let l := solidMinorSize k n i j
  let m := l - 1
  let e : Fin (m + 1) ≃ Fin l := finCongr (by dsimp [m, l]; omega)
  let A : Matrix (Fin k) (Fin (n - k)) R → Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    fun M ↦ (solidBoundarySubmatrix M i j).submatrix e e
  change (∑ v : Fin m, (-1) ^ (m + (v.1 + 1)) * A Y₁ (Fin.last m) v.succ *
      ((A Y₁).submatrix Fin.castSucc v.succ.succAbove).det) =
    ∑ v : Fin m, (-1) ^ (m + (v.1 + 1)) * A Y₂ (Fin.last m) v.succ *
      ((A Y₂).submatrix Fin.castSucc v.succ.succAbove).det
  have hli : l ≤ i.1 + 1 := solidMinorSize_le_row i j
  have hlj : l ≤ n - k - j.1 := solidMinorSize_le_col i j
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hrow_entry : A Y₁ (Fin.last m) v.succ = A Y₂ (Fin.last m) v.succ := by
    change (solidBoundarySubmatrix Y₁ i j) (e (Fin.last m)) (e v.succ) =
      (solidBoundarySubmatrix Y₂ i j) (e (Fin.last m)) (e v.succ)
    rw [solidBoundarySubmatrix_apply, solidBoundarySubmatrix_apply]
    apply h ⟨_, _⟩
    dsimp [gridRank]
    have hv := v.2
    have hfl : (e (Fin.last m)).1 = m := rfl
    have hfs : (e v.succ).1 = v.1 + 1 := rfl
    have hrow_eq : i.1 + 1 - l + (e (Fin.last m)).1 = i.1 := by rw [hfl]; dsimp [m]; omega
    have hcol_gt : j.1 < j.1 + (e v.succ).1 := by rw [hfs]; omega
    have hcol_lt : j.1 + (e v.succ).1 < n - k := by rw [hfs]; dsimp [m] at hv; omega
    change (i.1 + 1 - l + (e (Fin.last m)).1) * (n - k) +
        (n - k - 1 - (j.1 + (e v.succ).1)) <
      i.1 * (n - k) + (n - k - 1 - j.1)
    rw [hrow_eq]
    omega
  have hsub_eq :
      (A Y₁).submatrix Fin.castSucc v.succ.succAbove =
        (A Y₂).submatrix Fin.castSucc v.succ.succAbove := by
    ext u w
    change (solidBoundarySubmatrix Y₁ i j) (e u.castSucc) (e (v.succ.succAbove w)) =
      (solidBoundarySubmatrix Y₂ i j) (e u.castSucc) (e (v.succ.succAbove w))
    rw [solidBoundarySubmatrix_apply, solidBoundarySubmatrix_apply]
    apply h ⟨_, _⟩
    dsimp [gridRank]
    have hu := u.2
    have hfc : (e u.castSucc).1 = u.1 := rfl
    have hrow : i.1 + 1 - l + (e u.castSucc).1 < i.1 := by rw [hfc]; dsimp [m] at hu; omega
    have hcol_lt : j.1 + (e (v.succ.succAbove w)).1 < n - k := by
      have hw := (e (v.succ.succAbove w)).2; omega
    have hmul : (i.1 + 1 - l + (e u.castSucc).1 + 1) * (n - k) ≤ i.1 * (n - k) :=
      Nat.mul_le_mul_right (n - k) hrow
    rw [Nat.succ_mul] at hmul
    change (i.1 + 1 - l + (e u.castSucc).1) * (n - k) +
        (n - k - 1 - (j.1 + (e (v.succ.succAbove w)).1)) <
      i.1 * (n - k) + (n - k - 1 - j.1)
    have hdiff : n - k - 1 - (j.1 + (e (v.succ.succAbove w)).1) < n - k := by omega
    omega
  rw [hrow_entry, hsub_eq]

/-- Recursive inversion formula expressing the coordinate $y_{ij}$ in terms of the initial cluster
polynomials $x(r, c) / x_{[k]}$ inside `GrassmannianRatField K k n`. -/
noncomputable def invClusterRat (K : Type*) [Field K] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (p : Fin k × Fin (n - k)) :
    GrassmannianRatField K k n :=
  let i := p.1
  let j := p.2
  let l := solidMinorSize k n i j
  let s : GrassmannianRatField K k n := (-1) ^ ((k - 1 - i.1) * l)
  let Z : GrassmannianRatField K k n :=
    algebraMap (OpenCellPoly K k n) _ (MvPolynomial.X (i, j))
  if hl : 2 ≤ l then
    let i' : Fin k := ⟨i.1 - 1, by omega⟩
    let j' : Fin (n - k) := ⟨j.1 + 1, by have := solidMinorSize_le_col i j; omega⟩
    let W : Matrix (Fin k) (Fin (n - k)) (GrassmannianRatField K k n) :=
      Matrix.of fun r c ↦
        if h : gridRank k n (r, c) < gridRank k n (i, j) then
          invClusterRat K hk hkn (r, c)
        else 0
    let s' : GrassmannianRatField K k n := (-1) ^ ((k - 1 - i'.1) * (l - 1))
    let Z' : GrassmannianRatField K k n :=
      algebraMap (OpenCellPoly K k n) _ (MvPolynomial.X (i', j'))
    (s * Z - solidMinorRemainder W i j hl) / ((-1) ^ (l - 1) * (s' * Z'))
  else
    s * Z
termination_by gridRank k n p
decreasing_by exact h

/-- Recursive branch of `invClusterRat` when `2 ≤ solidMinorSize k n i j`. -/
theorem invClusterRat_of_le (K : Type*) [Field K] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (i : Fin k) (j : Fin (n - k))
    (hl : 2 ≤ solidMinorSize k n i j) :
    invClusterRat K hk hkn (i, j) =
      let l := solidMinorSize k n i j
      let i' : Fin k := ⟨i.1 - 1, by omega⟩
      let j' : Fin (n - k) := ⟨j.1 + 1, by have := solidMinorSize_le_col i j; omega⟩
      let W : Matrix (Fin k) (Fin (n - k)) (GrassmannianRatField K k n) :=
        Matrix.of fun r c ↦
          if gridRank k n (r, c) < gridRank k n (i, j) then
            invClusterRat K hk hkn (r, c)
          else 0
      ((-1 : GrassmannianRatField K k n) ^ ((k - 1 - i.1) * l) *
          algebraMap (OpenCellPoly K k n) _ (MvPolynomial.X (i, j)) -
        solidMinorRemainder W i j hl) /
        ((-1) ^ (l - 1) * ((-1) ^ ((k - 1 - i'.1) * (l - 1)) *
          algebraMap (OpenCellPoly K k n) _ (MvPolynomial.X (i', j')))) := by
  rw [invClusterRat]
  dsimp only
  simp [hl]

/-- Base branch of `invClusterRat` when `¬ 2 ≤ solidMinorSize k n i j`. -/
theorem invClusterRat_of_lt (K : Type*) [Field K] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (i : Fin k) (j : Fin (n - k))
    (hl : ¬ 2 ≤ solidMinorSize k n i j) :
    invClusterRat K hk hkn (i, j) =
      (-1 : GrassmannianRatField K k n) ^ ((k - 1 - i.1) * solidMinorSize k n i j) *
        algebraMap (OpenCellPoly K k n) _ (MvPolynomial.X (i, j)) := by
  rw [invClusterRat]
  dsimp only
  exact dite_eq_right_iff.mpr fun h ↦ absurd h hl

private theorem sign_mul_solidBoundaryMinor_invClusterRat (K : Type*) [Field K] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (p : Fin k × Fin (n - k)) :
    ((-1 : GrassmannianRatField K k n) ^ ((k - 1 - p.1.1) * solidMinorSize k n p.1 p.2)) *
        solidBoundaryMinor (Matrix.of fun r c ↦ invClusterRat K hk hkn (r, c)) p.1 p.2 =
      algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n) (MvPolynomial.X p) := by
  have hmain : ∀ m : ℕ, ∀ q : Fin k × Fin (n - k), gridRank k n q = m →
      ((-1 : GrassmannianRatField K k n) ^ ((k - 1 - q.1.1) * solidMinorSize k n q.1 q.2)) *
          solidBoundaryMinor (Matrix.of fun r c ↦ invClusterRat K hk hkn (r, c)) q.1 q.2 =
        algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n) (MvPolynomial.X q) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rintro ⟨i, j⟩ rfl
      let fullW : Matrix (Fin k) (Fin (n - k)) (GrassmannianRatField K k n) :=
        Matrix.of fun r c ↦ invClusterRat K hk hkn (r, c)
      let l := solidMinorSize k n i j
      have hl1 : 1 ≤ l := one_le_solidMinorSize i j
      by_cases hl : 2 ≤ l
      · have hli : l ≤ i.1 + 1 := solidMinorSize_le_row i j
        have hlj : l ≤ n - k - j.1 := solidMinorSize_le_col i j
        let i' : Fin k := ⟨i.1 - 1, by omega⟩
        let j' : Fin (n - k) := ⟨j.1 + 1, by omega⟩
        have hl' : solidMinorSize k n i' j' = l - 1 := by
          dsimp [l] at hl hli hlj
          rw [solidMinorSize_def]
          dsimp [i', j', l]
          rw [solidMinorSize_def] at hl hli hlj ⊢
          omega
        have hlt' : gridRank k n (i', j') < gridRank k n (i, j) := by
          dsimp [gridRank, i', j']
          have hi1 : 1 ≤ i.1 := by omega
          have hj := j.2
          have hle1 : n - k - 1 - (j.1 + 1) < n - k - 1 - j.1 := by omega
          have hle_mul : (i.1 - 1) * (n - k) ≤ i.1 * (n - k) :=
            Nat.mul_le_mul_right _ (Nat.sub_le _ _)
          omega
        have ih' := ih _ hlt' (i', j') rfl
        rw [hl'] at ih'
        have hs'_sq : ((-1 : GrassmannianRatField K k n) ^ ((k - 1 - i'.1) * (l - 1))) *
            ((-1 : GrassmannianRatField K k n) ^ ((k - 1 - i'.1) * (l - 1))) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
        have hminor' : solidBoundaryMinor fullW i' j' =
            ((-1 : GrassmannianRatField K k n) ^ ((k - 1 - i'.1) * (l - 1))) *
              algebraMap (OpenCellPoly K k n) _ (MvPolynomial.X (i', j')) := by
          calc solidBoundaryMinor fullW i' j'
              = 1 * solidBoundaryMinor fullW i' j' := (one_mul _).symm
            _ = ((-1) ^ ((k - 1 - i'.1) * (l - 1)) * (-1) ^ ((k - 1 - i'.1) * (l - 1))) *
                  solidBoundaryMinor fullW i' j' := by rw [hs'_sq]
            _ = (-1) ^ ((k - 1 - i'.1) * (l - 1)) *
                  ((-1) ^ ((k - 1 - i'.1) * (l - 1)) * solidBoundaryMinor fullW i' j') := by
                ring
            _ = (-1) ^ ((k - 1 - i'.1) * (l - 1)) *
                  algebraMap (OpenCellPoly K k n) _ (MvPolynomial.X (i', j')) := by rw [ih']
        rw [solidBoundaryMinor_eq_bottomLeft_add fullW i j hl]
        change (-1) ^ ((k - 1 - i.1) * l) *
          ((-1) ^ (l - 1) * invClusterRat K hk hkn (i, j) * solidBoundaryMinor fullW i' j' +
            solidMinorRemainder fullW i j hl) = _
        rw [invClusterRat_of_le K hk hkn i j hl]
        dsimp only
        have hrem : solidMinorRemainder
            (Matrix.of fun r c ↦
              if gridRank k n (r, c) < gridRank k n (i, j) then
                invClusterRat K hk hkn (r, c)
              else 0) i j hl = solidMinorRemainder fullW i j hl := by
          apply solidMinorRemainder_congr hl
          intro q hq
          simp [fullW, hq]
        rw [hrem, hminor']
        have hXne : (algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n)
            (MvPolynomial.X (i', j'))) ≠ 0 := by
          intro h0
          exact MvPolynomial.X_ne_zero (i', j')
            ((IsFractionRing.injective (OpenCellPoly K k n) (GrassmannianRatField K k n))
              (h0.trans (map_zero _).symm))
        have hneg1 : (-1 : GrassmannianRatField K k n) ≠ 0 := neg_ne_zero.mpr one_ne_zero
        have hden_ne : ((-1 : GrassmannianRatField K k n) ^ (l - 1) *
            ((-1) ^ ((k - 1 - i'.1) * (l - 1)) *
              algebraMap (OpenCellPoly K k n) _ (MvPolynomial.X (i', j')))) ≠ 0 :=
          mul_ne_zero (pow_ne_zero _ hneg1) (mul_ne_zero (pow_ne_zero _ hneg1) hXne)
        have hdiv : ((-1 : GrassmannianRatField K k n) ^ (l - 1) *
            (((-1) ^ ((k - 1 - i.1) * l) *
                algebraMap (OpenCellPoly K k n) _ (MvPolynomial.X (i, j)) -
              solidMinorRemainder fullW i j hl) /
              ((-1) ^ (l - 1) * ((-1) ^ ((k - 1 - i'.1) * (l - 1)) *
                algebraMap (OpenCellPoly K k n) _ (MvPolynomial.X (i', j'))))) *
            ((-1) ^ ((k - 1 - i'.1) * (l - 1)) *
              algebraMap (OpenCellPoly K k n) _ (MvPolynomial.X (i', j')))) =
            (-1) ^ ((k - 1 - i.1) * l) *
              algebraMap (OpenCellPoly K k n) _ (MvPolynomial.X (i, j)) -
            solidMinorRemainder fullW i j hl := by
          rw [mul_comm ((-1 : GrassmannianRatField K k n) ^ (l - 1)), mul_assoc]
          exact div_mul_cancel₀ _ hden_ne
        rw [hdiv, sub_add_cancel, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
          one_pow, one_mul]
      · have hl_eq : l = 1 := by omega
        rw [solidBoundaryMinor_eq_of_eq_one fullW i j hl_eq]
        change (-1) ^ ((k - 1 - i.1) * l) * invClusterRat K hk hkn (i, j) = _
        rw [invClusterRat_of_lt K hk hkn i j hl]
        change (-1) ^ ((k - 1 - i.1) * l) *
          ((-1) ^ ((k - 1 - i.1) * l) *
            algebraMap (OpenCellPoly K k n) _ (MvPolynomial.X (i, j))) = _
        rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  exact hmain _ p rfl

/-- $K$-algebra endomorphism of `OpenCellPoly K k n` sending each $y_{ij}$ to `initClusterPoly`. -/
noncomputable def clusterPolyEnd (K : Type*) [CommRing K] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) : OpenCellPoly K k n →ₐ[K] OpenCellPoly K k n :=
  MvPolynomial.aeval fun p ↦ initClusterPoly K hk hkn p.1 p.2

/-- Definitional equation for `clusterPolyEnd`. -/
theorem clusterPolyEnd_def (K : Type*) [CommRing K] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) :
    clusterPolyEnd K hk hkn =
      MvPolynomial.aeval fun p ↦ initClusterPoly K hk hkn p.1 p.2 := by
  rfl

@[simp, grind =]
theorem clusterPolyEnd_X (K : Type*) [CommRing K] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (p : Fin k × Fin (n - k)) :
    clusterPolyEnd K hk hkn (MvPolynomial.X p) = initClusterPoly K hk hkn p.1 p.2 := by
  rw [clusterPolyEnd_def, MvPolynomial.aeval_X]

/-- $K$-algebra homomorphism `OpenCellPoly K k n →ₐ[K] GrassmannianRatField K k n` sending each
$y_{ij}$ to `invClusterRat K hk hkn (i, j)`. -/
noncomputable def invClusterPolyToRat (K : Type*) [Field K] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) : OpenCellPoly K k n →ₐ[K] GrassmannianRatField K k n :=
  MvPolynomial.aeval (invClusterRat K hk hkn)

/-- Definitional equation for `invClusterPolyToRat`. -/
theorem invClusterPolyToRat_def (K : Type*) [Field K] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) :
    invClusterPolyToRat K hk hkn = MvPolynomial.aeval (invClusterRat K hk hkn) := by
  rfl

@[simp, grind =]
theorem invClusterPolyToRat_X (K : Type*) [Field K] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (p : Fin k × Fin (n - k)) :
    invClusterPolyToRat K hk hkn (MvPolynomial.X p) = invClusterRat K hk hkn p := by
  rw [invClusterPolyToRat_def, MvPolynomial.aeval_X]

private theorem invClusterPolyToRat_comp_clusterPolyEnd (K : Type*) [Field K] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) :
    (invClusterPolyToRat K hk hkn).comp (clusterPolyEnd K hk hkn) =
      IsScalarTower.toAlgHom K (OpenCellPoly K k n) (GrassmannianRatField K k n) := by
  apply MvPolynomial.algHom_ext
  intro ⟨i, j⟩
  simp only [AlgHom.comp_apply, clusterPolyEnd_X, IsScalarTower.coe_toAlgHom']
  rw [initClusterPoly_eq_sign_mul_solidBoundaryMinor, map_mul, map_pow, map_neg, map_one,
    ← RingHom.coe_coe, ← solidBoundaryMinor_map]
  have hY : (Matrix.of fun r c ↦ MvPolynomial.X (r, c)).map
      (invClusterPolyToRat K hk hkn : OpenCellPoly K k n →+* GrassmannianRatField K k n) =
      Matrix.of fun r c ↦ invClusterRat K hk hkn (r, c) := by
    ext r c
    simp
  rw [hY]
  exact sign_mul_solidBoundaryMinor_invClusterRat K hk hkn (i, j)

/-- Injectivity of `clusterPolyEnd K hk hkn` over a field $K$. -/
theorem clusterPolyEnd_injective (K : Type*) [Field K] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) :
    Function.Injective (clusterPolyEnd K hk hkn) := by
  have hcomp : (invClusterPolyToRat K hk hkn) ∘ (clusterPolyEnd K hk hkn) =
      algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n) :=
    congrArg DFunLike.coe (invClusterPolyToRat_comp_clusterPolyEnd K hk hkn)
  exact Function.Injective.of_comp (f := invClusterPolyToRat K hk hkn) (by
    rw [hcomp]
    exact IsFractionRing.injective (OpenCellPoly K k n) (GrassmannianRatField K k n))

/-- Forward $K$-algebra endomorphism on `GrassmannianRatField K k n` sending each $y_{ij}$ to
`initClusterPoly K hk hkn i j`. -/
noncomputable def clusterRatForward (K : Type*) [Field K] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) :
    GrassmannianRatField K k n →ₐ[K] GrassmannianRatField K k n :=
  IsFractionRing.liftAlgHom (K := GrassmannianRatField K k n)
    (g := (IsScalarTower.toAlgHom K (OpenCellPoly K k n)
      (GrassmannianRatField K k n)).comp (clusterPolyEnd K hk hkn))
    ((IsFractionRing.injective (OpenCellPoly K k n) (GrassmannianRatField K k n)).comp
      (clusterPolyEnd_injective K hk hkn))

/-- Definitional equation for `clusterRatForward`. -/
theorem clusterRatForward_def (K : Type*) [Field K] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) :
    clusterRatForward K hk hkn =
      IsFractionRing.liftAlgHom (K := GrassmannianRatField K k n)
        (g := (IsScalarTower.toAlgHom K (OpenCellPoly K k n)
          (GrassmannianRatField K k n)).comp (clusterPolyEnd K hk hkn))
        ((IsFractionRing.injective (OpenCellPoly K k n) (GrassmannianRatField K k n)).comp
          (clusterPolyEnd_injective K hk hkn)) := by
  rfl

/-- Evaluation of `clusterRatForward` on embedded polynomials. -/
theorem clusterRatForward_algebraMap (K : Type*) [Field K] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (f : OpenCellPoly K k n) :
    clusterRatForward K hk hkn (algebraMap (OpenCellPoly K k n) _ f) =
      algebraMap (OpenCellPoly K k n) _ (clusterPolyEnd K hk hkn f) := by
  rw [clusterRatForward_def]
  exact IsLocalization.lift_eq _ f

@[simp, grind =]
theorem clusterRatForward_algebraMap_X (K : Type*) [Field K] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (p : Fin k × Fin (n - k)) :
    clusterRatForward K hk hkn
        (algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n) (MvPolynomial.X p)) =
      algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n)
        (initClusterPoly K hk hkn p.1 p.2) := by
  rw [clusterRatForward_algebraMap, clusterPolyEnd_X]

private theorem clusterRatForward_invClusterRat (K : Type*) [Field K] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (p : Fin k × Fin (n - k)) :
    clusterRatForward K hk hkn (invClusterRat K hk hkn p) =
      algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n) (MvPolynomial.X p) := by
  have hmain : ∀ m : ℕ, ∀ q : Fin k × Fin (n - k), gridRank k n q = m →
      clusterRatForward K hk hkn (invClusterRat K hk hkn q) =
        algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n) (MvPolynomial.X q) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rintro ⟨i, j⟩ rfl
      let Φ := clusterRatForward K hk hkn
      let genY : Matrix (Fin k) (Fin (n - k)) (OpenCellPoly K k n) :=
        Matrix.of fun r c ↦ MvPolynomial.X (r, c)
      let l := solidMinorSize k n i j
      have hl1 : 1 ≤ l := one_le_solidMinorSize i j
      by_cases hl : 2 ≤ l
      · have hli : l ≤ i.1 + 1 := solidMinorSize_le_row i j
        have hlj : l ≤ n - k - j.1 := solidMinorSize_le_col i j
        let i' : Fin k := ⟨i.1 - 1, by omega⟩
        let j' : Fin (n - k) := ⟨j.1 + 1, by omega⟩
        have hl' : solidMinorSize k n i' j' = l - 1 := by
          dsimp [l] at hl hli hlj
          rw [solidMinorSize_def]
          dsimp [i', j', l]
          rw [solidMinorSize_def] at hl hli hlj ⊢
          omega
        let W : Matrix (Fin k) (Fin (n - k)) (GrassmannianRatField K k n) :=
          Matrix.of fun r c ↦
            if gridRank k n (r, c) < gridRank k n (i, j) then
              invClusterRat K hk hkn (r, c)
            else 0
        change Φ (invClusterRat K hk hkn (i, j)) = _
        rw [invClusterRat_of_le K hk hkn i j hl]
        dsimp only
        rw [map_div₀, map_sub, map_mul, map_mul, map_mul]
        have hΦZ : Φ (algebraMap (OpenCellPoly K k n) _ (MvPolynomial.X (i, j))) =
            algebraMap (OpenCellPoly K k n) _ (initClusterPoly K hk hkn i j) :=
          clusterRatForward_algebraMap_X K hk hkn (i, j)
        have hΦZ' : Φ (algebraMap (OpenCellPoly K k n) _ (MvPolynomial.X (i', j'))) =
            algebraMap (OpenCellPoly K k n) _ (initClusterPoly K hk hkn i' j') :=
          clusterRatForward_algebraMap_X K hk hkn (i', j')
        have hΦrem : Φ (solidMinorRemainder W i j hl) =
            algebraMap (OpenCellPoly K k n) _ (solidMinorRemainder genY i j hl) := by
          rw [← RingHom.coe_coe, ← solidMinorRemainder_map,
            ← solidMinorRemainder_map genY i j hl (algebraMap (OpenCellPoly K k n) _)]
          apply solidMinorRemainder_congr hl
          intro q hq
          simp only [Matrix.map_apply, W, genY, Matrix.of_apply, hq, ↓reduceIte]
          exact ih _ hq q rfl
        simp only [map_pow, map_neg, map_one]
        rw [hΦZ, hΦZ', hΦrem]
        have hnum : (-1 : GrassmannianRatField K k n) ^ ((k - 1 - i.1) * l) *
            algebraMap (OpenCellPoly K k n) _ (initClusterPoly K hk hkn i j) -
            algebraMap (OpenCellPoly K k n) _ (solidMinorRemainder genY i j hl) =
            (-1) ^ (l - 1) * algebraMap (OpenCellPoly K k n) _ (MvPolynomial.X (i, j)) *
              algebraMap (OpenCellPoly K k n) _ (solidBoundaryMinor genY i' j') := by
          rw [initClusterPoly_eq_sign_mul_solidBoundaryMinor, map_mul, map_pow, map_neg, map_one,
            ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul,
            solidBoundaryMinor_eq_bottomLeft_add genY i j hl, map_add, add_sub_cancel_right,
            map_mul, map_mul, map_pow, map_neg, map_one]
          rfl
        have hden : (-1 : GrassmannianRatField K k n) ^ ((k - 1 - i'.1) * (l - 1)) *
            algebraMap (OpenCellPoly K k n) _ (initClusterPoly K hk hkn i' j') =
            algebraMap (OpenCellPoly K k n) _ (solidBoundaryMinor genY i' j') := by
          rw [initClusterPoly_eq_sign_mul_solidBoundaryMinor, hl', map_mul, map_pow, map_neg,
            map_one, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
        have hminor_ne : (algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n)
            (solidBoundaryMinor genY i' j')) ≠ 0 := by
          rw [← hden]
          refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_
          intro h0
          exact initClusterPoly_ne_zero K hk hkn i' j'
            ((IsFractionRing.injective (OpenCellPoly K k n) (GrassmannianRatField K k n))
              (h0.trans (map_zero _).symm))
        rw [hnum, hden]
        have hden2 : ((-1 : GrassmannianRatField K k n) ^ (l - 1) *
            algebraMap (OpenCellPoly K k n) _ (solidBoundaryMinor genY i' j')) ≠ 0 :=
          mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hminor_ne
        rw [mul_comm ((-1 : GrassmannianRatField K k n) ^ (l - 1)), mul_assoc]
        exact mul_div_cancel_right₀ _ hden2
      · have hl_eq : l = 1 := by omega
        change Φ (invClusterRat K hk hkn (i, j)) = _
        rw [invClusterRat_of_lt K hk hkn i j hl, map_mul, map_pow, map_neg, map_one,
          clusterRatForward_algebraMap_X]
        rw [initClusterPoly_eq_sign_mul_solidBoundaryMinor,
          show solidMinorSize k n i j = 1 from hl_eq,
          solidBoundaryMinor_eq_of_eq_one genY i j hl_eq]
        dsimp only [genY, Matrix.of_apply]
        rw [map_mul, map_pow, map_neg, map_one, ← mul_assoc, ← pow_add, ← two_mul, pow_mul,
          neg_one_sq, one_pow, one_mul]
  exact hmain _ p rfl

private theorem clusterRatForward_comp_invClusterPolyToRat (K : Type*) [Field K] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) :
    (clusterRatForward K hk hkn).comp (invClusterPolyToRat K hk hkn) =
      IsScalarTower.toAlgHom K (OpenCellPoly K k n) (GrassmannianRatField K k n) := by
  apply MvPolynomial.algHom_ext
  intro p
  simp only [AlgHom.comp_apply, invClusterPolyToRat_X, IsScalarTower.coe_toAlgHom']
  exact clusterRatForward_invClusterRat K hk hkn p

private theorem invClusterPolyToRat_injective (K : Type*) [Field K] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) :
    Function.Injective (invClusterPolyToRat K hk hkn) := by
  have hcomp : (clusterRatForward K hk hkn) ∘ (invClusterPolyToRat K hk hkn) =
      algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n) :=
    congrArg DFunLike.coe (clusterRatForward_comp_invClusterPolyToRat K hk hkn)
  exact Function.Injective.of_comp (f := clusterRatForward K hk hkn) (by
    rw [hcomp]
    exact IsFractionRing.injective (OpenCellPoly K k n) (GrassmannianRatField K k n))

/-- Inverse $K$-algebra endomorphism on `GrassmannianRatField K k n` sending each
`initClusterPoly K hk hkn i j` back to $y_{ij}$. -/
noncomputable def clusterRatInverse (K : Type*) [Field K] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) :
    GrassmannianRatField K k n →ₐ[K] GrassmannianRatField K k n :=
  IsFractionRing.liftAlgHom (K := GrassmannianRatField K k n)
    (g := invClusterPolyToRat K hk hkn)
    (invClusterPolyToRat_injective K hk hkn)

/-- Evaluation of `clusterRatInverse` on embedded polynomials. -/
theorem clusterRatInverse_algebraMap (K : Type*) [Field K] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (f : OpenCellPoly K k n) :
    clusterRatInverse K hk hkn (algebraMap (OpenCellPoly K k n) _ f) =
      invClusterPolyToRat K hk hkn f := by
  exact IsLocalization.lift_eq _ f

@[simp, grind =]
theorem clusterRatInverse_initClusterPoly (K : Type*) [Field K] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (i : Fin k) (j : Fin (n - k)) :
    clusterRatInverse K hk hkn
        (algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n)
          (initClusterPoly K hk hkn i j)) =
      algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n) (MvPolynomial.X (i, j)) := by
  rw [clusterRatInverse_algebraMap, ← clusterPolyEnd_X K hk hkn (i, j)]
  exact AlgHom.congr_fun
    (invClusterPolyToRat_comp_clusterPolyEnd K hk hkn) (MvPolynomial.X (i, j))

/-- Explicit $K$-algebra automorphism of the Grassmannian rational function field
$K(G_k(n)) = \mathrm{Frac}(K[y_{ij}])$ sending each open-cell coordinate $y_{ij}$ to the initial
cluster Plücker polynomial $x(i, j) / x_{[k]}$. -/
noncomputable def grassmannianClusterFieldEquiv (K : Type*) [Field K] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) :
    GrassmannianRatField K k n ≃ₐ[K] GrassmannianRatField K k n :=
  AlgEquiv.ofAlgHom (clusterRatForward K hk hkn) (clusterRatInverse K hk hkn)
    (by
      apply IsLocalization.algHom_ext (nonZeroDivisors (OpenCellPoly K k n))
      apply MvPolynomial.algHom_ext
      intro p
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      change clusterRatForward K hk hkn (clusterRatInverse K hk hkn
        (algebraMap (OpenCellPoly K k n) _ (MvPolynomial.X p))) = _
      rw [clusterRatInverse_algebraMap]
      exact AlgHom.congr_fun
        (clusterRatForward_comp_invClusterPolyToRat K hk hkn) (MvPolynomial.X p))
    (by
      apply IsLocalization.algHom_ext (nonZeroDivisors (OpenCellPoly K k n))
      apply MvPolynomial.algHom_ext
      intro p
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      change clusterRatInverse K hk hkn (clusterRatForward K hk hkn
        (algebraMap (OpenCellPoly K k n) _ (MvPolynomial.X p))) = _
      rw [clusterRatForward_algebraMap, clusterRatInverse_algebraMap]
      exact AlgHom.congr_fun
        (invClusterPolyToRat_comp_clusterPolyEnd K hk hkn) (MvPolynomial.X p))

/-- Action of `grassmannianClusterFieldEquiv` on embedded polynomials. -/
theorem grassmannianClusterFieldEquiv_algebraMap (K : Type*) [Field K] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (f : OpenCellPoly K k n) :
    grassmannianClusterFieldEquiv K hk hkn
        (algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n) f) =
      algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n)
        (clusterPolyEnd K hk hkn f) := by
  exact clusterRatForward_algebraMap K hk hkn f

@[simp, grind =]
theorem grassmannianClusterFieldEquiv_algebraMap_X (K : Type*) [Field K] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (p : Fin k × Fin (n - k)) :
    grassmannianClusterFieldEquiv K hk hkn
        (algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n) (MvPolynomial.X p)) =
      algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n)
        (initClusterPoly K hk hkn p.1 p.2) := by
  exact clusterRatForward_algebraMap_X K hk hkn p

@[simp, grind =]
theorem grassmannianClusterFieldEquiv_symm_initClusterPoly (K : Type*) [Field K] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (i : Fin k) (j : Fin (n - k)) :
    (grassmannianClusterFieldEquiv K hk hkn).symm
        (algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n)
          (initClusterPoly K hk hkn i j)) =
      algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n) (MvPolynomial.X (i, j)) := by
  exact clusterRatInverse_initClusterPoly K hk hkn i j

/-- The initial cluster variables `{ x(a, b) / x_{[k]} }` generate the entire Grassmannian rational
function field `GrassmannianRatField K k n` over $K$. -/
theorem adjoin_initClusterPoly_eq_top (K : Type*) [Field K] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) :
    IntermediateField.adjoin K
      (Set.range fun p : Fin k × Fin (n - k) ↦
        algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n)
          (initClusterPoly K hk hkn p.1 p.2)) = ⊤ := by
  let L := IntermediateField.adjoin K
    (Set.range fun p : Fin k × Fin (n - k) ↦
      algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n)
        (initClusterPoly K hk hkn p.1 p.2))
  let Φ := grassmannianClusterFieldEquiv K hk hkn
  have hpoly : ∀ f : OpenCellPoly K k n,
      Φ (algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n) f) ∈ L := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a =>
      have halg : algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n)
          (MvPolynomial.C a) = algebraMap K (GrassmannianRatField K k n) a := by
        rw [MvPolynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply K
          (OpenCellPoly K k n) (GrassmannianRatField K k n)]
      rw [halg, Φ.commutes]
      exact L.algebraMap_mem a
    | add f₁ f₂ hf₁ hf₂ =>
      rw [map_add, map_add]
      exact L.add_mem hf₁ hf₂
    | mul_X f₁ p hf₁ =>
      rw [map_mul, map_mul, grassmannianClusterFieldEquiv_algebraMap_X]
      exact L.mul_mem hf₁ (IntermediateField.subset_adjoin K _ ⟨p, rfl⟩)
  have hrat : ∀ z : GrassmannianRatField K k n, Φ z ∈ L := by
    intro z
    obtain ⟨⟨r, s⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors (OpenCellPoly K k n)) z
    dsimp only at hz
    have hs_ne : (algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n) s.1) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.2
    have hΦs_ne : Φ (algebraMap (OpenCellPoly K k n) _ s.1) ≠ 0 := by
      intro h0
      exact hs_ne (Φ.injective (h0.trans (map_zero Φ).symm))
    have hzeq : Φ z = Φ (algebraMap (OpenCellPoly K k n) _ r) /
        Φ (algebraMap (OpenCellPoly K k n) _ s.1) := by
      rw [eq_div_iff hΦs_ne, ← map_mul, hz]
    rw [hzeq]
    exact L.div_mem (hpoly r) (hpoly s.1)
  rw [eq_top_iff]
  intro w _
  simpa using hrat (Φ.symm w)

/-- Every open-cell coordinate generator $y_{ij}$ lies in the $K$-subfield of
`GrassmannianRatField K k n` generated by the initial cluster polynomials
`initClusterPoly K hk hkn a b`. -/
theorem algebraMap_X_mem_adjoin_initClusterPoly (K : Type*) [Field K] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (i : Fin k) (j : Fin (n - k)) :
    algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n) (MvPolynomial.X (i, j)) ∈
      IntermediateField.adjoin K
        (Set.range fun p : Fin k × Fin (n - k) ↦
          algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n)
            (initClusterPoly K hk hkn p.1 p.2)) := by
  rw [adjoin_initClusterPoly_eq_top]
  trivial

end FieldGeneration

end Papers.arxiv_0909_0361
