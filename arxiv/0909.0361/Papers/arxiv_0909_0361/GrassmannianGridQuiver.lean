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

public import Papers.arxiv_0909_0361.GrassmannianSeedMinors
public import TauCeti.Algebra.Cluster.ExchangeMatrix.Basic

/-!
# Grassmannian Grid Quiver, Rectangular Exchange Matrix, and $\tau$-Cluster Coordinates

This module formalizes the directed grid quiver $\Gamma(\widetilde{B})$, the rectangular exchange
matrix $\widetilde{B}$ (both in row-mutable convention and bundled as a canonical
`TauCeti.ExchangeMatrix`), the $\tau$-cluster rational functions and their six-factor boundary
ratio identity, full row rank of $\widetilde{B}$, and Manhattan connectivity of the principal
mutable subquiver on the open Schubert cell $G_k^0(n)$ of $G_k(n)$, proved under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-0909.0361».IsMutableGridVertex`, `Papers.«arxiv-0909.0361».MutableGridIndex`,
  `Papers.«arxiv-0909.0361».StableGridIndex`, `Papers.«arxiv-0909.0361».card_mutableGridIndex`,
  `Papers.«arxiv-0909.0361».card_stableGridIndex`, `Papers.«arxiv-0909.0361».mutableRowEmb`,
  `Papers.«arxiv-0909.0361».stableRowEmb`, `Papers.«arxiv-0909.0361».gridMutableStableEquiv`:
  mutable and stable (frozen) grid indices, cardinalities, embeddings, and sum equivalence.
- `Papers.«arxiv-0909.0361».hasQuiverEdge`, `Papers.«arxiv-0909.0361».grassmannianQuiverMatrix`,
  `Papers.«arxiv-0909.0361».grassmannianExchangeMatrix`,
  `Papers.«arxiv-0909.0361».grassmannianTauCetiExchange`,
  `Papers.«arxiv-0909.0361».sum_grassmannianExchangeMatrix_zsmul`: grid quiver edges,
  skew-symmetric full quiver matrix, rectangular exchange matrix $\widetilde{B}$,
  `TauCeti.ExchangeMatrix` packaging, and six-neighbor row-sum expansion.
- `Papers.«arxiv-0909.0361».grassmannianTauRat`,
  `Papers.«arxiv-0909.0361».grassmannianClusterBoundaryRat`,
  `Papers.«arxiv-0909.0361».grassmannianTauRat_eq_ratio`: $\tau$-cluster rational functions and
  six-factor ratio formula.
- `Papers.«arxiv-0909.0361».colShift`,
  `Papers.«arxiv-0909.0361».det_submatrix_colShift_grassmannianExchangeMatrix`,
  `Papers.«arxiv-0909.0361».linearIndependent_int_rows_grassmannianExchangeMatrix`,
  `Papers.«arxiv-0909.0361».linearIndependent_rows_grassmannianExchangeMatrix`,
  `Papers.«arxiv-0909.0361».principal_grassmannianExchangeMatrix_connected`: unimodular shifted
  minor, full row rank, and Manhattan principal connectivity.

## Source correspondence

- `poisongrass2.tex`:
  - Figure 1: `Papers.«arxiv-0909.0361».IsMutableGridVertex`,
    `Papers.«arxiv-0909.0361».MutableGridIndex`, `Papers.«arxiv-0909.0361».StableGridIndex`,
    `Papers.«arxiv-0909.0361».card_mutableGridIndex`,
    `Papers.«arxiv-0909.0361».card_stableGridIndex`, `Papers.«arxiv-0909.0361».mutableRowEmb`,
    `Papers.«arxiv-0909.0361».stableRowEmb`, `Papers.«arxiv-0909.0361».gridMutableStableEquiv`,
    `Papers.«arxiv-0909.0361».hasQuiverEdge`, `Papers.«arxiv-0909.0361».not_hasQuiverEdge_symm`,
    `Papers.«arxiv-0909.0361».grassmannianQuiverMatrix`,
    `Papers.«arxiv-0909.0361».transpose_grassmannianQuiverMatrix`,
    `Papers.«arxiv-0909.0361».grassmannianExchangeMatrix`,
    `Papers.«arxiv-0909.0361».grassmannianTauCetiExchange`, `Papers.«arxiv-0909.0361».colShift`,
    `Papers.«arxiv-0909.0361».det_submatrix_colShift_grassmannianExchangeMatrix`,
    `Papers.«arxiv-0909.0361».linearIndependent_int_rows_grassmannianExchangeMatrix`,
    `Papers.«arxiv-0909.0361».linearIndependent_rows_grassmannianExchangeMatrix`,
    `Papers.«arxiv-0909.0361».principal_grassmannianExchangeMatrix_connected`.
  - Eq. (4.4): `Papers.«arxiv-0909.0361».sum_grassmannianExchangeMatrix_zsmul`,
    `Papers.«arxiv-0909.0361».grassmannianClusterBoundaryRat`,
    `Papers.«arxiv-0909.0361».grassmannianTauRat`,
    `Papers.«arxiv-0909.0361».grassmannianTauRat_eq_ratio`.
-/

public section

namespace Papers.arxiv_0909_0361

/-! ### Mutable and stable grid vertices, quiver $\Gamma(\widetilde{B})$, and $\tau$-cluster -/

section QuiverAndTau

/-- A grid vertex $p = (i, j) \in \mathrm{Fin}\, k \times \mathrm{Fin}\, (n - k)$ is mutable when
$i + 1 < k$ and $0 < j$ (corresponding to 1-indexed $i_1 \in [1, k - 1]$ and
$j_1 \in [2, n - k]$). -/
def IsMutableGridVertex (k n : ℕ) (p : Fin k × Fin (n - k)) : Prop :=
  p.1.1 + 1 < k ∧ 0 < p.2.1

/-- Unapplied definitional equation for `IsMutableGridVertex`. -/
theorem isMutableGridVertex_def (k n : ℕ) :
    IsMutableGridVertex k n = fun p ↦ p.1.1 + 1 < k ∧ 0 < p.2.1 := by
  rfl

@[simp, grind =]
theorem isMutableGridVertex_iff {k n : ℕ} {p : Fin k × Fin (n - k)} :
    IsMutableGridVertex k n p ↔ p.1.1 + 1 < k ∧ 0 < p.2.1 := by
  rfl

/-- Decidability of `IsMutableGridVertex`. -/
instance instDecidablePredIsMutableGridVertex (k n : ℕ) :
    DecidablePred (IsMutableGridVertex k n) :=
  fun p ↦ decidable_of_iff (p.1.1 + 1 < k ∧ 0 < p.2.1) isMutableGridVertex_iff.symm

/-- Type of mutable grid vertices `{ p : Fin k × Fin (n - k) // IsMutableGridVertex k n p }`. -/
abbrev MutableGridIndex (k n : ℕ) : Type :=
  { p : Fin k × Fin (n - k) // IsMutableGridVertex k n p }

/-- Type of stable (frozen) grid vertices
`{ p : Fin k × Fin (n - k) // ¬ IsMutableGridVertex k n p }`. -/
abbrev StableGridIndex (k n : ℕ) : Type :=
  { p : Fin k × Fin (n - k) // ¬ IsMutableGridVertex k n p }

private def mutableGridFinEquiv (k n : ℕ) :
    MutableGridIndex k n ≃ Fin ((k - 1) * (n - k - 1)) :=
  (Equiv.mk
    (fun u : MutableGridIndex k n ↦
      (⟨u.1.2.1 - 1, by have := u.1.2.2; have := u.2.2; omega⟩,
        ⟨u.1.1.1, by have := u.2.1; omega⟩))
    (fun q : Fin (n - k - 1) × Fin (k - 1) ↦
      ⟨(⟨q.2.1, by omega⟩, ⟨q.1.1 + 1, by omega⟩),
        isMutableGridVertex_iff.mpr ⟨by dsimp; omega, by dsimp; omega⟩⟩)
    (fun u ↦ by
      apply Subtype.ext
      ext <;> dsimp
      · have := (isMutableGridVertex_iff.mp u.2).2; omega)
    (fun _ ↦ rfl)).trans
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm _ _)))

/-- The number of mutable cluster variables in the Grassmannian grid is
$(k - 1)(n - k - 1)$. -/
theorem card_mutableGridIndex (k n : ℕ) :
    Fintype.card (MutableGridIndex k n) = (k - 1) * (n - k - 1) := by
  rw [Fintype.card_congr (mutableGridFinEquiv k n), Fintype.card_fin]

/-- For $1 \le k < n$, the number of stable (frozen) variables in $\mathcal{A}_{G_k^0(n)}$ is
$n - 1$. -/
theorem card_stableGridIndex {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    Fintype.card (StableGridIndex k n) = n - 1 := by
  have hsum : Fintype.card (MutableGridIndex k n) + Fintype.card (StableGridIndex k n) =
      k * (n - k) := by
    have hcard := Fintype.card_congr (Equiv.sumCompl (IsMutableGridVertex k n))
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hcard
    exact hcard
  rw [card_mutableGridIndex] at hsum
  have hmul : (k - 1) * (n - k - 1) + (n - 1) = k * (n - k) := by
    zify [hk, show 1 ≤ n - k by omega, show 1 ≤ n by omega, hkn.le]
    ring
  omega

/-- Subtype embedding of mutable grid indices into all grid vertices
$\mathrm{Fin}\, k \times \mathrm{Fin}\, (n - k)$. -/
def mutableRowEmb (k n : ℕ) : MutableGridIndex k n ↪ Fin k × Fin (n - k) :=
  Function.Embedding.subtype _

/-- Definitional equation for `mutableRowEmb`. -/
theorem mutableRowEmb_def (k n : ℕ) :
    mutableRowEmb k n = Function.Embedding.subtype _ := by
  rfl

@[simp, grind =]
theorem mutableRowEmb_apply {k n : ℕ} (u : MutableGridIndex k n) :
    mutableRowEmb k n u = u.1 := by
  rfl

/-- Subtype embedding of stable (frozen) grid indices into all grid vertices
$\mathrm{Fin}\, k \times \mathrm{Fin}\, (n - k)$. -/
def stableRowEmb (k n : ℕ) : StableGridIndex k n ↪ Fin k × Fin (n - k) :=
  Function.Embedding.subtype _

/-- Definitional equation for `stableRowEmb`. -/
theorem stableRowEmb_def (k n : ℕ) :
    stableRowEmb k n = Function.Embedding.subtype _ := by
  rfl

@[simp, grind =]
theorem stableRowEmb_apply {k n : ℕ} (w : StableGridIndex k n) :
    stableRowEmb k n w = w.1 := by
  rfl

/-- Canonical decomposition equivalence identifying `MutableGridIndex k n ⊕ StableGridIndex k n`
with `Fin k × Fin (n - k)`. -/
def gridMutableStableEquiv (k n : ℕ) :
    MutableGridIndex k n ⊕ StableGridIndex k n ≃ Fin k × Fin (n - k) :=
  Equiv.sumCompl (IsMutableGridVertex k n)

/-- Definitional equation for `gridMutableStableEquiv`. -/
theorem gridMutableStableEquiv_def (k n : ℕ) :
    gridMutableStableEquiv k n = Equiv.sumCompl (IsMutableGridVertex k n) := by
  rfl

@[simp, grind =]
theorem gridMutableStableEquiv_inl {k n : ℕ} (u : MutableGridIndex k n) :
    gridMutableStableEquiv k n (Sum.inl u) = u.1 := by
  rfl

@[simp, grind =]
theorem gridMutableStableEquiv_inr {k n : ℕ} (w : StableGridIndex k n) :
    gridMutableStableEquiv k n (Sum.inr w) = w.1 := by
  rfl

/-- Directed edge relation of the Grassmannian grid quiver $\Gamma(\widetilde{B})$: edges
$(i, j) \to (i, j + 1)$, $(i + 1, j) \to (i, j)$, and $(i, j) \to (i + 1, j - 1)$. -/
def hasQuiverEdge {k n : ℕ} (u v : Fin k × Fin (n - k)) : Prop :=
  (u.1.1 = v.1.1 ∧ v.2.1 = u.2.1 + 1) ∨
    (u.1.1 = v.1.1 + 1 ∧ u.2.1 = v.2.1) ∨
    (v.1.1 = u.1.1 + 1 ∧ u.2.1 = v.2.1 + 1)

/-- Unapplied definitional equation for `hasQuiverEdge`. -/
theorem hasQuiverEdge_def (k n : ℕ) :
    hasQuiverEdge (k := k) (n := n) = fun u v ↦
      (u.1.1 = v.1.1 ∧ v.2.1 = u.2.1 + 1) ∨
        (u.1.1 = v.1.1 + 1 ∧ u.2.1 = v.2.1) ∨
        (v.1.1 = u.1.1 + 1 ∧ u.2.1 = v.2.1 + 1) := by
  rfl

@[simp, grind =]
theorem hasQuiverEdge_iff {k n : ℕ} {u v : Fin k × Fin (n - k)} :
    hasQuiverEdge u v ↔
      (u.1.1 = v.1.1 ∧ v.2.1 = u.2.1 + 1) ∨
        (u.1.1 = v.1.1 + 1 ∧ u.2.1 = v.2.1) ∨
        (v.1.1 = u.1.1 + 1 ∧ u.2.1 = v.2.1 + 1) := by
  rfl

/-- Decidability of `hasQuiverEdge`. -/
instance instDecidableRelHasQuiverEdge (k n : ℕ) :
    DecidableRel (hasQuiverEdge (k := k) (n := n)) :=
  fun _ _ ↦ decidable_of_iff _ hasQuiverEdge_iff.symm

/-- Asymmetry of `hasQuiverEdge`: $\Gamma(\widetilde{B})$ has no 2-cycles or self-loops. -/
theorem not_hasQuiverEdge_symm {k n : ℕ} {u v : Fin k × Fin (n - k)} (h : hasQuiverEdge u v) :
    ¬ hasQuiverEdge v u := by
  rw [hasQuiverEdge_iff] at h ⊢
  omega

/-- Full signed adjacency matrix of $\Gamma(\widetilde{B})$ on all grid vertices
$\mathrm{Fin}\, k \times \mathrm{Fin}\, (n - k)$. -/
def grassmannianQuiverMatrix (k n : ℕ) :
    Matrix (Fin k × Fin (n - k)) (Fin k × Fin (n - k)) ℤ :=
  Matrix.of fun u v ↦
    if hasQuiverEdge u v then 1 else if hasQuiverEdge v u then -1 else 0

/-- Definitional equation for `grassmannianQuiverMatrix`. -/
theorem grassmannianQuiverMatrix_def (k n : ℕ) :
    grassmannianQuiverMatrix k n =
      Matrix.of fun u v ↦
        if hasQuiverEdge u v then 1 else if hasQuiverEdge v u then -1 else 0 := by
  rfl

@[simp, grind =]
theorem grassmannianQuiverMatrix_apply (k n : ℕ) (u v : Fin k × Fin (n - k)) :
    grassmannianQuiverMatrix k n u v =
      if hasQuiverEdge u v then 1 else if hasQuiverEdge v u then -1 else 0 := by
  rfl

/-- Skew-symmetry of `grassmannianQuiverMatrix`. -/
@[simp]
theorem transpose_grassmannianQuiverMatrix (k n : ℕ) :
    Matrix.transpose (grassmannianQuiverMatrix k n) = -grassmannianQuiverMatrix k n := by
  ext u v
  simp only [Matrix.transpose_apply, Matrix.neg_apply, grassmannianQuiverMatrix_apply]
  by_cases huv : hasQuiverEdge u v
  · have hvu : ¬ hasQuiverEdge v u := not_hasQuiverEdge_symm huv
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hvu),
      ite_eq_left_iff.mpr (fun h ↦ absurd huv h),
      ite_eq_left_iff.mpr (fun h ↦ absurd huv h)]
  · by_cases hvu : hasQuiverEdge v u
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hvu h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h huv),
        ite_eq_left_iff.mpr (fun h ↦ absurd hvu h), neg_neg]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hvu),
        ite_eq_right_iff.mpr (fun h ↦ absurd h huv),
        ite_eq_right_iff.mpr (fun h ↦ absurd h huv),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hvu), neg_zero]

/-- Rectangular exchange matrix $\widetilde{B}$ of $\mathcal{A}_{G_k^0(n)}$, obtained by
restricting rows of `grassmannianQuiverMatrix k n` to `MutableGridIndex k n`. -/
def grassmannianExchangeMatrix (k n : ℕ) :
    Matrix (MutableGridIndex k n) (Fin k × Fin (n - k)) ℤ :=
  (grassmannianQuiverMatrix k n).submatrix (mutableRowEmb k n) id

/-- Definitional equation for `grassmannianExchangeMatrix`. -/
theorem grassmannianExchangeMatrix_def (k n : ℕ) :
    grassmannianExchangeMatrix k n =
      (grassmannianQuiverMatrix k n).submatrix (mutableRowEmb k n) id := by
  rfl

@[simp, grind =]
theorem grassmannianExchangeMatrix_apply (k n : ℕ)
    (u : MutableGridIndex k n) (v : Fin k × Fin (n - k)) :
    grassmannianExchangeMatrix k n u v = grassmannianQuiverMatrix k n u.1 v := by
  rfl

/-- Skew-symmetry of the principal mutable submatrix of `grassmannianExchangeMatrix k n`. -/
theorem transpose_principal_grassmannianExchangeMatrix (k n : ℕ) :
    ((grassmannianExchangeMatrix k n).submatrix id (mutableRowEmb k n)).transpose =
      -((grassmannianExchangeMatrix k n).submatrix id (mutableRowEmb k n)) := by
  ext u v
  have hskew := congrFun (congrFun (transpose_grassmannianQuiverMatrix k n) u.1) v.1
  simpa [Matrix.transpose_apply] using hskew

/-- Canonical `TauCeti.ExchangeMatrix` packaging of the Grassmannian grid exchange matrix
(whose column-indexed convention stores `(grassmannianExchangeMatrix k n)ᵀ` with unit
symmetrizer). -/
def grassmannianTauCetiExchange (k n : ℕ) :
    TauCeti.ExchangeMatrix (mutableRowEmb k n) where
  matrix := (grassmannianExchangeMatrix k n).transpose
  symmetrizer := fun _ ↦ 1
  isSkewSymmetrizer :=
    { pos := fun _ ↦ Int.zero_lt_one
      mul_apply := fun u v ↦ by
        have hskew := congrFun (congrFun (transpose_grassmannianQuiverMatrix k n) u.1) v.1
        simpa [Matrix.transpose_apply] using hskew }

@[simp, grind =]
theorem grassmannianTauCetiExchange_matrix (k n : ℕ) :
    (grassmannianTauCetiExchange k n).matrix = (grassmannianExchangeMatrix k n).transpose := by
  rfl

/-- Recovering `grassmannianExchangeMatrix k n` as the transpose of
`(grassmannianTauCetiExchange k n).matrix`. -/
theorem transpose_grassmannianTauCetiExchange_matrix (k n : ℕ) :
    (grassmannianTauCetiExchange k n).matrix.transpose = grassmannianExchangeMatrix k n := by
  rw [grassmannianTauCetiExchange_matrix, Matrix.transpose_transpose]

@[simp, grind =]
theorem grassmannianTauCetiExchange_symmetrizer (k n : ℕ) (u : MutableGridIndex k n) :
    (grassmannianTauCetiExchange k n).symmetrizer u = 1 := by
  rfl

/-- Skew-symmetry of the principal part of `grassmannianTauCetiExchange k n`. -/
theorem transpose_principal_grassmannianTauCetiExchange (k n : ℕ) :
    (grassmannianTauCetiExchange k n).principal.matrix.transpose =
      -(grassmannianTauCetiExchange k n).principal.matrix := by
  ext u v
  rw [TauCeti.ExchangeMatrix.principal_matrix]
  have hskew := congrFun (congrFun (transpose_grassmannianQuiverMatrix k n) v.1) u.1
  simpa [Matrix.transpose_apply] using hskew

private lemma sum_ite_grid_eq {M : Type*} [AddCommGroup M] {k n : ℕ}
    (a b : ℕ) (g : Fin k × Fin (n - k) → M) :
    (∑ v : Fin k × Fin (n - k), if v.1.1 = a ∧ v.2.1 = b then g v else 0) =
      if h : a < k ∧ b < n - k then g (⟨a, h.1⟩, ⟨b, h.2⟩) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨a, h.1⟩, ⟨b, h.2⟩)]
    · simp
    · intro v _ hv
      rw [ite_eq_right_iff]
      rintro ⟨rfl, rfl⟩
      exact absurd (Prod.ext (Fin.ext rfl) (Fin.ext rfl)) hv
    · simp
  · refine Finset.sum_eq_zero fun v _ ↦ ite_eq_right_iff.mpr fun ⟨ha, hb⟩ ↦ ?_
    exact absurd ⟨ha ▸ v.1.2, hb ▸ v.2.2⟩ h

/-- Six-neighbor support expansion for row `u` of `grassmannianExchangeMatrix k n` acting by
`ℤ`-scalar multiplication on any additive commutative group $M$. -/
theorem sum_grassmannianExchangeMatrix_zsmul {M : Type*} [AddCommGroup M] {k n : ℕ}
    (u : MutableGridIndex k n) (g : Fin k × Fin (n - k) → M) :
    ∑ v : Fin k × Fin (n - k), grassmannianExchangeMatrix k n u v • g v =
      (g (⟨u.1.1.1 + 1, (isMutableGridVertex_iff.mp u.2).1⟩,
          ⟨u.1.2.1 - 1, by have := u.1.2.2; omega⟩) +
        (if hj : u.1.2.1 + 1 < n - k then g (u.1.1, ⟨u.1.2.1 + 1, hj⟩) else 0) +
        (if hi : 0 < u.1.1.1 then g (⟨u.1.1.1 - 1, by omega⟩, u.1.2) else 0)) -
      ((if hij : 0 < u.1.1.1 ∧ u.1.2.1 + 1 < n - k then
          g (⟨u.1.1.1 - 1, by omega⟩, ⟨u.1.2.1 + 1, hij.2⟩) else 0) +
        g (u.1.1, ⟨u.1.2.1 - 1, by have := u.1.2.2; omega⟩) +
        g (⟨u.1.1.1 + 1, (isMutableGridVertex_iff.mp u.2).1⟩, u.1.2)) := by
  have hu := isMutableGridVertex_iff.mp u.2
  have hj0 : 0 < u.1.2.1 := hu.2
  have hik : u.1.1.1 + 1 < k := hu.1
  have hsplit : ∀ v : Fin k × Fin (n - k),
      grassmannianQuiverMatrix k n u.1 v • g v =
        (if v.1.1 = u.1.1.1 + 1 ∧ v.2.1 = u.1.2.1 - 1 then g v else 0) +
        (if v.1.1 = u.1.1.1 ∧ v.2.1 = u.1.2.1 + 1 then g v else 0) +
        (if 0 < u.1.1.1 then
          if v.1.1 = u.1.1.1 - 1 ∧ v.2.1 = u.1.2.1 then g v else 0 else 0) -
        ((if 0 < u.1.1.1 then
            if v.1.1 = u.1.1.1 - 1 ∧ v.2.1 = u.1.2.1 + 1 then g v else 0 else 0) +
          (if v.1.1 = u.1.1.1 ∧ v.2.1 = u.1.2.1 - 1 then g v else 0) +
          (if v.1.1 = u.1.1.1 + 1 ∧ v.2.1 = u.1.2.1 then g v else 0)) := by
    intro v
    rw [grassmannianQuiverMatrix_apply]
    by_cases huv : hasQuiverEdge u.1 v
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd huv h]
      rw [hasQuiverEdge_iff] at huv
      rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (split_ifs <;> try omega) <;> simp
    · by_cases hvu : hasQuiverEdge v u.1
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h huv,
          ite_eq_left_iff.mpr fun h ↦ absurd hvu h, neg_one_zsmul]
        rw [hasQuiverEdge_iff] at hvu
        rcases hvu with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (split_ifs <;> try omega) <;> abel
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h huv,
          ite_eq_right_iff.mpr fun h ↦ absurd h hvu, zero_zsmul]
        rw [hasQuiverEdge_iff] at huv hvu
        (split_ifs <;> try omega) <;> abel
  simp_rw [grassmannianExchangeMatrix_apply, hsplit, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, sum_ite_grid_eq]
  have h1 : u.1.2.1 - 1 < n - k := by have := u.1.2.2; omega
  simp only [hik, u.1.1.2, u.1.2.2, h1, and_self, ↓reduceDIte]
  congr 1
  · congr 1
    · congr 1
      by_cases hj : u.1.2.1 + 1 < n - k <;> simp [hj]
    · by_cases hi : 0 < u.1.1.1
      · have hi' : u.1.1.1 - 1 < k := by omega
        simp [hi, hi', u.1.2.2, sum_ite_grid_eq]
      · simp [hi]
  · congr 1
    congr 1
    by_cases hi : 0 < u.1.1.1
    · have hi' : u.1.1.1 - 1 < k := by omega
      simp only [hi, ↓reduceIte, sum_ite_grid_eq, true_and]
      by_cases hj : u.1.2.1 + 1 < n - k <;>
        simp only [hi', hj, and_self, and_false, ↓reduceDIte]
    · simp [hi]

/-- The $\tau$-cluster rational function $\tau_u = \prod_v x_v^{b_{u, v}}$ in
`GrassmannianRatField K k n` for a mutable grid vertex $u$. -/
noncomputable def grassmannianTauRat (K : Type*) [Field K] {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (u : MutableGridIndex k n) : GrassmannianRatField K k n :=
  ∏ v : Fin k × Fin (n - k),
    (algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n)
      (initClusterPoly K hk hkn v.1 v.2)) ^ (grassmannianExchangeMatrix k n u v)

/-- Definitional equation for `grassmannianTauRat`. -/
theorem grassmannianTauRat_def (K : Type*) [Field K] {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (u : MutableGridIndex k n) :
    grassmannianTauRat K hk hkn u =
      ∏ v : Fin k × Fin (n - k),
        (algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n)
          (initClusterPoly K hk hkn v.1 v.2)) ^ (grassmannianExchangeMatrix k n u v) := by
  rfl

/-- Boundary-extended initial cluster variable $\widetilde{x}(a, b)$ in 1-indexed grid coordinates
$a \in \{0, \dots, k\}$, $b \in \{1, \dots, n - k + 1\}$, returning `initClusterPoly` for interior
indices $(a - 1, b - 1) \in \mathrm{Fin}\, k \times \mathrm{Fin}\, (n - k)$ and $1$ on the
boundary $a = 0$ or $b = n - k + 1$ (or outside $[1, k] \times [1, n - k]$). -/
noncomputable def grassmannianClusterBoundaryRat (K : Type*) [Field K] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (a b : ℕ) : GrassmannianRatField K k n :=
  if h : 1 ≤ a ∧ a ≤ k ∧ 1 ≤ b ∧ b ≤ n - k then
    algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n)
      (initClusterPoly K hk hkn ⟨a - 1, by omega⟩ ⟨b - 1, by omega⟩)
  else
    1

/-- Definitional equation for `grassmannianClusterBoundaryRat`. -/
theorem grassmannianClusterBoundaryRat_def (K : Type*) [Field K] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (a b : ℕ) :
    grassmannianClusterBoundaryRat K hk hkn a b =
      if h : 1 ≤ a ∧ a ≤ k ∧ 1 ≤ b ∧ b ≤ n - k then
        algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n)
          (initClusterPoly K hk hkn ⟨a - 1, by omega⟩ ⟨b - 1, by omega⟩)
      else
        1 := by
  rfl

@[simp]
theorem grassmannianClusterBoundaryRat_zero_left (K : Type*) [Field K] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (b : ℕ) :
    grassmannianClusterBoundaryRat K hk hkn 0 b = 1 := by
  simp [grassmannianClusterBoundaryRat_def]

@[simp]
theorem grassmannianClusterBoundaryRat_succ_right (K : Type*) [Field K] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (a : ℕ) :
    grassmannianClusterBoundaryRat K hk hkn a (n - k + 1) = 1 := by
  rw [grassmannianClusterBoundaryRat_def, dite_eq_right_iff.mpr fun h ↦ by omega]

private lemma eq_grassmannianClusterBoundaryRat_of_mem {K : Type*} [Field K] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) {a b : ℕ} (ha1 : 1 ≤ a) (hak : a ≤ k) (hb1 : 1 ≤ b)
    (hbm : b ≤ n - k) (i : Fin k) (j : Fin (n - k)) (hi : i.1 + 1 = a) (hj : j.1 + 1 = b) :
    algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n)
        (initClusterPoly K hk hkn i j) =
      grassmannianClusterBoundaryRat K hk hkn a b := by
  rw [grassmannianClusterBoundaryRat_def]
  have hcond : 1 ≤ a ∧ a ≤ k ∧ 1 ≤ b ∧ b ≤ n - k := ⟨ha1, hak, hb1, hbm⟩
  rw [dite_eq_left_of_eq_true (eq_true hcond)]
  have hi' : i = ⟨a - 1, by omega⟩ := Fin.ext (show i.1 = a - 1 by omega)
  have hj' : j = ⟨b - 1, by omega⟩ := Fin.ext (show j.1 = b - 1 by omega)
  rw [hi', hj']

private lemma one_eq_grassmannianClusterBoundaryRat_of_not_mem {K : Type*} [Field K] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) {a b : ℕ} (hcond : ¬ (1 ≤ a ∧ a ≤ k ∧ 1 ≤ b ∧ b ≤ n - k)) :
    (1 : GrassmannianRatField K k n) = grassmannianClusterBoundaryRat K hk hkn a b := by
  rw [grassmannianClusterBoundaryRat_def, dite_eq_right_of_eq_false (eq_false hcond)]

/-- Six-factor ratio formula for `grassmannianTauRat`: for any mutable grid vertex $u$ with
1-indexed coordinates $(i_1, j_1) = (u.1.1 + 1, u.1.2 + 1)$,
$$\tau_{i_1, j_1} = \frac{x(i_1 + 1, j_1 - 1)\, x(i_1, j_1 + 1)\, x(i_1 - 1, j_1)}
  {x(i_1 - 1, j_1 + 1)\, x(i_1, j_1 - 1)\, x(i_1 + 1, j_1)},$$
with boundary convention $x(0, j_1) = x(i_1, n - k + 1) = 1$. -/
theorem grassmannianTauRat_eq_ratio (K : Type*) [Field K] {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (u : MutableGridIndex k n) :
    grassmannianTauRat K hk hkn u =
      (grassmannianClusterBoundaryRat K hk hkn (u.1.1.1 + 2) u.1.2.1 *
        grassmannianClusterBoundaryRat K hk hkn (u.1.1.1 + 1) (u.1.2.1 + 2) *
        grassmannianClusterBoundaryRat K hk hkn u.1.1.1 (u.1.2.1 + 1)) /
      (grassmannianClusterBoundaryRat K hk hkn u.1.1.1 (u.1.2.1 + 2) *
        grassmannianClusterBoundaryRat K hk hkn (u.1.1.1 + 1) u.1.2.1 *
        grassmannianClusterBoundaryRat K hk hkn (u.1.1.1 + 2) (u.1.2.1 + 1)) := by
  let gUnit : Fin k × Fin (n - k) → (GrassmannianRatField K k n)ˣ := fun v ↦
    Units.mk0
      (algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n)
        (initClusterPoly K hk hkn v.1 v.2))
      (fun h0 ↦ initClusterPoly_ne_zero K hk hkn v.1 v.2
        ((IsFractionRing.injective (OpenCellPoly K k n) (GrassmannianRatField K k n))
          (h0.trans (map_zero _).symm)))
  have hprod : grassmannianTauRat K hk hkn u =
      ((∏ v : Fin k × Fin (n - k), gUnit v ^ grassmannianExchangeMatrix k n u v :
        (GrassmannianRatField K k n)ˣ) : GrassmannianRatField K k n) := by
    rw [grassmannianTauRat_def, Units.coe_prod]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [Units.val_zpow_eq_zpow_val]
    rfl
  have hadd := sum_grassmannianExchangeMatrix_zsmul
    (M := Additive (GrassmannianRatField K k n)ˣ) u (fun v ↦ Additive.ofMul (gUnit v))
  have hunit_eq : (∏ v : Fin k × Fin (n - k), gUnit v ^ grassmannianExchangeMatrix k n u v) =
      Additive.toMul (∑ v : Fin k × Fin (n - k),
        grassmannianExchangeMatrix k n u v • Additive.ofMul (gUnit v)) := by
    simp only [toMul_sum, toMul_zsmul, toMul_ofMul]
  rw [hprod, hunit_eq, hadd]
  simp only [toMul_sub, toMul_add, Units.val_div_eq_div_val, Units.val_mul]
  have hu := isMutableGridVertex_iff.mp u.2
  have hik : u.1.1.1 + 1 < k := hu.1
  have hj0 : 0 < u.1.2.1 := hu.2
  have hi : u.1.1.1 < k := u.1.1.2
  have hj : u.1.2.1 < n - k := u.1.2.2
  dsimp only [toMul_ofMul]
  congr 1
  · congr 1
    · congr 1
      · exact eq_grassmannianClusterBoundaryRat_of_mem hk hkn (by omega) (by omega) (by omega)
          (by omega) _ _ rfl (by dsimp; omega)
      · split_ifs with hj1
        · exact eq_grassmannianClusterBoundaryRat_of_mem hk hkn (by omega) (by omega) (by omega)
            (by omega) _ _ rfl rfl
        · rw [toMul_zero, Units.val_one]
          exact one_eq_grassmannianClusterBoundaryRat_of_not_mem hk hkn (by omega)
    · split_ifs with hi0
      · exact eq_grassmannianClusterBoundaryRat_of_mem hk hkn (by omega) (by omega) (by omega)
          (by omega) _ _ (by dsimp; omega) rfl
      · rw [toMul_zero, Units.val_one]
        exact one_eq_grassmannianClusterBoundaryRat_of_not_mem hk hkn (by omega)
  · congr 1
    · congr 1
      · split_ifs with hij
        · exact eq_grassmannianClusterBoundaryRat_of_mem hk hkn (by omega) (by omega) (by omega)
            (by omega) _ _ (by dsimp; omega) rfl
        · rw [toMul_zero, Units.val_one]
          exact one_eq_grassmannianClusterBoundaryRat_of_not_mem hk hkn (by omega)
      · exact eq_grassmannianClusterBoundaryRat_of_mem hk hkn (by omega) (by omega) (by omega)
          (by omega) _ _ rfl (by dsimp; omega)
    · exact eq_grassmannianClusterBoundaryRat_of_mem hk hkn (by omega) (by omega) (by omega)
        (by omega) _ _ rfl rfl

end QuiverAndTau

/-! ### Full row rank and principal connectivity of $\widetilde{B}$ -/

section RankAndConnectivity

/-- Column shift map sending each mutable grid vertex $u = (i, j)$ (with $j > 0$) to
$(i, j - 1) \in \mathrm{Fin}\, k \times \mathrm{Fin}\, (n - k)$. -/
def colShift {k n : ℕ} (u : MutableGridIndex k n) : Fin k × Fin (n - k) :=
  (u.1.1, ⟨u.1.2.1 - 1, by have := u.1.2.2; omega⟩)

/-- Definitional equation for `colShift`. -/
theorem colShift_def {k n : ℕ} (u : MutableGridIndex k n) :
    colShift u = (u.1.1, ⟨u.1.2.1 - 1, by have := u.1.2.2; omega⟩) := by
  rfl

@[simp, grind =]
theorem colShift_fst {k n : ℕ} (u : MutableGridIndex k n) :
    (colShift u).1 = u.1.1 := by
  rfl

@[simp, grind =]
theorem colShift_snd_val {k n : ℕ} (u : MutableGridIndex k n) :
    (colShift u).2.1 = u.1.2.1 - 1 := by
  rfl

/-- Unimodularity of the column-shifted square submatrix of `grassmannianExchangeMatrix k n`:
its determinant equals $(-1)^{(k - 1)(n - k - 1)}$. -/
theorem det_submatrix_colShift_grassmannianExchangeMatrix (k n : ℕ) :
    ((grassmannianExchangeMatrix k n).submatrix id colShift).det =
      (-1) ^ ((k - 1) * (n - k - 1)) := by
  let M := (grassmannianExchangeMatrix k n).submatrix id colShift
  let e := mutableGridFinEquiv k n
  have hdet : M.det = (M.submatrix e.symm e.symm).det :=
    (Matrix.det_submatrix_equiv_self e.symm M).symm
  change M.det = _
  rw [hdet, Matrix.det_of_isUpperTriangular]
  · have hdiag : ∀ a : Fin ((k - 1) * (n - k - 1)),
        (M.submatrix e.symm e.symm) a a = -1 := by
      intro a
      let u := e.symm a
      change grassmannianQuiverMatrix k n u.1 (colShift u) = -1
      rw [grassmannianQuiverMatrix_apply]
      have hrev : hasQuiverEdge (colShift u) u.1 := by
        rw [hasQuiverEdge_iff, colShift_def]
        left
        have := (isMutableGridVertex_iff.mp u.2).2
        exact ⟨rfl, by dsimp; omega⟩
      rw [ite_eq_right_iff.mpr fun hfwd ↦ (not_hasQuiverEdge_symm hrev hfwd).elim,
        ite_eq_left_iff.mpr fun h ↦ absurd hrev h]
    simp_rw [hdiag]
    simp only [Finset.prod_const, Finset.card_fin]
  · intro a b hba
    let u := e.symm a
    let v := e.symm b
    have huv_idx : (e v).1 < (e u).1 := by simpa [u, v] using hba
    have he_val : ∀ w : MutableGridIndex k n,
        (e w).1 = w.1.1.1 + (k - 1) * (w.1.2.1 - 1) := fun _ ↦ rfl
    rw [he_val, he_val] at huv_idx
    have hu := isMutableGridVertex_iff.mp u.2
    have hv := isMutableGridVertex_iff.mp v.2
    have hu1 : u.1.1.1 < k - 1 := by omega
    have hv1 : v.1.1.1 < k - 1 := by omega
    have hu2 : 0 < u.1.2.1 := hu.2
    have hv2 : 0 < v.1.2.1 := hv.2
    have hlex : v.1.2.1 < u.1.2.1 ∨ (v.1.2.1 = u.1.2.1 ∧ v.1.1.1 < u.1.1.1) := by
      by_cases hj : v.1.2.1 < u.1.2.1
      · exact Or.inl hj
      · by_cases hjeq : v.1.2.1 = u.1.2.1
        · right
          rw [hjeq] at huv_idx
          exact ⟨hjeq, by omega⟩
        · exfalso
          have hle : u.1.2.1 - 1 + 1 ≤ v.1.2.1 - 1 := by omega
          have hmul := Nat.mul_le_mul_left (k - 1) hle
          rw [Nat.mul_add, Nat.mul_one] at hmul
          omega
    change grassmannianQuiverMatrix k n u.1 (colShift v) = 0
    rw [grassmannianQuiverMatrix_apply, colShift_def]
    by_cases hfwd : hasQuiverEdge u.1 (v.1.1, ⟨v.1.2.1 - 1, by have := v.1.2.2; omega⟩)
    · exfalso
      rw [hasQuiverEdge_iff] at hfwd
      dsimp only at hfwd
      omega
    · by_cases hrev : hasQuiverEdge (v.1.1, ⟨v.1.2.1 - 1, by have := v.1.2.2; omega⟩) u.1
      · exfalso
        rw [hasQuiverEdge_iff] at hrev
        dsimp only at hrev
        omega
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hfwd,
          ite_eq_right_iff.mpr fun h ↦ absurd h hrev]

/-- Full row rank of `grassmannianExchangeMatrix k n`: over any commutative ring $R$
(in particular $R = \mathbb{Z}$, $\mathbb{Q}$, or any field $K$), the rows of
`grassmannianExchangeMatrix k n` cast to $R$ are $R$-linearly independent. -/
theorem linearIndependent_rows_grassmannianExchangeMatrix (R : Type*) [CommRing R] (k n : ℕ) :
    LinearIndependent R (fun u ↦ (grassmannianExchangeMatrix k n).map (Int.cast : ℤ → R) u) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let B_R := (grassmannianExchangeMatrix k n).map (Int.cast : ℤ → R)
  let M_R := B_R.submatrix id colShift
  have hdet : M_R.det = (-1 : R) ^ ((k - 1) * (n - k - 1)) := by
    change (((grassmannianExchangeMatrix k n).submatrix id colShift).map
      (Int.castRingHom R)).det = _
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det,
      det_submatrix_colShift_grassmannianExchangeMatrix, map_pow, map_neg, map_one]
  have hvec : Matrix.vecMul c M_R = 0 := by
    ext v
    have hv := congrFun hc (colShift v)
    simpa [Matrix.vecMul, dotProduct, M_R, B_R, Finset.sum_apply, Pi.smul_apply] using hv
  have hadj : M_R.det • c = 0 := by
    have h1 : Matrix.vecMul (Matrix.vecMul c M_R) M_R.adjugate = 0 := by
      rw [hvec, Matrix.zero_vecMul]
    rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul,
      Matrix.vecMul_one] at h1
    exact h1
  have hsq : M_R.det * M_R.det = 1 := by
    rw [hdet, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  intro u
  have hu : M_R.det * c u = 0 := congrFun hadj u
  calc c u = 1 * c u := (one_mul _).symm
    _ = (M_R.det * M_R.det) * c u := by rw [hsq]
    _ = M_R.det * (M_R.det * c u) := by ring
    _ = 0 := by rw [hu, mul_zero]

/-- Linear independence over $\mathbb{Z}$ of the rows of `grassmannianExchangeMatrix k n`. -/
theorem linearIndependent_int_rows_grassmannianExchangeMatrix (k n : ℕ) :
    LinearIndependent ℤ (fun u ↦ grassmannianExchangeMatrix k n u) := by
  have h := linearIndependent_rows_grassmannianExchangeMatrix ℤ k n
  have hid : (grassmannianExchangeMatrix k n).map (Int.cast : ℤ → ℤ) =
      grassmannianExchangeMatrix k n := by
    ext; simp
  rwa [hid] at h

private theorem reflTransGen_principal_symm {k n : ℕ} {u v : MutableGridIndex k n}
    (h : Relation.ReflTransGen
      (fun a b ↦ grassmannianExchangeMatrix k n a (mutableRowEmb k n b) ≠ 0) u v) :
    Relation.ReflTransGen
      (fun a b ↦ grassmannianExchangeMatrix k n a (mutableRowEmb k n b) ≠ 0) v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    refine Relation.ReflTransGen.head ?_ ih
    simp only [grassmannianExchangeMatrix_apply, mutableRowEmb_apply] at hbc ⊢
    intro hzero
    have hskew := congrFun (congrFun (transpose_grassmannianQuiverMatrix k n) c.1) b.1
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hskew
    exact hbc (by omega)

private theorem reflTransGen_step_row {k n : ℕ} (j : Fin (n - k)) (hj : 0 < j.1) :
    ∀ (d i₀ : ℕ) (hi : i₀ + d + 1 < k),
      Relation.ReflTransGen
        (fun a b ↦ grassmannianExchangeMatrix k n a (mutableRowEmb k n b) ≠ 0)
        ⟨(⟨i₀, by omega⟩, j), isMutableGridVertex_iff.mpr ⟨by dsimp; omega, hj⟩⟩
        ⟨(⟨i₀ + d, by omega⟩, j), isMutableGridVertex_iff.mpr ⟨by dsimp; omega, hj⟩⟩
  | 0, i₀, hi => Relation.ReflTransGen.refl
  | d + 1, i₀, hi => by
      refine Relation.ReflTransGen.tail (reflTransGen_step_row j hj d i₀ (by omega)) ?_
      change grassmannianQuiverMatrix k n
          ((⟨i₀ + d, by omega⟩ : Fin k), j) ((⟨i₀ + d + 1, by omega⟩ : Fin k), j) ≠ 0
      rw [grassmannianQuiverMatrix_apply]
      have hedge : hasQuiverEdge
          ((⟨i₀ + d + 1, by omega⟩ : Fin k), j)
          ((⟨i₀ + d, by omega⟩ : Fin k), j) := by
        rw [hasQuiverEdge_iff]; right; left; exact ⟨rfl, rfl⟩
      rw [ite_eq_right_iff.mpr fun hfwd ↦ (not_hasQuiverEdge_symm hedge hfwd).elim,
        ite_eq_left_iff.mpr fun h ↦ absurd hedge h]
      norm_num

private theorem reflTransGen_step_col {k n : ℕ} (i : Fin k) (hi : i.1 + 1 < k) :
    ∀ (d j₀ : ℕ) (hj0 : 0 < j₀) (hj : j₀ + d < n - k),
      Relation.ReflTransGen
        (fun a b ↦ grassmannianExchangeMatrix k n a (mutableRowEmb k n b) ≠ 0)
        ⟨(i, ⟨j₀, by omega⟩), isMutableGridVertex_iff.mpr ⟨hi, hj0⟩⟩
        ⟨(i, ⟨j₀ + d, hj⟩), isMutableGridVertex_iff.mpr ⟨hi, by dsimp; omega⟩⟩
  | 0, j₀, hj0, hj => Relation.ReflTransGen.refl
  | d + 1, j₀, hj0, hj => by
      refine Relation.ReflTransGen.tail (reflTransGen_step_col i hi d j₀ hj0 (by omega)) ?_
      change grassmannianQuiverMatrix k n
          (i, (⟨j₀ + d, by omega⟩ : Fin (n - k)))
          (i, (⟨j₀ + d + 1, hj⟩ : Fin (n - k))) ≠ 0
      rw [grassmannianQuiverMatrix_apply]
      have hedge : hasQuiverEdge
          (i, (⟨j₀ + d, by omega⟩ : Fin (n - k)))
          (i, (⟨j₀ + d + 1, hj⟩ : Fin (n - k))) := by
        rw [hasQuiverEdge_iff]; left; exact ⟨rfl, rfl⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hedge h]
      norm_num

/-- Manhattan grid connectivity of the principal part of `grassmannianExchangeMatrix k n`: any two
mutable grid vertices are connected by a sequence of nonzero principal-block entries. -/
theorem principal_grassmannianExchangeMatrix_connected {k n : ℕ}
    (u v : MutableGridIndex k n) :
    Relation.ReflTransGen
      (fun a b ↦ grassmannianExchangeMatrix k n a (mutableRowEmb k n b) ≠ 0) u v := by
  have hu := isMutableGridVertex_iff.mp u.2
  have hv := isMutableGridVertex_iff.mp v.2
  let w : MutableGridIndex k n := ⟨(v.1.1, u.1.2), isMutableGridVertex_iff.mpr ⟨hv.1, hu.2⟩⟩
  have huw : Relation.ReflTransGen
      (fun a b ↦ grassmannianExchangeMatrix k n a (mutableRowEmb k n b) ≠ 0) u w := by
    by_cases hle : u.1.1.1 ≤ v.1.1.1
    · convert reflTransGen_step_row u.1.2 hu.2 (v.1.1.1 - u.1.1.1) u.1.1.1
        (by have := hv.1; omega) using 1
      · apply Subtype.ext; ext <;> dsimp [w]; omega
    · apply reflTransGen_principal_symm
      convert reflTransGen_step_row u.1.2 hu.2 (u.1.1.1 - v.1.1.1) v.1.1.1
        (by have := hu.1; omega) using 1
      · apply Subtype.ext; ext <;> dsimp; omega
  have hwv : Relation.ReflTransGen
      (fun a b ↦ grassmannianExchangeMatrix k n a (mutableRowEmb k n b) ≠ 0) w v := by
    by_cases hle : u.1.2.1 ≤ v.1.2.1
    · convert reflTransGen_step_col (n := n) v.1.1 hv.1 (v.1.2.1 - u.1.2.1) u.1.2.1 hu.2
        (by have := v.1.2.2; omega) using 1
      · apply Subtype.ext; ext <;> dsimp; omega
    · apply reflTransGen_principal_symm
      convert reflTransGen_step_col (n := n) v.1.1 hv.1 (u.1.2.1 - v.1.2.1) v.1.2.1 hv.2
        (by have := u.1.2.2; omega) using 1
      · apply Subtype.ext; ext <;> dsimp [w]; omega
  exact huw.trans hwv

end RankAndConnectivity

end Papers.arxiv_0909_0361
