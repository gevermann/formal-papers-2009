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

public import PaperLib.LinearAlgebra.Grassmannian.PluckerChart
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Grassmannian Open-Cell Cluster Seed and Solid Boundary Minors

This module formalizes the initial Plücker index sets $I_{ij}$, the open Schubert cell polynomial
and rational coordinate rings on $G_k^0(n)$ for $1 \le k < n$, and the signed identity expressing
each initial cluster Plücker polynomial $x(i, j) / x_{[k]}$ as a contiguous solid boundary minor
of the affine coordinate matrix $Y$, proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-0909.0361».solidMinorSize`,
  `Papers.«arxiv-0909.0361».grassmannianClusterIndexSet`,
  `Papers.«arxiv-0909.0361».card_grassmannianClusterIndexSet`,
  `Papers.«arxiv-0909.0361».grassmannianClusterEmb`: contiguous minor size
  $\min(i + 1, n - k - j)$, initial cluster column subsets $I_{ij}$ of cardinality $k$, and
  strictly increasing order embeddings $\mathrm{Fin}\, k \hookrightarrow_o \mathrm{Fin}\, n$.
- `Papers.«arxiv-0909.0361».OpenCellPoly`,
  `Papers.«arxiv-0909.0361».GrassmannianRatField`,
  `Papers.«arxiv-0909.0361».openCellLift`,
  `Papers.«arxiv-0909.0361».genericOpenCellMatrix`,
  `Papers.«arxiv-0909.0361».stdPluckerEmb`,
  `Papers.«arxiv-0909.0361».openCellPlucker`,
  `Papers.«arxiv-0909.0361».initClusterPoly`: polynomial and rational coordinate rings of
  $G_k^0(n)$, open-cell lift $[I_k \mid Y]$, Plücker minors, and initial cluster polynomials.
- `Papers.«arxiv-0909.0361».solidBoundarySubmatrix`,
  `Papers.«arxiv-0909.0361».solidBoundaryMinor`,
  `Papers.«arxiv-0909.0361».solidBoundaryMinor_eq_of_eq_one`,
  `Papers.«arxiv-0909.0361».openCellLift_pluckerMinor_grassmannianClusterEmb`,
  `Papers.«arxiv-0909.0361».initClusterPoly_eq_sign_mul_solidBoundaryMinor`,
  `Papers.«arxiv-0909.0361».initClusterPoly_ne_zero`: contiguous solid boundary minors of $Y$,
  their size-$1$ evaluation, signed equality with $x(i, j)$, and nonvanishing over nontrivial
  commutative rings.

## Source correspondence

- `poisongrass2.tex`:
  - Section 4.1–4.2: `Papers.«arxiv-0909.0361».OpenCellPoly`,
    `Papers.«arxiv-0909.0361».GrassmannianRatField`,
    `Papers.«arxiv-0909.0361».openCellLift`,
    `Papers.«arxiv-0909.0361».genericOpenCellMatrix`,
    `Papers.«arxiv-0909.0361».stdPluckerEmb`,
    `Papers.«arxiv-0909.0361».openCellPlucker`,
    `Papers.«arxiv-0909.0361».openCellPlucker_stdChart`.
  - Eq. (4.2): `Papers.«arxiv-0909.0361».grassmannianClusterIndexSet`,
    `Papers.«arxiv-0909.0361».mem_grassmannianClusterIndexSet_iff_solid`,
    `Papers.«arxiv-0909.0361».card_grassmannianClusterIndexSet`,
    `Papers.«arxiv-0909.0361».grassmannianClusterEmb`,
    `Papers.«arxiv-0909.0361».map_grassmannianClusterEmb`.
  - Eq. (4.3): `Papers.«arxiv-0909.0361».solidMinorSize`,
    `Papers.«arxiv-0909.0361».initClusterPoly`,
    `Papers.«arxiv-0909.0361».solidBoundarySubmatrix`,
    `Papers.«arxiv-0909.0361».solidBoundaryMinor`,
    `Papers.«arxiv-0909.0361».solidBoundaryMinor_eq_of_eq_one`,
    `Papers.«arxiv-0909.0361».openCellLift_pluckerMinor_grassmannianClusterEmb`,
    `Papers.«arxiv-0909.0361».initClusterPoly_eq_sign_mul_solidBoundaryMinor`,
    `Papers.«arxiv-0909.0361».initClusterPoly_ne_zero`.
-/

public section

namespace Papers.arxiv_0909_0361

/-! ### Initial Plücker index sets $I_{ij}$ and strictly increasing embeddings -/

section ClusterIndexSet

/-- Size $\min(i + 1, n - k - j)$ of the contiguous solid boundary minor of $Y$ corresponding to
grid vertex $(i, j) \in \mathrm{Fin}\, k \times \mathrm{Fin}\, (n - k)$ (0-indexed). -/
def solidMinorSize (k n : ℕ) (i : Fin k) (j : Fin (n - k)) : ℕ :=
  min (i.1 + 1) (n - k - j.1)

/-- Definitional equation for `solidMinorSize`. -/
theorem solidMinorSize_def (k n : ℕ) (i : Fin k) (j : Fin (n - k)) :
    solidMinorSize k n i j = min (i.1 + 1) (n - k - j.1) := by
  rfl

/-- Every grid vertex $(i, j) \in \mathrm{Fin}\, k \times \mathrm{Fin}\, (n - k)$ satisfies
`1 ≤ solidMinorSize k n i j`. -/
theorem one_le_solidMinorSize {k n : ℕ} (i : Fin k) (j : Fin (n - k)) :
    1 ≤ solidMinorSize k n i j := by
  rw [solidMinorSize_def]
  omega

/-- Row bound `solidMinorSize k n i j ≤ i.1 + 1`. -/
theorem solidMinorSize_le_row {k n : ℕ} (i : Fin k) (j : Fin (n - k)) :
    solidMinorSize k n i j ≤ i.1 + 1 :=
  Nat.min_le_left _ _

/-- Column bound `solidMinorSize k n i j ≤ n - k - j.1`. -/
theorem solidMinorSize_le_col {k n : ℕ} (i : Fin k) (j : Fin (n - k)) :
    solidMinorSize k n i j ≤ n - k - j.1 :=
  Nat.min_le_right _ _

/-- The $k$-element column index set $I_{ij} \subseteq \mathrm{Fin}\, n$ associated with grid
coordinates $(i, j) \in \mathrm{Fin}\, k \times \mathrm{Fin}\, (n - k)$ (translating 1-indexed
$i_1 = i + 1 \in [1, k]$ and $j_1 = j + 1 \in [1, n - k]$). -/
def grassmannianClusterIndexSet (k n : ℕ) (i : Fin k) (j : Fin (n - k)) : Finset (Fin n) :=
  if i.1 + j.1 < n - k then
    Finset.univ.filter fun r : Fin n ↦
      (i.1 < r.1 ∧ r.1 < k) ∨ (j.1 + k ≤ r.1 ∧ r.1 ≤ i.1 + j.1 + k)
  else
    Finset.univ.filter fun r : Fin n ↦
      (r.1 < k ∧ ¬ (i.1 + j.1 + 1 - (n - k) ≤ r.1 ∧ r.1 ≤ i.1)) ∨ j.1 + k ≤ r.1

/-- Definitional equation for `grassmannianClusterIndexSet`. -/
theorem grassmannianClusterIndexSet_def (k n : ℕ) (i : Fin k) (j : Fin (n - k)) :
    grassmannianClusterIndexSet k n i j =
      if i.1 + j.1 < n - k then
        Finset.univ.filter fun r : Fin n ↦
          (i.1 < r.1 ∧ r.1 < k) ∨ (j.1 + k ≤ r.1 ∧ r.1 ≤ i.1 + j.1 + k)
      else
        Finset.univ.filter fun r : Fin n ↦
          (r.1 < k ∧ ¬ (i.1 + j.1 + 1 - (n - k) ≤ r.1 ∧ r.1 ≤ i.1)) ∨ j.1 + k ≤ r.1 := by
  rfl

@[simp, grind =]
theorem mem_grassmannianClusterIndexSet_iff {k n : ℕ} {i : Fin k} {j : Fin (n - k)}
    {r : Fin n} :
    r ∈ grassmannianClusterIndexSet k n i j ↔
      if i.1 + j.1 < n - k then
        (i.1 < r.1 ∧ r.1 < k) ∨ (j.1 + k ≤ r.1 ∧ r.1 ≤ i.1 + j.1 + k)
      else
        (r.1 < k ∧ ¬ (i.1 + j.1 + 1 - (n - k) ≤ r.1 ∧ r.1 ≤ i.1)) ∨ j.1 + k ≤ r.1 := by
  rw [grassmannianClusterIndexSet_def]
  split_ifs <;> simp

/-- Unified contiguous-complement characterization of `grassmannianClusterIndexSet` in terms of
`l = solidMinorSize k n i j`: $I_{ij}$ removes the $l$ contiguous rows $[i + 1 - l, i]$ from
$[0, k - 1]$ and adjoins the $l$ contiguous columns $[j + k, j + k + l - 1]$. -/
theorem mem_grassmannianClusterIndexSet_iff_solid {k n : ℕ} (hkn : k < n)
    (i : Fin k) (j : Fin (n - k)) (r : Fin n) :
    r ∈ grassmannianClusterIndexSet k n i j ↔
      (r.1 < k ∧ ¬ (i.1 + 1 - solidMinorSize k n i j ≤ r.1 ∧ r.1 ≤ i.1)) ∨
        (j.1 + k ≤ r.1 ∧ r.1 < j.1 + k + solidMinorSize k n i j) := by
  rw [mem_grassmannianClusterIndexSet_iff, solidMinorSize_def]
  have hi := i.2
  have hj := j.2
  have hr := r.2
  split_ifs with h
  · have hmin : min (i.1 + 1) (n - k - j.1) = i.1 + 1 := by omega
    rw [hmin]
    omega
  · have hmin : min (i.1 + 1) (n - k - j.1) = n - k - j.1 := by omega
    rw [hmin]
    omega

private def grassmannianClusterExplicitFun {k n : ℕ} (hkn : k < n)
    (i : Fin k) (j : Fin (n - k)) (c : Fin k) : Fin n :=
  let l := solidMinorSize k n i j
  let a := i.1 + 1 - l
  if c.1 < a then
    ⟨c.1, by omega⟩
  else if c.1 < k - l then
    ⟨c.1 + l, by dsimp [l, solidMinorSize]; omega⟩
  else
    ⟨j.1 + k + (c.1 - (k - l)), by dsimp [l, solidMinorSize]; omega⟩

private def grassmannianClusterExplicitEmb {k n : ℕ} (hkn : k < n)
    (i : Fin k) (j : Fin (n - k)) : Fin k ↪o Fin n :=
  OrderEmbedding.ofStrictMono (grassmannianClusterExplicitFun hkn i j) (by
    intro c₁ c₂ hc
    change c₁.1 < c₂.1 at hc
    dsimp only [grassmannianClusterExplicitFun]
    split_ifs <;> simp only [Fin.mk_lt_mk] <;> dsimp [solidMinorSize] at * <;> omega)

private theorem coe_grassmannianClusterExplicitEmb {k n : ℕ} (hkn : k < n)
    (i : Fin k) (j : Fin (n - k)) (c : Fin k) :
    (grassmannianClusterExplicitEmb hkn i j).toEmbedding c =
      grassmannianClusterExplicitFun hkn i j c :=
  rfl

private theorem map_grassmannianClusterExplicitEmb {k n : ℕ} (hkn : k < n)
    (i : Fin k) (j : Fin (n - k)) :
    Finset.univ.map (grassmannianClusterExplicitEmb hkn i j).toEmbedding =
      grassmannianClusterIndexSet k n i j := by
  ext r
  rw [Finset.mem_map, mem_grassmannianClusterIndexSet_iff_solid hkn]
  have hi := i.2
  have hj := j.2
  have hr := r.2
  have hl1 : 1 ≤ solidMinorSize k n i j := one_le_solidMinorSize i j
  have hli : solidMinorSize k n i j ≤ i.1 + 1 := solidMinorSize_le_row i j
  have hlj : solidMinorSize k n i j ≤ n - k - j.1 := solidMinorSize_le_col i j
  constructor
  · rintro ⟨c, -, rfl⟩
    have hc := c.2
    rw [coe_grassmannianClusterExplicitEmb]
    dsimp only [grassmannianClusterExplicitFun]
    split_ifs with h1 h2
    · left
      exact ⟨by simp, fun ⟨hlo, _⟩ ↦ by
        change i.1 + 1 - solidMinorSize k n i j ≤ c.1 at hlo
        omega⟩
    · left
      refine ⟨by dsimp only [solidMinorSize] at *; omega, fun hlo ↦ ?_⟩
      change _ ≤ c.1 + solidMinorSize k n i j ∧ c.1 + solidMinorSize k n i j ≤ _ at hlo
      dsimp only [solidMinorSize] at h1 h2 hlo
      omega
    · right
      dsimp only [solidMinorSize] at *
      exact ⟨by omega, by omega⟩
  · intro hr_mem
    rcases hr_mem with ⟨hrk, hrnot⟩ | ⟨hrlo, hrhi⟩
    · by_cases hra : r.1 < i.1 + 1 - solidMinorSize k n i j
      · refine ⟨⟨r.1, hrk⟩, Finset.mem_univ _, ?_⟩
        ext
        rw [coe_grassmannianClusterExplicitEmb]
        dsimp only [grassmannianClusterExplicitFun]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hra h]
      · refine ⟨⟨r.1 - solidMinorSize k n i j, by omega⟩, Finset.mem_univ _, ?_⟩
        ext
        rw [coe_grassmannianClusterExplicitEmb]
        dsimp only [grassmannianClusterExplicitFun]
        have hnot : ¬ (⟨r.1 - solidMinorSize k n i j, by omega⟩ : Fin k).1 <
            i.1 + 1 - solidMinorSize k n i j := by
          dsimp only; omega
        have hckl : (⟨r.1 - solidMinorSize k n i j, by omega⟩ : Fin k).1 <
            k - solidMinorSize k n i j := by
          dsimp only; omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
          ite_eq_left_iff.mpr fun h ↦ absurd hckl h]
        dsimp only; omega
    · refine ⟨⟨k - solidMinorSize k n i j + (r.1 - (j.1 + k)), by omega⟩,
        Finset.mem_univ _, ?_⟩
      ext
      rw [coe_grassmannianClusterExplicitEmb]
      dsimp only [grassmannianClusterExplicitFun]
      have hnot1 : ¬ (⟨k - solidMinorSize k n i j + (r.1 - (j.1 + k)), by omega⟩ : Fin k).1 <
          i.1 + 1 - solidMinorSize k n i j := by
        dsimp only; omega
      have hnot2 : ¬ (⟨k - solidMinorSize k n i j + (r.1 - (j.1 + k)), by omega⟩ : Fin k).1 <
          k - solidMinorSize k n i j := by
        dsimp only; omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot1,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot2]
      dsimp only; omega

/-- Every initial cluster column index set $I_{ij}$ has cardinality $k$. -/
theorem card_grassmannianClusterIndexSet {k n : ℕ} (_hk : 1 ≤ k) (hkn : k < n)
    (i : Fin k) (j : Fin (n - k)) :
    (grassmannianClusterIndexSet k n i j).card = k := by
  rw [← map_grassmannianClusterExplicitEmb hkn i j, Finset.card_map, Finset.card_univ,
    Fintype.card_fin]

/-- Strictly increasing order embedding $\mathrm{Fin}\, k \hookrightarrow_o \mathrm{Fin}\, n$
enumerating $I_{ij}$ in increasing order. -/
def grassmannianClusterEmb {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (i : Fin k) (j : Fin (n - k)) : Fin k ↪o Fin n :=
  (grassmannianClusterIndexSet k n i j).orderEmbOfFin
    (card_grassmannianClusterIndexSet hk hkn i j)

/-- Definitional equation for `grassmannianClusterEmb`. -/
theorem grassmannianClusterEmb_def {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (i : Fin k) (j : Fin (n - k)) :
    grassmannianClusterEmb hk hkn i j =
      (grassmannianClusterIndexSet k n i j).orderEmbOfFin
        (card_grassmannianClusterIndexSet hk hkn i j) := by
  rfl

private theorem grassmannianClusterEmb_eq_explicit {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (i : Fin k) (j : Fin (n - k)) :
    grassmannianClusterEmb hk hkn i j = grassmannianClusterExplicitEmb hkn i j := by
  rw [grassmannianClusterEmb_def]
  refine RelEmbedding.ext fun c ↦ ?_
  symm
  refine congrFun (Finset.orderEmbOfFin_unique (card_grassmannianClusterIndexSet hk hkn i j)
    (fun x ↦ ?_) (grassmannianClusterExplicitEmb hkn i j).strictMono) c
  rw [← map_grassmannianClusterExplicitEmb hkn i j]
  exact Finset.mem_map_of_mem _ (Finset.mem_univ x)

@[simp]
theorem map_grassmannianClusterEmb {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (i : Fin k) (j : Fin (n - k)) :
    Finset.univ.map (grassmannianClusterEmb hk hkn i j).toEmbedding =
      grassmannianClusterIndexSet k n i j := by
  rw [grassmannianClusterEmb_eq_explicit, map_grassmannianClusterExplicitEmb]

end ClusterIndexSet

/-! ### Open-cell matrix $[I_k \mid Y]$, Plücker minors, and solid boundary minors -/

section OpenCellMinors

/-- Polynomial coordinate ring $K[y_{ij}]$ of the open Schubert cell $G_k^0(n)$, with variables
indexed by $\mathrm{Fin}\, k \times \mathrm{Fin}\, (n - k)$. -/
abbrev OpenCellPoly (K : Type*) [CommSemiring K] (k n : ℕ) : Type _ :=
  MvPolynomial (Fin k × Fin (n - k)) K

/-- Ambient rational function field $K(G_k(n)) \cong \mathrm{Frac}(K[y_{ij}])$ of the Grassmannian
$G_k(n)$ in open-cell coordinates. -/
abbrev GrassmannianRatField (K : Type*) [CommRing K] (k n : ℕ) : Type _ :=
  FractionRing (OpenCellPoly K k n)

/-- Open-cell block matrix $[I_k \mid Y] \in \mathrm{Matrix}\, (\mathrm{Fin}\, k)\,
(\mathrm{Fin}\, n)\, R$ placing the $k \times k$ identity matrix in the first $k$ columns and $Y$
in the remaining $n - k$ columns. -/
def openCellLift {R : Type*} [Zero R] [One R] {k n : ℕ}
    (Y : Matrix (Fin k) (Fin (n - k)) R) : Matrix (Fin k) (Fin n) R :=
  Matrix.of fun r c ↦
    if h : c.1 < k then
      if r.1 = c.1 then 1 else 0
    else
      Y r ⟨c.1 - k, by omega⟩

/-- Definitional equation for `openCellLift`. -/
theorem openCellLift_def {R : Type*} [Zero R] [One R] {k n : ℕ}
    (Y : Matrix (Fin k) (Fin (n - k)) R) :
    openCellLift Y = Matrix.of fun r c ↦
      if h : c.1 < k then (if r.1 = c.1 then 1 else 0) else Y r ⟨c.1 - k, by omega⟩ := by
  rfl

@[simp, grind =]
theorem openCellLift_apply {R : Type*} [Zero R] [One R] {k n : ℕ}
    (Y : Matrix (Fin k) (Fin (n - k)) R) (r : Fin k) (c : Fin n) :
    openCellLift Y r c =
      if h : c.1 < k then (if r.1 = c.1 then 1 else 0) else Y r ⟨c.1 - k, by omega⟩ := by
  rfl

@[simp]
theorem openCellLift_map {R S : Type*} [Semiring R] [Semiring S] {k n : ℕ}
    (Y : Matrix (Fin k) (Fin (n - k)) R) (φ : R →+* S) :
    (openCellLift Y).map φ = openCellLift (Y.map φ) := by
  ext r c
  simp only [Matrix.map_apply, openCellLift_apply]
  split_ifs <;> simp

/-- Generic $k \times n$ matrix $[I_k \mid Y]$ over `OpenCellPoly K k n` with indeterminate
entries $y_{rc} = X_{(r, c)}$ in the right $k \times (n - k)$ block. -/
noncomputable def genericOpenCellMatrix (K : Type*) [CommRing K] (k n : ℕ) (_hkn : k ≤ n) :
    Matrix (Fin k) (Fin n) (OpenCellPoly K k n) :=
  openCellLift (Matrix.of fun r c ↦ MvPolynomial.X (r, c))

/-- Definitional equation for `genericOpenCellMatrix`. -/
theorem genericOpenCellMatrix_def (K : Type*) [CommRing K] (k n : ℕ) (hkn : k ≤ n) :
    genericOpenCellMatrix K k n hkn =
      openCellLift (Matrix.of fun r c ↦ MvPolynomial.X (r, c)) := by
  rfl

@[simp, grind =]
theorem genericOpenCellMatrix_apply (K : Type*) [CommRing K] (k n : ℕ) (hkn : k ≤ n)
    (r : Fin k) (c : Fin n) :
    genericOpenCellMatrix K k n hkn r c =
      if h : c.1 < k then
        if r.1 = c.1 then 1 else 0
      else
        MvPolynomial.X (r, ⟨c.1 - k, by omega⟩) := by
  rfl

/-- Standard Plücker chart embedding $[k] = \{0, \dots, k - 1\} \hookrightarrow_o
\mathrm{Fin}\, n$. -/
def stdPluckerEmb {k n : ℕ} (hkn : k ≤ n) : Fin k ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun r : Fin k ↦ ⟨r.1, by omega⟩) (fun _ _ h ↦ h)

/-- Definitional equation for `stdPluckerEmb`. -/
theorem stdPluckerEmb_def {k n : ℕ} (hkn : k ≤ n) :
    stdPluckerEmb hkn =
      OrderEmbedding.ofStrictMono (fun r : Fin k ↦ ⟨r.1, by omega⟩) (fun _ _ h ↦ h) := by
  rfl

@[simp, grind =]
theorem coe_stdPluckerEmb_val {k n : ℕ} (hkn : k ≤ n) (r : Fin k) :
    (stdPluckerEmb hkn r).1 = r.1 := by
  rfl

@[simp]
theorem map_stdPluckerEmb {k n : ℕ} (hkn : k ≤ n) :
    Finset.univ.map (stdPluckerEmb hkn).toEmbedding =
      Finset.univ.filter (fun r : Fin n ↦ r.1 < k) := by
  ext r
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨c, rfl⟩; exact c.2
  · intro hr; exact ⟨⟨r.1, hr⟩, Fin.ext rfl⟩

/-- Plücker minor $x_I$ evaluated on the generic open-cell matrix $[I_k \mid Y]$. -/
noncomputable def openCellPlucker (K : Type*) [CommRing K] {k n : ℕ} (hkn : k ≤ n)
    (I : Fin k ↪o Fin n) : OpenCellPoly K k n :=
  (genericOpenCellMatrix K k n hkn).pluckerMinor I

/-- Definitional equation for `openCellPlucker`. -/
theorem openCellPlucker_def (K : Type*) [CommRing K] {k n : ℕ} (hkn : k ≤ n)
    (I : Fin k ↪o Fin n) :
    openCellPlucker K hkn I = (genericOpenCellMatrix K k n hkn).pluckerMinor I := by
  rfl

@[simp]
theorem openCellLift_pluckerSubmatrix_stdPluckerEmb {R : Type*} [Zero R] [One R] {k n : ℕ}
    (hkn : k ≤ n) (Y : Matrix (Fin k) (Fin (n - k)) R) :
    (openCellLift Y).pluckerSubmatrix (stdPluckerEmb hkn) = 1 := by
  ext r c
  rw [Matrix.pluckerSubmatrix_apply, openCellLift_apply, Matrix.one_apply]
  have hc : (stdPluckerEmb hkn c).1 < k := c.2
  rw [dite_eq_left_iff.mpr fun h ↦ absurd hc h]
  simp only [coe_stdPluckerEmb_val, Fin.ext_iff]

@[simp]
theorem openCellLift_pluckerMinor_stdPluckerEmb {R : Type*} [CommRing R] {k n : ℕ}
    (hkn : k ≤ n) (Y : Matrix (Fin k) (Fin (n - k)) R) :
    (openCellLift Y).pluckerMinor (stdPluckerEmb hkn) = 1 := by
  rw [Matrix.pluckerMinor_def, openCellLift_pluckerSubmatrix_stdPluckerEmb, Matrix.det_one]

/-- On the generic open-cell matrix $[I_k \mid Y]$, the standard Plücker minor $x_{[k]}$ equals
$1$. -/
@[simp]
theorem openCellPlucker_stdChart (K : Type*) [CommRing K] {k n : ℕ} (hkn : k ≤ n) :
    openCellPlucker K hkn (stdPluckerEmb hkn) = 1 := by
  rw [openCellPlucker_def, genericOpenCellMatrix_def, openCellLift_pluckerMinor_stdPluckerEmb]

/-- Initial cluster polynomial $x(i, j) = x(i, j) / x_{[k]}$ on the open Schubert cell $G_k^0(n)$
associated with $I_{ij}$. -/
noncomputable def initClusterPoly (K : Type*) [CommRing K] {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (i : Fin k) (j : Fin (n - k)) : OpenCellPoly K k n :=
  openCellPlucker K hkn.le (grassmannianClusterEmb hk hkn i j)

/-- Definitional equation for `initClusterPoly`. -/
theorem initClusterPoly_def (K : Type*) [CommRing K] {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (i : Fin k) (j : Fin (n - k)) :
    initClusterPoly K hk hkn i j =
      openCellPlucker K hkn.le (grassmannianClusterEmb hk hkn i j) := by
  rfl

/-- Contiguous $l \times l$ solid boundary submatrix of $Y$ on rows
$i + 1 - l, \dots, i$ and columns $j, \dots, j + l - 1$, where
$l = \mathrm{solidMinorSize}\, k\, n\, i\, j$. -/
def solidBoundarySubmatrix {R : Type*} {k n : ℕ}
    (Y : Matrix (Fin k) (Fin (n - k)) R) (i : Fin k) (j : Fin (n - k)) :
    Matrix (Fin (solidMinorSize k n i j)) (Fin (solidMinorSize k n i j)) R :=
  let l := solidMinorSize k n i j
  Matrix.of fun u v ↦
    Y ⟨i.1 + 1 - l + u.1, by dsimp [l, solidMinorSize]; omega⟩
      ⟨j.1 + v.1, by dsimp [l, solidMinorSize]; omega⟩

/-- Definitional equation for `solidBoundarySubmatrix`. -/
theorem solidBoundarySubmatrix_def {R : Type*} {k n : ℕ}
    (Y : Matrix (Fin k) (Fin (n - k)) R) (i : Fin k) (j : Fin (n - k)) :
    solidBoundarySubmatrix Y i j =
      Matrix.of fun u v ↦
        Y ⟨i.1 + 1 - solidMinorSize k n i j + u.1,
            by have := solidMinorSize_le_row i j; omega⟩
          ⟨j.1 + v.1, by have := solidMinorSize_le_col i j; omega⟩ := by
  rfl

@[simp, grind =]
theorem solidBoundarySubmatrix_apply {R : Type*} {k n : ℕ}
    (Y : Matrix (Fin k) (Fin (n - k)) R) (i : Fin k) (j : Fin (n - k))
    (u v : Fin (solidMinorSize k n i j)) :
    solidBoundarySubmatrix Y i j u v =
      Y ⟨i.1 + 1 - solidMinorSize k n i j + u.1,
          by have := solidMinorSize_le_row i j; omega⟩
        ⟨j.1 + v.1, by have := solidMinorSize_le_col i j; omega⟩ := by
  rfl

/-- Determinant of the contiguous $l \times l$ solid boundary submatrix of $Y$ at $(i, j)$. -/
def solidBoundaryMinor {R : Type*} [CommRing R] {k n : ℕ}
    (Y : Matrix (Fin k) (Fin (n - k)) R) (i : Fin k) (j : Fin (n - k)) : R :=
  (solidBoundarySubmatrix Y i j).det

/-- Definitional equation for `solidBoundaryMinor`. -/
theorem solidBoundaryMinor_def {R : Type*} [CommRing R] {k n : ℕ}
    (Y : Matrix (Fin k) (Fin (n - k)) R) (i : Fin k) (j : Fin (n - k)) :
    solidBoundaryMinor Y i j = (solidBoundarySubmatrix Y i j).det := by
  rfl

@[simp]
theorem solidBoundaryMinor_map {R S : Type*} [CommRing R] [CommRing S] {k n : ℕ}
    (Y : Matrix (Fin k) (Fin (n - k)) R) (i : Fin k) (j : Fin (n - k)) (φ : R →+* S) :
    solidBoundaryMinor (Y.map φ) i j = φ (solidBoundaryMinor Y i j) := by
  rw [solidBoundaryMinor_def, solidBoundaryMinor_def, RingHom.map_det]
  rfl

/-- When `solidMinorSize k n i j = 1`, the solid boundary minor at $(i, j)$ equals the single
entry `Y i j`. -/
theorem solidBoundaryMinor_eq_of_eq_one {R : Type*} [CommRing R] {k n : ℕ}
    (Y : Matrix (Fin k) (Fin (n - k)) R) (i : Fin k) (j : Fin (n - k))
    (hl : solidMinorSize k n i j = 1) :
    solidBoundaryMinor Y i j = Y i j := by
  rw [solidBoundaryMinor_def]
  let e : Fin 1 ≃ Fin (solidMinorSize k n i j) := finCongr hl.symm
  rw [← Matrix.det_submatrix_equiv_self e (solidBoundarySubmatrix Y i j), Matrix.det_fin_one]
  change (solidBoundarySubmatrix Y i j) (e 0) (e 0) = Y i j
  rw [solidBoundarySubmatrix_apply]
  have he0 : (e 0).1 = 0 := rfl
  exact congrArg₂ Y
    (Fin.ext (by
      change i.1 + 1 - solidMinorSize k n i j + (e 0).1 = i.1
      rw [he0, hl]; have : 1 ≤ i.1 + 1 := Nat.le_add_left 1 _; omega))
    (Fin.ext (by change j.1 + (e 0).1 = j.1; rw [he0, add_zero]))

private theorem det_drop_topLeft_id {R : Type*} [CommRing R] :
    ∀ {a b : ℕ} (M : Matrix (Fin (a + b)) (Fin (a + b)) R),
      (∀ (r : Fin (a + b)) (c : Fin (a + b)),
        c.1 < a → M r c = if r.1 = c.1 then 1 else 0) →
      M.det = (M.submatrix (Fin.natAdd a) (Fin.natAdd a)).det
  | 0, b, M, _ => by
      let e : Fin (0 + b) ≃ Fin b := finCongr (Nat.zero_add b)
      have he : (M.submatrix e.symm e.symm).det = M.det :=
        Matrix.det_submatrix_equiv_self e.symm M
      rw [← he]
      congr 1
      ext r c
      exact congrArg₂ M (Fin.ext (by simp [e, Fin.natAdd]))
        (Fin.ext (by simp [e, Fin.natAdd]))
  | a + 1, b, M, hM => by
      let e : Fin (a + 1 + b) ≃ Fin ((a + b) + 1) := finCongr (by omega)
      let M' : Matrix (Fin ((a + b) + 1)) (Fin ((a + b) + 1)) R := M.submatrix e.symm e.symm
      have hdet : M.det = M'.det := (Matrix.det_submatrix_equiv_self e.symm M).symm
      rw [hdet, Matrix.det_succ_column_zero]
      have hsum : (∑ r : Fin ((a + b) + 1),
          (-1) ^ (r : ℕ) * M' r 0 * (M'.submatrix r.succAbove Fin.succ).det) =
          (M'.submatrix Fin.succ Fin.succ).det := by
        rw [Finset.sum_eq_single 0]
        · have h00 : M' 0 0 = 1 := by
            dsimp [M', e]
            rw [hM _ _ (by simp)]
            simp
          simp [h00]
        · intro r _ hr0
          have hr0' : (r : ℕ) ≠ 0 := Fin.val_ne_of_ne hr0
          have hMr : M' r 0 = 0 := by
            dsimp [M', e]
            rw [hM _ _ (by simp)]
            simp [hr0']
          simp [hMr]
        · simp
      rw [hsum]
      let N : Matrix (Fin (a + b)) (Fin (a + b)) R := M'.submatrix Fin.succ Fin.succ
      have hN : N.det = (N.submatrix (Fin.natAdd a) (Fin.natAdd a)).det := by
        apply det_drop_topLeft_id
        intro r c hc
        dsimp [N, M', e]
        rw [hM _ _ (by simp; omega)]
        simp
      change N.det = _
      rw [hN]
      congr 1
      ext r c
      exact congrArg₂ M
        (Fin.ext (by simp [e]; omega))
        (Fin.ext (by simp [e]; omega))

private theorem det_shifted_id_cols {R : Type*} [CommRing R] {l : ℕ}
    (S : Matrix (Fin l) (Fin l) R) :
    ∀ {q : ℕ} (N : Matrix (Fin (l + q)) (Fin (l + q)) R),
      (∀ (r c : Fin (l + q)), c.1 < q → N r c = if r.1 = l + c.1 then 1 else 0) →
      (∀ u v : Fin l, N ⟨u.1, by omega⟩ ⟨q + v.1, by omega⟩ = S u v) →
      N.det = (-1) ^ (q * l) * S.det
  | 0, N, _, hS => by
      let e : Fin (l + 0) ≃ Fin l := finCongr (Nat.add_zero l)
      have he : (S.submatrix e e).det = S.det := Matrix.det_submatrix_equiv_self e S
      rw [Nat.zero_mul, pow_zero, one_mul, ← he]
      congr 1
      ext r c
      simpa [e] using hS ⟨r.1, by omega⟩ ⟨c.1, by omega⟩
  | q + 1, N, hId, hS => by
      let e : Fin (l + (q + 1)) ≃ Fin ((l + q) + 1) := finCongr (by omega)
      let N' : Matrix (Fin ((l + q) + 1)) (Fin ((l + q) + 1)) R := N.submatrix e.symm e.symm
      have hdet : N.det = N'.det := (Matrix.det_submatrix_equiv_self e.symm N).symm
      rw [hdet, Matrix.det_succ_column_zero]
      let r₀ : Fin ((l + q) + 1) := ⟨l, by omega⟩
      have hsum : (∑ r : Fin ((l + q) + 1),
          (-1) ^ (r : ℕ) * N' r 0 * (N'.submatrix r.succAbove Fin.succ).det) =
          (-1) ^ l * (N'.submatrix r₀.succAbove Fin.succ).det := by
        rw [Finset.sum_eq_single r₀]
        · have h0 : N' r₀ 0 = 1 := by
            dsimp [N', e, r₀]
            rw [hId _ _ (by simp)]
            simp
          simp [r₀, h0]
        · intro r _ hr
          have hr' : r.1 ≠ l := fun h ↦ hr (Fin.ext h)
          have hNr : N' r 0 = 0 := by
            dsimp [N', e]
            rw [hId _ _ (by simp)]
            simp [hr']
          simp [hNr]
        · simp
      rw [hsum]
      let M : Matrix (Fin (l + q)) (Fin (l + q)) R := N'.submatrix r₀.succAbove Fin.succ
      have hM : M.det = (-1) ^ (q * l) * S.det := by
        apply det_shifted_id_cols S M
        · intro r c hc
          change N (e.symm (r₀.succAbove r)) (e.symm c.succ) = _
          rw [hId _ _ (by change c.1 + 1 < q + 1; omega)]
          have he_col : (e.symm c.succ).1 = c.1 + 1 := rfl
          by_cases hrl : r.1 < l
          · have hsucc : (r₀.succAbove r).1 = r.1 := by
              rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.mk_lt_mk.mpr hrl)]; rfl
            have he_row : (e.symm (r₀.succAbove r)).1 = r.1 := by
              change (r₀.succAbove r).1 = r.1; exact hsucc
            rw [he_row, he_col]
            rw [ite_eq_right_iff.mpr fun h ↦ by omega,
              ite_eq_right_iff.mpr fun h ↦ by omega]
          · have hsucc : (r₀.succAbove r).1 = r.1 + 1 := by
              rw [Fin.succAbove_of_le_castSucc _ _ (Fin.mk_le_mk.mpr (by omega))]; rfl
            have he_row : (e.symm (r₀.succAbove r)).1 = r.1 + 1 := by
              change (r₀.succAbove r).1 = r.1 + 1; exact hsucc
            rw [he_row, he_col]
            by_cases hrc : r.1 = l + c.1
            · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h,
                ite_eq_left_iff.mpr fun h ↦ absurd hrc h]
            · rw [ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hrc,
                ite_eq_right_iff.mpr fun h ↦ absurd h hrc]
        · intro u v
          change N (e.symm (r₀.succAbove ⟨u.1, by omega⟩))
            (e.symm (Fin.succ ⟨q + v.1, by omega⟩)) = S u v
          have hsucc : (r₀.succAbove ⟨u.1, by omega⟩).1 = u.1 := by
            rw [Fin.succAbove_of_castSucc_lt _ _
              (Fin.mk_lt_mk.mpr (by change u.1 < l; exact u.2))]
            rfl
          have hrow : e.symm (r₀.succAbove ⟨u.1, by omega⟩) = ⟨u.1, by omega⟩ := by
            ext; change (r₀.succAbove ⟨u.1, by omega⟩).1 = u.1; exact hsucc
          have hcol : e.symm (Fin.succ ⟨q + v.1, by omega⟩) = ⟨(q + 1) + v.1, by omega⟩ := by
            ext; change q + v.1 + 1 = q + 1 + v.1; omega
          rw [hrow, hcol]
          exact hS u v
      change (-1) ^ l * M.det = _
      rw [hM, ← mul_assoc, ← pow_add, show l + q * l = (q + 1) * l by ring]

/-- General signed identity relating the $I_{ij}$-Plücker minor of $[I_k \mid Y]$ over any
commutative ring $R$ to the contiguous solid boundary minor of $Y$. -/
theorem openCellLift_pluckerMinor_grassmannianClusterEmb {R : Type*} [CommRing R] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (Y : Matrix (Fin k) (Fin (n - k)) R)
    (i : Fin k) (j : Fin (n - k)) :
    (openCellLift Y).pluckerMinor (grassmannianClusterEmb hk hkn i j) =
      (-1) ^ ((k - 1 - i.1) * solidMinorSize k n i j) * solidBoundaryMinor Y i j := by
  rw [grassmannianClusterEmb_eq_explicit, Matrix.pluckerMinor_def]
  let l := solidMinorSize k n i j
  let a := i.1 + 1 - l
  let q := k - 1 - i.1
  have hli : l ≤ i.1 + 1 := solidMinorSize_le_row i j
  have hlj : l ≤ n - k - j.1 := solidMinorSize_le_col i j
  have hak : a + (l + q) = k := by dsimp [a, q]; omega
  let e₁ : Fin (a + (l + q)) ≃ Fin k := finCongr hak
  let M₀ := (openCellLift Y).pluckerSubmatrix (grassmannianClusterExplicitEmb hkn i j)
  have he₁ : (M₀.submatrix e₁ e₁).det = M₀.det := Matrix.det_submatrix_equiv_self e₁ M₀
  change M₀.det = _
  rw [← he₁]
  have hdrop : (M₀.submatrix e₁ e₁).det =
      ((M₀.submatrix e₁ e₁).submatrix (Fin.natAdd a) (Fin.natAdd a)).det := by
    apply det_drop_topLeft_id
    intro r c hc
    change openCellLift Y (e₁ r) (grassmannianClusterExplicitFun hkn i j (e₁ c)) = _
    have hce : (e₁ c).1 < a := by simpa [e₁] using hc
    dsimp only [grassmannianClusterExplicitFun]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hce h]
    rw [openCellLift_apply, dite_eq_left_iff.mpr fun h ↦ absurd (by omega : (e₁ c).1 < k) h]
    change (if (e₁ r).1 = (e₁ c).1 then 1 else 0) = if r.1 = c.1 then 1 else 0
    simp [e₁]
  rw [hdrop]
  apply det_shifted_id_cols (solidBoundarySubmatrix Y i j)
  · intro r c hc
    change openCellLift Y (e₁ (Fin.natAdd a r))
      (grassmannianClusterExplicitFun hkn i j (e₁ (Fin.natAdd a c))) = _
    have hcer : (e₁ (Fin.natAdd a r)).1 = a + r.1 := by simp [e₁, Fin.natAdd]
    have hcec : (e₁ (Fin.natAdd a c)).1 = a + c.1 := by simp [e₁, Fin.natAdd]
    dsimp only [grassmannianClusterExplicitFun]
    have hca : ¬ (e₁ (Fin.natAdd a c)).1 < i.1 + 1 - l := by rw [hcec]; dsimp [a]; omega
    have hckl : (e₁ (Fin.natAdd a c)).1 < k - l := by rw [hcec]; dsimp [a, q] at *; omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hca, ite_eq_left_iff.mpr fun h ↦ absurd hckl h,
      openCellLift_apply,
      dite_eq_left_iff.mpr fun h ↦ absurd (by rw [hcec]; dsimp [a, q] at *; omega :
        (e₁ (Fin.natAdd a c)).1 + l < k) h]
    change (if (e₁ (Fin.natAdd a r)).1 = (e₁ (Fin.natAdd a c)).1 + l then 1 else 0) =
      if r.1 = l + c.1 then 1 else 0
    rw [hcer, hcec]
    by_cases hrc : r.1 = l + c.1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h,
        ite_eq_left_iff.mpr fun h ↦ absurd hrc h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hrc,
        ite_eq_right_iff.mpr fun h ↦ absurd h hrc]
  · intro u v
    change openCellLift Y (e₁ (Fin.natAdd a ⟨u.1, by omega⟩))
      (grassmannianClusterExplicitFun hkn i j (e₁ (Fin.natAdd a ⟨q + v.1, by omega⟩))) = _
    have hcer : (e₁ (Fin.natAdd a ⟨u.1, by omega⟩)).1 = a + u.1 := by simp [e₁, Fin.natAdd]
    have hcec : (e₁ (Fin.natAdd a ⟨q + v.1, by omega⟩)).1 = a + (q + v.1) := by
      simp [e₁, Fin.natAdd]
    dsimp only [grassmannianClusterExplicitFun]
    have hva : ¬ (e₁ (Fin.natAdd a ⟨q + v.1, by omega⟩)).1 < i.1 + 1 - l := by
      rw [hcec]; dsimp [a]; omega
    have hvkl : ¬ (e₁ (Fin.natAdd a ⟨q + v.1, by omega⟩)).1 < k - l := by
      rw [hcec]; dsimp [a, q]; omega
    have hnotk : ¬ (j.1 + k + ((e₁ (Fin.natAdd a ⟨q + v.1, by omega⟩)).1 - (k - l))) < k := by
      omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hva,
      ite_eq_right_iff.mpr fun h ↦ absurd h hvkl,
      openCellLift_apply, solidBoundarySubmatrix_apply]
    split_ifs with hcond hcond2
    · exact absurd (by simpa using hcond) hnotk
    · exact absurd (by simpa using hcond) hnotk
    · refine congrArg₂ Y (Fin.ext ?_) (Fin.ext ?_)
      · change (e₁ (Fin.natAdd a ⟨u.1, _⟩)).1 = i.1 + 1 - solidMinorSize k n i j + u.1
        rw [hcer]
      · change (j.1 + k +
            ((e₁ (Fin.natAdd a ⟨q + v.1, _⟩)).1 - (k - solidMinorSize k n i j))) - k =
          j.1 + v.1
        rw [hcec]; dsimp [a, q]; omega

/-- Each initial cluster polynomial `initClusterPoly K hk hkn i j` equals
$(-1)^{(k - 1 - i) \cdot l}$ times the $l \times l$ contiguous solid boundary minor of the generic
coordinate matrix $Y = (X_{(r, c)})$, where $l = \min(i + 1, n - k - j)$. -/
theorem initClusterPoly_eq_sign_mul_solidBoundaryMinor (K : Type*) [CommRing K] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (i : Fin k) (j : Fin (n - k)) :
    initClusterPoly K hk hkn i j =
      (-1) ^ ((k - 1 - i.1) * solidMinorSize k n i j) *
        solidBoundaryMinor (Matrix.of fun r c ↦ MvPolynomial.X (r, c)) i j := by
  rw [initClusterPoly_def, openCellPlucker_def, genericOpenCellMatrix_def]
  exact openCellLift_pluckerMinor_grassmannianClusterEmb hk hkn _ i j

/-- Over any nontrivial commutative ring $K$, every initial cluster polynomial
`initClusterPoly K hk hkn i j` is nonzero. -/
theorem initClusterPoly_ne_zero (K : Type*) [CommRing K] [Nontrivial K] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (i : Fin k) (j : Fin (n - k)) :
    initClusterPoly K hk hkn i j ≠ 0 := by
  let l := solidMinorSize k n i j
  let a := i.1 + 1 - l
  let Y₀ : Matrix (Fin k) (Fin (n - k)) K :=
    Matrix.of fun r c ↦
      if a ≤ r.1 ∧ r.1 < a + l ∧ j.1 ≤ c.1 ∧ c.1 < j.1 + l ∧ r.1 - a = c.1 - j.1 then 1 else 0
  let φ : OpenCellPoly K k n →+* K := MvPolynomial.eval fun p ↦ Y₀ p.1 p.2
  intro hzero
  have heval : φ (initClusterPoly K hk hkn i j) = 0 := by rw [hzero, map_zero]
  rw [initClusterPoly_eq_sign_mul_solidBoundaryMinor, map_mul, ← solidBoundaryMinor_map] at heval
  have hY : (Matrix.of fun r c ↦ MvPolynomial.X (r, c)).map φ = Y₀ := by
    ext r c
    simp [φ]
  rw [hY] at heval
  have hsub : solidBoundarySubmatrix Y₀ i j = 1 := by
    ext u v
    rw [solidBoundarySubmatrix_apply, Matrix.one_apply]
    dsimp [Y₀, a, l]
    have hu := u.2
    have hv := v.2
    by_cases huv : u = v
    · subst huv
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨Nat.le_add_right _ _, Nat.add_lt_add_left u.2 _,
        Nat.le_add_right _ _, Nat.add_lt_add_left u.2 _, by omega⟩ h,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · have huv' : u.1 ≠ v.1 := Fin.val_ne_of_ne huv
      have hnot :
          ¬ (i.1 + 1 - solidMinorSize k n i j ≤ i.1 + 1 - solidMinorSize k n i j + u.1 ∧
            i.1 + 1 - solidMinorSize k n i j + u.1 <
              i.1 + 1 - solidMinorSize k n i j + solidMinorSize k n i j ∧
            j.1 ≤ j.1 + v.1 ∧ j.1 + v.1 < j.1 + solidMinorSize k n i j ∧
            i.1 + 1 - solidMinorSize k n i j + u.1 - (i.1 + 1 - solidMinorSize k n i j) =
              j.1 + v.1 - j.1) := by
        omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, ite_eq_right_iff.mpr fun h ↦ absurd h huv]
  rw [solidBoundaryMinor_def, hsub, Matrix.det_one, mul_one] at heval
  have hunit : IsUnit (φ ((-1) ^ ((k - 1 - i.1) * l))) := by
    rw [map_pow, map_neg, map_one]
    exact IsUnit.pow _ isUnit_one.neg
  exact hunit.ne_zero heval

end OpenCellMinors

end Papers.arxiv_0909_0361
