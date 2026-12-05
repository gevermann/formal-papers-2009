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

public import TauCeti.Algebra.Cluster.ExchangeMatrix.Mutation
public import PaperLib.Algebra.QuantizationMomentumMap.PoissonAlgebra
public import PaperLib.RingTheory.Poisson.Basic.Subalgebra
public import PaperLib.RingTheory.Poisson.Localization
public import PaperLib.RingTheory.Poisson.Polynomial.Biderivation
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Extended Cluster Seeds and Log-Canonical Poisson Brackets

Formalizes geometric-type cluster seeds, matrix and seed mutations, ambient rational function
fields, and log-canonical Poisson brackets from the first half of Section 2.1 of Gekhtman, Shapiro,
Stolin, and Vainshtein, `arXiv:0909.0361v1` (`poisongrass2.tex`, lines 265–354), under standard
Lean axioms.

## Main declarations
* `Papers.«arxiv-0909.0361».extMatrixOfExchange`, `IsSkewPrincipal`, `mutColMatrix`, `mutRowMatrix`
* `Papers.«arxiv-0909.0361».ExtendedSeed`, `ExtendedSeed.mutate`, `ExtendedSeed.mutateWord`,
  `ExtendedSeed.clusterAlgebra`, `ExtendedSeed.mapAlgEquiv`, `prod_zpow_mutColMatrix`
* `Papers.«arxiv-0909.0361».AmbientField`, `stdExtendedCluster`, `stdExtendedSeed`,
  `stdExtendedSeed_mutateWord_x_ne_zero`
* `Papers.«arxiv-0909.0361».IsLogCanonicalOn`, `IsClusterCompatible`, `logCanonicalPolyBracket`,
  `logCanonicalRatBracket`, `logRatioMatrix`, `logRatioMatrix_zpow_prod`,
  `isLogCanonicalOn_zpow_prod`
* `Papers.«arxiv-0909.0361».exists_halfInt_isClusterCompatible_notMem_intCast`: genuine mutating
  seed witness over `ℚ` whose compatible bracket has initial entry $1/2 \notin \mathbb{Z}$.

## Source correspondence
* `poisongrass2.tex`, lines 273–339: geometric-type extended seeds, exchange relations, matrix
  mutations, and cluster algebras inside the ambient rational function field.
* `poisongrass2.tex`, lines 341–354: log-canonical Poisson brackets and cluster compatibility.

## Formalization notes
* Line 349 prints $\omega_{ij} \in \mathbb{Z}$ in the definition of cluster compatibility, whereas
  Theorem 2.1 (line 376), Proposition 2.2 (line 411, arbitrary scalar multiples and continuous
  skew-symmetric $V$), and Section 4 Eq. (4.1) ($\pm \tfrac{1}{2}$ entries) require constants in the
  ground field $K$ (`[GSV1, Def. 1.2]`); `IsLogCanonicalOn` takes coefficients in $K$, and
  `exists_halfInt_isClusterCompatible_notMem_intCast` exhibits a mutating compatible bracket with
  $\omega_{01} = 1/2 \notin \mathbb{Z}$.
-/

public section

namespace Papers.arxiv_0909_0361

open Matrix

section MatrixMutation
variable {M I : Type*} {row : M ↪ I}

/-- The $M \times I$ extended exchange matrix $\widetilde{B} = E.\mathrm{matrix}^T$. -/
def extMatrixOfExchange (E : TauCeti.ExchangeMatrix row) : Matrix M I ℤ := E.matrixᵀ
theorem extMatrixOfExchange_def (E : TauCeti.ExchangeMatrix row) :
    extMatrixOfExchange E = E.matrixᵀ := by rfl
@[simp, grind =] theorem extMatrixOfExchange_apply (E : TauCeti.ExchangeMatrix row) (k : M)
    (i : I) : extMatrixOfExchange E k i = E.matrix i k := by rfl
theorem extMatrixOfExchange_row_self (E : TauCeti.ExchangeMatrix row) (k : M) :
    extMatrixOfExchange E k (row k) = 0 := E.matrix_row_self k

private lemma posPart_mul_sub_negPart_mul_eq_half (a b : ℤ) :
    a⁺ * b⁺ - a⁻ * b⁻ = (|a| * b + a * |b|) / 2 := by
  rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb
  · rw [posPart_eq_self.mpr ha, posPart_eq_self.mpr hb, negPart_eq_zero.mpr ha,
      abs_of_nonneg ha, abs_of_nonneg hb]; omega
  · rw [posPart_eq_self.mpr ha, posPart_eq_zero.mpr hb.le, negPart_eq_zero.mpr ha,
      abs_of_nonneg ha, abs_of_neg hb]; ring_nf; omega
  · rw [posPart_eq_zero.mpr ha.le, negPart_eq_zero.mpr hb, abs_of_neg ha, abs_of_nonneg hb]
    ring_nf; omega
  · rw [posPart_eq_zero.mpr ha.le, negPart_eq_neg.mpr ha.le, negPart_eq_neg.mpr hb.le,
      abs_of_neg ha, abs_of_neg hb]; ring_nf; omega

/-- Positive-part mutation formula for `extMatrixOfExchange (E.mutation k)`. -/
theorem extMatrixOfExchange_mutation_apply_posPart [DecidableEq M] [DecidableEq I]
    (E : TauCeti.ExchangeMatrix row) (k i : M) (j : I) :
    extMatrixOfExchange (E.mutation k) i j =
      if i = k ∨ j = row k then -extMatrixOfExchange E i j
      else extMatrixOfExchange E i j +
        (extMatrixOfExchange E i (row k))⁺ * (extMatrixOfExchange E k j)⁺ -
        (extMatrixOfExchange E i (row k))⁻ * (extMatrixOfExchange E k j)⁻ := by
  rw [extMatrixOfExchange_apply, E.mutation_matrix, TauCeti.matrixMutation_apply]
  by_cases h : i = k ∨ j = row k
  · simp [h, h.symm]
  · have h' : ¬ (j = row k ∨ i = k) := fun hj ↦ h hj.symm
    simp only [h, h', ↓reduceIte, extMatrixOfExchange_apply]; ring

/-- Matrix mutation formula for `extMatrixOfExchange (E.mutation k)` in absolute-value form. -/
theorem extMatrixOfExchange_mutation_apply [DecidableEq M] [DecidableEq I]
    (E : TauCeti.ExchangeMatrix row) (k i : M) (j : I) :
    extMatrixOfExchange (E.mutation k) i j =
      if i = k ∨ j = row k then -extMatrixOfExchange E i j
      else extMatrixOfExchange E i j +
        (|extMatrixOfExchange E i (row k)| * extMatrixOfExchange E k j +
          extMatrixOfExchange E i (row k) * |extMatrixOfExchange E k j|) / 2 := by
  rw [extMatrixOfExchange_mutation_apply_posPart]; split_ifs with h
  · rfl
  · rw [add_sub_assoc, posPart_mul_sub_negPart_mul_eq_half]

/-- Skew-symmetry of the principal block `E.matrix.submatrix row id`. -/
def IsSkewPrincipal (E : TauCeti.ExchangeMatrix row) : Prop :=
  ∀ a b : M, E.matrix (row a) b = -E.matrix (row b) a
theorem isSkewPrincipal_def (E : TauCeti.ExchangeMatrix row) :
    IsSkewPrincipal E = ∀ a b : M, E.matrix (row a) b = -E.matrix (row b) a := by rfl
@[simp, grind =] theorem isSkewPrincipal_iff (E : TauCeti.ExchangeMatrix row) :
    IsSkewPrincipal E ↔ ∀ a b : M, E.matrix (row a) b = -E.matrix (row b) a := by rfl

theorem IsSkewPrincipal.extMatrixOfExchange_row {E : TauCeti.ExchangeMatrix row}
    (h : IsSkewPrincipal E) (a b : M) :
    extMatrixOfExchange E a (row b) = -extMatrixOfExchange E b (row a) := h b a

/-- Skew-symmetry of the principal block is preserved by exchange-matrix mutation. -/
theorem IsSkewPrincipal.mutation [DecidableEq M] [DecidableEq I] {E : TauCeti.ExchangeMatrix row}
    (h : IsSkewPrincipal E) (k : M) : IsSkewPrincipal (E.mutation k) := by
  have hs : (E.matrix.submatrix row id).IsSkewSymmetrizer (fun _ ↦ 1) :=
    ⟨fun _ ↦ Int.one_pos, fun a b ↦ by simp [h a b]⟩
  have hs' := hs.matrixMutation k
  rw [TauCeti.matrixMutation_refl_submatrix_row, ← E.mutation_matrix] at hs'
  exact fun a b ↦ by simpa using hs'.mul_apply a b

/-- Right column-operation matrix $E_{k,+} \in \mathrm{Mat}_{I \times I}(\mathbb{Z})$. -/
def mutColMatrix [DecidableEq I] (wB : Matrix M I ℤ) (row : M ↪ I) (k : M) : Matrix I I ℤ :=
  Matrix.of fun i r ↦
    if i = row k then (if r = row k then -1 else (wB k r)⁺) else (if i = r then 1 else 0)
theorem mutColMatrix_def [DecidableEq I] (wB : Matrix M I ℤ) (row : M ↪ I) (k : M) :
    mutColMatrix wB row k = Matrix.of fun i r ↦
      if i = row k then (if r = row k then -1 else (wB k r)⁺) else (if i = r then 1 else 0) := by
  rfl
@[simp, grind =] theorem mutColMatrix_apply [DecidableEq I] (wB : Matrix M I ℤ) (row : M ↪ I)
    (k : M) (i r : I) : mutColMatrix wB row k i r =
      if i = row k then (if r = row k then -1 else (wB k r)⁺) else (if i = r then 1 else 0) := by
  rfl

/-- Left row-operation matrix $J_{k,+} \in \mathrm{Mat}_{M \times M}(\mathbb{Z})$. -/
def mutRowMatrix [DecidableEq M] (wB : Matrix M I ℤ) (row : M ↪ I) (k : M) : Matrix M M ℤ :=
  Matrix.of fun i a ↦
    if i = a then (if i = k then -1 else 1) else (if a = k then (wB i (row k))⁻ else 0)
theorem mutRowMatrix_def [DecidableEq M] (wB : Matrix M I ℤ) (row : M ↪ I) (k : M) :
    mutRowMatrix wB row k = Matrix.of fun i a ↦
      if i = a then (if i = k then -1 else 1) else (if a = k then (wB i (row k))⁻ else 0) := by
  rfl
@[simp, grind =] theorem mutRowMatrix_apply [DecidableEq M] (wB : Matrix M I ℤ) (row : M ↪ I)
    (k : M) (i a : M) : mutRowMatrix wB row k i a =
      if i = a then (if i = k then -1 else 1) else (if a = k then (wB i (row k))⁻ else 0) := by
  rfl

/-- The matrix `mutColMatrix wB row k` is an involution. -/
theorem mutColMatrix_mul_self [Fintype I] [DecidableEq I] (wB : Matrix M I ℤ) (row : M ↪ I)
    (k : M) : mutColMatrix wB row k * mutColMatrix wB row k = 1 := by
  ext i r; rw [Matrix.mul_apply, Matrix.one_apply]; by_cases hi : i = row k
  · subst hi; by_cases hr : row k = r
    · subst hr; rw [Finset.sum_eq_single (row k)]; · simp
      · intro s _ hs; simp [hs]
      · simp
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (row k)),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hr, Finset.mem_univ r⟩),
        Finset.sum_eq_zero]
      · simp [hr, Ne.symm hr]
      · intro s hs
        simp [(Finset.mem_erase.mp hs).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1]
  · rw [Finset.sum_eq_single i]; · simp [hi]
    · intro s _ hsi; simp [hi, Ne.symm hsi]
    · simp

/-- Matrix mutation factorization $\mu_k(\widetilde{B}) = J_{k,+} \widetilde{B} E_{k,+}$. -/
theorem extMatrixOfExchange_mutation_eq_mul [Fintype M] [DecidableEq M] [Fintype I]
    [DecidableEq I] (E : TauCeti.ExchangeMatrix row) (k : M) :
    extMatrixOfExchange (E.mutation k) =
      mutRowMatrix (extMatrixOfExchange E) row k * extMatrixOfExchange E *
        mutColMatrix (extMatrixOfExchange E) row k := by
  let wB := extMatrixOfExchange E; have hkk : wB k (row k) = 0 := E.matrix_row_self k
  have hRow : ∀ (i : M) (s : I), (mutRowMatrix wB row k * wB) i s =
      if i = k then -wB k s else wB i s + (wB i (row k))⁻ * wB k s := fun i s ↦ by
    rw [Matrix.mul_apply]; by_cases hik : i = k
    · subst hik; rw [Finset.sum_eq_single i]; · simp
      · intro a _ hai; simp [Ne.symm hai, hai]
      · simp
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ k⟩),
        Finset.sum_eq_zero]
      · simp [hik]
      · intro a ha; simp [Ne.symm (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1,
          (Finset.mem_erase.mp ha).1]
  ext i r; rw [extMatrixOfExchange_mutation_apply_posPart, Matrix.mul_apply]
  change (if i = k ∨ r = row k then -wB i r
    else wB i r + (wB i (row k))⁺ * (wB k r)⁺ - (wB i (row k))⁻ * (wB k r)⁻) =
    ∑ s : I, (mutRowMatrix wB row k * wB) i s * mutColMatrix wB row k s r
  by_cases hr : r = row k
  · subst hr; rw [Finset.sum_eq_single (row k)]
    · rw [hRow i (row k), mutColMatrix_apply]; by_cases hik : i = k <;> simp [hik, hkk]
    · intro s _ hs; simp [hs]
    · simp
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (row k)),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩),
      Finset.sum_eq_zero, add_zero]
    · rw [hRow i (row k), hRow i r]; by_cases hik : i = k
      · subst hik; simp [hr, hkk]
      · simp only [hik, hr, or_self, ↓reduceIte, mutColMatrix_apply, hkk, mul_zero, add_zero,
          mul_one]
        have h1 := (posPart_sub_negPart (wB i (row k))).symm
        have h2 := (posPart_sub_negPart (wB k r)).symm
        linear_combination -(wB k r)⁺ * h1 - (wB i (row k))⁻ * h2
    · intro s hs
      simp [(Finset.mem_erase.mp hs).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1]

end MatrixMutation

section ExtendedSeeds
variable {M I : Type*}

/-- Extended seed of geometric type along `row : M ↪ I` in `F`. -/
@[ext] structure ExtendedSeed (row : M ↪ I) (F : Type*) where
  /-- Extended cluster tuple combining mutable and frozen variables. -/
  x : I → F
  /-- Underlying extended exchange matrix. -/
  E : TauCeti.ExchangeMatrix row

/-- Positive-part exchange monomial $\prod_{b_{ki} > 0} x_i^{b_{ki}}$. -/
def extPosMonomial [Fintype I] {F : Type*} [CommSemiring F] (x : I → F) (wB : Matrix M I ℤ)
    (k : M) : F := ∏ i : I, x i ^ (wB k i)⁺.toNat
theorem extPosMonomial_def [Fintype I] {F : Type*} [CommSemiring F] (x : I → F)
    (wB : Matrix M I ℤ) (k : M) : extPosMonomial x wB k = ∏ i : I, x i ^ (wB k i)⁺.toNat := by rfl

/-- Negative-part exchange monomial $\prod_{b_{ki} < 0} x_i^{-b_{ki}}$. -/
def extNegMonomial [Fintype I] {F : Type*} [CommSemiring F] (x : I → F) (wB : Matrix M I ℤ)
    (k : M) : F := ∏ i : I, x i ^ (wB k i)⁻.toNat
theorem extNegMonomial_def [Fintype I] {F : Type*} [CommSemiring F] (x : I → F)
    (wB : Matrix M I ℤ) (k : M) : extNegMonomial x wB k = ∏ i : I, x i ^ (wB k i)⁻.toNat := by rfl

/-- Exchange binomial $\prod_{b_{ki} > 0} x_i^{b_{ki}} + \prod_{b_{ki} < 0} x_i^{-b_{ki}}$. -/
def extExchangeBinomial [Fintype I] {F : Type*} [CommSemiring F] (x : I → F)
    (wB : Matrix M I ℤ) (k : M) : F := extPosMonomial x wB k + extNegMonomial x wB k
theorem extExchangeBinomial_def [Fintype I] {F : Type*} [CommSemiring F] (x : I → F)
    (wB : Matrix M I ℤ) (k : M) :
    extExchangeBinomial x wB k = extPosMonomial x wB k + extNegMonomial x wB k := by rfl

/-- Laurent monomial evaluation of rows of `mutColMatrix wB row k`. -/
theorem prod_zpow_mutColMatrix [Fintype I] [DecidableEq I] {F : Type*} [Field F]
    (x : I → F) {wB : Matrix M I ℤ} (row : M ↪ I) {k : M} (hkk : wB k (row k) = 0) (r : I) :
    (∏ i : I, x i ^ mutColMatrix wB row k r i) =
      if r = row k then (x (row k))⁻¹ * extPosMonomial x wB k else x r := by
  by_cases hr : r = row k
  · subst hr; simp only [↓reduceIte, extPosMonomial_def]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (row k)),
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ x i ^ (wB k i)⁺.toNat)
        (Finset.mem_univ (row k))]
    simp only [mutColMatrix_apply, ↓reduceIte, zpow_neg_one, hkk, posPart_zero, Int.toNat_zero,
      pow_zero, one_mul]
    refine congrArg ((x (row k))⁻¹ * ·) (Finset.prod_congr rfl fun i hi ↦ ?_)
    have hik : i ≠ row k := (Finset.mem_erase.mp hi).1
    simp only [hik, ↓reduceIte]
    rw [← zpow_natCast, Int.toNat_of_nonneg (posPart_nonneg (wB k i))]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hr h).elim, Finset.prod_eq_single r]
    · simp [hr]
    · intro i _ hir; simp [hr, Ne.symm hir]
    · simp

section SeedOps
variable [Fintype I] [DecidableEq M] [DecidableEq I] {row : M ↪ I} {F : Type*} [Field F]

/-- Single-step mutation of an extended seed in mutable direction `k : M`. -/
def ExtendedSeed.mutate (s : ExtendedSeed row F) (k : M) : ExtendedSeed row F where
  x i := if i = row k then (s.x (row k))⁻¹ * extExchangeBinomial s.x (extMatrixOfExchange s.E) k
    else s.x i
  E := s.E.mutation k
theorem ExtendedSeed.mutate_def (s : ExtendedSeed row F) (k : M) :
    s.mutate k = ⟨fun i ↦ if i = row k
      then (s.x (row k))⁻¹ * extExchangeBinomial s.x (extMatrixOfExchange s.E) k else s.x i,
      s.E.mutation k⟩ := by rfl
@[simp, grind =] theorem ExtendedSeed.mutate_E (s : ExtendedSeed row F) (k : M) :
    (s.mutate k).E = s.E.mutation k := by rfl
@[simp, grind =] theorem ExtendedSeed.mutate_x_apply (s : ExtendedSeed row F) (k : M) (i : I) :
    (s.mutate k).x i =
      if i = row k then (s.x (row k))⁻¹ * extExchangeBinomial s.x (extMatrixOfExchange s.E) k
      else s.x i := by rfl
theorem ExtendedSeed.mutate_x_row_same (s : ExtendedSeed row F) (k : M) :
    (s.mutate k).x (row k) =
      (s.x (row k))⁻¹ * extExchangeBinomial s.x (extMatrixOfExchange s.E) k := by simp
theorem ExtendedSeed.mutate_x_of_ne (s : ExtendedSeed row F) (k : M) {i : I} (hi : i ≠ row k) :
    (s.mutate k).x i = s.x i := by simp [hi]
theorem ExtendedSeed.mul_mutate_x_row_same {s : ExtendedSeed row F} {k : M}
    (hx : s.x (row k) ≠ 0) :
    s.x (row k) * (s.mutate k).x (row k) = extExchangeBinomial s.x (extMatrixOfExchange s.E) k :=
  by rw [mutate_x_row_same, ← mul_assoc, mul_inv_cancel₀ hx, one_mul]

/-- Iterated mutation of an extended seed along a word `w : List M`. -/
def ExtendedSeed.mutateWord (s : ExtendedSeed row F) (w : List M) : ExtendedSeed row F :=
  w.foldl ExtendedSeed.mutate s
theorem ExtendedSeed.mutateWord_def (s : ExtendedSeed row F) (w : List M) :
    s.mutateWord w = w.foldl ExtendedSeed.mutate s := by rfl
@[simp, grind =] theorem ExtendedSeed.mutateWord_nil (s : ExtendedSeed row F) :
    s.mutateWord [] = s := by rfl
@[simp, grind =] theorem ExtendedSeed.mutateWord_cons (s : ExtendedSeed row F) (k : M)
    (w : List M) : s.mutateWord (k :: w) = (s.mutate k).mutateWord w := by rfl
theorem ExtendedSeed.mutateWord_singleton (s : ExtendedSeed row F) (k : M) :
    s.mutateWord [k] = s.mutate k := by rfl
theorem ExtendedSeed.mutateWord_append (s : ExtendedSeed row F) (w₁ w₂ : List M) :
    s.mutateWord (w₁ ++ w₂) = (s.mutateWord w₁).mutateWord w₂ := by exact List.foldl_append

theorem ExtendedSeed.mutateWord_x_of_notMem_range (s : ExtendedSeed row F) (w : List M) {i : I}
    (hi : i ∉ Set.range row) : (s.mutateWord w).x i = s.x i := by
  induction w generalizing s with
  | nil => rfl
  | cons k w ih => rw [mutateWord_cons, ih, mutate_x_of_ne _ _ (fun h ↦ hi ⟨k, h.symm⟩)]

theorem ExtendedSeed.isSkewPrincipal_mutateWord {s : ExtendedSeed row F} (h : IsSkewPrincipal s.E)
    (w : List M) : IsSkewPrincipal (s.mutateWord w).E := by
  induction w generalizing s with | nil => exact h | cons k w ih => exact ih (h.mutation k)

/-- Generating set of the geometric-type cluster algebra associated to `s₀`. -/
def ExtendedSeed.clusterGenerators (s₀ : ExtendedSeed row F) : Set F :=
  {z | ∃ (w : List M) (i : I), (s₀.mutateWord w).x i = z} ∪
    {z | ∃ j ∉ Set.range row, (s₀.x j)⁻¹ = z}
theorem ExtendedSeed.clusterGenerators_def (s₀ : ExtendedSeed row F) :
    s₀.clusterGenerators = {z | ∃ (w : List M) (i : I), (s₀.mutateWord w).x i = z} ∪
      {z | ∃ j ∉ Set.range row, (s₀.x j)⁻¹ = z} := by rfl
@[simp, grind =] theorem ExtendedSeed.mem_clusterGenerators_iff (s₀ : ExtendedSeed row F) {z : F} :
    z ∈ s₀.clusterGenerators ↔ (∃ (w : List M) (i : I), (s₀.mutateWord w).x i = z) ∨
      ∃ j ∉ Set.range row, (s₀.x j)⁻¹ = z := by rfl

/-- Geometric-type cluster algebra $\mathcal{A}(\widetilde{B}) \subseteq F$ over `R`. -/
def ExtendedSeed.clusterAlgebra (R : Type*) [CommSemiring R] [Algebra R F]
    (s₀ : ExtendedSeed row F) : Subalgebra R F := Algebra.adjoin R s₀.clusterGenerators
theorem ExtendedSeed.clusterAlgebra_def (R : Type*) [CommSemiring R] [Algebra R F]
    (s₀ : ExtendedSeed row F) : s₀.clusterAlgebra R = Algebra.adjoin R s₀.clusterGenerators := by
  rfl
theorem ExtendedSeed.mutateWord_x_mem_clusterAlgebra (R : Type*) [CommSemiring R] [Algebra R F]
    (s₀ : ExtendedSeed row F) (w : List M) (i : I) :
    (s₀.mutateWord w).x i ∈ s₀.clusterAlgebra R :=
  Algebra.subset_adjoin ((mem_clusterGenerators_iff s₀).mpr (Or.inl ⟨w, i, rfl⟩))
theorem ExtendedSeed.inv_frozen_mem_clusterAlgebra (R : Type*) [CommSemiring R] [Algebra R F]
    (s₀ : ExtendedSeed row F) {j : I} (hj : j ∉ Set.range row) :
    (s₀.x j)⁻¹ ∈ s₀.clusterAlgebra R :=
  Algebra.subset_adjoin ((mem_clusterGenerators_iff s₀).mpr (Or.inr ⟨j, hj, rfl⟩))

end SeedOps

section MapEquiv
variable {K F F' : Type*} [CommSemiring K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
  {row : M ↪ I}

/-- Image of an extended seed along a `K`-algebra equivalence `φ : F ≃ₐ[K] F'`. -/
def ExtendedSeed.mapAlgEquiv (φ : F ≃ₐ[K] F') (s : ExtendedSeed row F) : ExtendedSeed row F' :=
  ⟨φ ∘ s.x, s.E⟩
theorem ExtendedSeed.mapAlgEquiv_def (φ : F ≃ₐ[K] F') (s : ExtendedSeed row F) :
    s.mapAlgEquiv φ = ⟨φ ∘ s.x, s.E⟩ := by rfl
@[simp, grind =] theorem ExtendedSeed.mapAlgEquiv_x_apply (φ : F ≃ₐ[K] F')
    (s : ExtendedSeed row F) (i : I) : (s.mapAlgEquiv φ).x i = φ (s.x i) := by rfl
@[simp, grind =] theorem ExtendedSeed.mapAlgEquiv_E (φ : F ≃ₐ[K] F') (s : ExtendedSeed row F) :
    (s.mapAlgEquiv φ).E = s.E := by rfl

theorem ExtendedSeed.mapAlgEquiv_mutate [Fintype I] [DecidableEq M] [DecidableEq I]
    (φ : F ≃ₐ[K] F') (s : ExtendedSeed row F) (k : M) :
    (s.mapAlgEquiv φ).mutate k = (s.mutate k).mapAlgEquiv φ := by
  refine ExtendedSeed.ext (funext fun i ↦ ?_) (by simp)
  simp only [mutate_x_apply, mapAlgEquiv_x_apply, mapAlgEquiv_E]; split_ifs with hi
  · simp [extExchangeBinomial_def, extPosMonomial_def, extNegMonomial_def]
  · rfl

theorem ExtendedSeed.mapAlgEquiv_mutateWord [Fintype I] [DecidableEq M] [DecidableEq I]
    (φ : F ≃ₐ[K] F') (s : ExtendedSeed row F) (w : List M) :
    (s.mapAlgEquiv φ).mutateWord w = (s.mutateWord w).mapAlgEquiv φ := by
  induction w generalizing s with
  | nil => rfl
  | cons k w ih => rw [mutateWord_cons, mapAlgEquiv_mutate, ih, mutateWord_cons]

end MapEquiv
end ExtendedSeeds

section AmbientField

/-- Ambient rational function field $\mathcal{F} = \mathrm{Frac}(K[X_i : i \in I])$. -/
abbrev AmbientField (K : Type*) [CommRing K] (I : Type*) : Type _ :=
  FractionRing (MvPolynomial I K)

/-- Canonical initial extended cluster `i ↦ X_i` inside `AmbientField K I`. -/
noncomputable def stdExtendedCluster (K : Type*) [CommRing K] (I : Type*) (i : I) :
    AmbientField K I := algebraMap (MvPolynomial I K) (AmbientField K I) (MvPolynomial.X i)
theorem stdExtendedCluster_def (K : Type*) [CommRing K] (I : Type*) : stdExtendedCluster K I =
    fun i ↦ algebraMap (MvPolynomial I K) (AmbientField K I) (MvPolynomial.X i) := by rfl
@[simp, grind =] theorem stdExtendedCluster_apply (K : Type*) [CommRing K] (I : Type*) (i : I) :
    stdExtendedCluster K I i =
      algebraMap (MvPolynomial I K) (AmbientField K I) (MvPolynomial.X i) := by rfl
theorem stdExtendedCluster_ne_zero {K I : Type*} [Field K] (i : I) :
    stdExtendedCluster K I i ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (MvPolynomial.X_ne_zero i)

/-- Standard initial extended seed `(X, E)` in `AmbientField K I`. -/
noncomputable def stdExtendedSeed (K : Type*) [Field K] {M I : Type*} (row : M ↪ I)
    (E : TauCeti.ExchangeMatrix row) : ExtendedSeed row (AmbientField K I) :=
  ⟨stdExtendedCluster K I, E⟩
theorem stdExtendedSeed_def (K : Type*) [Field K] {M I : Type*} (row : M ↪ I)
    (E : TauCeti.ExchangeMatrix row) :
    stdExtendedSeed K row E = ⟨stdExtendedCluster K I, E⟩ := by rfl
@[simp, grind =] theorem stdExtendedSeed_x (K : Type*) [Field K] {M I : Type*} (row : M ↪ I)
    (E : TauCeti.ExchangeMatrix row) : (stdExtendedSeed K row E).x = stdExtendedCluster K I := by
  rfl
@[simp, grind =] theorem stdExtendedSeed_E (K : Type*) [Field K] {M I : Type*} (row : M ↪ I)
    (E : TauCeti.ExchangeMatrix row) : (stdExtendedSeed K row E).E = E := by rfl

private def PosAtOne {K I : Type*} [Field K] (z : AmbientField K I) : Prop :=
  ∃ (p q : MvPolynomial I K) (a b : ℕ), 0 < a ∧ 0 < b ∧
    MvPolynomial.eval (fun _ ↦ (1 : K)) p = a ∧ MvPolynomial.eval (fun _ ↦ (1 : K)) q = b ∧
    z = algebraMap _ _ p / algebraMap _ _ q

private lemma eval_one_ne_zero {K I : Type*} [Field K] [CharZero K] {p : MvPolynomial I K}
    {a : ℕ} (ha : 0 < a) (hp : MvPolynomial.eval (fun _ ↦ (1 : K)) p = a) :
    algebraMap (MvPolynomial I K) (AmbientField K I) p ≠ 0 := by
  rw [map_ne_zero_iff _ (IsFractionRing.injective _ _)]
  intro h; rw [h, map_zero] at hp; exact Nat.cast_ne_zero.mpr ha.ne' hp.symm

/-- Every cluster variable in any seed mutated from `stdExtendedSeed K row E` is nonzero. -/
theorem stdExtendedSeed_mutateWord_x_ne_zero {K M I : Type*} [Field K] [CharZero K] [Fintype I]
    [DecidableEq M] [DecidableEq I] {row : M ↪ I} (E : TauCeti.ExchangeMatrix row) (w : List M)
    (i : I) : ((stdExtendedSeed K row E).mutateWord w).x i ≠ 0 := by
  have hOne : PosAtOne (1 : AmbientField K I) :=
    ⟨1, 1, 1, 1, Nat.one_pos, Nat.one_pos, by simp, by simp, by simp⟩
  have hMul : ∀ {x y : AmbientField K I}, PosAtOne x → PosAtOne y → PosAtOne (x * y) := by
    rintro _ _ ⟨p₁, q₁, a₁, b₁, ha₁, hb₁, hp₁, hq₁, rfl⟩ ⟨p₂, q₂, a₂, b₂, ha₂, hb₂, hp₂, hq₂, rfl⟩
    exact ⟨p₁ * p₂, q₁ * q₂, a₁ * a₂, b₁ * b₂, Nat.mul_pos ha₁ ha₂, Nat.mul_pos hb₁ hb₂,
      by simp [hp₁, hp₂], by simp [hq₁, hq₂], by simp [div_mul_div_comm]⟩
  have hAdd : ∀ {x y : AmbientField K I}, PosAtOne x → PosAtOne y → PosAtOne (x + y) := by
    rintro _ _ ⟨p₁, q₁, a₁, b₁, ha₁, hb₁, hp₁, hq₁, rfl⟩ ⟨p₂, q₂, a₂, b₂, ha₂, hb₂, hp₂, hq₂, rfl⟩
    refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, a₁ * b₂ + a₂ * b₁, b₁ * b₂,
      Nat.add_pos_left (Nat.mul_pos ha₁ hb₂) _, Nat.mul_pos hb₁ hb₂,
      by simp [hp₁, hp₂, hq₁, hq₂], by simp [hq₁, hq₂], ?_⟩
    rw [div_add_div _ _ (eval_one_ne_zero hb₁ hq₁) (eval_one_ne_zero hb₂ hq₂)]
    simp only [map_add, map_mul]; ring
  have hInv : ∀ {x : AmbientField K I}, PosAtOne x → PosAtOne x⁻¹ := by
    rintro _ ⟨p, q, a, b, ha, hb, hp, hq, rfl⟩; exact ⟨q, p, b, a, hb, ha, hq, hp, inv_div _ _⟩
  have hProd : ∀ {u : I → AmbientField K I}, (∀ j, PosAtOne (u j)) → ∀ e : I → ℕ,
      PosAtOne (∏ j : I, u j ^ e j) := fun {u} hu e ↦ by
    refine Finset.prod_induction _ PosAtOne (fun _ _ ↦ hMul) hOne fun j _ ↦ ?_
    induction e j with | zero => simpa using hOne | succ n ih => rw [pow_succ]; exact hMul ih (hu j)
  suffices ∀ (s : ExtendedSeed row (AmbientField K I)), (∀ j, PosAtOne (s.x j)) →
      ∀ (w : List M) (j : I), PosAtOne ((s.mutateWord w).x j) by
    rcases this (stdExtendedSeed K row E) (fun j ↦
      ⟨MvPolynomial.X j, 1, 1, 1, Nat.one_pos, Nat.one_pos, by simp, by simp, by simp⟩) w i
      with ⟨p, q, a, b, ha, hb, hp, hq, hEq⟩
    rw [hEq]; exact div_ne_zero (eval_one_ne_zero ha hp) (eval_one_ne_zero hb hq)
  intro s hs w; induction w generalizing s with
  | nil => exact hs
  | cons k w ih =>
    refine ih (s.mutate k) fun j ↦ ?_; rw [ExtendedSeed.mutate_x_apply]; split_ifs with hj
    · exact hMul (hInv (hs (row k))) (hAdd (hProd hs _) (hProd hs _))
    · exact hs j

end AmbientField

section LogCanonicalBrackets

/-- Log-canonical condition `B (u i) (u j) = algebraMap R F (Ω i j) * u i * u j`. -/
def IsLogCanonicalOn {R F I : Type*} [CommSemiring R] [CommRing F] [Algebra R F]
    (B : F →ₗ[R] F →ₗ[R] F) (u : I → F) (Ω : Matrix I I R) : Prop :=
  ∀ i j : I, B (u i) (u j) = algebraMap R F (Ω i j) * u i * u j
theorem isLogCanonicalOn_def {R F I : Type*} [CommSemiring R] [CommRing F] [Algebra R F]
    (B : F →ₗ[R] F →ₗ[R] F) (u : I → F) (Ω : Matrix I I R) : IsLogCanonicalOn B u Ω =
      ∀ i j : I, B (u i) (u j) = algebraMap R F (Ω i j) * u i * u j := by rfl
@[simp, grind =] theorem isLogCanonicalOn_iff {R F I : Type*} [CommSemiring R] [CommRing F]
    [Algebra R F] (B : F →ₗ[R] F →ₗ[R] F) (u : I → F) (Ω : Matrix I I R) :
    IsLogCanonicalOn B u Ω ↔ ∀ i j : I, B (u i) (u j) = algebraMap R F (Ω i j) * u i * u j := by
  rfl

/-- Compatibility of a Poisson bracket `B` with all extended clusters mutated from `s₀`. -/
def IsClusterCompatible {K F M I : Type*} [CommRing K] [Field F] [Algebra K F] [Fintype I]
    [DecidableEq M] [DecidableEq I] {row : M ↪ I} (B : F →ₗ[K] F →ₗ[K] F)
    (s₀ : ExtendedSeed row F) : Prop :=
  B.IsPoissonBracket ∧ ∀ w : List M, ∃ Ω : Matrix I I K, IsLogCanonicalOn B (s₀.mutateWord w).x Ω
theorem isClusterCompatible_def {K F M I : Type*} [CommRing K] [Field F] [Algebra K F]
    [Fintype I] [DecidableEq M] [DecidableEq I] {row : M ↪ I} (B : F →ₗ[K] F →ₗ[K] F)
    (s₀ : ExtendedSeed row F) : IsClusterCompatible B s₀ = (B.IsPoissonBracket ∧
      ∀ w : List M, ∃ Ω : Matrix I I K, IsLogCanonicalOn B (s₀.mutateWord w).x Ω) := by rfl
@[simp, grind =] theorem isClusterCompatible_iff {K F M I : Type*} [CommRing K] [Field F]
    [Algebra K F] [Fintype I] [DecidableEq M] [DecidableEq I] {row : M ↪ I}
    (B : F →ₗ[K] F →ₗ[K] F) (s₀ : ExtendedSeed row F) : IsClusterCompatible B s₀ ↔
      B.IsPoissonBracket ∧
        ∀ w : List M, ∃ Ω : Matrix I I K, IsLogCanonicalOn B (s₀.mutateWord w).x Ω := by rfl

/-- Log-canonical polynomial biderivation on `MvPolynomial I K` with
`{X_i, X_j} = Ω_{ij} X_i X_j`. -/
noncomputable def logCanonicalPolyBracket {K I : Type*} [CommRing K] (Ω : Matrix I I K) :
    MvPolynomial I K →ₗ[K] MvPolynomial I K →ₗ[K] MvPolynomial I K :=
  MvPolynomial.polyBiderivation fun i j ↦
    MvPolynomial.C (Ω i j) * MvPolynomial.X i * MvPolynomial.X j
theorem logCanonicalPolyBracket_def {K I : Type*} [CommRing K] (Ω : Matrix I I K) :
    logCanonicalPolyBracket Ω = MvPolynomial.polyBiderivation fun i j ↦
      MvPolynomial.C (Ω i j) * MvPolynomial.X i * MvPolynomial.X j := by rfl
@[simp, grind =] theorem logCanonicalPolyBracket_X_X {K I : Type*} [CommRing K]
    (Ω : Matrix I I K) (i j : I) :
    logCanonicalPolyBracket Ω (MvPolynomial.X i) (MvPolynomial.X j) =
      MvPolynomial.C (Ω i j) * MvPolynomial.X i * MvPolynomial.X j :=
  MvPolynomial.polyBiderivation_X_X _ i j

private lemma lcoeff_C_mul_X_mul_X {K I : Type*} [CommRing K] (c : K) (i j : I) :
    MvPolynomial.lcoeff K (Finsupp.single i 1 + Finsupp.single j 1)
      (MvPolynomial.C c * MvPolynomial.X i * MvPolynomial.X j) = c := by
  classical
  rw [MvPolynomial.lcoeff_apply, mul_assoc, MvPolynomial.X, MvPolynomial.X,
    MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.C_mul_monomial, mul_one,
    MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]

/-- Over a characteristic-zero field, `logCanonicalPolyBracket Ω` is Poisson iff `Ωᵀ = -Ω`. -/
theorem isPoissonBracket_logCanonicalPolyBracket_iff {K I : Type*} [Field K] [CharZero K]
    (Ω : Matrix I I K) : (logCanonicalPolyBracket Ω).IsPoissonBracket ↔ Ωᵀ = -Ω := by
  rw [logCanonicalPolyBracket_def, MvPolynomial.isPoissonBracket_polyBiderivation_iff]
  constructor
  · rintro ⟨_, hskew, _⟩; ext i j
    have hij := congrArg (MvPolynomial.lcoeff K (Finsupp.single j 1 + Finsupp.single i 1))
      (hskew j i)
    rw [lcoeff_C_mul_X_mul_X, map_neg, add_comm, lcoeff_C_mul_X_mul_X] at hij
    simpa [Matrix.transpose_apply] using hij
  · intro hΩ
    have hsk : ∀ a b : I, Ω a b = -Ω b a := fun a b ↦ by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hΩ b) a
    refine ⟨fun i ↦ by simp [CharZero.eq_neg_self_iff.mp (hsk i i)],
      fun i j ↦ by rw [hsk i j, map_neg]; ring, fun i j k ↦ ?_⟩
    set π : I → I → MvPolynomial I K :=
      fun a b ↦ MvPolynomial.C (Ω a b) * MvPolynomial.X a * MvPolynomial.X b
    have hterm : ∀ a b c : I, MvPolynomial.polyBiderivation π (MvPolynomial.X a) (π b c) =
        MvPolynomial.C (Ω b c * (Ω a b + Ω a c)) *
          (MvPolynomial.X a * MvPolynomial.X b * MvPolynomial.X c) := fun a b c ↦ by
      simp only [π, MvPolynomial.polyBiderivation_mul_right, MvPolynomial.polyBiderivation_C_right,
        MvPolynomial.polyBiderivation_X_X, map_mul, map_add]; ring
    rw [hterm i j k, hterm j k i, hterm k i j]
    have hsum : Ω j k * (Ω i j + Ω i k) + Ω k i * (Ω j k + Ω j i) +
        Ω i j * (Ω k i + Ω k j) = 0 := by rw [hsk i k, hsk j i, hsk k j]; ring
    calc
      _ = MvPolynomial.C (Ω j k * (Ω i j + Ω i k) + Ω k i * (Ω j k + Ω j i) +
            Ω i j * (Ω k i + Ω k j)) *
            (MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X k) := by
        simp only [map_add]; ring
      _ = 0 := by rw [hsum, map_zero, zero_mul]

section RatBracket
variable {K I : Type*} [Field K] [CharZero K]

/-- Localized log-canonical Poisson bracket on `AmbientField K I` for skew-symmetric `Ω`. -/
noncomputable def logCanonicalRatBracket (Ω : Matrix I I K) (hΩ : Ωᵀ = -Ω) :
    AmbientField K I →ₗ[K] AmbientField K I →ₗ[K] AmbientField K I :=
  ((isPoissonBracket_logCanonicalPolyBracket_iff Ω).mpr hΩ).localization
    (nonZeroDivisors (MvPolynomial I K)) (AmbientField K I)
theorem logCanonicalRatBracket_def (Ω : Matrix I I K) (hΩ : Ωᵀ = -Ω) :
    logCanonicalRatBracket Ω hΩ =
      ((isPoissonBracket_logCanonicalPolyBracket_iff Ω).mpr hΩ).localization
        (nonZeroDivisors (MvPolynomial I K)) (AmbientField K I) := by rfl
@[simp, grind =] theorem logCanonicalRatBracket_algebraMap (Ω : Matrix I I K) (hΩ : Ωᵀ = -Ω)
    (p q : MvPolynomial I K) :
    logCanonicalRatBracket Ω hΩ (algebraMap (MvPolynomial I K) (AmbientField K I) p)
        (algebraMap (MvPolynomial I K) (AmbientField K I) q) =
      algebraMap (MvPolynomial I K) (AmbientField K I) (logCanonicalPolyBracket Ω p q) := by
  rw [logCanonicalRatBracket_def]
  exact LinearMap.IsPoissonBracket.localization_algebraMap _ _ _ p q
theorem isPoissonBracket_logCanonicalRatBracket (Ω : Matrix I I K) (hΩ : Ωᵀ = -Ω) :
    (logCanonicalRatBracket Ω hΩ).IsPoissonBracket := by
  rw [logCanonicalRatBracket_def]
  exact LinearMap.IsPoissonBracket.isPoissonBracket_localization _ _ _
theorem isLogCanonicalOn_logCanonicalRatBracket (Ω : Matrix I I K) (hΩ : Ωᵀ = -Ω) :
    IsLogCanonicalOn (logCanonicalRatBracket Ω hΩ) (stdExtendedCluster K I) Ω := fun i j ↦ by
  rw [stdExtendedCluster_apply, stdExtendedCluster_apply, logCanonicalRatBracket_algebraMap,
    logCanonicalPolyBracket_X_X, map_mul, map_mul, ← MvPolynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply]

/-- Uniqueness of log-canonical Poisson brackets on `AmbientField K I`. -/
theorem eq_logCanonicalRatBracket_of_isLogCanonicalOn
    {B : AmbientField K I →ₗ[K] AmbientField K I →ₗ[K] AmbientField K I}
    (hB : B.IsPoissonBracket) {Ω : Matrix I I K}
    (hΩ : IsLogCanonicalOn B (stdExtendedCluster K I) Ω) :
    ∃ hSkew : Ωᵀ = -Ω, B = logCanonicalRatBracket Ω hSkew := by
  have hSkew : Ωᵀ = -Ω := by
    ext i j; have hij := hB.skew (stdExtendedCluster K I j) (stdExtendedCluster K I i)
    rw [hΩ j i, hΩ i j] at hij
    have hmul := mul_ne_zero (stdExtendedCluster_ne_zero (K := K) j) (stdExtendedCluster_ne_zero i)
    refine (RingHom.injective (algebraMap K (AmbientField K I))) (mul_right_cancel₀ hmul ?_)
    simp only [Matrix.transpose_apply, Matrix.neg_apply, map_neg]; linear_combination hij
  refine ⟨hSkew, ?_⟩; rw [logCanonicalRatBracket_def]
  have hPoly := (isPoissonBracket_logCanonicalPolyBracket_iff Ω).mpr hSkew
  refine hPoly.eq_localization_of_isPoissonAlgHom _ _ hB
    (hPoly.isPoissonAlgHom_of_eq_on_generators hB MvPolynomial.adjoin_range_X ?_)
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  simp only [IsScalarTower.coe_toAlgHom', logCanonicalPolyBracket_X_X, map_mul,
    ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  exact (hΩ i j).symm

end RatBracket

/-- Field-valued logarithmic bracket matrix $(i, j) \mapsto B(u_i, u_j) / (u_i u_j)$. -/
def logRatioMatrix {K F I : Type*} [CommSemiring K] [Field F] [Algebra K F]
    (B : F →ₗ[K] F →ₗ[K] F) (u : I → F) : Matrix I I F :=
  Matrix.of fun i j ↦ B (u i) (u j) / (u i * u j)
theorem logRatioMatrix_def {K F I : Type*} [CommSemiring K] [Field F] [Algebra K F]
    (B : F →ₗ[K] F →ₗ[K] F) (u : I → F) :
    logRatioMatrix B u = Matrix.of fun i j ↦ B (u i) (u j) / (u i * u j) := by rfl
@[simp, grind =] theorem logRatioMatrix_apply {K F I : Type*} [CommSemiring K] [Field F]
    [Algebra K F] (B : F →ₗ[K] F →ₗ[K] F) (u : I → F) (i j : I) :
    logRatioMatrix B u i j = B (u i) (u j) / (u i * u j) := by rfl

theorem isLogCanonicalOn_iff_logRatioMatrix_eq {K F I : Type*} [CommSemiring K] [Field F]
    [Algebra K F] (B : F →ₗ[K] F →ₗ[K] F) {u : I → F} (hu : ∀ i : I, u i ≠ 0)
    (Ω : Matrix I I K) :
    IsLogCanonicalOn B u Ω ↔ logRatioMatrix B u = Ω.map (algebraMap K F) := by
  refine ⟨fun h ↦ by ext i j; rw [logRatioMatrix_apply, Matrix.map_apply, h i j, mul_assoc,
    mul_div_cancel_right₀ _ (mul_ne_zero (hu i) (hu j))], fun h i j ↦ ?_⟩
  have heq := congrFun (congrFun h i) j
  rw [logRatioMatrix_apply, Matrix.map_apply, div_eq_iff (mul_ne_zero (hu i) (hu j))] at heq
  rw [heq, mul_assoc]

private lemma derivation_zpow_div {K F : Type*} [CommRing K] [Field F] [Algebra K F]
    (D : Derivation K F F) {u : F} (hu : u ≠ 0) (m : ℤ) :
    D (u ^ m) / u ^ m = (m : F) * (D u / u) := by
  have hnat : ∀ n : ℕ, D (u ^ n) / u ^ n = (n : F) * (D u / u) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hleib := D.leibniz (u ^ n) u; simp only [smul_eq_mul] at hleib
      rw [pow_succ, hleib, add_div, mul_div_mul_left _ _ (pow_ne_zero n hu),
        show u * D (u ^ n) / (u ^ n * u) = D (u ^ n) / u ^ n by
          rw [mul_comm (u ^ n) u]; exact mul_div_mul_left _ _ hu, ih, Nat.cast_succ]; ring
  cases m with
  | ofNat n => simpa using hnat n
  | negSucc n =>
    rw [zpow_negSucc]; set w := u ^ (n + 1); have hw : w ≠ 0 := pow_ne_zero (n + 1) hu
    have h1 : D (w * w⁻¹) = 0 := by rw [mul_inv_cancel₀ hw, D.map_one_eq_zero]
    have hleib := D.leibniz w w⁻¹; simp only [smul_eq_mul] at hleib
    have h0 : w * D w⁻¹ + w⁻¹ * D w = 0 := hleib.symm.trans h1
    have hinv : D w⁻¹ / w⁻¹ = -(D w / w) := by
      rw [div_inv_eq_mul, ← neg_div, eq_div_iff hw]
      have h0' : w * (w * D w⁻¹ + w⁻¹ * D w) = 0 := by rw [h0, mul_zero]
      rw [mul_add, ← mul_assoc w w⁻¹, mul_inv_cancel₀ hw, one_mul] at h0'
      linear_combination h0'
    rw [hinv, hnat (n + 1), Int.cast_negSucc, Nat.cast_add, Nat.cast_one]; ring

private lemma derivation_prod_zpow_div {K F I : Type*} [CommRing K] [Field F] [Algebra K F]
    [Fintype I] (D : Derivation K F F) {u : I → F} (hu : ∀ i, u i ≠ 0) (a : I → ℤ) :
    D (∏ i : I, u i ^ a i) / (∏ i : I, u i ^ a i) = ∑ i : I, (a i : F) * (D (u i) / u i) := by
  classical
  suffices ∀ s : Finset I, D (∏ i ∈ s, u i ^ a i) / (∏ i ∈ s, u i ^ a i) =
      ∑ i ∈ s, (a i : F) * (D (u i) / u i) from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | @insert i₀ s hi₀ ih =>
    rw [Finset.prod_insert hi₀, Finset.sum_insert hi₀]
    have h₂ : (∏ i ∈ s, u i ^ a i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ zpow_ne_zero _ (hu i)
    have hleib := D.leibniz (u i₀ ^ a i₀) (∏ i ∈ s, u i ^ a i); simp only [smul_eq_mul] at hleib
    rw [hleib, add_div, mul_div_mul_left _ _ (zpow_ne_zero _ (hu i₀)),
      show (∏ i ∈ s, u i ^ a i) * D (u i₀ ^ a i₀) / (u i₀ ^ a i₀ * ∏ i ∈ s, u i ^ a i) =
        D (u i₀ ^ a i₀) / u i₀ ^ a i₀ by
        rw [mul_comm (u i₀ ^ a i₀)]; exact mul_div_mul_left _ _ h₂,
      ih, derivation_zpow_div D (hu i₀)]; ring

/-- Logarithmic transformation law under $v_j = \prod_i u_i^{A_{ji}}$. -/
theorem logRatioMatrix_zpow_prod {K F I J : Type*} [CommRing K] [Field F] [Algebra K F]
    [Fintype I] {B : F →ₗ[K] F →ₗ[K] F} (hB : B.IsPoissonBracket) {u : I → F}
    (hu : ∀ i, u i ≠ 0) (A : Matrix J I ℤ) :
    logRatioMatrix B (fun j : J ↦ ∏ i : I, u i ^ A j i) =
      A.map (Int.cast : ℤ → F) * logRatioMatrix B u * (A.map (Int.cast : ℤ → F))ᵀ := by
  set v : J → F := fun j ↦ ∏ i : I, u i ^ A j i
  have hv : ∀ j : J, v j ≠ 0 := fun j ↦ Finset.prod_ne_zero_iff.mpr fun i _ ↦ zpow_ne_zero _ (hu i)
  ext j₁ j₂
  let leftDer : Derivation K F F := ⟨B.flip (v j₂), hB.apply_one_left (v j₂), fun a b ↦ by
    simp only [LinearMap.flip_apply, smul_eq_mul, hB.leibniz_left]; ring⟩
  have h1 : B (v j₁) (v j₂) / v j₁ = ∑ i₁ : I, (A j₁ i₁ : F) * (B (u i₁) (v j₂) / u i₁) :=
    derivation_prod_zpow_div leftDer hu (A j₁)
  have h2 : ∀ i₁ : I, B (u i₁) (v j₂) / v j₂ =
      ∑ i₂ : I, (A j₂ i₂ : F) * (B (u i₁) (u i₂) / u i₂) := fun i₁ ↦ by
    simpa only [hB.hamiltonianDerivation_apply] using
      derivation_prod_zpow_div (hB.hamiltonianDerivation (u i₁)) hu (A j₂)
  rw [logRatioMatrix_apply, ← div_div, h1, Finset.sum_div]
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply, logRatioMatrix_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  calc
    (A j₁ i₁ : F) * (B (u i₁) (v j₂) / u i₁) / v j₂
        = (A j₁ i₁ : F) * ((B (u i₁) (v j₂) / v j₂) / u i₁) := by field_simp [hu i₁, hv j₂]
    _ = ∑ x : I, (A j₁ i₁ : F) * (B (u i₁) (u x) / (u i₁ * u x)) * (A j₂ x : F) := by
          rw [h2 i₁, Finset.sum_div, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ ↦ by rw [← div_div]; ring

/-- Pushforward of a log-canonical bracket along $v_j = \prod_i u_i^{A_{ji}}$. -/
theorem isLogCanonicalOn_zpow_prod {K F I J : Type*} [Field K] [Field F] [Algebra K F]
    [Fintype I] {B : F →ₗ[K] F →ₗ[K] F} (hB : B.IsPoissonBracket) {u : I → F}
    (hu : ∀ i, u i ≠ 0) (A : Matrix J I ℤ) {Ω : Matrix I I K} (hΩ : IsLogCanonicalOn B u Ω) :
    IsLogCanonicalOn B (fun j : J ↦ ∏ i : I, u i ^ A j i)
      (A.map (Int.cast : ℤ → K) * Ω * (A.map (Int.cast : ℤ → K))ᵀ) := by
  set v : J → F := fun j ↦ ∏ i : I, u i ^ A j i
  have hv : ∀ j : J, v j ≠ 0 := fun j ↦ Finset.prod_ne_zero_iff.mpr fun i _ ↦ zpow_ne_zero _ (hu i)
  rw [isLogCanonicalOn_iff_logRatioMatrix_eq B hv,
    show logRatioMatrix B v = A.map (Int.cast : ℤ → F) * logRatioMatrix B u *
      (A.map (Int.cast : ℤ → F))ᵀ from logRatioMatrix_zpow_prod hB hu A,
    (isLogCanonicalOn_iff_logRatioMatrix_eq B hu Ω).mp hΩ]
  ext j₁ j₂; simp [Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply, map_sum, map_mul]

private def halfIntRow : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 0, fun a b _ ↦ Subsingleton.elim a b⟩

private lemma halfIntRow_apply (k : Fin 1) : halfIntRow k = 0 := rfl

private def halfIntExchange : TauCeti.ExchangeMatrix halfIntRow :=
  ⟨Matrix.of ![![0], ![1]], fun _ ↦ 1, ⟨fun _ ↦ Int.one_pos, fun a b ↦ by
    fin_cases a; fin_cases b; rfl⟩⟩

private def halfIntOmega : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1 / 2; -(1 / 2), 0]

/-- Over `ℚ`, a rank-$1$ cluster seed with one mutable and one frozen variable admits a
cluster-compatible Poisson bracket whose initial log-canonical entry $1/2$ is not an integer. -/
theorem exists_halfInt_isClusterCompatible_notMem_intCast :
    ∃ (row : Fin 1 ↪ Fin 2) (E : TauCeti.ExchangeMatrix row) (Ω : Matrix (Fin 2) (Fin 2) ℚ)
      (B : AmbientField ℚ (Fin 2) →ₗ[ℚ] AmbientField ℚ (Fin 2) →ₗ[ℚ] AmbientField ℚ (Fin 2)),
      extMatrixOfExchange E 0 1 = 1 ∧ Ω 0 1 = 1 / 2 ∧
        Ω 0 1 ∉ Set.range (Int.cast : ℤ → ℚ) ∧
        IsLogCanonicalOn B (stdExtendedCluster ℚ (Fin 2)) Ω ∧
        IsClusterCompatible B (stdExtendedSeed ℚ row E) := by
  have hSkew : halfIntOmegaᵀ = -halfIntOmega := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [halfIntOmega]
  let B := logCanonicalRatBracket halfIntOmega hSkew
  have hB : B.IsPoissonBracket := isPoissonBracket_logCanonicalRatBracket halfIntOmega hSkew
  have hΩ₀ : IsLogCanonicalOn B (stdExtendedCluster ℚ (Fin 2)) halfIntOmega :=
    isLogCanonicalOn_logCanonicalRatBracket halfIntOmega hSkew
  let s₀ := stdExtendedSeed ℚ halfIntRow halfIntExchange; let s₁ := s₀.mutate 0
  let u₀ := stdExtendedCluster ℚ (Fin 2) 0; let u₁ := stdExtendedCluster ℚ (Fin 2) 1
  have hx₀ : ∀ i, stdExtendedCluster ℚ (Fin 2) i ≠ 0 := stdExtendedCluster_ne_zero
  have hs₁_x0 : s₁.x 0 = u₀⁻¹ * (u₁ + 1) := by
    simp [s₁, s₀, u₀, u₁, halfIntRow_apply, halfIntExchange, ExtendedSeed.mutate_x_apply,
      extExchangeBinomial_def, extPosMonomial_def, extNegMonomial_def, Fin.prod_univ_two]
  have hs₁_x1 : s₁.x 1 = u₁ := by simp [s₁, s₀, u₁, halfIntRow_apply, ExtendedSeed.mutate_x_apply]
  have hs₁_inv : s₁.mutate 0 = s₀ := by
    refine ExtendedSeed.ext (funext fun i ↦ ?_) (TauCeti.ExchangeMatrix.mutation_involutive 0 _)
    match i with
    | 0 =>
      have h1 : u₁ + 1 ≠ 0 := right_ne_zero_of_mul
        (hs₁_x0 ▸ stdExtendedSeed_mutateWord_x_ne_zero halfIntExchange [0] 0)
      have hex : extExchangeBinomial s₁.x (extMatrixOfExchange s₁.E) 0 = 1 + u₁ := by
        simp [s₁, s₀, u₁, halfIntRow_apply, halfIntExchange, extExchangeBinomial_def,
          extPosMonomial_def, extNegMonomial_def, Fin.prod_univ_two]
      rw [show (0 : Fin 2) = halfIntRow 0 from rfl, ExtendedSeed.mutate_x_row_same,
        halfIntRow_apply, hex, hs₁_x0]
      change (u₀⁻¹ * (u₁ + 1))⁻¹ * (1 + u₁) = u₀; field_simp [hx₀ 0, h1]; ring
    | 1 => simp [s₁, s₀, halfIntRow_apply, ExtendedSeed.mutate_x_apply]
  have hΩ₁ : IsLogCanonicalOn B s₁.x (-halfIntOmega) := by
    have hu₀_inv : B u₀⁻¹ u₁ = -algebraMap ℚ _ (1 / 2 : ℚ) * u₀⁻¹ * u₁ := by
      have hmul : B (u₀ * u₀⁻¹) u₁ = 0 := by rw [mul_inv_cancel₀ (hx₀ 0), hB.apply_one_left]
      rw [hB.leibniz_left, hΩ₀ 0 1, show halfIntOmega 0 1 = 1 / 2 by norm_num [halfIntOmega]]
        at hmul
      apply mul_left_cancel₀ (hx₀ 0)
      have hc : u₀ * u₀⁻¹ = 1 := mul_inv_cancel₀ (hx₀ 0)
      calc u₀ * B u₀⁻¹ u₁ = -(algebraMap ℚ _ (1 / 2 : ℚ) * u₀ * u₁ * u₀⁻¹) := by
             linear_combination hmul
        _ = u₀ * (-algebraMap ℚ _ (1 / 2 : ℚ) * u₀⁻¹ * u₁) := by
             linear_combination -algebraMap ℚ _ (1 / 2 : ℚ) * u₁ * hc +
               algebraMap ℚ _ (1 / 2 : ℚ) * u₁ * hc
    have h01 : B (s₁.x 0) (s₁.x 1) = algebraMap ℚ _ (-(1 / 2 : ℚ)) * s₁.x 0 * s₁.x 1 := by
      rw [hs₁_x0, hs₁_x1]
      change B (u₀⁻¹ * (u₁ + 1)) u₁ = algebraMap ℚ _ (-(1 / 2 : ℚ)) * (u₀⁻¹ * (u₁ + 1)) * u₁
      rw [hB.leibniz_left, map_add, LinearMap.add_apply, hB.apply_self, hB.apply_one_left,
        add_zero, mul_zero, zero_add, hu₀_inv, map_neg]; ring
    intro i j; match i, j with
    | 0, 0 => simp [hB.apply_self, halfIntOmega]
    | 0, 1 => simpa [halfIntOmega] using h01
    | 1, 0 =>
      rw [hB.skew, h01, show (-halfIntOmega) 1 0 = 1 / 2 by norm_num [halfIntOmega], map_neg]; ring
    | 1, 1 => simp [hB.apply_self, halfIntOmega]
  have hWord : ∀ (s : ExtendedSeed halfIntRow (AmbientField ℚ (Fin 2))), (s = s₀ ∨ s = s₁) →
      ∀ w : List (Fin 1), s.mutateWord w = s₀ ∨ s.mutateWord w = s₁ := by
    intro s hs w; induction w generalizing s with
    | nil => exact hs
    | cons k w ih =>
      rw [Subsingleton.elim k 0, ExtendedSeed.mutateWord_cons]
      exact ih _ (hs.elim (fun h ↦ Or.inr (congrArg (ExtendedSeed.mutate · 0) h))
        (fun h ↦ Or.inl ((congrArg (ExtendedSeed.mutate · 0) h).trans hs₁_inv)))
  refine ⟨halfIntRow, halfIntExchange, halfIntOmega, B, rfl, by norm_num [halfIntOmega], ?_, hΩ₀,
    hB, fun w ↦ ?_⟩
  · rintro ⟨n, hn⟩; norm_num [halfIntOmega] at hn
    exact (by omega : (2 : ℤ) * n ≠ 1) (by exact_mod_cast (by linarith : (2 : ℚ) * n = 1))
  · exact (hWord s₀ (Or.inl rfl) w).elim (fun hw ↦ ⟨halfIntOmega, hw ▸ hΩ₀⟩)
      (fun hw ↦ ⟨-halfIntOmega, hw ▸ hΩ₁⟩)

end LogCanonicalBrackets

end Papers.arxiv_0909_0361
