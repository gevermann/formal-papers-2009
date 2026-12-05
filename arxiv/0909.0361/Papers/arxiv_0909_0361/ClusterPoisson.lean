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

public import Papers.arxiv_0909_0361.ClusterLogCanonical
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Logic.Relation

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# $\tau$-Clusters, Irreducibility, and Characterization of Compatible Brackets

Formalizes $\tau$-coordinates, `[GSV1, Lemma 1.1]`, matrix irreducibility, and the $\tau$-coordinate
characterization of cluster-compatible Poisson brackets (Theorem 2.1) from
Section 2.1 of Gekhtman, Shapiro, Stolin, and Vainshtein, `arXiv:0909.0361v1` (`poisongrass2.tex`,
lines 355–382), under standard Lean axioms.

## Main declarations
* `Papers.«arxiv-0909.0361».tauExponentMatrix`, `tauCluster`, `defaultTauDiag`,
  `det_tauExponentMatrix_default_ne_zero`, `isUnit_det_tauExponentMatrix_default`,
  `exists_tauDiag_det_ne_zero`
* `Papers.«arxiv-0909.0361».isLogCanonicalOn_tauCluster_of_isLogCanonicalOn`,
  `isLogCanonicalOn_of_isLogCanonicalOn_tauCluster`
* `Papers.«arxiv-0909.0361».IsReducibleMatrix`, `IsIrreducibleMatrix`,
  `isReducibleMatrix_iff_exists_blockDiagonal_equiv`, `isIrreducibleMatrix_of_symmConnected`,
  `isIrreducibleMatrix_of_connected`
* `Papers.«arxiv-0909.0361».isClusterCompatible_iff_tauSubmatrix_smul`,
  `isClusterCompatible_mapAlgEquiv_iff_tauSubmatrix_smul`

## Source correspondence
* `poisongrass2.tex`, lines 355–370 (Eq. (2.1)): $\tau$-clusters, exponent matrix
  $B_\varkappa = \widehat{B} + \mathrm{diag}(\varkappa)$, and `[GSV1, Lemma 1.1]` nondegeneracy.
* `poisongrass2.tex`, lines 371–381 (Theorem 2.1): reducible/irreducible matrices and
  Theorem 2.1 (`[GSV1, Theorem 1.4]`).

## Formalization notes
* Inherited from `ClusterLogCanonical`: log-canonical proportionality scalars range over the ground
  field $K$ rather than $\mathbb{Z}$ (`poisongrass2.tex`, line 349 vs. line 380).
-/

public section

namespace Papers.arxiv_0909_0361

open Matrix

section TauCluster
variable {M I : Type*}

/-- Exponent matrix $B_\varkappa = \widehat{B} + \mathrm{diag}(\varkappa)$ of the $\tau$-cluster. -/
def tauExponentMatrix [DecidableEq I] (Bhat : Matrix I I ℤ) (κ : I → ℤ) : Matrix I I ℤ :=
  Bhat + Matrix.diagonal κ
theorem tauExponentMatrix_def [DecidableEq I] (Bhat : Matrix I I ℤ) (κ : I → ℤ) :
    tauExponentMatrix Bhat κ = Bhat + Matrix.diagonal κ := by rfl
@[simp, grind =] theorem tauExponentMatrix_apply [DecidableEq I] (Bhat : Matrix I I ℤ) (κ : I → ℤ)
    (j i : I) : tauExponentMatrix Bhat κ j i = Bhat j i + Matrix.diagonal κ j i := by rfl

/-- The $\tau$-cluster tuple $\tau_j = \prod_{i \in I} x_i^{(B_\varkappa)_{ji}}$. -/
def tauCluster [Fintype I] [DecidableEq I] {F : Type*} [DivisionCommMonoid F] (x : I → F)
    (Bhat : Matrix I I ℤ) (κ : I → ℤ) (j : I) : F :=
  ∏ i : I, x i ^ tauExponentMatrix Bhat κ j i
theorem tauCluster_def [Fintype I] [DecidableEq I] {F : Type*} [DivisionCommMonoid F] (x : I → F)
    (Bhat : Matrix I I ℤ) (κ : I → ℤ) :
    tauCluster x Bhat κ = fun j ↦ ∏ i : I, x i ^ tauExponentMatrix Bhat κ j i := by rfl
@[simp, grind =] theorem tauCluster_apply [Fintype I] [DecidableEq I] {F : Type*}
    [DivisionCommMonoid F] (x : I → F) (Bhat : Matrix I I ℤ) (κ : I → ℤ) (j : I) :
    tauCluster x Bhat κ j = ∏ i : I, x i ^ tauExponentMatrix Bhat κ j i := by rfl

/-- When `Bhat` is skew-symmetric, $\tau_j = x_j^{\varkappa_j} \prod_i x_i^{\widehat{B}_{ji}}$. -/
theorem tauCluster_eq_zpow_mul_prod [Fintype I] [DecidableEq I] {F : Type*}
    [DivisionCommMonoid F] (x : I → F) {Bhat : Matrix I I ℤ} (hBhat : Bhatᵀ = -Bhat)
    (κ : I → ℤ) (j : I) :
    tauCluster x Bhat κ j = x j ^ κ j * ∏ i : I, x i ^ Bhat j i := by
  have hjj : Bhat j j = 0 := by
    have h := congrFun (congrFun hBhat j) j
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h; omega
  rw [tauCluster_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun i ↦ x i ^ Bhat j i) (Finset.mem_univ j)]
  simp only [tauExponentMatrix_apply, hjj, Matrix.diagonal_apply_eq, zero_add, zpow_zero, one_mul]
  exact congrArg (x j ^ κ j * ·) (Finset.prod_congr rfl fun i hi ↦ by
    rw [Matrix.diagonal_apply_ne _ (Ne.symm (Finset.mem_erase.mp hi).1), add_zero])

theorem tauCluster_ne_zero [Fintype I] [DecidableEq I] {F : Type*} [Field F] {x : I → F}
    (hx : ∀ i, x i ≠ 0) (Bhat : Matrix I I ℤ) (κ : I → ℤ) (j : I) :
    tauCluster x Bhat κ j ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ zpow_ne_zero _ (hx i)

private lemma det_map_intCast {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    (A : Matrix I I ℤ) : (A.map (Int.cast : ℤ → R)).det = (A.det : R) := by
  simpa using (RingHom.map_det (Int.castRingHom R) A).symm

/-- Forward logarithmic transformation from extended cluster `x` to `tauCluster x Bhat κ`. -/
theorem isLogCanonicalOn_tauCluster_of_isLogCanonicalOn {K F : Type*} [Field K] [Field F]
    [Algebra K F] [Fintype I] [DecidableEq I] {B : F →ₗ[K] F →ₗ[K] F} (hB : B.IsPoissonBracket)
    {x : I → F} (hx : ∀ i, x i ≠ 0) (Bhat : Matrix I I ℤ) (κ : I → ℤ) {Ω : Matrix I I K}
    (hΩ : IsLogCanonicalOn B x Ω) :
    IsLogCanonicalOn B (tauCluster x Bhat κ)
      ((tauExponentMatrix Bhat κ).map (Int.cast : ℤ → K) * Ω *
        ((tauExponentMatrix Bhat κ).map (Int.cast : ℤ → K))ᵀ) :=
  isLogCanonicalOn_zpow_prod hB hx (tauExponentMatrix Bhat κ) hΩ

/-- Converse logarithmic transformation from `tauCluster x Bhat κ` back to `x`. -/
theorem isLogCanonicalOn_of_isLogCanonicalOn_tauCluster {K F : Type*} [Field K] [CharZero K]
    [Field F] [Algebra K F] [Fintype I] [DecidableEq I] {B : F →ₗ[K] F →ₗ[K] F}
    (hB : B.IsPoissonBracket) {x : I → F} (hx : ∀ i, x i ≠ 0) {Bhat : Matrix I I ℤ}
    {κ : I → ℤ} (hDet : (tauExponentMatrix Bhat κ).det ≠ 0) {Ω_τ : Matrix I I K}
    (hΩ_τ : IsLogCanonicalOn B (tauCluster x Bhat κ) Ω_τ) :
    let AK := (tauExponentMatrix Bhat κ).map (Int.cast : ℤ → K)
    IsLogCanonicalOn B x (AK⁻¹ * Ω_τ * (AK⁻¹)ᵀ) := by
  intro AK
  have hAK_det : IsUnit AK.det :=
    IsUnit.mk0 _ (by rw [det_map_intCast]; exact Int.cast_ne_zero.mpr hDet)
  have hAF_inv_mul : AK⁻¹.map (algebraMap K F) * AK.map (algebraMap K F) = 1 := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ hAK_det,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have hAF_cast : (tauExponentMatrix Bhat κ).map (Int.cast : ℤ → F) = AK.map (algebraMap K F) :=
    by ext i j; simp [AK]
  have htau := (isLogCanonicalOn_iff_logRatioMatrix_eq B (tauCluster_ne_zero hx Bhat κ) Ω_τ).mp hΩ_τ
  rw [tauCluster_def, logRatioMatrix_zpow_prod hB hx, hAF_cast] at htau
  rw [isLogCanonicalOn_iff_logRatioMatrix_eq B hx]
  have hRt : (AK.map (algebraMap K F))ᵀ * (AK⁻¹.map (algebraMap K F))ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hAF_inv_mul, Matrix.transpose_one]
  have hInv : logRatioMatrix B x =
      AK⁻¹.map (algebraMap K F) * Ω_τ.map (algebraMap K F) * (AK⁻¹.map (algebraMap K F))ᵀ := by
    calc
      logRatioMatrix B x = (AK⁻¹.map (algebraMap K F) * AK.map (algebraMap K F)) *
          logRatioMatrix B x * ((AK.map (algebraMap K F))ᵀ * (AK⁻¹.map (algebraMap K F))ᵀ) := by
        rw [hAF_inv_mul, hRt, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by rw [← htau]; simp only [Matrix.mul_assoc]
  rw [hInv]; ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply, map_sum, map_mul]

/-- Canonical diagonal vector $\varkappa_i = 0$ on `Set.range row` and $1$ on frozen indices. -/
def defaultTauDiag [Fintype M] [DecidableEq I] (row : M ↪ I) (i : I) : ℤ :=
  if i ∈ Finset.univ.image row then 0 else 1
theorem defaultTauDiag_def [Fintype M] [DecidableEq I] (row : M ↪ I) :
    defaultTauDiag row = fun i ↦ if i ∈ Finset.univ.image row then 0 else 1 := by rfl
@[simp, grind =] theorem defaultTauDiag_row [Fintype M] [DecidableEq I] (row : M ↪ I) (k : M) :
    defaultTauDiag row (row k) = 0 := by simp [defaultTauDiag_def]
theorem defaultTauDiag_of_notMem_range [Fintype M] [DecidableEq I] (row : M ↪ I) {i : I}
    (hi : i ∉ Set.range row) : defaultTauDiag row i = 1 := by
  rw [defaultTauDiag_def]; exact ite_eq_right_iff.mpr fun h ↦ (hi (by simpa using h)).elim

/-- Nondegeneracy of `tauExponentMatrix Bhat (defaultTauDiag row)` under full row rank. -/
theorem det_tauExponentMatrix_default_ne_zero [Fintype M] [Fintype I] [DecidableEq I]
    {row : M ↪ I} {E : TauCeti.ExchangeMatrix row}
    (hRank : LinearIndependent ℚ (fun k : M ↦ (extMatrixOfExchange E).map (Int.cast : ℤ → ℚ) k))
    {Bhat : Matrix I I ℤ} (hBhat : Bhatᵀ = -Bhat)
    (hExt : ∀ (k : M) (j : I), Bhat (row k) j = extMatrixOfExchange E k j) :
    (tauExponentMatrix Bhat (defaultTauDiag row)).det ≠ 0 := by
  set A := tauExponentMatrix Bhat (defaultTauDiag row)
  suffices hQ : (A.map (Int.cast : ℤ → ℚ)).det ≠ 0 from
    fun h0 ↦ hQ (by rw [det_map_intCast, h0, Int.cast_zero])
  intro hdet0; obtain ⟨v, hv_ne, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  set BQ := Bhat.map (Int.cast : ℤ → ℚ)
  set κQ : I → ℚ := fun i ↦ (defaultTauDiag row i : ℚ)
  have hBQ_skew : ∀ i j : I, BQ i j = -BQ j i := fun i j ↦ by
    have h := congrFun (congrFun hBhat j) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h; simp [BQ, h]
  have hdot_skew : dotProduct v (BQ *ᵥ v) = 0 := by
    have h1 : dotProduct v (BQ *ᵥ v) = -dotProduct v (BQ *ᵥ v) := by
      calc
        dotProduct v (BQ *ᵥ v) = ∑ i : I, ∑ j : I, v i * (BQ i j * v j) := by
          simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
        _ = ∑ j : I, ∑ i : I, -(v j * (BQ j i * v i)) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
            rw [hBQ_skew i j]; ring
        _ = -dotProduct v (BQ *ᵥ v) := by
          simp [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_neg_distrib]
    linarith
  have hA_split : A.map (Int.cast : ℤ → ℚ) = BQ + Matrix.diagonal κQ := by
    ext i j; by_cases hij : i = j <;> simp [A, tauExponentMatrix, BQ, κQ, hij]
  have hsum_sq : ∑ i : I, κQ i * (v i * v i) = 0 := by
    have hd : dotProduct v ((BQ + Matrix.diagonal κQ) *ᵥ v) = 0 := by
      rw [← hA_split, hmul, dotProduct_zero]
    rw [Matrix.add_mulVec, dotProduct_add, hdot_skew, zero_add] at hd
    rw [← hd]; simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hv_frozen : ∀ i : I, i ∉ Set.range row → v i = 0 := fun i hi ↦ by
    have hnn : ∀ j ∈ (Finset.univ : Finset I), 0 ≤ κQ j * (v j * v j) := fun j _ ↦
      mul_nonneg (by simp only [κQ, defaultTauDiag_def]; split_ifs <;> norm_num)
        (mul_self_nonneg _)
    simpa [κQ, defaultTauDiag_of_notMem_range row hi] using
      (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum_sq i (Finset.mem_univ i)
  have hv_mut_rel : ∑ k : M, (-v (row k)) •
      ((extMatrixOfExchange E).map (Int.cast : ℤ → ℚ) k) = 0 := by
    ext j; have hj := congrFun hmul j
    simp only [Pi.zero_apply, Matrix.mulVec, dotProduct] at hj
    have hsplit : (∑ i : I, (A.map (Int.cast : ℤ → ℚ)) j i * v i) =
        ∑ i ∈ Finset.univ.image row, (A.map (Int.cast : ℤ → ℚ)) j i * v i :=
      (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
        rw [hv_frozen i (by simpa using hi), mul_zero]).symm
    rw [hsplit, Finset.sum_image (fun _ _ _ _ hab ↦ row.injective hab)] at hj
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.map_apply, Pi.zero_apply]
    rw [← hj]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hdiag : Matrix.diagonal (defaultTauDiag row) j (row k) = 0 := by
      by_cases hjk : j = row k; · subst hjk; simp
      · exact Matrix.diagonal_apply_ne _ hjk
    have hsk : Bhat j (row k) = -extMatrixOfExchange E k j := by
      simpa [Matrix.transpose_apply, hExt k j] using congrFun (congrFun hBhat (row k)) j
    simp only [A, Matrix.map_apply, tauExponentMatrix_apply, hdiag, add_zero, hsk, Int.cast_neg,
      extMatrixOfExchange_apply]; ring
  refine hv_ne (funext fun i ↦ ?_); simp only [Pi.zero_apply]
  by_cases hi : i ∈ Set.range row
  · rcases hi with ⟨k, rfl⟩
    exact neg_eq_zero.mp (Fintype.linearIndependent_iff.mp hRank (fun k ↦ -v (row k)) hv_mut_rel k)
  · exact hv_frozen i hi

theorem isUnit_det_tauExponentMatrix_default {K : Type*} [Field K] [CharZero K] [Fintype M]
    [Fintype I] [DecidableEq I] {row : M ↪ I} {E : TauCeti.ExchangeMatrix row}
    (hRank : LinearIndependent ℚ (fun k : M ↦ (extMatrixOfExchange E).map (Int.cast : ℤ → ℚ) k))
    {Bhat : Matrix I I ℤ} (hBhat : Bhatᵀ = -Bhat)
    (hExt : ∀ (k : M) (j : I), Bhat (row k) j = extMatrixOfExchange E k j) :
    IsUnit ((tauExponentMatrix Bhat (defaultTauDiag row)).map (Int.cast : ℤ → K)).det :=
  IsUnit.mk0 _ (by
    rw [det_map_intCast]
    exact Int.cast_ne_zero.mpr (det_tauExponentMatrix_default_ne_zero hRank hBhat hExt))

/-- Existence of $\varkappa$ vanishing on mutable indices with $\det B_\varkappa \ne 0$. -/
theorem exists_tauDiag_det_ne_zero [Finite M] [Fintype I] [DecidableEq I] {row : M ↪ I}
    {E : TauCeti.ExchangeMatrix row}
    (hRank : LinearIndependent ℚ (fun k : M ↦ (extMatrixOfExchange E).map (Int.cast : ℤ → ℚ) k))
    {Bhat : Matrix I I ℤ} (hBhat : Bhatᵀ = -Bhat)
    (hExt : ∀ (k : M) (j : I), Bhat (row k) j = extMatrixOfExchange E k j) :
    ∃ κ : I → ℤ, (∀ k : M, κ (row k) = 0) ∧ (tauExponentMatrix Bhat κ).det ≠ 0 := by
  let _ := Fintype.ofFinite M
  exact ⟨defaultTauDiag row, defaultTauDiag_row row,
    det_tauExponentMatrix_default_ne_zero hRank hBhat hExt⟩

end TauCluster

section IrreducibilityAndCharacterization

/-- Reducibility of a square integer matrix via a nontrivial isolated subset `S`. -/
def IsReducibleMatrix {N : Type*} (A : Matrix N N ℤ) : Prop :=
  ∃ S : Set N, S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ i ∈ S, ∀ j ∈ Sᶜ, A i j = 0 ∧ A j i = 0
theorem isReducibleMatrix_def {N : Type*} (A : Matrix N N ℤ) : IsReducibleMatrix A =
    ∃ S : Set N, S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ i ∈ S, ∀ j ∈ Sᶜ, A i j = 0 ∧ A j i = 0 := by rfl
@[simp, grind =] theorem isReducibleMatrix_iff {N : Type*} (A : Matrix N N ℤ) :
    IsReducibleMatrix A ↔
      ∃ S : Set N, S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ i ∈ S, ∀ j ∈ Sᶜ, A i j = 0 ∧ A j i = 0 := by rfl

/-- Irreducibility of a square integer matrix (`¬ IsReducibleMatrix A`). -/
def IsIrreducibleMatrix {N : Type*} (A : Matrix N N ℤ) : Prop := ¬ IsReducibleMatrix A
theorem isIrreducibleMatrix_def {N : Type*} (A : Matrix N N ℤ) :
    IsIrreducibleMatrix A = ¬ IsReducibleMatrix A := by rfl
@[simp, grind =] theorem isIrreducibleMatrix_iff {N : Type*} (A : Matrix N N ℤ) :
    IsIrreducibleMatrix A ↔ ¬ IsReducibleMatrix A := by rfl

/-- Block-diagonal permutation characterization of `IsReducibleMatrix`. -/
theorem isReducibleMatrix_iff_exists_blockDiagonal_equiv.{u} {N : Type u} (A : Matrix N N ℤ) :
    IsReducibleMatrix A ↔
      ∃ (N₁ N₂ : Type u) (_ : Nonempty N₁) (_ : Nonempty N₂) (e : N₁ ⊕ N₂ ≃ N)
        (A₁ : Matrix N₁ N₁ ℤ) (A₂ : Matrix N₂ N₂ ℤ),
        A.submatrix e e = Matrix.fromBlocks A₁ 0 0 A₂ := by
  classical
  refine ⟨fun ⟨S, hS, hSc, hzero⟩ ↦ ⟨↥S, ↥(Sᶜ : Set N), hS.to_subtype, hSc.to_subtype,
    Equiv.Set.sumCompl S, A.submatrix Subtype.val Subtype.val,
    A.submatrix Subtype.val Subtype.val, ?_⟩, ?_⟩
  · ext (i | i) (j | j)
    · rfl
    · exact (hzero i.1 i.2 j.1 j.2).1
    · exact (hzero j.1 j.2 i.1 i.2).2
    · rfl
  · rintro ⟨N₁, N₂, ⟨x₁⟩, ⟨x₂⟩, e, A₁, A₂, hblk⟩
    refine ⟨Set.range (e ∘ Sum.inl), ⟨e (Sum.inl x₁), x₁, rfl⟩,
      ⟨e (Sum.inr x₂), fun ⟨a, ha⟩ ↦ Sum.inl_ne_inr (e.injective ha)⟩, ?_⟩
    rintro _ ⟨a, rfl⟩ j hj; obtain ⟨b | b, rfl⟩ := e.surjective j
    · exact (hj ⟨b, rfl⟩).elim
    · exact ⟨congrFun (congrFun hblk (Sum.inl a)) (Sum.inr b),
        congrFun (congrFun hblk (Sum.inr b)) (Sum.inl a)⟩

/-- Symmetric support connectivity implies `IsIrreducibleMatrix`. -/
theorem isIrreducibleMatrix_of_symmConnected {N : Type*} {A : Matrix N N ℤ}
    (hConn : ∀ u v : N, Relation.ReflTransGen (fun a b ↦ A a b ≠ 0 ∨ A b a ≠ 0) u v) :
    IsIrreducibleMatrix A := by
  rintro ⟨S, ⟨u, hu⟩, ⟨v, hv⟩, hzero⟩
  have hmem : ∀ w : N, Relation.ReflTransGen (fun a b ↦ A a b ≠ 0 ∨ A b a ≠ 0) u w → w ∈ S := by
    intro w hp; induction hp with
    | refl => exact hu
    | @tail x y _ hxy ih =>
      by_contra hy
      exact hxy.elim (fun h1 ↦ h1 (hzero x ih y hy).1) (fun h2 ↦ h2 (hzero x ih y hy).2)
  exact hv (hmem v (hConn u v))

/-- Directed strong connectivity implies `IsIrreducibleMatrix`. -/
theorem isIrreducibleMatrix_of_connected {N : Type*} {A : Matrix N N ℤ}
    (hConn : ∀ u v : N, Relation.ReflTransGen (fun a b ↦ A a b ≠ 0) u v) :
    IsIrreducibleMatrix A :=
  isIrreducibleMatrix_of_symmConnected fun u v ↦ by
    induction hConn u v with | refl => exact .refl | tail _ h ih => exact ih.tail (Or.inl h)

private lemma exists_const_of_isIrreducibleMatrix {N K : Type*} [Zero K] {A : Matrix N N ℤ}
    (hIrred : IsIrreducibleMatrix A) (μ : N → K) (hμ : ∀ a b : N, A a b ≠ 0 → μ a = μ b)
    (hSymm : ∀ a b : N, A a b = 0 ↔ A b a = 0) : ∃ d : K, ∀ a : N, μ a = d := by
  by_cases hN : Nonempty N
  · obtain ⟨a₀⟩ := hN; refine ⟨μ a₀, fun b₀ ↦ ?_⟩; by_contra hb₀
    exact hIrred ⟨{i | μ i = μ a₀}, ⟨a₀, rfl⟩, ⟨b₀, hb₀⟩, fun i hi j hj ↦
      let hij : A i j = 0 := by by_contra hne; exact hj ((hμ i j hne).symm.trans hi)
      ⟨hij, (hSymm i j).mp hij⟩⟩
  · rw [not_nonempty_iff] at hN; exact ⟨0, fun a ↦ hN.elim a⟩

private lemma mutColMatrix_conj_of_ne {M I K : Type*} [Fintype I] [DecidableEq I] [CommRing K]
    (wB : Matrix M I ℤ) (row : M ↪ I) (k : M) (Ω : Matrix I I K) (i : I) {j : I}
    (hj : j ≠ row k) :
    let Ek := (mutColMatrix wB row k).map (Int.cast : ℤ → K)
    (Ek * Ω * Ekᵀ) i j = (Ek * Ω) i j := by
  intro Ek; rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp [Ek, hj]
  · intro r _ hrj; simp [Ek, Matrix.transpose_apply, hj, Ne.symm hrj]
  · simp

private lemma prod_X_pow_eq_monomial {K I : Type*} [CommSemiring K] [Fintype I] (f : I → ℕ) :
    (∏ i : I, (MvPolynomial.X i : MvPolynomial I K) ^ f i) =
      MvPolynomial.monomial (∑ i : I, Finsupp.single i (f i)) 1 := by
  classical
  suffices ∀ s : Finset I, (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial I K) ^ f i) =
      MvPolynomial.monomial (∑ i ∈ s, Finsupp.single i (f i)) 1 from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | @insert i₀ s hi₀ ih =>
    rw [Finset.prod_insert hi₀, Finset.sum_insert hi₀, MvPolynomial.X_pow_eq_monomial, ih,
      MvPolynomial.monomial_mul_monomial, one_mul]

private lemma step_logCanonical_mutate {K F M I : Type*} [Field K] [CharZero K] [Field F]
    [Algebra K F] [Finite M] [DecidableEq M] [Fintype I] [DecidableEq I] {row : M ↪ I}
    {B : F →ₗ[K] F →ₗ[K] F} (hB : B.IsPoissonBracket) {s : ExtendedSeed row F} {k : M}
    (hSkew : IsSkewPrincipal s.E) (hx : ∀ i, s.x i ≠ 0) {Ω : Matrix I I K} (hΩ_skew : Ωᵀ = -Ω)
    (hΩ : IsLogCanonicalOn B s.x Ω) {d : K}
    (hProd : ∀ (a : M) (r : I), ((extMatrixOfExchange s.E).map (Int.cast : ℤ → K) * Ω) a r =
      if r = row a then d else 0) :
    let Ek := (mutColMatrix (extMatrixOfExchange s.E) row k).map (Int.cast : ℤ → K)
    IsLogCanonicalOn B (s.mutate k).x (Ek * Ω * Ekᵀ) ∧ (Ek * Ω * Ekᵀ)ᵀ = -(Ek * Ω * Ekᵀ) ∧
      ∀ (a : M) (r : I),
        ((extMatrixOfExchange (s.E.mutation k)).map (Int.cast : ℤ → K) * (Ek * Ω * Ekᵀ)) a r =
          if r = row a then d else 0 := by
  let _ := Fintype.ofFinite M
  intro Ek; let wB := extMatrixOfExchange s.E
  have hkk : wB k (row k) = 0 := extMatrixOfExchange_row_self s.E k
  let EkNeg := (mutColMatrix (-wB) row k).map (Int.cast : ℤ → K)
  have hΩ'_skew : (Ek * Ω * Ekᵀ)ᵀ = -(Ek * Ω * Ekᵀ) := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul, hΩ_skew]
    simp [Matrix.mul_assoc]
  have hPosLog := isLogCanonicalOn_zpow_prod hB hx (mutColMatrix wB row k) hΩ
  have hNegLog := isLogCanonicalOn_zpow_prod hB hx (mutColMatrix (-wB) row k) hΩ
  have hNegMon : extPosMonomial s.x (-wB) k = extNegMonomial s.x wB k := by
    simp only [extPosMonomial_def, extNegMonomial_def, Matrix.neg_apply, posPart_neg]
  have hDiffRow : ∀ j : I, j ≠ row k → (Ek * Ω * Ekᵀ) (row k) j = (EkNeg * Ω * EkNegᵀ) (row k) j :=
    fun j hj ↦ by
      rw [mutColMatrix_conj_of_ne wB row k Ω (row k) hj,
        mutColMatrix_conj_of_ne (-wB) row k Ω (row k) hj]
      have h0 := hProd k j; rw [ite_eq_right_iff.mpr fun h ↦ (hj h).elim] at h0
      have hsub : (Ek * Ω) (row k) j - (EkNeg * Ω) (row k) j =
          (wB.map (Int.cast : ℤ → K) * Ω) k j := by
        simp only [Matrix.mul_apply, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [← sub_mul]; congr 1
        by_cases hr : r = row k
        · subst hr; simp [Ek, EkNeg, hkk]
        · simp only [Ek, EkNeg, wB, Matrix.map_apply, mutColMatrix_apply, ↓reduceIte, hr,
            Matrix.neg_apply, posPart_neg, ← Int.cast_sub, posPart_sub_negPart]
      exact sub_eq_zero.mp (hsub.trans h0)
  have hRowCalc : ∀ j : I, j ≠ row k → B ((s.mutate k).x (row k)) ((s.mutate k).x j) =
      algebraMap K F ((Ek * Ω * Ekᵀ) (row k) j) * (s.mutate k).x (row k) * (s.mutate k).x j := by
    intro j hj
    have hp := (isLogCanonicalOn_iff _ _ _).mp hPosLog (row k) j
    have hn := (isLogCanonicalOn_iff _ _ _).mp hNegLog (row k) j
    rw [prod_zpow_mutColMatrix s.x row hkk (row k), prod_zpow_mutColMatrix s.x row hkk j] at hp
    simp only [↓reduceIte, hj] at hp
    rw [prod_zpow_mutColMatrix s.x row (by simp [hkk]) (row k),
      prod_zpow_mutColMatrix s.x row (by simp [hkk]) j] at hn
    simp only [↓reduceIte, hj, hNegMon] at hn
    have hDiff' : ((mutColMatrix (-wB) row k).map (Int.cast : ℤ → K) * Ω *
        ((mutColMatrix (-wB) row k).map (Int.cast : ℤ → K))ᵀ) (row k) j =
        (Ek * Ω * Ekᵀ) (row k) j := (hDiffRow j hj).symm
    rw [hDiff'] at hn
    have hp' : B ((s.x (row k))⁻¹ * extPosMonomial s.x wB k) (s.x j) =
        algebraMap K F ((Ek * Ω * Ekᵀ) (row k) j) *
          ((s.x (row k))⁻¹ * extPosMonomial s.x wB k) * s.x j := hp
    rw [ExtendedSeed.mutate_x_of_ne _ _ hj, ExtendedSeed.mutate_x_row_same, extExchangeBinomial_def,
      show (s.x (row k))⁻¹ * (extPosMonomial s.x (extMatrixOfExchange s.E) k +
          extNegMonomial s.x (extMatrixOfExchange s.E) k) =
        (s.x (row k))⁻¹ * extPosMonomial s.x wB k + (s.x (row k))⁻¹ * extNegMonomial s.x wB k by
          dsimp [wB]; ring,
      map_add, LinearMap.add_apply, hp', hn]; ring
  refine ⟨(isLogCanonicalOn_iff _ _ _).mpr fun i j ↦ ?_, hΩ'_skew, fun a r ↦ ?_⟩
  · by_cases hi : i = row k
    · subst hi; by_cases hj : j = row k
      · subst hj
        have hdiag0 : (Ek * Ω * Ekᵀ) (row k) (row k) = 0 := CharZero.eq_neg_self_iff.mp
          (by simpa [Matrix.transpose_apply] using congrFun (congrFun hΩ'_skew (row k)) (row k))
        simp [hB.apply_self, hdiag0]
      · exact hRowCalc j hj
    · by_cases hj : j = row k
      · subst hj
        have hsk' : (Ek * Ω * Ekᵀ) i (row k) = -(Ek * Ω * Ekᵀ) (row k) i := by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hΩ'_skew (row k)) i
        rw [hB.skew, hRowCalc i hi, hsk', map_neg]; ring
      · have hp := (isLogCanonicalOn_iff _ _ _).mp hPosLog i j
        rw [prod_zpow_mutColMatrix s.x row hkk i, prod_zpow_mutColMatrix s.x row hkk j] at hp
        simp only [↓reduceIte, hi, hj] at hp
        rw [ExtendedSeed.mutate_x_of_ne _ _ hi, ExtendedSeed.mutate_x_of_ne _ _ hj, hp]
  · let Jk := (mutRowMatrix wB row k).map (Int.cast : ℤ → K)
    have hEk_sq : Ek * Ek = 1 := by
      change (mutColMatrix wB row k).map (Int.castRingHom K) *
        (mutColMatrix wB row k).map (Int.castRingHom K) = 1
      rw [← Matrix.map_mul, mutColMatrix_mul_self, Matrix.map_one _ (map_zero _) (map_one _)]
    have hmutK : (extMatrixOfExchange (s.E.mutation k)).map (Int.cast : ℤ → K) =
        Jk * wB.map (Int.cast : ℤ → K) * Ek := by
      rw [extMatrixOfExchange_mutation_eq_mul]
      change (mutRowMatrix wB row k * wB * mutColMatrix wB row k).map (Int.castRingHom K) =
        (mutRowMatrix wB row k).map (Int.castRingHom K) * wB.map (Int.castRingHom K) *
          (mutColMatrix wB row k).map (Int.castRingHom K)
      rw [Matrix.map_mul, Matrix.map_mul]
    have hmid : (extMatrixOfExchange (s.E.mutation k)).map (Int.cast : ℤ → K) * (Ek * Ω * Ekᵀ) =
        Jk * ((wB.map (Int.cast : ℤ → K) * Ω) * Ekᵀ) := by
      rw [hmutK]; calc
        (Jk * wB.map (Int.cast : ℤ → K) * Ek) * (Ek * Ω * Ekᵀ)
            = Jk * wB.map (Int.cast : ℤ → K) * (Ek * Ek) * Ω * Ekᵀ := by simp [Matrix.mul_assoc]
        _ = Jk * ((wB.map (Int.cast : ℤ → K) * Ω) * Ekᵀ) := by
              rw [hEk_sq, Matrix.mul_one]; simp [Matrix.mul_assoc]
    have hWEk : ∀ (b : M) (r' : I),
        ((wB.map (Int.cast : ℤ → K) * Ω) * Ekᵀ) b r' = d * Ek r' (row b) := fun b r' ↦ by
      rw [Matrix.mul_apply, Finset.sum_eq_single (row b)]
      · simp [wB, hProd]
      · intro s' _ hs'; simp [wB, hProd, hs']
      · simp
    rw [hmid, Matrix.mul_apply]; simp_rw [hWEk]
    by_cases hak : a = k
    · subst hak; rw [Finset.sum_eq_single a]
      · by_cases hrk : r = row a <;> simp [Jk, Ek, hrk]
      · intro b _ hba; simp [Jk, Ne.symm hba, hba]
      · simp
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hak, Finset.mem_univ k⟩),
        Finset.sum_eq_zero, add_zero]
      · by_cases hrk : r = row k
        · subst hrk
          have hrow_ne : row a ≠ row k := fun h ↦ hak (row.injective h)
          have hskew_pos : (Int.cast ((extMatrixOfExchange s.E k (row a))⁺) : K) =
              Int.cast ((extMatrixOfExchange s.E a (row k))⁻) := by
            rw [hSkew.extMatrixOfExchange_row k a, posPart_neg]
          simp only [Jk, Ek, wB, Matrix.map_apply, mutRowMatrix_apply, mutColMatrix_apply, hak,
            hrow_ne, Ne.symm hrow_ne, ↓reduceIte, Int.cast_one, Int.cast_neg]
          rw [hskew_pos]; ring
        · by_cases hra : r = row a
          · subst hra; simp [Jk, Ek, hak, hrk]
          · simp [Jk, Ek, hak, hrk, hra]
      · intro b hb; simp [Jk, Ne.symm (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1,
          (Finset.mem_erase.mp hb).1]

/-- Characterization of cluster-compatible Poisson brackets in $\tau$-coordinates: under
skew-symmetry, full row rank, and irreducibility of the principal block of `E`, `B` is compatible
with `stdExtendedSeed K row E` iff its $\tau$-matrix has mutable rows proportional to
$\widetilde{B}$. -/
theorem isClusterCompatible_iff_tauSubmatrix_smul {K M I : Type*} [Field K] [CharZero K]
    [Finite M] [DecidableEq M] [Fintype I] [DecidableEq I] {row : M ↪ I}
    (E : TauCeti.ExchangeMatrix row) (hSkew : IsSkewPrincipal E)
    (hRank : LinearIndependent ℚ (fun k : M ↦ (extMatrixOfExchange E).map (Int.cast : ℤ → ℚ) k))
    (hIrred : IsIrreducibleMatrix (E.matrix.submatrix row id)) {Bhat : Matrix I I ℤ}
    (hBhat : Bhatᵀ = -Bhat)
    (hExt : ∀ (k : M) (j : I), Bhat (row k) j = extMatrixOfExchange E k j) {κ : I → ℤ}
    (hκ : ∀ k : M, κ (row k) = 0) (hDet : (tauExponentMatrix Bhat κ).det ≠ 0)
    {B : AmbientField K I →ₗ[K] AmbientField K I →ₗ[K] AmbientField K I}
    (hB : B.IsPoissonBracket) :
    IsClusterCompatible B (stdExtendedSeed K row E) ↔
      ∃ Ω_τ : Matrix I I K,
        IsLogCanonicalOn B (tauCluster (stdExtendedCluster K I) Bhat κ) Ω_τ ∧
        ∃ c : K, Ω_τ.submatrix row id =
          c • (extMatrixOfExchange E).map (Int.cast : ℤ → K) := by
  let _ := Fintype.ofFinite M
  let x₀ := stdExtendedCluster K I; let s₀ := stdExtendedSeed K row E
  let wB := extMatrixOfExchange E; let wBK := wB.map (Int.cast : ℤ → K)
  let AK := (tauExponentMatrix Bhat κ).map (Int.cast : ℤ → K)
  have hx₀ : ∀ i : I, x₀ i ≠ 0 := stdExtendedCluster_ne_zero
  have hA_row : ∀ (k : M) (i : I), AK (row k) i = wBK k i := fun k i ↦ by
    have hd : Matrix.diagonal κ (row k) i = 0 := by
      by_cases hi : row k = i; · subst hi; simp [hκ k]
      · exact Matrix.diagonal_apply_ne _ hi
    simp [AK, wBK, wB, tauExponentMatrix_apply, hd, hExt k i]
  have hA_col : ∀ (j : I) (k : M), AK j (row k) = -wBK k j := fun j k ↦ by
    have hd : Matrix.diagonal κ j (row k) = 0 := by
      by_cases hj : j = row k; · subst hj; simp [hκ k]
      · exact Matrix.diagonal_apply_ne _ hj
    have hsk : Bhat j (row k) = -extMatrixOfExchange E k j := by
      simpa [Matrix.transpose_apply, hExt k j] using congrFun (congrFun hBhat (row k)) j
    simp [AK, wBK, wB, tauExponentMatrix_apply, hd, hsk]
  rw [isClusterCompatible_iff]; constructor
  · rintro ⟨_, hWords⟩; obtain ⟨Ω, hΩ⟩ := hWords []
    rw [ExtendedSeed.mutateWord_nil, stdExtendedSeed_x] at hΩ
    have hΩ_skew : Ωᵀ = -Ω := (eq_logCanonicalRatBracket_of_isLogCanonicalOn hB hΩ).1
    have hOffDiag : ∀ (k : M) (j : I), j ≠ row k → (wBK * Ω) k j = 0 := fun k j hj ↦ by
      obtain ⟨Ω', hΩ'⟩ := hWords [k]; rw [ExtendedSeed.mutateWord_singleton] at hΩ'
      have hkk : wB k (row k) = 0 := extMatrixOfExchange_row_self E k
      have hk_nz : ∃ i₀ : I, wB k i₀ ≠ 0 := by
        by_contra hAll; push Not at hAll; refine hRank.ne_zero k (funext fun i ↦ ?_)
        change ((wB k i : ℤ) : ℚ) = 0; simp [hAll i]
      obtain ⟨i₀, hi₀⟩ := hk_nz
      set dPos : I →₀ ℕ := ∑ i : I, Finsupp.single i (wB k i)⁺.toNat
      set dNeg : I →₀ ℕ := ∑ i : I, Finsupp.single i (wB k i)⁻.toNat
      have hd_ne : dPos ≠ dNeg := fun hd ↦ by
        have heval : dPos i₀ = dNeg i₀ := DFunLike.congr_fun hd i₀
        simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, dPos, dNeg] at heval
        rcases lt_or_gt_of_ne hi₀ with hlt | hgt
        · rw [posPart_eq_zero.mpr hlt.le, negPart_eq_neg.mpr hlt.le] at heval; omega
        · rw [posPart_eq_self.mpr hgt.le, negPart_eq_zero.mpr hgt.le] at heval; omega
      set pPos : MvPolynomial I K := MvPolynomial.monomial dPos 1
      set pNeg : MvPolynomial I K := MvPolynomial.monomial dNeg 1
      have hMpos_eq : extPosMonomial x₀ wB k =
          algebraMap (MvPolynomial I K) (AmbientField K I) pPos := by
        simp only [extPosMonomial_def, x₀, stdExtendedCluster_apply, ← map_pow, ← map_prod,
          prod_X_pow_eq_monomial, pPos, dPos]
      have hMneg_eq : extNegMonomial x₀ wB k =
          algebraMap (MvPolynomial I K) (AmbientField K I) pNeg := by
        simp only [extNegMonomial_def, x₀, stdExtendedCluster_apply, ← map_pow, ← map_prod,
          prod_X_pow_eq_monomial, pNeg, dNeg]
      let Ek := (mutColMatrix wB row k).map (Int.cast : ℤ → K)
      let EkNeg := (mutColMatrix (-wB) row k).map (Int.cast : ℤ → K)
      let cPos : K := (Ek * Ω * Ekᵀ) (row k) j
      let cNeg : K := (EkNeg * Ω * EkNegᵀ) (row k) j
      have hp := (isLogCanonicalOn_iff _ _ _).mp
        (isLogCanonicalOn_zpow_prod hB hx₀ (mutColMatrix wB row k) hΩ) (row k) j
      have hn := (isLogCanonicalOn_iff _ _ _).mp
        (isLogCanonicalOn_zpow_prod hB hx₀ (mutColMatrix (-wB) row k) hΩ) (row k) j
      rw [prod_zpow_mutColMatrix x₀ row hkk (row k), prod_zpow_mutColMatrix x₀ row hkk j] at hp
      simp only [↓reduceIte, hj] at hp
      rw [prod_zpow_mutColMatrix x₀ row (by simp [hkk]) (row k),
        prod_zpow_mutColMatrix x₀ row (by simp [hkk]) j] at hn
      simp only [↓reduceIte, hj, show extPosMonomial x₀ (-wB) k = extNegMonomial x₀ wB k by
        simp [extPosMonomial_def, extNegMonomial_def, posPart_neg]] at hn
      have hEq1 : B ((s₀.mutate k).x (row k)) (x₀ j) =
          (x₀ (row k))⁻¹ * (algebraMap K _ cPos * extPosMonomial x₀ wB k +
            algebraMap K _ cNeg * extNegMonomial x₀ wB k) * x₀ j := by
        rw [ExtendedSeed.mutate_x_row_same, stdExtendedSeed_x, stdExtendedSeed_E,
          extExchangeBinomial_def,
          show (x₀ (row k))⁻¹ * (extPosMonomial x₀ (extMatrixOfExchange E) k +
              extNegMonomial x₀ (extMatrixOfExchange E) k) =
            (x₀ (row k))⁻¹ * extPosMonomial x₀ wB k +
              (x₀ (row k))⁻¹ * extNegMonomial x₀ wB k by dsimp [wB]; ring,
          map_add, LinearMap.add_apply, hp, hn]; dsimp [cPos, cNeg]; ring
      have hscalar : ∀ r : K, algebraMap K (AmbientField K I) r =
          algebraMap (MvPolynomial I K) (AmbientField K I) (MvPolynomial.C r) := fun r ↦ by
        rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      have hEq2 := (isLogCanonicalOn_iff _ _ _).mp hΩ' (row k) j
      rw [ExtendedSeed.mutate_x_of_ne _ _ hj, stdExtendedSeed_x] at hEq2
      have hEqRat : (x₀ (row k))⁻¹ * algebraMap (MvPolynomial I K) (AmbientField K I)
          (MvPolynomial.C (Ω' (row k) j) * (pPos + pNeg)) * x₀ j =
          (x₀ (row k))⁻¹ * algebraMap (MvPolynomial I K) (AmbientField K I)
            (MvPolynomial.C cPos * pPos + MvPolynomial.C cNeg * pNeg) * x₀ j := by
        calc
          _ = B ((s₀.mutate k).x (row k)) (x₀ j) := by
            rw [hEq2, ExtendedSeed.mutate_x_row_same, stdExtendedSeed_x, stdExtendedSeed_E,
              extExchangeBinomial_def]
            change _ = algebraMap K _ (Ω' (row k) j) *
              ((x₀ (row k))⁻¹ * (extPosMonomial x₀ wB k + extNegMonomial x₀ wB k)) * x₀ j
            rw [hMpos_eq, hMneg_eq, map_mul, map_add, ← hscalar]; ring
          _ = _ := by
            rw [hEq1, hMpos_eq, hMneg_eq, hscalar cPos, hscalar cNeg, ← map_mul, ← map_mul,
              ← map_add]
      have hPolyEq : MvPolynomial.C (Ω' (row k) j) * (pPos + pNeg) =
          MvPolynomial.C cPos * pPos + MvPolynomial.C cNeg * pNeg :=
        IsFractionRing.injective (MvPolynomial I K) (AmbientField K I) <|
          mul_right_cancel₀ (hx₀ j) <| mul_left_cancel₀ (inv_ne_zero (hx₀ (row k))) <| by
            simpa [mul_assoc] using hEqRat
      have hcPos : Ω' (row k) j = cPos := by
        simpa [pPos, pNeg, mul_add, MvPolynomial.lcoeff_apply, MvPolynomial.C_mul_monomial,
          hd_ne, hd_ne.symm] using congrArg (MvPolynomial.lcoeff K dPos) hPolyEq
      have hcNeg : Ω' (row k) j = cNeg := by
        simpa [pPos, pNeg, mul_add, MvPolynomial.lcoeff_apply, MvPolynomial.C_mul_monomial,
          hd_ne, hd_ne.symm] using congrArg (MvPolynomial.lcoeff K dNeg) hPolyEq
      have hdiff : cPos - cNeg = (wBK * Ω) k j := by
        dsimp [cPos, cNeg]
        rw [mutColMatrix_conj_of_ne wB row k Ω (row k) hj,
           mutColMatrix_conj_of_ne (-wB) row k Ω (row k) hj]
        simp only [Matrix.mul_apply, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [← sub_mul]; congr 1
        by_cases hr : r = row k
        · subst hr; simp [wBK, hkk]
        · simp only [wBK, Matrix.map_apply, mutColMatrix_apply, ↓reduceIte, hr,
            Matrix.neg_apply, posPart_neg, ← Int.cast_sub, posPart_sub_negPart]
      rw [← hdiff, ← hcPos, ← hcNeg, sub_self]
    let μ : M → K := fun k ↦ (wBK * Ω) k (row k)
    have hProdEntry : ∀ (k : M) (j : I), (wBK * Ω) k j = if j = row k then μ k else 0 :=
      fun k j ↦ by by_cases hj : j = row k <;> simp [hj, μ, hOffDiag k j]
    have hμ_edge : ∀ a b : M, (E.matrix.submatrix row id) a b ≠ 0 → μ a = μ b := fun a b hab ↦ by
      have hW_skew : (wBK * Ω * wBKᵀ) a b = -(wBK * Ω * wBKᵀ) b a := by
        have hs : (wBK * Ω * wBKᵀ)ᵀ = -(wBK * Ω * wBKᵀ) := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul, hΩ_skew]
          simp [Matrix.mul_assoc]
        simpa [Matrix.transpose_apply] using congrFun (congrFun hs b) a
      have heval : ∀ x y : M, (wBK * Ω * wBKᵀ) x y = μ x * wBK y (row x) := fun x y ↦ by
        rw [Matrix.mul_apply, Finset.sum_eq_single (row x)]
        · simp [hProdEntry]
        · intro r _ hr; simp [hProdEntry, hr]
        · simp
      rw [heval a b, heval b a] at hW_skew
      have hprin : wBK a (row b) = -wBK b (row a) := by
        change Int.cast (extMatrixOfExchange E a (row b)) =
          -Int.cast (extMatrixOfExchange E b (row a))
        rw [hSkew.extMatrixOfExchange_row a b, Int.cast_neg]
      rw [hprin] at hW_skew
      have hzero : (μ a - μ b) * wBK b (row a) = 0 := by linear_combination hW_skew
      have hab' : wB b (row a) ≠ 0 := by simpa [wB] using hab
      exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right (Int.cast_ne_zero.mpr hab'))
    obtain ⟨d, hd⟩ := exists_const_of_isIrreducibleMatrix hIrred μ hμ_edge
      fun a b ↦ E.isSkewSymmetrizer.apply_eq_zero_iff
    refine ⟨AK * Ω * AKᵀ, isLogCanonicalOn_tauCluster_of_isLogCanonicalOn hB hx₀ Bhat κ hΩ,
      -d, ?_⟩
    ext k j; simp only [Matrix.submatrix_apply, id_eq, Matrix.smul_apply, smul_eq_mul]
    have hAK_mul : ∀ r : I, (AK * Ω) (row k) r = if r = row k then d else 0 := fun r ↦ by
      rw [show (AK * Ω) (row k) r = (wBK * Ω) k r by simp [Matrix.mul_apply, hA_row],
        hProdEntry, hd k]
    rw [Matrix.mul_apply, Finset.sum_eq_single (row k)]
    · simp only [hAK_mul, ↓reduceIte, Matrix.transpose_apply, hA_col j k]; ring
    · intro r _ hr; rw [hAK_mul r, ite_eq_right_iff.mpr fun h ↦ (hr h).elim, zero_mul]
    · simp
  · rintro ⟨Ω_τ, hΩ_τ, c, hc⟩
    have hΩ₀ : IsLogCanonicalOn B x₀ (AK⁻¹ * Ω_τ * (AK⁻¹)ᵀ) :=
      isLogCanonicalOn_of_isLogCanonicalOn_tauCluster hB hx₀ hDet hΩ_τ
    set Ω₀ := AK⁻¹ * Ω_τ * (AK⁻¹)ᵀ
    have hΩ₀_skew : Ω₀ᵀ = -Ω₀ := (eq_logCanonicalRatBracket_of_isLogCanonicalOn hB hΩ₀).1
    have hAK_det : IsUnit AK.det :=
      IsUnit.mk0 _ (by rw [det_map_intCast]; exact Int.cast_ne_zero.mpr hDet)
    have hAK_conj : AK * Ω₀ * AKᵀ = Ω_τ := by
      dsimp [Ω₀]; have h1 : AK * AK⁻¹ = 1 := Matrix.mul_nonsing_inv _ hAK_det
      calc
        AK * (AK⁻¹ * Ω_τ * (AK⁻¹)ᵀ) * AKᵀ = (AK * AK⁻¹) * Ω_τ * (AK * AK⁻¹)ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Ω_τ := by rw [h1, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
    let D : Matrix M I K := Matrix.of fun k r ↦ if r = row k then -c else 0
    have hD_mul : (wBK * Ω₀) * AKᵀ = D * AKᵀ := by
      ext k j
      have hL : ((wBK * Ω₀) * AKᵀ) k j = Ω_τ (row k) j := by
        rw [← hAK_conj]; simp [Matrix.mul_apply, hA_row]
      have hR : (D * AKᵀ) k j = c * wBK k j := by
        rw [Matrix.mul_apply, Finset.sum_eq_single (row k)]
        · simp [D, hA_col j k]
        · intro r _ hr; simp [D, hr]
        · simp
      have hcj := congrFun (congrFun hc k) j
      simp only [Matrix.submatrix_apply, id_eq, Matrix.smul_apply, smul_eq_mul] at hcj
      rw [hL, hR, hcj]
    have hProd₀ : ∀ (k : M) (r : I), (wBK * Ω₀) k r = if r = row k then -c else 0 := by
      have hAKt_det : IsUnit AKᵀ.det := by simpa [Matrix.det_transpose] using hAK_det
      have hEq : wBK * Ω₀ = D := by
        calc
          wBK * Ω₀ = (wBK * Ω₀) * (AKᵀ * (AKᵀ)⁻¹) := by
            rw [Matrix.mul_nonsing_inv _ hAKt_det, Matrix.mul_one]
          _ = D := by
            rw [← Matrix.mul_assoc, hD_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hAKt_det,
              Matrix.mul_one]
      exact fun k r ↦ congrFun (congrFun hEq k) r
    refine ⟨hB, fun w ↦ ?_⟩
    suffices ∀ w : List M, ∃ Ω : Matrix I I K,
        IsLogCanonicalOn B (s₀.mutateWord w).x Ω ∧ Ωᵀ = -Ω ∧
        ∀ (a : M) (r : I),
          ((extMatrixOfExchange (s₀.mutateWord w).E).map (Int.cast : ℤ → K) * Ω) a r =
            if r = row a then -c else 0 by
      obtain ⟨Ω, h1, _, _⟩ := this w; exact ⟨Ω, h1⟩
    intro w; induction w using List.reverseRecOn with
    | nil =>
      rw [ExtendedSeed.mutateWord_nil, stdExtendedSeed_x, stdExtendedSeed_E]
      exact ⟨Ω₀, hΩ₀, hΩ₀_skew, hProd₀⟩
    | append_singleton w k ih =>
      obtain ⟨Ω, hLog, hSkΩ, hPr⟩ := ih
      rw [ExtendedSeed.mutateWord_append, ExtendedSeed.mutateWord_singleton, ExtendedSeed.mutate_E]
      have hs₀Skew : IsSkewPrincipal s₀.E := (stdExtendedSeed_E K row E).symm ▸ hSkew
      obtain ⟨h1, h2, h3⟩ := step_logCanonical_mutate hB
        (ExtendedSeed.isSkewPrincipal_mutateWord hs₀Skew w)
        (stdExtendedSeed_mutateWord_x_ne_zero E w) hSkΩ hLog hPr
      exact ⟨_, h1, h2, h3⟩

/-- Transported $\tau$-coordinate compatibility characterization along
`φ : AmbientField K I ≃ₐ[K] F`. -/
theorem isClusterCompatible_mapAlgEquiv_iff_tauSubmatrix_smul {K F M I : Type*} [Field K]
    [CharZero K] [Field F] [Algebra K F] [Finite M] [DecidableEq M] [Fintype I] [DecidableEq I]
    {row : M ↪ I} (φ : AmbientField K I ≃ₐ[K] F) (E : TauCeti.ExchangeMatrix row)
    (hSkew : IsSkewPrincipal E)
    (hRank : LinearIndependent ℚ (fun k : M ↦ (extMatrixOfExchange E).map (Int.cast : ℤ → ℚ) k))
    (hIrred : IsIrreducibleMatrix (E.matrix.submatrix row id)) {Bhat : Matrix I I ℤ}
    (hBhat : Bhatᵀ = -Bhat)
    (hExt : ∀ (k : M) (j : I), Bhat (row k) j = extMatrixOfExchange E k j) {κ : I → ℤ}
    (hκ : ∀ k : M, κ (row k) = 0) (hDet : (tauExponentMatrix Bhat κ).det ≠ 0)
    {BF : F →ₗ[K] F →ₗ[K] F} (hBF : BF.IsPoissonBracket) :
    IsClusterCompatible BF ((stdExtendedSeed K row E).mapAlgEquiv φ) ↔
      ∃ Ω_τ : Matrix I I K,
        IsLogCanonicalOn BF
          (tauCluster (((stdExtendedSeed K row E).mapAlgEquiv φ).x) Bhat κ) Ω_τ ∧
        ∃ c : K, Ω_τ.submatrix row id =
          c • (extMatrixOfExchange E).map (Int.cast : ℤ → K) := by
  let B₀ : AmbientField K I →ₗ[K] AmbientField K I →ₗ[K] AmbientField K I :=
    { toFun u := ⟨⟨fun v ↦ φ.symm (BF (φ u) (φ v)), fun _ _ ↦ by simp⟩, fun _ _ ↦ by simp⟩
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp }
  have hB₀ : B₀.IsPoissonBracket := (LinearMap.isPoissonBracket_iff B₀).mpr
    ⟨fun u ↦ by simp [B₀, hBF.apply_self], fun u v w ↦ by simp [B₀, ← map_add, hBF.jacobi],
      fun u v w ↦ by simp [B₀, hBF.leibniz_right]⟩
  have hLogEquiv : ∀ (u : I → AmbientField K I) (Ω : Matrix I I K),
      IsLogCanonicalOn BF (φ ∘ u) Ω ↔ IsLogCanonicalOn B₀ u Ω := fun u Ω ↦ by
    simp only [isLogCanonicalOn_iff]
    exact ⟨fun h i j ↦ φ.injective (by simpa [B₀, Function.comp_apply] using h i j),
      fun h i j ↦ by simpa [B₀, Function.comp_apply] using congrArg φ (h i j)⟩
  have hCompatEquiv : IsClusterCompatible BF ((stdExtendedSeed K row E).mapAlgEquiv φ) ↔
      IsClusterCompatible B₀ (stdExtendedSeed K row E) := by
    simp only [isClusterCompatible_iff, hBF, hB₀, true_and, ExtendedSeed.mapAlgEquiv_mutateWord]
    refine forall_congr' fun w ↦ exists_congr fun Ω ↦ ?_
    rw [show (((stdExtendedSeed K row E).mutateWord w).mapAlgEquiv φ).x =
      φ ∘ ((stdExtendedSeed K row E).mutateWord w).x from
      funext (ExtendedSeed.mapAlgEquiv_x_apply φ _)]
    exact hLogEquiv _ Ω
  have hTauMap : tauCluster (((stdExtendedSeed K row E).mapAlgEquiv φ).x) Bhat κ =
      φ ∘ tauCluster (stdExtendedCluster K I) Bhat κ := by ext j; simp [tauCluster_apply]
  rw [hCompatEquiv, hTauMap,
    isClusterCompatible_iff_tauSubmatrix_smul E hSkew hRank hIrred hBhat hExt hκ hDet hB₀]
  exact exists_congr fun Ω_τ ↦ and_congr_left fun _ ↦ (hLogEquiv _ Ω_τ).symm

end IrreducibilityAndCharacterization

end Papers.arxiv_0909_0361
