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

public import PaperLib.Algebra.Lie.SpecialLinear.Parabolic
public import PaperLib.LinearAlgebra.Grassmannian.PluckerChart
public import Papers.arxiv_0909_0361.SklyaninBracket

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.Algebra.Lie.GeneralLinear.Basic

/-!
# Parabolic Subgroup $\mathcal{P}_k \le \mathrm{SL}_n$, Homogeneous Quotient, and Poisson Ideal

This module formalizes the maximal parabolic subgroup $\mathcal{P}_k \le \mathrm{SL}_n(K)$ and
its Lie algebra relation to `LieAlgebra.SpecialLinear.maxParabolic`, the homogeneous quotient
bijection $\mathcal{P}_k \backslash \mathrm{SL}_n(K) \simeq \mathrm{Grassmannian}\, K\, k\,
(\mathrm{Fin}\, n \to K)$ together with right $\mathrm{SL}_n$-equivariance, and the Poisson
defining ideal `parabolicDefiningIdeal` of $\mathcal{P}_k$ for every scaled Sklyanin bracket
`slScaledSklyaninBracket c S`, proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-0909.0361».parabolicSubgroup`,
  `Papers.«arxiv-0909.0361».parabolicLieSubalgebra`,
  `Papers.«arxiv-0909.0361».transpose_mem_maxParabolic_iff`,
  `Papers.«arxiv-0909.0361».slTopRows`,
  `Papers.«arxiv-0909.0361».parabolicTopBlock`,
  `Papers.«arxiv-0909.0361».slToGrassmannian`,
  `Papers.«arxiv-0909.0361».parabolicQuotientEquivGrassmannian`,
  `Papers.«arxiv-0909.0361».parabolicQuotientEquivGrassmannian_right_mul`: maximal parabolic
  subgroup, Lie algebra correspondence, and $\mathrm{SL}_n$-equivariant homogeneous Grassmannian
  identification $\mathcal{P}_k \backslash \mathrm{SL}_n \simeq G_k(n)$.
- `Papers.«arxiv-0909.0361».parabolicDefiningIdeal`,
  `Papers.«arxiv-0909.0361».ParabolicCoord`,
  `Papers.«arxiv-0909.0361».isPoissonIdeal_parabolicDefiningIdeal`,
  `Papers.«arxiv-0909.0361».parabolicSklyaninBracket`,
  `Papers.«arxiv-0909.0361».isPoissonAlgHom_parabolicQuotient`: algebraic coordinate ring of
  $\mathcal{P}_k$ and proof that $\mathcal{P}_k$ is a Poisson-Lie subgroup of
  $(\mathrm{SL}_n, \{-, -\}_{c R_0 + S \pi_0})$.

## Source correspondence

- `poisongrass2.tex`:
  - Section 4.1 (lines 606–621): `Papers.«arxiv-0909.0361».parabolicSubgroup`,
    `Papers.«arxiv-0909.0361».parabolicQuotientEquivGrassmannian`,
    `Papers.«arxiv-0909.0361».parabolicQuotientEquivGrassmannian_right_mul`,
    `Papers.«arxiv-0909.0361».isPoissonIdeal_parabolicDefiningIdeal`,
    `Papers.«arxiv-0909.0361».parabolicSklyaninBracket`,
    `Papers.«arxiv-0909.0361».isPoissonAlgHom_parabolicQuotient`.
-/

public section

namespace Papers.arxiv_0909_0361

open scoped Matrix
universe u

/-! ### 1. Parabolic Subgroup $\mathcal{P}_k \le \mathrm{SL}_n$ and Homogeneous Grassmannian -/

section ParabolicGroupAndQuotient

private lemma sl_coe_mul {R : Type*} [CommRing R] {n : ℕ}
    (P Q : Matrix.SpecialLinearGroup (Fin n) R) :
    ((P * Q : Matrix.SpecialLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) =
      (P : Matrix (Fin n) (Fin n) R) * (Q : Matrix (Fin n) (Fin n) R) := rfl

private lemma sl_coe_one {R : Type*} [CommRing R] {n : ℕ} :
    ((1 : Matrix.SpecialLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) = 1 := rfl

private lemma sl_mul_inv_coe {R : Type*} [CommRing R] {n : ℕ}
    (P : Matrix.SpecialLinearGroup (Fin n) R) :
    (P : Matrix (Fin n) (Fin n) R) *
      ((P⁻¹ : Matrix.SpecialLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) = 1 := by
  rw [← sl_coe_mul, mul_inv_cancel, sl_coe_one]

private lemma sl_inv_mul_coe {R : Type*} [CommRing R] {n : ℕ}
    (P : Matrix.SpecialLinearGroup (Fin n) R) :
    ((P⁻¹ : Matrix.SpecialLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) *
      (P : Matrix (Fin n) (Fin n) R) = 1 := by
  rw [← sl_coe_mul, inv_mul_cancel, sl_coe_one]

private def lowerPrefixSubspace (K : Type*) [Field K] (k n : ℕ) : Submodule K (Fin n → K) where
  carrier := { v | ∀ b : Fin n, k ≤ b.1 → v b = 0 }
  add_mem' ha hb b hkb := by simp [ha b hkb, hb b hkb]
  zero_mem' _ _ := rfl
  smul_mem' r _ ha b hkb := by simp [ha b hkb]

private lemma parabolic_inv_mem {K : Type*} [Field K] {k n : ℕ}
    {P : Matrix.SpecialLinearGroup (Fin n) K}
    (hP : ∀ a b : Fin n, a.1 < k → k ≤ b.1 → (P : Matrix (Fin n) (Fin n) K) a b = 0) :
    ∀ a b : Fin n, a.1 < k → k ≤ b.1 → ((P⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) a b = 0 := by
  let E := lowerPrefixSubspace K k n
  let T : E →ₗ[K] E :=
    { toFun := fun v ↦ ⟨Matrix.vecMul v.1 (P : Matrix (Fin n) (Fin n) K), fun b hkb ↦ by
        change ∑ c : Fin n, v.1 c * (P : Matrix (Fin n) (Fin n) K) c b = 0
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        by_cases hck : c.1 < k
        · rw [hP c b hck hkb, mul_zero]
        · rw [v.2 c (not_lt.mp hck), zero_mul]⟩
      map_add' := fun u v ↦ Subtype.ext (funext fun b ↦ by
        simp [Matrix.vecMul, dotProduct, add_mul, Finset.sum_add_distrib])
      map_smul' := fun r v ↦ Subtype.ext (funext fun b ↦ by
        simp [Matrix.vecMul, dotProduct, mul_assoc, Finset.mul_sum]) }
  have hT_inj : Function.Injective T := fun u v huv ↦ by
    have hvec : Matrix.vecMul u.1 (P : Matrix (Fin n) (Fin n) K) =
        Matrix.vecMul v.1 (P : Matrix (Fin n) (Fin n) K) := congrArg Subtype.val huv
    have hmul := congrArg
      (fun w ↦ Matrix.vecMul w ((P⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) :
        Matrix (Fin n) (Fin n) K)) hvec
    simp only [Matrix.vecMul_vecMul, sl_mul_inv_coe, Matrix.vecMul_one] at hmul
    exact Subtype.ext hmul
  have hT_surj : Function.Surjective T := LinearMap.injective_iff_surjective.mp hT_inj
  intro a b hak hkb
  let ea : E := ⟨Pi.single a (1 : K), fun c hkc ↦
    Pi.single_eq_of_ne (fun h ↦ by omega) _⟩
  obtain ⟨v, hv⟩ := hT_surj ea
  have hveq : v.1 = ((P⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) a := by
    have h1 := congrArg
      (fun w ↦ Matrix.vecMul w ((P⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) :
        Matrix (Fin n) (Fin n) K)) (congrArg Subtype.val hv)
    change Matrix.vecMul (Matrix.vecMul v.1 (P : Matrix (Fin n) (Fin n) K))
        ((P⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      Matrix.vecMul (Pi.single a 1)
        ((P⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) at h1
    rw [Matrix.vecMul_vecMul, sl_mul_inv_coe, Matrix.vecMul_one, Matrix.single_vecMul,
      one_smul] at h1
    exact h1
  rw [show ((P⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) a b =
    (((P⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) a) b from rfl,
    ← hveq]
  exact v.2 b hkb

/-- Maximal parabolic subgroup $\mathcal{P}_k \le \mathrm{SL}_n(K)$ of block lower-triangular
matrices with `(P : Matrix (Fin n) (Fin n) K) a b = 0` for `a.1 < k ≤ b.1`. -/
def parabolicSubgroup (K : Type*) [Field K] (k n : ℕ) :
    Subgroup (Matrix.SpecialLinearGroup (Fin n) K) where
  carrier := { P : Matrix.SpecialLinearGroup (Fin n) K |
    ∀ a b : Fin n, a.1 < k → k ≤ b.1 → (P : Matrix (Fin n) (Fin n) K) a b = 0 }
  one_mem' a b hak hkb := Matrix.one_apply_ne (by intro h; have := congrArg Fin.val h; omega)
  mul_mem' {P Q} hP hQ a b hak hkb := by
    rw [sl_coe_mul, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hck : c.1 < k
    · rw [hQ c b hck hkb, mul_zero]
    · rw [hP a c hak (not_lt.mp hck), zero_mul]
  inv_mem' {P} hP := parabolic_inv_mem hP

/-- Definitional characterization of `parabolicSubgroup`. -/
theorem parabolicSubgroup_def (K : Type*) [Field K] (k n : ℕ) :
    (parabolicSubgroup K k n : Set (Matrix.SpecialLinearGroup (Fin n) K)) =
      { P : Matrix.SpecialLinearGroup (Fin n) K |
        ∀ a b : Fin n, a.1 < k → k ≤ b.1 → (P : Matrix (Fin n) (Fin n) K) a b = 0 } := by
  rfl

/-- Membership characterization for `parabolicSubgroup K k n`. -/
@[simp, grind =] theorem mem_parabolicSubgroup_iff {K : Type*} [Field K] {k n : ℕ}
    {P : Matrix.SpecialLinearGroup (Fin n) K} :
    P ∈ parabolicSubgroup K k n ↔
      ∀ a b : Fin n, a.1 < k → k ≤ b.1 → (P : Matrix (Fin n) (Fin n) K) a b = 0 := by
  rfl

/-- Parabolic Lie subalgebra $\mathfrak{p}_k = \{ X \in \mathfrak{sl}_n(K) : X_{ab} = 0\
(\forall a < k \le b) \}$, transpose to `LieAlgebra.SpecialLinear.maxParabolic n k K`. -/
def parabolicLieSubalgebra (K : Type*) [CommRing K] (k n : ℕ) :
    LieSubalgebra K (LieAlgebra.SpecialLinear.sl (Fin n) K) :=
  LieAlgebra.SpecialLinear.upperBlockParabolic
    (fun i : Fin n ↦ if i.1 < k then (1 : ℕ) else 0) K

/-- Definitional formula for `parabolicLieSubalgebra`. -/
theorem parabolicLieSubalgebra_def (K : Type*) [CommRing K] (k n : ℕ) :
    parabolicLieSubalgebra K k n =
      LieAlgebra.SpecialLinear.upperBlockParabolic
        (fun i : Fin n ↦ if i.1 < k then (1 : ℕ) else 0) K := by
  rfl

/-- Entrywise characterization of `parabolicLieSubalgebra`. -/
@[simp, grind =] theorem mem_parabolicLieSubalgebra_iff {K : Type*} [CommRing K] {k n : ℕ}
    {X : LieAlgebra.SpecialLinear.sl (Fin n) K} :
    X ∈ parabolicLieSubalgebra K k n ↔ ∀ a b : Fin n, a.1 < k → k ≤ b.1 → X.1 a b = 0 := by
  simp only [parabolicLieSubalgebra, LieAlgebra.SpecialLinear.mem_upperBlockParabolic_iff]
  constructor
  · intro h a b ha hb
    exact h a b (by simp [ha, not_lt.mpr hb])
  · intro h a b hlt
    by_cases ha : a.1 < k <;> by_cases hb : b.1 < k
    · exfalso; apply hlt; simp [ha, hb]
    · exact h a b ha (not_lt.mp hb)
    · exfalso; apply hlt; simp [ha, hb]
    · exfalso; apply hlt; simp [ha, hb]

/-- Transpose correspondence between `parabolicLieSubalgebra K k n` and `maxParabolic n k K`. -/
theorem transpose_mem_maxParabolic_iff {K : Type*} [CommRing K] {k n : ℕ}
    (X : LieAlgebra.SpecialLinear.sl (Fin n) K) :
    (⟨X.1ᵀ, by rw [LieAlgebra.SpecialLinear.mem_sl_iff, Matrix.trace_transpose]
               exact LieAlgebra.SpecialLinear.mem_sl_iff.mp X.2⟩ :
        LieAlgebra.SpecialLinear.sl (Fin n) K) ∈ LieAlgebra.SpecialLinear.maxParabolic n k K ↔
      X ∈ parabolicLieSubalgebra K k n := by
  rw [LieAlgebra.SpecialLinear.mem_maxParabolic_iff, mem_parabolicLieSubalgebra_iff]
  exact ⟨fun h a b ha hb ↦ h b a hb ha, fun h i j hi hj ↦ h j i hj hi⟩

/-- Top $k$ rows of an $n \times n$ matrix ($k \le n$). -/
def slTopRows {R : Type*} {k n : ℕ} (hkn : k ≤ n) (X : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin k) (Fin n) R :=
  X.submatrix (fun r : Fin k ↦ ⟨r.1, by omega⟩) id

/-- Definitional formula for `slTopRows`. -/
theorem slTopRows_def {R : Type*} {k n : ℕ} (hkn : k ≤ n) (X : Matrix (Fin n) (Fin n) R) :
    slTopRows hkn X = X.submatrix (fun r : Fin k ↦ ⟨r.1, by omega⟩) id := by
  rfl

/-- Entrywise evaluation of `slTopRows`. -/
@[simp, grind =] theorem slTopRows_apply {R : Type*} {k n : ℕ} (hkn : k ≤ n)
    (X : Matrix (Fin n) (Fin n) R) (r : Fin k) (c : Fin n) :
    slTopRows hkn X r c = X ⟨r.1, by omega⟩ c := by
  rfl

/-- Top-left $k \times k$ block of a matrix $P \in \mathcal{P}_k$ acting on `slTopRows`. -/
def parabolicTopBlock {R : Type*} {k n : ℕ} (hkn : k ≤ n) (P : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin k) (Fin k) R :=
  P.submatrix (fun r : Fin k ↦ ⟨r.1, by omega⟩) (fun c : Fin k ↦ ⟨c.1, by omega⟩)

/-- Definitional formula for `parabolicTopBlock`. -/
theorem parabolicTopBlock_def {R : Type*} {k n : ℕ} (hkn : k ≤ n)
    (P : Matrix (Fin n) (Fin n) R) :
    parabolicTopBlock hkn P =
      P.submatrix (fun r : Fin k ↦ ⟨r.1, by omega⟩) (fun c : Fin k ↦ ⟨c.1, by omega⟩) := by
  rfl

/-- Entrywise evaluation of `parabolicTopBlock`. -/
@[simp, grind =] theorem parabolicTopBlock_apply {R : Type*} {k n : ℕ} (hkn : k ≤ n)
    (P : Matrix (Fin n) (Fin n) R) (r c : Fin k) :
    parabolicTopBlock hkn P r c = P ⟨r.1, by omega⟩ ⟨c.1, by omega⟩ := by
  rfl

private lemma sum_fin_lt_eq {R : Type*} [AddCommMonoid R] {k n : ℕ} (hkn : k ≤ n)
    (f : Fin n → R) (hf : ∀ s : Fin n, ¬ s.1 < k → f s = 0) :
    ∑ s : Fin n, f s = ∑ s : Fin k, f ⟨s.1, by omega⟩ := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Fin n ↦ s.1 < k),
    Finset.sum_eq_zero (fun s hs ↦ hf s (Finset.mem_filter.mp hs).2), add_zero]
  symm
  refine Finset.sum_nbij (fun s : Fin k ↦ (⟨s.1, by omega⟩ : Fin n))
    (fun s _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩)
    (fun a _ b _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun s hs ↦ ⟨⟨s.1, (Finset.mem_filter.mp hs).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

private lemma slTopRows_parabolic_mul {R : Type*} [CommRing R] {k n : ℕ} (hkn : k ≤ n)
    {P : Matrix (Fin n) (Fin n) R} (hP : ∀ a b : Fin n, a.1 < k → k ≤ b.1 → P a b = 0)
    (X : Matrix (Fin n) (Fin n) R) :
    slTopRows hkn (P * X) = parabolicTopBlock hkn P * slTopRows hkn X := by
  ext r c; simp only [slTopRows_apply, Matrix.mul_apply, parabolicTopBlock_apply]
  exact sum_fin_lt_eq hkn _ fun s hs ↦ by rw [hP ⟨r.1, by omega⟩ s r.2 (not_lt.mp hs), zero_mul]

private lemma parabolicTopBlock_det_isUnit {K : Type*} [Field K] {k n : ℕ} (hkn : k ≤ n)
    {P : Matrix.SpecialLinearGroup (Fin n) K} (hP : P ∈ parabolicSubgroup K k n) :
    IsUnit (parabolicTopBlock hkn (P : Matrix (Fin n) (Fin n) K)).det := by
  have hPinv : ∀ a b : Fin n, a.1 < k → k ≤ b.1 →
      ((P⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) a b = 0 :=
    mem_parabolicSubgroup_iff.mp ((parabolicSubgroup K k n).inv_mem hP)
  have hmul :
      parabolicTopBlock hkn (P : Matrix (Fin n) (Fin n) K) *
        parabolicTopBlock hkn ((P⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) :
          Matrix (Fin n) (Fin n) K) = 1 := by
    ext r c; simp only [Matrix.mul_apply, parabolicTopBlock_apply, Matrix.one_apply]
    have h1 := congrFun (congrFun (sl_mul_inv_coe P) ⟨r.1, by omega⟩) ⟨c.1, by omega⟩
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    rw [← sum_fin_lt_eq hkn
      (fun s ↦ (P : Matrix (Fin n) (Fin n) K) ⟨r.1, by omega⟩ s *
        ((P⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) s ⟨c.1, by omega⟩)
      (fun s hs ↦ by rw [hP ⟨r.1, by omega⟩ s r.2 (not_lt.mp hs), zero_mul])]
    rw [h1]
    simp [Fin.ext_iff]
  exact IsUnit.of_mul_eq_one
    (parabolicTopBlock hkn ((P⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K)).det
    (by rw [← Matrix.det_mul, hmul, Matrix.det_one])

/-- For `X ∈ SL_n(K)` and `k ≤ n`, the top $k$ rows `slTopRows hkn (X : Matrix _ _ K)` span a
$k$-dimensional subspace of `Fin n → K`. -/
theorem isGrassmannianSubspace_slTopRows {K : Type*} [Field K] {k n : ℕ} (hkn : k ≤ n)
    (X : Matrix.SpecialLinearGroup (Fin n) K) :
    (Submodule.span K
      (Set.range (slTopRows hkn (X : Matrix (Fin n) (Fin n) K)).row)).IsGrassmannianSubspace k := by
  have hli_all : LinearIndependent K (X : Matrix (Fin n) (Fin n) K).row := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hvec : Matrix.vecMul c (X : Matrix (Fin n) (Fin n) K) = 0 := funext fun j ↦ by
      simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
        congrFun hc j
    have hmul := congrArg
      (fun w ↦ Matrix.vecMul w ((X⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) :
        Matrix (Fin n) (Fin n) K)) hvec
    rw [Matrix.vecMul_vecMul, sl_mul_inv_coe, Matrix.vecMul_one, Matrix.zero_vecMul] at hmul
    exact congrFun hmul
  have hli : LinearIndependent K (slTopRows hkn (X : Matrix (Fin n) (Fin n) K)).row :=
    hli_all.comp (fun r : Fin k ↦ (⟨r.1, by omega⟩ : Fin n)) (fun _ _ h ↦ Fin.ext (Fin.mk.inj h))
  rw [Submodule.isGrassmannianSubspace_iff]
  exact ⟨Module.Finite.span_of_finite K (Set.finite_range _),
    by rw [finrank_span_eq_card hli, Fintype.card_fin]⟩

/-- The $k$-plane in `Grassmannian K k (Fin n → K)` spanned by the top $k$ rows of
`X : SL_n(K)`. -/
def slToGrassmannian {K : Type*} [Field K] {k n : ℕ} (hkn : k ≤ n)
    (X : Matrix.SpecialLinearGroup (Fin n) K) : Grassmannian K k (Fin n → K) :=
  ⟨Submodule.span K (Set.range (slTopRows hkn (X : Matrix (Fin n) (Fin n) K)).row),
    isGrassmannianSubspace_slTopRows hkn X⟩

/-- Underlying submodule of `slToGrassmannian hkn X`. -/
@[simp, grind =] theorem slToGrassmannian_submodule {K : Type*} [Field K] {k n : ℕ} (hkn : k ≤ n)
    (X : Matrix.SpecialLinearGroup (Fin n) K) :
    (slToGrassmannian hkn X).submodule =
      Submodule.span K (Set.range (slTopRows hkn (X : Matrix (Fin n) (Fin n) K)).row) := by
  rfl

/-- Left $\mathcal{P}_k$-invariance of `slToGrassmannian`. -/
@[simp] theorem slToGrassmannian_parabolic_mul {K : Type*} [Field K] {k n : ℕ} (hkn : k ≤ n)
    {P : Matrix.SpecialLinearGroup (Fin n) K} (hP : P ∈ parabolicSubgroup K k n)
    (X : Matrix.SpecialLinearGroup (Fin n) K) :
    slToGrassmannian hkn (P * X) = slToGrassmannian hkn X := by
  apply Grassmannian.ext
  rw [slToGrassmannian_submodule, slToGrassmannian_submodule, sl_coe_mul,
    slTopRows_parabolic_mul hkn (mem_parabolicSubgroup_iff.mp hP)]
  exact Matrix.rowSpan_mul_eq _ (parabolicTopBlock_det_isUnit hkn hP) _

/-- Two matrices `X, Y ∈ SL_n(K)` map to the same $k$-plane iff they lie in the same left
$\mathcal{P}_k$-orbit. -/
theorem slToGrassmannian_eq_iff {K : Type*} [Field K] {k n : ℕ} (hkn : k ≤ n)
    (X Y : Matrix.SpecialLinearGroup (Fin n) K) :
    slToGrassmannian hkn Y = slToGrassmannian hkn X ↔
      ∃ P : parabolicSubgroup K k n, (P : Matrix.SpecialLinearGroup (Fin n) K) * X = Y := by
  constructor
  · intro h
    have hsub : Submodule.span K (Set.range (slTopRows hkn (Y : Matrix (Fin n) (Fin n) K)).row) =
        Submodule.span K (Set.range (slTopRows hkn (X : Matrix (Fin n) (Fin n) K)).row) :=
      congrArg Grassmannian.submodule h
    let P := Y * X⁻¹
    have hP : P ∈ parabolicSubgroup K k n := by
      rw [mem_parabolicSubgroup_iff]; intro a b hak hkb
      have hYr : (Y : Matrix (Fin n) (Fin n) K).row ⟨a.1, by omega⟩ ∈
          Submodule.span K (Set.range (slTopRows hkn (X : Matrix (Fin n) (Fin n) K)).row) :=
        hsub ▸ Submodule.subset_span ⟨⟨a.1, hak⟩, rfl⟩
      rw [Submodule.mem_span_range_iff_exists_fun] at hYr
      rcases hYr with ⟨c, hc⟩
      have hc' : ∑ s : Fin n, (if h : s.1 < k then c ⟨s.1, h⟩ else 0) •
            (X : Matrix (Fin n) (Fin n) K).row s =
          (Y : Matrix (Fin n) (Fin n) K).row ⟨a.1, by omega⟩ := by
        rw [← hc, sum_fin_lt_eq hkn
          (fun s ↦ (if h : s.1 < k then c ⟨s.1, h⟩ else 0) • (X : Matrix (Fin n) (Fin n) K).row s)
          (fun s hs ↦ by simp [hs])]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp [s.2]; rfl
      have hPX : ∑ s : Fin n, (P : Matrix (Fin n) (Fin n) K) a s •
            (X : Matrix (Fin n) (Fin n) K).row s =
          (Y : Matrix (Fin n) (Fin n) K).row ⟨a.1, by omega⟩ := by
        ext j
        have hPX_eq : (P : Matrix (Fin n) (Fin n) K) * (X : Matrix (Fin n) (Fin n) K) =
            (Y : Matrix (Fin n) (Fin n) K) := by
          rw [← sl_coe_mul]
          exact congrArg (fun M : Matrix.SpecialLinearGroup (Fin n) K ↦
            (M : Matrix (Fin n) (Fin n) K)) (show P * X = Y by
              dsimp [P]; rw [mul_assoc, inv_mul_cancel, mul_one])
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply] using
          congrFun (congrFun hPX_eq a) j
      have hli_all : LinearIndependent K (X : Matrix (Fin n) (Fin n) K).row := by
        rw [Fintype.linearIndependent_iff]; intro d hd
        have hv : Matrix.vecMul d (X : Matrix (Fin n) (Fin n) K) = 0 := funext fun j ↦ by
          simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
            congrFun hd j
        have hm := congrArg
          (fun w ↦ Matrix.vecMul w ((X⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) :
            Matrix (Fin n) (Fin n) K)) hv
        rw [Matrix.vecMul_vecMul, sl_mul_inv_coe, Matrix.vecMul_one, Matrix.zero_vecMul] at hm
        exact congrFun hm
      have hdiff : ∑ s : Fin n,
          ((P : Matrix (Fin n) (Fin n) K) a s - (if h : s.1 < k then c ⟨s.1, h⟩ else 0)) •
            (X : Matrix (Fin n) (Fin n) K).row s = 0 := by
        simp_rw [sub_smul, Finset.sum_sub_distrib, hPX, hc', sub_self]
      have hcb := (Fintype.linearIndependent_iff.mp hli_all) _ hdiff b
      rw [dite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hkb)), sub_zero] at hcb
      exact hcb
    exact ⟨⟨P, hP⟩, by dsimp [P]; rw [mul_assoc, inv_mul_cancel, mul_one]⟩
  · rintro ⟨⟨P, hP⟩, rfl⟩; exact slToGrassmannian_parabolic_mul hkn hP X

private theorem slToGrassmannian_surjective {K : Type*} [Field K] {k n : ℕ} (hkn : k ≤ n) :
    Function.Surjective (slToGrassmannian (K := K) hkn) := by
  intro W
  obtain ⟨W', hcomp⟩ := Submodule.exists_isCompl W.submodule
  have hfin_W' : Module.finrank K W' = n - k := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hcomp
    rw [W.finrank_submodule, Module.finrank_fin_fun] at hsum; omega
  let bW := Module.finBasis K W.submodule
  let bW' := Module.finBasis K W'
  let eW : Fin k ≃ Fin (Module.finrank K W.submodule) := finCongr W.finrank_submodule.symm
  let eW' : Fin (n - k) ≃ Fin (Module.finrank K W') := finCongr hfin_W'.symm
  let M : Matrix (Fin n) (Fin n) K := Matrix.of fun r : Fin n ↦
    if hr : r.1 < k then (bW (eW ⟨r.1, hr⟩) : Fin n → K)
    else (bW' (eW' ⟨r.1 - k, by omega⟩) : Fin n → K)
  have hli_M : LinearIndependent K M.row := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    let w : Fin n → K := ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.1 < k), c r • M.row r
    let w' : Fin n → K := ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ ¬ r.1 < k), c r • M.row r
    have hw_mem : w ∈ W.submodule := Submodule.sum_mem _ fun r hr ↦ Submodule.smul_mem _ _ (by
      have hlt : r.1 < k := (Finset.mem_filter.mp hr).2
      change M.row r ∈ W.submodule; simp [M, hlt])
    have hw'_mem : w' ∈ W' := Submodule.sum_mem _ fun r hr ↦ Submodule.smul_mem _ _ (by
      have hge : ¬ r.1 < k := (Finset.mem_filter.mp hr).2
      change M.row r ∈ W'; simp [M, hge])
    have hsum0 : w + w' = 0 := by
      dsimp [w, w']; rw [Finset.sum_filter_add_sum_filter_not]; exact hc
    have hw0 : w = 0 := by
      have hm : w ∈ W.submodule ⊓ W' := ⟨hw_mem, by
        have : w = -w' := eq_neg_of_add_eq_zero_left hsum0
        rw [this]; exact W'.neg_mem hw'_mem⟩
      rwa [hcomp.inf_eq_bot, Submodule.mem_bot] at hm
    have hw'0 : w' = 0 := by
      have : w' = -w := eq_neg_of_add_eq_zero_right hsum0; rw [this, hw0, neg_zero]
    have hliW : LinearIndependent K (fun r : Fin k ↦ (bW (eW r) : Fin n → K)) :=
      (bW.linearIndependent.comp eW eW.injective).map' W.submodule.subtype
        (Submodule.ker_subtype W.submodule)
    have hliW' : LinearIndependent K (fun r : Fin (n - k) ↦ (bW' (eW' r) : Fin n → K)) :=
      (bW'.linearIndependent.comp eW' eW'.injective).map' W'.subtype (Submodule.ker_subtype W')
    have hc_lt : ∀ r : Fin n, r.1 < k → c r = 0 := fun r hr ↦ by
      have hrew : (∑ s : Fin k, c ⟨s.1, by omega⟩ • (bW (eW s) : Fin n → K)) = 0 := by
        rw [← hw0]; dsimp [w]
        refine Finset.sum_nbij (fun s : Fin k ↦ (⟨s.1, by omega⟩ : Fin n))
          (fun s _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩)
          (fun a _ b _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun s hs ↦ ⟨⟨s.1, (Finset.mem_filter.mp hs).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          fun s _ ↦ by simp [M]
      exact (Fintype.linearIndependent_iff.mp hliW) _ hrew ⟨r.1, hr⟩
    have hc_ge : ∀ r : Fin n, ¬ r.1 < k → c r = 0 := fun r hr ↦ by
      have hrew : (∑ s : Fin (n - k),
          c ⟨k + s.1, by omega⟩ • (bW' (eW' s) : Fin n → K)) = 0 := by
        rw [← hw'0]; dsimp [w']
        refine Finset.sum_nbij (fun s : Fin (n - k) ↦ (⟨k + s.1, by omega⟩ : Fin n))
          (fun s _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
          (fun a _ b _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun s hs ↦ ⟨⟨s.1 - k, by omega⟩, Finset.mem_univ _, Fin.ext (by
            have hge : ¬ s.1 < k := (Finset.mem_filter.mp hs).2
            dsimp; omega)⟩)
          fun s _ ↦ by simp [M]
      have hz := (Fintype.linearIndependent_iff.mp hliW') _ hrew ⟨r.1 - k, by omega⟩
      have hreq : (⟨k + (r.1 - k), by omega⟩ : Fin n) = r :=
        Fin.ext (by have := not_lt.mp hr; dsimp; omega)
      rwa [hreq] at hz
    intro r; by_cases hr : r.1 < k
    · exact hc_lt r hr
    · exact hc_ge r hr
  have hdet_ne : M.det ≠ 0 := by
    intro hdet
    obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
    apply hc_ne
    exact funext (Fintype.linearIndependent_iff.mp hli_M c (funext fun j ↦ by
      simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
        congrFun hc_mul j))
  by_cases hn0 : n = 0
  · subst hn0
    let X : Matrix.SpecialLinearGroup (Fin 0) K := ⟨M, Matrix.det_isEmpty⟩
    refine ⟨X, Grassmannian.ext ?_⟩
    have hk0 : k = 0 := by omega
    subst hk0
    rw [slToGrassmannian_submodule, W.submodule_eq_bot_iff.mpr rfl]
    simp [Set.range_eq_empty]
  · let hn : 0 < n := Nat.pos_of_ne_zero hn0
    let r₀ : Fin n := ⟨0, hn⟩
    let M' : Matrix (Fin n) (Fin n) K := M.updateRow r₀ (M.det⁻¹ • M.row r₀)
    have hdet' : M'.det = 1 := by
      dsimp [M']
      rw [Matrix.det_updateRow_smul, show M.row r₀ = M r₀ from rfl, Matrix.updateRow_eq_self,
        inv_mul_cancel₀ hdet_ne]
    let X : Matrix.SpecialLinearGroup (Fin n) K := ⟨M', hdet'⟩
    refine ⟨X, Grassmannian.ext ?_⟩
    rw [slToGrassmannian_submodule]
    have htop_eq : (fun r : Fin k ↦ (slTopRows hkn (X : Matrix (Fin n) (Fin n) K)).row r) =
        fun r : Fin k ↦ (if r.1 = 0 then M.det⁻¹ else 1) • (bW (eW r) : Fin n → K) := by
      ext r j
      have hX_coe : (X : Matrix (Fin n) (Fin n) K) = M' := rfl
      rw [Matrix.row_apply, slTopRows_apply, hX_coe]
      dsimp only [M', Pi.smul_apply, smul_eq_mul]
      by_cases hr0 : r.1 = 0
      · have hreq : (⟨r.1, by omega⟩ : Fin n) = r₀ := Fin.ext hr0
        have hr_zero : r = ⟨0, by omega⟩ := Fin.ext hr0
        rw [hreq, Matrix.updateRow_self, Pi.smul_apply, smul_eq_mul, hr_zero]
        simp only [↓reduceIte, Matrix.row_apply, M, r₀, Matrix.of_apply,
          show (0 : ℕ) < k by omega, ↓reduceDIte]
      · have hrne : (⟨r.1, by omega⟩ : Fin n) ≠ r₀ := fun h ↦ hr0 (congrArg Fin.val h)
        rw [Matrix.updateRow_ne hrne]
        simp only [hr0, ↓reduceIte, one_mul, M, Matrix.of_apply, r.2, ↓reduceDIte]
    have hrange_top : Set.range (slTopRows hkn (X : Matrix (Fin n) (Fin n) K)).row =
        Set.range (fun r : Fin k ↦ (if r.1 = 0 then M.det⁻¹ else 1) • (bW (eW r) : Fin n → K)) :=
      congrArg Set.range htop_eq
    rw [hrange_top]
    have hspan_sc : Submodule.span K (Set.range fun r : Fin k ↦
        (if r.1 = 0 then M.det⁻¹ else 1) • (bW (eW r) : Fin n → K)) =
        Submodule.span K (Set.range fun r : Fin k ↦ (bW (eW r) : Fin n → K)) := by
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · intro v hv; obtain ⟨r, rfl⟩ := hv
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
      · intro v hv; obtain ⟨r, rfl⟩ := hv
        have hmem_base : (if r.1 = 0 then M.det⁻¹ else (1 : K)) • (bW (eW r) : Fin n → K) ∈
            Submodule.span K (Set.range fun r : Fin k ↦
              (if r.1 = 0 then M.det⁻¹ else (1 : K)) • (bW (eW r) : Fin n → K)) :=
          Submodule.subset_span ⟨r, rfl⟩
        have hmem := Submodule.smul_mem (Submodule.span K _)
          ((if r.1 = 0 then M.det⁻¹ else (1 : K))⁻¹) hmem_base
        by_cases hr0 : r.1 = 0
        · simp only [hr0, ↓reduceIte, inv_inv, smul_smul, mul_inv_cancel₀ hdet_ne, one_smul] at hmem
          exact hmem
        · simp only [hr0, ↓reduceIte, inv_one, one_smul] at hmem
          exact hmem
    rw [hspan_sc]
    have hrange : (Set.range fun r : Fin k ↦ (bW (eW r) : Fin n → K)) =
        (Set.range fun i : Fin (Module.finrank K W.submodule) ↦ (bW i : Fin n → K)) := by
      ext x; simp only [Set.mem_range]; constructor
      · rintro ⟨r, rfl⟩; exact ⟨eW r, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨eW.symm i, by simp⟩
    rw [hrange]
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · intro v hv; obtain ⟨i, rfl⟩ := hv; exact (bW i).2
    · intro x hx
      have hx_repr : ∑ i, bW.repr ⟨x, hx⟩ i • (bW i : Fin n → K) = x :=
        calc ∑ i, bW.repr ⟨x, hx⟩ i • (bW i : Fin n → K)
            = ((∑ i, bW.repr ⟨x, hx⟩ i • bW i : W.submodule) : Fin n → K) := by
              rw [Submodule.coe_sum]; rfl
          _ = x := congrArg Subtype.val (bW.sum_repr ⟨x, hx⟩)
      rw [← hx_repr]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Canonical bijection $\mathcal{P}_k \backslash \mathrm{SL}_n(K) \simeq \mathrm{Grassmannian}\,
K\, k\, (\mathrm{Fin}\, n \to K)$ sending a coset `[X]` to the $k$-plane spanned by the top $k$
rows of $X$. -/
noncomputable def parabolicQuotientEquivGrassmannian {K : Type*} [Field K] {k n : ℕ}
    (hkn : k ≤ n) :
    Quotient (MulAction.orbitRel (parabolicSubgroup K k n)
      (Matrix.SpecialLinearGroup (Fin n) K)) ≃ Grassmannian K k (Fin n → K) :=
  Equiv.ofBijective
    (Quotient.lift (slToGrassmannian hkn) fun X Y h ↦ by
      obtain ⟨P, rfl⟩ := h
      change slToGrassmannian hkn ((P : Matrix.SpecialLinearGroup (Fin n) K) * Y) =
        slToGrassmannian hkn Y
      exact slToGrassmannian_parabolic_mul hkn P.2 Y)
    ⟨fun a b hab ↦ Quotient.inductionOn₂ a b (fun X Y h ↦ by
        change slToGrassmannian hkn X = slToGrassmannian hkn Y at h
        obtain ⟨P, hP⟩ := (slToGrassmannian_eq_iff hkn Y X).mp h
        exact Quotient.sound ⟨P, hP⟩) hab,
      fun W ↦ let ⟨X, hX⟩ := slToGrassmannian_surjective hkn W; ⟨Quotient.mk _ X, hX⟩⟩

/-- Equivariance of `parabolicQuotientEquivGrassmannian` under right multiplication by
`g : SL_n(K)` (corresponding to right multiplication of frame rows by `g` in $K^n$). -/
theorem parabolicQuotientEquivGrassmannian_right_mul {K : Type*} [Field K] {k n : ℕ}
    (hkn : k ≤ n) (X g : Matrix.SpecialLinearGroup (Fin n) K) :
    parabolicQuotientEquivGrassmannian hkn (Quotient.mk _ (X * g)) =
      (slToGrassmannian hkn X).map
        (Matrix.mulVecLin (g : Matrix (Fin n) (Fin n) K)ᵀ)
        (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr (by
          rw [Matrix.det_transpose, Matrix.SpecialLinearGroup.det_coe]; exact isUnit_one))) := by
  apply Grassmannian.ext
  change (slToGrassmannian hkn (X * g)).submodule =
    (slToGrassmannian hkn X).submodule.map
      (Matrix.mulVecLin (g : Matrix (Fin n) (Fin n) K)ᵀ)
  rw [slToGrassmannian_submodule, slToGrassmannian_submodule, Submodule.map_span]
  congr 1; ext v; simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
  refine exists_congr fun r ↦ ?_
  have hmulVec :
      Matrix.mulVecLin (g : Matrix (Fin n) (Fin n) K)ᵀ
          ((slTopRows hkn (X : Matrix (Fin n) (Fin n) K)).row r) =
        (slTopRows hkn ((X * g : Matrix.SpecialLinearGroup (Fin n) K) :
          Matrix (Fin n) (Fin n) K)).row r := by
    ext j
    have hcoe : ((X * g : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) =
        (X : Matrix (Fin n) (Fin n) K) * (g : Matrix (Fin n) (Fin n) K) := rfl
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.row_apply, slTopRows_apply, hcoe, Matrix.mul_apply, mul_comm]
  constructor <;> intro h <;> [exact hmulVec.symm ▸ h; exact hmulVec ▸ h]

end ParabolicGroupAndQuotient

/-! ### 2. Parabolic Defining Ideal and Poisson Subgroup Descent in `SLCoord K n` -/

section ParabolicCoordAndPoissonIdeal

variable {n : ℕ}

/-- Defining ideal of $\mathcal{P}_k$ inside `SLCoord K n`, generated by
$\{x_{ab} \mid a < k \le b\}$. -/
noncomputable def parabolicDefiningIdeal (K : Type u) [CommRing K] (k n : ℕ) :
    Ideal (SLCoord K n) :=
  Ideal.span { z | ∃ a b : Fin n, a.1 < k ∧ k ≤ b.1 ∧ slGenericMatrix K n a b = z }

/-- Definitional formula for `parabolicDefiningIdeal`. -/
theorem parabolicDefiningIdeal_def (K : Type u) [CommRing K] (k n : ℕ) :
    parabolicDefiningIdeal K k n =
      Ideal.span { z | ∃ a b : Fin n, a.1 < k ∧ k ≤ b.1 ∧ slGenericMatrix K n a b = z } := by
  rfl

/-- Coordinate ring $\mathcal{O}(\mathcal{P}_k) = \mathcal{O}(\mathrm{SL}_n) / I_{\mathcal{P}_k}$
of the maximal parabolic subgroup. -/
noncomputable abbrev ParabolicCoord (K : Type u) [CommRing K] (k n : ℕ) : Type u :=
  SLCoord K n ⧸ parabolicDefiningIdeal K k n

/-- Generator `slGenericMatrix K n a b` lies in `parabolicDefiningIdeal K k n` when `a < k ≤ b`. -/
theorem slGenericMatrix_mem_parabolicDefiningIdeal {K : Type u} [CommRing K] {k : ℕ}
    {a b : Fin n} (ha : a.1 < k) (hb : k ≤ b.1) :
    slGenericMatrix K n a b ∈ parabolicDefiningIdeal K k n :=
  Ideal.subset_span ⟨a, b, ha, hb, rfl⟩

/-- `parabolicDefiningIdeal K k n` is a Poisson ideal for `slScaledSklyaninBracket c S` for every
`c : K` and `S : CartanSkewMatrix K n`. -/
theorem isPoissonIdeal_parabolicDefiningIdeal {K : Type u} [Field K] [CharZero K]
    (c : K) (S : CartanSkewMatrix K n) (k : ℕ) :
    (slScaledSklyaninBracket c S).IsPoissonIdeal (parabolicDefiningIdeal K k n) := by
  let B := slScaledSklyaninBracket c S
  have hB := isPoissonBracket_slScaledSklyaninBracket c S
  let I := parabolicDefiningIdeal K k n
  have hsmul : ∀ (r : K) {x : SLCoord K n}, x ∈ I → r • x ∈ I := fun r x hx ↦ by
    rw [Algebra.smul_def]; exact I.mul_mem_left _ hx
  have hgen : ∀ (a b : Fin n), a.1 < k → k ≤ b.1 →
      ∀ f : SLCoord K n, B (slGenericMatrix K n a b) f ∈ I := by
    intro a b ha hb f
    have hf : f ∈ Algebra.adjoin K
        (Set.range fun ij : Fin n × Fin n ↦ slGenericMatrix K n ij.1 ij.2) :=
      adjoin_range_slGenericMatrix K n ▸ Algebra.mem_top
    refine Algebra.adjoin_induction ?_
      (fun r ↦ by rw [hB.apply_algebraMap_right]; exact I.zero_mem)
      (fun g h _ _ hg hh ↦ by rw [map_add]; exact I.add_mem hg hh)
      (fun g h _ _ hg hh ↦ by
        rw [hB.leibniz_right]
        exact I.add_mem (I.mul_mem_right _ hg) (I.mul_mem_left _ hh)) hf
    rintro _ ⟨⟨i', j'⟩, rfl⟩
    change slScaledSklyaninBracket c S (slGenericMatrix K n a b) (slGenericMatrix K n i' j') ∈ I
    rw [slScaledSklyaninBracket_entry]
    refine I.add_mem ?_
      (hsmul _ (I.mul_mem_right _ (slGenericMatrix_mem_parabolicDefiningIdeal ha hb)))
    by_cases hj' : k ≤ j'.1
    · exact hsmul _ (I.mul_mem_right _ (slGenericMatrix_mem_parabolicDefiningIdeal ha hj'))
    · have hj'_lt : j'.1 < k := not_le.mp hj'
      by_cases hi' : i'.1 < k
      · exact hsmul _ (I.mul_mem_left _ (slGenericMatrix_mem_parabolicDefiningIdeal hi' hb))
      · have hi'_ge : k ≤ i'.1 := not_lt.mp hi'
        rw [intSign_of_pos (by omega), intSign_of_neg (by omega), add_neg_cancel, mul_zero,
          zero_smul]
        exact I.zero_mem
  rw [LinearMap.isPoissonIdeal_iff]
  intro f g hg
  have hskew : ∀ x ∈ I, B f x ∈ I := fun x hx ↦ by
    change x ∈ (I : Submodule (SLCoord K n) (SLCoord K n)) at hx
    dsimp only [I] at hx
    rw [parabolicDefiningIdeal_def, Ideal.span] at hx
    refine Submodule.span_induction ?_ (by rw [map_zero]; exact I.zero_mem)
      (fun x y _ _ hx' hy' ↦ by rw [map_add]; exact I.add_mem hx' hy')
      (fun r x hxmem hx' ↦ by
        change x ∈ I at hxmem
        change B f (r * x) ∈ I; rw [hB.leibniz_right]
        exact I.add_mem (I.mul_mem_left (B f r) hxmem) (I.mul_mem_left r hx')) hx
    rintro _ ⟨a, b, ha, hb, rfl⟩
    rw [hB.skew]; exact I.neg_mem (hgen a b ha hb f)
  exact hskew g hg

/-- Descended Poisson bracket on the parabolic coordinate ring `ParabolicCoord K k n`. -/
noncomputable def parabolicSklyaninBracket {K : Type u} [Field K] [CharZero K]
    (c : K) (S : CartanSkewMatrix K n) (k : ℕ) :
    ParabolicCoord K k n →ₗ[K] ParabolicCoord K k n →ₗ[K] ParabolicCoord K k n :=
  (isPoissonBracket_slScaledSklyaninBracket c S).quotient (parabolicDefiningIdeal K k n)
    (isPoissonIdeal_parabolicDefiningIdeal c S k)

/-- Definitional formula for `parabolicSklyaninBracket`. -/
theorem parabolicSklyaninBracket_def {K : Type u} [Field K] [CharZero K]
    (c : K) (S : CartanSkewMatrix K n) (k : ℕ) :
    parabolicSklyaninBracket c S k =
      (isPoissonBracket_slScaledSklyaninBracket c S).quotient (parabolicDefiningIdeal K k n)
        (isPoissonIdeal_parabolicDefiningIdeal c S k) := by
  rfl

/-- `parabolicSklyaninBracket c S k` is an algebraic Poisson bracket on `ParabolicCoord K k n`. -/
theorem isPoissonBracket_parabolicSklyaninBracket {K : Type u} [Field K] [CharZero K]
    (c : K) (S : CartanSkewMatrix K n) (k : ℕ) :
    (parabolicSklyaninBracket c S k).IsPoissonBracket :=
  (isPoissonBracket_slScaledSklyaninBracket c S).isPoissonBracket_quotient _
    (isPoissonIdeal_parabolicDefiningIdeal c S k)

/-- The canonical quotient `SLCoord K n →ₐ[K] ParabolicCoord K k n` is a Poisson algebra
morphism. -/
theorem isPoissonAlgHom_parabolicQuotient {K : Type u} [Field K] [CharZero K]
    (c : K) (S : CartanSkewMatrix K n) (k : ℕ) :
    LinearMap.IsPoissonAlgHom (slScaledSklyaninBracket c S) (parabolicSklyaninBracket c S k)
      (Ideal.Quotient.mkₐ K (parabolicDefiningIdeal K k n)) :=
  (isPoissonBracket_slScaledSklyaninBracket c S).isPoissonAlgHom_mkₐ _
    (isPoissonIdeal_parabolicDefiningIdeal c S k)

end ParabolicCoordAndPoissonIdeal

end Papers.arxiv_0909_0361
