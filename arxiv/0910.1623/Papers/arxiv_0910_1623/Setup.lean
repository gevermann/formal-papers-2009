module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Lu, Namrata Vaswani, "Modified Basis
   Pursuit Denoising(MODIFIED-BPDN) for Noisy Compressive Sensing with Partially Known Support",
   arXiv:0910.1623 (v1), https://arxiv.org/abs/0910.1623. Original paper copyright (c) 2009 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import PaperLib.Statistics.HighDimensional.RestrictedOrthogonality

/-!
# Partially Known Support Setup, Block Gram Inversion, and RIP / ROC Bounds

This module formalizes the noisy compressive sensing signal model with partially known support,
coordinate subvectors, zero-extensions, column submatrices, complement $\ell_1$ norm, orthogonal
projection complements $M = I - A_T (A_T^H A_T)^{-1} A_T^H$, Schur complements
$A_\Delta^H M A_\Delta$, $2 \times 2$ block Gram inversion identities, and RIP / restricted
orthogonality spectral norm bounds over any `[RCLike 𝕜]` (`ℝ` or `ℂ`), using canonical Mathlib
vector and matrix norms (`‖v‖`, `‖WithLp.toLp 2 v‖`, `‖WithLp.toLp 1 v‖`,
`Matrix.Norms.Operator`, `Matrix.l2OpNorm`) and
`PaperLib.Statistics.HighDimensional.RestrictedOrthogonality`.

## Main declarations

- **Support decomposition and measurement model**: `Papers.arxiv_0910_1623.trueSupport`,
  `Papers.arxiv_0910_1623.extendedSupport`, `Papers.arxiv_0910_1623.IsValidSupportSplit`,
  `Papers.arxiv_0910_1623.extendedSupport_eq_trueSupport_union`,
  `Papers.arxiv_0910_1623.card_trueSupport_add_err`,
  `Papers.arxiv_0910_1623.noisyMeasurement`.
- **Subvectors, extensions, column submatrices, and complement $\ell_1$ norm**:
  `Papers.arxiv_0910_1623.vecSub`, `Papers.arxiv_0910_1623.vecExtend`,
  `Papers.arxiv_0910_1623.vecPairExtend`, `Papers.arxiv_0910_1623.colSubmatrix`,
  `Papers.arxiv_0910_1623.colVec`, `Papers.arxiv_0910_1623.vecL1NormCompl`.
- **Full column rank, Gram, projection complement, Schur complement, and block inverse**:
  `Papers.arxiv_0910_1623.HasFullColRank`, `Papers.arxiv_0910_1623.gramSubmatrix`,
  `Papers.arxiv_0910_1623.projComplMatrix`, `Papers.arxiv_0910_1623.schurComplMatrix`,
  `Papers.arxiv_0910_1623.blockInvTop`, `Papers.arxiv_0910_1623.blockInvBot`,
  `Papers.arxiv_0910_1623.gramSubmatrix_inv_mulVec_block`,
  `Papers.arxiv_0910_1623.colSubmatrix_mulVec_blockInv`.
- **RIP / restricted orthogonality spectral norm bounds**:
  `Papers.arxiv_0910_1623.hasFullColRank_of_rip`,
  `Papers.arxiv_0910_1623.l2OpNorm_gramSubmatrix_inv_le`,
  `Papers.arxiv_0910_1623.l2OpNorm_gramSubmatrix_inv_mul_conjTranspose_le`,
  `Papers.arxiv_0910_1623.l2OpNorm_schurComplMatrix_inv_le`,
  `Papers.arxiv_0910_1623.l2OpNorm_blockInvTop_le`,
  `Papers.arxiv_0910_1623.hasFullColRank_union_of_rip_schur`.

## Source correspondence

Corresponds to `ModifiedBPDN.tex`:
- Section I-A (lines 25–43, eq. (1) and notation): `trueSupport`, `extendedSupport`,
  `IsValidSupportSplit`, `noisyMeasurement`, `vecSub`, `vecExtend`, `vecPairExtend`,
  `colSubmatrix`, `colVec`, `vecL1NormCompl`.
- Section II-B and Appendix A–B (lines 57–78, 230–255, 314): `HasFullColRank`, `gramSubmatrix`,
  `projComplMatrix`, `schurComplMatrix`, `blockInvTop`, `blockInvBot`,
  `gramSubmatrix_inv_mulVec_block`, `colSubmatrix_mulVec_blockInv`, and RIP/ROC spectral bounds.

## Formalization notes

See `Papers/arxiv_0910_1623/README.md` (`## Formalization Notes`) for notes on Lemma 1,
Section II-B, and explicit RIP/ROC domain-positivity guards.
-/

public section

open scoped Matrix Matrix.Norms.Operator NNReal ENNReal

namespace Papers.arxiv_0910_1623

/-! ### 1. Partially Known Support Decomposition and Noisy Measurement Model -/

section SupportDecomposition

variable {𝕜 I J : Type*} [RCLike 𝕜]

/-- The true signal support $N \triangleq (T \cup \Delta) \setminus \Delta_e$, where $T$ is the
known support part, $\Delta$ is the unknown support part, and $\Delta_e$ is the error in the known
support. -/
def trueSupport [DecidableEq J] (T Δ Δe : Finset J) : Finset J := (T ∪ Δ) \ Δe

/-- Definitional unfolding of `trueSupport`. -/
lemma trueSupport_def [DecidableEq J] (T Δ Δe : Finset J) :
    trueSupport T Δ Δe = (T ∪ Δ) \ Δe := by unfold trueSupport; rfl

@[simp, grind =] lemma mem_trueSupport_iff [DecidableEq J] {T Δ Δe : Finset J} {j : J} :
    j ∈ trueSupport T Δ Δe ↔ (j ∈ T ∨ j ∈ Δ) ∧ j ∉ Δe := by
  rw [trueSupport_def]; simp

/-- The extended support $N_e \triangleq T \cup \Delta$ combining the known support estimate $T$
and the unknown support increment $\Delta$. -/
def extendedSupport [DecidableEq J] (T Δ : Finset J) : Finset J := T ∪ Δ

/-- Definitional unfolding of `extendedSupport`. -/
lemma extendedSupport_def [DecidableEq J] (T Δ : Finset J) :
    extendedSupport T Δ = T ∪ Δ := by unfold extendedSupport; rfl

@[simp, grind =] lemma mem_extendedSupport_iff [DecidableEq J] {T Δ : Finset J} {j : J} :
    j ∈ extendedSupport T Δ ↔ j ∈ T ∨ j ∈ Δ := by
  rw [extendedSupport_def]; exact Finset.mem_union

/-- Structural validity of a partially known support split $(T, \Delta, \Delta_e)$:
$T$ and $\Delta$ are disjoint and the false-positive support error $\Delta_e$ lies in $T$. -/
def IsValidSupportSplit (T Δ Δe : Finset J) : Prop := Disjoint T Δ ∧ Δe ⊆ T

/-- Definitional unfolding of `IsValidSupportSplit`. -/
lemma isValidSupportSplit_def (T Δ Δe : Finset J) :
    IsValidSupportSplit T Δ Δe = (Disjoint T Δ ∧ Δe ⊆ T) := by unfold IsValidSupportSplit; rfl

@[simp, grind =] lemma isValidSupportSplit_iff {T Δ Δe : Finset J} :
    IsValidSupportSplit T Δ Δe ↔ Disjoint T Δ ∧ Δe ⊆ T := Iff.rfl

/-- Under `IsValidSupportSplit T Δ Δe`, $N_e = T \cup \Delta = N \cup \Delta_e$. -/
theorem extendedSupport_eq_trueSupport_union [DecidableEq J] {T Δ Δe : Finset J}
    (h : IsValidSupportSplit T Δ Δe) :
    extendedSupport T Δ = trueSupport T Δ Δe ∪ Δe := by
  rw [extendedSupport_def, trueSupport_def]
  exact (Finset.sdiff_union_of_subset (h.2.trans Finset.subset_union_left)).symm

/-- The true support $N = (T \cup \Delta) \setminus \Delta_e$ is contained in $N_e = T \cup \Delta$.
-/
lemma trueSupport_subset_extendedSupport [DecidableEq J] (T Δ Δe : Finset J) :
    trueSupport T Δ Δe ⊆ extendedSupport T Δ := by
  rw [trueSupport_def, extendedSupport_def]; exact Finset.sdiff_subset

/-- The true support $N$ and the support error $\Delta_e$ are disjoint. -/
lemma disjoint_trueSupport_err [DecidableEq J] (T Δ Δe : Finset J) :
    Disjoint (trueSupport T Δ Δe) Δe := by
  rw [trueSupport_def]; exact Finset.sdiff_disjoint

/-- When $T$ and $\Delta$ are disjoint, $|N_e| = |T| + |\Delta|$. -/
lemma card_extendedSupport [DecidableEq J] {T Δ : Finset J} (h : Disjoint T Δ) :
    (extendedSupport T Δ).card = T.card + Δ.card := by
  rw [extendedSupport_def]; exact Finset.card_union_of_disjoint h

/-- Under `IsValidSupportSplit T Δ Δe`, $|N| + |\Delta_e| = |T| + |\Delta|$. -/
theorem card_trueSupport_add_err [DecidableEq J] {T Δ Δe : Finset J}
    (h : IsValidSupportSplit T Δ Δe) :
    (trueSupport T Δ Δe).card + Δe.card = T.card + Δ.card := by
  rw [← Finset.card_union_of_disjoint (disjoint_trueSupport_err T Δ Δe),
    ← extendedSupport_eq_trueSupport_union h, card_extendedSupport h.1]

/-- Standard BPDN special case: when $T = \emptyset$ and $\Delta_e = \emptyset$, both $N$ and $N_e$
reduce to $\Delta$. -/
theorem trueSupport_empty_known [DecidableEq J] (Δ : Finset J) :
    trueSupport ∅ Δ ∅ = Δ ∧ extendedSupport ∅ Δ = Δ := by
  simp [trueSupport_def, extendedSupport_def]

/-- Linear noisy compressive sensing measurement vector $y = A x + w$ over $\mathbb{K}$. -/
def noisyMeasurement [Fintype J] (A : Matrix I J 𝕜) (x : J → 𝕜) (w : I → 𝕜) : I → 𝕜 :=
  A *ᵥ x + w

/-- Definitional unfolding of `noisyMeasurement`. -/
lemma noisyMeasurement_def [Fintype J] (A : Matrix I J 𝕜) (x : J → 𝕜) (w : I → 𝕜) :
    noisyMeasurement A x w = A *ᵥ x + w := by unfold noisyMeasurement; rfl

@[simp, grind =]
lemma noisyMeasurement_apply [Fintype J] (A : Matrix I J 𝕜) (x : J → 𝕜) (w : I → 𝕜) (i : I) :
    noisyMeasurement A x w i = (A *ᵥ x) i + w i := by rw [noisyMeasurement_def]; rfl

@[simp, grind =]
lemma noisyMeasurement_sub_mulVec [Fintype J] (A : Matrix I J 𝕜) (x : J → 𝕜) (w : I → 𝕜) :
    noisyMeasurement A x w - A *ᵥ x = w := by
  rw [noisyMeasurement_def]; exact add_sub_cancel_left (A *ᵥ x) w

end SupportDecomposition

/-! ### 2. Subvectors, Zero-Extensions, Column Submatrices, and Canonical Norm Helpers -/

section SubvectorsAndSubmatrices

variable {𝕜 I J K : Type*} [RCLike 𝕜]

/-- Coordinate subvector $(b)_S \in \mathbb{K}^S$ restricting $b \in \mathbb{K}^J$ to $S$. -/
def vecSub (S : Finset J) (b : J → 𝕜) : S → 𝕜 := fun j ↦ b j.1

omit [RCLike 𝕜] in
/-- Definitional unfolding of `vecSub`. -/
lemma vecSub_def (S : Finset J) (b : J → 𝕜) : vecSub S b = fun j ↦ b j.1 := by
  unfold vecSub; rfl

omit [RCLike 𝕜] in
@[simp, grind =] lemma vecSub_apply (S : Finset J) (b : J → 𝕜) (j : S) : vecSub S b j = b j.1 := by
  rw [vecSub_def]

@[simp, grind =] lemma vecSub_zero (S : Finset J) : vecSub S (0 : J → 𝕜) = 0 := by
  ext j; simp

lemma vecSub_add (S : Finset J) (u v : J → 𝕜) : vecSub S (u + v) = vecSub S u + vecSub S v := by
  ext j; simp

lemma vecSub_sub (S : Finset J) (u v : J → 𝕜) : vecSub S (u - v) = vecSub S u - vecSub S v := by
  ext j; simp

lemma vecSub_neg (S : Finset J) (v : J → 𝕜) : vecSub S (-v) = -vecSub S v := by
  ext j; simp

lemma vecSub_smul (S : Finset J) (c : 𝕜) (v : J → 𝕜) : vecSub S (c • v) = c • vecSub S v := by
  ext j; simp

/-- Zero-extension $[u_S^H \ \mathbf{0}_{S^c}^H]^H \in \mathbb{K}^J$ of a subvector
$u \in \mathbb{K}^S$. -/
def vecExtend [DecidableEq J] (S : Finset J) (u : S → 𝕜) : J → 𝕜 :=
  fun j ↦ if h : j ∈ S then u ⟨j, h⟩ else 0

/-- Definitional unfolding of `vecExtend`. -/
lemma vecExtend_def [DecidableEq J] (S : Finset J) (u : S → 𝕜) :
    vecExtend S u = fun j ↦ if h : j ∈ S then u ⟨j, h⟩ else 0 := by unfold vecExtend; rfl

lemma vecExtend_apply [DecidableEq J] (S : Finset J) (u : S → 𝕜) (j : J) :
    vecExtend S u j = if h : j ∈ S then u ⟨j, h⟩ else 0 := by rw [vecExtend_def]

@[simp, grind =]
lemma vecExtend_apply_of_mem [DecidableEq J] {S : Finset J} (u : S → 𝕜) {j : J} (hj : j ∈ S) :
    vecExtend S u j = u ⟨j, hj⟩ := by simp [vecExtend_apply, hj]

@[simp, grind =]
lemma vecExtend_apply_of_notMem [DecidableEq J] {S : Finset J} (u : S → 𝕜) {j : J} (hj : j ∉ S) :
    vecExtend S u j = 0 := by simp [vecExtend_apply, hj]

@[simp, grind =] lemma vecExtend_zero [DecidableEq J] (S : Finset J) :
    vecExtend S (0 : S → 𝕜) = 0 := by ext j; by_cases hj : j ∈ S <;> simp [hj]

lemma vecExtend_add [DecidableEq J] (S : Finset J) (u v : S → 𝕜) :
    vecExtend S (u + v) = vecExtend S u + vecExtend S v := by
  ext j; by_cases hj : j ∈ S <;> simp [hj]

lemma vecExtend_sub [DecidableEq J] (S : Finset J) (u v : S → 𝕜) :
    vecExtend S (u - v) = vecExtend S u - vecExtend S v := by
  ext j; by_cases hj : j ∈ S <;> simp [hj]

lemma vecExtend_neg [DecidableEq J] (S : Finset J) (u : S → 𝕜) :
    vecExtend S (-u) = -vecExtend S u := by ext j; by_cases hj : j ∈ S <;> simp [hj]

lemma vecExtend_smul [DecidableEq J] (S : Finset J) (c : 𝕜) (u : S → 𝕜) :
    vecExtend S (c • u) = c • vecExtend S u := by ext j; by_cases hj : j ∈ S <;> simp [hj]

lemma vecExtend_eq_zero_of_notMem [DecidableEq J] (S : Finset J) (u : S → 𝕜) :
    ∀ j ∉ S, vecExtend S u j = 0 := fun _ hj ↦ vecExtend_apply_of_notMem u hj

lemma isRCLikeSparseVec_vecExtend [DecidableEq J] (S : Finset J) (u : S → 𝕜) :
    Matrix.IsRCLikeSparseVec S.card (vecExtend S u) :=
  Matrix.isRCLikeSparseVec_iff.mpr ⟨S, le_rfl, vecExtend_eq_zero_of_notMem S u⟩

@[simp, grind =] lemma vecSub_vecExtend [DecidableEq J] (S : Finset J) (u : S → 𝕜) :
    vecSub S (vecExtend S u) = u := by ext ⟨j, hj⟩; simp [hj]

lemma vecExtend_vecSub_eq_self [DecidableEq J] {S : Finset J} {b : J → 𝕜}
    (hb : ∀ j ∉ S, b j = 0) : vecExtend S (vecSub S b) = b := by
  ext j; by_cases hj : j ∈ S
  · simp [hj]
  · simp [hj, hb j hj]

/-- Block concatenation $[u_T^H \ u_\Delta^H]^H \in \mathbb{K}^{T \cup \Delta}$ of subvectors on
$T$ and $\Delta$. -/
def vecPairExtend [DecidableEq J] (T Δ : Finset J) (uT : T → 𝕜) (uΔ : Δ → 𝕜) :
    (T ∪ Δ : Finset J) → 𝕜 :=
  vecSub (T ∪ Δ) (vecExtend T uT + vecExtend Δ uΔ)

/-- Definitional unfolding of `vecPairExtend`. -/
lemma vecPairExtend_def [DecidableEq J] (T Δ : Finset J) (uT : T → 𝕜) (uΔ : Δ → 𝕜) :
    vecPairExtend T Δ uT uΔ = vecSub (T ∪ Δ) (vecExtend T uT + vecExtend Δ uΔ) := by
  unfold vecPairExtend; rfl

lemma vecPairExtend_apply_of_mem_left [DecidableEq J] {T Δ : Finset J} (hdisj : Disjoint T Δ)
    (uT : T → 𝕜) (uΔ : Δ → 𝕜) {j : J} (hjT : j ∈ T) :
    vecPairExtend T Δ uT uΔ ⟨j, Finset.mem_union_left Δ hjT⟩ = uT ⟨j, hjT⟩ := by
  have hjΔ : j ∉ Δ := Finset.disjoint_left.mp hdisj hjT
  simp [vecPairExtend_def, hjT, hjΔ]

lemma vecPairExtend_apply_of_mem_right [DecidableEq J] {T Δ : Finset J} (hdisj : Disjoint T Δ)
    (uT : T → 𝕜) (uΔ : Δ → 𝕜) {j : J} (hjΔ : j ∈ Δ) :
    vecPairExtend T Δ uT uΔ ⟨j, Finset.mem_union_right T hjΔ⟩ = uΔ ⟨j, hjΔ⟩ := by
  have hjT : j ∉ T := Finset.disjoint_right.mp hdisj hjΔ
  simp [vecPairExtend_def, hjT, hjΔ]

lemma vecExtend_vecPairExtend [DecidableEq J] (T Δ : Finset J) (uT : T → 𝕜) (uΔ : Δ → 𝕜) :
    vecExtend (T ∪ Δ) (vecPairExtend T Δ uT uΔ) = vecExtend T uT + vecExtend Δ uΔ := by
  refine vecExtend_vecSub_eq_self fun j hj ↦ ?_
  have hjT : j ∉ T := fun h ↦ hj (Finset.mem_union_left Δ h)
  have hjΔ : j ∉ Δ := fun h ↦ hj (Finset.mem_union_right T h)
  simp [hjT, hjΔ]

lemma vecSub_T_vecPairExtend [DecidableEq J] {T Δ : Finset J} (hdisj : Disjoint T Δ)
    (uT : T → 𝕜) (uΔ : Δ → 𝕜) :
    vecSub T (vecExtend (T ∪ Δ) (vecPairExtend T Δ uT uΔ)) = uT := by
  ext ⟨j, hj⟩
  have hjΔ : j ∉ Δ := Finset.disjoint_left.mp hdisj hj
  simp [vecExtend_vecPairExtend, hj, hjΔ]

lemma vecSub_Delta_vecPairExtend [DecidableEq J] {T Δ : Finset J} (hdisj : Disjoint T Δ)
    (uT : T → 𝕜) (uΔ : Δ → 𝕜) :
    vecSub Δ (vecExtend (T ∪ Δ) (vecPairExtend T Δ uT uΔ)) = uΔ := by
  ext ⟨j, hj⟩
  have hjT : j ∉ T := Finset.disjoint_right.mp hdisj hj
  simp [vecExtend_vecPairExtend, hj, hjT]

/-- Column submatrix $A_S \in \mathbb{K}^{I \times S}$ extracting columns of $A$ indexed by $S$. -/
abbrev colSubmatrix (A : Matrix I J 𝕜) (S : Finset J) : Matrix I S 𝕜 :=
  A.submatrix id (Subtype.val : S → J)

/-- Single column $A_\omega \in \mathbb{K}^I$ of a matrix $A \in \mathbb{K}^{I \times J}$. -/
def colVec (A : Matrix I J 𝕜) (ω : J) : I → 𝕜 := fun i ↦ A i ω

omit [RCLike 𝕜] in
/-- Definitional unfolding of `colVec`. -/
lemma colVec_def (A : Matrix I J 𝕜) (ω : J) : colVec A ω = fun i ↦ A i ω := by
  unfold colVec; rfl

omit [RCLike 𝕜] in
@[simp, grind =] lemma colVec_apply (A : Matrix I J 𝕜) (ω : J) (i : I) :
    colVec A ω i = A i ω := by rw [colVec_def]

/-- Matrix-vector product with a zero-extended subvector:
$A [u_S^H \ \mathbf{0}_{S^c}^H]^H = A_S u_S$. -/
theorem mulVec_vecExtend [Fintype J] [DecidableEq J] (A : Matrix I J 𝕜) (S : Finset J)
    (u : S → 𝕜) : A *ᵥ vecExtend S u = colSubmatrix A S *ᵥ u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
  rw [Finset.univ_eq_attach]
  have hsub : ∑ j : J, A i j * vecExtend S u j = ∑ j ∈ S, A i j * vecExtend S u j :=
    (Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by simp [hj]).symm
  rw [hsub, ← Finset.sum_attach S (fun j ↦ A i j * vecExtend S u j)]
  exact Finset.sum_congr rfl fun ⟨j, hj⟩ _ ↦ by simp [hj]

/-- Matrix-vector product of a vector supported on $S$: $A b = A_S b_S$. -/
lemma mulVec_eq_colSubmatrix_mulVec [Fintype J] (A : Matrix I J 𝕜) {S : Finset J}
    {b : J → 𝕜} (hb : ∀ j ∉ S, b j = 0) : A *ᵥ b = colSubmatrix A S *ᵥ vecSub S b := by
  classical
  rw [← mulVec_vecExtend, vecExtend_vecSub_eq_self hb]

/-- Block column-submatrix action on a union:
$A_{T \cup \Delta} [u_T^H \ u_\Delta^H]^H = A_T u_T + A_\Delta u_\Delta$. -/
theorem colSubmatrix_mulVec_vecPairExtend [DecidableEq J] (A : Matrix I J 𝕜)
    {T Δ : Finset J} (uT : T → 𝕜) (uΔ : Δ → 𝕜) :
    colSubmatrix A (T ∪ Δ) *ᵥ vecPairExtend T Δ uT uΔ =
      colSubmatrix A T *ᵥ uT + colSubmatrix A Δ *ᵥ uΔ := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Pi.add_apply]
  have hL : ∑ j : (T ∪ Δ : Finset J), A i j.1 * vecPairExtend T Δ uT uΔ j =
      ∑ j ∈ T ∪ Δ, A i j * (vecExtend T uT j + vecExtend Δ uΔ j) := by
    rw [Finset.univ_eq_attach]
    simpa [vecPairExtend_def] using
      Finset.sum_attach (T ∪ Δ) (fun j ↦ A i j * (vecExtend T uT j + vecExtend Δ uΔ j))
  have hT : ∑ j ∈ T ∪ Δ, A i j * vecExtend T uT j = ∑ j : T, A i j.1 * uT j := by
    rw [← Finset.sum_subset Finset.subset_union_left (fun j _ hj ↦ by simp [hj]),
      Finset.univ_eq_attach, ← Finset.sum_attach T (fun j ↦ A i j * vecExtend T uT j)]
    exact Finset.sum_congr rfl fun ⟨j, hj⟩ _ ↦ by simp [hj]
  have hΔ : ∑ j ∈ T ∪ Δ, A i j * vecExtend Δ uΔ j = ∑ j : Δ, A i j.1 * uΔ j := by
    rw [← Finset.sum_subset Finset.subset_union_right (fun j _ hj ↦ by simp [hj]),
      Finset.univ_eq_attach, ← Finset.sum_attach Δ (fun j ↦ A i j * vecExtend Δ uΔ j)]
    exact Finset.sum_congr rfl fun ⟨j, hj⟩ _ ↦ by simp [hj]
  rw [hL, ← hT, ← hΔ, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ mul_add _ _ _

/-- Entry of $A^H v$ equals the Hermitian inner product $\langle A_\omega, v \rangle$. -/
lemma conjTranspose_mulVec_apply [Fintype I] (A : Matrix I J 𝕜) (v : I → 𝕜) (ω : J) :
    (Aᴴ *ᵥ v) ω = dotProduct (star (colVec A ω)) v := by
  simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, colVec_apply]

/-- Complement $\ell_1$ norm $\|b_{T^c}\|_1 = \sum_{j \notin T} \|b_j\|$, defined via the
canonical `PiLp 1` norm on `Tᶜ`. -/
noncomputable def vecL1NormCompl [Fintype J] [DecidableEq J] (T : Finset J) (b : J → 𝕜) : ℝ :=
  ‖WithLp.toLp 1 (vecSub Tᶜ b)‖

/-- Definitional unfolding of `vecL1NormCompl`. -/
lemma vecL1NormCompl_def [Fintype J] [DecidableEq J] (T : Finset J) (b : J → 𝕜) :
    vecL1NormCompl T b = ‖WithLp.toLp 1 (vecSub Tᶜ b)‖ := by unfold vecL1NormCompl; rfl

lemma vecL1NormCompl_eq_sum [Fintype J] [DecidableEq J] (T : Finset J) (b : J → 𝕜) :
    vecL1NormCompl T b = ∑ j ∈ Tᶜ, ‖b j‖ := by
  rw [vecL1NormCompl_def, PiLp.norm_eq_of_L1, Finset.univ_eq_attach]
  simpa using (Finset.sum_attach Tᶜ (fun j ↦ ‖b j‖))

lemma vecL1NormCompl_nonneg [Fintype J] [DecidableEq J] (T : Finset J) (b : J → 𝕜) :
    0 ≤ vecL1NormCompl T b := by rw [vecL1NormCompl_def]; exact norm_nonneg _

@[simp, grind =] lemma vecL1NormCompl_zero [Fintype J] [DecidableEq J] (T : Finset J) :
    vecL1NormCompl T (0 : J → 𝕜) = 0 := by simp [vecL1NormCompl_eq_sum]

lemma vecL1NormCompl_empty [Fintype J] [DecidableEq J] (b : J → 𝕜) :
    vecL1NormCompl (∅ : Finset J) b = ‖WithLp.toLp 1 b‖ := by
  rw [vecL1NormCompl_eq_sum, Finset.compl_empty, PiLp.norm_eq_of_L1]

lemma vecL1NormCompl_add_le [Fintype J] [DecidableEq J] (T : Finset J) (u v : J → 𝕜) :
    vecL1NormCompl T (u + v) ≤ vecL1NormCompl T u + vecL1NormCompl T v := by
  rw [vecL1NormCompl_def, vecL1NormCompl_def, vecL1NormCompl_def, vecSub_add]
  exact norm_add_le (WithLp.toLp 1 (vecSub Tᶜ u)) (WithLp.toLp 1 (vecSub Tᶜ v))

lemma vecL1NormCompl_smul [Fintype J] [DecidableEq J] (T : Finset J) (c : 𝕜) (b : J → 𝕜) :
    vecL1NormCompl T (c • b) = ‖c‖ * vecL1NormCompl T b := by
  rw [vecL1NormCompl_def, vecL1NormCompl_def, vecSub_smul]
  exact norm_smul c (WithLp.toLp 1 (vecSub Tᶜ b))

private lemma norm_toLp2_sq_eq_sum [Fintype K] (v : K → 𝕜) :
    ‖WithLp.toLp 2 v‖ ^ 2 = ∑ j : K, ‖v j‖ ^ 2 := by
  simpa using (EuclideanSpace.norm_sq_eq (WithLp.toLp 2 v))

/-- Exact Hermitian inner-product identity `Re(star v ⬝ᵥ v) = ‖WithLp.toLp 2 v‖ ^ 2`. -/
lemma re_dotProduct_star_self [Fintype K] (v : K → 𝕜) :
    RCLike.re (dotProduct (star v) v) = ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [norm_toLp2_sq_eq_sum, dotProduct, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Pi.star_apply, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- Adjoint identity `star u ⬝ᵥ (A *ᵥ v) = star (Aᴴ *ᵥ u) ⬝ᵥ v`. -/
lemma dotProduct_star_mulVec [Fintype I] [Fintype J] (A : Matrix I J 𝕜) (u : I → 𝕜) (v : J → 𝕜) :
    dotProduct (star u) (A *ᵥ v) = dotProduct (star (Aᴴ *ᵥ u)) v := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
    star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Hermitian expansion of `‖WithLp.toLp 2 (u + v)‖ ^ 2`. -/
lemma norm_toLp2_add_sq [Fintype K] (u v : K → 𝕜) :
    ‖WithLp.toLp 2 (u + v)‖ ^ 2 =
      ‖WithLp.toLp 2 u‖ ^ 2 + 2 * RCLike.re (dotProduct (star u) v) + ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [← re_dotProduct_star_self (u + v), ← re_dotProduct_star_self u, ← re_dotProduct_star_self v]
  have h1 : dotProduct (star (u + v)) (u + v) =
      dotProduct (star u) u + dotProduct (star u) v +
      dotProduct (star v) u + dotProduct (star v) v := by
    simp only [star_add, add_dotProduct, dotProduct_add]; ring
  have hre : RCLike.re (dotProduct (star v) u) = RCLike.re (dotProduct (star u) v) := by
    have hconj : dotProduct (star v) u = star (dotProduct (star u) v) := by
      simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hconj, RCLike.star_def, RCLike.conj_re]
  rw [h1]; simp only [map_add, hre]; ring

/-- Hermitian expansion of `‖WithLp.toLp 2 (u - v)‖ ^ 2`. -/
lemma norm_toLp2_sub_sq [Fintype K] (u v : K → 𝕜) :
    ‖WithLp.toLp 2 (u - v)‖ ^ 2 =
      ‖WithLp.toLp 2 u‖ ^ 2 - 2 * RCLike.re (dotProduct (star u) v) + ‖WithLp.toLp 2 v‖ ^ 2 := by
  have h := norm_toLp2_add_sq u (-v)
  have hneg : ‖WithLp.toLp 2 (-v)‖ = ‖WithLp.toLp 2 v‖ := norm_neg (WithLp.toLp 2 v)
  rw [← sub_eq_add_neg, dotProduct_neg, map_neg, hneg] at h
  linarith

/-- Euclidean operator norm action inequality `‖A v‖₂ ≤ l2OpNorm A * ‖v‖₂`. -/
lemma norm_toLp2_mulVec_le_l2OpNorm [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J 𝕜) (v : J → 𝕜) :
    ‖WithLp.toLp 2 (A *ᵥ v)‖ ≤ Matrix.l2OpNorm A * ‖WithLp.toLp 2 v‖ := by
  have happly : Matrix.toEuclideanRectCLM A (WithLp.toLp 2 v) = WithLp.toLp 2 (A *ᵥ v) := by
    ext i
    change (Matrix.toEuclideanLin A (WithLp.toLp 2 v)).ofLp i = (A *ᵥ v) i
    simp
  rw [← happly, Matrix.l2OpNorm_def]
  exact (Matrix.toEuclideanRectCLM A).le_opNorm (WithLp.toLp 2 v)

/-- Norm comparison `‖u‖₂ ≤ √|K| * ‖u‖_∞`. -/
lemma norm_toLp2_le_sqrt_card_mul_norm [Fintype K] (u : K → 𝕜) :
    ‖WithLp.toLp 2 u‖ ≤ Real.sqrt (Fintype.card K) * ‖u‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  rw [norm_toLp2_sq_eq_sum, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc ∑ j : K, ‖u j‖ ^ 2
    _ ≤ ∑ _j : K, ‖u‖ ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm u j) 2
    _ = (Fintype.card K : ℝ) * ‖u‖ ^ 2 := by simp

/-- Zero-extension preserves the $\ell_\infty$ norm `‖vecExtend S u‖ = ‖u‖`. -/
lemma norm_vecExtend_eq [Fintype J] [DecidableEq J] (S : Finset J) (u : S → 𝕜) :
    ‖vecExtend S u‖ = ‖u‖ := by
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun j ↦ ?_
    by_cases hj : j ∈ S
    · rw [vecExtend_apply_of_mem u hj]; exact norm_le_pi_norm u ⟨j, hj⟩
    · rw [vecExtend_apply_of_notMem u hj, norm_zero]; exact norm_nonneg u
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun ⟨j, hj⟩ ↦ ?_
    simpa [hj] using norm_le_pi_norm (vecExtend S u) j

/-- Zero-extension preserves the Euclidean $\ell_2$ norm:
`‖WithLp.toLp 2 (vecExtend S u)‖ = ‖WithLp.toLp 2 u‖`. -/
lemma norm_toLp2_vecExtend [Fintype J] [DecidableEq J] (S : Finset J) (u : S → 𝕜) :
    ‖WithLp.toLp 2 (vecExtend S u)‖ = ‖WithLp.toLp 2 u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_toLp2_sq_eq_sum, norm_toLp2_sq_eq_sum, Finset.univ_eq_attach]
  have hsub : ∑ j : J, ‖vecExtend S u j‖ ^ 2 = ∑ j ∈ S, ‖vecExtend S u j‖ ^ 2 :=
    (Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by simp [hj]).symm
  rw [hsub, ← Finset.sum_attach S (fun j ↦ ‖vecExtend S u j‖ ^ 2)]
  exact Finset.sum_congr rfl fun ⟨j, hj⟩ _ ↦ by simp [hj]

/-- Block $\ell_\infty$ norm of a disjoint union vector equals `max ‖uT‖ ‖uΔ‖`. -/
lemma norm_vecPairExtend_eq_max [DecidableEq J] {T Δ : Finset J} (hdisj : Disjoint T Δ)
    (uT : T → 𝕜) (uΔ : Δ → 𝕜) :
    ‖vecPairExtend T Δ uT uΔ‖ = max ‖uT‖ ‖uΔ‖ := by
  refine le_antisymm ?_ (max_le ?_ ?_)
  · refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg uT))).mpr fun ⟨j, hj⟩ ↦ ?_
    rcases Finset.mem_union.mp hj with hjT | hjΔ
    · rw [vecPairExtend_apply_of_mem_left hdisj uT uΔ hjT]
      exact (norm_le_pi_norm uT ⟨j, hjT⟩).trans (le_max_left _ _)
    · rw [vecPairExtend_apply_of_mem_right hdisj uT uΔ hjΔ]
      exact (norm_le_pi_norm uΔ ⟨j, hjΔ⟩).trans (le_max_right _ _)
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun ⟨j, hjT⟩ ↦ ?_
    rw [← vecPairExtend_apply_of_mem_left hdisj uT uΔ hjT]
    exact norm_le_pi_norm (vecPairExtend T Δ uT uΔ) ⟨j, Finset.mem_union_left Δ hjT⟩
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun ⟨j, hjΔ⟩ ↦ ?_
    rw [← vecPairExtend_apply_of_mem_right hdisj uT uΔ hjΔ]
    exact norm_le_pi_norm (vecPairExtend T Δ uT uΔ) ⟨j, Finset.mem_union_right T hjΔ⟩

/-- Orthogonal Pythagorean decomposition of the Euclidean norm of `vecPairExtend`. -/
lemma norm_toLp2_vecPairExtend_sq [DecidableEq J] {T Δ : Finset J} (hdisj : Disjoint T Δ)
    (uT : T → 𝕜) (uΔ : Δ → 𝕜) :
    ‖WithLp.toLp 2 (vecPairExtend T Δ uT uΔ)‖ ^ 2 =
      ‖WithLp.toLp 2 uT‖ ^ 2 + ‖WithLp.toLp 2 uΔ‖ ^ 2 := by
  rw [norm_toLp2_sq_eq_sum, norm_toLp2_sq_eq_sum, norm_toLp2_sq_eq_sum]
  have h1 : ∑ j : (T ∪ Δ : Finset J), ‖vecPairExtend T Δ uT uΔ j‖ ^ 2 =
      ∑ j ∈ T ∪ Δ, ‖(vecExtend T uT + vecExtend Δ uΔ) j‖ ^ 2 := by
    rw [Finset.univ_eq_attach]
    simpa [vecPairExtend_def] using
      Finset.sum_attach (T ∪ Δ) (fun j ↦ ‖(vecExtend T uT + vecExtend Δ uΔ) j‖ ^ 2)
  rw [h1, Finset.sum_union hdisj, Finset.univ_eq_attach, Finset.univ_eq_attach,
    ← Finset.sum_attach T (fun j ↦ ‖(vecExtend T uT + vecExtend Δ uΔ) j‖ ^ 2),
    ← Finset.sum_attach Δ (fun j ↦ ‖(vecExtend T uT + vecExtend Δ uΔ) j‖ ^ 2)]
  congr 1
  · refine Finset.sum_congr rfl fun ⟨j, hjT⟩ _ ↦ ?_
    have hjΔ : j ∉ Δ := Finset.disjoint_left.mp hdisj hjT
    simp [hjT, hjΔ]
  · refine Finset.sum_congr rfl fun ⟨j, hjΔ⟩ _ ↦ ?_
    have hjT : j ∉ T := Finset.disjoint_right.mp hdisj hjΔ
    simp [hjT, hjΔ]

end SubvectorsAndSubmatrices

/-! ### 3. Full Column Rank, Gram Matrix, Projection Complement $M$, Schur Complement & Block Inv -/

section GramProjectionSchur

variable {𝕜 I J K : Type*} [RCLike 𝕜]

/-- Full column rank of the column submatrix $A_S$, defined by injectivity of $u \mapsto A_S u$. -/
def HasFullColRank (A : Matrix I J 𝕜) (S : Finset J) : Prop :=
  Function.Injective (colSubmatrix A S).mulVec

/-- Definitional unfolding of `HasFullColRank`. -/
lemma hasFullColRank_def (A : Matrix I J 𝕜) (S : Finset J) :
    HasFullColRank A S = Function.Injective (colSubmatrix A S).mulVec := by
  unfold HasFullColRank; rfl

@[simp, grind =] lemma hasFullColRank_iff {A : Matrix I J 𝕜} {S : Finset J} :
    HasFullColRank A S ↔ Function.Injective (colSubmatrix A S).mulVec := Iff.rfl

/-- Any column submatrix of a full-column-rank submatrix has full column rank. -/
theorem HasFullColRank.mono {A : Matrix I J 𝕜} {S₁ S₂ : Finset J} (hsub : S₁ ⊆ S₂)
    (hfull : HasFullColRank A S₂) : HasFullColRank A S₁ := by
  classical
  intro u v huv
  let ext (w : S₁ → 𝕜) : S₂ → 𝕜 := fun j ↦ if h : j.1 ∈ S₁ then w ⟨j.1, h⟩ else 0
  have hmul (w : S₁ → 𝕜) : colSubmatrix A S₂ *ᵥ ext w = colSubmatrix A S₁ *ᵥ w := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
    rw [Finset.univ_eq_attach, Finset.univ_eq_attach]
    have h2 : ∑ j ∈ S₂.attach, A i j.1 * ext w j =
        ∑ j ∈ S₂, A i j * vecExtend S₁ w j := by
      rw [← Finset.sum_attach S₂ (fun j ↦ A i j * vecExtend S₁ w j)]
      refine Finset.sum_congr rfl fun ⟨j, hj₂⟩ _ ↦ ?_
      by_cases hj₁ : j ∈ S₁ <;> simp [ext, hj₁]
    have h1 : ∑ j ∈ S₁.attach, A i j.1 * w j =
        ∑ j ∈ S₁, A i j * vecExtend S₁ w j := by
      rw [← Finset.sum_attach S₁ (fun j ↦ A i j * vecExtend S₁ w j)]
      exact Finset.sum_congr rfl fun ⟨j, hj₁⟩ _ ↦ by simp [hj₁]
    rw [h2, h1]
    exact (Finset.sum_subset hsub fun j _ hj₁ ↦ by simp [hj₁]).symm
  have heq : ext u = ext v := hfull (by rw [hmul u, hmul v, huv])
  ext ⟨j, hj⟩
  simpa [ext, hj] using congrFun heq ⟨j, hsub hj⟩

/-- Support-restricted Gram matrix $A_S^H A_S \in \mathbb{K}^{S \times S}$. -/
def gramSubmatrix [Fintype I] (A : Matrix I J 𝕜) (S : Finset J) : Matrix S S 𝕜 :=
  (colSubmatrix A S)ᴴ * colSubmatrix A S

/-- Definitional unfolding of `gramSubmatrix`. -/
lemma gramSubmatrix_def [Fintype I] (A : Matrix I J 𝕜) (S : Finset J) :
    gramSubmatrix A S = (colSubmatrix A S)ᴴ * colSubmatrix A S := by unfold gramSubmatrix; rfl

@[simp, grind =] lemma gramSubmatrix_conjTranspose [Fintype I] (A : Matrix I J 𝕜) (S : Finset J) :
    (gramSubmatrix A S)ᴴ = gramSubmatrix A S := by
  rw [gramSubmatrix_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- Quadratic form of the Gram matrix: $\mathrm{Re}(u^H (A_S^H A_S) u) = \|A_S u\|_2^2$. -/
lemma re_dotProduct_gramSubmatrix_mulVec [Fintype I] (A : Matrix I J 𝕜) (S : Finset J)
    (u : S → 𝕜) :
    RCLike.re (dotProduct (star u) (gramSubmatrix A S *ᵥ u)) =
      ‖WithLp.toLp 2 (colSubmatrix A S *ᵥ u)‖ ^ 2 := by
  rw [gramSubmatrix_def, ← Matrix.mulVec_mulVec, dotProduct_star_mulVec,
    Matrix.conjTranspose_conjTranspose, re_dotProduct_star_self]

private lemma isUnit_of_mulVec_injective [Fintype K] [DecidableEq K] {G : Matrix K K 𝕜}
    (hinj : Function.Injective G.mulVec) : IsUnit G := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨u, hu_ne, hu0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hu_ne (hinj (by rw [hu0, Matrix.mulVec_zero]))

/-- When $A_S$ has full column rank, its Gram matrix $A_S^H A_S$ is invertible. -/
theorem isUnit_gramSubmatrix_of_hasFullColRank [Fintype I] [DecidableEq J] {A : Matrix I J 𝕜}
    {S : Finset J} (h : HasFullColRank A S) : IsUnit (gramSubmatrix A S) := by
  refine isUnit_of_mulVec_injective fun u v huv ↦ h ?_
  have hsub : gramSubmatrix A S *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
  have hsq : ‖WithLp.toLp 2 (colSubmatrix A S *ᵥ (u - v))‖ ^ 2 = 0 := by
    rw [← re_dotProduct_gramSubmatrix_mulVec, hsub, dotProduct_zero, map_zero]
  have h0 : WithLp.toLp 2 (colSubmatrix A S *ᵥ (u - v)) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  exact sub_eq_zero.mp (Matrix.mulVec_sub _ u v ▸ congrArg WithLp.ofLp h0)

lemma gramSubmatrix_mul_inv [Fintype I] [DecidableEq J] {A : Matrix I J 𝕜} {S : Finset J}
    (h : HasFullColRank A S) : gramSubmatrix A S * (gramSubmatrix A S)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gramSubmatrix_of_hasFullColRank h))

lemma inv_mul_gramSubmatrix [Fintype I] [DecidableEq J] {A : Matrix I J 𝕜} {S : Finset J}
    (h : HasFullColRank A S) : (gramSubmatrix A S)⁻¹ * gramSubmatrix A S = 1 :=
  Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gramSubmatrix_of_hasFullColRank h))

@[simp, grind =]
lemma conjTranspose_gramSubmatrix_inv [Fintype I] [DecidableEq J] (A : Matrix I J 𝕜)
    (S : Finset J) : ((gramSubmatrix A S)⁻¹)ᴴ = (gramSubmatrix A S)⁻¹ := by
  rw [Matrix.conjTranspose_nonsing_inv, gramSubmatrix_conjTranspose]

/-- Orthogonal projection complement matrix
$M \triangleq I - A_T (A_T^H A_T)^{-1} A_T^H \in \mathbb{K}^{I \times I}$. -/
noncomputable def projComplMatrix [Fintype I] [DecidableEq I] [DecidableEq J]
    (A : Matrix I J 𝕜) (T : Finset J) : Matrix I I 𝕜 :=
  1 - colSubmatrix A T * (gramSubmatrix A T)⁻¹ * (colSubmatrix A T)ᴴ

/-- Definitional unfolding of `projComplMatrix`. -/
lemma projComplMatrix_def [Fintype I] [DecidableEq I] [DecidableEq J]
    (A : Matrix I J 𝕜) (T : Finset J) :
    projComplMatrix A T =
      1 - colSubmatrix A T * (gramSubmatrix A T)⁻¹ * (colSubmatrix A T)ᴴ := by
  unfold projComplMatrix; rfl

@[simp, grind =]
lemma projComplMatrix_empty [Fintype I] [DecidableEq I] [DecidableEq J] (A : Matrix I J 𝕜) :
    projComplMatrix A ∅ = 1 := by
  ext i k; simp [projComplMatrix_def, Matrix.mul_apply]

@[simp, grind =]
lemma projComplMatrix_conjTranspose [Fintype I] [DecidableEq I] [DecidableEq J]
    (A : Matrix I J 𝕜) (T : Finset J) : (projComplMatrix A T)ᴴ = projComplMatrix A T := by
  rw [projComplMatrix_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    conjTranspose_gramSubmatrix_inv, Matrix.mul_assoc]

/-- Under `HasFullColRank A T`, $M A_T = 0$. -/
theorem projComplMatrix_mul_colSubmatrix [Fintype I] [DecidableEq I] [DecidableEq J]
    {A : Matrix I J 𝕜} {T : Finset J} (h : HasFullColRank A T) :
    projComplMatrix A T * colSubmatrix A T = 0 := by
  rw [projComplMatrix_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    ← gramSubmatrix_def, inv_mul_gramSubmatrix h, Matrix.mul_one, sub_self]

/-- Under `HasFullColRank A T`, $A_T^H M = 0$. -/
theorem colSubmatrix_conjTranspose_mul_projComplMatrix [Fintype I] [DecidableEq I] [DecidableEq J]
    {A : Matrix I J 𝕜} {T : Finset J} (h : HasFullColRank A T) :
    (colSubmatrix A T)ᴴ * projComplMatrix A T = 0 := by
  rw [← projComplMatrix_conjTranspose A T, ← Matrix.conjTranspose_mul,
    projComplMatrix_mul_colSubmatrix h, Matrix.conjTranspose_zero]

/-- Under `HasFullColRank A T`, $M^2 = M$. -/
theorem projComplMatrix_mul_self [Fintype I] [DecidableEq I] [DecidableEq J]
    {A : Matrix I J 𝕜} {T : Finset J} (h : HasFullColRank A T) :
    projComplMatrix A T * projComplMatrix A T = projComplMatrix A T := by
  nth_rw 2 [projComplMatrix_def]
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    projComplMatrix_mul_colSubmatrix h, Matrix.zero_mul, Matrix.zero_mul, sub_zero]

/-- Schur complement matrix $A_\Delta^H M A_\Delta \in \mathbb{K}^{\Delta \times \Delta}$. -/
noncomputable def schurComplMatrix [Fintype I] [DecidableEq I] [DecidableEq J]
    (A : Matrix I J 𝕜) (T Δ : Finset J) : Matrix Δ Δ 𝕜 :=
  (colSubmatrix A Δ)ᴴ * projComplMatrix A T * colSubmatrix A Δ

/-- Definitional unfolding of `schurComplMatrix`. -/
lemma schurComplMatrix_def [Fintype I] [DecidableEq I] [DecidableEq J]
    (A : Matrix I J 𝕜) (T Δ : Finset J) :
    schurComplMatrix A T Δ = (colSubmatrix A Δ)ᴴ * projComplMatrix A T * colSubmatrix A Δ := by
  unfold schurComplMatrix; rfl

@[simp, grind =]
lemma schurComplMatrix_empty_known [Fintype I] [DecidableEq I] [DecidableEq J]
    (A : Matrix I J 𝕜) (Δ : Finset J) : schurComplMatrix A ∅ Δ = gramSubmatrix A Δ := by
  rw [schurComplMatrix_def, projComplMatrix_empty, Matrix.mul_one, gramSubmatrix_def]

@[simp, grind =]
lemma schurComplMatrix_conjTranspose [Fintype I] [DecidableEq I] [DecidableEq J]
    (A : Matrix I J 𝕜) (T Δ : Finset J) :
    (schurComplMatrix A T Δ)ᴴ = schurComplMatrix A T Δ := by
  rw [schurComplMatrix_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, projComplMatrix_conjTranspose, Matrix.mul_assoc]

/-- Under `HasFullColRank A T`, $\mathrm{Re}(v^H (A_\Delta^H M A_\Delta) v) = \|M A_\Delta v\|_2^2$.
-/
theorem re_dotProduct_schurComplMatrix_mulVec [Fintype I] [DecidableEq I] [DecidableEq J]
    {A : Matrix I J 𝕜} {T : Finset J} (hT : HasFullColRank A T) (Δ : Finset J) (v : Δ → 𝕜) :
    RCLike.re (dotProduct (star v) (schurComplMatrix A T Δ *ᵥ v)) =
      ‖WithLp.toLp 2 (projComplMatrix A T *ᵥ (colSubmatrix A Δ *ᵥ v))‖ ^ 2 := by
  symm
  rw [← re_dotProduct_star_self, dotProduct_star_mulVec, projComplMatrix_conjTranspose,
    Matrix.mulVec_mulVec, projComplMatrix_mul_self hT, dotProduct_star_mulVec,
    schurComplMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hconj :
      dotProduct (star ((colSubmatrix A Δ)ᴴ *ᵥ (projComplMatrix A T *ᵥ (colSubmatrix A Δ *ᵥ v))))
        v =
      star (dotProduct (star v)
        ((colSubmatrix A Δ)ᴴ *ᵥ (projComplMatrix A T *ᵥ (colSubmatrix A Δ *ᵥ v)))) := by
    simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hconj, RCLike.star_def, RCLike.conj_re]

/-- Under `Disjoint T Δ` and `HasFullColRank A (T ∪ Δ)`, $A_\Delta^H M A_\Delta$ is invertible. -/
theorem isUnit_schurComplMatrix [Fintype I] [DecidableEq I] [DecidableEq J]
    {A : Matrix I J 𝕜} {T Δ : Finset J} (hdisj : Disjoint T Δ)
    (hfull : HasFullColRank A (T ∪ Δ)) : IsUnit (schurComplMatrix A T Δ) := by
  have hT : HasFullColRank A T := hfull.mono Finset.subset_union_left
  refine isUnit_of_mulVec_injective fun u v huv ↦ ?_
  have hsub : schurComplMatrix A T Δ *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
  have hM0 : projComplMatrix A T *ᵥ (colSubmatrix A Δ *ᵥ (u - v)) = 0 := by
    have hsq : ‖WithLp.toLp 2 (projComplMatrix A T *ᵥ (colSubmatrix A Δ *ᵥ (u - v)))‖ ^ 2 = 0 := by
      rw [← re_dotProduct_schurComplMatrix_mulVec hT Δ (u - v), hsub, dotProduct_zero, map_zero]
    exact congrArg WithLp.ofLp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  rw [projComplMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hM0
  let uT : T → 𝕜 :=
    -((gramSubmatrix A T)⁻¹ *ᵥ ((colSubmatrix A T)ᴴ *ᵥ (colSubmatrix A Δ *ᵥ (u - v))))
  have hcomb : colSubmatrix A (T ∪ Δ) *ᵥ vecPairExtend T Δ uT (u - v) =
      colSubmatrix A (T ∪ Δ) *ᵥ 0 := by
    rw [colSubmatrix_mulVec_vecPairExtend, Matrix.mulVec_zero]
    simp only [uT, Matrix.mulVec_neg, ← hM0, neg_add_cancel]
  have hpair0 : vecPairExtend T Δ uT (u - v) = 0 := hfull hcomb
  have hΔ0 : u - v = 0 := by
    rw [← vecSub_Delta_vecPairExtend hdisj uT (u - v), hpair0, vecExtend_zero, vecSub_zero]
  exact sub_eq_zero.mp hΔ0

lemma schurComplMatrix_mul_inv [Fintype I] [DecidableEq I] [DecidableEq J]
    {A : Matrix I J 𝕜} {T Δ : Finset J} (hdisj : Disjoint T Δ)
    (hfull : HasFullColRank A (T ∪ Δ)) :
    schurComplMatrix A T Δ * (schurComplMatrix A T Δ)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_schurComplMatrix hdisj hfull))

lemma inv_mul_schurComplMatrix [Fintype I] [DecidableEq I] [DecidableEq J]
    {A : Matrix I J 𝕜} {T Δ : Finset J} (hdisj : Disjoint T Δ)
    (hfull : HasFullColRank A (T ∪ Δ)) :
    (schurComplMatrix A T Δ)⁻¹ * schurComplMatrix A T Δ = 1 :=
  Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_schurComplMatrix hdisj hfull))

@[simp, grind =]
lemma conjTranspose_schurComplMatrix_inv [Fintype I] [DecidableEq I] [DecidableEq J]
    (A : Matrix I J 𝕜) (T Δ : Finset J) :
    ((schurComplMatrix A T Δ)⁻¹)ᴴ = (schurComplMatrix A T Δ)⁻¹ := by
  rw [Matrix.conjTranspose_nonsing_inv, schurComplMatrix_conjTranspose]

/-- Top block matrix $(A_T^H A_T)^{-1} A_T^H A_\Delta (A_\Delta^H M A_\Delta)^{-1}$ appearing in
Lemma 1 and Theorem 1. -/
noncomputable def blockInvTop [Fintype I] [DecidableEq I] [DecidableEq J]
    (A : Matrix I J 𝕜) (T Δ : Finset J) : Matrix T Δ 𝕜 :=
  (gramSubmatrix A T)⁻¹ * (colSubmatrix A T)ᴴ * colSubmatrix A Δ * (schurComplMatrix A T Δ)⁻¹

/-- Definitional unfolding of `blockInvTop`. -/
lemma blockInvTop_def [Fintype I] [DecidableEq I] [DecidableEq J]
    (A : Matrix I J 𝕜) (T Δ : Finset J) :
    blockInvTop A T Δ =
      (gramSubmatrix A T)⁻¹ * (colSubmatrix A T)ᴴ * colSubmatrix A Δ *
        (schurComplMatrix A T Δ)⁻¹ := by
  unfold blockInvTop; rfl

/-- Bottom block matrix $(A_\Delta^H M A_\Delta)^{-1}$ appearing in Lemma 1 and Theorem 1. -/
noncomputable def blockInvBot [Fintype I] [DecidableEq I] [DecidableEq J]
    (A : Matrix I J 𝕜) (T Δ : Finset J) : Matrix Δ Δ 𝕜 :=
  (schurComplMatrix A T Δ)⁻¹

/-- Definitional unfolding of `blockInvBot`. -/
lemma blockInvBot_def [Fintype I] [DecidableEq I] [DecidableEq J]
    (A : Matrix I J 𝕜) (T Δ : Finset J) :
    blockInvBot A T Δ = (schurComplMatrix A T Δ)⁻¹ := by unfold blockInvBot; rfl

/-- Exact action of $A_{N_e}$ on the block-inverse vector:
$A_{T \cup \Delta} [-B_{\mathrm{top}} g_\Delta;\ B_{\mathrm{bot}} g_\Delta] =
M A_\Delta (A_\Delta^H M A_\Delta)^{-1} g_\Delta$. -/
theorem colSubmatrix_mulVec_blockInv [Fintype I] [DecidableEq I] [DecidableEq J]
    (A : Matrix I J 𝕜) (T Δ : Finset J) (gΔ : Δ → 𝕜) :
    colSubmatrix A (T ∪ Δ) *ᵥ
      vecPairExtend T Δ (-(blockInvTop A T Δ *ᵥ gΔ)) (blockInvBot A T Δ *ᵥ gΔ) =
    (projComplMatrix A T * colSubmatrix A Δ * (schurComplMatrix A T Δ)⁻¹) *ᵥ gΔ := by
  rw [colSubmatrix_mulVec_vecPairExtend, Matrix.mulVec_neg, blockInvTop_def, blockInvBot_def,
    projComplMatrix_def, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.sub_mulVec]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  abel

/-- Exact $2 \times 2$ block Gram inversion identity for vectors vanishing on $T$:
$(A_{N_e}^H A_{N_e})^{-1} [0_T;\ g_\Delta] =
[-B_{\mathrm{top}} g_\Delta;\ B_{\mathrm{bot}} g_\Delta]$. -/
theorem gramSubmatrix_inv_mulVec_block [Fintype I] [DecidableEq I] [DecidableEq J]
    {A : Matrix I J 𝕜} {T Δ : Finset J} (hdisj : Disjoint T Δ)
    (hfull : HasFullColRank A (T ∪ Δ)) (gΔ : Δ → 𝕜) :
    (gramSubmatrix A (T ∪ Δ))⁻¹ *ᵥ vecPairExtend T Δ 0 gΔ =
      vecPairExtend T Δ (-(blockInvTop A T Δ *ᵥ gΔ)) (blockInvBot A T Δ *ᵥ gΔ) := by
  have hT : HasFullColRank A T := hfull.mono Finset.subset_union_left
  have hmul : gramSubmatrix A (T ∪ Δ) *ᵥ
      vecPairExtend T Δ (-(blockInvTop A T Δ *ᵥ gΔ)) (blockInvBot A T Δ *ᵥ gΔ) =
      vecPairExtend T Δ 0 gΔ := by
    rw [gramSubmatrix_def, ← Matrix.mulVec_mulVec, colSubmatrix_mulVec_blockInv]
    ext ⟨j, hj⟩
    rcases Finset.mem_union.mp hj with hjT | hjΔ
    · rw [vecPairExtend_apply_of_mem_left hdisj 0 gΔ hjT, Pi.zero_apply]
      have h0 : ((colSubmatrix A T)ᴴ *ᵥ
          ((projComplMatrix A T * colSubmatrix A Δ * (schurComplMatrix A T Δ)⁻¹) *ᵥ gΔ))
          ⟨j, hjT⟩ = 0 := by
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          colSubmatrix_conjTranspose_mul_projComplMatrix hT,
          Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mulVec, Pi.zero_apply]
      simpa only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
        Matrix.submatrix_apply, id_eq] using h0
    · rw [vecPairExtend_apply_of_mem_right hdisj 0 gΔ hjΔ]
      have h1 : ((colSubmatrix A Δ)ᴴ *ᵥ
          ((projComplMatrix A T * colSubmatrix A Δ * (schurComplMatrix A T Δ)⁻¹) *ᵥ gΔ))
          ⟨j, hjΔ⟩ = gΔ ⟨j, hjΔ⟩ := by
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← schurComplMatrix_def,
          schurComplMatrix_mul_inv hdisj hfull, Matrix.one_mulVec]
      simpa only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
        Matrix.submatrix_apply, id_eq] using h1
  rw [← hmul, Matrix.mulVec_mulVec, inv_mul_gramSubmatrix hfull, Matrix.one_mulVec]

end GramProjectionSchur

/-! ### 4. RIP and Restricted Orthogonality Spectral Norm Bounds -/

section RipSpectralBounds

variable {𝕜 I J : Type*} [RCLike 𝕜]

/-- Full column rank from `Matrix.IsRCLikeRestrictedIsometry A S.card δ` with $\delta < 1$. -/
theorem hasFullColRank_of_rip [Fintype I] [Fintype J] {A : Matrix I J 𝕜} {S : Finset J} {δ : ℝ}
    (hA : Matrix.IsRCLikeRestrictedIsometry A S.card δ) (hδ : δ < 1) :
    HasFullColRank A S :=
  Matrix.mulVec_submatrix_injective_of_rip hA hδ

/-- Inverse Gram spectral norm bound $\|(A_S^H A_S)^{-1}\|_2 \le 1 / (1 - \delta_{|S|})$. -/
theorem l2OpNorm_gramSubmatrix_inv_le [Fintype I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} {S : Finset J} {δ : ℝ}
    (hA : Matrix.IsRCLikeRestrictedIsometry A S.card δ) (hδ : δ < 1) :
    Matrix.l2OpNorm (gramSubmatrix A S)⁻¹ ≤ 1 / (1 - δ) :=
  Matrix.l2OpNorm_gram_inv_le_of_rip hA hδ

/-- Pseudo-inverse spectral norm bound
$\|(A_S^H A_S)^{-1} A_S^H\|_2 \le 1 / \sqrt{1 - \delta_{|S|}}$. -/
theorem l2OpNorm_gramSubmatrix_inv_mul_conjTranspose_le [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] {A : Matrix I J 𝕜} {S : Finset J} {δ : ℝ}
    (hA : Matrix.IsRCLikeRestrictedIsometry A S.card δ) (hδ : δ < 1) :
    Matrix.l2OpNorm ((gramSubmatrix A S)⁻¹ * (colSubmatrix A S)ᴴ) ≤ 1 / Real.sqrt (1 - δ) :=
  Matrix.l2OpNorm_gram_inv_mul_conjTranspose_le_of_rip hA hδ

/-- Inverse Schur complement spectral norm bound
$\|(A_\Delta^H M A_\Delta)^{-1}\|_2 \le
1 / (1 - \delta_{|\Delta|} - \theta_{|T|, |\Delta|}^2 / (1 - \delta_{|T|}))$. -/
theorem l2OpNorm_schurComplMatrix_inv_le [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} {T Δ : Finset J} {δT δΔ θ : ℝ}
    (hdisj : Disjoint T Δ) (hAT : Matrix.IsRCLikeRestrictedIsometry A T.card δT)
    (hAΔ : Matrix.IsRCLikeRestrictedIsometry A Δ.card δΔ)
    (hθ : Matrix.IsRCLikeRestrictedOrthogonal A T.card Δ.card θ)
    (hδT : δT < 1) (hdenom : 0 < 1 - δΔ - θ ^ 2 / (1 - δT)) :
    Matrix.l2OpNorm (schurComplMatrix A T Δ)⁻¹ ≤ 1 / (1 - δΔ - θ ^ 2 / (1 - δT)) :=
  Matrix.l2OpNorm_schur_inv_le_of_rip hdisj hAT hAΔ hθ hδT hdenom

/-- Top block spectral norm bound
$\|(A_T^H A_T)^{-1} A_T^H A_\Delta (A_\Delta^H M A_\Delta)^{-1}\|_2 \le
\frac{\theta_{|T|, |\Delta|}}{1 - \delta_{|T|}} \cdot
\frac{1}{1 - \delta_{|\Delta|} - \theta_{|T|, |\Delta|}^2 / (1 - \delta_{|T|})}$. -/
theorem l2OpNorm_blockInvTop_le [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} {T Δ : Finset J} {δT δΔ θ : ℝ}
    (hdisj : Disjoint T Δ) (hAT : Matrix.IsRCLikeRestrictedIsometry A T.card δT)
    (hAΔ : Matrix.IsRCLikeRestrictedIsometry A Δ.card δΔ)
    (hθ : Matrix.IsRCLikeRestrictedOrthogonal A T.card Δ.card θ)
    (hδT : δT < 1) (hdenom : 0 < 1 - δΔ - θ ^ 2 / (1 - δT)) :
    Matrix.l2OpNorm (blockInvTop A T Δ) ≤
      (θ / (1 - δT)) * (1 / (1 - δΔ - θ ^ 2 / (1 - δT))) := by
  have h1 : Matrix.l2OpNorm (gramSubmatrix A T)⁻¹ ≤ 1 / (1 - δT) :=
    l2OpNorm_gramSubmatrix_inv_le hAT hδT
  have h2 : Matrix.l2OpNorm ((colSubmatrix A T)ᴴ * colSubmatrix A Δ) ≤ θ :=
    Matrix.l2OpNorm_submatrix_conjTranspose_mul_le hθ hdisj
  have h3 : Matrix.l2OpNorm (schurComplMatrix A T Δ)⁻¹ ≤ 1 / (1 - δΔ - θ ^ 2 / (1 - δT)) :=
    l2OpNorm_schurComplMatrix_inv_le hdisj hAT hAΔ hθ hδT hdenom
  have hrew : blockInvTop A T Δ =
      (gramSubmatrix A T)⁻¹ * ((colSubmatrix A T)ᴴ * colSubmatrix A Δ) *
        (schurComplMatrix A T Δ)⁻¹ := by
    rw [blockInvTop_def]; simp only [Matrix.mul_assoc]
  rw [hrew]
  calc Matrix.l2OpNorm
        ((gramSubmatrix A T)⁻¹ * ((colSubmatrix A T)ᴴ * colSubmatrix A Δ) *
          (schurComplMatrix A T Δ)⁻¹)
    _ ≤ Matrix.l2OpNorm ((gramSubmatrix A T)⁻¹ * ((colSubmatrix A T)ᴴ * colSubmatrix A Δ)) *
          Matrix.l2OpNorm (schurComplMatrix A T Δ)⁻¹ := Matrix.l2OpNorm_mul_le _ _
    _ ≤ (Matrix.l2OpNorm (gramSubmatrix A T)⁻¹ *
          Matrix.l2OpNorm ((colSubmatrix A T)ᴴ * colSubmatrix A Δ)) *
          Matrix.l2OpNorm (schurComplMatrix A T Δ)⁻¹ :=
        mul_le_mul_of_nonneg_right (Matrix.l2OpNorm_mul_le _ _) (Matrix.l2OpNorm_nonneg _)
    _ ≤ ((1 / (1 - δT)) * θ) * (1 / (1 - δΔ - θ ^ 2 / (1 - δT))) := by
        refine mul_le_mul (mul_le_mul h1 h2 (Matrix.l2OpNorm_nonneg _) (by positivity)) h3
          (Matrix.l2OpNorm_nonneg _) (mul_nonneg (by positivity) hθ.theta_nonneg)
    _ = (θ / (1 - δT)) * (1 / (1 - δΔ - θ ^ 2 / (1 - δT))) := by ring

/-- Under RIP on $T$ and $\Delta$ with positive Schur denominator
$1 - \delta_{|\Delta|} - \theta_{|T|, |\Delta|}^2 / (1 - \delta_{|T|}) > 0$,
$A_{T \cup \Delta}$ automatically has full column rank. -/
theorem hasFullColRank_union_of_rip_schur [Fintype I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} {T Δ : Finset J} {δT δΔ θ : ℝ}
    (hdisj : Disjoint T Δ) (hAT : Matrix.IsRCLikeRestrictedIsometry A T.card δT)
    (hAΔ : Matrix.IsRCLikeRestrictedIsometry A Δ.card δΔ)
    (hθ : Matrix.IsRCLikeRestrictedOrthogonal A T.card Δ.card θ)
    (hδT : δT < 1) (hdenom : 0 < 1 - δΔ - θ ^ 2 / (1 - δT)) :
    HasFullColRank A (T ∪ Δ) := by
  classical
  have hfullT : HasFullColRank A T := hasFullColRank_of_rip hAT hδT
  intro u v huv
  set d : (T ∪ Δ : Finset J) → 𝕜 := u - v
  have hd_mul : colSubmatrix A (T ∪ Δ) *ᵥ d = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
  set dT : T → 𝕜 := vecSub T (vecExtend (T ∪ Δ) d)
  set dΔ : Δ → 𝕜 := vecSub Δ (vecExtend (T ∪ Δ) d)
  have hd_eq : d = vecPairExtend T Δ dT dΔ := by
    ext ⟨j, hj⟩
    rcases Finset.mem_union.mp hj with hjT | hjΔ
    · rw [vecPairExtend_apply_of_mem_left hdisj dT dΔ hjT]
      simp [dT, Finset.mem_union_left Δ hjT]
    · rw [vecPairExtend_apply_of_mem_right hdisj dT dΔ hjΔ]
      simp [dΔ, Finset.mem_union_right T hjΔ]
  rw [hd_eq, colSubmatrix_mulVec_vecPairExtend] at hd_mul
  have hMdΔ : projComplMatrix A T *ᵥ (colSubmatrix A Δ *ᵥ dΔ) = 0 := by
    have h0 : projComplMatrix A T *ᵥ (colSubmatrix A T *ᵥ dT + colSubmatrix A Δ *ᵥ dΔ) = 0 := by
      rw [hd_mul, Matrix.mulVec_zero]
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, projComplMatrix_mul_colSubmatrix hfullT,
      Matrix.zero_mulVec, zero_add] at h0
    exact h0
  have hdΔ0 : dΔ = 0 := by
    have hcoerc := Matrix.re_dotProduct_schur_ge_of_rip hdisj hAT hAΔ hθ hδT dΔ
    dsimp only at hcoerc
    have hre0 : RCLike.re (dotProduct (star dΔ) (schurComplMatrix A T Δ *ᵥ dΔ)) = 0 := by
      rw [re_dotProduct_schurComplMatrix_mulVec hfullT Δ dΔ, hMdΔ]
      simp
    rw [← gramSubmatrix_def, ← projComplMatrix_def, ← schurComplMatrix_def, hre0] at hcoerc
    have hsq0 : ‖WithLp.toLp 2 dΔ‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hcoerc hdenom) (sq_nonneg _)
    exact congrArg WithLp.ofLp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
  rw [hdΔ0, Matrix.mulVec_zero, add_zero] at hd_mul
  have hdT0 : dT = 0 := hfullT (by rw [hd_mul, Matrix.mulVec_zero])
  have hd0 : d = 0 := by
    rw [hd_eq, hdT0, hdΔ0]
    ext ⟨j, hj⟩
    simp [vecPairExtend_def]
  exact sub_eq_zero.mp hd0

end RipSpectralBounds

end Papers.arxiv_0910_1623
