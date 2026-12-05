module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vikraman Arvind, Srikanth Srinivasan, "The
   Remote Point Problem, Small Bias Space, and Expanding Generator Sets", arXiv:0909.5313,
   https://arxiv.org/abs/0909.5313. Original paper copyright (c) 2009 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_0909_5313.MulmuleyRank

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parallel Pivot Extraction, Cramer Solver, Kernel Basis, and `ZMod (p ^ E)` Lifting

This module builds on Mulmuley's rank characterization (`MulmuleyRank`) to provide:

* **Parallel pivot extraction** (`mem_greedyRowBasis_iff_rank_gt`,
  `mem_greedyColBasis_iff_rank_gt`): row and column basis membership via prefix-rank jumps.
* **Cramer particular solution and spanning kernel basis** (`cramerParticularSol_spec`,
  `kernelBasisMatrix_spec`) over any field `K`.
* **Constant-round `p`-adic lifting** (`zmodPow_solvable_iff_lift`): reducing linear-system
  solvability over `ZMod (p ^ (E + 1))` to `ZMod (p ^ E)` with doubled column count.
-/

public section

namespace Papers.arxiv_0909_5313

open Matrix

/-! ### Parallel Pivot Extraction, Cramer Solver, Kernel Basis, and `ZMod (p ^ E)` Lifting -/

section PivotAndLifting

variable {K : Type*} [Field K]

/-- Row `i` belongs to `greedyRowBasis A` iff adding row `i` strictly increases the prefix rank. -/
theorem mem_greedyRowBasis_iff_rank_gt {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) (i : Fin m) :
    i ∈ greedyRowBasis A ↔
      (A.submatrix (fun t : Fin i.val ↦ ⟨t.val, by omega⟩) id).rank <
        (A.submatrix (fun t : Fin (i.val + 1) ↦ ⟨t.val, by omega⟩) id).rank := by
  classical
  let U : Submodule K (Fin n → K) :=
    Submodule.span K (Set.range fun t : Fin i.val ↦ A.row ⟨t.val, by omega⟩)
  let V : Submodule K (Fin n → K) :=
    Submodule.span K (Set.range fun t : Fin (i.val + 1) ↦ A.row ⟨t.val, by omega⟩)
  have hU : (A.submatrix (fun t : Fin i.val ↦ ⟨t.val, by omega⟩) id).rank = Module.finrank K U :=
    Matrix.rank_eq_finrank_span_row _
  have hV : (A.submatrix (fun t : Fin (i.val + 1) ↦ ⟨t.val, by omega⟩) id).rank =
      Module.finrank K V := Matrix.rank_eq_finrank_span_row _
  have hVU : V = U ⊔ Submodule.span K {A.row i} := by
    dsimp only [U, V]; rw [← Submodule.span_union]; congr 1
    ext v; simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨t, rfl⟩
      by_cases ht : t.val < i.val
      · exact Or.inl ⟨⟨t.val, ht⟩, rfl⟩
      · exact Or.inr (congrArg A.row (Fin.ext (by dsimp only; have := t.isLt; omega)))
    · rintro (⟨t, rfl⟩ | rfl)
      · exact ⟨⟨t.val, by omega⟩, rfl⟩
      · exact ⟨⟨i.val, Nat.lt_succ_self _⟩, rfl⟩
  rw [hU, hV, hVU, mem_greedyRowBasis_iff]
  change A.row i ∉ U ↔ _
  constructor
  · intro hnot
    have hlt : U < U ⊔ Submodule.span K {A.row i} :=
      lt_of_le_of_ne le_sup_left fun heq ↦
        hnot (heq.symm ▸ Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
    exact Submodule.finrank_lt_finrank_of_lt hlt
  · intro hlt hmem
    have hsup : U ⊔ Submodule.span K {A.row i} = U :=
      sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem))
    rw [hsup] at hlt
    exact lt_irrefl _ hlt

/-- Column `j` belongs to `greedyColBasis A` iff adding column `j` strictly increases the column
prefix rank. -/
theorem mem_greedyColBasis_iff_rank_gt {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) (j : Fin n) :
    j ∈ greedyColBasis A ↔
      (A.submatrix id (fun t : Fin j.val ↦ ⟨t.val, by omega⟩)).rank <
        (A.submatrix id (fun t : Fin (j.val + 1) ↦ ⟨t.val, by omega⟩)).rank := by
  rw [greedyColBasis_eq_greedyRowBasis_transpose, mem_greedyRowBasis_iff_rank_gt]
  rw [← Matrix.rank_transpose (Aᵀ.submatrix _ id), ← Matrix.rank_transpose (Aᵀ.submatrix _ id)]
  rfl

/-- Explicit Cramer particular solution supported on `greedyColBasis A` (using the inverse of the
`r × r` pivot submatrix `P = A[R*, C*]`). -/
noncomputable def cramerParticularSol {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) :
    Fin n → K :=
  let R := greedyRowBasis A
  let C := greedyColBasis A
  let eR : Fin A.rank ≃ R := (R.orderIsoOfFin (greedyRowBasis_props A).2.2.1).toEquiv
  let eC : Fin A.rank ≃ C :=
    (C.orderIsoOfFin (by
      dsimp only [C]
      rw [greedyColBasis_eq_greedyRowBasis_transpose]
      have h := (greedyRowBasis_props Aᵀ).2.2.1
      rwa [Matrix.rank_transpose] at h)).toEquiv
  let P : Matrix (Fin A.rank) (Fin A.rank) K :=
    A.submatrix (fun i ↦ (eR i).val) (fun j ↦ (eC j).val)
  let xR : Fin A.rank → K := (P.det)⁻¹ • (P.adjugate *ᵥ fun i ↦ b (eR i).val)
  fun j ↦ if hj : j ∈ C then xR (eC.symm ⟨j, hj⟩) else 0

/-- Explicit `n × n` kernel-spanning matrix `kernelBasisMatrix A` whose `j`-th column is `0` for
pivot `j ∈ C*` and `e_j - ι_{C*}(P⁻¹ *ᵥ A[R*, j])` for non-pivot `j ∉ C*`. -/
noncomputable def kernelBasisMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) :
    Matrix (Fin n) (Fin n) K :=
  let C := greedyColBasis A
  fun i j ↦
    if j ∈ C then 0
    else (if i = j then 1 else 0) - cramerParticularSol A (A.col j) i

private theorem cramerParticularSol_of_notMem {m n : ℕ} (A : Matrix (Fin m) (Fin n) K)
    (b : Fin m → K) {j : Fin n} (hj : j ∉ greedyColBasis A) :
    cramerParticularSol A b j = 0 := by
  dsimp only [cramerParticularSol]
  simp only [hj, ↓reduceDIte]

private theorem kernelBasisMatrix_apply_of_mem {m n : ℕ} (A : Matrix (Fin m) (Fin n) K)
    {i j : Fin n} (hj : j ∈ greedyColBasis A) :
    kernelBasisMatrix A i j = 0 := by
  dsimp only [kernelBasisMatrix]
  simp only [hj, ↓reduceIte]

private theorem kernelBasisMatrix_apply_of_notMem {m n : ℕ} (A : Matrix (Fin m) (Fin n) K)
    {i j : Fin n} (hj : j ∉ greedyColBasis A) :
    kernelBasisMatrix A i j =
      (if i = j then 1 else 0) - cramerParticularSol A (A.col j) i := by
  dsimp only [kernelBasisMatrix]
  simp only [hj, ↓reduceIte]

/-- Entry formula for `cramerParticularSol`. -/
theorem cramerParticularSol_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (j : Fin n) :
    let R := greedyRowBasis A
    let C := greedyColBasis A
    let eR : Fin A.rank ≃ R := (R.orderIsoOfFin (greedyRowBasis_props A).2.2.1).toEquiv
    let eC : Fin A.rank ≃ C :=
      (C.orderIsoOfFin (by
        dsimp only [C]
        rw [greedyColBasis_eq_greedyRowBasis_transpose]
        have h := (greedyRowBasis_props Aᵀ).2.2.1
        rwa [Matrix.rank_transpose] at h)).toEquiv
    let P : Matrix (Fin A.rank) (Fin A.rank) K :=
      A.submatrix (fun i ↦ (eR i).val) (fun j ↦ (eC j).val)
    cramerParticularSol A b j =
      if hj : j ∈ C then
        ((P.det)⁻¹ • (P.adjugate *ᵥ fun i ↦ b (eR i).val)) (eC.symm ⟨j, hj⟩)
      else 0 := by rfl

/-- Entry formula for `kernelBasisMatrix`. -/
theorem kernelBasisMatrix_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) (i j : Fin n) :
    kernelBasisMatrix A i j =
      if j ∈ greedyColBasis A then 0
      else (if i = j then 1 else 0) - cramerParticularSol A (A.col j) i := by rfl

/-- Solvability of `A *ᵥ x = b` is equivalent to `rank [A | b] = rank A`, and when solvable
`cramerParticularSol A b` is an exact solution. -/
theorem cramerParticularSol_spec {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) :
    ((∃ x : Fin n → K, A *ᵥ x = b) ↔
      (Matrix.of (fun i (j : Fin (n + 1)) ↦ if h : j.val < n then A i ⟨j.val, h⟩ else b i)).rank =
        A.rank) ∧
    ((∃ x : Fin n → K, A *ᵥ x = b) → A *ᵥ cramerParticularSol A b = b) := by
  classical
  let Ab : Matrix (Fin m) (Fin (n + 1)) K :=
    Matrix.of fun i (j : Fin (n + 1)) ↦ if h : j.val < n then A i ⟨j.val, h⟩ else b i
  have hcol_span : Submodule.span K (Set.range Ab.col) =
      Submodule.span K (Set.range A.col) ⊔ Submodule.span K {b} := by
    rw [← Submodule.span_union]; congr 1
    ext v; simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, rfl⟩
      by_cases hj : j.val < n
      · exact Or.inl ⟨⟨j.val, hj⟩, funext fun i ↦ by simp [Ab, hj]⟩
      · exact Or.inr (funext fun i ↦ by simp [Ab, hj])
    · rintro (⟨j, rfl⟩ | rfl)
      · exact ⟨⟨j.val, by omega⟩, funext fun i ↦ by simp [Ab, j.isLt]⟩
      · exact ⟨⟨n, Nat.lt_succ_self n⟩, funext fun i ↦ by simp [Ab]⟩
  have hsol_iff_mem : (∃ x : Fin n → K, A *ᵥ x = b) ↔ b ∈ Submodule.span K (Set.range A.col) := by
    constructor
    · rintro ⟨x, rfl⟩
      have hvec : A *ᵥ x = ∑ j : Fin n, x j • A.col j := by
        ext i; simp [Matrix.mulVec, dotProduct, mul_comm]
      rw [hvec]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · intro hb
      refine Submodule.span_induction (fun _ hv ↦ ?_) ⟨0, by simp⟩
        (fun _ _ _ _ ⟨x, hx⟩ ⟨y, hy⟩ ↦ ⟨x + y, by rw [Matrix.mulVec_add, hx, hy]⟩)
        (fun c _ _ ⟨x, hx⟩ ↦ ⟨c • x, by rw [Matrix.mulVec_smul, hx]⟩) hb
      obtain ⟨j, rfl⟩ := hv
      exact ⟨Pi.single j 1, by ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩
  have hiff : (∃ x : Fin n → K, A *ᵥ x = b) ↔ Ab.rank = A.rank := by
    rw [hsol_iff_mem, Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols,
      hcol_span]
    constructor
    · intro hb
      rw [sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hb))]
    · intro heq
      have hle : Submodule.span K (Set.range A.col) ≤
          Submodule.span K (Set.range A.col) ⊔ Submodule.span K {b} := le_sup_left
      have hsub_eq := Submodule.eq_of_le_of_finrank_eq hle heq.symm
      rw [hsub_eq]
      exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton b))
  refine ⟨hiff, ?_⟩
  rintro ⟨x0, hx0⟩
  let R := greedyRowBasis A
  let C := greedyColBasis A
  let eR : Fin A.rank ≃ R := (R.orderIsoOfFin (greedyRowBasis_props A).2.2.1).toEquiv
  let eC : Fin A.rank ≃ C :=
    (C.orderIsoOfFin (by
      dsimp only [C]
      rw [greedyColBasis_eq_greedyRowBasis_transpose]
      have h := (greedyRowBasis_props Aᵀ).2.2.1
      rwa [Matrix.rank_transpose] at h)).toEquiv
  let P : Matrix (Fin A.rank) (Fin A.rank) K :=
    A.submatrix (fun i ↦ (eR i).val) (fun j ↦ (eC j).val)
  have hP_det : P.det ≠ 0 := det_pivotSubmatrix_ne_zero A
  let x := cramerParticularSol A b
  -- First show `(A *ᵥ x) (eR i).val = b (eR i).val` for every `i : Fin A.rank`.
  have hmatch_R (i : Fin A.rank) : (A *ᵥ x) (eR i).val = b (eR i).val := by
    have hmul : (P *ᵥ ((P.det)⁻¹ • (P.adjugate *ᵥ fun t ↦ b (eR t).val))) i = b (eR i).val := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
        Matrix.one_mulVec, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ hP_det, one_mul]
    rw [← hmul]
    simp only [Matrix.mulVec, dotProduct, x, P, Matrix.submatrix_apply]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ C)]
    have hnot : ∑ j ∈ Finset.univ.filter (· ∉ C), A (eR i).val j * cramerParticularSol A b j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [cramerParticularSol_of_notMem A b (Finset.mem_filter.mp hj).2, mul_zero]
    rw [hnot, add_zero]
    symm
    refine Finset.sum_bij (fun (j : Fin A.rank) _ ↦ (eC j).val)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eC j).2⟩)
      (fun j₁ _ j₂ _ h ↦ eC.injective (Subtype.ext h))
      (fun j hj ↦ ⟨eC.symm ⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _,
        congrArg Subtype.val (eC.apply_symm_apply _)⟩)
      fun j _ ↦ ?_
    congr 1
    dsimp only [cramerParticularSol]
    have hjC : (eC j).val ∈ greedyColBasis A := (eC j).2
    simp only [hjC, ↓reduceDIte]
    have hcardC : (greedyColBasis A).card = A.rank := by
      rw [greedyColBasis_eq_greedyRowBasis_transpose]
      have h := (greedyRowBasis_props Aᵀ).2.2.1
      rwa [Matrix.rank_transpose] at h
    have heC_eq : ((greedyColBasis A).orderIsoOfFin hcardC).toEquiv.symm ⟨(eC j).val, hjC⟩ = j := by
      exact Equiv.symm_apply_apply ((greedyColBasis A).orderIsoOfFin hcardC).toEquiv j
    rw [heC_eq]
  -- Since `A *ᵥ (x - x0)` vanishes on `R` and `R` spans all rows of `A`, `A *ᵥ (x - x0) = 0`!
  have hdiff0 : A *ᵥ (x - x0) = 0 := by
    funext i
    have hi_mem : A.row i ∈ Submodule.span K (Set.range fun r : R ↦ A.row r.val) := by
      rw [(greedyRowBasis_props A).2.1]; exact Submodule.subset_span ⟨i, rfl⟩
    have hdot : ∀ v ∈ Submodule.span K (Set.range fun r : R ↦ A.row r.val),
        v ⬝ᵥ (x - x0) = 0 := by
      intro v hv
      refine Submodule.span_induction (fun _ hw ↦ ?_) (by simp)
        (fun _ _ _ _ hu hv ↦ by rw [add_dotProduct, hu, hv, add_zero])
        (fun c _ _ hu ↦ by rw [smul_dotProduct, hu, smul_zero]) hv
      obtain ⟨r, rfl⟩ := hw
      have h1 := hmatch_R (eR.symm r)
      have h2 := congrFun hx0 r.val
      simp only [Equiv.apply_symm_apply] at h1
      change (A *ᵥ (x - x0)) r.val = 0
      rw [Matrix.mulVec_sub, Pi.sub_apply, h1, h2, sub_self]
    exact hdot (A.row i) hi_mem
  rw [Matrix.mulVec_sub, sub_eq_zero] at hdiff0
  exact hdiff0.trans hx0

/-- `kernelBasisMatrix A` satisfies `A * kernelBasisMatrix A = 0` and its columns span `ker A`. -/
theorem kernelBasisMatrix_spec {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) :
    A * kernelBasisMatrix A = 0 ∧
    ∀ v : Fin n → K, A *ᵥ v = 0 → ∃ u : Fin n → K, kernelBasisMatrix A *ᵥ u = v := by
  classical
  let C := greedyColBasis A
  have hAK : A * kernelBasisMatrix A = 0 := by
    ext i j
    change (A *ᵥ (kernelBasisMatrix A).col j) i = 0
    by_cases hj : j ∈ C
    · have hcol0 : (kernelBasisMatrix A).col j = 0 :=
        funext fun r ↦ kernelBasisMatrix_apply_of_mem A hj
      rw [hcol0, Matrix.mulVec_zero, Pi.zero_apply]
    · have hcol : (kernelBasisMatrix A).col j =
          Pi.single j 1 - cramerParticularSol A (A.col j) := by
        ext r
        change kernelBasisMatrix A r j = _
        rw [kernelBasisMatrix_apply_of_notMem A hj]
        simp [Pi.single_apply]
      have hsol : A *ᵥ cramerParticularSol A (A.col j) = A.col j :=
        (cramerParticularSol_spec A (A.col j)).2 ⟨Pi.single j 1, by
          ext r; simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩
      rw [hcol, Matrix.mulVec_sub, hsol]
      have h1 : A *ᵥ Pi.single j 1 = A.col j := by
        ext r; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [h1, sub_self, Pi.zero_apply]
  refine ⟨hAK, ?_⟩
  · intro v hv
    refine ⟨v, ?_⟩
    -- Let `w := v - kernelBasisMatrix A *ᵥ v`. Then `A *ᵥ w = 0` and `w` is supported on `C`!
    let w : Fin n → K := v - kernelBasisMatrix A *ᵥ v
    have hAw : A *ᵥ w = 0 := by
      rw [Matrix.mulVec_sub, hv, Matrix.mulVec_mulVec, hAK, Matrix.zero_mulVec, sub_zero]
    have hw_supp (i : Fin n) (hi : i ∉ C) : w i = 0 := by
      dsimp only [w]
      rw [Pi.sub_apply, Matrix.mulVec, dotProduct]
      have hsum : ∑ j : Fin n, kernelBasisMatrix A i j * v j = v i := by
        rw [Finset.sum_eq_single i]
        · rw [kernelBasisMatrix_apply_of_notMem A hi, cramerParticularSol_of_notMem A _ hi]
          simp
        · intro j _ hji
          by_cases hj : j ∈ C
          · rw [kernelBasisMatrix_apply_of_mem A hj, zero_mul]
          · rw [kernelBasisMatrix_apply_of_notMem A hj, cramerParticularSol_of_notMem A _ hi]
            simp [hji.symm]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hsum, sub_self]
    have hw0 : w = 0 := by
      have hlin_C : LinearIndependent K (fun j : C ↦ Aᵀ.row j.val) := by
        dsimp only [C]
        rw [greedyColBasis_eq_greedyRowBasis_transpose]
        exact (greedyRowBasis_props Aᵀ).1
      have hsum0 : ∑ j : C, w j.val • Aᵀ.row j.val = 0 := by
        ext r
        have hr := congrFun hAw r
        rw [← hr]
        simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, Matrix.transpose_apply,
          smul_eq_mul, Matrix.mulVec, dotProduct]
        rw [Finset.sum_coe_sort C (fun j ↦ w j * A r j),
          ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ C)]
        have hnot : ∑ j ∈ Finset.univ.filter (· ∉ C), A r j * w j = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by rw [hw_supp j (Finset.mem_filter.mp hj).2, mul_zero]
        rw [hnot, add_zero]
        have hfilt : Finset.univ.filter (· ∈ C) = C := by ext j; simp
        rw [hfilt]
        refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      have hwC := Fintype.linearIndependent_iff.mp hlin_C (fun j : C ↦ w j.val) hsum0
      funext i
      by_cases hi : i ∈ C
      · exact hwC ⟨i, hi⟩
      · exact hw_supp i hi
    exact (sub_eq_zero.mp hw0).symm

/-- **Constant-round `p`-adic lifting lemma**: over `ZMod (p ^ (E + 1))` (for any prime `p` and
`E ≥ 1`), given a particular mod-`p` solution `x₀` and a mod-`p` kernel-spanning matrix `Kmat` of
`A mod p`, the system `A *ᵥ x = b` over `ZMod (p ^ (E + 1))` is solvable iff the lifted system
`A₁ *ᵥ u + A_red *ᵥ w = b₁` over `ZMod (p ^ E)` is solvable, where `A₁` and `b₁` are the exact
`/ p` quotients of `A * K̃` and `b - A *ᵥ x̃₀`. -/
theorem zmodPow_solvable_iff_lift {p E R C : ℕ} [Fact p.Prime] (hE : 1 ≤ E)
    (A : Matrix (Fin R) (Fin C) (ZMod (p ^ (E + 1)))) (b : Fin R → ZMod (p ^ (E + 1)))
    (x0 : Fin C → ZMod p) (Kmat : Matrix (Fin C) (Fin C) (ZMod p))
    (hx0 : A.map (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)) *ᵥ x0 =
      fun i ↦ ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (b i))
    (hK_ker : A.map (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)) * Kmat = 0)
    (hK_span : ∀ v : Fin C → ZMod p,
      A.map (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)) *ᵥ v = 0 →
      ∃ u : Fin C → ZMod p, Kmat *ᵥ u = v) :
    let lift (z : ZMod p) : ZMod (p ^ (E + 1)) := (z.val : ZMod (p ^ (E + 1)))
    let x0L : Fin C → ZMod (p ^ (E + 1)) := fun j ↦ lift (x0 j)
    let KL : Matrix (Fin C) (Fin C) (ZMod (p ^ (E + 1))) := Kmat.map lift
    let redE : ZMod (p ^ (E + 1)) →+* ZMod (p ^ E) :=
      ZMod.castHom (pow_dvd_pow p (Nat.le_succ E)) (ZMod (p ^ E))
    let divP (z : ZMod (p ^ (E + 1))) : ZMod (p ^ E) := ((z.val / p : ℕ) : ZMod (p ^ E))
    let A1 : Matrix (Fin R) (Fin C) (ZMod (p ^ E)) := (A * KL).map divP
    let b1 : Fin R → ZMod (p ^ E) := fun i ↦ divP ((b - A *ᵥ x0L) i)
    (∃ x : Fin C → ZMod (p ^ (E + 1)), A *ᵥ x = b) ↔
    (∃ (u w : Fin C → ZMod (p ^ E)), A1 *ᵥ u + A.map redE *ᵥ w = b1) := by
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  have : NeZero (p ^ (E + 1)) := ⟨(pow_pos hp_pos _).ne'⟩
  have : NeZero (p ^ E) := ⟨(pow_pos hp_pos _).ne'⟩
  intro lift x0L KL redE divP A1 b1
  let redP : ZMod (p ^ (E + 1)) →+* ZMod p :=
    ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
  have hredP_lift (z : ZMod p) : redP (lift z) = z := by
    dsimp only [redP, lift]; simp
  have hredP_eq0_iff (z : ZMod (p ^ (E + 1))) : redP z = 0 ↔ p ∣ z.val := by
    have h1 : redP z = (z.val : ZMod p) := by
      have : ((z.val : ℕ) : ZMod (p ^ (E + 1))) = z := ZMod.natCast_zmod_val z
      conv_lhs => rw [← this, map_natCast]
    rw [h1, ZMod.natCast_eq_zero_iff]
  have hpow : p ^ (E + 1) = p * p ^ E := pow_succ' p E
  have hp_mul_divP (z : ZMod (p ^ (E + 1))) (hz : redP z = 0) :
      ((p : ZMod (p ^ (E + 1))) * ((divP z).val : ZMod (p ^ (E + 1)))) = z := by
    have hdvd : p ∣ z.val := (hredP_eq0_iff z).mp hz
    have hq_lt : z.val / p < p ^ E := by
      have hlt : z.val < p * p ^ E := hpow ▸ ZMod.val_lt z
      exact Nat.div_lt_of_lt_mul hlt
    have hdiv_val : (divP z).val = z.val / p := by
      dsimp only [divP]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hq_lt]
    rw [hdiv_val, ← Nat.cast_mul, Nat.mul_div_cancel' hdvd, ZMod.natCast_zmod_val]
  have hp_mul_eq_zero_iff (z : ZMod (p ^ E)) :
      (p : ZMod (p ^ (E + 1))) * (z.val : ZMod (p ^ (E + 1))) = 0 ↔ z = 0 := by
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, pow_succ',
      Nat.mul_dvd_mul_iff_left hp_pos]
    constructor
    · intro hdvd
      have hlt : z.val < p ^ E := ZMod.val_lt z
      have h0 : z.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      exact (ZMod.val_eq_zero z).mp h0
    · rintro rfl; simp
  have hAK_red0 (i : Fin R) (j : Fin C) : redP ((A * KL) i j) = 0 := by
    have h1 : (A * KL).map redP = A.map redP * Kmat := by
      rw [Matrix.map_mul]
      congr 1; ext a b; exact hredP_lift (Kmat a b)
    have := congrArg (fun M : Matrix (Fin R) (Fin C) (ZMod p) ↦ M i j) (h1.trans hK_ker)
    simpa [Matrix.map_apply] using this
  have hb_red0 (i : Fin R) : redP ((b - A *ᵥ x0L) i) = 0 := by
    rw [Pi.sub_apply, map_sub]
    have h1 : redP ((A *ᵥ x0L) i) = (A.map redP *ᵥ x0) i := by
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, x0L, hredP_lift]
    rw [h1, hx0, sub_self]
  have hAK_eq : (A * KL) =
    (p : ZMod (p ^ (E + 1))) • A1.map (fun z ↦ (z.val : ZMod (p ^ (E + 1)))) := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, A1]
    exact (hp_mul_divP ((A * KL) i j) (hAK_red0 i j)).symm
  have hb_eq : b - A *ᵥ x0L =
      (p : ZMod (p ^ (E + 1))) • fun i ↦ ((b1 i).val : ZMod (p ^ (E + 1))) := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, b1]
    exact (hp_mul_divP ((b - A *ᵥ x0L) i) (hb_red0 i)).symm
  have hpmul_redE (z : ZMod (p ^ (E + 1))) :
      (p : ZMod (p ^ (E + 1))) * z =
        (p : ZMod (p ^ (E + 1))) * ((redE z).val : ZMod (p ^ (E + 1))) := by
    have hred_val : (redE z).val = z.val % p ^ E := by
      have h : ((z.val : ℕ) : ZMod (p ^ (E + 1))) = z := ZMod.natCast_zmod_val z
      have hr : redE z = (z.val : ZMod (p ^ E)) := by conv_lhs => rw [← h, map_natCast]
      rw [hr, ZMod.val_natCast]
    set m := z.val
    have hmod : p * (m % p ^ E) ≡ p * m [MOD p ^ (E + 1)] := by
      rw [pow_succ']
      exact (Nat.mod_modEq m (p ^ E)).mul_left' p
    rw [hred_val, ← Nat.cast_mul]
    conv_lhs => rw [← ZMod.natCast_zmod_val z, ← Nat.cast_mul]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod.symm
  have hhom : ∀ a b : ZMod (p ^ E),
      (p : ZMod (p ^ (E + 1))) * ((a + b).val : ZMod (p ^ (E + 1))) =
      (p : ZMod (p ^ (E + 1))) * (a.val : ZMod (p ^ (E + 1))) +
      (p : ZMod (p ^ (E + 1))) * (b.val : ZMod (p ^ (E + 1))) := by
    intro a b
    rw [← mul_add, ← Nat.cast_add, ← Nat.cast_mul, ← Nat.cast_mul]
    refine (ZMod.natCast_eq_natCast_iff _ _ _).mpr ?_
    rw [ZMod.val_add]
    exact hpow ▸ (Nat.mod_modEq (a.val + b.val) (p ^ E)).mul_left' p
  have hhom_sub : ∀ a b : ZMod (p ^ E),
      (p : ZMod (p ^ (E + 1))) * ((a - b).val : ZMod (p ^ (E + 1))) =
      (p : ZMod (p ^ (E + 1))) * (a.val : ZMod (p ^ (E + 1))) -
      (p : ZMod (p ^ (E + 1))) * (b.val : ZMod (p ^ (E + 1))) := by
    intro a b
    have h1 := hhom (a - b) b
    rw [sub_add_cancel] at h1
    exact eq_sub_of_add_eq h1.symm
  have hhom_sum : ∀ (s : Finset (Fin C)) (g : Fin C → ZMod (p ^ E)),
      (p : ZMod (p ^ (E + 1))) * ((∑ j ∈ s, g j).val : ZMod (p ^ (E + 1))) =
      ∑ j ∈ s, (p : ZMod (p ^ (E + 1))) * ((g j).val : ZMod (p ^ (E + 1))) := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hhom, ih]
  have hhom_mul : ∀ a b : ZMod (p ^ E),
      (p : ZMod (p ^ (E + 1))) * ((a * b).val : ZMod (p ^ (E + 1))) =
      (p : ZMod (p ^ (E + 1))) * (a.val : ZMod (p ^ (E + 1))) * (b.val : ZMod (p ^ (E + 1))) := by
    intro a b
    rw [mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul]
    refine (ZMod.natCast_eq_natCast_iff _ _ _).mpr ?_
    rw [ZMod.val_mul]
    exact hpow ▸ (Nat.mod_modEq (a.val * b.val) (p ^ E)).mul_left' p
  constructor
  · rintro ⟨x, hx⟩
    let v : Fin C → ZMod p := fun j ↦ redP (x j - x0L j)
    have hAv : A.map redP *ᵥ v = 0 := by
      funext i
      have h1 : (A.map redP *ᵥ v) i = redP ((A *ᵥ (x - x0L)) i) := by
        simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, v, Pi.sub_apply]
      rw [h1, Matrix.mulVec_sub, hx]
      exact hb_red0 i
    obtain ⟨u0, hu0⟩ := hK_span v hAv
    let uL : Fin C → ZMod (p ^ (E + 1)) := fun j ↦ lift (u0 j)
    have hdiff_red0 (j : Fin C) : redP ((x - x0L - KL *ᵥ uL) j) = 0 := by
      simp only [Pi.sub_apply, map_sub]
      have h1 : redP ((KL *ᵥ uL) j) = (Kmat *ᵥ u0) j := by
        simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, KL, uL, Matrix.map_apply,
          hredP_lift]
      rw [h1, hu0]
      dsimp only [v]
      rw [map_sub, sub_self]
    let u : Fin C → ZMod (p ^ E) := fun j ↦ redE (uL j)
    let w : Fin C → ZMod (p ^ E) := fun j ↦ divP ((x - x0L - KL *ᵥ uL) j)
    refine ⟨u, w, ?_⟩
    have hx_decomp : x - x0L =
      KL *ᵥ uL + (p : ZMod (p ^ (E + 1))) • fun j ↦ ((w j).val : ZMod (p ^ (E + 1))) := by
      ext j
      have hdiv := hp_mul_divP ((x - x0L - KL *ᵥ uL) j) (hdiff_red0 j)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w]
      rw [hdiv]; simp [Pi.sub_apply]
    have hEq_big : (p : ZMod (p ^ (E + 1))) •
        (fun i ↦ ((A1 *ᵥ u + A.map redE *ᵥ w - b1) i).val : Fin R → ZMod (p ^ (E + 1))) = 0 := by
      ext i
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, Pi.zero_apply]
      rw [hhom_sub, hhom, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct,
        hhom_sum, hhom_sum]
      have hterm1 : ∑ j : Fin C, (p : ZMod (p ^ (E + 1))) * ((A1 i j * u j).val : ZMod (p ^ (E +
        1))) =
          ((A * KL) *ᵥ uL) i := by
        rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hhom_mul]
        have hA1ij : (p : ZMod (p ^ (E + 1))) * ((A1 i j).val : ZMod (p ^ (E + 1))) =
          (A * KL) i j := by
          have := congrArg (fun M : Matrix (Fin R) (Fin C) (ZMod (p ^ (E + 1))) ↦ M i j) hAK_eq
          simpa using this.symm
        have hu_j : (p : ZMod (p ^ (E + 1))) * ((u j).val : ZMod (p ^ (E + 1))) =
            (p : ZMod (p ^ (E + 1))) * uL j := (hpmul_redE (uL j)).symm
        calc (p : ZMod (p ^ (E + 1))) * ((A1 i j).val : ZMod (p ^ (E + 1))) *
              ((u j).val : ZMod (p ^ (E + 1)))
            = ((A1 i j).val : ZMod (p ^ (E + 1))) *
                ((p : ZMod (p ^ (E + 1))) * ((u j).val : ZMod (p ^ (E + 1)))) := by ring
          _ = ((A1 i j).val : ZMod (p ^ (E + 1))) * ((p : ZMod (p ^ (E + 1))) * uL j) := by
                rw [hu_j]
          _ = ((p : ZMod (p ^ (E + 1))) * ((A1 i j).val : ZMod (p ^ (E + 1)))) * uL j := by ring
          _ = (A * KL) i j * uL j := by rw [hA1ij]
      have hterm2 : ∑ j : Fin C, (p : ZMod (p ^ (E + 1))) *
            (((A.map redE) i j * w j).val : ZMod (p ^ (E + 1))) =
          (A *ᵥ ((p : ZMod (p ^ (E + 1))) • fun j ↦ ((w j).val : ZMod (p ^ (E + 1))))) i := by
        rw [Matrix.mulVec_smul, Pi.smul_apply, Matrix.mulVec, dotProduct, smul_eq_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hhom_mul, Matrix.map_apply, (hpmul_redE (A i j)).symm]
        ring
      have hterm3 : (p : ZMod (p ^ (E + 1))) * ((b1 i).val : ZMod (p ^ (E + 1))) =
          (b - A *ᵥ x0L) i := by
        have := congrFun hb_eq i
        simpa using this.symm
      rw [hterm1, hterm2, hterm3, ← Matrix.mulVec_mulVec, ← Pi.add_apply, ← Matrix.mulVec_add,
        ← hx_decomp, Matrix.mulVec_sub, hx, sub_self]
    funext i
    have h0 := congrFun hEq_big i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
    exact sub_eq_zero.mp ((hp_mul_eq_zero_iff _).mp h0)
  · rintro ⟨u, w, huw⟩
    let uL : Fin C → ZMod (p ^ (E + 1)) := fun j ↦ ((u j).val : ZMod (p ^ (E + 1)))
    let wL : Fin C → ZMod (p ^ (E + 1)) := fun j ↦ ((w j).val : ZMod (p ^ (E + 1)))
    refine ⟨x0L + KL *ᵥ uL + (p : ZMod (p ^ (E + 1))) • wL, ?_⟩
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_smul]
    funext i
    have hi := congrArg (fun z : ZMod (p ^ E) ↦
      (p : ZMod (p ^ (E + 1))) * (z.val : ZMod (p ^ (E + 1)))) (congrFun huw i)
    simp only [Pi.add_apply] at hi
    rw [hhom, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, hhom_sum, hhom_sum] at hi
    have h1 : ∑ j : Fin C, (p : ZMod (p ^ (E + 1))) * ((A1 i j * u j).val : ZMod (p ^ (E + 1))) =
        ((A * KL) *ᵥ uL) i := by
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hhom_mul]
      have hA1ij : (p : ZMod (p ^ (E + 1))) * ((A1 i j).val : ZMod (p ^ (E + 1))) =
        (A * KL) i j := by
        have := congrArg (fun M : Matrix (Fin R) (Fin C) (ZMod (p ^ (E + 1))) ↦ M i j) hAK_eq
        simpa using this.symm
      rw [hA1ij]
    have h2 : ∑ j : Fin C, (p : ZMod (p ^ (E + 1))) *
          (((A.map redE) i j * w j).val : ZMod (p ^ (E + 1))) =
        ((p : ZMod (p ^ (E + 1))) • (A *ᵥ wL)) i := by
      simp only [Pi.smul_apply, Matrix.mulVec, dotProduct, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hhom_mul, Matrix.map_apply, (hpmul_redE (A i j)).symm]
      ring
    have h3 : (p : ZMod (p ^ (E + 1))) * ((b1 i).val : ZMod (p ^ (E + 1))) = (b - A *ᵥ x0L) i := by
      have := congrFun hb_eq i
      simpa using this.symm
    rw [h1, h2, h3, Pi.sub_apply] at hi
    simp only [Pi.add_apply]
    rw [add_assoc, hi, add_sub_cancel]

end PivotAndLifting

end Papers.arxiv_0909_5313

