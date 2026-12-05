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

public import Papers.arxiv_0909_5313.MatrixInvRankNC2
public import Papers.arxiv_0909_5313.ParallelLinearAlgebra

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algebraic Prefix-Rank Cramer Identities and `O(1)` Pivot Glue Gadgets

This module provides the algebraic foundation and constant-depth truth-table gadgets used by
`CramerPivotExtractNC2` and `CramerKernelNC2`:

* Prefix-masked matrices `maskRows`, `maskCols`, `padColZero` and exact greedy-pivot rank-jump
  characterizations `rowPivotAt_iff` and `colPivotAt_iff`.
* `pivotedCramerMatrix_spec`: proves that `P̃ = E_R * A * E_C + D_free` is nonsingular and that
  `E_C * (P̃⁻¹ * (E_R * M))` simultaneously yields `cramerParticularSol A (M.col k)` for all columns
  `k`.
* `O(1)`-depth glue truth-table stages: `boolEqStage`, `boolPivotAtStage`, `boolToZModStage`, and
  `zmodKernEntryStage`.
-/

public section

namespace Papers.arxiv_0909_5313

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInSpace Matrix

/-! ### Algebraic Prefix-Rank and Block-Diagonal Cramer Identities -/

section PrefixRankAlgebra

variable {K : Type*} [Field K]

/-- Zero-masked row prefix matrix keeping rows `< k` of `A` and zeroing rows `≥ k`. -/
def maskRows {R C : ℕ} (A : Matrix (Fin R) (Fin C) K) (k : ℕ) : Matrix (Fin R) (Fin C) K :=
  fun i j ↦ if i.val < k then A i j else 0

/-- Entry formula for `maskRows`. -/
theorem maskRows_apply {R C : ℕ} (A : Matrix (Fin R) (Fin C) K) (k : ℕ) (i : Fin R) (j : Fin C) :
    maskRows A k i j = if i.val < k then A i j else 0 := by rfl

/-- Zero-masked column prefix matrix keeping columns `< k` of `A` and zeroing columns `≥ k`. -/
def maskCols {R C : ℕ} (A : Matrix (Fin R) (Fin C) K) (k : ℕ) : Matrix (Fin R) (Fin C) K :=
  fun i j ↦ if j.val < k then A i j else 0

/-- Entry formula for `maskCols`. -/
theorem maskCols_apply {R C : ℕ} (A : Matrix (Fin R) (Fin C) K) (k : ℕ) (i : Fin R) (j : Fin C) :
    maskCols A k i j = if j.val < k then A i j else 0 := by rfl

/-- Append a trailing zero column to `M : Matrix (Fin R) (Fin C) K`. -/
def padColZero {R C : ℕ} (M : Matrix (Fin R) (Fin C) K) : Matrix (Fin R) (Fin (C + 1)) K :=
  fun i j ↦ if h : j.val < C then M i ⟨j.val, h⟩ else 0

/-- Entry formula for `padColZero`. -/
theorem padColZero_apply {R C : ℕ} (M : Matrix (Fin R) (Fin C) K) (i : Fin R) (j : Fin (C + 1)) :
    padColZero M i j = if h : j.val < C then M i ⟨j.val, h⟩ else 0 := by rfl

/-- Appending a zero column does not change matrix rank. -/
theorem rank_padColZero {R C : ℕ} (M : Matrix (Fin R) (Fin C) K) :
    (padColZero M).rank = M.rank := by
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  have hsp : Submodule.span K (Set.range (padColZero M).col) =
      Submodule.span K (Set.range M.col) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro v ⟨j, rfl⟩
      by_cases hj : j.val < C
      · have hcol : (padColZero M).col j = M.col ⟨j.val, hj⟩ := by
          funext i; simp [padColZero, hj]
        rw [hcol]; exact Submodule.subset_span ⟨⟨j.val, hj⟩, rfl⟩
      · have hcol : (padColZero M).col j = 0 := by funext i; simp [padColZero, hj]
        rw [hcol]; exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro v ⟨j, rfl⟩
      have hcol : M.col j = (padColZero M).col ⟨j.val, by omega⟩ := by
        funext i; simp [padColZero, j.isLt]
      rw [hcol]; exact Submodule.subset_span ⟨⟨j.val, by omega⟩, rfl⟩
  rw [hsp]

/-- The rank of `maskRows A k` equals the number of greedy row-basis indices `< k`. -/
theorem rank_maskRows_eq_card_filter_lt {R C : ℕ} (A : Matrix (Fin R) (Fin C) K) (k : ℕ) :
    (maskRows A k).rank = ((greedyRowBasis A).filter (·.val < k)).card := by
  classical
  let Sk : Finset (Fin R) := (greedyRowBasis A).filter (·.val < k)
  have hlin : LinearIndependent K (fun i : Sk ↦ A.row i.val) := by
    have hfull := (greedyRowBasis_props A).1
    exact hfull.comp (fun i : Sk ↦ ⟨i.val, (Finset.mem_filter.mp i.2).1⟩)
      (fun a b h ↦ Subtype.ext (congrArg (fun x : greedyRowBasis A ↦ x.val) h))
  have hspan_row : ∀ i : Fin R, i.val < k →
      A.row i ∈ Submodule.span K (Set.range fun r : Sk ↦ A.row r.val) := by
    intro i
    induction hi_n : i.val using Nat.strong_induction_on generalizing i with
    | ind m ih =>
      intro hmk
      by_cases hmem : i ∈ greedyRowBasis A
      · have hSk : i ∈ Sk := Finset.mem_filter.mpr ⟨hmem, by omega⟩
        exact Submodule.subset_span ⟨⟨i, hSk⟩, rfl⟩
      · rw [mem_greedyRowBasis_iff, not_not] at hmem
        refine Submodule.span_le.mpr ?_ hmem
        rintro _ ⟨j, rfl⟩
        exact ih j.val (by omega) ⟨j.val, by omega⟩ rfl (by omega)
  have hspan_eq : Submodule.span K (Set.range (maskRows A k).row) =
      Submodule.span K (Set.range fun r : Sk ↦ A.row r.val) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      by_cases hi : i.val < k
      · have hrow : (maskRows A k).row i = A.row i := by funext j; simp [maskRows, hi]
        rw [hrow]; exact hspan_row i hi
      · have hrow : (maskRows A k).row i = 0 := by funext j; simp [maskRows, hi]
        rw [hrow]; exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      have hr : r.val.val < k := (Finset.mem_filter.mp r.2).2
      have hrow : A.row r.val = (maskRows A k).row r.val := by funext j; simp [maskRows, hr]
      dsimp only
      rw [hrow]; exact Submodule.subset_span ⟨r.val, rfl⟩
  rw [Matrix.rank_eq_finrank_span_row, hspan_eq, finrank_span_eq_card hlin, Fintype.card_coe]

/-- The rank of `maskCols A k` equals the number of greedy column-basis indices `< k`. -/
theorem rank_maskCols_eq_card_filter_lt {R C : ℕ} (A : Matrix (Fin R) (Fin C) K) (k : ℕ) :
    (maskCols A k).rank = ((greedyColBasis A).filter (·.val < k)).card := by
  have htr : (maskCols A k)ᵀ = maskRows Aᵀ k := by
    ext i j; simp [maskCols, maskRows]
  rw [← Matrix.rank_transpose (maskCols A k), htr, rank_maskRows_eq_card_filter_lt,
    greedyColBasis_eq_greedyRowBasis_transpose]

/-- For any `S : Finset (Fin m)` and `i ∈ S`, the number of elements of `S` strictly below `i`
equals the compressed index `(S.orderIsoOfFin hcard).symm ⟨i, hi⟩`. -/
theorem card_filter_lt_eq_orderIsoOfFin_symm {m r : ℕ} (S : Finset (Fin m)) (hcard : S.card = r)
    {i : Fin m} (hi : i ∈ S) :
    (S.filter (·.val < i.val)).card = ((S.orderIsoOfFin hcard).symm ⟨i, hi⟩).val := by
  let e : Fin r ≃o S := S.orderIsoOfFin hcard
  set k : Fin r := e.symm ⟨i, hi⟩
  have hek : (e k).val = i := congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
  have hbij : (S.filter (·.val < i.val)).card = (Finset.univ : Finset (Fin k.val)).card := by
    refine Finset.card_bij (fun x hx ↦ (⟨(e.symm ⟨x, (Finset.mem_filter.mp hx).1⟩).val, ?_⟩ :
        Fin k.val)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · have hlt : (⟨x, (Finset.mem_filter.mp hx).1⟩ : S) < ⟨i, hi⟩ := (Finset.mem_filter.mp hx).2
      exact e.symm.lt_iff_lt.mpr hlt
    · intro x₁ hx₁ x₂ hx₂ h
      have hv : e.symm ⟨x₁, (Finset.mem_filter.mp hx₁).1⟩ =
          e.symm ⟨x₂, (Finset.mem_filter.mp hx₂).1⟩ := Fin.ext (congrArg (Fin.val (n := k.val)) h)
      exact congrArg Subtype.val (e.symm.injective hv)
    · intro t _
      let y : S := e ⟨t.val, by omega⟩
      have hlt : y.val.val < i.val := by
        have h1 : y < e k := e.lt_iff_lt.mpr (show (⟨t.val, by omega⟩ : Fin r) < k from t.isLt)
        have h2 : y.val < (e k).val := h1
        rw [hek] at h2
        exact h2
      refine ⟨y.val, Finset.mem_filter.mpr ⟨y.2, hlt⟩, ?_⟩
      ext
      change (e.symm y).val = t.val
      simp [y]
  simpa using hbij

/-- Prefix-rank jump at `a` characterizes exact greedy row-basis position `(eR a).val = i`. -/
theorem rowPivotAt_iff {R C : ℕ} (A : Matrix (Fin R) (Fin C) K) (i a : Fin R) :
    let eR : Fin A.rank ≃ greedyRowBasis A :=
      ((greedyRowBasis A).orderIsoOfFin (greedyRowBasis_props A).2.2.1).toEquiv
    ((maskRows A i.val).rank = a.val ∧ a.val + 1 ≤ (maskRows A (i.val + 1)).rank) ↔
      ∃ ha : a.val < A.rank, (eR ⟨a.val, ha⟩).val = i := by
  intro eR
  rw [rank_maskRows_eq_card_filter_lt, rank_maskRows_eq_card_filter_lt]
  have hstep : (greedyRowBasis A).filter (·.val < i.val + 1) =
      if i ∈ greedyRowBasis A then insert i ((greedyRowBasis A).filter (·.val < i.val))
      else (greedyRowBasis A).filter (·.val < i.val) := by
    ext x
    by_cases hi : i ∈ greedyRowBasis A
    · simp only [hi, ↓reduceIte, Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro ⟨hx, hlt⟩
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with heq | hlt'
        · exact Or.inl (Fin.ext heq)
        · exact Or.inr ⟨hx, hlt'⟩
      · rintro (rfl | ⟨hx, hlt⟩)
        · exact ⟨hi, Nat.lt_succ_self _⟩
        · exact ⟨hx, by omega⟩
    · simp only [hi, ↓reduceIte, Finset.mem_filter]
      constructor
      · rintro ⟨hx, hlt⟩
        refine ⟨hx, lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) fun heq ↦ hi ?_⟩
        exact Fin.ext heq ▸ hx
      · rintro ⟨hx, hlt⟩; exact ⟨hx, by omega⟩
  have hnot : i ∉ (greedyRowBasis A).filter (·.val < i.val) := by simp
  constructor
  · rintro ⟨heq, hge⟩
    have hi : i ∈ greedyRowBasis A := by
      by_contra hni
      rw [hstep] at hge
      simp only [hni, ↓reduceIte] at hge
      omega
    have hidx := card_filter_lt_eq_orderIsoOfFin_symm (greedyRowBasis A)
      (greedyRowBasis_props A).2.2.1 hi
    set k := ((greedyRowBasis A).orderIsoOfFin (greedyRowBasis_props A).2.2.1).symm ⟨i, hi⟩
    have hka : k.val = a.val := by omega
    refine ⟨by omega, ?_⟩
    have hk_eq : (⟨a.val, by omega⟩ : Fin A.rank) = k := Fin.ext hka.symm
    rw [hk_eq]
    exact congrArg Subtype.val (eR.apply_symm_apply ⟨i, hi⟩)
  · rintro ⟨ha, hEi⟩
    have hi : i ∈ greedyRowBasis A := hEi ▸ (eR ⟨a.val, ha⟩).2
    have hidx := card_filter_lt_eq_orderIsoOfFin_symm (greedyRowBasis A)
      (greedyRowBasis_props A).2.2.1 hi
    have hsym : ((greedyRowBasis A).orderIsoOfFin (greedyRowBasis_props A).2.2.1).symm ⟨i, hi⟩ =
        ⟨a.val, ha⟩ := by
      apply eR.injective
      change eR (eR.symm ⟨i, hi⟩) = eR ⟨a.val, ha⟩
      rw [eR.apply_symm_apply]
      exact Subtype.ext hEi.symm
    rw [hsym] at hidx
    rw [hstep]
    simp only [hi, ↓reduceIte, Finset.card_insert_of_notMem hnot, hidx]
    exact ⟨trivial, le_rfl⟩

/-- Prefix-rank jump at `a` characterizes exact greedy column-basis position `(eC a).val = j`. -/
theorem colPivotAt_iff {R C : ℕ} (A : Matrix (Fin R) (Fin C) K) (j : Fin C) (a : Fin R) :
    let hcardC : (greedyColBasis A).card = A.rank := by
      rw [greedyColBasis_eq_greedyRowBasis_transpose]
      have h := (greedyRowBasis_props Aᵀ).2.2.1
      rwa [Matrix.rank_transpose] at h
    let eC : Fin A.rank ≃ greedyColBasis A := ((greedyColBasis A).orderIsoOfFin hcardC).toEquiv
    ((maskCols A j.val).rank = a.val ∧ a.val + 1 ≤ (maskCols A (j.val + 1)).rank) ↔
      ∃ ha : a.val < A.rank, (eC ⟨a.val, ha⟩).val = j := by
  intro hcardC eC
  rw [rank_maskCols_eq_card_filter_lt, rank_maskCols_eq_card_filter_lt]
  have hstep : (greedyColBasis A).filter (·.val < j.val + 1) =
      if j ∈ greedyColBasis A then insert j ((greedyColBasis A).filter (·.val < j.val))
      else (greedyColBasis A).filter (·.val < j.val) := by
    ext x
    by_cases hj : j ∈ greedyColBasis A
    · simp only [hj, ↓reduceIte, Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro ⟨hx, hlt⟩
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with heq | hlt'
        · exact Or.inl (Fin.ext heq)
        · exact Or.inr ⟨hx, hlt'⟩
      · rintro (rfl | ⟨hx, hlt⟩)
        · exact ⟨hj, Nat.lt_succ_self _⟩
        · exact ⟨hx, by omega⟩
    · simp only [hj, ↓reduceIte, Finset.mem_filter]
      constructor
      · rintro ⟨hx, hlt⟩
        refine ⟨hx, lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) fun heq ↦ hj ?_⟩
        exact Fin.ext heq ▸ hx
      · rintro ⟨hx, hlt⟩; exact ⟨hx, by omega⟩
  have hnot : j ∉ (greedyColBasis A).filter (·.val < j.val) := by simp
  constructor
  · rintro ⟨heq, hge⟩
    have hj : j ∈ greedyColBasis A := by
      by_contra hnj
      rw [hstep] at hge
      simp only [hnj, ↓reduceIte] at hge
      omega
    have hidx := card_filter_lt_eq_orderIsoOfFin_symm (greedyColBasis A) hcardC hj
    set k := ((greedyColBasis A).orderIsoOfFin hcardC).symm ⟨j, hj⟩
    have hka : k.val = a.val := by omega
    refine ⟨by omega, ?_⟩
    have hk_eq : (⟨a.val, by omega⟩ : Fin A.rank) = k := Fin.ext hka.symm
    rw [hk_eq]
    exact congrArg Subtype.val (eC.apply_symm_apply ⟨j, hj⟩)
  · rintro ⟨ha, hEj⟩
    have hj : j ∈ greedyColBasis A := hEj ▸ (eC ⟨a.val, ha⟩).2
    have hidx := card_filter_lt_eq_orderIsoOfFin_symm (greedyColBasis A) hcardC hj
    have hsym : ((greedyColBasis A).orderIsoOfFin hcardC).symm ⟨j, hj⟩ = ⟨a.val, ha⟩ := by
      apply eC.injective
      change eC (eC.symm ⟨j, hj⟩) = eC ⟨a.val, ha⟩
      rw [eC.apply_symm_apply]
      exact Subtype.ext hEj.symm
    rw [hsym] at hidx
    rw [hstep]
    simp only [hj, ↓reduceIte, Finset.card_insert_of_notMem hnot, hidx]
    exact ⟨trivial, le_rfl⟩

/-- **Block-diagonal Cramer master identity**: let `ER`, `EC`, `Dfree` be the greedy-pivot selector
matrices for `A : Matrix (Fin R) (Fin C) K`, and `Ptilde := ER * A * EC + Dfree`. Then
`Ptilde.det ≠ 0`, and for ANY right-hand-side matrix `M : Matrix (Fin R) (Fin Kcols) K`,
`EC * (((Ptilde.det)⁻¹ • Ptilde.adjugate) * (ER * M))` has `(j, k)` entry equal to
`cramerParticularSol A (M.col k) j`. -/
theorem pivotedCramerMatrix_spec {R C Kcols : ℕ} (A : Matrix (Fin R) (Fin C) K)
    (M : Matrix (Fin R) (Fin Kcols) K) :
    let hcardC : (greedyColBasis A).card = A.rank := by
      rw [greedyColBasis_eq_greedyRowBasis_transpose]
      have h := (greedyRowBasis_props Aᵀ).2.2.1
      rwa [Matrix.rank_transpose] at h
    let eR : Fin A.rank ≃ greedyRowBasis A :=
      ((greedyRowBasis A).orderIsoOfFin (greedyRowBasis_props A).2.2.1).toEquiv
    let eC : Fin A.rank ≃ greedyColBasis A := ((greedyColBasis A).orderIsoOfFin hcardC).toEquiv
    let ER : Matrix (Fin R) (Fin R) K := fun a i ↦
      if ha : a.val < A.rank then if (eR ⟨a.val, ha⟩).val = i then 1 else 0 else 0
    let EC : Matrix (Fin C) (Fin R) K := fun j a ↦
      if ha : a.val < A.rank then if (eC ⟨a.val, ha⟩).val = j then 1 else 0 else 0
    let Dfree : Matrix (Fin R) (Fin R) K := fun a b ↦
      if a = b ∧ A.rank ≤ a.val then 1 else 0
    let Ptilde : Matrix (Fin R) (Fin R) K := ER * A * EC + Dfree
    Ptilde.det ≠ 0 ∧
      ∀ (j : Fin C) (k : Fin Kcols),
        (EC * (((Ptilde.det)⁻¹ • Ptilde.adjugate) * (ER * M))) j k =
          cramerParticularSol A (M.col k) j := by
  classical
  intro hcardC eR eC ER EC Dfree Ptilde
  let P : Matrix (Fin A.rank) (Fin A.rank) K :=
    A.submatrix (fun i ↦ (eR i).val) (fun j ↦ (eC j).val)
  have hP_det : P.det ≠ 0 := det_pivotSubmatrix_ne_zero A
  let Pinv : Matrix (Fin A.rank) (Fin A.rank) K := (P.det)⁻¹ • P.adjugate
  have hP_mul_inv : P * Pinv = 1 := by
    dsimp only [Pinv]
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hP_det, one_smul]
  -- Entry formula for `ER * X`.
  have hER_mul : ∀ {S : ℕ} (X : Matrix (Fin R) (Fin S) K) (a : Fin R) (s : Fin S),
      (ER * X) a s = if ha : a.val < A.rank then X (eR ⟨a.val, ha⟩).val s else 0 := by
    intro S X a s
    rw [Matrix.mul_apply]
    by_cases ha : a.val < A.rank
    · simp only [ha, ↓reduceDIte]
      rw [Finset.sum_eq_single (eR ⟨a.val, ha⟩).val]
      · simp [ER, ha]
      · intro i _ hne; simp [ER, ha, hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [ha, ↓reduceDIte]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [ER, ha]
  -- Entry formula for `Ptilde`.
  have hPtilde_apply (a b : Fin R) :
      Ptilde a b =
        if ha : a.val < A.rank then
          if hb : b.val < A.rank then P ⟨a.val, ha⟩ ⟨b.val, hb⟩ else 0
        else if a = b then 1 else 0 := by
    dsimp only [Ptilde]
    rw [Matrix.add_apply, Matrix.mul_apply]
    by_cases ha : a.val < A.rank
    · simp only [ha, ↓reduceDIte]
      have hD0 : Dfree a b = 0 := by dsimp only [Dfree]; simp [show ¬(A.rank ≤ a.val) by omega]
      rw [hD0, add_zero]
      by_cases hb : b.val < A.rank
      · simp only [hb, ↓reduceDIte]
        rw [Finset.sum_eq_single (eC ⟨b.val, hb⟩).val]
        · rw [hER_mul]; simp [ha, EC, hb, P]
        · intro j _ hne; simp [EC, hb, hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hb, ↓reduceDIte]
        exact Finset.sum_eq_zero fun j _ ↦ by simp [EC, hb]
    · simp only [ha, ↓reduceDIte]
      have hM0 : ∑ j : Fin C, (ER * A) a j * EC j b = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [hER_mul]; simp [ha]
      rw [hM0, zero_add]
      dsimp only [Dfree]
      simp [show A.rank ≤ a.val by omega]
  -- Explicit block-diagonal inverse `Q`.
  let Q : Matrix (Fin R) (Fin R) K := fun a b ↦
    if ha : a.val < A.rank then
      if hb : b.val < A.rank then Pinv ⟨a.val, ha⟩ ⟨b.val, hb⟩ else 0
    else if a = b then 1 else 0
  have hPQ : Ptilde * Q = 1 := by
    ext a b
    rw [Matrix.mul_apply]
    by_cases ha : a.val < A.rank
    · by_cases hb : b.val < A.rank
      · have hsum : ∑ c : Fin R, Ptilde a c * Q c b =
            ∑ c : Fin A.rank, P ⟨a.val, ha⟩ c * Pinv c ⟨b.val, hb⟩ := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : Fin R ↦ c.val < A.rank)]
          have hnot : ∑ c ∈ Finset.univ.filter (fun c : Fin R ↦ ¬c.val < A.rank),
              Ptilde a c * Q c b = 0 :=
            Finset.sum_eq_zero fun c hc ↦ by
              rw [hPtilde_apply]; simp [ha, (Finset.mem_filter.mp hc).2]
          rw [hnot, add_zero]
          refine Finset.sum_bij (fun (c : Fin R) hc ↦ (⟨c.val, (Finset.mem_filter.mp hc).2⟩ :
              Fin A.rank))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun c₁ _ c₂ _ h ↦ Fin.ext (congrArg (Fin.val (n := A.rank)) h))
            (fun c _ ↦ ⟨⟨c.val, by have := Matrix.rank_le_height A; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.isLt⟩, Fin.ext rfl⟩)
            fun c hc ↦ ?_
          have hclt : c.val < A.rank := (Finset.mem_filter.mp hc).2
          rw [hPtilde_apply]
          simp [ha, hclt, hb, Q]
        rw [hsum]
        have h1 := congrArg (fun X : Matrix (Fin A.rank) (Fin A.rank) K ↦
          X ⟨a.val, ha⟩ ⟨b.val, hb⟩) hP_mul_inv
        rw [Matrix.mul_apply] at h1
        rw [h1]
        by_cases hab : a = b
        · subst hab; simp [Matrix.one_apply_eq]
        · have hne : (⟨a.val, ha⟩ : Fin A.rank) ≠ ⟨b.val, hb⟩ := fun h ↦
            hab (Fin.ext (congrArg (Fin.val (n := A.rank)) h))
          simp [Matrix.one_apply_ne hab, Matrix.one_apply_ne hne]
      · have hne : a ≠ b := fun h ↦ hb (h ▸ ha)
        rw [Matrix.one_apply_ne hne]
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        rw [hPtilde_apply]
        by_cases hc : c.val < A.rank
        · simp [ha, hc, hb, Q]
        · simp [ha, hc]
    · rw [Finset.sum_eq_single a]
      · rw [hPtilde_apply]
        simp only [ha, ↓reduceDIte, ↓reduceIte, one_mul, Q]
        by_cases hab : a = b
        · subst hab; simp [Matrix.one_apply_eq]
        · simp [Matrix.one_apply_ne hab, hab]
      · intro c _ hca
        rw [hPtilde_apply]; simp [ha, hca.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hPtilde_det : Ptilde.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hPQ
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hQ_eq : (Ptilde.det)⁻¹ • Ptilde.adjugate = Q := by
    calc (Ptilde.det)⁻¹ • Ptilde.adjugate
        = ((Ptilde.det)⁻¹ • Ptilde.adjugate) * 1 := (Matrix.mul_one _).symm
      _ = ((Ptilde.det)⁻¹ • Ptilde.adjugate) * (Ptilde * Q) := by rw [hPQ]
      _ = (((Ptilde.det)⁻¹ • Ptilde.adjugate) * Ptilde) * Q := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * Q := by
          rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hPtilde_det,
            one_smul]
      _ = Q := Matrix.one_mul Q
  refine ⟨hPtilde_det, fun j k ↦ ?_⟩
  rw [hQ_eq, cramerParticularSol_apply]
  have hQER (a : Fin R) :
      (Q * (ER * M)) a k =
        if ha : a.val < A.rank then
          ((P.det)⁻¹ • (P.adjugate *ᵥ fun t ↦ M (eR t).val k)) ⟨a.val, ha⟩
        else 0 := by
    rw [Matrix.mul_apply]
    by_cases ha : a.val < A.rank
    · simp only [ha, ↓reduceDIte]
      have hsum : ∑ c : Fin R, Q a c * (ER * M) c k =
          ∑ c : Fin A.rank, Pinv ⟨a.val, ha⟩ c * M (eR c).val k := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : Fin R ↦ c.val < A.rank)]
        have hnot : ∑ c ∈ Finset.univ.filter (fun c : Fin R ↦ ¬c.val < A.rank),
            Q a c * (ER * M) c k = 0 :=
          Finset.sum_eq_zero fun c hc ↦ by
            rw [hER_mul]; simp [(Finset.mem_filter.mp hc).2]
        rw [hnot, add_zero]
        refine Finset.sum_bij (fun (c : Fin R) hc ↦ (⟨c.val, (Finset.mem_filter.mp hc).2⟩ :
            Fin A.rank))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun c₁ _ c₂ _ h ↦ Fin.ext (congrArg (Fin.val (n := A.rank)) h))
          (fun c _ ↦ ⟨⟨c.val, by have := Matrix.rank_le_height A; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.isLt⟩, Fin.ext rfl⟩)
          fun c hc ↦ ?_
        have hclt : c.val < A.rank := (Finset.mem_filter.mp hc).2
        rw [hER_mul]; simp [ha, hclt, Q]
      rw [hsum]
      change (Pinv *ᵥ fun t ↦ M (eR t).val k) ⟨a.val, ha⟩ = _
      dsimp only [Pinv]
      rw [Matrix.smul_mulVec]
    · simp only [ha, ↓reduceDIte]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      rw [hER_mul]
      by_cases hc : c.val < A.rank
      · have hne : a ≠ c := fun h ↦ ha (h ▸ hc)
        simp [ha, hne, Q]
      · simp [hc]
  rw [Matrix.mul_apply]
  by_cases hj : j ∈ greedyColBasis A
  · simp only [hj, ↓reduceDIte]
    set idx : Fin A.rank := eC.symm ⟨j, hj⟩
    have hidxR : idx.val < R := by
      have := Matrix.rank_le_height A; omega
    rw [Finset.sum_eq_single ⟨idx.val, hidxR⟩]
    · have heC_idx : (eC idx).val = j := congrArg Subtype.val (eC.apply_symm_apply ⟨j, hj⟩)
      rw [hQER]
      simp only [EC, idx.isLt, ↓reduceDIte, heC_idx, ↓reduceIte, one_mul, Fin.eta]
      rfl
    · intro a _ hne
      by_cases ha : a.val < A.rank
      · have hneC : (eC ⟨a.val, ha⟩).val ≠ j := by
          intro heq
          apply hne
          apply Fin.ext
          have hsub : eC ⟨a.val, ha⟩ = ⟨j, hj⟩ := Subtype.ext heq
          have hsym := congrArg eC.symm hsub
          rw [Equiv.symm_apply_apply] at hsym
          exact congrArg (Fin.val (n := A.rank)) hsym
        simp [EC, ha, hneC]
      · simp [EC, ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hj, ↓reduceDIte]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases ha : a.val < A.rank
    · have hneC : (eC ⟨a.val, ha⟩).val ≠ j := fun h ↦ hj (h ▸ (eC ⟨a.val, ha⟩).2)
      simp [EC, ha, hneC]
    · simp [EC, ha]

end PrefixRankAlgebra

/-! ### `O(1)` Boolean/Field Glue Truth Tables -/

section GlueTruthTables

/-- 2-bit Boolean equality truth-table stage `v 0 == v 1`. -/
def boolEqStage : StageSpec :=
  StageSpec.ofTruthTable (wIn := 2) (wOut := 1) fun v _ ↦ v ⟨0, by omega⟩ == v ⟨1, by omega⟩

/-- Input width of `boolEqStage`. -/
theorem inLen_boolEqStage : boolEqStage.inLen = fun _ ↦ 2 := StageSpec.inLen_ofTruthTable _

/-- Output width of `boolEqStage`. -/
theorem outLen_boolEqStage : boolEqStage.outLen = fun _ ↦ 1 := StageSpec.outLen_ofTruthTable _

/-- Constant depth of `boolEqStage`. -/
theorem depthBound_boolEqStage : ∃ C : ℕ, ∀ n, boolEqStage.depthBound n = C :=
  StageSpec.depthBound_ofTruthTable _

/-- Evaluation of `boolEqStage`. -/
theorem eval_boolEqStage (n : ℕ) (x : ℕ → Bool) :
    boolEqStage.eval n x 0 = (x 0 == x 1) := by
  unfold boolEqStage; rw [StageSpec.eval_ofTruthTable _ n x (by omega)]

/-- 3-bit pivot-jump indicator `(a, b, c) ↦ a && !b && c`. -/
def boolPivotAtStage : StageSpec :=
  StageSpec.ofTruthTable (wIn := 3) (wOut := 1) fun v _ ↦
    v ⟨0, by omega⟩ && !v ⟨1, by omega⟩ && v ⟨2, by omega⟩

/-- Input width of `boolPivotAtStage`. -/
theorem inLen_boolPivotAtStage : boolPivotAtStage.inLen = fun _ ↦ 3 :=
  StageSpec.inLen_ofTruthTable _

/-- Output width of `boolPivotAtStage`. -/
theorem outLen_boolPivotAtStage : boolPivotAtStage.outLen = fun _ ↦ 1 :=
  StageSpec.outLen_ofTruthTable _

/-- Constant depth of `boolPivotAtStage`. -/
theorem depthBound_boolPivotAtStage : ∃ C : ℕ, ∀ n, boolPivotAtStage.depthBound n = C :=
  StageSpec.depthBound_ofTruthTable _

/-- Evaluation of `boolPivotAtStage`. -/
theorem eval_boolPivotAtStage (n : ℕ) (x : ℕ → Bool) :
    boolPivotAtStage.eval n x 0 = (x 0 && !x 1 && x 2) := by
  unfold boolPivotAtStage; rw [StageSpec.eval_ofTruthTable _ n x (by omega)]

/-- 1-bit to `ZMod p` indicator `b ↦ if b then (1 : ZMod p) else 0`. -/
def boolToZModStage (p : ℕ) : StageSpec :=
  StageSpec.ofTruthTable (wIn := 1) (wOut := zmodWidth p) fun v j ↦
    zmodToBits p (if v ⟨0, by omega⟩ then (1 : ZMod p) else 0) j.val

/-- Input width of `boolToZModStage`. -/
theorem inLen_boolToZModStage (p : ℕ) : (boolToZModStage p).inLen = fun _ ↦ 1 :=
  StageSpec.inLen_ofTruthTable _

/-- Output width of `boolToZModStage`. -/
theorem outLen_boolToZModStage (p : ℕ) : (boolToZModStage p).outLen = fun _ ↦ zmodWidth p :=
  StageSpec.outLen_ofTruthTable _

/-- Constant depth of `boolToZModStage`. -/
theorem depthBound_boolToZModStage (p : ℕ) : ∃ C : ℕ, ∀ n, (boolToZModStage p).depthBound n = C :=
  StageSpec.depthBound_ofTruthTable _

/-- Evaluation of `boolToZModStage`. -/
theorem eval_boolToZModStage (p : ℕ) (n : ℕ) (x : ℕ → Bool) {b : ℕ} (hb : b < zmodWidth p) :
    (boolToZModStage p).eval n x b = zmodToBits p (if x 0 then (1 : ZMod p) else 0) b := by
  unfold boolToZModStage; rw [StageSpec.eval_ofTruthTable _ n x hb]

/-- Kernel-matrix entry truth table `(isPiv, isDiag, x) ↦ if isPiv then 0 else (if isDiag then 1
else 0) - x` over `ZMod p`. -/
def zmodKernEntryStage (p : ℕ) : StageSpec :=
  StageSpec.ofTruthTable (wIn := 2 + zmodWidth p) (wOut := zmodWidth p) fun v j ↦
    let isPiv := v ⟨0, by omega⟩
    let isDiag := v ⟨1, by omega⟩
    let x := bitsToZMod p (fun i ↦ if h : i < zmodWidth p then v ⟨2 + i, by omega⟩ else false)
    zmodToBits p (if isPiv then (0 : ZMod p) else (if isDiag then 1 else 0) - x) j.val

/-- Input width of `zmodKernEntryStage`. -/
theorem inLen_zmodKernEntryStage (p : ℕ) :
    (zmodKernEntryStage p).inLen = fun _ ↦ 2 + zmodWidth p := StageSpec.inLen_ofTruthTable _

/-- Output width of `zmodKernEntryStage`. -/
theorem outLen_zmodKernEntryStage (p : ℕ) :
    (zmodKernEntryStage p).outLen = fun _ ↦ zmodWidth p := StageSpec.outLen_ofTruthTable _

/-- Constant depth of `zmodKernEntryStage`. -/
theorem depthBound_zmodKernEntryStage (p : ℕ) :
    ∃ C : ℕ, ∀ n, (zmodKernEntryStage p).depthBound n = C := StageSpec.depthBound_ofTruthTable _

/-- Evaluation of `zmodKernEntryStage`. -/
theorem eval_zmodKernEntryStage {p : ℕ} [NeZero p] (n : ℕ) (x : ℕ → Bool)
    (isPiv isDiag : Bool) (z : ZMod p)
    (h0 : x 0 = isPiv) (h1 : x 1 = isDiag)
    (hz : ∀ i < zmodWidth p, x (2 + i) = zmodToBits p z i) {b : ℕ} (hb : b < zmodWidth p) :
    (zmodKernEntryStage p).eval n x b =
      zmodToBits p (if isPiv then (0 : ZMod p) else (if isDiag then 1 else 0) - z) b := by
  unfold zmodKernEntryStage
  rw [StageSpec.eval_ofTruthTable _ n x hb]
  dsimp only
  have hz' : bitsToZMod p (fun i ↦ if h : i < zmodWidth p then x (2 + i) else false) = z := by
    rw [bitsToZMod_congr p (x₂ := zmodToBits p z) (fun i hi ↦ by simp [hi, hz i hi]),
      bitsToZMod_zmodToBits]
  rw [h0, h1, hz']

end GlueTruthTables

end Papers.arxiv_0909_5313
