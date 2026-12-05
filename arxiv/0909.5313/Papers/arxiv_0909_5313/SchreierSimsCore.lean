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

public import Papers.arxiv_0909_5313.AbelianPermAlgebra

import Mathlib.Data.List.Perm.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algebraic Core of the Schreier–Sims Sifting Table Algorithm

This module defines a pure-functional Sims table algorithm on list-encoded permutations of `Fin m`
and proves its complete group-theoretic correctness (stabilizer chain, subgroup order, and
membership testing), backing Theorem `schreier-sims` (`Arvind.tex:329-341`) in `SchreierSims.lean`.

## Main definitions
* `permId`, `permMulList`, `permInvList`, `permConjList`, `ordList`: explicit list-level
  permutation arithmetic and domain-reordering permutation moving a subset `Δ` to a prefix.
* `initSimsTable`, `siftStep`, `siftWithSlot`, `siftInsert`, `tableElems`, `closeOnce`,
  `buildSimsTable`, `tableOrder`, `tableTailGens`: fixed-size `m × m` Sims table construction and
  queries.
* `IsValidSimsTable`, `simsRow`, `simsProd`: subgroup invariant and transversal-product chain.

## Main results
* `permSubgroupOfGens_tableTailGens`: rows `≥ k` of `buildSimsTable m gens` generate the pointwise
  stabilizer of `{0, …, k - 1}` in `permSubgroupOfGens m gens`.
* `tableOrder_buildSimsTable`: `tableOrder m (buildSimsTable m gens)` equals
  `Nat.card (permSubgroupOfGens m gens)`.
* `siftWithSlot_buildSimsTable_isNone`: `siftWithSlot` decides membership in
  `permSubgroupOfGens m gens`.
-/

public section

namespace Papers.arxiv_0909_5313

/-! ### List-Level Permutation Arithmetic and Domain Reordering -/

section PermListOps

/-- Identity permutation list `[0, 1, …, m - 1]`. -/
@[expose] def permId (m : ℕ) : List ℕ :=
  List.range m

/-- Composition `(σ * τ)(i) = σ(τ(i))` on permutation lists of `Fin m`. -/
@[expose] def permMulList (m : ℕ) (σ τ : List ℕ) : List ℕ :=
  (List.range m).map fun i ↦ σ.getD (τ.getD i 0) 0

/-- Inverse permutation list of `σ` on `Fin m`. -/
@[expose] def permInvList (m : ℕ) (σ : List ℕ) : List ℕ :=
  (List.range m).map fun y ↦ ((List.range m).find? fun x ↦ σ.getD x 0 == y).getD 0

/-- Conjugate `π * σ * π⁻¹` on permutation lists of `Fin m`. -/
@[expose] def permConjList (m : ℕ) (π σ : List ℕ) : List ℕ :=
  permMulList m (permMulList m π σ) (permInvList m π)

/-- Reordering permutation list placing elements of `delta ∩ {0, …, m - 1}` first. -/
@[expose] def ordList (m : ℕ) (delta : List ℕ) : List ℕ :=
  (List.range m).filter (fun x ↦ delta.any fun d ↦ d == x) ++
    (List.range m).filter (fun x ↦ !(delta.any fun d ↦ d == x))

/-- `permId m` is a valid permutation list of `Fin m`. -/
theorem isPermList_permId (m : ℕ) : IsPermList m (permId m) := by
  rw [isPermList_iff]
  refine ⟨by simp [permId], fun i hi ↦ ?_, fun i hi j hj hij ↦ ?_⟩
  · simp [permId, List.getD_eq_getElem?_getD, hi]
  · simpa [permId, List.getD_eq_getElem?_getD, hi, hj] using hij

/-- `permOfList m (permId m)` is the identity permutation `1`. -/
theorem permOfList_permId (m : ℕ) : permOfList m (permId m) = 1 := by
  ext i
  rw [permOfList_apply_val (isPermList_permId m)]
  simp [permId, List.getD_eq_getElem?_getD, i.isLt]

/-- `permMulList m σ τ` is a valid permutation list when `σ` and `τ` are. -/
theorem isPermList_permMulList {m : ℕ} {σ τ : List ℕ}
    (hσ : IsPermList m σ) (hτ : IsPermList m τ) :
    IsPermList m (permMulList m σ τ) := by
  rw [isPermList_iff] at hσ hτ ⊢
  refine ⟨by simp [permMulList], fun i hi ↦ ?_, fun i hi j hj hij ↦ ?_⟩
  · simp only [permMulList, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hi, Option.map_some, Option.getD_some]
    exact hσ.2.1 _ (hτ.2.1 i hi)
  · simp only [permMulList, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hi, List.getElem?_range hj, Option.map_some, Option.getD_some] at hij
    have h1 := hσ.2.2 _ (hτ.2.1 i hi) _ (hτ.2.1 j hj) hij
    exact hτ.2.2 i hi j hj h1

/-- `permOfList` sends `permMulList` to group multiplication. -/
theorem permOfList_permMulList {m : ℕ} {σ τ : List ℕ}
    (hσ : IsPermList m σ) (hτ : IsPermList m τ) :
    permOfList m (permMulList m σ τ) = permOfList m σ * permOfList m τ := by
  ext i
  rw [permOfList_apply_val (isPermList_permMulList hσ hτ), Equiv.Perm.mul_apply,
    permOfList_apply_val hσ, permOfList_apply_val hτ]
  simp [permMulList, List.getD_eq_getElem?_getD, i.isLt]

private theorem find_perm_eq_symm {m : ℕ} {σ : List ℕ} (hσ : IsPermList m σ) (y : Fin m) :
    ((List.range m).find? fun x ↦ σ.getD x 0 == y.val) = some ((permOfList m σ)⁻¹ y).val := by
  set x₀ : Fin m := (permOfList m σ)⁻¹ y
  have hx₀ : σ.getD x₀.val 0 = y.val := by
    have := permOfList_apply_val hσ x₀
    simpa [x₀] using this.symm
  cases hf : (List.range m).find? (fun x ↦ σ.getD x 0 == y.val) with
  | none =>
    have hnone := List.find?_eq_none.mp hf x₀.val (List.mem_range.mpr x₀.isLt)
    rw [hx₀] at hnone
    simp at hnone
  | some x =>
    have hmem := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have hsat : σ.getD x 0 = y.val := by
      simpa using List.find?_some hf
    congr 1
    exact (isPermList_iff.mp hσ).2.2 x hmem x₀.val x₀.isLt (hsat.trans hx₀.symm)

/-- `permInvList m σ` is a valid permutation list when `σ` is. -/
theorem isPermList_permInvList {m : ℕ} {σ : List ℕ} (hσ : IsPermList m σ) :
    IsPermList m (permInvList m σ) := by
  rw [isPermList_iff]
  refine ⟨by simp [permInvList], fun i hi ↦ ?_, fun i hi j hj hij ↦ ?_⟩
  · simp only [permInvList]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
      Option.getD_some, find_perm_eq_symm hσ ⟨i, hi⟩]
    exact ((permOfList m σ)⁻¹ ⟨i, hi⟩).isLt
  · simp only [permInvList] at hij
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_map, List.getElem?_range hi, List.getElem?_range hj, Option.map_some,
      Option.map_some, Option.getD_some, Option.getD_some, find_perm_eq_symm hσ ⟨i, hi⟩,
      find_perm_eq_symm hσ ⟨j, hj⟩] at hij
    have heq : (permOfList m σ)⁻¹ ⟨i, hi⟩ = (permOfList m σ)⁻¹ ⟨j, hj⟩ := Fin.ext hij
    exact congrArg Fin.val ((permOfList m σ)⁻¹.injective heq)

/-- `permOfList` sends `permInvList` to group inverse. -/
theorem permOfList_permInvList {m : ℕ} {σ : List ℕ} (hσ : IsPermList m σ) :
    permOfList m (permInvList m σ) = (permOfList m σ)⁻¹ := by
  ext y
  rw [permOfList_apply_val (isPermList_permInvList hσ)]
  simp only [permInvList]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range y.isLt, Option.map_some,
    Option.getD_some, find_perm_eq_symm hσ y]
  rfl

/-- `permConjList m π σ` is a valid permutation list when `π` and `σ` are. -/
theorem isPermList_permConjList {m : ℕ} {π σ : List ℕ}
    (hπ : IsPermList m π) (hσ : IsPermList m σ) :
    IsPermList m (permConjList m π σ) :=
  isPermList_permMulList (isPermList_permMulList hπ hσ) (isPermList_permInvList hπ)

/-- `permOfList` sends `permConjList` to group conjugation `π * σ * π⁻¹`. -/
theorem permOfList_permConjList {m : ℕ} {π σ : List ℕ}
    (hπ : IsPermList m π) (hσ : IsPermList m σ) :
    permOfList m (permConjList m π σ) =
      permOfList m π * permOfList m σ * (permOfList m π)⁻¹ := by
  unfold permConjList
  rw [permOfList_permMulList (isPermList_permMulList hπ hσ) (isPermList_permInvList hπ),
    permOfList_permMulList hπ hσ, permOfList_permInvList hπ]

/-- `ordList m delta` is always a valid permutation list of `Fin m`. -/
theorem isPermList_ordList (m : ℕ) (delta : List ℕ) :
    IsPermList m (ordList m delta) := by
  let p : ℕ → Bool := fun x ↦ delta.any fun d ↦ d == x
  have hperm : List.Perm (ordList m delta) (List.range m) := by
    unfold ordList
    have hpart : ∀ l : List ℕ, List.Perm (l.filter p ++ l.filter fun x ↦ !p x) l := by
      intro l
      induction l with
      | nil => simp
      | cons a tl ih =>
        cases hpa : p a with
        | true => simpa [hpa] using ih.cons a
        | false =>
          simpa [hpa] using List.perm_middle.trans (ih.cons a)
    exact hpart (List.range m)
  have hlen : (ordList m delta).length = m := by
    rw [hperm.length_eq, List.length_range]
  have hnodup : (ordList m delta).Nodup := hperm.nodup_iff.mpr List.nodup_range
  rw [isPermList_iff]
  refine ⟨hlen, fun i hi ↦ ?_, fun i hi j hj hij ↦ ?_⟩
  · have hmem : (ordList m delta)[i]'(hlen.symm ▸ hi) ∈ List.range m :=
      hperm.subset (List.getElem_mem _)
    simpa [List.getD_eq_getElem?_getD, hlen, hi] using List.mem_range.mp hmem
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen.symm ▸ hi),
      List.getElem?_eq_getElem (hlen.symm ▸ hj), Option.getD_some] at hij
    exact (List.Nodup.getElem_inj_iff hnodup).mp hij

/-- The inverse of `ordList m delta` maps elements of `delta` onto the prefix `{0, …, k - 1}` where
`k = ((List.range m).filter (fun x ↦ delta.any (· == x))).length`. -/
theorem ordList_inv_lt_iff (m : ℕ) (delta : List ℕ) (i : Fin m) :
    (permOfList m (permInvList m (ordList m delta)) i).val <
        ((List.range m).filter fun x ↦ delta.any fun d ↦ d == x).length ↔
      i.val ∈ delta := by
  set p : ℕ → Bool := fun x ↦ delta.any fun d ↦ d == x
  set L1 := (List.range m).filter p
  set L2 := (List.range m).filter fun x ↦ !p x
  set σ := permOfList m (ordList m delta)
  set j : Fin m := σ⁻¹ i
  have hlen_ord : (ordList m delta).length = m := isPermList_length (isPermList_ordList m delta)
  have hinv : permOfList m (permInvList m (ordList m delta)) i = j := by
    rw [permOfList_permInvList (isPermList_ordList m delta)]
  rw [hinv]
  have hord_get : (ordList m delta)[j.val]'(hlen_ord.symm ▸ j.isLt) = i.val := by
    have hval := permOfList_apply_val (isPermList_ordList m delta) j
    have hσj : σ j = i := σ.apply_symm_apply i
    rw [show permOfList m (ordList m delta) j = i from hσj] at hval
    simpa [List.getD_eq_getElem?_getD, hlen_ord, j.isLt] using hval.symm
  have hp_iff : p i.val = true ↔ i.val ∈ delta := by
    simp only [p, List.any_eq_true, beq_iff_eq]
    exact ⟨fun ⟨d, hd, hdi⟩ ↦ hdi ▸ hd, fun hi ↦ ⟨i.val, hi, rfl⟩⟩
  rw [← hp_iff]
  constructor
  · intro hj_lt
    have hmem : (L1 ++ L2)[j.val]'(by
        change j.val < (ordList m delta).length; rw [hlen_ord]; exact j.isLt) ∈ L1 := by
      rw [List.getElem_append_left hj_lt]
      exact List.getElem_mem _
    have hi_mem : i.val ∈ L1 := by
      have : (L1 ++ L2)[j.val]'(by
          change j.val < (ordList m delta).length; rw [hlen_ord]; exact j.isLt) = i.val :=
        hord_get
      rwa [this] at hmem
    exact (List.mem_filter.mp hi_mem).2
  · intro hpi
    by_contra hnot
    have hj_ge : L1.length ≤ j.val := Nat.le_of_not_lt hnot
    have hmem : (L1 ++ L2)[j.val]'(by
        change j.val < (ordList m delta).length; rw [hlen_ord]; exact j.isLt) ∈ L2 := by
      rw [List.getElem_append_right hj_ge]
      exact List.getElem_mem _
    have hi_mem : i.val ∈ L2 := by
      have : (L1 ++ L2)[j.val]'(by
          change j.val < (ordList m delta).length; rw [hlen_ord]; exact j.isLt) = i.val :=
        hord_get
      rwa [this] at hmem
    have hfalse := (List.mem_filter.mp hi_mem).2
    simp [hpi] at hfalse

end PermListOps

/-! ### Fixed-Size Sims Table Definitions -/

section SimsTableDefs

/-- Initial `m × m` Sims table with `some (permId m)` on the diagonal and `none` off-diagonal. -/
@[expose] def initSimsTable (m : ℕ) : List (Option (List ℕ)) :=
  (List.range m).flatMap fun i ↦
    (List.range m).map fun j ↦ if i = j then some (permId m) else none

/-- Single sifting step at coordinate `i`: if no empty slot has been hit yet, divides out the
table entry at `(i, cur(i))` or records the empty slot `(i, cur(i))`. -/
@[expose] def siftStep (m : ℕ) (T : List (Option (List ℕ)))
    (acc : List ℕ × Option (ℕ × ℕ)) (i : ℕ) : List ℕ × Option (ℕ × ℕ) :=
  acc.2.elim
    (let j := acc.1.getD i 0
     (T.getD (i * m + j) none).elim
       (acc.1, some (i, j))
       (fun u ↦ (permMulList m (permInvList m u) acc.1, none)))
    (fun _ ↦ acc)

/-- Sift `σ` through the `m × m` Sims table `T`, returning `(residue, droppedSlot?)`. -/
@[expose] def siftWithSlot (m : ℕ) (T : List (Option (List ℕ))) (σ : List ℕ) :
    List ℕ × Option (ℕ × ℕ) :=
  (List.range m).foldl (siftStep m T) (σ, none)

/-- Sift `σ` through `T` and insert the residue if it falls into an empty slot `(i, j)`. -/
@[expose] def siftInsert (m : ℕ) (T : List (Option (List ℕ))) (σ : List ℕ) :
    List (Option (List ℕ)) :=
  let res := siftWithSlot m T σ
  res.2.elim T fun p ↦ T.set (p.1 * m + p.2) (some res.1)

/-- List of all populated permutation entries stored in `T`. -/
@[expose] def tableElems (T : List (Option (List ℕ))) : List (List ℕ) :=
  T.flatMap fun o ↦ o.elim [] fun l ↦ [l]

/-- One pairwise-closure sweep: sift every product `u * v` of currently stored entries into `T`. -/
@[expose] def closeOnce (m : ℕ) (T : List (Option (List ℕ))) : List (Option (List ℕ)) :=
  ((tableElems T).flatMap fun u ↦ (tableElems T).map fun v ↦ permMulList m u v).foldl
    (siftInsert m) T

/-- Complete Schreier–Sims table builder: sift all generators, then iterate `closeOnce` `m * m`
times until fixed point. -/
@[expose] def buildSimsTable (m : ℕ) (gens : List (List ℕ)) : List (Option (List ℕ)) :=
  (closeOnce m)^[m * m] (gens.foldl (siftInsert m) (initSimsTable m))

/-- Product of row occupancy counts `∏_{i < m} |Row_i(T)|` (equals `|G|` at closure). -/
@[expose] def tableOrder (m : ℕ) (T : List (Option (List ℕ))) : ℕ :=
  ((List.range m).map fun i ↦
    ((List.range m).filter fun j ↦ (T.getD (i * m + j) none).isSome).length).foldl (· * ·) 1

/-- All stored permutation entries in rows `k, k + 1, …, m - 1` of `T`. -/
@[expose] def tableTailGens (m k : ℕ) (T : List (Option (List ℕ))) : List (List ℕ) :=
  tableElems (T.drop (k * m))

/-- `siftStep` is a no-op once an empty slot `some ij` has been recorded. -/
theorem siftStep_some (m : ℕ) (T : List (Option (List ℕ))) (cur : List ℕ) (ij : ℕ × ℕ) (i : ℕ) :
    siftStep m T (cur, some ij) i = (cur, some ij) := rfl

/-- `siftStep` when no empty slot has been hit yet. -/
theorem siftStep_none (m : ℕ) (T : List (Option (List ℕ))) (cur : List ℕ) (i : ℕ) :
    siftStep m T (cur, none) i =
      (T.getD (i * m + cur.getD i 0) none).elim
        (cur, some (i, cur.getD i 0))
        (fun u ↦ (permMulList m (permInvList m u) cur, none)) := rfl

/-- Characterization of `siftInsert` via `siftWithSlot`. -/
theorem siftInsert_apply (m : ℕ) (T : List (Option (List ℕ))) (σ : List ℕ) :
    siftInsert m T σ =
      (siftWithSlot m T σ).2.elim T fun p ↦ T.set (p.1 * m + p.2) (some (siftWithSlot m T σ).1) :=
  rfl

/-- Characterization of `closeOnce` as a fold of `siftInsert` over pairwise products. -/
theorem closeOnce_apply (m : ℕ) (T : List (Option (List ℕ))) :
    closeOnce m T =
      ((tableElems T).flatMap fun u ↦ (tableElems T).map fun v ↦ permMulList m u v).foldl
        (siftInsert m) T := rfl

/-- Characterization of `buildSimsTable` as iterating `closeOnce` after sifting generators. -/
theorem buildSimsTable_apply (m : ℕ) (gens : List (List ℕ)) :
    buildSimsTable m gens =
      (closeOnce m)^[m * m] (gens.foldl (siftInsert m) (initSimsTable m)) := rfl

end SimsTableDefs

/-! ### Sims Table Invariant, Transversal Products, and Subgroup Closure -/

section SimsAlgebra

private theorem flatMap_const_len_getElem? {α β : Type*} (L : List α) (f : α → List β) (m : ℕ)
    (hlen : ∀ a ∈ L, (f a).length = m) {i j : ℕ} (hi : i < L.length) (hj : j < m) :
    (L.flatMap f)[i * m + j]? = (f L[i])[j]? := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a tl ih =>
    have ha_len : (f a).length = m := hlen a List.mem_cons_self
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getElem?_append_left (ha_len.symm ▸ hj)]
    | succ i =>
      have hge : (f a).length ≤ (i + 1) * m + j := by rw [ha_len, Nat.succ_mul]; omega
      rw [List.getElem?_append_right hge, ha_len,
        show (i + 1) * m + j - m = i * m + j by rw [Nat.succ_mul]; omega]
      exact ih (fun x hx ↦ hlen x (List.mem_cons_of_mem a hx)) (by simpa using hi)

/-- Indexing into `initSimsTable m` at `(i, j)` for `i, j < m`. -/
theorem initSimsTable_getElem? (m : ℕ) {i j : ℕ} (hi : i < m) (hj : j < m) :
    (initSimsTable m)[i * m + j]? = some (if i = j then some (permId m) else none) := by
  unfold initSimsTable
  rw [flatMap_const_len_getElem? (List.range m) _ m (fun _ _ ↦ by simp) (by simpa using hi) hj]
  simp [hj]

/-- Length of `initSimsTable m` is `m * m`. -/
theorem length_initSimsTable (m : ℕ) : (initSimsTable m).length = m * m := by
  unfold initSimsTable
  simp [List.length_flatMap, List.map_const', List.sum_replicate]

/-- Validity invariant for an `m × m` Sims table relative to a permutation group `G`. -/
def IsValidSimsTable (m : ℕ) (G : Subgroup (Equiv.Perm (Fin m)))
    (T : List (Option (List ℕ))) : Prop :=
  T.length = m * m ∧
  (∀ i < m, T[i * m + i]? = some (some (permId m))) ∧
  (∀ i < m, ∀ j < i, T[i * m + j]? = some none) ∧
  (∀ i (hi : i < m), ∀ j < m, ∀ u : List ℕ, T[i * m + j]? = some (some u) →
    IsPermList m u ∧ permOfList m u ∈ G ∧
    (∀ k : Fin m, k.val < i → permOfList m u k = k) ∧
    (permOfList m u ⟨i, hi⟩).val = j)

/-- A valid Sims table has length `m * m`. -/
theorem isValidSimsTable_length {m : ℕ} {G : Subgroup (Equiv.Perm (Fin m))}
    {T : List (Option (List ℕ))} (hT : IsValidSimsTable m G T) : T.length = m * m := hT.1

/-- Every populated entry in a valid Sims table is a valid permutation in `G`. -/
theorem isValidSimsTable_mem {m : ℕ} {G : Subgroup (Equiv.Perm (Fin m))}
    {T : List (Option (List ℕ))} (hT : IsValidSimsTable m G T)
    {u : List ℕ} (hu : some u ∈ T) : IsPermList m u ∧ permOfList m u ∈ G := by
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hu
  have hidx_mm : idx < m * m := hT.1 ▸ hidx
  have hm_pos : 0 < m := by
    by_contra h0; exact absurd hidx_mm (by simp [show m = 0 by omega])
  have hEq : idx = idx / m * m + idx % m := by rw [Nat.mul_comm]; exact (Nat.div_add_mod idx m).symm
  have hq : T[idx / m * m + idx % m]? = some (some u) := by
    rw [← hEq, List.getElem?_eq_getElem hidx, hget]
  have h := hT.2.2.2 (idx / m) ((Nat.div_lt_iff_lt_mul hm_pos).mpr hidx_mm) (idx % m)
    (Nat.mod_lt _ hm_pos) u hq
  exact ⟨h.1, h.2.1⟩

/-- Row `i` of a Sims table `T` as a subset of `Equiv.Perm (Fin m)`. -/
def simsRow (m : ℕ) (T : List (Option (List ℕ))) (i : ℕ) : Set (Equiv.Perm (Fin m)) :=
  { σ | ∃ j < m, ∃ u : List ℕ, T[i * m + j]? = some (some u) ∧ permOfList m u = σ }

/-- Recursive product of the last `r` rows of `T` (so `simsProdFrom m T (m - k)` is `P_k(T)`). -/
def simsProdFrom (m : ℕ) (T : List (Option (List ℕ))) : ℕ → Set (Equiv.Perm (Fin m))
  | 0 => {1}
  | r + 1 => Set.image2 (· * ·) (simsRow m T (m - (r + 1))) (simsProdFrom m T r)

/-- Transversal product `P_k(T) = Row_k(T) · Row_{k+1}(T) · ⋯ · Row_{m-1}(T)`. -/
def simsProd (m : ℕ) (T : List (Option (List ℕ))) (k : ℕ) : Set (Equiv.Perm (Fin m)) :=
  simsProdFrom m T (m - k)

private theorem simsProd_self (m : ℕ) (T : List (Option (List ℕ))) :
    simsProd m T m = {1} := by
  simp [simsProd, simsProdFrom]

private theorem simsProd_step {m : ℕ} (T : List (Option (List ℕ))) {k : ℕ} (hk : k < m) :
    simsProd m T k = Set.image2 (· * ·) (simsRow m T k) (simsProd m T (k + 1)) := by
  unfold simsProd
  have hsub : m - k = (m - (k + 1)) + 1 := by omega
  rw [hsub, simsProdFrom]
  congr 1
  have : m - (m - (k + 1) + 1) = k := by omega
  rw [this]

/-- Initial Sims table satisfies `IsValidSimsTable m G`. -/
theorem isValidSimsTable_initSimsTable (m : ℕ) (G : Subgroup (Equiv.Perm (Fin m))) :
    IsValidSimsTable m G (initSimsTable m) := by
  refine ⟨length_initSimsTable m, fun i hi ↦ ?_, fun i hi j hj ↦ ?_, fun i hi j hj u hu ↦ ?_⟩
  · simp [initSimsTable_getElem? m hi hi]
  · rw [initSimsTable_getElem? m hi (hj.trans hi)]
    simp [Nat.ne_of_gt hj]
  · rw [initSimsTable_getElem? m hi hj] at hu
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Option.some.injEq] at hu
      subst hu
      exact ⟨isPermList_permId m, by rw [permOfList_permId]; exact G.one_mem,
        fun k _ ↦ by rw [permOfList_permId]; rfl, by rw [permOfList_permId]; rfl⟩
    · simp [hij] at hu

/-- Every element of `simsRow m T i` lies in `G`, fixes `< i`, and `1 ∈ simsRow m T i`. -/
private theorem one_mem_simsRow {m : ℕ} {G : Subgroup (Equiv.Perm (Fin m))}
    {T : List (Option (List ℕ))} (hT : IsValidSimsTable m G T) {i : ℕ} (hi : i < m) :
    (1 : Equiv.Perm (Fin m)) ∈ simsRow m T i :=
  ⟨i, hi, permId m, hT.2.1 i hi, permOfList_permId m⟩

private theorem one_mem_simsProd {m : ℕ} {G : Subgroup (Equiv.Perm (Fin m))}
    {T : List (Option (List ℕ))} (hT : IsValidSimsTable m G T) {k : ℕ} (hk : k ≤ m) :
    (1 : Equiv.Perm (Fin m)) ∈ simsProd m T k := by
  have haux : ∀ r ≤ m, (1 : Equiv.Perm (Fin m)) ∈ simsProdFrom m T r := by
    intro r
    induction r with
    | zero => intro _; exact Set.mem_singleton 1
    | succ r ih =>
      intro hr
      exact ⟨1, one_mem_simsRow hT (by omega), 1, ih (by omega), one_mul 1⟩
  exact haux (m - k) (by omega)

private theorem simsProd_subset_G_and_fixes {m : ℕ} {G : Subgroup (Equiv.Perm (Fin m))}
    {T : List (Option (List ℕ))} (hT : IsValidSimsTable m G T) :
    ∀ r ≤ m, ∀ σ ∈ simsProdFrom m T r,
      σ ∈ G ∧ ∀ t : Fin m, t.val < m - r → σ t = t := by
  intro r
  induction r with
  | zero =>
    intro _ σ hσ
    rw [simsProdFrom, Set.mem_singleton_iff] at hσ
    subst hσ
    exact ⟨G.one_mem, fun _ _ ↦ rfl⟩
  | succ r ih =>
    intro hr σ hσ
    rcases hσ with ⟨u, ⟨j, hj, ul, hul, rfl⟩, p, hp, rfl⟩
    have hu := hT.2.2.2 (m - (r + 1)) (by omega) j hj ul hul
    have hp' := ih (by omega) p hp
    refine ⟨G.mul_mem hu.2.1 hp'.1, fun t ht ↦ ?_⟩
    rw [Equiv.Perm.mul_apply, hp'.2 t (by omega), hu.2.2.1 t ht]

private theorem simsProd_fixes {m : ℕ} {G : Subgroup (Equiv.Perm (Fin m))}
    {T : List (Option (List ℕ))} (hT : IsValidSimsTable m G T) {k : ℕ} (hk : k ≤ m)
    {σ : Equiv.Perm (Fin m)} (hσ : σ ∈ simsProd m T k) :
    σ ∈ G ∧ ∀ t : Fin m, t.val < k → σ t = t := by
  have h := simsProd_subset_G_and_fixes hT (m - k) (by omega) σ hσ
  simpa [show m - (m - k) = k by omega] using h

private theorem simsRow_subset_simsProd {m : ℕ} {G : Subgroup (Equiv.Perm (Fin m))}
    {T : List (Option (List ℕ))} (hT : IsValidSimsTable m G T) {k i : ℕ}
    (hki : k ≤ i) (hi : i < m) :
    simsRow m T i ⊆ simsProd m T k := by
  have hstep : ∀ d k, k + d = i → simsRow m T i ⊆ simsProd m T k := by
    intro d
    induction d with
    | zero =>
      intro k hEq σ hσ
      have hki' : k = i := by omega
      subst hki'
      rw [simsProd_step T hi]
      exact ⟨σ, hσ, 1, one_mem_simsProd hT (by omega), mul_one σ⟩
    | succ d ih =>
      intro k hEq σ hσ
      rw [simsProd_step T (by omega)]
      exact ⟨1, one_mem_simsRow hT (by omega), σ, ih (k + 1) (by omega) hσ, one_mul σ⟩
  exact hstep (i - k) k (by omega)

/-- Prefix transversal product `Row_0(T) · Row_1(T) · ⋯ · Row_{r-1}(T)`. -/
def simsProdPrefix (m : ℕ) (T : List (Option (List ℕ))) : ℕ → Set (Equiv.Perm (Fin m))
  | 0 => {1}
  | r + 1 => Set.image2 (· * ·) (simsProdPrefix m T r) (simsRow m T r)

private theorem simsProdPrefix_mul_simsProd {m : ℕ} {T : List (Option (List ℕ))} :
    ∀ r ≤ m, ∀ q ∈ simsProdPrefix m T r, ∀ p ∈ simsProd m T r, q * p ∈ simsProd m T 0 := by
  intro r
  induction r with
  | zero =>
    intro _ q hq p hp
    rw [simsProdPrefix, Set.mem_singleton_iff] at hq
    subst hq; simpa using hp
  | succ r ih =>
    intro hr q hq p hp
    rcases hq with ⟨q₀, hq₀, u, hu, rfl⟩
    rw [mul_assoc]
    refine ih (by omega) q₀ hq₀ (u * p) ?_
    rw [simsProd_step T (by omega)]
    exact ⟨u, hu, p, hp, rfl⟩

private theorem simsProdPrefix_subset_simsProd {m : ℕ} {G : Subgroup (Equiv.Perm (Fin m))}
    {T : List (Option (List ℕ))} (hT : IsValidSimsTable m G T) {r : ℕ} (hr : r ≤ m) :
    simsProdPrefix m T r ⊆ simsProd m T 0 := fun q hq ↦ by
  have h1 := simsProdPrefix_mul_simsProd r hr q hq 1 (one_mem_simsProd hT hr)
  simpa using h1

private theorem simsProdPrefix_subset_closure_tableElems {m : ℕ}
    {T : List (Option (List ℕ))} :
    ∀ r, simsProdPrefix m T r ⊆ permSubgroupOfGens m (tableElems T) := by
  intro r
  induction r with
  | zero =>
    intro q hq
    rw [simsProdPrefix, Set.mem_singleton_iff] at hq
    subst hq; exact Subgroup.one_mem _
  | succ r ih =>
    rintro _ ⟨q₀, hq₀, _, ⟨j, _, u, hu, rfl⟩, rfl⟩
    rw [permSubgroupOfGens_eq] at ih ⊢
    refine Subgroup.mul_mem _ (ih hq₀) (Subgroup.subset_closure ⟨u, ?_, rfl⟩)
    unfold tableElems
    rw [List.mem_flatMap]
    exact ⟨some u, List.mem_of_getElem? hu, by simp⟩

/-- Exact specification of the sifting fold after `r` steps (`r ≤ m`). -/
private theorem siftStep_foldl_spec {m : ℕ} {G : Subgroup (Equiv.Perm (Fin m))}
    {T : List (Option (List ℕ))} (hT : IsValidSimsTable m G T)
    {σ : List ℕ} (hσ : IsPermList m σ) (r : ℕ) (hr : r ≤ m) :
    let res := (List.range r).foldl (siftStep m T) (σ, none)
    IsPermList m res.1 ∧
    (∃ q ∈ simsProdPrefix m T r, permOfList m σ = q * permOfList m res.1) ∧
    match res.2 with
    | none => ∀ k : Fin m, k.val < r → permOfList m res.1 k = k
    | some (i, j) =>
      ∃ hi : i < r, i < j ∧ j < m ∧ T[i * m + j]? = some none ∧
      (∀ k : Fin m, k.val < i → permOfList m res.1 k = k) ∧
      (permOfList m res.1 ⟨i, lt_of_lt_of_le hi hr⟩).val = j := by
  induction r with
  | zero =>
    refine ⟨hσ, ⟨1, Set.mem_singleton 1, (one_mul _).symm⟩, fun k hk ↦ by omega⟩
  | succ r ih =>
    obtain ⟨hcur_perm, ⟨q, hq_prod, hq_eq⟩, hmatch⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set res := (List.range r).foldl (siftStep m T) (σ, none)
    cases hslot : res.2 with
    | some ij =>
      rcases ij with ⟨i, j⟩
      rw [hslot] at hmatch
      obtain ⟨hi, hij, hj, hnone, hfix, hval⟩ := hmatch
      have hstep : siftStep m T res r = res := by
        unfold siftStep; rw [hslot]; rfl
      dsimp only
      rw [hstep, hslot]
      have hq' : q ∈ simsProdPrefix m T (r + 1) :=
        ⟨q, hq_prod, 1, one_mem_simsRow hT (by omega), mul_one q⟩
      exact ⟨hcur_perm, ⟨q, hq', hq_eq⟩, Nat.lt_succ_of_lt hi, hij, hj, hnone, hfix, hval⟩
    | none =>
      rw [hslot] at hmatch
      set j := res.1.getD r 0
      have hj_lt : j < m := isPermList_getD_lt hcur_perm (by omega)
      have hj_eq : (permOfList m res.1 ⟨r, by omega⟩).val = j :=
        permOfList_apply_val hcur_perm ⟨r, by omega⟩
      have hidx_lt : r * m + j < T.length := by
        rw [hT.1]
        have := Nat.mul_le_mul_right m (show r + 1 ≤ m by omega)
        rw [Nat.succ_mul] at this; omega
      have hgetD_eq : T.getD (r * m + j) none = T[r * m + j] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
      dsimp only [siftStep]
      rw [hslot, Option.elim_none]
      rw [show res.1.getD r 0 = j from rfl, hgetD_eq]
      cases hent : T[r * m + j] with
      | none =>
        have hent' : T[r * m + j]? = some none := by
          rw [List.getElem?_eq_getElem hidx_lt, hent]
        have hr_ne_j : r ≠ j := by
          intro hEq
          have hdiag := hT.2.1 r (by omega)
          rw [← hEq] at hent'; rw [hdiag] at hent'; cases hent'
        have hr_lt_j : r < j := by
          by_contra hnot
          have hj_lt_r : j < r := by omega
          have hfix := hmatch ⟨j, hj_lt⟩ hj_lt_r
          have hinj := (permOfList m res.1).injective (a₁ := ⟨j, hj_lt⟩) (a₂ := ⟨r, by omega⟩)
            (by rw [hfix]; exact (Fin.ext hj_eq).symm)
          exact hr_ne_j (congrArg Fin.val hinj).symm
        have hq' : q ∈ simsProdPrefix m T (r + 1) :=
          ⟨q, hq_prod, 1, one_mem_simsRow hT (by omega), mul_one q⟩
        refine ⟨hcur_perm, ⟨q, hq', hq_eq⟩, Nat.lt_succ_self r, hr_lt_j, hj_lt, hent',
          hmatch, hj_eq⟩
      | some u =>
        simp only [Option.elim_some]
        have hent' : T[r * m + j]? = some (some u) := by
          rw [List.getElem?_eq_getElem hidx_lt, hent]
        have hu := hT.2.2.2 r (by omega) j hj_lt u hent'
        have hnew_perm : IsPermList m (permMulList m (permInvList m u) res.1) :=
          isPermList_permMulList (isPermList_permInvList hu.1) hcur_perm
        have hnew_eq : permOfList m (permMulList m (permInvList m u) res.1) =
            (permOfList m u)⁻¹ * permOfList m res.1 := by
          rw [permOfList_permMulList (isPermList_permInvList hu.1) hcur_perm,
            permOfList_permInvList hu.1]
        have hq' : q * permOfList m u ∈ simsProdPrefix m T (r + 1) :=
          ⟨q, hq_prod, permOfList m u, ⟨j, hj_lt, u, hent', rfl⟩, rfl⟩
        refine ⟨hnew_perm, ⟨q * permOfList m u, hq', ?_⟩, fun k hk ↦ ?_⟩
        · rw [hnew_eq, mul_assoc, mul_inv_cancel_left, hq_eq]
        · rw [hnew_eq, Equiv.Perm.mul_apply]
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | heq
          · rw [hmatch k hlt]
            have hufix := hu.2.2.1 k hlt
            simpa using (congrArg (fun x ↦ (permOfList m u)⁻¹ x) hufix).symm
          · have hk_eq : k = ⟨r, by omega⟩ := Fin.ext heq
            rw [hk_eq]
            have hu_r : permOfList m u ⟨r, by omega⟩ = permOfList m res.1 ⟨r, by omega⟩ :=
              Fin.ext (hu.2.2.2.trans hj_eq.symm)
            rw [← hu_r]
            simp

/-- Specification of `siftWithSlot m T σ` on a valid Sims table `T` and permutation list `σ`. -/
theorem siftWithSlot_spec {m : ℕ} {G : Subgroup (Equiv.Perm (Fin m))}
    {T : List (Option (List ℕ))} (hT : IsValidSimsTable m G T)
    {σ : List ℕ} (hσ : IsPermList m σ) :
    let res := siftWithSlot m T σ
    IsPermList m res.1 ∧
    (∃ q ∈ simsProdPrefix m T m, permOfList m σ = q * permOfList m res.1) ∧
    match res.2 with
    | none => permOfList m res.1 = 1 ∧ permOfList m σ ∈ simsProd m T 0
    | some (i, j) =>
      ∃ hi : i < m, i < j ∧ j < m ∧ T[i * m + j]? = some none ∧
      (∀ k : Fin m, k.val < i → permOfList m res.1 k = k) ∧
      (permOfList m res.1 ⟨i, hi⟩).val = j := by
  obtain ⟨hp, ⟨q, hq, hqeq⟩, hm⟩ := siftStep_foldl_spec hT hσ m le_rfl
  refine ⟨hp, ⟨q, hq, hqeq⟩, ?_⟩
  cases hslot : (siftWithSlot m T σ).2 with
  | none =>
    rw [siftWithSlot] at hslot
    rw [hslot] at hm
    have h1 : permOfList m (siftWithSlot m T σ).1 = 1 := by
      ext k; exact congrArg Fin.val (hm k k.isLt)
    refine ⟨h1, ?_⟩
    have hqeq' : permOfList m σ = q * permOfList m (siftWithSlot m T σ).1 := hqeq
    rw [hqeq', h1, mul_one]
    exact simsProdPrefix_subset_simsProd hT le_rfl hq
  | some ij =>
    rw [siftWithSlot] at hslot
    rw [hslot] at hm
    exact hm

/-- Number of populated (`some`) entries in a Sims table `T`. -/
def tableSomeCount (T : List (Option (List ℕ))) : ℕ :=
  (T.filter fun o ↦ o.isSome).length

private theorem tableSomeCount_le_length (T : List (Option (List ℕ))) :
    tableSomeCount T ≤ T.length :=
  List.length_filter_le _ _

/-- Table monotonicity: every populated slot of `T₁` retains the exact same value in `T₂`. -/
def SimsTableLe (T₁ T₂ : List (Option (List ℕ))) : Prop :=
  T₁.length = T₂.length ∧
    ∀ (idx : ℕ) (u : List ℕ), T₁[idx]? = some (some u) → T₂[idx]? = some (some u)

private theorem simsTableLe_refl (T : List (Option (List ℕ))) : SimsTableLe T T :=
  ⟨rfl, fun _ _ h ↦ h⟩

private theorem simsTableLe_trans {T₁ T₂ T₃ : List (Option (List ℕ))}
    (h12 : SimsTableLe T₁ T₂) (h23 : SimsTableLe T₂ T₃) : SimsTableLe T₁ T₃ :=
  ⟨h12.1.trans h23.1, fun idx u h ↦ h23.2 idx u (h12.2 idx u h)⟩

private theorem tableSomeCount_eq_count_indices (T : List (Option (List ℕ))) :
    tableSomeCount T =
      ((List.range T.length).filter fun idx ↦ (T.getD idx none).isSome).length := by
  unfold tableSomeCount
  induction T using List.reverseRecOn with
  | nil => simp
  | append_singleton xs a ih =>
    rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append,
      List.filter_append, List.length_append, List.length_append, ih]
    congr 1
    · congr 1
      refine List.filter_congr fun idx hidx ↦ ?_
      have hlt : idx < xs.length := List.mem_range.mp hidx
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
    · cases a <;> simp [List.getD_eq_getElem?_getD]

private theorem tableSomeCount_le_of_simsTableLe {T₁ T₂ : List (Option (List ℕ))}
    (h : SimsTableLe T₁ T₂) : tableSomeCount T₁ ≤ tableSomeCount T₂ := by
  rw [tableSomeCount_eq_count_indices, tableSomeCount_eq_count_indices, h.1]
  have hsub : ((Finset.range T₂.length).filter fun idx ↦ (T₁.getD idx none).isSome = true) ⊆
      ((Finset.range T₂.length).filter fun idx ↦ (T₂.getD idx none).isSome = true) := by
    intro idx hidx
    simp only [Finset.mem_filter, Finset.mem_range] at hidx ⊢
    refine ⟨hidx.1, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (h.1.symm ▸ hidx.1),
      Option.getD_some] at hidx
    cases hu : T₁[idx]'(h.1.symm ▸ hidx.1) with
    | none => simp [hu] at hidx
    | some u =>
      have h1 : T₁[idx]? = some (some u) := by
        rw [List.getElem?_eq_getElem (h.1.symm ▸ hidx.1), hu]
      have h2 := h.2 idx u h1
      simp [List.getD_eq_getElem?_getD, h2]
  have hcard := Finset.card_le_card hsub
  have h1 : ((List.range T₂.length).filter fun idx ↦ (T₁.getD idx none).isSome).length =
      ((Finset.range T₂.length).filter fun idx ↦ (T₁.getD idx none).isSome = true).card := by
    rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)]
    congr 1; ext x; simp
  have h2 : ((List.range T₂.length).filter fun idx ↦ (T₂.getD idx none).isSome).length =
      ((Finset.range T₂.length).filter fun idx ↦ (T₂.getD idx none).isSome = true).card := by
    rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)]
    congr 1; ext x; simp
  omega

private theorem simsTableLe_eq_of_someCount_eq {T₁ T₂ : List (Option (List ℕ))}
    (h : SimsTableLe T₁ T₂) (hc : tableSomeCount T₁ = tableSomeCount T₂) : T₁ = T₂ := by
  apply List.ext_getElem h.1
  intro idx hidx1 hidx2
  cases h1 : T₁[idx] with
  | some u =>
    have hq := h.2 idx u (by rw [List.getElem?_eq_getElem hidx1, h1])
    rw [List.getElem?_eq_getElem hidx2] at hq
    exact (Option.some.inj hq).symm
  | none =>
    cases h2 : T₂[idx] with
    | none => rfl
    | some v =>
      exfalso
      let S₁ := (Finset.range T₂.length).filter fun k ↦ (T₁.getD k none).isSome = true
      let S₂ := (Finset.range T₂.length).filter fun k ↦ (T₂.getD k none).isSome = true
      have hsub : S₁ ⊆ S₂ := by
        intro k hk
        simp only [S₁, S₂, Finset.mem_filter, Finset.mem_range] at hk ⊢
        refine ⟨hk.1, ?_⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (h.1.symm ▸ hk.1),
          Option.getD_some] at hk
        cases hu : T₁[k]'(h.1.symm ▸ hk.1) with
        | none => simp [hu] at hk
        | some u =>
          have hq := h.2 k u (by rw [List.getElem?_eq_getElem (h.1.symm ▸ hk.1), hu])
          simp [List.getD_eq_getElem?_getD, hq]
      have hlt : S₁ ⊂ S₂ := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun hEq ↦ by
        have hmem2 : idx ∈ S₂ := by
          simp [S₂, hidx2, List.getD_eq_getElem?_getD, h2]
        have hmem1 : idx ∈ S₁ := hEq ▸ hmem2
        simp [S₁, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx1, h1] at hmem1⟩
      have hcard_lt := Finset.card_lt_card hlt
      have hc1 : tableSomeCount T₁ = S₁.card := by
        rw [tableSomeCount_eq_count_indices, h.1,
          ← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)]
        congr 1; ext x; simp [S₁]
      have hc2 : tableSomeCount T₂ = S₂.card := by
        rw [tableSomeCount_eq_count_indices,
          ← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)]
        congr 1; ext x; simp [S₂]
      omega

private theorem simsTableLe_tableElems_subset {T₁ T₂ : List (Option (List ℕ))}
    (h : SimsTableLe T₁ T₂) : ∀ u ∈ tableElems T₁, u ∈ tableElems T₂ := by
  intro u hu
  unfold tableElems at hu ⊢
  rw [List.mem_flatMap] at hu ⊢
  obtain ⟨o, ho, huo⟩ := hu
  cases o with
  | none => simp at huo
  | some v =>
    have hv : u = v := by simpa using huo
    subst hv
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp ho
    have h2 := h.2 idx u (by rw [List.getElem?_eq_getElem hidx, hget])
    exact ⟨some u, List.mem_of_getElem? h2, by simp⟩

/-- `siftInsert` preserves `IsValidSimsTable`, grows monotonically, and puts `permOfList m σ` in the
subgroup generated by the updated table entries. -/
theorem siftInsert_spec {m : ℕ} {G : Subgroup (Equiv.Perm (Fin m))}
    {T : List (Option (List ℕ))} (hT : IsValidSimsTable m G T)
    {σ : List ℕ} (hσ : IsPermList m σ) (hσG : permOfList m σ ∈ G) :
    IsValidSimsTable m G (siftInsert m T σ) ∧
    SimsTableLe T (siftInsert m T σ) ∧
    permOfList m σ ∈ permSubgroupOfGens m (tableElems (siftInsert m T σ)) ∧
    ((siftWithSlot m T σ).2.isSome = true →
      tableSomeCount T < tableSomeCount (siftInsert m T σ)) := by
  obtain ⟨hres_perm, ⟨q, hq_pref, hq_eq⟩, hmatch⟩ := siftWithSlot_spec hT hσ
  have hqG : q ∈ G := (simsProd_fixes hT (Nat.zero_le m)
    (simsProdPrefix_subset_simsProd hT le_rfl hq_pref)).1
  have hresG : permOfList m (siftWithSlot m T σ).1 ∈ G := by
    have : permOfList m (siftWithSlot m T σ).1 = q⁻¹ * permOfList m σ := by
      rw [hq_eq, inv_mul_cancel_left]
    rw [this]; exact G.mul_mem (G.inv_mem hqG) hσG
  cases hslot : (siftWithSlot m T σ).2 with
  | none =>
    rw [hslot] at hmatch
    have hins : siftInsert m T σ = T := by
      change (siftWithSlot m T σ).2.elim T _ = T; rw [hslot]; rfl
    rw [hins]
    simp only [Option.isSome_none, Bool.false_eq_true, IsEmpty.forall_iff, and_true]
    refine ⟨hT, simsTableLe_refl T, ?_⟩
    rw [hq_eq, hmatch.1, mul_one]
    exact simsProdPrefix_subset_closure_tableElems m hq_pref
  | some ij =>
    rcases ij with ⟨i, j⟩
    rw [hslot] at hmatch
    obtain ⟨hi, hij, hj, hent_none, hfix, hmap⟩ := hmatch
    set T' := T.set (i * m + j) (some (siftWithSlot m T σ).1)
    have hins : siftInsert m T σ = T' := by
      change (siftWithSlot m T σ).2.elim T _ = T'; rw [hslot]; rfl
    rw [hins]
    have hidx_lt : i * m + j < T.length := by
      rw [hT.1]
      have := Nat.mul_le_mul_right m (show i + 1 ≤ m by omega)
      rw [Nat.succ_mul] at this; omega
    have hle : SimsTableLe T T' := by
      refine ⟨by simp [T'], fun idx u hidx ↦ ?_⟩
      by_cases heq : idx = i * m + j
      · subst heq; rw [hent_none] at hidx; cases hidx
      · dsimp only [T']; rw [List.getElem?_set_ne (Ne.symm heq)]; exact hidx
    have hpair_inj (a b : ℕ) (hb : b < m) (hEq : i * m + j = a * m + b) : a = i ∧ b = j := by
      have h1 := congrArg (· / m) hEq
      have h2 := congrArg (· % m) hEq
      have hd (x y : ℕ) (hy : y < m) : (x * m + y) / m = x := by
        rw [show x * m + y = y + m * x by ring, Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_of_lt hy, Nat.zero_add]
      have hm (x y : ℕ) (hy : y < m) : (x * m + y) % m = y := by
        rw [show x * m + y = y + m * x by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
      rw [hd i j hj, hd a b hb] at h1; rw [hm i j hj, hm a b hb] at h2
      exact ⟨h1.symm, h2.symm⟩
    have hvalid : IsValidSimsTable m G T' := by
      refine ⟨by simp [T', hT.1], fun a ha ↦ ?_, fun a ha b hb ↦ ?_, fun a ha b hb u hu ↦ ?_⟩
      · have hne : i * m + j ≠ a * m + a := fun hEq ↦ by
          obtain ⟨rfl, rfl⟩ := hpair_inj a a ha hEq; omega
        dsimp only [T']; rw [List.getElem?_set_ne hne]; exact hT.2.1 a ha
      · have hne : i * m + j ≠ a * m + b := fun hEq ↦ by
          obtain ⟨rfl, rfl⟩ := hpair_inj a b (hb.trans ha) hEq; omega
        dsimp only [T']; rw [List.getElem?_set_ne hne]; exact hT.2.2.1 a ha b hb
      · by_cases heq : i * m + j = a * m + b
        · obtain ⟨rfl, rfl⟩ := hpair_inj a b hb heq
          have hset : T'[a * m + b]? = some (some (siftWithSlot m T σ).1) := by
            dsimp only [T']; rw [List.getElem?_set_self hidx_lt]
          rw [hset] at hu
          obtain rfl : u = (siftWithSlot m T σ).1 := by simpa using hu.symm
          exact ⟨hres_perm, hresG, hfix, hmap⟩
        · dsimp only [T'] at hu; rw [List.getElem?_set_ne heq] at hu
          exact hT.2.2.2 a ha b hb u hu
    have hmem_T' : permOfList m σ ∈ permSubgroupOfGens m (tableElems T') := by
      have hsub : permSubgroupOfGens m (tableElems T) ≤ permSubgroupOfGens m (tableElems T') := by
        rw [permSubgroupOfGens_eq, permSubgroupOfGens_eq, Subgroup.closure_le]
        rintro _ ⟨u, hu, rfl⟩
        exact Subgroup.subset_closure ⟨u, simsTableLe_tableElems_subset hle u hu, rfl⟩
      rw [hq_eq]
      refine Subgroup.mul_mem _ (hsub (simsProdPrefix_subset_closure_tableElems m hq_pref)) ?_
      rw [permSubgroupOfGens_eq]; refine Subgroup.subset_closure ⟨(siftWithSlot m T σ).1, ?_, rfl⟩
      unfold tableElems
      rw [List.mem_flatMap]
      refine ⟨some (siftWithSlot m T σ).1, ?_, by simp⟩
      have hset : T'[i * m + j]? = some (some (siftWithSlot m T σ).1) := by
        dsimp only [T']; rw [List.getElem?_set_self hidx_lt]
      exact List.mem_of_getElem? hset
    have hcnt_lt : tableSomeCount T < tableSomeCount T' := by
      have hne : T ≠ T' := by
        intro hEq
        have hget := congrArg (fun L ↦ L[i * m + j]?) hEq
        have hset : T'[i * m + j]? = some (some (siftWithSlot m T σ).1) := by
          dsimp only [T']; rw [List.getElem?_set_self hidx_lt]
        rw [hent_none, hset] at hget
        cases hget
      have hle_cnt := tableSomeCount_le_of_simsTableLe hle
      by_contra hnot
      exact hne (simsTableLe_eq_of_someCount_eq hle (by omega))
    exact ⟨hvalid, hle, hmem_T', fun _ ↦ hcnt_lt⟩

/-- Fold of `siftInsert` over a list of valid permutations in `G`. -/
private theorem foldl_siftInsert_spec {m : ℕ} {G : Subgroup (Equiv.Perm (Fin m))}
    (L : List (List ℕ)) (hL : ∀ σ ∈ L, IsPermList m σ ∧ permOfList m σ ∈ G)
    (T : List (Option (List ℕ))) (hT : IsValidSimsTable m G T) :
    IsValidSimsTable m G (L.foldl (siftInsert m) T) ∧
    SimsTableLe T (L.foldl (siftInsert m) T) ∧
    (∀ σ ∈ L, permOfList m σ ∈ permSubgroupOfGens m (tableElems (L.foldl (siftInsert m) T))) ∧
    (L.foldl (siftInsert m) T = T → ∀ σ ∈ L, (siftWithSlot m T σ).2 = none) := by
  induction L generalizing T with
  | nil => exact ⟨hT, simsTableLe_refl T, by simp, by simp⟩
  | cons σ tl ih =>
    obtain ⟨hσp, hσG⟩ := hL σ List.mem_cons_self
    obtain ⟨hT1, hle1, hσ_mem1, hinc1⟩ := siftInsert_spec hT hσp hσG
    obtain ⟨hT2, hle2, htl_mem, htl_fix⟩ :=
      ih (fun τ hτ ↦ hL τ (List.mem_cons_of_mem σ hτ)) (siftInsert m T σ) hT1
    refine ⟨hT2, simsTableLe_trans hle1 hle2, ?_, ?_⟩
    · intro τ hτ
      rcases List.mem_cons.mp hτ with rfl | hτ'
      · have hsub : permSubgroupOfGens m (tableElems (siftInsert m T τ)) ≤
            permSubgroupOfGens m (tableElems (tl.foldl (siftInsert m) (siftInsert m T τ))) := by
          rw [permSubgroupOfGens_eq, permSubgroupOfGens_eq, Subgroup.closure_le]
          rintro _ ⟨u, hu, rfl⟩
          exact Subgroup.subset_closure ⟨u, simsTableLe_tableElems_subset hle2 u hu, rfl⟩
        exact hsub hσ_mem1
      · exact htl_mem τ hτ'
    · intro hfix τ hτ
      have hcnt_eq : tableSomeCount T = tableSomeCount (siftInsert m T σ) := by
        have h1 := tableSomeCount_le_of_simsTableLe hle1
        have h2 := tableSomeCount_le_of_simsTableLe hle2
        rw [List.foldl_cons] at hfix
        rw [hfix] at h2
        omega
      have hT1_eq : siftInsert m T σ = T := (simsTableLe_eq_of_someCount_eq hle1 hcnt_eq).symm
      rcases List.mem_cons.mp hτ with rfl | hτ'
      · cases hslot : (siftWithSlot m T τ).2 with
        | none => rfl
        | some p =>
          have := hinc1 (by simp [hslot])
          omega
      · rw [List.foldl_cons, hT1_eq] at hfix
        rw [hT1_eq] at htl_fix
        exact htl_fix hfix τ hτ'

/-- Every permutation returned by `tableElems T` for a valid Sims table lies in `G`. -/
theorem tableElems_valid {m : ℕ} {G : Subgroup (Equiv.Perm (Fin m))}
    {T : List (Option (List ℕ))} (hT : IsValidSimsTable m G T) :
    ∀ u ∈ tableElems T, IsPermList m u ∧ permOfList m u ∈ G := by
  intro u hu
  unfold tableElems at hu
  rw [List.mem_flatMap] at hu
  obtain ⟨o, ho, huo⟩ := hu
  cases o with
  | none => simp at huo
  | some v =>
    have hv : u = v := by simpa using huo
    subst hv
    exact isValidSimsTable_mem hT ho

/-- `closeOnce m` preserves `IsValidSimsTable`, grows monotonically, and at a fixed point every
pairwise product `u * v` of table entries sifts to `none`. -/
theorem closeOnce_spec {m : ℕ} {G : Subgroup (Equiv.Perm (Fin m))}
    {T : List (Option (List ℕ))} (hT : IsValidSimsTable m G T) :
    IsValidSimsTable m G (closeOnce m T) ∧
    SimsTableLe T (closeOnce m T) ∧
    (closeOnce m T = T →
      ∀ u ∈ tableElems T, ∀ v ∈ tableElems T,
        (siftWithSlot m T (permMulList m u v)).2 = none) := by
  unfold closeOnce
  have hpairs : ∀ w ∈ (tableElems T).flatMap (fun u ↦ (tableElems T).map fun v ↦ permMulList m u v),
      IsPermList m w ∧ permOfList m w ∈ G := by
    intro w hw
    rw [List.mem_flatMap] at hw
    obtain ⟨u, hu, hw⟩ := hw
    rw [List.mem_map] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    obtain ⟨hup, huG⟩ := tableElems_valid hT u hu
    obtain ⟨hvp, hvG⟩ := tableElems_valid hT v hv
    exact ⟨isPermList_permMulList hup hvp,
      by rw [permOfList_permMulList hup hvp]; exact G.mul_mem huG hvG⟩
  obtain ⟨hV, hLe, _, hFix⟩ := foldl_siftInsert_spec _ hpairs T hT
  refine ⟨hV, hLe, fun hf u hu v hv ↦ hFix hf (permMulList m u v) ?_⟩
  rw [List.mem_flatMap]
  exact ⟨u, hu, List.mem_map.mpr ⟨v, hv, rfl⟩⟩

private theorem iterate_closeOnce_spec {m : ℕ} {G : Subgroup (Equiv.Perm (Fin m))}
    {T : List (Option (List ℕ))} (hT : IsValidSimsTable m G T) (t : ℕ) :
    IsValidSimsTable m G ((closeOnce m)^[t] T) ∧
    SimsTableLe T ((closeOnce m)^[t] T) := by
  induction t with
  | zero => exact ⟨hT, simsTableLe_refl T⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hV, hLe, _⟩ := closeOnce_spec ih.1
    exact ⟨hV, simsTableLe_trans ih.2 hLe⟩

/-- After `m * m` sweeps of `closeOnce m`, `buildSimsTable m gens` reaches a fixed point. -/
theorem buildSimsTable_fixed_and_valid {m : ℕ} {gens : List (List ℕ)}
    (hgens : ∀ l ∈ gens, IsPermList m l) :
    let G := permSubgroupOfGens m gens
    let T := buildSimsTable m gens
    IsValidSimsTable m G T ∧
    closeOnce m T = T ∧
    G ≤ permSubgroupOfGens m (tableElems T) := by
  set G := permSubgroupOfGens m gens
  have hgens' : ∀ l ∈ gens, IsPermList m l ∧ permOfList m l ∈ G := fun l hl ↦
    ⟨hgens l hl, by
      dsimp only [G]; rw [permSubgroupOfGens_eq]; exact Subgroup.subset_closure ⟨l, hl, rfl⟩⟩
  set T₀ := gens.foldl (siftInsert m) (initSimsTable m)
  obtain ⟨hT₀_valid, _, hgens_in_T₀, _⟩ :=
    foldl_siftInsert_spec gens hgens' (initSimsTable m) (isValidSimsTable_initSimsTable m G)
  obtain ⟨hTf_valid, hLe_f⟩ := iterate_closeOnce_spec hT₀_valid (m * m)
  have hG_le : G ≤ permSubgroupOfGens m (tableElems (buildSimsTable m gens)) := by
    dsimp only [G]; rw [permSubgroupOfGens_eq]
    rw [Subgroup.closure_le]
    rintro _ ⟨l, hl, rfl⟩
    have hsub : permSubgroupOfGens m (tableElems T₀) ≤
        permSubgroupOfGens m (tableElems (buildSimsTable m gens)) := by
      rw [permSubgroupOfGens_eq, permSubgroupOfGens_eq, Subgroup.closure_le]
      rintro _ ⟨u, hu, rfl⟩
      exact Subgroup.subset_closure ⟨u, simsTableLe_tableElems_subset hLe_f u hu, rfl⟩
    exact hsub (hgens_in_T₀ l hl)
  have hfixed : closeOnce m (buildSimsTable m gens) = buildSimsTable m gens := by
    by_cases hm0 : m = 0
    · subst hm0
      have hlen1 : (buildSimsTable 0 gens).length = 0 := hTf_valid.1
      have hlen2 : (closeOnce 0 (buildSimsTable 0 gens)).length = 0 :=
        (closeOnce_spec hTf_valid).1.1
      rw [List.length_eq_zero_iff] at hlen1 hlen2
      rw [hlen2, hlen1]
    · have hfixed_step : ∃ t < m * m,
          closeOnce m ((closeOnce m)^[t] T₀) = (closeOnce m)^[t] T₀ := by
        by_contra hnone
        push Not at hnone
        have hstrict : ∀ t ≤ m * m,
            tableSomeCount T₀ + t ≤ tableSomeCount ((closeOnce m)^[t] T₀) := by
          intro t
          induction t with
          | zero => intro _; simp
          | succ t ih =>
            intro ht
            have hstep_valid := (iterate_closeOnce_spec hT₀_valid t).1
            obtain ⟨_, hle_s, _⟩ := closeOnce_spec hstep_valid
            have hne_s := hnone t (by omega)
            have hlt_s : tableSomeCount ((closeOnce m)^[t] T₀) <
                tableSomeCount (closeOnce m ((closeOnce m)^[t] T₀)) := by
              have hle_cnt := tableSomeCount_le_of_simsTableLe hle_s
              by_contra hnot
              exact hne_s (simsTableLe_eq_of_someCount_eq hle_s
                (le_antisymm hle_cnt (Nat.le_of_not_lt hnot))).symm
            rw [Function.iterate_succ_apply']
            have := ih (by omega)
            omega
        have hdiag_pos : 1 ≤ tableSomeCount T₀ := by
          have h0 : 0 < m := Nat.pos_of_ne_zero hm0
          have h00 := hT₀_valid.2.1 0 h0
          rw [Nat.zero_mul, Nat.zero_add] at h00
          rw [tableSomeCount_eq_count_indices]
          have hmem : 0 ∈ (List.range T₀.length).filter fun idx ↦ (T₀.getD idx none).isSome := by
            rw [List.mem_filter, List.mem_range]
            refine ⟨by rw [hT₀_valid.1]; exact Nat.mul_pos h0 h0, ?_⟩
            rw [List.getD_eq_getElem?_getD, h00]; rfl
          exact List.length_pos_of_mem hmem
        have hbig := hstrict (m * m) le_rfl
        have hbound : tableSomeCount ((closeOnce m)^[m * m] T₀) ≤ m * m :=
          (tableSomeCount_le_length _).trans hTf_valid.1.le
        omega
      obtain ⟨t, ht, hfix_t⟩ := hfixed_step
      have hconst : ∀ d, (closeOnce m)^[t + d] T₀ = (closeOnce m)^[t] T₀ := by
        intro d
        induction d with
        | zero => simp
        | succ d ih =>
          rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, hfix_t]
      have hEq : buildSimsTable m gens = (closeOnce m)^[t] T₀ := by
        unfold buildSimsTable
        have : m * m = t + (m * m - t) := by omega
        rw [this, hconst]
      rw [hEq, hfix_t]
  exact ⟨hTf_valid, hfixed, hG_le⟩

/-! ### Unique Factorization, Closure Under Multiplication, and Exact Characterizations -/

/-- If `σ ∈ simsProd m T 0` fixes every `t < k`, then `σ ∈ simsProd m T k`. -/
private theorem mem_simsProd_of_fixes {m : ℕ} {G : Subgroup (Equiv.Perm (Fin m))}
    {T : List (Option (List ℕ))} (hT : IsValidSimsTable m G T) :
    ∀ k ≤ m, ∀ σ ∈ simsProd m T 0, (∀ t : Fin m, t.val < k → σ t = t) →
      σ ∈ simsProd m T k := by
  intro k
  induction k with
  | zero => intro _ σ hσ _; exact hσ
  | succ k ih =>
    intro hk σ hσ hfix
    have hmem_k : σ ∈ simsProd m T k := ih (by omega) σ hσ fun t ht ↦ hfix t (by omega)
    rw [simsProd_step T (by omega)] at hmem_k
    rcases hmem_k with ⟨u, ⟨j, hj, ul, hul, rfl⟩, p, hp, rfl⟩
    have hp_fix := (simsProd_fixes hT (by omega) hp).2 ⟨k, by omega⟩ (Nat.lt_succ_self k)
    have hu_k : (permOfList m ul ⟨k, by omega⟩).val = k := by
      have hσk := hfix ⟨k, by omega⟩ (Nat.lt_succ_self k)
      rw [Equiv.Perm.mul_apply, hp_fix] at hσk
      exact congrArg Fin.val hσk
    have hu_j : (permOfList m ul ⟨k, by omega⟩).val = j := (hT.2.2.2 k (by omega) j hj ul hul).2.2.2
    have hkj : j = k := hu_j.symm.trans hu_k
    rw [hkj] at hul
    have hul_id : ul = permId m := by
      have hdiag := hT.2.1 k (by omega)
      rw [hdiag] at hul
      exact Option.some.inj (Option.some.inj hul.symm)
    subst hul_id
    simpa [permOfList_permId] using hp

/-- If `T` is a closed valid Sims table, then `simsProd m T k` is closed under multiplication for
every `k ≤ m`. -/
private theorem simsProd_mul_closed {m : ℕ} {G : Subgroup (Equiv.Perm (Fin m))}
    {T : List (Option (List ℕ))} (hT : IsValidSimsTable m G T)
    (hclosed : closeOnce m T = T) :
    ∀ r ≤ m, ∀ a ∈ simsProdFrom m T r, ∀ b ∈ simsProdFrom m T r,
      a * b ∈ simsProdFrom m T r := by
  have hpair_prod : ∀ k ≤ m, ∀ i₁ ≥ k, ∀ i₂ ≥ k,
      ∀ u ∈ simsRow m T i₁, ∀ v ∈ simsRow m T i₂, i₁ < m → i₂ < m →
        u * v ∈ simsProd m T k := by
    intro k hk i₁ hi₁ i₂ hi₂ u ⟨j₁, hj₁, ul₁, hul₁, hu⟩ v ⟨j₂, hj₂, ul₂, hul₂, hv⟩ hi₁m hi₂m
    subst hu; subst hv
    have hul₁_mem : ul₁ ∈ tableElems T := by
      unfold tableElems; rw [List.mem_flatMap]
      exact ⟨some ul₁, List.mem_of_getElem? hul₁, by simp⟩
    have hul₂_mem : ul₂ ∈ tableElems T := by
      unfold tableElems; rw [List.mem_flatMap]
      exact ⟨some ul₂, List.mem_of_getElem? hul₂, by simp⟩
    have hslot_none := (closeOnce_spec hT).2.2 hclosed ul₁ hul₁_mem ul₂ hul₂_mem
    have hu_v := hT.2.2.2 i₁ hi₁m j₁ hj₁ ul₁ hul₁
    have hv_v := hT.2.2.2 i₂ hi₂m j₂ hj₂ ul₂ hul₂
    have hmul_perm := isPermList_permMulList hu_v.1 hv_v.1
    have hmul_mem0 : permOfList m (permMulList m ul₁ ul₂) ∈ simsProd m T 0 := by
      have hs := (siftWithSlot_spec hT hmul_perm).2.2
      rw [hslot_none] at hs
      exact hs.2
    rw [permOfList_permMulList hu_v.1 hv_v.1] at hmul_mem0
    refine mem_simsProd_of_fixes hT k hk _ hmul_mem0 fun t ht ↦ ?_
    rw [Equiv.Perm.mul_apply, hv_v.2.2.1 t (by omega), hu_v.2.2.1 t (by omega)]
  intro r
  induction r with
  | zero =>
    intro _ a ha b hb
    rw [simsProdFrom, Set.mem_singleton_iff] at ha hb ⊢
    subst ha; subst hb; exact one_mul 1
  | succ r ih =>
    intro hr
    set k := m - (r + 1)
    have hk_lt : k < m := by omega
    have hsub_r : m - (k + 1) = r := by omega
    have hsub_k : m - k = r + 1 := by omega
    have hP_next_mul : ∀ p₁ ∈ simsProd m T (k + 1), ∀ p₂ ∈ simsProd m T (k + 1),
        p₁ * p₂ ∈ simsProd m T (k + 1) := by
      intro p₁ hp₁ p₂ hp₂
      simpa [simsProd, hsub_r] using ih (by omega) p₁ (by simpa [simsProd, hsub_r] using hp₁)
        p₂ (by simpa [simsProd, hsub_r] using hp₂)
    -- Swap lemma: for any `p ∈ simsProdFrom m T s` (`s ≤ r`) and `u ∈ simsRow m T k`,
    -- `p * u ∈ simsProd m T k`.
    have hswap : ∀ s ≤ r, ∀ p ∈ simsProdFrom m T s, ∀ u ∈ simsRow m T k,
        p * u ∈ simsProd m T k := by
      intro s
      induction s with
      | zero =>
        intro _ p hp u hu
        rw [simsProdFrom, Set.mem_singleton_iff] at hp
        subst hp; rw [one_mul]
        exact simsRow_subset_simsProd hT le_rfl hk_lt hu
      | succ s ihs =>
        intro hs p hp u hu
        rcases hp with ⟨w, hw, p', hp', rfl⟩
        have hp'u : p' * u ∈ simsProd m T k := ihs (by omega) p' hp' u hu
        rw [simsProd_step T hk_lt] at hp'u
        rcases hp'u with ⟨u', hu', q', hq', hEq1⟩
        have hwu' : w * u' ∈ simsProd m T k :=
          hpair_prod k (by omega) (m - (s + 1)) (by omega) k le_rfl w hw u' hu' (by omega) hk_lt
        rw [simsProd_step T hk_lt] at hwu'
        rcases hwu' with ⟨u'', hu'', q'', hq'', hEq2⟩
        rw [mul_assoc, ← hEq1, ← mul_assoc, ← hEq2, mul_assoc, simsProd_step T hk_lt]
        exact ⟨u'', hu'', q'' * q', hP_next_mul q'' hq'' q' hq', rfl⟩
    intro a ha b hb
    rcases ha with ⟨u₁, hu₁, p₁, hp₁, rfl⟩
    rcases hb with ⟨u₂, hu₂, p₂, hp₂, rfl⟩
    have hp₁u₂ : p₁ * u₂ ∈ simsProd m T k := hswap r le_rfl p₁ hp₁ u₂ hu₂
    rw [simsProd_step T hk_lt] at hp₁u₂
    rcases hp₁u₂ with ⟨u₃, hu₃, p₃, hp₃, hEq1⟩
    have hu₁u₃ : u₁ * u₃ ∈ simsProd m T k :=
      hpair_prod k (by omega) k le_rfl k le_rfl u₁ hu₁ u₃ hu₃ hk_lt hk_lt
    rw [simsProd_step T hk_lt] at hu₁u₃
    rcases hu₁u₃ with ⟨u₄, hu₄, p₄, hp₄, hEq2⟩
    have hres : u₁ * p₁ * (u₂ * p₂) ∈ simsProd m T k := by
      have hrew : u₁ * p₁ * (u₂ * p₂) = u₄ * (p₄ * (p₃ * p₂)) := by
        calc u₁ * p₁ * (u₂ * p₂) = u₁ * (p₁ * u₂) * p₂ := by group
          _ = u₁ * (u₃ * p₃) * p₂ := by rw [← hEq1]
          _ = (u₁ * u₃) * (p₃ * p₂) := by group
          _ = (u₄ * p₄) * (p₃ * p₂) := by rw [← hEq2]
          _ = u₄ * (p₄ * (p₃ * p₂)) := by group
      rw [hrew, simsProd_step T hk_lt]
      have hp₂' : p₂ ∈ simsProd m T (k + 1) := by simpa [simsProd, hsub_r] using hp₂
      exact ⟨u₄, hu₄, p₄ * (p₃ * p₂), hP_next_mul p₄ hp₄ _ (hP_next_mul p₃ hp₃ p₂ hp₂'), rfl⟩
    simpa [simsProd, hsub_k] using hres

/-- A closed valid Sims table `T` constructed from `gens` satisfies
`simsProd m T k = pointwiseStabilizer G {i | i.val < k}` for every `k ≤ m`. -/
theorem simsProd_buildSimsTable_eq_stabilizer {m : ℕ} {gens : List (List ℕ)}
    (hgens : ∀ l ∈ gens, IsPermList m l) {k : ℕ} (hk : k ≤ m) :
    simsProd m (buildSimsTable m gens) k =
      (pointwiseStabilizer (permSubgroupOfGens m gens) { i : Fin m | i.val < k } :
        Set (Equiv.Perm (Fin m))) := by
  set G := permSubgroupOfGens m gens
  set T := buildSimsTable m gens
  obtain ⟨hT, hclosed, hG_le⟩ := buildSimsTable_fixed_and_valid hgens
  -- First show `simsProd m T 0 = G` by constructing it as a finite subgroup.
  have hP0_mul : ∀ a ∈ simsProd m T 0, ∀ b ∈ simsProd m T 0, a * b ∈ simsProd m T 0 :=
    fun a ha b hb ↦ simsProd_mul_closed hT hclosed m le_rfl a ha b hb
  have hP0_inv : ∀ a ∈ simsProd m T 0, a⁻¹ ∈ simsProd m T 0 := by
    intro a ha
    have hpow : ∀ n : ℕ, a ^ n ∈ simsProd m T 0 := by
      intro n
      induction n with
      | zero => exact one_mem_simsProd hT (Nat.zero_le m)
      | succ n ih => rw [pow_succ]; exact hP0_mul _ ih a ha
    have hpos : 0 < orderOf a := orderOf_pos a
    have hinv : a⁻¹ = a ^ (orderOf a - 1) := by
      rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
    rw [hinv]; exact hpow (orderOf a - 1)
  let P0 : Subgroup (Equiv.Perm (Fin m)) :=
    { carrier := simsProd m T 0
      mul_mem' := fun ha hb ↦ hP0_mul _ ha _ hb
      one_mem' := one_mem_simsProd hT (Nat.zero_le m)
      inv_mem' := fun ha ↦ hP0_inv _ ha }
  have hT_sub_P0 : permSubgroupOfGens m (tableElems T) ≤ P0 := by
    rw [permSubgroupOfGens_eq]
    rw [Subgroup.closure_le]
    rintro _ ⟨u, hu, rfl⟩
    unfold tableElems at hu
    rw [List.mem_flatMap] at hu
    obtain ⟨o, ho, huo⟩ := hu
    cases o with
    | none => simp at huo
    | some v =>
      have hv : u = v := by simpa using huo
      subst hv
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp ho
      rw [hT.1] at hidx
      have hm_pos : 0 < m := by
        by_contra h0; have hm0 : m = 0 := by omega
        rw [hm0] at hidx; simp at hidx
      have hi : idx / m < m := (Nat.div_lt_iff_lt_mul hm_pos).mpr hidx
      have hj : idx % m < m := Nat.mod_lt _ hm_pos
      have hEq : idx = idx / m * m + idx % m := by
        rw [Nat.mul_comm]; exact (Nat.div_add_mod idx m).symm
      have hq : T[idx / m * m + idx % m]? = some (some u) := by
        rw [← hEq, List.getElem?_eq_getElem (by rw [hT.1]; exact hidx), hget]
      exact simsRow_subset_simsProd hT (Nat.zero_le _) hi ⟨idx % m, hj, u, hq, rfl⟩
  have hG_eq_P0 : ∀ σ, σ ∈ G ↔ σ ∈ simsProd m T 0 := fun σ ↦
    ⟨fun hσ ↦ hT_sub_P0 (hG_le hσ), fun hσ ↦ (simsProd_fixes hT (Nat.zero_le m) hσ).1⟩
  ext σ
  simp only [SetLike.mem_coe, mem_pointwiseStabilizer_iff, Set.mem_ofPred_eq]
  constructor
  · intro hσ
    exact simsProd_fixes hT hk hσ
  · rintro ⟨hσG, hfix⟩
    exact mem_simsProd_of_fixes hT k hk σ ((hG_eq_P0 σ).mp hσG) hfix

/-- Corollary 1: rows `≥ k` of `buildSimsTable m gens` generate the pointwise stabilizer of
`{i : Fin m | i.val < k}` and every entry is a valid permutation list. -/
theorem permSubgroupOfGens_tableTailGens {m : ℕ} {gens : List (List ℕ)}
    (hgens : ∀ l ∈ gens, IsPermList m l) {k : ℕ} (hk : k ≤ m) :
    (∀ l ∈ tableTailGens m k (buildSimsTable m gens), IsPermList m l) ∧
    permSubgroupOfGens m (tableTailGens m k (buildSimsTable m gens)) =
      pointwiseStabilizer (permSubgroupOfGens m gens) { i : Fin m | i.val < k } := by
  set G := permSubgroupOfGens m gens
  set T := buildSimsTable m gens
  obtain ⟨hT, _, _⟩ := buildSimsTable_fixed_and_valid hgens
  have htail_entry : ∀ l ∈ tableTailGens m k T,
      IsPermList m l ∧ permOfList m l ∈ pointwiseStabilizer G { i : Fin m | i.val < k } := by
    intro l hl
    unfold tableTailGens tableElems at hl
    rw [List.mem_flatMap] at hl
    obtain ⟨o, ho, hlo⟩ := hl
    cases o with
    | none => simp at hlo
    | some v =>
      have hv : l = v := by simpa using hlo
      subst hv
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp ho
      have hidx_tot : k * m + idx < T.length := by
        rw [List.length_drop] at hidx; omega
      have hTget : T[k * m + idx]? = some (some l) := by
        rw [List.getElem?_eq_getElem hidx_tot]
        simpa [List.getElem_drop] using congrArg some hget
      have hlt_mm : k * m + idx < m * m := hT.1 ▸ hidx_tot
      have hm_pos : 0 < m := by
        by_contra h0; have hm0 : m = 0 := by omega
        rw [hm0] at hlt_mm; simp at hlt_mm
      set a := (k * m + idx) / m
      set b := (k * m + idx) % m
      have ha : a < m := (Nat.div_lt_iff_lt_mul hm_pos).mpr hlt_mm
      have hb : b < m := Nat.mod_lt _ hm_pos
      have ha_ge : k ≤ a := by
        dsimp only [a]
        rw [Nat.le_div_iff_mul_le hm_pos]; omega
      have hEq : k * m + idx = a * m + b := by
        dsimp only [a, b]
        have hdm := (Nat.div_add_mod (k * m + idx) m).symm
        rwa [Nat.mul_comm m] at hdm
      rw [hEq] at hTget
      have hv' := hT.2.2.2 a ha b hb l hTget
      exact ⟨hv'.1, mem_pointwiseStabilizer_iff.mpr
        ⟨hv'.2.1, fun t ht ↦ hv'.2.2.1 t (lt_of_lt_of_le ht ha_ge)⟩⟩
  refine ⟨fun l hl ↦ (htail_entry l hl).1, le_antisymm ?_ ?_⟩
  · rw [permSubgroupOfGens_eq]
    rw [Subgroup.closure_le]
    rintro _ ⟨l, hl, rfl⟩
    exact (htail_entry l hl).2
  · intro σ hσ
    have hmem_prod : σ ∈ simsProd m T k := by
      have hEq := simsProd_buildSimsTable_eq_stabilizer hgens hk
      exact hEq.symm ▸ hσ
    have hprod_in : ∀ r ≤ m - k,
        simsProdFrom m T r ⊆ permSubgroupOfGens m (tableTailGens m k T) := by
      intro r
      induction r with
      | zero =>
        intro _ x hx
        rw [simsProdFrom, Set.mem_singleton_iff] at hx
        subst hx; exact Subgroup.one_mem _
      | succ r ih =>
        rintro hr _ ⟨u, ⟨j, hj, ul, hul, rfl⟩, p, hp, rfl⟩
        refine Subgroup.mul_mem _ ?_ (ih (by omega) hp)
        rw [permSubgroupOfGens_eq]
        refine Subgroup.subset_closure ⟨ul, ?_, rfl⟩
        unfold tableTailGens tableElems
        rw [List.mem_flatMap]
        refine ⟨some ul, ?_, by simp⟩
        have hrow_ge : k ≤ m - (r + 1) := by omega
        have hidx_ge : k * m ≤ (m - (r + 1)) * m + j :=
          (Nat.mul_le_mul_right m hrow_ge).trans (Nat.le_add_right _ _)
        exact List.mem_of_getElem? (by
          rw [List.getElem?_drop, Nat.add_sub_cancel' hidx_ge]; exact hul)
    exact hprod_in (m - k) le_rfl hmem_prod

/-- Unique factorization cardinality of `simsProd m T k`. -/
private theorem card_simsProd {m : ℕ} {G : Subgroup (Equiv.Perm (Fin m))}
    {T : List (Option (List ℕ))} (hT : IsValidSimsTable m G T) :
    ∀ r ≤ m,
      Nat.card (simsProdFrom m T r) =
        ((List.range r).map fun d ↦
          ((List.range m).filter fun j ↦
            (T.getD ((m - r + d) * m + j) none).isSome).length).prod := by
  intro r
  induction r with
  | zero => intro _; simp [simsProdFrom]
  | succ r ih =>
    intro hr
    set i := m - (r + 1)
    have hi : i < m := by omega
    let f : (simsRow m T i) × (simsProdFrom m T r) → simsProdFrom m T (r + 1) :=
      fun x ↦ ⟨x.1.1 * x.2.1, ⟨x.1.1, x.1.2, x.2.1, x.2.2, rfl⟩⟩
    have hf_bij : Function.Bijective f := by
      constructor
      · rintro ⟨⟨u₁, j₁, hj₁, ul₁, hul₁, rfl⟩, ⟨p₁, hp₁⟩⟩
          ⟨⟨u₂, j₂, hj₂, ul₂, hul₂, rfl⟩, ⟨p₂, hp₂⟩⟩ hEq
        have hmul : permOfList m ul₁ * p₁ = permOfList m ul₂ * p₂ := congrArg Subtype.val hEq
        have hp₁_fix := (simsProd_subset_G_and_fixes hT r (by omega) p₁ hp₁).2 ⟨i, hi⟩
          (by dsimp only [i]; omega)
        have hp₂_fix := (simsProd_subset_G_and_fixes hT r (by omega) p₂ hp₂).2 ⟨i, hi⟩
          (by dsimp only [i]; omega)
        have hj_eq : j₁ = j₂ := by
          have h1 := (hT.2.2.2 i hi j₁ hj₁ ul₁ hul₁).2.2.2
          have h2 := (hT.2.2.2 i hi j₂ hj₂ ul₂ hul₂).2.2.2
          have happ := congrArg (fun σ : Equiv.Perm (Fin m) ↦ (σ ⟨i, hi⟩).val) hmul
          simp only [Equiv.Perm.mul_apply, hp₁_fix, hp₂_fix] at happ; omega
        subst hj_eq
        have hul_eq : ul₁ = ul₂ := Option.some.inj (Option.some.inj (hul₁.symm.trans hul₂))
        subst hul_eq
        exact Prod.ext (Subtype.ext rfl) (Subtype.ext (mul_left_cancel hmul))
      · rintro ⟨_, u, hu, p, hp, rfl⟩
        exact ⟨(⟨u, hu⟩, ⟨p, hp⟩), rfl⟩
    have hrow_card : Nat.card (simsRow m T i) =
        ((List.range m).filter fun j ↦ (T.getD (i * m + j) none).isSome).length := by
      let S := (Finset.range m).filter fun j ↦ (T.getD (i * m + j) none).isSome = true
      have hS_card : S.card = ((List.range m).filter fun j ↦
          (T.getD (i * m + j) none).isSome).length := by
        rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)]
        congr 1; ext j; simp [S]
      rw [← hS_card, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      refine Nat.card_congr (Equiv.ofBijective
        (fun σ : simsRow m T i ↦ ⟨(σ.1 ⟨i, hi⟩).val, ?_⟩) ⟨?_, ?_⟩)
      · rcases σ.2 with ⟨j, hj, ul, hul, hσ⟩
        rw [← hσ, (hT.2.2.2 i hi j hj ul hul).2.2.2]
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hj, by simp [List.getD_eq_getElem?_getD, hul]⟩
      · rintro ⟨_, j₁, hj₁, ul₁, hul₁, rfl⟩ ⟨_, j₂, hj₂, ul₂, hul₂, rfl⟩ hEq
        have hj_eq : j₁ = j₂ := by
          have h1 := (hT.2.2.2 i hi j₁ hj₁ ul₁ hul₁).2.2.2
          have h2 := (hT.2.2.2 i hi j₂ hj₂ ul₂ hul₂).2.2.2
          have := congrArg Subtype.val hEq; dsimp only at this; omega
        subst hj_eq
        have hul_eq : ul₁ = ul₂ := Option.some.inj (Option.some.inj (hul₁.symm.trans hul₂))
        subst hul_eq; rfl
      · rintro ⟨j, hjS⟩
        simp only [S, Finset.mem_filter, Finset.mem_range] at hjS
        have hidx_lt : i * m + j < T.length := by
          rw [hT.1]; have := Nat.mul_le_mul_right m (show i + 1 ≤ m by omega)
          rw [Nat.succ_mul] at this; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some] at hjS
        cases hu : T[i * m + j] with
        | none => simp [hu] at hjS
        | some ul =>
          have hul : T[i * m + j]? = some (some ul) := by rw [List.getElem?_eq_getElem hidx_lt, hu]
          exact ⟨⟨permOfList m ul, ⟨j, hjS.1, ul, hul, rfl⟩⟩,
            Subtype.ext (hT.2.2.2 i hi j hjS.1 ul hul).2.2.2⟩
    rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_prod, hrow_card, ih (by omega),
      List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map]
    congr 1; congr 1
    refine List.map_congr_left fun d _ ↦ ?_
    simp only [Function.comp_apply]
    rw [show i + d.succ = m - r + d by dsimp only [i]; omega]

/-- Corollary 2: `tableOrder m (buildSimsTable m gens)` equals `Nat.card (permSubgroupOfGens m
gens)`. -/
theorem tableOrder_buildSimsTable {m : ℕ} {gens : List (List ℕ)}
    (hgens : ∀ l ∈ gens, IsPermList m l) :
    tableOrder m (buildSimsTable m gens) = Nat.card (permSubgroupOfGens m gens) := by
  set T := buildSimsTable m gens
  obtain ⟨hT, _, _⟩ := buildSimsTable_fixed_and_valid hgens
  have haux : ∀ (xs : List ℕ) (a : ℕ), xs.foldl (· * ·) a = a * xs.prod := fun xs ↦ by
    induction xs with
    | nil => intro a; simp
    | cons x xs ih => intro a; simp [ih, mul_assoc]
  have hord : tableOrder m T =
      ((List.range m).map fun i ↦
        ((List.range m).filter fun j ↦ (T.getD (i * m + j) none).isSome).length).prod := by
    unfold tableOrder; simpa using haux _ 1
  rw [hord]
  have hcard := card_simsProd hT m le_rfl
  simp only [Nat.sub_self, Nat.zero_add] at hcard
  rw [← hcard]
  have hstab0 : pointwiseStabilizer (permSubgroupOfGens m gens) { i : Fin m | i.val < 0 } =
      permSubgroupOfGens m gens := by ext σ; simp [mem_pointwiseStabilizer_iff]
  have h0 := simsProd_buildSimsTable_eq_stabilizer hgens (Nat.zero_le m)
  rw [hstab0] at h0
  rw [show simsProdFrom m T m = (permSubgroupOfGens m gens : Set (Equiv.Perm (Fin m))) from by
    simpa [simsProd] using h0]; rfl

/-- Corollary 3: `siftWithSlot` against `buildSimsTable m gens` decides membership in
`permSubgroupOfGens m gens`. -/
theorem siftWithSlot_buildSimsTable_isNone {m : ℕ} {gens : List (List ℕ)}
    (hgens : ∀ l ∈ gens, IsPermList m l) {target : List ℕ} (htarget : IsPermList m target) :
    (siftWithSlot m (buildSimsTable m gens) target).2.isNone = true ↔
      permOfList m target ∈ permSubgroupOfGens m gens := by
  set T := buildSimsTable m gens
  set G := permSubgroupOfGens m gens
  obtain ⟨hT, _, _⟩ := buildSimsTable_fixed_and_valid hgens
  have hP0 : simsProd m T 0 = (G : Set (Equiv.Perm (Fin m))) := by
    have h0 := simsProd_buildSimsTable_eq_stabilizer hgens (Nat.zero_le m)
    have hstab0 : pointwiseStabilizer G { i : Fin m | i.val < 0 } = G := by
      ext σ; simp [mem_pointwiseStabilizer_iff]
    rwa [hstab0] at h0
  obtain ⟨hres_perm, ⟨q, hq_pref, hq_eq⟩, hmatch⟩ := siftWithSlot_spec hT htarget
  cases hslot : (siftWithSlot m T target).2 with
  | none =>
    rw [hslot] at hmatch
    simp only [Option.isNone_none, true_iff]
    rw [← SetLike.mem_coe, ← hP0]; exact hmatch.2
  | some ij =>
    rcases ij with ⟨i, j⟩
    rw [hslot] at hmatch
    obtain ⟨hi, _, hj, hent_none, hfix, hmap⟩ := hmatch
    simp only [Option.isNone_some, Bool.false_eq_true, false_iff]
    intro hmem
    have hqG : q ∈ G := (simsProd_fixes hT (Nat.zero_le m)
      (simsProdPrefix_subset_simsProd hT le_rfl hq_pref)).1
    have hresG : permOfList m (siftWithSlot m T target).1 ∈ G := by
      rw [show permOfList m (siftWithSlot m T target).1 = q⁻¹ * permOfList m target by
        rw [hq_eq, inv_mul_cancel_left]]
      exact G.mul_mem (G.inv_mem hqG) hmem
    have hres_prod : permOfList m (siftWithSlot m T target).1 ∈ simsProd m T i :=
      (simsProd_buildSimsTable_eq_stabilizer hgens hi.le).symm ▸
        mem_pointwiseStabilizer_iff.mpr ⟨hresG, hfix⟩
    rw [simsProd_step T hi] at hres_prod
    rcases hres_prod with ⟨u, ⟨j', hj', ul, hul, rfl⟩, p, hp, hEq⟩
    have hp_fix := (simsProd_fixes hT hi hp).2 ⟨i, hi⟩ (Nat.lt_succ_self i)
    have hj_eq : j' = j := (hT.2.2.2 i hi j' hj' ul hul).2.2.2.symm.trans
      ((show (permOfList m ul ⟨i, hi⟩).val = (permOfList m (siftWithSlot m T target).1 ⟨i, hi⟩).val
        by rw [← hEq, Equiv.Perm.mul_apply, hp_fix]).trans hmap)
    subst hj_eq; rw [hent_none] at hul; cases hul

end SimsAlgebra

end Papers.arxiv_0909_5313

