module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Péter L. Erdős, István Miklós, Zoltán
   Toroczkai, "A simple Havel-Hakimi type algorithm to realize graphical degree sequences of
   directed graphs", arXiv:0905.4913 (v2), https://arxiv.org/abs/0905.4913v2. Original paper
   copyright (c) 2009 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Connectivity
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Fin.Basic

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation

/-!
# Bi-Graphical Realizations, Normal Order, and Reduced Bi-Degree Sequences

This module formalizes the foundational definitions and order-theoretic lemmas of Section 3 of
Péter L. Erdős, István Miklós, and Zoltán Toroczkai,
*A simple Havel--Hakimi type algorithm to realize graphical degree sequences of directed graphs*
(`arXiv:0905.4913v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_0905_4913.IsRealization`, `Papers.arxiv_0905_4913.IsBiGraphical`,
  `Papers.arxiv_0905_4913.IsRealizationZ`, `Papers.arxiv_0905_4913.IsBiGraphicalZ`,
  `Papers.arxiv_0905_4913.NonzeroDegreeSubtype`, `Papers.arxiv_0905_4913.NonzeroActiveVerts`,
  `Papers.arxiv_0905_4913.isBiGraphicalZ_removeZero_iff`,
  `Papers.arxiv_0905_4913.isBiGraphicalZ_nonzeroActiveVerts_iff`
- `Papers.arxiv_0905_4913.DegOrderLe`, `Papers.arxiv_0905_4913.IsNormalOrder`,
  `Papers.arxiv_0905_4913.exists_perm_fixing_last_isNormalOrder`,
  `Papers.arxiv_0905_4913.IsSubsetNormalOrder`, `Papers.arxiv_0905_4913.IsPON`,
  `Papers.arxiv_0905_4913.IsToLeftOf`,
  `Papers.arxiv_0905_4913.IsToLeftOf.card_sdiff_eq_card_sdiff`,
  `Papers.arxiv_0905_4913.IsToLeftOf.sdiff_orderIso_lt`,
  `Papers.arxiv_0905_4913.reducedOut`, `Papers.arxiv_0905_4913.reducedIn`,
  `Papers.arxiv_0905_4913.isBiGraphicalZ_reduced_iff_exists_realization`

## Source correspondence

- `EMT-directedHH09v2.tex` (`arXiv:0905.4913v2`, Section 3):
  - Lines 112--116: `IsRealization`, `IsBiGraphical`, `DegOrderLe`, `IsNormalOrder`,
    `exists_perm_fixing_last_isNormalOrder`.
  - Lines 125--131: `IsRealizationZ`, `IsBiGraphicalZ`, `NonzeroDegreeSubtype`,
    `NonzeroActiveVerts`, `isBiGraphicalZ_removeZero_iff`, `isBiGraphicalZ_nonzeroActiveVerts_iff`.
  - Lines 140--148 (equation (3)): `IsPON`, `IsToLeftOf`,
    `isToLeftOf_benchmark_fin9`, `IsToLeftOf.sdiff_orderIso_lt`.
  - Definition 3 (`\label{reduced}`, equations (4)--(5)): `reducedOut`, `reducedIn`,
    `isBiGraphicalZ_reduced_iff_exists_realization`.
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_0905_4913

/-! ### 1. Bi-Graphical Realizations and Zero-Element Removal -/

section Realizations

/-- A loopless digraph `D` on a finite vertex type `V` realizes `(dOut, dIn)` if every vertex `v`
has out-degree `dOut v` and in-degree `dIn v`. -/
def IsRealization {V : Type*} [Fintype V] (D : Digraph V) (dOut dIn : V → ℕ) : Prop :=
  D.IsLoopless ∧ (∀ v, D.outDegree v = dOut v) ∧ (∀ v, D.inDegree v = dIn v)

/-- Definitional unfolding of `IsRealization`. -/
lemma isRealization_def {V : Type*} [Fintype V] (D : Digraph V) (dOut dIn : V → ℕ) :
    IsRealization D dOut dIn =
      (D.IsLoopless ∧ (∀ v, D.outDegree v = dOut v) ∧ (∀ v, D.inDegree v = dIn v)) := rfl

/-- Characterization of `IsRealization` in terms of looplessness and vertex degrees. -/
@[grind =]
theorem isRealization_iff {V : Type*} [Fintype V] {D : Digraph V} {dOut dIn : V → ℕ} :
    IsRealization D dOut dIn ↔
      D.IsLoopless ∧ (∀ v, D.outDegree v = dOut v) ∧ (∀ v, D.inDegree v = dIn v) := .rfl

/-- Every realization is a loopless digraph. -/
theorem IsRealization.isLoopless {V : Type*} [Fintype V] {D : Digraph V} {dOut dIn : V → ℕ}
    (h : IsRealization D dOut dIn) : D.IsLoopless := h.1

/-- Out-degree of vertex `v` in a realization of `(dOut, dIn)`. -/
theorem IsRealization.outDegree_eq {V : Type*} [Fintype V] {D : Digraph V} {dOut dIn : V → ℕ}
    (h : IsRealization D dOut dIn) (v : V) : D.outDegree v = dOut v := h.2.1 v

/-- In-degree of vertex `v` in a realization of `(dOut, dIn)`. -/
theorem IsRealization.inDegree_eq {V : Type*} [Fintype V] {D : Digraph V} {dOut dIn : V → ℕ}
    (h : IsRealization D dOut dIn) (v : V) : D.inDegree v = dIn v := h.2.2 v

/-- In any realization on `V`, every prescribed out-degree is strictly less than `Fintype.card V`.
-/
theorem IsRealization.outDegree_lt_card {V : Type*} [Fintype V] {D : Digraph V} {dOut dIn : V → ℕ}
    (h : IsRealization D dOut dIn) (v : V) : dOut v < Fintype.card V := by
  classical
  rw [← h.outDegree_eq v, Digraph.outDegree_eq_card_filter]
  refine (Finset.card_le_card (s := _) (t := univ.erase v) fun w hw ↦ ?_).trans_lt ?_
  · exact mem_erase.mpr ⟨(h.isLoopless.ne_of_adj (mem_filter.mp hw).2).symm, mem_univ w⟩
  · rw [Finset.card_erase_of_mem (mem_univ v), Finset.card_univ]
    exact Nat.sub_lt (Fintype.card_pos_iff.mpr ⟨v⟩) Nat.one_pos

/-- In any realization on `V`, every prescribed in-degree is strictly less than `Fintype.card V`. -/
theorem IsRealization.inDegree_lt_card {V : Type*} [Fintype V] {D : Digraph V} {dOut dIn : V → ℕ}
    (h : IsRealization D dOut dIn) (v : V) : dIn v < Fintype.card V := by
  classical
  rw [← h.inDegree_eq v, Digraph.inDegree_eq_card_filter]
  refine (Finset.card_le_card (s := _) (t := univ.erase v) fun u hu ↦ ?_).trans_lt ?_
  · exact mem_erase.mpr ⟨h.isLoopless.ne_of_adj (mem_filter.mp hu).2, mem_univ u⟩
  · rw [Finset.card_erase_of_mem (mem_univ v), Finset.card_univ]
    exact Nat.sub_lt (Fintype.card_pos_iff.mpr ⟨v⟩) Nat.one_pos

/-- Total prescribed out-degree equals total prescribed in-degree in any realization. -/
theorem IsRealization.sum_out_eq_sum_in {V : Type*} [Fintype V] {D : Digraph V} {dOut dIn : V → ℕ}
    (h : IsRealization D dOut dIn) : ∑ v, dOut v = ∑ v, dIn v :=
  (Finset.sum_congr rfl fun v _ ↦ (h.outDegree_eq v).symm).trans
    (D.sum_outDegree_eq_sum_inDegree.trans (Finset.sum_congr rfl fun v _ ↦ h.inDegree_eq v))

/-- Total prescribed out-degree equals the arc count of any realizing digraph. -/
theorem IsRealization.arcCount_eq_sum_out {V : Type*} [Fintype V] {D : Digraph V} {dOut dIn : V → ℕ}
    (h : IsRealization D dOut dIn) : D.arcCount = ∑ v, dOut v :=
  D.sum_outDegree_eq_arcCount.symm.trans (Finset.sum_congr rfl fun v _ ↦ h.outDegree_eq v)

/-- Transporting a realization along a vertex equivalence `e : V ≃ W`. -/
theorem IsRealization.mapEquiv {V W : Type*} [Fintype V] [Fintype W] {D : Digraph V}
    {dOut dIn : V → ℕ} (h : IsRealization D dOut dIn) (e : V ≃ W) :
    IsRealization (D.mapEquiv e) (dOut ∘ e.symm) (dIn ∘ e.symm) := by
  refine ⟨(D.isoMapEquiv e).isLoopless_iff.mp h.isLoopless, fun w ↦ ?_, fun w ↦ ?_⟩
  · simpa using ((D.isoMapEquiv e).outDegree_eq (e.symm w)).trans (h.outDegree_eq (e.symm w))
  · simpa using ((D.isoMapEquiv e).inDegree_eq (e.symm w)).trans (h.inDegree_eq (e.symm w))

/-- Equivalence of `IsRealization` under `Digraph.mapEquiv`. -/
@[simp]
theorem isRealization_mapEquiv_iff {V W : Type*} [Fintype V] [Fintype W] {D : Digraph V}
    {dOut dIn : W → ℕ} (e : V ≃ W) :
    IsRealization (D.mapEquiv e) dOut dIn ↔ IsRealization D (dOut ∘ e) (dIn ∘ e) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hD : (D.mapEquiv e).mapEquiv e.symm = D := by
      rw [← Digraph.mapEquiv_trans, Equiv.self_trans_symm, Digraph.mapEquiv_refl]
    simpa [hD, Function.comp_def] using h.mapEquiv e.symm
  · simpa [Function.comp_def] using h.mapEquiv e

/-- A bi-degree sequence `(dOut, dIn)` on a finite vertex type `V` is bi-graphical if it admits at
least one loopless digraph realization. -/
def IsBiGraphical {V : Type*} [Fintype V] (dOut dIn : V → ℕ) : Prop :=
  ∃ D : Digraph V, IsRealization D dOut dIn

/-- Definitional unfolding of `IsBiGraphical`. -/
lemma isBiGraphical_def {V : Type*} [Fintype V] (dOut dIn : V → ℕ) :
    IsBiGraphical dOut dIn = ∃ D : Digraph V, IsRealization D dOut dIn := rfl

/-- Characterization of `IsBiGraphical` via existence of a realizing digraph. -/
@[grind =]
theorem isBiGraphical_iff {V : Type*} [Fintype V] {dOut dIn : V → ℕ} :
    IsBiGraphical dOut dIn ↔ ∃ D : Digraph V, IsRealization D dOut dIn := .rfl

/-- Bi-graphicality is invariant under reindexing vertices along an equivalence `e : V ≃ W`. -/
@[simp]
theorem isBiGraphical_comp_equiv {V W : Type*} [Fintype V] [Fintype W] (dOut dIn : W → ℕ)
    (e : V ≃ W) : IsBiGraphical (dOut ∘ e) (dIn ∘ e) ↔ IsBiGraphical dOut dIn :=
  ⟨fun ⟨D, hD⟩ ↦ ⟨D.mapEquiv e, (isRealization_mapEquiv_iff e).mpr hD⟩,
    fun ⟨D, hD⟩ ↦ ⟨D.mapEquiv e.symm, by simpa [Function.comp_def] using hD.mapEquiv e.symm⟩⟩

/-- Integer-valued realization predicate on a finite vertex type `V`, guarding formal degree
reductions `d_k^- - 1` against `ℕ`-subtraction truncation at `0`. -/
def IsRealizationZ {V : Type*} [Fintype V] (D : Digraph V) (dOut dIn : V → ℤ) : Prop :=
  D.IsLoopless ∧ (∀ v, (D.outDegree v : ℤ) = dOut v) ∧ (∀ v, (D.inDegree v : ℤ) = dIn v)

/-- Definitional unfolding of `IsRealizationZ`. -/
lemma isRealizationZ_def {V : Type*} [Fintype V] (D : Digraph V) (dOut dIn : V → ℤ) :
    IsRealizationZ D dOut dIn =
      (D.IsLoopless ∧ (∀ v, (D.outDegree v : ℤ) = dOut v) ∧
        (∀ v, (D.inDegree v : ℤ) = dIn v)) := rfl

/-- Characterization of `IsRealizationZ`. -/
@[grind =]
theorem isRealizationZ_iff {V : Type*} [Fintype V] {D : Digraph V} {dOut dIn : V → ℤ} :
    IsRealizationZ D dOut dIn ↔
      D.IsLoopless ∧ (∀ v, (D.outDegree v : ℤ) = dOut v) ∧
        (∀ v, (D.inDegree v : ℤ) = dIn v) := .rfl

/-- For `ℕ`-valued sequences cast to `ℤ`, `IsRealizationZ` agrees with `IsRealization`. -/
@[simp]
theorem isRealizationZ_natCast_iff {V : Type*} [Fintype V] {D : Digraph V} {dOut dIn : V → ℕ} :
    IsRealizationZ D (fun v ↦ (dOut v : ℤ)) (fun v ↦ (dIn v : ℤ)) ↔ IsRealization D dOut dIn := by
  simp [IsRealizationZ, IsRealization]

/-- Integer-valued bi-graphicality of `(dOut, dIn)`. -/
def IsBiGraphicalZ {V : Type*} [Fintype V] (dOut dIn : V → ℤ) : Prop :=
  ∃ D : Digraph V, IsRealizationZ D dOut dIn

/-- Definitional unfolding of `IsBiGraphicalZ`. -/
lemma isBiGraphicalZ_def {V : Type*} [Fintype V] (dOut dIn : V → ℤ) :
    IsBiGraphicalZ dOut dIn = ∃ D : Digraph V, IsRealizationZ D dOut dIn := rfl

/-- Characterization of `IsBiGraphicalZ`. -/
@[grind =]
theorem isBiGraphicalZ_iff {V : Type*} [Fintype V] {dOut dIn : V → ℤ} :
    IsBiGraphicalZ dOut dIn ↔ ∃ D : Digraph V, IsRealizationZ D dOut dIn := .rfl

/-- For `ℕ`-valued sequences cast to `ℤ`, `IsBiGraphicalZ` coincides with `IsBiGraphical`. -/
@[simp]
theorem isBiGraphicalZ_natCast_iff {V : Type*} [Fintype V] {dOut dIn : V → ℕ} :
    IsBiGraphicalZ (fun v ↦ (dOut v : ℤ)) (fun v ↦ (dIn v : ℤ)) ↔ IsBiGraphical dOut dIn := by
  simp [IsBiGraphicalZ, IsBiGraphical]

/-- Every `ℤ`-valued bi-graphical sequence has nonnegative out-degrees and in-degrees. -/
theorem IsBiGraphicalZ.nonneg {V : Type*} [Fintype V] {dOut dIn : V → ℤ}
    (h : IsBiGraphicalZ dOut dIn) (v : V) : 0 ≤ dOut v ∧ 0 ≤ dIn v := by
  rcases h with ⟨D, _, hout, hin⟩
  exact ⟨hout v ▸ Int.natCast_nonneg _, hin v ▸ Int.natCast_nonneg _⟩

/-- Bi-graphicality of `ℤ`-valued sequences is invariant under vertex equivalences. -/
@[simp]
theorem isBiGraphicalZ_comp_equiv {V W : Type*} [Fintype V] [Fintype W] (dOut dIn : W → ℤ)
    (e : V ≃ W) : IsBiGraphicalZ (dOut ∘ e) (dIn ∘ e) ↔ IsBiGraphicalZ dOut dIn := by
  constructor
  · rintro ⟨D, hloop, hout, hin⟩
    refine ⟨D.mapEquiv e, (D.isoMapEquiv e).isLoopless_iff.mp hloop, fun w ↦ ?_, fun w ↦ ?_⟩
    · simpa using (congrArg Nat.cast ((D.isoMapEquiv e).outDegree_eq (e.symm w))).trans
        (hout (e.symm w))
    · simpa using (congrArg Nat.cast ((D.isoMapEquiv e).inDegree_eq (e.symm w))).trans
        (hin (e.symm w))
  · rintro ⟨D, hloop, hout, hin⟩
    refine ⟨D.mapEquiv e.symm, (D.isoMapEquiv e.symm).isLoopless_iff.mp hloop,
      fun v ↦ ?_, fun v ↦ ?_⟩
    · simpa using (congrArg Nat.cast ((D.isoMapEquiv e.symm).outDegree_eq (e v))).trans (hout (e v))
    · simpa using (congrArg Nat.cast ((D.isoMapEquiv e.symm).inDegree_eq (e v))).trans (hin (e v))

/-- The subtype of vertices whose prescribed `ℤ`-valued degrees are not both zero. -/
abbrev NonzeroDegreeSubtype {V : Type*} (dOut dIn : V → ℤ) : Type _ :=
  {v : V // ¬ (dOut v = 0 ∧ dIn v = 0)}

/-- Removing isolated zero-degree vertices `(dOut v = 0 ∧ dIn v = 0)` preserves and reflects
`ℤ`-valued bi-graphicality. -/
theorem isBiGraphicalZ_removeZero_iff {V : Type*} [Fintype V] (dOut dIn : V → ℤ)
    [Fintype (NonzeroDegreeSubtype dOut dIn)] :
    IsBiGraphicalZ (fun x : NonzeroDegreeSubtype dOut dIn ↦ dOut x.1) (fun x ↦ dIn x.1) ↔
      IsBiGraphicalZ dOut dIn := by
  classical
  constructor
  · rintro ⟨D₀, hloop₀, hout₀, hin₀⟩
    let D : Digraph V :=
      ⟨fun u w ↦ ∃ (hu : ¬ (dOut u = 0 ∧ dIn u = 0)) (hw : ¬ (dOut w = 0 ∧ dIn w = 0)),
        D₀.Adj ⟨u, hu⟩ ⟨w, hw⟩⟩
    refine ⟨D, fun v ⟨hv, _, hadj⟩ ↦ hloop₀ ⟨v, hv⟩ hadj, fun v ↦ ?_, fun v ↦ ?_⟩
    · by_cases hv : dOut v = 0 ∧ dIn v = 0
      · have h0 : D.outDegree v = 0 := Digraph.outDegree_eq_zero_iff.mpr fun w ⟨hvw, _, _⟩ ↦ hvw hv
        simp [h0, hv.1]
      · have ho := hout₀ ⟨v, hv⟩; dsimp only at ho; rw [← ho]; congr 1
        rw [Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
        exact Finset.card_bij (fun w hw ↦ ⟨w, ((mem_filter.mp hw).2).choose_spec.choose⟩)
          (fun w hw ↦ by
            rcases (mem_filter.mp hw).2 with ⟨_, _, hadj⟩
            exact mem_filter.mpr ⟨mem_univ _, hadj⟩)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun w hw ↦ ⟨w.1, mem_filter.mpr ⟨mem_univ _, hv, w.2, (mem_filter.mp hw).2⟩, rfl⟩)
    · by_cases hv : dOut v = 0 ∧ dIn v = 0
      · have h0 : D.inDegree v = 0 := Digraph.inDegree_eq_zero_iff.mpr fun u ⟨_, hvu, _⟩ ↦ hvu hv
        simp [h0, hv.2]
      · have hi := hin₀ ⟨v, hv⟩; dsimp only at hi; rw [← hi]; congr 1
        rw [Digraph.inDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
        exact Finset.card_bij (fun u hu ↦ ⟨u, ((mem_filter.mp hu).2).choose⟩)
          (fun u hu ↦ by
            rcases (mem_filter.mp hu).2 with ⟨_, _, hadj⟩
            exact mem_filter.mpr ⟨mem_univ _, hadj⟩)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun u hu ↦ ⟨u.1, mem_filter.mpr ⟨mem_univ _, u.2, hv, (mem_filter.mp hu).2⟩, rfl⟩)
  · rintro ⟨D, hloop, hout, hin⟩
    let D₀ : Digraph (NonzeroDegreeSubtype dOut dIn) := ⟨fun x y ↦ D.Adj x.1 y.1⟩
    have hno_out : ∀ {u w : V}, D.Adj u w → ¬ (dOut u = 0 ∧ dIn u = 0) := fun {u w} hadj ⟨h0, _⟩ ↦
      by have := Digraph.outDegree_pos_iff.mpr ⟨w, hadj⟩; have := hout u; omega
    have hno_in : ∀ {u w : V}, D.Adj u w → ¬ (dOut w = 0 ∧ dIn w = 0) := fun {u w} hadj ⟨_, h0⟩ ↦
      by have := Digraph.inDegree_pos_iff.mpr ⟨u, hadj⟩; have := hin w; omega
    refine ⟨D₀, fun x hx ↦ hloop x.1 hx, fun x ↦ ?_, fun x ↦ ?_⟩
    · dsimp only; rw [← hout x.1]; congr 1
      rw [Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
      exact Finset.card_bij (fun y _ ↦ y.1)
        (fun y hy ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun w hw ↦ ⟨⟨w, hno_in (mem_filter.mp hw).2⟩,
          mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩, rfl⟩)
    · dsimp only; rw [← hin x.1]; congr 1
      rw [Digraph.inDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
      exact Finset.card_bij (fun y _ ↦ y.1)
        (fun y hy ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun u hu ↦ ⟨⟨u, hno_out (mem_filter.mp hu).2⟩,
          mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩, rfl⟩)

/-- The finite set of active (non-isolated) vertices on `Fin N` where `(ΔOut j, ΔIn j) ≠ (0, 0)`.
Its coercion carries an automatic `Fintype` instance without extra decidability binders. -/
def NonzeroActiveVerts {N : ℕ} (ΔOut ΔIn : Fin N → ℤ) : Finset (Fin N) :=
  Finset.univ.filter fun j ↦ decide (¬ (ΔOut j = 0 ∧ ΔIn j = 0))

/-- Membership characterization for `NonzeroActiveVerts`. -/
@[simp, grind =]
theorem mem_nonzeroActiveVerts_iff {N : ℕ} {ΔOut ΔIn : Fin N → ℤ} {j : Fin N} :
    j ∈ NonzeroActiveVerts ΔOut ΔIn ↔ ¬ (ΔOut j = 0 ∧ ΔIn j = 0) := by
  simp only [NonzeroActiveVerts, mem_filter, mem_univ, true_and, decide_eq_true_eq]

/-- Bi-graphicality on `NonzeroActiveVerts ΔOut ΔIn` is equivalent to bi-graphicality of
`(ΔOut, ΔIn)` on `Fin N`. -/
theorem isBiGraphicalZ_nonzeroActiveVerts_iff {N : ℕ} (ΔOut ΔIn : Fin N → ℤ) :
    IsBiGraphicalZ (fun x : NonzeroActiveVerts ΔOut ΔIn ↦ ΔOut x.1) (fun x ↦ ΔIn x.1) ↔
      IsBiGraphicalZ ΔOut ΔIn := by
  let e : (NonzeroActiveVerts ΔOut ΔIn : Type) ≃ NonzeroDegreeSubtype ΔOut ΔIn :=
    { toFun := fun x ↦ ⟨x.1, mem_nonzeroActiveVerts_iff.mp x.2⟩
      invFun := fun x ↦ ⟨x.1, mem_nonzeroActiveVerts_iff.mpr x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let hfin : Fintype (NonzeroDegreeSubtype ΔOut ΔIn) := Fintype.ofEquiv _ e
  rw [← @isBiGraphicalZ_removeZero_iff (Fin N) _ ΔOut ΔIn hfin]
  exact @isBiGraphicalZ_comp_equiv (NonzeroActiveVerts ΔOut ΔIn)
    (NonzeroDegreeSubtype ΔOut ΔIn) _ hfin
    (fun x : NonzeroDegreeSubtype ΔOut ΔIn ↦ ΔOut x.1) (fun x ↦ ΔIn x.1) e

end Realizations

/-! ### 2. Normal Order, PONs, `IsToLeftOf`, and `A`-Reduced BDS -/

section NormalOrderAndPON

/-- Lexicographic degree comparison for normal order: `u` precedes or ties `w` if `dIn w < dIn u`
or `dIn u = dIn w ∧ dOut w ≤ dOut u`. -/
def DegOrderLe {V : Type*} (dOut dIn : V → ℕ) (u w : V) : Prop :=
  dIn w < dIn u ∨ (dIn u = dIn w ∧ dOut w ≤ dOut u)

/-- Definitional unfolding of `DegOrderLe`. -/
lemma degOrderLe_def {V : Type*} (dOut dIn : V → ℕ) (u w : V) :
    DegOrderLe dOut dIn u w = (dIn w < dIn u ∨ (dIn u = dIn w ∧ dOut w ≤ dOut u)) := rfl

/-- Characterization of `DegOrderLe`. -/
@[grind =]
theorem degOrderLe_iff {V : Type*} {dOut dIn : V → ℕ} {u w : V} :
    DegOrderLe dOut dIn u w ↔ dIn w < dIn u ∨ (dIn u = dIn w ∧ dOut w ≤ dOut u) := .rfl

/-- Reflexivity of `DegOrderLe`. -/
@[refl]
theorem DegOrderLe.refl {V : Type*} (dOut dIn : V → ℕ) (u : V) : DegOrderLe dOut dIn u u :=
  .inr ⟨rfl, le_rfl⟩

/-- Transitivity of `DegOrderLe`. -/
theorem DegOrderLe.trans {V : Type*} {dOut dIn : V → ℕ} {u v w : V}
    (huv : DegOrderLe dOut dIn u v) (hvw : DegOrderLe dOut dIn v w) :
    DegOrderLe dOut dIn u w := by
  simp only [degOrderLe_iff] at huv hvw ⊢; omega

/-- Totality of `DegOrderLe`. -/
theorem degOrderLe_total {V : Type*} (dOut dIn : V → ℕ) (u w : V) :
    DegOrderLe dOut dIn u w ∨ DegOrderLe dOut dIn w u := by
  simp only [degOrderLe_iff]; omega

/-- If `DegOrderLe dOut dIn u w` holds, then `dIn w ≤ dIn u`. -/
theorem DegOrderLe.dIn_le {V : Type*} {dOut dIn : V → ℕ} {u w : V}
    (h : DegOrderLe dOut dIn u w) : dIn w ≤ dIn u := by
  rcases h with hlt | ⟨heq, _⟩ <;> omega

/-- If `DegOrderLe dOut dIn u w` and `dIn u = dIn w`, then `dOut w ≤ dOut u`. -/
theorem DegOrderLe.dOut_le_of_dIn_eq {V : Type*} {dOut dIn : V → ℕ} {u w : V}
    (h : DegOrderLe dOut dIn u w) (heq : dIn u = dIn w) : dOut w ≤ dOut u := by
  rcases h with hlt | ⟨_, hout⟩ <;> omega

/-- A bi-degree sequence `(dOut, dIn)` on `Fin (n + 1)` is in normal order if its first `n`
vertices `0, …, n - 1` satisfy `DegOrderLe dOut dIn ⟨i, _⟩ ⟨i + 1, _⟩` for all `i + 1 < n` (making
no ordering assumption on the last vertex `Fin.last n`). -/
def IsNormalOrder {n : ℕ} (dOut dIn : Fin (n + 1) → ℕ) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < n), DegOrderLe dOut dIn ⟨i, by omega⟩ ⟨i + 1, by omega⟩

/-- Definitional unfolding of `IsNormalOrder`. -/
lemma isNormalOrder_def {n : ℕ} (dOut dIn : Fin (n + 1) → ℕ) :
    IsNormalOrder dOut dIn =
      ∀ (i : ℕ) (hi : i + 1 < n), DegOrderLe dOut dIn ⟨i, by omega⟩ ⟨i + 1, by omega⟩ := rfl

/-- Pairwise characterization of `IsNormalOrder` across all pairs `u < w` before `Fin.last n`. -/
theorem isNormalOrder_iff_forall_lt {n : ℕ} {dOut dIn : Fin (n + 1) → ℕ} :
    IsNormalOrder dOut dIn ↔
      ∀ u w : Fin (n + 1), u < w → w ≠ Fin.last n → DegOrderLe dOut dIn u w := by
  refine ⟨fun h u w huw hw ↦ ?_, fun h i hi ↦ h ⟨i, by omega⟩ ⟨i + 1, by omega⟩
    (by simp [Fin.lt_def]) (fun heq ↦ by have := congrArg Fin.val heq; simp at this; omega)⟩
  have hw_lt : w.1 < n := by
    have := w.2; have : w.1 ≠ n := fun heq ↦ hw (Fin.ext heq); omega
  obtain ⟨d, hd⟩ : ∃ d : ℕ, w.1 = u.1 + (d + 1) := ⟨w.1 - u.1 - 1, by omega⟩
  have hstep : ∀ k : ℕ, (hk : u.1 + k < n) → DegOrderLe dOut dIn u ⟨u.1 + k, by omega⟩ := by
    intro k; induction k with
    | zero =>
      intro _
      have heq : (⟨u.1 + 0, by omega⟩ : Fin (n + 1)) = u := Fin.ext (Nat.add_zero u.1)
      rw [heq]
    | succ k ih => intro hk; exact (ih (by omega)).trans (h (u.1 + k) (by omega))
  have hw_eq : (⟨u.1 + (d + 1), by omega⟩ : Fin (n + 1)) = w := Fin.ext hd.symm
  exact hw_eq ▸ hstep (d + 1) (hd ▸ hw_lt)

/-- Every bi-degree sequence on `Fin (n + 1)` can be arranged into normal order by a permutation
fixing `Fin.last n`. -/
theorem exists_perm_fixing_last_isNormalOrder {n : ℕ} (dOut dIn : Fin (n + 1) → ℕ) :
    ∃ σ : Equiv.Perm (Fin (n + 1)),
      σ (Fin.last n) = Fin.last n ∧ IsNormalOrder (dOut ∘ σ) (dIn ∘ σ) := by
  let key : Fin n → ℕ ×ₗ ℕ := fun i ↦ toLex (dIn i.castSucc, dOut i.castSucc)
  let τ : Equiv.Perm (Fin n) := Tuple.sortDesc key
  let σ : Equiv.Perm (Fin (n + 1)) :=
    { toFun := Fin.lastCases (Fin.last n) (fun i ↦ (τ i).castSucc)
      invFun := Fin.lastCases (Fin.last n) (fun i ↦ (τ.symm i).castSucc)
      left_inv := fun x ↦ Fin.lastCases (by simp) (fun i ↦ by simp) x
      right_inv := fun x ↦ Fin.lastCases (by simp) (fun i ↦ by simp) x }
  refine ⟨σ, by simp [σ], fun i hi ↦ ?_⟩
  let a : Fin n := ⟨i, by omega⟩
  let b : Fin n := ⟨i + 1, hi⟩
  have hle : key (τ b) ≤ key (τ a) := Tuple.antitone_sortDesc key (Fin.le_def.mpr (Nat.le_succ i))
  change DegOrderLe (dOut ∘ σ) (dIn ∘ σ) a.castSucc b.castSucc
  have hσa : σ a.castSucc = (τ a).castSucc := by simp [σ]
  have hσb : σ b.castSucc = (τ b).castSucc := by simp [σ]
  simp only [Function.comp_apply, hσa, hσb, degOrderLe_iff]
  exact (Prod.Lex.le_iff.mp hle).imp id fun ⟨heq, hout⟩ ↦ ⟨heq.symm, hout⟩

/-- A subset `S ⊆ Fin (n + 1)` of vertices is in normal order when `u < w` in `S` implies
`DegOrderLe dOut dIn u w`. -/
def IsSubsetNormalOrder {n : ℕ} (dOut dIn : Fin (n + 1) → ℕ) (S : Finset (Fin (n + 1))) : Prop :=
  ∀ u ∈ S, ∀ w ∈ S, u < w → DegOrderLe dOut dIn u w

/-- Definitional unfolding of `IsSubsetNormalOrder`. -/
lemma isSubsetNormalOrder_def {n : ℕ} (dOut dIn : Fin (n + 1) → ℕ) (S : Finset (Fin (n + 1))) :
    IsSubsetNormalOrder dOut dIn S = ∀ u ∈ S, ∀ w ∈ S, u < w → DegOrderLe dOut dIn u w := rfl

/-- Subset normal order is downward closed under `Finset` inclusion. -/
theorem IsSubsetNormalOrder.mono {n : ℕ} {dOut dIn : Fin (n + 1) → ℕ}
    {S T : Finset (Fin (n + 1))} (hST : S ⊆ T) (hT : IsSubsetNormalOrder dOut dIn T) :
    IsSubsetNormalOrder dOut dIn S :=
  fun u hu w hw huw ↦ hT u (hST hu) w (hST hw) huw

/-- Normal order on `Fin (n + 1)` is equivalent to `IsSubsetNormalOrder` on
`Finset.univ.erase (Fin.last n)`. -/
theorem isNormalOrder_iff_isSubsetNormalOrder_erase_last {n : ℕ} {dOut dIn : Fin (n + 1) → ℕ} :
    IsNormalOrder dOut dIn ↔ IsSubsetNormalOrder dOut dIn (Finset.univ.erase (Fin.last n)) := by
  rw [isNormalOrder_iff_forall_lt]
  refine ⟨fun h u _ w hw huw ↦ h u w huw (mem_erase.mp hw).1, fun h u w huw hw ↦ ?_⟩
  have hu_ne : u ≠ Fin.last n := fun heq ↦ (Fin.le_last w).not_gt (heq ▸ huw)
  exact h u (mem_erase.mpr ⟨hu_ne, mem_univ u⟩) w (mem_erase.mpr ⟨hw, mem_univ w⟩) huw

/-- Any subset not containing `Fin.last n` inherits `IsSubsetNormalOrder` from `IsNormalOrder`. -/
theorem IsNormalOrder.isSubsetNormalOrder {n : ℕ} {dOut dIn : Fin (n + 1) → ℕ}
    (h : IsNormalOrder dOut dIn) {S : Finset (Fin (n + 1))} (hlast : Fin.last n ∉ S) :
    IsSubsetNormalOrder dOut dIn S := by
  refine (isNormalOrder_iff_isSubsetNormalOrder_erase_last.mp h).mono fun x hx ↦ ?_
  exact mem_erase.mpr ⟨fun heq ↦ hlast (heq ▸ hx), mem_univ x⟩

/-- A possible out-neighborhood (PON) of the last vertex `Fin.last n` is a subset `A` of
`Fin (n + 1) \ {Fin.last n}` of cardinality `dOut (Fin.last n)`. -/
def IsPON {n : ℕ} (dOut : Fin (n + 1) → ℕ) (A : Finset (Fin (n + 1))) : Prop :=
  Fin.last n ∉ A ∧ #A = dOut (Fin.last n)

/-- Definitional unfolding of `IsPON`. -/
lemma isPON_def {n : ℕ} (dOut : Fin (n + 1) → ℕ) (A : Finset (Fin (n + 1))) :
    IsPON dOut A = (Fin.last n ∉ A ∧ #A = dOut (Fin.last n)) := rfl

/-- Characterization of `IsPON`. -/
@[grind =]
theorem isPON_iff {n : ℕ} {dOut : Fin (n + 1) → ℕ} {A : Finset (Fin (n + 1))} :
    IsPON dOut A ↔ Fin.last n ∉ A ∧ #A = dOut (Fin.last n) := .rfl

/-- Every PON of `Fin.last n` has prescribed out-degree `dOut (Fin.last n) ≤ n`. -/
theorem IsPON.dOut_last_le {n : ℕ} {dOut : Fin (n + 1) → ℕ} {A : Finset (Fin (n + 1))}
    (hA : IsPON dOut A) : dOut (Fin.last n) ≤ n := by
  rw [← hA.2]
  have hsub : A ⊆ Finset.univ.erase (Fin.last n) := fun x hx ↦
    mem_erase.mpr ⟨fun heq ↦ hA.1 (heq ▸ hx), mem_univ x⟩
  exact (Finset.card_le_card hsub).trans_eq (by simp)

/-- Partial order `B ≼ A` ("`B` is to the left of `A`") on equal-cardinality subsets of `Fin N`,
comparing their increasingly sorted index tuples coordinatewise. -/
def IsToLeftOf {N : ℕ} (B A : Finset (Fin N)) : Prop :=
  ∃ h : #B = #A, ∀ j : Fin #B, B.orderEmbOfFin rfl j ≤ A.orderEmbOfFin h.symm j

/-- Definitional unfolding of `IsToLeftOf`. -/
lemma isToLeftOf_def {N : ℕ} (B A : Finset (Fin N)) :
    IsToLeftOf B A =
      ∃ h : #B = #A, ∀ j : Fin #B, B.orderEmbOfFin rfl j ≤ A.orderEmbOfFin h.symm j := rfl

/-- Reflexivity of `IsToLeftOf`. -/
@[refl]
theorem IsToLeftOf.refl {N : ℕ} (A : Finset (Fin N)) : IsToLeftOf A A :=
  ⟨rfl, fun _ ↦ le_rfl⟩

/-- Transitivity of `IsToLeftOf`. -/
theorem IsToLeftOf.trans {N : ℕ} {C B A : Finset (Fin N)}
    (hCB : IsToLeftOf C B) (hBA : IsToLeftOf B A) : IsToLeftOf C A := by
  rcases hCB with ⟨h1, hle1⟩; rcases hBA with ⟨h2, hle2⟩
  refine ⟨h1.trans h2, fun j ↦ (hle1 j).trans ?_⟩
  let j' : Fin #B := Fin.cast h1 j
  have hj : B.orderEmbOfFin h1.symm j = B.orderEmbOfFin rfl j' := by
    simp [Finset.orderEmbOfFin_apply, j']
  have ha : A.orderEmbOfFin (h1.trans h2).symm j = A.orderEmbOfFin h2.symm j' := by
    simp [Finset.orderEmbOfFin_apply, j']
  rw [hj, ha]; exact hle2 j'

/-- Antisymmetry of `IsToLeftOf`. -/
theorem IsToLeftOf.antisymm {N : ℕ} {B A : Finset (Fin N)}
    (hBA : IsToLeftOf B A) (hAB : IsToLeftOf A B) : B = A := by
  rcases hBA with ⟨h1, hle1⟩; rcases hAB with ⟨h2, hle2⟩
  have hfun : (B.orderEmbOfFin rfl : Fin #B → Fin N) = A.orderEmbOfFin h1.symm := by
    funext j; apply le_antisymm (hle1 j)
    let j' : Fin #A := Fin.cast h1 j
    have ha : A.orderEmbOfFin h1.symm j = A.orderEmbOfFin rfl j' := by
      simp [Finset.orderEmbOfFin_apply, j']
    have hb : B.orderEmbOfFin rfl j = B.orderEmbOfFin h2.symm j' := by
      simp [Finset.orderEmbOfFin_apply, j']
    rw [ha, hb]; exact hle2 j'
  rw [← Finset.image_orderEmbOfFin_univ B rfl, ← Finset.image_orderEmbOfFin_univ A h1.symm, hfun]

/-- Concrete 9-vertex example from the paper: `{0, 1, 5, 6}` (representing `{v₁, v₂, v₆, v₇}`)
is to the left of `{1, 3, 5, 8}` (representing `{v₂, v₄, v₆, v₉}`). -/
theorem isToLeftOf_benchmark_fin9 :
    IsToLeftOf ({0, 1, 5, 6} : Finset (Fin 9)) ({1, 3, 5, 8} : Finset (Fin 9)) := by
  let B : Finset (Fin 9) := {0, 1, 5, 6}
  let A : Finset (Fin 9) := {1, 3, 5, 8}
  have hB : #B = 4 := by decide
  have hA : #A = 4 := by decide
  refine ⟨hB.trans hA.symm, ?_⟩
  let fB : Fin 4 → Fin 9 := ![0, 1, 5, 6]
  let fA : Fin 4 → Fin 9 := ![1, 3, 5, 8]
  have hfB : fB = B.orderEmbOfFin hB := Finset.orderEmbOfFin_unique hB (by decide) (by decide)
  have hfA : fA = A.orderEmbOfFin hA := Finset.orderEmbOfFin_unique hA (by decide) (by decide)
  have hle4 : ∀ i : Fin 4, fB i ≤ fA i := by decide
  intro j
  let j4 : Fin 4 := Fin.cast hB j
  have eqB : B.orderEmbOfFin rfl j = fB j4 := by rw [hfB]; simp [Finset.orderEmbOfFin_apply, j4]
  have eqA : A.orderEmbOfFin (hB.trans hA.symm).symm j = fA j4 := by
    rw [hfA]; simp [Finset.orderEmbOfFin_apply, j4]
  rw [eqB, eqA]; exact hle4 j4

/-- Equal-cardinality sets have equal-cardinality symmetric set differences `#(C \ A) = #(A \ C)`.
-/
theorem IsToLeftOf.card_sdiff_eq_card_sdiff {N : ℕ} {C A : Finset (Fin N)}
    (hCA : IsToLeftOf C A) : #(C \ A) = #(A \ C) := by
  rcases hCA with ⟨hcard, _⟩
  have h1 := Finset.card_sdiff_add_card_inter C A
  have h2 := Finset.card_sdiff_add_card_inter A C
  rw [Finset.inter_comm] at h2; omega

private lemma card_filter_le_eq_card_orderEmb {N k : ℕ} (S : Finset (Fin N)) (hS : #S = k)
    (x : Fin N) :
    #(S.filter (· ≤ x)) = #(univ.filter fun j : Fin k ↦ S.orderEmbOfFin hS j ≤ x) := by
  refine Finset.card_bij (fun s hs ↦ (S.orderIsoOfFin hS).symm ⟨s, (mem_filter.mp hs).1⟩)
    (fun s hs ↦ by
      simp only [mem_filter, mem_univ, true_and]
      have hval : S.orderEmbOfFin hS ((S.orderIsoOfFin hS).symm ⟨s, (mem_filter.mp hs).1⟩) = s := by
        rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
      rw [hval]; exact (mem_filter.mp hs).2)
    (fun s₁ _ s₂ _ heq ↦ by simpa using congrArg (S.orderIsoOfFin hS) heq)
    (fun j hj ↦ ⟨S.orderEmbOfFin hS j,
      mem_filter.mpr ⟨Finset.orderEmbOfFin_mem S hS j, (mem_filter.mp hj).2⟩, by
      apply (S.orderIsoOfFin hS).injective; ext; simp⟩)

/-- Counting characterization of `IsToLeftOf`: if `C` is to the left of `A`, then for every
threshold `x`, `C` contains at least as many elements `≤ x` as `A` does. -/
theorem IsToLeftOf.card_filter_le_ge {N : ℕ} {C A : Finset (Fin N)}
    (hCA : IsToLeftOf C A) (x : Fin N) :
    #(A.filter (· ≤ x)) ≤ #(C.filter (· ≤ x)) := by
  rcases hCA with ⟨hcard, hle⟩
  rw [card_filter_le_eq_card_orderEmb A hcard.symm x, card_filter_le_eq_card_orderEmb C rfl x]
  refine Finset.card_le_card fun j hj ↦ ?_
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  exact (hle j).trans hj

/-- Key monotone pairing lemma: when `IsToLeftOf C A`, the unique order isomorphism between
`C \ A` and `A \ C` maps every element `x ∈ C \ A` to a strictly larger element `(φ x).1 > x.1`. -/
theorem IsToLeftOf.sdiff_orderIso_lt {N : ℕ} {C A : Finset (Fin N)} (hCA : IsToLeftOf C A) :
    let φ : (C \ A : Finset (Fin N)) ≃o (A \ C : Finset (Fin N)) :=
      ((C \ A).orderIsoOfFin rfl).symm.trans
        ((A \ C).orderIsoOfFin hCA.card_sdiff_eq_card_sdiff.symm)
    ∀ x : (C \ A : Finset (Fin N)), x.1 < (φ x).1 := by
  intro φ x
  by_contra hnot; push Not at hnot
  let y : (A \ C : Finset (Fin N)) := φ x
  have hyx : y.1 ≤ x.1 := hnot
  let idx : Fin #(C \ A) := ((C \ A).orderIsoOfFin rfl).symm x
  have hy_eq : y = (A \ C).orderIsoOfFin hCA.card_sdiff_eq_card_sdiff.symm idx := rfl
  have hx_eq : ((C \ A).orderIsoOfFin rfl idx).1 = x.1 := by simp [idx]
  have hCA_le : #((C \ A).filter (· ≤ x.1)) = idx.1 + 1 := by
    rw [card_filter_le_eq_card_orderEmb (C \ A) rfl x.1]
    have hset : (univ.filter fun j : Fin #(C \ A) ↦ (C \ A).orderEmbOfFin rfl j ≤ x.1) =
        Finset.Iic idx := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_Iic]
      rw [← hx_eq, Finset.coe_orderIsoOfFin_apply, OrderEmbedding.le_iff_le]
    rw [hset, Fin.card_Iic]
  have hne : y.1 ≠ x.1 := fun heq ↦
    (mem_sdiff.mp x.2).2 (heq ▸ (mem_sdiff.mp y.2).1)
  have hylt : y.1 < x.1 := lt_of_le_of_ne hyx hne
  have hCA_y : #((C \ A).filter (· ≤ y.1)) ≤ idx.1 := by
    have hsub : (C \ A).filter (· ≤ y.1) ⊆ ((C \ A).filter (· ≤ x.1)).erase x.1 := fun c hc ↦ by
      rcases mem_filter.mp hc with ⟨hc_mem, hcy⟩
      exact mem_erase.mpr ⟨fun hcx ↦ (not_le_of_gt hylt) (hcx ▸ hcy),
        mem_filter.mpr ⟨hc_mem, hcy.trans hylt.le⟩⟩
    have hx_mem : x.1 ∈ (C \ A).filter (· ≤ x.1) := mem_filter.mpr ⟨x.2, le_rfl⟩
    have hle := (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hx_mem)
    omega
  have hAC_y : idx.1 + 1 ≤ #((A \ C).filter (· ≤ y.1)) := by
    rw [card_filter_le_eq_card_orderEmb (A \ C) hCA.card_sdiff_eq_card_sdiff.symm y.1]
    have hsub : Finset.Iic idx ⊆
        univ.filter fun j : Fin #(C \ A) ↦
          (A \ C).orderEmbOfFin hCA.card_sdiff_eq_card_sdiff.symm j ≤ y.1 := fun j hj ↦ by
      simp only [mem_Iic] at hj; simp only [mem_filter, mem_univ, true_and]
      rw [hy_eq, Finset.coe_orderIsoOfFin_apply]
      exact ((A \ C).orderEmbOfFin hCA.card_sdiff_eq_card_sdiff.symm).monotone hj
    exact (Fin.card_Iic idx).symm.trans_le (Finset.card_le_card hsub)
  have hsplitA : #(A.filter (· ≤ y.1)) =
      #((A \ C).filter (· ≤ y.1)) + #((A ∩ C).filter (· ≤ y.1)) := by
    have hdisj := Disjoint.mono (filter_subset (· ≤ y.1) _) (filter_subset (· ≤ y.1) _)
      (disjoint_sdiff_inter A C)
    have hunion : (A \ C).filter (· ≤ y.1) ∪ (A ∩ C).filter (· ≤ y.1) = A.filter (· ≤ y.1) := by
      ext z; simp only [mem_union, mem_filter, mem_sdiff, mem_inter]; tauto
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hsplitC : #(C.filter (· ≤ y.1)) =
      #((C \ A).filter (· ≤ y.1)) + #((A ∩ C).filter (· ≤ y.1)) := by
    have hdisj : Disjoint ((C \ A).filter (· ≤ y.1)) ((A ∩ C).filter (· ≤ y.1)) := by
      rw [Finset.inter_comm A C]
      exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) (disjoint_sdiff_inter C A)
    have hunion : (C \ A).filter (· ≤ y.1) ∪ (A ∩ C).filter (· ≤ y.1) = C.filter (· ≤ y.1) := by
      ext z; simp only [mem_union, mem_filter, mem_sdiff, mem_inter]; tauto
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have htot := hCA.card_filter_le_ge y.1
  omega

/-- Out-degree vector `d⁺|_A` of the `A`-reduced bi-degree sequence, zeroing out `Fin.last n` and
preserving `dOut k` for `k ≠ Fin.last n`. -/
def reducedOut {n : ℕ} (dOut : Fin (n + 1) → ℕ) : Fin (n + 1) → ℤ :=
  fun k ↦ if k = Fin.last n then 0 else (dOut k : ℤ)

/-- Definitional unfolding of `reducedOut`. -/
lemma reducedOut_def {n : ℕ} (dOut : Fin (n + 1) → ℕ) :
    reducedOut dOut = fun k ↦ if k = Fin.last n then 0 else (dOut k : ℤ) := rfl

/-- Evaluation of `reducedOut`. -/
@[simp, grind =]
theorem reducedOut_apply {n : ℕ} (dOut : Fin (n + 1) → ℕ) (k : Fin (n + 1)) :
    reducedOut dOut k = if k = Fin.last n then 0 else (dOut k : ℤ) := rfl

/-- In-degree vector `d⁻|_A` of the `A`-reduced bi-degree sequence, subtracting `1` on `A`. -/
def reducedIn {n : ℕ} (dIn : Fin (n + 1) → ℕ) (A : Finset (Fin (n + 1))) : Fin (n + 1) → ℤ :=
  fun k ↦ if k ∈ A then (dIn k : ℤ) - 1 else (dIn k : ℤ)

/-- Definitional unfolding of `reducedIn`. -/
lemma reducedIn_def {n : ℕ} (dIn : Fin (n + 1) → ℕ) (A : Finset (Fin (n + 1))) :
    reducedIn dIn A = fun k ↦ if k ∈ A then (dIn k : ℤ) - 1 else (dIn k : ℤ) := rfl

/-- Evaluation of `reducedIn`. -/
@[simp, grind =]
theorem reducedIn_apply {n : ℕ} (dIn : Fin (n + 1) → ℕ) (A : Finset (Fin (n + 1)))
    (k : Fin (n + 1)) :
    reducedIn dIn A k = if k ∈ A then (dIn k : ℤ) - 1 else (dIn k : ℤ) := rfl

/-- Star-extension equivalence for `A`-reduced bi-degree sequences: when `IsPON dOut A`, the
`A`-reduced sequence is bi-graphical if and only if `(dOut, dIn)` admits a realization in which
`Fin.last n` has out-neighborhood `A`. -/
theorem isBiGraphicalZ_reduced_iff_exists_realization {n : ℕ} (dOut dIn : Fin (n + 1) → ℕ)
    {A : Finset (Fin (n + 1))} (hA : IsPON dOut A) :
    IsBiGraphicalZ (reducedOut dOut) (reducedIn dIn A) ↔
      ∃ D : Digraph (Fin (n + 1)),
        IsRealization D dOut dIn ∧ ∀ w, D.Adj (Fin.last n) w ↔ w ∈ A := by
  classical
  constructor
  · rintro ⟨D₀, hloop₀, hout₀, hin₀⟩
    have hno_last : ∀ w, ¬ D₀.Adj (Fin.last n) w :=
      Digraph.outDegree_eq_zero_iff.mp (by simpa using hout₀ (Fin.last n))
    let D : Digraph (Fin (n + 1)) := ⟨fun u w ↦ D₀.Adj u w ∨ (u = Fin.last n ∧ w ∈ A)⟩
    have hloop : D.IsLoopless := fun v hv ↦
      hv.elim (hloop₀ v) (fun ⟨heq, hmem⟩ ↦ hA.1 (heq ▸ hmem))
    refine ⟨D, ⟨hloop, fun v ↦ ?_, fun v ↦ ?_⟩, fun w ↦ by simp [D, hno_last w]⟩
    · by_cases hv : v = Fin.last n
      · subst hv; rw [Digraph.outDegree_eq_card_filter, ← hA.2]
        congr 1; ext w; simp [D, hno_last w]
      · have hfilt : (univ.filter fun w ↦ D.Adj v w) = univ.filter fun w ↦ D₀.Adj v w := by
          ext w; simp [D, hv]
        have hz := hout₀ v; simp only [reducedOut_apply, hv, ↓reduceIte, Nat.cast_inj] at hz
        rw [Digraph.outDegree_eq_card_filter, hfilt, ← Digraph.outDegree_eq_card_filter, hz]
    · by_cases hv : v ∈ A
      · have hfilt : (univ.filter fun u ↦ D.Adj u v) =
            insert (Fin.last n) (univ.filter fun u ↦ D₀.Adj u v) := by ext u; simp [D, hv, or_comm]
        have hz := hin₀ v; simp only [reducedIn_apply, hv, ↓reduceIte] at hz
        have hcard : D.inDegree v = D₀.inDegree v + 1 := by
          rw [Digraph.inDegree_eq_card_filter, Digraph.inDegree_eq_card_filter, hfilt,
            Finset.card_insert_of_notMem (by simp [hno_last v])]
        omega
      · have hfilt : (univ.filter fun u ↦ D.Adj u v) = univ.filter fun u ↦ D₀.Adj u v := by
          ext u; simp [D, hv]
        have hz := hin₀ v; simp only [reducedIn_apply, hv, ↓reduceIte, Nat.cast_inj] at hz
        have hcard : D.inDegree v = D₀.inDegree v := by
          rw [Digraph.inDegree_eq_card_filter, Digraph.inDegree_eq_card_filter, hfilt]
        omega
  · rintro ⟨D, ⟨hloop, hout, hin⟩, hlast⟩
    let D₀ : Digraph (Fin (n + 1)) := ⟨fun u w ↦ D.Adj u w ∧ u ≠ Fin.last n⟩
    refine ⟨D₀, fun v hv ↦ hloop v hv.1, fun v ↦ ?_, fun v ↦ ?_⟩
    · by_cases hv : v = Fin.last n
      · subst hv
        have h0 : D₀.outDegree (Fin.last n) = 0 :=
          Digraph.outDegree_eq_zero_iff.mpr fun _ h ↦ h.2 rfl
        simp [h0]
      · simp only [reducedOut_apply, hv, ↓reduceIte, Nat.cast_inj]
        rw [← hout v, Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
        congr 1; ext w; simp [D₀, hv]
    · by_cases hv : v ∈ A
      · simp only [reducedIn_apply, hv, ↓reduceIte]
        have hadj_last : D.Adj (Fin.last n) v := (hlast v).mpr hv
        have hfilt : (univ.filter fun u ↦ D.Adj u v) =
            insert (Fin.last n) (univ.filter fun u ↦ D₀.Adj u v) := by
          ext u; by_cases hu : u = Fin.last n <;> simp [D₀, hu, hadj_last]
        have hcard : D.inDegree v = D₀.inDegree v + 1 := by
          rw [Digraph.inDegree_eq_card_filter, Digraph.inDegree_eq_card_filter, hfilt,
            Finset.card_insert_of_notMem (by simp [D₀])]
        have hd := hin v; omega
      · simp only [reducedIn_apply, hv, ↓reduceIte, Nat.cast_inj]
        have hnot_last : ¬ D.Adj (Fin.last n) v := fun h ↦ hv ((hlast v).mp h)
        rw [← hin v, Digraph.inDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
        congr 1; ext u; simp only [mem_filter, mem_univ, true_and, D₀]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun heq ↦ hnot_last (heq ▸ h)⟩⟩

end NormalOrderAndPON

end Papers.arxiv_0905_4913
