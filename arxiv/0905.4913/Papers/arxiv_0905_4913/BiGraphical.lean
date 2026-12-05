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

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.List.Chain
public import Papers.arxiv_0905_4913.BiDegreeDefs

/-!
# Directed Edge Swaps and the Directed Havel--Hakimi Theorem

This module formalizes directed two-edge and three-edge swaps, the possible-out-neighborhood (PON)
exchange and leftward-shift lemmas, and the directed Havel--Hakimi characterization of Section 3 of
Péter L. Erdős, István Miklós, and Zoltán Toroczkai,
*A simple Havel--Hakimi type algorithm to realize graphical degree sequences of directed graphs*
(`arXiv:0905.4913v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_0905_4913.addOutStar`, `Papers.arxiv_0905_4913.IsTwoEdgeSwap`,
  `Papers.arxiv_0905_4913.IsThreeEdgeSwap`, `Papers.arxiv_0905_4913.IsDirectedEdgeSwap`
- `Papers.arxiv_0905_4913.exists_realization_swap_of_pon_exchange`,
  `Papers.arxiv_0905_4913.isBiGraphicalZ_reduced_of_pon_exchange`,
  `Papers.arxiv_0905_4913.exists_swap_chain_of_isToLeftOf`,
  `Papers.arxiv_0905_4913.isBiGraphicalZ_reduced_of_isToLeftOf`
- `Papers.arxiv_0905_4913.newHHOut`, `Papers.arxiv_0905_4913.newHHIn`,
  `Papers.arxiv_0905_4913.initialPON`,
  `Papers.arxiv_0905_4913.isBiGraphical_iff_le_and_newHH`,
  `Papers.arxiv_0905_4913.isBiGraphical_iff_newHH`,
  `Papers.arxiv_0905_4913.newHH_unbounded_counterexample_fin4`,
  `Papers.arxiv_0905_4913.newHH_intended_domain_witness_fin4`

## Source correspondence

- `EMT-directedHH09v2.tex` (`arXiv:0905.4913v2`, Section 3):
  - Theorem 2 (`\label{tm:newHH}`, equations (1)--(2)): `newHHOut`, `newHHIn`,
    `initialPON`, `isBiGraphical_iff_newHH`, `isBiGraphical_iff_le_and_newHH`.
  - Lemma 4 (`\label{lm:left}`, equations (6)--(7)) and Observation 5 (`\label{observ}`,
    lines 171--200): `IsTwoEdgeSwap`, `IsThreeEdgeSwap`, `IsDirectedEdgeSwap`,
    `exists_realization_swap_of_pon_exchange`, `isBiGraphicalZ_reduced_of_pon_exchange`.
  - Lemma 6 (`\label{lm:left2}`, lines 202--208): `exists_swap_chain_of_isToLeftOf`,
    `isBiGraphicalZ_reduced_of_isToLeftOf`.

## Formalization notes

- In Theorem 2 (`arXiv:0905.4913v2`, lines 118--132), the condition $k \le d_n^+$ in equation (2)
  subtracts $1$ from $\min(d_n^+, n)$ in-degrees when evaluated on $\{1, \dots, n\}$; if
  $d_n^+ \ge n$ (even when $\sum_j d_j^+ = \sum_j d_j^-$), the reduced sequence
  $(\Delta^+, \Delta^-)$ can be bi-graphical while $(d^+, d^-)$ is not realizable by any loopless
  digraph on $n$ vertices (for instance on $n = 4$ with $d^+ = (0, 1, 2, 4)$ and
  $d^- = (3, 2, 1, 1)$, formalized in `newHH_unbounded_counterexample_fin4`). Adding the natural
  out-degree bound $d_n^+ \le n - 1$ (`dOut (Fin.last n) ≤ n` on `Fin (n + 1)`) yields the exact
  equivalence `isBiGraphical_iff_newHH` (and unconditionally `isBiGraphical_iff_le_and_newHH`).
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_0905_4913

/-! ### 1. Directed Two-Edge and Three-Edge Swaps -/

section DirectedSwaps

/-- Add the directed out-star `{(v, w) | w ∈ A}` from vertex `v` to `A` to a digraph `D`. -/
def addOutStar {V : Type*} (D : Digraph V) (v : V) (A : Set V) : Digraph V where
  Adj x y := D.Adj x y ∨ (x = v ∧ y ∈ A)

/-- Definitional unfolding of `addOutStar`. -/
lemma addOutStar_def {V : Type*} (D : Digraph V) (v : V) (A : Set V) :
    addOutStar D v A = ⟨fun x y ↦ D.Adj x y ∨ (x = v ∧ y ∈ A)⟩ := rfl

/-- Adjacency characterization for `addOutStar`. -/
@[simp, grind =]
theorem addOutStar_adj {V : Type*} (D : Digraph V) (v : V) (A : Set V) (x y : V) :
    (addOutStar D v A).Adj x y ↔ D.Adj x y ∨ (x = v ∧ y ∈ A) := .rfl

/-- Directed two-edge swap transforming `D` into `D'` by replacing two independent non-loop arcs
`(u₁, w₁)` and `(u₂, w₂)` with the non-loop cross arcs `(u₁, w₂)` and `(u₂, w₁)`. -/
def IsTwoEdgeSwap {V : Type*} (D D' : Digraph V) : Prop :=
  ∃ u₁ u₂ w₁ w₂ : V,
    u₁ ≠ u₂ ∧ w₁ ≠ w₂ ∧ u₁ ≠ w₁ ∧ u₂ ≠ w₂ ∧ u₁ ≠ w₂ ∧ u₂ ≠ w₁ ∧
    D.Adj u₁ w₁ ∧ D.Adj u₂ w₂ ∧ ¬ D.Adj u₁ w₂ ∧ ¬ D.Adj u₂ w₁ ∧
    ∀ x y, D'.Adj x y ↔
      (D.Adj x y ∧ (x, y) ≠ (u₁, w₁) ∧ (x, y) ≠ (u₂, w₂)) ∨
        (x, y) = (u₁, w₂) ∨ (x, y) = (u₂, w₁)

/-- Definitional unfolding of `IsTwoEdgeSwap`. -/
lemma isTwoEdgeSwap_def {V : Type*} (D D' : Digraph V) :
    IsTwoEdgeSwap D D' =
      ∃ u₁ u₂ w₁ w₂ : V,
        u₁ ≠ u₂ ∧ w₁ ≠ w₂ ∧ u₁ ≠ w₁ ∧ u₂ ≠ w₂ ∧ u₁ ≠ w₂ ∧ u₂ ≠ w₁ ∧
        D.Adj u₁ w₁ ∧ D.Adj u₂ w₂ ∧ ¬ D.Adj u₁ w₂ ∧ ¬ D.Adj u₂ w₁ ∧
        ∀ x y, D'.Adj x y ↔
          (D.Adj x y ∧ (x, y) ≠ (u₁, w₁) ∧ (x, y) ≠ (u₂, w₂)) ∨
            (x, y) = (u₁, w₂) ∨ (x, y) = (u₂, w₁) := rfl

/-- Directed three-edge swap transforming `D` into `D'` by replacing three non-loop arcs
`(u₁, w₁), (u₂, w₂), (u₃, w₃)` with the non-loop arcs `(u₁, w₂), (u₂, w₃), (u₃, w₁)`. -/
def IsThreeEdgeSwap {V : Type*} (D D' : Digraph V) : Prop :=
  ∃ u₁ u₂ u₃ w₁ w₂ w₃ : V,
    u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧ w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₂ ≠ w₃ ∧
    u₁ ≠ w₁ ∧ u₂ ≠ w₂ ∧ u₃ ≠ w₃ ∧ u₁ ≠ w₂ ∧ u₂ ≠ w₃ ∧ u₃ ≠ w₁ ∧
    D.Adj u₁ w₁ ∧ D.Adj u₂ w₂ ∧ D.Adj u₃ w₃ ∧ ¬ D.Adj u₁ w₂ ∧ ¬ D.Adj u₂ w₃ ∧ ¬ D.Adj u₃ w₁ ∧
    ∀ x y, D'.Adj x y ↔
      (D.Adj x y ∧ (x, y) ≠ (u₁, w₁) ∧ (x, y) ≠ (u₂, w₂) ∧ (x, y) ≠ (u₃, w₃)) ∨
        (x, y) = (u₁, w₂) ∨ (x, y) = (u₂, w₃) ∨ (x, y) = (u₃, w₁)

/-- Definitional unfolding of `IsThreeEdgeSwap`. -/
lemma isThreeEdgeSwap_def {V : Type*} (D D' : Digraph V) :
    IsThreeEdgeSwap D D' =
      ∃ u₁ u₂ u₃ w₁ w₂ w₃ : V,
        u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧ w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₂ ≠ w₃ ∧
        u₁ ≠ w₁ ∧ u₂ ≠ w₂ ∧ u₃ ≠ w₃ ∧ u₁ ≠ w₂ ∧ u₂ ≠ w₃ ∧ u₃ ≠ w₁ ∧
        D.Adj u₁ w₁ ∧ D.Adj u₂ w₂ ∧ D.Adj u₃ w₃ ∧ ¬ D.Adj u₁ w₂ ∧ ¬ D.Adj u₂ w₃ ∧ ¬ D.Adj u₃ w₁ ∧
        ∀ x y, D'.Adj x y ↔
          (D.Adj x y ∧ (x, y) ≠ (u₁, w₁) ∧ (x, y) ≠ (u₂, w₂) ∧ (x, y) ≠ (u₃, w₃)) ∨
            (x, y) = (u₁, w₂) ∨ (x, y) = (u₂, w₃) ∨ (x, y) = (u₃, w₁) := rfl

/-- A directed edge swap is either a directed two-edge swap or a directed three-edge swap. -/
def IsDirectedEdgeSwap {V : Type*} (D D' : Digraph V) : Prop :=
  IsTwoEdgeSwap D D' ∨ IsThreeEdgeSwap D D'

/-- Definitional unfolding of `IsDirectedEdgeSwap`. -/
lemma isDirectedEdgeSwap_def {V : Type*} (D D' : Digraph V) :
    IsDirectedEdgeSwap D D' = (IsTwoEdgeSwap D D' ∨ IsThreeEdgeSwap D D') := rfl

/-- Characterization of `IsDirectedEdgeSwap`. -/
@[grind =]
theorem isDirectedEdgeSwap_iff {V : Type*} {D D' : Digraph V} :
    IsDirectedEdgeSwap D D' ↔ IsTwoEdgeSwap D D' ∨ IsThreeEdgeSwap D D' := .rfl

/-- Symmetry (reversibility) of `IsTwoEdgeSwap`. -/
theorem IsTwoEdgeSwap.symm {V : Type*} {D D' : Digraph V} (h : IsTwoEdgeSwap D D') :
    IsTwoEdgeSwap D' D := by
  rcases h with ⟨u₁, u₂, w₁, w₂, hu12, hw12, hu1w1, hu2w2, hu1w2, hu2w1,
    ha11, ha22, hna12, hna21, hadj⟩
  refine ⟨u₁, u₂, w₂, w₁, hu12, hw12.symm, hu1w2, hu2w1, hu1w1, hu2w2,
    (hadj u₁ w₂).mpr (.inr (.inl rfl)), (hadj u₂ w₁).mpr (.inr (.inr rfl)),
    fun h11 ↦ ?_, fun h22 ↦ ?_, fun x y ↦ by rw [hadj x y]; grind⟩
  · rcases (hadj u₁ w₁).mp h11 with ⟨_, hne, _⟩ | heq | heq
    exacts [hne rfl, hw12 (Prod.mk.inj heq).2, hu12 (Prod.mk.inj heq).1]
  · rcases (hadj u₂ w₂).mp h22 with ⟨_, _, hne⟩ | heq | heq
    exacts [hne rfl, hu12.symm (Prod.mk.inj heq).1, hw12.symm (Prod.mk.inj heq).2]

/-- Symmetry (reversibility) of `IsThreeEdgeSwap`. -/
theorem IsThreeEdgeSwap.symm {V : Type*} {D D' : Digraph V} (h : IsThreeEdgeSwap D D') :
    IsThreeEdgeSwap D' D := by
  rcases h with ⟨u₁, u₂, u₃, w₁, w₂, w₃, hu12, hu13, hu23, hw12, hw13, hw23,
    hu1w1, hu2w2, hu3w3, hu1w2, hu2w3, hu3w1, ha11, ha22, ha33, hna12, hna23, hna31, hadj⟩
  refine ⟨u₁, u₃, u₂, w₂, w₁, w₃, hu13, hu12, hu23.symm, hw12.symm, hw23, hw13,
    hu1w2, hu3w1, hu2w3, hu1w1, hu3w3, hu2w2,
    (hadj u₁ w₂).mpr (.inr (.inl rfl)), (hadj u₃ w₁).mpr (.inr (.inr (.inr rfl))),
    (hadj u₂ w₃).mpr (.inr (.inr (.inl rfl))),
    fun h11 ↦ ?_, fun h33 ↦ ?_, fun h22 ↦ ?_, fun x y ↦ by rw [hadj x y]; grind⟩
  · rcases (hadj u₁ w₁).mp h11 with ⟨_, hne, _, _⟩ | heq | heq | heq
    exacts [hne rfl, hw12 (Prod.mk.inj heq).2, hu12 (Prod.mk.inj heq).1, hu13 (Prod.mk.inj heq).1]
  · rcases (hadj u₃ w₃).mp h33 with ⟨_, _, _, hne⟩ | heq | heq | heq
    exacts [hne rfl, hu13.symm (Prod.mk.inj heq).1, hu23.symm (Prod.mk.inj heq).1,
      hw13.symm (Prod.mk.inj heq).2]
  · rcases (hadj u₂ w₂).mp h22 with ⟨_, _, hne, _⟩ | heq | heq | heq
    exacts [hne rfl, hu12.symm (Prod.mk.inj heq).1, hw23 (Prod.mk.inj heq).2,
      hu23 (Prod.mk.inj heq).1]

/-- Symmetry (reversibility) of `IsDirectedEdgeSwap`. -/
theorem IsDirectedEdgeSwap.symm {V : Type*} {D D' : Digraph V} (h : IsDirectedEdgeSwap D D') :
    IsDirectedEdgeSwap D' D := h.imp IsTwoEdgeSwap.symm IsThreeEdgeSwap.symm

/-- Irreflexivity of `IsTwoEdgeSwap`. -/
theorem IsTwoEdgeSwap.ne {V : Type*} {D D' : Digraph V} (h : IsTwoEdgeSwap D D') : D ≠ D' := by
  rintro rfl; rcases h with ⟨u₁, _, _, w₂, _, _, _, _, _, _, _, _, hna12, _, hadj⟩
  exact hna12 ((hadj u₁ w₂).mpr (.inr (.inl rfl)))

/-- Irreflexivity of `IsThreeEdgeSwap`. -/
theorem IsThreeEdgeSwap.ne {V : Type*} {D D' : Digraph V} (h : IsThreeEdgeSwap D D') : D ≠ D' := by
  rintro rfl; rcases h with ⟨u₁, _, _, _, w₂, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hna12, _, _, hadj⟩
  exact hna12 ((hadj u₁ w₂).mpr (.inr (.inl rfl)))

/-- Irreflexivity of `IsDirectedEdgeSwap`. -/
theorem not_isDirectedEdgeSwap_self {V : Type*} (D : Digraph V) : ¬ IsDirectedEdgeSwap D D :=
  fun h ↦ h.elim (fun h2 ↦ h2.ne rfl) (fun h3 ↦ h3.ne rfl)

/-- A directed two-edge swap preserves looplessness. -/
theorem IsTwoEdgeSwap.isLoopless {V : Type*} {D D' : Digraph V} (h : IsTwoEdgeSwap D D')
    (hD : D.IsLoopless) : D'.IsLoopless := by
  rcases h with ⟨u₁, u₂, w₁, w₂, _, _, _, _, hu1w2, hu2w1, _, _, _, _, hadj⟩
  intro v hv; rcases (hadj v v).mp hv with ⟨hvv, _, _⟩ | heq | heq
  exacts [hD v hvv, hu1w2 ((Prod.mk.inj heq).1.symm.trans (Prod.mk.inj heq).2),
    hu2w1 ((Prod.mk.inj heq).1.symm.trans (Prod.mk.inj heq).2)]

/-- A directed three-edge swap preserves looplessness. -/
theorem IsThreeEdgeSwap.isLoopless {V : Type*} {D D' : Digraph V} (h : IsThreeEdgeSwap D D')
    (hD : D.IsLoopless) : D'.IsLoopless := by
  rcases h with ⟨u₁, u₂, u₃, w₁, w₂, w₃, _, _, _, _, _, _, _, _, _, hu1w2, hu2w3, hu3w1,
    _, _, _, _, _, _, hadj⟩
  intro v hv; rcases (hadj v v).mp hv with ⟨hvv, _, _, _⟩ | heq | heq | heq
  exacts [hD v hvv, hu1w2 ((Prod.mk.inj heq).1.symm.trans (Prod.mk.inj heq).2),
    hu2w3 ((Prod.mk.inj heq).1.symm.trans (Prod.mk.inj heq).2),
    hu3w1 ((Prod.mk.inj heq).1.symm.trans (Prod.mk.inj heq).2)]

/-- Every directed edge swap preserves looplessness. -/
theorem IsDirectedEdgeSwap.isLoopless {V : Type*} {D D' : Digraph V} (h : IsDirectedEdgeSwap D D')
    (hD : D.IsLoopless) : D'.IsLoopless :=
  h.elim (fun h2 ↦ h2.isLoopless hD) (fun h3 ↦ h3.isLoopless hD)

private lemma card_swap_single {V : Type*} [Fintype V] {P Q : V → Prop}
    [DecidablePred P] [DecidablePred Q] {a b : V} (ha : P a) (hb : ¬ P b)
    (hiff : ∀ z, Q z ↔ (P z ∧ z ≠ a) ∨ z = b) :
    #(univ.filter Q) = #(univ.filter P) := by
  classical
  have hset : univ.filter Q = insert b ((univ.filter P).erase a) := by
    ext z; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_erase, hiff z]; grind
  have hb' : b ∉ (univ.filter P).erase a := fun h ↦ hb (mem_filter.mp (mem_of_mem_erase h)).2
  rw [hset, Finset.card_insert_of_notMem hb', Finset.card_erase_of_mem (by simp [ha])]
  exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨a, by simp [ha]⟩)

/-- A directed two-edge swap preserves every vertex's out-degree. -/
theorem IsTwoEdgeSwap.outDegree_eq {V : Type*} [Fintype V] {D D' : Digraph V}
    (h : IsTwoEdgeSwap D D') (v : V) : D'.outDegree v = D.outDegree v := by
  classical
  rcases h with ⟨u₁, u₂, w₁, w₂, hu12, _, _, _, _, _, ha11, ha22, hna12, hna21, hadj⟩
  rw [Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
  by_cases hv1 : v = u₁
  · rw [hv1]; exact card_swap_single ha11 hna12 fun y ↦ by rw [hadj u₁ y]; grind
  · by_cases hv2 : v = u₂
    · rw [hv2]; exact card_swap_single ha22 hna21 fun y ↦ by rw [hadj u₂ y]; grind
    · congr 1; ext y; simp [hadj v y, hv1, hv2]

/-- A directed two-edge swap preserves every vertex's in-degree. -/
theorem IsTwoEdgeSwap.inDegree_eq {V : Type*} [Fintype V] {D D' : Digraph V}
    (h : IsTwoEdgeSwap D D') (v : V) : D'.inDegree v = D.inDegree v := by
  classical
  rcases h with ⟨u₁, u₂, w₁, w₂, _, hw12, _, _, _, _, ha11, ha22, hna12, hna21, hadj⟩
  rw [Digraph.inDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
  by_cases hv1 : v = w₁
  · rw [hv1]; exact card_swap_single ha11 hna21 fun x ↦ by rw [hadj x w₁]; grind
  · by_cases hv2 : v = w₂
    · rw [hv2]; exact card_swap_single ha22 hna12 fun x ↦ by rw [hadj x w₂]; grind
    · congr 1; ext x; simp [hadj x v, hv1, hv2]

/-- A directed three-edge swap preserves every vertex's out-degree. -/
theorem IsThreeEdgeSwap.outDegree_eq {V : Type*} [Fintype V] {D D' : Digraph V}
    (h : IsThreeEdgeSwap D D') (v : V) : D'.outDegree v = D.outDegree v := by
  classical
  rcases h with ⟨u₁, u₂, u₃, w₁, w₂, w₃, hu12, hu13, hu23, _, _, _,
    _, _, _, _, _, _, ha11, ha22, ha33, hna12, hna23, hna31, hadj⟩
  rw [Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
  by_cases hv1 : v = u₁
  · rw [hv1]; exact card_swap_single ha11 hna12 fun y ↦ by rw [hadj u₁ y]; grind
  · by_cases hv2 : v = u₂
    · rw [hv2]; exact card_swap_single ha22 hna23 fun y ↦ by rw [hadj u₂ y]; grind
    · by_cases hv3 : v = u₃
      · rw [hv3]; exact card_swap_single ha33 hna31 fun y ↦ by rw [hadj u₃ y]; grind
      · congr 1; ext y; simp [hadj v y, hv1, hv2, hv3]

/-- A directed three-edge swap preserves every vertex's in-degree. -/
theorem IsThreeEdgeSwap.inDegree_eq {V : Type*} [Fintype V] {D D' : Digraph V}
    (h : IsThreeEdgeSwap D D') (v : V) : D'.inDegree v = D.inDegree v := by
  classical
  rcases h with ⟨u₁, u₂, u₃, w₁, w₂, w₃, _, _, _, hw12, hw13, hw23,
    _, _, _, _, _, _, ha11, ha22, ha33, hna12, hna23, hna31, hadj⟩
  rw [Digraph.inDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
  by_cases hv1 : v = w₁
  · rw [hv1]; exact card_swap_single ha11 hna31 fun x ↦ by rw [hadj x w₁]; grind
  · by_cases hv2 : v = w₂
    · rw [hv2]; exact card_swap_single ha22 hna12 fun x ↦ by rw [hadj x w₂]; grind
    · by_cases hv3 : v = w₃
      · rw [hv3]; exact card_swap_single ha33 hna23 fun x ↦ by rw [hadj x w₃]; grind
      · congr 1; ext x; simp [hadj x v, hv1, hv2, hv3]

/-- Every directed edge swap preserves out-degrees. -/
theorem IsDirectedEdgeSwap.outDegree_eq {V : Type*} [Fintype V] {D D' : Digraph V}
    (h : IsDirectedEdgeSwap D D') (v : V) : D'.outDegree v = D.outDegree v :=
  h.elim (fun h2 ↦ h2.outDegree_eq v) (fun h3 ↦ h3.outDegree_eq v)

/-- Every directed edge swap preserves in-degrees. -/
theorem IsDirectedEdgeSwap.inDegree_eq {V : Type*} [Fintype V] {D D' : Digraph V}
    (h : IsDirectedEdgeSwap D D') (v : V) : D'.inDegree v = D.inDegree v :=
  h.elim (fun h2 ↦ h2.inDegree_eq v) (fun h3 ↦ h3.inDegree_eq v)

/-- Every directed edge swap preserves realizations of `(dOut, dIn)`. -/
theorem IsDirectedEdgeSwap.isRealization {V : Type*} [Fintype V] {D D' : Digraph V}
    {dOut dIn : V → ℕ} (h : IsDirectedEdgeSwap D D') (hD : IsRealization D dOut dIn) :
    IsRealization D' dOut dIn :=
  ⟨h.isLoopless hD.isLoopless,
    fun v ↦ (h.outDegree_eq v).trans (hD.outDegree_eq v),
    fun v ↦ (h.inDegree_eq v).trans (hD.inDegree_eq v)⟩

/-- Transporting `IsTwoEdgeSwap` along a vertex equivalence `e : V ≃ W`. -/
theorem IsTwoEdgeSwap.mapEquiv {V W : Type*} {D D' : Digraph V} (h : IsTwoEdgeSwap D D')
    (e : V ≃ W) : IsTwoEdgeSwap (D.mapEquiv e) (D'.mapEquiv e) := by
  rcases h with ⟨u₁, u₂, w₁, w₂, hu12, hw12, hu1w1, hu2w2, hu1w2, hu2w1,
    ha11, ha22, hna12, hna21, hadj⟩
  refine ⟨e u₁, e u₂, e w₁, e w₂, e.injective.ne hu12, e.injective.ne hw12,
    e.injective.ne hu1w1, e.injective.ne hu2w2, e.injective.ne hu1w2, e.injective.ne hu2w1,
    by simpa using ha11, by simpa using ha22, by simpa using hna12, by simpa using hna21,
    fun x y ↦ ?_⟩
  simp only [Digraph.mapEquiv_adj, hadj (e.symm x) (e.symm y), ne_eq, Prod.mk.injEq,
    Equiv.symm_apply_eq]

/-- Transporting `IsThreeEdgeSwap` along a vertex equivalence `e : V ≃ W`. -/
theorem IsThreeEdgeSwap.mapEquiv {V W : Type*} {D D' : Digraph V} (h : IsThreeEdgeSwap D D')
    (e : V ≃ W) : IsThreeEdgeSwap (D.mapEquiv e) (D'.mapEquiv e) := by
  rcases h with ⟨u₁, u₂, u₃, w₁, w₂, w₃, hu12, hu13, hu23, hw12, hw13, hw23,
    hu1w1, hu2w2, hu3w3, hu1w2, hu2w3, hu3w1, ha11, ha22, ha33, hna12, hna23, hna31, hadj⟩
  refine ⟨e u₁, e u₂, e u₃, e w₁, e w₂, e w₃,
    e.injective.ne hu12, e.injective.ne hu13, e.injective.ne hu23,
    e.injective.ne hw12, e.injective.ne hw13, e.injective.ne hw23,
    e.injective.ne hu1w1, e.injective.ne hu2w2, e.injective.ne hu3w3,
    e.injective.ne hu1w2, e.injective.ne hu2w3, e.injective.ne hu3w1,
    by simpa using ha11, by simpa using ha22, by simpa using ha33,
    by simpa using hna12, by simpa using hna23, by simpa using hna31,
    fun x y ↦ ?_⟩
  simp only [Digraph.mapEquiv_adj, hadj (e.symm x) (e.symm y), ne_eq, Prod.mk.injEq,
    Equiv.symm_apply_eq]

/-- Transporting `IsDirectedEdgeSwap` along a vertex equivalence `e : V ≃ W`. -/
theorem IsDirectedEdgeSwap.mapEquiv {V W : Type*} {D D' : Digraph V}
    (h : IsDirectedEdgeSwap D D') (e : V ≃ W) :
    IsDirectedEdgeSwap (D.mapEquiv e) (D'.mapEquiv e) :=
  h.imp (fun h2 ↦ h2.mapEquiv e) (fun h3 ↦ h3.mapEquiv e)

/-- Equivalence of `IsDirectedEdgeSwap` under `Digraph.mapEquiv`. -/
@[simp]
theorem isDirectedEdgeSwap_mapEquiv_iff {V W : Type*} {D D' : Digraph V} (e : V ≃ W) :
    IsDirectedEdgeSwap (D.mapEquiv e) (D'.mapEquiv e) ↔ IsDirectedEdgeSwap D D' := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mapEquiv e⟩
  have hD : (D.mapEquiv e).mapEquiv e.symm = D := by
    rw [← Digraph.mapEquiv_trans, Equiv.self_trans_symm, Digraph.mapEquiv_refl]
  have hD' : (D'.mapEquiv e).mapEquiv e.symm = D' := by
    rw [← Digraph.mapEquiv_trans, Equiv.self_trans_symm, Digraph.mapEquiv_refl]
  simpa [hD, hD'] using h.mapEquiv e.symm

/-- If vertex `v` has no outgoing arcs in `D`, then `v` has no outgoing arcs after any directed
edge swap `IsDirectedEdgeSwap D D'`. -/
theorem IsDirectedEdgeSwap.not_adj_out_of_forall_not_adj {V : Type*} {D D' : Digraph V} {v : V}
    (h : IsDirectedEdgeSwap D D') (hv : ∀ w, ¬ D.Adj v w) : ∀ w, ¬ D'.Adj v w := by
  intro w
  rcases h with ⟨u₁, u₂, w₁, w₂, _, _, _, _, _, _, ha11, ha22, _, _, hadj⟩ |
    ⟨u₁, u₂, u₃, w₁, w₂, w₃, _, _, _, _, _, _, _, _, _, _, _, _, ha11, ha22, ha33, _, _, _, hadj⟩
  · have hv1 : v ≠ u₁ := fun heq ↦ hv w₁ (heq ▸ ha11)
    have hv2 : v ≠ u₂ := fun heq ↦ hv w₂ (heq ▸ ha22)
    rw [hadj v w]; rintro (⟨hvw, _, _⟩ | heq | heq)
    exacts [hv w hvw, hv1 (Prod.mk.inj heq).1, hv2 (Prod.mk.inj heq).1]
  · have hv1 : v ≠ u₁ := fun heq ↦ hv w₁ (heq ▸ ha11)
    have hv2 : v ≠ u₂ := fun heq ↦ hv w₂ (heq ▸ ha22)
    have hv3 : v ≠ u₃ := fun heq ↦ hv w₃ (heq ▸ ha33)
    rw [hadj v w]; rintro (⟨hvw, _, _, _⟩ | heq | heq | heq)
    exacts [hv w hvw, hv1 (Prod.mk.inj heq).1, hv2 (Prod.mk.inj heq).1, hv3 (Prod.mk.inj heq).1]

/-- Adding a fixed out-star `{(v, w) | w ∈ A}` at a vertex `v` that has no outgoing arcs in `D`
preserves `IsDirectedEdgeSwap`. -/
theorem IsDirectedEdgeSwap.addOutStar {V : Type*} {D D' : Digraph V} {v : V} {A : Set V}
    (h : IsDirectedEdgeSwap D D') (hv : ∀ w, ¬ D.Adj v w) :
    IsDirectedEdgeSwap (addOutStar D v A) (addOutStar D' v A) := by
  rcases h with ⟨u₁, u₂, w₁, w₂, hu12, hw12, hu1w1, hu2w2, hu1w2, hu2w1,
      ha11, ha22, hna12, hna21, hadj⟩ |
    ⟨u₁, u₂, u₃, w₁, w₂, w₃, hu12, hu13, hu23, hw12, hw13, hw23,
      hu1w1, hu2w2, hu3w3, hu1w2, hu2w3, hu3w1, ha11, ha22, ha33, hna12, hna23, hna31, hadj⟩
  · have hv1 : u₁ ≠ v := fun heq ↦ hv w₁ (heq ▸ ha11)
    have hv2 : u₂ ≠ v := fun heq ↦ hv w₂ (heq ▸ ha22)
    exact .inl ⟨u₁, u₂, w₁, w₂, hu12, hw12, hu1w1, hu2w2, hu1w2, hu2w1, .inl ha11, .inl ha22,
      fun h ↦ h.elim hna12 fun ⟨heq, _⟩ ↦ hv1 heq,
      fun h ↦ h.elim hna21 fun ⟨heq, _⟩ ↦ hv2 heq,
      fun x y ↦ by simp only [addOutStar_adj, hadj x y]; grind⟩
  · have hv1 : u₁ ≠ v := fun heq ↦ hv w₁ (heq ▸ ha11)
    have hv2 : u₂ ≠ v := fun heq ↦ hv w₂ (heq ▸ ha22)
    have hv3 : u₃ ≠ v := fun heq ↦ hv w₃ (heq ▸ ha33)
    exact .inr ⟨u₁, u₂, u₃, w₁, w₂, w₃, hu12, hu13, hu23, hw12, hw13, hw23,
      hu1w1, hu2w2, hu3w3, hu1w2, hu2w3, hu3w1, .inl ha11, .inl ha22, .inl ha33,
      fun h ↦ h.elim hna12 fun ⟨heq, _⟩ ↦ hv1 heq,
      fun h ↦ h.elim hna23 fun ⟨heq, _⟩ ↦ hv2 heq,
      fun h ↦ h.elim hna31 fun ⟨heq, _⟩ ↦ hv3 heq,
      fun x y ↦ by simp only [addOutStar_adj, hadj x y]; grind⟩

end DirectedSwaps

/-! ### 2. PON Exchange, Leftward Swap Chains, and Directed Havel--Hakimi -/

section DirectedHavelHakimi

private lemma card_filter_split_triple {V : Type*} [Fintype V] [DecidableEq V]
    (P : V → Prop) [DecidablePred P] {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    #(univ.filter P) = #((univ \ {a, b, c}).filter P) +
      (if P a then 1 else 0) + (if P b then 1 else 0) + (if P c then 1 else 0) := by
  have hpart : univ.filter P =
      (univ \ {a, b, c}).filter P ∪ ({a, b, c} : Finset V).filter P := by
    ext x; simp only [mem_union, mem_filter, mem_sdiff, mem_univ, true_and]; tauto
  have hdisj : Disjoint ((univ \ {a, b, c}).filter P) (({a, b, c} : Finset V).filter P) :=
    Disjoint.mono (filter_subset _ _) (filter_subset _ _) sdiff_disjoint
  rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.filter_insert, Finset.filter_insert,
    Finset.filter_singleton]
  by_cases ha : P a <;> by_cases hb : P b <;> by_cases hc : P c <;> simp [ha, hb, hc, hab, hac, hbc]

/-- Realization-level single-element PON exchange: if `D` realizes `(dOut, dIn)` with out-star `A`
at `Fin.last n`, and `B = A \ {k} ∪ {i}` is a PON where `dIn k ≤ dIn i` (and `dOut k ≤ dOut i`
when `dIn i = dIn k`), then `(dOut, dIn)` admits a realization `D'` with out-star `B` at
`Fin.last n` obtained from `D` either trivially (`D' = D`) or by a single two-edge or three-edge
directed swap. -/
theorem exists_realization_swap_of_pon_exchange {n : ℕ} (dOut dIn : Fin (n + 1) → ℕ)
    {A B : Finset (Fin (n + 1))} {k i : Fin (n + 1)}
    (hA : IsPON dOut A) (hB : IsPON dOut B) (hB_eq : B = A \ {k} ∪ {i})
    (hdIn : dIn k ≤ dIn i) (hdOut : dIn i = dIn k → dOut k ≤ dOut i)
    {D : Digraph (Fin (n + 1))} (hD : IsRealization D dOut dIn)
    (hlastA : ∀ w, D.Adj (Fin.last n) w ↔ w ∈ A) :
    ∃ D' : Digraph (Fin (n + 1)),
      IsRealization D' dOut dIn ∧ (∀ w, D'.Adj (Fin.last n) w ↔ w ∈ B) ∧
        (D' = D ∨ IsDirectedEdgeSwap D D') := by
  classical
  by_cases hBA : B = A
  · exact ⟨D, hD, hBA ▸ hlastA, .inl rfl⟩
  have hi_memB : i ∈ B := by rw [hB_eq]; simp
  have hi_ne_last : i ≠ Fin.last n := fun heq ↦ hB.1 (heq ▸ hi_memB)
  have hi_notA : i ∉ A := fun hiA ↦ hBA <| Finset.eq_of_subset_of_card_le
    (fun x hx ↦ by
      rw [hB_eq] at hx
      exact (mem_union.mp hx).elim (fun h ↦ (mem_sdiff.mp h).1) fun h ↦ mem_singleton.mp h ▸ hiA)
    (by rw [hA.2, hB.2])
  have hk_memA : k ∈ A := by
    by_contra hk_notA
    have hsdiff : A \ {k} = A := sdiff_singleton_eq_erase k A ▸ erase_eq_of_notMem hk_notA
    have hcardB : #B = #A + 1 := by
      rw [hB_eq, hsdiff, union_comm, ← insert_eq, Finset.card_insert_of_notMem hi_notA]
    have hEq := hB.2.trans hA.2.symm; omega
  have hk_ne_last : k ≠ Fin.last n := fun heq ↦ hA.1 (heq ▸ hk_memA)
  have hik : i ≠ k := fun heq ↦ hi_notA (heq ▸ hk_memA)
  have hadj_nk : D.Adj (Fin.last n) k := (hlastA k).mpr hk_memA
  have hnot_ni : ¬ D.Adj (Fin.last n) i := fun h ↦ hi_notA ((hlastA i).mp h)
  by_cases hCase1 : ∃ ℓ : Fin (n + 1),
      ℓ ≠ i ∧ ℓ ≠ k ∧ ℓ ≠ Fin.last n ∧ D.Adj ℓ i ∧ ¬ D.Adj ℓ k
  · rcases hCase1 with ⟨ℓ, hℓi, hℓk, hℓn, hadj_ℓi, hnot_ℓk⟩
    let D' : Digraph (Fin (n + 1)) :=
      ⟨fun x y ↦ (D.Adj x y ∧ (x, y) ≠ (Fin.last n, k) ∧ (x, y) ≠ (ℓ, i)) ∨
        (x, y) = (Fin.last n, i) ∨ (x, y) = (ℓ, k)⟩
    have hswap : IsDirectedEdgeSwap D D' := .inl
      ⟨Fin.last n, ℓ, k, i, hℓn.symm, hik.symm, hk_ne_last.symm, hℓi,
        hi_ne_last.symm, hℓk, hadj_nk, hadj_ℓi, hnot_ni, hnot_ℓk, fun _ _ ↦ .rfl⟩
    refine ⟨D', hswap.isRealization hD, fun w ↦ ?_, .inr hswap⟩
    simp only [D', hlastA, hB_eq, mem_union, mem_sdiff, mem_singleton, Prod.mk.injEq,
      hℓn.symm, false_and, true_and, or_false]; grind
  · push Not at hCase1
    have hin_sub : #((univ \ {i, k, Fin.last n}).filter fun ℓ ↦ D.Adj ℓ i) ≤
        #((univ \ {i, k, Fin.last n}).filter fun ℓ ↦ D.Adj ℓ k) :=
      Finset.card_le_card fun ℓ hℓ ↦ by
        simp only [mem_filter, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton,
          not_or] at hℓ ⊢
        exact ⟨hℓ.1, hCase1 ℓ hℓ.1.1 hℓ.1.2.1 hℓ.1.2.2 hℓ.2⟩
    have hin_i : dIn i = #((univ \ {i, k, Fin.last n}).filter fun ℓ ↦ D.Adj ℓ i) +
        (if D.Adj k i then 1 else 0) := by
      rw [← hD.inDegree_eq i, Digraph.inDegree_eq_card_filter,
        card_filter_split_triple (fun ℓ ↦ D.Adj ℓ i) hik hi_ne_last hk_ne_last]
      simp [hD.isLoopless.not_adj_self i, hnot_ni]
    have hin_k : dIn k = #((univ \ {i, k, Fin.last n}).filter fun ℓ ↦ D.Adj ℓ k) +
        (if D.Adj i k then 1 else 0) + 1 := by
      rw [← hD.inDegree_eq k, Digraph.inDegree_eq_card_filter,
        card_filter_split_triple (fun ℓ ↦ D.Adj ℓ k) hik hi_ne_last hk_ne_last]
      simp [hD.isLoopless.not_adj_self k, hadj_nk]
    have hadj_ki : D.Adj k i := by by_contra hn; simp [hn] at hin_i; omega
    have hnot_ik : ¬ D.Adj i k := by intro ha; simp [ha, hadj_ki] at hin_i hin_k; omega
    have hdOut_le : dOut k ≤ dOut i := hdOut (by simp [hadj_ki, hnot_ik] at hin_i hin_k; omega)
    by_cases hCase2a : ∃ m : Fin (n + 1),
        m ≠ i ∧ m ≠ k ∧ m ≠ Fin.last n ∧ D.Adj i m ∧ ¬ D.Adj k m
    · rcases hCase2a with ⟨m, hmi, hmk, hmn, hadj_im, hnot_km⟩
      let D' : Digraph (Fin (n + 1)) :=
        ⟨fun x y ↦ (D.Adj x y ∧ (x, y) ≠ (Fin.last n, k) ∧ (x, y) ≠ (k, i) ∧ (x, y) ≠ (i, m)) ∨
          (x, y) = (Fin.last n, i) ∨ (x, y) = (k, m) ∨ (x, y) = (i, k)⟩
      have hswap : IsDirectedEdgeSwap D D' := .inr
        ⟨Fin.last n, k, i, k, i, m, hk_ne_last.symm, hi_ne_last.symm, hik.symm,
          hik.symm, hmk.symm, hmi.symm, hk_ne_last.symm, hik.symm, hmi.symm,
          hi_ne_last.symm, hmk.symm, hik, hadj_nk, hadj_ki, hadj_im, hnot_ni, hnot_km, hnot_ik,
          fun _ _ ↦ .rfl⟩
      refine ⟨D', hswap.isRealization hD, fun w ↦ ?_, .inr hswap⟩
      simp only [D', hlastA, hB_eq, mem_union, mem_sdiff, mem_singleton, Prod.mk.injEq,
        hk_ne_last.symm, hi_ne_last.symm, false_and, true_and, or_false]; grind
    · push Not at hCase2a
      have hout_sub : #((univ \ {i, k, Fin.last n}).filter fun m ↦ D.Adj i m) ≤
          #((univ \ {i, k, Fin.last n}).filter fun m ↦ D.Adj k m) :=
        Finset.card_le_card fun m hm ↦ by
          simp only [mem_filter, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton,
            not_or] at hm ⊢
          exact ⟨hm.1, hCase2a m hm.1.1 hm.1.2.1 hm.1.2.2 hm.2⟩
      have hout_i : dOut i = #((univ \ {i, k, Fin.last n}).filter fun m ↦ D.Adj i m) +
          (if D.Adj i (Fin.last n) then 1 else 0) := by
        rw [← hD.outDegree_eq i, Digraph.outDegree_eq_card_filter,
          card_filter_split_triple (fun m ↦ D.Adj i m) hik hi_ne_last hk_ne_last]
        simp [hD.isLoopless.not_adj_self i, hnot_ik]
      have hout_k : dOut k = #((univ \ {i, k, Fin.last n}).filter fun m ↦ D.Adj k m) + 1 +
          (if D.Adj k (Fin.last n) then 1 else 0) := by
        rw [← hD.outDegree_eq k, Digraph.outDegree_eq_card_filter,
          card_filter_split_triple (fun m ↦ D.Adj k m) hik hi_ne_last hk_ne_last]
        simp [hD.isLoopless.not_adj_self k, hadj_ki]
      have hadj_in : D.Adj i (Fin.last n) := by by_contra hn; simp [hn] at hout_i; omega
      have hnot_kn : ¬ D.Adj k (Fin.last n) := by
        intro ha; simp [ha, hadj_in] at hout_i hout_k; omega
      let D' : Digraph (Fin (n + 1)) :=
        ⟨fun x y ↦ (D.Adj x y ∧ (x, y) ≠ (Fin.last n, k) ∧ (x, y) ≠ (k, i) ∧
            (x, y) ≠ (i, Fin.last n)) ∨
          (x, y) = (Fin.last n, i) ∨ (x, y) = (k, Fin.last n) ∨ (x, y) = (i, k)⟩
      have hswap : IsDirectedEdgeSwap D D' := .inr
        ⟨Fin.last n, k, i, k, i, Fin.last n, hk_ne_last.symm, hi_ne_last.symm, hik.symm,
          hik.symm, hk_ne_last, hi_ne_last, hk_ne_last.symm, hik.symm, hi_ne_last,
          hi_ne_last.symm, hk_ne_last, hik, hadj_nk, hadj_ki, hadj_in, hnot_ni, hnot_kn, hnot_ik,
          fun _ _ ↦ .rfl⟩
      refine ⟨D', hswap.isRealization hD, fun w ↦ ?_, .inr hswap⟩
      simp only [D', hlastA, hB_eq, mem_union, mem_sdiff, mem_singleton, Prod.mk.injEq,
        hk_ne_last.symm, hi_ne_last.symm, false_and, true_and, or_false]; grind

/-- PON single-exchange lemma: if `A` and `B = A \ {k} ∪ {i}` are PONs of `Fin.last n` with
`dIn k ≤ dIn i` (and `dOut k ≤ dOut i` when `dIn i = dIn k`), then bi-graphicality of the
`A`-reduced sequence implies bi-graphicality of the `B`-reduced sequence. -/
theorem isBiGraphicalZ_reduced_of_pon_exchange {n : ℕ} (dOut dIn : Fin (n + 1) → ℕ)
    {A B : Finset (Fin (n + 1))} {k i : Fin (n + 1)}
    (hA : IsPON dOut A) (hB : IsPON dOut B) (hB_eq : B = A \ {k} ∪ {i})
    (hdIn : dIn k ≤ dIn i) (hdOut : dIn i = dIn k → dOut k ≤ dOut i)
    (hGraphical : IsBiGraphicalZ (reducedOut dOut) (reducedIn dIn A)) :
    IsBiGraphicalZ (reducedOut dOut) (reducedIn dIn B) := by
  rw [isBiGraphicalZ_reduced_iff_exists_realization dOut dIn hA] at hGraphical
  rw [isBiGraphicalZ_reduced_iff_exists_realization dOut dIn hB]
  rcases hGraphical with ⟨D, hD, hlastA⟩
  rcases exists_realization_swap_of_pon_exchange dOut dIn hA hB hB_eq hdIn hdOut hD hlastA with
    ⟨D', hD', hlastB, _⟩
  exact ⟨D', hD', hlastB⟩

/-- Quantitative realization swap-chain lemma for leftward PON shifts: if `D` realizes
`(dOut, dIn)` with out-neighborhood `A` at `Fin.last n`, `C` is a PON to the left of `A`, and
`A ∪ C` is in normal order, then `D` can be transformed by a chain of at most `#(C \ A)` directed
edge swaps into a realization `D'` whose out-neighborhood at `Fin.last n` is `C`. -/
theorem exists_swap_chain_of_isToLeftOf {n : ℕ} (dOut dIn : Fin (n + 1) → ℕ)
    {A C : Finset (Fin (n + 1))} {D : Digraph (Fin (n + 1))}
    (hD : IsRealization D dOut dIn) (hlastA : ∀ w, D.Adj (Fin.last n) w ↔ w ∈ A)
    (hC : IsPON dOut C) (hLeft : IsToLeftOf C A)
    (hNorm : IsSubsetNormalOrder dOut dIn (A ∪ C)) :
    ∃ (D' : Digraph (Fin (n + 1))) (L : List (Digraph (Fin (n + 1)))),
      (D :: L).IsChain IsDirectedEdgeSwap ∧
      (D :: L).getLast (List.cons_ne_nil _ _) = D' ∧
      L.length ≤ #(C \ A) ∧
      IsRealization D' dOut dIn ∧
      ∀ w, D'.Adj (Fin.last n) w ↔ w ∈ C := by
  classical
  have hA : IsPON dOut A := ⟨fun hmem ↦ hD.isLoopless _ ((hlastA _).mpr hmem), by
    rw [← hD.outDegree_eq (Fin.last n), Digraph.outDegree_eq_card_filter]; congr 1; ext w
    simp [hlastA]⟩
  let φ₀ := ((C \ A).orderIsoOfFin rfl).symm.trans
    ((A \ C).orderIsoOfFin hLeft.card_sdiff_eq_card_sdiff.symm)
  suffices ∀ m : ℕ, ∀ (A' : Finset (Fin (n + 1))) (D₀ : Digraph (Fin (n + 1)))
      (ψ : (C \ A' : Finset (Fin (n + 1))) ≃ (A' \ C : Finset (Fin (n + 1)))),
      #(C \ A') = m → IsPON dOut A' → IsRealization D₀ dOut dIn →
      (∀ w, D₀.Adj (Fin.last n) w ↔ w ∈ A') →
      (∀ x : (C \ A' : Finset (Fin (n + 1))), x.1 < (ψ x).1) →
      IsSubsetNormalOrder dOut dIn (A' ∪ C) →
      ∃ (D' : Digraph (Fin (n + 1))) (L : List (Digraph (Fin (n + 1)))),
        (D₀ :: L).IsChain IsDirectedEdgeSwap ∧
        (D₀ :: L).getLast (List.cons_ne_nil _ _) = D' ∧
        L.length ≤ m ∧ IsRealization D' dOut dIn ∧ ∀ w, D'.Adj (Fin.last n) w ↔ w ∈ C by
    exact this #(C \ A) A D φ₀.toEquiv rfl hA hD hlastA hLeft.sdiff_orderIso_lt hNorm
  intro m; induction m with
  | zero =>
    intro A' D₀ _ hm hA' hD₀ hlastA' _ _
    have hCA_eq : C = A' := Finset.eq_of_subset_of_card_le
      (sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hm)) (by rw [hA'.2, hC.2])
    exact ⟨D₀, [], List.isChain_singleton D₀, rfl, Nat.zero_le 0, hD₀, hCA_eq ▸ hlastA'⟩
  | succ m ih =>
    intro A' D₀ ψ hm hA' hD₀ hlastA' hψ_lt hNorm'
    have hne : (C \ A').Nonempty := Finset.card_pos.mp (by omega)
    let x : (C \ A' : Finset (Fin (n + 1))) := ⟨(C \ A').min' hne, (C \ A').min'_mem hne⟩
    let i : Fin (n + 1) := x.1
    let k : Fin (n + 1) := (ψ x).1
    have hik_lt : i < k := hψ_lt x
    have hi_sdiff : i ∈ C ∧ i ∉ A' := mem_sdiff.mp x.2
    have hk_sdiff : k ∈ A' ∧ k ∉ C := mem_sdiff.mp (ψ x).2
    let B : Finset (Fin (n + 1)) := A' \ {k} ∪ {i}
    have hB_pon : IsPON dOut B := by
      refine ⟨fun hmem ↦ (mem_union.mp hmem).elim (fun h1 ↦ hA'.1 (mem_sdiff.mp h1).1)
        (fun h2 ↦ hC.1 (mem_singleton.mp h2 ▸ hi_sdiff.1)), ?_⟩
      have hBeq : B = insert i (A'.erase k) := by
        ext z; simp only [B, mem_union, mem_sdiff, mem_singleton, mem_insert, mem_erase]; grind
      have hi_not : i ∉ A'.erase k := fun h ↦ hi_sdiff.2 (mem_of_mem_erase h)
      rw [hBeq, Finset.card_insert_of_notMem hi_not, Finset.card_erase_of_mem hk_sdiff.1,
        Nat.sub_add_cancel (Finset.card_pos.mpr ⟨k, hk_sdiff.1⟩), hA'.2]
    have hdeg := hNorm' i (mem_union_right A' hi_sdiff.1) k (mem_union_left C hk_sdiff.1) hik_lt
    obtain ⟨D₁, hD₁, hlastB, hstep⟩ := exists_realization_swap_of_pon_exchange dOut dIn
      hA' hB_pon rfl hdeg.dIn_le hdeg.dOut_le_of_dIn_eq hD₀ hlastA'
    have hCB_eq : C \ B = (C \ A').erase i := by
      ext z; simp only [B, mem_sdiff, mem_union, mem_singleton, mem_erase]
      have := hik_lt.ne; have := hk_sdiff.2; grind
    have hBC_eq : B \ C = (A' \ C).erase k := by
      ext z; simp only [B, mem_sdiff, mem_union, mem_singleton, mem_erase]
      have := hi_sdiff.1; grind
    have hm_B : #(C \ B) = m := by rw [hCB_eq, Finset.card_erase_of_mem x.2]; omega
    let ψB : (C \ B : Finset (Fin (n + 1))) ≃ (B \ C : Finset (Fin (n + 1))) :=
      { toFun := fun z ↦
          let hz_er : z.1 ∈ (C \ A').erase i := by rw [← hCB_eq]; exact z.2
          let z' : (C \ A' : Finset (Fin (n + 1))) := ⟨z.1, mem_of_mem_erase hz_er⟩
          ⟨(ψ z').1, by
            rw [hBC_eq]
            refine mem_erase.mpr ⟨fun heq ↦ ?_, (ψ z').2⟩
            exact (mem_erase.mp hz_er).1 (congrArg Subtype.val (ψ.injective (Subtype.ext heq)))⟩
        invFun := fun y ↦
          let hy_er : y.1 ∈ (A' \ C).erase k := by rw [← hBC_eq]; exact y.2
          let y' : (A' \ C : Finset (Fin (n + 1))) := ⟨y.1, mem_of_mem_erase hy_er⟩
          ⟨(ψ.symm y').1, by
            rw [hCB_eq]
            refine mem_erase.mpr ⟨fun heq ↦ ?_, (ψ.symm y').2⟩
            exact (mem_erase.mp hy_er).1
              (congrArg Subtype.val ((ψ.symm_apply_eq).mp (Subtype.ext heq)))⟩
        left_inv := fun _ ↦ by ext; simp
        right_inv := fun _ ↦ by ext; simp }
    have hψB_lt : ∀ z : (C \ B : Finset (Fin (n + 1))), z.1 < (ψB z).1 := fun z ↦
      hψ_lt ⟨z.1, mem_of_mem_erase (by rw [← hCB_eq]; exact z.2)⟩
    have hNormB : IsSubsetNormalOrder dOut dIn (B ∪ C) := hNorm'.mono fun z hz ↦ by
      simp only [B, mem_union, mem_sdiff, mem_singleton] at hz ⊢
      have := hi_sdiff.1; grind
    obtain ⟨D', L, hChain, hLast, hLen, hD', hlastC⟩ :=
      ih B D₁ ψB hm_B hB_pon hD₁ hlastB hψB_lt hNormB
    rcases hstep with rfl | hswap
    · exact ⟨D', L, hChain, hLast, by omega, hD', hlastC⟩
    · exact ⟨D', D₁ :: L, List.isChain_cons_cons.mpr ⟨hswap, hChain⟩, by simpa using hLast,
        by simp only [List.length_cons]; omega, hD', hlastC⟩

/-- Leftward PON reduction lemma: if `A` and `C` are PONs of `Fin.last n`, `C` is to the left of
`A`, and `A ∪ C` is in normal order, then bi-graphicality of the `A`-reduced sequence implies
bi-graphicality of the `C`-reduced sequence. -/
theorem isBiGraphicalZ_reduced_of_isToLeftOf {n : ℕ} (dOut dIn : Fin (n + 1) → ℕ)
    {A C : Finset (Fin (n + 1))} (hA : IsPON dOut A) (hC : IsPON dOut C)
    (hLeft : IsToLeftOf C A) (hNorm : IsSubsetNormalOrder dOut dIn (A ∪ C))
    (hGraphical : IsBiGraphicalZ (reducedOut dOut) (reducedIn dIn A)) :
    IsBiGraphicalZ (reducedOut dOut) (reducedIn dIn C) := by
  rw [isBiGraphicalZ_reduced_iff_exists_realization dOut dIn hA] at hGraphical
  rw [isBiGraphicalZ_reduced_iff_exists_realization dOut dIn hC]
  rcases hGraphical with ⟨D, hD, hlastA⟩
  rcases exists_swap_chain_of_isToLeftOf dOut dIn hD hlastA hC hLeft hNorm with
    ⟨D', _, _, _, _, hD', hlastC⟩
  exact ⟨D', hD', hlastC⟩

/-- Out-degree vector `Δ⁺` of the directed Havel--Hakimi reduction on `Fin (n + 1)`. -/
def newHHOut {n : ℕ} (dOut : Fin (n + 1) → ℕ) : Fin (n + 1) → ℤ := reducedOut dOut

/-- Definitional unfolding of `newHHOut`. -/
lemma newHHOut_def {n : ℕ} (dOut : Fin (n + 1) → ℕ) :
    newHHOut dOut = fun k ↦ if k = Fin.last n then 0 else (dOut k : ℤ) := rfl

/-- Evaluation of `newHHOut`. -/
@[simp, grind =]
theorem newHHOut_apply {n : ℕ} (dOut : Fin (n + 1) → ℕ) (k : Fin (n + 1)) :
    newHHOut dOut k = if k = Fin.last n then 0 else (dOut k : ℤ) := rfl

/-- In-degree vector `Δ⁻` of the directed Havel--Hakimi reduction on `Fin (n + 1)`, subtracting
`1` from the first `dOut (Fin.last n)` vertices `k.1 < dOut (Fin.last n)`. -/
def newHHIn {n : ℕ} (dOut dIn : Fin (n + 1) → ℕ) : Fin (n + 1) → ℤ :=
  fun k ↦ if k.1 < dOut (Fin.last n) then (dIn k : ℤ) - 1 else (dIn k : ℤ)

/-- Definitional unfolding of `newHHIn`. -/
lemma newHHIn_def {n : ℕ} (dOut dIn : Fin (n + 1) → ℕ) :
    newHHIn dOut dIn =
      fun k ↦ if k.1 < dOut (Fin.last n) then (dIn k : ℤ) - 1 else (dIn k : ℤ) := rfl

/-- Evaluation of `newHHIn`. -/
@[simp, grind =]
theorem newHHIn_apply {n : ℕ} (dOut dIn : Fin (n + 1) → ℕ) (k : Fin (n + 1)) :
    newHHIn dOut dIn k =
      if k.1 < dOut (Fin.last n) then (dIn k : ℤ) - 1 else (dIn k : ℤ) := rfl

/-- The canonical initial PON `{k : Fin (n + 1) | k.1 < dOut (Fin.last n)}` of the first
`dOut (Fin.last n)` vertices. -/
def initialPON {n : ℕ} (dOut : Fin (n + 1) → ℕ) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun k ↦ k.1 < dOut (Fin.last n)

/-- Membership in `initialPON`. -/
@[simp, grind =]
theorem mem_initialPON_iff {n : ℕ} {dOut : Fin (n + 1) → ℕ} {k : Fin (n + 1)} :
    k ∈ initialPON dOut ↔ k.1 < dOut (Fin.last n) := by simp [initialPON]

/-- `newHHIn dOut dIn` coincides with `reducedIn dIn (initialPON dOut)`. -/
theorem newHHIn_eq_reducedIn_initialPON {n : ℕ} (dOut dIn : Fin (n + 1) → ℕ) :
    newHHIn dOut dIn = reducedIn dIn (initialPON dOut) := by ext k; simp

/-- When `dOut (Fin.last n) ≤ n`, `initialPON dOut` is a valid PON of `Fin.last n`. -/
theorem isPON_initialPON {n : ℕ} {dOut : Fin (n + 1) → ℕ} (hd_le : dOut (Fin.last n) ≤ n) :
    IsPON dOut (initialPON dOut) := by
  refine ⟨by simp [Nat.not_lt.mpr hd_le], ?_⟩
  let emb : Fin (dOut (Fin.last n)) ↪ Fin (n + 1) :=
    ⟨fun j ↦ ⟨j.1, by omega⟩, fun a b h ↦ by injection h with hv; exact Fin.ext hv⟩
  have heq : initialPON dOut = Finset.univ.map emb := by
    ext k; simp only [mem_initialPON_iff, mem_map, mem_univ, true_and, emb]
    exact ⟨fun hk ↦ ⟨⟨k.1, hk⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
  rw [heq, Finset.card_map, Finset.card_fin]

/-- `initialPON dOut` is to the left of every PON `A` of `Fin.last n`. -/
theorem isToLeftOf_initialPON {n : ℕ} {dOut : Fin (n + 1) → ℕ} (hd_le : dOut (Fin.last n) ≤ n)
    {A : Finset (Fin (n + 1))} (hA : IsPON dOut A) :
    IsToLeftOf (initialPON dOut) A := by
  have hC := isPON_initialPON hd_le
  have hcard : #(initialPON dOut) = #A := hC.2.trans hA.2.symm
  refine ⟨hcard, fun j ↦ ?_⟩
  let f : Fin (dOut (Fin.last n)) → Fin (n + 1) := fun i ↦ ⟨i.1, by omega⟩
  have hf : f = (initialPON dOut).orderEmbOfFin hC.2 :=
    Finset.orderEmbOfFin_unique hC.2 (fun i ↦ by simp [f]) (fun _ _ hab ↦ hab)
  let j' : Fin (dOut (Fin.last n)) := Fin.cast hC.2 j
  have hCj : (initialPON dOut).orderEmbOfFin rfl j = f j' := by
    rw [hf]; simp [Finset.orderEmbOfFin_apply, j']
  rw [hCj, Fin.le_def]
  let g : ℕ → ℕ := fun m ↦
    if hm : m < #(initialPON dOut) then (A.orderEmbOfFin hcard.symm ⟨m, hm⟩).1 else n + 1 + m
  have hg : StrictMono g := fun a b hab ↦ by
    dsimp only [g]; split_ifs with ha hb hb
    · exact (A.orderEmbOfFin hcard.symm).strictMono (Fin.lt_def.mpr hab)
    · have := (A.orderEmbOfFin hcard.symm ⟨a, ha⟩).2; omega
    · omega
    · omega
  have hgle := hg.id_le j.1; dsimp only [g] at hgle
  split_ifs at hgle with hj
  · exact hgle
  · exact (hj j.2).elim

/-- Unconditional directed Havel--Hakimi characterization on `Fin (n + 1)`: under normal order, a
bi-degree sequence `(dOut, dIn)` is bi-graphical if and only if `dOut (Fin.last n) ≤ n` and the
reduced sequence `(newHHOut dOut, newHHIn dOut dIn)` with zero elements removed is bi-graphical. -/
theorem isBiGraphical_iff_le_and_newHH {n : ℕ} (dOut dIn : Fin (n + 1) → ℕ)
    (hnorm : IsNormalOrder dOut dIn) :
    IsBiGraphical dOut dIn ↔
      dOut (Fin.last n) ≤ n ∧
        IsBiGraphicalZ
          (fun x : NonzeroActiveVerts (newHHOut dOut) (newHHIn dOut dIn) ↦ newHHOut dOut x.1)
          (fun x ↦ newHHIn dOut dIn x.1) := by
  classical
  rw [isBiGraphicalZ_nonzeroActiveVerts_iff, show newHHOut dOut = reducedOut dOut from rfl,
    newHHIn_eq_reducedIn_initialPON]
  constructor
  · rintro ⟨D, hD⟩
    have hd_le : dOut (Fin.last n) ≤ n := by
      have hlt := hD.outDegree_lt_card (Fin.last n); simp only [Fintype.card_fin] at hlt; omega
    let A : Finset (Fin (n + 1)) := univ.filter fun w ↦ D.Adj (Fin.last n) w
    have hA : IsPON dOut A := ⟨by simp [A, hD.isLoopless (Fin.last n)], by
      rw [← hD.outDegree_eq (Fin.last n), Digraph.outDegree_eq_card_filter]⟩
    have hGraphA := (isBiGraphicalZ_reduced_iff_exists_realization dOut dIn hA).mpr
      ⟨D, hD, fun w ↦ by simp [A]⟩
    have hC := isPON_initialPON hd_le
    exact ⟨hd_le, isBiGraphicalZ_reduced_of_isToLeftOf dOut dIn hA hC
      (isToLeftOf_initialPON hd_le hA) (hnorm.isSubsetNormalOrder (by simp [hA.1, hC.1])) hGraphA⟩
  · rintro ⟨hd_le, hGraphC⟩
    obtain ⟨D, hD, _⟩ :=
      (isBiGraphicalZ_reduced_iff_exists_realization dOut dIn (isPON_initialPON hd_le)).mp hGraphC
    exact ⟨D, hD⟩

/-- Directed Havel--Hakimi theorem: for any bi-degree sequence `(dOut, dIn)` in normal order with
`dOut (Fin.last n) ≤ n`, `(dOut, dIn)` is bi-graphical if and only if its Havel--Hakimi reduction
with zero elements removed is bi-graphical. -/
theorem isBiGraphical_iff_newHH {n : ℕ} (dOut dIn : Fin (n + 1) → ℕ)
    (hnorm : IsNormalOrder dOut dIn) (hd_le : dOut (Fin.last n) ≤ n) :
    IsBiGraphical dOut dIn ↔
      IsBiGraphicalZ
        (fun x : NonzeroActiveVerts (newHHOut dOut) (newHHIn dOut dIn) ↦ newHHOut dOut x.1)
        (fun x ↦ newHHIn dOut dIn x.1) := by
  rw [isBiGraphical_iff_le_and_newHH dOut dIn hnorm, and_iff_right hd_le]

/-- Counterexample on `Fin 4` (`n = 3`) showing that `dOut (Fin.last n) ≤ n` cannot be omitted
from the directed Havel--Hakimi equivalence: `dOut = ![0, 1, 2, 4]` and `dIn = ![3, 2, 1, 1]`
have positive total degree at every vertex, balanced degree sums `∑ dOut = ∑ dIn = 7`, normal
order on the first `3` vertices, positive `dOut (Fin.last 3) = 4`, and a bi-graphical Havel--Hakimi
reduction (realized by the transitive `3`-tournament), yet `¬ IsBiGraphical dOut dIn`. -/
theorem newHH_unbounded_counterexample_fin4 :
    let dOut : Fin 4 → ℕ := ![0, 1, 2, 4]
    let dIn : Fin 4 → ℕ := ![3, 2, 1, 1]
    (∀ j, 0 < dOut j + dIn j) ∧ ∑ j, dOut j = ∑ j, dIn j ∧ IsNormalOrder dOut dIn ∧
    0 < dOut (Fin.last 3) ∧
    IsBiGraphicalZ
      (fun x : NonzeroActiveVerts (newHHOut dOut) (newHHIn dOut dIn) ↦ newHHOut dOut x.1)
      (fun x ↦ newHHIn dOut dIn x.1) ∧
    ¬ IsBiGraphical dOut dIn := by
  dsimp only; refine ⟨by decide, by decide, ?_, by decide, ?_, ?_⟩
  · rw [isNormalOrder_iff_forall_lt]; intro u w; simp only [degOrderLe_iff]; revert u w; decide
  · rw [isBiGraphicalZ_nonzeroActiveVerts_iff]
    refine ⟨⟨fun u w ↦ w < u ∧ u ≠ Fin.last 3⟩, fun v hv ↦ lt_irrefl v hv.1, fun v ↦ ?_, fun v ↦ ?_⟩
    · rw [Digraph.outDegree_eq_card_filter]; revert v; decide
    · rw [Digraph.inDegree_eq_card_filter]; revert v; decide
  · rintro ⟨D, hD⟩
    have hlt := hD.outDegree_lt_card (Fin.last 3)
    change 4 < Fintype.card (Fin 4) at hlt; simp at hlt

/-- Joint intended-domain non-vacuity witness on `Fin 4` satisfying all standing non-isolation,
normal-order, positivity, and degree-bound assumptions together with `IsBiGraphical dOut dIn`. -/
theorem newHH_intended_domain_witness_fin4 :
    ∃ dOut dIn : Fin 4 → ℕ,
      (∀ j, 0 < dOut j + dIn j) ∧ IsNormalOrder dOut dIn ∧
      0 < dOut (Fin.last 3) ∧ dOut (Fin.last 3) ≤ 3 ∧ IsBiGraphical dOut dIn := by
  refine ⟨![1, 1, 1, 2], ![2, 1, 1, 1], by decide, ?_, by decide, by decide, ?_⟩
  · rw [isNormalOrder_iff_forall_lt]; intro u w; simp only [degOrderLe_iff]; revert u w; decide
  · refine ⟨⟨fun u w ↦ (u = 0 ∧ w = 3) ∨ (u = 1 ∧ w = 0) ∨ (u = 2 ∧ w = 1) ∨
        (u = 3 ∧ (w = 0 ∨ w = 2))⟩, ?_, fun v ↦ ?_, fun v ↦ ?_⟩
    · intro v; revert v; decide
    · rw [Digraph.outDegree_eq_card_filter]; revert v; decide
    · rw [Digraph.inDegree_eq_card_filter]; revert v; decide

end DirectedHavelHakimi

end Papers.arxiv_0905_4913
