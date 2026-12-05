module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasco Manquinho, Joao Marques-Silva, Jordi
   Planes, "Algorithms for Weighted Boolean Optimization", arXiv:0903.0843,
   https://arxiv.org/abs/0903.0843. Original paper copyright (c) 2009 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0903_0843.WBO
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.Correctness
public import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.PolyTime
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Graph Matching Reduction for WBO Relaxation-Variable Sharing

This module formalizes the graph-matching reduction from Section 4.1 (`main.tex:630-640`) of
Manquinho, Marques-Silva, and Planes, *"Algorithms for Weighted Boolean Optimization"*
(`arXiv:0903.0843`): minimizing the number of fresh relaxation variables under the pairwise
sharing reduction rule is equivalent to computing a maximum-cardinality matching in the sharing
compatibility graph, which is solvable in polynomial time (Edmonds 1965).

We connect directly to Mathlib's `SimpleGraph.Subgraph.IsMatching` and to `CslibFrontier`'s
polynomial-time maximum-cardinality matching algorithm (`Cslib.Complexity.Graph.maximumMatching`
and `Cslib.Complexity.Graph.computableInPolyTime_maximumMatching`).

## Main definitions

* `Papers.arxiv_0903_0843.sharingGraph` and `sharingCslibGraph`: undirected sharing
  compatibility graph on soft core constraints (`main.tex:633-636`).
* `Papers.arxiv_0903_0843.PairwiseSharing`: pairwise relaxation-variable sharing scheme.
* `Papers.arxiv_0903_0843.IsValidEdgeMatching` and `pairwiseSharingOfEdgeMatching`:
  construction of a pairwise sharing scheme using `k - |M|` variables from any valid matching `M`.
* `Papers.arxiv_0903_0843.edgeMatchingStrategy`, `maxMatchingStrategy`, `wboMaxSharing`:
  WBO algorithm equipped with matching-based relaxation-variable sharing.

## Main results

* `PairwiseSharing.toMatching_isMatching` and `PairwiseSharing.card_le_add_matching`:
  every pairwise sharing scheme using `p` variables induces a matching `M` with `k - |M| ≤ p`.
* `minRelaxVars_eq_sub_maxMatching`: exact equivalence between minimum pairwise relaxation
  variables and `k - |M_max|` for a maximum-cardinality matching `M_max`.
* `computableInPolyTime_maximumMatching_recall`: polynomial-time computability of
  maximum-cardinality matching (`main.tex:636-638`).
* `wboMaxSharing_correct`: termination and exact optimality of WBO with maximum-cardinality
  matching relaxation-variable sharing.
-/

public section

namespace Papers.arxiv_0903_0843

open Cslib.Logic.PL

/-! ### Sharing Compatibility Graph (`main.tex` §4.1, L633-636) -/

/-- The undirected **sharing compatibility graph** of a list of soft pseudo-Boolean constraints
`cs` (`main.tex` §4.1, L633-636): vertices are constraints `Fin cs.length`, and an edge connects
distinct constraints `i ≠ j` satisfying `CanShareRelaxVar cs[i] cs[j]`. -/
@[expose]
def sharingGraph (cs : List PBConstr) : SimpleGraph (Fin cs.length) where
  Adj i j := i ≠ j ∧ CanShareRelaxVar cs[i] cs[j]
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Concrete `Cslib.Complexity.Graph` representation of `sharingGraph cs` over vertices
`0, ..., cs.length - 1`, enabling direct invocation of `Cslib.Complexity.Graph.maximumMatching`
and its polynomial-time computability theorem. -/
@[expose]
def sharingCslibGraph (cs : List PBConstr) : Cslib.Complexity.Graph where
  vertices := List.range cs.length
  edges := (List.finRange cs.length).flatMap fun i =>
    (List.finRange cs.length).filterMap fun j =>
      if i.val < j.val ∧ canShareRelaxVarBool cs[i] cs[j] then some (i.val, j.val) else none

/-- Vertex equivalence between `Fin cs.length` and the vertex subtype of `sharingCslibGraph cs`. -/
@[expose]
def sharingGraphVertexEquiv (cs : List PBConstr) :
    Fin cs.length ≃ {v // v ∈ (sharingCslibGraph cs).vertices} where
  toFun i := ⟨i.val, List.mem_range.2 i.isLt⟩
  invFun v := ⟨v.val, List.mem_range.1 v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem mem_sharingCslibGraph_edges_iff {cs : List PBConstr} {u v : ℕ} :
    (u, v) ∈ (sharingCslibGraph cs).edges ↔
      ∃ (hu : u < cs.length) (hv : v < cs.length),
        u < v ∧ CanShareRelaxVar cs[u] cs[v] := by
  simp only [sharingCslibGraph, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, j, h⟩
    split_ifs at h with hc
    cases h
    exact ⟨i.isLt, j.isLt, hc.1, (canShareRelaxVarBool_eq_true_iff _ _).1 hc.2⟩
  · rintro ⟨hu, hv, hlt, hsh⟩
    refine ⟨⟨u, hu⟩, ⟨v, hv⟩, ?_⟩
    have hc : u < v ∧ canShareRelaxVarBool cs[u] cs[v] = true :=
      ⟨hlt, (canShareRelaxVarBool_eq_true_iff _ _).2 hsh⟩
    simp [hc]

/-- Graph isomorphism between `sharingGraph cs` and `(sharingCslibGraph cs).induced`. -/
def sharingGraphIso (cs : List PBConstr) :
    sharingGraph cs ≃g (sharingCslibGraph cs).induced where
  toEquiv := sharingGraphVertexEquiv cs
  map_rel_iff' := by
    intro i j
    simp only [sharingGraphVertexEquiv, Equiv.coe_fn_mk, Cslib.Complexity.Graph.induced_adj,
      Cslib.Complexity.Graph.toSimpleGraph_adj, sharingGraph, mem_sharingCslibGraph_edges_iff]
    constructor
    · rintro ⟨hne, ⟨_, _, _, h1⟩ | ⟨_, _, _, h2⟩⟩
      · exact ⟨fun h => hne (congrArg Fin.val h), h1⟩
      · exact ⟨fun h => hne (congrArg Fin.val h), h2.symm⟩
    · rintro ⟨hne, hsh⟩
      have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
      refine ⟨hne', ?_⟩
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · left; exact ⟨i.isLt, j.isLt, hlt, hsh⟩
      · right; exact ⟨j.isLt, i.isLt, hgt, hsh.symm⟩

/-! ### Pairwise Sharing Schemes and Matching Lower Bound -/

/-- A **pairwise relaxation-variable sharing scheme** (`main.tex` §4.1, L576-636) on `cs` using
`numVars` relaxation variables: maps each constraint `i : Fin cs.length` to a variable slot
`slot i : Fin numVars` such that every slot is shared by at most 2 constraints and any two
distinct constraints sharing a slot satisfy `CanShareRelaxVar cs[i] cs[j]`. -/
structure PairwiseSharing (cs : List PBConstr) (numVars : ℕ) where
  /-- Relaxation variable assigned to each core constraint. -/
  slot : Fin cs.length → Fin numVars
  /-- At most two constraints share any relaxation variable (pairwise rule). -/
  atMostTwo : ∀ g : Fin numVars, (Finset.univ.filter fun i => slot i = g).card ≤ 2
  /-- Any two distinct constraints sharing a variable satisfy the sharing condition. -/
  compat : ∀ i j, i ≠ j → slot i = slot j → CanShareRelaxVar cs[i] cs[j]

/-- Build the matching subgraph of `sharingGraph cs` consisting of all pairs of constraints that
share a relaxation variable in a `PairwiseSharing` scheme. -/
def PairwiseSharing.toMatching {cs : List PBConstr} {p : ℕ} (S : PairwiseSharing cs p) :
    (sharingGraph cs).Subgraph where
  verts := {i | ∃ j, i ≠ j ∧ S.slot i = S.slot j}
  Adj i j := i ≠ j ∧ S.slot i = S.slot j
  adj_sub h := ⟨h.1, S.compat _ _ h.1 h.2⟩
  edge_vert h := ⟨_, h.1, h.2⟩
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩

/-- The subgraph induced by the shared pairs of a `PairwiseSharing` is a matching in
`sharingGraph cs`. -/
theorem PairwiseSharing.toMatching_isMatching {cs : List PBConstr} {p : ℕ}
    (S : PairwiseSharing cs p) : S.toMatching.IsMatching := by
  intro i hi
  obtain ⟨j, hne, heq⟩ := hi
  refine ⟨j, ⟨hne, heq⟩, fun k ⟨hnik, heqik⟩ => ?_⟩
  by_contra hjk
  have hsub : ({i, j, k} : Finset (Fin cs.length)) ⊆
      Finset.univ.filter (fun x => S.slot x = S.slot i) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl | rfl
    · rfl
    · exact heq.symm
    · exact heqik.symm
  have hcard3 : ({i, j, k} : Finset (Fin cs.length)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [Ne.symm hjk]
    · simp [hne, hnik]
  have hle := (Finset.card_le_card hsub).trans (S.atMostTwo (S.slot i))
  omega

private noncomputable def fiberPairEdge {α : Type*} [DecidableEq α] (A : Finset α)
    (h : A.card = 2) : Sym2 α :=
  let hp := Finset.card_eq_two.1 h
  s(hp.choose, hp.choose_spec.choose)

private theorem fiberPairEdge_spec {α : Type*} [DecidableEq α] {A : Finset α} (h : A.card = 2) :
    ∃ x y, x ≠ y ∧ x ∈ A ∧ y ∈ A ∧ fiberPairEdge A h = s(x, y) := by
  unfold fiberPairEdge
  have hp := Finset.card_eq_two.1 h
  let x := hp.choose
  let y := hp.choose_spec.choose
  have hxy : x ≠ y := hp.choose_spec.choose_spec.1
  have hset : A = {x, y} := hp.choose_spec.choose_spec.2
  exact ⟨x, y, hxy, hset.symm ▸ Finset.mem_insert_self x {y},
    hset.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y), rfl⟩

/-- **Matching Lower Bound on Relaxation Variables (`main.tex` §4.1, L630-636):**
Every `PairwiseSharing cs p` using `p` relaxation variables satisfies
`cs.length ≤ p + S.toMatching.edgeSet.ncard`, i.e. `cs.length - S.toMatching.edgeSet.ncard ≤ p`. -/
theorem PairwiseSharing.card_le_add_matching {cs : List PBConstr} {p : ℕ}
    (S : PairwiseSharing cs p) :
    cs.length ≤ p + S.toMatching.edgeSet.ncard := by
  classical
  let fiber : Fin p → Finset (Fin cs.length) := fun g => Finset.univ.filter fun i => S.slot i = g
  let pairSlots : Finset (Fin p) := Finset.univ.filter fun g => (fiber g).card = 2
  have hsum_fibers : ∑ g : Fin p, (fiber g).card = cs.length := by
    simpa [fiber, Fintype.card_fin] using
      (Finset.sum_card_fiberwise_eq_card_filter (s := Finset.univ) (t := Finset.univ)
        (g := S.slot))
  have hsum_le : ∑ g : Fin p, (fiber g).card ≤ p + pairSlots.card := by
    have hpt : ∀ g : Fin p, (fiber g).card ≤ 1 + if g ∈ pairSlots then 1 else 0 := fun g => by
      have h2 : (fiber g).card ≤ 2 := S.atMostTwo g
      by_cases hg : (fiber g).card = 2
      · have hmem : g ∈ pairSlots := Finset.mem_filter.2 ⟨Finset.mem_univ g, hg⟩
        simp [hmem, hg]
      · have hmem : g ∉ pairSlots := fun hm => hg (Finset.mem_filter.1 hm).2
        simp [hmem]; omega
    calc ∑ g : Fin p, (fiber g).card
        ≤ ∑ g : Fin p, (1 + if g ∈ pairSlots then 1 else 0) :=
          Finset.sum_le_sum fun g _ => hpt g
      _ = ∑ _g : Fin p, 1 + ∑ g : Fin p, (if g ∈ pairSlots then 1 else 0) :=
          Finset.sum_add_distrib
      _ = p + pairSlots.card := by
          simp
  have hpair_le_edges : pairSlots.card ≤ S.toMatching.edgeSet.ncard := by
    let mkEdge : pairSlots → S.toMatching.edgeSet := fun g =>
      ⟨fiberPairEdge (fiber g.1) (Finset.mem_filter.1 g.2).2, by
        obtain ⟨x, y, hxy, hx, hy, heq⟩ := fiberPairEdge_spec (Finset.mem_filter.1 g.2).2
        rw [heq]
        have hsx : S.slot x = g.1 := (Finset.mem_filter.1 hx).2
        have hsy : S.slot y = g.1 := (Finset.mem_filter.1 hy).2
        exact ⟨hxy, hsx.trans hsy.symm⟩⟩
    have hinj : Function.Injective mkEdge := by
      intro g₁ g₂ heq
      have hval : fiberPairEdge (fiber g₁.1) (Finset.mem_filter.1 g₁.2).2 =
          fiberPairEdge (fiber g₂.1) (Finset.mem_filter.1 g₂.2).2 :=
        congrArg Subtype.val heq
      obtain ⟨x₁, y₁, _, hx₁, _, heq₁⟩ := fiberPairEdge_spec (Finset.mem_filter.1 g₁.2).2
      obtain ⟨x₂, y₂, _, hx₂, hy₂, heq₂⟩ := fiberPairEdge_spec (Finset.mem_filter.1 g₂.2).2
      rw [heq₁, heq₂] at hval
      have hsx₁ : S.slot x₁ = g₁.1 := (Finset.mem_filter.1 hx₁).2
      have hsx₂ : S.slot x₂ = g₂.1 := (Finset.mem_filter.1 hx₂).2
      have hsy₂ : S.slot y₂ = g₂.1 := (Finset.mem_filter.1 hy₂).2
      have hmem : x₁ ∈ s(x₂, y₂) := hval ▸ Sym2.mem_mk_left x₁ y₁
      apply Subtype.ext
      rcases Sym2.mem_iff.1 hmem with rfl | rfl
      · exact hsx₁.symm.trans hsx₂
      · exact hsx₁.symm.trans hsy₂
    have hcard_le := Fintype.card_le_of_injective mkEdge hinj
    have hncard : S.toMatching.edgeSet.ncard = Fintype.card S.toMatching.edgeSet := by
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
    rw [hncard]
    simpa [Fintype.card_coe] using hcard_le
  omega

/-! ### Edge-List Matching to Pairwise Sharing & Maximum-Matching Optimality -/

/-- Vertices in `0, ..., n - 1` not incident to any edge in `edges`. -/
@[expose]
def unmatchedIndices (n : ℕ) (edges : List (ℕ × ℕ)) : List ℕ :=
  (List.range n).filter fun v => !(edges.any fun e => e.1 == v || e.2 == v)

/-- Assign relaxation-variable slot index to vertex `v < n` given matched pairs `edges` and
`unmatchedIndices n edges`. -/
@[expose]
def matchingSlotIdx (n : ℕ) (edges : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  match edges.findIdx? fun e => e.1 == v || e.2 == v with
  | some k => k
  | none => edges.length + (findPos? (unmatchedIndices n edges) v).getD 0

/-- Valid edge-list matching specification on `cs : List PBConstr`: every edge connects two
distinct indices `< cs.length` satisfying `CanShareRelaxVar`, and all endpoints across edges
are pairwise distinct. -/
@[expose]
def IsValidEdgeMatching (cs : List PBConstr) (edges : List (ℕ × ℕ)) : Prop :=
  (∀ e ∈ edges, ∃ (h1 : e.1 < cs.length) (h2 : e.2 < cs.length),
      e.1 ≠ e.2 ∧ CanShareRelaxVar cs[e.1] cs[e.2]) ∧
    (edges.flatMap fun e => [e.1, e.2]).Nodup

private theorem length_filter_add_not {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter fun x => !p x).length = l.length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p a <;> simp <;> omega

private theorem isValidEdgeMatching_maximumMatching (cs : List PBConstr) :
    IsValidEdgeMatching cs (sharingCslibGraph cs).maximumMatching := by
  set G := sharingCslibGraph cs
  have hM := Cslib.Complexity.Graph.maximumMatchingSubgraph_isMaximumMatching G
  have hMatch : G.maximumMatchingSubgraph.IsMatching := hM.1
  constructor
  · intro e he
    have hmem := Cslib.Complexity.Graph.of_mem_maximumMatching he
    have h1 : e.1 < cs.length := List.mem_range.1 hmem.2.2.1
    have h2 : e.2 < cs.length := List.mem_range.1 hmem.2.2.2
    have hadj : G.induced.Adj ⟨e.1, hmem.2.2.1⟩ ⟨e.2, hmem.2.2.2⟩ := by
      rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj]
      exact ⟨hmem.2.1, Or.inl hmem.1⟩
    have hadj' : (sharingGraph cs).Adj ⟨e.1, h1⟩ ⟨e.2, h2⟩ :=
      (sharingGraphIso cs).map_rel_iff'.1 hadj
    exact ⟨h1, h2, hmem.2.1, hadj'.2⟩
  · have hpos_nodup := Cslib.Complexity.Graph.nodup_maximumMatchingPositions G
    have hpos_lt : ∀ i ∈ G.maximumMatchingPositions, i < G.edgeList.length :=
      fun _ hi => Cslib.Complexity.Graph.maximumMatchingPositions_lt hi
    have hmax_eq := Cslib.Complexity.Graph.maximumMatching_eq_edgesAtPositions G
    have hflat_nodup : ∀ (es : List (ℕ × ℕ)),
        (∀ e ∈ es, ∃ (h1 : e.1 ∈ G.vertices) (h2 : e.2 ∈ G.vertices),
          e.1 ≠ e.2 ∧ G.maximumMatchingSubgraph.Adj ⟨e.1, h1⟩ ⟨e.2, h2⟩) →
        (es.Pairwise fun a b => a ≠ b ∧ a ≠ b.swap) →
        (es.flatMap fun e => [e.1, e.2]).Nodup := by
      intro es
      induction es with
      | nil => intro _ _; exact List.nodup_nil
      | cons e es ih =>
        intro hall hpair
        rw [List.pairwise_cons] at hpair
        obtain ⟨he1, he2, hene, headj⟩ := hall e List.mem_cons_self
        have htail := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)) hpair.2
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
        have hnot1 : e.1 ∉ es.flatMap fun f => [f.1, f.2] := by
          intro hm
          obtain ⟨f, hf, hmf⟩ := List.mem_flatMap.1 hm
          obtain ⟨hf1, hf2, _, hfadj0⟩ := hall f (List.mem_cons_of_mem _ hf)
          have hneq := hpair.1 f hf
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmf
          rcases hmf with hfe1 | hfe2
          · have hfadj : G.maximumMatchingSubgraph.Adj ⟨e.1, he1⟩ ⟨f.2, hf2⟩ := by
              have : (⟨e.1, he1⟩ : {v // v ∈ G.vertices}) = ⟨f.1, hf1⟩ := Subtype.ext hfe1
              rw [this]; exact hfadj0
            have huniq := (hMatch headj.fst_mem).unique headj hfadj
            have hfe2' : e.2 = f.2 := congrArg Subtype.val huniq
            exact hneq.1 (Prod.ext hfe1 hfe2')
          · have hfadj : G.maximumMatchingSubgraph.Adj ⟨e.1, he1⟩ ⟨f.1, hf1⟩ := by
              have : (⟨e.1, he1⟩ : {v // v ∈ G.vertices}) = ⟨f.2, hf2⟩ := Subtype.ext hfe2
              rw [this]; exact hfadj0.symm
            have huniq := (hMatch headj.fst_mem).unique headj hfadj
            have hfe1' : e.2 = f.1 := congrArg Subtype.val huniq
            exact hneq.2 (Prod.ext hfe2 hfe1')
        have hnot2 : e.2 ∉ es.flatMap fun f => [f.1, f.2] := by
          intro hm
          obtain ⟨f, hf, hmf⟩ := List.mem_flatMap.1 hm
          obtain ⟨hf1, hf2, _, hfadj0⟩ := hall f (List.mem_cons_of_mem _ hf)
          have hneq := hpair.1 f hf
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmf
          rcases hmf with hfe1 | hfe2
          · have hfadj : G.maximumMatchingSubgraph.Adj ⟨e.2, he2⟩ ⟨f.2, hf2⟩ := by
              have : (⟨e.2, he2⟩ : {v // v ∈ G.vertices}) = ⟨f.1, hf1⟩ := Subtype.ext hfe1
              rw [this]; exact hfadj0
            have huniq := (hMatch headj.snd_mem).unique headj.symm hfadj
            have hfe2' : e.1 = f.2 := congrArg Subtype.val huniq
            exact hneq.2 (Prod.ext hfe2' hfe1)
          · have hfadj : G.maximumMatchingSubgraph.Adj ⟨e.2, he2⟩ ⟨f.1, hf1⟩ := by
              have : (⟨e.2, he2⟩ : {v // v ∈ G.vertices}) = ⟨f.2, hf2⟩ := Subtype.ext hfe2
              rw [this]; exact hfadj0.symm
            have huniq := (hMatch headj.snd_mem).unique headj.symm hfadj
            have hfe1' : e.1 = f.1 := congrArg Subtype.val huniq
            exact hneq.1 (Prod.ext hfe1' hfe2)
        exact ⟨fun hm => by
          rcases List.mem_cons.1 hm with h12 | hm'
          · exact hene h12
          · exact hnot1 hm', hnot2, htail⟩
    apply hflat_nodup
    · intro e he
      have hmem := Cslib.Complexity.Graph.of_mem_maximumMatching he
      refine ⟨hmem.2.2.1, hmem.2.2.2, hmem.2.1, ?_⟩
      exact (Cslib.Complexity.Graph.maximumMatchingSubgraph_adj_iff G
        ⟨e.1, hmem.2.2.1⟩ ⟨e.2, hmem.2.2.2⟩).2 (Or.inl he)
    · rw [hmax_eq, Cslib.Complexity.Graph.edgesAtPositions]
      rw [List.pairwise_map]
      have hpair_pos : ∀ (ps : List ℕ), ps.Nodup → (∀ i ∈ ps, i < G.edgeList.length) →
          ps.Pairwise fun i j =>
            G.edgeList.getD i (0, 0) ≠ G.edgeList.getD j (0, 0) ∧
            G.edgeList.getD i (0, 0) ≠ (G.edgeList.getD j (0, 0)).swap := by
        intro ps hnd hlt
        rw [List.pairwise_iff_getElem]
        intro a b ha hb hab
        have hia := hlt _ (List.getElem_mem ha)
        have hib := hlt _ (List.getElem_mem hb)
        have hne_ij : ps[a] ≠ ps[b] := fun heq =>
          absurd ((List.Nodup.getElem_inj_iff hnd).1 heq) (Nat.ne_of_lt hab)
        refine ⟨fun heq => hne_ij (Cslib.Complexity.Graph.eq_of_getD_edgeList hia hib (Or.inl heq)),
          fun heq => hne_ij (Cslib.Complexity.Graph.eq_of_getD_edgeList hia hib (Or.inr heq))⟩
      exact hpair_pos _ hpos_nodup hpos_lt

private theorem flatMap_pair_length (edges : List (ℕ × ℕ)) :
    (edges.flatMap fun e => [e.1, e.2]).length = 2 * edges.length := by
  induction edges with
  | nil => simp
  | cons e es ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
    omega

private theorem unmatchedIndices_length {cs : List PBConstr} {edges : List (ℕ × ℕ)}
    (hvalid : IsValidEdgeMatching cs edges) :
    edges.length + (unmatchedIndices cs.length edges).length = cs.length - edges.length := by
  have hflat_nodup := hvalid.2
  have hflat_len : (edges.flatMap fun e => [e.1, e.2]).length = 2 * edges.length :=
    flatMap_pair_length edges
  have hsub : ∀ v ∈ edges.flatMap (fun e => [e.1, e.2]), v ∈ List.range cs.length := by
    intro v hv
    obtain ⟨e, he, hve⟩ := List.mem_flatMap.1 hv
    obtain ⟨h1, h2, _, _⟩ := hvalid.1 e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hve
    rcases hve with rfl | rfl
    · exact List.mem_range.2 h1
    · exact List.mem_range.2 h2
  have hmem_any : ∀ v, (edges.any fun e => e.1 == v || e.2 == v) = true ↔
      v ∈ edges.flatMap (fun e => [e.1, e.2]) := by
    intro v
    simp only [List.any_eq_true, Bool.or_eq_true, beq_iff_eq, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false]
    constructor <;> rintro ⟨e, he, h | h⟩ <;> exact ⟨e, he, by omega⟩
  have hpart :
      ((List.range cs.length).filter (fun v => edges.any fun e => e.1 == v || e.2 == v)).length +
        (unmatchedIndices cs.length edges).length = cs.length := by
    simpa [unmatchedIndices] using
      length_filter_add_not (List.range cs.length)
        (fun v => edges.any fun e => e.1 == v || e.2 == v)
  have hmatched_len :
      ((List.range cs.length).filter (fun v => edges.any fun e => e.1 == v || e.2 == v)).length =
        2 * edges.length := by
    have hnd1 : ((List.range cs.length).filter
        (fun v => edges.any fun e => e.1 == v || e.2 == v)).Nodup :=
      List.nodup_range.filter _
    have hfin : ((List.range cs.length).filter
        (fun v => edges.any fun e => e.1 == v || e.2 == v)).toFinset =
        (edges.flatMap fun e => [e.1, e.2]).toFinset := by
      ext v
      simp only [List.mem_toFinset, List.mem_filter, hmem_any, and_iff_right_iff_imp]
      exact hsub v
    have hcard := congrArg Finset.card hfin
    rw [List.toFinset_card_of_nodup hnd1] at hcard
    rw [List.toFinset_card_of_nodup hflat_nodup, hflat_len] at hcard
    exact hcard
  omega

private theorem mem_unmatchedIndices_of_findIdx?_none {n : ℕ} {edges : List (ℕ × ℕ)} {v : ℕ}
    (hv : v < n) (hf : edges.findIdx? (fun e => e.1 == v || e.2 == v) = none) :
    v ∈ unmatchedIndices n edges := by
  simp only [unmatchedIndices, List.mem_filter, List.mem_range, Bool.not_eq_true',
    List.any_eq_false]
  refine ⟨hv, fun e he => ?_⟩
  have hfalse := List.findIdx?_eq_none_iff.1 hf e he
  simp [hfalse]

/-- Construct a `PairwiseSharing cs (cs.length - edges.length)` from any valid edge matching
`edges` on `cs` (`main.tex` §4.1, L630-638). -/
def pairwiseSharingOfEdgeMatching {cs : List PBConstr} {edges : List (ℕ × ℕ)}
    (hvalid : IsValidEdgeMatching cs edges) :
    PairwiseSharing cs (cs.length - edges.length) where
  slot i := ⟨matchingSlotIdx cs.length edges i.val, by
    have hlen := unmatchedIndices_length hvalid
    unfold matchingSlotIdx
    cases hf : edges.findIdx? (fun e => e.1 == i.val || e.2 == i.val) with
    | some k =>
      dsimp only
      obtain ⟨hk, _, _⟩ := List.findIdx?_eq_some_iff_getElem.1 hf
      omega
    | none =>
      dsimp only
      have hmem := mem_unmatchedIndices_of_findIdx?_none i.isLt hf
      cases hp : findPos? (unmatchedIndices cs.length edges) i.val with
      | none => exact absurd hmem (findPos?_eq_none_iff.1 hp)
      | some m =>
        obtain ⟨hm, _⟩ := findPos?_eq_some_spec hp
        simp only [Option.getD_some]
        omega⟩
  atMostTwo g := by
    classical
    have huniq_edge : ∀ k (hk : k < edges.length),
        ∀ i : Fin cs.length, matchingSlotIdx cs.length edges i.val = k →
          i.val = edges[k].1 ∨ i.val = edges[k].2 := by
      intro k hk i hslot
      unfold matchingSlotIdx at hslot
      cases hf : edges.findIdx? (fun e => e.1 == i.val || e.2 == i.val) with
      | none =>
        rw [hf] at hslot
        dsimp only at hslot
        omega
      | some k' =>
        rw [hf] at hslot
        dsimp only at hslot
        subst hslot
        obtain ⟨_, hget, _⟩ := List.findIdx?_eq_some_iff_getElem.1 hf
        simp only [Bool.or_eq_true, beq_iff_eq] at hget
        exact hget.imp Eq.symm Eq.symm
    have huniq_unm : ∀ m,
        ∀ i j : Fin cs.length,
          matchingSlotIdx cs.length edges i.val = edges.length + m →
          matchingSlotIdx cs.length edges j.val = edges.length + m →
          i = j := by
      intro m i j hi hj
      unfold matchingSlotIdx at hi hj
      cases hfi : edges.findIdx? (fun e => e.1 == i.val || e.2 == i.val) with
      | some k =>
        obtain ⟨hk, _, _⟩ := List.findIdx?_eq_some_iff_getElem.1 hfi
        rw [hfi] at hi; dsimp only at hi; omega
      | none =>
        cases hfj : edges.findIdx? (fun e => e.1 == j.val || e.2 == j.val) with
        | some k =>
          obtain ⟨hk, _, _⟩ := List.findIdx?_eq_some_iff_getElem.1 hfj
          rw [hfj] at hj; dsimp only at hj; omega
        | none =>
          rw [hfi] at hi; rw [hfj] at hj
          dsimp only at hi hj
          have hmi := mem_unmatchedIndices_of_findIdx?_none i.isLt hfi
          have hmj := mem_unmatchedIndices_of_findIdx?_none j.isLt hfj
          cases hpi : findPos? (unmatchedIndices cs.length edges) i.val with
          | none => exact absurd hmi (findPos?_eq_none_iff.1 hpi)
          | some mi =>
            cases hpj : findPos? (unmatchedIndices cs.length edges) j.val with
            | none => exact absurd hmj (findPos?_eq_none_iff.1 hpj)
            | some mj =>
              rw [hpi, Option.getD_some] at hi
              rw [hpj, Option.getD_some] at hj
              have hmeq : mi = mj := by omega
              subst hmeq
              exact Fin.ext (findPos?_injective hpi hpj)
    by_cases hkg : g.val < edges.length
    · obtain ⟨h1, h2, _, _⟩ := hvalid.1 edges[g.val] (List.getElem_mem hkg)
      have hsub : (Finset.univ.filter fun i : Fin cs.length =>
            (⟨matchingSlotIdx cs.length edges i.val, by
              have hlen := unmatchedIndices_length hvalid
              unfold matchingSlotIdx
              cases hf : edges.findIdx? (fun e => e.1 == i.val || e.2 == i.val) with
              | some k =>
                dsimp only
                obtain ⟨hk, _, _⟩ := List.findIdx?_eq_some_iff_getElem.1 hf
                omega
              | none =>
                dsimp only
                have hmem := mem_unmatchedIndices_of_findIdx?_none i.isLt hf
                cases hp : findPos? (unmatchedIndices cs.length edges) i.val with
                | none => exact absurd hmem (findPos?_eq_none_iff.1 hp)
                | some m =>
                  obtain ⟨hm, _⟩ := findPos?_eq_some_spec hp
                  simp only [Option.getD_some]
                  omega⟩ : Fin (cs.length - edges.length)) = g) ⊆
          ({⟨edges[g.val].1, h1⟩, ⟨edges[g.val].2, h2⟩} : Finset (Fin cs.length)) := by
        intro i hi
        have hslot : matchingSlotIdx cs.length edges i.val = g.val :=
          congrArg Fin.val (Finset.mem_filter.1 hi).2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases huniq_edge g.val hkg i hslot with h | h
        · left; exact Fin.ext h
        · right; exact Fin.ext h
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · have hsub_one : (Finset.univ.filter fun i : Fin cs.length =>
            (⟨matchingSlotIdx cs.length edges i.val, by
              have hlen := unmatchedIndices_length hvalid
              unfold matchingSlotIdx
              cases hf : edges.findIdx? (fun e => e.1 == i.val || e.2 == i.val) with
              | some k =>
                dsimp only
                obtain ⟨hk, _, _⟩ := List.findIdx?_eq_some_iff_getElem.1 hf
                omega
              | none =>
                dsimp only
                have hmem := mem_unmatchedIndices_of_findIdx?_none i.isLt hf
                cases hp : findPos? (unmatchedIndices cs.length edges) i.val with
                | none => exact absurd hmem (findPos?_eq_none_iff.1 hp)
                | some m =>
                  obtain ⟨hm, _⟩ := findPos?_eq_some_spec hp
                  simp only [Option.getD_some]
                  omega⟩ : Fin (cs.length - edges.length)) = g).card ≤ 1 := by
        refine Finset.card_le_one.2 fun a ha b hb => ?_
        have hsa : matchingSlotIdx cs.length edges a.val = g.val :=
          congrArg Fin.val (Finset.mem_filter.1 ha).2
        have hsb : matchingSlotIdx cs.length edges b.val = g.val :=
          congrArg Fin.val (Finset.mem_filter.1 hb).2
        have hm : g.val = edges.length + (g.val - edges.length) := by omega
        exact huniq_unm (g.val - edges.length) a b (hsa.trans hm) (hsb.trans hm)
      omega
  compat i j hne heq := by
    have hslot : matchingSlotIdx cs.length edges i.val = matchingSlotIdx cs.length edges j.val :=
      congrArg Fin.val heq
    unfold matchingSlotIdx at hslot
    cases hfi : edges.findIdx? (fun e => e.1 == i.val || e.2 == i.val) with
    | some ki =>
      cases hfj : edges.findIdx? (fun e => e.1 == j.val || e.2 == j.val) with
      | some kj =>
        rw [hfi, hfj] at hslot
        dsimp only at hslot
        subst hslot
        obtain ⟨hki_lt, hki_eq, _⟩ := List.findIdx?_eq_some_iff_getElem.1 hfi
        obtain ⟨_, hkj_eq, _⟩ := List.findIdx?_eq_some_iff_getElem.1 hfj
        have hi_or : edges[ki].1 = i.val ∨ edges[ki].2 = i.val := by
          simpa [Bool.or_eq_true, beq_iff_eq] using hki_eq
        have hj_or : edges[ki].1 = j.val ∨ edges[ki].2 = j.val := by
          simpa [Bool.or_eq_true, beq_iff_eq] using hkj_eq
        obtain ⟨_, _, _, hsh⟩ := hvalid.1 edges[ki] (List.getElem_mem hki_lt)
        rcases hi_or with h1 | h1 <;> rcases hj_or with h2 | h2
        · exact absurd (Fin.ext (h1.symm.trans h2)) hne
        · simpa [h1, h2] using hsh
        · simpa [h1, h2] using hsh.symm
        · exact absurd (Fin.ext (h1.symm.trans h2)) hne
      | none =>
        obtain ⟨hki_lt, _, _⟩ := List.findIdx?_eq_some_iff_getElem.1 hfi
        rw [hfi, hfj] at hslot; dsimp only at hslot
        omega
    | none =>
      cases hfj : edges.findIdx? (fun e => e.1 == j.val || e.2 == j.val) with
      | some kj =>
        obtain ⟨hkj_lt, _, _⟩ := List.findIdx?_eq_some_iff_getElem.1 hfj
        rw [hfi, hfj] at hslot; dsimp only at hslot
        omega
      | none =>
        rw [hfi, hfj] at hslot; dsimp only at hslot
        have hmi := mem_unmatchedIndices_of_findIdx?_none i.isLt hfi
        have hmj := mem_unmatchedIndices_of_findIdx?_none j.isLt hfj
        cases hpi : findPos? (unmatchedIndices cs.length edges) i.val with
        | none => exact absurd hmi (findPos?_eq_none_iff.1 hpi)
        | some mi =>
          cases hpj : findPos? (unmatchedIndices cs.length edges) j.val with
          | none => exact absurd hmj (findPos?_eq_none_iff.1 hpj)
          | some mj =>
            rw [hpi, hpj, Option.getD_some, Option.getD_some] at hslot
            have hmeq : mi = mj := by omega
            subst hmeq
            exact absurd (Fin.ext (findPos?_injective hpi hpj)) hne

/-- The slot index assigned by `pairwiseSharingOfEdgeMatching` equals `matchingSlotIdx`. -/
theorem pairwiseSharingOfEdgeMatching_slot_val {cs : List PBConstr} {edges : List (ℕ × ℕ)}
    (hvalid : IsValidEdgeMatching cs edges) (i : Fin cs.length) :
    ((pairwiseSharingOfEdgeMatching hvalid).slot i).val =
      matchingSlotIdx cs.length edges i.val := by
  unfold pairwiseSharingOfEdgeMatching
  rfl

/-- **Exact Optimality of Maximum-Cardinality Matching for Minimizing Relaxation Variables
(`main.tex` §4.1, L630-638):**
The maximum-cardinality matching `(sharingCslibGraph cs).maximumMatching` produces a valid
pairwise sharing scheme using `cs.length - (sharingCslibGraph cs).maximumMatching.length`
relaxation variables, and no pairwise sharing scheme on `cs` can use fewer variables. -/
theorem minRelaxVars_eq_sub_maxMatching (cs : List PBConstr) :
    Nonempty (PairwiseSharing cs (cs.length - (sharingCslibGraph cs).maximumMatching.length)) ∧
      ∀ p, Nonempty (PairwiseSharing cs p) →
        cs.length - (sharingCslibGraph cs).maximumMatching.length ≤ p := by
  refine ⟨⟨pairwiseSharingOfEdgeMatching (isValidEdgeMatching_maximumMatching cs)⟩, ?_⟩
  rintro p ⟨S⟩
  have hlow := S.card_le_add_matching
  let iso := sharingGraphIso cs
  let M' : (sharingCslibGraph cs).induced.Subgraph := S.toMatching.map iso.toHom
  have hM' : M'.IsMatching := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := hv
    obtain ⟨w, hwu, huniq⟩ := S.toMatching_isMatching hu
    refine ⟨iso w, ⟨u, w, hwu, rfl, rfl⟩, ?_⟩
    rintro z ⟨u', w', huw', hu', rfl⟩
    have hu_eq : u' = u := iso.injective hu'
    subst hu_eq
    exact congrArg iso (huniq w' huw')
  have hedge_eq : S.toMatching.edgeSet.ncard = M'.edgeSet.ncard := by
    have hmap : M'.edgeSet = Sym2.map iso '' S.toMatching.edgeSet := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        simp only [SimpleGraph.Subgraph.mem_edgeSet, SimpleGraph.Subgraph.map_adj, M',
          Set.mem_image, Sym2.exists]
        constructor
        · rintro ⟨x, y, hxy, rfl, rfl⟩
          exact ⟨x, y, hxy, rfl⟩
        · rintro ⟨x, y, hxy, heq⟩
          have hpair : s(iso x, iso y) = s(a, b) := heq
          rcases Sym2.eq_iff.1 hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨x, y, hxy, rfl, rfl⟩
          · exact ⟨y, x, hxy.symm, rfl, rfl⟩
    rw [hmap, Set.ncard_image_of_injective _ (Sym2.map.injective iso.injective)]
  have hmax := Cslib.Complexity.Graph.maximumMatching_cardinality (sharingCslibGraph cs) M' hM'
  omega

/-- **Polynomial-Time Solvability of Maximum-Cardinality Matching (`main.tex` §4.1, L636-638,
citing Edmonds 1965):** direct recall of
`Cslib.Complexity.Graph.computableInPolyTime_maximumMatching`. -/
theorem computableInPolyTime_maximumMatching_recall :
    Turing.MultiTapeTM.ComputableInPolyTime Cslib.Complexity.Graph.maximumMatching
      Cslib.Complexity.encGraph Cslib.Complexity.Graph.encMatching :=
  Cslib.Complexity.Graph.computableInPolyTime_maximumMatching

/-- Helper assigning relaxation-variable slots to core constraints from a `PairwiseSharing`. -/
@[expose]
def assignOfPairwiseSharing {φ : WBO} (core : List (Fin φ.soft.length)) {p : ℕ}
    (S : PairwiseSharing (core.map fun j => φ.soft[j].1) p)
    (i : Fin φ.soft.length) : Option (Fin p) :=
  match h : findPos? core i with
  | none => none
  | some k => some (S.slot ⟨k, by simpa using (findPos?_eq_some_spec h).1⟩)

private theorem assignOfPairwiseSharing_valid {φ : WBO} (core : List (Fin φ.soft.length)) {p : ℕ}
    (S : PairwiseSharing (core.map fun j => φ.soft[j].1) p) :
    ValidRelaxAssign φ core p (assignOfPairwiseSharing core S) := by
  refine ⟨fun i => ?_, fun i j g hne hi hj σ => ?_⟩
  · unfold assignOfPairwiseSharing
    split
    · rename_i h
      simp [findPos?_eq_none_iff.1 h]
    · rename_i k h
      obtain ⟨hk, hki⟩ := findPos?_eq_some_spec h
      simp [hki ▸ List.getElem_mem hk]
  · unfold assignOfPairwiseSharing at hi hj
    split at hi
    · cases hi
    · rename_i k1 h1
      split at hj
      · cases hj
      · rename_i k2 h2
        have hslot :
            S.slot ⟨k1, by simpa using (findPos?_eq_some_spec h1).1⟩ =
              S.slot ⟨k2, by simpa using (findPos?_eq_some_spec h2).1⟩ :=
          (Option.some.inj hi).trans (Option.some.inj hj).symm
        have hk_ne :
            (⟨k1, by simpa using (findPos?_eq_some_spec h1).1⟩ :
              Fin (core.map fun j => φ.soft[j].1).length) ≠
            ⟨k2, by simpa using (findPos?_eq_some_spec h2).1⟩ := fun heq => by
          have hk : k1 = k2 := congrArg Fin.val heq
          subst hk
          exact hne (findPos?_injective h1 h2)
        have hsh := S.compat _ _ hk_ne hslot
        have h1eq : (core.map fun j => φ.soft[j].1)[
            (⟨k1, by simpa using (findPos?_eq_some_spec h1).1⟩ :
              Fin (core.map fun j => φ.soft[j].1).length)] = φ.soft[i].1 := by
          simp only [Fin.getElem_fin, List.getElem_map, (findPos?_eq_some_spec h1).2]
        have h2eq : (core.map fun j => φ.soft[j].1)[
            (⟨k2, by simpa using (findPos?_eq_some_spec h2).1⟩ :
              Fin (core.map fun j => φ.soft[j].1).length)] = φ.soft[j].1 := by
          simp only [Fin.getElem_fin, List.getElem_map, (findPos?_eq_some_spec h2).2]
        rw [h1eq, h2eq] at hsh
        exact not_both_unsat_of_canShareRelaxVar hsh σ

/-- Build a WBO `SharingStrategy` from any valid edge-matching chooser on core PB constraints. -/
def edgeMatchingStrategy
    (choose : (cs : List PBConstr) → {es : List (ℕ × ℕ) // IsValidEdgeMatching cs es}) :
    SharingStrategy where
  numVars φ core :=
    (core.map fun j => φ.soft[j].1).length - (choose (core.map fun j => φ.soft[j].1)).1.length
  assign φ core :=
    assignOfPairwiseSharing core
      (pairwiseSharingOfEdgeMatching (choose (core.map fun j => φ.soft[j].1)).2)
  valid φ core _ :=
    assignOfPairwiseSharing_valid core
      (pairwiseSharingOfEdgeMatching (choose (core.map fun j => φ.soft[j].1)).2)

/-- Maximum-cardinality matching sharing strategy (`main.tex` §4.1, L630-638). -/
def maxMatchingStrategy : SharingStrategy :=
  edgeMatchingStrategy fun cs =>
    ⟨(sharingCslibGraph cs).maximumMatching, isValidEdgeMatching_maximumMatching cs⟩

/-- WBO algorithm with maximum-cardinality matching relaxation-variable sharing (`main.tex` §4.1,
L576-638). -/
@[expose]
def wboMaxSharing (O : PBCoreOracle) (mode : CardMode) (φ : WBO) : Option (ℕ × (ℕ → Bool)) :=
  wboWithStrategy O mode maxMatchingStrategy φ

/-- **Correctness of WBO with Matching-Based Relaxation-Variable Sharing (`main.tex` §4.1,
L576-640):**
For every sound-and-complete PB core solver `O`, cardinality mode `Equals1` or `AtMost1`, and
feasible positive-weight WBO formula `φ`, `wboMaxSharing` terminates and returns `φ.optCost`
together with an optimal assignment. -/
theorem wboMaxSharing_correct (O : PBCoreOracle) (mode : CardMode) (φ : WBO)
    (hfeas : φ.Feasible) (hpos : φ.AllPosWeights) :
    ∃ σ, wboMaxSharing O mode φ = some (φ.optCost, σ) ∧ φ.IsOptimal σ :=
  wboWithStrategy_correct O mode maxMatchingStrategy φ hfeas hpos

end Papers.arxiv_0903_0843
