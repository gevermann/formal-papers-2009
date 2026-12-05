module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Arthur, Rajeev Motwani, Aneesh
   Sharma, Ying Xu, "Pricing strategies for viral marketing on Social Networks",
   arXiv:0902.3485, https://arxiv.org/abs/0902.3485. Original paper copyright (c) 2009 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Tactic.Linarith

/-!
# Maximum-Leaf Spanning Tree Basics and Kleitman–West Bound (Fact 1)

This module defines spanning-tree leaf counts (`leaves`, `internalNodes`, `maxLeafNum`,
`IsTwoApproxMaxLeaf`) and proves **Fact 1** (`\label{fact:maxleaf}`, `main.tex:585-588`,
Kleitman–West 1991) from Section 4 of Arthur, Motwani, Sharma, and Xu, *"Pricing strategies for
viral marketing on Social Networks"* (`arXiv:0902.3485`).

## Main definitions

* `Papers.arxiv_0902_3485.leaves`, `Papers.arxiv_0902_3485.internalNodes`: leaves
  (`degree = 1`) and internal vertices (`1 < degree`) of a finite graph/tree.
* `Papers.arxiv_0902_3485.deg3Vertices`: vertices of degree at least `3` in `G`.
* `Papers.arxiv_0902_3485.maxLeafNum`: maximum number of leaves over all spanning trees of `G`.
* `Papers.arxiv_0902_3485.IsTwoApproxMaxLeaf`: `2`-approximate maximum-leaf spanning tree.

## Main results

* `Papers.arxiv_0902_3485.maxLeafNum_eq_of_iso`: graph-isomorphism invariance of `maxLeafNum`.
* `Papers.arxiv_0902_3485.kleitman_west_min_deg_three`: Fact 1 (`n + 8 ≤ 4 * maxLeafNum G`
  for every finite connected graph `G` with minimum degree at least `3`).
-/

public section

namespace Papers.arxiv_0902_3485

open SimpleGraph

universe u v

/-! ### Leaves, Internal Nodes, and Maximum-Leaf Spanning Tree Number -/

/-- Set of leaves (degree-`1` vertices) of a finite simple graph `T`. -/
@[expose] def leaves {V : Type u} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj] :
    Finset V :=
  Finset.univ.filter fun x ↦ T.degree x = 1

/-- Set of internal vertices (degree `> 1`) of a finite simple graph `T`. -/
@[expose] def internalNodes {V : Type u} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj] :
    Finset V :=
  Finset.univ.filter fun x ↦ 1 < T.degree x

/-- Set of vertices of degree at least `3` in `G`. -/
@[expose] def deg3Vertices {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset V :=
  Finset.univ.filter fun x ↦ 3 ≤ G.degree x

/-- Maximum number of leaves achievable by any spanning tree of `G` (`0` if `G` is disconnected). -/
noncomputable def maxLeafNum {V : Type u} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ (T : SimpleGraph V), SimpleGraph.IsSpanningTree G T ∧
    ∃ (_ : DecidableRel T.Adj), (leaves T).card = k}

/-- `T` is a `2`-approximate maximum-leaf spanning tree of `G` (as guaranteed by the Lu–Ravi
`\maxleaf` algorithm, `main.tex:556, 707`). -/
@[expose] def IsTwoApproxMaxLeaf {V : Type u} [Fintype V] (G T : SimpleGraph V)
    [DecidableRel T.Adj] : Prop :=
  SimpleGraph.IsSpanningTree G T ∧ maxLeafNum G ≤ 2 * (leaves T).card

theorem mem_leaves {V : Type u} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj] {x : V} :
    x ∈ leaves T ↔ T.degree x = 1 := by
  simp [leaves]

theorem mem_internalNodes {V : Type u} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    {x : V} : x ∈ internalNodes T ↔ 1 < T.degree x := by
  simp [internalNodes]

theorem mem_deg3Vertices {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x : V} : x ∈ deg3Vertices G ↔ 3 ≤ G.degree x := by
  simp [deg3Vertices]

theorem leaves_card_le_maxLeafNum {V : Type u} [Fintype V] {G T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : SimpleGraph.IsSpanningTree G T) :
    (leaves T).card ≤ maxLeafNum G := by
  refine le_csSup ?_ ⟨T, hT, inferInstance, rfl⟩
  refine ⟨Fintype.card V, ?_⟩
  rintro k ⟨T', -, inst', rfl⟩
  exact Finset.card_le_univ _

theorem exists_spanningTree_card_leaves_eq_maxLeafNum {V : Type u} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) :
    ∃ (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      SimpleGraph.IsSpanningTree G T ∧ (leaves T).card = maxLeafNum G := by
  classical
  let S : Set ℕ := {k : ℕ | ∃ (T : SimpleGraph V), SimpleGraph.IsSpanningTree G T ∧
    ∃ (_ : DecidableRel T.Adj), (leaves T).card = k}
  obtain ⟨T₀, hle₀, hT₀⟩ := hconn.exists_isTree_le
  have hne : S.Nonempty := ⟨(leaves T₀).card, T₀, ⟨hle₀, hT₀⟩, inferInstance, rfl⟩
  have hbdd : BddAbove S := ⟨Fintype.card V, by
    rintro k ⟨T', -, inst', rfl⟩; exact Finset.card_le_univ _⟩
  have hmem : maxLeafNum G ∈ S := Nat.sSup_mem hne hbdd
  obtain ⟨T, hT, inst, hcard⟩ := hmem
  exact ⟨T, inst, hT, hcard⟩

theorem two_le_leaves_card_of_isTree {V : Type u} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) :
    2 ≤ (leaves T).card := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x, y, hne, hx, hy⟩ := hT.exists_ne_and_degree_eq_one
  have hsub : ({x, y} : Finset V) ⊆ leaves T := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [leaves, hx, hy]
  have hpair : ({x, y} : Finset V).card = 2 := Finset.card_pair hne
  exact hpair ▸ Finset.card_le_card hsub

theorem two_le_maxLeafNum {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) : 2 ≤ maxLeafNum G := by
  classical
  obtain ⟨T, hle, hT⟩ := hconn.exists_isTree_le
  exact (two_le_leaves_card_of_isTree hT hcard).trans (leaves_card_le_maxLeafNum ⟨hle, hT⟩)

private lemma maxLeafNum_le_of_iso {A : Type u} {B : Type v} [Fintype A] [Fintype B]
    {GA : SimpleGraph A} {GB : SimpleGraph B} (f : GA ≃g GB) :
    maxLeafNum GA ≤ maxLeafNum GB := by
  classical
  by_cases hne : ∃ T, SimpleGraph.IsSpanningTree GA T
  · refine csSup_le ?_ ?_
    · obtain ⟨T, hT⟩ := hne
      exact ⟨(leaves T).card, T, hT, inferInstance, rfl⟩
    · rintro k ⟨T, ⟨hTGA, hTree⟩, inst, rfl⟩
      let T' : SimpleGraph B := T.comap f.symm
      let hIso : T ≃g T' :=
        { toEquiv := f.toEquiv
          map_rel_iff' := by intro a b; simp [T'] }
      have hle' : T' ≤ GB := fun x y hxy ↦ by
        have h1 : GA.Adj (f.symm x) (f.symm y) := hTGA hxy
        have h2 := f.map_rel_iff.mpr h1
        simpa using h2
      have hTree' : T'.IsTree := by
        have : Nonempty B := ⟨f hTree.connected.nonempty.some⟩
        refine ⟨⟨fun x y ↦ ?_⟩, ?_⟩
        · obtain ⟨p⟩ := hTree.connected (f.symm x) (f.symm y)
          have hp' := p.map hIso.toHom
          simpa [hIso] using hp'.reachable
        · intro x c hc
          exact hTree.isAcyclic (c.map hIso.symm.toHom)
            ((Walk.isCycle_map_iff_of_injective hIso.symm.injective).mpr hc)
      have hcard_eq : (leaves T).card = (leaves T').card := by
        refine Finset.card_bij (fun a _ ↦ f a) ?_ ?_ ?_
        · intro a ha
          rw [mem_leaves] at ha ⊢
          have hdeg : T'.degree (hIso a) = T.degree a := hIso.degree_eq a
          exact hdeg.trans ha
        · intro a₁ _ a₂ _ h; exact f.injective h
        · intro b hb
          refine ⟨f.symm b, ?_, f.apply_symm_apply b⟩
          rw [mem_leaves] at hb ⊢
          have hdeg : T'.degree (hIso (f.symm b)) = T.degree (f.symm b) :=
            hIso.degree_eq (f.symm b)
          have hbf : hIso (f.symm b) = b := f.apply_symm_apply b
          rw [hbf] at hdeg
          exact hdeg.symm.trans hb
      rw [hcard_eq]
      exact leaves_card_le_maxLeafNum ⟨hle', hTree'⟩
  · have hemp : {k : ℕ | ∃ (T : SimpleGraph A), SimpleGraph.IsSpanningTree GA T ∧
        ∃ (_ : DecidableRel T.Adj), (leaves T).card = k} = ∅ := by
      ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨T, hT, -, -⟩; exact hne ⟨T, hT⟩
    simp [maxLeafNum, hemp]

theorem maxLeafNum_eq_of_iso {V₁ : Type u} {V₂ : Type v} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    maxLeafNum G₁ = maxLeafNum G₂ :=
  le_antisymm (maxLeafNum_le_of_iso e) (maxLeafNum_le_of_iso e.symm)

/-- A vertex `y` having at most one neighbor `u` in `H` cannot lie on any cycle of `H`. -/
theorem notMem_support_cycle_of_unique_nbr {V : Type u} {H : SimpleGraph V} {x y : V} (u : V)
    {c : H.Walk x x} (hc : c.IsCycle) (honly : ∀ z, H.Adj y z → z = u) :
    y ∉ c.support := by
  classical
  intro hyc
  let c' := c.rotate y hyc
  have hc' : c'.IsCycle := (Walk.isCycle_rotate hyc).mpr hc
  have hlen : 3 ≤ c'.length := hc'.three_le_length
  have hnot_nil : ¬c'.Nil := Walk.length_eq_zero_iff.not.mp (by omega)
  have hne_sp : c'.snd ≠ c'.penultimate := by
    revert hlen hc'
    generalize c' = w
    intro hw hlen
    cases w with
    | nil => simp only [Walk.length_nil] at hlen; omega
    | cons h1 w1 =>
      cases w1 with
      | nil => simp only [Walk.length_cons, Walk.length_nil] at hlen; omega
      | cons h2 w2 =>
        intro heq
        have hnodup := hw.support_nodup
        simp only [Walk.support_cons, List.tail_cons] at hnodup
        have hpen : (Walk.cons h1 (Walk.cons h2 w2)).penultimate ∈
            (Walk.cons h2 w2).support.tail := by
          cases w2 with
          | nil => simp only [Walk.length_cons, Walk.length_nil] at hlen; omega
          | cons h3 w3 =>
            rw [Walk.support_cons, List.tail_cons, Walk.penultimate, Walk.length_cons,
              Nat.add_sub_cancel, Walk.length_cons, Walk.getVert_cons_succ, Walk.length_cons,
              Walk.getVert_cons_succ]
            exact Walk.getVert_mem_support (Walk.cons h3 w3) _
        rw [← heq] at hpen
        exact (List.nodup_cons.mp hnodup).1 hpen
  have h1 : H.Adj y c'.snd := c'.adj_snd hnot_nil
  have h2 : H.Adj y c'.penultimate := (c'.adj_penultimate hnot_nil).symm
  exact hne_sp ((honly _ h1).trans (honly _ h2).symm)

/-! ### Fact 1: Kleitman–West Bound for Minimum Degree `≥ 3` -/

section KleitmanWest

/-- A connected subtree fragment `(U, H)` of `G` with `2 ≤ U.card` whose edges all lie inside `U`.
Used in the Kleitman–West dead-leaf charging proof of Fact 1. -/
private structure TreeFrag {V : Type u} (G : SimpleGraph V) where
  U : Finset V
  H : SimpleGraph V
  hU_card : 2 ≤ U.card
  hle : H ≤ G
  hedges : ∀ x y, H.Adj x y → x ∈ U ∧ y ∈ U
  hacyc : H.IsAcyclic
  hconn : ∀ x ∈ U, ∀ y ∈ U, H.Reachable x y

/-- Leaves of the fragment `(U, H)` inside `U`. -/
private noncomputable def TreeFrag.fragLeaves {V : Type u} [Fintype V] {G : SimpleGraph V}
    (F : TreeFrag G) : Finset V := by
  classical exact F.U.filter fun x ↦ F.H.degree x = 1

/-- Alive leaves of `(U, H)`: fragment leaves with at least one `G`-neighbor outside `U`. -/
private noncomputable def TreeFrag.aliveLeaves {V : Type u} [Fintype V] {G : SimpleGraph V}
    (F : TreeFrag G) : Finset V := by
  classical exact F.fragLeaves.filter fun x ↦ ∃ y, y ∉ F.U ∧ G.Adj x y

private lemma TreeFrag.mem_fragLeaves {V : Type u} [Fintype V] {G : SimpleGraph V}
    (F : TreeFrag G) [DecidableRel F.H.Adj] {x : V} :
    x ∈ F.fragLeaves ↔ x ∈ F.U ∧ F.H.degree x = 1 := by
  classical
  simp only [TreeFrag.fragLeaves, Finset.mem_filter]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by convert h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by convert h2⟩⟩

private lemma TreeFrag.fragLeaves_subset_U {V : Type u} [Fintype V] {G : SimpleGraph V}
    (F : TreeFrag G) : F.fragLeaves ⊆ F.U := by
  classical exact Finset.filter_subset _ _

private lemma TreeFrag.mem_aliveLeaves {V : Type u} [Fintype V] {G : SimpleGraph V}
    (F : TreeFrag G) {x : V} :
    x ∈ F.aliveLeaves ↔ x ∈ F.fragLeaves ∧ ∃ y, y ∉ F.U ∧ G.Adj x y := by
  classical simp [TreeFrag.aliveLeaves]

private lemma TreeFrag.aliveLeaves_subset_fragLeaves {V : Type u} [Fintype V] {G : SimpleGraph V}
    (F : TreeFrag G) : F.aliveLeaves ⊆ F.fragLeaves := by
  classical exact Finset.filter_subset _ _

/-- Star graph connecting a single center `u` to all vertices in `S` (disjoint from `{u}`). -/
private def starEdges {V : Type u} (u : V) (S : Finset V) (hu : u ∉ S) : SimpleGraph V where
  Adj a b := (a = u ∧ b ∈ S) ∨ (b = u ∧ a ∈ S)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, hm⟩ | ⟨rfl, hm⟩ <;> exact hu hm⟩

private lemma starEdges_adj {V : Type u} {u : V} {S : Finset V} {hu : u ∉ S} {a b : V} :
    (starEdges u S hu).Adj a b ↔ (a = u ∧ b ∈ S) ∨ (b = u ∧ a ∈ S) :=
  Iff.rfl

private lemma TreeFrag.deg_pos_of_mem {V : Type u} [Fintype V] {G : SimpleGraph V}
    (F : TreeFrag G) [DecidableRel F.H.Adj] {x : V} (hx : x ∈ F.U) : 1 ≤ F.H.degree x := by
  classical
  have h2 := F.hU_card
  have hex : ∃ y ∈ F.U, y ≠ x := by
    have hlt : ({x} : Finset V).card < F.U.card := by simp; omega
    obtain ⟨y, hyU, hyx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨y, hyU, by simpa using hyx⟩
  obtain ⟨y, hyU, hne⟩ := hex
  obtain ⟨p⟩ := F.hconn x hx y hyU
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ z _ hadj _ =>
    have hmem : z ∈ F.H.neighborFinset x := (SimpleGraph.mem_neighborFinset F.H x z).mpr hadj
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨z, hmem⟩

/-- Attaching a star of outside `G`-neighbors `S ⊆ V \ U` to an existing vertex `u ∈ U`
yields a larger `TreeFrag`, with exact control over `U`, `fragLeaves`, and `aliveLeaves`. -/
private noncomputable def TreeFrag.attachStar {V : Type u} [DecidableEq V] {G : SimpleGraph V}
    (F : TreeFrag G) (u : V) (hu : u ∈ F.U) (S : Finset V) (hSdisj : Disjoint S F.U)
    (hSadj : ∀ y ∈ S, G.Adj u y) : TreeFrag G where
  U := F.U ∪ S
  H := F.H ⊔ starEdges u S (Finset.disjoint_right.mp hSdisj hu)
  hU_card := F.hU_card.trans (Finset.card_le_card Finset.subset_union_left)
  hle := sup_le F.hle fun a b hab ↦ by
    rcases hab with ⟨rfl, hb⟩ | ⟨rfl, ha⟩
    · exact hSadj b hb
    · exact (hSadj a ha).symm
  hedges a b hab := by
    rcases hab with hH | ⟨rfl, hb⟩ | ⟨rfl, ha⟩
    · exact ⟨Finset.mem_union_left _ (F.hedges a b hH).1,
        Finset.mem_union_left _ (F.hedges a b hH).2⟩
    · exact ⟨Finset.mem_union_left _ hu, Finset.mem_union_right _ hb⟩
    · exact ⟨Finset.mem_union_right _ ha, Finset.mem_union_left _ hu⟩
  hacyc := by
    let H' := F.H ⊔ starEdges u S (Finset.disjoint_right.mp hSdisj hu)
    intro v c hc
    have hnoS : ∀ y ∈ S, y ∉ c.support := fun y hyS ↦ by
      have hnotU : y ∉ F.U := Finset.disjoint_left.mp hSdisj hyS
      refine notMem_support_cycle_of_unique_nbr u hc fun z hz ↦ ?_
      rcases hz with hH | ⟨hyu, _⟩ | ⟨rfl, _⟩
      · exact (hnotU (F.hedges y z hH).1).elim
      · exact (hnotU (hyu ▸ hu)).elim
      · rfl
    have hallH : ∀ e ∈ c.edges, e ∈ F.H.edgeSet := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : H'.Adj a b := c.adj_of_mem_edges he
        rcases hadj with hH | ⟨rfl, hb⟩ | ⟨rfl, ha⟩
        · exact hH
        · exact (hnoS b hb (Walk.snd_mem_support_of_mem_edges c he)).elim
        · exact (hnoS a ha (Walk.fst_mem_support_of_mem_edges c he)).elim
    exact F.hacyc (c.transfer F.H hallH) ((Walk.isCycle_transfer hallH).mpr hc)
  hconn a ha b hb := by
    let H' := F.H ⊔ starEdges u S (Finset.disjoint_right.mp hSdisj hu)
    have hreach_u : ∀ x ∈ F.U ∪ S, H'.Reachable x u := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxU | hxS
      · exact (F.hconn x hxU u hu).mono le_sup_left
      · exact SimpleGraph.Adj.reachable (Or.inr (Or.inr ⟨rfl, hxS⟩))
    exact (hreach_u a ha).trans (hreach_u b hb).symm

private lemma TreeFrag.attachStar_U {V : Type u} [DecidableEq V] {G : SimpleGraph V}
    (F : TreeFrag G) (u : V) (hu : u ∈ F.U) (S : Finset V) (hSdisj : Disjoint S F.U)
    (hSadj : ∀ y ∈ S, G.Adj u y) :
    (F.attachStar u hu S hSdisj hSadj).U = F.U ∪ S :=
  rfl

private lemma TreeFrag.attachStar_card_U {V : Type u} [DecidableEq V] {G : SimpleGraph V}
    (F : TreeFrag G) (u : V) (hu : u ∈ F.U) (S : Finset V) (hSdisj : Disjoint S F.U)
    (hSadj : ∀ y ∈ S, G.Adj u y) :
    (F.attachStar u hu S hSdisj hSadj).U.card = F.U.card + S.card := by
  rw [attachStar_U]
  exact Finset.card_union_of_disjoint hSdisj.symm

private lemma TreeFrag.attachStar_fragLeaves {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (F : TreeFrag G) (u : V) (hu : u ∈ F.U) (S : Finset V) (hSne : S.Nonempty)
    (hSdisj : Disjoint S F.U) (hSadj : ∀ y ∈ S, G.Adj u y) :
    (F.attachStar u hu S hSdisj hSadj).fragLeaves = (F.fragLeaves.erase u) ∪ S := by
  classical
  let F' := F.attachStar u hu S hSdisj hSadj
  have hH' : F'.H = F.H ⊔ starEdges u S (Finset.disjoint_right.mp hSdisj hu) := rfl
  have hnb_S : ∀ y ∈ S, F'.H.neighborFinset y = {u} := fun y hy ↦ by
    have hnotU : y ∉ F.U := Finset.disjoint_left.mp hSdisj hy
    ext z
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, hH', SimpleGraph.sup_adj,
      starEdges_adj]
    constructor
    · rintro (hH | ⟨rfl, _⟩ | ⟨rfl, _⟩)
      · exact (hnotU (F.hedges y z hH).1).elim
      · exact (hnotU hu).elim
      · rfl
    · rintro rfl; exact Or.inr (Or.inr ⟨rfl, hy⟩)
  have hnb_u : F'.H.neighborFinset u = F.H.neighborFinset u ∪ S := by
    ext z
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_union, SimpleGraph.mem_neighborFinset, hH',
      SimpleGraph.sup_adj, starEdges_adj]
    constructor
    · rintro (hH | ⟨_, hz⟩ | ⟨rfl, huS⟩)
      · exact Or.inl hH
      · exact Or.inr hz
      · exact (Finset.disjoint_right.mp hSdisj hu huS).elim
    · rintro (hH | hz)
      · exact Or.inl hH
      · exact Or.inr (Or.inl ⟨rfl, hz⟩)
  have hnb_other : ∀ x ∈ F.U, x ≠ u → F'.H.neighborFinset x = F.H.neighborFinset x := by
    intro x hx hne
    have hxnotS : x ∉ S := Finset.disjoint_right.mp hSdisj hx
    ext z
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset, hH', SimpleGraph.sup_adj,
      starEdges_adj]
    constructor
    · rintro (hH | ⟨hxu, _⟩ | ⟨_, hxS⟩)
      · exact hH
      · exact (hne hxu).elim
      · exact (hxnotS hxS).elim
    · exact Or.inl
  have hdeg_u_ge2 : 2 ≤ F'.H.degree u := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb_u, Finset.card_union_of_disjoint]
    · have h1 : 1 ≤ F.H.degree u := F.deg_pos_of_mem hu
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at h1
      have h2 : 1 ≤ S.card := Finset.card_pos.mpr hSne
      omega
    · refine Finset.disjoint_left.mpr fun z hz hzS ↦ ?_
      exact Finset.disjoint_left.mp hSdisj hzS (F.hedges u z
        ((SimpleGraph.mem_neighborFinset F.H u z).mp hz)).2
  ext x
  rw [F'.mem_fragLeaves, TreeFrag.attachStar_U, Finset.mem_union, Finset.mem_union,
    Finset.mem_erase, F.mem_fragLeaves]
  constructor
  · rintro ⟨hxU | hxS, hdeg⟩
    · by_cases hxu : x = u
      · subst hxu; omega
      · left
        refine ⟨hxu, hxU, ?_⟩
        rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg ⊢
        rwa [hnb_other x hxU hxu] at hdeg
    · exact Or.inr hxS
  · rintro (⟨hne, hxU, hdeg⟩ | hxS)
    · refine ⟨Or.inl hxU, ?_⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg ⊢
      rwa [hnb_other x hxU hne]
    · refine ⟨Or.inr hxS, ?_⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb_S x hxS, Finset.card_singleton]

private lemma TreeFrag.attachStar_aliveLeaves_subset {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (F : TreeFrag G) (u : V) (hu : u ∈ F.U) (S : Finset V) (hSne : S.Nonempty)
    (hSdisj : Disjoint S F.U) (hSadj : ∀ y ∈ S, G.Adj u y) :
    (F.attachStar u hu S hSdisj hSadj).aliveLeaves ⊆ (F.aliveLeaves.erase u) ∪ S := by
  intro x hx
  rw [TreeFrag.mem_aliveLeaves, F.attachStar_fragLeaves u hu S hSne hSdisj hSadj] at hx
  rcases Finset.mem_union.mp hx.1 with hxU | hxS
  · obtain ⟨hne, hxL⟩ := Finset.mem_erase.mp hxU
    obtain ⟨y, hynot, hxy⟩ := hx.2
    have hynotU : y ∉ F.U := fun hm ↦ hynot (by rw [attachStar_U]; exact Finset.mem_union_left _ hm)
    exact Finset.mem_union_left _ (Finset.mem_erase.mpr
      ⟨hne, F.mem_aliveLeaves.mpr ⟨hxL, ⟨y, hynotU, hxy⟩⟩⟩)
  · exact Finset.mem_union_right _ hxS

/-- Any connected subtree fragment `(U, H)` with `2 ≤ U.card` extends greedily to a spanning tree
`T` of `G` with at least as many leaves as `F.fragLeaves`. -/
private lemma TreeFrag.extend_to_spanningTree {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (F : TreeFrag G) :
    ∃ (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      SimpleGraph.IsSpanningTree G T ∧ F.fragLeaves.card ≤ (leaves T).card := by
  classical
  suffices h : ∀ k : ℕ, ∀ F : TreeFrag G, (Finset.univ \ F.U).card = k →
      ∃ (T : SimpleGraph V) (_ : DecidableRel T.Adj),
        SimpleGraph.IsSpanningTree G T ∧ F.fragLeaves.card ≤ (leaves T).card by
    exact h _ F rfl
  intro k
  induction k with
  | zero =>
    intro F hk
    have hUuniv : F.U = Finset.univ := by
      ext x
      simp only [Finset.mem_univ, iff_true]
      by_contra hnot
      have hpos : 0 < (Finset.univ \ F.U).card :=
        Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnot⟩⟩
      omega
    have : Nonempty V := hconn.nonempty
    have hTree : F.H.IsTree :=
      ⟨⟨fun a b ↦ F.hconn a (by simp [hUuniv]) b (by simp [hUuniv])⟩, F.hacyc⟩
    refine ⟨F.H, inferInstance, ⟨F.hle, hTree⟩, ?_⟩
    have hEq : F.fragLeaves = leaves F.H := by
      ext x; simp [TreeFrag.fragLeaves, leaves, hUuniv]
    rw [hEq]
  | succ k ih =>
    intro F hk
    have hU2 := F.hU_card
    have hne : F.U.Nonempty := Finset.card_pos.mp (by omega : 0 < F.U.card)
    have hproper : F.U ≠ Finset.univ := by
      intro heq
      rw [heq, Finset.sdiff_self, Finset.card_empty] at hk
      omega
    obtain ⟨e, heG, u, hu, y, hynot, heq⟩ := SimpleGraph.exists_isOutgoingEdge hconn hne hproper
    have huy : G.Adj u y := G.mem_edgeSet.mp (heq ▸ heG)
    have hdisj : Disjoint ({y} : Finset V) F.U := by simpa using hynot
    let F' := F.attachStar u hu {y} hdisj (by simpa using huy)
    have hcard_rem : (Finset.univ \ F'.U).card = k := by
      have hU' : F'.U = insert y F.U := by
        ext z; simp [F', TreeFrag.attachStar_U]
      have hsub : Finset.univ \ F'.U = (Finset.univ \ F.U).erase y := by
        ext z; simp [hU']
      rw [hsub, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hynot⟩), hk]
      omega
    obtain ⟨T, instT, hST, hleT⟩ := ih F' hcard_rem
    have hle_leaves : F.fragLeaves.card ≤ F'.fragLeaves.card := by
      rw [F.attachStar_fragLeaves u hu {y} (Finset.singleton_nonempty y) hdisj
        (by simpa using huy)]
      have hnotL : y ∉ F.fragLeaves.erase u := by
        intro hm
        exact hynot (F.mem_fragLeaves.mp (Finset.mem_of_mem_erase hm)).1
      rw [Finset.card_union_of_disjoint (by simpa using hnotL), Finset.card_singleton]
      by_cases huL : u ∈ F.fragLeaves
      · rw [Finset.card_erase_of_mem huL]
        have hpos : 1 ≤ F.fragLeaves.card := Finset.card_pos.mpr ⟨u, huL⟩
        omega
      · rw [Finset.erase_eq_of_notMem huL]; omega
    exact ⟨T, instT, hST, hle_leaves.trans hleT⟩

/-- Every connected `3`-regular graph on `≥ 5` vertices has a triangle-free edge. -/
private lemma exists_triangleFree_edge_of_three_regular {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hreg : ∀ x, G.degree x = 3) (hcard : 5 ≤ Fintype.card V) :
    ∃ a d : V, G.Adj a d ∧ Disjoint (G.neighborFinset a) (G.neighborFinset d) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v⟩ := ‹Nonempty V›
  have hcard_v : (G.neighborFinset v).card = 3 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg v]
  obtain ⟨a, b, c, hab, hac, hbc, hNv⟩ := Finset.card_eq_three.mp hcard_v
  have hva : G.Adj v a := (SimpleGraph.mem_neighborFinset G v a).mp (by simp [hNv])
  have hvb : G.Adj v b := (SimpleGraph.mem_neighborFinset G v b).mp (by simp [hNv])
  have hvc : G.Adj v c := (SimpleGraph.mem_neighborFinset G v c).mp (by simp [hNv])
  by_cases h1 : Disjoint (G.neighborFinset v) (G.neighborFinset a)
  · exact ⟨v, a, hva, h1⟩
  by_cases h2 : Disjoint (G.neighborFinset v) (G.neighborFinset b)
  · exact ⟨v, b, hvb, h2⟩
  by_cases h3 : Disjoint (G.neighborFinset v) (G.neighborFinset c)
  · exact ⟨v, c, hvc, h3⟩
  have hnbr_in : ∀ x ∈ ({a, b, c} : Finset V), ¬Disjoint (G.neighborFinset v) (G.neighborFinset x) →
      ∃ y ∈ ({a, b, c} : Finset V), G.Adj x y := by
    intro x _ hnd
    obtain ⟨y, hy1, hy2⟩ := Finset.not_disjoint_iff.mp hnd
    rw [hNv] at hy1
    exact ⟨y, hy1, (SimpleGraph.mem_neighborFinset G x y).mp hy2⟩
  obtain ⟨y₁, hy₁, hay₁⟩ := hnbr_in a (by simp) h1
  obtain ⟨y₂, hy₂, hby₂⟩ := hnbr_in b (by simp) h2
  obtain ⟨y₃, hy₃, hcy₃⟩ := hnbr_in c (by simp) h3
  have htri_edge : ∀ p q r : V, p ≠ q → p ≠ r → q ≠ r →
      G.neighborFinset v = {p, q, r} → G.Adj p q → G.Adj q r →
      ∃ x d : V, G.Adj x d ∧ Disjoint (G.neighborFinset x) (G.neighborFinset d) := by
    intro p q r hpq hpr hqr hNvp hpq_adj hqr_adj
    have hvp : G.Adj v p := (SimpleGraph.mem_neighborFinset G v p).mp (by simp [hNvp])
    have hvq : G.Adj v q := (SimpleGraph.mem_neighborFinset G v q).mp (by simp [hNvp])
    have hvr : G.Adj v r := (SimpleGraph.mem_neighborFinset G v r).mp (by simp [hNvp])
    have hNq : G.neighborFinset q = {v, p, r} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [SimpleGraph.mem_neighborFinset]
        rcases hz with rfl | rfl | rfl
        · exact hvq.symm
        · exact hpq_adj.symm
        · exact hqr_adj
      · rw [SimpleGraph.card_neighborFinset_eq_degree, hreg q,
          Finset.card_insert_of_notMem (by simp [hvp.ne, hvr.ne]),
          Finset.card_insert_of_notMem (by simp [hpr]), Finset.card_singleton]
    have hnot_pr : ¬G.Adj p r := by
      intro hpr_adj
      let S : Finset V := {v, p, q, r}
      have hScard : S.card ≤ 4 := by
        have h1' := Finset.card_insert_le v {p, q, r}
        have h2' := Finset.card_insert_le p {q, r}
        have h3' := Finset.card_insert_le q {r}
        simp only [Finset.card_singleton] at h3'
        dsimp only [S]; omega
      have hproper : S ≠ Finset.univ := by
        intro heq
        have : Fintype.card V ≤ 4 := by rw [← Finset.card_univ, ← heq]; exact hScard
        omega
      obtain ⟨e, heG, x, hxS, y, hynotS, heq⟩ :=
        SimpleGraph.exists_isOutgoingEdge hconn ⟨v, by simp [S]⟩ hproper
      have hxy : G.Adj x y := G.mem_edgeSet.mp (heq ▸ heG)
      have hNp : G.neighborFinset p = {v, q, r} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [SimpleGraph.mem_neighborFinset]
          rcases hz with rfl | rfl | rfl
          · exact hvp.symm
          · exact hpq_adj
          · exact hpr_adj
        · rw [SimpleGraph.card_neighborFinset_eq_degree, hreg p,
            Finset.card_insert_of_notMem (by simp [hvq.ne, hvr.ne]),
            Finset.card_insert_of_notMem (by simp [hqr]), Finset.card_singleton]
      have hNr : G.neighborFinset r = {v, p, q} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [SimpleGraph.mem_neighborFinset]
          rcases hz with rfl | rfl | rfl
          · exact hvr.symm
          · exact hpr_adj.symm
          · exact hqr_adj.symm
        · rw [SimpleGraph.card_neighborFinset_eq_degree, hreg r,
            Finset.card_insert_of_notMem (by simp [hvp.ne, hvq.ne]),
            Finset.card_insert_of_notMem (by simp [hpq]), Finset.card_singleton]
      have hy_in_N : y ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G x y).mpr hxy
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hxS hynotS
      rcases hxS with rfl | rfl | rfl | rfl
      · rw [hNvp] at hy_in_N; simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in_N
        tauto
      · rw [hNp] at hy_in_N; simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in_N
        tauto
      · rw [hNq] at hy_in_N; simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in_N
        tauto
      · rw [hNr] at hy_in_N; simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in_N
        tauto
    have hcard_p : (G.neighborFinset p).card = 3 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hreg p]
    have hpair_lt : ({v, q} : Finset V).card < (G.neighborFinset p).card := by
      rw [hcard_p, Finset.card_pair hvq.ne]; norm_num
    obtain ⟨d, hdp, hdnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hpair_lt
    have hpd : G.Adj p d := (SimpleGraph.mem_neighborFinset G p d).mp hdp
    have hdnv : d ≠ v := fun h ↦ hdnot (by simp [h])
    have hdnq : d ≠ q := fun h ↦ hdnot (by simp [h])
    have hdnr : d ≠ r := fun h ↦ hnot_pr (h ▸ hpd)
    have hNp_eq : G.neighborFinset p = {v, q, d} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [SimpleGraph.mem_neighborFinset]
        rcases hz with rfl | rfl | rfl
        · exact hvp.symm
        · exact hpq_adj
        · exact hpd
      · rw [hcard_p, Finset.card_insert_of_notMem (by simp [hvq.ne, hdnv.symm]),
          Finset.card_insert_of_notMem (by simp [hdnq.symm]), Finset.card_singleton]
    refine ⟨p, d, hpd, Finset.disjoint_left.mpr fun w hwp hwd ↦ ?_⟩
    rw [hNp_eq] at hwp
    have hdw : G.Adj d w := (SimpleGraph.mem_neighborFinset G d w).mp hwd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwp
    rcases hwp with hwv | hwq | hwd'
    · subst hwv
      have hdNv : d ∈ G.neighborFinset w := (SimpleGraph.mem_neighborFinset G w d).mpr hdw.symm
      rw [hNvp] at hdNv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hdNv
      rcases hdNv with rfl | rfl | rfl
      · exact hpd.ne rfl
      · exact hdnq rfl
      · exact hdnr rfl
    · subst hwq
      have hdNq : d ∈ G.neighborFinset w := (SimpleGraph.mem_neighborFinset G w d).mpr hdw.symm
      rw [hNq] at hdNq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hdNq
      rcases hdNq with rfl | rfl | rfl
      · exact hdnv rfl
      · exact hpd.ne rfl
      · exact hdnr rfl
    · exact hdw.ne hwd'.symm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy₁ hy₂ hy₃
  have ha_ne : y₁ ≠ a := hay₁.ne.symm
  have hb_ne : y₂ ≠ b := hby₂.ne.symm
  have hc_ne : y₃ ≠ c := hcy₃.ne.symm
  rcases hy₁ with hy1a | hy1b | hy1c
  · exact (ha_ne hy1a).elim
  · have hab_adj : G.Adj a b := hy1b ▸ hay₁
    rcases hy₃ with hy3a | hy3b | hy3c
    · exact htri_edge b a c hab.symm hbc hac
        (by rw [hNv]; ext x; simp; tauto) hab_adj.symm (hy3a ▸ hcy₃).symm
    · exact htri_edge a b c hab hac hbc hNv hab_adj (hy3b ▸ hcy₃).symm
    · exact (hc_ne hy3c).elim
  · have hac_adj : G.Adj a c := hy1c ▸ hay₁
    rcases hy₂ with hy2a | hy2b | hy2c
    · exact htri_edge b a c hab.symm hbc hac
        (by rw [hNv]; ext x; simp; tauto) (hy2a ▸ hby₂) hac_adj
    · exact (hb_ne hy2b).elim
    · exact htri_edge a c b hac hab hbc.symm
        (by rw [hNv]; ext x; simp; tauto) hac_adj (hy2c ▸ hby₂).symm

/-- **Fact 1** (`\label{fact:maxleaf}`, `main.tex:585-588`, Kleitman–West 1991): every finite
connected graph with minimum degree at least `3` has a spanning tree with at least `n / 4 + 2`
leaves (`Fintype.card V + 8 ≤ 4 * maxLeafNum G`). -/
theorem kleitman_west_min_deg_three {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) (hdeg : ∀ x : V, 3 ≤ G.degree x) :
    Fintype.card V + 8 ≤ 4 * maxLeafNum G := by
  classical
  have : Nonempty V := hconn.nonempty
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hcard4 : 4 ≤ Fintype.card V := by
    have h1 : 3 ≤ (G.neighborFinset v₀).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg v₀
    have h2 : (insert v₀ (G.neighborFinset v₀)).card ≤ Fintype.card V := Finset.card_le_univ _
    rw [Finset.card_insert_of_notMem (by simp)] at h2
    omega
  -- Special case: `|V| = 4` (`K₄`).
  by_cases h4 : Fintype.card V = 4
  · let S := G.neighborFinset v₀
    have hS3 : S.card = 3 := by
      have hge : 3 ≤ S.card := by
        dsimp only [S]; rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg v₀
      have hle : (insert v₀ S).card ≤ 4 := h4 ▸ Finset.card_le_univ _
      rw [Finset.card_insert_of_notMem (by simp [S])] at hle
      omega
    have hUeq : insert v₀ S = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_insert_of_notMem (by simp [S]), hS3, h4]
    let T := starEdges v₀ S (by simp [S])
    have hTG : T ≤ G := fun a b hab ↦ by
      rcases hab with ⟨rfl, hb⟩ | ⟨rfl, ha⟩
      · exact (SimpleGraph.mem_neighborFinset G a b).mp hb
      · exact ((SimpleGraph.mem_neighborFinset G b a).mp ha).symm
    have hTree : T.IsTree := by
      refine (SimpleGraph.isTree_iff_connected_and_card (G := T)).mpr ⟨?_, ?_⟩
      · refine ⟨fun a b ↦ ?_⟩
        have hreach : ∀ x : V, T.Reachable x v₀ := fun x ↦ by
          have hx : x ∈ insert v₀ S := hUeq.symm ▸ Finset.mem_univ x
          rcases Finset.mem_insert.mp hx with rfl | hxS
          · exact SimpleGraph.Reachable.refl _
          · exact SimpleGraph.Adj.reachable (Or.inr ⟨rfl, hxS⟩)
        exact (hreach a).trans (hreach b).symm
      · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
        have hedge : T.edgeFinset = S.image (fun y ↦ s(v₀, y)) := by
          ext e
          induction e using Sym2.ind with
          | _ a b =>
            simp only [SimpleGraph.mem_edgeFinset, Finset.mem_image]
            constructor
            · intro h
              rw [SimpleGraph.mem_edgeSet] at h
              rcases h with ⟨rfl, hb⟩ | ⟨rfl, ha⟩
              · exact ⟨b, hb, rfl⟩
              · exact ⟨a, ha, Sym2.eq_swap⟩
            · rintro ⟨y, hy, heq⟩
              rw [SimpleGraph.mem_edgeSet]
              rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl ⟨rfl, hy⟩
              · exact Or.inr ⟨rfl, hy⟩
        rw [hedge, Finset.card_image_of_injOn, hS3, h4]
        intro y₁ hy₁ y₂ hy₂ heq
        rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h2⟩
        · exact h
        · exact (G.loopless.irrefl v₀ (h2 ▸ (SimpleGraph.mem_neighborFinset G v₀ y₁).mp hy₁)).elim
    have hleaves_sub : S ⊆ leaves T := fun y hy ↦ by
      rw [mem_leaves, ← SimpleGraph.card_neighborFinset_eq_degree]
      have hnb : T.neighborFinset y = {v₀} := by
        ext z
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        constructor
        · rintro (⟨h1, _⟩ | ⟨rfl, _⟩)
          · exact (G.loopless.irrefl v₀ (h1 ▸ (SimpleGraph.mem_neighborFinset G v₀ y).mp hy)).elim
          · rfl
        · rintro rfl; exact Or.inr ⟨rfl, hy⟩
      rw [hnb, Finset.card_singleton]
    have hM : 3 ≤ maxLeafNum G :=
      hS3 ▸ (Finset.card_le_card hleaves_sub).trans (leaves_card_le_maxLeafNum ⟨hTG, hTree⟩)
    omega
  -- General case (`5 ≤ |V|`): maintain `2 * |U| + |A| + 16 ≤ 8 * |L|`.
  have hcard5 : 5 ≤ Fintype.card V := by omega
  let goodFrag (F : TreeFrag G) : Prop :=
    2 * F.U.card + F.aliveLeaves.card + 16 ≤ 8 * F.fragLeaves.card
  let mkStarFrag (c : V) : TreeFrag G :=
    let S := G.neighborFinset c
    have hcnot : c ∉ S := by simp [S]
    { U := insert c S
      H := starEdges c S hcnot
      hU_card := by
        rw [Finset.card_insert_of_notMem hcnot, SimpleGraph.card_neighborFinset_eq_degree]
        have := hdeg c; omega
      hle := fun a b hab ↦ by
        rcases hab with ⟨rfl, hb⟩ | ⟨rfl, ha⟩
        · exact (SimpleGraph.mem_neighborFinset G a b).mp hb
        · exact ((SimpleGraph.mem_neighborFinset G b a).mp ha).symm
      hedges := fun a b hab ↦ by
        rcases hab with ⟨rfl, hb⟩ | ⟨rfl, ha⟩
        · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hb⟩
        · exact ⟨Finset.mem_insert_of_mem ha, Finset.mem_insert_self _ _⟩
      hacyc := by
        intro x w hw
        have hS_no : ∀ y ∈ S, y ∉ w.support := fun y hy ↦
          notMem_support_cycle_of_unique_nbr c hw fun z hz ↦ by
            rcases hz with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact (hcnot hy).elim
            · rfl
        have hlen := hw.three_le_length
        cases w with
        | nil => simp only [Walk.length_nil] at hlen; omega
        | @cons _ b _ hadj w1 =>
          rcases hadj with ⟨rfl, hb⟩ | ⟨_, ha⟩
          · exact hS_no b hb (List.mem_cons_of_mem _ (Walk.start_mem_support w1))
          · exact hS_no x ha (List.mem_cons_self ..)
      hconn := fun a ha b hb ↦ by
        have hrc : ∀ x ∈ insert c S, (starEdges c S hcnot).Reachable x c := fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hxS
          · exact SimpleGraph.Reachable.refl _
          · exact SimpleGraph.Adj.reachable (Or.inr ⟨rfl, hxS⟩)
        exact (hrc a ha).trans (hrc b hb).symm }
  have hmkStar_leaves : ∀ c : V, (mkStarFrag c).fragLeaves = G.neighborFinset c := fun c ↦ by
    have hcnot : c ∉ G.neighborFinset c := by simp
    have hnb_c :
        (starEdges c (G.neighborFinset c) hcnot).neighborFinset c = G.neighborFinset c := by
      ext z
      rw [SimpleGraph.mem_neighborFinset, starEdges_adj]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.2) (fun h2 ↦ (hcnot (h2.1 ▸ h2.2)).elim),
        fun hz ↦ Or.inl ⟨rfl, hz⟩⟩
    have hdeg_c : (starEdges c (G.neighborFinset c) hcnot).degree c = G.degree c := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb_c,
        SimpleGraph.card_neighborFinset_eq_degree]
    have hdeg_S : ∀ y ∈ G.neighborFinset c,
        (starEdges c (G.neighborFinset c) hcnot).degree y = 1 := fun y hy ↦ by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hnb_y : (starEdges c (G.neighborFinset c) hcnot).neighborFinset y = {c} := by
        ext z
        rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, starEdges_adj]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ (hcnot (h1.1 ▸ hy)).elim) (fun h2 ↦ h2.1),
          fun h ↦ by subst h; exact Or.inr ⟨rfl, hy⟩⟩
      rw [hnb_y, Finset.card_singleton]
    ext x
    rw [(mkStarFrag c).mem_fragLeaves]
    change (x ∈ insert c (G.neighborFinset c) ∧
      (starEdges c (G.neighborFinset c) hcnot).degree x = 1) ↔ x ∈ G.neighborFinset c
    rw [Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hxS, hdx⟩
      · have := hdeg x; omega
      · exact hxS
    · intro hxS
      exact ⟨Or.inr hxS, hdeg_S x hxS⟩
  have hex_good : ∃ F : TreeFrag G, goodFrag F := by
    by_cases h4deg : ∃ c : V, 4 ≤ G.degree c
    · obtain ⟨c, hc4⟩ := h4deg
      let F := mkStarFrag c
      refine ⟨F, ?_⟩
      have hL : F.fragLeaves.card = G.degree c := by
        rw [hmkStar_leaves c, SimpleGraph.card_neighborFinset_eq_degree]
      have hU : F.U.card = G.degree c + 1 := by
        dsimp only [F, mkStarFrag]
        rw [Finset.card_insert_of_notMem (by simp), SimpleGraph.card_neighborFinset_eq_degree]
      have hA : F.aliveLeaves.card ≤ F.fragLeaves.card :=
        Finset.card_le_card F.aliveLeaves_subset_fragLeaves
      dsimp only [goodFrag]; omega
    · push Not at h4deg
      have hreg : ∀ x : V, G.degree x = 3 := fun x ↦ by have := hdeg x; have := h4deg x; omega
      obtain ⟨a, d, had, hdisj⟩ := exists_triangleFree_edge_of_three_regular G hconn hreg hcard5
      let F₀ := mkStarFrag a
      have hdU : d ∈ F₀.U :=
        Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset G a d).mpr had)
      let S := (G.neighborFinset d).erase a
      have hSdisj : Disjoint S F₀.U := by
        refine Finset.disjoint_left.mpr fun z hzS hzU ↦ ?_
        obtain ⟨hza, hzd⟩ := Finset.mem_erase.mp hzS
        rcases Finset.mem_insert.mp hzU with rfl | hza'
        · exact hza rfl
        · exact Finset.disjoint_left.mp hdisj hza' hzd
      have hSadj : ∀ y ∈ S, G.Adj d y := fun y hy ↦
        (SimpleGraph.mem_neighborFinset G d y).mp (Finset.mem_of_mem_erase hy)
      have hScard : S.card = 2 := by
        rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G d a).mpr had.symm),
          SimpleGraph.card_neighborFinset_eq_degree, hreg d]
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      let F₁ := F₀.attachStar d hdU S hSdisj hSadj
      refine ⟨F₁, ?_⟩
      have hU0 : F₀.U.card = 4 := by
        dsimp only [F₀, mkStarFrag]
        rw [Finset.card_insert_of_notMem (by simp), SimpleGraph.card_neighborFinset_eq_degree,
          hreg a]
      have hL0 : F₀.fragLeaves.card = 3 := by
        rw [hmkStar_leaves a, SimpleGraph.card_neighborFinset_eq_degree, hreg a]
      have hdL0 : d ∈ F₀.fragLeaves := by
        rw [hmkStar_leaves a]; exact (SimpleGraph.mem_neighborFinset G a d).mpr had
      have hU1 : F₁.U.card = 6 := by
        rw [F₀.attachStar_card_U d hdU S hSdisj hSadj, hU0, hScard]
      have hL1 : F₁.fragLeaves.card = 4 := by
        rw [F₀.attachStar_fragLeaves d hdU S hSne hSdisj hSadj,
          Finset.card_union_of_disjoint, Finset.card_erase_of_mem hdL0, hL0, hScard]
        exact Disjoint.mono_left (Finset.erase_subset _ _)
          (Disjoint.mono_left (TreeFrag.fragLeaves_subset_U _) hSdisj.symm)
      have hA1 : F₁.aliveLeaves.card ≤ 4 :=
        (Finset.card_le_card F₁.aliveLeaves_subset_fragLeaves).trans_eq hL1
      dsimp only [goodFrag]; omega
  -- Pick a `goodFrag` maximizing `U.card`.
  have hM_ne : {k : ℕ | ∃ F : TreeFrag G, goodFrag F ∧ F.U.card = k}.Nonempty := by
    obtain ⟨F, hF⟩ := hex_good
    exact ⟨F.U.card, F, hF, rfl⟩
  have hM_bdd : BddAbove {k : ℕ | ∃ F : TreeFrag G, goodFrag F ∧ F.U.card = k} :=
    ⟨Fintype.card V, by rintro k ⟨F, -, rfl⟩; exact Finset.card_le_univ _⟩
  obtain ⟨F, hFgood, hFmax_eq⟩ := Nat.sSup_mem hM_ne hM_bdd
  have hFmax : ∀ F' : TreeFrag G, goodFrag F' → F'.U.card ≤ F.U.card := fun F' hF' ↦
    hFmax_eq ▸ le_csSup hM_bdd ⟨F', hF', rfl⟩
  -- Rule out Operations 0, 1, 2, 3c by maximality of `F.U.card`.
  have hno0 : ∀ u ∈ F.U, u ∉ F.fragLeaves → ∀ y, y ∉ F.U → ¬G.Adj u y := by
    intro u hu huL y hynot huy
    have hdisj : Disjoint ({y} : Finset V) F.U := by simpa using hynot
    let F' := F.attachStar u hu {y} hdisj (by simpa using huy)
    have hU' : F'.U.card = F.U.card + 1 := by
      rw [F.attachStar_card_U u hu {y} hdisj (by simpa using huy), Finset.card_singleton]
    have hL' : F'.fragLeaves.card = F.fragLeaves.card + 1 := by
      rw [F.attachStar_fragLeaves u hu {y} (Finset.singleton_nonempty y) hdisj
        (by simpa using huy), Finset.erase_eq_of_notMem huL, Finset.card_union_of_disjoint,
        Finset.card_singleton]
      exact Finset.disjoint_right.mpr fun z hz hzL ↦ by
        rw [Finset.mem_singleton] at hz; subst hz
        exact hynot (F.mem_fragLeaves.mp hzL).1
    have hA' : F'.aliveLeaves.card ≤ F.aliveLeaves.card + 1 := by
      calc F'.aliveLeaves.card ≤ ((F.aliveLeaves.erase u) ∪ {y}).card :=
            Finset.card_le_card (F.attachStar_aliveLeaves_subset u hu {y}
              (Finset.singleton_nonempty y) hdisj (by simpa using huy))
        _ ≤ (F.aliveLeaves.erase u).card + ({y} : Finset V).card := Finset.card_union_le _ _
        _ ≤ F.aliveLeaves.card + 1 := by
            have := Finset.card_erase_le (a := u) (s := F.aliveLeaves)
            simp; omega
    have hgood' : goodFrag F' := by dsimp only [goodFrag] at hFgood ⊢; omega
    have := hFmax F' hgood'; omega
  have hno1 : ∀ x ∈ F.aliveLeaves, (G.neighborFinset x \ F.U).card ≤ 1 := by
    intro x hxA
    by_contra hgt
    push Not at hgt
    have hxL : x ∈ F.fragLeaves := (F.mem_aliveLeaves.mp hxA).1
    have hxU : x ∈ F.U := (F.mem_fragLeaves.mp hxL).1
    let S := G.neighborFinset x \ F.U
    have hS2 : 2 ≤ S.card := hgt
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hSdisj : Disjoint S F.U := Finset.sdiff_disjoint
    have hSadj : ∀ y ∈ S, G.Adj x y := fun y hy ↦
      (SimpleGraph.mem_neighborFinset G x y).mp (Finset.mem_sdiff.mp hy).1
    let F' := F.attachStar x hxU S hSdisj hSadj
    have hU' : F'.U.card = F.U.card + S.card := F.attachStar_card_U x hxU S hSdisj hSadj
    have hL' : F'.fragLeaves.card = F.fragLeaves.card - 1 + S.card := by
      rw [F.attachStar_fragLeaves x hxU S hSne hSdisj hSadj,
        Finset.card_union_of_disjoint, Finset.card_erase_of_mem hxL]
      exact Disjoint.mono_left (Finset.erase_subset _ _)
        (Disjoint.mono_left (TreeFrag.fragLeaves_subset_U _) hSdisj.symm)
    have hA' : F'.aliveLeaves.card ≤ F.aliveLeaves.card - 1 + S.card := by
      calc F'.aliveLeaves.card ≤ ((F.aliveLeaves.erase x) ∪ S).card :=
            Finset.card_le_card (F.attachStar_aliveLeaves_subset x hxU S hSne hSdisj hSadj)
        _ ≤ (F.aliveLeaves.erase x).card + S.card := Finset.card_union_le _ _
        _ = F.aliveLeaves.card - 1 + S.card := by rw [Finset.card_erase_of_mem hxA]
    have hLpos : 1 ≤ F.fragLeaves.card := Finset.card_pos.mpr ⟨x, hxL⟩
    have hApos : 1 ≤ F.aliveLeaves.card := Finset.card_pos.mpr ⟨x, hxA⟩
    have hgood' : goodFrag F' := by dsimp only [goodFrag] at hFgood ⊢; omega
    have := hFmax F' hgood'; omega
  have hno2 : ∀ x ∈ F.aliveLeaves, ∀ y, y ∉ F.U → G.Adj x y →
      (G.neighborFinset y \ F.U).card ≤ 1 := by
    intro x hxA y hynot hxy
    by_contra hgt
    push Not at hgt
    have hxL : x ∈ F.fragLeaves := (F.mem_aliveLeaves.mp hxA).1
    have hxU : x ∈ F.U := (F.mem_fragLeaves.mp hxL).1
    have hdisj1 : Disjoint ({y} : Finset V) F.U := by simpa using hynot
    let F₁ := F.attachStar x hxU {y} hdisj1 (by simpa using hxy)
    have hyU1 : y ∈ F₁.U := by
      rw [TreeFrag.attachStar_U]; exact Finset.mem_union_right _ (Finset.mem_singleton_self y)
    let S := G.neighborFinset y \ F.U
    have hS2 : 2 ≤ S.card := hgt
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hSdisj : Disjoint S F₁.U := by
      refine Finset.disjoint_left.mpr fun z hzS hzU1 ↦ ?_
      have hz := Finset.mem_sdiff.mp hzS
      rw [TreeFrag.attachStar_U] at hzU1
      rcases Finset.mem_union.mp hzU1 with hzU | hzy
      · exact hz.2 hzU
      · rw [Finset.mem_singleton] at hzy
        exact G.loopless.irrefl y (hzy ▸ (SimpleGraph.mem_neighborFinset G y z).mp hz.1)
    have hSadj : ∀ z ∈ S, G.Adj y z := fun z hz ↦
      (SimpleGraph.mem_neighborFinset G y z).mp (Finset.mem_sdiff.mp hz).1
    let F₂ := F₁.attachStar y hyU1 S hSdisj hSadj
    have hU1 : F₁.U.card = F.U.card + 1 := by
      rw [F.attachStar_card_U x hxU {y} hdisj1 (by simpa using hxy), Finset.card_singleton]
    have hU2 : F₂.U.card = F.U.card + 1 + S.card := by
      rw [F₁.attachStar_card_U y hyU1 S hSdisj hSadj, hU1]
    have hL1_eq : F₁.fragLeaves = (F.fragLeaves.erase x) ∪ {y} :=
      F.attachStar_fragLeaves x hxU {y} (Finset.singleton_nonempty y) hdisj1 (by simpa using hxy)
    have hy_not_er : y ∉ F.fragLeaves.erase x := fun hm ↦
      hynot (F.mem_fragLeaves.mp (Finset.mem_of_mem_erase hm)).1
    have hL2_eq : F₂.fragLeaves = (F.fragLeaves.erase x) ∪ S := by
      rw [F₁.attachStar_fragLeaves y hyU1 S hSne hSdisj hSadj, hL1_eq]
      ext z; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
      constructor
      · rintro (⟨hzy, h1 | rfl⟩ | hzS)
        · exact Or.inl h1
        · exact (hzy rfl).elim
        · exact Or.inr hzS
      · rintro (h1 | hzS)
        · exact Or.inl ⟨fun hzy ↦ hy_not_er (hzy ▸ Finset.mem_erase.mpr h1), Or.inl h1⟩
        · exact Or.inr hzS
    have hL2 : F₂.fragLeaves.card = F.fragLeaves.card - 1 + S.card := by
      rw [hL2_eq, Finset.card_union_of_disjoint, Finset.card_erase_of_mem hxL]
      exact Finset.disjoint_left.mpr fun z hz hzS ↦
        (Finset.mem_sdiff.mp hzS).2 (F.mem_fragLeaves.mp (Finset.mem_of_mem_erase hz)).1
    have hA2_sub : F₂.aliveLeaves ⊆ (F.aliveLeaves.erase x) ∪ S := by
      intro z hz
      have hz1 := F₁.attachStar_aliveLeaves_subset y hyU1 S hSne hSdisj hSadj hz
      rcases Finset.mem_union.mp hz1 with hzA1 | hzS
      · obtain ⟨hzy, hzA1'⟩ := Finset.mem_erase.mp hzA1
        have hz0 := F.attachStar_aliveLeaves_subset x hxU {y} (Finset.singleton_nonempty y)
          hdisj1 (by simpa using hxy) hzA1'
        rcases Finset.mem_union.mp hz0 with hzA | hzy'
        · exact Finset.mem_union_left _ hzA
        · exact (hzy (Finset.mem_singleton.mp hzy')).elim
      · exact Finset.mem_union_right _ hzS
    have hA2 : F₂.aliveLeaves.card ≤ F.aliveLeaves.card - 1 + S.card := by
      calc F₂.aliveLeaves.card ≤ ((F.aliveLeaves.erase x) ∪ S).card := Finset.card_le_card hA2_sub
        _ ≤ (F.aliveLeaves.erase x).card + S.card := Finset.card_union_le _ _
        _ = F.aliveLeaves.card - 1 + S.card := by rw [Finset.card_erase_of_mem hxA]
    have hLpos : 1 ≤ F.fragLeaves.card := Finset.card_pos.mpr ⟨x, hxL⟩
    have hApos : 1 ≤ F.aliveLeaves.card := Finset.card_pos.mpr ⟨x, hxA⟩
    have hgood2 : goodFrag F₂ := by dsimp only [goodFrag] at hFgood ⊢; omega
    have := hFmax F₂ hgood2; omega
  have hno3c : ∀ x ∈ F.aliveLeaves, ∀ y, y ∉ F.U → G.Adj x y →
      ∀ z, z ∉ F.U → G.Adj y z → ∃ u ∈ F.U, G.Adj z u := by
    intro x hxA y hynot hxy z hznot hyz
    by_contra hnoU
    push Not at hnoU
    have hxL : x ∈ F.fragLeaves := (F.mem_aliveLeaves.mp hxA).1
    have hxU : x ∈ F.U := (F.mem_fragLeaves.mp hxL).1
    have hy_in_U : 2 ≤ (G.neighborFinset y ∩ F.U).card := by
      have htot := Finset.card_sdiff_add_card_inter (G.neighborFinset y) F.U
      rw [SimpleGraph.card_neighborFinset_eq_degree] at htot
      have h1 := hno2 x hxA y hynot hxy
      have h3 := hdeg y
      omega
    have hlt_x : ({x} : Finset V).card < (G.neighborFinset y ∩ F.U).card := by simp; omega
    obtain ⟨x₂, hx₂_mem, hx₂_ne_x⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_x
    have hx₂_ne : x₂ ≠ x := by simpa using hx₂_ne_x
    obtain ⟨hyx₂, hx₂U⟩ := Finset.mem_inter.mp hx₂_mem
    have hx₂y : G.Adj x₂ y := ((SimpleGraph.mem_neighborFinset G y x₂).mp hyx₂).symm
    have hx₂L : x₂ ∈ F.fragLeaves := by
      by_contra hnotL; exact hno0 x₂ hx₂U hnotL y hynot hx₂y
    have hx₂A : x₂ ∈ F.aliveLeaves := F.mem_aliveLeaves.mpr ⟨hx₂L, ⟨y, hynot, hx₂y⟩⟩
    have hx₂_only_y : ∀ w, w ∉ F.U → G.Adj x₂ w → w = y := by
      intro w hwnot hx₂w
      have hsub : ({w, y} : Finset V) ⊆ G.neighborFinset x₂ \ F.U := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with htw | hty
        · subst htw
          exact Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G x₂ t).mpr hx₂w, hwnot⟩
        · subst hty
          exact Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G x₂ t).mpr hx₂y, hynot⟩
      by_contra hne
      have h2 : 2 ≤ (G.neighborFinset x₂ \ F.U).card :=
        (Finset.card_pair hne) ▸ Finset.card_le_card hsub
      have h1 := hno1 x₂ hx₂A
      omega
    have hdisj1 : Disjoint ({y} : Finset V) F.U := by simpa using hynot
    let F₁ := F.attachStar x hxU {y} hdisj1 (by simpa using hxy)
    have hyU1 : y ∈ F₁.U := by
      rw [TreeFrag.attachStar_U]; exact Finset.mem_union_right _ (Finset.mem_singleton_self y)
    have hzy_ne : z ≠ y := hyz.ne.symm
    have hznot1 : z ∉ F₁.U := by
      intro hm; rw [TreeFrag.attachStar_U] at hm
      rcases Finset.mem_union.mp hm with h1 | h2
      · exact hznot h1
      · exact hzy_ne (Finset.mem_singleton.mp h2)
    have hdisj2 : Disjoint ({z} : Finset V) F₁.U := by simpa using hznot1
    let F₂ := F₁.attachStar y hyU1 {z} hdisj2 (by simpa using hyz)
    have hzU2 : z ∈ F₂.U := by
      rw [TreeFrag.attachStar_U]; exact Finset.mem_union_right _ (Finset.mem_singleton_self z)
    let S := (G.neighborFinset z).erase y
    have hS2 : 2 ≤ S.card := by
      rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G z y).mpr hyz.symm),
        SimpleGraph.card_neighborFinset_eq_degree]
      have := hdeg z; omega
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hSdisj : Disjoint S F₂.U := by
      refine Finset.disjoint_left.mpr fun w hwS hwU2 ↦ ?_
      obtain ⟨hwy, hwz⟩ := Finset.mem_erase.mp hwS
      have hzw : G.Adj z w := (SimpleGraph.mem_neighborFinset G z w).mp hwz
      rw [TreeFrag.attachStar_U] at hwU2
      rcases Finset.mem_union.mp hwU2 with hwU1 | hwz'
      · rw [TreeFrag.attachStar_U] at hwU1
        rcases Finset.mem_union.mp hwU1 with hwU | hwy'
        · exact hnoU w hwU hzw
        · exact hwy (Finset.mem_singleton.mp hwy')
      · exact G.loopless.irrefl z ((Finset.mem_singleton.mp hwz') ▸ hzw)
    have hSadj : ∀ w ∈ S, G.Adj z w := fun w hw ↦
      (SimpleGraph.mem_neighborFinset G z w).mp (Finset.mem_of_mem_erase hw)
    let F₃ := F₂.attachStar z hzU2 S hSdisj hSadj
    have hU3 : F₃.U.card = F.U.card + 2 + S.card := by
      rw [F₂.attachStar_card_U z hzU2 S hSdisj hSadj,
        F₁.attachStar_card_U y hyU1 {z} hdisj2 (by simpa using hyz),
        F.attachStar_card_U x hxU {y} hdisj1 (by simpa using hxy),
        Finset.card_singleton, Finset.card_singleton]
    have hL1_eq := F.attachStar_fragLeaves x hxU {y} (Finset.singleton_nonempty y) hdisj1
      (by simpa using hxy)
    have hL2_eq := F₁.attachStar_fragLeaves y hyU1 {z} (Finset.singleton_nonempty z) hdisj2
      (by simpa using hyz)
    have hL3_eq := F₂.attachStar_fragLeaves z hzU2 S hSne hSdisj hSadj
    have hL3_clean : F₃.fragLeaves = (F.fragLeaves.erase x) ∪ S := by
      rw [hL3_eq, hL2_eq, hL1_eq]
      have hynot_er : y ∉ F.fragLeaves.erase x := fun hm ↦
        hynot (F.mem_fragLeaves.mp (Finset.mem_of_mem_erase hm)).1
      have hznot_er : z ∉ F.fragLeaves.erase x := fun hm ↦
        hznot (F.mem_fragLeaves.mp (Finset.mem_of_mem_erase hm)).1
      ext w; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
      constructor
      · rintro (⟨hwz, ⟨hwy, h1 | rfl⟩ | rfl⟩ | hwS)
        · exact Or.inl h1
        · exact (hwy rfl).elim
        · exact (hwz rfl).elim
        · exact Or.inr hwS
      · rintro (h1 | hwS)
        · exact Or.inl ⟨fun hwz ↦ hznot_er (hwz ▸ Finset.mem_erase.mpr h1),
            Or.inl ⟨fun hwy ↦ hynot_er (hwy ▸ Finset.mem_erase.mpr h1), Or.inl h1⟩⟩
        · exact Or.inr hwS
    have hL3 : F₃.fragLeaves.card = F.fragLeaves.card - 1 + S.card := by
      rw [hL3_clean, Finset.card_union_of_disjoint, Finset.card_erase_of_mem hxL]
      exact Finset.disjoint_left.mpr fun w hw hwS ↦ by
        have hwU2 : w ∈ F₂.U := by
          rw [TreeFrag.attachStar_U]; apply Finset.mem_union_left
          rw [TreeFrag.attachStar_U]; apply Finset.mem_union_left
          exact (F.mem_fragLeaves.mp (Finset.mem_of_mem_erase hw)).1
        exact Finset.disjoint_left.mp hSdisj hwS hwU2
    have hA3_sub : F₃.aliveLeaves ⊆ ((F.aliveLeaves.erase x).erase x₂) ∪ S := by
      intro w hw
      have hw_not_x₂ : w ≠ x₂ := by
        rintro rfl
        obtain ⟨-, t, htnot3, hx₂t⟩ := F₃.mem_aliveLeaves.mp hw
        have htnotU : t ∉ F.U := fun hm ↦ htnot3 (by
          rw [TreeFrag.attachStar_U]; apply Finset.mem_union_left
          rw [TreeFrag.attachStar_U]; apply Finset.mem_union_left
          rw [TreeFrag.attachStar_U]; apply Finset.mem_union_left
          exact hm)
        have hty : t = y := hx₂_only_y t htnotU hx₂t
        subst hty
        exact htnot3 (by
          rw [TreeFrag.attachStar_U]; apply Finset.mem_union_left
          rw [TreeFrag.attachStar_U]; apply Finset.mem_union_left
          exact hyU1)
      have hw2 := F₂.attachStar_aliveLeaves_subset z hzU2 S hSne hSdisj hSadj hw
      rcases Finset.mem_union.mp hw2 with hwA2 | hwS
      · obtain ⟨hwz, hwA2'⟩ := Finset.mem_erase.mp hwA2
        have hw1 := F₁.attachStar_aliveLeaves_subset y hyU1 {z} (Finset.singleton_nonempty z)
          hdisj2 (by simpa using hyz) hwA2'
        rcases Finset.mem_union.mp hw1 with hwA1 | hwz'
        · obtain ⟨hwy, hwA1'⟩ := Finset.mem_erase.mp hwA1
          have hw0 := F.attachStar_aliveLeaves_subset x hxU {y} (Finset.singleton_nonempty y)
            hdisj1 (by simpa using hxy) hwA1'
          rcases Finset.mem_union.mp hw0 with hwA | hwy'
          · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hw_not_x₂, hwA⟩)
          · exact (hwy (Finset.mem_singleton.mp hwy')).elim
        · exact (hwz (Finset.mem_singleton.mp hwz')).elim
      · exact Finset.mem_union_right _ hwS
    have hx₂_in_er : x₂ ∈ F.aliveLeaves.erase x := Finset.mem_erase.mpr ⟨hx₂_ne, hx₂A⟩
    have hA3 : F₃.aliveLeaves.card ≤ F.aliveLeaves.card - 2 + S.card := by
      calc F₃.aliveLeaves.card ≤ (((F.aliveLeaves.erase x).erase x₂) ∪ S).card :=
            Finset.card_le_card hA3_sub
        _ ≤ ((F.aliveLeaves.erase x).erase x₂).card + S.card := Finset.card_union_le _ _
        _ = F.aliveLeaves.card - 2 + S.card := by
            rw [Finset.card_erase_of_mem hx₂_in_er, Finset.card_erase_of_mem hxA]; omega
    have hLpos : 1 ≤ F.fragLeaves.card := Finset.card_pos.mpr ⟨x, hxL⟩
    have hA2ge : 2 ≤ F.aliveLeaves.card :=
      (Finset.card_pair hx₂_ne) ▸ Finset.card_le_card (by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> assumption)
    have hgood3 : goodFrag F₃ := by dsimp only [goodFrag] at hFgood ⊢; omega
    have := hFmax F₃ hgood3; omega
  -- Termination: every vertex `y ∈ R := Finset.univ \ F.U` has a neighbor in `F.U`.
  let R := Finset.univ \ F.U
  have hR_adj_U : ∀ y ∈ R, ∃ u ∈ F.U, G.Adj y u := by
    let R₀ := R.filter fun w ↦ ∀ u ∈ F.U, ¬G.Adj w u
    have hR₀_empty : R₀ = ∅ := by
      by_contra hne
      have hR₀_ne : R₀.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
      have hFU2 := F.hU_card
      have hR₀_proper : R₀ ≠ Finset.univ := by
        intro heq
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < F.U.card)
        have : u ∈ R₀ := heq.symm ▸ Finset.mem_univ u
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp this).1).2 hu
      obtain ⟨e, heG, z, hzR₀, y, hynotR₀, heq⟩ :=
        SimpleGraph.exists_isOutgoingEdge hconn hR₀_ne hR₀_proper
      have hzy : G.Adj z y := G.mem_edgeSet.mp (heq ▸ heG)
      have hzR : z ∈ R := (Finset.mem_filter.mp hzR₀).1
      have hznotU : z ∉ F.U := (Finset.mem_sdiff.mp hzR).2
      have hznoU : ∀ u ∈ F.U, ¬G.Adj z u := (Finset.mem_filter.mp hzR₀).2
      have hynotU : y ∉ F.U := fun hyU ↦ hznoU y hyU hzy
      have hyR : y ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hynotU⟩
      have hy_has_U : ∃ u ∈ F.U, G.Adj y u := by
        by_contra hno; push Not at hno
        exact hynotR₀ (Finset.mem_filter.mpr ⟨hyR, hno⟩)
      obtain ⟨x, hxU, hyx⟩ := hy_has_U
      have hxL : x ∈ F.fragLeaves := by
        by_contra hnotL; exact hno0 x hxU hnotL y hynotU hyx.symm
      have hxA : x ∈ F.aliveLeaves := F.mem_aliveLeaves.mpr ⟨hxL, ⟨y, hynotU, hyx.symm⟩⟩
      obtain ⟨u, huU, hzu⟩ := hno3c x hxA y hynotU hyx.symm z hznotU hzy.symm
      exact hznoU u huU hzu
    intro y hy
    by_contra hno; push Not at hno
    have : y ∈ R₀ := Finset.mem_filter.mpr ⟨hy, hno⟩
    rw [hR₀_empty] at this
    exact Finset.notMem_empty y this
  -- Double-count edges between `F.aliveLeaves` and `R`: `2 * R.card ≤ F.aliveLeaves.card`.
  have h2R_le_A : 2 * R.card ≤ F.aliveLeaves.card := by
    have hR_degA : ∀ y ∈ R, 2 ≤ (G.neighborFinset y ∩ F.aliveLeaves).card := by
      intro y hy
      have hynotU : y ∉ F.U := (Finset.mem_sdiff.mp hy).2
      obtain ⟨x, hxU, hyx⟩ := hR_adj_U y hy
      have hxL : x ∈ F.fragLeaves := by
        by_contra hnotL; exact hno0 x hxU hnotL y hynotU hyx.symm
      have hxA : x ∈ F.aliveLeaves := F.mem_aliveLeaves.mpr ⟨hxL, ⟨y, hynotU, hyx.symm⟩⟩
      have hout : (G.neighborFinset y \ F.U).card ≤ 1 := hno2 x hxA y hynotU hyx.symm
      have hinU : 2 ≤ (G.neighborFinset y ∩ F.U).card := by
        have htot := Finset.card_sdiff_add_card_inter (G.neighborFinset y) F.U
        rw [SimpleGraph.card_neighborFinset_eq_degree] at htot
        have := hdeg y; omega
      have hsub : G.neighborFinset y ∩ F.U ⊆ G.neighborFinset y ∩ F.aliveLeaves := by
        intro u hu
        obtain ⟨hyu, huU⟩ := Finset.mem_inter.mp hu
        have huy : G.Adj u y := ((SimpleGraph.mem_neighborFinset G y u).mp hyu).symm
        have huL : u ∈ F.fragLeaves := by
          by_contra hnotL; exact hno0 u huU hnotL y hynotU huy
        exact Finset.mem_inter.mpr ⟨hyu, F.mem_aliveLeaves.mpr ⟨huL, ⟨y, hynotU, huy⟩⟩⟩
      exact hinU.trans (Finset.card_le_card hsub)
    have hA_degR : ∀ x ∈ F.aliveLeaves, (G.neighborFinset x ∩ R).card ≤ 1 := by
      intro x hxA
      have heq : G.neighborFinset x ∩ R = G.neighborFinset x \ F.U := by
        ext y; simp [R]
      rw [heq]; exact hno1 x hxA
    have hdouble : ∑ y ∈ R, (G.neighborFinset y ∩ F.aliveLeaves).card =
        ∑ x ∈ F.aliveLeaves, (G.neighborFinset x ∩ R).card := by
      have hL : ∑ y ∈ R, (G.neighborFinset y ∩ F.aliveLeaves).card =
          ∑ y ∈ R, ∑ x ∈ F.aliveLeaves, (if G.Adj y x then 1 else 0) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
          mul_one]
        congr 1; ext x; simp [and_comm]
      have hR' : ∑ x ∈ F.aliveLeaves, (G.neighborFinset x ∩ R).card =
          ∑ x ∈ F.aliveLeaves, ∑ y ∈ R, (if G.Adj x y then 1 else 0) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
          mul_one]
        congr 1; ext y; simp [and_comm]
      rw [hL, hR', Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      simp [SimpleGraph.adj_comm]
    calc
      2 * R.card = ∑ _y ∈ R, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ y ∈ R, (G.neighborFinset y ∩ F.aliveLeaves).card := Finset.sum_le_sum hR_degA
      _ = ∑ x ∈ F.aliveLeaves, (G.neighborFinset x ∩ R).card := hdouble
      _ ≤ ∑ _x ∈ F.aliveLeaves, 1 := Finset.sum_le_sum hA_degR
      _ = F.aliveLeaves.card := by simp
  have hUR : F.U.card + R.card = Fintype.card V := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ F.U)
    rw [Finset.card_univ] at this
    dsimp only [R]; omega
  obtain ⟨T, instT, hST, hleT⟩ := F.extend_to_spanningTree hconn
  have hleM : (leaves T).card ≤ maxLeafNum G := leaves_card_le_maxLeafNum hST
  dsimp only [goodFrag] at hFgood
  omega

end KleitmanWest

end Papers.arxiv_0902_3485
