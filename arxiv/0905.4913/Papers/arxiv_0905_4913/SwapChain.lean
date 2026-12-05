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

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_0905_4913.BiGraphical
public import Papers.arxiv_0905_4913.UndirectedHH

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Realization Swap-Chain Connectivity and Markov Chain Prerequisites

This module formalizes Section 4 of Péter L. Erdős, István Miklós, and Zoltán Toroczkai,
*A simple Havel--Hakimi type algorithm to realize graphical degree sequences of directed graphs*
(`arXiv:0905.4913v2`), under standard Lean axioms:

1. **Swap-chain algebra and cycle-shortcutting**: reversibility of directed and undirected edge-swap
   chains, concatenation, vertex-equivalence transport, fixed out-star lifting along directed swap
   chains, realization preservation at every intermediate vertex, and duplicate elimination via
   cycle-shortcutting.
2. **Directed realization Markov chain graph**: `Papers.arxiv_0905_4913.realizationSwapGraph`
   models the reversible Markov chain graph $\mathcal{G}(d^+, d^-)$ whose vertices are loopless
   digraph realizations of $(d^+, d^-)$ and whose edges are directed two-edge or three-edge swaps.
3. **Quantitative $2e$ swap-chain bound and connectivity**: for any two realizations $D_1, D_2$ of
   $(d^+, d^-)$ on a finite vertex type $V$,
   `Papers.arxiv_0905_4913.exists_directedEdgeSwap_chain_le_two_mul_sum` constructs a
   duplicate-free swap chain of length at most $2 \sum_v d^+(v) = 2 |E(D_1)|$ through realizations
   of $(d^+, d^-)$, yielding simple paths of length at most $2e$ and connectivity of
   $\mathcal{G}(d^+, d^-)$ whenever $(d^+, d^-)$ is bi-graphical.
4. **Ryser's undirected two-edge swap theorem**:
   `Papers.arxiv_0905_4913.undirectedRealizationSwapGraph` and
   `Papers.arxiv_0905_4913.exists_undirectedTwoSwap_chain` establish connectivity of the space of
   simple-graph realizations of $d : V \to \mathbb{N}$ under undirected two-edge swaps alone.
5. **Sharpness and intended-domain witnesses**: on `Fin 3`, the two oppositely oriented directed
   $3$-cycles realize $(1, 1, 1), (1, 1, 1)$, admit no directed two-edge swaps at all, and are
   connected by a single directed three-edge swap; on `Fin 4`, an asymmetric normal-ordered
   bi-degree sequence with two distinct realizations witnesses positive-length swap connectivity
   within the $2e$ bound.

## Main declarations

- `Papers.arxiv_0905_4913.exists_reverse_isDirectedEdgeSwap_chain`,
  `Papers.arxiv_0905_4913.isChain_append_isDirectedEdgeSwap`,
  `Papers.arxiv_0905_4913.isChain_mapEquiv_isDirectedEdgeSwap`,
  `Papers.arxiv_0905_4913.isChain_addOutStar_isDirectedEdgeSwap`,
  `Papers.arxiv_0905_4913.isRealization_of_mem_isChain_isDirectedEdgeSwap`
- `Papers.arxiv_0905_4913.realizationSwapGraph`,
  `Papers.arxiv_0905_4913.exists_directedEdgeSwap_chain_le_two_mul_sum`,
  `Papers.arxiv_0905_4913.exists_directedEdgeSwap_chain_le_two_mul_arcCount`,
  `Papers.arxiv_0905_4913.exists_directedEdgeSwap_chain`,
  `Papers.arxiv_0905_4913.exists_isPath_realizationSwapGraph_le`,
  `Papers.arxiv_0905_4913.preconnected_realizationSwapGraph`,
  `Papers.arxiv_0905_4913.connected_realizationSwapGraph`
- `Papers.arxiv_0905_4913.not_isUndirectedTwoSwap_self`,
  `Papers.arxiv_0905_4913.undirectedRealizationSwapGraph`,
  `Papers.arxiv_0905_4913.exists_undirectedTwoSwap_chain`,
  `Papers.arxiv_0905_4913.exists_isPath_undirectedRealizationSwapGraph`,
  `Papers.arxiv_0905_4913.preconnected_undirectedRealizationSwapGraph`,
  `Papers.arxiv_0905_4913.connected_undirectedRealizationSwapGraph`
- `Papers.arxiv_0905_4913.directedCycle3Pos`, `Papers.arxiv_0905_4913.directedCycle3Neg`,
  `Papers.arxiv_0905_4913.not_exists_isTwoEdgeSwap_directedCycle3`,
  `Papers.arxiv_0905_4913.isThreeEdgeSwap_directedCycle3`,
  `Papers.arxiv_0905_4913.swapChain_intended_domain_witness_fin4`,
  `Papers.arxiv_0905_4913.undirectedSwapChain_witness_fin4`

## Source correspondence

- `EMT-directedHH09v2.tex` (`arXiv:0905.4913v2`, Section 4, lines 212--241):
  - Lines 215--219 (MCMC realization graph $\mathcal{G}(d^+, d^-)$ and reversibility):
    `realizationSwapGraph`, `realizationSwapGraph_def`, `realizationSwapGraph_adj`,
    `exists_reverse_isDirectedEdgeSwap_chain`.
  - Lines 220--224 (Theorem 7): `exists_directedEdgeSwap_chain`,
    `preconnected_realizationSwapGraph`, `connected_realizationSwapGraph`.
  - Line 226 (Remark citing Ryser 1957 on undirected two-edge swap connectivity):
    `not_isUndirectedTwoSwap_self`, `undirectedRealizationSwapGraph`,
    `exists_undirectedTwoSwap_chain`, `exists_isPath_undirectedRealizationSwapGraph`,
    `preconnected_undirectedRealizationSwapGraph`, `connected_undirectedRealizationSwapGraph`.
  - Lines 232--240 (`(\maltese)`, inductive $2e$ swap bound):
    `exists_directedEdgeSwap_chain_le_two_mul_sum`,
    `exists_directedEdgeSwap_chain_le_two_mul_arcCount`,
    `exists_isPath_realizationSwapGraph_le`.
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_0905_4913

/-! ### 1. General Chain Combinatorics, Cycle-Shortcutting, and Directed Swap Chains -/

section ChainCombinatorics

private lemma isChain_append_of_getLast {α : Type*} {R : α → α → Prop} {x y z : α}
    {L₁ L₂ : List α} (hc₁ : (x :: L₁).IsChain R)
    (hl₁ : (x :: L₁).getLast (List.cons_ne_nil _ _) = y)
    (hc₂ : (y :: L₂).IsChain R)
    (hl₂ : (y :: L₂).getLast (List.cons_ne_nil _ _) = z) :
    (x :: (L₁ ++ L₂)).IsChain R ∧
      (x :: (L₁ ++ L₂)).getLast (List.cons_ne_nil _ _) = z := by
  induction L₁ generalizing x with
  | nil =>
    simp only [List.getLast_singleton] at hl₁
    subst hl₁
    exact ⟨hc₂, hl₂⟩
  | cons u t ih =>
    rcases List.isChain_cons_cons.mp hc₁ with ⟨hxu, hct⟩
    have hlt : (u :: t).getLast (List.cons_ne_nil _ _) = y := by
      simpa [List.getLast_cons] using hl₁
    obtain ⟨hc', hl'⟩ := ih hct hlt
    exact ⟨List.isChain_cons_cons.mpr ⟨hxu, hc'⟩, by simpa [List.getLast_cons] using hl'⟩

private lemma exists_reverse_isChain_of_symm {α : Type*} {R : α → α → Prop}
    (hsym : ∀ ⦃a b : α⦄, R a b → R b a) {x y : α} {L : List α}
    (hc : (x :: L).IsChain R) (hl : (x :: L).getLast (List.cons_ne_nil _ _) = y) :
    ∃ L_rev : List α,
      (y :: L_rev).IsChain R ∧
      (y :: L_rev).getLast (List.cons_ne_nil _ _) = x ∧
      L_rev.length = L.length ∧
      y :: L_rev = (x :: L).reverse := by
  induction L generalizing x with
  | nil =>
    simp only [List.getLast_singleton] at hl
    subst hl
    exact ⟨[], List.isChain_singleton x, rfl, rfl, rfl⟩
  | cons u t ih =>
    rcases List.isChain_cons_cons.mp hc with ⟨hxu, hct⟩
    have hlt : (u :: t).getLast (List.cons_ne_nil _ _) = y := by
      simpa [List.getLast_cons] using hl
    obtain ⟨L₀, hc₀, hl₀, hlen₀, hrev₀⟩ := ih hct hlt
    have hux : (u :: [x]).IsChain R :=
      List.isChain_cons_cons.mpr ⟨hsym hxu, List.isChain_singleton x⟩
    obtain ⟨hc_app, hl_app⟩ := isChain_append_of_getLast hc₀ hl₀ hux rfl
    refine ⟨L₀ ++ [x], hc_app, hl_app, by simp [hlen₀], ?_⟩
    calc
      y :: (L₀ ++ [x]) = (y :: L₀) ++ [x] := rfl
      _ = (u :: t).reverse ++ [x] := by rw [hrev₀]
      _ = (x :: u :: t).reverse := by simp

private lemma isChain_map {α β : Type*} {R : α → α → Prop} {S : β → β → Prop} (f : α → β)
    (hf : ∀ ⦃a b : α⦄, R a b → S (f a) (f b)) :
    ∀ {M : List α}, M.IsChain R → (M.map f).IsChain S
  | [], _ => .nil
  | [_], _ => List.isChain_singleton _
  | _ :: _ :: _, hc =>
    let ⟨hab, hct⟩ := List.isChain_cons_cons.mp hc
    List.isChain_cons_cons.mpr ⟨hf hab, isChain_map f hf hct⟩

private lemma isChain_map_cons {α β : Type*} {R : α → α → Prop} {S : β → β → Prop}
    (f : α → β) (hf : ∀ ⦃a b : α⦄, R a b → S (f a) (f b))
    {x y : α} {x' y' : β} {L : List α}
    (hc : (x :: L).IsChain R) (hl : (x :: L).getLast (List.cons_ne_nil _ _) = y)
    (hx : f x = x') (hy : f y = y') :
    (x' :: L.map f).IsChain S ∧
      (x' :: L.map f).getLast (List.cons_ne_nil _ _) = y' := by
  subst hx; subst hy
  refine ⟨isChain_map f hf hc, ?_⟩
  have hmap := List.getLast_map (f := f) (l := x :: L) (by simp)
  simpa [hl] using hmap

private lemma suffix_of_mem_isChain {α : Type*} {R : α → α → Prop} {x y : α} {M : List α}
    (hc : M.IsChain R) (hnodup : M.Nodup) (hne : M ≠ []) (hl : M.getLast hne = y) (hx : x ∈ M) :
    ∃ L' : List α,
      (x :: L').IsChain R ∧
      (x :: L').getLast (List.cons_ne_nil _ _) = y ∧
      (x :: L').Nodup ∧
      (x :: L').length ≤ M.length ∧
      (∀ z ∈ x :: L', z ∈ M) := by
  induction M with
  | nil => exact (hne rfl).elim
  | cons a s ih =>
    rcases List.mem_cons.mp hx with rfl | hxs
    · exact ⟨s, hc, hl, hnodup, le_rfl, fun _ hz ↦ hz⟩
    · have hs_ne : s ≠ [] := List.ne_nil_of_mem hxs
      obtain ⟨L', hc', hl', hn', hlen', hmem'⟩ := ih hc.tail (List.nodup_cons.mp hnodup).2 hs_ne
        (by simpa [List.getLast_cons hs_ne] using hl) hxs
      exact ⟨L', hc', hl', hn', hlen'.trans (Nat.le_succ s.length),
        fun z hz ↦ List.mem_cons_of_mem a (hmem' z hz)⟩

private lemma shortcut_isChain_nodup {α : Type*} {R : α → α → Prop} {x y : α} {L : List α}
    (hc : (x :: L).IsChain R) (hl : (x :: L).getLast (List.cons_ne_nil _ _) = y) :
    ∃ L' : List α,
      (x :: L').IsChain R ∧
      (x :: L').getLast (List.cons_ne_nil _ _) = y ∧
      (x :: L').Nodup ∧
      L'.length ≤ L.length ∧
      (∀ z ∈ x :: L', z ∈ x :: L) := by
  classical
  induction L generalizing x with
  | nil =>
    simp only [List.getLast_singleton] at hl
    subst hl
    exact ⟨[], List.isChain_singleton x, rfl, List.nodup_singleton x, le_rfl, fun _ hz ↦ hz⟩
  | cons u t ih =>
    rcases List.isChain_cons_cons.mp hc with ⟨hxu, hct⟩
    obtain ⟨t', hct', hlt', hnt', hlent', hmemt'⟩ :=
      ih hct (by simpa [List.getLast_cons] using hl)
    by_cases hx : x ∈ u :: t'
    · obtain ⟨L', hc', hl', hn', hlen', hmem'⟩ :=
        suffix_of_mem_isChain hct' hnt' (List.cons_ne_nil _ _) hlt' hx
      simp only [List.length_cons] at hlen' ⊢
      exact ⟨L', hc', hl', hn', by omega,
        fun z hz ↦ List.mem_cons_of_mem x (hmemt' z (hmem' z hz))⟩
    · refine ⟨u :: t', List.isChain_cons_cons.mpr ⟨hxu, hct'⟩,
        by simpa [List.getLast_cons] using hlt', List.nodup_cons.mpr ⟨hx, hnt'⟩,
        Nat.succ_le_succ hlent', fun z hz ↦ ?_⟩
      rcases List.mem_cons.mp hz with rfl | hzt
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (hmemt' z hzt)

private lemma lift_chain_to_subtype {α : Type*} {P : α → Prop} {R : α → α → Prop}
    {x y : α} {L : List α} (hc : (x :: L).IsChain R)
    (hl : (x :: L).getLast (List.cons_ne_nil _ _) = y)
    (hnodup : (x :: L).Nodup) (hx : P x) (hy : P y) (hmem : ∀ z ∈ x :: L, P z) :
    ∃ L_sub : List {z : α // P z},
      (⟨x, hx⟩ :: L_sub).IsChain (fun a b ↦ R a.1 b.1) ∧
      (⟨x, hx⟩ :: L_sub).getLast (List.cons_ne_nil _ _) = ⟨y, hy⟩ ∧
      (⟨x, hx⟩ :: L_sub).Nodup ∧
      L_sub.length = L.length ∧
      (∀ s ∈ ⟨x, hx⟩ :: L_sub, s.1 ∈ x :: L) := by
  induction L generalizing x with
  | nil =>
    simp only [List.getLast_singleton] at hl
    subst hl
    exact ⟨[], List.isChain_singleton _, rfl, List.nodup_singleton _, rfl,
      fun s hs ↦ by simpa using congrArg Subtype.val (List.mem_singleton.mp hs)⟩
  | cons u t ih =>
    rcases List.isChain_cons_cons.mp hc with ⟨hxu, hct⟩
    rcases List.nodup_cons.mp hnodup with ⟨hx_not, hnt⟩
    have hu : P u := hmem u (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨t_sub, hct_sub, hlt_sub, hnt_sub, hlent_sub, hmem_sub⟩ :=
      ih hct (by simpa [List.getLast_cons] using hl) hnt hu
        (fun z hz ↦ hmem z (List.mem_cons_of_mem _ hz))
    refine ⟨⟨u, hu⟩ :: t_sub, List.isChain_cons_cons.mpr ⟨hxu, hct_sub⟩,
      by simpa [List.getLast_cons] using hlt_sub,
      List.nodup_cons.mpr ⟨fun h ↦ hx_not (hmem_sub ⟨x, hx⟩ h), hnt_sub⟩,
      by simp [hlent_sub], fun s hs ↦ ?_⟩
    rcases List.mem_cons.mp hs with rfl | hst
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem x (hmem_sub s hst)

private lemma exists_walk_of_isChain {W : Type*} {G : SimpleGraph W} {x y : W} {L : List W}
    (hc : (x :: L).IsChain G.Adj) (hl : (x :: L).getLast (List.cons_ne_nil _ _) = y) :
    ∃ p : G.Walk x y, p.support = x :: L ∧ p.length = L.length := by
  induction L generalizing x with
  | nil =>
    simp only [List.getLast_singleton] at hl
    subst hl
    exact ⟨.nil, rfl, rfl⟩
  | cons z t ih =>
    rcases List.isChain_cons_cons.mp hc with ⟨hxz, hct⟩
    obtain ⟨p₀, hsupp₀, hlen₀⟩ := ih hct (by simpa [List.getLast_cons] using hl)
    exact ⟨.cons hxz p₀, by simp [hsupp₀], by simp [hlen₀]⟩

/-- Reversibility of directed edge-swap chains: reversing a swap chain `(D₁ :: L)` ending at `D₂`
yields a swap chain `(D₂ :: L_rev)` ending at `D₁` of the exact same step count `L.length`. -/
theorem exists_reverse_isDirectedEdgeSwap_chain {V : Type*} {D₁ D₂ : Digraph V}
    {L : List (Digraph V)} (hc : (D₁ :: L).IsChain IsDirectedEdgeSwap)
    (hl : (D₁ :: L).getLast (List.cons_ne_nil _ _) = D₂) :
    ∃ L_rev : List (Digraph V),
      (D₂ :: L_rev).IsChain IsDirectedEdgeSwap ∧
      (D₂ :: L_rev).getLast (List.cons_ne_nil _ _) = D₁ ∧
      L_rev.length = L.length ∧
      D₂ :: L_rev = (D₁ :: L).reverse :=
  exists_reverse_isChain_of_symm (fun _ _ h ↦ h.symm) hc hl

/-- Concatenation of directed edge-swap chains `(D₁ :: L₁)` ending at `D₂` and `(D₂ :: L₂)` ending
at `D₃`. -/
theorem isChain_append_isDirectedEdgeSwap {V : Type*} {D₁ D₂ D₃ : Digraph V}
    {L₁ L₂ : List (Digraph V)} (hc₁ : (D₁ :: L₁).IsChain IsDirectedEdgeSwap)
    (hl₁ : (D₁ :: L₁).getLast (List.cons_ne_nil _ _) = D₂)
    (hc₂ : (D₂ :: L₂).IsChain IsDirectedEdgeSwap)
    (hl₂ : (D₂ :: L₂).getLast (List.cons_ne_nil _ _) = D₃) :
    (D₁ :: (L₁ ++ L₂)).IsChain IsDirectedEdgeSwap ∧
      (D₁ :: (L₁ ++ L₂)).getLast (List.cons_ne_nil _ _) = D₃ :=
  isChain_append_of_getLast hc₁ hl₁ hc₂ hl₂

/-- Transporting a chain of directed edge swaps along a vertex equivalence `e : V ≃ W`. -/
theorem isChain_mapEquiv_isDirectedEdgeSwap {V W : Type*} (e : V ≃ W)
    {M : List (Digraph V)} (hc : M.IsChain IsDirectedEdgeSwap) :
    (M.map fun D ↦ D.mapEquiv e).IsChain IsDirectedEdgeSwap :=
  isChain_map (fun D ↦ D.mapEquiv e) (fun _ _ h ↦ h.mapEquiv e) hc

/-- Lifting a chain of directed edge swaps across `addOutStar · v A` when the initial digraph `D`
has no outgoing arcs from `v`. -/
theorem isChain_addOutStar_isDirectedEdgeSwap {V : Type*} {D : Digraph V} {L : List (Digraph V)}
    {v : V} (A : Set V) (hc : (D :: L).IsChain IsDirectedEdgeSwap)
    (hv : ∀ w, ¬ D.Adj v w) :
    ((D :: L).map fun H ↦ addOutStar H v A).IsChain IsDirectedEdgeSwap := by
  induction L generalizing D with
  | nil => exact List.isChain_singleton _
  | cons D₁ t ih =>
    rcases List.isChain_cons_cons.mp hc with ⟨hstep, hct⟩
    have hv₁ : ∀ w, ¬ D₁.Adj v w := hstep.not_adj_out_of_forall_not_adj hv
    exact List.isChain_cons_cons.mpr ⟨hstep.addOutStar hv, ih hct hv₁⟩

/-- Every digraph along a chain of directed edge swaps starting at a realization of `(dOut, dIn)`
is itself a realization of `(dOut, dIn)`. -/
theorem isRealization_of_mem_isChain_isDirectedEdgeSwap {V : Type*} [Fintype V]
    {dOut dIn : V → ℕ} {D : Digraph V} {L : List (Digraph V)}
    (hD : IsRealization D dOut dIn) (hc : (D :: L).IsChain IsDirectedEdgeSwap) :
    ∀ D' ∈ D :: L, IsRealization D' dOut dIn := by
  induction L generalizing D with
  | nil =>
    intro D' hmem
    exact List.mem_singleton.mp hmem ▸ hD
  | cons D₁ t ih =>
    rcases List.isChain_cons_cons.mp hc with ⟨hstep, hct⟩
    intro D' hmem
    rcases List.mem_cons.mp hmem with rfl | hmem_t
    · exact hD
    · exact ih (hstep.isRealization hD) hct D' hmem_t

end ChainCombinatorics

/-! ### 2. Directed Realization Swap Graph and the $2e$ Swap-Chain Bound -/

section DirectedSwapGraph

/-- The realization swap graph $\mathcal{G}(d^+, d^-)$ on the subtype of loopless digraphs
realizing `(dOut, dIn)`, with adjacency given by `IsDirectedEdgeSwap`. Symmetry reflects MCMC
reversibility of two-edge and three-edge swaps, and looplessness reflects irreflexivity. -/
def realizationSwapGraph {V : Type*} [Fintype V] (dOut dIn : V → ℕ) :
    SimpleGraph {D : Digraph V // IsRealization D dOut dIn} where
  Adj x y := IsDirectedEdgeSwap x.1 y.1
  symm := by exact ⟨fun _ _ h ↦ h.symm⟩
  loopless := by exact ⟨fun x ↦ not_isDirectedEdgeSwap_self x.1⟩

/-- Definitional expansion of `realizationSwapGraph`. -/
lemma realizationSwapGraph_def {V : Type*} [Fintype V] (dOut dIn : V → ℕ) :
    realizationSwapGraph dOut dIn =
      { Adj := fun x y ↦ IsDirectedEdgeSwap x.1 y.1
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun x ↦ not_isDirectedEdgeSwap_self x.1⟩ } := rfl

/-- Adjacency characterization in `realizationSwapGraph`. -/
@[simp, grind =]
theorem realizationSwapGraph_adj {V : Type*} [Fintype V] {dOut dIn : V → ℕ}
    (x y : {D : Digraph V // IsRealization D dOut dIn}) :
    (realizationSwapGraph dOut dIn).Adj x y ↔ IsDirectedEdgeSwap x.1 y.1 := .rfl

private def deleteOutStar {V : Type*} (D : Digraph V) (v : V) : Digraph V where
  Adj u w := D.Adj u w ∧ u ≠ v

@[simp]
private lemma deleteOutStar_adj {V : Type*} (D : Digraph V) (v u w : V) :
    (deleteOutStar D v).Adj u w ↔ D.Adj u w ∧ u ≠ v := .rfl

private lemma addOutStar_deleteOutStar {V : Type*} {D : Digraph V} {v : V} {C : Set V}
    (hlast : ∀ w, D.Adj v w ↔ w ∈ C) :
    addOutStar (deleteOutStar D v) v C = D := by
  ext u w
  simp only [addOutStar_adj, deleteOutStar_adj]
  by_cases huv : u = v
  · subst huv; simp [hlast w]
  · simp [huv]

private lemma isRealization_deleteOutStar_last {n : ℕ} {dOut dIn : Fin (n + 1) → ℕ}
    {C : Finset (Fin (n + 1))} {D : Digraph (Fin (n + 1))}
    (hD : IsRealization D dOut dIn)
    (hlast : ∀ w, D.Adj (Fin.last n) w ↔ w ∈ C) :
    IsRealization (deleteOutStar D (Fin.last n))
      (fun k ↦ if k = Fin.last n then 0 else dOut k)
      (fun k ↦ if k ∈ C then dIn k - 1 else dIn k) := by
  classical
  refine ⟨fun v hv ↦ hD.isLoopless v hv.1, fun v ↦ ?_, fun v ↦ ?_⟩
  · by_cases hv : v = Fin.last n
    · subst hv
      simp only [↓reduceIte]
      exact Digraph.outDegree_eq_zero_iff.mpr fun _ h ↦ h.2 rfl
    · simp only [hv, ↓reduceIte]
      rw [← hD.outDegree_eq v, Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
      exact congrArg Finset.card (Finset.ext fun w ↦ by simp [hv])
  · by_cases hv : v ∈ C
    · simp only [hv, ↓reduceIte]
      have hadj_last : D.Adj (Fin.last n) v := (hlast v).mpr hv
      have hfilt : (univ.filter fun u ↦ D.Adj u v) =
          insert (Fin.last n)
            (univ.filter fun u ↦ (deleteOutStar D (Fin.last n)).Adj u v) :=
        Finset.ext fun u ↦ by by_cases hu : u = Fin.last n <;> simp [hu, hadj_last]
      have hcard : D.inDegree v = (deleteOutStar D (Fin.last n)).inDegree v + 1 := by
        rw [Digraph.inDegree_eq_card_filter, Digraph.inDegree_eq_card_filter, hfilt,
          Finset.card_insert_of_notMem (by simp)]
      have hd := hD.inDegree_eq v
      omega
    · simp only [hv, ↓reduceIte]
      have hnot_last : ¬ D.Adj (Fin.last n) v := fun h ↦ hv ((hlast v).mp h)
      rw [← hD.inDegree_eq v, Digraph.inDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
      refine congrArg Finset.card (Finset.ext fun u ↦ ?_)
      simp only [mem_filter, mem_univ, true_and, deleteOutStar_adj]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun heq ↦ hnot_last (heq ▸ h)⟩⟩

private lemma exists_directedEdgeSwap_chain_fin_raw :
    ∀ (e : ℕ) {N : ℕ} {dOut dIn : Fin N → ℕ} {D₁ D₂ : Digraph (Fin N)},
      IsRealization D₁ dOut dIn →
      IsRealization D₂ dOut dIn →
      ∑ v, dOut v = e →
      ∃ L : List (Digraph (Fin N)),
        (D₁ :: L).IsChain IsDirectedEdgeSwap ∧
        (D₁ :: L).getLast (List.cons_ne_nil _ _) = D₂ ∧
        L.length ≤ 2 * e := by
  intro e
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    intro N dOut dIn D₁ D₂ h₁ h₂ he
    classical
    by_cases he0 : e = 0
    · subst he0
      have hd0 : ∀ v : Fin N, dOut v = 0 := fun v ↦
        Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ v)).trans
          he.le)
      have hD_eq : D₁ = D₂ := by
        ext u w
        simp [Digraph.outDegree_eq_zero_iff.mp ((h₁.outDegree_eq u).trans (hd0 u)) w,
          Digraph.outDegree_eq_zero_iff.mp ((h₂.outDegree_eq u).trans (hd0 u)) w]
      subst hD_eq
      exact ⟨[], List.isChain_singleton D₁, rfl, Nat.zero_le _⟩
    · obtain ⟨v₀, _, hv₀_ne⟩ : ∃ v ∈ (univ : Finset (Fin N)), dOut v ≠ 0 := by
        by_contra h_all; push Not at h_all
        exact he0 (he.symm.trans (Finset.sum_eq_zero h_all))
      cases N with
      | zero => exact v₀.elim0
      | succ n =>
        let τ₀ : Equiv.Perm (Fin (n + 1)) := Equiv.swap v₀ (Fin.last n)
        obtain ⟨τ₁, hτ₁_last, hnorm⟩ :=
          exists_perm_fixing_last_isNormalOrder (dOut ∘ τ₀) (dIn ∘ τ₀)
        let σ : Equiv.Perm (Fin (n + 1)) := τ₁.trans τ₀
        let dOut' : Fin (n + 1) → ℕ := dOut ∘ σ
        let dIn' : Fin (n + 1) → ℕ := dIn ∘ σ
        let H₁ : Digraph (Fin (n + 1)) := D₁.mapEquiv σ.symm
        let H₂ : Digraph (Fin (n + 1)) := D₂.mapEquiv σ.symm
        have hH₁ : IsRealization H₁ dOut' dIn' := by
          rw [isRealization_mapEquiv_iff]; simpa [dOut', dIn', Function.comp_def] using h₁
        have hH₂ : IsRealization H₂ dOut' dIn' := by
          rw [isRealization_mapEquiv_iff]; simpa [dOut', dIn', Function.comp_def] using h₂
        let d : ℕ := dOut' (Fin.last n)
        have hd_pos : 0 < d := by
          have hσ : σ (Fin.last n) = v₀ := by simp [σ, hτ₁_last, τ₀]
          simpa [d, dOut', hσ] using Nat.pos_of_ne_zero hv₀_ne
        have hd_le : d ≤ n := by
          have hlt := hH₁.outDegree_lt_card (Fin.last n)
          simp only [Fintype.card_fin] at hlt; omega
        have hsum' : ∑ k, dOut' k = e := (Equiv.sum_comp σ dOut).trans he
        have hd_le_e : d ≤ e :=
          hsum' ▸ Finset.single_le_sum (f := dOut') (fun _ _ ↦ Nat.zero_le _)
            (mem_univ (Fin.last n))
        let C : Finset (Fin (n + 1)) := initialPON dOut'
        have hC : IsPON dOut' C := isPON_initialPON hd_le
        have shift_to_C : ∀ (H : Digraph (Fin (n + 1))), IsRealization H dOut' dIn' →
            ∃ H' L, (H :: L).IsChain IsDirectedEdgeSwap ∧
              (H :: L).getLast (List.cons_ne_nil _ _) = H' ∧
              L.length ≤ d ∧ IsRealization H' dOut' dIn' ∧
              ∀ w, H'.Adj (Fin.last n) w ↔ w ∈ C := by
          intro H hH
          let A : Finset (Fin (n + 1)) := univ.filter fun w ↦ H.Adj (Fin.last n) w
          have hA : IsPON dOut' A := ⟨by simp [A, hH.isLoopless (Fin.last n)], by
            rw [← hH.outDegree_eq (Fin.last n), Digraph.outDegree_eq_card_filter]⟩
          obtain ⟨H', L, hc, hl, hlen, hH', hlastC⟩ :=
            exists_swap_chain_of_isToLeftOf dOut' dIn' hH (fun w ↦ by simp [A]) hC
              (isToLeftOf_initialPON hd_le hA)
              ((hnorm : IsNormalOrder dOut' dIn').isSubsetNormalOrder (by simp [hA.1, hC.1]))
          exact ⟨H', L, hc, hl,
            hlen.trans ((Finset.card_le_card sdiff_subset).trans_eq hC.2), hH', hlastC⟩
        obtain ⟨H₁', L₁, hc₁, hl₁, hlen₁_le, hH₁', hlastC₁⟩ := shift_to_C H₁ hH₁
        obtain ⟨H₂', L₂, hc₂, hl₂, hlen₂_le, hH₂', hlastC₂⟩ := shift_to_C H₂ hH₂
        let rOut : Fin (n + 1) → ℕ := fun k ↦ if k = Fin.last n then 0 else dOut' k
        let rIn : Fin (n + 1) → ℕ := fun k ↦ if k ∈ C then dIn' k - 1 else dIn' k
        have hsum_rOut : ∑ k, rOut k = e - d := by
          have hsplit_r := Finset.add_sum_erase univ rOut (mem_univ (Fin.last n))
          have hsplit_d := Finset.add_sum_erase univ dOut' (mem_univ (Fin.last n))
          have herase_eq : ∑ k ∈ univ.erase (Fin.last n), rOut k =
              ∑ k ∈ univ.erase (Fin.last n), dOut' k :=
            Finset.sum_congr rfl fun k hk ↦ by simp [rOut, (mem_erase.mp hk).1]
          have hr_last : rOut (Fin.last n) = 0 := by simp [rOut]
          rw [hr_last, zero_add, herase_eq] at hsplit_r
          rw [hsum'] at hsplit_d
          change d + _ = e at hsplit_d; omega
        obtain ⟨L_mid, hc_mid, hl_mid, hlen_mid⟩ :=
          ih (e - d) (by omega)
            (isRealization_deleteOutStar_last hH₁' hlastC₁)
            (isRealization_deleteOutStar_last hH₂' hlastC₂) hsum_rOut
        have hlift_star : ∀ {X Y X' Y' : Digraph (Fin (n + 1))} {M : List (Digraph (Fin (n + 1)))},
            (X :: M).IsChain IsDirectedEdgeSwap →
            (X :: M).getLast (List.cons_ne_nil _ _) = Y →
            (∀ w, ¬ X.Adj (Fin.last n) w) →
            addOutStar X (Fin.last n) (C : Set (Fin (n + 1))) = X' →
            addOutStar Y (Fin.last n) (C : Set (Fin (n + 1))) = Y' →
            (X' :: M.map (fun H ↦ addOutStar H (Fin.last n) (C : Set (Fin (n + 1))))).IsChain
              IsDirectedEdgeSwap ∧
            (X' :: M.map (fun H ↦ addOutStar H (Fin.last n) (C : Set (Fin (n + 1))))).getLast
              (List.cons_ne_nil _ _) = Y' := by
          intro X Y X' Y' M hcM hlM hvX hX hY
          subst hX; subst hY
          refine ⟨isChain_addOutStar_isDirectedEdgeSwap (C : Set (Fin (n + 1))) hcM hvX, ?_⟩
          have hmap := List.getLast_map
            (f := fun H ↦ addOutStar H (Fin.last n) (C : Set (Fin (n + 1))))
            (l := X :: M) (by simp)
          simpa [hlM] using hmap
        obtain ⟨hc_lift, hl_lift⟩ := hlift_star hc_mid hl_mid (fun _ h ↦ h.2 rfl)
          (addOutStar_deleteOutStar (by simpa using hlastC₁))
          (addOutStar_deleteOutStar (by simpa using hlastC₂))
        obtain ⟨L₂_rev, hc₂_rev, hl₂_rev, hlen₂_rev, _⟩ :=
          exists_reverse_isDirectedEdgeSwap_chain hc₂ hl₂
        obtain ⟨hc_12, hl_12⟩ := isChain_append_isDirectedEdgeSwap hc₁ hl₁ hc_lift hl_lift
        obtain ⟨hc_all, hl_all⟩ := isChain_append_isDirectedEdgeSwap hc_12 hl_12 hc₂_rev hl₂_rev
        have hH₁_map : H₁.mapEquiv σ = D₁ := by
          simp only [H₁, ← Digraph.mapEquiv_trans, Equiv.symm_trans_self, Digraph.mapEquiv_refl]
        have hH₂_map : H₂.mapEquiv σ = D₂ := by
          simp only [H₂, ← Digraph.mapEquiv_trans, Equiv.symm_trans_self, Digraph.mapEquiv_refl]
        obtain ⟨hc_final, hl_final⟩ := isChain_map_cons (fun H ↦ H.mapEquiv σ)
          (fun _ _ h ↦ h.mapEquiv σ) hc_all hl_all hH₁_map hH₂_map
        refine ⟨_, hc_final, hl_final, ?_⟩
        simp only [List.length_map, List.length_append]; omega

/-- Quantitative directed swap-chain bound: for any two realizations `D₁` and `D₂` of the same
bi-degree sequence `(dOut, dIn)` on a finite vertex type `V`, there exists a duplicate-free
sequence of at most `2 * ∑ v, dOut v` directed two-edge or three-edge swaps transforming `D₁` into
`D₂` through realizations of `(dOut, dIn)`. -/
theorem exists_directedEdgeSwap_chain_le_two_mul_sum {V : Type*} [Fintype V]
    {dOut dIn : V → ℕ} {D₁ D₂ : Digraph V}
    (h₁ : IsRealization D₁ dOut dIn) (h₂ : IsRealization D₂ dOut dIn) :
    ∃ L : List (Digraph V),
      (D₁ :: L).IsChain IsDirectedEdgeSwap ∧
      (D₁ :: L).getLast (List.cons_ne_nil _ _) = D₂ ∧
      (D₁ :: L).Nodup ∧
      (∀ D ∈ D₁ :: L, IsRealization D dOut dIn) ∧
      L.length ≤ 2 * ∑ v, dOut v := by
  classical
  let eV : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  have h₁_fin : IsRealization (D₁.mapEquiv eV.symm) (dOut ∘ eV) (dIn ∘ eV) := by
    rw [isRealization_mapEquiv_iff]
    simpa [Function.comp_def] using h₁
  have h₂_fin : IsRealization (D₂.mapEquiv eV.symm) (dOut ∘ eV) (dIn ∘ eV) := by
    rw [isRealization_mapEquiv_iff]
    simpa [Function.comp_def] using h₂
  have hsum_eq : ∑ i : Fin (Fintype.card V), (dOut ∘ eV) i = ∑ v, dOut v :=
    Equiv.sum_comp eV dOut
  obtain ⟨L₀, hc₀, hl₀, hlen₀⟩ :=
    exists_directedEdgeSwap_chain_fin_raw (∑ v, dOut v) h₁_fin h₂_fin hsum_eq
  have hmap₁ : (D₁.mapEquiv eV.symm).mapEquiv eV = D₁ := by
    rw [← Digraph.mapEquiv_trans, Equiv.symm_trans_self, Digraph.mapEquiv_refl]
  have hmap₂ : (D₂.mapEquiv eV.symm).mapEquiv eV = D₂ := by
    rw [← Digraph.mapEquiv_trans, Equiv.symm_trans_self, Digraph.mapEquiv_refl]
  let L₁ := L₀.map fun H ↦ H.mapEquiv eV
  have hc₁ : (D₁ :: L₁).IsChain IsDirectedEdgeSwap := by
    simpa [L₁, hmap₁] using isChain_mapEquiv_isDirectedEdgeSwap eV hc₀
  have hl₁ : (D₁ :: L₁).getLast (List.cons_ne_nil _ _) = D₂ := by
    have hmap := List.getLast_map (f := fun H ↦ H.mapEquiv eV)
      (l := D₁.mapEquiv eV.symm :: L₀) (by simp)
    simpa [L₁, hmap₁, hl₀, hmap₂] using hmap
  obtain ⟨L', hc', hl', hnodup', hlen', _⟩ := shortcut_isChain_nodup hc₁ hl₁
  have hlen_L₁ : L₁.length = L₀.length := List.length_map _
  exact ⟨L', hc', hl', hnodup', isRealization_of_mem_isChain_isDirectedEdgeSwap h₁ hc',
    hlen'.trans (hlen_L₁.trans_le hlen₀)⟩

/-- Arc-count formulation of the quantitative directed swap-chain bound: any two realizations `D₁`
and `D₂` of `(dOut, dIn)` are connected by a duplicate-free chain of at most `2 * D₁.arcCount`
directed edge swaps through realizations of `(dOut, dIn)`. -/
theorem exists_directedEdgeSwap_chain_le_two_mul_arcCount {V : Type*} [Fintype V]
    {dOut dIn : V → ℕ} {D₁ D₂ : Digraph V}
    (h₁ : IsRealization D₁ dOut dIn) (h₂ : IsRealization D₂ dOut dIn) :
    ∃ L : List (Digraph V),
      (D₁ :: L).IsChain IsDirectedEdgeSwap ∧
      (D₁ :: L).getLast (List.cons_ne_nil _ _) = D₂ ∧
      (D₁ :: L).Nodup ∧
      (∀ D ∈ D₁ :: L, IsRealization D dOut dIn) ∧
      L.length ≤ 2 * D₁.arcCount := by
  rw [h₁.arcCount_eq_sum_out]
  exact exists_directedEdgeSwap_chain_le_two_mul_sum h₁ h₂

/-- Any two realizations `D₁` and `D₂` of the same bi-graphical sequence `(dOut, dIn)` can be
transformed into one another by a sequence of directed two-edge and three-edge swaps passing
through pairwise distinct realizations of `(dOut, dIn)`. -/
theorem exists_directedEdgeSwap_chain {V : Type*} [Fintype V]
    {dOut dIn : V → ℕ} {D₁ D₂ : Digraph V}
    (h₁ : IsRealization D₁ dOut dIn) (h₂ : IsRealization D₂ dOut dIn) :
    ∃ L : List (Digraph V),
      (D₁ :: L).IsChain IsDirectedEdgeSwap ∧
      (D₁ :: L).getLast (List.cons_ne_nil _ _) = D₂ ∧
      (D₁ :: L).Nodup ∧
      (∀ D ∈ D₁ :: L, IsRealization D dOut dIn) := by
  obtain ⟨L, hc, hl, hnodup, hmem, _⟩ := exists_directedEdgeSwap_chain_le_two_mul_sum h₁ h₂
  exact ⟨L, hc, hl, hnodup, hmem⟩

/-- Simple-path diameter bound in `realizationSwapGraph dOut dIn`: between any two realizations of
`(dOut, dIn)` there exists a simple path of length at most `2 * ∑ v, dOut v`. -/
theorem exists_isPath_realizationSwapGraph_le {V : Type*} [Fintype V]
    {dOut dIn : V → ℕ} {D₁ D₂ : Digraph V}
    (h₁ : IsRealization D₁ dOut dIn) (h₂ : IsRealization D₂ dOut dIn) :
    ∃ p : (realizationSwapGraph dOut dIn).Walk ⟨D₁, h₁⟩ ⟨D₂, h₂⟩,
      p.IsPath ∧ p.length ≤ 2 * ∑ v, dOut v := by
  obtain ⟨L, hc, hl, hnodup, hmem, hlen⟩ := exists_directedEdgeSwap_chain_le_two_mul_sum h₁ h₂
  obtain ⟨L_sub, hc_sub, hl_sub, hnodup_sub, hlen_sub, _⟩ :=
    lift_chain_to_subtype hc hl hnodup h₁ h₂ hmem
  obtain ⟨p, hsupp, hp_len⟩ := exists_walk_of_isChain (G := realizationSwapGraph dOut dIn)
    hc_sub hl_sub
  exact ⟨p, SimpleGraph.Walk.IsPath.mk' (hsupp ▸ hnodup_sub),
    (hp_len.trans hlen_sub).trans_le hlen⟩

/-- The realization swap graph `realizationSwapGraph dOut dIn` is preconnected for every pair of
prescribed degree functions `(dOut, dIn)` on a finite vertex type. -/
theorem preconnected_realizationSwapGraph {V : Type*} [Fintype V] (dOut dIn : V → ℕ) :
    (realizationSwapGraph dOut dIn).Preconnected := by
  rintro ⟨D₁, h₁⟩ ⟨D₂, h₂⟩
  obtain ⟨p, _, _⟩ := exists_isPath_realizationSwapGraph_le h₁ h₂
  exact ⟨p⟩

/-- When `(dOut, dIn)` is bi-graphical on a finite vertex type `V`, the realization Markov chain
graph `realizationSwapGraph dOut dIn` is connected. -/
theorem connected_realizationSwapGraph {V : Type*} [Fintype V] {dOut dIn : V → ℕ}
    (h : IsBiGraphical dOut dIn) :
    (realizationSwapGraph dOut dIn).Connected := by
  rw [SimpleGraph.connected_iff]
  rcases h with ⟨D, hD⟩
  exact ⟨preconnected_realizationSwapGraph dOut dIn, ⟨⟨D, hD⟩⟩⟩

end DirectedSwapGraph

/-! ### 3. Ryser's Undirected Two-Edge Swap Connectivity Theorem -/

section RyserUndirectedConnectivity

/-- Irreflexivity of `IsUndirectedTwoSwap`: no simple graph is obtained from itself by an
undirected two-edge swap. -/
theorem not_isUndirectedTwoSwap_self {V : Type*} (G : SimpleGraph V) :
    ¬ IsUndirectedTwoSwap G G := by
  rintro ⟨a, b, c, d, hnodup, _, _, hnac, _, heq⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
  rcases hnodup with ⟨⟨_, hac, _⟩, ⟨_, hbd⟩, _, _⟩
  have hadj : (undirectedTwoSwap G a b c d).Adj a c :=
    (undirectedTwoSwap_adj G hac hbd).mpr (.inr (.inl rfl))
  rw [← heq] at hadj
  exact hnac hadj

/-- The undirected realization swap graph on simple graphs with finite vertex neighborhoods
realizing `d : V → ℕ`, with adjacency given by `IsUndirectedTwoSwap`. -/
def undirectedRealizationSwapGraph {V : Type*} (d : V → ℕ) :
    SimpleGraph
      {G : SimpleGraph V // ∀ v, (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard = d v} where
  Adj x y := IsUndirectedTwoSwap x.1 y.1
  symm := by exact ⟨fun _ _ h ↦ h.symm⟩
  loopless := by exact ⟨fun x ↦ not_isUndirectedTwoSwap_self x.1⟩

/-- Definitional expansion of `undirectedRealizationSwapGraph`. -/
lemma undirectedRealizationSwapGraph_def {V : Type*} (d : V → ℕ) :
    undirectedRealizationSwapGraph d =
      { Adj := fun x y ↦ IsUndirectedTwoSwap x.1 y.1
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun x ↦ not_isUndirectedTwoSwap_self x.1⟩ } := rfl

/-- Adjacency characterization in `undirectedRealizationSwapGraph`. -/
@[simp, grind =]
theorem undirectedRealizationSwapGraph_adj {V : Type*} {d : V → ℕ}
    (x y :
      {G : SimpleGraph V // ∀ v, (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard = d v}) :
    (undirectedRealizationSwapGraph d).Adj x y ↔ IsUndirectedTwoSwap x.1 y.1 := .rfl

private lemma isUndirectedTwoSwap_map_sup {U W : Type*} (f : U ↪ W) (S₀ : SimpleGraph W)
    (hS₀ : ∀ u v : U, ¬ S₀.Adj (f u) (f v)) {H H' : SimpleGraph U}
    (hswap : IsUndirectedTwoSwap H H') :
    IsUndirectedTwoSwap (H.map f ⊔ S₀) (H'.map f ⊔ S₀) := by
  rcases hswap with ⟨a, b, c, d, hnodup, hab, hcd, hnac, hnbd, rfl⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
  rcases hnodup with ⟨⟨_, hac, _⟩, ⟨_, hbd⟩, _, _⟩
  have hac' : f a ≠ f c := f.injective.ne hac
  have hbd' : f b ≠ f d := f.injective.ne hbd
  have hsym2 : ∀ x y u v : U, s(f x, f y) = s(f u, f v) ↔ s(x, y) = s(u, v) :=
    fun x y u v ↦ by simp [f.injective.eq_iff]
  rw [isUndirectedTwoSwap_iff_exists_ne]
  refine ⟨f a, f b, f c, f d, hac', hbd',
    .inl (SimpleGraph.map_adj_apply.mpr hab), .inl (SimpleGraph.map_adj_apply.mpr hcd),
    fun h ↦ h.elim (fun hm ↦ hnac (SimpleGraph.map_adj_apply.mp hm)) (hS₀ a c),
    fun h ↦ h.elim (fun hm ↦ hnbd (SimpleGraph.map_adj_apply.mp hm)) (hS₀ b d), ?_⟩
  ext x y
  simp only [SimpleGraph.sup_adj, SimpleGraph.map_adj,
    undirectedTwoSwap_adj (H.map f ⊔ S₀) hac' hbd']
  constructor
  · rintro (⟨u', v', huv', rfl, rfl⟩ | hs₀)
    · rw [undirectedTwoSwap_adj H hac hbd] at huv'
      rcases huv' with ⟨huv, hne1, hne2⟩ | heq1 | heq2
      · exact .inl ⟨.inl ⟨u', v', huv, rfl, rfl⟩,
          mt (hsym2 u' v' a b).mp hne1, mt (hsym2 u' v' c d).mp hne2⟩
      · exact .inr (.inl ((hsym2 u' v' a c).mpr heq1))
      · exact .inr (.inr ((hsym2 u' v' b d).mpr heq2))
    · refine .inl ⟨.inr hs₀, fun hs ↦ ?_, fun hs ↦ ?_⟩
      · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hS₀ _ _ hs₀
      · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hS₀ _ _ hs₀
  · rintro (⟨(⟨u', v', huv, rfl, rfl⟩ | hs₀), hne1, hne2⟩ | heq1 | heq2)
    · exact .inl ⟨u', v', (undirectedTwoSwap_adj H hac hbd).mpr
        (.inl ⟨huv, mt (hsym2 u' v' a b).mpr hne1, mt (hsym2 u' v' c d).mpr hne2⟩), rfl, rfl⟩
    · exact .inr hs₀
    · rcases Sym2.eq_iff.mp heq1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl ⟨a, c, (undirectedTwoSwap_adj H hac hbd).mpr (.inr (.inl rfl)), rfl, rfl⟩
      · exact .inl ⟨c, a, (undirectedTwoSwap_adj H hac hbd).mpr (.inr (.inl Sym2.eq_swap)),
          rfl, rfl⟩
    · rcases Sym2.eq_iff.mp heq2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl ⟨b, d, (undirectedTwoSwap_adj H hac hbd).mpr (.inr (.inr rfl)), rfl, rfl⟩
      · exact .inl ⟨d, b, (undirectedTwoSwap_adj H hac hbd).mpr (.inr (.inr Sym2.eq_swap)),
          rfl, rfl⟩

private lemma isUndirectedTwoSwap_map {U W : Type*} (f : U ↪ W) {H H' : SimpleGraph U}
    (hswap : IsUndirectedTwoSwap H H') :
    IsUndirectedTwoSwap (H.map f) (H'.map f) := by
  have h := isUndirectedTwoSwap_map_sup f ⊥ (fun _ _ h0 ↦ h0) hswap
  rwa [sup_bot_eq, sup_bot_eq] at h

private lemma eq_of_ncard_neighborSet_eq_le_two {n : ℕ} (hn : n ≤ 2)
    {G₁ G₂ : SimpleGraph (Fin n)}
    (hdeg : ∀ v : Fin n, (G₁.neighborSet v).ncard = (G₂.neighborSet v).ncard) :
    G₁ = G₂ := by
  classical
  match n with
  | 0 => ext u; exact u.elim0
  | 1 => ext u w; rw [Subsingleton.elim u w]; simp
  | 2 =>
    have h01 : G₁.Adj 0 1 ↔ G₂.Adj 0 1 := by
      have hset : ∀ G : SimpleGraph (Fin 2),
          G.neighborSet 0 = if G.Adj 0 1 then ({1} : Set (Fin 2)) else ∅ := by
        intro G; ext x; fin_cases x <;> by_cases h : G.Adj 0 1 <;> simp [h]
      have hc := hdeg 0; rw [hset G₁, hset G₂] at hc
      by_cases h1 : G₁.Adj 0 1 <;> by_cases h2 : G₂.Adj 0 1 <;> simp [h1, h2] at hc ⊢
    ext u w; fin_cases u <;> fin_cases w <;> simp [h01, SimpleGraph.adj_comm]
  | n + 3 => omega

private def ryserSuccEmb {n : ℕ} (hn : 3 ≤ n) : Fin (n - 1) ↪ Fin n :=
  ⟨fun j ↦ ⟨j.1 + 1, by omega⟩, fun a b hab ↦ Fin.ext (by simpa using congrArg Fin.val hab)⟩

@[simp]
private lemma ryserSuccEmb_val {n : ℕ} (hn : 3 ≤ n) (j : Fin (n - 1)) :
    (ryserSuccEmb hn j).1 = j.1 + 1 := rfl

private lemma ryserSuccEmb_ne_zero {n : ℕ} (hn : 3 ≤ n) (j : Fin (n - 1)) :
    ryserSuccEmb hn j ≠ ⟨0, by omega⟩ := by
  intro h; have := congrArg Fin.val h; simp at this

private def prefixStarGraph {n : ℕ} (hn : 3 ≤ n) (k : ℕ) : SimpleGraph (Fin n) where
  Adj u w :=
    (u = ⟨0, by omega⟩ ∧ 1 ≤ w.1 ∧ w.1 ≤ k) ∨
    (w = ⟨0, by omega⟩ ∧ 1 ≤ u.1 ∧ u.1 ≤ k)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by rcases h with ⟨rfl, h1, _⟩ | ⟨rfl, h1, _⟩ <;> simp at h1⟩

private lemma map_ryserSuccEmb_sup_prefixStarGraph {n : ℕ} (hn : 3 ≤ n) {d : Fin n → ℕ}
    {G : SimpleGraph (Fin n)}
    (hN0 : G.neighborSet ⟨0, by omega⟩ = {v : Fin n | 1 ≤ v.1 ∧ v.1 ≤ d ⟨0, by omega⟩}) :
    (G.comap (ryserSuccEmb hn)).map (ryserSuccEmb hn) ⊔
      prefixStarGraph hn (d ⟨0, by omega⟩) = G := by
  let v₀ : Fin n := ⟨0, by omega⟩
  have h0_iff : ∀ w : Fin n,
      (((G.comap (ryserSuccEmb hn)).map (ryserSuccEmb hn) ⊔
        prefixStarGraph hn (d v₀)).Adj v₀ w ↔ G.Adj v₀ w) := by
    intro w
    have hiff0 : G.Adj v₀ w ↔ 1 ≤ w.1 ∧ w.1 ≤ d v₀ := by
      rw [← SimpleGraph.mem_neighborSet, hN0]; rfl
    rw [hiff0]
    simp only [SimpleGraph.sup_adj, SimpleGraph.map_adj, SimpleGraph.comap_adj, prefixStarGraph]
    constructor
    · rintro (⟨u', _, _, hu', _⟩ | ⟨_, hw⟩ | ⟨rfl, h1, _⟩)
      · exact (ryserSuccEmb_ne_zero hn u' hu').elim
      · exact hw
      · simp [v₀] at h1
    · exact fun hw ↦ .inr (.inl ⟨rfl, hw⟩)
  ext u w
  by_cases hu0 : u = v₀
  · subst hu0; exact h0_iff w
  · by_cases hw0 : w = v₀
    · subst hw0; rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm G]; exact h0_iff u
    · have hu1 : 1 ≤ u.1 := Nat.pos_of_ne_zero fun h0 ↦ hu0 (Fin.ext h0)
      have hw1 : 1 ≤ w.1 := Nat.pos_of_ne_zero fun h0 ↦ hw0 (Fin.ext h0)
      simp only [SimpleGraph.sup_adj, SimpleGraph.map_adj, SimpleGraph.comap_adj, prefixStarGraph]
      constructor
      · rintro (⟨_, _, huv, rfl, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩)
        exacts [huv, (hu0 h).elim, (hw0 h).elim]
      · intro huw
        refine .inl ⟨⟨u.1 - 1, by omega⟩, ⟨w.1 - 1, by omega⟩, ?_, ?_, ?_⟩
        · convert huw <;> ext <;> simp <;> omega
        · ext; simp; omega
        · ext; simp; omega

private lemma ncard_neighborSet_comap_ryserSuccEmb {n : ℕ} (hn : 3 ≤ n) {d : Fin n → ℕ}
    (hd_lt : d ⟨0, by omega⟩ < n) {G : SimpleGraph (Fin n)}
    (hG : ∀ v, (G.neighborSet v).ncard = d v)
    (hN0 : G.neighborSet ⟨0, by omega⟩ = {v : Fin n | 1 ≤ v.1 ∧ v.1 ≤ d ⟨0, by omega⟩})
    (j : Fin (n - 1)) :
    ((G.comap (ryserSuccEmb hn)).neighborSet j).ncard = undirectedHHReduced hn d hd_lt j := by
  have himg : ryserSuccEmb hn '' (G.comap (ryserSuccEmb hn)).neighborSet j =
      G.neighborSet (ryserSuccEmb hn j) \ {⟨0, by omega⟩} := by
    ext x
    simp only [Set.mem_image, SimpleGraph.mem_neighborSet, SimpleGraph.comap_adj,
      Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, hji, rfl⟩; exact ⟨hji, ryserSuccEmb_ne_zero hn i⟩
    · rintro ⟨hjx, hxv₀⟩
      have hx1 : 1 ≤ x.1 := Nat.pos_of_ne_zero fun h0 ↦ hxv₀ (Fin.ext h0)
      have heq : ryserSuccEmb hn ⟨x.1 - 1, by omega⟩ = x := by ext; simp; omega
      exact ⟨⟨x.1 - 1, by omega⟩, heq.symm ▸ hjx, heq⟩
  rw [← Set.ncard_image_of_injective _ (ryserSuccEmb hn).injective, himg,
    undirectedHHReduced_apply]
  have hv₀_mem : (⟨0, by omega⟩ : Fin n) ∈ G.neighborSet (ryserSuccEmb hn j) ↔
      j.1 < d ⟨0, by omega⟩ := by
    rw [SimpleGraph.mem_neighborSet, SimpleGraph.adj_comm, ← SimpleGraph.mem_neighborSet, hN0]
    simp only [Set.mem_ofPred_eq, ryserSuccEmb_val]; omega
  split_ifs with hjlt
  · have h_add := Set.ncard_sdiff_singleton_add_one (hv₀_mem.mpr hjlt)
    have hGj : (G.neighborSet (ryserSuccEmb hn j)).ncard = d ⟨j.1 + 1, by omega⟩ :=
      hG (ryserSuccEmb hn j)
    omega
  · rw [Set.sdiff_singleton_eq_self (fun h ↦ hjlt (hv₀_mem.mp h))]
    exact hG (ryserSuccEmb hn j)

private lemma exists_undirectedTwoSwap_chain_fin_raw :
    ∀ (s : ℕ) {N : ℕ} {d : Fin N → ℕ} {G₁ G₂ : SimpleGraph (Fin N)},
      (∀ v, (G₁.neighborSet v).ncard = d v) →
      (∀ v, (G₂.neighborSet v).ncard = d v) →
      ∑ v, d v = s →
      ∃ L : List (SimpleGraph (Fin N)),
        (G₁ :: L).IsChain IsUndirectedTwoSwap ∧
        (G₁ :: L).getLast (List.cons_ne_nil _ _) = G₂ := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro N d G₁ G₂ h₁ h₂ hs
    let S : Finset (Fin N) := univ.filter fun v ↦ 0 < d v
    let n : ℕ := #S
    let eS : Fin n ≃ S := (S.orderIsoOfFin rfl).toEquiv
    let τ : Equiv.Perm (Fin n) := Tuple.sortDesc fun i ↦ d (eS i).1
    let emb : Fin n ↪ Fin N :=
      ⟨fun i ↦ (eS (τ i)).1, fun a b hab ↦ τ.injective (eS.injective (Subtype.ext hab))⟩
    let d' : Fin n → ℕ := fun i ↦ d (emb i)
    have hd'_pos : ∀ i : Fin n, 0 < d' i := fun i ↦ (mem_filter.mp (eS (τ i)).2).2
    have hd'_anti : ∀ i j : Fin n, i ≤ j → d' j ≤ d' i := fun i j hij ↦
      Tuple.antitone_sortDesc (fun k ↦ d (eS k).1) hij
    have hrange_emb : ∀ v : Fin N, 0 < d v → ∃ i : Fin n, emb i = v := fun v hv ↦ by
      refine ⟨τ.symm (eS.symm ⟨v, mem_filter.mpr ⟨mem_univ v, hv⟩⟩), ?_⟩
      change (eS (τ (τ.symm (eS.symm _)))).1 = v; simp
    have hpos_of_adj : ∀ {G : SimpleGraph (Fin N)} {a b : Fin N},
        (∀ v, (G.neighborSet v).ncard = d v) → G.Adj a b → 0 < d a := by
      intro G a b hG hab; rw [← hG a]
      have hmem : b ∈ G.neighborSet a := hab
      have hle := Set.ncard_le_ncard (Set.singleton_subset_iff.mpr hmem)
      rw [Set.ncard_singleton] at hle; omega
    have hmap_comap : ∀ {G : SimpleGraph (Fin N)},
        (∀ v, (G.neighborSet v).ncard = d v) → (G.comap emb).map emb = G := by
      intro G hG; ext u w
      simp only [SimpleGraph.map_adj, SimpleGraph.comap_adj]
      constructor
      · rintro ⟨_, _, huv, rfl, rfl⟩; exact huv
      · intro huw
        obtain ⟨iu, rfl⟩ := hrange_emb u (hpos_of_adj hG huw)
        obtain ⟨iw, rfl⟩ := hrange_emb w (hpos_of_adj hG huw.symm)
        exact ⟨iu, iw, huw, rfl, rfl⟩
    have hdeg_comap : ∀ {G : SimpleGraph (Fin N)},
        (∀ v, (G.neighborSet v).ncard = d v) →
        ∀ i : Fin n, ((G.comap emb).neighborSet i).ncard = d' i := by
      intro G hG i
      have himg : emb '' (G.comap emb).neighborSet i = G.neighborSet (emb i) := by
        ext x; simp only [Set.mem_image, SimpleGraph.mem_neighborSet, SimpleGraph.comap_adj]
        constructor
        · rintro ⟨_, hij, rfl⟩; exact hij
        · intro hix
          obtain ⟨jx, rfl⟩ := hrange_emb x (hpos_of_adj hG hix.symm)
          exact ⟨jx, hix, rfl⟩
      rw [← Set.ncard_image_of_injective _ emb.injective, himg, hG (emb i)]
    let H₁ := G₁.comap emb
    let H₂ := G₂.comap emb
    have hH₁ : ∀ i, (H₁.neighborSet i).ncard = d' i := hdeg_comap h₁
    have hH₂ : ∀ i, (H₂.neighborSet i).ncard = d' i := hdeg_comap h₂
    by_cases hn2 : n ≤ 2
    · have hH_eq : H₁ = H₂ := eq_of_ncard_neighborSet_eq_le_two hn2 fun i ↦
        (hH₁ i).trans (hH₂ i).symm
      have hG_eq : G₁ = G₂ := by
        rw [← hmap_comap h₁, ← hmap_comap h₂]; exact congrArg (SimpleGraph.map emb) hH_eq
      subst hG_eq
      exact ⟨[], List.isChain_singleton G₁, rfl⟩
    · have hn3 : 3 ≤ n := by omega
      have shift_pref : ∀ (H : SimpleGraph (Fin n)), (∀ i, (H.neighborSet i).ncard = d' i) →
          d' ⟨0, by omega⟩ < n ∧ ∃ H' L, (H :: L).IsChain IsUndirectedTwoSwap ∧
            (H :: L).getLast (List.cons_ne_nil _ _) = H' ∧
            (∀ i, (H'.neighborSet i).ncard = d' i) ∧
            H'.neighborSet ⟨0, by omega⟩ = {v : Fin n | 1 ≤ v.1 ∧ v.1 ≤ d' ⟨0, by omega⟩} := by
        intro H hH
        obtain ⟨hd_lt, H', l, hl_ne, hl_head, hl_last, hl_chain, hH', hN0⟩ :=
          exists_isUndirectedTwoSwap_chain_prefix hn3 d' (hd'_pos _)
            (fun i j _ hij ↦ hd'_anti i j hij) (fun i _ ↦ hd'_pos i) H hH
        cases l with
        | nil => exact (hl_ne rfl).elim
        | cons x L =>
          simp only [List.head?_cons, Option.some.injEq] at hl_head; subst hl_head
          rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.some.injEq] at hl_last
          exact ⟨hd_lt, H', L, hl_chain, hl_last, hH', hN0⟩
      obtain ⟨hd_lt, H₁', L₁, hc₁, hl₁, hH₁', hN0₁⟩ := shift_pref H₁ hH₁
      obtain ⟨_, H₂', L₂, hc₂, hl₂, hH₂', hN0₂⟩ := shift_pref H₂ hH₂
      let d_red := undirectedHHReduced hn3 d' hd_lt
      have hsum_d' : ∑ i : Fin n, d' i = s := by
        have h1 : ∑ i : Fin n, d' i = ∑ i : Fin n, d (eS i).1 :=
          Equiv.sum_comp τ fun k ↦ d (eS k).1
        have h2 : ∑ i : Fin n, d (eS i).1 = ∑ x : S, d x.1 :=
          Equiv.sum_comp eS fun x : S ↦ d x.1
        have hS_eq : ∑ v ∈ S, d v = ∑ v : Fin N, d v :=
          Finset.sum_subset (filter_subset _ _) fun v _ hv ↦ by
            simp only [S, mem_filter, mem_univ, true_and] at hv; omega
        rw [h1, h2, Finset.sum_coe_sort S d, hS_eq, hs]
      have hsum_red_lt : ∑ j : Fin (n - 1), d_red j < s := by
        have hle1 : ∑ j : Fin (n - 1), d_red j ≤ ∑ j : Fin (n - 1), d' (ryserSuccEmb hn3 j) :=
          Finset.sum_le_sum fun j _ ↦ by
            have heq : ryserSuccEmb hn3 j = ⟨j.1 + 1, by omega⟩ := rfl
            rw [heq]; simp only [d_red, undirectedHHReduced_apply]; split_ifs <;> omega
        have hmap_sum : ∑ j : Fin (n - 1), d' (ryserSuccEmb hn3 j) =
            ∑ i ∈ univ.map (ryserSuccEmb hn3), d' i := (Finset.sum_map _ _ _).symm
        have h0_not : (⟨0, by omega⟩ : Fin n) ∉ univ.map (ryserSuccEmb hn3) := by
          simp only [mem_map, mem_univ, true_and, not_exists]
          exact fun j ↦ ryserSuccEmb_ne_zero hn3 j
        have hins := Finset.sum_le_sum_of_subset (f := d')
          (subset_univ (insert (⟨0, by omega⟩ : Fin n) (univ.map (ryserSuccEmb hn3))))
        rw [Finset.sum_insert h0_not, ← hmap_sum, hsum_d'] at hins
        have hd0_pos := hd'_pos ⟨0, by omega⟩; omega
      obtain ⟨L_mid, hc_mid, hl_mid⟩ := ih (∑ j, d_red j) hsum_red_lt
        (ncard_neighborSet_comap_ryserSuccEmb hn3 hd_lt hH₁' hN0₁)
        (ncard_neighborSet_comap_ryserSuccEmb hn3 hd_lt hH₂' hN0₂) rfl
      let star0 := prefixStarGraph hn3 (d' ⟨0, by omega⟩)
      have hstar_disj : ∀ u v : Fin (n - 1),
          ¬ star0.Adj (ryserSuccEmb hn3 u) (ryserSuccEmb hn3 v) := by
        rintro u v (⟨h, _⟩ | ⟨h, _⟩) <;> exact ryserSuccEmb_ne_zero hn3 _ h
      let lift0 : SimpleGraph (Fin (n - 1)) → SimpleGraph (Fin n) :=
        fun H ↦ H.map (ryserSuccEmb hn3) ⊔ star0
      obtain ⟨hc_lift, hl_lift⟩ := isChain_map_cons lift0
        (fun _ _ h ↦ isUndirectedTwoSwap_map_sup (ryserSuccEmb hn3) star0 hstar_disj h)
        hc_mid hl_mid
        (map_ryserSuccEmb_sup_prefixStarGraph hn3 hN0₁)
        (map_ryserSuccEmb_sup_prefixStarGraph hn3 hN0₂)
      obtain ⟨L₂_rev, hc₂_rev, hl₂_rev, _, _⟩ :=
        exists_reverse_isChain_of_symm (fun _ _ h ↦ h.symm) hc₂ hl₂
      obtain ⟨hc_12, hl_12⟩ := isChain_append_of_getLast hc₁ hl₁ hc_lift hl_lift
      obtain ⟨hc_all, hl_all⟩ := isChain_append_of_getLast hc_12 hl_12 hc₂_rev hl₂_rev
      obtain ⟨hc_out, hl_out⟩ := isChain_map_cons (SimpleGraph.map emb)
        (fun _ _ h ↦ isUndirectedTwoSwap_map emb h) hc_all hl_all
        (hmap_comap h₁) (hmap_comap h₂)
      exact ⟨_, hc_out, hl_out⟩

private lemma ncard_neighborSet_of_mem_isChain_isUndirectedTwoSwap {V : Type*} {d : V → ℕ}
    {G : SimpleGraph V} {L : List (SimpleGraph V)}
    (hG : ∀ v, (G.neighborSet v).ncard = d v)
    (hc : (G :: L).IsChain IsUndirectedTwoSwap) :
    ∀ H ∈ G :: L, ∀ v, (H.neighborSet v).ncard = d v := by
  induction L generalizing G with
  | nil => intro H hmem v; exact (List.mem_singleton.mp hmem ▸ hG) v
  | cons G₁ t ih =>
    rcases List.isChain_cons_cons.mp hc with ⟨hstep, hct⟩
    intro H hmem v
    rcases List.mem_cons.mp hmem with rfl | hmem_t
    · exact hG v
    · exact ih (fun w ↦ (hstep.ncard_neighborSet_eq w).trans (hG w)) hct H hmem_t v

/-- Ryser's undirected two-edge swap theorem: on any finite vertex type `V`, any two simple graphs
`G₁` and `G₂` realizing the same degree sequence `d : V → ℕ` can be transformed into one another
by a duplicate-free chain of undirected two-edge swaps through realizations of `d`. -/
theorem exists_undirectedTwoSwap_chain {V : Type*} [Finite V] {d : V → ℕ}
    {G₁ G₂ : SimpleGraph V}
    (h₁ : ∀ v, (G₁.neighborSet v).ncard = d v)
    (h₂ : ∀ v, (G₂.neighborSet v).ncard = d v) :
    ∃ L : List (SimpleGraph V),
      (G₁ :: L).IsChain IsUndirectedTwoSwap ∧
      (G₁ :: L).getLast (List.cons_ne_nil _ _) = G₂ ∧
      (G₁ :: L).Nodup ∧
      (∀ G ∈ G₁ :: L, ∀ v, (G.neighborSet v).ncard = d v) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let eV : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  have hdeg_eV : ∀ {G : SimpleGraph V}, (∀ v, (G.neighborSet v).ncard = d v) →
      ∀ i : Fin (Fintype.card V), ((G.comap eV).neighborSet i).ncard = (d ∘ eV) i := by
    intro G hG i
    have hset : (G.comap eV).neighborSet i = eV.symm '' G.neighborSet (eV i) := by
      ext j; simp only [SimpleGraph.mem_neighborSet, SimpleGraph.comap_adj, Set.mem_image]
      exact ⟨fun h ↦ ⟨eV j, h, eV.symm_apply_apply j⟩,
        fun ⟨w, hiw, hwj⟩ ↦ by simpa [← hwj] using hiw⟩
    rw [hset, Set.ncard_image_of_injective _ eV.symm.injective, hG (eV i)]; rfl
  have hmap_eV : ∀ G : SimpleGraph V, (G.comap eV).map eV.toEmbedding = G := by
    intro G; ext u w
    simp only [SimpleGraph.map_adj, Equiv.toEmbedding_apply, SimpleGraph.comap_adj]
    constructor
    · rintro ⟨_, _, huv, rfl, rfl⟩; exact huv
    · exact fun huw ↦ ⟨eV.symm u, eV.symm w, by simpa using huw, eV.apply_symm_apply u,
        eV.apply_symm_apply w⟩
  obtain ⟨L₀, hc₀, hl₀⟩ :=
    exists_undirectedTwoSwap_chain_fin_raw (∑ i, (d ∘ eV) i) (hdeg_eV h₁) (hdeg_eV h₂) rfl
  obtain ⟨hc₁, hl₁⟩ := isChain_map_cons (SimpleGraph.map eV.toEmbedding)
    (fun _ _ h ↦ isUndirectedTwoSwap_map eV.toEmbedding h) hc₀ hl₀ (hmap_eV G₁) (hmap_eV G₂)
  obtain ⟨L', hc', hl', hnodup', _, _⟩ := shortcut_isChain_nodup hc₁ hl₁
  exact ⟨L', hc', hl', hnodup', ncard_neighborSet_of_mem_isChain_isUndirectedTwoSwap h₁ hc'⟩

/-- Simple-path formulation of Ryser's theorem in `undirectedRealizationSwapGraph d`. -/
theorem exists_isPath_undirectedRealizationSwapGraph {V : Type*} [Finite V] {d : V → ℕ}
    {G₁ G₂ : SimpleGraph V}
    (h₁ : ∀ v, (G₁.neighborSet v).ncard = d v)
    (h₂ : ∀ v, (G₂.neighborSet v).ncard = d v) :
    ∃ p : (undirectedRealizationSwapGraph d).Walk
      ⟨G₁, fun v ↦ ⟨Set.toFinite _, h₁ v⟩⟩
      ⟨G₂, fun v ↦ ⟨Set.toFinite _, h₂ v⟩⟩, p.IsPath := by
  obtain ⟨L, hc, hl, hnodup, hmem⟩ := exists_undirectedTwoSwap_chain h₁ h₂
  obtain ⟨L_sub, hc_sub, hl_sub, hnodup_sub, _, _⟩ :=
    lift_chain_to_subtype
      (P := fun G : SimpleGraph V ↦
        ∀ v, (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard = d v)
      hc hl hnodup (fun v ↦ ⟨Set.toFinite _, h₁ v⟩) (fun v ↦ ⟨Set.toFinite _, h₂ v⟩)
      (fun G hG v ↦ ⟨Set.toFinite _, hmem G hG v⟩)
  obtain ⟨p, hsupp, _⟩ := exists_walk_of_isChain (G := undirectedRealizationSwapGraph d)
    hc_sub hl_sub
  exact ⟨p, SimpleGraph.Walk.IsPath.mk' (hsupp ▸ hnodup_sub)⟩

/-- On any finite vertex type, `undirectedRealizationSwapGraph d` is preconnected. -/
theorem preconnected_undirectedRealizationSwapGraph {V : Type*} [Finite V] (d : V → ℕ) :
    (undirectedRealizationSwapGraph d).Preconnected := by
  rintro ⟨G₁, h₁⟩ ⟨G₂, h₂⟩
  obtain ⟨p, _⟩ := exists_isPath_undirectedRealizationSwapGraph
    (fun v ↦ (h₁ v).2) (fun v ↦ (h₂ v).2)
  exact ⟨p⟩

/-- When `d : V → ℕ` is graphical on a finite vertex type `V`, `undirectedRealizationSwapGraph d`
is connected. -/
theorem connected_undirectedRealizationSwapGraph {V : Type*} [Finite V] {d : V → ℕ}
    (hd : SimpleGraph.IsGraphical d) :
    (undirectedRealizationSwapGraph d).Connected := by
  rw [SimpleGraph.connected_iff]
  rcases (SimpleGraph.isGraphical_def d).mp hd with ⟨G, hG⟩
  exact ⟨preconnected_undirectedRealizationSwapGraph d,
    ⟨⟨G, fun v ↦ ⟨Set.toFinite _, hG v⟩⟩⟩⟩

end RyserUndirectedConnectivity

/-! ### 4. Indispensability of Three-Edge Swaps and Intended-Domain Witnesses -/

section Witnesses

/-- The positively oriented directed `3`-cycle `0 → 1 → 2 → 0` on `Fin 3`. -/
def directedCycle3Pos : Digraph (Fin 3) where
  Adj u w := (u = 0 ∧ w = 1) ∨ (u = 1 ∧ w = 2) ∨ (u = 2 ∧ w = 0)

/-- Definitional unfolding of `directedCycle3Pos`. -/
lemma directedCycle3Pos_def :
    directedCycle3Pos =
      ⟨fun u w ↦ (u = 0 ∧ w = 1) ∨ (u = 1 ∧ w = 2) ∨ (u = 2 ∧ w = 0)⟩ := rfl

/-- Adjacency characterization for `directedCycle3Pos`. -/
@[simp, grind =]
theorem directedCycle3Pos_adj (u w : Fin 3) :
    directedCycle3Pos.Adj u w ↔ (u = 0 ∧ w = 1) ∨ (u = 1 ∧ w = 2) ∨ (u = 2 ∧ w = 0) := .rfl

/-- Decidable adjacency on `directedCycle3Pos`. -/
instance instDecidableRelDirectedCycle3PosAdj : DecidableRel directedCycle3Pos.Adj :=
  fun u w ↦ decidable_of_iff' _ (directedCycle3Pos_adj u w)

/-- The negatively oriented directed `3`-cycle `0 → 2 → 1 → 0` on `Fin 3`. -/
def directedCycle3Neg : Digraph (Fin 3) where
  Adj u w := (u = 0 ∧ w = 2) ∨ (u = 2 ∧ w = 1) ∨ (u = 1 ∧ w = 0)

/-- Definitional unfolding of `directedCycle3Neg`. -/
lemma directedCycle3Neg_def :
    directedCycle3Neg =
      ⟨fun u w ↦ (u = 0 ∧ w = 2) ∨ (u = 2 ∧ w = 1) ∨ (u = 1 ∧ w = 0)⟩ := rfl

/-- Adjacency characterization for `directedCycle3Neg`. -/
@[simp, grind =]
theorem directedCycle3Neg_adj (u w : Fin 3) :
    directedCycle3Neg.Adj u w ↔ (u = 0 ∧ w = 2) ∨ (u = 2 ∧ w = 1) ∨ (u = 1 ∧ w = 0) := .rfl

/-- Decidable adjacency on `directedCycle3Neg`. -/
instance instDecidableRelDirectedCycle3NegAdj : DecidableRel directedCycle3Neg.Adj :=
  fun u w ↦ decidable_of_iff' _ (directedCycle3Neg_adj u w)

/-- `directedCycle3Pos` realizes `(![1, 1, 1], ![1, 1, 1])` on `Fin 3`. -/
theorem isRealization_directedCycle3Pos :
    IsRealization directedCycle3Pos ![1, 1, 1] ![1, 1, 1] := by
  refine ⟨by intro v; revert v; decide, fun v ↦ ?_, fun v ↦ ?_⟩
  · rw [Digraph.outDegree_eq_card_filter]; revert v; decide
  · rw [Digraph.inDegree_eq_card_filter]; revert v; decide

/-- `directedCycle3Neg` realizes `(![1, 1, 1], ![1, 1, 1])` on `Fin 3`. -/
theorem isRealization_directedCycle3Neg :
    IsRealization directedCycle3Neg ![1, 1, 1] ![1, 1, 1] := by
  refine ⟨by intro v; revert v; decide, fun v ↦ ?_, fun v ↦ ?_⟩
  · rw [Digraph.outDegree_eq_card_filter]; revert v; decide
  · rw [Digraph.inDegree_eq_card_filter]; revert v; decide

/-- The two oppositely oriented directed `3`-cycles on `Fin 3` are distinct digraphs. -/
theorem directedCycle3Pos_ne_directedCycle3Neg :
    directedCycle3Pos ≠ directedCycle3Neg := by
  intro heq
  have hadj : directedCycle3Pos.Adj 0 1 := by simp
  rw [heq] at hadj
  simp at hadj

/-- Indispensability of three-edge swaps: `directedCycle3Pos` admits no directed two-edge swap
whatsoever, even though `(![1, 1, 1], ![1, 1, 1])` has a second distinct realization
`directedCycle3Neg`. -/
theorem not_exists_isTwoEdgeSwap_directedCycle3 :
    ¬ ∃ D' : Digraph (Fin 3), IsTwoEdgeSwap directedCycle3Pos D' := by
  have hfalse : ∀ u₁ u₂ w₁ w₂ : Fin 3,
      ¬ (u₁ ≠ u₂ ∧ w₁ ≠ w₂ ∧ u₁ ≠ w₁ ∧ u₂ ≠ w₂ ∧ u₁ ≠ w₂ ∧ u₂ ≠ w₁ ∧
        directedCycle3Pos.Adj u₁ w₁ ∧ directedCycle3Pos.Adj u₂ w₂) := by decide
  rintro ⟨_, u₁, u₂, w₁, w₂, hu12, hw12, hu1w1, hu2w2, hu1w2, hu2w1, ha11, ha22, _, _, _⟩
  exact hfalse u₁ u₂ w₁ w₂ ⟨hu12, hw12, hu1w1, hu2w2, hu1w2, hu2w1, ha11, ha22⟩

/-- A single directed three-edge swap transforms `directedCycle3Pos` (`0 → 1 → 2 → 0`) into
`directedCycle3Neg` (`0 → 2 → 1 → 0`). -/
theorem isThreeEdgeSwap_directedCycle3 :
    IsThreeEdgeSwap directedCycle3Pos directedCycle3Neg := by
  refine ⟨0, 1, 2, 1, 2, 0, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by simp, by simp, by simp, by simp, by simp, by simp, fun x y ↦ ?_⟩
  simp only [directedCycle3Pos_adj, directedCycle3Neg_adj]
  revert x y; decide

/-- Joint intended-domain non-vacuity witness on `Fin 4`: the normal-ordered asymmetric bi-degree
sequence `dOut = ![1, 1, 1, 2]`, `dIn = ![2, 1, 1, 1]` with positive total degree at every vertex
admits distinct realizations `D₁ ≠ D₂`, a connected Markov chain graph
`realizationSwapGraph dOut dIn`, and a positive-length duplicate-free swap chain within `2e`. -/
theorem swapChain_intended_domain_witness_fin4 :
    ∃ (dOut dIn : Fin 4 → ℕ) (D₁ D₂ : Digraph (Fin 4)),
      (∀ v, 0 < dOut v + dIn v) ∧
      IsNormalOrder dOut dIn ∧
      IsRealization D₁ dOut dIn ∧
      IsRealization D₂ dOut dIn ∧
      D₁ ≠ D₂ ∧
      (realizationSwapGraph dOut dIn).Connected ∧
      ∃ L : List (Digraph (Fin 4)),
        (D₁ :: L).IsChain IsDirectedEdgeSwap ∧
        (D₁ :: L).getLast (List.cons_ne_nil _ _) = D₂ ∧
        (D₁ :: L).Nodup ∧
        0 < L.length ∧
        L.length ≤ 2 * ∑ v, dOut v := by
  let dOut : Fin 4 → ℕ := ![1, 1, 1, 2]
  let dIn : Fin 4 → ℕ := ![2, 1, 1, 1]
  let D₁ : Digraph (Fin 4) :=
    ⟨fun u w ↦ (u = 0 ∧ w = 3) ∨ (u = 1 ∧ w = 0) ∨ (u = 2 ∧ w = 1) ∨
      (u = 3 ∧ (w = 0 ∨ w = 2))⟩
  let D₂ : Digraph (Fin 4) :=
    ⟨fun u w ↦ (u = 0 ∧ w = 1) ∨ (u = 1 ∧ w = 0) ∨ (u = 2 ∧ w = 3) ∨
      (u = 3 ∧ (w = 0 ∨ w = 2))⟩
  have hnorm : IsNormalOrder dOut dIn := by
    rw [isNormalOrder_iff_forall_lt]; intro u w; simp only [degOrderLe_iff]; revert u w; decide
  have h₁ : IsRealization D₁ dOut dIn := by
    refine ⟨by intro v; revert v; decide, fun v ↦ ?_, fun v ↦ ?_⟩
    · rw [Digraph.outDegree_eq_card_filter]; revert v; decide
    · rw [Digraph.inDegree_eq_card_filter]; revert v; decide
  have h₂ : IsRealization D₂ dOut dIn := by
    refine ⟨by intro v; revert v; decide, fun v ↦ ?_, fun v ↦ ?_⟩
    · rw [Digraph.outDegree_eq_card_filter]; revert v; decide
    · rw [Digraph.inDegree_eq_card_filter]; revert v; decide
  have hne : D₁ ≠ D₂ := by
    intro heq
    have hadj : D₁.Adj 0 3 := by simp [D₁]
    rw [heq] at hadj
    simp [D₂] at hadj
  obtain ⟨L, hc, hl, hnodup, _, hlen⟩ := exists_directedEdgeSwap_chain_le_two_mul_sum h₁ h₂
  have hpos : 0 < L.length := by
    cases L with
    | nil =>
      simp only [List.getLast_singleton] at hl
      exact (hne hl).elim
    | cons _ _ => exact Nat.succ_pos _
  exact ⟨dOut, dIn, D₁, D₂, by decide, hnorm, h₁, h₂, hne,
    connected_realizationSwapGraph ⟨D₁, h₁⟩, L, hc, hl, hnodup, hpos, hlen⟩

/-- Concrete undirected swap-graph non-vacuity witness on `Fin 4`: the graphical sequence
`![1, 2, 2, 1]` admits distinct path realizations `G₁ ≠ G₂`, a connected undirected realization
swap graph, and a positive-length duplicate-free chain of undirected two-edge swaps. -/
theorem undirectedSwapChain_witness_fin4 :
    let d : Fin 4 → ℕ := ![1, 2, 2, 1]
    ∃ G₁ G₂ : SimpleGraph (Fin 4),
      (∀ v, (G₁.neighborSet v).ncard = d v) ∧
      (∀ v, (G₂.neighborSet v).ncard = d v) ∧
      G₁ ≠ G₂ ∧
      (undirectedRealizationSwapGraph d).Connected ∧
      ∃ L : List (SimpleGraph (Fin 4)),
        (G₁ :: L).IsChain IsUndirectedTwoSwap ∧
        (G₁ :: L).getLast (List.cons_ne_nil _ _) = G₂ ∧
        (G₁ :: L).Nodup ∧
        0 < L.length := by
  intro d
  let G₁ : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet {s(0, 2), s(2, 1), s(1, 3)}
  let G₂ : SimpleGraph (Fin 4) := undirectedTwoSwap G₁ 0 2 1 3
  have hswap : IsUndirectedTwoSwap G₁ G₂ := by
    rw [isUndirectedTwoSwap_iff_exists_ne]
    exact ⟨0, 2, 1, 3, by decide, by decide, by simp [G₁], by simp [G₁], by simp [G₁],
      by simp [G₁], rfl⟩
  have h₁ : ∀ v : Fin 4, (G₁.neighborSet v).ncard = d v := by
    classical
    intro v
    rw [G₁.ncard_neighborSet, ← G₁.card_neighborFinset_eq_degree]
    fin_cases v
    · have hS : G₁.neighborFinset 0 = {2} := by
        ext w; fin_cases w <;> simp [G₁, SimpleGraph.mem_neighborFinset]
      simp [hS, d]
    · have hS : G₁.neighborFinset 1 = {2, 3} := by
        ext w; fin_cases w <;> simp [G₁, SimpleGraph.mem_neighborFinset]
      simp [hS, d]
    · have hS : G₁.neighborFinset 2 = {0, 1} := by
        ext w; fin_cases w <;> simp [G₁, SimpleGraph.mem_neighborFinset]
      simp [hS, d]
    · have hS : G₁.neighborFinset 3 = {1} := by
        ext w; fin_cases w <;> simp [G₁, SimpleGraph.mem_neighborFinset]
      simp [hS, d]
  have h₂ : ∀ v : Fin 4, (G₂.neighborSet v).ncard = d v := fun v ↦
    (hswap.ncard_neighborSet_eq v).trans (h₁ v)
  have hne : G₁ ≠ G₂ := fun heq ↦ not_isUndirectedTwoSwap_self G₁ (heq ▸ hswap)
  obtain ⟨L, hc, hl, hnodup, _⟩ := exists_undirectedTwoSwap_chain h₁ h₂
  have hpos : 0 < L.length := by
    cases L with
    | nil =>
      simp only [List.getLast_singleton] at hl
      exact (hne hl).elim
    | cons _ _ => exact Nat.succ_pos _
  exact ⟨G₁, G₂, h₁, h₂, hne,
    connected_undirectedRealizationSwapGraph ((SimpleGraph.isGraphical_def d).mpr ⟨G₁, h₁⟩),
    L, hc, hl, hnodup, hpos⟩

end Witnesses

end Papers.arxiv_0905_4913
