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

public import Papers.arxiv_0902_3485.MaxLeaf
public import Papers.arxiv_0902_3485.Model
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith

/-!
# Good Vertices, Primitive-Path Decomposition, and Leaf Bound (Definition 3 & Lemma 4)

This module formalizes Definition 3 (`goodVertices`), the primitive-path decomposition of
`G - A` (`A = deg3Vertices G`), and **Lemma 4** (`\label{lem:leaves}`, `main.tex:667-710`) from
Section 4 of Arthur, Motwani, Sharma, and Xu, *"Pricing strategies for viral marketing on Social
Networks"* (`arXiv:0902.3485`).

## Main definitions

* `Papers.arxiv_0902_3485.goodVertices`: vertices of degree at least `3` together with all of
  their neighbors (Definition 3, `main.tex:569-572`).

## Main results

* `Papers.arxiv_0902_3485.maxLeafNum_ge_good_div_25_add_one`:
  `(goodVertices G).card + 25 ≤ 25 * maxLeafNum G` (`M ≥ g / 25 + 1`).
* `Papers.arxiv_0902_3485.twoApproxMaxLeaf_leaves_ge`: **Lemma 4**:
  every `2`-approximate max-leaf spanning tree `T` of a connected graph `G` (`|V| ≥ 2`) has at
  least `max (g / 50 + 0.5) 2` leaves.
* `Papers.arxiv_0902_3485.exists_twoApproxMaxLeaf`: every finite connected graph admits a
  `2`-approximate maximum-leaf spanning tree.
* `Papers.arxiv_0902_3485.exists_primitivePath_decomp`: decomposition of `V \ (A ∪ {s})` into
  `IsPathSegment G {s}`s (at most `(g - n₃) + 1` when `A ≠ ∅`, and at most `2` when `A = ∅`),
  used directly in Lemma 6 (`lem:optbound`).
-/

public section

namespace Papers.arxiv_0902_3485

open SimpleGraph

universe u

/-! ### Definition 3: Good Vertices -/

/-- **Definition 3** (`main.tex:569-572`): the *good* vertices of `G` are the vertices of degree
at least `3` together with all of their neighbors. -/
@[expose] def goodVertices {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset V :=
  Finset.univ.filter fun v ↦ 3 ≤ G.degree v ∨ ∃ u, G.Adj u v ∧ 3 ≤ G.degree u

theorem mem_goodVertices {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} : v ∈ goodVertices G ↔ 3 ≤ G.degree v ∨ ∃ u, G.Adj u v ∧ 3 ≤ G.degree u := by
  simp [goodVertices]

theorem deg3Vertices_subset_goodVertices {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : deg3Vertices G ⊆ goodVertices G := fun _ hv ↦
  mem_goodVertices.mpr (Or.inl (mem_deg3Vertices.mp hv))

theorem goodVertices_eq_empty_of_deg3Vertices_eq_empty {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : deg3Vertices G = ∅) : goodVertices G = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem] at h ⊢
  intro v hv
  rcases mem_goodVertices.mp hv with hv3 | ⟨u, -, hu3⟩
  · exact h v (mem_deg3Vertices.mpr hv3)
  · exact h u (mem_deg3Vertices.mpr hu3)

/-! ### Hamiltonian Paths in Connected Graphs of Maximum Degree `≤ 2` -/

private lemma walk_support_isChain {W : Type u} {K : SimpleGraph W} :
    ∀ {a b : W} (p : K.Walk a b), p.support.IsChain K.Adj
  | _, _, .nil => by simp
  | _, _, .cons h q => by
    rw [Walk.support_cons]
    have hq := walk_support_isChain q
    cases q with
    | nil => simp [h]
    | cons h' r =>
      rw [Walk.support_cons] at hq ⊢
      exact List.isChain_cons_cons.mpr ⟨h, hq⟩

private lemma isChain_getElem {V : Type u} {R : V → V → Prop} {ps : List V}
    (hch : ps.IsChain R) {i : ℕ} (hi : i + 1 < ps.length) : R ps[i] ps[i + 1] := by
  exact List.isChain_iff_getElem.mp hch i hi

private lemma isChain_append_left {V : Type u} {R : V → V → Prop} {l₁ l₂ : List V}
    (h : (l₁ ++ l₂).IsChain R) : l₁.IsChain R := by
  rw [List.isChain_iff_getElem] at h ⊢
  intro i hi
  have h1 := h i (by simp; omega)
  simpa [List.getElem_append_left hi, List.getElem_append_left (Nat.lt_of_succ_lt hi)] using h1

private lemma isChain_append_right {V : Type u} {R : V → V → Prop} {l₁ l₂ : List V}
    (h : (l₁ ++ l₂).IsChain R) : l₂.IsChain R := by
  rw [List.isChain_iff_getElem] at h ⊢
  intro i hi
  have h1 := h (l₁.length + i) (by simp; omega)
  have hlt1 : l₁.length ≤ l₁.length + i := Nat.le_add_right _ _
  have hlt2 : l₁.length ≤ l₁.length + i + 1 := by omega
  have hstep : l₁.length + i + 1 - l₁.length = i + 1 := by omega
  simpa [List.getElem_append_right hlt1, List.getElem_append_right hlt2, hstep] using h1

/-- Interior vertices of a degree-`≤ 2` chain `ps` have both of their `G`-neighbors inside `ps`. -/
private lemma primitivePath_interior_not_adj_deg3 {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ps : List V} (hnodup : ps.Nodup) (hch : ps.IsChain G.Adj)
    (hdeg : ∀ x ∈ ps, G.degree x ≤ 2) {i : ℕ} (hi0 : 0 < i) (hi1 : i + 1 < ps.length) :
    ∀ a : V, a ∉ ps → ¬G.Adj a ps[i] := by
  classical
  intro a hanot hadj
  have hprev : G.Adj ps[i] ps[i - 1] := by
    have h := isChain_getElem hch (i := i - 1) (by omega)
    have h' : ps[i - 1 + 1]'(by omega) = ps[i] := by congr 1; omega
    rw [h'] at h; exact h.symm
  have hnext : G.Adj ps[i] ps[i + 1] := isChain_getElem hch hi1
  have hne_pn : ps[i - 1] ≠ ps[i + 1] := by
    intro heq
    have := (List.Nodup.getElem_inj_iff hnodup).mp heq
    omega
  have hne_ap : a ≠ ps[i - 1] := fun h ↦ hanot (h ▸ List.getElem_mem (by omega))
  have hne_an : a ≠ ps[i + 1] := fun h ↦ hanot (h ▸ List.getElem_mem hi1)
  have hsub : ({a, ps[i - 1], ps[i + 1]} : Finset V) ⊆ G.neighborFinset ps[i] := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [SimpleGraph.mem_neighborFinset]
    rcases hz with rfl | rfl | rfl
    · exact hadj.symm
    · exact hprev
    · exact hnext
  have h3 : 3 ≤ G.degree ps[i] := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hc : ({a, ps[i - 1], ps[i + 1]} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne_ap, hne_an]), Finset.card_pair hne_pn]
    exact hc ▸ Finset.card_le_card hsub
  have := hdeg ps[i] (List.getElem_mem (by omega)); omega

/-- Every finite connected graph with maximum degree at most `2` has a Hamiltonian path covering
all vertices. -/
private lemma exists_hamiltonian_path_of_deg_le_two {W : Type u} [Fintype W] (K : SimpleGraph W)
    [DecidableRel K.Adj] (hconn : K.Connected) (hdeg : ∀ x : W, K.degree x ≤ 2) :
    ∃ ps : List W, ps ≠ [] ∧ ps.Nodup ∧ ps.IsChain K.Adj ∧ ∀ x : W, x ∈ ps := by
  classical
  obtain ⟨w₀⟩ := hconn.nonempty
  let P : ℕ → Prop := fun k ↦ ∃ u v : W, ∃ p : K.Walk u v, p.IsPath ∧ p.length = k
  have hP0 : P 0 := ⟨w₀, w₀, .nil, Walk.IsPath.nil, rfl⟩
  let m := Nat.findGreatest P (Fintype.card W)
  have hPm : P m := Nat.findGreatest_spec (Nat.zero_le _) hP0
  obtain ⟨u, v, p, hp, hplen⟩ := hPm
  have hmax : ∀ (a b : W) (q : K.Walk a b), q.IsPath → q.length ≤ p.length := fun a b q hq ↦ by
    have hqle : q.length ≤ Fintype.card W := by
      have h1 : q.support.length ≤ Fintype.card W := by
        simpa [List.toFinset_card_of_nodup hq.support_nodup] using
          Finset.card_le_univ q.support.toFinset
      rw [Walk.length_support] at h1; omega
    rw [hplen]
    exact Nat.le_findGreatest hqle ⟨a, b, q, hq, rfl⟩
  let S : Finset W := p.support.toFinset
  have hS_univ : S = Finset.univ := by
    by_contra hproper
    have hSne : S.Nonempty := ⟨u, List.mem_toFinset.mpr (Walk.start_mem_support p)⟩
    obtain ⟨e, heK, x, hxS, y, hynotS, heq⟩ := SimpleGraph.exists_isOutgoingEdge hconn hSne hproper
    have hxy : K.Adj x y := K.mem_edgeSet.mp (heq ▸ heK)
    have hx_supp : x ∈ p.support := List.mem_toFinset.mp hxS
    have hy_not_supp : y ∉ p.support := fun hm ↦ hynotS (List.mem_toFinset.mpr hm)
    by_cases hxu : x = u
    · subst hxu
      have hp' : (p.cons hxy.symm).IsPath := hp.cons hy_not_supp
      have hle := hmax y v (p.cons hxy.symm) hp'
      simp only [Walk.length_cons] at hle; omega
    by_cases hxv : x = v
    · subst hxv
      have hp' : (p.concat hxy).IsPath := hp.concat hy_not_supp hxy
      have hle := hmax u y (p.concat hxy) hp'
      simp only [Walk.length_concat] at hle; omega
    obtain ⟨idx, hidx_lt, rfl⟩ := List.getElem_of_mem hx_supp
    have h0 : 0 < idx := by
      refine Nat.pos_of_ne_zero fun hz ↦ hxu ?_
      subst hz
      have := Walk.head_support p
      rwa [List.head_eq_getElem] at this
    have h1 : idx + 1 < p.support.length := by
      have hne_last : idx ≠ p.support.length - 1 := by
        intro hl; apply hxv
        have hlast := Walk.getLast_support p
        rw [List.getLast_eq_getElem] at hlast
        exact (show p.support[idx] = p.support[p.support.length - 1]'(by omega) by
          congr 1).trans hlast
      omega
    exact primitivePath_interior_not_adj_deg3 K hp.support_nodup (walk_support_isChain p)
      (fun z _ ↦ hdeg z) h0 h1 y hy_not_supp hxy.symm
  refine ⟨p.support, Walk.support_ne_nil p, hp.support_nodup, walk_support_isChain p, fun x ↦ ?_⟩
  have : x ∈ S := hS_univ.symm ▸ Finset.mem_univ x
  exact List.mem_toFinset.mp this

/-! ### Lemma 4: Good-Vertex Lower Bound on Maximum-Leaf Spanning Trees -/

section GoodVertexLeafBound

variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Auxiliary primitive-path data for a connected component of `G - deg3Vertices G` when
`deg3Vertices G` is nonempty. -/
private structure CompPathData [DecidableEq V] (A : Finset V) (S : Finset V) where
  ps : List V
  hne : ps ≠ []
  hnodup : ps.Nodup
  hch : ps.IsChain G.Adj
  hfin : ps.toFinset = S
  a₁ : V
  ha₁A : a₁ ∈ A
  ha₁_adj : G.Adj a₁ (ps[0]'(List.length_pos_of_ne_nil hne))

private lemma exists_compPathData [DecidableEq V] (hconn : G.Connected) {A : Finset V}
    (hA : A = deg3Vertices G) (hAne : A.Nonempty)
    (c : (G.induce {v : V | v ∉ A}).ConnectedComponent)
    (S : Finset V)
    (hS : ∀ v : V, v ∈ S ↔
      ∃ h : v ∉ A, (G.induce {v : V | v ∉ A}).connectedComponentMk ⟨v, h⟩ = c) :
    Nonempty (CompPathData G A S) := by
  classical
  let H := G.induce {v : V | v ∉ A}
  obtain ⟨⟨x₀, hx₀⟩, hc_eq⟩ := c.exists_rep
  have hSne : S.Nonempty := ⟨x₀, (hS x₀).mpr ⟨hx₀, hc_eq⟩⟩
  -- Induced subgraph on the component `c`.
  let Wc := {v : V // v ∈ S}
  let Kc : SimpleGraph Wc := G.induce (S : Set V)
  have hKc_conn : Kc.Connected := by
    have : Nonempty Wc := ⟨⟨x₀, (hS x₀).mpr ⟨hx₀, hc_eq⟩⟩⟩
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨hxnot, hxc⟩ := (hS x.1).mp x.2
    obtain ⟨hynot, hyc⟩ := (hS y.1).mp y.2
    have hreachH : H.Reachable ⟨x.1, hxnot⟩ ⟨y.1, hynot⟩ :=
      ConnectedComponent.exact (hxc.trans hyc.symm)
    obtain ⟨p⟩ := hreachH
    have hwalk : ∀ {p₁ p₂ : {v : V // v ∉ A}} (q : H.Walk p₁ p₂),
        H.connectedComponentMk p₁ = c →
        ∀ (h1 : p₁.1 ∈ S) (h2 : p₂.1 ∈ S), Kc.Reachable ⟨p₁.1, h1⟩ ⟨p₂.1, h2⟩ := by
      intro p₁ p₂ q
      induction q with
      | nil => intro _ h1 h2; exact SimpleGraph.Reachable.refl _
      | @cons z₁ z₂ z₃ h12 r ihr =>
        intro hz1 h1 h3
        have hz2c : H.connectedComponentMk z₂ = c :=
          (ConnectedComponent.sound h12.reachable).symm.trans hz1
        have hz2S : z₂.1 ∈ S := (hS z₂.1).mpr ⟨z₂.2, hz2c⟩
        have hstep : Kc.Adj ⟨z₁.1, h1⟩ ⟨z₂.1, hz2S⟩ := h12
        exact hstep.reachable.trans (ihr hz2c hz2S h3)
    exact hwalk p hxc x.2 y.2
  have hKc_deg : ∀ x : Wc, Kc.degree x ≤ 2 := fun x ↦ by
    have hxnotA : x.1 ∉ A := ((hS x.1).mp x.2).1
    have hdxG : G.degree x.1 ≤ 2 := by
      rw [hA, mem_deg3Vertices] at hxnotA; omega
    have hle : Kc.degree x ≤ G.degree x.1 := by
      simp only [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_le_card_of_injOn Subtype.val
        (fun y hy ↦ (SimpleGraph.mem_neighborFinset G x.1 y.1).mpr
          ((SimpleGraph.mem_neighborFinset Kc x y).mp hy))
        (fun _ _ _ _ h ↦ Subtype.ext h)
    omega
  obtain ⟨psW, hneW, hndW, hchW, hcovW⟩ := exists_hamiltonian_path_of_deg_le_two Kc hKc_conn hKc_deg
  let ps₀ : List V := psW.map Subtype.val
  have hne₀ : ps₀ ≠ [] := mt List.map_eq_nil_iff.mp hneW
  have hnd₀ : ps₀.Nodup := hndW.map Subtype.val_injective
  have hch₀ : ps₀.IsChain G.Adj := by
    rw [List.isChain_iff_getElem] at hchW ⊢
    intro i hi
    simp only [ps₀, List.length_map] at hi
    simpa [ps₀, Kc] using hchW i hi
  have hfin₀ : ps₀.toFinset = S := by
    ext v
    simp only [List.mem_toFinset, ps₀, List.mem_map]
    exact ⟨fun ⟨x, _, hx⟩ ↦ hx ▸ x.2, fun hv ↦ ⟨⟨v, hv⟩, hcovW ⟨v, hv⟩, rfl⟩⟩
  -- Since `A` is nonempty and `G` is connected, `S` has an edge to `A`.
  have hSproper : S ≠ Finset.univ := by
    intro heq
    obtain ⟨a, ha⟩ := hAne
    have haS : a ∈ S := heq.symm ▸ Finset.mem_univ a
    exact ((hS a).mp haS).1 ha
  obtain ⟨e, heG, v₀, hv₀S, a₀, ha₀notS, heq⟩ :=
    SimpleGraph.exists_isOutgoingEdge hconn hSne hSproper
  have hv₀a₀ : G.Adj v₀ a₀ := G.mem_edgeSet.mp (heq ▸ heG)
  have ha₀A : a₀ ∈ A := by
    by_contra ha₀notA
    obtain ⟨hv₀notA, hv₀c⟩ := (hS v₀).mp hv₀S
    have hadjH : H.Adj ⟨v₀, hv₀notA⟩ ⟨a₀, ha₀notA⟩ := hv₀a₀
    have ha₀c : H.connectedComponentMk ⟨a₀, ha₀notA⟩ = c :=
      (ConnectedComponent.sound hadjH.reachable).symm.trans hv₀c
    exact ha₀notS ((hS a₀).mpr ⟨ha₀notA, ha₀c⟩)
  -- `v₀` must be either `ps₀[0]` or `ps₀[ps₀.length - 1]`.
  have hv₀_mem : v₀ ∈ ps₀ := List.mem_toFinset.mp (hfin₀.symm ▸ hv₀S)
  obtain ⟨idx, hidx_lt, hv₀_eq⟩ := List.getElem_of_mem hv₀_mem
  have hdeg₀ : ∀ x ∈ ps₀, G.degree x ≤ 2 := fun x hx ↦ by
    have hxS : x ∈ S := hfin₀ ▸ List.mem_toFinset.mpr hx
    have hxnotA : x ∉ A := ((hS x).mp hxS).1
    rw [hA, mem_deg3Vertices] at hxnotA; omega
  have ha₀_not_ps₀ : a₀ ∉ ps₀ := fun hm ↦ ha₀notS (hfin₀ ▸ List.mem_toFinset.mpr hm)
  have hend : idx = 0 ∨ idx = ps₀.length - 1 := by
    by_contra hmid
    push Not at hmid
    have h0 : 0 < idx := Nat.pos_of_ne_zero hmid.1
    have h1 : idx + 1 < ps₀.length := by omega
    exact primitivePath_interior_not_adj_deg3 G hnd₀ hch₀ hdeg₀ h0 h1 a₀ ha₀_not_ps₀
      (hv₀_eq.symm ▸ hv₀a₀.symm)
  rcases hend with rfl | hlast
  · exact ⟨⟨ps₀, hne₀, hnd₀, hch₀, hfin₀, a₀, ha₀A, hv₀_eq.symm ▸ hv₀a₀.symm⟩⟩
  · have hneR : ps₀.reverse ≠ [] := by simpa using hne₀
    have hchR : ps₀.reverse.IsChain G.Adj := by
      rw [List.isChain_iff_getElem]
      intro i hi
      simp only [List.length_reverse] at hi
      rw [List.getElem_reverse, List.getElem_reverse]
      have h := isChain_getElem hch₀ (i := ps₀.length - 1 - (i + 1)) (by omega)
      have h' : ps₀[ps₀.length - 1 - (i + 1) + 1]'(by omega) =
          ps₀[ps₀.length - 1 - i]'(by omega) := by congr 1; omega
      rw [h'] at h; exact h.symm
    have hheadR : ps₀.reverse[0]'(List.length_pos_of_ne_nil hneR) = v₀ := by
      rw [List.getElem_reverse]; simpa [hlast] using hv₀_eq
    exact ⟨⟨ps₀.reverse, hneR, List.nodup_reverse.mpr hnd₀, hchR, by simpa using hfin₀,
      a₀, ha₀A, hheadR ▸ hv₀a₀.symm⟩⟩

omit [Fintype V] [DecidableRel G.Adj] in
/-- First `k` consecutive edges along a primitive-path component `d.ps`. -/
private lemma pathPrefixEdges_props [DecidableEq V] {A Sc : Finset V}
    (d : CompPathData G A Sc) (hSc_disj_A : Disjoint Sc A) (k : ℕ) (hk : k < d.ps.length) :
    let PE : Finset (Sym2 V) := (Finset.range k).attach.image fun j ↦
      s(d.ps[j.1]'(by have := Finset.mem_range.mp j.2; omega),
        d.ps[j.1 + 1]'(by have := Finset.mem_range.mp j.2; omega))
    PE.card = k ∧
    (∀ e ∈ PE, e ∈ G.edgeSet ∧ ∃ x ∈ Sc, x ∈ e ∧ ∀ y ∈ e, y ∈ Sc ∨ y ∈ A) ∧
    (∀ i (hi : i ≤ k), (SimpleGraph.fromEdgeSet (PE : Set (Sym2 V))).Reachable
      (d.ps[i]'(by omega)) (d.ps[0]'(List.length_pos_of_ne_nil d.hne))) ∧
    (∀ e ∈ PE, ∀ a ∈ A, a ∉ e) ∧
    (∀ j (hj : j ≤ k), (PE.filter fun e ↦ d.ps[j]'(by omega) ∈ e).card =
      (if 0 < j then 1 else 0) + (if j < k then 1 else 0)) ∧
    (∀ j (hj : k < j) (hjlt : j < d.ps.length), (PE.filter fun e ↦ d.ps[j] ∈ e).card = 0) := by
  classical
  intro PE
  have hmem_S : ∀ i (hi : i < d.ps.length), d.ps[i] ∈ Sc := fun i hi ↦
    (Finset.ext_iff.mp d.hfin _).mp (List.mem_toFinset.mpr (List.getElem_mem hi))
  have hnot_A : ∀ i (hi : i < d.ps.length), d.ps[i] ∉ A := fun i hi ↦
    Finset.disjoint_left.mp hSc_disj_A (hmem_S i hi)
  have hpe_inj : Set.InjOn
      (fun j : {x // x ∈ Finset.range k} ↦
        s(d.ps[j.1]'(by have := Finset.mem_range.mp j.2; omega),
          d.ps[j.1 + 1]'(by have := Finset.mem_range.mp j.2; omega)))
      (Finset.range k).attach := by
    intro j₁ _ j₂ _ heq
    have h1 := Finset.mem_range.mp j₁.2
    have h2 := Finset.mem_range.mp j₂.2
    rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨ha, hb⟩
    · exact Subtype.ext ((List.Nodup.getElem_inj_iff d.hnodup).mp ha)
    · have h1' := (List.Nodup.getElem_inj_iff d.hnodup).mp ha
      have h2' := (List.Nodup.getElem_inj_iff d.hnodup).mp hb
      omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hpe_inj, Finset.card_attach, Finset.card_range]
  · intro e he
    obtain ⟨⟨j, hj⟩, -, rfl⟩ := Finset.mem_image.mp he
    have hjlt := Finset.mem_range.mp hj
    dsimp only
    refine ⟨isChain_getElem d.hch (by omega), d.ps[j], hmem_S j (by omega), by simp, ?_⟩
    intro y hy; simp only [Sym2.mem_iff] at hy
    rcases hy with rfl | rfl
    · exact Or.inl (hmem_S j (by omega))
    · exact Or.inl (hmem_S (j + 1) (by omega))
  · intro i hi
    induction i with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ i ihi =>
      have hstep : (SimpleGraph.fromEdgeSet (PE : Set (Sym2 V))).Adj
          (d.ps[i + 1]'(by omega)) (d.ps[i]'(by omega)) := by
        rw [SimpleGraph.fromEdgeSet_adj]
        refine ⟨?_, fun h ↦ by have := (List.Nodup.getElem_inj_iff d.hnodup).mp h; omega⟩
        rw [Finset.mem_coe, Sym2.eq_swap]
        exact Finset.mem_image.mpr
          ⟨⟨i, Finset.mem_range.mpr (by omega)⟩, Finset.mem_attach _ _, rfl⟩
      exact hstep.reachable.trans (ihi (by omega))
  · intro e he a haA hae
    obtain ⟨⟨j, hj⟩, -, rfl⟩ := Finset.mem_image.mp he
    have hjlt := Finset.mem_range.mp hj
    simp only [Sym2.mem_iff] at hae
    rcases hae with rfl | rfl
    · exact hnot_A j (by omega) haA
    · exact hnot_A (j + 1) (by omega) haA
  · intro j hj
    have hflt : PE.filter (fun e ↦ d.ps[j]'(by omega) ∈ e) =
        ((Finset.range k).filter fun r ↦ r = j ∨ r + 1 = j).attach.image
          fun r ↦ s(d.ps[r.1]'(by have := Finset.mem_range.mp (Finset.mem_filter.mp r.2).1; omega),
            d.ps[r.1 + 1]'(by
              have := Finset.mem_range.mp (Finset.mem_filter.mp r.2).1; omega)) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_attach, true_and, PE,
        Subtype.exists]
      constructor
      · rintro ⟨⟨r, hr, rfl⟩, hmem⟩
        have hrlt := Finset.mem_range.mp hr
        simp only [Sym2.mem_iff] at hmem
        rcases hmem with h1 | h1
        · exact ⟨r, ⟨hr, Or.inl ((List.Nodup.getElem_inj_iff d.hnodup).mp h1).symm⟩, rfl⟩
        · exact ⟨r, ⟨hr, Or.inr ((List.Nodup.getElem_inj_iff d.hnodup).mp h1).symm⟩, rfl⟩
      · rintro ⟨r, ⟨hr, rfl | h1⟩, rfl⟩
        · exact ⟨⟨r, hr, rfl⟩, by simp⟩
        · exact ⟨⟨r, hr, rfl⟩, by simp [h1]⟩
    rw [hflt, Finset.card_image_of_injOn (fun r₁ _ r₂ _ heq ↦ by
        have h1 := Finset.mem_range.mp (Finset.mem_filter.mp r₁.2).1
        have h2 := Finset.mem_range.mp (Finset.mem_filter.mp r₂.2).1
        rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨ha, hb⟩
        · exact Subtype.ext ((List.Nodup.getElem_inj_iff d.hnodup).mp ha)
        · have := (List.Nodup.getElem_inj_iff d.hnodup).mp ha
          have := (List.Nodup.getElem_inj_iff d.hnodup).mp hb; omega),
      Finset.card_attach]
    have hdisj : Disjoint ((Finset.range k).filter fun r ↦ r + 1 = j)
        ((Finset.range k).filter fun r ↦ r = j) :=
      Finset.disjoint_left.mpr fun r h1 h2 ↦ by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hun : ((Finset.range k).filter fun r ↦ r = j ∨ r + 1 = j) =
        ((Finset.range k).filter fun r ↦ r + 1 = j) ∪
        ((Finset.range k).filter fun r ↦ r = j) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_union]; tauto
    rw [hun, Finset.card_union_of_disjoint hdisj]
    have h1 : ((Finset.range k).filter fun r ↦ r + 1 = j).card = if 0 < j then 1 else 0 := by
      split_ifs with hj0
      · have heq : (Finset.range k).filter (fun r ↦ r + 1 = j) = {j - 1} := by
          ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; omega
        rw [heq, Finset.card_singleton]
      · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro r hr; have := (Finset.mem_filter.mp hr).2; omega
    have h2 : ((Finset.range k).filter fun r ↦ r = j).card = if j < k then 1 else 0 := by
      split_ifs with hjk
      · have heq : (Finset.range k).filter (fun r ↦ r = j) = {j} := by
          ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; omega
        rw [heq, Finset.card_singleton]
      · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro r hr; simp only [Finset.mem_filter, Finset.mem_range] at hr; omega
    rw [h1, h2]
  · intro j hj hjlt
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    obtain ⟨hePE, hmem⟩ := Finset.mem_filter.mp he
    obtain ⟨⟨r, hr⟩, -, rfl⟩ := Finset.mem_image.mp hePE
    have hrlt := Finset.mem_range.mp hr
    simp only [Sym2.mem_iff] at hmem
    rcases hmem with h1 | h1
    · have := (List.Nodup.getElem_inj_iff d.hnodup).mp h1; omega
    · have := (List.Nodup.getElem_inj_iff d.hnodup).mp h1; omega

/-- Spanning-tree edge set for a bridging (`used`) component `Sc` of `G - A`. -/
private lemma exists_compEdges_used [DecidableEq V] {A Sc ANbrs_c : Finset V}
    (hA : A = deg3Vertices G) (d : CompPathData G A Sc) (hSc_disj_A : Disjoint Sc A)
    (hANbrs_def : ∀ a, a ∈ ANbrs_c ↔ a ∈ A ∧ ∃ x ∈ Sc, G.Adj a x)
    (hANbrs_le2 : ANbrs_c.card ≤ 2)
    (hbridge : ∃ a b : V, a ≠ b ∧ a ∈ ANbrs_c ∧ b ∈ ANbrs_c) :
    ∃ E : Finset (Sym2 V),
      (∀ e ∈ E, e ∈ G.edgeSet ∧ ∃ x ∈ Sc, x ∈ e ∧ ∀ y ∈ e, y ∈ Sc ∨ y ∈ A) ∧
      E.card = Sc.card + 1 ∧
      (∀ x ∈ Sc, ∃ a ∈ A, (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).Reachable x a) ∧
      (∀ a ∈ ANbrs_c, ∀ b ∈ ANbrs_c,
        (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).Reachable a b) := by
  classical
  have hpos : 0 < d.ps.length := List.length_pos_of_ne_nil d.hne
  have hScard : Sc.card = d.ps.length :=
    (congrArg Finset.card d.hfin.symm).trans (List.toFinset_card_of_nodup d.hnodup)
  have hmem_S : ∀ i (hi : i < d.ps.length), d.ps[i] ∈ Sc := fun i hi ↦
    (Finset.ext_iff.mp d.hfin _).mp (List.mem_toFinset.mpr (List.getElem_mem hi))
  have hnot_A : ∀ i (hi : i < d.ps.length), d.ps[i] ∉ A := fun i hi ↦
    Finset.disjoint_left.mp hSc_disj_A (hmem_S i hi)
  have hdeg_le2 : ∀ x ∈ d.ps, G.degree x ≤ 2 := fun x hx ↦ by
    have hxS : x ∈ Sc := d.hfin ▸ List.mem_toFinset.mpr hx
    have hxnotA : x ∉ A := Finset.disjoint_left.mp hSc_disj_A hxS
    rw [hA, mem_deg3Vertices] at hxnotA; omega
  have hmem_ps_of_S : ∀ {x}, x ∈ Sc → x ∈ d.ps := fun hxS ↦
    List.mem_toFinset.mp (d.hfin.symm ▸ hxS)
  obtain ⟨a, b, hab_ne, ha_in, hb_in⟩ := hbridge
  have hANbrs_eq : ANbrs_c = {a, b} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    · rw [Finset.card_pair hab_ne]; exact hANbrs_le2
  by_cases hlen1 : d.ps.length = 1
  · let x := d.ps[0]
    have hxS : x ∈ Sc := hmem_S 0 hpos
    have hax : G.Adj a x := by
      obtain ⟨_, y, hyS, hay⟩ := (hANbrs_def a).mp ha_in
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (hmem_ps_of_S hyS)
      have : idx = 0 := by omega
      subst this; exact hay
    have hbx : G.Adj b x := by
      obtain ⟨_, y, hyS, hby⟩ := (hANbrs_def b).mp hb_in
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (hmem_ps_of_S hyS)
      have : idx = 0 := by omega
      subst this; exact hby
    have haA : a ∈ A := ((hANbrs_def a).mp ha_in).1
    have hbA : b ∈ A := ((hANbrs_def b).mp hb_in).1
    let E : Finset (Sym2 V) := {s(a, x), s(b, x)}
    have hne_e : s(a, x) ≠ s(b, x) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hab_ne h1
      · exact hnot_A 0 hpos (show d.ps[0] ∈ A from h1 ▸ haA)
    refine ⟨E, ?_, ?_, ?_, ?_⟩
    · intro e he; simp only [E, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact ⟨hax, x, hxS, by simp, fun y hy ↦ by
          simp only [Sym2.mem_iff] at hy; rcases hy with rfl | rfl <;> tauto⟩
      · exact ⟨hbx, x, hxS, by simp, fun y hy ↦ by
          simp only [Sym2.mem_iff] at hy; rcases hy with rfl | rfl <;> tauto⟩
    · simp [E, Finset.card_pair hne_e, hScard, hlen1]
    · intro y hyS
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (hmem_ps_of_S hyS)
      have : idx = 0 := by omega
      subst this
      exact ⟨a, haA, SimpleGraph.Adj.reachable ⟨by simp [E, x, Sym2.eq_swap], hax.ne.symm⟩⟩
    · intro a' ha' b' hb'
      rw [hANbrs_eq] at ha' hb'
      have haxR : (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).Reachable a x :=
        SimpleGraph.Adj.reachable ⟨by simp [E], hax.ne⟩
      have hbxR : (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).Reachable b x :=
        SimpleGraph.Adj.reachable ⟨by simp [E], hbx.ne⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
      · exact SimpleGraph.Reachable.refl _
      · exact haxR.trans hbxR.symm
      · exact hbxR.trans haxR.symm
      · exact SimpleGraph.Reachable.refl _
  · have hlen2 : 2 ≤ d.ps.length := by omega
    have ha1_in : d.a₁ ∈ ANbrs_c :=
      (hANbrs_def d.a₁).mpr ⟨d.ha₁A, d.ps[0], hmem_S 0 hpos, d.ha₁_adj⟩
    obtain ⟨a₂, ha₂_in, ha₂_ne⟩ : ∃ a₂ ∈ ANbrs_c, a₂ ≠ d.a₁ := by
      rw [hANbrs_eq] at ha1_in
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha1_in
      rcases ha1_in with h1 | h1
      · exact ⟨b, hb_in, h1 ▸ hab_ne.symm⟩
      · exact ⟨a, ha_in, h1 ▸ hab_ne⟩
    have ha₂A : a₂ ∈ A := ((hANbrs_def a₂).mp ha₂_in).1
    have ha₂_not_ps : a₂ ∉ d.ps := fun hm ↦
      Finset.disjoint_left.mp hSc_disj_A (d.hfin ▸ List.mem_toFinset.mpr hm) ha₂A
    have ha₂_adj_last : G.Adj a₂ d.ps[d.ps.length - 1] := by
      obtain ⟨_, x, hxS, ha2x⟩ := (hANbrs_def a₂).mp ha₂_in
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (hmem_ps_of_S hxS)
      by_cases h0 : idx = 0
      · subst h0
        have hne1 : d.ps[1] ≠ d.a₁ := fun h ↦ hnot_A 1 (by omega) (h ▸ d.ha₁A)
        have hne2 : d.ps[1] ≠ a₂ := fun h ↦ hnot_A 1 (by omega) (h ▸ ha₂A)
        have hsub : ({d.ps[1], d.a₁, a₂} : Finset V) ⊆ G.neighborFinset d.ps[0] := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [SimpleGraph.mem_neighborFinset]
          rcases hz with rfl | rfl | rfl
          · exact isChain_getElem d.hch (i := 0) (by omega)
          · exact d.ha₁_adj.symm
          · exact ha2x.symm
        have h3 : 3 ≤ G.degree d.ps[0] := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          have hc : ({d.ps[1], d.a₁, a₂} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]),
              Finset.card_pair ha₂_ne.symm]
          exact hc ▸ Finset.card_le_card hsub
        have := hdeg_le2 d.ps[0] (List.getElem_mem hpos); omega
      by_cases h1 : idx = d.ps.length - 1
      · subst h1; exact ha2x
      exact (primitivePath_interior_not_adj_deg3 G d.hnodup d.hch hdeg_le2
        (Nat.pos_of_ne_zero h0) (by omega) a₂ ha₂_not_ps ha2x).elim
    obtain ⟨hPE_card, hPE_mem, hPE_reach, hPE_noA, -, -⟩ :=
      pathPrefixEdges_props G d hSc_disj_A (d.ps.length - 1) (by omega)
    set PE := (Finset.range (d.ps.length - 1)).attach.image fun j ↦
      s(d.ps[j.1]'(by have := Finset.mem_range.mp j.2; omega),
        d.ps[j.1 + 1]'(by have := Finset.mem_range.mp j.2; omega))
    let E : Finset (Sym2 V) := insert s(d.a₁, d.ps[0]) (insert s(a₂, d.ps[d.ps.length - 1]) PE)
    have he1_not : s(d.a₁, d.ps[0]) ∉ PE := fun hm ↦ hPE_noA _ hm d.a₁ d.ha₁A (by simp)
    have he2_not : s(a₂, d.ps[d.ps.length - 1]) ∉ PE := fun hm ↦ hPE_noA _ hm a₂ ha₂A (by simp)
    have he12_ne : s(d.a₁, d.ps[0]) ≠ s(a₂, d.ps[d.ps.length - 1]) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact ha₂_ne h1.symm
      · exact hnot_A (d.ps.length - 1) (by omega) (h1 ▸ d.ha₁A)
    have hANbrs_eq2 : ANbrs_c = {d.a₁, a₂} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      · rw [Finset.card_pair ha₂_ne.symm]; exact hANbrs_le2
    refine ⟨E, ?_, ?_, ?_, ?_⟩
    · intro e he; simp only [E, Finset.mem_insert] at he
      rcases he with rfl | rfl | hePE
      · exact ⟨d.ha₁_adj, d.ps[0], hmem_S 0 hpos, by simp, fun y hy ↦ by
          simp only [Sym2.mem_iff] at hy; rcases hy with rfl | rfl
          · exact Or.inr d.ha₁A
          · exact Or.inl (hmem_S 0 hpos)⟩
      · exact ⟨ha₂_adj_last, d.ps[d.ps.length - 1], hmem_S (d.ps.length - 1) (by omega), by simp,
          fun y hy ↦ by
          simp only [Sym2.mem_iff] at hy; rcases hy with rfl | rfl
          · exact Or.inr ha₂A
          · exact Or.inl (hmem_S (d.ps.length - 1) (by omega))⟩
      · exact hPE_mem e hePE
    · rw [Finset.card_insert_of_notMem (by simp [he12_ne, he1_not]),
        Finset.card_insert_of_notMem he2_not, hPE_card, hScard]
      omega
    · intro x hxS
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (hmem_ps_of_S hxS)
      have hsub_pe : (PE : Set (Sym2 V)) ⊆ (E : Set (Sym2 V)) := by
        intro e he; simp [E, he]
      have hto0 : (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).Reachable d.ps[idx] d.ps[0] :=
        (hPE_reach idx (by omega)).mono (SimpleGraph.fromEdgeSet_mono hsub_pe)
      have h0a : (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).Reachable d.ps[0] d.a₁ :=
        SimpleGraph.Adj.reachable ⟨by simp [E, Sym2.eq_swap], d.ha₁_adj.ne.symm⟩
      exact ⟨d.a₁, d.ha₁A, hto0.trans h0a⟩
    · intro a' ha' b' hb'
      have hsub_pe : (PE : Set (Sym2 V)) ⊆ (E : Set (Sym2 V)) := by
        intro e he; simp [E, he]
      have h0a1 : (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).Reachable d.a₁ d.ps[0] :=
        SimpleGraph.Adj.reachable ⟨by simp [E], d.ha₁_adj.ne⟩
      have hlast0 : (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).Reachable
          d.ps[d.ps.length - 1] d.ps[0] :=
        (hPE_reach (d.ps.length - 1) le_rfl).mono (SimpleGraph.fromEdgeSet_mono hsub_pe)
      have ha2last : (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).Reachable
          a₂ d.ps[d.ps.length - 1] :=
        SimpleGraph.Adj.reachable ⟨by simp [E], ha₂_adj_last.ne⟩
      have ha1a2 : (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).Reachable d.a₁ a₂ :=
        h0a1.trans (hlast0.symm.trans ha2last.symm)
      rw [hANbrs_eq2] at ha' hb'
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
      · exact SimpleGraph.Reachable.refl _
      · exact ha1a2
      · exact ha1a2.symm
      · exact SimpleGraph.Reachable.refl _

/-- Spanning-tree edge set for a non-bridging (`unused`) component `Sc` of `G - A`. -/
private lemma exists_compEdges_unused [DecidableEq V] {A Sc : Finset V}
    (hA : A = deg3Vertices G) (d : CompPathData G A Sc) (hSc_disj_A : Disjoint Sc A)
    (hSc_good_le2 : (Sc ∩ goodVertices G).card ≤ 2) :
    ∃ E : Finset (Sym2 V),
      (∀ e ∈ E, e ∈ G.edgeSet ∧ ∃ x ∈ Sc, x ∈ e ∧ ∀ y ∈ e, y ∈ Sc ∨ y ∈ A) ∧
      E.card = Sc.card ∧
      (∀ x ∈ Sc, ∃ a ∈ A, (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).Reachable x a) ∧
      (Sc ∩ goodVertices G).card ≤
        (Sc.filter fun x ↦ (E.filter fun e ↦ x ∈ e).card = 1).card := by
  classical
  have hpos : 0 < d.ps.length := List.length_pos_of_ne_nil d.hne
  have hScard : Sc.card = d.ps.length :=
    (congrArg Finset.card d.hfin.symm).trans (List.toFinset_card_of_nodup d.hnodup)
  have hmem_S : ∀ i (hi : i < d.ps.length), d.ps[i] ∈ Sc := fun i hi ↦
    (Finset.ext_iff.mp d.hfin _).mp (List.mem_toFinset.mpr (List.getElem_mem hi))
  have hnot_A : ∀ i (hi : i < d.ps.length), d.ps[i] ∉ A := fun i hi ↦
    Finset.disjoint_left.mp hSc_disj_A (hmem_S i hi)
  have hdeg_le2 : ∀ x ∈ d.ps, G.degree x ≤ 2 := fun x hx ↦ by
    have hxS : x ∈ Sc := d.hfin ▸ List.mem_toFinset.mpr hx
    have hxnotA : x ∉ A := Finset.disjoint_left.mp hSc_disj_A hxS
    rw [hA, mem_deg3Vertices] at hxnotA; omega
  have hmem_ps_of_S : ∀ {x}, x ∈ Sc → x ∈ d.ps := fun hxS ↦
    List.mem_toFinset.mp (d.hfin.symm ▸ hxS)
  by_cases h2end : 2 ≤ d.ps.length ∧ ∃ a₂ ∈ A, G.Adj a₂ d.ps[d.ps.length - 1]
  · obtain ⟨hlen2, a₂, ha₂A, ha₂_adj⟩ := h2end
    obtain ⟨hPE_card, hPE_mem, hPE_reach, hPE_noA, hPE_deg, hPE_deg0⟩ :=
      pathPrefixEdges_props G d hSc_disj_A (d.ps.length - 2) (by omega)
    set PE := (Finset.range (d.ps.length - 2)).attach.image fun j ↦
      s(d.ps[j.1]'(by have := Finset.mem_range.mp j.2; omega),
        d.ps[j.1 + 1]'(by have := Finset.mem_range.mp j.2; omega))
    let E : Finset (Sym2 V) := insert s(d.a₁, d.ps[0]) (insert s(a₂, d.ps[d.ps.length - 1]) PE)
    have he1_not : s(d.a₁, d.ps[0]) ∉ PE := fun hm ↦ hPE_noA _ hm d.a₁ d.ha₁A (by simp)
    have he2_not : s(a₂, d.ps[d.ps.length - 1]) ∉ PE := fun hm ↦ hPE_noA _ hm a₂ ha₂A (by simp)
    have he12_ne : s(d.a₁, d.ps[0]) ≠ s(a₂, d.ps[d.ps.length - 1]) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · have := (List.Nodup.getElem_inj_iff d.hnodup).mp h2; omega
      · exact hnot_A (d.ps.length - 1) (by omega) (h1 ▸ d.ha₁A)
    refine ⟨E, ?_, ?_, ?_, ?_⟩
    · intro e he; simp only [E, Finset.mem_insert] at he
      rcases he with rfl | rfl | hePE
      · exact ⟨d.ha₁_adj, d.ps[0], hmem_S 0 hpos, by simp, fun y hy ↦ by
          simp only [Sym2.mem_iff] at hy; rcases hy with rfl | rfl
          · exact Or.inr d.ha₁A
          · exact Or.inl (hmem_S 0 hpos)⟩
      · exact ⟨ha₂_adj, d.ps[d.ps.length - 1], hmem_S (d.ps.length - 1) (by omega), by simp,
          fun y hy ↦ by
          simp only [Sym2.mem_iff] at hy; rcases hy with rfl | rfl
          · exact Or.inr ha₂A
          · exact Or.inl (hmem_S (d.ps.length - 1) (by omega))⟩
      · exact hPE_mem e hePE
    · rw [Finset.card_insert_of_notMem (by simp [he12_ne, he1_not]),
        Finset.card_insert_of_notMem he2_not, hPE_card, hScard]
      omega
    · intro x hxS
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (hmem_ps_of_S hxS)
      by_cases hlast : idx = d.ps.length - 1
      · subst hlast
        exact ⟨a₂, ha₂A, SimpleGraph.Adj.reachable ⟨by simp [E, Sym2.eq_swap], ha₂_adj.ne.symm⟩⟩
      · have hsub_pe : (PE : Set (Sym2 V)) ⊆ (E : Set (Sym2 V)) := by
          intro e he; simp [E, he]
        have hto0 : (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).Reachable d.ps[idx] d.ps[0] :=
          (hPE_reach idx (by omega)).mono (SimpleGraph.fromEdgeSet_mono hsub_pe)
        have h0a : (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).Reachable d.ps[0] d.a₁ :=
          SimpleGraph.Adj.reachable ⟨by simp [E, Sym2.eq_swap], d.ha₁_adj.ne.symm⟩
        exact ⟨d.a₁, d.ha₁A, hto0.trans h0a⟩
    · have hne_last2 : d.ps[d.ps.length - 2] ≠ d.ps[d.ps.length - 1] := fun h ↦ by
        have := (List.Nodup.getElem_inj_iff d.hnodup).mp h; omega
      have hdeg_last : (E.filter fun e ↦ d.ps[d.ps.length - 1] ∈ e).card = 1 := by
        have h0 : PE.filter (fun e ↦ d.ps[d.ps.length - 1] ∈ e) = ∅ :=
          Finset.card_eq_zero.mp (hPE_deg0 (d.ps.length - 1) (by omega) (by omega))
        have hnot1 : d.ps[d.ps.length - 1] ∉ s(d.a₁, d.ps[0]) := by
          simp only [Sym2.mem_iff, not_or]
          refine ⟨fun h ↦ hnot_A (d.ps.length - 1) (by omega) (h ▸ d.ha₁A), fun h ↦ ?_⟩
          have := (List.Nodup.getElem_inj_iff d.hnodup).mp h; omega
        have hmem2 : d.ps[d.ps.length - 1] ∈ s(a₂, d.ps[d.ps.length - 1]) := by simp
        simp only [E, Finset.filter_insert, hnot1, ↓reduceIte, hmem2, h0,
          Finset.card_insert_of_notMem (Finset.notMem_empty _), Finset.card_empty]
      have hdeg_pen : (E.filter fun e ↦ d.ps[d.ps.length - 2] ∈ e).card = 1 := by
        have hnot2 : d.ps[d.ps.length - 2] ∉ s(a₂, d.ps[d.ps.length - 1]) := by
          simp only [Sym2.mem_iff, not_or]
          exact ⟨fun h ↦ hnot_A (d.ps.length - 2) (by omega) (h ▸ ha₂A), hne_last2⟩
        by_cases hlen2_eq : d.ps.length = 2
        · have hidx0 : d.ps.length - 2 = 0 := by omega
          have hmem1 : d.ps[d.ps.length - 2] ∈ s(d.a₁, d.ps[0]) := by simp [hidx0]
          have hPE_emp : PE = ∅ := by simp [PE, hidx0]
          simp only [E, Finset.filter_insert, hmem1, hnot2, ↓reduceIte, hPE_emp,
            Finset.filter_empty, Finset.card_insert_of_notMem (Finset.notMem_empty _),
            Finset.card_empty]
        · have hnot1 : d.ps[d.ps.length - 2] ∉ s(d.a₁, d.ps[0]) := by
            simp only [Sym2.mem_iff, not_or]
            refine ⟨fun h ↦ hnot_A (d.ps.length - 2) (by omega) (h ▸ d.ha₁A), fun h ↦ ?_⟩
            have := (List.Nodup.getElem_inj_iff d.hnodup).mp h; omega
          simp only [E, Finset.filter_insert, hnot1, hnot2, ↓reduceIte]
          have hd := hPE_deg (d.ps.length - 2) le_rfl
          have hpos2 : 0 < d.ps.length - 2 := by omega
          simp only [hpos2, ↓reduceIte, lt_irrefl, add_zero] at hd
          exact hd
      have hsub : ({d.ps[d.ps.length - 2], d.ps[d.ps.length - 1]} : Finset V) ⊆
          Sc.filter fun x ↦ (E.filter fun e ↦ x ∈ e).card = 1 := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hmem_S (d.ps.length - 2) (by omega), hdeg_pen⟩
        · exact Finset.mem_filter.mpr ⟨hmem_S (d.ps.length - 1) (by omega), hdeg_last⟩
      have hge2 : 2 ≤ (Sc.filter fun x ↦ (E.filter fun e ↦ x ∈ e).card = 1).card :=
        (Finset.card_pair hne_last2) ▸ Finset.card_le_card hsub
      exact hSc_good_le2.trans hge2
  · obtain ⟨hPE_card, hPE_mem, hPE_reach, hPE_noA, hPE_deg, -⟩ :=
      pathPrefixEdges_props G d hSc_disj_A (d.ps.length - 1) (by omega)
    set PE := (Finset.range (d.ps.length - 1)).attach.image fun j ↦
      s(d.ps[j.1]'(by have := Finset.mem_range.mp j.2; omega),
        d.ps[j.1 + 1]'(by have := Finset.mem_range.mp j.2; omega))
    let E : Finset (Sym2 V) := insert s(d.a₁, d.ps[0]) PE
    have he1_not : s(d.a₁, d.ps[0]) ∉ PE := fun hm ↦ hPE_noA _ hm d.a₁ d.ha₁A (by simp)
    refine ⟨E, ?_, ?_, ?_, ?_⟩
    · intro e he; simp only [E, Finset.mem_insert] at he
      rcases he with rfl | hePE
      · exact ⟨d.ha₁_adj, d.ps[0], hmem_S 0 hpos, by simp, fun y hy ↦ by
          simp only [Sym2.mem_iff] at hy; rcases hy with rfl | rfl
          · exact Or.inr d.ha₁A
          · exact Or.inl (hmem_S 0 hpos)⟩
      · exact hPE_mem e hePE
    · rw [Finset.card_insert_of_notMem he1_not, hPE_card, hScard]; omega
    · intro x hxS
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (hmem_ps_of_S hxS)
      have hsub_pe : (PE : Set (Sym2 V)) ⊆ (E : Set (Sym2 V)) := by
        intro e he; simp [E, he]
      have hto0 : (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).Reachable d.ps[idx] d.ps[0] :=
        (hPE_reach idx (by omega)).mono (SimpleGraph.fromEdgeSet_mono hsub_pe)
      have h0a : (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).Reachable d.ps[0] d.a₁ :=
        SimpleGraph.Adj.reachable ⟨by simp [E, Sym2.eq_swap], d.ha₁_adj.ne.symm⟩
      exact ⟨d.a₁, d.ha₁A, hto0.trans h0a⟩
    · have hgood_le1 : (Sc ∩ goodVertices G).card ≤ 1 := by
        have hsub : Sc ∩ goodVertices G ⊆ {d.ps[0]} := by
          intro x hx
          obtain ⟨hxS, hxg⟩ := Finset.mem_inter.mp hx
          have hxnotA : x ∉ A := Finset.disjoint_left.mp hSc_disj_A hxS
          obtain ⟨a, hax, ha3⟩ := (mem_goodVertices.mp hxg).resolve_left (by
            rw [hA, mem_deg3Vertices] at hxnotA; exact hxnotA)
          have haA : a ∈ A := hA ▸ mem_deg3Vertices.mpr ha3
          have hanot : a ∉ d.ps := fun hm ↦
            Finset.disjoint_left.mp hSc_disj_A (d.hfin ▸ List.mem_toFinset.mpr hm) haA
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (hmem_ps_of_S hxS)
          by_cases h0 : idx = 0
          · subst h0; simp
          by_cases h1 : idx = d.ps.length - 1
          · subst h1
            exfalso; exact h2end ⟨by omega, a, haA, hax⟩
          exact (primitivePath_interior_not_adj_deg3 G d.hnodup d.hch hdeg_le2
            (Nat.pos_of_ne_zero h0) (by omega) a hanot hax).elim
        exact (Finset.card_le_card hsub).trans (by simp)
      have hdeg_last : (E.filter fun e ↦ d.ps[d.ps.length - 1] ∈ e).card = 1 := by
        by_cases hlen1 : d.ps.length = 1
        · have hidx0 : d.ps.length - 1 = 0 := by omega
          have hPE_emp : PE = ∅ := by simp [PE, hidx0]
          simp only [E, hidx0, hPE_emp, Finset.filter_insert, Sym2.mem_iff, or_true, ↓reduceIte,
            Finset.filter_empty, Finset.card_insert_of_notMem (Finset.notMem_empty _),
            Finset.card_empty]
        · have hnot1 : d.ps[d.ps.length - 1] ∉ s(d.a₁, d.ps[0]) := by
            simp only [Sym2.mem_iff, not_or]
            refine ⟨fun h ↦ hnot_A (d.ps.length - 1) (by omega) (h ▸ d.ha₁A), fun h ↦ ?_⟩
            have := (List.Nodup.getElem_inj_iff d.hnodup).mp h; omega
          simp only [E, Finset.filter_insert, hnot1, ↓reduceIte]
          have hd := hPE_deg (d.ps.length - 1) le_rfl
          have hpos1 : 0 < d.ps.length - 1 := by omega
          simp only [hpos1, ↓reduceIte, lt_irrefl, add_zero] at hd
          exact hd
      have hge1 : 1 ≤ (Sc.filter fun x ↦ (E.filter fun e ↦ x ∈ e).card = 1).card :=
        Finset.card_pos.mpr ⟨d.ps[d.ps.length - 1],
          Finset.mem_filter.mpr ⟨hmem_S (d.ps.length - 1) (by omega), hdeg_last⟩⟩
      exact hgood_le1.trans hge1

/-- **Lemma 4 (exact max-leaf bound)** (`main.tex:674-705`): for any finite connected graph `G`
on `|V| ≥ 2` vertices with `g = (goodVertices G).card`, we have `g + 25 ≤ 25 * maxLeafNum G`
(i.e. `maxLeafNum G ≥ g / 25 + 1`). -/
theorem maxLeafNum_ge_good_div_25_add_one (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    (goodVertices G).card + 25 ≤ 25 * maxLeafNum G := by
  classical
  let A : Finset V := deg3Vertices G
  by_cases hAemp : A = ∅
  · have hg0 : (goodVertices G).card = 0 := by
      rw [goodVertices_eq_empty_of_deg3Vertices_eq_empty G hAemp, Finset.card_empty]
    have hM2 : 2 ≤ maxLeafNum G := two_le_maxLeafNum hconn hcard
    omega
  have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAemp
  have hL3 : A.card + 8 ≤ 8 * maxLeafNum G := maxLeafNum_ge_deg3_div_eight_add_one G hconn hcard
  -- Decompose `G - A` into connected components (primitive paths).
  let H := G.induce {v : V | v ∉ A}
  let S (c : H.ConnectedComponent) : Finset V :=
    Finset.univ.filter fun v ↦ ∃ h : v ∉ A, H.connectedComponentMk ⟨v, h⟩ = c
  have hS_iff : ∀ c v, v ∈ S c ↔ ∃ h : v ∉ A, H.connectedComponentMk ⟨v, h⟩ = c := fun c v ↦ by
    simp [S]
  let pdata (c : H.ConnectedComponent) : CompPathData G A (S c) :=
    (exists_compPathData G hconn rfl hAne c (S c) (hS_iff c)).some
  -- Key properties of each component `S c`.
  have hS_disj : ∀ c₁ c₂ : H.ConnectedComponent, c₁ ≠ c₂ → Disjoint (S c₁) (S c₂) := by
    intro c₁ c₂ hne
    refine Finset.disjoint_left.mpr fun v h1 h2 ↦ ?_
    obtain ⟨_, hc1⟩ := (hS_iff c₁ v).mp h1
    obtain ⟨_, hc2⟩ := (hS_iff c₂ v).mp h2
    exact hne (hc1.symm.trans hc2)
  have hS_disj_A : ∀ c : H.ConnectedComponent, Disjoint (S c) A := fun c ↦
    Finset.disjoint_left.mpr fun v hv hvA ↦ ((hS_iff c v).mp hv).1 hvA
  have hS_sum_card : ∑ c : H.ConnectedComponent, (S c).card = Fintype.card V - A.card := by
    have hunion : Finset.univ.biUnion S = Finset.univ \ A := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, S, Finset.mem_filter,
        Finset.mem_sdiff]
      exact ⟨fun ⟨_, hv, _⟩ ↦ hv, fun hv ↦ ⟨H.connectedComponentMk ⟨v, hv⟩, hv, rfl⟩⟩
    rw [← Finset.card_biUnion (fun c₁ _ c₂ _ hne ↦ hS_disj c₁ c₂ hne), hunion,
      Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ]
  have hS_good_sum : ∑ c : H.ConnectedComponent, (S c ∩ goodVertices G).card =
      (goodVertices G).card - A.card := by
    have hunion : Finset.univ.biUnion (fun c ↦ S c ∩ goodVertices G) = goodVertices G \ A := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter, S,
        Finset.mem_filter, Finset.mem_sdiff]
      exact ⟨fun ⟨_, ⟨hv, _⟩, hvg⟩ ↦ ⟨hvg, hv⟩,
        fun ⟨hvg, hv⟩ ↦ ⟨H.connectedComponentMk ⟨v, hv⟩, ⟨hv, rfl⟩, hvg⟩⟩
    rw [← Finset.card_biUnion (fun c₁ _ c₂ _ hne ↦
          Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hS_disj c₁ c₂ hne)),
      hunion, Finset.card_sdiff_of_subset (deg3Vertices_subset_goodVertices G)]
  have hS_deg_le2 : ∀ c (x : V), x ∈ (pdata c).ps → G.degree x ≤ 2 := fun c x hx ↦ by
    have hxS : x ∈ S c := (pdata c).hfin ▸ List.mem_toFinset.mpr hx
    have hxnotA : x ∉ A := Finset.disjoint_left.mp (hS_disj_A c) hxS
    rw [mem_deg3Vertices] at hxnotA; omega
  have hS_good_le2 : ∀ c : H.ConnectedComponent, (S c ∩ goodVertices G).card ≤ 2 := fun c ↦ by
    let ps := (pdata c).ps
    have hpos : 0 < ps.length := List.length_pos_of_ne_nil (pdata c).hne
    have hsub : S c ∩ goodVertices G ⊆ {ps[0], ps[ps.length - 1]} := by
      intro x hx
      obtain ⟨hxS, hxg⟩ := Finset.mem_inter.mp hx
      have hxnotA : x ∉ A := Finset.disjoint_left.mp (hS_disj_A c) hxS
      obtain ⟨a, hax, ha3⟩ := (mem_goodVertices.mp hxg).resolve_left (by
        rw [mem_deg3Vertices] at hxnotA; exact hxnotA)
      have haA : a ∈ A := mem_deg3Vertices.mpr ha3
      have hanot : a ∉ ps := fun hm ↦
        Finset.disjoint_left.mp (hS_disj_A c) ((pdata c).hfin ▸ List.mem_toFinset.mpr hm) haA
      have hx_ps : x ∈ ps := List.mem_toFinset.mp ((pdata c).hfin.symm ▸ hxS)
      obtain ⟨idx, hidx_lt, rfl⟩ := List.getElem_of_mem hx_ps
      by_cases h0 : idx = 0
      · subst h0; simp
      by_cases h1 : idx = ps.length - 1
      · subst h1; simp
      exact (primitivePath_interior_not_adj_deg3 G (pdata c).hnodup (pdata c).hch
        (hS_deg_le2 c) (Nat.pos_of_ne_zero h0) (show idx + 1 < ps.length by omega)
        a hanot hax).elim
    calc (S c ∩ goodVertices G).card ≤ ({ps[0], ps[ps.length - 1]} : Finset V).card :=
          Finset.card_le_card hsub
      _ ≤ 2 := by simpa using Finset.card_insert_le ps[0] {ps[ps.length - 1]}
  -- Every `c` has at most 2 neighbors in `A`.
  let ANbrs (c : H.ConnectedComponent) : Finset V := A.filter fun a ↦ ∃ x ∈ S c, G.Adj a x
  have hANbrs_le2 : ∀ c : H.ConnectedComponent, (ANbrs c).card ≤ 2 := fun c ↦ by
    let ps := (pdata c).ps
    have hpos : 0 < ps.length := List.length_pos_of_ne_nil (pdata c).hne
    by_cases hlen1 : ps.length = 1
    · have hsub : ANbrs c ⊆ G.neighborFinset ps[0] := by
        intro a ha
        obtain ⟨_, x, hxS, hax⟩ := Finset.mem_filter.mp ha
        have hx_ps : x ∈ ps := List.mem_toFinset.mp ((pdata c).hfin.symm ▸ hxS)
        obtain ⟨idx, hidx_lt, rfl⟩ := List.getElem_of_mem hx_ps
        have hidx0 : idx = 0 := by omega
        subst hidx0
        exact (SimpleGraph.mem_neighborFinset G ps[0] a).mpr hax.symm
      calc (ANbrs c).card ≤ (G.neighborFinset ps[0]).card := Finset.card_le_card hsub
        _ = G.degree ps[0] := SimpleGraph.card_neighborFinset_eq_degree _ _
        _ ≤ 2 := hS_deg_le2 c ps[0] (List.getElem_mem hpos)
    · have hlen2 : 2 ≤ ps.length := by omega
      have hsub : ANbrs c ⊆ (G.neighborFinset ps[0] \ {ps[1]}) ∪
          (G.neighborFinset ps[ps.length - 1] \ {ps[ps.length - 2]}) := by
        intro a ha
        obtain ⟨haA, x, hxS, hax⟩ := Finset.mem_filter.mp ha
        have hanot : a ∉ ps := fun hm ↦
          Finset.disjoint_left.mp (hS_disj_A c) ((pdata c).hfin ▸ List.mem_toFinset.mpr hm) haA
        have hx_ps : x ∈ ps := List.mem_toFinset.mp ((pdata c).hfin.symm ▸ hxS)
        obtain ⟨idx, hidx_lt, rfl⟩ := List.getElem_of_mem hx_ps
        by_cases h0 : idx = 0
        · subst h0
          refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr
            ⟨(SimpleGraph.mem_neighborFinset G ps[0] a).mpr hax.symm, ?_⟩)
          simp only [Finset.mem_singleton]
          rintro rfl; exact hanot (List.getElem_mem (by omega))
        by_cases h1 : idx = ps.length - 1
        · subst h1
          refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr
            ⟨(SimpleGraph.mem_neighborFinset G ps[ps.length - 1] a).mpr hax.symm, ?_⟩)
          simp only [Finset.mem_singleton]
          rintro rfl; exact hanot (List.getElem_mem (by omega))
        exact (primitivePath_interior_not_adj_deg3 G (pdata c).hnodup (pdata c).hch
          (hS_deg_le2 c) (Nat.pos_of_ne_zero h0) (show idx + 1 < ps.length by omega)
          a hanot hax).elim
      have hcard_l : (G.neighborFinset ps[0] \ {ps[1]}).card ≤ 1 := by
        have hmem : ps[1] ∈ G.neighborFinset ps[0] :=
          (SimpleGraph.mem_neighborFinset G _ _).mpr
            (isChain_getElem (pdata c).hch (i := 0) (show 0 + 1 < ps.length by omega))
        have h := Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hmem)
        rw [Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree] at h
        have := hS_deg_le2 c ps[0] (List.getElem_mem hpos); omega
      have hcard_r : (G.neighborFinset ps[ps.length - 1] \ {ps[ps.length - 2]}).card ≤ 1 := by
        have hmem : ps[ps.length - 2] ∈ G.neighborFinset ps[ps.length - 1] := by
          have h := isChain_getElem (pdata c).hch (i := ps.length - 2)
            (show ps.length - 2 + 1 < ps.length by omega)
          have h' : ps[ps.length - 2 + 1]'(by omega) = ps[ps.length - 1] := by congr 1; omega
          rw [h'] at h
          exact (SimpleGraph.mem_neighborFinset G _ _).mpr h.symm
        have h := Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hmem)
        rw [Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree] at h
        have := hS_deg_le2 c ps[ps.length - 1]
          (List.getElem_mem (show ps.length - 1 < ps.length by omega))
        omega
      calc (ANbrs c).card ≤ ((G.neighborFinset ps[0] \ {ps[1]}) ∪
              (G.neighborFinset ps[ps.length - 1] \ {ps[ps.length - 2]})).card :=
            Finset.card_le_card hsub
        _ ≤ (G.neighborFinset ps[0] \ {ps[1]}).card +
              (G.neighborFinset ps[ps.length - 1] \ {ps[ps.length - 2]}).card :=
            Finset.card_union_le _ _
        _ ≤ 1 + 1 := add_le_add hcard_l hcard_r
        _ = 2 := by norm_num
  -- Auxiliary connected graph `GA` on `{a : V // a ∈ A}`.
  let GA : SimpleGraph {a : V // a ∈ A} :=
    { Adj := fun a b ↦ a ≠ b ∧ (G.Adj a.1 b.1 ∨
        ∃ c : H.ConnectedComponent, a.1 ∈ ANbrs c ∧ b.1 ∈ ANbrs c)
      symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.elim (fun h' ↦ Or.inl h'.symm)
        fun ⟨c, ha, hb⟩ ↦ Or.inr ⟨c, hb, ha⟩⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hGA_conn : GA.Connected := by
    have : Nonempty {a : V // a ∈ A} := ⟨⟨hAne.choose, hAne.choose_spec⟩⟩
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨p, _⟩ := hconn.exists_isPath a.1 b.1
    suffices hwalk : ∀ (k : ℕ) (x y : {z : V // z ∈ A}) (q : G.Walk x.1 y.1),
        q.length ≤ k → GA.Reachable x y by
      exact hwalk p.length a b p le_rfl
    intro k
    induction k with
    | zero =>
      intro x y q hlen
      have hq0 : q.length = 0 := Nat.eq_zero_of_le_zero hlen
      have hxy : x.1 = y.1 := Walk.Nil.eq (Walk.length_eq_zero_iff.mp hq0)
      have : x = y := Subtype.ext hxy
      subst this; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro x y q hlen
      generalize hx1 : x.1 = a₀ at q
      generalize hy1 : y.1 = b₀ at q
      cases q with
      | nil => exact (Subtype.ext (hx1.trans hy1.symm)) ▸ SimpleGraph.Reachable.refl x
      | @cons _ z _ hxz r =>
        subst hx1 hy1
        by_cases hzA : z ∈ A
        · have hstep : GA.Adj x ⟨z, hzA⟩ := by
            refine ⟨fun h ↦ hxz.ne (congrArg Subtype.val h), Or.inl hxz⟩
          exact hstep.reachable.trans (ih ⟨z, hzA⟩ y r (by simp at hlen; omega))
        · let c := H.connectedComponentMk ⟨z, hzA⟩
          have hx_in : x.1 ∈ ANbrs c :=
            Finset.mem_filter.mpr ⟨x.2, z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzA, rfl⟩, hxz⟩
          have hcomp_step : ∀ {w : V} (hw : w ∉ A) (hwc : H.connectedComponentMk ⟨w, hw⟩ = c)
              (r' : G.Walk w y.1), r'.length ≤ k → ∃ u : {t : V // t ∈ A},
              u.1 ∈ ANbrs c ∧ GA.Reachable u y := by
            intro w hw hwc r'
            generalize hy_eq : y.1 = yv at r'
            induction r' with
            | nil => subst hy_eq; exact (hw y.2).elim
            | @cons w₁ w₂ y₁ hw12 r'' ihr =>
              subst hy_eq
              intro hrlen
              by_cases hw2A : w₂ ∈ A
              · refine ⟨⟨w₂, hw2A⟩, Finset.mem_filter.mpr ⟨hw2A, w₁,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ w₁, hw, hwc⟩, hw12.symm⟩, ?_⟩
                exact ih ⟨w₂, hw2A⟩ y r'' (by simp at hrlen; omega)
              · have hw2c : H.connectedComponentMk ⟨w₂, hw2A⟩ = c :=
                  (ConnectedComponent.sound
                    (show H.Adj ⟨w₁, hw⟩ ⟨w₂, hw2A⟩ from hw12).reachable).symm.trans hwc
                exact ihr hw2A hw2c rfl (by simp at hrlen; omega)
          obtain ⟨u, hu_in, huy⟩ := hcomp_step hzA rfl r (by simp at hlen; omega)
          by_cases hxu : x = u
          · exact hxu ▸ huy
          · exact (SimpleGraph.Adj.reachable
              (show GA.Adj x u from ⟨hxu, Or.inr ⟨c, hx_in, hu_in⟩⟩)).trans huy
  -- Take a spanning tree `TA` of `GA`!
  obtain ⟨TA, hTAle, hTAtree⟩ := hGA_conn.exists_isTree_le
  let nonDirEdges : Finset (Sym2 {a : V // a ∈ A}) :=
    TA.edgeFinset.filter fun e ↦ Sym2.lift ⟨fun a b ↦ ¬G.Adj a.1 b.1, fun _ _ ↦ by
      simp [SimpleGraph.adj_comm]⟩ e
  have hex_bridge : ∀ e ∈ nonDirEdges, ∃ c : H.ConnectedComponent,
      ∀ a b : {z : V // z ∈ A}, e = s(a, b) → a.1 ∈ ANbrs c ∧ b.1 ∈ ANbrs c := by
    intro e he
    obtain ⟨heTA, hnotG⟩ := Finset.mem_filter.mp he
    induction e using Sym2.ind with
    | _ a b =>
      have hadjGA : GA.Adj a b := hTAle (SimpleGraph.mem_edgeFinset.mp heTA)
      have hnot : ¬G.Adj a.1 b.1 := by simpa using hnotG
      obtain ⟨c, ha, hb⟩ := hadjGA.2.resolve_left hnot
      refine ⟨c, fun a' b' heq ↦ ?_⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨ha, hb⟩
      · exact ⟨hb, ha⟩
  let bridgeComp (e : Sym2 {a : V // a ∈ A}) : Option H.ConnectedComponent :=
    if h : e ∈ nonDirEdges then some (hex_bridge e h).choose else none
  let usedComps : Finset H.ConnectedComponent :=
    nonDirEdges.biUnion fun e ↦ match bridgeComp e with | none => ∅ | some c => {c}
  have hbridge_inj : ∀ e₁ ∈ nonDirEdges, ∀ e₂ ∈ nonDirEdges,
      bridgeComp e₁ = bridgeComp e₂ → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ heq
    simp only [bridgeComp, he₁, he₂, ↓reduceDIte, Option.some.injEq] at heq
    set c := (hex_bridge e₁ he₁).choose
    have hspec1 := (hex_bridge e₁ he₁).choose_spec
    have hspec2 := heq ▸ (hex_bridge e₂ he₂).choose_spec
    induction e₁ using Sym2.ind with
    | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with
      | _ a₂ b₂ =>
        have hne1 : a₁.1 ≠ b₁.1 := fun h ↦
          (hTAle (SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he₁).1)).1 (Subtype.ext h)
        have hne2 : a₂.1 ≠ b₂.1 := fun h ↦
          (hTAle (SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he₂).1)).1 (Subtype.ext h)
        obtain ⟨ha1, hb1⟩ := hspec1 a₁ b₁ rfl
        obtain ⟨ha2, hb2⟩ := hspec2 a₂ b₂ rfl
        have heq_set : ({a₁.1, b₁.1} : Finset V) = ANbrs c := by
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          · rw [Finset.card_pair hne1]; exact hANbrs_le2 c
        have ha2_mem : a₂.1 ∈ ({a₁.1, b₁.1} : Finset V) := heq_set ▸ ha2
        have hb2_mem : b₂.1 ∈ ({a₁.1, b₁.1} : Finset V) := heq_set ▸ hb2
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha2_mem hb2_mem
        rcases ha2_mem with h1 | h1 <;> rcases hb2_mem with h2 | h2
        · exact (hne2 (h1.trans h2.symm)).elim
        · exact congrArg₂ (fun p q ↦ s(p, q)) (Subtype.ext h1.symm) (Subtype.ext h2.symm)
        · have ha12 : a₁ = b₂ := Subtype.ext h2.symm
          have hb12 : b₁ = a₂ := Subtype.ext h1.symm
          rw [ha12, hb12, Sym2.eq_swap]
        · exact (hne2 (h1.trans h2.symm)).elim
  have hused_eq : usedComps.card = nonDirEdges.card := by
    have heq_img : usedComps = nonDirEdges.attach.image fun e ↦ (hex_bridge e.1 e.2).choose := by
      ext c
      simp only [usedComps, Finset.mem_biUnion, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists]
      constructor
      · rintro ⟨e, he, hc⟩
        simp only [bridgeComp, he, ↓reduceDIte, Finset.mem_singleton] at hc
        exact ⟨e, he, hc.symm⟩
      · rintro ⟨e, he, rfl⟩
        exact ⟨e, he, by simp [bridgeComp, he]⟩
    rw [heq_img, Finset.card_image_of_injOn, Finset.card_attach]
    intro e₁ _ e₂ _ heq
    refine Subtype.ext (hbridge_inj e₁.1 e₁.2 e₂.1 e₂.2 ?_)
    simp only [bridgeComp, e₁.2, e₂.2, ↓reduceDIte, Option.some.injEq]
    exact heq
  have hused_le : usedComps.card ≤ A.card - 1 := by
    have h2 : nonDirEdges.card ≤ TA.edgeFinset.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have h3 := hTAtree.card_edgeFinset
    rw [Fintype.card_coe] at h3
    omega
  -- Invoke `exists_compEdges_used` / `exists_compEdges_unused` for each component `c`.
  have hcomp_build : ∀ c : H.ConnectedComponent,
      ∃ E : Finset (Sym2 V),
        (∀ e ∈ E, e ∈ G.edgeSet ∧ ∃ x ∈ S c, x ∈ e ∧ ∀ y ∈ e, y ∈ S c ∨ y ∈ A) ∧
        (E.card = (S c).card + (if c ∈ usedComps then 1 else 0)) ∧
        (∀ x ∈ S c, ∃ a ∈ A, (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).Reachable x a) ∧
        (c ∈ usedComps → ∀ a ∈ ANbrs c, ∀ b ∈ ANbrs c,
          (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).Reachable a b) ∧
        (c ∉ usedComps → (S c ∩ goodVertices G).card ≤
          ((S c).filter fun x ↦ (E.filter fun e ↦ x ∈ e).card = 1).card) := by
    intro c
    by_cases hused : c ∈ usedComps
    · have hbr : ∃ a b : V, a ≠ b ∧ a ∈ ANbrs c ∧ b ∈ ANbrs c := by
        obtain ⟨e₀, he₀, hc_e₀⟩ := Finset.mem_biUnion.mp hused
        simp only [bridgeComp, he₀, ↓reduceDIte, Finset.mem_singleton] at hc_e₀
        have hspec := hc_e₀ ▸ (hex_bridge e₀ he₀).choose_spec
        induction e₀ using Sym2.ind with
        | _ a b =>
          have hne : a.1 ≠ b.1 := fun h ↦
            (hTAle (SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he₀).1)).1 (Subtype.ext h)
          obtain ⟨ha, hb⟩ := hspec a b rfl
          exact ⟨a.1, b.1, hne, ha, hb⟩
      obtain ⟨E, h1, h2, h3, h4⟩ := exists_compEdges_used G rfl (pdata c) (hS_disj_A c)
        (fun a ↦ Finset.mem_filter) (hANbrs_le2 c) hbr
      exact ⟨E, h1, by simp [hused, h2], h3, fun _ ↦ h4, fun h ↦ (h hused).elim⟩
    · obtain ⟨E, h1, h2, h3, h5⟩ := exists_compEdges_unused G rfl (pdata c) (hS_disj_A c)
        (hS_good_le2 c)
      exact ⟨E, h1, by simp [hused, h2], h3, fun h ↦ (hused h).elim, fun _ ↦ h5⟩
  -- Assemble the spanning tree `T` from direct edges of `TA` + `compEdges c`!
  let compE (c : H.ConnectedComponent) : Finset (Sym2 V) := (hcomp_build c).choose
  let dirE : Finset (Sym2 V) := (TA.edgeFinset \ nonDirEdges).image (Sym2.map Subtype.val)
  let allE : Finset (Sym2 V) := dirE ∪ Finset.univ.biUnion compE
  let T : SimpleGraph V := SimpleGraph.fromEdgeSet (allE : Set (Sym2 V))
  have hallE_in_G : ∀ e ∈ allE, e ∈ G.edgeSet := by
    intro e he
    rcases Finset.mem_union.mp he with hdir | hbi
    · obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hdir
      obtain ⟨heTA, hnotND⟩ := Finset.mem_sdiff.mp he'
      induction e' using Sym2.ind with
      | _ a b =>
        simp only [nonDirEdges, Finset.mem_filter, heTA, true_and, Sym2.lift_mk, not_not] at hnotND
        exact hnotND
    · obtain ⟨c, -, hec⟩ := Finset.mem_biUnion.mp hbi
      exact ((hcomp_build c).choose_spec.1 e hec).1
  have hTle : T ≤ G := fun x y hxy ↦ G.mem_edgeSet.mp (hallE_in_G s(x, y) (Finset.mem_coe.mp hxy.1))
  have hallE_no_diag : ∀ e ∈ allE, ¬e.IsDiag :=
    fun e he ↦ G.not_isDiag_of_mem_edgeSet (hallE_in_G e he)
  have hT_edgeFinset : T.edgeFinset = allE := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset, T, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
      Finset.mem_coe]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hallE_no_diag e h⟩⟩
  -- Pairwise disjointness of `dirE` and `compE c`!
  have hcompE_disj : ∀ c₁ c₂ : H.ConnectedComponent, c₁ ≠ c₂ → Disjoint (compE c₁) (compE c₂) := by
    intro c₁ c₂ hne
    refine Finset.disjoint_left.mpr fun e h1 h2 ↦ ?_
    obtain ⟨_, x, hx1, hxe, _⟩ := (hcomp_build c₁).choose_spec.1 e h1
    obtain ⟨_, _, _, _, hy2⟩ := (hcomp_build c₂).choose_spec.1 e h2
    rcases hy2 x hxe with hx2 | hxA
    · exact Finset.disjoint_left.mp (hS_disj c₁ c₂ hne) hx1 hx2
    · exact Finset.disjoint_left.mp (hS_disj_A c₁) hx1 hxA
  have hdir_disj_comp : ∀ c : H.ConnectedComponent, Disjoint dirE (compE c) := fun c ↦ by
    refine Finset.disjoint_left.mpr fun e hdir hcomp ↦ ?_
    obtain ⟨_, x, hxS, hxe, _⟩ := (hcomp_build c).choose_spec.1 e hcomp
    obtain ⟨e', -, rfl⟩ := Finset.mem_image.mp hdir
    induction e' using Sym2.ind with
    | _ a b =>
      rw [show Sym2.map Subtype.val s(a, b) = s(a.1, b.1) from rfl, Sym2.mem_iff] at hxe
      rcases hxe with rfl | rfl
      · exact Finset.disjoint_left.mp (hS_disj_A c) hxS a.2
      · exact Finset.disjoint_left.mp (hS_disj_A c) hxS b.2
  have hT_card_edges : T.edgeFinset.card + 1 = Fintype.card V := by
    rw [hT_edgeFinset]
    have hdisj_top : Disjoint dirE (Finset.univ.biUnion compE) :=
      Finset.disjoint_left.mpr fun e he hbi ↦ by
        obtain ⟨c, -, hc⟩ := Finset.mem_biUnion.mp hbi
        exact Finset.disjoint_left.mp (hdir_disj_comp c) he hc
    rw [Finset.card_union_of_disjoint hdisj_top,
      Finset.card_biUnion (fun c₁ _ c₂ _ hne ↦ hcompE_disj c₁ c₂ hne)]
    have hdir_card : dirE.card = TA.edgeFinset.card - nonDirEdges.card := by
      rw [Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
        Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
    have hcomp_sum : ∑ c : H.ConnectedComponent, (compE c).card =
        (∑ c : H.ConnectedComponent, (S c).card) + usedComps.card := by
      have h1 : ∀ c : H.ConnectedComponent, (compE c).card =
          (S c).card + (if c ∈ usedComps then 1 else 0) := fun c ↦
        (hcomp_build c).choose_spec.2.1
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, smul_eq_mul, mul_one]
      congr 1; apply congrArg Finset.card; ext c; simp
    have hTA_card := hTAtree.card_edgeFinset
    rw [Fintype.card_coe] at hTA_card
    have hA_le_V : A.card ≤ Fintype.card V := Finset.card_le_univ A
    have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr hAne
    have hnd_le : nonDirEdges.card ≤ TA.edgeFinset.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    rw [hdir_card, hcomp_sum, hS_sum_card, hused_eq]
    omega
  have hT_conn : T.Connected := by
    have hcomp_sub : ∀ c : H.ConnectedComponent,
        SimpleGraph.fromEdgeSet (compE c : Set (Sym2 V)) ≤ T := fun c ↦
      SimpleGraph.fromEdgeSet_mono (fun e he ↦ Finset.mem_coe.mpr
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, he⟩)))
    have hA_reach : ∀ a b : {z : V // z ∈ A}, T.Reachable a.1 b.1 := fun a b ↦ by
      obtain ⟨p⟩ := hTAtree.connected a b
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x y z hxy _ ihp =>
        have hstep : T.Reachable x.1 y.1 := by
          by_cases hGxy : G.Adj x.1 y.1
          · refine SimpleGraph.Adj.reachable ⟨Finset.mem_coe.mpr (Finset.mem_union_left _ ?_),
              hGxy.ne⟩
            refine Finset.mem_image.mpr ⟨s(x, y), Finset.mem_sdiff.mpr
              ⟨SimpleGraph.mem_edgeFinset.mpr hxy, ?_⟩, rfl⟩
            simp [nonDirEdges, hGxy]
          · have heND : s(x, y) ∈ nonDirEdges :=
              Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hxy, by simpa using hGxy⟩
            let c := (hex_bridge s(x, y) heND).choose
            have hc_used : c ∈ usedComps :=
              Finset.mem_biUnion.mpr ⟨s(x, y), heND, by simp [bridgeComp, heND, c]⟩
            obtain ⟨hx_in, hy_in⟩ := (hex_bridge s(x, y) heND).choose_spec x y rfl
            exact ((hcomp_build c).choose_spec.2.2.2.1 hc_used x.1 hx_in y.1 hy_in).mono
              (hcomp_sub c)
        exact hstep.trans ihp
    have hto_A : ∀ x : V, ∃ a : {z : V // z ∈ A}, T.Reachable x a.1 := fun x ↦ by
      by_cases hxA : x ∈ A
      · exact ⟨⟨x, hxA⟩, SimpleGraph.Reachable.refl _⟩
      · let c := H.connectedComponentMk ⟨x, hxA⟩
        have hxS : x ∈ S c := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxA, rfl⟩
        obtain ⟨a, haA, hxa⟩ := (hcomp_build c).choose_spec.2.2.1 x hxS
        exact ⟨⟨a, haA⟩, hxa.mono (hcomp_sub c)⟩
    have : Nonempty V := hconn.nonempty
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨a, ha⟩ := hto_A x
    obtain ⟨b, hb⟩ := hto_A y
    exact ha.trans ((hA_reach a b).trans hb.symm)
  have hT_tree : T.IsTree :=
    (SimpleGraph.isTree_iff_connected_and_card (G := T)).mpr
      ⟨hT_conn, by rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        ← SimpleGraph.edgeFinset_card]⟩
  -- Lower bound `(leaves T).card` by summing over unused components `c ∉ usedComps`!
  have hdeg_in_comp : ∀ (c : H.ConnectedComponent) (x : V), x ∈ S c →
      T.degree x = ((compE c).filter fun e ↦ x ∈ e).card := by
    intro c x hxS
    rw [← SimpleGraph.card_incidenceFinset_eq_degree]
    congr 1; ext e
    rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet, Set.mem_ofPred_eq,
      ← SimpleGraph.mem_edgeFinset, hT_edgeFinset, Finset.mem_filter]
    constructor
    · rintro ⟨he, hxe⟩
      refine ⟨?_, hxe⟩
      rcases Finset.mem_union.mp he with hdir | hbi
      · obtain ⟨e', -, rfl⟩ := Finset.mem_image.mp hdir
        induction e' using Sym2.ind with
        | _ a b =>
          rw [show Sym2.map Subtype.val s(a, b) = s(a.1, b.1) from rfl, Sym2.mem_iff] at hxe
          rcases hxe with rfl | rfl
          · exact (Finset.disjoint_left.mp (hS_disj_A c) hxS a.2).elim
          · exact (Finset.disjoint_left.mp (hS_disj_A c) hxS b.2).elim
      · obtain ⟨c', -, hec'⟩ := Finset.mem_biUnion.mp hbi
        by_cases hcc : c' = c
        · exact hcc ▸ hec'
        · obtain ⟨_, _, _, _, hy⟩ := (hcomp_build c').choose_spec.1 e hec'
          rcases hy x hxe with hxc' | hxA
          · exact (Finset.disjoint_left.mp (hS_disj c c' (Ne.symm hcc)) hxS hxc').elim
          · exact (Finset.disjoint_left.mp (hS_disj_A c) hxS hxA).elim
    · rintro ⟨hec, hxe⟩
      exact ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, hec⟩), hxe⟩
  have hleaves_ge : (goodVertices G).card + 2 ≤ (leaves T).card + 3 * A.card := by
    have hdisj_sub : (Finset.univ \ usedComps).biUnion (fun c ↦ S c ∩ leaves T) ⊆ leaves T := by
      intro x hx
      obtain ⟨_, -, hx'⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_inter.mp hx').2
    have hsum_unused : ∑ c ∈ Finset.univ \ usedComps, (S c ∩ goodVertices G).card ≤
        (leaves T).card := by
      calc ∑ c ∈ Finset.univ \ usedComps, (S c ∩ goodVertices G).card
          ≤ ∑ c ∈ Finset.univ \ usedComps, (S c ∩ leaves T).card := by
            refine Finset.sum_le_sum fun c hc ↦ ?_
            have hnot : c ∉ usedComps := (Finset.mem_sdiff.mp hc).2
            have hle := (hcomp_build c).choose_spec.2.2.2.2 hnot
            have heq : (S c).filter (fun x ↦ ((compE c).filter fun e ↦ x ∈ e).card = 1) =
                S c ∩ leaves T := by
              ext x; simp only [Finset.mem_filter, Finset.mem_inter, mem_leaves]
              exact ⟨fun ⟨hxS, hd⟩ ↦ ⟨hxS, by rwa [hdeg_in_comp c x hxS]⟩,
                fun ⟨hxS, hd⟩ ↦ ⟨hxS, by rwa [← hdeg_in_comp c x hxS]⟩⟩
            rwa [heq] at hle
        _ = ((Finset.univ \ usedComps).biUnion fun c ↦ S c ∩ leaves T).card :=
            (Finset.card_biUnion fun c₁ _ c₂ _ hne ↦
              Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
                (hS_disj c₁ c₂ hne)).symm
        _ ≤ (leaves T).card := Finset.card_le_card hdisj_sub
    have hsum_split : (∑ c ∈ Finset.univ \ usedComps, (S c ∩ goodVertices G).card) +
        (∑ c ∈ usedComps, (S c ∩ goodVertices G).card) =
        ∑ c : H.ConnectedComponent, (S c ∩ goodVertices G).card := by
      rw [Finset.sum_sdiff (Finset.subset_univ usedComps)]
    have hused_good : ∑ c ∈ usedComps, (S c ∩ goodVertices G).card ≤ 2 * usedComps.card := by
      calc ∑ c ∈ usedComps, (S c ∩ goodVertices G).card
          ≤ ∑ _c ∈ usedComps, 2 := Finset.sum_le_sum fun c _ ↦ hS_good_le2 c
        _ = 2 * usedComps.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hA_le_g : A.card ≤ (goodVertices G).card :=
      Finset.card_le_card (deg3Vertices_subset_goodVertices G)
    have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr hAne
    omega
  have hT_le_M : (leaves T).card ≤ maxLeafNum G := leaves_card_le_maxLeafNum ⟨hTle, hT_tree⟩
  omega

omit [DecidableRel G.Adj] in
/-- Every finite connected graph admits a `2`-approximate maximum-leaf spanning tree. -/
theorem exists_twoApproxMaxLeaf (hconn : G.Connected) :
    ∃ (T : SimpleGraph V) (_ : DecidableRel T.Adj), IsTwoApproxMaxLeaf G T := by
  obtain ⟨T, instT, hST, hcard⟩ := exists_spanningTree_card_leaves_eq_maxLeafNum hconn
  exact ⟨T, instT, hST, by omega⟩

/-- **Lemma 4** (`\label{lem:leaves}`, `main.tex:667-671`): any `2`-approximate maximum-leaf
spanning tree `T` of a connected graph `G` (`|V| ≥ 2`) with `g = (goodVertices G).card` good
vertices has at least `max (g / 50 + 0.5) 2` leaves. -/
theorem twoApproxMaxLeaf_leaves_ge {T : SimpleGraph V} [DecidableRel T.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (hT : IsTwoApproxMaxLeaf G T) :
    max (((goodVertices G).card : ℝ) / 50 + (1 / 2 : ℝ)) 2 ≤ ((leaves T).card : ℝ) := by
  refine max_le ?_ ?_
  · have h1 : (goodVertices G).card + 25 ≤ 25 * maxLeafNum G :=
      maxLeafNum_ge_good_div_25_add_one G hconn hcard
    have h2 : maxLeafNum G ≤ 2 * (leaves T).card := hT.2
    have h50 : ((goodVertices G).card : ℝ) + 25 ≤ 50 * ((leaves T).card : ℝ) := by
      exact_mod_cast (by omega : (goodVertices G).card + 25 ≤ 50 * (leaves T).card)
    linarith
  · exact_mod_cast two_le_leaves_card_of_isTree hT.1.2 hcard

/-! ### Primitive-Path Decomposition of `V \ (deg3Vertices G ∪ {s})` (for Lemma 6) -/

/-- Decompose all degree-`≤ 2` non-seed vertices `V \ (deg3Vertices G ∪ {s})` of a connected graph
`G` (`|V| ≥ 2`) into a list of `IsPathSegment G {s}`s:
- at most `(goodVertices G \ deg3Vertices G).card + 1` segments when `deg3Vertices G` is nonempty;
- at most `2` segments when `deg3Vertices G = ∅` (paths and cycles). -/
theorem exists_primitivePath_decomp [DecidableEq V] (hconn : G.Connected) (s : V) :
    ∃ segs : List (List V),
      (∀ ps ∈ segs, IsPathSegment G {s} ps) ∧
      (∀ v : V, v ∉ deg3Vertices G → v ≠ s → ∃ ps ∈ segs, v ∈ ps) ∧
      ((deg3Vertices G).Nonempty → segs.length ≤ (goodVertices G \ deg3Vertices G).card + 1) ∧
      (deg3Vertices G = ∅ → segs.length ≤ 2) := by
  classical
  -- Helper: split any `Nodup` degree-`≤ 2` chain `ps` around `s` into `≤ 2` `IsPathSegment G {s}`s.
  have hsplit_s : ∀ ps : List V, ps.Nodup → ps.IsChain G.Adj →
      (∀ x ∈ ps, G.degree x ≤ 2) → s ∈ ps →
      ∃ p₁ p₂ : List V, IsPathSegment G {s} p₁ ∧ IsPathSegment G {s} p₂ ∧
        ∀ x ∈ ps, x ≠ s → x ∈ p₁ ∨ x ∈ p₂ := by
    intro ps hnd hch hdeg hs
    obtain ⟨p₁, p₂, heq⟩ := List.append_of_mem hs
    have hnd' : (p₁ ++ s :: p₂).Nodup := heq ▸ hnd
    have hch' : (p₁ ++ s :: p₂).IsChain G.Adj := heq ▸ hch
    have hnd1 : p₁.Nodup := (List.nodup_append.mp hnd').1
    have hnd2' : (s :: p₂).Nodup := (List.nodup_append.mp hnd').2.1
    have hnd2 : p₂.Nodup := (List.nodup_cons.mp hnd2').2
    have hs_not1 : s ∉ p₁ := fun hm ↦ (List.nodup_append.mp hnd').2.2 s hm s (by simp) rfl
    have hs_not2 : s ∉ p₂ := (List.nodup_cons.mp hnd2').1
    have hch1 : p₁.IsChain G.Adj := isChain_append_left hch'
    have hch2 : p₂.IsChain G.Adj := List.IsChain.tail (isChain_append_right hch')
    have hp₁ : IsPathSegment G {s} p₁ :=
      { nodup := hnd1
        disjoint_seed := fun v hv hvs ↦ hs_not1 (Finset.mem_singleton.mp hvs ▸ hv)
        chain := hch1
        deg_le_two := fun v hv ↦ hdeg v (heq ▸ List.mem_append_left _ hv) }
    have hp₂ : IsPathSegment G {s} p₂ :=
      { nodup := hnd2
        disjoint_seed := fun v hv hvs ↦ hs_not2 (Finset.mem_singleton.mp hvs ▸ hv)
        chain := hch2
        deg_le_two := fun v hv ↦
          hdeg v (heq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hv)) }
    refine ⟨p₁, p₂, hp₁, hp₂, fun x hx hxs ↦ ?_⟩
    rw [heq, List.mem_append, List.mem_cons] at hx
    rcases hx with h1 | rfl | h2
    · exact Or.inl h1
    · exact (hxs rfl).elim
    · exact Or.inr h2
  let A : Finset V := deg3Vertices G
  by_cases hAemp : A = ∅
  · have hdeg2 : ∀ v : V, G.degree v ≤ 2 := fun v ↦ by
      have hv : v ∉ A := by simp [hAemp]
      rw [mem_deg3Vertices] at hv; omega
    obtain ⟨ps, _, hnd, hch, hcov⟩ := exists_hamiltonian_path_of_deg_le_two G hconn hdeg2
    obtain ⟨p₁, p₂, hp₁, hp₂, hsplit⟩ := hsplit_s ps hnd hch (fun x _ ↦ hdeg2 x) (hcov s)
    refine ⟨[p₁, p₂], ?_, ?_, fun hne ↦ (hne.ne_empty hAemp).elim, fun _ ↦ by simp⟩
    · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> assumption
    · intro v _ hvs
      rcases hsplit v (hcov v) hvs with h1 | h2
      · exact ⟨p₁, by simp, h1⟩
      · exact ⟨p₂, by simp, h2⟩
  · have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAemp
    let H := G.induce {v : V | v ∉ A}
    let S (c : H.ConnectedComponent) : Finset V :=
      Finset.univ.filter fun v ↦ ∃ h : v ∉ A, H.connectedComponentMk ⟨v, h⟩ = c
    have hS_iff : ∀ c v, v ∈ S c ↔ ∃ h : v ∉ A, H.connectedComponentMk ⟨v, h⟩ = c := fun c v ↦ by
      simp [S]
    let pdata (c : H.ConnectedComponent) : CompPathData G A (S c) :=
      (exists_compPathData G hconn rfl hAne c (S c) (hS_iff c)).some
    -- Every component `c` contains at least one good vertex outside `A` (`ps[0]` touches `a₁ ∈ A`),
    -- so `Fintype.card H.ConnectedComponent ≤ (goodVertices G \ A).card`.
    have hcomp_card :
        Fintype.card H.ConnectedComponent ≤ (goodVertices G \ deg3Vertices G).card := by
      have hhead_mem : ∀ c : H.ConnectedComponent,
          (pdata c).ps[0]'(List.length_pos_of_ne_nil (pdata c).hne) ∈ S c := fun c ↦
        (Finset.ext_iff.mp (pdata c).hfin _).mp
          (List.mem_toFinset.mpr (List.getElem_mem (List.length_pos_of_ne_nil (pdata c).hne)))
      have hinj : ∀ c : H.ConnectedComponent,
          (pdata c).ps[0]'(List.length_pos_of_ne_nil (pdata c).hne) ∈
            goodVertices G \ deg3Vertices G := fun c ↦ by
        refine Finset.mem_sdiff.mpr ⟨mem_goodVertices.mpr (Or.inr
          ⟨(pdata c).a₁, (pdata c).ha₁_adj, mem_deg3Vertices.mp (pdata c).ha₁A⟩),
          ((hS_iff c _).mp (hhead_mem c)).1⟩
      rw [← Finset.card_univ]
      refine Finset.card_le_card_of_injOn
        (fun c ↦ (pdata c).ps[0]'(List.length_pos_of_ne_nil (pdata c).hne))
        (fun c _ ↦ Finset.mem_coe.mpr (hinj c)) ?_
      intro c₁ _ c₂ _ heq
      have h1 := hhead_mem c₁
      have h2 := hhead_mem c₂
      have h2' : (pdata c₁).ps[0]'(List.length_pos_of_ne_nil (pdata c₁).hne) ∈ S c₂ := by
        simpa [heq] using h2
      obtain ⟨_, hc1⟩ := (hS_iff c₁ _).mp h1
      obtain ⟨_, hc2⟩ := (hS_iff c₂ _).mp h2'
      exact hc1.symm.trans hc2
    have hdeg_c : ∀ c (x : V), x ∈ (pdata c).ps → G.degree x ≤ 2 := fun c x hx ↦ by
      have hxS : x ∈ S c := (Finset.ext_iff.mp (pdata c).hfin x).mp (List.mem_toFinset.mpr hx)
      have hxnotA : x ∉ A := ((hS_iff c x).mp hxS).1
      rw [mem_deg3Vertices] at hxnotA; omega
    let comps : List H.ConnectedComponent := Finset.univ.toList
    have hcomps_len : comps.length = Fintype.card H.ConnectedComponent := by
      rw [Finset.length_toList, Finset.card_univ]
    by_cases hsA : s ∈ A
    · refine ⟨comps.map (fun c ↦ (pdata c).ps), ?_, ?_, ?_, fun h ↦ (hAemp h).elim⟩
      · intro ps hps
        obtain ⟨c, -, rfl⟩ := List.mem_map.mp hps
        exact
          { nodup := (pdata c).hnodup
            disjoint_seed := fun v hv hvs ↦
              ((hS_iff c v).mp ((Finset.ext_iff.mp (pdata c).hfin v).mp
                (List.mem_toFinset.mpr hv))).1
                (Finset.mem_singleton.mp hvs ▸ hsA)
            chain := (pdata c).hch
            deg_le_two := hdeg_c c }
      · intro v hvA _
        let c := H.connectedComponentMk ⟨v, hvA⟩
        refine ⟨(pdata c).ps, List.mem_map.mpr ⟨c, Finset.mem_toList.mpr (Finset.mem_univ c), rfl⟩,
          ?_⟩
        exact List.mem_toFinset.mp
          ((Finset.ext_iff.mp (pdata c).hfin v).mpr ((hS_iff c v).mpr ⟨hvA, rfl⟩))
      · intro _
        rw [List.length_map, hcomps_len]; omega
    · -- `s ∉ A`: split only the unique component `c₀` containing `s`!
      let c₀ : H.ConnectedComponent := H.connectedComponentMk ⟨s, hsA⟩
      have hs_in_c₀ : s ∈ (pdata c₀).ps :=
        List.mem_toFinset.mp
          ((Finset.ext_iff.mp (pdata c₀).hfin s).mpr ((hS_iff c₀ s).mpr ⟨hsA, rfl⟩))
      obtain ⟨p₁, p₂, hp₁, hp₂, hsplit⟩ :=
        hsplit_s (pdata c₀).ps (pdata c₀).hnodup (pdata c₀).hch (hdeg_c c₀) hs_in_c₀
      let otherComps : List H.ConnectedComponent := (Finset.univ.erase c₀).toList
      have hother_len : otherComps.length = Fintype.card H.ConnectedComponent - 1 := by
        rw [Finset.length_toList, Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ]
      refine ⟨p₁ :: p₂ :: otherComps.map (fun c ↦ (pdata c).ps), ?_, ?_, ?_,
        fun h ↦ (hAemp h).elim⟩
      · intro ps hps
        simp only [List.mem_cons, List.mem_map] at hps
        rcases hps with rfl | rfl | ⟨c, hc, rfl⟩
        · exact hp₁
        · exact hp₂
        · have hne : c ≠ c₀ := (Finset.mem_erase.mp (Finset.mem_toList.mp hc)).1
          exact
            { nodup := (pdata c).hnodup
              disjoint_seed := fun v hv hvs ↦ by
                have hvs' : v = s := Finset.mem_singleton.mp hvs
                subst hvs'
                have hvS : v ∈ S c :=
                  (Finset.ext_iff.mp (pdata c).hfin v).mp (List.mem_toFinset.mpr hv)
                exact hne ((hS_iff c v).mp hvS).2.symm
              chain := (pdata c).hch
              deg_le_two := hdeg_c c }
      · intro v hvA hvs
        let c := H.connectedComponentMk ⟨v, hvA⟩
        have hv_mem : v ∈ (pdata c).ps :=
          List.mem_toFinset.mp
            ((Finset.ext_iff.mp (pdata c).hfin v).mpr ((hS_iff c v).mpr ⟨hvA, rfl⟩))
        by_cases hcc : c = c₀
        · rcases hsplit v (hcc ▸ hv_mem) hvs with h1 | h2
          · exact ⟨p₁, by simp, h1⟩
          · exact ⟨p₂, by simp, h2⟩
        · refine ⟨(pdata c).ps, ?_, hv_mem⟩
          simp only [List.mem_cons, List.mem_map]
          exact Or.inr (Or.inr ⟨c, Finset.mem_toList.mpr (Finset.mem_erase.mpr
            ⟨hcc, Finset.mem_univ c⟩), rfl⟩)
      · intro _
        have hpos_c : 1 ≤ Fintype.card H.ConnectedComponent := Fintype.card_pos_iff.mpr ⟨c₀⟩
        simp only [List.length_cons, List.length_map, hother_len]
        omega

end GoodVertexLeafBound

end Papers.arxiv_0902_3485
