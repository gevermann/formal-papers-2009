module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deeparnab Chakrabarty, Jochen Koenemann,
   David Pritchard, "Hypergraphic LP Relaxations for Steiner Trees", arXiv:0910.0281,
   https://arxiv.org/abs/0910.0281. Original paper copyright (c) 2009 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0910_0281.Defs
public import TauCeti.Data.Finset.Laminar
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Directed Hypergraph vs. Bidirected Cut Relaxation (`lem:simple`, `lemma:3lps`)

This module proves that every connected Steiner tree instance admits feasible solutions to `(D)`
and `(B)`, formalizes Lemma `lem:simple` (Polzin & Vahdati Daneshmand, `main.tex:620-635`):
$\mathrm{OPT}(\mathcal{B}) \le \mathrm{OPT}(\mathcal{D})$, and proves Lemma `lemma:3lps`
(`main.tex:1257-1273`): `(D_D)` admits a laminar optimal dual solution.

## Main results

* `Papers.«arxiv-0910.0281».exists_feasibleD`: feasibility of the directed hypergraph LP `(D)`.
* `Papers.«arxiv-0910.0281».exists_feasibleB`: feasibility of the bidirected cut LP `(B)`.
* `Papers.«arxiv-0910.0281».optB_le_optD`: Lemma `lem:simple`,
  $\mathrm{OPT}(\mathcal{B}) \le \mathrm{OPT}(\mathcal{D})$.
* `Papers.«arxiv-0910.0281».exists_opt_laminar_DD`: Lemma `lemma:3lps`, existence of a laminar
  optimal dual solution to `(D_D)`.
-/

public section

namespace Papers.arxiv_0910_0281

open Finset SimpleGraph Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Directing a full component `F` towards a terminal `i ∈ K` produces a set of arcs forming an
in-arborescence rooted at `i` of total cost equal to `F.cost`, and leaving every set `U` containing
some terminal of `K` and omitting `i`. -/
private theorem exists_arborescence_of_fullComponent (inst : SteinerInstance V)
    {K : Finset inst.Terminal} (F : inst.FullComponent K) (i : inst.Terminal) (hi : i ∈ K) :
    ∃ A : Finset (Arc inst),
      (∑ a ∈ A, inst.cost s(a.src, a.dst) = F.cost) ∧
      ∀ U : Finset V, (∃ t ∈ K, t.1 ∈ U) → i.1 ∉ U → ∃ a ∈ A, arcLeaves U a := by
  classical
  let _ : Fintype (Arc inst) := Fintype.ofFinite _
  let V' : Set V := (F.verts : Set V)
  have hiV : i.1 ∈ V' := F.liftTermSet_subset_verts ((inst.mem_liftTermSet K i.1).mpr ⟨i.2, hi⟩)
  let root' : V' := ⟨i.1, hiV⟩
  let parent : V' → V' := F.isTree.parent root'
  let A : Finset (Arc inst) :=
    Finset.univ.filter fun a =>
      ∃ (hu : a.src ∈ V') (hv : a.dst ∈ V'),
        (⟨a.src, hu⟩ : V') ≠ root' ∧ parent ⟨a.src, hu⟩ = ⟨a.dst, hv⟩
  refine ⟨A, ?_, ?_⟩
  · rw [F.cost_eq_subgraphCost, inst.subgraphCost_eq_sum]
    have hmemA : ∀ a : Arc inst, a ∈ A ↔
        ∃ (hu : a.src ∈ V') (hv : a.dst ∈ V'),
          (⟨a.src, hu⟩ : V') ≠ root' ∧ parent ⟨a.src, hu⟩ = ⟨a.dst, hv⟩ := by
      intro a; simp [A]
    have hmap_mem : ∀ a ∈ A, s(a.src, a.dst) ∈ F.tree.edgeFinset := by
      intro a ha
      obtain ⟨hu, hv, hne, hpar⟩ := (hmemA a).mp ha
      have hadj : (F.tree.induce V').Adj ⟨a.src, hu⟩ ⟨a.dst, hv⟩ := by
        rw [← hpar]
        exact F.isTree.adj_parent root' hne
      rw [SimpleGraph.mem_edgeFinset]
      exact hadj
    have hmap_inj : Set.InjOn (fun a : Arc inst => s(a.src, a.dst)) (A : Set (Arc inst)) := by
      intro a ha b hb heq
      obtain ⟨hau, hav, hane, hap⟩ := (hmemA a).mp ha
      obtain ⟨hbu, hbv, hbne, hbp⟩ := (hmemA b).mp hb
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Arc.ext h1 h2
      · have hlen1 := F.isTree.length_pathTo_parent root' hane
        have hlen2 := F.isTree.length_pathTo_parent root' hbne
        change (F.isTree.pathTo root' (parent ⟨a.src, hau⟩)).length + 1 =
            (F.isTree.pathTo root' ⟨a.src, hau⟩).length at hlen1
        change (F.isTree.pathTo root' (parent ⟨b.src, hbu⟩)).length + 1 =
            (F.isTree.pathTo root' ⟨b.src, hbu⟩).length at hlen2
        have hu1 : (⟨b.src, hbu⟩ : V') = ⟨a.dst, hav⟩ := Subtype.ext h2.symm
        have hv1 : (⟨b.dst, hbv⟩ : V') = ⟨a.src, hau⟩ := Subtype.ext h1.symm
        rw [hap] at hlen1
        rw [hbp, hu1, hv1] at hlen2
        omega
    have hmap_surj : (A.image fun a : Arc inst => s(a.src, a.dst)) = F.tree.edgeFinset := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Finset.mem_image, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        constructor
        · rintro ⟨a, ha, heq⟩
          have := hmap_mem a ha
          rw [SimpleGraph.mem_edgeFinset, heq] at this
          exact this
        · intro huv
          obtain ⟨huV, hvV⟩ := F.tree_supported u v huv
          have hind : (F.tree.induce V').Adj ⟨u, huV⟩ ⟨v, hvV⟩ := huv
          rw [F.isTree.adj_iff_parent root'] at hind
          rcases hind with ⟨hne, hpar⟩ | ⟨hne, hpar⟩
          · refine ⟨⟨u, v, F.tree_le huv⟩, (hmemA _).mpr ⟨huV, hvV, hne, hpar⟩, rfl⟩
          · refine ⟨⟨v, u, F.tree_le huv.symm⟩, (hmemA _).mpr ⟨hvV, huV, hne, hpar⟩,
              Sym2.eq_swap⟩
    rw [← hmap_surj, Finset.sum_image (fun a ha b hb h => hmap_inj ha hb h)]
  · intro U ⟨t, htK, htU⟩ hiU
    have htV : t.1 ∈ V' := F.liftTermSet_subset_verts ((inst.mem_liftTermSet K t.1).mpr ⟨t.2, htK⟩)
    suffices ∀ n (x : V'), (F.isTree.pathTo root' x).length = n → x.1 ∈ U →
        ∃ a ∈ A, arcLeaves U a from
      this _ ⟨t.1, htV⟩ rfl htU
    intro n
    induction n with
    | zero =>
      intro x hlen hxU
      have hnil := SimpleGraph.Walk.eq_of_length_eq_zero hlen
      rw [hnil] at hxU
      exact absurd hxU hiU
    | succ k ih =>
      intro x hlen hxU
      have hne : x ≠ root' := by
        intro h
        subst h
        simp [SimpleGraph.IsTree.pathTo_self] at hlen
      let y : V' := parent x
      have hadj : F.tree.Adj x.1 y.1 := F.isTree.adj_parent root' hne
      by_cases hyU : y.1 ∈ U
      · have hlen' : (F.isTree.pathTo root' y).length = k := by
          have hstep := F.isTree.length_pathTo_parent root' hne
          change (F.isTree.pathTo root' y).length + 1 = (F.isTree.pathTo root' x).length at hstep
          omega
        exact ih y hlen' hyU
      · refine ⟨⟨x.1, y.1, F.tree_le hadj⟩, ?_, (arcLeaves_iff U _).mpr ⟨hxU, hyU⟩⟩
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨x.2, y.2, hne, rfl⟩

/-- Split a simple path `w` ending at a terminal `r` at its first terminal vertex. -/
private theorem split_path_at_first_terminal (inst : SteinerInstance V) :
    ∀ {x r : V} (_hr : r ∈ inst.terminals) (w : inst.graph.Walk x r), w.IsPath →
      ∃ (y : V) (_ : y ∈ inst.terminals)
        (w₁ : inst.graph.Walk x y) (w₂ : inst.graph.Walk y r),
        w₁.IsPath ∧ w₂.IsPath ∧
        w₁.length + w₂.length = w.length ∧
        (∀ z ∈ w₁.support, z ≠ y → z ∉ inst.terminals) ∧
        (∀ z ∈ w₁.support, z ∈ w.support) := by
  intro x r hr w hw
  induction w with
  | nil =>
    exact ⟨_, hr, .nil, .nil, .nil, .nil, by simp,
      fun z hz hne => by
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
        exact absurd hz hne,
      fun z hz => by simpa using hz⟩
  | @cons x b r' hxb w' ihw =>
    by_cases hx : x ∈ inst.terminals
    · exact ⟨x, hx, .nil, .cons hxb w', .nil, hw, by simp,
        fun z hz hne => by
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
          exact absurd hz hne,
        fun z hz => by
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
          subst hz; exact SimpleGraph.Walk.start_mem_support _⟩
    · obtain ⟨y, hy, w₁, w₂, hw₁, hw₂, hsum, hinter, hsub⟩ := ihw hr hw.of_cons
      refine ⟨y, hy, .cons hxb w₁, w₂, ?_, hw₂, by simp; omega, ?_, ?_⟩
      · refine SimpleGraph.Walk.IsPath.cons hw₁ fun hmem => ?_
        have hnd := hw.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 (hsub _ hmem)
      · intro z hz hne
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact hx
        · exact hinter z hz hne
      · intro z hz
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz ⊢
        rcases hz with rfl | hz
        · exact Or.inl rfl
        · exact Or.inr (hsub z hz)

omit [Fintype V] in
/-- The subgraph induced by the edges of a walk connects its start to every vertex in its
support. -/
private theorem walk_edges_reachable (G : SimpleGraph V) :
    ∀ {x₁ x₂ : V} (w : G.Walk x₁ x₂) {z : V} (hz : z ∈ w.support),
      ((SimpleGraph.fromEdgeSet (w.edges.toFinset : Set (Sym2 V))).induce
        (w.support.toFinset : Set V)).Reachable
        ⟨x₁, List.mem_toFinset.mpr w.start_mem_support⟩
        ⟨z, List.mem_toFinset.mpr hz⟩ := by
  intro x₁ x₂ w
  induction w with
  | nil =>
    intro z hz
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    subst hz
    exact SimpleGraph.Reachable.refl _
  | @cons x₁ x₂ x₃ h₁₂ w' ihw =>
    intro z hz
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact SimpleGraph.Reachable.refl _
    · have hstep : ((SimpleGraph.fromEdgeSet
          ((SimpleGraph.Walk.cons h₁₂ w').edges.toFinset : Set (Sym2 V))).induce
          ((SimpleGraph.Walk.cons h₁₂ w').support.toFinset : Set V)).Adj
          ⟨x₁, List.mem_toFinset.mpr (by simp)⟩
          ⟨x₂, List.mem_toFinset.mpr (by simp [SimpleGraph.Walk.start_mem_support])⟩ := by
        simp [SimpleGraph.fromEdgeSet_adj, h₁₂.ne]
      let f : ((SimpleGraph.fromEdgeSet (w'.edges.toFinset : Set (Sym2 V))).induce
          (w'.support.toFinset : Set V)) →g
          ((SimpleGraph.fromEdgeSet
            ((SimpleGraph.Walk.cons h₁₂ w').edges.toFinset : Set (Sym2 V))).induce
            ((SimpleGraph.Walk.cons h₁₂ w').support.toFinset : Set V)) :=
        { toFun := fun v => ⟨v.1, List.mem_toFinset.mpr
            (List.mem_cons_of_mem x₁ (List.mem_toFinset.mp v.2))⟩
          map_rel' := by
            intro u v huv
            simp only [SimpleGraph.induce_adj, SimpleGraph.fromEdgeSet_adj,
              Finset.mem_coe, List.mem_toFinset, SimpleGraph.Walk.edges_cons,
              List.mem_cons] at huv ⊢
            exact ⟨Or.inr huv.1, huv.2⟩ }
      exact hstep.reachable.trans ((ihw hz).map f)

/-- Every connected Steiner tree instance has a feasible solution to `(D)`. -/
theorem exists_feasibleD (inst : SteinerInstance V) :
    ∃ x : DirHyperedge inst.hyperedges → ℝ, IsFeasibleD inst.rootTerm inst.hyperedges x := by
  classical
  refine ⟨fun _ => 1, isFeasibleD_iff.mpr ⟨fun _ => zero_le_one, fun U => ?_⟩⟩
  obtain ⟨t₀, ht₀U⟩ := U.2.1
  have hreach : inst.graph.Reachable t₀.1 inst.root :=
    inst.connected t₀.1 t₀.2 inst.root inst.root_mem
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  have hex : ∃ (u v : inst.Terminal), u ∈ U.1 ∧ v ∉ U.1 ∧
      Nonempty (inst.FullComponent {u, v}) := by
    suffices ∀ {a : V} (ha : a ∈ inst.terminals) (haU : (⟨a, ha⟩ : inst.Terminal) ∈ U.1)
        (q : inst.graph.Walk a inst.root), q.IsPath →
        ∃ (u v : inst.Terminal), u ∈ U.1 ∧ v ∉ U.1 ∧ Nonempty (inst.FullComponent {u, v}) from
      this t₀.2 ht₀U p hp
    intro a ha haU q hq
    induction hlen : q.length using Nat.strong_induction_on generalizing a with
    | _ n ih =>
      cases q with
      | nil =>
        have hreq : (⟨inst.root, ha⟩ : inst.Terminal) = inst.rootTerm :=
          Subtype.ext inst.rootTerm_val.symm
        rw [hreq] at haU
        exact absurd haU U.2.2
      | @cons _ b _ hab q' =>
        obtain ⟨y, hy, w₁, w₂, hw₁, hw₂, hsum, hinter, hsub⟩ :=
          split_path_at_first_terminal inst inst.root_mem q' hq.of_cons
        by_cases hyU : (⟨y, hy⟩ : inst.Terminal) ∈ U.1
        · exact ih w₂.length (by simp only [SimpleGraph.Walk.length_cons] at hlen; omega)
            hy hyU w₂ hw₂ rfl
        · let seg : inst.graph.Walk a y := .cons hab w₁
          have hseg_path : seg.IsPath := by
            refine SimpleGraph.Walk.IsPath.cons hw₁ fun hmem => ?_
            have hnd := hq.support_nodup
            simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1 (hsub _ hmem)
          let H : SimpleGraph V := SimpleGraph.fromEdgeSet (seg.edges.toFinset : Set (Sym2 V))
          have hH_adj : ∀ u v, H.Adj u v ↔ s(u, v) ∈ seg.edges := by
            intro u v
            simp only [H, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, List.mem_toFinset,
              and_iff_left_iff_imp]
            intro he
            exact (seg.adj_of_mem_edges he).ne
          have hH_le : H ≤ inst.graph := fun u v huv =>
            seg.adj_of_mem_edges ((hH_adj u v).mp huv)
          have hH_supp : ∀ u v, H.Adj u v →
              u ∈ seg.support.toFinset ∧ v ∈ seg.support.toFinset := by
            intro u v huv
            have he := (hH_adj u v).mp huv
            exact ⟨List.mem_toFinset.mpr (seg.fst_mem_support_of_mem_edges he),
              List.mem_toFinset.mpr (seg.snd_mem_support_of_mem_edges he)⟩
          have : Nonempty (seg.support.toFinset : Set V) :=
            ⟨⟨a, List.mem_toFinset.mpr seg.start_mem_support⟩⟩
          have hH_conn : (H.induce (seg.support.toFinset : Set V)).Connected := by
            refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_⟩
            have hu' := walk_edges_reachable inst.graph seg (List.mem_toFinset.mp hu)
            have hv' := walk_edges_reachable inst.graph seg (List.mem_toFinset.mp hv)
            exact hu'.symm.trans hv'
          have hcard_v : Nat.card (seg.support.toFinset : Set V) = seg.length + 1 := by
            rw [Nat.card_coe_set_eq, Set.ncard_coe_finset,
              List.toFinset_card_of_nodup hseg_path.support_nodup,
              SimpleGraph.Walk.length_support]
          have hcard_e : Nat.card (H.induce (seg.support.toFinset : Set V)).edgeSet ≤
              seg.length := by
            have hle : (H.induce (seg.support.toFinset : Set V)).edgeFinset.card ≤
                seg.edges.toFinset.card := by
              refine Finset.card_le_card_of_injOn (fun e => Sym2.map Subtype.val e) ?_ ?_
              · intro e he
                induction e using Sym2.ind with
                | _ u v =>
                  simp only [Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
                    SimpleGraph.induce_adj] at he
                  simp only [Finset.mem_coe, List.mem_toFinset]
                  exact (hH_adj u.1 v.1).mp he
              · intro e₁ _ e₂ _ h
                exact Sym2.map.injective Subtype.val_injective h
            calc Nat.card (H.induce (seg.support.toFinset : Set V)).edgeSet
                = (H.induce (seg.support.toFinset : Set V)).edgeFinset.card := by
                  rw [Nat.card_coe_set_eq, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
              _ ≤ seg.edges.toFinset.card := hle
              _ ≤ seg.edges.length := List.toFinset_card_le _
              _ = seg.length := SimpleGraph.Walk.length_edges seg
          have hH_tree : (H.induce (seg.support.toFinset : Set V)).IsTree := by
            have hge : Nat.card (seg.support.toFinset : Set V) ≤
                Nat.card (H.induce (seg.support.toFinset : Set V)).edgeSet + 1 := by
              obtain ⟨T, hTle, hTtree⟩ := hH_conn.exists_isTree_le
              have hTeq := (SimpleGraph.isTree_iff_connected_and_card.mp hTtree).2
              have hTe : Nat.card T.edgeSet ≤
                  Nat.card (H.induce (seg.support.toFinset : Set V)).edgeSet := by
                rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
                exact Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hTle) (Set.toFinite _)
              omega
            rw [SimpleGraph.isTree_iff_connected_and_card]
            exact ⟨hH_conn, by omega⟩
          have hdeg_end : ∀ t ∈ ({a, y} : Finset V), ∀ u v, H.Adj t u → H.Adj t v → u = v := by
            have hstart : ∀ {x₁ x₂ : V} (w : inst.graph.Walk x₁ x₂), w.IsPath →
                ∀ u v, s(x₁, u) ∈ w.edges → s(x₁, v) ∈ w.edges → u = v := by
              intro x₁ x₂ w hw u v hu hv
              cases w with
              | nil => simp at hu
              | @cons _ z _ hxz w' =>
                have hnd := hw.support_nodup
                simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
                have hnot : ∀ e ∈ w'.edges, x₁ ∉ e := fun e he hx₁ =>
                  hnd.1 (SimpleGraph.Walk.mem_support_of_mem_edges he hx₁)
                simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hu hv
                rcases hu with hu | hu
                · rcases hv with hv | hv
                  · rw [Sym2.eq_iff] at hu hv
                    rcases hu with ⟨_, rfl⟩ | ⟨h1, _⟩
                    · rcases hv with ⟨_, rfl⟩ | ⟨h2, _⟩
                      · rfl
                      · exact absurd h2 hxz.ne
                    · exact absurd h1 hxz.ne
                  · exact absurd (Sym2.mem_mk_left x₁ v) (hnot _ hv)
                · exact absurd (Sym2.mem_mk_left x₁ u) (hnot _ hu)
            intro t ht u v htu htv
            have hu := (hH_adj t u).mp htu
            have hv := (hH_adj t v).mp htv
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl
            · exact hstart seg hseg_path u v hu hv
            · have hrev : seg.reverse.IsPath := hseg_path.reverse
              have hu' : s(t, u) ∈ seg.reverse.edges := by
                rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse]; exact hu
              have hv' : s(t, v) ∈ seg.reverse.edges := by
                rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse]; exact hv
              exact hstart seg.reverse hrev u v hu' hv'
          let F : inst.FullComponent {⟨a, ha⟩, ⟨y, hy⟩} :=
            { verts := seg.support.toFinset
              tree := H
              verts_inter_terminals := by
                ext z
                rw [Finset.mem_inter, List.mem_toFinset, inst.mem_liftTermSet]
                constructor
                · rintro ⟨hzs, hzt⟩
                  simp only [seg, SimpleGraph.Walk.support_cons, List.mem_cons] at hzs
                  rcases hzs with rfl | hzs
                  · exact ⟨hzt, by simp⟩
                  · by_cases hzy : z = y
                    · subst hzy; exact ⟨hzt, by simp⟩
                    · exact absurd hzt (hinter z hzs hzy)
                · rintro ⟨hzt, hzmem⟩
                  simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hzmem
                  rcases hzmem with rfl | rfl
                  · exact ⟨seg.start_mem_support, ha⟩
                  · exact ⟨seg.end_mem_support, hy⟩
              tree_le := hH_le
              tree_supported := hH_supp
              isTree := hH_tree
              terminals_are_leaves := by
                intro _ t ht u v htu htv
                apply hdeg_end t _ u v htu htv
                obtain ⟨_, htmem⟩ := (inst.mem_liftTermSet _ t).mp ht
                simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at htmem
                rcases htmem with rfl | rfl <;> simp }
          exact ⟨⟨a, ha⟩, ⟨y, hy⟩, haU, hyU, ⟨F⟩⟩
  obtain ⟨u, v, huU, hvU, ⟨F⟩⟩ := hex
  have hKmem : ({u, v} : Finset inst.Terminal) ∈ inst.hyperedges :=
    SteinerInstance.mem_hyperedges.mpr ⟨⟨u, by simp⟩, ⟨F⟩⟩
  let e : DirHyperedge inst.hyperedges := ⟨{u, v}, hKmem, v, by simp⟩
  have hmem : e ∈ Finset.univ.filter (dirLeaves U.1) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, dirLeaves_iff, e]
    exact ⟨⟨u, Finset.mem_inter.mpr ⟨huU, by simp⟩⟩, hvU⟩
  have h1 : (1 : ℕ) ≤ (Finset.univ.filter (dirLeaves U.1)).card :=
    Finset.one_le_card.mpr ⟨e, hmem⟩
  simpa using (Nat.cast_le (α := ℝ)).mpr h1

/-- **Lemma `lem:simple`** (Polzin & Vahdati Daneshmand, `main.tex:620-635`): for every Steiner
tree instance, $\mathrm{OPT}(\mathcal{B}) \le \mathrm{OPT}(\mathcal{D})$. -/
theorem optB_le_optD (inst : SteinerInstance V) : optB inst ≤ inst.optD := by
  classical
  let _ : Fintype (Arc inst) := Fintype.ofFinite _
  obtain ⟨⟨x, hxfeas, hxopt⟩, _, _⟩ := strongDuality_D
    (fun K _ => inst.fullCompCost_nonneg K) (exists_feasibleD inst)
  obtain ⟨hx0, hxU⟩ := isFeasibleD_iff.mp hxfeas
  have harb : ∀ e : DirHyperedge inst.hyperedges, ∃ A : Finset (Arc inst),
      (∑ a ∈ A, inst.cost s(a.src, a.dst) = inst.fullCompCost e.edge) ∧
      ∀ U : Finset V, (∃ t ∈ e.edge, t.1 ∈ U) → e.head.1 ∉ U → ∃ a ∈ A, arcLeaves U a := by
    intro e
    have hnonempty : Nonempty (inst.FullComponent e.edge) :=
      (SteinerInstance.mem_hyperedges.mp e.edge_mem).2
    obtain ⟨F, hFcost, _⟩ := inst.exists_min_fullComponent hnonempty
    obtain ⟨A, hAcost, hAleave⟩ := exists_arborescence_of_fullComponent inst F e.head e.head_mem
    exact ⟨A, hAcost.trans hFcost, hAleave⟩
  choose arb harb_cost harb_leave using harb
  let x' : Arc inst → ℝ := fun a => ∑ e ∈ Finset.univ.filter (fun e => a ∈ arb e), x e
  have hx'feas : IsFeasibleB inst x' := by
    rw [isFeasibleB_iff]
    refine ⟨fun a => Finset.sum_nonneg fun e _ => hx0 e, fun U => ?_⟩
    let UR : ValidSubset inst.rootTerm :=
      ⟨Finset.univ.filter (fun t : inst.Terminal => t.1 ∈ U.1),
        by
          obtain ⟨v, hv⟩ := U.2.1
          rw [Finset.mem_inter] at hv
          exact ⟨⟨v, hv.2⟩, by simp [hv.1]⟩,
        by
          simp [inst.rootTerm_val, U.2.2]⟩
    have h1 : (1 : ℝ) ≤ ∑ e ∈ Finset.univ.filter (dirLeaves UR.1), x e := hxU UR
    calc (1 : ℝ)
        ≤ ∑ e ∈ Finset.univ.filter (dirLeaves UR.1), x e := h1
      _ ≤ ∑ e : DirHyperedge inst.hyperedges,
            ∑ a ∈ Finset.univ.filter (arcLeaves U.1), if a ∈ arb e then x e else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun e _ => ?_
          split_ifs with he
          · obtain ⟨⟨t, ht⟩, hi⟩ := (dirLeaves_iff UR.1 e).mp he
            rw [Finset.mem_inter] at ht
            have htU : t.1 ∈ U.1 := (Finset.mem_filter.mp ht.1).2
            have hiU : e.head.1 ∉ U.1 := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            obtain ⟨a₀, ha₀, hleave⟩ := harb_leave e U.1 ⟨t, ht.2, htU⟩ hiU
            have ha₀_mem : a₀ ∈ Finset.univ.filter (arcLeaves U.1) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hleave⟩
            calc x e
                = (if a₀ ∈ arb e then x e else 0) := by simp [ha₀]
              _ ≤ ∑ a ∈ Finset.univ.filter (arcLeaves U.1), if a ∈ arb e then x e else 0 :=
                  Finset.single_le_sum (f := fun a => if a ∈ arb e then x e else 0)
                    (fun a _ => by split_ifs; exacts [hx0 e, le_rfl]) ha₀_mem
          · exact Finset.sum_nonneg fun a _ => by split_ifs; exacts [hx0 e, le_rfl]
      _ = ∑ a ∈ Finset.univ.filter (arcLeaves U.1), x' a := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [x', Finset.sum_filter]
  have hcost : bidirObj inst x' = dirObj inst.hyperedges inst.fullCompCost x := by
    calc bidirObj inst x'
        = ∑ a : Arc inst, inst.cost s(a.src, a.dst) *
            ∑ e ∈ Finset.univ.filter (fun e => a ∈ arb e), x e :=
          bidirObj_eq_sum inst x'
      _ = ∑ a : Arc inst, ∑ e : DirHyperedge inst.hyperedges,
            if a ∈ arb e then inst.cost s(a.src, a.dst) * x e else 0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.sum_filter]
      _ = ∑ e : DirHyperedge inst.hyperedges,
            (∑ a ∈ arb e, inst.cost s(a.src, a.dst)) * x e := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.sum_mul, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext a; simp
      _ = dirObj inst.hyperedges inst.fullCompCost x := by
          rw [dirObj_eq_sum]
          refine Finset.sum_congr rfl fun e _ => by rw [harb_cost e]
  calc optB inst
      ≤ bidirObj inst x' := optB_le_of_feasible inst hx'feas
    _ = dirObj inst.hyperedges inst.fullCompCost x := hcost
    _ = inst.optD := by rw [inst.optD_eq]; exact hxopt

/-- Every connected Steiner tree instance has a feasible solution to `(B)`. -/
theorem exists_feasibleB (inst : SteinerInstance V) :
    ∃ x : Arc inst → ℝ, IsFeasibleB inst x := by
  classical
  let _ : Fintype (Arc inst) := Fintype.ofFinite _
  obtain ⟨x, hx⟩ := exists_feasibleD inst
  obtain ⟨hx0, hxU⟩ := isFeasibleD_iff.mp hx
  have harb : ∀ e : DirHyperedge inst.hyperedges, ∃ A : Finset (Arc inst),
      ∀ U : Finset V, (∃ t ∈ e.edge, t.1 ∈ U) → e.head.1 ∉ U → ∃ a ∈ A, arcLeaves U a := by
    intro e
    obtain ⟨F⟩ := (SteinerInstance.mem_hyperedges.mp e.edge_mem).2
    obtain ⟨A, _, hleave⟩ := exists_arborescence_of_fullComponent inst F e.head e.head_mem
    exact ⟨A, hleave⟩
  choose arb harb_leave using harb
  refine ⟨fun a => ∑ e ∈ Finset.univ.filter (fun e => a ∈ arb e), x e, ?_⟩
  rw [isFeasibleB_iff]
  refine ⟨fun a => Finset.sum_nonneg fun e _ => hx0 e, fun U => ?_⟩
  let UR : ValidSubset inst.rootTerm :=
    ⟨Finset.univ.filter (fun t : inst.Terminal => t.1 ∈ U.1),
      by
        obtain ⟨v, hv⟩ := U.2.1
        rw [Finset.mem_inter] at hv
        exact ⟨⟨v, hv.2⟩, by simp [hv.1]⟩,
      by simp [inst.rootTerm_val, U.2.2]⟩
  calc (1 : ℝ)
      ≤ ∑ e ∈ Finset.univ.filter (dirLeaves UR.1), x e := hxU UR
    _ ≤ ∑ e : DirHyperedge inst.hyperedges,
          ∑ a ∈ Finset.univ.filter (arcLeaves U.1), if a ∈ arb e then x e else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun e _ => ?_
        split_ifs with he
        · obtain ⟨⟨t, ht⟩, hi⟩ := (dirLeaves_iff UR.1 e).mp he
          rw [Finset.mem_inter] at ht
          have htU : t.1 ∈ U.1 := (Finset.mem_filter.mp ht.1).2
          have hiU : e.head.1 ∉ U.1 := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          obtain ⟨a₀, ha₀, hleave⟩ := harb_leave e U.1 ⟨t, ht.2, htU⟩ hiU
          have ha₀_mem : a₀ ∈ Finset.univ.filter (arcLeaves U.1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hleave⟩
          calc x e
              = (if a₀ ∈ arb e then x e else 0) := by simp [ha₀]
            _ ≤ ∑ a ∈ Finset.univ.filter (arcLeaves U.1), if a ∈ arb e then x e else 0 :=
                Finset.single_le_sum (f := fun a => if a ∈ arb e then x e else 0)
                  (fun a _ => by split_ifs; exacts [hx0 e, le_rfl]) ha₀_mem
        · exact Finset.sum_nonneg fun a _ => by split_ifs; exacts [hx0 e, le_rfl]
    _ = ∑ a ∈ Finset.univ.filter (arcLeaves U.1),
          ∑ e ∈ Finset.univ.filter (fun e => a ∈ arb e), x e := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Finset.sum_filter]

/-! ### Laminar optimal dual solution to `(D_D)` (`lemma:3lps`) -/

section LaminarDD

variable {R : Type*}

/-- Submodularity of the directed cut indicator `dirLeaves` on crossing pairs of valid subsets
(`main.tex:1266-1270`). -/
private theorem dirLeaves_submodular [DecidableEq R] {𝒦 : Finset (Finset R)}
    (U₁ U₂ : Finset R) (e : DirHyperedge 𝒦) :
    (if dirLeaves (U₁ ∪ U₂) e then (1 : ℝ) else 0) +
        (if dirLeaves (U₁ ∩ U₂) e then (1 : ℝ) else 0) ≤
      (if dirLeaves U₁ e then (1 : ℝ) else 0) +
        (if dirLeaves U₂ e then (1 : ℝ) else 0) := by
  have h1 : dirLeaves (U₁ ∪ U₂) e → dirLeaves U₁ e ∨ dirLeaves U₂ e := by
    rw [dirLeaves_iff, dirLeaves_iff, dirLeaves_iff]
    rintro ⟨⟨t, ht⟩, hh⟩
    rw [Finset.mem_inter, Finset.mem_union] at ht
    rw [Finset.mem_union, not_or] at hh
    rcases ht.1 with ht1 | ht2
    · exact Or.inl ⟨⟨t, Finset.mem_inter.mpr ⟨ht1, ht.2⟩⟩, hh.1⟩
    · exact Or.inr ⟨⟨t, Finset.mem_inter.mpr ⟨ht2, ht.2⟩⟩, hh.2⟩
  have h2 : dirLeaves (U₁ ∩ U₂) e → dirLeaves U₁ e ∨ dirLeaves U₂ e := by
    rw [dirLeaves_iff, dirLeaves_iff, dirLeaves_iff]
    rintro ⟨⟨t, ht⟩, hh⟩
    rw [Finset.mem_inter, Finset.mem_inter] at ht
    rw [Finset.mem_inter, not_and_or] at hh
    rcases hh with hh1 | hh2
    · exact Or.inl ⟨⟨t, Finset.mem_inter.mpr ⟨ht.1.1, ht.2⟩⟩, hh1⟩
    · exact Or.inr ⟨⟨t, Finset.mem_inter.mpr ⟨ht.1.2, ht.2⟩⟩, hh2⟩
  have h12 : dirLeaves (U₁ ∪ U₂) e → dirLeaves (U₁ ∩ U₂) e → dirLeaves U₁ e ∧ dirLeaves U₂ e := by
    rw [dirLeaves_iff, dirLeaves_iff, dirLeaves_iff, dirLeaves_iff]
    rintro ⟨_, hh⟩ ⟨⟨t, ht⟩, _⟩
    rw [Finset.mem_union, not_or] at hh
    rw [Finset.mem_inter, Finset.mem_inter] at ht
    exact ⟨⟨⟨t, Finset.mem_inter.mpr ⟨ht.1.1, ht.2⟩⟩, hh.1⟩,
      ⟨⟨t, Finset.mem_inter.mpr ⟨ht.1.2, ht.2⟩⟩, hh.2⟩⟩
  by_cases hc : dirLeaves (U₁ ∪ U₂) e <;> by_cases hd : dirLeaves (U₁ ∩ U₂) e
  · obtain ⟨ha, hb⟩ := h12 hc hd
    simp [hc, hd, ha, hb]
  · rcases h1 hc with ha | hb <;> by_cases ha' : dirLeaves U₁ e <;>
      by_cases hb' : dirLeaves U₂ e <;> simp_all
  · rcases h2 hd with ha | hb <;> by_cases ha' : dirLeaves U₁ e <;>
      by_cases hb' : dirLeaves U₂ e <;> simp_all
  · split_ifs <;> norm_num

/-- **Lemma `lemma:3lps`** (`main.tex:1253-1272`): there exists an optimal solution to `(D_D)`
whose support is a laminar family of subsets. -/
theorem exists_opt_laminar_DD [Fintype R] [DecidableEq R] {r : R} {𝒦 : Finset (Finset R)}
    {C : Finset R → ℝ} (hC : ∀ K ∈ 𝒦, 0 ≤ C K) (hD : ∃ x, IsFeasibleD r 𝒦 x) :
    ∃ z : ValidSubset r → ℝ, IsFeasibleDD r 𝒦 C z ∧ objDD z = optDD r 𝒦 C ∧
      ∀ U₁ U₂ : ValidSubset r, 0 < z U₁ → 0 < z U₂ → Finset.NestedOrDisjoint U₁.1 U₂.1 := by
  classical
  obtain ⟨_, ⟨z₀, hz₀feas, hz₀opt⟩, _⟩ := strongDuality_D hC hD
  let A : Matrix (ValidSubset r ⊕ (DirHyperedge 𝒦 ⊕ Unit)) (ValidSubset r) ℝ :=
    Matrix.of fun row U =>
      match row with
      | .inl U' => if U' = U then (-1 : ℝ) else 0
      | .inr (.inl e) => if dirLeaves U.1 e then (1 : ℝ) else 0
      | .inr (.inr ()) => -1
  let b : ValidSubset r ⊕ (DirHyperedge 𝒦 ⊕ Unit) → ℝ := fun row =>
    match row with
    | .inl _ => 0
    | .inr (.inl e) => C e.edge
    | .inr (.inr ()) => -optDD r 𝒦 C
  let c : ValidSubset r → ℝ := fun U => ((U.1.card : ℝ) ^ 2)
  have hfeas_iff : ∀ z : ValidSubset r → ℝ,
      A *ᵥ z ≤ b ↔ IsFeasibleDD r 𝒦 C z ∧ optDD r 𝒦 C ≤ objDD z := by
    intro z
    rw [isFeasibleDD_iff, objDD_eq_sum]
    constructor
    · intro h
      refine ⟨⟨fun U => ?_, fun e => ?_⟩, ?_⟩
      · have hU := h (.inl U)
        simp only [A, b, mulVec, dotProduct, Matrix.of_apply, ite_mul, neg_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hU
        linarith
      · have he := h (.inr (.inl e))
        simp only [A, b, mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul,
          ← Finset.sum_filter] at he
        exact he
      · have hu := h (.inr (.inr ()))
        simp only [A, b, mulVec, dotProduct, Matrix.of_apply, neg_mul, one_mul,
          Finset.sum_neg_distrib] at hu
        linarith
    · rintro ⟨⟨hz0, hze⟩, hobj⟩ row
      rcases row with U | (e | ⟨⟩)
      · simp only [A, b, mulVec, dotProduct, Matrix.of_apply, ite_mul, neg_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        linarith [hz0 U]
      · simp only [A, b, mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul,
          ← Finset.sum_filter]
        exact hze e
      · simp only [A, b, mulVec, dotProduct, Matrix.of_apply, neg_mul, one_mul,
          Finset.sum_neg_distrib]
        linarith
  have hP : ∃ z, A *ᵥ z ≤ b := ⟨z₀, (hfeas_iff z₀).mpr ⟨hz₀feas, le_of_eq hz₀opt.symm⟩⟩
  have hopt_le : ∀ z, IsFeasibleDD r 𝒦 C z → objDD z ≤ optDD r 𝒦 C := by
    obtain ⟨x₀, hx₀⟩ := hD
    obtain ⟨hx₀0, hx₀U⟩ := isFeasibleD_iff.mp hx₀
    intro z hz
    rw [optDD_eq_sSup]
    refine le_csSup ?_ ⟨z, hz, rfl⟩
    refine ⟨dirObj 𝒦 C x₀, ?_⟩
    rintro _ ⟨z', hz', rfl⟩
    obtain ⟨hz'0, hz'e⟩ := isFeasibleDD_iff.mp hz'
    calc objDD z'
        = ∑ U : ValidSubset r, z' U * 1 := by simp [objDD_eq_sum]
      _ ≤ ∑ U : ValidSubset r, z' U * ∑ e ∈ Finset.univ.filter (dirLeaves U.1), x₀ e :=
          Finset.sum_le_sum fun U _ => mul_le_mul_of_nonneg_left (hx₀U U) (hz'0 U)
      _ = ∑ U : ValidSubset r,
            ∑ e : DirHyperedge 𝒦, if dirLeaves U.1 e then z' U * x₀ e else 0 := by
          refine Finset.sum_congr rfl fun U _ => by rw [Finset.mul_sum, Finset.sum_filter]
      _ = ∑ e : DirHyperedge 𝒦,
            (∑ U ∈ Finset.univ.filter (fun U : ValidSubset r => dirLeaves U.1 e), z' U) * x₀ e := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => by rw [Finset.sum_mul, Finset.sum_filter]
      _ ≤ dirObj 𝒦 C x₀ := by
          rw [dirObj_eq_sum]
          exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hz'e e) (hx₀0 e)
  have hbdd : BddAbove ((c ⬝ᵥ ·) '' {z | A *ᵥ z ≤ b}) := by
    refine ⟨((Fintype.card R : ℝ) ^ 2) * optDD r 𝒦 C, ?_⟩
    rintro _ ⟨z, hzA, rfl⟩
    obtain ⟨hzfeas, _⟩ := (hfeas_iff z).mp hzA
    obtain ⟨hz0, _⟩ := isFeasibleDD_iff.mp hzfeas
    calc c ⬝ᵥ z
        = ∑ U : ValidSubset r, ((U.1.card : ℝ) ^ 2) * z U := rfl
      _ ≤ ∑ U : ValidSubset r, ((Fintype.card R : ℝ) ^ 2) * z U := by
          refine Finset.sum_le_sum fun U _ => mul_le_mul_of_nonneg_right ?_ (hz0 U)
          have hcard : (U.1.card : ℝ) ≤ (Fintype.card R : ℝ) := by
            exact_mod_cast Finset.card_le_univ U.1
          nlinarith
      _ = ((Fintype.card R : ℝ) ^ 2) * objDD z := by rw [← Finset.mul_sum, objDD_eq_sum]
      _ ≤ ((Fintype.card R : ℝ) ^ 2) * optDD r 𝒦 C :=
          mul_le_mul_of_nonneg_left (hopt_le z hzfeas) (sq_nonneg _)
  obtain ⟨z, hzA, hmax⟩ := Matrix.exists_isGreatest_of_bddAbove A b c hP hbdd
  obtain ⟨hzfeas, hzge⟩ := (hfeas_iff z).mp hzA
  have hzopt : objDD z = optDD r 𝒦 C := le_antisymm (hopt_le z hzfeas) hzge
  refine ⟨z, hzfeas, hzopt, fun U₁ U₂ h1 h2 => ?_⟩
  by_contra hnot
  have hnot_sub1 : ¬(U₁.1 ⊆ U₂.1) := fun h => hnot (Finset.NestedOrDisjoint.of_subset h)
  have hnot_sub2 : ¬(U₂.1 ⊆ U₁.1) := fun h => hnot (Finset.NestedOrDisjoint.of_superset h)
  have hnot_disj : ¬Disjoint U₁.1 U₂.1 := fun h => hnot (Finset.NestedOrDisjoint.of_disjoint h)
  have hinter_ne : (U₁.1 ∩ U₂.1).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp hnot_disj
  have hunion_ne : (U₁.1 ∪ U₂.1).Nonempty := hinter_ne.mono (Finset.inter_subset_left.trans
    Finset.subset_union_left)
  let Ucup : ValidSubset r := ⟨U₁.1 ∪ U₂.1, hunion_ne, fun h => by
    rcases Finset.mem_union.mp h with h' | h'
    · exact U₁.2.2 h'
    · exact U₂.2.2 h'⟩
  let Ucap : ValidSubset r := ⟨U₁.1 ∩ U₂.1, hinter_ne, fun h =>
    U₁.2.2 (Finset.mem_inter.mp h).1⟩
  have h12 : U₁ ≠ U₂ := fun h => hnot_sub1 (h ▸ Finset.Subset.refl _)
  have h1cup : U₁ ≠ Ucup := fun h => hnot_sub2 (by
    have := congrArg Subtype.val h
    exact Finset.subset_union_right.trans (le_of_eq this.symm))
  have h2cup : U₂ ≠ Ucup := fun h => hnot_sub1 (by
    have := congrArg Subtype.val h
    exact Finset.subset_union_left.trans (le_of_eq this.symm))
  have h1cap : U₁ ≠ Ucap := fun h => hnot_sub1 (by
    have := congrArg Subtype.val h
    exact (le_of_eq this).trans Finset.inter_subset_right)
  have h2cap : U₂ ≠ Ucap := fun h => hnot_sub2 (by
    have := congrArg Subtype.val h
    exact (le_of_eq this).trans Finset.inter_subset_left)
  let δ : ℝ := min (z U₁) (z U₂)
  have hδpos : 0 < δ := lt_min h1 h2
  let z' : ValidSubset r → ℝ := fun U =>
    z U + (if U = Ucup then δ else 0) + (if U = Ucap then δ else 0) -
      (if U = U₁ then δ else 0) - (if U = U₂ then δ else 0)
  have hz'nn : ∀ U, 0 ≤ z' U := by
    intro U
    obtain ⟨hz0, _⟩ := isFeasibleDD_iff.mp hzfeas
    dsimp only [z']
    by_cases hU1 : U = U₁
    · subst hU1
      simp only [↓reduceIte, h1cup, h1cap, h12, add_zero, sub_zero]
      have : δ ≤ z U := min_le_left _ _
      linarith
    · by_cases hU2 : U = U₂
      · subst hU2
        simp only [↓reduceIte, h2cup, h2cap, h12.symm, add_zero, sub_zero]
        have : δ ≤ z U := min_le_right _ _
        linarith
      · simp only [hU1, hU2, ↓reduceIte, sub_zero]
        have ha : 0 ≤ (if U = Ucup then δ else 0) := by split_ifs <;> linarith
        have hb : 0 ≤ (if U = Ucap then δ else 0) := by split_ifs <;> linarith
        linarith [hz0 U]
  have hz'obj : objDD z' = objDD z := by
    simp only [objDD_eq_sum, z', Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hz'e : ∀ e : DirHyperedge 𝒦,
      ∑ U ∈ Finset.univ.filter (fun U : ValidSubset r => dirLeaves U.1 e), z' U ≤ C e.edge := by
    intro e
    obtain ⟨_, hze⟩ := isFeasibleDD_iff.mp hzfeas
    have hdiff : (∑ U ∈ Finset.univ.filter (fun U : ValidSubset r => dirLeaves U.1 e), z' U) -
        (∑ U ∈ Finset.univ.filter (fun U : ValidSubset r => dirLeaves U.1 e), z U) =
        δ * ((if dirLeaves Ucup.1 e then (1 : ℝ) else 0) +
             (if dirLeaves Ucap.1 e then (1 : ℝ) else 0) -
             (if dirLeaves U₁.1 e then (1 : ℝ) else 0) -
             (if dirLeaves U₂.1 e then (1 : ℝ) else 0)) := by
      have hterm : ∀ W : ValidSubset r,
          (∑ U ∈ Finset.univ.filter (fun U : ValidSubset r => dirLeaves U.1 e),
            if U = W then δ else 0) = if dirLeaves W.1 e then δ else 0 := by
        intro W
        rw [Finset.sum_ite_eq']
        simp
      simp only [z', Finset.sum_sub_distrib, Finset.sum_add_distrib, hterm]
      split_ifs <;> ring
    have hsubm := dirLeaves_submodular U₁.1 U₂.1 e
    have hle0 : δ * ((if dirLeaves Ucup.1 e then (1 : ℝ) else 0) +
        (if dirLeaves Ucap.1 e then (1 : ℝ) else 0) -
        (if dirLeaves U₁.1 e then (1 : ℝ) else 0) -
        (if dirLeaves U₂.1 e then (1 : ℝ) else 0)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hδpos) (by linarith)
    linarith [hze e]
  have hz'A : A *ᵥ z' ≤ b := (hfeas_iff z').mpr ⟨isFeasibleDD_iff.mpr ⟨hz'nn, hz'e⟩,
    by rw [hz'obj, hzopt]⟩
  have hc_inc : c ⬝ᵥ z < c ⬝ᵥ z' := by
    have hdiff : c ⬝ᵥ z' - c ⬝ᵥ z =
        δ * (((Ucup.1.card : ℝ) ^ 2) + ((Ucap.1.card : ℝ) ^ 2) -
          ((U₁.1.card : ℝ) ^ 2) - ((U₂.1.card : ℝ) ^ 2)) := by
      simp only [dotProduct, z', mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hite : ∀ W : ValidSubset r,
          (∑ U : ValidSubset r, c U * (if U = W then δ else 0)) = c W * δ := fun W => by
        rw [Finset.sum_eq_single W]
        · simp
        · intro U _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ W) h
      rw [hite Ucup, hite Ucap, hite U₁, hite U₂]
      dsimp only [c]
      ring
    have ha_pos : 0 < (U₁.1 \ U₂.1).card := Finset.card_pos.mpr
      (Finset.sdiff_nonempty.mpr hnot_sub1)
    have hb_pos : 0 < (U₂.1 \ U₁.1).card := Finset.card_pos.mpr
      (Finset.sdiff_nonempty.mpr hnot_sub2)
    have hcard1 : U₁.1.card = (U₁.1 ∩ U₂.1).card + (U₁.1 \ U₂.1).card := by
      rw [add_comm, Finset.card_sdiff_add_card_inter]
    have hcard2 : U₂.1.card = (U₁.1 ∩ U₂.1).card + (U₂.1 \ U₁.1).card := by
      rw [add_comm, Finset.inter_comm, Finset.card_sdiff_add_card_inter]
    have hcard_cup : Ucup.1.card + Ucap.1.card = U₁.1.card + U₂.1.card :=
      Finset.card_union_add_card_inter U₁.1 U₂.1
    have hsq_pos : (0 : ℝ) < ((Ucup.1.card : ℝ) ^ 2) + ((Ucap.1.card : ℝ) ^ 2) -
        ((U₁.1.card : ℝ) ^ 2) - ((U₂.1.card : ℝ) ^ 2) := by
      have h1r : (U₁.1.card : ℝ) = ((U₁.1 ∩ U₂.1).card : ℝ) + ((U₁.1 \ U₂.1).card : ℝ) := by
        exact_mod_cast hcard1
      have h2r : (U₂.1.card : ℝ) = ((U₁.1 ∩ U₂.1).card : ℝ) + ((U₂.1 \ U₁.1).card : ℝ) := by
        exact_mod_cast hcard2
      have hcupr : (Ucup.1.card : ℝ) + ((U₁.1 ∩ U₂.1).card : ℝ) =
          (U₁.1.card : ℝ) + (U₂.1.card : ℝ) := by exact_mod_cast hcard_cup
      have har : (0 : ℝ) < ((U₁.1 \ U₂.1).card : ℝ) := by exact_mod_cast ha_pos
      have hbr : (0 : ℝ) < ((U₂.1 \ U₁.1).card : ℝ) := by exact_mod_cast hb_pos
      have hcapr : (Ucap.1.card : ℝ) = ((U₁.1 ∩ U₂.1).card : ℝ) := rfl
      nlinarith
    have hpos : 0 < δ * (((Ucup.1.card : ℝ) ^ 2) + ((Ucap.1.card : ℝ) ^ 2) -
        ((U₁.1.card : ℝ) ^ 2) - ((U₂.1.card : ℝ) ^ 2)) := mul_pos hδpos hsq_pos
    linarith
  have hle_max : c ⬝ᵥ z' ≤ c ⬝ᵥ z := hmax.2 ⟨z', hz'A, rfl⟩
  linarith

end LaminarDD

end Papers.arxiv_0910_0281
