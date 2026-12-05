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
public import Papers.arxiv_0910_0281.GainlessMST
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Metric Shortcutting (`mtst ≤ 2 OPT(P)`) and Karpinski–Zelikovsky Loss Bound

This module formalizes the two metric structural lemmas used in Section 4.2
(`main.tex:2038-2042, 2060-2070`):

1. **Euler-tour shortcutting (`mtst_le_two_optP`, `main.tex:2038-2042`)**: on any complete metric
   Steiner tree instance, $\mathrm{drop}(c, K) \le 2\,C_K$ for every hyperedge $K \in \mathcal{K}$,
   and therefore $\mathrm{mtst}(G; c) \le 2\,\mathrm{OPT}(\mathcal{P})$.
2. **Karpinski–Zelikovsky loss bound (`fullCompLoss_le_half_cost`, `main.tex:2060-2070`)**:
   defining a *loss forest* `IsLossForest inst K F L` as a subgraph $L \le F.\mathrm{tree}$
   connecting every vertex of $F$ to a unique terminal in $K$ (connecting no two distinct
   terminals in $K$), every hyperedge $K \in \mathcal{K}$ on a complete metric instance admits a
   minimum-cost full component $F$ and a loss forest $L$ with
   $\mathrm{cost}(L) = \mathrm{loss}(K) \le C_K / 2$.

## Main definitions

* `Papers.«arxiv-0910.0281».SteinerInstance.IsLossForest`: a loss forest $L \le F.\mathrm{tree}$
  connecting every Steiner vertex of $F$ to a unique terminal in $K$ (`main.tex:2060-2066`).
* `Papers.«arxiv-0910.0281».SteinerInstance.fullCompLoss`: the minimum loss $\mathrm{loss}(K)$
  attained over minimum-cost full components $F$ for $K$.

## Main results

* `Papers.«arxiv-0910.0281».drop_le_two_fullCompCost`: $\mathrm{drop}(c, K) \le 2\,C_K$ on
  complete metric instances.
* `Papers.«arxiv-0910.0281».mtst_le_two_optP`:
  $\mathrm{mtst}(G; c) \le 2\,\mathrm{OPT}(\mathcal{P})$.
* `Papers.«arxiv-0910.0281».exists_min_lossForest`: attainment of `inst.fullCompLoss K` on a
  concrete minimum-cost full component `F` and loss forest `L`.
* `Papers.«arxiv-0910.0281».fullCompLoss_le_half_cost`: Karpinski–Zelikovsky bound
  $\mathrm{loss}(K) \le C_K / 2$ (`main.tex:2069-2070`).
-/

public section

namespace Papers.arxiv_0910_0281

open Finset SimpleGraph

/-! ### Euler-tour shortcutting and `mtst(G; c) ≤ 2 * OPT(P)` (`main.tex:2038-2042`) -/

section EulerTourBound

/-- Every finite tree admits a closed walk from any root `r` visiting all vertices while traversing
each edge exactly twice (total weight `2 * edgeWeightSum T w`). -/
private theorem exists_closedWalk_double_tree {U : Type*} [Finite U]
    {T : SimpleGraph U} (hT : T.IsTree) (w : Sym2 U → ℝ) (r : U) :
    ∃ p : T.Walk r r, (∀ u : U, u ∈ p.support) ∧
      (p.edges.map w).sum = 2 * SimpleGraph.edgeWeightSum T w := by
  classical
  let _ : Fintype U := Fintype.ofFinite U
  suffices hstrong : ∀ n : ℕ, ∀ (V' : Type _) [Fintype V'] [DecidableEq V'],
      Fintype.card V' = n → ∀ {T' : SimpleGraph V'}, T'.IsTree →
      ∀ (w' : Sym2 V' → ℝ) (r' : V'),
        ∃ p : T'.Walk r' r', (∀ u : V', u ∈ p.support) ∧
          (p.edges.map w').sum = 2 * SimpleGraph.edgeWeightSum T' w' from
    hstrong (Fintype.card U) U rfl hT w r
  intro n
  refine Nat.strong_induction_on n fun n ih V' _ _ hn T' hT' w' r' => ?_
  by_cases h1 : n ≤ 1
  · have hsub : Subsingleton V' := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    refine ⟨SimpleGraph.Walk.nil, fun u => by rw [Subsingleton.elim u r']; simp, ?_⟩
    have hemp : T'.edgeFinset = ∅ := by
      ext e; simp only [SimpleGraph.mem_edgeFinset, Finset.notMem_empty, iff_false]
      induction e using Sym2.ind with
      | _ a b => exact fun h => T'.ne_of_adj h (Subsingleton.elim a b)
    rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset, hemp]; simp
  · have hne_u : ∃ v : V', v ≠ r' := by
      by_contra h; push Not at h
      have : Subsingleton V' := ⟨fun a b => (h a).trans (h b).symm⟩
      have := Fintype.card_le_one_iff_subsingleton.mpr this; omega
    obtain ⟨v₀, hv₀⟩ := hne_u
    obtain ⟨q⟩ := hT'.connected r' v₀
    obtain ⟨u, hru⟩ : ∃ u : V', T'.Adj r' u := by
      generalize hr : r' = a at q
      generalize hv : v₀ = b at q
      cases q with
      | nil => exact absurd (hv.trans hr.symm) hv₀
      | @cons _ u _ hadj _ => exact ⟨u, hr ▸ hadj⟩
    let Tdel := T'.deleteEdges {s(r', u)}
    have hsep : ¬Tdel.Reachable r' u := by
      intro ⟨w_del⟩
      let p := w_del.toPath
      have hp_T : (p.1.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _))).IsPath :=
        SimpleGraph.Walk.IsPath.mk' (by simp [SimpleGraph.Walk.support_map])
      have hedge : (SimpleGraph.Walk.cons hru SimpleGraph.Walk.nil).IsPath :=
        SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [T'.ne_of_adj hru])
      have huniq := congrArg Subtype.val
        ((hT'.isAcyclic.subsingleton_path r' u).elim ⟨_, hp_T⟩ ⟨_, hedge⟩)
      have hlen := congrArg SimpleGraph.Walk.length huniq
      simp only [SimpleGraph.Walk.length_map, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.length_nil] at hlen
      cases hp_eq : p.1 with
      | nil => simp [hp_eq] at hlen
      | @cons _ z _ h1' rest =>
        cases rest with
        | nil => exact (SimpleGraph.deleteEdges_adj.mp h1').2 rfl
        | cons _ _ => simp [hp_eq] at hlen
    let U₁ : Finset V' := Finset.univ.filter fun x => Tdel.Reachable r' x
    let U₂ : Finset V' := Finset.univ.filter fun x => ¬Tdel.Reachable r' x
    have hr₁ : r' ∈ U₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl r'⟩
    have hu₂ : u ∈ U₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsep⟩
    have hU₂_reach : ∀ x ∈ U₂, Tdel.Reachable u x := by
      intro x hx
      have hnr : ¬Tdel.Reachable r' x := (Finset.mem_filter.mp hx).2
      obtain ⟨q⟩ := hT'.connected x r'
      have hstep : ∀ {a b : V'} (p : T'.Walk a b), ¬Tdel.Reachable r' a → Tdel.Reachable r' b →
          Tdel.Reachable u a := by
        intro a b p
        induction p with
        | nil => intro ha hb; exact absurd hb ha
        | @cons a c d hac _ ihp =>
          intro ha hd
          by_cases hc : Tdel.Reachable r' c
          · have heq : s(a, c) = s(r', u) := by
              by_contra hne_e
              exact ha (hc.trans
                (Tdel.adj_symm (SimpleGraph.deleteEdges_adj.mpr ⟨hac, hne_e⟩)).reachable)
            rcases Sym2.eq_iff.mp heq with ⟨ha_eq, _⟩ | ⟨ha_eq, _⟩
            · subst ha_eq; exact absurd (SimpleGraph.Reachable.refl _) ha
            · subst ha_eq; exact SimpleGraph.Reachable.refl _
          · have hne_e : s(a, c) ≠ s(r', u) := fun hEq => by
              rcases Sym2.eq_iff.mp hEq with ⟨ha_eq, _⟩ | ⟨_, hc_eq⟩
              · subst ha_eq; exact ha (SimpleGraph.Reachable.refl _)
              · subst hc_eq; exact hc (SimpleGraph.Reachable.refl _)
            exact (ihp hc hd).trans
              (Tdel.adj_symm (SimpleGraph.deleteEdges_adj.mpr ⟨hac, hne_e⟩)).reachable
      exact hstep q hnr (SimpleGraph.Reachable.refl r')
    let T₁ : SimpleGraph (U₁ : Set V') := T'.induce (U₁ : Set V')
    let T₂ : SimpleGraph (U₂ : Set V') := T'.induce (U₂ : Set V')
    have hT₁_conn : T₁.Connected := by
      have : Nonempty (U₁ : Set V') := ⟨⟨r', hr₁⟩⟩
      have hto : ∀ x : (U₁ : Set V'), T₁.Reachable ⟨r', hr₁⟩ x := fun x => by
        obtain ⟨q⟩ := (Finset.mem_filter.mp x.2).2
        have hmem : ∀ z ∈ (q.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _))).support,
            z ∈ (U₁ : Set V') := by
          intro z hz
          rw [SimpleGraph.Walk.support_map] at hz
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨q.takeUntil y hy⟩⟩
        exact ⟨(q.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _))).induce (U₁ : Set V')
          hmem⟩
      exact SimpleGraph.Connected.mk fun a b => (hto a).symm.trans (hto b)
    have hT₂_conn : T₂.Connected := by
      have : Nonempty (U₂ : Set V') := ⟨⟨u, hu₂⟩⟩
      have hto : ∀ x : (U₂ : Set V'), T₂.Reachable ⟨u, hu₂⟩ x := fun x => by
        obtain ⟨q⟩ := hU₂_reach x.1 x.2
        have hmem : ∀ z ∈ (q.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _))).support,
            z ∈ (U₂ : Set V') := by
          intro z hz
          rw [SimpleGraph.Walk.support_map] at hz
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun hr => hsep (hr.trans ⟨(q.takeUntil y hy).reverse⟩)⟩
        exact ⟨(q.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _))).induce (U₂ : Set V')
          hmem⟩
      exact SimpleGraph.Connected.mk fun a b => (hto a).symm.trans (hto b)
    have hT₁_tree : T₁.IsTree := ⟨hT₁_conn, fun _ c hc =>
      hT'.isAcyclic (c.map (SimpleGraph.Embedding.induce (U₁ : Set V')).toHom)
        (hc.map (f := (SimpleGraph.Embedding.induce (G := T') (U₁ : Set V')).toHom)
          Subtype.val_injective)⟩
    have hT₂_tree : T₂.IsTree := ⟨hT₂_conn, fun _ c hc =>
      hT'.isAcyclic (c.map (SimpleGraph.Embedding.induce (U₂ : Set V')).toHom)
        (hc.map (f := (SimpleGraph.Embedding.induce (G := T') (U₂ : Set V')).toHom)
          Subtype.val_injective)⟩
    have hcard_sum : U₁.card + U₂.card = Fintype.card V' := by
      have hdisj : Disjoint U₁ U₂ := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
      have hunion : U₁ ∪ U₂ = Finset.univ := by ext x; simp [U₁, U₂, em]
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    have hU₁_lt : Fintype.card (U₁ : Set V') < n := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]
      have : 1 ≤ U₂.card := Finset.one_le_card.mpr ⟨u, hu₂⟩; omega
    have hU₂_lt : Fintype.card (U₂ : Set V') < n := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]
      have : 1 ≤ U₁.card := Finset.one_le_card.mpr ⟨r', hr₁⟩; omega
    obtain ⟨p₁, hp₁_supp, hp₁_cost⟩ :=
      ih _ hU₁_lt (U₁ : Set V') rfl hT₁_tree (fun e => w' (Sym2.map Subtype.val e)) ⟨r', hr₁⟩
    obtain ⟨p₂, hp₂_supp, hp₂_cost⟩ :=
      ih _ hU₂_lt (U₂ : Set V') rfl hT₂_tree (fun e => w' (Sym2.map Subtype.val e)) ⟨u, hu₂⟩
    let q₁ : T'.Walk r' r' := p₁.map (SimpleGraph.Embedding.induce (U₁ : Set V')).toHom
    let q₂ : T'.Walk u u := p₂.map (SimpleGraph.Embedding.induce (U₂ : Set V')).toHom
    have hq₁_supp : q₁.support = p₁.support.map Subtype.val :=
      SimpleGraph.Walk.support_map (SimpleGraph.Embedding.induce (U₁ : Set V')).toHom p₁
    have hq₂_supp : q₂.support = p₂.support.map Subtype.val :=
      SimpleGraph.Walk.support_map (SimpleGraph.Embedding.induce (U₂ : Set V')).toHom p₂
    have hq₁_edges : q₁.edges = p₁.edges.map (Sym2.map Subtype.val) :=
      SimpleGraph.Walk.edges_map (SimpleGraph.Embedding.induce (U₁ : Set V')).toHom p₁
    have hq₂_edges : q₂.edges = p₂.edges.map (Sym2.map Subtype.val) :=
      SimpleGraph.Walk.edges_map (SimpleGraph.Embedding.induce (U₂ : Set V')).toHom p₂
    let q : T'.Walk r' r' :=
      q₁.append (SimpleGraph.Walk.cons hru (q₂.append (SimpleGraph.Walk.cons (T'.adj_symm hru)
        SimpleGraph.Walk.nil)))
    refine ⟨q, fun x => ?_, ?_⟩
    · have hq_supp : q.support = q₁.support ++ (q₂.support ++ [r']) := by
        simp [q, SimpleGraph.Walk.support_append]
      rw [hq_supp]
      by_cases hx : Tdel.Reachable r' x
      · have hx1 : x ∈ U₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
        have hmem : x ∈ q₁.support := by
          rw [hq₁_supp]; exact List.mem_map.mpr ⟨⟨x, hx1⟩, hp₁_supp ⟨x, hx1⟩, rfl⟩
        exact List.mem_append_left _ hmem
      · have hx2 : x ∈ U₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
        have hmem : x ∈ q₂.support := by
          rw [hq₂_supp]; exact List.mem_map.mpr ⟨⟨x, hx2⟩, hp₂_supp ⟨x, hx2⟩, rfl⟩
        exact List.mem_append_right _ (List.mem_append_left _ hmem)
    · have hq₁_cost : (q₁.edges.map w').sum =
          2 * SimpleGraph.edgeWeightSum T₁ (fun e => w' (Sym2.map Subtype.val e)) := by
        rw [hq₁_edges, List.map_map]; exact hp₁_cost
      have hq₂_cost : (q₂.edges.map w').sum =
          2 * SimpleGraph.edgeWeightSum T₂ (fun e => w' (Sym2.map Subtype.val e)) := by
        rw [hq₂_edges, List.map_map]; exact hp₂_cost
      have hq_edges : (q.edges.map w').sum =
          (q₁.edges.map w').sum + w' s(r', u) + (q₂.edges.map w').sum + w' s(u, r') := by
        dsimp only [q]
        simp only [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons,
          SimpleGraph.Walk.edges_nil, List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil]
        ring
      let E₁ := T₁.edgeFinset.image (Sym2.map Subtype.val)
      let E₂ := T₂.edgeFinset.image (Sym2.map Subtype.val)
      have hE₁_sum : SimpleGraph.edgeWeightSum T₁ (fun e => w' (Sym2.map Subtype.val e)) =
          ∑ e ∈ E₁, w' e := by
        rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset, Finset.sum_image]
        intro a _ b _ h; exact Sym2.map.injective Subtype.val_injective h
      have hE₂_sum : SimpleGraph.edgeWeightSum T₂ (fun e => w' (Sym2.map Subtype.val e)) =
          ∑ e ∈ E₂, w' e := by
        rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset, Finset.sum_image]
        intro a _ b _ h; exact Sym2.map.injective Subtype.val_injective h
      have hE_part : T'.edgeFinset = insert s(r', u) (E₁ ∪ E₂) := by
        ext e
        rw [SimpleGraph.mem_edgeFinset, Finset.mem_insert, Finset.mem_union]
        induction e using Sym2.ind with
        | _ a b =>
          simp only [SimpleGraph.mem_edgeSet, E₁, E₂, Finset.mem_image, SimpleGraph.mem_edgeFinset]
          constructor
          · intro hab
            by_cases hEq : s(a, b) = s(r', u)
            · exact Or.inl hEq
            · right
              have hadj_del : Tdel.Adj a b := SimpleGraph.deleteEdges_adj.mpr ⟨hab, hEq⟩
              by_cases ha : Tdel.Reachable r' a
              · have hb : Tdel.Reachable r' b := ha.trans hadj_del.reachable
                have ha1 : a ∈ U₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
                have hb1 : b ∈ U₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
                exact Or.inl ⟨s(⟨a, ha1⟩, ⟨b, hb1⟩), hab, rfl⟩
              · have hb : ¬Tdel.Reachable r' b :=
                  fun hb => ha (hb.trans (Tdel.adj_symm hadj_del).reachable)
                have ha2 : a ∈ U₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
                have hb2 : b ∈ U₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
                exact Or.inr ⟨s(⟨a, ha2⟩, ⟨b, hb2⟩), hab, rfl⟩
          · rintro (hEq | ⟨e₁, he₁, hEq⟩ | ⟨e₂, he₂, hEq⟩)
            · rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hru
              · exact T'.adj_symm hru
            · induction e₁ using Sym2.ind with
              | _ x y =>
                rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact he₁
                · exact T'.adj_symm he₁
            · induction e₂ using Sym2.ind with
              | _ x y =>
                rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact he₂
                · exact T'.adj_symm he₂
      have hdisj₁₂ : Disjoint E₁ E₂ := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        obtain ⟨e₁, _, rfl⟩ := Finset.mem_image.mp he1
        obtain ⟨e₂, _, hEq⟩ := Finset.mem_image.mp he2
        induction e₁ using Sym2.ind with
        | _ a₁ b₁ =>
          induction e₂ using Sym2.ind with
          | _ a₂ b₂ =>
            have ha : a₂.1 = a₁.1 ∨ a₂.1 = b₁.1 := by
              rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact Or.inl h1
              · exact Or.inr h1
            have hnr := (Finset.mem_filter.mp a₂.2).2
            rcases ha with ha | ha
            · exact hnr (ha ▸ (Finset.mem_filter.mp a₁.2).2)
            · exact hnr (ha ▸ (Finset.mem_filter.mp b₁.2).2)
      have hnot_ru : s(r', u) ∉ E₁ ∪ E₂ := by
        intro hIn
        rcases Finset.mem_union.mp hIn with h1 | h2
        · obtain ⟨e₁, _, hEq⟩ := Finset.mem_image.mp h1
          induction e₁ using Sym2.ind with
          | _ a₁ b₁ =>
            rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h2, _⟩
            · exact hsep (h2 ▸ (Finset.mem_filter.mp b₁.2).2)
            · exact hsep (h2 ▸ (Finset.mem_filter.mp a₁.2).2)
        · obtain ⟨e₂, _, hEq⟩ := Finset.mem_image.mp h2
          induction e₂ using Sym2.ind with
          | _ a₂ b₂ =>
            rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨_, h1⟩
            · exact (Finset.mem_filter.mp a₂.2).2 (by rw [h1])
            · exact (Finset.mem_filter.mp b₂.2).2 (by rw [h1])
      rw [hq_edges, hq₁_cost, hq₂_cost, hE₁_sum, hE₂_sum, Sym2.eq_swap (a := u) (b := r'),
        SimpleGraph.edgeWeightSum_eq_sum_edgeFinset, hE_part,
        Finset.sum_insert hnot_ru, Finset.sum_union hdisj₁₂]
      ring

/-- Total consecutive-pair cost of a vertex list under `c`. -/
private def walkListCost {V : Type*} (c : Sym2 V → ℝ) : List V → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => c s(a, b) + walkListCost c (b :: rest)

private theorem walkListCost_support {V : Type*} {G : SimpleGraph V} (c : Sym2 V → ℝ)
    {x y : V} (p : G.Walk x y) :
    walkListCost c p.support = (p.edges.map c).sum := by
  induction p with
  | nil => simp [walkListCost]
  | @cons a b d hadj rest ih =>
    cases rest with
    | nil => simp [walkListCost]
    | cons _ _ =>
      simp only [SimpleGraph.Walk.support_cons, walkListCost, SimpleGraph.Walk.edges_cons,
        List.map_cons, List.sum_cons]
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.edges_cons, List.map_cons,
        List.sum_cons] at ih
      linarith

/-- Metric shortcutting: filtering a vertex list never increases its consecutive-pair cost. -/
private theorem walkListCost_filter_le {V : Type*} {c : Sym2 V → ℝ}
    (hc_nn : ∀ e, 0 ≤ c e) (hc_tri : ∀ u v w, c s(u, w) ≤ c s(u, v) + c s(v, w))
    (P : V → Bool) (l : List V) :
    walkListCost c (l.filter P) ≤ walkListCost c l := by
  have hcons : ∀ (a b : V) (rest : List V),
      walkListCost c (a :: rest) ≤ c s(a, b) + walkListCost c (b :: rest) := by
    intro a b rest
    cases rest with
    | nil => simp [walkListCost, hc_nn]
    | cons d tl => simp only [walkListCost]; linarith [hc_tri a b d]
  have hkept : ∀ (a : V) (rest : List V),
      walkListCost c (a :: rest.filter P) ≤ walkListCost c (a :: rest) := by
    intro a rest
    induction rest generalizing a with
    | nil => simp [walkListCost]
    | cons b tl ih =>
      rw [List.filter_cons]
      by_cases hPb : P b = true
      · simp only [hPb, ↓reduceIte, walkListCost]; linarith [ih b]
      · simp only [hPb]; exact (ih a).trans (hcons a b tl)
  induction l with
  | nil => simp [walkListCost]
  | cons a tl ih =>
    rw [List.filter_cons]
    by_cases hPa : P a = true
    · simp only [hPa, ↓reduceIte]; exact hkept a tl
    · simp only [hPa]
      have hstep : walkListCost c tl ≤ walkListCost c (a :: tl) := by
        cases tl with
        | nil => simp [walkListCost]
        | cons b rest => simp only [walkListCost]; linarith [hc_nn s(a, b)]
      exact ih.trans hstep

/-- Consecutive-pair terminal edges along a vertex list. -/
private def pairEdges {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SteinerInstance V) : List V → Finset (Sym2 inst.Terminal)
  | [] => ∅
  | [_] => ∅
  | a :: b :: rest =>
    if h : a ∈ inst.terminals ∧ b ∈ inst.terminals then
      insert s(⟨a, h.1⟩, ⟨b, h.2⟩) (pairEdges inst (b :: rest))
    else pairEdges inst (b :: rest)

/-- On any complete metric instance, every hyperedge `K ∈ inst.hyperedges` has
`drop inst.termCost K ≤ 2 * inst.fullCompCost K` (Euler-tour shortcutting, `main.tex:2038-2042`). -/
theorem drop_le_two_fullCompCost {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SteinerInstance V) (hmet : inst.IsMetric)
    {K : Finset inst.Terminal} (hK : K ∈ inst.hyperedges) :
    drop inst.termCost K ≤ 2 * inst.fullCompCost K := by
  classical
  obtain ⟨hK_ne, hF_ne⟩ := SteinerInstance.mem_hyperedges.mp hK
  obtain ⟨F, hF_cost, _⟩ := inst.exists_min_fullComponent hF_ne
  obtain ⟨_, _, htri⟩ := inst.isMetric_iff.mp hmet
  obtain ⟨r, hrK⟩ := hK_ne
  have hrV : r.1 ∈ F.verts :=
    F.liftTermSet_subset_verts ((inst.mem_liftTermSet K r.1).mpr ⟨r.2, hrK⟩)
  obtain ⟨p, hp_supp, hp_cost⟩ :=
    exists_closedWalk_double_tree F.isTree (fun e => inst.cost (Sym2.map Subtype.val e)) ⟨r.1, hrV⟩
  let q : F.tree.Walk r.1 r.1 := p.map (SimpleGraph.Embedding.induce (F.verts : Set V)).toHom
  have hq_supp : q.support = p.support.map Subtype.val :=
    SimpleGraph.Walk.support_map (SimpleGraph.Embedding.induce (F.verts : Set V)).toHom p
  have hq_edges : q.edges = p.edges.map (Sym2.map Subtype.val) :=
    SimpleGraph.Walk.edges_map (SimpleGraph.Embedding.induce (F.verts : Set V)).toHom p
  have hq_cost : walkListCost inst.cost q.support = 2 * F.cost := by
    rw [walkListCost_support, hq_edges, List.map_map]
    change (p.edges.map fun e => inst.cost (Sym2.map Subtype.val e)).sum = 2 * F.cost
    rw [hp_cost, SteinerInstance.FullComponent.cost_eq_subgraphCost, inst.subgraphCost_eq_sum,
      SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
    congr 1
    refine Finset.sum_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_ ?_
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      induction e using Sym2.ind with | _ a b => exact he
    · intro e₁ _ e₂ _ hEq; exact Sym2.map.injective Subtype.val_injective hEq
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ a b =>
        obtain ⟨ha, hb⟩ := F.tree_supported a b he
        exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), SimpleGraph.mem_edgeFinset.mpr he, rfl⟩
    · intro e _; rfl
  let P : V → Bool := fun v => decide (v ∈ inst.liftTermSet K)
  let ls : List V := q.support.filter P
  have hls_cost : walkListCost inst.cost ls ≤ 2 * F.cost :=
    (walkListCost_filter_le inst.cost_nonneg htri P q.support).trans (le_of_eq hq_cost)
  have hls_mem : ∀ t ∈ K, t.1 ∈ ls := fun t ht => by
    have htV : t.1 ∈ F.verts :=
      F.liftTermSet_subset_verts ((inst.mem_liftTermSet K t.1).mpr ⟨t.2, ht⟩)
    refine List.mem_filter.mpr ⟨?_, by simp [P, inst.mem_liftTermSet, ht]⟩
    rw [hq_supp]
    exact List.mem_map.mpr ⟨⟨t.1, htV⟩, hp_supp ⟨t.1, htV⟩, rfl⟩
  have hls_sub : ∀ v ∈ ls, v ∈ inst.terminals := fun v hv =>
    inst.liftTermSet_subset K (of_decide_eq_true (List.mem_filter.mp hv).2)
  have hgo_bound : ∀ l : List V, (∀ v ∈ l, v ∈ inst.terminals) →
      (∑ e ∈ pairEdges inst l, inst.termCost e) ≤ walkListCost inst.cost l ∧
      ∀ (a b : inst.Terminal), a.1 ∈ l → b.1 ∈ l →
        (SimpleGraph.fromEdgeSet (pairEdges inst l : Set (Sym2 inst.Terminal))).Reachable a b := by
    intro l
    induction l with
    | nil => intro _; simp [pairEdges, walkListCost]
    | cons a tl ih =>
      intro hall
      have ha : a ∈ inst.terminals := hall a (by simp)
      cases tl with
      | nil =>
        refine ⟨by simp [pairEdges, walkListCost], fun x y hx hy => ?_⟩
        simp only [List.mem_singleton] at hx hy
        exact (Subtype.ext (hx.trans hy.symm) : x = y) ▸ SimpleGraph.Reachable.refl _
      | cons b rest =>
        have hb : b ∈ inst.terminals := hall b (by simp)
        obtain ⟨ih_cost, ih_reach⟩ := ih fun v hv => hall v (List.mem_cons_of_mem _ hv)
        have hpe : pairEdges inst (a :: b :: rest) =
            insert s(⟨a, ha⟩, ⟨b, hb⟩) (pairEdges inst (b :: rest)) := by
          simp only [pairEdges, ha, hb, and_self, ↓reduceDIte]
        have hcost : ∑ e ∈ pairEdges inst (a :: b :: rest), inst.termCost e ≤
            walkListCost inst.cost (a :: b :: rest) := by
          rw [hpe, walkListCost]
          by_cases hIn : s(⟨a, ha⟩, ⟨b, hb⟩) ∈ pairEdges inst (b :: rest)
          · rw [Finset.insert_eq_of_mem hIn]; linarith [inst.cost_nonneg s(a, b)]
          · rw [Finset.sum_insert hIn, inst.termCost_mk]; linarith
        refine ⟨hcost, fun x y hx hy => ?_⟩
        let G_ab := SimpleGraph.fromEdgeSet
          (pairEdges inst (a :: b :: rest) : Set (Sym2 inst.Terminal))
        let G_b := SimpleGraph.fromEdgeSet (pairEdges inst (b :: rest) : Set (Sym2 inst.Terminal))
        have hleG : G_b ≤ G_ab :=
          SimpleGraph.fromEdgeSet_mono (by rw [hpe, Finset.coe_insert]; exact Set.subset_insert _ _)
        have hab_r : G_ab.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
          by_cases hEq : a = b
          · exact (Subtype.ext hEq : (⟨a, ha⟩ : inst.Terminal) = ⟨b, hb⟩) ▸
              SimpleGraph.Reachable.refl _
          · have hadj : G_ab.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
              rw [SimpleGraph.fromEdgeSet_adj, hpe, Finset.coe_insert]
              exact ⟨Set.mem_insert _ _, fun h => hEq (congrArg Subtype.val h)⟩
            exact hadj.reachable
        have hreach_b : ∀ z : inst.Terminal, z.1 ∈ a :: b :: rest → G_ab.Reachable ⟨b, hb⟩ z := by
          intro z hz
          rcases List.mem_cons.mp hz with hza | hz'
          · exact (Subtype.ext hza : z = ⟨a, ha⟩).symm ▸ hab_r.symm
          · exact (ih_reach ⟨b, hb⟩ z (by simp) hz').mono hleG
        exact (hreach_b x hx).symm.trans (hreach_b y hy)
  obtain ⟨hHK_cost, hHK_reach⟩ := hgo_bound ls hls_sub
  let HK : SimpleGraph inst.Terminal :=
    SimpleGraph.fromEdgeSet (pairEdges inst ls : Set (Sym2 inst.Terminal))
  obtain ⟨Tc, hTc, hTc_eq⟩ := exists_isMST_top (contractWeight inst.termCost K)
  let Tc' : SimpleGraph inst.Terminal :=
    { Adj := fun u v => Tc.Adj u v ∧ ¬(u ∈ K ∧ v ∈ K)
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨Tc.adj_symm h1, fun ⟨hv, hu⟩ => h2 ⟨hu, hv⟩⟩⟩
      loopless := ⟨fun _ ⟨h1, _⟩ => Tc.loopless.irrefl _ h1⟩ }
  let Htot : SimpleGraph inst.Terminal := Tc' ⊔ HK
  have hHtot_conn : Htot.Connected := by
    refine SimpleGraph.Connected.mk fun x y => ?_
    obtain ⟨w⟩ := hTc.1.2.connected x y
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hab _ ih =>
      have hab_r : Htot.Reachable a b := by
        by_cases hK_ab : a ∈ K ∧ b ∈ K
        · exact (hHK_reach a b (hls_mem a hK_ab.1) (hls_mem b hK_ab.2)).mono le_sup_right
        · have hadj : Htot.Adj a b := Or.inl ⟨hab, hK_ab⟩
          exact hadj.reachable
      exact hab_r.trans ih
  have hmtst_le : mtstCost inst.termCost ≤
      mtstCost (contractWeight inst.termCost K) + 2 * F.cost := by
    refine (mtstCost_le_of_connected inst.termCost_nonneg hHtot_conn).trans ?_
    rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
    have hsub : Htot.edgeFinset ⊆ Tc'.edgeFinset ∪ HK.edgeFinset := by
      intro e he
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_sup] at he
      exact Finset.mem_union.mpr (by simpa [SimpleGraph.mem_edgeFinset] using he)
    have h1 : ∑ e ∈ Htot.edgeFinset, inst.termCost e ≤
        (∑ e ∈ Tc'.edgeFinset, inst.termCost e) + (∑ e ∈ HK.edgeFinset, inst.termCost e) := by
      have ha := Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => inst.termCost_nonneg e
      have hb := Finset.sum_union_inter (s₁ := Tc'.edgeFinset) (s₂ := HK.edgeFinset)
        (f := inst.termCost)
      have hc : 0 ≤ ∑ e ∈ Tc'.edgeFinset ∩ HK.edgeFinset, inst.termCost e :=
        Finset.sum_nonneg fun e _ => inst.termCost_nonneg e
      linarith
    have hTc'_le : ∑ e ∈ Tc'.edgeFinset, inst.termCost e ≤
        mtstCost (contractWeight inst.termCost K) := by
      rw [← hTc_eq, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
      have heq_on : ∑ e ∈ Tc'.edgeFinset, inst.termCost e =
          ∑ e ∈ Tc'.edgeFinset, contractWeight inst.termCost K e := by
        refine Finset.sum_congr rfl fun e he => ?_
        rw [SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ u v => simp only [contractWeight_mk, he.2, ↓reduceIte]
      rw [heq_on]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_
        (fun e _ _ => contractWeight_nonneg inst.termCost_nonneg K e)
      intro e he
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      induction e using Sym2.ind with | _ u v => exact he.1
    have hHK_le : ∑ e ∈ HK.edgeFinset, inst.termCost e ≤ 2 * F.cost := by
      have hsub_pe : HK.edgeFinset ⊆ pairEdges inst ls := fun e he => by
        rw [SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ u v => rw [SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj] at he; exact he.1
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_pe
        fun e _ _ => inst.termCost_nonneg e).trans (hHK_cost.trans hls_cost)
    linarith
  rw [drop_eq_sub, ← hF_cost]; linarith

/-- **Terminal MST $2$-approximation bound against `(P)`** (`main.tex:2038-2042`): on any complete
metric Steiner tree instance, $\mathrm{mtst}(G; c) \le 2\,\mathrm{OPT}(\mathcal{P})$. -/
theorem mtst_le_two_optP {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SteinerInstance V) (hmet : inst.IsMetric) :
    mtstCost inst.termCost ≤ 2 * inst.optP :=
  mtstCost_le_mul_optP_of_drop_le inst inst.termCost_nonneg (by norm_num)
    (fun K hK => drop_le_two_fullCompCost inst hmet hK)

end EulerTourBound

/-! ### Loss forests and the Karpinski–Zelikovsky bound (`loss(K) ≤ C_K / 2`) -/

section KarpinskiZelikovsky

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A *loss forest* of a full component `F : inst.FullComponent K` (`main.tex:2060-2066`): a
subgraph `L ≤ F.tree` connecting every vertex of `F` to some terminal in `K` while connecting no
two distinct terminals in `K`. -/
def SteinerInstance.IsLossForest (inst : SteinerInstance V) (K : Finset inst.Terminal)
    (F : inst.FullComponent K) (L : SimpleGraph V) : Prop :=
  L ≤ F.tree ∧
    (∀ v ∈ F.verts, ∃ t ∈ K, L.Reachable v t.1) ∧
    (∀ t₁ ∈ K, ∀ t₂ ∈ K, L.Reachable t₁.1 t₂.1 → t₁ = t₂)

theorem SteinerInstance.isLossForest_iff (inst : SteinerInstance V) (K : Finset inst.Terminal)
    (F : inst.FullComponent K) (L : SimpleGraph V) :
    inst.IsLossForest K F L ↔
      L ≤ F.tree ∧
        (∀ v ∈ F.verts, ∃ t ∈ K, L.Reachable v t.1) ∧
        (∀ t₁ ∈ K, ∀ t₂ ∈ K, L.Reachable t₁.1 t₂.1 → t₁ = t₂) := by
  rfl

/-- The minimum loss cost $\mathrm{loss}(K)$ of a hyperedge $K$ over all minimum-cost full
components $F$ for $K$ (`main.tex:2061-2065`). -/
noncomputable def SteinerInstance.fullCompLoss (inst : SteinerInstance V)
    (K : Finset inst.Terminal) : ℝ :=
  sInf {w : ℝ | ∃ (F : inst.FullComponent K) (L : SimpleGraph V),
    F.cost = inst.fullCompCost K ∧ inst.IsLossForest K F L ∧ inst.subgraphCost L = w}

/-- Every full component `F` on a complete metric instance with `2 ≤ |K|` can be replaced by a
minimum-cost full component whose Steiner vertices all have degree `≥ 3` in `F.tree`. -/
private theorem exists_deg_ge_three_min_fullComponent (inst : SteinerInstance V)
    (hmet : inst.IsMetric) {K : Finset inst.Terminal} (hK : K ∈ inst.hyperedges)
    (hK2 : 2 ≤ K.card) :
    ∃ F : inst.FullComponent K, F.cost = inst.fullCompCost K ∧
      ∀ s ∈ F.verts, s ∉ inst.terminals →
        3 ≤ ({u : V | F.tree.Adj s u} : Set V).ncard := by
  classical
  let _ : Fintype (inst.FullComponent K) := Fintype.ofFinite _
  obtain ⟨hcomp, _, htri⟩ := inst.isMetric_iff.mp hmet
  have hmin_ne : (Finset.univ.filter fun F : inst.FullComponent K =>
      F.cost = inst.fullCompCost K).Nonempty := by
    obtain ⟨F₀, hF₀, _⟩ := inst.exists_min_fullComponent (SteinerInstance.mem_hyperedges.mp hK).2
    exact ⟨F₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF₀⟩⟩
  obtain ⟨F, hF_mem, hF_min⟩ := Finset.exists_min_image
    (Finset.univ.filter fun F : inst.FullComponent K => F.cost = inst.fullCompCost K)
    (fun F => F.verts.card) hmin_ne
  have hF_cost : F.cost = inst.fullCompCost K := (Finset.mem_filter.mp hF_mem).2
  refine ⟨F, hF_cost, fun s hsV hs_nt => ?_⟩
  let nbrs : Finset V := Finset.univ.filter fun u : V => F.tree.Adj s u
  have hnbrs_ncard : ({u : V | F.tree.Adj s u} : Set V).ncard = nbrs.card := by
    have hset : ({u : V | F.tree.Adj s u} : Set V) = (nbrs : Set V) := by
      ext u; simp [nbrs]
    rw [hset, Set.ncard_coe_finset]
  rw [hnbrs_ncard]
  by_contra hdeg_lt
  push Not at hdeg_lt
  have hnbrs_le2 : nbrs.card ≤ 2 := by omega
  have hnbrs_pos : 1 ≤ nbrs.card := by
    obtain ⟨t, htK⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
    have htV : t.1 ∈ F.verts :=
      F.liftTermSet_subset_verts ((inst.mem_liftTermSet K t.1).mpr ⟨t.2, htK⟩)
    obtain ⟨p⟩ := F.isTree.connected ⟨s, hsV⟩ ⟨t.1, htV⟩
    have hne : (⟨s, hsV⟩ : (F.verts : Set V)) ≠ ⟨t.1, htV⟩ := fun h => by
      have hs_eq : s = t.1 := congrArg Subtype.val h
      exact hs_nt (hs_eq ▸ t.2)
    obtain ⟨u, hadj⟩ : ∃ u : V, F.tree.Adj s u := by
      generalize h1 : (⟨s, hsV⟩ : (F.verts : Set V)) = x₁ at p
      generalize h2 : (⟨t.1, htV⟩ : (F.verts : Set V)) = x₂ at p
      cases p with
      | nil => exact absurd (h1.trans h2.symm) hne
      | @cons _ w _ hadj _ =>
        have h1' : s = x₁.1 := congrArg Subtype.val h1
        exact ⟨w.1, h1' ▸ hadj⟩
    exact Finset.one_le_card.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩
  have hverts' : (F.verts.erase s) ∩ inst.terminals = inst.liftTermSet K := by
    rw [← F.verts_inter_terminals]
    ext x
    simp only [Finset.mem_inter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, hxV⟩, hxt⟩ => ⟨hxV, hxt⟩,
      fun ⟨hxV, hxt⟩ => ⟨⟨fun h => hs_nt (h ▸ hxt), hxV⟩, hxt⟩⟩
  have hF_card_tree : Nat.card (F.tree.induce (F.verts : Set V)).edgeSet + 1 =
      Nat.card (F.verts : Set V) := (SimpleGraph.isTree_iff_connected_and_card.mp F.isTree).2
  have hF_edges_bij : (F.tree.induce (F.verts : Set V)).edgeFinset.card =
    F.tree.edgeFinset.card := by
    refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
    · intro e he; rw [SimpleGraph.mem_edgeFinset] at he ⊢
      induction e using Sym2.ind with | _ a b => exact he
    · intro _ _ _ _ h; exact Sym2.map.injective Subtype.val_injective h
    · intro e he; rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ a b =>
        obtain ⟨ha, hb⟩ := F.tree_supported a b he
        exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), SimpleGraph.mem_edgeFinset.mpr he, rfl⟩
  have hF_card_eq : F.tree.edgeFinset.card + 1 = F.verts.card := by
    rw [Nat.card_coe_set_eq, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
      Nat.card_coe_set_eq, Set.ncard_coe_finset, hF_edges_bij] at hF_card_tree
    exact hF_card_tree
  by_cases hdeg1 : nbrs.card = 1
  · -- Case 1: Steiner leaf `s` (`deg = 1`): prune `s` and its incident edge `s(s, a)`.
    obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hdeg1
    have hsa : F.tree.Adj s a := (Finset.mem_filter.mp (ha_eq ▸ Finset.mem_singleton_self a)).2
    have huniq_s : ∀ u, F.tree.Adj s u → u = a := fun u hu =>
      Finset.mem_singleton.mp (ha_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
    let verts' := F.verts.erase s
    let tree' := F.tree.deleteEdges {s(s, a)}
    have hsupp' : ∀ u v, tree'.Adj u v → u ∈ verts' ∧ v ∈ verts' := fun u v huv => by
      obtain ⟨huv_F, hne_sa⟩ := SimpleGraph.deleteEdges_adj.mp huv
      obtain ⟨huV, hvV⟩ := F.tree_supported u v huv_F
      have hus : u ≠ s := fun h => hne_sa (by
        subst h; rw [huniq_s v huv_F]; exact Set.mem_singleton _)
      have hvs : v ≠ s := fun h => hne_sa (by
        subst h; rw [huniq_s u (F.tree.adj_symm huv_F), Sym2.eq_swap]; exact Set.mem_singleton _)
      exact ⟨Finset.mem_erase.mpr ⟨hus, huV⟩, Finset.mem_erase.mpr ⟨hvs, hvV⟩⟩
    have hconn' : (tree'.induce (verts' : Set V)).Connected := by
      have hne_v : Nonempty (verts' : Set V) := by
        obtain ⟨t, htK⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
        have htV : t.1 ∈ F.verts :=
          F.liftTermSet_subset_verts ((inst.mem_liftTermSet K t.1).mpr ⟨t.2, htK⟩)
        exact ⟨⟨t.1, Finset.mem_erase.mpr ⟨fun h => hs_nt (h ▸ t.2), htV⟩⟩⟩
      refine SimpleGraph.Connected.mk fun x y => ?_
      obtain ⟨w⟩ := F.isTree.connected ⟨x.1, (Finset.mem_erase.mp x.2).2⟩
        ⟨y.1, (Finset.mem_erase.mp y.2).2⟩
      let p := w.toPath
      have hs_not_p : ⟨s, hsV⟩ ∉ p.1.support := by
        intro hs_in
        -- A simple path with endpoints `≠ s` cannot visit a degree-1 vertex `s`!
        have hstep : ∀ {p₁ p₂ : (F.verts : Set V)}
          (r : (F.tree.induce (F.verts : Set V)).Walk p₁ p₂),
            r.IsPath → p₁.1 ≠ s → p₂.1 ≠ s → ⟨s, hsV⟩ ∉ r.support := by
          intro p₁ p₂ r
          induction r with
          | nil => intro _ hp1 _ hIn; simp only [SimpleGraph.Walk.support_nil,
              List.mem_singleton] at hIn; exact hp1 (congrArg Subtype.val hIn.symm)
          | @cons p₁ q₁ p₂ h1 rest ih =>
            intro hr hp1 hp2 hIn
            rcases List.mem_cons.mp hIn with hEq | hIn_rest
            · exact hp1 (congrArg Subtype.val hEq.symm)
            · by_cases hq1 : q₁.1 = s
              · cases rest with
                | nil => exact hp2 hq1
                | @cons _ q₂ _ h2 rest' =>
                  have hp1_a : p₁.1 = a := huniq_s p₁.1 (hq1 ▸ F.tree.adj_symm h1)
                  have hq2_a : q₂.1 = a := huniq_s q₂.1 (hq1 ▸ h2)
                  have hnd := hr.support_nodup
                  simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
                  have heq : p₁ = q₂ := Subtype.ext (hp1_a.trans hq2_a.symm)
                  exact hnd.1 (Or.inr (heq ▸ rest'.start_mem_support))
              · exact ih hr.of_cons hq1 hp2 hIn_rest
        exact hstep p.1 p.2 (Finset.mem_erase.mp x.2).1 (Finset.mem_erase.mp y.2).1 hs_in
      have htrans : ∀ {p₁ p₂ : (F.verts : Set V)}
        (r : (F.tree.induce (F.verts : Set V)).Walk p₁ p₂),
          ⟨s, hsV⟩ ∉ r.support → ∀ (h₁ : p₁.1 ∈ verts') (h₂ : p₂.1 ∈ verts'),
            (tree'.induce (verts' : Set V)).Reachable ⟨p₁.1, h₁⟩ ⟨p₂.1, h₂⟩ := by
        intro p₁ p₂ r
        induction r with
        | nil => intro _ h₁ h₂; exact SimpleGraph.Reachable.refl _
        | @cons p₁ q₁ p₂ h1 rest ih =>
          intro hns h₁ h₂
          have hq1_ne : q₁.1 ≠ s := fun h => by
            have hq1_eq : (⟨s, hsV⟩ : (F.verts : Set V)) = q₁ := Subtype.ext h.symm
            exact hns (List.mem_cons_of_mem _ (hq1_eq ▸ rest.start_mem_support))
          have hq1_v : q₁.1 ∈ verts' := Finset.mem_erase.mpr ⟨hq1_ne, q₁.2⟩
          have hne_sa : s(p₁.1, q₁.1) ≠ s(s, a) := fun hEq => by
            rcases Sym2.eq_iff.mp hEq with ⟨h, _⟩ | ⟨_, h⟩
            · exact (Finset.mem_erase.mp h₁).1 h
            · exact hq1_ne h
          have hadj' : (tree'.induce (verts' : Set V)).Adj ⟨p₁.1, h₁⟩ ⟨q₁.1, hq1_v⟩ :=
            SimpleGraph.deleteEdges_adj.mpr ⟨h1, hne_sa⟩
          exact hadj'.reachable.trans (ih (fun h => hns (List.mem_cons_of_mem _ h)) hq1_v h₂)
      exact htrans p.1 hs_not_p x.2 y.2
    have htree' : (tree'.induce (verts' : Set V)).IsTree := by
      refine ⟨hconn', fun _ c hc => ?_⟩
      have hle_ind : (tree'.induce (verts' : Set V)) ≤
          (F.tree.induce (verts' : Set V)) := fun _ _ h => (SimpleGraph.deleteEdges_adj.mp h).1
      let emb : (F.tree.induce (verts' : Set V)) ↪g (F.tree.induce (F.verts : Set V)) :=
        { toFun := fun x => ⟨x.1, (Finset.mem_erase.mp x.2).2⟩
          inj' := fun _ _ h => Subtype.ext (Subtype.mk.inj h)
          map_rel_iff' := Iff.rfl }
      have hc' : (c.map (SimpleGraph.Hom.ofLE hle_ind)).IsCycle :=
        ⟨⟨⟨by simpa [SimpleGraph.Walk.edges_map] using hc.isTrail.edges_nodup⟩,
          fun hnil => hc.ne_nil (by cases c <;> simp at hnil ⊢)⟩,
         by simpa [SimpleGraph.Walk.support_map] using hc.support_nodup⟩
      exact F.isTree.isAcyclic _ (hc'.map (f := emb.toHom) emb.injective)
    let F' : inst.FullComponent K :=
      { verts := verts'
        tree := tree'
        verts_inter_terminals := hverts'
        tree_le := (SimpleGraph.deleteEdges_le _).trans F.tree_le
        tree_supported := hsupp'
        isTree := htree'
        terminals_are_leaves := fun h2 t ht u v htu htv =>
          F.terminals_are_leaves h2 t ht u v
            (SimpleGraph.deleteEdges_adj.mp htu).1 (SimpleGraph.deleteEdges_adj.mp htv).1 }
    have hF'_le : F'.cost ≤ F.cost := by
      rw [SteinerInstance.FullComponent.cost_eq_subgraphCost,
        SteinerInstance.FullComponent.cost_eq_subgraphCost]
      exact inst.subgraphCost_mono (SimpleGraph.deleteEdges_le _)
    have hF'_cost : F'.cost = inst.fullCompCost K :=
      le_antisymm (hF'_le.trans (le_of_eq hF_cost)) (inst.fullCompCost_le F')
    have hle_card := hF_min F' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF'_cost⟩)
    have hlt_card : F'.verts.card < F.verts.card := Finset.card_erase_lt_of_mem hsV
    omega
  · -- Case 2: Steiner vertex `s` of degree 2 with distinct neighbors `a ≠ b`: shortcut `a - s - b`.
    have hdeg2 : nbrs.card = 2 := by omega
    obtain ⟨a, b, hab_ne, hab_eq⟩ := Finset.card_eq_two.mp hdeg2
    have hsa : F.tree.Adj s a :=
      (Finset.mem_filter.mp (hab_eq ▸ Finset.mem_insert_self a {b})).2
    have hsb : F.tree.Adj s b :=
      (Finset.mem_filter.mp (hab_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).2
    have huniq_s : ∀ u, F.tree.Adj s u → u = a ∨ u = b := fun u hu => by
      have : u ∈ ({a, b} : Finset V) := hab_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
      simpa using this
    have haV : a ∈ F.verts := (F.tree_supported s a hsa).2
    have hbV : b ∈ F.verts := (F.tree_supported s b hsb).2
    have hnot_ab : ¬F.tree.Adj a b := fun hab_F => by
      let TF := F.tree.induce (F.verts : Set V)
      have hsa' : TF.Adj ⟨a, haV⟩ ⟨s, hsV⟩ := F.tree.adj_symm hsa
      have hsb' : TF.Adj ⟨s, hsV⟩ ⟨b, hbV⟩ := hsb
      have hab' : TF.Adj ⟨a, haV⟩ ⟨b, hbV⟩ := hab_F
      let p1 : TF.Walk ⟨a, haV⟩ ⟨b, hbV⟩ :=
        SimpleGraph.Walk.cons hsa' (SimpleGraph.Walk.cons hsb' SimpleGraph.Walk.nil)
      have hpa : p1.IsPath :=
        SimpleGraph.Walk.IsPath.cons
          (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil
            (by simp [Subtype.mk.injEq, F.tree.ne_of_adj hsb]))
          (by simp [Subtype.mk.injEq, (F.tree.ne_of_adj hsa).symm, hab_ne])
      let p2 : TF.Walk ⟨a, haV⟩ ⟨b, hbV⟩ :=
        SimpleGraph.Walk.cons hab' SimpleGraph.Walk.nil
      have hpb : p2.IsPath :=
        SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil
          (by simp [Subtype.mk.injEq, hab_ne])
      have huniq : p1.length = p2.length := congrArg (fun p => p.1.length)
        ((F.isTree.isAcyclic.subsingleton_path ⟨a, haV⟩ ⟨b, hbV⟩).elim ⟨p1, hpa⟩ ⟨p2, hpb⟩)
      have hp1_len : p1.length = 2 := rfl
      have hp2_len : p2.length = 1 := rfl
      omega
    let verts' := F.verts.erase s
    let tree' : SimpleGraph V :=
      (F.tree.deleteEdges {s(s, a), s(s, b)}) ⊔ SimpleGraph.fromEdgeSet {s(a, b)}
    have haV' : a ∈ verts' := Finset.mem_erase.mpr ⟨(F.tree.ne_of_adj hsa).symm, haV⟩
    have hbV' : b ∈ verts' := Finset.mem_erase.mpr ⟨(F.tree.ne_of_adj hsb).symm, hbV⟩
    have hab_tree' : tree'.Adj a b :=
      Or.inr (by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨Set.mem_singleton _, hab_ne⟩)
    have htree'_le : tree' ≤ inst.graph := by
      refine sup_le ((SimpleGraph.deleteEdges_le _).trans F.tree_le) ?_
      intro u v huv
      rw [SimpleGraph.fromEdgeSet_adj] at huv
      rw [hcomp]; simpa using huv.2
    have hsupp' : ∀ u v, tree'.Adj u v → u ∈ verts' ∧ v ∈ verts' := fun u v huv => by
      rcases huv with huv_del | huv_ab
      · obtain ⟨huv_F, hne_e⟩ := SimpleGraph.deleteEdges_adj.mp huv_del
        obtain ⟨huV, hvV⟩ := F.tree_supported u v huv_F
        have hus : u ≠ s := fun h => hne_e (by
          subst h; rcases huniq_s v huv_F with rfl | rfl <;> simp)
        have hvs : v ≠ s := fun h => hne_e (by
          subst h; rcases huniq_s u (F.tree.adj_symm huv_F) with rfl | rfl <;>
            simp [Sym2.eq_swap])
        exact ⟨Finset.mem_erase.mpr ⟨hus, huV⟩, Finset.mem_erase.mpr ⟨hvs, hvV⟩⟩
      · rw [SimpleGraph.fromEdgeSet_adj] at huv_ab
        rcases Sym2.eq_iff.mp huv_ab.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨haV', hbV'⟩
        · exact ⟨hbV', haV'⟩
    have hconn' : (tree'.induce (verts' : Set V)).Connected := by
      have : Nonempty (verts' : Set V) := ⟨⟨a, haV'⟩⟩
      -- Strong induction on walk length in `F.tree` between vertices of `verts'`.
      have hwalk : ∀ n : ℕ, ∀ {x y : (F.verts : Set V)}
          (p : (F.tree.induce (F.verts : Set V)).Walk x y), p.length ≤ n →
          ∀ (hx : x.1 ∈ verts') (hy : y.1 ∈ verts'),
            (tree'.induce (verts' : Set V)).Reachable ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
        intro n
        induction n with
        | zero =>
          intro x y p hlen hx hy
          cases p with
          | nil => exact SimpleGraph.Reachable.refl _
          | cons _ _ => simp at hlen
        | succ k ih =>
          intro x y p hlen hx hy
          cases p with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons x z y hxz rest =>
            by_cases hzs : z.1 = s
            · cases rest with
              | nil => exact absurd hzs (Finset.mem_erase.mp hy).1
              | @cons _ w _ hzw rest' =>
                have hx_ab : x.1 = a ∨ x.1 = b := huniq_s x.1 (hzs ▸ F.tree.adj_symm hxz)
                have hw_ab : w.1 = a ∨ w.1 = b := huniq_s w.1 (hzs ▸ hzw)
                have hwV' : w.1 ∈ verts' := by
                  rcases hw_ab with h | h <;> rw [h]
                  · exact haV'
                  · exact hbV'
                have hrest_r : (tree'.induce (verts' : Set V)).Reachable ⟨w.1, hwV'⟩ ⟨y.1, hy⟩ :=
                  ih rest' (by simp at hlen; omega) hwV' hy
                have hxw_r : (tree'.induce (verts' : Set V)).Reachable ⟨x.1, hx⟩ ⟨w.1, hwV'⟩ := by
                  rcases hx_ab with hx' | hx' <;> rcases hw_ab with hw' | hw'
                  · exact (Subtype.ext (hx'.trans hw'.symm) :
                      (⟨x.1, hx⟩ : (verts' : Set V)) = ⟨w.1, hwV'⟩) ▸ SimpleGraph.Reachable.refl _
                  · have hadj : (tree'.induce (verts' : Set V)).Adj ⟨x.1, hx⟩ ⟨w.1, hwV'⟩ := by
                      change tree'.Adj x.1 w.1; rw [hx', hw']; exact hab_tree'
                    exact hadj.reachable
                  · have hadj : (tree'.induce (verts' : Set V)).Adj ⟨x.1, hx⟩ ⟨w.1, hwV'⟩ := by
                      change tree'.Adj x.1 w.1; rw [hx', hw']; exact tree'.adj_symm hab_tree'
                    exact hadj.reachable
                  · exact (Subtype.ext (hx'.trans hw'.symm) :
                      (⟨x.1, hx⟩ : (verts' : Set V)) = ⟨w.1, hwV'⟩) ▸ SimpleGraph.Reachable.refl _
                exact hxw_r.trans hrest_r
            · have hzV' : z.1 ∈ verts' := Finset.mem_erase.mpr ⟨hzs, z.2⟩
              have hne_e : s(x.1, z.1) ∉ ({s(s, a), s(s, b)} : Set (Sym2 V)) := by
                intro hIn
                have hxs : x.1 ≠ s := (Finset.mem_erase.mp hx).1
                rcases hIn with hEq | hEq <;>
                  rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact hxs h1
                · exact hzs h2
                · exact hxs h1
                · exact hzs h2
              have hadj : (tree'.induce (verts' : Set V)).Adj ⟨x.1, hx⟩ ⟨z.1, hzV'⟩ :=
                Or.inl (SimpleGraph.deleteEdges_adj.mpr ⟨hxz, hne_e⟩)
              exact hadj.reachable.trans (ih rest (by simp at hlen; omega) hzV' hy)
      refine SimpleGraph.Connected.mk fun x y => ?_
      obtain ⟨w⟩ := F.isTree.connected ⟨x.1, (Finset.mem_erase.mp x.2).2⟩
        ⟨y.1, (Finset.mem_erase.mp y.2).2⟩
      exact hwalk w.length w le_rfl x.2 y.2
    have hedge_tree' : tree'.edgeFinset =
        insert s(a, b) ((F.tree.edgeFinset.erase s(s, a)).erase s(s, b)) := by
      ext e
      rw [SimpleGraph.mem_edgeFinset, Finset.mem_insert, Finset.mem_erase, Finset.mem_erase,
        SimpleGraph.mem_edgeFinset]
      induction e using Sym2.ind with
      | _ u v =>
        simp only [tree', SimpleGraph.mem_edgeSet, SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj,
          Set.mem_insert_iff, Set.mem_singleton_iff, not_or, SimpleGraph.fromEdgeSet_adj]
        constructor
        · rintro (⟨h1, h2, h3⟩ | ⟨hEq, _⟩)
          · exact Or.inr ⟨h3, h2, h1⟩
          · exact Or.inl hEq
        · rintro (hEq | ⟨h3, h2, h1⟩)
          · refine Or.inr ⟨hEq, fun huv => ?_⟩
            subst huv
            rcases Sym2.eq_iff.mp hEq with ⟨rfl, h⟩ | ⟨rfl, h⟩
            · exact hab_ne h
            · exact hab_ne h.symm
          · exact Or.inl ⟨h1, h2, h3⟩
    have hsa_ne_sb : s(s, a) ≠ s(s, b) := fun hEq => by
      rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨h, _⟩
      · exact hab_ne h
      · exact F.tree.ne_of_adj hsb h
    have hnot_ab_mem : s(a, b) ∉ (F.tree.edgeFinset.erase s(s, a)).erase s(s, b) := fun hIn =>
      hnot_ab (SimpleGraph.mem_edgeFinset.mp
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hIn)))
    have hcard_tree' : tree'.edgeFinset.card + 1 = F.tree.edgeFinset.card := by
      have hsa_in : s(s, a) ∈ F.tree.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hsa
      have hsb_in : s(s, b) ∈ F.tree.edgeFinset.erase s(s, a) :=
        Finset.mem_erase.mpr ⟨hsa_ne_sb.symm, SimpleGraph.mem_edgeFinset.mpr hsb⟩
      rw [hedge_tree', Finset.card_insert_of_notMem hnot_ab_mem,
        Finset.card_erase_of_mem hsb_in, Finset.card_erase_of_mem hsa_in]
      have h2 : 2 ≤ F.tree.edgeFinset.card := by
        have hsub : ({s(s, a), s(s, b)} : Finset (Sym2 V)) ⊆ F.tree.edgeFinset := by
          intro e he; rcases Finset.mem_insert.mp he with rfl | he
          · exact hsa_in
          · exact (Finset.mem_singleton.mp he) ▸ SimpleGraph.mem_edgeFinset.mpr hsb
        calc 2 = ({s(s, a), s(s, b)} : Finset (Sym2 V)).card := (Finset.card_pair hsa_ne_sb).symm
          _ ≤ F.tree.edgeFinset.card := Finset.card_le_card hsub
      omega
    have hind_edges_bij :
        (tree'.induce (verts' : Set V)).edgeFinset.card = tree'.edgeFinset.card := by
      refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
      · intro e he; rw [SimpleGraph.mem_edgeFinset] at he ⊢
        induction e using Sym2.ind with | _ x y => exact he
      · intro _ _ _ _ h; exact Sym2.map.injective Subtype.val_injective h
      · intro e he; rw [SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ x y =>
          obtain ⟨hx, hy⟩ := hsupp' x y he
          exact ⟨s(⟨x, hx⟩, ⟨y, hy⟩), SimpleGraph.mem_edgeFinset.mpr he, rfl⟩
    have htree' : (tree'.induce (verts' : Set V)).IsTree := by
      rw [SimpleGraph.isTree_iff_connected_and_card]
      refine ⟨hconn', ?_⟩
      rw [Nat.card_coe_set_eq, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
        Nat.card_coe_set_eq, Set.ncard_coe_finset, hind_edges_bij]
      have hvc : verts'.card + 1 = F.verts.card := by
        have := Finset.card_erase_add_one hsV; exact this
      omega
    have hleaves' : ∀ t ∈ inst.liftTermSet K, ∀ u v, tree'.Adj t u → tree'.Adj t v → u = v := by
      intro t ht u v htu htv
      have huniq_ab : ∀ w, tree'.Adj a w → t = a → w = b := fun w haw hta => by
        rcases haw with haw_del | haw_ab
        · obtain ⟨haw_F, hne_e⟩ := SimpleGraph.deleteEdges_adj.mp haw_del
          have hws : w = s :=
            F.terminals_are_leaves hK2 a (hta ▸ ht) w s haw_F (F.tree.adj_symm hsa)
          exact absurd (by subst hws; simp [Sym2.eq_swap]) hne_e
        · rw [SimpleGraph.fromEdgeSet_adj] at haw_ab
          rcases Sym2.eq_iff.mp haw_ab.1 with ⟨_, rfl⟩ | ⟨h, _⟩
          · rfl
          · exact absurd h hab_ne
      have huniq_ba : ∀ w, tree'.Adj b w → t = b → w = a := fun w hbw htb => by
        rcases hbw with hbw_del | hbw_ab
        · obtain ⟨hbw_F, hne_e⟩ := SimpleGraph.deleteEdges_adj.mp hbw_del
          have hws : w = s :=
            F.terminals_are_leaves hK2 b (htb ▸ ht) w s hbw_F (F.tree.adj_symm hsb)
          exact absurd (by subst hws; simp [Sym2.eq_swap]) hne_e
        · rw [SimpleGraph.fromEdgeSet_adj] at hbw_ab
          rcases Sym2.eq_iff.mp hbw_ab.1 with ⟨h, _⟩ | ⟨_, rfl⟩
          · exact absurd h.symm hab_ne
          · rfl
      by_cases hta : t = a
      · exact (huniq_ab u (hta ▸ htu) hta).trans (huniq_ab v (hta ▸ htv) hta).symm
      · by_cases htb : t = b
        · exact (huniq_ba u (htb ▸ htu) htb).trans (huniq_ba v (htb ▸ htv) htb).symm
        · have htu_F : F.tree.Adj t u := htu.elim (fun h => (SimpleGraph.deleteEdges_adj.mp h).1)
            (fun h => by
              rw [SimpleGraph.fromEdgeSet_adj] at h
              rcases Sym2.eq_iff.mp h.1 with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact absurd h1 hta
              · exact absurd h1 htb)
          have htv_F : F.tree.Adj t v := htv.elim (fun h => (SimpleGraph.deleteEdges_adj.mp h).1)
            (fun h => by
              rw [SimpleGraph.fromEdgeSet_adj] at h
              rcases Sym2.eq_iff.mp h.1 with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact absurd h1 hta
              · exact absurd h1 htb)
          exact F.terminals_are_leaves hK2 t ht u v htu_F htv_F
    let F' : inst.FullComponent K :=
      { verts := verts'
        tree := tree'
        verts_inter_terminals := hverts'
        tree_le := htree'_le
        tree_supported := hsupp'
        isTree := htree'
        terminals_are_leaves := fun _ => hleaves' }
    have hF'_le : F'.cost ≤ F.cost := by
      rw [SteinerInstance.FullComponent.cost_eq_subgraphCost,
        SteinerInstance.FullComponent.cost_eq_subgraphCost, inst.subgraphCost_eq_sum,
        inst.subgraphCost_eq_sum, hedge_tree', Finset.sum_insert hnot_ab_mem]
      have hsa_in : s(s, a) ∈ F.tree.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hsa
      have hsb_in : s(s, b) ∈ F.tree.edgeFinset.erase s(s, a) :=
        Finset.mem_erase.mpr ⟨hsa_ne_sb.symm, SimpleGraph.mem_edgeFinset.mpr hsb⟩
      have h1 := Finset.add_sum_erase F.tree.edgeFinset inst.cost hsa_in
      have h2 := Finset.add_sum_erase (F.tree.edgeFinset.erase s(s, a)) inst.cost hsb_in
      have htri' : inst.cost s(a, b) ≤ inst.cost s(s, a) + inst.cost s(s, b) := by
        simpa [Sym2.eq_swap (a := a) (b := s)] using htri a s b
      linarith
    have hF'_cost : F'.cost = inst.fullCompCost K :=
      le_antisymm (hF'_le.trans (le_of_eq hF_cost)) (inst.fullCompCost_le F')
    have hle_card := hF_min F' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF'_cost⟩)
    have hlt_card : F'.verts.card < F.verts.card := Finset.card_erase_lt_of_mem hsV
    omega

/-- Follow a child-selection function `step` downwards until hitting a terminal. -/
private def followToTerm (inst : SteinerInstance V) {K : Finset inst.Terminal}
    (F : inst.FullComponent K) (r : inst.Terminal)
    (step : ↥(F.verts : Set V) → ↥(F.verts : Set V)) :
    ℕ → ↥(F.verts : Set V) → inst.Terminal
  | 0, v => if h : v.1 ∈ inst.terminals then ⟨v.1, h⟩ else r
  | fuel + 1, v =>
    if h : v.1 ∈ inst.terminals then ⟨v.1, h⟩ else followToTerm inst F r step fuel (step v)

/-- **Karpinski–Zelikovsky tree construction (`main.tex:2069-2070`)**: for any full component `F`
spanning `K` (`2 ≤ |K|`) whose Steiner vertices all have degree `≥ 3`, there exists a loss forest
`L` of `F` with `inst.subgraphCost L ≤ F.cost / 2`. -/
private theorem exists_lossForest_le_half_of_deg_ge_three (inst : SteinerInstance V)
    {K : Finset inst.Terminal} (hK2 : 2 ≤ K.card) (F : inst.FullComponent K)
    (hdeg : ∀ s ∈ F.verts, s ∉ inst.terminals →
      3 ≤ ({u : V | F.tree.Adj s u} : Set V).ncard) :
    ∃ L : SimpleGraph V, inst.IsLossForest K F L ∧ inst.subgraphCost L ≤ F.cost / 2 := by
  classical
  obtain ⟨r, hrK⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
  have hrV : r.1 ∈ F.verts :=
    F.liftTermSet_subset_verts ((inst.mem_liftTermSet K r.1).mpr ⟨r.2, hrK⟩)
  let TF : SimpleGraph (F.verts : Set V) := F.tree.induce (F.verts : Set V)
  let r' : (F.verts : Set V) := ⟨r.1, hrV⟩
  let pathTo (v : (F.verts : Set V)) : TF.Path r' v := (F.isTree.connected r' v).some.toPath
  let depth (v : (F.verts : Set V)) : ℕ := (pathTo v).1.length
  have hpath_eq : ∀ {v : (F.verts : Set V)} (q : TF.Path r' v), q = pathTo v :=
    fun q => (F.isTree.isAcyclic.subsingleton_path r' _).elim q (pathTo _)
  -- Adjacent vertices in tree `TF` differ in `depth` by exactly `1`.
  have hdepth_adj : ∀ {x y : (F.verts : Set V)}, TF.Adj x y →
      depth y = depth x + 1 ∨ depth x = depth y + 1 := by
    intro x y hxy
    by_cases hy : y ∈ (pathTo x).1.support
    · right
      let p1 := (pathTo x).1.takeUntil y hy
      have hp1 : p1.IsPath := (pathTo x).2.takeUntil hy
      have hp1_eq : (⟨p1, hp1⟩ : TF.Path r' y) = pathTo y := hpath_eq ⟨p1, hp1⟩
      let p2 := (pathTo x).1.dropUntil y hy
      have hp2 : p2.IsPath := (pathTo x).2.dropUntil hy
      have hedge : (SimpleGraph.Walk.cons (TF.adj_symm hxy) SimpleGraph.Walk.nil).IsPath :=
        SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [(TF.ne_of_adj hxy).symm])
      have hp2_eq := congrArg (fun p => p.1.length)
        ((F.isTree.isAcyclic.subsingleton_path y x).elim ⟨p2, hp2⟩ ⟨_, hedge⟩)
      have hsum : p1.length + p2.length = (pathTo x).1.length := by
        rw [← SimpleGraph.Walk.length_append, (pathTo x).1.take_spec hy]
      have hd1 : p1.length = depth y := congrArg (fun p => p.1.length) hp1_eq
      simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hp2_eq
      dsimp only [depth] at hd1 ⊢; omega
    · left
      let q : TF.Walk r' y :=
        (pathTo x).1.append (SimpleGraph.Walk.cons hxy SimpleGraph.Walk.nil)
      have hq_path : q.IsPath := by
        refine SimpleGraph.Walk.IsPath.mk' ?_
        have hsupp : q.support = (pathTo x).1.support ++ [y] := by
          dsimp only [q]
          rw [SimpleGraph.Walk.support_append]
          simp
        rw [hsupp, List.nodup_append]
        exact ⟨(pathTo x).2.support_nodup, List.nodup_singleton y, fun a ha b hb => by
          simp only [List.mem_singleton] at hb; subst hb; exact fun h => hy (h ▸ ha)⟩
      have hq_eq : (⟨q, hq_path⟩ : TF.Path r' y) = pathTo y := hpath_eq ⟨q, hq_path⟩
      have hlen := congrArg (fun p => p.1.length) hq_eq
      dsimp only [depth, q] at hlen ⊢
      simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.length_nil] at hlen
      omega
  -- Every vertex `v` has at most ONE neighbor of smaller `depth` (`depth p + 1 = depth v`).
  have hparent_uniq : ∀ {v p₁ p₂ : (F.verts : Set V)},
      TF.Adj v p₁ → TF.Adj v p₂ → depth p₁ + 1 = depth v → depth p₂ + 1 = depth v → p₁ = p₂ := by
    intro v p₁ p₂ h1 h2 hd1 hd2
    have hmk : ∀ {p : (F.verts : Set V)} (hvp : TF.Adj v p), depth p + 1 = depth v →
        ∃ q : TF.Path v r', q.1 = SimpleGraph.Walk.cons hvp (pathTo p).1.reverse := by
      intro p hvp hdp
      have hv_not : v ∉ (pathTo p).1.support := fun hv_in => by
        let p_sub := (pathTo p).1.takeUntil v hv_in
        have hp_sub : p_sub.IsPath := (pathTo p).2.takeUntil hv_in
        have heq : p_sub.length = (pathTo v).1.length :=
          congrArg (fun q => q.1.length) (hpath_eq ⟨p_sub, hp_sub⟩)
        have hle : p_sub.length ≤ (pathTo p).1.length := by
          have hts := congrArg SimpleGraph.Walk.length ((pathTo p).1.take_spec hv_in)
          rw [SimpleGraph.Walk.length_append] at hts
          change p_sub.length + _ = (pathTo p).1.length at hts
          omega
        dsimp only [depth] at hdp; omega
      have hpath : (SimpleGraph.Walk.cons hvp (pathTo p).1.reverse).IsPath :=
        SimpleGraph.Walk.IsPath.cons (pathTo p).2.reverse
          (by rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse])
      exact ⟨⟨_, hpath⟩, rfl⟩
    obtain ⟨q₁, hq₁⟩ := hmk h1 hd1
    obtain ⟨q₂, hq₂⟩ := hmk h2 hd2
    have heq := congrArg Subtype.val ((F.isTree.isAcyclic.subsingleton_path v r').elim q₁ q₂)
    rw [hq₁, hq₂] at heq
    cases heq; rfl
  have hdepth_lt : ∀ v : (F.verts : Set V), depth v < F.verts.card := fun v => by
    have hnd := (pathTo v).2.support_nodup
    have hle : (pathTo v).1.support.length ≤ Fintype.card (F.verts : Set V) :=
      List.Nodup.length_le_card hnd
    rw [SimpleGraph.Walk.length_support, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
      Set.ncard_coe_finset] at hle
    dsimp only [depth]; omega
  let steiner : Finset (F.verts : Set V) :=
    Finset.univ.filter fun v : (F.verts : Set V) => v.1 ∉ inst.terminals
  let children (s : (F.verts : Set V)) : Finset (F.verts : Set V) :=
    Finset.univ.filter fun w : (F.verts : Set V) => TF.Adj s w ∧ depth w = depth s + 1
  have hchildren_ge2 : ∀ s ∈ steiner, 2 ≤ (children s).card := by
    intro s hs
    have hs_nt : s.1 ∉ inst.terminals := (Finset.mem_filter.mp hs).2
    have hdeg3 : 3 ≤ (Finset.univ.filter fun u : V => F.tree.Adj s.1 u).card := by
      have hset : ({u : V | F.tree.Adj s.1 u} : Set V) =
          ((Finset.univ.filter fun u : V => F.tree.Adj s.1 u : Finset V) : Set V) := by
        ext u; simp
      have hnc := hdeg s.1 s.2 hs_nt
      rwa [hset, Set.ncard_coe_finset] at hnc
    let allN : Finset (F.verts : Set V) := Finset.univ.filter fun w => TF.Adj s w
    have hallN_card : allN.card = (Finset.univ.filter fun u : V => F.tree.Adj s.1 u).card := by
      refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
      · intro w hw; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro u hu
        have hadj := (Finset.mem_filter.mp hu).2
        exact ⟨⟨u, (F.tree_supported s.1 u hadj).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
    let pars : Finset (F.verts : Set V) :=
      Finset.univ.filter fun w => TF.Adj s w ∧ depth w + 1 = depth s
    have hpars_le1 : pars.card ≤ 1 := Finset.card_le_one.mpr fun p₁ h₁ p₂ h₂ => by
      have hp1 := (Finset.mem_filter.mp h₁).2
      have hp2 := (Finset.mem_filter.mp h₂).2
      exact hparent_uniq hp1.1 hp2.1 hp1.2 hp2.2
    have hsub : allN ⊆ children s ∪ pars := by
      intro w hw
      have hadj := (Finset.mem_filter.mp hw).2
      rw [Finset.mem_union]
      rcases hdepth_adj hadj with h1 | h2
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, h1⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, h2.symm⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  -- Choose a cheapest child `bestChild s ∈ children s` for every Steiner vertex `s ∈ steiner`.
  let bestChild (s : (F.verts : Set V)) : (F.verts : Set V) :=
    if h : s ∈ steiner then
      Classical.choose (Finset.exists_min_image (children s)
        (fun w => inst.cost s(s.1, w.1)) (Finset.card_pos.mp (by have := hchildren_ge2 s h; omega)))
    else s
  have hbest_spec : ∀ s ∈ steiner,
      bestChild s ∈ children s ∧
        ∀ w ∈ children s, inst.cost s(s.1, (bestChild s).1) ≤ inst.cost s(s.1, w.1) := by
    intro s hs
    have hspec := Classical.choose_spec (Finset.exists_min_image (children s)
      (fun w => inst.cost s(s.1, w.1)) (Finset.card_pos.mp (by have := hchildren_ge2 s hs; omega)))
    simpa only [bestChild, hs, ↓reduceDIte] using hspec
  let lossEdgeSet : Finset (Sym2 V) := steiner.image fun s => s(s.1, (bestChild s).1)
  let L : SimpleGraph V := SimpleGraph.fromEdgeSet (lossEdgeSet : Set (Sym2 V))
  have hL_le : L ≤ F.tree := by
    intro u v huv
    rw [SimpleGraph.fromEdgeSet_adj] at huv
    obtain ⟨s, hs, hEq⟩ := Finset.mem_image.mp huv.1
    have hadj : F.tree.Adj s.1 (bestChild s).1 := (Finset.mem_filter.mp (hbest_spec s hs).1).2.1
    rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj
    · exact F.tree.adj_symm hadj
  -- Define `φ : F.verts → inst.Terminal` following `s ↦ bestChild s` down to a leaf terminal!
  have htermOf_spec : ∀ (fuel : ℕ) (v : (F.verts : Set V)),
      F.verts.card - depth v ≤ fuel →
      followToTerm inst F r bestChild fuel v ∈ K ∧
        L.Reachable v.1 (followToTerm inst F r bestChild fuel v).1 ∧
        ∀ fuel', F.verts.card - depth v ≤ fuel' →
          followToTerm inst F r bestChild fuel v = followToTerm inst F r bestChild fuel' v := by
    intro fuel
    induction fuel with
    | zero =>
      intro v hfv
      have := hdepth_lt v; omega
    | succ k ih =>
      intro v hfv
      by_cases hvt : v.1 ∈ inst.terminals
      · have hvK : (⟨v.1, hvt⟩ : inst.Terminal) ∈ K :=
          ((inst.mem_liftTermSet K v.1).mp (F.verts_inter_terminals ▸
            Finset.mem_inter.mpr ⟨v.2, hvt⟩)).2
        have heq_f : ∀ m, followToTerm inst F r bestChild m v = ⟨v.1, hvt⟩ := fun m => by
          cases m <;> simp only [followToTerm, hvt, ↓reduceDIte]
        rw [heq_f (k + 1)]
        exact ⟨hvK, SimpleGraph.Reachable.refl v.1, fun m _ => (heq_f m).symm⟩
      · have hvs : v ∈ steiner := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvt⟩
        have hbc := (Finset.mem_filter.mp (hbest_spec v hvs).1).2
        have hdepth_bc : depth (bestChild v) = depth v + 1 := hbc.2
        have hlt_v := hdepth_lt v
        have hfk : F.verts.card - depth (bestChild v) ≤ k := by omega
        obtain ⟨hK_bc, hreach_bc, huniq_bc⟩ := ih (bestChild v) hfk
        have hadj_L : L.Adj v.1 (bestChild v).1 := by
          rw [SimpleGraph.fromEdgeSet_adj]
          exact ⟨Finset.mem_image.mpr ⟨v, hvs, rfl⟩, F.tree.ne_of_adj hbc.1⟩
        have hstep_eq : followToTerm inst F r bestChild (k + 1) v =
            followToTerm inst F r bestChild k (bestChild v) := by
          simp only [followToTerm, hvt, ↓reduceDIte]
        rw [hstep_eq]
        refine ⟨hK_bc, hadj_L.reachable.trans hreach_bc, fun m hm => ?_⟩
        cases m with
        | zero => omega
        | succ m' =>
          simp only [followToTerm, hvt, ↓reduceDIte]
          exact huniq_bc m' (by omega)
  let φ : ↥(F.verts : Set V) → inst.Terminal := fun v =>
    followToTerm inst F r bestChild F.verts.card v
  have hφ_term : ∀ (t : inst.Terminal) (htV : t.1 ∈ F.verts), φ ⟨t.1, htV⟩ = t := fun t htV => by
    dsimp only [φ]
    cases F.verts.card <;> simp only [followToTerm, t.2, ↓reduceDIte]
  have hφ_step : ∀ s ∈ steiner, φ s = φ (bestChild s) := fun s hs => by
    have hs_nt : s.1 ∉ inst.terminals := (Finset.mem_filter.mp hs).2
    have hpos : 0 < F.verts.card := Finset.card_pos.mpr ⟨s.1, s.2⟩
    have hbc := (Finset.mem_filter.mp (hbest_spec s hs).1).2
    have hlt_s := hdepth_lt s
    dsimp only [φ]
    obtain ⟨m, hm⟩ : ∃ m, F.verts.card = m + 1 := ⟨F.verts.card - 1, by omega⟩
    conv_lhs => rw [hm]
    simp only [followToTerm, hs_nt, ↓reduceDIte]
    exact (htermOf_spec m (bestChild s) (by omega)).2.2 F.verts.card (by omega)
  have hφ_inv : ∀ u v : V, L.Reachable u v → ∀ (hu : u ∈ F.verts) (hv : v ∈ F.verts),
      φ ⟨u, hu⟩ = φ ⟨v, hv⟩ := by
    intro u v ⟨w⟩
    induction w with
    | nil => intro hu hv; rfl
    | @cons a b c hab _ ih =>
      intro ha hc
      have hb : b ∈ F.verts := (F.tree_supported a b (hL_le hab)).2
      have hstep : φ ⟨a, ha⟩ = φ ⟨b, hb⟩ := by
        rw [SimpleGraph.fromEdgeSet_adj] at hab
        obtain ⟨s, hs, hEq⟩ := Finset.mem_image.mp hab.1
        rcases Sym2.eq_iff.mp hEq with ⟨hsa, hsb⟩ | ⟨hsb, hsa⟩
        · have hs_eq : s = ⟨a, ha⟩ := Subtype.ext hsa
          have hbc_eq : bestChild s = ⟨b, hb⟩ := Subtype.ext hsb
          rw [← hs_eq, ← hbc_eq]; exact hφ_step s hs
        · have hs_eq : s = ⟨b, hb⟩ := Subtype.ext hsb
          have hbc_eq : bestChild s = ⟨a, ha⟩ := Subtype.ext hsa
          rw [← hs_eq, ← hbc_eq]; exact (hφ_step s hs).symm
      exact hstep.trans (ih hb hc)
  -- Cost bound: `2 * subgraphCost L ≤ F.cost`!
  let childEdges (s : (F.verts : Set V)) : Finset (Sym2 V) :=
    (children s).image fun w => s(s.1, w.1)
  have hdisj_ce : (steiner : Set (F.verts : Set V)).PairwiseDisjoint childEdges := by
    intro s₁ h₁ s₂ h₂ hne
    change Disjoint (childEdges s₁) (childEdges s₂)
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp he1
    obtain ⟨w₂, hw₂, hEq⟩ := Finset.mem_image.mp he2
    have hd1 := (Finset.mem_filter.mp hw₁).2.2
    have hd2 := (Finset.mem_filter.mp hw₂).2.2
    rcases Sym2.eq_iff.mp hEq with ⟨hs, _⟩ | ⟨h12, h21⟩
    · exact hne (Subtype.ext hs.symm)
    · have hs1 : s₁ = w₂ := Subtype.ext h21.symm
      have hs2 : s₂ = w₁ := Subtype.ext h12
      rw [hs1] at hd1; rw [hs2] at hd2; omega
  have hce_sub : steiner.biUnion childEdges ⊆ F.tree.edgeFinset := by
    intro e he
    obtain ⟨s, _, he'⟩ := Finset.mem_biUnion.mp he
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he'
    exact SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp hw).2.1
  have hcost_le : 2 * inst.subgraphCost L ≤ F.cost := by
    rw [inst.subgraphCost_eq_sum, SteinerInstance.FullComponent.cost_eq_subgraphCost,
      inst.subgraphCost_eq_sum]
    have hL_sub_set : L.edgeFinset ⊆ lossEdgeSet := fun e he => by
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ a b => rw [SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj] at he; exact he.1
    have h1 : ∑ e ∈ L.edgeFinset, inst.cost e ≤ ∑ s ∈ steiner, inst.cost s(s.1, (bestChild s).1) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hL_sub_set fun e _ _ => inst.cost_nonneg e).trans
        (Finset.sum_image_le_of_nonneg fun s _ => inst.cost_nonneg _)
    have h2 : 2 * ∑ s ∈ steiner, inst.cost s(s.1, (bestChild s).1) ≤
        ∑ s ∈ steiner, ∑ e ∈ childEdges s, inst.cost e := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s hs => ?_
      have hinj : Set.InjOn (fun w : (F.verts : Set V) => s(s.1, w.1)) (children s : Set _) := by
        intro w₁ h₁ w₂ h₂ hEq
        have hadj₁ := (Finset.mem_filter.mp h₁).2.1
        rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨_, h⟩
        · exact Subtype.ext h
        · exact absurd h.symm (F.tree.ne_of_adj hadj₁)
      rw [Finset.sum_image hinj]
      have hge2 : (2 : ℝ) ≤ ((children s).card : ℝ) := by exact_mod_cast hchildren_ge2 s hs
      calc 2 * inst.cost s(s.1, (bestChild s).1)
          ≤ ((children s).card : ℝ) * inst.cost s(s.1, (bestChild s).1) :=
            mul_le_mul_of_nonneg_right hge2 (inst.cost_nonneg _)
        _ = ∑ _w ∈ children s, inst.cost s(s.1, (bestChild s).1) := by simp
        _ ≤ ∑ w ∈ children s, inst.cost s(s.1, w.1) :=
            Finset.sum_le_sum fun w hw => (hbest_spec s hs).2 w hw
    have h3 : ∑ s ∈ steiner, ∑ e ∈ childEdges s, inst.cost e ≤
        ∑ e ∈ F.tree.edgeFinset, inst.cost e := by
      rw [← Finset.sum_biUnion hdisj_ce]
      exact Finset.sum_le_sum_of_subset_of_nonneg hce_sub fun e _ _ => inst.cost_nonneg e
    linarith
  refine ⟨L, ⟨hL_le, fun v hv => ?_, fun t₁ ht₁ t₂ ht₂ hreach => ?_⟩, by linarith⟩
  · have hsp := htermOf_spec F.verts.card ⟨v, hv⟩ (Nat.sub_le _ _)
    exact ⟨φ ⟨v, hv⟩, hsp.1, hsp.2.1⟩
  · have ht₁V : t₁.1 ∈ F.verts :=
      F.liftTermSet_subset_verts ((inst.mem_liftTermSet K t₁.1).mpr ⟨t₁.2, ht₁⟩)
    have ht₂V : t₂.1 ∈ F.verts :=
      F.liftTermSet_subset_verts ((inst.mem_liftTermSet K t₂.1).mpr ⟨t₂.2, ht₂⟩)
    rw [← hφ_term t₁ ht₁V, ← hφ_term t₂ ht₂V]
    exact hφ_inv t₁.1 t₂.1 hreach ht₁V ht₂V

/-- **Karpinski–Zelikovsky loss bound & attainment (`main.tex:2060-2070`)**: on any complete metric
instance, every hyperedge `K ∈ inst.hyperedges` admits a minimum-cost full component `F` and a loss
forest `L` attaining `inst.fullCompLoss K` with `inst.subgraphCost L ≤ inst.fullCompCost K / 2`. -/
theorem exists_min_lossForest (inst : SteinerInstance V) (hmet : inst.IsMetric)
    {K : Finset inst.Terminal} (hK : K ∈ inst.hyperedges) :
    ∃ (F : inst.FullComponent K) (L : SimpleGraph V),
      F.cost = inst.fullCompCost K ∧
      inst.IsLossForest K F L ∧
      inst.subgraphCost L = inst.fullCompLoss K ∧
      inst.subgraphCost L ≤ inst.fullCompCost K / 2 := by
  classical
  have hK_ne : K.Nonempty := (SteinerInstance.mem_hyperedges.mp hK).1
  have hex_half : ∃ (F : inst.FullComponent K) (L : SimpleGraph V),
      F.cost = inst.fullCompCost K ∧ inst.IsLossForest K F L ∧
        inst.subgraphCost L ≤ inst.fullCompCost K / 2 := by
    by_cases hK2 : 2 ≤ K.card
    · obtain ⟨F, hF_cost, hdeg⟩ := exists_deg_ge_three_min_fullComponent inst hmet hK hK2
      obtain ⟨L, hL_lf, hL_half⟩ := exists_lossForest_le_half_of_deg_ge_three inst hK2 F hdeg
      exact ⟨F, L, hF_cost, hL_lf, hF_cost ▸ hL_half⟩
    · have hK1 : K.card = 1 := by have := Finset.one_le_card.mpr hK_ne; omega
      obtain ⟨t, rfl⟩ := Finset.card_eq_one.mp hK1
      let F := inst.singletonFullComponent t
      have hF0 : F.cost = 0 := inst.singletonFullComponent_cost t
      have hC0 : inst.fullCompCost {t} = 0 :=
        le_antisymm (hF0 ▸ inst.fullCompCost_le F) (inst.fullCompCost_nonneg _)
      have hL_lf : inst.IsLossForest {t} F F.tree := by
        refine ⟨le_rfl, fun v hv => ?_, fun t₁ ht₁ t₂ ht₂ _ => ?_⟩
        · have htV : t.1 ∈ F.verts :=
            F.liftTermSet_subset_verts
              ((inst.mem_liftTermSet {t} t.1).mpr ⟨t.2, Finset.mem_singleton_self t⟩)
          obtain ⟨p⟩ := F.isTree.connected ⟨v, hv⟩ ⟨t.1, htV⟩
          exact ⟨t, Finset.mem_singleton_self t,
            ⟨p.map (SimpleGraph.Embedding.induce (F.verts : Set V)).toHom⟩⟩
        · rw [Finset.mem_singleton.mp ht₁, Finset.mem_singleton.mp ht₂]
      refine ⟨F, F.tree, hF0.trans hC0.symm, hL_lf, ?_⟩
      rw [← SteinerInstance.FullComponent.cost_eq_subgraphCost, hF0, hC0]; norm_num
  let S : Set ℝ := {w : ℝ | ∃ (F : inst.FullComponent K) (L : SimpleGraph V),
    F.cost = inst.fullCompCost K ∧ inst.IsLossForest K F L ∧ inst.subgraphCost L = w}
  have hS_ne : S.Nonempty := by
    obtain ⟨F, L, hFc, hLf, _⟩ := hex_half; exact ⟨inst.subgraphCost L, F, L, hFc, hLf, rfl⟩
  have hS_fin : S.Finite := by
    have : S ⊆ Set.range (fun L : SimpleGraph V => inst.subgraphCost L) := by
      rintro _ ⟨_, L, _, _, rfl⟩; exact ⟨L, rfl⟩
    exact (Set.finite_range _).subset this
  obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := hS_fin.exists_minimalFor id _ hS_ne
  have hleast : IsLeast S w₀ := ⟨hw₀_mem, fun w hw =>
    le_of_not_gt fun hlt => not_lt_of_ge (hw₀_min hw (le_of_lt hlt)) hlt⟩
  have hEq : w₀ = inst.fullCompLoss K := hleast.csInf_eq.symm
  obtain ⟨F₀, L₀, hF₀c, hL₀f, hL₀w⟩ := hw₀_mem
  obtain ⟨F₁, L₁, hF₁c, hL₁f, hL₁_half⟩ := hex_half
  have hle_half : inst.subgraphCost L₀ ≤ inst.fullCompCost K / 2 :=
    (hL₀w ▸ hleast.2 ⟨F₁, L₁, hF₁c, hL₁f, rfl⟩).trans hL₁_half
  exact ⟨F₀, L₀, hF₀c, hL₀f, hL₀w.trans hEq, hle_half⟩

/-- **Karpinski–Zelikovsky Lemma (`main.tex:2069-2070`)**: on any complete metric Steiner tree
instance, $\mathrm{loss}(K) \le C_K / 2$ for every hyperedge $K \in \mathcal{K}$. -/
theorem fullCompLoss_le_half_cost (inst : SteinerInstance V) (hmet : inst.IsMetric)
    {K : Finset inst.Terminal} (hK : K ∈ inst.hyperedges) :
    inst.fullCompLoss K ≤ inst.fullCompCost K / 2 := by
  obtain ⟨_, _, _, _, hEq, hle⟩ := exists_min_lossForest inst hmet hK
  exact hEq ▸ hle

theorem fullCompLoss_nonneg (inst : SteinerInstance V) (hmet : inst.IsMetric)
    {K : Finset inst.Terminal} (hK : K ∈ inst.hyperedges) :
    0 ≤ inst.fullCompLoss K := by
  obtain ⟨_, L, _, _, hEq, _⟩ := exists_min_lossForest inst hmet hK
  exact hEq ▸ inst.subgraphCost_nonneg L

end KarpinskiZelikovsky

end Papers.arxiv_0910_0281
