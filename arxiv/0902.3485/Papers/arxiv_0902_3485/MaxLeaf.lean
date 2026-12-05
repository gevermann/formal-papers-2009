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

public import Papers.arxiv_0902_3485.KleitmanWest
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Tactic.Linarith

/-!
# Degree-`≥ 3` Maximum-Leaf Spanning Tree Lower Bound (Lemma 3)

This module proves **Lemma 3** (`\label{lemma:maxleaf}`, `main.tex:594-663`) from Section 4 of
Arthur, Motwani, Sharma, and Xu, *"Pricing strategies for viral marketing on Social Networks"*
(`arXiv:0902.3485`), using **Fact 1** (`kleitman_west_min_deg_three`) from `KleitmanWest.lean`.

## Main results

* `Papers.arxiv_0902_3485.maxLeafNum_ge_deg3_div_eight_add_one`: for every finite connected
  graph `G` on `|V| ≥ 2` vertices with `n₃ = (deg3Vertices G).card` vertices of degree at least
  `3`, `n₃ + 8 ≤ 8 * maxLeafNum G` (i.e., `maxLeafNum G ≥ n₃ / 8 + 1`).
-/

public section

namespace Papers.arxiv_0902_3485

open SimpleGraph

universe u

section DegreeThreeBound

/-- Helper transporting the inductive hypothesis on `Fin m` to any finite type `W` via
`Fintype.equivFin`. -/
private lemma deg3_bound_of_iso_fin {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 2 ≤ Fintype.card W)
    (k : ℕ) (hn₂ : (Finset.univ.filter fun a : W ↦ G.degree a = 2).card = k)
    (ih : ∀ {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      H.Connected → 2 ≤ m → (Finset.univ.filter fun v : Fin m ↦ H.degree v = 2).card = k →
      (deg3Vertices H).card + 8 ≤ 8 * maxLeafNum H) :
    (deg3Vertices G).card + 8 ≤ 8 * maxLeafNum G := by
  classical
  let e := Fintype.equivFin W
  let G' : SimpleGraph (Fin (Fintype.card W)) := G.comap e.symm
  let hIso : G ≃g G' := { toEquiv := e, map_rel_iff' := by intro a b; simp [G'] }
  have hG'_conn : G'.Connected := by
    have : Nonempty (Fin (Fintype.card W)) := ⟨e hconn.nonempty.some⟩
    refine ⟨fun i j ↦ ?_⟩
    obtain ⟨p⟩ := hconn (e.symm i) (e.symm j)
    simpa [hIso] using (p.map hIso.toHom).reachable
  have hdeg' : ∀ i, G'.degree i = G.degree (e.symm i) := fun i ↦ by
    have h : G'.degree (hIso (e.symm i)) = G.degree (e.symm i) := hIso.degree_eq (e.symm i)
    have hi : hIso (e.symm i) = i := e.apply_symm_apply i
    rwa [hi] at h
  have hbij : ∀ (S' : Finset (Fin (Fintype.card W))) (S : Finset W),
      (∀ i, i ∈ S' ↔ e.symm i ∈ S) → S'.card = S.card := fun S' S h ↦
    Finset.card_bij (fun i _ ↦ e.symm i) (fun i hi ↦ (h i).mp hi)
      (fun _ _ _ _ eq ↦ e.symm.injective eq)
      (fun a ha ↦ ⟨e a, (h (e a)).mpr (by simpa using ha), e.symm_apply_apply a⟩)
  have hres := ih G' hG'_conn hcard ((hbij _ _ fun i ↦ by simp [hdeg']).trans hn₂)
  rwa [hbij (deg3Vertices G') (deg3Vertices G) fun i ↦ by simp [mem_deg3Vertices, hdeg'],
    ← maxLeafNum_eq_of_iso hIso] at hres

/-- Base case (`n₂ = 0`) of Lemma 3 (`main.tex:605-620`): replace every degree-`1` vertex by a
copy of `K₄`, apply Fact 1 (`kleitman_west_min_deg_three`), and contract each `K₄` back. -/
private lemma deg3_bound_of_no_deg2 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ n) (hno2 : ∀ v : Fin n, G.degree v ≠ 2) :
    (deg3Vertices G).card + 8 ≤ 8 * maxLeafNum G := by
  classical
  let S₁ : Finset (Fin n) := Finset.univ.filter fun v ↦ G.degree v = 1
  let S₃ : Finset (Fin n) := deg3Vertices G
  have hnt : Nontrivial (Fin n) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  have hdeg_pos : ∀ v : Fin n, 1 ≤ G.degree v := fun v ↦
    Nat.succ_le_of_lt
      (lt_of_lt_of_le hconn.preconnected.minDegree_pos_of_nontrivial (G.minDegree_le_degree v))
  have hpart : S₁.card + S₃.card = n := by
    have hdisj : Disjoint S₁ S₃ := Finset.disjoint_left.mpr fun v h1 h3 ↦ by
      simp only [S₁, S₃, mem_deg3Vertices, Finset.mem_filter] at h1 h3; omega
    have hunion : S₁ ∪ S₃ = Finset.univ := by
      ext v; simp only [Finset.mem_union, S₁, S₃, mem_deg3Vertices, Finset.mem_filter,
        Finset.mem_univ, true_and, iff_true]
      have := hdeg_pos v; have := hno2 v; omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  by_cases heasy : S₃.card + 8 ≤ 8 * S₁.card
  · obtain ⟨T, hle, hTree⟩ := hconn.exists_isTree_le
    have hsub : S₁ ⊆ leaves T := fun v hv ↦ by
      rw [mem_leaves]
      have h1 : G.degree v = 1 := (Finset.mem_filter.mp hv).2
      have hle_deg : T.degree v ≤ G.degree v := SimpleGraph.degree_le_of_le hle
      have hpos : 1 ≤ T.degree v := Nat.succ_le_of_lt
        (lt_of_lt_of_le hTree.preconnected.minDegree_pos_of_nontrivial (T.minDegree_le_degree v))
      omega
    have hM : S₁.card ≤ maxLeafNum G :=
      (Finset.card_le_card hsub).trans (leaves_card_le_maxLeafNum ⟨hle, hTree⟩)
    change S₃.card + 8 ≤ 8 * maxLeafNum G; omega
  push Not at heasy
  have hS3_pos : 1 ≤ S₃.card := by omega
  have hS1_no_adj : ∀ u ∈ S₁, ∀ w ∈ S₁, ¬G.Adj u w := by
    intro u hu w hw huw
    have hpair_proper : ({u, w} : Finset (Fin n)) ≠ Finset.univ := by
      intro heq
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hS3_pos
      have hz' : z ∈ ({u, w} : Finset (Fin n)) := heq.symm ▸ Finset.mem_univ z
      have hdz : 3 ≤ G.degree z := (Finset.mem_filter.mp hz).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
      rcases hz' with rfl | rfl
      · have := (Finset.mem_filter.mp hu).2; omega
      · have := (Finset.mem_filter.mp hw).2; omega
    obtain ⟨e, heG, x, hx, y, hy, heq⟩ :=
      SimpleGraph.exists_isOutgoingEdge hconn ⟨u, by simp⟩ hpair_proper
    have hxy : G.Adj x y := G.mem_edgeSet.mp (heq ▸ heG)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl
    · obtain ⟨_, _, huniq⟩ :=
        SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp (Finset.mem_filter.mp hu).2
      exact hy (Or.inr ((huniq y hxy).trans (huniq w huw).symm))
    · obtain ⟨_, _, huniq⟩ :=
        SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp (Finset.mem_filter.mp hw).2
      exact hy (Or.inl ((huniq y hxy).trans (huniq u huw.symm).symm))
  have hex_nbr : ∀ u : {x : Fin n // x ∈ S₁}, ∃ a : {x : Fin n // x ∈ S₃}, G.Adj u.1 a.1 := by
    intro u
    obtain ⟨a, hua, -⟩ :=
      SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp (Finset.mem_filter.mp u.2).2
    have haS3 : a ∈ S₃ := by
      have ha1 : a ∉ S₁ := fun ha1 ↦ hS1_no_adj u.1 u.2 a ha1 hua
      have hpos := hdeg_pos a; have h2 := hno2 a
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at ha1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, by omega⟩
    exact ⟨⟨a, haS3⟩, hua⟩
  -- Build the `K₄`-blown-up graph `G'` on `W := {x // x ∈ S₃} ⊕ ({x // x ∈ S₁} × Fin 4)`.
  let W := {x : Fin n // x ∈ S₃} ⊕ ({x : Fin n // x ∈ S₁} × Fin 4)
  let G' : SimpleGraph W :=
    { Adj := fun p q ↦ match p, q with
        | Sum.inl a, Sum.inl b => G.Adj a.1 b.1
        | Sum.inl a, Sum.inr (u, i) => i = 0 ∧ G.Adj a.1 u.1
        | Sum.inr (u, i), Sum.inl a => i = 0 ∧ G.Adj u.1 a.1
        | Sum.inr (u, i), Sum.inr (w, j) => u = w ∧ i ≠ j
      symm := ⟨by
        rintro (a | ⟨u, i⟩) (b | ⟨w, j⟩) h
        · exact h.symm
        · exact ⟨h.1, h.2.symm⟩
        · exact ⟨h.1, h.2.symm⟩
        · exact ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨by
        rintro (a | ⟨u, i⟩) h
        · exact G.loopless.irrefl a.1 h
        · exact h.2 rfl⟩ }
  have hG'_conn : G'.Connected := by
    have hS3_reach : ∀ a b : {x : Fin n // x ∈ S₃}, G'.Reachable (Sum.inl a) (Sum.inl b) := by
      intro a b
      obtain ⟨p, hp⟩ := hconn.exists_isPath a.1 b.1
      have hinner : ∀ x ∈ p.support, x ∈ S₃ := by
        intro x hx
        by_cases hxa : x = a.1
        · exact hxa ▸ a.2
        by_cases hxb : x = b.1
        · exact hxb ▸ b.2
        have hdeg2 : 2 ≤ G.degree x := by
          let q₁ := p.takeUntil x hx
          let q₂ := p.dropUntil x hx
          have hqeq : q₁.append q₂ = p := p.take_spec hx
          have hq₁_ne : ¬q₁.Nil := fun hn ↦ hxa (Walk.Nil.eq hn).symm
          have hq₂_ne : ¬q₂.Nil := fun hn ↦ hxb (Walk.Nil.eq hn)
          have hadj1 : G.Adj x q₁.penultimate := (q₁.adj_penultimate hq₁_ne).symm
          have hadj2 : G.Adj x q₂.snd := q₂.adj_snd hq₂_ne
          have hne_nb : q₁.penultimate ≠ q₂.snd := by
            intro heq
            have hnodup := hp.support_nodup
            rw [← hqeq, Walk.support_append] at hnodup
            have hmem1 : q₁.penultimate ∈ q₁.support := Walk.getVert_mem_support q₁ (q₁.length - 1)
            have hmem2 : q₂.snd ∈ q₂.support.tail := by
              cases hq₂ : q₂ with
              | nil => rw [hq₂] at hq₂_ne; exact (hq₂_ne Walk.Nil.nil).elim
              | cons _ r => simp [Walk.snd]
            exact (List.disjoint_of_nodup_append hnodup hmem1) (heq ▸ hmem2)
          have hsub : ({q₁.penultimate, q₂.snd} : Finset (Fin n)) ⊆ G.neighborFinset x := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rw [SimpleGraph.mem_neighborFinset]
            rcases hz with rfl | rfl <;> assumption
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact (Finset.card_pair hne_nb) ▸ Finset.card_le_card hsub
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, by have := hno2 x; omega⟩
      have hwalk : ∀ {x y : Fin n} (q : G.Walk x y), (∀ z ∈ q.support, z ∈ S₃) →
          ∀ (hx : x ∈ S₃) (hy : y ∈ S₃), G'.Reachable (Sum.inl ⟨x, hx⟩) (Sum.inl ⟨y, hy⟩) := by
        intro x y q
        induction q with
        | nil => intro _ _ _; exact SimpleGraph.Reachable.refl _
        | @cons x y z hxy r ih =>
          intro hq hx hz
          have hy : y ∈ S₃ := hq y (by simp)
          exact (SimpleGraph.Adj.reachable (show G'.Adj (Sum.inl ⟨x, hx⟩) (Sum.inl ⟨y, hy⟩) from
            hxy)).trans (ih (fun w hw ↦ hq w (List.mem_cons_of_mem _ hw)) hy hz)
      exact hwalk p hinner a.2 b.2
    have hto_S3 : ∀ p : W, ∃ a : {x : Fin n // x ∈ S₃}, G'.Reachable p (Sum.inl a) := by
      rintro (a | ⟨u, i⟩)
      · exact ⟨a, SimpleGraph.Reachable.refl _⟩
      · obtain ⟨a, hua⟩ := hex_nbr u
        have h0a : G'.Reachable (Sum.inr (u, 0)) (Sum.inl a) :=
          SimpleGraph.Adj.reachable (show G'.Adj (Sum.inr (u, 0)) (Sum.inl a) from ⟨rfl, hua⟩)
        by_cases hi : i = 0
        · subst hi; exact ⟨a, h0a⟩
        · exact ⟨a, (SimpleGraph.Adj.reachable
            (show G'.Adj (Sum.inr (u, i)) (Sum.inr (u, 0)) from ⟨rfl, hi⟩)).trans h0a⟩
    obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp hS3_pos
    have : Nonempty W := ⟨Sum.inl ⟨a₀, ha₀⟩⟩
    refine ⟨fun p q ↦ ?_⟩
    obtain ⟨a, ha⟩ := hto_S3 p
    obtain ⟨b, hb⟩ := hto_S3 q
    exact ha.trans ((hS3_reach a b).trans hb.symm)
  let emb : Fin n → W := fun x ↦
    if hx : x ∈ S₃ then Sum.inl ⟨x, hx⟩
    else Sum.inr (⟨x, by
      have := hdeg_pos x; have := hno2 x
      simp only [S₃, mem_deg3Vertices] at hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, by omega⟩⟩, 0)
  have hemb_inj : Function.Injective emb := fun x₁ x₂ h ↦ by
    dsimp only [emb] at h
    by_cases h1 : x₁ ∈ S₃ <;> by_cases h2 : x₂ ∈ S₃ <;> simp only [h1, h2, ↓reduceDIte] at h
    · exact congrArg Subtype.val (Sum.inl.inj h)
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inr_ne_inl
    · exact congrArg Subtype.val (congrArg Prod.fst (Sum.inr.inj h))
  have hG'_deg : ∀ p : W, 3 ≤ G'.degree p := by
    rintro (a | ⟨u, i⟩)
    · have ha3 : 3 ≤ G.degree a.1 := (Finset.mem_filter.mp a.2).2
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at ha3 ⊢
      refine ha3.trans (Finset.card_le_card_of_injOn emb (fun x hx ↦ ?_)
        (fun _ _ _ _ h ↦ hemb_inj h))
      have hax : G.Adj a.1 x := (SimpleGraph.mem_neighborFinset G a.1 x).mp hx
      simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset, emb]
      split_ifs with hx3
      · exact hax
      · exact ⟨rfl, hax⟩
    · rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hsub : ((Finset.univ.erase i).image fun j ↦ (Sum.inr (u, j) : W)) ⊆
          G'.neighborFinset (Sum.inr (u, i)) := by
        intro q hq
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
        rw [SimpleGraph.mem_neighborFinset]
        exact ⟨rfl, (Finset.mem_erase.mp hj).1.symm⟩
      have hcard_img : ((Finset.univ.erase i).image fun j ↦ (Sum.inr (u, j) : W)).card = 3 := by
        rw [Finset.card_image_of_injective _ fun j₁ j₂ h ↦ by
            simpa using congrArg Prod.snd (Sum.inr.inj h),
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      exact hcard_img ▸ Finset.card_le_card hsub
  have hKW := kleitman_west_min_deg_three G' hG'_conn hG'_deg
  obtain ⟨T', instT', ⟨hT'le, hT'tree⟩, hT'card⟩ :=
    exists_spanningTree_card_leaves_eq_maxLeafNum hG'_conn
  rw [← hT'card] at hKW
  have hbridge_in_T' : ∀ (u : {x : Fin n // x ∈ S₁}) (a : {x : Fin n // x ∈ S₃}),
      G.Adj u.1 a.1 → T'.Adj (Sum.inl a) (Sum.inr (u, 0)) := by
    intro u a hua
    obtain ⟨p, _⟩ := hT'tree.connected.exists_isPath (Sum.inr (u, 0)) (Sum.inl a)
    let Ku : Finset W := Finset.univ.image fun i : Fin 4 ↦ Sum.inr (u, i)
    obtain ⟨d, -, hdfst, hdsnd⟩ := p.exists_boundary_dart (Ku : Set W)
      (by simp [Ku]) (by simp [Ku])
    have hd_adj : G'.Adj d.fst d.snd := hT'le d.adj
    obtain ⟨i, -, hi_eq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hdfst)
    have hd_snd_not : d.snd ∉ Ku := Finset.mem_coe.not.mp hdsnd
    rw [← hi_eq] at hd_adj
    cases hs : d.snd with
    | inr wj =>
      rcases wj with ⟨w, j⟩; rw [hs] at hd_adj
      have hwu : u = w := hd_adj.1; subst hwu
      exact (hd_snd_not (hs ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)).elim
    | inl b =>
      rw [hs] at hd_adj
      obtain ⟨rfl, hub⟩ := hd_adj
      have hba : b = a := by
        obtain ⟨_, _, huniq⟩ :=
          SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp (Finset.mem_filter.mp u.2).2
        exact Subtype.ext ((huniq b.1 hub).trans (huniq a.1 hua).symm)
      subst hba
      have hadjT' : T'.Adj (Sum.inr (u, 0)) (Sum.inl b) := by
        simpa [← hi_eq, hs] using d.adj
      exact hadjT'.symm
  have hzero_not_leaf : ∀ u : {x : Fin n // x ∈ S₁}, Sum.inr (u, 0) ∉ leaves T' := by
    intro u hmem
    rw [mem_leaves] at hmem
    obtain ⟨a, hua⟩ := hex_nbr u
    have h1 : T'.Adj (Sum.inr (u, 0)) (Sum.inl a) := (hbridge_in_T' u a hua).symm
    obtain ⟨p, hp⟩ := hT'tree.connected.exists_isPath (Sum.inr (u, 0)) (Sum.inr (u, 1))
    cases hp0 : p with
    | @cons _ z _ h0z r =>
      have hz_ne_a : z ≠ Sum.inl a := by
        intro hza; subst hza
        let Ku : Finset W := Finset.univ.image fun i : Fin 4 ↦ Sum.inr (u, i)
        obtain ⟨d, hd, hdfst, hdsnd⟩ := r.exists_boundary_dart (Kuᶜ : Set W)
          (by simp [Ku]) (by simp [Ku])
        have hd_adj : G'.Adj d.fst d.snd := hT'le d.adj
        have hdsnd_Ku : d.snd ∈ Ku := by simpa using hdsnd
        obtain ⟨i, -, hi_eq⟩ := Finset.mem_image.mp hdsnd_Ku
        have hdfst_not : d.fst ∉ Ku := by simpa using hdfst
        rw [← hi_eq] at hd_adj
        cases hf : d.fst with
        | inr wj =>
          rcases wj with ⟨w, j⟩; rw [hf] at hd_adj
          have : w = u := hd_adj.1; subst this
          exact hdfst_not (hf ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
        | inl b =>
          rw [hf] at hd_adj
          obtain ⟨rfl, _⟩ := hd_adj
          have hmem_r : (Sum.inr (u, 0) : W) ∈ r.support :=
            hi_eq ▸ Walk.dart_snd_mem_support_of_mem_darts r hd
          have hnodup := hp.support_nodup
          rw [hp0, Walk.support_cons] at hnodup
          exact (List.nodup_cons.mp hnodup).1 hmem_r
      have hpair : ({(Sum.inl a : W), z} : Finset W) ⊆ T'.neighborFinset (Sum.inr (u, 0)) := by
        intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rw [SimpleGraph.mem_neighborFinset]
        rcases hq with rfl | rfl <;> assumption
      have h2 : 2 ≤ T'.degree (Sum.inr (u, 0)) := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact (Finset.card_pair hz_ne_a.symm) ▸ Finset.card_le_card hpair
      omega
  -- Define contracted spanning tree `T` on `Fin n`.
  let T : SimpleGraph (Fin n) :=
    { Adj := fun x y ↦
        (∃ (hx : x ∈ S₃) (hy : y ∈ S₃), T'.Adj (Sum.inl ⟨x, hx⟩) (Sum.inl ⟨y, hy⟩)) ∨
        ((x ∈ S₁ ∨ y ∈ S₁) ∧ G.Adj x y)
      symm := ⟨fun x y h ↦ by
        rcases h with ⟨hx, hy, hT⟩ | ⟨h1, hG⟩
        · exact Or.inl ⟨hy, hx, hT.symm⟩
        · exact Or.inr ⟨h1.symm, hG.symm⟩⟩
      loopless := ⟨fun x h ↦ by
        rcases h with ⟨_, _, hT⟩ | ⟨_, hG⟩
        · exact T'.loopless.irrefl _ hT
        · exact G.loopless.irrefl x hG⟩ }
  have hTle : T ≤ G := fun x y h ↦ h.elim (fun ⟨_, _, hT⟩ ↦ hT'le hT) And.right
  have hTconn : T.Connected := by
    have hS3_T : ∀ a b : {x : Fin n // x ∈ S₃}, T.Reachable a.1 b.1 := by
      intro a b
      obtain ⟨p, hp⟩ := hT'tree.connected.exists_isPath (Sum.inl a) (Sum.inl b)
      have hall_inl : ∀ w ∈ p.support, ∃ c : {x : Fin n // x ∈ S₃}, w = Sum.inl c := by
        intro w hw
        cases w with
        | inl c => exact ⟨c, rfl⟩
        | inr ui =>
          exfalso
          rcases ui with ⟨u, i⟩
          let Ku : Finset W := Finset.univ.image fun j : Fin 4 ↦ Sum.inr (u, j)
          let q₁ := p.takeUntil (Sum.inr (u, i)) hw
          let q₂ := p.dropUntil (Sum.inr (u, i)) hw
          have hqeq : q₁.append q₂ = p := p.take_spec hw
          obtain ⟨d₁, hd₁, hf₁, hs₁⟩ := q₁.exists_boundary_dart (Kuᶜ : Set W)
            (by simp [Ku]) (by simp [Ku])
          obtain ⟨d₂, hd₂, hf₂, hs₂⟩ := q₂.exists_boundary_dart (Ku : Set W)
            (by simp [Ku]) (by simp [Ku])
          have hbdry_out : ∀ d : T'.Dart, d.fst ∈ Ku → d.snd ∉ Ku →
              ∃ c : {x : Fin n // x ∈ S₃}, d.snd = Sum.inl c ∧ G.Adj u.1 c.1 := by
            intro d h1 h2
            obtain ⟨j, -, hj⟩ := Finset.mem_image.mp h1
            have hadj := hT'le d.adj
            rw [← hj] at hadj
            cases hs : d.snd with
            | inr wk =>
              rcases wk with ⟨w', k⟩; rw [hs] at hadj
              have : u = w' := hadj.1; subst this
              exact (h2 (hs ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)).elim
            | inl c =>
              rw [hs] at hadj; exact ⟨c, rfl, hadj.2⟩
          obtain ⟨c₁, hc₁, hu1⟩ := hbdry_out d₁.symm (by simpa using hs₁) (by simpa using hf₁)
          obtain ⟨c₂, hc₂, hu2⟩ := hbdry_out d₂ hf₂ hs₂
          have hc_eq : c₁ = c₂ := by
            obtain ⟨_, _, huniq⟩ :=
              SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp (Finset.mem_filter.mp u.2).2
            exact Subtype.ext ((huniq c₁.1 hu1).trans (huniq c₂.1 hu2).symm)
          subst hc_eq
          have hd₁_fst : d₁.fst = Sum.inl c₁ := by simpa using hc₁
          have hmem1 : (Sum.inl c₁ : W) ∈ q₁.support :=
            hd₁_fst ▸ Walk.dart_fst_mem_support_of_mem_darts q₁ hd₁
          have hmem2 : (Sum.inl c₁ : W) ∈ q₂.support.tail := by
            have hm := hc₂ ▸ Walk.dart_snd_mem_support_of_mem_darts q₂ hd₂
            cases hq₂ : q₂ with
            | cons _ r =>
              rw [hq₂, Walk.support_cons, List.mem_cons] at hm
              rw [Walk.support_cons, List.tail_cons]
              exact hm.resolve_left Sum.inl_ne_inr
          have hnodup := hp.support_nodup
          rw [← hqeq, Walk.support_append] at hnodup
          exact List.disjoint_of_nodup_append hnodup hmem1 hmem2
      have hwalk : ∀ {x y : W} (q : T'.Walk x y),
          (∀ w ∈ q.support, ∃ c : {z : Fin n // z ∈ S₃}, w = Sum.inl c) →
          ∀ (a' b' : {z : Fin n // z ∈ S₃}), x = Sum.inl a' → y = Sum.inl b' →
            T.Reachable a'.1 b'.1 := by
        intro x y q
        induction q with
        | nil =>
          intro _ a' b' hx hy
          have := Sum.inl.inj (hx.symm.trans hy); subst this; exact SimpleGraph.Reachable.refl _
        | @cons x y z hxy r ih =>
          intro hq a' b' hx hy
          obtain ⟨c, hc⟩ := hq y (by simp)
          have hxy' : T'.Adj (Sum.inl a') (Sum.inl c) := by rwa [hx, hc] at hxy
          exact (SimpleGraph.Adj.reachable
              (show T.Adj a'.1 c.1 from Or.inl ⟨a'.2, c.2, hxy'⟩)).trans
            (ih (fun w hw ↦ hq w (List.mem_cons_of_mem _ hw)) c b' hc hy)
      exact hwalk p hall_inl a b rfl rfl
    have hto_S3_T : ∀ x : Fin n, ∃ a : {z : Fin n // z ∈ S₃}, T.Reachable x a.1 := fun x ↦ by
      by_cases hx3 : x ∈ S₃
      · exact ⟨⟨x, hx3⟩, SimpleGraph.Reachable.refl _⟩
      · have hx1 : x ∈ S₁ := by
          have := hdeg_pos x; have := hno2 x
          simp only [S₃, mem_deg3Vertices] at hx3
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, by omega⟩
        obtain ⟨a, hxa⟩ := hex_nbr ⟨x, hx1⟩
        exact ⟨a, SimpleGraph.Adj.reachable (Or.inr ⟨Or.inl hx1, hxa⟩)⟩
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨a, ha⟩ := hto_S3_T x
    obtain ⟨b, hb⟩ := hto_S3_T y
    exact ha.trans ((hS3_T a b).trans hb.symm)
  -- `T` is acyclic: no `u ∈ S₁` lies on a cycle, and the `S₃`-part embeds injectively into `T'`.
  have hTacyc : T.IsAcyclic := by
    intro v c hc
    have hnoS1 : ∀ u ∈ S₁, u ∉ c.support := fun u hu ↦ by
      obtain ⟨z, _, huniq⟩ :=
        SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp (Finset.mem_filter.mp hu).2
      exact notMem_support_cycle_of_unique_nbr z hc fun w hw ↦ huniq w (hTle hw)
    let Hsub : SimpleGraph (Fin n) :=
      { Adj := fun x y ↦
          ∃ (hx : x ∈ S₃) (hy : y ∈ S₃), T'.Adj (Sum.inl ⟨x, hx⟩) (Sum.inl ⟨y, hy⟩)
        symm := ⟨fun _ _ ⟨hx, hy, h⟩ ↦ ⟨hy, hx, h.symm⟩⟩
        loopless := ⟨fun _ ⟨_, _, h⟩ ↦ T'.loopless.irrefl _ h⟩ }
    have hall : ∀ e ∈ c.edges, e ∈ Hsub.edgeSet := by
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : T.Adj x y := c.adj_of_mem_edges he
        rcases hxy with hsub | ⟨h1 | h1, _⟩
        · exact hsub
        · exact (hnoS1 x h1 (Walk.fst_mem_support_of_mem_edges c he)).elim
        · exact (hnoS1 y h1 (Walk.snd_mem_support_of_mem_edges c he)).elim
    let φ : Hsub →g T' :=
      ⟨emb, fun {x y} ⟨hx, hy, h⟩ ↦ by simpa [emb, hx, hy] using h⟩
    have hc0 : (c.transfer Hsub hall).IsCycle := (Walk.isCycle_transfer hall).mpr hc
    exact hT'tree.isAcyclic ((c.transfer Hsub hall).map φ)
      ((Walk.isCycle_map_iff_of_injective hemb_inj).mpr hc0)
  have hTtree : T.IsTree := ⟨hTconn, hTacyc⟩
  have hleaves_bound : (leaves T').card ≤ (leaves T).card + 2 * S₁.card := by
    have hsplit : leaves T' = (leaves T' ∩ (Finset.univ.image Sum.inl)) ∪
        (leaves T' ∩ (Finset.univ.image Sum.inr)) := by
      ext p; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_image, Finset.mem_univ,
        true_and]
      cases p <;> simp
    have hdisj_lr : Disjoint (leaves T' ∩ (Finset.univ.image Sum.inl))
        (leaves T' ∩ (Finset.univ.image Sum.inr)) := by
      refine Finset.disjoint_left.mpr fun p h1 h2 ↦ ?_
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (Finset.mem_inter.mp h1).2
      obtain ⟨ui, _, hui⟩ := Finset.mem_image.mp (Finset.mem_inter.mp h2).2
      exact absurd (ha.trans hui.symm) Sum.inl_ne_inr
    have hleft_le : (leaves T' ∩ (Finset.univ.image Sum.inl)).card ≤ (leaves T \ S₁).card := by
      refine Finset.card_le_card_of_injOn
        (fun p ↦ match p with | Sum.inl a => a.1 | Sum.inr (u, _) => u.1) ?_ ?_
      · intro p hp
        obtain ⟨hpL, hpImg⟩ := Finset.mem_inter.mp hp
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hpImg
        have ha_not1 : a.1 ∉ S₁ := fun hm ↦ by
          have := (Finset.mem_filter.mp hm).2; have := (Finset.mem_filter.mp a.2).2; omega
        refine Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨?_, ha_not1⟩)
        rw [mem_leaves] at hpL ⊢
        have hdeg_eq : T.degree a.1 = T'.degree (Sum.inl a) := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree,
            ← SimpleGraph.card_neighborFinset_eq_degree]
          refine Finset.card_bij (fun y _ ↦ emb y) ?_ (fun _ _ _ _ h ↦ hemb_inj h) ?_
          · intro y hy
            have hay : T.Adj a.1 y := (SimpleGraph.mem_neighborFinset T a.1 y).mp hy
            rw [SimpleGraph.mem_neighborFinset]; dsimp only [emb]
            split_ifs with hy3
            · rcases hay with ⟨_, _, hT'⟩ | ⟨h1 | h1, _⟩
              · exact hT'
              · exact (ha_not1 h1).elim
              · have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp hy3).2; omega
            · have hy1 : y ∈ S₁ := by
                have := hdeg_pos y; have := hno2 y
                simp only [S₃, mem_deg3Vertices] at hy3
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, by omega⟩
              exact hbridge_in_T' ⟨y, hy1⟩ a (hTle hay).symm
          · intro q hq
            have haq : T'.Adj (Sum.inl a) q :=
              (SimpleGraph.mem_neighborFinset T' (Sum.inl a) q).mp hq
            have haqG : G'.Adj (Sum.inl a) q := hT'le haq
            cases q with
            | inl b =>
              exact ⟨b.1, (SimpleGraph.mem_neighborFinset T a.1 b.1).mpr (Or.inl ⟨a.2, b.2, haq⟩),
                by simp [emb, b.2]⟩
            | inr ui =>
              rcases ui with ⟨u, i⟩
              obtain ⟨rfl, hau⟩ := haqG
              have hunot3 : u.1 ∉ S₃ := fun h3 ↦ by
                have := (Finset.mem_filter.mp u.2).2; have := (Finset.mem_filter.mp h3).2; omega
              exact ⟨u.1, (SimpleGraph.mem_neighborFinset T a.1 u.1).mpr
                (Or.inr ⟨Or.inr u.2, hau⟩), by simp [emb, hunot3]⟩
        rw [hdeg_eq]; exact hpL
      · intro p₁ hp₁ p₂ hp₂ heq
        obtain ⟨a₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hp₁).2
        obtain ⟨a₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hp₂).2
        exact congrArg Sum.inl (Subtype.ext heq)
    have hright_le : (leaves T' ∩ (Finset.univ.image Sum.inr)).card ≤ 3 * S₁.card := by
      let R : Finset ({x : Fin n // x ∈ S₁} × Fin 4) := Finset.univ ×ˢ (Finset.univ.erase 0)
      have hsub : leaves T' ∩ (Finset.univ.image Sum.inr) ⊆ R.image Sum.inr := by
        intro p hp
        obtain ⟨hpL, hpImg⟩ := Finset.mem_inter.mp hp
        obtain ⟨⟨u, i⟩, -, rfl⟩ := Finset.mem_image.mp hpImg
        refine Finset.mem_image.mpr ⟨(u, i), Finset.mem_product.mpr ⟨Finset.mem_univ u,
          Finset.mem_erase.mpr ⟨fun h0 ↦ hzero_not_leaf u (h0 ▸ hpL), Finset.mem_univ i⟩⟩, rfl⟩
      have hRcard : R.card = 3 * S₁.card := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_coe,
          Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]; omega
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hRcard.le)
    have hS1_sub : S₁ ⊆ leaves T := fun u hu ↦ by
      rw [mem_leaves]
      have hle_d : T.degree u ≤ G.degree u := SimpleGraph.degree_le_of_le hTle
      have h1 := (Finset.mem_filter.mp hu).2
      have hpos : 1 ≤ T.degree u := Nat.succ_le_of_lt
        (lt_of_lt_of_le hTtree.preconnected.minDegree_pos_of_nontrivial (T.minDegree_le_degree u))
      omega
    have := Finset.card_sdiff_add_card_eq_card hS1_sub
    rw [hsplit, Finset.card_union_of_disjoint hdisj_lr]; omega
  have hWcard : Fintype.card W = S₃.card + 4 * S₁.card := by
    simp [W, Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, mul_comm]
  rw [hWcard] at hKW
  have := leaves_card_le_maxLeafNum ⟨hTle, hTtree⟩
  change S₃.card + 8 ≤ 8 * maxLeafNum G; omega

/-- Case 2 of Lemma 3 (`main.tex:641-660`): degree-`2` vertex `v` whose neighbors `u, w` are
adjacent (`G.Adj u w`). Attach a pendant leaf to `v` and apply the inductive hypothesis. -/
private lemma deg3_step_triangle {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ n)
    (hn₂ : (Finset.univ.filter fun x : Fin n ↦ G.degree x = 2).card = k + 1)
    {v u w : Fin n} (hv2 : v ∈ Finset.univ.filter fun x : Fin n ↦ G.degree x = 2)
    (hdv : G.degree v = 2) (hcard_nb : (G.neighborFinset v).card = 2)
    (huw_ne : u ≠ w) (hNv : G.neighborFinset v = {u, w})
    (huv_ne : u ≠ v) (hwv_ne : w ≠ v) (hadj_uw : G.Adj u w)
    (ih : ∀ {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      H.Connected → 2 ≤ m → (Finset.univ.filter fun x : Fin m ↦ H.degree x = 2).card = k →
      (deg3Vertices H).card + 8 ≤ 8 * maxLeafNum H) :
    (deg3Vertices G).card + 8 ≤ 8 * maxLeafNum G := by
  classical
  have hnt : Nontrivial (Fin n) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  by_cases hn3 : n = 3
  · have hS3_zero : (deg3Vertices G).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have hx3 := (Finset.mem_filter.mp hx).2
      have hlt := G.degree_lt_card_verts x
      rw [Fintype.card_fin] at hlt; omega
    have hM2 : 2 ≤ maxLeafNum G := two_le_maxLeafNum hconn (by simpa using hcard)
    omega
  have hn4 : 4 ≤ n := by
    have h3 : ({v, u, w} : Finset (Fin n)).card ≤ n := by
      simpa using Finset.card_le_univ ({v, u, w} : Finset (Fin n))
    rw [Finset.card_insert_of_notMem (by simp [huv_ne.symm, hwv_ne.symm]),
      Finset.card_pair huw_ne] at h3
    omega
  let G' : SimpleGraph (Option (Fin n)) :=
    { Adj := fun a b ↦ match a, b with
        | some x, some y => G.Adj x y
        | none, some x => x = v
        | some x, none => x = v
        | none, none => False
      symm := ⟨by
        rintro (_ | x) (_ | y) h
        · exact h.elim
        · exact h
        · exact h
        · exact h.symm⟩
      loopless := ⟨by
        rintro (_ | x) h
        · exact h
        · exact G.loopless.irrefl x h⟩ }
  have hG'_conn : G'.Connected := by
    have hsome : ∀ x y : Fin n, G'.Reachable (some x) (some y) := fun x y ↦ by
      obtain ⟨p⟩ := hconn x y
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | cons hadj _ ihp =>
        exact (SimpleGraph.Adj.reachable (show G'.Adj (some _) (some _) from hadj)).trans ihp
    refine ⟨fun a b ↦ ?_⟩
    cases a with
    | none =>
      cases b with
      | none => exact SimpleGraph.Reachable.refl _
      | some y =>
        exact (SimpleGraph.Adj.reachable (show G'.Adj none (some v) from rfl)).trans (hsome v y)
    | some x =>
      cases b with
      | none =>
        exact (hsome x v).trans (SimpleGraph.Adj.reachable (show G'.Adj (some v) none from rfl))
      | some y => exact hsome x y
  have hdeg'_none : G'.degree none = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : G'.neighborFinset none = {some v} := by
      ext a; cases a <;> simp [G', SimpleGraph.mem_neighborFinset]
    rw [hnb, Finset.card_singleton]
  have hdeg'_v : G'.degree (some v) = 3 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : G'.neighborFinset (some v) = insert none ((G.neighborFinset v).image some) := by
      ext a; cases a <;> simp [G', SimpleGraph.mem_neighborFinset]
    rw [hnb, Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (Option.some_injective (Fin n)), hcard_nb]
  have hdeg'_other : ∀ x : Fin n, x ≠ v → G'.degree (some x) = G.degree x := fun x hxv ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : G'.neighborFinset (some x) = (G.neighborFinset x).image some := by
      ext a; cases a <;> simp [G', SimpleGraph.mem_neighborFinset, hxv]
    rw [hnb, Finset.card_image_of_injective _ (Option.some_injective (Fin n))]
  have hn₂' : (Finset.univ.filter fun a : Option (Fin n) ↦ G'.degree a = 2).card = k := by
    have hbij : (Finset.univ.filter fun a : Option (Fin n) ↦ G'.degree a = 2) =
        ((Finset.univ.filter fun x : Fin n ↦ G.degree x = 2).erase v).image some := by
      ext a
      cases a with
      | none => simp [hdeg'_none]
      | some x =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_erase, Option.some.injEq, exists_eq_right]
        by_cases hxv : x = v
        · subst hxv; simp [hdeg'_v]
        · simp [hxv, hdeg'_other x hxv]
    rw [hbij, Finset.card_image_of_injective _ (Option.some_injective (Fin n)),
      Finset.card_erase_of_mem hv2, hn₂]; omega
  have hS3' : (deg3Vertices G').card = (deg3Vertices G).card + 1 := by
    have hbij : deg3Vertices G' = insert (some v) ((deg3Vertices G).image some) := by
      ext a
      cases a with
      | none => simp [mem_deg3Vertices, hdeg'_none]
      | some x =>
        simp only [mem_deg3Vertices, Finset.mem_insert, Finset.mem_image,
          Option.some.injEq, exists_eq_right]
        by_cases hxv : x = v
        · subst hxv; simp [hdeg'_v, hdv]
        · simp [hxv, hdeg'_other x hxv]
    have hnot : some v ∉ (deg3Vertices G).image some := by simp [mem_deg3Vertices, hdv]
    rw [hbij, Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injective _ (Option.some_injective (Fin n))]
  have hIH := deg3_bound_of_iso_fin G' hG'_conn (by simp; omega) k hn₂' ih
  rw [hS3'] at hIH
  obtain ⟨T', instT', ⟨hT'le, hT'tree⟩, hT'card⟩ :=
    exists_spanningTree_card_leaves_eq_maxLeafNum hG'_conn
  have hnone_adj : T'.Adj none (some v) := by
    obtain ⟨p, _⟩ := hT'tree.connected.exists_isPath none (some v)
    cases p with
    | @cons _ b _ hnb _ =>
      have hGnb : G'.Adj none b := hT'le hnb
      cases b with
      | none => exact hGnb.elim
      | some x => exact (show x = v from hGnb) ▸ hnb
  have hdegT'_none : T'.degree none = 1 := by
    have h1 := SimpleGraph.degree_le_of_le hT'le (v := none)
    have hpos : 1 ≤ T'.degree none := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨some v, (SimpleGraph.mem_neighborFinset T' none _).mpr hnone_adj⟩
    omega
  let T₀ : SimpleGraph (Fin n) := T'.comap Option.some
  have hT₀le : T₀ ≤ G := fun x y hxy ↦ hT'le hxy
  have hT₀tree : T₀.IsTree := by
    refine ⟨⟨fun x y ↦ ?_⟩, fun x c hc ↦ hT'tree.isAcyclic (c.map ⟨Option.some, fun h ↦ h⟩)
      ((Walk.isCycle_map_iff_of_injective (Option.some_injective (Fin n))).mpr hc)⟩
    obtain ⟨p, hp⟩ := hT'tree.connected.exists_isPath (some x) (some y)
    have hno_none : ∀ a ∈ p.support, a ≠ none := by
      intro a ha heq; subst heq
      let q₁ := p.takeUntil none ha
      let q₂ := p.dropUntil none ha
      have hqeq : q₁.append q₂ = p := p.take_spec ha
      have hq₁_ne : ¬q₁.Nil := fun hn ↦ Option.some_ne_none _ (Walk.Nil.eq hn)
      have hq₂_ne : ¬q₂.Nil := fun hn ↦ Option.some_ne_none _ (Walk.Nil.eq hn).symm
      have h1 : G'.Adj none q₁.penultimate := hT'le (q₁.adj_penultimate hq₁_ne).symm
      have h2 : G'.Adj none q₂.snd := hT'le (q₂.adj_snd hq₂_ne)
      have hq1_eq : q₁.penultimate = some v := by
        cases h : q₁.penultimate with
        | none => rw [h] at h1; exact h1.elim
        | some z => rw [h] at h1; exact congrArg some h1
      have hq2_eq : q₂.snd = some v := by
        cases h : q₂.snd with
        | none => rw [h] at h2; exact h2.elim
        | some z => rw [h] at h2; exact congrArg some h2
      have hnodup := hp.support_nodup
      rw [← hqeq, Walk.support_append] at hnodup
      have hm1 : (some v : Option (Fin n)) ∈ q₁.support :=
        hq1_eq ▸ Walk.getVert_mem_support q₁ (q₁.length - 1)
      have hm2 : (some v : Option (Fin n)) ∈ q₂.support.tail := by
        rw [← hq2_eq]
        cases q₂ with
        | cons _ r => simp [Walk.snd]
      exact List.disjoint_of_nodup_append hnodup hm1 hm2
    have hwalk : ∀ {a b : Option (Fin n)} (q : T'.Walk a b),
        (∀ z ∈ q.support, z ≠ none) → ∀ (x' y' : Fin n), a = some x' → b = some y' →
          T₀.Reachable x' y' := by
      intro a b q
      induction q with
      | nil =>
        intro _ x' y' ha hb
        have := Option.some.inj (ha.symm.trans hb); subst this; exact SimpleGraph.Reachable.refl _
      | @cons a b c hab r ihp =>
        intro hq x' y' ha hb
        have hbn : b ≠ none := hq b (by simp)
        cases b with
        | none => exact (hbn rfl).elim
        | some z =>
          have hab' : T₀.Adj x' z := by rwa [ha] at hab
          exact hab'.reachable.trans
            (ihp (fun t ht ↦ hq t (List.mem_cons_of_mem _ ht)) z y' rfl hb)
    exact hwalk p hno_none x y rfl rfl
  have hdegT₀_other : ∀ x : Fin n, x ≠ v → T₀.degree x = T'.degree (some x) := fun x hxv ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : T'.neighborFinset (some x) = (T₀.neighborFinset x).image some := by
      ext a; cases a with
      | none =>
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, reduceCtorEq, and_false,
          exists_false, iff_false]
        intro h; exact hxv (hT'le h)
      | some y => simp [T₀, SimpleGraph.mem_neighborFinset]
    rw [hnb, Finset.card_image_of_injective _ (Option.some_injective (Fin n))]
  have hdegT₀_v : T'.degree (some v) = T₀.degree v + 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : T'.neighborFinset (some v) = insert none ((T₀.neighborFinset v).image some) := by
      ext a; cases a with
      | none => simp [SimpleGraph.mem_neighborFinset, hnone_adj.symm]
      | some y => simp [T₀, SimpleGraph.mem_neighborFinset]
    rw [hnb, Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (Option.some_injective (Fin n))]
  have hdv0_le : T₀.degree v ≤ 2 := hdv ▸ SimpleGraph.degree_le_of_le hT₀le
  have hdv0_pos : 1 ≤ T₀.degree v := Nat.succ_le_of_lt
    (lt_of_lt_of_le hT₀tree.preconnected.minDegree_pos_of_nontrivial (T₀.minDegree_le_degree v))
  have hM_ge : (leaves T').card ≤ maxLeafNum G := by
    by_cases hv1 : T₀.degree v = 1
    · have hcard_eq : (leaves T').card = (leaves T₀).card := by
        refine Finset.card_bij (fun a _ ↦ match a with | none => v | some x => x) ?_ ?_ ?_
        · intro a ha; rw [mem_leaves] at ha ⊢
          cases a with
          | none => exact hv1
          | some x =>
            by_cases hxv : x = v
            · subst hxv; omega
            · rwa [hdegT₀_other x hxv]
        · intro a₁ ha₁ a₂ ha₂ h; rw [mem_leaves] at ha₁ ha₂
          cases a₁ <;> cases a₂
          · rfl
          · dsimp only at h; subst h; omega
          · dsimp only at h; subst h; omega
          · exact congrArg some h
        · intro x hx; rw [mem_leaves] at hx
          by_cases hxv : x = v
          · subst hxv; exact ⟨none, mem_leaves.mpr hdegT'_none, rfl⟩
          · exact ⟨some x, mem_leaves.mpr (by rwa [← hdegT₀_other x hxv]), rfl⟩
      exact hcard_eq ▸ leaves_card_le_maxLeafNum ⟨hT₀le, hT₀tree⟩
    · have hv2' : T₀.degree v = 2 := by omega
      have hnb0_v : T₀.neighborFinset v = {u, w} := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro z hz
          rw [← hNv, SimpleGraph.mem_neighborFinset]
          exact hT₀le ((SimpleGraph.mem_neighborFinset T₀ v z).mp hz)
        · rw [SimpleGraph.card_neighborFinset_eq_degree, hv2', Finset.card_pair huw_ne]
      have hT₀vu : T₀.Adj v u := (SimpleGraph.mem_neighborFinset T₀ v u).mp (by simp [hnb0_v])
      have hT₀vw : T₀.Adj v w := (SimpleGraph.mem_neighborFinset T₀ v w).mp (by simp [hnb0_v])
      have hnot_both : ¬(T₀.degree u = 1 ∧ T₀.degree w = 1) := by
        rintro ⟨hu1, hw1⟩
        let S3 : Finset (Fin n) := {v, u, w}
        have hproper : S3 ≠ Finset.univ := by
          intro heq
          have hle3 : S3.card ≤ 3 := by
            have := Finset.card_insert_le v {u, w}
            have := Finset.card_insert_le u {w}
            simp only [Finset.card_singleton] at *; dsimp only [S3]; omega
          rw [heq, Finset.card_univ, Fintype.card_fin] at hle3; omega
        obtain ⟨e, heT, x, hxS, y, hynotS, heq⟩ :=
          SimpleGraph.exists_isOutgoingEdge hT₀tree.connected ⟨v, by simp [S3]⟩ hproper
        have hxy : T₀.Adj x y := T₀.mem_edgeSet.mp (heq ▸ heT)
        simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hxS hynotS
        rcases hxS with hxv | hxu | hxw
        · subst hxv
          have hy_nb : y ∈ T₀.neighborFinset x := (SimpleGraph.mem_neighborFinset T₀ x y).mpr hxy
          rw [hnb0_v] at hy_nb; simp at hy_nb; tauto
        · subst hxu
          obtain ⟨_, _, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hu1
          exact hynotS (Or.inl ((huniq y hxy).trans (huniq v hT₀vu.symm).symm))
        · subst hxw
          obtain ⟨_, _, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hw1
          exact hynotS (Or.inl ((huniq y hxy).trans (huniq v hT₀vw.symm).symm))
      have hswap : ∀ a b : Fin n, a ≠ b → a ≠ v → b ≠ v → G.Adj a b →
          T₀.Adj v a → T₀.Adj v b → 2 ≤ T₀.degree a → (leaves T').card ≤ maxLeafNum G := by
        intro a b hab hav hbv hGab hTva hTvb hda2
        have hnot_ab : ¬T₀.Adj a b := fun hTab ↦ by
          have hcyc : (Walk.cons hTva (Walk.cons hTab (Walk.cons hTvb.symm Walk.nil))).IsCycle := by
            refine ⟨⟨?_, by simp⟩, ?_⟩
            · simp [Walk.isTrail_def, hab, hav, hbv, hav.symm, hbv.symm]
            · simp [hab, hav, hbv]
          exact hT₀tree.isAcyclic _ hcyc
        let T : SimpleGraph (Fin n) :=
          { Adj := fun x y ↦
              (T₀.Adj x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)) ∧
                ¬(x = v ∧ y = b) ∧ ¬(x = b ∧ y = v)
            symm := ⟨fun x y ⟨h1, h2, h3⟩ ↦ ⟨by
              rcases h1 with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl h.symm
              · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
              · exact Or.inr (Or.inl ⟨rfl, rfl⟩),
              fun ⟨a1, b1⟩ ↦ h3 ⟨b1, a1⟩, fun ⟨a1, b1⟩ ↦ h2 ⟨b1, a1⟩⟩⟩
            loopless := ⟨fun x ⟨h1, _, _⟩ ↦ by
              rcases h1 with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
              · exact T₀.loopless.irrefl x h
              · exact hab h
              · exact hab h.symm⟩ }
        have hTle : T ≤ G := fun x y ⟨h1, _, _⟩ ↦ by
          rcases h1 with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hT₀le h
          · exact hGab
          · exact hGab.symm
        have hTtree : T.IsTree := by
          refine (SimpleGraph.isTree_iff_connected_and_card (G := T)).mpr ⟨?_, ?_⟩
          · refine ⟨fun x y ↦ ?_⟩
            have hTva' : T.Adj v a :=
              ⟨Or.inl hTva, fun ⟨_, h⟩ ↦ hab h, fun ⟨h, _⟩ ↦ hbv h.symm⟩
            have hTab' : T.Adj a b :=
              ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), fun ⟨h, _⟩ ↦ hav h, fun ⟨h, _⟩ ↦ hab h⟩
            have hadj_reach : ∀ p q : Fin n, T₀.Adj p q → T.Reachable p q := by
              intro p q hpq
              by_cases h1 : p = v ∧ q = b
              · rcases h1 with ⟨rfl, rfl⟩; exact hTva'.reachable.trans hTab'.reachable
              by_cases h2 : p = b ∧ q = v
              · rcases h2 with ⟨rfl, rfl⟩; exact (hTva'.reachable.trans hTab'.reachable).symm
              exact SimpleGraph.Adj.reachable ⟨Or.inl hpq, h1, h2⟩
            obtain ⟨p⟩ := hT₀tree.connected x y
            induction p with
            | nil => exact SimpleGraph.Reachable.refl _
            | cons h _ ihp => exact (hadj_reach _ _ h).trans ihp
          · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
            have hedge : T.edgeFinset = (insert s(a, b) T₀.edgeFinset).erase s(v, b) := by
              ext e
              induction e using Sym2.ind with
              | _ x y =>
                rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_erase,
                  Finset.mem_insert, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
                constructor
                · rintro ⟨h1 | h1 | h1, h2, h3⟩
                  · exact ⟨fun h ↦ (Sym2.eq_iff.mp h).elim h2 h3, Or.inr h1⟩
                  · exact ⟨fun h ↦ (Sym2.eq_iff.mp h).elim h2 h3,
                      Or.inl (Sym2.eq_iff.mpr (Or.inl h1))⟩
                  · exact ⟨fun h ↦ (Sym2.eq_iff.mp h).elim h2 h3,
                      Or.inl (Sym2.eq_iff.mpr (Or.inr h1))⟩
                · rintro ⟨hne, h1 | h1⟩
                  · exact ⟨(Sym2.eq_iff.mp h1).elim (fun h ↦ Or.inr (Or.inl h))
                        (fun h ↦ Or.inr (Or.inr h)),
                      fun h ↦ hne (Sym2.eq_iff.mpr (Or.inl h)),
                      fun h ↦ hne (Sym2.eq_iff.mpr (Or.inr h))⟩
                  · exact ⟨Or.inl h1, fun h ↦ hne (Sym2.eq_iff.mpr (Or.inl h)),
                      fun h ↦ hne (Sym2.eq_iff.mpr (Or.inr h))⟩
            have hvb_in : s(v, b) ∈ insert s(a, b) T₀.edgeFinset :=
              Finset.mem_insert_of_mem (SimpleGraph.mem_edgeFinset.mpr hTvb)
            have hab_not : s(a, b) ∉ T₀.edgeFinset := by
              simpa [SimpleGraph.mem_edgeFinset] using hnot_ab
            rw [hedge, Finset.card_erase_of_mem hvb_in, Finset.card_insert_of_notMem hab_not,
              Nat.add_sub_cancel, hT₀tree.card_edgeFinset]
        have hpair : T₀.neighborFinset v = {a, b} := by
          refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rw [SimpleGraph.mem_neighborFinset]
            rcases hq with rfl | rfl <;> assumption
          · rw [SimpleGraph.card_neighborFinset_eq_degree, hv2', Finset.card_pair hab]
        have hTdeg_v : T.degree v = 1 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          have hnb : T.neighborFinset v = {a} := by
            ext z
            rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
            constructor
            · rintro ⟨hT0 | ⟨h1, _⟩ | ⟨h1, _⟩, hnb1, _⟩
              · have hz : z ∈ ({a, b} : Finset (Fin n)) :=
                  hpair ▸ (SimpleGraph.mem_neighborFinset T₀ v z).mpr hT0
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · rfl
                · exact (hnb1 ⟨rfl, rfl⟩).elim
              · exact (hav h1.symm).elim
              · exact (hbv h1.symm).elim
            · rintro rfl; exact ⟨Or.inl hTva, fun ⟨_, h⟩ ↦ hab h, fun ⟨h, _⟩ ↦ hbv h.symm⟩
          rw [hnb, Finset.card_singleton]
        have hTdeg_a : T.degree a = T₀.degree a + 1 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree,
            ← SimpleGraph.card_neighborFinset_eq_degree]
          have hnb : T.neighborFinset a = insert b (T₀.neighborFinset a) := by
            ext z
            rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
            constructor
            · rintro ⟨hT0 | ⟨_, rfl⟩ | ⟨h1, _⟩, _, _⟩
              · exact Or.inr hT0
              · exact Or.inl rfl
              · exact (hab h1).elim
            · rintro (rfl | hT0)
              · exact ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), fun ⟨h, _⟩ ↦ hav h, fun ⟨h, _⟩ ↦ hab h⟩
              · exact ⟨Or.inl hT0, fun ⟨h, _⟩ ↦ hav h, fun ⟨h, _⟩ ↦ hab h⟩
          rw [hnb, Finset.card_insert_of_notMem
            (by simpa [SimpleGraph.mem_neighborFinset] using hnot_ab)]
        have hTdeg_b : T.degree b = T₀.degree b := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree,
            ← SimpleGraph.card_neighborFinset_eq_degree]
          have hnb : T.neighborFinset b = insert a ((T₀.neighborFinset b).erase v) := by
            ext z
            rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase,
              SimpleGraph.mem_neighborFinset]
            constructor
            · rintro ⟨hT0 | ⟨h1, _⟩ | ⟨_, rfl⟩, _, hnb2⟩
              · exact Or.inr ⟨fun hzv ↦ hnb2 ⟨rfl, hzv⟩, hT0⟩
              · exact (hab h1.symm).elim
              · exact Or.inl rfl
            · rintro (rfl | ⟨hzv, hT0⟩)
              · exact ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), fun ⟨h, _⟩ ↦ hbv h, fun ⟨_, h⟩ ↦ hav h⟩
              · exact ⟨Or.inl hT0, fun ⟨h, _⟩ ↦ hbv h, fun ⟨_, h⟩ ↦ hzv h⟩
          rw [hnb, Finset.card_insert_of_notMem (by
            intro hm; exact hnot_ab ((SimpleGraph.mem_neighborFinset T₀ b a).mp
              (Finset.mem_of_mem_erase hm)).symm),
            Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset T₀ b v).mpr hTvb.symm)]
          have hpos : 1 ≤ (T₀.neighborFinset b).card :=
            Finset.card_pos.mpr ⟨v, (SimpleGraph.mem_neighborFinset T₀ b v).mpr hTvb.symm⟩
          omega
        have hTdeg_rest : ∀ x : Fin n, x ≠ v → x ≠ a → x ≠ b → T.degree x = T₀.degree x := by
          intro x hxv hxa hxb
          rw [← SimpleGraph.card_neighborFinset_eq_degree,
            ← SimpleGraph.card_neighborFinset_eq_degree]
          congr 1; ext z
          rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
          exact ⟨fun ⟨h, _, _⟩ ↦ h.elim id (fun h' ↦ h'.elim (fun ⟨h1, _⟩ ↦ (hxa h1).elim)
            (fun ⟨h1, _⟩ ↦ (hxb h1).elim)),
            fun hT0 ↦ ⟨Or.inl hT0, fun ⟨h1, _⟩ ↦ hxv h1, fun ⟨h1, _⟩ ↦ hxb h1⟩⟩
        have hcard_eq : (leaves T').card = (leaves T).card := by
          refine Finset.card_bij (fun p _ ↦ match p with | none => v | some x => x) ?_ ?_ ?_
          · intro p hp; rw [mem_leaves] at hp ⊢
            cases p with
            | none => exact hTdeg_v
            | some x =>
              by_cases hxv : x = v
              · subst x; omega
              by_cases hxa : x = a
              · subst x; rw [← hdegT₀_other a hav] at hp; omega
              by_cases hxb : x = b
              · subst x; rw [hTdeg_b, hdegT₀_other b hbv]; exact hp
              rw [hTdeg_rest x hxv hxa hxb, hdegT₀_other x hxv]; exact hp
          · intro p₁ hp₁ p₂ hp₂ h; rw [mem_leaves] at hp₁ hp₂
            cases p₁ <;> cases p₂ <;>
              first | rfl | exact congrArg some h | (dsimp only at h; subst h; omega)
          · intro x hx; rw [mem_leaves] at hx
            by_cases hxv : x = v
            · subst x; exact ⟨none, mem_leaves.mpr hdegT'_none, rfl⟩
            by_cases hxa : x = a
            · subst x; omega
            by_cases hxb : x = b
            · subst x
              exact ⟨some b, mem_leaves.mpr (by rw [← hdegT₀_other b hbv, ← hTdeg_b]; exact hx),
                rfl⟩
            · exact ⟨some x,
                mem_leaves.mpr (by rw [← hdegT₀_other x hxv, ← hTdeg_rest x hxv hxa hxb]; exact hx),
                rfl⟩
        exact hcard_eq ▸ leaves_card_le_maxLeafNum ⟨hTle, hTtree⟩
      have hdeg0_pos : ∀ z : Fin n, 1 ≤ T₀.degree z := fun z ↦ Nat.succ_le_of_lt
        (lt_of_lt_of_le hT₀tree.preconnected.minDegree_pos_of_nontrivial (T₀.minDegree_le_degree z))
      have hdu_pos := hdeg0_pos u; have hdw_pos := hdeg0_pos w
      by_cases hdu2 : 2 ≤ T₀.degree u
      · exact hswap u w huw_ne huv_ne hwv_ne hadj_uw hT₀vu hT₀vw hdu2
      · exact hswap w u huw_ne.symm hwv_ne huv_ne hadj_uw.symm hT₀vw hT₀vu (by omega)
  rw [← hT'card] at hIH
  omega

/-- Case 1 of Lemma 3 (`main.tex:633-639`): degree-`2` vertex `v` whose neighbors `u, w` are
non-adjacent (`¬G.Adj u w`). Contract edge `(u, v)` and lift an optimal spanning tree back. -/
private lemma deg3_step_non_triangle {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hn₂ : (Finset.univ.filter fun x : Fin n ↦ G.degree x = 2).card = k + 1)
    {v u w : Fin n} (hv2 : v ∈ Finset.univ.filter fun x : Fin n ↦ G.degree x = 2)
    (hdv : G.degree v = 2) (huw_ne : u ≠ w) (hNv : G.neighborFinset v = {u, w})
    (hvu : G.Adj v u) (hvw : G.Adj v w) (huv_ne : u ≠ v) (hwv_ne : w ≠ v)
    (hadj_uw : ¬G.Adj u w)
    (ih : ∀ {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      H.Connected → 2 ≤ m → (Finset.univ.filter fun x : Fin m ↦ H.degree x = 2).card = k →
      (deg3Vertices H).card + 8 ≤ 8 * maxLeafNum H) :
    (deg3Vertices G).card + 8 ≤ 8 * maxLeafNum G := by
  classical
  let V' := {x : Fin n // x ≠ v}
  let u' : V' := ⟨u, huv_ne⟩
  let w' : V' := ⟨w, hwv_ne⟩
  let G' : SimpleGraph V' :=
    { Adj := fun a b ↦ G.Adj a.1 b.1 ∨ (a = u' ∧ b = w') ∨ (a = w' ∧ b = u')
      symm := ⟨fun a b h ↦ by
        rcases h with hG | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl hG.symm
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      loopless := ⟨fun a h ↦ by
        rcases h with hG | ⟨rfl, h⟩ | ⟨rfl, h⟩
        · exact G.loopless.irrefl a.1 hG
        · exact huw_ne (congrArg Subtype.val h)
        · exact huw_ne (congrArg Subtype.val h).symm⟩ }
  have hG'_conn : G'.Connected := by
    have : Nonempty V' := ⟨u'⟩
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨p, hp⟩ := hconn.exists_isPath a.1 b.1
    have hreach_path : ∀ (m : ℕ) {x y : Fin n} (hx : x ≠ v) (hy : y ≠ v) (q : G.Walk x y),
        q.length = m → q.IsPath → G'.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ihm =>
        intro x y hx hy q hlen hq
        cases q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons _ p₂ _ h12 r =>
          by_cases hp₂ : p₂ = v
          · subst p₂
            cases r with
            | nil => exact (hy rfl).elim
            | @cons _ p₄ _ h24 r' =>
              have hp₄ : p₄ ≠ v := h24.ne.symm
              have hp1_in : x ∈ ({u, w} : Finset (Fin n)) :=
                hNv ▸ (SimpleGraph.mem_neighborFinset G v x).mpr h12.symm
              have hp4_in : p₄ ∈ ({u, w} : Finset (Fin n)) :=
                hNv ▸ (SimpleGraph.mem_neighborFinset G v p₄).mpr h24
              have hp14_ne : x ≠ p₄ := by
                have hnd := hq.support_nodup
                simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
                intro heq; exact hnd.1 (Or.inr (heq ▸ Walk.start_mem_support r'))
              have hbridge : G'.Adj ⟨x, hx⟩ ⟨p₄, hp₄⟩ := by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hp1_in hp4_in
                rcases hp1_in with rfl | rfl <;> rcases hp4_in with rfl | rfl
                · exact (hp14_ne rfl).elim
                · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
                · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
                · exact (hp14_ne rfl).elim
              have hlt : r'.length < m := by simp only [Walk.length_cons] at hlen; omega
              exact hbridge.reachable.trans (ihm r'.length hlt hp₄ hy r' rfl hq.of_cons.of_cons)
          · have hlt : r.length < m := by simp only [Walk.length_cons] at hlen; omega
            exact (SimpleGraph.Adj.reachable (show G'.Adj ⟨x, hx⟩ ⟨p₂, hp₂⟩ from Or.inl h12)).trans
              (ihm r.length hlt hp₂ hy r rfl hq.of_cons)
    exact hreach_path p.length a.2 b.2 p rfl hp
  have hdeg'_end : ∀ (a b : V'), ((a = u' ∧ b = w') ∨ (a = w' ∧ b = u')) →
      G.Adj v a.1 → ¬G.Adj a.1 b.1 → G'.degree a = G.degree a.1 := by
    intro a b hab hva hnab
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun c _ ↦ if c = b then v else c.1) ?_ ?_ ?_
    · intro c hc; rw [SimpleGraph.mem_neighborFinset] at hc ⊢
      split_ifs with hcb
      · exact hva.symm
      · rcases hc with hG | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hG
        · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (hcb h2).elim
          · exact (huw_ne (congrArg Subtype.val h1).symm).elim
        · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (huw_ne (congrArg Subtype.val h1)).elim
          · exact (hcb h2).elim
    · intro c₁ _ c₂ _ heq
      split_ifs at heq with h1 h2
      · exact h1.trans h2.symm
      · exact (c₂.2 heq.symm).elim
      · exact (c₁.2 heq).elim
      · exact Subtype.ext heq
    · intro y hy
      have hay : G.Adj a.1 y := (SimpleGraph.mem_neighborFinset G a.1 y).mp hy
      by_cases hyv : y = v
      · subst y
        have habG : G'.Adj a b := hab.elim (fun h ↦ Or.inr (Or.inl h)) (fun h ↦ Or.inr (Or.inr h))
        exact ⟨b, (SimpleGraph.mem_neighborFinset G' a b).mpr habG, by simp⟩
      · have hyb : (⟨y, hyv⟩ : V') ≠ b := fun h ↦ hnab ((congrArg Subtype.val h) ▸ hay)
        exact ⟨⟨y, hyv⟩, (SimpleGraph.mem_neighborFinset G' a ⟨y, hyv⟩).mpr (Or.inl hay),
          by simp [hyb]⟩
  have hdeg'_eq : ∀ a : V', G'.degree a = G.degree a.1 := fun a ↦ by
    by_cases hau : a = u'
    · subst hau; exact hdeg'_end u' w' (Or.inl ⟨rfl, rfl⟩) hvu hadj_uw
    by_cases haw : a = w'
    · subst haw; exact hdeg'_end w' u' (Or.inr ⟨rfl, rfl⟩) hvw (fun h ↦ hadj_uw h.symm)
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun b _ ↦ b.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    · intro b hb; rw [SimpleGraph.mem_neighborFinset] at hb ⊢
      rcases hb with hG | ⟨h, _⟩ | ⟨h, _⟩
      · exact hG
      · exact (hau h).elim
      · exact (haw h).elim
    · intro y hy
      have hay : G.Adj a.1 y := (SimpleGraph.mem_neighborFinset G a.1 y).mp hy
      have hyv : y ≠ v := by
        intro hyv; subst y
        have ha_in : a.1 ∈ ({u, w} : Finset (Fin n)) :=
          hNv ▸ (SimpleGraph.mem_neighborFinset G v a.1).mpr hay.symm
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
        rcases ha_in with h1 | h2
        · exact hau (Subtype.ext h1)
        · exact haw (Subtype.ext h2)
      exact ⟨⟨y, hyv⟩, (SimpleGraph.mem_neighborFinset G' a ⟨y, hyv⟩).mpr (Or.inl hay), rfl⟩
  have hcardV' : 2 ≤ Fintype.card V' := by
    have hpair : ({u', w'} : Finset V').card = 2 :=
      Finset.card_pair fun h ↦ huw_ne (congrArg Subtype.val h)
    exact hpair ▸ Finset.card_le_univ _
  have hn₂' : (Finset.univ.filter fun a : V' ↦ G'.degree a = 2).card = k := by
    have hbij : (Finset.univ.filter fun a : V' ↦ G'.degree a = 2).card =
        ((Finset.univ.filter fun x : Fin n ↦ G.degree x = 2).erase v).card :=
      Finset.card_bij (fun a _ ↦ a.1)
        (fun a ha ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdeg'_eq a] at ha
          exact Finset.mem_erase.mpr ⟨a.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun x hx ↦ by
          obtain ⟨hxv, hx2⟩ := Finset.mem_erase.mp hx
          exact ⟨⟨x, hxv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hdeg'_eq ⟨x, hxv⟩).trans (Finset.mem_filter.mp hx2).2⟩, rfl⟩)
    rw [hbij, Finset.card_erase_of_mem hv2, hn₂]; omega
  have hS3' : (deg3Vertices G').card = (deg3Vertices G).card :=
    Finset.card_bij (fun a _ ↦ a.1)
      (fun a ha ↦ by
        simp only [mem_deg3Vertices, hdeg'_eq a] at ha ⊢
        exact ha)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ by
        have hx3 := mem_deg3Vertices.mp hx
        have hxv : x ≠ v := fun h ↦ by subst h; omega
        exact ⟨⟨x, hxv⟩, mem_deg3Vertices.mpr ((hdeg'_eq ⟨x, hxv⟩).symm ▸ hx3), rfl⟩)
  have hIH := deg3_bound_of_iso_fin G' hG'_conn hcardV' k hn₂' ih
  rw [hS3'] at hIH
  obtain ⟨T', instT', ⟨hT'le, hT'tree⟩, hT'card⟩ :=
    exists_spanningTree_card_leaves_eq_maxLeafNum hG'_conn
  have hV'c : Fintype.card V' + 1 = Fintype.card (Fin n) := by
    have := Fintype.card_subtype_compl (fun x : Fin n ↦ x = v)
    simp [V'] at this ⊢; omega
  have hM_ge : (leaves T').card ≤ maxLeafNum G := by
    by_cases huwT' : T'.Adj u' w'
    · let T : SimpleGraph (Fin n) :=
        { Adj := fun x y ↦
            (∃ (hx : x ≠ v) (hy : y ≠ v), T'.Adj ⟨x, hx⟩ ⟨y, hy⟩ ∧
              ¬(x = u ∧ y = w) ∧ ¬(x = w ∧ y = u)) ∨
            (x = v ∧ (y = u ∨ y = w)) ∨ (y = v ∧ (x = u ∨ x = w))
          symm := ⟨fun x y h ↦ by
            rcases h with ⟨hx, hy, hT, h1, h2⟩ | h | h
            · exact Or.inl ⟨hy, hx, hT.symm, fun ⟨a, b⟩ ↦ h2 ⟨b, a⟩, fun ⟨a, b⟩ ↦ h1 ⟨b, a⟩⟩
            · exact Or.inr (Or.inr h)
            · exact Or.inr (Or.inl h)⟩
          loopless := ⟨fun x h ↦ by
            rcases h with ⟨_, _, hT, _, _⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
            · exact T'.loopless.irrefl _ hT
            · exact huv_ne rfl
            · exact hwv_ne rfl
            · exact huv_ne rfl
            · exact hwv_ne rfl⟩ }
      have hTle : T ≤ G := fun x y h ↦ by
        rcases h with ⟨_, _, hT, h1, h2⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
        · exact (hT'le hT).elim id fun h' ↦ h'.elim
            (fun ⟨ha, hb⟩ ↦ (h1 ⟨congrArg Subtype.val ha, congrArg Subtype.val hb⟩).elim)
            (fun ⟨ha, hb⟩ ↦ (h2 ⟨congrArg Subtype.val ha, congrArg Subtype.val hb⟩).elim)
        · exact hvu
        · exact hvw
        · exact hvu.symm
        · exact hvw.symm
      have hTtree : T.IsTree := by
        refine (SimpleGraph.isTree_iff_connected_and_card (G := T)).mpr ⟨?_, ?_⟩
        · have hlift_adj : ∀ a b : V', T'.Adj a b → T.Reachable a.1 b.1 := fun a b hab ↦ by
            by_cases h1 : a = u' ∧ b = w'
            · rcases h1 with ⟨rfl, rfl⟩
              exact (SimpleGraph.Adj.reachable (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩))).trans
                (SimpleGraph.Adj.reachable (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)))
            by_cases h2 : a = w' ∧ b = u'
            · rcases h2 with ⟨rfl, rfl⟩
              exact (SimpleGraph.Adj.reachable (Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩))).trans
                (SimpleGraph.Adj.reachable (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)))
            · exact SimpleGraph.Adj.reachable (Or.inl ⟨a.2, b.2, hab,
                fun ⟨ha, hb⟩ ↦ h1 ⟨Subtype.ext ha, Subtype.ext hb⟩,
                fun ⟨ha, hb⟩ ↦ h2 ⟨Subtype.ext ha, Subtype.ext hb⟩⟩)
          have hlift_reach : ∀ a b : V', T.Reachable a.1 b.1 := fun a b ↦ by
            obtain ⟨p⟩ := hT'tree.connected a b
            induction p with
            | nil => exact SimpleGraph.Reachable.refl _
            | cons h _ ihp => exact (hlift_adj _ _ h).trans ihp
          have : Nonempty (Fin n) := ⟨v⟩
          refine ⟨fun x y ↦ ?_⟩
          have hto_u : ∀ z : Fin n, T.Reachable z u := fun z ↦ by
            by_cases hzv : z = v
            · subst z; exact SimpleGraph.Adj.reachable (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
            · exact hlift_reach ⟨z, hzv⟩ u'
          exact (hto_u x).trans (hto_u y).symm
        · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
          have hsplit : T.edgeFinset = insert s(v, u) (insert s(v, w)
              ((T'.edgeFinset.erase s(u', w')).image (Sym2.map Subtype.val))) := by
            ext e
            induction e using Sym2.ind with
            | _ x y =>
              simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_insert,
                Finset.mem_image, Finset.mem_erase, T]
              constructor
              · rintro (⟨hx, hy, hT, h1, h2⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩)
                · refine Or.inr (Or.inr ⟨s(⟨x, hx⟩, ⟨y, hy⟩), ⟨?_, hT⟩, rfl⟩)
                  intro heq
                  rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
                  · exact h1 ⟨congrArg Subtype.val ha, congrArg Subtype.val hb⟩
                  · exact h2 ⟨congrArg Subtype.val ha, congrArg Subtype.val hb⟩
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inl Sym2.eq_swap
                · exact Or.inr (Or.inl Sym2.eq_swap)
              · rintro (heq | heq | ⟨e', ⟨hne, hT⟩, heq⟩)
                · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
                  · exact Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)
                · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)
                  · exact Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩)
                · induction e' using Sym2.ind with
                  | _ a b =>
                    change s(a.1, b.1) = s(x, y) at heq
                    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · refine Or.inl ⟨a.2, b.2, hT, fun ⟨h1, h2⟩ ↦ hne ?_, fun ⟨h1, h2⟩ ↦ hne ?_⟩
                      · exact congrArg₂ (fun p q ↦ s(p, q)) (Subtype.ext h1) (Subtype.ext h2)
                      · rw [Sym2.eq_swap]
                        exact congrArg₂ (fun p q ↦ s(p, q)) (Subtype.ext h2) (Subtype.ext h1)
                    · refine Or.inl ⟨b.2, a.2, hT.symm, fun ⟨h1, h2⟩ ↦ hne ?_,
                        fun ⟨h1, h2⟩ ↦ hne ?_⟩
                      · rw [Sym2.eq_swap]
                        exact congrArg₂ (fun p q ↦ s(p, q)) (Subtype.ext h1) (Subtype.ext h2)
                      · exact congrArg₂ (fun p q ↦ s(p, q)) (Subtype.ext h2) (Subtype.ext h1)
          have hnot_img : ∀ z : Fin n, s(v, z) ∉
              (T'.edgeFinset.erase s(u', w')).image (Sym2.map Subtype.val) := by
            intro z hm; obtain ⟨e', -, heq⟩ := Finset.mem_image.mp hm
            induction e' using Sym2.ind with
            | _ a b =>
              change s(a.1, b.1) = s(v, z) at heq
              rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact a.2 h1
              · exact b.2 h2
          have hne_vu_vw : s(v, u) ≠ s(v, w) := by
            intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact huw_ne h2
            · exact hwv_ne h1.symm
          have hcard_T' := hT'tree.card_edgeFinset
          have hpos : 1 ≤ T'.edgeFinset.card :=
            Finset.card_pos.mpr ⟨s(u', w'), SimpleGraph.mem_edgeFinset.mpr huwT'⟩
          rw [hsplit, Finset.card_insert_of_notMem (by simp [hne_vu_vw, hnot_img u]),
            Finset.card_insert_of_notMem (hnot_img w),
            Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
            Finset.card_erase_of_mem (SimpleGraph.mem_edgeFinset.mpr huwT')]
          omega
      have hdegT_end : ∀ (a b : V'), ((a = u' ∧ b = w') ∨ (a = w' ∧ b = u')) →
          T.degree a.1 = T'.degree a := by
        intro a b hab
        simp only [← SimpleGraph.card_neighborFinset_eq_degree]
        have hTab : T'.Adj a b := by
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact huwT'
          · exact huwT'.symm
        have hnotb : b.1 ∉ T.neighborFinset a.1 := by
          rw [SimpleGraph.mem_neighborFinset]
          rintro (⟨_, _, _, h1, h2⟩ | ⟨h, _⟩ | ⟨h, _⟩)
          · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact h1 ⟨rfl, rfl⟩
            · exact h2 ⟨rfl, rfl⟩
          · exact a.2 h
          · exact b.2 h
        refine Finset.card_bij (fun y _ ↦ if hy : y = v then b else ⟨y, hy⟩) ?_ ?_ ?_
        · intro y hy
          have hay := (SimpleGraph.mem_neighborFinset T a.1 y).mp hy
          rw [SimpleGraph.mem_neighborFinset]
          split_ifs with hyv
          · exact hTab
          · rcases hay with ⟨_, _, hT', _, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
            · exact hT'
            · exact (a.2 h).elim
            · exact (hyv h).elim
        · intro y₁ hy₁ y₂ hy₂ heq
          split_ifs at heq with h1 h2
          · exact h1.trans h2.symm
          · exact (hnotb ((congrArg Subtype.val heq).symm ▸ hy₂)).elim
          · exact (hnotb ((congrArg Subtype.val heq) ▸ hy₁)).elim
          · exact congrArg Subtype.val heq
        · intro c hc
          have hac := (SimpleGraph.mem_neighborFinset T' a c).mp hc
          by_cases hcb : c = b
          · subst hcb
            have hTva : T.Adj a.1 v := by
              rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)
              · exact Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩)
            exact ⟨v, (SimpleGraph.mem_neighborFinset T a.1 v).mpr hTva, by simp⟩
          · refine ⟨c.1, (SimpleGraph.mem_neighborFinset T a.1 c.1).mpr
              (Or.inl ⟨a.2, c.2, hac, ?_, ?_⟩), by simp [c.2]⟩
            · rintro ⟨h1, h2⟩
              rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hcb (Subtype.ext h2)
              · exact huw_ne h1.symm
            · rintro ⟨h1, h2⟩
              rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact huw_ne h1
              · exact hcb (Subtype.ext h2)
      have hdegT_eq : ∀ a : V', T.degree a.1 = T'.degree a := fun a ↦ by
        by_cases hau : a = u'
        · subst hau; exact hdegT_end u' w' (Or.inl ⟨rfl, rfl⟩)
        by_cases haw : a = w'
        · subst haw; exact hdegT_end w' u' (Or.inr ⟨rfl, rfl⟩)
        simp only [← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun y hy ↦ ⟨y, by
            intro hyv; subst y
            rcases (SimpleGraph.mem_neighborFinset T a.1 v).mp hy with
              ⟨_, hy', _, _, _⟩ | ⟨h, _⟩ | ⟨_, h1 | h2⟩
            · exact hy' rfl
            · exact a.2 h
            · exact hau (Subtype.ext h1)
            · exact haw (Subtype.ext h2)⟩) ?_ (fun _ _ _ _ h ↦ congrArg Subtype.val h) ?_
        · intro y hy; rw [SimpleGraph.mem_neighborFinset] at hy ⊢
          rcases hy with ⟨_, _, hT', _, _⟩ | ⟨h, _⟩ | ⟨_, h1 | h2⟩
          · exact hT'
          · exact (a.2 h).elim
          · exact (hau (Subtype.ext h1)).elim
          · exact (haw (Subtype.ext h2)).elim
        · intro b hb
          exact ⟨b.1, (SimpleGraph.mem_neighborFinset T a.1 b.1).mpr
            (Or.inl ⟨a.2, b.2, (SimpleGraph.mem_neighborFinset T' a b).mp hb,
              fun ⟨h, _⟩ ↦ hau (Subtype.ext h), fun ⟨h, _⟩ ↦ haw (Subtype.ext h)⟩), rfl⟩
      have hle_leaves : (leaves T').card ≤ (leaves T).card :=
        Finset.card_le_card_of_injOn Subtype.val
          (fun a ha ↦ by rw [Finset.mem_coe, mem_leaves, hdegT_eq a]; exact mem_leaves.mp ha)
          (fun _ _ _ _ h ↦ Subtype.ext h)
      exact hle_leaves.trans (leaves_card_le_maxLeafNum ⟨hTle, hTtree⟩)
    · let T : SimpleGraph (Fin n) :=
        { Adj := fun x y ↦
            (∃ (hx : x ≠ v) (hy : y ≠ v), T'.Adj ⟨x, hx⟩ ⟨y, hy⟩) ∨
            (x = v ∧ y = u) ∨ (y = v ∧ x = u)
          symm := ⟨fun x y h ↦ by
            rcases h with ⟨hx, hy, hT⟩ | h | h
            · exact Or.inl ⟨hy, hx, hT.symm⟩
            · exact Or.inr (Or.inr h)
            · exact Or.inr (Or.inl h)⟩
          loopless := ⟨fun x h ↦ by
            rcases h with ⟨_, _, hT⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact T'.loopless.irrefl _ hT
            · exact huv_ne rfl
            · exact huv_ne rfl⟩ }
      have hTle : T ≤ G := fun x y h ↦ by
        rcases h with ⟨_, _, hT⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases hT'le hT with hG | ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact hG
          · exact (huwT' (ha ▸ hb ▸ hT)).elim
          · exact (huwT' (ha ▸ hb ▸ hT.symm)).elim
        · exact hvu
        · exact hvu.symm
      have hTtree : T.IsTree := by
        refine (SimpleGraph.isTree_iff_connected_and_card (G := T)).mpr ⟨?_, ?_⟩
        · have hlift : ∀ a b : V', T.Reachable a.1 b.1 := fun a b ↦ by
            obtain ⟨p⟩ := hT'tree.connected a b
            induction p with
            | nil => exact SimpleGraph.Reachable.refl _
            | @cons x y z hxy _ ihp =>
              exact (SimpleGraph.Adj.reachable (Or.inl ⟨x.2, y.2, hxy⟩)).trans ihp
          have : Nonempty (Fin n) := ⟨v⟩
          refine ⟨fun x y ↦ ?_⟩
          have hto_u : ∀ z : Fin n, T.Reachable z u := fun z ↦ by
            by_cases hzv : z = v
            · subst z; exact SimpleGraph.Adj.reachable (Or.inr (Or.inl ⟨rfl, rfl⟩))
            · exact hlift ⟨z, hzv⟩ u'
          exact (hto_u x).trans (hto_u y).symm
        · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
          have hedge : T.edgeFinset =
              insert s(v, u) (T'.edgeFinset.image (Sym2.map Subtype.val)) := by
            ext e
            induction e using Sym2.ind with
            | _ x y =>
              simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_insert,
                Finset.mem_image, T]
              constructor
              · rintro (⟨hx, hy, hT⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                · exact Or.inr ⟨s(⟨x, hx⟩, ⟨y, hy⟩), hT, rfl⟩
                · exact Or.inl rfl
                · exact Or.inl Sym2.eq_swap
              · rintro (heq | ⟨e', hT, heq⟩)
                · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
                  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
                · induction e' using Sym2.ind with
                  | _ a b =>
                    change s(a.1, b.1) = s(x, y) at heq
                    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact Or.inl ⟨a.2, b.2, hT⟩
                    · exact Or.inl ⟨b.2, a.2, hT.symm⟩
          have hnot : s(v, u) ∉ T'.edgeFinset.image (Sym2.map Subtype.val) := by
            intro hm; obtain ⟨e', -, heq⟩ := Finset.mem_image.mp hm
            induction e' using Sym2.ind with
            | _ a b =>
              change s(a.1, b.1) = s(v, u) at heq
              rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact a.2 h1
              · exact b.2 h2
          rw [hedge, Finset.card_insert_of_notMem hnot,
            Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
          have hcard_T' := hT'tree.card_edgeFinset; omega
      have hTdeg_v : T.degree v = 1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hnb : T.neighborFinset v = {u} := by
          ext y
          rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
          constructor
          · rintro (⟨h, _, _⟩ | ⟨_, rfl⟩ | ⟨_, h⟩)
            · exact (h rfl).elim
            · rfl
            · exact (huv_ne h.symm).elim
          · rintro rfl; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        rw [hnb, Finset.card_singleton]
      have hTdeg_other : ∀ a : V', a ≠ u' → T.degree a.1 = T'.degree a := fun a hau ↦ by
        rw [← SimpleGraph.card_neighborFinset_eq_degree,
          ← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun y hy ↦ ⟨y, fun hyv ↦ by
            subst y
            rcases (SimpleGraph.mem_neighborFinset T a.1 v).mp hy with
              ⟨_, hy', _⟩ | ⟨h, _⟩ | ⟨_, h⟩
            · exact hy' rfl
            · exact a.2 h
            · exact hau (Subtype.ext h)⟩) ?_ (fun _ _ _ _ h ↦ congrArg Subtype.val h) ?_
        · intro y hy; rw [SimpleGraph.mem_neighborFinset] at hy ⊢
          rcases hy with ⟨_, _, hT⟩ | ⟨h, _⟩ | ⟨_, h⟩
          · exact hT
          · exact (a.2 h).elim
          · exact (hau (Subtype.ext h)).elim
        · intro b hb
          exact ⟨b.1, (SimpleGraph.mem_neighborFinset T a.1 b.1).mpr
            (Or.inl ⟨a.2, b.2, (SimpleGraph.mem_neighborFinset T' a b).mp hb⟩), rfl⟩
      have hle_leaves : (leaves T').card ≤ (leaves T).card := by
        have hsub : insert v (((leaves T').erase u').image Subtype.val) ⊆ leaves T := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact mem_leaves.mpr hTdeg_v
          · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx'
            obtain ⟨hau, haL⟩ := Finset.mem_erase.mp ha
            rw [mem_leaves, hTdeg_other a hau]; exact mem_leaves.mp haL
        have hnotv : v ∉ ((leaves T').erase u').image Subtype.val := fun hm ↦ by
          obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hm; exact a.2 ha
        have hinj : ((leaves T').erase u').card + 1 ≤ (leaves T).card := by
          have := Finset.card_le_card hsub
          rwa [Finset.card_insert_of_notMem hnotv,
            Finset.card_image_of_injective _ Subtype.val_injective] at this
        have h1 : (leaves T').card ≤ ((leaves T').erase u').card + 1 := by
          by_cases huL : u' ∈ leaves T'
          · rw [Finset.card_erase_of_mem huL]
            have := Finset.card_pos.mpr ⟨u', huL⟩; omega
          · rw [Finset.erase_eq_of_notMem huL]; omega
        omega
      exact hle_leaves.trans (leaves_card_le_maxLeafNum ⟨hTle, hTtree⟩)
  rw [← hT'card] at hIH
  omega

/-- Inductive proof of Lemma 3 (`main.tex:622-662`) on `Fin n` by induction on `n₂`. -/
private lemma deg3_bound_fin : ∀ (n₂ : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → 2 ≤ n → (Finset.univ.filter fun v : Fin n ↦ G.degree v = 2).card = n₂ →
    (deg3Vertices G).card + 8 ≤ 8 * maxLeafNum G := by
  intro n₂
  induction n₂ with
  | zero =>
    intro n G _ hconn hcard hn₂
    have hno2 : ∀ v : Fin n, G.degree v ≠ 2 := fun v hv ↦ by
      have hpos : 0 < (Finset.univ.filter fun x : Fin n ↦ G.degree x = 2).card :=
        Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
      omega
    exact deg3_bound_of_no_deg2 G hconn hcard hno2
  | succ k ih =>
    intro n G _ hconn hcard hn₂
    classical
    obtain ⟨v, hv2⟩ := Finset.card_pos.mp
      (show 0 < (Finset.univ.filter fun x : Fin n ↦ G.degree x = 2).card by omega)
    have hdv : G.degree v = 2 := (Finset.mem_filter.mp hv2).2
    have hcard_nb : (G.neighborFinset v).card = 2 := by
      rwa [SimpleGraph.card_neighborFinset_eq_degree]
    obtain ⟨u, w, huw_ne, hNv⟩ := Finset.card_eq_two.mp hcard_nb
    have hvu : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp (by simp [hNv])
    have hvw : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp (by simp [hNv])
    by_cases hadj_uw : G.Adj u w
    · exact deg3_step_triangle G hconn hcard hn₂ hv2 hdv hcard_nb huw_ne hNv
        hvu.ne.symm hvw.ne.symm hadj_uw ih
    · exact deg3_step_non_triangle G hconn hn₂ hv2 hdv huw_ne hNv hvu hvw
        hvu.ne.symm hvw.ne.symm hadj_uw ih

/-- **Lemma 3** (`\label{lemma:maxleaf}`, `main.tex:594-598`): every finite connected graph `G`
on `|V| ≥ 2` vertices with `n₃ = (deg3Vertices G).card` vertices of degree at least `3` has a
spanning tree with at least `n₃ / 8 + 1` leaves (`(deg3Vertices G).card + 8 ≤ 8 * maxLeafNum G`). -/
theorem maxLeafNum_ge_deg3_div_eight_add_one {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    (deg3Vertices G).card + 8 ≤ 8 * maxLeafNum G := by
  classical
  exact deg3_bound_of_iso_fin G hconn hcard _ rfl
    (fun H _ hH h2 hn₂ ↦ deg3_bound_fin _ H hH h2 hn₂)

end DegreeThreeBound

end Papers.arxiv_0902_3485
