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

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Problems.IndependentSet.Sparse
public import CslibFrontier.Computability.Complexity.Problems.ThreeSATThree
public import CslibFrontier.Computability.Complexity.Problems.VertexCover
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Maximum-Degree-`4` Bound for `3SAT-3` and Exact `4`-Regularization

This module provides the degree-`4` regularization bridge needed for Theorem 2
(`\label{lem:twocoupon}`, `main.tex:1138-1140`) after repairing the `d`-regularity hypothesis of
Lemma 8 (`main.tex:1042, 1126-1128`):

1. On any `3SAT-3` formula `φ` (clauses of length `≤ 3`, each variable occurring `≤ 3` times),
   every vertex of `(SAT.toSparseIndependentSet φ).graph.induced` has degree at most `4`.
2. Given any graph `H : Cslib.Complexity.Graph` of maximum degree at most `4`, `fourRegularize H`
   constructs in polynomial time an exact `4`-regular graph `H'` using two disjoint copies of `H`
   and `M = ∑_i (4 - deg_H(i))` copies of the 7-vertex gadget `K_{3,4} + (2,3)` whose attachment
   ports are vertices `0` and `1` (one to each copy of `v_i`).
3. Because `{0, 1, 2, 3}` is a minimum vertex cover of size `4` in `K_{3,4} + (2,3)` that already
   covers both attachment ports, the vertex cover number transforms identically as
   `H'.vertexCoverNum = 2 * H.vertexCoverNum + 4 * M`.

## Main definitions

* `Papers.arxiv_0902_3485.FourRegularize.vertexDeg`: executable degree of the `i`-th distinct
  vertex of `H`.
* `Papers.arxiv_0902_3485.FourRegularize.totalDeficit`: total number `M = ∑_i (4 - deg_H(i))`
  of 7-vertex gadgets attached to `H`.
* `Papers.arxiv_0902_3485.FourRegularize.fourRegularize`: polynomial-time `4`-regularization
  map `Cslib.Complexity.Graph → Cslib.Complexity.Graph`.

## Main results

* `Papers.arxiv_0902_3485.sparseIndependentSet_deg_le_four`: every vertex of
  `(SAT.toSparseIndependentSet φ).graph.induced` has degree `≤ 4` on `3SAT-3` syntax.
* `Papers.arxiv_0902_3485.FourRegularize.fourRegularize_degree_eq_four`: exact `4`-regularity
  of `(fourRegularize H).induced` whenever `H.induced` has maximum degree `≤ 4`.
* `Papers.arxiv_0902_3485.FourRegularize.fourRegularize_vertexCoverNum`: exact vertex cover
  identity `(fourRegularize H).vertexCoverNum = 2 * H.vertexCoverNum + 4 * totalDeficit H`.
* `Papers.arxiv_0902_3485.FourRegularize.computableInPolyTime_fourRegularize`: polynomial-time
  computability of `fourRegularize`.
-/

public section

namespace Papers.arxiv_0902_3485

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-! ### Degree Bound `≤ 4` on `SAT.toSparseIndependentSet` for `3SAT-3` -/

/-- On any CNF formula with clause width `≤ 3` and at most `3` occurrences per variable, every
vertex of `(SAT.toSparseIndependentSet φ).graph.induced` has degree at most `4`. -/
theorem sparseIndependentSet_deg_le_four (φ : CNF ℕ)
    (hw : ∀ c ∈ φ, c.length ≤ 3) (ho : ∀ v : ℕ, φ.vars.count v ≤ 3)
    (v : {u // u ∈ (SAT.toSparseIndependentSet φ).graph.vertices}) :
    (SAT.toSparseIndependentSet φ).graph.induced.degree v ≤ 4 := by
  classical
  let G := (SAT.toSparseIndependentSet φ).graph
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hv_mem : v.1 ∈ SAT.SparseIndependentSet.vertices φ := v.2
  rcases SAT.SparseIndependentSet.mem_vertices.mp hv_mem with
    ⟨x, hx, b, hveq⟩ | ⟨i, hi, j, hj, hveq⟩
  · -- Literal vertex `literalVertex φ (x, b)`: `1` literal neighbor + `≤ φ.vars.count x ≤ 3`
    -- conflict neighbors.
    let occX : List (Occurrence ℕ) := (occurrences φ).filter fun o ↦ o.lit.1 == x
    have hoccX_len : occX.length ≤ 3 := by
      have hcnt_gen : ∀ l : List (Occurrence ℕ),
          (l.filter fun o ↦ o.lit.1 == x).length = (l.map fun o ↦ o.lit.1).count x := by
        intro l
        induction l with
        | nil => simp
        | cons o t ih =>
          by_cases h : o.lit.1 = x <;> simp [h, ih]
      have hcnt : occX.length = φ.vars.count x := by
        rw [← map_occurrences φ]
        exact hcnt_gen (occurrences φ)
      have := ho x
      omega
    let S : Finset ℕ := insert (SAT.SparseIndependentSet.literalVertex φ (x, !b))
      (occX.map fun o ↦ SAT.SparseIndependentSet.occurrenceVertex o.clause o.pos).toFinset
    have hsub : (G.induced.neighborFinset v).image Subtype.val ⊆ S := by
      intro w hw_img
      obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hw_img
      have hadj : G.toSimpleGraph.Adj v.1 w'.1 :=
        Graph.induced_adj.mp ((SimpleGraph.mem_neighborFinset G.induced v w').mp hw')
      obtain ⟨hne, hedge⟩ := Graph.toSimpleGraph_adj.mp hadj
      have hpair : ∀ {u₁ u₂}, u₁ = SAT.SparseIndependentSet.literalVertex φ (x, b) →
          u₁ ≠ u₂ → (u₁, u₂) ∈ SAT.SparseIndependentSet.edges φ ∨
            (u₂, u₁) ∈ SAT.SparseIndependentSet.edges φ → u₂ ∈ S := by
        intro u₁ u₂ hu₁ hu_ne hmem
        simp only [SAT.SparseIndependentSet.edges, List.mem_append] at hmem
        rcases hmem with ((h | h) | h) | ((h | h) | h)
        · obtain ⟨y, hy, hpair⟩ := SAT.SparseIndependentSet.mem_literalEdges.mp h
          simp only [Prod.mk.injEq] at hpair
          have hxy := (SAT.SparseIndependentSet.literalVertex_inj hx).mp (hu₁.symm.trans hpair.1)
          rcases hxy with ⟨rfl, rfl⟩
          rw [hpair.2]; simp [S]
        · obtain ⟨i', _, j', _, j'', _, hpair⟩ := SAT.SparseIndependentSet.mem_cliqueEdges.mp h
          exact absurd (hu₁.symm.trans (Prod.mk.inj hpair).1)
            (SAT.SparseIndependentSet.literalVertex_ne_occurrenceVertex _ _ _)
        · obtain ⟨i', _, j', _, hpair⟩ := SAT.SparseIndependentSet.mem_conflictEdges.mp h
          exact absurd (hu₁.symm.trans (Prod.mk.inj hpair).1)
            (SAT.SparseIndependentSet.literalVertex_ne_occurrenceVertex _ _ _)
        · obtain ⟨y, hy, hpair⟩ := SAT.SparseIndependentSet.mem_literalEdges.mp h
          simp only [Prod.mk.injEq] at hpair
          have hxy := (SAT.SparseIndependentSet.literalVertex_inj hx).mp (hu₁.symm.trans hpair.2)
          rcases hxy with ⟨rfl, rfl⟩
          rw [hpair.1]; simp [S]
        · obtain ⟨i', _, j', _, j'', _, hpair⟩ := SAT.SparseIndependentSet.mem_cliqueEdges.mp h
          exact absurd (hu₁.symm.trans (Prod.mk.inj hpair).2)
            (SAT.SparseIndependentSet.literalVertex_ne_occurrenceVertex _ _ _)
        · obtain ⟨i', hi', j', hj', hpair⟩ := SAT.SparseIndependentSet.mem_conflictEdges.mp h
          simp only [Prod.mk.injEq] at hpair
          have hxy := (SAT.SparseIndependentSet.literalVertex_inj hx).mp (hu₁.symm.trans hpair.2)
          refine Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ?_))
          refine ⟨⟨i', j', φ[i'][j']⟩, List.mem_filter.mpr ⟨mem_occurrences.mpr ⟨hi', hj', rfl⟩,
            by simp [hxy.1]⟩, hpair.1.symm⟩
      exact hpair hveq hne hedge
    have hcard_le : (G.induced.neighborFinset v).card ≤ S.card := by
      rw [← Finset.card_image_of_injective _ Subtype.val_injective]
      exact Finset.card_le_card hsub
    have hS_le : S.card ≤ 4 := by
      have h1 := Finset.card_insert_le (SAT.SparseIndependentSet.literalVertex φ (x, !b))
        (occX.map fun o ↦ SAT.SparseIndependentSet.occurrenceVertex o.clause o.pos).toFinset
      have h2 := List.toFinset_card_le
        (occX.map fun o ↦ SAT.SparseIndependentSet.occurrenceVertex o.clause o.pos)
      rw [List.length_map] at h2
      exact h1.trans (by omega)
    exact hcard_le.trans hS_le
  · -- Occurrence vertex `occurrenceVertex i j`: `≤ 2` clique neighbors + `1` conflict neighbor.
    let S : Finset ℕ :=
      insert (SAT.SparseIndependentSet.literalVertex φ (φ[i][j].1, !φ[i][j].2))
        (((Finset.range φ[i].length).erase j).image (SAT.SparseIndependentSet.occurrenceVertex i))
    have hsub : (G.induced.neighborFinset v).image Subtype.val ⊆ S := by
      intro w hw_img
      obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hw_img
      have hadj : G.toSimpleGraph.Adj v.1 w'.1 :=
        Graph.induced_adj.mp ((SimpleGraph.mem_neighborFinset G.induced v w').mp hw')
      obtain ⟨hne, hedge⟩ := Graph.toSimpleGraph_adj.mp hadj
      simp only [G, SAT.toSparseIndependentSet, SAT.SparseIndependentSet.edges,
        List.mem_append] at hedge
      rcases hedge with ((h | h) | h) | ((h | h) | h)
      · obtain ⟨y, _, hpair⟩ := SAT.SparseIndependentSet.mem_literalEdges.mp h
        exact absurd ((Prod.mk.inj hpair).1.symm.trans hveq)
          (SAT.SparseIndependentSet.literalVertex_ne_occurrenceVertex _ _ _)
      · obtain ⟨i', hi', j₁, hj₁, j₂, hj₂, hpair⟩ := SAT.SparseIndependentSet.mem_cliqueEdges.mp h
        simp only [Prod.mk.injEq] at hpair
        obtain ⟨rfl, rfl⟩ :=
          SAT.SparseIndependentSet.occurrenceVertex_inj.mp (hveq.symm.trans hpair.1)
        have hjne : j₂ ≠ j := fun hjeq ↦ hne (by rw [hveq, hpair.2, hjeq])
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨j₂, Finset.mem_erase.mpr ⟨hjne, Finset.mem_range.mpr hj₂⟩, hpair.2.symm⟩)
      · obtain ⟨i', hi', j', hj', hpair⟩ := SAT.SparseIndependentSet.mem_conflictEdges.mp h
        simp only [Prod.mk.injEq] at hpair
        obtain ⟨rfl, rfl⟩ :=
          SAT.SparseIndependentSet.occurrenceVertex_inj.mp (hveq.symm.trans hpair.1)
        rw [hpair.2]; exact Finset.mem_insert_self _ _
      · obtain ⟨y, _, hpair⟩ := SAT.SparseIndependentSet.mem_literalEdges.mp h
        exact absurd ((Prod.mk.inj hpair).2.symm.trans hveq)
          (SAT.SparseIndependentSet.literalVertex_ne_occurrenceVertex _ _ _)
      · obtain ⟨i', hi', j₁, hj₁, j₂, hj₂, hpair⟩ := SAT.SparseIndependentSet.mem_cliqueEdges.mp h
        simp only [Prod.mk.injEq] at hpair
        obtain ⟨rfl, rfl⟩ :=
          SAT.SparseIndependentSet.occurrenceVertex_inj.mp (hveq.symm.trans hpair.2)
        have hjne : j₁ ≠ j := fun hjeq ↦ hne (by rw [hveq, hpair.1, hjeq])
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨j₁, Finset.mem_erase.mpr ⟨hjne, Finset.mem_range.mpr hj₁⟩, hpair.1.symm⟩)
      · obtain ⟨i', _, j', _, hpair⟩ := SAT.SparseIndependentSet.mem_conflictEdges.mp h
        exact absurd ((Prod.mk.inj hpair).2.symm.trans hveq)
          (SAT.SparseIndependentSet.literalVertex_ne_occurrenceVertex _ _ _)
    have hcard_le : (G.induced.neighborFinset v).card ≤ S.card := by
      rw [← Finset.card_image_of_injective _ Subtype.val_injective]
      exact Finset.card_le_card hsub
    have hS_le : S.card ≤ 3 := by
      have hlen_c : φ[i].length ≤ 3 := hw φ[i] (List.getElem_mem hi)
      have h1 := Finset.card_insert_le
        (SAT.SparseIndependentSet.literalVertex φ (φ[i][j].1, !φ[i][j].2))
        (((Finset.range φ[i].length).erase j).image (SAT.SparseIndependentSet.occurrenceVertex i))
      have h2 : (((Finset.range φ[i].length).erase j).image
          (SAT.SparseIndependentSet.occurrenceVertex i)).card ≤
          ((Finset.range φ[i].length).erase j).card := Finset.card_image_le
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hj), Finset.card_range] at h2
      exact h1.trans (by omega)
    exact (hcard_le.trans hS_le).trans (by omega)

/-! ### Exact `4`-Regularization via Two Copies and the 7-Vertex Gadget `K_{3,4} + (2, 3)` -/

namespace FourRegularize

/-- Vertex label in copy `0` of `H`. -/
@[expose] def copy0 (i : ℕ) : ℕ := Nat.pair 0 i

/-- Vertex label in copy `1` of `H`. -/
@[expose] def copy1 (i : ℕ) : ℕ := Nat.pair 1 i

/-- Vertex label `j ∈ {0..6}` of the `r`-th `K_{3,4} + (2,3)` gadget attached to vertex `i`. -/
@[expose] def gad (i r j : ℕ) : ℕ := Nat.pair 2 (Nat.pair i (Nat.pair r j))

/-- Executable degree of the `i`-th distinct declared vertex of `H`. -/
def vertexDeg (H : Graph) (i : ℕ) : ℕ :=
  (H.distinctVertices.filter fun w ↦ H.adjBool (H.distinctVertices.getD i 0) w).length

/-- Number of `K_{3,4} + (2,3)` gadgets attached to vertex `i` (`4 - deg_H(i)`). -/
def deficit (H : Graph) (i : ℕ) : ℕ := 4 - vertexDeg H i

/-- Total number `M = ∑_i (4 - deg_H(i))` of 7-vertex gadgets added by `fourRegularize H`. -/
def totalDeficit (H : Graph) : ℕ :=
  ((List.range H.distinctVertices.length).flatMap fun i ↦ List.range (deficit H i)).length

/-- Declared vertices of `fourRegularize H` (listed without repetitions). -/
def regVertices (H : Graph) : List ℕ :=
  let n := H.distinctVertices.length
  (List.range n).map copy0 ++ (List.range n).map copy1 ++
    (List.range n).flatMap fun i ↦
      (List.range (deficit H i)).flatMap fun r ↦
        (List.range 7).map fun j ↦ gad i r j

/-- Fixed 13 internal edges of the 7-vertex gadget `K_{3,4} + (2, 3)`:
`{0, 1, 2, 3} × {4, 5, 6}` plus `(2, 3)`. -/
def gadgetInternalPairs : List (ℕ × ℕ) :=
  [(0, 4), (0, 5), (0, 6), (1, 4), (1, 5), (1, 6),
   (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (2, 3)]

/-- All edges of the `r`-th gadget attached to vertex `i` (2 attachment edges + 13 internal). -/
def gadgetEdges (i r : ℕ) : List (ℕ × ℕ) :=
  (copy0 i, gad i r 0) :: (copy1 i, gad i r 1) ::
    gadgetInternalPairs.map fun p ↦ (gad i r p.1, gad i r p.2)

/-- Declared edges of `fourRegularize H`. -/
def regEdges (H : Graph) : List (ℕ × ℕ) :=
  let vs := H.distinctVertices
  let n := vs.length
  let copyEdges : List (ℕ × ℕ) :=
    (List.range n).flatMap fun i ↦
      ((List.range n).filter fun i' ↦ decide (i < i') &&
        H.adjBool (vs.getD i 0) (vs.getD i' 0)).flatMap fun i' ↦
          [(copy0 i, copy0 i'), (copy1 i, copy1 i')]
  let gadAllEdges : List (ℕ × ℕ) :=
    (List.range n).flatMap fun i ↦
      (List.range (deficit H i)).flatMap fun r ↦ gadgetEdges i r
  copyEdges ++ gadAllEdges

/-- Polynomial-time `4`-regularization of a maximum-degree-`4` graph `H`. -/
def fourRegularize (H : Graph) : Graph :=
  ⟨regVertices H, regEdges H⟩

/-! ### Injectivity, Membership, Degree, and Vertex-Cover Lemmas -/

lemma copy0_inj {i₁ i₂ : ℕ} : copy0 i₁ = copy0 i₂ ↔ i₁ = i₂ := by
  simp [copy0, Nat.pair_eq_pair]

lemma copy1_inj {i₁ i₂ : ℕ} : copy1 i₁ = copy1 i₂ ↔ i₁ = i₂ := by
  simp [copy1, Nat.pair_eq_pair]

lemma gad_inj {i₁ r₁ j₁ i₂ r₂ j₂ : ℕ} :
    gad i₁ r₁ j₁ = gad i₂ r₂ j₂ ↔ i₁ = i₂ ∧ r₁ = r₂ ∧ j₁ = j₂ := by
  simp [gad, Nat.pair_eq_pair]

lemma copy0_ne_copy1 (i₁ i₂ : ℕ) : copy0 i₁ ≠ copy1 i₂ := by
  simp [copy0, copy1, Nat.pair_eq_pair]

lemma copy0_ne_gad (i₁ i₂ r j : ℕ) : copy0 i₁ ≠ gad i₂ r j := by
  simp [copy0, gad, Nat.pair_eq_pair]

lemma copy1_ne_gad (i₁ i₂ r j : ℕ) : copy1 i₁ ≠ gad i₂ r j := by
  simp [copy1, gad, Nat.pair_eq_pair]

/-- `vertexDeg H i` equals the degree of `H.vertexEquiv ⟨i, hi⟩` in `H.induced`. -/
theorem vertexDeg_eq_degree (H : Graph) {i : ℕ} (hi : i < H.distinctVertices.length) :
    vertexDeg H i = H.induced.degree (H.vertexEquiv ⟨i, hi⟩) := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, vertexDeg]
  have hnd : (H.distinctVertices.filter fun w ↦
      H.adjBool (H.distinctVertices.getD i 0) w).Nodup :=
    H.nodup_distinctVertices.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij (fun w hw ↦ ⟨w, Graph.mem_distinctVertices.mp
      (List.mem_filter.mp (List.mem_toFinset.mp hw)).1⟩) ?_
    (fun _ _ _ _ h ↦ congrArg Subtype.val h) ?_
  · intro w hw
    obtain ⟨hwV, hadj⟩ := List.mem_filter.mp (List.mem_toFinset.mp hw)
    rw [SimpleGraph.mem_neighborFinset, Graph.induced_adj, Graph.vertexEquiv_apply]
    exact (Graph.adjBool_eq_true_iff H _ _).mp hadj
  · intro w hw
    have hadj : H.toSimpleGraph.Adj (H.distinctVertices.getD i 0) w.1 := by
      have := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
      rwa [Graph.induced_adj, Graph.vertexEquiv_apply] at this
    exact ⟨w.1, List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨Graph.mem_distinctVertices.mpr w.2, (Graph.adjBool_eq_true_iff H _ _).mpr hadj⟩), rfl⟩

lemma mem_regVertices {H : Graph} {v : ℕ} :
    v ∈ (fourRegularize H).vertices ↔
      (∃ i < H.distinctVertices.length, v = copy0 i) ∨
      (∃ i < H.distinctVertices.length, v = copy1 i) ∨
      (∃ i < H.distinctVertices.length, ∃ r < deficit H i, ∃ j < 7, v = gad i r j) := by
  simp only [fourRegularize, regVertices, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_range]
  constructor
  · rintro ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, r, hr, j, hj, rfl⟩)
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, hi, r, hr, j, hj, rfl⟩)
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, r, hr, j, hj, rfl⟩)
    · exact Or.inl (Or.inl ⟨i, hi, rfl⟩)
    · exact Or.inl (Or.inr ⟨i, hi, rfl⟩)
    · exact Or.inr ⟨i, hi, r, hr, j, hj, rfl⟩

lemma nodup_regVertices (H : Graph) : (fourRegularize H).vertices.Nodup := by
  let n := H.distinctVertices.length
  have h1 : ((List.range n).map copy0).Nodup :=
    List.nodup_range.map fun _ _ h ↦ copy0_inj.mp h
  have h2 : ((List.range n).map copy1).Nodup :=
    List.nodup_range.map fun _ _ h ↦ copy1_inj.mp h
  have h3 : ((List.range n).flatMap fun i ↦
      (List.range (deficit H i)).flatMap fun r ↦
        (List.range 7).map fun j ↦ gad i r j).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun i _ ↦ ?_, ?_⟩
    · refine List.nodup_flatMap.mpr ⟨fun r _ ↦ ?_, ?_⟩
      · exact List.nodup_range.map fun _ _ h ↦ (gad_inj.mp h).2.2
      · exact List.nodup_range.imp fun hne v hv1 hv2 ↦ by
          obtain ⟨j₁, _, rfl⟩ := List.mem_map.mp hv1
          obtain ⟨j₂, _, heq⟩ := List.mem_map.mp hv2
          exact hne (gad_inj.mp heq.symm).2.1
    · exact List.nodup_range.imp fun hne v hv1 hv2 ↦ by
        obtain ⟨r₁, _, hv1⟩ := List.mem_flatMap.mp hv1
        obtain ⟨j₁, _, rfl⟩ := List.mem_map.mp hv1
        obtain ⟨r₂, _, hv2⟩ := List.mem_flatMap.mp hv2
        obtain ⟨j₂, _, heq⟩ := List.mem_map.mp hv2
        exact hne (gad_inj.mp heq.symm).1
  simp only [fourRegularize, regVertices]
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨h1, h2, ?_⟩, h3, ?_⟩
  · intro u hu v hv heq
    obtain ⟨i₁, _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨i₂, _, rfl⟩ := List.mem_map.mp hv
    exact copy0_ne_copy1 i₁ i₂ heq
  · intro u hu v hv heq
    obtain ⟨i₂, _, hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨r₂, _, hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨j₂, _, rfl⟩ := List.mem_map.mp hv
    rcases List.mem_append.mp hu with hu | hu
    · obtain ⟨i₁, _, rfl⟩ := List.mem_map.mp hu
      exact copy0_ne_gad i₁ i₂ r₂ j₂ heq
    · obtain ⟨i₁, _, rfl⟩ := List.mem_map.mp hu
      exact copy1_ne_gad i₁ i₂ r₂ j₂ heq

/-- Exact number of declared vertices of `fourRegularize H`: `2 * |V(H)| + 7 * M`. -/
theorem length_regVertices (H : Graph) :
    (fourRegularize H).distinctVertices.length =
      2 * H.distinctVertices.length + 7 * totalDeficit H := by
  rw [Graph.length_distinctVertices, List.toFinset_card_of_nodup (nodup_regVertices H)]
  simp only [fourRegularize, regVertices, totalDeficit, List.length_append, List.length_map,
    List.length_range, List.length_flatMap]
  have hsum : ∀ l : List ℕ, (l.map fun i ↦
      ((List.range (deficit H i)).map fun _ ↦ 7).sum).sum =
      7 * (l.map fun i ↦ deficit H i).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
      simp only [List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
      ring
  rw [hsum]
  ring

private lemma mem_gadgetInternalPairs_iff (a b : ℕ) :
    (a, b) ∈ gadgetInternalPairs ↔
      (a < 4 ∧ 4 ≤ b ∧ b < 7) ∨ (a = 2 ∧ b = 3) := by
  simp only [gadgetInternalPairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  omega

/-- Exact adjacency characterization in `(fourRegularize H).toSimpleGraph`. -/
lemma fourRegularize_adj_iff (H : Graph) (u v : ℕ) :
    (fourRegularize H).toSimpleGraph.Adj u v ↔
      (∃ i₁ < H.distinctVertices.length, ∃ i₂ < H.distinctVertices.length,
        H.toSimpleGraph.Adj (H.distinctVertices.getD i₁ 0) (H.distinctVertices.getD i₂ 0) ∧
        ((u = copy0 i₁ ∧ v = copy0 i₂) ∨ (u = copy1 i₁ ∧ v = copy1 i₂))) ∨
      (∃ i < H.distinctVertices.length, ∃ r < deficit H i,
        (u = copy0 i ∧ v = gad i r 0) ∨ (u = gad i r 0 ∧ v = copy0 i) ∨
        (u = copy1 i ∧ v = gad i r 1) ∨ (u = gad i r 1 ∧ v = copy1 i) ∨
        ∃ a b, ((a < 4 ∧ 4 ≤ b ∧ b < 7) ∨ (b < 4 ∧ 4 ≤ a ∧ a < 7) ∨
          (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)) ∧ u = gad i r a ∧ v = gad i r b) := by
  let vs := H.distinctVertices
  let n := vs.length
  have hmem_e : ∀ x y : ℕ, (x, y) ∈ regEdges H ↔
      (∃ i₁ < n, ∃ i₂ < n, i₁ < i₂ ∧
        H.toSimpleGraph.Adj (vs.getD i₁ 0) (vs.getD i₂ 0) ∧
        ((x = copy0 i₁ ∧ y = copy0 i₂) ∨ (x = copy1 i₁ ∧ y = copy1 i₂))) ∨
      (∃ i < n, ∃ r < deficit H i,
        (x = copy0 i ∧ y = gad i r 0) ∨ (x = copy1 i ∧ y = gad i r 1) ∨
        ∃ a b, ((a < 4 ∧ 4 ≤ b ∧ b < 7) ∨ (a = 2 ∧ b = 3)) ∧
          x = gad i r a ∧ y = gad i r b) := by
    intro x y
    simp only [regEdges, gadgetEdges, List.mem_append, List.mem_flatMap, List.mem_filter,
      List.mem_range, Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff,
      List.mem_cons, List.not_mem_nil, or_false, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro (⟨i₁, hi₁, i₂, ⟨hi₂, hlt, hadj⟩, hpair⟩ | ⟨i, hi, r, hr, hpair⟩)
      · exact Or.inl ⟨i₁, hi₁, i₂, hi₂, hlt, hadj, by tauto⟩
      · refine Or.inr ⟨i, hi, r, hr, ?_⟩
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨⟨a, b⟩, hab, h1, h2⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨a, b, (mem_gadgetInternalPairs_iff a b).mp hab, h1.symm, h2.symm⟩)
    · rintro (⟨i₁, hi₁, i₂, hi₂, hlt, hadj, hpair⟩ | ⟨i, hi, r, hr, hpair⟩)
      · exact Or.inl ⟨i₁, hi₁, i₂, ⟨hi₂, hlt, hadj⟩, by tauto⟩
      · refine Or.inr ⟨i, hi, r, hr, ?_⟩
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨(a, b), (mem_gadgetInternalPairs_iff a b).mpr hab, rfl, rfl⟩)
  rw [Graph.toSimpleGraph_adj]
  change u ≠ v ∧ ((u, v) ∈ regEdges H ∨ (v, u) ∈ regEdges H) ↔ _
  rw [hmem_e u v, hmem_e v u]
  constructor
  · rintro ⟨_, (⟨i₁, hi₁, i₂, hi₂, _, hadj, hpair⟩ | ⟨i, hi, r, hr, hpair⟩) |
      (⟨i₁, hi₁, i₂, hi₂, _, hadj, hpair⟩ | ⟨i, hi, r, hr, hpair⟩)⟩
    · exact Or.inl ⟨i₁, hi₁, i₂, hi₂, hadj, hpair⟩
    · refine Or.inr ⟨i, hi, r, hr, ?_⟩
      rcases hpair with h | h | ⟨a, b, hab, hu, hv⟩
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b, by tauto, hu, hv⟩)))
    · exact Or.inl ⟨i₂, hi₂, i₁, hi₁, hadj.symm, by tauto⟩
    · refine Or.inr ⟨i, hi, r, hr, ?_⟩
      rcases hpair with ⟨hv, hu⟩ | ⟨hv, hu⟩ | ⟨a, b, hab, hv, hu⟩
      · exact Or.inr (Or.inl ⟨hu, hv⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hu, hv⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨b, a, by tauto, hu, hv⟩)))
  · rintro (⟨i₁, hi₁, i₂, hi₂, hadj, hpair⟩ | ⟨i, hi, r, hr, hpair⟩)
    · have hne_i : i₁ ≠ i₂ := fun h ↦ hadj.ne (by rw [h])
      have hne_uv : u ≠ v := by
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact fun h ↦ hne_i (copy0_inj.mp h)
        · exact fun h ↦ hne_i (copy1_inj.mp h)
      refine ⟨hne_uv, ?_⟩
      rcases lt_or_gt_of_ne hne_i with hlt | hgt
      · exact Or.inl (Or.inl ⟨i₁, hi₁, i₂, hi₂, hlt, hadj, hpair⟩)
      · exact Or.inr (Or.inl ⟨i₂, hi₂, i₁, hi₁, hgt, hadj.symm, by tauto⟩)
    · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨a, b, hab, rfl, rfl⟩
      · exact ⟨copy0_ne_gad _ _ _ _, Or.inl (Or.inr ⟨i, hi, r, hr, Or.inl ⟨rfl, rfl⟩⟩)⟩
      · exact ⟨(copy0_ne_gad _ _ _ _).symm, Or.inr (Or.inr ⟨i, hi, r, hr, Or.inl ⟨rfl, rfl⟩⟩)⟩
      · exact ⟨copy1_ne_gad _ _ _ _, Or.inl (Or.inr ⟨i, hi, r, hr, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)⟩
      · exact ⟨(copy1_ne_gad _ _ _ _).symm,
          Or.inr (Or.inr ⟨i, hi, r, hr, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)⟩
      · have hne_ab : a ≠ b := by omega
        refine ⟨fun h ↦ hne_ab (gad_inj.mp h).2.2, ?_⟩
        rcases hab with h | h | h | h
        · exact Or.inl (Or.inr ⟨i, hi, r, hr, Or.inr (Or.inr ⟨a, b, Or.inl h, rfl, rfl⟩)⟩)
        · exact Or.inr (Or.inr ⟨i, hi, r, hr, Or.inr (Or.inr ⟨b, a, Or.inl h, rfl, rfl⟩)⟩)
        · exact Or.inl (Or.inr ⟨i, hi, r, hr, Or.inr (Or.inr ⟨a, b, Or.inr h, rfl, rfl⟩)⟩)
        · exact Or.inr (Or.inr ⟨i, hi, r, hr, Or.inr (Or.inr ⟨b, a, Or.inr ⟨h.2, h.1⟩, rfl, rfl⟩)⟩)

/-- Every vertex of `(fourRegularize H).induced` has exact degree `4` whenever every vertex of
`H.induced` has degree at most `4`. -/
theorem fourRegularize_degree_eq_four (H : Graph)
    (hdeg : ∀ v : {u // u ∈ H.vertices}, H.induced.degree v ≤ 4)
    (v : {u // u ∈ (fourRegularize H).vertices}) :
    (fourRegularize H).induced.degree v = 4 := by
  classical
  let H' := fourRegularize H
  let vs := H.distinctVertices
  let n := vs.length
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← Finset.card_image_of_injective _ Subtype.val_injective]
  have himg : ∀ S : Finset ℕ,
      (∀ w, w ∈ S ↔ w ∈ H'.vertices ∧ H'.toSimpleGraph.Adj v.1 w) →
      ((H'.induced.neighborFinset v).image Subtype.val) = S := by
    intro S hS; ext w
    simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, Graph.induced_adj, hS]
    exact ⟨fun ⟨w', hw', hwe⟩ ↦ hwe ▸ ⟨w'.2, hw'⟩, fun ⟨hwV, hadj⟩ ↦ ⟨⟨w, hwV⟩, hadj, rfl⟩⟩
  rcases mem_regVertices.mp v.2 with ⟨i, hi, hveq⟩ | ⟨i, hi, hveq⟩ | ⟨i, hi, r, hr, j, hj, hveq⟩
  · -- Copy `0` vertex `copy0 i`: `vertexDeg H i` neighbors in copy `0` + `deficit H i` gadgets.
    let S₁ : Finset ℕ := ((Finset.range n).filter fun i' ↦
      H.toSimpleGraph.Adj (vs.getD i 0) (vs.getD i' 0)).image copy0
    let S₂ : Finset ℕ := (Finset.range (deficit H i)).image fun r ↦ gad i r 0
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun w h1 h2 ↦ by
      obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨r₂, _, heq⟩ := Finset.mem_image.mp h2
      exact copy0_ne_gad _ _ _ _ heq.symm
    rw [himg (S₁ ∪ S₂) (fun w ↦ by
      rw [Finset.mem_union, hveq, fourRegularize_adj_iff]
      simp only [S₁, S₂, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro (⟨i', ⟨hi', hadj⟩, rfl⟩ | ⟨r, hr, rfl⟩)
        · exact ⟨mem_regVertices.mpr (Or.inl ⟨i', hi', rfl⟩),
            Or.inl ⟨i, hi, i', hi', hadj, Or.inl ⟨rfl, rfl⟩⟩⟩
        · exact ⟨mem_regVertices.mpr (Or.inr (Or.inr ⟨i, hi, r, hr, 0, by omega, rfl⟩)),
            Or.inr ⟨i, hi, r, hr, Or.inl ⟨rfl, rfl⟩⟩⟩
      · rintro ⟨_, (⟨i₁, hi₁, i₂, hi₂, hadj, ⟨h1, rfl⟩ | ⟨h1, _⟩⟩ | ⟨i', hi', r, hr, hpair⟩)⟩
        · obtain rfl := copy0_inj.mp h1
          exact Or.inl ⟨i₂, ⟨hi₂, hadj⟩, rfl⟩
        · exact (copy0_ne_copy1 _ _ h1).elim
        · rcases hpair with ⟨h1, rfl⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, _, h1, _⟩
          · obtain rfl := copy0_inj.mp h1
            exact Or.inr ⟨r, hr, rfl⟩
          · exact (copy0_ne_gad _ _ _ _ h1).elim
          · exact (copy0_ne_copy1 _ _ h1).elim
          · exact (copy0_ne_gad _ _ _ _ h1).elim
          · exact (copy0_ne_gad _ _ _ _ h1).elim),
      Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h ↦ copy0_inj.mp h),
      Finset.card_image_of_injective _ (fun _ _ h ↦ (gad_inj.mp h).2.1),
      Finset.card_range]
    have hS₁_card : ((Finset.range n).filter fun i' ↦
        H.toSimpleGraph.Adj (vs.getD i 0) (vs.getD i' 0)).card = vertexDeg H i := by
      rw [vertexDeg_eq_degree H hi, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun i' hi' ↦ H.vertexEquiv ⟨i', Finset.mem_range.mp
          (Finset.mem_filter.mp hi').1⟩) ?_ ?_ ?_
      · intro i' hi'
        rw [SimpleGraph.mem_neighborFinset, Graph.induced_adj,
          Graph.vertexEquiv_apply, Graph.vertexEquiv_apply]
        exact (Finset.mem_filter.mp hi').2
      · intro a ha b hb heq
        exact congrArg Fin.val (H.vertexEquiv.injective heq)
      · intro w hw
        let k := H.vertexEquiv.symm w
        refine ⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr k.2, ?_⟩, by simp [k]⟩
        have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
        rw [Graph.induced_adj, Graph.vertexEquiv_apply] at hadj
        have hwk : vs.getD k.1 0 = w.1 := by
          simpa [k, vs] using (Graph.vertexEquiv_apply H k).symm
        rwa [hwk]
    have hle4 : vertexDeg H i ≤ 4 := by rw [vertexDeg_eq_degree H hi]; exact hdeg _
    rw [hS₁_card, deficit]; omega
  · -- Copy `1` vertex `copy1 i`: symmetric to copy `0`.
    let S₁ : Finset ℕ := ((Finset.range n).filter fun i' ↦
      H.toSimpleGraph.Adj (vs.getD i 0) (vs.getD i' 0)).image copy1
    let S₂ : Finset ℕ := (Finset.range (deficit H i)).image fun r ↦ gad i r 1
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun w h1 h2 ↦ by
      obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨r₂, _, heq⟩ := Finset.mem_image.mp h2
      exact copy1_ne_gad _ _ _ _ heq.symm
    rw [himg (S₁ ∪ S₂) (fun w ↦ by
      rw [Finset.mem_union, hveq, fourRegularize_adj_iff]
      simp only [S₁, S₂, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro (⟨i', ⟨hi', hadj⟩, rfl⟩ | ⟨r, hr, rfl⟩)
        · exact ⟨mem_regVertices.mpr (Or.inr (Or.inl ⟨i', hi', rfl⟩)),
            Or.inl ⟨i, hi, i', hi', hadj, Or.inr ⟨rfl, rfl⟩⟩⟩
        · exact ⟨mem_regVertices.mpr (Or.inr (Or.inr ⟨i, hi, r, hr, 1, by omega, rfl⟩)),
            Or.inr ⟨i, hi, r, hr, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩⟩
      · rintro ⟨_, (⟨i₁, hi₁, i₂, hi₂, hadj, ⟨h1, _⟩ | ⟨h1, rfl⟩⟩ | ⟨i', hi', r, hr, hpair⟩)⟩
        · exact (copy0_ne_copy1 _ _ h1.symm).elim
        · obtain rfl := copy1_inj.mp h1
          exact Or.inl ⟨i₂, ⟨hi₂, hadj⟩, rfl⟩
        · rcases hpair with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, rfl⟩ | ⟨h1, _⟩ | ⟨_, _, _, h1, _⟩
          · exact (copy0_ne_copy1 _ _ h1.symm).elim
          · exact (copy1_ne_gad _ _ _ _ h1).elim
          · obtain rfl := copy1_inj.mp h1
            exact Or.inr ⟨r, hr, rfl⟩
          · exact (copy1_ne_gad _ _ _ _ h1).elim
          · exact (copy1_ne_gad _ _ _ _ h1).elim),
      Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h ↦ copy1_inj.mp h),
      Finset.card_image_of_injective _ (fun _ _ h ↦ (gad_inj.mp h).2.1),
      Finset.card_range]
    have hS₁_card : ((Finset.range n).filter fun i' ↦
        H.toSimpleGraph.Adj (vs.getD i 0) (vs.getD i' 0)).card = vertexDeg H i := by
      rw [vertexDeg_eq_degree H hi, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun i' hi' ↦ H.vertexEquiv ⟨i', Finset.mem_range.mp
          (Finset.mem_filter.mp hi').1⟩) ?_ ?_ ?_
      · intro i' hi'
        rw [SimpleGraph.mem_neighborFinset, Graph.induced_adj,
          Graph.vertexEquiv_apply, Graph.vertexEquiv_apply]
        exact (Finset.mem_filter.mp hi').2
      · intro a ha b hb heq
        exact congrArg Fin.val (H.vertexEquiv.injective heq)
      · intro w hw
        let k := H.vertexEquiv.symm w
        refine ⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr k.2, ?_⟩, by simp [k]⟩
        have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
        rw [Graph.induced_adj, Graph.vertexEquiv_apply] at hadj
        have hwk : vs.getD k.1 0 = w.1 := by
          simpa [k, vs] using (Graph.vertexEquiv_apply H k).symm
        rwa [hwk]
    have hle4 : vertexDeg H i ≤ 4 := by rw [vertexDeg_eq_degree H hi]; exact hdeg _
    rw [hS₁_card, deficit]; omega
  · -- Gadget vertex `gad i r j` (`j < 7`): each of `j = 0..6` has exactly 4 explicit neighbors.
    have hgad_nbrs : ∀ S : Finset ℕ,
        (∀ w, w ∈ S ↔ w ∈ H'.vertices ∧ H'.toSimpleGraph.Adj (gad i r j) w) →
        S.card = 4 → ((H'.induced.neighborFinset v).image Subtype.val).card = 4 := by
      intro S hS hcard; rw [himg S (hveq ▸ hS), hcard]
    have hne_g : ∀ a b : ℕ, a ≠ b → gad i r a ≠ gad i r b := fun a b h heq ↦
      h (gad_inj.mp heq).2.2
    have hmem_g : ∀ a < 7, gad i r a ∈ H'.vertices := fun a ha ↦
      mem_regVertices.mpr (Or.inr (Or.inr ⟨i, hi, r, hr, a, ha, rfl⟩))
    have hmem_c0 : copy0 i ∈ H'.vertices := mem_regVertices.mpr (Or.inl ⟨i, hi, rfl⟩)
    have hmem_c1 : copy1 i ∈ H'.vertices := mem_regVertices.mpr (Or.inr (Or.inl ⟨i, hi, rfl⟩))
    interval_cases j
    · -- `j = 0`: neighbors `{copy0 i, gad i r 4, gad i r 5, gad i r 6}`.
      refine hgad_nbrs {copy0 i, gad i r 4, gad i r 5, gad i r 6} (fun w ↦ ?_) ?_
      · rw [fourRegularize_adj_iff]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨hmem_c0, Or.inr ⟨i, hi, r, hr, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩⟩
          · exact ⟨hmem_g 4 (by omega), Or.inr ⟨i, hi, r, hr,
              Or.inr (Or.inr (Or.inr (Or.inr ⟨0, 4, Or.inl (by omega), rfl, rfl⟩)))⟩⟩
          · exact ⟨hmem_g 5 (by omega), Or.inr ⟨i, hi, r, hr,
              Or.inr (Or.inr (Or.inr (Or.inr ⟨0, 5, Or.inl (by omega), rfl, rfl⟩)))⟩⟩
          · exact ⟨hmem_g 6 (by omega), Or.inr ⟨i, hi, r, hr,
              Or.inr (Or.inr (Or.inr (Or.inr ⟨0, 6, Or.inl (by omega), rfl, rfl⟩)))⟩⟩
        · rintro ⟨_, (⟨_, _, _, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ | ⟨i', _, r', _, hpair⟩)⟩
          · exact (copy0_ne_gad _ _ _ _ h1.symm).elim
          · exact (copy1_ne_gad _ _ _ _ h1.symm).elim
          · rcases hpair with ⟨h1, _⟩ | ⟨h1, rfl⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨a, b, hab, h1, rfl⟩
            · exact (copy0_ne_gad _ _ _ _ h1.symm).elim
            · obtain ⟨rfl, rfl, _⟩ := gad_inj.mp h1; exact Or.inl rfl
            · exact (copy1_ne_gad _ _ _ _ h1.symm).elim
            · obtain ⟨_, _, h0⟩ := gad_inj.mp h1; omega
            · obtain ⟨rfl, rfl, rfl⟩ := gad_inj.mp h1
              have hb : b = 4 ∨ b = 5 ∨ b = 6 := by omega
              rcases hb with rfl | rfl | rfl <;> simp
      · repeat rw [Finset.card_insert_of_notMem (by
          simp [copy0_ne_gad, hne_g])]
        rw [Finset.card_singleton]
    · -- `j = 1`: neighbors `{copy1 i, gad i r 4, gad i r 5, gad i r 6}`.
      refine hgad_nbrs {copy1 i, gad i r 4, gad i r 5, gad i r 6} (fun w ↦ ?_) ?_
      · rw [fourRegularize_adj_iff]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨hmem_c1, Or.inr ⟨i, hi, r, hr, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩⟩
          · exact ⟨hmem_g 4 (by omega), Or.inr ⟨i, hi, r, hr,
              Or.inr (Or.inr (Or.inr (Or.inr ⟨1, 4, Or.inl (by omega), rfl, rfl⟩)))⟩⟩
          · exact ⟨hmem_g 5 (by omega), Or.inr ⟨i, hi, r, hr,
              Or.inr (Or.inr (Or.inr (Or.inr ⟨1, 5, Or.inl (by omega), rfl, rfl⟩)))⟩⟩
          · exact ⟨hmem_g 6 (by omega), Or.inr ⟨i, hi, r, hr,
              Or.inr (Or.inr (Or.inr (Or.inr ⟨1, 6, Or.inl (by omega), rfl, rfl⟩)))⟩⟩
        · rintro ⟨_, (⟨_, _, _, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ | ⟨i', _, r', _, hpair⟩)⟩
          · exact (copy0_ne_gad _ _ _ _ h1.symm).elim
          · exact (copy1_ne_gad _ _ _ _ h1.symm).elim
          · rcases hpair with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, rfl⟩ | ⟨a, b, hab, h1, rfl⟩
            · exact (copy0_ne_gad _ _ _ _ h1.symm).elim
            · obtain ⟨_, _, h0⟩ := gad_inj.mp h1; omega
            · exact (copy1_ne_gad _ _ _ _ h1.symm).elim
            · obtain ⟨rfl, rfl, _⟩ := gad_inj.mp h1; exact Or.inl rfl
            · obtain ⟨rfl, rfl, rfl⟩ := gad_inj.mp h1
              have hb : b = 4 ∨ b = 5 ∨ b = 6 := by omega
              rcases hb with rfl | rfl | rfl <;> simp
      · repeat rw [Finset.card_insert_of_notMem (by
          simp [copy1_ne_gad, hne_g])]
        rw [Finset.card_singleton]
    · -- `j = 2`: neighbors `{gad i r 3, gad i r 4, gad i r 5, gad i r 6}`.
      refine hgad_nbrs {gad i r 3, gad i r 4, gad i r 5, gad i r 6} (fun w ↦ ?_) ?_
      · rw [fourRegularize_adj_iff]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨hmem_g 3 (by omega), Or.inr ⟨i, hi, r, hr,
              Or.inr (Or.inr (Or.inr (Or.inr
                ⟨2, 3, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), rfl, rfl⟩)))⟩⟩
          · exact ⟨hmem_g 4 (by omega), Or.inr ⟨i, hi, r, hr,
              Or.inr (Or.inr (Or.inr (Or.inr ⟨2, 4, Or.inl (by omega), rfl, rfl⟩)))⟩⟩
          · exact ⟨hmem_g 5 (by omega), Or.inr ⟨i, hi, r, hr,
              Or.inr (Or.inr (Or.inr (Or.inr ⟨2, 5, Or.inl (by omega), rfl, rfl⟩)))⟩⟩
          · exact ⟨hmem_g 6 (by omega), Or.inr ⟨i, hi, r, hr,
              Or.inr (Or.inr (Or.inr (Or.inr ⟨2, 6, Or.inl (by omega), rfl, rfl⟩)))⟩⟩
        · rintro ⟨_, (⟨_, _, _, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ | ⟨i', _, r', _, hpair⟩)⟩
          · exact (copy0_ne_gad _ _ _ _ h1.symm).elim
          · exact (copy1_ne_gad _ _ _ _ h1.symm).elim
          · rcases hpair with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨a, b, hab, h1, rfl⟩
            · exact (copy0_ne_gad _ _ _ _ h1.symm).elim
            · obtain ⟨_, _, h0⟩ := gad_inj.mp h1; omega
            · exact (copy1_ne_gad _ _ _ _ h1.symm).elim
            · obtain ⟨_, _, h0⟩ := gad_inj.mp h1; omega
            · obtain ⟨rfl, rfl, rfl⟩ := gad_inj.mp h1
              have hb : b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 := by omega
              rcases hb with rfl | rfl | rfl | rfl <;> simp
      · repeat rw [Finset.card_insert_of_notMem (by simp [hne_g])]
        rw [Finset.card_singleton]
    · -- `j = 3`: neighbors `{gad i r 2, gad i r 4, gad i r 5, gad i r 6}`.
      refine hgad_nbrs {gad i r 2, gad i r 4, gad i r 5, gad i r 6} (fun w ↦ ?_) ?_
      · rw [fourRegularize_adj_iff]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨hmem_g 2 (by omega), Or.inr ⟨i, hi, r, hr,
              Or.inr (Or.inr (Or.inr (Or.inr
                ⟨3, 2, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), rfl, rfl⟩)))⟩⟩
          · exact ⟨hmem_g 4 (by omega), Or.inr ⟨i, hi, r, hr,
              Or.inr (Or.inr (Or.inr (Or.inr ⟨3, 4, Or.inl (by omega), rfl, rfl⟩)))⟩⟩
          · exact ⟨hmem_g 5 (by omega), Or.inr ⟨i, hi, r, hr,
              Or.inr (Or.inr (Or.inr (Or.inr ⟨3, 5, Or.inl (by omega), rfl, rfl⟩)))⟩⟩
          · exact ⟨hmem_g 6 (by omega), Or.inr ⟨i, hi, r, hr,
              Or.inr (Or.inr (Or.inr (Or.inr ⟨3, 6, Or.inl (by omega), rfl, rfl⟩)))⟩⟩
        · rintro ⟨_, (⟨_, _, _, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ | ⟨i', _, r', _, hpair⟩)⟩
          · exact (copy0_ne_gad _ _ _ _ h1.symm).elim
          · exact (copy1_ne_gad _ _ _ _ h1.symm).elim
          · rcases hpair with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨a, b, hab, h1, rfl⟩
            · exact (copy0_ne_gad _ _ _ _ h1.symm).elim
            · obtain ⟨_, _, h0⟩ := gad_inj.mp h1; omega
            · exact (copy1_ne_gad _ _ _ _ h1.symm).elim
            · obtain ⟨_, _, h0⟩ := gad_inj.mp h1; omega
            · obtain ⟨rfl, rfl, rfl⟩ := gad_inj.mp h1
              have hb : b = 2 ∨ b = 4 ∨ b = 5 ∨ b = 6 := by omega
              rcases hb with rfl | rfl | rfl | rfl <;> simp
      · repeat rw [Finset.card_insert_of_notMem (by simp [hne_g])]
        rw [Finset.card_singleton]
    · -- `j = 4`: neighbors `{gad i r 0, gad i r 1, gad i r 2, gad i r 3}`.
      refine hgad_nbrs {gad i r 0, gad i r 1, gad i r 2, gad i r 3} (fun w ↦ ?_) ?_
      · rw [fourRegularize_adj_iff]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨hmem_g 0 (by omega), Or.inr ⟨i, hi, r, hr,
              Or.inr (Or.inr (Or.inr (Or.inr ⟨4, 0, Or.inr (Or.inl (by omega)), rfl, rfl⟩)))⟩⟩
          · exact ⟨hmem_g 1 (by omega), Or.inr ⟨i, hi, r, hr,
              Or.inr (Or.inr (Or.inr (Or.inr ⟨4, 1, Or.inr (Or.inl (by omega)), rfl, rfl⟩)))⟩⟩
          · exact ⟨hmem_g 2 (by omega), Or.inr ⟨i, hi, r, hr,
              Or.inr (Or.inr (Or.inr (Or.inr ⟨4, 2, Or.inr (Or.inl (by omega)), rfl, rfl⟩)))⟩⟩
          · exact ⟨hmem_g 3 (by omega), Or.inr ⟨i, hi, r, hr,
              Or.inr (Or.inr (Or.inr (Or.inr ⟨4, 3, Or.inr (Or.inl (by omega)), rfl, rfl⟩)))⟩⟩
        · rintro ⟨_, (⟨_, _, _, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ | ⟨i', _, r', _, hpair⟩)⟩
          · exact (copy0_ne_gad _ _ _ _ h1.symm).elim
          · exact (copy1_ne_gad _ _ _ _ h1.symm).elim
          · rcases hpair with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨a, b, hab, h1, rfl⟩
            · exact (copy0_ne_gad _ _ _ _ h1.symm).elim
            · obtain ⟨_, _, h0⟩ := gad_inj.mp h1; omega
            · exact (copy1_ne_gad _ _ _ _ h1.symm).elim
            · obtain ⟨_, _, h0⟩ := gad_inj.mp h1; omega
            · obtain ⟨rfl, rfl, rfl⟩ := gad_inj.mp h1
              have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
              rcases hb with rfl | rfl | rfl | rfl <;> simp
      · repeat rw [Finset.card_insert_of_notMem (by simp [hne_g])]
        rw [Finset.card_singleton]
    · -- `j = 5`: neighbors `{gad i r 0, gad i r 1, gad i r 2, gad i r 3}`.
      refine hgad_nbrs {gad i r 0, gad i r 1, gad i r 2, gad i r 3} (fun w ↦ ?_) ?_
      · rw [fourRegularize_adj_iff]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨hmem_g 0 (by omega), Or.inr ⟨i, hi, r, hr,
              Or.inr (Or.inr (Or.inr (Or.inr ⟨5, 0, Or.inr (Or.inl (by omega)), rfl, rfl⟩)))⟩⟩
          · exact ⟨hmem_g 1 (by omega), Or.inr ⟨i, hi, r, hr,
              Or.inr (Or.inr (Or.inr (Or.inr ⟨5, 1, Or.inr (Or.inl (by omega)), rfl, rfl⟩)))⟩⟩
          · exact ⟨hmem_g 2 (by omega), Or.inr ⟨i, hi, r, hr,
              Or.inr (Or.inr (Or.inr (Or.inr ⟨5, 2, Or.inr (Or.inl (by omega)), rfl, rfl⟩)))⟩⟩
          · exact ⟨hmem_g 3 (by omega), Or.inr ⟨i, hi, r, hr,
              Or.inr (Or.inr (Or.inr (Or.inr ⟨5, 3, Or.inr (Or.inl (by omega)), rfl, rfl⟩)))⟩⟩
        · rintro ⟨_, (⟨_, _, _, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ | ⟨i', _, r', _, hpair⟩)⟩
          · exact (copy0_ne_gad _ _ _ _ h1.symm).elim
          · exact (copy1_ne_gad _ _ _ _ h1.symm).elim
          · rcases hpair with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨a, b, hab, h1, rfl⟩
            · exact (copy0_ne_gad _ _ _ _ h1.symm).elim
            · obtain ⟨_, _, h0⟩ := gad_inj.mp h1; omega
            · exact (copy1_ne_gad _ _ _ _ h1.symm).elim
            · obtain ⟨_, _, h0⟩ := gad_inj.mp h1; omega
            · obtain ⟨rfl, rfl, rfl⟩ := gad_inj.mp h1
              have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
              rcases hb with rfl | rfl | rfl | rfl <;> simp
      · repeat rw [Finset.card_insert_of_notMem (by simp [hne_g])]
        rw [Finset.card_singleton]
    · -- `j = 6`: neighbors `{gad i r 0, gad i r 1, gad i r 2, gad i r 3}`.
      refine hgad_nbrs {gad i r 0, gad i r 1, gad i r 2, gad i r 3} (fun w ↦ ?_) ?_
      · rw [fourRegularize_adj_iff]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨hmem_g 0 (by omega), Or.inr ⟨i, hi, r, hr,
              Or.inr (Or.inr (Or.inr (Or.inr ⟨6, 0, Or.inr (Or.inl (by omega)), rfl, rfl⟩)))⟩⟩
          · exact ⟨hmem_g 1 (by omega), Or.inr ⟨i, hi, r, hr,
              Or.inr (Or.inr (Or.inr (Or.inr ⟨6, 1, Or.inr (Or.inl (by omega)), rfl, rfl⟩)))⟩⟩
          · exact ⟨hmem_g 2 (by omega), Or.inr ⟨i, hi, r, hr,
              Or.inr (Or.inr (Or.inr (Or.inr ⟨6, 2, Or.inr (Or.inl (by omega)), rfl, rfl⟩)))⟩⟩
          · exact ⟨hmem_g 3 (by omega), Or.inr ⟨i, hi, r, hr,
              Or.inr (Or.inr (Or.inr (Or.inr ⟨6, 3, Or.inr (Or.inl (by omega)), rfl, rfl⟩)))⟩⟩
        · rintro ⟨_, (⟨_, _, _, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ | ⟨i', _, r', _, hpair⟩)⟩
          · exact (copy0_ne_gad _ _ _ _ h1.symm).elim
          · exact (copy1_ne_gad _ _ _ _ h1.symm).elim
          · rcases hpair with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨a, b, hab, h1, rfl⟩
            · exact (copy0_ne_gad _ _ _ _ h1.symm).elim
            · obtain ⟨_, _, h0⟩ := gad_inj.mp h1; omega
            · exact (copy1_ne_gad _ _ _ _ h1.symm).elim
            · obtain ⟨_, _, h0⟩ := gad_inj.mp h1; omega
            · obtain ⟨rfl, rfl, rfl⟩ := gad_inj.mp h1
              have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
              rcases hb with rfl | rfl | rfl | rfl <;> simp
      · repeat rw [Finset.card_insert_of_notMem (by simp [hne_g])]
        rw [Finset.card_singleton]

/-- Exact vertex cover number identity:
`(fourRegularize H).vertexCoverNum = 2 * H.vertexCoverNum + 4 * totalDeficit H`. -/
theorem fourRegularize_vertexCoverNum (H : Graph) :
    (fourRegularize H).vertexCoverNum = 2 * H.vertexCoverNum + 4 * totalDeficit H := by
  classical
  let H' := fourRegularize H
  let vs := H.distinctVertices
  let n := vs.length
  let gadPairs : Finset (ℕ × ℕ) :=
    (Finset.range n).biUnion fun i ↦ (Finset.range (deficit H i)).image fun r ↦ (i, r)
  have hgp_card : gadPairs.card = totalDeficit H := by
    rw [Finset.card_biUnion (fun i₁ _ i₂ _ hne ↦ Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨r₂, _, heq⟩ := Finset.mem_image.mp h2
      exact hne (Prod.mk.inj heq).1.symm)]
    simp only [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), Finset.card_range,
      totalDeficit, List.length_flatMap, List.length_range]
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine le_antisymm ?_ ?_
  · -- Upper bound: lift a minimum vertex cover `C` of `H` to `copy0[C] ∪ copy1[C] ∪ {0,1,2,3}` in
    -- every gadget.
    obtain ⟨C, hCV, hCcov, hCcard⟩ :=
      mem_VertexCover_iff.mp (Graph.vertexCoverNum_mem_VertexCover H)
    let Cidx : Finset ℕ := (Finset.range n).filter fun i ↦ vs.getD i 0 ∈ C
    have hCidx_card : Cidx.card = C.card := by
      refine Finset.card_bij (fun i _ ↦ vs.getD i 0) ?_ ?_ ?_
      · intro i hi; exact (Finset.mem_filter.mp hi).2
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1
        have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1
        rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at heq
        exact (List.Nodup.getElem_inj_iff H.nodup_distinctVertices).mp heq
      · intro v hv
        have hv' : v ∈ vs := Graph.mem_distinctVertices.mpr (hCV v hv)
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv'
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ?_⟩,
          List.getD_eq_getElem _ _ hi⟩
        rwa [List.getD_eq_getElem _ _ hi]
    let S0 : Finset ℕ := Cidx.image copy0
    let S1 : Finset ℕ := Cidx.image copy1
    let Sg : Finset ℕ := gadPairs.biUnion fun p ↦ (Finset.range 4).image fun j ↦ gad p.1 p.2 j
    let S : Finset ℕ := S0 ∪ S1 ∪ Sg
    have hdisj01 : Disjoint S0 S1 := Finset.disjoint_left.mpr fun w h0 h1 ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h0
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp h1
      exact copy0_ne_copy1 _ _ h.symm
    have hdisj01g : Disjoint (S0 ∪ S1) Sg := Finset.disjoint_left.mpr fun w h01 hg ↦ by
      obtain ⟨p, _, hg⟩ := Finset.mem_biUnion.mp hg
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hg
      rcases Finset.mem_union.mp h01 with h0 | h1
      · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h0; exact copy0_ne_gad _ _ _ _ h
      · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h1; exact copy1_ne_gad _ _ _ _ h
    have hSg_card : Sg.card = 4 * totalDeficit H := by
      rw [Finset.card_biUnion (fun p₁ _ p₂ _ hne ↦ Finset.disjoint_left.mpr fun w h1 h2 ↦ by
        obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨j₂, _, h⟩ := Finset.mem_image.mp h2
        have ⟨hi, hr, _⟩ := gad_inj.mp h.symm
        exact hne (Prod.ext hi hr))]
      simp only [Finset.card_image_of_injective _ (fun _ _ h ↦ (gad_inj.mp h).2.2),
        Finset.card_range, Finset.sum_const, smul_eq_mul, hgp_card, mul_comm]
    have hS_card : S.card = 2 * H.vertexCoverNum + 4 * totalDeficit H := by
      dsimp only at hCcard
      rw [Finset.card_union_of_disjoint hdisj01g, Finset.card_union_of_disjoint hdisj01,
        Finset.card_image_of_injective _ (fun _ _ h ↦ copy0_inj.mp h),
        Finset.card_image_of_injective _ (fun _ _ h ↦ copy1_inj.mp h),
        hCidx_card, hCcard, hSg_card]
      omega
    have hS_mem : (⟨H', 2 * H.vertexCoverNum + 4 * totalDeficit H⟩ : VertexCoverInstance) ∈
        VertexCover := by
      refine mem_VertexCover_iff.mpr ⟨S, ?_, ?_, hS_card⟩
      · intro w hw
        rcases Finset.mem_union.mp hw with h01 | hg
        · rcases Finset.mem_union.mp h01 with h0 | h1
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h0
            exact mem_regVertices.mpr (Or.inl ⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1,
              rfl⟩)
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
            exact mem_regVertices.mpr (Or.inr (Or.inl
              ⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1, rfl⟩))
        · obtain ⟨p, hp, hg⟩ := Finset.mem_biUnion.mp hg
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hg
          obtain ⟨i, hi, hp'⟩ := Finset.mem_biUnion.mp hp
          obtain ⟨r, hr, hp_eq⟩ := Finset.mem_image.mp hp'
          cases hp_eq
          exact mem_regVertices.mpr (Or.inr (Or.inr
            ⟨i, Finset.mem_range.mp hi, r, Finset.mem_range.mp hr, j,
              by have := Finset.mem_range.mp hj; omega, rfl⟩))
      · intro u _ v _ hadj
        have hmem_gad : ∀ i < n, ∀ r < deficit H i, ∀ j < 4, gad i r j ∈ S := fun i hi r hr j hj ↦
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(i, r), Finset.mem_biUnion.mpr
            ⟨i, Finset.mem_range.mpr hi, Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr, rfl⟩⟩,
            Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩⟩)
        rcases (fourRegularize_adj_iff H u v).mp hadj with
          ⟨i₁, hi₁, i₂, hi₂, hadjH, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨i, hi, r, hr, hpair⟩
        · have hu1 : vs.getD i₁ 0 ∈ H.vertices := Graph.mem_distinctVertices.mp
            (by rw [List.getD_eq_getElem _ _ hi₁]; exact List.getElem_mem hi₁)
          have hu2 : vs.getD i₂ 0 ∈ H.vertices := Graph.mem_distinctVertices.mp
            (by rw [List.getD_eq_getElem _ _ hi₂]; exact List.getElem_mem hi₂)
          rcases hCcov _ hu1 _ hu2 hadjH with h1 | h2
          · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image.mpr
                ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi₁, h1⟩, rfl⟩)))
          · exact Or.inr (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image.mpr
                ⟨i₂, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi₂, h2⟩, rfl⟩)))
        · have hu1 : vs.getD i₁ 0 ∈ H.vertices := Graph.mem_distinctVertices.mp
            (by rw [List.getD_eq_getElem _ _ hi₁]; exact List.getElem_mem hi₁)
          have hu2 : vs.getD i₂ 0 ∈ H.vertices := Graph.mem_distinctVertices.mp
            (by rw [List.getD_eq_getElem _ _ hi₂]; exact List.getElem_mem hi₂)
          rcases hCcov _ hu1 _ hu2 hadjH with h1 | h2
          · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr
                ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi₁, h1⟩, rfl⟩)))
          · exact Or.inr (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr
                ⟨i₂, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi₂, h2⟩, rfl⟩)))
        · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨a, b, hab, rfl, rfl⟩
          · exact Or.inr (hmem_gad i hi r hr 0 (by omega))
          · exact Or.inl (hmem_gad i hi r hr 0 (by omega))
          · exact Or.inr (hmem_gad i hi r hr 1 (by omega))
          · exact Or.inl (hmem_gad i hi r hr 1 (by omega))
          · rcases hab with ⟨ha, _, _⟩ | ⟨hb, _, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl (hmem_gad i hi r hr a ha)
            · exact Or.inr (hmem_gad i hi r hr b hb)
            · exact Or.inl (hmem_gad i hi r hr 2 (by omega))
            · exact Or.inl (hmem_gad i hi r hr 3 (by omega))
    exact Graph.vertexCoverNum_le_of_mem_VertexCover hS_mem
  · -- Lower bound: any vertex cover `S` of `H'` induces a VC on copy `0`, a VC on copy `1`, and
    -- covers `≥ 4` vertices in every disjoint 7-vertex gadget `K_{3,4} + (2, 3)`.
    obtain ⟨S, hSV, hScov, hScard⟩ :=
      mem_VertexCover_iff.mp (Graph.vertexCoverNum_mem_VertexCover H')
    let B0 : Finset ℕ := (Finset.range n).image copy0
    let B1 : Finset ℕ := (Finset.range n).image copy1
    let Bg (p : ℕ × ℕ) : Finset ℕ := (Finset.range 7).image fun j ↦ gad p.1 p.2 j
    have hC0_ge : H.vertexCoverNum ≤ (S ∩ B0).card := by
      let C0 : Finset ℕ := ((Finset.range n).filter fun i ↦ copy0 i ∈ S).image fun i ↦ vs.getD i 0
      have hC0_mem : (⟨H, C0.card⟩ : VertexCoverInstance) ∈ VertexCover := by
        refine mem_VertexCover_iff.mpr ⟨C0, ?_, ?_, rfl⟩
        · intro w hw
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
          have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
          rw [List.getD_eq_getElem _ _ hilt]
          exact Graph.mem_distinctVertices.mp (List.getElem_mem hilt)
        · intro u hu v hv hadj
          obtain ⟨i₁, hi₁, hu_eq⟩ := List.getElem_of_mem (Graph.mem_distinctVertices.mpr hu)
          obtain ⟨i₂, hi₂, hv_eq⟩ := List.getElem_of_mem (Graph.mem_distinctVertices.mpr hv)
          have h1 : vs.getD i₁ 0 = u := by rw [List.getD_eq_getElem _ _ hi₁, hu_eq]
          have h2 : vs.getD i₂ 0 = v := by rw [List.getD_eq_getElem _ _ hi₂, hv_eq]
          have hadj' : H'.toSimpleGraph.Adj (copy0 i₁) (copy0 i₂) :=
            (fourRegularize_adj_iff H _ _).mpr
              (Or.inl ⟨i₁, hi₁, i₂, hi₂, by rwa [h1, h2], Or.inl ⟨rfl, rfl⟩⟩)
          rcases hScov _ (mem_regVertices.mpr (Or.inl ⟨i₁, hi₁, rfl⟩)) _
              (mem_regVertices.mpr (Or.inl ⟨i₂, hi₂, rfl⟩)) hadj' with hs1 | hs2
          · exact Or.inl (Finset.mem_image.mpr
              ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi₁, hs1⟩, h1⟩)
          · exact Or.inr (Finset.mem_image.mpr
              ⟨i₂, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi₂, hs2⟩, h2⟩)
      have hC0_le : C0.card ≤ (S ∩ B0).card := by
        calc C0.card ≤ ((Finset.range n).filter fun i ↦ copy0 i ∈ S).card := Finset.card_image_le
          _ = (((Finset.range n).filter fun i ↦ copy0 i ∈ S).image copy0).card :=
              (Finset.card_image_of_injective _ (fun _ _ h ↦ copy0_inj.mp h)).symm
          _ ≤ (S ∩ B0).card := Finset.card_le_card fun w hw ↦ by
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
              obtain ⟨hir, his⟩ := Finset.mem_filter.mp hi
              exact Finset.mem_inter.mpr ⟨his, Finset.mem_image.mpr ⟨i, hir, rfl⟩⟩
      exact (Graph.vertexCoverNum_le_of_mem_VertexCover hC0_mem).trans hC0_le
    have hC1_ge : H.vertexCoverNum ≤ (S ∩ B1).card := by
      let C1 : Finset ℕ := ((Finset.range n).filter fun i ↦ copy1 i ∈ S).image fun i ↦ vs.getD i 0
      have hC1_mem : (⟨H, C1.card⟩ : VertexCoverInstance) ∈ VertexCover := by
        refine mem_VertexCover_iff.mpr ⟨C1, ?_, ?_, rfl⟩
        · intro w hw
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
          have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
          rw [List.getD_eq_getElem _ _ hilt]
          exact Graph.mem_distinctVertices.mp (List.getElem_mem hilt)
        · intro u hu v hv hadj
          obtain ⟨i₁, hi₁, hu_eq⟩ := List.getElem_of_mem (Graph.mem_distinctVertices.mpr hu)
          obtain ⟨i₂, hi₂, hv_eq⟩ := List.getElem_of_mem (Graph.mem_distinctVertices.mpr hv)
          have h1 : vs.getD i₁ 0 = u := by rw [List.getD_eq_getElem _ _ hi₁, hu_eq]
          have h2 : vs.getD i₂ 0 = v := by rw [List.getD_eq_getElem _ _ hi₂, hv_eq]
          have hadj' : H'.toSimpleGraph.Adj (copy1 i₁) (copy1 i₂) :=
            (fourRegularize_adj_iff H _ _).mpr
              (Or.inl ⟨i₁, hi₁, i₂, hi₂, by rwa [h1, h2], Or.inr ⟨rfl, rfl⟩⟩)
          rcases hScov _ (mem_regVertices.mpr (Or.inr (Or.inl ⟨i₁, hi₁, rfl⟩))) _
              (mem_regVertices.mpr (Or.inr (Or.inl ⟨i₂, hi₂, rfl⟩))) hadj' with hs1 | hs2
          · exact Or.inl (Finset.mem_image.mpr
              ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi₁, hs1⟩, h1⟩)
          · exact Or.inr (Finset.mem_image.mpr
              ⟨i₂, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi₂, hs2⟩, h2⟩)
      have hC1_le : C1.card ≤ (S ∩ B1).card := by
        calc C1.card ≤ ((Finset.range n).filter fun i ↦ copy1 i ∈ S).card := Finset.card_image_le
          _ = (((Finset.range n).filter fun i ↦ copy1 i ∈ S).image copy1).card :=
              (Finset.card_image_of_injective _ (fun _ _ h ↦ copy1_inj.mp h)).symm
          _ ≤ (S ∩ B1).card := Finset.card_le_card fun w hw ↦ by
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
              obtain ⟨hir, his⟩ := Finset.mem_filter.mp hi
              exact Finset.mem_inter.mpr ⟨his, Finset.mem_image.mpr ⟨i, hir, rfl⟩⟩
      exact (Graph.vertexCoverNum_le_of_mem_VertexCover hC1_mem).trans hC1_le
    have hBg_ge : ∀ p ∈ gadPairs, 4 ≤ (S ∩ Bg p).card := by
      intro p hp
      obtain ⟨i, hi, hp'⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨r, hr, hp_eq⟩ := Finset.mem_image.mp hp'
      cases hp_eq
      have hi' := Finset.mem_range.mp hi
      have hr' := Finset.mem_range.mp hr
      have hmem_g : ∀ j < 7, gad i r j ∈ H'.vertices := fun j hj ↦
        mem_regVertices.mpr (Or.inr (Or.inr ⟨i, hi', r, hr', j, hj, rfl⟩))
      have hmem_Bg : ∀ j < 7, gad i r j ∈ Bg (i, r) := fun j hj ↦
        Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
      have hcov_bp : ∀ a < 4, ∀ b, 4 ≤ b → b < 7 → gad i r a ∈ S ∨ gad i r b ∈ S :=
        fun a ha b hb1 hb2 ↦ hScov _ (hmem_g a (by omega)) _ (hmem_g b hb2)
          ((fourRegularize_adj_iff H _ _).mpr (Or.inr ⟨i, hi', r, hr',
            Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b, Or.inl ⟨ha, hb1, hb2⟩, rfl, rfl⟩)))⟩))
      have hcov_23 : gad i r 2 ∈ S ∨ gad i r 3 ∈ S :=
        hScov _ (hmem_g 2 (by omega)) _ (hmem_g 3 (by omega))
          ((fourRegularize_adj_iff H _ _).mpr (Or.inr ⟨i, hi', r, hr',
            Or.inr (Or.inr (Or.inr (Or.inr
              ⟨2, 3, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), rfl, rfl⟩)))⟩))
      have hne_g : ∀ a b : ℕ, a ≠ b → gad i r a ≠ gad i r b := fun a b h heq ↦
        h (gad_inj.mp heq).2.2
      by_cases h456 : gad i r 4 ∈ S ∧ gad i r 5 ∈ S ∧ gad i r 6 ∈ S
      · obtain ⟨h4, h5, h6⟩ := h456
        rcases hcov_23 with h2 | h3
        · have hsub :
              ({gad i r 2, gad i r 4, gad i r 5, gad i r 6} : Finset ℕ) ⊆ S ∩ Bg (i, r) := by
            intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl | rfl
            · exact Finset.mem_inter.mpr ⟨h2, hmem_Bg 2 (by omega)⟩
            · exact Finset.mem_inter.mpr ⟨h4, hmem_Bg 4 (by omega)⟩
            · exact Finset.mem_inter.mpr ⟨h5, hmem_Bg 5 (by omega)⟩
            · exact Finset.mem_inter.mpr ⟨h6, hmem_Bg 6 (by omega)⟩
          have hc4 : ({gad i r 2, gad i r 4, gad i r 5, gad i r 6} : Finset ℕ).card = 4 := by
            repeat rw [Finset.card_insert_of_notMem (by simp [hne_g])]
            rw [Finset.card_singleton]
          exact hc4 ▸ Finset.card_le_card hsub
        · have hsub :
              ({gad i r 3, gad i r 4, gad i r 5, gad i r 6} : Finset ℕ) ⊆ S ∩ Bg (i, r) := by
            intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl | rfl
            · exact Finset.mem_inter.mpr ⟨h3, hmem_Bg 3 (by omega)⟩
            · exact Finset.mem_inter.mpr ⟨h4, hmem_Bg 4 (by omega)⟩
            · exact Finset.mem_inter.mpr ⟨h5, hmem_Bg 5 (by omega)⟩
            · exact Finset.mem_inter.mpr ⟨h6, hmem_Bg 6 (by omega)⟩
          have hc4 : ({gad i r 3, gad i r 4, gad i r 5, gad i r 6} : Finset ℕ).card = 4 := by
            repeat rw [Finset.card_insert_of_notMem (by simp [hne_g])]
            rw [Finset.card_singleton]
          exact hc4 ▸ Finset.card_le_card hsub
      · have hex_out : ∃ b, 4 ≤ b ∧ b < 7 ∧ gad i r b ∉ S := by
          by_cases h4 : gad i r 4 ∈ S
          · by_cases h5 : gad i r 5 ∈ S
            · exact ⟨6, by omega, by omega, fun h6 ↦ h456 ⟨h4, h5, h6⟩⟩
            · exact ⟨5, by omega, by omega, h5⟩
          · exact ⟨4, by omega, by omega, h4⟩
        obtain ⟨b, hb1, hb2, hbnot⟩ := hex_out
        have hsub : ({gad i r 0, gad i r 1, gad i r 2, gad i r 3} : Finset ℕ) ⊆ S ∩ Bg (i, r) := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(hcov_bp 0 (by omega) b hb1 hb2).resolve_right hbnot,
              hmem_Bg 0 (by omega)⟩
          · exact Finset.mem_inter.mpr ⟨(hcov_bp 1 (by omega) b hb1 hb2).resolve_right hbnot,
              hmem_Bg 1 (by omega)⟩
          · exact Finset.mem_inter.mpr ⟨(hcov_bp 2 (by omega) b hb1 hb2).resolve_right hbnot,
              hmem_Bg 2 (by omega)⟩
          · exact Finset.mem_inter.mpr ⟨(hcov_bp 3 (by omega) b hb1 hb2).resolve_right hbnot,
              hmem_Bg 3 (by omega)⟩
        have hc4 : ({gad i r 0, gad i r 1, gad i r 2, gad i r 3} : Finset ℕ).card = 4 := by
          repeat rw [Finset.card_insert_of_notMem (by simp [hne_g])]
          rw [Finset.card_singleton]
        exact hc4 ▸ Finset.card_le_card hsub
    -- Sum over disjoint subsets `S ∩ B0`, `S ∩ B1`, and `⋃ p ∈ gadPairs, S ∩ Bg p`.
    have hdisj_g : ∀ p₁ ∈ gadPairs, ∀ p₂ ∈ gadPairs, p₁ ≠ p₂ →
        Disjoint (S ∩ Bg p₁) (S ∩ Bg p₂) := fun p₁ _ p₂ _ hne ↦
      Finset.disjoint_left.mpr fun w h1 h2 ↦ by
        obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp h1).2
        obtain ⟨j₂, _, h⟩ := Finset.mem_image.mp (Finset.mem_inter.mp h2).2
        have ⟨hi, hr, _⟩ := gad_inj.mp h.symm
        exact hne (Prod.ext hi hr)
    have hdisj01 : Disjoint (S ∩ B0) (S ∩ B1) := Finset.disjoint_left.mpr fun w h0 h1 ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp h0).2
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp (Finset.mem_inter.mp h1).2
      exact copy0_ne_copy1 _ _ h.symm
    have hdisj01g : Disjoint ((S ∩ B0) ∪ (S ∩ B1)) (gadPairs.biUnion fun p ↦ S ∩ Bg p) :=
      Finset.disjoint_left.mpr fun w h01 hg ↦ by
        obtain ⟨p, _, hg⟩ := Finset.mem_biUnion.mp hg
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hg).2
        rcases Finset.mem_union.mp h01 with h0 | h1
        · obtain ⟨_, _, h⟩ := Finset.mem_image.mp (Finset.mem_inter.mp h0).2
          exact copy0_ne_gad _ _ _ _ h
        · obtain ⟨_, _, h⟩ := Finset.mem_image.mp (Finset.mem_inter.mp h1).2
          exact copy1_ne_gad _ _ _ _ h
    have hsub_S : (S ∩ B0) ∪ (S ∩ B1) ∪ gadPairs.biUnion (fun p ↦ S ∩ Bg p) ⊆ S := by
      intro w hw
      rcases Finset.mem_union.mp hw with h01 | hg
      · rcases Finset.mem_union.mp h01 with h0 | h1
        · exact (Finset.mem_inter.mp h0).1
        · exact (Finset.mem_inter.mp h1).1
      · obtain ⟨_, _, hg⟩ := Finset.mem_biUnion.mp hg
        exact (Finset.mem_inter.mp hg).1
    have hsum_g : 4 * totalDeficit H ≤ ∑ p ∈ gadPairs, (S ∩ Bg p).card := by
      calc 4 * totalDeficit H = ∑ _p ∈ gadPairs, 4 := by
            rw [Finset.sum_const, smul_eq_mul, hgp_card, mul_comm]
        _ ≤ ∑ p ∈ gadPairs, (S ∩ Bg p).card := Finset.sum_le_sum hBg_ge
    have hle_S : (S ∩ B0).card + (S ∩ B1).card + ∑ p ∈ gadPairs, (S ∩ Bg p).card ≤ S.card := by
      rw [← Finset.card_biUnion hdisj_g, ← Finset.card_union_of_disjoint hdisj01,
        ← Finset.card_union_of_disjoint hdisj01g]
      exact Finset.card_le_card hsub_S
    dsimp only [H'] at hScard
    omega

/-! ### Polynomial-Time Computability -/

@[fun_prop]
theorem computableInPolyTime_copy0 :
    ComputableInPolyTime copy0 encUnary encNat := by
  unfold copy0
  exact unary_to_binary.comp (by fun_prop)

@[fun_prop]
theorem computableInPolyTime_copy1 :
    ComputableInPolyTime copy1 encUnary encNat := by
  unfold copy1
  exact unary_to_binary.comp (by fun_prop)

@[fun_prop]
theorem computableInPolyTime_gad :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ gad p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encNat := by
  unfold gad
  exact unary_to_binary.comp (by fun_prop)

theorem computableInPolyTime_copy0_comp {γ : Type} {enc : γ ↪ List Bool} {i : γ → ℕ}
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x ↦ copy0 (i x)) enc encNat :=
  computableInPolyTime_copy0.comp' hi

theorem computableInPolyTime_copy1_comp {γ : Type} {enc : γ ↪ List Bool} {i : γ → ℕ}
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x ↦ copy1 (i x)) enc encNat :=
  computableInPolyTime_copy1.comp' hi

theorem computableInPolyTime_gad_comp {γ : Type} {enc : γ ↪ List Bool} {i r j : γ → ℕ}
    (hi : ComputableInPolyTime i enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x ↦ gad (i x) (r x) (j x)) enc encNat :=
  computableInPolyTime_gad.comp' ((hi.prod hr).prod hj)

@[fun_prop]
theorem computableInPolyTime_vertexDeg :
    ComputableInPolyTime (fun p : Graph × ℕ ↦ vertexDeg p.1 p.2)
      (encPair encGraph encUnary) encUnary := by
  unfold vertexDeg
  fun_prop

@[fun_prop]
theorem computableInPolyTime_deficit :
    ComputableInPolyTime (fun p : Graph × ℕ ↦ deficit p.1 p.2)
      (encPair encGraph encUnary) encUnary := by
  unfold deficit
  fun_prop

@[fun_prop]
theorem computableInPolyTime_totalDeficit :
    ComputableInPolyTime totalDeficit encGraph encUnary := by
  unfold totalDeficit
  fun_prop

theorem computableInPolyTime_regVertices :
    ComputableInPolyTime regVertices encGraph (encList encNat) := by
  unfold regVertices
  have hn : ComputableInPolyTime (fun H : Graph ↦ H.distinctVertices.length) encGraph encUnary := by
    fun_prop
  have hrn : ComputableInPolyTime (fun H : Graph ↦ List.range H.distinctVertices.length)
      encGraph (encList encUnary) := range.comp' hn
  have hc0 : ComputableInPolyTime (fun H : Graph ↦ (List.range H.distinctVertices.length).map copy0)
      encGraph (encList encNat) := (map computableInPolyTime_copy0).comp' hrn
  have hc1 : ComputableInPolyTime (fun H : Graph ↦ (List.range H.distinctVertices.length).map copy1)
      encGraph (encList encNat) := (map computableInPolyTime_copy1).comp' hrn
  have hgj : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ ↦ (List.range 7).map fun j ↦ gad q.1.2 q.2 j)
      (encPair (encPair encGraph encUnary) encUnary) (encList encNat) :=
    mapConst (List.range 7) fun j _ ↦
      computableInPolyTime_gad_comp
        ((snd encGraph encUnary).comp' (fst (encPair encGraph encUnary) encUnary))
        (snd (encPair encGraph encUnary) encUnary)
        (const j)
  have hgr : ComputableInPolyTime
      (fun p : Graph × ℕ ↦ (List.range (deficit p.1 p.2)).flatMap fun r ↦
        (List.range 7).map fun j ↦ gad p.2 r j)
      (encPair encGraph encUnary) (encList encNat) :=
    flatMapWithInput (range.comp' computableInPolyTime_deficit) hgj
  have hgall : ComputableInPolyTime
      (fun H : Graph ↦ (List.range H.distinctVertices.length).flatMap fun i ↦
        (List.range (deficit H i)).flatMap fun r ↦ (List.range 7).map fun j ↦ gad i r j)
      encGraph (encList encNat) :=
    flatMapWithInput hrn hgr
  exact listAppend' (listAppend' hc0 hc1) hgall

theorem computableInPolyTime_gadgetEdges_comp {γ : Type} {enc : γ ↪ List Bool} {i r : γ → ℕ}
    (hi : ComputableInPolyTime i enc encUnary) (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun x ↦ gadgetEdges (i x) (r x)) enc
      (encList (encPair encNat encNat)) := by
  unfold gadgetEdges
  let encE := encPair encNat encNat
  have hint : ComputableInPolyTime
      (fun x ↦ gadgetInternalPairs.map fun q ↦ (gad (i x) (r x) q.1, gad (i x) (r x) q.2))
      enc (encList encE) :=
    mapConst gadgetInternalPairs fun q _ ↦
      (computableInPolyTime_gad_comp hi hr (const q.1)).prod
        (computableInPolyTime_gad_comp hi hr (const q.2))
  have hc0 : ComputableInPolyTime (fun x ↦ (copy0 (i x), gad (i x) (r x) 0)) enc encE :=
    (computableInPolyTime_copy0_comp hi).prod (computableInPolyTime_gad_comp hi hr (const 0))
  have hc1 : ComputableInPolyTime (fun x ↦ (copy1 (i x), gad (i x) (r x) 1)) enc encE :=
    (computableInPolyTime_copy1_comp hi).prod (computableInPolyTime_gad_comp hi hr (const 1))
  exact cons' hc0 (cons' hc1 hint)

theorem computableInPolyTime_gadgetEdges :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ gadgetEdges p.1 p.2)
      (encPair encUnary encUnary) (encList (encPair encNat encNat)) :=
  computableInPolyTime_gadgetEdges_comp (fst encUnary encUnary) (snd encUnary encUnary)

theorem computableInPolyTime_regEdges :
    ComputableInPolyTime regEdges encGraph (encList (encPair encNat encNat)) := by
  unfold regEdges
  let encE := encPair encNat encNat
  have hn : ComputableInPolyTime (fun H : Graph ↦ H.distinctVertices.length) encGraph encUnary := by
    fun_prop
  have hrn : ComputableInPolyTime (fun H : Graph ↦ List.range H.distinctVertices.length)
      encGraph (encList encUnary) := range.comp' hn
  have hpred : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ ↦ decide (q.1.2 < q.2) &&
        q.1.1.adjBool (q.1.1.distinctVertices.getD q.1.2 0) (q.1.1.distinctVertices.getD q.2 0))
      (encPair (encPair encGraph encUnary) encUnary) encBool := by
    fun_prop
  have hfilt : ComputableInPolyTime
      (fun p : Graph × ℕ ↦ (List.range p.1.distinctVertices.length).filter fun i' ↦
        decide (p.2 < i') &&
          p.1.adjBool (p.1.distinctVertices.getD p.2 0) (p.1.distinctVertices.getD i' 0))
      (encPair encGraph encUnary) (encList encUnary) :=
    filterWithInput (hrn.comp' (fst encGraph encUnary)) hpred
  have hpair : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ ↦ [(copy0 q.1.2, copy0 q.2), (copy1 q.1.2, copy1 q.2)])
      (encPair (encPair encGraph encUnary) encUnary) (encList encE) := by
    have h0 : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ (copy0 q.1.2, copy0 q.2))
        (encPair (encPair encGraph encUnary) encUnary) encE :=
      (computableInPolyTime_copy0_comp
        ((snd encGraph encUnary).comp' (fst (encPair encGraph encUnary) encUnary))).prod
        (computableInPolyTime_copy0_comp (snd (encPair encGraph encUnary) encUnary))
    have h1 : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ (copy1 q.1.2, copy1 q.2))
        (encPair (encPair encGraph encUnary) encUnary) encE :=
      (computableInPolyTime_copy1_comp
        ((snd encGraph encUnary).comp' (fst (encPair encGraph encUnary) encUnary))).prod
        (computableInPolyTime_copy1_comp (snd (encPair encGraph encUnary) encUnary))
    exact cons' h0 (cons' h1 (const []))
  have hcopy : ComputableInPolyTime
      (fun H : Graph ↦ (List.range H.distinctVertices.length).flatMap fun i ↦
        ((List.range H.distinctVertices.length).filter fun i' ↦ decide (i < i') &&
          H.adjBool (H.distinctVertices.getD i 0) (H.distinctVertices.getD i' 0)).flatMap fun i' ↦
            [(copy0 i, copy0 i'), (copy1 i, copy1 i')])
      encGraph (encList encE) :=
    flatMapWithInput hrn (flatMapWithInput hfilt hpair)
  have hg : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ ↦ gadgetEdges q.1.2 q.2)
      (encPair (encPair encGraph encUnary) encUnary) (encList encE) :=
    computableInPolyTime_gadgetEdges_comp
      ((snd encGraph encUnary).comp' (fst (encPair encGraph encUnary) encUnary))
      (snd (encPair encGraph encUnary) encUnary)
  have hgad : ComputableInPolyTime
      (fun H : Graph ↦ (List.range H.distinctVertices.length).flatMap fun i ↦
        (List.range (deficit H i)).flatMap fun r ↦ gadgetEdges i r)
      encGraph (encList encE) :=
    flatMapWithInput hrn (flatMapWithInput (range.comp' computableInPolyTime_deficit) hg)
  exact listAppend' hcopy hgad

@[fun_prop]
theorem computableInPolyTime_fourRegularize :
    ComputableInPolyTime fourRegularize encGraph encGraph :=
  encGraph_mk_polyTime computableInPolyTime_regVertices computableInPolyTime_regEdges

end FourRegularize

end Papers.arxiv_0902_3485
