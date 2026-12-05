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

public import PaperLib.Combinatorics.GraphFactor.ParityFactor
public import PaperLib.Combinatorics.SimpleGraph.DegreeSequence
import Mathlib.Data.List.Chain

/-!
# Spanning `f`-Factors, Undirected Two-Edge Swaps, and the Undirected Havel–Hakimi Reduction

This module formalizes the undirected preliminaries and baseline greedy reduction from Erdős,
Miklós, and Toroczkai (`arXiv:0905.4913v2`) under standard Lean axioms:

1. **Spanning `f`-factors and complete-graph specialization**: `Papers.arxiv_0905_4913.IsFFactor`
   characterizes spanning subgraphs `H ≤ G` with finite vertex neighborhoods of prescribed
   cardinalities `f` (guarding `Set.ncard` against infinite neighborhoods), and on `[Finite V]`
   bridges to diagonal `(f, f)`-factors (`SimpleGraph.IsGFFactor` and `SimpleGraph.HasGFFactor`)
   and `SimpleGraph.IsGraphical f`.
2. **Undirected two-edge swaps**: `Papers.arxiv_0905_4913.undirectedTwoSwap` and
   `Papers.arxiv_0905_4913.IsUndirectedTwoSwap` model elementary degree-preserving switches
   replacing two vertex-disjoint edges `{s(a, b), s(c, d)}` by `{s(a, c), s(b, d)}`, proving
   symmetry and exact preservation of neighborhood finiteness, neighbor-set cardinalities, and
   degrees.
3. **Undirected Havel–Hakimi characterization**: `Papers.arxiv_0905_4913.undirectedHHReduced`,
   the explicit two-edge swap chain reduction
   `Papers.arxiv_0905_4913.exists_isUndirectedTwoSwap_chain_prefix`, and the Havel–Hakimi
   equivalence `Papers.arxiv_0905_4913.isGraphical_iff_undirectedHHReduced` (allowing `d_1` to
   have no prescribed ordering relative to `d_2 ≥ ⋯ ≥ d_n > 0`).
4. **Non-vacuity and sharpness witnesses**: infinite-neighborhood guard witness
   `not_isFFactor_top_nat_zero` on `ℕ`, together with concrete `Fin 4` realizations, swaps, the
   path sequence `![1, 2, 2, 1]` illustrating `d 0 < d 1`, and refutation of `![3, 3, 1, 1]`.

## Main declarations

* `Papers.arxiv_0905_4913.IsFFactor`, `Papers.arxiv_0905_4913.IsFFactor.finite_neighborSet`,
  `Papers.arxiv_0905_4913.isFFactor_iff_ncard_of_finite`,
  `Papers.arxiv_0905_4913.isFFactor_iff_degree`,
  `Papers.arxiv_0905_4913.isFFactor_iff_isGFFactor`,
  `Papers.arxiv_0905_4913.exists_isFFactor_iff_hasGFFactor`,
  `Papers.arxiv_0905_4913.exists_isFFactor_top_iff_isGraphical`,
  `Papers.arxiv_0905_4913.hasGFFactor_top_iff_isGraphical`.
* `Papers.arxiv_0905_4913.undirectedTwoSwap`, `Papers.arxiv_0905_4913.IsUndirectedTwoSwap`,
  `Papers.arxiv_0905_4913.IsUndirectedTwoSwap.symm`,
  `Papers.arxiv_0905_4913.IsUndirectedTwoSwap.finite_neighborSet_iff`,
  `Papers.arxiv_0905_4913.IsUndirectedTwoSwap.ncard_neighborSet_eq`,
  `Papers.arxiv_0905_4913.IsUndirectedTwoSwap.degree_eq`,
  `Papers.arxiv_0905_4913.ncard_neighborSet_eq_of_isChain_isUndirectedTwoSwap`.
* `Papers.arxiv_0905_4913.undirectedHHReduced`,
  `Papers.arxiv_0905_4913.exists_isUndirectedTwoSwap_chain_prefix`,
  `Papers.arxiv_0905_4913.isGraphical_iff_undirectedHHReduced`,
  `Papers.arxiv_0905_4913.isGraphical_iff_undirectedHHReduced_of_lt`.
* `Papers.arxiv_0905_4913.not_isFFactor_top_nat_zero`,
  `Papers.arxiv_0905_4913.isFFactor_fin4_witness`,
  `Papers.arxiv_0905_4913.isUndirectedTwoSwap_fin4_witness`,
  `Papers.arxiv_0905_4913.isGraphical_fin4_path_witness`,
  `Papers.arxiv_0905_4913.not_isGraphical_fin4_3311`.

## Source correspondence

`EMT-directedHH09v2.tex`:
* Section 2 (`\label{sc:history}`, lines 83–86): `IsFFactor`, `isFFactor_def`, `isFFactor_iff`,
  `IsFFactor.le`, `IsFFactor.finite_neighborSet`, `IsFFactor.ncard_neighborSet_eq`,
  `IsFFactor.mono`, `isFFactor_top_iff`, `isFFactor_iff_ncard_of_finite`, `isFFactor_iff_degree`,
  `isFFactor_iff_isGFFactor`, `exists_isFFactor_iff_hasGFFactor`,
  `exists_isFFactor_top_iff_isGraphical`, `hasGFFactor_top_iff_isGraphical`,
  `not_isFFactor_top_nat_zero`.
* Section 3 (`\label{sc:detail}`, line 110): `undirectedTwoSwap`, `undirectedTwoSwap_def`,
  `undirectedTwoSwap_adj`, `IsUndirectedTwoSwap`, `isUndirectedTwoSwap_def`,
  `isUndirectedTwoSwap_iff`, `isUndirectedTwoSwap_iff_exists_ne`, `IsUndirectedTwoSwap.symm`,
  `isUndirectedTwoSwap_comm`, `IsUndirectedTwoSwap.finite_neighborSet_iff`,
  `IsUndirectedTwoSwap.ncard_neighborSet_eq`, `IsUndirectedTwoSwap.degree_eq`,
  `ncard_neighborSet_eq_of_isChain_isUndirectedTwoSwap`,
  `exists_isUndirectedTwoSwap_chain_prefix`.
* Section 3 Theorem 1 (`\label{tm:HH}`, lines 106–109): `undirectedHHReduced`,
  `undirectedHHReduced_def`, `undirectedHHReduced_apply`, `isGraphical_iff_undirectedHHReduced`,
  `isGraphical_iff_undirectedHHReduced_of_lt`, `isFFactor_fin4_witness`,
  `isUndirectedTwoSwap_fin4_witness`, `isGraphical_fin4_path_witness`,
  `not_isGraphical_fin4_3311`.
-/

@[expose] public section

namespace Papers.arxiv_0905_4913

/-! ### Spanning `f`-factors and complete-graph specialization -/

section FFactor

variable {V : Type*}

/-- A spanning subgraph `H` of a simple graph `G` is an *`f`-factor* of `G` if `H ≤ G` and every
vertex `v` has a finite neighbor set in `H` of cardinality `f v`. -/
def IsFFactor (H G : SimpleGraph V) (f : V → ℕ) : Prop :=
  H ≤ G ∧ ∀ v, (H.neighborSet v).Finite ∧ (H.neighborSet v).ncard = f v

/-- Definitional expansion of `IsFFactor`. -/
theorem isFFactor_def (H G : SimpleGraph V) (f : V → ℕ) :
    IsFFactor H G f =
      (H ≤ G ∧ ∀ v, (H.neighborSet v).Finite ∧ (H.neighborSet v).ncard = f v) := by
  rfl

/-- Characterization of `IsFFactor` in terms of subgraph inclusion, neighbor-set finiteness, and
neighbor-set cardinalities. -/
@[simp, grind =]
theorem isFFactor_iff {H G : SimpleGraph V} {f : V → ℕ} :
    IsFFactor H G f ↔
      H ≤ G ∧ ∀ v, (H.neighborSet v).Finite ∧ (H.neighborSet v).ncard = f v := by
  rfl

/-- An `f`-factor of `G` is a spanning subgraph of `G`. -/
theorem IsFFactor.le {H G : SimpleGraph V} {f : V → ℕ} (h : IsFFactor H G f) : H ≤ G :=
  h.1

/-- Every vertex `v` in an `f`-factor `H` has a finite neighbor set in `H`. -/
theorem IsFFactor.finite_neighborSet {H G : SimpleGraph V} {f : V → ℕ}
    (h : IsFFactor H G f) (v : V) : (H.neighborSet v).Finite :=
  (h.2 v).1

/-- Every vertex `v` in an `f`-factor `H` has neighbor-set cardinality `f v`. -/
theorem IsFFactor.ncard_neighborSet_eq {H G : SimpleGraph V} {f : V → ℕ}
    (h : IsFFactor H G f) (v : V) : (H.neighborSet v).ncard = f v :=
  (h.2 v).2

/-- Monotonicity of `IsFFactor` in the host graph `G`. -/
theorem IsFFactor.mono {H G G' : SimpleGraph V} {f : V → ℕ}
    (h : IsFFactor H G f) (hGG' : G ≤ G') : IsFFactor H G' f :=
  ⟨h.le.trans hGG', h.2⟩

/-- In the complete simple graph `⊤`, `IsFFactor H ⊤ f` reduces to `H` having finite vertex
neighborhoods of cardinality `f`. -/
theorem isFFactor_top_iff {H : SimpleGraph V} {f : V → ℕ} :
    IsFFactor H ⊤ f ↔ ∀ v, (H.neighborSet v).Finite ∧ (H.neighborSet v).ncard = f v := by
  simp [isFFactor_iff]

/-- On a finite vertex type, neighborhood finiteness is automatic, so `IsFFactor H G f` reduces to
`H ≤ G` and `(H.neighborSet v).ncard = f v` for all `v`. -/
theorem isFFactor_iff_ncard_of_finite [Finite V] {H G : SimpleGraph V} {f : V → ℕ} :
    IsFFactor H G f ↔ H ≤ G ∧ ∀ v, (H.neighborSet v).ncard = f v := by
  simp [isFFactor_iff, Set.toFinite]

/-- On a finite vertex type with decidable adjacency in `H`, `IsFFactor H G f` is equivalent to
`H ≤ G` and `H.degree v = f v` for all `v`. -/
theorem isFFactor_iff_degree [Fintype V] {H G : SimpleGraph V} [DecidableRel H.Adj]
    {f : V → ℕ} :
    IsFFactor H G f ↔ H ≤ G ∧ ∀ v, H.degree v = f v := by
  simp_rw [isFFactor_iff_ncard_of_finite, H.ncard_neighborSet]

/-- On a finite vertex type `V`, an `f`-factor of `G` is precisely a diagonal `(f, f)`-factor
(`SimpleGraph.IsGFFactor f f G`). -/
theorem isFFactor_iff_isGFFactor [Finite V] {H G : SimpleGraph V} {f : V → ℕ} :
    IsFFactor H G f ↔ H.IsGFFactor f f G := by
  rw [isFFactor_iff_ncard_of_finite, SimpleGraph.isGFFactor_iff]
  refine ⟨fun ⟨hle, hdeg⟩ ↦ ⟨hle, fun v ↦ ?_⟩, fun ⟨hle, hdeg⟩ ↦ ⟨hle, fun v ↦ ?_⟩⟩
  · have hv := hdeg v
    omega
  · have hv := hdeg v
    omega

/-- On a finite vertex type `V`, existence of an `f`-factor in `G` is equivalent to
`G.HasGFFactor f f`. -/
theorem exists_isFFactor_iff_hasGFFactor [Finite V] {G : SimpleGraph V} {f : V → ℕ} :
    (∃ H : SimpleGraph V, IsFFactor H G f) ↔ G.HasGFFactor f f := by
  rw [SimpleGraph.hasGFFactor_iff]
  exact exists_congr fun _ ↦ isFFactor_iff_isGFFactor

/-- On a finite vertex type `V`, specialization of the `f`-factor existence problem to the complete
simple graph `⊤` shows that `⊤` admits an `f`-factor if and only if `f` is a graphical degree
sequence (`SimpleGraph.IsGraphical f`). -/
theorem exists_isFFactor_top_iff_isGraphical [Finite V] {f : V → ℕ} :
    (∃ H : SimpleGraph V, IsFFactor H ⊤ f) ↔ SimpleGraph.IsGraphical f := by
  rw [SimpleGraph.isGraphical_def]
  exact exists_congr fun _ ↦ by rw [isFFactor_iff_ncard_of_finite]; simp

/-- On a finite vertex type `V`, diagonal `(f, f)`-factor existence on `⊤` is equivalent to
`SimpleGraph.IsGraphical f`. -/
theorem hasGFFactor_top_iff_isGraphical [Finite V] {f : V → ℕ} :
    (⊤ : SimpleGraph V).HasGFFactor f f ↔ SimpleGraph.IsGraphical f := by
  rw [← exists_isFFactor_iff_hasGFFactor, exists_isFFactor_top_iff_isGraphical]

end FFactor

/-! ### Undirected two-edge swaps -/

section TwoSwap

variable {V : Type*}

/-- Elementary undirected two-edge swap operation removing `{s(a, b), s(c, d)}` from `G` and
inserting `{s(a, c), s(b, d)}`. -/
def undirectedTwoSwap (G : SimpleGraph V) (a b c d : V) : SimpleGraph V :=
  (G \ SimpleGraph.fromEdgeSet {s(a, b), s(c, d)}) ⊔ SimpleGraph.fromEdgeSet {s(a, c), s(b, d)}

/-- Definitional expansion of `undirectedTwoSwap`. -/
theorem undirectedTwoSwap_def (G : SimpleGraph V) (a b c d : V) :
    undirectedTwoSwap G a b c d =
      (G \ SimpleGraph.fromEdgeSet {s(a, b), s(c, d)}) ⊔
        SimpleGraph.fromEdgeSet {s(a, c), s(b, d)} := by
  rfl

/-- Adjacency characterization of `undirectedTwoSwap G a b c d` when `a ≠ c` and `b ≠ d`. -/
theorem undirectedTwoSwap_adj (G : SimpleGraph V) {a b c d u v : V}
    (hac : a ≠ c) (hbd : b ≠ d) :
    (undirectedTwoSwap G a b c d).Adj u v ↔
      (G.Adj u v ∧ s(u, v) ≠ s(a, b) ∧ s(u, v) ≠ s(c, d)) ∨
        s(u, v) = s(a, c) ∨ s(u, v) = s(b, d) := by
  simp only [undirectedTwoSwap, SimpleGraph.sup_adj, SimpleGraph.sdiff_adj,
    SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨huv, hnot⟩ | ⟨heq | heq, _⟩)
    · exact Or.inl ⟨huv, fun hs ↦ hnot ⟨Or.inl hs, huv.ne⟩, fun hs ↦ hnot ⟨Or.inr hs, huv.ne⟩⟩
    · exact Or.inr (Or.inl heq)
    · exact Or.inr (Or.inr heq)
  · rintro (⟨huv, hne1, hne2⟩ | heq | heq)
    · refine Or.inl ⟨huv, ?_⟩
      rintro ⟨h1 | h2, _⟩
      · exact hne1 h1
      · exact hne2 h2
    · refine Or.inr ⟨Or.inl heq, fun h ↦ ?_⟩
      subst h
      have hdiag : (s(u, u) : Sym2 V).IsDiag := Sym2.mk_isDiag_iff.mpr rfl
      rw [heq, Sym2.mk_isDiag_iff] at hdiag
      exact hac hdiag
    · refine Or.inr ⟨Or.inr heq, fun h ↦ ?_⟩
      subst h
      have hdiag : (s(u, u) : Sym2 V).IsDiag := Sym2.mk_isDiag_iff.mpr rfl
      rw [heq, Sym2.mk_isDiag_iff] at hdiag
      exact hbd hdiag

/-- `IsUndirectedTwoSwap G G'` holds when `G'` arises from `G` by replacing two vertex-disjoint
edges `s(a, b)` and `s(c, d)` of `G` with two non-edges `s(a, c)` and `s(b, d)` of `G` across four
pairwise distinct vertices `a, b, c, d`. -/
def IsUndirectedTwoSwap (G G' : SimpleGraph V) : Prop :=
  ∃ a b c d : V, [a, b, c, d].Nodup ∧
    G.Adj a b ∧ G.Adj c d ∧ ¬ G.Adj a c ∧ ¬ G.Adj b d ∧
    G' = undirectedTwoSwap G a b c d

/-- Definitional expansion of `IsUndirectedTwoSwap`. -/
theorem isUndirectedTwoSwap_def (G G' : SimpleGraph V) :
    IsUndirectedTwoSwap G G' =
      (∃ a b c d : V, [a, b, c, d].Nodup ∧
        G.Adj a b ∧ G.Adj c d ∧ ¬ G.Adj a c ∧ ¬ G.Adj b d ∧
        G' = undirectedTwoSwap G a b c d) := by
  rfl

/-- Unfolding equivalence for `IsUndirectedTwoSwap`. -/
@[simp, grind =]
theorem isUndirectedTwoSwap_iff {G G' : SimpleGraph V} :
    IsUndirectedTwoSwap G G' ↔
      ∃ a b c d : V, [a, b, c, d].Nodup ∧
        G.Adj a b ∧ G.Adj c d ∧ ¬ G.Adj a c ∧ ¬ G.Adj b d ∧
        G' = undirectedTwoSwap G a b c d := by
  rfl

private lemma nodup_four_of_adj {G : SimpleGraph V} {a b c d : V}
    (hac : a ≠ c) (hbd : b ≠ d)
    (hab : G.Adj a b) (hcd : G.Adj c d) (hnac : ¬ G.Adj a c) :
    [a, b, c, d].Nodup := by
  have hab_ne : a ≠ b := hab.ne
  have hcd_ne : c ≠ d := hcd.ne
  have had_ne : a ≠ d := by
    rintro rfl
    exact hnac hcd.symm
  have hbc_ne : b ≠ c := by
    rintro rfl
    exact hnac hab
  simp [List.nodup_cons, hab_ne, hac, had_ne, hbc_ne, hbd, hcd_ne]

/-- Equivalent characterization of `IsUndirectedTwoSwap`: the non-loop guards `a ≠ c` and `b ≠ d`
together with the four edge/non-edge conditions automatically force `[a, b, c, d].Nodup`. -/
theorem isUndirectedTwoSwap_iff_exists_ne {G G' : SimpleGraph V} :
    IsUndirectedTwoSwap G G' ↔
      ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧
        G.Adj a b ∧ G.Adj c d ∧ ¬ G.Adj a c ∧ ¬ G.Adj b d ∧
        G' = undirectedTwoSwap G a b c d := by
  constructor
  · rintro ⟨a, b, c, d, hnodup, hab, hcd, hnac, hnbd, rfl⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
    exact ⟨a, b, c, d, hnodup.1.2.1, hnodup.2.1.2, hab, hcd, hnac, hnbd, rfl⟩
  · rintro ⟨a, b, c, d, hac, hbd, hab, hcd, hnac, hnbd, rfl⟩
    exact ⟨a, b, c, d, nodup_four_of_adj hac hbd hab hcd hnac, hab, hcd, hnac, hnbd, rfl⟩

private lemma neighborSet_undirectedTwoSwap (G : SimpleGraph V) {a b c d : V}
    (hnodup : [a, b, c, d].Nodup) :
    (undirectedTwoSwap G a b c d).neighborSet a = insert c (G.neighborSet a \ {b}) ∧
    (undirectedTwoSwap G a b c d).neighborSet b = insert d (G.neighborSet b \ {a}) ∧
    (undirectedTwoSwap G a b c d).neighborSet c = insert a (G.neighborSet c \ {d}) ∧
    (undirectedTwoSwap G a b c d).neighborSet d = insert b (G.neighborSet d \ {c}) ∧
    ∀ v, v ≠ a → v ≠ b → v ≠ c → v ≠ d →
      (undirectedTwoSwap G a b c d).neighborSet v = G.neighborSet v := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
  rcases hnodup with ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd, _⟩
  refine ⟨?_, ?_, ?_, ?_, fun v hva hvb hvc hvd ↦ ?_⟩
  all_goals
    ext w
    simp only [SimpleGraph.mem_neighborSet, undirectedTwoSwap_adj G hac hbd, Set.mem_insert_iff,
      Set.mem_sdiff, Set.mem_singleton_iff, Sym2.eq_iff]
    grind [SimpleGraph.adj_comm, SimpleGraph.ne_of_adj]

private lemma insert_sdiff_insert_sdiff {S : Set V} {x y : V} (hx : x ∈ S) (hy : y ∉ S) :
    insert x ((insert y (S \ {x})) \ {y}) = S := by
  ext z
  simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  grind

/-- `IsUndirectedTwoSwap` is symmetric: reversing the swap on `(a, c, b, d)` recovers `G` from
`G'`. -/
theorem IsUndirectedTwoSwap.symm {G G' : SimpleGraph V} (h : IsUndirectedTwoSwap G G') :
    IsUndirectedTwoSwap G' G := by
  rcases h with ⟨a, b, c, d, hnodup, hab, hcd, hnac, hnbd, rfl⟩
  let G' := undirectedTwoSwap G a b c d
  obtain ⟨hNa, hNb, hNc, hNd, hNother⟩ := neighborSet_undirectedTwoSwap G hnodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
  rcases hnodup with ⟨⟨hab_ne, hac_ne, had_ne⟩, ⟨hbc_ne, hbd_ne⟩, hcd_ne, _⟩
  have hcb_ne : c ≠ b := Ne.symm hbc_ne
  have hnodup' : [a, c, b, d].Nodup := by
    simp [List.nodup_cons, hac_ne, hab_ne, had_ne, hcb_ne, hcd_ne, hbd_ne]
  obtain ⟨hNa', hNc', hNb', hNd', hNother'⟩ := neighborSet_undirectedTwoSwap G' hnodup'
  refine ⟨a, c, b, d, hnodup', ?_, ?_, ?_, ?_, ?_⟩
  · rw [undirectedTwoSwap_adj G hac_ne hbd_ne]; exact Or.inr (Or.inl rfl)
  · rw [undirectedTwoSwap_adj G hac_ne hbd_ne]; exact Or.inr (Or.inr rfl)
  · rw [undirectedTwoSwap_adj G hac_ne hbd_ne]; simp only [Sym2.eq_iff]; grind
  · rw [undirectedTwoSwap_adj G hac_ne hbd_ne]; simp only [Sym2.eq_iff]; grind
  · ext u v
    simp only [← SimpleGraph.mem_neighborSet]
    suffices hN : (undirectedTwoSwap G' a c b d).neighborSet u = G.neighborSet u by rw [hN]
    by_cases hua : u = a
    · subst hua; rw [hNa', hNa]; exact insert_sdiff_insert_sdiff hab hnac
    · by_cases hub : u = b
      · subst hub; rw [hNb', hNb]; exact insert_sdiff_insert_sdiff hab.symm hnbd
      · by_cases huc : u = c
        · subst huc; rw [hNc', hNc]
          exact insert_sdiff_insert_sdiff hcd (fun hca ↦ hnac hca.symm)
        · by_cases hud : u = d
          · subst hud; rw [hNd', hNd]
            exact insert_sdiff_insert_sdiff hcd.symm (fun hdb ↦ hnbd hdb.symm)
          · rw [hNother' u hua huc hub hud, hNother u hua hub huc hud]

/-- Symmetry equivalence for `IsUndirectedTwoSwap`. -/
theorem isUndirectedTwoSwap_comm {G G' : SimpleGraph V} :
    IsUndirectedTwoSwap G G' ↔ IsUndirectedTwoSwap G' G :=
  ⟨IsUndirectedTwoSwap.symm, IsUndirectedTwoSwap.symm⟩

private lemma finite_neighborSet_of_isUndirectedTwoSwap {G G' : SimpleGraph V}
    (h : IsUndirectedTwoSwap G G') {v : V} (hfin : (G.neighborSet v).Finite) :
    (G'.neighborSet v).Finite := by
  rcases h with ⟨a, b, c, d, hnodup, _, _, _, _, rfl⟩
  obtain ⟨hNa, hNb, hNc, hNd, hNother⟩ := neighborSet_undirectedTwoSwap G hnodup
  by_cases hva : v = a
  · subst hva; rw [hNa]; exact hfin.sdiff.insert c
  · by_cases hvb : v = b
    · subst hvb; rw [hNb]; exact hfin.sdiff.insert d
    · by_cases hvc : v = c
      · subst hvc; rw [hNc]; exact hfin.sdiff.insert a
      · by_cases hvd : v = d
        · subst hvd; rw [hNd]; exact hfin.sdiff.insert b
        · rwa [hNother v hva hvb hvc hvd]

/-- An undirected two-edge swap preserves finiteness of `G.neighborSet v` at every vertex `v`. -/
theorem IsUndirectedTwoSwap.finite_neighborSet_iff {G G' : SimpleGraph V}
    (h : IsUndirectedTwoSwap G G') (v : V) :
    (G'.neighborSet v).Finite ↔ (G.neighborSet v).Finite :=
  ⟨finite_neighborSet_of_isUndirectedTwoSwap h.symm,
    finite_neighborSet_of_isUndirectedTwoSwap h⟩

/-- An undirected two-edge swap preserves `(G.neighborSet v).ncard` at every vertex `v`. -/
theorem IsUndirectedTwoSwap.ncard_neighborSet_eq {G G' : SimpleGraph V}
    (h : IsUndirectedTwoSwap G G') (v : V) :
    (G'.neighborSet v).ncard = (G.neighborSet v).ncard := by
  rcases h with ⟨a, b, c, d, hnodup, hab, hcd, hnac, hnbd, rfl⟩
  obtain ⟨hNa, hNb, hNc, hNd, hNother⟩ := neighborSet_undirectedTwoSwap G hnodup
  by_cases hva : v = a
  · subst hva; rw [hNa]; exact Set.ncard_exchange hnac hab
  · by_cases hvb : v = b
    · subst hvb; rw [hNb]; exact Set.ncard_exchange hnbd hab.symm
    · by_cases hvc : v = c
      · subst hvc; rw [hNc]; exact Set.ncard_exchange (fun hca ↦ hnac hca.symm) hcd
      · by_cases hvd : v = d
        · subst hvd; rw [hNd]; exact Set.ncard_exchange (fun hdb ↦ hnbd hdb.symm) hcd.symm
        · rw [hNother v hva hvb hvc hvd]

/-- On a finite vertex type, an undirected two-edge swap preserves `SimpleGraph.degree` at every
vertex. -/
theorem IsUndirectedTwoSwap.degree_eq [Fintype V] {G G' : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (h : IsUndirectedTwoSwap G G') (v : V) :
    G'.degree v = G.degree v := by
  rw [← G'.ncard_neighborSet v, ← G.ncard_neighborSet v]
  exact h.ncard_neighborSet_eq v

/-- Every chain of `IsUndirectedTwoSwap` steps preserves vertex neighbor-set cardinalities from its
head to its last graph. -/
theorem ncard_neighborSet_eq_of_isChain_isUndirectedTwoSwap
    {l : List (SimpleGraph V)} {G G' : SimpleGraph V}
    (hchain : l.IsChain IsUndirectedTwoSwap)
    (hhead : l.head? = some G) (hlast : l.getLast? = some G') (v : V) :
    (G'.neighborSet v).ncard = (G.neighborSet v).ncard := by
  induction l generalizing G G' with
  | nil => simp at hhead
  | cons H₁ rest ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      rw [← hlast]
    | cons H₂ tail =>
      rcases List.isChain_cons_cons.mp hchain with ⟨hstep, hrest⟩
      have hlast' : (H₂ :: tail).getLast? = some G' := by
        simpa [List.getLast?_cons_cons] using hlast
      rw [ih hrest rfl hlast', hstep.ncard_neighborSet_eq v]

end TwoSwap

/-! ### Undirected Havel–Hakimi reduction -/

section HavelHakimi

/-- The Havel–Hakimi reduced degree sequence on `Fin (n - 1)` obtained from `d : Fin n → ℕ`
(`3 ≤ n`, `d 0 < n`) by deleting vertex `0` and decrementing the degrees of the first `d 0`
remaining vertices `1, ..., d 0` (i.e. those `≤ ⟨d 0, hd_lt⟩`). -/
def undirectedHHReduced {n : ℕ} (hn : 3 ≤ n) (d : Fin n → ℕ)
    (hd_lt : d ⟨0, by omega⟩ < n) : Fin (n - 1) → ℕ :=
  fun j ↦
    if (⟨j.1 + 1, by omega⟩ : Fin n) ≤ ⟨d ⟨0, by omega⟩, hd_lt⟩ then
      d ⟨j.1 + 1, by omega⟩ - 1
    else
      d ⟨j.1 + 1, by omega⟩

/-- Definitional expansion of `undirectedHHReduced`. -/
theorem undirectedHHReduced_def {n : ℕ} (hn : 3 ≤ n) (d : Fin n → ℕ)
    (hd_lt : d ⟨0, by omega⟩ < n) :
    undirectedHHReduced hn d hd_lt =
      fun j ↦
        if (⟨j.1 + 1, by omega⟩ : Fin n) ≤ ⟨d ⟨0, by omega⟩, hd_lt⟩ then
          d ⟨j.1 + 1, by omega⟩ - 1
        else
          d ⟨j.1 + 1, by omega⟩ := by
  rfl

/-- Pointwise evaluation formula for `undirectedHHReduced`. -/
@[simp, grind =]
theorem undirectedHHReduced_apply {n : ℕ} (hn : 3 ≤ n) (d : Fin n → ℕ)
    (hd_lt : d ⟨0, by omega⟩ < n) (j : Fin (n - 1)) :
    undirectedHHReduced hn d hd_lt j =
      if j.1 < d ⟨0, by omega⟩ then d ⟨j.1 + 1, by omega⟩ - 1
      else d ⟨j.1 + 1, by omega⟩ := by
  simp only [undirectedHHReduced, Fin.le_def]
  split_ifs <;> omega

private def finSuccEmb {n : ℕ} (hn : 3 ≤ n) : Fin (n - 1) ↪ Fin n :=
  ⟨fun j ↦ ⟨j.1 + 1, by omega⟩, fun a b hab ↦ by
    ext
    have := congrArg Fin.val hab
    simpa using this⟩

@[simp]
private lemma finSuccEmb_val {n : ℕ} (hn : 3 ≤ n) (j : Fin (n - 1)) :
    (finSuccEmb hn j).1 = j.1 + 1 :=
  rfl

private lemma finSuccEmb_ne_zero {n : ℕ} (hn : 3 ≤ n) (j : Fin (n - 1)) :
    finSuccEmb hn j ≠ ⟨0, by omega⟩ := by
  intro h
  have := congrArg Fin.val h
  simp at this

private lemma ncard_prefixSet {n k : ℕ} (hk : k < n) :
    ({v : Fin n | 1 ≤ v.1 ∧ v.1 ≤ k}).ncard = k := by
  have hfinj : Function.Injective (fun i : Fin k ↦ (⟨i.1 + 1, by omega⟩ : Fin n)) := by
    intro a b hab
    ext
    have := congrArg Fin.val hab
    simpa using this
  have hset : {v : Fin n | 1 ≤ v.1 ∧ v.1 ≤ k} =
      (fun i : Fin k ↦ (⟨i.1 + 1, by omega⟩ : Fin n)) '' Set.univ := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and]
    constructor
    · rintro ⟨hv1, hvk⟩
      exact ⟨⟨v.1 - 1, by omega⟩, by ext; dsimp; omega⟩
    · rintro ⟨i, rfl⟩
      dsimp
      omega
  rw [hset, Set.ncard_image_of_injective _ hfinj, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]

private lemma exists_swap_partner {n : ℕ} {G : SimpleGraph (Fin n)} {v₀ u w : Fin n}
    (hv₀u : v₀ ≠ u) (hw_adj : G.Adj v₀ w) (hu_not_adj : ¬ G.Adj v₀ u)
    (hdw_pos : 0 < (G.neighborSet w).ncard)
    (hd_le : (G.neighborSet w).ncard ≤ (G.neighborSet u).ncard) :
    ∃ z : Fin n, G.Adj u z ∧ z ≠ w ∧ ¬ G.Adj w z := by
  by_contra hno
  push Not at hno
  have hsub : G.neighborSet u \ {w} ⊆ G.neighborSet w \ {v₀, u} := by
    intro z ⟨huz, hzw⟩
    rw [Set.mem_singleton_iff] at hzw
    rw [SimpleGraph.mem_neighborSet] at huz
    have hzv₀ : z ≠ v₀ := fun h ↦ hu_not_adj (h ▸ huz).symm
    exact ⟨hno z huz hzw, by simp [hzv₀, huz.ne.symm]⟩
  have hcard_le : (G.neighborSet u \ {w}).ncard ≤ (G.neighborSet w \ {v₀, u}).ncard :=
    Set.ncard_le_ncard hsub
  have hv₀_mem_w : v₀ ∈ G.neighborSet w := hw_adj.symm
  by_cases huw_adj : G.Adj u w
  · have hw_mem_u : w ∈ G.neighborSet u := huw_adj
    have hu_mem_w : u ∈ G.neighborSet w \ {v₀} :=
      ⟨huw_adj.symm, Set.mem_singleton_iff.not.mpr hv₀u.symm⟩
    have h1 := Set.ncard_sdiff_singleton_add_one hw_mem_u
    have hsplit : G.neighborSet w \ {v₀, u} = (G.neighborSet w \ {v₀}) \ {u} := by
      ext x; simp [and_assoc]
    have h2 : (G.neighborSet w \ {v₀, u}).ncard + 1 = (G.neighborSet w \ {v₀}).ncard := by
      rw [hsplit]; exact Set.ncard_sdiff_singleton_add_one hu_mem_w
    have h3 := Set.ncard_sdiff_singleton_add_one hv₀_mem_w
    omega
  · have h1 : G.neighborSet u \ {w} = G.neighborSet u := Set.sdiff_singleton_eq_self huw_adj
    have hsub_w : G.neighborSet w \ {v₀, u} ⊆ G.neighborSet w \ {v₀} :=
      fun _ hx ↦ ⟨hx.1, fun hx0 ↦ hx.2 (Or.inl hx0)⟩
    have h2 := Set.ncard_le_ncard hsub_w
    have h3 := Set.ncard_sdiff_singleton_add_one hv₀_mem_w
    have hstrict : (G.neighborSet u).ncard < (G.neighborSet w).ncard := by
      calc
        (G.neighborSet u).ncard ≤ (G.neighborSet w \ {v₀}).ncard := by
          rw [← h1]; exact hcard_le.trans h2
        _ = (G.neighborSet w).ncard - 1 := by omega
        _ < (G.neighborSet w).ncard := Nat.sub_lt hdw_pos Nat.one_pos
    exact absurd hd_le (not_le_of_gt hstrict)

private lemma chain_prefix_aux {n : ℕ} (hn : 3 ≤ n) (d : Fin n → ℕ)
    (hd0 : 0 < d ⟨0, by omega⟩)
    (hd_anti : ∀ i j : Fin n, 1 ≤ i.1 → i ≤ j → d j ≤ d i)
    (hd_pos : ∀ i : Fin n, 1 ≤ i.1 → 0 < d i)
    (hd_lt : d ⟨0, by omega⟩ < n) :
    ∀ (m : ℕ) (G : SimpleGraph (Fin n)),
      (∀ v, (G.neighborSet v).ncard = d v) →
      (({v : Fin n | 1 ≤ v.1 ∧ v.1 ≤ d ⟨0, by omega⟩} \
        G.neighborSet ⟨0, by omega⟩).ncard = m) →
      ∃ (G' : SimpleGraph (Fin n)) (l : List (SimpleGraph (Fin n))),
        l ≠ [] ∧ l.head? = some G ∧ l.getLast? = some G' ∧
        l.IsChain IsUndirectedTwoSwap ∧
        (∀ v, (G'.neighborSet v).ncard = d v) ∧
        G'.neighborSet ⟨0, by omega⟩ = {v : Fin n | 1 ≤ v.1 ∧ v.1 ≤ d ⟨0, by omega⟩} := by
  have hT_card : ({v : Fin n | 1 ≤ v.1 ∧ v.1 ≤ d ⟨0, by omega⟩}).ncard = d ⟨0, by omega⟩ :=
    ncard_prefixSet hd_lt
  intro m
  induction m with
  | zero =>
    intro G hG hm
    have hsub := Set.sdiff_eq_empty.mp ((Set.ncard_eq_zero).mp hm)
    have hN_eq : G.neighborSet ⟨0, by omega⟩ = {v : Fin n | 1 ≤ v.1 ∧ v.1 ≤ d ⟨0, by omega⟩} :=
      (Set.eq_of_subset_of_ncard_le hsub (by rw [hG ⟨0, by omega⟩, hT_card])).symm
    exact ⟨G, [G], List.cons_ne_nil _ _, rfl, rfl, List.isChain_singleton G, hG, hN_eq⟩
  | succ m ih =>
    intro G hG hm
    obtain ⟨u, huT, hu_notN⟩ : ({v : Fin n | 1 ≤ v.1 ∧ v.1 ≤ d ⟨0, by omega⟩} \
        G.neighborSet ⟨0, by omega⟩).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by omega)
    have hne_w : (G.neighborSet ⟨0, by omega⟩ \
        {v : Fin n | 1 ≤ v.1 ∧ v.1 ≤ d ⟨0, by omega⟩}).Nonempty := by
      by_contra h_empty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h_empty
      have hN_eq := Set.eq_of_subset_of_ncard_le h_empty (by rw [hT_card, hG ⟨0, by omega⟩])
      exact hu_notN (hN_eq ▸ huT)
    rcases hne_w with ⟨w, hwN, hw_notT⟩
    have hu_bounds : 1 ≤ u.1 ∧ u.1 ≤ d ⟨0, by omega⟩ := huT
    have hw_adj : G.Adj ⟨0, by omega⟩ w := hwN
    have hu_not_adj : ¬ G.Adj ⟨0, by omega⟩ u := hu_notN
    have hw1 : 1 ≤ w.1 := by
      have hw0 : w.1 ≠ 0 := fun h0 ↦ hw_adj.ne (Fin.ext (by simpa using h0.symm))
      omega
    have hw_gt : d ⟨0, by omega⟩ < w.1 := by
      simp only [Set.mem_ofPred_eq, not_and] at hw_notT
      have := hw_notT hw1
      omega
    let k : Fin n := ⟨d ⟨0, by omega⟩, hd_lt⟩
    have hdw_le_du : d w ≤ d u :=
      (hd_anti k w hd0 (Fin.le_def.mpr (by dsimp [k]; omega))).trans
        (hd_anti u k hu_bounds.1 (Fin.le_def.mpr hu_bounds.2))
    have hdw_pos : 0 < (G.neighborSet w).ncard := by rw [hG w]; exact hd_pos w hw1
    have hv₀u : (⟨0, by omega⟩ : Fin n) ≠ u := by
      intro h0; have := congrArg Fin.val h0; dsimp at this; omega
    obtain ⟨z, huz, hzw, hnwz⟩ := exists_swap_partner hv₀u hw_adj hu_not_adj hdw_pos
      (by rw [hG w, hG u]; exact hdw_le_du)
    let G₁ := undirectedTwoSwap G ⟨0, by omega⟩ w u z
    have hswap : IsUndirectedTwoSwap G G₁ := by
      rw [isUndirectedTwoSwap_iff_exists_ne]
      exact ⟨⟨0, by omega⟩, w, u, z, hv₀u, hzw.symm, hw_adj, huz, hu_not_adj, hnwz, rfl⟩
    have hG₁ : ∀ v, (G₁.neighborSet v).ncard = d v := fun v ↦ by
      rw [hswap.ncard_neighborSet_eq v, hG v]
    have hnodup : [⟨0, by omega⟩, w, u, z].Nodup :=
      nodup_four_of_adj hv₀u hzw.symm hw_adj huz hu_not_adj
    have hN₁_v₀ : G₁.neighborSet ⟨0, by omega⟩ = insert u (G.neighborSet ⟨0, by omega⟩ \ {w}) :=
      (neighborSet_undirectedTwoSwap G hnodup).1
    have hdiff_G₁ :
        {v : Fin n | 1 ≤ v.1 ∧ v.1 ≤ d ⟨0, by omega⟩} \ G₁.neighborSet ⟨0, by omega⟩ =
          ({v : Fin n | 1 ≤ v.1 ∧ v.1 ≤ d ⟨0, by omega⟩} \
            G.neighborSet ⟨0, by omega⟩) \ {u} := by
      ext x
      rw [hN₁_v₀]
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hxT, hnot⟩
        push Not at hnot
        refine ⟨⟨hxT, fun hxN ↦ ?_⟩, hnot.1⟩
        exact (fun h : x = w ↦ hw_notT (h ▸ hxT)) (hnot.2 hxN)
      · rintro ⟨⟨hxT, hx_notN⟩, hxu⟩
        refine ⟨hxT, ?_⟩
        rintro (rfl | ⟨hxN, _⟩)
        · exact hxu rfl
        · exact hx_notN hxN
    have hu_mem_diff : u ∈ {v : Fin n | 1 ≤ v.1 ∧ v.1 ≤ d ⟨0, by omega⟩} \
        G.neighborSet ⟨0, by omega⟩ := ⟨huT, hu_notN⟩
    have hm₁ :
        ({v : Fin n | 1 ≤ v.1 ∧ v.1 ≤ d ⟨0, by omega⟩} \
          G₁.neighborSet ⟨0, by omega⟩).ncard = m := by
      have h_add := Set.ncard_sdiff_singleton_add_one hu_mem_diff
      rw [hdiff_G₁]
      omega
    obtain ⟨G', l₁, hl₁_ne, hl₁_head, hl₁_last, hl₁_chain, hG', hN'⟩ := ih G₁ hG₁ hm₁
    cases l₁ with
    | nil => exact absurd rfl hl₁_ne
    | cons H tail =>
      simp only [List.head?_cons, Option.some.injEq] at hl₁_head
      subst hl₁_head
      refine ⟨G', G :: G₁ :: tail, List.cons_ne_nil _ _, rfl, ?_,
        List.IsChain.cons_cons hswap hl₁_chain, hG', hN'⟩
      simpa [List.getLast?_cons_cons] using hl₁_last

/-- Any realization `G` of a positive degree sequence `d : Fin n → ℕ` (`3 ≤ n`, `d 0 > 0`,
`d 1 ≥ ⋯ ≥ d (n - 1) > 0`) satisfies `d 0 < n` and can be transformed by a finite chain of
undirected two-edge swaps (`IsUndirectedTwoSwap`) into a realization `G'` of `d` in which vertex
`0` is adjacent precisely to `{1, ..., d 0}`. -/
theorem exists_isUndirectedTwoSwap_chain_prefix {n : ℕ} (hn : 3 ≤ n) (d : Fin n → ℕ)
    (hd0 : 0 < d ⟨0, by omega⟩)
    (hd_anti : ∀ i j : Fin n, 1 ≤ i.1 → i ≤ j → d j ≤ d i)
    (hd_pos : ∀ i : Fin n, 1 ≤ i.1 → 0 < d i)
    (G : SimpleGraph (Fin n)) (hG : ∀ v, (G.neighborSet v).ncard = d v) :
    d ⟨0, by omega⟩ < n ∧
      ∃ (G' : SimpleGraph (Fin n)) (l : List (SimpleGraph (Fin n))),
        l ≠ [] ∧ l.head? = some G ∧ l.getLast? = some G' ∧
        l.IsChain IsUndirectedTwoSwap ∧
        (∀ v, (G'.neighborSet v).ncard = d v) ∧
        G'.neighborSet ⟨0, by omega⟩ = {v : Fin n | 1 ≤ v.1 ∧ v.1 ≤ d ⟨0, by omega⟩} := by
  have hd_graph : SimpleGraph.IsGraphical d := (SimpleGraph.isGraphical_def d).mpr ⟨G, hG⟩
  have hd_lt : d ⟨0, by omega⟩ < n := by
    simpa [Fintype.card_fin] using hd_graph.lt_card ⟨0, by omega⟩
  exact ⟨hd_lt, chain_prefix_aux hn d hd0 hd_anti hd_pos hd_lt _ G hG rfl⟩

/-- Undirected Havel–Hakimi theorem: for `3 ≤ n` and `d : Fin n → ℕ` with `d 0 > 0` and
`d 1 ≥ ⋯ ≥ d (n - 1) > 0` (with no ordering constraint between `d 0` and `d 1, ..., d (n - 1)`),
`d` is graphical if and only if `d 0 < n` and the reduced sequence
`undirectedHHReduced hn d hd_lt` on `Fin (n - 1)` is graphical. -/
theorem isGraphical_iff_undirectedHHReduced {n : ℕ} (hn : 3 ≤ n) (d : Fin n → ℕ)
    (hd0 : 0 < d ⟨0, by omega⟩)
    (hd_anti : ∀ i j : Fin n, 1 ≤ i.1 → i ≤ j → d j ≤ d i)
    (hd_pos : ∀ i : Fin n, 1 ≤ i.1 → 0 < d i) :
    SimpleGraph.IsGraphical d ↔
      ∃ hd_lt : d ⟨0, by omega⟩ < n,
        SimpleGraph.IsGraphical (undirectedHHReduced hn d hd_lt) := by
  constructor
  · intro hd_graph
    rcases (SimpleGraph.isGraphical_def d).mp hd_graph with ⟨G, hG⟩
    obtain ⟨hd_lt, G', _, _, _, _, _, hG', hN0⟩ :=
      exists_isUndirectedTwoSwap_chain_prefix hn d hd0 hd_anti hd_pos G hG
    refine ⟨hd_lt, (SimpleGraph.isGraphical_def _).mpr ⟨G'.comap (finSuccEmb hn), fun j ↦ ?_⟩⟩
    have himg : finSuccEmb hn '' (G'.comap (finSuccEmb hn)).neighborSet j =
        G'.neighborSet (finSuccEmb hn j) \ {⟨0, by omega⟩} := by
      ext x
      simp only [Set.mem_image, SimpleGraph.mem_neighborSet, SimpleGraph.comap_adj,
        Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, hji, rfl⟩
        exact ⟨hji, finSuccEmb_ne_zero hn i⟩
      · rintro ⟨hjx, hxv₀⟩
        have hx1 : 1 ≤ x.1 := by
          have : x.1 ≠ 0 := fun h0 ↦ hxv₀ (Fin.ext (by simpa using h0))
          omega
        have heq : finSuccEmb hn ⟨x.1 - 1, by omega⟩ = x := by ext; simp; omega
        exact ⟨⟨x.1 - 1, by omega⟩, heq.symm ▸ hjx, heq⟩
    have hcard_emb : ((G'.comap (finSuccEmb hn)).neighborSet j).ncard =
        (G'.neighborSet (finSuccEmb hn j) \ {⟨0, by omega⟩}).ncard := by
      rw [← himg, Set.ncard_image_of_injective _ (finSuccEmb hn).injective]
    rw [hcard_emb, undirectedHHReduced_apply]
    have hv₀_mem_iff : (⟨0, by omega⟩ : Fin n) ∈ G'.neighborSet (finSuccEmb hn j) ↔
        j.1 < d ⟨0, by omega⟩ := by
      rw [SimpleGraph.mem_neighborSet, SimpleGraph.adj_comm, ← SimpleGraph.mem_neighborSet, hN0]
      simp only [Set.mem_ofPred_eq, finSuccEmb_val]
      omega
    split_ifs with hjlt
    · have hv₀_mem := hv₀_mem_iff.mpr hjlt
      have h_add := Set.ncard_sdiff_singleton_add_one hv₀_mem
      have hG'_j : (G'.neighborSet (finSuccEmb hn j)).ncard = d ⟨j.1 + 1, by omega⟩ :=
        hG' (finSuccEmb hn j)
      omega
    · have hv₀_notMem := fun h ↦ hjlt (hv₀_mem_iff.mp h)
      rw [Set.sdiff_singleton_eq_self hv₀_notMem]
      exact hG' (finSuccEmb hn j)
  · rintro ⟨hd_lt, hred_graph⟩
    rcases (SimpleGraph.isGraphical_def _).mp hred_graph with ⟨H, hH⟩
    let G : SimpleGraph (Fin n) :=
      { Adj := fun u w ↦
          (u = ⟨0, by omega⟩ ∧ 1 ≤ w.1 ∧ w.1 ≤ d ⟨0, by omega⟩) ∨
          (w = ⟨0, by omega⟩ ∧ 1 ≤ u.1 ∧ u.1 ≤ d ⟨0, by omega⟩) ∨
          ∃ i j : Fin (n - 1), finSuccEmb hn i = u ∧ finSuccEmb hn j = w ∧ H.Adj i j
        symm := ⟨by
          intro u w huw
          rcases huw with h1 | h2 | ⟨i, j, hi, hj, hij⟩
          · exact Or.inr (Or.inl h1)
          · exact Or.inl h2
          · exact Or.inr (Or.inr ⟨j, i, hj, hi, hij.symm⟩)⟩
        loopless := ⟨by
          intro u huu
          rcases huu with ⟨rfl, h1, _⟩ | ⟨rfl, h1, _⟩ | ⟨i, j, hi, hj, hij⟩
          · dsimp at h1; omega
          · dsimp at h1; omega
          · exact hij.ne ((finSuccEmb hn).injective (hi.trans hj.symm))⟩ }
    refine (SimpleGraph.isGraphical_def d).mpr ⟨G, fun v ↦ ?_⟩
    by_cases hv0 : v = ⟨0, by omega⟩
    · subst hv0
      have hNv₀ : G.neighborSet ⟨0, by omega⟩ =
          {w : Fin n | 1 ≤ w.1 ∧ w.1 ≤ d ⟨0, by omega⟩} := by
        ext w
        change G.Adj ⟨0, by omega⟩ w ↔ 1 ≤ w.1 ∧ w.1 ≤ d ⟨0, by omega⟩
        constructor
        · rintro (⟨_, hw1, hwd⟩ | ⟨rfl, h1, _⟩ | ⟨i, _, hi, _, _⟩)
          · exact ⟨hw1, hwd⟩
          · dsimp at h1; omega
          · exact absurd hi (finSuccEmb_ne_zero hn i)
        · exact fun hw ↦ Or.inl ⟨rfl, hw⟩
      rw [hNv₀, ncard_prefixSet hd_lt]
    · have hv1 : 1 ≤ v.1 := by
        have : v.1 ≠ 0 := fun h0 ↦ hv0 (Fin.ext (by simpa using h0))
        omega
      let j : Fin (n - 1) := ⟨v.1 - 1, by omega⟩
      have hv_eq : finSuccEmb hn j = v := by ext; simp [j]; omega
      rw [← hv_eq]
      have hv₀_notMem_img : (⟨0, by omega⟩ : Fin n) ∉ finSuccEmb hn '' H.neighborSet j := by
        rintro ⟨i, _, hi⟩
        exact finSuccEmb_ne_zero hn i hi
      have hHj : (H.neighborSet j).ncard = undirectedHHReduced hn d hd_lt j := hH j
      rw [undirectedHHReduced_apply] at hHj
      by_cases hjlt : j.1 < d ⟨0, by omega⟩
      · have hN_emb : G.neighborSet (finSuccEmb hn j) =
            insert ⟨0, by omega⟩ (finSuccEmb hn '' H.neighborSet j) := by
          ext w
          simp only [Set.mem_insert_iff, Set.mem_image]
          change G.Adj (finSuccEmb hn j) w ↔ _
          constructor
          · rintro (⟨hemb0, _⟩ | ⟨rfl, _⟩ | ⟨i, k, hi, hk, hik⟩)
            · exact absurd hemb0 (finSuccEmb_ne_zero hn j)
            · exact Or.inl rfl
            · obtain rfl : i = j := (finSuccEmb hn).injective hi
              exact Or.inr ⟨k, hik, hk⟩
          · rintro (rfl | ⟨k, hjk, rfl⟩)
            · refine Or.inr (Or.inl ⟨rfl, ?_, ?_⟩)
              · simp
              · simp; omega
            · exact Or.inr (Or.inr ⟨j, k, rfl, rfl, hjk⟩)
        rw [hN_emb, Set.ncard_insert_of_notMem hv₀_notMem_img,
          Set.ncard_image_of_injective _ (finSuccEmb hn).injective, hHj,
          ite_eq_left_iff.mpr (fun h ↦ absurd hjlt h)]
        have hpos_v : 0 < d ⟨j.1 + 1, by omega⟩ := hd_pos ⟨j.1 + 1, by omega⟩ (by dsimp; omega)
        have h_eq_emb : d (finSuccEmb hn j) = d ⟨j.1 + 1, by omega⟩ := rfl
        rw [h_eq_emb]
        omega
      · have hN_emb : G.neighborSet (finSuccEmb hn j) = finSuccEmb hn '' H.neighborSet j := by
          ext w
          simp only [Set.mem_image]
          change G.Adj (finSuccEmb hn j) w ↔ _
          constructor
          · rintro (⟨hemb0, _⟩ | ⟨rfl, _, hle⟩ | ⟨i, k, hi, hk, hik⟩)
            · exact absurd hemb0 (finSuccEmb_ne_zero hn j)
            · simp at hle; omega
            · obtain rfl : i = j := (finSuccEmb hn).injective hi
              exact ⟨k, hik, hk⟩
          · rintro ⟨k, hjk, rfl⟩
            exact Or.inr (Or.inr ⟨j, k, rfl, rfl, hjk⟩)
        rw [hN_emb, Set.ncard_image_of_injective _ (finSuccEmb hn).injective, hHj,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hjlt)]
        rfl

/-- Specialization of `isGraphical_iff_undirectedHHReduced` when the upper bound
`d ⟨0, by omega⟩ < n` is already given. -/
theorem isGraphical_iff_undirectedHHReduced_of_lt {n : ℕ} (hn : 3 ≤ n) (d : Fin n → ℕ)
    (hd0 : 0 < d ⟨0, by omega⟩)
    (hd_anti : ∀ i j : Fin n, 1 ≤ i.1 → i ≤ j → d j ≤ d i)
    (hd_pos : ∀ i : Fin n, 1 ≤ i.1 → 0 < d i)
    (hd_lt : d ⟨0, by omega⟩ < n) :
    SimpleGraph.IsGraphical d ↔ SimpleGraph.IsGraphical (undirectedHHReduced hn d hd_lt) := by
  rw [isGraphical_iff_undirectedHHReduced hn d hd0 hd_anti hd_pos]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hd_lt, h⟩⟩

end HavelHakimi

/-! ### Non-vacuity and sharpness witnesses on `Fin 4` -/

section Witnesses

/-- Concrete `1`-factor witness on `Fin 4`: the perfect matching `{s(0, 1), s(2, 3)}` is a
`1`-factor of the `4`-cycle `{s(0, 1), s(1, 2), s(2, 3), s(3, 0)}`. -/
theorem isFFactor_fin4_witness :
    let H : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet {s(0, 1), s(2, 3)}
    let G : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2), s(2, 3), s(3, 0)}
    Nontrivial (Fin 4) ∧ H < G ∧ IsFFactor H G (fun _ ↦ 1) := by
  intro H G
  classical
  have hle : H ≤ G := SimpleGraph.fromEdgeSet_mono fun e he ↦ by
    rcases he with rfl | rfl <;> simp
  refine ⟨inferInstance, lt_of_le_of_ne hle ?_, ?_⟩
  · intro heq
    have hadj : G.Adj 1 2 := by simp [G]
    rw [← heq] at hadj
    simp [H] at hadj
  · rw [isFFactor_iff_degree]
    refine ⟨hle, fun v ↦ ?_⟩
    rw [← H.card_neighborFinset_eq_degree]
    fin_cases v
    · have hS : H.neighborFinset 0 = {1} := by
        ext w; fin_cases w <;> simp [H, SimpleGraph.mem_neighborFinset]
      simp [hS]
    · have hS : H.neighborFinset 1 = {0} := by
        ext w; fin_cases w <;> simp [H, SimpleGraph.mem_neighborFinset]
      simp [hS]
    · have hS : H.neighborFinset 2 = {3} := by
        ext w; fin_cases w <;> simp [H, SimpleGraph.mem_neighborFinset]
      simp [hS]
    · have hS : H.neighborFinset 3 = {2} := by
        ext w; fin_cases w <;> simp [H, SimpleGraph.mem_neighborFinset]
      simp [hS]

/-- Concrete undirected two-edge swap witness on `Fin 4`: swapping `{s(0, 2), s(1, 3)}` to
`{s(0, 1), s(2, 3)}` transforms the path `0 - 2 - 1 - 3` into the canonical prefix realization
`0 - 1 - 2 - 3` of `![1, 2, 2, 1]`. -/
theorem isUndirectedTwoSwap_fin4_witness :
    let G : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet {s(0, 2), s(2, 1), s(1, 3)}
    let G' : SimpleGraph (Fin 4) := undirectedTwoSwap G 0 2 1 3
    Nontrivial (Fin 4) ∧ IsUndirectedTwoSwap G G' ∧
      G'.neighborSet 0 = {v : Fin 4 | 1 ≤ v.1 ∧ v.1 ≤ 1} := by
  intro G G'
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [isUndirectedTwoSwap_iff_exists_ne]
    refine ⟨0, 2, 1, 3, by decide, by decide, ?_, ?_, ?_, ?_, rfl⟩
    · simp [G]
    · simp [G]
    · simp [G]
    · simp [G]
  · ext v
    fin_cases v <;>
      simp [G', G, SimpleGraph.mem_neighborSet,
        undirectedTwoSwap_adj _ (by decide : (0 : Fin 4) ≠ 1) (by decide : (2 : Fin 4) ≠ 3)]

/-- Active positive witness on `Fin 4` for `isGraphical_iff_undirectedHHReduced`: the path degree
sequence `d = ![1, 2, 2, 1]` satisfies `d 0 < d 1` together with `d 1 ≥ d 2 ≥ d 3 > 0`, and two
Havel–Hakimi reductions certify `SimpleGraph.IsGraphical ![1, 2, 2, 1]`. -/
theorem isGraphical_fin4_path_witness :
    let d : Fin 4 → ℕ := ![1, 2, 2, 1]
    Nontrivial (Fin 4) ∧ d 0 < d 1 ∧
      (0 < d ⟨0, by omega⟩ ∧
        (∀ i j : Fin 4, 1 ≤ i.1 → i ≤ j → d j ≤ d i) ∧
        (∀ i : Fin 4, 1 ≤ i.1 → 0 < d i)) ∧
      SimpleGraph.IsGraphical d := by
  intro d
  have hd0 : 0 < d ⟨0, by omega⟩ := by decide
  have hd_anti : ∀ i j : Fin 4, 1 ≤ i.1 → i ≤ j → d j ≤ d i := by decide
  have hd_pos : ∀ i : Fin 4, 1 ≤ i.1 → 0 < d i := by decide
  have hd_lt : d ⟨0, by omega⟩ < 4 := by decide
  refine ⟨inferInstance, by decide, ⟨hd0, hd_anti, hd_pos⟩, ?_⟩
  rw [isGraphical_iff_undirectedHHReduced_of_lt (by omega : 3 ≤ 4) d hd0 hd_anti hd_pos hd_lt]
  have hred1 : undirectedHHReduced (by omega : 3 ≤ 4) d hd_lt = ![1, 2, 1] := by
    ext j
    fin_cases j <;> simp [d]
  rw [hred1]
  have hd1_0 : 0 < (![1, 2, 1] : Fin 3 → ℕ) ⟨0, by omega⟩ := by decide
  have hd1_anti : ∀ i j : Fin 3, 1 ≤ i.1 → i ≤ j →
      (![1, 2, 1] : Fin 3 → ℕ) j ≤ (![1, 2, 1] : Fin 3 → ℕ) i := by decide
  have hd1_pos : ∀ i : Fin 3, 1 ≤ i.1 → 0 < (![1, 2, 1] : Fin 3 → ℕ) i := by decide
  have hd1_lt : (![1, 2, 1] : Fin 3 → ℕ) ⟨0, by omega⟩ < 3 := by decide
  rw [isGraphical_iff_undirectedHHReduced_of_lt (by omega : 3 ≤ 3) ![1, 2, 1]
    hd1_0 hd1_anti hd1_pos hd1_lt]
  have hred2 : undirectedHHReduced (by omega : 3 ≤ 3) ![1, 2, 1] hd1_lt = fun _ : Fin 2 ↦ 1 := by
    ext j
    fin_cases j <;> simp
  rw [hred2]
  simpa using SimpleGraph.isGraphical_const_card_sub_one (V := Fin 2)

/-- Active negative witness on `Fin 4`: `![3, 3, 1, 1]` has even degree sum `8` and positive entries
bounded below `4`, satisfies all hypotheses of `isGraphical_iff_undirectedHHReduced_of_lt`, and is
refuted in one Havel–Hakimi reduction step. -/
theorem not_isGraphical_fin4_3311 :
    let d : Fin 4 → ℕ := ![3, 3, 1, 1]
    Nontrivial (Fin 4) ∧ Even (∑ v : Fin 4, d v) ∧
      (∀ v : Fin 4, 0 < d v ∧ d v < 4) ∧ ¬ SimpleGraph.IsGraphical d := by
  intro d
  have hd0 : 0 < d ⟨0, by omega⟩ := by decide
  have hd_anti : ∀ i j : Fin 4, 1 ≤ i.1 → i ≤ j → d j ≤ d i := by decide
  have hd_pos : ∀ i : Fin 4, 1 ≤ i.1 → 0 < d i := by decide
  have hd_lt : d ⟨0, by omega⟩ < 4 := by decide
  refine ⟨inferInstance, by decide, by decide, ?_⟩
  rw [isGraphical_iff_undirectedHHReduced_of_lt (by omega : 3 ≤ 4) d hd0 hd_anti hd_pos hd_lt]
  have hred : undirectedHHReduced (by omega : 3 ≤ 4) d hd_lt = ![2, 0, 0] := by
    ext j
    fin_cases j <;> simp [d]
  rw [hred]
  intro hgraph
  rcases (SimpleGraph.isGraphical_iff_exists_degree _).mp hgraph with ⟨H, _, hH⟩
  have h0 : H.degree 0 = 2 := hH 0
  have h1 : H.degree 1 = 0 := hH 1
  have hsub : H.neighborFinset 0 ⊆ (Finset.univ : Finset (Fin 3)).erase 0 := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    exact Finset.mem_erase.mpr ⟨hw.ne.symm, Finset.mem_univ w⟩
  have heq : H.neighborFinset 0 = (Finset.univ : Finset (Fin 3)).erase 0 := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [H.card_neighborFinset_eq_degree, h0]
    decide
  have h1mem : (1 : Fin 3) ∈ H.neighborFinset 0 := by
    rw [heq]
    decide
  have hadj : H.Adj 0 1 := (H.mem_neighborFinset 0 1).mp h1mem
  have hpos : 0 < H.degree 1 := hadj.degree_pos_right
  omega

/-- Infinite-neighborhood guard witness on `ℕ`: the complete graph `⊤ : SimpleGraph ℕ` is not a
`0`-factor of itself, even though `Set.ncard` evaluates to `0` on infinite neighborhoods. -/
theorem not_isFFactor_top_nat_zero :
    ¬ IsFFactor (⊤ : SimpleGraph ℕ) (⊤ : SimpleGraph ℕ) (fun _ ↦ 0) := by
  intro h
  have hfin : ((⊤ : SimpleGraph ℕ).neighborSet 0).Finite := h.finite_neighborSet 0
  have hinf : (Set.range fun n : ℕ ↦ n + 1).Infinite :=
    Set.infinite_range_of_injective fun _ _ hab ↦ Nat.succ.inj hab
  refine hinf (hfin.subset ?_)
  rintro _ ⟨n, rfl⟩
  simp

end Witnesses

end Papers.arxiv_0905_4913
