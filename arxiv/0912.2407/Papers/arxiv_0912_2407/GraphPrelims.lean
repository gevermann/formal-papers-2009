module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhafer Malouche, Bala Rajaratnam, "Gaussian
   Covariance faithful Markov Trees", arXiv:0912.2407v1, https://arxiv.org/abs/0912.2407. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.GraphicalModel.MarkovRandomField
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Graph-Theoretic Preliminaries for Covariance Trees

Graph-theoretic definitions and structural tree lemmas for `arXiv:0912.2407v1`, Section 2:
simple paths, path length, vertex separators, minimal vertex separators, induced subgraphs of
trees and forests (Lemma 1), and minimal subpath extraction avoiding a non-separating vertex set.

## Main declarations

- `Papers.arxiv_0912_2407.GraphPath`, `Papers.arxiv_0912_2407.pathLength`,
  `Papers.arxiv_0912_2407.IsVertexSeparator`, `Papers.arxiv_0912_2407.IsMinimalVertexSeparator`,
  `Papers.arxiv_0912_2407.separates_iff_forall_isPath`
- `Papers.arxiv_0912_2407.isAcyclic_induce_of_isTree`,
  `Papers.arxiv_0912_2407.isTree_connectedComponent_induce_of_isTree`,
  `Papers.arxiv_0912_2407.isTree_connectedComponent_induce_of_isAcyclic`
- `Papers.arxiv_0912_2407.exists_minimal_subpath_avoiding`

## Source correspondence

`main.tex` (`arXiv:0912.2407v1`, 2009-12-14), Section 2:
- Definition 1 (`main.tex:163-168`): `GraphPath`, `pathLength`.
- Definition 2 (`main.tex:172-174`): `SimpleGraph.IsTree`
  (via `SimpleGraph.isTree_iff_existsUnique_path`).
- Definition 3 (`main.tex:180-182`): `SimpleGraph.ConnectedComponent`.
- Lemma 1 (`main.tex:186-190`): `isAcyclic_induce_of_isTree`,
  `isTree_connectedComponent_induce_of_isTree`, `isTree_connectedComponent_induce_of_isAcyclic`.
- Definitions 4–5 (`main.tex:192-208`): `IsVertexSeparator`, `IsMinimalVertexSeparator`,
  `separates_iff_forall_isPath`.
- Section 4 proof step (`main.tex:470-514`): `exists_minimal_subpath_avoiding`.
-/

@[expose] public section

abbrev SimpleGraph.Separates {V : Type*} (G : SimpleGraph V) (A B S : Set V) : Prop :=
  G.SetSeparates A B S

namespace Papers.arxiv_0912_2407

open SimpleGraph

section Definitions

variable {V : Type*}

/-- A simple path connecting `u` and `v` in a simple graph `G`, represented as a walk with
pairwise distinct vertices (`Mathlib`'s `G.Path u v`). -/
abbrev GraphPath (G : SimpleGraph V) (u v : V) : Type _ := G.Path u v

/-- The length `|p(u,v,G)|` of a simple path, equal to its number of edges. -/
def pathLength {G : SimpleGraph V} {u v : V} (p : GraphPath G u v) : ℕ := p.1.length

/-- Definitional equality for `pathLength`. -/
lemma pathLength_def {G : SimpleGraph V} {u v : V} (p : GraphPath G u v) :
    pathLength p = p.1.length := rfl

/-- Evaluation of `pathLength` on a bundled path `⟨p, hp⟩`. -/
@[simp, grind =]
lemma pathLength_mk {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (hp : p.IsPath) :
    pathLength ⟨p, hp⟩ = p.length := rfl

/-- A subset `S ⊆ V` is a vertex separator of a connected simple graph `G` if there exist two
distinct non-adjacent vertices `u, v ∉ S` such that every simple path between `u` and `v`
intersects `S`. -/
def IsVertexSeparator (G : SimpleGraph V) (S : Set V) : Prop :=
  G.Connected ∧ ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ u ∉ S ∧ v ∉ S ∧
    ∀ p : GraphPath G u v, ∃ w ∈ p.1.support, w ∈ S

/-- Definitional equality for `IsVertexSeparator`. -/
lemma isVertexSeparator_def (G : SimpleGraph V) (S : Set V) :
    IsVertexSeparator G S =
      (G.Connected ∧ ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ u ∉ S ∧ v ∉ S ∧
        ∀ p : GraphPath G u v, ∃ w ∈ p.1.support, w ∈ S) := rfl

/-- Unfolding characterization of `IsVertexSeparator`. -/
@[simp, grind =]
lemma isVertexSeparator_iff {G : SimpleGraph V} {S : Set V} :
    IsVertexSeparator G S ↔
      G.Connected ∧ ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ u ∉ S ∧ v ∉ S ∧
        ∀ p : GraphPath G u v, ∃ w ∈ p.1.support, w ∈ S := Iff.rfl

/-- A subset `S ⊆ V` is a minimal separator between distinct non-adjacent vertices `u` and `v` in
`G` if `S` separates `u` and `v` (`u, v ∉ S`) and no proper subset `S \ {w}` (`w ∈ S`) separates
`u` and `v`. -/
def IsMinimalVertexSeparator (G : SimpleGraph V) (u v : V) (S : Set V) : Prop :=
  u ≠ v ∧ ¬ G.Adj u v ∧ u ∉ S ∧ v ∉ S ∧
    (∀ p : GraphPath G u v, ∃ z ∈ p.1.support, z ∈ S) ∧
    ∀ w ∈ S, ¬ ∀ p : GraphPath G u v, ∃ z ∈ p.1.support, z ∈ S \ {w}

/-- Definitional equality for `IsMinimalVertexSeparator`. -/
lemma isMinimalVertexSeparator_def (G : SimpleGraph V) (u v : V) (S : Set V) :
    IsMinimalVertexSeparator G u v S =
      (u ≠ v ∧ ¬ G.Adj u v ∧ u ∉ S ∧ v ∉ S ∧
        (∀ p : GraphPath G u v, ∃ z ∈ p.1.support, z ∈ S) ∧
        ∀ w ∈ S, ¬ ∀ p : GraphPath G u v, ∃ z ∈ p.1.support, z ∈ S \ {w}) := rfl

/-- Unfolding characterization of `IsMinimalVertexSeparator`. -/
@[simp, grind =]
lemma isMinimalVertexSeparator_iff {G : SimpleGraph V} {u v : V} {S : Set V} :
    IsMinimalVertexSeparator G u v S ↔
      u ≠ v ∧ ¬ G.Adj u v ∧ u ∉ S ∧ v ∉ S ∧
        (∀ p : GraphPath G u v, ∃ z ∈ p.1.support, z ∈ S) ∧
        ∀ w ∈ S, ¬ ∀ p : GraphPath G u v, ∃ z ∈ p.1.support, z ∈ S \ {w} := Iff.rfl

/-- Set separation `G.Separates A B S` holds if and only if every simple path between any
`u ∈ A` and `v ∈ B` intersects `S`. -/
theorem separates_iff_forall_isPath {G : SimpleGraph V} {A B S : Set V} :
    G.Separates A B S ↔
      ∀ ⦃u⦄, u ∈ A → ∀ ⦃v⦄, v ∈ B → ∀ p : GraphPath G u v, ∃ w ∈ p.1.support, w ∈ S := by
  classical
  unfold SimpleGraph.Separates SimpleGraph.SetSeparates
  refine ⟨fun h u hu v hv p ↦ h hu hv p.1, fun h u hu v hv q ↦ ?_⟩
  obtain ⟨w, hw, hwS⟩ := h hu hv q.toPath
  exact ⟨w, q.support_toPath_subset_support hw, hwS⟩

end Definitions

section InducedTreeComponents

variable {V : Type*}

private lemma walk_induce_injective {G : SimpleGraph V} {U : Set V} {u v : U} :
    Function.Injective (fun p : (G.induce U).Walk u v ↦ p.map (Embedding.induce U).toHom) := by
  intro p₁
  induction p₁ with
  | nil =>
    intro p₂ h
    cases p₂ with
    | nil => rfl
    | cons _ _ => cases h
  | @cons a b c hadj p₁ ih =>
    intro p₂ h
    cases p₂ with
    | nil => cases h
    | @cons a' b' c' hadj' p₂ =>
      simp only [Walk.map_cons, Embedding.coe_toHom, Walk.cons.injEq] at h
      obtain ⟨hb, htail⟩ := h
      obtain rfl : b = b' := Subtype.ext hb
      rw [ih (eq_of_heq htail)]

/-- Every induced subgraph `G.induce U` of a tree `G` is acyclic: any two vertices in `U` are
connected by at most one simple path in `G.induce U` (Lemma 1). -/
theorem isAcyclic_induce_of_isTree {G : SimpleGraph V} (hG : G.IsTree) (U : Set V) :
    (G.induce U).IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_subsingleton_path]
  intro u v
  refine ⟨fun p₁ p₂ ↦ ?_⟩
  have hp₁ : (p₁.1.map (Embedding.induce U).toHom).IsPath :=
    p₁.2.map (Embedding.induce (G := G) U).injective
  have hp₂ : (p₂.1.map (Embedding.induce U).toHom).IsPath :=
    p₂.2.map (Embedding.induce (G := G) U).injective
  have heq := (hG.isAcyclic.subsingleton_path u.1 v.1).elim ⟨_, hp₁⟩ ⟨_, hp₂⟩
  exact Subtype.ext (walk_induce_injective (Subtype.mk.inj heq))

/-- Every connected component of an induced subgraph `G.induce U` of a tree `G` is a tree
(Lemma 1). -/
theorem isTree_connectedComponent_induce_of_isTree {G : SimpleGraph V} (hG : G.IsTree) (U : Set V)
    (c : (G.induce U).ConnectedComponent) : c.toSimpleGraph.IsTree :=
  (isAcyclic_induce_of_isTree hG U).isTree_connectedComponent c

/-- More generally, every connected component of an induced subgraph `G.induce U` of an acyclic
graph (forest) `G` is a tree. -/
theorem isTree_connectedComponent_induce_of_isAcyclic {G : SimpleGraph V} (hG : G.IsAcyclic)
    (U : Set V) (c : (G.induce U).ConnectedComponent) : c.toSimpleGraph.IsTree :=
  (hG.induce U).isTree_connectedComponent c

end InducedTreeComponents

section MinimalSubpath

variable {V : Type*}

private lemma exists_subpath_from_last_left {G : SimpleGraph V} {A B C : Set V} :
    ∀ (n : ℕ) {a b : V} (p : G.Walk a b), p.length = n → p.IsPath → a ∈ A →
      (∀ w ∈ p.support, w ∈ A ∪ B ∪ C) →
      ∃ (u' : V) (q : G.Walk u' b), q.IsPath ∧ u' ∈ A ∧
        (∀ w ∈ q.support, w ∈ A ∪ B ∪ C) ∧
        ∀ w ∈ q.support, w ≠ u' → w ∉ A := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b p hlen hp ha hABC
    by_cases hex : ∃ w ∈ p.support, w ≠ a ∧ w ∈ A
    · obtain ⟨w, hw_supp, hw_ne, hwA⟩ := hex
      obtain ⟨p₁, p₂, _, hp₂, happend⟩ := hp.mem_support_iff_exists_append.mp hw_supp
      have hp₁_ne : ¬ p₁.Nil := by
        cases p₁ with
        | nil => exact (hw_ne rfl).elim
        | cons _ _ => simp
      have hp₂_lt : p₂.length < n := by
        rw [← hlen, happend, Walk.length_append]
        have : 0 < p₁.length := Walk.not_nil_iff_lt_length.mp hp₁_ne
        omega
      refine ih p₂.length hp₂_lt p₂ rfl hp₂ hwA fun z hz ↦ hABC z ?_
      rw [happend, Walk.support_append]
      cases p₂ with
      | nil =>
        rw [List.mem_singleton.mp hz]
        exact List.mem_append_left _ p₁.end_mem_support
      | cons _ q =>
        rcases List.mem_cons.mp hz with rfl | hq
        · exact List.mem_append_left _ p₁.end_mem_support
        · exact List.mem_append_right _ hq
    · push Not at hex
      exact ⟨a, p, hp, ha, hABC, hex⟩

private lemma exists_subpath_to_first_right {G : SimpleGraph V} {B C : Set V}
    {u' b : V} {r : G.Walk u' b} (hr : r.IsPath) (hb : b ∈ B)
    (hr_BC : ∀ w ∈ r.support, w ≠ u' → w ∈ B ∪ C) :
    ∃ (v' : V) (p' : G.Walk u' v'), p'.IsPath ∧ v' ∈ B ∧ p'.support ⊆ r.support ∧
      ∀ w ∈ p'.support, w ∈ ({u', v'} : Set V) ∪ C := by
  induction r with
  | @nil u₀ =>
    refine ⟨u₀, .nil, hr, hb, List.Subset.refl _, fun w hw ↦ ?_⟩
    rw [List.mem_singleton.mp hw]
    exact Or.inl (Set.mem_insert u₀ _)
  | @cons x y z hadj q ih =>
    have hq_path : q.IsPath := hr.of_cons
    have hx_notMem : x ∉ q.support := (List.nodup_cons.mp hr.support_nodup).1
    have hxy : y ≠ x := hadj.ne'
    have hy_BC : y ∈ B ∪ C := hr_BC y (List.mem_cons_of_mem x q.start_mem_support) hxy
    by_cases hyB : y ∈ B
    · refine ⟨y, .cons hadj .nil,
        Walk.IsPath.cons Walk.IsPath.nil (by simp [hxy.symm]), hyB, ?_, ?_⟩
      · intro w hw
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hw ⊢
        rcases hw with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr q.start_mem_support
      · intro w hw
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hw
        rcases hw with rfl | rfl
        · exact Or.inl (Set.mem_insert _ _)
        · exact Or.inl (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · have hyC : y ∈ C := hy_BC.resolve_left hyB
      have hq_BC : ∀ w ∈ q.support, w ≠ y → w ∈ B ∪ C := by
        intro w hw _
        have hwx : w ≠ x := fun hwx ↦ hx_notMem (hwx ▸ hw)
        exact hr_BC w (List.mem_cons_of_mem x hw) hwx
      obtain ⟨v', q', hq'_path, hv'B, hq'_sub, hq'_mem⟩ := ih hq_path hb hq_BC
      have hxq' : x ∉ q'.support := fun hx ↦ hx_notMem (hq'_sub hx)
      refine ⟨v', .cons hadj q', Walk.IsPath.cons hq'_path hxq', hv'B, ?_, ?_⟩
      · intro w hw
        simp only [Walk.support_cons, List.mem_cons] at hw ⊢
        exact hw.imp id fun h ↦ hq'_sub h
      · intro w hw
        simp only [Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact Or.inl (Set.mem_insert _ _)
        · rcases hq'_mem w hw with (rfl | rfl) | hwC
          · exact Or.inr hyC
          · exact Or.inl (Set.mem_insert_of_mem _ (Set.mem_singleton _))
          · exact Or.inr hwC

/-- Given subsets `A, B, S ⊆ V` and a simple path `p` in `G` from `a ∈ A` to `b ∈ B` avoiding
`S`, there exist `u' ∈ A`, `v' ∈ B`, and a simple path `p'` in `G` from `u'` to `v'` whose
vertices all lie in `{u', v'} ∪ (Set.univ \ (A ∪ B ∪ S))`. -/
theorem exists_minimal_subpath_avoiding {G : SimpleGraph V} {A B S : Set V}
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) (p : GraphPath G a b)
    (hnoS : ∀ w ∈ p.1.support, w ∉ S) :
    ∃ (u' v' : V) (p' : GraphPath G u' v'),
      u' ∈ A ∧ v' ∈ B ∧
        ∀ w ∈ p'.1.support, w ∈ ({u', v'} : Set V) ∪ (Set.univ \ (A ∪ B ∪ S)) := by
  have hABC : ∀ w ∈ p.1.support, w ∈ A ∪ B ∪ (Set.univ \ (A ∪ B ∪ S)) := by
    intro w hw
    by_cases hwAB : w ∈ A ∪ B
    · exact Or.inl hwAB
    · exact Or.inr ⟨Set.mem_univ w, by simp [hwAB, hnoS w hw]⟩
  obtain ⟨u', r, hr_path, hu'A, hr_ABC, hr_noA⟩ :=
    exists_subpath_from_last_left p.1.length p.1 rfl p.2 ha hABC
  have hr_BC : ∀ w ∈ r.support, w ≠ u' → w ∈ B ∪ (Set.univ \ (A ∪ B ∪ S)) := by
    intro w hw hne
    rcases hr_ABC w hw with (hwA | hwB) | hwC
    · exact (hr_noA w hw hne hwA).elim
    · exact Or.inl hwB
    · exact Or.inr hwC
  obtain ⟨v', p', hp'_path, hv'B, _, hp'_mem⟩ := exists_subpath_to_first_right hr_path hb hr_BC
  exact ⟨u', v', ⟨p', hp'_path⟩, hu'A, hv'B, hp'_mem⟩

end MinimalSubpath

end Papers.arxiv_0912_2407
