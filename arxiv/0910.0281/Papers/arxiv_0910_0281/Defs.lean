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

public import CslibFrontier.Foundations.Combinatorics.SetPartition.Basic
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Order.Bounds.Defs
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions and LP Relaxations for Steiner Trees

This module formalizes the foundational objects and linear programming relaxations from
Deeparnab Chakrabarty, Jochen Könemann, and David Pritchard, *"Hypergraphic LP Relaxations for
Steiner Trees"* (`arXiv:0910.0281`, Section 1.2).

## Main definitions

* `Papers.«arxiv-0910.0281».setRank`, `Papers.«arxiv-0910.0281».rank`,
  `Papers.«arxiv-0910.0281».rankContrib`, `Papers.«arxiv-0910.0281».mergePartition`: set rank
  $\rho(S) = \max(0, |S| - 1)$, partition rank $r(\pi)$, rank contribution $\mathrm{rc}_K^\pi$,
  and merged partition $m(\pi, S)$ on `Setoid R`.
* `Papers.«arxiv-0910.0281».SteinerInstance`: undirected graph with nonnegative edge costs,
  nonempty terminal set with designated root, and terminal connectivity.
* `Papers.«arxiv-0910.0281».SteinerInstance.FullComponent`: a subtree spanning a nonempty subset
  of terminals whose leaves are those terminals and whose internal nodes are Steiner vertices.
* All five LP relaxations and their duals: `(B)`/`(B_D)`, `(S)`, `(D)`/`(D_D)`, `(P)`/`(P_D)`,
  and `(P')`.

## Main results

* Weak and strong LP duality and optimum attainment for `(P)`/`(P_D)`, `(D)`/`(D_D)`, and
  `(B)`/`(B_D)`.
-/

public section

namespace Papers.arxiv_0910_0281

open Finset SimpleGraph Matrix

/-! ### Partition rank, rank contribution, and merging -/

section PartitionDefs

variable {R : Type*}

/-- The set rank $\rho(S) = \max(0, |S| - 1)$ (`main.tex:557`). -/
def setRank (S : Finset R) : ℕ :=
  S.card - 1

@[simp]
theorem setRank_empty : setRank (∅ : Finset R) = 0 := by rfl

@[simp]
theorem setRank_singleton (x : R) : setRank ({x} : Finset R) = 0 := by
  simp [setRank]

theorem setRank_eq_card_sub_one (S : Finset R) : setRank S = S.card - 1 := by rfl

theorem setRank_add_one_of_nonempty {S : Finset R} (hS : S.Nonempty) :
    setRank S + 1 = S.card := by
  have hpos : 1 ≤ S.card := Finset.one_le_card.mpr hS
  simp only [setRank]
  omega

/-- The rank $r(\pi)$ of a partition $\pi \in \Pi_R$: its number of parts (`main.tex:647`). -/
noncomputable def rank (π : Setoid R) : ℕ :=
  Cslib.SetPartition.blocks π

theorem rank_eq_blocks (π : Setoid R) : rank π = Cslib.SetPartition.blocks π := by rfl

theorem rank_bot : rank (⊥ : Setoid R) = Nat.card R :=
  Cslib.SetPartition.blocks_bot

theorem rank_pos [Finite R] [Nonempty R] (π : Setoid R) : 0 < rank π :=
  Cslib.SetPartition.blocks_pos π

theorem rank_eq_one_iff [Nonempty R] {π : Setoid R} : rank π = 1 ↔ π = ⊤ :=
  Cslib.SetPartition.blocks_eq_one_iff

theorem rank_le_of_le [Finite R] {π₁ π₂ : Setoid R} (h : π₁ ≤ π₂) : rank π₂ ≤ rank π₁ :=
  Cslib.SetPartition.blocks_le_of_le h

theorem rank_lt_of_lt [Finite R] {π₁ π₂ : Setoid R} (h : π₁ < π₂) : rank π₂ < rank π₁ :=
  Cslib.SetPartition.blocks_lt_of_lt h

theorem rank_le_card [Finite R] (π : Setoid R) : rank π ≤ Nat.card R :=
  Cslib.SetPartition.blocks_le_card π

/-- The equivalence class (part) of a partition `π` corresponding to a quotient element `c`. -/
noncomputable def part [Fintype R] (π : Setoid R) (c : Quotient π) : Finset R := by
  classical
  exact Finset.univ.filter fun x => Quotient.mk π x = c

theorem mem_part [Fintype R] (π : Setoid R) (c : Quotient π) (x : R) :
    x ∈ part π c ↔ Quotient.mk π x = c := by
  classical
  simp [part]

theorem part_nonempty [Fintype R] (π : Setoid R) (c : Quotient π) : (part π c).Nonempty := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep c
  exact ⟨x, (mem_part π _ x).mpr rfl⟩

theorem disjoint_part [Fintype R] (π : Setoid R) {c₁ c₂ : Quotient π} (hne : c₁ ≠ c₂) :
    Disjoint (part π c₁) (part π c₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_part] at hx₁ hx₂
  exact hne (hx₁.symm.trans hx₂)

/-- The set of parts of `π` touched by `K`, as a `Finset (Quotient π)`. -/
noncomputable def touchedParts (π : Setoid R) (K : Finset R) : Finset (Quotient π) := by
  classical
  exact K.image (Quotient.mk π)

theorem mem_touchedParts {π : Setoid R} {K : Finset R} {c : Quotient π} :
    c ∈ touchedParts π K ↔ ∃ x ∈ K, Quotient.mk π x = c := by
  classical
  simp [touchedParts]

theorem touchedParts_nonempty {π : Setoid R} {K : Finset R} (hK : K.Nonempty) :
    (touchedParts π K).Nonempty := by
  classical
  simpa [touchedParts] using hK.image (Quotient.mk π)

theorem touchedParts_eq_image (π : Setoid R) (K : Finset R) [DecidableEq (Quotient π)] :
    touchedParts π K = K.image (Quotient.mk π) := by
  ext c
  simp [mem_touchedParts]

/-- The rank contribution $\mathrm{rc}_K^\pi = |\{i : K \cap \pi_i \neq \varnothing\}| - 1$
(`main.tex:650-653`). -/
noncomputable def rankContrib (π : Setoid R) (K : Finset R) : ℕ :=
  (touchedParts π K).card - 1

theorem rankContrib_eq_card_touchedParts_sub_one (π : Setoid R) (K : Finset R) :
    rankContrib π K = (touchedParts π K).card - 1 := by rfl

@[simp]
theorem rankContrib_empty (π : Setoid R) : rankContrib π (∅ : Finset R) = 0 := by
  classical
  simp [rankContrib, touchedParts]

theorem rankContrib_add_one {π : Setoid R} {K : Finset R} (hK : K.Nonempty) :
    rankContrib π K + 1 = (touchedParts π K).card := by
  have hpos : 1 ≤ (touchedParts π K).card :=
    Finset.one_le_card.mpr (touchedParts_nonempty hK)
  simp only [rankContrib]
  omega

@[simp]
theorem rankContrib_top (K : Finset R) : rankContrib (⊤ : Setoid R) K = 0 := by
  classical
  have hle : (touchedParts (⊤ : Setoid R) K).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    obtain ⟨x, _, rfl⟩ := mem_touchedParts.mp ha
    obtain ⟨y, _, rfl⟩ := mem_touchedParts.mp hb
    exact Quotient.sound trivial
  simp only [rankContrib]
  omega

@[simp]
theorem rankContrib_bot (K : Finset R) : rankContrib (⊥ : Setoid R) K = setRank K := by
  classical
  have hinj : Function.Injective (Quotient.mk (⊥ : Setoid R)) := fun _ _ h => Quotient.exact h
  have hcard : (touchedParts (⊥ : Setoid R) K).card = K.card := by
    simpa [touchedParts] using Finset.card_image_of_injective K hinj
  simp [rankContrib, setRank, hcard]

@[simp]
theorem rankContrib_singleton (π : Setoid R) (x : R) : rankContrib π {x} = 0 := by
  classical
  simp [rankContrib, touchedParts]

theorem rankContrib_mono_left {π₁ π₂ : Setoid R} (h : π₁ ≤ π₂) (K : Finset R) :
    rankContrib π₂ K ≤ rankContrib π₁ K := by
  classical
  have hsub : touchedParts π₂ K = (touchedParts π₁ K).image (Setoid.map_of_le h) := by
    ext c
    simp only [mem_touchedParts, Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨Quotient.mk π₁ x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
  have hle : (touchedParts π₂ K).card ≤ (touchedParts π₁ K).card := by
    rw [hsub]
    exact Finset.card_image_le
  simp only [rankContrib]
  omega

theorem rankContrib_mono_right (π : Setoid R) {K₁ K₂ : Finset R} (h : K₁ ⊆ K₂) :
    rankContrib π K₁ ≤ rankContrib π K₂ := by
  classical
  have hsub : touchedParts π K₁ ⊆ touchedParts π K₂ := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := mem_touchedParts.mp hc
    exact mem_touchedParts.mpr ⟨x, h hx, rfl⟩
  have hle := Finset.card_le_card hsub
  simp only [rankContrib]
  omega

theorem rankContrib_le_setRank (π : Setoid R) (K : Finset R) :
    rankContrib π K ≤ setRank K := by
  simpa [rankContrib_bot] using rankContrib_mono_left (bot_le : (⊥ : Setoid R) ≤ π) K

/-- The equivalence relation identifying all elements of `S` into a single block. -/
def cliqueSetoid (S : Finset R) : Setoid R where
  r x y := x = y ∨ (x ∈ S ∧ y ∈ S)
  iseqv :=
    ⟨fun _ => Or.inl rfl,
     fun h => h.elim (fun h => Or.inl h.symm) (fun ⟨hx, hy⟩ => Or.inr ⟨hy, hx⟩),
     fun h₁ h₂ => by
       rcases h₁ with rfl | ⟨hx, hy⟩
       · exact h₂
       · rcases h₂ with rfl | ⟨_, hz⟩
         · exact Or.inr ⟨hx, hy⟩
         · exact Or.inr ⟨hx, hz⟩⟩

theorem cliqueSetoid_rel_iff (S : Finset R) (x y : R) :
    (cliqueSetoid S).r x y ↔ x = y ∨ (x ∈ S ∧ y ∈ S) := by rfl

/-- The merged partition $m(\pi, S)$: the most refined partition coarsening $\pi$ that places all
of $S$ in a single part (`main.tex:909-918`, Definition `definition:merged`). -/
def mergePartition (π : Setoid R) (S : Finset R) : Setoid R :=
  π ⊔ cliqueSetoid S

theorem mergePartition_eq_sup (π : Setoid R) (S : Finset R) :
    mergePartition π S = π ⊔ cliqueSetoid S := by rfl

theorem le_mergePartition (π : Setoid R) (S : Finset R) : π ≤ mergePartition π S :=
  le_sup_left

theorem cliqueSetoid_le_mergePartition (π : Setoid R) (S : Finset R) :
    cliqueSetoid S ≤ mergePartition π S :=
  le_sup_right

theorem mergePartition_le_iff {π σ : Setoid R} {S : Finset R} :
    mergePartition π S ≤ σ ↔ π ≤ σ ∧ ∀ x ∈ S, ∀ y ∈ S, σ.r x y := by
  simp only [mergePartition, sup_le_iff]
  refine and_congr Iff.rfl ⟨fun h x hx y hy => h (Or.inr ⟨hx, hy⟩), fun h x y hxy => ?_⟩
  rcases hxy with rfl | ⟨hx, hy⟩
  · exact σ.refl x
  · exact h x hx y hy

/-- Explicit characterization of the equivalence relation of `mergePartition π S`. -/
theorem mergePartition_rel_iff (π : Setoid R) (S : Finset R) (x y : R) :
    (mergePartition π S).r x y ↔
      π.r x y ∨ ((∃ s ∈ S, π.r x s) ∧ (∃ t ∈ S, π.r y t)) := by
  let σ : Setoid R :=
    { r := fun a b => π.r a b ∨ ((∃ s ∈ S, π.r a s) ∧ (∃ t ∈ S, π.r b t))
      iseqv :=
        ⟨fun a => Or.inl (π.refl a),
         fun h => h.elim (fun h => Or.inl (π.symm h)) (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩),
         fun h1 h2 => by
           rcases h1 with h1 | ⟨⟨s, hs, hxs⟩, ⟨t, ht, hyt⟩⟩
           · rcases h2 with h2 | ⟨⟨s, hs, hys⟩, ⟨t, ht, hzt⟩⟩
             · exact Or.inl (π.trans h1 h2)
             · exact Or.inr ⟨⟨s, hs, π.trans h1 hys⟩, ⟨t, ht, hzt⟩⟩
           · rcases h2 with h2 | ⟨_, ⟨u, hu, hzu⟩⟩
             · exact Or.inr ⟨⟨s, hs, hxs⟩, ⟨t, ht, π.trans (π.symm h2) hyt⟩⟩
             · exact Or.inr ⟨⟨s, hs, hxs⟩, ⟨u, hu, hzu⟩⟩⟩ }
  have hle₁ : mergePartition π S ≤ σ := by
    rw [mergePartition_le_iff]
    exact ⟨fun _ _ hab => Or.inl hab,
      fun a ha b hb => Or.inr ⟨⟨a, ha, π.refl a⟩, ⟨b, hb, π.refl b⟩⟩⟩
  have hle₂ : σ ≤ mergePartition π S := by
    intro a b hab
    rcases hab with hab | ⟨⟨s, hs, has⟩, ⟨t, ht, hbt⟩⟩
    · exact le_mergePartition π S hab
    · exact (mergePartition π S).trans (le_mergePartition π S has)
        ((mergePartition π S).trans
          (cliqueSetoid_le_mergePartition π S (Or.inr ⟨hs, ht⟩))
          ((mergePartition π S).symm (le_mergePartition π S hbt)))
  exact ⟨fun h => hle₁ h, fun h => hle₂ h⟩

end PartitionDefs

/-! ### Steiner tree instances and full components -/

/-- A Steiner tree problem instance: a finite undirected graph $G = (V, E)$, nonnegative edge
costs $c : E \to \mathbb{R}_{\ge 0}$, a nonempty terminal set $R \subseteq V$ with designated root
$r \in R$, such that all terminals lie in a single connected component of $G$. -/
structure SteinerInstance (V : Type*) [Fintype V] [DecidableEq V] where
  /-- The underlying undirected graph $G = (V, E)$. -/
  graph : SimpleGraph V
  /-- The set of terminals $R \subseteq V$. -/
  terminals : Finset V
  /-- The designated root terminal $r \in R$. -/
  root : V
  /-- The root belongs to the terminal set. -/
  root_mem : root ∈ terminals
  /-- Nonnegative edge costs $c_e$. -/
  cost : Sym2 V → ℝ
  /-- Edge costs are nonnegative. -/
  cost_nonneg : ∀ e, 0 ≤ cost e
  /-- Every pair of terminals is connected in $G$. -/
  connected : ∀ u ∈ terminals, ∀ v ∈ terminals, graph.Reachable u v

namespace SteinerInstance

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The subtype of terminals $R$ of a Steiner tree instance. -/
abbrev Terminal (inst : SteinerInstance V) : Type _ :=
  {v : V // v ∈ inst.terminals}

/-- The root as a terminal. -/
def rootTerm (inst : SteinerInstance V) : inst.Terminal :=
  ⟨inst.root, inst.root_mem⟩

theorem rootTerm_val (inst : SteinerInstance V) : inst.rootTerm.1 = inst.root := by rfl

instance instNonemptyTerminal (inst : SteinerInstance V) : Nonempty inst.Terminal :=
  ⟨inst.rootTerm⟩

/-- Embed a finset of terminals into `Finset V`. -/
def liftTermSet (inst : SteinerInstance V) (K : Finset inst.Terminal) : Finset V :=
  K.map (Function.Embedding.subtype _)

theorem mem_liftTermSet (inst : SteinerInstance V) (K : Finset inst.Terminal) (v : V) :
    v ∈ inst.liftTermSet K ↔ ∃ hv : v ∈ inst.terminals, (⟨v, hv⟩ : inst.Terminal) ∈ K := by
  simp [liftTermSet]

theorem liftTermSet_subset (inst : SteinerInstance V) (K : Finset inst.Terminal) :
    inst.liftTermSet K ⊆ inst.terminals := by
  intro v hv
  exact (inst.mem_liftTermSet K v).mp hv |>.1

theorem card_liftTermSet (inst : SteinerInstance V) (K : Finset inst.Terminal) :
    (inst.liftTermSet K).card = K.card :=
  Finset.card_map _

/-- A Steiner tree instance is *quasibipartite* if Steiner vertices form an independent set
(`main.tex:249`). -/
def IsQuasibipartite (inst : SteinerInstance V) : Prop :=
  ∀ u v, inst.graph.Adj u v → u ∈ inst.terminals ∨ v ∈ inst.terminals

theorem isQuasibipartite_iff (inst : SteinerInstance V) :
    inst.IsQuasibipartite ↔
      ∀ u v, inst.graph.Adj u v → u ∈ inst.terminals ∨ v ∈ inst.terminals := by
  rfl

/-- A Steiner tree instance is *uniformly quasibipartite* if it is quasibipartite and for every
Steiner vertex $s \in V \setminus R$, all edges incident to $s$ have the same cost
(`main.tex:1815-1817`). -/
def IsUniformlyQuasibipartite (inst : SteinerInstance V) : Prop :=
  inst.IsQuasibipartite ∧
    ∀ s, s ∉ inst.terminals → ∃ w : ℝ, 0 ≤ w ∧ ∀ u, inst.graph.Adj s u → inst.cost s(s, u) = w

theorem isUniformlyQuasibipartite_iff (inst : SteinerInstance V) :
    inst.IsUniformlyQuasibipartite ↔
      inst.IsQuasibipartite ∧
        ∀ s, s ∉ inst.terminals →
          ∃ w : ℝ, 0 ≤ w ∧ ∀ u, inst.graph.Adj s u → inst.cost s(s, u) = w := by
  rfl

/-- A Steiner tree instance is *complete and metric* if the graph is complete and edge costs
satisfy the triangle inequality (`main.tex:207-208`). -/
def IsMetric (inst : SteinerInstance V) : Prop :=
  inst.graph = ⊤ ∧
    (∀ u, inst.cost s(u, u) = 0) ∧
    ∀ u v w, inst.cost s(u, w) ≤ inst.cost s(u, v) + inst.cost s(v, w)

theorem isMetric_iff (inst : SteinerInstance V) :
    inst.IsMetric ↔
      inst.graph = ⊤ ∧
        (∀ u, inst.cost s(u, u) = 0) ∧
        ∀ u v w, inst.cost s(u, w) ≤ inst.cost s(u, v) + inst.cost s(v, w) := by
  rfl

/-- A valid Steiner subgraph (connecting all terminals in $G$). -/
def IsSteinerSubgraph (inst : SteinerInstance V) (H : SimpleGraph V) : Prop :=
  H ≤ inst.graph ∧ ∀ u ∈ inst.terminals, ∀ v ∈ inst.terminals, H.Reachable u v

theorem isSteinerSubgraph_iff (inst : SteinerInstance V) (H : SimpleGraph V) :
    inst.IsSteinerSubgraph H ↔
      H ≤ inst.graph ∧ ∀ u ∈ inst.terminals, ∀ v ∈ inst.terminals, H.Reachable u v := by
  rfl

/-- A Steiner tree for `inst` is an acyclic connected subgraph on a vertex set `verts` containing
all terminals. -/
structure SteinerTree (inst : SteinerInstance V) where
  /-- The vertex set of the Steiner tree. -/
  verts : Finset V
  /-- The edges of the Steiner tree. -/
  tree : SimpleGraph V
  /-- All terminals are spanned. -/
  terminals_subset : inst.terminals ⊆ verts
  /-- Subgraph of the instance graph. -/
  tree_le : tree ≤ inst.graph
  /-- Edges stay inside `verts`. -/
  tree_supported : ∀ u v, tree.Adj u v → u ∈ verts ∧ v ∈ verts
  /-- The induced subgraph on `verts` is a tree. -/
  isTree : (tree.induce (verts : Set V)).IsTree

/-- Cost of a subgraph `H` under `inst.cost`. -/
noncomputable def subgraphCost (inst : SteinerInstance V) (H : SimpleGraph V) : ℝ :=
  SimpleGraph.edgeWeightSum H inst.cost

theorem subgraphCost_eq_sum (inst : SteinerInstance V) (H : SimpleGraph V)
    [Fintype H.edgeSet] :
    inst.subgraphCost H = ∑ e ∈ H.edgeFinset, inst.cost e :=
  SimpleGraph.edgeWeightSum_eq_sum_edgeFinset H inst.cost

theorem subgraphCost_nonneg (inst : SteinerInstance V) (H : SimpleGraph V) :
    0 ≤ inst.subgraphCost H := by
  classical
  rw [inst.subgraphCost_eq_sum]
  exact Finset.sum_nonneg fun e _ => inst.cost_nonneg e

theorem subgraphCost_mono (inst : SteinerInstance V) {H₁ H₂ : SimpleGraph V} (h : H₁ ≤ H₂) :
    inst.subgraphCost H₁ ≤ inst.subgraphCost H₂ := by
  classical
  rw [inst.subgraphCost_eq_sum, inst.subgraphCost_eq_sum]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ => inst.cost_nonneg e)
  intro e he
  rw [SimpleGraph.mem_edgeFinset] at he ⊢
  exact SimpleGraph.edgeSet_mono h he

theorem subgraphCost_sup_le (inst : SteinerInstance V) (H₁ H₂ : SimpleGraph V) :
    inst.subgraphCost (H₁ ⊔ H₂) ≤ inst.subgraphCost H₁ + inst.subgraphCost H₂ := by
  classical
  rw [inst.subgraphCost_eq_sum, inst.subgraphCost_eq_sum, inst.subgraphCost_eq_sum]
  have hsub : (H₁ ⊔ H₂).edgeFinset ⊆ H₁.edgeFinset ∪ H₂.edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_sup] at he
    rw [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset]
    exact he
  have h1 : ∑ e ∈ (H₁ ⊔ H₂).edgeFinset, inst.cost e ≤
      ∑ e ∈ H₁.edgeFinset ∪ H₂.edgeFinset, inst.cost e :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => inst.cost_nonneg e
  have h2 := Finset.sum_union_inter (s₁ := H₁.edgeFinset) (s₂ := H₂.edgeFinset) (f := inst.cost)
  have h3 : 0 ≤ ∑ e ∈ H₁.edgeFinset ∩ H₂.edgeFinset, inst.cost e :=
    Finset.sum_nonneg fun e _ => inst.cost_nonneg e
  linarith

theorem subgraphCost_bot (inst : SteinerInstance V) : inst.subgraphCost ⊥ = 0 := by
  classical
  simp [inst.subgraphCost_eq_sum]

/-- A full component of `inst` spanning a nonempty subset `K` of terminals (`main.tex:442-446`). -/
@[ext]
structure FullComponent (inst : SteinerInstance V) (K : Finset inst.Terminal) where
  /-- Vertex set of the full component. -/
  verts : Finset V
  /-- Edge structure of the full component. -/
  tree : SimpleGraph V
  /-- Terminals of the full component are precisely `K`. -/
  verts_inter_terminals : verts ∩ inst.terminals = inst.liftTermSet K
  /-- Subgraph of `inst.graph`. -/
  tree_le : tree ≤ inst.graph
  /-- Edges stay inside `verts`. -/
  tree_supported : ∀ u v, tree.Adj u v → u ∈ verts ∧ v ∈ verts
  /-- Induced subgraph on `verts` is a tree. -/
  isTree : (tree.induce (verts : Set V)).IsTree
  /-- Every terminal in `K` has degree at most 1 when `|K| ≥ 2`. -/
  terminals_are_leaves :
    2 ≤ K.card → ∀ t ∈ inst.liftTermSet K, ∀ u v, tree.Adj t u → tree.Adj t v → u = v

/-- Cost of a full component. -/
noncomputable def FullComponent.cost {inst : SteinerInstance V} {K : Finset inst.Terminal}
    (F : inst.FullComponent K) : ℝ :=
  inst.subgraphCost F.tree

theorem FullComponent.cost_eq_subgraphCost {inst : SteinerInstance V} {K : Finset inst.Terminal}
    (F : inst.FullComponent K) : F.cost = inst.subgraphCost F.tree := by rfl

theorem FullComponent.cost_nonneg {inst : SteinerInstance V} {K : Finset inst.Terminal}
    (F : inst.FullComponent K) : 0 ≤ F.cost :=
  inst.subgraphCost_nonneg F.tree

theorem FullComponent.liftTermSet_subset_verts {inst : SteinerInstance V}
    {K : Finset inst.Terminal} (F : inst.FullComponent K) :
    inst.liftTermSet K ⊆ F.verts := by
  rw [← F.verts_inter_terminals]
  exact Finset.inter_subset_left

instance instFiniteFullComponent (inst : SteinerInstance V) (K : Finset inst.Terminal) :
    Finite (inst.FullComponent K) := by
  refine Finite.of_injective (fun F : inst.FullComponent K => (F.verts, F.tree)) fun F₁ F₂ h => ?_
  exact FullComponent.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- The singleton full component on `{t}` has no edges and cost `0`. -/
def singletonFullComponent (inst : SteinerInstance V) (t : inst.Terminal) :
    inst.FullComponent {t} where
  verts := {t.1}
  tree := ⊥
  verts_inter_terminals := by
    ext x
    simp [liftTermSet, t.2]
  tree_le := bot_le
  tree_supported := by simp
  isTree := by
    have : Nonempty (({t.1} : Finset V) : Set V) := ⟨⟨t.1, by simp⟩⟩
    refine ⟨⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_⟩, fun _ p hp => ?_⟩
    · have ha' : a = t.1 := by simpa using ha
      have hb' : b = t.1 := by simpa using hb
      have heq : (⟨a, ha⟩ : (({t.1} : Finset V) : Set V)) = ⟨b, hb⟩ :=
        Subtype.ext (ha'.trans hb'.symm)
      rw [heq]
    · cases p with
      | nil => exact hp.ne_nil rfl
      | cons h _ => exact h.elim
  terminals_are_leaves := by simp

theorem singletonFullComponent_cost (inst : SteinerInstance V) (t : inst.Terminal) :
    (inst.singletonFullComponent t).cost = 0 :=
  inst.subgraphCost_bot

/-- A single terminal-terminal edge gives a 2-terminal full component. -/
def edgeFullComponent (inst : SteinerInstance V) {t₁ t₂ : inst.Terminal}
    (hadj : inst.graph.Adj t₁.1 t₂.1) : inst.FullComponent {t₁, t₂} where
  verts := {t₁.1, t₂.1}
  tree := SimpleGraph.fromEdgeSet {s(t₁.1, t₂.1)}
  verts_inter_terminals := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, liftTermSet,
      Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists]
    constructor
    · rintro ⟨rfl | rfl, hx⟩
      · exact ⟨t₁.1, hx, Or.inl rfl, rfl⟩
      · exact ⟨t₂.1, hx, Or.inr rfl, rfl⟩
    · rintro ⟨y, hy, h | h, rfl⟩
      · have hy1 : y = t₁.1 := congrArg Subtype.val h
        exact ⟨Or.inl hy1, hy⟩
      · have hy2 : y = t₂.1 := congrArg Subtype.val h
        exact ⟨Or.inr hy2, hy⟩
  tree_le := by
    intro u v huv
    rw [SimpleGraph.fromEdgeSet_adj] at huv
    rcases huv with ⟨hmem, _⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj
    · exact hadj.symm
  tree_supported := by
    intro u v huv
    rw [SimpleGraph.fromEdgeSet_adj] at huv
    rcases huv with ⟨hmem, _⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  isTree := by
    have hne : t₁.1 ≠ t₂.1 := hadj.ne
    have : Nonempty (({t₁.1, t₂.1} : Finset V) : Set V) := ⟨⟨t₁.1, by simp⟩⟩
    have hconn : ((SimpleGraph.fromEdgeSet {s(t₁.1, t₂.1)}).induce
        (({t₁.1, t₂.1} : Finset V) : Set V)).Connected := by
      refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (by simp [SimpleGraph.fromEdgeSet_adj, hne])
      · exact SimpleGraph.Adj.reachable (by simp [SimpleGraph.fromEdgeSet_adj, hne.symm,
          Sym2.eq_swap])
      · exact SimpleGraph.Reachable.refl _
    have hcard_v : Nat.card (({t₁.1, t₂.1} : Finset V) : Set V) = 2 := by
      rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_pair hne]
    have hcard_e : Nat.card (((SimpleGraph.fromEdgeSet {s(t₁.1, t₂.1)}).induce
        (({t₁.1, t₂.1} : Finset V) : Set V)).edgeSet) = 1 := by
      let a₁ : (({t₁.1, t₂.1} : Finset V) : Set V) := ⟨t₁.1, by simp⟩
      let a₂ : (({t₁.1, t₂.1} : Finset V) : Set V) := ⟨t₂.1, by simp⟩
      have heq : (((SimpleGraph.fromEdgeSet {s(t₁.1, t₂.1)}).induce
          (({t₁.1, t₂.1} : Finset V) : Set V)).edgeSet) = {s(a₁, a₂)} := by
        ext e
        induction e using Sym2.ind with
        | _ x y =>
          simp only [SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj, SimpleGraph.fromEdgeSet_adj,
            Set.mem_singleton_iff, Sym2.eq_iff, Subtype.ext_iff, a₁, a₂]
          constructor
          · rintro ⟨h, _⟩; exact h
          · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
            · exact ⟨Or.inl ⟨hx, hy⟩, by rw [hx, hy]; exact hne⟩
            · exact ⟨Or.inr ⟨hx, hy⟩, by rw [hx, hy]; exact hne.symm⟩
      rw [heq, Nat.card_coe_set_eq, Set.ncard_singleton]
    rw [SimpleGraph.isTree_iff_connected_and_card]
    exact ⟨hconn, by omega⟩
  terminals_are_leaves := by
    intro _ t _ u v htu htv
    rw [SimpleGraph.fromEdgeSet_adj] at htu htv
    rcases htu with ⟨h1, hne1⟩
    rcases htv with ⟨h2, _⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h3, rfl⟩ | ⟨h3, rfl⟩
    · rfl
    · exact absurd h3 hne1
    · exact absurd h3 hne1
    · rfl

theorem edgeFullComponent_cost (inst : SteinerInstance V) {t₁ t₂ : inst.Terminal}
    (hadj : inst.graph.Adj t₁.1 t₂.1) :
    (inst.edgeFullComponent hadj).cost = inst.cost s(t₁.1, t₂.1) := by
  classical
  have hne : t₁.1 ≠ t₂.1 := hadj.ne
  rw [FullComponent.cost, inst.subgraphCost_eq_sum]
  have hedg : (inst.edgeFullComponent hadj).tree.edgeFinset = {s(t₁.1, t₂.1)} := by
    ext e
    rw [SimpleGraph.mem_edgeFinset, Finset.mem_singleton]
    simp only [edgeFullComponent, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
      Set.mem_singleton_iff]
    constructor
    · exact fun h => h.1
    · rintro rfl
      refine ⟨rfl, ?_⟩
      simpa using hne
  rw [hedg, Finset.sum_singleton]

/-- A star centered at a Steiner vertex `s ∉ R` with leaves `K ⊆ Γ(s)` (`K.Nonempty`) gives a full
component spanning `K`. -/
def starFullComponent (inst : SteinerInstance V) (s : V) (hs : s ∉ inst.terminals)
    (K : Finset inst.Terminal) (_hK : K.Nonempty)
    (hadj : ∀ t ∈ K, inst.graph.Adj s t.1) : inst.FullComponent K where
  verts := insert s (inst.liftTermSet K)
  tree :=
    { Adj := fun u v => (u = s ∧ v ∈ inst.liftTermSet K) ∨ (v = s ∧ u ∈ inst.liftTermSet K)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun u h => by
        rcases h with ⟨rfl, hu⟩ | ⟨rfl, hu⟩
        · exact hs (inst.liftTermSet_subset K hu)
        · exact hs (inst.liftTermSet_subset K hu)⟩ }
  verts_inter_terminals := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hx, hxt⟩
      · exact absurd hxt hs
      · exact hx
    · intro hx
      exact ⟨Or.inr hx, inst.liftTermSet_subset K hx⟩
  tree_le := by
    intro u v huv
    rcases huv with ⟨rfl, hv⟩ | ⟨rfl, hu⟩
    · obtain ⟨hvt, hmem⟩ := (inst.mem_liftTermSet K v).mp hv
      exact hadj ⟨v, hvt⟩ hmem
    · obtain ⟨hut, hmem⟩ := (inst.mem_liftTermSet K u).mp hu
      exact (hadj ⟨u, hut⟩ hmem).symm
  tree_supported := by
    intro u v huv
    rcases huv with ⟨rfl, hv⟩ | ⟨rfl, hu⟩ <;> simp [*]
  isTree := by
    let T : SimpleGraph V :=
      { Adj := fun u v => (u = s ∧ v ∈ inst.liftTermSet K) ∨ (v = s ∧ u ∈ inst.liftTermSet K)
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun u h => by
          rcases h with ⟨rfl, hu⟩ | ⟨rfl, hu⟩
          · exact hs (inst.liftTermSet_subset K hu)
          · exact hs (inst.liftTermSet_subset K hu)⟩ }
    let V' : Set V := (insert s (inst.liftTermSet K) : Finset V)
    let center : V' := ⟨s, by simp [V']⟩
    have : Nonempty V' := ⟨center⟩
    have hconn : (T.induce V').Connected := by
      refine ⟨fun a b => ?_⟩
      have ha : (T.induce V').Reachable a center := by
        have hamem : a.1 = s ∨ a.1 ∈ inst.liftTermSet K := by simpa [V'] using a.2
        rcases hamem with h | h
        · have : a = center := Subtype.ext h
          rw [this]
        · exact SimpleGraph.Adj.reachable (Or.inr ⟨rfl, h⟩)
      have hb : (T.induce V').Reachable center b := by
        have hbmem : b.1 = s ∨ b.1 ∈ inst.liftTermSet K := by simpa [V'] using b.2
        rcases hbmem with h | h
        · have : b = center := Subtype.ext h
          rw [this]
        · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, h⟩)
      exact ha.trans hb
    have hs_notMem : s ∉ inst.liftTermSet K := fun h => hs (inst.liftTermSet_subset K h)
    have hcard_v : Nat.card V' = K.card + 1 := by
      rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_insert_of_notMem hs_notMem,
        inst.card_liftTermSet]
    have hcard_e : Nat.card (T.induce V').edgeSet = K.card := by
      classical
      let f : {t // t ∈ K} → Sym2 V' := fun t =>
        s(center, (⟨t.1.1, by simp [V', inst.mem_liftTermSet, t.2]⟩ : V'))
      have hbij : (T.induce V').edgeFinset = Finset.univ.image f := by
        ext e
        induction e using Sym2.ind with
        | _ x y =>
          simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj,
            Finset.mem_image, Finset.mem_univ, true_and, Sym2.eq_iff, Subtype.ext_iff, T, f, center]
          constructor
          · rintro (⟨hx, hy⟩ | ⟨hy, hx⟩)
            · obtain ⟨hyt, htK⟩ := (inst.mem_liftTermSet K y.1).mp hy
              exact ⟨⟨⟨y.1, hyt⟩, htK⟩, Or.inl ⟨hx.symm, rfl⟩⟩
            · obtain ⟨hxt, htK⟩ := (inst.mem_liftTermSet K x.1).mp hx
              exact ⟨⟨⟨x.1, hxt⟩, htK⟩, Or.inr ⟨hy.symm, rfl⟩⟩
          · rintro ⟨⟨t, htK⟩, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
            · refine Or.inl ⟨hx.symm, ?_⟩
              rw [← hy]
              exact (inst.mem_liftTermSet K t.1).mpr ⟨t.2, htK⟩
            · refine Or.inr ⟨hx.symm, ?_⟩
              rw [← hy]
              exact (inst.mem_liftTermSet K t.1).mpr ⟨t.2, htK⟩
      rw [Nat.card_coe_set_eq, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, hbij,
        Finset.card_image_of_injective]
      · simp
      · intro t₁ t₂ h
        simp only [f, Sym2.eq_iff, Subtype.ext_iff, center] at h
        rcases h with ⟨_, h⟩ | ⟨h1, _⟩
        · exact Subtype.ext (Subtype.ext h)
        · exact absurd (h1.symm ▸ t₂.1.2) hs
    change (T.induce V').IsTree
    rw [SimpleGraph.isTree_iff_connected_and_card]
    exact ⟨hconn, by omega⟩
  terminals_are_leaves := by
    intro _ t ht u v htu htv
    rcases htu with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact absurd (inst.liftTermSet_subset K ht) hs
    · rcases htv with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact absurd (inst.liftTermSet_subset K ht) hs
      · rfl

theorem starFullComponent_cost (inst : SteinerInstance V) (s : V) (hs : s ∉ inst.terminals)
    (K : Finset inst.Terminal) (hK : K.Nonempty) (hadj : ∀ t ∈ K, inst.graph.Adj s t.1) :
    (inst.starFullComponent s hs K hK hadj).cost = ∑ t ∈ K, inst.cost s(s, t.1) := by
  classical
  rw [FullComponent.cost, inst.subgraphCost_eq_sum]
  have hedg : (inst.starFullComponent s hs K hK hadj).tree.edgeFinset =
      K.image fun t => s(s, t.1) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      simp only [starFullComponent, Finset.mem_image, Sym2.eq_iff]
      constructor
      · rintro (⟨rfl, hv⟩ | ⟨rfl, hu⟩)
        · obtain ⟨hvt, htK⟩ := (inst.mem_liftTermSet K v).mp hv
          exact ⟨⟨v, hvt⟩, htK, Or.inl ⟨rfl, rfl⟩⟩
        · obtain ⟨hut, htK⟩ := (inst.mem_liftTermSet K u).mp hu
          exact ⟨⟨u, hut⟩, htK, Or.inr ⟨rfl, rfl⟩⟩
      · rintro ⟨t, htK, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact Or.inl ⟨rfl, (inst.mem_liftTermSet K t.1).mpr ⟨t.2, htK⟩⟩
        · exact Or.inr ⟨rfl, (inst.mem_liftTermSet K t.1).mpr ⟨t.2, htK⟩⟩
  rw [hedg, Finset.sum_image]
  intro t₁ _ t₂ _ h
  simp only [Sym2.eq_iff] at h
  rcases h with ⟨_, h⟩ | ⟨h1, _⟩
  · exact Subtype.ext h
  · exact absurd (h1.symm ▸ t₂.2) hs

/-- The family $\mathcal{K}$ of realizable nonempty terminal subsets (hyperedges) of `inst`. -/
noncomputable def hyperedges (inst : SteinerInstance V) : Finset (Finset inst.Terminal) := by
  classical
  exact Finset.univ.filter fun K => K.Nonempty ∧ Nonempty (inst.FullComponent K)

theorem mem_hyperedges {inst : SteinerInstance V} {K : Finset inst.Terminal} :
    K ∈ inst.hyperedges ↔ K.Nonempty ∧ Nonempty (inst.FullComponent K) := by
  classical
  simp [hyperedges]

theorem singleton_mem_hyperedges (inst : SteinerInstance V) (t : inst.Terminal) :
    ({t} : Finset inst.Terminal) ∈ inst.hyperedges :=
  mem_hyperedges.mpr ⟨Finset.singleton_nonempty t, ⟨inst.singletonFullComponent t⟩⟩

/-- The minimum full-component cost $C_K$ for a hyperedge $K \in \mathcal{K}$ (`main.tex:530`). -/
noncomputable def fullCompCost (inst : SteinerInstance V) (K : Finset inst.Terminal) : ℝ :=
  sInf (Set.range fun F : inst.FullComponent K => F.cost)

theorem exists_min_fullComponent (inst : SteinerInstance V) {K : Finset inst.Terminal}
    (hK : Nonempty (inst.FullComponent K)) :
    ∃ F : inst.FullComponent K, F.cost = inst.fullCompCost K ∧
      ∀ F' : inst.FullComponent K, F.cost ≤ F'.cost := by
  have hne : (Set.range fun F : inst.FullComponent K => F.cost).Nonempty :=
    Set.range_nonempty _
  have hfin : (Set.range fun F : inst.FullComponent K => F.cost).Finite :=
    Set.finite_range _
  obtain ⟨c, ⟨F, rfl⟩, hmin⟩ := hfin.exists_minimalFor id _ hne
  have hle : ∀ F' : inst.FullComponent K, F.cost ≤ F'.cost := fun F' =>
    le_of_not_gt fun hlt => not_lt_of_ge (hmin ⟨F', rfl⟩ (le_of_lt hlt)) hlt
  have hisLeast : IsLeast (Set.range fun F : inst.FullComponent K => F.cost) F.cost :=
    ⟨⟨F, rfl⟩, by rintro _ ⟨F', rfl⟩; exact hle F'⟩
  exact ⟨F, hisLeast.csInf_eq.symm, hle⟩

theorem fullCompCost_le (inst : SteinerInstance V) {K : Finset inst.Terminal}
    (F : inst.FullComponent K) : inst.fullCompCost K ≤ F.cost := by
  obtain ⟨F₀, hF₀, hle⟩ := inst.exists_min_fullComponent ⟨F⟩
  rw [← hF₀]
  exact hle F

theorem fullCompCost_nonneg (inst : SteinerInstance V) (K : Finset inst.Terminal) :
    0 ≤ inst.fullCompCost K := by
  by_cases h : Nonempty (inst.FullComponent K)
  · obtain ⟨F, hF, _⟩ := inst.exists_min_fullComponent h
    rw [← hF]
    exact F.cost_nonneg
  · have hemp : Set.range (fun F : inst.FullComponent K => F.cost) = ∅ := by
      ext x
      simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
      intro F _
      exact h ⟨F⟩
    simp [fullCompCost, hemp]

theorem fullCompCost_singleton (inst : SteinerInstance V) (t : inst.Terminal) :
    inst.fullCompCost {t} = 0 :=
  le_antisymm
    ((inst.fullCompCost_le (inst.singletonFullComponent t)).trans_eq
      (inst.singletonFullComponent_cost t))
    (inst.fullCompCost_nonneg {t})

end SteinerInstance

/-! ### Abstract Hypergraphic LP Formulations: `(P)`, `(P_D)`, `(P')`, `(S)`, `(D)`, `(D_D)` -/

section HypergraphicLPs

variable {R : Type*}

/-- Valid subsets of $R$ with respect to root $r \in R$: nonempty subsets not containing $r$
(`main.tex:589`). -/
abbrev ValidSubset (r : R) : Type _ :=
  {U : Finset R // U.Nonempty ∧ r ∉ U}

/-- Directed hyperedges $\overrightarrow{\mathcal{K}}$: pairs $(K, i)$ with $K \in \mathcal{K}$ and
$i \in K$ (`main.tex:579-593`). -/
@[ext]
structure DirHyperedge (𝒦 : Finset (Finset R)) where
  /-- The underlying hyperedge $K \in \mathcal{K}$. -/
  edge : Finset R
  /-- Proof that $K \in \mathcal{K}$. -/
  edge_mem : edge ∈ 𝒦
  /-- The head terminal $i \in K$. -/
  head : R
  /-- Proof that $i \in K$. -/
  head_mem : head ∈ edge

instance instDecidableEqDirHyperedge [DecidableEq R] {𝒦 : Finset (Finset R)} :
    DecidableEq (DirHyperedge 𝒦) := fun e₁ e₂ =>
  if h1 : e₁.edge = e₂.edge then
    if h2 : e₁.head = e₂.head then isTrue (DirHyperedge.ext h1 h2)
    else isFalse fun h => h2 (congrArg DirHyperedge.head h)
  else isFalse fun h => h1 (congrArg DirHyperedge.edge h)

instance instFintypeDirHyperedge [Fintype R] [DecidableEq R] {𝒦 : Finset (Finset R)} :
    Fintype (DirHyperedge 𝒦) :=
  Fintype.ofEquiv {p : 𝒦 × R // p.2 ∈ p.1.1}
    { toFun := fun p => ⟨p.1.1.1, p.1.1.2, p.1.2, p.2⟩
      invFun := fun e => ⟨(⟨e.edge, e.edge_mem⟩, e.head), e.head_mem⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }

/-- A directed hyperedge $K^i$ leaves $U$ ($K^i \in \Delta^{\mathrm{out}}(U)$) iff
$U \cap K \neq \varnothing$ and $i \notin U$ (`main.tex:590-592`). -/
def dirLeaves [DecidableEq R] {𝒦 : Finset (Finset R)} (U : Finset R)
    (e : DirHyperedge 𝒦) : Prop :=
  (U ∩ e.edge).Nonempty ∧ e.head ∉ U

theorem dirLeaves_iff [DecidableEq R] {𝒦 : Finset (Finset R)} (U : Finset R)
    (e : DirHyperedge 𝒦) : dirLeaves U e ↔ (U ∩ e.edge).Nonempty ∧ e.head ∉ U := by rfl

instance instDecidableDirLeaves [DecidableEq R] {𝒦 : Finset (Finset R)} (U : Finset R)
    (e : DirHyperedge 𝒦) : Decidable (dirLeaves U e) :=
  inferInstanceAs (Decidable ((U ∩ e.edge).Nonempty ∧ e.head ∉ U))

/-- Objective value $\sum_{K \in \mathcal{K}} C_K x_K$ of an undirected hyperedge vector `x`. -/
def hyperObj (𝒦 : Finset (Finset R)) (C : Finset R → ℝ) (x : 𝒦 → ℝ) : ℝ :=
  ∑ K : 𝒦, C K.1 * x K

theorem hyperObj_eq_sum (𝒦 : Finset (Finset R)) (C : Finset R → ℝ) (x : 𝒦 → ℝ) :
    hyperObj 𝒦 C x = ∑ K : 𝒦, C K.1 * x K := by rfl

/-- Objective value $\sum_{K^i} C_K x_{K^i}$ of a directed hyperedge vector `x`. -/
def dirObj [Fintype R] [DecidableEq R] (𝒦 : Finset (Finset R)) (C : Finset R → ℝ)
    (x : DirHyperedge 𝒦 → ℝ) : ℝ :=
  ∑ e : DirHyperedge 𝒦, C e.edge * x e

theorem dirObj_eq_sum [Fintype R] [DecidableEq R] (𝒦 : Finset (Finset R)) (C : Finset R → ℝ)
    (x : DirHyperedge 𝒦 → ℝ) :
    dirObj 𝒦 C x = ∑ e : DirHyperedge 𝒦, C e.edge * x e := by rfl

/-- Feasibility for the unbounded partition LP `(P)` (`eq:LP-PU`, `main.tex:660-663`). -/
def IsFeasibleP (𝒦 : Finset (Finset R)) (x : 𝒦 → ℝ) : Prop :=
  (∀ K, 0 ≤ x K) ∧ ∀ π : Setoid R, (rank π - 1 : ℝ) ≤ ∑ K : 𝒦, x K * (rankContrib π K.1 : ℝ)

theorem isFeasibleP_iff {𝒦 : Finset (Finset R)} {x : 𝒦 → ℝ} :
    IsFeasibleP 𝒦 x ↔
      (∀ K, 0 ≤ x K) ∧
        ∀ π : Setoid R, (rank π - 1 : ℝ) ≤ ∑ K : 𝒦, x K * (rankContrib π K.1 : ℝ) := by rfl

/-- Feasibility for the partition dual LP `(P_D)` (`eq:LP-PUD`, `main.tex:667-670`). -/
def IsFeasiblePD [Finite R] (𝒦 : Finset (Finset R)) (C : Finset R → ℝ)
    (y : Setoid R → ℝ) : Prop :=
  let _ : Fintype (Setoid R) := Fintype.ofFinite (Setoid R)
  (∀ π, 0 ≤ y π) ∧ ∀ K : 𝒦, ∑ π : Setoid R, y π * (rankContrib π K.1 : ℝ) ≤ C K.1

theorem isFeasiblePD_iff [Finite R] (𝒦 : Finset (Finset R))
    (C : Finset R → ℝ) (y : Setoid R → ℝ) [Fintype (Setoid R)] :
    IsFeasiblePD 𝒦 C y ↔
      (∀ π, 0 ≤ y π) ∧ ∀ K : 𝒦, ∑ π : Setoid R, y π * (rankContrib π K.1 : ℝ) ≤ C K.1 := by
  unfold IsFeasiblePD
  congr!

/-- Objective value of a dual solution to `(P_D)`. -/
noncomputable def objPD [Finite R] (y : Setoid R → ℝ) : ℝ :=
  let _ : Fintype (Setoid R) := Fintype.ofFinite (Setoid R)
  ∑ π : Setoid R, (rank π - 1 : ℝ) * y π

theorem objPD_eq_sum [Finite R] (y : Setoid R → ℝ) [Fintype (Setoid R)] :
    objPD y = ∑ π : Setoid R, (rank π - 1 : ℝ) * y π := by
  unfold objPD
  congr!

/-- Feasibility for the bounded partition LP `(P')` (`eq:LP-P2`, `main.tex:682-684`). -/
def IsFeasibleP' [Fintype R] (𝒦 : Finset (Finset R)) (x : 𝒦 → ℝ) : Prop :=
  IsFeasibleP 𝒦 x ∧ ∑ K : 𝒦, x K * (setRank K.1 : ℝ) = (setRank (Finset.univ : Finset R) : ℝ)

theorem isFeasibleP'_iff [Fintype R] {𝒦 : Finset (Finset R)} {x : 𝒦 → ℝ} :
    IsFeasibleP' 𝒦 x ↔
      IsFeasibleP 𝒦 x ∧
        ∑ K : 𝒦, x K * (setRank K.1 : ℝ) = (setRank (Finset.univ : Finset R) : ℝ) := by rfl

/-- Feasibility for the subtour elimination LP `(S)` (`eq:LP-S`, `main.tex:564-567`). -/
def IsFeasibleS [Fintype R] [DecidableEq R] (𝒦 : Finset (Finset R)) (x : 𝒦 → ℝ) : Prop :=
  (∀ K, 0 ≤ x K) ∧
    ∑ K : 𝒦, x K * (setRank K.1 : ℝ) = (setRank (Finset.univ : Finset R) : ℝ) ∧
    ∀ S : Finset R, ∑ K : 𝒦, x K * (setRank (K.1 ∩ S) : ℝ) ≤ (setRank S : ℝ)

theorem isFeasibleS_iff [Fintype R] [DecidableEq R] {𝒦 : Finset (Finset R)} {x : 𝒦 → ℝ} :
    IsFeasibleS 𝒦 x ↔
      (∀ K, 0 ≤ x K) ∧
        ∑ K : 𝒦, x K * (setRank K.1 : ℝ) = (setRank (Finset.univ : Finset R) : ℝ) ∧
        ∀ S : Finset R, ∑ K : 𝒦, x K * (setRank (K.1 ∩ S) : ℝ) ≤ (setRank S : ℝ) := by rfl

/-- Feasibility for the directed hypergraph LP `(D)` (`eq:LP-PUDir`, `main.tex:599-604`). -/
def IsFeasibleD [Fintype R] [DecidableEq R] (r : R) (𝒦 : Finset (Finset R))
    (x : DirHyperedge 𝒦 → ℝ) : Prop :=
  (∀ e, 0 ≤ x e) ∧
    ∀ U : ValidSubset r, (1 : ℝ) ≤ ∑ e ∈ Finset.univ.filter (dirLeaves U.1), x e

theorem isFeasibleD_iff [Fintype R] [DecidableEq R] {r : R} {𝒦 : Finset (Finset R)}
    {x : DirHyperedge 𝒦 → ℝ} :
    IsFeasibleD r 𝒦 x ↔
      (∀ e, 0 ≤ x e) ∧
        ∀ U : ValidSubset r, (1 : ℝ) ≤ ∑ e ∈ Finset.univ.filter (dirLeaves U.1), x e := by rfl

/-- Feasibility for the directed hypergraph dual LP `(D_D)` (`eq:LP-A`, `main.tex:608-611`). -/
def IsFeasibleDD [Fintype R] [DecidableEq R] (r : R) (𝒦 : Finset (Finset R)) (C : Finset R → ℝ)
    (z : ValidSubset r → ℝ) : Prop :=
  (∀ U, 0 ≤ z U) ∧
    ∀ e : DirHyperedge 𝒦, ∑ U ∈ Finset.univ.filter (fun U : ValidSubset r => dirLeaves U.1 e),
      z U ≤ C e.edge

theorem isFeasibleDD_iff [Fintype R] [DecidableEq R] {r : R} {𝒦 : Finset (Finset R)}
    {C : Finset R → ℝ} {z : ValidSubset r → ℝ} :
    IsFeasibleDD r 𝒦 C z ↔
      (∀ U, 0 ≤ z U) ∧
        ∀ e : DirHyperedge 𝒦,
          ∑ U ∈ Finset.univ.filter (fun U : ValidSubset r => dirLeaves U.1 e),
            z U ≤ C e.edge := by rfl

/-- Objective value of a dual solution to `(D_D)`. -/
def objDD [Fintype R] [DecidableEq R] {r : R} (z : ValidSubset r → ℝ) : ℝ :=
  ∑ U : ValidSubset r, z U

theorem objDD_eq_sum [Fintype R] [DecidableEq R] {r : R} (z : ValidSubset r → ℝ) :
    objDD z = ∑ U : ValidSubset r, z U := by rfl

/-- Optimal value $\mathrm{OPT}(\mathcal{P})$. -/
noncomputable def optP (𝒦 : Finset (Finset R)) (C : Finset R → ℝ) : ℝ :=
  sInf (hyperObj 𝒦 C '' {x | IsFeasibleP 𝒦 x})

theorem optP_eq_sInf (𝒦 : Finset (Finset R)) (C : Finset R → ℝ) :
    optP 𝒦 C = sInf (hyperObj 𝒦 C '' {x | IsFeasibleP 𝒦 x}) := by rfl

/-- Optimal value $\mathrm{OPT}(\mathcal{P}_D)$. -/
noncomputable def optPD [Finite R] (𝒦 : Finset (Finset R)) (C : Finset R → ℝ) : ℝ :=
  sSup (objPD '' {y | IsFeasiblePD 𝒦 C y})

theorem optPD_eq_sSup [Finite R] (𝒦 : Finset (Finset R)) (C : Finset R → ℝ) :
    optPD 𝒦 C = sSup (objPD '' {y | IsFeasiblePD 𝒦 C y}) := by rfl

/-- Optimal value $\mathrm{OPT}(\mathcal{P}')$. -/
noncomputable def optP' [Fintype R] (𝒦 : Finset (Finset R)) (C : Finset R → ℝ) : ℝ :=
  sInf (hyperObj 𝒦 C '' {x | IsFeasibleP' 𝒦 x})

theorem optP'_eq_sInf [Fintype R] (𝒦 : Finset (Finset R)) (C : Finset R → ℝ) :
    optP' 𝒦 C = sInf (hyperObj 𝒦 C '' {x | IsFeasibleP' 𝒦 x}) := by rfl

/-- Optimal value $\mathrm{OPT}(\mathcal{S})$. -/
noncomputable def optS [Fintype R] [DecidableEq R] (𝒦 : Finset (Finset R)) (C : Finset R → ℝ) : ℝ :=
  sInf (hyperObj 𝒦 C '' {x | IsFeasibleS 𝒦 x})

theorem optS_eq_sInf [Fintype R] [DecidableEq R] (𝒦 : Finset (Finset R)) (C : Finset R → ℝ) :
    optS 𝒦 C = sInf (hyperObj 𝒦 C '' {x | IsFeasibleS 𝒦 x}) := by rfl

/-- Optimal value $\mathrm{OPT}(\mathcal{D})$. -/
noncomputable def optD [Fintype R] [DecidableEq R] (r : R) (𝒦 : Finset (Finset R))
    (C : Finset R → ℝ) : ℝ :=
  sInf (dirObj 𝒦 C '' {x | IsFeasibleD r 𝒦 x})

theorem optD_eq_sInf [Fintype R] [DecidableEq R] (r : R) (𝒦 : Finset (Finset R))
    (C : Finset R → ℝ) :
    optD r 𝒦 C = sInf (dirObj 𝒦 C '' {x | IsFeasibleD r 𝒦 x}) := by rfl

/-- Optimal value $\mathrm{OPT}(\mathcal{D}_D)$. -/
noncomputable def optDD [Fintype R] [DecidableEq R] (r : R) (𝒦 : Finset (Finset R))
    (C : Finset R → ℝ) : ℝ :=
  sSup (objDD '' {z | IsFeasibleDD r 𝒦 C z})

theorem optDD_eq_sSup [Fintype R] [DecidableEq R] (r : R) (𝒦 : Finset (Finset R))
    (C : Finset R → ℝ) :
    optDD r 𝒦 C = sSup (objDD '' {z | IsFeasibleDD r 𝒦 C z}) := by rfl

/-- Weak duality between `(P_D)` and `(P)`. -/
theorem objPD_le_hyperObj [Finite R] {𝒦 : Finset (Finset R)} {C : Finset R → ℝ}
    {x : 𝒦 → ℝ} {y : Setoid R → ℝ}
    (hx : IsFeasibleP 𝒦 x) (hy : IsFeasiblePD 𝒦 C y) :
    objPD y ≤ hyperObj 𝒦 C x := by
  let _ : Fintype (Setoid R) := Fintype.ofFinite (Setoid R)
  calc objPD y
      = ∑ π : Setoid R, (rank π - 1 : ℝ) * y π := rfl
    _ ≤ ∑ π : Setoid R, (∑ K : 𝒦, x K * (rankContrib π K.1 : ℝ)) * y π :=
        Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_right (hx.2 π) (hy.1 π)
    _ = ∑ π : Setoid R, ∑ K : 𝒦, x K * (y π * (rankContrib π K.1 : ℝ)) := by
        refine Finset.sum_congr rfl fun π _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun K _ => by ring
    _ = ∑ K : 𝒦, x K * ∑ π : Setoid R, y π * (rankContrib π K.1 : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun K _ => by rw [Finset.mul_sum]
    _ ≤ ∑ K : 𝒦, x K * C K.1 :=
        Finset.sum_le_sum fun K _ => mul_le_mul_of_nonneg_left (hy.2 K) (hx.1 K)
    _ = hyperObj 𝒦 C x := by
        refine Finset.sum_congr rfl fun K _ => mul_comm _ _

/-- Strong LP duality and optimum attainment for `(P)` and `(P_D)`. -/
theorem strongDuality_P [Finite R] {𝒦 : Finset (Finset R)} {C : Finset R → ℝ}
    (hC : ∀ K ∈ 𝒦, 0 ≤ C K) (hP : ∃ x, IsFeasibleP 𝒦 x) :
    (∃ x, IsFeasibleP 𝒦 x ∧ hyperObj 𝒦 C x = optP 𝒦 C) ∧
    (∃ y, IsFeasiblePD 𝒦 C y ∧ objPD y = optPD 𝒦 C) ∧
    optPD 𝒦 C = optP 𝒦 C := by
  classical
  let _ : Fintype (Setoid R) := Fintype.ofFinite (Setoid R)
  let A : Matrix 𝒦 (Setoid R) ℝ := Matrix.of fun K π => (rankContrib π K.1 : ℝ)
  let b : 𝒦 → ℝ := fun K => C K.1
  let c : Setoid R → ℝ := fun π => (rank π - 1 : ℝ)
  have hDual : ∃ y : Setoid R → ℝ, 0 ≤ y ∧ A *ᵥ y ≤ b := by
    refine ⟨0, le_rfl, fun K => ?_⟩
    simp only [Matrix.mulVec_zero, Pi.zero_apply, b]
    exact hC K.1 K.2
  have hPrimal : ∃ x : 𝒦 → ℝ, 0 ≤ x ∧ c ≤ x ᵥ* A := by
    obtain ⟨x, hx0, hx⟩ := hP
    refine ⟨x, hx0, fun π => ?_⟩
    simpa [A, c, Matrix.vecMul, dotProduct] using hx π
  obtain ⟨v, hMax, hMin⟩ :=
    Matrix.exists_isGreatest_isLeast_dotProduct_of_nonneg A b c hDual hPrimal
  have hsetP : (hyperObj 𝒦 C '' {x | IsFeasibleP 𝒦 x}) =
      ((· ⬝ᵥ b) '' {x | 0 ≤ x ∧ c ≤ x ᵥ* A}) := by
    ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, ⟨hx0, hx⟩, rfl⟩
      refine ⟨x, ⟨hx0, fun π => by simpa [A, c, Matrix.vecMul, dotProduct] using hx π⟩, ?_⟩
      simp [dotProduct, hyperObj, b, mul_comm]
    · rintro ⟨x, ⟨hx0, hx⟩, rfl⟩
      refine ⟨x, ⟨hx0, fun π => by simpa [A, c, Matrix.vecMul, dotProduct] using hx π⟩, ?_⟩
      simp [dotProduct, hyperObj, b, mul_comm]
  have hsetD : (objPD '' {y | IsFeasiblePD 𝒦 C y}) =
      ((c ⬝ᵥ ·) '' {y | 0 ≤ y ∧ A *ᵥ y ≤ b}) := by
    ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, ⟨hy0, hy⟩, rfl⟩
      refine ⟨y, ⟨hy0, fun K => ?_⟩, ?_⟩
      · simpa [A, b, Matrix.mulVec, dotProduct, mul_comm] using hy K
      · simp [dotProduct, objPD, c]
    · rintro ⟨y, ⟨hy0, hy⟩, rfl⟩
      refine ⟨y, ⟨hy0, fun K => ?_⟩, ?_⟩
      · simpa [A, b, Matrix.mulVec, dotProduct, mul_comm] using hy K
      · simp [dotProduct, objPD, c]
  have hvP : optP 𝒦 C = v := by rw [optP, hsetP]; exact hMin.csInf_eq
  have hvD : optPD 𝒦 C = v := by rw [optPD, hsetD]; exact hMax.csSup_eq
  obtain ⟨x, hx, hxv⟩ := hMin.1
  obtain ⟨y, hy, hyv⟩ := hMax.1
  refine ⟨⟨x, ⟨hx.1, fun π => by simpa [A, c, Matrix.vecMul, dotProduct] using hx.2 π⟩, ?_⟩,
    ⟨y, ⟨hy.1, fun K => by simpa [A, b, Matrix.mulVec, dotProduct, mul_comm] using hy.2 K⟩, ?_⟩,
    hvD.trans hvP.symm⟩
  · rw [hvP, ← hxv]; simp [dotProduct, hyperObj, b, mul_comm]
  · rw [hvD, ← hyv]; simp [dotProduct, objPD, c]

/-- Strong LP duality and optimum attainment for `(D)` and `(D_D)`. -/
theorem strongDuality_D [Fintype R] [DecidableEq R] {r : R} {𝒦 : Finset (Finset R)}
    {C : Finset R → ℝ} (hC : ∀ K ∈ 𝒦, 0 ≤ C K) (hD : ∃ x, IsFeasibleD r 𝒦 x) :
    (∃ x, IsFeasibleD r 𝒦 x ∧ dirObj 𝒦 C x = optD r 𝒦 C) ∧
    (∃ z, IsFeasibleDD r 𝒦 C z ∧ objDD z = optDD r 𝒦 C) ∧
    optDD r 𝒦 C = optD r 𝒦 C := by
  let A : Matrix (DirHyperedge 𝒦) (ValidSubset r) ℝ :=
    Matrix.of fun e U => if dirLeaves U.1 e then 1 else 0
  let b : DirHyperedge 𝒦 → ℝ := fun e => C e.edge
  let c : ValidSubset r → ℝ := fun _ => 1
  have hDual : ∃ z : ValidSubset r → ℝ, 0 ≤ z ∧ A *ᵥ z ≤ b := by
    refine ⟨0, le_rfl, fun e => ?_⟩
    simp only [Matrix.mulVec_zero, Pi.zero_apply, b]
    exact hC e.edge e.edge_mem
  have hPrimal : ∃ x : DirHyperedge 𝒦 → ℝ, 0 ≤ x ∧ c ≤ x ᵥ* A := by
    obtain ⟨x, hx0, hx⟩ := hD
    refine ⟨x, hx0, fun U => ?_⟩
    simpa [A, c, Matrix.vecMul, dotProduct, Finset.sum_filter] using hx U
  obtain ⟨v, hMax, hMin⟩ :=
    Matrix.exists_isGreatest_isLeast_dotProduct_of_nonneg A b c hDual hPrimal
  have hsetP : (dirObj 𝒦 C '' {x | IsFeasibleD r 𝒦 x}) =
      ((· ⬝ᵥ b) '' {x | 0 ≤ x ∧ c ≤ x ᵥ* A}) := by
    ext t
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, ⟨hx0, hx⟩, rfl⟩
      refine ⟨x, ⟨hx0, fun U => ?_⟩, ?_⟩
      · simpa [A, c, Matrix.vecMul, dotProduct, Finset.sum_filter] using hx U
      · simp [dotProduct, dirObj, b, mul_comm]
    · rintro ⟨x, ⟨hx0, hx⟩, rfl⟩
      refine ⟨x, ⟨hx0, fun U => ?_⟩, ?_⟩
      · simpa [A, c, Matrix.vecMul, dotProduct, Finset.sum_filter] using hx U
      · simp [dotProduct, dirObj, b, mul_comm]
  have hsetD : (objDD '' {z | IsFeasibleDD r 𝒦 C z}) =
      ((c ⬝ᵥ ·) '' {z | 0 ≤ z ∧ A *ᵥ z ≤ b}) := by
    ext t
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, ⟨hz0, hz⟩, rfl⟩
      refine ⟨z, ⟨hz0, fun e => ?_⟩, ?_⟩
      · simpa [A, b, Matrix.mulVec, dotProduct, Finset.sum_filter] using hz e
      · simp [dotProduct, objDD, c]
    · rintro ⟨z, ⟨hz0, hz⟩, rfl⟩
      refine ⟨z, ⟨hz0, fun e => ?_⟩, ?_⟩
      · simpa [A, b, Matrix.mulVec, dotProduct, Finset.sum_filter] using hz e
      · simp [dotProduct, objDD, c]
  have hvP : optD r 𝒦 C = v := by rw [optD, hsetP]; exact hMin.csInf_eq
  have hvD : optDD r 𝒦 C = v := by rw [optDD, hsetD]; exact hMax.csSup_eq
  obtain ⟨x, hx, hxv⟩ := hMin.1
  obtain ⟨z, hz, hzv⟩ := hMax.1
  refine ⟨⟨x, ⟨hx.1, fun U => by
      simpa [A, c, Matrix.vecMul, dotProduct, Finset.sum_filter] using hx.2 U⟩, ?_⟩,
    ⟨z, ⟨hz.1, fun e => by
      simpa [A, b, Matrix.mulVec, dotProduct, Finset.sum_filter] using hz.2 e⟩, ?_⟩,
    hvD.trans hvP.symm⟩
  · rw [hvP, ← hxv]; simp [dotProduct, dirObj, b, mul_comm]
  · rw [hvD, ← hzv]; simp [dotProduct, objDD, c]

theorem optP_le_of_feasible {𝒦 : Finset (Finset R)} {C : Finset R → ℝ}
    (hC : ∀ K ∈ 𝒦, 0 ≤ C K) {x : 𝒦 → ℝ} (hx : IsFeasibleP 𝒦 x) :
    optP 𝒦 C ≤ hyperObj 𝒦 C x := by
  refine csInf_le ?_ ⟨x, hx, rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨x', hx', rfl⟩
  exact Finset.sum_nonneg fun K _ => mul_nonneg (hC K.1 K.2) (hx'.1 K)

theorem objPD_le_optP [Finite R] {𝒦 : Finset (Finset R)} {C : Finset R → ℝ}
    (hP : ∃ x, IsFeasibleP 𝒦 x) {y : Setoid R → ℝ} (hy : IsFeasiblePD 𝒦 C y) :
    objPD y ≤ optP 𝒦 C := by
  obtain ⟨x₀, hx₀⟩ := hP
  refine le_csInf ⟨hyperObj 𝒦 C x₀, x₀, hx₀, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact objPD_le_hyperObj hx hy

theorem optD_le_of_feasible [Fintype R] [DecidableEq R] {r : R} {𝒦 : Finset (Finset R)}
    {C : Finset R → ℝ} (hC : ∀ K ∈ 𝒦, 0 ≤ C K) {x : DirHyperedge 𝒦 → ℝ}
    (hx : IsFeasibleD r 𝒦 x) : optD r 𝒦 C ≤ dirObj 𝒦 C x := by
  refine csInf_le ?_ ⟨x, hx, rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨x', hx', rfl⟩
  exact Finset.sum_nonneg fun e _ => mul_nonneg (hC e.edge e.edge_mem) (hx'.1 e)

end HypergraphicLPs

/-! ### Bidirected Cut Relaxation `(B)` and Dual `(B_D)` -/

section BidirectedCut

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Directed arcs of a Steiner tree instance: both orientations of every edge of `inst.graph`. -/
@[ext]
structure Arc (inst : SteinerInstance V) where
  /-- Tail vertex of the arc. -/
  src : V
  /-- Head vertex of the arc. -/
  dst : V
  /-- Adjacency witness in `inst.graph`. -/
  adj : inst.graph.Adj src dst

instance instDecidableEqArc {inst : SteinerInstance V} : DecidableEq (Arc inst) := fun a₁ a₂ =>
  if h1 : a₁.src = a₂.src then
    if h2 : a₁.dst = a₂.dst then isTrue (Arc.ext h1 h2)
    else isFalse fun h => h2 (congrArg Arc.dst h)
  else isFalse fun h => h1 (congrArg Arc.src h)

instance instFiniteArc {inst : SteinerInstance V} : Finite (Arc inst) :=
  Finite.of_injective (fun a : Arc inst => (a.src, a.dst)) fun _ _ h =>
    Arc.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Valid vertex subsets $U \in \mathrm{valid}(V)$: containing a terminal and omitting the root
(`main.tex:400-401`). -/
abbrev ValidVertSubset (inst : SteinerInstance V) : Type _ :=
  {U : Finset V // (U ∩ inst.terminals).Nonempty ∧ inst.root ∉ U}

/-- An arc `a = (u, v)` leaves `U` ($a \in \delta^{\mathrm{out}}(U)$) iff $u \in U$ and
$v \notin U$ (`main.tex:408`). -/
def arcLeaves {inst : SteinerInstance V} (U : Finset V) (a : Arc inst) : Prop :=
  a.src ∈ U ∧ a.dst ∉ U

theorem arcLeaves_iff {inst : SteinerInstance V} (U : Finset V) (a : Arc inst) :
    arcLeaves U a ↔ a.src ∈ U ∧ a.dst ∉ U := by rfl

instance instDecidableArcLeaves {inst : SteinerInstance V} (U : Finset V) (a : Arc inst) :
    Decidable (arcLeaves U a) :=
  inferInstanceAs (Decidable (a.src ∈ U ∧ a.dst ∉ U))

/-- Objective value $\sum_{a \in A} c_a x_a$ of the bidirected cut LP `(B)`. -/
noncomputable def bidirObj (inst : SteinerInstance V) (x : Arc inst → ℝ) : ℝ :=
  let _ : Fintype (Arc inst) := Fintype.ofFinite _
  ∑ a : Arc inst, inst.cost s(a.src, a.dst) * x a

theorem bidirObj_eq_sum (inst : SteinerInstance V) [Fintype (Arc inst)] (x : Arc inst → ℝ) :
    bidirObj inst x = ∑ a : Arc inst, inst.cost s(a.src, a.dst) * x a := by
  unfold bidirObj
  congr!

/-- Feasibility for the bidirected cut LP `(B)` (`eq:LP-B`, `main.tex:415-418`). -/
def IsFeasibleB (inst : SteinerInstance V) (x : Arc inst → ℝ) : Prop :=
  let _ : Fintype (Arc inst) := Fintype.ofFinite _
  (∀ a, 0 ≤ x a) ∧
    ∀ U : ValidVertSubset inst, (1 : ℝ) ≤ ∑ a ∈ Finset.univ.filter (arcLeaves U.1), x a

theorem isFeasibleB_iff (inst : SteinerInstance V) [Fintype (Arc inst)] {x : Arc inst → ℝ} :
    IsFeasibleB inst x ↔
      (∀ a, 0 ≤ x a) ∧
        ∀ U : ValidVertSubset inst, (1 : ℝ) ≤ ∑ a ∈ Finset.univ.filter (arcLeaves U.1), x a := by
  unfold IsFeasibleB
  congr!

/-- Feasibility for the bidirected cut dual LP `(B_D)` (`eq:LP-BD`, `main.tex:422-425`). -/
def IsFeasibleBD (inst : SteinerInstance V) (z : ValidVertSubset inst → ℝ) : Prop :=
  (∀ U, 0 ≤ z U) ∧
    ∀ a : Arc inst,
      ∑ U ∈ Finset.univ.filter (fun U : ValidVertSubset inst => arcLeaves U.1 a), z U ≤
        inst.cost s(a.src, a.dst)

theorem isFeasibleBD_iff (inst : SteinerInstance V) {z : ValidVertSubset inst → ℝ} :
    IsFeasibleBD inst z ↔
      (∀ U, 0 ≤ z U) ∧
        ∀ a : Arc inst,
          ∑ U ∈ Finset.univ.filter (fun U : ValidVertSubset inst => arcLeaves U.1 a), z U ≤
            inst.cost s(a.src, a.dst) := by rfl

/-- Objective value of a dual solution to `(B_D)`. -/
def objBD {inst : SteinerInstance V} (z : ValidVertSubset inst → ℝ) : ℝ :=
  ∑ U : ValidVertSubset inst, z U

theorem objBD_eq_sum {inst : SteinerInstance V} (z : ValidVertSubset inst → ℝ) :
    objBD z = ∑ U : ValidVertSubset inst, z U := by rfl

/-- Optimal value $\mathrm{OPT}(\mathcal{B})$. -/
noncomputable def optB (inst : SteinerInstance V) : ℝ :=
  sInf (bidirObj inst '' {x | IsFeasibleB inst x})

theorem optB_eq_sInf (inst : SteinerInstance V) :
    optB inst = sInf (bidirObj inst '' {x | IsFeasibleB inst x}) := by rfl

/-- Optimal value $\mathrm{OPT}(\mathcal{B}_D)$. -/
noncomputable def optBD (inst : SteinerInstance V) : ℝ :=
  sSup (objBD '' {z | IsFeasibleBD inst z})

theorem optBD_eq_sSup (inst : SteinerInstance V) :
    optBD inst = sSup (objBD '' {z | IsFeasibleBD inst z}) := by rfl

/-- Strong LP duality and optimum attainment for `(B)` and `(B_D)`. -/
theorem strongDuality_B (inst : SteinerInstance V) (hB : ∃ x, IsFeasibleB inst x) :
    (∃ x, IsFeasibleB inst x ∧ bidirObj inst x = optB inst) ∧
    (∃ z, IsFeasibleBD inst z ∧ objBD z = optBD inst) ∧
    optBD inst = optB inst := by
  classical
  let _ : Fintype (Arc inst) := Fintype.ofFinite _
  let A : Matrix (Arc inst) (ValidVertSubset inst) ℝ :=
    Matrix.of fun a U => if arcLeaves U.1 a then 1 else 0
  let b : Arc inst → ℝ := fun a => inst.cost s(a.src, a.dst)
  let c : ValidVertSubset inst → ℝ := fun _ => 1
  have hDual : ∃ z : ValidVertSubset inst → ℝ, 0 ≤ z ∧ A *ᵥ z ≤ b := by
    refine ⟨0, le_rfl, fun a => ?_⟩
    simp only [Matrix.mulVec_zero, Pi.zero_apply, b]
    exact inst.cost_nonneg _
  have hPrimal : ∃ x : Arc inst → ℝ, 0 ≤ x ∧ c ≤ x ᵥ* A := by
    obtain ⟨x, hx0, hx⟩ := hB
    refine ⟨x, hx0, fun U => ?_⟩
    simpa [A, c, Matrix.vecMul, dotProduct, Finset.sum_filter] using hx U
  obtain ⟨v, hMax, hMin⟩ :=
    Matrix.exists_isGreatest_isLeast_dotProduct_of_nonneg A b c hDual hPrimal
  have hsetP : (bidirObj inst '' {x | IsFeasibleB inst x}) =
      ((· ⬝ᵥ b) '' {x | 0 ≤ x ∧ c ≤ x ᵥ* A}) := by
    ext t
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, ⟨hx0, hx⟩, rfl⟩
      refine ⟨x, ⟨hx0, fun U => ?_⟩, ?_⟩
      · simpa [A, c, Matrix.vecMul, dotProduct, Finset.sum_filter] using hx U
      · simp [dotProduct, bidirObj, b, mul_comm]
    · rintro ⟨x, ⟨hx0, hx⟩, rfl⟩
      refine ⟨x, ⟨hx0, fun U => ?_⟩, ?_⟩
      · simpa [A, c, Matrix.vecMul, dotProduct, Finset.sum_filter] using hx U
      · simp [dotProduct, bidirObj, b, mul_comm]
  have hsetD : (objBD '' {z | IsFeasibleBD inst z}) =
      ((c ⬝ᵥ ·) '' {z | 0 ≤ z ∧ A *ᵥ z ≤ b}) := by
    ext t
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, ⟨hz0, hz⟩, rfl⟩
      refine ⟨z, ⟨hz0, fun a => ?_⟩, ?_⟩
      · simpa [A, b, Matrix.mulVec, dotProduct, Finset.sum_filter] using hz a
      · simp [dotProduct, objBD, c]
    · rintro ⟨z, ⟨hz0, hz⟩, rfl⟩
      refine ⟨z, ⟨hz0, fun a => ?_⟩, ?_⟩
      · simpa [A, b, Matrix.mulVec, dotProduct, Finset.sum_filter] using hz a
      · simp [dotProduct, objBD, c]
  have hvP : optB inst = v := by rw [optB, hsetP]; exact hMin.csInf_eq
  have hvD : optBD inst = v := by rw [optBD, hsetD]; exact hMax.csSup_eq
  obtain ⟨x, hx, hxv⟩ := hMin.1
  obtain ⟨z, hz, hzv⟩ := hMax.1
  refine ⟨⟨x, ⟨hx.1, fun U => by
      simpa [A, c, Matrix.vecMul, dotProduct, Finset.sum_filter] using hx.2 U⟩, ?_⟩,
    ⟨z, ⟨hz.1, fun a => by
      simpa [A, b, Matrix.mulVec, dotProduct, Finset.sum_filter] using hz.2 a⟩, ?_⟩,
    hvD.trans hvP.symm⟩
  · rw [hvP, ← hxv]; simp [dotProduct, bidirObj, b, mul_comm]
  · rw [hvD, ← hzv]; simp [dotProduct, objBD, c]

theorem optB_le_of_feasible (inst : SteinerInstance V) {x : Arc inst → ℝ}
    (hx : IsFeasibleB inst x) : optB inst ≤ bidirObj inst x := by
  let _ : Fintype (Arc inst) := Fintype.ofFinite _
  refine csInf_le ?_ ⟨x, hx, rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨x', hx', rfl⟩
  exact Finset.sum_nonneg fun a _ => mul_nonneg (inst.cost_nonneg _) (hx'.1 a)

theorem objBD_le_optB (inst : SteinerInstance V) (hB : ∃ x, IsFeasibleB inst x)
    {z : ValidVertSubset inst → ℝ} (hz : IsFeasibleBD inst z) :
    objBD z ≤ optB inst := by
  let _ : Fintype (Arc inst) := Fintype.ofFinite _
  obtain ⟨_, _, heq⟩ := strongDuality_B inst hB
  rw [← heq, optBD]
  refine le_csSup ?_ ⟨z, hz, rfl⟩
  obtain ⟨x₀, hx₀⟩ := hB
  refine ⟨bidirObj inst x₀, ?_⟩
  rintro _ ⟨z', hz', rfl⟩
  calc objBD z'
      = ∑ U : ValidVertSubset inst, z' U * 1 := by simp [objBD]
    _ ≤ ∑ U : ValidVertSubset inst,
          z' U * ∑ a ∈ Finset.univ.filter (arcLeaves U.1), x₀ a :=
        Finset.sum_le_sum fun U _ => mul_le_mul_of_nonneg_left (hx₀.2 U) (hz'.1 U)
    _ = ∑ U : ValidVertSubset inst,
          ∑ a : Arc inst, if arcLeaves U.1 a then z' U * x₀ a else 0 := by
        refine Finset.sum_congr rfl fun U _ => ?_
        rw [Finset.mul_sum, Finset.sum_filter]
    _ = ∑ a : Arc inst,
          (∑ U ∈ Finset.univ.filter (fun U : ValidVertSubset inst => arcLeaves U.1 a), z' U) *
            x₀ a := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul, Finset.sum_filter]
    _ ≤ ∑ a : Arc inst, inst.cost s(a.src, a.dst) * x₀ a :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hz'.2 a) (hx₀.1 a)

/-- Optimal value of `(P)` on a Steiner tree instance. -/
noncomputable def SteinerInstance.optP (inst : SteinerInstance V) : ℝ :=
  Papers.arxiv_0910_0281.optP inst.hyperedges inst.fullCompCost

theorem SteinerInstance.optP_eq (inst : SteinerInstance V) :
    inst.optP = Papers.arxiv_0910_0281.optP inst.hyperedges inst.fullCompCost := by rfl

/-- Optimal value of `(P_D)` on a Steiner tree instance. -/
noncomputable def SteinerInstance.optPD (inst : SteinerInstance V) : ℝ :=
  Papers.arxiv_0910_0281.optPD inst.hyperedges inst.fullCompCost

theorem SteinerInstance.optPD_eq (inst : SteinerInstance V) :
    inst.optPD = Papers.arxiv_0910_0281.optPD inst.hyperedges inst.fullCompCost := by rfl

/-- Optimal value of `(P')` on a Steiner tree instance. -/
noncomputable def SteinerInstance.optP' (inst : SteinerInstance V) : ℝ :=
  Papers.arxiv_0910_0281.optP' inst.hyperedges inst.fullCompCost

theorem SteinerInstance.optP'_eq (inst : SteinerInstance V) :
    inst.optP' = Papers.arxiv_0910_0281.optP' inst.hyperedges inst.fullCompCost := by rfl

/-- Optimal value of `(S)` on a Steiner tree instance. -/
noncomputable def SteinerInstance.optS (inst : SteinerInstance V) : ℝ :=
  Papers.arxiv_0910_0281.optS inst.hyperedges inst.fullCompCost

theorem SteinerInstance.optS_eq (inst : SteinerInstance V) :
    inst.optS = Papers.arxiv_0910_0281.optS inst.hyperedges inst.fullCompCost := by rfl

/-- Optimal value of `(D)` on a Steiner tree instance. -/
noncomputable def SteinerInstance.optD (inst : SteinerInstance V) : ℝ :=
  Papers.arxiv_0910_0281.optD inst.rootTerm inst.hyperedges inst.fullCompCost

theorem SteinerInstance.optD_eq (inst : SteinerInstance V) :
    inst.optD =
      Papers.arxiv_0910_0281.optD inst.rootTerm inst.hyperedges inst.fullCompCost := by rfl

/-- Optimal value of `(D_D)` on a Steiner tree instance. -/
noncomputable def SteinerInstance.optDD (inst : SteinerInstance V) : ℝ :=
  Papers.arxiv_0910_0281.optDD inst.rootTerm inst.hyperedges inst.fullCompCost

theorem SteinerInstance.optDD_eq (inst : SteinerInstance V) :
    inst.optDD =
      Papers.arxiv_0910_0281.optDD inst.rootTerm inst.hyperedges inst.fullCompCost := by rfl

end BidirectedCut

end Papers.arxiv_0910_0281
