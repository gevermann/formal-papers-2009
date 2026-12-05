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
import Papers.arxiv_0910_0281.DirectedEquivalence
import Papers.arxiv_0910_0281.Equivalence
import Papers.arxiv_0910_0281.PartitionUncrossing
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniformly Quasibipartite Instances and the $73/60$ Bound (`theorem:uniformly`)

This module formalizes Section 4.1 (`main.tex:1813-1889`):

1. Genuine Steiner trees (`SteinerTree inst`) and extraction of a Steiner tree from any
   hyper-spanning tree or connected subgraph spanning all terminals.
2. Hyper-acyclicity (`IsHyperCycle`, `IsHyperAcyclic`, `IsHyperSpanningTree`) and the
   Gröpl–Hougardy–Nierhoff–Prömel ratio-greedy algorithm (`ratioGreedy`, `main.tex:1833-1839`).
3. Uniformly quasibipartite instances (`SteinerInstance.IsUniformlyQuasibipartite`) and the
   star-scaling property $C_{K'} \le \frac{|K'|}{|K|} C_K$.
4. The harmonic inequality $(k - 1 + H(k - 1)) / k \le 73/60$ for all $k \ge 2$ (tight at
   $k = 5$).
5. **Theorem `theorem:uniformly`** (`main.tex:1843-1846`): on any uniformly quasibipartite
   instance, `ratioGreedy` produces a Steiner tree of cost at most $\frac{73}{60}
   \mathrm{OPT}(\mathcal{P})$ (and hence at most $\frac{73}{60}\mathrm{OPT}(\mathcal{B})$).

## Main definitions

* `Papers.«arxiv-0910.0281».SteinerInstance.SteinerTree.cost`: edge cost of a Steiner tree.
* `Papers.«arxiv-0910.0281».IsHyperAcyclic`, `Papers.«arxiv-0910.0281».IsHyperSpanningTree`:
  hypergraph acyclicity and hyper-spanning trees (`main.tex:1826-1829`).
* `Papers.«arxiv-0910.0281».ratioGreedy`: Procedure *Ratio-Greedy* (`main.tex:1833-1839`).
* `Papers.«arxiv-0910.0281».harmonicReal`: the harmonic sum $H(n) = \sum_{j=1}^n 1/j$.

## Main results

* `Papers.«arxiv-0910.0281».harmonic_bound_73_60`: $(k - 1 + H(k - 1))/k \le 73/60$ for $k \ge 2$.
* `Papers.«arxiv-0910.0281».ratioGreedy_cost_le`: the hyper-spanning tree returned by `ratioGreedy`
  has total full-component cost at most $\frac{73}{60} \mathrm{OPT}(\mathcal{P})$.
* `Papers.«arxiv-0910.0281».theorem_uniformly`: Theorem `theorem:uniformly` (`main.tex:1843-1846`),
  existence of a `SteinerTree` extracted from `ratioGreedy` of cost $\le \frac{73}{60}
  \mathrm{OPT}(\mathcal{P})$.
* `Papers.«arxiv-0910.0281».theorem_uniformly_bidirected`: corresponding $\frac{73}{60}$ bound
  against the bidirected cut relaxation $\mathrm{OPT}(\mathcal{B})$.
-/

public section

namespace Papers.arxiv_0910_0281

open Finset SimpleGraph

/-! ### Steiner tree cost and extraction from connected subgraphs -/

section SteinerTreeDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Total edge cost of a Steiner tree `T`. -/
noncomputable def SteinerInstance.SteinerTree.cost {inst : SteinerInstance V}
    (T : inst.SteinerTree) : ℝ :=
  inst.subgraphCost T.tree

theorem SteinerInstance.SteinerTree.cost_eq_subgraphCost {inst : SteinerInstance V}
    (T : inst.SteinerTree) : T.cost = inst.subgraphCost T.tree := by rfl

theorem SteinerInstance.SteinerTree.cost_nonneg {inst : SteinerInstance V}
    (T : inst.SteinerTree) : 0 ≤ T.cost :=
  inst.subgraphCost_nonneg T.tree

/-- Helper: any subgraph `H ≤ inst.graph` in which all terminals are reachable from `inst.root`
contains a `inst.SteinerTree` of cost at most `inst.subgraphCost H`. -/
theorem exists_steinerTree_of_subgraph (inst : SteinerInstance V) {H : SimpleGraph V}
    (hH_le : H ≤ inst.graph) (hH_conn : ∀ t ∈ inst.terminals, H.Reachable inst.root t) :
    ∃ T : inst.SteinerTree, T.cost ≤ inst.subgraphCost H := by
  classical
  let W : Finset V := Finset.univ.filter fun v => H.Reachable inst.root v
  have hspans : inst.terminals ⊆ W := fun t ht =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH_conn t ht⟩
  have hrootW : inst.root ∈ W := hspans inst.root_mem
  have : Nonempty (W : Set V) := ⟨⟨inst.root, hrootW⟩⟩
  have hHW_conn : (H.induce (W : Set V)).Connected := by
    refine SimpleGraph.Connected.mk fun u v => ?_
    have hreach_root : ∀ x : (W : Set V),
        (H.induce (W : Set V)).Reachable ⟨inst.root, hrootW⟩ x := by
      intro x
      obtain ⟨p⟩ := (Finset.mem_filter.mp x.2).2
      have hp_mem : ∀ z ∈ p.support, z ∈ (W : Set V) := fun z hz =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p.takeUntil z hz⟩⟩
      exact ⟨p.induce (W : Set V) hp_mem⟩
    exact (hreach_root u).symm.trans (hreach_root v)
  obtain ⟨T_ind, hT_mst⟩ :=
    SimpleGraph.exists_isMST hHW_conn (fun e => inst.cost (Sym2.map Subtype.val e))
  let T_g : SimpleGraph V :=
    { Adj := fun u v => ∃ (hu : u ∈ W) (hv : v ∈ W), T_ind.Adj ⟨u, hu⟩ ⟨v, hv⟩
      symm := ⟨fun _ _ ⟨hu, hv, h⟩ => ⟨hv, hu, T_ind.adj_symm h⟩⟩
      loopless := ⟨fun _ ⟨_, _, h⟩ => T_ind.loopless.irrefl _ h⟩ }
  have hT_le_H : T_g ≤ H := fun _ _ ⟨_, _, hadj⟩ => hT_mst.1.1 hadj
  have hT_ind_eq : T_g.induce (W : Set V) = T_ind := by
    ext u v
    simp only [SimpleGraph.induce_adj, T_g]
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨u.2, v.2, h⟩⟩
  let T : inst.SteinerTree :=
    { verts := W
      tree := T_g
      terminals_subset := hspans
      tree_le := hT_le_H.trans hH_le
      tree_supported := fun _ _ ⟨hu, hv, _⟩ => ⟨hu, hv⟩
      isTree := hT_ind_eq.symm ▸ hT_mst.1.2 }
  refine ⟨T, ?_⟩
  rw [SteinerInstance.SteinerTree.cost_eq_subgraphCost, inst.subgraphCost_eq_sum,
    inst.subgraphCost_eq_sum]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ => inst.cost_nonneg e)
  intro e he
  rw [SimpleGraph.mem_edgeFinset] at he ⊢
  exact SimpleGraph.edgeSet_mono hT_le_H he

end SteinerTreeDefs

/-! ### Hyper-acyclicity, induced partitions, and hyper-spanning trees -/

section HyperAcyclic

variable {R : Type*}

/-- The terminal partition induced by a collection `ℒ` of hyperedges (`main.tex:1852`). -/
def inducedPartition (ℒ : Finset (Finset R)) : Setoid R :=
  ℒ.sup cliqueSetoid

theorem inducedPartition_empty : inducedPartition (∅ : Finset (Finset R)) = ⊥ :=
  Finset.sup_empty

theorem inducedPartition_insert [DecidableEq R] (L : Finset R) (ℒ : Finset (Finset R)) :
    inducedPartition (insert L ℒ) = mergePartition (inducedPartition ℒ) L := by
  rw [inducedPartition, Finset.sup_insert, mergePartition_eq_sup, sup_comm]
  rfl

theorem inducedPartition_mono {ℒ₁ ℒ₂ : Finset (Finset R)} (h : ℒ₁ ⊆ ℒ₂) :
    inducedPartition ℒ₁ ≤ inducedPartition ℒ₂ :=
  Finset.sup_mono h

/-- Explicit graph characterization of `(inducedPartition ℒ).r`: reachability by hopping across
hyperedges of `ℒ`. -/
theorem inducedPartition_rel_iff (ℒ : Finset (Finset R)) (u v : R) :
    (inducedPartition ℒ).r u v ↔
      Relation.EqvGen (fun x y => ∃ K ∈ ℒ, x ∈ K ∧ y ∈ K) u v := by
  let S_eqv : Setoid R := ⟨Relation.EqvGen (fun x y => ∃ K ∈ ℒ, x ∈ K ∧ y ∈ K),
    Relation.EqvGen.is_equivalence _⟩
  have hle : inducedPartition ℒ ≤ S_eqv := by
    rw [inducedPartition, Finset.sup_le_iff]
    intro K hK x y hxy
    rcases (cliqueSetoid_rel_iff K x y).mp hxy with rfl | ⟨hx, hy⟩
    · exact Relation.EqvGen.refl x
    · exact Relation.EqvGen.rel x y ⟨K, hK, hx, hy⟩
  have hge : S_eqv ≤ inducedPartition ℒ := by
    intro x y hxy
    induction hxy with
    | rel a b hab =>
      obtain ⟨K, hK, ha, hb⟩ := hab
      have hK_le : cliqueSetoid K ≤ inducedPartition ℒ := Finset.le_sup hK
      exact hK_le ((cliqueSetoid_rel_iff K a b).mpr (Or.inr ⟨ha, hb⟩))
    | refl a => exact (inducedPartition ℒ).refl a
    | symm _ _ _ ih => exact (inducedPartition ℒ).symm ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact (inducedPartition ℒ).trans ih₁ ih₂
  exact ⟨fun h => hle h, fun h => hge h⟩

/-- A *hypercycle* in `ℒ` (`main.tex:1827-1829`): a list of $t > 1$ distinct elements
$r_1, \dots, r_t \in R$ and distinct hyperedges $K_1, \dots, K_t \in \mathcal{L}$ such that
$r_i, r_{i+1} \in K_i$ cyclically. -/
def IsHyperCycle (ℒ : Finset (Finset R)) : Prop :=
  ∃ (t : ℕ) (ht : 1 < t) (r : Fin t → R) (K : Fin t → Finset R),
    Function.Injective r ∧ Function.Injective K ∧
    (∀ i, K i ∈ ℒ) ∧
    ∀ i : Fin t, r i ∈ K i ∧ r ⟨(i.1 + 1) % t, Nat.mod_lt _ (by omega)⟩ ∈ K i

/-- A collection `ℒ` of hyperedges is *acyclic* if it contains no hypercycle
(`main.tex:1826-1829`). -/
def IsHyperAcyclic (ℒ : Finset (Finset R)) : Prop :=
  ¬IsHyperCycle ℒ

/-- A collection `ℒ` is a *hyper-spanning tree* if it is acyclic and connects all of `R`
(`main.tex:1838`). -/
def IsHyperSpanningTree (ℒ : Finset (Finset R)) : Prop :=
  IsHyperAcyclic ℒ ∧ inducedPartition ℒ = ⊤

theorem isHyperAcyclic_empty : IsHyperAcyclic (∅ : Finset (Finset R)) := by
  rintro ⟨t, ht, _, K, _, _, hK, _⟩
  exact Finset.notMem_empty _ (hK ⟨0, by omega⟩)

/-- For a nonempty set `L`, `rankContrib π L = L.card - 1` iff all elements of `L` lie in distinct
parts of `π`. -/
theorem rankContrib_eq_card_sub_one_iff (π : Setoid R) {L : Finset R} (hL : L.Nonempty) :
    rankContrib π L = L.card - 1 ↔ ∀ u ∈ L, ∀ v ∈ L, π.r u v → u = v := by
  classical
  have h1 : 1 ≤ L.card := Finset.one_le_card.mpr hL
  have h2 : 1 ≤ (L.image (Quotient.mk π)).card := by
    rw [← touchedParts_eq_image]
    exact Finset.one_le_card.mpr (touchedParts_nonempty hL)
  rw [rankContrib_eq_card_touchedParts_sub_one, touchedParts_eq_image]
  have heq : ((L.image (Quotient.mk π)).card - 1 = L.card - 1) ↔
      (L.image (Quotient.mk π)).card = L.card := by omega
  rw [heq, Finset.card_image_iff]
  constructor
  · intro hinj u hu v hv huv
    exact hinj hu hv (Quotient.sound huv)
  · intro h u hu v hv hq
    exact h u hu v hv (Quotient.exact hq)

/-- Exact rank drop when merging a hyperedge `L` whose terminals lie in distinct parts of `π`. -/
theorem rank_mergePartition_of_distinct [Finite R] (π : Setoid R) {L : Finset R}
    (hrc : rankContrib π L = L.card - 1) :
    rank (mergePartition π L) + (L.card - 1) = rank π := by
  rw [← hrc]
  exact rankContrib_eq_rank_sub_merge π L

/-- Adding a new hyperedge `L ∉ ℒ` of size `≥ 2` to an acyclic collection `ℒ` preserves
acyclicity if and only if `rankContrib (inducedPartition ℒ) L = L.card - 1`. -/
theorem isHyperAcyclic_insert_iff [DecidableEq R] {ℒ : Finset (Finset R)} (hℒ : IsHyperAcyclic ℒ)
    {L : Finset R} (hL_not : L ∉ ℒ) (hL_card : 2 ≤ L.card) :
    IsHyperAcyclic (insert L ℒ) ↔ rankContrib (inducedPartition ℒ) L = L.card - 1 := by
  have hL_ne : L.Nonempty := Finset.card_pos.mp (by omega)
  rw [rankContrib_eq_card_sub_one_iff (inducedPartition ℒ) hL_ne]
  constructor
  · intro hacyc u hu v hv huv
    by_contra hne
    -- Build a shortest hyperpath in `ℒ` from `u` to `v`.
    have hreach : ∃ (m : ℕ), 1 ≤ m ∧
        ∃ (p : Fin (m + 1) → R) (E : Fin m → Finset R),
          p ⟨0, by omega⟩ = u ∧ p ⟨m, by omega⟩ = v ∧
          (∀ i : Fin m, E i ∈ ℒ ∧ p ⟨i.1, by omega⟩ ∈ E i ∧ p ⟨i.1 + 1, by omega⟩ ∈ E i) := by
      have heqv := (inducedPartition_rel_iff ℒ u v).mp huv
      -- Induct on `EqvGen`, tracking arbitrary (possibly 0-length) hyperpaths.
      have hgen : ∀ a b, Relation.EqvGen (fun x y => ∃ K ∈ ℒ, x ∈ K ∧ y ∈ K) a b →
          ∃ (m : ℕ) (p : Fin (m + 1) → R) (E : Fin m → Finset R),
            p ⟨0, by omega⟩ = a ∧ p ⟨m, by omega⟩ = b ∧
            (∀ i : Fin m, E i ∈ ℒ ∧ p ⟨i.1, by omega⟩ ∈ E i ∧ p ⟨i.1 + 1, by omega⟩ ∈ E i) := by
        intro a b h
        induction h with
        | rel x y hxy =>
          obtain ⟨K, hK, hx, hy⟩ := hxy
          refine ⟨1, fun j : Fin 2 => if j.1 = 0 then x else y, fun _ => K, rfl, rfl, fun i => ?_⟩
          fin_cases i; exact ⟨hK, hx, hy⟩
        | refl x => exact ⟨0, fun _ => x, fun i => i.elim0, rfl, rfl, fun i => i.elim0⟩
        | symm x y _ ih =>
          obtain ⟨m, p, E, hp0, hpm, hE⟩ := ih
          refine ⟨m, fun j => p ⟨m - j.1, by omega⟩, fun i => E ⟨m - 1 - i.1, by omega⟩,
            by simpa using hpm, by simpa using hp0, fun i => ?_⟩
          have hi := hE ⟨m - 1 - i.1, by omega⟩
          refine ⟨hi.1, ?_, ?_⟩
          · convert hi.2.2 using 2; ext; dsimp only; omega
          · convert hi.2.1 using 2; ext; dsimp only; omega
        | trans x y z _ _ ih₁ ih₂ =>
          obtain ⟨m₁, p₁, E₁, hp₁0, hp₁m, hE₁⟩ := ih₁
          obtain ⟨m₂, p₂, E₂, hp₂0, hp₂m, hE₂⟩ := ih₂
          refine ⟨m₁ + m₂,
            fun j => if h : j.1 ≤ m₁ then p₁ ⟨j.1, by omega⟩ else p₂ ⟨j.1 - m₁, by omega⟩,
            fun i => if h : i.1 < m₁ then E₁ ⟨i.1, h⟩ else E₂ ⟨i.1 - m₁, by omega⟩,
            by simpa using hp₁0, ?_, fun i => ?_⟩
          · by_cases hm₂ : m₂ = 0
            · subst hm₂
              simp only [Nat.add_zero, le_refl, ↓reduceDIte]
              exact hp₁m.trans (hp₂0.symm.trans hp₂m)
            · have hnot : ¬(m₁ + m₂ ≤ m₁) := by omega
              simp only [hnot, ↓reduceDIte]
              convert hp₂m using 2; ext; dsimp only; omega
          · by_cases hi : i.1 < m₁
            · have hi1 : i.1 ≤ m₁ := by omega
              have hi2 : i.1 + 1 ≤ m₁ := by omega
              simp only [hi, hi1, hi2, ↓reduceDIte]
              exact hE₁ ⟨i.1, hi⟩
            · have hge : m₁ ≤ i.1 := by omega
              have hnot2 : ¬(i.1 + 1 ≤ m₁) := by omega
              simp only [hi, hnot2, ↓reduceDIte]
              have hstep := hE₂ ⟨i.1 - m₁, by omega⟩
              refine ⟨hstep.1, ?_, ?_⟩
              · by_cases heq : i.1 = m₁
                · have hle : i.1 ≤ m₁ := by omega
                  simp only [hle, ↓reduceDIte]
                  have : p₁ ⟨i.1, by omega⟩ = p₂ ⟨0, by omega⟩ := by
                    calc p₁ ⟨i.1, by omega⟩ = p₁ ⟨m₁, by omega⟩ := by congr 1; ext; exact heq
                      _ = y := hp₁m
                      _ = p₂ ⟨0, by omega⟩ := hp₂0.symm
                  rw [this]
                  convert hstep.2.1 using 2; ext; dsimp only; omega
                · have hnot1 : ¬(i.1 ≤ m₁) := by omega
                  simp only [hnot1, ↓reduceDIte]
                  exact hstep.2.1
              · convert hstep.2.2 using 2; ext; dsimp only; omega
      obtain ⟨m, p, E, hp0, hpm, hE⟩ := hgen u v heqv
      have hm1 : 1 ≤ m := by
        by_contra h0; have hm0 : m = 0 := by omega
        subst hm0; exact hne (hp0.symm.trans hpm)
      exact ⟨m, hm1, p, E, hp0, hpm, hE⟩
    -- Choose minimum-length hyperpath `(m, p, E)`.
    classical
    let P (m : ℕ) : Prop := 1 ≤ m ∧ ∃ (p : Fin (m + 1) → R) (E : Fin m → Finset R),
      p ⟨0, by omega⟩ = u ∧ p ⟨m, by omega⟩ = v ∧
      (∀ i : Fin m, E i ∈ ℒ ∧ p ⟨i.1, by omega⟩ ∈ E i ∧ p ⟨i.1 + 1, by omega⟩ ∈ E i)
    let m := Nat.find hreach
    obtain ⟨hm1, p, E, hp0, hpm, hE⟩ := Nat.find_spec hreach
    have hm_min : ∀ m' < m, ¬P m' := fun m' hlt => Nat.find_min hreach hlt
    have hp_inj : Function.Injective p := by
      intro a b hab
      by_contra hne_ab
      wlog hlt : a.1 < b.1 generalizing a b
      · exact this hab.symm (Ne.symm hne_ab) (by omega)
      -- Shortcut `[0..a] ++ [b..m]` has length `m - (b - a) < m`.
      let d := b.1 - a.1
      let m' := m - d
      have hm'_lt : m' < m := by omega
      have hm'_pos : 1 ≤ m' := by
        by_contra h0
        have ha0 : a.1 = 0 := by omega
        have hbm : b.1 = m := by omega
        have ha_eq : p a = u := by rw [← hp0]; congr 1; ext; exact ha0
        have hb_eq : p b = v := by rw [← hpm]; congr 1; ext; exact hbm
        exact hne (ha_eq.symm.trans (hab.trans hb_eq))
      apply hm_min m' hm'_lt
      refine ⟨hm'_pos,
        fun j => if h : j.1 ≤ a.1 then p ⟨j.1, by omega⟩ else p ⟨j.1 + d, by omega⟩,
        fun i => if h : i.1 < a.1 then E ⟨i.1, by omega⟩ else E ⟨i.1 + d, by omega⟩,
        by simpa using hp0, ?_, fun i => ?_⟩
      · by_cases hle : m' ≤ a.1
        · have ha_eq : m' = a.1 := by omega
          have hbm : b.1 = m := by omega
          simp only [hle, ↓reduceDIte]
          calc p ⟨m', by omega⟩ = p a := by congr 1; ext; exact ha_eq
            _ = p b := hab
            _ = p ⟨m, by omega⟩ := by congr 1; ext; exact hbm
            _ = v := hpm
        · simp only [hle, ↓reduceDIte]
          convert hpm using 2; ext; dsimp only [m', d]; omega
      · by_cases hi : i.1 < a.1
        · have h1 : i.1 ≤ a.1 := by omega
          have h2 : i.1 + 1 ≤ a.1 := by omega
          simp only [hi, h1, h2, ↓reduceDIte]
          exact hE ⟨i.1, by omega⟩
        · have h2 : ¬(i.1 + 1 ≤ a.1) := by omega
          simp only [hi, h2, ↓reduceDIte]
          have hstep := hE ⟨i.1 + d, by omega⟩
          refine ⟨hstep.1, ?_, ?_⟩
          · by_cases heq : i.1 = a.1
            · have h1 : i.1 ≤ a.1 := by omega
              simp only [h1, ↓reduceDIte]
              have hpa : p ⟨i.1, by omega⟩ = p ⟨i.1 + d, by omega⟩ := by
                calc p ⟨i.1, by omega⟩ = p a := by congr 1; ext; exact heq
                  _ = p b := hab
                  _ = p ⟨i.1 + d, by omega⟩ := by congr 1; ext; dsimp only [d]; omega
              rw [hpa]; exact hstep.2.1
            · have h1 : ¬(i.1 ≤ a.1) := by omega
              simp only [h1, ↓reduceDIte]; exact hstep.2.1
          · convert hstep.2.2 using 2; ext; dsimp only; omega
    have hE_inj : Function.Injective E := by
      intro a b hab
      by_contra hne_ab
      wlog hlt : a.1 < b.1 generalizing a b
      · exact this hab.symm (Ne.symm hne_ab) (by omega)
      -- Shortcut `E a = E b`: use `E a` once to go from `p a` directly to `p (b + 1)`.
      let d := b.1 - a.1
      let m' := m - d
      have hm'_lt : m' < m := by omega
      have hm'_pos : 1 ≤ m' := by omega
      apply hm_min m' hm'_lt
      refine ⟨hm'_pos,
        fun j => if h : j.1 ≤ a.1 then p ⟨j.1, by omega⟩ else p ⟨j.1 + d, by omega⟩,
        fun i => if h : i.1 ≤ a.1 then E ⟨i.1, by omega⟩ else E ⟨i.1 + d, by omega⟩,
        by simpa using hp0, ?_, fun i => ?_⟩
      · have hnot : ¬(m' ≤ a.1) := by omega
        simp only [hnot, ↓reduceDIte]
        convert hpm using 2; ext; dsimp only [m', d]; omega
      · by_cases hi_lt : i.1 < a.1
        · have h1 : i.1 ≤ a.1 := by omega
          have h2 : i.1 + 1 ≤ a.1 := by omega
          simp only [h1, h2, ↓reduceDIte]
          exact hE ⟨i.1, by omega⟩
        · by_cases hi_eq : i.1 = a.1
          · have h1 : i.1 ≤ a.1 := by omega
            have h2 : ¬(i.1 + 1 ≤ a.1) := by omega
            simp only [h1, h2, ↓reduceDIte]
            have hEa := hE a
            have hEb := hE b
            have heq_i : (⟨i.1, by omega⟩ : Fin m) = a := Fin.ext hi_eq
            rw [heq_i]
            refine ⟨hEa.1, ?_, ?_⟩
            · convert hEa.2.1 using 2; ext; exact hi_eq
            · rw [hab]; convert hEb.2.2 using 2; ext; dsimp only [d]; omega
          · have h1 : ¬(i.1 ≤ a.1) := by omega
            have h2 : ¬(i.1 + 1 ≤ a.1) := by omega
            simp only [h1, h2, ↓reduceDIte]
            have hstep := hE ⟨i.1 + d, by omega⟩
            refine ⟨hstep.1, hstep.2.1, ?_⟩
            convert hstep.2.2 using 2; ext; dsimp only; omega
    -- Close the hyperpath with `L` to form a hypercycle of length `m + 1 > 1` in `insert L ℒ`!
    apply hacyc
    refine ⟨m + 1, by omega, p,
      fun i : Fin (m + 1) => if h : i.1 < m then E ⟨i.1, h⟩ else L, hp_inj, ?_, ?_, ?_⟩
    · intro i j hij
      by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
      · simp only [hi, hj, ↓reduceDIte] at hij
        have hEq := hE_inj hij
        exact Fin.ext (by simpa using congrArg Fin.val hEq)
      · simp only [hi, hj, ↓reduceDIte] at hij
        exact absurd (hij ▸ (hE ⟨i.1, hi⟩).1) hL_not
      · simp only [hi, hj, ↓reduceDIte] at hij
        exact absurd (hij.symm ▸ (hE ⟨j.1, hj⟩).1) hL_not
      · exact Fin.ext (by omega)
    · intro i
      by_cases hi : i.1 < m
      · simp only [hi, ↓reduceDIte]; exact Finset.mem_insert_of_mem (hE ⟨i.1, hi⟩).1
      · simp only [hi, ↓reduceDIte]; exact Finset.mem_insert_self _ _
    · intro i
      by_cases hi : i.1 < m
      · simp only [hi, ↓reduceDIte]
        have hmod : (i.1 + 1) % (m + 1) = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
        have hstep := hE ⟨i.1, hi⟩
        exact ⟨hstep.2.1, by convert hstep.2.2 using 2; ext; exact hmod⟩
      · simp only [hi, ↓reduceDIte]
        have him : i.1 = m := by omega
        have hmod : (i.1 + 1) % (m + 1) = 0 := by rw [him, Nat.mod_self]
        have hpi : p i = v := by
          have : i = ⟨m, by omega⟩ := Fin.ext him
          rw [this, hpm]
        have hp0' : p ⟨(i.1 + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ = u := by
          have : (⟨(i.1 + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) =
              ⟨0, by omega⟩ := Fin.ext hmod
          rw [this, hp0]
        exact ⟨hpi.symm ▸ hv, hp0'.symm ▸ hu⟩
  · intro hinj ⟨t, ht, r, K, hr_inj, hK_inj, hK_mem, hcyc⟩
    by_cases husesL : ∃ i₀ : Fin t, K i₀ = L
    · obtain ⟨i₀, hi₀⟩ := husesL
      -- Walking `t - 1` steps around the cycle from `(i₀ + 1) % t` back to `i₀` stays in `ℒ`.
      have hwalk : ∀ d : ℕ, d < t →
          (inducedPartition ℒ).r
            (r ⟨(i₀.1 + 1) % t, Nat.mod_lt _ (by omega)⟩)
            (r ⟨(i₀.1 + 1 + d) % t, Nat.mod_lt _ (by omega)⟩) := by
        intro d hd
        induction d with
        | zero => simp
        | succ k ih =>
          have ih' := ih (by omega)
          let idx : Fin t := ⟨(i₀.1 + 1 + k) % t, Nat.mod_lt _ (by omega)⟩
          have hne_i₀ : idx ≠ i₀ := by
            intro hEq
            have hv : (i₀.1 + 1 + k) % t = i₀.1 := congrArg Fin.val hEq
            by_cases hlt : i₀.1 + 1 + k < t
            · rw [Nat.mod_eq_of_lt hlt] at hv; omega
            · have hsub : i₀.1 + 1 + k - t < t := by omega
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub] at hv
              omega
          have hK_ℒ : K idx ∈ ℒ := by
            rcases Finset.mem_insert.mp (hK_mem idx) with hEq | hmem
            · exact absurd (hK_inj (hEq.trans hi₀.symm)) hne_i₀
            · exact hmem
          have hstep : (inducedPartition ℒ).r (r idx)
              (r ⟨(idx.1 + 1) % t, Nat.mod_lt _ (by omega)⟩) :=
            (inducedPartition_rel_iff ℒ _ _).mpr
              (Relation.EqvGen.rel _ _ ⟨K idx, hK_ℒ, (hcyc idx).1, (hcyc idx).2⟩)
          have hidx_next : (idx.1 + 1) % t = (i₀.1 + 1 + (k + 1)) % t := by
            dsimp only [idx]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
          refine (inducedPartition ℒ).trans ih' ?_
          convert hstep using 2; ext; exact hidx_next.symm
      have hrel := hwalk (t - 1) (by omega)
      have hback : (i₀.1 + 1 + (t - 1)) % t = i₀.1 := by
        have : i₀.1 + 1 + (t - 1) = i₀.1 + t := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i₀.2]
      have hrel' : (inducedPartition ℒ).r
          (r ⟨(i₀.1 + 1) % t, Nat.mod_lt _ (by omega)⟩) (r i₀) := by
        convert hrel using 2; ext; exact hback.symm
      have hmem1 : r ⟨(i₀.1 + 1) % t, Nat.mod_lt _ (by omega)⟩ ∈ L := hi₀ ▸ (hcyc i₀).2
      have hmem2 : r i₀ ∈ L := hi₀ ▸ (hcyc i₀).1
      have heq_r := hr_inj (hinj _ hmem1 _ hmem2 hrel')
      have hv : (i₀.1 + 1) % t = i₀.1 := congrArg Fin.val heq_r
      by_cases hlast : i₀.1 + 1 < t
      · rw [Nat.mod_eq_of_lt hlast] at hv; omega
      · have heq_t : i₀.1 + 1 = t := by omega
        rw [heq_t, Nat.mod_self] at hv; omega
    · push Not at husesL
      exact hℒ ⟨t, ht, r, K, hr_inj, hK_inj, fun i =>
        (Finset.mem_insert.mp (hK_mem i)).resolve_left (husesL i), hcyc⟩

end HyperAcyclic

/-! ### Uniformly quasibipartite instances and the Ratio-Greedy algorithm (`\mss`) -/

section UniformlyQuasibipartite

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every full component `F` of size `≥ 3` in a quasibipartite instance is a star centered at a
unique Steiner vertex `s`. -/
theorem fullComponent_star_of_quasibipartite (inst : SteinerInstance V)
    (hqb : inst.IsQuasibipartite) {K : Finset inst.Terminal} (hK3 : 3 ≤ K.card)
    (F : inst.FullComponent K) :
    ∃ s : V, s ∉ inst.terminals ∧ (∀ t ∈ K, inst.graph.Adj s t.1) ∧
      F.cost = ∑ t ∈ K, inst.cost s(s, t.1) := by
  classical
  have hK_ne : K.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨t₁, ht₁⟩ := hK_ne
  obtain ⟨t₂, ht₂, ht₂ne⟩ : ∃ t₂ ∈ K, t₂ ≠ t₁ := by
    obtain ⟨t₂, ht₂⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem ht₁]; omega : 0 < (K.erase t₁).card)
    exact ⟨t₂, (Finset.mem_erase.mp ht₂).2, (Finset.mem_erase.mp ht₂).1⟩
  have ht₁V : t₁.1 ∈ F.verts :=
    F.liftTermSet_subset_verts ((inst.mem_liftTermSet K t₁.1).mpr ⟨t₁.2, ht₁⟩)
  have ht₂V : t₂.1 ∈ F.verts :=
    F.liftTermSet_subset_verts ((inst.mem_liftTermSet K t₂.1).mpr ⟨t₂.2, ht₂⟩)
  -- Pick the unique neighbor `s` of `t₁` along the path from `t₁` to `t₂` in `F`.
  obtain ⟨p⟩ := F.isTree.connected ⟨t₁.1, ht₁V⟩ ⟨t₂.1, ht₂V⟩
  have hne_end : (⟨t₁.1, ht₁V⟩ : (F.verts : Set V)) ≠ ⟨t₂.1, ht₂V⟩ := fun h =>
    ht₂ne (Subtype.ext (congrArg Subtype.val h).symm)
  obtain ⟨s', hadj_t₁s⟩ : ∃ s' : (F.verts : Set V), F.tree.Adj t₁.1 s'.1 := by
    generalize h1 : (⟨t₁.1, ht₁V⟩ : (F.verts : Set V)) = x₁ at p
    generalize h2 : (⟨t₂.1, ht₂V⟩ : (F.verts : Set V)) = x₂ at p
    cases p with
    | nil => exact absurd (h1.trans h2.symm) hne_end
    | @cons _ s' _ hadj _ =>
      have hx₁ : x₁.1 = t₁.1 := congrArg Subtype.val h1.symm
      exact ⟨s', hx₁ ▸ hadj⟩
  let s : V := s'.1
  have hs_adj : F.tree.Adj t₁.1 s := hadj_t₁s
  have hpath_step : ∀ {a b : (F.verts : Set V)}
      (w : (F.tree.induce (F.verts : Set V)).Walk a b), w.IsPath → a ≠ b →
      ∃ u₁ : (F.verts : Set V), F.tree.Adj a.1 u₁.1 ∧
        (u₁ = b ∨ ∃ u₂ : (F.verts : Set V), F.tree.Adj u₁.1 u₂.1 ∧ u₂ ≠ a) := by
    intro a b w hw hne
    cases w with
    | nil => exact absurd rfl hne
    | @cons _ u₁ _ h1 rest =>
      refine ⟨u₁, h1, ?_⟩
      cases rest with
      | nil => exact Or.inl rfl
      | @cons _ u₂ _ h2 rest' =>
        refine Or.inr ⟨u₂, h2, fun hEq => ?_⟩
        have hnd := hw.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
        exact hnd.1 (Or.inr (hEq ▸ rest'.start_mem_support))
  have hs_not_term : s ∉ inst.terminals := by
    intro hs_term
    have hs_lift : s ∈ inst.liftTermSet K := by
      rw [← F.verts_inter_terminals]
      exact Finset.mem_inter.mpr ⟨s'.2, hs_term⟩
    have h3 : ∃ t₃ ∈ K, t₃ ≠ t₁ ∧ t₃.1 ≠ s := by
      have hlt : ({t₁, ⟨s, hs_term⟩} : Finset inst.Terminal).card < K.card := by
        have : ({t₁, ⟨s, hs_term⟩} : Finset inst.Terminal).card ≤ 2 := Finset.card_le_two
        omega
      obtain ⟨t₃, ht₃K, ht₃not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      refine ⟨t₃, ht₃K, fun h => ht₃not (by simp [h]), fun h =>
        ht₃not (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Subtype.ext h)))⟩
    obtain ⟨t₃, ht₃K, ht₃1, ht₃s⟩ := h3
    have ht₃V : t₃.1 ∈ F.verts :=
      F.liftTermSet_subset_verts ((inst.mem_liftTermSet K t₃.1).mpr ⟨t₃.2, ht₃K⟩)
    obtain ⟨q⟩ := F.isTree.connected ⟨t₁.1, ht₁V⟩ ⟨t₃.1, ht₃V⟩
    have hne13 : (⟨t₁.1, ht₁V⟩ : (F.verts : Set V)) ≠ ⟨t₃.1, ht₃V⟩ := fun h =>
      ht₃1 (Subtype.ext (congrArg Subtype.val h).symm)
    obtain ⟨u₁, h1, hu₁_end | ⟨u₂, h2, hu₂_ne⟩⟩ := hpath_step q.toPath.1 q.toPath.2 hne13
    · have hu₁ : u₁.1 = s :=
        F.terminals_are_leaves (by omega) t₁.1 ((inst.mem_liftTermSet K t₁.1).mpr ⟨t₁.2, ht₁⟩)
          u₁.1 s h1 hs_adj
      exact ht₃s (hu₁.symm.trans (congrArg Subtype.val hu₁_end)).symm
    · have hu₁ : u₁.1 = s :=
        F.terminals_are_leaves (by omega) t₁.1 ((inst.mem_liftTermSet K t₁.1).mpr ⟨t₁.2, ht₁⟩)
          u₁.1 s h1 hs_adj
      have hu₂ : u₂.1 = t₁.1 :=
        F.terminals_are_leaves (by omega) s hs_lift u₂.1 t₁.1 (hu₁ ▸ h2) (F.tree.adj_symm hs_adj)
      exact hu₂_ne (Subtype.ext hu₂)
  have hadj_all : ∀ v ∈ F.verts, v ≠ s → F.tree.Adj s v := by
    intro v hv hvs
    obtain ⟨q⟩ := F.isTree.connected s' ⟨v, hv⟩
    have hne_sv : s' ≠ ⟨v, hv⟩ := fun h => hvs (congrArg Subtype.val h).symm
    obtain ⟨u₁, h1, hu₁_end | ⟨u₂, h2, hu₂_ne⟩⟩ := hpath_step q.toPath.1 q.toPath.2 hne_sv
    · have hv_eq : u₁.1 = v := congrArg Subtype.val hu₁_end
      exact hv_eq ▸ h1
    · exfalso
      have hu₁_term : u₁.1 ∈ inst.terminals :=
        ((inst.isQuasibipartite_iff.mp hqb) s u₁.1 (F.tree_le h1)).resolve_left hs_not_term
      have hu₁_lift : u₁.1 ∈ inst.liftTermSet K := by
        rw [← F.verts_inter_terminals]
        exact Finset.mem_inter.mpr ⟨u₁.2, hu₁_term⟩
      have hu₂_eq : u₂.1 = s :=
        F.terminals_are_leaves (by omega) u₁.1 hu₁_lift u₂.1 s h2 (F.tree.adj_symm h1)
      exact hu₂_ne (Subtype.ext hu₂_eq)
  have hK_adj : ∀ t ∈ K, F.tree.Adj s t.1 := fun t ht =>
    hadj_all t.1 (F.liftTermSet_subset_verts ((inst.mem_liftTermSet K t.1).mpr ⟨t.2, ht⟩))
      (fun h => hs_not_term (h ▸ t.2))
  have hedge_eq : F.tree.edgeFinset = K.image fun t : inst.Terminal => s(s, t.1) := by
    ext e
    rw [SimpleGraph.mem_edgeFinset, Finset.mem_image]
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeSet]
      constructor
      · intro huv
        obtain ⟨huV, hvV⟩ := F.tree_supported u v huv
        by_cases hus : u = s
        · subst hus
          have hv_term : v ∈ inst.terminals :=
            ((inst.isQuasibipartite_iff.mp hqb) s v (F.tree_le huv)).resolve_left hs_not_term
          have hvK : (⟨v, hv_term⟩ : inst.Terminal) ∈ K :=
            ((inst.mem_liftTermSet K v).mp (F.verts_inter_terminals ▸
              Finset.mem_inter.mpr ⟨hvV, hv_term⟩)).2
          exact ⟨⟨v, hv_term⟩, hvK, rfl⟩
        · by_cases hvs : v = s
          · subst hvs
            have hu_term : u ∈ inst.terminals :=
              ((inst.isQuasibipartite_iff.mp hqb) s u
                (F.tree_le (F.tree.adj_symm huv))).resolve_left hs_not_term
            have huK : (⟨u, hu_term⟩ : inst.Terminal) ∈ K :=
              ((inst.mem_liftTermSet K u).mp (F.verts_inter_terminals ▸
                Finset.mem_inter.mpr ⟨huV, hu_term⟩)).2
            exact ⟨⟨u, hu_term⟩, huK, Sym2.eq_swap⟩
          · exfalso
            have hsu := hadj_all u huV hus
            have hu_term : u ∈ inst.terminals :=
              ((inst.isQuasibipartite_iff.mp hqb) s u (F.tree_le hsu)).resolve_left hs_not_term
            have hu_lift : u ∈ inst.liftTermSet K := by
              rw [← F.verts_inter_terminals]; exact Finset.mem_inter.mpr ⟨huV, hu_term⟩
            exact hvs (F.terminals_are_leaves (by omega) u hu_lift v s huv (F.tree.adj_symm hsu))
      · rintro ⟨t, htK, hEq⟩
        rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hK_adj t htK
        · exact F.tree.adj_symm (hK_adj t htK)
  refine ⟨s, hs_not_term, fun t ht => F.tree_le (hK_adj t ht), ?_⟩
  rw [SteinerInstance.FullComponent.cost_eq_subgraphCost, inst.subgraphCost_eq_sum, hedge_eq,
    Finset.sum_image]
  intro t₁ _ t₂ _ hEq
  rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact Subtype.ext h2
  · exact absurd (h1.symm ▸ t₂.2) hs_not_term

/-- Cost scaling on uniformly quasibipartite instances (`main.tex:1910`): for any full component
`K ∈ inst.hyperedges` with `|K| ≥ 3` and any nonempty `K' ⊆ K`, `K' ∈ inst.hyperedges` and
$C_{K'} \le \frac{|K'|}{|K|} C_K$. -/
theorem fullCompCost_sub_le_of_uniformlyQuasibipartite (inst : SteinerInstance V)
    (huqb : inst.IsUniformlyQuasibipartite) {K K' : Finset inst.Terminal}
    (hK : K ∈ inst.hyperedges) (hK3 : 3 ≤ K.card) (hsub : K' ⊆ K) (hK'_ne : K'.Nonempty) :
    K' ∈ inst.hyperedges ∧
      inst.fullCompCost K' ≤ ((K'.card : ℝ) / (K.card : ℝ)) * inst.fullCompCost K := by
  obtain ⟨F, hF_cost, _⟩ := inst.exists_min_fullComponent (SteinerInstance.mem_hyperedges.mp hK).2
  obtain ⟨hqb, hunif⟩ := inst.isUniformlyQuasibipartite_iff.mp huqb
  obtain ⟨s, hs_not, hs_adj, hF_sum⟩ := fullComponent_star_of_quasibipartite inst hqb hK3 F
  let F' : inst.FullComponent K' :=
    inst.starFullComponent s hs_not K' hK'_ne (fun t ht => hs_adj t (hsub ht))
  have hK'_mem : K' ∈ inst.hyperedges := SteinerInstance.mem_hyperedges.mpr ⟨hK'_ne, ⟨F'⟩⟩
  refine ⟨hK'_mem, ?_⟩
  obtain ⟨c, _, hc⟩ := hunif s hs_not
  have hconst : ∀ t ∈ K, inst.cost s(s, t.1) = c := fun t ht => hc t.1 (hs_adj t ht)
  have hF_eq : F.cost = (K.card : ℝ) * c := by
    rw [hF_sum]
    calc ∑ t ∈ K, inst.cost s(s, t.1) = ∑ _t ∈ K, c := Finset.sum_congr rfl hconst
      _ = (K.card : ℝ) * c := by simp
  have hF'_eq : F'.cost = (K'.card : ℝ) * c := by
    dsimp only [F']
    rw [inst.starFullComponent_cost]
    calc ∑ t ∈ K', inst.cost s(s, t.1) = ∑ _t ∈ K', c :=
          Finset.sum_congr rfl fun t ht => hconst t (hsub ht)
      _ = (K'.card : ℝ) * c := by simp
  have hK_pos : (0 : ℝ) < (K.card : ℝ) := by exact_mod_cast (by omega : 0 < K.card)
  calc inst.fullCompCost K' ≤ F'.cost := inst.fullCompCost_le F'
    _ = (K'.card : ℝ) * c := hF'_eq
    _ = ((K'.card : ℝ) / (K.card : ℝ)) * ((K.card : ℝ) * c) := by
        field_simp [ne_of_gt hK_pos]
    _ = ((K'.card : ℝ) / (K.card : ℝ)) * inst.fullCompCost K := by rw [← hF_eq, hF_cost]

/-- Every connected Steiner tree instance with a non-top terminal partition `π` admits a 2-terminal
full component connecting two distinct parts of `π`. -/
private theorem exists_two_term_crossing_hyperedge (inst : SteinerInstance V)
    (π : Setoid inst.Terminal) (hne : π ≠ ⊤) :
    ∃ K ∈ inst.hyperedges, K.card = 2 ∧ rankContrib π K = 1 := by
  classical
  have hnotall : ∃ t : inst.Terminal, ¬π.r inst.rootTerm t := by
    by_contra h; push Not at h; apply hne
    ext a b; simp only [Setoid.top_def]
    exact ⟨fun _ => trivial, fun _ => π.trans (π.symm (h a)) (h b)⟩
  obtain ⟨tStar, htStar⟩ := hnotall
  -- Take a shortest simple path in `inst.graph` between two terminals in different parts of `π`.
  have hex_path : ∃ n : ℕ, ∃ (u v : inst.Terminal) (p : inst.graph.Walk u.1 v.1),
      p.IsPath ∧ ¬π.r u v ∧ p.length = n := by
    obtain ⟨w⟩ := inst.connected inst.rootTerm.1 inst.rootTerm.2 tStar.1 tStar.2
    exact ⟨w.toPath.1.length, inst.rootTerm, tStar, w.toPath.1, w.toPath.2, htStar, rfl⟩
  let n := Nat.find hex_path
  obtain ⟨u, v, p, hp_path, huv_nrel, hp_len⟩ := Nat.find_spec hex_path
  have hn_min : ∀ n' < n, ¬∃ (a b : inst.Terminal) (q : inst.graph.Walk a.1 b.1),
      q.IsPath ∧ ¬π.r a b ∧ q.length = n' := fun n' hlt => Nat.find_min hex_path hlt
  have huv_ne : u ≠ v := fun h => huv_nrel (h ▸ π.refl u)
  -- No internal vertex of `p` is a terminal (otherwise split `p` into two shorter paths!).
  have hno_int_term : ∀ w ∈ p.support, w ∈ inst.terminals → w = u.1 ∨ w = v.1 := by
    intro w hw hwt
    by_contra hne_uv; push Not at hne_uv
    let wt : inst.Terminal := ⟨w, hwt⟩
    let h1 := p.takeUntil w hw
    let h2 := p.dropUntil w hw
    have hsum_len : h1.length + h2.length = p.length := by
      rw [← SimpleGraph.Walk.length_append, p.take_spec hw]
    have h1_pos : 0 < h1.length := by
      by_contra h0; have : h1.length = 0 := by omega
      exact hne_uv.1 (SimpleGraph.Walk.eq_of_length_eq_zero this).symm
    have h2_pos : 0 < h2.length := by
      by_contra h0; have : h2.length = 0 := by omega
      exact hne_uv.2 (SimpleGraph.Walk.eq_of_length_eq_zero this)
    have h1_lt : h1.length < n := by omega
    have h2_lt : h2.length < n := by omega
    have hrel1 : π.r u wt := by
      by_contra hnr
      exact hn_min h1.length h1_lt ⟨u, wt, h1, hp_path.takeUntil hw, hnr, rfl⟩
    have hrel2 : π.r wt v := by
      by_contra hnr
      exact hn_min h2.length h2_lt ⟨wt, v, h2, hp_path.dropUntil hw, hnr, rfl⟩
    exact huv_nrel (π.trans hrel1 hrel2)
  -- Build a `FullComponent {u, v}` from the simple path `p`!
  let verts : Finset V := p.support.toFinset
  let Gp : SimpleGraph V := SimpleGraph.fromEdgeSet (p.edges.toFinset : Set (Sym2 V))
  have hGp_adj : ∀ a b : V, Gp.Adj a b ↔ s(a, b) ∈ p.edges := fun a b => by
    simp only [Gp, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, List.mem_toFinset]
    exact ⟨fun h => h.1, fun h => ⟨h, fun heq => inst.graph.ne_of_adj (p.adj_of_mem_edges h) heq⟩⟩
  have hGp_le : Gp ≤ inst.graph := fun a b h => p.adj_of_mem_edges ((hGp_adj a b).mp h)
  have hGp_supp : ∀ a b, Gp.Adj a b → a ∈ verts ∧ b ∈ verts := fun a b h => by
    have he := (hGp_adj a b).mp h
    exact ⟨List.mem_toFinset.mpr (p.fst_mem_support_of_mem_edges he),
      List.mem_toFinset.mpr (p.snd_mem_support_of_mem_edges he)⟩
  have hverts_inter : verts ∩ inst.terminals = inst.liftTermSet {u, v} := by
    ext x
    simp only [Finset.mem_inter, verts, List.mem_toFinset, inst.mem_liftTermSet, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hx_p, hx_t⟩
      refine ⟨hx_t, ?_⟩
      rcases hno_int_term x hx_p hx_t with rfl | rfl
      · left; exact Subtype.ext rfl
      · right; exact Subtype.ext rfl
    · rintro ⟨hx_t, h1 | h2⟩
      · have hxu : x = u.1 := congrArg Subtype.val h1
        exact ⟨hxu ▸ p.start_mem_support, hx_t⟩
      · have hxv : x = v.1 := congrArg Subtype.val h2
        exact ⟨hxv ▸ p.end_mem_support, hx_t⟩
  -- `Gp.induce verts` is a tree: connected and `|E(Gp)| + 1 = |verts|`.
  have : Nonempty (verts : Set V) := ⟨⟨u.1, List.mem_toFinset.mpr p.start_mem_support⟩⟩
  have hGp_conn : (Gp.induce (verts : Set V)).Connected := by
    have hreach_u : ∀ x : (verts : Set V),
        (Gp.induce (verts : Set V)).Reachable ⟨u.1, List.mem_toFinset.mpr p.start_mem_support⟩
          x := by
      intro x
      have hx : x.1 ∈ p.support := List.mem_toFinset.mp x.2
      let q := p.takeUntil x.1 hx
      have htransfer : ∀ {a b : V} (r : inst.graph.Walk a b),
          (∀ e ∈ r.edges, e ∈ p.edges) → (∀ z ∈ r.support, z ∈ (verts : Set V)) →
          ∀ (ha : a ∈ (verts : Set V)) (hb : b ∈ (verts : Set V)),
            (Gp.induce (verts : Set V)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
        intro a b r
        induction r with
        | nil => intro _ _ ha hb; exact SimpleGraph.Reachable.refl _
        | @cons a c d hadj r' ih =>
          intro hre hrs ha hd
          have hc : c ∈ (verts : Set V) := hrs c (by simp)
          have hadj_ind : (Gp.induce (verts : Set V)).Adj ⟨a, ha⟩ ⟨c, hc⟩ :=
            (hGp_adj a c).mpr (hre s(a, c) (by simp))
          exact (SimpleGraph.Adj.reachable hadj_ind).trans
            (ih (fun e he => hre e (by simp [he])) (fun z hz => hrs z (by simp [hz])) hc hd)
      refine htransfer q (fun e he => ?_) (fun z hz => List.mem_toFinset.mpr ?_) _ _
      · have := congrArg SimpleGraph.Walk.edges (p.take_spec hx)
        rw [SimpleGraph.Walk.edges_append] at this
        rw [← this]; exact List.mem_append_left _ he
      · exact SimpleGraph.Walk.support_takeUntil_subset_support p hx hz
    exact SimpleGraph.Connected.mk fun x y => (hreach_u x).symm.trans (hreach_u y)
  have hGp_card :
      Nat.card (Gp.induce (verts : Set V)).edgeSet + 1 = Nat.card (verts : Set V) := by
    have hverts_card : verts.card = p.length + 1 := by
      dsimp only [verts]
      rw [List.toFinset_card_of_nodup hp_path.support_nodup, SimpleGraph.Walk.length_support]
    have hedges_card : (Gp.induce (verts : Set V)).edgeFinset.card = p.edges.length := by
      have hbij : (Gp.induce (verts : Set V)).edgeFinset.card = p.edges.toFinset.card := by
        refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
        · intro e he
          rw [SimpleGraph.mem_edgeFinset] at he
          induction e using Sym2.ind with
          | _ a b => exact List.mem_toFinset.mpr ((hGp_adj a.1 b.1).mp he)
        · intro e₁ _ e₂ _ hEq
          exact Sym2.map.injective Subtype.val_injective hEq
        · intro e he
          rw [List.mem_toFinset] at he
          induction e using Sym2.ind with
          | _ a b =>
            have ha : a ∈ verts := List.mem_toFinset.mpr (p.fst_mem_support_of_mem_edges he)
            have hb : b ∈ verts := List.mem_toFinset.mpr (p.snd_mem_support_of_mem_edges he)
            refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩
            rw [SimpleGraph.mem_edgeFinset]
            exact (hGp_adj a b).mpr he
      rw [hbij, List.toFinset_card_of_nodup hp_path.isTrail.edges_nodup]
    rw [Nat.card_coe_set_eq, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
      Nat.card_coe_set_eq, Set.ncard_coe_finset, hedges_card, SimpleGraph.Walk.length_edges,
      hverts_card]
  have hGp_tree : (Gp.induce (verts : Set V)).IsTree :=
    SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hGp_conn, hGp_card⟩
  have hleaves : ∀ t ∈ inst.liftTermSet ({u, v} : Finset inst.Terminal),
      ∀ a b, Gp.Adj t a → Gp.Adj t b → a = b := by
    have hdeg_end : ∀ {x y : V} (q : inst.graph.Walk x y), q.IsPath →
        ∀ a b, s(x, a) ∈ q.edges → s(x, b) ∈ q.edges → a = b := by
      intro x y q hq a b ha hb
      cases q with
      | nil => simp at ha
      | @cons _ z _ hadj_xz rest =>
        have hnot_rest : ∀ c, s(x, c) ∉ rest.edges := fun c hc => by
          have hx_in := rest.fst_mem_support_of_mem_edges hc
          have hnd := hq.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 hx_in
        simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at ha hb
        rcases ha with ha | ha
        · rcases hb with hb | hb
          · rcases Sym2.eq_iff.mp ha with ⟨_, rfl⟩ | ⟨h1, _⟩
            · rcases Sym2.eq_iff.mp hb with ⟨_, rfl⟩ | ⟨h2, _⟩
              · rfl
              · exact absurd h2 (inst.graph.ne_of_adj hadj_xz)
            · exact absurd h1 (inst.graph.ne_of_adj hadj_xz)
          · exact absurd hb (hnot_rest b)
        · exact absurd ha (hnot_rest a)
    intro t ht a b ha hb
    obtain ⟨_, hmem⟩ := (inst.mem_liftTermSet {u, v} t).mp ht
    rcases Finset.mem_insert.mp hmem with h1 | h2
    · have htu : t = u.1 := congrArg Subtype.val h1
      subst htu
      exact hdeg_end p hp_path a b ((hGp_adj _ _).mp ha) ((hGp_adj _ _).mp hb)
    · have htv : t = v.1 := congrArg Subtype.val (Finset.mem_singleton.mp h2)
      subst htv
      have hrev := hp_path.reverse
      have ha' : s(v.1, a) ∈ p.reverse.edges := by
        rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse]; exact (hGp_adj _ _).mp ha
      have hb' : s(v.1, b) ∈ p.reverse.edges := by
        rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse]; exact (hGp_adj _ _).mp hb
      exact hdeg_end p.reverse hrev a b ha' hb'
  let F : inst.FullComponent ({u, v} : Finset inst.Terminal) :=
    { verts := verts
      tree := Gp
      verts_inter_terminals := hverts_inter
      tree_le := hGp_le
      tree_supported := hGp_supp
      isTree := hGp_tree
      terminals_are_leaves := fun _ => hleaves }
  refine ⟨{u, v}, SteinerInstance.mem_hyperedges.mpr ⟨Finset.insert_nonempty _ _, ⟨F⟩⟩,
    Finset.card_pair huv_ne, ?_⟩
  rw [rankContrib_eq_card_touchedParts_sub_one, touchedParts_eq_image, Finset.image_insert,
    Finset.image_singleton, Finset.card_pair (fun h => huv_nrel (Quotient.exact h))]

/-- Candidate acyclic extensions of `ℒ` in `ratioGreedy` (`main.tex:1836`). -/
noncomputable def ratioGreedyCands (inst : SteinerInstance V)
    (ℒ : Finset (Finset inst.Terminal)) : Finset (Finset inst.Terminal) := by
  classical
  exact inst.hyperedges.filter fun L => 2 ≤ L.card ∧ L ∉ ℒ ∧ IsHyperAcyclic (insert L ℒ)

/-- Efficiency ratio $C_L / (|L| - 1)$ minimized by Procedure *Ratio-Greedy* (`main.tex:1836`). -/
noncomputable def ratioScore (inst : SteinerInstance V) (L : Finset inst.Terminal) : ℝ :=
  inst.fullCompCost L / ((L.card : ℝ) - 1)

private theorem ratioGreedyCands_nonempty (inst : SteinerInstance V)
    {ℒ : Finset (Finset inst.Terminal)} (hacyc : IsHyperAcyclic ℒ)
    (hnot_top : inducedPartition ℒ ≠ ⊤) :
    (ratioGreedyCands inst ℒ).Nonempty := by
  classical
  obtain ⟨K, hK_mem, hK2, hK_rc⟩ :=
    exists_two_term_crossing_hyperedge inst (inducedPartition ℒ) hnot_top
  have hK_not : K ∉ ℒ := fun hIn => by
    obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < K.card)
    have hrel : (inducedPartition ℒ).r a b :=
      (inducedPartition_rel_iff ℒ a b).mpr (Relation.EqvGen.rel a b ⟨K, hIn, ha, hb⟩)
    have hK_ne : K.Nonempty := ⟨a, ha⟩
    have hinj := (rankContrib_eq_card_sub_one_iff (inducedPartition ℒ) hK_ne).mp (by omega)
    exact hne (hinj a ha b hb hrel)
  have hK_ac : IsHyperAcyclic (insert K ℒ) :=
    (isHyperAcyclic_insert_iff hacyc hK_not (by omega)).mpr (by omega)
  exact ⟨K, Finset.mem_filter.mpr ⟨hK_mem, by omega, hK_not, hK_ac⟩⟩

/-- Recursive step of Procedure *Ratio-Greedy* (`main.tex:1833-1839`), producing the ordered list
of selected full components starting from an acyclic partial collection `ℒ`. -/
private noncomputable def ratioGreedyAux (inst : SteinerInstance V)
    (ℒ : Finset (Finset inst.Terminal)) (hacyc : IsHyperAcyclic ℒ) :
    List (Finset inst.Terminal) :=
  @dite _ (inducedPartition ℒ = ⊤) (Classical.propDecidable _) (fun _ => []) fun htop =>
    let cands := ratioGreedyCands inst ℒ
    have hc_ne : cands.Nonempty := ratioGreedyCands_nonempty inst hacyc htop
    let hmin := Finset.exists_min_image cands (ratioScore inst) hc_ne
    let Lstar := Classical.choose hmin
    have hL_spec := Classical.choose_spec hmin
    have hL_filt : Lstar ∈ inst.hyperedges ∧ 2 ≤ Lstar.card ∧ Lstar ∉ ℒ ∧
        IsHyperAcyclic (insert Lstar ℒ) := by
      classical
      have := hL_spec.1
      dsimp only [cands, ratioGreedyCands] at this
      exact ⟨(Finset.mem_filter.mp this).1, (Finset.mem_filter.mp this).2⟩
    have hrc : rankContrib (inducedPartition ℒ) Lstar = Lstar.card - 1 :=
      (isHyperAcyclic_insert_iff hacyc hL_filt.2.2.1 hL_filt.2.1).mp hL_filt.2.2.2
    have hdrop : rank (inducedPartition (insert Lstar ℒ)) + (Lstar.card - 1) =
        rank (inducedPartition ℒ) := by
      rw [inducedPartition_insert]
      exact rank_mergePartition_of_distinct (inducedPartition ℒ) hrc
    have hterm : rank (inducedPartition (insert Lstar ℒ)) < rank (inducedPartition ℒ) := by omega
    Lstar :: ratioGreedyAux inst (insert Lstar ℒ) hL_filt.2.2.2
termination_by rank (inducedPartition ℒ)

/-- The ordered list `L₁, …, L_t` of full components selected by Procedure *Ratio-Greedy*
(`main.tex:1833-1839`). -/
noncomputable def ratioGreedySeq (inst : SteinerInstance V) : List (Finset inst.Terminal) :=
  ratioGreedyAux inst ∅ isHyperAcyclic_empty

/-- The set of full components returned by Procedure *Ratio-Greedy* (`main.tex:1833-1839`). -/
noncomputable def ratioGreedy (inst : SteinerInstance V) : Finset (Finset inst.Terminal) :=
  (ratioGreedySeq inst).toFinset

/-- Loop invariant for `ratioGreedyAux`: every step is a minimum-ratio acyclic extension, the
sequence has no duplicates, lies in `inst.hyperedges`, and yields a hyper-spanning tree. -/
private theorem ratioGreedyAux_spec (inst : SteinerInstance V)
    (ℒ : Finset (Finset inst.Terminal)) (hacyc : IsHyperAcyclic ℒ) :
    let seq := ratioGreedyAux inst ℒ hacyc
    (∀ i (hi : i < seq.length),
      let pref := ℒ ∪ (seq.take i).toFinset
      seq[i] ∈ ratioGreedyCands inst pref ∧
      ∀ L ∈ ratioGreedyCands inst pref, ratioScore inst seq[i] ≤ ratioScore inst L) ∧
    IsHyperSpanningTree (ℒ ∪ seq.toFinset) ∧
    (∀ L ∈ seq, L ∉ ℒ) ∧
    seq.Nodup := by
  classical
  unfold ratioGreedyAux
  split_ifs with htop
  · refine ⟨fun i hi => by simp at hi, ⟨by simpa using hacyc, by simpa using htop⟩,
      by simp, List.nodup_nil⟩
  · set cands := ratioGreedyCands inst ℒ
    have hc_ne : cands.Nonempty := ratioGreedyCands_nonempty inst hacyc htop
    set hmin := Finset.exists_min_image cands (ratioScore inst) hc_ne
    set Lstar := Classical.choose hmin
    have hL_spec := Classical.choose_spec hmin
    have hL_cands : Lstar ∈ ratioGreedyCands inst ℒ := hL_spec.1
    have hL_filt : Lstar ∈ inst.hyperedges ∧ 2 ≤ Lstar.card ∧ Lstar ∉ ℒ ∧
        IsHyperAcyclic (insert Lstar ℒ) := by
      have := Finset.mem_filter.mp hL_cands; exact ⟨this.1, this.2⟩
    have hrc := (isHyperAcyclic_insert_iff hacyc hL_filt.2.2.1 hL_filt.2.1).mp hL_filt.2.2.2
    have hdrop : rank (inducedPartition (insert Lstar ℒ)) + (Lstar.card - 1) =
        rank (inducedPartition ℒ) := by
      rw [inducedPartition_insert]
      exact rank_mergePartition_of_distinct (inducedPartition ℒ) hrc
    have hterm : rank (inducedPartition (insert Lstar ℒ)) < rank (inducedPartition ℒ) := by omega
    obtain ⟨ih_step, ih_hst, ih_disj, ih_nd⟩ :=
      ratioGreedyAux_spec inst (insert Lstar ℒ) hL_filt.2.2.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero =>
        simp only [List.take_zero, List.toFinset_nil, Finset.union_empty, List.getElem_cons_zero]
        exact ⟨hL_cands, hL_spec.2⟩
      | succ k =>
        have hk : k < (ratioGreedyAux inst (insert Lstar ℒ) hL_filt.2.2.2).length := by
          simpa using hi
        have hpref : ℒ ∪ ((Lstar :: ratioGreedyAux inst (insert Lstar ℒ)
            hL_filt.2.2.2).take (k + 1)).toFinset =
            insert Lstar ℒ ∪
              ((ratioGreedyAux inst (insert Lstar ℒ) hL_filt.2.2.2).take k).toFinset := by
          ext X; simp [Finset.mem_insert, or_left_comm]
        simpa [hpref] using ih_step k hk
    · have hunion : ℒ ∪ (Lstar :: ratioGreedyAux inst (insert Lstar ℒ)
          hL_filt.2.2.2).toFinset =
          insert Lstar ℒ ∪ (ratioGreedyAux inst (insert Lstar ℒ) hL_filt.2.2.2).toFinset := by
        ext X; simp [Finset.mem_insert, or_left_comm]
      rw [hunion]; exact ih_hst
    · intro L hL
      rcases List.mem_cons.mp hL with rfl | htail
      · exact hL_filt.2.2.1
      · exact fun hIn => ih_disj L htail (Finset.mem_insert_of_mem hIn)
    · rw [List.nodup_cons]
      exact ⟨fun hIn => ih_disj Lstar hIn (Finset.mem_insert_self _ _), ih_nd⟩
termination_by rank (inducedPartition ℒ)

/-- `ratioGreedy inst` returns a hyper-spanning tree contained in `inst.hyperedges`. -/
theorem ratioGreedy_isHyperSpanningTree (inst : SteinerInstance V) :
    IsHyperSpanningTree (ratioGreedy inst) ∧ ratioGreedy inst ⊆ inst.hyperedges := by
  classical
  obtain ⟨hstep, hhst, _, _⟩ := ratioGreedyAux_spec inst ∅ isHyperAcyclic_empty
  refine ⟨by simpa [ratioGreedy, ratioGreedySeq] using hhst, fun L hL => ?_⟩
  rw [ratioGreedy, List.mem_toFinset] at hL
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hL
  exact (Finset.mem_filter.mp (hstep i hi).1).1

end UniformlyQuasibipartite

/-! ### Harmonic series bound `(k - 1 + H(k - 1)) / k ≤ 73 / 60` (`main.tex:1885`) -/

section HarmonicBound

/-- The `n`-th harmonic number $H(n) = \sum_{j=1}^n \frac{1}{j}$. -/
noncomputable def harmonicReal (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, (1 : ℝ) / ((j + 1 : ℕ) : ℝ)

theorem harmonicReal_zero : harmonicReal 0 = 0 := by simp [harmonicReal]

theorem harmonicReal_succ (n : ℕ) :
    harmonicReal (n + 1) = harmonicReal n + 1 / ((n + 1 : ℕ) : ℝ) := by
  simp [harmonicReal, Finset.sum_range_succ]

/-- Exact equality at $k = 5$: $(5 - 1 + H(4)) / 5 = 73 / 60$ (`main.tex:1885-1886`). -/
theorem harmonic_eq_73_60_at_five :
    ((5 - 1 : ℝ) + harmonicReal 4) / 5 = 73 / 60 := by
  simp only [harmonicReal, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num

/-- **Harmonic bound (`main.tex:1885`)**: for every integer $k \ge 2$,
$(k - 1 + H(k - 1)) / k \le 73 / 60$. -/
theorem harmonic_bound_73_60 {k : ℕ} (hk : 2 ≤ k) :
    ((k - 1 : ℝ) + harmonicReal (k - 1)) / (k : ℝ) ≤ 73 / 60 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  rw [div_le_iff₀ hk_pos]
  -- Equivalent to `60 * harmonicReal (k - 1) ≤ 13 * k + 60`.
  suffices h60 : 60 * harmonicReal (k - 1) ≤ 13 * (k : ℝ) + 60 by linarith
  have hge5 : ∀ m : ℕ, 60 * harmonicReal (m + 4) ≤ 13 * ((m + 5 : ℕ) : ℝ) + 60 := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.zero_add, harmonicReal, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty]
      norm_num
    | succ m ih =>
      have hstep : harmonicReal (m + 1 + 4) =
          harmonicReal (m + 4) + 1 / ((m + 5 : ℕ) : ℝ) := by
        rw [show m + 1 + 4 = (m + 4) + 1 by omega, harmonicReal_succ]
      rw [hstep]
      have hle12 : 60 * (1 / ((m + 5 : ℕ) : ℝ)) ≤ 12 := by
        have h5 : (5 : ℝ) ≤ ((m + 5 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ m + 5)
        have hpos : (0 : ℝ) < ((m + 5 : ℕ) : ℝ) := by linarith
        rw [mul_one_div, div_le_iff₀ hpos]
        linarith
      push_cast at ih hle12 ⊢
      linarith
  match k with
  | 2 | 3 | 4 =>
    simp only [Nat.reduceSub, harmonicReal, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty]
    norm_num
  | n + 5 => simpa [Nat.add_sub_cancel] using hge5 n

end HarmonicBound

/-! ### Main Theorem `theorem:uniformly` (`main.tex:1843-1889`) -/

section TheoremUniformly

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem sum_abel (a b : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, (a (j + 1) - a j) * b j =
      a n * b n - a 0 * b 0 + ∑ j ∈ Finset.range n, a (j + 1) * (b j - b (j + 1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

private theorem sum_Ico_antitone (f : ℕ → ℕ) (g : ℕ → ℝ) (n : ℕ)
    (hf : ∀ j < n, f (j + 1) ≤ f j) :
    ∑ j ∈ Finset.range n, ∑ m ∈ Finset.Ico (f (j + 1)) (f j), g m =
      ∑ m ∈ Finset.Ico (f n) (f 0), g m := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hfk0 : f k ≤ f 0 := by
      clear ih
      induction k with
      | zero => exact le_rfl
      | succ r ihr => exact (hf r (by omega)).trans (ihr fun j hj => hf j (by omega))
    rw [Finset.sum_range_succ, ih (fun j hj => hf j (by omega)), add_comm]
    exact Finset.sum_Ico_consecutive g (hf k (by omega)) hfk0

private theorem list_map_sum_eq_range {α : Type*} (f : α → ℝ) (d : α) (l : List α) :
    (l.map f).sum = ∑ j ∈ Finset.range l.length, f (l.getD j d) := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ', ih, add_comm]
    simp [List.getD]

/-- **Dual-fitting bound for Procedure *Ratio-Greedy* (`main.tex:1848-1888`)**: on any uniformly
quasibipartite instance, the total full-component cost of `ratioGreedy inst` is at most
$\frac{73}{60} \mathrm{OPT}(\mathcal{P})$. -/
theorem ratioGreedy_cost_le (inst : SteinerInstance V)
    (huqb : inst.IsUniformlyQuasibipartite) :
    (∑ L ∈ ratioGreedy inst, inst.fullCompCost L) ≤ (73 / 60 : ℝ) * inst.optP := by
  classical
  let _ : Fintype (Setoid inst.Terminal) := Fintype.ofFinite _
  let seq := ratioGreedyAux inst ∅ isHyperAcyclic_empty
  let t := seq.length
  obtain ⟨hstep, hhst, _, hnd⟩ := ratioGreedyAux_spec inst ∅ isHyperAcyclic_empty
  have hsum_seq : (∑ L ∈ ratioGreedy inst, inst.fullCompCost L) =
      ∑ j ∈ Finset.range t, inst.fullCompCost (seq.getD j ∅) := by
    rw [ratioGreedy, ratioGreedySeq]
    change ∑ L ∈ seq.toFinset, inst.fullCompCost L = _
    rw [List.sum_toFinset _ hnd]
    exact list_map_sum_eq_range inst.fullCompCost ∅ seq
  let pref : ℕ → Finset (Finset inst.Terminal) := fun j => (seq.take j).toFinset
  let π : ℕ → Setoid inst.Terminal := fun j => inducedPartition (pref j)
  have hpref_zero : pref 0 = ∅ := by simp [pref]
  have hpref_t : pref t = ratioGreedy inst := by simp [pref, t, ratioGreedy, ratioGreedySeq, seq]
  have hpref_succ : ∀ j (hj : j < t), pref (j + 1) = insert seq[j] (pref j) := fun j hj => by
    dsimp only [pref]
    rw [List.take_succ_eq_append_getElem hj, List.toFinset_append, List.toFinset_cons,
      List.toFinset_nil]
    ext X
    simp [or_comm]
  have hpref_mono : ∀ {i j}, i ≤ j → pref i ⊆ pref j := by
    intro i j hij x hx
    dsimp only [pref] at hx ⊢
    rw [List.mem_toFinset] at hx ⊢
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    have hk_i : k < i := by have := List.length_take_le i seq; omega
    have hk_seq : k < seq.length := by have := List.length_take_le' i seq; omega
    have hk_j : k < (seq.take j).length := by rw [List.length_take]; omega
    have hEq : (seq.take i)[k] = (seq.take j)[k] := by simp
    rw [hEq]
    exact List.getElem_mem hk_j
  have hπ_zero : π 0 = ⊥ := by simp [π, hpref_zero, inducedPartition_empty]
  have hπ_t : π t = ⊤ := by
    have h2 : inducedPartition seq.toFinset = ⊤ := by simpa [seq] using hhst.2
    simpa [π, pref, t] using h2
  have hπ_mono : ∀ {i j}, i ≤ j → π i ≤ π j := fun hij => inducedPartition_mono (hpref_mono hij)
  have hstep_filt : ∀ j (hj : j < t),
      seq[j] ∈ inst.hyperedges ∧ 2 ≤ seq[j].card ∧ seq[j] ∉ pref j ∧
        IsHyperAcyclic (insert seq[j] (pref j)) := by
    intro j hj
    have hmem := (hstep j hj).1
    simp only [Finset.empty_union, ratioGreedyCands, Finset.mem_filter] at hmem
    exact ⟨hmem.1, hmem.2⟩
  have hacyc_pref : ∀ j ≤ t, IsHyperAcyclic (pref j) := by
    intro j hj
    induction j with
    | zero => rw [hpref_zero]; exact isHyperAcyclic_empty
    | succ k _ =>
      rw [hpref_succ k (by omega)]
      exact (hstep_filt k (by omega)).2.2.2
  have hrank_drop : ∀ j (hj : j < t), rank (π (j + 1)) + (seq[j].card - 1) = rank (π j) := by
    intro j hj
    have hf := hstep_filt j hj
    have hrc := (isHyperAcyclic_insert_iff (hacyc_pref j (by omega)) hf.2.2.1 hf.2.1).mp hf.2.2.2
    rw [show π (j + 1) = mergePartition (π j) seq[j] by
      simp only [π, hpref_succ j hj, inducedPartition_insert]]
    exact rank_mergePartition_of_distinct (π j) hrc
  have hacyc_anti : ∀ {A B : Finset (Finset inst.Terminal)},
      A ⊆ B → IsHyperAcyclic B → IsHyperAcyclic A := by
    intro A B hAB hB ⟨k, hk, r, K, hr, hK, hmem, hcyc⟩
    exact hB ⟨k, hk, r, K, hr, hK, fun i => hAB (hmem i), hcyc⟩
  let θ : ℕ → ℝ := fun j => if h : 0 < j ∧ j ≤ t then ratioScore inst seq[j - 1] else 0
  have hθ_zero : θ 0 = 0 := by simp [θ]
  have hθ_succ : ∀ j (hj : j < t), θ (j + 1) = ratioScore inst seq[j] := fun j hj => by
    have hc : 0 < j + 1 ∧ j + 1 ≤ t := ⟨by omega, by omega⟩
    simp only [θ, hc, and_self, ↓reduceDIte, Nat.add_sub_cancel]
  have hθ_mono : ∀ j < t, θ j ≤ θ (j + 1) := by
    intro j hj
    cases j with
    | zero =>
      rw [hθ_zero, hθ_succ 0 hj, ratioScore]
      refine div_nonneg (inst.fullCompCost_nonneg _) ?_
      have h2 : (2 : ℝ) ≤ (seq[0].card : ℝ) := by exact_mod_cast (hstep_filt 0 hj).2.1
      linarith
    | succ k =>
      rw [hθ_succ k (by omega), hθ_succ (k + 1) hj]
      have hf := hstep_filt (k + 1) hj
      have hcand : seq[k + 1] ∈ ratioGreedyCands inst (pref k) := by
        refine Finset.mem_filter.mpr ⟨hf.1, hf.2.1, fun hIn => hf.2.2.1 (hpref_mono (by omega) hIn),
          hacyc_anti (Finset.insert_subset_insert _ (hpref_mono (by omega))) hf.2.2.2⟩
      have hmin := (hstep k (by change k < t; omega)).2 seq[k + 1]
      simpa [pref] using hmin hcand
  let y : Setoid inst.Terminal → ℝ := fun σ =>
    ∑ j ∈ Finset.range t, if π j = σ then θ (j + 1) - θ j else 0
  have hy_nn : ∀ σ, 0 ≤ y σ := fun σ => Finset.sum_nonneg fun j hj => by
    split_ifs
    · linarith [hθ_mono j (Finset.mem_range.mp hj)]
    · exact le_rfl
  have hsum_y : ∀ f : Setoid inst.Terminal → ℝ,
      ∑ σ : Setoid inst.Terminal, y σ * f σ =
        ∑ j ∈ Finset.range t, (θ (j + 1) - θ j) * f (π j) := by
    intro f
    simp_rw [y, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hobjPD : objPD y = ∑ L ∈ ratioGreedy inst, inst.fullCompCost L := by
    rw [objPD_eq_sum]
    have hcomm : ∑ σ : Setoid inst.Terminal, ((rank σ : ℝ) - 1) * y σ =
        ∑ σ : Setoid inst.Terminal, y σ * ((rank σ : ℝ) - 1) :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hcomm, hsum_y, sum_abel θ (fun j => (rank (π j) : ℝ) - 1) t, hθ_zero, zero_mul, sub_zero]
    have hrt : rank (π t) = 1 := rank_eq_one_iff.mpr hπ_t
    rw [hrt, Nat.cast_one, sub_self, mul_zero, zero_add, hsum_seq]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < t := Finset.mem_range.mp hj
    have hcard := (hstep_filt j hj').2.1
    have hdropR : (rank (π (j + 1)) : ℝ) + ((seq[j].card : ℝ) - 1) = (rank (π j) : ℝ) := by
      have hnat := hrank_drop j hj'
      have h1 : (1 : ℕ) ≤ seq[j].card := by omega
      have hcast : ((rank (π (j + 1)) + (seq[j].card - 1) : ℕ) : ℝ) = (rank (π j) : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.cast_add, Nat.cast_sub h1, Nat.cast_one] at hcast
      exact hcast
    have hdiff : ((rank (π j) : ℝ) - 1) - ((rank (π (j + 1)) : ℝ) - 1) = (seq[j].card : ℝ) - 1 := by
      linarith
    have hden : (seq[j].card : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (seq[j].card : ℝ) := by exact_mod_cast hcard
      linarith
    rw [hθ_succ j hj', hdiff, ratioScore, div_mul_cancel₀ _ hden,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
    rfl
  have hdual_constr : ∀ K ∈ inst.hyperedges,
      ∑ σ : Setoid inst.Terminal, y σ * (rankContrib σ K : ℝ) ≤
        (73 / 60 : ℝ) * inst.fullCompCost K := by
    intro K hK
    have hK_ne : K.Nonempty := (SteinerInstance.mem_hyperedges.mp hK).1
    have hrewrite : ∑ σ : Setoid inst.Terminal, y σ * (rankContrib σ K : ℝ) =
        ∑ j ∈ Finset.range t,
          θ (j + 1) * ((rankContrib (π j) K : ℝ) - (rankContrib (π (j + 1)) K : ℝ)) := by
      calc ∑ σ : Setoid inst.Terminal, y σ * (rankContrib σ K : ℝ)
          = ∑ j ∈ Finset.range t, (θ (j + 1) - θ j) * (rankContrib (π j) K : ℝ) := hsum_y _
        _ = θ t * (rankContrib (π t) K : ℝ) - θ 0 * (rankContrib (π 0) K : ℝ) +
              ∑ j ∈ Finset.range t,
                θ (j + 1) * ((rankContrib (π j) K : ℝ) - (rankContrib (π (j + 1)) K : ℝ)) :=
              sum_abel θ (fun j => (rankContrib (π j) K : ℝ)) t
        _ = ∑ j ∈ Finset.range t,
              θ (j + 1) * ((rankContrib (π j) K : ℝ) - (rankContrib (π (j + 1)) K : ℝ)) := by
              rw [hπ_t, rankContrib_top, Nat.cast_zero, mul_zero, hθ_zero, zero_mul, sub_self,
                zero_add]
    rw [hrewrite]
    by_cases hK2 : K.card < 2
    · have hrc0 : ∀ j, rankContrib (π j) K = 0 := fun j => by
        have := rankContrib_le_setRank (π j) K
        rw [setRank_eq_card_sub_one] at this; omega
      simp only [hrc0, Nat.cast_zero, sub_self, mul_zero, Finset.sum_const_zero]
      exact mul_nonneg (by norm_num) (inst.fullCompCost_nonneg K)
    · push Not at hK2
      let rc : ℕ → ℕ := fun j => rankContrib (π j) K
      let g : ℕ → ℝ := fun m =>
        (((m + 2 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) * (K.card : ℝ))) * inst.fullCompCost K
      have hrc_anti : ∀ j < t, rc (j + 1) ≤ rc j := fun j _ =>
        rankContrib_mono_left (hπ_mono (Nat.le_succ j)) K
      have hstep_le : ∀ j ∈ Finset.range t,
          θ (j + 1) * ((rc j : ℝ) - (rc (j + 1) : ℝ)) ≤
            ∑ m ∈ Finset.Ico (rc (j + 1)) (rc j), g m := by
        intro j hj
        have hj' : j < t := Finset.mem_range.mp hj
        have hle := hrc_anti j hj'
        have hlhs : θ (j + 1) * ((rc j : ℝ) - (rc (j + 1) : ℝ)) =
            ∑ _m ∈ Finset.Ico (rc (j + 1)) (rc j), θ (j + 1) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hle, mul_comm]
        rw [hlhs]
        refine Finset.sum_le_sum fun m hm => ?_
        have hm_lt : m < rc j := (Finset.mem_Ico.mp hm).2
        have htp_card : m + 2 ≤ (touchedParts (π j) K).card := by
          have := rankContrib_add_one (π := π j) hK_ne
          dsimp only [rc] at hm_lt; omega
        obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq htp_card
        let rep : Quotient (π j) → inst.Terminal := fun q =>
          if h : q ∈ touchedParts (π j) K then Classical.choose (mem_touchedParts.mp h)
          else inst.rootTerm
        have hrep_spec : ∀ q ∈ S, rep q ∈ K ∧ Quotient.mk (π j) (rep q) = q := fun q hq => by
          have hq' : q ∈ touchedParts (π j) K := hS_sub hq
          simpa only [rep, hq', ↓reduceDIte] using Classical.choose_spec (mem_touchedParts.mp hq')
        let Km : Finset inst.Terminal := S.image rep
        have hKm_sub : Km ⊆ K := by
          intro x hx
          obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp hx
          exact (hrep_spec q hqS).1
        have hKm_card : Km.card = m + 2 := by
          rw [Finset.card_image_of_injOn]
          · exact hS_card
          · intro q₁ h₁ q₂ h₂ hEq
            rw [← (hrep_spec q₁ h₁).2, ← (hrep_spec q₂ h₂).2, hEq]
        have hKm_ne : Km.Nonempty := Finset.card_pos.mp (by omega)
        have hKm_inj : ∀ u ∈ Km, ∀ v ∈ Km, (π j).r u v → u = v := by
          intro u hu v hv huv
          obtain ⟨q₁, h₁, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨q₂, h₂, rfl⟩ := Finset.mem_image.mp hv
          have hq : q₁ = q₂ := by
            rw [← (hrep_spec q₁ h₁).2, ← (hrep_spec q₂ h₂).2]
            exact Quotient.sound huv
          rw [hq]
        have hKm_rc : rankContrib (π j) Km = Km.card - 1 :=
          (rankContrib_eq_card_sub_one_iff (π j) hKm_ne).mpr hKm_inj
        have hKm_not : Km ∉ pref j := fun hIn => by
          obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < Km.card)
          have hrel : (π j).r a b :=
            (inducedPartition_rel_iff (pref j) a b).mpr (Relation.EqvGen.rel a b ⟨Km, hIn, ha, hb⟩)
          exact hne (hKm_inj a ha b hb hrel)
        have hKm_ac : IsHyperAcyclic (insert Km (pref j)) :=
          (isHyperAcyclic_insert_iff (hacyc_pref j (by omega)) hKm_not (by omega)).mpr hKm_rc
        have hKm_cost : Km ∈ inst.hyperedges ∧
            inst.fullCompCost Km ≤ (((m + 2 : ℕ) : ℝ) / (K.card : ℝ)) * inst.fullCompCost K := by
          by_cases hK3 : 3 ≤ K.card
          · have h := fullCompCost_sub_le_of_uniformlyQuasibipartite inst huqb hK hK3 hKm_sub hKm_ne
            simpa [hKm_card] using h
          · have hKeq2 : K.card = 2 := by omega
            have hKm_le : Km.card ≤ K.card := Finset.card_le_card hKm_sub
            have hKm_eq : Km = K := Finset.eq_of_subset_of_card_le hKm_sub (by omega)
            have hm0 : m = 0 := by omega
            refine ⟨hKm_eq ▸ hK, ?_⟩
            rw [hKm_eq, hm0, hKeq2]
            norm_num
        have hKm_cand : Km ∈ ratioGreedyCands inst (pref j) :=
          Finset.mem_filter.mpr ⟨hKm_cost.1, by omega, hKm_not, hKm_ac⟩
        have hscore_le : θ (j + 1) ≤ ratioScore inst Km := by
          rw [hθ_succ j hj']
          have hmin := (hstep j hj').2 Km
          simpa [pref] using hmin hKm_cand
        have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        calc θ (j + 1) ≤ ratioScore inst Km := hscore_le
          _ = inst.fullCompCost Km / ((m + 1 : ℕ) : ℝ) := by
              rw [ratioScore, hKm_card]; push_cast; ring
          _ ≤ ((((m + 2 : ℕ) : ℝ) / (K.card : ℝ)) * inst.fullCompCost K) /
                ((m + 1 : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right hKm_cost.2 (le_of_lt hm1_pos)
          _ = g m := by dsimp only [g]; ring
      have htot : ∑ j ∈ Finset.range t, θ (j + 1) * ((rc j : ℝ) - (rc (j + 1) : ℝ)) ≤
          ∑ m ∈ Finset.range (K.card - 1), g m := by
        calc ∑ j ∈ Finset.range t, θ (j + 1) * ((rc j : ℝ) - (rc (j + 1) : ℝ))
            ≤ ∑ j ∈ Finset.range t, ∑ m ∈ Finset.Ico (rc (j + 1)) (rc j), g m :=
                Finset.sum_le_sum hstep_le
          _ = ∑ m ∈ Finset.Ico (rc t) (rc 0), g m := sum_Ico_antitone rc g t hrc_anti
          _ = ∑ m ∈ Finset.range (K.card - 1), g m := by
              have hrc_t : rc t = 0 := by simp [rc, hπ_t]
              have hrc_0 : rc 0 = K.card - 1 := by simp [rc, hπ_zero, setRank_eq_card_sub_one]
              rw [hrc_t, hrc_0, Nat.Ico_zero_eq_range]
      have hg_eval : ∑ m ∈ Finset.range (K.card - 1), g m =
          (((K.card - 1 : ℝ) + harmonicReal (K.card - 1)) / (K.card : ℝ)) *
            inst.fullCompCost K := by
        have hterm : ∀ m ∈ Finset.range (K.card - 1),
            g m = (1 + 1 / ((m + 1 : ℕ) : ℝ)) * (inst.fullCompCost K / (K.card : ℝ)) := by
          intro m _
          have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          dsimp only [g]
          push_cast
          field_simp [hm1]
          ring
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, mul_one, ← harmonicReal,
          Nat.cast_sub (by omega : 1 ≤ K.card), Nat.cast_one]
        ring
      calc ∑ j ∈ Finset.range t, θ (j + 1) * ((rc j : ℝ) - (rc (j + 1) : ℝ))
          ≤ ∑ m ∈ Finset.range (K.card - 1), g m := htot
        _ = (((K.card - 1 : ℝ) + harmonicReal (K.card - 1)) / (K.card : ℝ)) *
              inst.fullCompCost K := hg_eval
        _ ≤ (73 / 60 : ℝ) * inst.fullCompCost K :=
            mul_le_mul_of_nonneg_right (harmonic_bound_73_60 hK2) (inst.fullCompCost_nonneg K)
  let y' : Setoid inst.Terminal → ℝ := fun σ => (60 / 73 : ℝ) * y σ
  have hy'_feas : IsFeasiblePD inst.hyperedges inst.fullCompCost y' := by
    rw [isFeasiblePD_iff]
    refine ⟨fun σ => mul_nonneg (by norm_num) (hy_nn σ), fun K => ?_⟩
    have hscaled : ∑ σ : Setoid inst.Terminal, y' σ * (rankContrib σ K.1 : ℝ) =
        (60 / 73 : ℝ) * ∑ σ : Setoid inst.Terminal, y σ * (rankContrib σ K.1 : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => by dsimp only [y']; ring
    rw [hscaled]
    have hle := hdual_constr K.1 K.2
    linarith
  have hobj_y' : objPD y' = (60 / 73 : ℝ) * objPD y := by
    rw [objPD_eq_sum, objPD_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => by dsimp only [y']; ring
  have hopt := objPD_le_optP inst.exists_feasibleP hy'_feas
  rw [hobj_y', hobjPD, ← inst.optP_eq] at hopt
  linarith

/-- Any hyper-spanning tree `ℒ ⊆ inst.hyperedges` can be realized by a genuine `inst.SteinerTree`
of cost at most $\sum_{L \in \mathcal{L}} C_L$. -/
theorem exists_steinerTree_of_hyperSpanningTree (inst : SteinerInstance V)
    {ℒ : Finset (Finset inst.Terminal)} (hsub : ℒ ⊆ inst.hyperedges)
    (hconn : inducedPartition ℒ = ⊤) :
    ∃ T : inst.SteinerTree, T.cost ≤ ∑ L ∈ ℒ, inst.fullCompCost L := by
  classical
  let pickF : ∀ L ∈ ℒ, inst.FullComponent L := fun L hL =>
    Classical.choose (inst.exists_min_fullComponent (SteinerInstance.mem_hyperedges.mp (hsub hL)).2)
  have hpickF_cost : ∀ L (hL : L ∈ ℒ), (pickF L hL).cost = inst.fullCompCost L := fun L hL =>
    (Classical.choose_spec
      (inst.exists_min_fullComponent (SteinerInstance.mem_hyperedges.mp (hsub hL)).2)).1
  let H : SimpleGraph V := ℒ.attach.sup fun L => (pickF L.1 L.2).tree
  have hH_le : H ≤ inst.graph := by
    rw [Finset.sup_le_iff]
    intro L _
    exact (pickF L.1 L.2).tree_le
  have hH_adj_iff : ∀ u v : V, H.Adj u v ↔ ∃ L : {x // x ∈ ℒ}, (pickF L.1 L.2).tree.Adj u v := by
    have hsup : ∀ (S : Finset {x // x ∈ ℒ}) (u v : V),
        (S.sup fun L => (pickF L.1 L.2).tree).Adj u v ↔
          ∃ L ∈ S, (pickF L.1 L.2).tree.Adj u v := by
      intro S u v
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sup_insert, SimpleGraph.sup_adj, ih]
        constructor
        · rintro (h | ⟨b, hb, h⟩)
          · exact ⟨a, Finset.mem_insert_self _ _, h⟩
          · exact ⟨b, Finset.mem_insert_of_mem hb, h⟩
        · rintro ⟨b, hb, h⟩
          rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact Or.inl h
          · exact Or.inr ⟨b, hb', h⟩
    intro u v
    simpa using hsup ℒ.attach u v
  have hH_conn : ∀ t ∈ inst.terminals, H.Reachable inst.root t := by
    intro t ht
    have hrel : (inducedPartition ℒ).r inst.rootTerm ⟨t, ht⟩ := by
      rw [hconn]; trivial
    have heqv := (inducedPartition_rel_iff ℒ inst.rootTerm ⟨t, ht⟩).mp hrel
    have hgen : ∀ a b : inst.Terminal,
        Relation.EqvGen (fun x y => ∃ K ∈ ℒ, x ∈ K ∧ y ∈ K) a b → H.Reachable a.1 b.1 := by
      intro a b hab
      induction hab with
      | rel x y hxy =>
        obtain ⟨L, hL, hxL, hyL⟩ := hxy
        let F := pickF L hL
        have hxV : x.1 ∈ F.verts :=
          F.liftTermSet_subset_verts ((inst.mem_liftTermSet L x.1).mpr ⟨x.2, hxL⟩)
        have hyV : y.1 ∈ F.verts :=
          F.liftTermSet_subset_verts ((inst.mem_liftTermSet L y.1).mpr ⟨y.2, hyL⟩)
        obtain ⟨p⟩ := F.isTree.connected ⟨x.1, hxV⟩ ⟨y.1, hyV⟩
        have hF_le_H : F.tree ≤ H :=
          Finset.le_sup (f := fun M : {z // z ∈ ℒ} => (pickF M.1 M.2).tree)
            (Finset.mem_attach ℒ ⟨L, hL⟩)
        exact ⟨(p.map (SimpleGraph.Embedding.induce (F.verts : Set V)).toHom).map
          (SimpleGraph.Hom.ofLE hF_le_H)⟩
      | refl x => exact SimpleGraph.Reachable.refl x.1
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    simpa [inst.rootTerm_val] using hgen inst.rootTerm ⟨t, ht⟩ heqv
  obtain ⟨T, hT_le⟩ := exists_steinerTree_of_subgraph inst hH_le hH_conn
  refine ⟨T, hT_le.trans ?_⟩
  rw [inst.subgraphCost_eq_sum]
  have hedge_sub : H.edgeFinset ⊆ ℒ.attach.biUnion fun L => (pickF L.1 L.2).tree.edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨L, hL⟩ := (hH_adj_iff u v).mp he
      exact Finset.mem_biUnion.mpr ⟨L, Finset.mem_attach _ _, SimpleGraph.mem_edgeFinset.mpr hL⟩
  have hbiUnion_le : ∀ S : Finset {x // x ∈ ℒ},
      ∑ e ∈ S.biUnion (fun L => (pickF L.1 L.2).tree.edgeFinset), inst.cost e ≤
        ∑ L ∈ S, ∑ e ∈ (pickF L.1 L.2).tree.edgeFinset, inst.cost e := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hu := Finset.sum_union_inter
        (s₁ := (pickF a.1 a.2).tree.edgeFinset)
        (s₂ := s.biUnion fun L => (pickF L.1 L.2).tree.edgeFinset) (f := inst.cost)
      have hnn : 0 ≤ ∑ e ∈ (pickF a.1 a.2).tree.edgeFinset ∩
          s.biUnion (fun L => (pickF L.1 L.2).tree.edgeFinset), inst.cost e :=
        Finset.sum_nonneg fun e _ => inst.cost_nonneg e
      linarith
  calc ∑ e ∈ H.edgeFinset, inst.cost e
      ≤ ∑ e ∈ ℒ.attach.biUnion fun L => (pickF L.1 L.2).tree.edgeFinset, inst.cost e :=
        Finset.sum_le_sum_of_subset_of_nonneg hedge_sub fun e _ _ => inst.cost_nonneg e
    _ ≤ ∑ L ∈ ℒ.attach, ∑ e ∈ (pickF L.1 L.2).tree.edgeFinset, inst.cost e := hbiUnion_le _
    _ = ∑ L ∈ ℒ.attach, inst.fullCompCost L.1 := by
        refine Finset.sum_congr rfl fun L _ => ?_
        rw [← inst.subgraphCost_eq_sum, ← SteinerInstance.FullComponent.cost_eq_subgraphCost,
          hpickF_cost L.1 L.2]
    _ = ∑ L ∈ ℒ, inst.fullCompCost L := Finset.sum_attach ℒ inst.fullCompCost

/-- **Theorem `theorem:uniformly`** (`main.tex:1843-1846`): for any uniformly quasibipartite
Steiner tree instance, Procedure *Ratio-Greedy* yields a Steiner tree of cost at most
$\frac{73}{60} \mathrm{OPT}(\mathcal{P})$. -/
theorem theorem_uniformly (inst : SteinerInstance V)
    (huqb : inst.IsUniformlyQuasibipartite) :
    ∃ T : inst.SteinerTree, T.cost ≤ (73 / 60 : ℝ) * inst.optP := by
  obtain ⟨hhst, hsub⟩ := ratioGreedy_isHyperSpanningTree inst
  obtain ⟨T, hT_le⟩ := exists_steinerTree_of_hyperSpanningTree inst hsub hhst.2
  exact ⟨T, hT_le.trans (ratioGreedy_cost_le inst huqb)⟩

/-- Corollary of Theorem `theorem:uniformly` (`main.tex:297, 1843-1846`) against the bidirected
cut relaxation: on any uniformly quasibipartite instance, there is a Steiner tree of cost at most
$\frac{73}{60} \mathrm{OPT}(\mathcal{B})$. -/
theorem theorem_uniformly_bidirected (inst : SteinerInstance V)
    (huqb : inst.IsUniformlyQuasibipartite) :
    ∃ T : inst.SteinerTree, T.cost ≤ (73 / 60 : ℝ) * optB inst := by
  obtain ⟨hBD, hDP, _, _⟩ :=
    all_lps_eq_of_quasibipartite inst (inst.isUniformlyQuasibipartite_iff.mp huqb).1
  rw [hBD, hDP]
  exact theorem_uniformly inst huqb

end TheoremUniformly

end Papers.arxiv_0910_0281
