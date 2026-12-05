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

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_0910_0281.Defs
public import Papers.arxiv_0910_0281.GainlessMST
public import Papers.arxiv_0910_0281.MetricLossBounds
public import Papers.arxiv_0910_0281.UniformlyQuasibipartite
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General-Graph Integrality Gap Bounds (`theorem:bound1828`, `claim:tf`, `claim:drop`, $\sqrt{3}$)

This module formalizes Section 4.2 (`main.tex:1969-2157`) and provides unconditional non-degenerate
joint-hypothesis witnesses for the main theorem families:

1. **Realizable contracted terminal weights** (`RealizesWeight`,
   `exists_steinerTree_of_realizesWeight`): lifts any terminal MST on contracted weights `d` back
   to a genuine `inst.SteinerTree` of cost at most `mtstCost d + inst.subgraphCost H`.
2. **Procedure *Reduced One-Pass Heuristic*** (`reducedOnePass`, `main.tex:1977-1988`) and
   **Theorem `theorem:bound1828`** (`theorem_bound1828_of_order`, `theorem_bound1828`,
   `main.tex:1998-2046`): on any complete metric instance, scanning full components in any order
   yields a Steiner tree of cost at most $(2\sqrt{2} - 1)\,\mathrm{OPT}(\mathcal{P})$.
3. **Procedure *Reduced One-Pass Loss-Contracting Heuristic*** (`reducedOnePassLoss`,
   `main.tex:2084-2096`), **Claim `claim:tf`** (`claim_tf`, `main.tex:2102-2121`),
   **Claim `claim:drop`** (`claim_drop`, `main.tex:2123-2137`), the parameterized bound
   `theorem_loss_alpha`, and the **$\sqrt{3}$ integrality gap theorem** (`theorem_sqrt3`,
   `main.tex:2140-2157`): on any complete metric instance, there exists a Steiner tree of cost at
   most $\sqrt{3}\,\mathrm{OPT}(\mathcal{P})$.
4. **Unconditional non-degenerate witnesses**: `witness_uniformlyQuasibipartite` and
   `witness_gainless_metric` on `Fin 4` (3 terminals and 1 Steiner vertex), establishing joint
   non-vacuity for the uniformly quasibipartite, complete metric, and gainless MST theorems.

## Main definitions

* `Papers.«arxiv-0910.0281».RealizesWeight`: realization of contracted terminal weights `d` by a
  subgraph `H ≤ inst.graph`.
* `Papers.«arxiv-0910.0281».OnePassState`, `Papers.«arxiv-0910.0281».reducedOnePass`: Procedure
  *Reduced One-Pass Heuristic* (`main.tex:1977-1988`).
* `Papers.«arxiv-0910.0281».LossPassState`, `Papers.«arxiv-0910.0281».reducedOnePassLoss`:
  Procedure *Reduced One-Pass Loss-Contracting Heuristic* (`main.tex:2084-2096`).

## Main results

* `Papers.«arxiv-0910.0281».theorem_bound1828`: Theorem `theorem:bound1828` (`main.tex:1998-2000`),
  $c(T_{\mathrm{alg}}) \le (2\sqrt{2} - 1)\,\mathrm{OPT}(\mathcal{P})$.
* `Papers.«arxiv-0910.0281».claim_drop`: Claim `claim:drop` (`main.tex:2123-2125`),
  $c(T_i) - c(T_{i+1}) \ge \mathrm{gain}_{T_i}(K_i; c) + \mathrm{loss}(K_i)$.
* `Papers.«arxiv-0910.0281».claim_tf`: Claim `claim:tf` (`main.tex:2102-2104`),
  $c(T_f) \le \frac{1 + \alpha}{2}\,\mathrm{OPT}(\mathcal{P})$.
* `Papers.«arxiv-0910.0281».theorem_sqrt3`: $\sqrt{3}$ integrality gap bound (`main.tex:2140-2142`),
  $c(T_{\mathrm{alg}}) \le \sqrt{3}\,\mathrm{OPT}(\mathcal{P})$.
* `Papers.«arxiv-0910.0281».witness_uniformlyQuasibipartite`,
  `Papers.«arxiv-0910.0281».witness_gainless_metric`: unconditional non-degenerate witnesses.
-/

public section

namespace Papers.arxiv_0910_0281

open Finset SimpleGraph

/-! ### Lifting contracted terminal weights back to genuine Steiner trees -/

section RealizableWeights

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A terminal edge-weight function `d : Sym2 inst.Terminal → ℝ` is *realized* by a contracted
subgraph `H ≤ inst.graph` if every pair of distinct terminals `(u, v)` is either already connected
in `H` (with `d s(u, v) = 0`), or connected across `H`-components by a single edge `s(a, b)` of
`inst.graph` of cost `inst.cost s(a, b) = d s(u, v)`. -/
def RealizesWeight (inst : SteinerInstance V) (H : SimpleGraph V)
    (d : Sym2 inst.Terminal → ℝ) : Prop :=
  H ≤ inst.graph ∧
    ∀ u v : inst.Terminal, u ≠ v →
      (d s(u, v) = 0 ∧ H.Reachable u.1 v.1) ∨
      ∃ a b : V, H.Reachable u.1 a ∧ H.Reachable v.1 b ∧
        inst.graph.Adj a b ∧ inst.cost s(a, b) = d s(u, v)

theorem realizesWeight_iff (inst : SteinerInstance V) (H : SimpleGraph V)
    (d : Sym2 inst.Terminal → ℝ) :
    RealizesWeight inst H d ↔
      H ≤ inst.graph ∧
        ∀ u v : inst.Terminal, u ≠ v →
          (d s(u, v) = 0 ∧ H.Reachable u.1 v.1) ∨
          ∃ a b : V, H.Reachable u.1 a ∧ H.Reachable v.1 b ∧
            inst.graph.Adj a b ∧ inst.cost s(a, b) = d s(u, v) := by
  rfl

/-- Initially, `H = ⊥` realizes `inst.termCost` on any complete instance (`inst.graph = ⊤`). -/
theorem realizesWeight_init (inst : SteinerInstance V) (hcomp : inst.graph = ⊤) :
    RealizesWeight inst ⊥ inst.termCost := by
  refine ⟨bot_le, fun u v huv => Or.inr ⟨u.1, v.1, SimpleGraph.Reachable.refl _,
    SimpleGraph.Reachable.refl _, ?_, (inst.termCost_mk u v).symm⟩⟩
  rw [hcomp]
  simpa using (fun h => huv (Subtype.ext h) : u.1 ≠ v.1)

/-- Lifting lemma: whenever `H` realizes `d`, there exists a genuine `inst.SteinerTree` of cost at
most `mtstCost d + inst.subgraphCost H`. -/
theorem exists_steinerTree_of_realizesWeight (inst : SteinerInstance V) {H : SimpleGraph V}
    {d : Sym2 inst.Terminal → ℝ} (hreal : RealizesWeight inst H d) :
    ∃ T : inst.SteinerTree, T.cost ≤ mtstCost d + inst.subgraphCost H := by
  classical
  obtain ⟨hH_le, hH_pairs⟩ := hreal
  obtain ⟨Tf, hTf, hTf_cost⟩ := exists_isMST_top d
  -- For each edge `e ∈ Tf.edgeFinset`, choose either `∅` (already `H`-connected with `d e = 0`)
  -- or a singleton `{s(a, b)}` of cost `d e` bridging the `H`-components of its endpoints.
  have hlift_edge : ∀ e ∈ Tf.edgeFinset,
      ∃ S : Finset (Sym2 V),
        (∀ f ∈ S, f ∈ inst.graph.edgeSet) ∧
        (∑ f ∈ S, inst.cost f) ≤ d e ∧
        ∀ u v : inst.Terminal, e = s(u, v) →
          (H ⊔ SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Reachable u.1 v.1 := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := Tf.ne_of_adj he
      rcases hH_pairs u v huv with ⟨hd0, hreach⟩ | ⟨a, b, hua, hvb, hab, hcost⟩
      · refine ⟨∅, by simp, by simp [hd0], fun u' v' hEq => ?_⟩
        rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hreach.mono le_sup_left
        · exact hreach.symm.mono le_sup_left
      · refine ⟨{s(a, b)}, fun f hf => by simpa [Finset.mem_singleton.mp hf] using hab,
          by simp [hcost], fun u' v' hEq => ?_⟩
        have hab_g : (H ⊔ SimpleGraph.fromEdgeSet (({s(a,
          b)} : Finset (Sym2 V)) : Set (Sym2 V))).Adj
            a b :=
          Or.inr (by
            rw [SimpleGraph.fromEdgeSet_adj]
            exact ⟨by simp, inst.graph.ne_of_adj hab⟩)
        have huv_r : (H ⊔ SimpleGraph.fromEdgeSet
            (({s(a, b)} : Finset (Sym2 V)) : Set (Sym2 V))).Reachable u.1 v.1 :=
          (hua.mono le_sup_left).trans (hab_g.reachable.trans (hvb.symm.mono le_sup_left))
        rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact huv_r
        · exact huv_r.symm
  let pickS : ∀ e ∈ Tf.edgeFinset, Finset (Sym2 V) := fun e he => Classical.choose (hlift_edge e he)
  have hpickS_spec : ∀ e (he : e ∈ Tf.edgeFinset),
      (∀ f ∈ pickS e he, f ∈ inst.graph.edgeSet) ∧
      (∑ f ∈ pickS e he, inst.cost f) ≤ d e ∧
      ∀ u v : inst.Terminal, e = s(u, v) →
        (H ⊔ SimpleGraph.fromEdgeSet (pickS e he : Set (Sym2 V))).Reachable u.1 v.1 :=
    fun e he => Classical.choose_spec (hlift_edge e he)
  let added : Finset (Sym2 V) := Tf.edgeFinset.attach.biUnion fun e => pickS e.1 e.2
  let Hfin : SimpleGraph V := H ⊔ SimpleGraph.fromEdgeSet (added : Set (Sym2 V))
  have hHfin_le : Hfin ≤ inst.graph := by
    refine sup_le hH_le ?_
    intro x y hxy
    rw [SimpleGraph.fromEdgeSet_adj] at hxy
    obtain ⟨e, _, hf⟩ := Finset.mem_biUnion.mp hxy.1
    exact (hpickS_spec e.1 e.2).1 s(x, y) hf
  have hHfin_conn : ∀ t ∈ inst.terminals, Hfin.Reachable inst.root t := by
    intro t ht
    obtain ⟨w⟩ := hTf.1.2.connected inst.rootTerm ⟨t, ht⟩
    have htrans : ∀ {a b : inst.Terminal} (p : Tf.Walk a b), Hfin.Reachable a.1 b.1 := by
      intro a b p
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a c d hac _ ih =>
        have he_mem : s(a, c) ∈ Tf.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hac
        have hsub : H ⊔ SimpleGraph.fromEdgeSet (pickS s(a, c) he_mem : Set (Sym2 V)) ≤ Hfin :=
          sup_le_sup_left (SimpleGraph.fromEdgeSet_mono fun f hf =>
            Finset.mem_biUnion.mpr ⟨⟨s(a, c), he_mem⟩, Finset.mem_attach _ _, hf⟩) H
        have hac_r : Hfin.Reachable a.1 c.1 :=
          ((hpickS_spec s(a, c) he_mem).2.2 a c rfl).mono hsub
        exact hac_r.trans ih
    simpa [inst.rootTerm_val] using htrans w
  obtain ⟨T, hT_le⟩ := exists_steinerTree_of_subgraph inst hHfin_le hHfin_conn
  refine ⟨T, hT_le.trans ?_⟩
  have hsup := inst.subgraphCost_sup_le H (SimpleGraph.fromEdgeSet (added : Set (Sym2 V)))
  have hadded_le : inst.subgraphCost (SimpleGraph.fromEdgeSet (added : Set (Sym2 V))) ≤
      mtstCost d := by
    rw [inst.subgraphCost_eq_sum, ← hTf_cost, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
    have hsub_add : (SimpleGraph.fromEdgeSet (added : Set (Sym2 V))).edgeFinset ⊆ added := by
      intro f hf
      rw [SimpleGraph.mem_edgeFinset] at hf
      induction f using Sym2.ind with
      | _ a b => rw [SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj] at hf; exact hf.1
    have hbiUnion_le : ∀ S : Finset {e // e ∈ Tf.edgeFinset},
        ∑ f ∈ S.biUnion (fun e => pickS e.1 e.2), inst.cost f ≤
          ∑ e ∈ S, ∑ f ∈ pickS e.1 e.2, inst.cost f := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have hu := Finset.sum_union_inter (s₁ := pickS a.1 a.2)
          (s₂ := s.biUnion fun e => pickS e.1 e.2) (f := inst.cost)
        have hnn : 0 ≤ ∑ f ∈ pickS a.1 a.2 ∩ s.biUnion (fun e => pickS e.1 e.2), inst.cost f :=
          Finset.sum_nonneg fun f _ => inst.cost_nonneg f
        linarith
    calc ∑ f ∈ (SimpleGraph.fromEdgeSet (added : Set (Sym2 V))).edgeFinset, inst.cost f
        ≤ ∑ f ∈ added, inst.cost f :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_add fun f _ _ => inst.cost_nonneg f
      _ ≤ ∑ e ∈ Tf.edgeFinset.attach, ∑ f ∈ pickS e.1 e.2, inst.cost f := hbiUnion_le _
      _ ≤ ∑ e ∈ Tf.edgeFinset.attach, d e.1 :=
          Finset.sum_le_sum fun e _ => (hpickS_spec e.1 e.2).2.1
      _ = ∑ e ∈ Tf.edgeFinset, d e := Finset.sum_attach Tf.edgeFinset d
  linarith

end RealizableWeights

/-! ### Reduced One-Pass Heuristic and Theorem `theorem:bound1828` (`main.tex:1977-2046`) -/

section ReducedOnePass

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Execution state of Procedure *Reduced One-Pass Heuristic* (`main.tex:1977-1988`). -/
@[ext]
structure OnePassState (inst : SteinerInstance V) where
  /-- Current contracted terminal edge weights $d_i$ (at original scale $c$). -/
  weight : Sym2 inst.Terminal → ℝ
  /-- Subgraph union $\bigcup_{j < i} K_j$ of full components contracted so far. -/
  subgraph : SimpleGraph V
  /-- Total cost budget $\sum_{j < i} C_{K_j}$ of contracted full components. -/
  budget : ℝ

/-- Initial state of Procedure *Reduced One-Pass Heuristic* (`main.tex:1980`). -/
def initOnePassState (inst : SteinerInstance V) : OnePassState inst where
  weight := inst.termCost
  subgraph := ⊥
  budget := 0

/-- Single examination step of Procedure *Reduced One-Pass Heuristic* (`main.tex:1982-1985`):
contract `K` iff `K ∈ inst.hyperedges` and `drop s.weight K > √2 * C_K` (equivalently
`gain_{T_i}(K; c') > 0` under `c' = c / √2` on terminal edges). -/
noncomputable def reducedOnePassStep (inst : SteinerInstance V) (s : OnePassState inst)
    (K : Finset inst.Terminal) : OnePassState inst := by
  classical
  exact if h : K ∈ inst.hyperedges ∧ Real.sqrt 2 * inst.fullCompCost K < drop s.weight K then
    let F := Classical.choose
      (inst.exists_min_fullComponent (SteinerInstance.mem_hyperedges.mp h.1).2)
    { weight := contractWeight s.weight K
      subgraph := s.subgraph ⊔ F.tree
      budget := s.budget + inst.fullCompCost K }
  else s

/-- Full execution of Procedure *Reduced One-Pass Heuristic* over an arbitrary examination order
`order : List (Finset inst.Terminal)` (`main.tex:1977-1988`). -/
noncomputable def reducedOnePass (inst : SteinerInstance V)
    (order : List (Finset inst.Terminal)) : OnePassState inst :=
  order.foldl (reducedOnePassStep inst) (initOnePassState inst)

/-- Loop invariant preserved by `reducedOnePassStep`. -/
private structure OnePassInv (inst : SteinerInstance V) (seen : Finset (Finset inst.Terminal))
    (s : OnePassState inst) : Prop where
  weight_nonneg : ∀ e, 0 ≤ s.weight e
  realizes : RealizesWeight inst s.subgraph s.weight
  subgraph_le_budget : inst.subgraphCost s.subgraph ≤ s.budget
  budget_drop : Real.sqrt 2 * s.budget ≤ mtstCost inst.termCost - mtstCost s.weight
  seen_bound : ∀ K ∈ seen, K ∈ inst.hyperedges →
    drop s.weight K ≤ Real.sqrt 2 * inst.fullCompCost K

private theorem onePassInv_step (inst : SteinerInstance V)
    {seen : Finset (Finset inst.Terminal)} {s : OnePassState inst} (hinv : OnePassInv inst seen s)
    (K : Finset inst.Terminal) :
    OnePassInv inst (insert K seen) (reducedOnePassStep inst s K) := by
  classical
  dsimp only [reducedOnePassStep]
  split_ifs with h
  · obtain ⟨hK_mem, hdrop_gt⟩ := h
    let F := Classical.choose
      (inst.exists_min_fullComponent (SteinerInstance.mem_hyperedges.mp hK_mem).2)
    have hF_cost : F.cost = inst.fullCompCost K :=
      (Classical.choose_spec
        (inst.exists_min_fullComponent (SteinerInstance.mem_hyperedges.mp hK_mem).2)).1
    have hw_nn : ∀ e, 0 ≤ contractWeight s.weight K e := contractWeight_nonneg hinv.weight_nonneg K
    have hw_le : ∀ e, contractWeight s.weight K e ≤ s.weight e :=
      contractWeight_le hinv.weight_nonneg K
    have hreal' : RealizesWeight inst (s.subgraph ⊔ F.tree) (contractWeight s.weight K) := by
      refine ⟨sup_le hinv.realizes.1 F.tree_le, fun u v huv => ?_⟩
      rw [contractWeight_mk]
      split_ifs with hKuv
      · left
        refine ⟨rfl, ?_⟩
        have huV : u.1 ∈ F.verts :=
          F.liftTermSet_subset_verts ((inst.mem_liftTermSet K u.1).mpr ⟨u.2, hKuv.1⟩)
        have hvV : v.1 ∈ F.verts :=
          F.liftTermSet_subset_verts ((inst.mem_liftTermSet K v.1).mpr ⟨v.2, hKuv.2⟩)
        obtain ⟨p⟩ := F.isTree.connected ⟨u.1, huV⟩ ⟨v.1, hvV⟩
        have hF_reach : F.tree.Reachable u.1 v.1 :=
          ⟨p.map (SimpleGraph.Embedding.induce (F.verts : Set V)).toHom⟩
        exact hF_reach.mono le_sup_right
      · rcases hinv.realizes.2 u v huv with ⟨hd0, hreach⟩ | ⟨a, b, hua, hvb, hab, hcost⟩
        · exact Or.inl ⟨hd0, hreach.mono le_sup_left⟩
        · exact Or.inr ⟨a, b, hua.mono le_sup_left, hvb.mono le_sup_left, hab, hcost⟩
    have hsub_le : inst.subgraphCost (s.subgraph ⊔ F.tree) ≤ s.budget + inst.fullCompCost K := by
      have h1 := inst.subgraphCost_sup_le s.subgraph F.tree
      have h2 := hinv.subgraph_le_budget
      rw [← SteinerInstance.FullComponent.cost_eq_subgraphCost, hF_cost] at h1
      linarith
    have hbd' : Real.sqrt 2 * (s.budget + inst.fullCompCost K) ≤
        mtstCost inst.termCost - mtstCost (contractWeight s.weight K) := by
      have h1 := hinv.budget_drop
      rw [drop_eq_sub] at hdrop_gt
      linarith
    refine ⟨hw_nn, hreal', hsub_le, hbd', fun L hL hL_mem => ?_⟩
    rcases Finset.mem_insert.mp hL with rfl | hL_seen
    · have hzero : drop (contractWeight s.weight L) L = 0 :=
        drop_eq_zero_of_zero_on fun u hu v hv => by
          simp only [contractWeight_mk, hu, hv, and_self, ↓reduceIte]
      rw [hzero]
      exact mul_nonneg (Real.sqrt_nonneg _) (inst.fullCompCost_nonneg L)
    · have hL_ne : L.Nonempty := (SteinerInstance.mem_hyperedges.mp hL_mem).1
      exact (drop_le_drop_of_le hw_nn hw_le L hL_ne).trans (hinv.seen_bound L hL_seen hL_mem)
  · refine ⟨hinv.weight_nonneg, hinv.realizes, hinv.subgraph_le_budget, hinv.budget_drop,
      fun L hL hL_mem => ?_⟩
    rcases Finset.mem_insert.mp hL with rfl | hL_seen
    · push Not at h
      exact h hL_mem
    · exact hinv.seen_bound L hL_seen hL_mem

/-- **Theorem `theorem:bound1828` (explicit order form, `main.tex:1998-2046`)**: on any complete
metric Steiner tree instance and any examination order `order` containing `inst.hyperedges`,
`reducedOnePass inst order` produces a Steiner tree of cost at most
$(2\sqrt{2} - 1)\,\mathrm{OPT}(\mathcal{P})$. -/
theorem theorem_bound1828_of_order (inst : SteinerInstance V) (hmet : inst.IsMetric)
    (order : List (Finset inst.Terminal)) (hcover : ∀ K ∈ inst.hyperedges, K ∈ order) :
    ∃ T : inst.SteinerTree,
      T.cost ≤ mtstCost (reducedOnePass inst order).weight +
        inst.subgraphCost (reducedOnePass inst order).subgraph ∧
      T.cost ≤ (2 * Real.sqrt 2 - 1) * inst.optP := by
  classical
  have hcomp : inst.graph = ⊤ := (inst.isMetric_iff.mp hmet).1
  have hinit : OnePassInv inst ∅ (initOnePassState inst) :=
    ⟨inst.termCost_nonneg, realizesWeight_init inst hcomp,
      by simp [initOnePassState, inst.subgraphCost_bot],
      by simp [initOnePassState], by simp⟩
  have hfold : ∀ (l : List (Finset inst.Terminal)) (seen : Finset (Finset inst.Terminal))
      (s : OnePassState inst), OnePassInv inst seen s →
      OnePassInv inst (seen ∪ l.toFinset) (l.foldl (reducedOnePassStep inst) s) := by
    intro l
    induction l with
    | nil => intro seen s h; simpa using h
    | cons K tl ih =>
      intro seen s h
      have h1 := ih (insert K seen) (reducedOnePassStep inst s K) (onePassInv_step inst h K)
      have hunion : insert K seen ∪ tl.toFinset = seen ∪ (K :: tl).toFinset := by
        ext X; simp [Finset.mem_insert]
      simpa [List.foldl_cons, hunion] using h1
  have hfin := hfold order ∅ (initOnePassState inst) hinit
  simp only [Finset.empty_union] at hfin
  set sf := reducedOnePass inst order
  have hfin' : OnePassInv inst order.toFinset sf := hfin
  obtain ⟨T, hT_le⟩ := exists_steinerTree_of_realizesWeight inst hfin'.realizes
  refine ⟨T, hT_le, ?_⟩
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  -- Equation `eq:dracula`: `mtstCost sf.weight ≤ √2 * inst.optP`.
  have hTf_le : mtstCost sf.weight ≤ Real.sqrt 2 * inst.optP :=
    mtstCost_le_mul_optP_of_drop_le inst hfin'.weight_nonneg hsqrt2_pos fun K hK =>
      hfin'.seen_bound K (List.mem_toFinset.mpr (hcover K hK)) hK
  have hmtst_le2 : mtstCost inst.termCost ≤ 2 * inst.optP := mtst_le_two_optP inst hmet
  have hbud_le : sf.budget ≤ (2 * inst.optP - mtstCost sf.weight) / Real.sqrt 2 := by
    rw [le_div_iff₀ hsqrt2_pos]
    have := hfin'.budget_drop
    linarith
  have h1 : T.cost ≤ (1 - 1 / Real.sqrt 2) * mtstCost sf.weight + Real.sqrt 2 * inst.optP := by
    have hsub := hfin'.subgraph_le_budget
    have h2 : (2 * inst.optP - mtstCost sf.weight) / Real.sqrt 2 =
        Real.sqrt 2 * inst.optP - (1 / Real.sqrt 2) * mtstCost sf.weight := by
      have hne : Real.sqrt 2 ≠ 0 := ne_of_gt hsqrt2_pos
      field_simp [hne]
      rw [hsqrt2_sq]
      ring
    linarith
  have hcoeff_nn : 0 ≤ 1 - 1 / Real.sqrt 2 := by
    have hge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    rw [sub_nonneg, div_le_one hsqrt2_pos]
    exact hge1
  have h2 : (1 - 1 / Real.sqrt 2) * mtstCost sf.weight ≤
      (1 - 1 / Real.sqrt 2) * (Real.sqrt 2 * inst.optP) :=
    mul_le_mul_of_nonneg_left hTf_le hcoeff_nn
  have h3 : (1 - 1 / Real.sqrt 2) * (Real.sqrt 2 * inst.optP) + Real.sqrt 2 * inst.optP =
      (2 * Real.sqrt 2 - 1) * inst.optP := by
    have hne : Real.sqrt 2 ≠ 0 := ne_of_gt hsqrt2_pos
    field_simp [hne]
    ring
  linarith

/-- **Theorem `theorem:bound1828`** (`main.tex:1998-2000`): on any complete metric Steiner tree
instance, there exists a Steiner tree of cost at most $(2\sqrt{2} -
    1)\,\mathrm{OPT}(\mathcal{P})$. -/
theorem theorem_bound1828 (inst : SteinerInstance V) (hmet : inst.IsMetric) :
    ∃ T : inst.SteinerTree, T.cost ≤ (2 * Real.sqrt 2 - 1) * inst.optP := by
  obtain ⟨T, _, hle⟩ :=
    theorem_bound1828_of_order inst hmet inst.hyperedges.toList
      (fun K hK => Finset.mem_toList.mpr hK)
  exact ⟨T, hle⟩

end ReducedOnePass

/-! ### Loss-Contracting Heuristic, Claims `claim:tf`, `claim:drop`, and $\sqrt{3}$ -/

section LossContracting

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Terminal-weight update corresponding to contracting a loss forest `L` of full component `F`:
for every pair of terminals `(u, v)`, takes the minimum of `d s(u, v)` and all edges `s(a, b)` of
`F.tree` whose endpoints belong to the `L`-components of `u` and `v`. -/
noncomputable def lossContractWeight (inst : SteinerInstance V) (K : Finset inst.Terminal)
    (F : inst.FullComponent K) (L : SimpleGraph V) (hL : inst.IsLossForest K F L)
    (d : Sym2 inst.Terminal → ℝ) : Sym2 inst.Terminal → ℝ := by
  classical
  have hL' := (inst.isLossForest_iff K F L).mp hL
  let φ : ↥(F.verts : Set V) → inst.Terminal := fun v => Classical.choose (hL'.2.1 v.1 v.2)
  let cand (u v : inst.Terminal) : Finset (Sym2 V) :=
    F.tree.edgeFinset.filter fun e =>
      ∃ a b : (F.verts : Set V), e = s(a.1, b.1) ∧
        ((φ a = u ∧ φ b = v) ∨ (φ a = v ∧ φ b = u))
  exact Sym2.lift
    ⟨fun u v => (insert (d s(u, v)) ((cand u v).image inst.cost)).min' (Finset.insert_nonempty _ _),
     fun u v => by
       have hcand : cand u v = cand v u := by
         ext e; simp only [cand, Finset.mem_filter]; exact and_congr_right fun _ =>
           exists_congr fun a => exists_congr fun b => and_congr_right fun _ => or_comm
       simp only [hcand, Sym2.eq_swap (a := u) (b := v)]⟩

/-- Core properties of a single loss contraction step, including **Claim `claim:drop`**
(`main.tex:2123-2137`) and the post-contraction drop bound for `K`. -/
private theorem lossContractWeight_spec (inst : SteinerInstance V) {K : Finset inst.Terminal}
    {F : inst.FullComponent K} {L : SimpleGraph V} (hL : inst.IsLossForest K F L)
    {H : SimpleGraph V} {d : Sym2 inst.Terminal → ℝ}
    (hd : ∀ e, 0 ≤ d e) (hreal : RealizesWeight inst H d) :
    let d' := lossContractWeight inst K F L hL d
    (∀ e, 0 ≤ d' e) ∧
    (∀ e, d' e ≤ d e) ∧
    RealizesWeight inst (H ⊔ L) d' ∧
    mtstCost d' ≤ mtstCost (contractWeight d K) + (F.cost - inst.subgraphCost L) ∧
    drop d' K ≤ F.cost - inst.subgraphCost L := by
  classical
  have hL' := (inst.isLossForest_iff K F L).mp hL
  let φ : ↥(F.verts : Set V) → inst.Terminal := fun v => Classical.choose (hL'.2.1 v.1 v.2)
  have hφ_spec : ∀ v : (F.verts : Set V), φ v ∈ K ∧ L.Reachable v.1 (φ v).1 := fun v =>
    Classical.choose_spec (hL'.2.1 v.1 v.2)
  have hφ_term : ∀ (t : inst.Terminal) (htK : t ∈ K) (htV : t.1 ∈ F.verts), φ ⟨t.1, htV⟩ = t :=
    fun t htK htV => hL'.2.2 _ (hφ_spec ⟨t.1, htV⟩).1 t htK (hφ_spec ⟨t.1, htV⟩).2.symm
  let cand (u v : inst.Terminal) : Finset (Sym2 V) :=
    F.tree.edgeFinset.filter fun e =>
      ∃ a b : (F.verts : Set V), e = s(a.1, b.1) ∧
        ((φ a = u ∧ φ b = v) ∨ (φ a = v ∧ φ b = u))
  let d' := lossContractWeight inst K F L hL d
  have hd'_mk : ∀ u v : inst.Terminal,
      d' s(u, v) = (insert (d s(u, v)) ((cand u v).image inst.cost)).min'
        (Finset.insert_nonempty _ _) := fun u v => rfl
  have hd'_nn : ∀ e, 0 ≤ d' e := fun e => by
    induction e using Sym2.ind with
    | _ u v =>
      rw [hd'_mk]
      exact Finset.le_min' _ _ _ fun w hw => by
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact hd s(u, v)
        · obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hw; exact inst.cost_nonneg f
  have hd'_le : ∀ e, d' e ≤ d e := fun e => by
    induction e using Sym2.ind with
    | _ u v => rw [hd'_mk]; exact Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have hd'_edge_le : ∀ {a b : (F.verts : Set V)}, F.tree.Adj a.1 b.1 →
      d' s(φ a, φ b) ≤ inst.cost s(a.1, b.1) := fun {a b} hab => by
    rw [hd'_mk]
    refine Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨s(a.1, b.1), Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hab,
        a, b, rfl, Or.inl ⟨rfl, rfl⟩⟩, rfl⟩))
  have hreal' : RealizesWeight inst (H ⊔ L) d' := by
    refine ⟨sup_le hreal.1 (hL'.1.trans F.tree_le), fun u v huv => ?_⟩
    have hmem := Finset.min'_mem (insert (d s(u, v)) ((cand u v).image inst.cost))
      (Finset.insert_nonempty _ _)
    rw [← hd'_mk] at hmem
    rcases Finset.mem_insert.mp hmem with hEq | hImg
    · rw [hEq]
      rcases hreal.2 u v huv with ⟨hd0, hreach⟩ | ⟨a, b, hua, hvb, hab, hcost⟩
      · exact Or.inl ⟨hd0, hreach.mono le_sup_left⟩
      · exact Or.inr ⟨a, b, hua.mono le_sup_left, hvb.mono le_sup_left, hab, hcost⟩
    · obtain ⟨e, he, hcost⟩ := Finset.mem_image.mp hImg
      obtain ⟨he_F, a, b, rfl, hφab⟩ := Finset.mem_filter.mp he
      have hab_F : F.tree.Adj a.1 b.1 := SimpleGraph.mem_edgeFinset.mp he_F
      rcases hφab with ⟨hφa, hφb⟩ | ⟨hφa, hφb⟩
      · refine Or.inr ⟨a.1, b.1, ((hφa ▸ (hφ_spec a).2).symm).mono le_sup_right,
          ((hφb ▸ (hφ_spec b).2).symm).mono le_sup_right, F.tree_le hab_F, hcost⟩
      · refine Or.inr ⟨b.1, a.1, ((hφb ▸ (hφ_spec b).2).symm).mono le_sup_right,
          ((hφa ▸ (hφ_spec a).2).symm).mono le_sup_right, F.tree_le (F.tree.adj_symm hab_F),
          by rw [Sym2.eq_swap]; exact hcost⟩
  -- Build the contracted tree graph `HK` on `K` from non-loss edges of `F.tree`.
  let nonLoss : Finset (Sym2 V) := F.tree.edgeFinset \ L.edgeFinset
  let projE : Sym2 V → Sym2 inst.Terminal := fun e =>
    if h : ∃ a b : (F.verts : Set V), e = s(a.1, b.1) then
      let a := Classical.choose h
      let b := Classical.choose (Classical.choose_spec h)
      s(φ a, φ b)
    else s(inst.rootTerm, inst.rootTerm)
  have hprojE_mk : ∀ (a b : (F.verts : Set V)), projE s(a.1, b.1) = s(φ a, φ b) := fun a b => by
    have h : ∃ a' b' : (F.verts : Set V), s(a.1, b.1) = s(a'.1, b'.1) := ⟨a, b, rfl⟩
    dsimp only [projE]
    simp only [h, ↓reduceDIte]
    have hEq := Classical.choose_spec (Classical.choose_spec h)
    rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact congrArg₂ (fun x y => s(φ x, φ y)) (Subtype.ext h1).symm (Subtype.ext h2).symm
    · exact (congrArg₂ (fun x y => s(φ x, φ y))
        (Subtype.ext h2).symm (Subtype.ext h1).symm).trans Sym2.eq_swap
  let HK : SimpleGraph inst.Terminal :=
    SimpleGraph.fromEdgeSet ((nonLoss.image projE) : Set (Sym2 inst.Terminal))
  have hHK_reach : ∀ t₁ ∈ K, ∀ t₂ ∈ K, HK.Reachable t₁ t₂ := by
    intro t₁ ht₁ t₂ ht₂
    have ht₁V : t₁.1 ∈ F.verts :=
      F.liftTermSet_subset_verts ((inst.mem_liftTermSet K t₁.1).mpr ⟨t₁.2, ht₁⟩)
    have ht₂V : t₂.1 ∈ F.verts :=
      F.liftTermSet_subset_verts ((inst.mem_liftTermSet K t₂.1).mpr ⟨t₂.2, ht₂⟩)
    obtain ⟨w⟩ := F.isTree.connected ⟨t₁.1, ht₁V⟩ ⟨t₂.1, ht₂V⟩
    have htrans : ∀ {x y : (F.verts : Set V)} (p : (F.tree.induce (F.verts : Set V)).Walk x y),
        HK.Reachable (φ x) (φ y) := by
      intro x y p
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x z y hxz _ ih =>
        by_cases hφeq : φ x = φ z
        · exact hφeq ▸ ih
        · have hnotL : ¬L.Adj x.1 z.1 := fun hL_adj => hφeq
            (hL'.2.2 _ (hφ_spec x).1 _ (hφ_spec z).1
              ((hφ_spec x).2.symm.trans (hL_adj.reachable.trans (hφ_spec z).2)))
          have he_nl : s(x.1, z.1) ∈ nonLoss :=
            Finset.mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hxz,
              fun hIn => hnotL (SimpleGraph.mem_edgeFinset.mp hIn)⟩
          have hadj_HK : HK.Adj (φ x) (φ z) := by
            rw [SimpleGraph.fromEdgeSet_adj]
            exact ⟨Finset.mem_image.mpr ⟨s(x.1, z.1), he_nl, hprojE_mk x z⟩, hφeq⟩
          exact hadj_HK.reachable.trans ih
    have h := htrans w
    rwa [hφ_term t₁ ht₁ ht₁V, hφ_term t₂ ht₂ ht₂V] at h
  have hHK_cost : ∑ e ∈ HK.edgeFinset, d' e ≤ F.cost - inst.subgraphCost L := by
    have hsub_e : HK.edgeFinset ⊆ nonLoss.image projE := fun e he => by
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v => rw [SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj] at he; exact he.1
    have h1 : ∑ e ∈ HK.edgeFinset, d' e ≤ ∑ e ∈ nonLoss, d' (projE e) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_e fun e _ _ => hd'_nn e).trans
        (Finset.sum_image_le_of_nonneg fun e _ => hd'_nn _)
    have h2 : ∑ e ∈ nonLoss, d' (projE e) ≤ ∑ e ∈ nonLoss, inst.cost e := by
      refine Finset.sum_le_sum fun e he => ?_
      have he_F : e ∈ F.tree.edgeFinset := (Finset.mem_sdiff.mp he).1
      rw [SimpleGraph.mem_edgeFinset] at he_F
      induction e using Sym2.ind with
      | _ a b =>
        obtain ⟨ha, hb⟩ := F.tree_supported a b he_F
        rw [hprojE_mk ⟨a, ha⟩ ⟨b, hb⟩]
        exact hd'_edge_le he_F
    have hsub_L : L.edgeFinset ⊆ F.tree.edgeFinset := fun e he => by
      rw [SimpleGraph.mem_edgeFinset] at he ⊢; exact SimpleGraph.edgeSet_mono hL'.1 he
    have h3 : ∑ e ∈ nonLoss, inst.cost e = F.cost - inst.subgraphCost L := by
      rw [SteinerInstance.FullComponent.cost_eq_subgraphCost, inst.subgraphCost_eq_sum,
        inst.subgraphCost_eq_sum]
      have h := Finset.sum_sdiff hsub_L (f := inst.cost)
      linarith
    linarith
  have hcombine : ∀ (w_base : Sym2 inst.Terminal → ℝ),
      (∀ e, 0 ≤ w_base e) → (∀ e, d' e ≤ w_base e) →
      mtstCost d' ≤ mtstCost (contractWeight w_base K) + (F.cost - inst.subgraphCost L) := by
    intro w_base hw_nn hd'_le_w
    obtain ⟨Tc, hTc, hTc_eq⟩ := exists_isMST_top (contractWeight w_base K)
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
          · exact (hHK_reach a hK_ab.1 b hK_ab.2).mono le_sup_right
          · have hadj : Htot.Adj a b := Or.inl ⟨hab, hK_ab⟩
            exact hadj.reachable
        exact hab_r.trans ih
    refine (mtstCost_le_of_connected hd'_nn hHtot_conn).trans ?_
    rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
    have hsub : Htot.edgeFinset ⊆ Tc'.edgeFinset ∪ HK.edgeFinset := by
      intro e he
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_sup] at he
      exact Finset.mem_union.mpr (by simpa [SimpleGraph.mem_edgeFinset] using he)
    have h1 : ∑ e ∈ Htot.edgeFinset, d' e ≤
        (∑ e ∈ Tc'.edgeFinset, d' e) + (∑ e ∈ HK.edgeFinset, d' e) := by
      have ha := Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => hd'_nn e
      have hb := Finset.sum_union_inter (s₁ := Tc'.edgeFinset) (s₂ := HK.edgeFinset) (f := d')
      have hc : 0 ≤ ∑ e ∈ Tc'.edgeFinset ∩ HK.edgeFinset, d' e :=
        Finset.sum_nonneg fun e _ => hd'_nn e
      linarith
    have hTc'_le : ∑ e ∈ Tc'.edgeFinset, d' e ≤ mtstCost (contractWeight w_base K) := by
      rw [← hTc_eq, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
      calc ∑ e ∈ Tc'.edgeFinset, d' e
          ≤ ∑ e ∈ Tc'.edgeFinset, contractWeight w_base K e := by
            refine Finset.sum_le_sum fun e he => ?_
            rw [SimpleGraph.mem_edgeFinset] at he
            induction e using Sym2.ind with
            | _ u v => simp only [contractWeight_mk, he.2, ↓reduceIte]; exact hd'_le_w _
        _ ≤ ∑ e ∈ Tc.edgeFinset, contractWeight w_base K e := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_
              (fun e _ _ => contractWeight_nonneg hw_nn K e)
            intro e he; rw [SimpleGraph.mem_edgeFinset] at he ⊢
            induction e using Sym2.ind with | _ u v => exact he.1
    linarith
  have hclaim_drop := hcombine d hd hd'_le
  have hdrop_d' : drop d' K ≤ F.cost - inst.subgraphCost L := by
    rw [drop_eq_sub]
    linarith [hcombine d' hd'_nn (fun _ => le_rfl)]
  exact ⟨hd'_nn, hd'_le, hreal', hclaim_drop, hdrop_d'⟩

/-- **Claim `claim:drop`** (`main.tex:2123-2137`): contracting a minimum loss forest `L` of `K`
reduces the terminal MST cost by at least $\mathrm{gain}_T(K; c) + \mathrm{loss}(K)$. -/
theorem claim_drop (inst : SteinerInstance V) {K : Finset inst.Terminal}
    {F : inst.FullComponent K} {L : SimpleGraph V} (hL : inst.IsLossForest K F L)
    (hF_cost : F.cost = inst.fullCompCost K) (hL_cost : inst.subgraphCost L = inst.fullCompLoss K)
    {H : SimpleGraph V} {d : Sym2 inst.Terminal → ℝ}
    (hd : ∀ e, 0 ≤ d e) (hreal : RealizesWeight inst H d) :
    mtstCost d - mtstCost (lossContractWeight inst K F L hL d) ≥
      gain d inst.fullCompCost K + inst.fullCompLoss K := by
  have h := (lossContractWeight_spec inst hL hd hreal).2.2.2.1
  rw [gain_eq_sub, drop_eq_sub]
  rw [hF_cost, hL_cost] at h
  linarith

/-- Execution state of Procedure *Reduced One-Pass Loss-Contracting Heuristic*
(`main.tex:2084-2096`). -/
@[ext]
structure LossPassState (inst : SteinerInstance V) where
  /-- Current terminal edge weights $d_i$ in $G_i$. -/
  weight : Sym2 inst.Terminal → ℝ
  /-- Subgraph union $\bigcup_{j < i} \mathrm{loss}(K_j)$ of contracted loss forests. -/
  subgraph : SimpleGraph V
  /-- Total loss cost $\sum_{j < i} \mathrm{loss}(K_j)$ accumulated so far. -/
  lossBudget : ℝ

/-- Initial state of Procedure *Reduced One-Pass Loss-Contracting Heuristic* (`main.tex:2086`). -/
def initLossPassState (inst : SteinerInstance V) : LossPassState inst where
  weight := inst.termCost
  subgraph := ⊥
  lossBudget := 0

/-- Single examination step of Procedure *Reduced One-Pass Loss-Contracting Heuristic*
(`main.tex:2088-2093`): contract `loss(K)` iff `K ∈ inst.hyperedges` and
`gain(K) > (α - 1) * loss(K)`. -/
noncomputable def reducedOnePassLossStep (inst : SteinerInstance V) (hmet : inst.IsMetric)
    (α : ℝ) (s : LossPassState inst) (K : Finset inst.Terminal) : LossPassState inst := by
  classical
  exact if h : K ∈ inst.hyperedges ∧
      (α - 1) * inst.fullCompLoss K < gain s.weight inst.fullCompCost K then
    let hmin := exists_min_lossForest inst hmet h.1
    let F := Classical.choose hmin
    let L := Classical.choose (Classical.choose_spec hmin)
    have hspec := Classical.choose_spec (Classical.choose_spec hmin)
    { weight := lossContractWeight inst K F L hspec.2.1 s.weight
      subgraph := s.subgraph ⊔ L
      lossBudget := s.lossBudget + inst.fullCompLoss K }
  else s

/-- Full execution of Procedure *Reduced One-Pass Loss-Contracting Heuristic* over an arbitrary
examination order `order : List (Finset inst.Terminal)` (`main.tex:2084-2096`). -/
noncomputable def reducedOnePassLoss (inst : SteinerInstance V) (hmet : inst.IsMetric)
    (α : ℝ) (order : List (Finset inst.Terminal)) : LossPassState inst :=
  order.foldl (reducedOnePassLossStep inst hmet α) (initLossPassState inst)

/-- Loop invariant preserved by `reducedOnePassLossStep`. -/
private structure LossPassInv (inst : SteinerInstance V) (α : ℝ)
    (seen : Finset (Finset inst.Terminal)) (s : LossPassState inst) : Prop where
  weight_nonneg : ∀ e, 0 ≤ s.weight e
  realizes : RealizesWeight inst s.subgraph s.weight
  subgraph_le_budget : inst.subgraphCost s.subgraph ≤ s.lossBudget
  budget_drop : α * s.lossBudget ≤ mtstCost inst.termCost - mtstCost s.weight
  seen_bound : ∀ K ∈ seen, K ∈ inst.hyperedges →
    drop s.weight K ≤ inst.fullCompCost K + (α - 1) * inst.fullCompLoss K

private theorem lossPassInv_step (inst : SteinerInstance V) (hmet : inst.IsMetric)
    {α : ℝ} (hα : 1 < α) {seen : Finset (Finset inst.Terminal)} {s : LossPassState inst}
    (hinv : LossPassInv inst α seen s) (K : Finset inst.Terminal) :
    LossPassInv inst α (insert K seen) (reducedOnePassLossStep inst hmet α s K) := by
  classical
  dsimp only [reducedOnePassLossStep]
  split_ifs with h
  · obtain ⟨hK_mem, hgain_gt⟩ := h
    let hmin := exists_min_lossForest inst hmet hK_mem
    let F := Classical.choose hmin
    let L := Classical.choose (Classical.choose_spec hmin)
    have hspec := Classical.choose_spec (Classical.choose_spec hmin)
    obtain ⟨hF_cost, hL_lf, hL_cost, _⟩ := hspec
    obtain ⟨hw_nn, hw_le, hreal', hdrop_step, hdrop_K⟩ :=
      lossContractWeight_spec inst hL_lf hinv.weight_nonneg hinv.realizes
    have hsub_le : inst.subgraphCost (s.subgraph ⊔ L) ≤ s.lossBudget + inst.fullCompLoss K := by
      have h1 := inst.subgraphCost_sup_le s.subgraph L
      have h2 := hinv.subgraph_le_budget
      linarith
    have hbd' : α * (s.lossBudget + inst.fullCompLoss K) ≤
        mtstCost inst.termCost - mtstCost (lossContractWeight inst K F L hL_lf s.weight) := by
      have hcd := claim_drop inst hL_lf hF_cost hL_cost hinv.weight_nonneg hinv.realizes
      have hprev := hinv.budget_drop
      linarith
    refine ⟨hw_nn, hreal', hsub_le, hbd', fun M hM hM_mem => ?_⟩
    rcases Finset.mem_insert.mp hM with rfl | hM_seen
    · have hL_nn : 0 ≤ inst.fullCompLoss M := fullCompLoss_nonneg inst hmet hK_mem
      have h1 : drop (lossContractWeight inst M F L hL_lf s.weight) M ≤
          inst.fullCompCost M - inst.fullCompLoss M := by
        linarith [hdrop_K, hF_cost, hL_cost]
      dsimp only
      nlinarith
    · have hM_ne : M.Nonempty := (SteinerInstance.mem_hyperedges.mp hM_mem).1
      exact (drop_le_drop_of_le hw_nn hw_le M hM_ne).trans (hinv.seen_bound M hM_seen hM_mem)
  · refine ⟨hinv.weight_nonneg, hinv.realizes, hinv.subgraph_le_budget, hinv.budget_drop,
      fun M hM hM_mem => ?_⟩
    rcases Finset.mem_insert.mp hM with rfl | hM_seen
    · push Not at h
      have hle := h hM_mem
      rw [gain_eq_sub] at hle
      linarith
    · exact hinv.seen_bound M hM_seen hM_mem

private theorem lossPassInv_final (inst : SteinerInstance V) (hmet : inst.IsMetric)
    {α : ℝ} (hα : 1 < α) (order : List (Finset inst.Terminal)) :
    LossPassInv inst α order.toFinset (reducedOnePassLoss inst hmet α order) := by
  have hcomp : inst.graph = ⊤ := (inst.isMetric_iff.mp hmet).1
  have hinit : LossPassInv inst α ∅ (initLossPassState inst) :=
    ⟨inst.termCost_nonneg, realizesWeight_init inst hcomp,
      by simp [initLossPassState, inst.subgraphCost_bot],
      by simp [initLossPassState], by simp⟩
  have hfold : ∀ (l : List (Finset inst.Terminal)) (seen : Finset (Finset inst.Terminal))
      (s : LossPassState inst), LossPassInv inst α seen s →
      LossPassInv inst α (seen ∪ l.toFinset)
        (l.foldl (reducedOnePassLossStep inst hmet α) s) := by
    intro l
    induction l with
    | nil => intro seen s h; simpa using h
    | cons K tl ih =>
      intro seen s h
      have h1 := ih (insert K seen) (reducedOnePassLossStep inst hmet α s K)
        (lossPassInv_step inst hmet hα h K)
      have hunion : insert K seen ∪ tl.toFinset = seen ∪ (K :: tl).toFinset := by
        ext X; simp [Finset.mem_insert]
      simpa [List.foldl_cons, hunion] using h1
  simpa [reducedOnePassLoss] using hfold order ∅ (initLossPassState inst) hinit

/-- **Claim `claim:tf`** (`main.tex:2102-2121`): at termination of Procedure
*Reduced One-Pass Loss-Contracting Heuristic* with parameter $\alpha > 1$ over any order covering
`inst.hyperedges`, $c(T_f) \le \frac{1 + \alpha}{2}\,\mathrm{OPT}(\mathcal{P})$. -/
theorem claim_tf (inst : SteinerInstance V) (hmet : inst.IsMetric)
    {α : ℝ} (hα : 1 < α) (order : List (Finset inst.Terminal))
    (hcover : ∀ K ∈ inst.hyperedges, K ∈ order) :
    mtstCost (reducedOnePassLoss inst hmet α order).weight ≤ ((1 + α) / 2) * inst.optP := by
  have hfin := lossPassInv_final inst hmet hα order
  have hβ : 0 < (1 + α) / 2 := by linarith
  refine mtstCost_le_mul_optP_of_drop_le inst hfin.weight_nonneg hβ fun K hK => ?_
  have h1 := hfin.seen_bound K (List.mem_toFinset.mpr (hcover K hK)) hK
  have h2 := fullCompLoss_le_half_cost inst hmet hK
  nlinarith

/-- Parameterized integrality gap bound (`main.tex:2150-2155`): for every $\alpha > 1$ and any
examination order covering `inst.hyperedges`, Procedure *Reduced One-Pass Loss-Contracting
Heuristic* produces a Steiner tree of cost at most
$\frac{\alpha^2 + 3}{2\alpha}\,\mathrm{OPT}(\mathcal{P})$. -/
theorem theorem_loss_alpha (inst : SteinerInstance V) (hmet : inst.IsMetric)
    {α : ℝ} (hα : 1 < α) (order : List (Finset inst.Terminal))
    (hcover : ∀ K ∈ inst.hyperedges, K ∈ order) :
    ∃ T : inst.SteinerTree,
      T.cost ≤ ((α ^ 2 + 3) / (2 * α)) * inst.optP := by
  have hfin := lossPassInv_final inst hmet hα order
  set sf := reducedOnePassLoss inst hmet α order
  obtain ⟨T, hT_le⟩ := exists_steinerTree_of_realizesWeight inst hfin.realizes
  refine ⟨T, ?_⟩
  have hα_pos : 0 < α := by linarith
  have htf := claim_tf inst hmet hα order hcover
  have hmtst2 := mtst_le_two_optP inst hmet
  have hbud_le : sf.lossBudget ≤ (mtstCost inst.termCost - mtstCost sf.weight) / α := by
    rw [le_div_iff₀ hα_pos]; linarith [hfin.budget_drop]
  have h1 : T.cost ≤ (1 / α) * mtstCost inst.termCost + ((α - 1) / α) * mtstCost sf.weight := by
    have hsub := hfin.subgraph_le_budget
    have halg : mtstCost sf.weight + (mtstCost inst.termCost - mtstCost sf.weight) / α =
        (1 / α) * mtstCost inst.termCost + ((α - 1) / α) * mtstCost sf.weight := by
      field_simp [ne_of_gt hα_pos]; ring
    linarith
  have h2 : (1 / α) * mtstCost inst.termCost ≤ (1 / α) * (2 * inst.optP) :=
    mul_le_mul_of_nonneg_left hmtst2 (by positivity)
  have h3 : ((α - 1) / α) * mtstCost sf.weight ≤
      ((α - 1) / α) * (((1 + α) / 2) * inst.optP) :=
    mul_le_mul_of_nonneg_left htf (div_nonneg (by linarith) (le_of_lt hα_pos))
  have h4 : (1 / α) * (2 * inst.optP) + ((α - 1) / α) * (((1 + α) / 2) * inst.optP) =
      ((α ^ 2 + 3) / (2 * α)) * inst.optP := by
    field_simp [ne_of_gt hα_pos]; ring
  linarith

/-- **$\sqrt{3}$ Integrality Gap Theorem** (`main.tex:2140-2157`): on any complete metric Steiner
tree instance, Procedure *Reduced One-Pass Loss-Contracting Heuristic* (at $\alpha = \sqrt{3}$)
yields a Steiner tree of cost at most $\sqrt{3}\,\mathrm{OPT}(\mathcal{P})$. -/
theorem theorem_sqrt3 (inst : SteinerInstance V) (hmet : inst.IsMetric) :
    ∃ T : inst.SteinerTree, T.cost ≤ Real.sqrt 3 * inst.optP := by
  have hα : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  obtain ⟨T, hT_le⟩ := theorem_loss_alpha inst hmet hα inst.hyperedges.toList
    (fun K hK => Finset.mem_toList.mpr hK)
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 3 := by linarith
  have hcoeff : ((Real.sqrt 3) ^ 2 + 3) / (2 * Real.sqrt 3) = Real.sqrt 3 := by
    rw [hsq]
    have hne : Real.sqrt 3 ≠ 0 := ne_of_gt hpos
    field_simp [hne]
    nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rw [hcoeff] at hT_le
  exact ⟨T, hT_le⟩

end LossContracting

/-! ### Unconditional non-degenerate joint-hypothesis witnesses -/

section NonVacuityWitnesses

/-- Non-degenerate uniformly quasibipartite complete metric instance on `Fin 4` with 3 terminals
`{0, 1, 2}` and 1 Steiner vertex `3` (terminal-terminal edges cost `2`, Steiner-terminal edges cost
`1`), witnessing joint non-vacuity of `theorem_uniformly`, `theorem_uniformly_bidirected`,
`all_lps_eq_of_quasibipartite`, `theorem_bound1828`, and `theorem_sqrt3`. -/
theorem witness_uniformlyQuasibipartite :
    ∃ inst : SteinerInstance (Fin 4),
      inst.IsUniformlyQuasibipartite ∧ inst.IsMetric ∧
      inst.terminals.card = 3 ∧ ∃ s : Fin 4, s ∉ inst.terminals := by
  let R : Finset (Fin 4) := {0, 1, 2}
  let c : Sym2 (Fin 4) → ℝ :=
    Sym2.lift ⟨fun u v => if u = v then 0 else if u = 3 ∨ v = 3 then 1 else 2,
      fun u v => by dsimp only; by_cases h : u = v <;> simp [h, eq_comm, or_comm]⟩
  have hc_nn : ∀ e : Sym2 (Fin 4), 0 ≤ c e := fun e => by
    induction e using Sym2.ind with
    | _ u v => simp only [c, Sym2.lift_mk]; split_ifs <;> norm_num
  have hconn : ∀ u ∈ R, ∀ v ∈ R, (⊤ : SimpleGraph (Fin 4)).Reachable u v := fun u _ v _ =>
    top_connected u v
  let inst : SteinerInstance (Fin 4) :=
    { graph := ⊤
      terminals := R
      root := 0
      root_mem := by simp [R]
      cost := c
      cost_nonneg := hc_nn
      connected := hconn }
  refine ⟨inst, ?_, ?_, show R.card = 3 by decide, ⟨3, show (3 : Fin 4) ∉ R by decide⟩⟩
  · rw [inst.isUniformlyQuasibipartite_iff]
    refine ⟨?_, fun s hs => ⟨1, by norm_num, fun u hu => ?_⟩⟩
    · rw [inst.isQuasibipartite_iff]
      intro u v huv
      have hne : u ≠ v := (⊤ : SimpleGraph (Fin 4)).ne_of_adj huv
      fin_cases u <;> fin_cases v <;> simp_all [inst, R]
    · have hs3 : s = 3 := by fin_cases s <;> simp_all [inst, R]
      have hne : s ≠ u := (⊤ : SimpleGraph (Fin 4)).ne_of_adj hu
      subst hs3
      simp [inst, c, hne]
  · rw [inst.isMetric_iff]
    refine ⟨rfl, fun u => by simp [inst, c], fun u v w => ?_⟩
    simp only [inst, c, Sym2.lift_mk]
    fin_cases u <;> fin_cases v <;> fin_cases w <;> norm_num

/-- Non-degenerate complete metric gainless instance on `Fin 4` with 3 terminals `{0, 1, 2}` and
1 Steiner vertex `3` (all distinct edges cost `1`), witnessing joint non-vacuity of
`optP_eq_mtst_of_gainless` (`thm:locopt`). -/
theorem witness_gainless_metric :
    ∃ inst : SteinerInstance (Fin 4),
      inst.IsMetric ∧ IsGainless inst.termCost inst.hyperedges inst.fullCompCost ∧
      inst.terminals.card = 3 ∧ ∃ s : Fin 4, s ∉ inst.terminals := by
  classical
  let R : Finset (Fin 4) := {0, 1, 2}
  let c : Sym2 (Fin 4) → ℝ :=
    Sym2.lift ⟨fun u v => if u = v then 0 else 1,
      fun u v => by dsimp only; by_cases h : u = v <;> simp [h, eq_comm]⟩
  have hc_nn : ∀ e : Sym2 (Fin 4), 0 ≤ c e := fun e => by
    induction e using Sym2.ind with | _ u v => simp only [c, Sym2.lift_mk]; split_ifs <;> norm_num
  let inst : SteinerInstance (Fin 4) :=
    { graph := ⊤
      terminals := R
      root := 0
      root_mem := by simp [R]
      cost := c
      cost_nonneg := hc_nn
      connected := fun u _ v _ => top_connected u v }
  have : Nonempty inst.Terminal := ⟨inst.rootTerm⟩
  refine ⟨inst, ?_, ?_, show R.card = 3 by decide, ⟨3, show (3 : Fin 4) ∉ R by decide⟩⟩
  · rw [inst.isMetric_iff]
    refine ⟨rfl, fun u => by simp [inst, c], fun u v w => ?_⟩
    simp only [inst, c, Sym2.lift_mk]
    fin_cases u <;> fin_cases v <;> fin_cases w <;> norm_num
  · rw [isGainless_iff]
    intro K hK
    obtain ⟨hK_ne, hF_ne⟩ := SteinerInstance.mem_hyperedges.mp hK
    obtain ⟨F, hF_cost, _⟩ := inst.exists_min_fullComponent hF_ne
    -- Lower bound: `F.cost = F.tree.edgeFinset.card = F.verts.card - 1 ≥ K.card - 1`.
    have hF_card : F.tree.edgeFinset.card + 1 = F.verts.card := by
      have htree := (SimpleGraph.isTree_iff_connected_and_card.mp F.isTree).2
      have hbij : (F.tree.induce (F.verts : Set (Fin 4))).edgeFinset.card =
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
      rw [Nat.card_coe_set_eq, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
        Nat.card_coe_set_eq, Set.ncard_coe_finset, hbij] at htree
      exact htree
    have hK_le_V : K.card ≤ F.verts.card := by
      rw [← inst.card_liftTermSet K]
      exact Finset.card_le_card F.liftTermSet_subset_verts
    have hCK_ge : ((K.card - 1 : ℕ) : ℝ) ≤ inst.fullCompCost K := by
      rw [← hF_cost, SteinerInstance.FullComponent.cost_eq_subgraphCost, inst.subgraphCost_eq_sum]
      have hsum : ∑ e ∈ F.tree.edgeFinset, inst.cost e = (F.tree.edgeFinset.card : ℝ) := by
        calc ∑ e ∈ F.tree.edgeFinset, inst.cost e
            = ∑ _e ∈ F.tree.edgeFinset, (1 : ℝ) := by
                refine Finset.sum_congr rfl fun e he => ?_
                rw [SimpleGraph.mem_edgeFinset] at he
                induction e using Sym2.ind with
                | _ u v =>
                  have hne : u ≠ v := F.tree.ne_of_adj he
                  simp [inst, c, hne]
          _ = (F.tree.edgeFinset.card : ℝ) := by simp
      rw [hsum]
      exact_mod_cast (by omega : K.card - 1 ≤ F.tree.edgeFinset.card)
    -- Upper bound: `drop inst.termCost K ≤ K.card - 1` via a star spanning `K`.
    obtain ⟨t₀, ht₀⟩ := hK_ne
    let starK : SimpleGraph inst.Terminal :=
      { Adj := fun a b => (a = t₀ ∧ b ∈ K.erase t₀) ∨ (b = t₀ ∧ a ∈ K.erase t₀)
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun a h => by
          rcases h with ⟨rfl, ha⟩ | ⟨rfl, ha⟩ <;> exact (Finset.mem_erase.mp ha).1 rfl⟩ }
    obtain ⟨Tc, hTc, hTc_eq⟩ := exists_isMST_top (contractWeight inst.termCost K)
    let Tc' : SimpleGraph inst.Terminal :=
      { Adj := fun u v => Tc.Adj u v ∧ ¬(u ∈ K ∧ v ∈ K)
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨Tc.adj_symm h1, fun ⟨hv, hu⟩ => h2 ⟨hu, hv⟩⟩⟩
        loopless := ⟨fun _ ⟨h1, _⟩ => Tc.loopless.irrefl _ h1⟩ }
    let Htot : SimpleGraph inst.Terminal := Tc' ⊔ starK
    have hHtot_conn : Htot.Connected := by
      refine SimpleGraph.Connected.mk fun x y => ?_
      obtain ⟨w⟩ := hTc.1.2.connected x y
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b d hab _ ih =>
        have hab_r : Htot.Reachable a b := by
          by_cases hK_ab : a ∈ K ∧ b ∈ K
          · have hto0 : ∀ z ∈ K, starK.Reachable t₀ z := fun z hz => by
              by_cases hz0 : z = t₀
              · exact hz0 ▸ SimpleGraph.Reachable.refl _
              · exact SimpleGraph.Adj.reachable (G := starK)
                  (Or.inl ⟨rfl, Finset.mem_erase.mpr ⟨hz0, hz⟩⟩)
            exact ((hto0 a hK_ab.1).symm.trans (hto0 b hK_ab.2)).mono le_sup_right
          · have hadj : Htot.Adj a b := Or.inl ⟨hab, hK_ab⟩
            exact hadj.reachable
        exact hab_r.trans ih
    have hdrop_le : drop inst.termCost K ≤ ((K.card - 1 : ℕ) : ℝ) := by
      have hmtst_le : mtstCost inst.termCost ≤
          mtstCost (contractWeight inst.termCost K) + ((K.card - 1 : ℕ) : ℝ) := by
        refine (mtstCost_le_of_connected inst.termCost_nonneg hHtot_conn).trans ?_
        rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
        have hsub : Htot.edgeFinset ⊆ Tc'.edgeFinset ∪ starK.edgeFinset := by
          intro e he
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_sup] at he
          exact Finset.mem_union.mpr (by simpa [SimpleGraph.mem_edgeFinset] using he)
        have h1 : ∑ e ∈ Htot.edgeFinset, inst.termCost e ≤
            (∑ e ∈ Tc'.edgeFinset, inst.termCost e) +
              (∑ e ∈ starK.edgeFinset, inst.termCost e) := by
          have ha := Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => inst.termCost_nonneg e
          have hb := Finset.sum_union_inter (s₁ := Tc'.edgeFinset) (s₂ := starK.edgeFinset)
            (f := inst.termCost)
          have hc : 0 ≤ ∑ e ∈ Tc'.edgeFinset ∩ starK.edgeFinset, inst.termCost e :=
            Finset.sum_nonneg fun e _ => inst.termCost_nonneg e
          linarith
        have hTc'_le : ∑ e ∈ Tc'.edgeFinset, inst.termCost e ≤
            mtstCost (contractWeight inst.termCost K) := by
          rw [← hTc_eq, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
          calc ∑ e ∈ Tc'.edgeFinset, inst.termCost e
              = ∑ e ∈ Tc'.edgeFinset, contractWeight inst.termCost K e := by
                refine Finset.sum_congr rfl fun e he => ?_
                rw [SimpleGraph.mem_edgeFinset] at he
                induction e using Sym2.ind with
                | _ u v => simp only [contractWeight_mk, he.2, ↓reduceIte]
            _ ≤ ∑ e ∈ Tc.edgeFinset, contractWeight inst.termCost K e := by
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_
                  (fun e _ _ => contractWeight_nonneg inst.termCost_nonneg K e)
                intro e he; rw [SimpleGraph.mem_edgeFinset] at he ⊢
                induction e using Sym2.ind with | _ u v => exact he.1
        have hstar_le : ∑ e ∈ starK.edgeFinset, inst.termCost e ≤ ((K.card - 1 : ℕ) : ℝ) := by
          have hsub_s : starK.edgeFinset ⊆ (K.erase t₀).image fun t => s(t₀, t) := by
            intro e he
            rw [SimpleGraph.mem_edgeFinset] at he
            induction e using Sym2.ind with
            | _ a b =>
              rcases he with ⟨rfl, hb⟩ | ⟨rfl, ha⟩
              · exact Finset.mem_image.mpr ⟨b, hb, rfl⟩
              · exact Finset.mem_image.mpr ⟨a, ha, Sym2.eq_swap⟩
          calc ∑ e ∈ starK.edgeFinset, inst.termCost e
              ≤ ∑ e ∈ (K.erase t₀).image fun t => s(t₀, t), inst.termCost e :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_s fun e _ _ => inst.termCost_nonneg e
            _ ≤ ∑ t ∈ K.erase t₀, inst.termCost s(t₀, t) :=
                Finset.sum_image_le_of_nonneg fun t _ => inst.termCost_nonneg _
            _ ≤ ∑ _t ∈ K.erase t₀, (1 : ℝ) := by
                refine Finset.sum_le_sum fun t _ => ?_
                rw [inst.termCost_mk]; simp only [inst, c, Sym2.lift_mk]
                split_ifs <;> norm_num
            _ = ((K.card - 1 : ℕ) : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem ht₀]
        linarith
      rw [drop_eq_sub]; linarith
    exact hdrop_le.trans hCK_ge

end NonVacuityWitnesses

end Papers.arxiv_0910_0281
