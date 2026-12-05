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

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Cascading Viral Marketing Pricing Model

This module formalizes the synchronous cascading pricing game on a finite undirected social network
from Section 2 (`sec:model`, Problem 1 `\label{problem:strategy}`) of Arthur, Motwani, Sharma, and
Xu, *"Pricing strategies for viral marketing on Social Networks"* (`arXiv:0902.3485`).

## Main definitions

* `Papers.arxiv_0902_3485.AdaptiveStrategy`, `Papers.arxiv_0902_3485.NonAdaptiveStrategy`:
  history-dependent and static pricing strategies on a finite vertex set.
* `Papers.arxiv_0902_3485.BuyerModel`: abstract buyer decision model on finite simple graphs
  supporting price-0 guaranteed adoption and measurable per-round purchase rules.
* `Papers.arxiv_0902_3485.cascadeState`, `Papers.arxiv_0902_3485.finalActive`,
  `Papers.arxiv_0902_3485.vertexRevenue`, `Papers.arxiv_0902_3485.totalRevenue`,
  `Papers.arxiv_0902_3485.expectedVertexRevenue`, `Papers.arxiv_0902_3485.expectedRevenue`,
  `Papers.arxiv_0902_3485.expectedNetProfit`: synchronous cascade dynamics and expected revenue /
  cashback-adjusted net profit.
* `Papers.arxiv_0902_3485.optAdaptiveRevenue`, `Papers.arxiv_0902_3485.optNonAdaptiveRevenue`:
  suprema of expected revenue over adaptive and non-adaptive strategies.
* `Papers.arxiv_0902_3485.IsPathSegment`, `Papers.arxiv_0902_3485.FreeReachable`,
  `Papers.arxiv_0902_3485.HasModelComplexity`, `Papers.arxiv_0902_3485.modelComplexity`:
  induced degree-`≤ 2` path segments, deterministic free-adoption reachability, and the
  five-condition model complexity `L / ((1 - f) * c * q)`.

## Main results

* `Papers.arxiv_0902_3485.cascadeState_frontier_eq_empty_card`: the cascade quiesces within
  `Fintype.card V` rounds.
* `Papers.arxiv_0902_3485.integrable_vertexRevenue`,
  `Papers.arxiv_0902_3485.integrable_totalRevenue`: measurability and Bochner integrability of
  every adaptive strategy's revenue.
* `Papers.arxiv_0902_3485.mem_finalActive_of_freeReachable`: vertices reachable from the seed set
  through free-priced nodes adopt with probability `1`.
* `Papers.arxiv_0902_3485.expectedNetProfit_ge_of_cashback`: setting cashback `r = z * r₀`
  preserves at least a `1 - z` fraction of zero-cashback expected revenue.
-/

public section

namespace Papers.arxiv_0902_3485

open MeasureTheory

universe u

/-! ### Strategies and Abstract Buyer Decision Models -/

/-- An adaptive seller strategy chooses an offer action for each vertex based on the sequence of
active sets observed so far (most recent active set at the head of the list). -/
abbrev AdaptiveStrategy (V : Type u) (Action : Type) : Type u :=
  List (Finset V) → V → Action

/-- A non-adaptive seller strategy commits to a fixed action for each vertex before the cascade
begins. -/
abbrev NonAdaptiveStrategy (V : Type u) (Action : Type) : Type u :=
  V → Action

/-- Lift a non-adaptive strategy to an adaptive strategy that ignores history. -/
@[expose] def NonAdaptiveStrategy.toAdaptive {V : Type u} {Action : Type}
    (σ : NonAdaptiveStrategy V Action) : AdaptiveStrategy V Action :=
  fun _ ↦ σ

theorem NonAdaptiveStrategy.toAdaptive_apply {V : Type u} {Action : Type}
    (σ : NonAdaptiveStrategy V Action) (hist : List (Finset V)) (v : V) :
    σ.toAdaptive hist v = σ v := rfl

/-- An abstract buyer decision model `M` (`main.tex:348-376`) defined uniformly across finite simple
graphs. Prices lie in `[0, 1]`, there is a price-`0` free offer that is always accepted upon
recommendation, and per-round purchase predicates are measurable on a probability space `Sample V`.
-/
structure BuyerModel where
  /-- Type of seller offer actions (e.g. prices or acceptance probabilities in `[0, 1]`). -/
  Action : Type
  /-- Price paid by a buyer who accepts action `a`. -/
  price : Action → ℝ
  /-- Prices are nonnegative. -/
  price_nonneg : ∀ a, 0 ≤ price a
  /-- No buyer ever pays more than full price `1` (Condition 2). -/
  price_le_one : ∀ a, price a ≤ 1
  /-- The free offer action with price `0`. -/
  freeAction : Action
  /-- The free offer action has price `0`. -/
  price_freeAction : price freeAction = 0
  /-- Sample space carrying all buyer randomness for a network on vertex type `V`. -/
  Sample : ∀ (V : Type u) [Fintype V], Type u
  /-- Measurable structure on `Sample V`. -/
  instMeasurableSpace : ∀ (V : Type u) [Fintype V], MeasurableSpace (Sample V)
  /-- Underlying probability measure on `Sample V`. -/
  sampleMeasure : ∀ (V : Type u) [Fintype V],
    @Measure (Sample V) (instMeasurableSpace V)
  /-- `sampleMeasure V` is a probability measure. -/
  instIsProbabilityMeasure : ∀ (V : Type u) [Fintype V],
    @IsProbabilityMeasure (Sample V) (instMeasurableSpace V) (sampleMeasure V)
  /-- Deterministic purchase rule for vertex `v` given realization `ω`, currently active set
  `active`, newly active recommending frontier `frontier`, and offered action `a`. -/
  accepts : ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    V → Sample V → Finset V → Finset V → Action → Prop
  /-- Each one-round purchase event is measurable in `ω`. -/
  measurableSet_accepts : ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) (active frontier : Finset V) (a : Action),
    @MeasurableSet (Sample V) (instMeasurableSpace V)
      {ω : Sample V | accepts G v ω active frontier a}
  /-- Condition 3: any node receiving a recommendation at `freeAction` always adopts. -/
  accepts_free : ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) (ω : Sample V) (active frontier : Finset V),
    (∃ u ∈ frontier, G.Adj u v) → accepts G v ω active frontier freeAction

attribute [instance] BuyerModel.instMeasurableSpace BuyerModel.instIsProbabilityMeasure

/-! ### Synchronous Cascade Dynamics -/

/-- State of the synchronous viral marketing cascade after `t` rounds on vertex type `V`. -/
@[ext]
structure CascadeState (V : Type u) where
  /-- Set of vertices that have adopted the product so far (`S^t`). -/
  active : Finset V
  /-- Set of vertices that newly adopted in the most recent round (or `S^0` at `t = 0`). -/
  frontier : Finset V
  /-- History of active sets `[S^t, ..., S^0]` observed by an adaptive seller. -/
  history : List (Finset V)
  /-- Revenue collected from each vertex up to the current round. -/
  rev : V → ℝ

section Cascade

variable (M : BuyerModel.{u}) {V : Type u} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Set of inactive vertices receiving at least one recommendation from `frontier` (`N^{t-1}`). -/
def offeredSet (active frontier : Finset V) : Finset V :=
  Finset.univ.filter fun v ↦ v ∉ active ∧ ∃ u ∈ frontier, G.Adj u v

theorem mem_offeredSet {active frontier : Finset V} {v : V} :
    v ∈ offeredSet G active frontier ↔ v ∉ active ∧ ∃ u ∈ frontier, G.Adj u v := by
  simp [offeredSet]

/-- One synchronous step of the cascading pricing process. -/
noncomputable def cascadeStep (π : AdaptiveStrategy V M.Action) (ω : M.Sample V)
    (st : CascadeState V) : CascadeState V := by
  classical
  let offered := offeredSet G st.active st.frontier
  let newlyActive := offered.filter fun v ↦ M.accepts G v ω st.active st.frontier (π st.history v)
  let active' := st.active ∪ newlyActive
  exact
    { active := active'
      frontier := newlyActive
      history := active' :: st.history
      rev := fun v ↦ if v ∈ newlyActive then M.price (π st.history v) else st.rev v }

/-- Cascade state after `t` synchronous rounds starting from seed set `S₀`. -/
noncomputable def cascadeState (S₀ : Finset V) (π : AdaptiveStrategy V M.Action)
    (ω : M.Sample V) : ℕ → CascadeState V
  | 0 => { active := S₀, frontier := S₀, history := [S₀], rev := fun _ ↦ 0 }
  | t + 1 => cascadeStep M G π ω (cascadeState S₀ π ω t)

theorem cascadeState_zero (S₀ : Finset V) (π : AdaptiveStrategy V M.Action) (ω : M.Sample V) :
    cascadeState M G S₀ π ω 0 =
      { active := S₀, frontier := S₀, history := [S₀], rev := fun _ ↦ 0 } := by rfl

theorem cascadeState_succ (S₀ : Finset V) (π : AdaptiveStrategy V M.Action) (ω : M.Sample V)
    (t : ℕ) :
    cascadeState M G S₀ π ω (t + 1) = cascadeStep M G π ω (cascadeState M G S₀ π ω t) := by rfl

theorem mem_cascadeStep_frontier {π : AdaptiveStrategy V M.Action} {ω : M.Sample V}
    {st : CascadeState V} {v : V} :
    v ∈ (cascadeStep M G π ω st).frontier ↔
      v ∉ st.active ∧ (∃ u ∈ st.frontier, G.Adj u v) ∧
        M.accepts G v ω st.active st.frontier (π st.history v) := by
  classical
  simp [cascadeStep, offeredSet, and_assoc]

theorem cascadeStep_active (π : AdaptiveStrategy V M.Action) (ω : M.Sample V)
    (st : CascadeState V) :
    (cascadeStep M G π ω st).active = st.active ∪ (cascadeStep M G π ω st).frontier := by
  classical
  rfl

theorem cascadeStep_history (π : AdaptiveStrategy V M.Action) (ω : M.Sample V)
    (st : CascadeState V) :
    (cascadeStep M G π ω st).history = (cascadeStep M G π ω st).active :: st.history := by
  classical
  rfl

theorem cascadeStep_rev (π : AdaptiveStrategy V M.Action) (ω : M.Sample V)
    (st : CascadeState V) (v : V) :
    (cascadeStep M G π ω st).rev v =
      if v ∈ (cascadeStep M G π ω st).frontier then M.price (π st.history v) else st.rev v := by
  classical
  dsimp only [cascadeStep]
  exact if_congr Iff.rfl rfl rfl

theorem subset_cascadeStep_active (π : AdaptiveStrategy V M.Action) (ω : M.Sample V)
    (st : CascadeState V) : st.active ⊆ (cascadeStep M G π ω st).active := by
  rw [cascadeStep_active]
  exact Finset.subset_union_left

theorem disjoint_cascadeStep_frontier (π : AdaptiveStrategy V M.Action) (ω : M.Sample V)
    (st : CascadeState V) : Disjoint st.active (cascadeStep M G π ω st).frontier := by
  rw [Finset.disjoint_left]
  intro v hv hvf
  exact ((mem_cascadeStep_frontier M G).mp hvf).1 hv

theorem cascadeState_active_mono (S₀ : Finset V) (π : AdaptiveStrategy V M.Action)
    (ω : M.Sample V) : Monotone (fun t ↦ (cascadeState M G S₀ π ω t).active) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  rw [cascadeState_succ]
  exact subset_cascadeStep_active M G π ω _

theorem seed_subset_cascadeState_active (S₀ : Finset V) (π : AdaptiveStrategy V M.Action)
    (ω : M.Sample V) (t : ℕ) : S₀ ⊆ (cascadeState M G S₀ π ω t).active :=
  cascadeState_active_mono M G S₀ π ω (Nat.zero_le t)

theorem cascadeState_frontier_subset_active (S₀ : Finset V) (π : AdaptiveStrategy V M.Action)
    (ω : M.Sample V) (t : ℕ) :
    (cascadeState M G S₀ π ω t).frontier ⊆ (cascadeState M G S₀ π ω t).active := by
  cases t with
  | zero => exact Finset.Subset.rfl
  | succ t =>
    rw [cascadeState_succ, cascadeStep_active]
    exact Finset.subset_union_right

theorem cascadeState_frontier_eq_empty_of_empty (S₀ : Finset V) (π : AdaptiveStrategy V M.Action)
    (ω : M.Sample V) {t : ℕ} (h : (cascadeState M G S₀ π ω t).frontier = ∅) :
    (cascadeState M G S₀ π ω (t + 1)).frontier = ∅ := by
  ext v
  simp only [cascadeState_succ, mem_cascadeStep_frontier, h, Finset.notMem_empty, false_and,
    exists_false, and_false]

theorem cascadeState_frontier_disjoint {S₀ : Finset V} {π : AdaptiveStrategy V M.Action}
    {ω : M.Sample V} {s t : ℕ} (hst : s < t) :
    Disjoint (cascadeState M G S₀ π ω s).frontier (cascadeState M G S₀ π ω t).frontier := by
  cases t with
  | zero => omega
  | succ t =>
    have hsle : s ≤ t := Nat.lt_succ_iff.mp hst
    have hsub : (cascadeState M G S₀ π ω s).frontier ⊆ (cascadeState M G S₀ π ω t).active :=
      (cascadeState_frontier_subset_active M G S₀ π ω s).trans
        (cascadeState_active_mono M G S₀ π ω hsle)
    rw [cascadeState_succ]
    exact (disjoint_cascadeStep_frontier M G π ω _).mono_left hsub

theorem card_cascadeState_active_ge_of_frontier_nonempty (S₀ : Finset V)
    (π : AdaptiveStrategy V M.Action) (ω : M.Sample V) :
    ∀ t : ℕ, (cascadeState M G S₀ π ω t).frontier.Nonempty →
      t + 1 ≤ (cascadeState M G S₀ π ω t).active.card
  | 0, hne => by
    simpa [cascadeState_zero] using hne.card_pos
  | t + 1, hne => by
    have hne_prev : (cascadeState M G S₀ π ω t).frontier.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have := cascadeState_frontier_eq_empty_of_empty M G S₀ π ω hempty
      rw [this] at hne
      exact Finset.not_nonempty_empty hne
    have ih := card_cascadeState_active_ge_of_frontier_nonempty S₀ π ω t hne_prev
    have hcard_union : (cascadeState M G S₀ π ω (t + 1)).active.card =
        (cascadeState M G S₀ π ω t).active.card + (cascadeState M G S₀ π ω (t + 1)).frontier.card :=
      by
      rw [cascadeState_succ, cascadeStep_active,
        Finset.card_union_of_disjoint (disjoint_cascadeStep_frontier M G π ω _)]
    have hpos := hne.card_pos
    omega

/-- The cascade quiesces in at most `Fintype.card V` rounds: the frontier at step `Fintype.card V`
is always empty. -/
theorem cascadeState_frontier_eq_empty_card (S₀ : Finset V) (π : AdaptiveStrategy V M.Action)
    (ω : M.Sample V) :
    (cascadeState M G S₀ π ω (Fintype.card V)).frontier = ∅ := by
  by_contra hne
  have hne' : (cascadeState M G S₀ π ω (Fintype.card V)).frontier.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr hne
  have hge := card_cascadeState_active_ge_of_frontier_nonempty M G S₀ π ω (Fintype.card V) hne'
  have hle := Finset.card_le_univ (cascadeState M G S₀ π ω (Fintype.card V)).active
  omega

/-- If two sample realizations agree on the local acceptance predicate for every offered vertex at
every step `s < t`, then their cascade states agree identically at step `t`. -/
theorem cascadeState_eq_of_accepts_congr {S₀ : Finset V} {π : AdaptiveStrategy V M.Action}
    {ω₁ ω₂ : M.Sample V} {t : ℕ}
    (hagree : ∀ s < t, ∀ v ∈ offeredSet G (cascadeState M G S₀ π ω₁ s).active
        (cascadeState M G S₀ π ω₁ s).frontier,
      M.accepts G v ω₁ (cascadeState M G S₀ π ω₁ s).active (cascadeState M G S₀ π ω₁ s).frontier
          (π (cascadeState M G S₀ π ω₁ s).history v) ↔
        M.accepts G v ω₂ (cascadeState M G S₀ π ω₁ s).active (cascadeState M G S₀ π ω₁ s).frontier
          (π (cascadeState M G S₀ π ω₁ s).history v)) :
    cascadeState M G S₀ π ω₁ t = cascadeState M G S₀ π ω₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hprev : cascadeState M G S₀ π ω₁ t = cascadeState M G S₀ π ω₂ t :=
      ih fun s hs ↦ hagree s (Nat.lt_succ_of_lt hs)
    have hstep_fr : (cascadeState M G S₀ π ω₁ (t + 1)).frontier =
        (cascadeState M G S₀ π ω₂ (t + 1)).frontier := by
      ext v
      simp only [cascadeState_succ, mem_cascadeStep_frontier, ← hprev]
      constructor
      · rintro ⟨hna, hoff, hacc⟩
        refine ⟨hna, hoff, (hagree t (Nat.lt_succ_self t) v ?_).mp hacc⟩
        exact (mem_offeredSet G).mpr ⟨hna, hoff⟩
      · rintro ⟨hna, hoff, hacc⟩
        refine ⟨hna, hoff, (hagree t (Nat.lt_succ_self t) v ?_).mpr hacc⟩
        exact (mem_offeredSet G).mpr ⟨hna, hoff⟩
    apply CascadeState.ext
    · rw [cascadeState_succ, cascadeStep_active, cascadeState_succ, cascadeStep_active,
        ← cascadeState_succ, ← cascadeState_succ, hprev, hstep_fr]
    · exact hstep_fr
    · rw [cascadeState_succ, cascadeStep_history, cascadeStep_active,
        cascadeState_succ, cascadeStep_history, cascadeStep_active,
        ← cascadeState_succ, ← cascadeState_succ, hprev, hstep_fr]
    · funext x
      rw [cascadeState_succ, cascadeStep_rev, cascadeState_succ, cascadeStep_rev,
        ← cascadeState_succ, ← cascadeState_succ, hprev, hstep_fr]

theorem cascadeState_rev_nonneg (S₀ : Finset V) (π : AdaptiveStrategy V M.Action)
    (ω : M.Sample V) (t : ℕ) (v : V) :
    0 ≤ (cascadeState M G S₀ π ω t).rev v := by
  induction t with
  | zero => simp [cascadeState_zero]
  | succ t ih =>
    rw [cascadeState_succ, cascadeStep_rev]
    split_ifs
    · exact M.price_nonneg _
    · exact ih

theorem cascadeState_rev_le_one (S₀ : Finset V) (π : AdaptiveStrategy V M.Action)
    (ω : M.Sample V) (t : ℕ) (v : V) :
    (cascadeState M G S₀ π ω t).rev v ≤ 1 := by
  induction t with
  | zero => simp [cascadeState_zero]
  | succ t ih =>
    rw [cascadeState_succ, cascadeStep_rev]
    split_ifs
    · exact M.price_le_one _
    · exact ih

theorem cascadeState_rev_eq_zero_of_notMem_active (S₀ : Finset V) (π : AdaptiveStrategy V M.Action)
    (ω : M.Sample V) (t : ℕ) {v : V} (hv : v ∉ (cascadeState M G S₀ π ω t).active) :
    (cascadeState M G S₀ π ω t).rev v = 0 := by
  induction t with
  | zero => simp [cascadeState_zero]
  | succ t ih =>
    rw [cascadeState_succ, cascadeStep_active, Finset.mem_union, not_or] at hv
    rw [cascadeState_succ, cascadeStep_rev, ite_eq_right hv.2]
    exact ih hv.1

theorem cascadeState_rev_eq_zero_of_mem_seed (S₀ : Finset V) (π : AdaptiveStrategy V M.Action)
    (ω : M.Sample V) (t : ℕ) {v : V} (hv : v ∈ S₀) :
    (cascadeState M G S₀ π ω t).rev v = 0 := by
  induction t with
  | zero => simp [cascadeState_zero]
  | succ t ih =>
    have hact : v ∈ (cascadeState M G S₀ π ω t).active :=
      seed_subset_cascadeState_active M G S₀ π ω t hv
    have hnf : v ∉ (cascadeStep M G π ω (cascadeState M G S₀ π ω t)).frontier := by
      intro hf
      exact Finset.disjoint_left.mp (disjoint_cascadeStep_frontier M G π ω _) hact hf
    rw [cascadeState_succ, cascadeStep_rev, ite_eq_right hnf]
    exact ih

theorem cascadeState_rev_eq_of_mem_active {S₀ : Finset V} {π : AdaptiveStrategy V M.Action}
    {ω : M.Sample V} {t : ℕ} {v : V} (hv : v ∈ (cascadeState M G S₀ π ω t).active) :
    ∀ s ≥ t, (cascadeState M G S₀ π ω s).rev v = (cascadeState M G S₀ π ω t).rev v := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hact : v ∈ (cascadeState M G S₀ π ω k).active :=
      cascadeState_active_mono M G S₀ π ω hk hv
    have hnf : v ∉ (cascadeStep M G π ω (cascadeState M G S₀ π ω k)).frontier := by
      intro hf
      exact Finset.disjoint_left.mp (disjoint_cascadeStep_frontier M G π ω _) hact hf
    rw [cascadeState_succ, cascadeStep_rev, ite_eq_right hnf, ih]

/-- Final active set after quiescence (`t = Fintype.card V`). -/
@[expose] noncomputable def finalActive (S₀ : Finset V) (π : AdaptiveStrategy V M.Action)
    (ω : M.Sample V) : Finset V :=
  (cascadeState M G S₀ π ω (Fintype.card V)).active

/-- Realized revenue collected from vertex `v` over the full cascade. -/
@[expose] noncomputable def vertexRevenue (S₀ : Finset V) (π : AdaptiveStrategy V M.Action)
    (ω : M.Sample V) (v : V) : ℝ :=
  (cascadeState M G S₀ π ω (Fintype.card V)).rev v

theorem vertexRevenue_eq_cascadeState_rev (S₀ : Finset V) (π : AdaptiveStrategy V M.Action)
    (ω : M.Sample V) (v : V) :
    vertexRevenue M G S₀ π ω v = (cascadeState M G S₀ π ω (Fintype.card V)).rev v := rfl

/-- Total realized revenue collected across all vertices over the full cascade. -/
@[expose] noncomputable def totalRevenue (S₀ : Finset V) (π : AdaptiveStrategy V M.Action)
    (ω : M.Sample V) : ℝ :=
  ∑ v : V, vertexRevenue M G S₀ π ω v

theorem totalRevenue_eq_sum (S₀ : Finset V) (π : AdaptiveStrategy V M.Action) (ω : M.Sample V) :
    totalRevenue M G S₀ π ω = ∑ v : V, vertexRevenue M G S₀ π ω v := rfl

/-- Cashback-adjusted realized net profit when cashback `r` is paid per non-seed purchase. -/
@[expose] noncomputable def netProfit (S₀ : Finset V) (r : ℝ) (π : AdaptiveStrategy V M.Action)
    (ω : M.Sample V) : ℝ :=
  totalRevenue M G S₀ π ω - r * ((finalActive M G S₀ π ω \ S₀).card : ℝ)

theorem vertexRevenue_nonneg (S₀ : Finset V) (π : AdaptiveStrategy V M.Action)
    (ω : M.Sample V) (v : V) : 0 ≤ vertexRevenue M G S₀ π ω v :=
  cascadeState_rev_nonneg M G S₀ π ω (Fintype.card V) v

theorem vertexRevenue_le_one (S₀ : Finset V) (π : AdaptiveStrategy V M.Action)
    (ω : M.Sample V) (v : V) : vertexRevenue M G S₀ π ω v ≤ 1 :=
  cascadeState_rev_le_one M G S₀ π ω (Fintype.card V) v

theorem totalRevenue_nonneg (S₀ : Finset V) (π : AdaptiveStrategy V M.Action)
    (ω : M.Sample V) : 0 ≤ totalRevenue M G S₀ π ω :=
  Finset.sum_nonneg fun v _ ↦ vertexRevenue_nonneg M G S₀ π ω v

theorem totalRevenue_le_card (S₀ : Finset V) (π : AdaptiveStrategy V M.Action)
    (ω : M.Sample V) : totalRevenue M G S₀ π ω ≤ (Fintype.card V : ℝ) := by
  calc
    totalRevenue M G S₀ π ω = ∑ v : V, vertexRevenue M G S₀ π ω v := rfl
    _ ≤ ∑ _v : V, (1 : ℝ) := Finset.sum_le_sum fun v _ ↦ vertexRevenue_le_one M G S₀ π ω v
    _ = (Fintype.card V : ℝ) := by simp

theorem vertexRevenue_eq_of_nonAdaptive (S₀ : Finset V) (σ : NonAdaptiveStrategy V M.Action)
    (ω : M.Sample V) (v : V) (hv : v ∉ S₀) :
    vertexRevenue M G S₀ (NonAdaptiveStrategy.toAdaptive σ) ω v =
      if v ∈ finalActive M G S₀ (NonAdaptiveStrategy.toAdaptive σ) ω then M.price (σ v) else 0 := by
  have hgen : ∀ t : ℕ, (cascadeState M G S₀ (NonAdaptiveStrategy.toAdaptive σ) ω t).rev v =
      if v ∈ (cascadeState M G S₀ (NonAdaptiveStrategy.toAdaptive σ) ω t).active then
        M.price (σ v) else 0 := by
    intro t
    induction t with
    | zero => simp [cascadeState_zero, hv]
    | succ t ih =>
      rw [cascadeState_succ, cascadeStep_rev, cascadeStep_active]
      by_cases hf : v ∈ (cascadeStep M G (NonAdaptiveStrategy.toAdaptive σ) ω
          (cascadeState M G S₀ (NonAdaptiveStrategy.toAdaptive σ) ω t)).frontier
      · simp [hf, NonAdaptiveStrategy.toAdaptive]
      · simp [hf, ih]
  exact hgen (Fintype.card V)

/-! ### Measurability and Integrability of Cascade Observables -/

private abbrev TraceTriple (V : Type u) := Finset V × Finset V × List (Finset V)

private noncomputable def traceTriple (S₀ : Finset V) (π : AdaptiveStrategy V M.Action)
    (t : ℕ) (ω : M.Sample V) : TraceTriple V :=
  let st := cascadeState M G S₀ π ω t
  (st.active, st.frontier, st.history)

private lemma exists_finset_range_traceTriple (S₀ : Finset V) (π : AdaptiveStrategy V M.Action)
    (t : ℕ) : ∃ T : Finset (TraceTriple V), ∀ ω, traceTriple M G S₀ π t ω ∈ T := by
  induction t with
  | zero =>
    refine ⟨{(S₀, S₀, [S₀])}, fun ω ↦ ?_⟩
    simp [traceTriple, cascadeState_zero]
  | succ t ih =>
    obtain ⟨T, hT⟩ := ih
    let stepSet : Finset (TraceTriple V) :=
      T.biUnion fun p ↦ (Finset.univ : Finset (Finset V)).image fun nf ↦
        (p.1 ∪ nf, nf, (p.1 ∪ nf) :: p.2.2)
    refine ⟨stepSet, fun ω ↦ ?_⟩
    simp only [stepSet, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨traceTriple M G S₀ π t ω, hT ω, (cascadeState M G S₀ π ω (t + 1)).frontier, ?_⟩
    simp [traceTriple, cascadeState_succ, cascadeStep_active, cascadeStep_history]

private lemma measurableSet_traceTriple_eq (S₀ : Finset V) (π : AdaptiveStrategy V M.Action) :
    ∀ (t : ℕ) (p : TraceTriple V), MeasurableSet {ω | traceTriple M G S₀ π t ω = p}
  | 0, p => by
    by_cases hp : (S₀, S₀, [S₀]) = p
    · convert MeasurableSet.univ using 1
      ext ω; simp [traceTriple, cascadeState_zero, hp]
    · convert MeasurableSet.empty using 1
      ext ω; simp [traceTriple, cascadeState_zero, hp]
  | t + 1, p => by
    obtain ⟨T, hT⟩ := exists_finset_range_traceTriple M G S₀ π t
    have hset : {ω | traceTriple M G S₀ π (t + 1) ω = p} =
        ⋃ q ∈ T,
          ({ω | traceTriple M G S₀ π t ω = q} ∩
            {ω | (q.1 ∪ p.2.1 = p.1 ∧ (q.1 ∪ p.2.1) :: q.2.2 = p.2.2) ∧
              ∀ v : V, v ∈ p.2.1 ↔
                v ∉ q.1 ∧ (∃ u ∈ q.2.1, G.Adj u v) ∧ M.accepts G v ω q.1 q.2.1 (π q.2.2 v)}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro h
        refine ⟨traceTriple M G S₀ π t ω, hT ω, rfl, ?_⟩
        have hact : (cascadeState M G S₀ π ω (t + 1)).active = p.1 := congrArg Prod.fst h
        have hfr : (cascadeState M G S₀ π ω (t + 1)).frontier = p.2.1 :=
          congrArg (fun x ↦ x.2.1) h
        have hhist : (cascadeState M G S₀ π ω (t + 1)).history = p.2.2 :=
          congrArg (fun x ↦ x.2.2) h
        refine ⟨⟨?_, ?_⟩, fun v ↦ ?_⟩
        · rw [← hfr, ← hact]; simp [traceTriple, cascadeState_succ, cascadeStep_active]
        · rw [← hfr, ← hhist]
          simp [traceTriple, cascadeState_succ, cascadeStep_history, cascadeStep_active]
        · rw [← hfr, cascadeState_succ, mem_cascadeStep_frontier]
          rfl
      · rintro ⟨q, -, hq, ⟨h1, h2⟩, hfr⟩
        have hact_q : (cascadeState M G S₀ π ω t).active = q.1 := congrArg Prod.fst hq
        have hfr_q : (cascadeState M G S₀ π ω t).frontier = q.2.1 :=
          congrArg (fun x ↦ x.2.1) hq
        have hhist_q : (cascadeState M G S₀ π ω t).history = q.2.2 :=
          congrArg (fun x ↦ x.2.2) hq
        have hfr_eq : (cascadeState M G S₀ π ω (t + 1)).frontier = p.2.1 := by
          ext v
          rw [cascadeState_succ, mem_cascadeStep_frontier, hact_q, hfr_q, hhist_q]
          exact (hfr v).symm
        have hact_eq : (cascadeState M G S₀ π ω (t + 1)).active = p.1 := by
          rw [cascadeState_succ, cascadeStep_active, hact_q, ← cascadeState_succ, hfr_eq, h1]
        have hhist_eq : (cascadeState M G S₀ π ω (t + 1)).history = p.2.2 := by
          rw [cascadeState_succ, cascadeStep_history, ← cascadeState_succ, hact_eq, hhist_q, ← h1,
            h2]
        exact Prod.ext hact_eq (Prod.ext hfr_eq hhist_eq)
    rw [hset]
    refine Finset.measurableSet_biUnion T fun q _ ↦ ?_
    refine (measurableSet_traceTriple_eq S₀ π t q).inter ?_
    by_cases h12 : q.1 ∪ p.2.1 = p.1 ∧ (q.1 ∪ p.2.1) :: q.2.2 = p.2.2
    · have hforall : {ω : M.Sample V | (q.1 ∪ p.2.1 = p.1 ∧ (q.1 ∪ p.2.1) :: q.2.2 = p.2.2) ∧
          ∀ v : V, v ∈ p.2.1 ↔
            v ∉ q.1 ∧ (∃ u ∈ q.2.1, G.Adj u v) ∧ M.accepts G v ω q.1 q.2.1 (π q.2.2 v)} =
          ⋂ v : V, {ω : M.Sample V | v ∈ p.2.1 ↔
            v ∉ q.1 ∧ (∃ u ∈ q.2.1, G.Adj u v) ∧ M.accepts G v ω q.1 q.2.1 (π q.2.2 v)} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h12, h⟩⟩
      rw [hforall]
      refine MeasurableSet.iInter fun v ↦ ?_
      by_cases hv : v ∈ p.2.1
      · by_cases hoff : v ∉ q.1 ∧ ∃ u ∈ q.2.1, G.Adj u v
        · convert M.measurableSet_accepts G v q.1 q.2.1 (π q.2.2 v) using 1
          ext ω; simp [hv, hoff]
        · convert MeasurableSet.empty using 1
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro h
          have h1 := h.mp hv
          exact hoff ⟨h1.1, h1.2.1⟩
      · by_cases hoff : v ∉ q.1 ∧ ∃ u ∈ q.2.1, G.Adj u v
        · convert (M.measurableSet_accepts G v q.1 q.2.1 (π q.2.2 v)).compl using 1
          ext ω; simp [hv, hoff]
        · convert MeasurableSet.univ using 1
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          exact ⟨fun h ↦ (hv h).elim, fun h ↦ (hoff ⟨h.1, h.2.1⟩).elim⟩
    · convert MeasurableSet.empty using 1
      ext ω; simp [h12]

/-- The discrete cascade trace `(active, frontier, history)` at round `t` takes values in a finite
set, and every fiber is measurable. -/
theorem exists_finset_measurable_cascadeTrace (S₀ : Finset V) (π : AdaptiveStrategy V M.Action)
    (t : ℕ) :
    ∃ T : Finset (Finset V × Finset V × List (Finset V)),
      (∀ ω, ((cascadeState M G S₀ π ω t).active, (cascadeState M G S₀ π ω t).frontier,
        (cascadeState M G S₀ π ω t).history) ∈ T) ∧
      ∀ p ∈ T, MeasurableSet {ω | ((cascadeState M G S₀ π ω t).active,
        (cascadeState M G S₀ π ω t).frontier, (cascadeState M G S₀ π ω t).history) = p} := by
  obtain ⟨T, hT⟩ := exists_finset_range_traceTriple M G S₀ π t
  exact ⟨T, hT, fun p _ ↦ measurableSet_traceTriple_eq M G S₀ π t p⟩

/-- For every `t` and every `v`, the vertex revenue at round `t` is measurable. -/
theorem measurable_cascadeState_rev (S₀ : Finset V) (π : AdaptiveStrategy V M.Action)
    (t : ℕ) (v : V) :
    Measurable fun ω : M.Sample V ↦ (cascadeState M G S₀ π ω t).rev v := by
  induction t with
  | zero => simp [cascadeState_zero]
  | succ t ih =>
    obtain ⟨T, hT⟩ := exists_finset_range_traceTriple M G S₀ π t
    have hstep : (fun ω ↦ (cascadeState M G S₀ π ω (t + 1)).rev v) =
        fun ω ↦ ∑ q ∈ T,
          Set.indicator {ω' | traceTriple M G S₀ π t ω' = q}
            (fun ω' ↦ if v ∈ (cascadeState M G S₀ π ω' (t + 1)).frontier then
              M.price (π q.2.2 v) else (cascadeState M G S₀ π ω' t).rev v) ω := by
      ext ω
      rw [Finset.sum_eq_single (traceTriple M G S₀ π t ω)]
      · simp [Set.indicator, cascadeState_succ, cascadeStep_rev, traceTriple]
      · intro q _ hq
        simp [Set.indicator, Ne.symm hq]
      · intro hnot
        exact (hnot (hT ω)).elim
    rw [hstep]
    refine Finset.measurable_sum T fun q _ ↦ ?_
    refine Measurable.indicator ?_ (measurableSet_traceTriple_eq M G S₀ π t q)
    have hfr_meas : MeasurableSet {ω | v ∈ (cascadeState M G S₀ π ω (t + 1)).frontier} := by
      obtain ⟨T₁, hT₁⟩ := exists_finset_range_traceTriple M G S₀ π (t + 1)
      have heq : {ω | v ∈ (cascadeState M G S₀ π ω (t + 1)).frontier} =
          ⋃ p ∈ T₁.filter (fun p ↦ v ∈ p.2.1), {ω | traceTriple M G S₀ π (t + 1) ω = p} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter]
        exact ⟨fun hv ↦ ⟨traceTriple M G S₀ π (t + 1) ω, ⟨hT₁ ω, hv⟩, rfl⟩,
          fun ⟨p, ⟨_, hv⟩, hp⟩ ↦ by simpa [← hp, traceTriple] using hv⟩
      rw [heq]
      exact Finset.measurableSet_biUnion _ fun p _ ↦
        measurableSet_traceTriple_eq M G S₀ π (t + 1) p
    exact Measurable.ite hfr_meas measurable_const ih

/-- Every vertex's final active indicator is measurable. -/
theorem measurableSet_mem_finalActive (S₀ : Finset V) (π : AdaptiveStrategy V M.Action) (v : V) :
    MeasurableSet {ω : M.Sample V | v ∈ finalActive M G S₀ π ω} := by
  obtain ⟨T, hT⟩ := exists_finset_range_traceTriple M G S₀ π (Fintype.card V)
  have heq : {ω | v ∈ finalActive M G S₀ π ω} =
      ⋃ p ∈ T.filter (fun p ↦ v ∈ p.1), {ω | traceTriple M G S₀ π (Fintype.card V) ω = p} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter]
    exact ⟨fun hv ↦ ⟨traceTriple M G S₀ π (Fintype.card V) ω, ⟨hT ω, hv⟩, rfl⟩,
      fun ⟨p, ⟨_, hv⟩, hp⟩ ↦ by simpa [← hp, traceTriple, finalActive] using hv⟩
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun p _ ↦
    measurableSet_traceTriple_eq M G S₀ π (Fintype.card V) p

/-- Every vertex's realized revenue is Bochner integrable. -/
theorem integrable_vertexRevenue (S₀ : Finset V) (π : AdaptiveStrategy V M.Action) (v : V) :
    Integrable (fun ω ↦ vertexRevenue M G S₀ π ω v) (M.sampleMeasure V) := by
  refine Integrable.of_bound
    (measurable_cascadeState_rev M G S₀ π (Fintype.card V) v).aestronglyMeasurable
    1 (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (vertexRevenue_nonneg M G S₀ π ω v)]
  exact vertexRevenue_le_one M G S₀ π ω v

/-- Total realized revenue is Bochner integrable. -/
theorem integrable_totalRevenue (S₀ : Finset V) (π : AdaptiveStrategy V M.Action) :
    Integrable (fun ω ↦ totalRevenue M G S₀ π ω) (M.sampleMeasure V) :=
  integrable_finsetSum _ fun v _ ↦ integrable_vertexRevenue M G S₀ π v

/-- Expected revenue collected from a single vertex `v`. -/
@[expose] noncomputable def expectedVertexRevenue (S₀ : Finset V)
    (π : AdaptiveStrategy V M.Action) (v : V) : ℝ :=
  ∫ ω, vertexRevenue M G S₀ π ω v ∂M.sampleMeasure V

theorem expectedVertexRevenue_eq_integral (S₀ : Finset V) (π : AdaptiveStrategy V M.Action)
    (v : V) :
    expectedVertexRevenue M G S₀ π v =
      ∫ ω, vertexRevenue M G S₀ π ω v ∂M.sampleMeasure V := rfl

/-- Expected total revenue of an adaptive strategy `π`. -/
@[expose] noncomputable def expectedRevenue (S₀ : Finset V) (π : AdaptiveStrategy V M.Action) : ℝ :=
  ∫ ω, totalRevenue M G S₀ π ω ∂M.sampleMeasure V

theorem expectedRevenue_eq_integral (S₀ : Finset V) (π : AdaptiveStrategy V M.Action) :
    expectedRevenue M G S₀ π = ∫ ω, totalRevenue M G S₀ π ω ∂M.sampleMeasure V := rfl

/-- Expected net profit of an adaptive strategy `π` with per-purchase cashback `r`. -/
@[expose] noncomputable def expectedNetProfit (S₀ : Finset V) (r : ℝ)
    (π : AdaptiveStrategy V M.Action) : ℝ :=
  ∫ ω, netProfit M G S₀ r π ω ∂M.sampleMeasure V

theorem expectedRevenue_eq_sum_expectedVertexRevenue (S₀ : Finset V)
    (π : AdaptiveStrategy V M.Action) :
    expectedRevenue M G S₀ π = ∑ v : V, expectedVertexRevenue M G S₀ π v :=
  integral_finsetSum _ fun v _ ↦ integrable_vertexRevenue M G S₀ π v

theorem expectedVertexRevenue_nonneg (S₀ : Finset V) (π : AdaptiveStrategy V M.Action) (v : V) :
    0 ≤ expectedVertexRevenue M G S₀ π v :=
  integral_nonneg fun ω ↦ vertexRevenue_nonneg M G S₀ π ω v

theorem expectedVertexRevenue_le_one (S₀ : Finset V) (π : AdaptiveStrategy V M.Action) (v : V) :
    expectedVertexRevenue M G S₀ π v ≤ 1 := by
  calc
    expectedVertexRevenue M G S₀ π v ≤ ∫ _ω, (1 : ℝ) ∂M.sampleMeasure V :=
      integral_mono (integrable_vertexRevenue M G S₀ π v) (integrable_const 1)
        (vertexRevenue_le_one M G S₀ π · v)
    _ = 1 := by simp

theorem expectedRevenue_nonneg (S₀ : Finset V) (π : AdaptiveStrategy V M.Action) :
    0 ≤ expectedRevenue M G S₀ π :=
  integral_nonneg fun ω ↦ totalRevenue_nonneg M G S₀ π ω

theorem expectedRevenue_le_card (S₀ : Finset V) (π : AdaptiveStrategy V M.Action) :
    expectedRevenue M G S₀ π ≤ (Fintype.card V : ℝ) := by
  calc
    expectedRevenue M G S₀ π ≤ ∫ _ω, (Fintype.card V : ℝ) ∂M.sampleMeasure V :=
      integral_mono (integrable_totalRevenue M G S₀ π) (integrable_const _)
        (totalRevenue_le_card M G S₀ π)
    _ = (Fintype.card V : ℝ) := by simp

theorem expectedVertexRevenue_nonAdaptive (S₀ : Finset V) (σ : NonAdaptiveStrategy V M.Action)
    (v : V) (hv : v ∉ S₀) :
    expectedVertexRevenue M G S₀ (NonAdaptiveStrategy.toAdaptive σ) v =
      M.price (σ v) * (M.sampleMeasure V).real
        {ω | v ∈ finalActive M G S₀ (NonAdaptiveStrategy.toAdaptive σ) ω} := by
  unfold expectedVertexRevenue
  have hfn : (fun ω ↦ vertexRevenue M G S₀ (NonAdaptiveStrategy.toAdaptive σ) ω v) =
      Set.indicator {ω | v ∈ finalActive M G S₀ (NonAdaptiveStrategy.toAdaptive σ) ω}
        (fun _ ↦ M.price (σ v)) := by
    ext ω
    rw [vertexRevenue_eq_of_nonAdaptive M G S₀ σ ω v hv]
    by_cases hmem : v ∈ finalActive M G S₀ (NonAdaptiveStrategy.toAdaptive σ) ω
    · simp [Set.indicator, hmem]
    · simp [Set.indicator, hmem]
  rw [hfn, integral_indicator_const _ (measurableSet_mem_finalActive M G S₀ _ v), smul_eq_mul,
    mul_comm]

theorem integrable_netProfit (S₀ : Finset V) (r : ℝ) (π : AdaptiveStrategy V M.Action) :
    Integrable (fun ω ↦ netProfit M G S₀ r π ω) (M.sampleMeasure V) := by
  have hcard : (fun ω ↦ ((finalActive M G S₀ π ω \ S₀).card : ℝ)) =
      fun ω ↦ ∑ v ∈ Finset.univ \ S₀,
        Set.indicator {ω' | v ∈ finalActive M G S₀ π ω'} (fun _ ↦ (1 : ℝ)) ω := by
    ext ω
    have hsub : finalActive M G S₀ π ω \ S₀ =
        (Finset.univ \ S₀).filter (fun v ↦ v ∈ finalActive M G S₀ π ω) := by
      ext v; simp [and_comm]
    rw [hsub, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : v ∈ finalActive M G S₀ π ω <;> simp [Set.indicator, hv]
  have hint_card : Integrable (fun ω ↦ ((finalActive M G S₀ π ω \ S₀).card : ℝ))
      (M.sampleMeasure V) := by
    rw [hcard]
    refine integrable_finsetSum _ fun v _ ↦ ?_
    exact (integrable_const (1 : ℝ)).indicator (measurableSet_mem_finalActive M G S₀ π v)
  exact (integrable_totalRevenue M G S₀ π).sub (hint_card.const_mul r)

/-- Cashback extension (`main.tex:795-800`): for `r ≥ 0`, paying cashback `r` per non-seed purchase
reduces expected net profit by at most `r * Fintype.card V`, and never increases any strategy's
expected profit above its zero-cashback expected revenue. -/
theorem expectedNetProfit_ge_sub_card_mul (S₀ : Finset V) {r : ℝ} (hr : 0 ≤ r)
    (π : AdaptiveStrategy V M.Action) :
    expectedRevenue M G S₀ π - r * (Fintype.card V : ℝ) ≤ expectedNetProfit M G S₀ r π := by
  have hpw : ∀ ω, totalRevenue M G S₀ π ω - r * (Fintype.card V : ℝ) ≤
      netProfit M G S₀ r π ω := fun ω ↦ by
    unfold netProfit
    have hle : ((finalActive M G S₀ π ω \ S₀).card : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast (Finset.card_le_univ (finalActive M G S₀ π ω \ S₀))
    nlinarith
  calc
    expectedRevenue M G S₀ π - r * (Fintype.card V : ℝ) =
        ∫ ω, (totalRevenue M G S₀ π ω - r * (Fintype.card V : ℝ)) ∂M.sampleMeasure V := by
      rw [integral_sub (integrable_totalRevenue M G S₀ π) (integrable_const _)]
      simp [expectedRevenue]
    _ ≤ expectedNetProfit M G S₀ r π :=
      integral_mono ((integrable_totalRevenue M G S₀ π).sub (integrable_const _))
        (integrable_netProfit M G S₀ r π) hpw

theorem expectedNetProfit_le_expectedRevenue (S₀ : Finset V) {r : ℝ} (hr : 0 ≤ r)
    (π : AdaptiveStrategy V M.Action) :
    expectedNetProfit M G S₀ r π ≤ expectedRevenue M G S₀ π := by
  refine integral_mono (integrable_netProfit M G S₀ r π) (integrable_totalRevenue M G S₀ π)
    fun ω ↦ ?_
  unfold netProfit
  have hnonneg : 0 ≤ r * ((finalActive M G S₀ π ω \ S₀).card : ℝ) := by positivity
  linarith

/-- Cashback scaling (`main.tex:796-800`): if `r = z * (expectedRevenue / n)` with `0 ≤ z < 1` and
`n = Fintype.card V > 0`, then expected net profit is at least `(1 - z)` times expected revenue. -/
theorem expectedNetProfit_ge_of_cashback (S₀ : Finset V) (hV : 0 < Fintype.card V)
    {z : ℝ} (hz0 : 0 ≤ z) (π : AdaptiveStrategy V M.Action) :
    (1 - z) * expectedRevenue M G S₀ π ≤
      expectedNetProfit M G S₀ (z * (expectedRevenue M G S₀ π / (Fintype.card V : ℝ))) π := by
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hV
  have hr : 0 ≤ z * (expectedRevenue M G S₀ π / (Fintype.card V : ℝ)) := by
    have hrev := expectedRevenue_nonneg M G S₀ π
    positivity
  have h := expectedNetProfit_ge_sub_card_mul M G S₀ hr π
  have hmul : z * (expectedRevenue M G S₀ π / (Fintype.card V : ℝ)) * (Fintype.card V : ℝ) =
      z * expectedRevenue M G S₀ π := by
    field_simp [hVpos.ne']
  linarith

/-- Optimal expected revenue achievable by any adaptive strategy (`Problem 1`). -/
noncomputable def optAdaptiveRevenue (S₀ : Finset V) : ℝ :=
  sSup {x : ℝ | ∃ π : AdaptiveStrategy V M.Action, x = expectedRevenue M G S₀ π}

/-- Optimal expected revenue achievable by any deterministic non-adaptive strategy. -/
noncomputable def optNonAdaptiveRevenue (S₀ : Finset V) : ℝ :=
  sSup {x : ℝ | ∃ σ : NonAdaptiveStrategy V M.Action,
    x = expectedRevenue M G S₀ (NonAdaptiveStrategy.toAdaptive σ)}

theorem bddAbove_adaptiveRevenue_set (S₀ : Finset V) :
    BddAbove {x : ℝ | ∃ π : AdaptiveStrategy V M.Action, x = expectedRevenue M G S₀ π} :=
  ⟨(Fintype.card V : ℝ), by rintro _ ⟨π, rfl⟩; exact expectedRevenue_le_card M G S₀ π⟩

theorem bddAbove_nonAdaptiveRevenue_set (S₀ : Finset V) :
    BddAbove {x : ℝ | ∃ σ : NonAdaptiveStrategy V M.Action,
      x = expectedRevenue M G S₀ (NonAdaptiveStrategy.toAdaptive σ)} :=
  ⟨(Fintype.card V : ℝ), by rintro _ ⟨σ, rfl⟩; exact expectedRevenue_le_card M G S₀ _⟩

theorem expectedRevenue_le_optAdaptiveRevenue (S₀ : Finset V) (π : AdaptiveStrategy V M.Action) :
    expectedRevenue M G S₀ π ≤ optAdaptiveRevenue M G S₀ :=
  le_csSup (bddAbove_adaptiveRevenue_set M G S₀) ⟨π, rfl⟩

theorem expectedRevenue_le_optNonAdaptiveRevenue (S₀ : Finset V)
    (σ : NonAdaptiveStrategy V M.Action) :
    expectedRevenue M G S₀ (NonAdaptiveStrategy.toAdaptive σ) ≤ optNonAdaptiveRevenue M G S₀ :=
  le_csSup (bddAbove_nonAdaptiveRevenue_set M G S₀) ⟨σ, rfl⟩

theorem optAdaptiveRevenue_le_of_forall (S₀ : Finset V) {B : ℝ}
    (h : ∀ π : AdaptiveStrategy V M.Action, expectedRevenue M G S₀ π ≤ B) :
    optAdaptiveRevenue M G S₀ ≤ B := by
  refine csSup_le ⟨expectedRevenue M G S₀ (fun _ _ ↦ M.freeAction), ⟨fun _ _ ↦ M.freeAction, rfl⟩⟩
    ?_
  rintro _ ⟨π, rfl⟩
  exact h π

theorem optNonAdaptiveRevenue_le_of_forall (S₀ : Finset V) {B : ℝ}
    (h : ∀ σ : NonAdaptiveStrategy V M.Action,
      expectedRevenue M G S₀ (NonAdaptiveStrategy.toAdaptive σ) ≤ B) :
    optNonAdaptiveRevenue M G S₀ ≤ B := by
  refine csSup_le ⟨expectedRevenue M G S₀ (NonAdaptiveStrategy.toAdaptive (fun _ ↦ M.freeAction)),
    ⟨fun _ ↦ M.freeAction, rfl⟩⟩ ?_
  rintro _ ⟨σ, rfl⟩
  exact h σ

theorem optNonAdaptiveRevenue_le_optAdaptiveRevenue (S₀ : Finset V) :
    optNonAdaptiveRevenue M G S₀ ≤ optAdaptiveRevenue M G S₀ := by
  refine csSup_le ⟨expectedRevenue M G S₀ (NonAdaptiveStrategy.toAdaptive (fun _ ↦ M.freeAction)),
    ⟨fun _ ↦ M.freeAction, rfl⟩⟩ ?_
  rintro _ ⟨σ, rfl⟩
  exact expectedRevenue_le_optAdaptiveRevenue M G S₀ _

/-! ### Path Segments, Free Reachability, and Model Complexity -/

/-- A duplicate-free chain `ps` of vertices outside `S₀`, each of degree at most `2` in `G`.
Connected components of `G - (A ∪ S₀)` (where `A` is the set of vertices of degree `≥ 3`) are
path segments in this sense. -/
structure IsPathSegment (S₀ : Finset V) (ps : List V) : Prop where
  /-- Vertices along the path segment are pairwise distinct. -/
  nodup : ps.Nodup
  /-- No vertex on the path segment is an initial seed. -/
  disjoint_seed : ∀ v ∈ ps, v ∉ S₀
  /-- Consecutive vertices along `ps` are adjacent in `G`. -/
  chain : ps.IsChain G.Adj
  /-- Every vertex on the path segment has degree at most `2` in `G`. -/
  deg_le_two : ∀ v ∈ ps, G.degree v ≤ 2

/-- Inductive predicate capturing vertices reachable from the seed set `S₀` by walking exclusively
through vertices marked free (`isFree`). -/
inductive FreeReachable (S₀ : Finset V) (isFree : V → Prop) : V → Prop
  | seed {u : V} : u ∈ S₀ → FreeReachable S₀ isFree u
  | step {u v : V} : FreeReachable S₀ isFree u → G.Adj u v → isFree v → FreeReachable S₀ isFree v

theorem mem_finalActive_of_freeReachable {S₀ : Finset V} {σ : NonAdaptiveStrategy V M.Action}
    {ω : M.Sample V} {u : V}
    (hreach : FreeReachable G S₀ (fun w ↦ σ w = M.freeAction) u) :
    u ∈ finalActive M G S₀ (NonAdaptiveStrategy.toAdaptive σ) ω := by
  set π := NonAdaptiveStrategy.toAdaptive σ
  induction hreach with
  | seed hu => exact seed_subset_cascadeState_active M G S₀ π ω (Fintype.card V) hu
  | @step u v _ huv hvfree ih =>
    have hex : ∃ t < Fintype.card V, u ∈ (cascadeState M G S₀ π ω t).frontier := by
      have hact : ∃ t ≤ Fintype.card V, u ∈ (cascadeState M G S₀ π ω t).active :=
        ⟨Fintype.card V, le_rfl, ih⟩
      classical
      let t₀ := Nat.find hact
      have ht₀ : t₀ ≤ Fintype.card V ∧ u ∈ (cascadeState M G S₀ π ω t₀).active :=
        Nat.find_spec hact
      have hfr : u ∈ (cascadeState M G S₀ π ω t₀).frontier := by
        cases ht : t₀ with
        | zero =>
          simpa [ht, cascadeState_zero] using ht₀.2
        | succ k =>
          have hnot : u ∉ (cascadeState M G S₀ π ω k).active := by
            intro hmem
            have hlt : k < t₀ := by omega
            exact Nat.find_min hact hlt ⟨by omega, hmem⟩
          rw [ht, cascadeState_succ, cascadeStep_active, Finset.mem_union] at ht₀
          exact ht₀.2.resolve_left hnot
      have hlt_card : t₀ < Fintype.card V := by
        rcases lt_or_eq_of_le ht₀.1 with hlt | heq
        · exact hlt
        · rw [heq, cascadeState_frontier_eq_empty_card] at hfr
          exact (Finset.notMem_empty u hfr).elim
      exact ⟨t₀, hlt_card, hfr⟩
    obtain ⟨t, ht, hufr⟩ := hex
    by_cases hvact : v ∈ (cascadeState M G S₀ π ω t).active
    · exact cascadeState_active_mono M G S₀ π ω (Nat.le_of_lt ht) hvact
    · have hvfr : v ∈ (cascadeState M G S₀ π ω (t + 1)).frontier := by
        rw [cascadeState_succ, mem_cascadeStep_frontier]
        refine ⟨hvact, ⟨u, hufr, huv⟩, ?_⟩
        simp only [π, NonAdaptiveStrategy.toAdaptive, hvfree]
        exact M.accepts_free G v ω _ _ ⟨u, hufr, huv⟩
      exact cascadeState_active_mono M G S₀ π ω (Nat.succ_le_of_lt ht)
        (cascadeState_frontier_subset_active M G S₀ π ω (t + 1) hvfr)

end Cascade

/-- Model complexity `L / ((1 - f) * c * q)` from Section 2.1 (`main.tex:377-379`). -/
@[expose] noncomputable def modelComplexity (L f c q : ℝ) : ℝ :=
  L / ((1 - f) * c * q)

theorem modelComplexity_eq (L f c q : ℝ) : modelComplexity L f c q = L / ((1 - f) * c * q) := rfl

/-- Conditions 4 and 5 on a buyer decision model `M` (`main.tex:365-379`):
- Condition 4 (`path_revenue_le`, with `1 ≤ L`): any induced path segment of degree-`≤ 2` vertices
  yields expected revenue at most `L` under any adaptive strategy;
- Condition 5 (`exists_paidAction`): there is a paid action at cost `c > 0` such that any non-seed
  vertex with strictly more than fraction `f` of its neighbors deterministically free-reachable
  adopts with probability at least `q`. -/
structure HasModelComplexity (M : BuyerModel.{u}) (L f c q : ℝ) : Prop where
  /-- Line-graph upper bound `L ≥ 1` (needed for `n₃ + (g - n₃) L ≤ g L`). -/
  one_le_L : 1 ≤ L
  /-- Fraction threshold `f ≥ 0`. -/
  f_nonneg : 0 ≤ f
  /-- Fraction threshold `f < 1`. -/
  f_lt_one : f < 1
  /-- Paid price `c > 0`. -/
  c_pos : 0 < c
  /-- Purchase probability lower bound `q > 0`. -/
  q_pos : 0 < q
  /-- Purchase probability upper bound `q ≤ 1`. -/
  q_le_one : q ≤ 1
  /-- Condition 4: expected revenue collected from any induced path segment is at most `L`. -/
  path_revenue_le : ∀ {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S₀ : Finset V) (ps : List V),
    IsPathSegment G S₀ ps →
    ∀ π : AdaptiveStrategy V M.Action,
      ∑ v ∈ ps.toFinset, expectedVertexRevenue M G S₀ π v ≤ L
  /-- Condition 5: a paid action at cost `c` yields adoption probability `≥ q` whenever strictly
  more than fraction `f` of a vertex's neighbors are free-reachable from `S₀`. -/
  exists_paidAction : ∃ a : M.Action, M.price a = c ∧
    ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (S₀ : Finset V)
      (σ : NonAdaptiveStrategy V M.Action) (v : V),
      v ∉ S₀ → σ v = a →
      ∀ S : Finset V, S ⊆ G.neighborFinset v →
        (∀ u ∈ S, FreeReachable G S₀ (fun w ↦ σ w = M.freeAction) u) →
        f * (G.degree v : ℝ) < (S.card : ℝ) →
        q ≤ (M.sampleMeasure V).real
          {ω | v ∈ finalActive M G S₀ (NonAdaptiveStrategy.toAdaptive σ) ω}

theorem HasModelComplexity.c_le_one {M : BuyerModel.{u}} {L f c q : ℝ}
    (h : HasModelComplexity M L f c q) : c ≤ 1 := by
  obtain ⟨a, ha, -⟩ := h.exists_paidAction
  exact ha ▸ M.price_le_one a

theorem HasModelComplexity.modelComplexity_pos {M : BuyerModel.{u}} {L f c q : ℝ}
    (h : HasModelComplexity M L f c q) : 0 < modelComplexity L f c q := by
  unfold modelComplexity
  have h1 : 0 < 1 - f := sub_pos.mpr h.f_lt_one
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one h.one_le_L
  have hc : 0 < c := h.c_pos
  have hq : 0 < q := h.q_pos
  positivity

end Papers.arxiv_0902_3485
