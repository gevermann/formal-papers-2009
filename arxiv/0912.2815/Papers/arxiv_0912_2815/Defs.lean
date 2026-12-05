module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Peleg, Liam Roditty, "Relaxed
   spanners for directed disk graphs", arXiv:0912.2815, https://arxiv.org/abs/0912.2815.
   Original paper copyright (c) 2009 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Topology.MetricSpace.Basic

import CslibFrontier.Foundations.Analysis.Normed.CoveringNumber
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.OrderClosed

/-!
# Core Definitions for Relaxed Spanners of Directed Disk Graphs

This module defines the core mathematical objects used throughout the formalization of
David Peleg and Liam Roditty, *Relaxed spanners for directed disk graphs* (`arXiv:0912.2815`):

## Main definitions

- `Papers.arxiv_0912_2815.HasDoublingDimLE`: finite closed-ball doubling dimension bound.
- `Papers.arxiv_0912_2815.diskGraph`: directed disk graph `I(V, E, r)` on a metric space.
- `Papers.arxiv_0912_2815.relaxedRadius`: perturbed radius assignment `r_{1+ε}(p) = (1 + ε) r(p)`.
- `Papers.arxiv_0912_2815.DigraphWalk` and `Papers.arxiv_0912_2815.DigraphWalk.weight`:
  directed walks in a `Digraph V` and their metric length.
- `Papers.arxiv_0912_2815.digraphDist`: shortest directed path distance in `ℝ≥0∞`.
- `Papers.arxiv_0912_2815.IsSpanner` and `Papers.arxiv_0912_2815.IsRelaxedSpanner`:
  multiplicative `t`-spanners and relaxed `(1 + ε)`-spanners using edges of `I(V, E', r_{1+ε})`.
- `Papers.arxiv_0912_2815.digraphEdgeFinset` and `Papers.arxiv_0912_2815.digraphEdgeCount`:
  directed edge set and edge count of a `Digraph V` on a finite vertex set.

## Main results

- `Papers.arxiv_0912_2815.packing_lemma_euclidean`: Lemma 2 (`\label{L-pack}`,
  `main.tex:622-626`), packing bound `(2 R / r + 1) ^ d` for `r`-separated points in a Euclidean
  closed ball.
- `Papers.arxiv_0912_2815.card_le_of_separated_closedBall_doubling`: general doubling-metric
  packing bound `(4 R / r + 1) ^ d` for `r`-separated points in a closed ball of radius `R`.
- `Papers.arxiv_0912_2815.isSpanner_of_forall_adj` and
  `Papers.arxiv_0912_2815.isRelaxedSpanner_of_forall_adj`: reducing all-pairs stretch to
  edgewise stretch.
-/

public section

namespace Papers.arxiv_0912_2815

open scoped ENNReal

/-! ### Doubling Dimension and Packing Lemmas -/

/-- A metric space `V` has doubling dimension at most `d` if every closed ball of radius `r ≥ 0`
can be covered by a finite set of at most `2 ^ d` closed balls of radius `r / 2` centered in `V`. -/
def HasDoublingDimLE (V : Type*) [PseudoMetricSpace V] (d : ℝ) : Prop :=
  ∀ (x : V) (r : ℝ), 0 ≤ r →
    ∃ C : Finset V, (C.card : ℝ) ≤ (2 : ℝ) ^ d ∧
      Metric.closedBall x r ⊆ ⋃ c ∈ C, Metric.closedBall c (r / 2)

/-- Characterization of `HasDoublingDimLE`. -/
theorem hasDoublingDimLE_iff {V : Type*} [PseudoMetricSpace V] {d : ℝ} :
    HasDoublingDimLE V d ↔
      ∀ (x : V) (r : ℝ), 0 ≤ r →
        ∃ C : Finset V, (C.card : ℝ) ≤ (2 : ℝ) ^ d ∧
          Metric.closedBall x r ⊆ ⋃ c ∈ C, Metric.closedBall c (r / 2) := by
  rfl

/-- A nonempty metric space with doubling dimension at most `d` satisfies `0 ≤ d`. -/
theorem HasDoublingDimLE.nonneg {V : Type*} [PseudoMetricSpace V] [Nonempty V] {d : ℝ}
    (hd : HasDoublingDimLE V d) : 0 ≤ d := by
  obtain ⟨x⟩ := ‹Nonempty V›
  obtain ⟨C, hcard, hcov⟩ := hd x 0 le_rfl
  have hx : x ∈ ⋃ c ∈ C, Metric.closedBall c (0 / 2) := hcov (Metric.mem_closedBall_self le_rfl)
  rw [Set.mem_iUnion₂] at hx
  obtain ⟨c, hcC, _⟩ := hx
  have h1 : (1 : ℝ) ≤ (C.card : ℝ) := by
    exact_mod_cast Finset.one_le_card.mpr ⟨c, hcC⟩
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ d := h1.trans hcard
  by_contra hlt
  push Not at hlt
  have : (2 : ℝ) ^ d < (2 : ℝ) ^ (0 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
  rw [Real.rpow_zero] at this
  linarith

/-- Iterating the doubling property `k` times covers any closed ball of radius `R ≥ 0` by at most
`(2 ^ k : ℝ) ^ d` closed balls of radius `R / 2 ^ k`. -/
theorem HasDoublingDimLE.exists_cover_div_two_pow {V : Type*} [PseudoMetricSpace V] {d : ℝ}
    (hd : HasDoublingDimLE V d) (x : V) {R : ℝ} (hR : 0 ≤ R) (k : ℕ) :
    ∃ C : Finset V, (C.card : ℝ) ≤ ((2 : ℝ) ^ k) ^ d ∧
      Metric.closedBall x R ⊆ ⋃ c ∈ C, Metric.closedBall c (R / 2 ^ k) := by
  classical
  induction k with
  | zero =>
    refine ⟨{x}, ?_, ?_⟩
    · simp
    · intro y hy
      simp only [Finset.mem_singleton, Set.mem_iUnion, exists_prop, exists_eq_left, pow_zero,
        div_one]
      exact hy
  | succ k ih =>
    obtain ⟨C, hCcard, hCcov⟩ := ih
    have hRk : 0 ≤ R / 2 ^ k := by positivity
    choose f hfcard hfcov using fun c : V ↦ hd c (R / 2 ^ k) hRk
    refine ⟨C.biUnion f, ?_, ?_⟩
    · have hsum : ((C.biUnion f).card : ℝ) ≤ ∑ c ∈ C, ((f c).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      have hstep : ∑ c ∈ C, ((f c).card : ℝ) ≤ ∑ _c ∈ C, (2 : ℝ) ^ d :=
        Finset.sum_le_sum fun c _ ↦ hfcard c
      rw [Finset.sum_const, nsmul_eq_mul] at hstep
      have hmul : (C.card : ℝ) * (2 : ℝ) ^ d ≤ ((2 : ℝ) ^ k) ^ d * (2 : ℝ) ^ d :=
        mul_le_mul_of_nonneg_right hCcard (Real.rpow_nonneg (by norm_num) d)
      have hpow : ((2 : ℝ) ^ k) ^ d * (2 : ℝ) ^ d = ((2 : ℝ) ^ (k + 1)) ^ d := by
        rw [← Real.mul_rpow (by positivity) (by norm_num), pow_succ]
      linarith
    · intro y hy
      have hyC := hCcov hy
      rw [Set.mem_iUnion₂] at hyC
      obtain ⟨c, hcC, hyc⟩ := hyC
      have hyf := hfcov c hyc
      rw [Set.mem_iUnion₂] at hyf
      obtain ⟨c', hc'f, hyc'⟩ := hyf
      rw [Set.mem_iUnion₂]
      refine ⟨c', Finset.mem_biUnion.mpr ⟨c, hcC, hc'f⟩, ?_⟩
      simpa [div_div, pow_succ] using hyc'

/-- **General Doubling Packing Lemma**: in a metric space of doubling dimension at most `d`, any
finite set `U` contained in a closed ball of radius `R ≥ 0` whose distinct points are at distance
at least `r > 0` has cardinality at most `(4 * R / r + 1) ^ d`. -/
theorem card_le_of_separated_closedBall_doubling {V : Type*} [PseudoMetricSpace V] {d : ℝ}
    (hd : HasDoublingDimLE V d) {x₀ : V} {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r) {U : Finset V}
    (hU : ∀ u ∈ U, u ∈ Metric.closedBall x₀ R)
    (hsep : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → r ≤ dist u v) :
    (U.card : ℝ) ≤ (4 * R / r + 1) ^ d := by
  classical
  have hd0 : 0 ≤ d := by
    have : Nonempty V := ⟨x₀⟩
    exact hd.nonneg
  by_cases hsmall : 2 * R < r
  · have hUcard : U.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun u hu v hv ↦ ?_
      by_contra hne
      have h1 : r ≤ dist u v := hsep u hu v hv hne
      have h2 : dist u v ≤ dist u x₀ + dist x₀ v := dist_triangle u x₀ v
      have h3 : dist u x₀ ≤ R := Metric.mem_closedBall.mp (hU u hu)
      have h4 : dist x₀ v ≤ R := by
        rw [dist_comm]
        exact Metric.mem_closedBall.mp (hU v hv)
      linarith
    have h1le : (1 : ℝ) ≤ 4 * R / r + 1 := by
      have : 0 ≤ 4 * R / r := by positivity
      linarith
    calc
      (U.card : ℝ) ≤ 1 := by exact_mod_cast hUcard
      _ = (1 : ℝ) ^ d := by simp
      _ ≤ (4 * R / r + 1) ^ d := Real.rpow_le_rpow zero_le_one h1le hd0
  · push Not at hsmall
    have hratio : 1 ≤ 2 * R / r := (one_le_div hr).mpr hsmall
    have hex : ∃ k : ℕ, 2 * R / r < (2 : ℝ) ^ k :=
      (exists_nat_gt (2 * R / r)).imp fun n hn ↦
        hn.trans (by exact_mod_cast Nat.lt_two_pow_self)
    let k₀ : ℕ := Nat.find hex
    have hk₀ : 2 * R / r < (2 : ℝ) ^ k₀ := Nat.find_spec hex
    have hk₀_pos : 0 < k₀ := by
      by_contra h0
      have hk0 : k₀ = 0 := Nat.eq_zero_of_not_pos h0
      rw [hk0, pow_zero] at hk₀
      linarith
    have hk₀_min : (2 : ℝ) ^ (k₀ - 1) ≤ 2 * R / r := by
      have hlt : k₀ - 1 < k₀ := Nat.sub_lt hk₀_pos Nat.one_pos
      have := Nat.find_min hex hlt
      exact le_of_not_gt this
    have htwo_pow_le : (2 : ℝ) ^ k₀ ≤ 4 * R / r := by
      have hpow : (2 : ℝ) ^ k₀ = 2 * (2 : ℝ) ^ (k₀ - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk₀_pos, pow_succ, mul_comm]
      have h4 : 2 * (2 * R / r) = 4 * R / r := by ring
      linarith
    obtain ⟨C, hCcard, hCcov⟩ := hd.exists_cover_div_two_pow x₀ hR k₀
    have hrad : R / (2 : ℝ) ^ k₀ < r / 2 := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ k₀ := by positivity
      rw [div_lt_div_iff₀ hpos (by norm_num)]
      have := (div_lt_iff₀ hr).mp hk₀
      linarith
    have hcenter : ∀ u ∈ U, ∃ c ∈ C, u ∈ Metric.closedBall c (R / 2 ^ k₀) := fun u hu ↦ by
      have := hCcov (hU u hu)
      simpa only [Set.mem_iUnion, exists_prop] using this
    choose φ hφC hφball using hcenter
    have hinj : ∀ u₁ (hu₁ : u₁ ∈ U) u₂ (hu₂ : u₂ ∈ U), φ u₁ hu₁ = φ u₂ hu₂ → u₁ = u₂ := by
      intro u₁ hu₁ u₂ hu₂ heq
      by_contra hne
      have h1 : r ≤ dist u₁ u₂ := hsep u₁ hu₁ u₂ hu₂ hne
      have h2 : dist u₁ u₂ ≤ dist u₁ (φ u₁ hu₁) + dist (φ u₁ hu₁) u₂ := dist_triangle _ _ _
      have h3 : dist u₁ (φ u₁ hu₁) ≤ R / 2 ^ k₀ := Metric.mem_closedBall.mp (hφball u₁ hu₁)
      have h4 : dist (φ u₁ hu₁) u₂ ≤ R / 2 ^ k₀ := by
        rw [heq, dist_comm]
        exact Metric.mem_closedBall.mp (hφball u₂ hu₂)
      linarith
    have hUleC : U.card ≤ C.card := by
      refine Finset.card_le_card_of_injOn (fun u ↦ if h : u ∈ U then φ u h else x₀) ?_ ?_
      · intro u hu
        have hu' : u ∈ U := hu
        simp only [Finset.mem_coe, hu', ↓reduceDIte]
        exact hφC u hu'
      · intro u₁ hu₁ u₂ hu₂ heq
        have hu₁' : u₁ ∈ U := hu₁
        have hu₂' : u₂ ∈ U := hu₂
        simp only [hu₁', hu₂', ↓reduceDIte] at heq
        exact hinj u₁ hu₁' u₂ hu₂' heq
    have hUreal : (U.card : ℝ) ≤ (C.card : ℝ) := by exact_mod_cast hUleC
    calc
      (U.card : ℝ) ≤ (C.card : ℝ) := hUreal
      _ ≤ ((2 : ℝ) ^ k₀) ^ d := hCcard
      _ ≤ (4 * R / r + 1) ^ d :=
        Real.rpow_le_rpow (by positivity) (by linarith) hd0

/-- **Lemma 2 (`\label{L-pack}`, Packing Lemma, `main.tex:622-626`)**: if all points in a finite
set `U ⊆ EuclideanSpace ℝ (Fin d)` are at distance at least `r > 0` from each other, then at most
`(2 * R / r + 1) ^ d` points of `U` lie within any closed ball of radius `R ≥ 0`. -/
theorem packing_lemma_euclidean {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)} {R r : ℝ}
    (hR : 0 ≤ R) (hr : 0 < r) {U : Finset (EuclideanSpace ℝ (Fin d))}
    (hU : ∀ u ∈ U, u ∈ Metric.closedBall x₀ R)
    (hsep : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → r ≤ dist u v) :
    (U.card : ℝ) ≤ (2 * R / r + 1) ^ d := by
  have hle_near : ∀ᶠ ε in nhdsWithin r (Set.Iio r),
      (U.card : ℝ) ≤ (2 * R / ε + 1) ^ d := by
    have hpos : ∀ᶠ ε in nhdsWithin r (Set.Iio r), 0 < ε :=
      nhdsWithin_le_nhds (Ioi_mem_nhds hr)
    filter_upwards [hpos, self_mem_nhdsWithin] with ε hε hεr
    have hbound := Cslib.Metric.card_le_of_separated_closedBall hR hε hU
      fun u hu v hv hne ↦ hεr.trans_le (hsep u hu v hv hne)
    rw [finrank_euclideanSpace_fin, add_comm] at hbound
    exact hbound
  have htend : Filter.Tendsto (fun ε : ℝ ↦ (2 * R / ε + 1) ^ d)
      (nhdsWithin r (Set.Iio r)) (nhds ((2 * R / r + 1) ^ d)) := by
    have hcont : ContinuousAt (fun ε : ℝ ↦ (2 * R / ε + 1) ^ d) r :=
      ((continuousAt_const.div continuousAt_id hr.ne').add continuousAt_const).pow d
    exact hcont.continuousWithinAt
  have : (nhdsWithin r (Set.Iio r)).NeBot := nhdsWithin_Iio_neBot (le_refl r)
  exact ge_of_tendsto htend hle_near

/-! ### Directed Disk Graphs, Walks, Distances, and Spanners -/

/-- The directed disk graph `I(V, E, r)` associated with a metric space `(V, δ)` and a radius
assignment `r : V → ℝ`: there is a directed edge from `p` to `q` iff `p ≠ q` and
`δ(p, q) ≤ r(p)`. -/
def diskGraph {V : Type*} [PseudoMetricSpace V] (r : V → ℝ) : Digraph V where
  Adj p q := p ≠ q ∧ dist p q ≤ r p

/-- Adjacency characterization of `diskGraph`. -/
theorem diskGraph_adj {V : Type*} [PseudoMetricSpace V] {r : V → ℝ} {p q : V} :
    (diskGraph r).Adj p q ↔ p ≠ q ∧ dist p q ≤ r p := by
  rfl

/-- The relaxed radius assignment `r_{1+ε}(p) = (1 + ε) * r(p)`. -/
def relaxedRadius {V : Type*} (ε : ℝ) (r : V → ℝ) (p : V) : ℝ :=
  (1 + ε) * r p

/-- Expanding the relaxed radius formula. -/
theorem relaxedRadius_apply {V : Type*} (ε : ℝ) (r : V → ℝ) (p : V) :
    relaxedRadius ε r p = (1 + ε) * r p := by
  rfl

/-- For `0 ≤ ε` and nonnegative radii (or whenever `0 ≤ r p` on edges), `I(V, E, r)` is a
subgraph of `I(V, E', r_{1+ε})`. -/
theorem diskGraph_le_relaxed {V : Type*} [PseudoMetricSpace V] {r : V → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) : diskGraph r ≤ diskGraph (relaxedRadius ε r) := by
  intro p q ⟨hne, hle⟩
  refine ⟨hne, ?_⟩
  have hrp : 0 ≤ r p := dist_nonneg.trans hle
  rw [relaxedRadius_apply]
  nlinarith

/-- Directed walks in a `Digraph V`. -/
inductive DigraphWalk {V : Type*} (G : Digraph V) : V → V → Type _
  | nil {u : V} : DigraphWalk G u u
  | cons {u v w : V} (h : G.Adj u v) (p : DigraphWalk G v w) : DigraphWalk G u w

/-- A single-edge directed walk from an adjacency proof. -/
def DigraphWalk.single {V : Type*} {G : Digraph V} {u v : V} (h : G.Adj u v) :
    DigraphWalk G u v :=
  DigraphWalk.cons h DigraphWalk.nil

/-- Concatenation of two directed walks. -/
def DigraphWalk.append {V : Type*} {G : Digraph V} {u v w : V} :
    DigraphWalk G u v → DigraphWalk G v w → DigraphWalk G u w
  | .nil, q => q
  | .cons h p, q => .cons h (p.append q)

/-- Mapping a directed walk along a subgraph inclusion `G ≤ H`. -/
def DigraphWalk.ofLE {V : Type*} {G H : Digraph V} (hle : G ≤ H) {u v : V} :
    DigraphWalk G u v → DigraphWalk H u v
  | .nil => .nil
  | .cons h p => .cons (hle h) (p.ofLE hle)

/-- Metric weight (sum of edge distances) of a directed walk. -/
def DigraphWalk.weight {V : Type*} [PseudoMetricSpace V] {G : Digraph V} :
    {u v : V} → DigraphWalk G u v → ℝ
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ p => dist u v + p.weight

/-- Weight of the empty directed walk is `0`. -/
@[simp]
theorem DigraphWalk.weight_nil {V : Type*} [PseudoMetricSpace V] {G : Digraph V} {u : V} :
    (DigraphWalk.nil (G := G) (u := u)).weight = 0 := by
  rfl

/-- Weight of a `cons` walk. -/
@[simp]
theorem DigraphWalk.weight_cons {V : Type*} [PseudoMetricSpace V] {G : Digraph V} {u v w : V}
    (h : G.Adj u v) (p : DigraphWalk G v w) :
    (DigraphWalk.cons h p).weight = dist u v + p.weight := by
  rfl

/-- Weight of a single-edge walk equals the metric distance between its endpoints. -/
@[simp]
theorem DigraphWalk.weight_single {V : Type*} [PseudoMetricSpace V] {G : Digraph V} {u v : V}
    (h : G.Adj u v) : (DigraphWalk.single h).weight = dist u v := by
  simp [DigraphWalk.single]

/-- Weight is additive under walk concatenation. -/
@[simp]
theorem DigraphWalk.weight_append {V : Type*} [PseudoMetricSpace V] {G : Digraph V} {u v w : V}
    (p : DigraphWalk G u v) (q : DigraphWalk G v w) :
    (p.append q).weight = p.weight + q.weight := by
  induction p with
  | nil => simp [DigraphWalk.append]
  | cons h p ih => simp [DigraphWalk.append, ih, add_assoc]

/-- Mapping a walk along a subgraph inclusion preserves its weight. -/
@[simp]
theorem DigraphWalk.weight_ofLE {V : Type*} [PseudoMetricSpace V] {G H : Digraph V}
    (hle : G ≤ H) {u v : V} (p : DigraphWalk G u v) :
    (p.ofLE hle).weight = p.weight := by
  induction p with
  | nil => rfl
  | cons h p ih => simp [DigraphWalk.ofLE, ih]

/-- Every directed walk has nonnegative weight. -/
theorem DigraphWalk.weight_nonneg {V : Type*} [PseudoMetricSpace V] {G : Digraph V} {u v : V}
    (p : DigraphWalk G u v) : 0 ≤ p.weight := by
  induction p with
  | nil => exact le_rfl
  | cons h p ih => exact add_nonneg dist_nonneg ih

/-- Triangle inequality along a directed walk: the metric distance between endpoints is at most
the walk weight. -/
theorem DigraphWalk.dist_le_weight {V : Type*} [PseudoMetricSpace V] {G : Digraph V} {u v : V}
    (p : DigraphWalk G u v) : dist u v ≤ p.weight := by
  induction p with
  | nil => simp
  | cons h p ih =>
    calc
      dist _ _ ≤ dist _ _ + dist _ _ := dist_triangle _ _ _
      _ ≤ dist _ _ + p.weight := add_le_add_right ih _

/-- Shortest directed path distance `δ_G(u, v)` in `ℝ≥0∞`, equal to `⊤` when `v` is unreachable
from `u` in `G`. -/
noncomputable def digraphDist {V : Type*} [PseudoMetricSpace V] (G : Digraph V) (u v : V) :
    ℝ≥0∞ :=
  ⨅ p : DigraphWalk G u v, ENNReal.ofReal p.weight

/-- Any directed walk provides an upper bound on `digraphDist`. -/
theorem digraphDist_le_of_walk {V : Type*} [PseudoMetricSpace V] {G : Digraph V} {u v : V}
    (p : DigraphWalk G u v) : digraphDist G u v ≤ ENNReal.ofReal p.weight :=
  iInf_le (fun q : DigraphWalk G u v ↦ ENNReal.ofReal q.weight) p

/-- A uniform lower bound on all walk weights lower-bounds `digraphDist`. -/
theorem le_digraphDist {V : Type*} [PseudoMetricSpace V] {G : Digraph V} {u v : V} {c : ℝ≥0∞}
    (h : ∀ p : DigraphWalk G u v, c ≤ ENNReal.ofReal p.weight) : c ≤ digraphDist G u v :=
  le_iInf h

/-- A single directed edge `(u, v)` bounds `digraphDist G u v` by `dist u v`. -/
theorem digraphDist_le_of_adj {V : Type*} [PseudoMetricSpace V] {G : Digraph V} {u v : V}
    (h : G.Adj u v) : digraphDist G u v ≤ ENNReal.ofReal (dist u v) := by
  simpa using digraphDist_le_of_walk (DigraphWalk.single h)

/-- Distance from a vertex to itself is `0`. -/
@[simp]
theorem digraphDist_self {V : Type*} [PseudoMetricSpace V] (G : Digraph V) (u : V) :
    digraphDist G u u = 0 :=
  le_antisymm (by simpa using digraphDist_le_of_walk (DigraphWalk.nil (G := G) (u := u))) zero_le

/-- If there is no directed walk from `u` to `v`, then `digraphDist G u v = ⊤`. -/
theorem digraphDist_eq_top_of_isEmpty {V : Type*} [PseudoMetricSpace V] {G : Digraph V} {u v : V}
    (h : IsEmpty (DigraphWalk G u v)) : digraphDist G u v = ⊤ := by
  simp [digraphDist]

/-- Subgraph inclusion is antitone on directed graph distances. -/
theorem digraphDist_anti {V : Type*} [PseudoMetricSpace V] {G H : Digraph V} (hle : G ≤ H)
    (u v : V) : digraphDist H u v ≤ digraphDist G u v := by
  refine le_iInf fun p ↦ ?_
  calc
    digraphDist H u v ≤ ENNReal.ofReal (p.ofLE hle).weight := digraphDist_le_of_walk (p.ofLE hle)
    _ = ENNReal.ofReal p.weight := by rw [DigraphWalk.weight_ofLE]

/-- A subgraph `H ≤ G` is a `t`-spanner of `G` if `δ_H(u, v) ≤ t * δ_G(u, v)` for all `u, v`. -/
def IsSpanner {V : Type*} [PseudoMetricSpace V] (G : Digraph V) (t : ℝ) (H : Digraph V) : Prop :=
  H ≤ G ∧ ∀ u v : V, digraphDist H u v ≤ ENNReal.ofReal t * digraphDist G u v

/-- Characterization of `IsSpanner`. -/
theorem isSpanner_iff {V : Type*} [PseudoMetricSpace V] {G H : Digraph V} {t : ℝ} :
    IsSpanner G t H ↔
      H ≤ G ∧ ∀ u v : V, digraphDist H u v ≤ ENNReal.ofReal t * digraphDist G u v := by
  rfl

/-- A `t`-spanner `H` of `G` is a subgraph of `G`. -/
theorem IsSpanner.le {V : Type*} [PseudoMetricSpace V] {G H : Digraph V} {t : ℝ}
    (h : IsSpanner G t H) : H ≤ G :=
  h.1

/-- Distance stretch bound of a `t`-spanner. -/
theorem IsSpanner.dist_le {V : Type*} [PseudoMetricSpace V] {G H : Digraph V} {t : ℝ}
    (h : IsSpanner G t H) (u v : V) :
    digraphDist H u v ≤ ENNReal.ofReal t * digraphDist G u v :=
  h.2 u v

/-- A subgraph `H ≤ I(V, E', r_{1+ε})` is a relaxed `t`-spanner of `I(V, E, r)` if it preserves
all distances of `I(V, E, r)` up to multiplicative stretch `t`. -/
def IsRelaxedSpanner {V : Type*} [PseudoMetricSpace V] (r : V → ℝ) (ε t : ℝ)
    (H : Digraph V) : Prop :=
  H ≤ diskGraph (relaxedRadius ε r) ∧
    ∀ u v : V, digraphDist H u v ≤ ENNReal.ofReal t * digraphDist (diskGraph r) u v

/-- Characterization of `IsRelaxedSpanner`. -/
theorem isRelaxedSpanner_iff {V : Type*} [PseudoMetricSpace V] {r : V → ℝ} {ε t : ℝ}
    {H : Digraph V} :
    IsRelaxedSpanner r ε t H ↔
      H ≤ diskGraph (relaxedRadius ε r) ∧
        ∀ u v : V, digraphDist H u v ≤ ENNReal.ofReal t * digraphDist (diskGraph r) u v := by
  rfl

/-- A relaxed spanner is a subgraph of the relaxed disk graph `I(V, E', r_{1+ε})`. -/
theorem IsRelaxedSpanner.le {V : Type*} [PseudoMetricSpace V] {r : V → ℝ} {ε t : ℝ}
    {H : Digraph V} (h : IsRelaxedSpanner r ε t H) : H ≤ diskGraph (relaxedRadius ε r) :=
  h.1

/-- Distance stretch bound of a relaxed spanner. -/
theorem IsRelaxedSpanner.dist_le {V : Type*} [PseudoMetricSpace V] {r : V → ℝ} {ε t : ℝ}
    {H : Digraph V} (h : IsRelaxedSpanner r ε t H) (u v : V) :
    digraphDist H u v ≤ ENNReal.ofReal t * digraphDist (diskGraph r) u v :=
  h.2 u v

/-- If every edge `(u, v)` of `G` admits a walk in `H` of weight at most `t * dist u v`,
then every directed walk `q` in `G` admits a walk in `H` of weight at most `t * q.weight`. -/
theorem exists_walk_weight_le_of_forall_adj {V : Type*} [PseudoMetricSpace V] {G H : Digraph V}
    {t : ℝ}
    (hedge : ∀ u v : V, G.Adj u v → ∃ p : DigraphWalk H u v, p.weight ≤ t * dist u v)
    {u v : V} (q : DigraphWalk G u v) :
    ∃ p : DigraphWalk H u v, p.weight ≤ t * q.weight := by
  induction q with
  | nil => exact ⟨.nil, by simp⟩
  | cons h q ih =>
    obtain ⟨p₁, hp₁⟩ := hedge _ _ h
    obtain ⟨p₂, hp₂⟩ := ih
    refine ⟨p₁.append p₂, ?_⟩
    rw [DigraphWalk.weight_append, DigraphWalk.weight_cons, mul_add]
    linarith

/-- Edgewise stretch implies all-pairs directed distance stretch (for positive stretch `0 < t`). -/
theorem digraphDist_le_mul_of_forall_adj {V : Type*} [PseudoMetricSpace V] {G H : Digraph V}
    {t : ℝ} (ht : 0 < t)
    (hedge : ∀ u v : V, G.Adj u v → ∃ p : DigraphWalk H u v, p.weight ≤ t * dist u v)
    (u v : V) :
    digraphDist H u v ≤ ENNReal.ofReal t * digraphDist G u v := by
  unfold digraphDist
  rw [ENNReal.mul_iInf_of_ne (by simp [ht]) (by simp)]
  refine le_iInf fun q ↦ ?_
  obtain ⟨p, hp⟩ := exists_walk_weight_le_of_forall_adj hedge q
  calc
    (⨅ p' : DigraphWalk H u v, ENNReal.ofReal p'.weight)
        ≤ ENNReal.ofReal p.weight :=
      iInf_le (fun p' : DigraphWalk H u v ↦ ENNReal.ofReal p'.weight) p
    _ ≤ ENNReal.ofReal (t * q.weight) := ENNReal.ofReal_le_ofReal hp
    _ = ENNReal.ofReal t * ENNReal.ofReal q.weight := ENNReal.ofReal_mul ht.le

/-- Edgewise stretch suffices for `IsSpanner`. -/
theorem isSpanner_of_forall_adj {V : Type*} [PseudoMetricSpace V] {G H : Digraph V}
    {t : ℝ} (ht : 0 < t) (hle : H ≤ G)
    (hedge : ∀ u v : V, G.Adj u v → ∃ p : DigraphWalk H u v, p.weight ≤ t * dist u v) :
    IsSpanner G t H :=
  ⟨hle, digraphDist_le_mul_of_forall_adj ht hedge⟩

/-- Edgewise stretch suffices for `IsRelaxedSpanner`. -/
theorem isRelaxedSpanner_of_forall_adj {V : Type*} [PseudoMetricSpace V] {r : V → ℝ}
    {ε t : ℝ} {H : Digraph V} (ht : 0 < t) (hle : H ≤ diskGraph (relaxedRadius ε r))
    (hedge : ∀ u v : V, (diskGraph r).Adj u v →
      ∃ p : DigraphWalk H u v, p.weight ≤ t * dist u v) :
    IsRelaxedSpanner r ε t H :=
  ⟨hle, digraphDist_le_mul_of_forall_adj ht hedge⟩

/-- The finite set of directed edges of a `Digraph V` on a finite vertex type. -/
noncomputable def digraphEdgeFinset {V : Type*} [Fintype V] (G : Digraph V) : Finset (V × V) := by
  classical
  exact Finset.univ.filter fun e : V × V ↦ G.Adj e.1 e.2

/-- Membership in `digraphEdgeFinset`. -/
@[simp]
theorem mem_digraphEdgeFinset {V : Type*} [Fintype V] {G : Digraph V} {e : V × V} :
    e ∈ digraphEdgeFinset G ↔ G.Adj e.1 e.2 := by
  classical
  simp [digraphEdgeFinset]

/-- The number of directed edges of a `Digraph V` on a finite vertex type. -/
noncomputable def digraphEdgeCount {V : Type*} [Fintype V] (G : Digraph V) : ℕ :=
  (digraphEdgeFinset G).card

/-- `digraphEdgeCount G` equals the cardinality of `digraphEdgeFinset G`. -/
theorem digraphEdgeCount_eq_card {V : Type*} [Fintype V] (G : Digraph V) :
    digraphEdgeCount G = (digraphEdgeFinset G).card := by
  rfl

/-- Subgraph inclusion is monotone on `digraphEdgeCount`. -/
theorem digraphEdgeCount_mono {V : Type*} [Fintype V] {G H : Digraph V} (hle : G ≤ H) :
    digraphEdgeCount G ≤ digraphEdgeCount H := by
  refine Finset.card_le_card fun e he ↦ ?_
  rw [mem_digraphEdgeFinset] at he ⊢
  exact hle he

/-- The empty digraph has `0` edges. -/
@[simp]
theorem digraphEdgeCount_bot {V : Type*} [Fintype V] :
    digraphEdgeCount (⊥ : Digraph V) = 0 := by
  simp [digraphEdgeCount, digraphEdgeFinset]

/-- Union bound on the edge count of a join of two digraphs. -/
theorem digraphEdgeCount_sup_le {V : Type*} [Fintype V] (G H : Digraph V) :
    digraphEdgeCount (G ⊔ H) ≤ digraphEdgeCount G + digraphEdgeCount H := by
  classical
  have hsub : digraphEdgeFinset (G ⊔ H) ⊆ digraphEdgeFinset G ∪ digraphEdgeFinset H := by
    intro e he
    rw [mem_digraphEdgeFinset, Digraph.sup_adj] at he
    rw [Finset.mem_union, mem_digraphEdgeFinset, mem_digraphEdgeFinset]
    exact he
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

end Papers.arxiv_0912_2815
