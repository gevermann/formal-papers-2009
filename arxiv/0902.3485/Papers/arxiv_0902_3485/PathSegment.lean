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

public import CslibFrontier.GameTheory.Network.InfluenceModels
public import Papers.arxiv_0902_3485.Model
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-!
# Path-Segment Geometry and Product-Measure Helpers

This module provides shared helper lemmas for Sections 2.1 and 3 of Arthur, Motwani, Sharma, and
Xu, *"Pricing strategies for viral marketing on Social Networks"* (`arXiv:0902.3485`):

1. Elementary `unitMeasure` and `thresholdMeasure` evaluation formulas on intervals.
2. Finite-fiber measurability helpers for synchronous cascade traces.
3. Exact neighbor classification (`PathNeighbors`) and prefix-suffix convexity
   (`path_convex_prefix_or_suffix`, `path_left_active_precedes`) along induced degree-`≤ 2` path
   segments, reused by both `ICM.lean` and `LTM.lean`.
-/

public section

namespace Papers.arxiv_0902_3485

open MeasureTheory Cslib.GameTheory.Network

universe u

/-! ### Measure Helpers on `unitMeasure` and `thresholdMeasure` -/

/-- Under `unitMeasure` (uniform on `[0, 1]`), the interval `(-∞, a]` has probability `a` for
`a ∈ [0, 1]`. -/
theorem unitMeasure_real_Iic {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    unitMeasure.real (Set.Iic a) = a := by
  have hset : Set.Iic a ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 a :=
    Set.Subset.antisymm (fun _ ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩) fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans ha1⟩
  rw [unitMeasure_def, measureReal_def, Measure.restrict_apply measurableSet_Iic, hset,
    Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal ha0]

/-- Under `unitMeasure`, the interval `(a, ∞)` has probability `1 - a` for `a ∈ [0, 1]`. -/
theorem unitMeasure_real_Ioi {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    unitMeasure.real (Set.Ioi a) = 1 - a := by
  have hcompl : Set.Ioi a = (Set.Iic a)ᶜ := (Set.compl_Iic (a := a)).symm
  rw [hcompl, probReal_compl_eq_one_sub measurableSet_Iic, unitMeasure_real_Iic ha0 ha1]

/-- Under `thresholdMeasure ι`, a single coordinate satisfies `ω i ≤ a` with probability `a` for
`a ∈ [0, 1]`. -/
theorem thresholdMeasure_real_coord_Iic {ι : Type u} [Fintype ι] (i : ι)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (thresholdMeasure ι).real {ω : ι → ℝ | ω i ≤ a} = a := by
  have hmp : MeasurePreserving (fun ω : ι → ℝ ↦ ω i) (thresholdMeasure ι) unitMeasure := by
    rw [thresholdMeasure_def]
    exact MeasureTheory.measurePreserving_eval (fun _ : ι ↦ unitMeasure) i
  have hpre : {ω : ι → ℝ | ω i ≤ a} = (fun ω : ι → ℝ ↦ ω i) ⁻¹' Set.Iic a := rfl
  rw [hpre, measureReal_def, hmp.measure_preimage measurableSet_Iic.nullMeasurableSet,
    ← measureReal_def, unitMeasure_real_Iic ha0 ha1]

/-- Integrating an indicator `if z ≤ a then c else 0` against `unitMeasure` yields `a * c`. -/
theorem integral_ite_le_unitMeasure {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (c : ℝ) :
    ∫ z, (if z ≤ a then c else 0) ∂unitMeasure = a * c := by
  have hfn : (fun z : ℝ ↦ if z ≤ a then c else 0) = Set.indicator (Set.Iic a) (fun _ ↦ c) := by
    ext z; by_cases h : z ≤ a <;> simp [Set.indicator, h]
  rw [hfn, integral_indicator_const _ measurableSet_Iic, smul_eq_mul, unitMeasure_real_Iic ha0 ha1]

/-- Integrating an indicator `if a < z then c else 0` against `unitMeasure` yields `(1 - a) * c`.
-/
theorem integral_ite_lt_unitMeasure {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (c : ℝ) :
    ∫ z, (if a < z then c else 0) ∂unitMeasure = (1 - a) * c := by
  have hfn : (fun z : ℝ ↦ if a < z then c else 0) = Set.indicator (Set.Ioi a) (fun _ ↦ c) := by
    ext z; by_cases h : a < z <;> simp [Set.indicator, h]
  rw [hfn, integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, unitMeasure_real_Ioi ha0 ha1]

/-- Any real-valued function depending measurably on `ω` and arbitrarily on the discrete round-`t`
cascade trace is measurable. -/
theorem measurable_of_cascadeTrace_fn {M : BuyerModel.{u}} {V : Type u} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S₀ : Finset V)
    (π : AdaptiveStrategy V M.Action) (t : ℕ)
    (F : Finset V × Finset V × List (Finset V) → M.Sample V → ℝ)
    (hF : ∀ p, Measurable (F p)) :
    Measurable fun ω : M.Sample V ↦ F ((cascadeState M G S₀ π ω t).active,
      (cascadeState M G S₀ π ω t).frontier, (cascadeState M G S₀ π ω t).history) ω := by
  classical
  obtain ⟨T, hT, hTmeas⟩ := exists_finset_measurable_cascadeTrace M G S₀ π t
  have heq : (fun ω : M.Sample V ↦ F ((cascadeState M G S₀ π ω t).active,
      (cascadeState M G S₀ π ω t).frontier, (cascadeState M G S₀ π ω t).history) ω) =
      fun ω ↦ ∑ p ∈ T, Set.indicator {ω' | ((cascadeState M G S₀ π ω' t).active,
        (cascadeState M G S₀ π ω' t).frontier, (cascadeState M G S₀ π ω' t).history) = p}
        (F p) ω := by
    ext ω
    rw [Finset.sum_eq_single ((cascadeState M G S₀ π ω t).active,
        (cascadeState M G S₀ π ω t).frontier, (cascadeState M G S₀ π ω t).history)]
    · simp [Set.indicator]
    · intro p _ hne; simp [Set.indicator, Ne.symm hne]
    · intro hnot; exact (hnot (hT ω)).elim
  rw [heq]
  exact Finset.measurable_sum T fun p hp ↦ (hF p).indicator (hTmeas p hp)

/-! ### Path-Segment Geometry and Prefix-Suffix Convexity -/

section PathGeometry

variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
/-- Consecutive elements of an `IsPathSegment` list are adjacent in `G`. -/
theorem pathSegment_getElem_adj {S₀ : Finset V} {ps : List V} (hps : IsPathSegment G S₀ ps)
    {i : ℕ} (hi : i + 1 < ps.length) : G.Adj ps[i] ps[i + 1] :=
  List.isChain_iff_getElem.mp hps.chain i hi

/-- Every interior vertex of an `IsPathSegment` has exactly its two path neighbors in `G`. -/
theorem pathSegment_interior_neighbors {S₀ : Finset V} {ps : List V}
    (hps : IsPathSegment G S₀ ps) {i : ℕ} (hi0 : 0 < i) (hik : i + 1 < ps.length) :
    G.neighborFinset ps[i] = {ps[i - 1], ps[i + 1]} := by
  have h1 : ps[i - 1] ∈ G.neighborFinset ps[i] := by
    rw [SimpleGraph.mem_neighborFinset]
    have h := pathSegment_getElem_adj G hps (i := i - 1) (by omega)
    have hidx : i - 1 + 1 = i := by omega
    simp only [hidx] at h
    exact h.symm
  have h2 : ps[i + 1] ∈ G.neighborFinset ps[i] :=
    (SimpleGraph.mem_neighborFinset G _ _).mpr (pathSegment_getElem_adj G hps hik)
  have hne : ps[i - 1] ≠ ps[i + 1] := fun heq ↦ by
    have := (List.Nodup.getElem_inj_iff hps.nodup).mp heq; omega
  have hsub : ({ps[i - 1], ps[i + 1]} : Finset V) ⊆ G.neighborFinset ps[i] := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hcard_le : (G.neighborFinset ps[i]).card ≤ ({ps[i - 1], ps[i + 1]} : Finset V).card := by
    rw [Finset.card_pair hne, SimpleGraph.card_neighborFinset_eq_degree]
    exact hps.deg_le_two ps[i] (List.getElem_mem (by omega))
  exact (Finset.eq_of_subset_of_card_le hsub hcard_le).symm

omit [DecidableEq V] in
/-- Reversing a path segment preserves `IsPathSegment`. -/
theorem isPathSegment_reverse {S₀ : Finset V} {ps : List V} (hps : IsPathSegment G S₀ ps) :
    IsPathSegment G S₀ ps.reverse where
  nodup := List.nodup_reverse.mpr hps.nodup
  disjoint_seed v hv := hps.disjoint_seed v (List.mem_reverse.mp hv)
  chain := List.isChain_reverse.mpr (hps.chain.imp fun _ _ h ↦ h.symm)
  deg_le_two v hv := hps.deg_le_two v (List.mem_reverse.mp hv)

/-- If a path segment of length `≥ 3` closes into a cycle (`ps[0] ~ ps[k-1]`), then no vertex in
`ps` has any neighbor outside `ps`, so no vertex in `ps` ever becomes active. -/
theorem pathSegment_cycle_inactive (M : BuyerModel.{u}) {S₀ : Finset V} {ps : List V}
    (hps : IsPathSegment G S₀ ps) (h3 : 3 ≤ ps.length)
    (hcyc : G.Adj ps[0] ps[ps.length - 1]) (π : AdaptiveStrategy V M.Action) (ω : M.Sample V) :
    ∀ t : ℕ, ∀ v ∈ ps, v ∉ (cascadeState M G S₀ π ω t).active := by
  have hclosed : ∀ v ∈ ps, ∀ u : V, G.Adj u v → u ∈ ps := by
    intro v hv u huv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    by_cases hi0 : i = 0
    · subst hi0
      have h1 : ps[1] ∈ G.neighborFinset ps[0] :=
        (SimpleGraph.mem_neighborFinset G _ _).mpr (pathSegment_getElem_adj G hps (by omega))
      have h2 : ps[ps.length - 1] ∈ G.neighborFinset ps[0] :=
        (SimpleGraph.mem_neighborFinset G _ _).mpr hcyc
      have hne : ps[1] ≠ ps[ps.length - 1] := fun heq ↦ by
        have := (List.Nodup.getElem_inj_iff hps.nodup).mp heq; omega
      have hsub : ({ps[1], ps[ps.length - 1]} : Finset V) ⊆ G.neighborFinset ps[0] := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have heq : G.neighborFinset ps[0] = {ps[1], ps[ps.length - 1]} := by
        refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
        rw [Finset.card_pair hne, SimpleGraph.card_neighborFinset_eq_degree]
        exact hps.deg_le_two _ (List.getElem_mem hi)
      have hum : u ∈ ({ps[1], ps[ps.length - 1]} : Finset V) :=
        heq ▸ (SimpleGraph.mem_neighborFinset G _ _).mpr huv.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hum
      rcases hum with rfl | rfl <;> exact List.getElem_mem _
    · by_cases hil : i + 1 = ps.length
      · have h1 : ps[0] ∈ G.neighborFinset ps[i] := by
          rw [SimpleGraph.mem_neighborFinset]
          have hidx : ps.length - 1 = i := by omega
          simpa [hidx] using hcyc.symm
        have h2 : ps[i - 1] ∈ G.neighborFinset ps[i] := by
          rw [SimpleGraph.mem_neighborFinset]
          have h := pathSegment_getElem_adj G hps (i := i - 1) (by omega)
          have hidx : i - 1 + 1 = i := by omega
          simp only [hidx] at h; exact h.symm
        have hne : ps[0] ≠ ps[i - 1] := fun heq ↦ by
          have := (List.Nodup.getElem_inj_iff hps.nodup).mp heq; omega
        have hsub : ({ps[0], ps[i - 1]} : Finset V) ⊆ G.neighborFinset ps[i] := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have heq : G.neighborFinset ps[i] = {ps[0], ps[i - 1]} := by
          refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
          rw [Finset.card_pair hne, SimpleGraph.card_neighborFinset_eq_degree]
          exact hps.deg_le_two _ (List.getElem_mem hi)
        have hum : u ∈ ({ps[0], ps[i - 1]} : Finset V) :=
          heq ▸ (SimpleGraph.mem_neighborFinset G _ _).mpr huv.symm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hum
        rcases hum with rfl | rfl <;> exact List.getElem_mem _
      · have heq := pathSegment_interior_neighbors G hps (i := i) (by omega) (by omega)
        have hum : u ∈ ({ps[i - 1], ps[i + 1]} : Finset V) :=
          heq ▸ (SimpleGraph.mem_neighborFinset G _ _).mpr huv.symm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hum
        rcases hum with rfl | rfl <;> exact List.getElem_mem _
  intro t
  induction t with
  | zero =>
    intro v hv
    simpa [cascadeState_zero] using hps.disjoint_seed v hv
  | succ t ih =>
    intro v hv hmem
    rw [cascadeState_succ, cascadeStep_active, Finset.mem_union] at hmem
    rcases hmem with hprev | hfr
    · exact ih v hv hprev
    · obtain ⟨-, ⟨u, hufr, huv⟩, -⟩ := (mem_cascadeStep_frontier M G).mp hfr
      exact ih u (hclosed v hv u huv) (cascadeState_frontier_subset_active M G S₀ π ω t hufr)

/-- Left and right neighbor assignments along a non-cyclic path segment `ps`. -/
structure PathNeighbors (ps : List V) where
  /-- Left neighbor of `ps[i]` (equals `ps[i-1]` for `i > 0`, or the left external neighbor). -/
  leftNbr : Fin ps.length → Option V
  /-- Right neighbor of `ps[i]` (equals `ps[i+1]` for `i + 1 < k`, or right external neighbor). -/
  rightNbr : Fin ps.length → Option V
  /-- For `i > 0`, the left neighbor is `ps[i - 1]`. -/
  left_succ : ∀ (i : Fin ps.length) (hi : 0 < i.1), leftNbr i = some ps[i.1 - 1]
  /-- For `i + 1 < ps.length`, the right neighbor is `ps[i + 1]`. -/
  right_pred : ∀ (i : Fin ps.length) (hi : i.1 + 1 < ps.length), rightNbr i = some ps[i.1 + 1]
  /-- Any left external neighbor of `ps[0]` lies outside `ps`. -/
  left_zero_notMem : ∀ (h0 : 0 < ps.length) (u : V), leftNbr ⟨0, h0⟩ = some u → u ∉ ps
  /-- Any right external neighbor of `ps[k - 1]` lies outside `ps`. -/
  right_last_notMem : ∀ (h0 : 0 < ps.length) (u : V),
    rightNbr ⟨ps.length - 1, Nat.sub_lt h0 one_pos⟩ = some u → u ∉ ps
  /-- Every graph neighbor of `ps[i]` is either its left neighbor or its right neighbor. -/
  adj_cover : ∀ (i : Fin ps.length) (u : V),
    G.Adj u ps[i.1] → some u = leftNbr i ∨ some u = rightNbr i
  /-- Left and right neighbors of `ps[i]` are always distinct when both exist. -/
  left_ne_right : ∀ (i : Fin ps.length) (u : V),
    leftNbr i = some u → rightNbr i = some u → False
  /-- If `leftNbr i = some u`, then `u` is adjacent to `ps[i]`. -/
  left_adj : ∀ (i : Fin ps.length) (u : V), leftNbr i = some u → G.Adj u ps[i.1]
  /-- If `rightNbr i = some u`, then `u` is adjacent to `ps[i]`. -/
  right_adj : ∀ (i : Fin ps.length) (u : V), rightNbr i = some u → G.Adj u ps[i.1]

/-- Reverse a `PathNeighbors` structure along `ps.reverse`, swapping left and right neighbors. -/
@[expose] def PathNeighbors.reverse {ps : List V} (pn : PathNeighbors G ps) :
    PathNeighbors G ps.reverse where
  leftNbr i := pn.rightNbr ⟨ps.length - 1 - i.1, by have := i.2; simp at this; omega⟩
  rightNbr i := pn.leftNbr ⟨ps.length - 1 - i.1, by have := i.2; simp at this; omega⟩
  left_succ i hi := by
    have hlen : i.1 < ps.length := by simpa using i.2
    have hlt : ps.length - 1 - i.1 + 1 < ps.length := by omega
    rw [pn.right_pred ⟨ps.length - 1 - i.1, by omega⟩ hlt]
    congr 1
    rw [List.getElem_reverse]
    congr 1; dsimp only; omega
  right_pred i hi := by
    have hlen : i.1 + 1 < ps.length := by simpa using hi
    have hpos : 0 < ps.length - 1 - i.1 := by omega
    rw [pn.left_succ ⟨ps.length - 1 - i.1, by omega⟩ hpos]
    congr 1
    rw [List.getElem_reverse]
    congr 1
  left_zero_notMem h0 u hu hmem := by
    have hlen : 0 < ps.length := by simpa using h0
    have hidx : (⟨ps.length - 1 - 0, by omega⟩ : Fin ps.length) =
        ⟨ps.length - 1, Nat.sub_lt hlen one_pos⟩ := Fin.ext (by dsimp only; omega)
    rw [hidx] at hu
    exact pn.right_last_notMem hlen u hu (List.mem_reverse.mp hmem)
  right_last_notMem h0 u hu hmem := by
    have hlen : 0 < ps.length := by simpa using h0
    have hidx : (⟨ps.length - 1 - (ps.reverse.length - 1), by simp; omega⟩ : Fin ps.length) =
        ⟨0, hlen⟩ := Fin.ext (by dsimp only; simp)
    rw [hidx] at hu
    exact pn.left_zero_notMem hlen u hu (List.mem_reverse.mp hmem)
  adj_cover i u huv := by
    have hlen : i.1 < ps.length := by simpa using i.2
    rw [List.getElem_reverse] at huv
    exact (pn.adj_cover ⟨ps.length - 1 - i.1, by omega⟩ u huv).symm
  left_ne_right i u hL hR := by
    have hlen : i.1 < ps.length := by simpa using i.2
    exact pn.left_ne_right ⟨ps.length - 1 - i.1, by omega⟩ u hR hL
  left_adj i u hL := by
    have hlen : i.1 < ps.length := by simpa using i.2
    rw [List.getElem_reverse]
    exact pn.right_adj ⟨ps.length - 1 - i.1, by omega⟩ u hL
  right_adj i u hR := by
    have hlen : i.1 < ps.length := by simpa using i.2
    rw [List.getElem_reverse]
    exact pn.left_adj ⟨ps.length - 1 - i.1, by omega⟩ u hR

omit [DecidableEq V] in
/-- Every nonempty non-cyclic `IsPathSegment` admits a `PathNeighbors` assignment. -/
theorem exists_pathNeighbors {S₀ : Finset V} {ps : List V} (hps : IsPathSegment G S₀ ps)
    (hne : 0 < ps.length)
    (hncyc : ∀ h3 : 3 ≤ ps.length, ¬G.Adj ps[0] ps[ps.length - 1]) :
    Nonempty (PathNeighbors G ps) := by
  classical
  by_cases h1 : ps.length = 1
  · have hdeg : (G.neighborFinset ps[0]).card ≤ 2 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact hps.deg_le_two _ (List.getElem_mem hne)
    let ns := (G.neighborFinset ps[0]).toList
    have hns_len : ns.length ≤ 2 := by simpa [ns] using hdeg
    have hns_nd : ns.Nodup := Finset.nodup_toList _
    have hmem_ns : ∀ u, u ∈ ns ↔ G.Adj u ps[0] := fun u ↦ by
      simp [ns, SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
    refine ⟨{
      leftNbr := fun _ ↦ ns[0]?
      rightNbr := fun _ ↦ ns[1]?
      left_succ := fun i hi ↦ by have := i.2; omega
      right_pred := fun i hi ↦ by omega
      left_zero_notMem := fun _ u hu hmem ↦ by
        have hadj : G.Adj u ps[0] := (hmem_ns u).mp (List.mem_of_getElem? hu)
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
        have hj0 : j = 0 := by omega
        subst hj0
        exact G.loopless.irrefl _ hadj
      right_last_notMem := fun _ u hu hmem ↦ by
        have hadj : G.Adj u ps[0] := (hmem_ns u).mp (List.mem_of_getElem? hu)
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
        have hj0 : j = 0 := by omega
        subst hj0
        exact G.loopless.irrefl _ hadj
      adj_cover := fun i u huv ↦ by
        have hi0 : i.1 = 0 := by have := i.2; omega
        have huv0 : G.Adj u ps[0] := by simpa [hi0] using huv
        have hu : u ∈ ns := (hmem_ns u).mpr huv0
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
        have hj2 : j = 0 ∨ j = 1 := by omega
        rcases hj2 with rfl | rfl
        · left; exact (List.getElem?_eq_getElem hj).symm
        · right; exact (List.getElem?_eq_getElem hj).symm
      left_ne_right := fun _ u hL hR ↦ by
        obtain ⟨h0, h0eq⟩ := List.getElem?_eq_some_iff.mp hL
        obtain ⟨h1', h1eq⟩ := List.getElem?_eq_some_iff.mp hR
        have := (List.Nodup.getElem_inj_iff hns_nd).mp (h0eq.trans h1eq.symm); omega
      left_adj := fun i u hu ↦ by
        have hi0 : i.1 = 0 := by have := i.2; omega
        have hadj := (hmem_ns u).mp (List.mem_of_getElem? hu)
        simpa [hi0] using hadj
      right_adj := fun i u hu ↦ by
        have hi0 : i.1 = 0 := by have := i.2; omega
        have hadj := (hmem_ns u).mp (List.mem_of_getElem? hu)
        simpa [hi0] using hadj
    }⟩
  · have h2 : 2 ≤ ps.length := by omega
    let extLSet := (G.neighborFinset ps[0]).erase ps[1]
    let extRSet := (G.neighborFinset ps[ps.length - 1]).erase ps[ps.length - 2]
    have hLcard : extLSet.card ≤ 1 := by
      have h1mem : ps[1] ∈ G.neighborFinset ps[0] :=
        (SimpleGraph.mem_neighborFinset G _ _).mpr (pathSegment_getElem_adj G hps (by omega))
      rw [Finset.card_erase_of_mem h1mem, SimpleGraph.card_neighborFinset_eq_degree]
      have := hps.deg_le_two _ (List.getElem_mem hne); omega
    have hRcard : extRSet.card ≤ 1 := by
      have hrmem : ps[ps.length - 2] ∈ G.neighborFinset ps[ps.length - 1] := by
        rw [SimpleGraph.mem_neighborFinset]
        have h := pathSegment_getElem_adj G hps (i := ps.length - 2) (by omega)
        have hidx : ps.length - 2 + 1 = ps.length - 1 := by omega
        simp only [hidx] at h; exact h.symm
      rw [Finset.card_erase_of_mem hrmem, SimpleGraph.card_neighborFinset_eq_degree]
      have := hps.deg_le_two ps[ps.length - 1] (List.getElem_mem (by omega)); omega
    let extL : Option V := extLSet.toList[0]?
    let extR : Option V := extRSet.toList[0]?
    have hextL_mem : ∀ u, extL = some u → u ∈ extLSet := fun u hu ↦
      Finset.mem_toList.mp (List.mem_of_getElem? hu)
    have hextR_mem : ∀ u, extR = some u → u ∈ extRSet := fun u hu ↦
      Finset.mem_toList.mp (List.mem_of_getElem? hu)
    have hextL_eq : ∀ u ∈ extLSet, extL = some u := fun u hu ↦ by
      have hlen : extLSet.toList.length = 1 := by
        have hpos : 0 < extLSet.card := Finset.card_pos.mpr ⟨u, hu⟩
        simpa using (by omega : extLSet.card = 1)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hu)
      have hj0 : j = 0 := by omega
      subst hj0
      exact List.getElem?_eq_getElem hj
    have hextR_eq : ∀ u ∈ extRSet, extR = some u := fun u hu ↦ by
      have hlen : extRSet.toList.length = 1 := by
        have hpos : 0 < extRSet.card := Finset.card_pos.mpr ⟨u, hu⟩
        simpa using (by omega : extRSet.card = 1)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hu)
      have hj0 : j = 0 := by omega
      subst hj0
      exact List.getElem?_eq_getElem hj
    have hextL_notMem : ∀ u, extL = some u → u ∉ ps := by
      intro u hu hmem
      obtain ⟨hne1, hadj0⟩ := Finset.mem_erase.mp (hextL_mem u hu)
      rw [SimpleGraph.mem_neighborFinset] at hadj0
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
      by_cases hj0 : j = 0
      · subst hj0; exact G.loopless.irrefl _ hadj0
      by_cases hj1 : j = 1
      · subst hj1; exact hne1 rfl
      by_cases hjl : j + 1 = ps.length
      · have h3 : 3 ≤ ps.length := by omega
        have hidx : j = ps.length - 1 := by omega
        have hadj' : G.Adj ps[0] ps[ps.length - 1] := by simpa [hidx] using hadj0
        exact hncyc h3 hadj'
      · have hnb := pathSegment_interior_neighbors G hps (i := j) (by omega) (by omega)
        have h0in : ps[0] ∈ ({ps[j - 1], ps[j + 1]} : Finset V) :=
          hnb ▸ (SimpleGraph.mem_neighborFinset G _ _).mpr hadj0.symm
        simp only [Finset.mem_insert, Finset.mem_singleton] at h0in
        rcases h0in with h0l | h0r
        · have := (List.Nodup.getElem_inj_iff hps.nodup).mp h0l; omega
        · have := (List.Nodup.getElem_inj_iff hps.nodup).mp h0r; omega
    have hextR_notMem : ∀ u, extR = some u → u ∉ ps := by
      intro u hu hmem
      obtain ⟨hne2, hadjl⟩ := Finset.mem_erase.mp (hextR_mem u hu)
      rw [SimpleGraph.mem_neighborFinset] at hadjl
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
      by_cases hjl : j + 1 = ps.length
      · have hidx : j = ps.length - 1 := by omega
        simp [hidx] at hadjl
      by_cases hjl2 : j + 2 = ps.length
      · have hidx : j = ps.length - 2 := by omega
        exact hne2 (by simp [hidx])
      by_cases hj0 : j = 0
      · subst hj0
        exact hncyc (by omega) hadjl.symm
      · have hnb := pathSegment_interior_neighbors G hps (i := j) (by omega) (by omega)
        have hlin : ps[ps.length - 1] ∈ ({ps[j - 1], ps[j + 1]} : Finset V) :=
          hnb ▸ (SimpleGraph.mem_neighborFinset G _ _).mpr hadjl.symm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hlin
        rcases hlin with hll | hlr
        · have := (List.Nodup.getElem_inj_iff hps.nodup).mp hll; omega
        · have := (List.Nodup.getElem_inj_iff hps.nodup).mp hlr; omega
    refine ⟨{
      leftNbr := fun i ↦ if hi : 0 < i.1 then some ps[i.1 - 1] else extL
      rightNbr := fun i ↦ if hi : i.1 + 1 < ps.length then some ps[i.1 + 1] else extR
      left_succ := fun i hi ↦ dite_eq_left hi
      right_pred := fun i hi ↦ dite_eq_left hi
      left_zero_notMem := fun _ u hu ↦ by
        simp only [Nat.not_lt_zero, ↓reduceDIte] at hu
        exact hextL_notMem u hu
      right_last_notMem := fun _ u hu ↦ by
        have hnot : ¬(ps.length - 1 + 1 < ps.length) := by omega
        simp only [hnot, ↓reduceDIte] at hu
        exact hextR_notMem u hu
      adj_cover := fun i u huv ↦ by
        have hi_lt := i.2
        by_cases hi0 : 0 < i.1
        · by_cases hil : i.1 + 1 < ps.length
          · have hnb := pathSegment_interior_neighbors G hps hi0 hil
            have hum : u ∈ ({ps[i.1 - 1], ps[i.1 + 1]} : Finset V) :=
              hnb ▸ (SimpleGraph.mem_neighborFinset G _ _).mpr huv.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hum
            rcases hum with rfl | rfl
            · left; simp [hi0]
            · right; simp [hil]
          · have hil_eq : i.1 = ps.length - 1 := by omega
            by_cases hu2 : u = ps[ps.length - 2]
            · left
              have hidx : i.1 - 1 = ps.length - 2 := by omega
              simp [hi0, hu2, hidx]
            · right
              simp only [hil, ↓reduceDIte]
              have hadj' : G.Adj ps[ps.length - 1] u := by simpa [hil_eq] using huv.symm
              have hmem : u ∈ extRSet := Finset.mem_erase.mpr
                ⟨hu2, (SimpleGraph.mem_neighborFinset G _ _).mpr hadj'⟩
              exact (hextR_eq u hmem).symm
        · have hi_eq : i.1 = 0 := by omega
          have hil : i.1 + 1 < ps.length := by omega
          by_cases hu1 : u = ps[1]
          · right
            have hidx : i.1 + 1 = 1 := by omega
            simp only [hil, ↓reduceDIte, hu1]
            congr 1
            exact getElem_congr_idx hidx.symm
          · left
            simp only [hi0, ↓reduceDIte]
            have hadj' : G.Adj ps[0] u := by simpa [hi_eq] using huv.symm
            have hmem : u ∈ extLSet := Finset.mem_erase.mpr
              ⟨hu1, (SimpleGraph.mem_neighborFinset G _ _).mpr hadj'⟩
            exact (hextL_eq u hmem).symm
      left_ne_right := fun i u hL hR ↦ by
        have hi_lt := i.2
        by_cases hi0 : 0 < i.1
        · simp only [hi0, ↓reduceDIte, Option.some.injEq] at hL
          by_cases hil : i.1 + 1 < ps.length
          · simp only [hil, ↓reduceDIte, Option.some.injEq] at hR
            have := (List.Nodup.getElem_inj_iff hps.nodup).mp (hL.trans hR.symm); omega
          · simp only [hil, ↓reduceDIte] at hR
            exact hextR_notMem u hR (hL ▸ List.getElem_mem _)
        · simp only [hi0, ↓reduceDIte] at hL
          have hil : i.1 + 1 < ps.length := by omega
          simp only [hil, ↓reduceDIte, Option.some.injEq] at hR
          exact hextL_notMem u hL (hR ▸ List.getElem_mem _)
      left_adj := fun i u hL ↦ by
        have hi_lt := i.2
        by_cases hi0 : 0 < i.1
        · simp only [hi0, ↓reduceDIte, Option.some.injEq] at hL
          subst hL
          have h := pathSegment_getElem_adj G hps (i := i.1 - 1) (by omega)
          have hidx : i.1 - 1 + 1 = i.1 := by omega
          simpa [hidx] using h
        · simp only [hi0, ↓reduceDIte] at hL
          have hi_eq : i.1 = 0 := by omega
          have hadj := (SimpleGraph.mem_neighborFinset G _ _).mp
            (Finset.mem_erase.mp (hextL_mem u hL)).2
          simpa [hi_eq] using hadj.symm
      right_adj := fun i u hR ↦ by
        have hi_lt := i.2
        by_cases hil : i.1 + 1 < ps.length
        · simp only [hil, ↓reduceDIte, Option.some.injEq] at hR
          subst hR
          exact (pathSegment_getElem_adj G hps hil).symm
        · simp only [hil, ↓reduceDIte] at hR
          have hil_eq : i.1 = ps.length - 1 := by omega
          have hadj := (SimpleGraph.mem_neighborFinset G _ _).mp
            (Finset.mem_erase.mp (hextR_mem u hR)).2
          simpa [hil_eq] using hadj.symm
    }⟩

/-- Prefix-suffix convexity along a non-cyclic path segment: if `ps[j]` is active at round `t`,
then either the entire prefix `ps[0..j]` or the entire suffix `ps[j..k-1]` is active at round `t`.
-/
theorem path_convex_prefix_or_suffix (M : BuyerModel.{u}) {S₀ : Finset V} {ps : List V}
    (hps : IsPathSegment G S₀ ps) (pn : PathNeighbors G ps)
    (π : AdaptiveStrategy V M.Action) (ω : M.Sample V) :
    ∀ (t : ℕ) (j : Fin ps.length),
      ps[j.1] ∈ (cascadeState M G S₀ π ω t).active →
      (∀ i : Fin ps.length, i.1 ≤ j.1 → ps[i.1] ∈ (cascadeState M G S₀ π ω t).active) ∨
        (∀ i : Fin ps.length, j.1 ≤ i.1 → ps[i.1] ∈ (cascadeState M G S₀ π ω t).active) := by
  intro t
  induction t with
  | zero =>
    intro j hj
    exfalso
    exact hps.disjoint_seed ps[j.1] (List.getElem_mem j.2) (by simpa [cascadeState_zero] using hj)
  | succ t ih =>
    intro j hj
    have hj_lt := j.2
    rw [cascadeState_succ, cascadeStep_active, Finset.mem_union] at hj
    rcases hj with hprev | hfr
    · rcases ih j hprev with hL | hR
      · exact Or.inl fun i hi ↦ cascadeState_active_mono M G S₀ π ω (Nat.le_succ t) (hL i hi)
      · exact Or.inr fun i hi ↦ cascadeState_active_mono M G S₀ π ω (Nat.le_succ t) (hR i hi)
    · obtain ⟨hnot_j, ⟨u, hufr, huv⟩, -⟩ := (mem_cascadeStep_frontier M G).mp hfr
      have huact : u ∈ (cascadeState M G S₀ π ω t).active :=
        cascadeState_frontier_subset_active M G S₀ π ω t hufr
      have hj_now : ps[j.1] ∈ (cascadeState M G S₀ π ω (t + 1)).active := by
        rw [cascadeState_succ, cascadeStep_active]
        exact Finset.mem_union_right _ hfr
      rcases pn.adj_cover j u huv with hL | hR
      · left
        intro i hi
        have hi_lt := i.2
        rcases eq_or_lt_of_le hi with heq | hlt
        · have : i = j := Fin.ext heq; exact this ▸ hj_now
        · have hjpos : 0 < j.1 := by omega
          rw [pn.left_succ j hjpos, Option.some.injEq] at hL
          have hp_act : ps[j.1 - 1] ∈ (cascadeState M G S₀ π ω t).active := hL ▸ huact
          rcases ih ⟨j.1 - 1, by omega⟩ hp_act with hpre | hsuf
          · exact cascadeState_active_mono M G S₀ π ω (Nat.le_succ t)
              (hpre i (by dsimp only; omega))
          · exact (hnot_j (hsuf j (by dsimp only; omega))).elim
      · right
        intro i hi
        have hi_lt := i.2
        rcases eq_or_lt_of_le hi with heq | hlt
        · have : i = j := Fin.ext heq.symm; exact this ▸ hj_now
        · have hjlt : j.1 + 1 < ps.length := by omega
          rw [pn.right_pred j hjlt, Option.some.injEq] at hR
          have hp_act : ps[j.1 + 1] ∈ (cascadeState M G S₀ π ω t).active := hR ▸ huact
          rcases ih ⟨j.1 + 1, hjlt⟩ hp_act with hpre | hsuf
          · exact (hnot_j (hpre j (by dsimp only; omega))).elim
          · exact cascadeState_active_mono M G S₀ π ω (Nat.le_succ t)
              (hsuf i (by dsimp only; omega))

/-- If `ps[j]` is inactive at round `s` while its left neighbor `ps[j - 1]` is active at round `s`,
then every `ps[i]` with `i < j` activated strictly earlier from its left neighbor alone. -/
theorem path_left_active_precedes (M : BuyerModel.{u}) {S₀ : Finset V} {ps : List V}
    (hps : IsPathSegment G S₀ ps) (pn : PathNeighbors G ps)
    (π : AdaptiveStrategy V M.Action) (ω : M.Sample V)
    {s : ℕ} {i j : Fin ps.length} (hij : i.1 < j.1)
    (hj_not : ps[j.1] ∉ (cascadeState M G S₀ π ω s).active)
    (hj1_act : ps[j.1 - 1] ∈ (cascadeState M G S₀ π ω s).active) :
    ∃ t < s, ps[i.1] ∈ (cascadeState M G S₀ π ω (t + 1)).frontier ∧
      (∃ u, pn.leftNbr i = some u ∧ u ∈ (cascadeState M G S₀ π ω t).frontier) ∧
      (∀ w, pn.rightNbr i = some w → w ∉ (cascadeState M G S₀ π ω t).active) := by
  have hi_lt := i.2
  have hj_lt := j.2
  have hi_act : ps[i.1] ∈ (cascadeState M G S₀ π ω s).active := by
    rcases path_convex_prefix_or_suffix G M hps pn π ω s ⟨j.1 - 1, by omega⟩ hj1_act with
      hpre | hsuf
    · exact hpre i (by dsimp only; omega)
    · exact (hj_not (hsuf j (by dsimp only; omega))).elim
  classical
  have hex : ∃ t ≤ s, ps[i.1] ∈ (cascadeState M G S₀ π ω t).active := ⟨s, le_rfl, hi_act⟩
  let t₁ := Nat.find hex
  have ht₁ : t₁ ≤ s ∧ ps[i.1] ∈ (cascadeState M G S₀ π ω t₁).active := Nat.find_spec hex
  have ht₁_pos : 0 < t₁ := by
    by_contra h0
    have h0' : t₁ = 0 := by omega
    exact hps.disjoint_seed ps[i.1] (List.getElem_mem i.2)
      (by simpa [h0', cascadeState_zero] using ht₁.2)
  let t := t₁ - 1
  have ht_succ : t + 1 = t₁ := by omega
  have hi_not_t : ps[i.1] ∉ (cascadeState M G S₀ π ω t).active := fun hmem ↦
    Nat.find_min hex (by omega : t < t₁) ⟨by omega, hmem⟩
  have hi_fr : ps[i.1] ∈ (cascadeState M G S₀ π ω (t + 1)).frontier := by
    have hmem := ht_succ.symm ▸ ht₁.2
    rw [cascadeState_succ, cascadeStep_active, Finset.mem_union] at hmem
    rw [cascadeState_succ]
    exact hmem.resolve_left hi_not_t
  have hright_not : ∀ w, pn.rightNbr i = some w → w ∉ (cascadeState M G S₀ π ω t).active := by
    intro w hw hwact
    have hilt : i.1 + 1 < ps.length := by omega
    rw [pn.right_pred i hilt, Option.some.injEq] at hw
    have hwact' : ps[i.1 + 1] ∈ (cascadeState M G S₀ π ω t).active := hw ▸ hwact
    rcases path_convex_prefix_or_suffix G M hps pn π ω t ⟨i.1 + 1, hilt⟩ hwact' with hpre | hsuf
    · exact hi_not_t (hpre i (by dsimp only; omega))
    · exact hj_not (cascadeState_active_mono M G S₀ π ω (by omega : t ≤ s)
        (hsuf j (by dsimp only; omega)))
  have hi_fr_step : ps[i.1] ∈ (cascadeStep M G π ω (cascadeState M G S₀ π ω t)).frontier := by
    rwa [← cascadeState_succ]
  obtain ⟨-, ⟨u, hufr, hui⟩, -⟩ := (mem_cascadeStep_frontier M G).mp hi_fr_step
  have huL : pn.leftNbr i = some u := by
    rcases pn.adj_cover i u hui with hL | hR
    · exact hL.symm
    · exact (hright_not u hR.symm (cascadeState_frontier_subset_active M G S₀ π ω t hufr)).elim
  exact ⟨t, by omega, hi_fr, ⟨u, huL, hufr⟩, hright_not⟩

end PathGeometry

/-- Sum over the `Finset` of elements of a duplicate-free list equals the sum over `Fin ps.length`.
-/
theorem finset_sum_toFinset_eq_fin_sum {V : Type u} [DecidableEq V] {ps : List V} (hnd : ps.Nodup)
    (f : V → ℝ) :
    ∑ v ∈ ps.toFinset, f v = ∑ i : Fin ps.length, f ps[i.1] := by
  induction ps with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    rw [List.toFinset_cons, Finset.sum_insert (by simp [hnd.1]), ih hnd.2]
    exact (Fin.sum_univ_succ (fun i : Fin (l.length + 1) ↦ f (a :: l)[i.1])).symm

end Papers.arxiv_0902_3485
