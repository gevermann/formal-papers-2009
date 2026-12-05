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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_0902_3485.PathSegment
import CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Multi-Price Independent Cascade Model (`ICM_C`) and Lemma 1

This module formalizes Definition 1 (`main.tex:399-408`) and Lemma 1 (`\label{ICMLem}`,
`main.tex:410-473`) of Arthur, Motwani, Sharma, and Xu, *"Pricing strategies for viral marketing on
Social Networks"* (`arXiv:0902.3485`).

## Main definitions

* `Papers.arxiv_0902_3485.ICMCostFn`: cost function `C : [0, 1] → [0, 1]` with `C(0) = 1`,
  `C(1) = 0`, differentiable within `[0, 1]` at `0` and `1`.
* `Papers.arxiv_0902_3485.twoCouponCostFn`: step cost function for the two-coupon ICM.
* `Papers.arxiv_0902_3485.icmBuyerModel`: `BuyerModel` instance for `ICM_C` on
  `Cslib.GameTheory.Network.thresholdMeasure (V × V)`.

## Main results

* `Papers.arxiv_0902_3485.icm_hasModelComplexity_of_slope`: explicit `8 * max (1 / ε) m ^ 2`
  complexity bound under local slope bounds near `0` and `1`.
* `Papers.arxiv_0902_3485.icm_bounded_complexity`: Lemma 1, Part 1 (`ICM_C` has bounded model
  complexity).
* `Papers.arxiv_0902_3485.icm_lipschitz_complexity`: Lemma 1, Part 2 (`O(m^2)` complexity for
  maximum slope `m`).
* `Papers.arxiv_0902_3485.icm_step_complexity`: Lemma 1, Part 3 (`O(n^2)` complexity for `n`
  regularly spaced steps under the repaired condition `⌊n x⌋ = ⌊n y⌋`).
* `Papers.arxiv_0902_3485.icm_literal_div_step_impossible`: witness showing the literal floor
  condition `⌊x / n⌋ = ⌊y / n⌋` in `main.tex:418-419` is incompatible with `C(0) = 1, C(1) = 0`
  for `n ≥ 2`.
-/

public section

namespace Papers.arxiv_0902_3485

open MeasureTheory Cslib.GameTheory.Network

universe u

/-! ### Definition 1: Cost Function and `ICM_C` Buyer Model -/

/-- Cost function `C : [0, 1] → [0, 1]` for the multi-price Independent Cascade Model `ICM_C`
(Definition 1, `main.tex:399-408`): `C(0) = 1`, `C(1) = 0`, `C` maps `[0, 1]` into `[0, 1]`, and
`C` is differentiable within `[0, 1]` at `0` and `1`. -/
structure ICMCostFn where
  /-- Cost (price) function `C(x)` associated with acceptance probability `x ∈ [0, 1]`. -/
  C : ℝ → ℝ
  /-- `C(0) = 1`: full price yields acceptance probability `0`. -/
  C_zero : C 0 = 1
  /-- `C(1) = 0`: price `0` yields acceptance probability `1`. -/
  C_one : C 1 = 0
  /-- Prices on `[0, 1]` are nonnegative. -/
  C_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ C x
  /-- Prices on `[0, 1]` are at most `1`. -/
  C_le_one : ∀ x ∈ Set.Icc (0 : ℝ) 1, C x ≤ 1
  /-- Differentiability of `C` at `0` within `[0, 1]`. -/
  diff_zero : DifferentiableWithinAt ℝ C (Set.Icc 0 1) 0
  /-- Differentiability of `C` at `1` within `[0, 1]`. -/
  diff_one : DifferentiableWithinAt ℝ C (Set.Icc 0 1) 1

/-- The two-coupon step cost function (`C(x) = 1` for `x ≤ p`, `0` for `x > p`) for `0 < p < 1`,
used in the adaptivity-gap example (`main.tex:804-812`) and NP-hardness appendix
(`main.tex:1015-1033`). -/
noncomputable def twoCouponCostFn (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) : ICMCostFn where
  C x := if x ≤ p then 1 else 0
  C_zero := by simp [hp0.le]
  C_one := by simp [not_le.mpr hp1]
  C_nonneg x _ := by split_ifs <;> norm_num
  C_le_one x _ := by split_ifs <;> norm_num
  diff_zero := by
    have hev : (fun x : ℝ ↦ if x ≤ p then (1 : ℝ) else 0) =ᶠ[nhdsWithin 0 (Set.Icc 0 1)]
        fun _ ↦ (1 : ℝ) := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hp0)] with x hx
      simp [le_of_lt hx]
    exact (differentiableWithinAt_const (1 : ℝ)).congr_of_eventuallyEq hev (by simp [hp0.le])
  diff_one := by
    have hev : (fun x : ℝ ↦ if x ≤ p then (1 : ℝ) else 0) =ᶠ[nhdsWithin 1 (Set.Icc 0 1)]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hp1)] with x hx
      simp [not_le.mpr hx]
    exact (differentiableWithinAt_const (0 : ℝ)).congr_of_eventuallyEq hev
      (by simp [not_le.mpr hp1])

theorem twoCouponCostFn_apply (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (x : ℝ) :
    (twoCouponCostFn p hp0 hp1).C x = if x ≤ p then 1 else 0 := by rfl

/-- Multi-price **Independent Cascade Model** `ICM_C` (`main.tex:399-408`) realized as a
`BuyerModel` on the independent uniform edge-threshold space `thresholdMeasure (V × V)`.
Each action is an acceptance probability `a ∈ [0, 1]` offered at price `C(a)`; `a = 1` is the
free action (`C(1) = 0`). -/
noncomputable abbrev icmBuyerModel (C : ICMCostFn) : BuyerModel.{u} where
  Action := Set.Icc (0 : ℝ) 1
  price a := C.C a.1
  price_nonneg a := C.C_nonneg a.1 a.2
  price_le_one a := C.C_le_one a.1 a.2
  freeAction := ⟨1, zero_le_one, le_rfl⟩
  price_freeAction := C.C_one
  Sample V _ := V × V → ℝ
  instMeasurableSpace V _ := MeasurableSpace.pi
  sampleMeasure V _ := thresholdMeasure (V × V)
  instIsProbabilityMeasure V _ := inferInstance
  accepts {V} _ _ G _ v ω _ frontier a :=
    (a.1 = 1 ∧ ∃ u ∈ frontier, G.Adj u v) ∨ ∃ u ∈ frontier, G.Adj u v ∧ ω (u, v) ≤ a.1
  measurableSet_accepts {V} _ _ G _ v _ frontier a := by
    rw [Set.ofPred_or]
    refine MeasurableSet.union (MeasurableSet.const _) ?_
    have heq : {ω : V × V → ℝ | ∃ u ∈ frontier, G.Adj u v ∧ ω (u, v) ≤ a.1} =
        ⋃ u ∈ frontier.filter (fun u ↦ G.Adj u v), {ω : V × V → ℝ | ω (u, v) ≤ a.1} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter]
      exact ⟨fun ⟨u, hu, hadj, hle⟩ ↦ ⟨u, ⟨hu, hadj⟩, hle⟩,
        fun ⟨u, ⟨hu, hadj⟩, hle⟩ ↦ ⟨u, hu, hadj, hle⟩⟩
    rw [heq]
    exact Finset.measurableSet_biUnion _ fun u _ ↦
      (measurableSet_Iic (a := a.1)).preimage (measurable_pi_apply (u, v))
  accepts_free {V} _ _ _ _ _ _ _ _ hrec := Or.inl ⟨rfl, hrec⟩

theorem icmBuyerModel_sampleMeasure (C : ICMCostFn) (V : Type u) [Fintype V] :
    (icmBuyerModel.{u} C).sampleMeasure V = thresholdMeasure (V × V) := by rfl

theorem icmBuyerModel_price (C : ICMCostFn) (a : (icmBuyerModel.{u} C).Action) :
    (icmBuyerModel.{u} C).price a = C.C a.1 := by rfl

theorem icmBuyerModel_accepts_iff (C : ICMCostFn) {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (ω : V × V → ℝ) (active frontier : Finset V)
    (a : Set.Icc (0 : ℝ) 1) :
    (icmBuyerModel.{u} C).accepts G v ω active frontier a ↔
      (a.1 = 1 ∧ ∃ u ∈ frontier, G.Adj u v) ∨ ∃ u ∈ frontier, G.Adj u v ∧ ω (u, v) ≤ a.1 := by
  rfl

/-! ### Path-Revenue Bound for `ICM_C` via Single-Coordinate Independence -/

private noncomputable abbrev MI (C : ICMCostFn) : BuyerModel.{u} := icmBuyerModel.{u} C

section ICMPathBound

variable (C : ICMCostFn) {V : Type u} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Rightward revenue collected at `ps[i]` when `leftNbr i` is in the frontier at `t` and the edge
threshold succeeds. -/
private noncomputable def icmLeftRev (S₀ : Finset V) (ps : List V) (pn : PathNeighbors G ps)
    (π : AdaptiveStrategy V (icmBuyerModel.{u} C).Action) (i : Fin ps.length)
    (ω : V × V → ℝ) : ℝ := by
  classical
  exact ∑ t ∈ Finset.range (Fintype.card V),
    match pn.leftNbr i with
    | none => 0
    | some u =>
      if u ∈ (cascadeState (MI C) G S₀ π ω t).frontier ∧
          ps[i.1] ∉ (cascadeState (MI C) G S₀ π ω t).active ∧
          ω (u, ps[i.1]) ≤ (π (cascadeState (MI C) G S₀ π ω t).history ps[i.1]).1
      then C.C (π (cascadeState (MI C) G S₀ π ω t).history ps[i.1]).1 else 0

private lemma icm_term_rev_integrable {S₀ : Finset V} {ps : List V}
    (π : AdaptiveStrategy V (icmBuyerModel.{u} C).Action) (i : Fin ps.length) (u : V) (t : ℕ) :
    Integrable (fun ω : V × V → ℝ ↦
      if u ∈ (cascadeState (icmBuyerModel.{u} C) G S₀ π ω t).frontier ∧
          ps[i.1] ∉ (cascadeState (icmBuyerModel.{u} C) G S₀ π ω t).active ∧
          ω (u, ps[i.1]) ≤ (π (cascadeState (icmBuyerModel.{u} C) G S₀ π ω t).history ps[i.1]).1
      then C.C (π (cascadeState (icmBuyerModel.{u} C) G S₀ π ω t).history ps[i.1]).1 else 0)
      (thresholdMeasure (V × V)) := by
  refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
  · refine (measurable_of_cascadeTrace_fn (M := (MI C)) G S₀ π t
      (fun p ω ↦ if u ∈ p.2.1 ∧ ps[i.1] ∉ p.1 ∧ ω (u, ps[i.1]) ≤ (π p.2.2 ps[i.1]).1
        then C.C (π p.2.2 ps[i.1]).1 else 0) fun p ↦ ?_).aestronglyMeasurable
    by_cases hu : u ∈ p.2.1 ∧ ps[i.1] ∉ p.1
    · have hset : MeasurableSet {ω : V × V → ℝ |
          u ∈ p.2.1 ∧ ps[i.1] ∉ p.1 ∧ ω (u, ps[i.1]) ≤ (π p.2.2 ps[i.1]).1} := by
        convert (measurableSet_Iic (a := (π p.2.2 ps[i.1]).1)).preimage
          (f := fun ω : V × V → ℝ ↦ ω (u, ps[i.1])) (measurable_pi_apply (u, ps[i.1])) using 1
        ext ω; simp [hu.1, hu.2]
      exact Measurable.ite hset measurable_const measurable_const
    · convert measurable_const (a := (0 : ℝ)) using 1
      ext ω; exact ite_eq_right fun h ↦ hu ⟨h.1, h.2.1⟩
  · split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg (C.C_nonneg _ (π _ _).2)]
      exact C.C_le_one _ (π _ _).2
    · simp

private lemma icm_term_fail_integrable {S₀ : Finset V} {ps : List V}
    (π : AdaptiveStrategy V (icmBuyerModel.{u} C).Action) (i : Fin ps.length) (u : V) (t : ℕ) :
    Integrable (fun ω : V × V → ℝ ↦
      if u ∈ (cascadeState (icmBuyerModel.{u} C) G S₀ π ω t).frontier ∧
          ps[i.1] ∉ (cascadeState (icmBuyerModel.{u} C) G S₀ π ω t).active ∧
          (π (cascadeState (icmBuyerModel.{u} C) G S₀ π ω t).history ps[i.1]).1 < ω (u, ps[i.1])
      then (1 : ℝ) else 0) (thresholdMeasure (V × V)) := by
  refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun ω ↦ by split_ifs <;> simp)
  refine (measurable_of_cascadeTrace_fn (M := (MI C)) G S₀ π t
    (fun p ω ↦ if u ∈ p.2.1 ∧ ps[i.1] ∉ p.1 ∧ (π p.2.2 ps[i.1]).1 < ω (u, ps[i.1])
      then (1 : ℝ) else 0) fun p ↦ ?_).aestronglyMeasurable
  by_cases hu : u ∈ p.2.1 ∧ ps[i.1] ∉ p.1
  · have hset : MeasurableSet {ω : V × V → ℝ |
        u ∈ p.2.1 ∧ ps[i.1] ∉ p.1 ∧ (π p.2.2 ps[i.1]).1 < ω (u, ps[i.1])} := by
      convert (measurableSet_Ioi (a := (π p.2.2 ps[i.1]).1)).preimage
        (f := fun ω : V × V → ℝ ↦ ω (u, ps[i.1])) (measurable_pi_apply (u, ps[i.1])) using 1
      ext ω; simp [hu.1, hu.2]
    exact Measurable.ite hset measurable_const measurable_const
  · convert measurable_const (a := (0 : ℝ)) using 1
    ext ω; exact ite_eq_right fun h ↦ hu ⟨h.1, h.2.1⟩

private lemma icm_one_sided_path_bound {S₀ : Finset V} {ps : List V}
    (hps : IsPathSegment G S₀ ps) (pn : PathNeighbors G ps)
    (π : AdaptiveStrategy V (icmBuyerModel.{u} C).Action) {Mstar : ℝ} (hM0 : 0 ≤ Mstar)
    (hM : ∀ x ∈ Set.Icc (0 : ℝ) 1, x * C.C x ≤ Mstar * (1 - x)) :
    ∑ i : Fin ps.length,
      ∫ ω, icmLeftRev C G S₀ ps pn π i ω ∂thresholdMeasure (V × V) ≤ Mstar := by
  classical
  let failFn (i : Fin ps.length) (ω : V × V → ℝ) : ℝ :=
    ∑ t ∈ Finset.range (Fintype.card V),
      match pn.leftNbr i with
      | none => 0
      | some u =>
        if u ∈ (cascadeState (MI C) G S₀ π ω t).frontier ∧
            ps[i.1] ∉ (cascadeState (MI C) G S₀ π ω t).active ∧
            (π (cascadeState (MI C) G S₀ π ω t).history ps[i.1]).1 < ω (u, ps[i.1])
        then 1 else 0
  have hu_unique : ∀ (u : V) (ω : V × V → ℝ) {s t : ℕ},
      u ∈ (cascadeState (MI C) G S₀ π ω s).frontier →
      u ∈ (cascadeState (MI C) G S₀ π ω t).frontier → s = t := by
    intro u ω s t hs ht
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Finset.disjoint_left.mp (cascadeState_frontier_disjoint (MI C) G hlt) hs ht
    · exact Finset.disjoint_left.mp (cascadeState_frontier_disjoint (MI C) G hgt) ht hs
  have hstate_upd : ∀ (i : Fin ps.length) (u : V) (ω : V × V → ℝ) (z : ℝ) (t : ℕ),
      (∀ s < t, u ∉ (cascadeState (MI C) G S₀ π ω s).frontier) →
      cascadeState (MI C) G S₀ π ω t =
        cascadeState (MI C) G S₀ π (Function.update ω (u, ps[i.1]) z) t := by
    intro i u ω z t hu_before
    refine cascadeState_eq_of_accepts_congr (MI C) G fun s hs v _ ↦ ?_
    rw [icmBuyerModel_accepts_iff, icmBuyerModel_accepts_iff]
    refine or_congr Iff.rfl ?_
    constructor
    · rintro ⟨w, hw, hadj, hle⟩
      have hne : (w, v) ≠ (u, ps[i.1]) := fun heq ↦ hu_before s hs ((Prod.mk.inj heq).1 ▸ hw)
      exact ⟨w, hw, hadj, by rwa [Function.update_of_ne hne]⟩
    · rintro ⟨w, hw, hadj, hle⟩
      have hne : (w, v) ≠ (u, ps[i.1]) := fun heq ↦ hu_before s hs ((Prod.mk.inj heq).1 ▸ hw)
      exact ⟨w, hw, hadj, by rwa [Function.update_of_ne hne] at hle⟩
  have hfail_int : ∀ i, Integrable (failFn i) (thresholdMeasure (V × V)) := fun i ↦ by
    refine integrable_finsetSum _ fun t _ ↦ ?_
    cases pn.leftNbr i with
    | none => exact integrable_const 0
    | some u => exact icm_term_fail_integrable C G π i u t
  -- Step 1: Resample edge `(u, ps[i])` via `PiUpdate` to show `∫ icmLeftRev i ≤ M* * ∫ failFn i`.
  have hper_i : ∀ i : Fin ps.length,
      ∫ ω, icmLeftRev C G S₀ ps pn π i ω ∂thresholdMeasure (V × V) ≤
        Mstar * ∫ ω, failFn i ω ∂thresholdMeasure (V × V) := by
    intro i
    cases hL : pn.leftNbr i with
    | none =>
      have h0 : icmLeftRev C G S₀ ps pn π i = fun _ ↦ 0 := by ext ω; simp [icmLeftRev, hL]
      have hf0 : failFn i = fun _ ↦ 0 := by ext ω; simp [failFn, hL]
      simp [h0, hf0]
    | some u =>
      have hrev_eq : icmLeftRev C G S₀ ps pn π i =
          fun ω ↦ ∑ t ∈ Finset.range (Fintype.card V),
            if u ∈ (cascadeState (MI C) G S₀ π ω t).frontier ∧
                ps[i.1] ∉ (cascadeState (MI C) G S₀ π ω t).active ∧
                ω (u, ps[i.1]) ≤ (π (cascadeState (MI C) G S₀ π ω t).history ps[i.1]).1
            then C.C (π (cascadeState (MI C) G S₀ π ω t).history ps[i.1]).1 else 0 := by
        ext ω; simp [icmLeftRev, hL]
      have hfail_eq : failFn i = fun ω ↦ ∑ t ∈ Finset.range (Fintype.card V),
          if u ∈ (cascadeState (MI C) G S₀ π ω t).frontier ∧
              ps[i.1] ∉ (cascadeState (MI C) G S₀ π ω t).active ∧
              (π (cascadeState (MI C) G S₀ π ω t).history ps[i.1]).1 < ω (u, ps[i.1])
          then (1 : ℝ) else 0 := by
        ext ω; simp [failFn, hL]
      rw [hrev_eq, hfail_eq, integral_finsetSum _ fun t _ ↦ icm_term_rev_integrable C G π i u t,
        integral_finsetSum _ fun t _ ↦ icm_term_fail_integrable C G π i u t, Finset.mul_sum]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      let Φt (ω : V × V → ℝ) (z : ℝ) : ℝ :=
        if u ∈ (cascadeState (MI C) G S₀ π ω t).frontier ∧
            ps[i.1] ∉ (cascadeState (MI C) G S₀ π ω t).active ∧
            z ≤ (π (cascadeState (MI C) G S₀ π ω t).history ps[i.1]).1
        then C.C (π (cascadeState (MI C) G S₀ π ω t).history ps[i.1]).1 else 0
      let Ψt (ω : V × V → ℝ) (z : ℝ) : ℝ :=
        if u ∈ (cascadeState (MI C) G S₀ π ω t).frontier ∧
            ps[i.1] ∉ (cascadeState (MI C) G S₀ π ω t).active ∧
            (π (cascadeState (MI C) G S₀ π ω t).history ps[i.1]).1 < z
        then 1 else 0
      have hcond_upd : ∀ (ω : V × V → ℝ) (z : ℝ),
          (u ∈ (cascadeState (MI C) G S₀ π (Function.update ω (u, ps[i.1]) z) t).frontier ∧
            ps[i.1] ∉ (cascadeState (MI C) G S₀ π (Function.update ω (u, ps[i.1]) z) t).active →
            cascadeState (MI C) G S₀ π (Function.update ω (u, ps[i.1]) z) t =
              cascadeState (MI C) G S₀ π ω t) ∧
          (u ∈ (cascadeState (MI C) G S₀ π ω t).frontier ∧
            ps[i.1] ∉ (cascadeState (MI C) G S₀ π ω t).active →
            cascadeState (MI C) G S₀ π (Function.update ω (u, ps[i.1]) z) t =
              cascadeState (MI C) G S₀ π ω t) := fun ω z ↦
        ⟨fun ⟨hu', _⟩ ↦ by
          have hno : ∀ s < t, u ∉ (cascadeState (MI C) G S₀ π
              (Function.update ω (u, ps[i.1]) z) s).frontier := fun s hs hm ↦
            (Nat.ne_of_lt hs) (hu_unique u _ hm hu')
          have heq := hstate_upd i u (Function.update ω (u, ps[i.1]) z) (ω (u, ps[i.1])) t hno
          simpa [Function.update_idem, Function.update_eq_self] using heq,
        fun ⟨hu, _⟩ ↦ (hstate_upd i u ω z t fun s hs hm ↦
          (Nat.ne_of_lt hs) (hu_unique u _ hm hu)).symm⟩
      have hΦ_inv : ∀ ω z, Φt (Function.update ω (u, ps[i.1]) z) = Φt ω := by
        intro ω z; funext z'; dsimp only [Φt]
        by_cases h1 : u ∈ (cascadeState (MI C) G S₀ π ω t).frontier ∧
            ps[i.1] ∉ (cascadeState (MI C) G S₀ π ω t).active
        · rw [(hcond_upd ω z).2 h1]
        · by_cases h2 :
              u ∈ (cascadeState (MI C) G S₀ π (Function.update ω (u, ps[i.1]) z) t).frontier ∧
              ps[i.1] ∉ (cascadeState (MI C) G S₀ π (Function.update ω (u, ps[i.1]) z) t).active
          · rw [(hcond_upd ω z).1 h2] at h2; exact (h1 h2).elim
          · rw [ite_eq_right (fun h ↦ h2 ⟨h.1, h.2.1⟩), ite_eq_right (fun h ↦ h1 ⟨h.1, h.2.1⟩)]
      have hΨ_inv : ∀ ω z, Ψt (Function.update ω (u, ps[i.1]) z) = Ψt ω := by
        intro ω z; funext z'; dsimp only [Ψt]
        by_cases h1 : u ∈ (cascadeState (MI C) G S₀ π ω t).frontier ∧
            ps[i.1] ∉ (cascadeState (MI C) G S₀ π ω t).active
        · rw [(hcond_upd ω z).2 h1]
        · by_cases h2 :
              u ∈ (cascadeState (MI C) G S₀ π (Function.update ω (u, ps[i.1]) z) t).frontier ∧
              ps[i.1] ∉ (cascadeState (MI C) G S₀ π (Function.update ω (u, ps[i.1]) z) t).active
          · rw [(hcond_upd ω z).1 h2] at h2; exact (h1 h2).elim
          · rw [ite_eq_right (fun h ↦ h2 ⟨h.1, h.2.1⟩), ite_eq_right (fun h ↦ h1 ⟨h.1, h.2.1⟩)]
      have hIΦ := MeasureTheory.integral_apply_eval_eq_integral_integral
        (μ := fun _ : V × V ↦ unitMeasure) (i := (u, ps[i.1])) (Φ := Φt) hΦ_inv
        (by simpa [thresholdMeasure_def, Φt] using icm_term_rev_integrable C G π i u t)
      have hIΨ := MeasureTheory.integral_apply_eval_eq_integral_integral
        (μ := fun _ : V × V ↦ unitMeasure) (i := (u, ps[i.1])) (Φ := Ψt) hΨ_inv
        (by simpa [thresholdMeasure_def, Ψt] using icm_term_fail_integrable C G π i u t)
      rw [thresholdMeasure_def]
      change ∫ ω, Φt ω (ω (u, ps[i.1])) ∂Measure.pi _ ≤
        Mstar * ∫ ω, Ψt ω (ω (u, ps[i.1])) ∂Measure.pi _
      rw [hIΦ, hIΨ, ← integral_const_mul]
      refine integral_mono ?_ ?_ fun ω ↦ ?_
      · exact ((MeasureTheory.measurePreserving_update (fun _ : V × V ↦ unitMeasure)
          (u, ps[i.1])).integrable_comp_of_integrable
          (by simpa [thresholdMeasure_def] using
            icm_term_rev_integrable C G (S₀ := S₀) π i u t)).integral_prod_left.congr
          (Filter.Eventually.of_forall fun ω ↦ integral_congr_ae
            (Filter.Eventually.of_forall fun z ↦ by
              change Φt (Function.update ω (u, ps[i.1]) z) (Function.update ω (u, ps[i.1]) z _) = _
              rw [hΦ_inv, Function.update_self]))
      · exact (((MeasureTheory.measurePreserving_update (fun _ : V × V ↦ unitMeasure)
          (u, ps[i.1])).integrable_comp_of_integrable
          (by simpa [thresholdMeasure_def] using
            icm_term_fail_integrable C G (S₀ := S₀) π i u t)).integral_prod_left.congr
          (Filter.Eventually.of_forall fun ω ↦ integral_congr_ae
            (Filter.Eventually.of_forall fun z ↦ by
              change Ψt (Function.update ω (u, ps[i.1]) z) (Function.update ω (u, ps[i.1]) z _) = _
              rw [hΨ_inv, Function.update_self]))).const_mul Mstar
      · by_cases hcond : u ∈ (cascadeState (MI C) G S₀ π ω t).frontier ∧
            ps[i.1] ∉ (cascadeState (MI C) G S₀ π ω t).active
        · set a := π (cascadeState (MI C) G S₀ π ω t).history ps[i.1]
          have h1 : (fun z ↦ Φt ω z) = fun z ↦ if z ≤ a.1 then C.C a.1 else 0 := by
            ext z; simp [Φt, hcond, a]
          have h2 : (fun z ↦ Ψt ω z) = fun z ↦ if a.1 < z then (1 : ℝ) else 0 := by
            ext z; simp [Ψt, hcond, a]
          rw [h1, h2, integral_ite_le_unitMeasure a.2.1 a.2.2,
            integral_ite_lt_unitMeasure a.2.1 a.2.2, mul_one]
          exact hM a.1 a.2
        · have h1 : (fun z ↦ Φt ω z) = fun _ ↦ 0 := by
            ext z; exact ite_eq_right fun h ↦ hcond ⟨h.1, h.2.1⟩
          have h2 : (fun z ↦ Ψt ω z) = fun _ ↦ 0 := by
            ext z; exact ite_eq_right fun h ↦ hcond ⟨h.1, h.2.1⟩
          simp [h1, h2]
  -- Step 2: Almost everywhere (`ω ∈ (0, 1)^{V×V}`), at most one `i` fails (`∑ i, failFn i ω ≤ 1`).
  have hsum_fail_ae : ∀ᵐ ω ∂thresholdMeasure (V × V), ∑ i : Fin ps.length, failFn i ω ≤ 1 := by
    filter_upwards [ae_mem_Ioo_thresholdMeasure (V × V)] with ω hω
    have hfail_le_one : ∀ i, failFn i ω ≤ 1 := fun i ↦ by
      dsimp only [failFn]
      cases hL : pn.leftNbr i with
      | none => simp
      | some u =>
        by_cases hex : ∃ t ∈ Finset.range (Fintype.card V),
            u ∈ (cascadeState (MI C) G S₀ π ω t).frontier ∧
            ps[i.1] ∉ (cascadeState (MI C) G S₀ π ω t).active ∧
            (π (cascadeState (MI C) G S₀ π ω t).history ps[i.1]).1 < ω (u, ps[i.1])
        · obtain ⟨t₀, ht₀, hu₀, hna₀, hlt₀⟩ := hex
          rw [Finset.sum_eq_single t₀]
          · simp [hu₀, hna₀, hlt₀]
          · intro t _ hne
            have hnot : u ∉ (cascadeState (MI C) G S₀ π ω t).frontier :=
              fun hu ↦ hne (hu_unique u ω hu hu₀)
            simp [hnot]
          · intro hnot; exact (hnot ht₀).elim
        · push Not at hex
          have h0 : ∀ t ∈ Finset.range (Fintype.card V),
              (if u ∈ (cascadeState (MI C) G S₀ π ω t).frontier ∧
                  ps[i.1] ∉ (cascadeState (MI C) G S₀ π ω t).active ∧
                  (π (cascadeState (MI C) G S₀ π ω t).history ps[i.1]).1 < ω (u, ps[i.1])
                then (1 : ℝ) else 0) = 0 := fun t ht ↦ by
            split_ifs with hc
            · exfalso; exact not_lt.mpr (hex t ht hc.1 hc.2.1) hc.2.2
            · rfl
          rw [Finset.sum_eq_zero h0]; norm_num
    have hunique : ∀ i j : Fin ps.length, failFn i ω ≠ 0 → failFn j ω ≠ 0 → i = j := by
      intro i j hi hj
      suffices hnotlt : ∀ a b : Fin ps.length, a.1 < b.1 → failFn a ω ≠ 0 → failFn b ω ≠ 0 →
          False by
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact hnotlt i j hlt hi hj
        · exact hnotlt j i hgt hj hi
      intro a b hab ha hb
      have hget : ∀ k : Fin ps.length, failFn k ω ≠ 0 →
          ∃ t < Fintype.card V, ∃ u, pn.leftNbr k = some u ∧
            u ∈ (cascadeState (MI C) G S₀ π ω t).frontier ∧
            ps[k.1] ∉ (cascadeState (MI C) G S₀ π ω t).active ∧
            (π (cascadeState (MI C) G S₀ π ω t).history ps[k.1]).1 < ω (u, ps[k.1]) := by
        intro k hk
        dsimp only [failFn] at hk
        obtain ⟨t, ht, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
        cases hL : pn.leftNbr k with
        | none => simp [hL] at hnz
        | some u =>
          rw [hL] at hnz
          dsimp only at hnz
          split_ifs at hnz with hc
          · exact ⟨t, Finset.mem_range.mp ht, u, rfl, hc.1, hc.2.1, hc.2.2⟩
          · exact (hnz rfl).elim
      obtain ⟨ta, -, ua, hLa, hua_fr, -, hlt_a⟩ := hget a ha
      obtain ⟨tb, -, ub, hLb, hub_fr, hb_not, -⟩ := hget b hb
      have hb_pos : 0 < b.1 := by omega
      rw [pn.left_succ b hb_pos, Option.some.injEq] at hLb
      have hb1_act : ps[b.1 - 1] ∈ (cascadeState (MI C) G S₀ π ω tb).active :=
        hLb ▸ cascadeState_frontier_subset_active (MI C) G S₀ π ω tb hub_fr
      obtain ⟨t₀, -, ha_fr, ⟨ua', hLa', hua'_fr⟩, hright_not⟩ :=
        path_left_active_precedes G (MI C) hps pn π ω hab hb_not hb1_act
      have hua_eq : ua' = ua := Option.some.inj (hLa'.symm.trans hLa)
      have ht_eq : t₀ = ta := hu_unique ua ω (hua_eq ▸ hua'_fr) hua_fr
      subst ht_eq
      obtain ⟨-, -, hacc⟩ :=
        (mem_cascadeStep_frontier (MI C) G).mp (cascadeState_succ (MI C) G S₀ π ω t₀ ▸ ha_fr)
      rw [icmBuyerModel_accepts_iff] at hacc
      rcases hacc with ⟨ha1, -⟩ | ⟨w, hwfr, hwa, hwle⟩
      · have hlt1 : (1 : ℝ) < ω (ua, ps[a.1]) := ha1 ▸ hlt_a
        exact not_lt.mpr (hω (ua, ps[a.1])).2.le hlt1
      · rcases pn.adj_cover a w hwa with hwL | hwR
        · have hwu : w = ua := Option.some.inj (hwL.trans hLa)
          subst hwu
          exact not_le.mpr hlt_a hwle
        · exact hright_not w hwR.symm (cascadeState_frontier_subset_active (MI C) G S₀ π ω t₀ hwfr)
    by_cases hex : ∃ i : Fin ps.length, failFn i ω ≠ 0
    · obtain ⟨i₀, hi₀⟩ := hex
      rw [Finset.sum_eq_single i₀]
      · exact hfail_le_one i₀
      · intro j _ hne
        by_contra hnz
        exact hne (hunique j i₀ hnz hi₀)
      · intro hnot; exact (hnot (Finset.mem_univ i₀)).elim
    · push Not at hex
      rw [Finset.sum_eq_zero fun i _ ↦ hex i]
      norm_num
  calc
    ∑ i : Fin ps.length, ∫ ω, icmLeftRev C G S₀ ps pn π i ω ∂thresholdMeasure (V × V)
        ≤ ∑ i : Fin ps.length, Mstar * ∫ ω, failFn i ω ∂thresholdMeasure (V × V) :=
      Finset.sum_le_sum fun i _ ↦ hper_i i
    _ = Mstar * ∑ i : Fin ps.length, ∫ ω, failFn i ω ∂thresholdMeasure (V × V) := by
      rw [Finset.mul_sum]
    _ = Mstar * ∫ ω, ∑ i : Fin ps.length, failFn i ω ∂thresholdMeasure (V × V) := by
      rw [integral_finsetSum _ fun i _ ↦ hfail_int i]
    _ ≤ Mstar * ∫ _ω, (1 : ℝ) ∂thresholdMeasure (V × V) := by
      refine mul_le_mul_of_nonneg_left ?_ hM0
      exact integral_mono_ae (integrable_finsetSum _ fun i _ ↦ hfail_int i)
        (integrable_const 1) hsum_fail_ae
    _ = Mstar := by simp

/-- Full two-sided path-revenue bound for `ICM_C`: any induced path segment yields expected
revenue at most `2 * M*` whenever `x * C(x) ≤ M* * (1 - x)` on `[0, 1]`. -/
private lemma icm_path_revenue_le {S₀ : Finset V} {ps : List V} (hps : IsPathSegment G S₀ ps)
    (π : AdaptiveStrategy V (icmBuyerModel.{u} C).Action) {Mstar : ℝ} (hM0 : 0 ≤ Mstar)
    (hM : ∀ x ∈ Set.Icc (0 : ℝ) 1, x * C.C x ≤ Mstar * (1 - x)) :
    ∑ v ∈ ps.toFinset, expectedVertexRevenue (icmBuyerModel.{u} C) G S₀ π v ≤ 2 * Mstar := by
  classical
  by_cases hemp : ps.length = 0
  · have hnil : ps = [] := List.eq_nil_of_length_eq_zero hemp
    subst hnil; simp; linarith
  have hpos : 0 < ps.length := Nat.pos_of_ne_zero hemp
  by_cases hcyc : ∃ h3 : 3 ≤ ps.length, G.Adj ps[0] ps[ps.length - 1]
  · obtain ⟨h3, hadj⟩ := hcyc
    have hzero : ∀ v ∈ ps.toFinset, expectedVertexRevenue (MI C) G S₀ π v = 0 := fun v hv ↦ by
      change ∫ ω, vertexRevenue (MI C) G S₀ π ω v ∂(MI C).sampleMeasure V = 0
      have hpw : (fun ω ↦ vertexRevenue (MI C) G S₀ π ω v) = fun _ ↦ 0 := by
        ext ω
        exact cascadeState_rev_eq_zero_of_notMem_active (MI C) G S₀ π ω (Fintype.card V)
          (pathSegment_cycle_inactive G (MI C) hps h3 hadj π ω (Fintype.card V) v
            (List.mem_toFinset.mp hv))
      simp [hpw]
    rw [Finset.sum_eq_zero hzero]
    linarith
  push Not at hcyc
  obtain ⟨pn⟩ := exists_pathNeighbors G hps hpos hcyc
  let hpsR := isPathSegment_reverse G hps
  let pnR := pn.reverse G
  have hL := icm_one_sided_path_bound C G hps pn π hM0 hM
  have hR := icm_one_sided_path_bound C G hpsR pnR π hM0 hM
  have hpw_le : ∀ (i : Fin ps.length) (ω : V × V → ℝ),
      vertexRevenue (MI C) G S₀ π ω ps[i.1] ≤
        icmLeftRev C G S₀ ps pn π i ω +
        icmLeftRev C G S₀ ps.reverse pnR π ⟨ps.length - 1 - i.1, by simp; omega⟩ ω := by
    intro i ω
    have hi_lt := i.2
    have hnonneg_L : 0 ≤ icmLeftRev C G S₀ ps pn π i ω := by
      unfold icmLeftRev
      refine Finset.sum_nonneg fun t _ ↦ ?_
      cases pn.leftNbr i with
      | none => exact le_rfl
      | some u => dsimp only; split_ifs <;> [exact C.C_nonneg _ (π _ _).2; exact le_rfl]
    have hnonneg_R : 0 ≤ icmLeftRev C G S₀ ps.reverse pnR π
        ⟨ps.length - 1 - i.1, by simp; omega⟩ ω := by
      unfold icmLeftRev
      refine Finset.sum_nonneg fun t _ ↦ ?_
      cases pnR.leftNbr ⟨ps.length - 1 - i.1, by simp; omega⟩ with
      | none => exact le_rfl
      | some u => dsimp only; split_ifs <;> [exact C.C_nonneg _ (π _ _).2; exact le_rfl]
    by_cases hact : ps[i.1] ∈ (cascadeState (MI C) G S₀ π ω (Fintype.card V)).active
    · have hex : ∃ t ≤ Fintype.card V, ps[i.1] ∈ (cascadeState (MI C) G S₀ π ω t).active :=
        ⟨Fintype.card V, le_rfl, hact⟩
      let t₁ := Nat.find hex
      have ht₁ : t₁ ≤ Fintype.card V ∧ ps[i.1] ∈ (cascadeState (MI C) G S₀ π ω t₁).active :=
        Nat.find_spec hex
      have ht₁_pos : 0 < t₁ := by
        by_contra h0
        have h0' : t₁ = 0 := by omega
        exact hps.disjoint_seed ps[i.1] (List.getElem_mem i.2)
          (by simpa [h0', cascadeState_zero] using ht₁.2)
      let t := t₁ - 1
      have ht_succ : t + 1 = t₁ := by omega
      have ht_lt : t < Fintype.card V := by omega
      have hnot_t : ps[i.1] ∉ (cascadeState (MI C) G S₀ π ω t).active := fun hm ↦
        Nat.find_min hex (by omega : t < t₁) ⟨by omega, hm⟩
      have hfr_t1 : ps[i.1] ∈ (cascadeState (MI C) G S₀ π ω (t + 1)).frontier := by
        have hm := ht_succ.symm ▸ ht₁.2
        rw [cascadeState_succ, cascadeStep_active, Finset.mem_union] at hm
        rw [cascadeState_succ]
        exact hm.resolve_left hnot_t
      have hrev_eq : vertexRevenue (MI C) G S₀ π ω ps[i.1] =
          C.C (π (cascadeState (MI C) G S₀ π ω t).history ps[i.1]).1 := by
        change (cascadeState (MI C) G S₀ π ω (Fintype.card V)).rev ps[i.1] = _
        rw [cascadeState_rev_eq_of_mem_active (MI C) G (ht_succ.symm ▸ ht₁.2) (Fintype.card V)
          (by omega), cascadeState_succ, cascadeStep_rev]
        have hfr' : ps[i.1] ∈
            (cascadeStep (MI C) G π ω (cascadeState (MI C) G S₀ π ω t)).frontier :=
          cascadeState_succ (MI C) G S₀ π ω t ▸ hfr_t1
        simp only [hfr', ↓reduceIte]
      rw [hrev_eq]
      obtain ⟨-, -, hacc⟩ :=
        (mem_cascadeStep_frontier (MI C) G).mp (cascadeState_succ (MI C) G S₀ π ω t ▸ hfr_t1)
      rw [icmBuyerModel_accepts_iff] at hacc
      rcases hacc with ⟨ha1, -⟩ | ⟨u, hufr, hui, hule⟩
      · rw [ha1, C.C_one]; linarith
      · rcases pn.adj_cover i u hui with huL | huR
        · have hle_L : C.C (π (cascadeState (MI C) G S₀ π ω t).history ps[i.1]).1 ≤
              icmLeftRev C G S₀ ps pn π i ω := by
            unfold icmLeftRev
            refine (Finset.single_le_sum (f := fun s ↦ match pn.leftNbr i with
              | none => 0
              | some w => if w ∈ (cascadeState (MI C) G S₀ π ω s).frontier ∧
                    ps[i.1] ∉ (cascadeState (MI C) G S₀ π ω s).active ∧
                    ω (w, ps[i.1]) ≤ (π (cascadeState (MI C) G S₀ π ω s).history ps[i.1]).1
                  then C.C (π (cascadeState (MI C) G S₀ π ω s).history ps[i.1]).1 else 0)
              (fun s _ ↦ ?_) (Finset.mem_range.mpr ht_lt)).trans' ?_
            · cases pn.leftNbr i with
              | none => exact le_rfl
              | some w => dsimp only; split_ifs <;> [exact C.C_nonneg _ (π _ _).2; exact le_rfl]
            · simp [← huL, hufr, hnot_t, hule]
          linarith
        · let j : Fin ps.reverse.length := ⟨ps.length - 1 - i.1, by simp; omega⟩
          have hj_el : ps.reverse[j.1] = ps[i.1] := by
            rw [List.getElem_reverse]
            congr 1; dsimp only [j]; omega
          have hj_left : pnR.leftNbr j = some u := by
            have hidx : (⟨ps.length - 1 - j.1, by dsimp only [j]; omega⟩ : Fin ps.length) = i :=
              Fin.ext (by dsimp only [j]; omega)
            change pn.rightNbr ⟨ps.length - 1 - j.1, _⟩ = some u
            rw [hidx, ← huR]
          have hle_R : C.C (π (cascadeState (MI C) G S₀ π ω t).history ps[i.1]).1 ≤
              icmLeftRev C G S₀ ps.reverse pnR π j ω := by
            unfold icmLeftRev
            refine (Finset.single_le_sum (f := fun s ↦ match pnR.leftNbr j with
              | none => 0
              | some w => if w ∈ (cascadeState (MI C) G S₀ π ω s).frontier ∧
                    ps.reverse[j.1] ∉ (cascadeState (MI C) G S₀ π ω s).active ∧
                    ω (w, ps.reverse[j.1]) ≤
                      (π (cascadeState (MI C) G S₀ π ω s).history ps.reverse[j.1]).1
                  then C.C (π (cascadeState (MI C) G S₀ π ω s).history ps.reverse[j.1]).1 else 0)
              (fun s _ ↦ ?_) (Finset.mem_range.mpr ht_lt)).trans' ?_
            · cases pnR.leftNbr j with
              | none => exact le_rfl
              | some w => dsimp only; split_ifs <;> [exact C.C_nonneg _ (π _ _).2; exact le_rfl]
            · simp [hj_left, hj_el, hufr, hnot_t, hule]
          linarith
    · change (cascadeState (MI C) G S₀ π ω (Fintype.card V)).rev ps[i.1] ≤ _
      rw [cascadeState_rev_eq_zero_of_notMem_active (MI C) G S₀ π ω _ hact]
      linarith
  have hint_left : ∀ {qs : List V} (pnq : PathNeighbors G qs) (i : Fin qs.length),
      Integrable (icmLeftRev C G S₀ qs pnq π i) (thresholdMeasure (V × V)) := fun pnq i ↦ by
    unfold icmLeftRev
    refine integrable_finsetSum _ fun t _ ↦ ?_
    cases pnq.leftNbr i with
    | none => exact integrable_const 0
    | some u => exact icm_term_rev_integrable C G π i u t
  have hrev_bijection :
      ∑ i : Fin ps.length, ∫ ω, icmLeftRev C G S₀ ps.reverse pnR π
          ⟨ps.length - 1 - i.1, by simp; omega⟩ ω ∂thresholdMeasure (V × V) =
        ∑ j : Fin ps.reverse.length,
          ∫ ω, icmLeftRev C G S₀ ps.reverse pnR π j ω ∂thresholdMeasure (V × V) := by
    let e : Fin ps.length ≃ Fin ps.reverse.length :=
      { toFun := fun i ↦ ⟨ps.length - 1 - i.1, by have := i.2; simp; omega⟩
        invFun := fun j ↦ ⟨ps.length - 1 - j.1, by have := j.2; simp at this; omega⟩
        left_inv := fun i ↦ Fin.ext (by have := i.2; dsimp only; omega)
        right_inv := fun j ↦ Fin.ext (by have := j.2; simp at this; dsimp only; omega) }
    exact Equiv.sum_comp e fun j ↦
      ∫ ω, icmLeftRev C G S₀ ps.reverse pnR π j ω ∂thresholdMeasure (V × V)
  calc
    ∑ v ∈ ps.toFinset, expectedVertexRevenue (MI C) G S₀ π v
        = ∑ i : Fin ps.length, expectedVertexRevenue (MI C) G S₀ π ps[i.1] :=
      finset_sum_toFinset_eq_fin_sum hps.nodup _
    _ ≤ ∑ i : Fin ps.length,
          (∫ ω, icmLeftRev C G S₀ ps pn π i ω ∂thresholdMeasure (V × V) +
            ∫ ω, icmLeftRev C G S₀ ps.reverse pnR π
              ⟨ps.length - 1 - i.1, by simp; omega⟩ ω ∂thresholdMeasure (V × V)) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← integral_add (hint_left pn i) (hint_left pnR _)]
      change ∫ ω, vertexRevenue (MI C) G S₀ π ω ps[i.1] ∂thresholdMeasure (V × V) ≤ _
      exact integral_mono (integrable_vertexRevenue (MI C) G S₀ π ps[i.1])
        ((hint_left pn i).add (hint_left pnR _)) (hpw_le i)
    _ = (∑ i : Fin ps.length, ∫ ω, icmLeftRev C G S₀ ps pn π i ω ∂thresholdMeasure (V × V)) +
          ∑ j : Fin ps.reverse.length,
            ∫ ω, icmLeftRev C G S₀ ps.reverse pnR π j ω ∂thresholdMeasure (V × V) := by
      rw [Finset.sum_add_distrib, hrev_bijection]
    _ ≤ Mstar + Mstar := add_le_add hL hR
    _ = 2 * Mstar := by ring

end ICMPathBound

/-! ### Lemma 1 (`\label{ICMLem}`, `main.tex:410-473`) -/

/-- Quantitative core of Lemma 1 (`\label{ICMLem}`, `main.tex:425-473`): if `C` satisfies the local
slope bounds `C(x) ≥ 1 - m x` on `[0, ε]` and `C(x) ≤ m (1 - x)` on `[1 - ε, 1]` with `m ≥ 1` and
`0 < ε ≤ 1`, then `ICM_C` has model complexity at most `8 * max (1 / ε) m ^ 2`. -/
theorem icm_hasModelComplexity_of_slope (C : ICMCostFn) {m ε : ℝ} (hm : 1 ≤ m)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : ∀ x ∈ Set.Icc (0 : ℝ) ε, 1 - m * x ≤ C.C x)
    (h1 : ∀ x ∈ Set.Icc (1 - ε) 1, C.C x ≤ m * (1 - x)) :
    let L := 2 * max (1 / ε) m
    let q := min ε (1 / (2 * m))
    let c := C.C q
    HasModelComplexity (icmBuyerModel.{u} C) L 0 c q ∧
      modelComplexity L 0 c q ≤ 8 * max (1 / ε) m ^ 2 := by
  intro L q c
  have hM_ge_one : 1 ≤ max (1 / ε) m := le_max_of_le_right hm
  have hM_nonneg : 0 ≤ max (1 / ε) m := by linarith
  have hL_ge_one : 1 ≤ L := by dsimp only [L]; linarith
  have hq_pos : 0 < q := lt_min hε0 (by positivity)
  have hq_le_eps : q ≤ ε := min_le_left _ _
  have hq_le_half : q ≤ 1 / (2 * m) := min_le_right _ _
  have hq_le_one : q ≤ 1 := hq_le_eps.trans hε1
  have hc_ge_half : (1 : ℝ) / 2 ≤ c := by
    have hq_mem : q ∈ Set.Icc (0 : ℝ) ε := ⟨hq_pos.le, hq_le_eps⟩
    have hmq : m * q ≤ 1 / 2 := by
      calc m * q ≤ m * (1 / (2 * m)) := mul_le_mul_of_nonneg_left hq_le_half (by linarith)
        _ = 1 / 2 := by field_simp
    linarith [h0 q hq_mem]
  have hc_pos : 0 < c := by linarith
  have hM_bound : ∀ x ∈ Set.Icc (0 : ℝ) 1, x * C.C x ≤ max (1 / ε) m * (1 - x) := by
    intro x hx
    by_cases hxe : 1 - ε ≤ x
    · have hCx : C.C x ≤ m * (1 - x) := h1 x ⟨hxe, hx.2⟩
      have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
      calc x * C.C x ≤ 1 * (m * (1 - x)) :=
            mul_le_mul hx.2 hCx (C.C_nonneg x hx) zero_le_one
        _ = m * (1 - x) := one_mul _
        _ ≤ max (1 / ε) m * (1 - x) := mul_le_mul_of_nonneg_right (le_max_right _ _) h1x
    · push Not at hxe
      have h1x : ε ≤ 1 - x := by linarith
      calc x * C.C x ≤ 1 * 1 := mul_le_mul hx.2 (C.C_le_one x hx) (C.C_nonneg x hx) zero_le_one
        _ = (1 / ε) * ε := by field_simp
        _ ≤ (1 / ε) * (1 - x) := mul_le_mul_of_nonneg_left h1x (by positivity)
        _ ≤ max (1 / ε) m * (1 - x) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  refine ⟨?_, ?_⟩
  · refine
      { one_le_L := hL_ge_one
        f_nonneg := le_rfl
        f_lt_one := zero_lt_one
        c_pos := hc_pos
        q_pos := hq_pos
        q_le_one := hq_le_one
        path_revenue_le := fun G _ S₀ ps hps π ↦
          icm_path_revenue_le C G hps π hM_nonneg hM_bound
        exists_paidAction := ⟨⟨q, hq_pos.le, hq_le_one⟩, rfl, ?_⟩ }
    intro V _ _ G _ S₀ σ v _ hσv S hSsub hSreach hSfrac
    have hSpos : (0 : ℝ) < (S.card : ℝ) := by simpa using hSfrac
    have hSne : S.Nonempty := Finset.card_pos.mp (by exact_mod_cast hSpos)
    obtain ⟨u₀, hu₀S⟩ := hSne
    have hu₀_adj : G.Adj u₀ v := ((SimpleGraph.mem_neighborFinset G v u₀).mp (hSsub hu₀S)).symm
    have hu₀_reach := hSreach u₀ hu₀S
    set π := NonAdaptiveStrategy.toAdaptive σ
    have hsub_ev : {ω : V × V → ℝ | ω (u₀, v) ≤ q} ⊆
        {ω : V × V → ℝ | v ∈ finalActive (MI C) G S₀ π ω} := by
      intro ω hω
      have hu₀_act : u₀ ∈ finalActive (MI C) G S₀ π ω :=
        mem_finalActive_of_freeReachable (MI C) G hu₀_reach
      have hex : ∃ t ≤ Fintype.card V, u₀ ∈ (cascadeState (MI C) G S₀ π ω t).active :=
        ⟨Fintype.card V, le_rfl, hu₀_act⟩
      classical
      let t₀ := Nat.find hex
      have ht₀ : t₀ ≤ Fintype.card V ∧ u₀ ∈ (cascadeState (MI C) G S₀ π ω t₀).active :=
        Nat.find_spec hex
      have hu₀_fr : u₀ ∈ (cascadeState (MI C) G S₀ π ω t₀).frontier := by
        cases ht : t₀ with
        | zero => simpa [ht, cascadeState_zero] using ht₀.2
        | succ k =>
          have hnot : u₀ ∉ (cascadeState (MI C) G S₀ π ω k).active := fun hm ↦
            Nat.find_min hex (by omega : k < t₀) ⟨by omega, hm⟩
          rw [ht, cascadeState_succ, cascadeStep_active, Finset.mem_union] at ht₀
          rw [cascadeState_succ]
          exact ht₀.2.resolve_left hnot
      have ht₀_lt : t₀ < Fintype.card V := by
        rcases lt_or_eq_of_le ht₀.1 with hlt | heq
        · exact hlt
        · rw [heq, cascadeState_frontier_eq_empty_card] at hu₀_fr
          exact (Finset.notMem_empty u₀ hu₀_fr).elim
      by_cases hv_t : v ∈ (cascadeState (MI C) G S₀ π ω t₀).active
      · exact cascadeState_active_mono (MI C) G S₀ π ω (Nat.le_of_lt ht₀_lt) hv_t
      · have hv_fr : v ∈ (cascadeState (MI C) G S₀ π ω (t₀ + 1)).frontier := by
          rw [cascadeState_succ, mem_cascadeStep_frontier]
          refine ⟨hv_t, ⟨u₀, hu₀_fr, hu₀_adj⟩, ?_⟩
          rw [icmBuyerModel_accepts_iff]
          refine Or.inr ⟨u₀, hu₀_fr, hu₀_adj, ?_⟩
          simpa [π, NonAdaptiveStrategy.toAdaptive_apply, hσv] using hω
        exact cascadeState_active_mono (MI C) G S₀ π ω (Nat.succ_le_of_lt ht₀_lt)
          (cascadeState_frontier_subset_active (MI C) G S₀ π ω (t₀ + 1) hv_fr)
    calc
      q = (thresholdMeasure (V × V)).real {ω : V × V → ℝ | ω (u₀, v) ≤ q} :=
        (thresholdMeasure_real_coord_Iic (u₀, v) hq_pos.le hq_le_one).symm
      _ ≤ (thresholdMeasure (V × V)).real {ω | v ∈ finalActive (MI C) G S₀ π ω} :=
        measureReal_mono hsub_ev
  · rw [modelComplexity_eq]
    have hinv_q : 1 / q ≤ 2 * max (1 / ε) m := by
      have hmin_ge : 1 / (2 * max (1 / ε) m) ≤ q := by
        refine le_min ?_ ?_
        · have hle : 1 / ε ≤ 2 * max (1 / ε) m := by
            have := le_max_left (1 / ε) m; linarith
          have h1 := one_div_le_one_div_of_le (by positivity) hle
          simpa using h1
        · exact one_div_le_one_div_of_le (by positivity)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
      have h1 := one_div_le_one_div_of_le (by positivity) hmin_ge
      simpa using h1
    have hdenom : ((1 : ℝ) - 0) * c * q = c * q := by ring
    rw [hdenom]
    calc
      L / (c * q) = (L / c) * (1 / q) := by ring
      _ ≤ (L / (1 / 2)) * (2 * max (1 / ε) m) := by
        refine mul_le_mul ?_ hinv_q (by positivity) (by positivity)
        exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hc_ge_half
      _ = 8 * max (1 / ε) m ^ 2 := by dsimp only [L]; ring

/-- **Lemma 1, Part 1** (`\label{ICMLem}`, `main.tex:410-413`): every cost function `C : ICMCostFn`
(differentiable at `0` and `1`) induces an Independent Cascade Model `ICM_C` with bounded model
complexity. -/
theorem icm_bounded_complexity (C : ICMCostFn) :
    ∃ L f c q : ℝ, HasModelComplexity (icmBuyerModel.{u} C) L f c q := by
  obtain ⟨d0, hd0⟩ := C.diff_zero
  obtain ⟨d1, hd1⟩ := C.diff_one
  have h0_slope : ∃ δ₀ > (0 : ℝ), ∀ x ∈ Set.Icc (0 : ℝ) 1, x ≤ δ₀ →
      |C.C x - C.C 0| ≤ (|d0 1| + 1) * x := by
    have h := (hasFDerivWithinAt_iff_isLittleO.mp hd0).bound (by norm_num : (0 : ℝ) < 1)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
    obtain ⟨δ, hδpos, hδ⟩ := h
    refine ⟨δ / 2, by linarith, fun x hx hle ↦ ?_⟩
    have hx_dist : dist x 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]; linarith
    have hb := hδ hx_dist hx
    simp only [sub_zero, Real.norm_eq_abs, one_mul] at hb
    have hlin : d0 x = x * d0 1 := by
      have := d0.map_smul x (1 : ℝ); simpa [smul_eq_mul] using this
    rw [hlin, abs_of_nonneg hx.1] at hb
    have htri : |C.C x - C.C 0| ≤ |C.C x - C.C 0 - x * d0 1| + |x * d0 1| := by
      simpa [sub_add_cancel] using abs_add_le (C.C x - C.C 0 - x * d0 1) (x * d0 1)
    rw [abs_mul, abs_of_nonneg hx.1] at htri
    nlinarith
  have h1_slope : ∃ δ₁ > (0 : ℝ), ∀ x ∈ Set.Icc (0 : ℝ) 1, 1 - δ₁ ≤ x →
      |C.C x - C.C 1| ≤ (|d1 1| + 1) * (1 - x) := by
    have h := (hasFDerivWithinAt_iff_isLittleO.mp hd1).bound (by norm_num : (0 : ℝ) < 1)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
    obtain ⟨δ, hδpos, hδ⟩ := h
    refine ⟨δ / 2, by linarith, fun x hx hge ↦ ?_⟩
    have hx_dist : dist x 1 < δ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx.2)]; linarith
    have hb := hδ hx_dist hx
    simp only [Real.norm_eq_abs, one_mul] at hb
    have hlin : d1 (x - 1) = (x - 1) * d1 1 := by
      have := d1.map_smul (x - 1) (1 : ℝ); simpa [smul_eq_mul] using this
    rw [hlin, abs_sub_comm x 1, abs_of_nonneg (sub_nonneg.mpr hx.2)] at hb
    have htri : |C.C x - C.C 1| ≤ |C.C x - C.C 1 - (x - 1) * d1 1| + |(x - 1) * d1 1| := by
      simpa [sub_add_cancel] using abs_add_le (C.C x - C.C 1 - (x - 1) * d1 1) ((x - 1) * d1 1)
    rw [abs_mul, abs_sub_comm x 1, abs_of_nonneg (sub_nonneg.mpr hx.2)] at htri
    nlinarith
  obtain ⟨δ₀, hδ₀pos, hδ₀⟩ := h0_slope
  obtain ⟨δ₁, hδ₁pos, hδ₁⟩ := h1_slope
  let ε := min 1 (min δ₀ δ₁)
  let m := max (|d0 1| + 1) (|d1 1| + 1)
  have hε0 : 0 < ε := lt_min zero_lt_one (lt_min hδ₀pos hδ₁pos)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hm1 : 1 ≤ m := le_max_of_le_left (by linarith [abs_nonneg (d0 1)])
  have hbound0 : ∀ x ∈ Set.Icc (0 : ℝ) ε, 1 - m * x ≤ C.C x := by
    intro x hx
    have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hε1⟩
    have hxδ : x ≤ δ₀ := hx.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h := hδ₀ x hx01 hxδ
    rw [C.C_zero] at h
    have hneg : 1 - C.C x ≤ (|d0 1| + 1) * x := by
      have := neg_le_abs (C.C x - 1); linarith
    have hmle : (|d0 1| + 1) * x ≤ m * x := mul_le_mul_of_nonneg_right (le_max_left _ _) hx.1
    linarith
  have hbound1 : ∀ x ∈ Set.Icc (1 - ε) 1, C.C x ≤ m * (1 - x) := by
    intro x hx
    have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1, hε1], hx.2⟩
    have hxδ : 1 - δ₁ ≤ x := by
      have : ε ≤ δ₁ := (min_le_right _ _).trans (min_le_right _ _)
      linarith [hx.1]
    have h := hδ₁ x hx01 hxδ
    rw [C.C_one, sub_zero] at h
    have hpos : C.C x ≤ (|d1 1| + 1) * (1 - x) := (le_abs_self _).trans h
    have hmle : (|d1 1| + 1) * (1 - x) ≤ m * (1 - x) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hx.2)
    linarith
  exact ⟨_, _, _, _, (icm_hasModelComplexity_of_slope C hm1 hε0 hε1 hbound0 hbound1).1⟩

/-- **Lemma 1, Part 2** (`\label{ICMLem}`, `main.tex:414-416`): if `C` has maximum slope `m` on
`[0, 1]` (`|C(x) - C(y)| ≤ m |x - y|`), then `ICM_C` has complexity at most `8 m^2 = O(m^2)`. -/
theorem icm_lipschitz_complexity (C : ICMCostFn) {m : ℝ}
    (hlip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |C.C x - C.C y| ≤ m * |x - y|) :
    ∃ L f c q : ℝ, HasModelComplexity (icmBuyerModel.{u} C) L f c q ∧
      modelComplexity L f c q ≤ 8 * m ^ 2 := by
  have hm1 : 1 ≤ m := by
    have h := hlip 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩
    rw [C.C_zero, C.C_one] at h
    norm_num at h
    exact h
  have h0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 1 - m * x ≤ C.C x := by
    intro x hx
    have h := hlip x hx 0 ⟨le_rfl, zero_le_one⟩
    rw [C.C_zero, sub_zero, abs_of_nonneg hx.1] at h
    linarith [neg_le_abs (C.C x - 1)]
  have h1 : ∀ x ∈ Set.Icc (1 - (1 : ℝ)) 1, C.C x ≤ m * (1 - x) := by
    intro x hx
    have hx' : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
    have h := hlip x hx' 1 ⟨zero_le_one, le_rfl⟩
    rw [C.C_one, sub_zero, abs_sub_comm x 1, abs_of_nonneg (sub_nonneg.mpr hx.2)] at h
    exact (le_abs_self _).trans h
  obtain ⟨hcomp, hbd⟩ := icm_hasModelComplexity_of_slope C hm1 zero_lt_one le_rfl h0 h1
  refine ⟨_, _, _, _, hcomp, ?_⟩
  have hmax : max ((1 : ℝ) / 1) m = m := by rw [div_one, max_eq_right hm1]
  rw [hmax] at hbd ⊢
  exact hbd

/-- **Lemma 1, Part 3** (`\label{ICMLem}`, `main.tex:417-420`, repaired floor `⌊n x⌋ = ⌊n y⌋`):
if `C` is a step function with `n ≥ 1` regularly spaced steps on `[0, 1]`
(`⌊n x⌋ = ⌊n y⌋ → C(x) = C(y)`), then `ICM_C` has complexity at most `32 n^2 = O(n^2)`. -/
theorem icm_step_complexity (C : ICMCostFn) {n : ℕ} (hn : 1 ≤ n)
    (hstep : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      ⌊(n : ℝ) * x⌋ = ⌊(n : ℝ) * y⌋ → C.C x = C.C y) :
    ∃ L f c q : ℝ, HasModelComplexity (icmBuyerModel.{u} C) L f c q ∧
      modelComplexity L f c q ≤ 32 * (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let ε : ℝ := 1 / (2 * (n : ℝ))
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    dsimp only [ε]
    rw [div_le_one (by positivity)]
    linarith
  have h0 : ∀ x ∈ Set.Icc (0 : ℝ) ε, 1 - 1 * x ≤ C.C x := by
    intro x hx
    have hnx_lt : (n : ℝ) * x < 1 := by
      calc (n : ℝ) * x ≤ (n : ℝ) * (1 / (2 * (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hx.2 hn_pos.le
        _ = 1 / 2 := by field_simp
        _ < 1 := by norm_num
    have hfl : ⌊(n : ℝ) * x⌋ = ⌊(n : ℝ) * 0⌋ := by
      rw [mul_zero, Int.floor_zero]
      exact Int.floor_eq_zero_iff.mpr ⟨mul_nonneg hn_pos.le hx.1, hnx_lt⟩
    have hCx : C.C x = 1 := by
      rw [hstep x ⟨hx.1, hx.2.trans hε1⟩ 0 ⟨le_rfl, zero_le_one⟩ hfl, C.C_zero]
    linarith [hx.1]
  have hconst_top : ∀ x ∈ Set.Icc (1 - ε) 1, C.C x = 0 := by
    intro x hx
    rcases eq_or_lt_of_le hx.2 with rfl | hxlt
    · exact C.C_one
    · have hfl_eq : ∀ y ∈ Set.Ioo (1 - ε) 1, C.C y = C.C x := fun y hy ↦ by
        have hfl_val : ∀ z ∈ Set.Icc (1 - ε) 1, z < 1 → ⌊(n : ℝ) * z⌋ = (n : ℤ) - 1 := by
          intro z hz hzlt
          rw [Int.floor_eq_iff]
          constructor
          · have hnz : (n : ℝ) - 1 / 2 ≤ (n : ℝ) * z := by
              calc (n : ℝ) - 1 / 2 = (n : ℝ) * (1 - 1 / (2 * (n : ℝ))) := by field_simp
                _ ≤ (n : ℝ) * z := mul_le_mul_of_nonneg_left hz.1 hn_pos.le
            push_cast; linarith
          · push_cast
            have : (n : ℝ) * z < (n : ℝ) * 1 := mul_lt_mul_of_pos_left hzlt hn_pos
            linarith
        exact hstep y ⟨by linarith [hy.1, hε1], hy.2.le⟩ x ⟨by linarith [hx.1, hε1], hx.2⟩
          ((hfl_val y ⟨hy.1.le, hy.2.le⟩ hy.2).trans (hfl_val x hx hxlt).symm)
      have hcont : ContinuousWithinAt C.C (Set.Icc 0 1) 1 := C.diff_one.continuousWithinAt
      rw [Metric.continuousWithinAt_iff] at hcont
      by_contra hne
      have hpos : 0 < |C.C x| := abs_pos.mpr hne
      obtain ⟨δ, hδpos, hδ⟩ := hcont |C.C x| hpos
      let y := max (1 - ε / 2) (1 - δ / 2)
      have hy_gt : 1 - ε < y := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hy_lt : y < 1 := max_lt (by linarith) (by linarith)
      have hy_mem : y ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hy_gt, hε1], hy_lt.le⟩
      have hy_dist : dist y 1 < δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy_lt.le)]
        have : 1 - δ / 2 ≤ y := le_max_right _ _
        linarith
      have hclose := hδ hy_mem hy_dist
      rw [Real.dist_eq, C.C_one, sub_zero, hfl_eq y ⟨hy_gt, hy_lt⟩] at hclose
      exact lt_irrefl _ hclose
  have h1 : ∀ x ∈ Set.Icc (1 - ε) 1, C.C x ≤ 1 * (1 - x) := fun x hx ↦ by
    rw [hconst_top x hx]; linarith [hx.2]
  obtain ⟨hcomp, hbd⟩ := icm_hasModelComplexity_of_slope C le_rfl hε0 hε1 h0 h1
  refine ⟨_, _, _, _, hcomp, ?_⟩
  have hmax : max (1 / ε) (1 : ℝ) = 2 * (n : ℝ) := by
    have hinv : 1 / ε = 2 * (n : ℝ) := by dsimp only [ε]; field_simp
    rw [hinv, max_eq_left (by linarith)]
  rw [hmax] at hbd ⊢
  exact hbd.trans (le_of_eq (by ring))

/-- Formalization-note witness for `main.tex:418-419`: the literal floor condition
`⌊x / n⌋ = ⌊y / n⌋ → C(x) = C(y)` forces `C(0) = C(1)` for every `n ≥ 2`, contradicting
`C(0) = 1` and `C(1) = 0`. -/
theorem icm_literal_div_step_impossible {n : ℕ} (hn : 2 ≤ n) :
    ¬∃ C : ℝ → ℝ, C 0 = 1 ∧ C 1 = 0 ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        ⌊x / (n : ℝ)⌋ = ⌊y / (n : ℝ)⌋ → C x = C y := by
  rintro ⟨C, h0, h1, hstep⟩
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hfl : ⌊(0 : ℝ) / (n : ℝ)⌋ = ⌊(1 : ℝ) / (n : ℝ)⌋ := by
    rw [zero_div, Int.floor_zero]
    symm
    exact Int.floor_eq_zero_iff.mpr ⟨by positivity, by rw [div_lt_one (by linarith)]; linarith⟩
  have heq := hstep 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩ hfl
  linarith

end Papers.arxiv_0902_3485
