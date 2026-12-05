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

public import Papers.arxiv_0902_3485.PathSegment
import CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Multi-Price Linear Threshold Model (`LTM_B`) and Lemma 2

This module formalizes Definition 2 (`main.tex:493-504`) and Lemma 2 (`main.tex:506-509`) of
Arthur, Motwani, Sharma, and Xu, *"Pricing strategies for viral marketing on Social Networks"*
(`arXiv:0902.3485`).

## Main definitions

* `Papers.arxiv_0902_3485.LTMInfluenceFn`: max influence function `B : (0, 1] → [0, 1]`, not
  uniformly `0`.
* `Papers.arxiv_0902_3485.ltmBuyerModel`: `BuyerModel` instance for `LTM_B` on
  `Cslib.GameTheory.Network.thresholdMeasure V`, using the intended adoption condition
  `θ_v ≤ α * B(x)` (matching `main.tex:478-485` and `512-514`).

## Main results

* `Papers.arxiv_0902_3485.ltm_hasModelComplexity`: Lemma 2 (`main.tex:506-509`), proving `LTM_B`
  has model complexity at most `24 / K = O(1 / K)` for `K = sSup {x * B(x) | x ∈ (0, 1]}` (with
  line-graph bound `L = 3`).
* `Papers.arxiv_0902_3485.ltm_literal_inverted_ratio_counterexample`: witness showing the
  transposed inequality `B(x) ≥ α / θ` in `main.tex:500` yields purchase probability `0` for
  `B ≡ 1 / 2` and `α = 1`.
-/

public section

namespace Papers.arxiv_0902_3485

open MeasureTheory Cslib.GameTheory.Network

universe u

/-! ### Definition 2: Max Influence Function and `LTM_B` Buyer Model -/

/-- Max influence function `B : (0, 1] → [0, 1]`, not uniformly `0`, for the multi-price Linear
Threshold Model `LTM_B` (Definition 2, `main.tex:493-504`). -/
structure LTMInfluenceFn where
  /-- Max influence `B(x) ∈ [0, 1]` exerted at positive price `x ∈ (0, 1]`. -/
  B : ℝ → ℝ
  /-- Influence values are nonnegative on `(0, 1]`. -/
  B_nonneg : ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ B x
  /-- Influence values are at most `1` on `(0, 1]`. -/
  B_le_one : ∀ x ∈ Set.Ioc (0 : ℝ) 1, B x ≤ 1
  /-- `B` is not uniformly `0` on `(0, 1]`. -/
  not_identically_zero : ∃ x ∈ Set.Ioc (0 : ℝ) 1, 0 < B x

/-- Formalization-note counterexample for the transposed inequality `B(x) ≥ α / θ` in
`main.tex:500`: for `B(x) ≡ 1 / 2` (which is not uniformly `0`) and full neighbor adoption
`α = 1`, no threshold `θ ∈ (0, 1]` satisfies `1 / 2 ≥ 1 / θ`, giving adoption probability `0`. -/
theorem ltm_literal_inverted_ratio_counterexample :
    unitMeasure.real {θ : ℝ | 0 < θ ∧ (1 : ℝ) / θ ≤ 1 / 2} = 0 := by
  have hsub : {θ : ℝ | 0 < θ ∧ (1 : ℝ) / θ ≤ 1 / 2} ∩ Set.Icc (0 : ℝ) 1 = ∅ := by
    ext θ
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro ⟨hpos, hle⟩ _ hle1
    have h2le : (2 : ℝ) ≤ θ := by
      have hmul := mul_le_mul_of_nonneg_right hle hpos.le
      rw [div_mul_cancel₀ _ hpos.ne'] at hmul
      linarith
    linarith
  have hmeas : MeasurableSet {θ : ℝ | 0 < θ ∧ (1 : ℝ) / θ ≤ 1 / 2} :=
    measurableSet_Ioi.inter (measurableSet_le (measurable_const.div measurable_id) measurable_const)
  rw [unitMeasure_def, measureReal_def, Measure.restrict_apply hmeas, hsub, measure_empty,
    ENNReal.toReal_zero]

/-- Multi-price **Linear Threshold Model** `LTM_B` (`main.tex:493-504`, using the intended adoption
rule `θ_v ≤ α * B(x)` where `α = |active ∩ N(v)| / deg(v)`) realized as a `BuyerModel` on
`thresholdMeasure V`. -/
noncomputable abbrev ltmBuyerModel (B : LTMInfluenceFn) : BuyerModel.{u} where
  Action := Set.Icc (0 : ℝ) 1
  price a := a.1
  price_nonneg a := a.2.1
  price_le_one a := a.2.2
  freeAction := ⟨0, le_rfl, zero_le_one⟩
  price_freeAction := rfl
  Sample V _ := V → ℝ
  instMeasurableSpace V _ := MeasurableSpace.pi
  sampleMeasure V _ := thresholdMeasure V
  instIsProbabilityMeasure V _ := inferInstance
  accepts {V} _ _ G _ v ω active frontier a :=
    (a.1 = 0 ∧ ∃ u ∈ frontier, G.Adj u v) ∨
      (0 < a.1 ∧ (∃ u ∈ frontier, G.Adj u v) ∧
        ω v ≤ ((active ∩ G.neighborFinset v).card : ℝ) / (G.degree v : ℝ) * B.B a.1)
  measurableSet_accepts {V} _ _ G _ v active frontier a := by
    rw [Set.ofPred_or]
    refine MeasurableSet.union (MeasurableSet.const _) ?_
    by_cases hcond : 0 < a.1 ∧ ∃ u ∈ frontier, G.Adj u v
    · convert (measurableSet_Iic
        (a := ((active ∩ G.neighborFinset v).card : ℝ) / (G.degree v : ℝ) * B.B a.1)).preimage
        (f := fun ω : V → ℝ ↦ ω v) (measurable_pi_apply v) using 1
      ext ω; simp [hcond.1, hcond.2]
    · convert MeasurableSet.empty using 1
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, -⟩; exact hcond ⟨h1, h2⟩
  accepts_free {V} _ _ _ _ _ _ _ _ hrec := Or.inl ⟨rfl, hrec⟩

theorem ltmBuyerModel_price (B : LTMInfluenceFn) (a : (ltmBuyerModel.{u} B).Action) :
    (ltmBuyerModel.{u} B).price a = a.1 := by rfl

theorem ltmBuyerModel_accepts_iff (B : LTMInfluenceFn) {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (ω : V → ℝ) (active frontier : Finset V)
    (a : Set.Icc (0 : ℝ) 1) :
    (ltmBuyerModel.{u} B).accepts G v ω active frontier a ↔
      (a.1 = 0 ∧ ∃ u ∈ frontier, G.Adj u v) ∨
        (0 < a.1 ∧ (∃ u ∈ frontier, G.Adj u v) ∧
          ω v ≤ ((active ∩ G.neighborFinset v).card : ℝ) / (G.degree v : ℝ) * B.B a.1) := by
  rfl

/-! ### Path-Revenue Bound for `LTM_B` (`L = 3`) -/

private noncomputable abbrev ML (B : LTMInfluenceFn) : BuyerModel.{u} := ltmBuyerModel.{u} B

section LTMPathBound

variable (B : LTMInfluenceFn) {V : Type u} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

/-- One-sided left paid purchase indicator at `ps[i]` in `LTM_B`: `leftNbr i` is in `frontier t`,
`rightNbr i` is still inactive at `t` (so `deg(ps[i]) = 2` and `α = 1 / 2`), price `a > 0`, and
`ω ps[i] ≤ (1 / 2) * B(a)`. -/
private noncomputable def ltmLeftBuy (S₀ : Finset V) (ps : List V) (pn : PathNeighbors G ps)
    (π : AdaptiveStrategy V (ltmBuyerModel.{u} B).Action) (i : Fin ps.length)
    (ω : V → ℝ) : ℝ := by
  classical
  exact ∑ t ∈ Finset.range (Fintype.card V),
    match pn.leftNbr i, pn.rightNbr i with
    | some u, some w =>
      if u ∈ (cascadeState (ML B) G S₀ π ω t).frontier ∧
          w ∉ (cascadeState (ML B) G S₀ π ω t).active ∧
          ps[i.1] ∉ (cascadeState (ML B) G S₀ π ω t).active ∧
          0 < (π (cascadeState (ML B) G S₀ π ω t).history ps[i.1]).1 ∧
          ω ps[i.1] ≤ (1 / 2 : ℝ) * B.B (π (cascadeState (ML B) G S₀ π ω t).history ps[i.1]).1
      then 1 else 0
    | _, _ => 0

private lemma ltm_term_buy_integrable {S₀ : Finset V} {ps : List V}
    (π : AdaptiveStrategy V (ltmBuyerModel.{u} B).Action) (i : Fin ps.length) (u w : V) (t : ℕ) :
    Integrable (fun ω : V → ℝ ↦
      if u ∈ (cascadeState (ltmBuyerModel.{u} B) G S₀ π ω t).frontier ∧
          w ∉ (cascadeState (ltmBuyerModel.{u} B) G S₀ π ω t).active ∧
          ps[i.1] ∉ (cascadeState (ltmBuyerModel.{u} B) G S₀ π ω t).active ∧
          0 < (π (cascadeState (ltmBuyerModel.{u} B) G S₀ π ω t).history ps[i.1]).1 ∧
          ω ps[i.1] ≤ (1 / 2 : ℝ) *
            B.B (π (cascadeState (ltmBuyerModel.{u} B) G S₀ π ω t).history ps[i.1]).1
      then (1 : ℝ) else 0) (thresholdMeasure V) := by
  refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun ω ↦ by split_ifs <;> simp)
  refine (measurable_of_cascadeTrace_fn (M := (ML B)) G S₀ π t
    (fun p ω ↦ if u ∈ p.2.1 ∧ w ∉ p.1 ∧ ps[i.1] ∉ p.1 ∧ 0 < (π p.2.2 ps[i.1]).1 ∧
        ω ps[i.1] ≤ (1 / 2 : ℝ) * B.B (π p.2.2 ps[i.1]).1
      then (1 : ℝ) else 0) fun p ↦ ?_).aestronglyMeasurable
  by_cases hc : u ∈ p.2.1 ∧ w ∉ p.1 ∧ ps[i.1] ∉ p.1 ∧ 0 < (π p.2.2 ps[i.1]).1
  · have hset : MeasurableSet {ω : V → ℝ | u ∈ p.2.1 ∧ w ∉ p.1 ∧ ps[i.1] ∉ p.1 ∧
        0 < (π p.2.2 ps[i.1]).1 ∧ ω ps[i.1] ≤ (1 / 2 : ℝ) * B.B (π p.2.2 ps[i.1]).1} := by
      convert (measurableSet_Iic (a := (1 / 2 : ℝ) * B.B (π p.2.2 ps[i.1]).1)).preimage
        (f := fun ω : V → ℝ ↦ ω ps[i.1]) (measurable_pi_apply ps[i.1]) using 1
      ext ω; simp [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]
    exact Measurable.ite hset measurable_const measurable_const
  · convert measurable_const (a := (0 : ℝ)) using 1
    ext ω; exact ite_eq_right fun h ↦ hc ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

private lemma ltm_term_fail_integrable {S₀ : Finset V} {ps : List V}
    (π : AdaptiveStrategy V (ltmBuyerModel.{u} B).Action) (i : Fin ps.length) (u w : V) (t : ℕ) :
    Integrable (fun ω : V → ℝ ↦
      if u ∈ (cascadeState (ltmBuyerModel.{u} B) G S₀ π ω t).frontier ∧
          w ∉ (cascadeState (ltmBuyerModel.{u} B) G S₀ π ω t).active ∧
          ps[i.1] ∉ (cascadeState (ltmBuyerModel.{u} B) G S₀ π ω t).active ∧
          0 < (π (cascadeState (ltmBuyerModel.{u} B) G S₀ π ω t).history ps[i.1]).1 ∧
          (1 / 2 : ℝ) *
            B.B (π (cascadeState (ltmBuyerModel.{u} B) G S₀ π ω t).history ps[i.1]).1 < ω ps[i.1]
      then (1 : ℝ) else 0) (thresholdMeasure V) := by
  refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun ω ↦ by split_ifs <;> simp)
  refine (measurable_of_cascadeTrace_fn (M := (ML B)) G S₀ π t
    (fun p ω ↦ if u ∈ p.2.1 ∧ w ∉ p.1 ∧ ps[i.1] ∉ p.1 ∧ 0 < (π p.2.2 ps[i.1]).1 ∧
        (1 / 2 : ℝ) * B.B (π p.2.2 ps[i.1]).1 < ω ps[i.1]
      then (1 : ℝ) else 0) fun p ↦ ?_).aestronglyMeasurable
  by_cases hc : u ∈ p.2.1 ∧ w ∉ p.1 ∧ ps[i.1] ∉ p.1 ∧ 0 < (π p.2.2 ps[i.1]).1
  · have hset : MeasurableSet {ω : V → ℝ | u ∈ p.2.1 ∧ w ∉ p.1 ∧ ps[i.1] ∉ p.1 ∧
        0 < (π p.2.2 ps[i.1]).1 ∧ (1 / 2 : ℝ) * B.B (π p.2.2 ps[i.1]).1 < ω ps[i.1]} := by
      convert (measurableSet_Ioi (a := (1 / 2 : ℝ) * B.B (π p.2.2 ps[i.1]).1)).preimage
        (f := fun ω : V → ℝ ↦ ω ps[i.1]) (measurable_pi_apply ps[i.1]) using 1
      ext ω; simp [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]
    exact Measurable.ite hset measurable_const measurable_const
  · convert measurable_const (a := (0 : ℝ)) using 1
    ext ω; exact ite_eq_right fun h ↦ hc ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

private lemma ltm_one_sided_path_bound {S₀ : Finset V} {ps : List V}
    (hps : IsPathSegment G S₀ ps) (pn : PathNeighbors G ps)
    (π : AdaptiveStrategy V (ltmBuyerModel.{u} B).Action) :
    ∑ i : Fin ps.length, ∫ ω, ltmLeftBuy B G S₀ ps pn π i ω ∂thresholdMeasure V ≤ 1 := by
  classical
  let failFn (i : Fin ps.length) (ω : V → ℝ) : ℝ :=
    ∑ t ∈ Finset.range (Fintype.card V),
      match pn.leftNbr i, pn.rightNbr i with
      | some u, some w =>
        if u ∈ (cascadeState (ML B) G S₀ π ω t).frontier ∧
            w ∉ (cascadeState (ML B) G S₀ π ω t).active ∧
            ps[i.1] ∉ (cascadeState (ML B) G S₀ π ω t).active ∧
            0 < (π (cascadeState (ML B) G S₀ π ω t).history ps[i.1]).1 ∧
            (1 / 2 : ℝ) * B.B (π (cascadeState (ML B) G S₀ π ω t).history ps[i.1]).1 < ω ps[i.1]
        then 1 else 0
      | _, _ => 0
  have hu_unique : ∀ (u : V) (ω : V → ℝ) {s t : ℕ},
      u ∈ (cascadeState (ML B) G S₀ π ω s).frontier →
      u ∈ (cascadeState (ML B) G S₀ π ω t).frontier → s = t := by
    intro u ω s t hs ht
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Finset.disjoint_left.mp (cascadeState_frontier_disjoint (ML B) G hlt) hs ht
    · exact Finset.disjoint_left.mp (cascadeState_frontier_disjoint (ML B) G hgt) ht hs
  have hstate_upd : ∀ (i : Fin ps.length) (u w : V) (ω : V → ℝ) (z : ℝ) (t : ℕ),
      pn.leftNbr i = some u → pn.rightNbr i = some w →
      u ∈ (cascadeState (ML B) G S₀ π ω t).frontier →
      w ∉ (cascadeState (ML B) G S₀ π ω t).active →
      cascadeState (ML B) G S₀ π ω t =
        cascadeState (ML B) G S₀ π (Function.update ω ps[i.1] z) t := by
    intro i u w ω z t hL hR hu_fr hw_not
    refine cascadeState_eq_of_accepts_congr (ML B) G fun s hs v hv_off ↦ ?_
    have hne : v ≠ ps[i.1] := by
      rintro rfl
      obtain ⟨-, ⟨x, hxfr, hxi⟩⟩ := (mem_offeredSet G).mp hv_off
      rcases pn.adj_cover i x hxi with hxL | hxR
      · have hxu : x = u := Option.some.inj (hxL.trans hL)
        exact (Nat.ne_of_lt hs) (hu_unique u ω (hxu ▸ hxfr) hu_fr)
      · have hxw : x = w := Option.some.inj (hxR.trans hR)
        exact hw_not (cascadeState_active_mono (ML B) G S₀ π ω (Nat.le_of_lt hs)
          (cascadeState_frontier_subset_active (ML B) G S₀ π ω s (hxw ▸ hxfr)))
    rw [ltmBuyerModel_accepts_iff, ltmBuyerModel_accepts_iff, Function.update_of_ne hne]
  have hfail_int : ∀ i, Integrable (failFn i) (thresholdMeasure V) := fun i ↦ by
    refine integrable_finsetSum _ fun t _ ↦ ?_
    cases pn.leftNbr i <;> cases pn.rightNbr i <;>
      first | exact integrable_const 0 | exact ltm_term_fail_integrable B G π i _ _ t
  -- Step 1: For every `i`, `∫ ltmLeftBuy i ≤ ∫ failFn i` since `(1/2) * B(a) ≤ 1 - (1/2) * B(a)`.
  have hper_i : ∀ i : Fin ps.length,
      ∫ ω, ltmLeftBuy B G S₀ ps pn π i ω ∂thresholdMeasure V ≤
        ∫ ω, failFn i ω ∂thresholdMeasure V := by
    intro i
    cases hL : pn.leftNbr i with
    | none =>
      have h1 : ltmLeftBuy B G S₀ ps pn π i = fun _ ↦ 0 := by ext ω; simp [ltmLeftBuy, hL]
      have h2 : failFn i = fun _ ↦ 0 := by ext ω; simp [failFn, hL]
      simp [h1, h2]
    | some u =>
      cases hR : pn.rightNbr i with
      | none =>
        have h1 : ltmLeftBuy B G S₀ ps pn π i = fun _ ↦ 0 := by
          ext ω; simp [ltmLeftBuy, hL, hR]
        have h2 : failFn i = fun _ ↦ 0 := by ext ω; simp [failFn, hL, hR]
        simp [h1, h2]
      | some w =>
        have hbuy_eq : ltmLeftBuy B G S₀ ps pn π i = fun ω ↦ ∑ t ∈ Finset.range (Fintype.card V),
            if u ∈ (cascadeState (ML B) G S₀ π ω t).frontier ∧
                w ∉ (cascadeState (ML B) G S₀ π ω t).active ∧
                ps[i.1] ∉ (cascadeState (ML B) G S₀ π ω t).active ∧
                0 < (π (cascadeState (ML B) G S₀ π ω t).history ps[i.1]).1 ∧
                ω ps[i.1] ≤ (1 / 2 : ℝ) * B.B (π (cascadeState (ML B) G S₀ π ω t).history ps[i.1]).1
            then (1 : ℝ) else 0 := by ext ω; simp [ltmLeftBuy, hL, hR]
        have hfail_eq : failFn i = fun ω ↦ ∑ t ∈ Finset.range (Fintype.card V),
            if u ∈ (cascadeState (ML B) G S₀ π ω t).frontier ∧
                w ∉ (cascadeState (ML B) G S₀ π ω t).active ∧
                ps[i.1] ∉ (cascadeState (ML B) G S₀ π ω t).active ∧
                0 < (π (cascadeState (ML B) G S₀ π ω t).history ps[i.1]).1 ∧
                (1 / 2 : ℝ) * B.B (π (cascadeState (ML B) G S₀ π ω t).history ps[i.1]).1 < ω ps[i.1]
            then (1 : ℝ) else 0 := by ext ω; simp [failFn, hL, hR]
        rw [hbuy_eq, hfail_eq, integral_finsetSum _ fun t _ ↦ ltm_term_buy_integrable B G π i u w t,
          integral_finsetSum _ fun t _ ↦ ltm_term_fail_integrable B G π i u w t]
        refine Finset.sum_le_sum fun t _ ↦ ?_
        let Φt (ω : V → ℝ) (z : ℝ) : ℝ :=
          if u ∈ (cascadeState (ML B) G S₀ π ω t).frontier ∧
              w ∉ (cascadeState (ML B) G S₀ π ω t).active ∧
              ps[i.1] ∉ (cascadeState (ML B) G S₀ π ω t).active ∧
              0 < (π (cascadeState (ML B) G S₀ π ω t).history ps[i.1]).1 ∧
              z ≤ (1 / 2 : ℝ) * B.B (π (cascadeState (ML B) G S₀ π ω t).history ps[i.1]).1
          then 1 else 0
        let Ψt (ω : V → ℝ) (z : ℝ) : ℝ :=
          if u ∈ (cascadeState (ML B) G S₀ π ω t).frontier ∧
              w ∉ (cascadeState (ML B) G S₀ π ω t).active ∧
              ps[i.1] ∉ (cascadeState (ML B) G S₀ π ω t).active ∧
              0 < (π (cascadeState (ML B) G S₀ π ω t).history ps[i.1]).1 ∧
              (1 / 2 : ℝ) * B.B (π (cascadeState (ML B) G S₀ π ω t).history ps[i.1]).1 < z
          then 1 else 0
        have hcond_upd : ∀ (ω : V → ℝ) (z : ℝ),
            (u ∈ (cascadeState (ML B) G S₀ π (Function.update ω ps[i.1] z) t).frontier ∧
              w ∉ (cascadeState (ML B) G S₀ π (Function.update ω ps[i.1] z) t).active →
              cascadeState (ML B) G S₀ π (Function.update ω ps[i.1] z) t =
                cascadeState (ML B) G S₀ π ω t) ∧
            (u ∈ (cascadeState (ML B) G S₀ π ω t).frontier ∧
              w ∉ (cascadeState (ML B) G S₀ π ω t).active →
              cascadeState (ML B) G S₀ π (Function.update ω ps[i.1] z) t =
                cascadeState (ML B) G S₀ π ω t) := fun ω z ↦
          ⟨fun ⟨hu', hw'⟩ ↦ by
            have heq := hstate_upd i u w (Function.update ω ps[i.1] z) (ω ps[i.1]) t hL hR hu' hw'
            simpa [Function.update_idem, Function.update_eq_self] using heq,
          fun ⟨hu, hw⟩ ↦ (hstate_upd i u w ω z t hL hR hu hw).symm⟩
        have hΦ_inv : ∀ ω z, Φt (Function.update ω ps[i.1] z) = Φt ω := by
          intro ω z; funext z'; dsimp only [Φt]
          by_cases h1 : u ∈ (cascadeState (ML B) G S₀ π ω t).frontier ∧
              w ∉ (cascadeState (ML B) G S₀ π ω t).active
          · rw [(hcond_upd ω z).2 h1]
          · by_cases h2 :
                u ∈ (cascadeState (ML B) G S₀ π (Function.update ω ps[i.1] z) t).frontier ∧
                w ∉ (cascadeState (ML B) G S₀ π (Function.update ω ps[i.1] z) t).active
            · rw [(hcond_upd ω z).1 h2] at h2; exact (h1 h2).elim
            · rw [ite_eq_right (fun h ↦ h2 ⟨h.1, h.2.1⟩),
                ite_eq_right (fun h ↦ h1 ⟨h.1, h.2.1⟩)]
        have hΨ_inv : ∀ ω z, Ψt (Function.update ω ps[i.1] z) = Ψt ω := by
          intro ω z; funext z'; dsimp only [Ψt]
          by_cases h1 : u ∈ (cascadeState (ML B) G S₀ π ω t).frontier ∧
              w ∉ (cascadeState (ML B) G S₀ π ω t).active
          · rw [(hcond_upd ω z).2 h1]
          · by_cases h2 :
                u ∈ (cascadeState (ML B) G S₀ π (Function.update ω ps[i.1] z) t).frontier ∧
                w ∉ (cascadeState (ML B) G S₀ π (Function.update ω ps[i.1] z) t).active
            · rw [(hcond_upd ω z).1 h2] at h2; exact (h1 h2).elim
            · rw [ite_eq_right (fun h ↦ h2 ⟨h.1, h.2.1⟩),
                ite_eq_right (fun h ↦ h1 ⟨h.1, h.2.1⟩)]
        have hIΦ := MeasureTheory.integral_apply_eval_eq_integral_integral
          (μ := fun _ : V ↦ unitMeasure) (i := ps[i.1]) (Φ := Φt) hΦ_inv
          (by simpa [thresholdMeasure_def, Φt] using ltm_term_buy_integrable B G π i u w t)
        have hIΨ := MeasureTheory.integral_apply_eval_eq_integral_integral
          (μ := fun _ : V ↦ unitMeasure) (i := ps[i.1]) (Φ := Ψt) hΨ_inv
          (by simpa [thresholdMeasure_def, Ψt] using ltm_term_fail_integrable B G π i u w t)
        rw [thresholdMeasure_def]
        change ∫ ω, Φt ω (ω ps[i.1]) ∂Measure.pi _ ≤ ∫ ω, Ψt ω (ω ps[i.1]) ∂Measure.pi _
        rw [hIΦ, hIΨ]
        refine integral_mono ?_ ?_ fun ω ↦ ?_
        · exact ((MeasureTheory.measurePreserving_update (fun _ : V ↦ unitMeasure)
            ps[i.1]).integrable_comp_of_integrable
            (by rw [← thresholdMeasure_def]
                exact ltm_term_buy_integrable B G (S₀ := S₀) π i u w t)).integral_prod_left.congr
            (Filter.Eventually.of_forall fun ω ↦ integral_congr_ae
              (Filter.Eventually.of_forall fun z ↦ by
                change Φt (Function.update ω ps[i.1] z) (Function.update ω ps[i.1] z _) = _
                rw [hΦ_inv, Function.update_self]))
        · exact ((MeasureTheory.measurePreserving_update (fun _ : V ↦ unitMeasure)
            ps[i.1]).integrable_comp_of_integrable
            (by rw [← thresholdMeasure_def]
                exact ltm_term_fail_integrable B G (S₀ := S₀) π i u w t)).integral_prod_left.congr
            (Filter.Eventually.of_forall fun ω ↦ integral_congr_ae
              (Filter.Eventually.of_forall fun z ↦ by
                change Ψt (Function.update ω ps[i.1] z) (Function.update ω ps[i.1] z _) = _
                rw [hΨ_inv, Function.update_self]))
        · by_cases hcond : u ∈ (cascadeState (ML B) G S₀ π ω t).frontier ∧
              w ∉ (cascadeState (ML B) G S₀ π ω t).active ∧
              ps[i.1] ∉ (cascadeState (ML B) G S₀ π ω t).active ∧
              0 < (π (cascadeState (ML B) G S₀ π ω t).history ps[i.1]).1
          · set a := π (cascadeState (ML B) G S₀ π ω t).history ps[i.1]
            have ha_mem : a.1 ∈ Set.Ioc (0 : ℝ) 1 := ⟨hcond.2.2.2, a.2.2⟩
            have hB0 : 0 ≤ (1 / 2 : ℝ) * B.B a.1 := by linarith [B.B_nonneg a.1 ha_mem]
            have hB1 : (1 / 2 : ℝ) * B.B a.1 ≤ 1 / 2 := by linarith [B.B_le_one a.1 ha_mem]
            have h1 : (fun z ↦ Φt ω z) =
                fun z ↦ if z ≤ (1 / 2 : ℝ) * B.B a.1 then (1 : ℝ) else 0 := by
              ext z; dsimp only [Φt]
              split_ifs with h1 h2 h3
              · rfl
              · exact (h2 h1.2.2.2.2).elim
              · exact (h1 ⟨hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2, h3⟩).elim
              · rfl
            have h2 : (fun z ↦ Ψt ω z) =
                fun z ↦ if (1 / 2 : ℝ) * B.B a.1 < z then (1 : ℝ) else 0 := by
              ext z; dsimp only [Ψt]
              split_ifs with h1 h2 h3
              · rfl
              · exact (h2 h1.2.2.2.2).elim
              · exact (h1 ⟨hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2, h3⟩).elim
              · rfl
            rw [h1, h2, integral_ite_le_unitMeasure hB0 (by linarith),
              integral_ite_lt_unitMeasure hB0 (by linarith)]
            linarith
          · have h1 : (fun z ↦ Φt ω z) = fun _ ↦ 0 := by
              ext z; exact ite_eq_right fun h ↦ hcond ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
            have h2 : (fun z ↦ Ψt ω z) = fun _ ↦ 0 := by
              ext z; exact ite_eq_right fun h ↦ hcond ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
            simp [h1, h2]
  -- Step 2: Pointwise for every `ω`, at most one `i` fails (`∑ i, failFn i ω ≤ 1`).
  have hsum_fail : ∀ ω, ∑ i : Fin ps.length, failFn i ω ≤ 1 := by
    intro ω
    have hfail_le_one : ∀ i, failFn i ω ≤ 1 := fun i ↦ by
      dsimp only [failFn]
      cases hL : pn.leftNbr i with
      | none => simp
      | some u =>
        cases hR : pn.rightNbr i with
        | none => simp
        | some w =>
          by_cases hex : ∃ t ∈ Finset.range (Fintype.card V),
              u ∈ (cascadeState (ML B) G S₀ π ω t).frontier ∧
              w ∉ (cascadeState (ML B) G S₀ π ω t).active ∧
              ps[i.1] ∉ (cascadeState (ML B) G S₀ π ω t).active ∧
              0 < (π (cascadeState (ML B) G S₀ π ω t).history ps[i.1]).1 ∧
              (1 / 2 : ℝ) * B.B (π (cascadeState (ML B) G S₀ π ω t).history ps[i.1]).1 < ω ps[i.1]
          · obtain ⟨t₀, ht₀, hu₀, hw₀, hna₀, hpos₀, hlt₀⟩ := hex
            rw [Finset.sum_eq_single t₀]
            · dsimp only; rw [ite_eq_left ⟨hu₀, hw₀, hna₀, hpos₀, hlt₀⟩]
            · intro t _ hne
              have hnot : u ∉ (cascadeState (ML B) G S₀ π ω t).frontier :=
                fun hu ↦ hne (hu_unique u ω hu hu₀)
              simp [hnot]
            · intro hnot; exact (hnot ht₀).elim
          · push Not at hex
            have h0 : ∀ t ∈ Finset.range (Fintype.card V),
                (if u ∈ (cascadeState (ML B) G S₀ π ω t).frontier ∧
                    w ∉ (cascadeState (ML B) G S₀ π ω t).active ∧
                    ps[i.1] ∉ (cascadeState (ML B) G S₀ π ω t).active ∧
                    0 < (π (cascadeState (ML B) G S₀ π ω t).history ps[i.1]).1 ∧
                    (1 / 2 : ℝ) *
                      B.B (π (cascadeState (ML B) G S₀ π ω t).history ps[i.1]).1 < ω ps[i.1]
                  then (1 : ℝ) else 0) = 0 := fun t ht ↦ by
              split_ifs with hc
              · exfalso; exact not_lt.mpr (hex t ht hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1) hc.2.2.2.2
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
          ∃ t < Fintype.card V, ∃ u w, pn.leftNbr k = some u ∧ pn.rightNbr k = some w ∧
            u ∈ (cascadeState (ML B) G S₀ π ω t).frontier ∧
            w ∉ (cascadeState (ML B) G S₀ π ω t).active ∧
            ps[k.1] ∉ (cascadeState (ML B) G S₀ π ω t).active ∧
            0 < (π (cascadeState (ML B) G S₀ π ω t).history ps[k.1]).1 ∧
            (1 / 2 : ℝ) *
              B.B (π (cascadeState (ML B) G S₀ π ω t).history ps[k.1]).1 < ω ps[k.1] := by
        intro k hk
        dsimp only [failFn] at hk
        obtain ⟨t, ht, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
        cases hL : pn.leftNbr k with
        | none => simp [hL] at hnz
        | some u =>
          cases hR : pn.rightNbr k with
          | none => simp [hL, hR] at hnz
          | some w =>
            rw [hL, hR] at hnz
            dsimp only at hnz
            split_ifs at hnz with hc
            · exact ⟨t, Finset.mem_range.mp ht, u, w, rfl, rfl, hc.1, hc.2.1, hc.2.2.1,
                hc.2.2.2.1, hc.2.2.2.2⟩
            · exact (hnz rfl).elim
      obtain ⟨ta, -, ua, wa, hLa, hRa, hua_fr, hwa_not, -, ha_pos, hlt_a⟩ := hget a ha
      obtain ⟨tb, -, ub, -, hLb, -, hub_fr, -, hb_not, -, -⟩ := hget b hb
      have hb_pos : 0 < b.1 := by omega
      rw [pn.left_succ b hb_pos, Option.some.injEq] at hLb
      have hb1_act : ps[b.1 - 1] ∈ (cascadeState (ML B) G S₀ π ω tb).active :=
        hLb ▸ cascadeState_frontier_subset_active (ML B) G S₀ π ω tb hub_fr
      obtain ⟨t₀, -, ha_fr, ⟨ua', hLa', hua'_fr⟩, -⟩ :=
        path_left_active_precedes G (ML B) hps pn π ω hab hb_not hb1_act
      have hua_eq : ua' = ua := Option.some.inj (hLa'.symm.trans hLa)
      have ht_eq : t₀ = ta := hu_unique ua ω (hua_eq ▸ hua'_fr) hua_fr
      subst ht_eq
      have hne_uw : ua ≠ wa := fun heq ↦ pn.left_ne_right a ua hLa (heq ▸ hRa)
      have hnb_eq : G.neighborFinset ps[a.1] = {ua, wa} := by
        ext x
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hax
          rcases pn.adj_cover a x hax.symm with h1 | h2
          · left; exact Option.some.inj (h1.trans hLa)
          · right; exact Option.some.inj (h2.trans hRa)
        · rintro (rfl | rfl)
          · exact (pn.left_adj a x hLa).symm
          · exact (pn.right_adj a x hRa).symm
      have hdeg2 : G.degree ps[a.1] = 2 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb_eq, Finset.card_pair hne_uw]
      have hinter_eq :
          (cascadeState (ML B) G S₀ π ω t₀).active ∩ G.neighborFinset ps[a.1] = {ua} := by
        ext x
        simp only [Finset.mem_inter, hnb_eq, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hxact, rfl | rfl⟩
          · rfl
          · exact (hwa_not hxact).elim
        · rintro rfl
          exact ⟨cascadeState_frontier_subset_active (ML B) G S₀ π ω t₀ hua_fr, Or.inl rfl⟩
      obtain ⟨-, -, hacc⟩ :=
        (mem_cascadeStep_frontier (ML B) G).mp (cascadeState_succ (ML B) G S₀ π ω t₀ ▸ ha_fr)
      rw [ltmBuyerModel_accepts_iff] at hacc
      rcases hacc with ⟨ha0, -⟩ | ⟨-, -, hle_a⟩
      · linarith
      · rw [hinter_eq, hdeg2, Finset.card_singleton] at hle_a
        norm_num at hle_a
        linarith
    by_cases hex : ∃ i : Fin ps.length, failFn i ω ≠ 0
    · obtain ⟨i₀, hi₀⟩ := hex
      rw [Finset.sum_eq_single i₀]
      · exact hfail_le_one i₀
      · intro j _ hne
        by_contra hnz
        exact hne (hunique j i₀ hnz hi₀)
      · intro hnot; exact (hnot (Finset.mem_univ i₀)).elim
    · push Not at hex
      rw [Finset.sum_eq_zero fun i _ ↦ hex i]; norm_num
  calc
    ∑ i : Fin ps.length, ∫ ω, ltmLeftBuy B G S₀ ps pn π i ω ∂thresholdMeasure V
        ≤ ∑ i : Fin ps.length, ∫ ω, failFn i ω ∂thresholdMeasure V :=
      Finset.sum_le_sum fun i _ ↦ hper_i i
    _ = ∫ ω, ∑ i : Fin ps.length, failFn i ω ∂thresholdMeasure V :=
      (integral_finsetSum _ fun i _ ↦ hfail_int i).symm
    _ ≤ ∫ _ω, (1 : ℝ) ∂thresholdMeasure V :=
      integral_mono (integrable_finsetSum _ fun i _ ↦ hfail_int i) (integrable_const 1) hsum_fail
    _ = 1 := by simp

/-- Full path-revenue bound for `LTM_B`: any induced path segment yields expected revenue at most
`3` under any adaptive strategy (`1` from left 1-sided purchases, `1` from right 1-sided purchases,
and at most `1` meeting/full-neighborhood vertex pointwise). -/
private lemma ltm_path_revenue_le {S₀ : Finset V} {ps : List V} (hps : IsPathSegment G S₀ ps)
    (π : AdaptiveStrategy V (ltmBuyerModel.{u} B).Action) :
    ∑ v ∈ ps.toFinset, expectedVertexRevenue (ltmBuyerModel.{u} B) G S₀ π v ≤ 3 := by
  classical
  by_cases hemp : ps.length = 0
  · have hnil : ps = [] := List.eq_nil_of_length_eq_zero hemp
    subst hnil; simp
  have hpos : 0 < ps.length := Nat.pos_of_ne_zero hemp
  by_cases hcyc : ∃ h3 : 3 ≤ ps.length, G.Adj ps[0] ps[ps.length - 1]
  · obtain ⟨h3, hadj⟩ := hcyc
    have hzero : ∀ v ∈ ps.toFinset, expectedVertexRevenue (ML B) G S₀ π v = 0 := fun v hv ↦ by
      change ∫ ω, vertexRevenue (ML B) G S₀ π ω v ∂(ML B).sampleMeasure V = 0
      have hpw : (fun ω ↦ vertexRevenue (ML B) G S₀ π ω v) = fun _ ↦ 0 := by
        ext ω
        exact cascadeState_rev_eq_zero_of_notMem_active (ML B) G S₀ π ω (Fintype.card V)
          (pathSegment_cycle_inactive G (ML B) hps h3 hadj π ω (Fintype.card V) v
            (List.mem_toFinset.mp hv))
      simp [hpw]
    rw [Finset.sum_eq_zero hzero]; norm_num
  push Not at hcyc
  obtain ⟨pn⟩ := exists_pathNeighbors G hps hpos hcyc
  let hpsR := isPathSegment_reverse G hps
  let pnR := pn.reverse G
  have hL := ltm_one_sided_path_bound B G hps pn π
  have hR := ltm_one_sided_path_bound B G hpsR pnR π
  have hbuy_int : ∀ {qs : List V} (pnq : PathNeighbors G qs) (i : Fin qs.length),
      Integrable (ltmLeftBuy B G S₀ qs pnq π i) (thresholdMeasure V) := fun pnq i ↦ by
    unfold ltmLeftBuy
    refine integrable_finsetSum _ fun t _ ↦ ?_
    cases pnq.leftNbr i <;> cases pnq.rightNbr i <;>
      first | exact integrable_const 0 | exact ltm_term_buy_integrable B G π i _ _ t
  have hpw_sum : ∀ ω : V → ℝ,
      ∑ i : Fin ps.length, vertexRevenue (ML B) G S₀ π ω ps[i.1] ≤
        (∑ i : Fin ps.length, ltmLeftBuy B G S₀ ps pn π i ω) +
        (∑ j : Fin ps.reverse.length, ltmLeftBuy B G S₀ ps.reverse pnR π j ω) + 1 := by
    intro ω
    let isFull (i : Fin ps.length) : Prop :=
      ∃ t < Fintype.card V, ps[i.1] ∈ (cascadeState (ML B) G S₀ π ω (t + 1)).frontier ∧
        (∀ u, G.Adj u ps[i.1] → u ∈ (cascadeState (ML B) G S₀ π ω t).active)
    have hfull_unique : ∀ i j : Fin ps.length, isFull i → isFull j → i = j := by
      intro i j hi hj
      suffices hnotlt : ∀ a b : Fin ps.length, a.1 < b.1 → isFull a → isFull b → False by
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact hnotlt i j hlt hi hj
        · exact hnotlt j i hgt hj hi
      rintro a b hab ⟨ta, -, ha_fr, ha_all⟩ ⟨tb, -, hb_fr, hb_all⟩
      have ha_lt := a.2
      have hb_lt := b.2
      have ha_not : ps[a.1] ∉ (cascadeState (ML B) G S₀ π ω ta).active :=
        ((mem_cascadeStep_frontier (ML B) G).mp (cascadeState_succ (ML B) G S₀ π ω ta ▸ ha_fr)).1
      have hb_not : ps[b.1] ∉ (cascadeState (ML B) G S₀ π ω tb).active :=
        ((mem_cascadeStep_frontier (ML B) G).mp (cascadeState_succ (ML B) G S₀ π ω tb ▸ hb_fr)).1
      have ha_next_act : ps[a.1 + 1] ∈ (cascadeState (ML B) G S₀ π ω ta).active :=
        ha_all ps[a.1 + 1] (pathSegment_getElem_adj G hps (i := a.1) (by omega)).symm
      have hb_in_ta : ps[b.1] ∈ (cascadeState (ML B) G S₀ π ω ta).active := by
        rcases path_convex_prefix_or_suffix G (ML B) hps pn π ω ta ⟨a.1 + 1, by omega⟩
            ha_next_act with hpre | hsuf
        · exact (ha_not (hpre a (by dsimp only; omega))).elim
        · exact hsuf b (by dsimp only; omega)
      have htb_lt_ta : tb < ta := by
        by_contra hle
        exact hb_not (cascadeState_active_mono (ML B) G S₀ π ω (by omega : ta ≤ tb) hb_in_ta)
      have hb_prev_act : ps[b.1 - 1] ∈ (cascadeState (ML B) G S₀ π ω tb).active := by
        have hadj := pathSegment_getElem_adj G hps (i := b.1 - 1) (by omega)
        have hidx : b.1 - 1 + 1 = b.1 := by omega
        exact hb_all ps[b.1 - 1] (by simpa [hidx] using hadj)
      have ha_in_tb : ps[a.1] ∈ (cascadeState (ML B) G S₀ π ω tb).active := by
        rcases path_convex_prefix_or_suffix G (ML B) hps pn π ω tb ⟨b.1 - 1, by omega⟩
            hb_prev_act with hpre | hsuf
        · exact hpre a (by dsimp only; omega)
        · exact (hb_not (hsuf b (by dsimp only; omega))).elim
      exact ha_not (cascadeState_active_mono (ML B) G S₀ π ω (Nat.le_of_lt htb_lt_ta) ha_in_tb)
    have hterm_le : ∀ i : Fin ps.length,
        vertexRevenue (ML B) G S₀ π ω ps[i.1] ≤
          ltmLeftBuy B G S₀ ps pn π i ω +
          ltmLeftBuy B G S₀ ps.reverse pnR π ⟨ps.length - 1 - i.1, by simp; omega⟩ ω +
          (if isFull i then 1 else 0) := by
      intro i
      have hi_lt := i.2
      have hL0 : 0 ≤ ltmLeftBuy B G S₀ ps pn π i ω := by
        unfold ltmLeftBuy
        refine Finset.sum_nonneg fun t _ ↦ ?_
        cases pn.leftNbr i <;> cases pn.rightNbr i <;>
          first | exact le_rfl | (dsimp only; split_ifs <;> norm_num)
      have hR0 : 0 ≤ ltmLeftBuy B G S₀ ps.reverse pnR π
          ⟨ps.length - 1 - i.1, by simp; omega⟩ ω := by
        unfold ltmLeftBuy
        refine Finset.sum_nonneg fun t _ ↦ ?_
        cases pnR.leftNbr ⟨ps.length - 1 - i.1, by simp; omega⟩ <;>
          cases pnR.rightNbr ⟨ps.length - 1 - i.1, by simp; omega⟩ <;>
          first | exact le_rfl | (dsimp only; split_ifs <;> norm_num)
      by_cases hF : isFull i
      · simp only [hF, ↓reduceIte]
        linarith [vertexRevenue_le_one (ML B) G S₀ π ω ps[i.1]]
      · simp only [hF, ↓reduceIte, add_zero]
        by_cases hact : ps[i.1] ∈ (cascadeState (ML B) G S₀ π ω (Fintype.card V)).active
        · have hex : ∃ t ≤ Fintype.card V, ps[i.1] ∈ (cascadeState (ML B) G S₀ π ω t).active :=
            ⟨Fintype.card V, le_rfl, hact⟩
          let t₁ := Nat.find hex
          have ht₁ : t₁ ≤ Fintype.card V ∧ ps[i.1] ∈ (cascadeState (ML B) G S₀ π ω t₁).active :=
            Nat.find_spec hex
          have ht₁_pos : 0 < t₁ := by
            by_contra h0
            have h0' : t₁ = 0 := by omega
            exact hps.disjoint_seed ps[i.1] (List.getElem_mem i.2)
              (by simpa [h0', cascadeState_zero] using ht₁.2)
          let t := t₁ - 1
          have ht_succ : t + 1 = t₁ := by omega
          have ht_lt : t < Fintype.card V := by omega
          have hnot_t : ps[i.1] ∉ (cascadeState (ML B) G S₀ π ω t).active := fun hm ↦
            Nat.find_min hex (by omega : t < t₁) ⟨by omega, hm⟩
          have hfr_t1 : ps[i.1] ∈ (cascadeState (ML B) G S₀ π ω (t + 1)).frontier := by
            have hm := ht_succ.symm ▸ ht₁.2
            rw [cascadeState_succ, cascadeStep_active, Finset.mem_union] at hm
            rw [cascadeState_succ]
            exact hm.resolve_left hnot_t
          have hrev_eq : vertexRevenue (ML B) G S₀ π ω ps[i.1] =
              (π (cascadeState (ML B) G S₀ π ω t).history ps[i.1]).1 := by
            change (cascadeState (ML B) G S₀ π ω (Fintype.card V)).rev ps[i.1] = _
            rw [cascadeState_rev_eq_of_mem_active (ML B) G (ht_succ.symm ▸ ht₁.2) (Fintype.card V)
              (by omega), cascadeState_succ, cascadeStep_rev]
            have hfr' : ps[i.1] ∈
                (cascadeStep (ML B) G π ω (cascadeState (ML B) G S₀ π ω t)).frontier :=
              cascadeState_succ (ML B) G S₀ π ω t ▸ hfr_t1
            simp only [hfr', ↓reduceIte]
          rw [hrev_eq]
          obtain ⟨-, ⟨u, hufr, hui⟩, hacc⟩ :=
            (mem_cascadeStep_frontier (ML B) G).mp (cascadeState_succ (ML B) G S₀ π ω t ▸ hfr_t1)
          rw [ltmBuyerModel_accepts_iff] at hacc
          rcases hacc with ⟨ha0, -⟩ | ⟨ha_pos, -, hle_w⟩
          · rw [ha0]; linarith
          · have hnot_all : ¬∀ x, G.Adj x ps[i.1] → x ∈ (cascadeState (ML B) G S₀ π ω t).active :=
              fun hall ↦ hF ⟨t, ht_lt, hfr_t1, hall⟩
            push Not at hnot_all
            obtain ⟨w, hwi, hw_not⟩ := hnot_all
            have hu_act : u ∈ (cascadeState (ML B) G S₀ π ω t).active :=
              cascadeState_frontier_subset_active (ML B) G S₀ π ω t hufr
            have hne_uw : u ≠ w := fun heq ↦ hw_not (heq ▸ hu_act)
            have hnb_eq : G.neighborFinset ps[i.1] = {u, w} := by
              have hsub : ({u, w} : Finset V) ⊆ G.neighborFinset ps[i.1] := by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl
                · exact (SimpleGraph.mem_neighborFinset G _ _).mpr hui.symm
                · exact (SimpleGraph.mem_neighborFinset G _ _).mpr hwi.symm
              refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
              rw [Finset.card_pair hne_uw, SimpleGraph.card_neighborFinset_eq_degree]
              exact hps.deg_le_two ps[i.1] (List.getElem_mem i.2)
            have hdeg2 : G.degree ps[i.1] = 2 := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb_eq, Finset.card_pair hne_uw]
            have hinter_eq :
                (cascadeState (ML B) G S₀ π ω t).active ∩ G.neighborFinset ps[i.1] = {u} := by
              ext x; simp only [Finset.mem_inter, hnb_eq, Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun ⟨hxa, hxw⟩ ↦ hxw.elim id fun hx ↦ (hw_not (hx ▸ hxa)).elim,
                fun hxu ↦ ⟨hxu ▸ hu_act, Or.inl hxu⟩⟩
            rw [hinter_eq, hdeg2, Finset.card_singleton] at hle_w
            norm_num at hle_w
            have ha_le1 : (π (cascadeState (ML B) G S₀ π ω t).history ps[i.1]).1 ≤ 1 := (π _ _).2.2
            rcases pn.adj_cover i u hui with huL | huR
            · have hwR : pn.rightNbr i = some w := by
                rcases pn.adj_cover i w hwi with hwL | hwR
                · exact (hne_uw (Option.some.inj (huL.trans hwL.symm))).elim
                · exact hwR.symm
              have hle_L : (1 : ℝ) ≤ ltmLeftBuy B G S₀ ps pn π i ω := by
                unfold ltmLeftBuy
                simp only [← huL, hwR]
                refine (Finset.single_le_sum (fun s _ ↦ by split_ifs <;> norm_num)
                  (Finset.mem_range.mpr ht_lt)).trans' ?_
                rw [ite_eq_left ⟨hufr, hw_not, hnot_t, ha_pos, hle_w⟩]
              linarith
            · have hwL : pn.leftNbr i = some w := by
                rcases pn.adj_cover i w hwi with hwL | hwR
                · exact hwL.symm
                · exact (hne_uw (Option.some.inj (huR.trans hwR.symm))).elim
              let j : Fin ps.reverse.length := ⟨ps.length - 1 - i.1, by simp; omega⟩
              have hj_el : ps.reverse[j.1] = ps[i.1] := by
                rw [List.getElem_reverse]; congr 1; dsimp only [j]; omega
              have hidx : (⟨ps.length - 1 - j.1, by dsimp only [j]; omega⟩ : Fin ps.length) = i :=
                Fin.ext (by dsimp only [j]; omega)
              have hj_left : pnR.leftNbr j = some u := by
                change pn.rightNbr ⟨ps.length - 1 - j.1, _⟩ = some u
                rw [hidx, ← huR]
              have hj_right : pnR.rightNbr j = some w := by
                change pn.leftNbr ⟨ps.length - 1 - j.1, _⟩ = some w
                rw [hidx, hwL]
              have hle_R : (1 : ℝ) ≤ ltmLeftBuy B G S₀ ps.reverse pnR π j ω := by
                unfold ltmLeftBuy
                simp only [hj_left, hj_right, hj_el]
                refine (Finset.single_le_sum (fun s _ ↦ by split_ifs <;> norm_num)
                  (Finset.mem_range.mpr ht_lt)).trans' ?_
                rw [ite_eq_left ⟨hufr, hw_not, hnot_t, ha_pos, hle_w⟩]
              linarith
        · change (cascadeState (ML B) G S₀ π ω (Fintype.card V)).rev ps[i.1] ≤ _
          rw [cascadeState_rev_eq_zero_of_notMem_active (ML B) G S₀ π ω _ hact]
          linarith
    have hfull_sum : ∑ i : Fin ps.length, (if isFull i then (1 : ℝ) else 0) ≤ 1 := by
      by_cases hex : ∃ i : Fin ps.length, isFull i
      · obtain ⟨i₀, hi₀⟩ := hex
        rw [Finset.sum_eq_single i₀]
        · simp [hi₀]
        · intro j _ hne
          have hnot : ¬isFull j := fun hj ↦ hne (hfull_unique j i₀ hj hi₀)
          simp [hnot]
        · intro hnot; exact (hnot (Finset.mem_univ i₀)).elim
      · push Not at hex
        rw [Finset.sum_eq_zero fun i _ ↦ by simp [hex i]]; norm_num
    have hrev_bij :
        ∑ i : Fin ps.length,
          ltmLeftBuy B G S₀ ps.reverse pnR π ⟨ps.length - 1 - i.1, by simp; omega⟩ ω =
        ∑ j : Fin ps.reverse.length, ltmLeftBuy B G S₀ ps.reverse pnR π j ω := by
      let e : Fin ps.length ≃ Fin ps.reverse.length :=
        { toFun := fun i ↦ ⟨ps.length - 1 - i.1, by have := i.2; simp; omega⟩
          invFun := fun j ↦ ⟨ps.length - 1 - j.1, by have := j.2; simp at this; omega⟩
          left_inv := fun i ↦ Fin.ext (by have := i.2; dsimp only; omega)
          right_inv := fun j ↦ Fin.ext (by have := j.2; simp at this; dsimp only; omega) }
      exact Equiv.sum_comp e fun j ↦ ltmLeftBuy B G S₀ ps.reverse pnR π j ω
    calc
      ∑ i : Fin ps.length, vertexRevenue (ML B) G S₀ π ω ps[i.1]
          ≤ ∑ i : Fin ps.length,
              (ltmLeftBuy B G S₀ ps pn π i ω +
                ltmLeftBuy B G S₀ ps.reverse pnR π ⟨ps.length - 1 - i.1, by simp; omega⟩ ω +
                (if isFull i then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum fun i _ ↦ hterm_le i
      _ = (∑ i : Fin ps.length, ltmLeftBuy B G S₀ ps pn π i ω) +
          (∑ j : Fin ps.reverse.length, ltmLeftBuy B G S₀ ps.reverse pnR π j ω) +
          ∑ i : Fin ps.length, (if isFull i then (1 : ℝ) else 0) := by
        simp only [Finset.sum_add_distrib, hrev_bij]
      _ ≤ _ := by linarith
  calc
    ∑ v ∈ ps.toFinset, expectedVertexRevenue (ML B) G S₀ π v
        = ∑ i : Fin ps.length, expectedVertexRevenue (ML B) G S₀ π ps[i.1] :=
      finset_sum_toFinset_eq_fin_sum hps.nodup _
    _ = ∫ ω, ∑ i : Fin ps.length, vertexRevenue (ML B) G S₀ π ω ps[i.1] ∂thresholdMeasure V :=
      (integral_finsetSum _ fun i _ ↦ integrable_vertexRevenue (ML B) G S₀ π ps[i.1]).symm
    _ ≤ ∫ ω, ((∑ i : Fin ps.length, ltmLeftBuy B G S₀ ps pn π i ω) +
          (∑ j : Fin ps.reverse.length, ltmLeftBuy B G S₀ ps.reverse pnR π j ω) + 1)
          ∂thresholdMeasure V := by
      refine integral_mono
        (integrable_finsetSum _ fun i _ ↦ integrable_vertexRevenue (ML B) G S₀ π _)
        (((integrable_finsetSum _ fun i _ ↦ hbuy_int pn i).add
          (integrable_finsetSum _ fun j _ ↦ hbuy_int pnR j)).add (integrable_const 1)) hpw_sum
    _ = (∑ i : Fin ps.length, ∫ ω, ltmLeftBuy B G S₀ ps pn π i ω ∂thresholdMeasure V) +
        (∑ j : Fin ps.reverse.length,
          ∫ ω, ltmLeftBuy B G S₀ ps.reverse pnR π j ω ∂thresholdMeasure V) + 1 := by
      have hI1 : Integrable (fun ω ↦ ∑ i : Fin ps.length, ltmLeftBuy B G S₀ ps pn π i ω)
          (thresholdMeasure V) := integrable_finsetSum _ fun i _ ↦ hbuy_int pn i
      have hI2 : Integrable (fun ω ↦ ∑ j : Fin ps.reverse.length,
          ltmLeftBuy B G S₀ ps.reverse pnR π j ω) (thresholdMeasure V) :=
        integrable_finsetSum _ fun j _ ↦ hbuy_int pnR j
      have hI12 : Integrable (fun ω ↦ (∑ i : Fin ps.length, ltmLeftBuy B G S₀ ps pn π i ω) +
          ∑ j : Fin ps.reverse.length, ltmLeftBuy B G S₀ ps.reverse pnR π j ω)
          (thresholdMeasure V) := hI1.add hI2
      rw [integral_add hI12 (integrable_const 1), integral_add hI1 hI2,
        integral_finsetSum _ fun i _ ↦ hbuy_int pn i,
        integral_finsetSum _ fun j _ ↦ hbuy_int pnR j]
      simp
    _ ≤ 1 + 1 + 1 := by linarith
    _ = 3 := by norm_num

end LTMPathBound

/-- **Lemma 2** (`main.tex:506-509`): for any max influence function `B : LTMInfluenceFn`, let
`K = sSup {x * B(x) | x ∈ (0, 1]}` (generalizing `max_x x * B(x)` without requiring attainment).
Then `0 < K` and `LTM_B` has model complexity at most `24 / K = O(1 / K)`. -/
theorem ltm_hasModelComplexity (B : LTMInfluenceFn) :
    let K := sSup {y : ℝ | ∃ x ∈ Set.Ioc (0 : ℝ) 1, y = x * B.B x}
    0 < K ∧ ∃ L f c q : ℝ, HasModelComplexity (ltmBuyerModel.{u} B) L f c q ∧
      modelComplexity L f c q ≤ 24 / K := by
  intro K
  let S : Set ℝ := {y : ℝ | ∃ x ∈ Set.Ioc (0 : ℝ) 1, y = x * B.B x}
  obtain ⟨x₀, hx₀, hBx₀⟩ := B.not_identically_zero
  have hSne : S.Nonempty := ⟨x₀ * B.B x₀, x₀, hx₀, rfl⟩
  have hSbdd : BddAbove S := ⟨1, by
    rintro _ ⟨x, hx, rfl⟩
    calc x * B.B x ≤ 1 * 1 := mul_le_mul hx.2 (B.B_le_one x hx) (B.B_nonneg x hx) zero_le_one
      _ = 1 := one_mul 1⟩
  have hKpos : 0 < K := lt_of_lt_of_le (mul_pos hx₀.1 hBx₀) (le_csSup hSbdd ⟨x₀, hx₀, rfl⟩)
  obtain ⟨y, hyS, hygt⟩ := exists_lt_of_lt_csSup hSne (by linarith : K / 2 < K)
  obtain ⟨x, hx, rfl⟩ := hyS
  have hxB_pos : 0 < x * B.B x := by linarith
  have hBx_pos : 0 < B.B x := pos_of_mul_pos_right hxB_pos hx.1.le
  have hBx_le1 : B.B x ≤ 1 := B.B_le_one x hx
  let L : ℝ := 3
  let f : ℝ := 1 / 2
  let c : ℝ := x
  let q : ℝ := (1 / 2) * B.B x
  have hcomp : HasModelComplexity (ltmBuyerModel.{u} B) L f c q := by
    refine
      { one_le_L := by norm_num [L]
        f_nonneg := by norm_num [f]
        f_lt_one := by norm_num [f]
        c_pos := hx.1
        q_pos := by dsimp only [q]; positivity
        q_le_one := by dsimp only [q]; linarith
        path_revenue_le := fun G _ S₀ ps hps π ↦ ltm_path_revenue_le B G hps π
        exists_paidAction := ⟨⟨x, hx.1.le, hx.2⟩, rfl, ?_⟩ }
    intro V _ _ G _ S₀ σ v _ hσv S' hSsub hSreach hSfrac
    set π := NonAdaptiveStrategy.toAdaptive σ
    have hdeg_pos : 0 < G.degree v := by
      have hcard_pos : 0 < S'.card := by
        have hpos : (0 : ℝ) < (S'.card : ℝ) := by
          have h0 : 0 ≤ f * (G.degree v : ℝ) := by dsimp only [f]; positivity
          linarith
        exact_mod_cast hpos
      have hle : S'.card ≤ G.degree v := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_le_card hSsub
      omega
    have hSne' : S'.Nonempty := by
      have hpos : (0 : ℝ) < (S'.card : ℝ) := by
        have h0 : 0 ≤ f * (G.degree v : ℝ) := by dsimp only [f]; positivity
        linarith
      exact Finset.card_pos.mp (by exact_mod_cast hpos)
    have hsub_ev : {ω : V → ℝ | ω v ≤ q} ⊆ {ω : V → ℝ | v ∈ finalActive (ML B) G S₀ π ω} := by
      intro ω hω
      have hex_u : ∀ u ∈ S',
          ∃ t < Fintype.card V, u ∈ (cascadeState (ML B) G S₀ π ω t).frontier := by
        intro u hu
        have hu_act : u ∈ finalActive (ML B) G S₀ π ω :=
          mem_finalActive_of_freeReachable (ML B) G (hSreach u hu)
        have hex : ∃ t ≤ Fintype.card V, u ∈ (cascadeState (ML B) G S₀ π ω t).active :=
          ⟨Fintype.card V, le_rfl, hu_act⟩
        classical
        let t₀ := Nat.find hex
        have ht₀ : t₀ ≤ Fintype.card V ∧ u ∈ (cascadeState (ML B) G S₀ π ω t₀).active :=
          Nat.find_spec hex
        have hfr : u ∈ (cascadeState (ML B) G S₀ π ω t₀).frontier := by
          cases ht : t₀ with
          | zero => simpa [ht, cascadeState_zero] using ht₀.2
          | succ k =>
            have hnot : u ∉ (cascadeState (ML B) G S₀ π ω k).active := fun hm ↦
              Nat.find_min hex (by omega : k < t₀) ⟨by omega, hm⟩
            rw [ht, cascadeState_succ, cascadeStep_active, Finset.mem_union] at ht₀
            rw [cascadeState_succ]
            exact ht₀.2.resolve_left hnot
        have hlt : t₀ < Fintype.card V := by
          rcases lt_or_eq_of_le ht₀.1 with hlt | heq
          · exact hlt
          · rw [heq, cascadeState_frontier_eq_empty_card] at hfr
            exact (Finset.notMem_empty u hfr).elim
        exact ⟨t₀, hlt, hfr⟩
      classical
      let ftime (u : V) : ℕ := if hu : u ∈ S' then (hex_u u hu).choose else 0
      obtain ⟨u_max, hu_max_mem, hu_max_ge⟩ := Finset.exists_max_image S' ftime hSne'
      let tmax := ftime u_max
      have htmax_spec : tmax < Fintype.card V ∧
          u_max ∈ (cascadeState (ML B) G S₀ π ω tmax).frontier := by
        simpa [tmax, ftime, hu_max_mem] using (hex_u u_max hu_max_mem).choose_spec
      have hS'_active : S' ⊆ (cascadeState (ML B) G S₀ π ω tmax).active ∩ G.neighborFinset v := by
        intro u hu
        refine Finset.mem_inter.mpr ⟨?_, hSsub hu⟩
        have htu := (hex_u u hu).choose_spec
        have hle : (hex_u u hu).choose ≤ tmax := by
          have := hu_max_ge u hu
          simpa [tmax, ftime, hu] using this
        exact cascadeState_active_mono (ML B) G S₀ π ω hle
          (cascadeState_frontier_subset_active (ML B) G S₀ π ω _ htu.2)
      by_cases hv_t : v ∈ (cascadeState (ML B) G S₀ π ω tmax).active
      · exact cascadeState_active_mono (ML B) G S₀ π ω (Nat.le_of_lt htmax_spec.1) hv_t
      · have hu_max_adj : G.Adj u_max v :=
          ((SimpleGraph.mem_neighborFinset G v u_max).mp (hSsub hu_max_mem)).symm
        have hv_fr : v ∈ (cascadeState (ML B) G S₀ π ω (tmax + 1)).frontier := by
          rw [cascadeState_succ, mem_cascadeStep_frontier]
          refine ⟨hv_t, ⟨u_max, htmax_spec.2, hu_max_adj⟩, ?_⟩
          rw [ltmBuyerModel_accepts_iff]
          refine Or.inr ⟨?_, ⟨u_max, htmax_spec.2, hu_max_adj⟩, ?_⟩
          · simpa [π, NonAdaptiveStrategy.toAdaptive_apply, hσv] using hx.1
          · simp only [π, NonAdaptiveStrategy.toAdaptive_apply, hσv]
            have hcard_le : (S'.card : ℝ) ≤
                (((cascadeState (ML B) G S₀ π ω tmax).active ∩ G.neighborFinset v).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hS'_active
            have hdeg_r : (0 : ℝ) < (G.degree v : ℝ) := by exact_mod_cast hdeg_pos
            have hfrac_le : (1 / 2 : ℝ) ≤
                (((cascadeState (ML B) G S₀ π ω tmax).active ∩ G.neighborFinset v).card : ℝ) /
                  (G.degree v : ℝ) := by
              rw [le_div_iff₀ hdeg_r]
              dsimp only [f] at hSfrac
              linarith
            calc
              ω v ≤ (1 / 2 : ℝ) * B.B x := hω
              _ ≤ (((cascadeState (ML B) G S₀ π ω tmax).active ∩ G.neighborFinset v).card : ℝ) /
                    (G.degree v : ℝ) * B.B x :=
                mul_le_mul_of_nonneg_right hfrac_le hBx_pos.le
        exact cascadeState_active_mono (ML B) G S₀ π ω (Nat.succ_le_of_lt htmax_spec.1)
          (cascadeState_frontier_subset_active (ML B) G S₀ π ω (tmax + 1) hv_fr)
    calc
      q = (thresholdMeasure V).real {ω : V → ℝ | ω v ≤ q} :=
        (thresholdMeasure_real_coord_Iic v (by dsimp only [q]; positivity)
          (by dsimp only [q]; linarith)).symm
      _ ≤ (thresholdMeasure V).real {ω | v ∈ finalActive (ML B) G S₀ π ω} :=
        measureReal_mono hsub_ev
  refine ⟨hKpos, L, f, c, q, hcomp, ?_⟩
  rw [modelComplexity_eq]
  have hval : L / ((1 - f) * c * q) = 12 / (x * B.B x) := by
    dsimp only [L, f, c, q]
    field_simp [hx.1.ne', hBx_pos.ne']
    ring
  rw [hval, div_le_div_iff₀ hxB_pos hKpos]
  linarith

end Papers.arxiv_0902_3485
