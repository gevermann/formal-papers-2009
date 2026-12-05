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

public import Papers.arxiv_0902_3485.ICM
import CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Live-Edge Percolation and Binary Reduction for Two-Coupon `ICM`

This module develops exact live-edge percolation characterizations and binary strategy reduction
for the multi-price Independent Cascade Model `icmBuyerModel` (`ICM.lean`), specializing to the
two-coupon cost function `twoCouponCostFn p` (`main.tex:804-812`, `main.tex:1015-1033`).

## Main definitions

* `Papers.arxiv_0902_3485.twoCouponAction`: binary action choosing either free (`1`) or full price
  (`p`) in `icmBuyerModel (twoCouponCostFn p hp0 hp1)`.
* `Papers.arxiv_0902_3485.twoCouponStrategy`: non-adaptive binary pricing strategy induced by
  `isFree : V → Bool`.
* `Papers.arxiv_0902_3485.LiveReachable`: directed live-edge reachability predicate from `S₀`
  under a non-adaptive `ICM` strategy `σ` and edge-threshold realization `ω`.

## Main results

* `Papers.arxiv_0902_3485.mem_finalActive_icm_iff_liveReachable`: for any non-adaptive `ICM`
  strategy `σ`, `v ∈ finalActive` holds if and only if `LiveReachable G S₀ σ ω v`.
* `Papers.arxiv_0902_3485.finalActive_icm_mono_of_le`: pointwise monotonicity of `finalActive`
  in the offered acceptance probabilities of a non-adaptive `ICM` strategy.
* `Papers.arxiv_0902_3485.expectedRevenue_le_twoCouponStrategy`: binary domination — every
  non-adaptive strategy in two-coupon `ICM` is dominated by its rounded `{free, full}` strategy.
* `Papers.arxiv_0902_3485.exists_opt_twoCouponStrategy`: existence of an optimal binary
  non-adaptive strategy attaining `optNonAdaptiveRevenue`.
* `Papers.arxiv_0902_3485.integral_thresholdMeasure_of_filter_le`: exact finite Bernoulli
  expansion for functions depending only on `{e ∈ D | ω e ≤ p}`.
* `Papers.arxiv_0902_3485.thresholdMeasure_real_exists_le`: exact union probability
  `1 - (1 - p) ^ E.card` for independent edge activations.
-/

public section

namespace Papers.arxiv_0902_3485

open MeasureTheory Cslib.GameTheory.Network

universe u

/-! ### Two-Coupon Actions and Binary Non-Adaptive Strategies -/

/-- Free action (`a = 1`, price `0`) in the two-coupon `ICM`. -/
@[expose] noncomputable def twoCouponFree : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩

/-- Full-price action (`a = p`, price `1`) in the two-coupon `ICM`. -/
@[expose] noncomputable def twoCouponFull (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    Set.Icc (0 : ℝ) 1 := ⟨p, hp0.le, hp1.le⟩

/-- Binary action in two-coupon `ICM`: `true` offers free (`a = 1`), `false` charges full price
(`a = p`). -/
@[expose] noncomputable def twoCouponAction (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (isFree : Bool) :
    Set.Icc (0 : ℝ) 1 :=
  if isFree then twoCouponFree else twoCouponFull p hp0 hp1

/-- Binary non-adaptive strategy in two-coupon `ICM` determined by `isFree : V → Bool`. -/
@[expose] noncomputable def twoCouponStrategy {V : Type u} (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (isFree : V → Bool) : NonAdaptiveStrategy V (Set.Icc (0 : ℝ) 1) :=
  fun v ↦ twoCouponAction p hp0 hp1 (isFree v)

theorem twoCouponAction_price (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (b : Bool) :
    (icmBuyerModel.{u} (twoCouponCostFn p hp0 hp1)).price (twoCouponAction p hp0 hp1 b) =
      if b then 0 else 1 := by
  cases b
  · simp [twoCouponAction, twoCouponFull, twoCouponCostFn_apply]
  · simp [twoCouponAction, twoCouponFree, twoCouponCostFn_apply, not_le.mpr hp1]

theorem twoCouponAction_val (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (b : Bool) :
    (twoCouponAction p hp0 hp1 b).1 = if b then 1 else p := by
  cases b <;> rfl

theorem twoCouponAction_true (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    twoCouponAction p hp0 hp1 true = twoCouponFree := rfl

theorem twoCouponAction_false (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    twoCouponAction p hp0 hp1 false = twoCouponFull p hp0 hp1 := rfl

theorem twoCouponStrategy_apply {V : Type u} (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (isFree : V → Bool) (v : V) :
    twoCouponStrategy p hp0 hp1 isFree v = twoCouponAction p hp0 hp1 (isFree v) := rfl

theorem twoCouponStrategy_val {V : Type u} (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (isFree : V → Bool) (v : V) :
    (twoCouponStrategy p hp0 hp1 isFree v).1 = if isFree v then 1 else p :=
  twoCouponAction_val p hp0 hp1 (isFree v)

theorem twoCouponStrategy_price {V : Type u} (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (isFree : V → Bool) (v : V) :
    (icmBuyerModel.{u} (twoCouponCostFn p hp0 hp1)).price
        (twoCouponStrategy p hp0 hp1 isFree v) =
      if isFree v then 0 else 1 :=
  twoCouponAction_price.{u} p hp0 hp1 (isFree v)

/-! ### Live-Edge Reachability Equivalence for Non-Adaptive `ICM` -/

/-- Directed live-edge reachability from `S₀` under a non-adaptive `ICM` strategy `σ` and threshold
realization `ω`: an edge `(u, v)` of `G` is live if `v` is offered free (`(σ v).1 = 1`) or
`ω (u, v) ≤ (σ v).1`. -/
inductive LiveReachable {V : Type u} (G : SimpleGraph V) (S₀ : Finset V)
    (σ : NonAdaptiveStrategy V (Set.Icc (0 : ℝ) 1)) (ω : V × V → ℝ) : V → Prop
  | seed {u : V} : u ∈ S₀ → LiveReachable G S₀ σ ω u
  | step {u v : V} : LiveReachable G S₀ σ ω u → G.Adj u v →
      ((σ v).1 = 1 ∨ ω (u, v) ≤ (σ v).1) → LiveReachable G S₀ σ ω v

theorem LiveReachable.mono {V : Type u} {G : SimpleGraph V} {S₀ : Finset V}
    {σ₁ σ₂ : NonAdaptiveStrategy V (Set.Icc (0 : ℝ) 1)} {ω : V × V → ℝ}
    (hle : ∀ v, (σ₁ v).1 ≤ (σ₂ v).1) {v : V} (h : LiveReachable G S₀ σ₁ ω v) :
    LiveReachable G S₀ σ₂ ω v := by
  induction h with
  | seed hu => exact .seed hu
  | @step u w _ huw hlive ih =>
    refine .step ih huw ?_
    rcases hlive with h1 | hle_ω
    · have hw : 1 ≤ (σ₂ w).1 := by linarith [hle w]
      exact Or.inl (le_antisymm (σ₂ w).2.2 hw)
    · exact Or.inr (hle_ω.trans (hle w))

theorem mem_finalActive_icm_iff_liveReachable (C : ICMCostFn) {V : Type u} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S₀ : Finset V)
    (σ : NonAdaptiveStrategy V (Set.Icc (0 : ℝ) 1)) (ω : V × V → ℝ) (v : V) :
    v ∈ finalActive (icmBuyerModel.{u} C) G S₀ (NonAdaptiveStrategy.toAdaptive σ) ω ↔
      LiveReachable G S₀ σ ω v := by
  let M : BuyerModel.{u} := icmBuyerModel.{u} C
  let π := NonAdaptiveStrategy.toAdaptive σ
  constructor
  · intro hv
    have hstep : ∀ t : ℕ, ∀ w ∈ (cascadeState M G S₀ π ω t).active, LiveReachable G S₀ σ ω w := by
      intro t
      induction t with
      | zero =>
        intro w hw
        exact .seed (by simpa [cascadeState_zero] using hw)
      | succ k ih =>
        intro w hw
        rw [cascadeState_succ, cascadeStep_active, Finset.mem_union] at hw
        rcases hw with hw_act | hw_fr
        · exact ih w hw_act
        · rw [mem_cascadeStep_frontier] at hw_fr
          obtain ⟨-, -, hacc⟩ := hw_fr
          rcases hacc with ⟨h1, u, hu_fr, huv⟩ | ⟨u, hu_fr, huv, hle⟩
          · exact .step (ih u (cascadeState_frontier_subset_active M G S₀ π ω k hu_fr)) huv
              (Or.inl h1)
          · exact .step (ih u (cascadeState_frontier_subset_active M G S₀ π ω k hu_fr)) huv
              (Or.inr hle)
    exact hstep (Fintype.card V) v hv
  · intro hreach
    induction hreach with
    | seed hu => exact seed_subset_cascadeState_active M G S₀ π ω (Fintype.card V) hu
    | @step u w _ huw hlive ih =>
      have hex : ∃ t < Fintype.card V, u ∈ (cascadeState M G S₀ π ω t).frontier := by
        have hact : ∃ t ≤ Fintype.card V, u ∈ (cascadeState M G S₀ π ω t).active :=
          ⟨Fintype.card V, le_rfl, ih⟩
        classical
        let t₀ := Nat.find hact
        have ht₀ : t₀ ≤ Fintype.card V ∧ u ∈ (cascadeState M G S₀ π ω t₀).active :=
          Nat.find_spec hact
        have hfr : u ∈ (cascadeState M G S₀ π ω t₀).frontier := by
          cases ht : t₀ with
          | zero => simpa [ht, cascadeState_zero] using ht₀.2
          | succ k =>
            have hnot : u ∉ (cascadeState M G S₀ π ω k).active := fun hm ↦
              Nat.find_min hact (show k < t₀ by omega) ⟨by omega, hm⟩
            rw [ht, cascadeState_succ, cascadeStep_active, Finset.mem_union] at ht₀
            rw [cascadeState_succ]
            exact ht₀.2.resolve_left hnot
        have hlt_card : t₀ < Fintype.card V := by
          rcases lt_or_eq_of_le ht₀.1 with hlt | heq
          · exact hlt
          · rw [heq, cascadeState_frontier_eq_empty_card] at hfr
            exact (Finset.notMem_empty u hfr).elim
        exact ⟨t₀, hlt_card, hfr⟩
      obtain ⟨t, ht, hufr⟩ := hex
      by_cases hwact : w ∈ (cascadeState M G S₀ π ω t).active
      · exact cascadeState_active_mono M G S₀ π ω (Nat.le_of_lt ht) hwact
      · have hwfr : w ∈ (cascadeState M G S₀ π ω (t + 1)).frontier := by
          rw [cascadeState_succ, mem_cascadeStep_frontier]
          refine ⟨hwact, ⟨u, hufr, huw⟩, ?_⟩
          rcases hlive with h1 | hle
          · exact Or.inl ⟨h1, u, hufr, huw⟩
          · exact Or.inr ⟨u, hufr, huw, hle⟩
        exact cascadeState_active_mono M G S₀ π ω (Nat.succ_le_of_lt ht)
          (cascadeState_frontier_subset_active M G S₀ π ω (t + 1) hwfr)

theorem finalActive_icm_mono_of_le (C : ICMCostFn) {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S₀ : Finset V)
    {σ₁ σ₂ : NonAdaptiveStrategy V (Set.Icc (0 : ℝ) 1)} (hle : ∀ v, (σ₁ v).1 ≤ (σ₂ v).1)
    (ω : V × V → ℝ) :
    finalActive (icmBuyerModel.{u} C) G S₀ (NonAdaptiveStrategy.toAdaptive σ₁) ω ⊆
      finalActive (icmBuyerModel.{u} C) G S₀ (NonAdaptiveStrategy.toAdaptive σ₂) ω := by
  intro v hv
  rw [mem_finalActive_icm_iff_liveReachable] at hv ⊢
  exact hv.mono hle

/-- Any initial seed vertex earns `0` revenue under every strategy and sample. -/
theorem vertexRevenue_eq_zero_of_mem_seed (M : BuyerModel.{u}) {V : Type u} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S₀ : Finset V)
    (π : AdaptiveStrategy V M.Action) (ω : M.Sample V) {v : V} (hvS : v ∈ S₀) :
    vertexRevenue M G S₀ π ω v = 0 := by
  rw [vertexRevenue_eq_cascadeState_rev]
  exact cascadeState_rev_eq_zero_of_mem_seed M G S₀ π ω (Fintype.card V) hvS

theorem expectedVertexRevenue_nonAdaptive_eq (M : BuyerModel.{u}) {V : Type u} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S₀ : Finset V)
    (σ : NonAdaptiveStrategy V M.Action) (v : V) :
    expectedVertexRevenue M G S₀ (NonAdaptiveStrategy.toAdaptive σ) v =
      if v ∈ S₀ then 0
      else M.price (σ v) *
        (M.sampleMeasure V).real
          {ω | v ∈ finalActive M G S₀ (NonAdaptiveStrategy.toAdaptive σ) ω} := by
  by_cases hvS : v ∈ S₀
  · simp only [hvS, ↓reduceIte]
    rw [expectedVertexRevenue_eq_integral]
    have hzero : (fun ω ↦ vertexRevenue M G S₀ (NonAdaptiveStrategy.toAdaptive σ) ω v) =
        fun _ ↦ (0 : ℝ) := funext fun ω ↦ vertexRevenue_eq_zero_of_mem_seed M G S₀ _ ω hvS
    rw [hzero, integral_zero]
  · simp only [hvS, ↓reduceIte]
    exact expectedVertexRevenue_nonAdaptive M G S₀ σ v hvS

/-! ### Binary Domination and Optimal Strategy Existence for Two-Coupon `ICM` -/

/-- Round any non-adaptive strategy `σ` for `twoCouponCostFn p` to its dominating `{free, full}`
Boolean indicator (`isFree v = true` iff `(σ v).1 > p`). -/
@[expose] noncomputable def roundToTwoCoupon {V : Type u} (p : ℝ)
    (σ : NonAdaptiveStrategy V (Set.Icc (0 : ℝ) 1)) : V → Bool :=
  fun v ↦ decide (p < (σ v).1)

theorem expectedRevenue_le_twoCouponStrategy {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S₀ : Finset V)
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (σ : NonAdaptiveStrategy V (Set.Icc (0 : ℝ) 1)) :
    expectedRevenue (icmBuyerModel.{u} (twoCouponCostFn p hp0 hp1)) G S₀
        (NonAdaptiveStrategy.toAdaptive σ) ≤
      expectedRevenue (icmBuyerModel.{u} (twoCouponCostFn p hp0 hp1)) G S₀
        (NonAdaptiveStrategy.toAdaptive
          (twoCouponStrategy p hp0 hp1 (roundToTwoCoupon p σ))) := by
  let M : BuyerModel.{u} := icmBuyerModel.{u} (twoCouponCostFn p hp0 hp1)
  let σ' := twoCouponStrategy p hp0 hp1 (roundToTwoCoupon p σ)
  have hle_prob : ∀ v, (σ v).1 ≤ (σ' v).1 := fun v ↦ by
    dsimp only [σ', twoCouponStrategy, roundToTwoCoupon]
    rw [twoCouponAction_val]
    by_cases h : p < (σ v).1
    · simp [h, (σ v).2.2]
    · simp [h, not_lt.mp h]
  have hprice_eq : ∀ v, M.price (σ v) = M.price (σ' v) := fun v ↦ by
    dsimp only [σ', twoCouponStrategy, roundToTwoCoupon]
    rw [twoCouponAction_price, icmBuyerModel_price, twoCouponCostFn_apply]
    by_cases h : p < (σ v).1
    · simp [h, not_le.mpr h]
    · simp [h, not_lt.mp h]
  rw [expectedRevenue_eq_sum_expectedVertexRevenue, expectedRevenue_eq_sum_expectedVertexRevenue]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  rw [expectedVertexRevenue_nonAdaptive_eq, expectedVertexRevenue_nonAdaptive_eq]
  split_ifs with hvS
  · exact le_rfl
  · rw [hprice_eq v]
    refine mul_le_mul_of_nonneg_left ?_ (M.price_nonneg _)
    exact measureReal_mono (fun ω hω ↦
      finalActive_icm_mono_of_le (twoCouponCostFn p hp0 hp1) G S₀ hle_prob ω hω)

theorem optNonAdaptiveRevenue_twoCoupon_le_of_forall_bool {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S₀ : Finset V)
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) {B : ℝ}
    (h : ∀ isFree : V → Bool,
      expectedRevenue (icmBuyerModel.{u} (twoCouponCostFn p hp0 hp1)) G S₀
        (NonAdaptiveStrategy.toAdaptive (twoCouponStrategy p hp0 hp1 isFree)) ≤ B) :
    optNonAdaptiveRevenue (icmBuyerModel.{u} (twoCouponCostFn p hp0 hp1)) G S₀ ≤ B :=
  optNonAdaptiveRevenue_le_of_forall (icmBuyerModel.{u} (twoCouponCostFn p hp0 hp1)) G S₀ fun σ ↦
    (expectedRevenue_le_twoCouponStrategy G S₀ p hp0 hp1 σ).trans (h (roundToTwoCoupon p σ))

theorem exists_opt_twoCouponStrategy {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S₀ : Finset V)
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ isFree : V → Bool,
      expectedRevenue (icmBuyerModel.{u} (twoCouponCostFn p hp0 hp1)) G S₀
        (NonAdaptiveStrategy.toAdaptive (twoCouponStrategy p hp0 hp1 isFree)) =
        optNonAdaptiveRevenue (icmBuyerModel.{u} (twoCouponCostFn p hp0 hp1)) G S₀ := by
  classical
  let M : BuyerModel.{u} := icmBuyerModel.{u} (twoCouponCostFn p hp0 hp1)
  let rev : (V → Bool) → ℝ := fun f ↦
    expectedRevenue M G S₀ (NonAdaptiveStrategy.toAdaptive (twoCouponStrategy p hp0 hp1 f))
  obtain ⟨f₀, -, hf₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (V → Bool)) rev
    ⟨fun _ ↦ true, Finset.mem_univ _⟩
  refine ⟨f₀, le_antisymm (expectedRevenue_le_optNonAdaptiveRevenue M G S₀ _) ?_⟩
  exact optNonAdaptiveRevenue_twoCoupon_le_of_forall_bool G S₀ p hp0 hp1 fun f ↦
    hf₀_max f (Finset.mem_univ f)

/-! ### Exact Finite Bernoulli Integration on `thresholdMeasure` -/

lemma unitMeasure_real_Iic_compl {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    unitMeasure.real (Set.Iic p)ᶜ = 1 - p := by
  rw [measureReal_compl measurableSet_Iic, unitMeasure_real_Iic hp0 hp1]
  simp [Measure.real]

lemma integral_unitMeasure_ite_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a b : ℝ) :
    ∫ x, (if x ≤ p then a else b) ∂unitMeasure = p * a + (1 - p) * b := by
  have hfun : ∀ x : ℝ, (if x ≤ p then a else b) =
      (Set.Iic p).indicator (fun _ ↦ a) x + (Set.Iic p)ᶜ.indicator (fun _ ↦ b) x := fun x ↦ by
    simp only [Set.indicator, Set.mem_Iic, Set.mem_compl_iff]
    split_ifs <;> ring
  simp_rw [hfun]
  rw [integral_add
      ((integrable_const a).indicator measurableSet_Iic)
      ((integrable_const b).indicator measurableSet_Iic.compl),
    integral_indicator_const _ measurableSet_Iic,
    integral_indicator_const _ measurableSet_Iic.compl,
    smul_eq_mul, smul_eq_mul, unitMeasure_real_Iic hp0 hp1, unitMeasure_real_Iic_compl hp0 hp1]

/-- Exact finite Bernoulli product expansion on `thresholdMeasure ι`: any function depending only
on `{e ∈ D | ω e ≤ p}` integrates to the weighted sum over `D.powerset`. -/
theorem integral_thresholdMeasure_of_filter_le {ι : Type u} [Fintype ι]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (D : Finset ι) (F : Finset ι → ℝ) :
    ∫ ω, F (D.filter fun e ↦ ω e ≤ p) ∂(thresholdMeasure ι) =
      ∑ A ∈ D.powerset, p ^ A.card * (1 - p) ^ (D.card - A.card) * F A := by
  classical
  induction D using Finset.induction generalizing F with
  | empty =>
    simp
  | @insert a D ha ih =>
    have hmeas_F : ∀ (G : Finset ι → ℝ) (S : Finset ι),
        Measurable fun ω : ι → ℝ ↦ G (S.filter fun e ↦ ω e ≤ p) := by
      intro G S
      have hdecomp : (fun ω : ι → ℝ ↦ G (S.filter fun e ↦ ω e ≤ p)) =
          fun ω ↦ ∑ A ∈ S.powerset,
            Set.indicator {ω' | S.filter (fun e ↦ ω' e ≤ p) = A} (fun _ ↦ G A) ω := by
        ext ω
        rw [Finset.sum_eq_single (S.filter fun e ↦ ω e ≤ p)]
        · simp [Set.indicator]
        · intro A _ hne
          simp [Set.indicator, Ne.symm hne]
        · intro hnot
          exact (hnot (Finset.mem_powerset.mpr (Finset.filter_subset _ _))).elim
      rw [hdecomp]
      refine Finset.measurable_sum _ fun A _ ↦ Measurable.indicator measurable_const ?_
      have hset' : {ω' : ι → ℝ | S.filter (fun e ↦ ω' e ≤ p) = A} =
          {ω' | A ⊆ S} ∩ ⋂ e ∈ S, if e ∈ A then {ω' | ω' e ≤ p} else {ω' | ¬ω' e ≤ p} := by
        ext ω'
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff,
          Finset.mem_filter]
        constructor
        · intro h
          refine ⟨fun e heA ↦ ((h e).mpr heA).1, fun e he ↦ ?_⟩
          split_ifs with heA
          · exact ((h e).mpr heA).2
          · intro hle; exact heA ((h e).mp ⟨he, hle⟩)
        · rintro ⟨hsub, h⟩ e
          constructor
          · rintro ⟨he, hle⟩
            by_contra heA
            have h1 := h e he
            simp only [heA, ↓reduceIte] at h1
            exact h1 hle
          · intro heA
            have he := hsub heA
            have h1 := h e he
            simp only [heA, ↓reduceIte] at h1
            exact ⟨he, h1⟩
      rw [hset']
      refine MeasurableSet.inter (MeasurableSet.const _)
        (Finset.measurableSet_biInter _ fun e _ ↦ ?_)
      split_ifs
      · exact (measurableSet_Iic (a := p)).preimage (measurable_pi_apply e)
      · exact (measurableSet_Iic (a := p)).compl.preimage (measurable_pi_apply e)
    have hint_F : ∀ (G : Finset ι → ℝ) (S : Finset ι),
        Integrable (fun ω : ι → ℝ ↦ G (S.filter fun e ↦ ω e ≤ p)) (thresholdMeasure ι) := by
      intro G S
      let C : ℝ := ∑ A ∈ S.powerset, |G A|
      refine Integrable.of_bound (hmeas_F G S).aestronglyMeasurable C (Filter.Eventually.of_forall
        fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (fun A _ ↦ abs_nonneg (G A))
        (Finset.mem_powerset.mpr (Finset.filter_subset _ _))
    let Φ (ω : ι → ℝ) (z : ℝ) : ℝ :=
      if z ≤ p then F (insert a (D.filter fun e ↦ ω e ≤ p)) else F (D.filter fun e ↦ ω e ≤ p)
    have hΦ_inv : ∀ (ω : ι → ℝ) (z : ℝ), Φ (Function.update ω a z) = Φ ω := by
      intro ω z
      funext z'
      have hf_eq : (D.filter fun e ↦ Function.update ω a z e ≤ p) =
          D.filter fun e ↦ ω e ≤ p := by
        ext e
        simp only [Finset.mem_filter]
        refine and_congr_right fun heD ↦ ?_
        have hne : e ≠ a := fun h ↦ ha (h ▸ heD)
        simp [hne]
      simp only [Φ, hf_eq]
    have hΦ_apply : ∀ ω : ι → ℝ,
        F ((insert a D).filter fun e ↦ ω e ≤ p) = Φ ω (ω a) := fun ω ↦ by
      dsimp only [Φ]
      split_ifs with hwa
      · congr 1
        ext e
        simp only [Finset.mem_filter, Finset.mem_insert]
        by_cases hea : e = a
        · subst hea; simp [hwa]
        · simp [hea]
      · congr 1
        ext e
        simp only [Finset.mem_filter, Finset.mem_insert]
        by_cases hea : e = a
        · subst hea; simp [hwa, ha]
        · simp [hea]
    have hI := MeasureTheory.integral_apply_eval_eq_integral_integral
      (μ := fun _ : ι ↦ unitMeasure) (i := a) (Φ := Φ) hΦ_inv
      (by simpa [thresholdMeasure_def, ← hΦ_apply] using hint_F F (insert a D))
    rw [thresholdMeasure_def]
    simp_rw [hΦ_apply]
    rw [hI]
    have hinner : ∀ ω : ι → ℝ, ∫ z, Φ ω z ∂unitMeasure =
        p * F (insert a (D.filter fun e ↦ ω e ≤ p)) +
          (1 - p) * F (D.filter fun e ↦ ω e ≤ p) := fun ω ↦
      integral_unitMeasure_ite_le hp0 hp1 _ _
    simp_rw [hinner]
    rw [← thresholdMeasure_def,
      integral_add ((hint_F (fun A ↦ F (insert a A)) D).const_mul p)
        ((hint_F F D).const_mul (1 - p)),
      integral_const_mul, integral_const_mul,
      ih (fun A ↦ F (insert a A)), ih F,
      Finset.sum_powerset_insert ha, Finset.card_insert_of_notMem ha,
      Finset.mul_sum, Finset.mul_sum]
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun A hA ↦ ?_
      have hcard : A.card ≤ D.card := Finset.card_le_card (Finset.mem_powerset.mp hA)
      have hsub : D.card + 1 - A.card = (D.card - A.card) + 1 := by omega
      rw [hsub, pow_succ]; ring
    · refine Finset.sum_congr rfl fun A hA ↦ ?_
      have haA : a ∉ A := fun hm ↦ ha (Finset.mem_powerset.mp hA hm)
      rw [Finset.card_insert_of_notMem haA, Nat.add_sub_add_right, pow_succ]; ring

/-- Bernoulli weights over `D.powerset` sum to `1`. -/
theorem sum_bernoulli_powerset {ι : Type u} (p : ℝ) (D : Finset ι) :
    ∑ A ∈ D.powerset, p ^ A.card * (1 - p) ^ (D.card - A.card) = 1 := by
  classical
  induction D using Finset.induction with
  | empty => simp
  | @insert a D ha ih =>
    rw [Finset.sum_powerset_insert ha, Finset.card_insert_of_notMem ha]
    have h1 : ∑ A ∈ D.powerset, p ^ A.card * (1 - p) ^ (D.card + 1 - A.card) =
        (1 - p) * ∑ A ∈ D.powerset, p ^ A.card * (1 - p) ^ (D.card - A.card) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      have hcard : A.card ≤ D.card := Finset.card_le_card (Finset.mem_powerset.mp hA)
      have hsub : D.card + 1 - A.card = (D.card - A.card) + 1 := by omega
      rw [hsub, pow_succ]; ring
    have h2 : ∑ A ∈ D.powerset,
          p ^ (insert a A).card * (1 - p) ^ (D.card + 1 - (insert a A).card) =
        p * ∑ A ∈ D.powerset, p ^ A.card * (1 - p) ^ (D.card - A.card) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      have haA : a ∉ A := fun hm ↦ ha (Finset.mem_powerset.mp hA hm)
      rw [Finset.card_insert_of_notMem haA, Nat.add_sub_add_right, pow_succ]; ring
    rw [h1, h2, ih]; ring

/-- Exact probability that at least one edge in a finite set `E` activates (`ω e ≤ p`):
`1 - (1 - p) ^ E.card`. -/
theorem thresholdMeasure_real_exists_le {ι : Type u} [Fintype ι]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (E : Finset ι) :
    (thresholdMeasure ι).real {ω | ∃ e ∈ E, ω e ≤ p} = 1 - (1 - p) ^ E.card := by
  classical
  have hmeas : MeasurableSet {ω : ι → ℝ | ∃ e ∈ E, ω e ≤ p} := by
    have heq : {ω : ι → ℝ | ∃ e ∈ E, ω e ≤ p} = ⋃ e ∈ E, {ω | ω e ≤ p} := by
      ext ω; simp
    rw [heq]
    exact Finset.measurableSet_biUnion _ fun e _ ↦
      (measurableSet_Iic (a := p)).preimage (measurable_pi_apply e)
  have hind : (thresholdMeasure ι).real {ω | ∃ e ∈ E, ω e ≤ p} =
      ∫ ω, (if (E.filter fun e ↦ ω e ≤ p).Nonempty then (1 : ℝ) else 0) ∂(thresholdMeasure ι) := by
    rw [← mul_one ((thresholdMeasure ι).real _), ← smul_eq_mul,
      ← integral_indicator_const (1 : ℝ) hmeas]
    congr 1; ext ω
    simp only [Set.indicator, Set.mem_ofPred_eq, Finset.Nonempty, Finset.mem_filter]
  rw [hind, integral_thresholdMeasure_of_filter_le hp0 hp1 E
      (fun A ↦ if A.Nonempty then (1 : ℝ) else 0)]
  have hsplit : ∑ A ∈ E.powerset,
        p ^ A.card * (1 - p) ^ (E.card - A.card) * (if A.Nonempty then (1 : ℝ) else 0) =
      (∑ A ∈ E.powerset, p ^ A.card * (1 - p) ^ (E.card - A.card)) -
        p ^ (∅ : Finset ι).card * (1 - p) ^ (E.card - (∅ : Finset ι).card) := by
    have hadd := Finset.add_sum_erase E.powerset
      (fun A ↦ p ^ A.card * (1 - p) ^ (E.card - A.card)) (Finset.empty_mem_powerset E)
    have hadd' := Finset.add_sum_erase E.powerset
      (fun A ↦ p ^ A.card * (1 - p) ^ (E.card - A.card) * (if A.Nonempty then (1 : ℝ) else 0))
      (Finset.empty_mem_powerset E)
    have hrest : ∑ A ∈ E.powerset.erase ∅,
          p ^ A.card * (1 - p) ^ (E.card - A.card) * (if A.Nonempty then (1 : ℝ) else 0) =
        ∑ A ∈ E.powerset.erase ∅, p ^ A.card * (1 - p) ^ (E.card - A.card) := by
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      have hne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hA).1
      simp only [hne, ↓reduceIte, mul_one]
    simp only [Finset.not_nonempty_empty, ite_false, mul_zero, zero_add] at hadd'
    linarith
  rw [hsplit, sum_bernoulli_powerset]
  simp

/-- Elementary Bernoulli inequality: for `0 ≤ p ≤ 1`, `1 - (1 - p) ^ m ≤ m * p`. -/
theorem one_sub_pow_le_mul {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) :
    1 - (1 - p) ^ m ≤ m * p := by
  induction m with
  | zero => simp
  | succ k ih =>
    have h1 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    have h2 : (1 - p) ^ k ≤ 1 := pow_le_one₀ h1 (by linarith)
    have h3 : 1 - (1 - p) ^ (k + 1) = (1 - (1 - p) ^ k) + p * (1 - p) ^ k := by
      rw [pow_succ]; ring
    rw [h3, Nat.cast_succ]
    nlinarith

/-- Strict Bernoulli inequality: for `0 < p < 1` and `m ≥ 2`, `1 - (1 - p) ^ m < m * p`. -/
theorem one_sub_pow_lt_mul {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {m : ℕ} (hm : 2 ≤ m) :
    1 - (1 - p) ^ m < m * p := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 1
    · subst hk; norm_num; nlinarith
    · have hk2 : 2 ≤ k := by omega
      have hih := ih hk2
      have h1 : 0 ≤ 1 - p := by linarith
      have h2 : (1 - p) ^ k ≤ 1 := pow_le_one₀ h1 (by linarith)
      have h3 : 1 - (1 - p) ^ (k + 1) = (1 - (1 - p) ^ k) + p * (1 - p) ^ k := by
        rw [pow_succ]; ring
      rw [h3, Nat.cast_succ]
      nlinarith

end Papers.arxiv_0902_3485
