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

public import Papers.arxiv_0902_3485.Percolation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Six-Vertex Adaptivity Gap Lower Bound (Section 4)

This module formalizes the 6-vertex adaptivity-gap example (`main.tex:804-812`) of Arthur,
Motwani, Sharma, and Xu, *"Pricing strategies for viral marketing on Social Networks"*
(`arXiv:0902.3485`): under the two-coupon Independent Cascade Model with `p = 1/2`, optimal
adaptive expected revenue (`17/8 = 2.125`) exceeds optimal non-adaptive expected revenue (`2`) by
a factor of at least `17/16 = 1.0625`.

## Main definitions

* `Papers.arxiv_0902_3485.sixVertexGraph`: the 6-vertex social network from `main.tex:804-812`.
* `Papers.arxiv_0902_3485.sixVertexModel`: the two-coupon `ICM` buyer model with `p = 1/2`.
* `Papers.arxiv_0902_3485.sixVertexAdaptiveStrategy`: the optimal adaptive pricing strategy on
  `sixVertexGraph`.

## Main results

* `Papers.arxiv_0902_3485.sixVertexAdaptive_expectedRevenue`: `sixVertexAdaptiveStrategy`
  achieves expected revenue `17/8`.
* `Papers.arxiv_0902_3485.sixVertex_optNonAdaptiveRevenue_eq`: optimal non-adaptive expected
  revenue on `sixVertexGraph` is exactly `2`.
* `Papers.arxiv_0902_3485.adaptivityGap_six_vertex_example`: adaptivity gap lower bound `17/16`.
-/

public section

namespace Papers.arxiv_0902_3485

open SimpleGraph MeasureTheory Cslib.GameTheory.Network

/-! ### Six-Vertex Adaptivity Gap Example (`17/16 = 1.0625`, `main.tex:804-812`) -/

/-- The 6-vertex social network from `main.tex:804-812`: a 4-cycle `0 - 1 - 2 - 3 - 0` together
with two pendant vertices `4, 5` attached to `2`. -/
@[expose] def sixVertexGraph : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 3)) ∨ (v = 0 ∧ (u = 1 ∨ u = 3)) ∨
    (u = 2 ∧ (v = 1 ∨ v = 3 ∨ v = 4 ∨ v = 5)) ∨ (v = 2 ∧ (u = 1 ∨ u = 3 ∨ u = 4 ∨ u = 5))
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance instDecidableRelSixVertexGraph : DecidableRel sixVertexGraph.Adj :=
  fun u v ↦ by unfold sixVertexGraph; infer_instance

/-- The two-coupon `ICM` buyer model with acceptance probability `p = 1/2` (`main.tex:806-808`). -/
noncomputable abbrev sixVertexModel : BuyerModel.{0} :=
  icmBuyerModel.{0} (twoCouponCostFn (1 / 2) (by norm_num) (by norm_num))

/-- The optimal adaptive strategy on `sixVertexGraph` (`main.tex:809-811`): charge full price `1`
everywhere, except offer `2` for free if the currently active set (`history.headD ∅`) is `{0, 1}`
or `{0, 3}`. -/
@[expose] noncomputable def sixVertexAdaptiveStrategy :
    AdaptiveStrategy (Fin 6) (Set.Icc (0 : ℝ) 1) :=
  fun history v ↦
    if v = 2 ∧ (history.headD ∅ = ({0, 1} : Finset (Fin 6)) ∨
        history.headD ∅ = ({0, 3} : Finset (Fin 6))) then
      twoCouponFree
    else
      twoCouponFull (1 / 2) (by norm_num) (by norm_num)

/-- The 8 directed edges of `sixVertexGraph` that can ever transmit an active recommendation from
seed `{0}`. -/
private def sixVertexRelevantEdges : Finset (Fin 6 × Fin 6) :=
  {(0, 1), (0, 3), (1, 2), (3, 2), (2, 1), (2, 3), (2, 4), (2, 5)}

/-- Computable finite cascade state for `sixVertexGraph` with integer vertex revenues. -/
private structure SixState where
  active : Finset (Fin 6)
  frontier : Finset (Fin 6)
  rev : Fin 6 → ℕ

/-- Boolean-predicate evaluation of `cascadeStep` on `sixVertexGraph` for any `{free, full}`-valued
adaptive strategy `π` depending only on the current active set and edge set `A`. -/
private def sixVertexStepBool (isFreeAt : Finset (Fin 6) → Fin 6 → Bool)
    (A : Finset (Fin 6 × Fin 6)) (st : SixState) : SixState :=
  let nextFrontier : Finset (Fin 6) := Finset.univ.filter fun v ↦
    v ∉ st.active ∧
      ((isFreeAt st.active v = true ∧ ∃ u ∈ st.frontier, sixVertexGraph.Adj u v) ∨
        ∃ u ∈ st.frontier, sixVertexGraph.Adj u v ∧ (u, v) ∈ A)
  { active := st.active ∪ nextFrontier
    frontier := nextFrontier
    rev := fun v ↦
      if v ∈ nextFrontier then (if isFreeAt st.active v then 0 else 1) else st.rev v }

private def sixVertexStateBool (isFreeAt : Finset (Fin 6) → Fin 6 → Bool)
    (A : Finset (Fin 6 × Fin 6)) : ℕ → SixState
  | 0 => { active := {0}, frontier := {0}, rev := fun _ ↦ 0 }
  | t + 1 => sixVertexStepBool isFreeAt A (sixVertexStateBool isFreeAt A t)

private def sixVertexRevNat (isFreeAt : Finset (Fin 6) → Fin 6 → Bool)
    (A : Finset (Fin 6 × Fin 6)) : ℕ :=
  ∑ v : Fin 6, (sixVertexStateBool isFreeAt A 6).rev v

private lemma sixVertex_cascadeState_eq_bool (isFreeAt : Finset (Fin 6) → Fin 6 → Bool)
    (ω : Fin 6 × Fin 6 → ℝ) :
    let π : AdaptiveStrategy (Fin 6) (Set.Icc (0 : ℝ) 1) :=
      fun hist v ↦ twoCouponAction (1 / 2) (by norm_num) (by norm_num) (isFreeAt (hist.headD ∅) v)
    let A := sixVertexRelevantEdges.filter fun e ↦ ω e ≤ 1 / 2
    ∀ t : ℕ,
      (cascadeState sixVertexModel sixVertexGraph {0} π ω t).active =
          (sixVertexStateBool isFreeAt A t).active ∧
        (cascadeState sixVertexModel sixVertexGraph {0} π ω t).frontier =
          (sixVertexStateBool isFreeAt A t).frontier ∧
        (cascadeState sixVertexModel sixVertexGraph {0} π ω t).history.headD ∅ =
          (sixVertexStateBool isFreeAt A t).active ∧
        ∀ v : Fin 6,
          (cascadeState sixVertexModel sixVertexGraph {0} π ω t).rev v =
            ((sixVertexStateBool isFreeAt A t).rev v : ℝ) := by
  intro π A t
  have hrel : ∀ u v : Fin 6, sixVertexGraph.Adj u v → v ≠ 0 → u ≠ 4 → u ≠ 5 →
      (u, v) ∈ sixVertexRelevantEdges := by decide
  have hfr_sub : ∀ r : ℕ, (sixVertexStateBool isFreeAt A r).frontier ⊆
      (sixVertexStateBool isFreeAt A r).active := fun r ↦ by
    cases r with
    | zero => exact Finset.Subset.refl _
    | succ r' => exact Finset.subset_union_right
  have h0act : ∀ k : ℕ, (0 : Fin 6) ∈ (sixVertexStateBool isFreeAt A k).active := fun k ↦ by
    induction k with
    | zero => simp [sixVertexStateBool]
    | succ m ih => exact Finset.mem_union_left _ ih
  have h4nb : ∀ w : Fin 6, sixVertexGraph.Adj w 4 → w = 2 := by decide
  have h5nb : ∀ w : Fin 6, sixVertexGraph.Adj w 5 → w = 2 := by decide
  have h4out : ∀ v : Fin 6, sixVertexGraph.Adj 4 v → v = 2 := by decide
  have h5out : ∀ v : Fin 6, sixVertexGraph.Adj 5 v → v = 2 := by decide
  have h2act_of_45 : ∀ m : ℕ,
      ((4 : Fin 6) ∈ (sixVertexStateBool isFreeAt A m).active →
        (2 : Fin 6) ∈ (sixVertexStateBool isFreeAt A m).active) ∧
      ((5 : Fin 6) ∈ (sixVertexStateBool isFreeAt A m).active →
        (2 : Fin 6) ∈ (sixVertexStateBool isFreeAt A m).active) := by
    intro m
    induction m with
    | zero => simp [sixVertexStateBool]
    | succ j ih =>
      constructor
      · intro h4
        rcases Finset.mem_union.mp h4 with h4a | h4f
        · exact Finset.mem_union_left _ (ih.1 h4a)
        · have hnb : ∃ w ∈ (sixVertexStateBool isFreeAt A j).frontier, sixVertexGraph.Adj w 4 := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h4f
            rcases h4f.2 with ⟨_, w, hw, hadj⟩ | ⟨w, hw, hadj, _⟩ <;> exact ⟨w, hw, hadj⟩
          obtain ⟨w, hw, hadj⟩ := hnb
          exact Finset.mem_union_left _ (hfr_sub j (h4nb w hadj ▸ hw))
      · intro h5
        rcases Finset.mem_union.mp h5 with h5a | h5f
        · exact Finset.mem_union_left _ (ih.2 h5a)
        · have hnb : ∃ w ∈ (sixVertexStateBool isFreeAt A j).frontier, sixVertexGraph.Adj w 5 := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h5f
            rcases h5f.2 with ⟨_, w, hw, hadj⟩ | ⟨w, hw, hadj, _⟩ <;> exact ⟨w, hw, hadj⟩
          obtain ⟨w, hw, hadj⟩ := hnb
          exact Finset.mem_union_left _ (hfr_sub j (h5nb w hadj ▸ hw))
  have hrel_step : ∀ (k : ℕ) (u v : Fin 6),
      u ∈ (sixVertexStateBool isFreeAt A k).frontier →
      sixVertexGraph.Adj u v →
      v ∉ (sixVertexStateBool isFreeAt A k).active →
      (u, v) ∈ sixVertexRelevantEdges := by
    intro k u v hu huv hv_not
    have hv0 : v ≠ 0 := fun h ↦ hv_not (h ▸ h0act k)
    have hu4 : u ≠ 4 := fun h4 ↦
      hv_not (h4out v (h4 ▸ huv) ▸ (h2act_of_45 k).1 (hfr_sub k (h4 ▸ hu)))
    have hu5 : u ≠ 5 := fun h5 ↦
      hv_not (h5out v (h5 ▸ huv) ▸ (h2act_of_45 k).2 (hfr_sub k (h5 ▸ hu)))
    exact hrel u v huv hv0 hu4 hu5
  induction t with
  | zero =>
    refine ⟨by simp [cascadeState_zero, sixVertexStateBool],
      by simp [cascadeState_zero, sixVertexStateBool],
      by simp [cascadeState_zero, sixVertexStateBool],
      fun _ ↦ by simp [cascadeState_zero, sixVertexStateBool]⟩
  | succ k ih =>
    obtain ⟨hact, hfr, hhist, hrev⟩ := ih
    have hfr_eq :
        (cascadeState sixVertexModel sixVertexGraph {0} π ω (k + 1)).frontier =
          (sixVertexStateBool isFreeAt A (k + 1)).frontier := by
      ext v
      rw [cascadeState_succ, mem_cascadeStep_frontier]
      simp only [sixVertexStateBool, sixVertexStepBool, Finset.mem_filter, Finset.mem_univ,
        true_and, hact, hfr]
      by_cases hv_act : v ∈ (sixVertexStateBool isFreeAt A k).active
      · simp [hv_act]
      · simp only [hv_act, not_false_eq_true, true_and]
        have hπv : π (cascadeState sixVertexModel sixVertexGraph {0} π ω k).history v =
            twoCouponAction (1 / 2) (by norm_num) (by norm_num)
              (isFreeAt (sixVertexStateBool isFreeAt A k).active v) := by
          dsimp only [π]; rw [hhist]
        rw [hπv, twoCouponAction_val]
        cases isFreeAt (sixVertexStateBool isFreeAt A k).active v
        · simp only [Bool.false_eq_true, false_and, false_or, ↓reduceIte]
          have hhalf_ne : (1 / 2 : ℝ) ≠ 1 := by norm_num
          simp only [hhalf_ne, false_and, false_or]
          constructor
          · rintro ⟨-, u, hu, huv, hle⟩
            exact ⟨u, hu, huv, Finset.mem_filter.mpr ⟨hrel_step k u v hu huv hv_act, hle⟩⟩
          · rintro ⟨u, hu, huv, hmemA⟩
            exact ⟨⟨u, hu, huv⟩, u, hu, huv, (Finset.mem_filter.mp hmemA).2⟩
        · simp only [true_and, ↓reduceIte]
          constructor
          · rintro ⟨hrec, _⟩; exact Or.inl hrec
          · intro h
            rcases h with hrec | ⟨u, hu, huv, _⟩
            · exact ⟨hrec, Or.inl hrec⟩
            · exact ⟨⟨u, hu, huv⟩, Or.inl ⟨u, hu, huv⟩⟩
    have hact_eq :
        (cascadeState sixVertexModel sixVertexGraph {0} π ω (k + 1)).active =
          (sixVertexStateBool isFreeAt A (k + 1)).active := by
      rw [cascadeState_succ, cascadeStep_active, ← cascadeState_succ, hact, hfr_eq]
      rfl
    have hhist_eq :
        (cascadeState sixVertexModel sixVertexGraph {0} π ω (k + 1)).history.headD ∅ =
          (sixVertexStateBool isFreeAt A (k + 1)).active := by
      rw [cascadeState_succ, cascadeStep_history, List.headD_cons, ← cascadeState_succ, hact_eq]
    refine ⟨hact_eq, hfr_eq, hhist_eq, fun v ↦ ?_⟩
    rw [cascadeState_succ, cascadeStep_rev, ← cascadeState_succ, hfr_eq, hrev v]
    dsimp only [sixVertexStateBool, sixVertexStepBool]
    by_cases hvfr : v ∈ (sixVertexStepBool isFreeAt A (sixVertexStateBool isFreeAt A k)).frontier
    · have hpr : sixVertexModel.price
          (π (cascadeState sixVertexModel sixVertexGraph {0} π ω k).history v) =
          ((if isFreeAt (sixVertexStateBool isFreeAt A k).active v
            then (0 : ℕ) else 1 : ℕ) : ℝ) := by
        dsimp only [π]
        rw [hhist]
        have htp := twoCouponAction_price.{0} (1 / 2) (by norm_num) (by norm_num)
          (isFreeAt (sixVertexStateBool isFreeAt A k).active v)
        change (icmBuyerModel.{0} (twoCouponCostFn (1 / 2) (by norm_num) (by norm_num))).price
          (twoCouponAction (1 / 2) (by norm_num) (by norm_num)
            (isFreeAt (sixVertexStateBool isFreeAt A k).active v)) = _
        rw [htp]
        cases isFreeAt (sixVertexStateBool isFreeAt A k).active v <;> simp
      simp only [sixVertexStepBool] at hvfr ⊢
      simp only [hvfr, ↓reduceIte]
      exact hpr
    · simp only [sixVertexStepBool] at hvfr ⊢
      simp only [hvfr, ↓reduceIte]

private lemma sixVertex_expectedRevenue_eq_sum (isFreeAt : Finset (Fin 6) → Fin 6 → Bool) :
    let π : AdaptiveStrategy (Fin 6) (Set.Icc (0 : ℝ) 1) :=
      fun hist v ↦ twoCouponAction (1 / 2) (by norm_num) (by norm_num) (isFreeAt (hist.headD ∅) v)
    expectedRevenue sixVertexModel sixVertexGraph {0} π =
      ((∑ A ∈ sixVertexRelevantEdges.powerset, sixVertexRevNat isFreeAt A : ℕ) : ℝ) / 256 := by
  intro π
  rw [expectedRevenue_eq_integral]
  have htot : ∀ ω : Fin 6 × Fin 6 → ℝ,
      totalRevenue sixVertexModel sixVertexGraph {0} π ω =
        ((sixVertexRevNat isFreeAt
          (sixVertexRelevantEdges.filter fun e ↦ ω e ≤ 1 / 2) : ℕ) : ℝ) := by
    intro ω
    rw [totalRevenue_eq_sum]
    simp_rw [vertexRevenue_eq_cascadeState_rev]
    unfold sixVertexRevNat
    push_cast
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    exact (sixVertex_cascadeState_eq_bool isFreeAt ω 6).2.2.2 v
  simp_rw [htot]
  rw [integral_thresholdMeasure_of_filter_le (p := 1 / 2) (by norm_num) (by norm_num)
      sixVertexRelevantEdges (fun A ↦ ((sixVertexRevNat isFreeAt A : ℕ) : ℝ))]
  have hcard8 : sixVertexRelevantEdges.card = 8 := by decide
  have hwt : ∀ A ∈ sixVertexRelevantEdges.powerset,
      (1 / 2 : ℝ) ^ A.card * (1 - 1 / 2) ^ (sixVertexRelevantEdges.card - A.card) =
        (1 / 256 : ℝ) := fun A hA ↦ by
    have hle : A.card ≤ 8 := hcard8 ▸ Finset.card_le_card (Finset.mem_powerset.mp hA)
    rw [hcard8, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← pow_add,
      Nat.add_sub_of_le hle]
    norm_num
  calc ∑ A ∈ sixVertexRelevantEdges.powerset,
          (1 / 2 : ℝ) ^ A.card * (1 - 1 / 2) ^ (sixVertexRelevantEdges.card - A.card) *
            ((sixVertexRevNat isFreeAt A : ℕ) : ℝ)
      = ∑ A ∈ sixVertexRelevantEdges.powerset,
          (1 / 256 : ℝ) * ((sixVertexRevNat isFreeAt A : ℕ) : ℝ) :=
        Finset.sum_congr rfl fun A hA ↦ by rw [hwt A hA]
    _ = (1 / 256 : ℝ) * ∑ A ∈ sixVertexRelevantEdges.powerset,
          ((sixVertexRevNat isFreeAt A : ℕ) : ℝ) := (Finset.mul_sum ..).symm
    _ = ((∑ A ∈ sixVertexRelevantEdges.powerset, sixVertexRevNat isFreeAt A : ℕ) : ℝ) / 256 := by
        push_cast; ring

private abbrev EdgeBools := Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool

private def sumBool2 (f : Bool → Bool → ℕ) : ℕ :=
  (f true true + f true false) + (f false true + f false false)

private def sumBool6 (f : Bool → Bool → Bool → Bool → Bool → Bool → ℕ) : ℕ :=
  sumBool2 fun a b ↦ sumBool2 fun c d ↦ sumBool2 fun e g ↦ f a b c d e g

private def sumBool8 (f : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → ℕ) : ℕ :=
  sumBool6 fun a b c d e g ↦ sumBool2 fun h k ↦ f a b c d e g h k

private def boolsOfEdgeSet (A : Finset (Fin 6 × Fin 6)) : EdgeBools :=
  (decide ((0, 1) ∈ A), decide ((0, 3) ∈ A), decide ((1, 2) ∈ A), decide ((3, 2) ∈ A),
   decide ((2, 1) ∈ A), decide ((2, 3) ∈ A), decide ((2, 4) ∈ A), decide ((2, 5) ∈ A))

private def edgeSetOfBools (b : EdgeBools) : Finset (Fin 6 × Fin 6) :=
  let (e01, e03, e12, e32, e21, e23, e24, e25) := b
  (if e01 then {(0, 1)} else ∅) ∪ (if e03 then {(0, 3)} else ∅) ∪
  (if e12 then {(1, 2)} else ∅) ∪ (if e32 then {(3, 2)} else ∅) ∪
  (if e21 then {(2, 1)} else ∅) ∪ (if e23 then {(2, 3)} else ∅) ∪
  (if e24 then {(2, 4)} else ∅) ∪ (if e25 then {(2, 5)} else ∅)

private lemma sum_powerset_sixVertexRelevantEdges
    (g : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → ℕ) :
    ∑ A ∈ sixVertexRelevantEdges.powerset,
        g (decide ((0, 1) ∈ A)) (decide ((0, 3) ∈ A))
          (decide ((1, 2) ∈ A)) (decide ((3, 2) ∈ A))
          (decide ((2, 1) ∈ A)) (decide ((2, 3) ∈ A))
          (decide ((2, 4) ∈ A)) (decide ((2, 5) ∈ A)) =
      sumBool8 g := by
  have hbij : ∑ A ∈ sixVertexRelevantEdges.powerset,
        g (decide ((0, 1) ∈ A)) (decide ((0, 3) ∈ A))
          (decide ((1, 2) ∈ A)) (decide ((3, 2) ∈ A))
          (decide ((2, 1) ∈ A)) (decide ((2, 3) ∈ A))
          (decide ((2, 4) ∈ A)) (decide ((2, 5) ∈ A)) =
      ∑ b : EdgeBools, g b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1 b.2.2.2.2.2.1
        b.2.2.2.2.2.2.1 b.2.2.2.2.2.2.2 := by
    refine Finset.sum_bij (fun A _ ↦ boolsOfEdgeSet A) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro A₁ hA₁ A₂ hA₂ heq
      have hsub₁ := Finset.mem_powerset.mp hA₁
      have hsub₂ := Finset.mem_powerset.mp hA₂
      simp only [boolsOfEdgeSet, Prod.mk.injEq, decide_eq_decide] at heq
      rcases heq with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      ext e
      by_cases he : e ∈ sixVertexRelevantEdges
      · simp only [sixVertexRelevantEdges, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      · exact ⟨fun hm ↦ (he (hsub₁ hm)).elim, fun hm ↦ (he (hsub₂ hm)).elim⟩
    · rintro ⟨e01, e03, e12, e32, e21, e23, e24, e25⟩ _
      refine ⟨edgeSetOfBools (e01, e03, e12, e32, e21, e23, e24, e25),
        Finset.mem_powerset.mpr ?_, ?_⟩
      · intro e he
        simp only [edgeSetOfBools, Finset.mem_union] at he
        rcases he with ((((((h | h) | h) | h) | h) | h) | h) | h <;>
          (split_ifs at h with hb <;> [simp_all [sixVertexRelevantEdges]; simp at h])
      · have hmem_e : ∀ (x : Fin 6 × Fin 6) (c : Bool) (y : Fin 6 × Fin 6),
            x ∈ (if c = true then ({y} : Finset (Fin 6 × Fin 6)) else ∅) ↔ c = true ∧ x = y := by
          intro x c y; cases c <;> simp
        simp only [boolsOfEdgeSet, edgeSetOfBools, Finset.mem_union, hmem_e, Prod.mk.injEq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
    · intro A _; rfl
  rw [hbij]
  simp only [sumBool8, sumBool6, sumBool2, Fintype.sum_prod_type, Fintype.sum_bool]

private lemma sixVertexStepBool_empty_fr (isFreeAt : Finset (Fin 6) → Fin 6 → Bool)
    (A : Finset (Fin 6 × Fin 6)) (st : SixState) (hfr : st.frontier = ∅) :
    sixVertexStepBool isFreeAt A st = st := by
  rcases st with ⟨act, fr, rev⟩
  dsimp only at hfr
  subst hfr
  have hnext : Finset.univ.filter (fun v : Fin 6 ↦
      v ∉ act ∧
        ((isFreeAt act v = true ∧ ∃ u ∈ (∅ : Finset (Fin 6)), sixVertexGraph.Adj u v) ∨
          ∃ u ∈ (∅ : Finset (Fin 6)), sixVertexGraph.Adj u v ∧ (u, v) ∈ A)) = ∅ := by
    ext v; simp
  dsimp only [sixVertexStepBool]
  rw [hnext]
  simp

private lemma sixVertexStateBool_stop (isFreeAt : Finset (Fin 6) → Fin 6 → Bool)
    (A : Finset (Fin 6 × Fin 6)) (n k : ℕ)
    (hfr : (sixVertexStateBool isFreeAt A n).frontier = ∅) :
    sixVertexStateBool isFreeAt A (n + k) = sixVertexStateBool isFreeAt A n := by
  induction k with
  | zero => rfl
  | succ m ih =>
    change sixVertexStepBool isFreeAt A (sixVertexStateBool isFreeAt A (n + m)) = _
    rw [ih]
    exact sixVertexStepBool_empty_fr isFreeAt A _ hfr

private def sixVertexAdapRevBool
    (e01 e03 e12 e32 e21 e23 e24 e25 : Bool) : ℕ :=
  match e01, e03 with
  | false, false => 0
  | true, false => 1 + (if e23 then 1 else 0) + (if e24 then 1 else 0) + (if e25 then 1 else 0)
  | false, true => 1 + (if e21 then 1 else 0) + (if e24 then 1 else 0) + (if e25 then 1 else 0)
  | true, true =>
    2 + if e12 || e32 then 1 + (if e24 then 1 else 0) + (if e25 then 1 else 0) else 0

/-- Adaptive expected revenue of `sixVertexAdaptiveStrategy` on `sixVertexGraph` is exactly `17/8`
(`2.125`, `main.tex:809-812`). -/
theorem sixVertexAdaptive_expectedRevenue :
    expectedRevenue sixVertexModel sixVertexGraph {0} sixVertexAdaptiveStrategy = 17 / 8 := by
  let isFreeAt : Finset (Fin 6) → Fin 6 → Bool := fun act v ↦
    decide (v = 2 ∧ (act = ({0, 1} : Finset (Fin 6)) ∨ act = ({0, 3} : Finset (Fin 6))))
  have hπ : sixVertexAdaptiveStrategy =
      fun hist v ↦
        twoCouponAction (1 / 2) (by norm_num) (by norm_num) (isFreeAt (hist.headD ∅) v) := by
    ext hist v
    dsimp only [sixVertexAdaptiveStrategy, isFreeAt]
    split_ifs with h
    · rw [decide_eq_true h, twoCouponAction_true]
    · rw [decide_eq_false h, twoCouponAction_false]
  rw [hπ, sixVertex_expectedRevenue_eq_sum isFreeAt]
  have hpt : ∀ A ∈ sixVertexRelevantEdges.powerset,
      sixVertexRevNat isFreeAt A =
        sixVertexAdapRevBool (decide ((0, 1) ∈ A)) (decide ((0, 3) ∈ A))
          (decide ((1, 2) ∈ A)) (decide ((3, 2) ∈ A))
          (decide ((2, 1) ∈ A)) (decide ((2, 3) ∈ A))
          (decide ((2, 4) ∈ A)) (decide ((2, 5) ∈ A)) := by
    intro A _
    have h4_adj : ∀ v : Fin 6, sixVertexGraph.Adj 4 v → v = 2 := by decide
    have h5_adj : ∀ v : Fin 6, sixVertexGraph.Adj 5 v → v = 2 := by decide
    have h3_adj : ∀ v : Fin 6, sixVertexGraph.Adj 3 v → v = 0 ∨ v = 2 := by decide
    have h1_adj : ∀ v : Fin 6, sixVertexGraph.Adj 1 v → v = 0 ∨ v = 2 := by decide
    have h0_nf : ∀ v : Fin 6, isFreeAt {0} v = false := by decide
    have h013_nf : ∀ v : Fin 6, isFreeAt {0, 1, 3} v = false := by decide
    have h0123_nf : ∀ v : Fin 6, isFreeAt {0, 1, 2, 3} v = false := by decide
    have h012_nf : ∀ v : Fin 6, isFreeAt {0, 1, 2} v = false := by decide
    have h023_nf : ∀ v : Fin 6, isFreeAt {0, 2, 3} v = false := by decide
    have h01_f : ∀ v : Fin 6, isFreeAt {0, 1} v = decide (v = 2) := by decide
    have h03_f : ∀ v : Fin 6, isFreeAt {0, 3} v = decide (v = 2) := by decide
    by_cases h01 : (0, 1) ∈ A <;> by_cases h03 : (0, 3) ∈ A
    · -- `(0,1) ∈ A`, `(0,3) ∈ A`: round 1 activates `{1, 3}`, round 2 activates `2` if `e12 ∨ e32`.
      have hst1 : sixVertexStateBool isFreeAt A 1 =
          { active := {0, 1, 3}, frontier := {1, 3},
            rev := fun v ↦ if v ∈ ({1, 3} : Finset (Fin 6)) then 1 else 0 } := by
        have hnf : Finset.univ.filter (fun v : Fin 6 ↦
            v ∉ ({0} : Finset (Fin 6)) ∧
              ((isFreeAt {0} v = true ∧ ∃ u ∈ ({0} : Finset (Fin 6)), sixVertexGraph.Adj u v) ∨
                ∃ u ∈ ({0} : Finset (Fin 6)), sixVertexGraph.Adj u v ∧ (u, v) ∈ A)) = {1, 3} := by
          ext v; fin_cases v <;> simp [h0_nf, sixVertexGraph, h01, h03]
        change sixVertexStepBool isFreeAt A (sixVertexStateBool isFreeAt A 0) = _
        dsimp only [sixVertexStateBool, sixVertexStepBool]
        rw [hnf]
        refine SixState.mk.injEq .. |>.mpr
          ⟨show ({0} : Finset (Fin 6)) ∪ {1, 3} = {0, 1, 3} by decide, rfl, funext fun v ↦ ?_⟩
        fin_cases v <;> simp [h0_nf]
      by_cases h2 : (1, 2) ∈ A ∨ (3, 2) ∈ A
      · have hst2 : sixVertexStateBool isFreeAt A 2 =
            { active := {0, 1, 2, 3}, frontier := {2},
              rev := fun v ↦ if v ∈ ({1, 2, 3} : Finset (Fin 6)) then 1 else 0 } := by
          have hnf : Finset.univ.filter (fun v : Fin 6 ↦
              v ∉ ({0, 1, 3} : Finset (Fin 6)) ∧
                ((isFreeAt {0, 1, 3} v = true ∧
                    ∃ u ∈ ({1, 3} : Finset (Fin 6)), sixVertexGraph.Adj u v) ∨
                  ∃ u ∈ ({1, 3} : Finset (Fin 6)), sixVertexGraph.Adj u v ∧ (u, v) ∈ A)) = {2} := by
            ext v; fin_cases v <;> simp [h013_nf, sixVertexGraph, h2]
          simp only [show sixVertexStateBool isFreeAt A 2 =
            sixVertexStepBool isFreeAt A (sixVertexStateBool isFreeAt A 1) from rfl, hst1,
            sixVertexStepBool, hnf]
          refine SixState.mk.injEq .. |>.mpr
            ⟨show ({0, 1, 3} : Finset (Fin 6)) ∪ {2} = {0, 1, 2, 3} by decide, rfl,
              funext fun v ↦ ?_⟩
          fin_cases v <;> simp [h013_nf]
        let nf3 : Finset (Fin 6) := Finset.univ.filter fun v : Fin 6 ↦
          (v = 4 ∨ v = 5) ∧ (2, v) ∈ A
        have hst3 : sixVertexStateBool isFreeAt A 3 =
            { active := {0, 1, 2, 3} ∪ nf3, frontier := nf3,
              rev := fun v ↦ if v ∈ nf3 then 1
                else if v ∈ ({1, 2, 3} : Finset (Fin 6)) then 1 else 0 } := by
          have hnf : Finset.univ.filter (fun v : Fin 6 ↦
              v ∉ ({0, 1, 2, 3} : Finset (Fin 6)) ∧
                ((isFreeAt {0, 1, 2, 3} v = true ∧
                    ∃ u ∈ ({2} : Finset (Fin 6)), sixVertexGraph.Adj u v) ∨
                  ∃ u ∈ ({2} : Finset (Fin 6)), sixVertexGraph.Adj u v ∧ (u, v) ∈ A)) = nf3 := by
            ext v; fin_cases v <;> simp [nf3, h0123_nf, sixVertexGraph]
          simp only [show sixVertexStateBool isFreeAt A 3 =
            sixVertexStepBool isFreeAt A (sixVertexStateBool isFreeAt A 2) from rfl, hst2,
            sixVertexStepBool, hnf]
          refine SixState.mk.injEq .. |>.mpr ⟨rfl, rfl, funext fun v ↦ ?_⟩
          fin_cases v <;> simp [h0123_nf]
        have hfr4 : (sixVertexStateBool isFreeAt A 4).frontier = ∅ := by
          simp only [show sixVertexStateBool isFreeAt A 4 =
            sixVertexStepBool isFreeAt A (sixVertexStateBool isFreeAt A 3) from rfl, hst3,
            sixVertexStepBool]
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and]
          intro hv hcond
          have hnb : ∃ u ∈ nf3, sixVertexGraph.Adj u v := by
            rcases hcond with ⟨_, u, hu, huv⟩ | ⟨u, hu, huv, _⟩ <;> exact ⟨u, hu, huv⟩
          obtain ⟨u, hu, huv⟩ := hnb
          have hv2 : v = 2 := by
            rcases (Finset.mem_filter.mp hu).2.1 with rfl | rfl
            · exact h4_adj v huv
            · exact h5_adj v huv
          exact hv (Finset.mem_union_left _ (by simp [hv2]))
        have hst4_rev : (sixVertexStateBool isFreeAt A 4).rev =
            (sixVertexStateBool isFreeAt A 3).rev := by
          have h4 := show sixVertexStateBool isFreeAt A 4 =
            sixVertexStepBool isFreeAt A (sixVertexStateBool isFreeAt A 3) from rfl
          ext v; rw [h4]; simp only [sixVertexStepBool]
          have hvnot : v ∉ (sixVertexStateBool isFreeAt A 4).frontier := by simp [hfr4]
          rw [h4] at hvnot; simp only [sixVertexStepBool] at hvnot; simp [hvnot]
        have hst6 : sixVertexStateBool isFreeAt A 6 = sixVertexStateBool isFreeAt A 4 :=
          sixVertexStateBool_stop isFreeAt A 4 2 hfr4
        unfold sixVertexRevNat
        rw [hst6, hst4_rev, hst3, Fin.sum_univ_six]
        simp [nf3, sixVertexAdapRevBool, h01, h03, h2]
        omega
      · have hfr2 : (sixVertexStateBool isFreeAt A 2).frontier = ∅ := by
          simp only [show sixVertexStateBool isFreeAt A 2 =
            sixVertexStepBool isFreeAt A (sixVertexStateBool isFreeAt A 1) from rfl, hst1,
            sixVertexStepBool]
          ext v; fin_cases v <;> simp [h013_nf, sixVertexGraph, h2]
        have hst2_eq : sixVertexStateBool isFreeAt A 2 =
            { active := {0, 1, 3}, frontier := ∅,
              rev := fun v ↦ if v ∈ ({1, 3} : Finset (Fin 6)) then 1 else 0 } := by
          have h2eq : sixVertexStateBool isFreeAt A 2 =
              sixVertexStepBool isFreeAt A (sixVertexStateBool isFreeAt A 1) := rfl
          have hnf : Finset.univ.filter (fun v : Fin 6 ↦
              v ∉ ({0, 1, 3} : Finset (Fin 6)) ∧
                ((isFreeAt {0, 1, 3} v = true ∧
                    ∃ u ∈ ({1, 3} : Finset (Fin 6)), sixVertexGraph.Adj u v) ∨
                  ∃ u ∈ ({1, 3} : Finset (Fin 6)), sixVertexGraph.Adj u v ∧ (u, v) ∈ A)) = ∅ := by
            simpa [h2eq, hst1, sixVertexStepBool] using hfr2
          simp only [h2eq, hst1, sixVertexStepBool, hnf, Finset.union_empty, Finset.notMem_empty,
            ↓reduceIte]
        have hst6 : sixVertexStateBool isFreeAt A 6 = sixVertexStateBool isFreeAt A 2 :=
          sixVertexStateBool_stop isFreeAt A 2 4 hfr2
        unfold sixVertexRevNat
        rw [hst6, hst2_eq, Fin.sum_univ_six]
        simp [sixVertexAdapRevBool, h01, h03, h2]
    · -- `(0,1) ∈ A` and `(0,3) ∉ A`: round 1 activates `{1}`, round 2 activates `2` FREE, round 3
      -- activates `{v ∈ {3,4,5} | (2,v) ∈ A}`
      have hst1 : sixVertexStateBool isFreeAt A 1 =
          { active := {0, 1}, frontier := {1},
            rev := fun v ↦ if v = 1 then 1 else 0 } := by
        have hnf : Finset.univ.filter (fun v : Fin 6 ↦
            v ∉ ({0} : Finset (Fin 6)) ∧
              ((isFreeAt {0} v = true ∧ ∃ u ∈ ({0} : Finset (Fin 6)), sixVertexGraph.Adj u v) ∨
                ∃ u ∈ ({0} : Finset (Fin 6)), sixVertexGraph.Adj u v ∧ (u, v) ∈ A)) = {1} := by
          ext v; fin_cases v <;> simp [h0_nf, sixVertexGraph, h01, h03]
        change sixVertexStepBool isFreeAt A (sixVertexStateBool isFreeAt A 0) = _
        dsimp only [sixVertexStateBool, sixVertexStepBool]
        rw [hnf]
        refine SixState.mk.injEq .. |>.mpr
          ⟨show ({0} : Finset (Fin 6)) ∪ {1} = {0, 1} by decide, rfl, funext fun v ↦ ?_⟩
        fin_cases v <;> simp [h0_nf]
      have hst2 : sixVertexStateBool isFreeAt A 2 =
          { active := {0, 1, 2}, frontier := {2},
            rev := fun v ↦ if v = 1 then 1 else 0 } := by
        have hnf : Finset.univ.filter (fun v : Fin 6 ↦
            v ∉ ({0, 1} : Finset (Fin 6)) ∧
              ((isFreeAt {0, 1} v = true ∧
                  ∃ u ∈ ({1} : Finset (Fin 6)), sixVertexGraph.Adj u v) ∨
                ∃ u ∈ ({1} : Finset (Fin 6)), sixVertexGraph.Adj u v ∧ (u, v) ∈ A)) = {2} := by
          ext v; fin_cases v <;> simp [h01_f, sixVertexGraph]
        simp only [show sixVertexStateBool isFreeAt A 2 =
          sixVertexStepBool isFreeAt A (sixVertexStateBool isFreeAt A 1) from rfl, hst1,
          sixVertexStepBool, hnf]
        refine SixState.mk.injEq .. |>.mpr
          ⟨show ({0, 1} : Finset (Fin 6)) ∪ {2} = {0, 1, 2} by decide, rfl, funext fun v ↦ ?_⟩
        fin_cases v <;> simp [h01_f]
      let nf3 : Finset (Fin 6) := Finset.univ.filter fun v : Fin 6 ↦
        (v = 3 ∨ v = 4 ∨ v = 5) ∧ (2, v) ∈ A
      have hst3 : sixVertexStateBool isFreeAt A 3 =
          { active := {0, 1, 2} ∪ nf3, frontier := nf3,
            rev := fun v ↦ if v ∈ nf3 then 1 else if v = 1 then 1 else 0 } := by
        have hnf : Finset.univ.filter (fun v : Fin 6 ↦
            v ∉ ({0, 1, 2} : Finset (Fin 6)) ∧
              ((isFreeAt {0, 1, 2} v = true ∧
                  ∃ u ∈ ({2} : Finset (Fin 6)), sixVertexGraph.Adj u v) ∨
                ∃ u ∈ ({2} : Finset (Fin 6)), sixVertexGraph.Adj u v ∧ (u, v) ∈ A)) = nf3 := by
          ext v; fin_cases v <;> simp [nf3, h012_nf, sixVertexGraph]
        simp only [show sixVertexStateBool isFreeAt A 3 =
          sixVertexStepBool isFreeAt A (sixVertexStateBool isFreeAt A 2) from rfl, hst2,
          sixVertexStepBool, hnf]
        refine SixState.mk.injEq .. |>.mpr ⟨rfl, rfl, funext fun v ↦ ?_⟩
        fin_cases v <;> simp [h012_nf]
      have hfr4 : (sixVertexStateBool isFreeAt A 4).frontier = ∅ := by
        simp only [show sixVertexStateBool isFreeAt A 4 =
          sixVertexStepBool isFreeAt A (sixVertexStateBool isFreeAt A 3) from rfl, hst3,
          sixVertexStepBool]
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        intro hv hcond
        have hnb : ∃ u ∈ nf3, sixVertexGraph.Adj u v := by
          rcases hcond with ⟨_, u, hu, huv⟩ | ⟨u, hu, huv, _⟩ <;> exact ⟨u, hu, huv⟩
        obtain ⟨u, hu, huv⟩ := hnb
        have hv02 : v = 0 ∨ v = 2 := by
          rcases (Finset.mem_filter.mp hu).2.1 with rfl | rfl | rfl
          · exact h3_adj v huv
          · exact Or.inr (h4_adj v huv)
          · exact Or.inr (h5_adj v huv)
        exact hv (Finset.mem_union_left _ (by rcases hv02 with rfl | rfl <;> decide))
      have hst4_rev : (sixVertexStateBool isFreeAt A 4).rev =
          (sixVertexStateBool isFreeAt A 3).rev := by
        have h4 := show sixVertexStateBool isFreeAt A 4 =
          sixVertexStepBool isFreeAt A (sixVertexStateBool isFreeAt A 3) from rfl
        ext v; rw [h4]; simp only [sixVertexStepBool]
        have hvnot : v ∉ (sixVertexStateBool isFreeAt A 4).frontier := by simp [hfr4]
        rw [h4] at hvnot; simp only [sixVertexStepBool] at hvnot; simp [hvnot]
      have hst6 : sixVertexStateBool isFreeAt A 6 = sixVertexStateBool isFreeAt A 4 :=
        sixVertexStateBool_stop isFreeAt A 4 2 hfr4
      unfold sixVertexRevNat
      rw [hst6, hst4_rev, hst3, Fin.sum_univ_six]
      simp [nf3, sixVertexAdapRevBool, h01, h03]
    · -- `(0,1) ∉ A` and `(0,3) ∈ A`: symmetric to `(0,1) ∈ A, (0,3) ∉ A`.
      have hst1 : sixVertexStateBool isFreeAt A 1 =
          { active := {0, 3}, frontier := {3},
            rev := fun v ↦ if v = 3 then 1 else 0 } := by
        have hnf : Finset.univ.filter (fun v : Fin 6 ↦
            v ∉ ({0} : Finset (Fin 6)) ∧
              ((isFreeAt {0} v = true ∧ ∃ u ∈ ({0} : Finset (Fin 6)), sixVertexGraph.Adj u v) ∨
                ∃ u ∈ ({0} : Finset (Fin 6)), sixVertexGraph.Adj u v ∧ (u, v) ∈ A)) = {3} := by
          ext v; fin_cases v <;> simp [h0_nf, sixVertexGraph, h01, h03]
        change sixVertexStepBool isFreeAt A (sixVertexStateBool isFreeAt A 0) = _
        dsimp only [sixVertexStateBool, sixVertexStepBool]
        rw [hnf]
        refine SixState.mk.injEq .. |>.mpr
          ⟨show ({0} : Finset (Fin 6)) ∪ {3} = {0, 3} by decide, rfl, funext fun v ↦ ?_⟩
        fin_cases v <;> simp [h0_nf]
      have hst2 : sixVertexStateBool isFreeAt A 2 =
          { active := {0, 2, 3}, frontier := {2},
            rev := fun v ↦ if v = 3 then 1 else 0 } := by
        have hnf : Finset.univ.filter (fun v : Fin 6 ↦
            v ∉ ({0, 3} : Finset (Fin 6)) ∧
              ((isFreeAt {0, 3} v = true ∧
                  ∃ u ∈ ({3} : Finset (Fin 6)), sixVertexGraph.Adj u v) ∨
                ∃ u ∈ ({3} : Finset (Fin 6)), sixVertexGraph.Adj u v ∧ (u, v) ∈ A)) = {2} := by
          ext v; fin_cases v <;> simp [h03_f, sixVertexGraph]
        simp only [show sixVertexStateBool isFreeAt A 2 =
          sixVertexStepBool isFreeAt A (sixVertexStateBool isFreeAt A 1) from rfl, hst1,
          sixVertexStepBool, hnf]
        refine SixState.mk.injEq .. |>.mpr
          ⟨show ({0, 3} : Finset (Fin 6)) ∪ {2} = {0, 2, 3} by decide, rfl, funext fun v ↦ ?_⟩
        fin_cases v <;> simp [h03_f]
      let nf3 : Finset (Fin 6) := Finset.univ.filter fun v : Fin 6 ↦
        (v = 1 ∨ v = 4 ∨ v = 5) ∧ (2, v) ∈ A
      have hst3 : sixVertexStateBool isFreeAt A 3 =
          { active := {0, 2, 3} ∪ nf3, frontier := nf3,
            rev := fun v ↦ if v ∈ nf3 then 1 else if v = 3 then 1 else 0 } := by
        have hnf : Finset.univ.filter (fun v : Fin 6 ↦
            v ∉ ({0, 2, 3} : Finset (Fin 6)) ∧
              ((isFreeAt {0, 2, 3} v = true ∧
                  ∃ u ∈ ({2} : Finset (Fin 6)), sixVertexGraph.Adj u v) ∨
                ∃ u ∈ ({2} : Finset (Fin 6)), sixVertexGraph.Adj u v ∧ (u, v) ∈ A)) = nf3 := by
          ext v; fin_cases v <;> simp [nf3, h023_nf, sixVertexGraph]
        simp only [show sixVertexStateBool isFreeAt A 3 =
          sixVertexStepBool isFreeAt A (sixVertexStateBool isFreeAt A 2) from rfl, hst2,
          sixVertexStepBool, hnf]
        refine SixState.mk.injEq .. |>.mpr ⟨rfl, rfl, funext fun v ↦ ?_⟩
        fin_cases v <;> simp [h023_nf]
      have hfr4 : (sixVertexStateBool isFreeAt A 4).frontier = ∅ := by
        simp only [show sixVertexStateBool isFreeAt A 4 =
          sixVertexStepBool isFreeAt A (sixVertexStateBool isFreeAt A 3) from rfl, hst3,
          sixVertexStepBool]
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        intro hv hcond
        have hnb : ∃ u ∈ nf3, sixVertexGraph.Adj u v := by
          rcases hcond with ⟨_, u, hu, huv⟩ | ⟨u, hu, huv, _⟩ <;> exact ⟨u, hu, huv⟩
        obtain ⟨u, hu, huv⟩ := hnb
        have hv02 : v = 0 ∨ v = 2 := by
          rcases (Finset.mem_filter.mp hu).2.1 with rfl | rfl | rfl
          · exact h1_adj v huv
          · exact Or.inr (h4_adj v huv)
          · exact Or.inr (h5_adj v huv)
        exact hv (Finset.mem_union_left _ (by rcases hv02 with rfl | rfl <;> decide))
      have hst4_rev : (sixVertexStateBool isFreeAt A 4).rev =
          (sixVertexStateBool isFreeAt A 3).rev := by
        have h4 := show sixVertexStateBool isFreeAt A 4 =
          sixVertexStepBool isFreeAt A (sixVertexStateBool isFreeAt A 3) from rfl
        ext v; rw [h4]; simp only [sixVertexStepBool]
        have hvnot : v ∉ (sixVertexStateBool isFreeAt A 4).frontier := by simp [hfr4]
        rw [h4] at hvnot; simp only [sixVertexStepBool] at hvnot; simp [hvnot]
      have hst6 : sixVertexStateBool isFreeAt A 6 = sixVertexStateBool isFreeAt A 4 :=
        sixVertexStateBool_stop isFreeAt A 4 2 hfr4
      unfold sixVertexRevNat
      rw [hst6, hst4_rev, hst3, Fin.sum_univ_six]
      simp [nf3, sixVertexAdapRevBool, h01, h03]
      omega
    · -- `(0,1) ∉ A` and `(0,3) ∉ A`: round 1 frontier is empty, total revenue `0`.
      have hst1 : sixVertexStateBool isFreeAt A 1 =
          { active := {0}, frontier := ∅, rev := fun _ ↦ 0 } := by
        have hnf : Finset.univ.filter (fun v : Fin 6 ↦
            v ∉ ({0} : Finset (Fin 6)) ∧
              ((isFreeAt {0} v = true ∧ ∃ u ∈ ({0} : Finset (Fin 6)), sixVertexGraph.Adj u v) ∨
                ∃ u ∈ ({0} : Finset (Fin 6)), sixVertexGraph.Adj u v ∧ (u, v) ∈ A)) = ∅ := by
          ext v; fin_cases v <;> simp [h0_nf, sixVertexGraph, h01, h03]
        change sixVertexStepBool isFreeAt A (sixVertexStateBool isFreeAt A 0) = _
        dsimp only [sixVertexStateBool, sixVertexStepBool]
        rw [hnf]
        simp
      have hfr1 : (sixVertexStateBool isFreeAt A 1).frontier = ∅ := by rw [hst1]
      have hst6 : sixVertexStateBool isFreeAt A 6 = sixVertexStateBool isFreeAt A 1 :=
        sixVertexStateBool_stop isFreeAt A 1 5 hfr1
      unfold sixVertexRevNat
      rw [hst6, hst1]
      simp [sixVertexAdapRevBool, h01, h03]
  rw [Finset.sum_congr rfl hpt, sum_powerset_sixVertexRelevantEdges]
  have hsum : sumBool8 sixVertexAdapRevBool = 544 := by decide
  rw [hsum]; norm_num

private def sixVertexNonAdapRev8 (b1 b2 b3 b4 b5 e01 e03 e12 e32 e21 e23 e24 e25 : Bool) : ℕ :=
  let r2 := ((b1 || e01) && (b2 || e12)) || ((b3 || e03) && (b2 || e32))
  let r1 := (b1 || e01) || ((b3 || e03) && (b2 || e32) && (b1 || e21))
  let r3 := (b3 || e03) || ((b1 || e01) && (b2 || e12) && (b3 || e23))
  let r4 := r2 && (b4 || e24)
  let r5 := r2 && (b5 || e25)
  (if !b1 && r1 then 1 else 0) + (if !b2 && r2 then 1 else 0) + (if !b3 && r3 then 1 else 0) +
    (if !b4 && r4 then 1 else 0) + (if !b5 && r5 then 1 else 0)

private def sixVertexNonAdapCore6 (b1 b2 b3 e01 e03 e12 e32 e21 e23 : Bool) : ℕ :=
  let r2 := ((b1 || e01) && (b2 || e12)) || ((b3 || e03) && (b2 || e32))
  let r1 := (b1 || e01) || ((b3 || e03) && (b2 || e32) && (b1 || e21))
  let r3 := (b3 || e03) || ((b1 || e01) && (b2 || e12) && (b3 || e23))
  (if !b1 && r1 then 1 else 0) + (if !b2 && r2 then 1 else 0) + (if !b3 && r3 then 1 else 0) +
    (if r2 then 1 else 0)

private lemma sixVertex_nonAdap_expectedRevenue_eq (isFree : Fin 6 → Bool) :
    expectedRevenue sixVertexModel sixVertexGraph {0}
        (NonAdaptiveStrategy.toAdaptive
          (twoCouponStrategy (1 / 2) (by norm_num) (by norm_num) isFree)) =
      ((sumBool8 (sixVertexNonAdapRev8 (isFree 1) (isFree 2) (isFree 3) (isFree 4) (isFree 5)) :
        ℕ) : ℝ) / 256 := by
  let σ := twoCouponStrategy (1 / 2) (by norm_num) (by norm_num) isFree
  have hreach : ∀ (ω : Fin 6 × Fin 6 → ℝ),
      let e01 := decide (ω (0, 1) ≤ 1 / 2)
      let e03 := decide (ω (0, 3) ≤ 1 / 2)
      let e12 := decide (ω (1, 2) ≤ 1 / 2)
      let e32 := decide (ω (3, 2) ≤ 1 / 2)
      let e21 := decide (ω (2, 1) ≤ 1 / 2)
      let e23 := decide (ω (2, 3) ≤ 1 / 2)
      let e24 := decide (ω (2, 4) ≤ 1 / 2)
      let e25 := decide (ω (2, 5) ≤ 1 / 2)
      let b1 := isFree 1; let b2 := isFree 2; let b3 := isFree 3
      let b4 := isFree 4; let b5 := isFree 5
      let r2 := ((b1 || e01) && (b2 || e12)) || ((b3 || e03) && (b2 || e32))
      let r1 := (b1 || e01) || ((b3 || e03) && (b2 || e32) && (b1 || e21))
      let r3 := (b3 || e03) || ((b1 || e01) && (b2 || e12) && (b3 || e23))
      let r4 := r2 && (b4 || e24)
      let r5 := r2 && (b5 || e25)
      (LiveReachable sixVertexGraph {0} σ ω 1 ↔ r1 = true) ∧
      (LiveReachable sixVertexGraph {0} σ ω 2 ↔ r2 = true) ∧
      (LiveReachable sixVertexGraph {0} σ ω 3 ↔ r3 = true) ∧
      (LiveReachable sixVertexGraph {0} σ ω 4 ↔ r4 = true) ∧
      (LiveReachable sixVertexGraph {0} σ ω 5 ↔ r5 = true) := by
    intro ω
    have hlive_iff : ∀ u v : Fin 6,
        ((σ v : ℝ) = 1 ∨ ω (u, v) ≤ (σ v : ℝ)) ↔
          (isFree v || decide (ω (u, v) ≤ 1 / 2)) = true := fun u v ↦ by
      dsimp only [σ]
      rw [twoCouponStrategy_val]
      cases isFree v
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or, decide_eq_true_eq]
        exact ⟨fun h ↦ h.resolve_left (by norm_num), Or.inr⟩
      · simp
    have hfwd : ∀ v : Fin 6, LiveReachable sixVertexGraph {0} σ ω v →
        (v = 0) ∨
        (v = 1 ∧ (((isFree 1 || decide (ω (0, 1) ≤ 1 / 2)) ||
            ((isFree 3 || decide (ω (0, 3) ≤ 1 / 2)) &&
              (isFree 2 || decide (ω (3, 2) ≤ 1 / 2)) &&
              (isFree 1 || decide (ω (2, 1) ≤ 1 / 2)))) = true)) ∨
        (v = 2 ∧ ((((isFree 1 || decide (ω (0, 1) ≤ 1 / 2)) &&
              (isFree 2 || decide (ω (1, 2) ≤ 1 / 2))) ||
            ((isFree 3 || decide (ω (0, 3) ≤ 1 / 2)) &&
              (isFree 2 || decide (ω (3, 2) ≤ 1 / 2)))) = true)) ∨
        (v = 3 ∧ (((isFree 3 || decide (ω (0, 3) ≤ 1 / 2)) ||
            ((isFree 1 || decide (ω (0, 1) ≤ 1 / 2)) &&
              (isFree 2 || decide (ω (1, 2) ≤ 1 / 2)) &&
              (isFree 3 || decide (ω (2, 3) ≤ 1 / 2)))) = true)) ∨
        (v = 4 ∧ (((((isFree 1 || decide (ω (0, 1) ≤ 1 / 2)) &&
              (isFree 2 || decide (ω (1, 2) ≤ 1 / 2))) ||
            ((isFree 3 || decide (ω (0, 3) ≤ 1 / 2)) &&
              (isFree 2 || decide (ω (3, 2) ≤ 1 / 2)))) &&
            (isFree 4 || decide (ω (2, 4) ≤ 1 / 2))) = true)) ∨
        (v = 5 ∧ (((((isFree 1 || decide (ω (0, 1) ≤ 1 / 2)) &&
              (isFree 2 || decide (ω (1, 2) ≤ 1 / 2))) ||
            ((isFree 3 || decide (ω (0, 3) ≤ 1 / 2)) &&
              (isFree 2 || decide (ω (3, 2) ≤ 1 / 2)))) &&
            (isFree 5 || decide (ω (2, 5) ≤ 1 / 2))) = true)) := by
      intro v hv
      induction hv with
      | seed hu => exact Or.inl (Finset.mem_singleton.mp hu)
      | @step a b _ hab hlive ih =>
        have hl := (hlive_iff a b).mp hlive
        fin_cases a <;> fin_cases b <;>
          simp_all [sixVertexGraph, Bool.or_eq_true, Bool.and_eq_true] <;> tauto
    have h0 : LiveReachable sixVertexGraph {0} σ ω 0 := .seed (Finset.mem_singleton_self 0)
    have hstep : ∀ u v : Fin 6, LiveReachable sixVertexGraph {0} σ ω u →
        sixVertexGraph.Adj u v → (isFree v || decide (ω (u, v) ≤ 1 / 2)) = true →
        LiveReachable sixVertexGraph {0} σ ω v := fun u v hu huv hl ↦
      .step hu huv ((hlive_iff u v).mpr hl)
    have hr2_bwd : (((isFree 1 || decide (ω (0, 1) ≤ 1 / 2)) &&
          (isFree 2 || decide (ω (1, 2) ≤ 1 / 2))) ||
        ((isFree 3 || decide (ω (0, 3) ≤ 1 / 2)) &&
          (isFree 2 || decide (ω (3, 2) ≤ 1 / 2)))) = true →
        LiveReachable sixVertexGraph {0} σ ω 2 := by
      simp only [Bool.or_eq_true, Bool.and_eq_true]
      rintro (⟨h1, h2⟩ | ⟨h3, h2⟩)
      · exact hstep 1 2 (hstep 0 1 h0 (by decide) (by simpa using h1)) (by decide)
          (by simpa using h2)
      · exact hstep 3 2 (hstep 0 3 h0 (by decide) (by simpa using h3)) (by decide)
          (by simpa using h2)
    refine ⟨⟨fun h ↦ by
        rcases hfwd 1 h with h' | ⟨_, h'⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;>
        first | exact h' | exact absurd h' (by decide), ?_⟩,
      ⟨fun h ↦ by rcases hfwd 2 h with h' | ⟨h', _⟩ | ⟨_, h'⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;>
        first | exact h' | exact absurd h' (by decide), hr2_bwd⟩,
      ⟨fun h ↦ by rcases hfwd 3 h with h' | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, h'⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;>
        first | exact h' | exact absurd h' (by decide), ?_⟩,
      ⟨fun h ↦ by rcases hfwd 4 h with h' | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, h'⟩ | ⟨h', _⟩ <;>
        first | exact h' | exact absurd h' (by decide), ?_⟩,
      ⟨fun h ↦ by rcases hfwd 5 h with h' | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, h'⟩ <;>
        first | exact h' | exact absurd h' (by decide), ?_⟩⟩
    · simp only [Bool.or_eq_true, Bool.and_eq_true]
      rintro (h1 | ⟨⟨h3, h2⟩, h21⟩)
      · exact hstep 0 1 h0 (by decide) (by simpa using h1)
      · exact hstep 2 1 (hstep 3 2 (hstep 0 3 h0 (by decide) (by simpa using h3)) (by decide)
          (by simpa using h2)) (by decide) (by simpa using h21)
    · simp only [Bool.or_eq_true, Bool.and_eq_true]
      rintro (h3 | ⟨⟨h1, h2⟩, h23⟩)
      · exact hstep 0 3 h0 (by decide) (by simpa using h3)
      · exact hstep 2 3 (hstep 1 2 (hstep 0 1 h0 (by decide) (by simpa using h1)) (by decide)
          (by simpa using h2)) (by decide) (by simpa using h23)
    · simp only [Bool.and_eq_true]
      rintro ⟨h2, h24⟩
      exact hstep 2 4 (hr2_bwd h2) (by decide) h24
    · simp only [Bool.and_eq_true]
      rintro ⟨h2, h25⟩
      exact hstep 2 5 (hr2_bwd h2) (by decide) h25
  -- Relate `expectedRevenue` to the integral of `sixVertexNonAdapRev8`.
  have hrev_int : expectedRevenue sixVertexModel sixVertexGraph {0}
        (NonAdaptiveStrategy.toAdaptive σ) =
      ∫ ω, ((sixVertexNonAdapRev8 (isFree 1) (isFree 2) (isFree 3) (isFree 4) (isFree 5)
        (decide ((0, 1) ∈ sixVertexRelevantEdges.filter fun e ↦ ω e ≤ 1 / 2))
        (decide ((0, 3) ∈ sixVertexRelevantEdges.filter fun e ↦ ω e ≤ 1 / 2))
        (decide ((1, 2) ∈ sixVertexRelevantEdges.filter fun e ↦ ω e ≤ 1 / 2))
        (decide ((3, 2) ∈ sixVertexRelevantEdges.filter fun e ↦ ω e ≤ 1 / 2))
        (decide ((2, 1) ∈ sixVertexRelevantEdges.filter fun e ↦ ω e ≤ 1 / 2))
        (decide ((2, 3) ∈ sixVertexRelevantEdges.filter fun e ↦ ω e ≤ 1 / 2))
        (decide ((2, 4) ∈ sixVertexRelevantEdges.filter fun e ↦ ω e ≤ 1 / 2))
        (decide ((2, 5) ∈ sixVertexRelevantEdges.filter fun e ↦ ω e ≤ 1 / 2)) : ℕ) : ℝ)
        ∂thresholdMeasure (Fin 6 × Fin 6) := by
    rw [expectedRevenue_eq_integral]
    congr 1; ext ω
    classical
    have hprice : ∀ v : Fin 6, sixVertexModel.price (σ v) = if isFree v then 0 else 1 := fun v ↦
      twoCouponStrategy_price.{0} (1 / 2) (by norm_num) (by norm_num) isFree v
    have hfin_rev : ∀ v : Fin 6, v ≠ 0 →
        vertexRevenue sixVertexModel sixVertexGraph {0} (NonAdaptiveStrategy.toAdaptive σ) ω v =
          if LiveReachable sixVertexGraph {0} σ ω v then
            (if isFree v = true then (0 : ℝ) else 1) else 0 := by
      intro v hv0
      have hvnot : v ∉ ({0} : Finset (Fin 6)) := by simpa using hv0
      rw [vertexRevenue_eq_of_nonAdaptive sixVertexModel sixVertexGraph {0} σ ω v hvnot, hprice v]
      have hiff : v ∈ finalActive sixVertexModel sixVertexGraph {0}
            (NonAdaptiveStrategy.toAdaptive σ) ω ↔ LiveReachable sixVertexGraph {0} σ ω v :=
        mem_finalActive_icm_iff_liveReachable _ _ _ _ _ _
      by_cases h : LiveReachable sixVertexGraph {0} σ ω v
      · simp [h, hiff.mpr h]
      · simp [h, mt hiff.mp h]
    have hmem_filt : ∀ e ∈ sixVertexRelevantEdges,
        decide (e ∈ sixVertexRelevantEdges.filter fun e' ↦ ω e' ≤ 1 / 2) =
          decide (ω e ≤ 1 / 2) := fun e he ↦ by
      simp [Finset.mem_filter, he]
    have h0r : vertexRevenue sixVertexModel sixVertexGraph {0}
        (NonAdaptiveStrategy.toAdaptive σ) ω 0 = 0 :=
      vertexRevenue_eq_zero_of_mem_seed _ _ _ _ _ (Finset.mem_singleton_self 0)
    have hite : ∀ b r : Bool,
        (if r = true then (if b = true then (0 : ℝ) else 1) else 0) =
          ((if (!b && r) = true then (1 : ℕ) else 0 : ℕ) : ℝ) := fun b r ↦ by
      cases b <;> cases r <;> simp
    obtain ⟨hr1, hr2, hr3, hr4, hr5⟩ := hreach ω
    rw [totalRevenue_eq_sum]
    rw [Fin.sum_univ_six, h0r, zero_add,
      hfin_rev 1 (by decide), hfin_rev 2 (by decide), hfin_rev 3 (by decide),
      hfin_rev 4 (by decide), hfin_rev 5 (by decide)]
    simp only [hr1, hr2, hr3, hr4, hr5,
      hmem_filt (0, 1) (by decide), hmem_filt (0, 3) (by decide), hmem_filt (1, 2) (by decide),
      hmem_filt (3, 2) (by decide), hmem_filt (2, 1) (by decide), hmem_filt (2, 3) (by decide),
      hmem_filt (2, 4) (by decide), hmem_filt (2, 5) (by decide)]
    dsimp only [sixVertexNonAdapRev8]
    rw [hite, hite, hite, hite, hite]
    push_cast
    ring
  rw [hrev_int, integral_thresholdMeasure_of_filter_le (p := 1 / 2) (by norm_num) (by norm_num)
    sixVertexRelevantEdges
    (fun A ↦ ((sixVertexNonAdapRev8 (isFree 1) (isFree 2) (isFree 3) (isFree 4) (isFree 5)
      (decide ((0, 1) ∈ A)) (decide ((0, 3) ∈ A)) (decide ((1, 2) ∈ A)) (decide ((3, 2) ∈ A))
      (decide ((2, 1) ∈ A)) (decide ((2, 3) ∈ A)) (decide ((2, 4) ∈ A)) (decide ((2, 5) ∈ A)) :
      ℕ) : ℝ))]
  have hcard8 : sixVertexRelevantEdges.card = 8 := by decide
  have hwt : ∀ A ∈ sixVertexRelevantEdges.powerset,
      (1 / 2 : ℝ) ^ A.card * (1 - 1 / 2) ^ (sixVertexRelevantEdges.card - A.card) =
        (1 / 256 : ℝ) := fun A hA ↦ by
    have hle : A.card ≤ 8 := hcard8 ▸ Finset.card_le_card (Finset.mem_powerset.mp hA)
    rw [hcard8, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← pow_add, Nat.add_sub_of_le hle]
    norm_num
  calc ∑ A ∈ sixVertexRelevantEdges.powerset,
          (1 / 2 : ℝ) ^ A.card * (1 - 1 / 2) ^ (sixVertexRelevantEdges.card - A.card) *
            ((sixVertexNonAdapRev8 (isFree 1) (isFree 2) (isFree 3) (isFree 4) (isFree 5)
              (decide ((0, 1) ∈ A)) (decide ((0, 3) ∈ A)) (decide ((1, 2) ∈ A))
              (decide ((3, 2) ∈ A)) (decide ((2, 1) ∈ A)) (decide ((2, 3) ∈ A))
              (decide ((2, 4) ∈ A)) (decide ((2, 5) ∈ A)) : ℕ) : ℝ)
      = (1 / 256 : ℝ) * ∑ A ∈ sixVertexRelevantEdges.powerset,
          ((sixVertexNonAdapRev8 (isFree 1) (isFree 2) (isFree 3) (isFree 4) (isFree 5)
            (decide ((0, 1) ∈ A)) (decide ((0, 3) ∈ A)) (decide ((1, 2) ∈ A))
            (decide ((3, 2) ∈ A)) (decide ((2, 1) ∈ A)) (decide ((2, 3) ∈ A))
            (decide ((2, 4) ∈ A)) (decide ((2, 5) ∈ A)) : ℕ) : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun A hA ↦ by rw [hwt A hA]
    _ = ((sumBool8 (sixVertexNonAdapRev8 (isFree 1) (isFree 2) (isFree 3) (isFree 4) (isFree 5)) :
          ℕ) : ℝ) / 256 := by
        rw [← Nat.cast_sum, sum_powerset_sixVertexRelevantEdges]; ring

/-- Every non-adaptive strategy on `sixVertexGraph` earns expected revenue at most `2`, and the
always-full-price strategy achieves exactly `2` (`main.tex:804-812`). -/
theorem sixVertex_optNonAdaptiveRevenue_eq :
    optNonAdaptiveRevenue sixVertexModel sixVertexGraph {0} = 2 := by
  have hle : optNonAdaptiveRevenue sixVertexModel sixVertexGraph {0} ≤ 2 := by
    refine optNonAdaptiveRevenue_twoCoupon_le_of_forall_bool sixVertexGraph {0}
      (1 / 2) (by norm_num) (by norm_num) fun isFree ↦ ?_
    rw [sixVertex_nonAdap_expectedRevenue_eq isFree]
    have hdom : ∀ b1 b2 b3 b4 b5 e01 e03 e12 e32 e21 e23 e24 e25 : Bool,
        sixVertexNonAdapRev8 b1 b2 b3 b4 b5 e01 e03 e12 e32 e21 e23 e24 e25 ≤
          sixVertexNonAdapRev8 b1 b2 b3 false false e01 e03 e12 e32 e21 e23 e24 e25 := by
      intro b1 b2 b3 b4 b5 e01 e03 e12 e32 e21 e23 e24 e25
      dsimp only [sixVertexNonAdapRev8]
      cases b4 <;> cases b5 <;>
        simp only [Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and,
          Bool.false_eq_true, ↓reduceIte, add_zero] <;>
        omega
    have hsum_le : ∀ b1 b2 b3 b4 b5 : Bool,
        sumBool8 (sixVertexNonAdapRev8 b1 b2 b3 b4 b5) ≤
          sumBool8 (sixVertexNonAdapRev8 b1 b2 b3 false false) := by
      intro b1 b2 b3 b4 b5
      have h2 : ∀ (f g : Bool → Bool → ℕ), (∀ a b, f a b ≤ g a b) → sumBool2 f ≤ sumBool2 g := by
        intro f g h
        unfold sumBool2
        exact add_le_add (add_le_add (h _ _) (h _ _)) (add_le_add (h _ _) (h _ _))
      unfold sumBool8 sumBool6
      exact h2 _ _ fun _ _ ↦ h2 _ _ fun _ _ ↦ h2 _ _ fun _ _ ↦ h2 _ _ fun _ _ ↦
        hdom ..
    have hcore_eq : ∀ b1 b2 b3 : Bool,
        sumBool8 (sixVertexNonAdapRev8 b1 b2 b3 false false) =
          4 * sumBool6 (sixVertexNonAdapCore6 b1 b2 b3) := by
      intro b1 b2 b3
      have h2eq : ∀ e01 e03 e12 e32 e21 e23 : Bool,
          sumBool2 (sixVertexNonAdapRev8 b1 b2 b3 false false e01 e03 e12 e32 e21 e23) =
            4 * sixVertexNonAdapCore6 b1 b2 b3 e01 e03 e12 e32 e21 e23 := fun _ _ _ _ _ _ ↦ by
        simp only [sumBool2, sixVertexNonAdapRev8, sixVertexNonAdapCore6]
        cases ((b1 || _) && (b2 || _)) || ((b3 || _) && (b2 || _)) <;> simp <;> omega
      have h2mul : ∀ (f g : Bool → Bool → ℕ), (∀ a b, f a b = 4 * g a b) →
          sumBool2 f = 4 * sumBool2 g := fun f g h ↦ by
        unfold sumBool2; rw [h, h, h, h]; ring
      unfold sumBool8 sumBool6
      exact h2mul _ _ fun _ _ ↦ h2mul _ _ fun _ _ ↦ h2mul _ _ fun _ _ ↦ h2eq ..
    have hbound : ∀ b1 b2 b3 : Bool, sumBool6 (sixVertexNonAdapCore6 b1 b2 b3) ≤ 128 := by decide
    have hle512 : sumBool8 (sixVertexNonAdapRev8 (isFree 1) (isFree 2) (isFree 3) (isFree 4)
        (isFree 5)) ≤ 512 := by
      have h1 := hsum_le (isFree 1) (isFree 2) (isFree 3) (isFree 4) (isFree 5)
      rw [hcore_eq] at h1
      have h2 := hbound (isFree 1) (isFree 2) (isFree 3)
      omega
    have hle512R : ((sumBool8 (sixVertexNonAdapRev8 (isFree 1) (isFree 2) (isFree 3) (isFree 4)
        (isFree 5)) : ℕ) : ℝ) ≤ 512 := Nat.cast_le.mpr hle512
    linarith
  have hge : (2 : ℝ) ≤ optNonAdaptiveRevenue sixVertexModel sixVertexGraph {0} := by
    have hrev : expectedRevenue sixVertexModel sixVertexGraph {0}
        (NonAdaptiveStrategy.toAdaptive
          (twoCouponStrategy (1 / 2) (by norm_num) (by norm_num) (fun _ ↦ false))) = 2 := by
      rw [sixVertex_nonAdap_expectedRevenue_eq (fun _ ↦ false)]
      have h512 : sumBool8 (sixVertexNonAdapRev8 false false false false false) = 512 := by decide
      rw [h512]; norm_num
    rw [← hrev]
    exact expectedRevenue_le_optNonAdaptiveRevenue sixVertexModel sixVertexGraph {0} _
  exact le_antisymm hle hge

/-- **Adaptivity-gap lower bound** (`main.tex:804-812`): on `sixVertexGraph` with two-coupon `ICM`
(`p = 1/2`) and seed `{0}`, optimal adaptive revenue (`17/8 = 2.125`) beats optimal non-adaptive
revenue (`2`) by a factor of at least `17/16 = 1.0625`. -/
theorem adaptivityGap_six_vertex_example :
    (17 / 16 : ℝ) * optNonAdaptiveRevenue sixVertexModel sixVertexGraph {0} ≤
      optAdaptiveRevenue sixVertexModel sixVertexGraph {0} := by
  rw [sixVertex_optNonAdaptiveRevenue_eq]
  have hle := expectedRevenue_le_optAdaptiveRevenue sixVertexModel sixVertexGraph {0}
    sixVertexAdaptiveStrategy
  rw [sixVertexAdaptive_expectedRevenue] at hle
  linarith


end Papers.arxiv_0902_3485
