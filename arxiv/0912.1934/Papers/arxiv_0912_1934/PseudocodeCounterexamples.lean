module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Dütting, Monika Henzinger, Ingmar
   Weber, "Sponsored Search, Market Equilibria, and the Hungarian Method", arXiv:0912.1934,
   https://arxiv.org/abs/0912.1934. Original paper copyright (c) 2009 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0912_1934.ModifiedHM

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Counterexamples to the Literal Pseudocode `δ_out` Formula (`main.tex:211`)

This module proves two public counterexamples under standard Lean axioms documenting two distinct
omissions in the literal pseudocode definition of `δ_out` at `main.tex:211`:

1. **Missing feasibility guard `p_j < m_{i,j}`**: on `negDeltaMarket` (`3` bidders, `3` items,
   zero reserves), starting from `(∅, 0)`, the Modified HM reaches a strictly overdemanded state
   `(μ, p)` at which the unguarded `deltaLiteral p T` is strictly negative (`≤ -75 < 0`).
2. **Indexing `j ∉ F_p(i)` instead of `j ∉ F_p(T)`**: on the parametric zero-reserve,
   infinite-max-price family `stallMarket M` (`3` bidders, `3` items), `HMInnerSteps DeltaMode.pair`
   performs `2 * M + 1` consecutive non-special price updates from a reachable state `(μ, 0)` while
   leaving `μ`, `altTreeBidders`, `altTreeItems`, and `firstChoiceImage` strictly unchanged,
   refuting the growth claim at `main.tex:253` under literal `j ∉ F_p(i)`.

## Main definitions

- `negDeltaMarket`: `3`-bidder, `3`-item market exhibiting `deltaLiteral < 0` on a reachable
  state from `(∅, 0)`.
- `stallMarket`: parametric `3`-bidder, `3`-item zero-reserve market exhibiting arbitrarily long
  non-special inner-loop stalling under `DeltaMode.pair`.

## Main results

- `deltaOutLiteral_neg_counterexample`: literal `deltaLiteral < 0` at a reachable state.
- `deltaOutPair_stall_counterexample`: arbitrarily long non-special inner-loop stall under
  `DeltaMode.pair` on a zero-reserve, infinite-max-price market.
-/

namespace Papers.arxiv_0912_1934

open Market

public section

private lemma fin3_cases : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by
  decide

/-! ### Part 1: Literal `δ_out` missing `p_j < m_{i,j}` (`main.tex:211`) -/

/-- Three-bidder, three-item market witnessing that omitting `p_j < m_{i,j}` in `δ_out`
(`main.tex:211`) yields a strictly negative step size at a reachable state from `(∅, 0)`. -/
def negDeltaMarket : Market (Fin 3) (Fin 3) where
  dummy := 0
  val i j :=
    match i.val, j.val with
    | 0, 1 => 100
    | 0, 2 => 10
    | 1, 1 => 20
    | 2, 2 => 100
    | _, _ => 0
  reserve _ _ := 0
  maxPrice i j :=
    match i.val, j.val with
    | 0, 1 => (15 : ℝ)
    | _, _ => ⊤
  val_dummy i := by rcases fin3_cases i with rfl | rfl | rfl <;> rfl
  reserve_dummy _ := rfl
  maxPrice_dummy i := by rcases fin3_cases i with rfl | rfl | rfl <;> rfl

/-- **Pseudocode Discrepancy 1 (`main.tex:211`)**: omitting the feasibility guard `p_j < m_{i,j}`
in `δ_out` makes `deltaLiteral p T < 0` on a reachable strictly overdemanded state of the
Modified HM starting from `(∅, 0)` (with `T = altTreeBidders p μ 0` and `0` unmatched). -/
theorem deltaOutLiteral_neg_counterexample :
    ∃ (μ : Fin 3 → Option (Fin 3)) (p : Fin 3 → ℝ) (o s : ℕ),
      negDeltaMarket.HMTrace DeltaMode.sharp (fun _ ↦ none) (fun _ ↦ 0) μ p o s ∧
      μ 0 = none ∧
      negDeltaMarket.dummy ∉ negDeltaMarket.altTreeItems p μ 0 ∧
      (∀ j ∈ negDeltaMarket.altTreeItems p μ 0, ∃ i', μ i' = some j) ∧
      negDeltaMarket.deltaLiteral p (negDeltaMarket.altTreeBidders p μ 0) < (0 : WithTop ℝ) := by
  classical
  let p0 : Fin 3 → ℝ := fun _ ↦ 0
  let p1 : Fin 3 → ℝ := fun j ↦ if j = 1 then 15 else 0
  let μ0 : Fin 3 → Option (Fin 3) := fun _ ↦ none
  let μ1 : Fin 3 → Option (Fin 3) := fun i ↦ if i = 0 then some 1 else none
  let μ2 : Fin 3 → Option (Fin 3) := fun i ↦
    if i = 0 then some 1 else if i = 2 then some 2 else none
  let μ2f : Fin 3 → Option (Fin 3) := fun i ↦ if i = 2 then some 2 else none
  let μ3 : Fin 3 → Option (Fin 3) := fun i ↦
    if i = 1 then some 1 else if i = 2 then some 2 else none
  have hv00 : negDeltaMarket.val 0 0 = 0 := rfl
  have hv01 : negDeltaMarket.val 0 1 = 100 := rfl
  have hv02 : negDeltaMarket.val 0 2 = 10 := rfl
  have hv10 : negDeltaMarket.val 1 0 = 0 := rfl
  have hv11 : negDeltaMarket.val 1 1 = 20 := rfl
  have hv12 : negDeltaMarket.val 1 2 = 0 := rfl
  have hv20 : negDeltaMarket.val 2 0 = 0 := rfl
  have hv21 : negDeltaMarket.val 2 1 = 0 := rfl
  have hv22 : negDeltaMarket.val 2 2 = 100 := rfl
  have hm00 : negDeltaMarket.maxPrice 0 0 = ⊤ := rfl
  have hm01 : negDeltaMarket.maxPrice 0 1 = (15 : ℝ) := rfl
  have hm02 : negDeltaMarket.maxPrice 0 2 = ⊤ := rfl
  have hm10 : negDeltaMarket.maxPrice 1 0 = ⊤ := rfl
  have hm11 : negDeltaMarket.maxPrice 1 1 = ⊤ := rfl
  have hm12 : negDeltaMarket.maxPrice 1 2 = ⊤ := rfl
  have hm20 : negDeltaMarket.maxPrice 2 0 = ⊤ := rfl
  have hm21 : negDeltaMarket.maxPrice 2 1 = ⊤ := rfl
  have hm22 : negDeltaMarket.maxPrice 2 2 = ⊤ := rfl
  have hr_zero : ∀ i j, negDeltaMarket.reserve i j = 0 := fun _ _ ↦ rfl
  have hdummy0 : negDeltaMarket.dummy = 0 := rfl
  have hp0d : p0 negDeltaMarket.dummy = 0 := rfl
  have hp1d : p1 negDeltaMarket.dummy = 0 := by simp [p1, hdummy0]
  -- Helper: first choices at p0 = 0
  have hffc0_01 : negDeltaMarket.FeasibleFirstChoice p0 0 1 := by
    rw [negDeltaMarket.feasibleFirstChoice_iff, negDeltaMarket.firstChoice_iff]
    refine ⟨fun j ↦ ?_, by norm_num [p0, hr_zero]⟩
    rcases fin3_cases j with rfl | rfl | rfl
    · rw [negDeltaMarket.itemUtility_of_lt (j := 0) (by rw [hm00]; exact WithTop.coe_lt_top _),
        negDeltaMarket.itemUtility_of_lt (j := 1) (by rw [hm01]; norm_num [p0])]
      exact WithBot.coe_le_coe.mpr (by norm_num [p0, hv00, hv01])
    · exact le_rfl
    · rw [negDeltaMarket.itemUtility_of_lt (j := 2) (by rw [hm02]; exact WithTop.coe_lt_top _),
        negDeltaMarket.itemUtility_of_lt (j := 1) (by rw [hm01]; norm_num [p0])]
      exact WithBot.coe_le_coe.mpr (by norm_num [p0, hv02, hv01])
  have hffc0_22 : negDeltaMarket.FeasibleFirstChoice p0 2 2 := by
    rw [negDeltaMarket.feasibleFirstChoice_iff, negDeltaMarket.firstChoice_iff]
    refine ⟨fun j ↦ ?_, by norm_num [p0, hr_zero]⟩
    rcases fin3_cases j with rfl | rfl | rfl
    · rw [negDeltaMarket.itemUtility_of_lt (j := 0) (by rw [hm20]; exact WithTop.coe_lt_top _),
        negDeltaMarket.itemUtility_of_lt (j := 2) (by rw [hm22]; exact WithTop.coe_lt_top _)]
      exact WithBot.coe_le_coe.mpr (by norm_num [p0, hv20, hv22])
    · rw [negDeltaMarket.itemUtility_of_lt (j := 1) (by rw [hm21]; exact WithTop.coe_lt_top _),
        negDeltaMarket.itemUtility_of_lt (j := 2) (by rw [hm22]; exact WithTop.coe_lt_top _)]
      exact WithBot.coe_le_coe.mpr (by norm_num [p0, hv21, hv22])
    · exact le_rfl
  have hffc0_11 : negDeltaMarket.FeasibleFirstChoice p0 1 1 := by
    rw [negDeltaMarket.feasibleFirstChoice_iff, negDeltaMarket.firstChoice_iff]
    refine ⟨fun j ↦ ?_, by norm_num [p0, hr_zero]⟩
    rcases fin3_cases j with rfl | rfl | rfl
    · rw [negDeltaMarket.itemUtility_of_lt (j := 0) (by rw [hm10]; exact WithTop.coe_lt_top _),
        negDeltaMarket.itemUtility_of_lt (j := 1) (by rw [hm11]; exact WithTop.coe_lt_top _)]
      exact WithBot.coe_le_coe.mpr (by norm_num [p0, hv10, hv11])
    · exact le_rfl
    · rw [negDeltaMarket.itemUtility_of_lt (j := 2) (by rw [hm12]; exact WithTop.coe_lt_top _),
        negDeltaMarket.itemUtility_of_lt (j := 1) (by rw [hm11]; exact WithTop.coe_lt_top _)]
      exact WithBot.coe_le_coe.mpr (by norm_num [p0, hv12, hv11])
  have hfc0_0 : ∀ j, negDeltaMarket.FirstChoice p0 0 j ↔ j = 1 := by
    intro j
    constructor
    · intro hfc
      have hle := ((negDeltaMarket.firstChoice_iff).mp hfc) 1
      rcases fin3_cases j with rfl | rfl | rfl
      · rw [negDeltaMarket.itemUtility_of_lt (j := 1) (by rw [hm01]; norm_num [p0]),
          negDeltaMarket.itemUtility_of_lt (j := 0) (by rw [hm00]; exact WithTop.coe_lt_top _),
          WithBot.coe_le_coe] at hle
        norm_num [p0, hv00, hv01] at hle
      · rfl
      · rw [negDeltaMarket.itemUtility_of_lt (j := 1) (by rw [hm01]; norm_num [p0]),
          negDeltaMarket.itemUtility_of_lt (j := 2) (by rw [hm02]; exact WithTop.coe_lt_top _),
          WithBot.coe_le_coe] at hle
        norm_num [p0, hv02, hv01] at hle
    · rintro rfl; exact ((negDeltaMarket.feasibleFirstChoice_iff).mp hffc0_01).1
  have hfc0_1 : ∀ j, negDeltaMarket.FirstChoice p0 1 j ↔ j = 1 := by
    intro j
    constructor
    · intro hfc
      have hle := ((negDeltaMarket.firstChoice_iff).mp hfc) 1
      rcases fin3_cases j with rfl | rfl | rfl
      · rw [negDeltaMarket.itemUtility_of_lt (j := 1) (by rw [hm11]; exact WithTop.coe_lt_top _),
          negDeltaMarket.itemUtility_of_lt (j := 0) (by rw [hm10]; exact WithTop.coe_lt_top _),
          WithBot.coe_le_coe] at hle
        norm_num [p0, hv10, hv11] at hle
      · rfl
      · rw [negDeltaMarket.itemUtility_of_lt (j := 1) (by rw [hm11]; exact WithTop.coe_lt_top _),
          negDeltaMarket.itemUtility_of_lt (j := 2) (by rw [hm12]; exact WithTop.coe_lt_top _),
          WithBot.coe_le_coe] at hle
        norm_num [p0, hv12, hv11] at hle
    · rintro rfl; exact ((negDeltaMarket.feasibleFirstChoice_iff).mp hffc0_11).1
  -- Outer step 1: match 0 -> 1
  have hstep1 : negDeltaMarket.HMOuterStep DeltaMode.sharp μ0 p0 μ1 p0 0 := by
    rw [negDeltaMarket.hmOuterStep_iff]
    refine ⟨0, μ0, rfl, HMInnerSteps.refl _ _, Or.inr ⟨1, ?_, fun _ ↦ by simp [μ0]⟩, ?_⟩
    · exact (negDeltaMarket.mem_altTreeItems).mpr
        ⟨0, negDeltaMarket.root_mem_altTreeBidders p0 μ0 0, hffc0_01⟩
    · exact IsAltAugment.direct rfl hffc0_01 (Or.inr fun _ ↦ by simp [μ0])
        (by simp [μ1]) (fun k hk ↦ by simp [μ1, μ0, hk])
  -- Outer step 2: match 2 -> 2
  have hstep2 : negDeltaMarket.HMOuterStep DeltaMode.sharp μ1 p0 μ2 p0 0 := by
    rw [negDeltaMarket.hmOuterStep_iff]
    refine ⟨2, μ1, by simp [μ1], HMInnerSteps.refl _ _, Or.inr ⟨2, ?_, ?_⟩, ?_⟩
    · exact (negDeltaMarket.mem_altTreeItems).mpr
        ⟨2, negDeltaMarket.root_mem_altTreeBidders p0 μ1 2, hffc0_22⟩
    · intro i'; rcases fin3_cases i' with rfl | rfl | rfl <;> simp [μ1]
    · exact IsAltAugment.direct (by simp [μ1]) hffc0_22
        (Or.inr fun i' ↦ by rcases fin3_cases i' with rfl | rfl | rfl <;> simp [μ1])
        (by simp [μ2])
        (fun k hk ↦ by rcases fin3_cases k with rfl | rfl | rfl <;> simp_all [μ1, μ2])
  -- Compute T, S, F_p0(T) at (μ2, p0) rooted at r = 1
  have hT_p0 : negDeltaMarket.altTreeBidders p0 μ2 1 = ({0, 1} : Finset (Fin 3)) := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hi
      obtain ⟨d, hreach⟩ := (negDeltaMarket.mem_altTreeBidders).mp hi
      have hno2 : ∀ d' i', negDeltaMarket.AltReachBidder p0 μ2 1 i' d' → i' ≠ 2 := by
        intro d'
        induction d' with
        | zero => intro i' hr'; cases hr'; decide
        | succ d'' ih =>
          intro i' hr'
          cases hr' with
          | @step ip _ jj _ hrp hffcp _ hμp =>
            intro h2; subst h2
            have hjj : jj = 2 := Option.some.inj (by simpa [μ2] using hμp.symm)
            subst hjj
            have hip2 := ih ip hrp
            rcases fin3_cases ip with rfl | rfl | rfl
            · have := (hfc0_0 2).mp ((negDeltaMarket.feasibleFirstChoice_iff).mp hffcp).1
              norm_num at this
            · have := (hfc0_1 2).mp ((negDeltaMarket.feasibleFirstChoice_iff).mp hffcp).1
              norm_num at this
            · exact hip2 rfl
      have hi2 := hno2 d i hreach
      rcases fin3_cases i with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hi2
    · rintro (rfl | rfl)
      · exact negDeltaMarket.mem_altTreeBidders_of_matched_item
          ((negDeltaMarket.mem_altTreeItems).mpr
            ⟨1, negDeltaMarket.root_mem_altTreeBidders p0 μ2 1, hffc0_11⟩)
          (by rw [hdummy0]; decide) (by simp [μ2])
      · exact negDeltaMarket.root_mem_altTreeBidders p0 μ2 1
  have hS_p0 : negDeltaMarket.altTreeItems p0 μ2 1 = ({1} : Finset (Fin 3)) := by
    ext j
    simp only [Finset.mem_singleton, negDeltaMarket.mem_altTreeItems, hT_p0,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl | rfl, hffc⟩
      · exact (hfc0_0 j).mp ((negDeltaMarket.feasibleFirstChoice_iff).mp hffc).1
      · exact (hfc0_1 j).mp ((negDeltaMarket.feasibleFirstChoice_iff).mp hffc).1
    · rintro rfl; exact ⟨1, Or.inr rfl, hffc0_11⟩
  have hF_p0 : negDeltaMarket.firstChoiceImage p0 ({0, 1} : Finset (Fin 3)) =
      ({1} : Finset (Fin 3)) := by
    ext j
    simp only [Finset.mem_singleton, negDeltaMarket.mem_firstChoiceImage,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl | rfl, hfc⟩
      · exact (hfc0_0 j).mp hfc
      · exact (hfc0_1 j).mp hfc
    · rintro rfl; exact ⟨1, Or.inr rfl, ((negDeltaMarket.feasibleFirstChoice_iff).mp hffc0_11).1⟩
  -- Compute deltaReal p0 {0, 1} = 15
  have hmaxU_p0_0 : negDeltaMarket.maxUtilityReal p0 0 = 100 := by
    have h1 := (((negDeltaMarket.feasibleFirstChoice_iff).mp hffc0_01).1).maxUtilityReal_eq hp0d
    rw [hv01] at h1; simpa [p0] using h1
  have hmaxU_p0_1 : negDeltaMarket.maxUtilityReal p0 1 = 20 := by
    have h1 := (((negDeltaMarket.feasibleFirstChoice_iff).mp hffc0_11).1).maxUtilityReal_eq hp0d
    rw [hv11] at h1; simpa [p0] using h1
  have hdelta_p0 : negDeltaMarket.delta p0 ({0, 1} : Finset (Fin 3)) = (15 : ℝ) := by
    apply le_antisymm
    · calc negDeltaMarket.delta p0 ({0, 1} : Finset (Fin 3))
          ≤ negDeltaMarket.deltaMax p0 ({0, 1} : Finset (Fin 3)) :=
            negDeltaMarket.delta_le_deltaMax _ _
        _ ≤ match negDeltaMarket.maxPrice 0 1 with
              | ⊤ => (⊤ : WithTop ℝ)
              | (m : ℝ) => ((m - p0 1 : ℝ) : WithTop ℝ) :=
            negDeltaMarket.deltaMax_le p0 (Finset.mem_insert_self 0 {1})
              ((negDeltaMarket.feasibleFirstChoice_iff).mp hffc0_01).1
        _ = (15 : ℝ) := by rw [hm01]; simp [p0]
    · rw [negDeltaMarket.le_delta_iff]
      refine ⟨?_, ?_, ?_⟩
      · refine negDeltaMarket.le_deltaOut p0 fun i hi j hj _ ↦ ?_
        apply WithTop.coe_le_coe.mpr
        rw [hF_p0, Finset.mem_singleton] at hj
        rcases Finset.mem_insert.mp hi with rfl | hi1
        · rcases fin3_cases j with rfl | rfl | rfl
          · norm_num [hmaxU_p0_0, hv00, p0]
          · exact absurd rfl hj
          · norm_num [hmaxU_p0_0, hv02, p0]
        · rw [Finset.mem_singleton.mp hi1]
          rcases fin3_cases j with rfl | rfl | rfl
          · norm_num [hmaxU_p0_1, hv10, p0]
          · exact absurd rfl hj
          · norm_num [hmaxU_p0_1, hv12, p0]
      · refine negDeltaMarket.le_deltaRes p0 fun i _ j hfc hnf ↦ ?_
        exfalso
        exact hnf ((negDeltaMarket.feasibleFirstChoice_iff).mpr ⟨hfc, by simp [hr_zero, p0]⟩)
      · refine negDeltaMarket.le_deltaMax p0 fun i hi j hfc ↦ ?_
        rcases Finset.mem_insert.mp hi with rfl | hi1
        · have hj1 : j = 1 := (hfc0_0 j).mp hfc
          subst hj1; rw [hm01]; norm_num [p0]
        · rw [Finset.mem_singleton.mp hi1] at hfc ⊢
          have hj1 : j = 1 := (hfc0_1 j).mp hfc
          subst hj1; rw [hm11]; simp
  have hdeltaReal_p0 : negDeltaMarket.deltaReal p0 ({0, 1} : Finset (Fin 3)) = 15 := by
    have hcoe := negDeltaMarket.coe_deltaReal (p := p0) (T := ({0, 1} : Finset (Fin 3)))
      hp0d (Finset.insert_nonempty 0 {1}) (by rw [hF_p0, hdummy0]; decide)
    rw [hdelta_p0] at hcoe
    exact WithTop.coe_injective hcoe
  -- First choices at p1 = (0, 15, 0)
  have hffc1_11 : negDeltaMarket.FeasibleFirstChoice p1 1 1 := by
    rw [negDeltaMarket.feasibleFirstChoice_iff, negDeltaMarket.firstChoice_iff]
    refine ⟨fun j ↦ ?_, by norm_num [p1, hr_zero]⟩
    rcases fin3_cases j with rfl | rfl | rfl
    · rw [negDeltaMarket.itemUtility_of_lt (j := 0) (by rw [hm10]; exact WithTop.coe_lt_top _),
        negDeltaMarket.itemUtility_of_lt (j := 1) (by rw [hm11]; exact WithTop.coe_lt_top _)]
      exact WithBot.coe_le_coe.mpr (by norm_num [p1, hv10, hv11])
    · exact le_rfl
    · rw [negDeltaMarket.itemUtility_of_lt (j := 2) (by rw [hm12]; exact WithTop.coe_lt_top _),
        negDeltaMarket.itemUtility_of_lt (j := 1) (by rw [hm11]; exact WithTop.coe_lt_top _)]
      exact WithBot.coe_le_coe.mpr (by norm_num [p1, hv12, hv11])
  have hffc1_22 : negDeltaMarket.FeasibleFirstChoice p1 2 2 := by
    rw [negDeltaMarket.feasibleFirstChoice_iff, negDeltaMarket.firstChoice_iff]
    refine ⟨fun j ↦ ?_, by norm_num [p1, hr_zero]⟩
    rcases fin3_cases j with rfl | rfl | rfl
    · rw [negDeltaMarket.itemUtility_of_lt (j := 0) (by rw [hm20]; exact WithTop.coe_lt_top _),
        negDeltaMarket.itemUtility_of_lt (j := 2) (by rw [hm22]; exact WithTop.coe_lt_top _)]
      exact WithBot.coe_le_coe.mpr (by norm_num [p1, hv20, hv22])
    · rw [negDeltaMarket.itemUtility_of_lt (j := 1) (by rw [hm21]; exact WithTop.coe_lt_top _),
        negDeltaMarket.itemUtility_of_lt (j := 2) (by rw [hm22]; exact WithTop.coe_lt_top _)]
      exact WithBot.coe_le_coe.mpr (by norm_num [p1, hv21, hv22])
    · exact le_rfl
  have hffc1_02 : negDeltaMarket.FeasibleFirstChoice p1 0 2 := by
    rw [negDeltaMarket.feasibleFirstChoice_iff, negDeltaMarket.firstChoice_iff]
    refine ⟨fun j ↦ ?_, by norm_num [p1, hr_zero]⟩
    rcases fin3_cases j with rfl | rfl | rfl
    · rw [negDeltaMarket.itemUtility_of_lt (j := 0) (by rw [hm00]; exact WithTop.coe_lt_top _),
        negDeltaMarket.itemUtility_of_lt (j := 2) (by rw [hm02]; exact WithTop.coe_lt_top _)]
      exact WithBot.coe_le_coe.mpr (by norm_num [p1, hv00, hv02])
    · rw [negDeltaMarket.itemUtility_of_le (j := 1) (by rw [hm01]; norm_num [p1])]
      exact bot_le
    · exact le_rfl
  have hfc1_0 : ∀ j, negDeltaMarket.FirstChoice p1 0 j ↔ j = 2 := by
    intro j
    constructor
    · intro hfc
      rcases fin3_cases j with rfl | rfl | rfl
      · have hle := ((negDeltaMarket.firstChoice_iff).mp hfc) 2
        rw [negDeltaMarket.itemUtility_of_lt (j := 2) (by rw [hm02]; exact WithTop.coe_lt_top _),
          negDeltaMarket.itemUtility_of_lt (j := 0) (by rw [hm00]; exact WithTop.coe_lt_top _),
          WithBot.coe_le_coe] at hle
        norm_num [p1, hv00, hv02] at hle
      · have hlt := hfc.lt_maxPrice hp1d
        rw [hm01] at hlt; norm_num [p1] at hlt
      · rfl
    · rintro rfl; exact ((negDeltaMarket.feasibleFirstChoice_iff).mp hffc1_02).1
  have hfc1_2 : ∀ j, negDeltaMarket.FirstChoice p1 2 j ↔ j = 2 := by
    intro j
    constructor
    · intro hfc
      have hle := ((negDeltaMarket.firstChoice_iff).mp hfc) 2
      rcases fin3_cases j with rfl | rfl | rfl
      · rw [negDeltaMarket.itemUtility_of_lt (j := 2) (by rw [hm22]; exact WithTop.coe_lt_top _),
          negDeltaMarket.itemUtility_of_lt (j := 0) (by rw [hm20]; exact WithTop.coe_lt_top _),
          WithBot.coe_le_coe] at hle
        norm_num [p1, hv20, hv22] at hle
      · rw [negDeltaMarket.itemUtility_of_lt (j := 2) (by rw [hm22]; exact WithTop.coe_lt_top _),
          negDeltaMarket.itemUtility_of_lt (j := 1) (by rw [hm21]; exact WithTop.coe_lt_top _),
          WithBot.coe_le_coe] at hle
        norm_num [p1, hv21, hv22] at hle
      · rfl
    · rintro rfl; exact ((negDeltaMarket.feasibleFirstChoice_iff).mp hffc1_22).1
  -- Outer step 3: r = 1, 1 inner step raising p_1 from 0 to 15, then match 1 -> 1
  have hp1_eq : p1 = negDeltaMarket.hmPriceUpdate DeltaMode.sharp p0
      (negDeltaMarket.altTreeBidders p0 μ2 1) := by
    funext j
    rw [hT_p0]
    rcases fin3_cases j with rfl | rfl | rfl
    · rw [negDeltaMarket.hmPriceUpdate_of_notMem DeltaMode.sharp (by rw [hF_p0]; decide)]
      simp [p0, p1]
    · rw [negDeltaMarket.hmPriceUpdate_of_mem DeltaMode.sharp (by rw [hF_p0]; decide),
        negDeltaMarket.hmStepSize_sharp, hdeltaReal_p0]
      simp [p0, p1]
    · rw [negDeltaMarket.hmPriceUpdate_of_notMem DeltaMode.sharp (by rw [hF_p0]; decide)]
      simp [p0, p1]
  have hμ2f_eq : μ2f = negDeltaMarket.hmFilterMatching p1 μ2 := by
    funext i
    rcases fin3_cases i with rfl | rfl | rfl
    · symm
      by_contra hne
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hne
      have ⟨hμ, hffc⟩ := (negDeltaMarket.hmFilterMatching_eq_some_iff p1).mp hj
      have hj1 : j = 1 := Option.some.inj (by simpa [μ2] using hμ.symm)
      subst hj1
      have := (hfc1_0 1).mp ((negDeltaMarket.feasibleFirstChoice_iff).mp hffc).1
      norm_num at this
    · symm; exact negDeltaMarket.hmFilterMatching_of_none p1 (by simp [μ2])
    · symm
      exact (negDeltaMarket.hmFilterMatching_eq_some_iff p1).mpr ⟨by simp [μ2], hffc1_22⟩
  have hinner3 : negDeltaMarket.HMInnerStep DeltaMode.sharp 1 μ2 p0 μ2f p1 := by
    rw [negDeltaMarket.hmInnerStep_iff]
    refine ⟨by simp [μ2], by rw [hS_p0, hdummy0]; decide, ?_, hp1_eq, hμ2f_eq⟩
    intro j hj
    rw [hS_p0, Finset.mem_singleton] at hj
    subst hj
    exact ⟨0, by simp [μ2]⟩
  have hstep3 : negDeltaMarket.HMOuterStep DeltaMode.sharp μ2 p0 μ3 p1 1 := by
    rw [negDeltaMarket.hmOuterStep_iff]
    refine ⟨1, μ2f, by simp [μ2], HMInnerSteps.step hinner3 (HMInnerSteps.refl _ _),
      Or.inr ⟨1, ?_, ?_⟩, ?_⟩
    · exact (negDeltaMarket.mem_altTreeItems).mpr
        ⟨1, negDeltaMarket.root_mem_altTreeBidders p1 μ2f 1, hffc1_11⟩
    · intro i'; rcases fin3_cases i' with rfl | rfl | rfl <;> simp [μ2f]
    · refine IsAltAugment.direct (by simp [μ2f]) hffc1_11
        (Or.inr fun i' ↦ by rcases fin3_cases i' with rfl | rfl | rfl <;> simp [μ2f])
        (by simp [μ3]) (fun k hk ↦ ?_)
      rcases fin3_cases k with rfl | rfl | rfl
      · simp [μ2f, μ3]
      · exact absurd rfl hk
      · simp [μ2f, μ3]
  have htrace : negDeltaMarket.HMTrace DeltaMode.sharp μ0 p0 μ3 p1 3 1 :=
    HMTrace.step hstep1 (HMTrace.step hstep2 (HMTrace.step hstep3 (HMTrace.refl _ _)))
  -- Compute T, S at (μ3, p1) rooted at r = 0
  have hT_p1 : negDeltaMarket.altTreeBidders p1 μ3 0 = ({0, 2} : Finset (Fin 3)) := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hi
      obtain ⟨d, hreach⟩ := (negDeltaMarket.mem_altTreeBidders).mp hi
      have hno1 : ∀ d' i', negDeltaMarket.AltReachBidder p1 μ3 0 i' d' → i' ≠ 1 := by
        intro d'
        induction d' with
        | zero => intro i' hr'; cases hr'; decide
        | succ d'' ih =>
          intro i' hr'
          cases hr' with
          | @step ip _ jj _ hrp hffcp _ hμp =>
            intro h1; subst h1
            have hjj : jj = 1 := Option.some.inj (by simpa [μ3] using hμp.symm)
            subst hjj
            have hip1 := ih ip hrp
            rcases fin3_cases ip with rfl | rfl | rfl
            · have := (hfc1_0 1).mp ((negDeltaMarket.feasibleFirstChoice_iff).mp hffcp).1
              norm_num at this
            · exact hip1 rfl
            · have := (hfc1_2 1).mp ((negDeltaMarket.feasibleFirstChoice_iff).mp hffcp).1
              norm_num at this
      have hi1 := hno1 d i hreach
      rcases fin3_cases i with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd rfl hi1
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact negDeltaMarket.root_mem_altTreeBidders p1 μ3 0
      · exact negDeltaMarket.mem_altTreeBidders_of_matched_item
          ((negDeltaMarket.mem_altTreeItems).mpr
            ⟨0, negDeltaMarket.root_mem_altTreeBidders p1 μ3 0, hffc1_02⟩)
          (by rw [hdummy0]; decide) (by simp [μ3])
  have hS_p1 : negDeltaMarket.altTreeItems p1 μ3 0 = ({2} : Finset (Fin 3)) := by
    ext j
    simp only [Finset.mem_singleton, negDeltaMarket.mem_altTreeItems, hT_p1,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl | rfl, hffc⟩
      · exact (hfc1_0 j).mp ((negDeltaMarket.feasibleFirstChoice_iff).mp hffc).1
      · exact (hfc1_2 j).mp ((negDeltaMarket.feasibleFirstChoice_iff).mp hffc).1
    · rintro rfl; exact ⟨0, Or.inl rfl, hffc1_02⟩
  have hmaxU_p1_0 : negDeltaMarket.maxUtilityReal p1 0 = 10 := by
    have h1 := (((negDeltaMarket.feasibleFirstChoice_iff).mp hffc1_02).1).maxUtilityReal_eq hp1d
    rw [hv02] at h1; simpa [p1] using h1
  refine ⟨μ3, p1, 3, 1, htrace, by simp [μ3], by rw [hS_p1, hdummy0]; decide, ?_, ?_⟩
  · intro j hj
    rw [hS_p1, Finset.mem_singleton] at hj
    subst hj
    exact ⟨2, by simp [μ3]⟩
  · rw [hT_p1]
    have hle : negDeltaMarket.deltaLiteral p1 ({0, 2} : Finset (Fin 3)) ≤
        ((negDeltaMarket.maxUtilityReal p1 0 + p1 1 - negDeltaMarket.val 0 1 : ℝ) :
          WithTop ℝ) :=
      le_trans (negDeltaMarket.deltaLiteral_le_deltaOutLiteral _ _)
        (negDeltaMarket.deltaOutLiteral_le p1 (Finset.mem_insert_self 0 {2})
          (by rw [hfc1_0 1]; decide))
    refine lt_of_le_of_lt hle ?_
    rw [hmaxU_p1_0, hv01]
    have hp1_1 : p1 1 = 15 := by simp [p1]
    rw [hp1_1]
    exact WithTop.coe_lt_coe.mpr (by norm_num)

/-! ### Part 2: Pairwise `j ∉ F_p(i)` stalling (`main.tex:211, 253`) -/

/-- Three-bidder, three-item market with zero reserves and infinite maximum prices demonstrating
that the literal `j ∉ F_p(i)` formula (`DeltaMode.pair`, `main.tex:211`) stalls for `2 * M + 1`
consecutive non-special inner steps with unchanged `(μ, T, S, F_p(T))`. -/
def stallMarket (M : ℕ) : Market (Fin 3) (Fin 3) where
  dummy := 0
  val i j :=
    match i.val, j.val with
    | 0, 1 => (2 * M + 2 : ℕ)
    | 0, 2 => (2 * M + 2 : ℕ)
    | 1, 1 => (2 * M + 2 : ℕ)
    | 1, 2 => (2 * M + 1 : ℕ)
    | 2, 2 => (2 * M + 2 : ℕ)
    | _, _ => 0
  reserve _ _ := 0
  maxPrice _ _ := ⊤
  val_dummy i := by rcases fin3_cases i with rfl | rfl | rfl <;> rfl
  reserve_dummy _ := rfl
  maxPrice_dummy _ := rfl

private def stallPrice (t : ℕ) : Fin 3 → ℝ :=
  fun j ↦ if j = 0 then 0 else (t : ℝ)

private def stallMatching : Fin 3 → Option (Fin 3) :=
  fun i ↦ if i = 0 then some 1 else if i = 2 then some 2 else none

/-- **Pseudocode Discrepancy 2 (`main.tex:211, 253`)**: for every `M : ℕ`, on the zero-reserve,
infinite-max-price market `stallMarket M`, there is a state `(μ, 0)` reachable in `2` outer
steps from `(∅, 0)` from which `HMInnerSteps DeltaMode.pair` performs `2 * M + 1` consecutive
price updates while `μ`, `altTreeBidders`, `altTreeItems`, and `firstChoiceImage` remain
strictly constant (violating the `main.tex:253` growth claim). -/
theorem deltaOutPair_stall_counterexample (M : ℕ) :
    (stallMarket M).HasZeroReserves ∧
    (∀ i j, (stallMarket M).maxPrice i j = ⊤) ∧
    ∃ (μ : Fin 3 → Option (Fin 3)) (p' : Fin 3 → ℝ),
      (stallMarket M).HMTrace DeltaMode.pair (fun _ ↦ none) (fun _ ↦ 0) μ (fun _ ↦ 0) 2 0 ∧
      (stallMarket M).HMInnerSteps DeltaMode.pair 1 μ (fun _ ↦ 0) μ p' (2 * M + 1) ∧
      (stallMarket M).firstChoiceImage p' ((stallMarket M).altTreeBidders p' μ 1) =
        (stallMarket M).firstChoiceImage (fun _ ↦ 0)
          ((stallMarket M).altTreeBidders (fun _ ↦ 0) μ 1) := by
  classical
  set mkt := stallMarket M
  have hv00 : mkt.val 0 0 = 0 := rfl
  have hv01 : mkt.val 0 1 = (2 * M + 2 : ℕ) := rfl
  have hv02 : mkt.val 0 2 = (2 * M + 2 : ℕ) := rfl
  have hv10 : mkt.val 1 0 = 0 := rfl
  have hv11 : mkt.val 1 1 = (2 * M + 2 : ℕ) := rfl
  have hv12 : mkt.val 1 2 = (2 * M + 1 : ℕ) := rfl
  have hv20 : mkt.val 2 0 = 0 := rfl
  have hv21 : mkt.val 2 1 = 0 := rfl
  have hv22 : mkt.val 2 2 = (2 * M + 2 : ℕ) := rfl
  have hm_top : ∀ i j, mkt.maxPrice i j = ⊤ := fun _ _ ↦ rfl
  have hr_zero : ∀ i j, mkt.reserve i j = 0 := fun _ _ ↦ rfl
  have hdummy0 : mkt.dummy = 0 := rfl
  have hval_u : ∀ t i j,
      mkt.itemUtility (stallPrice t) i j = ((mkt.val i j - stallPrice t j : ℝ) : WithBot ℝ) :=
    fun _ i j ↦ mkt.itemUtility_of_lt (by rw [hm_top]; exact WithTop.coe_lt_top _)
  have hfc_0 : ∀ t ≤ 2 * M + 1, ∀ j, mkt.FirstChoice (stallPrice t) 0 j ↔ j = 1 ∨ j = 2 := by
    intro t ht j
    have htR : (t : ℝ) ≤ 2 * (M : ℝ) + 1 := by exact_mod_cast ht
    rw [mkt.firstChoice_iff]
    constructor
    · intro hle
      rcases fin3_cases j with rfl | rfl | rfl
      · have h1 := hle 1
        rw [hval_u, hval_u, WithBot.coe_le_coe, hv00, hv01] at h1
        simp only [stallPrice, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
          ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide] at h1
        linarith
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl) k <;>
      · rw [hval_u, hval_u, WithBot.coe_le_coe]
        rcases fin3_cases k with rfl | rfl | rfl
        · simp [hv00, hv01, hv02, stallPrice]; linarith
        · simp [hv01, hv02, stallPrice]
        · simp [hv01, hv02, stallPrice]
  have hfc_1 : ∀ t ≤ 2 * M + 1, ∀ j, mkt.FirstChoice (stallPrice t) 1 j ↔ j = 1 := by
    intro t ht j
    have htR : (t : ℝ) ≤ 2 * (M : ℝ) + 1 := by exact_mod_cast ht
    rw [mkt.firstChoice_iff]
    constructor
    · intro hle
      rcases fin3_cases j with rfl | rfl | rfl
      · have h1 := hle 1
        rw [hval_u, hval_u, WithBot.coe_le_coe, hv10, hv11] at h1
        simp only [stallPrice, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
          ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide] at h1
        linarith
      · rfl
      · have h1 := hle 1
        rw [hval_u, hval_u, WithBot.coe_le_coe, hv12, hv11] at h1
        simp only [stallPrice, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
          show (2 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte] at h1
        linarith
    · rintro rfl k
      rw [hval_u, hval_u, WithBot.coe_le_coe]
      rcases fin3_cases k with rfl | rfl | rfl
      · simp [hv10, hv11, stallPrice]; linarith
      · exact le_rfl
      · simp [hv11, hv12, stallPrice]
  have hfc_2 : ∀ t ≤ 2 * M + 1, ∀ j, mkt.FirstChoice (stallPrice t) 2 j ↔ j = 2 := by
    intro t ht j
    have htR : (t : ℝ) ≤ 2 * (M : ℝ) + 1 := by exact_mod_cast ht
    rw [mkt.firstChoice_iff]
    constructor
    · intro hle
      rcases fin3_cases j with rfl | rfl | rfl
      · have h1 := hle 2
        rw [hval_u, hval_u, WithBot.coe_le_coe, hv20, hv22] at h1
        simp only [stallPrice, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
          ↓reduceIte, show (2 : Fin 3) ≠ 0 by decide] at h1
        linarith
      · have h1 := hle 2
        rw [hval_u, hval_u, WithBot.coe_le_coe, hv21, hv22] at h1
        simp only [stallPrice, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
          show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte] at h1
        linarith
      · rfl
    · rintro rfl k
      rw [hval_u, hval_u, WithBot.coe_le_coe]
      rcases fin3_cases k with rfl | rfl | rfl
      · simp [hv20, hv22, stallPrice]; linarith
      · simp [hv21, hv22, stallPrice]; linarith
      · exact le_rfl
  have hffc_eq : ∀ t i j,
      mkt.FeasibleFirstChoice (stallPrice t) i j ↔ mkt.FirstChoice (stallPrice t) i j := by
    intro t i j
    rw [mkt.feasibleFirstChoice_iff, hr_zero]
    refine ⟨And.left, fun h ↦ ⟨h, ?_⟩⟩
    rcases fin3_cases j with rfl | rfl | rfl <;> simp [stallPrice]
  have hT_eq : ∀ t ≤ 2 * M + 1,
      mkt.altTreeBidders (stallPrice t) stallMatching 1 = Finset.univ := by
    intro t ht
    ext i
    simp only [Finset.mem_univ, iff_true]
    rcases fin3_cases i with rfl | rfl | rfl
    · exact mkt.mem_altTreeBidders_of_matched_item
        ((mkt.mem_altTreeItems).mpr
          ⟨1, mkt.root_mem_altTreeBidders _ _ 1, (hffc_eq t 1 1).mpr ((hfc_1 t ht 1).mpr rfl)⟩)
        (by rw [hdummy0]; decide) (by simp [stallMatching])
    · exact mkt.root_mem_altTreeBidders _ _ 1
    · have h0T : (0 : Fin 3) ∈ mkt.altTreeBidders (stallPrice t) stallMatching 1 :=
        mkt.mem_altTreeBidders_of_matched_item
          ((mkt.mem_altTreeItems).mpr
            ⟨1, mkt.root_mem_altTreeBidders _ _ 1, (hffc_eq t 1 1).mpr ((hfc_1 t ht 1).mpr rfl)⟩)
          (by rw [hdummy0]; decide) (by simp [stallMatching])
      exact mkt.mem_altTreeBidders_of_matched_item
        ((mkt.mem_altTreeItems).mpr
          ⟨0, h0T, (hffc_eq t 0 2).mpr ((hfc_0 t ht 2).mpr (Or.inr rfl))⟩)
        (by rw [hdummy0]; decide) (by simp [stallMatching])
  have hS_eq : ∀ t ≤ 2 * M + 1,
      mkt.altTreeItems (stallPrice t) stallMatching 1 = ({1, 2} : Finset (Fin 3)) := by
    intro t ht
    ext j
    simp only [mkt.mem_altTreeItems, hT_eq t ht, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, hffc⟩
      have hfc := (hffc_eq t i j).mp hffc
      rcases fin3_cases i with rfl | rfl | rfl
      · exact (hfc_0 t ht j).mp hfc
      · exact Or.inl ((hfc_1 t ht j).mp hfc)
      · exact Or.inr ((hfc_2 t ht j).mp hfc)
    · rintro (rfl | rfl)
      · exact ⟨1, (hffc_eq t 1 1).mpr ((hfc_1 t ht 1).mpr rfl)⟩
      · exact ⟨2, (hffc_eq t 2 2).mpr ((hfc_2 t ht 2).mpr rfl)⟩
  have hF_eq : ∀ t ≤ 2 * M + 1,
      mkt.firstChoiceImage (stallPrice t) Finset.univ = ({1, 2} : Finset (Fin 3)) := by
    intro t ht
    ext j
    simp only [mkt.mem_firstChoiceImage, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, hfc⟩
      rcases fin3_cases i with rfl | rfl | rfl
      · exact (hfc_0 t ht j).mp hfc
      · exact Or.inl ((hfc_1 t ht j).mp hfc)
      · exact Or.inr ((hfc_2 t ht j).mp hfc)
    · rintro (rfl | rfl)
      · exact ⟨1, (hfc_1 t ht 1).mpr rfl⟩
      · exact ⟨2, (hfc_2 t ht 2).mpr rfl⟩
  have hinner_step : ∀ t ≤ 2 * M,
      mkt.HMInnerStep DeltaMode.pair 1 stallMatching (stallPrice t)
        stallMatching (stallPrice (t + 1)) := by
    intro t ht
    have ht1 : t ≤ 2 * M + 1 := by omega
    have ht1' : t + 1 ≤ 2 * M + 1 := by omega
    have htR : (t : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast ht
    have hpd : stallPrice t mkt.dummy = 0 := by simp [stallPrice, hdummy0]
    have hmaxU0 : mkt.maxUtilityReal (stallPrice t) 0 = 2 * (M : ℝ) + 2 - t := by
      have h := ((hfc_0 t ht1 1).mpr (Or.inl rfl)).maxUtilityReal_eq hpd
      rw [hv01] at h; simpa [stallPrice] using h
    have hmaxU1 : mkt.maxUtilityReal (stallPrice t) 1 = 2 * (M : ℝ) + 2 - t := by
      have h := ((hfc_1 t ht1 1).mpr rfl).maxUtilityReal_eq hpd
      rw [hv11] at h; simpa [stallPrice] using h
    have hmaxU2 : mkt.maxUtilityReal (stallPrice t) 2 = 2 * (M : ℝ) + 2 - t := by
      have h := ((hfc_2 t ht1 2).mpr rfl).maxUtilityReal_eq hpd
      rw [hv22] at h; simpa [stallPrice] using h
    have hdeltaPair : mkt.deltaPair (stallPrice t) Finset.univ = (1 : ℝ) := by
      apply le_antisymm
      · calc mkt.deltaPair (stallPrice t) Finset.univ
            ≤ mkt.deltaOutPair (stallPrice t) Finset.univ :=
              mkt.deltaPair_le_deltaOutPair _ _
          _ ≤ ((mkt.maxUtilityReal (stallPrice t) 1 + stallPrice t 2 - mkt.val 1 2 : ℝ) :
                WithTop ℝ) :=
              mkt.deltaOutPair_le (stallPrice t) (Finset.mem_univ 1)
                (by rw [hfc_1 t ht1 2]; decide) (by rw [hm_top]; exact WithTop.coe_lt_top _)
          _ = (1 : ℝ) := by
              congr 1
              rw [hmaxU1, hv12]
              simp only [stallPrice, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
                show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte]
              linarith
      · rw [mkt.le_deltaPair_iff]
        refine ⟨?_, ?_, ?_⟩
        · refine mkt.le_deltaOutPair (stallPrice t) fun i _ j hnot _ ↦ ?_
          apply WithTop.coe_le_coe.mpr
          rcases fin3_cases i with rfl | rfl | rfl
          · rcases fin3_cases j with rfl | rfl | rfl
            · rw [hmaxU0, hv00]; simp [stallPrice]; linarith
            · exact absurd ((hfc_0 t ht1 1).mpr (Or.inl rfl)) hnot
            · exact absurd ((hfc_0 t ht1 2).mpr (Or.inr rfl)) hnot
          · rcases fin3_cases j with rfl | rfl | rfl
            · rw [hmaxU1, hv10]; simp [stallPrice]; linarith
            · exact absurd ((hfc_1 t ht1 1).mpr rfl) hnot
            · rw [hmaxU1, hv12]; simp [stallPrice]; linarith
          · rcases fin3_cases j with rfl | rfl | rfl
            · rw [hmaxU2, hv20]; simp [stallPrice]; linarith
            · rw [hmaxU2, hv21]; simp [stallPrice]; linarith
            · exact absurd ((hfc_2 t ht1 2).mpr rfl) hnot
        · refine mkt.le_deltaRes (stallPrice t) fun i _ j hfc hnf ↦ ?_
          exact absurd ((hffc_eq t i j).mpr hfc) hnf
        · refine mkt.le_deltaMax (stallPrice t) fun i _ j _ ↦ ?_
          rw [hm_top]; simp
    have hdeltaPairReal : mkt.deltaPairReal (stallPrice t) Finset.univ = 1 := by
      have hcoe := mkt.coe_deltaPairReal (p := stallPrice t) (T := (Finset.univ : Finset (Fin 3)))
        hpd Finset.univ_nonempty (by rw [hF_eq t ht1, hdummy0]; decide)
      rw [hdeltaPair] at hcoe
      exact WithTop.coe_injective hcoe
    rw [mkt.hmInnerStep_iff]
    refine ⟨by simp [stallMatching], by rw [hS_eq t ht1, hdummy0]; decide, ?_, ?_, ?_⟩
    · intro j hj
      rw [hS_eq t ht1, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact ⟨0, by simp [stallMatching]⟩
      · exact ⟨2, by simp [stallMatching]⟩
    · funext j
      rw [hT_eq t ht1]
      rcases fin3_cases j with rfl | rfl | rfl
      · rw [mkt.hmPriceUpdate_of_notMem DeltaMode.pair (by rw [hF_eq t ht1]; decide)]
        simp [stallPrice]
      · rw [mkt.hmPriceUpdate_of_mem DeltaMode.pair (by rw [hF_eq t ht1]; decide),
          mkt.hmStepSize_pair, hdeltaPairReal]
        simp [stallPrice]
      · rw [mkt.hmPriceUpdate_of_mem DeltaMode.pair (by rw [hF_eq t ht1]; decide),
          mkt.hmStepSize_pair, hdeltaPairReal]
        simp [stallPrice]
    · funext i
      rcases fin3_cases i with rfl | rfl | rfl
      · symm
        exact (mkt.hmFilterMatching_eq_some_iff (stallPrice (t + 1))).mpr
          ⟨by simp [stallMatching], (hffc_eq (t + 1) 0 1).mpr ((hfc_0 (t + 1) ht1' 1).mpr
            (Or.inl rfl))⟩
      · symm; exact mkt.hmFilterMatching_of_none _ (by simp [stallMatching])
      · symm
        exact (mkt.hmFilterMatching_eq_some_iff (stallPrice (t + 1))).mpr
          ⟨by simp [stallMatching], (hffc_eq (t + 1) 2 2).mpr ((hfc_2 (t + 1) ht1' 2).mpr rfl)⟩
  have hsteps_chain : ∀ k ≤ 2 * M + 1,
      mkt.HMInnerSteps DeltaMode.pair 1 stallMatching (stallPrice (2 * M + 1 - k))
        stallMatching (stallPrice (2 * M + 1)) k := by
    intro k
    induction k with
    | zero =>
      intro _; simpa using HMInnerSteps.refl stallMatching (stallPrice (2 * M + 1))
    | succ k ih =>
      intro hk
      have h1 := hinner_step (2 * M + 1 - (k + 1)) (by omega)
      have heq : 2 * M + 1 - (k + 1) + 1 = 2 * M + 1 - k := by omega
      rw [heq] at h1
      exact HMInnerSteps.step h1 (ih (by omega))
  have hp0_eq : stallPrice 0 = fun _ ↦ 0 := by
    funext j; rcases fin3_cases j with rfl | rfl | rfl <;> simp [stallPrice]
  let μA : Fin 3 → Option (Fin 3) := fun i ↦ if i = 0 then some 1 else none
  have houter1 : mkt.HMOuterStep DeltaMode.pair (fun _ ↦ none) (fun _ ↦ 0) μA (fun _ ↦ 0) 0 := by
    have hffc01 : mkt.FeasibleFirstChoice (fun _ ↦ 0) 0 1 := by
      rw [← hp0_eq]; exact (hffc_eq 0 0 1).mpr ((hfc_0 0 (by omega) 1).mpr (Or.inl rfl))
    rw [mkt.hmOuterStep_iff]
    refine ⟨0, fun _ ↦ none, rfl, HMInnerSteps.refl _ _, Or.inr ⟨1, ?_, fun _ ↦ by simp⟩, ?_⟩
    · exact (mkt.mem_altTreeItems).mpr ⟨0, mkt.root_mem_altTreeBidders _ _ 0, hffc01⟩
    · exact IsAltAugment.direct rfl hffc01 (Or.inr fun _ ↦ by simp)
        (by simp [μA]) (fun k hk ↦ by simp [μA, hk])
  have houter2 : mkt.HMOuterStep DeltaMode.pair μA (fun _ ↦ 0) stallMatching (fun _ ↦ 0) 0 := by
    have hffc22 : mkt.FeasibleFirstChoice (fun _ ↦ 0) 2 2 := by
      rw [← hp0_eq]; exact (hffc_eq 0 2 2).mpr ((hfc_2 0 (by omega) 2).mpr rfl)
    rw [mkt.hmOuterStep_iff]
    refine ⟨2, μA, by simp [μA], HMInnerSteps.refl _ _, Or.inr ⟨2, ?_, ?_⟩, ?_⟩
    · exact (mkt.mem_altTreeItems).mpr ⟨2, mkt.root_mem_altTreeBidders _ _ 2, hffc22⟩
    · intro i'; rcases fin3_cases i' with rfl | rfl | rfl <;> simp [μA]
    · exact IsAltAugment.direct (by simp [μA]) hffc22
        (Or.inr fun i' ↦ by rcases fin3_cases i' with rfl | rfl | rfl <;> simp [μA])
        (by simp [stallMatching])
        (fun k hk ↦ by rcases fin3_cases k with rfl | rfl | rfl <;> simp_all [μA, stallMatching])
  refine ⟨(mkt.hasZeroReserves_iff).mpr hr_zero, hm_top, stallMatching, stallPrice (2 * M + 1),
    HMTrace.step houter1 (HMTrace.step houter2 (HMTrace.refl _ _)), ?_, ?_⟩
  · have hc := hsteps_chain (2 * M + 1) le_rfl
    simpa [hp0_eq] using hc
  · rw [← hp0_eq, hT_eq (2 * M + 1) le_rfl, hT_eq 0 (by omega),
      hF_eq (2 * M + 1) le_rfl, hF_eq 0 (by omega)]

end

end Papers.arxiv_0912_1934
