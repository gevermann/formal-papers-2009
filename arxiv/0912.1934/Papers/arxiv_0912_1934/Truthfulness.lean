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

public import Papers.arxiv_0912_1934.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-Truthfulness of Bidder-Optimal Mechanisms

Formalizes Section 7 (`main.tex:389–415`) of Paul Dütting, Monika Henzinger, and Ingmar Weber,
*Sponsored Search, Market Equilibria, and the Hungarian Method* (`arXiv:0912.1934`).

## Main definitions

* `Papers.arxiv_0912_1934.truthfulnessTrueMarket`, `truthfulnessFalseMarket`: 3-bidder,
  3-non-dummy-item markets with zero reserve prices and distinct per-bidder maximum prices
  where bidder 1 strictly benefits by misreporting her valuation for item 1.

## Main results

* `Papers.arxiv_0912_1934.no_bidderOptimal_mechanism_truthful`: no mechanism computing a
  bidder-optimal matching can be truthful, even restricted to markets with zero reserve prices
  and distinct per-bidder maximum prices and single-item valuation misreports (`main.tex:400`).
-/

public section

namespace Papers.arxiv_0912_1934

/-- True market for the Section 7 non-truthfulness counterexample (`main.tex:400–415`):
3 bidders (`Fin 3`) and 3 non-dummy items `1, 2, 3` plus dummy `0` (`Fin 4`), zero reserve
prices, and distinct per-bidder maximum prices `m₀ = ∞`, `m₁ = 4`, `m₂ = 3`. -/
def truthfulnessTrueMarket : Market (Fin 3) (Fin 4) where
  dummy := 0
  val i j := match i, j with
    | 0, 1 => 6
    | 0, 2 => 5
    | 1, 1 => 11
    | 1, 2 => 5
    | 1, 3 => 4
    | 2, 2 => 10
    | 2, 3 => 4
    | _, _ => 0
  reserve _ _ := 0
  maxPrice i j := match i, j with
    | _, 0 => ⊤
    | 0, _ => ⊤
    | 1, _ => (4 : ℝ)
    | 2, _ => (3 : ℝ)
  val_dummy i := by fin_cases i <;> rfl
  reserve_dummy _ := rfl
  maxPrice_dummy i := by fin_cases i <;> rfl

/-- Falsified market obtained from `truthfulnessTrueMarket` when bidder `1` misreports her
valuation for the single item `1` as `0` instead of `11`. -/
def truthfulnessFalseMarket : Market (Fin 3) (Fin 4) where
  dummy := 0
  val i j := match i, j with
    | 0, 1 => 6
    | 0, 2 => 5
    | 1, 2 => 5
    | 1, 3 => 4
    | 2, 2 => 10
    | 2, 3 => 4
    | _, _ => 0
  reserve _ _ := 0
  maxPrice i j := truthfulnessTrueMarket.maxPrice i j
  val_dummy i := by fin_cases i <;> rfl
  reserve_dummy _ := rfl
  maxPrice_dummy i := truthfulnessTrueMarket.maxPrice_dummy i

/-- `truthfulnessTrueMarket` satisfies conditions (i)–(iii) of Section 7 (`main.tex:400`):
zero reserve prices and distinct per-bidder maximum prices. -/
theorem truthfulnessTrueMarket_hypotheses :
    truthfulnessTrueMarket.HasZeroReserves ∧
    truthfulnessTrueMarket.HasDistinctPerBidderMaxPrices := by
  rw [Market.hasZeroReserves_iff, Market.hasDistinctPerBidderMaxPrices_iff]
  refine ⟨fun _ _ ↦ rfl, fun i ↦ match i with | 0 => ⊤ | 1 => (4 : ℝ) | 2 => (3 : ℝ), ?_, ?_⟩
  · intro i₁ i₂ h
    fin_cases i₁ <;> fin_cases i₂ <;> simp_all
  · intro i j hj
    fin_cases i <;> fin_cases j <;> simp_all [truthfulnessTrueMarket]

/-- `truthfulnessFalseMarket` also satisfies conditions (i)–(iii) of Section 7 (`main.tex:400`). -/
theorem truthfulnessFalseMarket_hypotheses :
    truthfulnessFalseMarket.HasZeroReserves ∧
    truthfulnessFalseMarket.HasDistinctPerBidderMaxPrices := by
  rw [Market.hasZeroReserves_iff, Market.hasDistinctPerBidderMaxPrices_iff]
  refine ⟨fun _ _ ↦ rfl, fun i ↦ match i with | 0 => ⊤ | 1 => (4 : ℝ) | 2 => (3 : ℝ), ?_, ?_⟩
  · intro i₁ i₂ h
    fin_cases i₁ <;> fin_cases i₂ <;> simp_all
  · intro i j hj
    fin_cases i <;> fin_cases j <;> simp_all [truthfulnessFalseMarket, truthfulnessTrueMarket]

/-- On `truthfulnessTrueMarket`, matching `(0 ↦ 1, 1 ↦ 2, 2 ↦ 3)` at prices `(0, 4, 3, 2)` is
bidder optimal, giving bidder `1` utility `2`. -/
theorem truthfulnessTrueMarket_bidderOptimal :
    let μ : Fin 3 → Fin 4 := fun i ↦ match i with | 0 => 1 | 1 => 2 | 2 => 3
    let p : Fin 4 → ℝ := fun j ↦ match j with | 0 => 0 | 1 => 4 | 2 => 3 | 3 => 2
    truthfulnessTrueMarket.IsBidderOptimal μ p := by
  intro μ p
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have hfin4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  have hpd : p truthfulnessTrueMarket.dummy = 0 := rfl
  have hp0 : ∀ j, 0 ≤ p j := by
    intro j; rcases hfin4 j with rfl | rfl | rfl | rfl <;> norm_num [p]
  have hstab : truthfulnessTrueMarket.IsStable μ p := by
    rw [truthfulnessTrueMarket.isStable_iff_feasibleFirstChoice hpd hp0, Market.isMatching_iff]
    refine ⟨?_, fun i ↦ (Market.feasibleFirstChoice_iff _).mpr ⟨(Market.firstChoice_iff _).mpr
      fun j ↦ ?_, by rcases hfin3 i with rfl | rfl | rfl <;>
        norm_num [truthfulnessTrueMarket, μ, p]⟩⟩
    · intro i₁ i₂ heq hne
      rcases hfin3 i₁ with rfl | rfl | rfl <;> rcases hfin3 i₂ with rfl | rfl | rfl <;>
        simp_all [μ, truthfulnessTrueMarket]
    · rcases hfin3 i with rfl | rfl | rfl
      · have hlt : (p (μ 0) : WithTop ℝ) < truthfulnessTrueMarket.maxPrice 0 (μ 0) :=
          WithTop.coe_lt_top _
        rw [truthfulnessTrueMarket.itemUtility_of_lt hlt]
        rcases hfin4 j with rfl | rfl | rfl | rfl
        · rw [truthfulnessTrueMarket.itemUtility_of_lt (WithTop.coe_lt_top _)]
          exact WithBot.coe_le_coe.mpr (by norm_num [truthfulnessTrueMarket, μ, p])
        · rw [truthfulnessTrueMarket.itemUtility_of_lt (WithTop.coe_lt_top _)]
        · rw [truthfulnessTrueMarket.itemUtility_of_lt (WithTop.coe_lt_top _)]
          exact WithBot.coe_le_coe.mpr (by norm_num [truthfulnessTrueMarket, μ, p])
        · rw [truthfulnessTrueMarket.itemUtility_of_lt (WithTop.coe_lt_top _)]
          exact WithBot.coe_le_coe.mpr (by norm_num [truthfulnessTrueMarket, μ, p])
      · have hlt2 : (p 2 : WithTop ℝ) < truthfulnessTrueMarket.maxPrice 1 2 :=
          WithTop.coe_lt_coe.mpr (by norm_num [p])
        rw [show μ 1 = 2 from rfl, truthfulnessTrueMarket.itemUtility_of_lt hlt2]
        rcases hfin4 j with rfl | rfl | rfl | rfl
        · rw [truthfulnessTrueMarket.itemUtility_of_lt (WithTop.coe_lt_top _)]
          exact WithBot.coe_le_coe.mpr (by norm_num [truthfulnessTrueMarket, p])
        · rw [truthfulnessTrueMarket.itemUtility_of_le (by simp [truthfulnessTrueMarket, p])]
          exact bot_le
        · rw [truthfulnessTrueMarket.itemUtility_of_lt hlt2]
        · have hlt3 : (p 3 : WithTop ℝ) < truthfulnessTrueMarket.maxPrice 1 3 :=
            WithTop.coe_lt_coe.mpr (by norm_num [p])
          rw [truthfulnessTrueMarket.itemUtility_of_lt hlt3]
          exact WithBot.coe_le_coe.mpr (by norm_num [truthfulnessTrueMarket, p])
      · have hlt3 : (p 3 : WithTop ℝ) < truthfulnessTrueMarket.maxPrice 2 3 :=
          WithTop.coe_lt_coe.mpr (by norm_num [p])
        rw [show μ 2 = 3 from rfl, truthfulnessTrueMarket.itemUtility_of_lt hlt3]
        rcases hfin4 j with rfl | rfl | rfl | rfl
        · rw [truthfulnessTrueMarket.itemUtility_of_lt (WithTop.coe_lt_top _)]
          exact WithBot.coe_le_coe.mpr (by norm_num [truthfulnessTrueMarket, p])
        · have hle1 : truthfulnessTrueMarket.maxPrice 2 1 ≤ (p 1 : WithTop ℝ) :=
            WithTop.coe_le_coe.mpr (by norm_num [p])
          rw [truthfulnessTrueMarket.itemUtility_of_le hle1]
          exact bot_le
        · rw [truthfulnessTrueMarket.itemUtility_of_le (by simp [truthfulnessTrueMarket, p])]
          exact bot_le
        · rw [truthfulnessTrueMarket.itemUtility_of_lt hlt3]
  refine ⟨hstab, fun μ' p' hs' i ↦ ?_⟩
  have hpd' : p' 0 = 0 := hs'.price_dummy
  have hp0' : ∀ j, 0 ≤ p' j := hs'.price_nonneg
  have hmatch' := (Market.isMatching_iff _).mp hs'.isMatching
  have hp1_ge : 4 ≤ p' 1 := by
    by_contra hlt1
    push Not at hlt1
    have hlt1_m1 : (p' 1 : WithTop ℝ) < truthfulnessTrueMarket.maxPrice 1 1 :=
      WithTop.coe_lt_coe.mpr hlt1
    have h1_eq : μ' 1 = 1 := by
      have hst := hs'.val_sub_le (i := 1) (j := 1) hlt1_m1
      rcases hfin4 (μ' 1) with h | h | h | h
      · rw [h, hpd'] at hst; norm_num [truthfulnessTrueMarket] at hst; linarith
      · exact h
      · rw [h] at hst; norm_num [truthfulnessTrueMarket] at hst; linarith [hp0' 2]
      · rw [h] at hst; norm_num [truthfulnessTrueMarket] at hst; linarith [hp0' 3]
    have hst0 := hs'.val_sub_le (i := 0) (j := 1) (WithTop.coe_lt_top _)
    have h0_ne1 : μ' 0 ≠ 1 := fun h0 ↦
      absurd (hmatch' (h0.trans h1_eq.symm) (by simp [truthfulnessTrueMarket, h0])) (by decide)
    have h0_eq : μ' 0 = 2 := by
      rcases hfin4 (μ' 0) with h | h | h | h
      · rw [h, hpd'] at hst0; norm_num [truthfulnessTrueMarket] at hst0; linarith
      · exact absurd h h0_ne1
      · exact h
      · rw [h] at hst0; norm_num [truthfulnessTrueMarket] at hst0; linarith [hp0' 3]
    have hp2_lt3 : p' 2 < 3 := by
      rw [h0_eq] at hst0; norm_num [truthfulnessTrueMarket] at hst0; linarith
    have hlt2_m2 : (p' 2 : WithTop ℝ) < truthfulnessTrueMarket.maxPrice 2 2 :=
      WithTop.coe_lt_coe.mpr hp2_lt3
    have h2_eq : μ' 2 = 2 := by
      have hst2 := hs'.val_sub_le (i := 2) (j := 2) hlt2_m2
      rcases hfin4 (μ' 2) with h | h | h | h
      · rw [h, hpd'] at hst2; norm_num [truthfulnessTrueMarket] at hst2; linarith
      · rw [h] at hst2; norm_num [truthfulnessTrueMarket] at hst2; linarith [hp0' 1]
      · exact h
      · rw [h] at hst2; norm_num [truthfulnessTrueMarket] at hst2; linarith [hp0' 3]
    exact absurd (hmatch' (h0_eq.trans h2_eq.symm) (by simp [truthfulnessTrueMarket, h0_eq]))
      (by decide)
  have hp2_ge : 3 ≤ p' 2 := by
    by_contra hlt2
    push Not at hlt2
    have hlt2_m2 : (p' 2 : WithTop ℝ) < truthfulnessTrueMarket.maxPrice 2 2 :=
      WithTop.coe_lt_coe.mpr hlt2
    have h2_eq : μ' 2 = 2 := by
      have hst2 := hs'.val_sub_le (i := 2) (j := 2) hlt2_m2
      rcases hfin4 (μ' 2) with h | h | h | h
      · rw [h, hpd'] at hst2; norm_num [truthfulnessTrueMarket] at hst2; linarith
      · rw [h] at hst2; norm_num [truthfulnessTrueMarket] at hst2; linarith [hp0' 1]
      · exact h
      · rw [h] at hst2; norm_num [truthfulnessTrueMarket] at hst2; linarith [hp0' 3]
    have h0_ne2 : μ' 0 ≠ 2 := fun h0 ↦
      absurd (hmatch' (h0.trans h2_eq.symm) (by simp [truthfulnessTrueMarket, h0])) (by decide)
    have hst0 := hs'.val_sub_le (i := 0) (j := 2) (WithTop.coe_lt_top _)
    rcases hfin4 (μ' 0) with h | h | h | h
    · rw [h, hpd'] at hst0; norm_num [truthfulnessTrueMarket] at hst0; linarith
    · rw [h] at hst0; norm_num [truthfulnessTrueMarket] at hst0; linarith
    · exact absurd h h0_ne2
    · rw [h] at hst0; norm_num [truthfulnessTrueMarket] at hst0; linarith [hp0' 3]
  have hp3_ge : 2 ≤ p' 3 := by
    by_contra hlt3
    push Not at hlt3
    have hlt3_m2 : (p' 3 : WithTop ℝ) < truthfulnessTrueMarket.maxPrice 2 3 :=
      WithTop.coe_lt_coe.mpr (by linarith)
    have hlt3_m1 : (p' 3 : WithTop ℝ) < truthfulnessTrueMarket.maxPrice 1 3 :=
      WithTop.coe_lt_coe.mpr (by linarith)
    have h2_eq : μ' 2 = 3 := by
      have hst2 := hs'.val_sub_le (i := 2) (j := 3) hlt3_m2
      have hm2 := hs'.lt_maxPrice 2
      rcases hfin4 (μ' 2) with h | h | h | h
      · rw [h, hpd'] at hst2; norm_num [truthfulnessTrueMarket] at hst2; linarith
      · rw [h] at hm2; have : p' 1 < 3 := WithTop.coe_lt_coe.mp hm2; linarith
      · rw [h] at hm2; have : p' 2 < 3 := WithTop.coe_lt_coe.mp hm2; linarith
      · exact h
    have h1_eq : μ' 1 = 3 := by
      have hst1 := hs'.val_sub_le (i := 1) (j := 3) hlt3_m1
      have hm1 := hs'.lt_maxPrice 1
      rcases hfin4 (μ' 1) with h | h | h | h
      · rw [h, hpd'] at hst1; norm_num [truthfulnessTrueMarket] at hst1; linarith
      · rw [h] at hm1; have : p' 1 < 4 := WithTop.coe_lt_coe.mp hm1; linarith
      · rw [h] at hst1; norm_num [truthfulnessTrueMarket] at hst1; linarith
      · exact h
    exact absurd (hmatch' (h1_eq.trans h2_eq.symm) (by simp [truthfulnessTrueMarket, h1_eq]))
      (by decide)
  have hp_le : ∀ j, p j ≤ p' j := by
    intro j; rcases hfin4 j with rfl | rfl | rfl | rfl
    · rw [hpd']
    · exact hp1_ge
    · exact hp2_ge
    · exact hp3_ge
  have hlt_m : (p (μ' i) : WithTop ℝ) < truthfulnessTrueMarket.maxPrice i (μ' i) :=
    lt_of_le_of_lt (WithTop.coe_le_coe.mpr (hp_le (μ' i))) (hs'.lt_maxPrice i)
  rw [hs'.toIsFeasible.bidderUtility_eq i, hstab.toIsFeasible.bidderUtility_eq i]
  refine WithBot.coe_le_coe.mpr ?_
  have hst := hstab.val_sub_le hlt_m
  linarith [hp_le (μ' i)]

/-- On `truthfulnessFalseMarket`, matching `(0 ↦ 1, 1 ↦ 3, 2 ↦ 2)` at prices `(0, 0, 1, 0)` is
bidder optimal, giving bidder `1` utility `4`. -/
theorem truthfulnessFalseMarket_bidderOptimal :
    let μ : Fin 3 → Fin 4 := fun i ↦ match i with | 0 => 1 | 1 => 3 | 2 => 2
    let p : Fin 4 → ℝ := fun j ↦ match j with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 0
    truthfulnessFalseMarket.IsBidderOptimal μ p := by
  intro μ p
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have hfin4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  have hpd : p truthfulnessFalseMarket.dummy = 0 := rfl
  have hp0 : ∀ j, 0 ≤ p j := by
    intro j; rcases hfin4 j with rfl | rfl | rfl | rfl <;> norm_num [p]
  have hstab : truthfulnessFalseMarket.IsStable μ p := by
    rw [truthfulnessFalseMarket.isStable_iff_feasibleFirstChoice hpd hp0, Market.isMatching_iff]
    refine ⟨?_, fun i ↦ (Market.feasibleFirstChoice_iff _).mpr ⟨(Market.firstChoice_iff _).mpr
      fun j ↦ ?_, by rcases hfin3 i with rfl | rfl | rfl <;>
        norm_num [truthfulnessFalseMarket, μ, p]⟩⟩
    · intro i₁ i₂ heq hne
      rcases hfin3 i₁ with rfl | rfl | rfl <;> rcases hfin3 i₂ with rfl | rfl | rfl <;>
        simp_all [μ, truthfulnessFalseMarket]
    · rcases hfin3 i with rfl | rfl | rfl
      · have hlt : (p (μ 0) : WithTop ℝ) < truthfulnessFalseMarket.maxPrice 0 (μ 0) :=
          WithTop.coe_lt_top _
        rw [truthfulnessFalseMarket.itemUtility_of_lt hlt]
        rcases hfin4 j with rfl | rfl | rfl | rfl
        · rw [truthfulnessFalseMarket.itemUtility_of_lt (WithTop.coe_lt_top _)]
          exact WithBot.coe_le_coe.mpr (by norm_num [truthfulnessFalseMarket, μ, p])
        · rw [truthfulnessFalseMarket.itemUtility_of_lt (WithTop.coe_lt_top _)]
        · rw [truthfulnessFalseMarket.itemUtility_of_lt (WithTop.coe_lt_top _)]
          exact WithBot.coe_le_coe.mpr (by norm_num [truthfulnessFalseMarket, μ, p])
        · rw [truthfulnessFalseMarket.itemUtility_of_lt (WithTop.coe_lt_top _)]
          exact WithBot.coe_le_coe.mpr (by norm_num [truthfulnessFalseMarket, μ, p])
      · have hlt3 : (p 3 : WithTop ℝ) < truthfulnessFalseMarket.maxPrice 1 3 :=
          WithTop.coe_lt_coe.mpr (by norm_num [p])
        rw [show μ 1 = 3 from rfl, truthfulnessFalseMarket.itemUtility_of_lt hlt3]
        rcases hfin4 j with rfl | rfl | rfl | rfl
        · rw [truthfulnessFalseMarket.itemUtility_of_lt (WithTop.coe_lt_top _)]
          exact WithBot.coe_le_coe.mpr (by norm_num [truthfulnessFalseMarket, p])
        · rw [truthfulnessFalseMarket.itemUtility_of_lt (WithTop.coe_lt_coe.mpr (by norm_num [p]))]
          exact WithBot.coe_le_coe.mpr (by norm_num [truthfulnessFalseMarket, p])
        · rw [truthfulnessFalseMarket.itemUtility_of_lt (WithTop.coe_lt_coe.mpr (by norm_num [p]))]
          exact WithBot.coe_le_coe.mpr (by norm_num [truthfulnessFalseMarket, p])
        · rw [truthfulnessFalseMarket.itemUtility_of_lt hlt3]
      · have hlt2 : (p 2 : WithTop ℝ) < truthfulnessFalseMarket.maxPrice 2 2 :=
          WithTop.coe_lt_coe.mpr (by norm_num [p])
        rw [show μ 2 = 2 from rfl, truthfulnessFalseMarket.itemUtility_of_lt hlt2]
        rcases hfin4 j with rfl | rfl | rfl | rfl
        · rw [truthfulnessFalseMarket.itemUtility_of_lt (WithTop.coe_lt_top _)]
          exact WithBot.coe_le_coe.mpr (by norm_num [truthfulnessFalseMarket, p])
        · rw [truthfulnessFalseMarket.itemUtility_of_lt (WithTop.coe_lt_coe.mpr (by norm_num [p]))]
          exact WithBot.coe_le_coe.mpr (by norm_num [truthfulnessFalseMarket, p])
        · rw [truthfulnessFalseMarket.itemUtility_of_lt hlt2]
        · rw [truthfulnessFalseMarket.itemUtility_of_lt (WithTop.coe_lt_coe.mpr (by norm_num [p]))]
          exact WithBot.coe_le_coe.mpr (by norm_num [truthfulnessFalseMarket, p])
  refine ⟨hstab, fun μ' p' hs' i ↦ ?_⟩
  have hpd' : p' 0 = 0 := hs'.price_dummy
  have hp0' : ∀ j, 0 ≤ p' j := hs'.price_nonneg
  have hmatch' := (Market.isMatching_iff _).mp hs'.isMatching
  have hp2_ge : 1 ≤ p' 2 := by
    by_contra hlt2
    push Not at hlt2
    have hlt2_m1 : (p' 2 : WithTop ℝ) < truthfulnessFalseMarket.maxPrice 1 2 :=
      WithTop.coe_lt_coe.mpr (by linarith)
    have hlt2_m2 : (p' 2 : WithTop ℝ) < truthfulnessFalseMarket.maxPrice 2 2 :=
      WithTop.coe_lt_coe.mpr (by linarith)
    have h1_eq : μ' 1 = 2 := by
      have hst1 := hs'.val_sub_le (i := 1) (j := 2) hlt2_m1
      rcases hfin4 (μ' 1) with h | h | h | h
      · rw [h, hpd'] at hst1; norm_num [truthfulnessFalseMarket] at hst1; linarith
      · rw [h] at hst1; norm_num [truthfulnessFalseMarket] at hst1; linarith [hp0' 1]
      · exact h
      · rw [h] at hst1; norm_num [truthfulnessFalseMarket] at hst1; linarith [hp0' 3]
    have h2_eq : μ' 2 = 2 := by
      have hst2 := hs'.val_sub_le (i := 2) (j := 2) hlt2_m2
      rcases hfin4 (μ' 2) with h | h | h | h
      · rw [h, hpd'] at hst2; norm_num [truthfulnessFalseMarket] at hst2; linarith
      · rw [h] at hst2; norm_num [truthfulnessFalseMarket] at hst2; linarith [hp0' 1]
      · exact h
      · rw [h] at hst2; norm_num [truthfulnessFalseMarket] at hst2; linarith [hp0' 3]
    exact absurd (hmatch' (h1_eq.trans h2_eq.symm) (by simp [truthfulnessFalseMarket, h1_eq]))
      (by decide)
  have hp_le : ∀ j, p j ≤ p' j := by
    intro j; rcases hfin4 j with rfl | rfl | rfl | rfl
    · rw [hpd']
    · exact hp0' 1
    · exact hp2_ge
    · exact hp0' 3
  have hlt_m : (p (μ' i) : WithTop ℝ) < truthfulnessFalseMarket.maxPrice i (μ' i) :=
    lt_of_le_of_lt (WithTop.coe_le_coe.mpr (hp_le (μ' i))) (hs'.lt_maxPrice i)
  rw [hs'.toIsFeasible.bidderUtility_eq i, hstab.toIsFeasible.bidderUtility_eq i]
  refine WithBot.coe_le_coe.mpr ?_
  have hst := hstab.val_sub_le hlt_m
  linarith [hp_le (μ' i)]

/-- **Section 7 Impossibility Result** (`main.tex:400`): no mechanism that outputs a
bidder-optimal matching can be truthful, even on markets with zero reserve prices and distinct
per-bidder maximum prices, and even when only one bidder misreports a single item's valuation. -/
theorem no_bidderOptimal_mechanism_truthful
    (alg : Market (Fin 3) (Fin 4) → (Fin 3 → Fin 4) × (Fin 4 → ℝ))
    (halg : ∀ M : Market (Fin 3) (Fin 4),
      M.HasZeroReserves ∧ M.HasDistinctPerBidderMaxPrices →
      M.IsBidderOptimal (alg M).1 (alg M).2) :
    ¬ IsTruthfulOn (fun M ↦ M.HasZeroReserves ∧ M.HasDistinctPerBidderMaxPrices) alg := by
  intro htruth
  have hfin4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  rw [isTruthfulOn_iff] at htruth
  have hoptT := halg truthfulnessTrueMarket truthfulnessTrueMarket_hypotheses
  have hoptF := halg truthfulnessFalseMarket truthfulnessFalseMarket_hypotheses
  have htr := htruth 1 truthfulnessTrueMarket truthfulnessFalseMarket
    truthfulnessTrueMarket_hypotheses truthfulnessFalseMarket_hypotheses
    rfl rfl
    (fun k hk j ↦ by fin_cases k <;> fin_cases j <;> simp_all [truthfulnessTrueMarket,
      truthfulnessFalseMarket])
    (fun _ _ _ ↦ rfl)
  have hu_true : truthfulnessTrueMarket.itemUtility (alg truthfulnessTrueMarket).2 1
      ((alg truthfulnessTrueMarket).1 1) = ((2 : ℝ) : WithBot ℝ) := by
    rw [← truthfulnessTrueMarket.bidderUtility_eq_itemUtility hoptT.price_dummy 1]
    have heq := le_antisymm
      (truthfulnessTrueMarket_bidderOptimal.optimal _ _ hoptT.toIsStable 1)
      (hoptT.optimal _ _ truthfulnessTrueMarket_bidderOptimal.toIsStable 1)
    rw [heq, truthfulnessTrueMarket_bidderOptimal.toIsFeasible.bidderUtility_eq 1]
    norm_num [truthfulnessTrueMarket]
  have hu_false : truthfulnessFalseMarket.bidderUtility (alg truthfulnessFalseMarket).1
      (alg truthfulnessFalseMarket).2 1 = ((4 : ℝ) : WithBot ℝ) := by
    have heq := le_antisymm
      (truthfulnessFalseMarket_bidderOptimal.optimal _ _ hoptF.toIsStable 1)
      (hoptF.optimal _ _ truthfulnessFalseMarket_bidderOptimal.toIsStable 1)
    rw [heq, truthfulnessFalseMarket_bidderOptimal.toIsFeasible.bidderUtility_eq 1]
    norm_num [truthfulnessFalseMarket]
  rw [hoptF.toIsFeasible.bidderUtility_eq 1] at hu_false
  have hu_falseR : truthfulnessFalseMarket.val 1 ((alg truthfulnessFalseMarket).1 1) -
      (alg truthfulnessFalseMarket).2 ((alg truthfulnessFalseMarket).1 1) = 4 :=
    WithBot.coe_injective hu_false
  have hne1 : (alg truthfulnessFalseMarket).1 1 ≠ 1 := by
    intro h1
    rw [h1] at hu_falseR
    have hv11 : truthfulnessFalseMarket.val 1 1 = 0 := rfl
    rw [hv11] at hu_falseR
    have hp := hoptF.price_nonneg 1
    linarith
  have hsame_val : truthfulnessTrueMarket.val 1 ((alg truthfulnessFalseMarket).1 1) =
      truthfulnessFalseMarket.val 1 ((alg truthfulnessFalseMarket).1 1) := by
    rcases hfin4 ((alg truthfulnessFalseMarket).1 1) with h | h | h | h
    · rw [h]; rfl
    · exact absurd h hne1
    · rw [h]; rfl
    · rw [h]; rfl
  have hlt_m : ((alg truthfulnessFalseMarket).2 ((alg truthfulnessFalseMarket).1 1) : WithTop ℝ) <
      truthfulnessTrueMarket.maxPrice 1 ((alg truthfulnessFalseMarket).1 1) :=
    hoptF.lt_maxPrice 1
  have hu_dev : truthfulnessTrueMarket.itemUtility (alg truthfulnessFalseMarket).2 1
      ((alg truthfulnessFalseMarket).1 1) = ((4 : ℝ) : WithBot ℝ) := by
    rw [truthfulnessTrueMarket.itemUtility_of_lt hlt_m, hsame_val, hu_falseR]
  rw [hu_dev, hu_true] at htr
  have h42 := WithBot.coe_le_coe.mp htr
  norm_num at h42

end Papers.arxiv_0912_1934
