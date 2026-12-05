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

public import Papers.arxiv_0912_1934.Existence

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Motivation Examples (Section 3 of `arXiv:0912.1934`)

Formalizes Examples 1 and 2 of Section 3 (`main.tex:130–166`) of Paul Dütting, Monika Henzinger,
and Ingmar Weber, *Sponsored Search, Market Equilibria, and the Hungarian Method*
(`arXiv:0912.1934`), illustrating why relaxed stability (Aggarwal et al. 2009) does not guarantee
the existence of a bidder-optimal matching outside general position, whereas stability does.

## Main results

* `Papers.arxiv_0912_1934.example1_relaxedStable_not_stable`: stability is strictly stronger
  than relaxed stability (`main.tex:132`).
* `Papers.arxiv_0912_1934.example1_no_bidderOptimal_relaxedStable`: no bidder-optimal
  relaxed-stable matching exists in Example 1 (`main.tex:138`).
* `Papers.arxiv_0912_1934.example1_bidderOptimal_stable`: explicit bidder-optimal stable
  matching for Example 1 (`main.tex:164`).
* `Papers.arxiv_0912_1934.example2_no_bidderOptimal_weaklyRelaxedStable`: no bidder-optimal
  weakly-relaxed-stable matching exists in Example 2 (`main.tex:141`).
* `Papers.arxiv_0912_1934.example2_bidderOptimal_stable`: explicit bidder-optimal stable
  matching for Example 2 (`main.tex:165`).
-/

public section

namespace Papers.arxiv_0912_1934

/-- **Example 1** from Section 3 (`main.tex:138`): 3 bidders (`Fin 3`) and 2 non-dummy items
plus dummy `0` (`Fin 3`), with `v_{1,1} = 1, v_{2,1} = 4, v_{2,2} = 4, v_{3,2} = 1`,
`r_{2,1} = r_{2,2} = 2`, and `m = ∞`. -/
def example1Market : Market (Fin 3) (Fin 3) where
  dummy := 0
  val i j := match i, j with
    | 0, 1 => 1
    | 1, 1 => 4
    | 1, 2 => 4
    | 2, 2 => 1
    | _, _ => 0
  reserve i j := match i, j with
    | 1, 1 => 2
    | 1, 2 => 2
    | _, _ => 0
  maxPrice _ _ := ⊤
  val_dummy i := by fin_cases i <;> rfl
  reserve_dummy i := by fin_cases i <;> rfl
  maxPrice_dummy _ := rfl

/-- In Example 1, `μ₁ = {(0,1), (1,2), (2,0)}` with `p₁ = (0, 0, 2)` is relaxed stable
(giving bidder 0 utility `1`) and is NOT stable (`main.tex:132, 138`). -/
theorem example1_relaxedStable_not_stable :
    let μ₁ : Fin 3 → Fin 3 := fun i ↦ match i with | 0 => 1 | 1 => 2 | 2 => 0
    let p₁ : Fin 3 → ℝ := fun j ↦ match j with | 0 => 0 | 1 => 0 | 2 => 2
    example1Market.IsRelaxedStable μ₁ p₁ ∧ ¬ example1Market.IsStable μ₁ p₁ := by
  intro μ₁ p₁
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have hpd : p₁ example1Market.dummy = 0 := rfl
  have hrel : example1Market.IsRelaxedStable μ₁ p₁ := by
    refine ⟨⟨(Market.isMatching_iff _).mpr ?_, ?_, hpd, ?_, ?_,
      fun _ ↦ WithTop.coe_lt_top _⟩, ?_⟩
    · intro i₁ i₂ heq hne
      rcases hfin3 i₁ with rfl | rfl | rfl <;> rcases hfin3 i₂ with rfl | rfl | rfl <;>
        simp_all [μ₁, example1Market]
    · intro i
      rw [example1Market.bidderUtility_eq_itemUtility hpd i,
        example1Market.itemUtility_of_lt (WithTop.coe_lt_top _)]
      rcases hfin3 i with rfl | rfl | rfl <;>
        exact WithBot.coe_le_coe.mpr (by norm_num [example1Market, μ₁, p₁])
    · intro j; rcases hfin3 j with rfl | rfl | rfl <;> norm_num [p₁]
    · intro i; rcases hfin3 i with rfl | rfl | rfl <;> norm_num [example1Market, μ₁, p₁]
    · intro i j _
      rw [example1Market.bidderUtility_eq_itemUtility hpd i,
        example1Market.itemUtility_of_lt (WithTop.coe_lt_top _)]
      refine WithBot.coe_le_coe.mpr ?_
      rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl <;>
        norm_num [example1Market, μ₁, p₁]
  refine ⟨hrel, fun hstab ↦ ?_⟩
  have h := hstab.val_sub_le (i := 1) (j := 1) (WithTop.coe_lt_top _)
  norm_num [example1Market, μ₁, p₁] at h

/-- In **Example 1** (`main.tex:138`), no bidder-optimal relaxed-stable matching exists. -/
theorem example1_no_bidderOptimal_relaxedStable :
    ¬ ∃ (μ : Fin 3 → Fin 3) (p : Fin 3 → ℝ),
      example1Market.IsRelaxedStable μ p ∧
      ∀ μ' p', example1Market.IsRelaxedStable μ' p' →
        ∀ i, example1Market.bidderUtility μ' p' i ≤ example1Market.bidderUtility μ p i := by
  rintro ⟨μ, p, hrel, hopt⟩
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  let μ₁ : Fin 3 → Fin 3 := fun i ↦ match i with | 0 => 1 | 1 => 2 | 2 => 0
  let p₁ : Fin 3 → ℝ := fun j ↦ match j with | 0 => 0 | 1 => 0 | 2 => 2
  let μ₂ : Fin 3 → Fin 3 := fun i ↦ match i with | 0 => 0 | 1 => 1 | 2 => 2
  let p₂ : Fin 3 → ℝ := fun j ↦ match j with | 0 => 0 | 1 => 2 | 2 => 0
  have hrel₁ : example1Market.IsRelaxedStable μ₁ p₁ := example1_relaxedStable_not_stable.1
  have hrel₂ : example1Market.IsRelaxedStable μ₂ p₂ := by
    refine ⟨⟨(Market.isMatching_iff _).mpr ?_, ?_, rfl, ?_, ?_,
      fun _ ↦ WithTop.coe_lt_top _⟩, ?_⟩
    · intro i₁ i₂ heq hne
      rcases hfin3 i₁ with rfl | rfl | rfl <;> rcases hfin3 i₂ with rfl | rfl | rfl <;>
        simp_all [μ₂, example1Market]
    · intro i
      rw [example1Market.bidderUtility_eq_itemUtility rfl i,
        example1Market.itemUtility_of_lt (WithTop.coe_lt_top _)]
      rcases hfin3 i with rfl | rfl | rfl <;>
        exact WithBot.coe_le_coe.mpr (by norm_num [example1Market, μ₂, p₂])
    · intro j; rcases hfin3 j with rfl | rfl | rfl <;> norm_num [p₂]
    · intro i; rcases hfin3 i with rfl | rfl | rfl <;> norm_num [example1Market, μ₂, p₂]
    · intro i j _
      rw [example1Market.bidderUtility_eq_itemUtility rfl i,
        example1Market.itemUtility_of_lt (WithTop.coe_lt_top _)]
      refine WithBot.coe_le_coe.mpr ?_
      rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl <;>
        norm_num [example1Market, μ₂, p₂]
  have hu0 : (1 : ℝ) ≤ example1Market.val 0 (μ 0) - p (μ 0) := by
    have h := hopt μ₁ p₁ hrel₁ 0
    rw [hrel₁.toIsFeasible.bidderUtility_eq 0, hrel.toIsFeasible.bidderUtility_eq 0] at h
    have hR := WithBot.coe_le_coe.mp h
    norm_num [example1Market, μ₁, p₁] at hR
    exact hR
  have hu2 : (1 : ℝ) ≤ example1Market.val 2 (μ 2) - p (μ 2) := by
    have h := hopt μ₂ p₂ hrel₂ 2
    rw [hrel₂.toIsFeasible.bidderUtility_eq 2, hrel.toIsFeasible.bidderUtility_eq 2] at h
    have hR := WithBot.coe_le_coe.mp h
    norm_num [example1Market, μ₂, p₂] at hR
    exact hR
  have hpd : p 0 = 0 := hrel.price_dummy
  have hmatch := (Market.isMatching_iff _).mp hrel.isMatching
  have hμ0 : μ 0 = 1 := by
    have hp := hrel.price_nonneg (μ 0)
    rcases hfin3 (μ 0) with h | h | h
    · rw [h, hpd] at hu0; norm_num [example1Market] at hu0
    · exact h
    · rw [h] at hu0 hp; norm_num [example1Market] at hu0; linarith
  have hμ2 : μ 2 = 2 := by
    have hp := hrel.price_nonneg (μ 2)
    rcases hfin3 (μ 2) with h | h | h
    · rw [h, hpd] at hu2; norm_num [example1Market] at hu2
    · rw [h] at hu2 hp; norm_num [example1Market] at hu2; linarith
    · exact h
  have hμ1 : μ 1 = 0 := by
    rcases hfin3 (μ 1) with h | h | h
    · exact h
    · exact absurd (hmatch (h.trans hμ0.symm) (by simp [example1Market, h])) (by decide)
    · exact absurd (hmatch (h.trans hμ2.symm) (by simp [example1Market, h])) (by decide)
  have hp1 : p 1 = 0 := by
    have hp := hrel.price_nonneg 1
    rw [hμ0] at hu0
    norm_num [example1Market] at hu0
    linarith
  have hbad := hrel.relaxed_stable 1 1 (WithTop.coe_lt_top _)
  rw [hrel.toIsFeasible.bidderUtility_eq 1, hμ1, hp1] at hbad
  have hbadR := WithBot.coe_le_coe.mp hbad
  norm_num [example1Market, hpd] at hbadR

/-- In **Example 1** (`main.tex:164`), under our notion of stability,
`μ = {(1, 1), (0, 0), (2, 0)}` with `p = (0, 2, 2)` is bidder optimal. -/
theorem example1_bidderOptimal_stable :
    let μ : Fin 3 → Fin 3 := fun i ↦ match i with | 0 => 0 | 1 => 1 | 2 => 0
    let p : Fin 3 → ℝ := fun j ↦ match j with | 0 => 0 | 1 => 2 | 2 => 2
    example1Market.IsBidderOptimal μ p := by
  intro μ p
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have hstab : example1Market.IsStable μ p := by
    rw [example1Market.isStable_iff_feasibleFirstChoice rfl
      (by intro j; rcases hfin3 j with rfl | rfl | rfl <;> norm_num [p]), Market.isMatching_iff]
    refine ⟨?_, fun i ↦ (Market.feasibleFirstChoice_iff _).mpr ⟨(Market.firstChoice_iff _).mpr
      fun j' ↦ ?_, by rcases hfin3 i with rfl | rfl | rfl <;>
        norm_num [example1Market, μ, p]⟩⟩
    · intro i₁ i₂ heq hne
      rcases hfin3 i₁ with rfl | rfl | rfl <;> rcases hfin3 i₂ with rfl | rfl | rfl <;>
        simp_all [μ, example1Market]
    · rw [example1Market.itemUtility_of_lt (WithTop.coe_lt_top _),
        example1Market.itemUtility_of_lt (WithTop.coe_lt_top _)]
      refine WithBot.coe_le_coe.mpr ?_
      rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j' with rfl | rfl | rfl <;>
        norm_num [example1Market, μ, p]
  refine example1Market.isBidderOptimal_of_min_prices hstab fun μ' p' hs' j ↦ ?_
  have hpd' : p' 0 = 0 := hs'.price_dummy
  rcases hfin3 j with rfl | rfl | rfl
  · change p 0 ≤ p' 0; rw [hpd']
  · by_contra hlt
    push Not at hlt
    have hst := hs'.val_sub_le (i := 1) (j := 1) (WithTop.coe_lt_top _)
    have hr := hs'.reserve_le 1
    rcases hfin3 (μ' 1) with h | h | h <;> rw [h] at hst hr <;>
      norm_num [example1Market, p] at hst hr hlt <;> linarith
  · by_contra hlt
    push Not at hlt
    have hst := hs'.val_sub_le (i := 1) (j := 2) (WithTop.coe_lt_top _)
    have hr := hs'.reserve_le 1
    rcases hfin3 (μ' 1) with h | h | h <;> rw [h] at hst hr <;>
      norm_num [example1Market, p] at hst hr hlt <;> linarith

/-- **Example 2** from Section 3 (`main.tex:141`): 2 bidders (`Fin 2`) and 1 non-dummy item `1`
plus dummy `0` (`Fin 2`), with `v_{0,1} = v_{1,1} = 10`, `r = 0`, and `m_{0,1} = m_{1,1} = 5`. -/
def example2Market : Market (Fin 2) (Fin 2) where
  dummy := 0
  val _ j := match j with | 0 => 0 | 1 => 10
  reserve _ _ := 0
  maxPrice _ j := match j with | 0 => ⊤ | 1 => (5 : ℝ)
  val_dummy _ := rfl
  reserve_dummy _ := rfl
  maxPrice_dummy _ := rfl

/-- In **Example 2** (`main.tex:141`), under Aggarwal et al.'s inclusive maximum-price
relaxed stability, no bidder-optimal matching exists. -/
theorem example2_no_bidderOptimal_weaklyRelaxedStable :
    ¬ ∃ (μ : Fin 2 → Fin 2) (p : Fin 2 → ℝ),
      example2Market.IsWeaklyRelaxedStable μ p ∧
      ∀ μ' p', example2Market.IsWeaklyRelaxedStable μ' p' →
        ∀ i, example2Market.val i (μ' i) - p' (μ' i) ≤ example2Market.val i (μ i) - p (μ i) := by
  rintro ⟨μ, p, hrel, hopt⟩
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  let μ₁ : Fin 2 → Fin 2 := fun i ↦ match i with | 0 => 1 | 1 => 0
  let μ₂ : Fin 2 → Fin 2 := fun i ↦ match i with | 0 => 0 | 1 => 1
  let p₅ : Fin 2 → ℝ := fun j ↦ match j with | 0 => 0 | 1 => 5
  have hrel₁ : example2Market.IsWeaklyRelaxedStable μ₁ p₅ := by
    refine ⟨⟨(Market.isMatching_iff _).mpr ?_, ?_, rfl, ?_, ?_, ?_⟩, ?_⟩
    · intro i₁ i₂ heq hne
      rcases hfin2 i₁ with rfl | rfl <;> rcases hfin2 i₂ with rfl | rfl <;>
        simp_all [μ₁, example2Market]
    · intro i; rcases hfin2 i with rfl | rfl <;> norm_num [example2Market, μ₁, p₅]
    · intro j; rcases hfin2 j with rfl | rfl <;> norm_num [p₅]
    · intro i; rcases hfin2 i with rfl | rfl <;> norm_num [example2Market, μ₁, p₅]
    · intro i; rcases hfin2 i with rfl | rfl <;> simp [example2Market, μ₁, p₅]
    · intro i j hlt
      rcases hfin2 j with rfl | rfl
      · rcases hfin2 i with rfl | rfl <;> norm_num [example2Market, μ₁, p₅]
      · simp [example2Market, p₅] at hlt
  have hrel₂ : example2Market.IsWeaklyRelaxedStable μ₂ p₅ := by
    refine ⟨⟨(Market.isMatching_iff _).mpr ?_, ?_, rfl, ?_, ?_, ?_⟩, ?_⟩
    · intro i₁ i₂ heq hne
      rcases hfin2 i₁ with rfl | rfl <;> rcases hfin2 i₂ with rfl | rfl <;>
        simp_all [μ₂, example2Market]
    · intro i; rcases hfin2 i with rfl | rfl <;> norm_num [example2Market, μ₂, p₅]
    · intro j; rcases hfin2 j with rfl | rfl <;> norm_num [p₅]
    · intro i; rcases hfin2 i with rfl | rfl <;> norm_num [example2Market, μ₂, p₅]
    · intro i; rcases hfin2 i with rfl | rfl <;> simp [example2Market, μ₂, p₅]
    · intro i j hlt
      rcases hfin2 j with rfl | rfl
      · rcases hfin2 i with rfl | rfl <;> norm_num [example2Market, μ₂, p₅]
      · simp [example2Market, p₅] at hlt
  have hu0 := hopt μ₁ p₅ hrel₁ 0
  have hu1 := hopt μ₂ p₅ hrel₂ 1
  have hpd : p 0 = 0 := hrel.price_dummy
  have hmatch := (Market.isMatching_iff _).mp hrel.isMatching
  have hμ0 : μ 0 = 1 := by
    rcases hfin2 (μ 0) with h | h
    · rw [h, hpd] at hu0; norm_num [example2Market, μ₁, p₅] at hu0
    · exact h
  have hμ1 : μ 1 = 1 := by
    rcases hfin2 (μ 1) with h | h
    · rw [h, hpd] at hu1; norm_num [example2Market, μ₂, p₅] at hu1
    · exact h
  exact absurd (hmatch (hμ0.trans hμ1.symm) (by simp [example2Market, hμ0])) (by decide)

/-- In **Example 2** (`main.tex:165`), under our notion of stability,
matching both bidders to the dummy item at `p = (0, 5)` is bidder optimal. -/
theorem example2_bidderOptimal_stable :
    let μ : Fin 2 → Fin 2 := fun _ ↦ 0
    let p : Fin 2 → ℝ := fun j ↦ match j with | 0 => 0 | 1 => 5
    example2Market.IsBidderOptimal μ p := by
  intro μ p
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  have hpd : p example2Market.dummy = 0 := rfl
  have hstab : example2Market.IsStable μ p := by
    rw [example2Market.isStable_iff_feasibleFirstChoice hpd
      (by intro j; rcases hfin2 j with rfl | rfl <;> norm_num [p])]
    refine ⟨example2Market.isMatching_const_dummy, fun i ↦ ?_⟩
    rw [example2Market.feasibleFirstChoice_iff, example2Market.firstChoice_iff]
    refine ⟨fun j' ↦ ?_, by dsimp only [μ]; norm_num [example2Market, p]⟩
    change example2Market.itemUtility p i j' ≤ example2Market.itemUtility p i example2Market.dummy
    rw [example2Market.itemUtility_dummy hpd i]
    rcases hfin2 j' with rfl | rfl
    · rw [example2Market.itemUtility_of_lt (WithTop.coe_lt_top _)]
      exact WithBot.coe_le_coe.mpr (by norm_num [example2Market, p])
    · rw [example2Market.itemUtility_of_le (by simp [example2Market, p])]
      exact bot_le
  refine example2Market.isBidderOptimal_of_min_prices hstab fun μ' p' hs' j ↦ ?_
  have hpd' : p' 0 = 0 := hs'.price_dummy
  rcases hfin2 j with rfl | rfl
  · change p 0 ≤ p' 0; rw [hpd']
  · by_contra hlt
    push Not at hlt
    have hlt5 : (p' 1 : WithTop ℝ) < example2Market.maxPrice 0 1 :=
      WithTop.coe_lt_coe.mpr (by simpa [p] using hlt)
    have hlt5' : (p' 1 : WithTop ℝ) < example2Market.maxPrice 1 1 := hlt5
    have h0 := hs'.val_sub_le (i := 0) (j := 1) hlt5
    have h1 := hs'.val_sub_le (i := 1) (j := 1) hlt5'
    have hmatch := (Market.isMatching_iff _).mp hs'.isMatching
    have hμ0 : μ' 0 = 1 := by
      rcases hfin2 (μ' 0) with h | h
      · rw [h, hpd'] at h0; norm_num [example2Market, p] at h0 hlt; linarith
      · exact h
    have hμ1 : μ' 1 = 1 := by
      rcases hfin2 (μ' 1) with h | h
      · rw [h, hpd'] at h1; norm_num [example2Market, p] at h1 hlt; linarith
      · exact h
    exact absurd (hmatch (hμ0.trans hμ1.symm) (by simp [example2Market, hμ0])) (by decide)

end Papers.arxiv_0912_1934
