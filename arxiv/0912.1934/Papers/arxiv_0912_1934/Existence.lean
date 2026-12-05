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
public import Mathlib.Data.Finset.Card

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Existence of Bidder-Optimal Matchings, Hall Characterization, Overdemand, and Motivation Examples

Formalizes Sections 3 and 6 of Paul Dütting, Monika Henzinger, and Ingmar Weber,
*Sponsored Search, Market Equilibria, and the Hungarian Method* (`arXiv:0912.1934`).

## Main results

* `Papers.arxiv_0912_1934.Market.isBidderOptimal_of_min_prices`: Lemma 1
  (`lem:smallest=optimal`, `main.tex:331–333`).
* `Papers.arxiv_0912_1934.Market.exists_stable_min_prices`, `exists_minPrice_stable`,
  `exists_bidderOptimal`: unconditional existence of a minimum-price and bidder-optimal stable
  matching for every finite sponsored search market (`main.tex:164`), without general-position or
  reserve-price restrictions.
* `Papers.arxiv_0912_1934.Market.exists_stable_at_prices_iff_no_strictlyOverdemanded`:
  Hall's Theorem characterization of stable-matching existence at fixed prices (`main.tex:326`),
  alongside counterexamples to the unguarded literal phrasing omitting `j₀ ∉ S` and `T ≠ ∅`.
* `Papers.arxiv_0912_1934.Market.overdemand_price_lower_bound`: repaired Lemma 2
  (`lem:overdemand`, `main.tex:340–342`) with `j₀ ∉ S` and `p_j < m_{i,j}` (for both the sharper
  out-of-`F_p(T)` step `delta` and the pair-level step `deltaPair`), plus the counterexample
  `overdemand_literal_dummy_counterexample` when `j₀ ∈ S`.
-/

public section

namespace Papers.arxiv_0912_1934

namespace Market

private theorem lt_finset_inf {α : Type*} (s : Finset α) (f : α → WithTop ℝ)
    {c : ℝ} (hf : ∀ a ∈ s, (c : WithTop ℝ) < f a) :
    (c : WithTop ℝ) < s.inf f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.inf_insert]
    exact lt_min (hf a (Finset.mem_insert_self a t))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

section Lemma1AndLattice

variable {I J : Type*}

/-- **Lemma 1** (`lem:smallest=optimal`, `main.tex:331–333`): if `(μ, p)` is stable and
`p j ≤ p' j` for all items `j` and all stable matchings `(μ', p')`, then `(μ, p)` is
bidder optimal. -/
theorem isBidderOptimal_of_min_prices {M : Market I J} {μ : I → J} {p : J → ℝ}
    (hs : M.IsStable μ p)
    (hmin : ∀ μ' p', M.IsStable μ' p' → ∀ j, p j ≤ p' j) :
    M.IsBidderOptimal μ p where
  toIsStable := hs
  optimal μ' p' hs' i := by
    have hle : p (μ' i) ≤ p' (μ' i) := hmin μ' p' hs' (μ' i)
    have hlt : (p (μ' i) : WithTop ℝ) < M.maxPrice i (μ' i) :=
      lt_of_le_of_lt (WithTop.coe_le_coe.mpr hle) (hs'.lt_maxPrice i)
    rw [hs'.toIsFeasible.bidderUtility_eq i, hs.toIsFeasible.bidderUtility_eq i]
    refine WithBot.coe_le_coe.mpr ?_
    have hst := hs.val_sub_le hlt
    linarith

/-- Bidder-optimal utilities are uniquely determined across all bidder-optimal matchings
(`main.tex:400`). -/
theorem IsBidderOptimal.utility_eq {M : Market I J} {μ₁ μ₂ : I → J} {p₁ p₂ : J → ℝ}
    (h₁ : M.IsBidderOptimal μ₁ p₁) (h₂ : M.IsBidderOptimal μ₂ p₂) (i : I) :
    M.bidderUtility μ₁ p₁ i = M.bidderUtility μ₂ p₂ i :=
  le_antisymm (h₂.optimal μ₁ p₁ h₁.toIsStable i) (h₁.optimal μ₂ p₂ h₂.toIsStable i)

/-- Every finite sponsored search market admits a trivial stable matching in which all bidders
are matched to the dummy item at sufficiently high non-dummy item prices. -/
theorem exists_stable_trivial [Finite I] (M : Market I J) :
    ∃ (μ : I → J) (p : J → ℝ), M.IsStable μ p := by
  classical
  have := Fintype.ofFinite I
  let p : J → ℝ := fun j ↦
    if j = M.dummy then 0
    else Finset.univ.fold max (0 : ℝ) fun i : I ↦ max (M.val i j) (M.reserve i j)
  refine ⟨fun _ ↦ M.dummy, p, ?_⟩
  have hpd : p M.dummy = 0 := by simp [p]
  have hp0 : ∀ j, 0 ≤ p j := by
    intro j
    by_cases hj : j = M.dummy
    · simp [p, hj]
    · simp only [p, hj, ↓reduceIte]
      have hfold : ∀ s : Finset I,
          (0 : ℝ) ≤ s.fold max (0 : ℝ) fun i : I ↦ max (M.val i j) (M.reserve i j) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
          rw [Finset.fold_insert ha]
          exact le_max_of_le_right ih
      exact hfold Finset.univ
  have hv_le : ∀ i j, j ≠ M.dummy → M.val i j ≤ p j := by
    intro i j hj
    simp only [p, hj, ↓reduceIte]
    have hfold : ∀ s : Finset I, i ∈ s →
        max (M.val i j) (M.reserve i j) ≤
          s.fold max (0 : ℝ) (fun k : I ↦ max (M.val k j) (M.reserve k j)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro h; exact absurd h (Finset.notMem_empty _)
      | insert a t ha ih =>
        intro hmem
        rw [Finset.fold_insert ha]
        rcases Finset.mem_insert.mp hmem with rfl | ht
        · exact le_max_left _ _
        · exact le_max_of_le_right (ih ht)
    exact le_trans (le_max_left _ _) (hfold Finset.univ (Finset.mem_univ i))
  rw [M.isStable_iff_feasibleFirstChoice hpd hp0]
  refine ⟨M.isMatching_const_dummy, fun i ↦ ?_⟩
  rw [M.feasibleFirstChoice_iff, M.firstChoice_iff]
  refine ⟨fun j' ↦ ?_, by rw [M.reserve_dummy, hpd]⟩
  rw [M.itemUtility_dummy hpd i]
  by_cases hj' : j' = M.dummy
  · rw [hj', M.itemUtility_dummy hpd i]
  · by_cases hlt : (p j' : WithTop ℝ) < M.maxPrice i j'
    · rw [M.itemUtility_of_lt hlt]
      exact WithBot.coe_le_coe.mpr (by linarith [hv_le i j' hj'])
    · rw [M.itemUtility_of_le (not_lt.mp hlt)]
      exact bot_le

/-- Coordinatewise minimum of two stable price vectors is again a stable price vector,
yielding the coordinatewise maximum of bidder utilities. -/
theorem exists_stable_min_prices (M : Market I J) {μ₁ μ₂ : I → J} {p₁ p₂ : J → ℝ}
    (hs₁ : M.IsStable μ₁ p₁) (hs₂ : M.IsStable μ₂ p₂) :
    ∃ μ : I → J, M.IsStable μ (fun j ↦ min (p₁ j) (p₂ j)) ∧
      ∀ i, M.bidderUtility μ (fun j ↦ min (p₁ j) (p₂ j)) i =
        max (M.bidderUtility μ₁ p₁ i) (M.bidderUtility μ₂ p₂ i) := by
  classical
  let p : J → ℝ := fun j ↦ min (p₁ j) (p₂ j)
  let μ : I → J := fun i ↦
    if M.bidderUtility μ₂ p₂ i < M.bidderUtility μ₁ p₁ i then μ₁ i else μ₂ i
  have hpd : p M.dummy = 0 := by simp [p, hs₁.price_dummy, hs₂.price_dummy]
  have hp0 : ∀ j, 0 ≤ p j := fun j ↦ le_min (hs₁.price_nonneg j) (hs₂.price_nonneg j)
  have hm₁ := (M.isMatching_iff).mp hs₁.isMatching
  have hm₂ := (M.isMatching_iff).mp hs₂.isMatching
  -- Key property 1: if u₁ i > u₂ i, then p₁ (μ₁ i) < p₂ (μ₁ i).
  have hgt_lt : ∀ i, M.bidderUtility μ₂ p₂ i < M.bidderUtility μ₁ p₁ i →
      p₁ (μ₁ i) < p₂ (μ₁ i) := by
    intro i hlt
    have hu1 := hs₁.toIsFeasible.bidderUtility_eq i
    have hu2 := hs₂.toIsFeasible.bidderUtility_eq i
    rw [hu1, hu2] at hlt
    have hltR : M.val i (μ₂ i) - p₂ (μ₂ i) < M.val i (μ₁ i) - p₁ (μ₁ i) :=
      WithBot.coe_lt_coe.mp hlt
    by_cases hm : (p₂ (μ₁ i) : WithTop ℝ) < M.maxPrice i (μ₁ i)
    · have hst2 := hs₂.val_sub_le hm
      linarith
    · have hge : M.maxPrice i (μ₁ i) ≤ (p₂ (μ₁ i) : WithTop ℝ) := not_lt.mp hm
      have hlt1 : (p₁ (μ₁ i) : WithTop ℝ) < (p₂ (μ₁ i) : WithTop ℝ) :=
        lt_of_lt_of_le (hs₁.lt_maxPrice i) hge
      exact WithTop.coe_lt_coe.mp hlt1
  -- Key property 2: if u₁ i ≤ u₂ i, then p₂ (μ₂ i) ≤ p₁ (μ₂ i).
  have hle_le : ∀ i, M.bidderUtility μ₁ p₁ i ≤ M.bidderUtility μ₂ p₂ i →
      p₂ (μ₂ i) ≤ p₁ (μ₂ i) := by
    intro i hle
    by_contra hlt
    push Not at hlt
    have hlt_top : (p₁ (μ₂ i) : WithTop ℝ) < M.maxPrice i (μ₂ i) :=
      lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hlt) (le_of_lt (hs₂.lt_maxPrice i))
    have hst1 := hs₁.val_sub_le hlt_top
    have hu1 := hs₁.toIsFeasible.bidderUtility_eq i
    have hu2 := hs₂.toIsFeasible.bidderUtility_eq i
    rw [hu1, hu2] at hle
    have hleR := WithBot.coe_le_coe.mp hle
    linarith
  have hmatch : M.IsMatching μ := by
    rw [M.isMatching_iff]
    intro i₁ i₂ heq hne
    by_cases h1 : M.bidderUtility μ₂ p₂ i₁ < M.bidderUtility μ₁ p₁ i₁ <;>
    by_cases h2 : M.bidderUtility μ₂ p₂ i₂ < M.bidderUtility μ₁ p₁ i₂
    · simp only [μ, h1, h2, ↓reduceIte] at heq hne
      exact hm₁ heq hne
    · simp only [μ, h1, h2, ↓reduceIte] at heq hne
      have hp1 : p₁ (μ₁ i₁) < p₂ (μ₁ i₁) := hgt_lt i₁ h1
      have hp2 : p₂ (μ₂ i₂) ≤ p₁ (μ₂ i₂) := hle_le i₂ (not_lt.mp h2)
      rw [← heq] at hp2
      linarith
    · simp only [μ, h1, h2, ↓reduceIte] at heq hne
      have hp1 : p₂ (μ₂ i₁) ≤ p₁ (μ₂ i₁) := hle_le i₁ (not_lt.mp h1)
      have hp2 : p₁ (μ₁ i₂) < p₂ (μ₁ i₂) := hgt_lt i₂ h2
      rw [heq] at hp1
      linarith
    · simp only [μ, h1, h2, ↓reduceIte] at heq hne
      exact hm₂ heq hne
  have hpμ : ∀ i,
      (M.bidderUtility μ₂ p₂ i < M.bidderUtility μ₁ p₁ i →
        μ i = μ₁ i ∧ p (μ i) = p₁ (μ₁ i)) ∧
      (¬ M.bidderUtility μ₂ p₂ i < M.bidderUtility μ₁ p₁ i →
        μ i = μ₂ i ∧ p (μ i) = p₂ (μ₂ i)) := by
    intro i
    constructor
    · intro h
      have hμ : μ i = μ₁ i := by simp [μ, h]
      refine ⟨hμ, ?_⟩
      simp only [p, hμ]
      exact min_eq_left (le_of_lt (hgt_lt i h))
    · intro h
      have hμ : μ i = μ₂ i := by simp [μ, h]
      refine ⟨hμ, ?_⟩
      simp only [p, hμ]
      exact min_eq_right (hle_le i (not_lt.mp h))
  have hut : ∀ i, M.bidderUtility μ p i =
      max (M.bidderUtility μ₁ p₁ i) (M.bidderUtility μ₂ p₂ i) := by
    intro i
    rw [M.bidderUtility_eq_itemUtility hpd i]
    by_cases h : M.bidderUtility μ₂ p₂ i < M.bidderUtility μ₁ p₁ i
    · obtain ⟨hμ, hpm⟩ := (hpμ i).1 h
      rw [max_eq_left (le_of_lt h), M.bidderUtility_eq_itemUtility hs₁.price_dummy i, hμ]
      exact M.itemUtility_congr_price (hμ ▸ hpm)
    · obtain ⟨hμ, hpm⟩ := (hpμ i).2 h
      rw [max_eq_right (not_lt.mp h), M.bidderUtility_eq_itemUtility hs₂.price_dummy i, hμ]
      exact M.itemUtility_congr_price (hμ ▸ hpm)
  refine ⟨μ, ?_, hut⟩
  refine ⟨⟨hmatch, ?_, hpd, hp0, ?_, ?_⟩, ?_⟩
  · intro i
    rw [hut i]
    exact le_trans (hs₁.utility_nonneg i) (le_max_left _ _)
  · intro i
    change M.reserve i (μ i) ≤ p (μ i)
    by_cases h : M.bidderUtility μ₂ p₂ i < M.bidderUtility μ₁ p₁ i
    · obtain ⟨hμ, hpm⟩ := (hpμ i).1 h
      rw [hpm, hμ]; exact hs₁.reserve_le i
    · obtain ⟨hμ, hpm⟩ := (hpμ i).2 h
      rw [hpm, hμ]; exact hs₂.reserve_le i
  · intro i
    change (p (μ i) : WithTop ℝ) < M.maxPrice i (μ i)
    by_cases h : M.bidderUtility μ₂ p₂ i < M.bidderUtility μ₁ p₁ i
    · obtain ⟨hμ, hpm⟩ := (hpμ i).1 h
      rw [hpm, hμ]; exact hs₁.lt_maxPrice i
    · obtain ⟨hμ, hpm⟩ := (hpμ i).2 h
      rw [hpm, hμ]; exact hs₂.lt_maxPrice i
  · intro i j
    change M.itemUtility p i j ≤ M.bidderUtility μ p i
    rw [hut i]
    by_cases hle : p₁ j ≤ p₂ j
    · have hpj : p j = p₁ j := min_eq_left hle
      rw [M.itemUtility_congr_price hpj]
      exact le_trans (hs₁.stable i j) (le_max_left _ _)
    · have hpj : p j = p₂ j := min_eq_right (le_of_lt (not_le.mp hle))
      rw [M.itemUtility_congr_price hpj]
      exact le_trans (hs₂.stable i j) (le_max_right _ _)

/-- Finite coordinatewise infimum of a nonempty family of stable price vectors is stable. -/
private theorem exists_stable_finset_inf {α : Type*} (M : Market I J)
    (s : Finset α) (hs : s.Nonempty) (pFam : α → J → ℝ)
    (hstab : ∀ a ∈ s, ∃ μ, M.IsStable μ (pFam a)) :
    ∃ (μ : I → J) (p : J → ℝ), M.IsStable μ p ∧ ∀ a ∈ s, ∀ j, p j ≤ pFam a j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a t ha ih =>
    by_cases ht : t.Nonempty
    · obtain ⟨μa, ha_stab⟩ := hstab a (Finset.mem_insert_self a t)
      obtain ⟨μt, pt, ht_stab, htle⟩ := ih ht (fun b hb ↦ hstab b (Finset.mem_insert_of_mem hb))
      obtain ⟨μ, hstab_min, _⟩ := M.exists_stable_min_prices ha_stab ht_stab
      refine ⟨μ, fun j ↦ min (pFam a j) (pt j), hstab_min, fun b hb j ↦ ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | hbt
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (htle b hbt j)
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht]
      obtain ⟨μa, ha_stab⟩ := hstab a (Finset.mem_insert_self a _)
      refine ⟨μa, pFam a, ha_stab, fun b hb j ↦ ?_⟩
      rw [Finset.mem_singleton.mp hb]

/-- Every finite sponsored search market admits a stable matching with coordinatewise minimum
prices among all stable matchings. -/
theorem exists_minPrice_stable [Finite I] [Finite J] (M : Market I J) :
    ∃ (μ : I → J) (p : J → ℝ), M.IsStable μ p ∧
      ∀ μ' p', M.IsStable μ' p' → ∀ j, p j ≤ p' j := by
  classical
  have := Fintype.ofFinite I
  have := Fintype.ofFinite J
  let S : Set (J → ℝ) := {p | ∃ μ, M.IsStable μ p}
  have hSne : S.Nonempty := by
    obtain ⟨μ, p, hs⟩ := M.exists_stable_trivial
    exact ⟨p, μ, hs⟩
  have hbdd : ∀ j, BddBelow ((fun p : J → ℝ ↦ p j) '' S) := by
    intro j
    refine ⟨0, ?_⟩
    rintro _ ⟨p, ⟨_, hs⟩, rfl⟩
    exact hs.price_nonneg j
  let pStar : J → ℝ := fun j ↦ sInf ((fun p : J → ℝ ↦ p j) '' S)
  have hpStar_le : ∀ μ' p', M.IsStable μ' p' → ∀ j, pStar j ≤ p' j := by
    intro μ' p' hs' j
    exact csInf_le (hbdd j) ⟨p', ⟨μ', hs'⟩, rfl⟩
  have happrox : ∀ n : ℕ, ∃ (μ : I → J) (q : J → ℝ),
      M.IsStable μ q ∧ ∀ j, pStar j ≤ q j ∧ q j < pStar j + 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hj_ex : ∀ j : J, ∃ p ∈ S, p j < pStar j + 1 / ((n : ℝ) + 1) := by
      intro j
      have hne : ((fun p : J → ℝ ↦ p j) '' S).Nonempty := hSne.image _
      obtain ⟨y, ⟨p, hpS, rfl⟩, hy⟩ :=
        exists_lt_of_csInf_lt hne (lt_add_of_pos_right (pStar j) hpos)
      exact ⟨p, hpS, hy⟩
    choose pFam hpFamS hpFamLt using hj_ex
    obtain ⟨μ, q, hsq, hqle⟩ := M.exists_stable_finset_inf Finset.univ
      ⟨M.dummy, Finset.mem_univ _⟩ pFam (fun j _ ↦ hpFamS j)
    refine ⟨μ, q, hsq, fun j ↦ ⟨hpStar_le μ q hsq j, ?_⟩⟩
    exact lt_of_le_of_lt (hqle j (Finset.mem_univ j) j) (hpFamLt j)
  choose μSeq qSeq hSeqStab hSeqBound using happrox
  obtain ⟨μStar, hInf⟩ := Finite.exists_infinite_fiber μSeq
  have hInfSet : (μSeq ⁻¹' {μStar}).Infinite := Set.infinite_coe_iff.mp hInf
  have hFreq : ∀ N : ℕ, ∃ n ≥ N, μSeq n = μStar := by
    intro N
    have hnot : ¬ (μSeq ⁻¹' {μStar} ⊆ Set.Iio N) := fun hsub ↦
      hInfSet (Set.Finite.subset (Set.finite_Iio N) hsub)
    rw [Set.not_subset] at hnot
    obtain ⟨n, hn, hnotlt⟩ := hnot
    exact ⟨n, not_lt.mp hnotlt, hn⟩
  obtain ⟨n₀, _, hn₀⟩ := hFreq 0
  have hmatch : M.IsMatching μStar := hn₀ ▸ (hSeqStab n₀).isMatching
  have hpd : pStar M.dummy = 0 := by
    have h0 : 0 ≤ pStar M.dummy :=
      le_csInf (hSne.image _) (by rintro _ ⟨p, ⟨_, hs⟩, rfl⟩; exact hs.price_nonneg _)
    have hle : pStar M.dummy ≤ 0 := by
      have := (hSeqBound n₀ M.dummy).1
      rw [(hSeqStab n₀).price_dummy] at this
      exact this
    linarith
  have hp0 : ∀ j, 0 ≤ pStar j := fun j ↦
    le_csInf (hSne.image _) (by rintro _ ⟨p, ⟨_, hs⟩, rfl⟩; exact hs.price_nonneg j)
  have hle_of_eps : ∀ a b : ℝ, (∀ N : ℕ, ∃ n ≥ N, a ≤ b + 1 / ((n : ℝ) + 1)) → a ≤ b := by
    intro a b h
    by_contra hlt
    push Not at hlt
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    obtain ⟨n, hn, hab⟩ := h N
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      have hle : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
      exact one_div_le_one_div_of_le (by positivity) hle
    linarith
  have hres : ∀ i, M.reserve i (μStar i) ≤ pStar (μStar i) := by
    intro i
    refine hle_of_eps _ _ fun N ↦ ?_
    obtain ⟨n, hn, hμn⟩ := hFreq N
    refine ⟨n, hn, ?_⟩
    have hr := (hSeqStab n).reserve_le i
    rw [hμn] at hr
    have hb := (hSeqBound n (μStar i)).2
    linarith
  have hmax : ∀ i, (pStar (μStar i) : WithTop ℝ) < M.maxPrice i (μStar i) := by
    intro i
    have hm := (hSeqStab n₀).lt_maxPrice i
    rw [hn₀] at hm
    exact lt_of_le_of_lt (WithTop.coe_le_coe.mpr (hSeqBound n₀ (μStar i)).1) hm
  have hstab : M.IsStable μStar pStar := by
    rw [M.isStable_iff_feasibleFirstChoice hpd hp0]
    refine ⟨hmatch, fun i ↦ ?_⟩
    rw [M.feasibleFirstChoice_iff, M.firstChoice_iff]
    refine ⟨fun j ↦ ?_, hres i⟩
    rw [M.itemUtility_of_lt (hmax i)]
    by_cases hltj : (pStar j : WithTop ℝ) < M.maxPrice i j
    · rw [M.itemUtility_of_lt hltj]
      refine WithBot.coe_le_coe.mpr ?_
      refine hle_of_eps (M.val i j - pStar j) (M.val i (μStar i) - pStar (μStar i)) fun N ↦ ?_
      have hN₁ : ∃ N₁ ≥ N, ∀ n ≥ N₁, (qSeq n j : WithTop ℝ) < M.maxPrice i j := by
        cases hm : M.maxPrice i j with
        | top => exact ⟨N, le_rfl, fun _ _ ↦ WithTop.coe_lt_top _⟩
        | coe m =>
          rw [hm] at hltj
          have hmR : pStar j < m := WithTop.coe_lt_coe.mp hltj
          obtain ⟨K, hK⟩ := exists_nat_one_div_lt (sub_pos.mpr hmR)
          refine ⟨max N K, le_max_left _ _, fun n hn ↦ WithTop.coe_lt_coe.mpr ?_⟩
          have hKn : (K : ℝ) + 1 ≤ (n : ℝ) + 1 := by
            exact_mod_cast Nat.add_le_add_right (le_trans (le_max_right N K) hn) 1
          have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) hKn
          have hqn := (hSeqBound n j).2
          linarith
      obtain ⟨N₁, hN₁ge, hqlt⟩ := hN₁
      obtain ⟨n, hn, hμn⟩ := hFreq N₁
      refine ⟨n, le_trans hN₁ge hn, ?_⟩
      have hst := (hSeqStab n).val_sub_le (hqlt n hn)
      rw [hμn] at hst
      have hb1 := (hSeqBound n (μStar i)).1
      have hb2 := (hSeqBound n j).2
      linarith
    · rw [M.itemUtility_of_le (not_lt.mp hltj)]
      exact bot_le
  exact ⟨μStar, pStar, hstab, hpStar_le⟩

/-- **Unconditional existence of a bidder-optimal stable matching** (`main.tex:164`):
every finite sponsored search market admits a bidder-optimal matching (without general-position
or reserve-price restrictions). -/
theorem exists_bidderOptimal [Finite I] [Finite J] (M : Market I J) :
    ∃ (μ : I → J) (p : J → ℝ), M.IsBidderOptimal μ p := by
  obtain ⟨μ, p, hs, hmin⟩ := M.exists_minPrice_stable
  exact ⟨μ, p, M.isBidderOptimal_of_min_prices hs hmin⟩

end Lemma1AndLattice

section OverdemandAndHall

variable {I J : Type*}

/-- The finset `F̃_p(R) ∩ T` of bidders in `T` having a feasible first-choice item in `R`
(`main.tex:326`). -/
noncomputable def feasibleNeighborsIn (M : Market I J) (p : J → ℝ)
    (T : Finset I) (R : Finset J) : Finset I := by
  classical
  exact T.filter fun i ↦ ∃ j ∈ R, M.FeasibleFirstChoice p i j

/-- Membership in `feasibleNeighborsIn`. -/
theorem mem_feasibleNeighborsIn (M : Market I J) {p : J → ℝ}
    {T : Finset I} {R : Finset J} {i : I} :
    i ∈ M.feasibleNeighborsIn p T R ↔ i ∈ T ∧ ∃ j ∈ R, M.FeasibleFirstChoice p i j := by
  classical
  simp [feasibleNeighborsIn]

/-- Literal definition of a strictly overdemanded set `S` w.r.t. `T` as written in `main.tex:326`
(omitting `j₀ ∉ S` and `T ≠ ∅`). -/
def IsStrictlyOverdemandedLiteral (M : Market I J) (p : J → ℝ)
    (T : Finset I) (S : Finset J) : Prop :=
  (∀ i ∈ T, ∀ j, M.FeasibleFirstChoice p i j → j ∈ S) ∧
  ∀ R : Finset J, R ⊆ S → R.Nonempty → R.card < (M.feasibleNeighborsIn p T R).card

/-- Repaired definition of a strictly overdemanded set `S ⊆ J \ {j₀}` w.r.t. a nonempty set
`T ⊆ I` (`main.tex:326` with the necessary `T ≠ ∅` and `j₀ ∉ S` conditions). -/
def IsStrictlyOverdemanded (M : Market I J) (p : J → ℝ)
    (T : Finset I) (S : Finset J) : Prop :=
  T.Nonempty ∧
  M.dummy ∉ S ∧
  (∀ i ∈ T, ∀ j, M.FeasibleFirstChoice p i j → j ∈ S) ∧
  ∀ R : Finset J, R ⊆ S → R.Nonempty → R.card < (M.feasibleNeighborsIn p T R).card

/-- Characterization of `IsStrictlyOverdemanded`. -/
theorem isStrictlyOverdemanded_iff (M : Market I J) {p : J → ℝ}
    {T : Finset I} {S : Finset J} :
    M.IsStrictlyOverdemanded p T S ↔
      T.Nonempty ∧
      M.dummy ∉ S ∧
      (∀ i ∈ T, ∀ j, M.FeasibleFirstChoice p i j → j ∈ S) ∧
      ∀ R : Finset J, R ⊆ S → R.Nonempty → R.card < (M.feasibleNeighborsIn p T R).card :=
  Iff.rfl

private def zeroMarket1 : Market (Fin 1) (Fin 1) where
  dummy := 0
  val _ _ := 0
  reserve _ _ := 0
  maxPrice _ _ := ⊤
  val_dummy _ := rfl
  reserve_dummy _ := rfl
  maxPrice_dummy _ := rfl

private def dummyCounterexampleMarket : Market (Fin 2) (Fin 2) where
  dummy := 0
  val _ j := if j = 0 then 0 else 1
  reserve _ _ := 0
  maxPrice _ _ := ⊤
  val_dummy _ := rfl
  reserve_dummy _ := rfl
  maxPrice_dummy _ := rfl

private def dummyCounterexamplePrice : Fin 2 → ℝ := fun j ↦ if j = 0 then 0 else 2

private lemma dummyCounterexample_props :
    (∀ i j, dummyCounterexampleMarket.FirstChoice dummyCounterexamplePrice i j ↔ j = 0) ∧
    dummyCounterexampleMarket.IsStable (fun _ ↦ 0) dummyCounterexamplePrice ∧
    dummyCounterexampleMarket.IsStrictlyOverdemandedLiteral dummyCounterexamplePrice
      Finset.univ {0} := by
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  have hpd : dummyCounterexamplePrice dummyCounterexampleMarket.dummy = 0 := rfl
  have hp0 : ∀ j, 0 ≤ dummyCounterexamplePrice j := by
    intro j; rcases hfin2 j with rfl | rfl <;> norm_num [dummyCounterexamplePrice]
  have hfc_iff : ∀ i j,
      dummyCounterexampleMarket.FirstChoice dummyCounterexamplePrice i j ↔ j = 0 := by
    intro i j
    rw [dummyCounterexampleMarket.firstChoice_iff]
    constructor
    · intro hj
      rcases hfin2 j with rfl | rfl
      · rfl
      · have h0 := hj 0
        have hu0 : dummyCounterexampleMarket.itemUtility dummyCounterexamplePrice i 0 =
            ((0 : ℝ) : WithBot ℝ) := dummyCounterexampleMarket.itemUtility_dummy hpd i
        have hu1 : dummyCounterexampleMarket.itemUtility dummyCounterexamplePrice i 1 =
            ((-1 : ℝ) : WithBot ℝ) := by
          rw [dummyCounterexampleMarket.itemUtility_of_lt (WithTop.coe_lt_top _)]
          norm_num [dummyCounterexampleMarket, dummyCounterexamplePrice]
        rw [hu0, hu1] at h0
        linarith [WithBot.coe_le_coe.mp h0]
    · rintro rfl j'
      have hu0 : dummyCounterexampleMarket.itemUtility dummyCounterexamplePrice i 0 =
          ((0 : ℝ) : WithBot ℝ) := dummyCounterexampleMarket.itemUtility_dummy hpd i
      rw [hu0]
      rcases hfin2 j' with rfl | rfl
      · rw [hu0]
      · rw [dummyCounterexampleMarket.itemUtility_of_lt (WithTop.coe_lt_top _)]
        exact WithBot.coe_le_coe.mpr (by
          norm_num [dummyCounterexampleMarket, dummyCounterexamplePrice])
  have hffc0 : ∀ i, dummyCounterexampleMarket.FeasibleFirstChoice dummyCounterexamplePrice i 0 :=
    fun i ↦ (dummyCounterexampleMarket.feasibleFirstChoice_iff).mpr
      ⟨(hfc_iff i 0).mpr rfl, by simp [dummyCounterexampleMarket, dummyCounterexamplePrice]⟩
  refine ⟨hfc_iff, ?_, ?_⟩
  · rw [dummyCounterexampleMarket.isStable_iff_feasibleFirstChoice hpd hp0]
    exact ⟨dummyCounterexampleMarket.isMatching_const_dummy, hffc0⟩
  · refine ⟨fun i _ j hj ↦ Finset.mem_singleton.mpr
        ((hfc_iff i j).mp ((dummyCounterexampleMarket.feasibleFirstChoice_iff).mp hj).1),
      fun R hR hne ↦ ?_⟩
    have hReq : R = {0} := Finset.Subset.antisymm hR (by
      obtain ⟨x, hx⟩ := hne
      rw [Finset.singleton_subset_iff, ← Finset.mem_singleton.mp (hR hx)]
      exact hx)
    subst hReq
    have hfilt :
        dummyCounterexampleMarket.feasibleNeighborsIn dummyCounterexamplePrice Finset.univ {0} =
          Finset.univ := by
      ext i
      rw [dummyCounterexampleMarket.mem_feasibleNeighborsIn]
      simp [hffc0 i]
    rw [hfilt]
    norm_num

/-- Counterexample showing that `IsStrictlyOverdemandedLiteral` holds vacuously for `T = ∅, S = ∅`
even when a feasible and stable matching exists at prices `p`. -/
theorem strictlyOverdemandedLiteral_empty_counterexample :
    ∃ (M : Market (Fin 1) (Fin 1)) (p : Fin 1 → ℝ) (μ : Fin 1 → Fin 1),
      M.IsStable μ p ∧ M.IsStrictlyOverdemandedLiteral p ∅ ∅ := by
  refine ⟨zeroMarket1, fun _ ↦ 0, fun _ ↦ 0, ?_, ?_⟩
  · rw [zeroMarket1.isStable_iff_feasibleFirstChoice rfl (fun _ ↦ le_rfl)]
    refine ⟨zeroMarket1.isMatching_const_dummy, fun i ↦ ?_⟩
    rw [zeroMarket1.feasibleFirstChoice_iff, zeroMarket1.firstChoice_iff]
    refine ⟨fun j' ↦ ?_, le_rfl⟩
    fin_cases j'
    exact le_rfl
  · refine ⟨fun i hi ↦ absurd hi (Finset.notMem_empty _), fun R hR hne ↦ ?_⟩
    exact absurd (Finset.subset_empty.mp hR ▸ hne) Finset.not_nonempty_empty

/-- Counterexample showing that `IsStrictlyOverdemandedLiteral` also allows `T ≠ ∅` with
`S = {dummy}` even when a feasible and stable matching exists at prices `p`. -/
theorem strictlyOverdemandedLiteral_dummy_counterexample :
    ∃ (M : Market (Fin 2) (Fin 2)) (p : Fin 2 → ℝ) (μ : Fin 2 → Fin 2)
      (T : Finset (Fin 2)) (S : Finset (Fin 2)),
      T.Nonempty ∧ M.IsStable μ p ∧ M.IsStrictlyOverdemandedLiteral p T S := by
  obtain ⟨_, hstab, hover⟩ := dummyCounterexample_props
  exact ⟨dummyCounterexampleMarket, dummyCounterexamplePrice, fun _ ↦ 0,
    Finset.univ, {0}, ⟨0, Finset.mem_univ _⟩, hstab, hover⟩

/-- **Hall's Theorem characterization** (`main.tex:326`, repaired with `T ≠ ∅` and `j₀ ∉ S`):
given prices `p` with `p dummy = 0` and `p ≥ 0`, a feasible and stable matching exists at prices
`p` if and only if there is no strictly overdemanded pair `(T, S)` in `F̃_p`. -/
theorem exists_stable_at_prices_iff_no_strictlyOverdemanded [Finite I] [Finite J]
    (M : Market I J) {p : J → ℝ} (hdummy : p M.dummy = 0) (hnonneg : ∀ j, 0 ≤ p j) :
    (∃ μ : I → J, M.IsStable μ p) ↔
      ¬ ∃ (T : Finset I) (S : Finset J), M.IsStrictlyOverdemanded p T S := by
  classical
  have := Fintype.ofFinite I
  have := Fintype.ofFinite J
  constructor
  · rintro ⟨μ, hstab⟩ ⟨T, S, hTne, hdummyS, hsub, hover⟩
    have hmatch := (M.isMatching_iff).mp hstab.isMatching
    by_cases himg : (M.feasibleFirstChoiceImage p T).Nonempty
    · set R := M.feasibleFirstChoiceImage p T
      have hRS : R ⊆ S := fun j hj ↦ by
        obtain ⟨i, hi, hffc⟩ := (M.mem_feasibleFirstChoiceImage).mp hj
        exact hsub i hi j hffc
      have hcard := hover R hRS himg
      set B := M.feasibleNeighborsIn p T R
      have hmaps : ∀ i ∈ B, μ i ∈ R := by
        intro i hi
        have hiT : i ∈ T := ((M.mem_feasibleNeighborsIn).mp hi).1
        exact M.mem_feasibleFirstChoiceImage.mpr ⟨i, hiT, hstab.feasibleFirstChoice i⟩
      have hinj : Set.InjOn μ (B : Set I) := by
        intro i₁ hi₁ i₂ hi₂ heq
        have hne : μ i₁ ≠ M.dummy := fun hd ↦ hdummyS (hRS (hd ▸ hmaps i₁ hi₁))
        exact hmatch heq hne
      have hle : B.card ≤ R.card := Finset.card_le_card_of_injOn μ hmaps hinj
      omega
    · obtain ⟨i, hiT⟩ := hTne
      have hmem : μ i ∈ M.feasibleFirstChoiceImage p T :=
        M.mem_feasibleFirstChoiceImage.mpr ⟨i, hiT, hstab.feasibleFirstChoice i⟩
      exact himg ⟨μ i, hmem⟩
  · intro hno
    let I₀ : Finset I := Finset.univ.filter fun i ↦ ¬ M.FeasibleFirstChoice p i M.dummy
    let t : {i // i ∈ I₀} → Finset J := fun i ↦ M.feasibleFirstChoiceSet p i.1
    have hHall : ∀ A : Finset {i // i ∈ I₀}, A.card ≤ (A.biUnion t).card := by
      by_contra hnot
      push Not at hnot
      have hex : ∃ T : Finset I, T ⊆ I₀ ∧ (M.feasibleFirstChoiceImage p T).card < T.card := by
        obtain ⟨A, hA⟩ := hnot
        let T := A.map ⟨Subtype.val, Subtype.val_injective⟩
        have hTI₀ : T ⊆ I₀ := fun i hi ↦ by
          obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hi
          exact a.2
        have hTcard : T.card = A.card := Finset.card_map _
        have himg : M.feasibleFirstChoiceImage p T = A.biUnion t := by
          ext j
          simp only [M.mem_feasibleFirstChoiceImage, Finset.mem_biUnion, Finset.mem_map,
            Function.Embedding.coeFn_mk, t, M.mem_feasibleFirstChoiceSet, T]
          constructor
          · rintro ⟨i, ⟨a, ha, rfl⟩, hffc⟩; exact ⟨a, ha, hffc⟩
          · rintro ⟨a, ha, hffc⟩; exact ⟨a.1, ⟨a, ha, rfl⟩, hffc⟩
        exact ⟨T, hTI₀, by rw [hTcard, himg]; exact hA⟩
      let P : ℕ → Prop := fun m ↦ ∃ T : Finset I, T.card = m ∧ T ⊆ I₀ ∧
        (M.feasibleFirstChoiceImage p T).card < T.card
      have hP : ∃ m, P m := by
        obtain ⟨T, hTI, hlt⟩ := hex
        exact ⟨T.card, T, rfl, hTI, hlt⟩
      obtain ⟨T, hTm, hTI₀, hTlt⟩ := Nat.find_spec hP
      have hmin : ∀ T' : Finset I, T' ⊆ I₀ → T'.card < T.card →
          T'.card ≤ (M.feasibleFirstChoiceImage p T').card := by
        intro T' hT'I hlt
        by_contra hbad
        push Not at hbad
        exact Nat.find_min hP (hTm ▸ hlt) ⟨T', rfl, hT'I, hbad⟩
      set S := M.feasibleFirstChoiceImage p T
      have hTne : T.Nonempty := Finset.card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hTlt)
      have hdummyS : M.dummy ∉ S := by
        intro hd
        obtain ⟨i, hiT, hffc⟩ := M.mem_feasibleFirstChoiceImage.mp hd
        exact (Finset.mem_filter.mp (hTI₀ hiT)).2 hffc
      apply hno
      refine ⟨T, S, hTne, hdummyS, fun i hi j hffc ↦
        M.mem_feasibleFirstChoiceImage.mpr ⟨i, hi, hffc⟩, fun R hRS hRne ↦ ?_⟩
      set B := M.feasibleNeighborsIn p T R
      have hBne : B.Nonempty := by
        obtain ⟨j, hjR⟩ := hRne
        obtain ⟨i, hiT, hffc⟩ := M.mem_feasibleFirstChoiceImage.mp (hRS hjR)
        exact ⟨i, (M.mem_feasibleNeighborsIn).mpr ⟨hiT, j, hjR, hffc⟩⟩
      have hBsub : B ⊆ T := fun i hi ↦ ((M.mem_feasibleNeighborsIn).mp hi).1
      have hT'lt : (T \ B).card < T.card := by
        have h := Finset.card_sdiff_add_card_eq_card hBsub
        have hpos : 0 < B.card := Finset.card_pos.mpr hBne
        omega
      have hT'sub : M.feasibleFirstChoiceImage p (T \ B) ⊆ S \ R := by
        intro j hj
        obtain ⟨i, hiT', hffc⟩ := M.mem_feasibleFirstChoiceImage.mp hj
        have hiT : i ∈ T := (Finset.mem_sdiff.mp hiT').1
        have hiB : i ∉ B := (Finset.mem_sdiff.mp hiT').2
        refine Finset.mem_sdiff.mpr ⟨M.mem_feasibleFirstChoiceImage.mpr ⟨i, hiT, hffc⟩, ?_⟩
        intro hjR
        exact hiB ((M.mem_feasibleNeighborsIn).mpr ⟨hiT, j, hjR, hffc⟩)
      have hT'le : (T \ B).card ≤ (S \ R).card :=
        le_trans (hmin (T \ B) (Finset.Subset.trans Finset.sdiff_subset hTI₀) hT'lt)
          (Finset.card_le_card hT'sub)
      have hSR : (S \ R).card + R.card = S.card := Finset.card_sdiff_add_card_eq_card hRS
      have hTB : (T \ B).card + B.card = T.card := Finset.card_sdiff_add_card_eq_card hBsub
      omega
    obtain ⟨f, hf_inj, hf_mem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
    let μ : I → J := fun i ↦ if hi : i ∈ I₀ then f ⟨i, hi⟩ else M.dummy
    refine ⟨μ, ?_⟩
    rw [M.isStable_iff_feasibleFirstChoice hdummy hnonneg, M.isMatching_iff]
    refine ⟨?_, ?_⟩
    · intro i₁ i₂ heq hne
      by_cases h1 : i₁ ∈ I₀ <;> by_cases h2 : i₂ ∈ I₀
      · simp only [μ, h1, h2, ↓reduceDIte] at heq
        exact congrArg Subtype.val (hf_inj heq)
      · simp only [μ, h1, h2, ↓reduceDIte] at heq hne
        exact absurd heq hne
      · simp only [μ, h1, ↓reduceDIte] at hne
        exact absurd rfl hne
      · simp only [μ, h1, ↓reduceDIte] at hne
        exact absurd rfl hne
    · intro i
      by_cases hi : i ∈ I₀
      · simp only [μ, hi, ↓reduceDIte]
        exact (M.mem_feasibleFirstChoiceSet).mp (hf_mem ⟨i, hi⟩)
      · simp only [μ, hi, ↓reduceDIte]
        have hnot := Finset.mem_filter.not.mp hi
        push Not at hnot
        exact hnot (Finset.mem_univ i)

end OverdemandAndHall

section DeltaAndLemma2

variable {I J : Type*} [Fintype J]

/-- Sharp out-of-tree step size `δ_out` (`main.tex:211, 341`, restricted to `j ∉ F_p(T)` and
`p_j < m_{i,j}`, taking `⊤` on an empty set per footnote 4 of `main.tex:213`). -/
noncomputable def deltaOut (M : Market I J) (p : J → ℝ) (T : Finset I) : WithTop ℝ := by
  classical
  let s := (T ×ˢ Finset.univ).filter fun ij : I × J ↦
    ij.2 ∉ M.firstChoiceImage p T ∧ (p ij.2 : WithTop ℝ) < M.maxPrice ij.1 ij.2
  exact s.inf fun ij ↦ ↑(M.maxUtilityReal p ij.1 + p ij.2 - M.val ij.1 ij.2)

/-- Pair-level out-of-`F_p(i)` step size
`min_{i ∈ T, j ∉ F_p(i), p_j < m_{i,j}} (u_i + p_j - v_{i,j})`
(line 341 of `main.tex` with the required `p_j < m_{i,j}` guard). -/
noncomputable def deltaOutPair (M : Market I J) (p : J → ℝ) (T : Finset I) : WithTop ℝ := by
  classical
  let s := (T ×ˢ Finset.univ).filter fun ij : I × J ↦
    ¬ M.FirstChoice p ij.1 ij.2 ∧ (p ij.2 : WithTop ℝ) < M.maxPrice ij.1 ij.2
  exact s.inf fun ij ↦ ↑(M.maxUtilityReal p ij.1 + p ij.2 - M.val ij.1 ij.2)

/-- Literal line-211 / line-341 `δ_out` formula omitting `p_j < m_{i,j}`. -/
noncomputable def deltaOutLiteral (M : Market I J) (p : J → ℝ) (T : Finset I) : WithTop ℝ := by
  classical
  let s := (T ×ˢ Finset.univ).filter fun ij : I × J ↦ ¬ M.FirstChoice p ij.1 ij.2
  exact s.inf fun ij ↦ ↑(M.maxUtilityReal p ij.1 + p ij.2 - M.val ij.1 ij.2)

/-- Reserve-price step size `δ_res = min_{i ∈ T, j ∈ F_p(i) \ F̃_p(i)} (r_{i,j} - p_j)`
in `WithTop ℝ` (`main.tex:213, 341`). -/
noncomputable def deltaRes (M : Market I J) (p : J → ℝ) (T : Finset I) : WithTop ℝ := by
  classical
  let s := (T ×ˢ Finset.univ).filter fun ij : I × J ↦
    M.FirstChoice p ij.1 ij.2 ∧ ¬ M.FeasibleFirstChoice p ij.1 ij.2
  exact s.inf fun ij ↦ ↑(M.reserve ij.1 ij.2 - p ij.2)

/-- Maximum-price step size `δ_max = min_{i ∈ T, j ∈ F_p(i)} (m_{i,j} - p_j)` in `WithTop ℝ`
(`main.tex:214, 341`), with `⊤ - p_j = ⊤`. -/
noncomputable def deltaMax (M : Market I J) (p : J → ℝ) (T : Finset I) : WithTop ℝ := by
  classical
  let s := (T ×ˢ Finset.univ).filter fun ij : I × J ↦ M.FirstChoice p ij.1 ij.2
  exact s.inf fun ij ↦ match M.maxPrice ij.1 ij.2 with
    | ⊤ => (⊤ : WithTop ℝ)
    | (m : ℝ) => ((m - p ij.2 : ℝ) : WithTop ℝ)

/-- Combined sharp step size `δ = min(δ_out, δ_res, δ_max)` in `WithTop ℝ`. -/
noncomputable def delta (M : Market I J) (p : J → ℝ) (T : Finset I) : WithTop ℝ :=
  min (min (M.deltaOut p T) (M.deltaRes p T)) (M.deltaMax p T)

/-- Combined pair-level step size `min(δ_out_pair, δ_res, δ_max)` in `WithTop ℝ`. -/
noncomputable def deltaPair (M : Market I J) (p : J → ℝ) (T : Finset I) : WithTop ℝ :=
  min (min (M.deltaOutPair p T) (M.deltaRes p T)) (M.deltaMax p T)

/-- Combined literal step size `min(δ_out_literal, δ_res, δ_max)` in `WithTop ℝ`. -/
noncomputable def deltaLiteral (M : Market I J) (p : J → ℝ) (T : Finset I) : WithTop ℝ :=
  min (min (M.deltaOutLiteral p T) (M.deltaRes p T)) (M.deltaMax p T)

/-- Real-valued sharp step size `δ : ℝ` (equals `delta` whenever `delta < ⊤`). -/
noncomputable def deltaReal (M : Market I J) (p : J → ℝ) (T : Finset I) : ℝ :=
  (M.delta p T).untopD 0

/-- Real-valued pair-level step size `δ_pair : ℝ`. -/
noncomputable def deltaPairReal (M : Market I J) (p : J → ℝ) (T : Finset I) : ℝ :=
  (M.deltaPair p T).untopD 0

/-- `deltaOut` upper bound for every valid out-of-tree pair `(i, j)`. -/
theorem deltaOut_le (M : Market I J) (p : J → ℝ) {T : Finset I} {i : I} {j : J}
    (hi : i ∈ T) (hj : j ∉ M.firstChoiceImage p T)
    (hlt : (p j : WithTop ℝ) < M.maxPrice i j) :
    M.deltaOut p T ≤ ↑(M.maxUtilityReal p i + p j - M.val i j) := by
  classical
  unfold deltaOut
  refine Finset.inf_le (b := (i, j)) ?_
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, Finset.mem_univ j⟩, hj, hlt⟩

/-- Lower bound characterization for `deltaOut`. -/
theorem le_deltaOut (M : Market I J) (p : J → ℝ) {T : Finset I} {c : WithTop ℝ}
    (h : ∀ i ∈ T, ∀ j, j ∉ M.firstChoiceImage p T → (p j : WithTop ℝ) < M.maxPrice i j →
      c ≤ ↑(M.maxUtilityReal p i + p j - M.val i j)) :
    c ≤ M.deltaOut p T := by
  classical
  unfold deltaOut
  refine Finset.le_inf fun ij hij ↦ ?_
  obtain ⟨hprod, hjT, hlt⟩ := Finset.mem_filter.mp hij
  exact h ij.1 (Finset.mem_product.mp hprod).1 ij.2 hjT hlt

/-- `deltaOutPair` upper bound for every pair `i ∈ T, j ∉ F_p(i), p_j < m_{i,j}`. -/
theorem deltaOutPair_le (M : Market I J) (p : J → ℝ) {T : Finset I} {i : I} {j : J}
    (hi : i ∈ T) (hj : ¬ M.FirstChoice p i j)
    (hlt : (p j : WithTop ℝ) < M.maxPrice i j) :
    M.deltaOutPair p T ≤ ↑(M.maxUtilityReal p i + p j - M.val i j) := by
  classical
  unfold deltaOutPair
  refine Finset.inf_le (b := (i, j)) ?_
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, Finset.mem_univ j⟩, hj, hlt⟩

/-- Lower bound characterization for `deltaOutPair`. -/
theorem le_deltaOutPair (M : Market I J) (p : J → ℝ) {T : Finset I} {c : WithTop ℝ}
    (h : ∀ i ∈ T, ∀ j, ¬ M.FirstChoice p i j → (p j : WithTop ℝ) < M.maxPrice i j →
      c ≤ ↑(M.maxUtilityReal p i + p j - M.val i j)) :
    c ≤ M.deltaOutPair p T := by
  classical
  unfold deltaOutPair
  refine Finset.le_inf fun ij hij ↦ ?_
  obtain ⟨hprod, hj, hlt⟩ := Finset.mem_filter.mp hij
  exact h ij.1 (Finset.mem_product.mp hprod).1 ij.2 hj hlt

/-- `deltaOutLiteral` upper bound for every pair `i ∈ T, j ∉ F_p(i)`. -/
theorem deltaOutLiteral_le (M : Market I J) (p : J → ℝ) {T : Finset I} {i : I} {j : J}
    (hi : i ∈ T) (hj : ¬ M.FirstChoice p i j) :
    M.deltaOutLiteral p T ≤ ↑(M.maxUtilityReal p i + p j - M.val i j) := by
  classical
  unfold deltaOutLiteral
  refine Finset.inf_le (b := (i, j)) ?_
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, Finset.mem_univ j⟩, hj⟩

/-- Lower bound characterization for `deltaOutLiteral`. -/
theorem le_deltaOutLiteral (M : Market I J) (p : J → ℝ) {T : Finset I} {c : WithTop ℝ}
    (h : ∀ i ∈ T, ∀ j, ¬ M.FirstChoice p i j →
      c ≤ ↑(M.maxUtilityReal p i + p j - M.val i j)) :
    c ≤ M.deltaOutLiteral p T := by
  classical
  unfold deltaOutLiteral
  refine Finset.le_inf fun ij hij ↦ ?_
  obtain ⟨hprod, hj⟩ := Finset.mem_filter.mp hij
  exact h ij.1 (Finset.mem_product.mp hprod).1 ij.2 hj

/-- `deltaRes` upper bound for every pair `i ∈ T, j ∈ F_p(i) \ F̃_p(i)`. -/
theorem deltaRes_le (M : Market I J) (p : J → ℝ) {T : Finset I} {i : I} {j : J}
    (hi : i ∈ T) (hfc : M.FirstChoice p i j) (hnf : ¬ M.FeasibleFirstChoice p i j) :
    M.deltaRes p T ≤ ↑(M.reserve i j - p j) := by
  classical
  unfold deltaRes
  refine Finset.inf_le (b := (i, j)) ?_
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, Finset.mem_univ j⟩, hfc, hnf⟩

/-- Lower bound characterization for `deltaRes`. -/
theorem le_deltaRes (M : Market I J) (p : J → ℝ) {T : Finset I} {c : WithTop ℝ}
    (h : ∀ i ∈ T, ∀ j, M.FirstChoice p i j → ¬ M.FeasibleFirstChoice p i j →
      c ≤ ↑(M.reserve i j - p j)) :
    c ≤ M.deltaRes p T := by
  classical
  unfold deltaRes
  refine Finset.le_inf fun ij hij ↦ ?_
  obtain ⟨hprod, hfc, hnf⟩ := Finset.mem_filter.mp hij
  exact h ij.1 (Finset.mem_product.mp hprod).1 ij.2 hfc hnf

/-- `deltaMax` upper bound: for `i ∈ T, j ∈ F_p(i)` and `r : ℝ` with `(r : WithTop ℝ) < deltaMax`,
`p j + r < m_{i,j}`. -/
theorem add_lt_maxPrice_of_lt_deltaMax (M : Market I J) (p : J → ℝ) {T : Finset I}
    {i : I} {j : J} {r : ℝ} (hi : i ∈ T) (hfc : M.FirstChoice p i j)
    (hr : (r : WithTop ℝ) < M.deltaMax p T) :
    ((p j + r : ℝ) : WithTop ℝ) < M.maxPrice i j := by
  classical
  have hle : M.deltaMax p T ≤ match M.maxPrice i j with
      | ⊤ => (⊤ : WithTop ℝ)
      | (m : ℝ) => ((m - p j : ℝ) : WithTop ℝ) := by
    unfold deltaMax
    refine Finset.inf_le (b := (i, j)) ?_
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, Finset.mem_univ j⟩, hfc⟩
  have hlt := lt_of_lt_of_le hr hle
  cases hm : M.maxPrice i j with
  | top => exact WithTop.coe_lt_top _
  | coe m =>
    rw [hm] at hlt
    exact WithTop.coe_lt_coe.mpr (by linarith [WithTop.coe_lt_coe.mp hlt])

/-- `deltaMax` non-strict bound: for `i ∈ T, j ∈ F_p(i)` and `r ≤ deltaMax`, `p j + r ≤ m_{i,j}`. -/
theorem add_le_maxPrice_of_le_deltaMax (M : Market I J) (p : J → ℝ) {T : Finset I}
    {i : I} {j : J} {r : ℝ} (hi : i ∈ T) (hfc : M.FirstChoice p i j)
    (hr : (r : WithTop ℝ) ≤ M.deltaMax p T) :
    ((p j + r : ℝ) : WithTop ℝ) ≤ M.maxPrice i j := by
  classical
  have hle : M.deltaMax p T ≤ match M.maxPrice i j with
      | ⊤ => (⊤ : WithTop ℝ)
      | (m : ℝ) => ((m - p j : ℝ) : WithTop ℝ) := by
    unfold deltaMax
    refine Finset.inf_le (b := (i, j)) ?_
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, Finset.mem_univ j⟩, hfc⟩
  have hle' := le_trans hr hle
  cases hm : M.maxPrice i j with
  | top => exact le_top
  | coe m =>
    rw [hm] at hle'
    exact WithTop.coe_le_coe.mpr (by linarith [WithTop.coe_le_coe.mp hle'])

/-- Upper bound for `deltaMax` at any `i ∈ T, j ∈ F_p(i)`. -/
theorem deltaMax_le (M : Market I J) (p : J → ℝ) {T : Finset I} {i : I} {j : J}
    (hi : i ∈ T) (hfc : M.FirstChoice p i j) :
    M.deltaMax p T ≤ match M.maxPrice i j with
      | ⊤ => (⊤ : WithTop ℝ)
      | (m : ℝ) => ((m - p j : ℝ) : WithTop ℝ) := by
  classical
  unfold deltaMax
  refine Finset.inf_le (b := (i, j)) ?_
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, Finset.mem_univ j⟩, hfc⟩

/-- Lower bound characterization for `deltaMax`. -/
theorem le_deltaMax (M : Market I J) (p : J → ℝ) {T : Finset I} {c : WithTop ℝ}
    (h : ∀ i ∈ T, ∀ j, M.FirstChoice p i j →
      c ≤ match M.maxPrice i j with
        | ⊤ => (⊤ : WithTop ℝ)
        | (m : ℝ) => ((m - p j : ℝ) : WithTop ℝ)) :
    c ≤ M.deltaMax p T := by
  classical
  unfold deltaMax
  refine Finset.le_inf fun ij hij ↦ ?_
  obtain ⟨hprod, hfc⟩ := Finset.mem_filter.mp hij
  exact h ij.1 (Finset.mem_product.mp hprod).1 ij.2 hfc

/-- `delta ≤ deltaOut`. -/
theorem delta_le_deltaOut (M : Market I J) (p : J → ℝ) (T : Finset I) :
    M.delta p T ≤ M.deltaOut p T :=
  le_trans (min_le_left _ _) (min_le_left _ _)

/-- `delta ≤ deltaRes`. -/
theorem delta_le_deltaRes (M : Market I J) (p : J → ℝ) (T : Finset I) :
    M.delta p T ≤ M.deltaRes p T :=
  le_trans (min_le_left _ _) (min_le_right _ _)

/-- `delta ≤ deltaMax`. -/
theorem delta_le_deltaMax (M : Market I J) (p : J → ℝ) (T : Finset I) :
    M.delta p T ≤ M.deltaMax p T :=
  min_le_right _ _

/-- Lower bound characterization for `delta`. -/
theorem le_delta_iff (M : Market I J) (p : J → ℝ) {T : Finset I} {c : WithTop ℝ} :
    c ≤ M.delta p T ↔ c ≤ M.deltaOut p T ∧ c ≤ M.deltaRes p T ∧ c ≤ M.deltaMax p T := by
  simp only [delta, le_min_iff, and_assoc]

/-- `deltaPair ≤ deltaOutPair`. -/
theorem deltaPair_le_deltaOutPair (M : Market I J) (p : J → ℝ) (T : Finset I) :
    M.deltaPair p T ≤ M.deltaOutPair p T :=
  le_trans (min_le_left _ _) (min_le_left _ _)

/-- `deltaPair ≤ deltaRes`. -/
theorem deltaPair_le_deltaRes (M : Market I J) (p : J → ℝ) (T : Finset I) :
    M.deltaPair p T ≤ M.deltaRes p T :=
  le_trans (min_le_left _ _) (min_le_right _ _)

/-- `deltaPair ≤ deltaMax`. -/
theorem deltaPair_le_deltaMax (M : Market I J) (p : J → ℝ) (T : Finset I) :
    M.deltaPair p T ≤ M.deltaMax p T :=
  min_le_right _ _

/-- Lower bound characterization for `deltaPair`. -/
theorem le_deltaPair_iff (M : Market I J) (p : J → ℝ) {T : Finset I} {c : WithTop ℝ} :
    c ≤ M.deltaPair p T ↔
      c ≤ M.deltaOutPair p T ∧ c ≤ M.deltaRes p T ∧ c ≤ M.deltaMax p T := by
  simp only [deltaPair, le_min_iff, and_assoc]

/-- `deltaLiteral ≤ deltaOutLiteral`. -/
theorem deltaLiteral_le_deltaOutLiteral (M : Market I J) (p : J → ℝ) (T : Finset I) :
    M.deltaLiteral p T ≤ M.deltaOutLiteral p T :=
  le_trans (min_le_left _ _) (min_le_left _ _)

/-- When `deltaOut` equals a finite real `r`, some out-of-tree pair `(i, j)` attains it. -/
theorem exists_eq_deltaOut (M : Market I J) (p : J → ℝ) {T : Finset I} {r : ℝ}
    (h : M.deltaOut p T = (r : WithTop ℝ)) :
    ∃ i ∈ T, ∃ j, j ∉ M.firstChoiceImage p T ∧ (p j : WithTop ℝ) < M.maxPrice i j ∧
      M.maxUtilityReal p i + p j - M.val i j = r := by
  classical
  let s := (T ×ˢ Finset.univ).filter fun ij : I × J ↦
    ij.2 ∉ M.firstChoiceImage p T ∧ (p ij.2 : WithTop ℝ) < M.maxPrice ij.1 ij.2
  have hne : s.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have htop : M.deltaOut p T = ⊤ := by simp [deltaOut, s, hemp]
    rw [htop] at h
    exact WithTop.top_ne_coe h
  obtain ⟨ij, hij, hmin⟩ :=
    Finset.exists_mem_eq_inf s hne fun ij ↦
      ((M.maxUtilityReal p ij.1 + p ij.2 - M.val ij.1 ij.2 : ℝ) : WithTop ℝ)
  have hinf : M.deltaOut p T =
      ((M.maxUtilityReal p ij.1 + p ij.2 - M.val ij.1 ij.2 : ℝ) : WithTop ℝ) := by
    simpa [deltaOut, s] using hmin
  obtain ⟨hprod, hjT, hlt⟩ := Finset.mem_filter.mp hij
  exact ⟨ij.1, (Finset.mem_product.mp hprod).1, ij.2, hjT, hlt,
    WithTop.coe_injective (hinf.symm.trans h)⟩

/-- When `deltaRes` equals a finite real `r`, some pair `(i, j) ∈ F_p \ F̃_p` attains it. -/
theorem exists_eq_deltaRes (M : Market I J) (p : J → ℝ) {T : Finset I} {r : ℝ}
    (h : M.deltaRes p T = (r : WithTop ℝ)) :
    ∃ i ∈ T, ∃ j, M.FirstChoice p i j ∧ ¬ M.FeasibleFirstChoice p i j ∧
      M.reserve i j - p j = r := by
  classical
  let s := (T ×ˢ Finset.univ).filter fun ij : I × J ↦
    M.FirstChoice p ij.1 ij.2 ∧ ¬ M.FeasibleFirstChoice p ij.1 ij.2
  have hne : s.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have htop : M.deltaRes p T = ⊤ := by simp [deltaRes, s, hemp]
    rw [htop] at h
    exact WithTop.top_ne_coe h
  obtain ⟨ij, hij, hmin⟩ :=
    Finset.exists_mem_eq_inf s hne fun ij ↦ ((M.reserve ij.1 ij.2 - p ij.2 : ℝ) : WithTop ℝ)
  have hinf : M.deltaRes p T = ((M.reserve ij.1 ij.2 - p ij.2 : ℝ) : WithTop ℝ) := by
    simpa [deltaRes, s] using hmin
  obtain ⟨hprod, hfc, hnf⟩ := Finset.mem_filter.mp hij
  exact ⟨ij.1, (Finset.mem_product.mp hprod).1, ij.2, hfc, hnf,
    WithTop.coe_injective (hinf.symm.trans h)⟩

/-- When `deltaMax` equals a finite real `r`, some pair `(i, j) ∈ F_p` attains it with
`M.maxPrice i j = p j + r`. -/
theorem exists_eq_deltaMax (M : Market I J) (p : J → ℝ) {T : Finset I} {r : ℝ}
    (h : M.deltaMax p T = (r : WithTop ℝ)) :
    ∃ i ∈ T, ∃ j, M.FirstChoice p i j ∧ M.maxPrice i j = ((p j + r : ℝ) : WithTop ℝ) := by
  classical
  let s := (T ×ˢ Finset.univ).filter fun ij : I × J ↦ M.FirstChoice p ij.1 ij.2
  have hne : s.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have htop : M.deltaMax p T = ⊤ := by simp [deltaMax, s, hemp]
    rw [htop] at h
    exact WithTop.top_ne_coe h
  obtain ⟨ij, hij, hmin⟩ :=
    Finset.exists_mem_eq_inf s hne fun ij ↦
      match M.maxPrice ij.1 ij.2 with
      | ⊤ => (⊤ : WithTop ℝ)
      | (m : ℝ) => ((m - p ij.2 : ℝ) : WithTop ℝ)
  have hinf : M.deltaMax p T = match M.maxPrice ij.1 ij.2 with
      | ⊤ => (⊤ : WithTop ℝ)
      | (m : ℝ) => ((m - p ij.2 : ℝ) : WithTop ℝ) := by
    simpa [deltaMax, s] using hmin
  obtain ⟨hprod, hfc⟩ := Finset.mem_filter.mp hij
  cases hm : M.maxPrice ij.1 ij.2 with
  | top =>
    rw [hm] at hinf
    exact absurd (hinf.symm.trans h) WithTop.top_ne_coe
  | coe m =>
    rw [hm] at hinf
    have hmr : m - p ij.2 = r := WithTop.coe_injective (hinf.symm.trans h)
    refine ⟨ij.1, (Finset.mem_product.mp hprod).1, ij.2, hfc, ?_⟩
    rw [hm]
    congr 1
    linarith

/-- One of the three components (`deltaOut`, `deltaRes`, `deltaMax`) equals `delta`. -/
theorem delta_eq_component (M : Market I J) (p : J → ℝ) (T : Finset I) :
    M.delta p T = M.deltaOut p T ∨ M.delta p T = M.deltaRes p T ∨
      M.delta p T = M.deltaMax p T := by
  unfold delta
  rcases min_choice (min (M.deltaOut p T) (M.deltaRes p T)) (M.deltaMax p T) with h1 | h1
  · rw [h1]
    rcases min_choice (M.deltaOut p T) (M.deltaRes p T) with h2 | h2
    · exact Or.inl h2
    · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h1)

/-- `deltaOutPair ≤ deltaOut`. -/
theorem deltaOutPair_le_deltaOut (M : Market I J) (p : J → ℝ) (T : Finset I) :
    M.deltaOutPair p T ≤ M.deltaOut p T := by
  classical
  unfold deltaOutPair deltaOut
  refine Finset.inf_mono ?_
  intro ij hij
  obtain ⟨hprod, hjT, hlt⟩ := Finset.mem_filter.mp hij
  have hiT : ij.1 ∈ T := (Finset.mem_product.mp hprod).1
  refine Finset.mem_filter.mpr ⟨hprod, ?_, hlt⟩
  intro hfc
  exact hjT (M.mem_firstChoiceImage.mpr ⟨ij.1, hiT, hfc⟩)

/-- `deltaOutLiteral ≤ deltaOutPair`. -/
theorem deltaOutLiteral_le_deltaOutPair (M : Market I J) (p : J → ℝ) (T : Finset I) :
    M.deltaOutLiteral p T ≤ M.deltaOutPair p T := by
  classical
  unfold deltaOutLiteral deltaOutPair
  refine Finset.inf_mono ?_
  intro ij hij
  obtain ⟨hprod, hnot, _⟩ := Finset.mem_filter.mp hij
  exact Finset.mem_filter.mpr ⟨hprod, hnot⟩

/-- `deltaPair ≤ delta`. -/
theorem deltaPair_le_delta (M : Market I J) (p : J → ℝ) (T : Finset I) :
    M.deltaPair p T ≤ M.delta p T :=
  min_le_min_right _ (min_le_min_right _ (M.deltaOutPair_le_deltaOut p T))

/-- `deltaLiteral ≤ deltaPair`. -/
theorem deltaLiteral_le_deltaPair (M : Market I J) (p : J → ℝ) (T : Finset I) :
    M.deltaLiteral p T ≤ M.deltaPair p T :=
  min_le_min_right _ (min_le_min_right _ (M.deltaOutLiteral_le_deltaOutPair p T))

/-- Whenever `T` is nonempty, `p dummy = 0`, and `dummy ∉ F_p(T)`, `delta` is finite and
strictly positive. -/
theorem delta_pos_and_lt_top (M : Market I J) {p : J → ℝ} (hp : p M.dummy = 0)
    {T : Finset I} (hT : T.Nonempty) (hd : M.dummy ∉ M.firstChoiceImage p T) :
    ((0 : ℝ) : WithTop ℝ) < M.delta p T ∧ M.delta p T < ⊤ := by
  classical
  constructor
  · refine lt_min (lt_min ?_ ?_) ?_
    · unfold deltaOut
      refine lt_finset_inf _ _ fun ij hij ↦ ?_
      obtain ⟨hprod, hjT, hlt⟩ := Finset.mem_filter.mp hij
      have hiT := (Finset.mem_product.mp hprod).1
      have hnot : ¬ M.FirstChoice p ij.1 ij.2 := fun hfc ↦
        hjT (M.mem_firstChoiceImage.mpr ⟨ij.1, hiT, hfc⟩)
      have hltR := M.val_sub_lt_maxUtilityReal_of_not_firstChoice hp hlt hnot
      exact WithTop.coe_lt_coe.mpr (by linarith)
    · unfold deltaRes
      refine lt_finset_inf _ _ fun ij hij ↦ ?_
      obtain ⟨_, hfc, hnf⟩ := Finset.mem_filter.mp hij
      have hltR : p ij.2 < M.reserve ij.1 ij.2 := by
        by_contra hge
        exact hnf ((M.feasibleFirstChoice_iff).mpr ⟨hfc, not_lt.mp hge⟩)
      exact WithTop.coe_lt_coe.mpr (by linarith)
    · unfold deltaMax
      refine lt_finset_inf _ _ fun ij hij ↦ ?_
      obtain ⟨_, hfc⟩ := Finset.mem_filter.mp hij
      have hlt := hfc.lt_maxPrice hp
      cases hm : M.maxPrice ij.1 ij.2 with
      | top => exact WithTop.coe_lt_top _
      | coe m =>
        rw [hm] at hlt
        exact WithTop.coe_lt_coe.mpr (by linarith [WithTop.coe_lt_coe.mp hlt])
  · obtain ⟨i₀, hi₀⟩ := hT
    have hlt_d : (p M.dummy : WithTop ℝ) < M.maxPrice i₀ M.dummy := by
      rw [M.maxPrice_dummy]
      exact WithTop.coe_lt_top _
    have hle1 : M.delta p T ≤ M.deltaOut p T :=
      le_trans (min_le_left (min (M.deltaOut p T) (M.deltaRes p T)) (M.deltaMax p T))
        (min_le_left (M.deltaOut p T) (M.deltaRes p T))
    have hle := le_trans hle1 (M.deltaOut_le p hi₀ hd hlt_d)
    exact lt_of_le_of_lt hle (WithTop.coe_lt_top _)

/-- Whenever `T` is nonempty, `p dummy = 0`, and `dummy ∉ F_p(T)`, `deltaPair` is also finite
and strictly positive. -/
theorem deltaPair_pos_and_lt_top (M : Market I J) {p : J → ℝ} (hp : p M.dummy = 0)
    {T : Finset I} (hT : T.Nonempty) (hd : M.dummy ∉ M.firstChoiceImage p T) :
    ((0 : ℝ) : WithTop ℝ) < M.deltaPair p T ∧ M.deltaPair p T < ⊤ := by
  classical
  have hpos_res_max := (M.delta_pos_and_lt_top hp hT hd).1
  constructor
  · refine lt_min (lt_min ?_ (lt_of_lt_of_le hpos_res_max
      (le_trans (min_le_left _ _) (min_le_right _ _))))
      (lt_of_lt_of_le hpos_res_max (min_le_right _ _))
    unfold deltaOutPair
    refine lt_finset_inf _ _ fun ij hij ↦ ?_
    obtain ⟨_, hnot, hlt⟩ := Finset.mem_filter.mp hij
    have hltR := M.val_sub_lt_maxUtilityReal_of_not_firstChoice hp hlt hnot
    exact WithTop.coe_lt_coe.mpr (by linarith)
  · exact lt_of_le_of_lt (M.deltaPair_le_delta p T) (M.delta_pos_and_lt_top hp hT hd).2

/-- Coercion of `deltaReal` equals `delta` when `dummy ∉ F_p(T)` and `T` is nonempty. -/
theorem coe_deltaReal (M : Market I J) {p : J → ℝ} (hp : p M.dummy = 0)
    {T : Finset I} (hT : T.Nonempty) (hd : M.dummy ∉ M.firstChoiceImage p T) :
    (M.deltaReal p T : WithTop ℝ) = M.delta p T := by
  have hlt := (M.delta_pos_and_lt_top hp hT hd).2
  cases h : M.delta p T with
  | top => exact absurd h (ne_of_lt hlt)
  | coe r => simp [deltaReal, h]

/-- Coercion of `deltaPairReal` equals `deltaPair` when `dummy ∉ F_p(T)` and `T` is nonempty. -/
theorem coe_deltaPairReal (M : Market I J) {p : J → ℝ} (hp : p M.dummy = 0)
    {T : Finset I} (hT : T.Nonempty) (hd : M.dummy ∉ M.firstChoiceImage p T) :
    (M.deltaPairReal p T : WithTop ℝ) = M.deltaPair p T := by
  have hlt := (M.deltaPair_pos_and_lt_top hp hT hd).2
  cases h : M.deltaPair p T with
  | top => exact absurd h (ne_of_lt hlt)
  | coe r => simp [deltaPairReal, h]

/-- `deltaReal` is strictly positive when `T.Nonempty` and `dummy ∉ F_p(T)`. -/
theorem deltaReal_pos (M : Market I J) {p : J → ℝ} (hp : p M.dummy = 0)
    {T : Finset I} (hT : T.Nonempty) (hd : M.dummy ∉ M.firstChoiceImage p T) :
    0 < M.deltaReal p T := by
  have hpos := (M.delta_pos_and_lt_top hp hT hd).1
  rw [← M.coe_deltaReal hp hT hd] at hpos
  exact WithTop.coe_lt_coe.mp hpos

/-- `deltaPairReal` is strictly positive when `T.Nonempty` and `dummy ∉ F_p(T)`. -/
theorem deltaPairReal_pos (M : Market I J) {p : J → ℝ} (hp : p M.dummy = 0)
    {T : Finset I} (hT : T.Nonempty) (hd : M.dummy ∉ M.firstChoiceImage p T) :
    0 < M.deltaPairReal p T := by
  have hpos := (M.deltaPair_pos_and_lt_top hp hT hd).1
  rw [← M.coe_deltaPairReal hp hT hd] at hpos
  exact WithTop.coe_lt_coe.mp hpos

/-- `deltaPairReal ≤ deltaReal`. -/
theorem deltaPairReal_le_deltaReal (M : Market I J) {p : J → ℝ} (hp : p M.dummy = 0)
    {T : Finset I} (hT : T.Nonempty) (hd : M.dummy ∉ M.firstChoiceImage p T) :
    M.deltaPairReal p T ≤ M.deltaReal p T := by
  have h := M.deltaPair_le_delta p T
  rw [← M.coe_deltaPairReal hp hT hd, ← M.coe_deltaReal hp hT hd] at h
  exact WithTop.coe_le_coe.mp h

/-- Counterexample refuting the literal statement of **Lemma 2** (`lem:overdemand`,
`main.tex:340–342`) when `j₀ ∈ S` is not excluded: `(T, S)` satisfies
`IsStrictlyOverdemandedLiteral`, `δ = 1 > 0` under both `delta` and `deltaLiteral`, `(μ', p')`
is stable with `p' ≥ p`, yet `p' j₀ = 0 < 1 = p j₀ + δ` for `j₀ ∈ F_p(T)`. -/
theorem overdemand_literal_dummy_counterexample :
    ∃ (M : Market (Fin 2) (Fin 2)) (p p' : Fin 2 → ℝ) (μ' : Fin 2 → Fin 2)
      (T : Finset (Fin 2)) (S : Finset (Fin 2)),
      (∀ i j, 0 ≤ M.val i j) ∧
      (∀ i j, 0 ≤ M.reserve i j) ∧
      p M.dummy = 0 ∧ (∀ j, 0 ≤ p j) ∧
      T.Nonempty ∧
      M.IsStrictlyOverdemandedLiteral p T S ∧
      M.IsStable μ' p' ∧ (∀ j, p j ≤ p' j) ∧
      M.deltaLiteral p T = ((1 : ℝ) : WithTop ℝ) ∧
      M.delta p T = ((1 : ℝ) : WithTop ℝ) ∧
      ∃ j ∈ M.firstChoiceImage p T,
        (p' j : WithTop ℝ) < (p j : WithTop ℝ) + M.deltaLiteral p T := by
  let M := dummyCounterexampleMarket
  let p := dummyCounterexamplePrice
  obtain ⟨hfc_iff', hstab, hover⟩ := dummyCounterexample_props
  have hfc_iff : ∀ i j, M.FirstChoice p i j ↔ j = 0 := hfc_iff'
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  have hpd : p M.dummy = 0 := rfl
  have hp0 : ∀ j, 0 ≤ p j := by
    intro j; rcases hfin2 j with rfl | rfl <;> norm_num [p, dummyCounterexamplePrice]
  have hffc_iff : ∀ i j, M.FeasibleFirstChoice p i j ↔ j = 0 := by
    intro i j
    rw [M.feasibleFirstChoice_iff, hfc_iff]
    exact ⟨fun h ↦ h.1, fun hj ↦ ⟨hj, by
      simp [M, dummyCounterexampleMarket, hj, p, dummyCounterexamplePrice]⟩⟩
  have hmaxu : ∀ i, M.maxUtilityReal p i = 0 := by
    intro i
    have h := ((hfc_iff i 0).mpr rfl).maxUtilityReal_eq hpd
    simpa [M, dummyCounterexampleMarket, p, dummyCounterexamplePrice] using h
  have hFimg : M.firstChoiceImage p Finset.univ = {0} := by
    ext j
    simp [M.mem_firstChoiceImage, hfc_iff]
  have hres_top : M.deltaRes p Finset.univ = ⊤ := by
    refine le_antisymm le_top (M.le_deltaRes p fun i _ j hfc hnf ↦ ?_)
    exact absurd ((hffc_iff i j).mpr ((hfc_iff i j).mp hfc)) hnf
  have hmax_top : M.deltaMax p Finset.univ = ⊤ := by
    refine le_antisymm le_top (M.le_deltaMax p fun i _ j _ ↦ ?_)
    simp [M, dummyCounterexampleMarket]
  have hdOut : M.deltaOut p Finset.univ = ((1 : ℝ) : WithTop ℝ) := by
    refine le_antisymm ?_ ?_
    · have h1not : (1 : Fin 2) ∉ M.firstChoiceImage p Finset.univ := by
        rw [hFimg]; decide
      have hle := M.deltaOut_le p (T := Finset.univ) (i := 0) (j := 1) (Finset.mem_univ 0)
        h1not (WithTop.coe_lt_top _)
      have hval : M.maxUtilityReal p 0 + p 1 - M.val 0 1 = 1 := by
        rw [hmaxu 0]; norm_num [M, dummyCounterexampleMarket, p, dummyCounterexamplePrice]
      rwa [hval] at hle
    · refine M.le_deltaOut p fun i _ j hjT _ ↦ ?_
      rw [hFimg, Finset.mem_singleton] at hjT
      rcases hfin2 j with rfl | rfl
      · exact absurd rfl hjT
      · rw [hmaxu i]
        exact WithTop.coe_le_coe.mpr (by
          norm_num [M, dummyCounterexampleMarket, p, dummyCounterexamplePrice])
  have hdLit : M.deltaOutLiteral p Finset.univ = ((1 : ℝ) : WithTop ℝ) := by
    refine le_antisymm (le_trans (M.deltaOutLiteral_le_deltaOutPair p Finset.univ)
      (le_trans (M.deltaOutPair_le_deltaOut p Finset.univ) (le_of_eq hdOut))) ?_
    refine M.le_deltaOutLiteral p fun i _ j hnot ↦ ?_
    rw [hfc_iff] at hnot
    rcases hfin2 j with rfl | rfl
    · exact absurd rfl hnot
    · rw [hmaxu i]
      exact WithTop.coe_le_coe.mpr (by
        norm_num [M, dummyCounterexampleMarket, p, dummyCounterexamplePrice])
  refine ⟨M, p, p, fun _ ↦ 0, Finset.univ, {0}, ?_, ?_, hpd, hp0, ⟨0, Finset.mem_univ _⟩,
    hover, hstab, fun _ ↦ le_rfl, ?_, ?_, 0, ?_, ?_⟩
  · intro i j; fin_cases j <;> norm_num [M, dummyCounterexampleMarket]
  · intro i j; norm_num [M, dummyCounterexampleMarket]
  · simp [deltaLiteral, hdLit, hres_top, hmax_top]
  · simp [delta, hdOut, hres_top, hmax_top]
  · rw [hFimg]; exact Finset.mem_singleton_self 0
  · simp only [deltaLiteral, hdLit, hres_top, hmax_top, min_top_right,
      p, dummyCounterexamplePrice, ↓reduceIte]
    exact WithTop.coe_lt_coe.mpr (by norm_num)

/-- **Repaired Lemma 2** (`lem:overdemand`, `main.tex:340–342`, with `j₀ ∉ S` and sharp
out-of-`F_p(T)` step `delta`): if `S` is strictly overdemanded w.r.t. `T` at prices `p`
(with `p dummy = 0`), then for every stable `(μ', p')` with `p' ≥ p`, `p' j ≥ p j + δ`
for all `j ∈ F_p(T)`. -/
theorem overdemand_price_lower_bound (M : Market I J) {p : J → ℝ} (hp : p M.dummy = 0)
    {T : Finset I} {S : Finset J} (hover : M.IsStrictlyOverdemanded p T S)
    {μ' : I → J} {p' : J → ℝ} (hs' : M.IsStable μ' p') (hle : ∀ j, p j ≤ p' j) :
    ∀ j ∈ M.firstChoiceImage p T, p j + M.deltaReal p T ≤ p' j := by
  classical
  obtain ⟨hTne, hdummyS, hsub, hcard_gt⟩ := hover
  have hmatch' := (M.isMatching_iff).mp hs'.isMatching
  have hdummyF : M.dummy ∉ M.firstChoiceImage p T := by
    intro hd
    obtain ⟨i, hiT, hfc⟩ := M.mem_firstChoiceImage.mp hd
    exact hdummyS (hsub i hiT M.dummy ((M.firstChoice_dummy_iff_feasible hp i).mp hfc))
  have hcoe : (M.deltaReal p T : WithTop ℝ) = M.delta p T := M.coe_deltaReal hp hTne hdummyF
  let FT := M.firstChoiceImage p T
  have hFTne : FT.Nonempty := M.firstChoiceImage_nonempty p hTne
  obtain ⟨j₀, hj₀FT, hj₀min⟩ := FT.exists_min_image (fun j ↦ p' j - p j) hFTne
  set δ' : ℝ := p' j₀ - p j₀
  suffices hδ : M.deltaReal p T ≤ δ' by
    intro j hj
    have hmin := hj₀min j hj
    linarith
  by_contra hlt
  push Not at hlt
  have hlt_top : (δ' : WithTop ℝ) < M.delta p T := by
    rw [← hcoe]
    exact WithTop.coe_lt_coe.mpr hlt
  have hlt_out : (δ' : WithTop ℝ) < M.deltaOut p T :=
    lt_of_lt_of_le hlt_top (le_trans (min_le_left _ _) (min_le_left _ _))
  have hlt_res : (δ' : WithTop ℝ) < M.deltaRes p T :=
    lt_of_lt_of_le hlt_top (le_trans (min_le_left _ _) (min_le_right _ _))
  have hlt_max : (δ' : WithTop ℝ) < M.deltaMax p T :=
    lt_of_lt_of_le hlt_top (min_le_right _ _)
  let Aall : Finset J := FT.filter fun j ↦ p' j - p j = δ'
  have hcore : ∀ i ∈ T, ∀ j ∈ Aall, M.FirstChoice p i j →
      ∀ k, M.FeasibleFirstChoice p' i k → M.FeasibleFirstChoice p i k ∧ k ∈ Aall := by
    intro i hiT j hjA hfc_ij k hffc'_ik
    obtain ⟨hfc'_ik, hr'_ik⟩ := (M.feasibleFirstChoice_iff).mp hffc'_ik
    have hp'j : p' j - p j = δ' := (Finset.mem_filter.mp hjA).2
    have hlt_mij : (p' j : WithTop ℝ) < M.maxPrice i j := by
      have heq : p j + δ' = p' j := by linarith
      rw [← heq]
      exact M.add_lt_maxPrice_of_lt_deltaMax p hiT hfc_ij hlt_max
    have hlt_mik' : (p' k : WithTop ℝ) < M.maxPrice i k :=
      hfc'_ik.lt_maxPrice hs'.price_dummy
    have hlt_mik : (p k : WithTop ℝ) < M.maxPrice i k :=
      lt_of_le_of_lt (WithTop.coe_le_coe.mpr (hle k)) hlt_mik'
    have hcomp' : M.val i j - p' j ≤ M.val i k - p' k := by
      have h := (M.firstChoice_iff).mp hfc'_ik j
      rw [M.itemUtility_of_lt hlt_mij, M.itemUtility_of_lt hlt_mik'] at h
      exact WithBot.coe_le_coe.mp h
    have hcomp : M.val i k - p k ≤ M.val i j - p j := by
      have h := (M.firstChoice_iff).mp hfc_ij k
      rw [M.itemUtility_of_lt hlt_mik, M.itemUtility_of_lt (hfc_ij.lt_maxPrice hp)] at h
      exact WithBot.coe_le_coe.mp h
    have hkFT : k ∈ FT := by
      by_contra hnotFT
      have hout := lt_of_lt_of_le hlt_out (M.deltaOut_le p hiT hnotFT hlt_mik)
      have houtR : δ' < M.maxUtilityReal p i + p k - M.val i k := WithTop.coe_lt_coe.mp hout
      rw [hfc_ij.maxUtilityReal_eq hp] at houtR
      have hpk := hle k
      linarith
    have hdk_ge : δ' ≤ p' k - p k := hj₀min k hkFT
    have hfc_ik : M.FirstChoice p i k := by
      by_contra hnotfc
      have hstrict := M.val_sub_lt_maxUtilityReal_of_not_firstChoice hp hlt_mik hnotfc
      rw [hfc_ij.maxUtilityReal_eq hp] at hstrict
      linarith
    have hdk_eq : p' k - p k = δ' := by
      by_contra hne
      have hgt : δ' < p' k - p k := lt_of_le_of_ne hdk_ge (Ne.symm hne)
      linarith
    have hffc_ik : M.FeasibleFirstChoice p i k := by
      by_contra hnotffc
      have hres := lt_of_lt_of_le hlt_res (M.deltaRes_le p hiT hfc_ik hnotffc)
      have hresR : δ' < M.reserve i k - p k := WithTop.coe_lt_coe.mp hres
      linarith
    exact ⟨hffc_ik, Finset.mem_filter.mpr ⟨hkFT, hdk_eq⟩⟩
  let A : Finset J := Aall.filter fun j ↦ j ∈ M.feasibleFirstChoiceImage p T
  by_cases hAne : A.Nonempty
  · have hAS : A ⊆ S := fun j hj ↦ by
      have hjF := (Finset.mem_filter.mp hj).2
      obtain ⟨i, hiT, hffc⟩ := M.mem_feasibleFirstChoiceImage.mp hjF
      exact hsub i hiT j hffc
    let B : Finset I := M.feasibleNeighborsIn p T A
    have hgt : A.card < B.card := hcard_gt A hAS hAne
    have hmaps : ∀ i ∈ B, μ' i ∈ A := by
      intro i hiB
      obtain ⟨hiT, j, hjA, hffc_ij⟩ := (M.mem_feasibleNeighborsIn).mp hiB
      have hjAall : j ∈ Aall := (Finset.mem_filter.mp hjA).1
      have hfc_ij : M.FirstChoice p i j := ((M.feasibleFirstChoice_iff).mp hffc_ij).1
      obtain ⟨hffc_ik, hkAall⟩ := hcore i hiT j hjAall hfc_ij (μ' i) (hs'.feasibleFirstChoice i)
      exact Finset.mem_filter.mpr ⟨hkAall, M.mem_feasibleFirstChoiceImage.mpr ⟨i, hiT, hffc_ik⟩⟩
    have hinj : Set.InjOn μ' (B : Set I) := by
      intro i₁ hi₁ i₂ hi₂ heq
      have hne : μ' i₁ ≠ M.dummy := fun hd ↦ hdummyS (hAS (hd ▸ hmaps i₁ hi₁))
      exact hmatch' heq hne
    have hle_card : B.card ≤ A.card := Finset.card_le_card_of_injOn μ' hmaps hinj
    omega
  · have hj₀Aall : j₀ ∈ Aall := Finset.mem_filter.mpr ⟨hj₀FT, rfl⟩
    obtain ⟨i, hiT, hfc_ij₀⟩ := M.mem_firstChoiceImage.mp hj₀FT
    obtain ⟨hffc_ik, hkAall⟩ := hcore i hiT j₀ hj₀Aall hfc_ij₀ (μ' i) (hs'.feasibleFirstChoice i)
    have hkA : μ' i ∈ A :=
      Finset.mem_filter.mpr ⟨hkAall, M.mem_feasibleFirstChoiceImage.mpr ⟨i, hiT, hffc_ik⟩⟩
    exact hAne ⟨μ' i, hkA⟩

/-- Corollary of **Lemma 2** (`lem:overdemand`, `main.tex:340–342`) for `delta` in `WithTop ℝ`. -/
theorem overdemand_price_lower_bound_withTop (M : Market I J) {p : J → ℝ} (hp : p M.dummy = 0)
    {T : Finset I} {S : Finset J} (hover : M.IsStrictlyOverdemanded p T S)
    {μ' : I → J} {p' : J → ℝ} (hs' : M.IsStable μ' p') (hle : ∀ j, p j ≤ p' j) :
    ∀ j ∈ M.firstChoiceImage p T, (p j : WithTop ℝ) + M.delta p T ≤ (p' j : WithTop ℝ) := by
  have hdummyF : M.dummy ∉ M.firstChoiceImage p T := by
    intro hd
    obtain ⟨i, hiT, hfc⟩ := M.mem_firstChoiceImage.mp hd
    exact hover.2.1 (hover.2.2.1 i hiT M.dummy ((M.firstChoice_dummy_iff_feasible hp i).mp hfc))
  intro j hj
  rw [← M.coe_deltaReal hp hover.1 hdummyF, ← WithTop.coe_add]
  exact WithTop.coe_le_coe.mpr (M.overdemand_price_lower_bound hp hover hs' hle j hj)

/-- Corollary of **Lemma 2** (`lem:overdemand`, `main.tex:340–342`) for the pair-level
step `deltaPair` (using `j ∉ F_p(i), p_j < m_{i,j}`). -/
theorem overdemand_price_lower_bound_pair (M : Market I J) {p : J → ℝ} (hp : p M.dummy = 0)
    {T : Finset I} {S : Finset J} (hover : M.IsStrictlyOverdemanded p T S)
    {μ' : I → J} {p' : J → ℝ} (hs' : M.IsStable μ' p') (hle : ∀ j, p j ≤ p' j) :
    ∀ j ∈ M.firstChoiceImage p T, (p j : WithTop ℝ) + M.deltaPair p T ≤ (p' j : WithTop ℝ) := by
  intro j hj
  exact le_trans (add_le_add le_rfl (M.deltaPair_le_delta p T))
    (M.overdemand_price_lower_bound_withTop hp hover hs' hle j hj)

end DeltaAndLemma2

end Market

end Papers.arxiv_0912_1934
