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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Refutation of the Section 5 Complexity Bounds (Theorem 1 & Theorem 2)

This module establishes a public disproof under standard Lean axioms of the
`O(n k³ log k)` complexity bounds in **Theorem 1** (`thm:feasibleandstable`, `main.tex:239–241`)
and **Theorem 2** (`the:main`, `main.tex:322–324`) for markets with general per-bidder-item
reserve prices `r_{i,j}`.

The proof of Theorem 1 (`main.tex:246`) claims that a matched bidder `i` can only become
unmatched when the price of her matched item `j` reaches `m_{i,j}`. When `r_{i,j}` depends on
`i`, raising the prices of `F_p(T)` also raises prices of items in `F_p(T) \ F̃_p(T)` that are
already matched to bidders outside `T`, unmatching those bidders even when all `m_{i,j} = ∞`.

On the fixed 4-bidder, 5-item family `pingPongMarket M` (`M ≥ 2`) with nonnegative integer
valuations and reserves and all `m_{i,j} = ∞`, every terminating execution trace of the
Modified Hungarian Method (under arbitrary bidder selection, arbitrary valid augmentation, and
both `DeltaMode.sharp` and `DeltaMode.pair`) performs at least `2 * M - 1` outer-loop iterations
and at least `2 * M - 1` inner price updates.

## Main definitions

- `pingPongMarket`: parametric `4`-bidder, `5`-item market family (`M : ℕ`) with nonnegative
  integer valuations and reserves and infinite maximum prices.
- `ppPrice`: two-phase price trajectory `(0, ⌈m/2⌉, ⌈m/2⌉, ⌊m/2⌋, ⌊m/2⌋)` governing every
  execution trace on `pingPongMarket M`.

## Main results

- `pingPongMarket_standing_hypotheses`: verifies `val ≥ 0`, `reserve ≥ 0`, and `maxPrice = ⊤`.
- `modifiedHM_unmatched_without_maxPrice`: direct refutation of `main.tex:246`.
- `pingPongMarket_terminating_trace`: non-vacuity witness showing terminating traces exist for
  every `M ≥ 2` and `mode : DeltaMode`.
- `modifiedHM_refutes_step_bounds`: universal `2 * M - 1` lower bound on both outer iterations
  and inner price updates for all terminating traces on `pingPongMarket M`.
- `modifiedHM_refutes_nk3logk_bound`: universal refutation of any `C * n * k³ * log k` step
  bound (Theorem 1 & Theorem 2) for arbitrary per-bidder-item reserve prices.
-/

namespace Papers.arxiv_0912_1934

open Market

public section

private lemma fin4_cases : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  decide

private lemma fin5_cases : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  decide

/-- Parametric 4-bidder, 5-item market family (`M : ℕ`) with nonnegative integer valuations and
reserves and all `maxPrice = ⊤`. For every `M ≥ 2`, every terminating execution of the Modified
Hungarian Method (regardless of bidder selection, augmentation choice, or `DeltaMode`) takes at
least `2 * M - 1` outer iterations and `2 * M - 1` inner price updates. -/
def pingPongMarket (M : ℕ) : Market (Fin 4) (Fin 5) where
  dummy := 0
  val i j :=
    if (i = 0 ∧ (j = 2 ∨ j = 3 ∨ j = 4)) ∨ (i = 1 ∧ j = 3) ∨
       (i = 2 ∧ (j = 1 ∨ j = 2)) ∨ (i = 3 ∧ j = 1) then ((2 * M : ℕ) : ℝ)
    else if i = 3 ∧ j = 4 then ((2 * M - 1 : ℕ) : ℝ)
    else 0
  reserve i j :=
    if (i = 0 ∧ j = 4) ∨ (i = 2 ∧ j = 2) then (M : ℝ) else 0
  maxPrice _ _ := ⊤
  val_dummy i := by rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp
  reserve_dummy i := by rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp
  maxPrice_dummy _ := rfl

/-- All standing hypotheses of `main.tex` hold on `pingPongMarket M`: nonnegative valuations,
nonnegative reserves, and infinite maximum prices. -/
theorem pingPongMarket_standing_hypotheses (M : ℕ) :
    (∀ i j, 0 ≤ (pingPongMarket M).val i j) ∧
    (∀ i j, 0 ≤ (pingPongMarket M).reserve i j) ∧
    (∀ i j, (pingPongMarket M).maxPrice i j = ⊤) := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun _ _ ↦ rfl⟩
  · rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
      simp only [pingPongMarket] <;> positivity
  · rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
      simp only [pingPongMarket] <;> positivity

/-- The canonical two-phase price trajectory on `pingPongMarket M`:
- `ppPrice (2t) = (0, t, t, t, t)`
- `ppPrice (2t + 1) = (0, t + 1, t + 1, t, t)`. -/
def ppPrice (m : ℕ) : Fin 5 → ℝ :=
  fun j ↦
    if j = 0 then 0
    else if j = 1 ∨ j = 2 then (((m + 1) / 2 : ℕ) : ℝ)
    else ((m / 2 : ℕ) : ℝ)

private lemma ppPrice_zero : ppPrice 0 = fun _ ↦ 0 := by
  funext j
  rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;> simp [ppPrice]

private lemma ppPrice_even_apply (t : ℕ) (j : Fin 5) :
    ppPrice (2 * t) j = if j = 0 then 0 else (t : ℝ) := by
  have h1 : (2 * t + 1) / 2 = t := by omega
  have h2 : (2 * t) / 2 = t := by omega
  rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;> simp [ppPrice, h1, h2]

private lemma ppPrice_odd_apply (t : ℕ) (j : Fin 5) :
    ppPrice (2 * t + 1) j =
      if j = 0 then 0 else if j = 1 ∨ j = 2 then (t : ℝ) + 1 else (t : ℝ) := by
  have h1 : (2 * t + 1 + 1) / 2 = t + 1 := by omega
  have h2 : (2 * t + 1) / 2 = t := by omega
  rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;> simp [ppPrice, h1, h2]

private lemma ppPrice_even (t : ℕ) :
    ppPrice (2 * t) 0 = 0 ∧ ppPrice (2 * t) 1 = t ∧ ppPrice (2 * t) 2 = t ∧
    ppPrice (2 * t) 3 = t ∧ ppPrice (2 * t) 4 = t := by
  simp [ppPrice_even_apply]

private lemma ppPrice_odd (t : ℕ) :
    ppPrice (2 * t + 1) 0 = 0 ∧ ppPrice (2 * t + 1) 1 = (t : ℝ) + 1 ∧
    ppPrice (2 * t + 1) 2 = (t : ℝ) + 1 ∧ ppPrice (2 * t + 1) 3 = t ∧
    ppPrice (2 * t + 1) 4 = t := by
  simp [ppPrice_odd_apply]

private lemma pp_even_fc_ffc {M t : ℕ} (hM : 2 ≤ M) (ht : t < M) :
    (∀ j, (pingPongMarket M).FirstChoice (ppPrice (2 * t)) 0 j ↔ j = 2 ∨ j = 3 ∨ j = 4) ∧
    (∀ j, (pingPongMarket M).FeasibleFirstChoice (ppPrice (2 * t)) 0 j ↔ j = 2 ∨ j = 3) ∧
    (∀ j, (pingPongMarket M).FirstChoice (ppPrice (2 * t)) 1 j ↔ j = 3) ∧
    (∀ j, (pingPongMarket M).FeasibleFirstChoice (ppPrice (2 * t)) 1 j ↔ j = 3) ∧
    (∀ j, (pingPongMarket M).FirstChoice (ppPrice (2 * t)) 2 j ↔ j = 1 ∨ j = 2) ∧
    (∀ j, (pingPongMarket M).FeasibleFirstChoice (ppPrice (2 * t)) 2 j ↔ j = 1) ∧
    (∀ j, (pingPongMarket M).FirstChoice (ppPrice (2 * t)) 3 j ↔ j = 1) ∧
    (∀ j, (pingPongMarket M).FeasibleFirstChoice (ppPrice (2 * t)) 3 j ↔ j = 1) := by
  set mkt := pingPongMarket M
  have hMR : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have htR : (t : ℝ) + 1 ≤ M := by exact_mod_cast ht
  have h2M1 : ((2 * M - 1 : ℕ) : ℝ) = 2 * (M : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hm_top : ∀ i j, mkt.maxPrice i j = ⊤ := fun _ _ ↦ rfl
  have hval_u : ∀ i j, mkt.itemUtility (ppPrice (2 * t)) i j =
      ((mkt.val i j - ppPrice (2 * t) j : ℝ) : WithBot ℝ) :=
    fun i j ↦ mkt.itemUtility_of_lt (by rw [hm_top]; exact WithTop.coe_lt_top _)
  have hfc0 : ∀ j, mkt.FirstChoice (ppPrice (2 * t)) 0 j ↔ j = 2 ∨ j = 3 ∨ j = 4 := by
    intro j; rw [mkt.firstChoice_iff]; constructor
    · intro hle; rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl
      · have h := hle 2; rw [hval_u, hval_u, WithBot.coe_le_coe] at h
        simp [mkt, pingPongMarket, ppPrice_even_apply] at h; linarith
      · have h := hle 2; rw [hval_u, hval_u, WithBot.coe_le_coe] at h
        simp [mkt, pingPongMarket, ppPrice_even_apply] at h; linarith
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl) k <;>
      · rw [hval_u, hval_u, WithBot.coe_le_coe]
        rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;>
          simp [mkt, pingPongMarket, ppPrice_even_apply]; linarith
  have hfc1 : ∀ j, mkt.FirstChoice (ppPrice (2 * t)) 1 j ↔ j = 3 := by
    intro j; rw [mkt.firstChoice_iff]; constructor
    · intro hle; rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;> try rfl
      all_goals
        have h := hle 3; rw [hval_u, hval_u, WithBot.coe_le_coe] at h
        simp [mkt, pingPongMarket, ppPrice_even_apply] at h; linarith
    · rintro rfl k; rw [hval_u, hval_u, WithBot.coe_le_coe]
      rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;>
        simp [mkt, pingPongMarket, ppPrice_even_apply]; linarith
  have hfc2 : ∀ j, mkt.FirstChoice (ppPrice (2 * t)) 2 j ↔ j = 1 ∨ j = 2 := by
    intro j; rw [mkt.firstChoice_iff]; constructor
    · intro hle; rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl
      · have h := hle 1; rw [hval_u, hval_u, WithBot.coe_le_coe] at h
        simp [mkt, pingPongMarket, ppPrice_even_apply] at h; linarith
      · exact Or.inl rfl
      · exact Or.inr rfl
      · have h := hle 1; rw [hval_u, hval_u, WithBot.coe_le_coe] at h
        simp [mkt, pingPongMarket, ppPrice_even_apply] at h; linarith
      · have h := hle 1; rw [hval_u, hval_u, WithBot.coe_le_coe] at h
        simp [mkt, pingPongMarket, ppPrice_even_apply] at h; linarith
    · rintro (rfl | rfl) k <;>
      · rw [hval_u, hval_u, WithBot.coe_le_coe]
        rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;>
          simp [mkt, pingPongMarket, ppPrice_even_apply]; linarith
  have hfc3 : ∀ j, mkt.FirstChoice (ppPrice (2 * t)) 3 j ↔ j = 1 := by
    intro j; rw [mkt.firstChoice_iff]; constructor
    · intro hle; rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl
      · have h := hle 1; rw [hval_u, hval_u, WithBot.coe_le_coe] at h
        simp [mkt, pingPongMarket, ppPrice_even_apply] at h; linarith
      · rfl
      · have h := hle 1; rw [hval_u, hval_u, WithBot.coe_le_coe] at h
        simp [mkt, pingPongMarket, ppPrice_even_apply] at h; linarith
      · have h := hle 1; rw [hval_u, hval_u, WithBot.coe_le_coe] at h
        simp [mkt, pingPongMarket, ppPrice_even_apply] at h; linarith
      · have h := hle 1; rw [hval_u, hval_u, WithBot.coe_le_coe] at h
        simp [mkt, pingPongMarket, ppPrice_even_apply, h2M1] at h; linarith
    · rintro rfl k; rw [hval_u, hval_u, WithBot.coe_le_coe]
      rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl
      · simp [mkt, pingPongMarket, ppPrice_even_apply]; linarith
      · simp [mkt, pingPongMarket, ppPrice_even_apply]
      · simp [mkt, pingPongMarket, ppPrice_even_apply]
      · simp [mkt, pingPongMarket, ppPrice_even_apply]
      · simp [mkt, pingPongMarket, ppPrice_even_apply, h2M1]
  refine ⟨hfc0, fun j ↦ ?_, hfc1, fun j ↦ ?_, hfc2, fun j ↦ ?_, hfc3, fun j ↦ ?_⟩
  · rw [mkt.feasibleFirstChoice_iff, hfc0]
    constructor
    · rintro ⟨rfl | rfl | rfl, hres⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · simp [mkt, pingPongMarket, ppPrice_even_apply] at hres; linarith
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, by simp [mkt, pingPongMarket, ppPrice_even_apply]⟩
      · exact ⟨Or.inr (Or.inl rfl), by simp [mkt, pingPongMarket, ppPrice_even_apply]⟩
  · rw [mkt.feasibleFirstChoice_iff, hfc1]
    exact ⟨And.left, fun h ↦ ⟨h, by subst h; simp [mkt, pingPongMarket, ppPrice_even_apply]⟩⟩
  · rw [mkt.feasibleFirstChoice_iff, hfc2]
    constructor
    · rintro ⟨rfl | rfl, hres⟩
      · rfl
      · simp [mkt, pingPongMarket, ppPrice_even_apply] at hres; linarith
    · rintro rfl
      exact ⟨Or.inl rfl, by simp [mkt, pingPongMarket, ppPrice_even_apply]⟩
  · rw [mkt.feasibleFirstChoice_iff, hfc3]
    exact ⟨And.left, fun h ↦ ⟨h, by subst h; simp [mkt, pingPongMarket, ppPrice_even_apply]⟩⟩

private lemma pp_odd_fc_ffc {M t : ℕ} (hM : 2 ≤ M) (ht : t < M) :
    (∀ j, (pingPongMarket M).FirstChoice (ppPrice (2 * t + 1)) 0 j ↔ j = 3 ∨ j = 4) ∧
    (∀ j, (pingPongMarket M).FeasibleFirstChoice (ppPrice (2 * t + 1)) 0 j ↔ j = 3) ∧
    (∀ j, (pingPongMarket M).FirstChoice (ppPrice (2 * t + 1)) 1 j ↔ j = 3) ∧
    (∀ j, (pingPongMarket M).FeasibleFirstChoice (ppPrice (2 * t + 1)) 1 j ↔ j = 3) ∧
    (∀ j, (pingPongMarket M).FirstChoice (ppPrice (2 * t + 1)) 2 j ↔ j = 1 ∨ j = 2) ∧
    (t + 1 < M →
      ∀ j, (pingPongMarket M).FeasibleFirstChoice (ppPrice (2 * t + 1)) 2 j ↔ j = 1) ∧
    (∀ j, (pingPongMarket M).FirstChoice (ppPrice (2 * t + 1)) 3 j ↔ j = 1 ∨ j = 4) ∧
    (∀ j, (pingPongMarket M).FeasibleFirstChoice (ppPrice (2 * t + 1)) 3 j ↔ j = 1 ∨ j = 4) := by
  set mkt := pingPongMarket M
  have hMR : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have htR : (t : ℝ) + 1 ≤ M := by exact_mod_cast ht
  have h2M1 : ((2 * M - 1 : ℕ) : ℝ) = 2 * (M : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hm_top : ∀ i j, mkt.maxPrice i j = ⊤ := fun _ _ ↦ rfl
  have hval_u : ∀ i j, mkt.itemUtility (ppPrice (2 * t + 1)) i j =
      ((mkt.val i j - ppPrice (2 * t + 1) j : ℝ) : WithBot ℝ) :=
    fun i j ↦ mkt.itemUtility_of_lt (by rw [hm_top]; exact WithTop.coe_lt_top _)
  have hfc0 : ∀ j, mkt.FirstChoice (ppPrice (2 * t + 1)) 0 j ↔ j = 3 ∨ j = 4 := by
    intro j; rw [mkt.firstChoice_iff]; constructor
    · intro hle; rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl
      · have h := hle 3; rw [hval_u, hval_u, WithBot.coe_le_coe] at h
        simp [mkt, pingPongMarket, ppPrice_odd_apply] at h; linarith
      · have h := hle 3; rw [hval_u, hval_u, WithBot.coe_le_coe] at h
        simp [mkt, pingPongMarket, ppPrice_odd_apply] at h; linarith
      · have h := hle 3; rw [hval_u, hval_u, WithBot.coe_le_coe] at h
        simp [mkt, pingPongMarket, ppPrice_odd_apply] at h; linarith
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl) k <;>
      · rw [hval_u, hval_u, WithBot.coe_le_coe]
        rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;>
          simp [mkt, pingPongMarket, ppPrice_odd_apply] <;> linarith
  have hfc1 : ∀ j, mkt.FirstChoice (ppPrice (2 * t + 1)) 1 j ↔ j = 3 := by
    intro j; rw [mkt.firstChoice_iff]; constructor
    · intro hle; rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;> try rfl
      all_goals
        have h := hle 3; rw [hval_u, hval_u, WithBot.coe_le_coe] at h
        simp [mkt, pingPongMarket, ppPrice_odd_apply] at h; linarith
    · rintro rfl k; rw [hval_u, hval_u, WithBot.coe_le_coe]
      rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;>
        simp [mkt, pingPongMarket, ppPrice_odd_apply] <;> linarith
  have hfc2 : ∀ j, mkt.FirstChoice (ppPrice (2 * t + 1)) 2 j ↔ j = 1 ∨ j = 2 := by
    intro j; rw [mkt.firstChoice_iff]; constructor
    · intro hle; rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl
      · have h := hle 1; rw [hval_u, hval_u, WithBot.coe_le_coe] at h
        simp [mkt, pingPongMarket, ppPrice_odd_apply] at h; linarith
      · exact Or.inl rfl
      · exact Or.inr rfl
      · have h := hle 1; rw [hval_u, hval_u, WithBot.coe_le_coe] at h
        simp [mkt, pingPongMarket, ppPrice_odd_apply] at h; linarith
      · have h := hle 1; rw [hval_u, hval_u, WithBot.coe_le_coe] at h
        simp [mkt, pingPongMarket, ppPrice_odd_apply] at h; linarith
    · rintro (rfl | rfl) k <;>
      · rw [hval_u, hval_u, WithBot.coe_le_coe]
        rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;>
          simp [mkt, pingPongMarket, ppPrice_odd_apply] <;> linarith
  have hfc3 : ∀ j, mkt.FirstChoice (ppPrice (2 * t + 1)) 3 j ↔ j = 1 ∨ j = 4 := by
    intro j; rw [mkt.firstChoice_iff]; constructor
    · intro hle; rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl
      · have h := hle 1; rw [hval_u, hval_u, WithBot.coe_le_coe] at h
        simp [mkt, pingPongMarket, ppPrice_odd_apply] at h; linarith
      · exact Or.inl rfl
      · have h := hle 1; rw [hval_u, hval_u, WithBot.coe_le_coe] at h
        simp [mkt, pingPongMarket, ppPrice_odd_apply] at h; linarith
      · have h := hle 1; rw [hval_u, hval_u, WithBot.coe_le_coe] at h
        simp [mkt, pingPongMarket, ppPrice_odd_apply] at h; linarith
      · exact Or.inr rfl
    · rintro (rfl | rfl) k <;>
      · rw [hval_u, hval_u, WithBot.coe_le_coe]
        rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;>
          simp [mkt, pingPongMarket, ppPrice_odd_apply, h2M1] <;> linarith
  refine ⟨hfc0, fun j ↦ ?_, hfc1, fun j ↦ ?_, hfc2, fun ht1 j ↦ ?_, hfc3, fun j ↦ ?_⟩
  · rw [mkt.feasibleFirstChoice_iff, hfc0]
    constructor
    · rintro ⟨rfl | rfl, hres⟩
      · rfl
      · simp [mkt, pingPongMarket, ppPrice_odd_apply] at hres; linarith
    · rintro rfl
      exact ⟨Or.inl rfl, by simp [mkt, pingPongMarket, ppPrice_odd_apply]⟩
  · rw [mkt.feasibleFirstChoice_iff, hfc1]
    exact ⟨And.left, fun h ↦ ⟨h, by subst h; simp [mkt, pingPongMarket, ppPrice_odd_apply]⟩⟩
  · rw [mkt.feasibleFirstChoice_iff, hfc2]
    have ht1R : (t : ℝ) + 1 < M := by exact_mod_cast ht1
    constructor
    · rintro ⟨rfl | rfl, hres⟩
      · rfl
      · simp [mkt, pingPongMarket, ppPrice_odd_apply] at hres; linarith
    · rintro rfl
      refine ⟨Or.inl rfl, ?_⟩
      have hr0 : mkt.reserve 2 1 = 0 := by simp [mkt, pingPongMarket]
      rw [hr0, (ppPrice_odd t).2.1]; positivity
  · rw [mkt.feasibleFirstChoice_iff, hfc3]
    constructor
    · exact And.left
    · rintro (rfl | rfl)
      · refine ⟨Or.inl rfl, ?_⟩
        have hr0 : mkt.reserve 3 1 = 0 := by simp [mkt, pingPongMarket]
        rw [hr0, (ppPrice_odd t).2.1]; positivity
      · exact ⟨Or.inr rfl, by simp [mkt, pingPongMarket, ppPrice_odd_apply]⟩

private lemma pp_no_total_matching {M m : ℕ} (hM : 2 ≤ M) (hm : m < 2 * M)
    {μ : Fin 4 → Option (Fin 5)}
    (hvalid : (pingPongMarket M).IsValidPartialMatching (ppPrice m) μ)
    (htot : ∀ i, (μ i).isSome) : False := by
  obtain ⟨hpm0, hval_edge⟩ := ((pingPongMarket M).isValidPartialMatching_iff).mp hvalid
  have hpm := ((pingPongMarket M).isPartialMatching_iff).mp hpm0
  have hd0 : (pingPongMarket M).dummy = 0 := rfl
  rcases Nat.even_or_odd' m with ⟨t, rfl | rfl⟩
  · have ht : t < M := by omega
    obtain ⟨_, _, _, _, _, hffc2, _, hffc3⟩ := pp_even_fc_ffc hM ht
    obtain ⟨j2, hj2⟩ := Option.isSome_iff_exists.mp (htot 2)
    obtain ⟨j3, hj3⟩ := Option.isSome_iff_exists.mp (htot 3)
    have h2 : j2 = 1 := (hffc2 j2).mp (hval_edge 2 j2 hj2)
    have h3 : j3 = 1 := (hffc3 j3).mp (hval_edge 3 j3 hj3)
    subst h2 h3
    have h23 := hpm hj2 hj3 (by rw [hd0]; decide)
    norm_num at h23
  · have ht : t < M := by omega
    obtain ⟨_, hffc0, _, hffc1, _, _, _, _⟩ := pp_odd_fc_ffc hM ht
    obtain ⟨j0, hj0⟩ := Option.isSome_iff_exists.mp (htot 0)
    obtain ⟨j1, hj1⟩ := Option.isSome_iff_exists.mp (htot 1)
    have h0 : j0 = 3 := (hffc0 j0).mp (hval_edge 0 j0 hj0)
    have h1 : j1 = 3 := (hffc1 j1).mp (hval_edge 1 j1 hj1)
    subst h0 h1
    have h01 := hpm hj0 hj1 (by rw [hd0]; decide)
    norm_num at h01

private lemma pp_innerStep_invariant {mode : DeltaMode} {M m : ℕ} (hM : 2 ≤ M)
    (hm : m < 2 * M - 1) {r : Fin 4} {μ μ' : Fin 4 → Option (Fin 5)} {p' : Fin 5 → ℝ}
    (hvalid : (pingPongMarket M).IsValidPartialMatching (ppPrice m) μ)
    (hstep : (pingPongMarket M).HMInnerStep mode r μ (ppPrice m) μ' p') :
    p' = ppPrice (m + 1) ∧
    ∃ j ∈ (pingPongMarket M).altTreeItems p' μ' r, ∀ i', μ' i' ≠ some j := by
  classical
  set mkt := pingPongMarket M
  obtain ⟨_, hval_edge⟩ := (mkt.isValidPartialMatching_iff).mp hvalid
  obtain ⟨hr, _, hall, hp', hμ'⟩ := (mkt.hmInnerStep_iff mode).mp hstep
  have hdummy0 : mkt.dummy = 0 := rfl
  have hm_top : ∀ i j, mkt.maxPrice i j = ⊤ := fun _ _ ↦ rfl
  have h2M1 : ((2 * M - 1 : ℕ) : ℝ) = 2 * (M : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rcases Nat.even_or_odd' m with ⟨t, rfl | rfl⟩
  · have ht : t < M := by omega
    have htR : (t : ℝ) + 1 ≤ M := by exact_mod_cast ht
    have hMR : (2 : ℝ) ≤ M := by exact_mod_cast hM
    obtain ⟨hp0, hp1, hp2, hp3, hp4⟩ := ppPrice_even t
    obtain ⟨hfc0, hffc0, hfc1, hffc1, hfc2, hffc2, hfc3, hffc3⟩ := pp_even_fc_ffc hM ht
    have hno4 : ∀ i, μ i ≠ some 4 := by
      intro i hi
      have hffc := hval_edge i 4 hi
      rcases fin4_cases i with rfl | rfl | rfl | rfl
      · have := (hffc0 4).mp hffc; rcases this with h | h <;> norm_num at h
      · have := (hffc1 4).mp hffc; norm_num at this
      · have := (hffc2 4).mp hffc; norm_num at this
      · have := (hffc3 4).mp hffc; norm_num at this
    have h2_only_0 : ∀ i, μ i = some 2 → i = 0 := by
      intro i hi
      have hffc := hval_edge i 2 hi
      rcases fin4_cases i with rfl | rfl | rfl | rfl
      · rfl
      · have := (hffc1 2).mp hffc; norm_num at this
      · have := (hffc2 2).mp hffc; norm_num at this
      · have := (hffc3 2).mp hffc; norm_num at this
    have hr_not0 : r ≠ 0 := by
      rintro rfl
      have h2S : (2 : Fin 5) ∈ mkt.altTreeItems (ppPrice (2 * t)) μ 0 :=
        (mkt.mem_altTreeItems).mpr
          ⟨0, mkt.root_mem_altTreeBidders _ _ 0, (hffc0 2).mpr (Or.inl rfl)⟩
      obtain ⟨i', hi'⟩ := hall 2 h2S
      have hi0 := h2_only_0 i' hi'
      subst hi0; rw [hr] at hi'; cases hi'
    have hr_not1 : r ≠ 1 := by
      rintro rfl
      have h3S : (3 : Fin 5) ∈ mkt.altTreeItems (ppPrice (2 * t)) μ 1 :=
        (mkt.mem_altTreeItems).mpr ⟨1, mkt.root_mem_altTreeBidders _ _ 1, (hffc1 3).mpr rfl⟩
      obtain ⟨i', hi'⟩ := hall 3 h3S
      have hffc' := hval_edge i' 3 hi'
      have hi0 : i' = 0 := by
        rcases fin4_cases i' with rfl | rfl | rfl | rfl
        · rfl
        · rw [hr] at hi'; cases hi'
        · have := (hffc2 3).mp hffc'; norm_num at this
        · have := (hffc3 3).mp hffc'; norm_num at this
      subst hi0
      have h0T : (0 : Fin 4) ∈ mkt.altTreeBidders (ppPrice (2 * t)) μ 1 :=
        mkt.mem_altTreeBidders_of_matched_item h3S (by rw [hdummy0]; decide) hi'
      have h2S : (2 : Fin 5) ∈ mkt.altTreeItems (ppPrice (2 * t)) μ 1 :=
        (mkt.mem_altTreeItems).mpr ⟨0, h0T, (hffc0 2).mpr (Or.inl rfl)⟩
      obtain ⟨i2, hi2⟩ := hall 2 h2S
      have hi2_0 := h2_only_0 i2 hi2
      subst hi2_0; rw [hi'] at hi2; norm_num at hi2
    have hr23 : r = 2 ∨ r = 3 := by
      rcases fin4_cases r with rfl | rfl | rfl | rfl
      · exact absurd rfl hr_not0
      · exact absurd rfl hr_not1
      · exact Or.inl rfl
      · exact Or.inr rfl
    have h1S : (1 : Fin 5) ∈ mkt.altTreeItems (ppPrice (2 * t)) μ r := by
      rcases hr23 with rfl | rfl
      · exact (mkt.mem_altTreeItems).mpr ⟨2, mkt.root_mem_altTreeBidders _ _ 2, (hffc2 1).mpr rfl⟩
      · exact (mkt.mem_altTreeItems).mpr ⟨3, mkt.root_mem_altTreeBidders _ _ 3, (hffc3 1).mpr rfl⟩
    obtain ⟨m1, hm1⟩ := hall 1 h1S
    have hm1_23 : m1 = 2 ∨ m1 = 3 := by
      have hffc := hval_edge m1 1 hm1
      rcases fin4_cases m1 with rfl | rfl | rfl | rfl
      · have := (hffc0 1).mp hffc; rcases this with h | h <;> norm_num at h
      · have := (hffc1 1).mp hffc; norm_num at this
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hm1_ne : m1 ≠ r := fun h ↦ by subst h; rw [hr] at hm1; cases hm1
    have hT_eq : mkt.altTreeBidders (ppPrice (2 * t)) μ r = ({2, 3} : Finset (Fin 4)) := by
      ext i
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hi
        obtain ⟨d, hreach⟩ := (mkt.mem_altTreeBidders).mp hi
        have hsub : ∀ d' i', mkt.AltReachBidder (ppPrice (2 * t)) μ r i' d' →
            i' = 2 ∨ i' = 3 := by
          intro d'
          induction d' with
          | zero => intro i' h0; cases h0; exact hr23
          | succ d'' ih =>
            intro i' hs
            cases hs with
            | @step ip _ jj _ hrp hffcp _ hμp =>
              have hjj1 : jj = 1 := by
                rcases ih ip hrp with rfl | rfl
                · exact (hffc2 jj).mp hffcp
                · exact (hffc3 jj).mp hffcp
              subst hjj1
              have hffci := hval_edge i' 1 hμp
              rcases fin4_cases i' with rfl | rfl | rfl | rfl
              · have := (hffc0 1).mp hffci; rcases this with h | h <;> norm_num at h
              · have := (hffc1 1).mp hffci; norm_num at this
              · exact Or.inl rfl
              · exact Or.inr rfl
        exact hsub d i hreach
      · intro h23
        by_cases hir : i = r
        · subst hir; exact mkt.root_mem_altTreeBidders _ _ i
        · have him1 : i = m1 := by
            rcases hr23 with rfl | rfl <;> rcases hm1_23 with rfl | rfl <;>
              rcases h23 with rfl | rfl <;> first | rfl | exact absurd rfl hir |
                exact absurd rfl hm1_ne
          subst him1
          exact mkt.mem_altTreeBidders_of_matched_item h1S (by rw [hdummy0]; decide) hm1
    have hF_eq : mkt.firstChoiceImage (ppPrice (2 * t)) ({2, 3} : Finset (Fin 4)) =
        ({1, 2} : Finset (Fin 5)) := by
      ext j
      simp only [mkt.mem_firstChoiceImage, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl | rfl, hfc⟩
        · exact (hfc2 j).mp hfc
        · exact Or.inl ((hfc3 j).mp hfc)
      · rintro (rfl | rfl)
        · exact ⟨2, Or.inl rfl, (hfc2 1).mpr (Or.inl rfl)⟩
        · exact ⟨2, Or.inl rfl, (hfc2 2).mpr (Or.inr rfl)⟩
    have hpd : ppPrice (2 * t) mkt.dummy = 0 := hp0
    have hmaxU2 : mkt.maxUtilityReal (ppPrice (2 * t)) 2 = 2 * (M : ℝ) - t := by
      have h := ((hfc2 1).mpr (Or.inl rfl)).maxUtilityReal_eq hpd
      rw [hp1] at h; simpa [mkt, pingPongMarket] using h
    have hmaxU3 : mkt.maxUtilityReal (ppPrice (2 * t)) 3 = 2 * (M : ℝ) - t := by
      have h := ((hfc3 1).mpr rfl).maxUtilityReal_eq hpd
      rw [hp1] at h; simpa [mkt, pingPongMarket] using h
    have h1_le_dPair : (1 : WithTop ℝ) ≤ mkt.deltaPair (ppPrice (2 * t)) ({2, 3} : Finset _) := by
      rw [mkt.le_deltaPair_iff]
      refine ⟨?_, ?_, ?_⟩
      · refine mkt.le_deltaOutPair (ppPrice (2 * t)) fun i hi j hnot _ ↦ ?_
        apply WithTop.coe_le_coe.mpr
        rcases Finset.mem_insert.mp hi with rfl | hi3
        · rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl
          · rw [hmaxU2, hp0]; simp [mkt, pingPongMarket]; linarith
          · exact absurd ((hfc2 1).mpr (Or.inl rfl)) hnot
          · exact absurd ((hfc2 2).mpr (Or.inr rfl)) hnot
          · rw [hmaxU2, hp3]; simp [mkt, pingPongMarket]; linarith
          · rw [hmaxU2, hp4]; simp [mkt, pingPongMarket]; linarith
        · rcases Finset.mem_singleton.mp hi3 with rfl
          rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl
          · rw [hmaxU3, hp0]; simp [mkt, pingPongMarket]; linarith
          · exact absurd ((hfc3 1).mpr rfl) hnot
          · rw [hmaxU3, hp2]; simp [mkt, pingPongMarket]; linarith
          · rw [hmaxU3, hp3]; simp [mkt, pingPongMarket]; linarith
          · rw [hmaxU3, hp4]; simp [mkt, pingPongMarket, h2M1]
      · refine mkt.le_deltaRes (ppPrice (2 * t)) fun i hi j hfc hnf ↦ ?_
        apply WithTop.coe_le_coe.mpr
        rcases Finset.mem_insert.mp hi with rfl | hi3
        · rcases (hfc2 j).mp hfc with rfl | rfl
          · exact absurd ((hffc2 1).mpr rfl) hnf
          · rw [hp2]; simp [mkt, pingPongMarket]; linarith
        · rcases Finset.mem_singleton.mp hi3 with rfl
          have hj1 := (hfc3 j).mp hfc
          subst hj1; exact absurd ((hffc3 1).mpr rfl) hnf
      · refine mkt.le_deltaMax (ppPrice (2 * t)) fun i _ j _ ↦ ?_; rw [hm_top]; simp
    have hd_le_1 : mkt.delta (ppPrice (2 * t)) ({2, 3} : Finset _) ≤ (1 : ℝ) := by
      calc mkt.delta (ppPrice (2 * t)) ({2, 3} : Finset _)
          ≤ mkt.deltaOut (ppPrice (2 * t)) ({2, 3} : Finset _) := mkt.delta_le_deltaOut _ _
        _ ≤ ((mkt.maxUtilityReal (ppPrice (2 * t)) 3 + ppPrice (2 * t) 4 -
              mkt.val 3 4 : ℝ) : WithTop ℝ) :=
            mkt.deltaOut_le (ppPrice (2 * t))
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self 3))
              (by rw [hF_eq]; decide) (by rw [hm_top]; exact WithTop.coe_lt_top _)
        _ = (1 : ℝ) := by
            congr 1; rw [hmaxU3, hp4]; simp [mkt, pingPongMarket, h2M1]
    have hd_le_dPair := mkt.deltaPair_le_delta (ppPrice (2 * t)) ({2, 3} : Finset _)
    have hd_eq : mkt.delta (ppPrice (2 * t)) ({2, 3} : Finset _) = (1 : ℝ) :=
      le_antisymm hd_le_1 (le_trans h1_le_dPair hd_le_dPair)
    have hdPair_eq : mkt.deltaPair (ppPrice (2 * t)) ({2, 3} : Finset _) = (1 : ℝ) :=
      le_antisymm (le_trans hd_le_dPair hd_le_1) h1_le_dPair
    have hstep_eq : mkt.hmStepSize mode (ppPrice (2 * t)) ({2, 3} : Finset _) = 1 := by
      cases mode with
      | sharp =>
        rw [mkt.hmStepSize_sharp]
        have hcoe := mkt.coe_deltaReal (p := ppPrice (2 * t)) (T := ({2, 3} : Finset _))
          hpd (Finset.insert_nonempty 2 {3}) (by rw [hF_eq, hdummy0]; decide)
        rw [hd_eq] at hcoe; exact WithTop.coe_injective hcoe
      | pair =>
        rw [mkt.hmStepSize_pair]
        have hcoe := mkt.coe_deltaPairReal (p := ppPrice (2 * t)) (T := ({2, 3} : Finset _))
          hpd (Finset.insert_nonempty 2 {3}) (by rw [hF_eq, hdummy0]; decide)
        rw [hdPair_eq] at hcoe; exact WithTop.coe_injective hcoe
    have hp'_eq : p' = ppPrice (2 * t + 1) := by
      funext j
      rw [hp', hT_eq]
      obtain ⟨hq0, hq1, hq2, hq3, hq4⟩ := ppPrice_odd t
      rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl
      · rw [mkt.hmPriceUpdate_of_notMem mode (by rw [hF_eq]; decide), hp0, hq0]
      · rw [mkt.hmPriceUpdate_of_mem mode (by rw [hF_eq]; decide), hstep_eq, hp1, hq1]
      · rw [mkt.hmPriceUpdate_of_mem mode (by rw [hF_eq]; decide), hstep_eq, hp2, hq2]
      · rw [mkt.hmPriceUpdate_of_notMem mode (by rw [hF_eq]; decide), hp3, hq3]
      · rw [mkt.hmPriceUpdate_of_notMem mode (by rw [hF_eq]; decide), hp4, hq4]
    refine ⟨hp'_eq, 4, ?_, ?_⟩
    · obtain ⟨_, _, _, _, hfc2', _, _, hffc3'⟩ := pp_odd_fc_ffc hM ht
      have h3T' : (3 : Fin 4) ∈ mkt.altTreeBidders p' μ' r := by
        rcases hr23 with rfl | rfl
        · have hm1_3 : m1 = 3 := by
            rcases hm1_23 with rfl | rfl
            · exact absurd rfl hm1_ne
            · rfl
          subst hm1_3
          have hffc21' : mkt.FeasibleFirstChoice p' 2 1 := by
            rw [hp'_eq, mkt.feasibleFirstChoice_iff]
            have hr0 : mkt.reserve 2 1 = 0 := by simp [mkt, pingPongMarket]
            exact ⟨(hfc2' 1).mpr (Or.inl rfl), by rw [hr0, (ppPrice_odd t).2.1]; positivity⟩
          have hμ'3 : μ' 3 = some 1 := by
            rw [hμ', mkt.hmFilterMatching_eq_some_iff]
            exact ⟨hm1, hp'_eq ▸ (hffc3' 1).mpr (Or.inl rfl)⟩
          exact mkt.mem_altTreeBidders_of_matched_item
            ((mkt.mem_altTreeItems).mpr ⟨2, mkt.root_mem_altTreeBidders _ _ 2, hffc21'⟩)
            (by rw [hdummy0]; decide) hμ'3
        · exact mkt.root_mem_altTreeBidders _ _ 3
      exact (mkt.mem_altTreeItems).mpr ⟨3, h3T', hp'_eq ▸ (hffc3' 4).mpr (Or.inr rfl)⟩
    · intro i' hi'
      rw [hμ', mkt.hmFilterMatching_eq_some_iff] at hi'
      exact hno4 i' hi'.1
  · have ht1 : t + 1 < M := by omega
    have ht : t < M := by omega
    have ht1R : (t : ℝ) + 2 ≤ M := by exact_mod_cast ht1
    have hMR : (2 : ℝ) ≤ M := by exact_mod_cast hM
    obtain ⟨hp0, hp1, hp2, hp3, hp4⟩ := ppPrice_odd t
    obtain ⟨hfc0, hffc0, hfc1, hffc1, hfc2, hffc2_fn, hfc3, hffc3⟩ := pp_odd_fc_ffc hM ht
    have hffc2 := hffc2_fn ht1
    have hno2 : ∀ i, μ i ≠ some 2 := by
      intro i hi
      have hffc := hval_edge i 2 hi
      rcases fin4_cases i with rfl | rfl | rfl | rfl
      · have := (hffc0 2).mp hffc; norm_num at this
      · have := (hffc1 2).mp hffc; norm_num at this
      · have := (hffc2 2).mp hffc; norm_num at this
      · have := (hffc3 2).mp hffc; rcases this with h | h <;> norm_num at h
    have h4_only_3 : ∀ i, μ i = some 4 → i = 3 := by
      intro i hi
      have hffc := hval_edge i 4 hi
      rcases fin4_cases i with rfl | rfl | rfl | rfl
      · have := (hffc0 4).mp hffc; norm_num at this
      · have := (hffc1 4).mp hffc; norm_num at this
      · have := (hffc2 4).mp hffc; norm_num at this
      · rfl
    have hr_not3 : r ≠ 3 := by
      rintro rfl
      have h4S : (4 : Fin 5) ∈ mkt.altTreeItems (ppPrice (2 * t + 1)) μ 3 :=
        (mkt.mem_altTreeItems).mpr
          ⟨3, mkt.root_mem_altTreeBidders _ _ 3, (hffc3 4).mpr (Or.inr rfl)⟩
      obtain ⟨i', hi'⟩ := hall 4 h4S
      have hi3 := h4_only_3 i' hi'
      subst hi3; rw [hr] at hi'; cases hi'
    have hr_not2 : r ≠ 2 := by
      rintro rfl
      have h1S : (1 : Fin 5) ∈ mkt.altTreeItems (ppPrice (2 * t + 1)) μ 2 :=
        (mkt.mem_altTreeItems).mpr ⟨2, mkt.root_mem_altTreeBidders _ _ 2, (hffc2 1).mpr rfl⟩
      obtain ⟨i', hi'⟩ := hall 1 h1S
      have hffc' := hval_edge i' 1 hi'
      have hi3 : i' = 3 := by
        rcases fin4_cases i' with rfl | rfl | rfl | rfl
        · have := (hffc0 1).mp hffc'; norm_num at this
        · have := (hffc1 1).mp hffc'; norm_num at this
        · rw [hr] at hi'; cases hi'
        · rfl
      subst hi3
      have h3T : (3 : Fin 4) ∈ mkt.altTreeBidders (ppPrice (2 * t + 1)) μ 2 :=
        mkt.mem_altTreeBidders_of_matched_item h1S (by rw [hdummy0]; decide) hi'
      have h4S : (4 : Fin 5) ∈ mkt.altTreeItems (ppPrice (2 * t + 1)) μ 2 :=
        (mkt.mem_altTreeItems).mpr ⟨3, h3T, (hffc3 4).mpr (Or.inr rfl)⟩
      obtain ⟨i4, hi4⟩ := hall 4 h4S
      have hi4_3 := h4_only_3 i4 hi4
      subst hi4_3; rw [hi'] at hi4; norm_num at hi4
    have hr01 : r = 0 ∨ r = 1 := by
      rcases fin4_cases r with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hr_not2
      · exact absurd rfl hr_not3
    have h3S : (3 : Fin 5) ∈ mkt.altTreeItems (ppPrice (2 * t + 1)) μ r := by
      rcases hr01 with rfl | rfl
      · exact (mkt.mem_altTreeItems).mpr ⟨0, mkt.root_mem_altTreeBidders _ _ 0, (hffc0 3).mpr rfl⟩
      · exact (mkt.mem_altTreeItems).mpr ⟨1, mkt.root_mem_altTreeBidders _ _ 1, (hffc1 3).mpr rfl⟩
    obtain ⟨m3, hm3⟩ := hall 3 h3S
    have hm3_01 : m3 = 0 ∨ m3 = 1 := by
      have hffc := hval_edge m3 3 hm3
      rcases fin4_cases m3 with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · have := (hffc2 3).mp hffc; norm_num at this
      · have := (hffc3 3).mp hffc; rcases this with h | h <;> norm_num at h
    have hm3_ne : m3 ≠ r := fun h ↦ by subst h; rw [hr] at hm3; cases hm3
    have hT_eq : mkt.altTreeBidders (ppPrice (2 * t + 1)) μ r = ({0, 1} : Finset (Fin 4)) := by
      ext i
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hi
        obtain ⟨d, hreach⟩ := (mkt.mem_altTreeBidders).mp hi
        have hsub : ∀ d' i', mkt.AltReachBidder (ppPrice (2 * t + 1)) μ r i' d' →
            i' = 0 ∨ i' = 1 := by
          intro d'
          induction d' with
          | zero => intro i' h0; cases h0; exact hr01
          | succ d'' ih =>
            intro i' hs
            cases hs with
            | @step ip _ jj _ hrp hffcp _ hμp =>
              have hjj3 : jj = 3 := by
                rcases ih ip hrp with rfl | rfl
                · exact (hffc0 jj).mp hffcp
                · exact (hffc1 jj).mp hffcp
              subst hjj3
              have hffci := hval_edge i' 3 hμp
              rcases fin4_cases i' with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
              · have := (hffc2 3).mp hffci; norm_num at this
              · have := (hffc3 3).mp hffci; rcases this with h | h <;> norm_num at h
        exact hsub d i hreach
      · intro h01
        by_cases hir : i = r
        · subst hir; exact mkt.root_mem_altTreeBidders _ _ i
        · have him3 : i = m3 := by
            rcases hr01 with rfl | rfl <;> rcases hm3_01 with rfl | rfl <;>
              rcases h01 with rfl | rfl <;> first | rfl | exact absurd rfl hir |
                exact absurd rfl hm3_ne
          subst him3
          exact mkt.mem_altTreeBidders_of_matched_item h3S (by rw [hdummy0]; decide) hm3
    have hF_eq : mkt.firstChoiceImage (ppPrice (2 * t + 1)) ({0, 1} : Finset (Fin 4)) =
        ({3, 4} : Finset (Fin 5)) := by
      ext j
      simp only [mkt.mem_firstChoiceImage, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl | rfl, hfc⟩
        · exact (hfc0 j).mp hfc
        · exact Or.inl ((hfc1 j).mp hfc)
      · rintro (rfl | rfl)
        · exact ⟨0, Or.inl rfl, (hfc0 3).mpr (Or.inl rfl)⟩
        · exact ⟨0, Or.inl rfl, (hfc0 4).mpr (Or.inr rfl)⟩
    have hpd : ppPrice (2 * t + 1) mkt.dummy = 0 := hp0
    have hmaxU0 : mkt.maxUtilityReal (ppPrice (2 * t + 1)) 0 = 2 * (M : ℝ) - t := by
      have h := ((hfc0 3).mpr (Or.inl rfl)).maxUtilityReal_eq hpd
      rw [hp3] at h; simpa [mkt, pingPongMarket] using h
    have hmaxU1 : mkt.maxUtilityReal (ppPrice (2 * t + 1)) 1 = 2 * (M : ℝ) - t := by
      have h := ((hfc1 3).mpr rfl).maxUtilityReal_eq hpd
      rw [hp3] at h; simpa [mkt, pingPongMarket] using h
    have h1_le_dPair :
        (1 : WithTop ℝ) ≤ mkt.deltaPair (ppPrice (2 * t + 1)) ({0, 1} : Finset _) := by
      rw [mkt.le_deltaPair_iff]
      refine ⟨?_, ?_, ?_⟩
      · refine mkt.le_deltaOutPair (ppPrice (2 * t + 1)) fun i hi j hnot _ ↦ ?_
        apply WithTop.coe_le_coe.mpr
        rcases Finset.mem_insert.mp hi with rfl | hi1
        · rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl
          · rw [hmaxU0, hp0]; simp [mkt, pingPongMarket]; linarith
          · rw [hmaxU0, hp1]; simp [mkt, pingPongMarket]; linarith
          · rw [hmaxU0, hp2]; simp [mkt, pingPongMarket]; linarith
          · exact absurd ((hfc0 3).mpr (Or.inl rfl)) hnot
          · exact absurd ((hfc0 4).mpr (Or.inr rfl)) hnot
        · rcases Finset.mem_singleton.mp hi1 with rfl
          rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl
          · rw [hmaxU1, hp0]; simp [mkt, pingPongMarket]; linarith
          · rw [hmaxU1, hp1]; simp [mkt, pingPongMarket]; linarith
          · rw [hmaxU1, hp2]; simp [mkt, pingPongMarket]; linarith
          · exact absurd ((hfc1 3).mpr rfl) hnot
          · rw [hmaxU1, hp4]; simp [mkt, pingPongMarket]; linarith
      · refine mkt.le_deltaRes (ppPrice (2 * t + 1)) fun i hi j hfc hnf ↦ ?_
        apply WithTop.coe_le_coe.mpr
        rcases Finset.mem_insert.mp hi with rfl | hi1
        · rcases (hfc0 j).mp hfc with rfl | rfl
          · exact absurd ((hffc0 3).mpr rfl) hnf
          · rw [hp4]; simp [mkt, pingPongMarket]; linarith
        · rcases Finset.mem_singleton.mp hi1 with rfl
          have hj3 := (hfc1 j).mp hfc
          subst hj3; exact absurd ((hffc1 3).mpr rfl) hnf
      · refine mkt.le_deltaMax (ppPrice (2 * t + 1)) fun i _ j _ ↦ ?_; rw [hm_top]; simp
    have hd_le_1 : mkt.delta (ppPrice (2 * t + 1)) ({0, 1} : Finset _) ≤ (1 : ℝ) := by
      calc mkt.delta (ppPrice (2 * t + 1)) ({0, 1} : Finset _)
          ≤ mkt.deltaOut (ppPrice (2 * t + 1)) ({0, 1} : Finset _) := mkt.delta_le_deltaOut _ _
        _ ≤ ((mkt.maxUtilityReal (ppPrice (2 * t + 1)) 0 + ppPrice (2 * t + 1) 2 -
              mkt.val 0 2 : ℝ) : WithTop ℝ) :=
            mkt.deltaOut_le (ppPrice (2 * t + 1)) (Finset.mem_insert_self 0 {1})
              (by rw [hF_eq]; decide) (by rw [hm_top]; exact WithTop.coe_lt_top _)
        _ = (1 : ℝ) := by
            congr 1; rw [hmaxU0, hp2]; simp [mkt, pingPongMarket]; linarith
    have hd_le_dPair := mkt.deltaPair_le_delta (ppPrice (2 * t + 1)) ({0, 1} : Finset _)
    have hd_eq : mkt.delta (ppPrice (2 * t + 1)) ({0, 1} : Finset _) = (1 : ℝ) :=
      le_antisymm hd_le_1 (le_trans h1_le_dPair hd_le_dPair)
    have hdPair_eq : mkt.deltaPair (ppPrice (2 * t + 1)) ({0, 1} : Finset _) = (1 : ℝ) :=
      le_antisymm (le_trans hd_le_dPair hd_le_1) h1_le_dPair
    have hstep_eq : mkt.hmStepSize mode (ppPrice (2 * t + 1)) ({0, 1} : Finset _) = 1 := by
      cases mode with
      | sharp =>
        rw [mkt.hmStepSize_sharp]
        have hcoe := mkt.coe_deltaReal (p := ppPrice (2 * t + 1)) (T := ({0, 1} : Finset _))
          hpd (Finset.insert_nonempty 0 {1}) (by rw [hF_eq, hdummy0]; decide)
        rw [hd_eq] at hcoe; exact WithTop.coe_injective hcoe
      | pair =>
        rw [mkt.hmStepSize_pair]
        have hcoe := mkt.coe_deltaPairReal (p := ppPrice (2 * t + 1)) (T := ({0, 1} : Finset _))
          hpd (Finset.insert_nonempty 0 {1}) (by rw [hF_eq, hdummy0]; decide)
        rw [hdPair_eq] at hcoe; exact WithTop.coe_injective hcoe
    have hp'_eq : p' = ppPrice (2 * t + 1 + 1) := by
      funext j
      rw [hp', hT_eq]
      have heq2 : 2 * t + 1 + 1 = 2 * (t + 1) := by omega
      rw [heq2]
      obtain ⟨hq0, hq1, hq2, hq3, hq4⟩ := ppPrice_even (t + 1)
      rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl
      · rw [mkt.hmPriceUpdate_of_notMem mode (by rw [hF_eq]; decide), hp0, hq0]
      · rw [mkt.hmPriceUpdate_of_notMem mode (by rw [hF_eq]; decide), hp1, hq1]; push_cast; ring
      · rw [mkt.hmPriceUpdate_of_notMem mode (by rw [hF_eq]; decide), hp2, hq2]; push_cast; ring
      · rw [mkt.hmPriceUpdate_of_mem mode (by rw [hF_eq]; decide), hstep_eq, hp3, hq3]
        push_cast; ring
      · rw [mkt.hmPriceUpdate_of_mem mode (by rw [hF_eq]; decide), hstep_eq, hp4, hq4]
        push_cast; ring
    refine ⟨hp'_eq, 2, ?_, ?_⟩
    · have heq2 : 2 * t + 1 + 1 = 2 * (t + 1) := by omega
      obtain ⟨_, hffc0', _, hffc1', _, _, _, _⟩ := pp_even_fc_ffc hM ht1
      have h0T' : (0 : Fin 4) ∈ mkt.altTreeBidders p' μ' r := by
        rcases hr01 with rfl | rfl
        · exact mkt.root_mem_altTreeBidders _ _ 0
        · have hm3_0 : m3 = 0 := by
            rcases hm3_01 with rfl | rfl
            · rfl
            · exact absurd rfl hm3_ne
          subst hm3_0
          have hμ'0 : μ' 0 = some 3 := by
            rw [hμ', mkt.hmFilterMatching_eq_some_iff]
            exact ⟨hm3, by rw [hp'_eq, heq2]; exact (hffc0' 3).mpr (Or.inr rfl)⟩
          exact mkt.mem_altTreeBidders_of_matched_item
            ((mkt.mem_altTreeItems).mpr
              ⟨1, mkt.root_mem_altTreeBidders _ _ 1,
                by rw [hp'_eq, heq2]; exact (hffc1' 3).mpr rfl⟩)
            (by rw [hdummy0]; decide) hμ'0
      exact (mkt.mem_altTreeItems).mpr
        ⟨0, h0T', by rw [hp'_eq, heq2]; exact (hffc0' 2).mpr (Or.inl rfl)⟩
    · intro i' hi'
      rw [hμ', mkt.hmFilterMatching_eq_some_iff] at hi'
      exact hno2 i' hi'.1

private lemma pp_outerStep_invariant {mode : DeltaMode} {M m : ℕ} (hM : 2 ≤ M)
    (hm : m < 2 * M - 1) {μ μ' : Fin 4 → Option (Fin 5)} {p' : Fin 5 → ℝ} {k : ℕ}
    (hvalid : (pingPongMarket M).IsValidPartialMatching (ppPrice m) μ)
    (hstep : (pingPongMarket M).HMOuterStep mode μ (ppPrice m) μ' p' k) :
    (k = 0 ∧ p' = ppPrice m) ∨ (k = 1 ∧ p' = ppPrice (m + 1)) := by
  obtain ⟨r, μ₁, _, hinner, _, _⟩ := ((pingPongMarket M).hmOuterStep_iff mode).mp hstep
  cases hinner with
  | refl => exact Or.inl ⟨rfl, rfl⟩
  | step h1 hrest =>
    obtain ⟨hp2, j, hjS, hunm⟩ := pp_innerStep_invariant hM hm hvalid h1
    cases hrest with
    | refl => exact Or.inr ⟨rfl, hp2⟩
    | step h2 _ =>
      exfalso
      obtain ⟨_, _, hall2, _, _⟩ := ((pingPongMarket M).hmInnerStep_iff mode).mp h2
      obtain ⟨i', hi'⟩ := hall2 j hjS
      exact hunm i' hi'

private lemma pp_trace_lower_bound {mode : DeltaMode} {M : ℕ} (hM : 2 ≤ M)
    {μ₀ μ : Fin 4 → Option (Fin 5)} {p₀ p : Fin 5 → ℝ} {o s : ℕ}
    (htrace : (pingPongMarket M).HMTrace mode μ₀ p₀ μ p o s) :
    ∀ m ≤ 2 * M - 1, p₀ = ppPrice m →
      (pingPongMarket M).IsValidPartialMatching (ppPrice m) μ₀ →
      (∀ i, (μ i).isSome) →
      2 * M - 1 - m ≤ o ∧ 2 * M - 1 - m ≤ s := by
  induction htrace with
  | refl μ p =>
    intro m hm hp0 hvalid htot
    subst hp0
    exact False.elim (pp_no_total_matching hM (by omega) hvalid htot)
  | @step μ₁ μ₂ μ₃ p₁ p₂ p₃ k o s houter hrest ih =>
    intro m hm hp1 hvalid htot
    subst hp1
    by_cases hmeq : m = 2 * M - 1
    · subst hmeq; omega
    · have hmlt : m < 2 * M - 1 := by omega
      have hdummy_m : ppPrice m (pingPongMarket M).dummy = 0 := by
        simp [pingPongMarket, ppPrice]
      have hnonneg_m : ∀ j, 0 ≤ ppPrice m j := by
        intro j; rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
          simp only [ppPrice] <;> positivity
      have hvalid2 := (houter.preserves hvalid hdummy_m hnonneg_m).1
      rcases pp_outerStep_invariant hM hmlt hvalid houter with ⟨rfl, hp2⟩ | ⟨rfl, hp2⟩
      · obtain ⟨ho, hs⟩ := ih m hm hp2 (hp2 ▸ hvalid2) htot
        omega
      · obtain ⟨ho, hs⟩ := ih (m + 1) (by omega) hp2 (hp2 ▸ hvalid2) htot
        omega

private def ppMatchingA : Fin 4 → Option (Fin 5) :=
  fun i ↦ if i = 0 then some 2 else if i = 1 then some 3 else if i = 2 then some 1 else none

private lemma pp_phase0_trace (mode : DeltaMode) {M : ℕ} (hM : 2 ≤ M) :
    (pingPongMarket M).HMTrace mode (fun _ ↦ none) (ppPrice 0) ppMatchingA (ppPrice 0) 3 0 := by
  classical
  set mkt := pingPongMarket M
  let μ0 : Fin 4 → Option (Fin 5) := fun _ ↦ none
  let μ1 : Fin 4 → Option (Fin 5) := fun i ↦ if i = 0 then some 2 else none
  let μ2 : Fin 4 → Option (Fin 5) := fun i ↦
    if i = 0 then some 2 else if i = 1 then some 3 else none
  obtain ⟨_, hffc0, _, hffc1, _, hffc2, _, _⟩ := pp_even_fc_ffc hM (t := 0) (by omega)
  have hs1 : mkt.HMOuterStep mode μ0 (ppPrice 0) μ1 (ppPrice 0) 0 := by
    rw [mkt.hmOuterStep_iff]
    exact ⟨0, μ0, rfl, HMInnerSteps.refl _ _,
      Or.inr ⟨2, (mkt.mem_altTreeItems).mpr
        ⟨0, mkt.root_mem_altTreeBidders _ _ 0, (hffc0 2).mpr (Or.inl rfl)⟩,
        fun _ ↦ by simp [μ0]⟩,
      IsAltAugment.direct rfl ((hffc0 2).mpr (Or.inl rfl)) (Or.inr fun _ ↦ by simp [μ0])
        (by simp [μ1]) (fun k hk ↦ by simp [μ1, μ0, hk])⟩
  have hs2 : mkt.HMOuterStep mode μ1 (ppPrice 0) μ2 (ppPrice 0) 0 := by
    rw [mkt.hmOuterStep_iff]
    exact ⟨1, μ1, by simp [μ1], HMInnerSteps.refl _ _,
      Or.inr ⟨3, (mkt.mem_altTreeItems).mpr
        ⟨1, mkt.root_mem_altTreeBidders _ _ 1, (hffc1 3).mpr rfl⟩,
        fun i' ↦ by rcases fin4_cases i' with rfl | rfl | rfl | rfl <;> simp [μ1]⟩,
      IsAltAugment.direct (by simp [μ1]) ((hffc1 3).mpr rfl)
        (Or.inr fun i' ↦ by rcases fin4_cases i' with rfl | rfl | rfl | rfl <;> simp [μ1])
        (by simp [μ2])
        (fun k hk ↦ by rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp_all [μ1, μ2])⟩
  have hs3 : mkt.HMOuterStep mode μ2 (ppPrice 0) ppMatchingA (ppPrice 0) 0 := by
    rw [mkt.hmOuterStep_iff]
    exact ⟨2, μ2, by simp [μ2], HMInnerSteps.refl _ _,
      Or.inr ⟨1, (mkt.mem_altTreeItems).mpr
        ⟨2, mkt.root_mem_altTreeBidders _ _ 2, (hffc2 1).mpr rfl⟩,
        fun i' ↦ by rcases fin4_cases i' with rfl | rfl | rfl | rfl <;> simp [μ2]⟩,
      IsAltAugment.direct (by simp [μ2]) ((hffc2 1).mpr rfl)
        (Or.inr fun i' ↦ by rcases fin4_cases i' with rfl | rfl | rfl | rfl <;> simp [μ2])
        (by simp [ppMatchingA])
        (fun k hk ↦ by
          rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp_all [μ2, ppMatchingA])⟩
  exact HMTrace.step hs1 (HMTrace.step hs2 (HMTrace.step hs3 (HMTrace.refl _ _)))

/-- **Direct Refutation of `main.tex:246`**: even when all maximum prices are `∞`, a matched
bidder (`0`, matched to item `2`) can become unmatched during a single `HMInnerStep` (on
`pingPongMarket 3`), refuting the central claim in the proof of Theorem 1 (`main.tex:246`) that
a matched bidder can only become unmatched upon hitting `m_{i,j}`. -/
theorem modifiedHM_unmatched_without_maxPrice (mode : DeltaMode) :
    (∀ i j, (pingPongMarket 3).maxPrice i j = ⊤) ∧
    ∃ (μ μ' : Fin 4 → Option (Fin 5)) (p p' : Fin 5 → ℝ) (o s : ℕ),
      (pingPongMarket 3).HMTrace mode (fun _ ↦ none) (fun _ ↦ 0) μ p o s ∧
      (pingPongMarket 3).HMInnerStep mode 3 μ p μ' p' ∧
      μ 0 = some 2 ∧ μ' 0 = none := by
  classical
  set mkt := pingPongMarket 3
  have hM : (2 : ℕ) ≤ 3 := by omega
  obtain ⟨_, _, _, _, _, hffc2, _, hffc3⟩ := pp_even_fc_ffc hM (t := 0) (by omega)
  obtain ⟨_, hffc0_1, _, _, _, _, _, _⟩ := pp_odd_fc_ffc hM (t := 0) (by omega)
  have htrace : mkt.HMTrace mode (fun _ ↦ none) (fun _ ↦ 0) ppMatchingA (ppPrice 0) 3 0 := by
    rw [← ppPrice_zero]; exact pp_phase0_trace mode hM
  have hvalid3 : mkt.IsValidPartialMatching (ppPrice 0) ppMatchingA := by
    have hinit : mkt.IsValidPartialMatching (fun _ ↦ 0) (fun _ ↦ none) :=
      (mkt.isValidPartialMatching_iff).mpr ⟨mkt.isPartialMatching_empty, fun _ _ h ↦ by cases h⟩
    exact (htrace.preserves hinit rfl (fun _ ↦ le_rfl)).1
  have hS3 : mkt.altTreeItems (ppPrice 0) ppMatchingA 3 = ({1} : Finset (Fin 5)) := by
    ext j
    simp only [mkt.mem_altTreeItems, Finset.mem_singleton]
    constructor
    · rintro ⟨i, hiT, hffc⟩
      obtain ⟨d, hreach⟩ := (mkt.mem_altTreeBidders).mp hiT
      have h23 : ∀ d' i', mkt.AltReachBidder (ppPrice 0) ppMatchingA 3 i' d' →
          i' = 2 ∨ i' = 3 := by
        intro d'
        induction d' with
        | zero => intro i' h0; cases h0; exact Or.inr rfl
        | succ d'' ih =>
          intro i' hs
          cases hs with
          | @step ip _ jj _ hrp hffcp _ hμp =>
            have hjj : jj = 1 := by
              rcases ih ip hrp with rfl | rfl
              · exact (hffc2 jj).mp hffcp
              · exact (hffc3 jj).mp hffcp
            subst hjj
            rcases fin4_cases i' with rfl | rfl | rfl | rfl <;> simp [ppMatchingA] at hμp ⊢
      rcases h23 d i hreach with rfl | rfl
      · exact (hffc2 j).mp hffc
      · exact (hffc3 j).mp hffc
    · rintro rfl
      exact ⟨3, mkt.root_mem_altTreeBidders _ _ 3, (hffc3 1).mpr rfl⟩
  set p' := mkt.hmPriceUpdate mode (ppPrice 0) (mkt.altTreeBidders (ppPrice 0) ppMatchingA 3)
  set μ' := mkt.hmFilterMatching p' ppMatchingA
  have hinner : mkt.HMInnerStep mode 3 ppMatchingA (ppPrice 0) μ' p' := by
    rw [mkt.hmInnerStep_iff]
    refine ⟨by simp [ppMatchingA], by rw [hS3]; decide, ?_, rfl, rfl⟩
    intro j hj; rw [hS3, Finset.mem_singleton] at hj; subst hj
    exact ⟨2, by simp [ppMatchingA]⟩
  have hp'_eq : p' = ppPrice 1 := (pp_innerStep_invariant hM (m := 0) (by omega) hvalid3 hinner).1
  have hμ'0 : μ' 0 = none := by
    by_contra hne
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hne
    have ⟨hμ, hffc⟩ := (mkt.hmFilterMatching_eq_some_iff p').mp hj
    have hj2 : j = 2 := Option.some.inj (by simpa [ppMatchingA] using hμ.symm)
    subst hj2
    rw [hp'_eq] at hffc
    have := (hffc0_1 2).mp hffc
    norm_num at this
  exact ⟨fun _ _ ↦ rfl, ppMatchingA, μ', ppPrice 0, p', 3, 0, htrace, hinner,
    by simp [ppMatchingA], hμ'0⟩

/-- **Non-vacuity witness for `pingPongMarket M`**: for every `M ≥ 2` and every `mode`, there
exists a terminating execution trace of the Modified HM starting from `(∅, 0)` (which outputs
the bidder-optimal matching at `p = (0, M, M, M, M)`). -/
theorem pingPongMarket_terminating_trace (mode : DeltaMode) {M : ℕ} (hM : 2 ≤ M) :
    ∃ (μ : Fin 4 → Option (Fin 5)) (p : Fin 5 → ℝ) (o s : ℕ),
      (pingPongMarket M).HMTrace mode (fun _ ↦ none) (fun _ ↦ 0) μ p o s ∧
      ∀ i : Fin 4, (μ i).isSome := by
  classical
  set mkt := pingPongMarket M
  let μ0 : Fin 4 → Option (Fin 5) := fun _ ↦ none
  let μA : Fin 4 → Option (Fin 5) := fun i ↦
    if i = 0 then some 2 else if i = 1 then some 3 else if i = 2 then some 1 else none
  let μMid : Fin 4 → Option (Fin 5) := fun i ↦
    if i = 1 then some 3 else if i = 2 then some 1 else none
  let μB : Fin 4 → Option (Fin 5) := fun i ↦
    if i = 1 then some 3 else if i = 2 then some 1 else if i = 3 then some 4 else none
  let μC : Fin 4 → Option (Fin 5) := fun i ↦
    if i = 0 then some 4 else if i = 1 then some 3 else if i = 2 then some 1 else none
  let μFinal : Fin 4 → Option (Fin 5) := fun i ↦
    if i = 0 then some 4 else if i = 1 then some 3 else if i = 2 then some 2 else some 1
  have htrace_trans : ∀ {μa μb μc : Fin 4 → Option (Fin 5)} {pa pb pc : Fin 5 → ℝ}
      {o1 s1 o2 s2 : ℕ},
      mkt.HMTrace mode μa pa μb pb o1 s1 →
      mkt.HMTrace mode μb pb μc pc o2 s2 →
      mkt.HMTrace mode μa pa μc pc (o1 + o2) (s1 + s2) := by
    intro μa μb μc pa pb pc o1 s1 o2 s2 h1 h2
    induction h1 with
    | refl => simpa using h2
    | @step _ _ _ _ _ _ k o s ho _ ih =>
      have := HMTrace.step ho (ih h2)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
  have hphase0 : mkt.HMTrace mode μ0 (ppPrice 0) μA (ppPrice 0) 3 0 :=
    pp_phase0_trace mode hM
  have hstepA : ∀ t < M,
      mkt.HMOuterStep mode μA (ppPrice (2 * t)) μB (ppPrice (2 * t + 1)) 1 := by
    intro t ht
    obtain ⟨_, hffc0, _, hffc1, _, hffc2, _, hffc3⟩ := pp_even_fc_ffc hM ht
    obtain ⟨_, hffc0', _, hffc1', hfc2', _, _, hffc3'⟩ := pp_odd_fc_ffc hM ht
    have hvalidA : mkt.IsValidPartialMatching (ppPrice (2 * t)) μA := by
      rw [mkt.isValidPartialMatching_iff]
      refine ⟨(mkt.isPartialMatching_iff).mpr ?_, fun i j hij ↦ ?_⟩
      · intro i₁ i₂ j h1 h2 _
        rcases fin4_cases i₁ with rfl | rfl | rfl | rfl <;>
          rcases fin4_cases i₂ with rfl | rfl | rfl | rfl <;>
          first | rfl | (rw [← h1] at h2; simp [μA] at h2)
      · rcases fin4_cases i with rfl | rfl | rfl | rfl
        · have hj : j = 2 := Option.some.inj (by simpa [μA] using hij.symm)
          subst hj; exact (hffc0 2).mpr (Or.inl rfl)
        · have hj : j = 3 := Option.some.inj (by simpa [μA] using hij.symm)
          subst hj; exact (hffc1 3).mpr rfl
        · have hj : j = 1 := Option.some.inj (by simpa [μA] using hij.symm)
          subst hj; exact (hffc2 1).mpr rfl
        · simp [μA] at hij
    have hS_A : mkt.altTreeItems (ppPrice (2 * t)) μA 3 = ({1} : Finset (Fin 5)) := by
      ext j
      simp only [mkt.mem_altTreeItems, Finset.mem_singleton]
      constructor
      · rintro ⟨i, hiT, hffc⟩
        obtain ⟨d, hreach⟩ := (mkt.mem_altTreeBidders).mp hiT
        have h23 : ∀ d' i', mkt.AltReachBidder (ppPrice (2 * t)) μA 3 i' d' →
            i' = 2 ∨ i' = 3 := by
          intro d'
          induction d' with
          | zero => intro i' h0; cases h0; exact Or.inr rfl
          | succ d'' ih =>
            intro i' hs
            cases hs with
            | @step ip _ jj _ hrp hffcp _ hμp =>
              have hjj : jj = 1 := by
                rcases ih ip hrp with rfl | rfl
                · exact (hffc2 jj).mp hffcp
                · exact (hffc3 jj).mp hffcp
              subst hjj
              rcases fin4_cases i' with rfl | rfl | rfl | rfl <;> simp [μA] at hμp ⊢
        rcases h23 d i hreach with rfl | rfl
        · exact (hffc2 j).mp hffc
        · exact (hffc3 j).mp hffc
      · rintro rfl
        exact ⟨3, mkt.root_mem_altTreeBidders _ _ 3, (hffc3 1).mpr rfl⟩
    set p1 := mkt.hmPriceUpdate mode (ppPrice (2 * t))
      (mkt.altTreeBidders (ppPrice (2 * t)) μA 3)
    set μ1' := mkt.hmFilterMatching p1 μA
    have hinner : mkt.HMInnerStep mode 3 μA (ppPrice (2 * t)) μ1' p1 := by
      have hd0 : mkt.dummy = 0 := rfl
      rw [mkt.hmInnerStep_iff]
      refine ⟨by simp [μA], by rw [hS_A, hd0]; decide, ?_, rfl, rfl⟩
      intro j hj; rw [hS_A, Finset.mem_singleton] at hj; subst hj
      exact ⟨2, by simp [μA]⟩
    have hp1_eq : p1 = ppPrice (2 * t + 1) :=
      (pp_innerStep_invariant hM (m := 2 * t) (by omega) hvalidA hinner).1
    have hμ1'_eq : μ1' = μMid := by
      funext i
      rcases fin4_cases i with rfl | rfl | rfl | rfl
      · simp only [μMid, show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide, ↓reduceIte]
        by_contra hne
        obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hne
        have ⟨hμ, hffc⟩ := (mkt.hmFilterMatching_eq_some_iff p1).mp hj
        have hj2 : j = 2 := Option.some.inj (by simpa [μA] using hμ.symm)
        subst hj2; rw [hp1_eq] at hffc
        have := (hffc0' 2).mp hffc; norm_num at this
      · exact (mkt.hmFilterMatching_eq_some_iff p1).mpr
          ⟨by simp [μA], hp1_eq ▸ (hffc1' 3).mpr rfl⟩
      · exact (mkt.hmFilterMatching_eq_some_iff p1).mpr
          ⟨by simp [μA], by
            rw [hp1_eq, mkt.feasibleFirstChoice_iff]
            have hr0 : mkt.reserve 2 1 = 0 := by simp [mkt, pingPongMarket]
            exact ⟨(hfc2' 1).mpr (Or.inl rfl), by rw [hr0, (ppPrice_odd t).2.1]; positivity⟩⟩
      · exact mkt.hmFilterMatching_of_none p1 (by simp [μA])
    rw [hp1_eq, hμ1'_eq] at hinner
    rw [mkt.hmOuterStep_iff]
    refine ⟨3, μMid, by simp [μA], HMInnerSteps.step hinner (HMInnerSteps.refl _ _),
      Or.inr ⟨4, ?_, ?_⟩, ?_⟩
    · exact (mkt.mem_altTreeItems).mpr
        ⟨3, mkt.root_mem_altTreeBidders _ _ 3, (hffc3' 4).mpr (Or.inr rfl)⟩
    · intro i'; rcases fin4_cases i' with rfl | rfl | rfl | rfl <;> simp [μMid]
    · exact IsAltAugment.direct (by simp [μMid]) ((hffc3' 4).mpr (Or.inr rfl))
        (Or.inr fun i' ↦ by rcases fin4_cases i' with rfl | rfl | rfl | rfl <;> simp [μMid])
        (by simp [μB])
        (fun k hk ↦ by rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp_all [μMid, μB])
  have hstepB : ∀ t, t + 1 < M →
      mkt.HMOuterStep mode μB (ppPrice (2 * t + 1)) μA (ppPrice (2 * (t + 1))) 1 := by
    intro t ht1
    have ht : t < M := by omega
    obtain ⟨_, hffc0, _, hffc1, _, hffc2_fn, _, hffc3⟩ := pp_odd_fc_ffc hM ht
    have hffc2 := hffc2_fn ht1
    obtain ⟨_, hffc0', _, hffc1', _, hffc2', _, hffc3'⟩ := pp_even_fc_ffc hM ht1
    have hvalidB : mkt.IsValidPartialMatching (ppPrice (2 * t + 1)) μB := by
      rw [mkt.isValidPartialMatching_iff]
      refine ⟨(mkt.isPartialMatching_iff).mpr ?_, fun i j hij ↦ ?_⟩
      · intro i₁ i₂ j h1 h2 _
        rcases fin4_cases i₁ with rfl | rfl | rfl | rfl <;>
          rcases fin4_cases i₂ with rfl | rfl | rfl | rfl <;>
          first | rfl | (rw [← h1] at h2; simp [μB] at h2)
      · rcases fin4_cases i with rfl | rfl | rfl | rfl
        · simp [μB] at hij
        · have hj : j = 3 := Option.some.inj (by simpa [μB] using hij.symm)
          subst hj; exact (hffc1 3).mpr rfl
        · have hj : j = 1 := Option.some.inj (by simpa [μB] using hij.symm)
          subst hj; exact (hffc2 1).mpr rfl
        · have hj : j = 4 := Option.some.inj (by simpa [μB] using hij.symm)
          subst hj; exact (hffc3 4).mpr (Or.inr rfl)
    have hS_B : mkt.altTreeItems (ppPrice (2 * t + 1)) μB 0 = ({3} : Finset (Fin 5)) := by
      ext j
      simp only [mkt.mem_altTreeItems, Finset.mem_singleton]
      constructor
      · rintro ⟨i, hiT, hffc⟩
        obtain ⟨d, hreach⟩ := (mkt.mem_altTreeBidders).mp hiT
        have h01 : ∀ d' i', mkt.AltReachBidder (ppPrice (2 * t + 1)) μB 0 i' d' →
            i' = 0 ∨ i' = 1 := by
          intro d'
          induction d' with
          | zero => intro i' h0; cases h0; exact Or.inl rfl
          | succ d'' ih =>
            intro i' hs
            cases hs with
            | @step ip _ jj _ hrp hffcp _ hμp =>
              have hjj : jj = 3 := by
                rcases ih ip hrp with rfl | rfl
                · exact (hffc0 jj).mp hffcp
                · exact (hffc1 jj).mp hffcp
              subst hjj
              rcases fin4_cases i' with rfl | rfl | rfl | rfl <;> simp [μB] at hμp ⊢
        rcases h01 d i hreach with rfl | rfl
        · exact (hffc0 j).mp hffc
        · exact (hffc1 j).mp hffc
      · rintro rfl
        exact ⟨0, mkt.root_mem_altTreeBidders _ _ 0, (hffc0 3).mpr rfl⟩
    set p2 := mkt.hmPriceUpdate mode (ppPrice (2 * t + 1))
      (mkt.altTreeBidders (ppPrice (2 * t + 1)) μB 0)
    set μ2' := mkt.hmFilterMatching p2 μB
    have hinner : mkt.HMInnerStep mode 0 μB (ppPrice (2 * t + 1)) μ2' p2 := by
      have hd0 : mkt.dummy = 0 := rfl
      rw [mkt.hmInnerStep_iff]
      refine ⟨by simp [μB], by rw [hS_B, hd0]; decide, ?_, rfl, rfl⟩
      intro j hj; rw [hS_B, Finset.mem_singleton] at hj; subst hj
      exact ⟨1, by simp [μB]⟩
    have hp2_eq : p2 = ppPrice (2 * (t + 1)) := by
      have h := (pp_innerStep_invariant hM (m := 2 * t + 1) (by omega) hvalidB hinner).1
      have heq : 2 * t + 1 + 1 = 2 * (t + 1) := by omega
      rwa [heq] at h
    have hμ2'_eq : μ2' = μMid := by
      funext i
      rcases fin4_cases i with rfl | rfl | rfl | rfl
      · exact mkt.hmFilterMatching_of_none p2 (by simp [μB])
      · exact (mkt.hmFilterMatching_eq_some_iff p2).mpr
          ⟨by simp [μB], hp2_eq ▸ (hffc1' 3).mpr rfl⟩
      · exact (mkt.hmFilterMatching_eq_some_iff p2).mpr
          ⟨by simp [μB], hp2_eq ▸ (hffc2' 1).mpr rfl⟩
      · simp only [μMid, show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide, ↓reduceIte]
        by_contra hne
        obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hne
        have ⟨hμ, hffc⟩ := (mkt.hmFilterMatching_eq_some_iff p2).mp hj
        have hj4 : j = 4 := Option.some.inj (by simpa [μB] using hμ.symm)
        subst hj4; rw [hp2_eq] at hffc
        have := (hffc3' 4).mp hffc; norm_num at this
    rw [hp2_eq, hμ2'_eq] at hinner
    rw [mkt.hmOuterStep_iff]
    refine ⟨0, μMid, by simp [μB], HMInnerSteps.step hinner (HMInnerSteps.refl _ _),
      Or.inr ⟨2, ?_, ?_⟩, ?_⟩
    · exact (mkt.mem_altTreeItems).mpr
        ⟨0, mkt.root_mem_altTreeBidders _ _ 0, (hffc0' 2).mpr (Or.inl rfl)⟩
    · intro i'; rcases fin4_cases i' with rfl | rfl | rfl | rfl <;> simp [μMid]
    · exact IsAltAugment.direct (by simp [μMid]) ((hffc0' 2).mpr (Or.inl rfl))
        (Or.inr fun i' ↦ by rcases fin4_cases i' with rfl | rfl | rfl | rfl <;> simp [μMid])
        (by simp [μA])
        (fun k hk ↦ by rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp_all [μMid, μA])
  have hloop : ∀ t < M, ∃ o s, mkt.HMTrace mode μA (ppPrice 0) μA (ppPrice (2 * t)) o s := by
    intro t
    induction t with
    | zero => intro _; exact ⟨0, 0, HMTrace.refl _ _⟩
    | succ t ih =>
      intro ht
      obtain ⟨o, s, htr⟩ := ih (by omega)
      have h2steps : mkt.HMTrace mode μA (ppPrice (2 * t)) μA (ppPrice (2 * (t + 1))) 2 2 :=
        HMTrace.step (hstepA t (by omega)) (HMTrace.step (hstepB t ht) (HMTrace.refl _ _))
      exact ⟨o + 2, s + 2, htrace_trans htr h2steps⟩
  obtain ⟨oL, sL, htrL⟩ := hloop (M - 1) (by omega)
  have htrB : mkt.HMTrace mode μ0 (ppPrice 0) μB (ppPrice (2 * (M - 1) + 1))
      (3 + oL + 1) (0 + sL + 1) :=
    htrace_trans (htrace_trans hphase0 htrL)
      (HMTrace.step (hstepA (M - 1) (by omega)) (HMTrace.refl _ _))
  set tLast := M - 1
  have htLast : tLast < M := by omega
  have htLastR : (tLast : ℝ) = (M : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hMR : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have h2M1 : ((2 * M - 1 : ℕ) : ℝ) = 2 * (M : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hm_top : ∀ i j, mkt.maxPrice i j = ⊤ := fun _ _ ↦ rfl
  obtain ⟨hfc0L, hffc0L, hfc1L, hffc1L, _, _, _, _⟩ := pp_odd_fc_ffc hM htLast
  obtain ⟨hp0L, hp1L, hp2L, hp3L, hp4L⟩ := ppPrice_odd tLast
  set pStar := ppPrice (2 * M)
  have ⟨hs0, hs1, hs2, hs3, hs4⟩ := ppPrice_even M
  have hval_uS : ∀ i j, mkt.itemUtility pStar i j = ((mkt.val i j - pStar j : ℝ) : WithBot ℝ) :=
    fun i j ↦ mkt.itemUtility_of_lt (by rw [hm_top]; exact WithTop.coe_lt_top _)
  have hffcS_04 : mkt.FeasibleFirstChoice pStar 0 4 := by
    rw [mkt.feasibleFirstChoice_iff, mkt.firstChoice_iff]
    refine ⟨fun k ↦ ?_, by simp [mkt, pingPongMarket, pStar, ppPrice_even_apply]⟩
    rw [hval_uS, hval_uS, WithBot.coe_le_coe]
    rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;>
      simp [mkt, pingPongMarket, pStar, ppPrice_even_apply]; linarith
  have hffcS_13 : mkt.FeasibleFirstChoice pStar 1 3 := by
    rw [mkt.feasibleFirstChoice_iff, mkt.firstChoice_iff]
    refine ⟨fun k ↦ ?_, by simp [mkt, pingPongMarket, pStar, ppPrice_even_apply]⟩
    rw [hval_uS, hval_uS, WithBot.coe_le_coe]
    rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;>
      simp [mkt, pingPongMarket, pStar, ppPrice_even_apply]; linarith
  have hffcS_21 : mkt.FeasibleFirstChoice pStar 2 1 := by
    rw [mkt.feasibleFirstChoice_iff, mkt.firstChoice_iff]
    refine ⟨fun k ↦ ?_, by simp [mkt, pingPongMarket, pStar, ppPrice_even_apply]⟩
    rw [hval_uS, hval_uS, WithBot.coe_le_coe]
    rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;>
      simp [mkt, pingPongMarket, pStar, ppPrice_even_apply]; linarith
  have hffcS_22 : mkt.FeasibleFirstChoice pStar 2 2 := by
    rw [mkt.feasibleFirstChoice_iff, mkt.firstChoice_iff]
    refine ⟨fun k ↦ ?_, by simp [mkt, pingPongMarket, pStar, ppPrice_even_apply]⟩
    rw [hval_uS, hval_uS, WithBot.coe_le_coe]
    rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;>
      simp [mkt, pingPongMarket, pStar, ppPrice_even_apply]; linarith
  have hffcS_31 : mkt.FeasibleFirstChoice pStar 3 1 := by
    rw [mkt.feasibleFirstChoice_iff, mkt.firstChoice_iff]
    refine ⟨fun k ↦ ?_, by simp [mkt, pingPongMarket, pStar, ppPrice_even_apply]⟩
    rw [hval_uS, hval_uS, WithBot.coe_le_coe]
    rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl
    · simp [mkt, pingPongMarket, pStar, ppPrice_even_apply]; linarith
    · simp [mkt, pingPongMarket, pStar, ppPrice_even_apply]
    · simp [mkt, pingPongMarket, pStar, ppPrice_even_apply]
    · simp [mkt, pingPongMarket, pStar, ppPrice_even_apply]
    · simp [mkt, pingPongMarket, pStar, ppPrice_even_apply, h2M1]
  have hnot_34S : ¬ mkt.FeasibleFirstChoice pStar 3 4 := by
    intro hffc
    have hle := ((mkt.firstChoice_iff).mp ((mkt.feasibleFirstChoice_iff).mp hffc).1) 1
    rw [hval_uS, hval_uS, WithBot.coe_le_coe] at hle
    simp [mkt, pingPongMarket, pStar, ppPrice_even_apply, h2M1] at hle; linarith
  have hd0 : mkt.dummy = 0 := rfl
  have hT_L : mkt.altTreeBidders (ppPrice (2 * tLast + 1)) μB 0 = ({0, 1} : Finset (Fin 4)) := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hi
      obtain ⟨d, hreach⟩ := (mkt.mem_altTreeBidders).mp hi
      have h01 : ∀ d' i', mkt.AltReachBidder (ppPrice (2 * tLast + 1)) μB 0 i' d' →
          i' = 0 ∨ i' = 1 := by
        intro d'
        induction d' with
        | zero => intro i' h0; cases h0; exact Or.inl rfl
        | succ d'' ih =>
          intro i' hs
          cases hs with
          | @step ip _ jj _ hrp hffcp _ hμp =>
            have hjj : jj = 3 := by
              rcases ih ip hrp with rfl | rfl
              · exact (hffc0L jj).mp hffcp
              · exact (hffc1L jj).mp hffcp
            subst hjj
            rcases fin4_cases i' with rfl | rfl | rfl | rfl <;> simp [μB] at hμp ⊢
      exact h01 d i hreach
    · rintro (rfl | rfl)
      · exact mkt.root_mem_altTreeBidders _ _ 0
      · exact mkt.mem_altTreeBidders_of_matched_item
          ((mkt.mem_altTreeItems).mpr
            ⟨0, mkt.root_mem_altTreeBidders _ _ 0, (hffc0L 3).mpr rfl⟩)
          (by rw [hd0]; decide) (by simp [μB])
  have hS_L : mkt.altTreeItems (ppPrice (2 * tLast + 1)) μB 0 = ({3} : Finset (Fin 5)) := by
    ext j
    simp only [mkt.mem_altTreeItems, hT_L, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl | rfl, hffc⟩
      · exact (hffc0L j).mp hffc
      · exact (hffc1L j).mp hffc
    · rintro rfl; exact ⟨0, Or.inl rfl, (hffc0L 3).mpr rfl⟩
  have hF_L : mkt.firstChoiceImage (ppPrice (2 * tLast + 1)) ({0, 1} : Finset (Fin 4)) =
      ({3, 4} : Finset (Fin 5)) := by
    ext j
    simp only [mkt.mem_firstChoiceImage, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl | rfl, hfc⟩
      · exact (hfc0L j).mp hfc
      · exact Or.inl ((hfc1L j).mp hfc)
    · rintro (rfl | rfl)
      · exact ⟨0, Or.inl rfl, (hfc0L 3).mpr (Or.inl rfl)⟩
      · exact ⟨0, Or.inl rfl, (hfc0L 4).mpr (Or.inr rfl)⟩
  have hpdL : ppPrice (2 * tLast + 1) mkt.dummy = 0 := hp0L
  have hmaxU0L : mkt.maxUtilityReal (ppPrice (2 * tLast + 1)) 0 = (M : ℝ) + 1 := by
    have h := ((hfc0L 3).mpr (Or.inl rfl)).maxUtilityReal_eq hpdL
    rw [hp3L, htLastR] at h
    have hv : mkt.val 0 3 = 2 * (M : ℝ) := by simp [mkt, pingPongMarket]
    rw [hv] at h; linarith
  have hmaxU1L : mkt.maxUtilityReal (ppPrice (2 * tLast + 1)) 1 = (M : ℝ) + 1 := by
    have h := ((hfc1L 3).mpr rfl).maxUtilityReal_eq hpdL
    rw [hp3L, htLastR] at h
    have hv : mkt.val 1 3 = 2 * (M : ℝ) := by simp [mkt, pingPongMarket]
    rw [hv] at h; linarith
  have hstepL_eq : mkt.hmStepSize mode (ppPrice (2 * tLast + 1)) ({0, 1} : Finset _) = 1 := by
    have h1_le_dPair :
        (1 : WithTop ℝ) ≤ mkt.deltaPair (ppPrice (2 * tLast + 1)) ({0, 1} : Finset _) := by
      rw [mkt.le_deltaPair_iff]
      refine ⟨?_, ?_, ?_⟩
      · refine mkt.le_deltaOutPair (ppPrice (2 * tLast + 1)) fun i hi j hnot _ ↦ ?_
        apply WithTop.coe_le_coe.mpr
        rcases Finset.mem_insert.mp hi with rfl | hi1
        · rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl
          · rw [hmaxU0L, hp0L]; simp [mkt, pingPongMarket]
          · rw [hmaxU0L, hp1L, htLastR]; simp [mkt, pingPongMarket]; linarith
          · rw [hmaxU0L, hp2L, htLastR]; simp [mkt, pingPongMarket]; linarith
          · exact absurd ((hfc0L 3).mpr (Or.inl rfl)) hnot
          · exact absurd ((hfc0L 4).mpr (Or.inr rfl)) hnot
        · rcases Finset.mem_singleton.mp hi1 with rfl
          rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl
          · rw [hmaxU1L, hp0L]; simp [mkt, pingPongMarket]
          · rw [hmaxU1L, hp1L, htLastR]; simp [mkt, pingPongMarket]; linarith
          · rw [hmaxU1L, hp2L, htLastR]; simp [mkt, pingPongMarket]; linarith
          · exact absurd ((hfc1L 3).mpr rfl) hnot
          · rw [hmaxU1L, hp4L, htLastR]; simp [mkt, pingPongMarket]; linarith
      · refine mkt.le_deltaRes (ppPrice (2 * tLast + 1)) fun i hi j hfc hnf ↦ ?_
        apply WithTop.coe_le_coe.mpr
        rcases Finset.mem_insert.mp hi with rfl | hi1
        · rcases (hfc0L j).mp hfc with rfl | rfl
          · exact absurd ((hffc0L 3).mpr rfl) hnf
          · rw [hp4L, htLastR]; simp [mkt, pingPongMarket]
        · rcases Finset.mem_singleton.mp hi1 with rfl
          have hj3 := (hfc1L j).mp hfc
          subst hj3; exact absurd ((hffc1L 3).mpr rfl) hnf
      · refine mkt.le_deltaMax (ppPrice (2 * tLast + 1)) fun i _ j _ ↦ ?_; rw [hm_top]; simp
    have hd_le_1 : mkt.delta (ppPrice (2 * tLast + 1)) ({0, 1} : Finset _) ≤ (1 : ℝ) := by
      calc mkt.delta (ppPrice (2 * tLast + 1)) ({0, 1} : Finset _)
          ≤ mkt.deltaOut (ppPrice (2 * tLast + 1)) ({0, 1} : Finset _) := mkt.delta_le_deltaOut _ _
        _ ≤ ((mkt.maxUtilityReal (ppPrice (2 * tLast + 1)) 0 + ppPrice (2 * tLast + 1) 2 -
              mkt.val 0 2 : ℝ) : WithTop ℝ) :=
            mkt.deltaOut_le (ppPrice (2 * tLast + 1)) (Finset.mem_insert_self 0 {1})
              (by rw [hF_L]; decide) (by rw [hm_top]; exact WithTop.coe_lt_top _)
        _ = (1 : ℝ) := by
            congr 1; rw [hmaxU0L, hp2L, htLastR]; simp [mkt, pingPongMarket]; linarith
    have hd_le_dPair := mkt.deltaPair_le_delta (ppPrice (2 * tLast + 1)) ({0, 1} : Finset _)
    have hd_eq : mkt.delta (ppPrice (2 * tLast + 1)) ({0, 1} : Finset _) = (1 : ℝ) :=
      le_antisymm hd_le_1 (le_trans h1_le_dPair hd_le_dPair)
    have hdPair_eq : mkt.deltaPair (ppPrice (2 * tLast + 1)) ({0, 1} : Finset _) = (1 : ℝ) :=
      le_antisymm (le_trans hd_le_dPair hd_le_1) h1_le_dPair
    cases mode with
    | sharp =>
      rw [mkt.hmStepSize_sharp]
      have hcoe := mkt.coe_deltaReal (p := ppPrice (2 * tLast + 1)) (T := ({0, 1} : Finset _))
        hpdL (Finset.insert_nonempty 0 {1}) (by rw [hF_L, hd0]; decide)
      rw [hd_eq] at hcoe; exact WithTop.coe_injective hcoe
    | pair =>
      rw [mkt.hmStepSize_pair]
      have hcoe := mkt.coe_deltaPairReal (p := ppPrice (2 * tLast + 1)) (T := ({0, 1} : Finset _))
        hpdL (Finset.insert_nonempty 0 {1}) (by rw [hF_L, hd0]; decide)
      rw [hdPair_eq] at hcoe; exact WithTop.coe_injective hcoe
  have hpStar_eq : pStar = mkt.hmPriceUpdate mode (ppPrice (2 * tLast + 1))
      (mkt.altTreeBidders (ppPrice (2 * tLast + 1)) μB 0) := by
    funext j
    rw [hT_L]
    rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl
    · rw [mkt.hmPriceUpdate_of_notMem mode (by rw [hF_L]; decide), hp0L]; exact hs0
    · rw [mkt.hmPriceUpdate_of_notMem mode (by rw [hF_L]; decide), hp1L, htLastR]
      rw [show pStar 1 = M from hs1]; ring
    · rw [mkt.hmPriceUpdate_of_notMem mode (by rw [hF_L]; decide), hp2L, htLastR]
      rw [show pStar 2 = M from hs2]; ring
    · rw [mkt.hmPriceUpdate_of_mem mode (by rw [hF_L]; decide), hstepL_eq, hp3L, htLastR]
      rw [show pStar 3 = M from hs3]; ring
    · rw [mkt.hmPriceUpdate_of_mem mode (by rw [hF_L]; decide), hstepL_eq, hp4L, htLastR]
      rw [show pStar 4 = M from hs4]; ring
  have hμMid_eq : μMid = mkt.hmFilterMatching pStar μB := by
    funext i
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · symm; exact mkt.hmFilterMatching_of_none pStar (by simp [μB])
    · symm; exact (mkt.hmFilterMatching_eq_some_iff pStar).mpr ⟨by simp [μB], hffcS_13⟩
    · symm; exact (mkt.hmFilterMatching_eq_some_iff pStar).mpr ⟨by simp [μB], hffcS_21⟩
    · symm
      by_contra hne
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hne
      have ⟨hμ, hffc⟩ := (mkt.hmFilterMatching_eq_some_iff pStar).mp hj
      have hj4 : j = 4 := Option.some.inj (by simpa [μB] using hμ.symm)
      subst hj4; exact hnot_34S hffc
  have houterC : mkt.HMOuterStep mode μB (ppPrice (2 * tLast + 1)) μC pStar 1 := by
    have hinner : mkt.HMInnerStep mode 0 μB (ppPrice (2 * tLast + 1)) μMid pStar := by
      rw [mkt.hmInnerStep_iff]
      refine ⟨by simp [μB], by rw [hS_L, hd0]; decide, ?_, hpStar_eq, hμMid_eq⟩
      intro j hj; rw [hS_L, Finset.mem_singleton] at hj; subst hj; exact ⟨1, by simp [μB]⟩
    rw [mkt.hmOuterStep_iff]
    refine ⟨0, μMid, by simp [μB], HMInnerSteps.step hinner (HMInnerSteps.refl _ _),
      Or.inr ⟨4, ?_, ?_⟩, ?_⟩
    · exact (mkt.mem_altTreeItems).mpr ⟨0, mkt.root_mem_altTreeBidders _ _ 0, hffcS_04⟩
    · intro i'; rcases fin4_cases i' with rfl | rfl | rfl | rfl <;> simp [μMid]
    · refine IsAltAugment.direct (by simp [μMid]) hffcS_04
        (Or.inr fun i' ↦ by rcases fin4_cases i' with rfl | rfl | rfl | rfl <;> simp [μMid])
        (by simp [μC]) (fun k hk ↦ ?_)
      rcases fin4_cases k with rfl | rfl | rfl | rfl
      · exact absurd rfl hk
      · simp [μMid, μC]
      · simp [μMid, μC]
      · simp [μMid, μC]
  let μC1 : Fin 4 → Option (Fin 5) := fun i ↦
    if i = 0 then some 4 else if i = 1 then some 3 else if i = 3 then some 1 else none
  have houterFinal : mkt.HMOuterStep mode μC pStar μFinal pStar 0 := by
    have h2T : (2 : Fin 4) ∈ mkt.altTreeBidders pStar μC 3 :=
      mkt.mem_altTreeBidders_of_matched_item
        ((mkt.mem_altTreeItems).mpr ⟨3, mkt.root_mem_altTreeBidders _ _ 3, hffcS_31⟩)
        (by rw [hd0]; decide) (by simp [μC])
    rw [mkt.hmOuterStep_iff]
    refine ⟨3, μC, by simp [μC], HMInnerSteps.refl _ _, Or.inr ⟨2, ?_, ?_⟩, ?_⟩
    · exact (mkt.mem_altTreeItems).mpr ⟨2, h2T, hffcS_22⟩
    · intro i'; rcases fin4_cases i' with rfl | rfl | rfl | rfl <;> simp [μC]
    · refine IsAltAugment.step (μ₁ := μC1) (i := 2) (j := 1)
        (by simp [μC]) hffcS_31 (by rw [hd0]; decide) (by simp [μC])
        (by simp [μC1]) (by simp [μC1]) (fun k hk3 hk2 ↦ ?_) ?_
      · rcases fin4_cases k with rfl | rfl | rfl | rfl
        · simp [μC, μC1]
        · simp [μC, μC1]
        · exact absurd rfl hk2
        · exact absurd rfl hk3
      · refine IsAltAugment.direct (by simp [μC1]) hffcS_22
          (Or.inr fun i' ↦ by rcases fin4_cases i' with rfl | rfl | rfl | rfl <;> simp [μC1])
          (by simp [μFinal]) (fun k hk ↦ ?_)
        rcases fin4_cases k with rfl | rfl | rfl | rfl
        · simp [μC1, μFinal]
        · simp [μC1, μFinal]
        · exact absurd rfl hk
        · simp [μC1, μFinal]
  have hfull : mkt.HMTrace mode μ0 (fun _ ↦ 0) μFinal pStar (3 + oL + 1 + 2) (0 + sL + 1 + 1) := by
    rw [← ppPrice_zero]
    exact htrace_trans htrB (HMTrace.step houterC (HMTrace.step houterFinal (HMTrace.refl _ _)))
  refine ⟨μFinal, pStar, 3 + oL + 1 + 2, 0 + sL + 1 + 1, hfull, fun i ↦ ?_⟩
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp [μFinal]

/-- **Universal Step Lower Bound (Refutation of Theorem 1 & Theorem 2)**:
for every `M ≥ 2`, every `mode : DeltaMode` (`sharp` or `pair`), and EVERY terminating execution
trace of the Modified Hungarian Method on `pingPongMarket M` starting from `(∅, 0)`, both the
outer-loop count `o` and the inner price-update count `s` are at least `2 * M - 1`. -/
theorem modifiedHM_refutes_step_bounds (mode : DeltaMode) {M : ℕ} (hM : 2 ≤ M)
    {μ : Fin 4 → Option (Fin 5)} {p : Fin 5 → ℝ} {o s : ℕ}
    (htrace : (pingPongMarket M).HMTrace mode (fun _ ↦ none) (fun _ ↦ 0) μ p o s)
    (htot : ∀ i : Fin 4, (μ i).isSome) :
    2 * M - 1 ≤ o ∧ 2 * M - 1 ≤ s := by
  have hinit : (pingPongMarket M).IsValidPartialMatching (ppPrice 0) (fun _ ↦ none) :=
    ((pingPongMarket M).isValidPartialMatching_iff).mpr
      ⟨(pingPongMarket M).isPartialMatching_empty, fun _ _ h ↦ by cases h⟩
  have hlb := pp_trace_lower_bound hM htrace 0 (by omega) ppPrice_zero.symm hinit htot
  simpa using hlb

/-- **Refutation of the `O(n k³ log k)` Complexity Bound (Theorem 1 `thm:feasibleandstable`,
`main.tex:239–241`, and Theorem 2 `the:main`, `main.tex:322–324`)**:
for every constant `C : ℝ`, there exists a finite market `mkt : Market (Fin 4) (Fin 5)`
(`n = 4`, `k = 5`) satisfying all standing hypotheses (`val ≥ 0`, `reserve ≥ 0`, `maxPrice = ⊤`)
and admitting a terminating execution trace under both `DeltaMode.sharp` and `DeltaMode.pair`,
such that EVERY terminating execution trace of the Modified Hungarian Method (regardless of
bidder selection, augmentation order, or `DeltaMode`) exceeds `C * 4 * 5³ * log 5` in BOTH
outer-loop iterations `o` and inner-loop price updates `s`. -/
theorem modifiedHM_refutes_nk3logk_bound (C : ℝ) :
    ∃ (mkt : Market (Fin 4) (Fin 5)),
      (∀ i j, 0 ≤ mkt.val i j) ∧
      (∀ i j, 0 ≤ mkt.reserve i j) ∧
      (∀ i j, mkt.maxPrice i j = ⊤) ∧
      (∀ mode : DeltaMode, ∃ μ p o s,
        mkt.HMTrace mode (fun _ ↦ none) (fun _ ↦ 0) μ p o s ∧ ∀ i, (μ i).isSome) ∧
      (∀ (mode : DeltaMode) (μ : Fin 4 → Option (Fin 5)) (p : Fin 5 → ℝ) (o s : ℕ),
        mkt.HMTrace mode (fun _ ↦ none) (fun _ ↦ 0) μ p o s →
        (∀ i, (μ i).isSome) →
        C * 4 * 5 ^ 3 * Real.log 5 < (o : ℝ) ∧ C * 4 * 5 ^ 3 * Real.log 5 < (s : ℝ)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (C * 4 * 5 ^ 3 * Real.log 5)
  let M : ℕ := max 2 (N + 1)
  have hM : 2 ≤ M := le_max_left _ _
  have hNM : N < 2 * M - 1 := by
    have h1 : N + 1 ≤ M := le_max_right _ _
    omega
  obtain ⟨hv, hr, hm⟩ := pingPongMarket_standing_hypotheses M
  refine ⟨pingPongMarket M, hv, hr, hm, fun mode ↦ pingPongMarket_terminating_trace mode hM, ?_⟩
  intro mode μ p o s htrace htot
  obtain ⟨ho, hs⟩ := modifiedHM_refutes_step_bounds mode hM htrace htot
  have hNo : (N : ℝ) < (o : ℝ) := by exact_mod_cast (lt_of_lt_of_le hNM ho)
  have hNs : (N : ℝ) < (s : ℝ) := by exact_mod_cast (lt_of_lt_of_le hNM hs)
  exact ⟨lt_trans hN hNo, lt_trans hN hNs⟩

end

end Papers.arxiv_0912_1934
