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

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Sharp Repaired Complexity and Optimality under Per-Item Reserve Prices

While `Refutations.lean` shows that the `O(n k³ log k)` complexity claim of **Theorem 1**
(`thm:feasibleandstable`, `main.tex:239–241`) and **Theorem 2** (`the:main`, `main.tex:322–324`)
fails on arbitrary per-bidder-item reserve prices `r_{i,j}`, the entire Section 5 analysis holds
sharply when reserve prices depend only on the item (`HasPerItemReserves`, i.e., `r_{i,j} = r_j`)
and the inner loop uses the repaired sharp step size (`DeltaMode.sharp`).

## Main definitions

- `Market.expiredMaxPairs`: finset of pairs `(i, j)` whose maximum price has been reached
  (`m_{i,j} ≤ p_j`).
- `Market.metReservePairs`: finset of pairs `(i, j)` whose reserve price has been met
  (`r_{i,j} ≤ p_j`).
- `hmHeapWorkCost`: Section 5 heap-implementation work cost
  `o * k² + specialPhases * (k² + 3 * k² * log k)` (`main.tex:246–315`).
- `perItemWitnessMarket`: non-degenerate `2`-bidder, `3`-item market with distinct positive
  per-item reserves and finite maximum prices witnessing non-vacuity.

## Main results

- `Market.perItemReserves_no_external_unmatch`: under `HasPerItemReserves`, no bidder outside
  `altTreeBidders` becomes unmatched during an `HMInnerStep`.
- `Market.perItemReserves_unmatch_implies_maxPrice`: under `HasPerItemReserves`, a matched
  bidder becomes unmatched in `HMInnerStep DeltaMode.sharp` only if `p' j = m_{i,j}`
  (repaired `main.tex:246`).
- `Market.perItemReserves_nonSpecial_grows_firstChoice`: when `δ < δ_max` and `δ = δ_out`,
  `μ' = μ`, `T ⊆ T'`, and `|F_p(T)| < |F_{p'}(T')|` (repaired `main.tex:248`).
- `Market.hmTrace_step_bounds_of_perItemReserves`: EVERY `HMTrace DeltaMode.sharp` on a
  per-item-reserve market satisfies `o ≤ n * k`, at most `3 * n * k` special phases, and
  `s ≤ 3 * n * k²` inner price updates.
- `Market.modifiedHM_perItemReserves_bidderOptimal_and_complexity`: **Repaired Theorem 1 &
  Theorem 2** under `HasPerItemReserves` — the Modified HM (`DeltaMode.sharp`) always terminates
  at a feasible, stable, **bidder-optimal** matching with `o ≤ n * k`, `s ≤ 3 * n * k²`, and
  Section 5 heap work `≤ 17 * n * k³ * log k` (for `k ≥ 2`).
- `perItemWitnessMarket_nonvacuous`: unconditional non-degenerate witness showing the repaired
  theorem's hypotheses are jointly satisfiable on a market with positive reserves and finite
  maximum prices.
-/

namespace Papers.arxiv_0912_1934

public section

/-- Section 5 heap-implementation work cost (`main.tex:246–315`): `o` outer iterations each
taking `k²` work, plus `specialPhases` special inner-loop phases each spending `k²` to rebuild
the three heaps and bit vectors and `3 * k² * log k` across all subsequent non-special removals. -/
noncomputable def hmHeapWorkCost (k o specialPhases : ℕ) : ℝ :=
  (o : ℝ) * (k : ℝ) ^ 2 +
    (specialPhases : ℝ) * ((k : ℝ) ^ 2 + 3 * (k : ℝ) ^ 2 * Real.log (k : ℝ))

namespace Market

section PerItemInvariants

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Pairs `(i, j)` whose maximum price has been reached at price vector `p` (`m_{i,j} ≤ p j`). -/
noncomputable def expiredMaxPairs (M : Market I J) (p : J → ℝ) : Finset (I × J) := by
  classical
  exact Finset.univ.filter fun ij : I × J ↦ M.maxPrice ij.1 ij.2 ≤ (p ij.2 : WithTop ℝ)

/-- Pairs `(i, j)` whose reserve price has been met at price vector `p` (`r_{i,j} ≤ p j`). -/
noncomputable def metReservePairs (M : Market I J) (p : J → ℝ) : Finset (I × J) := by
  classical
  exact Finset.univ.filter fun ij : I × J ↦ M.reserve ij.1 ij.2 ≤ p ij.2

/-- Membership in `expiredMaxPairs`. -/
theorem mem_expiredMaxPairs (M : Market I J) {p : J → ℝ} {ij : I × J} :
    ij ∈ M.expiredMaxPairs p ↔ M.maxPrice ij.1 ij.2 ≤ (p ij.2 : WithTop ℝ) := by
  classical
  simp [expiredMaxPairs]

/-- Membership in `metReservePairs`. -/
theorem mem_metReservePairs (M : Market I J) {p : J → ℝ} {ij : I × J} :
    ij ∈ M.metReservePairs p ↔ M.reserve ij.1 ij.2 ≤ p ij.2 := by
  classical
  simp [metReservePairs]

/-- `expiredMaxPairs` is monotone in the price vector `p`. -/
theorem expiredMaxPairs_mono (M : Market I J) {p p' : J → ℝ} (hle : ∀ j, p j ≤ p' j) :
    M.expiredMaxPairs p ⊆ M.expiredMaxPairs p' := by
  intro ij hij
  rw [M.mem_expiredMaxPairs] at hij ⊢
  exact le_trans hij (WithTop.coe_le_coe.mpr (hle ij.2))

/-- `metReservePairs` is monotone in the price vector `p`. -/
theorem metReservePairs_mono (M : Market I J) {p p' : J → ℝ} (hle : ∀ j, p j ≤ p' j) :
    M.metReservePairs p ⊆ M.metReservePairs p' := by
  intro ij hij
  rw [M.mem_metReservePairs] at hij ⊢
  exact le_trans hij (hle ij.2)

/-- No dummy pair `(i, dummy)` ever belongs to `expiredMaxPairs`, hence
`(expiredMaxPairs p).card ≤ n * (k - 1)`. -/
theorem card_expiredMaxPairs_le (M : Market I J) (p : J → ℝ) :
    (M.expiredMaxPairs p).card ≤ Fintype.card I * (Fintype.card J - 1) := by
  classical
  have hsub : M.expiredMaxPairs p ⊆ Finset.univ ×ˢ (Finset.univ.erase M.dummy) := by
    intro ij hij
    rw [M.mem_expiredMaxPairs] at hij
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
    intro hd
    rw [hd, M.maxPrice_dummy] at hij
    exact absurd hij (not_le_of_gt (WithTop.coe_lt_top _))
  calc (M.expiredMaxPairs p).card
      ≤ (Finset.univ ×ˢ (Finset.univ.erase M.dummy)).card := Finset.card_le_card hsub
    _ = Fintype.card I * (Fintype.card J - 1) := by
        rw [Finset.card_product, Finset.card_univ, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ]

/-- Total count of `metReservePairs` is at most `n * k`. -/
theorem card_metReservePairs_le (M : Market I J) (p : J → ℝ) :
    (M.metReservePairs p).card ≤ Fintype.card I * Fintype.card J := by
  calc (M.metReservePairs p).card
      ≤ (Finset.univ : Finset (I × J)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card I * Fintype.card J := by simp

/-- At any price vector, `matchedCount μ + (expiredMaxPairs p).card ≤ n * k`. -/
theorem matchedCount_add_card_expiredMaxPairs_le (M : Market I J) (p : J → ℝ)
    (μ : I → Option J) :
    matchedCount μ + (M.expiredMaxPairs p).card ≤ Fintype.card I * Fintype.card J := by
  have hk : 1 ≤ Fintype.card J := Fintype.card_pos_iff.mpr ⟨M.dummy⟩
  have hmc : matchedCount μ ≤ Fintype.card I := by
    rw [matchedCount_eq_card_filter]
    exact le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp)
  have hexp := M.card_expiredMaxPairs_le p
  have hmul : Fintype.card I + Fintype.card I * (Fintype.card J - 1) =
      Fintype.card I * Fintype.card J := by
    calc Fintype.card I + Fintype.card I * (Fintype.card J - 1)
        = Fintype.card I * 1 + Fintype.card I * (Fintype.card J - 1) := by rw [mul_one]
      _ = Fintype.card I * (1 + (Fintype.card J - 1)) := (mul_add _ _ _).symm
      _ = Fintype.card I * Fintype.card J := by congr 1; omega
  omega

/-- Key per-item-reserve property: if `μ i = some j` in a valid partial matching and `j ∈ F_p(T)`
while `dummy ∉ S`, then `i ∈ T`. -/
theorem mem_altTreeBidders_of_matched_in_firstChoiceImage {M : Market I J}
    (hres : M.HasPerItemReserves) {p : J → ℝ} {μ : I → Option J} {r i : I} {j : J}
    (hvalid : M.IsValidPartialMatching p μ)
    (hdS : M.dummy ∉ M.altTreeItems p μ r)
    (hμ : μ i = some j)
    (hjF : j ∈ M.firstChoiceImage p (M.altTreeBidders p μ r)) :
    i ∈ M.altTreeBidders p μ r := by
  obtain ⟨_, hval_edge⟩ := (M.isValidPartialMatching_iff).mp hvalid
  obtain ⟨i', hi'T, hfc'⟩ := (M.mem_firstChoiceImage).mp hjF
  have hffc_i := hval_edge i j hμ
  have hres_i : M.reserve i j ≤ p j := ((M.feasibleFirstChoice_iff).mp hffc_i).2
  have hres_i' : M.reserve i' j ≤ p j := by
    rw [(M.hasPerItemReserves_iff).mp hres i' i j]
    exact hres_i
  have hjS : j ∈ M.altTreeItems p μ r :=
    (M.mem_altTreeItems).mpr ⟨i', hi'T, (M.feasibleFirstChoice_iff).mpr ⟨hfc', hres_i'⟩⟩
  have hjne : j ≠ M.dummy := fun hd ↦ hdS (hd ▸ hjS)
  exact M.mem_altTreeBidders_of_matched_item hjS hjne hμ

-- Utility upper bound for any `i ∈ T` and any `j'` after an `HMInnerStep DeltaMode.sharp`.
private lemma itemUtility_le_sub_delta {I' J' : Type*} [Fintype J'] {M : Market I' J'}
    {p : J' → ℝ} {T : Finset I'}
    (hdummy : p M.dummy = 0) (hTne : T.Nonempty) (hdF : M.dummy ∉ M.firstChoiceImage p T)
    {i : I'} (hiT : i ∈ T) (j' : J') :
    M.itemUtility (M.hmPriceUpdate DeltaMode.sharp p T) i j' ≤
      ((M.maxUtilityReal p i - M.deltaReal p T : ℝ) : WithBot ℝ) := by
  set p' := M.hmPriceUpdate DeltaMode.sharp p T
  set δ := M.deltaReal p T
  have hδpos : 0 < δ := M.deltaReal_pos hdummy hTne hdF
  have hcoeδ : (δ : WithTop ℝ) = M.delta p T := M.coe_deltaReal hdummy hTne hdF
  by_cases hlt' : (p' j' : WithTop ℝ) < M.maxPrice i j'
  · rw [M.itemUtility_of_lt hlt', WithBot.coe_le_coe]
    by_cases hj'F : j' ∈ M.firstChoiceImage p T
    · have hp'j' : p' j' = p j' + δ := by
        dsimp only [p', δ]
        rw [M.hmPriceUpdate_of_mem DeltaMode.sharp hj'F, M.hmStepSize_sharp]
      have hlt : (p j' : WithTop ℝ) < M.maxPrice i j' :=
        lt_of_le_of_lt (WithTop.coe_le_coe.mpr (by rw [hp'j']; linarith)) hlt'
      have hle := M.val_sub_le_maxUtilityReal hdummy hlt
      rw [hp'j']; linarith
    · have hp'j' : p' j' = p j' := M.hmPriceUpdate_of_notMem DeltaMode.sharp hj'F
      have hlt : (p j' : WithTop ℝ) < M.maxPrice i j' := hp'j' ▸ hlt'
      have hδle : (δ : WithTop ℝ) ≤
          ((M.maxUtilityReal p i + p j' - M.val i j' : ℝ) : WithTop ℝ) := by
        rw [hcoeδ]
        exact le_trans (M.delta_le_deltaOut p T) (M.deltaOut_le p hiT hj'F hlt)
      have hδleR := WithTop.coe_le_coe.mp hδle
      rw [hp'j']; linarith
  · rw [M.itemUtility_of_le (not_lt.mp hlt')]
    exact bot_le

/-- Under `HasPerItemReserves`, no bidder outside `altTreeBidders` becomes unmatched during an
`HMInnerStep`. -/
theorem perItemReserves_no_external_unmatch {mode : DeltaMode} {M : Market I J}
    (hres : M.HasPerItemReserves) {r : I} {μ μ' : I → Option J} {p p' : J → ℝ}
    (hvalid : M.IsValidPartialMatching p μ)
    (hdummy : p M.dummy = 0)
    (hnonneg : ∀ j, 0 ≤ p j)
    (hstep : M.HMInnerStep mode r μ p μ' p')
    {i : I} {j : J} (hi_not : i ∉ M.altTreeBidders p μ r) (hμ : μ i = some j) :
    μ' i = some j := by
  obtain ⟨_, hdS, _, hp', hμ'⟩ := (M.hmInnerStep_iff mode).mp hstep
  have hmono : ∀ j', p j' ≤ p' j' := (hstep.preserves hvalid hdummy hnonneg).2.2.2.1
  have hj_notF : j ∉ M.firstChoiceImage p (M.altTreeBidders p μ r) := fun hjF ↦
    hi_not (M.mem_altTreeBidders_of_matched_in_firstChoiceImage hres hvalid hdS hμ hjF)
  have hp'j : p' j = p j := by
    rw [hp', M.hmPriceUpdate_of_notMem mode hj_notF]
  have hffc : M.FeasibleFirstChoice p i j :=
    ((M.isValidPartialMatching_iff).mp hvalid).2 i j hμ
  obtain ⟨hfc, hrij⟩ := (M.feasibleFirstChoice_iff).mp hffc
  have hffc' : M.FeasibleFirstChoice p' i j := by
    rw [M.feasibleFirstChoice_iff, M.firstChoice_iff]
    refine ⟨fun j' ↦ ?_, hp'j.symm ▸ hrij⟩
    rw [M.itemUtility_congr_price hp'j]
    exact le_trans (M.itemUtility_anti (hmono j')) (((M.firstChoice_iff).mp hfc) j')
  rw [hμ', M.hmFilterMatching_eq_some_iff]
  exact ⟨hμ, hffc'⟩

/-- **Repaired `main.tex:246` Unmatching Characterization**: under `HasPerItemReserves`, if a
matched bidder `i` (`μ i = some j`) becomes unmatched during `HMInnerStep DeltaMode.sharp`, then
`i ∈ T`, `(p j : WithTop ℝ) < M.maxPrice i j`, and `(p' j : WithTop ℝ) = M.maxPrice i j`. -/
theorem perItemReserves_unmatch_implies_maxPrice {M : Market I J}
    (hres : M.HasPerItemReserves) {r : I} {μ μ' : I → Option J} {p p' : J → ℝ}
    (hvalid : M.IsValidPartialMatching p μ)
    (hdummy : p M.dummy = 0)
    (hnonneg : ∀ j, 0 ≤ p j)
    (hstep : M.HMInnerStep DeltaMode.sharp r μ p μ' p')
    {i : I} {j : J} (hμ : μ i = some j) (hμ' : μ' i = none) :
    i ∈ M.altTreeBidders p μ r ∧
    (p j : WithTop ℝ) < M.maxPrice i j ∧
    ((p' j : ℝ) : WithTop ℝ) = M.maxPrice i j := by
  obtain ⟨_, hdS, _, hp', hμ'_eq⟩ := (M.hmInnerStep_iff DeltaMode.sharp).mp hstep
  set T := M.altTreeBidders p μ r
  have hiT : i ∈ T := by
    by_contra hnot
    have hsome := M.perItemReserves_no_external_unmatch hres hvalid hdummy hnonneg hstep hnot hμ
    rw [hμ'] at hsome; cases hsome
  have hffc : M.FeasibleFirstChoice p i j :=
    ((M.isValidPartialMatching_iff).mp hvalid).2 i j hμ
  obtain ⟨hfc, hrij⟩ := (M.feasibleFirstChoice_iff).mp hffc
  have hlt_p : (p j : WithTop ℝ) < M.maxPrice i j := hfc.lt_maxPrice hdummy
  have hTne : T.Nonempty := M.altTreeBidders_nonempty p μ r
  have hdF : M.dummy ∉ M.firstChoiceImage p T := by
    intro hd
    obtain ⟨i', hi'T, hfc'⟩ := (M.mem_firstChoiceImage).mp hd
    exact hdS ((M.mem_altTreeItems).mpr
      ⟨i', hi'T, (M.firstChoice_dummy_iff_feasible hdummy i').mp hfc'⟩)
  have hjF : j ∈ M.firstChoiceImage p T := (M.mem_firstChoiceImage).mpr ⟨i, hiT, hfc⟩
  have hp'j : p' j = p j + M.deltaReal p T := by
    rw [hp', M.hmPriceUpdate_of_mem DeltaMode.sharp hjF, M.hmStepSize_sharp]
  have hle_m : ((p' j : ℝ) : WithTop ℝ) ≤ M.maxPrice i j := by
    rw [hp'j]
    exact M.add_le_maxPrice_of_le_deltaMax p hiT hfc
      (by rw [M.coe_deltaReal hdummy hTne hdF]; exact M.delta_le_deltaMax p T)
  refine ⟨hiT, hlt_p, le_antisymm hle_m ?_⟩
  by_contra hnot_le
  have hlt' : (p' j : WithTop ℝ) < M.maxPrice i j := lt_of_not_ge hnot_le
  have hδpos : 0 < M.deltaReal p T := M.deltaReal_pos hdummy hTne hdF
  have hval_eq : M.val i j - p' j = M.maxUtilityReal p i - M.deltaReal p T := by
    have h1 := hfc.maxUtilityReal_eq hdummy
    rw [hp'j]; linarith
  have hffc' : M.FeasibleFirstChoice p' i j := by
    rw [M.feasibleFirstChoice_iff, M.firstChoice_iff]
    refine ⟨fun j' ↦ ?_, by rw [hp'j]; linarith⟩
    rw [M.itemUtility_of_lt hlt', hval_eq, hp']
    exact itemUtility_le_sub_delta hdummy hTne hdF hiT j'
  have hsome : μ' i = some j := (M.hmFilterMatching_eq_some_iff p').mpr ⟨hμ, hffc'⟩ |> (hμ'_eq ▸ ·)
  rw [hμ'] at hsome; cases hsome

/-- Telescoping outer-potential monotonicity on one `HMInnerStep DeltaMode.sharp` under
`HasPerItemReserves`: every bidder unmatched in `μ'` contributes a distinct newly expired
`(i, j) ∈ expiredMaxPairs p' \ expiredMaxPairs p`. -/
theorem HMInnerStep.matchedCount_add_expiredMax_le {M : Market I J}
    (hres : M.HasPerItemReserves) {r : I} {μ μ' : I → Option J} {p p' : J → ℝ}
    (hvalid : M.IsValidPartialMatching p μ)
    (hdummy : p M.dummy = 0)
    (hnonneg : ∀ j, 0 ≤ p j)
    (hstep : M.HMInnerStep DeltaMode.sharp r μ p μ' p') :
    matchedCount μ + (M.expiredMaxPairs p).card ≤
      matchedCount μ' + (M.expiredMaxPairs p').card := by
  classical
  have hmono : ∀ j, p j ≤ p' j := (hstep.preserves hvalid hdummy hnonneg).2.2.2.1
  have hexp_sub : M.expiredMaxPairs p ⊆ M.expiredMaxPairs p' := M.expiredMaxPairs_mono hmono
  set S_old := Finset.univ.filter fun i : I ↦ (μ i).isSome
  set S_new := Finset.univ.filter fun i : I ↦ (μ' i).isSome
  have hS_sub : S_new ⊆ S_old := by
    intro i hi
    simp only [S_new, S_old, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hi
    obtain ⟨_, _, _, _, hμ'⟩ := (M.hmInnerStep_iff DeltaMode.sharp).mp hstep
    rw [hμ', M.hmFilterMatching_eq_some_iff] at hj
    exact Option.isSome_iff_exists.mpr ⟨j, hj.1⟩
  set U := S_old \ S_new
  -- Map each newly unmatched bidder i ∈ U to its newly expired pair (i, j)
  have hU_ex : ∀ i ∈ U, ∃ j, μ i = some j ∧ μ' i = none := by
    intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hi
    simp only [S_old, S_new, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp h1
    exact ⟨j, hj, Option.not_isSome_iff_eq_none.mp h2⟩
  let f : I → I × J := fun i ↦ (i, (μ i).getD M.dummy)
  have hf_inj : Set.InjOn f (U : Set I) := fun i₁ _ i₂ _ h ↦ (Prod.mk.inj h).1
  have hf_img : U.image f ⊆ M.expiredMaxPairs p' \ M.expiredMaxPairs p := by
    intro ij hij
    obtain ⟨i, hiU, rfl⟩ := Finset.mem_image.mp hij
    obtain ⟨j, hμi, hμ'i⟩ := hU_ex i hiU
    have hfi : f i = (i, j) := by simp [f, hμi]
    rw [hfi]
    obtain ⟨_, hlt, heq⟩ :=
      M.perItemReserves_unmatch_implies_maxPrice hres hvalid hdummy hnonneg hstep hμi hμ'i
    refine Finset.mem_sdiff.mpr ⟨(M.mem_expiredMaxPairs).mpr heq.symm.le, ?_⟩
    rw [M.mem_expiredMaxPairs]
    exact not_le_of_gt hlt
  have hU_le : U.card ≤ (M.expiredMaxPairs p' \ M.expiredMaxPairs p).card := by
    calc U.card
        = (U.image f).card := (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ (M.expiredMaxPairs p' \ M.expiredMaxPairs p).card := Finset.card_le_card hf_img
  have hcard_old : S_new.card + U.card = S_old.card := by
    rw [Finset.card_sdiff_of_subset hS_sub]
    have hle := Finset.card_le_card hS_sub
    omega
  have hcard_exp :
      (M.expiredMaxPairs p).card + (M.expiredMaxPairs p' \ M.expiredMaxPairs p).card =
        (M.expiredMaxPairs p').card := by
    rw [Finset.card_sdiff_of_subset hexp_sub]
    have hle := Finset.card_le_card hexp_sub
    omega
  rw [matchedCount_eq_card_filter μ, matchedCount_eq_card_filter μ']
  dsimp only [S_old, S_new] at hcard_old
  omega

/-- On any `HMInnerSteps DeltaMode.sharp`, `matchedCount μ + (expiredMaxPairs p).card` is
nondecreasing. -/
theorem HMInnerSteps.matchedCount_add_expiredMax_le {M : Market I J}
    (hres : M.HasPerItemReserves) {r : I} {μ μ' : I → Option J} {p p' : J → ℝ} {k : ℕ}
    (hsteps : M.HMInnerSteps DeltaMode.sharp r μ p μ' p' k)
    (hvalid : M.IsValidPartialMatching p μ)
    (hdummy : p M.dummy = 0)
    (hnonneg : ∀ j, 0 ≤ p j) :
    matchedCount μ + (M.expiredMaxPairs p).card ≤
      matchedCount μ' + (M.expiredMaxPairs p').card := by
  induction hsteps with
  | refl => exact le_rfl
  | step h1 _ ih =>
    have h1le := h1.matchedCount_add_expiredMax_le hres hvalid hdummy hnonneg
    obtain ⟨hv2, hd2, hn2, _, _⟩ := h1.preserves hvalid hdummy hnonneg
    exact le_trans h1le (ih hv2 hd2 hn2)

/-- On any `HMOuterStep DeltaMode.sharp` under `HasPerItemReserves`,
`matchedCount μ + (expiredMaxPairs p).card` strictly increases by at least `1`. -/
theorem HMOuterStep.matchedCount_add_expiredMax_lt {M : Market I J}
    (hres : M.HasPerItemReserves) {μ μ' : I → Option J} {p p' : J → ℝ} {k : ℕ}
    (hstep : M.HMOuterStep DeltaMode.sharp μ p μ' p' k)
    (hvalid : M.IsValidPartialMatching p μ)
    (hdummy : p M.dummy = 0)
    (hnonneg : ∀ j, 0 ≤ p j) :
    matchedCount μ + (M.expiredMaxPairs p).card + 1 ≤
      matchedCount μ' + (M.expiredMaxPairs p').card := by
  obtain ⟨r, μ₁, hr, hinner, _, haug⟩ := (M.hmOuterStep_iff DeltaMode.sharp).mp hstep
  have hle := hinner.matchedCount_add_expiredMax_le hres hvalid hdummy hnonneg
  have hr₁ : μ₁ r = none := hinner.root_none hr
  rw [haug.matchedCount_eq hr₁]
  omega

/-- **Repaired `main.tex:248` Progress Dichotomy**: on any `HMInnerStep DeltaMode.sharp` under
`HasPerItemReserves`, at least one of three strict progresses occurs:
1. `(expiredMaxPairs p).card` strictly increases (max-price special event), OR
2. `(metReservePairs p).card` strictly increases (reserve-price special event), OR
3. `μ' = μ`, `T ⊆ T'`, and `(firstChoiceImage p T).card` strictly increases (non-special step). -/
theorem HMInnerStep.progress_dichotomy {M : Market I J}
    (hres : M.HasPerItemReserves) {r : I} {μ μ' : I → Option J} {p p' : J → ℝ}
    (hvalid : M.IsValidPartialMatching p μ)
    (hdummy : p M.dummy = 0)
    (hnonneg : ∀ j, 0 ≤ p j)
    (hstep : M.HMInnerStep DeltaMode.sharp r μ p μ' p') :
    (M.expiredMaxPairs p).card + 1 ≤ (M.expiredMaxPairs p').card ∨
    (M.metReservePairs p).card + 1 ≤ (M.metReservePairs p').card ∨
    (μ' = μ ∧ M.altTreeBidders p μ r ⊆ M.altTreeBidders p' μ' r ∧
      (M.firstChoiceImage p (M.altTreeBidders p μ r)).card + 1 ≤
        (M.firstChoiceImage p' (M.altTreeBidders p' μ' r)).card) := by
  classical
  obtain ⟨hr, hdS, _, hp', hμ'⟩ := (M.hmInnerStep_iff DeltaMode.sharp).mp hstep
  have hmono : ∀ j, p j ≤ p' j := (hstep.preserves hvalid hdummy hnonneg).2.2.2.1
  set T := M.altTreeBidders p μ r
  have hTne : T.Nonempty := M.altTreeBidders_nonempty p μ r
  have hdF : M.dummy ∉ M.firstChoiceImage p T := by
    intro hd
    obtain ⟨i', hi'T, hfc'⟩ := (M.mem_firstChoiceImage).mp hd
    exact hdS ((M.mem_altTreeItems).mpr
      ⟨i', hi'T, (M.firstChoice_dummy_iff_feasible hdummy i').mp hfc'⟩)
  set δ := M.deltaReal p T
  have hδpos : 0 < δ := M.deltaReal_pos hdummy hTne hdF
  have hcoeδ : (δ : WithTop ℝ) = M.delta p T := M.coe_deltaReal hdummy hTne hdF
  -- Case 1: delta = deltaMax
  by_cases hmax : M.delta p T = M.deltaMax p T
  · left
    obtain ⟨i, hiT, j, hfc, hm_eq⟩ := M.exists_eq_deltaMax p (hmax.symm.trans hcoeδ.symm)
    have hjF : j ∈ M.firstChoiceImage p T := (M.mem_firstChoiceImage).mpr ⟨i, hiT, hfc⟩
    have hp'j : p' j = p j + δ := by
      rw [hp', M.hmPriceUpdate_of_mem DeltaMode.sharp hjF, M.hmStepSize_sharp]
    have hin : (i, j) ∈ M.expiredMaxPairs p' :=
      (M.mem_expiredMaxPairs).mpr (by rw [hm_eq, hp'j])
    have hnot : (i, j) ∉ M.expiredMaxPairs p := by
      rw [M.mem_expiredMaxPairs]
      exact not_le_of_gt (hfc.lt_maxPrice hdummy)
    have hlt := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨M.expiredMaxPairs_mono hmono,
        fun heq ↦ hnot (heq ▸ hin)⟩)
    omega
  -- Case 2: delta = deltaRes
  by_cases hres_ev : M.delta p T = M.deltaRes p T
  · right; left
    obtain ⟨i, hiT, j, hfc, hnf, hr_eq⟩ := M.exists_eq_deltaRes p (hres_ev.symm.trans hcoeδ.symm)
    have hjF : j ∈ M.firstChoiceImage p T := (M.mem_firstChoiceImage).mpr ⟨i, hiT, hfc⟩
    have hp'j : p' j = p j + δ := by
      rw [hp', M.hmPriceUpdate_of_mem DeltaMode.sharp hjF, M.hmStepSize_sharp]
    have hin : (i, j) ∈ M.metReservePairs p' :=
      (M.mem_metReservePairs).mpr (by rw [hp'j]; linarith)
    have hnot : (i, j) ∉ M.metReservePairs p := by
      rw [M.mem_metReservePairs]
      intro hle
      exact hnf ((M.feasibleFirstChoice_iff).mpr ⟨hfc, hle⟩)
    have hlt := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨M.metReservePairs_mono hmono,
        fun heq ↦ hnot (heq ▸ hin)⟩)
    omega
  -- Case 3: non-special step (delta < deltaMax, delta = deltaOut)
  right; right
  have hlt_max : (δ : WithTop ℝ) < M.deltaMax p T :=
    lt_of_le_of_ne (hcoeδ ▸ M.delta_le_deltaMax p T) (hcoeδ ▸ hmax)
  have hout : M.delta p T = M.deltaOut p T := by
    rcases M.delta_eq_component p T with h | h | h
    · exact h
    · exact absurd h hres_ev
    · exact absurd h hmax
  -- Every (i, j) with i ∈ T and j ∈ F_p(i) remains in F_{p'}(i)
  have hfc_keep : ∀ i ∈ T, ∀ j, M.FirstChoice p i j → M.FirstChoice p' i j := by
    intro i hiT j hfc
    have hjF : j ∈ M.firstChoiceImage p T := (M.mem_firstChoiceImage).mpr ⟨i, hiT, hfc⟩
    have hp'j : p' j = p j + δ := by
      rw [hp', M.hmPriceUpdate_of_mem DeltaMode.sharp hjF, M.hmStepSize_sharp]
    have hlt' : (p' j : WithTop ℝ) < M.maxPrice i j := by
      rw [hp'j]
      exact M.add_lt_maxPrice_of_lt_deltaMax p hiT hfc hlt_max
    have hval_eq : M.val i j - p' j = M.maxUtilityReal p i - δ := by
      have h1 := hfc.maxUtilityReal_eq hdummy
      rw [hp'j]; linarith
    rw [M.firstChoice_iff]
    intro j'
    rw [M.itemUtility_of_lt hlt', hval_eq, hp']
    exact itemUtility_le_sub_delta hdummy hTne hdF hiT j'
  have hffc_keep : ∀ i ∈ T, ∀ j, M.FeasibleFirstChoice p i j → M.FeasibleFirstChoice p' i j := by
    intro i hiT j hffc
    obtain ⟨hfc, hrij⟩ := (M.feasibleFirstChoice_iff).mp hffc
    exact (M.feasibleFirstChoice_iff).mpr ⟨hfc_keep i hiT j hfc, le_trans hrij (hmono j)⟩
  -- Hence μ' = μ
  have hμ_eq : μ' = μ := by
    funext i
    cases hμi : μ i with
    | none => exact hμ' ▸ M.hmFilterMatching_of_none p' hμi
    | some j =>
      by_cases hiT : i ∈ T
      · have hffc := ((M.isValidPartialMatching_iff).mp hvalid).2 i j hμi
        exact hμ' ▸ (M.hmFilterMatching_eq_some_iff p').mpr ⟨hμi, hffc_keep i hiT j hffc⟩
      · exact M.perItemReserves_no_external_unmatch hres hvalid hdummy hnonneg hstep hiT hμi
  -- And T ⊆ T'
  have hT_sub : T ⊆ M.altTreeBidders p' μ' r := by
    intro i hiT
    obtain ⟨d, hreach⟩ := (M.mem_altTreeBidders).mp hiT
    rw [M.mem_altTreeBidders]
    refine ⟨d, ?_⟩
    induction hreach with
    | root => exact AltReachBidder.root
    | @step ip i' j d' hreachp hffcp hjne hμp ih =>
      have hipT : ip ∈ T := (M.mem_altTreeBidders).mpr ⟨d', hreachp⟩
      exact AltReachBidder.step (ih hipT) (hffc_keep ip hipT j hffcp) hjne (hμ_eq ▸ hμp)
  -- And F_p(T) ⊆ F_{p'}(T')
  have hF_sub : M.firstChoiceImage p T ⊆ M.firstChoiceImage p' (M.altTreeBidders p' μ' r) := by
    intro j hj
    obtain ⟨i, hiT, hfc⟩ := (M.mem_firstChoiceImage).mp hj
    exact (M.mem_firstChoiceImage).mpr ⟨i, hT_sub hiT, hfc_keep i hiT j hfc⟩
  -- And the attaining (i₀, j₀) of deltaOut enters F_{p'}(T') \ F_p(T)
  obtain ⟨i₀, hi₀T, j₀, hj₀_not, hlt₀, heq₀⟩ :=
    M.exists_eq_deltaOut p (hout.symm.trans hcoeδ.symm)
  have hp'j₀ : p' j₀ = p j₀ := by
    rw [hp', M.hmPriceUpdate_of_notMem DeltaMode.sharp hj₀_not]
  have hfc₀' : M.FirstChoice p' i₀ j₀ := by
    rw [M.firstChoice_iff]
    intro j'
    have hlt₀' : (p' j₀ : WithTop ℝ) < M.maxPrice i₀ j₀ := hp'j₀ ▸ hlt₀
    rw [M.itemUtility_of_lt hlt₀', hp'j₀]
    have hval_eq : M.val i₀ j₀ - p j₀ = M.maxUtilityReal p i₀ - δ := by linarith
    rw [hval_eq, hp']
    exact itemUtility_le_sub_delta hdummy hTne hdF hi₀T j'
  have hj₀_in : j₀ ∈ M.firstChoiceImage p' (M.altTreeBidders p' μ' r) :=
    (M.mem_firstChoiceImage).mpr ⟨i₀, hT_sub hi₀T, hfc₀'⟩
  have hlt_card := Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨hF_sub, fun heq ↦ hj₀_not (heq ▸ hj₀_in)⟩)
  exact ⟨hμ_eq, hT_sub, by omega⟩

end PerItemInvariants

section StepBoundsAndTermination

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Exact inner-loop step bound under `HasPerItemReserves`: in any `HMInnerSteps DeltaMode.sharp`
of length `s` from `(μ, p)` to `(μ', p')`, letting `Δexp` and `Δres` be the increases in
`expiredMaxPairs` and `metReservePairs`, the number of inner price updates satisfies
`s ≤ (Δexp + Δres) * k + (k - |F_p(T)|)`. -/
theorem HMInnerSteps.step_bound_of_perItemReserves {M : Market I J}
    (hres : M.HasPerItemReserves) {r : I} {μ μ' : I → Option J} {p p' : J → ℝ} {s : ℕ}
    (hsteps : M.HMInnerSteps DeltaMode.sharp r μ p μ' p' s)
    (hvalid : M.IsValidPartialMatching p μ)
    (hdummy : p M.dummy = 0)
    (hnonneg : ∀ j, 0 ≤ p j) :
    s + (M.expiredMaxPairs p).card * Fintype.card J +
        (M.metReservePairs p).card * Fintype.card J +
        (M.firstChoiceImage p (M.altTreeBidders p μ r)).card ≤
      (M.expiredMaxPairs p').card * Fintype.card J +
        (M.metReservePairs p').card * Fintype.card J +
        Fintype.card J := by
  induction hsteps with
  | refl μ p =>
    have hle : (M.firstChoiceImage p (M.altTreeBidders p μ r)).card ≤ Fintype.card J :=
      le_trans (Finset.card_le_card (Finset.subset_univ _)) (by simp)
    omega
  | @step μ₁ μ₂ μ₃ p₁ p₂ p₃ s' h1 _ ih =>
    obtain ⟨hv2, hd2, hn2, hmono12, _⟩ := h1.preserves hvalid hdummy hnonneg
    have hih := ih hv2 hd2 hn2
    have hexp12 : (M.expiredMaxPairs p₁).card ≤ (M.expiredMaxPairs p₂).card :=
      Finset.card_le_card (M.expiredMaxPairs_mono hmono12)
    have hres12 : (M.metReservePairs p₁).card ≤ (M.metReservePairs p₂).card :=
      Finset.card_le_card (M.metReservePairs_mono hmono12)
    have hF1_le : (M.firstChoiceImage p₁ (M.altTreeBidders p₁ μ₁ r)).card ≤ Fintype.card J :=
      le_trans (Finset.card_le_card (Finset.subset_univ _)) (by simp)
    have hF2_pos : 1 ≤ (M.firstChoiceImage p₂ (M.altTreeBidders p₂ μ₂ r)).card :=
      Finset.card_pos.mpr (M.firstChoiceImage_nonempty p₂ (M.altTreeBidders_nonempty p₂ μ₂ r))
    rcases h1.progress_dichotomy hres hvalid hdummy hnonneg with hmax | hrev | ⟨_, _, hgrow⟩
    · have hmul : ((M.expiredMaxPairs p₁).card + 1) * Fintype.card J ≤
          (M.expiredMaxPairs p₂).card * Fintype.card J := Nat.mul_le_mul_right _ hmax
      have hrmul : (M.metReservePairs p₁).card * Fintype.card J ≤
          (M.metReservePairs p₂).card * Fintype.card J := Nat.mul_le_mul_right _ hres12
      rw [Nat.add_mul, one_mul] at hmul
      omega
    · have hmul : ((M.metReservePairs p₁).card + 1) * Fintype.card J ≤
          (M.metReservePairs p₂).card * Fintype.card J := Nat.mul_le_mul_right _ hrev
      have hemul : (M.expiredMaxPairs p₁).card * Fintype.card J ≤
          (M.expiredMaxPairs p₂).card * Fintype.card J := Nat.mul_le_mul_right _ hexp12
      rw [Nat.add_mul, one_mul] at hmul
      omega
    · have hemul : (M.expiredMaxPairs p₁).card * Fintype.card J ≤
          (M.expiredMaxPairs p₂).card * Fintype.card J := Nat.mul_le_mul_right _ hexp12
      have hrmul : (M.metReservePairs p₁).card * Fintype.card J ≤
          (M.metReservePairs p₂).card * Fintype.card J := Nat.mul_le_mul_right _ hres12
      omega

/-- **Universal Step Bounds on ALL Traces (`Repaired Section 5`, `main.tex:246–248`)**:
for ANY `HMTrace DeltaMode.sharp` starting from `(∅, 0)` on a market satisfying
`HasPerItemReserves`, regardless of bidder selection or augmentation order:
- outer-loop iterations satisfy `o ≤ n * k`,
- special inner-loop phases `specialPhases := o + Δexp + Δres` satisfy `specialPhases ≤ 3 * n * k`,
- total inner price updates satisfy `s ≤ 3 * n * k²`. -/
theorem hmTrace_step_bounds_of_perItemReserves {M : Market I J}
    (hres : M.HasPerItemReserves)
    {μ : I → Option J} {p : J → ℝ} {o s : ℕ}
    (htrace : M.HMTrace DeltaMode.sharp (fun _ ↦ none) (fun _ ↦ 0) μ p o s) :
    o ≤ Fintype.card I * Fintype.card J ∧
    o + (M.expiredMaxPairs p).card + (M.metReservePairs p).card ≤
      3 * Fintype.card I * Fintype.card J ∧
    s ≤ 3 * Fintype.card I * (Fintype.card J) ^ 2 := by
  have hgen : ∀ {μ₀ μ₁ : I → Option J} {p₀ p₁ : J → ℝ} {o' s' : ℕ},
      M.HMTrace DeltaMode.sharp μ₀ p₀ μ₁ p₁ o' s' →
      M.IsValidPartialMatching p₀ μ₀ →
      p₀ M.dummy = 0 →
      (∀ j, 0 ≤ p₀ j) →
      (matchedCount μ₀ + (M.expiredMaxPairs p₀).card + o' ≤
        matchedCount μ₁ + (M.expiredMaxPairs p₁).card) ∧
      (s' + (M.expiredMaxPairs p₀).card * Fintype.card J +
          (M.metReservePairs p₀).card * Fintype.card J ≤
        (M.expiredMaxPairs p₁).card * Fintype.card J +
          (M.metReservePairs p₁).card * Fintype.card J +
          o' * Fintype.card J) := by
    intro μ₀ μ₁ p₀ p₁ o' s' htr
    induction htr with
    | refl => intro _ _ _; exact ⟨le_rfl, by simp⟩
    | @step μ₁ μ₂ μ₃ p₁ p₂ p₃ k o₁ s₁ houter _ ih =>
      intro hv1 hd1 hn1
      obtain ⟨hv2, hd2, hn2, _, _⟩ := houter.preserves hv1 hd1 hn1
      obtain ⟨ho_rest, hs_rest⟩ := ih hv2 hd2 hn2
      have ho1 := houter.matchedCount_add_expiredMax_lt hres hv1 hd1 hn1
      obtain ⟨r, μm, _, hinner, _, _⟩ := (M.hmOuterStep_iff DeltaMode.sharp).mp houter
      have hk_bd := hinner.step_bound_of_perItemReserves hres hv1 hd1 hn1
      have hF_pos : 1 ≤ (M.firstChoiceImage p₁ (M.altTreeBidders p₁ μ₁ r)).card :=
        Finset.card_pos.mpr (M.firstChoiceImage_nonempty p₁ (M.altTreeBidders_nonempty p₁ μ₁ r))
      constructor
      · omega
      · rw [Nat.add_mul, one_mul]
        omega
  have hinit : M.IsValidPartialMatching (fun _ ↦ 0) (fun _ ↦ none) :=
    (M.isValidPartialMatching_iff).mpr ⟨M.isPartialMatching_empty, fun _ _ h ↦ by cases h⟩
  obtain ⟨ho_tel, hs_tel⟩ := hgen htrace hinit rfl (fun _ ↦ le_rfl)
  have hmc0 : matchedCount (fun _ : I ↦ (none : Option J)) = 0 := matchedCount_empty
  have hcap := M.matchedCount_add_card_expiredMaxPairs_le p μ
  have ho_le : o ≤ Fintype.card I * Fintype.card J := by
    rw [hmc0] at ho_tel; omega
  have hexp_le : (M.expiredMaxPairs p).card ≤ Fintype.card I * Fintype.card J :=
    le_trans (M.card_expiredMaxPairs_le p) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hmet_le : (M.metReservePairs p).card ≤ Fintype.card I * Fintype.card J :=
    M.card_metReservePairs_le p
  have hspec_le : o + (M.expiredMaxPairs p).card + (M.metReservePairs p).card ≤
      3 * Fintype.card I * Fintype.card J := by
    have h3 : 3 * Fintype.card I * Fintype.card J =
        Fintype.card I * Fintype.card J + Fintype.card I * Fintype.card J +
          Fintype.card I * Fintype.card J := by
      have : 3 * Fintype.card I = Fintype.card I + Fintype.card I + Fintype.card I := by omega
      rw [this, add_mul, add_mul]
    omega
  have hs_le : s ≤ 3 * Fintype.card I * (Fintype.card J) ^ 2 := by
    have hmul :
        ((M.expiredMaxPairs p).card + (M.metReservePairs p).card + o) * Fintype.card J ≤
          (3 * Fintype.card I * Fintype.card J) * Fintype.card J :=
      Nat.mul_le_mul_right _ (by omega)
    have hsq : (3 * Fintype.card I * Fintype.card J) * Fintype.card J =
        3 * Fintype.card I * (Fintype.card J) ^ 2 := by
      rw [sq, mul_assoc]
    rw [add_mul, add_mul] at hmul
    omega
  exact ⟨ho_le, hspec_le, hs_le⟩

/-- Inner-loop termination under `HasPerItemReserves`: from any valid partial matching with
`μ r = none`, a finite sequence of `HMInnerStep DeltaMode.sharp` updates reaches a state where
either `dummy ∈ S` or some item in `S` is unmatched. -/
theorem hmInner_terminates_of_perItemReserves {M : Market I J}
    (hres : M.HasPerItemReserves) {r : I} {μ : I → Option J} {p : J → ℝ}
    (hr : μ r = none)
    (hvalid : M.IsValidPartialMatching p μ)
    (hdummy : p M.dummy = 0)
    (hnonneg : ∀ j, 0 ≤ p j) :
    ∃ (μ₁ : I → Option J) (p' : J → ℝ) (k : ℕ),
      M.HMInnerSteps DeltaMode.sharp r μ p μ₁ p' k ∧
      (M.dummy ∈ M.altTreeItems p' μ₁ r ∨
        ∃ j ∈ M.altTreeItems p' μ₁ r, ∀ i', μ₁ i' ≠ some j) := by
  classical
  set nk := Fintype.card I * Fintype.card J
  set kJ := Fintype.card J
  let pot : (I → Option J) → (J → ℝ) → ℕ := fun μ₀ p₀ ↦
    (2 * nk - ((M.expiredMaxPairs p₀).card + (M.metReservePairs p₀).card)) * kJ +
      (kJ - (M.firstChoiceImage p₀ (M.altTreeBidders p₀ μ₀ r)).card)
  suffices hstrong : ∀ (m : ℕ) (μ₀ : I → Option J) (p₀ : J → ℝ),
      pot μ₀ p₀ = m → μ₀ r = none →
      M.IsValidPartialMatching p₀ μ₀ → p₀ M.dummy = 0 → (∀ j, 0 ≤ p₀ j) →
      ∃ (μ₁ : I → Option J) (p' : J → ℝ) (k : ℕ),
        M.HMInnerSteps DeltaMode.sharp r μ₀ p₀ μ₁ p' k ∧
        (M.dummy ∈ M.altTreeItems p' μ₁ r ∨
          ∃ j ∈ M.altTreeItems p' μ₁ r, ∀ i', μ₁ i' ≠ some j) from
    hstrong (pot μ p) μ p rfl hr hvalid hdummy hnonneg
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro μ₀ p₀ hm hr₀ hv₀ hd₀ hn₀
    by_cases hstop : M.dummy ∈ M.altTreeItems p₀ μ₀ r ∨
        ∃ j ∈ M.altTreeItems p₀ μ₀ r, ∀ i', μ₀ i' ≠ some j
    · exact ⟨μ₀, p₀, 0, HMInnerSteps.refl _ _, hstop⟩
    · push Not at hstop
      obtain ⟨hdS, hall⟩ := hstop
      have hall' : ∀ j ∈ M.altTreeItems p₀ μ₀ r, ∃ i', μ₀ i' = some j := by
        intro j hj
        obtain ⟨i', hi'⟩ := hall j hj
        exact ⟨i', hi'⟩
      set p₁ := M.hmPriceUpdate DeltaMode.sharp p₀ (M.altTreeBidders p₀ μ₀ r)
      set μ₁ := M.hmFilterMatching p₁ μ₀
      have hstep1 : M.HMInnerStep DeltaMode.sharp r μ₀ p₀ μ₁ p₁ :=
        (M.hmInnerStep_iff DeltaMode.sharp).mpr ⟨hr₀, hdS, hall', rfl, rfl⟩
      obtain ⟨hv₁, hd₁, hn₁, hmono, _⟩ := hstep1.preserves hv₀ hd₀ hn₀
      have hr₁ : μ₁ r = none := M.hmFilterMatching_of_none p₁ hr₀
      have hexp_le : (M.expiredMaxPairs p₀).card ≤ (M.expiredMaxPairs p₁).card :=
        Finset.card_le_card (M.expiredMaxPairs_mono hmono)
      have hmet_le : (M.metReservePairs p₀).card ≤ (M.metReservePairs p₁).card :=
        Finset.card_le_card (M.metReservePairs_mono hmono)
      have hexp_bd : (M.expiredMaxPairs p₁).card ≤ nk :=
        le_trans (M.card_expiredMaxPairs_le p₁) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      have hmet_bd : (M.metReservePairs p₁).card ≤ nk := M.card_metReservePairs_le p₁
      have hF0_pos : 1 ≤ (M.firstChoiceImage p₀ (M.altTreeBidders p₀ μ₀ r)).card :=
        Finset.card_pos.mpr (M.firstChoiceImage_nonempty p₀ (M.altTreeBidders_nonempty p₀ μ₀ r))
      have hF1_pos : 1 ≤ (M.firstChoiceImage p₁ (M.altTreeBidders p₁ μ₁ r)).card :=
        Finset.card_pos.mpr (M.firstChoiceImage_nonempty p₁ (M.altTreeBidders_nonempty p₁ μ₁ r))
      have hF0_le : (M.firstChoiceImage p₀ (M.altTreeBidders p₀ μ₀ r)).card ≤ kJ :=
        le_trans (Finset.card_le_card (Finset.subset_univ _)) (by simp [kJ])
      have hF1_le : (M.firstChoiceImage p₁ (M.altTreeBidders p₁ μ₁ r)).card ≤ kJ :=
        le_trans (Finset.card_le_card (Finset.subset_univ _)) (by simp [kJ])
      have hpot_lt : pot μ₁ p₁ < m := by
        rw [← hm]
        dsimp only [pot]
        rcases hstep1.progress_dichotomy hres hv₀ hd₀ hn₀ with hmax | hrev | ⟨_, _, hgrow⟩
        · have hsub_lt :
              2 * nk - ((M.expiredMaxPairs p₁).card + (M.metReservePairs p₁).card) + 1 ≤
                2 * nk - ((M.expiredMaxPairs p₀).card + (M.metReservePairs p₀).card) := by omega
          have hmul := Nat.mul_le_mul_right kJ hsub_lt
          rw [Nat.add_mul, one_mul] at hmul
          omega
        · have hsub_lt :
              2 * nk - ((M.expiredMaxPairs p₁).card + (M.metReservePairs p₁).card) + 1 ≤
                2 * nk - ((M.expiredMaxPairs p₀).card + (M.metReservePairs p₀).card) := by omega
          have hmul := Nat.mul_le_mul_right kJ hsub_lt
          rw [Nat.add_mul, one_mul] at hmul
          omega
        · have hsub_le :
              2 * nk - ((M.expiredMaxPairs p₁).card + (M.metReservePairs p₁).card) ≤
                2 * nk - ((M.expiredMaxPairs p₀).card + (M.metReservePairs p₀).card) := by omega
          have hmul := Nat.mul_le_mul_right kJ hsub_le
          omega
      obtain ⟨μ₂, p₂, k', hrest, hterm⟩ := ih (pot μ₁ p₁) hpot_lt μ₁ p₁ rfl hr₁ hv₁ hd₁ hn₁
      exact ⟨μ₂, p₂, k' + 1, HMInnerSteps.step hstep1 hrest, hterm⟩

/-- **Repaired Theorem 1 & Theorem 2 under Per-Item Reserve Prices** (`main.tex:239–241, 322–324`):
on any finite market satisfying `HasPerItemReserves`, the Modified Hungarian Method
(`DeltaMode.sharp`) starting from `(∅, 0)` always terminates with all bidders matched, outputs a
feasible, stable, **bidder-optimal** matching `(μ, p)`, and satisfies:
- `o ≤ n * k` outer-loop iterations,
- `specialPhases := o + expiredMax + metReserve ≤ 3 * n * k` special inner-loop phases,
- `s ≤ 3 * n * k²` total inner price updates, and
- whenever `2 ≤ k`, total Section 5 heap-implementation work
  `hmHeapWorkCost k o specialPhases ≤ 17 * n * k³ * log k`. -/
theorem modifiedHM_perItemReserves_bidderOptimal_and_complexity {M : Market I J}
    (hres : M.HasPerItemReserves) :
    ∃ (μ : I → Option J) (p : J → ℝ) (o s : ℕ) (htot : ∀ i : I, (μ i).isSome),
      M.HMTrace DeltaMode.sharp (fun _ ↦ none) (fun _ ↦ 0) μ p o s ∧
      M.IsBidderOptimal (fun i ↦ (μ i).get (htot i)) p ∧
      o ≤ Fintype.card I * Fintype.card J ∧
      o + (M.expiredMaxPairs p).card + (M.metReservePairs p).card ≤
        3 * Fintype.card I * Fintype.card J ∧
      s ≤ 3 * Fintype.card I * (Fintype.card J) ^ 2 ∧
      (2 ≤ Fintype.card J →
        hmHeapWorkCost (Fintype.card J) o
            (o + (M.expiredMaxPairs p).card + (M.metReservePairs p).card) ≤
          17 * (Fintype.card I : ℝ) * (Fintype.card J : ℝ) ^ 3 *
            Real.log (Fintype.card J : ℝ)) := by
  classical
  set nk := Fintype.card I * Fintype.card J
  let outPot : (I → Option J) → (J → ℝ) → ℕ := fun μ₀ p₀ ↦
    nk - (matchedCount μ₀ + (M.expiredMaxPairs p₀).card)
  have hterm : ∀ (m : ℕ) (μ₀ : I → Option J) (p₀ : J → ℝ),
      outPot μ₀ p₀ = m →
      M.IsValidPartialMatching p₀ μ₀ → p₀ M.dummy = 0 → (∀ j, 0 ≤ p₀ j) →
      ∃ (μ : I → Option J) (p : J → ℝ) (o s : ℕ),
        M.HMTrace DeltaMode.sharp μ₀ p₀ μ p o s ∧ ∀ i, (μ i).isSome := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro μ₀ p₀ hm hv₀ hd₀ hn₀
      by_cases htot : ∀ i, (μ₀ i).isSome
      · exact ⟨μ₀, p₀, 0, 0, HMTrace.refl _ _, htot⟩
      · push Not at htot
        obtain ⟨r, hr_not⟩ := htot
        have hr : μ₀ r = none := Option.not_isSome_iff_eq_none.mp hr_not
        obtain ⟨μ₁, p₁, k, hinner, hfree⟩ :=
          M.hmInner_terminates_of_perItemReserves hres hr hv₀ hd₀ hn₀
        obtain ⟨hv₁, hd₁, hn₁, _, _⟩ := hinner.preserves hv₀ hd₀ hn₀
        have hr₁ : μ₁ r = none := hinner.root_none hr
        obtain ⟨μ₂, haug⟩ := M.altTree_exists_augment hr₁ hv₁ hfree
        have houter : M.HMOuterStep DeltaMode.sharp μ₀ p₀ μ₂ p₁ k :=
          (M.hmOuterStep_iff DeltaMode.sharp).mpr ⟨r, μ₁, hr, hinner, hfree, haug⟩
        obtain ⟨hv₂, hd₂, hn₂, _, _⟩ := houter.preserves hv₀ hd₀ hn₀
        have hinc := houter.matchedCount_add_expiredMax_lt hres hv₀ hd₀ hn₀
        have hcap₂ := M.matchedCount_add_card_expiredMaxPairs_le p₁ μ₂
        have hlt : outPot μ₂ p₁ < m := by
          rw [← hm]; dsimp only [outPot]; omega
        obtain ⟨μf, pf, o', s', hrest, htotf⟩ := ih (outPot μ₂ p₁) hlt μ₂ p₁ rfl hv₂ hd₂ hn₂
        exact ⟨μf, pf, o' + 1, s' + k, HMTrace.step houter hrest, htotf⟩
  have hinit : M.IsValidPartialMatching (fun _ ↦ 0) (fun _ ↦ none) :=
    (M.isValidPartialMatching_iff).mpr ⟨M.isPartialMatching_empty, fun _ _ h ↦ by cases h⟩
  obtain ⟨μ, p, o, s, htrace, htot⟩ :=
    hterm (outPot (fun _ ↦ none) (fun _ ↦ 0)) (fun _ ↦ none) (fun _ ↦ 0) rfl hinit rfl
      (fun _ ↦ le_rfl)
  have hbo := M.hmTrace_terminating_bidderOptimal htrace htot
  obtain ⟨ho, hspec, hs⟩ := M.hmTrace_step_bounds_of_perItemReserves hres htrace
  refine ⟨μ, p, o, s, htot, htrace, hbo, ho, hspec, hs, fun hk2 ↦ ?_⟩
  set kR : ℝ := (Fintype.card J : ℝ)
  set nR : ℝ := (Fintype.card I : ℝ)
  set sp : ℕ := o + (M.expiredMaxPairs p).card + (M.metReservePairs p).card
  have hkR2 : (2 : ℝ) ≤ kR := by
    dsimp only [kR]; exact_mod_cast hk2
  have hnR0 : 0 ≤ nR := Nat.cast_nonneg _
  have hlog2_lb : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hlog_lb : (1 / 2 : ℝ) ≤ Real.log kR :=
    le_trans hlog2_lb (Real.log_le_log (by norm_num) hkR2)
  have h1_le_2log : (1 : ℝ) ≤ 2 * Real.log kR := by linarith
  have hoR : (o : ℝ) ≤ nR * kR := by
    dsimp only [nR, kR]; exact_mod_cast ho
  have hspR : (sp : ℝ) ≤ 3 * nR * kR := by
    dsimp only [sp, nR, kR]; exact_mod_cast hspec
  have hk2_nn : 0 ≤ kR ^ 2 := sq_nonneg kR
  have hlog_nn : 0 ≤ Real.log kR := by linarith
  unfold hmHeapWorkCost
  calc (o : ℝ) * kR ^ 2 + (sp : ℝ) * (kR ^ 2 + 3 * kR ^ 2 * Real.log kR)
      ≤ (nR * kR) * kR ^ 2 + (3 * nR * kR) * (kR ^ 2 + 3 * kR ^ 2 * Real.log kR) := by
        gcongr
    _ = 4 * (nR * kR ^ 3) + 9 * (nR * kR ^ 3 * Real.log kR) := by ring
    _ ≤ 4 * (nR * kR ^ 3) * (2 * Real.log kR) + 9 * (nR * kR ^ 3 * Real.log kR) := by
        have hnn : 0 ≤ 4 * (nR * kR ^ 3) := by positivity
        nlinarith
    _ = 17 * nR * kR ^ 3 * Real.log kR := by ring

end StepBoundsAndTermination

end Market

/-! ### Non-Degenerate Joint-Hypothesis Witness for Per-Item Reserves -/

private lemma fin2_cases : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
private lemma fin3_cases : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide

/-- Non-degenerate `2`-bidder, `3`-item market satisfying `HasPerItemReserves` with positive
per-item reserves (`r_1 = 2`, `r_2 = 1`) and distinct finite maximum prices (`m_{0,1} = 5`,
`m_{1,2} = 4`). -/
def perItemWitnessMarket : Market (Fin 2) (Fin 3) where
  dummy := 0
  val i j :=
    if i = 0 ∧ j = 1 then 10
    else if i = 0 ∧ j = 2 then 6
    else if i = 1 ∧ j = 1 then 8
    else if i = 1 ∧ j = 2 then 7
    else 0
  reserve _ j :=
    if j = 1 then 2 else if j = 2 then 1 else 0
  maxPrice i j :=
    if i = 0 ∧ j = 1 then (5 : ℝ)
    else if i = 1 ∧ j = 2 then (4 : ℝ)
    else ⊤
  val_dummy i := by rcases fin2_cases i with rfl | rfl <;> simp
  reserve_dummy _ := by simp
  maxPrice_dummy i := by rcases fin2_cases i with rfl | rfl <;> simp

/-- **Non-vacuity witness** for `modifiedHM_perItemReserves_bidderOptimal_and_complexity`:
`perItemWitnessMarket` satisfies `HasPerItemReserves`, has nonnegative valuations, strictly
positive non-dummy reserves, and finite maximum prices, and admits a terminating bidder-optimal
Modified HM trace with explicit `o ≤ 6`, `s ≤ 54`, and heap work `≤ 17 * 2 * 3³ * log 3`. -/
theorem perItemWitnessMarket_nonvacuous :
    perItemWitnessMarket.HasPerItemReserves ∧
    (∀ i j, 0 ≤ perItemWitnessMarket.val i j) ∧
    (∀ i j, 0 ≤ perItemWitnessMarket.reserve i j) ∧
    (0 < perItemWitnessMarket.reserve 0 1) ∧
    (perItemWitnessMarket.maxPrice 0 1 < ⊤) ∧
    ∃ (μ : Fin 2 → Option (Fin 3)) (p : Fin 3 → ℝ) (o s : ℕ)
      (htot : ∀ i, (μ i).isSome),
      perItemWitnessMarket.HMTrace DeltaMode.sharp (fun _ ↦ none) (fun _ ↦ 0) μ p o s ∧
      perItemWitnessMarket.IsBidderOptimal (fun i ↦ (μ i).get (htot i)) p ∧
      o ≤ 6 ∧ s ≤ 54 := by
  have hres : perItemWitnessMarket.HasPerItemReserves :=
    (perItemWitnessMarket.hasPerItemReserves_iff).mpr fun _ _ _ ↦ rfl
  obtain ⟨μ, p, o, s, htot, htr, hbo, ho, _, hs, _⟩ :=
    perItemWitnessMarket.modifiedHM_perItemReserves_bidderOptimal_and_complexity hres
  refine ⟨hres, ?_, ?_, by simp [perItemWitnessMarket],
    by change ((5 : ℝ) : WithTop ℝ) < ⊤; exact WithTop.coe_lt_top 5,
    μ, p, o, s, htot, htr, hbo, ?_, ?_⟩
  · intro i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      simp [perItemWitnessMarket]
  · intro i j
    rcases fin3_cases j with rfl | rfl | rfl <;> simp [perItemWitnessMarket]
  · simpa using ho
  · simpa using hs

end

end Papers.arxiv_0912_1934
