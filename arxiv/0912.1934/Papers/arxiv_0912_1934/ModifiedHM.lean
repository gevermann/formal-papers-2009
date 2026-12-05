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

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# The Modified Hungarian Method, Alternating Trees, and Lemma 3

Formalizes the alternating-tree machinery (Section 4, `main.tex:176`), the nondeterministic
Modified Hungarian Method transition system (Section 4, `main.tex:204–225`), and **Lemma 3**
(`lem:induction`, `main.tex:376–378`) of Paul Dütting, Monika Henzinger, and Ingmar Weber,
*Sponsored Search, Market Equilibria, and the Hungarian Method* (`arXiv:0912.1934`).

## Main definitions

* `Papers.arxiv_0912_1934.Market.AltReachBidder`, `altTreeBidders`, `altTreeItems`:
  bidders and items in the maximal alternating tree rooted at an unmatched bidder (`main.tex:176`).
* `Papers.arxiv_0912_1934.Market.IsAltAugment`: augmenting a partial matching along an
  alternating path in `F̃_p` (`main.tex:176, 222`).
* `Papers.arxiv_0912_1934.DeltaMode`, `Market.hmPriceUpdate`, `Market.hmFilterMatching`,
  `Market.HMInnerStep`, `Market.HMOuterStep`, `Market.HMTrace`: faithful transition semantics for
  the Modified Hungarian Method parameterized over `DeltaMode.sharp` (`j ∉ F_p(T), p_j < m_{i,j}`)
  and `DeltaMode.pair` (`j ∉ F_p(i), p_j < m_{i,j}`).

## Main results

* `Papers.arxiv_0912_1934.Market.altTree_isStrictlyOverdemanded`: when all items in the
  maximal alternating tree `S` are matched and `dummy ∉ S`, `(T, S)` is strictly overdemanded
  (`main.tex:384`).
* `Papers.arxiv_0912_1934.Market.altTree_exists_augment`: when `dummy ∈ S` or some `j ∈ S`
  is unmatched, an augmenting alternating path exists (`main.tex:222`).
* `Papers.arxiv_0912_1934.Market.hmTrace_price_le_stable`: **Lemma 3** (`lem:induction`,
  `main.tex:376–378`), proving `p j ≤ p' j` for every reachable price vector `p` of the
  Modified HM and every stable matching `(μ', p')`.
* `Papers.arxiv_0912_1934.Market.hmTrace_terminating_bidderOptimal`: every terminating
  execution of the Modified HM produces a feasible, stable, and bidder-optimal matching.
-/

public section

namespace Papers.arxiv_0912_1934

/-- Choice of `δ_out` indexing in the Modified HM inner loop:
* `sharp`: `j ∉ F_p(T)` and `p_j < m_{i,j}` (the repaired step size `Market.deltaReal`),
* `pair`: `j ∉ F_p(i)` and `p_j < m_{i,j}` (matching `main.tex:211` with `p_j < m_{i,j}`). -/
inductive DeltaMode where
  | sharp
  | pair
  deriving DecidableEq

namespace Market

section AlternatingTrees

variable {I J : Type*}

/-- Validity invariant for a partial matching `μ : I → Option J` in the feasible first choice
graph `F̃_p`: `μ` is a partial matching and every matched edge lies in `F̃_p`. -/
def IsValidPartialMatching (M : Market I J) (p : J → ℝ) (μ : I → Option J) : Prop :=
  M.IsPartialMatching μ ∧ ∀ i j, μ i = some j → M.FeasibleFirstChoice p i j

/-- Characterization of `IsValidPartialMatching`. -/
theorem isValidPartialMatching_iff (M : Market I J) {p : J → ℝ} {μ : I → Option J} :
    M.IsValidPartialMatching p μ ↔
      M.IsPartialMatching μ ∧ ∀ i j, μ i = some j → M.FeasibleFirstChoice p i j :=
  Iff.rfl

/-- `AltReachBidder M p μ r i d` means bidder `i` is reachable from root bidder `r` by an
alternating path of `d` matched-edge hops in `F̃_p`, with all intermediate items non-dummy
(`main.tex:176`). -/
inductive AltReachBidder (M : Market I J) (p : J → ℝ) (μ : I → Option J) (r : I) :
    I → ℕ → Prop
  | root : AltReachBidder M p μ r r 0
  | step {i i' : I} {j : J} {d : ℕ} :
      AltReachBidder M p μ r i d →
      M.FeasibleFirstChoice p i j →
      j ≠ M.dummy →
      μ i' = some j →
      AltReachBidder M p μ r i' (d + 1)

/-- The set `T` of bidders in the maximal alternating tree rooted at `r` (`main.tex:176, 208`). -/
noncomputable def altTreeBidders [Fintype I] (M : Market I J) (p : J → ℝ)
    (μ : I → Option J) (r : I) : Finset I := by
  classical
  exact Finset.univ.filter fun i ↦ ∃ d, M.AltReachBidder p μ r i d

/-- The set `S = F̃_p(T)` of items in the maximal alternating tree rooted at `r`
(`main.tex:176, 208`). -/
noncomputable def altTreeItems [Fintype I] [Fintype J] (M : Market I J) (p : J → ℝ)
    (μ : I → Option J) (r : I) : Finset J :=
  M.feasibleFirstChoiceImage p (M.altTreeBidders p μ r)

/-- Membership in `altTreeBidders`. -/
theorem mem_altTreeBidders [Fintype I] (M : Market I J) {p : J → ℝ}
    {μ : I → Option J} {r i : I} :
    i ∈ M.altTreeBidders p μ r ↔ ∃ d, M.AltReachBidder p μ r i d := by
  classical
  simp [altTreeBidders]

/-- The root bidder belongs to its own maximal alternating tree. -/
theorem root_mem_altTreeBidders [Fintype I] (M : Market I J) (p : J → ℝ)
    (μ : I → Option J) (r : I) :
    r ∈ M.altTreeBidders p μ r :=
  (M.mem_altTreeBidders).mpr ⟨0, AltReachBidder.root⟩

/-- The bidder set of a maximal alternating tree is always nonempty. -/
theorem altTreeBidders_nonempty [Fintype I] (M : Market I J) (p : J → ℝ)
    (μ : I → Option J) (r : I) :
    (M.altTreeBidders p μ r).Nonempty :=
  ⟨r, M.root_mem_altTreeBidders p μ r⟩

/-- Membership in `altTreeItems`. -/
theorem mem_altTreeItems [Fintype I] [Fintype J] (M : Market I J) {p : J → ℝ}
    {μ : I → Option J} {r : I} {j : J} :
    j ∈ M.altTreeItems p μ r ↔
      ∃ i ∈ M.altTreeBidders p μ r, M.FeasibleFirstChoice p i j :=
  M.mem_feasibleFirstChoiceImage

/-- If `j ∈ altTreeItems`, `j ≠ dummy`, and `μ i' = some j`, then `i' ∈ altTreeBidders`. -/
theorem mem_altTreeBidders_of_matched_item [Fintype I] [Fintype J] (M : Market I J)
    {p : J → ℝ} {μ : I → Option J} {r i' : I} {j : J}
    (hj : j ∈ M.altTreeItems p μ r) (hne : j ≠ M.dummy) (hμ : μ i' = some j) :
    i' ∈ M.altTreeBidders p μ r := by
  obtain ⟨i, hiT, hffc⟩ := (M.mem_altTreeItems).mp hj
  obtain ⟨d, hd⟩ := (M.mem_altTreeBidders).mp hiT
  exact (M.mem_altTreeBidders).mpr ⟨d + 1, AltReachBidder.step hd hffc hne hμ⟩

/-- **Maximal Alternating Tree Overdemand Lemma** (`main.tex:384`):
if `r` is unmatched in a valid partial matching `μ ⊆ F̃_p`, `dummy ∉ S`, and every item in
`S = altTreeItems` is matched in `μ`, then `S` is strictly overdemanded w.r.t.
`T = altTreeBidders`. -/
theorem altTree_isStrictlyOverdemanded [Fintype I] [Fintype J] (M : Market I J)
    {p : J → ℝ} {μ : I → Option J} {r : I}
    (hr : μ r = none)
    (hvalid : M.IsValidPartialMatching p μ)
    (hdummy : M.dummy ∉ M.altTreeItems p μ r)
    (hallMatched : ∀ j ∈ M.altTreeItems p μ r, ∃ i', μ i' = some j) :
    M.IsStrictlyOverdemanded p (M.altTreeBidders p μ r) (M.altTreeItems p μ r) := by
  classical
  set T := M.altTreeBidders p μ r
  set S := M.altTreeItems p μ r
  rw [M.isStrictlyOverdemanded_iff]
  refine ⟨M.altTreeBidders_nonempty p μ r, hdummy,
    fun i hi j hffc ↦ (M.mem_altTreeItems).mpr ⟨i, hi, hffc⟩, fun R hRS hRne ↦ ?_⟩
  have hex_depth : ∀ j ∈ R, ∃ d : ℕ, ∃ i, M.AltReachBidder p μ r i d ∧
      M.FeasibleFirstChoice p i j := by
    intro j hjR
    obtain ⟨i, hiT, hffc⟩ := (M.mem_altTreeItems).mp (hRS hjR)
    obtain ⟨d, hd⟩ := (M.mem_altTreeBidders).mp hiT
    exact ⟨d, i, hd, hffc⟩
  let depthOf : J → ℕ := fun j ↦
    if h : ∃ d : ℕ, ∃ i, M.AltReachBidder p μ r i d ∧ M.FeasibleFirstChoice p i j then
      Nat.find h
    else 0
  obtain ⟨jStar, hjStarR, hjStarMin⟩ := R.exists_min_image depthOf hRne
  have hexStar := hex_depth jStar hjStarR
  have hdStar_eq : depthOf jStar = Nat.find hexStar := by
    simp only [depthOf, hexStar, ↓reduceDIte]
  obtain ⟨iStar, hreachStar, hffcStar⟩ := Nat.find_spec hexStar
  have hex_mate : ∀ j : J, j ∈ R → ∃ i', μ i' = some j := fun j hj ↦ hallMatched j (hRS hj)
  let mate : J → I := fun j ↦ if h : ∃ i', μ i' = some j then h.choose else r
  have hmate_eq : ∀ j ∈ R, μ (mate j) = some j := by
    intro j hj
    have h := hex_mate j hj
    simpa only [mate, h, ↓reduceDIte] using h.choose_spec
  set B := M.feasibleNeighborsIn p T R
  have hmate_mem : ∀ j ∈ R, mate j ∈ B := by
    intro j hjR
    have hne : j ≠ M.dummy := fun hd ↦ hdummy (hd ▸ hRS hjR)
    have hμm := hmate_eq j hjR
    have hmT : mate j ∈ T := M.mem_altTreeBidders_of_matched_item (hRS hjR) hne hμm
    exact (M.mem_feasibleNeighborsIn).mpr ⟨hmT, j, hjR, hvalid.2 (mate j) j hμm⟩
  have hmate_inj : Set.InjOn mate (R : Set J) := by
    intro j₁ hj₁ j₂ hj₂ heq
    have h1 := hmate_eq j₁ hj₁
    have h2 := hmate_eq j₂ hj₂
    rw [heq] at h1
    exact Option.some.inj (h1.symm.trans h2)
  have hiStar_mem : iStar ∈ B :=
    (M.mem_feasibleNeighborsIn).mpr
      ⟨(M.mem_altTreeBidders).mpr ⟨Nat.find hexStar, hreachStar⟩, jStar, hjStarR, hffcStar⟩
  have hiStar_not_img : iStar ∉ R.image mate := by
    intro himg
    obtain ⟨j, hjR, hmj⟩ := Finset.mem_image.mp himg
    have hμstar : μ iStar = some j := hmj ▸ hmate_eq j hjR
    generalize hd : Nat.find hexStar = dStar at hreachStar
    cases hreachStar with
    | root =>
      rw [hr] at hμstar
      cases hμstar
    | @step i_prev _ j₁ d₁ hreach₁ hffc₁ _ hμ₁ =>
      have hj_eq : j₁ = j := Option.some.inj (hμ₁.symm.trans hμstar)
      rw [hj_eq] at hffc₁
      have hexj := hex_depth j hjR
      have hle_j : Nat.find hexj ≤ d₁ := Nat.find_min' hexj ⟨i_prev, hreach₁, hffc₁⟩
      have hmin_j := hjStarMin j hjR
      have hdj : depthOf j = Nat.find hexj := by simp only [depthOf, hexj, ↓reduceDIte]
      rw [hdStar_eq, hdj] at hmin_j
      omega
  have hsub : insert iStar (R.image mate) ⊆ B := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | himg
    · exact hiStar_mem
    · obtain ⟨j, hjR, rfl⟩ := Finset.mem_image.mp himg
      exact hmate_mem j hjR
  have hcard_img : (R.image mate).card = R.card := Finset.card_image_of_injOn hmate_inj
  have hcard_ins : (insert iStar (R.image mate)).card = R.card + 1 := by
    rw [Finset.card_insert_of_notMem hiStar_not_img, hcard_img]
  have hle := Finset.card_le_card hsub
  omega

/-- Number of matched bidders in a partial matching `μ : I → Option J`. -/
def matchedCount [Fintype I] (μ : I → Option J) : ℕ :=
  (Finset.univ.filter fun i : I ↦ (μ i).isSome).card

/-- `matchedCount` equals the cardinality of the matched-bidders finset. -/
theorem matchedCount_eq_card_filter [Fintype I] (μ : I → Option J) :
    matchedCount μ = (Finset.univ.filter fun i : I ↦ (μ i).isSome).card := by
  rfl

/-- The empty partial matching has `matchedCount = 0`. -/
theorem matchedCount_empty [Fintype I] :
    matchedCount (fun _ : I ↦ (none : Option J)) = 0 := by
  simp [matchedCount]

/-- Augmenting `μ` along an alternating path in `F̃_p` rooted at unmatched bidder `r`
and ending at `dummy` or an unmatched item (`main.tex:176, 222`). -/
inductive IsAltAugment (M : Market I J) (p : J → ℝ) :
    (I → Option J) → I → (I → Option J) → Prop
  | direct {μ μ' : I → Option J} {r : I} {j : J} :
      μ r = none →
      M.FeasibleFirstChoice p r j →
      (j = M.dummy ∨ ∀ i', μ i' ≠ some j) →
      μ' r = some j →
      (∀ k, k ≠ r → μ' k = μ k) →
      IsAltAugment M p μ r μ'
  | step {μ μ₁ μ' : I → Option J} {r i : I} {j : J} :
      μ r = none →
      M.FeasibleFirstChoice p r j →
      j ≠ M.dummy →
      μ i = some j →
      μ₁ r = some j →
      μ₁ i = none →
      (∀ k, k ≠ r → k ≠ i → μ₁ k = μ k) →
      IsAltAugment M p μ₁ i μ' →
      IsAltAugment M p μ r μ'

/-- `IsAltAugment` preserves `IsValidPartialMatching`. -/
theorem IsAltAugment.isValidPartialMatching {M : Market I J} {p : J → ℝ}
    {μ μ' : I → Option J} {r : I}
    (haug : M.IsAltAugment p μ r μ') (hvalid : M.IsValidPartialMatching p μ) :
    M.IsValidPartialMatching p μ' := by
  classical
  induction haug with
  | @direct μ μ' r j _ hffc hfree hμ'r hμ'o =>
    have hpm := (M.isPartialMatching_iff).mp hvalid.1
    refine ⟨(M.isPartialMatching_iff).mpr ?_, ?_⟩
    · intro i₁ i₂ j' h1 h2 hne
      by_cases e1 : i₁ = r <;> by_cases e2 : i₂ = r
      · exact e1.trans e2.symm
      · subst e1
        rw [hμ'r] at h1
        rw [hμ'o i₂ e2] at h2
        have hjeq : j = j' := Option.some.inj h1
        subst hjeq
        rcases hfree with rfl | hunm
        · exact absurd rfl hne
        · exact absurd h2 (hunm i₂)
      · subst e2
        rw [hμ'o i₁ e1] at h1
        rw [hμ'r] at h2
        have hjeq : j = j' := Option.some.inj h2
        subst hjeq
        rcases hfree with rfl | hunm
        · exact absurd rfl hne
        · exact absurd h1 (hunm i₁)
      · rw [hμ'o i₁ e1] at h1
        rw [hμ'o i₂ e2] at h2
        exact hpm h1 h2 hne
    · intro i' j' h'
      by_cases e : i' = r
      · subst e
        rw [hμ'r] at h'
        exact Option.some.inj h' ▸ hffc
      · rw [hμ'o i' e] at h'
        exact hvalid.2 i' j' h'
  | @step μ μ₁ μ' r i j _ hffc hne hμi hμ₁r hμ₁i hμ₁o _ ih =>
    have hpm := (M.isPartialMatching_iff).mp hvalid.1
    refine ih ⟨(M.isPartialMatching_iff).mpr ?_, ?_⟩
    · intro i₁ i₂ j' h1 h2 hne'
      by_cases e1 : i₁ = r <;> by_cases e2 : i₂ = r
      · exact e1.trans e2.symm
      · subst e1
        rw [hμ₁r] at h1
        have hjeq : j = j' := Option.some.inj h1
        subst hjeq
        by_cases e2i : i₂ = i
        · subst e2i; rw [hμ₁i] at h2; cases h2
        · rw [hμ₁o i₂ e2 e2i] at h2
          exact absurd (hpm h2 hμi hne) e2i
      · subst e2
        rw [hμ₁r] at h2
        have hjeq : j = j' := Option.some.inj h2
        subst hjeq
        by_cases e1i : i₁ = i
        · subst e1i; rw [hμ₁i] at h1; cases h1
        · rw [hμ₁o i₁ e1 e1i] at h1
          exact absurd (hpm h1 hμi hne) e1i
      · by_cases e1i : i₁ = i
        · subst e1i; rw [hμ₁i] at h1; cases h1
        · by_cases e2i : i₂ = i
          · subst e2i; rw [hμ₁i] at h2; cases h2
          · rw [hμ₁o i₁ e1 e1i] at h1
            rw [hμ₁o i₂ e2 e2i] at h2
            exact hpm h1 h2 hne'
    · intro k j' hk
      by_cases ekr : k = r
      · subst ekr; rw [hμ₁r] at hk
        exact Option.some.inj hk ▸ hffc
      · by_cases eki : k = i
        · subst eki; rw [hμ₁i] at hk; cases hk
        · rw [hμ₁o k ekr eki] at hk
          exact hvalid.2 k j' hk

/-- `IsAltAugment` keeps all previously matched bidders matched, matches `r`, and leaves every
other unmatched bidder `k ≠ r` unmatched. -/
theorem IsAltAugment.isSome_iff {M : Market I J} {p : J → ℝ}
    {μ μ' : I → Option J} {r : I} (haug : M.IsAltAugment p μ r μ') (k : I) :
    (μ' k).isSome ↔ (μ k).isSome ∨ k = r := by
  classical
  induction haug with
  | @direct μ μ' r j _ _ _ hμ'r hμ'o =>
    by_cases h : k = r
    · subst h; simp [hμ'r]
    · simp [hμ'o k h, h]
  | @step μ μ₁ μ' r i j _ _ _ hμi hμ₁r hμ₁i hμ₁o _ ih =>
    rw [ih]
    by_cases hkr : k = r
    · subst hkr
      simp [hμ₁r]
    · by_cases hki : k = i
      · subst hki
        simp [hμ₁i, hμi]
      · simp [hμ₁o k hkr hki, hkr, hki]

/-- `IsAltAugment` increases `matchedCount` by exactly `1`. -/
theorem IsAltAugment.matchedCount_eq [Fintype I] {M : Market I J} {p : J → ℝ}
    {μ μ' : I → Option J} {r : I} (haug : M.IsAltAugment p μ r μ') (hr : μ r = none) :
    matchedCount μ' = matchedCount μ + 1 := by
  classical
  have hset : (Finset.univ.filter fun k : I ↦ (μ' k).isSome) =
      insert r (Finset.univ.filter fun k : I ↦ (μ k).isSome) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rw [haug.isSome_iff k, or_comm]
  have hr_not : r ∉ (Finset.univ.filter fun k : I ↦ (μ k).isSome) := by
    simp [hr]
  simp only [matchedCount, hset, Finset.card_insert_of_notMem hr_not]

/-- **Augmenting Path Existence Lemma** (`main.tex:222`):
if `r` is unmatched in a valid partial matching `μ ⊆ F̃_p` and either `dummy ∈ altTreeItems` or
some `j ∈ altTreeItems` is unmatched in `μ`, then there is `μ'` with `IsAltAugment M p μ r μ'`. -/
theorem altTree_exists_augment [Fintype I] [Fintype J] (M : Market I J)
    {p : J → ℝ} {μ : I → Option J} {r : I}
    (hr : μ r = none)
    (hvalid : M.IsValidPartialMatching p μ)
    (hfree : M.dummy ∈ M.altTreeItems p μ r ∨
      ∃ j ∈ M.altTreeItems p μ r, ∀ i', μ i' ≠ some j) :
    ∃ μ', M.IsAltAugment p μ r μ' := by
  classical
  have hex_all : ∃ d : ℕ, ∃ i j, M.AltReachBidder p μ r i d ∧
      M.FeasibleFirstChoice p i j ∧ (j = M.dummy ∨ ∀ i', μ i' ≠ some j) := by
    rcases hfree with hd | ⟨j, hjS, hunm⟩
    · obtain ⟨i, hiT, hffc⟩ := (M.mem_altTreeItems).mp hd
      obtain ⟨d, hd'⟩ := (M.mem_altTreeBidders).mp hiT
      exact ⟨d, i, M.dummy, hd', hffc, Or.inl rfl⟩
    · obtain ⟨i, hiT, hffc⟩ := (M.mem_altTreeItems).mp hjS
      obtain ⟨d, hd'⟩ := (M.mem_altTreeBidders).mp hiT
      exact ⟨d, i, j, hd', hffc, Or.inr hunm⟩
  suffices hstrong : ∀ d : ℕ, ∀ (μ₀ : I → Option J) (r₀ : I),
      μ₀ r₀ = none → M.IsValidPartialMatching p μ₀ →
      (∃ i j, M.AltReachBidder p μ₀ r₀ i d ∧ M.FeasibleFirstChoice p i j ∧
        (j = M.dummy ∨ ∀ i', μ₀ i' ≠ some j)) →
      ∃ μ', M.IsAltAugment p μ₀ r₀ μ' by
    obtain ⟨d, hex⟩ := hex_all
    exact hstrong d μ r hr hvalid hex
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro μ₀ r₀ hr₀ hvalid₀ hex
    obtain ⟨i, j, hreach, hffc, hfree_j⟩ := hex
    cases d with
    | zero =>
      cases hreach
      let μ' : I → Option J := fun k ↦ if k = r₀ then some j else μ₀ k
      exact ⟨μ', IsAltAugment.direct hr₀ hffc hfree_j (by simp [μ'])
        (fun k hk ↦ by simp [μ', hk])⟩
    | succ d' =>
      have hsplit : ∀ (k : ℕ) (a : I), M.AltReachBidder p μ₀ r₀ a (k + 1) →
          ∃ (j₁ : J) (i₁ : I), M.FeasibleFirstChoice p r₀ j₁ ∧ j₁ ≠ M.dummy ∧ μ₀ i₁ = some j₁ ∧
            ∃ k' ≤ k, M.AltReachBidder p
              (fun x ↦ if x = r₀ then some j₁ else if x = i₁ then none else μ₀ x) i₁ a k' := by
        intro k
        induction k with
        | zero =>
          intro a ha
          cases ha with
          | @step i_pre _ j₁ _ h0 hffc₁ hne₁ hμ₁ =>
            cases h0
            exact ⟨j₁, a, hffc₁, hne₁, hμ₁, 0, le_rfl, AltReachBidder.root⟩
        | succ k₁ ihk =>
          intro a ha
          cases ha with
          | @step i_pre _ j_l _ hpre hffc_l hne_l hμ_l =>
            obtain ⟨j₁, i₁, hffc₁, hne₁, hμ₁, k', hk'le, hreach₁⟩ := ihk i_pre hpre
            by_cases ha_r₀ : a = r₀
            · subst ha_r₀; rw [hr₀] at hμ_l; cases hμ_l
            · by_cases ha_i₁ : a = i₁
              · subst ha_i₁
                exact ⟨j₁, a, hffc₁, hne₁, hμ₁, 0, Nat.zero_le _, AltReachBidder.root⟩
              · refine ⟨j₁, i₁, hffc₁, hne₁, hμ₁, k' + 1, Nat.add_le_add_right hk'le 1, ?_⟩
                exact AltReachBidder.step hreach₁ hffc_l hne_l (by simp [ha_r₀, ha_i₁, hμ_l])
      obtain ⟨j₁, i₁, hffc₁, hne₁, hμ₁, k', hk'le, hreach₁⟩ := hsplit d' i hreach
      let μ₁ : I → Option J := fun x ↦ if x = r₀ then some j₁ else if x = i₁ then none else μ₀ x
      have hne_ir : i₁ ≠ r₀ := fun h ↦ by rw [h, hr₀] at hμ₁; cases hμ₁
      have hμ₁_r : μ₁ r₀ = some j₁ := by simp [μ₁]
      have hμ₁_i : μ₁ i₁ = none := by simp [μ₁, hne_ir]
      have hμ₁_o : ∀ k, k ≠ r₀ → k ≠ i₁ → μ₁ k = μ₀ k := fun k h1 h2 ↦ by simp [μ₁, h1, h2]
      have hvalid₁ : M.IsValidPartialMatching p μ₁ := by
        have hpm := (M.isPartialMatching_iff).mp hvalid₀.1
        refine ⟨(M.isPartialMatching_iff).mpr ?_, ?_⟩
        · intro a b c ha hb hnec
          by_cases ear : a = r₀ <;> by_cases ebr : b = r₀
          · exact ear.trans ebr.symm
          · subst ear
            rw [hμ₁_r] at ha
            have hce : j₁ = c := Option.some.inj ha
            subst hce
            by_cases ebi : b = i₁
            · subst ebi; rw [hμ₁_i] at hb; cases hb
            · rw [hμ₁_o b ebr ebi] at hb
              exact absurd (hpm hb hμ₁ hne₁) ebi
          · subst ebr
            rw [hμ₁_r] at hb
            have hce : j₁ = c := Option.some.inj hb
            subst hce
            by_cases eai : a = i₁
            · subst eai; rw [hμ₁_i] at ha; cases ha
            · rw [hμ₁_o a ear eai] at ha
              exact absurd (hpm ha hμ₁ hne₁) eai
          · by_cases eai : a = i₁
            · subst eai; rw [hμ₁_i] at ha; cases ha
            · by_cases ebi : b = i₁
              · subst ebi; rw [hμ₁_i] at hb; cases hb
              · rw [hμ₁_o a ear eai] at ha
                rw [hμ₁_o b ebr ebi] at hb
                exact hpm ha hb hnec
        · intro k c hk
          by_cases ekr : k = r₀
          · subst ekr; rw [hμ₁_r] at hk
            exact Option.some.inj hk ▸ hffc₁
          · by_cases eki : k = i₁
            · subst eki; rw [hμ₁_i] at hk; cases hk
            · rw [hμ₁_o k ekr eki] at hk
              exact hvalid₀.2 k c hk
      have hfree₁ : j = M.dummy ∨ ∀ k, μ₁ k ≠ some j := by
        rcases hfree_j with rfl | hunm
        · exact Or.inl rfl
        · refine Or.inr fun k hk ↦ ?_
          by_cases ekr : k = r₀
          · subst ekr
            rw [hμ₁_r] at hk
            have hj_eq : j₁ = j := Option.some.inj hk
            subst hj_eq
            exact hunm i₁ hμ₁
          · by_cases eki : k = i₁
            · subst eki; rw [hμ₁_i] at hk; cases hk
            · rw [hμ₁_o k ekr eki] at hk
              exact hunm k hk
      obtain ⟨μ', haug₁⟩ := ih k' (Nat.lt_succ_of_le hk'le) μ₁ i₁ hμ₁_i hvalid₁
        ⟨i, j, hreach₁, hffc, hfree₁⟩
      exact ⟨μ', IsAltAugment.step hr₀ hffc₁ hne₁ hμ₁ hμ₁_r hμ₁_i hμ₁_o haug₁⟩

end AlternatingTrees

section FilterMatching

variable {I J : Type*}

/-- Matching filter of line 218 (`main.tex:218`): `μ := μ ∩ F̃_p`. -/
noncomputable def hmFilterMatching (M : Market I J) (p : J → ℝ)
    (μ : I → Option J) : I → Option J := by
  classical
  exact fun i ↦ match μ i with
    | none => none
    | some j => if M.FeasibleFirstChoice p i j then some j else none

/-- `hmFilterMatching` leaves every unmatched bidder unmatched. -/
theorem hmFilterMatching_of_none (M : Market I J) (p : J → ℝ) {μ : I → Option J} {i : I}
    (h : μ i = none) :
    M.hmFilterMatching p μ i = none := by
  classical
  simp [hmFilterMatching, h]

/-- `hmFilterMatching` evaluates to `some j` iff `μ i = some j` and `(i, j) ∈ F̃_p`. -/
theorem hmFilterMatching_eq_some_iff (M : Market I J) (p : J → ℝ) {μ : I → Option J}
    {i : I} {j : J} :
    M.hmFilterMatching p μ i = some j ↔ μ i = some j ∧ M.FeasibleFirstChoice p i j := by
  classical
  unfold hmFilterMatching
  cases h : μ i with
  | none => simp
  | some j' =>
    by_cases hc : M.FeasibleFirstChoice p i j'
    · simp only [hc, ↓reduceIte, Option.some.injEq]
      exact ⟨fun heq ↦ ⟨heq, heq ▸ hc⟩, fun ⟨heq, _⟩ ↦ heq⟩
    · simp only [hc, ↓reduceIte, reduceCtorEq, false_iff, not_and]
      intro heq hffc
      exact hc (Option.some.inj heq ▸ hffc)

/-- `hmFilterMatching` always produces a valid partial matching in `F̃_p`. -/
theorem hmFilterMatching_valid (M : Market I J) (p : J → ℝ) {μ : I → Option J}
    (hpm : M.IsPartialMatching μ) :
    M.IsValidPartialMatching p (M.hmFilterMatching p μ) := by
  have hpm' := (M.isPartialMatching_iff).mp hpm
  refine ⟨(M.isPartialMatching_iff).mpr ?_, ?_⟩
  · intro i₁ i₂ j h1 h2 hne
    rw [M.hmFilterMatching_eq_some_iff] at h1 h2
    exact hpm' h1.1 h2.1 hne
  · intro i j h
    exact ((M.hmFilterMatching_eq_some_iff p).mp h).2

end FilterMatching

section PriceUpdate

variable {I J : Type*} [Fintype J]

/-- Real step size chosen by the Modified HM under `mode : DeltaMode`. -/
noncomputable def hmStepSize (mode : DeltaMode) (M : Market I J)
    (p : J → ℝ) (T : Finset I) : ℝ :=
  match mode with
  | DeltaMode.sharp => M.deltaReal p T
  | DeltaMode.pair => M.deltaPairReal p T

/-- Evaluation of `hmStepSize` in `DeltaMode.sharp`. -/
theorem hmStepSize_sharp (M : Market I J) (p : J → ℝ) (T : Finset I) :
    M.hmStepSize DeltaMode.sharp p T = M.deltaReal p T := by
  rfl

/-- Evaluation of `hmStepSize` in `DeltaMode.pair`. -/
theorem hmStepSize_pair (M : Market I J) (p : J → ℝ) (T : Finset I) :
    M.hmStepSize DeltaMode.pair p T = M.deltaPairReal p T := by
  rfl

/-- Price update of line 216 (`main.tex:216`): raise `p j` by `δ` for all `j ∈ F_p(T)`. -/
noncomputable def hmPriceUpdate (mode : DeltaMode) (M : Market I J)
    (p : J → ℝ) (T : Finset I) : J → ℝ := by
  classical
  exact fun j ↦ if j ∈ M.firstChoiceImage p T then p j + M.hmStepSize mode p T else p j

/-- Evaluation of `hmPriceUpdate` on an item inside `F_p(T)`. -/
theorem hmPriceUpdate_of_mem (mode : DeltaMode) (M : Market I J) {p : J → ℝ} {T : Finset I}
    {j : J} (hj : j ∈ M.firstChoiceImage p T) :
    M.hmPriceUpdate mode p T j = p j + M.hmStepSize mode p T := by
  classical
  simp [hmPriceUpdate, hj]

/-- Evaluation of `hmPriceUpdate` on an item outside `F_p(T)`. -/
theorem hmPriceUpdate_of_notMem (mode : DeltaMode) (M : Market I J) {p : J → ℝ} {T : Finset I}
    {j : J} (hj : j ∉ M.firstChoiceImage p T) :
    M.hmPriceUpdate mode p T j = p j := by
  classical
  simp [hmPriceUpdate, hj]

end PriceUpdate

section ModifiedHMTransitions

variable {I J : Type*} [Fintype I] [Fintype J]

/-- One inner-loop price update of the Modified HM (`main.tex:209–220`) rooted at bidder `r`. -/
def HMInnerStep (mode : DeltaMode) (M : Market I J) (r : I)
    (μ : I → Option J) (p : J → ℝ) (μ' : I → Option J) (p' : J → ℝ) : Prop :=
  μ r = none ∧
  M.dummy ∉ M.altTreeItems p μ r ∧
  (∀ j ∈ M.altTreeItems p μ r, ∃ i', μ i' = some j) ∧
  p' = M.hmPriceUpdate mode p (M.altTreeBidders p μ r) ∧
  μ' = M.hmFilterMatching p' μ

/-- Zero or more inner-loop price updates rooted at `r`, recording the count `k` of updates. -/
inductive HMInnerSteps (mode : DeltaMode) (M : Market I J) (r : I) :
    (I → Option J) → (J → ℝ) → (I → Option J) → (J → ℝ) → ℕ → Prop
  | refl (μ : I → Option J) (p : J → ℝ) :
      HMInnerSteps mode M r μ p μ p 0
  | step {μ₁ μ₂ μ₃ : I → Option J} {p₁ p₂ p₃ : J → ℝ} {k : ℕ} :
      M.HMInnerStep mode r μ₁ p₁ μ₂ p₂ →
      HMInnerSteps mode M r μ₂ p₂ μ₃ p₃ k →
      HMInnerSteps mode M r μ₁ p₁ μ₃ p₃ (k + 1)

/-- One outer-loop iteration of the Modified HM (`main.tex:206–223`): pick an unmatched bidder `r`,
perform `k` inner price-update steps until `dummy ∈ S` or some item in `S` is unmatched, then
augment `μ` along an alternating path rooted at `r`. -/
def HMOuterStep (mode : DeltaMode) (M : Market I J)
    (μ : I → Option J) (p : J → ℝ) (μ' : I → Option J) (p' : J → ℝ) (k : ℕ) : Prop :=
  ∃ (r : I) (μ₁ : I → Option J),
    μ r = none ∧
    M.HMInnerSteps mode r μ p μ₁ p' k ∧
    (M.dummy ∈ M.altTreeItems p' μ₁ r ∨
      ∃ j ∈ M.altTreeItems p' μ₁ r, ∀ i', μ₁ i' ≠ some j) ∧
    M.IsAltAugment p' μ₁ r μ'

/-- Multi-step execution trace of the Modified HM (`main.tex:204–224`), recording total
outer-loop iterations `outerSteps` and total inner-loop price updates `priceSteps`. -/
inductive HMTrace (mode : DeltaMode) (M : Market I J) :
    (I → Option J) → (J → ℝ) → (I → Option J) → (J → ℝ) → ℕ → ℕ → Prop
  | refl (μ : I → Option J) (p : J → ℝ) :
      HMTrace mode M μ p μ p 0 0
  | step {μ₁ μ₂ μ₃ : I → Option J} {p₁ p₂ p₃ : J → ℝ} {k o s : ℕ} :
      M.HMOuterStep mode μ₁ p₁ μ₂ p₂ k →
      HMTrace mode M μ₂ p₂ μ₃ p₃ o s →
      HMTrace mode M μ₁ p₁ μ₃ p₃ (o + 1) (s + k)

/-- Characterization of `HMInnerStep`. -/
theorem hmInnerStep_iff (mode : DeltaMode) (M : Market I J) {r : I}
    {μ μ' : I → Option J} {p p' : J → ℝ} :
    M.HMInnerStep mode r μ p μ' p' ↔
      μ r = none ∧
      M.dummy ∉ M.altTreeItems p μ r ∧
      (∀ j ∈ M.altTreeItems p μ r, ∃ i', μ i' = some j) ∧
      p' = M.hmPriceUpdate mode p (M.altTreeBidders p μ r) ∧
      μ' = M.hmFilterMatching p' μ :=
  Iff.rfl

/-- Characterization of `HMOuterStep`. -/
theorem hmOuterStep_iff (mode : DeltaMode) (M : Market I J)
    {μ μ' : I → Option J} {p p' : J → ℝ} {k : ℕ} :
    M.HMOuterStep mode μ p μ' p' k ↔
      ∃ (r : I) (μ₁ : I → Option J),
        μ r = none ∧
        M.HMInnerSteps mode r μ p μ₁ p' k ∧
        (M.dummy ∈ M.altTreeItems p' μ₁ r ∨
          ∃ j ∈ M.altTreeItems p' μ₁ r, ∀ i', μ₁ i' ≠ some j) ∧
        M.IsAltAugment p' μ₁ r μ' :=
  Iff.rfl

/-- One `HMInnerStep` preserves validity, `p dummy = 0`, `p ≥ 0`, monotonicity `p ≤ p'`,
and the **Lemma 3** invariant `p' ≤ p_stable` for every stable matching! -/
theorem HMInnerStep.preserves {mode : DeltaMode} {M : Market I J} {r : I}
    {μ μ' : I → Option J} {p p' : J → ℝ}
    (hstep : M.HMInnerStep mode r μ p μ' p')
    (hvalid : M.IsValidPartialMatching p μ)
    (hdummy : p M.dummy = 0)
    (hnonneg : ∀ j, 0 ≤ p j) :
    M.IsValidPartialMatching p' μ' ∧
    p' M.dummy = 0 ∧
    (∀ j, 0 ≤ p' j) ∧
    (∀ j, p j ≤ p' j) ∧
    (∀ μs ps, M.IsStable μs ps → (∀ j, p j ≤ ps j) → ∀ j, p' j ≤ ps j) := by
  obtain ⟨hr, hdS, hall, hp', hμ'⟩ := hstep
  set T := M.altTreeBidders p μ r
  have hTne : T.Nonempty := M.altTreeBidders_nonempty p μ r
  have hdF : M.dummy ∉ M.firstChoiceImage p T := by
    intro hd
    obtain ⟨i, hiT, hfc⟩ := M.mem_firstChoiceImage.mp hd
    have hffc := (M.firstChoice_dummy_iff_feasible hdummy i).mp hfc
    exact hdS ((M.mem_altTreeItems).mpr ⟨i, hiT, hffc⟩)
  have hstep_pos : 0 < M.hmStepSize mode p T := by
    cases mode with
    | sharp => exact M.deltaReal_pos hdummy hTne hdF
    | pair => exact M.deltaPairReal_pos hdummy hTne hdF
  have hstep_le : M.hmStepSize mode p T ≤ M.deltaReal p T := by
    cases mode with
    | sharp => exact le_rfl
    | pair => exact M.deltaPairReal_le_deltaReal hdummy hTne hdF
  have hover := M.altTree_isStrictlyOverdemanded hr hvalid hdS hall
  have hmono : ∀ j, p j ≤ p' j := by
    intro j
    rw [hp']
    by_cases hj : j ∈ M.firstChoiceImage p T
    · rw [M.hmPriceUpdate_of_mem mode hj]; linarith
    · rw [M.hmPriceUpdate_of_notMem mode hj]
  refine ⟨hμ' ▸ M.hmFilterMatching_valid p' hvalid.1, ?_, fun j ↦ le_trans (hnonneg j) (hmono j),
    hmono, ?_⟩
  · rw [hp', M.hmPriceUpdate_of_notMem mode hdF, hdummy]
  · intro μs ps hs hle j
    rw [hp']
    by_cases hj : j ∈ M.firstChoiceImage p T
    · rw [M.hmPriceUpdate_of_mem mode hj]
      have hlb := M.overdemand_price_lower_bound hdummy hover hs hle j hj
      linarith
    · rw [M.hmPriceUpdate_of_notMem mode hj]
      exact hle j

/-- `HMInnerSteps` preserves `μ r = none` for the root bidder `r`. -/
theorem HMInnerSteps.root_none {mode : DeltaMode} {M : Market I J} {r : I}
    {μ μ' : I → Option J} {p p' : J → ℝ} {k : ℕ}
    (hsteps : M.HMInnerSteps mode r μ p μ' p' k) (hr : μ r = none) :
    μ' r = none := by
  induction hsteps with
  | refl => exact hr
  | step h1 _ ih =>
    obtain ⟨_, _, _, _, hμ2⟩ := h1
    exact ih (hμ2 ▸ M.hmFilterMatching_of_none _ hr)

/-- Multi-step `HMInnerSteps` preserves validity, `p dummy = 0`, `p ≥ 0`, monotonicity,
and the Lemma 3 invariant. -/
theorem HMInnerSteps.preserves {mode : DeltaMode} {M : Market I J} {r : I}
    {μ μ' : I → Option J} {p p' : J → ℝ} {k : ℕ}
    (hsteps : M.HMInnerSteps mode r μ p μ' p' k)
    (hvalid : M.IsValidPartialMatching p μ)
    (hdummy : p M.dummy = 0)
    (hnonneg : ∀ j, 0 ≤ p j) :
    M.IsValidPartialMatching p' μ' ∧
    p' M.dummy = 0 ∧
    (∀ j, 0 ≤ p' j) ∧
    (∀ j, p j ≤ p' j) ∧
    (∀ μs ps, M.IsStable μs ps → (∀ j, p j ≤ ps j) → ∀ j, p' j ≤ ps j) := by
  induction hsteps with
  | refl μ p => exact ⟨hvalid, hdummy, hnonneg, fun _ ↦ le_rfl, fun _ _ _ h ↦ h⟩
  | step h1 _ ih =>
    obtain ⟨hv2, hd2, hn2, hm12, hinv12⟩ := h1.preserves hvalid hdummy hnonneg
    obtain ⟨hv3, hd3, hn3, hm23, hinv23⟩ := ih hv2 hd2 hn2
    exact ⟨hv3, hd3, hn3, fun j ↦ le_trans (hm12 j) (hm23 j),
      fun μs ps hs hle ↦ hinv23 μs ps hs (hinv12 μs ps hs hle)⟩

/-- One `HMOuterStep` preserves validity, `p dummy = 0`, `p ≥ 0`, monotonicity,
and the Lemma 3 invariant. -/
theorem HMOuterStep.preserves {mode : DeltaMode} {M : Market I J}
    {μ μ' : I → Option J} {p p' : J → ℝ} {k : ℕ}
    (hstep : M.HMOuterStep mode μ p μ' p' k)
    (hvalid : M.IsValidPartialMatching p μ)
    (hdummy : p M.dummy = 0)
    (hnonneg : ∀ j, 0 ≤ p j) :
    M.IsValidPartialMatching p' μ' ∧
    p' M.dummy = 0 ∧
    (∀ j, 0 ≤ p' j) ∧
    (∀ j, p j ≤ p' j) ∧
    (∀ μs ps, M.IsStable μs ps → (∀ j, p j ≤ ps j) → ∀ j, p' j ≤ ps j) := by
  obtain ⟨r, μ₁, _, hinner, _, haug⟩ := hstep
  obtain ⟨hv1, hd1, hn1, hm1, hinv1⟩ := hinner.preserves hvalid hdummy hnonneg
  exact ⟨haug.isValidPartialMatching hv1, hd1, hn1, hm1, hinv1⟩

/-- Full `HMTrace` preserves validity, `p dummy = 0`, `p ≥ 0`, monotonicity, and Lemma 3. -/
theorem HMTrace.preserves {mode : DeltaMode} {M : Market I J}
    {μ₀ μ : I → Option J} {p₀ p : J → ℝ} {o s : ℕ}
    (htrace : M.HMTrace mode μ₀ p₀ μ p o s)
    (hvalid : M.IsValidPartialMatching p₀ μ₀)
    (hdummy : p₀ M.dummy = 0)
    (hnonneg : ∀ j, 0 ≤ p₀ j) :
    M.IsValidPartialMatching p μ ∧
    p M.dummy = 0 ∧
    (∀ j, 0 ≤ p j) ∧
    (∀ j, p₀ j ≤ p j) ∧
    (∀ μs ps, M.IsStable μs ps → (∀ j, p₀ j ≤ ps j) → ∀ j, p j ≤ ps j) := by
  induction htrace with
  | refl μ p => exact ⟨hvalid, hdummy, hnonneg, fun _ ↦ le_rfl, fun _ _ _ h ↦ h⟩
  | step h1 _ ih =>
    obtain ⟨hv2, hd2, hn2, hm12, hinv12⟩ := h1.preserves hvalid hdummy hnonneg
    obtain ⟨hv3, hd3, hn3, hm23, hinv23⟩ := ih hv2 hd2 hn2
    exact ⟨hv3, hd3, hn3, fun j ↦ le_trans (hm12 j) (hm23 j),
      fun μs ps hs hle ↦ hinv23 μs ps hs (hinv12 μs ps hs hle)⟩

/-- **Lemma 3** (`lem:induction`, `main.tex:376–378`): for any reachable state `(μ, p)` of the
Modified HM starting from `μ₀ = ∅, p₀ = 0` (under either `DeltaMode.sharp` or `DeltaMode.pair`),
and any stable matching `(μ', p')`, we have `p j ≤ p' j` for all items `j`. -/
theorem hmTrace_price_le_stable {mode : DeltaMode} {M : Market I J}
    {μ : I → Option J} {p : J → ℝ} {o s : ℕ}
    (htrace : M.HMTrace mode (fun _ ↦ none) (fun _ ↦ 0) μ p o s)
    {μ' : I → J} {p' : J → ℝ} (hs' : M.IsStable μ' p') :
    ∀ j : J, p j ≤ p' j := by
  have hinit : M.IsValidPartialMatching (fun _ ↦ 0) (fun _ ↦ none) :=
    ⟨M.isPartialMatching_empty, fun _ _ h ↦ by cases h⟩
  have hinv := (htrace.preserves hinit rfl (fun _ ↦ le_rfl)).2.2.2.2
  exact hinv μ' p' hs' hs'.price_nonneg

/-- **Conditional Optimality on Termination** (combining Lemma 1 and Lemma 3):
whenever a Modified HM execution trace terminates with every bidder matched, the output
matching and prices are feasible, stable, and bidder optimal. -/
theorem hmTrace_terminating_bidderOptimal {mode : DeltaMode} {M : Market I J}
    {μ : I → Option J} {p : J → ℝ} {o s : ℕ}
    (htrace : M.HMTrace mode (fun _ ↦ none) (fun _ ↦ 0) μ p o s)
    (htot : ∀ i : I, (μ i).isSome) :
    M.IsBidderOptimal (fun i ↦ (μ i).get (htot i)) p := by
  have hinit : M.IsValidPartialMatching (fun _ ↦ 0) (fun _ ↦ none) :=
    ⟨M.isPartialMatching_empty, fun _ _ h ↦ by cases h⟩
  obtain ⟨hvalid, hdummy, hnonneg, _, hinv⟩ := htrace.preserves hinit rfl (fun _ ↦ le_rfl)
  have hstab : M.IsStable (fun i ↦ (μ i).get (htot i)) p := by
    rw [M.isStable_iff_feasibleFirstChoice hdummy hnonneg]
    refine ⟨M.isMatching_of_partial hvalid.1 htot, fun i ↦ ?_⟩
    exact hvalid.2 i ((μ i).get (htot i)) (Option.some_get (htot i)).symm
  exact M.isBidderOptimal_of_min_prices hstab fun μ' p' hs' ↦ hinv μ' p' hs' hs'.price_nonneg

end ModifiedHMTransitions

end Market

end Papers.arxiv_0912_1934
