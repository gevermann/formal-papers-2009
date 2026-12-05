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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.WithBot

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

/-!
# Sponsored Search Markets: Core Definitions

Core definitions and basic API for the sponsored search matching market model of
Paul Dütting, Monika Henzinger, and Ingmar Weber, *Sponsored Search, Market Equilibria,
and the Hungarian Method* (`arXiv:0912.1934`, Sections 2–4).

## Main definitions

* `Papers.arxiv_0912_1934.Market`: a sponsored search market with bidder set `I`, item set `J`,
  dummy item `dummy : J`, valuations `val`, per-bidder-item reserve prices `reserve`, and
  per-bidder-item maximum prices `maxPrice : I → J → WithTop ℝ`.
* `Papers.arxiv_0912_1934.Market.IsMatching`, `IsPartialMatching`: complete and partial
  bidder-to-item matchings allowing multiple bidders on the dummy item.
* `Papers.arxiv_0912_1934.Market.itemUtility`, `bidderUtility`, `maxUtility`: linear utilities
  with hard maximum prices taking values in `WithBot ℝ`.
* `Papers.arxiv_0912_1934.Market.IsFeasible`, `IsStable`, `IsBidderOptimal`,
  `IsRelaxedStable`: feasibility, stability, bidder optimality, and relaxed stability
  (Section 2 and Section 3 of `main.tex`).
* `Papers.arxiv_0912_1934.Market.FirstChoice`, `FeasibleFirstChoice`: the first choice graph
  `F_p` and feasible first choice graph `F̃_p` (Section 4 of `main.tex`).
* `Papers.arxiv_0912_1934.IsTruthful`: dominant-strategy truthfulness of a market mechanism.
-/

public section

namespace Papers.arxiv_0912_1934

/-- A sponsored search market (Section 2 of `arXiv:0912.1934`, `main.tex:116`).
Every bidder `i : I` and item `j : J` has a valuation `val i j`, a reserve price `reserve i j`,
and a maximum price `maxPrice i j : WithTop ℝ` (allowing `⊤` for `∞`). The distinguished dummy
item `dummy : J` has valuation `0`, reserve price `0`, and maximum price `⊤` for all bidders. -/
@[ext]
structure Market (I J : Type*) where
  /-- The distinguished dummy item `j₀ ∈ J`. -/
  dummy : J
  /-- Valuation `v_{i,j}` of bidder `i` for item `j`. -/
  val : I → J → ℝ
  /-- Per-bidder-item reserve price `r_{i,j}`. -/
  reserve : I → J → ℝ
  /-- Per-bidder-item maximum price `m_{i,j} ∈ ℝ ∪ {∞}`. -/
  maxPrice : I → J → WithTop ℝ
  /-- Every bidder has valuation `0` for the dummy item. -/
  val_dummy : ∀ i, val i dummy = 0
  /-- Every bidder has reserve price `0` for the dummy item. -/
  reserve_dummy : ∀ i, reserve i dummy = 0
  /-- Every bidder has maximum price `∞` for the dummy item. -/
  maxPrice_dummy : ∀ i, maxPrice i dummy = ⊤

namespace Market

section Basic

variable {I J : Type*} (M : Market I J)

/-- A complete matching `μ : I → J` assigns every bidder to a single item so that every
non-dummy item is assigned to at most one bidder (`main.tex:118`). -/
def IsMatching (μ : I → J) : Prop :=
  ∀ ⦃i₁ i₂ : I⦄, μ i₁ = μ i₂ → μ i₁ ≠ M.dummy → i₁ = i₂

/-- A partial matching `μ : I → Option J` assigns each bidder to at most one item so that
every non-dummy item is assigned to at most one bidder (used in Section 4 of `main.tex`). -/
def IsPartialMatching (μ : I → Option J) : Prop :=
  ∀ ⦃i₁ i₂ : I⦄ ⦃j : J⦄, μ i₁ = some j → μ i₂ = some j → j ≠ M.dummy → i₁ = i₂

/-- The utility `u_{i,j}(p_j) ∈ ℝ ∪ {-∞}` of bidder `i` for item `j` at price `p j`:
`v_{i,j} - p_j` if `p_j < m_{i,j}`, and `-∞` (`⊥`) if `p_j ≥ m_{i,j}` (`main.tex:120`). -/
noncomputable def itemUtility (p : J → ℝ) (i : I) (j : J) : WithBot ℝ := by
  classical
  exact if (p j : WithTop ℝ) < M.maxPrice i j then ↑(M.val i j - p j) else ⊥

/-- The utility `u_i` of bidder `i` under matching `μ` and prices `p`: `0` if bidder `i` is
matched to the dummy item, and `u_{i, μ i}(p (μ i))` otherwise (`main.tex:120`). -/
noncomputable def bidderUtility (μ : I → J) (p : J → ℝ) (i : I) : WithBot ℝ := by
  classical
  exact if μ i = M.dummy then (0 : ℝ) else M.itemUtility p i (μ i)

/-- A matching `μ` with prices `p` is *feasible* (`main.tex:122`) if `μ` is a matching,
`u_i ≥ 0` for all `i`, `p_{j₀} = 0`, `p_j ≥ 0` for all `j`, and `r_{i,j} ≤ p_j < m_{i,j}`
for all `(i, j) ∈ μ`. -/
structure IsFeasible (μ : I → J) (p : J → ℝ) : Prop where
  /-- `μ` is a valid bidder-to-item matching. -/
  isMatching : M.IsMatching μ
  /-- Every bidder receives nonnegative utility. -/
  utility_nonneg : ∀ i, ((0 : ℝ) : WithBot ℝ) ≤ M.bidderUtility μ p i
  /-- The dummy item has price `0`. -/
  price_dummy : p M.dummy = 0
  /-- Every item has nonnegative price. -/
  price_nonneg : ∀ j, 0 ≤ p j
  /-- Every matched pair meets its reserve price. -/
  reserve_le : ∀ i, M.reserve i (μ i) ≤ p (μ i)
  /-- Every matched pair stays strictly below its maximum price. -/
  lt_maxPrice : ∀ i, (p (μ i) : WithTop ℝ) < M.maxPrice i (μ i)

/-- A feasible matching `μ` with prices `p` is *stable* (`main.tex:122`) if every bidder `i`
gets at least `u_{i,j}(p_j)` for every item `j`. -/
structure IsStable (μ : I → J) (p : J → ℝ) : Prop extends M.IsFeasible μ p where
  /-- No bidder prefers another item at the posted prices. -/
  stable : ∀ i j, M.itemUtility p i j ≤ M.bidderUtility μ p i

/-- A stable matching `μ` with prices `p` is *bidder optimal* (`main.tex:122`) if every
bidder's utility is at least as high as in any other stable matching. -/
structure IsBidderOptimal (μ : I → J) (p : J → ℝ) : Prop extends M.IsStable μ p where
  /-- Every bidder achieves at least the utility of any stable matching. -/
  optimal : ∀ μ' p', M.IsStable μ' p' → ∀ i, M.bidderUtility μ' p' i ≤ M.bidderUtility μ p i

/-- A feasible matching `μ` with prices `p` is *relaxed stable* (Aggarwal et al. 2009;
Section 3 of `main.tex:132`) if for every `(i, j)` either `p_j ≥ m_{i,j}` or
`u_i ≥ v_{i,j} - max(p_j, r_{i,j})`. -/
structure IsRelaxedStable (μ : I → J) (p : J → ℝ) : Prop extends M.IsFeasible μ p where
  /-- No bidder envies an item at `max(p_j, r_{i,j})` below its maximum price. -/
  relaxed_stable : ∀ i j, (p j : WithTop ℝ) < M.maxPrice i j →
    ((M.val i j - max (p j) (M.reserve i j) : ℝ) : WithBot ℝ) ≤ M.bidderUtility μ p i

/-- Weak feasibility (inclusive maximum price `p_j ≤ m_{i,j}`), used in Aggarwal et al. (2009)
and Example 2 of Section 3 (`main.tex:141`). -/
structure IsWeaklyFeasible (μ : I → J) (p : J → ℝ) : Prop where
  /-- `μ` is a valid bidder-to-item matching. -/
  isMatching : M.IsMatching μ
  /-- Every matched bidder has `0 ≤ v_{i, μ i} - p_{μ i}`. -/
  utility_nonneg : ∀ i, 0 ≤ M.val i (μ i) - p (μ i)
  /-- The dummy item has price `0`. -/
  price_dummy : p M.dummy = 0
  /-- Every item has nonnegative price. -/
  price_nonneg : ∀ j, 0 ≤ p j
  /-- Every matched pair meets its reserve price. -/
  reserve_le : ∀ i, M.reserve i (μ i) ≤ p (μ i)
  /-- Every matched pair satisfies the inclusive maximum-price bound. -/
  le_maxPrice : ∀ i, (p (μ i) : WithTop ℝ) ≤ M.maxPrice i (μ i)

/-- Relaxed stability under inclusive maximum-price feasibility (Example 2, `main.tex:141`). -/
structure IsWeaklyRelaxedStable (μ : I → J) (p : J → ℝ) : Prop
    extends M.IsWeaklyFeasible μ p where
  /-- For every `(i, j)`, either `p_j ≥ m_{i,j}` or
  `v_{i, μ i} - p_{μ i} ≥ v_{i,j} - max(p_j, r_{i,j})`. -/
  relaxed_stable : ∀ i j, (p j : WithTop ℝ) < M.maxPrice i j →
    M.val i j - max (p j) (M.reserve i j) ≤ M.val i (μ i) - p (μ i)

/-- The first choice graph `F_p`: edge `(i, j)` holds iff item `j` maximizes `u_{i, ·}(p_·)`
for bidder `i` (`main.tex:172`). -/
def FirstChoice (p : J → ℝ) (i : I) (j : J) : Prop :=
  ∀ j' : J, M.itemUtility p i j' ≤ M.itemUtility p i j

/-- The feasible first choice graph `F̃_p`: edge `(i, j)` holds iff `(i, j) ∈ F_p` and
`p_j ≥ r_{i,j}` (`main.tex:174`). -/
def FeasibleFirstChoice (p : J → ℝ) (i : I) (j : J) : Prop :=
  M.FirstChoice p i j ∧ M.reserve i j ≤ p j

/-- A market has *per-item reserve prices* if `r_{i,j}` depends only on `j`. -/
def HasPerItemReserves : Prop :=
  ∀ i₁ i₂ j, M.reserve i₁ j = M.reserve i₂ j

/-- A market has *zero reserve prices* if `r_{i,j} = 0` for all `i, j`. -/
def HasZeroReserves : Prop :=
  ∀ i j, M.reserve i j = 0

/-- A market has *per-bidder maximum prices* on non-dummy items if `m_{i,j} = m_i`
for all `j ≠ dummy` (`main.tex:400`). -/
def HasPerBidderMaxPrices : Prop :=
  ∀ i, ∃ m : WithTop ℝ, ∀ j, j ≠ M.dummy → M.maxPrice i j = m

/-- A market has *distinct per-bidder maximum prices* on non-dummy items (`main.tex:400`). -/
def HasDistinctPerBidderMaxPrices : Prop :=
  ∃ m : I → WithTop ℝ, Function.Injective m ∧ ∀ i j, j ≠ M.dummy → M.maxPrice i j = m i

/-- Characterization of `IsMatching`. -/
theorem isMatching_iff {μ : I → J} :
    M.IsMatching μ ↔ ∀ ⦃i₁ i₂ : I⦄, μ i₁ = μ i₂ → μ i₁ ≠ M.dummy → i₁ = i₂ :=
  Iff.rfl

/-- Characterization of `IsPartialMatching`. -/
theorem isPartialMatching_iff {μ : I → Option J} :
    M.IsPartialMatching μ ↔
      ∀ ⦃i₁ i₂ : I⦄ ⦃j : J⦄, μ i₁ = some j → μ i₂ = some j → j ≠ M.dummy → i₁ = i₂ :=
  Iff.rfl

/-- Characterization of `FirstChoice`. -/
theorem firstChoice_iff {p : J → ℝ} {i : I} {j : J} :
    M.FirstChoice p i j ↔ ∀ j' : J, M.itemUtility p i j' ≤ M.itemUtility p i j :=
  Iff.rfl

/-- Characterization of `FeasibleFirstChoice`. -/
theorem feasibleFirstChoice_iff {p : J → ℝ} {i : I} {j : J} :
    M.FeasibleFirstChoice p i j ↔ M.FirstChoice p i j ∧ M.reserve i j ≤ p j :=
  Iff.rfl

/-- Characterization of `HasPerItemReserves`. -/
theorem hasPerItemReserves_iff :
    M.HasPerItemReserves ↔ ∀ i₁ i₂ j, M.reserve i₁ j = M.reserve i₂ j :=
  Iff.rfl

/-- Characterization of `HasZeroReserves`. -/
theorem hasZeroReserves_iff :
    M.HasZeroReserves ↔ ∀ i j, M.reserve i j = 0 :=
  Iff.rfl

/-- Characterization of `HasDistinctPerBidderMaxPrices`. -/
theorem hasDistinctPerBidderMaxPrices_iff :
    M.HasDistinctPerBidderMaxPrices ↔
      ∃ m : I → WithTop ℝ, Function.Injective m ∧ ∀ i j, j ≠ M.dummy → M.maxPrice i j = m i :=
  Iff.rfl

/-- Two markets with the same dummy item share the same valid matchings. -/
theorem isMatching_congr_dummy {M₁ M₂ : Market I J} (hd : M₁.dummy = M₂.dummy) {μ : I → J} :
    M₁.IsMatching μ ↔ M₂.IsMatching μ := by
  simp only [isMatching_iff, hd]

/-- `itemUtility` depends on the price vector `p` only through `p j`. -/
theorem itemUtility_congr_price {p₁ p₂ : J → ℝ} {i : I} {j : J} (h : p₁ j = p₂ j) :
    M.itemUtility p₁ i j = M.itemUtility p₂ i j := by
  classical
  simp only [itemUtility, h]

/-- `bidderUtility` equals `0` when bidder `i` is matched to `dummy`. -/
theorem bidderUtility_of_eq_dummy {μ : I → J} {p : J → ℝ} {i : I} (h : μ i = M.dummy) :
    M.bidderUtility μ p i = ((0 : ℝ) : WithBot ℝ) := by
  classical
  simp [bidderUtility, h]

/-- `bidderUtility` equals `itemUtility` when bidder `i` is matched to a non-dummy item. -/
theorem bidderUtility_of_ne_dummy {μ : I → J} {p : J → ℝ} {i : I} (h : μ i ≠ M.dummy) :
    M.bidderUtility μ p i = M.itemUtility p i (μ i) := by
  classical
  simp [bidderUtility, h]

/-- Evaluation of `itemUtility` when `p j < m_{i,j}`. -/
theorem itemUtility_of_lt {p : J → ℝ} {i : I} {j : J}
    (h : (p j : WithTop ℝ) < M.maxPrice i j) :
    M.itemUtility p i j = ↑(M.val i j - p j) := by
  classical
  simp [itemUtility, h]

/-- Evaluation of `itemUtility` when `m_{i,j} ≤ p j`. -/
theorem itemUtility_of_le {p : J → ℝ} {i : I} {j : J}
    (h : M.maxPrice i j ≤ (p j : WithTop ℝ)) :
    M.itemUtility p i j = ⊥ := by
  classical
  have hnot : ¬ ((p j : WithTop ℝ) < M.maxPrice i j) := not_lt.mpr h
  simp [itemUtility, hnot]

/-- Evaluation of `itemUtility` at the dummy item when `p dummy = 0`. -/
theorem itemUtility_dummy {p : J → ℝ} (hp : p M.dummy = 0) (i : I) :
    M.itemUtility p i M.dummy = ((0 : ℝ) : WithBot ℝ) := by
  have hlt : (p M.dummy : WithTop ℝ) < M.maxPrice i M.dummy := by
    rw [M.maxPrice_dummy]
    exact WithTop.coe_lt_top _
  rw [M.itemUtility_of_lt hlt, M.val_dummy, hp, sub_zero]

/-- `itemUtility` is antitone in the item's price. -/
theorem itemUtility_anti {p p' : J → ℝ} {i : I} {j : J} (hle : p j ≤ p' j) :
    M.itemUtility p' i j ≤ M.itemUtility p i j := by
  classical
  by_cases h' : (p' j : WithTop ℝ) < M.maxPrice i j
  · have h : (p j : WithTop ℝ) < M.maxPrice i j :=
      lt_of_le_of_lt (WithTop.coe_le_coe.mpr hle) h'
    rw [M.itemUtility_of_lt h', M.itemUtility_of_lt h]
    exact WithBot.coe_le_coe.mpr (by linarith)
  · rw [M.itemUtility_of_le (not_lt.mp h')]
    exact bot_le

/-- If `itemUtility` is above a real value `c`, then `p j < m_{i,j}` and `c ≤ v_{i,j} - p j`. -/
theorem lt_maxPrice_and_le_of_coe_le_itemUtility {p : J → ℝ} {i : I} {j : J} {c : ℝ}
    (h : (c : WithBot ℝ) ≤ M.itemUtility p i j) :
    (p j : WithTop ℝ) < M.maxPrice i j ∧ c ≤ M.val i j - p j := by
  by_cases hlt : (p j : WithTop ℝ) < M.maxPrice i j
  · rw [M.itemUtility_of_lt hlt] at h
    exact ⟨hlt, WithBot.coe_le_coe.mp h⟩
  · rw [M.itemUtility_of_le (not_lt.mp hlt)] at h
    exact absurd h (by simp)

/-- When `p dummy = 0`, `bidderUtility μ p i` coincides with `itemUtility p i (μ i)`. -/
theorem bidderUtility_eq_itemUtility {μ : I → J} {p : J → ℝ}
    (hp : p M.dummy = 0) (i : I) :
    M.bidderUtility μ p i = M.itemUtility p i (μ i) := by
  classical
  by_cases h : μ i = M.dummy
  · simp [bidderUtility, h, M.itemUtility_dummy hp]
  · simp [bidderUtility, h]

/-- Under a feasible matching, bidder `i`'s utility is the real value `v_{i, μ i} - p (μ i)`. -/
theorem IsFeasible.bidderUtility_eq {M : Market I J} {μ : I → J} {p : J → ℝ}
    (hf : M.IsFeasible μ p) (i : I) :
    M.bidderUtility μ p i = ↑(M.val i (μ i) - p (μ i)) := by
  rw [M.bidderUtility_eq_itemUtility hf.price_dummy, M.itemUtility_of_lt (hf.lt_maxPrice i)]

/-- Under a feasible matching, `0 ≤ v_{i, μ i} - p (μ i)`. -/
theorem IsFeasible.sub_nonneg {M : Market I J} {μ : I → J} {p : J → ℝ}
    (hf : M.IsFeasible μ p) (i : I) :
    0 ≤ M.val i (μ i) - p (μ i) := by
  have h := hf.utility_nonneg i
  rw [hf.bidderUtility_eq i] at h
  exact WithBot.coe_le_coe.mp h

/-- Under a stable matching, for any item `j` with `p j < m_{i,j}`,
`v_{i,j} - p j ≤ v_{i, μ i} - p (μ i)`. -/
theorem IsStable.val_sub_le {M : Market I J} {μ : I → J} {p : J → ℝ} (hs : M.IsStable μ p)
    {i : I} {j : J} (hlt : (p j : WithTop ℝ) < M.maxPrice i j) :
    M.val i j - p j ≤ M.val i (μ i) - p (μ i) := by
  have h := hs.stable i j
  rw [M.itemUtility_of_lt hlt, hs.toIsFeasible.bidderUtility_eq i] at h
  exact WithBot.coe_le_coe.mp h

/-- Every stable matching is relaxed stable (`main.tex:132`). -/
theorem IsStable.isRelaxedStable {M : Market I J} {μ : I → J} {p : J → ℝ}
    (hs : M.IsStable μ p) :
    M.IsRelaxedStable μ p where
  toIsFeasible := hs.toIsFeasible
  relaxed_stable i j hlt := by
    rw [hs.toIsFeasible.bidderUtility_eq i]
    refine WithBot.coe_le_coe.mpr ?_
    have hst := hs.val_sub_le hlt
    have hmax : p j ≤ max (p j) (M.reserve i j) := le_max_left _ _
    linarith

/-- If `p dummy = 0` and `(i, j) ∈ F_p`, then `p j < m_{i,j}` and `0 ≤ v_{i,j} - p j`
(`main.tex:172`, observation (1)). -/
theorem FirstChoice.lt_maxPrice_and_nonneg {M : Market I J} {p : J → ℝ} (hp : p M.dummy = 0)
    {i : I} {j : J} (h : M.FirstChoice p i j) :
    (p j : WithTop ℝ) < M.maxPrice i j ∧ 0 ≤ M.val i j - p j := by
  have h0 : ((0 : ℝ) : WithBot ℝ) ≤ M.itemUtility p i j := by
    rw [← M.itemUtility_dummy hp i]
    exact h M.dummy
  exact M.lt_maxPrice_and_le_of_coe_le_itemUtility h0

/-- If `p dummy = 0` and `(i, j) ∈ F_p`, then `p j < m_{i,j}` (`main.tex:172`). -/
theorem FirstChoice.lt_maxPrice {M : Market I J} {p : J → ℝ} (hp : p M.dummy = 0)
    {i : I} {j : J} (h : M.FirstChoice p i j) :
    (p j : WithTop ℝ) < M.maxPrice i j :=
  (h.lt_maxPrice_and_nonneg hp).1

/-- If `p dummy = 0` and `(i, j) ∈ F̃_p`, then `r_{i,j} ≤ p j < m_{i,j}` (`main.tex:174`). -/
theorem FeasibleFirstChoice.reserve_le_and_lt_maxPrice {M : Market I J} {p : J → ℝ}
    (hp : p M.dummy = 0) {i : I} {j : J} (h : M.FeasibleFirstChoice p i j) :
    M.reserve i j ≤ p j ∧ (p j : WithTop ℝ) < M.maxPrice i j :=
  ⟨h.2, h.1.lt_maxPrice hp⟩

/-- At `p dummy = 0`, the dummy item belongs to `F_p(i)` iff it belongs to `F̃_p(i)`. -/
theorem firstChoice_dummy_iff_feasible {p : J → ℝ} (hp : p M.dummy = 0) (i : I) :
    M.FirstChoice p i M.dummy ↔ M.FeasibleFirstChoice p i M.dummy := by
  refine ⟨fun h ↦ ⟨h, ?_⟩, fun h ↦ h.1⟩
  rw [M.reserve_dummy, hp]

/-- Characterization of stability via the feasible first choice graph `F̃_p` (`main.tex:174`,
observation (2)): given prices with `p dummy = 0` and `p ≥ 0`, `(μ, p)` is stable iff `μ` is a
matching and every matched edge lies in `F̃_p`. -/
theorem isStable_iff_feasibleFirstChoice {μ : I → J} {p : J → ℝ}
    (hdummy : p M.dummy = 0) (hnonneg : ∀ j, 0 ≤ p j) :
    M.IsStable μ p ↔ M.IsMatching μ ∧ ∀ i, M.FeasibleFirstChoice p i (μ i) := by
  constructor
  · intro hs
    refine ⟨hs.isMatching, fun i ↦ ⟨fun j' ↦ ?_, hs.reserve_le i⟩⟩
    rw [← M.bidderUtility_eq_itemUtility hdummy i]
    exact hs.stable i j'
  · rintro ⟨hm, hffc⟩
    refine ⟨⟨hm, ?_, hdummy, hnonneg, fun i ↦ (hffc i).2,
      fun i ↦ (hffc i).1.lt_maxPrice hdummy⟩, fun i j ↦ ?_⟩
    · intro i
      rw [M.bidderUtility_eq_itemUtility hdummy i,
        M.itemUtility_of_lt ((hffc i).1.lt_maxPrice hdummy)]
      exact WithBot.coe_le_coe.mpr ((hffc i).1.lt_maxPrice_and_nonneg hdummy).2
    · rw [M.bidderUtility_eq_itemUtility hdummy i]
      exact (hffc i).1 j

/-- Every stable matching uses only edges of `F_p` (`main.tex:172`, observation (2)). -/
theorem IsStable.firstChoice {M : Market I J} {μ : I → J} {p : J → ℝ}
    (hs : M.IsStable μ p) (i : I) :
    M.FirstChoice p i (μ i) :=
  (((M.isStable_iff_feasibleFirstChoice hs.price_dummy hs.price_nonneg).mp hs).2 i).1

/-- Every stable matching uses only edges of `F̃_p` (`main.tex:174`, observation (2)). -/
theorem IsStable.feasibleFirstChoice {M : Market I J} {μ : I → J} {p : J → ℝ}
    (hs : M.IsStable μ p) (i : I) :
    M.FeasibleFirstChoice p i (μ i) :=
  ((M.isStable_iff_feasibleFirstChoice hs.price_dummy hs.price_nonneg).mp hs).2 i

/-- Every matching using `dummy` for all bidders is valid. -/
theorem isMatching_const_dummy : M.IsMatching (fun _ ↦ M.dummy) := by
  intro _ _ _ hne
  exact absurd rfl hne

/-- The empty partial matching `fun _ ↦ none` is valid. -/
theorem isPartialMatching_empty : M.IsPartialMatching (fun _ ↦ none) := by
  intro _ _ _ h
  cases h

/-- Promoting a total partial matching to a complete matching preserves validity. -/
theorem isMatching_of_partial {μ : I → Option J} (hpm : M.IsPartialMatching μ)
    (htot : ∀ i, (μ i).isSome) :
    M.IsMatching (fun i ↦ (μ i).get (htot i)) := by
  intro i₁ i₂ heq hne
  dsimp only at heq hne
  have h1 : μ i₁ = some ((μ i₁).get (htot i₁)) := (Option.some_get (htot i₁)).symm
  have h2 : μ i₂ = some ((μ i₁).get (htot i₁)) := by
    rw [heq]
    exact (Option.some_get (htot i₂)).symm
  exact hpm h1 h2 hne

/-- Every bidder has at least one first-choice item at any price vector when `J` is finite. -/
theorem exists_firstChoice [Finite J] (p : J → ℝ) (i : I) : ∃ j : J, M.FirstChoice p i j := by
  have := Fintype.ofFinite J
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' ⟨M.dummy, Finset.mem_univ M.dummy⟩
    (fun k ↦ M.itemUtility p i k)
  exact ⟨j, fun j' ↦ hj.symm ▸ Finset.le_sup' (fun k ↦ M.itemUtility p i k) (Finset.mem_univ j')⟩

end Basic

section Finite

variable {I J : Type*} [Fintype J] (M : Market I J)

/-- Maximum achievable utility `u_i = max_j u_{i,j}(p_j)` in `WithBot ℝ` (`main.tex:341`). -/
noncomputable def maxUtility (p : J → ℝ) (i : I) : WithBot ℝ :=
  Finset.univ.sup' ⟨M.dummy, Finset.mem_univ _⟩ (fun j ↦ M.itemUtility p i j)

/-- Real-valued maximum utility `u_i : ℝ` (equals `maxUtility` whenever `p dummy = 0`). -/
noncomputable def maxUtilityReal (p : J → ℝ) (i : I) : ℝ :=
  (M.maxUtility p i).unbotD 0

/-- Every item's utility is at most `maxUtility`. -/
theorem itemUtility_le_maxUtility (p : J → ℝ) (i : I) (j : J) :
    M.itemUtility p i j ≤ M.maxUtility p i :=
  Finset.le_sup' (fun k ↦ M.itemUtility p i k) (Finset.mem_univ j)

/-- `maxUtility` is attained by some item `j : J`. -/
theorem exists_itemUtility_eq_maxUtility (p : J → ℝ) (i : I) :
    ∃ j : J, M.itemUtility p i j = M.maxUtility p i := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' ⟨M.dummy, Finset.mem_univ M.dummy⟩
    (fun k ↦ M.itemUtility p i k)
  exact ⟨j, hj.symm⟩

/-- An item `j` is in `F_p(i)` iff `u_{i,j}(p_j) = maxUtility p i`. -/
theorem firstChoice_iff_eq_maxUtility (p : J → ℝ) (i : I) (j : J) :
    M.FirstChoice p i j ↔ M.itemUtility p i j = M.maxUtility p i := by
  constructor
  · intro h
    refine le_antisymm (M.itemUtility_le_maxUtility p i j) ?_
    exact Finset.sup'_le _ _ fun j' _ ↦ h j'
  · intro h j'
    rw [h]
    exact M.itemUtility_le_maxUtility p i j'

/-- When `p dummy = 0`, `maxUtility p i` is nonnegative (in particular finite). -/
theorem zero_le_maxUtility {p : J → ℝ} (hp : p M.dummy = 0) (i : I) :
    ((0 : ℝ) : WithBot ℝ) ≤ M.maxUtility p i := by
  rw [← M.itemUtility_dummy hp i]
  exact M.itemUtility_le_maxUtility p i M.dummy

/-- When `p dummy = 0`, `(maxUtilityReal p i : WithBot ℝ) = maxUtility p i`. -/
theorem coe_maxUtilityReal {p : J → ℝ} (hp : p M.dummy = 0) (i : I) :
    (M.maxUtilityReal p i : WithBot ℝ) = M.maxUtility p i := by
  have hne : M.maxUtility p i ≠ ⊥ := by
    intro hbot
    have h0 := M.zero_le_maxUtility hp i
    rw [hbot] at h0
    exact absurd h0 (by simp)
  cases h : M.maxUtility p i with
  | bot => exact absurd h hne
  | coe r => simp [maxUtilityReal, h]

/-- When `p dummy = 0`, `0 ≤ maxUtilityReal p i`. -/
theorem maxUtilityReal_nonneg {p : J → ℝ} (hp : p M.dummy = 0) (i : I) :
    0 ≤ M.maxUtilityReal p i := by
  have h := M.zero_le_maxUtility hp i
  rw [← M.coe_maxUtilityReal hp i] at h
  exact WithBot.coe_le_coe.mp h

/-- When `p dummy = 0` and `(i, j) ∈ F_p`, `maxUtilityReal p i = v_{i,j} - p j`. -/
theorem FirstChoice.maxUtilityReal_eq {M : Market I J} {p : J → ℝ} (hp : p M.dummy = 0)
    {i : I} {j : J} (h : M.FirstChoice p i j) :
    M.maxUtilityReal p i = M.val i j - p j := by
  have heq := (M.firstChoice_iff_eq_maxUtility p i j).mp h
  rw [M.itemUtility_of_lt (h.lt_maxPrice hp), ← M.coe_maxUtilityReal hp i] at heq
  exact (WithBot.coe_injective heq).symm

/-- When `p dummy = 0` and `p j < m_{i,j}`, `v_{i,j} - p j ≤ maxUtilityReal p i`. -/
theorem val_sub_le_maxUtilityReal {p : J → ℝ} (hp : p M.dummy = 0)
    {i : I} {j : J} (hlt : (p j : WithTop ℝ) < M.maxPrice i j) :
    M.val i j - p j ≤ M.maxUtilityReal p i := by
  have h := M.itemUtility_le_maxUtility p i j
  rw [M.itemUtility_of_lt hlt, ← M.coe_maxUtilityReal hp i] at h
  exact WithBot.coe_le_coe.mp h

/-- When `p dummy = 0`, `p j < m_{i,j}`, and `j ∉ F_p(i)`, `v_{i,j} - p j < maxUtilityReal p i`. -/
theorem val_sub_lt_maxUtilityReal_of_not_firstChoice {p : J → ℝ} (hp : p M.dummy = 0)
    {i : I} {j : J} (hlt : (p j : WithTop ℝ) < M.maxPrice i j)
    (hnot : ¬ M.FirstChoice p i j) :
    M.val i j - p j < M.maxUtilityReal p i := by
  refine lt_of_le_of_ne (M.val_sub_le_maxUtilityReal hp hlt) ?_
  intro heq
  apply hnot
  rw [M.firstChoice_iff_eq_maxUtility, M.itemUtility_of_lt hlt, ← M.coe_maxUtilityReal hp i, heq]

/-- `maxUtility` is antitone in the price vector `p`. -/
theorem maxUtility_anti {p p' : J → ℝ} (hle : ∀ j, p j ≤ p' j) (i : I) :
    M.maxUtility p' i ≤ M.maxUtility p i :=
  Finset.sup'_le _ _ fun j _ ↦
    le_trans (M.itemUtility_anti (hle j)) (M.itemUtility_le_maxUtility p i j)

/-- `maxUtilityReal` is antitone in the price vector `p` (when both fix `p dummy = 0`). -/
theorem maxUtilityReal_anti {p p' : J → ℝ} (hp : p M.dummy = 0) (hp' : p' M.dummy = 0)
    (hle : ∀ j, p j ≤ p' j) (i : I) :
    M.maxUtilityReal p' i ≤ M.maxUtilityReal p i := by
  have h := M.maxUtility_anti hle i
  rw [← M.coe_maxUtilityReal hp i, ← M.coe_maxUtilityReal hp' i] at h
  exact WithBot.coe_le_coe.mp h

/-- The finset `F_p(i)` of first-choice items for bidder `i` (`main.tex:172`). -/
noncomputable def firstChoiceSet (p : J → ℝ) (i : I) : Finset J := by
  classical
  exact Finset.univ.filter fun j ↦ M.FirstChoice p i j

/-- The finset `F̃_p(i)` of feasible first-choice items for bidder `i` (`main.tex:174`). -/
noncomputable def feasibleFirstChoiceSet (p : J → ℝ) (i : I) : Finset J := by
  classical
  exact Finset.univ.filter fun j ↦ M.FeasibleFirstChoice p i j

/-- The finset `F_p(T) = ⋃_{i ∈ T} F_p(i)` (`main.tex:172`). -/
noncomputable def firstChoiceImage (p : J → ℝ) (T : Finset I) : Finset J := by
  classical
  exact Finset.univ.filter fun j ↦ ∃ i ∈ T, M.FirstChoice p i j

/-- The finset `F̃_p(T) = ⋃_{i ∈ T} F̃_p(i)` (`main.tex:174`). -/
noncomputable def feasibleFirstChoiceImage (p : J → ℝ) (T : Finset I) : Finset J := by
  classical
  exact Finset.univ.filter fun j ↦ ∃ i ∈ T, M.FeasibleFirstChoice p i j

/-- Membership in `firstChoiceSet`. -/
theorem mem_firstChoiceSet {p : J → ℝ} {i : I} {j : J} :
    j ∈ M.firstChoiceSet p i ↔ M.FirstChoice p i j := by
  classical
  simp [firstChoiceSet]

/-- Membership in `feasibleFirstChoiceSet`. -/
theorem mem_feasibleFirstChoiceSet {p : J → ℝ} {i : I} {j : J} :
    j ∈ M.feasibleFirstChoiceSet p i ↔ M.FeasibleFirstChoice p i j := by
  classical
  simp [feasibleFirstChoiceSet]

/-- Membership in `firstChoiceImage`. -/
theorem mem_firstChoiceImage {p : J → ℝ} {T : Finset I} {j : J} :
    j ∈ M.firstChoiceImage p T ↔ ∃ i ∈ T, M.FirstChoice p i j := by
  classical
  simp [firstChoiceImage]

/-- Membership in `feasibleFirstChoiceImage`. -/
theorem mem_feasibleFirstChoiceImage {p : J → ℝ} {T : Finset I} {j : J} :
    j ∈ M.feasibleFirstChoiceImage p T ↔ ∃ i ∈ T, M.FeasibleFirstChoice p i j := by
  classical
  simp [feasibleFirstChoiceImage]

/-- `F̃_p(T) ⊆ F_p(T)`. -/
theorem feasibleFirstChoiceImage_subset_firstChoiceImage (p : J → ℝ) (T : Finset I) :
    M.feasibleFirstChoiceImage p T ⊆ M.firstChoiceImage p T := by
  intro j hj
  rw [M.mem_feasibleFirstChoiceImage] at hj
  rw [M.mem_firstChoiceImage]
  obtain ⟨i, hi, hffc⟩ := hj
  exact ⟨i, hi, hffc.1⟩

/-- If `T` is nonempty, then `F_p(T)` is nonempty. -/
theorem firstChoiceImage_nonempty (p : J → ℝ) {T : Finset I} (hT : T.Nonempty) :
    (M.firstChoiceImage p T).Nonempty := by
  obtain ⟨i, hi⟩ := hT
  obtain ⟨j, hj⟩ := M.exists_firstChoice p i
  exact ⟨j, M.mem_firstChoiceImage.mpr ⟨i, hi, hj⟩⟩

end Finite

end Market

/-- An algorithm `alg` mapping markets to `(μ, p)` is *truthful* on a predicate `P` of markets
(`main.tex:124–125`) if no bidder `i` can strictly increase her true utility by misreporting her
own valuations and/or maximum prices while reserve prices and all other bidders' parameters remain
unchanged. -/
def IsTruthfulOn {I J : Type*} (P : Market I J → Prop)
    (alg : Market I J → (I → J) × (J → ℝ)) : Prop :=
  ∀ (i : I) (M M' : Market I J),
    P M → P M' →
    M'.dummy = M.dummy →
    M'.reserve = M.reserve →
    (∀ k, k ≠ i → ∀ j, M'.val k j = M.val k j) →
    (∀ k, k ≠ i → ∀ j, M'.maxPrice k j = M.maxPrice k j) →
    M.itemUtility (alg M').2 i ((alg M').1 i) ≤ M.itemUtility (alg M).2 i ((alg M).1 i)

/-- Unrestricted truthfulness over all markets (`main.tex:124–125`). -/
def IsTruthful {I J : Type*} (alg : Market I J → (I → J) × (J → ℝ)) : Prop :=
  IsTruthfulOn (fun _ ↦ True) alg

/-- Characterization of `IsTruthfulOn`. -/
theorem isTruthfulOn_iff {I J : Type*} {P : Market I J → Prop}
    {alg : Market I J → (I → J) × (J → ℝ)} :
    IsTruthfulOn P alg ↔
      ∀ (i : I) (M M' : Market I J),
        P M → P M' →
        M'.dummy = M.dummy →
        M'.reserve = M.reserve →
        (∀ k, k ≠ i → ∀ j, M'.val k j = M.val k j) →
        (∀ k, k ≠ i → ∀ j, M'.maxPrice k j = M.maxPrice k j) →
        M.itemUtility (alg M').2 i ((alg M').1 i) ≤ M.itemUtility (alg M).2 i ((alg M).1 i) :=
  Iff.rfl

end Papers.arxiv_0912_1934
