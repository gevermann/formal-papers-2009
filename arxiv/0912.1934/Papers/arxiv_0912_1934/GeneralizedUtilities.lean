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

import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Generalized Linear Utilities Reduction

Formalizes Section 8 (`main.tex:546–575`) of Paul Dütting, Monika Henzinger, and Ingmar Weber,
*Sponsored Search, Market Equilibria, and the Hungarian Method* (`arXiv:0912.1934`).

## Main definitions

* `Papers.arxiv_0912_1934.GeneralizedMarket`: sponsored search market with separable
  generalized linear utilities `u_{i,j}(p_j) = v_{i,j} - c_i * c_j * p_j` (`c_i, c_j > 0`).
* `Papers.arxiv_0912_1934.GeneralizedMarket.toLinearMarket`: the Section 8 reduction to
  standard linear utilities (`v = v̂ / c_i`, `r = c_j * r̂`, `m = c_j * m̂`).

## Main results

* `Papers.arxiv_0912_1934.GeneralizedMarket.feasible_iff`, `stable_iff`, `bidderOptimal_iff`:
  **Section 8 Theorem** (`main.tex:557–559`), proving that `(μ̂, p̂)` is feasible / stable /
  bidder optimal for generalized linear utilities iff `(μ̂, (c_j * p̂_j))` is feasible / stable /
  bidder optimal for the reduced linear market.
* `Papers.arxiv_0912_1934.GeneralizedMarket.exists_bidderOptimal`: existence of a
  bidder-optimal matching for every finite generalized linear utility market.
* `Papers.arxiv_0912_1934.generalizedWitnessMarket_nonvacuous`: non-degenerate witness with
  distinct non-unit bidder/item multipliers, positive reserves, and finite maximum prices.
-/

public section

namespace Papers.arxiv_0912_1934

/-- A sponsored search market with separable generalized linear utilities
`u_{i,j}(p_j) = v_{i,j} - c_i * c_j * p_j` for `p_j < m_{i,j}` and `-∞` otherwise
(Section 8 of `arXiv:0912.1934`, `main.tex:546–575`), where `c_i > 0` and `c_j > 0`. -/
@[ext]
structure GeneralizedMarket (I J : Type*) extends Market I J where
  /-- Bidder-dependent positive multiplier `c_i > 0`. -/
  cBidder : I → ℝ
  /-- Item-dependent positive multiplier `c_j > 0`. -/
  cItem : J → ℝ
  /-- Positivity of bidder multipliers (`main.tex:565`). -/
  cBidder_pos : ∀ i, 0 < cBidder i
  /-- Positivity of item multipliers (`main.tex:565`). -/
  cItem_pos : ∀ j, 0 < cItem j

namespace GeneralizedMarket

variable {I J : Type*}

/-- Generalized linear utility `û_{i,j}(p̂_j) = v̂_{i,j} - c_i * c_j * p̂_j` if `p̂_j < m̂_{i,j}`
and `⊥` otherwise (`main.tex:548, 558`). -/
noncomputable def itemUtility (G : GeneralizedMarket I J) (p : J → ℝ) (i : I) (j : J) :
    WithBot ℝ := by
  classical
  exact if (p j : WithTop ℝ) < G.maxPrice i j then
    ↑(G.val i j - G.cBidder i * G.cItem j * p j)
  else ⊥

/-- Bidder `i`'s utility under matching `μ` and prices `p` in a generalized market. -/
noncomputable def bidderUtility (G : GeneralizedMarket I J) (μ : I → J) (p : J → ℝ) (i : I) :
    WithBot ℝ := by
  classical
  exact if μ i = G.dummy then (0 : ℝ) else G.itemUtility p i (μ i)

/-- Feasibility in a generalized linear utility market (`main.tex:564–565`). -/
structure IsFeasible (G : GeneralizedMarket I J) (μ : I → J) (p : J → ℝ) : Prop where
  /-- `μ` is a valid bidder-to-item matching. -/
  isMatching : G.toMarket.IsMatching μ
  /-- Every bidder receives nonnegative utility. -/
  utility_nonneg : ∀ i, ((0 : ℝ) : WithBot ℝ) ≤ G.bidderUtility μ p i
  /-- The dummy item has price `0`. -/
  price_dummy : p G.dummy = 0
  /-- Every item has nonnegative price. -/
  price_nonneg : ∀ j, 0 ≤ p j
  /-- Every matched pair meets its reserve price. -/
  reserve_le : ∀ i, G.reserve i (μ i) ≤ p (μ i)
  /-- Every matched pair stays strictly below its maximum price. -/
  lt_maxPrice : ∀ i, (p (μ i) : WithTop ℝ) < G.maxPrice i (μ i)

/-- Stability in a generalized linear utility market (`main.tex:567–568`). -/
structure IsStable (G : GeneralizedMarket I J) (μ : I → J) (p : J → ℝ) : Prop
    extends G.IsFeasible μ p where
  /-- No bidder prefers another item at the posted prices. -/
  stable : ∀ i j, G.itemUtility p i j ≤ G.bidderUtility μ p i

/-- Bidder optimality in a generalized linear utility market (`main.tex:558, 570–573`). -/
structure IsBidderOptimal (G : GeneralizedMarket I J) (μ : I → J) (p : J → ℝ) : Prop
    extends G.IsStable μ p where
  /-- Every bidder achieves at least the utility of any stable matching. -/
  optimal : ∀ μ' p', G.IsStable μ' p' → ∀ i, G.bidderUtility μ' p' i ≤ G.bidderUtility μ p i

/-- Multiply a `WithTop ℝ` bound by a positive real scalar, preserving `⊤`. -/
def scaleWithTop (c : ℝ) (x : WithTop ℝ) : WithTop ℝ :=
  match x with
  | ⊤ => ⊤
  | (r : ℝ) => ↑(c * r)

/-- Scaled price vector `p_j = c_j * p̂_j` (`main.tex:558`). -/
def scalePrice (cItem : J → ℝ) (p : J → ℝ) : J → ℝ :=
  fun j ↦ cItem j * p j

/-- Unscaled price vector `p̂_j = p_j / c_j`. -/
noncomputable def unscalePrice (cItem : J → ℝ) (p : J → ℝ) : J → ℝ :=
  fun j ↦ p j / cItem j

/-- The Section 8 reduced standard linear market (`main.tex:558`):
`v_{i,j} = v̂_{i,j} / c_i`, `r_{i,j} = c_j * r̂_{i,j}`, `m_{i,j} = c_j * m̂_{i,j}`. -/
noncomputable def toLinearMarket (G : GeneralizedMarket I J) : Market I J where
  dummy := G.dummy
  val i j := G.val i j / G.cBidder i
  reserve i j := G.cItem j * G.reserve i j
  maxPrice i j := scaleWithTop (G.cItem j) (G.maxPrice i j)
  val_dummy i := by rw [G.val_dummy, zero_div]
  reserve_dummy i := by rw [G.reserve_dummy, mul_zero]
  maxPrice_dummy i := by simp [G.maxPrice_dummy, scaleWithTop]

private theorem scale_lt_scaleWithTop_iff {c x : ℝ} (hc : 0 < c) (m : WithTop ℝ) :
    ((c * x : ℝ) : WithTop ℝ) < scaleWithTop c m ↔ (x : WithTop ℝ) < m := by
  cases m with
  | top => simp [scaleWithTop, WithTop.coe_lt_top]
  | coe r =>
    simp only [scaleWithTop, WithTop.coe_lt_coe]
    exact mul_lt_mul_iff_right₀ hc

/-- Scaling preserves `itemUtility` up to the positive bidder factor `c_i` (`main.tex:562`). -/
theorem itemUtility_scale (G : GeneralizedMarket I J) (p : J → ℝ) (i : I) (j : J) :
    G.itemUtility p i j =
      (G.toLinearMarket.itemUtility (scalePrice G.cItem p) i j).map (fun u ↦ G.cBidder i * u) := by
  classical
  have hci : G.cBidder i ≠ 0 := ne_of_gt (G.cBidder_pos i)
  have hlt_iff : (scalePrice G.cItem p j : WithTop ℝ) < G.toLinearMarket.maxPrice i j ↔
      (p j : WithTop ℝ) < G.maxPrice i j :=
    scale_lt_scaleWithTop_iff (G.cItem_pos j) (G.maxPrice i j)
  by_cases h : (p j : WithTop ℝ) < G.maxPrice i j
  · have h' : (scalePrice G.cItem p j : WithTop ℝ) < G.toLinearMarket.maxPrice i j := hlt_iff.mpr h
    rw [G.toLinearMarket.itemUtility_of_lt h']
    simp only [itemUtility, h, ↓reduceIte, toLinearMarket, scalePrice]
    congr 1
    field_simp [hci]
  · have h' : ¬ ((scalePrice G.cItem p j : WithTop ℝ) < G.toLinearMarket.maxPrice i j) :=
      fun h1 ↦ h (hlt_iff.mp h1)
    rw [G.toLinearMarket.itemUtility_of_le (not_lt.mp h')]
    simp [itemUtility, h]

/-- Scaling preserves `bidderUtility` up to the positive bidder factor `c_i` (`main.tex:562`). -/
theorem bidderUtility_scale (G : GeneralizedMarket I J) (μ : I → J) (p : J → ℝ) (i : I) :
    G.bidderUtility μ p i =
      (G.toLinearMarket.bidderUtility μ (scalePrice G.cItem p) i).map
        (fun u ↦ G.cBidder i * u) := by
  classical
  by_cases h : μ i = G.dummy
  · have h' : μ i = G.toLinearMarket.dummy := h
    rw [G.toLinearMarket.bidderUtility_of_eq_dummy h']
    simp only [bidderUtility, h, ↓reduceIte]
    change ((0 : ℝ) : WithBot ℝ) = ((G.cBidder i * 0 : ℝ) : WithBot ℝ)
    rw [mul_zero]
  · have h' : μ i ≠ G.toLinearMarket.dummy := h
    rw [G.toLinearMarket.bidderUtility_of_ne_dummy h']
    simp only [bidderUtility, h, ↓reduceIte]
    exact G.itemUtility_scale p i (μ i)

private theorem withBot_map_mul_le_iff {c : ℝ} (hc : 0 < c) (a b : WithBot ℝ) :
    a.map (fun u ↦ c * u) ≤ b.map (fun u ↦ c * u) ↔ a ≤ b := by
  cases a with
  | bot => simp
  | coe x =>
    cases b with
    | bot => simp
    | coe y =>
      change ((c * x : ℝ) : WithBot ℝ) ≤ ((c * y : ℝ) : WithBot ℝ) ↔
        (x : WithBot ℝ) ≤ (y : WithBot ℝ)
      simp only [WithBot.coe_le_coe]
      exact mul_le_mul_iff_right₀ hc

/-- Feasibility equivalence under Section 8 scaling (`main.tex:564–565`). -/
theorem feasible_iff (G : GeneralizedMarket I J) (μ : I → J) (p : J → ℝ) :
    G.IsFeasible μ p ↔ G.toLinearMarket.IsFeasible μ (scalePrice G.cItem p) := by
  constructor
  · intro hf
    refine ⟨(Market.isMatching_congr_dummy (M₁ := G.toMarket) (M₂ := G.toLinearMarket) rfl).mp
      hf.isMatching, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      have hu := hf.utility_nonneg i
      rw [G.bidderUtility_scale μ p i] at hu
      have h0 : ((0 : ℝ) : WithBot ℝ) = (((0 : ℝ) : WithBot ℝ)).map (fun u ↦ G.cBidder i * u) := by
        change ((0 : ℝ) : WithBot ℝ) = ((G.cBidder i * 0 : ℝ) : WithBot ℝ)
        rw [mul_zero]
      rw [h0] at hu
      exact (withBot_map_mul_le_iff (G.cBidder_pos i) _ _).mp hu
    · simp [scalePrice, toLinearMarket, hf.price_dummy]
    · intro j
      exact mul_nonneg (le_of_lt (G.cItem_pos j)) (hf.price_nonneg j)
    · intro i
      exact mul_le_mul_of_nonneg_left (hf.reserve_le i) (le_of_lt (G.cItem_pos (μ i)))
    · intro i
      exact (scale_lt_scaleWithTop_iff (G.cItem_pos (μ i)) (G.maxPrice i (μ i))).mpr
        (hf.lt_maxPrice i)
  · intro hf
    refine ⟨(Market.isMatching_congr_dummy (M₁ := G.toMarket) (M₂ := G.toLinearMarket) rfl).mpr
      hf.isMatching, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      rw [G.bidderUtility_scale μ p i]
      have h0 : ((0 : ℝ) : WithBot ℝ) = (((0 : ℝ) : WithBot ℝ)).map (fun u ↦ G.cBidder i * u) := by
        change ((0 : ℝ) : WithBot ℝ) = ((G.cBidder i * 0 : ℝ) : WithBot ℝ)
        rw [mul_zero]
      rw [h0]
      exact (withBot_map_mul_le_iff (G.cBidder_pos i) _ _).mpr (hf.utility_nonneg i)
    · have hd := hf.price_dummy
      simp only [scalePrice, toLinearMarket, mul_eq_zero] at hd
      exact hd.resolve_left (ne_of_gt (G.cItem_pos G.dummy))
    · intro j
      exact nonneg_of_mul_nonneg_right (hf.price_nonneg j) (G.cItem_pos j)
    · intro i
      exact (mul_le_mul_iff_right₀ (G.cItem_pos (μ i))).mp (hf.reserve_le i)
    · intro i
      exact (scale_lt_scaleWithTop_iff (G.cItem_pos (μ i)) (G.maxPrice i (μ i))).mp
        (hf.lt_maxPrice i)

/-- Stability equivalence under Section 8 scaling (`main.tex:567–568`). -/
theorem stable_iff (G : GeneralizedMarket I J) (μ : I → J) (p : J → ℝ) :
    G.IsStable μ p ↔ G.toLinearMarket.IsStable μ (scalePrice G.cItem p) := by
  constructor
  · intro hs
    refine ⟨(G.feasible_iff μ p).mp hs.toIsFeasible, fun i j ↦ ?_⟩
    have h := hs.stable i j
    rw [G.itemUtility_scale p i j, G.bidderUtility_scale μ p i] at h
    exact (withBot_map_mul_le_iff (G.cBidder_pos i) _ _).mp h
  · intro hs
    refine ⟨(G.feasible_iff μ p).mpr hs.toIsFeasible, fun i j ↦ ?_⟩
    rw [G.itemUtility_scale p i j, G.bidderUtility_scale μ p i]
    exact (withBot_map_mul_le_iff (G.cBidder_pos i) _ _).mpr (hs.stable i j)

private theorem scalePrice_unscalePrice (G : GeneralizedMarket I J) (p : J → ℝ) :
    scalePrice G.cItem (unscalePrice G.cItem p) = p := by
  ext j
  simp only [scalePrice, unscalePrice]
  exact mul_div_cancel₀ (p j) (ne_of_gt (G.cItem_pos j))

/-- **Section 8 Theorem** (`main.tex:557–559`): `(μ̂, p̂)` is bidder optimal for the generalized
linear utilities `û_{i,j}(p̂_j) = v̂_{i,j} - c_i * c_j * p̂_j` (`c_i, c_j > 0`) if and only if
`(μ̂, (c_j * p̂_j))` is bidder optimal for the reduced linear market
`v_{i,j} = v̂_{i,j} / c_i`, `r_{i,j} = c_j * r̂_{i,j}`, `m_{i,j} = c_j * m̂_{i,j}`. -/
theorem bidderOptimal_iff (G : GeneralizedMarket I J) (μ : I → J) (p : J → ℝ) :
    G.IsBidderOptimal μ p ↔ G.toLinearMarket.IsBidderOptimal μ (scalePrice G.cItem p) := by
  constructor
  · intro hopt
    refine ⟨(G.stable_iff μ p).mp hopt.toIsStable, fun μ' p' hs' i ↦ ?_⟩
    have hs'_gen : G.IsStable μ' (unscalePrice G.cItem p') := by
      rw [G.stable_iff, G.scalePrice_unscalePrice]
      exact hs'
    have h := hopt.optimal μ' (unscalePrice G.cItem p') hs'_gen i
    rw [G.bidderUtility_scale μ' (unscalePrice G.cItem p') i,
      G.scalePrice_unscalePrice, G.bidderUtility_scale μ p i] at h
    exact (withBot_map_mul_le_iff (G.cBidder_pos i) _ _).mp h
  · intro hopt
    refine ⟨(G.stable_iff μ p).mpr hopt.toIsStable, fun μ' p' hs' i ↦ ?_⟩
    have hs'_lin : G.toLinearMarket.IsStable μ' (scalePrice G.cItem p') :=
      (G.stable_iff μ' p').mp hs'
    rw [G.bidderUtility_scale μ' p' i, G.bidderUtility_scale μ p i]
    exact (withBot_map_mul_le_iff (G.cBidder_pos i) _ _).mpr
      (hopt.optimal μ' (scalePrice G.cItem p') hs'_lin i)

/-- Every finite generalized linear utility market admits a bidder-optimal matching (via
`bidderOptimal_iff` and `Market.exists_bidderOptimal`). -/
theorem exists_bidderOptimal [Finite I] [Finite J] (G : GeneralizedMarket I J) :
    ∃ (μ : I → J) (p : J → ℝ), G.IsBidderOptimal μ p := by
  obtain ⟨μ, p, hopt⟩ := G.toLinearMarket.exists_bidderOptimal
  refine ⟨μ, unscalePrice G.cItem p, ?_⟩
  rw [G.bidderOptimal_iff, G.scalePrice_unscalePrice]
  exact hopt

end GeneralizedMarket

/-- Concrete non-degenerate `GeneralizedMarket` on `Fin 2 × Fin 3` with distinct non-unit
multipliers `cBidder = [2, 3]`, `cItem = [1, 2, 5]`, positive reserves, and finite maximum
prices. -/
def generalizedWitnessMarket : GeneralizedMarket (Fin 2) (Fin 3) where
  dummy := 0
  val i j := match i, j with
    | 0, 1 => 20
    | 0, 2 => 30
    | 1, 1 => 24
    | 1, 2 => 45
    | _, _ => 0
  reserve _ j := match j with
    | 0 => 0
    | 1 => 2
    | 2 => 1
  maxPrice i j := match i, j with
    | 0, 1 => (4 : ℝ)
    | 1, 2 => (3 : ℝ)
    | _, _ => ⊤
  val_dummy i := by fin_cases i <;> rfl
  reserve_dummy i := by fin_cases i <;> rfl
  maxPrice_dummy i := by fin_cases i <;> rfl
  cBidder i := match i with | 0 => 2 | 1 => 3
  cItem j := match j with | 0 => 1 | 1 => 2 | 2 => 5
  cBidder_pos i := by fin_cases i <;> norm_num
  cItem_pos j := by fin_cases j <;> norm_num

/-- Joint non-vacuity witness for `GeneralizedMarket` and `GeneralizedMarket.bidderOptimal_iff`:
`generalizedWitnessMarket` has non-unit bidder and item multipliers, positive reserves, finite
maximum prices, and a bidder-optimal matching whose scaled version is bidder optimal for
`toLinearMarket`. -/
theorem generalizedWitnessMarket_nonvacuous :
    generalizedWitnessMarket.cBidder 0 ≠ 1 ∧
    generalizedWitnessMarket.cItem 1 ≠ 1 ∧
    0 < generalizedWitnessMarket.reserve 0 1 ∧
    generalizedWitnessMarket.maxPrice 0 1 < ⊤ ∧
    ∃ (μ : Fin 2 → Fin 3) (p : Fin 3 → ℝ),
      generalizedWitnessMarket.IsBidderOptimal μ p ∧
      generalizedWitnessMarket.toLinearMarket.IsBidderOptimal μ
        (GeneralizedMarket.scalePrice generalizedWitnessMarket.cItem p) := by
  refine ⟨by norm_num [generalizedWitnessMarket], by norm_num [generalizedWitnessMarket],
    by norm_num [generalizedWitnessMarket], WithTop.coe_lt_top _, ?_⟩
  obtain ⟨μ, p, hopt⟩ := generalizedWitnessMarket.exists_bidderOptimal
  exact ⟨μ, p, hopt, (generalizedWitnessMarket.bidderOptimal_iff μ p).mp hopt⟩

end Papers.arxiv_0912_1934
