module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Peleg, Liam Roditty, "Relaxed
   spanners for directed disk graphs", arXiv:0912.2815, https://arxiv.org/abs/0912.2815.
   Original paper copyright (c) 2009 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0912_2815.Defs
public import Papers.arxiv_0912_2815.GeneralSpanner
public import Papers.arxiv_0912_2815.LowerBound
public import Papers.arxiv_0912_2815.RelaxedSpanner

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matching Lower Bound `Ω((n / ε^d) log(1 / ε))` for Relaxed Directed Disk Spanners

This module proves that the `log(1 / ε)` factor in our repaired Theorem 2
(`Papers.arxiv_0912_2815.exists_relaxed_spanner`) and Lemma 4
(`Papers.arxiv_0912_2815.relaxedDiskSpanner_edgeCount_le`) is information-theoretically
unavoidable in general doubling metric spaces, refuting any uniform `O(n / ε^d)` bound
(independent of `ε`) in Lemma 4 (`\label{L-smaller}`, `main.tex:699-701`) and Theorem 2
(`main.tex:879-886`) under all standing hypotheses of the paper.

It also provides explicit non-degenerate intended-domain joint-hypothesis witnesses confirming
non-vacuity of all headline results.

## Main definitions

- `Papers.arxiv_0912_2815.UltrametricLowerBound`: the `(2^{2dK} + 2)`-point ultrametric space
  of exact doubling dimension `d ≥ 1` with `ε = 2^{-K}` (`K ≥ 2`), radius assignment in
  `[1, 2^{2K}]`, and minimum disk-graph edge weight `1`.
- `Papers.arxiv_0912_2815.ultrametricRadius`: the sender/receiver radius assignment.

## Main results

- `Papers.arxiv_0912_2815.ultrametricLowerBound_hasDoublingDimLE`: the space has doubling
  dimension at most `d`.
- `Papers.arxiv_0912_2815.relaxed_spanner_omega_log_inv_eps`: every relaxed `(1 + ε)`-spanner
  `H ≤ I(V, E', r_{1+ε})` of `I(V, E, r)` has at least `(2^{2dK} / (8 ε^d)) * K` directed edges.
- `Papers.arxiv_0912_2815.not_exists_uniform_relaxed_spanner_without_log`: for every `d ≥ 1`,
  there is no constant `C` independent of `ε` guaranteeing a relaxed `(1 + ε)`-spanner of size
  at most `C * n / ε^d` across all doubling-dimension-`d` finite metric spaces.
- `Papers.arxiv_0912_2815.headline_nonvacuity_witness`: explicit non-degenerate witness
  simultaneously inhabiting the hypotheses of Theorem 1, Lemma 1, Lemma 2, Lemma 3, Lemma 4,
  Lemma 5, and Theorem 2.
-/

public section

namespace Papers.arxiv_0912_2815

/-! ### The `2^d`-ary Parity-Block Ultrametric Space -/

/-- A `2^d`-ary parity-block ultrametric space of exact doubling dimension `d ≥ 1` and depth
`2 * K` (`K ≥ 2`), together with an isolated unit-distance pair ensuring minimum edge weight `1`. -/
@[ext]
structure UltrametricLowerBound (d K : ℕ) (hd : 1 ≤ d) (hK : 2 ≤ K) where
  /-- Either a `2K`-chunk leaf in `Fin (2 * K) → Fin (2 ^ d)` or one of the two unit-pair
  vertices `Bool`. -/
  val : (Fin (2 * K) → Fin (2 ^ d)) ⊕ Bool

instance instDecidableEqUltrametricLowerBound {d K : ℕ} {hd : 1 ≤ d} {hK : 2 ≤ K} :
    DecidableEq (UltrametricLowerBound d K hd hK) :=
  fun a b ↦ decidable_of_iff (a.val = b.val) UltrametricLowerBound.ext_iff.symm

/-- Equivalence between `UltrametricLowerBound d K hd hK` and
`(Fin (2 * K) → Fin (2 ^ d)) ⊕ Bool`. -/
def UltrametricLowerBound.equivSum {d K : ℕ} {hd : 1 ≤ d} {hK : 2 ≤ K} :
    UltrametricLowerBound d K hd hK ≃ (Fin (2 * K) → Fin (2 ^ d)) ⊕ Bool where
  toFun u := u.val
  invFun v := ⟨v⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeUltrametricLowerBound {d K : ℕ} {hd : 1 ≤ d} {hK : 2 ≤ K} :
    Fintype (UltrametricLowerBound d K hd hK) :=
  Fintype.ofEquiv _ UltrametricLowerBound.equivSum.symm

/-- Cardinality of `UltrametricLowerBound d K hd hK` is `2 ^ (2 * d * K) + 2`. -/
theorem card_ultrametricLowerBound {d K : ℕ} {hd : 1 ≤ d} {hK : 2 ≤ K} :
    Fintype.card (UltrametricLowerBound d K hd hK) = 2 ^ (2 * d * K) + 2 := by
  rw [Fintype.card_congr UltrametricLowerBound.equivSum, Fintype.card_sum, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_bool, ← pow_mul]
  congr 2
  ring

/-- Highest differing chunk index (plus `1`) between two `2K`-chunk leaves, or `0` if equal. -/
def diffHeight {d K : ℕ} (u v : Fin (2 * K) → Fin (2 ^ d)) : ℕ :=
  if h : (Finset.univ.filter fun m : Fin (2 * K) ↦ u m ≠ v m).Nonempty then
    ((Finset.univ.filter fun m : Fin (2 * K) ↦ u m ≠ v m).max' h : ℕ) + 1
  else 0

private lemma diffHeight_self {d K : ℕ} (u : Fin (2 * K) → Fin (2 ^ d)) :
    diffHeight u u = 0 := by
  simp [diffHeight]

private lemma diffHeight_eq_zero_iff {d K : ℕ} {u v : Fin (2 * K) → Fin (2 ^ d)} :
    diffHeight u v = 0 ↔ u = v := by
  unfold diffHeight
  split_ifs with h
  · constructor
    · intro h0; simp at h0
    · rintro rfl; simp at h
  · constructor
    · intro _
      funext m
      by_contra hne
      exact h ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hne⟩⟩
    · intro _; rfl

private lemma diffHeight_comm {d K : ℕ} (u v : Fin (2 * K) → Fin (2 ^ d)) :
    diffHeight u v = diffHeight v u := by
  have hset : (Finset.univ.filter fun m : Fin (2 * K) ↦ u m ≠ v m) =
      (Finset.univ.filter fun m : Fin (2 * K) ↦ v m ≠ u m) := by
    ext m; simp [ne_comm]
  simp only [diffHeight, hset]

private lemma diffHeight_le {d K : ℕ} (u v : Fin (2 * K) → Fin (2 ^ d)) :
    diffHeight u v ≤ 2 * K := by
  unfold diffHeight
  split_ifs with h
  · exact Nat.succ_le_of_lt ((Finset.univ.filter fun m : Fin (2 * K) ↦ u m ≠ v m).max' h).isLt
  · exact Nat.zero_le _

private lemma diffHeight_le_iff {d K : ℕ} {u v : Fin (2 * K) → Fin (2 ^ d)} {h : ℕ} :
    diffHeight u v ≤ h ↔ ∀ m : Fin (2 * K), h ≤ (m : ℕ) → u m = v m := by
  unfold diffHeight
  split_ifs with hne
  · constructor
    · intro hle m hm
      by_contra hne'
      have hmem : m ∈ Finset.univ.filter fun m : Fin (2 * K) ↦ u m ≠ v m :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ m, hne'⟩
      have hmax := Finset.le_max' _ m hmem
      have : (m : ℕ) ≤ ((Finset.univ.filter fun m : Fin (2 * K) ↦ u m ≠ v m).max' hne : ℕ) :=
        Fin.le_iff_val_le_val.mp hmax
      omega
    · intro hall
      set m₀ := (Finset.univ.filter fun m : Fin (2 * K) ↦ u m ≠ v m).max' hne
      have hm₀ : u m₀ ≠ v m₀ := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
      by_contra hgt
      push Not at hgt
      exact hm₀ (hall m₀ (by omega))
  · constructor
    · intro _ m _
      by_contra hne'
      exact hne ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hne'⟩⟩
    · intro _; exact Nat.zero_le _

private lemma diffHeight_eq_iff {d K : ℕ} {u v : Fin (2 * K) → Fin (2 ^ d)}
    {m₀ : Fin (2 * K)} :
    diffHeight u v = (m₀ : ℕ) + 1 ↔
      u m₀ ≠ v m₀ ∧ ∀ m : Fin (2 * K), (m₀ : ℕ) < (m : ℕ) → u m = v m := by
  constructor
  · intro heq
    have hle : diffHeight u v ≤ (m₀ : ℕ) + 1 := heq.le
    have hgt : ¬ diffHeight u v ≤ (m₀ : ℕ) := by omega
    rw [diffHeight_le_iff] at hle hgt
    push Not at hgt
    obtain ⟨m, hm_ge, hm_ne⟩ := hgt
    have hmeq : m = m₀ := by
      by_contra hneq
      have hlt : (m₀ : ℕ) < (m : ℕ) := by
        have : (m : ℕ) ≠ (m₀ : ℕ) := fun h ↦ hneq (Fin.ext h)
        omega
      exact hm_ne (hle m hlt)
    subst hmeq
    exact ⟨hm_ne, fun m' hm' ↦ hle m' hm'⟩
  · rintro ⟨hne, hall⟩
    have hle : diffHeight u v ≤ (m₀ : ℕ) + 1 := diffHeight_le_iff.mpr fun m hm ↦ hall m hm
    have hgt : ¬ diffHeight u v ≤ (m₀ : ℕ) := by
      rw [diffHeight_le_iff]
      push Not
      exact ⟨m₀, le_rfl, hne⟩
    omega

private lemma diffHeight_ultrametric {d K : ℕ} (u v w : Fin (2 * K) → Fin (2 ^ d)) :
    diffHeight u w ≤ max (diffHeight u v) (diffHeight v w) := by
  rw [diffHeight_le_iff]
  intro m hm
  have huv := diffHeight_le_iff.mp (le_max_left (diffHeight u v) (diffHeight v w)) m hm
  have hvw := diffHeight_le_iff.mp (le_max_right (diffHeight u v) (diffHeight v w)) m hm
  exact huv.trans hvw

/-- Ultrametric distance function on `UltrametricLowerBound d K hd hK`. -/
noncomputable def ultraDist {d K : ℕ} {hd : 1 ≤ d} {hK : 2 ≤ K}
    (x y : UltrametricLowerBound d K hd hK) : ℝ :=
  match x.val, y.val with
  | Sum.inl u, Sum.inl v => if u = v then 0 else (2 : ℝ) ^ diffHeight u v
  | Sum.inr a, Sum.inr b => if a = b then 0 else 1
  | Sum.inl _, Sum.inr _ => (2 : ℝ) ^ (2 * K + 1)
  | Sum.inr _, Sum.inl _ => (2 : ℝ) ^ (2 * K + 1)

private lemma ultraDist_self {d K : ℕ} {hd : 1 ≤ d} {hK : 2 ≤ K}
    (x : UltrametricLowerBound d K hd hK) : ultraDist x x = 0 := by
  rcases x with ⟨u | a⟩ <;> simp [ultraDist]

private lemma ultraDist_comm {d K : ℕ} {hd : 1 ≤ d} {hK : 2 ≤ K}
    (x y : UltrametricLowerBound d K hd hK) : ultraDist x y = ultraDist y x := by
  rcases x with ⟨u | a⟩ <;> rcases y with ⟨v | b⟩
  · simp only [ultraDist, eq_comm, diffHeight_comm]
  · rfl
  · rfl
  · simp only [ultraDist, eq_comm]

private lemma ultraDist_eq_zero {d K : ℕ} {hd : 1 ≤ d} {hK : 2 ≤ K}
    {x y : UltrametricLowerBound d K hd hK} (h : ultraDist x y = 0) : x = y := by
  rcases x with ⟨u | a⟩ <;> rcases y with ⟨v | b⟩
  · simp only [ultraDist] at h
    by_cases huv : u = v
    · exact UltrametricLowerBound.ext (congrArg Sum.inl huv)
    · simp only [huv, ↓reduceIte] at h
      have : (0 : ℝ) < (2 : ℝ) ^ diffHeight u v := by positivity
      linarith
  · simp only [ultraDist] at h
    have : (0 : ℝ) < (2 : ℝ) ^ (2 * K + 1) := by positivity
    linarith
  · simp only [ultraDist] at h
    have : (0 : ℝ) < (2 : ℝ) ^ (2 * K + 1) := by positivity
    linarith
  · simp only [ultraDist] at h
    by_cases hab : a = b
    · exact UltrametricLowerBound.ext (congrArg Sum.inr hab)
    · simp only [hab, ↓reduceIte] at h
      norm_num at h

private lemma ultraDist_ultrametric {d K : ℕ} {hd : 1 ≤ d} {hK : 2 ≤ K}
    (x y z : UltrametricLowerBound d K hd hK) :
    ultraDist x z ≤ max (ultraDist x y) (ultraDist y z) := by
  have hpow_le : ∀ {a b : ℕ}, a ≤ b → (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b :=
    fun h ↦ pow_le_pow_right₀ (by norm_num) h
  rcases x with ⟨u | a⟩ <;> rcases y with ⟨v | b⟩ <;> rcases z with ⟨w | c⟩
  · simp only [ultraDist]
    by_cases huw : u = w
    · simp only [huw, ↓reduceIte]
      exact le_max_of_le_left (by split_ifs <;> positivity)
    · simp only [huw, ↓reduceIte]
      have htri := diffHeight_ultrametric u v w
      rcases le_total (diffHeight u v) (diffHeight v w) with h | h
      · rw [max_eq_right h] at htri
        have hvw : v ≠ w := by
          intro heq
          rw [heq, diffHeight_self] at htri
          exact huw (diffHeight_eq_zero_iff.mp (Nat.eq_zero_of_le_zero htri))
        simp only [hvw, ↓reduceIte]
        exact le_max_of_le_right (hpow_le htri)
      · rw [max_eq_left h] at htri
        have huv : u ≠ v := by
          intro heq
          subst heq
          rw [diffHeight_self] at htri
          exact huw (diffHeight_eq_zero_iff.mp (Nat.eq_zero_of_le_zero htri))
        simp only [huv, ↓reduceIte]
        exact le_max_of_le_left (hpow_le htri)
  · simp only [ultraDist]; exact le_max_right _ _
  · simp only [ultraDist]
    split_ifs
    · exact le_max_of_le_left (by positivity)
    · exact le_max_of_le_left (hpow_le ((diffHeight_le u w).trans (Nat.le_succ _)))
  · simp only [ultraDist]; exact le_max_left _ _
  · simp only [ultraDist]; exact le_max_left _ _
  · simp only [ultraDist]
    split_ifs
    · exact le_max_of_le_left (by positivity)
    · exact le_max_of_le_left (one_le_pow₀ (by norm_num))
  · simp only [ultraDist]; exact le_max_right _ _
  · simp only [ultraDist]
    by_cases hac : a = c
    · simp only [hac, ↓reduceIte]
      exact le_max_of_le_left (by split_ifs <;> norm_num)
    · simp only [hac, ↓reduceIte]
      by_cases hab : a = b
      · subst hab; simp [hac]
      · simp only [hab, ↓reduceIte]; exact le_max_left _ _

private lemma ultraDist_nonneg {d K : ℕ} {hd : 1 ≤ d} {hK : 2 ≤ K}
    (x y : UltrametricLowerBound d K hd hK) : 0 ≤ ultraDist x y := by
  rcases x with ⟨u | a⟩ <;> rcases y with ⟨v | b⟩ <;> simp only [ultraDist]
  · split_ifs <;> positivity
  · positivity
  · positivity
  · split_ifs <;> norm_num

/-- `MetricSpace` structure on `UltrametricLowerBound d K hd hK`. -/
noncomputable instance instMetricSpaceUltrametricLowerBound {d K : ℕ} {hd : 1 ≤ d} {hK : 2 ≤ K} :
    MetricSpace (UltrametricLowerBound d K hd hK) where
  dist := ultraDist
  dist_self x := by exact ultraDist_self x
  dist_comm x y := by exact ultraDist_comm x y
  dist_triangle x y z := by
    have h1 := ultraDist_ultrametric x y z
    have h2 := ultraDist_nonneg x y
    have h3 := ultraDist_nonneg y z
    exact h1.trans (max_le (by linarith) (by linarith))
  eq_of_dist_eq_zero h := by exact ultraDist_eq_zero h
  edist x y := ENNReal.ofReal (ultraDist x y)
  edist_dist _ _ := by rfl

/-- `UltrametricLowerBound d K hd hK` has doubling dimension at most `d`. -/
theorem ultrametricLowerBound_hasDoublingDimLE {d K : ℕ} {hd : 1 ≤ d} {hK : 2 ≤ K} :
    HasDoublingDimLE (UltrametricLowerBound d K hd hK) (d : ℝ) := by
  classical
  rw [hasDoublingDimLE_iff]
  intro center r hr
  have h2d_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (d : ℝ) := by
    rw [Real.rpow_natCast]
    have : 2 ≤ 2 ^ d := by
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    exact_mod_cast this
  have h1_le_2d : (1 : ℝ) ≤ (2 : ℝ) ^ (d : ℝ) := by linarith
  by_cases hbig : (2 : ℝ) ^ (2 * K + 1) ≤ r
  · -- `r ≥ 2^(2K+1)`: `r / 2 ≥ 2^(2K)`, so two balls (one in `V₀`, one in `Bool`) cover `univ`!
    let c₁ : UltrametricLowerBound d K hd hK := ⟨Sum.inl (fun _ ↦ ⟨0, by positivity⟩)⟩
    let c₂ : UltrametricLowerBound d K hd hK := ⟨Sum.inr false⟩
    refine ⟨{c₁, c₂}, ?_, ?_⟩
    · have hcard : ({c₁, c₂} : Finset _).card ≤ 2 :=
        (Finset.card_insert_le _ _).trans (by simp)
      exact (Nat.cast_le.mpr hcard).trans h2d_ge2
    · intro z _
      rw [Set.mem_iUnion₂]
      rcases z with ⟨u | a⟩
      · refine ⟨c₁, Finset.mem_insert_self _ _, ?_⟩
        rw [Metric.mem_closedBall]
        change ultraDist ⟨Sum.inl u⟩ c₁ ≤ r / 2
        simp only [ultraDist, c₁]
        split_ifs
        · linarith
        · have h1 : (2 : ℝ) ^ diffHeight u (fun _ ↦ ⟨0, by positivity⟩) ≤ (2 : ℝ) ^ (2 * K) :=
            pow_le_pow_right₀ (by norm_num) (diffHeight_le _ _)
          have h2 : (2 : ℝ) ^ (2 * K + 1) = 2 * (2 : ℝ) ^ (2 * K) := by rw [pow_succ]; ring
          linarith
      · refine ⟨c₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
        rw [Metric.mem_closedBall]
        change ultraDist ⟨Sum.inr a⟩ c₂ ≤ r / 2
        simp only [ultraDist, c₂]
        split_ifs
        · linarith
        · have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ (2 * K + 1) := by
            have : (1 : ℕ) ≤ 2 * K + 1 := by omega
            have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) this
            simpa using this
          linarith
  · push Not at hbig
    rcases center with ⟨u₀ | a₀⟩
    · -- `center = inl u₀` and `r < 2^(2K+1)`: ball stays inside `V₀`.
      by_cases hlt2 : r < 2
      · -- Only `inl u₀` is in the ball.
        refine ⟨{⟨Sum.inl u₀⟩}, by simpa using h1_le_2d, ?_⟩
        intro z hz
        rw [Metric.mem_closedBall] at hz
        have hzeq : z = ⟨Sum.inl u₀⟩ := by
          rcases z with ⟨u | a⟩
          · change ultraDist ⟨Sum.inl u⟩ ⟨Sum.inl u₀⟩ ≤ r at hz
            simp only [ultraDist] at hz
            by_cases hu : u = u₀
            · exact UltrametricLowerBound.ext (congrArg Sum.inl hu)
            · simp only [hu, ↓reduceIte] at hz
              have hpos : 1 ≤ diffHeight u u₀ := by
                by_contra h0
                exact hu (diffHeight_eq_zero_iff.mp (by omega))
              have hge2 : (2 : ℝ) ≤ (2 : ℝ) ^ diffHeight u u₀ := by
                have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hpos
                simpa using this
              linarith
          · change (2 : ℝ) ^ (2 * K + 1) ≤ r at hz
            linarith
        subst hzeq
        rw [Set.mem_iUnion₂]
        exact ⟨⟨Sum.inl u₀⟩, Finset.mem_singleton_self _, Metric.mem_closedBall_self (by linarith)⟩
      · push Not at hlt2
        -- Let `h ∈ {1, ..., 2 * K}` be maximal with `2 ^ h ≤ r`.
        have hex : ∃ m : ℕ, 1 ≤ m ∧ m ≤ 2 * K ∧ (2 : ℝ) ^ m ≤ r :=
          ⟨1, le_rfl, by omega, by simpa using hlt2⟩
        let S := (Finset.Icc 1 (2 * K)).filter fun m ↦ (2 : ℝ) ^ m ≤ r
        have hSne : S.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩,
          by simpa using hlt2⟩⟩
        let h := S.max' hSne
        have hh_mem := Finset.mem_filter.mp (Finset.max'_mem S hSne)
        have hh_ge1 : 1 ≤ h := (Finset.mem_Icc.mp hh_mem.1).1
        have hh_le2K : h ≤ 2 * K := (Finset.mem_Icc.mp hh_mem.1).2
        have hh_pow : (2 : ℝ) ^ h ≤ r := hh_mem.2
        have hh_lt : r < (2 : ℝ) ^ (h + 1) := by
          by_cases htop : h = 2 * K
          · rwa [htop]
          · by_contra hge
            push Not at hge
            have hmem' : h + 1 ∈ S := Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hge⟩
            have := Finset.le_max' S (h + 1) hmem'
            omega
        -- Cover by `2^d` centers obtained by varying chunk `h - 1` of `u₀`.
        let idx : Fin (2 * K) := ⟨h - 1, by omega⟩
        let mkCenter : Fin (2 ^ d) → UltrametricLowerBound d K hd hK := fun c ↦
          ⟨Sum.inl (Function.update u₀ idx c)⟩
        refine ⟨Finset.univ.image mkCenter, ?_, ?_⟩
        · have hcard : (Finset.univ.image mkCenter).card ≤ 2 ^ d :=
            Finset.card_image_le.trans (by simp)
          rw [Real.rpow_natCast]
          exact_mod_cast hcard
        · intro z hz
          rw [Metric.mem_closedBall] at hz
          rcases z with ⟨u | a⟩
          · change ultraDist ⟨Sum.inl u⟩ ⟨Sum.inl u₀⟩ ≤ r at hz
            have hdiff_le : diffHeight u u₀ ≤ h := by
              by_cases hu : u = u₀
              · rw [hu, diffHeight_self]; omega
              · simp only [ultraDist, hu, ↓reduceIte] at hz
                by_contra hgt
                push Not at hgt
                have hge : (2 : ℝ) ^ (h + 1) ≤ (2 : ℝ) ^ diffHeight u u₀ :=
                  pow_le_pow_right₀ (by norm_num) hgt
                linarith
            let c := u idx
            rw [Set.mem_iUnion₂]
            refine ⟨mkCenter c, Finset.mem_image_of_mem _ (Finset.mem_univ c), ?_⟩
            rw [Metric.mem_closedBall]
            change ultraDist ⟨Sum.inl u⟩ (mkCenter c) ≤ r / 2
            simp only [ultraDist, mkCenter]
            split_ifs
            · linarith
            · have hdiff' : diffHeight u (Function.update u₀ idx c) ≤ h - 1 := by
                rw [diffHeight_le_iff]
                intro m hm
                by_cases hmeq : m = idx
                · subst hmeq; simp [c]
                · rw [Function.update_of_ne hmeq]
                  have hm_ge : h ≤ (m : ℕ) := by
                    have : (m : ℕ) ≠ h - 1 := fun heq ↦ hmeq (Fin.ext heq)
                    omega
                  exact diffHeight_le_iff.mp hdiff_le m hm_ge
              have h1 : (2 : ℝ) ^ diffHeight u (Function.update u₀ idx c) ≤ (2 : ℝ) ^ (h - 1) :=
                pow_le_pow_right₀ (by norm_num) hdiff'
              have h2 : (2 : ℝ) ^ h = 2 * (2 : ℝ) ^ (h - 1) := by
                conv_lhs => rw [← Nat.sub_add_cancel hh_ge1, pow_succ, mul_comm]
              linarith
          · change (2 : ℝ) ^ (2 * K + 1) ≤ r at hz
            linarith
    · -- `center = inr a₀` and `r < 2^(2K+1)`: ball stays inside `{inr false, inr true}`.
      refine ⟨{⟨Sum.inr false⟩, ⟨Sum.inr true⟩}, ?_, ?_⟩
      · have hcard : ({⟨Sum.inr false⟩, ⟨Sum.inr true⟩} :
            Finset (UltrametricLowerBound d K hd hK)).card ≤ 2 :=
          (Finset.card_insert_le _ _).trans (by simp)
        exact (Nat.cast_le.mpr hcard).trans h2d_ge2
      · intro z hz
        rw [Metric.mem_closedBall] at hz
        rcases z with ⟨u | a⟩
        · change (2 : ℝ) ^ (2 * K + 1) ≤ r at hz
          linarith
        · rw [Set.mem_iUnion₂]
          cases a
          · exact ⟨⟨Sum.inr false⟩, Finset.mem_insert_self _ _,
              Metric.mem_closedBall_self (by linarith)⟩
          · exact ⟨⟨Sum.inr true⟩, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
              Metric.mem_closedBall_self (by linarith)⟩

/-! ### Parity-Block Radius Assignment and Lower Bound Proof -/

/-- Sender predicate on `2K`-chunk leaves: parity of the sum of the top `K` chunks. -/
def isSenderLeaf {d K : ℕ} (u : Fin (2 * K) → Fin (2 ^ d)) : Prop :=
  (∑ m : Fin K, (u ⟨K + (m : ℕ), by omega⟩ : ℕ)) % 2 = 1

instance instDecidablePredIsSenderLeaf {d K : ℕ} :
    DecidablePred (isSenderLeaf (d := d) (K := K)) :=
  fun u ↦ inferInstanceAs (Decidable ((∑ m : Fin K, (u ⟨K + (m : ℕ), by omega⟩ : ℕ)) % 2 = 1))

/-- Radius assignment on `UltrametricLowerBound`: senders have radius `2 ^ (2 * K)`, receivers
and the isolated unit-pair vertices have radius `1`. -/
noncomputable def ultrametricRadius {d K : ℕ} {hd : 1 ≤ d} {hK : 2 ≤ K}
    (x : UltrametricLowerBound d K hd hK) : ℝ :=
  match x.val with
  | Sum.inl u => if isSenderLeaf u then (2 : ℝ) ^ (2 * K) else 1
  | Sum.inr _ => 1

/-- Every vertex has radius in `[1, 2 ^ (2 * K)]`. -/
theorem ultrametricRadius_mem_Icc {d K : ℕ} {hd : 1 ≤ d} {hK : 2 ≤ K}
    (x : UltrametricLowerBound d K hd hK) :
    1 ≤ ultrametricRadius x ∧ ultrametricRadius x ≤ (2 : ℝ) ^ (2 * K) := by
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * K) := one_le_pow₀ (by norm_num)
  rcases x with ⟨u | a⟩
  · simp only [ultrametricRadius]
    split_ifs
    · exact ⟨hpow, le_rfl⟩
    · exact ⟨le_rfl, hpow⟩
  · exact ⟨le_rfl, hpow⟩

/-- Every edge of `diskGraph ultrametricRadius` has weight at least `1` (and `(inr false, inr true)`
attains weight `1`). -/
theorem ultrametric_min_edge_ge_one {d K : ℕ} {hd : 1 ≤ d} {hK : 2 ≤ K}
    (x y : UltrametricLowerBound d K hd hK) (h : (diskGraph ultrametricRadius).Adj x y) :
    1 ≤ dist x y := by
  have hne : x ≠ y := (diskGraph_adj.mp h).1
  rcases x with ⟨u | a⟩ <;> rcases y with ⟨v | b⟩
  · have huv : u ≠ v := fun heq ↦ hne (UltrametricLowerBound.ext (congrArg Sum.inl heq))
    change ultraDist ⟨Sum.inl u⟩ ⟨Sum.inl v⟩ ≥ 1
    simp only [ultraDist, huv, ↓reduceIte]
    exact one_le_pow₀ (by norm_num)
  · change (2 : ℝ) ^ (2 * K + 1) ≥ 1
    exact one_le_pow₀ (by norm_num)
  · change (2 : ℝ) ^ (2 * K + 1) ≥ 1
    exact one_le_pow₀ (by norm_num)
  · have hab : a ≠ b := fun heq ↦ hne (UltrametricLowerBound.ext (congrArg Sum.inr heq))
    change ultraDist ⟨Sum.inr a⟩ ⟨Sum.inr b⟩ ≥ 1
    simp only [ultraDist, hab, ↓reduceIte]
    exact le_rfl

/-- Flip the least significant bit of a chunk in `Fin (2 ^ d)` (valid for `d ≥ 1`). -/
private def flipChunk {d : ℕ} (hd : 1 ≤ d) (c : Fin (2 ^ d)) : Fin (2 ^ d) :=
  if h : c.val % 2 = 0 then ⟨c.val + 1, by
    rcases dvd_pow_self 2 (by omega : d ≠ 0) with ⟨k, hk⟩
    have hc := c.isLt
    omega⟩
  else ⟨c.val - 1, by omega⟩

private lemma flipChunk_involutive {d : ℕ} (hd : 1 ≤ d) (c : Fin (2 ^ d)) :
    flipChunk hd (flipChunk hd c) = c := by
  unfold flipChunk
  by_cases h : c.val % 2 = 0
  · have h1 : (c.val + 1) % 2 ≠ 0 := by omega
    simp only [h, ↓reduceDIte, h1]
    exact Fin.ext rfl
  · have h1 : (c.val - 1) % 2 = 0 := by omega
    simp only [h, ↓reduceDIte, h1]
    exact Fin.ext (by dsimp; omega)

private lemma flipChunk_parity {d : ℕ} (hd : 1 ≤ d) (c : Fin (2 ^ d)) :
    (flipChunk hd c).val % 2 = 1 - c.val % 2 := by
  unfold flipChunk
  split_ifs with h <;> dsimp <;> omega

private lemma flipChunk_ne {d : ℕ} (hd : 1 ≤ d) (c : Fin (2 ^ d)) :
    flipChunk hd c ≠ c := by
  intro heq
  have hp := flipChunk_parity hd c
  rw [heq] at hp
  omega

/-- Half of `Fin (2 ^ d)` have parity `p` (`p ∈ {0, 1}`). -/
private lemma card_chunks_with_parity {d : ℕ} (hd : 1 ≤ d) (p : ℕ) (hp : p < 2) :
    ((Finset.univ : Finset (Fin (2 ^ d))).filter fun c ↦ c.val % 2 = p).card = 2 ^ (d - 1) := by
  let S₀ := (Finset.univ : Finset (Fin (2 ^ d))).filter fun c ↦ c.val % 2 = 0
  let S₁ := (Finset.univ : Finset (Fin (2 ^ d))).filter fun c ↦ c.val % 2 = 1
  have hbij : S₀.card = S₁.card := by
    refine Finset.card_bij (fun c _ ↦ flipChunk hd c) ?_ ?_ ?_
    · intro c hc
      rw [Finset.mem_filter] at hc ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [flipChunk_parity hd c, hc.2]
    · intro a _ b _ heq
      have := congrArg (flipChunk hd) heq
      rwa [flipChunk_involutive, flipChunk_involutive] at this
    · intro c hc
      rw [Finset.mem_filter] at hc
      refine ⟨flipChunk hd c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        flipChunk_involutive hd c⟩
      rw [flipChunk_parity hd c, hc.2]
  have hunion : S₀ ∪ S₁ = Finset.univ := by
    ext c
    simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have hdisj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_filter]
    intro c _ h0 h1; omega
  have htot : S₀.card + S₁.card = 2 ^ d := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ, mul_comm]
  interval_cases p
  · change S₀.card = 2 ^ (d - 1); omega
  · change S₁.card = 2 ^ (d - 1); omega

/-- Exactly half of `Fin (2 * K) → Fin (2 ^ d)` are receiver leaves (`¬ isSenderLeaf`). -/
private lemma card_receiverLeaves {d K : ℕ} (hd : 1 ≤ d) (hK : 2 ≤ K) :
    ((Finset.univ : Finset (Fin (2 * K) → Fin (2 ^ d))).filter fun u ↦ ¬ isSenderLeaf u).card =
      2 ^ (2 * d * K - 1) := by
  let R := (Finset.univ : Finset (Fin (2 * K) → Fin (2 ^ d))).filter fun u ↦ ¬ isSenderLeaf u
  let S := (Finset.univ : Finset (Fin (2 * K) → Fin (2 ^ d))).filter fun u ↦ isSenderLeaf u
  let idxK : Fin (2 * K) := ⟨K, by omega⟩
  let flipLeaf : (Fin (2 * K) → Fin (2 ^ d)) → (Fin (2 * K) → Fin (2 ^ d)) :=
    fun u ↦ Function.update u idxK (flipChunk hd (u idxK))
  have hflip_inv : ∀ u, flipLeaf (flipLeaf u) = u := by
    intro u
    funext m
    dsimp [flipLeaf]
    by_cases hm : m = idxK
    · subst hm; simp [flipChunk_involutive]
    · simp [hm]
  have hflip_parity : ∀ u, isSenderLeaf (flipLeaf u) ↔ ¬ isSenderLeaf u := by
    intro u
    unfold isSenderLeaf
    have h0mem : (⟨0, by omega⟩ : Fin K) ∈ (Finset.univ : Finset (Fin K)) := Finset.mem_univ _
    have hsum : ∑ m : Fin K, ((flipLeaf u) ⟨K + (m : ℕ), by omega⟩ : ℕ) =
        (flipChunk hd (u idxK)).val +
          ∑ m ∈ (Finset.univ : Finset (Fin K)).erase ⟨0, by omega⟩,
            (u ⟨K + (m : ℕ), by omega⟩ : ℕ) := by
      rw [← Finset.add_sum_erase _ _ h0mem]
      congr 1
      · have heq : (⟨K + (⟨0, by omega⟩ : Fin K).val, by omega⟩ : Fin (2 * K)) = idxK := by
          apply Fin.ext; simp [idxK]
        rw [heq]; simp [flipLeaf]
      · refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hne : (⟨K + (m : ℕ), by omega⟩ : Fin (2 * K)) ≠ idxK := by
          intro h
          have hm0 : (m : ℕ) = 0 := by
            have := congrArg Fin.val h; dsimp [idxK] at this; omega
          exact (Finset.mem_erase.mp hm).1 (Fin.ext hm0)
        simp [flipLeaf, hne]
    have hsum_u : ∑ m : Fin K, (u ⟨K + (m : ℕ), by omega⟩ : ℕ) =
        (u idxK).val +
          ∑ m ∈ (Finset.univ : Finset (Fin K)).erase ⟨0, by omega⟩,
            (u ⟨K + (m : ℕ), by omega⟩ : ℕ) := by
      rw [← Finset.add_sum_erase _ _ h0mem]
      rfl
    rw [hsum, hsum_u]
    have hp := flipChunk_parity hd (u idxK)
    omega
  have hbij : R.card = S.card := by
    refine Finset.card_bij (fun u _ ↦ flipLeaf u) ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_filter] at hu ⊢
      exact ⟨Finset.mem_univ _, (hflip_parity u).mpr hu.2⟩
    · intro a _ b _ heq
      have := congrArg flipLeaf heq
      rwa [hflip_inv, hflip_inv] at this
    · intro u hu
      rw [Finset.mem_filter] at hu
      refine ⟨flipLeaf u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hflip_inv u⟩
      intro hcontra
      exact ((hflip_parity u).mp hcontra) hu.2
  have hunion : R ∪ S = Finset.univ := by
    ext u
    simp only [R, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact em' _
  have hdisj : Disjoint R S := by
    rw [Finset.disjoint_filter]
    intro u _ h1 h2; exact h1 h2
  have htot : R.card + S.card = 2 ^ (2 * d * K) := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, ← pow_mul]
    congr 1; ring
  have hpow : 2 ^ (2 * d * K) = 2 * 2 ^ (2 * d * K - 1) := by
    have hpos : 1 ≤ 2 * d * K := by nlinarith
    conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ, mul_comm]
  change R.card = 2 ^ (2 * d * K - 1)
  omega

/-- **Matching lower bound (`Ω((n / ε^d) log(1 / ε))`)**: for every `d ≥ 1` and `K ≥ 2` with
`ε = (2 : ℝ) ^ (-(K : ℤ))`, ANY relaxed `(1 + ε)`-spanner `H ≤ I(V, E', r_{1+ε})` of
`I(V, E, r)` on `UltrametricLowerBound d K hd hK` has at least `(2^{2dK} / (8 ε^d)) * K` edges. -/
theorem relaxed_spanner_omega_log_inv_eps {d K : ℕ} (hd : 1 ≤ d) (hK : 2 ≤ K)
    {H : Digraph (UltrametricLowerBound d K hd hK)}
    (hspan : IsRelaxedSpanner ultrametricRadius (1 / (2 : ℝ) ^ K) (1 + 1 / (2 : ℝ) ^ K) H) :
    ((2 : ℝ) ^ (2 * d * K) / (8 * (1 / (2 : ℝ) ^ K) ^ d)) * (K : ℝ) ≤
      (digraphEdgeCount H : ℝ) := by
  classical
  let ε : ℝ := 1 / (2 : ℝ) ^ K
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 4 := by
    dsimp [ε]
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ K := by
      calc
        (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hK
    exact (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
  -- Key step 1: in `I'`, no receiver leaf (nor any `inr` vertex) can have an edge to a receiver
  -- leaf `q`; hence the last vertex `z` before `q` on any `H`-walk to `q` MUST be a sender leaf!
  have hlast_sender : ∀ {u q : Fin (2 * K) → Fin (2 ^ d)} (hq : ¬ isSenderLeaf q)
      {v : UltrametricLowerBound d K hd hK},
      H.Adj v ⟨Sum.inl q⟩ → ∃ z : Fin (2 * K) → Fin (2 ^ d),
        v = ⟨Sum.inl z⟩ ∧ isSenderLeaf z ∧ z ≠ q := by
    intro u q hq v hvq
    have hadj' := diskGraph_adj.mp (hspan.le hvq)
    rcases v with ⟨z | a⟩
    · refine ⟨z, rfl, ?_, fun heq ↦ hadj'.1 (UltrametricLowerBound.ext (congrArg Sum.inl heq))⟩
      by_contra hnotS
      have hrz : relaxedRadius ε ultrametricRadius
          (⟨Sum.inl z⟩ : UltrametricLowerBound d K hd hK) = 1 + ε := by
        rw [relaxedRadius_apply]
        simp [ultrametricRadius, hnotS]
      have hzne : z ≠ q := fun heq ↦ hadj'.1 (UltrametricLowerBound.ext (congrArg Sum.inl heq))
      have hdist : dist (⟨Sum.inl z⟩ : UltrametricLowerBound d K hd hK) ⟨Sum.inl q⟩ =
          (2 : ℝ) ^ diffHeight z q := by
        change ultraDist ⟨Sum.inl z⟩ ⟨Sum.inl q⟩ = _
        simp only [ultraDist, hzne, ↓reduceIte]
      have hpos : 1 ≤ diffHeight z q := by
        by_contra h0
        exact hzne (diffHeight_eq_zero_iff.mp (by omega))
      have hge2 : (2 : ℝ) ≤ (2 : ℝ) ^ diffHeight z q := by
        have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hpos
        simpa using this
      have hle := hadj'.2
      rw [hdist, hrz] at hle
      linarith
    · exfalso
      have hra : relaxedRadius ε ultrametricRadius
          (⟨Sum.inr a⟩ : UltrametricLowerBound d K hd hK) = 1 + ε := by
        rw [relaxedRadius_apply]
        simp [ultrametricRadius]
      have hdist : dist (⟨Sum.inr a⟩ : UltrametricLowerBound d K hd hK) ⟨Sum.inl q⟩ =
          (2 : ℝ) ^ (2 * K + 1) := rfl
      have hle := hadj'.2
      rw [hdist, hra] at hle
      have hge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (2 * K + 1) := by
        have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ 2 * K + 1 by omega)
        simpa using this
      linarith
  -- Helper: extract the last edge `(v, q)` of a non-empty walk `w : DigraphWalk H x q`,
  -- satisfying `dist x v + dist v q ≤ w.weight`.
  have hextract_last : ∀ {x y : UltrametricLowerBound d K hd hK} (w : DigraphWalk H x y),
      x ≠ y → ∃ v : UltrametricLowerBound d K hd hK,
        H.Adj v y ∧ dist x v + dist v y ≤ w.weight := by
    intro x y w
    induction w with
    | nil => intro hne; exact absurd rfl hne
    | cons hstep rest ih =>
      rename_i a b c
      intro _
      by_cases hbc : b = c
      · subst hbc
        refine ⟨a, hstep, ?_⟩
        rw [DigraphWalk.weight_cons, dist_self, zero_add]
        linarith [DigraphWalk.weight_nonneg rest]
      · obtain ⟨v, hv_adj, hv_wt⟩ := ih hbc
        refine ⟨v, hv_adj, ?_⟩
        rw [DigraphWalk.weight_cons]
        have htri : dist a v ≤ dist a b + dist b v := dist_triangle a b v
        linarith
  -- Key step 2: for any receiver leaf `q`, any `j : Fin K`, and any sender leaf `x` at height
  -- `K + j + 1` from `q`, there exists an incoming `H`-edge `(z, q)` from a sender leaf `z`
  -- agreeing with `x` on all chunks strictly above `j` (i.e., `diffHeight x z ≤ j + 1`)!
  have hmust_hit : ∀ (q : Fin (2 * K) → Fin (2 ^ d)) (_hq : ¬ isSenderLeaf q) (j : Fin K)
      (x : Fin (2 * K) → Fin (2 ^ d)) (_hx : isSenderLeaf x)
      (_hdiff : diffHeight x q = K + (j : ℕ) + 1),
      ∃ z : Fin (2 * K) → Fin (2 ^ d),
        H.Adj ⟨Sum.inl z⟩ ⟨Sum.inl q⟩ ∧
        diffHeight z q = K + (j : ℕ) + 1 ∧
        diffHeight x z ≤ (j : ℕ) + 1 := by
    intro q hq j x hx hdiff
    have hxq_ne : x ≠ q := by
      intro heq; rw [heq, diffHeight_self] at hdiff; omega
    have hxq_dist : dist (⟨Sum.inl x⟩ : UltrametricLowerBound d K hd hK) ⟨Sum.inl q⟩ =
        (2 : ℝ) ^ (K + (j : ℕ) + 1) := by
      change ultraDist ⟨Sum.inl x⟩ ⟨Sum.inl q⟩ = _
      simp only [ultraDist, hxq_ne, ↓reduceIte, hdiff]
    have hxq_adj : (diskGraph ultrametricRadius).Adj
        (⟨Sum.inl x⟩ : UltrametricLowerBound d K hd hK) ⟨Sum.inl q⟩ := by
      rw [diskGraph_adj]
      refine ⟨fun h ↦ hxq_ne (Sum.inl.inj (congrArg UltrametricLowerBound.val h)), ?_⟩
      rw [hxq_dist]
      simp only [ultrametricRadius, hx, ↓reduceIte]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    -- Extract a walk `w` in `H` from `x` to `q` of weight `< (1 + 3/2 * ε) * 2^(K + j + 1)`
    -- (using `digraphDist H x q ≤ (1 + ε) * 2^(K + j + 1)`).
    have hdist_le : digraphDist H ⟨Sum.inl x⟩ ⟨Sum.inl q⟩ ≤
        ENNReal.ofReal ((1 + ε) * (2 : ℝ) ^ (K + (j : ℕ) + 1)) := by
      have h1 := hspan.dist_le ⟨Sum.inl x⟩ ⟨Sum.inl q⟩
      have h2 := digraphDist_le_of_adj hxq_adj
      rw [hxq_dist] at h2
      have h3 : ENNReal.ofReal (1 + ε) * digraphDist (diskGraph ultrametricRadius)
          ⟨Sum.inl x⟩ ⟨Sum.inl q⟩ ≤
          ENNReal.ofReal (1 + ε) * ENNReal.ofReal ((2 : ℝ) ^ (K + (j : ℕ) + 1)) :=
        mul_le_mul_right h2 _
      rw [← ENNReal.ofReal_mul (by positivity)] at h3
      exact h1.trans h3
    have hlt_top : digraphDist H ⟨Sum.inl x⟩ ⟨Sum.inl q⟩ <
        ENNReal.ofReal ((1 + 3 / 2 * ε) * (2 : ℝ) ^ (K + (j : ℕ) + 1)) := by
      refine hdist_le.trans_lt (ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr ?_)
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (K + (j : ℕ) + 1) := by positivity
      nlinarith
    -- Since `digraphDist` is `⨅ w, ENNReal.ofReal w.weight`, pick a walk `w` below the bound.
    have hex_w : ∃ w : DigraphWalk H ⟨Sum.inl x⟩ ⟨Sum.inl q⟩,
        w.weight < (1 + 3 / 2 * ε) * (2 : ℝ) ^ (K + (j : ℕ) + 1) := by
      by_contra hno
      push Not at hno
      have hge : ENNReal.ofReal ((1 + 3 / 2 * ε) * (2 : ℝ) ^ (K + (j : ℕ) + 1)) ≤
          digraphDist H ⟨Sum.inl x⟩ ⟨Sum.inl q⟩ :=
        le_digraphDist fun w ↦ ENNReal.ofReal_le_ofReal (hno w)
      exact not_lt_of_ge hge hlt_top
    obtain ⟨w, hw⟩ := hex_w
    obtain ⟨v, hvq, hvw⟩ := hextract_last w
      (fun h ↦ hxq_ne (Sum.inl.inj (congrArg UltrametricLowerBound.val h)))
    obtain ⟨z, rfl, hzS, hzq_ne⟩ := hlast_sender (u := x) hq hvq
    -- Since `z` is a sender and `q` is a receiver, `z` and `q` differ in top `K` chunks, so
    -- `K + 1 ≤ diffHeight z q`.
    have hzq_geK : K + 1 ≤ diffHeight z q := by
      by_contra hlt
      push Not at hlt
      have heq_hi : ∀ m : Fin K, z ⟨K + (m : ℕ), by omega⟩ = q ⟨K + (m : ℕ), by omega⟩ :=
        fun m ↦ diffHeight_le_iff.mp (by omega : diffHeight z q ≤ K) ⟨K + (m : ℕ), by omega⟩
          (by dsimp; omega)
      have hsame : isSenderLeaf z ↔ isSenderLeaf q := by
        unfold isSenderLeaf
        have : ∑ m : Fin K, (z ⟨K + (m : ℕ), by omega⟩ : ℕ) =
            ∑ m : Fin K, (q ⟨K + (m : ℕ), by omega⟩ : ℕ) :=
          Finset.sum_congr rfl fun m _ ↦ congrArg Fin.val (heq_hi m)
        rw [this]
      exact hq (hsame.mp hzS)
    have hzq_dist : dist (⟨Sum.inl z⟩ : UltrametricLowerBound d K hd hK) ⟨Sum.inl q⟩ =
        (2 : ℝ) ^ diffHeight z q := by
      change ultraDist ⟨Sum.inl z⟩ ⟨Sum.inl q⟩ = _
      simp only [ultraDist, hzq_ne, ↓reduceIte]
    -- Show `diffHeight z q = K + j + 1`.
    have hzq_eq : diffHeight z q = K + (j : ℕ) + 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · -- `K + 1 ≤ diffHeight z q < K + j + 1`: then `diffHeight x z = K + j + 1`.
        have hxz_eq : diffHeight x z = K + (j : ℕ) + 1 := by
          have h1 : diffHeight x z ≤ K + (j : ℕ) + 1 :=
            (diffHeight_ultrametric x q z).trans
              (max_le hdiff.le (by rw [diffHeight_comm]; omega))
          have h2 : K + (j : ℕ) + 1 ≤ diffHeight x z := by
            have := diffHeight_ultrametric x z q
            rw [hdiff] at this
            omega
          omega
        have hxz_ne : x ≠ z := by intro heq; rw [heq, diffHeight_self] at hxz_eq; omega
        have hxz_dist : dist (⟨Sum.inl x⟩ : UltrametricLowerBound d K hd hK) ⟨Sum.inl z⟩ =
            (2 : ℝ) ^ (K + (j : ℕ) + 1) := by
          change ultraDist ⟨Sum.inl x⟩ ⟨Sum.inl z⟩ = _
          simp only [ultraDist, hxz_ne, ↓reduceIte, hxz_eq]
        have hzq_ge : (2 : ℝ) ^ (K + 1) ≤ (2 : ℝ) ^ diffHeight z q :=
          pow_le_pow_right₀ (by norm_num) hzq_geK
        have h2e : 2 * ε * (2 : ℝ) ^ (K + (j : ℕ) + 1) ≤ (2 : ℝ) ^ (K + 1) := by
          have hmul : 2 * ε * (2 : ℝ) ^ (K + (j : ℕ) + 1) = (2 : ℝ) ^ ((j : ℕ) + 2) := by
            dsimp [ε]
            rw [show K + (j : ℕ) + 1 = K + ((j : ℕ) + 1) by omega, pow_add, pow_succ]
            have h2K : (2 : ℝ) ^ K ≠ 0 := by positivity
            field_simp
            ring
          rw [hmul]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (K + (j : ℕ) + 1) := by positivity
        have hεP : 0 < ε * (2 : ℝ) ^ (K + (j : ℕ) + 1) := mul_pos hε_pos hpos
        rw [hxz_dist, hzq_dist] at hvw
        linarith
      · -- `diffHeight z q > K + j + 1`: single edge `z → q` already exceeds weight bound!
        have hge : 2 * (2 : ℝ) ^ (K + (j : ℕ) + 1) ≤ (2 : ℝ) ^ diffHeight z q := by
          rw [← pow_succ']
          exact pow_le_pow_right₀ (by norm_num) hgt
        have hnn : 0 ≤ dist (⟨Sum.inl x⟩ : UltrametricLowerBound d K hd hK) ⟨Sum.inl z⟩ :=
          dist_nonneg
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (K + (j : ℕ) + 1) := by positivity
        have hεP : ε * (2 : ℝ) ^ (K + (j : ℕ) + 1) ≤ (1 / 4) * (2 : ℝ) ^ (K + (j : ℕ) + 1) :=
          mul_le_mul_of_nonneg_right hε_le hpos.le
        rw [hzq_dist] at hvw
        linarith
    -- Finally show `diffHeight x z ≤ j + 1`.
    refine ⟨z, hvq, hzq_eq, ?_⟩
    by_contra hgt
    push Not at hgt
    have hxz_ne : x ≠ z := by intro heq; rw [heq, diffHeight_self] at hgt; omega
    have hxz_dist : dist (⟨Sum.inl x⟩ : UltrametricLowerBound d K hd hK) ⟨Sum.inl z⟩ =
        (2 : ℝ) ^ diffHeight x z := by
      change ultraDist ⟨Sum.inl x⟩ ⟨Sum.inl z⟩ = _
      simp only [ultraDist, hxz_ne, ↓reduceIte]
    have hxz_ge : (2 : ℝ) ^ ((j : ℕ) + 2) ≤ (2 : ℝ) ^ diffHeight x z :=
      pow_le_pow_right₀ (by norm_num) hgt
    have h2e_eq : 2 * ε * (2 : ℝ) ^ (K + (j : ℕ) + 1) = (2 : ℝ) ^ ((j : ℕ) + 2) := by
      dsimp [ε]
      rw [show K + (j : ℕ) + 1 = K + ((j : ℕ) + 1) by omega, pow_add, pow_succ]
      have h2K : (2 : ℝ) ^ K ≠ 0 := by positivity
      field_simp
      ring
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (K + (j : ℕ) + 1) := by positivity
    have hεP : 0 < ε * (2 : ℝ) ^ (K + (j : ℕ) + 1) := mul_pos hε_pos hpos
    rw [hxz_dist, hzq_dist, hzq_eq] at hvw
    linarith
  -- Key step 3: for each receiver leaf `q` and each `j : Fin K`, count at least `2 ^ (d * K - 2)`
  -- distinct incoming `H`-edges `(z, q)` with `diffHeight z q = K + j + 1`!
  have hinDeg_level : ∀ (q : Fin (2 * K) → Fin (2 ^ d)), ¬ isSenderLeaf q → ∀ j : Fin K,
      2 ^ (d * K - 2) ≤
        ((Finset.univ : Finset (Fin (2 * K) → Fin (2 ^ d))).filter fun z ↦
          H.Adj ⟨Sum.inl z⟩ ⟨Sum.inl q⟩ ∧ diffHeight z q = K + (j : ℕ) + 1).card := by
    intro q hq j
    -- Represent a height-`(j + 1)` sub-subtree by its top chunks `(j + 1 .. 2K - 1)` via
    -- `proj z m := if j.val + 1 ≤ m.val then z m else 0`.
    let Z_j := (Finset.univ : Finset (Fin (2 * K) → Fin (2 ^ d))).filter fun z ↦
      H.Adj ⟨Sum.inl z⟩ ⟨Sum.inl q⟩ ∧ diffHeight z q = K + (j : ℕ) + 1
    let proj : (Fin (2 * K) → Fin (2 ^ d)) → (Fin (2 * K) → Fin (2 ^ d)) := fun u m ↦
      if (j : ℕ) + 1 ≤ (m : ℕ) then u m else ⟨0, by positivity⟩
    -- Build an explicit set `P_j` of sender sub-subtree signatures of size `≥ 2 ^ (d * K - 2)`.
    let P_j := (Finset.univ : Finset (Fin (2 * K) → Fin (2 ^ d))).filter fun u ↦
      (∀ m : Fin (2 * K), (m : ℕ) < (j : ℕ) + 1 → u m = ⟨0, by positivity⟩) ∧
      isSenderLeaf u ∧ diffHeight u q = K + (j : ℕ) + 1
    -- Every `u ∈ P_j` is hit by `proj z` for some `z ∈ Z_j`, hence `P_j.card ≤ Z_j.card`!
    have hP_le_Z : P_j.card ≤ Z_j.card := by
      have hsub : P_j ⊆ Z_j.image proj := by
        intro u hu
        obtain ⟨_, hzero, huS, hudiff⟩ := Finset.mem_filter.mp hu
        obtain ⟨z, hz_adj, hz_diff, hxz⟩ := hmust_hit q hq j u huS hudiff
        refine Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz_adj, hz_diff⟩,
          ?_⟩
        funext m
        dsimp [proj]
        split_ifs with hm
        · exact (diffHeight_le_iff.mp hxz m hm).symm
        · exact (hzero m (by omega)).symm
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    -- Now prove `2 ^ (d * K - 2) ≤ P_j.card` by injecting an explicit product of size
    -- `2 ^ (d * K - 2)` (or `2 ^ (d * K - 1)` when `j = 0`) into `P_j`!
    have hP_ge : 2 ^ (d * K - 2) ≤ P_j.card := by
      by_cases hj0 : (j : ℕ) = 0
      · -- `j = 0`: chunk `K` picks any of `2^(d-1)` opposite-parity chunks;
        -- chunks `1..K-1` are free.
        let C_opp := (Finset.univ : Finset (Fin (2 ^ d))).filter fun c ↦
          c.val % 2 = 1 - (q ⟨K, by omega⟩).val % 2
        let Free := Finset.univ (α := Fin (K - 1) → Fin (2 ^ d))
        let build : Fin (2 ^ d) × (Fin (K - 1) → Fin (2 ^ d)) → (Fin (2 * K) → Fin (2 ^ d)) :=
          fun ⟨cK, fr⟩ m ↦
            if hm0 : (m : ℕ) = 0 then ⟨0, by positivity⟩
            else if hmK : (m : ℕ) < K then fr ⟨(m : ℕ) - 1, by omega⟩
            else if hmEq : (m : ℕ) = K then cK
            else q m
        have hmaps : ∀ p ∈ C_opp ×ˢ Free, build p ∈ P_j := by
          rintro ⟨cK, fr⟩ hp
          have hcK := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
          dsimp only at hcK
          have hcK_ne : cK ≠ q ⟨K, by omega⟩ := fun heq ↦ by rw [heq] at hcK; omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
          · intro m hm
            have hm0 : (m : ℕ) = 0 := by omega
            simp [build, hm0]
          · -- Parity flips at chunk `K`, stays identical at chunks `K + 1 .. 2K - 1`.
            unfold isSenderLeaf at hq ⊢
            have h0mem : (⟨0, by omega⟩ : Fin K) ∈ (Finset.univ : Finset (Fin K)) :=
              Finset.mem_univ _
            have hsum_b : ∑ m : Fin K, ((build (cK, fr)) ⟨K + (m : ℕ), by omega⟩ : ℕ) =
                cK.val + ∑ m ∈ (Finset.univ : Finset (Fin K)).erase ⟨0, by omega⟩,
                  (q ⟨K + (m : ℕ), by omega⟩ : ℕ) := by
              rw [← Finset.add_sum_erase _ _ h0mem]
              congr 1
              · simp [build, show K ≠ 0 by omega]
              · refine Finset.sum_congr rfl fun m hm ↦ ?_
                have hmpos : 0 < (m : ℕ) := by
                  by_contra h0
                  exact (Finset.mem_erase.mp hm).1 (Fin.ext (show (m : ℕ) = 0 by omega))
                simp [build, show (m : ℕ) ≠ 0 by omega]
            have hsum_q : ∑ m : Fin K, (q ⟨K + (m : ℕ), by omega⟩ : ℕ) =
                (q ⟨K, by omega⟩).val + ∑ m ∈ (Finset.univ : Finset (Fin K)).erase ⟨0, by omega⟩,
                  (q ⟨K + (m : ℕ), by omega⟩ : ℕ) := by
              rw [← Finset.add_sum_erase _ _ h0mem]
              rfl
            rw [hsum_b]
            rw [hsum_q] at hq
            omega
          · rw [hj0, add_zero]
            exact (diffHeight_eq_iff (m₀ := ⟨K, by omega⟩)).mpr
              ⟨by simp [build, show K ≠ 0 by omega, hcK_ne], fun m hm ↦ by
                have hmK : K < (m : ℕ) := hm
                simp [build, show (m : ℕ) ≠ 0 by omega, show ¬ (m : ℕ) < K by omega,
                  show (m : ℕ) ≠ K by omega]⟩
        have hinj : Set.InjOn build ↑(C_opp ×ˢ Free) := by
          rintro ⟨c₁, fr₁⟩ _ ⟨c₂, fr₂⟩ _ heq
          have hc : c₁ = c₂ := by
            have := congrFun heq ⟨K, by omega⟩
            simpa [build, show K ≠ 0 by omega] using this
          have hfr : fr₁ = fr₂ := by
            funext t
            have := congrFun heq ⟨(t : ℕ) + 1, by omega⟩
            simpa [build, show (t : ℕ) + 1 < K by omega] using this
          exact Prod.ext hc hfr
        have hcard_prod : (C_opp ×ˢ Free).card = 2 ^ (d * K - 1) := by
          rw [Finset.card_product, card_chunks_with_parity hd _ (by omega), Finset.card_univ,
            Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, ← pow_add]
          congr 1
          have h1 : d * (K - 1) + d = d * K := by
            rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
          omega
        have hpow_le : 2 ^ (d * K - 2) ≤ 2 ^ (d * K - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        exact hpow_le.trans (hcard_prod ▸ Finset.card_le_card_of_injOn build hmaps hinj)
      · -- `1 ≤ j < K`: fix chunk `K + j` to opposite parity from `q (K + j)`,
        -- choose the `K - 2` intermediate chunks in `Ico (j + 1) (K + j) \ {K}` freely,
        -- and pick chunk `K` from the `2^(d-1)` chunks that make the total top-`K` sum odd!
        let C_top := (Finset.univ : Finset (Fin (2 ^ d))).filter fun c ↦
          c.val % 2 = 1 - (q ⟨K + (j : ℕ), by omega⟩).val % 2
        let Free := Finset.univ (α := Fin (K - 2) → Fin (2 ^ d))
        let EvenChunks := (Finset.univ : Finset (Fin (2 ^ d))).filter fun c ↦ c.val % 2 = 0
        -- Map index `t : Fin (K - 2)` bijectively to the `K - 2` free slots:
        -- `t < K - 1 - j` → `j + 1 + t` (in `j + 1 .. K - 1`);
        -- `t ≥ K - 1 - j` → `K + 1 + (t - (K - 1 - j))` (in `K + 1 .. K + j - 1`).
        let slotOf : Fin (2 * K) → Option (Fin (K - 2)) := fun m ↦
          if h1 : (j : ℕ) + 1 ≤ (m : ℕ) ∧ (m : ℕ) < K then
            some ⟨(m : ℕ) - ((j : ℕ) + 1), by omega⟩
          else if h2 : K + 1 ≤ (m : ℕ) ∧ (m : ℕ) < K + (j : ℕ) then
            some ⟨(K - 1 - (j : ℕ)) + ((m : ℕ) - (K + 1)), by omega⟩
          else none
        let baseLeaf : Fin (2 ^ d) → (Fin (K - 2) → Fin (2 ^ d)) → Fin (2 * K) → Fin (2 ^ d) :=
          fun cTop fr m ↦
            if (m : ℕ) < (j : ℕ) + 1 then ⟨0, by positivity⟩
            else if (m : ℕ) = K then ⟨0, by positivity⟩
            else if (m : ℕ) = K + (j : ℕ) then cTop
            else match slotOf m with
              | some t => fr t
              | none => q m
        -- Adjust chunk `K` by `cEven` or `flipChunk hd cEven` so the top-`K` sum is odd!
        let build : Fin (2 ^ d) × (Fin (K - 2) → Fin (2 ^ d)) × Fin (2 ^ d) →
            (Fin (2 * K) → Fin (2 ^ d)) :=
          fun ⟨cTop, fr, cEven⟩ m ↦
            if (m : ℕ) = K then
              if (∑ i : Fin K, (baseLeaf cTop fr ⟨K + (i : ℕ), by omega⟩ : ℕ)) % 2 = 1
              then cEven else flipChunk hd cEven
            else baseLeaf cTop fr m
        have hmaps : ∀ p ∈ C_top ×ˢ (Free ×ˢ EvenChunks), build p ∈ P_j := by
          rintro ⟨cTop, fr, cEven⟩ hp
          have hp1 := Finset.mem_product.mp hp
          have hcTop := (Finset.mem_filter.mp hp1.1).2
          have hcEven := (Finset.mem_filter.mp (Finset.mem_product.mp hp1.2).2).2
          dsimp only at hcTop hcEven
          have hcTop_ne : cTop ≠ q ⟨K + (j : ℕ), by omega⟩ := fun heq ↦ by rw [heq] at hcTop; omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
          · intro m hm
            have hmK : (m : ℕ) ≠ K := by omega
            simp [build, baseLeaf, hmK, show (m : ℕ) ≤ (j : ℕ) by omega]
          · unfold isSenderLeaf
            have h0mem : (⟨0, by omega⟩ : Fin K) ∈ (Finset.univ : Finset (Fin K)) :=
              Finset.mem_univ _
            let cK := if (∑ i : Fin K, (baseLeaf cTop fr ⟨K + (i : ℕ), by omega⟩ : ℕ)) % 2 = 1
              then cEven else flipChunk hd cEven
            have hsum_base : ∑ i : Fin K, (baseLeaf cTop fr ⟨K + (i : ℕ), by omega⟩ : ℕ) =
                ∑ i ∈ (Finset.univ : Finset (Fin K)).erase ⟨0, by omega⟩,
                  (baseLeaf cTop fr ⟨K + (i : ℕ), by omega⟩ : ℕ) := by
              rw [← Finset.add_sum_erase _ _ h0mem]
              have hzero : (baseLeaf cTop fr ⟨K + 0, by omega⟩ : ℕ) = 0 := by
                simp [baseLeaf, show ¬ K ≤ (j : ℕ) by omega]
              rw [hzero, zero_add]
            have hsum_build : ∑ i : Fin K, ((build (cTop, fr, cEven)) ⟨K + (i : ℕ), by omega⟩ : ℕ) =
                cK.val + ∑ i ∈ (Finset.univ : Finset (Fin K)).erase ⟨0, by omega⟩,
                  (baseLeaf cTop fr ⟨K + (i : ℕ), by omega⟩ : ℕ) := by
              rw [← Finset.add_sum_erase _ _ h0mem]
              congr 1
              · simp [build, cK]
              · refine Finset.sum_congr rfl fun i hi ↦ ?_
                have hipos : 0 < (i : ℕ) := by
                  by_contra h0
                  exact (Finset.mem_erase.mp hi).1 (Fin.ext (show (i : ℕ) = 0 by omega))
                simp [build, show (i : ℕ) ≠ 0 by omega]
            rw [hsum_build, ← hsum_base]
            dsimp [cK]
            split_ifs with hodd
            · omega
            · have hp := flipChunk_parity hd cEven
              rw [hcEven] at hp
              omega
          · refine (diffHeight_eq_iff (m₀ := ⟨K + (j : ℕ), by omega⟩)).mpr ⟨?_, ?_⟩
            · simp [build, baseLeaf, show (j : ℕ) ≠ 0 by omega, show K ≠ 0 by omega, hcTop_ne]
            · intro m hm
              have hmKj : K + (j : ℕ) < (m : ℕ) := hm
              have hneK : (m : ℕ) ≠ K := by omega
              have hneKj : (m : ℕ) ≠ K + (j : ℕ) := by omega
              have hnotle : ¬ (m : ℕ) ≤ (j : ℕ) := by omega
              have hslot : slotOf m = none := by
                dsimp [slotOf]
                split_ifs <;> first | rfl | omega
              simp [build, baseLeaf, hneK, hneKj, hnotle, hslot]
        have hinj : Set.InjOn build ↑(C_top ×ˢ (Free ×ˢ EvenChunks)) := by
          rintro ⟨cTop₁, fr₁, cEven₁⟩ h₁ ⟨cTop₂, fr₂, cEven₂⟩ h₂ heq
          have hcE₁ := (Finset.mem_filter.mp (Finset.mem_product.mp
            (Finset.mem_product.mp h₁).2).2).2
          have hcE₂ := (Finset.mem_filter.mp (Finset.mem_product.mp
            (Finset.mem_product.mp h₂).2).2).2
          have hcTop : cTop₁ = cTop₂ := by
            have := congrFun heq ⟨K + (j : ℕ), by omega⟩
            simpa [build, baseLeaf, show (j : ℕ) ≠ 0 by omega, show K ≠ 0 by omega] using this
          have hfr : fr₁ = fr₂ := by
            funext t
            by_cases ht : (t : ℕ) < K - 1 - (j : ℕ)
            · have hm := congrFun heq ⟨(j : ℕ) + 1 + (t : ℕ), by omega⟩
              have hslot : slotOf ⟨(j : ℕ) + 1 + (t : ℕ), by omega⟩ = some t := by
                dsimp [slotOf]
                split_ifs <;> first | (congr 1; exact Fin.ext (by dsimp; omega)) | omega
              simpa [build, baseLeaf, show (j : ℕ) + 1 + (t : ℕ) ≠ K by omega,
                show ¬ (j : ℕ) + 1 + (t : ℕ) ≤ (j : ℕ) by omega,
                show (j : ℕ) + 1 + (t : ℕ) ≠ K + (j : ℕ) by omega, hslot] using hm
            · have hm := congrFun heq ⟨K + 1 + ((t : ℕ) - (K - 1 - (j : ℕ))), by omega⟩
              have hslot : slotOf ⟨K + 1 + ((t : ℕ) - (K - 1 - (j : ℕ))), by omega⟩ = some t := by
                dsimp [slotOf]
                split_ifs <;> first | (congr 1; exact Fin.ext (by dsimp; omega)) | omega
              simpa [build, baseLeaf,
                show K + 1 + ((t : ℕ) - (K - 1 - (j : ℕ))) ≠ K by omega,
                show ¬ K + 1 + ((t : ℕ) - (K - 1 - (j : ℕ))) ≤ (j : ℕ) by omega,
                show K + 1 + ((t : ℕ) - (K - 1 - (j : ℕ))) ≠ K + (j : ℕ) by omega, hslot] using hm
          subst hcTop; subst hfr
          have hcK := congrFun heq ⟨K, by omega⟩
          simp only [build, ↓reduceIte] at hcK
          have hcEven : cEven₁ = cEven₂ := by
            split_ifs at hcK
            · exact hcK
            · have := congrArg (flipChunk hd) hcK
              rwa [flipChunk_involutive, flipChunk_involutive] at this
          exact Prod.ext rfl (Prod.ext rfl hcEven)
        have hcard_prod : (C_top ×ˢ (Free ×ˢ EvenChunks)).card = 2 ^ (d * K - 2) := by
          rw [Finset.card_product, Finset.card_product,
            card_chunks_with_parity hd _ (by omega), card_chunks_with_parity hd 0 (by norm_num),
            Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul,
            ← pow_add, ← pow_add]
          congr 1
          have h1 : d * (K - 2) + 2 * d = d * K := by
            calc
              d * (K - 2) + 2 * d = d * ((K - 2) + 2) := by ring
              _ = d * K := by rw [Nat.sub_add_cancel hK]
          omega
        exact hcard_prod ▸ Finset.card_le_card_of_injOn build hmaps hinj
    exact hP_ge.trans hP_le_Z
  -- Key step 4: sum over all `K` levels `j` and all `2 ^ (2 * d * K - 1)` receiver leaves `q`!
  let R := (Finset.univ : Finset (Fin (2 * K) → Fin (2 ^ d))).filter fun q ↦ ¬ isSenderLeaf q
  let Z : (Fin (2 * K) → Fin (2 ^ d)) → Fin K → Finset (Fin (2 * K) → Fin (2 ^ d)) := fun q j ↦
    (Finset.univ : Finset (Fin (2 * K) → Fin (2 ^ d))).filter fun z ↦
      H.Adj ⟨Sum.inl z⟩ ⟨Sum.inl q⟩ ∧ diffHeight z q = K + (j : ℕ) + 1
  -- Embed `(q, j, z)` injectively into `digraphEdgeFinset H` via `(⟨inl z⟩, ⟨inl q⟩)`.
  let triples := R.sigma fun q ↦ (Finset.univ : Finset (Fin K)).sigma fun j ↦ Z q j
  have htriples_le : triples.card ≤ digraphEdgeCount H := by
    rw [digraphEdgeCount_eq_card]
    refine Finset.card_le_card_of_injOn
      (fun t ↦ (⟨Sum.inl t.2.2⟩, ⟨Sum.inl t.1⟩)) ?_ ?_
    · rintro ⟨q, j, z⟩ ht
      have hz := Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp ht).2).2
      rw [Finset.mem_coe, mem_digraphEdgeFinset]
      exact hz.2.1
    · rintro ⟨q₁, j₁, z₁⟩ h₁ ⟨q₂, j₂, z₂⟩ h₂ heq
      have hq : q₁ = q₂ := Sum.inl.inj (congrArg UltrametricLowerBound.val (congrArg Prod.snd heq))
      have hz : z₁ = z₂ := Sum.inl.inj (congrArg UltrametricLowerBound.val (congrArg Prod.fst heq))
      subst hq; subst hz
      have hd₁ := (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp h₁).2).2).2.2
      have hd₂ := (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp h₂).2).2).2.2
      dsimp only at hd₁ hd₂
      have hj : j₁ = j₂ := Fin.ext (by omega)
      subst hj
      rfl
  have htriples_ge : 2 ^ (2 * d * K - 1) * (K * 2 ^ (d * K - 2)) ≤ triples.card := by
    have hcard_eq : triples.card = ∑ q ∈ R, ∑ j : Fin K, (Z q j).card := by
      simp [triples, Finset.card_sigma]
    rw [hcard_eq]
    have hinner : ∀ q ∈ R, K * 2 ^ (d * K - 2) ≤ ∑ j : Fin K, (Z q j).card := by
      intro q hq
      have hq_not := (Finset.mem_filter.mp hq).2
      calc
        K * 2 ^ (d * K - 2) = ∑ _j : Fin K, 2 ^ (d * K - 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ ∑ j : Fin K, (Z q j).card := Finset.sum_le_sum fun j _ ↦ hinDeg_level q hq_not j
    calc
      2 ^ (2 * d * K - 1) * (K * 2 ^ (d * K - 2))
          = R.card * (K * 2 ^ (d * K - 2)) := by rw [card_receiverLeaves hd hK]
      _ = ∑ _q ∈ R, (K * 2 ^ (d * K - 2)) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ q ∈ R, ∑ j : Fin K, (Z q j).card := Finset.sum_le_sum hinner
  have hnat_le : 2 ^ (2 * d * K - 1) * (K * 2 ^ (d * K - 2)) ≤ digraphEdgeCount H :=
    htriples_ge.trans htriples_le
  have hreal_le : ((2 ^ (2 * d * K - 1) * (K * 2 ^ (d * K - 2)) : ℕ) : ℝ) ≤
      (digraphEdgeCount H : ℝ) := by exact_mod_cast hnat_le
  have hlhs_eq : ((2 ^ (2 * d * K - 1) * (K * 2 ^ (d * K - 2)) : ℕ) : ℝ) =
      ((2 : ℝ) ^ (2 * d * K) / (8 * (1 / (2 : ℝ) ^ K) ^ d)) * (K : ℝ) := by
    push_cast
    have hdK2 : 2 ≤ d * K := by nlinarith
    have h2dK1 : 1 ≤ 2 * d * K := by nlinarith
    have hpow1 : (2 : ℝ) ^ (2 * d * K) = 2 * (2 : ℝ) ^ (2 * d * K - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel h2dK1, pow_succ, mul_comm]
    have hpow2 : (2 : ℝ) ^ (d * K) = 4 * (2 : ℝ) ^ (d * K - 2) := by
      have : d * K = (d * K - 2) + 2 := by omega
      conv_lhs => rw [this, pow_add]
      ring
    have hpow3 : (1 / (2 : ℝ) ^ K) ^ d = 1 / (2 : ℝ) ^ (d * K) := by
      rw [div_pow, one_pow, ← pow_mul, mul_comm K d]
    rw [hpow3, hpow1, hpow2]
    have hne : (2 : ℝ) ^ (d * K - 2) ≠ 0 := by positivity
    field_simp
    ring
  linarith

/-- **Disproof of uniform `O(n / ε^d)` in Lemma 4 and Theorem 2
(`main.tex:879-886`)**: for every integer doubling dimension `d ≥ 1`, there is no constant `C`
independent of `ε` such that every finite metric space `(V, δ)` of doubling dimension at most `d`
with radii `r(v) ∈ [1, M]` and minimum disk-graph edge weight `≥ 1` admits a relaxed
`(1 + ε)`-spanner of size at most `C * n / ε^d`. -/
theorem not_exists_uniform_relaxed_spanner_without_log {d : ℕ} (hd : 1 ≤ d) :
    ¬ ∃ C : ℝ, ∀ (V : Type) [MetricSpace V] [Fintype V] (r : V → ℝ) (ε : ℝ),
      HasDoublingDimLE V (d : ℝ) →
      0 < ε → ε ≤ 1 / 2 →
      (∀ v : V, 1 ≤ r v) →
      (∀ u v : V, (diskGraph r).Adj u v → 1 ≤ dist u v) →
      ∃ H : Digraph V,
        IsRelaxedSpanner r ε (1 + ε) H ∧
        (digraphEdgeCount H : ℝ) ≤ C * (Fintype.card V : ℝ) / ε ^ d := by
  rintro ⟨C, hC⟩
  -- Pick `K : ℕ` large enough that `K ≥ 2` and `16 * max C 0 < K`.
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (16 * max C 0)
  let K : ℕ := max 2 K₀
  have hK : 2 ≤ K := le_max_left _ _
  have hK_gt : 16 * max C 0 < (K : ℝ) := hK₀.trans_le (by exact_mod_cast le_max_right 2 K₀)
  let ε : ℝ := 1 / (2 : ℝ) ^ K
  have hε₀ : 0 < ε := by positivity
  have hε₁ : ε ≤ 1 / 2 := by
    dsimp [ε]
    have : (2 : ℝ) ≤ (2 : ℝ) ^ K := by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ K)
      simpa using this
    exact (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
  obtain ⟨H, hspan, hcard_up⟩ := hC (UltrametricLowerBound d K hd hK) ultrametricRadius ε
    ultrametricLowerBound_hasDoublingDimLE hε₀ hε₁
    (fun v ↦ (ultrametricRadius_mem_Icc v).1)
    (fun u v huv ↦ ultrametric_min_edge_ge_one u v huv)
  have hcard_lo := relaxed_spanner_omega_log_inv_eps hd hK hspan
  rw [card_ultrametricLowerBound] at hcard_up
  have h2dK_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (2 * d * K) := by
    have : 1 ≤ 2 * d * K := by nlinarith
    have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) this
    simpa using this
  have hcard_cast : ((2 ^ (2 * d * K) + 2 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ (2 * d * K) := by
    push_cast; linarith
  have hεd_pos : 0 < ε ^ d := pow_pos hε₀ d
  have h2dK_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * d * K) := by positivity
  have hC_le : C ≤ max C 0 := le_max_left _ _
  have hup2 : (digraphEdgeCount H : ℝ) ≤
      max C 0 * (2 * (2 : ℝ) ^ (2 * d * K)) / ε ^ d := by
    have h1 : C * ((2 ^ (2 * d * K) + 2 : ℕ) : ℝ) ≤
        max C 0 * (2 * (2 : ℝ) ^ (2 * d * K)) := by
      have hnn : 0 ≤ ((2 ^ (2 * d * K) + 2 : ℕ) : ℝ) := by positivity
      calc
        C * ((2 ^ (2 * d * K) + 2 : ℕ) : ℝ) ≤ max C 0 * ((2 ^ (2 * d * K) + 2 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hC_le hnn
        _ ≤ max C 0 * (2 * (2 : ℝ) ^ (2 * d * K)) :=
          mul_le_mul_of_nonneg_left hcard_cast (le_max_right _ _)
    exact hcard_up.trans (div_le_div_of_nonneg_right h1 hεd_pos.le)
  have hcomb : ((2 : ℝ) ^ (2 * d * K) / (8 * ε ^ d)) * (K : ℝ) ≤
      max C 0 * (2 * (2 : ℝ) ^ (2 * d * K)) / ε ^ d := hcard_lo.trans hup2
  have hmul := mul_le_mul_of_nonneg_right hcomb (show 0 ≤ 8 * ε ^ d / (2 : ℝ) ^ (2 * d * K) by
    positivity)
  have hlhs : ((2 : ℝ) ^ (2 * d * K) / (8 * ε ^ d)) * (K : ℝ) *
      (8 * ε ^ d / (2 : ℝ) ^ (2 * d * K)) = (K : ℝ) := by field_simp
  have hrhs : max C 0 * (2 * (2 : ℝ) ^ (2 * d * K)) / ε ^ d *
      (8 * ε ^ d / (2 : ℝ) ^ (2 * d * K)) = 16 * max C 0 := by field_simp; ring
  linarith

/-! ### Non-Degenerate Intended-Domain Joint-Hypothesis Witness -/

/-- Explicit non-degenerate witness jointly inhabiting the hypotheses of Theorem 1, Lemma 1,
Lemma 3, Lemma 4, Lemma 5, and Theorem 2 on the 6-vertex metric space `BadExampleSpace 3 (1/2)`
(whose disk graph `G` has 9 edges and doubling dimension `≤ 4`). -/
theorem headline_nonvacuity_witness :
    let V := BadExampleSpace 3 (1 / 2) (by decide) (by norm_num) (by norm_num)
    Fintype.card V = 6 ∧
    HasDoublingDimLE V 4 ∧
    digraphEdgeCount (diskGraph (badRadius (n := 3) (ε := 1 / 2)
      (hn := by decide) (hε₀ := by norm_num) (hε₁ := by norm_num))) = 9 ∧
    (∃ Hhat : Digraph V,
      IsRelaxedSpanner (badRadius (n := 3) (ε := 1 / 2)
        (hn := by decide) (hε₀ := by norm_num) (hε₁ := by norm_num)) (1 / 2) (1 + 1 / 2) Hhat ∧
      (digraphEdgeCount Hhat : ℝ) ≤
        176 * (609 : ℝ) ^ (4 : ℝ) * ((Fintype.card V : ℝ) / (1 / 2 : ℝ) ^ (4 : ℝ)) *
          Real.logb 2 (2 / (1 / 2 : ℝ))) := by
  refine ⟨card_badExampleSpace, badExample_hasDoublingDimLE, badDiskGraph_edgeCount, ?_⟩
  exact exists_relaxed_spanner badExample_hasDoublingDimLE _ (by norm_num) (by norm_num)

end Papers.arxiv_0912_2815
