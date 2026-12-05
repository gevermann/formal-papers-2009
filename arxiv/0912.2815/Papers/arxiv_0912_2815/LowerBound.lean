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

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Section 2: Optimality of the Disk-Graph Spanner Construction

This module formalizes Section 2 (`\label{s:Bad-Example}`, `main.tex:286-420`) of
David Peleg and Liam Roditty, *Relaxed spanners for directed disk graphs* (`arXiv:0912.2815`):

## Main definitions

- `Papers.arxiv_0912_2815.literalBadDist`: the literal pairwise distance formula from
  Equation (1) (`\label{eq:dist}`, `main.tex:336-343`).
- `Papers.arxiv_0912_2815.BadExampleSpace`: the repaired `2n`-point metric space `(X ∪ Y, δ)`
  preserving all radii `r(x_j) = 1`, `r(y_i) = 2^{i-1} n`, all distances `δ(y_i, x_j) = 2^{i-1} n`,
  adjacent distances `δ(y_i, y_{i-1}) = 2^{i-1} n + ε`, and Equation (2) `δ(y_i, y_j) < 2^i n`.
- `Papers.arxiv_0912_2815.badRadius`: the radius assignment on `BadExampleSpace`.

## Main results

- `Papers.arxiv_0912_2815.literalBadDist_violates_triangle`: disproof witness showing that
  the literal Equation (1) formula violates the triangle inequality at `(y_3, x_1, y_1)` for every
  `n ≥ 3` and `ε > 0`.
- `Papers.arxiv_0912_2815.badDiskGraph_edgeCount`: the disk graph `G` has `n^2` edges (and `2n`
  vertices).
- `Papers.arxiv_0912_2815.badDiskGraph_only_spanner`: for every `t ≥ 1`, the only `t`-spanner
  of `G` is `G` itself, so every spanner has `n^2` edges.
- `Papers.arxiv_0912_2815.badExample_hasDoublingDimLE`: **Theorem 1** (`main.tex:365-368`),
  proving that `(X ∪ Y, δ)` has constant doubling dimension (at most `4`, uniform in `n` and `ε`).
-/

public section

namespace Papers.arxiv_0912_2815

/-! ### Counterexample to the Literal Equation (1) Triangle Inequality -/

/-- The literal distance formula written in Section 2 (`\label{eq:dist}`, `main.tex:309-343`) on
`X ∪ Y = Fin n ⊕ Fin n` (0-indexed so `Fin.val = 0, ..., n - 1` corresponds to `1, ..., n`). -/
def literalBadDist (n : ℕ) (ε : ℝ) : Fin n ⊕ Fin n → Fin n ⊕ Fin n → ℝ
  | Sum.inl a, Sum.inl b => |((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)| * (1 + ε)
  | Sum.inl _, Sum.inr i => (2 : ℝ) ^ (i : ℕ) * (n : ℝ)
  | Sum.inr i, Sum.inl _ => (2 : ℝ) ^ (i : ℕ) * (n : ℝ)
  | Sum.inr i, Sum.inr j =>
    if (i : ℕ) = (j : ℕ) then 0
    else if (j : ℕ) < (i : ℕ) then
      ∑ k ∈ Finset.Ico (j : ℕ) (i : ℕ), ((2 : ℝ) ^ (k + 1) * (n : ℝ) + ε)
    else
      ∑ k ∈ Finset.Ico (i : ℕ) (j : ℕ), ((2 : ℝ) ^ (k + 1) * (n : ℝ) + ε)

/-- For every `n ≥ 3` and `ε > 0`, the literal distance formula `literalBadDist` from Equation (1)
(`main.tex:340-343`) violates the triangle inequality on the triple `(y_3, x_1, y_1)` (0-indexed
`(inr 2, inl 0, inr 0)`): `δ(y_3, y_1) = 6n + 2ε > 5n = δ(y_3, x_1) + δ(x_1, y_1)`. -/
theorem literalBadDist_violates_triangle {n : ℕ} (hn : 3 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    literalBadDist n ε (Sum.inr ⟨2, by omega⟩) (Sum.inl ⟨0, by omega⟩) +
      literalBadDist n ε (Sum.inl ⟨0, by omega⟩) (Sum.inr ⟨0, by omega⟩) <
      literalBadDist n ε (Sum.inr ⟨2, by omega⟩) (Sum.inr ⟨0, by omega⟩) := by
  have hIco : Finset.Ico 0 2 = {0, 1} := by decide
  simp only [literalBadDist, Nat.reduceEqDiff, ↓reduceIte, Nat.zero_lt_succ, hIco,
    Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  norm_num
  linarith

/-! ### Repaired `2n`-Point Metric Space `(X ∪ Y, δ)` -/

/-- The `2n`-point metric space `(X ∪ Y, δ)` for Section 2 (`n ≥ 2`, `0 < ε < 1`), obtained by
replacing the sum in Equation (1) with `δ(y_i, y_j) = 2^{max(i,j)} n + ε` for `i ≠ j` (0-indexed),
which preserves all radii, all `δ(y_i, x_j)`, all adjacent `δ(y_i, y_{i-1})`, and Equation (2). -/
@[ext]
structure BadExampleSpace (n : ℕ) (ε : ℝ) (hn : 2 ≤ n) (hε₀ : 0 < ε) (hε₁ : ε < 1) where
  /-- Underlying tagged point in `X ⊕ Y = Fin n ⊕ Fin n`. -/
  val : Fin n ⊕ Fin n

instance instDecidableEqBadExampleSpace {n : ℕ} {ε : ℝ} {hn : 2 ≤ n} {hε₀ : 0 < ε} {hε₁ : ε < 1} :
    DecidableEq (BadExampleSpace n ε hn hε₀ hε₁) :=
  fun a b ↦ decidable_of_iff (a.val = b.val) BadExampleSpace.ext_iff.symm

/-- The point `x_a ∈ X` in `BadExampleSpace`. -/
def BadExampleSpace.x {n : ℕ} {ε : ℝ} {hn : 2 ≤ n} {hε₀ : 0 < ε} {hε₁ : ε < 1}
    (a : Fin n) : BadExampleSpace n ε hn hε₀ hε₁ :=
  ⟨Sum.inl a⟩

/-- The point `y_i ∈ Y` in `BadExampleSpace`. -/
def BadExampleSpace.y {n : ℕ} {ε : ℝ} {hn : 2 ≤ n} {hε₀ : 0 < ε} {hε₁ : ε < 1}
    (i : Fin n) : BadExampleSpace n ε hn hε₀ hε₁ :=
  ⟨Sum.inr i⟩

/-- Equivalence between `BadExampleSpace n ε hn hε₀ hε₁` and `Fin n ⊕ Fin n`. -/
def BadExampleSpace.equivSum {n : ℕ} {ε : ℝ} {hn : 2 ≤ n} {hε₀ : 0 < ε} {hε₁ : ε < 1} :
    BadExampleSpace n ε hn hε₀ hε₁ ≃ Fin n ⊕ Fin n where
  toFun p := p.val
  invFun v := ⟨v⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeBadExampleSpace {n : ℕ} {ε : ℝ} {hn : 2 ≤ n} {hε₀ : 0 < ε} {hε₁ : ε < 1} :
    Fintype (BadExampleSpace n ε hn hε₀ hε₁) :=
  Fintype.ofEquiv (Fin n ⊕ Fin n) BadExampleSpace.equivSum.symm

/-- `BadExampleSpace` has `2 * n` vertices. -/
theorem card_badExampleSpace {n : ℕ} {ε : ℝ} {hn : 2 ≤ n} {hε₀ : 0 < ε} {hε₁ : ε < 1} :
    Fintype.card (BadExampleSpace n ε hn hε₀ hε₁) = 2 * n := by
  rw [Fintype.card_congr BadExampleSpace.equivSum, Fintype.card_sum, Fintype.card_fin, two_mul]

/-- The repaired distance function `δ` on `BadExampleSpace`. -/
def badDist {n : ℕ} {ε : ℝ} {hn : 2 ≤ n} {hε₀ : 0 < ε} {hε₁ : ε < 1}
    (u v : BadExampleSpace n ε hn hε₀ hε₁) : ℝ :=
  match u.val, v.val with
  | Sum.inl a, Sum.inl b => |((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)| * (1 + ε)
  | Sum.inl _, Sum.inr i => (2 : ℝ) ^ (i : ℕ) * (n : ℝ)
  | Sum.inr i, Sum.inl _ => (2 : ℝ) ^ (i : ℕ) * (n : ℝ)
  | Sum.inr i, Sum.inr j =>
    if i = j then 0 else (2 : ℝ) ^ max (i : ℕ) (j : ℕ) * (n : ℝ) + ε

private lemma badDist_self {n : ℕ} {ε : ℝ} {hn : 2 ≤ n} {hε₀ : 0 < ε} {hε₁ : ε < 1}
    (u : BadExampleSpace n ε hn hε₀ hε₁) : badDist u u = 0 := by
  rcases u with ⟨a | i⟩ <;> simp [badDist]

private lemma badDist_comm {n : ℕ} {ε : ℝ} {hn : 2 ≤ n} {hε₀ : 0 < ε} {hε₁ : ε < 1}
    (u v : BadExampleSpace n ε hn hε₀ hε₁) : badDist u v = badDist v u := by
  rcases u with ⟨a | i⟩ <;> rcases v with ⟨b | j⟩
  · simp only [badDist, abs_sub_comm]
  · rfl
  · rfl
  · simp only [badDist, eq_comm, max_comm]

private lemma badDist_eq_zero {n : ℕ} {ε : ℝ} {hn : 2 ≤ n} {hε₀ : 0 < ε} {hε₁ : ε < 1}
    {u v : BadExampleSpace n ε hn hε₀ hε₁} (h : badDist u v = 0) : u = v := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rcases u with ⟨a | i⟩ <;> rcases v with ⟨b | j⟩
  · simp only [badDist, mul_eq_zero] at h
    rcases h with hab | h1e
    · rw [abs_eq_zero, sub_eq_zero] at hab
      have hval : (a : ℕ) = (b : ℕ) := by exact_mod_cast hab
      exact BadExampleSpace.ext (congrArg Sum.inl (Fin.ext hval))
    · linarith
  · simp only [badDist] at h
    have : (0 : ℝ) < (2 : ℝ) ^ (j : ℕ) * (n : ℝ) := by positivity
    linarith
  · simp only [badDist] at h
    have : (0 : ℝ) < (2 : ℝ) ^ (i : ℕ) * (n : ℝ) := by positivity
    linarith
  · simp only [badDist] at h
    by_cases hij : i = j
    · exact BadExampleSpace.ext (congrArg Sum.inr hij)
    · simp only [hij, ↓reduceIte] at h
      have : (0 : ℝ) < (2 : ℝ) ^ max (i : ℕ) (j : ℕ) * (n : ℝ) + ε := by positivity
      linarith

private lemma badDist_triangle {n : ℕ} {ε : ℝ} {hn : 2 ≤ n} {hε₀ : 0 < ε} {hε₁ : ε < 1}
    (u v w : BadExampleSpace n ε hn hε₀ hε₁) :
    badDist u w ≤ badDist u v + badDist v w := by
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hpow_ge1 : ∀ k : ℕ, (1 : ℝ) ≤ (2 : ℝ) ^ k := fun k ↦ one_le_pow₀ (by norm_num)
  have hpow_mono : ∀ {a b : ℕ}, a ≤ b → (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b := fun h ↦
    pow_le_pow_right₀ (by norm_num) h
  rcases u with ⟨a | i⟩ <;> rcases v with ⟨b | j⟩ <;> rcases w with ⟨c | k⟩
  · -- (X, X, X)
    simp only [badDist]
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_sub_le _ _ _) (by linarith)
  · -- (X, X, Y)
    simp only [badDist]
    have : 0 ≤ |((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)| * (1 + ε) := by positivity
    linarith
  · -- (X, Y, X)
    simp only [badDist]
    have hab : |((a : ℕ) : ℝ) - ((c : ℕ) : ℝ)| ≤ (n : ℝ) := by
      have ha : ((a : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast a.isLt
      have hc : ((c : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast c.isLt
      rw [abs_le]
      constructor <;> linarith
    have hmul : |((a : ℕ) : ℝ) - ((c : ℕ) : ℝ)| * (1 + ε) ≤ (n : ℝ) * 2 :=
      mul_le_mul hab (by linarith) (by linarith) (by positivity)
    have hj : (n : ℝ) ≤ (2 : ℝ) ^ (j : ℕ) * (n : ℝ) := by
      nlinarith [hpow_ge1 j]
    linarith
  · -- (X, Y, Y)
    simp only [badDist]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp only [hjk, ↓reduceIte]
      have hle : (2 : ℝ) ^ (k : ℕ) ≤ (2 : ℝ) ^ max (j : ℕ) (k : ℕ) :=
        hpow_mono (le_max_right _ _)
      have : (2 : ℝ) ^ (k : ℕ) * (n : ℝ) ≤ (2 : ℝ) ^ max (j : ℕ) (k : ℕ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
      have : (0 : ℝ) ≤ (2 : ℝ) ^ (j : ℕ) * (n : ℝ) := by positivity
      linarith
  · -- (Y, X, X)
    simp only [badDist]
    have : 0 ≤ |((b : ℕ) : ℝ) - ((c : ℕ) : ℝ)| * (1 + ε) := by positivity
    linarith
  · -- (Y, X, Y)
    simp only [badDist]
    by_cases hik : i = k
    · simp only [hik, ↓reduceIte]; positivity
    · simp only [hik, ↓reduceIte]
      rcases le_total (i : ℕ) (k : ℕ) with h | h
      · rw [max_eq_right h]
        have hi : (1 : ℝ) ≤ (2 : ℝ) ^ (i : ℕ) * (n : ℝ) := by nlinarith [hpow_ge1 i]
        linarith
      · rw [max_eq_left h]
        have hk : (1 : ℝ) ≤ (2 : ℝ) ^ (k : ℕ) * (n : ℝ) := by nlinarith [hpow_ge1 k]
        linarith
  · -- (Y, Y, X)
    simp only [badDist]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte]
      have hle : (2 : ℝ) ^ (i : ℕ) ≤ (2 : ℝ) ^ max (i : ℕ) (j : ℕ) :=
        hpow_mono (le_max_left _ _)
      have : (2 : ℝ) ^ (i : ℕ) * (n : ℝ) ≤ (2 : ℝ) ^ max (i : ℕ) (j : ℕ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
      have : (0 : ℝ) ≤ (2 : ℝ) ^ (j : ℕ) * (n : ℝ) := by positivity
      linarith
  · -- (Y, Y, Y)
    simp only [badDist]
    by_cases hik : i = k
    · simp only [hik, ↓reduceIte]
      split_ifs <;> positivity
    · simp only [hik, ↓reduceIte]
      by_cases hij : i = j
      · subst hij; simp [hik]
      · by_cases hjk : j = k
        · subst hjk; simp [hik]
        · simp only [hij, hjk, ↓reduceIte]
          have hmax : max (i : ℕ) (k : ℕ) ≤ max (max (i : ℕ) (j : ℕ)) (max (j : ℕ) (k : ℕ)) := by
            omega
          rcases le_total (max (i : ℕ) (j : ℕ)) (max (j : ℕ) (k : ℕ)) with h | h
          · rw [max_eq_right h] at hmax
            have hle := mul_le_mul_of_nonneg_right (hpow_mono hmax) (by linarith : (0 : ℝ) ≤ n)
            have : (0 : ℝ) ≤ (2 : ℝ) ^ max (i : ℕ) (j : ℕ) * (n : ℝ) + ε := by positivity
            linarith
          · rw [max_eq_left h] at hmax
            have hle := mul_le_mul_of_nonneg_right (hpow_mono hmax) (by linarith : (0 : ℝ) ≤ n)
            have : (0 : ℝ) ≤ (2 : ℝ) ^ max (j : ℕ) (k : ℕ) * (n : ℝ) + ε := by positivity
            linarith

/-- `MetricSpace` structure on `BadExampleSpace` induced by `badDist`. -/
noncomputable instance instMetricSpaceBadExampleSpace {n : ℕ} {ε : ℝ} {hn : 2 ≤ n} {hε₀ : 0 < ε}
    {hε₁ : ε < 1} : MetricSpace (BadExampleSpace n ε hn hε₀ hε₁) where
  dist := badDist
  dist_self u := by exact badDist_self u
  dist_comm u v := by exact badDist_comm u v
  dist_triangle u v w := by exact badDist_triangle u v w
  eq_of_dist_eq_zero h := by exact badDist_eq_zero h
  edist x y := ENNReal.ofReal (badDist x y)
  edist_dist _ _ := by rfl

/-- Distance formula between `X`-points in `BadExampleSpace`. -/
@[simp]
theorem badExample_dist_x_x {n : ℕ} {ε : ℝ} {hn : 2 ≤ n} {hε₀ : 0 < ε} {hε₁ : ε < 1}
    (a b : Fin n) :
    dist (BadExampleSpace.x (hn := hn) (hε₀ := hε₀) (hε₁ := hε₁) a) (BadExampleSpace.x b) =
      |((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)| * (1 + ε) := by
  rfl

/-- Distance formula between `y_i` and `x_a` in `BadExampleSpace`. -/
@[simp]
theorem badExample_dist_y_x {n : ℕ} {ε : ℝ} {hn : 2 ≤ n} {hε₀ : 0 < ε} {hε₁ : ε < 1}
    (i a : Fin n) :
    dist (BadExampleSpace.y (hn := hn) (hε₀ := hε₀) (hε₁ := hε₁) i) (BadExampleSpace.x a) =
      (2 : ℝ) ^ (i : ℕ) * (n : ℝ) := by
  rfl

/-- Distance formula between `x_a` and `y_i` in `BadExampleSpace`. -/
@[simp]
theorem badExample_dist_x_y {n : ℕ} {ε : ℝ} {hn : 2 ≤ n} {hε₀ : 0 < ε} {hε₁ : ε < 1}
    (a i : Fin n) :
    dist (BadExampleSpace.x (hn := hn) (hε₀ := hε₀) (hε₁ := hε₁) a) (BadExampleSpace.y i) =
      (2 : ℝ) ^ (i : ℕ) * (n : ℝ) := by
  rfl

/-- Distance formula between `Y`-points in `BadExampleSpace`. -/
@[simp]
theorem badExample_dist_y_y {n : ℕ} {ε : ℝ} {hn : 2 ≤ n} {hε₀ : 0 < ε} {hε₁ : ε < 1}
    (i j : Fin n) :
    dist (BadExampleSpace.y (hn := hn) (hε₀ := hε₀) (hε₁ := hε₁) i) (BadExampleSpace.y j) =
      if i = j then 0 else (2 : ℝ) ^ max (i : ℕ) (j : ℕ) * (n : ℝ) + ε := by
  rfl

/-- Equation (2) (`\label{eq:dist2}`, `main.tex:346`): `δ(y_i, y_j) < 2^{i+1} n` for `j < i`
(0-indexed). -/
theorem badExample_dist_y_lt {n : ℕ} {ε : ℝ} {hn : 2 ≤ n} {hε₀ : 0 < ε} {hε₁ : ε < 1}
    {i j : Fin n} (hji : j < i) :
    dist (BadExampleSpace.y (hn := hn) (hε₀ := hε₀) (hε₁ := hε₁) i) (BadExampleSpace.y j) <
      (2 : ℝ) ^ ((i : ℕ) + 1) * (n : ℝ) := by
  rw [badExample_dist_y_y]
  have hle : (j : ℕ) ≤ (i : ℕ) := Fin.le_iff_val_le_val.mp (le_of_lt hji)
  simp only [ne_of_gt hji, ↓reduceIte, max_eq_left hle, pow_succ]
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (i : ℕ) := one_le_pow₀ (by norm_num)
  nlinarith

/-! ### Radius Assignment and Non-Sparsifiability of `G` -/

/-- Radius assignment for Section 2 (`main.tex:310-338`): `r(x_a) = 1` and `r(y_i) = 2^i n`
(0-indexed). -/
def badRadius {n : ℕ} {ε : ℝ} {hn : 2 ≤ n} {hε₀ : 0 < ε} {hε₁ : ε < 1}
    (u : BadExampleSpace n ε hn hε₀ hε₁) : ℝ :=
  match u.val with
  | Sum.inl _ => 1
  | Sum.inr i => (2 : ℝ) ^ (i : ℕ) * (n : ℝ)

/-- Exact characterization of edges of `G = diskGraph badRadius`: `G` is the complete bipartite
directed graph with all edges directed from `Y` to `X`. -/
theorem badDiskGraph_adj_iff {n : ℕ} {ε : ℝ} {hn : 2 ≤ n} {hε₀ : 0 < ε} {hε₁ : ε < 1}
    (u v : BadExampleSpace n ε hn hε₀ hε₁) :
    (diskGraph badRadius).Adj u v ↔
      (∃ i : Fin n, u = BadExampleSpace.y i) ∧ (∃ a : Fin n, v = BadExampleSpace.x a) := by
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [diskGraph_adj]
  rcases u with ⟨a | i⟩ <;> rcases v with ⟨b | j⟩
  · constructor
    · rintro ⟨hne, hle⟩
      have hab : a ≠ b := fun h ↦ hne (BadExampleSpace.ext (congrArg Sum.inl h))
      have h1 : (1 : ℝ) ≤ |((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)| := by
        have hne' : (a : ℕ) ≠ (b : ℕ) := fun h ↦ hab (Fin.ext h)
        rcases lt_or_gt_of_ne hne' with h | h
        · have : ((a : ℕ) : ℝ) + 1 ≤ ((b : ℕ) : ℝ) := by exact_mod_cast h
          rw [abs_of_neg (by linarith)]; linarith
        · have : ((b : ℕ) : ℝ) + 1 ≤ ((a : ℕ) : ℝ) := by exact_mod_cast h
          rw [abs_of_pos (by linarith)]; linarith
      change |((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)| * (1 + ε) ≤ 1 at hle
      nlinarith
    · rintro ⟨⟨i, hi⟩, _⟩
      exact absurd (congrArg BadExampleSpace.val hi) (by simp [BadExampleSpace.y])
  · constructor
    · rintro ⟨_, hle⟩
      change (2 : ℝ) ^ (j : ℕ) * (n : ℝ) ≤ 1 at hle
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (j : ℕ) := one_le_pow₀ (by norm_num)
      nlinarith
    · rintro ⟨⟨i, hi⟩, _⟩
      exact absurd (congrArg BadExampleSpace.val hi) (by simp [BadExampleSpace.y])
  · constructor
    · intro _
      exact ⟨⟨i, rfl⟩, ⟨b, rfl⟩⟩
    · intro _
      refine ⟨fun h ↦ absurd (congrArg BadExampleSpace.val h) (by simp), ?_⟩
      change (2 : ℝ) ^ (i : ℕ) * (n : ℝ) ≤ (2 : ℝ) ^ (i : ℕ) * (n : ℝ)
      exact le_rfl
  · constructor
    · rintro ⟨hne, hle⟩
      have hij : i ≠ j := fun h ↦ hne (BadExampleSpace.ext (congrArg Sum.inr h))
      change (if i = j then 0 else (2 : ℝ) ^ max (i : ℕ) (j : ℕ) * (n : ℝ) + ε) ≤
        (2 : ℝ) ^ (i : ℕ) * (n : ℝ) at hle
      simp only [hij, ↓reduceIte] at hle
      have hpow : (2 : ℝ) ^ (i : ℕ) ≤ (2 : ℝ) ^ max (i : ℕ) (j : ℕ) :=
        pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
      have : (2 : ℝ) ^ (i : ℕ) * (n : ℝ) ≤ (2 : ℝ) ^ max (i : ℕ) (j : ℕ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hpow (by linarith)
      linarith
    · rintro ⟨_, ⟨a, ha⟩⟩
      exact absurd (congrArg BadExampleSpace.val ha) (by simp [BadExampleSpace.x])

/-- The disk graph `G` of Section 2 has exactly `n ^ 2` directed edges. -/
theorem badDiskGraph_edgeCount {n : ℕ} {ε : ℝ} {hn : 2 ≤ n} {hε₀ : 0 < ε} {hε₁ : ε < 1} :
    digraphEdgeCount (diskGraph (badRadius (n := n) (ε := ε) (hn := hn) (hε₀ := hε₀)
      (hε₁ := hε₁))) = n ^ 2 := by
  classical
  let G := diskGraph (badRadius (n := n) (ε := ε) (hn := hn) (hε₀ := hε₀) (hε₁ := hε₁))
  let f : Fin n × Fin n → BadExampleSpace n ε hn hε₀ hε₁ × BadExampleSpace n ε hn hε₀ hε₁ :=
    fun p ↦ (BadExampleSpace.y p.1, BadExampleSpace.x p.2)
  have hbij : Finset.univ.image f = digraphEdgeFinset G := by
    ext ⟨u, v⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_digraphEdgeFinset, Prod.mk.injEq, f]
    rw [badDiskGraph_adj_iff]
    constructor
    · rintro ⟨⟨i, a⟩, rfl, rfl⟩
      exact ⟨⟨i, rfl⟩, ⟨a, rfl⟩⟩
    · rintro ⟨⟨i, rfl⟩, ⟨a, rfl⟩⟩
      exact ⟨(i, a), rfl, rfl⟩
  have hinj : Function.Injective f := by
    rintro ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ h
    simp only [f, Prod.mk.injEq, BadExampleSpace.y, BadExampleSpace.x, BadExampleSpace.mk.injEq,
      Sum.inr.injEq, Sum.inl.injEq] at h
    exact Prod.ext h.1 h.2
  rw [digraphEdgeCount_eq_card, ← hbij, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, sq]

/-- Removing any edge `(y_i, x_a)` from `G` increases the directed distance from `y_i` to `x_a`
to `⊤` (`main.tex:353-354`). -/
theorem badDiskGraph_delete_edge_dist_top {n : ℕ} {ε : ℝ} {hn : 2 ≤ n} {hε₀ : 0 < ε}
    {hε₁ : ε < 1} {H : Digraph (BadExampleSpace n ε hn hε₀ hε₁)}
    (hHle : H ≤ diskGraph badRadius) {i a : Fin n}
    (hnot : ¬ H.Adj (BadExampleSpace.y i) (BadExampleSpace.x a)) :
    digraphDist H (BadExampleSpace.y i) (BadExampleSpace.x a) = ⊤ := by
  refine digraphDist_eq_top_of_isEmpty ⟨fun p ↦ ?_⟩
  cases p with
  | cons hstep rest =>
    have hadj := (badDiskGraph_adj_iff _ _).mp (hHle hstep)
    obtain ⟨_, b, hb⟩ := hadj
    subst hb
    cases rest with
    | nil => exact hnot hstep
    | cons hstep2 _ =>
      have hadj2 := (badDiskGraph_adj_iff _ _).mp (hHle hstep2)
      obtain ⟨⟨k, hk⟩, _⟩ := hadj2
      exact absurd (congrArg BadExampleSpace.val hk)
        (by simp [BadExampleSpace.x, BadExampleSpace.y])

/-- For any stretch factor `t ≥ 1`, the only `t`-spanner of `G` is `G` itself (`main.tex:353-355`),
so every `t`-spanner has `n ^ 2` edges. -/
theorem badDiskGraph_only_spanner {n : ℕ} {ε : ℝ} {hn : 2 ≤ n} {hε₀ : 0 < ε} {hε₁ : ε < 1}
    {t : ℝ} {H : Digraph (BadExampleSpace n ε hn hε₀ hε₁)}
    (hspan : IsSpanner (diskGraph badRadius) t H) :
    H = diskGraph badRadius ∧ digraphEdgeCount H = n ^ 2 := by
  have heq : H = diskGraph badRadius := by
    refine le_antisymm hspan.le ?_
    intro u v huv
    obtain ⟨⟨i, rfl⟩, ⟨a, rfl⟩⟩ := (badDiskGraph_adj_iff u v).mp huv
    by_contra hnot
    have htop := badDiskGraph_delete_edge_dist_top hspan.le hnot
    have hdist := hspan.dist_le (BadExampleSpace.y i) (BadExampleSpace.x a)
    rw [htop] at hdist
    have hG := digraphDist_le_of_adj huv
    have hmul_le : ENNReal.ofReal t * digraphDist (diskGraph badRadius)
        (BadExampleSpace.y i) (BadExampleSpace.x a) ≤
        ENNReal.ofReal t * ENNReal.ofReal (dist (BadExampleSpace.y i) (BadExampleSpace.x a)) :=
      mul_le_mul_right hG _
    have hfin : ENNReal.ofReal t *
        ENNReal.ofReal (dist (BadExampleSpace.y (hn := hn) (hε₀ := hε₀) (hε₁ := hε₁) i)
          (BadExampleSpace.x a)) < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have : (⊤ : ENNReal) < ⊤ := lt_of_le_of_lt (hdist.trans hmul_le) hfin
    exact lt_irrefl _ this
  exact ⟨heq, heq ▸ badDiskGraph_edgeCount⟩

/-! ### Theorem 1: Constant Doubling Dimension of `(X ∪ Y, δ)` -/

/-- Helper: any finite discrete interval `[a, b]` on `Fin n` with step `s = 1 + ε` of width at
most `2 * K` (where `K = ⌊r / s⌋`) can be covered by at most `3` balls of radius `r / 2`. -/
private lemma cover_X_ball {n : ℕ} {ε : ℝ} {hn : 2 ≤ n} {hε₀ : 0 < ε} {hε₁ : ε < 1}
    (m : Fin n) {r : ℝ} (hr : 0 ≤ r) :
    ∃ C : Finset (BadExampleSpace n ε hn hε₀ hε₁), C.card ≤ 3 ∧
      ∀ a : Fin n,
        dist (BadExampleSpace.x (hn := hn) (hε₀ := hε₀) (hε₁ := hε₁) a)
          (BadExampleSpace.x m) ≤ r →
        ∃ c ∈ C, dist (BadExampleSpace.x a) c ≤ r / 2 := by
  classical
  let s : ℝ := 1 + ε
  have hs : 0 < s := by positivity
  let L : ℕ := Nat.floor (r / (2 * s))
  have hL_le : (L : ℝ) * s ≤ r / 2 := by
    have h1 : (L : ℝ) ≤ r / (2 * s) := Nat.floor_le (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 hs.le
    have h3 : r / (2 * s) * s = r / 2 := by field_simp
    linarith
  have hL_gt : r / (2 * s) < (L : ℝ) + 1 := Nat.lt_floor_add_one _
  have hwidth : ∀ a : Fin n,
      dist (BadExampleSpace.x (hn := hn) (hε₀ := hε₀) (hε₁ := hε₁) a)
        (BadExampleSpace.x m) ≤ r →
      (a : ℕ) ≤ (m : ℕ) + (2 * L + 1) ∧ (m : ℕ) ≤ (a : ℕ) + (2 * L + 1) := by
    intro a ha
    rw [badExample_dist_x_x] at ha
    have hab : |((a : ℕ) : ℝ) - ((m : ℕ) : ℝ)| ≤ r / s := (le_div_iff₀ hs).mpr ha
    have hr_lt : r / s < 2 * ((L : ℝ) + 1) := by
      have h2 : r / s = 2 * (r / (2 * s)) := by field_simp
      linarith
    have hlt : |((a : ℕ) : ℝ) - ((m : ℕ) : ℝ)| < ((2 * L + 2 : ℕ) : ℝ) := by
      push_cast; linarith
    rw [abs_lt] at hlt
    have h1 : ((a : ℕ) : ℝ) < (((m : ℕ) + (2 * L + 2) : ℕ) : ℝ) := by
      push_cast at hlt ⊢; linarith
    have h2 : ((m : ℕ) : ℝ) < (((a : ℕ) + (2 * L + 2) : ℕ) : ℝ) := by
      push_cast at hlt ⊢; linarith
    have h1' : (a : ℕ) < (m : ℕ) + (2 * L + 2) := by exact_mod_cast h1
    have h2' : (m : ℕ) < (a : ℕ) + (2 * L + 2) := by exact_mod_cast h2
    omega
  let c₁ : Fin n := ⟨(m : ℕ) - (L + 1), by omega⟩
  let c₂ : Fin n := m
  let c₃ : Fin n := ⟨min (n - 1) ((m : ℕ) + (L + 1)), by omega⟩
  refine ⟨{BadExampleSpace.x c₁, BadExampleSpace.x c₂, BadExampleSpace.x c₃}, ?_, ?_⟩
  · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (by simp)))
  · intro a ha
    obtain ⟨hhi, hlo⟩ := hwidth a ha
    have hclose : ∀ c : Fin n,
        (a : ℕ) ≤ (c : ℕ) + L ∧ (c : ℕ) ≤ (a : ℕ) + L →
        dist (BadExampleSpace.x (hn := hn) (hε₀ := hε₀) (hε₁ := hε₁) a)
          (BadExampleSpace.x c) ≤ r / 2 := by
      intro c ⟨h1, h2⟩
      rw [badExample_dist_x_x]
      have hab : |((a : ℕ) : ℝ) - ((c : ℕ) : ℝ)| ≤ (L : ℝ) := by
        rw [abs_le]
        have h1' : ((a : ℕ) : ℝ) ≤ ((c : ℕ) : ℝ) + (L : ℝ) := by exact_mod_cast h1
        have h2' : ((c : ℕ) : ℝ) ≤ ((a : ℕ) : ℝ) + (L : ℝ) := by exact_mod_cast h2
        constructor <;> linarith
      exact (mul_le_mul_of_nonneg_right hab hs.le).trans hL_le
    by_cases h1 : (a : ℕ) ≤ (m : ℕ) + L ∧ (m : ℕ) ≤ (a : ℕ) + L
    · exact ⟨BadExampleSpace.x c₂, by simp, hclose c₂ h1⟩
    · by_cases h2 : (a : ℕ) < (m : ℕ)
      · refine ⟨BadExampleSpace.x c₁, by simp, hclose c₁ ?_⟩
        dsimp [c₁]; omega
      · refine ⟨BadExampleSpace.x c₃, by simp, hclose c₃ ?_⟩
        dsimp [c₃]; omega

/-- Helper: all of `X` is covered by at most `7` closed balls of radius `ρ` centered in `X`
whenever `n / 4 ≤ ρ`. -/
private lemma cover_all_X {n : ℕ} {ε : ℝ} {hn : 2 ≤ n} {hε₀ : 0 < ε} {hε₁ : ε < 1}
    {ρ : ℝ} (hρ : (n : ℝ) / 4 ≤ ρ) :
    ∃ C : Finset (BadExampleSpace n ε hn hε₀ hε₁), C.card ≤ 7 ∧
      ∀ a : Fin n, ∃ c ∈ C,
        dist (BadExampleSpace.x (hn := hn) (hε₀ := hε₀) (hε₁ := hε₁) a) c ≤ ρ := by
  classical
  by_cases hn7 : n ≤ 7
  · refine ⟨Finset.univ.image BadExampleSpace.x, ?_, ?_⟩
    · exact Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin]; exact hn7)
    · intro a
      refine ⟨BadExampleSpace.x a, Finset.mem_image_of_mem _ (Finset.mem_univ a), ?_⟩
      rw [dist_self]
      have : (0 : ℝ) ≤ (n : ℝ) / 4 := by positivity
      linarith
  · push Not at hn7
    let s : ℝ := 1 + ε
    have hs : 0 < s := by positivity
    have hs2 : s < 2 := by dsimp [s]; linarith
    let L : ℕ := Nat.floor (ρ / s)
    have hL_ge1 : 1 ≤ L := by
      refine Nat.one_le_iff_ne_zero.mpr ?_
      intro h0
      have hlt : ρ / s < 1 := by
        have hfl : ρ / s < (L : ℝ) + 1 := Nat.lt_floor_add_one (ρ / s)
        rw [h0] at hfl
        simpa using hfl
      have hn8 : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn7
      have hρ2 : (2 : ℝ) ≤ ρ := by linarith
      have : (1 : ℝ) < ρ / s := (one_lt_div hs).mpr (by linarith)
      linarith
    have hL_le : (L : ℝ) * s ≤ ρ := by
      have h1 : (L : ℝ) ≤ ρ / s := Nat.floor_le (by
        have : (0 : ℝ) ≤ (n : ℝ) / 4 := by positivity
        exact div_nonneg (by linarith) hs.le)
      have h2 := mul_le_mul_of_nonneg_right h1 hs.le
      rwa [div_mul_cancel₀ _ hs.ne'] at h2
    have hspan : n ≤ 6 * (2 * L + 1) := by
      have hlt : ρ / s < (L : ℝ) + 1 := Nat.lt_floor_add_one _
      have hρs : (n : ℝ) / 8 < ρ / s := by
        have : (n : ℝ) / 8 = ((n : ℝ) / 4) / 2 := by ring
        rw [this]
        calc
          ((n : ℝ) / 4) / 2 < ((n : ℝ) / 4) / s :=
            div_lt_div_of_pos_left (by positivity) hs hs2
          _ ≤ ρ / s := div_le_div_of_nonneg_right hρ hs.le
      have hreal : (n : ℝ) < (6 * (2 * L + 1) : ℕ) := by
        have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge1
        push_cast
        linarith
      exact le_of_lt (by exact_mod_cast hreal)
    let center : Fin 6 → Fin n := fun k ↦
      ⟨min (n - 1) ((k : ℕ) * (2 * L + 1) + L), by omega⟩
    refine ⟨Finset.univ.image (fun k : Fin 6 ↦ BadExampleSpace.x (center k)), ?_, ?_⟩
    · exact Finset.card_image_le.trans (by simp)
    · intro a
      let q : ℕ := (a : ℕ) / (2 * L + 1)
      have hq6 : q < 6 := by
        have h1 : (a : ℕ) < 6 * (2 * L + 1) := lt_of_lt_of_le a.isLt hspan
        exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      let k : Fin 6 := ⟨q, hq6⟩
      refine ⟨BadExampleSpace.x (center k), Finset.mem_image_of_mem _ (Finset.mem_univ k), ?_⟩
      rw [badExample_dist_x_x]
      have hdiv : (a : ℕ) = q * (2 * L + 1) + (a : ℕ) % (2 * L + 1) := by
        have := Nat.div_add_mod (a : ℕ) (2 * L + 1)
        dsimp [q]
        linarith
      have hmod : (a : ℕ) % (2 * L + 1) < 2 * L + 1 := Nat.mod_lt _ (by omega)
      have hc_le : (a : ℕ) ≤ (center k : ℕ) + L ∧ (center k : ℕ) ≤ (a : ℕ) + L := by
        dsimp [center, k]
        omega
      have hab : |((a : ℕ) : ℝ) - ((center k : ℕ) : ℝ)| ≤ (L : ℝ) := by
        rw [abs_le]
        have h1' : ((a : ℕ) : ℝ) ≤ ((center k : ℕ) : ℝ) + (L : ℝ) := by exact_mod_cast hc_le.1
        have h2' : ((center k : ℕ) : ℝ) ≤ ((a : ℕ) : ℝ) + (L : ℝ) := by exact_mod_cast hc_le.2
        constructor <;> linarith
      exact (mul_le_mul_of_nonneg_right hab hs.le).trans hL_le

/-- **Theorem 1 (`main.tex:365-368`)**: the metric space `(X ∪ Y, δ)` defined for the
non-sparsifiable disk graph `G` has constant doubling dimension (at most `4`, i.e., every closed
ball of radius `r ≥ 0` is covered by at most `16 = 2^4` closed balls of radius `r / 2`,
independently of `n` and `ε`). -/
theorem badExample_hasDoublingDimLE {n : ℕ} {ε : ℝ} {hn : 2 ≤ n} {hε₀ : 0 < ε} {hε₁ : ε < 1} :
    HasDoublingDimLE (BadExampleSpace n ε hn hε₀ hε₁) 4 := by
  classical
  rw [hasDoublingDimLE_iff]
  intro center r hr
  -- Case split on whether the closed ball `B = closedBall center r` contains any point of `Y`.
  by_cases hY : ∃ j : Fin n, BadExampleSpace.y j ∈ Metric.closedBall center r
  · -- Case a: `B` contains some `y_j ∈ Y`. Pass to `B' = closedBall y_j (2 * r)`.
    obtain ⟨j, hjB⟩ := hY
    let R : ℝ := 2 * r
    have hB_sub : Metric.closedBall center r ⊆
        Metric.closedBall (BadExampleSpace.y (hn := hn) (hε₀ := hε₀) (hε₁ := hε₁) j) R := by
      intro z hz
      rw [Metric.mem_closedBall] at hjB hz ⊢
      calc
        dist z (BadExampleSpace.y j) ≤ dist z center + dist center (BadExampleSpace.y j) :=
          dist_triangle _ _ _
        _ = dist z center + dist (BadExampleSpace.y j) center := by rw [dist_comm center]
        _ ≤ r + r := add_le_add hz hjB
        _ = R := by ring
    -- Consider the three radius regimes for `R` around `2^j * n` and `2^j * n + ε`.
    by_cases hR1 : R < (2 : ℝ) ^ (j : ℕ) * (n : ℝ)
    · -- Only `y_j` lies inside `B'`.
      refine ⟨{BadExampleSpace.y j}, by norm_num, ?_⟩
      intro z hz
      have hz' := Metric.mem_closedBall.mp (hB_sub hz)
      have hz_eq : z = BadExampleSpace.y j := by
        rcases z with ⟨a | k⟩
        · change (2 : ℝ) ^ (j : ℕ) * (n : ℝ) ≤ R at hz'
          linarith
        · by_cases hkj : k = j
          · exact BadExampleSpace.ext (congrArg Sum.inr hkj)
          · change (if k = j then 0 else (2 : ℝ) ^ max (k : ℕ) (j : ℕ) * (n : ℝ) + ε) ≤ R at hz'
            simp only [hkj, ↓reduceIte] at hz'
            have hpow : (2 : ℝ) ^ (j : ℕ) ≤ (2 : ℝ) ^ max (k : ℕ) (j : ℕ) :=
              pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
            have : (2 : ℝ) ^ (j : ℕ) * (n : ℝ) ≤ (2 : ℝ) ^ max (k : ℕ) (j : ℕ) * (n : ℝ) :=
              mul_le_mul_of_nonneg_right hpow (by positivity)
            linarith
      rw [hz_eq, Set.mem_iUnion₂]
      exact ⟨BadExampleSpace.y j, Finset.mem_singleton_self _,
        Metric.mem_closedBall_self (by linarith)⟩
    · push Not at hR1
      have hρ_X : (n : ℝ) / 4 ≤ r / 2 := by
        have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (j : ℕ) := one_le_pow₀ (by norm_num)
        have h1 : (n : ℝ) ≤ R := by nlinarith
        dsimp [R] at h1
        linarith
      obtain ⟨CX, hCX_card, hCX_cov⟩ := cover_all_X (hn := hn) (hε₀ := hε₀) (hε₁ := hε₁) hρ_X
      -- Let `y_i` be the maximal-index `Y`-point in `B'`.
      let S : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦
        BadExampleSpace.y (hn := hn) (hε₀ := hε₀) (hε₁ := hε₁) k ∈
          Metric.closedBall (BadExampleSpace.y j) R
      have hS_ne : S.Nonempty := ⟨j, by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Metric.mem_closedBall_self (by dsimp [R]; linarith)⟩
      let i : Fin n := S.max' hS_ne
      have hi_mem : i ∈ S := Finset.max'_mem S hS_ne
      have hi_le : ∀ k ∈ S, k ≤ i := fun k hk ↦ Finset.le_max' S k hk
      have hji : j ≤ i := hi_le j (by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Metric.mem_closedBall_self (by dsimp [R]; linarith))
      by_cases hR2 : R < (2 : ℝ) ^ (j : ℕ) * (n : ℝ) + ε
      · -- `B' ∩ Y = {y_j}`, so `{y_j} ∪ CX` of size `≤ 8 ≤ 16` covers `B'`.
        refine ⟨insert (BadExampleSpace.y j) CX, ?_, ?_⟩
        · have hcard : (insert (BadExampleSpace.y j) CX).card ≤ 8 :=
            (Finset.card_insert_le _ _).trans (by omega)
          calc
            ((insert (BadExampleSpace.y j) CX).card : ℝ) ≤ 8 := by exact_mod_cast hcard
            _ ≤ (2 : ℝ) ^ (4 : ℝ) := by norm_num
        · intro z hz
          have hz' := Metric.mem_closedBall.mp (hB_sub hz)
          rw [Set.mem_iUnion₂]
          rcases z with ⟨a | k⟩
          · obtain ⟨c, hcCX, hdist⟩ := hCX_cov a
            exact ⟨c, Finset.mem_insert_of_mem hcCX, Metric.mem_closedBall.mpr hdist⟩
          · have hkj : k = j := by
              by_contra hne
              change (if k = j then 0 else (2 : ℝ) ^ max (k : ℕ) (j : ℕ) * (n : ℝ) + ε) ≤ R at hz'
              simp only [hne, ↓reduceIte] at hz'
              have hpow : (2 : ℝ) ^ (j : ℕ) ≤ (2 : ℝ) ^ max (k : ℕ) (j : ℕ) :=
                pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
              have : (2 : ℝ) ^ (j : ℕ) * (n : ℝ) ≤ (2 : ℝ) ^ max (k : ℕ) (j : ℕ) * (n : ℝ) :=
                mul_le_mul_of_nonneg_right hpow (by positivity)
              linarith
            subst hkj
            exact ⟨BadExampleSpace.y k, Finset.mem_insert_self _ _,
              Metric.mem_closedBall_self (by linarith)⟩
      · push Not at hR2
        -- Here `R ≥ 2^i * n + ε` (both when `i = j` and when `i > j`).
        have hRi : (2 : ℝ) ^ (i : ℕ) * (n : ℝ) + ε ≤ R := by
          by_cases hij : i = j
          · rwa [hij]
          · have hiB : dist (BadExampleSpace.y (hn := hn) (hε₀ := hε₀) (hε₁ := hε₁) i)
                (BadExampleSpace.y j) ≤ R := by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
                Metric.mem_closedBall] at hi_mem
              exact hi_mem
            rw [badExample_dist_y_y] at hiB
            have hji_val : (j : ℕ) ≤ (i : ℕ) := Fin.le_iff_val_le_val.mp hji
            simp only [hij, ↓reduceIte, max_eq_left hji_val] at hiB
            exact hiB
        -- Cover `Y ∩ B' ⊆ {y_0, ..., y_i}` by at most `4` balls centered at `y_i, y_{i-1}, y_{i-2},
        -- y_{i-3}`.
        let c₀ : Fin n := i
        let c₁ : Fin n := ⟨(i : ℕ) - 1, by omega⟩
        let c₂ : Fin n := ⟨(i : ℕ) - 2, by omega⟩
        let c₃ : Fin n := ⟨(i : ℕ) - 3, by omega⟩
        let CY : Finset (BadExampleSpace n ε hn hε₀ hε₁) :=
          {BadExampleSpace.y c₀, BadExampleSpace.y c₁, BadExampleSpace.y c₂, BadExampleSpace.y c₃}
        have hCY_card : CY.card ≤ 4 := by
          refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
          refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
          exact (Finset.card_insert_le _ _).trans (by simp)
        refine ⟨CY ∪ CX, ?_, ?_⟩
        · have hcard : (CY ∪ CX).card ≤ 11 :=
            (Finset.card_union_le _ _).trans (by omega)
          calc
            ((CY ∪ CX).card : ℝ) ≤ 11 := by exact_mod_cast hcard
            _ ≤ (2 : ℝ) ^ (4 : ℝ) := by norm_num
        · intro z hz
          have hzB' := hB_sub hz
          rw [Set.mem_iUnion₂]
          rcases z with ⟨a | k⟩
          · obtain ⟨c, hcCX, hdist⟩ := hCX_cov a
            exact ⟨c, Finset.mem_union_right _ hcCX, Metric.mem_closedBall.mpr hdist⟩
          · have hk_mem : k ∈ S := by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
              exact hzB'
            have hki : (k : ℕ) ≤ (i : ℕ) := hi_le k hk_mem
            by_cases h0 : k = c₀
            · subst h0
              exact ⟨BadExampleSpace.y c₀, Finset.mem_union_left _ (by simp [CY]),
                Metric.mem_closedBall_self (by linarith)⟩
            · by_cases h1 : k = c₁
              · subst h1
                exact ⟨BadExampleSpace.y c₁, Finset.mem_union_left _ (by simp [CY]),
                  Metric.mem_closedBall_self (by linarith)⟩
              · by_cases h2 : k = c₂
                · subst h2
                  exact ⟨BadExampleSpace.y c₂, Finset.mem_union_left _ (by simp [CY]),
                    Metric.mem_closedBall_self (by linarith)⟩
                · refine ⟨BadExampleSpace.y c₃, Finset.mem_union_left _ (by simp [CY]), ?_⟩
                  rw [Metric.mem_closedBall]
                  change dist (BadExampleSpace.y k) (BadExampleSpace.y c₃) ≤ r / 2
                  rw [badExample_dist_y_y]
                  by_cases h3 : k = c₃
                  · simp only [h3, ↓reduceIte]; linarith
                  · simp only [h3, ↓reduceIte]
                    have hi3 : 3 ≤ (i : ℕ) := by
                      have : (k : ℕ) ≠ (i : ℕ) := fun h ↦ h0 (Fin.ext h)
                      have : (k : ℕ) ≠ (i : ℕ) - 1 := fun h ↦ h1 (Fin.ext h)
                      have : (k : ℕ) ≠ (i : ℕ) - 2 := fun h ↦ h2 (Fin.ext h)
                      have : (k : ℕ) ≠ (i : ℕ) - 3 := fun h ↦ h3 (Fin.ext h)
                      omega
                    have hkc3 : (k : ℕ) ≤ (c₃ : ℕ) := by
                      have : (k : ℕ) ≠ (i : ℕ) := fun h ↦ h0 (Fin.ext h)
                      have : (k : ℕ) ≠ (i : ℕ) - 1 := fun h ↦ h1 (Fin.ext h)
                      have : (k : ℕ) ≠ (i : ℕ) - 2 := fun h ↦ h2 (Fin.ext h)
                      dsimp [c₃]; omega
                    rw [max_eq_right hkc3]
                    have hpow_i : (2 : ℝ) ^ (i : ℕ) = 8 * (2 : ℝ) ^ ((i : ℕ) - 3) := by
                      have : (i : ℕ) = ((i : ℕ) - 3) + 3 := by omega
                      conv_lhs => rw [this, pow_add]
                      ring
                    have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((i : ℕ) - 3) :=
                      one_le_pow₀ (by norm_num)
                    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
                    have hc3_val : (c₃ : ℕ) = (i : ℕ) - 3 := rfl
                    rw [hc3_val]
                    dsimp [R] at hRi
                    nlinarith
  · -- Case b: `B` contains no point of `Y`, hence `center ∈ X` and `B ⊆ X`.
    push Not at hY
    rcases center with ⟨m | j⟩
    · obtain ⟨CX, hCX_card, hCX_cov⟩ :=
        cover_X_ball (hn := hn) (hε₀ := hε₀) (hε₁ := hε₁) m hr
      refine ⟨CX, ?_, ?_⟩
      · calc
          (CX.card : ℝ) ≤ 3 := by exact_mod_cast hCX_card
          _ ≤ (2 : ℝ) ^ (4 : ℝ) := by norm_num
      · intro z hz
        rcases z with ⟨a | k⟩
        · obtain ⟨c, hcCX, hdist⟩ := hCX_cov a (Metric.mem_closedBall.mp hz)
          rw [Set.mem_iUnion₂]
          exact ⟨c, hcCX, Metric.mem_closedBall.mpr hdist⟩
        · exact absurd hz (hY k)
    · exact absurd (Metric.mem_closedBall_self hr) (hY j)

end Papers.arxiv_0912_2815
