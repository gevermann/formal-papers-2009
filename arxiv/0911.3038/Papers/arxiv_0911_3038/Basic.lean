module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daan van Berkel, "On a curious property of
   3435", arXiv:0911.3038 (v1), https://arxiv.org/abs/0911.3038. Original paper copyright (c)
   2009 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Perm.Basic

/-!
# Munchausen Numbers: Definitions, Digit API, and the Base-10 Example `3435`

This module defines the base-$b$ digit self-power sum $\theta_b(n)$ and the predicate
`IsMunchausen b n` ("$n$ is a Munchausen number in base $b$") on canonical Mathlib `Nat.digits`,
establishes a complete `@[simp]` / `Decidable` / `Nat.ofDigits` API, and verifies the motivating
identities $1 = 1^1$ and $3435 = 3^3 + 4^4 + 3^3 + 5^5$.

## Main declarations

* `Papers.«arxiv-0911.3038».munchausenSum`: the digit self-power sum
  $\theta_b(n) = \sum_{i=0}^{m-1} c_i^{c_i}$ for the base-$b$ representation
  $n = [c_{m-1}, \ldots, c_0]_b$ with $0^0 = 1$ (and $0 = [0]_b$, so $\theta_b(0) = 1$).
* `Papers.«arxiv-0911.3038».munchausenSum_eq_of_ofDigits`: agreement of `munchausenSum b` with the
  digit self-power sum of any canonical base-$b$ digit list `L` (`Nat.ofDigits b L = n`).
* `Papers.«arxiv-0911.3038».IsMunchausen`: predicate asserting `2 ≤ b ∧ n = munchausenSum b n`.
* `Papers.«arxiv-0911.3038».isMunchausen_one`, `Papers.«arxiv-0911.3038».isMunchausen_3435`:
  verification that `1` is a Munchausen number in every base `b ≥ 2` and `3435` is a Munchausen
  number in base `10`.

## Source correspondence

* `content/introduction.tex:18-20`: $3435 = 3^3 + 4^4 + 3^3 + 5^5$
  (`eq_selfPow_3435`).
* `content/property.tex:2-19`: definition of $\theta_b$, the
  $0^0 = 1$ convention, Munchausen numbers (`munchausenSum`, `IsMunchausen`), and $3435$ in base
  $10$ (`isMunchausen_3435`).
-/

public section

namespace Papers.arxiv_0911_3038

/-! ### Base-`b` Digit Self-Power Sum `θ_b` -/

/-- The Munchausen digit self-power sum $\theta_b(n) = \sum_{i=0}^{m-1} c_i^{c_i}$ of `n` in base
`b` under the convention `0 ^ 0 = 1`. In positional base-`b` notation without superfluous leading
zeros, `0` is written `[0]_b` (`θ_b(0) = 0 ^ 0 = 1`), while every positive integer `n > 0` has
canonical little-endian digit list `Nat.digits b n`. -/
def munchausenSum (b n : ℕ) : ℕ :=
  if n = 0 then 1 else ((Nat.digits b n).map fun d ↦ d ^ d).sum

/-- Definitional expansion of `munchausenSum`. -/
theorem munchausenSum_def (b n : ℕ) :
    munchausenSum b n = if n = 0 then 1 else ((Nat.digits b n).map fun d ↦ d ^ d).sum := by rfl

/-- At `n = 0`, `munchausenSum b 0 = 1` (corresponding to `0 = [0]_b` and `0 ^ 0 = 1`). -/
@[simp]
theorem munchausenSum_zero (b : ℕ) : munchausenSum b 0 = 1 := by rfl

/-- For `0 < n`, `munchausenSum b n` is the sum of `d ^ d` over `Nat.digits b n`. -/
theorem munchausenSum_of_pos {b n : ℕ} (hn : 0 < n) :
    munchausenSum b n = ((Nat.digits b n).map fun d ↦ d ^ d).sum := by
  simp [munchausenSum, hn.ne']

/-- For `n ≠ 0`, `munchausenSum b n` is the sum of `d ^ d` over `Nat.digits b n`. -/
theorem munchausenSum_of_ne_zero {b n : ℕ} (hn : n ≠ 0) :
    munchausenSum b n = ((Nat.digits b n).map fun d ↦ d ^ d).sum := by
  simp [munchausenSum, hn]

/-- In every base `b`, `munchausenSum b 1 = 1`. -/
@[simp]
theorem munchausenSum_one (b : ℕ) : munchausenSum b 1 = 1 := by
  rcases Nat.lt_trichotomy b 1 with hb0 | rfl | hb1
  · have hb : b = 0 := by omega
    subst hb
    simp [munchausenSum]
  · simp [munchausenSum]
  · rw [munchausenSum_of_pos Nat.one_pos, Nat.digits_of_lt b 1 one_ne_zero hb1]
    simp

/-- For `n < b`, `munchausenSum b n = n ^ n`. -/
@[simp]
theorem munchausenSum_of_lt {b n : ℕ} (hnb : n < b) :
    munchausenSum b n = n ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [munchausenSum_of_pos hn, Nat.digits_of_lt b n hn.ne' hnb]
    simp

/-- Recurrence for `munchausenSum` under appending a low-order base-`b` digit `x < b` to `y > 0`. -/
theorem munchausenSum_add_mul {b x y : ℕ} (hb : 1 < b) (hxb : x < b) (hy : 0 < y) :
    munchausenSum b (x + b * y) = x ^ x + munchausenSum b y := by
  have hpos : 0 < x + b * y := Nat.add_pos_right x (Nat.mul_pos (by omega) hy)
  rw [munchausenSum_of_pos hpos, Nat.digits_add b hb x y hxb (Or.inr hy.ne'),
    munchausenSum_of_pos hy]
  simp

/-- Indexed sum form of `munchausenSum b n` for `0 < n`. -/
theorem munchausenSum_eq_sum_digits {b n : ℕ} (hn : 0 < n) :
    munchausenSum b n =
      ∑ i : Fin (Nat.digits b n).length,
        (Nat.digits b n)[i.1] ^ (Nat.digits b n)[i.1] := by
  rw [munchausenSum_of_pos hn, ← List.ofFn_getElem_eq_map, Fin.sum_ofFn]

/-- For `2 ≤ b` and any canonical little-endian base-`b` digit list `L` (`[0]` for `0`, or
nonempty with nonzero most-significant digit for positive values),
`munchausenSum b (Nat.ofDigits b L)` equals the sum of `d ^ d` over `L`. -/
theorem munchausenSum_eq_of_ofDigits {b : ℕ} (hb : 2 ≤ b) {L : List ℕ} (hne : L ≠ [])
    (hlt : ∀ d ∈ L, d < b) (hlast : L = [0] ∨ L.getLast hne ≠ 0) :
    munchausenSum b (Nat.ofDigits b L) = (L.map fun d ↦ d ^ d).sum := by
  rcases hlast with rfl | hnz
  · simp
  · have hdig : Nat.digits b (Nat.ofDigits b L) = L :=
      Nat.digits_ofDigits b (by omega) L hlt (fun _ ↦ hnz)
    have hpos : 0 < Nat.ofDigits b L := by
      by_contra h0
      have heq : Nat.ofDigits b L = 0 := by omega
      rw [heq, Nat.digits_zero] at hdig
      exact hne hdig.symm
    rw [munchausenSum_of_pos hpos, hdig]

/-- If two positive natural numbers have the same multiset of base-`b` digits, their
`munchausenSum` values coincide. -/
theorem munchausenSum_eq_of_perm_digits {b m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hperm : (Nat.digits b m).Perm (Nat.digits b n)) :
    munchausenSum b m = munchausenSum b n := by
  rw [munchausenSum_of_pos hm, munchausenSum_of_pos hn]
  exact (hperm.map fun d ↦ d ^ d).sum_eq

/-! ### Munchausen Numbers -/

/-- A natural number `n` is a *Munchausen number in base `b`* if `2 ≤ b` and `n = θ_b(n)`. -/
def IsMunchausen (b n : ℕ) : Prop :=
  2 ≤ b ∧ n = munchausenSum b n

/-- Definitional expansion of `IsMunchausen`. -/
theorem isMunchausen_def (b n : ℕ) :
    IsMunchausen b n = (2 ≤ b ∧ n = munchausenSum b n) := by rfl

/-- Logical characterization of `IsMunchausen`. -/
@[simp]
theorem isMunchausen_iff {b n : ℕ} :
    IsMunchausen b n ↔ 2 ≤ b ∧ n = munchausenSum b n := by rfl

/-- Decidability of `IsMunchausen b n`. -/
instance instDecidableIsMunchausen (b n : ℕ) : Decidable (IsMunchausen b n) :=
  inferInstanceAs (Decidable (2 ≤ b ∧ n = munchausenSum b n))

/-- Every Munchausen number has base `2 ≤ b`. -/
theorem IsMunchausen.two_le {b n : ℕ} (h : IsMunchausen b n) : 2 ≤ b := h.1

/-- Every Munchausen number satisfies `n = munchausenSum b n`. -/
theorem IsMunchausen.eq_munchausenSum {b n : ℕ} (h : IsMunchausen b n) :
    n = munchausenSum b n := h.2

/-- No natural number is a Munchausen number in degenerate bases `b < 2`. -/
theorem not_isMunchausen_of_lt_two {b : ℕ} (hb : b < 2) (n : ℕ) : ¬ IsMunchausen b n := by
  rw [isMunchausen_iff]
  omega

/-- Zero is not a Munchausen number in any base `b`. -/
theorem not_isMunchausen_zero (b : ℕ) : ¬ IsMunchausen b 0 := by
  simp [isMunchausen_iff]

/-- Every Munchausen number is strictly positive (`1 ≤ n`). -/
theorem IsMunchausen.pos {b n : ℕ} (h : IsMunchausen b n) : 0 < n := by
  by_contra h0
  have heq : n = 0 := by omega
  subst heq
  exact not_isMunchausen_zero b h

/-- `1` is a Munchausen number in every base `b ≥ 2`. -/
theorem isMunchausen_one {b : ℕ} (hb : 2 ≤ b) : IsMunchausen b 1 :=
  ⟨hb, (munchausenSum_one b).symm⟩

/-! ### Base-10 Motivating Identity `3435 = 3^3 + 4^4 + 3^3 + 5^5` -/

/-- The little-endian decimal digit list of `3435` is `[5, 3, 4, 3]`. -/
theorem digits_ten_3435 : Nat.digits 10 3435 = [5, 3, 4, 3] := by
  rw [Nat.digits_add_two_add_one]
  norm_num [Nat.digits_add_two_add_one]

/-- The self-power identity `3435 = 3^3 + 4^4 + 3^3 + 5^5`. -/
theorem eq_selfPow_3435 : 3435 = 3 ^ 3 + 4 ^ 4 + 3 ^ 3 + 5 ^ 5 := by norm_num

/-- `3435` is a Munchausen number in base `10`. -/
theorem isMunchausen_3435 : IsMunchausen 10 3435 := by
  rw [isMunchausen_iff, munchausenSum_of_pos (by decide), digits_ten_3435]
  norm_num

end Papers.arxiv_0911_3038
