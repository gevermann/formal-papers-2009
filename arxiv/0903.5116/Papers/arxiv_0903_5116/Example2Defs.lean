module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shen Jun, Wu Junde, "Remarks on the
   sequential effect algebras", arXiv:0903.5116 (v1), https://arxiv.org/abs/0903.5116v1, DOI:
   https://doi.org/10.1016/S0034-4877(09)90015-5. Original paper copyright (c) 2009 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

import Mathlib.Algebra.Order.Ring.Int

/-!
# Carrier and Operations for Example 2 (`E₀`) of `arXiv:0903.5116v1`

This module defines the carrier `Papers.arxiv_0903_5116.Example2SEA` and the partial orthogonal
addition (`oadd`), orthosupplementation (`ocompl`), and sequential product (`sprod`) for
Example 2 in Section 3 of Shen Jun and Wu Junde, *"Remarks on the sequential effect algebras"*
(`arXiv:0903.5116v1`, `main.tex:340–390`).

## Main declarations

- `Papers.arxiv_0903_5116.Example2SEA`: inductive carrier
  $\{0, 1, a_{n,m}, b_{n,m} \mid n, m \in \mathbb{N},\, m \le n_0 - 1,\, n^2 + m^2 \neq 0\}$ for
  $n_0 \ge 2$.
- `Papers.arxiv_0903_5116.Example2SEA.instDecidableEq`: decidable equality on `Example2SEA`.
- `Papers.arxiv_0903_5116.Example2SEA.oadd`, `Papers.arxiv_0903_5116.Example2SEA.ocompl`,
  `Papers.arxiv_0903_5116.Example2SEA.sprod`: explicit partial orthogonal addition,
  orthosupplementation, and sequential product together with their case evaluation lemmas.

## Source correspondence

Corresponds to the definition of $E_0$, $\oplus$, and $\circ$ in Section 3, Example 2
(`main.tex:340–390`).
-/

public section

namespace Papers.arxiv_0903_5116

/-- Carrier of the sequential effect algebra `E₀` for `n₀ ≥ 2`:
`{0, 1, a_{n,m}, b_{n,m} | n, m ∈ ℕ, m ≤ n₀ - 1, n^2 + m^2 ≠ 0}`. -/
inductive Example2SEA (n₀ : ℕ) (hn₀ : 2 ≤ n₀) : Type where
  /-- Bottom element `0`. -/
  | zero : Example2SEA n₀ hn₀
  /-- Top element `1`. -/
  | one : Example2SEA n₀ hn₀
  /-- Lower-cone element `a_{n,m}`. -/
  | a (n m : ℕ) (hm : m ≤ n₀ - 1) (hnm : n ^ 2 + m ^ 2 ≠ 0) : Example2SEA n₀ hn₀
  /-- Upper-cone element `b_{n,m}` (orthocomplement of `a_{n,m}`). -/
  | b (n m : ℕ) (hm : m ≤ n₀ - 1) (hnm : n ^ 2 + m ^ 2 ≠ 0) : Example2SEA n₀ hn₀

namespace Example2SEA

/-- Decidable equality on `Example2SEA n₀ hn₀`. -/
instance instDecidableEq (n₀ : ℕ) (hn₀ : 2 ≤ n₀) : DecidableEq (Example2SEA n₀ hn₀)
  | .zero, .zero => isTrue rfl
  | .zero, .one | .zero, .a _ _ _ _ | .zero, .b _ _ _ _ => isFalse (fun h ↦ by cases h)
  | .one, .one => isTrue rfl
  | .one, .zero | .one, .a _ _ _ _ | .one, .b _ _ _ _ => isFalse (fun h ↦ by cases h)
  | .a _ _ _ _, .zero | .a _ _ _ _, .one | .a _ _ _ _, .b _ _ _ _ =>
    isFalse (fun h ↦ by cases h)
  | .b _ _ _ _, .zero | .b _ _ _ _, .one | .b _ _ _ _, .a _ _ _ _ =>
    isFalse (fun h ↦ by cases h)
  | .a n m _ _, .a r s _ _ =>
    if h : n = r ∧ m = s then
      isTrue (by obtain ⟨rfl, rfl⟩ := h; rfl)
    else
      isFalse (fun heq ↦ by cases heq; exact h ⟨rfl, rfl⟩)
  | .b n m _ _, .b r s _ _ =>
    if h : n = r ∧ m = s then
      isTrue (by obtain ⟨rfl, rfl⟩ := h; rfl)
    else
      isFalse (fun heq ↦ by cases heq; exact h ⟨rfl, rfl⟩)

section Operations

variable {n₀ : ℕ} {hn₀ : 2 ≤ n₀}

/-- Partial orthogonal addition on `Example2SEA n₀ hn₀`. -/
def oadd : Example2SEA n₀ hn₀ → Example2SEA n₀ hn₀ → Option (Example2SEA n₀ hn₀)
  | .zero, x => some x
  | x, .zero => some x
  | .one, _ => none
  | _, .one => none
  | .a n m _ hnm, .a r s _ _ =>
    if h : m + s < n₀ then
      some (.a (n + r) (m + s) (by omega)
        (by rw [ne_eq, Nat.add_eq_zero_iff, sq_eq_zero_iff, sq_eq_zero_iff] at hnm ⊢; omega))
    else
      some (.a (n + r + n₀) (m + s - n₀) (by omega)
        (by rw [ne_eq, Nat.add_eq_zero_iff, sq_eq_zero_iff, sq_eq_zero_iff]; omega))
  | .a n m _ _, .b r s _ _ =>
    if h1 : n = r ∧ m = s then
      some .one
    else if h2 : n ≤ r ∧ m ≤ s then
      some (.b (r - n) (s - m) (by omega)
        (by rw [ne_eq, Nat.add_eq_zero_iff, sq_eq_zero_iff, sq_eq_zero_iff]; omega))
    else if h3 : n + n₀ ≤ r ∧ s < m then
      some (.b (r - n - n₀) (s + n₀ - m) (by omega)
        (by rw [ne_eq, Nat.add_eq_zero_iff, sq_eq_zero_iff, sq_eq_zero_iff]; omega))
    else
      none
  | .b r s _ _, .a n m _ _ =>
    if h1 : n = r ∧ m = s then
      some .one
    else if h2 : n ≤ r ∧ m ≤ s then
      some (.b (r - n) (s - m) (by omega)
        (by rw [ne_eq, Nat.add_eq_zero_iff, sq_eq_zero_iff, sq_eq_zero_iff]; omega))
    else if h3 : n + n₀ ≤ r ∧ s < m then
      some (.b (r - n - n₀) (s + n₀ - m) (by omega)
        (by rw [ne_eq, Nat.add_eq_zero_iff, sq_eq_zero_iff, sq_eq_zero_iff]; omega))
    else
      none
  | .b _ _ _ _, .b _ _ _ _ => none

/-- Orthosupplementation on `Example2SEA n₀ hn₀`. -/
def ocompl : Example2SEA n₀ hn₀ → Example2SEA n₀ hn₀
  | .zero => .one
  | .one => .zero
  | .a n m hm hnm => .b n m hm hnm
  | .b n m hm hnm => .a n m hm hnm

/-- Sequential product on `Example2SEA n₀ hn₀`. -/
def sprod : Example2SEA n₀ hn₀ → Example2SEA n₀ hn₀ → Example2SEA n₀ hn₀
  | .zero, _ => .zero
  | _, .zero => .zero
  | .one, x => x
  | x, .one => x
  | .a _ _ _ _, .a _ _ _ _ => .zero
  | .a n m hm hnm, .b _ _ _ _ => .a n m hm hnm
  | .b _ _ _ _, .a r s hr hrs => .a r s hr hrs
  | .b n m _ hnm, .b r s _ _ =>
    if h : m + s < n₀ then
      .b (n + r) (m + s) (by omega)
        (by rw [ne_eq, Nat.add_eq_zero_iff, sq_eq_zero_iff, sq_eq_zero_iff] at hnm ⊢; omega)
    else
      .b (n + r + n₀) (m + s - n₀) (by omega)
        (by rw [ne_eq, Nat.add_eq_zero_iff, sq_eq_zero_iff, sq_eq_zero_iff]; omega)

/-- Left identity law for `Example2SEA.oadd` on the constructor `.zero`. -/
theorem oadd_zero_left_cons (x : Example2SEA n₀ hn₀) : oadd .zero x = some x := by
  cases x <;> rfl

/-- Right identity law for `Example2SEA.oadd` on the constructor `.zero`. -/
theorem oadd_zero_right_cons (x : Example2SEA n₀ hn₀) : oadd x .zero = some x := by
  cases x <;> rfl

/-- Partial addition of `.one` with `.one` is undefined in `Example2SEA`. -/
theorem oadd_one_one_cons : oadd (.one : Example2SEA n₀ hn₀) .one = none := by rfl

/-- Partial addition of `.one` with `a_{n,m}` is undefined in `Example2SEA`. -/
theorem oadd_one_a_cons {n m : ℕ} (hm : m ≤ n₀ - 1) (hnm : n ^ 2 + m ^ 2 ≠ 0) :
    oadd (.one : Example2SEA n₀ hn₀) (.a n m hm hnm) = none := by rfl

/-- Partial addition of `.one` with `b_{n,m}` is undefined in `Example2SEA`. -/
theorem oadd_one_b_cons {n m : ℕ} (hm : m ≤ n₀ - 1) (hnm : n ^ 2 + m ^ 2 ≠ 0) :
    oadd (.one : Example2SEA n₀ hn₀) (.b n m hm hnm) = none := by rfl

/-- Partial addition of `a_{n,m}` with `.one` is undefined in `Example2SEA`. -/
theorem oadd_a_one_cons {n m : ℕ} (hm : m ≤ n₀ - 1) (hnm : n ^ 2 + m ^ 2 ≠ 0) :
    oadd (.a n m hm hnm : Example2SEA n₀ hn₀) .one = none := by rfl

/-- Partial addition of `b_{n,m}` with `.one` is undefined in `Example2SEA`. -/
theorem oadd_b_one_cons {n m : ℕ} (hm : m ≤ n₀ - 1) (hnm : n ^ 2 + m ^ 2 ≠ 0) :
    oadd (.b n m hm hnm : Example2SEA n₀ hn₀) .one = none := by rfl

/-- Partial addition of `a_{n,m}` and `a_{r,s}` when `m + s < n₀`. -/
theorem oadd_a_a_of_lt {n m r s : ℕ} (hm : m ≤ n₀ - 1) (hnm : n ^ 2 + m ^ 2 ≠ 0)
    (hs : s ≤ n₀ - 1) (hrs : r ^ 2 + s ^ 2 ≠ 0) (h : m + s < n₀) :
    oadd (.a n m hm hnm : Example2SEA n₀ hn₀) (.a r s hs hrs) =
      some (.a (n + r) (m + s) (by omega)
        (by rw [ne_eq, Nat.add_eq_zero_iff, sq_eq_zero_iff, sq_eq_zero_iff] at hnm ⊢; omega)) := by
  change (if h' : m + s < n₀ then _ else _) = _
  rw [dite_eq_left h]

/-- Partial addition of `a_{n,m}` and `a_{r,s}` when `n₀ ≤ m + s`. -/
theorem oadd_a_a_of_le {n m r s : ℕ} (hm : m ≤ n₀ - 1) (hnm : n ^ 2 + m ^ 2 ≠ 0)
    (hs : s ≤ n₀ - 1) (hrs : r ^ 2 + s ^ 2 ≠ 0) (h : n₀ ≤ m + s) :
    oadd (.a n m hm hnm : Example2SEA n₀ hn₀) (.a r s hs hrs) =
      some (.a (n + r + n₀) (m + s - n₀) (by omega)
        (by rw [ne_eq, Nat.add_eq_zero_iff, sq_eq_zero_iff, sq_eq_zero_iff]; omega)) := by
  change (if h' : m + s < n₀ then _ else _) = _
  rw [dite_eq_right (by omega : ¬ m + s < n₀)]

/-- Partial addition of `a_{n,m}` with its dual `b_{n,m}` equals `some .one`. -/
theorem oadd_a_b_self_cons {n m : ℕ} (hm : m ≤ n₀ - 1) (hnm : n ^ 2 + m ^ 2 ≠ 0) :
    oadd (.a n m hm hnm : Example2SEA n₀ hn₀) (.b n m hm hnm) = some .one := by
  change (if h : n = n ∧ m = m then (some Example2SEA.one : Option (Example2SEA n₀ hn₀)) else _) =
    some .one
  rw [dite_eq_left ⟨rfl, rfl⟩]

/-- Partial addition of `a_{n,m}` and `b_{r,s}` when `n ≤ r`, `m ≤ s`, and
`(r - n)^2 + (s - m)^2 ≠ 0`. -/
theorem oadd_a_b_of_le {n m r s : ℕ} (hm : m ≤ n₀ - 1) (hnm : n ^ 2 + m ^ 2 ≠ 0)
    (hs : s ≤ n₀ - 1) (hrs : r ^ 2 + s ^ 2 ≠ 0)
    (hnr : n ≤ r) (hms : m ≤ s) (hneq : (r - n) ^ 2 + (s - m) ^ 2 ≠ 0) :
    oadd (.a n m hm hnm : Example2SEA n₀ hn₀) (.b r s hs hrs) =
      some (.b (r - n) (s - m) (by omega) hneq) := by
  have h1 : ¬ (n = r ∧ m = s) := by
    rintro ⟨rfl, rfl⟩
    exact hneq (by simp)
  change (if h : n = r ∧ m = s then _ else if h' : n ≤ r ∧ m ≤ s then _ else _) = _
  rw [dite_eq_right h1, dite_eq_left ⟨hnr, hms⟩]

/-- Partial addition of `a_{n,m}` and `b_{r,s}` when `n + n₀ ≤ r` and `s < m`. -/
theorem oadd_a_b_of_gt {n m r s : ℕ} (hm : m ≤ n₀ - 1) (hnm : n ^ 2 + m ^ 2 ≠ 0)
    (hs : s ≤ n₀ - 1) (hrs : r ^ 2 + s ^ 2 ≠ 0)
    (hnr : n + n₀ ≤ r) (hsm : s < m) :
    oadd (.a n m hm hnm : Example2SEA n₀ hn₀) (.b r s hs hrs) =
      some (.b (r - n - n₀) (s + n₀ - m) (by omega)
        (by rw [ne_eq, Nat.add_eq_zero_iff, sq_eq_zero_iff, sq_eq_zero_iff]; omega)) := by
  have h1 : ¬ (n = r ∧ m = s) := by omega
  have h2 : ¬ (n ≤ r ∧ m ≤ s) := by omega
  change (if h : n = r ∧ m = s then _ else if h' : n ≤ r ∧ m ≤ s then _ else
    if h'' : n + n₀ ≤ r ∧ s < m then _ else none) = _
  rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left ⟨hnr, hsm⟩]

/-- Partial addition of `a_{n,m}` and `b_{r,s}` is undefined outside the three defined cases. -/
theorem oadd_a_b_none {n m r s : ℕ} (hm : m ≤ n₀ - 1) (hnm : n ^ 2 + m ^ 2 ≠ 0)
    (hs : s ≤ n₀ - 1) (hrs : r ^ 2 + s ^ 2 ≠ 0)
    (h1 : ¬ (n = r ∧ m = s)) (h2 : ¬ (n ≤ r ∧ m ≤ s)) (h3 : ¬ (n + n₀ ≤ r ∧ s < m)) :
    oadd (.a n m hm hnm : Example2SEA n₀ hn₀) (.b r s hs hrs) = none := by
  change (if h : n = r ∧ m = s then _ else if h' : n ≤ r ∧ m ≤ s then _ else
    if h'' : n + n₀ ≤ r ∧ s < m then _ else none) = none
  rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3]

/-- Symmetry reduction for `oadd` of `b_{r,s}` with `a_{n,m}`. -/
theorem oadd_b_a_eq {n m r s : ℕ} (hm : m ≤ n₀ - 1) (hnm : n ^ 2 + m ^ 2 ≠ 0)
    (hs : s ≤ n₀ - 1) (hrs : r ^ 2 + s ^ 2 ≠ 0) :
    oadd (.b r s hs hrs : Example2SEA n₀ hn₀) (.a n m hm hnm) =
      oadd (.a n m hm hnm) (.b r s hs hrs) := by rfl

/-- Partial addition of `b_{n,m}` with its dual `a_{n,m}` equals `some .one`. -/
theorem oadd_b_a_self_cons {n m : ℕ} (hm : m ≤ n₀ - 1) (hnm : n ^ 2 + m ^ 2 ≠ 0) :
    oadd (.b n m hm hnm : Example2SEA n₀ hn₀) (.a n m hm hnm) = some .one :=
  oadd_a_b_self_cons hm hnm

/-- Partial addition of `b_{n,m}` and `b_{r,s}` is always undefined in `Example2SEA`. -/
theorem oadd_b_b {n m r s : ℕ} (hm : m ≤ n₀ - 1) (hnm : n ^ 2 + m ^ 2 ≠ 0)
    (hs : s ≤ n₀ - 1) (hrs : r ^ 2 + s ^ 2 ≠ 0) :
    oadd (.b n m hm hnm : Example2SEA n₀ hn₀) (.b r s hs hrs) = none := by rfl

/-- Orthocomplement of `.zero` is `.one`. -/
theorem ocompl_zero_cons : ocompl (.zero : Example2SEA n₀ hn₀) = .one := by rfl

/-- Orthocomplement of `.one` is `.zero`. -/
theorem ocompl_one_cons : ocompl (.one : Example2SEA n₀ hn₀) = .zero := by rfl

/-- Orthocomplement of `a_{n,m}` is `b_{n,m}`. -/
theorem ocompl_a_cons {n m : ℕ} (hm : m ≤ n₀ - 1) (hnm : n ^ 2 + m ^ 2 ≠ 0) :
    ocompl (.a n m hm hnm : Example2SEA n₀ hn₀) = .b n m hm hnm := by rfl

/-- Orthocomplement of `b_{n,m}` is `a_{n,m}`. -/
theorem ocompl_b_cons {n m : ℕ} (hm : m ≤ n₀ - 1) (hnm : n ^ 2 + m ^ 2 ≠ 0) :
    ocompl (.b n m hm hnm : Example2SEA n₀ hn₀) = .a n m hm hnm := by rfl

/-- Left zero annihilation for `Example2SEA.sprod` on `.zero`. -/
theorem sprod_zero_left_cons (x : Example2SEA n₀ hn₀) : sprod .zero x = .zero := by
  cases x <;> rfl

/-- Right zero annihilation for `Example2SEA.sprod` on `.zero`. -/
theorem sprod_zero_right_cons (x : Example2SEA n₀ hn₀) : sprod x .zero = .zero := by
  cases x <;> rfl

/-- Left identity law for `Example2SEA.sprod` on `.one`. -/
theorem sprod_one_left_cons (x : Example2SEA n₀ hn₀) : sprod .one x = x := by
  cases x <;> rfl

/-- Right identity law for `Example2SEA.sprod` on `.one`. -/
theorem sprod_one_right_cons (x : Example2SEA n₀ hn₀) : sprod x .one = x := by
  cases x <;> rfl

/-- Sequential product of two `a`-elements is `.zero`. -/
theorem sprod_a_a_cons {n m r s : ℕ} (hm : m ≤ n₀ - 1) (hnm : n ^ 2 + m ^ 2 ≠ 0)
    (hs : s ≤ n₀ - 1) (hrs : r ^ 2 + s ^ 2 ≠ 0) :
    sprod (.a n m hm hnm : Example2SEA n₀ hn₀) (.a r s hs hrs) = .zero := by rfl

/-- Sequential product of `a_{n,m}` with `b_{r,s}` is `a_{n,m}`. -/
theorem sprod_a_b {n m r s : ℕ} (hm : m ≤ n₀ - 1) (hnm : n ^ 2 + m ^ 2 ≠ 0)
    (hs : s ≤ n₀ - 1) (hrs : r ^ 2 + s ^ 2 ≠ 0) :
    sprod (.a n m hm hnm : Example2SEA n₀ hn₀) (.b r s hs hrs) = .a n m hm hnm := by rfl

/-- Sequential product of `b_{r,s}` with `a_{n,m}` is `a_{n,m}`. -/
theorem sprod_b_a {n m r s : ℕ} (hm : m ≤ n₀ - 1) (hnm : n ^ 2 + m ^ 2 ≠ 0)
    (hs : s ≤ n₀ - 1) (hrs : r ^ 2 + s ^ 2 ≠ 0) :
    sprod (.b r s hs hrs : Example2SEA n₀ hn₀) (.a n m hm hnm) = .a n m hm hnm := by rfl

/-- Sequential product of `b_{n,m}` and `b_{r,s}` when `m + s < n₀`. -/
theorem sprod_b_b_of_lt {n m r s : ℕ} (hm : m ≤ n₀ - 1) (hnm : n ^ 2 + m ^ 2 ≠ 0)
    (hs : s ≤ n₀ - 1) (hrs : r ^ 2 + s ^ 2 ≠ 0) (h : m + s < n₀) :
    sprod (.b n m hm hnm : Example2SEA n₀ hn₀) (.b r s hs hrs) =
      .b (n + r) (m + s) (by omega)
        (by rw [ne_eq, Nat.add_eq_zero_iff, sq_eq_zero_iff, sq_eq_zero_iff] at hnm ⊢; omega) := by
  change (if h' : m + s < n₀ then _ else _) = _
  rw [dite_eq_left h]

/-- Sequential product of `b_{n,m}` and `b_{r,s}` when `n₀ ≤ m + s`. -/
theorem sprod_b_b_of_le {n m r s : ℕ} (hm : m ≤ n₀ - 1) (hnm : n ^ 2 + m ^ 2 ≠ 0)
    (hs : s ≤ n₀ - 1) (hrs : r ^ 2 + s ^ 2 ≠ 0) (h : n₀ ≤ m + s) :
    sprod (.b n m hm hnm : Example2SEA n₀ hn₀) (.b r s hs hrs) =
      .b (n + r + n₀) (m + s - n₀) (by omega)
        (by rw [ne_eq, Nat.add_eq_zero_iff, sq_eq_zero_iff, sq_eq_zero_iff]; omega) := by
  change (if h' : m + s < n₀ then _ else _) = _
  rw [dite_eq_right (by omega : ¬ m + s < n₀)]

end Operations

end Example2SEA

end Papers.arxiv_0903_5116

end
