module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habib Muzaffar, Konstantine Zelator,
   "Pythagorean Triangles with Repeated Digits -- Different Bases", arXiv:0908.3866 (v1),
   https://arxiv.org/abs/0908.3866. Original paper copyright (c) 2009 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.PythagoreanTriples
public import PaperLib.Data.Nat.Repdigit

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Definitions, Remarks, and Parametric Classification for Repeated-Digit Pythagorean Triangles

This module establishes the core definitions, basic inequalities, uniqueness/non-primitivity
remarks, and positive-integer parametric classification of Pythagorean triples used throughout
Muzaffar and Zelator (`arXiv:0908.3866v1`).

## Main declarations

* `Papers.«arxiv-0908.3866».repdigit`: the base-`b` repeated-digit integer
  `d_{k,b} = d * repunit b k` having `k` digits all equal to `d`.
* `Papers.«arxiv-0908.3866».IsType1Triangle`: `T₁(k,b,d)` — a Pythagorean triangle with `b ≥ 3`,
  `2 ≤ d ≤ b - 1`, `k ≥ 2`, one leg of length `d ^ k`, and hypotenuse of length `d_{k,b}`.
* `Papers.«arxiv-0908.3866».IsType2Triangle`: `T₂(k,b,d)` — a Pythagorean triangle with `b ≥ 3`,
  `2 ≤ d ≤ b - 1`, `k ≥ 2`, one leg of length `d ^ k`, and the other leg of length `d_{k,b}`.
* `Papers.«arxiv-0908.3866».zerger_triple_isType1Triangle`: verification that `(216, 630, 666)`
  realizes `T₁(3, 10, 6)`.
* `Papers.«arxiv-0908.3866».pythagoreanTriple_ne_one`,
  `Papers.«arxiv-0908.3866».pythagoreanTriple_leg_ne`,
  `Papers.«arxiv-0908.3866».pythagoreanTriple_leg_unique`,
  `Papers.«arxiv-0908.3866».pythagoreanTriple_hyp_unique`: non-unit side, non-isosceles, and
  two-side determination properties of positive Pythagorean triples.
* `Papers.«arxiv-0908.3866».pythagoreanTriple_pos_classification`: positive-integer parametric
  representation `(a, b, c) = (δ(m² - n²), δ(2mn), δ(m² + n²))` (up to swapping `a` and `b`)
  with `δ ≥ 1`, `m > n ≥ 1`, `Nat.Coprime m n`, and `m + n` odd.

## Source correspondence

* `main.tex` (`arXiv:0908.3866v1`):
  * Section 1 (lines 27–29, 48–49) — `zerger_triple_isType1Triangle`,
    `IsType1Triangle.not_coprime_sides`, `IsType2Triangle.not_coprime_sides`
  * Section 2 Notation (`d_{k,b}`, lines 73–85) — `repdigit`, `repdigit_def`, `repdigit_two`,
    `repdigit_eq_geomSum`, `repdigit_eq_pow_sub_one_div`, `repdigit_eq_ofDigits`, `pow_lt_repdigit`
  * Section 2 Definition 2 (`T₁(k,b,d)` and `T₂(k,b,d)`, lines 89–103) — `IsType1Triangle`,
    `IsType2Triangle`
  * Section 2 Remarks 1 & 2 (lines 110–120) — `pythagoreanTriple_ne_one`,
    `pythagoreanTriple_leg_ne`, `pythagoreanTriple_leg_unique`, `pythagoreanTriple_hyp_unique`
  * Section 4 Equation (1) (lines 149–154) — `pythagoreanTriple_pos_classification`
-/

@[expose] public section

namespace Papers.arxiv_0908_3866

/-! ### Base-`b` Repeated-Digit Notation `d_{k,b}` -/

/-- The natural number `d_{k,b}` whose base-`b` expansion consists of `k` digits equal to `d`,
defined as `d * Nat.repunit b k`. -/
def repdigit (b d k : ℕ) : ℕ :=
  d * Nat.repunit b k

/-- Definitional expansion of `repdigit`. -/
theorem repdigit_def (b d k : ℕ) : repdigit b d k = d * Nat.repunit b k :=
  rfl

/-- For `k = 0`, `repdigit b d 0 = 0`. -/
@[simp, grind =]
theorem repdigit_zero (b d : ℕ) : repdigit b d 0 = 0 := by
  simp [repdigit_def]

/-- For `k = 1`, `repdigit b d 1 = d`. -/
@[simp, grind =]
theorem repdigit_one (b d : ℕ) : repdigit b d 1 = d := by
  simp [repdigit_def]

/-- For `k = 2`, `repdigit b d 2 = d * (b + 1)`. -/
@[simp, grind =]
theorem repdigit_two (b d : ℕ) : repdigit b d 2 = d * (b + 1) := by
  rw [repdigit_def, Nat.repunit_succ', Nat.repunit_one]
  ring

/-- Horner step recurrence `repdigit b d (k + 1) = d + b * repdigit b d k`. -/
theorem repdigit_succ' (b d k : ℕ) : repdigit b d (k + 1) = d + b * repdigit b d k := by
  rw [repdigit_def, Nat.repunit_succ', repdigit_def]
  ring

/-- Geometric-sum expansion `repdigit b d k = d * ∑ j ∈ Finset.range k, b ^ j`. -/
theorem repdigit_eq_geomSum (b d k : ℕ) : repdigit b d k = d * ∑ j ∈ Finset.range k, b ^ j :=
  rfl

/-- Closed-form quotient representation `repdigit b d k = d * ((b ^ k - 1) / (b - 1))` for
`2 ≤ b`. -/
theorem repdigit_eq_pow_sub_one_div {b : ℕ} (hb : 2 ≤ b) (d k : ℕ) :
    repdigit b d k = d * ((b ^ k - 1) / (b - 1)) := by
  rw [repdigit_def, Nat.repunit_eq_pow_sub_one_div hb]

/-- Product identity `(b - 1) * repdigit b d k = d * (b ^ k - 1)`. -/
theorem sub_one_mul_repdigit (b d k : ℕ) : (b - 1) * repdigit b d k = d * (b ^ k - 1) := by
  rw [repdigit_def, ← Nat.mul_assoc, Nat.mul_comm (b - 1) d, Nat.mul_assoc,
    Nat.sub_one_mul_repunit]

/-- Positional-digit representation `repdigit b d k = Nat.ofDigits b (List.replicate k d)`. -/
theorem repdigit_eq_ofDigits (b d k : ℕ) : repdigit b d k = Nat.ofDigits b (List.replicate k d) :=
  (Nat.ofDigits_replicate b k d).symm

/-- For `1 ≤ k` and `1 ≤ d < b`, `repdigit b d k` is a base-`b` repdigit in the sense of
`Nat.IsRepdigit`. -/
theorem isRepdigit_repdigit {b d k : ℕ} (hk : 1 ≤ k) (hd1 : 1 ≤ d) (hdb : d < b) :
    Nat.IsRepdigit b (repdigit b d k) :=
  ⟨k, d, hk, hd1, hdb, rfl⟩

/-- Positivity of `repdigit b d k` for `1 ≤ d` and `1 ≤ k`. -/
theorem repdigit_pos {b d k : ℕ} (hd1 : 1 ≤ d) (hk : 1 ≤ k) : 0 < repdigit b d k :=
  Nat.mul_pos hd1 (Nat.repunit_pos b hk)

/-- Strict inequality `d ^ k < repdigit b d k` for `2 ≤ k`, `2 ≤ d`, and `d < b`. -/
theorem pow_lt_repdigit {b d k : ℕ} (hk : 2 ≤ k) (hd : 2 ≤ d) (hdb : d < b) :
    d ^ k < repdigit b d k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hrep : b ^ (m + 1) < Nat.repunit b (m + 2) := by
    rw [Nat.repunit_succ]
    have hpos : 0 < Nat.repunit b (m + 1) := Nat.repunit_pos b (by omega)
    omega
  have hpow : d ^ (m + 1) ≤ b ^ (m + 1) := Nat.pow_le_pow_left (Nat.le_of_lt hdb) (m + 1)
  calc
    d ^ (2 + m) = d * d ^ (m + 1) := by
      rw [show 2 + m = m + 1 + 1 by omega, pow_succ']
    _ ≤ d * b ^ (m + 1) := Nat.mul_le_mul_left d hpow
    _ < d * Nat.repunit b (m + 2) := Nat.mul_lt_mul_of_pos_left hrep (by omega)
    _ = repdigit b d (2 + m) := by
      rw [repdigit_def, show m + 2 = 2 + m by omega]

/-! ### Type 1 and Type 2 Repeated-Digit Pythagorean Triangles (Definition 2) -/

/-- A Pythagorean triangle `T₁(k,b,d)` of Type 1 with base-`b` repeated digits: `b ≥ 3`,
`2 ≤ d ≤ b - 1`, `k ≥ 2`, one leg has length `d ^ k`, and the hypotenuse has length `d_{k,b}`. -/
def IsType1Triangle (k b d : ℕ) : Prop :=
  3 ≤ b ∧ 2 ≤ d ∧ d ≤ b - 1 ∧ 2 ≤ k ∧
    ∃ y : ℕ, 0 < y ∧ PythagoreanTriple (d ^ k) y (repdigit b d k)

/-- Definitional expansion of `IsType1Triangle`. -/
theorem isType1Triangle_def (k b d : ℕ) :
    IsType1Triangle k b d = (3 ≤ b ∧ 2 ≤ d ∧ d ≤ b - 1 ∧ 2 ≤ k ∧
      ∃ y : ℕ, 0 < y ∧ PythagoreanTriple (d ^ k) y (repdigit b d k)) :=
  rfl

/-- Logical equivalence characterizing `IsType1Triangle`. -/
@[simp, grind =]
theorem isType1Triangle_iff {k b d : ℕ} :
    IsType1Triangle k b d ↔ 3 ≤ b ∧ 2 ≤ d ∧ d ≤ b - 1 ∧ 2 ≤ k ∧
      ∃ y : ℕ, 0 < y ∧ PythagoreanTriple (d ^ k) y (repdigit b d k) :=
  Iff.rfl

/-- Base bound `3 ≤ b` for any `T₁(k,b,d)` triangle. -/
theorem IsType1Triangle.three_le_base {k b d : ℕ} (h : IsType1Triangle k b d) : 3 ≤ b :=
  h.1

/-- Digit lower bound `2 ≤ d` for any `T₁(k,b,d)` triangle. -/
theorem IsType1Triangle.two_le_digit {k b d : ℕ} (h : IsType1Triangle k b d) : 2 ≤ d :=
  h.2.1

/-- Digit upper bound `d ≤ b - 1` for any `T₁(k,b,d)` triangle. -/
theorem IsType1Triangle.digit_le_base_sub_one {k b d : ℕ} (h : IsType1Triangle k b d) :
    d ≤ b - 1 :=
  h.2.2.1

/-- Exponent lower bound `2 ≤ k` for any `T₁(k,b,d)` triangle. -/
theorem IsType1Triangle.two_le_exp {k b d : ℕ} (h : IsType1Triangle k b d) : 2 ≤ k :=
  h.2.2.2.1

/-- The hypotenuse `repdigit b d k` of a `T₁(k,b,d)` triangle is a base-`b` repdigit. -/
theorem IsType1Triangle.isRepdigit_hyp {k b d : ℕ} (h : IsType1Triangle k b d) :
    Nat.IsRepdigit b (repdigit b d k) := by
  rcases h with ⟨hb, hd, hdb, hk, -⟩
  exact isRepdigit_repdigit (by omega) (by omega) (by omega)

/-- Symmetric leg formulation of `IsType1Triangle`: either leg may equal `d ^ k`. -/
theorem isType1Triangle_iff_symmetric {k b d : ℕ} :
    IsType1Triangle k b d ↔ 3 ≤ b ∧ 2 ≤ d ∧ d ≤ b - 1 ∧ 2 ≤ k ∧
      ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ PythagoreanTriple x y (repdigit b d k) ∧
        (x = d ^ k ∨ y = d ^ k) := by
  constructor
  · rintro ⟨hb, hd, hdb, hk, y, hy, hpt⟩
    exact ⟨hb, hd, hdb, hk, d ^ k, y, pow_pos (by omega) k, hy, hpt, Or.inl rfl⟩
  · rintro ⟨hb, hd, hdb, hk, x, y, hx, hy, hpt, rfl | rfl⟩
    · exact ⟨hb, hd, hdb, hk, y, hy, hpt⟩
    · exact ⟨hb, hd, hdb, hk, x, hx, pythagoreanTriple_comm.mp hpt⟩

/-- A Pythagorean triangle `T₂(k,b,d)` of Type 2 with base-`b` repeated digits: `b ≥ 3`,
`2 ≤ d ≤ b - 1`, `k ≥ 2`, one leg has length `d ^ k`, and the other leg has length `d_{k,b}`. -/
def IsType2Triangle (k b d : ℕ) : Prop :=
  3 ≤ b ∧ 2 ≤ d ∧ d ≤ b - 1 ∧ 2 ≤ k ∧
    ∃ z : ℕ, 0 < z ∧ PythagoreanTriple (d ^ k) (repdigit b d k) z

/-- Definitional expansion of `IsType2Triangle`. -/
theorem isType2Triangle_def (k b d : ℕ) :
    IsType2Triangle k b d = (3 ≤ b ∧ 2 ≤ d ∧ d ≤ b - 1 ∧ 2 ≤ k ∧
      ∃ z : ℕ, 0 < z ∧ PythagoreanTriple (d ^ k) (repdigit b d k) z) :=
  rfl

/-- Logical equivalence characterizing `IsType2Triangle`. -/
@[simp, grind =]
theorem isType2Triangle_iff {k b d : ℕ} :
    IsType2Triangle k b d ↔ 3 ≤ b ∧ 2 ≤ d ∧ d ≤ b - 1 ∧ 2 ≤ k ∧
      ∃ z : ℕ, 0 < z ∧ PythagoreanTriple (d ^ k) (repdigit b d k) z :=
  Iff.rfl

/-- Base bound `3 ≤ b` for any `T₂(k,b,d)` triangle. -/
theorem IsType2Triangle.three_le_base {k b d : ℕ} (h : IsType2Triangle k b d) : 3 ≤ b :=
  h.1

/-- Digit lower bound `2 ≤ d` for any `T₂(k,b,d)` triangle. -/
theorem IsType2Triangle.two_le_digit {k b d : ℕ} (h : IsType2Triangle k b d) : 2 ≤ d :=
  h.2.1

/-- Digit upper bound `d ≤ b - 1` for any `T₂(k,b,d)` triangle. -/
theorem IsType2Triangle.digit_le_base_sub_one {k b d : ℕ} (h : IsType2Triangle k b d) :
    d ≤ b - 1 :=
  h.2.2.1

/-- Exponent lower bound `2 ≤ k` for any `T₂(k,b,d)` triangle. -/
theorem IsType2Triangle.two_le_exp {k b d : ℕ} (h : IsType2Triangle k b d) : 2 ≤ k :=
  h.2.2.2.1

/-- The leg `repdigit b d k` of a `T₂(k,b,d)` triangle is a base-`b` repdigit. -/
theorem IsType2Triangle.isRepdigit_leg {k b d : ℕ} (h : IsType2Triangle k b d) :
    Nat.IsRepdigit b (repdigit b d k) := by
  rcases h with ⟨hb, hd, hdb, hk, -⟩
  exact isRepdigit_repdigit (by omega) (by omega) (by omega)

/-- Symmetric leg formulation of `IsType2Triangle`: the legs `{d ^ k, repdigit b d k}` may appear
in either order. -/
theorem isType2Triangle_iff_symmetric {k b d : ℕ} :
    IsType2Triangle k b d ↔ 3 ≤ b ∧ 2 ≤ d ∧ d ≤ b - 1 ∧ 2 ≤ k ∧
      ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ PythagoreanTriple x y z ∧
        ((x = d ^ k ∧ y = repdigit b d k) ∨ (x = repdigit b d k ∧ y = d ^ k)) := by
  constructor
  · rintro ⟨hb, hd, hdb, hk, z, hz, hpt⟩
    exact ⟨hb, hd, hdb, hk, d ^ k, repdigit b d k, z, pow_pos (by omega) k,
      repdigit_pos (by omega) (by omega), hz, hpt, Or.inl ⟨rfl, rfl⟩⟩
  · rintro ⟨hb, hd, hdb, hk, x, y, z, _, _, hz, hpt, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨hb, hd, hdb, hk, z, hz, hpt⟩
    · exact ⟨hb, hd, hdb, hk, z, hz, pythagoreanTriple_comm.mp hpt⟩

/-! ### Zerger's Decimal Witness and Non-Primitivity (Section 1) -/

/-- Zerger's Pythagorean triple `(216, 630, 666)` realizes `T₁(3, 10, 6)`. -/
theorem zerger_triple_isType1Triangle : IsType1Triangle 3 10 6 := by
  refine ⟨by decide, by decide, by decide, by decide, 630, by decide, ?_⟩
  rw [PythagoreanTriple, repdigit_def, Nat.repunit_def]
  decide

/-- Every Type 1 triangle `T₁(k,b,d)` is non-primitive (`d ≥ 2` divides all three sides). -/
theorem IsType1Triangle.not_coprime_sides {k b d y : ℕ} (h : IsType1Triangle k b d)
    (hy : PythagoreanTriple (d ^ k) y (repdigit b d k)) :
    2 ≤ Nat.gcd (d ^ k) (Nat.gcd y (repdigit b d k)) := by
  have hd : 2 ≤ d := h.two_le_digit
  have hk : 1 ≤ k := by have := h.two_le_exp; omega
  have hdk : d ∣ d ^ k := dvd_pow_self d (by omega)
  have hrep : d ∣ repdigit b d k := dvd_mul_right d _
  have hdy : d ∣ y := by
    have hsq : (d : ℤ) ^ 2 ∣ (y : ℤ) ^ 2 := by
      have heq : (y : ℤ) ^ 2 = (repdigit b d k : ℤ) ^ 2 - ((d : ℤ) ^ k) ^ 2 := by
        have hpt := hy.eq
        linarith [sq ((d : ℤ) ^ k), sq (y : ℤ), sq (repdigit b d k : ℤ)]
      rw [heq]
      obtain ⟨u, hu⟩ := hdk
      obtain ⟨v, hv⟩ := hrep
      have hu' : (d : ℤ) ^ k = (d : ℤ) * (u : ℤ) := by exact_mod_cast hu
      have hv' : (repdigit b d k : ℤ) = (d : ℤ) * (v : ℤ) := by exact_mod_cast hv
      refine ⟨(v : ℤ) ^ 2 - (u : ℤ) ^ 2, ?_⟩
      rw [hu', hv']
      ring
    exact Int.natCast_dvd.mp ((Int.pow_dvd_pow_iff two_ne_zero).mp hsq)
  exact le_trans hd (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (pow_pos (by omega) k))
    (Nat.dvd_gcd hdk (Nat.dvd_gcd hdy hrep)))

/-- Every Type 2 triangle `T₂(k,b,d)` is non-primitive (`d ≥ 2` divides both legs). -/
theorem IsType2Triangle.not_coprime_sides {k b d : ℕ} (h : IsType2Triangle k b d) :
    2 ≤ Nat.gcd (d ^ k) (repdigit b d k) := by
  have hd : 2 ≤ d := h.two_le_digit
  have hk : 1 ≤ k := by have := h.two_le_exp; omega
  have hdk : d ∣ d ^ k := dvd_pow_self d (by omega)
  have hrep : d ∣ repdigit b d k := dvd_mul_right d _
  exact le_trans hd (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (pow_pos (by omega) k))
    (Nat.dvd_gcd hdk hrep))

/-! ### Non-Unit Sides, Non-Isosceles Property, and Two-Side Determination (Remarks 1 & 2) -/

/-- No Pythagorean triple of positive integers has a side equal to `1` (Section 2, Remark 1). -/
theorem pythagoreanTriple_ne_one {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : PythagoreanTriple a b c) : a ≠ 1 ∧ b ≠ 1 ∧ c ≠ 1 := by
  have heq : a * a + b * b = c * c := by exact_mod_cast h.eq
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    have hlt : b < c := by nlinarith
    nlinarith
  · rintro rfl
    have hlt : a < c := by nlinarith
    nlinarith
  · rintro rfl
    have ha2 : 1 ≤ a * a := Nat.mul_pos ha ha
    have hb2 : 1 ≤ b * b := Nat.mul_pos hb hb
    nlinarith

/-- No Pythagorean triple of positive integers is isosceles (Section 2, Remark 1). -/
theorem pythagoreanTriple_leg_ne {a b c : ℕ} (ha : 0 < a) (_hb : 0 < b) (_hc : 0 < c)
    (h : PythagoreanTriple a b c) : a ≠ b := by
  rintro rfl
  have heq : 2 * (a * a) = c * c := by
    have h0 : (a : ℤ) * a + a * a = c * c := h.eq
    nlinarith
  obtain ⟨g, g_def⟩ : ∃ g, Nat.gcd a c = g := ⟨_, rfl⟩
  have hg : 0 < g := g_def ▸ Nat.gcd_pos_of_pos_left c ha
  obtain ⟨a', ha'⟩ := g_def ▸ Nat.gcd_dvd_left a c
  obtain ⟨c', hc'⟩ := g_def ▸ Nat.gcd_dvd_right a c
  have hcop : Nat.Coprime a' c' := by
    have h1 := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left c ha)
    rw [g_def, ha', hc', Nat.mul_div_cancel_left _ hg, Nat.mul_div_cancel_left _ hg] at h1
    exact h1
  have hg2 : 0 < g * g := Nat.mul_pos hg hg
  have heq' : 2 * (a' * a') = c' * c' := by
    have hmul : (g * g) * (2 * (a' * a')) = (g * g) * (c' * c') := by
      calc
        (g * g) * (2 * (a' * a')) = 2 * ((g * a') * (g * a')) := by ring
        _ = (g * c') * (g * c') := by rw [← ha', ← hc']; exact heq
        _ = (g * g) * (c' * c') := by ring
    exact Nat.eq_of_mul_eq_mul_left hg2 hmul
  have h2c : 2 ∣ c' :=
    (Nat.Prime.dvd_mul Nat.prime_two).mp ⟨a' * a', heq'.symm⟩ |>.elim id id
  obtain ⟨k, rfl⟩ := h2c
  have h2a : 2 ∣ a' := by
    have ha_sq : a' * a' = 2 * (k * k) := by linarith
    exact (Nat.Prime.dvd_mul Nat.prime_two).mp ⟨k * k, ha_sq⟩ |>.elim id id
  exact Nat.Prime.not_dvd_one Nat.prime_two (hcop ▸ Nat.dvd_gcd h2a (dvd_mul_right 2 k))

/-- Two side lengths (one leg and hypotenuse) uniquely determine the other leg of a positive
Pythagorean triple (Section 2, Remark 2). -/
theorem pythagoreanTriple_leg_unique {a y₁ y₂ c : ℕ} (_hy₁ : 0 < y₁) (_hy₂ : 0 < y₂)
    (h₁ : PythagoreanTriple a y₁ c) (h₂ : PythagoreanTriple a y₂ c) : y₁ = y₂ := by
  have heq₁ : a * a + y₁ * y₁ = c * c := by exact_mod_cast h₁.eq
  have heq₂ : a * a + y₂ * y₂ = c * c := by exact_mod_cast h₂.eq
  nlinarith

/-- Two side lengths (both legs) uniquely determine the hypotenuse of a positive Pythagorean
triple (Section 2, Remark 2). -/
theorem pythagoreanTriple_hyp_unique {a b z₁ z₂ : ℕ} (_hz₁ : 0 < z₁) (_hz₂ : 0 < z₂)
    (h₁ : PythagoreanTriple a b z₁) (h₂ : PythagoreanTriple a b z₂) : z₁ = z₂ := by
  have heq₁ : a * a + b * b = z₁ * z₁ := by exact_mod_cast h₁.eq
  have heq₂ : a * a + b * b = z₂ * z₂ := by exact_mod_cast h₂.eq
  nlinarith

/-! ### Positive-Integer Parametric Formulas for Pythagorean Triples (Section 4, Equation (1)) -/

private lemma hyp_eq_sq_add_sq {a₀ b₀ c₀ m n : ℕ} (hnm : n < m)
    (hpt : PythagoreanTriple (a₀ : ℤ) (b₀ : ℤ) (c₀ : ℤ))
    (ha₀ : a₀ = m ^ 2 - n ^ 2) (hb₀ : b₀ = 2 * m * n) :
    c₀ = m ^ 2 + n ^ 2 := by
  have hle : n ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left (Nat.le_of_lt hnm) 2
  have heq : (a₀ : ℤ) ^ 2 + (b₀ : ℤ) ^ 2 = (c₀ : ℤ) ^ 2 := by
    have h0 := hpt.eq
    linarith [sq (a₀ : ℤ), sq (b₀ : ℤ), sq (c₀ : ℤ)]
  have ha_z : (a₀ : ℤ) = (m : ℤ) ^ 2 - (n : ℤ) ^ 2 := by
    rw [ha₀, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow]
  have hb_z : (b₀ : ℤ) = 2 * (m : ℤ) * (n : ℤ) := by
    rw [hb₀]
    push_cast
    ring
  rw [ha_z, hb_z] at heq
  have hsq : (c₀ : ℤ) ^ 2 = ((m : ℤ) ^ 2 + (n : ℤ) ^ 2) ^ 2 := by linarith
  have hc_z : (c₀ : ℤ) = (m : ℤ) ^ 2 + (n : ℤ) ^ 2 := by nlinarith
  exact_mod_cast hc_z

/-- Positive-integer parametric classification of Pythagorean triples (Section 4, Equation (1)):
every positive Pythagorean triple `(a, b, c)` has the form `(δ(m² - n²), δ(2mn), δ(m² + n²))`
(up to swapping `a` and `b`) for positive integers `δ, m, n` with `1 ≤ n < m`, `Nat.Coprime m n`,
and `(m + n) % 2 = 1`. -/
theorem pythagoreanTriple_pos_classification {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    PythagoreanTriple a b c ↔
      ∃ δ m n : ℕ, 0 < δ ∧ 1 ≤ n ∧ n < m ∧ Nat.Coprime m n ∧ (m + n) % 2 = 1 ∧
        ((a = δ * (m ^ 2 - n ^ 2) ∧ b = δ * (2 * m * n)) ∨
          (a = δ * (2 * m * n) ∧ b = δ * (m ^ 2 - n ^ 2))) ∧
        c = δ * (m ^ 2 + n ^ 2) := by
  constructor
  · intro hpt
    have hg0 : Int.gcd (a : ℤ) (b : ℤ) ≠ 0 := by
      simp [Nat.ne_of_gt ha]
    have hnorm : PythagoreanTriple ((a : ℤ) / Int.gcd (a : ℤ) (b : ℤ))
        ((b : ℤ) / Int.gcd (a : ℤ) (b : ℤ)) ((c : ℤ) / Int.gcd (a : ℤ) (b : ℤ)) :=
      hpt.normalize
    have hcop_norm : Int.gcd ((a : ℤ) / Int.gcd (a : ℤ) (b : ℤ))
        ((b : ℤ) / Int.gcd (a : ℤ) (b : ℤ)) = 1 :=
      Int.gcd_div_gcd_div_gcd (Nat.pos_of_ne_zero hg0)
    obtain ⟨m₀, n₀, hlegs, hco₀, hpar₀⟩ :=
      hnorm.isPrimitiveClassified_of_coprime hcop_norm
    obtain ⟨δ, hδ_def⟩ : ∃ δ, Nat.gcd a b = δ := ⟨_, rfl⟩
    have hδ : 0 < δ := hδ_def ▸ Nat.gcd_pos_of_pos_left b ha
    obtain ⟨m, hm_def⟩ : ∃ m, Int.natAbs m₀ = m := ⟨_, rfl⟩
    obtain ⟨n, hn_def⟩ : ∃ n, Int.natAbs n₀ = n := ⟨_, rfl⟩
    have hg_eq : (Int.gcd (a : ℤ) (b : ℤ) : ℤ) = (δ : ℤ) := congrArg Nat.cast hδ_def
    have hδa : δ ∣ a := hδ_def ▸ Nat.gcd_dvd_left a b
    have hδb : δ ∣ b := hδ_def ▸ Nat.gcd_dvd_right a b
    have hδc : δ ∣ c := Int.natCast_dvd.mp (hg_eq ▸ hpt.gcd_dvd)
    have ha_div : ((a : ℤ) / Int.gcd (a : ℤ) (b : ℤ)) = ((a / δ : ℕ) : ℤ) := by
      rw [hg_eq, Int.natCast_ediv]
    have hb_div : ((b : ℤ) / Int.gcd (a : ℤ) (b : ℤ)) = ((b / δ : ℕ) : ℤ) := by
      rw [hg_eq, Int.natCast_ediv]
    have hc_div : ((c : ℤ) / Int.gcd (a : ℤ) (b : ℤ)) = ((c / δ : ℕ) : ℤ) := by
      rw [hg_eq, Int.natCast_ediv]
    rw [ha_div, hb_div, hc_div] at hnorm
    have ha0_pos : 0 < a / δ := Nat.div_pos (Nat.le_of_dvd ha hδa) hδ
    have hb0_pos : 0 < b / δ := Nat.div_pos (Nat.le_of_dvd hb hδb) hδ
    have hm_sq : (m : ℤ) ^ 2 = m₀ ^ 2 := hm_def ▸ Int.natAbs_sq m₀
    have hn_sq : (n : ℤ) ^ 2 = n₀ ^ 2 := hn_def ▸ Int.natAbs_sq n₀
    have hcop : Nat.Coprime m n := hm_def ▸ hn_def ▸ hco₀
    have hpar : (m + n) % 2 = 1 := by
      have hm_even : m % 2 = 0 ↔ m₀ % 2 = 0 := by
        rw [← Nat.dvd_iff_mod_eq_zero, ← hm_def, ← Int.ofNat_dvd_left,
          ← Int.dvd_iff_emod_eq_zero]
        rfl
      have hn_even : n % 2 = 0 ↔ n₀ % 2 = 0 := by
        rw [← Nat.dvd_iff_mod_eq_zero, ← hn_def, ← Int.ofNat_dvd_left,
          ← Int.dvd_iff_emod_eq_zero]
        rfl
      rcases hpar₀ with ⟨hm2, hn2⟩ | ⟨hm2, hn2⟩
      · have hm0 : m % 2 = 0 := hm_even.mpr hm2
        have hn1 : n % 2 ≠ 0 := fun h ↦ by have := hn_even.mp h; omega
        omega
      · have hn0 : n % 2 = 0 := hn_even.mpr hn2
        have hm1 : m % 2 ≠ 0 := fun h ↦ by have := hm_even.mp h; omega
        omega
    have h2mn_abs : (2 * m * n : ℤ) = |2 * m₀ * n₀| := by
      have h1 : ((2 * m * n : ℕ) : ℤ) = (Int.natAbs (2 * m₀ * n₀) : ℤ) := by
        congr 1
        rw [← hm_def, ← hn_def, Int.natAbs_mul, Int.natAbs_mul]
        rfl
      simpa [Int.natCast_natAbs] using h1
    have hcases : (n < m ∧ 1 ≤ n ∧
        ((a = δ * (m ^ 2 - n ^ 2) ∧ b = δ * (2 * m * n)) ∨
          (a = δ * (2 * m * n) ∧ b = δ * (m ^ 2 - n ^ 2)))) ∧ c = δ * (m ^ 2 + n ^ 2) := by
      rcases hlegs with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [ha_div] at hx
        rw [hb_div] at hy
        have hdiff_pos : (0 : ℤ) < m₀ ^ 2 - n₀ ^ 2 := by
          rw [← hx]
          exact_mod_cast ha0_pos
        have h2mn_pos : (0 : ℤ) < 2 * m₀ * n₀ := by
          rw [← hy]
          exact_mod_cast hb0_pos
        have hnm : n < m := by
          have : (n : ℤ) ^ 2 < (m : ℤ) ^ 2 := by linarith
          nlinarith
        have hn1 : 1 ≤ n := by
          by_contra hn0
          have hn₀_zero : n₀ = 0 := Int.natAbs_eq_zero.mp (hn_def.trans (by omega))
          rw [hn₀_zero] at h2mn_pos
          norm_num at h2mn_pos
        have ha_div_eq : a / δ = m ^ 2 - n ^ 2 := by
          have hsub : ((m ^ 2 - n ^ 2 : ℕ) : ℤ) = m₀ ^ 2 - n₀ ^ 2 := by
            rw [Nat.cast_sub (Nat.pow_le_pow_left (Nat.le_of_lt hnm) 2), Nat.cast_pow,
              Nat.cast_pow, hm_sq, hn_sq]
          exact_mod_cast hx.trans hsub.symm
        have hb_div_eq : b / δ = 2 * m * n := by
          have h2mn_eq : (2 * m * n : ℤ) = 2 * m₀ * n₀ := by
            rw [h2mn_abs, abs_of_pos h2mn_pos]
          exact_mod_cast hy.trans h2mn_eq.symm
        have hc_div_eq : c / δ = m ^ 2 + n ^ 2 :=
          hyp_eq_sq_add_sq hnm hnorm ha_div_eq hb_div_eq
        have ha_eq : a = δ * (m ^ 2 - n ^ 2) := by rw [← ha_div_eq, Nat.mul_div_cancel' hδa]
        have hb_eq : b = δ * (2 * m * n) := by rw [← hb_div_eq, Nat.mul_div_cancel' hδb]
        have hc_eq : c = δ * (m ^ 2 + n ^ 2) := by rw [← hc_div_eq, Nat.mul_div_cancel' hδc]
        exact ⟨⟨hnm, hn1, Or.inl ⟨ha_eq, hb_eq⟩⟩, hc_eq⟩
      · rw [ha_div] at hx
        rw [hb_div] at hy
        have hdiff_pos : (0 : ℤ) < m₀ ^ 2 - n₀ ^ 2 := by
          rw [← hy]
          exact_mod_cast hb0_pos
        have h2mn_pos : (0 : ℤ) < 2 * m₀ * n₀ := by
          rw [← hx]
          exact_mod_cast ha0_pos
        have hnm : n < m := by
          have : (n : ℤ) ^ 2 < (m : ℤ) ^ 2 := by linarith
          nlinarith
        have hn1 : 1 ≤ n := by
          by_contra hn0
          have hn₀_zero : n₀ = 0 := Int.natAbs_eq_zero.mp (hn_def.trans (by omega))
          rw [hn₀_zero] at h2mn_pos
          norm_num at h2mn_pos
        have hb_div_eq : b / δ = m ^ 2 - n ^ 2 := by
          have hsub : ((m ^ 2 - n ^ 2 : ℕ) : ℤ) = m₀ ^ 2 - n₀ ^ 2 := by
            rw [Nat.cast_sub (Nat.pow_le_pow_left (Nat.le_of_lt hnm) 2), Nat.cast_pow,
              Nat.cast_pow, hm_sq, hn_sq]
          exact_mod_cast hy.trans hsub.symm
        have ha_div_eq : a / δ = 2 * m * n := by
          have h2mn_eq : (2 * m * n : ℤ) = 2 * m₀ * n₀ := by
            rw [h2mn_abs, abs_of_pos h2mn_pos]
          exact_mod_cast hx.trans h2mn_eq.symm
        have hc_div_eq : c / δ = m ^ 2 + n ^ 2 :=
          hyp_eq_sq_add_sq hnm hnorm.symm hb_div_eq ha_div_eq
        have ha_eq : a = δ * (2 * m * n) := by rw [← ha_div_eq, Nat.mul_div_cancel' hδa]
        have hb_eq : b = δ * (m ^ 2 - n ^ 2) := by rw [← hb_div_eq, Nat.mul_div_cancel' hδb]
        have hc_eq : c = δ * (m ^ 2 + n ^ 2) := by rw [← hc_div_eq, Nat.mul_div_cancel' hδc]
        exact ⟨⟨hnm, hn1, Or.inr ⟨ha_eq, hb_eq⟩⟩, hc_eq⟩
    exact ⟨δ, m, n, hδ, hcases.1.2.1, hcases.1.1, hcop, hpar, hcases.1.2.2, hcases.2⟩
  · rintro ⟨δ, m, n, _, _, hnm, _, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, rfl⟩
    · have hle : n ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left (Nat.le_of_lt hnm) 2
      rw [PythagoreanTriple]
      push_cast [hle]
      ring
    · have hle : n ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left (Nat.le_of_lt hnm) 2
      rw [PythagoreanTriple]
      push_cast [hle]
      ring

/-! ### Prime-Power and Parity Helpers for Section 5 -/

/-- When `1 ≤ n < m` and `m + n` is odd, `m ^ 2 - n ^ 2` is odd and at least `3`. -/
theorem odd_three_le_sq_sub_sq {m n : ℕ} (hn : 1 ≤ n) (hnm : n < m) (hpar : (m + n) % 2 = 1) :
    Odd (m ^ 2 - n ^ 2) ∧ 3 ≤ m ^ 2 - n ^ 2 := by
  have hle : n ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left (Nat.le_of_lt hnm) 2
  have hdiff : m ^ 2 - n ^ 2 = (m - n) * (m + n) := by
    zify [hle, Nat.le_of_lt hnm]
    ring
  refine ⟨?_, ?_⟩
  · rw [hdiff, Nat.odd_mul]
    exact ⟨Nat.odd_iff.mpr (by omega), Nat.odd_iff.mpr hpar⟩
  · have hm : n + 1 ≤ m := hnm
    have hsq : (n + 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
    have h1 : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
    omega

/-- When `m + n` is odd, `4` divides `δ * (2 * m * n)`. -/
theorem four_dvd_mul_two_mul (δ : ℕ) {m n : ℕ} (hpar : (m + n) % 2 = 1) :
    4 ∣ δ * (2 * m * n) := by
  have hmn : 2 ∣ m * n := by
    rcases Nat.even_or_odd m with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
      rcases Nat.even_or_odd n with ⟨b, hb⟩ | ⟨b, hb⟩
    · omega
    · exact ⟨2 * a * b + a, by calc m * n = (a + a) * (2 * b + 1) := by rw [ha, hb]
        _ = 2 * (2 * a * b + a) := by ring⟩
    · exact ⟨2 * a * b + b, by calc m * n = (2 * a + 1) * (b + b) := by rw [ha, hb]
        _ = 2 * (2 * a * b + b) := by ring⟩
    · omega
  obtain ⟨k, hk⟩ := hmn
  exact ⟨δ * k, by calc δ * (2 * m * n) = δ * (2 * (m * n)) := by ring
    _ = δ * (2 * (2 * k)) := by rw [hk]
    _ = 4 * (δ * k) := by ring⟩

/-- Solving `δ * (2 * m * n) = 2 ^ k` under `1 ≤ n < m` and `Nat.Coprime m n`:
forces `n = 1`, `m = 2 ^ u` (`u ≥ 1`), `δ = 2 ^ v`, and `u + v + 1 = k`. -/
theorem eq_pow_two_of_mul_two_mul_eq_pow_two {δ m n k : ℕ} (hn : 1 ≤ n) (hnm : n < m)
    (hcop : Nat.Coprime m n) (heq : δ * (2 * m * n) = 2 ^ k) :
    n = 1 ∧ ∃ u v : ℕ, 1 ≤ u ∧ m = 2 ^ u ∧ δ = 2 ^ v ∧ u + v + 1 = k := by
  have hδ_dvd : δ ∣ 2 ^ k := ⟨2 * m * n, heq.symm⟩
  have hm_dvd : m ∣ 2 ^ k := ⟨δ * (2 * n), by linarith⟩
  have hn_dvd : n ∣ 2 ^ k := ⟨δ * (2 * m), by linarith⟩
  obtain ⟨v, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hδ_dvd
  obtain ⟨u, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hm_dvd
  obtain ⟨w, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hn_dvd
  have hw0 : w = 0 := by
    by_contra hw
    have hwu : w < u := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hnm
    have h2n : 2 ∣ 2 ^ w := dvd_pow_self 2 hw
    have h2m : 2 ∣ 2 ^ u := dvd_pow_self 2 (by omega)
    exact Nat.Prime.not_dvd_one Nat.prime_two (hcop ▸ Nat.dvd_gcd h2m h2n)
  rw [hw0, pow_zero] at hnm heq ⊢
  have hu1 : 1 ≤ u := by
    by_contra hu0
    have : u = 0 := by omega
    subst this
    simp at hnm
  have hpow : 2 ^ (u + v + 1) = 2 ^ k := by
    calc
      2 ^ (u + v + 1) = 2 ^ v * (2 * 2 ^ u * 1) := by
        rw [pow_add, pow_add, pow_one]
        ring
      _ = 2 ^ k := heq
  exact ⟨rfl, u, v, hu1, rfl, rfl, Nat.pow_right_injective (by decide : 1 < 2) hpow⟩

/-- Solving `δ * (m ^ 2 - n ^ 2) = 3 ^ k` under `1 ≤ n < m` and `Nat.Coprime m n`:
forces `m - n = 1`, `m + n = 3 ^ w` (`w ≥ 1`), `δ = 3 ^ v`, and `v + w = k`. -/
theorem eq_pow_three_of_mul_sq_sub_sq_eq_pow_three {δ m n k : ℕ} (hn : 1 ≤ n) (hnm : n < m)
    (hcop : Nat.Coprime m n) (heq : δ * (m ^ 2 - n ^ 2) = 3 ^ k) :
    ∃ v w : ℕ, 1 ≤ w ∧ δ = 3 ^ v ∧ m - n = 1 ∧ m + n = 3 ^ w ∧ v + w = k := by
  have hle : n ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left (Nat.le_of_lt hnm) 2
  have hdiff : m ^ 2 - n ^ 2 = (m - n) * (m + n) := by
    zify [hle, Nat.le_of_lt hnm]
    ring
  rw [hdiff] at heq
  have hδ_dvd : δ ∣ 3 ^ k := ⟨(m - n) * (m + n), heq.symm⟩
  have hsub_dvd : m - n ∣ 3 ^ k := ⟨δ * (m + n), by linarith⟩
  have hadd_dvd : m + n ∣ 3 ^ k := ⟨δ * (m - n), by linarith⟩
  obtain ⟨v, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hδ_dvd
  obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hsub_dvd
  obtain ⟨w, -, hw⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hadd_dvd
  have haw : a < w := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp (by omega)
  have ha0 : a = 0 := by
    by_contra ha_ne
    have h3sub : 3 ∣ m - n := ha ▸ dvd_pow_self 3 ha_ne
    have h3add : 3 ∣ m + n := hw ▸ dvd_pow_self 3 (by omega)
    have h3_2m : 3 ∣ 2 * m := by
      have hsum : (m - n) + (m + n) = 2 * m := by omega
      rw [← hsum]
      exact dvd_add h3sub h3add
    have h3_2n : 3 ∣ 2 * n := by
      have hdif : (m + n) - (m - n) = 2 * n := by omega
      rw [← hdif]
      exact Nat.dvd_sub h3add h3sub
    have h3m : 3 ∣ m := (Nat.Prime.dvd_mul Nat.prime_three).mp h3_2m |>.resolve_left (by decide)
    have h3n : 3 ∣ n := (Nat.Prime.dvd_mul Nat.prime_three).mp h3_2n |>.resolve_left (by decide)
    exact Nat.Prime.not_dvd_one Nat.prime_three (hcop ▸ Nat.dvd_gcd h3m h3n)
  subst ha0
  simp only [pow_zero] at ha
  have hpow : 3 ^ (v + w) = 3 ^ k := by
    calc
      3 ^ (v + w) = 3 ^ v * 3 ^ w := pow_add 3 v w
      _ = 3 ^ v * ((m - n) * (m + n)) := by rw [ha, hw]; ring
      _ = 3 ^ k := heq
  exact ⟨v, w, by omega, rfl, ha, hw, Nat.pow_right_injective (by decide : 1 < 3) hpow⟩

end Papers.arxiv_0908_3866
