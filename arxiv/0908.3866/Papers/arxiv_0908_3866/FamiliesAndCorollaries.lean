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

public import Papers.arxiv_0908_3866.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Infinite Parametric Families and Corollaries for k = 2

This module formalizes the five two-parameter and one-parameter infinite families of repeated-digit
Pythagorean triangles with exponent `k = 2` and their existence corollaries from Muzaffar and
Zelator (`arXiv:0908.3866v1`).

## Main declarations

* `Papers.«arxiv-0908.3866».basic_principle`: Euclid's algebraic identity
  `(r ^ 2 - q ^ 2) ^ 2 + (2 * r * q) ^ 2 = (r ^ 2 + q ^ 2) ^ 2` for `q ≤ r`.
* `Papers.«arxiv-0908.3866».familyF1_isType2Triangle`,
  `Papers.«arxiv-0908.3866».familyF1_witness`: infinite family `F₁` of Type 2 triangles
  `T₂(2, 2(q + ℓ)q - 1, (q + ℓ)² - q²)` for `1 ≤ ℓ`, `1 ≤ q`, and `ℓ² + 2 ≤ 2q²`, with witness
  `T₂(2, 11, 5)`.
* `Papers.«arxiv-0908.3866».familyF2_isType2Triangle`,
  `Papers.«arxiv-0908.3866».familyF2_witness`: infinite family `F₂` of Type 2 triangles
  `T₂(2, (q + ℓ)² - q² - 1, 2(q + ℓ)q)` for `1 ≤ ℓ`, `1 ≤ q`, and `2q² + 2 ≤ ℓ²`, with witness
  `T₂(2, 7, 6)`.
* `Papers.«arxiv-0908.3866».familyS1_isType1Triangle`,
  `Papers.«arxiv-0908.3866».familyS1_witness`: infinite family `S₁` of Type 1 triangles
  `T₁(2, r² + q² - 1, r² - q²)` for `1 ≤ q < r`, with witness `T₁(2, 4, 3)`.
* `Papers.«arxiv-0908.3866».familyS2_isType1Triangle`,
  `Papers.«arxiv-0908.3866».familyS2_witness`: infinite family `S₂` of Type 1 triangles
  `T₁(2, r² + q² - 1, 2rq)` for `1 ≤ q` and `q + 2 ≤ r`, with witness `T₁(2, 9, 6)`.
* `Papers.«arxiv-0908.3866».familyU_isType1Triangle`,
  `Papers.«arxiv-0908.3866».familyU_witness`: infinite one-parameter family `U` of Type 1
  triangles `T₁(2, t², t² - 1)` for `2 ≤ t`, with witness `T₁(2, 4, 3)`.
* `Papers.«arxiv-0908.3866».exists_type1_exp_two_of_odd`,
  `Papers.«arxiv-0908.3866».exists_type1_exp_two_of_even`: existence of a `T₁(2, b, d)` triangle
  for every odd `d ≥ 3` (with `b = (d² - 1) / 2`) and every even `d ≥ 6` (with `b = d² / 4`).
* `Papers.«arxiv-0908.3866».no_type1_exp_two_digit_two`,
  `Papers.«arxiv-0908.3866».no_type1_exp_two_digit_four`: non-existence of `T₁(2, b, d)` triangles
  for `d = 2` and `d = 4`.
* `Papers.«arxiv-0908.3866».exists_type2_exp_two_of_odd`,
  `Papers.«arxiv-0908.3866».exists_type2_exp_two_of_even`: existence of a `T₂(2, b, d)` triangle
  for every odd `d ≥ 5` (with `b = (d² - 3) / 2`) and every even `d ≥ 6` (with `b = (d² - 8) / 4`).

## Source correspondence

* `main.tex` (`arXiv:0908.3866v1`):
  * Section 6 Basic Principle (lines 737–743) — `basic_principle`
  * Section 6.A Family `F₁` (lines 750–769) — `familyF1_isType2Triangle`, `familyF1_witness`
  * Section 6.A Family `F₂` (lines 773–792) — `familyF2_isType2Triangle`, `familyF2_witness`
  * Section 6.B Family `S₁` (lines 798–812) — `familyS1_isType1Triangle`, `familyS1_witness`
  * Section 6.B Family `S₂` (lines 816–829) — `familyS2_isType1Triangle`, `familyS2_witness`
  * Section 6.B Family `U` (lines 833–844) — `familyU_isType1Triangle`, `familyU_witness`
  * Section 7 Corollary of Family `S₁` (lines 849–862) — `exists_type1_exp_two_of_odd`
  * Section 7 Corollary of Family `S₂` (lines 866–877) — `exists_type1_exp_two_of_even`
  * Section 7 Remark (lines 881–883) — `no_type1_exp_two_digit_two`,
    `no_type1_exp_two_digit_four`
  * Section 7 Corollary of Family `F₁` (lines 887–903) — `exists_type2_exp_two_of_odd`
  * Section 7 Corollary to Family `F₂` (lines 907–919) — `exists_type2_exp_two_of_even`
-/

public section

namespace Papers.arxiv_0908_3866

/-! ### Private Helpers for Pythagorean Identities and Parity -/

private lemma pythagoreanTriple_of_sq_add_sq {a b c : ℕ} (h : a ^ 2 + b ^ 2 = c ^ 2) :
    PythagoreanTriple a b c := by
  rw [PythagoreanTriple]
  have hz : ((a ^ 2 + b ^ 2 : ℕ) : ℤ) = ((c ^ 2 : ℕ) : ℤ) := congrArg Nat.cast h
  push_cast at hz
  linarith [sq (a : ℤ), sq (b : ℤ), sq (c : ℤ)]

private lemma sq_add_sq_of_pythagoreanTriple {a b c : ℕ} (h : PythagoreanTriple a b c) :
    a ^ 2 + b ^ 2 = c ^ 2 := by
  have hz : (a : ℤ) * a + (b : ℤ) * b = (c : ℤ) * c := h.eq
  have hz' : ((a ^ 2 + b ^ 2 : ℕ) : ℤ) = ((c ^ 2 : ℕ) : ℤ) := by
    push_cast
    linarith [sq (a : ℤ), sq (b : ℤ), sq (c : ℤ)]
  exact_mod_cast hz'

private lemma isType2Triangle_two_of_sq_add_sq {b d m : ℕ} (hb : 3 ≤ b) (hd : 2 ≤ d)
    (hdb : d ≤ b - 1) (hm : 0 < m) (hsq : d ^ 2 + (b + 1) ^ 2 = m ^ 2) :
    IsType2Triangle 2 b d := by
  refine ⟨hb, hd, hdb, le_rfl, d * m, Nat.mul_pos (by omega) hm, ?_⟩
  apply pythagoreanTriple_of_sq_add_sq
  rw [repdigit_two]
  calc
    (d ^ 2) ^ 2 + (d * (b + 1)) ^ 2 = d ^ 2 * (d ^ 2 + (b + 1) ^ 2) := by ring
    _ = d ^ 2 * m ^ 2 := by rw [hsq]
    _ = (d * m) ^ 2 := by ring

private lemma isType1Triangle_two_of_sq_add_sq {b d m : ℕ} (hb : 3 ≤ b) (hd : 2 ≤ d)
    (hdb : d ≤ b - 1) (hm : 0 < m) (hsq : d ^ 2 + m ^ 2 = (b + 1) ^ 2) :
    IsType1Triangle 2 b d := by
  refine ⟨hb, hd, hdb, le_rfl, d * m, Nat.mul_pos (by omega) hm, ?_⟩
  apply pythagoreanTriple_of_sq_add_sq
  rw [repdigit_two]
  calc
    (d ^ 2) ^ 2 + (d * m) ^ 2 = d ^ 2 * (d ^ 2 + m ^ 2) := by ring
    _ = d ^ 2 * (b + 1) ^ 2 := by rw [hsq]
    _ = (d * (b + 1)) ^ 2 := by ring

private lemma exists_half_of_sq_add_four_mul {y w : ℕ} (h : y ^ 2 = 4 * w) :
    ∃ u : ℕ, y = 2 * u := by
  have hmod : y = 2 * (y / 2) + y % 2 := (Nat.div_add_mod y 2).symm
  have hlt : y % 2 < 2 := Nat.mod_lt y (by decide)
  have hsq : y ^ 2 = 4 * ((y / 2) ^ 2 + (y / 2) * (y % 2)) + (y % 2) ^ 2 := by
    conv_lhs => rw [hmod]
    ring
  have hrem : y % 2 = 0 := by
    interval_cases y % 2
    · rfl
    · omega
  exact ⟨y / 2, by omega⟩

/-! ### Basic Principle and Five Infinite Families for k = 2 -/

/-- Basic algebraic principle underlying all five `k = 2` families:
`(r ^ 2 - q ^ 2) ^ 2 + (2 * r * q) ^ 2 = (r ^ 2 + q ^ 2) ^ 2` for `q ≤ r`. -/
theorem basic_principle (r q : ℕ) (hqr : q ≤ r) :
    (r ^ 2 - q ^ 2) ^ 2 + (2 * r * q) ^ 2 = (r ^ 2 + q ^ 2) ^ 2 := by
  zify [Nat.pow_le_pow_left hqr 2]
  ring

/-- Infinite family `F₁` of Type 2 triangles: for positive integers `ℓ` and `q` with
`ℓ ^ 2 + 2 ≤ 2 * q ^ 2`, taking `b = 2 * (q + ℓ) * q - 1` and `d = (q + ℓ) ^ 2 - q ^ 2` yields
a `T₂(2, b, d)` triangle. -/
theorem familyF1_isType2Triangle {ℓ q : ℕ} (hℓ : 1 ≤ ℓ) (hq : 1 ≤ q)
    (hineq : ℓ ^ 2 + 2 ≤ 2 * q ^ 2) :
    IsType2Triangle 2 (2 * (q + ℓ) * q - 1) ((q + ℓ) ^ 2 - q ^ 2) := by
  have hq_le : q ≤ q + ℓ := Nat.le_add_right q ℓ
  have hq2_le : q ^ 2 ≤ (q + ℓ) ^ 2 := Nat.pow_le_pow_left hq_le 2
  have hd_ge : 3 ≤ (q + ℓ) ^ 2 - q ^ 2 := by
    have hstep : (q + 1) ^ 2 ≤ (q + ℓ) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hexp : (q + 1) ^ 2 = q ^ 2 + 2 * q + 1 := by ring
    omega
  have hb_ge_d2 : (q + ℓ) ^ 2 - q ^ 2 + 2 ≤ 2 * (q + ℓ) * q := by
    zify [hq2_le]
    nlinarith
  have hb_ge : 3 ≤ 2 * (q + ℓ) * q - 1 := by omega
  have hdb : (q + ℓ) ^ 2 - q ^ 2 ≤ 2 * (q + ℓ) * q - 1 - 1 := by omega
  have hb1 : 2 * (q + ℓ) * q - 1 + 1 = 2 * (q + ℓ) * q := by omega
  refine isType2Triangle_two_of_sq_add_sq (m := (q + ℓ) ^ 2 + q ^ 2)
    hb_ge (by omega) hdb (by positivity) ?_
  rw [hb1]
  exact basic_principle (q + ℓ) q hq_le

/-- Concrete member of family `F₁` at `ℓ = 1`, `q = 2`, realizing `T₂(2, 11, 5)`. -/
theorem familyF1_witness : IsType2Triangle 2 11 5 :=
  familyF1_isType2Triangle (ℓ := 1) (q := 2) (by decide) (by decide) (by decide)

/-- Infinite family `F₂` of Type 2 triangles: for positive integers `ℓ` and `q` with
`2 * q ^ 2 + 2 ≤ ℓ ^ 2`, taking `b = (q + ℓ) ^ 2 - q ^ 2 - 1` and `d = 2 * (q + ℓ) * q` yields
a `T₂(2, b, d)` triangle. -/
theorem familyF2_isType2Triangle {ℓ q : ℕ} (hℓ : 1 ≤ ℓ) (hq : 1 ≤ q)
    (hineq : 2 * q ^ 2 + 2 ≤ ℓ ^ 2) :
    IsType2Triangle 2 ((q + ℓ) ^ 2 - q ^ 2 - 1) (2 * (q + ℓ) * q) := by
  have hq_le : q ≤ q + ℓ := Nat.le_add_right q ℓ
  have hq2_le : q ^ 2 ≤ (q + ℓ) ^ 2 := Nat.pow_le_pow_left hq_le 2
  have hd_ge : 4 ≤ 2 * (q + ℓ) * q := by nlinarith
  have hdiff_ge : 2 * (q + ℓ) * q + 2 ≤ (q + ℓ) ^ 2 - q ^ 2 := by
    zify [hq2_le]
    nlinarith
  have hb_ge : 3 ≤ (q + ℓ) ^ 2 - q ^ 2 - 1 := by omega
  have hdb : 2 * (q + ℓ) * q ≤ (q + ℓ) ^ 2 - q ^ 2 - 1 - 1 := by omega
  have hb1 : (q + ℓ) ^ 2 - q ^ 2 - 1 + 1 = (q + ℓ) ^ 2 - q ^ 2 := by omega
  refine isType2Triangle_two_of_sq_add_sq (m := (q + ℓ) ^ 2 + q ^ 2)
    hb_ge (by omega) hdb (by positivity) ?_
  rw [hb1, Nat.add_comm]
  exact basic_principle (q + ℓ) q hq_le

/-- Concrete member of family `F₂` at `ℓ = 2`, `q = 1`, realizing `T₂(2, 7, 6)`. -/
theorem familyF2_witness : IsType2Triangle 2 7 6 :=
  familyF2_isType2Triangle (ℓ := 2) (q := 1) (by decide) (by decide) (by decide)

/-- Infinite family `S₁` of Type 1 triangles: for positive integers `q < r`, taking
`b = r ^ 2 + q ^ 2 - 1` and `d = r ^ 2 - q ^ 2` yields a `T₁(2, b, d)` triangle. -/
theorem familyS1_isType1Triangle {r q : ℕ} (hq : 1 ≤ q) (hqr : q < r) :
    IsType1Triangle 2 (r ^ 2 + q ^ 2 - 1) (r ^ 2 - q ^ 2) := by
  have hqr_le : q ≤ r := Nat.le_of_lt hqr
  have hq2_le : q ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hqr_le 2
  have hd_ge : 3 ≤ r ^ 2 - q ^ 2 := by
    have hstep : (q + 1) ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hqr 2
    have hexp : (q + 1) ^ 2 = q ^ 2 + 2 * q + 1 := by ring
    omega
  have hb_sum_ge : r ^ 2 - q ^ 2 + 2 ≤ r ^ 2 + q ^ 2 := by
    zify [hq2_le]
    nlinarith
  have hb_ge : 3 ≤ r ^ 2 + q ^ 2 - 1 := by omega
  have hdb : r ^ 2 - q ^ 2 ≤ r ^ 2 + q ^ 2 - 1 - 1 := by omega
  have hb1 : r ^ 2 + q ^ 2 - 1 + 1 = r ^ 2 + q ^ 2 := by omega
  refine isType1Triangle_two_of_sq_add_sq (m := 2 * r * q)
    hb_ge (by omega) hdb (by nlinarith) ?_
  rw [hb1]
  exact basic_principle r q hqr_le

/-- Concrete member of family `S₁` at `r = 2`, `q = 1`, realizing `T₁(2, 4, 3)`. -/
theorem familyS1_witness : IsType1Triangle 2 4 3 :=
  familyS1_isType1Triangle (r := 2) (q := 1) (by decide) (by decide)

/-- Infinite family `S₂` of Type 1 triangles: for positive integers `q` and `r` with
`q + 2 ≤ r`, taking `b = r ^ 2 + q ^ 2 - 1` and `d = 2 * r * q` yields a `T₁(2, b, d)`
triangle. -/
theorem familyS2_isType1Triangle {r q : ℕ} (hq : 1 ≤ q) (hqr : q + 2 ≤ r) :
    IsType1Triangle 2 (r ^ 2 + q ^ 2 - 1) (2 * r * q) := by
  have hqr_le : q ≤ r := by omega
  have hq2_le : q ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hqr_le 2
  have hd_ge : 6 ≤ 2 * r * q := by nlinarith
  have hb_sum_ge : 2 * r * q + 4 ≤ r ^ 2 + q ^ 2 := by nlinarith
  have hb_ge : 3 ≤ r ^ 2 + q ^ 2 - 1 := by omega
  have hdb : 2 * r * q ≤ r ^ 2 + q ^ 2 - 1 - 1 := by omega
  have hb1 : r ^ 2 + q ^ 2 - 1 + 1 = r ^ 2 + q ^ 2 := by omega
  have hm_pos : 0 < r ^ 2 - q ^ 2 := by
    have hlt : q ^ 2 < r ^ 2 := Nat.pow_lt_pow_left (by omega) (by decide)
    omega
  refine isType1Triangle_two_of_sq_add_sq (m := r ^ 2 - q ^ 2)
    hb_ge (by omega) hdb hm_pos ?_
  rw [hb1, Nat.add_comm]
  exact basic_principle r q hqr_le

/-- Concrete member of family `S₂` at `r = 3`, `q = 1`, realizing `T₁(2, 9, 6)`. -/
theorem familyS2_witness : IsType1Triangle 2 9 6 :=
  familyS2_isType1Triangle (r := 3) (q := 1) (by decide) (by decide)

/-- Infinite one-parameter family `U` of Type 1 triangles: for every integer `t ≥ 2`, taking
`b = t ^ 2` and `d = t ^ 2 - 1` yields a `T₁(2, b, d)` triangle. -/
theorem familyU_isType1Triangle {t : ℕ} (ht : 2 ≤ t) :
    IsType1Triangle 2 (t ^ 2) (t ^ 2 - 1) := by
  have ht2 : 4 ≤ t ^ 2 := by nlinarith
  have hb : 3 ≤ t ^ 2 := by omega
  have hd : 2 ≤ t ^ 2 - 1 := by omega
  refine isType1Triangle_two_of_sq_add_sq (m := 2 * t) hb hd le_rfl (by positivity) ?_
  simpa using basic_principle t 1 (by omega)

/-- Concrete member of family `U` at `t = 2`, realizing `T₁(2, 4, 3)`. -/
theorem familyU_witness : IsType1Triangle 2 4 3 :=
  familyU_isType1Triangle (t := 2) (by decide)

/-! ### Existence Corollaries and Non-Existence Remarks for k = 2 -/

/-- For every odd integer `d ≥ 3`, taking `b = (d ^ 2 - 1) / 2` gives a Type 1 triangle
`T₁(2, b, d)` via family `S₁`. -/
theorem exists_type1_exp_two_of_odd {d : ℕ} (hodd : Odd d) (hd : 3 ≤ d) :
    IsType1Triangle 2 ((d ^ 2 - 1) / 2) d := by
  obtain ⟨v, rfl⟩ := hodd
  have hv : 1 ≤ v := by omega
  have hfam := familyS1_isType1Triangle (r := v + 1) (q := v) hv (Nat.lt_succ_self v)
  have hd_eq : (v + 1) ^ 2 - v ^ 2 = 2 * v + 1 := by
    zify [Nat.pow_le_pow_left (Nat.le_succ v) 2]
    ring
  have hsum : (v + 1) ^ 2 + v ^ 2 = 2 * v ^ 2 + 2 * v + 1 := by ring
  have hsq : (2 * v + 1) ^ 2 = 4 * v ^ 2 + 4 * v + 1 := by ring
  have hb_eq : (v + 1) ^ 2 + v ^ 2 - 1 = ((2 * v + 1) ^ 2 - 1) / 2 := by omega
  rwa [hd_eq, hb_eq] at hfam

/-- For every even integer `d ≥ 6`, taking `b = d ^ 2 / 4` gives a Type 1 triangle
`T₁(2, b, d)` via family `S₂`. -/
theorem exists_type1_exp_two_of_even {d : ℕ} (heven : Even d) (hd : 6 ≤ d) :
    IsType1Triangle 2 (d ^ 2 / 4) d := by
  obtain ⟨v, rfl⟩ := heven
  have hv : 3 ≤ v := by omega
  have hfam := familyS2_isType1Triangle (r := v) (q := 1) le_rfl (by omega)
  have hd_eq : 2 * v * 1 = v + v := by ring
  have hsq : (v + v) ^ 2 = 4 * v ^ 2 := by ring
  have hb_eq : v ^ 2 + 1 ^ 2 - 1 = (v + v) ^ 2 / 4 := by omega
  rwa [hd_eq, hb_eq] at hfam

/-- There is no base `b` for which `T₁(2, b, 2)` is a Type 1 repeated-digit triangle. -/
theorem no_type1_exp_two_digit_two (b : ℕ) : ¬ IsType1Triangle 2 b 2 := by
  rintro ⟨hb, -, -, -, y, -, hpt⟩
  have hsq : (2 ^ 2) ^ 2 + y ^ 2 = (2 * (b + 1)) ^ 2 := by
    have h0 := sq_add_sq_of_pythagoreanTriple hpt
    rwa [repdigit_two] at h0
  have hy4 : y ^ 2 = 4 * ((b + 1) ^ 2 - 4) := by
    have hb4 : 4 ≤ (b + 1) ^ 2 := by nlinarith
    zify [hb4] at hsq ⊢
    linarith
  obtain ⟨u, rfl⟩ := exists_half_of_sq_add_four_mul hy4
  have heq : 4 + u ^ 2 = (b + 1) ^ 2 := by linarith
  have hu_lt : u < b + 1 := by nlinarith
  have hprod : (b + 1 - u) * (b + 1 + u) = 4 := by
    zify [Nat.le_of_lt hu_lt]
    linarith
  nlinarith

/-- There is no base `b` for which `T₁(2, b, 4)` is a Type 1 repeated-digit triangle. -/
theorem no_type1_exp_two_digit_four (b : ℕ) : ¬ IsType1Triangle 2 b 4 := by
  rintro ⟨-, -, hdb, -, y, -, hpt⟩
  have hb5 : 5 ≤ b := by omega
  have hsq : (4 ^ 2) ^ 2 + y ^ 2 = (4 * (b + 1)) ^ 2 := by
    have h0 := sq_add_sq_of_pythagoreanTriple hpt
    rwa [repdigit_two] at h0
  have hy4 : y ^ 2 = 4 * (4 * (b + 1) ^ 2 - 64) := by
    have hb64 : 64 ≤ 4 * (b + 1) ^ 2 := by nlinarith
    zify [hb64] at hsq ⊢
    linarith
  obtain ⟨y₁, rfl⟩ := exists_half_of_sq_add_four_mul hy4
  have hy₁4 : y₁ ^ 2 = 4 * ((b + 1) ^ 2 - 16) := by
    have hb16 : 16 ≤ (b + 1) ^ 2 := by nlinarith
    zify [hb16] at hsq ⊢
    linarith
  obtain ⟨u, rfl⟩ := exists_half_of_sq_add_four_mul hy₁4
  have heq : 16 + u ^ 2 = (b + 1) ^ 2 := by linarith
  have hu_lt : u < b + 1 := by nlinarith
  have hprod : (b + 1 - u) * (b + 1 + u) = 16 := by
    zify [Nat.le_of_lt hu_lt]
    linarith
  have hpos : 1 ≤ b + 1 - u := by omega
  have hbound : b + 1 - u ≤ 2 := by nlinarith
  interval_cases hdiff : b + 1 - u <;> omega

/-- For every odd integer `d ≥ 5`, taking `b = (d ^ 2 - 3) / 2` gives a Type 2 triangle
`T₂(2, b, d)` via family `F₁`. -/
theorem exists_type2_exp_two_of_odd {d : ℕ} (hodd : Odd d) (hd : 5 ≤ d) :
    IsType2Triangle 2 ((d ^ 2 - 3) / 2) d := by
  obtain ⟨q, rfl⟩ := hodd
  have hq : 2 ≤ q := by omega
  have hineq : 1 ^ 2 + 2 ≤ 2 * q ^ 2 := by nlinarith
  have hfam := familyF1_isType2Triangle (ℓ := 1) (q := q) le_rfl (by omega) hineq
  have hd_eq : (q + 1) ^ 2 - q ^ 2 = 2 * q + 1 := by
    zify [Nat.pow_le_pow_left (Nat.le_succ q) 2]
    ring
  have hmul : 2 * (q + 1) * q = 2 * q ^ 2 + 2 * q := by ring
  have hsq : (2 * q + 1) ^ 2 = 4 * q ^ 2 + 4 * q + 1 := by ring
  have hb_eq : 2 * (q + 1) * q - 1 = ((2 * q + 1) ^ 2 - 3) / 2 := by omega
  rwa [hd_eq, hb_eq] at hfam

/-- For every even integer `d ≥ 6`, taking `b = (d ^ 2 - 8) / 4` gives a Type 2 triangle
`T₂(2, b, d)` via family `F₂`. -/
theorem exists_type2_exp_two_of_even {d : ℕ} (heven : Even d) (hd : 6 ≤ d) :
    IsType2Triangle 2 ((d ^ 2 - 8) / 4) d := by
  obtain ⟨r, rfl⟩ := heven
  have hr : 3 ≤ r := by omega
  have hineq : 2 * 1 ^ 2 + 2 ≤ (r - 1) ^ 2 := by
    zify [show 1 ≤ r by omega]
    nlinarith
  have hfam := familyF2_isType2Triangle (ℓ := r - 1) (q := 1) (by omega) le_rfl hineq
  have hqr : 1 + (r - 1) = r := by omega
  have hd_eq : 2 * (1 + (r - 1)) * 1 = r + r := by omega
  have hsq : (r + r) ^ 2 = 4 * r ^ 2 := by ring
  have hb_eq : (1 + (r - 1)) ^ 2 - 1 ^ 2 - 1 = ((r + r) ^ 2 - 8) / 4 := by
    rw [hqr]
    omega
  rwa [hd_eq, hb_eq] at hfam

end Papers.arxiv_0908_3866
