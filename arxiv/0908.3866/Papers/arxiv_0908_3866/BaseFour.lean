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

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Base-4 Repeated-Digit Pythagorean Triangles (Theorems 1 and 2)

This module formalizes Section 5 (Theorems 1 and 2) of Muzaffar and Zelator (`arXiv:0908.3866v1`),
determining all base-`4` Pythagorean triangles of Type 1 and Type 2.

## Main declarations

* `Papers.«arxiv-0908.3866».no_type2_base_four` (Theorem 1): there exists no Type 2 Pythagorean
  triangle `T₂(k, 4, d)`.
* `Papers.«arxiv-0908.3866».type1_base_four_iff` (Theorem 2): `T₁(k, 4, d)` exists if and only if
  `k = 2` and `d = 3`.
* `Papers.«arxiv-0908.3866».type1_base_four_unique_sides` (Theorem 2): the unique `T₁(k, 4, d)`
  triangle `T₁(2, 4, 3)` has side lengths `9`, `12`, and `15`.

## Source correspondence

* `main.tex` (`arXiv:0908.3866v1`):
  * Section 5 Theorem 1 (lines 165–254) — `no_type2_base_four`
  * Section 5 Theorem 2 (lines 257–483) — `type1_base_four_iff`, `type1_base_four_unique_sides`
-/

public section

namespace Papers.arxiv_0908_3866

/-! ### Base-4 Repdigit Identities and Modular Helpers -/

/-- Closed-form product identity `3 * repdigit 4 d k = d * (4 ^ k - 1)`. -/
private lemma three_mul_repdigit_four (d k : ℕ) : 3 * repdigit 4 d k = d * (4 ^ k - 1) := by
  simpa using sub_one_mul_repdigit 4 d k

/-- In base `4` with digit `3`, `repdigit 4 3 k = 4 ^ k - 1`. -/
private lemma repdigit_four_three (k : ℕ) : repdigit 4 3 k = 4 ^ k - 1 := by
  have h := three_mul_repdigit_four 3 k
  omega

/-- For `1 ≤ k`, `4 ^ k - 1` is odd. -/
private lemma odd_four_pow_sub_one {k : ℕ} (hk : 1 ≤ k) : Odd (4 ^ k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hpow : 4 ^ (1 + m) = 4 * 4 ^ m := by rw [pow_add, pow_one]
  have hpos : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by decide)
  exact ⟨2 * 4 ^ m - 1, by omega⟩

/-- For `1 ≤ k`, `repdigit 4 2 k ≡ 2 [MOD 4]`. -/
private lemma repdigit_four_two_mod_four {k : ℕ} (hk : 1 ≤ k) : repdigit 4 2 k % 4 = 2 := by
  have h3 := three_mul_repdigit_four 2 k
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hpow : 4 ^ (1 + m) = 4 * 4 ^ m := by rw [pow_add, pow_one]
  have hpos : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by decide)
  omega

/-- For `1 ≤ k`, `4` does not divide `repdigit 4 2 k`. -/
private lemma not_four_dvd_repdigit_four_two {k : ℕ} (hk : 1 ≤ k) : ¬ 4 ∣ repdigit 4 2 k := by
  have hmod := repdigit_four_two_mod_four hk
  omega

/-- For `1 ≤ k`, `(2 * (4 ^ k - 1)) % 4 = 2`. -/
private lemma two_mul_four_pow_sub_one_mod_four {k : ℕ} (hk : 1 ≤ k) :
    (2 * (4 ^ k - 1)) % 4 = 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hpow : 4 ^ (1 + m) = 4 * 4 ^ m := by rw [pow_add, pow_one]
  have hpos : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by decide)
  omega

/-! ### Theorem 1: Non-Existence of Base-4 Type 2 Triangles -/

/-- Case `d = 2` of Theorem 1: there is no Pythagorean triple `(2 ^ k, repdigit 4 2 k, z)` with
`2 ≤ k` and `0 < z`. -/
private lemma no_type2_base_four_d2 {k : ℕ} (hk : 2 ≤ k) :
    ¬ ∃ z : ℕ, 0 < z ∧ PythagoreanTriple (2 ^ k) (repdigit 4 2 k) z := by
  rintro ⟨z, hz, hpt⟩
  have ha : 0 < 2 ^ k := pow_pos (by decide) k
  have hb : 0 < repdigit 4 2 k := repdigit_pos (by decide) (by omega)
  obtain ⟨δ, m, n, _, hn, hnm, hcop, hpar, hlegs, _⟩ :=
    (pythagoreanTriple_pos_classification ha hb hz).mp hpt
  have h4 : 4 ∣ δ * (2 * m * n) := four_dvd_mul_two_mul δ hpar
  rcases hlegs with ⟨_, hb_eq⟩ | ⟨ha_eq, hb_eq⟩
  · exact not_four_dvd_repdigit_four_two (by omega) (hb_eq ▸ h4)
  · obtain ⟨rfl, u, v, hu, rfl, rfl, huvk⟩ :=
      eq_pow_two_of_mul_two_mul_eq_pow_two hn hnm hcop ha_eq.symm
    have h2e : 2 * (4 ^ k - 1) = 3 * 2 ^ v * ((2 ^ u) ^ 2 - 1) := by
      have h3 := three_mul_repdigit_four 2 k
      rw [hb_eq] at h3
      calc
        2 * (4 ^ k - 1) = 3 * (2 ^ v * ((2 ^ u) ^ 2 - 1 ^ 2)) := h3.symm
        _ = 3 * 2 ^ v * ((2 ^ u) ^ 2 - 1) := by ring
    have hu_sq_odd : Odd ((2 ^ u) ^ 2 - 1) := by
      obtain ⟨c, hc⟩ := (dvd_pow_self 2 (by omega) : 2 ∣ 2 ^ u)
      have hc1 : 1 ≤ c := by have := pow_pos (by decide : 0 < 2) u; omega
      have hsq : (2 ^ u) ^ 2 = 4 * c ^ 2 := by rw [hc]; ring
      have hc2 : 1 ≤ c ^ 2 := Nat.one_le_pow 2 c hc1
      exact ⟨2 * c ^ 2 - 1, by omega⟩
    have hv1 : v = 1 := by
      by_cases hv0 : v = 0
      · subst hv0; simp only [pow_zero, mul_one] at h2e; obtain ⟨q, hq⟩ := hu_sq_odd; omega
      · by_cases hv2 : 2 ≤ v
        · have h4_rhs : 4 ∣ 3 * 2 ^ v * ((2 ^ u) ^ 2 - 1) :=
            dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 2 hv2) 3) _
          have hmod := two_mul_four_pow_sub_one_mod_four (by omega : 1 ≤ k)
          rw [h2e] at hmod; obtain ⟨q, hq⟩ := h4_rhs; omega
        · omega
    subst hv1
    have hk_eq : k = u + 2 := by omega
    subst hk_eq
    have hpow_four : 4 ^ (u + 2) = 16 * 2 ^ (2 * u) := by
      calc
        4 ^ (u + 2) = 4 ^ 2 * (2 ^ 2) ^ u := by rw [pow_add]; norm_num; ring
        _ = 16 * 2 ^ (2 * u) := by rw [← pow_mul]; norm_num
    have hpow_sq : (2 ^ u) ^ 2 = 2 ^ (2 * u) := by rw [← pow_mul, Nat.mul_comm]
    rw [hpow_four, hpow_sq] at h2e
    have hpos_pow : 1 ≤ 2 ^ (2 * u) := Nat.one_le_two_pow
    have heq_step : 2 ^ (2 * u + 3) + 1 = 3 * 2 ^ (2 * u - 1) := by
      have hsub : 2 * u = (2 * u - 1) + 1 := by omega
      have h_split1 : 2 ^ (2 * u) = 2 * 2 ^ (2 * u - 1) := by conv_lhs => rw [hsub, pow_succ']
      have h_split2 : 2 ^ (2 * u + 3) = 16 * 2 ^ (2 * u - 1) := by
        calc
          2 ^ (2 * u + 3) = 8 * 2 ^ (2 * u) := by rw [pow_add]; norm_num; ring
          _ = 16 * 2 ^ (2 * u - 1) := by rw [h_split1]; ring
      rw [h_split1] at h2e
      rw [h_split2]
      have hpos' : 1 ≤ 2 ^ (2 * u - 1) := Nat.one_le_two_pow
      omega
    obtain ⟨q, hq⟩ :=
      (dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) 3 : 2 ∣ 3 * 2 ^ (2 * u - 1))
    omega

/-- Case `d = 3` of Theorem 1: there is no Pythagorean triple `(3 ^ k, repdigit 4 3 k, z)` with
`2 ≤ k` and `0 < z`. -/
private lemma no_type2_base_four_d3 {k : ℕ} (hk : 2 ≤ k) :
    ¬ ∃ z : ℕ, 0 < z ∧ PythagoreanTriple (3 ^ k) (repdigit 4 3 k) z := by
  rintro ⟨z, hz, hpt⟩
  have ha : 0 < 3 ^ k := pow_pos (by decide) k
  have hb : 0 < repdigit 4 3 k := repdigit_pos (by decide) (by omega)
  obtain ⟨δ, m, n, _, _, _, _, hpar, hlegs, _⟩ :=
    (pythagoreanTriple_pos_classification ha hb hz).mp hpt
  obtain ⟨q, hq⟩ := four_dvd_mul_two_mul δ hpar
  rcases hlegs with ⟨_, hb_eq⟩ | ⟨ha_eq, _⟩
  · have hodd : Odd (repdigit 4 3 k) := by
      rw [repdigit_four_three]; exact odd_four_pow_sub_one (by omega)
    obtain ⟨r, hr⟩ := hodd
    rw [hb_eq, hq] at hr
    omega
  · obtain ⟨r, hr⟩ := (Odd.pow (by decide : Odd 3) : Odd (3 ^ k))
    rw [ha_eq, hq] at hr
    omega

/-- **Theorem 1** (Muzaffar–Zelator, `arXiv:0908.3866v1`, Section 5): there exists no Type 2
Pythagorean triangle `T₂(k, 4, d)`. -/
theorem no_type2_base_four (k d : ℕ) : ¬ IsType2Triangle k 4 d := by
  rintro ⟨_, hd2, hd3, hk, hex⟩
  have hd_cases : d = 2 ∨ d = 3 := by omega
  rcases hd_cases with rfl | rfl
  · exact no_type2_base_four_d2 hk hex
  · exact no_type2_base_four_d3 hk hex

/-! ### Theorem 2: Classification of Base-4 Type 1 Triangles -/

/-- Auxiliary congruence `64 ^ q % 9 = 1`. -/
private lemma sixty_four_pow_mod_nine (q : ℕ) : 64 ^ q % 9 = 1 := by
  induction q with
  | zero => decide
  | succ q ih => rw [pow_succ]; omega

/-- Residue of `4 ^ k - 1` modulo `9` according to `k % 3`. -/
private lemma four_pow_sub_one_mod_nine (k : ℕ) :
    (k % 3 = 0 → (4 ^ k - 1) % 9 = 0) ∧
      (k % 3 = 1 → (4 ^ k - 1) % 9 = 3) ∧
      (k % 3 = 2 → (4 ^ k - 1) % 9 = 6) := by
  have hk_split : k = 3 * (k / 3) + k % 3 := (Nat.div_add_mod k 3).symm
  have h64 : 64 ^ (k / 3) % 9 = 1 := sixty_four_pow_mod_nine (k / 3)
  have hpow : 4 ^ k = 64 ^ (k / 3) * 4 ^ (k % 3) := by
    conv_lhs => rw [hk_split, pow_add, pow_mul]
    norm_num
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · rw [hpow, h0, pow_zero, mul_one]; omega
  · rw [hpow, h1, pow_one]; omega
  · rw [hpow, h2]; norm_num at *; omega

/-- If `9 ∣ 2 * (4 ^ k - 1)`, then `3 ∣ k`. -/
private lemma three_dvd_of_nine_dvd_two_mul_four_pow_sub_one {k : ℕ}
    (h9 : 9 ∣ 2 * (4 ^ k - 1)) : 3 ∣ k := by
  obtain ⟨_, h1, h2⟩ := four_pow_sub_one_mod_nine k
  have hmod_lt : k % 3 < 3 := Nat.mod_lt k (by decide)
  obtain ⟨q, hq⟩ := h9
  have hk0 : k % 3 = 0 := by
    by_cases c0 : k % 3 = 0
    · exact c0
    · by_cases c1 : k % 3 = 1
      · have := h1 c1; omega
      · have := h2 (by omega); omega
  exact Nat.dvd_of_mod_eq_zero hk0

/-- Congruence `3 ^ (2 * w) % 8 = 1` for all `w : ℕ`. -/
private lemma three_pow_two_mul_mod_eight (w : ℕ) : 3 ^ (2 * w) % 8 = 1 := by
  induction w with
  | zero => decide
  | succ w ih =>
    have h : 3 ^ (2 * (w + 1)) = 3 ^ (2 * w) * 9 := by
      rw [show 2 * (w + 1) = 2 * w + 2 by omega, pow_add]; norm_num
    rw [h]; omega

/-- In equation `(5)`, `v` must be odd when `2 ≤ k`. -/
private lemma odd_of_two_mul_four_pow_sub_one_eq_three_pow {k v w : ℕ} (hk : 2 ≤ k)
    (heq : 2 * (4 ^ k - 1) = 3 ^ v * (3 ^ (2 * w) + 1)) : Odd v := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hpow4 : 4 ^ (2 + m) = 16 * 4 ^ m := by rw [pow_add]; norm_num
  have hpos4 : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by decide)
  have hlhs : (2 * (4 ^ (2 + m) - 1)) % 8 = 6 := by rw [hpow4]; omega
  have hw : 3 ^ (2 * w) % 8 = 1 := three_pow_two_mul_mod_eight w
  by_contra hnot_odd
  obtain ⟨t, rfl⟩ := Nat.not_odd_iff_even.mp hnot_odd
  have hv_mod : 3 ^ (t + t) % 8 = 1 := by
    rw [show t + t = 2 * t by omega]
    exact three_pow_two_mul_mod_eight t
  have hw1 : (3 ^ (2 * w) + 1) % 8 = 2 := by omega
  rw [heq, Nat.mul_mod, hv_mod, hw1] at hlhs
  omega

/-- Congruence `3 ^ (4 * t) % 16 = 1` for all `t : ℕ`. -/
private lemma three_pow_four_mul_mod_sixteen (t : ℕ) : 3 ^ (4 * t) % 16 = 1 := by
  induction t with
  | zero => decide
  | succ t ih =>
    have h : 3 ^ (4 * (t + 1)) = 3 ^ (4 * t) * 81 := by
      rw [show 4 * (t + 1) = 4 * t + 4 by omega, pow_add]; norm_num
    rw [h]; omega

/-- In equation `(5)`, `w` must also be odd when `2 ≤ k` and `v` is odd. -/
private lemma odd_second_of_two_mul_four_pow_sub_one_eq_three_pow {k v w : ℕ} (hk : 2 ≤ k)
    (hv : Odd v) (heq : 2 * (4 ^ k - 1) = 3 ^ v * (3 ^ (2 * w) + 1)) : Odd w := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hpow4 : 4 ^ (2 + m) = 16 * 4 ^ m := by rw [pow_add]; norm_num
  have hpos4 : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by decide)
  have hlhs : (2 * (4 ^ (2 + m) - 1)) % 16 = 14 := by rw [hpow4]; omega
  by_contra hnot_odd
  obtain ⟨s, rfl⟩ := Nat.not_odd_iff_even.mp hnot_odd
  have hw_mod : 3 ^ (2 * (s + s)) % 16 = 1 := by
    rw [show 2 * (s + s) = 4 * s by omega]
    exact three_pow_four_mul_mod_sixteen s
  have hv_split : v = 4 * (v / 4) + v % 4 := (Nat.div_add_mod v 4).symm
  have h4t : 3 ^ (4 * (v / 4)) % 16 = 1 := three_pow_four_mul_mod_sixteen (v / 4)
  obtain ⟨r, hr⟩ := hv
  have hv_rem : v % 4 = 1 ∨ v % 4 = 3 := by omega
  have hv_mod : (2 * 3 ^ v) % 16 = 6 := by
    rcases hv_rem with h1 | h3
    · have hp : 3 ^ v = 3 ^ (4 * (v / 4)) * 3 := by
        conv_lhs => rw [hv_split, h1, pow_add, pow_one]
      rw [hp]; omega
    · have hp : 3 ^ v = 3 ^ (4 * (v / 4)) * 27 := by
        conv_lhs => rw [hv_split, h3, pow_add]; norm_num
      rw [hp]; omega
  rw [heq] at hlhs
  have hw1_mod : (3 ^ (2 * (s + s)) + 1) % 16 = 2 := by omega
  have hrhs : (3 ^ v * (3 ^ (2 * (s + s)) + 1)) % 16 = ((3 ^ v % 16) * 2) % 16 := by
    rw [Nat.mul_mod, hw1_mod]
  have h2_mod : (2 * 3 ^ v) % 16 = ((3 ^ v % 16) * 2) % 16 := by
    rw [Nat.mul_comm, Nat.mul_mod]
  omega

/-- Auxiliary congruence `729 ^ q % 7 = 1`. -/
private lemma seven_twenty_nine_pow_mod_seven (q : ℕ) : 729 ^ q % 7 = 1 := by
  induction q with
  | zero => decide
  | succ q ih => rw [pow_succ]; omega

/-- For odd `w`, `7` does not divide `3 ^ (2 * w) + 1`. -/
private lemma three_pow_two_mul_add_one_not_dvd_seven {w : ℕ} (hw : Odd w) :
    ¬ 7 ∣ 3 ^ (2 * w) + 1 := by
  have hw_split : w = 6 * (w / 6) + w % 6 := (Nat.div_add_mod w 6).symm
  have hpow : 3 ^ (2 * w) = 729 ^ (2 * (w / 6)) * 3 ^ (2 * (w % 6)) := by
    calc
      3 ^ (2 * w) = 3 ^ (6 * (2 * (w / 6)) + 2 * (w % 6)) := by congr 1; omega
      _ = (3 ^ 6) ^ (2 * (w / 6)) * 3 ^ (2 * (w % 6)) := by rw [pow_add, pow_mul]
      _ = 729 ^ (2 * (w / 6)) * 3 ^ (2 * (w % 6)) := by norm_num
  have h729 : 729 ^ (2 * (w / 6)) % 7 = 1 := seven_twenty_nine_pow_mod_seven (2 * (w / 6))
  obtain ⟨r, hr⟩ := hw
  have hrem : w % 6 = 1 ∨ w % 6 = 3 ∨ w % 6 = 5 := by omega
  have hnot0 : (3 ^ (2 * w) + 1) % 7 ≠ 0 := by
    rcases hrem with h1 | h3 | h5
    · rw [hpow, h1]; norm_num at *; omega
    · rw [hpow, h3]; norm_num at *; omega
    · rw [hpow, h5]; norm_num at *; omega
  omega

/-- Subcase 1a of Theorem 2: `v ≥ 2` leads to a contradiction modulo `7`. -/
private lemma no_type1_base_four_d3_ge_two {k v w : ℕ} (hk : 2 ≤ k) (hv : 2 ≤ v)
    (hvwk : v + w = k) (heq : 2 * (4 ^ k - 1) = 3 ^ v * (3 ^ (2 * w) + 1)) : False := by
  have h9_dvd : 9 ∣ 2 * (4 ^ k - 1) := by
    rw [heq]; exact dvd_mul_of_dvd_left (pow_dvd_pow 3 hv) _
  have h3k : 3 ∣ k := three_dvd_of_nine_dvd_two_mul_four_pow_sub_one h9_dvd
  have hv_odd : Odd v := odd_of_two_mul_four_pow_sub_one_eq_three_pow hk heq
  have hw_odd : Odd w := odd_second_of_two_mul_four_pow_sub_one_eq_three_pow hk hv_odd heq
  have hk_even : 2 ∣ k := by
    obtain ⟨a, ha⟩ := hv_odd
    obtain ⟨b, hb⟩ := hw_odd
    exact ⟨a + b + 1, by omega⟩
  have h6k : 6 ∣ k := by omega
  obtain ⟨q, rfl⟩ := h6k
  have h64 : 64 ^ (2 * q) % 7 = 1 := by
    induction 2 * q with
    | zero => decide
    | succ t ih => rw [pow_succ]; omega
  have hpow4 : 4 ^ (6 * q) = 64 ^ (2 * q) := by
    calc
      4 ^ (6 * q) = (4 ^ 3) ^ (2 * q) := by rw [← pow_mul]; congr 1; omega
      _ = 64 ^ (2 * q) := by norm_num
  have hpos64 : 1 ≤ 64 ^ (2 * q) := Nat.one_le_pow (2 * q) 64 (by decide)
  have h7_lhs : 7 ∣ 2 * (4 ^ (6 * q) - 1) := by rw [hpow4]; omega
  rw [heq] at h7_lhs
  rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 7)).mp h7_lhs with h7_v | h7_w
  · have h7_3 : 7 ∣ 3 := Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 7) h7_v
    omega
  · exact three_pow_two_mul_add_one_not_dvd_seven hw_odd h7_w

/-- Exponential growth bound `2 ^ (2 * k + 1) < 3 ^ (2 * k - 1)` for `3 ≤ k`. -/
private lemma type1_base_four_d3_growth {k : ℕ} (hk : 3 ≤ k) :
    2 ^ (2 * k + 1) < 3 ^ (2 * k - 1) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h_lhs : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]; norm_num; ring
    have h_rhs : 3 ^ (2 * (k + 1) - 1) = 9 * 3 ^ (2 * k - 1) := by
      rw [show 2 * (k + 1) - 1 = (2 * k - 1) + 2 by omega, pow_add]; norm_num; ring
    rw [h_lhs, h_rhs]; omega

/-- Subcase 1b of Theorem 2: `v < 2` (`v = 0` or `v = 1`) forces `k = 2`. -/
private lemma type1_base_four_d3_lt_two {k v w : ℕ} (hk : 2 ≤ k) (hv : v < 2)
    (hvwk : v + w = k) (heq : 2 * (4 ^ k - 1) = 3 ^ v * (3 ^ (2 * w) + 1)) : k = 2 := by
  have hv_cases : v = 0 ∨ v = 1 := by omega
  rcases hv_cases with rfl | rfl
  · have hwk : w = k := by omega
    subst w
    simp only [pow_zero, one_mul] at heq
    have hpow_split : 3 ^ (2 * k) = 3 ^ (2 * (k - 1)) * 9 := by
      rw [show 2 * k = 2 * (k - 1) + 2 by omega, pow_add]; norm_num
    have hw_mod : 3 ^ (2 * (k - 1)) % 8 = 1 := three_pow_two_mul_mod_eight (k - 1)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hpow4 : 4 ^ (2 + m) = 16 * 4 ^ m := by rw [pow_add]; norm_num
    have hpos4 : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by decide)
    omega
  · have hwk : w = k - 1 := by omega
    subst w
    have hpow3 : 3 ^ 1 * (3 ^ (2 * (k - 1)) + 1) = 3 ^ (2 * k - 1) + 3 := by
      have h_exp : 3 ^ (2 * k - 1) = 3 * 3 ^ (2 * (k - 1)) := by
        rw [show 2 * k - 1 = 2 * (k - 1) + 1 by omega, pow_succ']
      rw [h_exp]; ring
    have hpow4 : 2 * 4 ^ k = 2 ^ (2 * k + 1) := by
      calc
        2 * 4 ^ k = 2 * (2 ^ 2) ^ k := by norm_num
        _ = 2 ^ (2 * k + 1) := by rw [← pow_mul, pow_succ']
    have hpos4 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
    have heq' : 2 ^ (2 * k + 1) = 3 ^ (2 * k - 1) + 5 := by omega
    by_contra hk_ne
    have hlt := type1_base_four_d3_growth (by omega : 3 ≤ k)
    omega

/-- Case `d = 3` of Theorem 2: any `T₁(k, 4, 3)` triangle has `k = 2`. -/
private lemma type1_base_four_d3 {k : ℕ} (hk : 2 ≤ k)
    (hex : ∃ y : ℕ, 0 < y ∧ PythagoreanTriple (3 ^ k) y (repdigit 4 3 k)) : k = 2 := by
  obtain ⟨y, hy, hpt⟩ := hex
  have ha : 0 < 3 ^ k := pow_pos (by decide) k
  have hc : 0 < repdigit 4 3 k := repdigit_pos (by decide) (by omega)
  obtain ⟨δ, m, n, _, hn, hnm, hcop, hpar, hlegs, hc_eq⟩ :=
    (pythagoreanTriple_pos_classification ha hy hc).mp hpt
  have h4 : 4 ∣ δ * (2 * m * n) := four_dvd_mul_two_mul δ hpar
  rcases hlegs with ⟨ha_eq, _⟩ | ⟨ha_eq, _⟩
  · obtain ⟨v, w, _, rfl, hsub, hadd, hvwk⟩ :=
      eq_pow_three_of_mul_sq_sub_sq_eq_pow_three hn hnm hcop ha_eq.symm
    have h2mn : 2 * (m ^ 2 + n ^ 2) = 3 ^ (2 * w) + 1 := by
      have hsq_id : (m - n) ^ 2 + (m + n) ^ 2 = 2 * (m ^ 2 + n ^ 2) := by
        zify [Nat.le_of_lt hnm]; ring
      rw [hsub, hadd] at hsq_id
      have hpow_w : (3 ^ w) ^ 2 = 3 ^ (2 * w) := by rw [← pow_mul, Nat.mul_comm]
      omega
    have heq5 : 2 * (4 ^ k - 1) = 3 ^ v * (3 ^ (2 * w) + 1) := by
      calc
        2 * (4 ^ k - 1) = 2 * repdigit 4 3 k := by rw [repdigit_four_three]
        _ = 2 * (3 ^ v * (m ^ 2 + n ^ 2)) := by rw [hc_eq]
        _ = 3 ^ v * (2 * (m ^ 2 + n ^ 2)) := by ring
        _ = 3 ^ v * (3 ^ (2 * w) + 1) := by rw [h2mn]
    by_cases hv2 : 2 ≤ v
    · exact False.elim (no_type1_base_four_d3_ge_two hk hv2 hvwk heq5)
    · exact type1_base_four_d3_lt_two hk (by omega) hvwk heq5
  · obtain ⟨r, hr⟩ := (Odd.pow (by decide : Odd 3) : Odd (3 ^ k))
    obtain ⟨q, hq⟩ := h4
    omega

/-- Case `d = 2` of Theorem 2: there is no `T₁(k, 4, 2)` triangle. -/
private lemma no_type1_base_four_d2 {k : ℕ} (hk : 2 ≤ k) :
    ¬ ∃ y : ℕ, 0 < y ∧ PythagoreanTriple (2 ^ k) y (repdigit 4 2 k) := by
  rintro ⟨y, hy, hpt⟩
  have ha : 0 < 2 ^ k := pow_pos (by decide) k
  have hc : 0 < repdigit 4 2 k := repdigit_pos (by decide) (by omega)
  obtain ⟨δ, m, n, _, hn, hnm, hcop, hpar, hlegs, hc_eq⟩ :=
    (pythagoreanTriple_pos_classification ha hy hc).mp hpt
  rcases hlegs with ⟨ha_eq, _⟩ | ⟨ha_eq, _⟩
  · obtain ⟨⟨r, hr⟩, _⟩ := odd_three_le_sq_sub_sq hn hnm hpar
    have hdvd : m ^ 2 - n ^ 2 ∣ 2 ^ k := ⟨δ, by linarith⟩
    obtain ⟨a, _, ha_pow⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    rcases a with _ | a
    · simp only [pow_zero] at ha_pow; omega
    · obtain ⟨q, hq⟩ := (dvd_pow_self 2 (by omega) : 2 ∣ 2 ^ (a + 1))
      omega
  · obtain ⟨rfl, t, u, ht, rfl, rfl, htuk⟩ :=
      eq_pow_two_of_mul_two_mul_eq_pow_two hn hnm hcop ha_eq.symm
    have heq6 : 2 * (4 ^ k - 1) = 3 * 2 ^ u * ((2 ^ t) ^ 2 + 1) := by
      have h3 := three_mul_repdigit_four 2 k
      rw [hc_eq] at h3
      calc
        2 * (4 ^ k - 1) = 3 * (2 ^ u * ((2 ^ t) ^ 2 + 1 ^ 2)) := h3.symm
        _ = 3 * 2 ^ u * ((2 ^ t) ^ 2 + 1) := by ring
    have ht_odd : Odd ((2 ^ t) ^ 2 + 1) := by
      obtain ⟨c, hc⟩ := (dvd_pow_self 2 (by omega) : 2 ∣ 2 ^ t)
      exact ⟨2 * c ^ 2, by rw [hc]; ring⟩
    have hu1 : u = 1 := by
      by_cases hu0 : u = 0
      · subst hu0; simp only [pow_zero, mul_one] at heq6; obtain ⟨q, hq⟩ := ht_odd; omega
      · by_cases hu2 : 2 ≤ u
        · have h4_rhs : 4 ∣ 3 * 2 ^ u * ((2 ^ t) ^ 2 + 1) :=
            dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 2 hu2) 3) _
          have hmod := two_mul_four_pow_sub_one_mod_four (by omega : 1 ≤ k)
          rw [heq6] at hmod; obtain ⟨q, hq⟩ := h4_rhs; omega
        · omega
    subst hu1
    have ht_eq : t = k - 2 := by omega
    have hk3 : 3 ≤ k := by omega
    rw [ht_eq] at heq6
    have hpow4 : 4 ^ k = 4 * 4 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    have hpow2 : (2 ^ (k - 2)) ^ 2 = 4 * 2 ^ (2 * k - 6) := by
      calc
        (2 ^ (k - 2)) ^ 2 = 2 ^ (2 * (k - 2)) := by rw [← pow_mul, Nat.mul_comm]
        _ = 2 ^ 2 * 2 ^ (2 * k - 6) := by rw [← pow_add]; congr 1; omega
        _ = 4 * 2 ^ (2 * k - 6) := by norm_num
    rw [hpow4, hpow2] at heq6
    have hpos4 : 1 ≤ 4 ^ (k - 1) := Nat.one_le_pow (k - 1) 4 (by decide)
    have heq7 : 4 ^ (k - 1) - 1 = 3 * 2 ^ (2 * k - 6) := by omega
    have hodd_lhs : Odd (4 ^ (k - 1) - 1) := odd_four_pow_sub_one (by omega)
    have h_exp0 : 2 * k - 6 = 0 := by
      by_contra hne
      obtain ⟨q, hq⟩ := dvd_mul_of_dvd_right (dvd_pow_self 2 hne) 3
      obtain ⟨r, hr⟩ := hodd_lhs
      omega
    have hk_eq3 : k = 3 := by omega
    subst hk_eq3
    norm_num at heq7

/-- **Theorem 2 (Classification)** (Muzaffar–Zelator, `arXiv:0908.3866v1`, Section 5): a Type 1
triangle `T₁(k, 4, d)` exists if and only if `k = 2` and `d = 3`. -/
theorem type1_base_four_iff (k d : ℕ) : IsType1Triangle k 4 d ↔ k = 2 ∧ d = 3 := by
  constructor
  · rintro ⟨_, hd2, hd3, hk, hex⟩
    have hd_cases : d = 2 ∨ d = 3 := by omega
    rcases hd_cases with rfl | rfl
    · exact False.elim (no_type1_base_four_d2 hk hex)
    · exact ⟨type1_base_four_d3 hk hex, rfl⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨by decide, by decide, by decide, by decide, 12, by decide, ?_⟩
    rw [PythagoreanTriple, repdigit_two]
    norm_num

/-- **Theorem 2 (Side Lengths)** (Muzaffar–Zelator, `arXiv:0908.3866v1`, Section 5): the unique
Type 1 triangle `T₁(k, 4, d)` has side lengths `9`, `12`, and `15`. -/
theorem type1_base_four_unique_sides {k d y : ℕ} (h : IsType1Triangle k 4 d)
    (hy : PythagoreanTriple (d ^ k) y (repdigit 4 d k)) :
    d ^ k = 9 ∧ y = 12 ∧ repdigit 4 d k = 15 := by
  obtain ⟨rfl, rfl⟩ := (type1_base_four_iff k d).mp h
  have hleg : 3 ^ 2 = 9 := by norm_num
  have hhyp : repdigit 4 3 2 = 15 := by rw [repdigit_two]
  have hy_pos : 0 < y := by
    by_contra hy0
    have hy_eq : y = 0 := by omega
    subst hy_eq
    have heq := hy.eq
    rw [repdigit_two] at heq
    norm_num at heq
  have h12 : PythagoreanTriple (3 ^ 2) 12 (repdigit 4 3 2) := by
    rw [PythagoreanTriple, repdigit_two]
    norm_num
  have hy12 : y = 12 := pythagoreanTriple_leg_unique hy_pos (by decide) hy h12
  exact ⟨hleg, hy12, hhyp⟩

end Papers.arxiv_0908_3866
