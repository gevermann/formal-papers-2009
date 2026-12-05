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
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Base-3 and Small-Digit Repeated-Digit Pythagorean Triangles (Theorems 3, 4, and 5)

This module formalizes Section 5 (Theorems 3, 4, and 5) of Muzaffar and Zelator
(`arXiv:0908.3866v1`), establishing non-existence results for base-`3` repeated-digit Pythagorean
triangles of both types and for Type 2 triangles with exponent `k = 2` and digit `2 ≤ d ≤ 4`.

## Main declarations

* `Papers.«arxiv-0908.3866».no_type2_base_three`: Theorem 3 — there exists no Type 2 repeated-digit
  Pythagorean triangle `T₂(k, 3, d)` in base `b = 3`.
* `Papers.«arxiv-0908.3866».no_type1_base_three`: Theorem 4 — there exists no Type 1 repeated-digit
  Pythagorean triangle `T₁(k, 3, d)` in base `b = 3`.
* `Papers.«arxiv-0908.3866».no_type2_exp_two_digit_le_four`: Theorem 5 — there exists no Type 2
  repeated-digit Pythagorean triangle `T₂(2, b, d)` with exponent `k = 2` and `2 ≤ d ≤ 4`.

## Source correspondence

* `main.tex` (`arXiv:0908.3866v1`):
  * Section 5 Theorem 3 and Equations (8a)–(10) (lines 487–553) — `no_type2_base_three`
  * Section 5 Theorem 4 and Equations (11a)–(13b) (lines 557–679) — `no_type1_base_three`
  * Section 5 Theorem 5 and Equation (14) (lines 683–731) — `no_type2_exp_two_digit_le_four`

## Formalization notes

* `main.tex` (`arXiv:0908.3866v1`), line 566 (proof of Theorem 4):
  the prose prints `T_2(k,3,2)` where the theorem statement and subsequent hypotenuse formula
  `d_{k,3}` refer to a Type 1 triangle `T_1(k,3,2)`.
* `main.tex` (`arXiv:0908.3866v1`), lines 721–722 (proof of
  Theorem 5): the parenthetical inequality prints `c + b + 1 > c - (b - 1)` rather than
  `c + b + 1 > c - (b + 1)`, matching the second factor `c - (b + 1)` of Equation (14).
-/

public section

namespace Papers.arxiv_0908_3866

/-! ### Shared Base-3 Helpers (Equations (8a), (8b), (11a), (11b)) -/

/-- In base `3` with digit `2`, the `k`-digit repdigit equals `3 ^ k - 1`. -/
private lemma repdigit_three_two (k : ℕ) : repdigit 3 2 k = 3 ^ k - 1 := by
  have h := sub_one_mul_repdigit 3 2 k
  omega

/-- No positive parameters `(δ, m, n)` with `1 ≤ n < m` and `m + n` odd can satisfy
`δ * (m ^ 2 - n ^ 2) = 2 ^ k`, ruling out Cases (8a) and (11a). -/
private lemma not_mul_sq_sub_sq_eq_pow_two {δ m n k : ℕ} (hn : 1 ≤ n) (hnm : n < m)
    (hpar : (m + n) % 2 = 1) (heq : δ * (m ^ 2 - n ^ 2) = 2 ^ k) : False := by
  obtain ⟨hodd, hge⟩ := odd_three_le_sq_sub_sq hn hnm hpar
  have hdvd : m ^ 2 - n ^ 2 ∣ 2 ^ k := ⟨δ, by linarith⟩
  obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [ha] at hge
    norm_num at hge
  have h2dvd : 2 ∣ m ^ 2 - n ^ 2 := ha ▸ dvd_pow_self 2 ha0
  rcases hodd with ⟨t, ht⟩
  omega

/-! ### Theorem 3: Non-Existence of Type 2 Triangles in Base 3 -/

/-- Modulo `3` contradiction for Equation (10): `3 ^ k - 1 = 2 ^ p * (2 ^ (2 * v) - 1)` has no
solutions with `k ≥ 2`. -/
private lemma base_three_type2_eq_impossible {k p v : ℕ} (hk : 2 ≤ k)
    (heq : 3 ^ k - 1 = 2 ^ p * (2 ^ (2 * v) - 1)) : False := by
  have h3dvd : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
  have h3pos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
  have hlhs : (3 ^ k - 1) % 3 = 2 := by omega
  have h4mod : ∀ w : ℕ, 2 ^ (2 * w) % 3 = 1 := by
    intro w
    induction w with
    | zero => decide
    | succ w ih =>
      have hmul : 2 ^ (2 * (w + 1)) = 2 ^ (2 * w) * 4 := by
        rw [show 2 * (w + 1) = 2 * w + 2 by omega, pow_add]
        norm_num
      rw [hmul, Nat.mul_mod, ih]
  have h2v_pos : 1 ≤ 2 ^ (2 * v) := Nat.one_le_pow (2 * v) 2 (by decide)
  have h2v_mod : 2 ^ (2 * v) % 3 = 1 := h4mod v
  have hdvd3 : 3 ∣ 2 ^ (2 * v) - 1 := by omega
  have hrhs : (2 ^ p * (2 ^ (2 * v) - 1)) % 3 = 0 :=
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd3 (2 ^ p))
  rw [heq] at hlhs
  omega

/-- **Theorem 3** (`arXiv:0908.3866v1`, Section 5): there exists no Type 2 repeated-digit
Pythagorean triangle `T₂(k, 3, d)` in base `3`. -/
theorem no_type2_base_three (k d : ℕ) : ¬ IsType2Triangle k 3 d := by
  rintro ⟨_, hd2, hd3, hk, z, hz, hpt⟩
  have hd : d = 2 := by omega
  subst hd
  rw [repdigit_three_two] at hpt
  have ha_pos : 0 < 2 ^ k := pow_pos (by decide) k
  have hb_pos : 0 < 3 ^ k - 1 := by
    have hpow : 3 ^ 2 ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk
    omega
  obtain ⟨δ, m, n, _, hn, hnm, hcop, hpar, hcases, -⟩ :=
    (pythagoreanTriple_pos_classification ha_pos hb_pos hz).mp hpt
  rcases hcases with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact not_mul_sq_sub_sq_eq_pow_two hn hnm hpar h1.symm
  · obtain ⟨rfl, v, p, hv, rfl, rfl, -⟩ :=
      eq_pow_two_of_mul_two_mul_eq_pow_two hn hnm hcop h1.symm
    have h10 : 3 ^ k - 1 = 2 ^ p * (2 ^ (2 * v) - 1) := by
      calc
        3 ^ k - 1 = 2 ^ p * ((2 ^ v) ^ 2 - 1 ^ 2) := h2
        _ = 2 ^ p * (2 ^ (2 * v) - 1) := by
          rw [← pow_mul, mul_comm v 2, one_pow]
    exact base_three_type2_eq_impossible hk h10

/-! ### Theorem 4: Non-Existence of Type 1 Triangles in Base 3 -/

/-- Residues of `2 ^ p` modulo `3` according to the parity of `p`. -/
private lemma two_pow_mod_three (p : ℕ) :
    (p % 2 = 0 → 2 ^ p % 3 = 1) ∧ (p % 2 = 1 → 2 ^ p % 3 = 2) := by
  induction p with
  | zero => decide
  | succ p ih =>
    rw [pow_succ, Nat.mul_mod]
    constructor
    · intro hp
      have hp1 : p % 2 = 1 := by omega
      rw [ih.2 hp1]
    · intro hp
      have hp0 : p % 2 = 0 := by omega
      rw [ih.1 hp0]

/-- Considering Equation (13) modulo `3` forces `p` to be even. -/
private lemma base_three_type1_p_even {p v : ℕ}
    (heq : 3 ^ (p + v + 1) - 1 = 2 ^ p * (2 ^ (2 * v) + 1)) : p % 2 = 0 := by
  have h3dvd : 3 ∣ 3 ^ (p + v + 1) := dvd_pow_self 3 (by omega)
  have h3pos : 1 ≤ 3 ^ (p + v + 1) := Nat.one_le_pow (p + v + 1) 3 (by decide)
  have hlhs : (3 ^ (p + v + 1) - 1) % 3 = 2 := by omega
  have h2v : 2 ^ (2 * v) % 3 = 1 := (two_pow_mod_three (2 * v)).1 (by omega)
  by_contra hp_ne
  have hp_odd : p % 2 = 1 := by omega
  have h2p : 2 ^ p % 3 = 2 := (two_pow_mod_three p).2 hp_odd
  have hrhs : (2 ^ p * (2 ^ (2 * v) + 1)) % 3 = 1 := by
    rw [Nat.mul_mod, Nat.add_mod, h2p, h2v]
  rw [heq] at hlhs
  omega

/-- Parity in Equation (13) together with `p` even forces `2 ≤ p`. -/
private lemma base_three_type1_two_le_p {p v : ℕ} (hv : 1 ≤ v) (hp_even : p % 2 = 0)
    (heq : 3 ^ (p + v + 1) - 1 = 2 ^ p * (2 ^ (2 * v) + 1)) : 2 ≤ p := by
  have h3odd : ∀ r : ℕ, 3 ^ r % 2 = 1 := by
    intro r
    induction r with
    | zero => decide
    | succ r ih =>
      rw [pow_succ, Nat.mul_mod, ih]
  have hp_ne : p ≠ 0 := by
    rintro rfl
    simp only [zero_add, pow_zero, one_mul] at heq
    have h3pos : 1 ≤ 3 ^ (v + 1) := Nat.one_le_pow (v + 1) 3 (by decide)
    have h3mod : 3 ^ (v + 1) % 2 = 1 := h3odd (v + 1)
    have hlhs : (3 ^ (v + 1) - 1) % 2 = 0 := by omega
    have h2v_dvd : 2 ∣ 2 ^ (2 * v) := dvd_pow_self 2 (by omega)
    have hrhs : (2 ^ (2 * v) + 1) % 2 = 1 := by omega
    rw [heq] at hlhs
    omega
  omega

/-- Residues of `3 ^ ℓ` modulo `4` according to the parity of `ℓ` (Equation (13a)). -/
private lemma three_pow_mod_four (ℓ : ℕ) :
    (ℓ % 2 = 0 → 3 ^ ℓ % 4 = 1) ∧ (ℓ % 2 = 1 → 3 ^ ℓ % 4 = 3) := by
  induction ℓ with
  | zero => decide
  | succ ℓ ih =>
    rw [pow_succ, Nat.mul_mod]
    constructor
    · intro hℓ
      have hℓ1 : ℓ % 2 = 1 := by omega
      rw [ih.2 hℓ1]
    · intro hℓ
      have hℓ0 : ℓ % 2 = 0 := by omega
      rw [ih.1 hℓ0]

/-- Considering Equation (13) modulo `4` with `2 ≤ p` forces `v` to be odd (Equation (13b)). -/
private lemma base_three_type1_v_odd {p v : ℕ} (hp2 : 2 ≤ p) (hp_even : p % 2 = 0)
    (heq : 3 ^ (p + v + 1) - 1 = 2 ^ p * (2 ^ (2 * v) + 1)) : v % 2 = 1 := by
  have h4dvd : 4 ∣ 2 ^ p := pow_dvd_pow 2 hp2
  have hrhs : (2 ^ p * (2 ^ (2 * v) + 1)) % 4 = 0 :=
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h4dvd (2 ^ (2 * v) + 1))
  have h3pos : 1 ≤ 3 ^ (p + v + 1) := Nat.one_le_pow (p + v + 1) 3 (by decide)
  have hlhs : (3 ^ (p + v + 1) - 1) % 4 = 0 := heq.symm ▸ hrhs
  have h3mod : 3 ^ (p + v + 1) % 4 = 1 := by omega
  have hexp_even : (p + v + 1) % 2 = 0 := by
    by_contra hexp_ne
    have hexp_odd : (p + v + 1) % 2 = 1 := by omega
    have h3mod' : 3 ^ (p + v + 1) % 4 = 3 := (three_pow_mod_four (p + v + 1)).2 hexp_odd
    omega
  omega

/-- Periodicity modulo `6` of powers modulo `7` when `a ^ 6 ≡ 1 (mod 7)`. -/
private lemma pow_mod_seven_eq_mod_six (a : ℕ) (ha : a ^ 6 % 7 = 1) (r : ℕ) :
    a ^ r % 7 = a ^ (r % 6) % 7 := by
  have h6q : ∀ q : ℕ, a ^ (6 * q) % 7 = 1 := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show 6 * (q + 1) = 6 * q + 6 by omega, pow_add, Nat.mul_mod, ih, ha]
  conv_lhs => rw [← Nat.div_add_mod r 6, pow_add, Nat.mul_mod, h6q (r / 6)]
  simp

/-- Modulo `7` case analysis over `(p % 6, v % 6) ∈ {0, 2, 4} × {1, 3, 5}` showing that
Equation (13) has no solutions with `1 ≤ v`. -/
private lemma base_three_type1_eq_impossible {p v : ℕ} (hv : 1 ≤ v)
    (heq : 3 ^ (p + v + 1) - 1 = 2 ^ p * (2 ^ (2 * v) + 1)) : False := by
  have hp_even : p % 2 = 0 := base_three_type1_p_even heq
  have hp2 : 2 ≤ p := base_three_type1_two_le_p hv hp_even heq
  have hv_odd : v % 2 = 1 := base_three_type1_v_odd hp2 hp_even heq
  have h3pos : 1 ≤ 3 ^ (p + v + 1) := Nat.one_le_pow (p + v + 1) 3 (by decide)
  have h13_add : 3 ^ (p + v + 1) = 2 ^ p * (2 ^ (2 * v) + 1) + 1 := by omega
  have hmod7 : 3 ^ ((p % 6 + v % 6 + 1) % 6) % 7 =
      (2 ^ (p % 6) * (2 ^ (2 * (v % 6) % 6) + 1) + 1) % 7 := by
    calc
      3 ^ ((p % 6 + v % 6 + 1) % 6) % 7 = 3 ^ ((p + v + 1) % 6) % 7 := by
        rw [show (p + v + 1) % 6 = (p % 6 + v % 6 + 1) % 6 by omega]
      _ = 3 ^ (p + v + 1) % 7 := (pow_mod_seven_eq_mod_six 3 (by decide) (p + v + 1)).symm
      _ = (2 ^ p * (2 ^ (2 * v) + 1) + 1) % 7 := congrArg (· % 7) h13_add
      _ = ((2 ^ p % 7) * ((2 ^ (2 * v) % 7 + 1 % 7) % 7) % 7 + 1 % 7) % 7 := by
        rw [Nat.add_mod, Nat.mul_mod, Nat.add_mod (2 ^ (2 * v)) 1 7]
      _ = ((2 ^ (p % 6) % 7) * ((2 ^ (2 * (v % 6) % 6) % 7 + 1 % 7) % 7) % 7 + 1 % 7) % 7 := by
        rw [pow_mod_seven_eq_mod_six 2 (by decide) p,
          pow_mod_seven_eq_mod_six 2 (by decide) (2 * v),
          show 2 * v % 6 = 2 * (v % 6) % 6 by omega]
      _ = (2 ^ (p % 6) * (2 ^ (2 * (v % 6) % 6) + 1) + 1) % 7 := by
        rw [← Nat.add_mod (2 ^ (2 * (v % 6) % 6)) 1 7, ← Nat.mul_mod, ← Nat.add_mod]
  have hp6 : p % 6 = 0 ∨ p % 6 = 2 ∨ p % 6 = 4 := by omega
  have hv6 : v % 6 = 1 ∨ v % 6 = 3 ∨ v % 6 = 5 := by omega
  rcases hp6 with hp6 | hp6 | hp6 <;> rcases hv6 with hv6 | hv6 | hv6 <;>
    rw [hp6, hv6] at hmod7 <;> norm_num at hmod7

/-- **Theorem 4** (`arXiv:0908.3866v1`, Section 5): there exists no Type 1 repeated-digit
Pythagorean triangle `T₁(k, 3, d)` in base `3`. -/
theorem no_type1_base_three (k d : ℕ) : ¬ IsType1Triangle k 3 d := by
  rintro ⟨_, hd2, hd3, hk, y, hy, hpt⟩
  have hd : d = 2 := by omega
  subst hd
  rw [repdigit_three_two] at hpt
  have ha_pos : 0 < 2 ^ k := pow_pos (by decide) k
  have hc_pos : 0 < 3 ^ k - 1 := by
    have hpow : 3 ^ 2 ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk
    omega
  obtain ⟨δ, m, n, _, hn, hnm, hcop, hpar, hcases, hhyp⟩ :=
    (pythagoreanTriple_pos_classification ha_pos hy hc_pos).mp hpt
  rcases hcases with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact not_mul_sq_sub_sq_eq_pow_two hn hnm hpar h1.symm
  · obtain ⟨rfl, v, p, hv, rfl, rfl, hsum⟩ :=
      eq_pow_two_of_mul_two_mul_eq_pow_two hn hnm hcop h1.symm
    have h13 : 3 ^ (p + v + 1) - 1 = 2 ^ p * (2 ^ (2 * v) + 1) := by
      calc
        3 ^ (p + v + 1) - 1 = 3 ^ k - 1 := by rw [show p + v + 1 = k by omega]
        _ = 2 ^ p * ((2 ^ v) ^ 2 + 1 ^ 2) := hhyp
        _ = 2 ^ p * (2 ^ (2 * v) + 1) := by
          rw [← pow_mul, mul_comm v 2, one_pow]
    exact base_three_type1_eq_impossible hv h13

/-! ### Theorem 5: Non-Existence of Type 2 Triangles with `k = 2` and `2 ≤ d ≤ 4` -/

/-- Direct factorization (Equation (14)): if `(d ^ 2, repdigit b d 2, m)` is a Pythagorean triple
with `0 < d`, then `m = d * c` for some `c > b + 1` satisfying
`(c + (b + 1)) * (c - (b + 1)) = d ^ 2`. -/
private lemma type2_exp_two_factorization {b d m : ℕ} (hd : 0 < d)
    (hpt : PythagoreanTriple (d ^ 2) (repdigit b d 2) m) :
    ∃ c : ℕ, b + 1 < c ∧ (c + (b + 1)) * (c - (b + 1)) = d ^ 2 := by
  rw [repdigit_two] at hpt
  have hmul : (d ^ 2) * (d ^ 2) + (d * (b + 1)) * (d * (b + 1)) = m * m := by
    exact_mod_cast hpt.eq
  have hsq : (d ^ 2) ^ 2 + (d * (b + 1)) ^ 2 = m ^ 2 := by
    linarith [sq (d ^ 2), sq (d * (b + 1)), sq m]
  have hfac_m : d ^ 2 * (d ^ 2 + (b + 1) ^ 2) = m ^ 2 := by
    linarith [show (d ^ 2) ^ 2 + (d * (b + 1)) ^ 2 = d ^ 2 * (d ^ 2 + (b + 1) ^ 2) by ring]
  have hdm : d ∣ m := by
    have hsq_z : (d : ℤ) ^ 2 ∣ (m : ℤ) ^ 2 := by
      refine ⟨((d ^ 2 + (b + 1) ^ 2 : ℕ) : ℤ), ?_⟩
      exact_mod_cast hfac_m.symm
    exact Int.natCast_dvd.mp ((Int.pow_dvd_pow_iff two_ne_zero).mp hsq_z)
  obtain ⟨c, rfl⟩ := hdm
  have hd2_pos : 0 < d ^ 2 := pow_pos hd 2
  have hc_eq : d ^ 2 + (b + 1) ^ 2 = c ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left hd2_pos
    calc
      d ^ 2 * (d ^ 2 + (b + 1) ^ 2) = (d * c) ^ 2 := hfac_m
      _ = d ^ 2 * c ^ 2 := by ring
  have hbc : b + 1 < c := by nlinarith
  refine ⟨c, hbc, ?_⟩
  zify [Nat.le_of_lt hbc]
  have hc_eq_z : (d : ℤ) ^ 2 + ((b + 1 : ℕ) : ℤ) ^ 2 = (c : ℤ) ^ 2 := by exact_mod_cast hc_eq
  linarith [show ((c : ℤ) + ((b + 1 : ℕ) : ℤ)) * ((c : ℤ) - ((b + 1 : ℕ) : ℤ)) =
    (c : ℤ) ^ 2 - ((b + 1 : ℕ) : ℤ) ^ 2 by ring]

/-- **Theorem 5** (`arXiv:0908.3866v1`, Section 5): there exists no Type 2 repeated-digit
Pythagorean triangle `T₂(2, b, d)` with exponent `k = 2` and digit `2 ≤ d ≤ 4`. -/
theorem no_type2_exp_two_digit_le_four {b d : ℕ} (hd2 : 2 ≤ d) (hd4 : d ≤ 4) :
    ¬ IsType2Triangle 2 b d := by
  rintro ⟨_, _, hdb, _, m, _, hpt⟩
  obtain ⟨c, hbc, hfac⟩ := type2_exp_two_factorization (by omega) hpt
  set u := c + (b + 1)
  set v := c - (b + 1)
  have huv_prod : u * v = d ^ 2 := hfac
  have huv_lt : v < u := by omega
  have huv_sum : u + v = 2 * c := by omega
  have huv_diff : u - v = 2 * (b + 1) := by omega
  clear_value u v
  have hv_pos : 1 ≤ v := by
    by_contra hv0
    have hvz : v = 0 := by omega
    rw [hvz, mul_zero] at huv_prod
    nlinarith
  have hv_lt_d : v < d := by nlinarith
  have hd_cases : d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases hd_cases with rfl | rfl | rfl
  · have hv1 : v = 1 := by omega
    rw [hv1, mul_one] at huv_prod
    omega
  · have hv_cases : v = 1 ∨ v = 2 := by omega
    rcases hv_cases with rfl | rfl
    · rw [mul_one] at huv_prod
      omega
    · omega
  · have hv_cases : v = 1 ∨ v = 2 ∨ v = 3 := by omega
    rcases hv_cases with rfl | rfl | rfl
    · rw [mul_one] at huv_prod
      omega
    · omega
    · omega

end Papers.arxiv_0908_3866
