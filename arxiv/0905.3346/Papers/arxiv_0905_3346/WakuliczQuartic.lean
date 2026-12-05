module

/- Source paper attribution (adapted work):
   Adapted from: Konstantine Zelator, "A family of diophantine equations of the form
   x^4 + 2nx^2y^2 + my^4 = z^2 with no solutions in (Z+)^3", arXiv:0905.3346 (v1),
   https://arxiv.org/abs/0905.3346. Copyright (c) 2009 Konstantine Zelator, licensed under
   CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/,
   https://creativecommons.org/licenses/by/3.0/legalcode), provided without warranties
   (see Sections 5-6 of CC BY 3.0). Modifications: AI-generated Lean 4 formalization adapted
   from the preprint; no endorsement by the original author is implied.
-/

public import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_0905_3346.AuxiliaryEquation

/-!
# Wakulicz's Quartic $x^4 + 9 x^2 y^2 + 27 y^4 = z^2$ and the Cubic $x^3 + y^3 = 2 z^3$

This module formalizes the elementary infinite-descent proof that Wakulicz's biquadratic
Diophantine equation $x^4 + 9 x^2 y^2 + 27 y^4 = z^2$ and its companion biquadratic equation
$x^4 + 3 x^2 y^2 + 3 y^4 = z^2$ have no solutions in $(\mathbb{Z}^+)^3$, and deduces Wakulicz's
corollary that the cubic Diophantine equation $x^3 + y^3 = 2 z^3$ has no solutions in
$\mathbb{Z}^3$ satisfying $x \neq y$ and $z \neq 0$, together with sharpness witnesses for both
non-degeneracy conditions.

## Main declarations

- `Papers.«arxiv-0905.3346».not_exists_pos_wakulicz_quartic`: nonexistence of positive integer
  solutions $(x, y, z) \in (\mathbb{Z}^+)^3$ to $x^4 + 9 x^2 y^2 + 27 y^4 = z^2$.
- `Papers.«arxiv-0905.3346».not_exists_nat_pos_wakulicz_quartic`: positive natural-number
  formulation of `Papers.«arxiv-0905.3346».not_exists_pos_wakulicz_quartic`.
- `Papers.«arxiv-0905.3346».not_exists_pos_companion_quartic`: nonexistence of positive integer
  solutions $(x, y, z) \in (\mathbb{Z}^+)^3$ to $x^4 + 3 x^2 y^2 + 3 y^4 = z^2$.
- `Papers.«arxiv-0905.3346».not_exists_int_cube_add_cube_eq_two_mul_cube`: nonexistence of integer
  solutions $(x, y, z) \in \mathbb{Z}^3$ to $x^3 + y^3 = 2 z^3$ with $x \neq y$ and $z \neq 0$.
- `Papers.«arxiv-0905.3346».exists_int_cube_add_cube_eq_two_mul_cube_diag`: sharpness of the
  $x \neq y$ hypothesis in
  `Papers.«arxiv-0905.3346».not_exists_int_cube_add_cube_eq_two_mul_cube`, witnessed by
  $(1, 1, 1)$.
- `Papers.«arxiv-0905.3346».exists_int_cube_add_cube_eq_two_mul_cube_zero`: sharpness of the
  $z \neq 0$ hypothesis in
  `Papers.«arxiv-0905.3346».not_exists_int_cube_add_cube_eq_two_mul_cube`, witnessed by
  $(1, -1, 0)$.

## Source correspondence

Corresponds to Section 5 of `main.tex` (`arXiv:0905.3346v1`,
`main.tex:657-662`):
- Insolvability of Wakulicz's quartic $x^4 + 9 x^2 y^2 + 27 y^4 = z^2$ in $(\mathbb{Z}^+)^3$ and
  its companion biquadratic $x^4 + 3 x^2 y^2 + 3 y^4 = z^2$ (`main.tex:657-659`):
  `Papers.«arxiv-0905.3346».not_exists_pos_wakulicz_quartic`,
  `Papers.«arxiv-0905.3346».not_exists_nat_pos_wakulicz_quartic`,
  `Papers.«arxiv-0905.3346».not_exists_pos_companion_quartic`.
- Insolvability of $x^3 + y^3 = 2 z^3$ in $\mathbb{Z}^3$ for $x \neq y$ and $z \neq 0$, plus
  sharpness of both side conditions (`main.tex:659-662`):
  `Papers.«arxiv-0905.3346».not_exists_int_cube_add_cube_eq_two_mul_cube`,
  `Papers.«arxiv-0905.3346».exists_int_cube_add_cube_eq_two_mul_cube_diag`,
  `Papers.«arxiv-0905.3346».exists_int_cube_add_cube_eq_two_mul_cube_zero`.
-/

@[expose] public section

namespace Papers.arxiv_0905_3346

/-! ### Elementary divisibility, congruence, and coprimality helpers -/

private lemma sq_emod_three_of_not_dvd {a : ℤ} (h : ¬ (3 : ℤ) ∣ a) : a ^ 2 % 3 = 1 := by
  have hsq : a ^ 2 = a * a := sq a
  rw [hsq, Int.mul_emod]
  have h0 : 0 ≤ a % 3 := Int.emod_nonneg a (by decide)
  have h3 : a % 3 < 3 := Int.emod_lt_of_pos a (by decide)
  have hne : a % 3 ≠ 0 := fun hr ↦ h (Int.dvd_of_emod_eq_zero hr)
  rcases (by omega : a % 3 = 1 ∨ a % 3 = 2) with hr | hr <;> rw [hr] <;> rfl

private lemma three_dvd_of_dvd_sq {a : ℤ} (h : (3 : ℤ) ∣ a ^ 2) : (3 : ℤ) ∣ a := by
  by_contra hnd
  have h1 : a ^ 2 % 3 = 1 := sq_emod_three_of_not_dvd hnd
  have h0 : a ^ 2 % 3 = 0 := Int.emod_eq_zero_of_dvd h
  omega

private lemma three_dvd_of_dvd_pow_four {a : ℤ} (h : (3 : ℤ) ∣ a ^ 4) : (3 : ℤ) ∣ a := by
  apply three_dvd_of_dvd_sq
  apply three_dvd_of_dvd_sq
  have h4 : (a ^ 2) ^ 2 = a ^ 4 := by ring
  rwa [h4]

private lemma not_three_dvd_sq_add_sq {a b : ℤ} (ha : ¬ (3 : ℤ) ∣ a) :
    ¬ (3 : ℤ) ∣ (a ^ 2 + b ^ 2) := by
  intro hdvd
  have h0 : (a ^ 2 + b ^ 2) % 3 = 0 := Int.emod_eq_zero_of_dvd hdvd
  have ha1 : a ^ 2 % 3 = 1 := sq_emod_three_of_not_dvd ha
  have hb01 : b ^ 2 % 3 = 0 ∨ b ^ 2 % 3 = 1 := by
    by_cases hb : (3 : ℤ) ∣ b
    · left
      exact Int.emod_eq_zero_of_dvd (hb.trans ⟨b, by ring⟩)
    · right
      exact sq_emod_three_of_not_dvd hb
  rw [Int.add_emod, ha1] at h0
  rcases hb01 with hb0 | hb1 <;> omega

private lemma three_dvd_of_dvd_mul_of_not_dvd {a b : ℤ}
    (hab : (3 : ℤ) ∣ a * b) (ha : ¬ (3 : ℤ) ∣ a) : (3 : ℤ) ∣ b := by
  have h0 : a * b % 3 = 0 := Int.emod_eq_zero_of_dvd hab
  rw [Int.mul_emod] at h0
  have ha0 : 0 ≤ a % 3 := Int.emod_nonneg a (by decide)
  have ha3 : a % 3 < 3 := Int.emod_lt_of_pos a (by decide)
  have hb0 : 0 ≤ b % 3 := Int.emod_nonneg b (by decide)
  have hb3 : b % 3 < 3 := Int.emod_lt_of_pos b (by decide)
  have hane : a % 3 ≠ 0 := fun hr ↦ ha (Int.dvd_of_emod_eq_zero hr)
  rcases (by omega : a % 3 = 1 ∨ a % 3 = 2) with ha' | ha' <;>
    rcases (by omega : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2) with hb' | hb' | hb' <;>
    first | exact Int.dvd_of_emod_eq_zero hb' | (rw [ha', hb'] at h0; norm_num at h0)

private lemma cube_emod_three (a : ℤ) : a ^ 3 % 3 = a % 3 := by
  have h1 : a ^ 3 = a * (a * a) := by ring
  rw [h1, Int.mul_emod, Int.mul_emod a a]
  have h0 : 0 ≤ a % 3 := Int.emod_nonneg a (by decide)
  have h3 : a % 3 < 3 := Int.emod_lt_of_pos a (by decide)
  rcases (by omega : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2) with hr | hr | hr <;>
    rw [hr] <;> rfl

private lemma sq_emod_four (z : ℤ) : z ^ 2 % 4 = 0 ∨ z ^ 2 % 4 = 1 := by
  rw [sq, Int.mul_emod]
  have h0 : 0 ≤ z % 4 := Int.emod_nonneg z (by decide)
  have h4 : z % 4 < 4 := Int.emod_lt_of_pos z (by decide)
  rcases (by omega : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3) with hr | hr | hr | hr <;>
    rw [hr] <;> decide

private lemma sq_emod_eight (z : ℤ) : z ^ 2 % 8 = 0 ∨ z ^ 2 % 8 = 1 ∨ z ^ 2 % 8 = 4 := by
  rw [sq, Int.mul_emod]
  have h0 : 0 ≤ z % 8 := Int.emod_nonneg z (by decide)
  have h8 : z % 8 < 8 := Int.emod_lt_of_pos z (by decide)
  rcases (by omega : z % 8 = 0 ∨ z % 8 = 1 ∨ z % 8 = 2 ∨ z % 8 = 3 ∨
      z % 8 = 4 ∨ z % 8 = 5 ∨ z % 8 = 6 ∨ z % 8 = 7) with
    hr | hr | hr | hr | hr | hr | hr | hr <;> rw [hr] <;> decide

private lemma odd_sq_emod_eight {a : ℤ} (ha : Odd a) : a ^ 2 % 8 = 1 := by
  rw [sq, Int.mul_emod]
  obtain ⟨k, rfl⟩ := ha
  have h0 : 0 ≤ (2 * k + 1) % 8 := Int.emod_nonneg _ (by decide)
  have h8 : (2 * k + 1) % 8 < 8 := Int.emod_lt_of_pos _ (by decide)
  rcases (by omega : (2 * k + 1) % 8 = 1 ∨ (2 * k + 1) % 8 = 3 ∨
      (2 * k + 1) % 8 = 5 ∨ (2 * k + 1) % 8 = 7) with hr | hr | hr | hr <;>
    rw [hr] <;> rfl

private lemma eq_one_three_or_three_one_of_mul_eq_three {ρ₁ ρ₂ : ℤ}
    (h₁ : 0 < ρ₁) (h₂ : 0 < ρ₂) (hmul : ρ₁ * ρ₂ = 3) :
    (ρ₁ = 1 ∧ ρ₂ = 3) ∨ (ρ₁ = 3 ∧ ρ₂ = 1) := by
  have hle : ρ₁ ≤ 3 := by nlinarith
  rcases (by omega : ρ₁ = 1 ∨ ρ₁ = 2 ∨ ρ₁ = 3) with rfl | rfl | rfl
  · left
    exact ⟨rfl, by omega⟩
  · exfalso
    omega
  · right
    exact ⟨rfl, by omega⟩

private lemma gcd_eq_one_of_odd {a : ℤ} (ha : Odd a) : Int.gcd a 2 = 1 := by
  have hdvd : Int.gcd a 2 ∣ 2 := Int.natAbs_dvd_natAbs.mpr (Int.gcd_dvd_right a 2)
  have hpos : 0 < Int.gcd a 2 := Int.gcd_pos_of_ne_zero_right a (by decide)
  have hle : Int.gcd a 2 ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  rcases (by omega : Int.gcd a 2 = 1 ∨ Int.gcd a 2 = 2) with h1 | h2
  · exact h1
  · exfalso
    have h2a : (2 : ℤ) ∣ a := by
      have hg : (Int.gcd a 2 : ℤ) ∣ a := Int.gcd_dvd_left a 2
      rwa [h2] at hg
    exact (Int.not_even_iff_odd.mpr ha) (even_iff_two_dvd.mpr h2a)

private lemma gcd_eq_one_of_not_three_dvd {a : ℤ} (ha : ¬ (3 : ℤ) ∣ a) : Int.gcd a 3 = 1 := by
  have hdvd : Int.gcd a 3 ∣ 3 := Int.natAbs_dvd_natAbs.mpr (Int.gcd_dvd_right a 3)
  have hpos : 0 < Int.gcd a 3 := Int.gcd_pos_of_ne_zero_right a (by decide)
  have hle : Int.gcd a 3 ≤ 3 := Nat.le_of_dvd (by decide) hdvd
  rcases (by omega : Int.gcd a 3 = 1 ∨ Int.gcd a 3 = 2 ∨ Int.gcd a 3 = 3) with h1 | h2 | h3
  · exact h1
  · exfalso
    rw [h2] at hdvd
    omega
  · exfalso
    have h3a : (3 : ℤ) ∣ a := by
      have hg : (Int.gcd a 3 : ℤ) ∣ a := Int.gcd_dvd_left a 3
      rwa [h3] at hg
    exact ha h3a

private lemma gcd_mul_right_eq_one {a b c : ℤ}
    (hab : Int.gcd a b = 1) (hac : Int.gcd a c = 1) :
    Int.gcd a (b * c) = 1 := by
  have h1 : Nat.Coprime a.natAbs b.natAbs := hab
  have h2 : Nat.Coprime a.natAbs c.natAbs := hac
  change Nat.gcd a.natAbs (b * c).natAbs = 1
  rw [Int.natAbs_mul]
  exact h1.mul_right h2

private lemma gcd_pow_eq_one {a b : ℤ} (m n : ℕ) (hab : Int.gcd a b = 1) :
    Int.gcd (a ^ m) (b ^ n) = 1 := by
  have hcop : Nat.Coprime a.natAbs b.natAbs := hab
  change Nat.gcd (a ^ m).natAbs (b ^ n).natAbs = 1
  rw [Int.natAbs_pow, Int.natAbs_pow]
  exact (hcop.pow_left m).pow_right n

private lemma gcd_pow_right_eq_one {a b : ℤ} (n : ℕ) (hab : Int.gcd a b = 1) :
    Int.gcd a (b ^ n) = 1 := by
  simpa using gcd_pow_eq_one 1 n hab

private lemma gcd_pow_left_eq_one {a b : ℤ} (m : ℕ) (hab : Int.gcd a b = 1) :
    Int.gcd (a ^ m) b = 1 := by
  simpa using gcd_pow_eq_one m 1 hab

private lemma gcd_dvd_right_eq_one {a b c : ℤ}
    (hab : Int.gcd a b = 1) (hcb : c ∣ b) : Int.gcd a c = 1 := by
  have hcop : Nat.Coprime a.natAbs b.natAbs := hab
  exact hcop.coprime_dvd_right (Int.natAbs_dvd_natAbs.mpr hcb)

private lemma gcd_dvd_left_eq_one {a b c : ℤ}
    (hab : Int.gcd a b = 1) (hca : c ∣ a) : Int.gcd c b = 1 := by
  have hcop : Nat.Coprime a.natAbs b.natAbs := hab
  exact hcop.coprime_dvd_left (Int.natAbs_dvd_natAbs.mpr hca)

private lemma gcd_add_mul_left_eq_one {a b k : ℤ} (hab : Int.gcd a b = 1) :
    Int.gcd (a + k * b) b = 1 := by
  have hd1 : (Int.gcd (a + k * b) b : ℤ) ∣ a := by
    obtain ⟨u, hu⟩ := Int.gcd_dvd_left (a + k * b) b
    obtain ⟨v, hv⟩ := Int.gcd_dvd_right (a + k * b) b
    exact ⟨u - k * v, by linear_combination hu - k * hv⟩
  have hdvd := Int.dvd_gcd hd1 (Int.gcd_dvd_right (a + k * b) b)
  rw [hab] at hdvd
  exact Nat.eq_one_of_dvd_one hdvd

private lemma gcd_add_mul_right_eq_one {a b k : ℤ} (hab : Int.gcd a b = 1) :
    Int.gcd a (b + k * a) = 1 := by
  rw [Int.gcd_comm]
  exact gcd_add_mul_left_eq_one (Int.gcd_comm a b ▸ hab)

private lemma le_of_pos_mul {a b c : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : c = a * b) : b ≤ c := by
  have ha1 : 1 ≤ a := ha
  nlinarith

private lemma pos_quad_companion (Y A : ℤ) (hY : 0 < Y) :
    0 < Y ^ 4 + 3 * Y ^ 2 * A + 3 * A ^ 2 := by
  have hY4 : 0 < Y ^ 4 := pow_pos hY 4
  nlinarith [sq_nonneg (2 * Y ^ 2 + 3 * A), sq_nonneg A]

private lemma dvd_of_sq_dvd_sq {a b : ℤ} (ha : 0 < a) (h : a ^ 2 ∣ b ^ 2) : a ∣ b := by
  let an : ℕ := a.natAbs
  let bn : ℕ := b.natAbs
  have han_pos : 0 < an := Int.natAbs_pos.mpr ha.ne'
  have hnat_sq : an ^ 2 ∣ bn ^ 2 := by
    obtain ⟨q, hq⟩ := h
    have habs := congrArg Int.natAbs hq
    rw [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_pow] at habs
    exact ⟨q.natAbs, habs⟩
  let m : ℕ := Nat.gcd an bn
  have hm_pos : 0 < m := Nat.gcd_pos_of_pos_left bn han_pos
  obtain ⟨a', ha'⟩ := Nat.gcd_dvd_left an bn
  obtain ⟨b', hb'⟩ := Nat.gcd_dvd_right an bn
  have hcop_ab : Nat.Coprime a' b' :=
    Nat.mul_left_cancel hm_pos (by rw [mul_one, ← Nat.gcd_mul_left, ← ha', ← hb'])
  have ha'2_dvd_b'2 : a' ^ 2 ∣ b' ^ 2 := by
    apply Nat.dvd_of_mul_dvd_mul_left (pow_pos hm_pos 2)
    have h1 : m ^ 2 * a' ^ 2 = an ^ 2 := by rw [ha']; ring
    have h2 : m ^ 2 * b' ^ 2 = bn ^ 2 := by rw [hb']; ring
    rwa [h1, h2]
  have ha'2_one : a' ^ 2 = 1 := Nat.eq_one_of_dvd_one <|
    ((hcop_ab.pow_left 2).pow_right 2).dvd_of_dvd_mul_left (by simpa using ha'2_dvd_b'2)
  have ha'_one : a' = 1 := Nat.eq_one_of_dvd_one ⟨a', by simpa [sq] using ha'2_one.symm⟩
  have han_dvd : an ∣ bn := by rw [ha', ha'_one, mul_one]; exact Nat.gcd_dvd_right an bn
  exact Int.natAbs_dvd_natAbs.mp han_dvd

private lemma exists_coprime_pos_biquadratic {c₁ c₂ x y z : ℤ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (heq : x ^ 4 + c₁ * x ^ 2 * y ^ 2 + c₂ * y ^ 4 = z ^ 2) :
    ∃ x₀ y₀ z₀ : ℤ, 0 < x₀ ∧ 0 < y₀ ∧ 0 < z₀ ∧
      Int.gcd x₀ y₀ = 1 ∧ y₀ ≤ y ∧
      x₀ ^ 4 + c₁ * x₀ ^ 2 * y₀ ^ 2 + c₂ * y₀ ^ 4 = z₀ ^ 2 := by
  let gn : ℕ := Int.gcd x y
  let g : ℤ := gn
  have hgn_pos : 0 < gn := Int.gcd_pos_of_ne_zero_left y hx.ne'
  have hg_pos : 0 < g := Nat.cast_pos.mpr hgn_pos
  obtain ⟨x₀, hx₀_eq⟩ := Int.gcd_dvd_left (a := x) (b := y)
  obtain ⟨y₀, hy₀_eq⟩ := Int.gcd_dvd_right (a := x) (b := y)
  have hx₀_pos : 0 < x₀ := pos_of_mul_pos_right (hx₀_eq ▸ hx) hg_pos.le
  have hy₀_pos : 0 < y₀ := pos_of_mul_pos_right (hy₀_eq ▸ hy) hg_pos.le
  have hcop₀ : Int.gcd x₀ y₀ = 1 := by
    apply Nat.mul_left_cancel hgn_pos
    have hmul := Int.gcd_mul_left g x₀ y₀
    rw [← hx₀_eq, ← hy₀_eq] at hmul
    simpa [g, gn] using hmul.symm
  have hy₀_le : y₀ ≤ y := le_of_pos_mul hg_pos hy₀_pos hy₀_eq
  have hg2_sq_dvd : (g ^ 2) ^ 2 ∣ z ^ 2 := ⟨x₀ ^ 4 + c₁ * x₀ ^ 2 * y₀ ^ 2 + c₂ * y₀ ^ 4, by
    calc
      z ^ 2 = x ^ 4 + c₁ * x ^ 2 * y ^ 2 + c₂ * y ^ 4 := heq.symm
      _ = (g * x₀) ^ 4 + c₁ * (g * x₀) ^ 2 * (g * y₀) ^ 2 + c₂ * (g * y₀) ^ 4 := by
        rw [← hx₀_eq, ← hy₀_eq]
      _ = (g ^ 2) ^ 2 * (x₀ ^ 4 + c₁ * x₀ ^ 2 * y₀ ^ 2 + c₂ * y₀ ^ 4) := by ring⟩
  have hg2_pos : 0 < g ^ 2 := pow_pos hg_pos 2
  obtain ⟨z₀, hz₀_eq⟩ := dvd_of_sq_dvd_sq hg2_pos hg2_sq_dvd
  have hz₀_pos : 0 < z₀ := pos_of_mul_pos_right (hz₀_eq ▸ hz) hg2_pos.le
  have heq₀ : x₀ ^ 4 + c₁ * x₀ ^ 2 * y₀ ^ 2 + c₂ * y₀ ^ 4 = z₀ ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 4 hg_pos.ne')
    calc
      g ^ 4 * (x₀ ^ 4 + c₁ * x₀ ^ 2 * y₀ ^ 2 + c₂ * y₀ ^ 4) =
          (g * x₀) ^ 4 + c₁ * (g * x₀) ^ 2 * (g * y₀) ^ 2 + c₂ * (g * y₀) ^ 4 := by ring
      _ = x ^ 4 + c₁ * x ^ 2 * y ^ 2 + c₂ * y ^ 4 := by rw [← hx₀_eq, ← hy₀_eq]
      _ = z ^ 2 := heq
      _ = (g ^ 2 * z₀) ^ 2 := by rw [← hz₀_eq]
      _ = g ^ 4 * z₀ ^ 2 := by ring
  exact ⟨x₀, y₀, z₀, hx₀_pos, hy₀_pos, hz₀_pos, hcop₀, hy₀_le, heq₀⟩

private lemma exists_pos_cube_of_mul_eq_cube_of_gcd_eq_one {a b c : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hcop : Int.gcd a b = 1) (heq : a * b = c ^ 3) :
    ∃ a₁ b₁ : ℤ, 0 < a₁ ∧ 0 < b₁ ∧ Int.gcd a₁ b₁ = 1 ∧
      a = a₁ ^ 3 ∧ b = b₁ ^ 3 ∧ c = a₁ * b₁ := by
  let an : ℕ := a.natAbs
  let bn : ℕ := b.natAbs
  let cn : ℕ := c.natAbs
  have ha_eq : (an : ℤ) = a := Int.natAbs_of_nonneg ha.le
  have hb_eq : (bn : ℤ) = b := Int.natAbs_of_nonneg hb.le
  have hc_eq : (cn : ℤ) = c := Int.natAbs_of_nonneg hc.le
  have hcn_pos : 0 < cn := Int.natAbs_pos.mpr hc.ne'
  have heq_nat : an * bn = cn ^ 3 := Nat.cast_injective (R := ℤ) (by
    push_cast; rw [ha_eq, hb_eq, hc_eq]; exact heq)
  have hcop_nat : Nat.Coprime an bn := hcop
  have hunit_ab : IsUnit (GCDMonoid.gcd an bn) := by rw [gcd_eq_nat_gcd, hcop_nat]; exact isUnit_one
  have hunit_ba : IsUnit (GCDMonoid.gcd bn an) := by
    rw [gcd_eq_nat_gcd, hcop_nat.symm]; exact isUnit_one
  obtain ⟨an₁, han₁⟩ := exists_eq_pow_of_mul_eq_pow hunit_ab heq_nat
  obtain ⟨bn₁, hbn₁⟩ := exists_eq_pow_of_mul_eq_pow hunit_ba (mul_comm an bn ▸ heq_nat)
  have hmul_cn : an₁ * bn₁ = cn := (pow_left_inj₀ (Nat.zero_le _) (Nat.zero_le _)
    (by decide : 3 ≠ 0)).mp (by rw [mul_pow, ← han₁, ← hbn₁, heq_nat])
  have han₁_pos : 0 < an₁ := Nat.pos_of_ne_zero fun h0 ↦
    hcn_pos.ne' (by rw [← hmul_cn, h0, zero_mul])
  have hbn₁_pos : 0 < bn₁ := Nat.pos_of_ne_zero fun h0 ↦
    hcn_pos.ne' (by rw [← hmul_cn, h0, mul_zero])
  have hcop₁ : Nat.Coprime an₁ bn₁ := by
    rw [han₁, hbn₁] at hcop_nat
    exact (hcop_nat.coprime_dvd_left (dvd_pow_self an₁ (by decide))).coprime_dvd_right
      (dvd_pow_self bn₁ (by decide))
  refine ⟨an₁, bn₁, Nat.cast_pos.mpr han₁_pos, Nat.cast_pos.mpr hbn₁_pos, hcop₁,
    by rw [← ha_eq, han₁]; push_cast; rfl,
    by rw [← hb_eq, hbn₁]; push_cast; rfl,
    by rw [← hc_eq, ← hmul_cn]; push_cast; rfl⟩

/-! ### Wakulicz's quartic $x^4 + 9 x^2 y^2 + 27 y^4 = z^2$ -/

private lemma wakulicz_parity_and_three {x y z : ℤ}
    (hcop : Int.gcd x y = 1) (heq : x ^ 4 + 9 * x ^ 2 * y ^ 2 + 27 * y ^ 4 = z ^ 2) :
    ¬ (3 : ℤ) ∣ x ∧ Odd x ∧ Even y := by
  have hx3 : ¬ (3 : ℤ) ∣ x := by
    rintro ⟨x₁, rfl⟩
    have hz2_3 : (3 : ℤ) ∣ z ^ 2 := ⟨9 * (3 * x₁ ^ 4 + 3 * x₁ ^ 2 * y ^ 2 + y ^ 4), by
      linear_combination -heq⟩
    obtain ⟨z₁, rfl⟩ := three_dvd_of_dvd_sq hz2_3
    have hz₁2_3 : (3 : ℤ) ∣ z₁ ^ 2 := ⟨3 * x₁ ^ 4 + 3 * x₁ ^ 2 * y ^ 2 + y ^ 4, by
      have h9 : 9 * z₁ ^ 2 = 27 * (3 * x₁ ^ 4 + 3 * x₁ ^ 2 * y ^ 2 + y ^ 4) := by
        linear_combination -heq
      linarith⟩
    obtain ⟨z₂, rfl⟩ := three_dvd_of_dvd_sq hz₁2_3
    have hy4_3 : (3 : ℤ) ∣ y ^ 4 := ⟨z₂ ^ 2 - x₁ ^ 4 - x₁ ^ 2 * y ^ 2, by
      have h27 : 27 * y ^ 4 = 81 * z₂ ^ 2 - 81 * x₁ ^ 4 - 81 * x₁ ^ 2 * y ^ 2 := by
        linear_combination heq
      linarith⟩
    have hy3 : (3 : ℤ) ∣ y := three_dvd_of_dvd_pow_four hy4_3
    have h3gcd : 3 ∣ Int.gcd (3 * x₁) y := Int.dvd_gcd ⟨x₁, rfl⟩ hy3
    rw [hcop] at h3gcd
    omega
  have hnot_even_x : ¬ Even x := by
    intro hxe
    have hye : ¬ Even y := fun hy_ev ↦ by
      have h2gcd : 2 ∣ Int.gcd x y :=
        Int.dvd_gcd (even_iff_two_dvd.mp hxe) (even_iff_two_dvd.mp hy_ev)
      rw [hcop] at h2gcd
      omega
    have hyo : Odd y := Int.not_even_iff_odd.mp hye
    obtain ⟨x₁, rfl⟩ := hxe
    obtain ⟨y₁, rfl⟩ := hyo
    have hmod4 : z ^ 2 % 4 = 3 := by
      have hrew : z ^ 2 = 4 * (4 * x₁ ^ 4 + 9 * x₁ ^ 2 * (2 * y₁ + 1) ^ 2 +
          27 * (4 * y₁ ^ 4 + 8 * y₁ ^ 3 + 6 * y₁ ^ 2 + 2 * y₁) + 6) + 3 := by
        linear_combination -heq
      omega
    rcases sq_emod_four z with hz0 | hz1 <;> omega
  have hxo : Odd x := Int.not_even_iff_odd.mp hnot_even_x
  have hye : Even y := by
    by_contra hy_nev
    have hyo : Odd y := Int.not_even_iff_odd.mp hy_nev
    have hx2_8 : x ^ 2 % 8 = 1 := odd_sq_emod_eight hxo
    have hy2_8 : y ^ 2 % 8 = 1 := odd_sq_emod_eight hyo
    have hx4_8 : x ^ 4 % 8 = 1 := by
      have h4 : x ^ 4 = x ^ 2 * x ^ 2 := by ring
      rw [h4, Int.mul_emod, hx2_8]
      rfl
    have hy4_8 : y ^ 4 % 8 = 1 := by
      have h4 : y ^ 4 = y ^ 2 * y ^ 2 := by ring
      rw [h4, Int.mul_emod, hy2_8]
      rfl
    have hz8 : z ^ 2 % 8 = 5 := by
      rw [← heq, Int.add_emod, Int.add_emod (x ^ 4), hx4_8, Int.mul_emod 27, hy4_8]
      have hmid : 9 * x ^ 2 * y ^ 2 = 9 * (x ^ 2 * y ^ 2) := by ring
      rw [hmid, Int.mul_emod 9, Int.mul_emod (x ^ 2), hx2_8, hy2_8]
      rfl
    rcases sq_emod_eight z with hz0 | hz1 | hz4 <;> omega
  exact ⟨hx3, hxo, hye⟩

private lemma wakulicz_second_aux_step {v w k' lam' ρ₁' ρ₂' : ℤ}
    (hv : 0 < v) (hk' : 0 < k') (hlam' : 0 < lam')
    (hcop' : Int.gcd k' lam' = 1) (hρ' : ρ₁' * ρ₂' = 3)
    (hρ₁'_pos : 0 < ρ₁') (hρ₂'_pos : 0 < ρ₂')
    (hw3 : ¬ (3 : ℤ) ∣ w) (hv_eq : 3 * v ^ 2 = k' * lam')
    (hw_eq : w = ρ₁' * k' ^ 2 + ρ₂' * lam' ^ 2) :
    ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ v = a * b ∧ w = a ^ 4 + 27 * b ^ 4 := by
  rcases eq_one_three_or_three_one_of_mul_eq_three hρ₁'_pos hρ₂'_pos hρ' with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hk'3 : ¬ (3 : ℤ) ∣ k' := fun ⟨q, hq⟩ ↦ hw3 ⟨3 * q ^ 2 + lam' ^ 2, by
      rw [hw_eq, hq]; ring⟩
    have hlam'3 : (3 : ℤ) ∣ lam' :=
      three_dvd_of_dvd_mul_of_not_dvd ⟨v ^ 2, hv_eq.symm⟩ hk'3
    obtain ⟨lam₂, rfl⟩ := hlam'3
    have hlam₂_pos : 0 < lam₂ := by linarith
    have hcop₂ : Int.gcd k' lam₂ = 1 := gcd_dvd_right_eq_one hcop' ⟨3, by ring⟩
    have hmul₂ : k' * lam₂ = v ^ 2 := by linarith
    obtain ⟨a, b, ha, hb, -, hk'_sq, hlam₂_sq, hv_ab⟩ :=
      exists_pos_sq_of_mul_eq_sq_of_gcd_eq_one hk' hlam₂_pos hv hcop₂ hmul₂
    refine ⟨a, b, ha, hb, hv_ab, ?_⟩
    rw [hw_eq, hk'_sq, hlam₂_sq]
    ring
  · have hlam'3 : ¬ (3 : ℤ) ∣ lam' := fun ⟨q, hq⟩ ↦ hw3 ⟨k' ^ 2 + 3 * q ^ 2, by
      rw [hw_eq, hq]; ring⟩
    have hk'3 : (3 : ℤ) ∣ k' :=
      three_dvd_of_dvd_mul_of_not_dvd ⟨v ^ 2, by linear_combination -hv_eq⟩ hlam'3
    obtain ⟨k₂, rfl⟩ := hk'3
    have hk₂_pos : 0 < k₂ := by linarith
    have hcop₂ : Int.gcd k₂ lam' = 1 := gcd_dvd_left_eq_one hcop' ⟨3, by ring⟩
    have hmul₂ : k₂ * lam' = v ^ 2 := by linarith
    obtain ⟨b, a, hb, ha, -, hk₂_sq, hlam'_sq, hv_ba⟩ :=
      exists_pos_sq_of_mul_eq_sq_of_gcd_eq_one hk₂_pos hlam' hv hcop₂ hmul₂
    refine ⟨a, b, ha, hb, by linear_combination hv_ba, ?_⟩
    rw [hw_eq, hk₂_sq, hlam'_sq]
    ring

private lemma not_coprime_wakulicz_quartic_of_natAbs :
    ∀ n : ℕ, ∀ x y z : ℤ, y.natAbs = n →
      0 < x → 0 < y → 0 < z → Int.gcd x y = 1 →
      x ^ 4 + 9 * x ^ 2 * y ^ 2 + 27 * y ^ 4 ≠ z ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x y z hyn hx hy hz hcop heq
    obtain ⟨hx3, hxo, hye⟩ := wakulicz_parity_and_three hcop heq
    obtain ⟨y₁, hy₁_two⟩ := even_iff_two_dvd.mp hye
    have hy₁_pos : 0 < y₁ := by linarith
    let A : ℤ := x ^ 2 + 18 * y₁ ^ 2
    let B : ℤ := 6 * y₁ ^ 2
    have hA_pos : 0 < A := by positivity
    have hB_pos : 0 < B := by positivity
    have hAB_eq : A ^ 2 + 3 * B ^ 2 = z ^ 2 := by dsimp [A, B]; rw [← heq, hy₁_two]; ring
    have hA_odd : Odd A := hxo.pow.add_even ⟨9 * y₁ ^ 2, by ring⟩
    have hA_not3 : ¬ (3 : ℤ) ∣ A := fun ⟨q, hq⟩ ↦
      hx3 (three_dvd_of_dvd_sq ⟨q - 6 * y₁ ^ 2, by dsimp [A] at hq; linarith⟩)
    have hcop_xy₁ : Int.gcd x y₁ = 1 :=
      gcd_dvd_right_eq_one hcop ⟨2, by linear_combination hy₁_two⟩
    have hcop_Ay₁2 : Int.gcd A (y₁ ^ 2) = 1 :=
      gcd_add_mul_left_eq_one (k := 18) (gcd_pow_eq_one 2 2 hcop_xy₁)
    have hcop_AB : Int.gcd A B = 1 := by
      rw [show B = 2 * (3 * y₁ ^ 2) by dsimp [B]; ring]
      exact gcd_mul_right_eq_one (gcd_eq_one_of_odd hA_odd)
        (gcd_mul_right_eq_one (gcd_eq_one_of_not_three_dvd hA_not3) hcop_Ay₁2)
    obtain ⟨d, k, lam, ρ₁, ρ₂, -, hk, hlam, hρ₁, hρ₂, hklam, hρ, hd12, -, h2A, hB_p, h2z⟩ :=
      exists_coprime_aux_two_mul_of_sq_add_mul_sq_eq_sq (by decide : (0 : ℤ) < 3)
        hA_pos hB_pos hz hAB_eq hcop_AB
    have hd2 : d = 2 := eq_two_of_odd_mul_aux_two_mul ⟨1, by ring⟩ hρ hklam hd12
      (w := 3 * y₁ ^ 2) (s := z) (by dsimp [B] at hB_p; linarith) (Or.inl h2z)
    subst hd2
    have hA_param : A = ρ₁ * k ^ 2 - ρ₂ * lam ^ 2 := by linarith
    have hy₁_param : 3 * y₁ ^ 2 = k * lam := by dsimp [B] at hB_p; linarith
    rcases eq_one_three_or_three_one_of_mul_eq_three hρ₁ hρ₂ hρ with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hk3 : ¬ (3 : ℤ) ∣ k := fun ⟨q, hq⟩ ↦ hx3 <| three_dvd_of_dvd_sq
        ⟨3 * q ^ 2 - lam ^ 2 - 6 * y₁ ^ 2, by dsimp [A] at hA_param; rw [hq] at hA_param; linarith⟩
      obtain ⟨lam₁, rfl⟩ := three_dvd_of_dvd_mul_of_not_dvd ⟨y₁ ^ 2, hy₁_param.symm⟩ hk3
      have hlam₁_pos : 0 < lam₁ := by linarith
      have hcop_klam₁ : Int.gcd k lam₁ = 1 := gcd_dvd_right_eq_one hklam ⟨3, by ring⟩
      obtain ⟨u, v, hu, hv, -, hk_sq, hlam₁_sq, hy₁_uv⟩ :=
        exists_pos_sq_of_mul_eq_sq_of_gcd_eq_one hk hlam₁_pos hy₁_pos hcop_klam₁ (by linarith)
      have hu3 : ¬ (3 : ℤ) ∣ u := fun ⟨q, hq⟩ ↦ hk3 ⟨3 * q ^ 2, by rw [hk_sq, hq]; ring⟩
      have heq2_raw : x ^ 2 + 3 * (6 * v ^ 2) ^ 2 = (u ^ 2 - 9 * v ^ 2) ^ 2 := by
        dsimp [A] at hA_param; rw [hk_sq, hlam₁_sq, hy₁_uv] at hA_param
        linear_combination hA_param
      let w : ℤ := |u ^ 2 - 9 * v ^ 2|
      have heq2 : x ^ 2 + 3 * (6 * v ^ 2) ^ 2 = w ^ 2 :=
        heq2_raw.trans (sq_abs (u ^ 2 - 9 * v ^ 2)).symm
      have hw_pos : 0 < w := abs_pos.mpr fun h0 ↦ by
        rw [h0] at heq2_raw
        linarith [show 0 < x ^ 2 + 3 * (6 * v ^ 2) ^ 2 by positivity]
      have hw3 : ¬ (3 : ℤ) ∣ w := fun hw_dvd ↦ by
        have hdiff3 : (3 : ℤ) ∣ (u ^ 2 - 9 * v ^ 2) := by
          rcases le_or_gt 0 (u ^ 2 - 9 * v ^ 2) with h0 | h0
          · dsimp [w] at hw_dvd; rwa [abs_of_nonneg h0] at hw_dvd
          · dsimp [w] at hw_dvd; rw [abs_of_neg h0] at hw_dvd
            obtain ⟨q, hq⟩ := hw_dvd; exact ⟨-q, by linarith⟩
        obtain ⟨q, hq⟩ := hdiff3
        exact hu3 (three_dvd_of_dvd_sq ⟨q + 3 * v ^ 2, by linarith⟩)
      have hcop_xv : Int.gcd x v = 1 :=
        gcd_dvd_right_eq_one hcop_xy₁ ⟨u, by linear_combination hy₁_uv⟩
      have hcop_x6v2 : Int.gcd x (6 * v ^ 2) = 1 := by
        rw [show (6 : ℤ) * v ^ 2 = 2 * (3 * v ^ 2) by ring]
        exact gcd_mul_right_eq_one (gcd_eq_one_of_odd hxo)
          (gcd_mul_right_eq_one (gcd_eq_one_of_not_three_dvd hx3) (gcd_pow_right_eq_one 2 hcop_xv))
      obtain ⟨d', k', lam', ρ₁', ρ₂', -, hk', hlam', hρ₁', hρ₂', hklam', hρ', hd12', -, -,
          hv_p, h2w⟩ :=
        exists_coprime_aux_two_mul_of_sq_add_mul_sq_eq_sq (by decide : (0 : ℤ) < 3)
          hx (by positivity) hw_pos heq2 hcop_x6v2
      have hd2' : d' = 2 := eq_two_of_odd_mul_aux_two_mul ⟨1, by ring⟩ hρ' hklam' hd12'
        (w := 3 * v ^ 2) (s := w) (by linarith) (Or.inl h2w)
      subst hd2'
      obtain ⟨a, b, ha, hb, hv_ab, hw_ab⟩ :=
        wakulicz_second_aux_step hv hk' hlam' hklam' hρ' hρ₁' hρ₂' hw3
          (by linarith) (by linarith)
      rcases le_or_gt 0 (u ^ 2 - 9 * v ^ 2) with hnonneg | hneg
      · have hw_val : w = u ^ 2 - 9 * a ^ 2 * b ^ 2 := by
          dsimp [w]; rw [abs_of_nonneg hnonneg, hv_ab]; ring
        have hdesc : a ^ 4 + 9 * a ^ 2 * b ^ 2 + 27 * b ^ 4 = u ^ 2 := by
          linear_combination hw_val - hw_ab
        obtain ⟨x₀, y₀, z₀, hx₀, hy₀, hz₀, hcop₀, hy₀_le, heq₀⟩ :=
          exists_coprime_pos_biquadratic ha hb hu hdesc
        have hb_le_v : b ≤ v := le_of_pos_mul ha hb hv_ab
        have hv_le_y₁ : v ≤ y₁ := le_of_pos_mul hu hv hy₁_uv
        have hn_lt : y₀.natAbs < n :=
          hyn ▸ Int.natAbs_lt_natAbs_of_nonneg_of_lt hy₀.le (by linarith)
        exact ih y₀.natAbs hn_lt x₀ y₀ z₀ rfl hx₀ hy₀ hz₀ hcop₀ heq₀
      · have hw_val : w = -(u ^ 2 - 9 * a ^ 2 * b ^ 2) := by
          dsimp [w]; rw [abs_of_neg hneg, hv_ab]; ring
        have himp : 4 * u ^ 2 + (2 * a ^ 2 - 9 * b ^ 2) ^ 2 + 27 * b ^ 4 = 0 := by
          linear_combination 4 * (hw_val - hw_ab)
        linarith [show 0 < 4 * u ^ 2 + (2 * a ^ 2 - 9 * b ^ 2) ^ 2 + 27 * b ^ 4 by positivity]
    · exact not_three_dvd_sq_add_sq hx3 (b := lam) ⟨k ^ 2 - 6 * y₁ ^ 2, by
        dsimp [A] at hA_param; linarith⟩

/-- The biquadratic Diophantine equation $x^4 + 9 x^2 y^2 + 27 y^4 = z^2$ has no solutions in
positive integers $(x, y, z) \in (\mathbb{Z}^+)^3$. -/
theorem not_exists_pos_wakulicz_quartic :
    ¬ ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      x ^ 4 + 9 * x ^ 2 * y ^ 2 + 27 * y ^ 4 = z ^ 2 := by
  rintro ⟨x, y, z, hx, hy, hz, heq⟩
  obtain ⟨x₀, y₀, z₀, hx₀, hy₀, hz₀, hcop₀, -, heq₀⟩ :=
    exists_coprime_pos_biquadratic hx hy hz heq
  exact not_coprime_wakulicz_quartic_of_natAbs y₀.natAbs x₀ y₀ z₀ rfl hx₀ hy₀ hz₀ hcop₀ heq₀

/-- The biquadratic Diophantine equation $x^4 + 9 x^2 y^2 + 27 y^4 = z^2$ has no solutions in
positive natural numbers $x, y, z > 0$. -/
theorem not_exists_nat_pos_wakulicz_quartic :
    ¬ ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      x ^ 4 + 9 * x ^ 2 * y ^ 2 + 27 * y ^ 4 = z ^ 2 := by
  rintro ⟨x, y, z, hx, hy, hz, heq⟩
  refine not_exists_pos_wakulicz_quartic ⟨x, y, z, Nat.cast_pos.mpr hx, Nat.cast_pos.mpr hy,
    Nat.cast_pos.mpr hz, ?_⟩
  exact_mod_cast heq

/-! ### Companion quartic $x^4 + 3 x^2 y^2 + 3 y^4 = z^2$ -/

private lemma companion_parity_and_three {x y z : ℤ}
    (hcop : Int.gcd x y = 1) (heq : x ^ 4 + 3 * x ^ 2 * y ^ 2 + 3 * y ^ 4 = z ^ 2) :
    ¬ (3 : ℤ) ∣ x ∧ Odd x ∧ Even y := by
  have hx3 : ¬ (3 : ℤ) ∣ x := by
    rintro ⟨x₁, rfl⟩
    have hz2_3 : (3 : ℤ) ∣ z ^ 2 := ⟨27 * x₁ ^ 4 + 9 * x₁ ^ 2 * y ^ 2 + y ^ 4, by
      linear_combination -heq⟩
    obtain ⟨z₁, rfl⟩ := three_dvd_of_dvd_sq hz2_3
    have hy4_3 : (3 : ℤ) ∣ y ^ 4 := ⟨z₁ ^ 2 - 9 * x₁ ^ 4 - 3 * x₁ ^ 2 * y ^ 2, by
      have h3 : 3 * y ^ 4 = 9 * z₁ ^ 2 - 81 * x₁ ^ 4 - 27 * x₁ ^ 2 * y ^ 2 := by
        linear_combination heq
      linarith⟩
    have hy3 : (3 : ℤ) ∣ y := three_dvd_of_dvd_pow_four hy4_3
    have h3gcd : 3 ∣ Int.gcd (3 * x₁) y := Int.dvd_gcd ⟨x₁, rfl⟩ hy3
    rw [hcop] at h3gcd
    omega
  have hnot_even_x : ¬ Even x := by
    intro hxe
    have hye : ¬ Even y := fun hy_ev ↦ by
      have h2gcd : 2 ∣ Int.gcd x y :=
        Int.dvd_gcd (even_iff_two_dvd.mp hxe) (even_iff_two_dvd.mp hy_ev)
      rw [hcop] at h2gcd
      omega
    have hyo : Odd y := Int.not_even_iff_odd.mp hye
    obtain ⟨x₁, rfl⟩ := hxe
    obtain ⟨y₁, rfl⟩ := hyo
    have hmod4 : z ^ 2 % 4 = 3 := by
      have hrew : z ^ 2 = 4 * (4 * x₁ ^ 4 + 3 * x₁ ^ 2 * (2 * y₁ + 1) ^ 2 +
          3 * (4 * y₁ ^ 4 + 8 * y₁ ^ 3 + 6 * y₁ ^ 2 + 2 * y₁)) + 3 := by
        linear_combination -heq
      omega
    rcases sq_emod_four z with hz0 | hz1 <;> omega
  have hxo : Odd x := Int.not_even_iff_odd.mp hnot_even_x
  have hye : Even y := by
    by_contra hy_nev
    have hyo : Odd y := Int.not_even_iff_odd.mp hy_nev
    obtain ⟨x₁, rfl⟩ := hxo
    obtain ⟨y₁, rfl⟩ := hyo
    have hmod4 : z ^ 2 % 4 = 3 := by
      have hrew : z ^ 2 = 4 * (4 * x₁ ^ 4 + 8 * x₁ ^ 3 + 6 * x₁ ^ 2 + 2 * x₁ +
          3 * (4 * x₁ ^ 2 * y₁ ^ 2 + 4 * x₁ ^ 2 * y₁ + x₁ ^ 2 + 4 * x₁ * y₁ ^ 2 +
            4 * x₁ * y₁ + x₁ + y₁ ^ 2 + y₁) +
          3 * (4 * y₁ ^ 4 + 8 * y₁ ^ 3 + 6 * y₁ ^ 2 + 2 * y₁) + 1) + 3 := by
        linear_combination -heq
      omega
    rcases sq_emod_four z with hz0 | hz1 <;> omega
  exact ⟨hx3, hxo, hye⟩

private lemma not_coprime_companion_quartic_of_natAbs :
    ∀ n : ℕ, ∀ x y z : ℤ, y.natAbs = n →
      0 < x → 0 < y → 0 < z → Int.gcd x y = 1 →
      x ^ 4 + 3 * x ^ 2 * y ^ 2 + 3 * y ^ 4 ≠ z ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x y z hyn hx hy hz hcop heq
    obtain ⟨hx3, hxo, hye⟩ := companion_parity_and_three hcop heq
    obtain ⟨y₁, hy₁_two⟩ := even_iff_two_dvd.mp hye
    have hy₁_pos : 0 < y₁ := by linarith
    let A : ℤ := x ^ 2 + 6 * y₁ ^ 2
    let B : ℤ := 2 * y₁ ^ 2
    have hA_pos : 0 < A := by positivity
    have hB_pos : 0 < B := by positivity
    have hAB_eq : A ^ 2 + 3 * B ^ 2 = z ^ 2 := by
      dsimp [A, B]
      rw [← heq, hy₁_two]
      ring
    have hA_odd : Odd A := hxo.pow.add_even ⟨3 * y₁ ^ 2, by ring⟩
    have hcop_xy₁ : Int.gcd x y₁ = 1 :=
      gcd_dvd_right_eq_one hcop ⟨2, by linear_combination hy₁_two⟩
    have hcop_Ay₁2 : Int.gcd A (y₁ ^ 2) = 1 :=
      gcd_add_mul_left_eq_one (k := 6) (gcd_pow_eq_one 2 2 hcop_xy₁)
    have hcop_AB : Int.gcd A B = 1 :=
      gcd_mul_right_eq_one (gcd_eq_one_of_odd hA_odd) hcop_Ay₁2
    obtain ⟨d, k, lam, ρ₁, ρ₂, -, hk, hlam, hρ₁, hρ₂, hklam, hρ, hd12, -, h2A, hB_p, h2z⟩ :=
      exists_coprime_aux_two_mul_of_sq_add_mul_sq_eq_sq (by decide : (0 : ℤ) < 3)
        hA_pos hB_pos hz hAB_eq hcop_AB
    have hd2 : d = 2 := eq_two_of_odd_mul_aux_two_mul ⟨1, by ring⟩ hρ hklam hd12
      (w := y₁ ^ 2) (s := z) (by dsimp [B] at hB_p; linarith) (Or.inl h2z)
    subst hd2
    have hA_param : A = ρ₁ * k ^ 2 - ρ₂ * lam ^ 2 := by linarith
    have hy₁_param : k * lam = y₁ ^ 2 := by dsimp [B] at hB_p; linarith
    obtain ⟨r, s, hr, hs, -, hk_sq, hlam_sq, hy₁_rs⟩ :=
      exists_pos_sq_of_mul_eq_sq_of_gcd_eq_one hk hlam hy₁_pos hklam hy₁_param
    rcases eq_one_three_or_three_one_of_mul_eq_three hρ₁ hρ₂ hρ with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have heq2_raw : x ^ 2 + 3 * (2 * s ^ 2) ^ 2 = (r ^ 2 - 3 * s ^ 2) ^ 2 := by
        dsimp [A] at hA_param
        rw [hk_sq, hlam_sq, hy₁_rs] at hA_param
        linear_combination hA_param
      let w : ℤ := |r ^ 2 - 3 * s ^ 2|
      have hw_sq : w ^ 2 = (r ^ 2 - 3 * s ^ 2) ^ 2 := sq_abs (r ^ 2 - 3 * s ^ 2)
      have heq2 : x ^ 2 + 3 * (2 * s ^ 2) ^ 2 = w ^ 2 := heq2_raw.trans hw_sq.symm
      have hw_pos : 0 < w := by
        have hw_ne : r ^ 2 - 3 * s ^ 2 ≠ 0 := fun h0 ↦ by
          rw [h0] at heq2_raw
          have hpos : 0 < x ^ 2 + 3 * (2 * s ^ 2) ^ 2 := by positivity
          linarith
        exact abs_pos.mpr hw_ne
      have hcop_xs : Int.gcd x s = 1 :=
        gcd_dvd_right_eq_one hcop_xy₁ ⟨r, by linear_combination hy₁_rs⟩
      have hcop_x2s2 : Int.gcd x (2 * s ^ 2) = 1 :=
        gcd_mul_right_eq_one (gcd_eq_one_of_odd hxo) (gcd_pow_right_eq_one 2 hcop_xs)
      obtain ⟨d', k', lam', ρ₁', ρ₂', -, hk', hlam', hρ₁', hρ₂', hklam', hρ', hd12', -, -,
          hs_p, h2w⟩ :=
        exists_coprime_aux_two_mul_of_sq_add_mul_sq_eq_sq (by decide : (0 : ℤ) < 3)
          hx (by positivity) hw_pos heq2 hcop_x2s2
      have hd2' : d' = 2 := eq_two_of_odd_mul_aux_two_mul ⟨1, by ring⟩ hρ' hklam' hd12'
        (w := s ^ 2) (s := w) (by linarith) (Or.inl h2w)
      subst hd2'
      obtain ⟨a₀, b₀, ha₀, hb₀, -, hk'_sq, hlam'_sq, hs_ab₀⟩ :=
        exists_pos_sq_of_mul_eq_sq_of_gcd_eq_one hk' hlam' hs hklam' (by linarith)
      have hex_ab : ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ s = a * b ∧ w = a ^ 4 + 3 * b ^ 4 := by
        rcases eq_one_three_or_three_one_of_mul_eq_three hρ₁' hρ₂' hρ' with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨a₀, b₀, ha₀, hb₀, hs_ab₀, ?_⟩
          rw [hk'_sq, hlam'_sq] at h2w
          linarith
        · refine ⟨b₀, a₀, hb₀, ha₀, by linear_combination hs_ab₀, ?_⟩
          rw [hk'_sq, hlam'_sq] at h2w
          linarith
      obtain ⟨a, b, ha, hb, hs_ab, hw_ab⟩ := hex_ab
      rcases le_or_gt 0 (r ^ 2 - 3 * s ^ 2) with hnonneg | hneg
      · have hw_val : w = r ^ 2 - 3 * a ^ 2 * b ^ 2 := by
          dsimp [w]
          rw [abs_of_nonneg hnonneg, hs_ab]
          ring
        have hdesc : a ^ 4 + 3 * a ^ 2 * b ^ 2 + 3 * b ^ 4 = r ^ 2 := by
          linear_combination hw_val - hw_ab
        obtain ⟨x₀, y₀, z₀, hx₀, hy₀, hz₀, hcop₀, hy₀_le, heq₀⟩ :=
          exists_coprime_pos_biquadratic ha hb hr hdesc
        have hb_le_s : b ≤ s := le_of_pos_mul ha hb hs_ab
        have hs_le_y₁ : s ≤ y₁ := le_of_pos_mul hr hs hy₁_rs
        have hy₀_lt_y : y₀ < y := by linarith
        have hn_lt : y₀.natAbs < n := by
          rw [← hyn]
          exact Int.natAbs_lt_natAbs_of_nonneg_of_lt hy₀.le hy₀_lt_y
        exact ih y₀.natAbs hn_lt x₀ y₀ z₀ rfl hx₀ hy₀ hz₀ hcop₀ heq₀
      · have hw_val : w = -(r ^ 2 - 3 * a ^ 2 * b ^ 2) := by
          dsimp [w]
          rw [abs_of_neg hneg, hs_ab]
          ring
        have himp : 4 * r ^ 2 + (2 * a ^ 2 - 3 * b ^ 2) ^ 2 + 3 * b ^ 4 = 0 := by
          linear_combination 4 * (hw_val - hw_ab)
        have hpos4 : 0 < 4 * r ^ 2 + (2 * a ^ 2 - 3 * b ^ 2) ^ 2 + 3 * b ^ 4 := by positivity
        linarith
    · exact not_three_dvd_sq_add_sq hx3 (b := lam) ⟨k ^ 2 - 2 * y₁ ^ 2, by
        dsimp [A] at hA_param
        linarith⟩

/-- The companion biquadratic Diophantine equation $x^4 + 3 x^2 y^2 + 3 y^4 = z^2$ has no
solutions in positive integers $(x, y, z) \in (\mathbb{Z}^+)^3$. -/
theorem not_exists_pos_companion_quartic :
    ¬ ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      x ^ 4 + 3 * x ^ 2 * y ^ 2 + 3 * y ^ 4 = z ^ 2 := by
  rintro ⟨x, y, z, hx, hy, hz, heq⟩
  obtain ⟨x₀, y₀, z₀, hx₀, hy₀, hz₀, hcop₀, -, heq₀⟩ :=
    exists_coprime_pos_biquadratic hx hy hz heq
  exact not_coprime_companion_quartic_of_natAbs y₀.natAbs x₀ y₀ z₀ rfl hx₀ hy₀ hz₀ hcop₀ heq₀

/-! ### Wakulicz's cubic corollary $x^3 + y^3 = 2 z^3$ -/

private lemma pos_of_cube_pos {w : ℤ} (hw : 0 < w ^ 3) : 0 < w := by
  by_contra hle
  push Not at hle
  linarith [Odd.pow_nonpos (n := 3) ⟨1, rfl⟩ hle]

private lemma exists_coprime_cube_add_cube_eq_two_mul_cube {x y z : ℤ}
    (hxy : x ≠ y) (hz : z ≠ 0) (heq : x ^ 3 + y ^ 3 = 2 * z ^ 3) :
    ∃ x₁ y₁ z₁ : ℤ, x₁ ≠ y₁ ∧ z₁ ≠ 0 ∧ Int.gcd x₁ y₁ = 1 ∧
      x₁ ^ 3 + y₁ ^ 3 = 2 * z₁ ^ 3 := by
  let gn : ℕ := Nat.gcd (Int.gcd x y) z.natAbs
  let g : ℤ := gn
  have hgn_pos : 0 < gn := Nat.gcd_pos_of_pos_right (Int.gcd x y) (Int.natAbs_pos.mpr hz)
  have hg_pos : 0 < g := Nat.cast_pos.mpr hgn_pos
  have hg_xy : g ∣ (Int.gcd x y : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)
  obtain ⟨x₁, hx₁_eq⟩ := hg_xy.trans (Int.gcd_dvd_left x y)
  obtain ⟨y₁, hy₁_eq⟩ := hg_xy.trans (Int.gcd_dvd_right x y)
  obtain ⟨z₁, hz₁_eq⟩ := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right (Int.gcd x y) z.natAbs)
  have hx₁y₁ : x₁ ≠ y₁ := fun h ↦ hxy (by rw [hx₁_eq, hy₁_eq, h])
  have hz₁_ne : z₁ ≠ 0 := fun h ↦ hz (by rw [hz₁_eq, h, mul_zero])
  have heq₁ : x₁ ^ 3 + y₁ ^ 3 = 2 * z₁ ^ 3 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hg_pos.ne')
    linear_combination (by rw [hx₁_eq, hy₁_eq, hz₁_eq]; ring :
      g ^ 3 * (x₁ ^ 3 + y₁ ^ 3) - g ^ 3 * (2 * z₁ ^ 3) = x ^ 3 + y ^ 3 - 2 * z ^ 3) + heq
  have hcop_all : Nat.Coprime (Int.gcd x₁ y₁) z₁.natAbs := by
    apply Nat.mul_left_cancel hgn_pos
    calc
      gn * Nat.gcd (Int.gcd x₁ y₁) z₁.natAbs =
          Nat.gcd (Int.gcd (g * x₁) (g * y₁)) (g * z₁).natAbs := by
        rw [← Nat.gcd_mul_left, Int.gcd_mul_left, Int.natAbs_mul]; rfl
      _ = gn * 1 := by rw [← hx₁_eq, ← hy₁_eq, ← hz₁_eq, mul_one]
  let h : ℕ := Int.gcd x₁ y₁
  have hh_pos : 0 < h := by
    by_cases hx₁0 : x₁ = 0
    · exact Int.gcd_pos_of_ne_zero_right x₁ fun hy0 ↦ hx₁y₁ (hx₁0.trans hy0.symm)
    · exact Int.gcd_pos_of_ne_zero_left y₁ hx₁0
  obtain ⟨qx, hqx⟩ := Int.gcd_dvd_left x₁ y₁
  obtain ⟨qy, hqy⟩ := Int.gcd_dvd_right x₁ y₁
  have hh3_dvd : (h : ℤ) ^ 3 ∣ 2 * z₁ ^ 3 := ⟨qx ^ 3 + qy ^ 3, by
    calc
      2 * z₁ ^ 3 = x₁ ^ 3 + y₁ ^ 3 := heq₁.symm
      _ = (h * qx) ^ 3 + (h * qy) ^ 3 := by rw [← hqx, ← hqy]
      _ = (h : ℤ) ^ 3 * (qx ^ 3 + qy ^ 3) := by ring⟩
  have hh3_nat : h ^ 3 ∣ 2 * z₁.natAbs ^ 3 := by
    obtain ⟨q, hq⟩ := hh3_dvd
    have habs := congrArg Int.natAbs hq
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_pow,
      Int.natAbs_natCast] at habs
    exact ⟨q.natAbs, habs⟩
  have hh3_two : h ^ 3 ∣ 2 :=
    ((hcop_all.pow_left 3).pow_right 3).dvd_of_dvd_mul_right hh3_nat
  have hh3_le : h ^ 3 ≤ 2 := Nat.le_of_dvd (by decide) hh3_two
  have hh_eq1 : h = 1 := by
    by_contra hne1
    have h2 : 2 ≤ h := by omega
    have h8 : 8 ≤ h ^ 3 := by
      calc
        8 = 2 * 2 * 2 := rfl
        _ ≤ h * h * h := Nat.mul_le_mul (Nat.mul_le_mul h2 h2) h2
        _ = h ^ 3 := by ring
    omega
  exact ⟨x₁, y₁, z₁, hx₁y₁, hz₁_ne, hh_eq1, heq₁⟩

private lemma exists_coprime_pos_mul_add_three_sq_eq_cube {x y z : ℤ}
    (hxy : x ≠ y) (hz : z ≠ 0) (heq : x ^ 3 + y ^ 3 = 2 * z ^ 3) :
    ∃ u v w : ℤ, 0 < u ∧ 0 < v ∧ 0 < w ∧
      Int.gcd u v = 1 ∧ u * (u ^ 2 + 3 * v ^ 2) = w ^ 3 := by
  obtain ⟨x₁, y₁, z₁, hx₁y₁, hz₁_ne, hcop₁, heq₁⟩ :=
    exists_coprime_cube_add_cube_eq_two_mul_cube hxy hz heq
  have hx₁_odd : Odd x₁ := by
    by_contra hxe
    rw [Int.not_odd_iff_even] at hxe
    obtain ⟨kx, hkx⟩ := hxe
    have hy₁3_ev : Even (y₁ ^ 3) := ⟨z₁ ^ 3 - 4 * kx ^ 3, by rw [hkx] at heq₁; linarith⟩
    have hy₁_ev : Even y₁ := by
      by_contra hy_nev
      exact (Int.not_odd_iff_even.mpr hy₁3_ev) ((Int.not_even_iff_odd.mp hy_nev).pow)
    have h2gcd : 2 ∣ Int.gcd x₁ y₁ :=
      Int.dvd_gcd (even_iff_two_dvd.mp ⟨kx, hkx⟩) (even_iff_two_dvd.mp hy₁_ev)
    rw [hcop₁] at h2gcd
    omega
  have hy₁_odd : Odd y₁ := by
    by_contra hye
    rw [Int.not_odd_iff_even] at hye
    obtain ⟨ky, hky⟩ := hye
    have hx₁3_ev : Even (x₁ ^ 3) := ⟨z₁ ^ 3 - 4 * ky ^ 3, by rw [hky] at heq₁; linarith⟩
    exact (Int.not_odd_iff_even.mpr hx₁3_ev) hx₁_odd.pow
  obtain ⟨u₀, hu₀⟩ := even_iff_two_dvd.mp (hx₁_odd.add_odd hy₁_odd)
  obtain ⟨v₀, hv₀⟩ := even_iff_two_dvd.mp (hx₁_odd.sub_odd hy₁_odd)
  have hx₁_uv : x₁ = u₀ + v₀ := by linarith
  have hy₁_uv : y₁ = u₀ - v₀ := by linarith
  have hcop_u₀v₀ : Int.gcd u₀ v₀ = 1 := by
    obtain ⟨qu, hqu⟩ := Int.gcd_dvd_left u₀ v₀
    obtain ⟨qv, hqv⟩ := Int.gcd_dvd_right u₀ v₀
    have hdx : (Int.gcd u₀ v₀ : ℤ) ∣ x₁ := ⟨qu + qv, by linear_combination hx₁_uv + hqu + hqv⟩
    have hdy : (Int.gcd u₀ v₀ : ℤ) ∣ y₁ := ⟨qu - qv, by linear_combination hy₁_uv + hqu - hqv⟩
    have hdvd := Int.dvd_gcd hdx hdy
    rw [hcop₁] at hdvd
    exact Nat.eq_one_of_dvd_one hdvd
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ hx₁y₁ (by linarith)
  have hprod₀ : u₀ * (u₀ ^ 2 + 3 * v₀ ^ 2) = z₁ ^ 3 := by
    have h2 : 2 * (u₀ * (u₀ ^ 2 + 3 * v₀ ^ 2)) = 2 * z₁ ^ 3 := by
      rw [← heq₁, hx₁_uv, hy₁_uv]; ring
    linarith
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ (pow_ne_zero 3 hz₁_ne) (by rw [← hprod₀, h0, zero_mul])
  let v : ℤ := |v₀|
  have hv_pos : 0 < v := abs_pos.mpr hv₀_ne
  have hv_sq : v ^ 2 = v₀ ^ 2 := sq_abs v₀
  rcases lt_or_gt_of_ne hu₀_ne with hu₀_neg | hu₀_pos
  · let u : ℤ := -u₀
    have hu_pos : 0 < u := by dsimp [u]; linarith
    have huw : u * (u ^ 2 + 3 * v ^ 2) = (-z₁) ^ 3 := by
      dsimp [u]; rw [hv_sq]; linear_combination -hprod₀
    have hcop_uv : Int.gcd u v = 1 := by
      change Nat.gcd (-u₀).natAbs |v₀|.natAbs = 1
      rw [Int.natAbs_neg, Int.natAbs_abs]
      exact hcop_u₀v₀
    exact ⟨u, v, -z₁, hu_pos, hv_pos, pos_of_cube_pos (by rw [← huw]; positivity), hcop_uv, huw⟩
  · have huw : u₀ * (u₀ ^ 2 + 3 * v ^ 2) = z₁ ^ 3 := by rw [hv_sq]; exact hprod₀
    have hcop_uv : Int.gcd u₀ v = 1 := by
      change Nat.gcd u₀.natAbs |v₀|.natAbs = 1
      rw [Int.natAbs_abs]
      exact hcop_u₀v₀
    exact ⟨u₀, v, z₁, hu₀_pos, hv_pos, pos_of_cube_pos (by rw [← huw]; positivity), hcop_uv, huw⟩

private lemma not_wakulicz_cubic_of_three_dvd {u v w : ℤ}
    (hv : 0 < v) (hw : 0 < w) (hcop : Int.gcd u v = 1)
    (huw : u * (u ^ 2 + 3 * v ^ 2) = w ^ 3) (hu3 : (3 : ℤ) ∣ u) : False := by
  have hv3 : ¬ (3 : ℤ) ∣ v := fun hv_dvd ↦ by
    have h3gcd : 3 ∣ Int.gcd u v := Int.dvd_gcd hu3 hv_dvd
    rw [hcop] at h3gcd
    omega
  obtain ⟨u₁, rfl⟩ := hu3
  have hw3_3 : (3 : ℤ) ∣ w ^ 3 := ⟨3 * u₁ * (3 * u₁ ^ 2 + v ^ 2), by linear_combination -huw⟩
  have hw_3 : (3 : ℤ) ∣ w := by
    have h0 : w ^ 3 % 3 = 0 := Int.emod_eq_zero_of_dvd hw3_3
    rw [cube_emod_three] at h0
    exact Int.dvd_of_emod_eq_zero h0
  obtain ⟨z₁, rfl⟩ := hw_3
  have hz₁_pos : 0 < z₁ := by linarith
  have heq_u₁ : u₁ * (3 * u₁ ^ 2 + v ^ 2) = 3 * z₁ ^ 3 := by
    have h9 : 9 * (u₁ * (3 * u₁ ^ 2 + v ^ 2)) = 9 * (3 * z₁ ^ 3) := by linear_combination huw
    linarith
  have hnot3_fac : ¬ (3 : ℤ) ∣ (3 * u₁ ^ 2 + v ^ 2) := fun ⟨q, hq⟩ ↦
    hv3 (three_dvd_of_dvd_sq ⟨q - u₁ ^ 2, by linarith⟩)
  obtain ⟨u₂, rfl⟩ :=
    three_dvd_of_dvd_mul_of_not_dvd ⟨z₁ ^ 3, by linear_combination heq_u₁⟩ hnot3_fac
  have heq_u₂ : u₂ * (27 * u₂ ^ 2 + v ^ 2) = z₁ ^ 3 := by linarith
  have hfac_pos : 0 < 27 * u₂ ^ 2 + v ^ 2 := by positivity
  have hu₂_pos : 0 < u₂ := pos_of_mul_pos_left (heq_u₂ ▸ pow_pos hz₁_pos 3) hfac_pos.le
  have hcop_u₂v : Int.gcd u₂ v = 1 := gcd_dvd_left_eq_one hcop ⟨9, by ring⟩
  have hcop_cube : Int.gcd u₂ (27 * u₂ ^ 2 + v ^ 2) = 1 := by
    rw [show 27 * u₂ ^ 2 + v ^ 2 = v ^ 2 + (27 * u₂) * u₂ by ring]
    exact gcd_add_mul_right_eq_one (gcd_pow_right_eq_one 2 hcop_u₂v)
  obtain ⟨Y, w₁, hY, hw₁, -, hu₂_Y3, hfac_w₁3, -⟩ :=
    exists_pos_cube_of_mul_eq_cube_of_gcd_eq_one hu₂_pos hfac_pos hz₁_pos hcop_cube heq_u₂
  let A : ℤ := w₁ - 3 * Y ^ 2
  let B : ℤ := w₁ ^ 2 + 3 * w₁ * Y ^ 2 + 9 * Y ^ 4
  have hAB_v2 : A * B = v ^ 2 := by
    dsimp [A, B]; rw [hu₂_Y3] at hfac_w₁3; linear_combination -hfac_w₁3
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hA_pos : 0 < A := pos_of_mul_pos_left (by rw [hAB_v2]; positivity) hB_pos.le
  have hA_not3 : ¬ (3 : ℤ) ∣ A := fun ⟨q, hq⟩ ↦
    hv3 (three_dvd_of_dvd_sq ⟨q * B, by rw [← hAB_v2, hq]; ring⟩)
  have hcop_Yv : Int.gcd Y v = 1 :=
    gcd_dvd_left_eq_one hcop_u₂v ⟨Y ^ 2, by rw [hu₂_Y3]; ring⟩
  have hcop_AY : Int.gcd A Y = 1 :=
    gcd_dvd_left_eq_one (gcd_pow_left_eq_one 2 (Int.gcd_comm Y v ▸ hcop_Yv)) ⟨B, hAB_v2.symm⟩
  have hcop_A27Y4 : Int.gcd A (27 * Y ^ 4) = 1 := by
    rw [show (27 : ℤ) * Y ^ 4 = 3 * (3 * (3 * Y ^ 4)) by ring]
    have hA3 : Int.gcd A 3 = 1 := gcd_eq_one_of_not_three_dvd hA_not3
    exact gcd_mul_right_eq_one hA3
      (gcd_mul_right_eq_one hA3 (gcd_mul_right_eq_one hA3 (gcd_pow_right_eq_one 4 hcop_AY)))
  have hB_in_A : B = A ^ 2 + 9 * A * Y ^ 2 + 27 * Y ^ 4 := by dsimp [A, B]; ring
  have hcop_AB : Int.gcd A B = 1 := by
    rw [show B = 27 * Y ^ 4 + (A + 9 * Y ^ 2) * A by rw [hB_in_A]; ring]
    exact gcd_add_mul_right_eq_one hcop_A27Y4
  obtain ⟨X, Z, hX, hZ, -, hA_X2, hB_Z2, -⟩ :=
    exists_pos_sq_of_mul_eq_sq_of_gcd_eq_one hA_pos hB_pos hv hcop_AB hAB_v2
  refine not_exists_pos_wakulicz_quartic ⟨X, Y, Z, hX, hY, hZ, ?_⟩
  rw [hA_X2, hB_Z2] at hB_in_A; linear_combination -hB_in_A

private lemma not_wakulicz_cubic_of_not_three_dvd {u v w : ℤ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hcop : Int.gcd u v = 1)
    (huw : u * (u ^ 2 + 3 * v ^ 2) = w ^ 3) (hu3 : ¬ (3 : ℤ) ∣ u) : False := by
  have hcop_cube : Int.gcd u (u ^ 2 + 3 * v ^ 2) = 1 := by
    rw [show u ^ 2 + 3 * v ^ 2 = 3 * v ^ 2 + u * u by ring]
    exact gcd_add_mul_right_eq_one
      (gcd_mul_right_eq_one (gcd_eq_one_of_not_three_dvd hu3) (gcd_pow_right_eq_one 2 hcop))
  obtain ⟨Y, w₁, hY, -, hcop_Yw₁, hu_Y3, hfac_w₁3, -⟩ :=
    exists_pos_cube_of_mul_eq_cube_of_gcd_eq_one hu (by positivity) hw hcop_cube huw
  have hY_not3 : ¬ (3 : ℤ) ∣ Y := fun ⟨q, hq⟩ ↦ hu3 ⟨9 * q ^ 3, by rw [hu_Y3, hq]; ring⟩
  have hw₁_sub_3 : (3 : ℤ) ∣ (w₁ - Y ^ 2) := by
    have hY2_mod : Y ^ 2 % 3 = 1 := sq_emod_three_of_not_dvd hY_not3
    have hw₁_mod : w₁ % 3 = 1 := by
      rw [← cube_emod_three, ← hfac_w₁3, hu_Y3]
      have hrew : (Y ^ 3) ^ 2 + 3 * v ^ 2 = (Y ^ 2) ^ 3 + 3 * v ^ 2 := by ring
      rw [hrew, Int.add_emod, cube_emod_three, hY2_mod,
        Int.emod_eq_zero_of_dvd ⟨v ^ 2, rfl⟩]
      rfl
    exact Int.dvd_of_emod_eq_zero (by omega)
  obtain ⟨A, hA_eq⟩ := hw₁_sub_3
  have hw₁_eq : w₁ = Y ^ 2 + 3 * A := by linarith
  have h3v2_eq : 3 * v ^ 2 = 9 * A * (Y ^ 4 + 3 * Y ^ 2 * A + 3 * A ^ 2) := by
    rw [hu_Y3, hw₁_eq] at hfac_w₁3
    linear_combination hfac_w₁3
  obtain ⟨v₁, rfl⟩ :=
    three_dvd_of_dvd_sq (a := v) ⟨A * (Y ^ 4 + 3 * Y ^ 2 * A + 3 * A ^ 2), by linarith⟩
  have hv₁_pos : 0 < v₁ := by linarith
  let B : ℤ := Y ^ 4 + 3 * Y ^ 2 * A + 3 * A ^ 2
  have hAB_3v₁2 : A * B = 3 * v₁ ^ 2 := by dsimp [B]; linarith
  have hB_pos : 0 < B := pos_quad_companion Y A hY
  have hB_not3 : ¬ (3 : ℤ) ∣ B := fun ⟨q, hq⟩ ↦
    hY_not3 (three_dvd_of_dvd_pow_four ⟨q - Y ^ 2 * A - A ^ 2, by dsimp [B] at hq; linarith⟩)
  obtain ⟨A₁, rfl⟩ :=
    three_dvd_of_dvd_mul_of_not_dvd (a := B) (b := A)
      ⟨v₁ ^ 2, by linear_combination hAB_3v₁2⟩ hB_not3
  have hA₁B_v₁2 : A₁ * B = v₁ ^ 2 := by linarith
  have hA₁_pos : 0 < A₁ := pos_of_mul_pos_left (by rw [hA₁B_v₁2]; positivity) hB_pos.le
  have hcop_AY : Int.gcd (3 * A₁) Y = 1 := by
    obtain ⟨qA, hqA⟩ := Int.gcd_dvd_left (3 * A₁) Y
    obtain ⟨qY, hqY⟩ := Int.gcd_dvd_right (3 * A₁) Y
    have hdY : (Int.gcd (3 * A₁) Y : ℤ) ∣ Y := ⟨qY, hqY⟩
    have hdw₁ : (Int.gcd (3 * A₁) Y : ℤ) ∣ w₁ :=
      ⟨Int.gcd (3 * A₁) Y * qY ^ 2 + 3 * qA, by
        linear_combination hw₁_eq + (Y + Int.gcd (3 * A₁) Y * qY) * hqY + 3 * hqA⟩
    have hdvd := Int.dvd_gcd hdY hdw₁
    rw [hcop_Yw₁] at hdvd
    exact Nat.eq_one_of_dvd_one hdvd
  have hcop_AB : Int.gcd (3 * A₁) B = 1 := by
    have hrew : B = Y ^ 4 + (3 * Y ^ 2 + 9 * A₁) * (3 * A₁) := by dsimp [B]; ring
    rw [hrew]
    exact gcd_add_mul_right_eq_one (gcd_pow_right_eq_one 4 hcop_AY)
  have hcop_A₁B : Int.gcd A₁ B = 1 := gcd_dvd_left_eq_one hcop_AB ⟨3, by ring⟩
  obtain ⟨W, Z, hW, hZ, -, hA₁_W2, hB_Z2, -⟩ :=
    exists_pos_sq_of_mul_eq_sq_of_gcd_eq_one hA₁_pos hB_pos hv₁_pos hcop_A₁B hA₁B_v₁2
  refine not_exists_pos_wakulicz_quartic ⟨Y, W, Z, hY, hW, hZ, ?_⟩
  dsimp [B] at hB_Z2
  rw [hA₁_W2] at hB_Z2
  linear_combination hB_Z2

/-- Wakulicz's cubic theorem: the Diophantine equation $x^3 + y^3 = 2 z^3$ has no integer solutions
$(x, y, z) \in \mathbb{Z}^3$ with $x \neq y$ and $z \neq 0$. -/
theorem not_exists_int_cube_add_cube_eq_two_mul_cube :
    ¬ ∃ x y z : ℤ, x ≠ y ∧ z ≠ 0 ∧ x ^ 3 + y ^ 3 = 2 * z ^ 3 := by
  rintro ⟨x, y, z, hxy, hz, heq⟩
  obtain ⟨u, v, w, hu, hv, hw, hcop, huw⟩ :=
    exists_coprime_pos_mul_add_three_sq_eq_cube hxy hz heq
  by_cases hu3 : (3 : ℤ) ∣ u
  · exact not_wakulicz_cubic_of_three_dvd hv hw hcop huw hu3
  · exact not_wakulicz_cubic_of_not_three_dvd hu hv hw hcop huw hu3

/-- Sharpness of the $x \neq y$ hypothesis in
`Papers.«arxiv-0905.3346».not_exists_int_cube_add_cube_eq_two_mul_cube`: the diagonal triple
$(x, y, z) = (1, 1, 1)$ satisfies $z \neq 0$ and $x^3 + y^3 = 2 z^3$. -/
theorem exists_int_cube_add_cube_eq_two_mul_cube_diag :
    ∃ x y z : ℤ, z ≠ 0 ∧ x ^ 3 + y ^ 3 = 2 * z ^ 3 :=
  ⟨1, 1, 1, by decide, by decide⟩

/-- Sharpness of the $z \neq 0$ hypothesis in
`Papers.«arxiv-0905.3346».not_exists_int_cube_add_cube_eq_two_mul_cube`: the triple
$(x, y, z) = (1, -1, 0)$ satisfies $x \neq y$ and $x^3 + y^3 = 2 z^3$. -/
theorem exists_int_cube_add_cube_eq_two_mul_cube_zero :
    ∃ x y z : ℤ, x ≠ y ∧ x ^ 3 + y ^ 3 = 2 * z ^ 3 :=
  ⟨1, -1, 0, by decide, by decide⟩

end Papers.arxiv_0905_3346

end
