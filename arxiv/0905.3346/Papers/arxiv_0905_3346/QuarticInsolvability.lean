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

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Int
import Papers.arxiv_0905_3346.AuxiliaryEquation
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Find
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive-Integer Insolvability of $x^4 + 2 n x^2 y^2 + m y^4 = z^2$

This module establishes the positive-integer insolvability of the biquadratic Diophantine family
$x^4 + 2 n x^2 y^2 + m y^4 = z^2$ in $(\mathbb{Z}^+)^3$ when $n > 0$, $p > 0$ is an odd prime
satisfying $(n \equiv 0 \pmod{4} \wedge p \equiv 3 \pmod{8})$ or
$(n \equiv 2 \pmod{4} \wedge p \equiv 7 \pmod{8})$, and $|n^2 - p|$ is prime with $m = n^2 - p$.
The proof proceeds by primitive reduction, parity and mod-$8$ congruence analysis, coprime
fourth-power factorization of $(x_0^2 + n y_0^2 \pm z_0)/2$, parametric analysis via the
auxiliary equation $u^2 + \ell v^2 = w^2$, and Fermat infinite descent on the product $x y$.

Concrete specializations are proved across all four congruence and sign branches, together with
four positive-integer counterexample witnesses demonstrating that each hypothesis ($n > 0$,
$p > 0$, the joint mod-$4$/mod-$8$ congruence condition, and primality of $|m|$) is indispensable.

## Main declarations

- `Papers.«arxiv-0905.3346».exists_coprime_pos_quartic_eq_sq_le`: primitive reduction dividing a
  positive solution $(X_0, Y_0, Z_0)$ by $\delta = \gcd(X_0, Y_0)$ (and $Z_0$ by $\delta^2$) to
  obtain a coprime positive solution $(x_0, y_0, z_0)$ with $x_0 y_0 \le X_0 Y_0$.
- `Papers.«arxiv-0905.3346».odd_and_even_and_gcd_eq_one_of_coprime_quartic_eq_sq`: parity and
  coprimality forced on any coprime solution ($x_0, z_0$ odd, $y_0$ even, $\gcd(y_0, z_0) = 1$).
- `Papers.«arxiv-0905.3346».sq_add_mul_sq_sq_sub_sq_eq`: algebraic reformulation
  $(x_0^2 + n y_0^2)^2 - z_0^2 = p y_0^4$ when $m = n^2 - p$.
- `Papers.«arxiv-0905.3346».gcd_sq_add_mul_sq_eq_one_of_coprime_quartic_eq_sq`: coprimality
  $\gcd(x_0^2 + n y_0^2, z_0) = 1$ for coprime solutions when $p$ is prime.
- `Papers.«arxiv-0905.3346».exists_fourth_power_split_of_coprime_quartic_eq_sq`: coprime
  fourth-power decomposition of $x_0^2 + n y_0^2 = \delta_1 + \delta_2$ into either
  $(\delta_1, \delta_2) = (4 p y_1^4, y_2^4)$ or $(\delta_1, \delta_2) = (4 y_1^4, p y_2^4)$ with
  $y_0 = 2 y_1 y_2$.
- `Papers.«arxiv-0905.3346».not_sq_add_mul_sq_eq_four_mul_fourth_add_mul_fourth`: modulo-$4$
  refutation of the branch $x_0^2 + n y_0^2 = 4 y_1^4 + p y_2^4$.
- `Papers.«arxiv-0905.3346».not_sq_eq_neg_fourth_add_two_mul_sub_fourth_of_coprime`: modulo-$4$
  refutation of $y_2^2 = -\rho_1 k_1^4 + 2 n k_1^2 \lambda_1^2 - \rho_2 \lambda_1^4$ for coprime
  $(k_1, \lambda_1)$ when $n$ is even and $\rho_1 \equiv \rho_2 \equiv 1 \pmod{4}$.
- `Papers.«arxiv-0905.3346».exists_lt_pos_quartic_eq_sq_of_pos_sub_prime`: infinite-descent step
  producing a positive solution with strictly smaller coordinate product when $m = n^2 - p > 0$
  is prime.
- `Papers.«arxiv-0905.3346».exists_lt_pos_quartic_eq_sq_of_neg_sub_prime`: infinite-descent step
  producing a positive solution with strictly smaller coordinate product when $N = p - n^2 > 0$
  is prime.
- `Papers.«arxiv-0905.3346».not_exists_pos_quartic_eq_sq`: main insolvability theorem in
  $(\mathbb{Z}^+)^3$.
- `Papers.«arxiv-0905.3346».not_exists_nat_pos_quartic_eq_sq`: natural-number specialization of
  `Papers.«arxiv-0905.3346».not_exists_pos_quartic_eq_sq`.
- `Papers.«arxiv-0905.3346».not_exists_pos_quartic_eq_sq_four_three_thirteen`,
  `Papers.«arxiv-0905.3346».not_exists_pos_quartic_eq_sq_six_seven_twentynine`,
  `Papers.«arxiv-0905.3346».not_exists_pos_quartic_eq_sq_four_nineteen_neg_three`,
  `Papers.«arxiv-0905.3346».not_exists_pos_quartic_eq_sq_two_seven_neg_three`: concrete
  joint-satisfiability and insolvability specializations across all four congruence and sign
  branches.
- `Papers.«arxiv-0905.3346».exists_pos_quartic_eq_sq_neg_n_witness`,
  `Papers.«arxiv-0905.3346».exists_pos_quartic_eq_sq_neg_p_witness`,
  `Papers.«arxiv-0905.3346».exists_pos_quartic_eq_sq_bad_mod_witness`,
  `Papers.«arxiv-0905.3346».exists_pos_quartic_eq_sq_composite_m_witness`: positive-integer
  counterexample witnesses establishing sharpness of each hypothesis of
  `Papers.«arxiv-0905.3346».not_exists_pos_quartic_eq_sq`.

## Source correspondence

Corresponds to Section 3 (and numerical instances from Section 4) of
`main.tex` (`arXiv:0905.3346v1`, `main.tex:83-556`):
- Main theorem, Theorem 1 (`main.tex:85-109`):
  `Papers.«arxiv-0905.3346».not_exists_pos_quartic_eq_sq`,
  `Papers.«arxiv-0905.3346».not_exists_nat_pos_quartic_eq_sq`.
- Primitive reduction, Equation `(3)` (`main.tex:113-127`):
  `Papers.«arxiv-0905.3346».exists_coprime_pos_quartic_eq_sq_le`.
- Parity and coprimality, Equation `(4)` (`main.tex:128-165`):
  `Papers.«arxiv-0905.3346».odd_and_even_and_gcd_eq_one_of_coprime_quartic_eq_sq`.
- Difference-of-squares identity `(5)` and coprimality `(6)` (`main.tex:167-187`):
  `Papers.«arxiv-0905.3346».sq_add_mul_sq_sq_sub_sq_eq`,
  `Papers.«arxiv-0905.3346».gcd_sq_add_mul_sq_eq_one_of_coprime_quartic_eq_sq`.
- Half-sum/difference decomposition `(7)`, `(8)`, and fourth-power split `(9)` (`main.tex:189-230`):
  `Papers.«arxiv-0905.3346».exists_fourth_power_split_of_coprime_quartic_eq_sq`.
- Case 1 congruence contradiction (`main.tex:235-245`):
  `Papers.«arxiv-0905.3346».not_sq_add_mul_sq_eq_four_mul_fourth_add_mul_fourth`.
- Subcase 2(i) descent `(10)` and `(10a)`–`(10e)` (`main.tex:252-363`):
  `Papers.«arxiv-0905.3346».not_sq_eq_neg_fourth_add_two_mul_sub_fourth_of_coprime`,
  `Papers.«arxiv-0905.3346».exists_lt_pos_quartic_eq_sq_of_pos_sub_prime`.
- Subcase 2(ii) descent `(11)`, `(12)`, and `(12a)`–`(12d)` (`main.tex:367-465`):
  `Papers.«arxiv-0905.3346».exists_lt_pos_quartic_eq_sq_of_neg_sub_prime`.
- Concrete numerical instances across branches (`main.tex:467-556`) and sharpness witnesses:
  `Papers.«arxiv-0905.3346».not_exists_pos_quartic_eq_sq_four_three_thirteen`,
  `Papers.«arxiv-0905.3346».not_exists_pos_quartic_eq_sq_six_seven_twentynine`,
  `Papers.«arxiv-0905.3346».not_exists_pos_quartic_eq_sq_four_nineteen_neg_three`,
  `Papers.«arxiv-0905.3346».not_exists_pos_quartic_eq_sq_two_seven_neg_three`,
  `Papers.«arxiv-0905.3346».exists_pos_quartic_eq_sq_neg_n_witness`,
  `Papers.«arxiv-0905.3346».exists_pos_quartic_eq_sq_neg_p_witness`,
  `Papers.«arxiv-0905.3346».exists_pos_quartic_eq_sq_bad_mod_witness`,
  `Papers.«arxiv-0905.3346».exists_pos_quartic_eq_sq_composite_m_witness`.
-/

@[expose] public section

namespace Papers.arxiv_0905_3346

private lemma dvd_of_sq_dvd_sq_pos {a b : ℤ} (ha : 0 < a) (h : a ^ 2 ∣ b ^ 2) : a ∣ b := by
  let an : ℕ := a.natAbs
  let bn : ℕ := b.natAbs
  have han_pos : 0 < an := Int.natAbs_pos.mpr ha.ne'
  have hnat_sq : an ^ 2 ∣ bn ^ 2 := by
    obtain ⟨q, hq⟩ := h
    exact ⟨q.natAbs, by simpa [Int.natAbs_mul, Int.natAbs_pow, an, bn] using congrArg Int.natAbs hq⟩
  let g : ℕ := Nat.gcd an bn
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left bn han_pos
  obtain ⟨a₁, ha₁⟩ := Nat.gcd_dvd_left an bn
  obtain ⟨b₁, hb₁⟩ := Nat.gcd_dvd_right an bn
  have hcop : Nat.Coprime (a₁ ^ 2) (b₁ ^ 2) := by
    have hc : Nat.Coprime a₁ b₁ := by
      apply Nat.mul_left_cancel hg_pos
      rw [mul_one, ← Nat.gcd_mul_left, ← ha₁, ← hb₁]
    exact (hc.pow_left 2).pow_right 2
  have ha₁_dvd : a₁ ^ 2 ∣ b₁ ^ 2 := by
    apply Nat.dvd_of_mul_dvd_mul_left (pow_pos hg_pos 2)
    have h1 : g ^ 2 * a₁ ^ 2 = an ^ 2 := by rw [ha₁]; ring
    have h2 : g ^ 2 * b₁ ^ 2 = bn ^ 2 := by rw [hb₁]; ring
    rwa [h1, h2]
  have ha₁_sq_one : a₁ ^ 2 = 1 :=
    Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using ha₁_dvd))
  have ha₁_one : a₁ = 1 := Nat.eq_one_of_dvd_one ⟨a₁, by simpa [sq] using ha₁_sq_one.symm⟩
  have han_dvd : an ∣ bn := by
    rw [ha₁_one, mul_one] at ha₁
    exact ha₁ ▸ Nat.gcd_dvd_right an bn
  exact Int.natAbs_dvd_natAbs.mp han_dvd

private lemma not_even_and_even_of_gcd_eq_one {a b : ℤ} (hcop : Int.gcd a b = 1)
    (ha : Even a) (hb : Even b) : False := by
  have h2g : 2 ∣ Int.gcd a b := Int.dvd_gcd (even_iff_two_dvd.mp ha) (even_iff_two_dvd.mp hb)
  rw [hcop] at h2g
  norm_num at h2g

private lemma sq_emod_four_of_odd {a : ℤ} (ha : Odd a) : a ^ 2 % 4 = 1 := by
  obtain ⟨k, rfl⟩ := ha
  have h : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
  omega

private lemma fourth_emod_four_of_odd {a : ℤ} (ha : Odd a) : a ^ 4 % 4 = 1 := by
  have h : a ^ 4 = (a ^ 2) ^ 2 := by ring
  exact h ▸ sq_emod_four_of_odd (ha.pow (n := 2))

private lemma fourth_emod_four_of_even {a : ℤ} (ha : Even a) : a ^ 4 % 4 = 0 := by
  obtain ⟨k, rfl⟩ := ha
  have h : (k + k) ^ 4 = 4 * (4 * k ^ 4) := by ring
  omega

private lemma sq_emod_four_eq_zero_or_one (a : ℤ) : a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1 := by
  rcases Int.even_or_odd a with ⟨k, rfl⟩ | ha
  · left
    have h : (k + k) ^ 2 = 4 * k ^ 2 := by ring
    omega
  · exact Or.inr (sq_emod_four_of_odd ha)

private lemma sq_emod_eight_of_odd {a : ℤ} (ha : Odd a) : a ^ 2 % 8 = 1 := by
  obtain ⟨k, rfl⟩ := ha
  obtain ⟨c, hc⟩ := Int.even_mul_succ_self k
  have h : (2 * k + 1) ^ 2 = 8 * c + 1 := by linear_combination 4 * hc
  omega

private lemma fourth_emod_eight_of_odd {a : ℤ} (ha : Odd a) : a ^ 4 % 8 = 1 := by
  have h : a ^ 4 = (a ^ 2) ^ 2 := by ring
  exact h ▸ sq_emod_eight_of_odd (ha.pow (n := 2))

private lemma even_of_quartic_cong {n p : ℤ}
    (hcong : (n ≡ 0 [ZMOD 4] ∧ p ≡ 3 [ZMOD 8]) ∨ (n ≡ 2 [ZMOD 4] ∧ p ≡ 7 [ZMOD 8])) :
    Even n := by
  rcases hcong with ⟨hn4, -⟩ | ⟨hn4, -⟩ <;>
  · rw [Int.ModEq] at hn4
    exact Int.not_odd_iff_even.mp (by rw [Int.odd_iff]; omega)

private lemma mod_four_of_quartic_cong {n p : ℤ}
    (hcong : (n ≡ 0 [ZMOD 4] ∧ p ≡ 3 [ZMOD 8]) ∨ (n ≡ 2 [ZMOD 4] ∧ p ≡ 7 [ZMOD 8])) :
    p ≡ 3 [ZMOD 4] := by
  rcases hcong with ⟨-, hp8⟩ | ⟨-, hp8⟩ <;> { rw [Int.ModEq] at hp8 ⊢; omega }

private lemma sub_emod_eight_eq_five_of_quartic_cong {n p m : ℤ}
    (hcong : (n ≡ 0 [ZMOD 4] ∧ p ≡ 3 [ZMOD 8]) ∨ (n ≡ 2 [ZMOD 4] ∧ p ≡ 7 [ZMOD 8]))
    (hm_eq : m = n ^ 2 - p) :
    m % 8 = 5 := by
  subst hm_eq
  rcases hcong with ⟨hn4, hp8⟩ | ⟨hn4, hp8⟩
  · rw [Int.ModEq] at hn4 hp8
    let q : ℤ := n / 4
    have hn_eq : n = 4 * q := by omega
    have hsq : n ^ 2 = 8 * (2 * q ^ 2) := by rw [hn_eq]; ring
    omega
  · rw [Int.ModEq] at hn4 hp8
    let q : ℤ := n / 4
    have hn_eq : n = 4 * q + 2 := by omega
    have hsq : n ^ 2 = 8 * (2 * q ^ 2 + 2 * q) + 4 := by rw [hn_eq]; ring
    omega

private lemma eq_one_and_eq_or_eq_and_eq_one_of_mul_eq_prime {ρ₁ ρ₂ q : ℤ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hq : Prime q) (hmul : ρ₁ * ρ₂ = q) :
    (ρ₁ = 1 ∧ ρ₂ = q) ∨ (ρ₁ = q ∧ ρ₂ = 1) := by
  rcases hq.irreducible.isUnit_or_isUnit hmul.symm with hu₁ | hu₂
  · left
    have h1 : ρ₁ = 1 := by rcases Int.isUnit_iff.mp hu₁ with rfl | rfl <;> [rfl; linarith]
    subst h1
    exact ⟨rfl, by linarith⟩
  · right
    have h2 : ρ₂ = 1 := by rcases Int.isUnit_iff.mp hu₂ with rfl | rfl <;> [rfl; linarith]
    subst h2
    exact ⟨by linarith, rfl⟩

private lemma descent_prod_lt {x₀ y₀ y₁ y₂ k₁ lam₁ : ℤ}
    (hx₀ : 0 < x₀) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (hy₀_eq : y₀ = 2 * y₁ * y₂) (hy₁_eq : y₁ = k₁ * lam₁) :
    k₁ * lam₁ < x₀ * y₀ := by
  have hy₀_pos : 0 < y₀ := by rw [hy₀_eq]; positivity
  nlinarith

/-- Every positive integer solution $(X_0, Y_0, Z_0) \in (\mathbb{Z}^+)^3$ to
$X_0^4 + 2 n X_0^2 Y_0^2 + m Y_0^4 = Z_0^2$ reduces, upon dividing $X_0, Y_0$ by
$\delta = \gcd(X_0, Y_0)$ and $Z_0$ by $\delta^2$, to a positive integer solution $(x_0, y_0, z_0)$
satisfying $\gcd(x_0, y_0) = 1$, $\delta^2 x_0 y_0 = X_0 Y_0$, and $x_0 y_0 \le X_0 Y_0$. -/
theorem exists_coprime_pos_quartic_eq_sq_le {n m X₀ Y₀ Z₀ : ℤ}
    (hX₀ : 0 < X₀) (hY₀ : 0 < Y₀) (hZ₀ : 0 < Z₀)
    (heq : X₀ ^ 4 + 2 * n * X₀ ^ 2 * Y₀ ^ 2 + m * Y₀ ^ 4 = Z₀ ^ 2) :
    ∃ x₀ y₀ z₀ : ℤ,
      0 < x₀ ∧ 0 < y₀ ∧ 0 < z₀ ∧
      Int.gcd x₀ y₀ = 1 ∧
      (Int.gcd X₀ Y₀ : ℤ) ^ 2 * (x₀ * y₀) = X₀ * Y₀ ∧
      x₀ * y₀ ≤ X₀ * Y₀ ∧
      x₀ ^ 4 + 2 * n * x₀ ^ 2 * y₀ ^ 2 + m * y₀ ^ 4 = z₀ ^ 2 := by
  let δn : ℕ := Int.gcd X₀ Y₀
  let δ : ℤ := δn
  have hδn_pos : 0 < δn := Int.gcd_pos_of_ne_zero_left Y₀ hX₀.ne'
  have hδ_pos : 0 < δ := Nat.cast_pos.mpr hδn_pos
  obtain ⟨x₀, hx₀_eq⟩ : δ ∣ X₀ := Int.gcd_dvd_left X₀ Y₀
  obtain ⟨y₀, hy₀_eq⟩ : δ ∣ Y₀ := Int.gcd_dvd_right X₀ Y₀
  have hx₀_pos : 0 < x₀ := pos_of_mul_pos_right (hx₀_eq ▸ hX₀) hδ_pos.le
  have hy₀_pos : 0 < y₀ := pos_of_mul_pos_right (hy₀_eq ▸ hY₀) hδ_pos.le
  have hcop : Int.gcd x₀ y₀ = 1 := by
    apply Nat.mul_left_cancel hδn_pos
    have hmul : Int.gcd (δ * x₀) (δ * y₀) = δ.natAbs * Int.gcd x₀ y₀ :=
      Int.gcd_mul_left δ x₀ y₀
    rw [← hx₀_eq, ← hy₀_eq] at hmul
    simpa [δ, δn] using hmul.symm
  have hδ4_dvd : (δ ^ 2) ^ 2 ∣ Z₀ ^ 2 := by
    refine ⟨x₀ ^ 4 + 2 * n * x₀ ^ 2 * y₀ ^ 2 + m * y₀ ^ 4, ?_⟩
    calc
      Z₀ ^ 2 = X₀ ^ 4 + 2 * n * X₀ ^ 2 * Y₀ ^ 2 + m * Y₀ ^ 4 := heq.symm
      _ = (δ * x₀) ^ 4 + 2 * n * (δ * x₀) ^ 2 * (δ * y₀) ^ 2 + m * (δ * y₀) ^ 4 := by
        rw [← hx₀_eq, ← hy₀_eq]
      _ = (δ ^ 2) ^ 2 * (x₀ ^ 4 + 2 * n * x₀ ^ 2 * y₀ ^ 2 + m * y₀ ^ 4) := by ring
  obtain ⟨z₀, hz₀_eq⟩ := dvd_of_sq_dvd_sq_pos (pow_pos hδ_pos 2) hδ4_dvd
  have hz₀_pos : 0 < z₀ := pos_of_mul_pos_right (hz₀_eq ▸ hZ₀) (pow_pos hδ_pos 2).le
  have hprod_eq : δ ^ 2 * (x₀ * y₀) = X₀ * Y₀ := by
    rw [hx₀_eq, hy₀_eq]; ring
  have hprod_le : x₀ * y₀ ≤ X₀ * Y₀ := by
    have h1 : 1 ≤ δ ^ 2 := by nlinarith [hδ_pos]
    nlinarith [mul_pos hx₀_pos hy₀_pos, hprod_eq]
  have heq₀ : x₀ ^ 4 + 2 * n * x₀ ^ 2 * y₀ ^ 2 + m * y₀ ^ 4 = z₀ ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 4 hδ_pos.ne')
    rw [hx₀_eq, hy₀_eq, hz₀_eq] at heq
    linear_combination heq
  exact ⟨x₀, y₀, z₀, hx₀_pos, hy₀_pos, hz₀_pos, hcop, hprod_eq, hprod_le, heq₀⟩

/-- If $p$ is odd, $(n \equiv 0 \pmod{4} \wedge p \equiv 3 \pmod{8})$ or
$(n \equiv 2 \pmod{4} \wedge p \equiv 7 \pmod{8})$, $m = n^2 - p$, and integers $x_0, y_0, z_0$
with $\gcd(x_0, y_0) = 1$ satisfy $x_0^4 + 2 n x_0^2 y_0^2 + m y_0^4 = z_0^2$, then $x_0$ is odd,
$y_0$ is even, $z_0$ is odd, and $\gcd(y_0, z_0) = 1$. -/
theorem odd_and_even_and_gcd_eq_one_of_coprime_quartic_eq_sq {n p m x₀ y₀ z₀ : ℤ}
    (hp_odd : Odd p)
    (hcong : (n ≡ 0 [ZMOD 4] ∧ p ≡ 3 [ZMOD 8]) ∨ (n ≡ 2 [ZMOD 4] ∧ p ≡ 7 [ZMOD 8]))
    (hm_eq : m = n ^ 2 - p)
    (hcop : Int.gcd x₀ y₀ = 1)
    (heq : x₀ ^ 4 + 2 * n * x₀ ^ 2 * y₀ ^ 2 + m * y₀ ^ 4 = z₀ ^ 2) :
    Odd x₀ ∧ Even y₀ ∧ Odd z₀ ∧ Int.gcd y₀ z₀ = 1 := by
  have hn_even : Even n := even_of_quartic_cong hcong
  have hm_odd : Odd m := by
    rw [hm_eq]
    exact (hn_even.pow_of_ne_zero (by decide)).sub_odd hp_odd
  have hm_mod8 : m % 8 = 5 := sub_emod_eight_eq_five_of_quartic_cong hcong hm_eq
  have hx₀_odd : Odd x₀ := by
    rcases Int.even_or_odd x₀ with hx_ev | hx_od
    · exfalso
      rcases Int.even_or_odd y₀ with hy_ev | hy_od
      · exact not_even_and_even_of_gcd_eq_one hcop hx_ev hy_ev
      · obtain ⟨a, rfl⟩ := hx_ev
        have hz_sq_odd : Odd (z₀ ^ 2) := by
          rw [← heq]
          have h1 : Even ((a + a) ^ 4 + 2 * n * (a + a) ^ 2 * y₀ ^ 2) :=
            ⟨8 * a ^ 4 + 4 * n * a ^ 2 * y₀ ^ 2, by ring⟩
          exact h1.add_odd (hm_odd.mul hy_od.pow)
        have hz_odd : Odd z₀ := (Int.odd_pow' (by decide)).mp hz_sq_odd
        have hz_mod8 : z₀ ^ 2 % 8 = 1 := sq_emod_eight_of_odd hz_odd
        have hy_mod8 : y₀ ^ 4 % 8 = 1 := fourth_emod_eight_of_odd hy_od
        have hlhs : (a + a) ^ 4 + 2 * n * (a + a) ^ 2 * y₀ ^ 2 =
            8 * (2 * a ^ 4 + n * a ^ 2 * y₀ ^ 2) := by ring
        have hmod : (8 * (2 * a ^ 4 + n * a ^ 2 * y₀ ^ 2) + m * y₀ ^ 4) % 8 = z₀ ^ 2 % 8 := by
          rw [← hlhs, heq]
        have hm_mul_mod8 : (m * y₀ ^ 4) % 8 = 5 := by rw [Int.mul_emod, hm_mod8, hy_mod8]; norm_num
        omega
    · exact hx_od
  have hy₀_even : Even y₀ := by
    rcases Int.even_or_odd y₀ with hy_ev | hy_od
    · exact hy_ev
    · exfalso
      obtain ⟨b, rfl⟩ := hn_even
      have hx4 : x₀ ^ 4 % 4 = 1 := fourth_emod_four_of_odd hx₀_odd
      have hy4 : y₀ ^ 4 % 4 = 1 := fourth_emod_four_of_odd hy_od
      have hmid : 2 * (b + b) * x₀ ^ 2 * y₀ ^ 2 = 4 * (b * x₀ ^ 2 * y₀ ^ 2) := by ring
      have hm4 : (m * y₀ ^ 4) % 4 = 1 := by
        have hm_m4 : m % 4 = 1 := by omega
        rw [Int.mul_emod, hm_m4, hy4]; norm_num
      have hlhs4 : (x₀ ^ 4 + 2 * (b + b) * x₀ ^ 2 * y₀ ^ 2 + m * y₀ ^ 4) % 4 = 2 := by
        rw [hmid]
        omega
      rw [heq] at hlhs4
      rcases sq_emod_four_eq_zero_or_one z₀ with hz0 | hz1 <;> omega
  have hz₀_odd : Odd z₀ := by
    apply (Int.odd_pow' (by decide : 2 ≠ 0)).mp
    rw [← heq]
    obtain ⟨c, rfl⟩ := hy₀_even
    have hev : Even (2 * n * x₀ ^ 2 * (c + c) ^ 2 + m * (c + c) ^ 4) :=
      ⟨4 * n * x₀ ^ 2 * c ^ 2 + 8 * m * c ^ 4, by ring⟩
    rw [add_assoc]
    exact (hx₀_odd.pow (n := 4)).add_even hev
  have hgcd_yz : Int.gcd y₀ z₀ = 1 := by
    by_contra hne
    obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
    have hqz_prime : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq_prime
    have hqy : (q : ℤ) ∣ y₀ :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hq_dvd) (Int.gcd_dvd_left y₀ z₀)
    have hqz : (q : ℤ) ∣ z₀ :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hq_dvd) (Int.gcd_dvd_right y₀ z₀)
    rcases hqy with ⟨uy, huy⟩
    rcases hqz with ⟨uz, huz⟩
    have hqx4 : (q : ℤ) ∣ x₀ ^ 4 := by
      have heq' := heq
      rw [huy, huz] at heq'
      exact ⟨q * uz ^ 2 - 2 * n * x₀ ^ 2 * q * uy ^ 2 - m * q ^ 3 * uy ^ 4,
        by linear_combination heq'⟩
    have hqx : (q : ℤ) ∣ x₀ := hqz_prime.dvd_of_dvd_pow hqx4
    have hq_gcd : q ∣ Int.gcd x₀ y₀ := Int.dvd_gcd hqx ⟨uy, huy⟩
    rw [hcop] at hq_gcd
    exact hq_prime.ne_one (Nat.eq_one_of_dvd_one hq_gcd)
  exact ⟨hx₀_odd, hy₀_even, hz₀_odd, hgcd_yz⟩

/-- If $m = n^2 - p$ and $x_0^4 + 2 n x_0^2 y_0^2 + m y_0^4 = z_0^2$, then
$(x_0^2 + n y_0^2)^2 - z_0^2 = p y_0^4$ and
$(x_0^2 + n y_0^2 + z_0)(x_0^2 + n y_0^2 - z_0) = p y_0^4$. -/
theorem sq_add_mul_sq_sq_sub_sq_eq {n p m x₀ y₀ z₀ : ℤ}
    (hm_eq : m = n ^ 2 - p)
    (heq : x₀ ^ 4 + 2 * n * x₀ ^ 2 * y₀ ^ 2 + m * y₀ ^ 4 = z₀ ^ 2) :
    (x₀ ^ 2 + n * y₀ ^ 2) ^ 2 - z₀ ^ 2 = p * y₀ ^ 4 ∧
      (x₀ ^ 2 + n * y₀ ^ 2 + z₀) * (x₀ ^ 2 + n * y₀ ^ 2 - z₀) = p * y₀ ^ 4 := by
  subst hm_eq
  exact ⟨by linear_combination heq, by linear_combination heq⟩

/-- If $p$ is prime in $\mathbb{Z}$, $m = n^2 - p$, and integers $x_0, y_0, z_0$ with
$\gcd(x_0, y_0) = 1$ satisfy $x_0^4 + 2 n x_0^2 y_0^2 + m y_0^4 = z_0^2$, then
$\gcd(x_0^2 + n y_0^2, z_0) = 1$. -/
theorem gcd_sq_add_mul_sq_eq_one_of_coprime_quartic_eq_sq {n p m x₀ y₀ z₀ : ℤ}
    (hp : Prime p) (hm_eq : m = n ^ 2 - p) (hcop : Int.gcd x₀ y₀ = 1)
    (heq : x₀ ^ 4 + 2 * n * x₀ ^ 2 * y₀ ^ 2 + m * y₀ ^ 4 = z₀ ^ 2) :
    Int.gcd (x₀ ^ 2 + n * y₀ ^ 2) z₀ = 1 := by
  have hdiff : (x₀ ^ 2 + n * y₀ ^ 2) ^ 2 - z₀ ^ 2 = p * y₀ ^ 4 :=
    (sq_add_mul_sq_sq_sub_sq_eq hm_eq heq).1
  by_contra hne
  obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
  let qz : ℤ := q
  have hqz_prime : Prime qz := Nat.prime_iff_prime_int.mp hq_prime
  have hqA : qz ∣ x₀ ^ 2 + n * y₀ ^ 2 :=
    dvd_trans (Int.natCast_dvd_natCast.mpr hq_dvd) (Int.gcd_dvd_left _ _)
  have hqz : qz ∣ z₀ :=
    dvd_trans (Int.natCast_dvd_natCast.mpr hq_dvd) (Int.gcd_dvd_right _ _)
  have hq2_lhs : qz ^ 2 ∣ p * y₀ ^ 4 := by
    rw [← hdiff]
    exact dvd_sub (pow_dvd_pow_of_dvd hqA 2) (pow_dvd_pow_of_dvd hqz 2)
  have hq_lhs : qz ∣ p * y₀ ^ 4 := dvd_trans ⟨qz, sq qz⟩ hq2_lhs
  have hqy : qz ∣ y₀ := by
    rcases hqz_prime.dvd_or_dvd hq_lhs with ⟨u, hpu⟩ | hqy4
    · have hu_unit : IsUnit u := by
        rcases hp.irreducible.isUnit_or_isUnit hpu with hqu | hu
        · exact False.elim (hqz_prime.not_isUnit hqu)
        · exact hu
      have hq_uy4 : qz ∣ u * y₀ ^ 4 := by
        apply (mul_dvd_mul_iff_left hqz_prime.ne_zero).mp
        simpa [sq, hpu, mul_assoc] using hq2_lhs
      rcases hqz_prime.dvd_or_dvd hq_uy4 with hqu | hqy4
      · exact False.elim (hqz_prime.not_isUnit (isUnit_of_dvd_unit hqu hu_unit))
      · exact hqz_prime.dvd_of_dvd_pow hqy4
    · exact hqz_prime.dvd_of_dvd_pow hqy4
  have hqx2 : qz ∣ x₀ ^ 2 := by
    have hq_ny2 : qz ∣ n * y₀ ^ 2 := dvd_mul_of_dvd_right (dvd_pow hqy (by decide : 2 ≠ 0)) n
    simpa using dvd_sub hqA hq_ny2
  have hqx : qz ∣ x₀ := hqz_prime.dvd_of_dvd_pow hqx2
  have hq_gcd : q ∣ Int.gcd x₀ y₀ := Int.dvd_gcd hqx hqy
  rw [hcop] at hq_gcd
  exact hq_prime.ne_one (Nat.eq_one_of_dvd_one hq_gcd)

/-- If $n > 0$, $p > 0$ is an odd prime in $\mathbb{Z}$ with
$(n \equiv 0 \pmod{4} \wedge p \equiv 3 \pmod{8})$ or
$(n \equiv 2 \pmod{4} \wedge p \equiv 7 \pmod{8})$, $m = n^2 - p$, and integers $x_0, y_0, z_0$
with $y_0 > 0$ and $\gcd(x_0, y_0) = 1$ satisfy $x_0^4 + 2 n x_0^2 y_0^2 + m y_0^4 = z_0^2$, then
there exist positive integers $\delta_1, \delta_2, y_1, y_2$ such that $\delta_1$ is even,
$\delta_2$ is odd, $\gcd(\delta_1, \delta_2) = 1$, $\gcd(y_1, y_2) = 1$, $y_2$ is odd,
$y_0 = 2 y_1 y_2$, $x_0^2 + n y_0^2 = \delta_1 + \delta_2$, and either
$(\delta_1, \delta_2) = (4 p y_1^4, y_2^4)$ or $(\delta_1, \delta_2) = (4 y_1^4, p y_2^4)$. -/
theorem exists_fourth_power_split_of_coprime_quartic_eq_sq {n p m x₀ y₀ z₀ : ℤ}
    (hn : 0 < n) (hp_pos : 0 < p) (hp : Prime p) (hp_odd : Odd p)
    (hcong : (n ≡ 0 [ZMOD 4] ∧ p ≡ 3 [ZMOD 8]) ∨ (n ≡ 2 [ZMOD 4] ∧ p ≡ 7 [ZMOD 8]))
    (hm_eq : m = n ^ 2 - p)
    (hy₀ : 0 < y₀) (hcop : Int.gcd x₀ y₀ = 1)
    (heq : x₀ ^ 4 + 2 * n * x₀ ^ 2 * y₀ ^ 2 + m * y₀ ^ 4 = z₀ ^ 2) :
    ∃ δ₁ δ₂ y₁ y₂ : ℤ,
      0 < δ₁ ∧ 0 < δ₂ ∧ 0 < y₁ ∧ 0 < y₂ ∧
      Even δ₁ ∧ Odd δ₂ ∧ Int.gcd δ₁ δ₂ = 1 ∧
      Int.gcd y₁ y₂ = 1 ∧ Odd y₂ ∧ y₀ = 2 * y₁ * y₂ ∧
      x₀ ^ 2 + n * y₀ ^ 2 = δ₁ + δ₂ ∧
      ((δ₁ = 4 * p * y₁ ^ 4 ∧ δ₂ = y₂ ^ 4) ∨ (δ₁ = 4 * y₁ ^ 4 ∧ δ₂ = p * y₂ ^ 4)) := by
  obtain ⟨hx₀_odd, hy₀_even, hz₀_odd, -⟩ :=
    odd_and_even_and_gcd_eq_one_of_coprime_quartic_eq_sq hp_odd hcong hm_eq hcop heq
  have hcop_Az : Int.gcd (x₀ ^ 2 + n * y₀ ^ 2) z₀ = 1 :=
    gcd_sq_add_mul_sq_eq_one_of_coprime_quartic_eq_sq hp hm_eq hcop heq
  have hfac : (x₀ ^ 2 + n * y₀ ^ 2 + z₀) * (x₀ ^ 2 + n * y₀ ^ 2 - z₀) = p * y₀ ^ 4 :=
    (sq_add_mul_sq_sq_sub_sq_eq hm_eq heq).2
  let A : ℤ := x₀ ^ 2 + n * y₀ ^ 2
  have hA_pos : 0 < A := add_pos_of_nonneg_of_pos (sq_nonneg x₀) (mul_pos hn (pow_pos hy₀ 2))
  have hA_odd : Odd A := by
    obtain ⟨c, rfl⟩ := hy₀_even
    exact hx₀_odd.pow.add_even ⟨2 * n * c ^ 2, by ring⟩
  obtain ⟨u₁, hu₁_eq⟩ : Even (A + z₀) := hA_odd.add_odd hz₀_odd
  obtain ⟨u₂, hu₂_eq⟩ : Even (A - z₀) := hA_odd.sub_odd hz₀_odd
  have h2u₁ : A + z₀ = 2 * u₁ := by linarith
  have h2u₂ : A - z₀ = 2 * u₂ := by linarith
  have hu_sum : u₁ + u₂ = A := by linarith
  have hu_diff : u₁ - u₂ = z₀ := by linarith
  have hu_prod : 4 * (u₁ * u₂) = p * y₀ ^ 4 := by
    calc
      4 * (u₁ * u₂) = 2 * u₁ * (2 * u₂) := by ring
      _ = (A + z₀) * (A - z₀) := by rw [← h2u₁, ← h2u₂]
      _ = p * y₀ ^ 4 := hfac
  have hu_prod_pos : 0 < u₁ * u₂ := by
    have h4pos : 0 < 4 * (u₁ * u₂) := by
      rw [hu_prod]
      exact mul_pos hp_pos (pow_pos hy₀ 4)
    linarith
  have hu₁_pos : 0 < u₁ := by
    by_contra hle
    push Not at hle
    have hu₂_pos : 0 < u₂ := by linarith
    nlinarith
  have hu₂_pos : 0 < u₂ := pos_of_mul_pos_right hu_prod_pos hu₁_pos.le
  have hu_cop : Int.gcd u₁ u₂ = 1 := by
    apply Nat.eq_one_of_dvd_one
    rw [← hcop_Az]
    refine Int.dvd_gcd ?_ ?_
    · change (u₁.gcd u₂ : ℤ) ∣ A
      rw [← hu_sum]
      exact dvd_add (Int.gcd_dvd_left u₁ u₂) (Int.gcd_dvd_right u₁ u₂)
    · rw [← hu_diff]
      exact dvd_sub (Int.gcd_dvd_left u₁ u₂) (Int.gcd_dvd_right u₁ u₂)
  have hu_add_odd : Odd (u₁ + u₂) := hu_sum.symm ▸ hA_odd
  have hδ_ex : ∃ δ₁ δ₂ : ℤ,
      0 < δ₁ ∧ 0 < δ₂ ∧ Even δ₁ ∧ Odd δ₂ ∧ Int.gcd δ₁ δ₂ = 1 ∧
      A = δ₁ + δ₂ ∧ 4 * (δ₁ * δ₂) = p * y₀ ^ 4 := by
    rcases Int.even_or_odd u₁ with hu₁_ev | hu₁_od
    · have hu₂_od : Odd u₂ := (Int.odd_add'.mp hu_add_odd).mpr hu₁_ev
      exact ⟨u₁, u₂, hu₁_pos, hu₂_pos, hu₁_ev, hu₂_od, hu_cop, hu_sum.symm, hu_prod⟩
    · have hu₂_ev : Even u₂ := (Int.odd_add.mp hu_add_odd).mp hu₁_od
      refine ⟨u₂, u₁, hu₂_pos, hu₁_pos, hu₂_ev, hu₁_od, ?_, by linarith, ?_⟩
      · rwa [Int.gcd_comm]
      · rw [mul_comm u₂ u₁]
        exact hu_prod
  obtain ⟨δ₁, δ₂, hδ₁_pos, hδ₂_pos, hδ₁_ev, hδ₂_od, hδ_cop, hA_δ, hδ_prod⟩ := hδ_ex
  obtain ⟨w, hw_eq⟩ := hy₀_even
  have hy₀_2w : y₀ = 2 * w := by linarith
  have hw_pos : 0 < w := by linarith
  have hδ_mul_4pw4 : δ₁ * δ₂ = 4 * p * w ^ 4 := by
    have h16 : 4 * (δ₁ * δ₂) = 4 * (4 * p * w ^ 4) := by
      rw [hδ_prod, hy₀_2w]
      ring
    linarith
  have h4_dvd_δ₁ : (4 : ℤ) ∣ δ₁ := by
    have hcop4 : IsCoprime (4 : ℤ) δ₂ := by
      have hcop2 : IsCoprime (2 : ℤ) δ₂ := Int.isCoprime_two_left.mpr hδ₂_od
      simpa using hcop2.mul_left hcop2
    exact hcop4.dvd_of_dvd_mul_right ⟨p * w ^ 4, by linear_combination hδ_mul_4pw4⟩
  obtain ⟨δ₁', hδ₁'⟩ := h4_dvd_δ₁
  have hδ₁'_pos : 0 < δ₁' := by linarith
  have hδ₁'_mul : δ₁' * δ₂ = p * w ^ 4 := by
    have h4 : 4 * (δ₁' * δ₂) = 4 * (p * w ^ 4) := by linear_combination hδ_mul_4pw4 - δ₂ * hδ₁'
    linarith
  have hδ₁'_cop : Int.gcd δ₁' δ₂ = 1 := by
    have hcop_nat : Nat.Coprime δ₁.natAbs δ₂.natAbs := hδ_cop
    exact hcop_nat.coprime_dvd_left (Int.natAbs_dvd_natAbs.mpr ⟨4, by linarith⟩)
  have hp_dvd_prod : p ∣ δ₁' * δ₂ := ⟨w ^ 4, hδ₁'_mul⟩
  rcases hp.dvd_or_dvd hp_dvd_prod with ⟨a, ha⟩ | ⟨b, hb⟩
  · have ha_pos : 0 < a := pos_of_mul_pos_right (ha ▸ hδ₁'_pos) hp_pos.le
    have ha_mul : a * δ₂ = w ^ 4 := by
      apply mul_left_cancel₀ hp_pos.ne'
      linear_combination hδ₁'_mul - δ₂ * ha
    have ha_cop : Int.gcd a δ₂ = 1 := by
      have hcop_nat : Nat.Coprime δ₁'.natAbs δ₂.natAbs := hδ₁'_cop
      exact hcop_nat.coprime_dvd_left (Int.natAbs_dvd_natAbs.mpr ⟨p, by linarith⟩)
    obtain ⟨y₁, y₂, hy₁_pos, hy₂_pos, hy_cop, rfl, rfl, rfl⟩ :=
      exists_pos_fourth_of_mul_eq_fourth_of_gcd_eq_one ha_pos hδ₂_pos hw_pos ha_cop ha_mul
    have hy₂_od : Odd y₂ := (Int.odd_pow' (by decide)).mp hδ₂_od
    refine ⟨δ₁, y₂ ^ 4, y₁, y₂, hδ₁_pos, hδ₂_pos, hy₁_pos, hy₂_pos, hδ₁_ev, hδ₂_od, hδ_cop,
      hy_cop, hy₂_od, by linarith [hy₀_2w], hA_δ,
      Or.inl ⟨by linear_combination hδ₁' + 4 * ha, rfl⟩⟩
  · have hb_pos : 0 < b := pos_of_mul_pos_right (hb ▸ hδ₂_pos) hp_pos.le
    have hb_mul : δ₁' * b = w ^ 4 := by
      apply mul_left_cancel₀ hp_pos.ne'
      linear_combination hδ₁'_mul - δ₁' * hb
    have hb_cop : Int.gcd δ₁' b = 1 := by
      have hcop_nat : Nat.Coprime δ₁'.natAbs δ₂.natAbs := hδ₁'_cop
      exact hcop_nat.coprime_dvd_right (Int.natAbs_dvd_natAbs.mpr ⟨p, by linarith⟩)
    obtain ⟨y₁, y₂, hy₁_pos, hy₂_pos, hy_cop, rfl, rfl, rfl⟩ :=
      exists_pos_fourth_of_mul_eq_fourth_of_gcd_eq_one hδ₁'_pos hb_pos hw_pos hb_cop hb_mul
    have hy₂_od : Odd y₂ :=
      (Int.odd_pow' (by decide : 4 ≠ 0)).mp (Int.Odd.of_mul_right (hb ▸ hδ₂_od))
    refine ⟨δ₁, δ₂, y₁, y₂, hδ₁_pos, hδ₂_pos, hy₁_pos, hy₂_pos, hδ₁_ev, hδ₂_od, hδ_cop,
      hy_cop, hy₂_od, by linarith [hy₀_2w], hA_δ, Or.inr ⟨hδ₁', hb⟩⟩

/-- If $x_0$ is odd, $y_0$ is even, $y_2$ is odd, and $p \equiv 3 \pmod{4}$, then
$x_0^2 + n y_0^2 \neq 4 y_1^4 + p y_2^4$. -/
theorem not_sq_add_mul_sq_eq_four_mul_fourth_add_mul_fourth {n p x₀ y₀ y₁ y₂ : ℤ}
    (hx₀ : Odd x₀) (hy₀ : Even y₀) (hy₂ : Odd y₂) (hp_mod : p ≡ 3 [ZMOD 4]) :
    x₀ ^ 2 + n * y₀ ^ 2 ≠ 4 * y₁ ^ 4 + p * y₂ ^ 4 := by
  intro heq
  obtain ⟨c, rfl⟩ := hy₀
  have hx_m4 : x₀ ^ 2 % 4 = 1 := sq_emod_four_of_odd hx₀
  have hy₂_m4 : y₂ ^ 4 % 4 = 1 := fourth_emod_four_of_odd hy₂
  rw [Int.ModEq] at hp_mod
  have hlhs : (x₀ ^ 2 + n * (c + c) ^ 2) % 4 = 1 := by
    have hny : n * (c + c) ^ 2 = 4 * (n * c ^ 2) := by ring
    rw [hny]
    omega
  have hrhs : (4 * y₁ ^ 4 + p * y₂ ^ 4) % 4 = 3 := by
    have hpy : (p * y₂ ^ 4) % 4 = 3 := by
      rw [Int.mul_emod, hp_mod, hy₂_m4]
      norm_num
    omega
  rw [heq] at hlhs
  omega

/-- If $n$ is even, $\rho_1 \equiv 1 \pmod{4}$, $\rho_2 \equiv 1 \pmod{4}$, and
$\gcd(k_1, \lambda_1) = 1$, then
$y_2^2 \neq -\rho_1 k_1^4 + 2 n k_1^2 \lambda_1^2 - \rho_2 \lambda_1^4$. -/
theorem not_sq_eq_neg_fourth_add_two_mul_sub_fourth_of_coprime {n ρ₁ ρ₂ k₁ lam₁ y₂ : ℤ}
    (hn : Even n) (hρ₁ : ρ₁ ≡ 1 [ZMOD 4]) (hρ₂ : ρ₂ ≡ 1 [ZMOD 4])
    (hcop : Int.gcd k₁ lam₁ = 1) :
    y₂ ^ 2 ≠ -ρ₁ * k₁ ^ 4 + 2 * n * k₁ ^ 2 * lam₁ ^ 2 - ρ₂ * lam₁ ^ 4 := by
  intro heq
  obtain ⟨b, rfl⟩ := hn
  rw [Int.ModEq] at hρ₁ hρ₂
  have hk_or_lam :
      (k₁ ^ 4 % 4 = 1 ∧ lam₁ ^ 4 % 4 = 1) ∨
      (k₁ ^ 4 % 4 = 1 ∧ lam₁ ^ 4 % 4 = 0) ∨
      (k₁ ^ 4 % 4 = 0 ∧ lam₁ ^ 4 % 4 = 1) := by
    rcases Int.even_or_odd k₁ with hk_ev | hk_od
    · rcases Int.even_or_odd lam₁ with hlam_ev | hlam_od
      · exact False.elim (not_even_and_even_of_gcd_eq_one hcop hk_ev hlam_ev)
      · exact Or.inr (Or.inr ⟨fourth_emod_four_of_even hk_ev, fourth_emod_four_of_odd hlam_od⟩)
    · rcases Int.even_or_odd lam₁ with hlam_ev | hlam_od
      · exact Or.inr (Or.inl ⟨fourth_emod_four_of_odd hk_od, fourth_emod_four_of_even hlam_ev⟩)
      · exact Or.inl ⟨fourth_emod_four_of_odd hk_od, fourth_emod_four_of_odd hlam_od⟩
  let s₁ : ℤ := ρ₁ * k₁ ^ 4
  let s₂ : ℤ := ρ₂ * lam₁ ^ 4
  have hrhs_eq : -ρ₁ * k₁ ^ 4 + 2 * (b + b) * k₁ ^ 2 * lam₁ ^ 2 - ρ₂ * lam₁ ^ 4 =
      4 * (b * k₁ ^ 2 * lam₁ ^ 2) - s₁ - s₂ := by
    simp only [s₁, s₂]
    ring
  have hrhs_bad : (4 * (b * k₁ ^ 2 * lam₁ ^ 2) - s₁ - s₂) % 4 = 2 ∨
      (4 * (b * k₁ ^ 2 * lam₁ ^ 2) - s₁ - s₂) % 4 = 3 := by
    rcases hk_or_lam with ⟨hk4, hlam4⟩ | ⟨hk4, hlam4⟩ | ⟨hk4, hlam4⟩
    · left
      have t1 : s₁ % 4 = 1 := by simp only [s₁]; rw [Int.mul_emod, hρ₁, hk4]; norm_num
      have t2 : s₂ % 4 = 1 := by simp only [s₂]; rw [Int.mul_emod, hρ₂, hlam4]; norm_num
      omega
    · right
      have t1 : s₁ % 4 = 1 := by simp only [s₁]; rw [Int.mul_emod, hρ₁, hk4]; norm_num
      have t2 : s₂ % 4 = 0 := by simp only [s₂]; rw [Int.mul_emod, hlam4]; norm_num
      omega
    · right
      have t1 : s₁ % 4 = 0 := by simp only [s₁]; rw [Int.mul_emod, hk4]; norm_num
      have t2 : s₂ % 4 = 1 := by simp only [s₂]; rw [Int.mul_emod, hρ₂, hlam4]; norm_num
      omega
  rw [← hrhs_eq, ← heq] at hrhs_bad
  rcases sq_emod_four_eq_zero_or_one y₂ with hy0 | hy1 <;> omega

/-- If $n$ is even, $p$ is odd with $p \equiv 3 \pmod{4}$, $n^2 - p > 0$, $m = n^2 - p$ is prime
in $\mathbb{Z}$, and positive integers $x_0, y_1, y_2$ with $\gcd(x_0, y_0) = 1$ and
$y_0 = 2 y_1 y_2$ satisfy $x_0^2 + n y_0^2 = 4 p y_1^4 + y_2^4$, then there exist positive
integers $x', y', z'$ satisfying $x' y' < x_0 y_0$ and
$x'^4 + 2 n x'^2 y'^2 + m y'^4 = z'^2$. -/
theorem exists_lt_pos_quartic_eq_sq_of_pos_sub_prime {n p m x₀ y₀ y₁ y₂ : ℤ}
    (hn_even : Even n) (hp_odd : Odd p) (hp_mod : p ≡ 3 [ZMOD 4])
    (hdiff_pos : 0 < n ^ 2 - p) (hm_eq : m = n ^ 2 - p) (hm_prime : Prime m)
    (hx₀ : 0 < x₀) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (hcop : Int.gcd x₀ y₀ = 1) (hy₀_eq : y₀ = 2 * y₁ * y₂)
    (heq8 : x₀ ^ 2 + n * y₀ ^ 2 = 4 * p * y₁ ^ 4 + y₂ ^ 4) :
    ∃ x' y' z' : ℤ,
      0 < x' ∧ 0 < y' ∧ 0 < z' ∧
      x' * y' < x₀ * y₀ ∧
      x' ^ 4 + 2 * n * x' ^ 2 * y' ^ 2 + m * y' ^ 4 = z' ^ 2 := by
  have hm_pos : 0 < m := hm_eq ▸ hdiff_pos
  have heq10 : x₀ ^ 2 + m * (2 * y₁ ^ 2) ^ 2 = (y₂ ^ 2 - 2 * n * y₁ ^ 2) ^ 2 := by
    subst hm_eq
    have hy₀_sq : y₀ ^ 2 = 4 * y₁ ^ 2 * y₂ ^ 2 := by rw [hy₀_eq]; ring
    linear_combination heq8 - n * hy₀_sq
  let z' : ℤ := |y₂ ^ 2 - 2 * n * y₁ ^ 2|
  have hz'_sq : x₀ ^ 2 + m * (2 * y₁ ^ 2) ^ 2 = z' ^ 2 := by
    rw [sq_abs]
    exact heq10
  have hz'_pos : 0 < z' := by
    have hsq_pos : 0 < z' ^ 2 := by
      rw [← hz'_sq]
      positivity
    exact abs_pos.mpr (pow_ne_zero_iff (by decide : 2 ≠ 0) |>.mp hsq_pos.ne' |>
      abs_ne_zero.mp)
  have h2y₁_pos : 0 < 2 * y₁ ^ 2 := by positivity
  have hcop_aux : Int.gcd x₀ (2 * y₁ ^ 2) = 1 := by
    have hcop_nat : Nat.Coprime x₀.natAbs y₀.natAbs := hcop
    have h2_dvd : (2 : ℤ) ∣ y₀ := ⟨y₁ * y₂, by rw [hy₀_eq]; ring⟩
    have hy₁_dvd : y₁ ∣ y₀ := ⟨2 * y₂, by rw [hy₀_eq]; ring⟩
    have hcop2 : Nat.Coprime x₀.natAbs 2 :=
      hcop_nat.coprime_dvd_right (Int.natAbs_dvd_natAbs.mpr h2_dvd)
    have hcopy₁ : Nat.Coprime x₀.natAbs y₁.natAbs :=
      hcop_nat.coprime_dvd_right (Int.natAbs_dvd_natAbs.mpr hy₁_dvd)
    have hmul_abs : (2 * y₁ ^ 2).natAbs = 2 * y₁.natAbs ^ 2 := by
      simp [Int.natAbs_mul, Int.natAbs_pow]
    change Nat.Coprime x₀.natAbs (2 * y₁ ^ 2).natAbs
    rw [hmul_abs]
    exact hcop2.mul_right (hcopy₁.pow_right 2)
  obtain ⟨d, k, lam, ρ₁, ρ₂, -, hk_pos, hlam_pos, hρ₁_pos, hρ₂_pos, hklam_cop, hρ_mul, hd12,
      -, -, hy_param, hz_param⟩ :=
    exists_coprime_aux_two_mul_of_sq_add_mul_sq_eq_sq hm_pos hx₀ h2y₁_pos hz'_pos hz'_sq hcop_aux
  have hm_odd : Odd m := by
    rw [hm_eq]
    exact (hn_even.pow_of_ne_zero (by decide)).sub_odd hp_odd
  have hd_eq : d = 2 :=
    eq_two_of_odd_mul_aux_two_mul hm_odd hρ_mul hklam_cop hd12 hy_param (Or.inl hz_param)
  subst hd_eq
  have hklam_sq : k * lam = y₁ ^ 2 := by linarith [hy_param]
  have hz'_eq : z' = ρ₁ * k ^ 2 + ρ₂ * lam ^ 2 := by linarith [hz_param]
  obtain ⟨k₁, lam₁, hk₁_pos, hlam₁_pos, hk₁_cop, rfl, rfl, hy₁_eq⟩ :=
    exists_pos_sq_of_mul_eq_sq_of_gcd_eq_one hk_pos hlam_pos hy₁ hklam_cop hklam_sq
  have hsign : y₂ ^ 2 - 2 * n * y₁ ^ 2 = ρ₁ * (k₁ ^ 2) ^ 2 + ρ₂ * (lam₁ ^ 2) ^ 2 ∨
      y₂ ^ 2 - 2 * n * y₁ ^ 2 = -(ρ₁ * (k₁ ^ 2) ^ 2 + ρ₂ * (lam₁ ^ 2) ^ 2) :=
    abs_eq (by positivity) |>.mp hz'_eq
  have hρ_cases :=
    eq_one_and_eq_or_eq_and_eq_one_of_mul_eq_prime hρ₁_pos hρ₂_pos hm_prime hρ_mul
  have hlt : k₁ * lam₁ < x₀ * y₀ := descent_prod_lt hx₀ hy₁ hy₂ hy₀_eq hy₁_eq
  rcases hsign with hplus | hminus
  · rcases hρ_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨k₁, lam₁, y₂, hk₁_pos, hlam₁_pos, hy₂, hlt, ?_⟩
      rw [hy₁_eq] at hplus
      linear_combination -hplus
    · refine ⟨lam₁, k₁, y₂, hlam₁_pos, hk₁_pos, hy₂, by rwa [mul_comm], ?_⟩
      rw [hy₁_eq] at hplus
      linear_combination -hplus
  · exfalso
    have heq10e : y₂ ^ 2 = -ρ₁ * k₁ ^ 4 + 2 * n * k₁ ^ 2 * lam₁ ^ 2 - ρ₂ * lam₁ ^ 4 := by
      rw [hy₁_eq] at hminus
      linear_combination hminus
    have hm_mod4 : m ≡ 1 [ZMOD 4] := by
      obtain ⟨b, rfl⟩ := hn_even
      rw [Int.ModEq] at hp_mod ⊢
      have hb2 : (b + b) ^ 2 = 4 * b ^ 2 := by ring
      rw [hm_eq, hb2]
      omega
    have hρ_mod4 : ρ₁ ≡ 1 [ZMOD 4] ∧ ρ₂ ≡ 1 [ZMOD 4] := by
      rcases hρ_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, hm_mod4⟩
      · exact ⟨hm_mod4, rfl⟩
    exact not_sq_eq_neg_fourth_add_two_mul_sub_fourth_of_coprime
      hn_even hρ_mod4.1 hρ_mod4.2 hk₁_cop heq10e

/-- If $n$ is even, $p$ is odd with $p \equiv 3 \pmod{4}$, $N > 0$ is prime in $\mathbb{Z}$ with
$N = -m$ and $N = -(n^2 - p)$, and positive integers $x_0, y_1, y_2$ with $\gcd(y_1, y_2) = 1$,
$y_2$ odd, and $y_0 = 2 y_1 y_2$ satisfy $x_0^2 + n y_0^2 = 4 p y_1^4 + y_2^4$, then there exist
positive integers $x', y', z'$ satisfying $x' y' < x_0 y_0$ and
$x'^4 + 2 n x'^2 y'^2 + m y'^4 = z'^2$. -/
theorem exists_lt_pos_quartic_eq_sq_of_neg_sub_prime {n p m N x₀ y₀ y₁ y₂ : ℤ}
    (hn_even : Even n) (hp_odd : Odd p) (hp_mod : p ≡ 3 [ZMOD 4])
    (hN_pos : 0 < N) (hN_neg_m : N = -m) (hN_neg_diff : N = -(n ^ 2 - p)) (hN_prime : Prime N)
    (hx₀ : 0 < x₀) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (hy₁₂_cop : Int.gcd y₁ y₂ = 1) (hy₂_odd : Odd y₂) (hy₀_eq : y₀ = 2 * y₁ * y₂)
    (heq8 : x₀ ^ 2 + n * y₀ ^ 2 = 4 * p * y₁ ^ 4 + y₂ ^ 4) :
    ∃ x' y' z' : ℤ,
      0 < x' ∧ 0 < y' ∧ 0 < z' ∧
      x' * y' < x₀ * y₀ ∧
      x' ^ 4 + 2 * n * x' ^ 2 * y' ^ 2 + m * y' ^ 4 = z' ^ 2 := by
  let u : ℤ := y₂ ^ 2 - 2 * n * y₁ ^ 2
  let u' : ℤ := |u|
  have hu_odd : Odd u := hy₂_odd.pow.sub_even ⟨n * y₁ ^ 2, by ring⟩
  have hu'_pos : 0 < u' := abs_pos.mpr fun hu0 ↦ Int.not_odd_zero (hu0 ▸ hu_odd)
  have h2y₁_pos : 0 < 2 * y₁ ^ 2 := by positivity
  have heq11 : u' ^ 2 + N * (2 * y₁ ^ 2) ^ 2 = x₀ ^ 2 := by
    rw [sq_abs]
    have hy₀_sq : y₀ ^ 2 = 4 * y₁ ^ 2 * y₂ ^ 2 := by rw [hy₀_eq]; ring
    linear_combination -heq8 + n * hy₀_sq + 4 * y₁ ^ 4 * hN_neg_diff
  have hcop_aux : Int.gcd u' (2 * y₁ ^ 2) = 1 := by
    have hcop_u : Int.gcd u (2 * y₁ ^ 2) = 1 := by
      by_contra hne
      obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
      let qz : ℤ := q
      have hqz_prime : Prime qz := Nat.prime_iff_prime_int.mp hq_prime
      have hqu : qz ∣ u := dvd_trans (Int.natCast_dvd_natCast.mpr hq_dvd) (Int.gcd_dvd_left _ _)
      have hq2y : qz ∣ 2 * y₁ ^ 2 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr hq_dvd) (Int.gcd_dvd_right _ _)
      have hqy₁ : qz ∣ y₁ := by
        rcases hqz_prime.dvd_or_dvd hq2y with hq2 | hqy₁2
        · have hq2_nat : q ∣ 2 := Int.natCast_dvd_natCast.mp hq2
          have hq_eq_2 : q = 2 :=
            ((Nat.Prime.dvd_iff_eq Nat.prime_two hq_prime.ne_one).mp hq2_nat).symm
          have h2u : (2 : ℤ) ∣ u := by simpa [qz, hq_eq_2] using hqu
          exact False.elim ((Int.not_odd_iff_even.mpr (even_iff_two_dvd.mpr h2u)) hu_odd)
        · exact hqz_prime.dvd_of_dvd_pow hqy₁2
      have hqy₂2 : qz ∣ y₂ ^ 2 := by
        have hq_term : qz ∣ 2 * n * y₁ ^ 2 :=
          dvd_mul_of_dvd_right (dvd_pow hqy₁ (by decide : 2 ≠ 0)) (2 * n)
        simpa [u] using dvd_add hqu hq_term
      have hqy₂ : qz ∣ y₂ := hqz_prime.dvd_of_dvd_pow hqy₂2
      have hq_gcd : q ∣ Int.gcd y₁ y₂ := Int.dvd_gcd hqy₁ hqy₂
      rw [hy₁₂_cop] at hq_gcd
      exact hq_prime.ne_one (Nat.eq_one_of_dvd_one hq_gcd)
    simpa [Int.gcd, u', Int.natAbs_abs] using hcop_u
  obtain ⟨d, k', lam', ρ₁', ρ₂', -, hk'_pos, hlam'_pos, hρ₁'_pos, hρ₂'_pos, hk'lam'_cop,
      hρ'_mul, hd12, -, hu'_param, hy_param, -⟩ :=
    exists_coprime_aux_two_mul_of_sq_add_mul_sq_eq_sq hN_pos hu'_pos h2y₁_pos hx₀ heq11 hcop_aux
  have h12a : ∃ k lam ρ₁ ρ₂ : ℤ,
      0 < k ∧ 0 < lam ∧ 0 < ρ₁ ∧ 0 < ρ₂ ∧
      Int.gcd k lam = 1 ∧ ρ₁ * ρ₂ = N ∧
      2 * u = d * (ρ₁ * k ^ 2 - ρ₂ * lam ^ 2) ∧
      2 * y₁ ^ 2 = d * k * lam := by
    rcases le_or_gt 0 u with hu_nonneg | hu_neg
    · have hu'_eq : u' = u := abs_of_nonneg hu_nonneg
      exact ⟨k', lam', ρ₁', ρ₂', hk'_pos, hlam'_pos, hρ₁'_pos, hρ₂'_pos, hk'lam'_cop, hρ'_mul,
        hu'_eq ▸ hu'_param, hy_param⟩
    · have hu'_eq : u' = -u := abs_of_neg hu_neg
      refine ⟨lam', k', ρ₂', ρ₁', hlam'_pos, hk'_pos, hρ₂'_pos, hρ₁'_pos, ?_,
        mul_comm ρ₂' ρ₁' ▸ hρ'_mul, ?_, by linear_combination hy_param⟩
      · rwa [Int.gcd_comm]
      · rw [hu'_eq] at hu'_param
        linear_combination -hu'_param
  obtain ⟨k, lam, ρ₁, ρ₂, hk_pos, hlam_pos, hρ₁_pos, hρ₂_pos, hklam_cop, hρ_mul, hu_param,
      hy_param2⟩ := h12a
  have hN_odd : Odd N := by
    have hN_eq : N = p - n ^ 2 := by linarith [hN_neg_diff]
    rw [hN_eq]
    exact hp_odd.sub_even (hn_even.pow_of_ne_zero (by decide))
  have hd_eq : d = 2 :=
    eq_two_of_odd_mul_aux_two_mul hN_odd hρ_mul hklam_cop hd12 hy_param2 (Or.inr hu_param)
  subst hd_eq
  have hklam_sq : k * lam = y₁ ^ 2 := by linarith [hy_param2]
  have hu_eq : u = ρ₁ * k ^ 2 - ρ₂ * lam ^ 2 := by linarith [hu_param]
  obtain ⟨k₁, lam₁, hk₁_pos, hlam₁_pos, hk₁_cop, rfl, rfl, hy₁_eq⟩ :=
    exists_pos_sq_of_mul_eq_sq_of_gcd_eq_one hk_pos hlam_pos hy₁ hklam_cop hklam_sq
  have heq12c : y₂ ^ 2 = ρ₁ * k₁ ^ 4 + 2 * n * k₁ ^ 2 * lam₁ ^ 2 - ρ₂ * lam₁ ^ 4 := by
    have hu_def : u = y₂ ^ 2 - 2 * n * (k₁ * lam₁) ^ 2 := by simp [u, hy₁_eq]
    linear_combination hu_eq - hu_def
  rcases eq_one_and_eq_or_eq_and_eq_one_of_mul_eq_prime hρ₁_pos hρ₂_pos hN_prime hρ_mul with
      ⟨hρ₁_eq, hρ₂_eq⟩ | ⟨hρ₁_eq, hρ₂_eq⟩
  · rw [hρ₁_eq, hρ₂_eq] at heq12c
    refine ⟨k₁, lam₁, y₂, hk₁_pos, hlam₁_pos, hy₂,
      descent_prod_lt hx₀ hy₁ hy₂ hy₀_eq hy₁_eq, ?_⟩
    linear_combination -heq12c + lam₁ ^ 4 * hN_neg_m
  · exfalso
    rw [hρ₁_eq, hρ₂_eq] at heq12c
    have heq12d : y₂ ^ 2 = -(-N) * k₁ ^ 4 + 2 * n * k₁ ^ 2 * lam₁ ^ 2 - 1 * lam₁ ^ 4 := by
      linear_combination heq12c
    have hnegN_mod4 : -N ≡ 1 [ZMOD 4] := by
      obtain ⟨b, rfl⟩ := hn_even
      rw [Int.ModEq] at hp_mod ⊢
      have hnegN_eq : -N = 4 * b ^ 2 - p := by linear_combination -hN_neg_diff
      rw [hnegN_eq]
      omega
    exact not_sq_eq_neg_fourth_add_two_mul_sub_fourth_of_coprime
      hn_even hnegN_mod4 rfl hk₁_cop heq12d

/-- Suppose $n > 0$ and $p > 0$ is an odd prime in $\mathbb{Z}$ satisfying either
$(n \equiv 0 \pmod{4} \wedge p \equiv 3 \pmod{8})$ or
$(n \equiv 2 \pmod{4} \wedge p \equiv 7 \pmod{8})$, and assume either $n^2 - p > 0$ with
$m = n^2 - p$ prime in $\mathbb{Z}$, or $n^2 - p < 0$ with $N = -m = -(n^2 - p) > 0$ prime in
$\mathbb{Z}$. Then the Diophantine equation $x^4 + 2 n x^2 y^2 + m y^4 = z^2$ has no solution
$(x, y, z) \in (\mathbb{Z}^+)^3$. -/
theorem not_exists_pos_quartic_eq_sq {n p m : ℤ}
    (hn : 0 < n) (hp_pos : 0 < p) (hp : Prime p) (hp_odd : Odd p)
    (hcong : (n ≡ 0 [ZMOD 4] ∧ p ≡ 3 [ZMOD 8]) ∨ (n ≡ 2 [ZMOD 4] ∧ p ≡ 7 [ZMOD 8]))
    (hm : (0 < n ^ 2 - p ∧ m = n ^ 2 - p ∧ Prime m) ∨
      (n ^ 2 - p < 0 ∧ ∃ N : ℤ, 0 < N ∧ N = -m ∧ N = -(n ^ 2 - p) ∧ Prime N)) :
    ¬ ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      x ^ 4 + 2 * n * x ^ 2 * y ^ 2 + m * y ^ 4 = z ^ 2 := by
  rintro ⟨X, Y, Z, hX, hY, hZ, hXYZ⟩
  classical
  have hex : ∃ k : ℕ, ∃ x y z : ℤ,
      0 < x ∧ 0 < y ∧ 0 < z ∧ (x * y).natAbs = k ∧
      x ^ 4 + 2 * n * x ^ 2 * y ^ 2 + m * y ^ 4 = z ^ 2 :=
    ⟨(X * Y).natAbs, X, Y, Z, hX, hY, hZ, rfl, hXYZ⟩
  obtain ⟨X₀, Y₀, Z₀, hX₀, hY₀, hZ₀, hk₀, heq₀⟩ := Nat.find_spec hex
  obtain ⟨x₀, y₀, z₀, hx₀, hy₀, -, hcop, -, hxy_le, heq⟩ :=
    exists_coprime_pos_quartic_eq_sq_le hX₀ hY₀ hZ₀ heq₀
  have hm_eq : m = n ^ 2 - p := by
    rcases hm with ⟨-, hm_eq, -⟩ | ⟨-, N, -, hN_m, hN_diff, -⟩
    · exact hm_eq
    · linarith
  obtain ⟨hx₀_odd, hy₀_even, -, -⟩ :=
    odd_and_even_and_gcd_eq_one_of_coprime_quartic_eq_sq hp_odd hcong hm_eq hcop heq
  obtain ⟨δ₁, δ₂, y₁, y₂, -, -, hy₁, hy₂, -, -, -, hy₁₂_cop, hy₂_odd, hy₀_eq, heq8, hcases⟩ :=
    exists_fourth_power_split_of_coprime_quartic_eq_sq hn hp_pos hp hp_odd hcong hm_eq hy₀ hcop heq
  have hn_even : Even n := even_of_quartic_cong hcong
  have hp_mod : p ≡ 3 [ZMOD 4] := mod_four_of_quartic_cong hcong
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hdesc : ∃ x' y' z' : ℤ,
        0 < x' ∧ 0 < y' ∧ 0 < z' ∧ x' * y' < x₀ * y₀ ∧
        x' ^ 4 + 2 * n * x' ^ 2 * y' ^ 2 + m * y' ^ 4 = z' ^ 2 := by
      rcases hm with ⟨hdiff_pos, hm_eq', hm_prime⟩ | ⟨-, N, hN_pos, hN_m, hN_diff, hN_prime⟩
      · exact exists_lt_pos_quartic_eq_sq_of_pos_sub_prime
          hn_even hp_odd hp_mod hdiff_pos hm_eq' hm_prime hx₀ hy₁ hy₂ hcop hy₀_eq heq8
      · exact exists_lt_pos_quartic_eq_sq_of_neg_sub_prime
          hn_even hp_odd hp_mod hN_pos hN_m hN_diff hN_prime hx₀ hy₁ hy₂ hy₁₂_cop hy₂_odd hy₀_eq
          heq8
    obtain ⟨x', y', z', hx', hy', hz', hlt, heq'⟩ := hdesc
    have hxy'_pos : 0 < x' * y' := mul_pos hx' hy'
    have hlt_X₀Y₀ : x' * y' < X₀ * Y₀ := lt_of_lt_of_le hlt hxy_le
    have hlt_nat : (x' * y').natAbs < Nat.find hex :=
      hk₀ ▸ Int.natAbs_lt_natAbs_of_nonneg_of_lt hxy'_pos.le hlt_X₀Y₀
    exact Nat.find_min hex hlt_nat ⟨x', y', z', hx', hy', hz', rfl, heq'⟩
  · exact not_sq_add_mul_sq_eq_four_mul_fourth_add_mul_fourth hx₀_odd hy₀_even hy₂_odd hp_mod heq8

/-- Natural-number specialization: if $n > 0$ and $p$ is an odd prime satisfying
$(n \bmod 4 = 0 \wedge p \bmod 8 = 3)$ or $(n \bmod 4 = 2 \wedge p \bmod 8 = 7)$, and either
$n^2 - p > 0$ with $m = n^2 - p$ prime in $\mathbb{Z}$ or $n^2 - p < 0$ with $N = -m = p - n^2$
prime in $\mathbb{N}$, then $x^4 + 2 n x^2 y^2 + m y^4 = z^2$ has no positive natural-number
solutions $(x, y, z)$. -/
theorem not_exists_nat_pos_quartic_eq_sq {n p : ℕ} {m : ℤ}
    (hn : 0 < n) (hp : p.Prime) (hp_odd : Odd p)
    (hcong : (n % 4 = 0 ∧ p % 8 = 3) ∨ (n % 4 = 2 ∧ p % 8 = 7))
    (hm : (0 < (n : ℤ) ^ 2 - (p : ℤ) ∧ m = (n : ℤ) ^ 2 - (p : ℤ) ∧ m.natAbs.Prime) ∨
      ((n : ℤ) ^ 2 - (p : ℤ) < 0 ∧
        ∃ N : ℕ, 0 < N ∧ (N : ℤ) = -m ∧ (N : ℤ) = -((n : ℤ) ^ 2 - (p : ℤ)) ∧ N.Prime)) :
    ¬ ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      (x : ℤ) ^ 4 + 2 * (n : ℤ) * (x : ℤ) ^ 2 * (y : ℤ) ^ 2 + m * (y : ℤ) ^ 4 = (z : ℤ) ^ 2 := by
  have hcong_int : ((n : ℤ) ≡ 0 [ZMOD 4] ∧ (p : ℤ) ≡ 3 [ZMOD 8]) ∨
      ((n : ℤ) ≡ 2 [ZMOD 4] ∧ (p : ℤ) ≡ 7 [ZMOD 8]) := by
    rcases hcong with ⟨hn4, hp8⟩ | ⟨hn4, hp8⟩
    · exact Or.inl ⟨by rw [Int.ModEq]; omega, by rw [Int.ModEq]; omega⟩
    · exact Or.inr ⟨by rw [Int.ModEq]; omega, by rw [Int.ModEq]; omega⟩
  have hm_int : (0 < (n : ℤ) ^ 2 - (p : ℤ) ∧ m = (n : ℤ) ^ 2 - (p : ℤ) ∧ Prime m) ∨
      ((n : ℤ) ^ 2 - (p : ℤ) < 0 ∧
        ∃ N : ℤ, 0 < N ∧ N = -m ∧ N = -((n : ℤ) ^ 2 - (p : ℤ)) ∧ Prime N) := by
    rcases hm with ⟨h1, h2, h3⟩ | ⟨h1, N, hN1, hN2, hN3, hN4⟩
    · exact Or.inl ⟨h1, h2, Int.prime_iff_natAbs_prime.mpr h3⟩
    · exact Or.inr ⟨h1, (N : ℤ), Nat.cast_pos.mpr hN1, hN2, hN3, Nat.prime_iff_prime_int.mp hN4⟩
  have hmain := not_exists_pos_quartic_eq_sq (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hp.pos)
    (Nat.prime_iff_prime_int.mp hp) (Int.odd_natCast p |>.mpr hp_odd) hcong_int hm_int
  rintro ⟨x, y, z, hx, hy, hz, heq⟩
  exact hmain ⟨x, y, z, Nat.cast_pos.mpr hx, Nat.cast_pos.mpr hy, Nat.cast_pos.mpr hz, heq⟩

/-- Concrete instance $(n, p, m) = (4, 3, 13)$ witnessing the $(n \equiv 0 \pmod{4},
p \equiv 3 \pmod{8})$ and $n^2 - p > 0$ branch: all hypotheses hold and
$x^4 + 8 x^2 y^2 + 13 y^4 = z^2$ has no solution in $(\mathbb{Z}^+)^3$. -/
theorem not_exists_pos_quartic_eq_sq_four_three_thirteen :
    ((4 : ℤ) ≡ 0 [ZMOD 4] ∧ (3 : ℤ) ≡ 3 [ZMOD 8] ∧
      0 < (4 : ℤ) ^ 2 - 3 ∧ Prime (13 : ℤ)) ∧
    ¬ ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      x ^ 4 + 8 * x ^ 2 * y ^ 2 + 13 * y ^ 4 = z ^ 2 :=
  ⟨⟨rfl, rfl, by norm_num, by decide⟩, fun ⟨x, y, z, hx, hy, hz, heq⟩ ↦
    not_exists_pos_quartic_eq_sq (n := 4) (p := 3) (m := 13)
      (by norm_num) (by norm_num) (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩)
      (Or.inl ⟨by norm_num, by norm_num, by decide⟩) ⟨x, y, z, hx, hy, hz,
        by linear_combination heq⟩⟩

/-- Concrete instance $(n, p, m) = (6, 7, 29)$ witnessing the $(n \equiv 2 \pmod{4},
p \equiv 7 \pmod{8})$ and $n^2 - p > 0$ branch: all hypotheses hold and
$x^4 + 12 x^2 y^2 + 29 y^4 = z^2$ has no solution in $(\mathbb{Z}^+)^3$. -/
theorem not_exists_pos_quartic_eq_sq_six_seven_twentynine :
    ((6 : ℤ) ≡ 2 [ZMOD 4] ∧ (7 : ℤ) ≡ 7 [ZMOD 8] ∧
      0 < (6 : ℤ) ^ 2 - 7 ∧ Prime (29 : ℤ)) ∧
    ¬ ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      x ^ 4 + 12 * x ^ 2 * y ^ 2 + 29 * y ^ 4 = z ^ 2 :=
  ⟨⟨rfl, rfl, by norm_num, by decide⟩, fun ⟨x, y, z, hx, hy, hz, heq⟩ ↦
    not_exists_pos_quartic_eq_sq (n := 6) (p := 7) (m := 29)
      (by norm_num) (by norm_num) (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩)
      (Or.inl ⟨by norm_num, by norm_num, by decide⟩) ⟨x, y, z, hx, hy, hz,
        by linear_combination heq⟩⟩

/-- Concrete instance $(n, p, m) = (4, 19, -3)$ ($N = 3$) witnessing the $(n \equiv 0 \pmod{4},
p \equiv 3 \pmod{8})$ and $n^2 - p < 0$ branch: all hypotheses hold and
$x^4 + 8 x^2 y^2 - 3 y^4 = z^2$ has no solution in $(\mathbb{Z}^+)^3$. -/
theorem not_exists_pos_quartic_eq_sq_four_nineteen_neg_three :
    ((4 : ℤ) ≡ 0 [ZMOD 4] ∧ (19 : ℤ) ≡ 3 [ZMOD 8] ∧
      (4 : ℤ) ^ 2 - 19 < 0 ∧ Prime (19 : ℤ) ∧ Prime (3 : ℤ)) ∧
    ¬ ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      x ^ 4 + 8 * x ^ 2 * y ^ 2 - 3 * y ^ 4 = z ^ 2 :=
  ⟨⟨rfl, rfl, by norm_num, by decide, by decide⟩, fun ⟨x, y, z, hx, hy, hz, heq⟩ ↦
    not_exists_pos_quartic_eq_sq (n := 4) (p := 19) (m := -3)
      (by norm_num) (by norm_num) (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩)
      (Or.inr ⟨by norm_num, 3, by norm_num, by norm_num, by norm_num, by decide⟩)
      ⟨x, y, z, hx, hy, hz, by linear_combination heq⟩⟩

/-- Concrete instance $(n, p, m) = (2, 7, -3)$ ($N = 3$) witnessing the $(n \equiv 2 \pmod{4},
p \equiv 7 \pmod{8})$ and $n^2 - p < 0$ branch: all hypotheses hold and
$x^4 + 4 x^2 y^2 - 3 y^4 = z^2$ has no solution in $(\mathbb{Z}^+)^3$. -/
theorem not_exists_pos_quartic_eq_sq_two_seven_neg_three :
    ((2 : ℤ) ≡ 2 [ZMOD 4] ∧ (7 : ℤ) ≡ 7 [ZMOD 8] ∧
      (2 : ℤ) ^ 2 - 7 < 0 ∧ Prime (7 : ℤ) ∧ Prime (3 : ℤ)) ∧
    ¬ ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      x ^ 4 + 4 * x ^ 2 * y ^ 2 - 3 * y ^ 4 = z ^ 2 :=
  ⟨⟨rfl, rfl, by norm_num, by decide, by decide⟩, fun ⟨x, y, z, hx, hy, hz, heq⟩ ↦
    not_exists_pos_quartic_eq_sq (n := 2) (p := 7) (m := -3)
      (by norm_num) (by norm_num) (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩)
      (Or.inr ⟨by norm_num, 3, by norm_num, by norm_num, by norm_num, by decide⟩)
      ⟨x, y, z, hx, hy, hz, by linear_combination heq⟩⟩

/-- Sharpness of $0 < n$: the parameters $(n, p, m) = (-4, 3, 13)$ satisfy $0 < p$, `Prime p`,
`Odd p`, $n \equiv 0 \pmod{4} \wedge p \equiv 3 \pmod{8}$, and $0 < n^2 - p$ with $m = n^2 - p$
prime, failing only $0 < n$, while $(x, y, z) = (3, 2, 1) \in (\mathbb{Z}^+)^3$ satisfies
$x^4 + 2 n x^2 y^2 + m y^4 = z^2$. -/
theorem exists_pos_quartic_eq_sq_neg_n_witness :
    ∃ n p m x y z : ℤ,
      n < 0 ∧ 0 < p ∧ Prime p ∧ Odd p ∧
      ((n ≡ 0 [ZMOD 4] ∧ p ≡ 3 [ZMOD 8]) ∨ (n ≡ 2 [ZMOD 4] ∧ p ≡ 7 [ZMOD 8])) ∧
      ((0 < n ^ 2 - p ∧ m = n ^ 2 - p ∧ Prime m) ∨
        (n ^ 2 - p < 0 ∧ ∃ N : ℤ, 0 < N ∧ N = -m ∧ N = -(n ^ 2 - p) ∧ Prime N)) ∧
      0 < x ∧ 0 < y ∧ 0 < z ∧ x ^ 4 + 2 * n * x ^ 2 * y ^ 2 + m * y ^ 4 = z ^ 2 :=
  ⟨-4, 3, 13, 3, 2, 1, by norm_num, by norm_num, by decide, by decide,
    Or.inl ⟨by decide, rfl⟩, Or.inl ⟨by norm_num, by norm_num, by decide⟩,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Sharpness of $0 < p$: the parameters $(n, p, m) = (2, -97, 101)$ satisfy $0 < n$, `Prime p`
(in $\mathbb{Z}$), `Odd p`, $n \equiv 2 \pmod{4} \wedge p \equiv 7 \pmod{8}$, and $0 < n^2 - p$
with $m = n^2 - p$ prime, failing only $0 < p$, while $(x, y, z) = (1, 4, 161) \in (\mathbb{Z}^+)^3$
satisfies $x^4 + 2 n x^2 y^2 + m y^4 = z^2$. -/
theorem exists_pos_quartic_eq_sq_neg_p_witness :
    ∃ n p m x y z : ℤ,
      0 < n ∧ p < 0 ∧ Prime p ∧ Odd p ∧
      ((n ≡ 0 [ZMOD 4] ∧ p ≡ 3 [ZMOD 8]) ∨ (n ≡ 2 [ZMOD 4] ∧ p ≡ 7 [ZMOD 8])) ∧
      ((0 < n ^ 2 - p ∧ m = n ^ 2 - p ∧ Prime m) ∨
        (n ^ 2 - p < 0 ∧ ∃ N : ℤ, 0 < N ∧ N = -m ∧ N = -(n ^ 2 - p) ∧ Prime N)) ∧
      0 < x ∧ 0 < y ∧ 0 < z ∧ x ^ 4 + 2 * n * x ^ 2 * y ^ 2 + m * y ^ 4 = z ^ 2 :=
  ⟨2, -97, 101, 1, 4, 161, by norm_num, by norm_num, by decide, by decide,
    Or.inr ⟨rfl, by decide⟩, Or.inl ⟨by norm_num, by norm_num, by decide⟩,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Sharpness of the joint mod-$4$/mod-$8$ congruence condition: the parameters
$(n, p, m) = (6, 13, 23)$ satisfy $0 < n$, $0 < p$, `Prime p`, `Odd p`, and $0 < n^2 - p$ with
$m = n^2 - p$ prime, failing only the congruence hypothesis, while
$(x, y, z) = (1, 1, 6) \in (\mathbb{Z}^+)^3$ satisfies $x^4 + 2 n x^2 y^2 + m y^4 = z^2$. -/
theorem exists_pos_quartic_eq_sq_bad_mod_witness :
    ∃ n p m x y z : ℤ,
      0 < n ∧ 0 < p ∧ Prime p ∧ Odd p ∧
      ¬ ((n ≡ 0 [ZMOD 4] ∧ p ≡ 3 [ZMOD 8]) ∨ (n ≡ 2 [ZMOD 4] ∧ p ≡ 7 [ZMOD 8])) ∧
      ((0 < n ^ 2 - p ∧ m = n ^ 2 - p ∧ Prime m) ∨
        (n ^ 2 - p < 0 ∧ ∃ N : ℤ, 0 < N ∧ N = -m ∧ N = -(n ^ 2 - p) ∧ Prime N)) ∧
      0 < x ∧ 0 < y ∧ 0 < z ∧ x ^ 4 + 2 * n * x ^ 2 * y ^ 2 + m * y ^ 4 = z ^ 2 := by
  refine ⟨6, 13, 23, 1, 1, 6, by norm_num, by norm_num, by decide, by decide, ?_,
    Or.inl ⟨by norm_num, by norm_num, by decide⟩,
    by norm_num, by norm_num, by norm_num, by norm_num⟩
  rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> { rw [Int.ModEq] at *; omega }

/-- Sharpness of primality of $m = n^2 - p$: the parameters $(n, p, m) = (8, 19, 45)$ satisfy
$0 < n$, $0 < p$, `Prime p`, `Odd p`, $n \equiv 0 \pmod{4} \wedge p \equiv 3 \pmod{8}$, and
$0 < n^2 - p$ with $m = n^2 - p$, failing only `Prime m`, while
$(x, y, z) = (33, 4, 1215) \in (\mathbb{Z}^+)^3$ satisfies $x^4 + 2 n x^2 y^2 + m y^4 = z^2$. -/
theorem exists_pos_quartic_eq_sq_composite_m_witness :
    ∃ n p m x y z : ℤ,
      0 < n ∧ 0 < p ∧ Prime p ∧ Odd p ∧
      ((n ≡ 0 [ZMOD 4] ∧ p ≡ 3 [ZMOD 8]) ∨ (n ≡ 2 [ZMOD 4] ∧ p ≡ 7 [ZMOD 8])) ∧
      0 < n ^ 2 - p ∧ m = n ^ 2 - p ∧ ¬ Prime m ∧
      0 < x ∧ 0 < y ∧ 0 < z ∧ x ^ 4 + 2 * n * x ^ 2 * y ^ 2 + m * y ^ 4 = z ^ 2 :=
  ⟨8, 19, 45, 33, 4, 1215, by norm_num, by norm_num, by decide, by decide,
    Or.inl ⟨rfl, rfl⟩, by norm_num, by norm_num, by decide,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

end Papers.arxiv_0905_3346

end
