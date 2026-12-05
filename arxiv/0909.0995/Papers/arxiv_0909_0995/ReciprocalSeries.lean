module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pingzhi Yuan, "Coefficients of cyclotomic
   polynomials", arXiv:0909.0995 (v1), https://arxiv.org/abs/0909.0995. Original paper
   copyright (c) 2009 Pingzhi Yuan, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (Sections 5-6; see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Mathlib.Data.Nat.ModEq
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.Radical.NatInt

import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.Ring

/-!
# Reciprocal Cyclotomic Power Series, Periodicity, Radical Reduction, and Low-Degree Expansions

This module develops the algebraic and arithmetic theory of the Taylor coefficients $a(n, k)$ of the
$n$-th cyclotomic polynomial $\Phi_n(X)$ and the Taylor coefficients $c(n, k)$ of its formal
power-series reciprocal $1 / \Phi_n(X)$:

1. **Cyclotomic and reciprocal cyclotomic series**: constructs the unit in `(PowerSeries R)ˣ`
   lifting $\Phi_n(X)$ over any commutative ring $R$, defines its formal power-series inverse
   $1 / \Phi_n(X)$ and integer coefficients $a(n, k)$ and $c(n, k)$, and identifies the rational
   reciprocal series $(\Phi_n(X))^{-1} \in \mathbb{Q}\llbracket X \rrbracket$ with the cast of the
   integral series.
2. **Congruence periodicity modulo $n$**: proves that $c(n, k)$ depends only on the congruence class
   of $k$ modulo $n$ by comparing coefficients in
   $(1 - X^n) \cdot \Phi_n(X)^{-1} = -\prod_{d \mid n,\, d < n} \Phi_d(X)$.
3. **Coefficient value sets and squarefree-kernel invariance**: defines the coefficient value sets
   $S(m)$, $R(m)$, $S(m; s, t)$, and $R(m; s, t)$, proves polynomial and power-series expansion
   identities when all prime factors of $b$ divide $a$, deduces $S(m) = S(\kappa(m))$ and
   $R(m) = R(\kappa(m))$ for the radical $\kappa(m) = \prod_{p \mid m} p$, and establishes the
   arithmetic-progression inclusions for radical and $p \equiv 1 \pmod{s}$ reductions.
4. **Möbius unit factorization and low-degree reciprocal expansion**: proves the Möbius product
   identities for $\Phi_n(X)$ and $\Phi_n(X)^{-1}$ in `(PowerSeries R)ˣ` for $n \ge 2$, provides the
   quotient bridge modulo $X^B$, and evaluates $c(m, k)$ for $k < q_4 + 2$ (and modulo $m$) when
   $m > 1$ is squarefree with $\mu(m) = 1$ and two smallest prime divisors $q_3 < q_4$.

## Main declarations

* `Papers.«arxiv-0909.0995».cyclotomicCoeff`: the $k$-th integer coefficient $a(n, k)$ of
  $\Phi_n(X)$.
* `Papers.«arxiv-0909.0995».cyclotomicPowerSeriesUnit`: $\Phi_n(X)$ as a unit in
  `(PowerSeries R)ˣ`.
* `Papers.«arxiv-0909.0995».recipCyclotomicSeries`: the formal power series $1 / \Phi_n(X)$ over
  $R$.
* `Papers.«arxiv-0909.0995».recipCyclotomicCoeff`: the $k$-th integer Taylor coefficient $c(n, k)$
  of $1 / \Phi_n(X)$.
* `Papers.«arxiv-0909.0995».coeff_inv_cyclotomic_rat`,
  `Papers.«arxiv-0909.0995».mem_range_intCast_coeff_inv_cyclotomic_rat`: integrality of the
  rational Taylor coefficients of $(\Phi_n(X))^{-1} \in \mathbb{Q}\llbracket X \rrbracket$.
* `Papers.«arxiv-0909.0995».recipCyclotomicCoeff_add_self`,
  `Papers.«arxiv-0909.0995».recipCyclotomicCoeff_mod`,
  `Papers.«arxiv-0909.0995».recipCyclotomicCoeff_eq_of_modEq`: periodicity of $c(n, k)$ modulo $n$.
* `Papers.«arxiv-0909.0995».cyclotomicCoeffMulRange`,
  `Papers.«arxiv-0909.0995».recipCyclotomicCoeffMulRange`,
  `Papers.«arxiv-0909.0995».cyclotomicCoeffArithProgRange`,
  `Papers.«arxiv-0909.0995».recipCyclotomicCoeffArithProgRange`:
  the coefficient value sets $S(m)$, $R(m)$, $S(m; s, t)$, and $R(m; s, t)$.
* `Papers.«arxiv-0909.0995».cyclotomic_expand_of_primeFactors_subset`,
  `Papers.«arxiv-0909.0995».cyclotomicCoeff_mul_of_primeFactors_subset`,
  `Papers.«arxiv-0909.0995».recipCyclotomicCoeff_mul_of_primeFactors_subset`: expansion invariance
  when all prime factors of $b$ divide $a$.
* `Papers.«arxiv-0909.0995».cyclotomicCoeffMulRange_eq_radical`,
  `Papers.«arxiv-0909.0995».recipCyclotomicCoeffMulRange_eq_radical`: invariance of $S(m)$ and
  $R(m)$ under replacing $m$ by its squarefree kernel.
* `Papers.«arxiv-0909.0995».cyclotomicCoeffArithProgRange_radical_subset`,
  `Papers.«arxiv-0909.0995».recipCyclotomicCoeffArithProgRange_radical_subset`,
  `Papers.«arxiv-0909.0995».cyclotomicCoeffArithProgRange_mul_subset_of_modEq_one`,
  `Papers.«arxiv-0909.0995».recipCyclotomicCoeffArithProgRange_mul_subset_of_modEq_one`:
  arithmetic-progression reduction inclusions.
* `Papers.«arxiv-0909.0995».oneSubXPowUnit`,
  `Papers.«arxiv-0909.0995».cyclotomicPowerSeriesUnit_eq_prod_moebius`,
  `Papers.«arxiv-0909.0995».inv_cyclotomicPowerSeriesUnit_eq_prod_moebius`: Möbius unit
  factorizations in `(PowerSeries R)ˣ`.
* `Papers.«arxiv-0909.0995».mk_span_X_pow_eq_iff`,
  `Papers.«arxiv-0909.0995».map_mk_span_X_pow_oneSubXPowUnit_of_le`,
  `Papers.«arxiv-0909.0995».map_mk_span_X_pow_cyclotomicPowerSeriesUnit`,
  `Papers.«arxiv-0909.0995».map_mk_span_X_pow_inv_cyclotomicPowerSeriesUnit`: congruence modulo
  $X^B$ bridges.
* `Papers.«arxiv-0909.0995».exists_two_minPrime_of_moebius_eq_one`,
  `Papers.«arxiv-0909.0995».recipCyclotomicCoeff_eq_coeff_of_lt_sndMinPrime_add_two`: construction
  of the two smallest prime divisors $q_3 < q_4$ of $m$ and low-degree expansion of
  $1 / \Phi_m(X)$ modulo $X^{q_4 + 2}$.
* `Papers.«arxiv-0909.0995».recipCyclotomicCoeff_eq_one_of_modEq_zero`,
  `Papers.«arxiv-0909.0995».recipCyclotomicCoeff_eq_one_of_modEq_one`,
  `Papers.«arxiv-0909.0995».recipCyclotomicCoeff_eq_one_of_modEq_two_of_odd`,
  `Papers.«arxiv-0909.0995».recipCyclotomicCoeff_eq_zero_of_modEq_two_of_even`,
  `Papers.«arxiv-0909.0995».recipCyclotomicCoeff_eq_neg_one_of_modEq_sndMinPrime`,
  `Papers.«arxiv-0909.0995».recipCyclotomicCoeff_eq_neg_one_of_modEq_sndMinPrime_add_one`:
  residue-class evaluations of $c(m, k)$.
* `Papers.«arxiv-0909.0995».recipCyclotomicCoeff_six_two_counterexample`: concrete $m = 6$ witness
  showing $c(6, 2) = 0 \ne 1$.

## Source correspondence

* `arXiv:0909.0995v1`, Section 1 (`main.tex` lines 64–95): definitions of $a(n, k)$, $c(n, k)$,
  $S(m)$, $R(m)$, $S(m; s, t)$, and $R(m; s, t)$.
* `arXiv:0909.0995v1`, Lemma 2.1 (`main.tex` lines 109–111):
  `Papers.«arxiv-0909.0995».mem_range_intCast_coeff_inv_cyclotomic_rat` and
  `Papers.«arxiv-0909.0995».recipCyclotomicCoeff_eq_of_modEq`.
* `arXiv:0909.0995v1`, Lemma 2.2 (`main.tex` lines 119–120):
  `Papers.«arxiv-0909.0995».cyclotomicCoeffMulRange_eq_radical` and
  `Papers.«arxiv-0909.0995».recipCyclotomicCoeffMulRange_eq_radical`.
* `arXiv:0909.0995v1`, Section 3, reduction remarks and Equation (4) (`main.tex` lines 149–152,
  188–193): `Papers.«arxiv-0909.0995».cyclotomicCoeffArithProgRange_radical_subset`,
  `Papers.«arxiv-0909.0995».recipCyclotomicCoeffArithProgRange_radical_subset`,
  `Papers.«arxiv-0909.0995».cyclotomicCoeffArithProgRange_mul_subset_of_modEq_one`,
  `Papers.«arxiv-0909.0995».recipCyclotomicCoeffArithProgRange_mul_subset_of_modEq_one`, and
  `Papers.«arxiv-0909.0995».recipCyclotomicCoeff_eq_coeff_of_lt_sndMinPrime_add_two`.
-/

public section

namespace Papers.arxiv_0909_0995

open Polynomial

/-- Two formal power series over a commutative ring `R` have the same image modulo `X ^ B` if and
only if their coefficients agree in all degrees `< B`. -/
theorem mk_span_X_pow_eq_iff {R : Type*} [CommRing R] (B : ℕ) (f g : PowerSeries R) :
    Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries R) ^ B}) f =
      Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries R) ^ B}) g ↔
      ∀ k < B, PowerSeries.coeff k f = PowerSeries.coeff k g := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  refine forall_congr' fun k ↦ imp_congr_right fun _ ↦ ?_
  rw [map_sub, sub_eq_zero]

/-! ### Cyclotomic and reciprocal cyclotomic Taylor coefficients -/

/-- The `k`-th integer coefficient `a(n, k)` of the `n`-th cyclotomic polynomial `Φ_n(X)`. -/
noncomputable def cyclotomicCoeff (n k : ℕ) : ℤ := (Polynomial.cyclotomic n ℤ).coeff k

theorem cyclotomicCoeff_def (n k : ℕ) :
    cyclotomicCoeff n k = (Polynomial.cyclotomic n ℤ).coeff k := by rfl

@[simp, grind =]
theorem cyclotomicCoeff_zero_left (k : ℕ) :
    cyclotomicCoeff 0 k = if k = 0 then 1 else 0 := by
  simp [cyclotomicCoeff_def, Polynomial.coeff_one]

/-- The coefficients of the first cyclotomic polynomial `Φ_1(X) = X - 1`. -/
theorem cyclotomicCoeff_one_left (k : ℕ) :
    cyclotomicCoeff 1 k = if k = 0 then -1 else if k = 1 then 1 else 0 := by
  rw [cyclotomicCoeff_def, Polynomial.cyclotomic_one, Polynomial.coeff_sub, Polynomial.coeff_X,
    Polynomial.coeff_one]
  split_ifs <;> omega

/-- Every coefficient of `Φ_n(X)` strictly above `φ(n)` vanishes. -/
theorem cyclotomicCoeff_eq_zero_of_totient_lt {n k : ℕ} (hk : n.totient < k) :
    cyclotomicCoeff n k = 0 := by
  rw [cyclotomicCoeff_def]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt
    (by simpa [Polynomial.natDegree_cyclotomic] using hk)

private lemma coeff_zero_cyclotomic_eq_ite (n : ℕ) (R : Type*) [CommRing R] :
    (Polynomial.cyclotomic n R).coeff 0 = if n = 1 then -1 else 1 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rcases eq_or_ne n 1 with rfl | hn1
    · simp
    · rw [ite_eq_right hn1]; exact Polynomial.cyclotomic_coeff_zero R (by omega)

private lemma isUnit_coe_cyclotomic (n : ℕ) (R : Type*) [CommRing R] :
    IsUnit ((Polynomial.cyclotomic n R : R[X]) : PowerSeries R) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe,
    coeff_zero_cyclotomic_eq_ite]
  split_ifs
  · exact isUnit_one.neg
  · exact isUnit_one

/-- The `n`-th cyclotomic polynomial `Φ_n(X)` viewed as a unit in `(PowerSeries R)ˣ`. -/
noncomputable def cyclotomicPowerSeriesUnit (n : ℕ) (R : Type*) [CommRing R] : (PowerSeries R)ˣ :=
  (isUnit_coe_cyclotomic n R).unit

@[simp]
theorem val_cyclotomicPowerSeriesUnit (n : ℕ) (R : Type*) [CommRing R] :
    ((cyclotomicPowerSeriesUnit n R : (PowerSeries R)ˣ) : PowerSeries R) =
      ((Polynomial.cyclotomic n R : R[X]) : PowerSeries R) :=
  (isUnit_coe_cyclotomic n R).unit_spec

private lemma map_coe_polynomial {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p : R[X]) :
    PowerSeries.map f (p : PowerSeries R) = ((p.map f : S[X]) : PowerSeries S) := by ext k; simp

@[simp]
theorem map_cyclotomicPowerSeriesUnit {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (n : ℕ) :
    Units.map (PowerSeries.map f : PowerSeries R →* PowerSeries S)
        (cyclotomicPowerSeriesUnit n R) =
      cyclotomicPowerSeriesUnit n S := by ext; simp [map_coe_polynomial]

/-- The reciprocal cyclotomic formal power series `1 / Φ_n(X)` over a commutative ring `R`. -/
noncomputable def recipCyclotomicSeries (n : ℕ) (R : Type*) [CommRing R] : PowerSeries R :=
  ↑(cyclotomicPowerSeriesUnit n R)⁻¹

theorem recipCyclotomicSeries_def (n : ℕ) (R : Type*) [CommRing R] :
    recipCyclotomicSeries n R = ↑(cyclotomicPowerSeriesUnit n R)⁻¹ := by rfl

@[simp]
theorem cyclotomic_mul_recipCyclotomicSeries (n : ℕ) (R : Type*) [CommRing R] :
    ((Polynomial.cyclotomic n R : R[X]) : PowerSeries R) * recipCyclotomicSeries n R = 1 := by
  rw [← val_cyclotomicPowerSeriesUnit, recipCyclotomicSeries_def, Units.mul_inv]

@[simp]
theorem recipCyclotomicSeries_mul_cyclotomic (n : ℕ) (R : Type*) [CommRing R] :
    recipCyclotomicSeries n R * ((Polynomial.cyclotomic n R : R[X]) : PowerSeries R) = 1 := by
  rw [← val_cyclotomicPowerSeriesUnit, recipCyclotomicSeries_def, Units.inv_mul]

@[simp]
theorem map_recipCyclotomicSeries {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    PowerSeries.map f (recipCyclotomicSeries n R) = recipCyclotomicSeries n S :=
  congrArg Units.val (by rw [map_inv, map_cyclotomicPowerSeriesUnit] :
    Units.map (PowerSeries.map f : PowerSeries R →* PowerSeries S)
        (cyclotomicPowerSeriesUnit n R)⁻¹ =
      (cyclotomicPowerSeriesUnit n S)⁻¹)

/-- Over any field `K`, `recipCyclotomicSeries n K` agrees with the field-valued formal power-series
inverse `((Polynomial.cyclotomic n K : PowerSeries K))⁻¹`. -/
theorem recipCyclotomicSeries_eq_inv (n : ℕ) (K : Type*) [Field K] :
    recipCyclotomicSeries n K = ((Polynomial.cyclotomic n K : K[X]) : PowerSeries K)⁻¹ := by
  have hconst :
      PowerSeries.constantCoeff ((Polynomial.cyclotomic n K : K[X]) : PowerSeries K) ≠ 0 :=
    (PowerSeries.isUnit_iff_constantCoeff.mp (isUnit_coe_cyclotomic n K)).ne_zero
  exact (PowerSeries.eq_inv_iff_mul_eq_one hconst).mpr (recipCyclotomicSeries_mul_cyclotomic n K)

/-- The `k`-th integer Taylor coefficient `c(n, k)` of `1 / Φ_n(X)`. -/
noncomputable def recipCyclotomicCoeff (n k : ℕ) : ℤ :=
  PowerSeries.coeff k (recipCyclotomicSeries n ℤ)

theorem recipCyclotomicCoeff_def (n k : ℕ) :
    recipCyclotomicCoeff n k = PowerSeries.coeff k (recipCyclotomicSeries n ℤ) := by rfl

@[simp, grind =]
theorem recipCyclotomicCoeff_zero_right (n : ℕ) :
    recipCyclotomicCoeff n 0 = if n = 1 then -1 else 1 := by
  have h0 :
      PowerSeries.constantCoeff
        (((Polynomial.cyclotomic n ℤ : ℤ[X]) : PowerSeries ℤ) * recipCyclotomicSeries n ℤ) = 1 := by
    rw [cyclotomic_mul_recipCyclotomicSeries, map_one]
  rw [map_mul, Polynomial.constantCoeff_coe, coeff_zero_cyclotomic_eq_ite,
    ← PowerSeries.coeff_zero_eq_constantCoeff, ← recipCyclotomicCoeff_def] at h0
  split_ifs at h0 ⊢ <;> omega

/-! ### Integrality and congruence periodicity of reciprocal cyclotomic coefficients -/

/-- Every Taylor coefficient of the rational formal power-series inverse
`((Polynomial.cyclotomic n ℚ : PowerSeries ℚ)⁻¹)` equals the cast of `recipCyclotomicCoeff n k`. -/
theorem coeff_inv_cyclotomic_rat (n k : ℕ) :
    PowerSeries.coeff k (((Polynomial.cyclotomic n ℚ : ℚ[X]) : PowerSeries ℚ)⁻¹) =
      (recipCyclotomicCoeff n k : ℚ) := by
  rw [← recipCyclotomicSeries_eq_inv n ℚ, ← map_recipCyclotomicSeries (Int.castRingHom ℚ) n,
    PowerSeries.coeff_map, Int.coe_castRingHom, ← recipCyclotomicCoeff_def]

/-- Every Taylor coefficient of `((Polynomial.cyclotomic n ℚ : PowerSeries ℚ)⁻¹)` lies in the image
of `ℤ` inside `ℚ`. -/
theorem mem_range_intCast_coeff_inv_cyclotomic_rat (n k : ℕ) :
    PowerSeries.coeff k (((Polynomial.cyclotomic n ℚ : ℚ[X]) : PowerSeries ℚ)⁻¹) ∈
      Set.range (Int.cast : ℤ → ℚ) :=
  ⟨recipCyclotomicCoeff n k, (coeff_inv_cyclotomic_rat n k).symm⟩

/-- For `1 ≤ n`, the reciprocal cyclotomic Taylor coefficients `c(n, k)` are periodic with period
`n`. -/
theorem recipCyclotomicCoeff_add_self {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    recipCyclotomicCoeff n (k + n) = recipCyclotomicCoeff n k := by
  set Q : ℤ[X] := ∏ d ∈ n.properDivisors, Polynomial.cyclotomic d ℤ
  have hQ_monic : Q.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun d _ ↦ Polynomial.cyclotomic.monic d ℤ
  have hprod : Polynomial.cyclotomic n ℤ * Q = X ^ n - 1 := by
    rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn ℤ,
      ← Nat.cons_self_properDivisors (by omega), Finset.prod_cons]
  have hdeg_le : (X ^ n - 1 : ℤ[X]).natDegree ≤ n :=
    (Polynomial.natDegree_sub_le _ _).trans (by simp)
  have hdeg_mul : (Polynomial.cyclotomic n ℤ * Q).natDegree = n.totient + Q.natDegree := by
    rw [Polynomial.natDegree_mul (Polynomial.cyclotomic_ne_zero n ℤ) hQ_monic.ne_zero,
      Polynomial.natDegree_cyclotomic]
  have htot : 0 < n.totient := Nat.totient_pos.mpr hn
  have hQ_deg : Q.natDegree < n := by rw [hprod] at hdeg_mul; omega
  have hps :
      (1 - (PowerSeries.X : PowerSeries ℤ) ^ n) * recipCyclotomicSeries n ℤ =
        -((Q : ℤ[X]) : PowerSeries ℤ) := by
    have hcoe :
        ((Polynomial.cyclotomic n ℤ : ℤ[X]) : PowerSeries ℤ) * (Q : PowerSeries ℤ) =
          (PowerSeries.X : PowerSeries ℤ) ^ n - 1 := by
      simpa [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_X,
        Polynomial.coe_one] using congrArg (fun p : ℤ[X] ↦ (p : PowerSeries ℤ)) hprod
    calc
      (1 - (PowerSeries.X : PowerSeries ℤ) ^ n) * recipCyclotomicSeries n ℤ
          = -(((PowerSeries.X : PowerSeries ℤ) ^ n - 1) * recipCyclotomicSeries n ℤ) := by ring
      _ = -((((Polynomial.cyclotomic n ℤ : ℤ[X]) : PowerSeries ℤ) * (Q : PowerSeries ℤ)) *
            recipCyclotomicSeries n ℤ) := by rw [hcoe]
      _ = -((Q : PowerSeries ℤ) *
            (((Polynomial.cyclotomic n ℤ : ℤ[X]) : PowerSeries ℤ) *
              recipCyclotomicSeries n ℤ)) := by ring
      _ = -((Q : ℤ[X]) : PowerSeries ℤ) := by rw [cyclotomic_mul_recipCyclotomicSeries, mul_one]
  have hcoeff := congrArg (PowerSeries.coeff (k + n)) hps
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul, map_neg, Polynomial.coeff_coe,
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), neg_zero, sub_eq_zero] at hcoeff
  exact hcoeff

private lemma recipCyclotomicCoeff_add_mul_self {n : ℕ} (hn : 1 ≤ n) (k q : ℕ) :
    recipCyclotomicCoeff n (k + n * q) = recipCyclotomicCoeff n k := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, ← add_assoc, recipCyclotomicCoeff_add_self hn, ih]

/-- For `1 ≤ n`, `recipCyclotomicCoeff n (k % n)` equals `recipCyclotomicCoeff n k`. -/
theorem recipCyclotomicCoeff_mod {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    recipCyclotomicCoeff n (k % n) = recipCyclotomicCoeff n k := by
  conv_rhs => rw [← Nat.mod_add_div k n]
  exact (recipCyclotomicCoeff_add_mul_self hn (k % n) (k / n)).symm

/-- The reciprocal cyclotomic Taylor coefficient `c(n, k)` depends only on the congruence class of
`k` modulo `n`. -/
theorem recipCyclotomicCoeff_eq_of_modEq {n k₁ k₂ : ℕ} (h : k₁ ≡ k₂ [MOD n]) :
    recipCyclotomicCoeff n k₁ = recipCyclotomicCoeff n k₂ := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact congrArg (recipCyclotomicCoeff 0) (by simpa [Nat.ModEq] using h)
  · rw [← recipCyclotomicCoeff_mod (Nat.pos_of_ne_zero hn0) k₁,
      ← recipCyclotomicCoeff_mod (Nat.pos_of_ne_zero hn0) k₂, h]

/-! ### Coefficient value sets, radical expansion, and arithmetic-progression reductions -/

/-- The set `S(m) = {a(m n, k) | n ≥ 1, k ≥ 0}` of cyclotomic coefficients at positive multiples of
`m`. -/
def cyclotomicCoeffMulRange (m : ℕ) : Set ℤ :=
  {z : ℤ | ∃ n : ℕ, 1 ≤ n ∧ ∃ k : ℕ, cyclotomicCoeff (m * n) k = z}

theorem cyclotomicCoeffMulRange_def (m : ℕ) :
    cyclotomicCoeffMulRange m = {z : ℤ | ∃ n : ℕ, 1 ≤ n ∧ ∃ k : ℕ, cyclotomicCoeff (m * n) k = z} :=
  by rfl

@[simp, grind =]
theorem mem_cyclotomicCoeffMulRange_iff {m : ℕ} {z : ℤ} :
    z ∈ cyclotomicCoeffMulRange m ↔ ∃ n : ℕ, 1 ≤ n ∧ ∃ k : ℕ, cyclotomicCoeff (m * n) k = z := by
  rfl

/-- The set `R(m) = {c(m n, k) | n ≥ 1, k ≥ 0}` of reciprocal cyclotomic Taylor coefficients at
positive multiples of `m`. -/
def recipCyclotomicCoeffMulRange (m : ℕ) : Set ℤ :=
  {z : ℤ | ∃ n : ℕ, 1 ≤ n ∧ ∃ k : ℕ, recipCyclotomicCoeff (m * n) k = z}

theorem recipCyclotomicCoeffMulRange_def (m : ℕ) :
    recipCyclotomicCoeffMulRange m =
      {z : ℤ | ∃ n : ℕ, 1 ≤ n ∧ ∃ k : ℕ, recipCyclotomicCoeff (m * n) k = z} := by rfl

@[simp, grind =]
theorem mem_recipCyclotomicCoeffMulRange_iff {m : ℕ} {z : ℤ} :
    z ∈ recipCyclotomicCoeffMulRange m ↔
      ∃ n : ℕ, 1 ≤ n ∧ ∃ k : ℕ, recipCyclotomicCoeff (m * n) k = z := by rfl

/-- The set `S(m; s, t) = {a(m(s n + t), k) | n ≥ 1, k ≥ 0}` of cyclotomic coefficients along the
scaled arithmetic progression `m(s n + t)`. -/
def cyclotomicCoeffArithProgRange (m s t : ℕ) : Set ℤ :=
  {z : ℤ | ∃ n : ℕ, 1 ≤ n ∧ ∃ k : ℕ, cyclotomicCoeff (m * (s * n + t)) k = z}

theorem cyclotomicCoeffArithProgRange_def (m s t : ℕ) :
    cyclotomicCoeffArithProgRange m s t =
      {z : ℤ | ∃ n : ℕ, 1 ≤ n ∧ ∃ k : ℕ, cyclotomicCoeff (m * (s * n + t)) k = z} := by rfl

@[simp, grind =]
theorem mem_cyclotomicCoeffArithProgRange_iff {m s t : ℕ} {z : ℤ} :
    z ∈ cyclotomicCoeffArithProgRange m s t ↔
      ∃ n : ℕ, 1 ≤ n ∧ ∃ k : ℕ, cyclotomicCoeff (m * (s * n + t)) k = z := by rfl

/-- The set `R(m; s, t) = {c(m(s n + t), k) | n ≥ 1, k ≥ 0}` of reciprocal cyclotomic Taylor
coefficients along the scaled arithmetic progression `m(s n + t)`. -/
def recipCyclotomicCoeffArithProgRange (m s t : ℕ) : Set ℤ :=
  {z : ℤ | ∃ n : ℕ, 1 ≤ n ∧ ∃ k : ℕ, recipCyclotomicCoeff (m * (s * n + t)) k = z}

theorem recipCyclotomicCoeffArithProgRange_def (m s t : ℕ) :
    recipCyclotomicCoeffArithProgRange m s t =
      {z : ℤ | ∃ n : ℕ, 1 ≤ n ∧ ∃ k : ℕ, recipCyclotomicCoeff (m * (s * n + t)) k = z} := by rfl

@[simp, grind =]
theorem mem_recipCyclotomicCoeffArithProgRange_iff {m s t : ℕ} {z : ℤ} :
    z ∈ recipCyclotomicCoeffArithProgRange m s t ↔
      ∃ n : ℕ, 1 ≤ n ∧ ∃ k : ℕ, recipCyclotomicCoeff (m * (s * n + t)) k = z := by rfl

/-- If `1 ≤ b` and every prime factor of `b` divides `a`, then `Φ_a(X^b) = Φ_{a b}(X)`. -/
theorem cyclotomic_expand_of_primeFactors_subset {a b : ℕ} (hb : 1 ≤ b)
    (hsub : b.primeFactors ⊆ a.primeFactors) (R : Type*) [CommRing R] :
    Polynomial.expand R b (Polynomial.cyclotomic a R) = Polynomial.cyclotomic (a * b) R := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    rcases eq_or_lt_of_le hb with rfl | hb1
    · simp
    · set p := b.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpb : p ∣ b := Nat.minFac_dvd b
      set b' := b / p
      have hb_eq : p * b' = b := Nat.mul_div_cancel' hpb
      have hb'1 : 1 ≤ b' := by
        have hb'_pos : 0 < b' := Nat.div_pos (Nat.le_of_dvd (by omega) hpb) hp.pos
        omega
      have hb'_lt : b' < b := Nat.div_lt_self (by omega) hp.one_lt
      have hp_mem_b : p ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpb, by omega⟩
      have hp_mem_a : p ∈ a.primeFactors := hsub hp_mem_b
      have hpa : p ∣ a := (Nat.mem_primeFactors.mp hp_mem_a).2.1
      have hb'_sub : b'.primeFactors ⊆ a.primeFactors :=
        (Nat.primeFactors_mono ⟨p, by rw [mul_comm, hb_eq]⟩ (by omega)).trans hsub
      rw [← hb_eq, Polynomial.expand_mul, ih b' hb'_lt hb'1 hb'_sub,
        Polynomial.cyclotomic_expand_eq_cyclotomic hp (dvd_mul_of_dvd_left hpa b') R,
        show a * b' * p = a * (p * b') by ring]

private lemma coe_expand_polynomial {R : Type*} [CommRing R] {b : ℕ} (hb : b ≠ 0) (p : R[X]) :
    ((Polynomial.expand R b p : R[X]) : PowerSeries R) =
      PowerSeries.expand b hb (p : PowerSeries R) := by
  ext n
  rw [Polynomial.coeff_coe, Polynomial.coeff_expand (Nat.pos_of_ne_zero hb),
    PowerSeries.coeff_expand]
  by_cases hdvd : b ∣ n <;> simp [hdvd]

private lemma expand_recipCyclotomicSeries_of_primeFactors_subset {a b : ℕ} (hb : 1 ≤ b)
    (hsub : b.primeFactors ⊆ a.primeFactors) (R : Type*) [CommRing R] :
    PowerSeries.expand b (by omega) (recipCyclotomicSeries a R) =
      recipCyclotomicSeries (a * b) R := by
  have hmul :
      ((Polynomial.cyclotomic (a * b) R : R[X]) : PowerSeries R) *
          PowerSeries.expand b (by omega) (recipCyclotomicSeries a R) = 1 := by
    rw [← cyclotomic_expand_of_primeFactors_subset hb hsub R,
      coe_expand_polynomial (by omega), ← map_mul, cyclotomic_mul_recipCyclotomicSeries, map_one]
  calc
    PowerSeries.expand b (by omega) (recipCyclotomicSeries a R)
        = recipCyclotomicSeries (a * b) R *
            (((Polynomial.cyclotomic (a * b) R : R[X]) : PowerSeries R) *
              PowerSeries.expand b (by omega) (recipCyclotomicSeries a R)) := by
          rw [← mul_assoc, recipCyclotomicSeries_mul_cyclotomic, one_mul]
    _ = recipCyclotomicSeries (a * b) R := by rw [hmul, mul_one]

/-- If `1 ≤ b` and every prime factor of `b` divides `a`, then `a(a b, b k) = a(a, k)`. -/
theorem cyclotomicCoeff_mul_of_primeFactors_subset {a b : ℕ} (hb : 1 ≤ b)
    (hsub : b.primeFactors ⊆ a.primeFactors) (k : ℕ) :
    cyclotomicCoeff (a * b) (b * k) = cyclotomicCoeff a k := by
  rw [cyclotomicCoeff_def, cyclotomicCoeff_def,
    ← cyclotomic_expand_of_primeFactors_subset hb hsub ℤ,
    Polynomial.coeff_expand_mul' (by omega)]

/-- If `1 ≤ b` and every prime factor of `b` divides `a`, then `c(a b, b k) = c(a, k)`. -/
theorem recipCyclotomicCoeff_mul_of_primeFactors_subset {a b : ℕ} (hb : 1 ≤ b)
    (hsub : b.primeFactors ⊆ a.primeFactors) (k : ℕ) :
    recipCyclotomicCoeff (a * b) (b * k) = recipCyclotomicCoeff a k := by
  rw [recipCyclotomicCoeff_def, recipCyclotomicCoeff_def,
    ← expand_recipCyclotomicSeries_of_primeFactors_subset hb hsub ℤ,
    PowerSeries.coeff_expand_mul]

private lemma radical_div_spec {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ m / UniqueFactorizationMonoid.radical m ∧
      UniqueFactorizationMonoid.radical m * (m / UniqueFactorizationMonoid.radical m) = m ∧
      (m / UniqueFactorizationMonoid.radical m).primeFactors ⊆
        (UniqueFactorizationMonoid.radical m).primeFactors := by
  have hrad_dvd : UniqueFactorizationMonoid.radical m ∣ m :=
    UniqueFactorizationMonoid.radical_dvd_self
  have hrad_pos : 0 < UniqueFactorizationMonoid.radical m := Nat.radical_pos m
  have hmul :
      UniqueFactorizationMonoid.radical m * (m / UniqueFactorizationMonoid.radical m) = m :=
    Nat.mul_div_cancel' hrad_dvd
  have hq_pos : 1 ≤ m / UniqueFactorizationMonoid.radical m :=
    Nat.div_pos (Nat.le_of_dvd hm hrad_dvd) hrad_pos
  have hsub :
      (m / UniqueFactorizationMonoid.radical m).primeFactors ⊆
        (UniqueFactorizationMonoid.radical m).primeFactors := by
    rw [Nat.primeFactors_radical]
    exact Nat.primeFactors_mono ⟨UniqueFactorizationMonoid.radical m, by rw [mul_comm, hmul]⟩
      (by omega)
  exact ⟨hq_pos, hmul, hsub⟩

private lemma mulRange_eq_radical_of_expand {F : ℕ → ℕ → ℤ}
    (hF : ∀ {a b : ℕ}, 1 ≤ b → b.primeFactors ⊆ a.primeFactors → ∀ k, F (a * b) (b * k) = F a k)
    {m : ℕ} (hm : 1 ≤ m) :
    {z : ℤ | ∃ n : ℕ, 1 ≤ n ∧ ∃ k : ℕ, F (m * n) k = z} =
      {z : ℤ | ∃ n : ℕ, 1 ≤ n ∧ ∃ k : ℕ, F (UniqueFactorizationMonoid.radical m * n) k = z} := by
  obtain ⟨hq1, hmul, hsub⟩ := radical_div_spec hm
  set κ := UniqueFactorizationMonoid.radical m
  set q := m / κ
  ext z
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨n, hn, k, h⟩ ↦ ⟨q * n, Nat.mul_pos hq1 hn, k, by rwa [← mul_assoc, hmul]⟩, ?_⟩
  rintro ⟨n, hn, k, rfl⟩
  have hκ_pos : 0 < κ := Nat.radical_pos m
  have hsub_n : q.primeFactors ⊆ (κ * n).primeFactors :=
    hsub.trans (Nat.primeFactors_mono (dvd_mul_right κ n) (by positivity))
  exact ⟨n, hn, q * k, by rw [← hmul, show κ * q * n = (κ * n) * q by ring, hF hq1 hsub_n k]⟩

private lemma arithProgRange_radical_subset_of_expand {F : ℕ → ℕ → ℤ}
    (hF : ∀ {a b : ℕ}, 1 ≤ b → b.primeFactors ⊆ a.primeFactors → ∀ k, F (a * b) (b * k) = F a k)
    {m : ℕ} (hm : 1 ≤ m) (s t : ℕ) :
    {z : ℤ | ∃ n : ℕ, 1 ≤ n ∧ ∃ k : ℕ, F (UniqueFactorizationMonoid.radical m * (s * n + t)) k = z}
      ⊆ {z : ℤ | ∃ n : ℕ, 1 ≤ n ∧ ∃ k : ℕ, F (m * (s * n + t)) k = z} := by
  obtain ⟨hq1, hmul, hsub⟩ := radical_div_spec hm
  set κ := UniqueFactorizationMonoid.radical m
  set q := m / κ
  rintro z ⟨n, hn, k, rfl⟩
  rcases eq_or_ne (s * n + t) 0 with hu0 | hu0
  · exact ⟨n, hn, k, by simp [hu0]⟩
  · have hsub_u : q.primeFactors ⊆ (κ * (s * n + t)).primeFactors :=
      hsub.trans
        (Nat.primeFactors_mono (dvd_mul_right κ _) (mul_ne_zero (Nat.radical_pos m).ne' hu0))
    exact ⟨n, hn, q * k,
      by rw [← hmul, show κ * q * (s * n + t) = (κ * (s * n + t)) * q by ring, hF hq1 hsub_u k]⟩

/-- For `1 ≤ m`, the cyclotomic coefficient value set `S(m)` coincides with `S(κ(m))`, where
`κ(m) = UniqueFactorizationMonoid.radical m` is the squarefree kernel of `m`. -/
theorem cyclotomicCoeffMulRange_eq_radical {m : ℕ} (hm : 1 ≤ m) :
    cyclotomicCoeffMulRange m = cyclotomicCoeffMulRange (UniqueFactorizationMonoid.radical m) :=
  mulRange_eq_radical_of_expand cyclotomicCoeff_mul_of_primeFactors_subset hm

/-- For `1 ≤ m`, the reciprocal cyclotomic coefficient value set `R(m)` coincides with `R(κ(m))`,
where `κ(m) = UniqueFactorizationMonoid.radical m` is the squarefree kernel of `m`. -/
theorem recipCyclotomicCoeffMulRange_eq_radical {m : ℕ} (hm : 1 ≤ m) :
    recipCyclotomicCoeffMulRange m =
      recipCyclotomicCoeffMulRange (UniqueFactorizationMonoid.radical m) :=
  mulRange_eq_radical_of_expand recipCyclotomicCoeff_mul_of_primeFactors_subset hm

/-- For `1 ≤ m`, every value in `S(κ(m); s, t)` also belongs to `S(m; s, t)`. -/
theorem cyclotomicCoeffArithProgRange_radical_subset {m s t : ℕ} (hm : 1 ≤ m) :
    cyclotomicCoeffArithProgRange (UniqueFactorizationMonoid.radical m) s t ⊆
      cyclotomicCoeffArithProgRange m s t :=
  arithProgRange_radical_subset_of_expand cyclotomicCoeff_mul_of_primeFactors_subset hm s t

/-- For `1 ≤ m`, every value in `R(κ(m); s, t)` also belongs to `R(m; s, t)`. -/
theorem recipCyclotomicCoeffArithProgRange_radical_subset {m s t : ℕ} (hm : 1 ≤ m) :
    recipCyclotomicCoeffArithProgRange (UniqueFactorizationMonoid.radical m) s t ⊆
      recipCyclotomicCoeffArithProgRange m s t :=
  arithProgRange_radical_subset_of_expand recipCyclotomicCoeff_mul_of_primeFactors_subset hm s t

private lemma exists_arithProg_mul_of_modEq_one {p s t n : ℕ} (hp : 1 ≤ p) (hps : p ≡ 1 [MOD s])
    (hn : 1 ≤ n) :
    ∃ n' : ℕ, 1 ≤ n' ∧ p * (s * n + t) = s * n' + t := by
  rcases eq_or_ne s 0 with rfl | hs0
  · have hp1 : p = 1 := by simpa [Nat.ModEq] using hps
    exact ⟨n, hn, by simp [hp1]⟩
  · obtain ⟨d, hd⟩ : s ∣ p - 1 := (Nat.modEq_iff_dvd' hp).mp hps.symm
    have hp_eq : p = s * d + 1 := by omega
    refine ⟨p * n + d * t, ?_, ?_⟩
    · have hpn : 1 ≤ p * n := Nat.mul_pos hp hn
      omega
    · calc
        p * (s * n + t) = p * (s * n) + (s * d + 1) * t := by
          rw [mul_add, ← hp_eq]
        _ = s * (p * n + d * t) + t := by ring

/-- If `1 ≤ p` and `p ≡ 1 [MOD s]`, then `S(m p; s, t) ⊆ S(m; s, t)`. -/
theorem cyclotomicCoeffArithProgRange_mul_subset_of_modEq_one {m p s t : ℕ} (hp : 1 ≤ p)
    (hps : p ≡ 1 [MOD s]) :
    cyclotomicCoeffArithProgRange (m * p) s t ⊆ cyclotomicCoeffArithProgRange m s t := by
  rintro z ⟨n, hn, k, rfl⟩
  obtain ⟨n', hn', hmul⟩ := exists_arithProg_mul_of_modEq_one hp hps hn
  exact ⟨n', hn', k, by rw [mul_assoc, hmul]⟩

/-- If `1 ≤ p` and `p ≡ 1 [MOD s]`, then `R(m p; s, t) ⊆ R(m; s, t)`. -/
theorem recipCyclotomicCoeffArithProgRange_mul_subset_of_modEq_one {m p s t : ℕ} (hp : 1 ≤ p)
    (hps : p ≡ 1 [MOD s]) :
    recipCyclotomicCoeffArithProgRange (m * p) s t ⊆ recipCyclotomicCoeffArithProgRange m s t := by
  rintro z ⟨n, hn, k, rfl⟩
  obtain ⟨n', hn', hmul⟩ := exists_arithProg_mul_of_modEq_one hp hps hn
  exact ⟨n', hn', k, by rw [mul_assoc, hmul]⟩

/-! ### Möbius unit factorization and congruence modulo `X ^ B` -/

private lemma isUnit_one_sub_X_pow {d : ℕ} (hd : 1 ≤ d) (R : Type*) [CommRing R] :
    IsUnit (1 - (PowerSeries.X : PowerSeries R) ^ d) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simp [Nat.ne_of_gt hd]

/-- The unit in `(PowerSeries R)ˣ` equal to `1 - X ^ d` for `1 ≤ d` and `1` for `d = 0`. -/
noncomputable def oneSubXPowUnit (d : ℕ) (R : Type*) [CommRing R] : (PowerSeries R)ˣ :=
  if hd : 1 ≤ d then (isUnit_one_sub_X_pow hd R).unit else 1

@[simp, grind =]
theorem oneSubXPowUnit_zero (R : Type*) [CommRing R] :
    oneSubXPowUnit 0 R = 1 := by
  simp [oneSubXPowUnit]

@[simp, grind =]
theorem val_oneSubXPowUnit {d : ℕ} (hd : 1 ≤ d) (R : Type*) [CommRing R] :
    ((oneSubXPowUnit d R : (PowerSeries R)ˣ) : PowerSeries R) =
      1 - (PowerSeries.X : PowerSeries R) ^ d := by
  rw [oneSubXPowUnit, dite_eq_left hd]
  exact (isUnit_one_sub_X_pow hd R).unit_spec

theorem oneSubXPowUnit_def (d : ℕ) (R : Type*) [CommRing R] :
    ((oneSubXPowUnit d R : (PowerSeries R)ˣ) : PowerSeries R) =
      if 1 ≤ d then 1 - (PowerSeries.X : PowerSeries R) ^ d else 1 := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp
  · rw [ite_eq_left (by omega : 1 ≤ d), val_oneSubXPowUnit (by omega)]

private noncomputable def signedCyclotomicUnit (d : ℕ) (R : Type*) [CommRing R] :
    (PowerSeries R)ˣ :=
  if d = 1 then oneSubXPowUnit 1 R else cyclotomicPowerSeriesUnit d R

private lemma prod_signedCyclotomicUnit_eq_oneSubXPowUnit {n : ℕ} (hn : 0 < n) (R : Type*)
    [CommRing R] :
    ∏ d ∈ n.divisors, signedCyclotomicUnit d R = oneSubXPowUnit n R := by
  apply Units.ext
  change (Units.coeHom (PowerSeries R)) (∏ d ∈ n.divisors, signedCyclotomicUnit d R) =
    ((oneSubXPowUnit n R : (PowerSeries R)ˣ) : PowerSeries R)
  have h1 : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr hn.ne'
  rw [map_prod, val_oneSubXPowUnit hn, ← Finset.mul_prod_erase n.divisors _ h1]
  have hrest :
      ∏ d ∈ n.divisors.erase 1, (Units.coeHom (PowerSeries R)) (signedCyclotomicUnit d R) =
        ∏ d ∈ n.divisors.erase 1, ((Polynomial.cyclotomic d R : R[X]) : PowerSeries R) :=
    Finset.prod_congr rfl fun d hd ↦ by simp [signedCyclotomicUnit, (Finset.mem_erase.mp hd).1]
  have hcoe_prod : ∀ s : Finset ℕ,
      (((∏ d ∈ s, Polynomial.cyclotomic d R : R[X])) : PowerSeries R) =
        ∏ d ∈ s, ((Polynomial.cyclotomic d R : R[X]) : PowerSeries R) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.prod_insert ha, Polynomial.coe_mul, ih, Finset.prod_insert ha]
  have hpoly :
      (((Polynomial.X : R[X]) - 1 : R[X]) : PowerSeries R) *
          ∏ d ∈ n.divisors.erase 1, ((Polynomial.cyclotomic d R : R[X]) : PowerSeries R) =
        (PowerSeries.X : PowerSeries R) ^ n - 1 := by
    have hp := congrArg (fun p : R[X] ↦ (p : PowerSeries R))
      (Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn R)
    rw [← Finset.mul_prod_erase n.divisors _ h1, Polynomial.cyclotomic_one,
      Polynomial.coe_mul, hcoe_prod] at hp
    simpa [Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_X, Polynomial.coe_one] using hp
  simp only [Units.coeHom_apply, signedCyclotomicUnit, ↓reduceIte, val_oneSubXPowUnit le_rfl,
    pow_one]
  rw [show (∏ d ∈ n.divisors.erase 1,
      ((if d = 1 then oneSubXPowUnit 1 R else cyclotomicPowerSeriesUnit d R : (PowerSeries R)ˣ) :
        PowerSeries R)) =
      ∏ d ∈ n.divisors.erase 1, ((Polynomial.cyclotomic d R : R[X]) : PowerSeries R) from hrest]
  simp only [Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_one] at hpoly
  linear_combination -hpoly

/-- For `2 ≤ n`, `cyclotomicPowerSeriesUnit n R` factors in `(PowerSeries R)ˣ` as the Möbius product
`∏_{d ∣ n} (1 - X ^ d)^{μ(n / d)}`. -/
theorem cyclotomicPowerSeriesUnit_eq_prod_moebius {n : ℕ} (hn : 2 ≤ n) (R : Type*) [CommRing R] :
    cyclotomicPowerSeriesUnit n R =
      ∏ d ∈ n.divisors, oneSubXPowUnit d R ^ (ArithmeticFunction.moebius (n / d)) := by
  have hall : ∀ m > 0, ∏ d ∈ m.divisors, signedCyclotomicUnit d R = oneSubXPowUnit m R :=
    fun m hm ↦ prod_signedCyclotomicUnit_eq_oneSubXPowUnit hm R
  have hmoeb := (ArithmeticFunction.prod_eq_iff_prod_pow_moebius_eq.mp hall) n (by omega)
  rw [Nat.prod_divisorsAntidiagonal'
    (fun a b ↦ oneSubXPowUnit b R ^ (ArithmeticFunction.moebius a))] at hmoeb
  simpa [signedCyclotomicUnit, show n ≠ 1 by omega] using hmoeb.symm

/-- For `2 ≤ n`, `(cyclotomicPowerSeriesUnit n R)⁻¹` factors in `(PowerSeries R)ˣ` as
`∏_{d ∣ n} (1 - X ^ d)^{-μ(n / d)}`. -/
theorem inv_cyclotomicPowerSeriesUnit_eq_prod_moebius {n : ℕ} (hn : 2 ≤ n) (R : Type*)
    [CommRing R] :
    (cyclotomicPowerSeriesUnit n R)⁻¹ =
      ∏ d ∈ n.divisors, oneSubXPowUnit d R ^ (-ArithmeticFunction.moebius (n / d)) := by
  rw [cyclotomicPowerSeriesUnit_eq_prod_moebius hn R, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun d _ ↦ (zpow_neg _ _).symm

/-- Modulo `X ^ B`, the unit `oneSubXPowUnit d R` maps to `1` whenever `B ≤ d`. -/
theorem map_mk_span_X_pow_oneSubXPowUnit_of_le {R : Type*} [CommRing R] {B d : ℕ} (hBd : B ≤ d) :
    Units.map (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries R) ^ B})).toMonoidHom
        (oneSubXPowUnit d R) = 1 := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp
  · apply Units.ext
    change Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries R) ^ B})
      ((oneSubXPowUnit d R : (PowerSeries R)ˣ) : PowerSeries R) = 1
    rw [val_oneSubXPowUnit (Nat.pos_of_ne_zero hd0), map_sub, map_one,
      Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_span_singleton.mpr (pow_dvd_pow (PowerSeries.X : PowerSeries R) hBd)),
      sub_zero]

/-- For `2 ≤ n`, reducing `cyclotomicPowerSeriesUnit n R` modulo `X ^ B` drops all divisor factors
with `B ≤ d`. -/
theorem map_mk_span_X_pow_cyclotomicPowerSeriesUnit {n B : ℕ} (hn : 2 ≤ n) (R : Type*)
    [CommRing R] :
    Units.map (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries R) ^ B})).toMonoidHom
        (cyclotomicPowerSeriesUnit n R) =
      ∏ d ∈ n.divisors with d < B,
        Units.map (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries R) ^ B})).toMonoidHom
          (oneSubXPowUnit d R) ^ (ArithmeticFunction.moebius (n / d)) := by
  rw [cyclotomicPowerSeriesUnit_eq_prod_moebius hn R, map_prod]
  simp_rw [map_zpow]
  symm
  refine Finset.prod_subset (Finset.filter_subset (· < B) n.divisors) fun d hd hnot ↦ ?_
  rw [map_mk_span_X_pow_oneSubXPowUnit_of_le (by simp_all), one_zpow]

/-- For `2 ≤ n`, reducing `(cyclotomicPowerSeriesUnit n R)⁻¹` modulo `X ^ B` drops all divisor
factors with `B ≤ d`. -/
theorem map_mk_span_X_pow_inv_cyclotomicPowerSeriesUnit {n B : ℕ} (hn : 2 ≤ n) (R : Type*)
    [CommRing R] :
    Units.map (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries R) ^ B})).toMonoidHom
        (cyclotomicPowerSeriesUnit n R)⁻¹ =
      ∏ d ∈ n.divisors with d < B,
        Units.map (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries R) ^ B})).toMonoidHom
          (oneSubXPowUnit d R) ^ (-ArithmeticFunction.moebius (n / d)) := by
  rw [inv_cyclotomicPowerSeriesUnit_eq_prod_moebius hn R, map_prod]
  simp_rw [map_zpow]
  symm
  refine Finset.prod_subset (Finset.filter_subset (· < B) n.divisors) fun d hd hnot ↦ ?_
  rw [map_mk_span_X_pow_oneSubXPowUnit_of_le (by simp_all), one_zpow]

/-! ### Two smallest prime divisors, low-degree expansion, and `m = 6` parity witness -/

/-- Every squarefree integer `m > 1` with `μ(m) = 1` admits two smallest prime divisors
`q₃ < q₄`. -/
theorem exists_two_minPrime_of_moebius_eq_one {m : ℕ} (hm1 : 1 < m) (hsq : Squarefree m)
    (hmu : ArithmeticFunction.moebius m = 1) :
    ∃ q₃ q₄ : ℕ,
      q₃.Prime ∧ q₄.Prime ∧ q₃ ∣ m ∧ q₄ ∣ m ∧ q₃ < q₄ ∧
        (∀ p : ℕ, p.Prime → p ∣ m → q₃ ≤ p) ∧
        (∀ p : ℕ, p.Prime → p ∣ m → q₃ < p → q₄ ≤ p) := by
  set q₃ := m.minFac
  have hq₃ : q₃.Prime := Nat.minFac_prime hm1.ne'
  have hq₃m : q₃ ∣ m := Nat.minFac_dvd m
  set m' := m / q₃
  have hm_eq : q₃ * m' = m := Nat.mul_div_cancel' hq₃m
  have hm'_pos : 0 < m' := Nat.div_pos (Nat.le_of_dvd (by omega) hq₃m) hq₃.pos
  have hm'1 : 1 < m' := by
    by_contra hnot
    have hm'_eq_one : m' = 1 := by omega
    have hm_prime : m.Prime := by
      rw [← hm_eq, hm'_eq_one, mul_one]
      exact hq₃
    have hmu_neg : ArithmeticFunction.moebius m = -1 :=
      ArithmeticFunction.moebius_apply_prime hm_prime
    omega
  set q₄ := m'.minFac
  have hq₄ : q₄.Prime := Nat.minFac_prime hm'1.ne'
  have hq₄m' : q₄ ∣ m' := Nat.minFac_dvd m'
  have hq₄m : q₄ ∣ m := dvd_trans hq₄m' ⟨q₃, by rw [mul_comm, hm_eq]⟩
  have hcop : q₃.Coprime m' := (Nat.squarefree_mul_iff.mp (hm_eq.symm ▸ hsq)).1
  have hq_ne : q₃ ≠ q₄ := fun heq ↦ (hq₃.coprime_iff_not_dvd.mp hcop) (heq ▸ hq₄m')
  refine ⟨q₃, q₄, hq₃, hq₄, hq₃m, hq₄m,
    lt_of_le_of_ne (Nat.minFac_le_of_dvd hq₄.two_le hq₄m) hq_ne,
    fun p hp hpm ↦ Nat.minFac_le_of_dvd hp.two_le hpm, fun p hp hpm hlt ↦ ?_⟩
  rcases hp.dvd_mul.mp (hm_eq.symm ▸ hpm) with hpq₃ | hpm'
  · rcases (Nat.dvd_prime hq₃).mp hpq₃ with rfl | rfl
    · exact absurd hp Nat.not_prime_one
    · exact absurd hlt (lt_irrefl _)
  · exact Nat.minFac_le_of_dvd hp.two_le hpm'

private lemma filter_divisors_lt_sndMinPrime_add_two {m q₃ q₄ : ℕ} (hm1 : 1 < m)
    (hsq : Squarefree m) (hq₃ : q₃.Prime) (hq₄ : q₄.Prime) (hq₃m : q₃ ∣ m) (hq₄m : q₄ ∣ m)
    (hqlt : q₃ < q₄) (hmin₃ : ∀ p : ℕ, p.Prime → p ∣ m → q₃ ≤ p)
    (hmin₄ : ∀ p : ℕ, p.Prime → p ∣ m → q₃ < p → q₄ ≤ p) :
    {d ∈ m.divisors | d < q₄ + 2} = ({1, q₃, q₄} : Finset ℕ) := by
  have hq₃2 : 2 ≤ q₃ := hq₃.two_le
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨⟨hdm, _⟩, hdlt⟩
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdm (by omega)
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd_pos) with rfl | hd1
    · left; rfl
    · right
      set p := d.minFac
      have hp : p.Prime := Nat.minFac_prime hd1.ne'
      have hpd : p ∣ d := Nat.minFac_dvd d
      have hpm : p ∣ m := dvd_trans hpd hdm
      set r := d / p
      have hd_eq : p * r = d := Nat.mul_div_cancel' hpd
      have hr_pos : 0 < r := Nat.div_pos (Nat.le_of_dvd hd_pos hpd) hp.pos
      have hr_eq_one : r = 1 := by
        by_contra hr_ne
        have hr1 : 1 < r := by omega
        set r' := r.minFac
        have hr' : r'.Prime := Nat.minFac_prime hr1.ne'
        have hr'r : r' ∣ r := Nat.minFac_dvd r
        have hr'd : r' ∣ d := dvd_trans hr'r ⟨p, by rw [mul_comm, hd_eq]⟩
        have hcop_pr : p.Coprime r :=
          (Nat.squarefree_mul_iff.mp (hd_eq.symm ▸ hsq.squarefree_of_dvd hdm)).1
        have hpr'_ne : p ≠ r' := fun heq ↦ (hp.coprime_iff_not_dvd.mp hcop_pr) (heq ▸ hr'r)
        have hp_lt_r' : p < r' := lt_of_le_of_ne (Nat.minFac_le_of_dvd hr'.two_le hr'd) hpr'_ne
        have hq₃_le_p : q₃ ≤ p := hmin₃ p hp hpm
        have hq₄_le_r' : q₄ ≤ r' :=
          hmin₄ r' hr' (dvd_trans hr'd hdm) (lt_of_le_of_lt hq₃_le_p hp_lt_r')
        have hprod_ge : 2 * q₄ ≤ d := calc
          2 * q₄ ≤ p * r' := Nat.mul_le_mul (hq₃2.trans hq₃_le_p) hq₄_le_r'
          _ ≤ p * r := Nat.mul_le_mul_left p (Nat.le_of_dvd hr_pos hr'r)
          _ = d := hd_eq
        omega
      have hd_prime : d.Prime := by rw [← hd_eq, hr_eq_one, mul_one]; exact hp
      rcases eq_or_lt_of_le (hmin₃ d hd_prime hdm) with rfl | hq₃_lt_d
      · left; rfl
      · rcases eq_or_lt_of_le (hmin₄ d hd_prime hdm hq₃_lt_d) with rfl | hq₄_lt_d
        · right; rfl
        · exfalso
          rcases hq₄.eq_two_or_odd with rfl | hq₄_odd
          · omega
          · rcases hd_prime.eq_two_or_odd with rfl | hd_odd <;> omega
  · rcases h with rfl | rfl | rfl
    · exact ⟨⟨one_dvd m, by omega⟩, by omega⟩
    · exact ⟨⟨hq₃m, by omega⟩, by omega⟩
    · exact ⟨⟨hq₄m, by omega⟩, by omega⟩

private lemma moebius_div_of_squarefree {m d : ℕ} (hsq : Squarefree m)
    (hmu : ArithmeticFunction.moebius m = 1) (hd : d ∣ m) :
    ArithmeticFunction.moebius (m / d) = ArithmeticFunction.moebius d := by
  have hm_eq : d * (m / d) = m := Nat.mul_div_cancel' hd
  obtain ⟨hcop, hsq_d, _⟩ := Nat.squarefree_mul_iff.mp (hm_eq.symm ▸ hsq)
  have hmul :
      ArithmeticFunction.moebius d * ArithmeticFunction.moebius (m / d) = 1 := by
    rw [← ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop, hm_eq, hmu]
  calc
    ArithmeticFunction.moebius (m / d)
        = ArithmeticFunction.moebius d ^ 2 * ArithmeticFunction.moebius (m / d) := by
          rw [ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq_d, one_mul]
    _ = ArithmeticFunction.moebius d *
          (ArithmeticFunction.moebius d * ArithmeticFunction.moebius (m / d)) := by ring
    _ = ArithmeticFunction.moebius d := by rw [hmul, mul_one]

/-- Let `m > 1` be squarefree with `μ(m) = 1` and smallest two prime divisors `q₃ < q₄`. For every
`k < q₄ + 2`, the reciprocal cyclotomic coefficient `c(m, k)` coincides with the `k`-th coefficient
of `(∑_{i < q₃} X^i) - X^{q₄} - X^{q₄ + 1}`. -/
theorem recipCyclotomicCoeff_eq_coeff_of_lt_sndMinPrime_add_two {m q₃ q₄ k : ℕ} (hm1 : 1 < m)
    (hsq : Squarefree m) (hmu : ArithmeticFunction.moebius m = 1) (hq₃ : q₃.Prime)
    (hq₄ : q₄.Prime) (hq₃m : q₃ ∣ m) (hq₄m : q₄ ∣ m) (hqlt : q₃ < q₄)
    (hmin₃ : ∀ p : ℕ, p.Prime → p ∣ m → q₃ ≤ p)
    (hmin₄ : ∀ p : ℕ, p.Prime → p ∣ m → q₃ < p → q₄ ≤ p) (hk : k < q₄ + 2) :
    recipCyclotomicCoeff m k =
      (((∑ i ∈ Finset.range q₃, X ^ i) - X ^ q₄ - X ^ (q₄ + 1) : ℤ[X])).coeff k := by
  have hunit := map_mk_span_X_pow_inv_cyclotomicPowerSeriesUnit (B := q₄ + 2) (by omega : 2 ≤ m) ℤ
  rw [filter_divisors_lt_sndMinPrime_add_two hm1 hsq hq₃ hq₄ hq₃m hq₄m hqlt hmin₃ hmin₄] at hunit
  have h1_notMem : (1 : ℕ) ∉ ({q₃, q₄} : Finset ℕ) := by
    simp [hq₃.ne_one.symm, hq₄.ne_one.symm]
  have hq_notMem : q₃ ∉ ({q₄} : Finset ℕ) := by simp [hqlt.ne]
  rw [Finset.prod_insert h1_notMem, Finset.prod_insert hq_notMem, Finset.prod_singleton] at hunit
  have hmu1 : ArithmeticFunction.moebius (m / 1) = 1 := by simpa using hmu
  have hmu3 : ArithmeticFunction.moebius (m / q₃) = -1 := by
    rw [moebius_div_of_squarefree hsq hmu hq₃m, ArithmeticFunction.moebius_apply_prime hq₃]
  have hmu4 : ArithmeticFunction.moebius (m / q₄) = -1 := by
    rw [moebius_div_of_squarefree hsq hmu hq₄m, ArithmeticFunction.moebius_apply_prime hq₄]
  rw [hmu1, hmu3, hmu4, neg_neg, zpow_neg_one, zpow_one, zpow_one, ← mul_assoc, ← map_inv,
    ← map_mul, ← map_mul] at hunit
  let I : Ideal (PowerSeries ℤ) := Ideal.span {(PowerSeries.X : PowerSeries ℤ) ^ (q₄ + 2)}
  let π : PowerSeries ℤ →+* PowerSeries ℤ ⧸ I := Ideal.Quotient.mk I
  have hval :
      π (recipCyclotomicSeries m ℤ) =
        π ((((oneSubXPowUnit 1 ℤ)⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
            (1 - (PowerSeries.X : PowerSeries ℤ) ^ q₃) *
            (1 - (PowerSeries.X : PowerSeries ℤ) ^ q₄)) := by
    have hv := congrArg Units.val hunit
    simpa only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      ← recipCyclotomicSeries_def, Units.val_mul, val_oneSubXPowUnit hq₃.pos,
      val_oneSubXPowUnit hq₄.pos, I, π] using hv
  set S : ℤ[X] := ∑ i ∈ Finset.range q₃, X ^ i
  have hgeom :
      (((oneSubXPowUnit 1 ℤ)⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
          (1 - (PowerSeries.X : PowerSeries ℤ) ^ q₃) =
        (S : PowerSeries ℤ) := by
    have hmul_poly : (1 - X) * S = (1 - X ^ q₃ : ℤ[X]) := by
      have hg := geom_sum_mul (X : ℤ[X]) q₃
      calc
        (1 - X) * S = -(S * (X - 1)) := by ring
        _ = -(X ^ q₃ - 1) := by rw [hg]
        _ = 1 - X ^ q₃ := by ring
    have hmul_ps :
        ((oneSubXPowUnit 1 ℤ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) * (S : PowerSeries ℤ) =
          1 - (PowerSeries.X : PowerSeries ℤ) ^ q₃ := by
      rw [val_oneSubXPowUnit le_rfl, pow_one]
      simpa [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_X,
        Polynomial.coe_one] using congrArg (fun p : ℤ[X] ↦ (p : PowerSeries ℤ)) hmul_poly
    rw [← hmul_ps, ← mul_assoc, Units.inv_mul, one_mul]
  rw [hgeom] at hval
  have hprod_ps :
      (S : PowerSeries ℤ) * (1 - (PowerSeries.X : PowerSeries ℤ) ^ q₄) =
        (((S * (1 - X ^ q₄) : ℤ[X])) : PowerSeries ℤ) := by
    simp [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_X,
      Polynomial.coe_one]
  rw [hprod_ps] at hval
  have hcoeff_eq := (mk_span_X_pow_eq_iff (q₄ + 2) _ _).mp hval k hk
  rw [← recipCyclotomicCoeff_def, Polynomial.coeff_coe] at hcoeff_eq
  rw [hcoeff_eq]
  have hS_coeff : ∀ j : ℕ, S.coeff j = if j < q₃ then 1 else 0 := fun j ↦ by
    simp [S, Polynomial.coeff_X_pow]
  have hmul_S : S * (1 - X ^ q₄) = S - S * X ^ q₄ := by ring
  rw [hmul_S, Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_sub,
    Polynomial.coeff_mul_X_pow', Polynomial.coeff_X_pow, Polynomial.coeff_X_pow, hS_coeff]
  have hq₃2 : 2 ≤ q₃ := hq₃.two_le
  rcases (show k < q₄ ∨ k = q₄ ∨ k = q₄ + 1 by omega) with hlt | rfl | rfl
  · simp [hlt.not_ge, hlt.ne, show k ≠ q₄ + 1 by omega]
  · simp [hS_coeff, show 0 < q₃ by omega]
  · simp [hS_coeff, show 1 < q₃ by omega]

private lemma recipCyclotomicCoeff_eq_ite_of_modEq {m q₃ q₄ k b : ℕ} (hm1 : 1 < m)
    (hsq : Squarefree m) (hmu : ArithmeticFunction.moebius m = 1) (hq₃ : q₃.Prime)
    (hq₄ : q₄.Prime) (hq₃m : q₃ ∣ m) (hq₄m : q₄ ∣ m) (hqlt : q₃ < q₄)
    (hmin₃ : ∀ p : ℕ, p.Prime → p ∣ m → q₃ ≤ p)
    (hmin₄ : ∀ p : ℕ, p.Prime → p ∣ m → q₃ < p → q₄ ≤ p) (hk : k ≡ b [MOD m])
    (hb : b < q₄ + 2) :
    recipCyclotomicCoeff m k =
      (if b < q₃ then 1 else 0) - (if b = q₄ then 1 else 0) -
        (if b = q₄ + 1 then 1 else 0) := by
  rw [recipCyclotomicCoeff_eq_of_modEq hk,
    recipCyclotomicCoeff_eq_coeff_of_lt_sndMinPrime_add_two hm1 hsq hmu hq₃ hq₄ hq₃m hq₄m hqlt
      hmin₃ hmin₄ hb]
  simp [Polynomial.coeff_X_pow]

/-- For `1 < m`, every `k ≡ 0 [MOD m]` satisfies `recipCyclotomicCoeff m k = 1`. -/
theorem recipCyclotomicCoeff_eq_one_of_modEq_zero {m k : ℕ} (hm1 : 1 < m) (hk : k ≡ 0 [MOD m]) :
    recipCyclotomicCoeff m k = 1 := by
  rw [recipCyclotomicCoeff_eq_of_modEq hk, recipCyclotomicCoeff_zero_right,
    ite_eq_right (by omega)]

/-- For squarefree `m > 1` with `μ(m) = 1`, every `k ≡ 1 [MOD m]` satisfies
`recipCyclotomicCoeff m k = 1`. -/
theorem recipCyclotomicCoeff_eq_one_of_modEq_one {m k : ℕ} (hm1 : 1 < m) (hsq : Squarefree m)
    (hmu : ArithmeticFunction.moebius m = 1) (hk : k ≡ 1 [MOD m]) :
    recipCyclotomicCoeff m k = 1 := by
  obtain ⟨q₃, q₄, hq₃, hq₄, hq₃m, hq₄m, hqlt, hmin₃, hmin₄⟩ :=
    exists_two_minPrime_of_moebius_eq_one hm1 hsq hmu
  rw [recipCyclotomicCoeff_eq_ite_of_modEq hm1 hsq hmu hq₃ hq₄ hq₃m hq₄m hqlt hmin₃ hmin₄ hk
    (by omega)]
  have hq₃2 : 2 ≤ q₃ := hq₃.two_le
  split_ifs <;> omega

/-- For odd squarefree `m > 1` with `μ(m) = 1`, every `k ≡ 2 [MOD m]` satisfies
`recipCyclotomicCoeff m k = 1`. -/
theorem recipCyclotomicCoeff_eq_one_of_modEq_two_of_odd {m k : ℕ} (hm1 : 1 < m)
    (hsq : Squarefree m) (hmu : ArithmeticFunction.moebius m = 1) (hodd : Odd m)
    (hk : k ≡ 2 [MOD m]) :
    recipCyclotomicCoeff m k = 1 := by
  obtain ⟨q₃, q₄, hq₃, hq₄, hq₃m, hq₄m, hqlt, hmin₃, hmin₄⟩ :=
    exists_two_minPrime_of_moebius_eq_one hm1 hsq hmu
  have hq₃_ne_two : q₃ ≠ 2 := by
    intro h2
    obtain ⟨c, rfl⟩ := h2 ▸ hq₃m
    obtain ⟨r, hr⟩ := hodd
    omega
  have hq₃3 : 3 ≤ q₃ := by have := hq₃.two_le; omega
  rw [recipCyclotomicCoeff_eq_ite_of_modEq hm1 hsq hmu hq₃ hq₄ hq₃m hq₄m hqlt hmin₃ hmin₄ hk
    (by omega)]
  split_ifs <;> omega

/-- For even squarefree `m > 1` with `μ(m) = 1`, every `k ≡ 2 [MOD m]` satisfies
`recipCyclotomicCoeff m k = 0`. -/
theorem recipCyclotomicCoeff_eq_zero_of_modEq_two_of_even {m k : ℕ} (hm1 : 1 < m)
    (hsq : Squarefree m) (hmu : ArithmeticFunction.moebius m = 1) (heven : Even m)
    (hk : k ≡ 2 [MOD m]) :
    recipCyclotomicCoeff m k = 0 := by
  obtain ⟨q₃, q₄, hq₃, hq₄, hq₃m, hq₄m, hqlt, hmin₃, hmin₄⟩ :=
    exists_two_minPrime_of_moebius_eq_one hm1 hsq hmu
  have hq₃_eq : q₃ = 2 := le_antisymm (hmin₃ 2 Nat.prime_two (even_iff_two_dvd.mp heven)) hq₃.two_le
  rw [recipCyclotomicCoeff_eq_ite_of_modEq hm1 hsq hmu hq₃ hq₄ hq₃m hq₄m hqlt hmin₃ hmin₄ hk
    (by omega)]
  split_ifs <;> omega

/-- For squarefree `m > 1` with `μ(m) = 1` and smallest two prime divisors `q₃ < q₄`, every
`k ≡ q₄ [MOD m]` satisfies `recipCyclotomicCoeff m k = -1`. -/
theorem recipCyclotomicCoeff_eq_neg_one_of_modEq_sndMinPrime {m q₃ q₄ k : ℕ} (hm1 : 1 < m)
    (hsq : Squarefree m) (hmu : ArithmeticFunction.moebius m = 1) (hq₃ : q₃.Prime)
    (hq₄ : q₄.Prime) (hq₃m : q₃ ∣ m) (hq₄m : q₄ ∣ m) (hqlt : q₃ < q₄)
    (hmin₃ : ∀ p : ℕ, p.Prime → p ∣ m → q₃ ≤ p)
    (hmin₄ : ∀ p : ℕ, p.Prime → p ∣ m → q₃ < p → q₄ ≤ p) (hk : k ≡ q₄ [MOD m]) :
    recipCyclotomicCoeff m k = -1 := by
  rw [recipCyclotomicCoeff_eq_ite_of_modEq hm1 hsq hmu hq₃ hq₄ hq₃m hq₄m hqlt hmin₃ hmin₄ hk
    (by omega)]
  split_ifs <;> omega

/-- For squarefree `m > 1` with `μ(m) = 1` and smallest two prime divisors `q₃ < q₄`, every
`k ≡ q₄ + 1 [MOD m]` satisfies `recipCyclotomicCoeff m k = -1`. -/
theorem recipCyclotomicCoeff_eq_neg_one_of_modEq_sndMinPrime_add_one {m q₃ q₄ k : ℕ}
    (hm1 : 1 < m) (hsq : Squarefree m) (hmu : ArithmeticFunction.moebius m = 1) (hq₃ : q₃.Prime)
    (hq₄ : q₄.Prime) (hq₃m : q₃ ∣ m) (hq₄m : q₄ ∣ m) (hqlt : q₃ < q₄)
    (hmin₃ : ∀ p : ℕ, p.Prime → p ∣ m → q₃ ≤ p)
    (hmin₄ : ∀ p : ℕ, p.Prime → p ∣ m → q₃ < p → q₄ ≤ p) (hk : k ≡ q₄ + 1 [MOD m]) :
    recipCyclotomicCoeff m k = -1 := by
  rw [recipCyclotomicCoeff_eq_ite_of_modEq hm1 hsq hmu hq₃ hq₄ hq₃m hq₄m hqlt hmin₃ hmin₄ hk
    (by omega)]
  split_ifs <;> omega

/-- At `m = 6`, all hypotheses `1 < 6`, `Squarefree 6`, and `μ(6) = 1` hold, while the degree-`2`
reciprocal cyclotomic Taylor coefficient equals `0` rather than `1`. -/
theorem recipCyclotomicCoeff_six_two_counterexample :
    1 < 6 ∧ Squarefree (6 : ℕ) ∧ ArithmeticFunction.moebius 6 = 1 ∧
      recipCyclotomicCoeff 6 2 = 0 ∧ recipCyclotomicCoeff 6 2 ≠ 1 := by
  have hm1 : 1 < (6 : ℕ) := by decide
  have hsq : Squarefree (6 : ℕ) :=
    Nat.squarefree_mul_iff.mpr ⟨by decide, Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩
  have hmu : ArithmeticFunction.moebius 6 = 1 := by
    rw [show (6 : ℕ) = 2 * 3 from rfl,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide),
      ArithmeticFunction.moebius_apply_prime Nat.prime_two,
      ArithmeticFunction.moebius_apply_prime Nat.prime_three]
    ring
  have hc0 : recipCyclotomicCoeff 6 2 = 0 :=
    recipCyclotomicCoeff_eq_zero_of_modEq_two_of_even hm1 hsq hmu ⟨3, rfl⟩ (Nat.ModEq.refl 2)
  exact ⟨hm1, hsq, hmu, hc0, by omega⟩

end Papers.arxiv_0909_0995
