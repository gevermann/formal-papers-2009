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

public import Papers.arxiv_0909_0995.ReciprocalSeries

import Mathlib.Tactic.Ring
import Papers.arxiv_0909_0995.DirichletPrimes

/-!
# Full Integer Range of Cyclotomic and Reciprocal Cyclotomic Coefficients in Progressions

This module completes the formalization of Pingzhi Yuan's theorem that the cyclotomic polynomial
coefficients $a(n, k)$ and the reciprocal cyclotomic Taylor coefficients $c(n, k)$ attain every
integer value along arithmetic progressions:

1. **Squarefree $\mu = 1$ reduction**: reduces $S(m; s, t)$ and $R(m; s, t)$ to the case where
   $m' > 1$ is squarefree and satisfies $\mu(m') = 1$ by passing to the squarefree kernel and
   adjoining primes $p \equiv 1 \pmod s$.
2. **Auxiliary cofactors $m_1$ and $\bar{m}_1$**: constructs the prime-tuple products
   `Papers.«arxiv-0909.0995».auxFactorNeg` and `Papers.«arxiv-0909.0995».auxFactorPos` with
   prescribed parity-adjusted prime factors $q_1 < q_2$ so that $\mu(m_1) = -1$,
   $\mu(\bar{m}_1) = 1$, and both lie in the residue class $t \pmod s$ while remaining coprime to
   $m$.
3. **Truncated power-series identities and explicit coefficient values**: proves the congruences
   for $\Phi_{m m_1}(X)$ and $1 / \Phi_{m \bar{m}_1}(X)$ modulo $X^{2 p_0}$, deduces the
   coefficient agreement $c(m \bar{m}_1, k) = a(m m_1, k)$ for $k < 2 p_0$, expresses both in
   terms of $c(m, k) - \mu(m) \ell c(m, k - 1)$ for $p_{\ell - 1} \le k < 2 p_0$, and evaluates
   them explicitly at $k = p_{\ell - 1}$, $p_{\ell - 1} + 1$, and $p_{\ell - 1} + q_4$.
4. **Main theorems**: proves `cyclotomicCoeffArithProgRange m s t = Set.univ` and
   `recipCyclotomicCoeffArithProgRange m s t = Set.univ` for $m \ge 1$, $s > t \ge 0$ with
   $\gcd(s, t) = 1$, deduces the Ji–Li–Moree specialization ($s = 1, t = 0$), establishes the
   direct algebraic equivalence with the non-coprime positive-parameter progression, derives all
   three forms of the unrestricted progression theorem ($n \ge 1$, $n \ge 0$, and integer
   $s > t \ge 0$), and records intended-domain non-vacuity checks.

## Main declarations

* `Papers.«arxiv-0909.0995».exists_squarefree_moebius_eq_one_subset`: reduction to squarefree
  $m' > 1$ with $\mu(m') = 1$.
* `Papers.«arxiv-0909.0995».auxFactorNeg`, `Papers.«arxiv-0909.0995».auxFactorPos`,
  `Papers.«arxiv-0909.0995».auxFactorNeg_def`, `Papers.«arxiv-0909.0995».auxFactorPos_def`:
  auxiliary cofactors $m_1$ and $\bar{m}_1$ and their properties (`coprime_*`, `squarefree_*`,
  `moebius_*`, `*_modEq`).
* `Papers.«arxiv-0909.0995».filter_divisors_mul_auxFactorNeg_lt`,
  `Papers.«arxiv-0909.0995».filter_divisors_mul_auxFactorPos_lt`: low-degree divisor filter
  decompositions.
* `Papers.«arxiv-0909.0995».mk_span_X_pow_cyclotomic_mul_auxFactorNeg`,
  `Papers.«arxiv-0909.0995».mk_span_X_pow_recipCyclotomicSeries_mul_auxFactorPos`,
  `Papers.«arxiv-0909.0995».recipCyclotomicCoeff_mul_auxFactorPos_eq_cyclotomicCoeff`: truncated
  series congruences modulo $X^{2 p_0}$ and low-degree coefficient equality.
* `Papers.«arxiv-0909.0995».cyclotomicCoeff_mul_auxFactorNeg_eq_sub`,
  `Papers.«arxiv-0909.0995».recipCyclotomicCoeff_mul_auxFactorPos_eq_sub`: explicit difference
  formulas and evaluations at $p_{\ell - 1}$, $p_{\ell - 1} + 1$, and $p_{\ell - 1} + q_4$.
* `Papers.«arxiv-0909.0995».cyclotomicCoeffArithProgRange_eq_univ`,
  `Papers.«arxiv-0909.0995».recipCyclotomicCoeffArithProgRange_eq_univ`,
  `Papers.«arxiv-0909.0995».cyclotomicCoeffArithProgRange_and_recip_eq_univ`: full integer range in
  coprime scaled progressions $S(m; s, t) = R(m; s, t) = \mathbb{Z}$.
* `Papers.«arxiv-0909.0995».cyclotomicCoeffMulRange_eq_univ`,
  `Papers.«arxiv-0909.0995».recipCyclotomicCoeffMulRange_eq_univ`: the $s = 1, t = 0$
  specialization $S(m) = R(m) = \mathbb{Z}$.
* `Papers.«arxiv-0909.0995».cyclotomicCoeffArithProgRange_iff_posArithProg`: direct algebraic
  equivalence between coprime $S(m; s, t) = R(m; s, t) = \mathbb{Z}$ and general $s > t \ge 0$
  progressions.
* `Papers.«arxiv-0909.0995».cyclotomicCoeff_posArithProg_eq_univ`,
  `Papers.«arxiv-0909.0995».recipCyclotomicCoeff_posArithProg_eq_univ`,
  `Papers.«arxiv-0909.0995».cyclotomicCoeff_arithProg_eq_univ`,
  `Papers.«arxiv-0909.0995».recipCyclotomicCoeff_arithProg_eq_univ`,
  `Papers.«arxiv-0909.0995».cyclotomicCoeff_and_recip_arithProg_eq_univ`,
  `Papers.«arxiv-0909.0995».cyclotomicCoeff_intArithProg_eq_univ`: full integer range in arbitrary
  progressions $s > t \ge 0$.
* `Papers.«arxiv-0909.0995».intendedDomain_witness_six_four_three`,
  `Papers.«arxiv-0909.0995».intendedDomain_witness_ten_six`: concrete non-vacuity checks.

## Source correspondence

* `arXiv:0909.0995v1`, Section 1, Theorem 1.1 (`main.tex` lines 100–101):
  `Papers.«arxiv-0909.0995».cyclotomicCoeffArithProgRange_eq_univ`,
  `Papers.«arxiv-0909.0995».recipCyclotomicCoeffArithProgRange_eq_univ`,
  `Papers.«arxiv-0909.0995».cyclotomicCoeffArithProgRange_and_recip_eq_univ`.
* `arXiv:0909.0995v1`, Section 1, Ji–Li–Moree specialization (`main.tex` lines 90–91):
  `Papers.«arxiv-0909.0995».cyclotomicCoeffMulRange_eq_univ`,
  `Papers.«arxiv-0909.0995».recipCyclotomicCoeffMulRange_eq_univ`.
* `arXiv:0909.0995v1`, Section 1, equivalence remark (`main.tex` line 103):
  `Papers.«arxiv-0909.0995».cyclotomicCoeffArithProgRange_iff_posArithProg`.
* `arXiv:0909.0995v1`, Section 1, Theorem 1.2 (`main.tex` lines 105–107):
  `Papers.«arxiv-0909.0995».cyclotomicCoeff_posArithProg_eq_univ`,
  `Papers.«arxiv-0909.0995».recipCyclotomicCoeff_posArithProg_eq_univ`,
  `Papers.«arxiv-0909.0995».cyclotomicCoeff_arithProg_eq_univ`,
  `Papers.«arxiv-0909.0995».recipCyclotomicCoeff_arithProg_eq_univ`,
  `Papers.«arxiv-0909.0995».cyclotomicCoeff_and_recip_arithProg_eq_univ`,
  `Papers.«arxiv-0909.0995».cyclotomicCoeff_intArithProg_eq_univ`.
* `arXiv:0909.0995v1`, Section 3, reduction to squarefree $m > 1$ with $\mu(m) = 1$
  (`main.tex` lines 149–152, 200–201):
  `Papers.«arxiv-0909.0995».exists_squarefree_moebius_eq_one_subset`.
* `arXiv:0909.0995v1`, Section 3, Equations (1) and (5) (`main.tex` lines 161–168, 206–212):
  `Papers.«arxiv-0909.0995».auxFactorNeg`, `Papers.«arxiv-0909.0995».auxFactorPos`, and their
  coprime, squarefree, Möbius, and congruence properties.
* `arXiv:0909.0995v1`, Section 3, Equations (2), (3), and (6) (`main.tex` lines 171–185, 214–217):
  `Papers.«arxiv-0909.0995».mk_span_X_pow_cyclotomic_mul_auxFactorNeg`,
  `Papers.«arxiv-0909.0995».mk_span_X_pow_recipCyclotomicSeries_mul_auxFactorPos`,
  `Papers.«arxiv-0909.0995».recipCyclotomicCoeff_mul_auxFactorPos_eq_cyclotomicCoeff`,
  `Papers.«arxiv-0909.0995».cyclotomicCoeff_mul_auxFactorNeg_eq_sub`,
  `Papers.«arxiv-0909.0995».recipCyclotomicCoeff_mul_auxFactorPos_eq_sub`, and the explicit
  coefficient evaluations.
-/

public section

namespace Papers.arxiv_0909_0995

open Polynomial

/-! ### Reduction to squarefree `m' > 1` with `μ(m') = 1` -/

/-- Given `1 ≤ m` and `1 ≤ s`, there exists a squarefree integer `m' > 1` with `μ(m') = 1`
whose cyclotomic and reciprocal cyclotomic arithmetic-progression coefficient ranges
`cyclotomicCoeffArithProgRange m' s t` and `recipCyclotomicCoeffArithProgRange m' s t`
are contained in those for `m`. -/
theorem exists_squarefree_moebius_eq_one_subset {m s t : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s) :
    ∃ m' : ℕ, 1 < m' ∧ Squarefree m' ∧ ArithmeticFunction.moebius m' = 1 ∧
      cyclotomicCoeffArithProgRange m' s t ⊆ cyclotomicCoeffArithProgRange m s t ∧
      recipCyclotomicCoeffArithProgRange m' s t ⊆ recipCyclotomicCoeffArithProgRange m s t := by
  set m₀ := UniqueFactorizationMonoid.radical m
  have hm₀_pos : 0 < m₀ := Nat.radical_pos m
  have hsq₀ : Squarefree m₀ := UniqueFactorizationMonoid.squarefree_radical
  have hsub_a₀ :
      cyclotomicCoeffArithProgRange m₀ s t ⊆ cyclotomicCoeffArithProgRange m s t :=
    cyclotomicCoeffArithProgRange_radical_subset hm
  have hsub_c₀ :
      recipCyclotomicCoeffArithProgRange m₀ s t ⊆ recipCyclotomicCoeffArithProgRange m s t :=
    recipCyclotomicCoeffArithProgRange_radical_subset hm
  rcases eq_or_lt_of_le (by omega : 1 ≤ m₀) with hm₀1 | hm₀_gt1
  · obtain ⟨p₁, hp₁_gt, hp₁, hp₁_mod⟩ :=
      exists_prime_gt_and_modEq hs (Nat.coprime_one_left s) 2
    obtain ⟨p₂, hp₂_gt, hp₂, hp₂_mod⟩ :=
      exists_prime_gt_and_modEq hs (Nat.coprime_one_left s) p₁
    have hcop : p₁.Coprime p₂ := (Nat.coprime_primes hp₁ hp₂).mpr hp₂_gt.ne
    have hsq' : Squarefree (p₁ * p₂) :=
      Nat.squarefree_mul_iff.mpr ⟨hcop, hp₁.squarefree, hp₂.squarefree⟩
    have hmu' : ArithmeticFunction.moebius (p₁ * p₂) = 1 := by
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
        ArithmeticFunction.moebius_apply_prime hp₁,
        ArithmeticFunction.moebius_apply_prime hp₂]
      ring
    have hm'1 : 1 < p₁ * p₂ := by nlinarith [hp₁.two_le, hp₂.two_le]
    have hsub_a :
        cyclotomicCoeffArithProgRange (p₁ * p₂) s t ⊆ cyclotomicCoeffArithProgRange m s t := by
      calc
        cyclotomicCoeffArithProgRange (p₁ * p₂) s t
            = cyclotomicCoeffArithProgRange (m₀ * p₁ * p₂) s t := by rw [← hm₀1, one_mul]
        _ ⊆ cyclotomicCoeffArithProgRange (m₀ * p₁) s t :=
            cyclotomicCoeffArithProgRange_mul_subset_of_modEq_one hp₂.one_le hp₂_mod
        _ ⊆ cyclotomicCoeffArithProgRange m₀ s t :=
            cyclotomicCoeffArithProgRange_mul_subset_of_modEq_one hp₁.one_le hp₁_mod
        _ ⊆ cyclotomicCoeffArithProgRange m s t := hsub_a₀
    have hsub_c :
        recipCyclotomicCoeffArithProgRange (p₁ * p₂) s t ⊆
          recipCyclotomicCoeffArithProgRange m s t := by
      calc
        recipCyclotomicCoeffArithProgRange (p₁ * p₂) s t
            = recipCyclotomicCoeffArithProgRange (m₀ * p₁ * p₂) s t := by rw [← hm₀1, one_mul]
        _ ⊆ recipCyclotomicCoeffArithProgRange (m₀ * p₁) s t :=
            recipCyclotomicCoeffArithProgRange_mul_subset_of_modEq_one hp₂.one_le hp₂_mod
        _ ⊆ recipCyclotomicCoeffArithProgRange m₀ s t :=
            recipCyclotomicCoeffArithProgRange_mul_subset_of_modEq_one hp₁.one_le hp₁_mod
        _ ⊆ recipCyclotomicCoeffArithProgRange m s t := hsub_c₀
    exact ⟨p₁ * p₂, hm'1, hsq', hmu', hsub_a, hsub_c⟩
  · have hmu_sq : ArithmeticFunction.moebius m₀ ^ 2 = 1 :=
      ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq₀
    rcases sq_eq_one_iff.mp hmu_sq with hmu1 | hmu_neg1
    · exact ⟨m₀, hm₀_gt1, hsq₀, hmu1, hsub_a₀, hsub_c₀⟩
    · obtain ⟨p, hp_gt, hp, hp_mod⟩ :=
        exists_prime_gt_and_modEq hs (Nat.coprime_one_left s) m₀
      have hndvd : ¬ p ∣ m₀ := fun hdvd ↦ (Nat.le_of_dvd hm₀_pos hdvd).not_gt hp_gt
      have hcop : m₀.Coprime p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
      have hsq' : Squarefree (m₀ * p) :=
        Nat.squarefree_mul_iff.mpr ⟨hcop, hsq₀, hp.squarefree⟩
      have hmu' : ArithmeticFunction.moebius (m₀ * p) = 1 := by
        rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop, hmu_neg1,
          ArithmeticFunction.moebius_apply_prime hp]
        ring
      have hm'1 : 1 < m₀ * p := by nlinarith [hp.two_le]
      have hsub_a :
          cyclotomicCoeffArithProgRange (m₀ * p) s t ⊆ cyclotomicCoeffArithProgRange m s t :=
        (cyclotomicCoeffArithProgRange_mul_subset_of_modEq_one hp.one_le hp_mod).trans hsub_a₀
      have hsub_c :
          recipCyclotomicCoeffArithProgRange (m₀ * p) s t ⊆
            recipCyclotomicCoeffArithProgRange m s t :=
        (recipCyclotomicCoeffArithProgRange_mul_subset_of_modEq_one hp.one_le hp_mod).trans hsub_c₀
      exact ⟨m₀ * p, hm'1, hsq', hmu', hsub_a, hsub_c⟩

/-! ### Auxiliary cofactors `auxFactorNeg` and `auxFactorPos` -/

/-- Auxiliary cofactor used to obtain Möbius value `-1` in the prime-tuple construction:
`(∏ j, p j) * q₁` if `ℓ` is even and `(∏ j, p j) * q₁ * q₂` if `ℓ` is odd. -/
def auxFactorNeg (ℓ : ℕ) (p : Fin ℓ → ℕ) (q₁ q₂ : ℕ) : ℕ :=
  if Even ℓ then (∏ j : Fin ℓ, p j) * q₁ else (∏ j : Fin ℓ, p j) * q₁ * q₂

/-- Defining equation of `auxFactorNeg`. -/
theorem auxFactorNeg_def (ℓ : ℕ) (p : Fin ℓ → ℕ) (q₁ q₂ : ℕ) :
    auxFactorNeg ℓ p q₁ q₂ =
      if Even ℓ then (∏ j : Fin ℓ, p j) * q₁ else (∏ j : Fin ℓ, p j) * q₁ * q₂ := by
  rfl

/-- Evaluation of `auxFactorNeg` when `ℓ` is even. -/
@[simp]
theorem auxFactorNeg_of_even {ℓ : ℕ} (hℓ : Even ℓ) (p : Fin ℓ → ℕ) (q₁ q₂ : ℕ) :
    auxFactorNeg ℓ p q₁ q₂ = (∏ j : Fin ℓ, p j) * q₁ := by
  rw [auxFactorNeg_def, ite_eq_left hℓ]

/-- Evaluation of `auxFactorNeg` when `ℓ` is odd. -/
@[simp]
theorem auxFactorNeg_of_odd {ℓ : ℕ} (hℓ : Odd ℓ) (p : Fin ℓ → ℕ) (q₁ q₂ : ℕ) :
    auxFactorNeg ℓ p q₁ q₂ = (∏ j : Fin ℓ, p j) * q₁ * q₂ := by
  rw [auxFactorNeg_def, ite_eq_right (Nat.not_even_iff_odd.mpr hℓ)]

/-- Auxiliary cofactor used to obtain Möbius value `1` in the prime-tuple construction:
`(∏ j, p j) * q₁ * q₂` if `ℓ` is even and `(∏ j, p j) * q₁` if `ℓ` is odd. -/
def auxFactorPos (ℓ : ℕ) (p : Fin ℓ → ℕ) (q₁ q₂ : ℕ) : ℕ :=
  if Even ℓ then (∏ j : Fin ℓ, p j) * q₁ * q₂ else (∏ j : Fin ℓ, p j) * q₁

/-- Defining equation of `auxFactorPos`. -/
theorem auxFactorPos_def (ℓ : ℕ) (p : Fin ℓ → ℕ) (q₁ q₂ : ℕ) :
    auxFactorPos ℓ p q₁ q₂ =
      if Even ℓ then (∏ j : Fin ℓ, p j) * q₁ * q₂ else (∏ j : Fin ℓ, p j) * q₁ := by
  rfl

/-- Evaluation of `auxFactorPos` when `ℓ` is even. -/
@[simp]
theorem auxFactorPos_of_even {ℓ : ℕ} (hℓ : Even ℓ) (p : Fin ℓ → ℕ) (q₁ q₂ : ℕ) :
    auxFactorPos ℓ p q₁ q₂ = (∏ j : Fin ℓ, p j) * q₁ * q₂ := by
  rw [auxFactorPos_def, ite_eq_left hℓ]

/-- Evaluation of `auxFactorPos` when `ℓ` is odd. -/
@[simp]
theorem auxFactorPos_of_odd {ℓ : ℕ} (hℓ : Odd ℓ) (p : Fin ℓ → ℕ) (q₁ q₂ : ℕ) :
    auxFactorPos ℓ p q₁ q₂ = (∏ j : Fin ℓ, p j) * q₁ := by
  rw [auxFactorPos_def, ite_eq_right (Nat.not_even_iff_odd.mpr hℓ)]

private lemma squarefree_and_moebius_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf_prime : ∀ i ∈ s, (f i).Prime)
    (hf_inj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i ≠ f j) :
    Squarefree (∏ i ∈ s, f i) ∧ ArithmeticFunction.moebius (∏ i ∈ s, f i) = (-1 : ℤ) ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hf_prime_a : (f a).Prime := hf_prime a (Finset.mem_insert_self a s)
    have hf_prime_s : ∀ i ∈ s, (f i).Prime :=
      fun i hi ↦ hf_prime i (Finset.mem_insert_of_mem hi)
    have hf_inj_s : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i ≠ f j :=
      fun i hi j hj hij ↦
        hf_inj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    obtain ⟨hsq_s, hmu_s⟩ := ih hf_prime_s hf_inj_s
    have hcop_a : (f a).Coprime (∏ i ∈ s, f i) := by
      refine Nat.Coprime.prod_right fun i hi ↦ ?_
      have hne : f a ≠ f i :=
        hf_inj a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
          (fun heq ↦ ha (heq ▸ hi))
      exact (Nat.coprime_primes hf_prime_a (hf_prime_s i hi)).mpr hne
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    refine ⟨Nat.squarefree_mul_iff.mpr ⟨hcop_a, hf_prime_a.squarefree, hsq_s⟩, ?_⟩
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_a,
      ArithmeticFunction.moebius_apply_prime hf_prime_a, hmu_s]
    ring

private lemma coprime_finset_prod_of_prime {ℓ : ℕ} {p : Fin ℓ → ℕ} {q : ℕ}
    (hp_prime : ∀ j, (p j).Prime) (hq : q.Prime) (hne : ∀ j, p j ≠ q) :
    (∏ j : Fin ℓ, p j).Coprime q :=
  Nat.Coprime.prod_left fun j _ ↦ (Nat.coprime_primes (hp_prime j) hq).mpr (hne j)

private lemma prod_modEq_one {ℓ s : ℕ} {p : Fin ℓ → ℕ} (hp_mod : ∀ j, p j ≡ 1 [MOD s]) :
    (∏ j : Fin ℓ, p j) ≡ 1 [MOD s] := by
  classical
  have hgen : ∀ S : Finset (Fin ℓ), (∏ j ∈ S, p j) ≡ 1 [MOD s] := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp [Nat.ModEq.refl]
    | @insert a S ha ih =>
      rw [Finset.prod_insert ha, ← one_mul 1]
      exact (hp_mod a).mul ih
  exact hgen Finset.univ

private lemma coprime_auxFactors_pieces {m ℓ q₁ q₂ : ℕ} {p : Fin ℓ → ℕ}
    (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ) (hp_mono : StrictMono p) (hm_lt : m < p ⟨0, hℓ⟩)
    (hp_prime : ∀ j, (p j).Prime) (hq₁_gt : 2 * p ⟨0, hℓ⟩ < q₁)
    (hq₁₂ : q₁ < q₂) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) :
    m.Coprime (∏ j : Fin ℓ, p j) ∧ m.Coprime q₁ ∧ m.Coprime q₂ := by
  have hm_pos : 0 < m := hm
  refine ⟨Nat.Coprime.prod_right fun j _ ↦ ?_, ?_, ?_⟩
  · have hj_ge : p ⟨0, hℓ⟩ ≤ p j := hp_mono.monotone (Nat.zero_le j.val)
    have hndvd : ¬ p j ∣ m := fun hdvd ↦ (Nat.le_of_dvd hm_pos hdvd).not_gt (hm_lt.trans_le hj_ge)
    exact ((hp_prime j).coprime_iff_not_dvd.mpr hndvd).symm
  · have hndvd : ¬ q₁ ∣ m := fun hdvd ↦ (Nat.le_of_dvd hm_pos hdvd).not_gt (by omega)
    exact (hq₁.coprime_iff_not_dvd.mpr hndvd).symm
  · have hndvd : ¬ q₂ ∣ m := fun hdvd ↦ (Nat.le_of_dvd hm_pos hdvd).not_gt (by omega)
    exact (hq₂.coprime_iff_not_dvd.mpr hndvd).symm

/-- Under the prime-tuple ordering `m < p₀ < ... < p_{ℓ - 1}` and `2 p₀ < q₁ < q₂`,
`auxFactorNeg ℓ p q₁ q₂` is coprime to `m`. -/
theorem coprime_auxFactorNeg {m ℓ q₁ q₂ : ℕ} {p : Fin ℓ → ℕ}
    (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ) (hp_mono : StrictMono p) (hm_lt : m < p ⟨0, hℓ⟩)
    (hp_prime : ∀ j, (p j).Prime) (hq₁_gt : 2 * p ⟨0, hℓ⟩ < q₁)
    (hq₁₂ : q₁ < q₂) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) :
    m.Coprime (auxFactorNeg ℓ p q₁ q₂) := by
  obtain ⟨hp, hq₁c, hq₂c⟩ :=
    coprime_auxFactors_pieces hm hℓ hp_mono hm_lt hp_prime hq₁_gt hq₁₂ hq₁ hq₂
  rw [auxFactorNeg_def]
  split_ifs
  · exact hp.mul_right hq₁c
  · exact (hp.mul_right hq₁c).mul_right hq₂c

/-- Under the prime-tuple ordering `m < p₀ < ... < p_{ℓ - 1}` and `2 p₀ < q₁ < q₂`,
`auxFactorPos ℓ p q₁ q₂` is coprime to `m`. -/
theorem coprime_auxFactorPos {m ℓ q₁ q₂ : ℕ} {p : Fin ℓ → ℕ}
    (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ) (hp_mono : StrictMono p) (hm_lt : m < p ⟨0, hℓ⟩)
    (hp_prime : ∀ j, (p j).Prime) (hq₁_gt : 2 * p ⟨0, hℓ⟩ < q₁)
    (hq₁₂ : q₁ < q₂) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) :
    m.Coprime (auxFactorPos ℓ p q₁ q₂) := by
  obtain ⟨hp, hq₁c, hq₂c⟩ :=
    coprime_auxFactors_pieces hm hℓ hp_mono hm_lt hp_prime hq₁_gt hq₁₂ hq₁ hq₂
  rw [auxFactorPos_def]
  split_ifs
  · exact (hp.mul_right hq₁c).mul_right hq₂c
  · exact hp.mul_right hq₁c

private lemma auxFactors_squarefree_and_moebius_aux {ℓ q₁ q₂ : ℕ} {p : Fin ℓ → ℕ}
    (hℓ : 1 ≤ ℓ) (hp_mono : StrictMono p) (hp_prime : ∀ j, (p j).Prime)
    (hp_lt : ∀ j, p j < 2 * p ⟨0, hℓ⟩) (hq₁_gt : 2 * p ⟨0, hℓ⟩ < q₁)
    (hq₁₂ : q₁ < q₂) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) :
    Squarefree ((∏ j : Fin ℓ, p j) * q₁) ∧
      Squarefree ((∏ j : Fin ℓ, p j) * q₁ * q₂) ∧
      ArithmeticFunction.moebius ((∏ j : Fin ℓ, p j) * q₁) = -((-1 : ℤ) ^ ℓ) ∧
      ArithmeticFunction.moebius ((∏ j : Fin ℓ, p j) * q₁ * q₂) = (-1 : ℤ) ^ ℓ := by
  have hp_inj : ∀ i ∈ (Finset.univ : Finset (Fin ℓ)),
      ∀ j ∈ (Finset.univ : Finset (Fin ℓ)), i ≠ j → p i ≠ p j :=
    fun _ _ _ _ hij ↦ hp_mono.injective.ne hij
  obtain ⟨hsq_p, hmu_p⟩ :=
    squarefree_and_moebius_finset_prod Finset.univ p (fun j _ ↦ hp_prime j) hp_inj
  rw [Finset.card_univ, Fintype.card_fin] at hmu_p
  have hcop_pq₁ : (∏ j : Fin ℓ, p j).Coprime q₁ :=
    coprime_finset_prod_of_prime hp_prime hq₁ (fun j ↦ ((hp_lt j).trans hq₁_gt).ne)
  have hcop_pq₂ : (∏ j : Fin ℓ, p j).Coprime q₂ :=
    coprime_finset_prod_of_prime hp_prime hq₂
      (fun j ↦ (((hp_lt j).trans hq₁_gt).trans hq₁₂).ne)
  have hcop_q₁₂ : q₁.Coprime q₂ := (Nat.coprime_primes hq₁ hq₂).mpr hq₁₂.ne
  have hcop_pq₁_q₂ : ((∏ j : Fin ℓ, p j) * q₁).Coprime q₂ := hcop_pq₂.mul_left hcop_q₁₂
  have hsq_1 : Squarefree ((∏ j : Fin ℓ, p j) * q₁) :=
    Nat.squarefree_mul_iff.mpr ⟨hcop_pq₁, hsq_p, hq₁.squarefree⟩
  have hsq_2 : Squarefree ((∏ j : Fin ℓ, p j) * q₁ * q₂) :=
    Nat.squarefree_mul_iff.mpr ⟨hcop_pq₁_q₂, hsq_1, hq₂.squarefree⟩
  have hmu_1 : ArithmeticFunction.moebius ((∏ j : Fin ℓ, p j) * q₁) = -((-1 : ℤ) ^ ℓ) := by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_pq₁, hmu_p,
      ArithmeticFunction.moebius_apply_prime hq₁]
    ring
  have hmu_2 : ArithmeticFunction.moebius ((∏ j : Fin ℓ, p j) * q₁ * q₂) = (-1 : ℤ) ^ ℓ := by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_pq₁_q₂, hmu_1,
      ArithmeticFunction.moebius_apply_prime hq₂]
    ring
  exact ⟨hsq_1, hsq_2, hmu_1, hmu_2⟩

/-- When `p j < 2 p₀ < q₁ < q₂` are primes with `p` strictly increasing, `auxFactorNeg ℓ p q₁ q₂`
is squarefree. -/
theorem squarefree_auxFactorNeg {ℓ q₁ q₂ : ℕ} {p : Fin ℓ → ℕ}
    (hℓ : 1 ≤ ℓ) (hp_mono : StrictMono p) (hp_prime : ∀ j, (p j).Prime)
    (hp_lt : ∀ j, p j < 2 * p ⟨0, hℓ⟩) (hq₁_gt : 2 * p ⟨0, hℓ⟩ < q₁)
    (hq₁₂ : q₁ < q₂) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) :
    Squarefree (auxFactorNeg ℓ p q₁ q₂) := by
  obtain ⟨hsq_1, hsq_2, -, -⟩ :=
    auxFactors_squarefree_and_moebius_aux hℓ hp_mono hp_prime hp_lt hq₁_gt hq₁₂ hq₁ hq₂
  rw [auxFactorNeg_def]
  split_ifs <;> assumption

/-- When `p j < 2 p₀ < q₁ < q₂` are primes with `p` strictly increasing, `auxFactorPos ℓ p q₁ q₂`
is squarefree. -/
theorem squarefree_auxFactorPos {ℓ q₁ q₂ : ℕ} {p : Fin ℓ → ℕ}
    (hℓ : 1 ≤ ℓ) (hp_mono : StrictMono p) (hp_prime : ∀ j, (p j).Prime)
    (hp_lt : ∀ j, p j < 2 * p ⟨0, hℓ⟩) (hq₁_gt : 2 * p ⟨0, hℓ⟩ < q₁)
    (hq₁₂ : q₁ < q₂) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) :
    Squarefree (auxFactorPos ℓ p q₁ q₂) := by
  obtain ⟨hsq_1, hsq_2, -, -⟩ :=
    auxFactors_squarefree_and_moebius_aux hℓ hp_mono hp_prime hp_lt hq₁_gt hq₁₂ hq₁ hq₂
  rw [auxFactorPos_def]
  split_ifs <;> assumption

/-- When `p j < 2 p₀ < q₁ < q₂` are primes with `p` strictly increasing,
`ArithmeticFunction.moebius (auxFactorNeg ℓ p q₁ q₂) = -1`. -/
theorem moebius_auxFactorNeg {ℓ q₁ q₂ : ℕ} {p : Fin ℓ → ℕ}
    (hℓ : 1 ≤ ℓ) (hp_mono : StrictMono p) (hp_prime : ∀ j, (p j).Prime)
    (hp_lt : ∀ j, p j < 2 * p ⟨0, hℓ⟩) (hq₁_gt : 2 * p ⟨0, hℓ⟩ < q₁)
    (hq₁₂ : q₁ < q₂) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) :
    ArithmeticFunction.moebius (auxFactorNeg ℓ p q₁ q₂) = -1 := by
  obtain ⟨-, -, hmu_1, hmu_2⟩ :=
    auxFactors_squarefree_and_moebius_aux hℓ hp_mono hp_prime hp_lt hq₁_gt hq₁₂ hq₁ hq₂
  by_cases hev : Even ℓ
  · rw [auxFactorNeg_of_even hev, hmu_1, hev.neg_one_pow]
  · have hodd : Odd ℓ := Nat.not_even_iff_odd.mp hev
    rw [auxFactorNeg_of_odd hodd, hmu_2, hodd.neg_one_pow]

/-- When `p j < 2 p₀ < q₁ < q₂` are primes with `p` strictly increasing,
`ArithmeticFunction.moebius (auxFactorPos ℓ p q₁ q₂) = 1`. -/
theorem moebius_auxFactorPos {ℓ q₁ q₂ : ℕ} {p : Fin ℓ → ℕ}
    (hℓ : 1 ≤ ℓ) (hp_mono : StrictMono p) (hp_prime : ∀ j, (p j).Prime)
    (hp_lt : ∀ j, p j < 2 * p ⟨0, hℓ⟩) (hq₁_gt : 2 * p ⟨0, hℓ⟩ < q₁)
    (hq₁₂ : q₁ < q₂) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) :
    ArithmeticFunction.moebius (auxFactorPos ℓ p q₁ q₂) = 1 := by
  obtain ⟨-, -, hmu_1, hmu_2⟩ :=
    auxFactors_squarefree_and_moebius_aux hℓ hp_mono hp_prime hp_lt hq₁_gt hq₁₂ hq₁ hq₂
  by_cases hev : Even ℓ
  · rw [auxFactorPos_of_even hev, hmu_2, hev.neg_one_pow]
  · have hodd : Odd ℓ := Nat.not_even_iff_odd.mp hev
    rw [auxFactorPos_of_odd hodd, hmu_1, hodd.neg_one_pow]
    ring

/-- If `p j ≡ 1 [MOD s]` for all `j`, `q₁ ≡ t [MOD s]`, and `q₂ ≡ 1 [MOD s]`, then
`auxFactorNeg ℓ p q₁ q₂ ≡ t [MOD s]`. -/
theorem auxFactorNeg_modEq {ℓ s t q₁ q₂ : ℕ} {p : Fin ℓ → ℕ}
    (hp_mod : ∀ j, p j ≡ 1 [MOD s]) (hq₁_mod : q₁ ≡ t [MOD s]) (hq₂_mod : q₂ ≡ 1 [MOD s]) :
    auxFactorNeg ℓ p q₁ q₂ ≡ t [MOD s] := by
  have hp_prod : (∏ j : Fin ℓ, p j) ≡ 1 [MOD s] := prod_modEq_one hp_mod
  rw [auxFactorNeg_def]
  split_ifs
  · simpa only [one_mul] using hp_prod.mul hq₁_mod
  · simpa only [one_mul, mul_one] using (hp_prod.mul hq₁_mod).mul hq₂_mod

/-- If `p j ≡ 1 [MOD s]` for all `j`, `q₁ ≡ t [MOD s]`, and `q₂ ≡ 1 [MOD s]`, then
`auxFactorPos ℓ p q₁ q₂ ≡ t [MOD s]`. -/
theorem auxFactorPos_modEq {ℓ s t q₁ q₂ : ℕ} {p : Fin ℓ → ℕ}
    (hp_mod : ∀ j, p j ≡ 1 [MOD s]) (hq₁_mod : q₁ ≡ t [MOD s]) (hq₂_mod : q₂ ≡ 1 [MOD s]) :
    auxFactorPos ℓ p q₁ q₂ ≡ t [MOD s] := by
  have hp_prod : (∏ j : Fin ℓ, p j) ≡ 1 [MOD s] := prod_modEq_one hp_mod
  rw [auxFactorPos_def]
  split_ifs
  · simpa only [one_mul, mul_one] using (hp_prod.mul hq₁_mod).mul hq₂_mod
  · simpa only [one_mul] using hp_prod.mul hq₁_mod

private lemma two_mul_lt_auxFactorNeg {ℓ q₁ q₂ : ℕ} {p : Fin ℓ → ℕ} (hℓ : 1 ≤ ℓ)
    (hp_prime : ∀ j, (p j).Prime) (hq₁_gt : 2 * p ⟨0, hℓ⟩ < q₁) (hq₁₂ : q₁ < q₂) :
    2 * p ⟨0, hℓ⟩ < auxFactorNeg ℓ p q₁ q₂ := by
  have hprod_pos : 1 ≤ ∏ j : Fin ℓ, p j :=
    Finset.one_le_prod fun j _ ↦ (hp_prime j).one_le
  have hq₂_pos : 1 ≤ q₂ := by omega
  rw [auxFactorNeg_def]
  split_ifs
  · calc
      2 * p ⟨0, hℓ⟩ < q₁ := hq₁_gt
      _ ≤ (∏ j : Fin ℓ, p j) * q₁ := Nat.le_mul_of_pos_left q₁ hprod_pos
  · calc
      2 * p ⟨0, hℓ⟩ < q₁ := hq₁_gt
      _ ≤ (∏ j : Fin ℓ, p j) * q₁ := Nat.le_mul_of_pos_left q₁ hprod_pos
      _ ≤ (∏ j : Fin ℓ, p j) * q₁ * q₂ := Nat.le_mul_of_pos_right _ hq₂_pos

private lemma two_mul_lt_auxFactorPos {ℓ q₁ q₂ : ℕ} {p : Fin ℓ → ℕ} (hℓ : 1 ≤ ℓ)
    (hp_prime : ∀ j, (p j).Prime) (hq₁_gt : 2 * p ⟨0, hℓ⟩ < q₁) (hq₁₂ : q₁ < q₂) :
    2 * p ⟨0, hℓ⟩ < auxFactorPos ℓ p q₁ q₂ := by
  have hprod_pos : 1 ≤ ∏ j : Fin ℓ, p j :=
    Finset.one_le_prod fun j _ ↦ (hp_prime j).one_le
  have hq₂_pos : 1 ≤ q₂ := by omega
  rw [auxFactorPos_def]
  split_ifs
  · calc
      2 * p ⟨0, hℓ⟩ < q₁ := hq₁_gt
      _ ≤ (∏ j : Fin ℓ, p j) * q₁ := Nat.le_mul_of_pos_left q₁ hprod_pos
      _ ≤ (∏ j : Fin ℓ, p j) * q₁ * q₂ := Nat.le_mul_of_pos_right _ hq₂_pos
  · calc
      2 * p ⟨0, hℓ⟩ < q₁ := hq₁_gt
      _ ≤ (∏ j : Fin ℓ, p j) * q₁ := Nat.le_mul_of_pos_left q₁ hprod_pos

/-! ### Low-degree divisor filter decompositions and truncated series identities -/

private lemma filter_divisors_mul_prod_mul_lt_eq_union {m ℓ Q : ℕ} {p : Fin ℓ → ℕ}
    (hm1 : 1 < m) (hℓ : 1 ≤ ℓ) (hp_mono : StrictMono p) (hm_lt : m < p ⟨0, hℓ⟩)
    (hp_prime : ∀ j, (p j).Prime) (hp_lt : ∀ j, p j < 2 * p ⟨0, hℓ⟩) (hQ_pos : 0 < Q)
    (hQ_prime_gt : ∀ r : ℕ, r.Prime → r ∣ Q → 2 * p ⟨0, hℓ⟩ < r) :
    {d ∈ (m * ((∏ j : Fin ℓ, p j) * Q)).divisors | d < 2 * p ⟨0, hℓ⟩} =
      m.divisors ∪ Finset.univ.image p ∧
    Disjoint m.divisors (Finset.univ.image p) := by
  classical
  have hm_pos : 0 < m := by omega
  have hprod_pos : 0 < ∏ j : Fin ℓ, p j :=
    Finset.prod_pos fun j _ ↦ (hp_prime j).pos
  have hdisj : Disjoint m.divisors (Finset.univ.image p) := by
    rw [Finset.disjoint_left]
    intro d hdm hdp
    rw [Nat.mem_divisors] at hdm
    rw [Finset.mem_image] at hdp
    rcases hdp with ⟨j, -, rfl⟩
    have hj_ge : p ⟨0, hℓ⟩ ≤ p j := hp_mono.monotone (Nat.zero_le j.val)
    exact (Nat.le_of_dvd hm_pos hdm.1).not_gt (hm_lt.trans_le hj_ge)
  refine ⟨?_, hdisj⟩
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨hd_dvd, -⟩, hd_lt⟩
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by positivity)
    have hcop_Q : d.Coprime Q := by
      refine Nat.coprime_of_dvd fun r hr hrd hrQ ↦ ?_
      have hr_le : r ≤ d := Nat.le_of_dvd hd_pos hrd
      exact (hQ_prime_gt r hr hrQ).not_ge (hr_le.trans hd_lt.le)
    have hd_mp : d ∣ m * (∏ j : Fin ℓ, p j) := by
      rw [← mul_assoc] at hd_dvd
      exact hcop_Q.dvd_of_dvd_mul_right hd_dvd
    obtain ⟨d₁, d₂, hd₁m, hd₂p, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd_mp
    have hd₁_pos : 0 < d₁ := Nat.pos_of_dvd_of_pos hd₁m hm_pos
    have hd₂_pos : 0 < d₂ := Nat.pos_of_dvd_of_pos hd₂p hprod_pos
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd₂_pos) with rfl | hd₂_gt1
    · left; exact ⟨by simpa using hd₁m, hm_pos.ne'⟩
    · right
      set r := d₂.minFac
      have hr : r.Prime := Nat.minFac_prime hd₂_gt1.ne'
      have hrd₂ : r ∣ d₂ := Nat.minFac_dvd d₂
      have hr_prod : r ∣ ∏ j : Fin ℓ, p j := dvd_trans hrd₂ hd₂p
      obtain ⟨j, -, hrj⟩ := (hr.prime.dvd_finsetProd_iff p).mp hr_prod
      have hreq : r = p j := ((Nat.dvd_prime (hp_prime j)).mp hrj).resolve_left hr.ne_one
      have hpj_d₂ : p j ∣ d₂ := hreq ▸ hrd₂
      have hpj_ge : p ⟨0, hℓ⟩ ≤ p j := hp_mono.monotone (Nat.zero_le j.val)
      have hpj_gt2 : 2 < p ⟨0, hℓ⟩ := by omega
      have hd₁_eq1 : d₁ = 1 := by
        by_contra hd₁_ne1
        have hd₁_ge2 : 2 ≤ d₁ := by omega
        have hle : 2 * p ⟨0, hℓ⟩ ≤ d₁ * d₂ :=
          Nat.mul_le_mul hd₁_ge2 (hpj_ge.trans (Nat.le_of_dvd hd₂_pos hpj_d₂))
        omega
      set q := d₂ / p j
      have hd₂_eq : p j * q = d₂ := Nat.mul_div_cancel' hpj_d₂
      have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hd₂_pos hpj_d₂) (hp_prime j).pos
      have hq_eq1 : q = 1 := by
        by_contra hq_ne1
        have hq_gt1 : 1 < q := by omega
        set r' := q.minFac
        have hr' : r'.Prime := Nat.minFac_prime hq_gt1.ne'
        have hr'q : r' ∣ q := Nat.minFac_dvd q
        have hr'_prod : r' ∣ ∏ i : Fin ℓ, p i :=
          dvd_trans hr'q (dvd_trans ⟨p j, by rw [mul_comm, hd₂_eq]⟩ hd₂p)
        obtain ⟨i, -, hr'i⟩ := (hr'.prime.dvd_finsetProd_iff p).mp hr'_prod
        have hr'eq : r' = p i := ((Nat.dvd_prime (hp_prime i)).mp hr'i).resolve_left hr'.ne_one
        have hq_ge : p ⟨0, hℓ⟩ ≤ q :=
          (hp_mono.monotone (Nat.zero_le i.val)).trans (hr'eq ▸ Nat.le_of_dvd hq_pos hr'q)
        have hd₁d₂_ge : 2 * p ⟨0, hℓ⟩ ≤ d₁ * d₂ := calc
          2 * p ⟨0, hℓ⟩ ≤ p ⟨0, hℓ⟩ * p ⟨0, hℓ⟩ := Nat.mul_le_mul_right _ hpj_gt2.le
          _ ≤ p j * q := Nat.mul_le_mul hpj_ge hq_ge
          _ = d₂ := hd₂_eq
          _ = 1 * d₂ := (one_mul d₂).symm
          _ ≤ d₁ * d₂ := Nat.mul_le_mul_right d₂ hd₁_pos
        omega
      refine ⟨j, ?_⟩
      rw [hd₁_eq1, one_mul, ← hd₂_eq, hq_eq1, mul_one]
  · rintro (⟨hdm, -⟩ | ⟨j, rfl⟩)
    · have hdm_le : d ≤ m := Nat.le_of_dvd hm_pos hdm
      exact ⟨⟨dvd_mul_of_dvd_left hdm _, by positivity⟩, by omega⟩
    · have hpj_dvd : p j ∣ (∏ i : Fin ℓ, p i) * Q :=
        dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem p (Finset.mem_univ j)) Q
      exact ⟨⟨dvd_mul_of_dvd_right hpj_dvd m, by positivity⟩, hp_lt j⟩

private lemma filter_divisors_mul_q1 {m ℓ q₁ : ℕ} {p : Fin ℓ → ℕ}
    (hm1 : 1 < m) (hℓ : 1 ≤ ℓ) (hp_mono : StrictMono p) (hm_lt : m < p ⟨0, hℓ⟩)
    (hp_prime : ∀ j, (p j).Prime) (hp_lt : ∀ j, p j < 2 * p ⟨0, hℓ⟩)
    (hq₁_gt : 2 * p ⟨0, hℓ⟩ < q₁) (hq₁ : q₁.Prime) :
    {d ∈ (m * ((∏ j : Fin ℓ, p j) * q₁)).divisors | d < 2 * p ⟨0, hℓ⟩} =
      m.divisors ∪ Finset.univ.image p ∧
    Disjoint m.divisors (Finset.univ.image p) := by
  refine filter_divisors_mul_prod_mul_lt_eq_union hm1 hℓ hp_mono hm_lt hp_prime hp_lt hq₁.pos
    fun r hr hrq ↦ ?_
  rcases (Nat.dvd_prime hq₁).mp hrq with rfl | rfl
  · exact absurd hr Nat.not_prime_one
  · exact hq₁_gt

private lemma filter_divisors_mul_q1_q2 {m ℓ q₁ q₂ : ℕ} {p : Fin ℓ → ℕ}
    (hm1 : 1 < m) (hℓ : 1 ≤ ℓ) (hp_mono : StrictMono p) (hm_lt : m < p ⟨0, hℓ⟩)
    (hp_prime : ∀ j, (p j).Prime) (hp_lt : ∀ j, p j < 2 * p ⟨0, hℓ⟩)
    (hq₁_gt : 2 * p ⟨0, hℓ⟩ < q₁) (hq₁₂ : q₁ < q₂) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) :
    {d ∈ (m * ((∏ j : Fin ℓ, p j) * q₁ * q₂)).divisors | d < 2 * p ⟨0, hℓ⟩} =
      m.divisors ∪ Finset.univ.image p ∧
    Disjoint m.divisors (Finset.univ.image p) := by
  rw [mul_assoc]
  refine filter_divisors_mul_prod_mul_lt_eq_union hm1 hℓ hp_mono hm_lt hp_prime hp_lt
    (Nat.mul_pos hq₁.pos hq₂.pos) fun r hr hrq ↦ ?_
  rcases hr.dvd_mul.mp hrq with hrq₁ | hrq₂
  · rcases (Nat.dvd_prime hq₁).mp hrq₁ with rfl | rfl
    · exact absurd hr Nat.not_prime_one
    · exact hq₁_gt
  · rcases (Nat.dvd_prime hq₂).mp hrq₂ with rfl | rfl
    · exact absurd hr Nat.not_prime_one
    · exact hq₁_gt.trans hq₁₂

/-- Low-degree divisor decomposition of `m * auxFactorNeg ℓ p q₁ q₂` strictly below
`2 * p₀`. -/
theorem filter_divisors_mul_auxFactorNeg_lt {m ℓ q₁ q₂ : ℕ} {p : Fin ℓ → ℕ}
    (hm1 : 1 < m) (hℓ : 1 ≤ ℓ) (hp_mono : StrictMono p) (hm_lt : m < p ⟨0, hℓ⟩)
    (hp_prime : ∀ j, (p j).Prime) (hp_lt : ∀ j, p j < 2 * p ⟨0, hℓ⟩)
    (hq₁_gt : 2 * p ⟨0, hℓ⟩ < q₁) (hq₁₂ : q₁ < q₂) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) :
    {d ∈ (m * auxFactorNeg ℓ p q₁ q₂).divisors | d < 2 * p ⟨0, hℓ⟩} =
      m.divisors ∪ Finset.univ.image p ∧
    Disjoint m.divisors (Finset.univ.image p) := by
  by_cases hev : Even ℓ
  · rw [auxFactorNeg_of_even hev]
    exact filter_divisors_mul_q1 hm1 hℓ hp_mono hm_lt hp_prime hp_lt hq₁_gt hq₁
  · have hodd : Odd ℓ := Nat.not_even_iff_odd.mp hev
    rw [auxFactorNeg_of_odd hodd]
    exact filter_divisors_mul_q1_q2 hm1 hℓ hp_mono hm_lt hp_prime hp_lt hq₁_gt hq₁₂ hq₁ hq₂

/-- Low-degree divisor decomposition of `m * auxFactorPos ℓ p q₁ q₂` strictly below
`2 * p₀`. -/
theorem filter_divisors_mul_auxFactorPos_lt {m ℓ q₁ q₂ : ℕ} {p : Fin ℓ → ℕ}
    (hm1 : 1 < m) (hℓ : 1 ≤ ℓ) (hp_mono : StrictMono p) (hm_lt : m < p ⟨0, hℓ⟩)
    (hp_prime : ∀ j, (p j).Prime) (hp_lt : ∀ j, p j < 2 * p ⟨0, hℓ⟩)
    (hq₁_gt : 2 * p ⟨0, hℓ⟩ < q₁) (hq₁₂ : q₁ < q₂) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) :
    {d ∈ (m * auxFactorPos ℓ p q₁ q₂).divisors | d < 2 * p ⟨0, hℓ⟩} =
      m.divisors ∪ Finset.univ.image p ∧
    Disjoint m.divisors (Finset.univ.image p) := by
  by_cases hev : Even ℓ
  · rw [auxFactorPos_of_even hev]
    exact filter_divisors_mul_q1_q2 hm1 hℓ hp_mono hm_lt hp_prime hp_lt hq₁_gt hq₁₂ hq₁ hq₂
  · have hodd : Odd ℓ := Nat.not_even_iff_odd.mp hev
    rw [auxFactorPos_of_odd hodd]
    exact filter_divisors_mul_q1 hm1 hℓ hp_mono hm_lt hp_prime hp_lt hq₁_gt hq₁

private lemma mk_span_X_pow_prod_oneSub_zpow {ℓ B : ℕ} {p : Fin ℓ → ℕ} (hB_ge : ∀ j, 1 ≤ p j)
    (hp_sum : ∀ i j : Fin ℓ, B ≤ p i + p j) (c : ℤ) (hc : c ^ 2 = 1) :
    Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries ℤ) ^ B})
        (((∏ j : Fin ℓ, oneSubXPowUnit (p j) ℤ ^ c : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)) =
      Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries ℤ) ^ B})
        (1 - (c : PowerSeries ℤ) * ∑ j : Fin ℓ, (PowerSeries.X : PowerSeries ℤ) ^ p j) := by
  classical
  let I : Ideal (PowerSeries ℤ) := Ideal.span {(PowerSeries.X : PowerSeries ℤ) ^ B}
  let π : PowerSeries ℤ →+* PowerSeries ℤ ⧸ I := Ideal.Quotient.mk I
  have hzero : ∀ i j : Fin ℓ,
      π ((PowerSeries.X : PowerSeries ℤ) ^ p i) *
        π ((PowerSeries.X : PowerSeries ℤ) ^ p j) = 0 := fun i j ↦ by
    rw [← map_mul, ← pow_add]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton.mpr (pow_dvd_pow _ (hp_sum i j)))
  have hunit_each : ∀ j : Fin ℓ,
      ((Units.map π.toMonoidHom (oneSubXPowUnit (p j) ℤ) ^ c :
          (PowerSeries ℤ ⧸ I)ˣ) : PowerSeries ℤ ⧸ I) =
        1 - (c : PowerSeries ℤ ⧸ I) * π ((PowerSeries.X : PowerSeries ℤ) ^ p j) := fun j ↦ by
    have hsq0 : π ((PowerSeries.X : PowerSeries ℤ) ^ p j) *
        π ((PowerSeries.X : PowerSeries ℤ) ^ p j) = 0 := hzero j j
    have hbase :
        ((Units.map π.toMonoidHom (oneSubXPowUnit (p j) ℤ) :
            (PowerSeries ℤ ⧸ I)ˣ) : PowerSeries ℤ ⧸ I) =
          1 - π ((PowerSeries.X : PowerSeries ℤ) ^ p j) := by
      simp [val_oneSubXPowUnit (hB_ge j)]
    rcases sq_eq_one_iff.mp hc with rfl | rfl
    · rw [zpow_one, hbase, Int.cast_one, one_mul]
    · rw [zpow_neg_one]
      set u : (PowerSeries ℤ ⧸ I)ˣ := Units.map π.toMonoidHom (oneSubXPowUnit (p j) ℤ)
      have huv : (u : PowerSeries ℤ ⧸ I) * (1 + π ((PowerSeries.X : PowerSeries ℤ) ^ p j)) = 1 := by
        rw [hbase]
        calc
          (1 - π ((PowerSeries.X : PowerSeries ℤ) ^ p j)) *
              (1 + π ((PowerSeries.X : PowerSeries ℤ) ^ p j))
              = 1 - π ((PowerSeries.X : PowerSeries ℤ) ^ p j) *
                  π ((PowerSeries.X : PowerSeries ℤ) ^ p j) := by ring
          _ = 1 := by rw [hsq0, sub_zero]
      calc
        ((u⁻¹ : (PowerSeries ℤ ⧸ I)ˣ) : PowerSeries ℤ ⧸ I)
            = ((u⁻¹ : (PowerSeries ℤ ⧸ I)ˣ) : PowerSeries ℤ ⧸ I) * 1 := (mul_one _).symm
        _ = ((u⁻¹ : (PowerSeries ℤ ⧸ I)ˣ) : PowerSeries ℤ ⧸ I) *
              ((u : PowerSeries ℤ ⧸ I) * (1 + π ((PowerSeries.X : PowerSeries ℤ) ^ p j))) := by
            rw [huv]
        _ = (((u⁻¹ * u : (PowerSeries ℤ ⧸ I)ˣ) : PowerSeries ℤ ⧸ I)) *
              (1 + π ((PowerSeries.X : PowerSeries ℤ) ^ p j)) := by
            rw [← mul_assoc, Units.val_mul]
        _ = 1 + π ((PowerSeries.X : PowerSeries ℤ) ^ p j) := by
            rw [inv_mul_cancel, Units.val_one, one_mul]
        _ = 1 - ((-1 : ℤ) : PowerSeries ℤ ⧸ I) * π ((PowerSeries.X : PowerSeries ℤ) ^ p j) := by
            push_cast
            ring
  have hprod_finset : ∀ S : Finset (Fin ℓ),
      ∏ j ∈ S, (1 - (c : PowerSeries ℤ ⧸ I) * π ((PowerSeries.X : PowerSeries ℤ) ^ p j)) =
        1 - (c : PowerSeries ℤ ⧸ I) *
          ∑ j ∈ S, π ((PowerSeries.X : PowerSeries ℤ) ^ p j) := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.prod_insert ha, ih, Finset.sum_insert ha]
      have hcross :
          (c : PowerSeries ℤ ⧸ I) * π ((PowerSeries.X : PowerSeries ℤ) ^ p a) *
              ((c : PowerSeries ℤ ⧸ I) *
                ∑ j ∈ S, π ((PowerSeries.X : PowerSeries ℤ) ^ p j)) = 0 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        calc
          (c : PowerSeries ℤ ⧸ I) * π ((PowerSeries.X : PowerSeries ℤ) ^ p a) *
              ((c : PowerSeries ℤ ⧸ I) * π ((PowerSeries.X : PowerSeries ℤ) ^ p j))
              = (c : PowerSeries ℤ ⧸ I) * (c : PowerSeries ℤ ⧸ I) *
                  (π ((PowerSeries.X : PowerSeries ℤ) ^ p a) *
                    π ((PowerSeries.X : PowerSeries ℤ) ^ p j)) := by ring
          _ = 0 := by rw [hzero a j, mul_zero]
      calc
        (1 - (c : PowerSeries ℤ ⧸ I) * π ((PowerSeries.X : PowerSeries ℤ) ^ p a)) *
            (1 - (c : PowerSeries ℤ ⧸ I) *
              ∑ j ∈ S, π ((PowerSeries.X : PowerSeries ℤ) ^ p j))
            = 1 - (c : PowerSeries ℤ ⧸ I) *
                (π ((PowerSeries.X : PowerSeries ℤ) ^ p a) +
                  ∑ j ∈ S, π ((PowerSeries.X : PowerSeries ℤ) ^ p j)) +
                ((c : PowerSeries ℤ ⧸ I) * π ((PowerSeries.X : PowerSeries ℤ) ^ p a) *
                  ((c : PowerSeries ℤ ⧸ I) *
                    ∑ j ∈ S, π ((PowerSeries.X : PowerSeries ℤ) ^ p j))) := by ring
        _ = 1 - (c : PowerSeries ℤ ⧸ I) *
              (π ((PowerSeries.X : PowerSeries ℤ) ^ p a) +
                ∑ j ∈ S, π ((PowerSeries.X : PowerSeries ℤ) ^ p j)) := by rw [hcross, add_zero]
  have hmap_prod :
      π ((∏ j : Fin ℓ, oneSubXPowUnit (p j) ℤ ^ c : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) =
        ∏ j : Fin ℓ,
          ((Units.map π.toMonoidHom (oneSubXPowUnit (p j) ℤ) ^ c :
            (PowerSeries ℤ ⧸ I)ˣ) : PowerSeries ℤ ⧸ I) := by
    have h1 :
        Units.map π.toMonoidHom (∏ j : Fin ℓ, oneSubXPowUnit (p j) ℤ ^ c) =
          ∏ j : Fin ℓ, Units.map π.toMonoidHom (oneSubXPowUnit (p j) ℤ) ^ c := by
      simp only [map_prod, map_zpow]
    have h2 := congrArg Units.val h1
    change π ((∏ j : Fin ℓ, oneSubXPowUnit (p j) ℤ ^ c : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) =
      (Units.coeHom (PowerSeries ℤ ⧸ I))
        (∏ j : Fin ℓ, Units.map π.toMonoidHom (oneSubXPowUnit (p j) ℤ) ^ c) at h2
    rwa [map_prod] at h2
  change π ((∏ j : Fin ℓ, oneSubXPowUnit (p j) ℤ ^ c : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) =
    π (1 - (c : PowerSeries ℤ) * ∑ j : Fin ℓ, (PowerSeries.X : PowerSeries ℤ) ^ p j)
  calc
    π ((∏ j : Fin ℓ, oneSubXPowUnit (p j) ℤ ^ c : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)
        = ∏ j : Fin ℓ,
            ((Units.map π.toMonoidHom (oneSubXPowUnit (p j) ℤ) ^ c :
              (PowerSeries ℤ ⧸ I)ˣ) : PowerSeries ℤ ⧸ I) := hmap_prod
    _ = ∏ j : Fin ℓ, (1 - (c : PowerSeries ℤ ⧸ I) * π ((PowerSeries.X : PowerSeries ℤ) ^ p j)) :=
          Finset.prod_congr rfl fun j _ ↦ hunit_each j
    _ = 1 - (c : PowerSeries ℤ ⧸ I) *
          ∑ j : Fin ℓ, π ((PowerSeries.X : PowerSeries ℤ) ^ p j) := hprod_finset Finset.univ
    _ = π (1 - (c : PowerSeries ℤ) * ∑ j : Fin ℓ, (PowerSeries.X : PowerSeries ℤ) ^ p j) := by
          simp

private lemma moebius_mul_div_prime_of_coprime {m m₁ p : ℕ} (hsq_m : Squarefree m)
    (hsq_m₁ : Squarefree m₁) (hcop : m.Coprime m₁) (hp : p.Prime) (hpm₁ : p ∣ m₁) :
    ArithmeticFunction.moebius ((m * m₁) / p) =
      -ArithmeticFunction.moebius m * ArithmeticFunction.moebius m₁ := by
  have hsq_prod : Squarefree (m * m₁) :=
    Nat.squarefree_mul_iff.mpr ⟨hcop, hsq_m, hsq_m₁⟩
  have hp_dvd : p ∣ m * m₁ := dvd_mul_of_dvd_right hpm₁ m
  have hmul_eq : p * ((m * m₁) / p) = m * m₁ := Nat.mul_div_cancel' hp_dvd
  have hcop_pq : p.Coprime ((m * m₁) / p) :=
    (Nat.squarefree_mul_iff.mp (hmul_eq.symm ▸ hsq_prod)).1
  have hmu_eq :
      ArithmeticFunction.moebius p * ArithmeticFunction.moebius ((m * m₁) / p) =
        ArithmeticFunction.moebius m * ArithmeticFunction.moebius m₁ := by
    rw [← ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_pq, hmul_eq,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop]
  rw [ArithmeticFunction.moebius_apply_prime hp] at hmu_eq
  linarith

private lemma mk_span_X_pow_auxFactor_common {m ℓ M : ℕ} {p : Fin ℓ → ℕ}
    (hm1 : 1 < m) (hsq : Squarefree m) (hℓ : 1 ≤ ℓ) (hp_mono : StrictMono p)
    (hp_prime : ∀ j, (p j).Prime) (hcop : m.Coprime M) (hsqM : Squarefree M)
    (hp_dvd : ∀ j : Fin ℓ, p j ∣ M)
    (hfilt : {d ∈ (m * M).divisors | d < 2 * p ⟨0, hℓ⟩} = m.divisors ∪ Finset.univ.image p ∧
      Disjoint m.divisors (Finset.univ.image p))
    (e : ℤ) (he : e * ArithmeticFunction.moebius M = -1) :
    ((∏ d ∈ (m * M).divisors with d < 2 * p ⟨0, hℓ⟩,
        Units.map
          (Ideal.Quotient.mk
            (Ideal.span {(PowerSeries.X : PowerSeries ℤ) ^ (2 * p ⟨0, hℓ⟩)})).toMonoidHom
          (oneSubXPowUnit d ℤ) ^ (e * ArithmeticFunction.moebius ((m * M) / d)) :
        (PowerSeries ℤ ⧸
          Ideal.span {(PowerSeries.X : PowerSeries ℤ) ^ (2 * p ⟨0, hℓ⟩)})ˣ) :
        PowerSeries ℤ ⧸ Ideal.span {(PowerSeries.X : PowerSeries ℤ) ^ (2 * p ⟨0, hℓ⟩)}) =
      Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries ℤ) ^ (2 * p ⟨0, hℓ⟩)})
        (recipCyclotomicSeries m ℤ *
          (1 - (ArithmeticFunction.moebius m : PowerSeries ℤ) *
            ∑ j : Fin ℓ, (PowerSeries.X : PowerSeries ℤ) ^ p j)) := by
  set B := 2 * p ⟨0, hℓ⟩
  let I : Ideal (PowerSeries ℤ) := Ideal.span {(PowerSeries.X : PowerSeries ℤ) ^ B}
  let π : PowerSeries ℤ →+* PowerSeries ℤ ⧸ I := Ideal.Quotient.mk I
  have hprod :
      (∏ d ∈ (m * M).divisors with d < B,
          Units.map π.toMonoidHom (oneSubXPowUnit d ℤ) ^
            (e * ArithmeticFunction.moebius ((m * M) / d))) =
        Units.map π.toMonoidHom (cyclotomicPowerSeriesUnit m ℤ)⁻¹ *
          Units.map π.toMonoidHom
            (∏ j : Fin ℓ, oneSubXPowUnit (p j) ℤ ^ ArithmeticFunction.moebius m) := by
    rw [hfilt.1, Finset.prod_union hfilt.2,
      Finset.prod_image (fun a _ b _ hab ↦ hp_mono.injective hab)]
    congr 1
    · rw [inv_cyclotomicPowerSeriesUnit_eq_prod_moebius (by omega : 2 ≤ m) ℤ, map_prod]
      refine Finset.prod_congr rfl fun d hd ↦ ?_
      have hdm : d ∣ m := (Nat.mem_divisors.mp hd).1
      have hdiv_eq : (m * M) / d = (m / d) * M := by
        rw [mul_comm m M, Nat.mul_div_assoc M hdm, mul_comm M (m / d)]
      have hcop_div : (m / d).Coprime M := hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hdm)
      have hexp :
          e * ArithmeticFunction.moebius ((m * M) / d) = -ArithmeticFunction.moebius (m / d) := by
        rw [hdiv_eq, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_div]
        calc
          e * (ArithmeticFunction.moebius (m / d) * ArithmeticFunction.moebius M)
              = ArithmeticFunction.moebius (m / d) * (e * ArithmeticFunction.moebius M) := by ring
          _ = ArithmeticFunction.moebius (m / d) * (-1) := by rw [he]
          _ = -ArithmeticFunction.moebius (m / d) := by ring
      rw [hexp, map_zpow]
    · rw [map_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hexp :
          e * ArithmeticFunction.moebius ((m * M) / p j) = ArithmeticFunction.moebius m := by
        rw [moebius_mul_div_prime_of_coprime hsq hsqM hcop (hp_prime j) (hp_dvd j)]
        calc
          e * (-ArithmeticFunction.moebius m * ArithmeticFunction.moebius M)
              = -(ArithmeticFunction.moebius m * (e * ArithmeticFunction.moebius M)) := by ring
          _ = -(ArithmeticFunction.moebius m * (-1)) := by rw [he]
          _ = ArithmeticFunction.moebius m := by ring
      rw [hexp, map_zpow]
  have hval := congrArg Units.val hprod
  simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, Units.val_mul,
    ← recipCyclotomicSeries_def] at hval
  have hp_ge1 : ∀ j : Fin ℓ, 1 ≤ p j := fun j ↦ (hp_prime j).one_le
  have hp_sum : ∀ i j : Fin ℓ, B ≤ p i + p j := fun i j ↦ by
    have hi : p ⟨0, hℓ⟩ ≤ p i := hp_mono.monotone (Nat.zero_le i.val)
    have hj : p ⟨0, hℓ⟩ ≤ p j := hp_mono.monotone (Nat.zero_le j.val)
    omega
  have hmu_sq : ArithmeticFunction.moebius m ^ 2 = 1 :=
    ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq
  have hrhs := mk_span_X_pow_prod_oneSub_zpow hp_ge1 hp_sum (ArithmeticFunction.moebius m) hmu_sq
  change π ((∏ j : Fin ℓ, oneSubXPowUnit (p j) ℤ ^ ArithmeticFunction.moebius m :
      (PowerSeries ℤ)ˣ) : PowerSeries ℤ) =
    π (1 - (ArithmeticFunction.moebius m : PowerSeries ℤ) *
      ∑ j : Fin ℓ, (PowerSeries.X : PowerSeries ℤ) ^ p j) at hrhs
  change _ = π (recipCyclotomicSeries m ℤ *
      (1 - (ArithmeticFunction.moebius m : PowerSeries ℤ) *
        ∑ j : Fin ℓ, (PowerSeries.X : PowerSeries ℤ) ^ p j))
  rw [map_mul, ← hrhs]
  exact hval

/-- Truncated congruence for `Φ_{m * auxFactorNeg ℓ p q₁ q₂}(X)` modulo `X ^ (2 * p₀)`. -/
theorem mk_span_X_pow_cyclotomic_mul_auxFactorNeg {m ℓ q₁ q₂ : ℕ} {p : Fin ℓ → ℕ}
    (hm1 : 1 < m) (hsq : Squarefree m) (hℓ : 1 ≤ ℓ) (hp_mono : StrictMono p)
    (hm_lt : m < p ⟨0, hℓ⟩) (hp_prime : ∀ j, (p j).Prime)
    (hp_lt : ∀ j, p j < 2 * p ⟨0, hℓ⟩) (hq₁_gt : 2 * p ⟨0, hℓ⟩ < q₁)
    (hq₁₂ : q₁ < q₂) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) :
    Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries ℤ) ^ (2 * p ⟨0, hℓ⟩)})
        ((Polynomial.cyclotomic (m * auxFactorNeg ℓ p q₁ q₂) ℤ : ℤ[X]) : PowerSeries ℤ) =
      Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries ℤ) ^ (2 * p ⟨0, hℓ⟩)})
        (recipCyclotomicSeries m ℤ *
          (1 - (ArithmeticFunction.moebius m : PowerSeries ℤ) *
            ∑ j : Fin ℓ, (PowerSeries.X : PowerSeries ℤ) ^ p j)) := by
  set m₁ := auxFactorNeg ℓ p q₁ q₂
  set B := 2 * p ⟨0, hℓ⟩
  have hcop : m.Coprime m₁ :=
    coprime_auxFactorNeg (by omega) hℓ hp_mono hm_lt hp_prime hq₁_gt hq₁₂ hq₁ hq₂
  have hsq₁ : Squarefree m₁ :=
    squarefree_auxFactorNeg hℓ hp_mono hp_prime hp_lt hq₁_gt hq₁₂ hq₁ hq₂
  have hmu₁ : ArithmeticFunction.moebius m₁ = -1 :=
    moebius_auxFactorNeg hℓ hp_mono hp_prime hp_lt hq₁_gt hq₁₂ hq₁ hq₂
  have hm₁_gt : B < m₁ := two_mul_lt_auxFactorNeg hℓ hp_prime hq₁_gt hq₁₂
  have hprod_ge2 : 2 ≤ m * m₁ := by nlinarith
  have hunit := map_mk_span_X_pow_cyclotomicPowerSeriesUnit (B := B) hprod_ge2 ℤ
  have hfilt :=
    filter_divisors_mul_auxFactorNeg_lt hm1 hℓ hp_mono hm_lt hp_prime hp_lt hq₁_gt hq₁₂ hq₁ hq₂
  have hp_dvd : ∀ j : Fin ℓ, p j ∣ m₁ := fun j ↦ by
    have hp_dvd_prod : p j ∣ ∏ i : Fin ℓ, p i :=
      Finset.dvd_prod_of_mem p (Finset.mem_univ j)
    dsimp only [m₁]
    rw [auxFactorNeg_def]
    split_ifs
    · exact dvd_mul_of_dvd_left hp_dvd_prod q₁
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp_dvd_prod q₁) q₂
  have hcommon := mk_span_X_pow_auxFactor_common hm1 hsq hℓ hp_mono hp_prime hcop hsq₁ hp_dvd hfilt
    1 (by rw [one_mul, hmu₁])
  have hunit_val := congrArg Units.val hunit
  simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    val_cyclotomicPowerSeriesUnit] at hunit_val
  rw [hunit_val]
  dsimp only [B]
  simpa only [one_mul, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass] using hcommon

/-- Truncated congruence for `recipCyclotomicSeries (m * auxFactorPos ℓ p q₁ q₂) ℤ` modulo
`X ^ (2 * p₀)`. -/
theorem mk_span_X_pow_recipCyclotomicSeries_mul_auxFactorPos {m ℓ q₁ q₂ : ℕ} {p : Fin ℓ → ℕ}
    (hm1 : 1 < m) (hsq : Squarefree m) (hℓ : 1 ≤ ℓ) (hp_mono : StrictMono p)
    (hm_lt : m < p ⟨0, hℓ⟩) (hp_prime : ∀ j, (p j).Prime)
    (hp_lt : ∀ j, p j < 2 * p ⟨0, hℓ⟩) (hq₁_gt : 2 * p ⟨0, hℓ⟩ < q₁)
    (hq₁₂ : q₁ < q₂) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) :
    Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries ℤ) ^ (2 * p ⟨0, hℓ⟩)})
        (recipCyclotomicSeries (m * auxFactorPos ℓ p q₁ q₂) ℤ) =
      Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries ℤ) ^ (2 * p ⟨0, hℓ⟩)})
        (recipCyclotomicSeries m ℤ *
          (1 - (ArithmeticFunction.moebius m : PowerSeries ℤ) *
            ∑ j : Fin ℓ, (PowerSeries.X : PowerSeries ℤ) ^ p j)) := by
  set mbar₁ := auxFactorPos ℓ p q₁ q₂
  set B := 2 * p ⟨0, hℓ⟩
  have hcop : m.Coprime mbar₁ :=
    coprime_auxFactorPos (by omega) hℓ hp_mono hm_lt hp_prime hq₁_gt hq₁₂ hq₁ hq₂
  have hsq₁ : Squarefree mbar₁ :=
    squarefree_auxFactorPos hℓ hp_mono hp_prime hp_lt hq₁_gt hq₁₂ hq₁ hq₂
  have hmu₁ : ArithmeticFunction.moebius mbar₁ = 1 :=
    moebius_auxFactorPos hℓ hp_mono hp_prime hp_lt hq₁_gt hq₁₂ hq₁ hq₂
  have hm₁_gt : B < mbar₁ := two_mul_lt_auxFactorPos hℓ hp_prime hq₁_gt hq₁₂
  have hprod_ge2 : 2 ≤ m * mbar₁ := by nlinarith
  have hunit := map_mk_span_X_pow_inv_cyclotomicPowerSeriesUnit (B := B) hprod_ge2 ℤ
  have hfilt :=
    filter_divisors_mul_auxFactorPos_lt hm1 hℓ hp_mono hm_lt hp_prime hp_lt hq₁_gt hq₁₂ hq₁ hq₂
  have hp_dvd : ∀ j : Fin ℓ, p j ∣ mbar₁ := fun j ↦ by
    have hp_dvd_prod : p j ∣ ∏ i : Fin ℓ, p i :=
      Finset.dvd_prod_of_mem p (Finset.mem_univ j)
    dsimp only [mbar₁]
    rw [auxFactorPos_def]
    split_ifs
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp_dvd_prod q₁) q₂
    · exact dvd_mul_of_dvd_left hp_dvd_prod q₁
  have hcommon := mk_span_X_pow_auxFactor_common hm1 hsq hℓ hp_mono hp_prime hcop hsq₁ hp_dvd hfilt
    (-1) (by rw [hmu₁, neg_one_mul])
  have hunit_val := congrArg Units.val hunit
  simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    ← recipCyclotomicSeries_def] at hunit_val
  rw [hunit_val]
  dsimp only [B]
  simpa only [neg_one_mul, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass] using hcommon

/-- For every `k < 2 * p₀`, `recipCyclotomicCoeff (m * auxFactorPos ℓ p q₁ q₂) k` equals
`cyclotomicCoeff (m * auxFactorNeg ℓ p q₁ q₂) k`. -/
theorem recipCyclotomicCoeff_mul_auxFactorPos_eq_cyclotomicCoeff {m ℓ q₁ q₂ k : ℕ}
    {p : Fin ℓ → ℕ} (hm1 : 1 < m) (hsq : Squarefree m) (hℓ : 1 ≤ ℓ)
    (hp_mono : StrictMono p) (hm_lt : m < p ⟨0, hℓ⟩) (hp_prime : ∀ j, (p j).Prime)
    (hp_lt : ∀ j, p j < 2 * p ⟨0, hℓ⟩) (hq₁_gt : 2 * p ⟨0, hℓ⟩ < q₁)
    (hq₁₂ : q₁ < q₂) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hk : k < 2 * p ⟨0, hℓ⟩) :
    recipCyclotomicCoeff (m * auxFactorPos ℓ p q₁ q₂) k =
      cyclotomicCoeff (m * auxFactorNeg ℓ p q₁ q₂) k := by
  have h1 := mk_span_X_pow_cyclotomic_mul_auxFactorNeg hm1 hsq hℓ hp_mono hm_lt hp_prime hp_lt
    hq₁_gt hq₁₂ hq₁ hq₂
  have h2 := mk_span_X_pow_recipCyclotomicSeries_mul_auxFactorPos hm1 hsq hℓ hp_mono hm_lt
    hp_prime hp_lt hq₁_gt hq₁₂ hq₁ hq₂
  have heq := (mk_span_X_pow_eq_iff (2 * p ⟨0, hℓ⟩) _ _).mp (h2.trans h1.symm) k hk
  rwa [← recipCyclotomicCoeff_def, Polynomial.coeff_coe, ← cyclotomicCoeff_def] at heq

/-- For `p_{ℓ - 1} ≤ k < 2 * p₀`, `cyclotomicCoeff (m * auxFactorNeg ℓ p q₁ q₂) k` equals
`recipCyclotomicCoeff m k - μ(m) * ℓ * recipCyclotomicCoeff m (k - 1)`. -/
theorem cyclotomicCoeff_mul_auxFactorNeg_eq_sub {m ℓ q₁ q₂ k : ℕ} {p : Fin ℓ → ℕ}
    (hm1 : 1 < m) (hsq : Squarefree m) (hℓ : 1 ≤ ℓ) (hp_mono : StrictMono p)
    (hm_lt : m < p ⟨0, hℓ⟩) (hp_prime : ∀ j, (p j).Prime)
    (hp_lt : ∀ j, p j < 2 * p ⟨0, hℓ⟩) (hp_mod : ∀ j, p j ≡ 1 [MOD m])
    (hq₁_gt : 2 * p ⟨0, hℓ⟩ < q₁) (hq₁₂ : q₁ < q₂) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hk_ge : p ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩ ≤ k) (hk_lt : k < 2 * p ⟨0, hℓ⟩) :
    cyclotomicCoeff (m * auxFactorNeg ℓ p q₁ q₂) k =
      recipCyclotomicCoeff m k -
        ArithmeticFunction.moebius m * (ℓ : ℤ) * recipCyclotomicCoeff m (k - 1) := by
  have hmk := mk_span_X_pow_cyclotomic_mul_auxFactorNeg hm1 hsq hℓ hp_mono hm_lt hp_prime hp_lt
    hq₁_gt hq₁₂ hq₁ hq₂
  have hcoeff := (mk_span_X_pow_eq_iff (2 * p ⟨0, hℓ⟩) _ _).mp hmk k hk_lt
  rw [Polynomial.coeff_coe, ← cyclotomicCoeff_def] at hcoeff
  rw [hcoeff, mul_sub, mul_one, map_sub, ← recipCyclotomicCoeff_def, ← mul_assoc,
    mul_comm (recipCyclotomicSeries m ℤ) (ArithmeticFunction.moebius m : PowerSeries ℤ),
    mul_assoc, PowerSeries.coeff_intCast_mul, Int.cast_id, Finset.mul_sum, map_sum]
  have hterm : ∀ j : Fin ℓ,
      PowerSeries.coeff k (recipCyclotomicSeries m ℤ * (PowerSeries.X : PowerSeries ℤ) ^ p j) =
        recipCyclotomicCoeff m (k - 1) := fun j ↦ by
    have hj_le_last : j ≤ ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩ := by
      change j.val ≤ ℓ - 1
      omega
    have hpj_le_k : p j ≤ k := (hp_mono.monotone hj_le_last).trans hk_ge
    have hpj_ge1 : 1 ≤ p j := (hp_prime j).one_le
    have hk_ge1 : 1 ≤ k := hpj_ge1.trans hpj_le_k
    rw [mul_comm, PowerSeries.coeff_X_pow_mul', ite_eq_left hpj_le_k, ← recipCyclotomicCoeff_def]
    refine recipCyclotomicCoeff_eq_of_modEq ?_
    have hadd_eq : (k - p j) + p j = (k - 1) + 1 := by omega
    have hmod_add : (k - p j) + p j ≡ (k - 1) + 1 [MOD m] := hadd_eq ▸ Nat.ModEq.refl _
    exact (hp_mod j).add_right_cancel hmod_add
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

/-- For `p_{ℓ - 1} ≤ k < 2 * p₀`, `recipCyclotomicCoeff (m * auxFactorPos ℓ p q₁ q₂) k` equals
`recipCyclotomicCoeff m k - μ(m) * ℓ * recipCyclotomicCoeff m (k - 1)`. -/
theorem recipCyclotomicCoeff_mul_auxFactorPos_eq_sub {m ℓ q₁ q₂ k : ℕ} {p : Fin ℓ → ℕ}
    (hm1 : 1 < m) (hsq : Squarefree m) (hℓ : 1 ≤ ℓ) (hp_mono : StrictMono p)
    (hm_lt : m < p ⟨0, hℓ⟩) (hp_prime : ∀ j, (p j).Prime)
    (hp_lt : ∀ j, p j < 2 * p ⟨0, hℓ⟩) (hp_mod : ∀ j, p j ≡ 1 [MOD m])
    (hq₁_gt : 2 * p ⟨0, hℓ⟩ < q₁) (hq₁₂ : q₁ < q₂) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hk_ge : p ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩ ≤ k) (hk_lt : k < 2 * p ⟨0, hℓ⟩) :
    recipCyclotomicCoeff (m * auxFactorPos ℓ p q₁ q₂) k =
      recipCyclotomicCoeff m k -
        ArithmeticFunction.moebius m * (ℓ : ℤ) * recipCyclotomicCoeff m (k - 1) := by
  rw [recipCyclotomicCoeff_mul_auxFactorPos_eq_cyclotomicCoeff hm1 hsq hℓ hp_mono hm_lt hp_prime
      hp_lt hq₁_gt hq₁₂ hq₁ hq₂ hk_lt,
    cyclotomicCoeff_mul_auxFactorNeg_eq_sub hm1 hsq hℓ hp_mono hm_lt hp_prime hp_lt hp_mod
      hq₁_gt hq₁₂ hq₁ hq₂ hk_ge hk_lt]

/-! ### Explicit evaluations at `p_{ℓ - 1}`, `p_{ℓ - 1} + 1`, and `p_{ℓ - 1} + q₄` -/

/-- For squarefree `m > 1` with `μ(m) = 1`, `cyclotomicCoeff (m * auxFactorNeg ℓ p q₁ q₂)` at
`k = p_{ℓ - 1}` equals `1 - ℓ` unconditionally (regardless of the parity of `m`). -/
theorem cyclotomicCoeff_mul_auxFactorNeg_last {m ℓ q₁ q₂ : ℕ} {p : Fin ℓ → ℕ}
    (hm1 : 1 < m) (hsq : Squarefree m) (hmu : ArithmeticFunction.moebius m = 1)
    (hℓ : 1 ≤ ℓ) (hp_mono : StrictMono p) (hm_lt : m < p ⟨0, hℓ⟩)
    (hp_prime : ∀ j, (p j).Prime) (hp_lt : ∀ j, p j < 2 * p ⟨0, hℓ⟩)
    (hp_mod : ∀ j, p j ≡ 1 [MOD m]) (hq₁_gt : 2 * p ⟨0, hℓ⟩ < q₁)
    (hq₁₂ : q₁ < q₂) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) :
    cyclotomicCoeff (m * auxFactorNeg ℓ p q₁ q₂) (p ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩) =
      1 - (ℓ : ℤ) := by
  set p_last := p ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩
  have hsub := cyclotomicCoeff_mul_auxFactorNeg_eq_sub hm1 hsq hℓ hp_mono hm_lt hp_prime hp_lt
    hp_mod hq₁_gt hq₁₂ hq₁ hq₂ le_rfl (hp_lt ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩)
  have hmod_last : p_last ≡ 1 [MOD m] := hp_mod ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩
  have hp_last_ge1 : 1 ≤ p_last := (hp_prime ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩).one_le
  have hmod_sub : p_last - 1 ≡ 0 [MOD m] := by
    have hadd_eq : (p_last - 1) + 1 = p_last := Nat.sub_add_cancel hp_last_ge1
    exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1)
      (by simpa [hadd_eq, zero_add] using hmod_last)
  have hc1 : recipCyclotomicCoeff m p_last = 1 :=
    recipCyclotomicCoeff_eq_one_of_modEq_one hm1 hsq hmu hmod_last
  have hc0 : recipCyclotomicCoeff m (p_last - 1) = 1 :=
    recipCyclotomicCoeff_eq_one_of_modEq_zero hm1 hmod_sub
  rw [hsub, hmu, hc1, hc0]
  ring

/-- For odd squarefree `m > 1` with `μ(m) = 1`, `cyclotomicCoeff (m * auxFactorNeg ℓ p q₁ q₂)` at
`k = p_{ℓ - 1} + 1` equals `1 - ℓ`. -/
theorem cyclotomicCoeff_mul_auxFactorNeg_last_add_one_of_odd {m ℓ q₁ q₂ : ℕ} {p : Fin ℓ → ℕ}
    (hm1 : 1 < m) (hsq : Squarefree m) (hmu : ArithmeticFunction.moebius m = 1) (hodd : Odd m)
    (hℓ : 1 ≤ ℓ) (hp_mono : StrictMono p) (hm_lt : m < p ⟨0, hℓ⟩)
    (hp_prime : ∀ j, (p j).Prime) (hp_lt : ∀ j, p j < 2 * p ⟨0, hℓ⟩)
    (hp_mod : ∀ j, p j ≡ 1 [MOD m]) (hq₁_gt : 2 * p ⟨0, hℓ⟩ < q₁)
    (hq₁₂ : q₁ < q₂) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hlast_lt : p ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩ + 1 < 2 * p ⟨0, hℓ⟩) :
    cyclotomicCoeff (m * auxFactorNeg ℓ p q₁ q₂) (p ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩ + 1) =
      1 - (ℓ : ℤ) := by
  set p_last := p ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩
  have hsub := cyclotomicCoeff_mul_auxFactorNeg_eq_sub hm1 hsq hℓ hp_mono hm_lt hp_prime hp_lt
    hp_mod hq₁_gt hq₁₂ hq₁ hq₂ (Nat.le_succ p_last) hlast_lt
  have hmod_last : p_last ≡ 1 [MOD m] := hp_mod ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩
  have hc2 : recipCyclotomicCoeff m (p_last + 1) = 1 :=
    recipCyclotomicCoeff_eq_one_of_modEq_two_of_odd hm1 hsq hmu hodd
      (hmod_last.add_right 1)
  have hc1 : recipCyclotomicCoeff m ((p_last + 1) - 1) = 1 := by
    rw [Nat.add_sub_cancel]
    exact recipCyclotomicCoeff_eq_one_of_modEq_one hm1 hsq hmu hmod_last
  rw [hsub, hmu, hc2, hc1]
  ring

/-- For even squarefree `m > 1` with `μ(m) = 1`, `cyclotomicCoeff (m * auxFactorNeg ℓ p q₁ q₂)` at
`k = p_{ℓ - 1} + 1` equals `-ℓ`. -/
theorem cyclotomicCoeff_mul_auxFactorNeg_last_add_one_of_even {m ℓ q₁ q₂ : ℕ} {p : Fin ℓ → ℕ}
    (hm1 : 1 < m) (hsq : Squarefree m) (hmu : ArithmeticFunction.moebius m = 1) (heven : Even m)
    (hℓ : 1 ≤ ℓ) (hp_mono : StrictMono p) (hm_lt : m < p ⟨0, hℓ⟩)
    (hp_prime : ∀ j, (p j).Prime) (hp_lt : ∀ j, p j < 2 * p ⟨0, hℓ⟩)
    (hp_mod : ∀ j, p j ≡ 1 [MOD m]) (hq₁_gt : 2 * p ⟨0, hℓ⟩ < q₁)
    (hq₁₂ : q₁ < q₂) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hlast_lt : p ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩ + 1 < 2 * p ⟨0, hℓ⟩) :
    cyclotomicCoeff (m * auxFactorNeg ℓ p q₁ q₂) (p ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩ + 1) =
      -(ℓ : ℤ) := by
  set p_last := p ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩
  have hsub := cyclotomicCoeff_mul_auxFactorNeg_eq_sub hm1 hsq hℓ hp_mono hm_lt hp_prime hp_lt
    hp_mod hq₁_gt hq₁₂ hq₁ hq₂ (Nat.le_succ p_last) hlast_lt
  have hmod_last : p_last ≡ 1 [MOD m] := hp_mod ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩
  have hc2 : recipCyclotomicCoeff m (p_last + 1) = 0 :=
    recipCyclotomicCoeff_eq_zero_of_modEq_two_of_even hm1 hsq hmu heven
      (hmod_last.add_right 1)
  have hc1 : recipCyclotomicCoeff m ((p_last + 1) - 1) = 1 := by
    rw [Nat.add_sub_cancel]
    exact recipCyclotomicCoeff_eq_one_of_modEq_one hm1 hsq hmu hmod_last
  rw [hsub, hmu, hc2, hc1]
  ring

/-- For squarefree `m > 1` with `μ(m) = 1` and smallest two prime divisors `q₃ < q₄`, if
`p_{ℓ - 1} + q₄ < 2 * p₀`, then `cyclotomicCoeff (m * auxFactorNeg ℓ p q₁ q₂)` at
`k = p_{ℓ - 1} + q₄` equals `ℓ - 1`. -/
theorem cyclotomicCoeff_mul_auxFactorNeg_last_add_sndMinPrime {m q₃ q₄ ℓ q₁ q₂ : ℕ}
    {p : Fin ℓ → ℕ} (hm1 : 1 < m) (hsq : Squarefree m) (hmu : ArithmeticFunction.moebius m = 1)
    (hq₃ : q₃.Prime) (hq₄ : q₄.Prime) (hq₃m : q₃ ∣ m) (hq₄m : q₄ ∣ m) (hqlt : q₃ < q₄)
    (hmin₃ : ∀ r : ℕ, r.Prime → r ∣ m → q₃ ≤ r)
    (hmin₄ : ∀ r : ℕ, r.Prime → r ∣ m → q₃ < r → q₄ ≤ r)
    (hℓ : 1 ≤ ℓ) (hp_mono : StrictMono p) (hm_lt : m < p ⟨0, hℓ⟩)
    (hp_prime : ∀ j, (p j).Prime) (hp_mod : ∀ j, p j ≡ 1 [MOD m])
    (hq₁_gt : 2 * p ⟨0, hℓ⟩ < q₁) (hq₁₂ : q₁ < q₂) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hlast_lt : p ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩ + q₄ < 2 * p ⟨0, hℓ⟩) :
    cyclotomicCoeff (m * auxFactorNeg ℓ p q₁ q₂) (p ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩ + q₄) =
      (ℓ : ℤ) - 1 := by
  set p_last := p ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩
  have hp_lt : ∀ j : Fin ℓ, p j < 2 * p ⟨0, hℓ⟩ := fun j ↦ by
    have hj_le : j ≤ ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩ := by
      change j.val ≤ ℓ - 1
      omega
    exact (hp_mono.monotone hj_le).trans_lt (by omega : p_last < 2 * p ⟨0, hℓ⟩)
  have hsub := cyclotomicCoeff_mul_auxFactorNeg_eq_sub hm1 hsq hℓ hp_mono hm_lt hp_prime hp_lt
    hp_mod hq₁_gt hq₁₂ hq₁ hq₂ (Nat.le_add_right p_last q₄) hlast_lt
  have hmod_last : p_last ≡ 1 [MOD m] := hp_mod ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩
  have hmod_add : p_last + q₄ ≡ q₄ + 1 [MOD m] := by
    simpa [add_comm] using hmod_last.add_right q₄
  have hmod_sub : (p_last + q₄) - 1 ≡ q₄ [MOD m] := by
    rw [Nat.add_sub_assoc hq₄.one_le]
    simpa [Nat.add_sub_cancel' hq₄.one_le] using hmod_last.add_right (q₄ - 1)
  have hc_hi : recipCyclotomicCoeff m (p_last + q₄) = -1 :=
    recipCyclotomicCoeff_eq_neg_one_of_modEq_sndMinPrime_add_one hm1 hsq hmu hq₃ hq₄ hq₃m hq₄m
      hqlt hmin₃ hmin₄ hmod_add
  have hc_lo : recipCyclotomicCoeff m ((p_last + q₄) - 1) = -1 :=
    recipCyclotomicCoeff_eq_neg_one_of_modEq_sndMinPrime hm1 hsq hmu hq₃ hq₄ hq₃m hq₄m hqlt
      hmin₃ hmin₄ hmod_sub
  rw [hsub, hmu, hc_hi, hc_lo]
  ring

/-- For squarefree `m > 1` with `μ(m) = 1`, `recipCyclotomicCoeff (m * auxFactorPos ℓ p q₁ q₂)` at
`k = p_{ℓ - 1}` equals `1 - ℓ` unconditionally (regardless of the parity of `m`). -/
theorem recipCyclotomicCoeff_mul_auxFactorPos_last {m ℓ q₁ q₂ : ℕ} {p : Fin ℓ → ℕ}
    (hm1 : 1 < m) (hsq : Squarefree m) (hmu : ArithmeticFunction.moebius m = 1)
    (hℓ : 1 ≤ ℓ) (hp_mono : StrictMono p) (hm_lt : m < p ⟨0, hℓ⟩)
    (hp_prime : ∀ j, (p j).Prime) (hp_lt : ∀ j, p j < 2 * p ⟨0, hℓ⟩)
    (hp_mod : ∀ j, p j ≡ 1 [MOD m]) (hq₁_gt : 2 * p ⟨0, hℓ⟩ < q₁)
    (hq₁₂ : q₁ < q₂) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) :
    recipCyclotomicCoeff (m * auxFactorPos ℓ p q₁ q₂) (p ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩) =
      1 - (ℓ : ℤ) := by
  rw [recipCyclotomicCoeff_mul_auxFactorPos_eq_cyclotomicCoeff hm1 hsq hℓ hp_mono hm_lt hp_prime
      hp_lt hq₁_gt hq₁₂ hq₁ hq₂ (hp_lt ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩),
    cyclotomicCoeff_mul_auxFactorNeg_last hm1 hsq hmu hℓ hp_mono hm_lt hp_prime hp_lt hp_mod
      hq₁_gt hq₁₂ hq₁ hq₂]

/-- For odd squarefree `m > 1` with `μ(m) = 1`,
`recipCyclotomicCoeff (m * auxFactorPos ℓ p q₁ q₂)` at `k = p_{ℓ - 1} + 1` equals `1 - ℓ`. -/
theorem recipCyclotomicCoeff_mul_auxFactorPos_last_add_one_of_odd {m ℓ q₁ q₂ : ℕ}
    {p : Fin ℓ → ℕ} (hm1 : 1 < m) (hsq : Squarefree m) (hmu : ArithmeticFunction.moebius m = 1)
    (hodd : Odd m) (hℓ : 1 ≤ ℓ) (hp_mono : StrictMono p) (hm_lt : m < p ⟨0, hℓ⟩)
    (hp_prime : ∀ j, (p j).Prime) (hp_lt : ∀ j, p j < 2 * p ⟨0, hℓ⟩)
    (hp_mod : ∀ j, p j ≡ 1 [MOD m]) (hq₁_gt : 2 * p ⟨0, hℓ⟩ < q₁)
    (hq₁₂ : q₁ < q₂) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hlast_lt : p ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩ + 1 < 2 * p ⟨0, hℓ⟩) :
    recipCyclotomicCoeff (m * auxFactorPos ℓ p q₁ q₂)
        (p ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩ + 1) =
      1 - (ℓ : ℤ) := by
  rw [recipCyclotomicCoeff_mul_auxFactorPos_eq_cyclotomicCoeff hm1 hsq hℓ hp_mono hm_lt hp_prime
      hp_lt hq₁_gt hq₁₂ hq₁ hq₂ hlast_lt,
    cyclotomicCoeff_mul_auxFactorNeg_last_add_one_of_odd hm1 hsq hmu hodd hℓ hp_mono hm_lt
      hp_prime hp_lt hp_mod hq₁_gt hq₁₂ hq₁ hq₂ hlast_lt]

/-- For even squarefree `m > 1` with `μ(m) = 1`,
`recipCyclotomicCoeff (m * auxFactorPos ℓ p q₁ q₂)` at `k = p_{ℓ - 1} + 1` equals `-ℓ`. -/
theorem recipCyclotomicCoeff_mul_auxFactorPos_last_add_one_of_even {m ℓ q₁ q₂ : ℕ}
    {p : Fin ℓ → ℕ} (hm1 : 1 < m) (hsq : Squarefree m) (hmu : ArithmeticFunction.moebius m = 1)
    (heven : Even m) (hℓ : 1 ≤ ℓ) (hp_mono : StrictMono p) (hm_lt : m < p ⟨0, hℓ⟩)
    (hp_prime : ∀ j, (p j).Prime) (hp_lt : ∀ j, p j < 2 * p ⟨0, hℓ⟩)
    (hp_mod : ∀ j, p j ≡ 1 [MOD m]) (hq₁_gt : 2 * p ⟨0, hℓ⟩ < q₁)
    (hq₁₂ : q₁ < q₂) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hlast_lt : p ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩ + 1 < 2 * p ⟨0, hℓ⟩) :
    recipCyclotomicCoeff (m * auxFactorPos ℓ p q₁ q₂)
        (p ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩ + 1) =
      -(ℓ : ℤ) := by
  rw [recipCyclotomicCoeff_mul_auxFactorPos_eq_cyclotomicCoeff hm1 hsq hℓ hp_mono hm_lt hp_prime
      hp_lt hq₁_gt hq₁₂ hq₁ hq₂ hlast_lt,
    cyclotomicCoeff_mul_auxFactorNeg_last_add_one_of_even hm1 hsq hmu heven hℓ hp_mono hm_lt
      hp_prime hp_lt hp_mod hq₁_gt hq₁₂ hq₁ hq₂ hlast_lt]

/-- For squarefree `m > 1` with `μ(m) = 1` and smallest two prime divisors `q₃ < q₄`, if
`p_{ℓ - 1} + q₄ < 2 * p₀`, then `recipCyclotomicCoeff (m * auxFactorPos ℓ p q₁ q₂)` at
`k = p_{ℓ - 1} + q₄` equals `ℓ - 1`. -/
theorem recipCyclotomicCoeff_mul_auxFactorPos_last_add_sndMinPrime {m q₃ q₄ ℓ q₁ q₂ : ℕ}
    {p : Fin ℓ → ℕ} (hm1 : 1 < m) (hsq : Squarefree m) (hmu : ArithmeticFunction.moebius m = 1)
    (hq₃ : q₃.Prime) (hq₄ : q₄.Prime) (hq₃m : q₃ ∣ m) (hq₄m : q₄ ∣ m) (hqlt : q₃ < q₄)
    (hmin₃ : ∀ r : ℕ, r.Prime → r ∣ m → q₃ ≤ r)
    (hmin₄ : ∀ r : ℕ, r.Prime → r ∣ m → q₃ < r → q₄ ≤ r)
    (hℓ : 1 ≤ ℓ) (hp_mono : StrictMono p) (hm_lt : m < p ⟨0, hℓ⟩)
    (hp_prime : ∀ j, (p j).Prime) (hp_mod : ∀ j, p j ≡ 1 [MOD m])
    (hq₁_gt : 2 * p ⟨0, hℓ⟩ < q₁) (hq₁₂ : q₁ < q₂) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hlast_lt : p ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩ + q₄ < 2 * p ⟨0, hℓ⟩) :
    recipCyclotomicCoeff (m * auxFactorPos ℓ p q₁ q₂)
        (p ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩ + q₄) =
      (ℓ : ℤ) - 1 := by
  have hp_lt : ∀ j : Fin ℓ, p j < 2 * p ⟨0, hℓ⟩ := fun j ↦ by
    have hj_le : j ≤ ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩ := by
      change j.val ≤ ℓ - 1
      omega
    exact (hp_mono.monotone hj_le).trans_lt
      (by omega : p ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩ < 2 * p ⟨0, hℓ⟩)
  rw [recipCyclotomicCoeff_mul_auxFactorPos_eq_cyclotomicCoeff hm1 hsq hℓ hp_mono hm_lt hp_prime
      hp_lt hq₁_gt hq₁₂ hq₁ hq₂ hlast_lt,
    cyclotomicCoeff_mul_auxFactorNeg_last_add_sndMinPrime hm1 hsq hmu hq₃ hq₄ hq₃m hq₄m hqlt
      hmin₃ hmin₄ hℓ hp_mono hm_lt hp_prime hp_mod hq₁_gt hq₁₂ hq₁ hq₂ hlast_lt]

/-! ### Headline progression theorems -/

private lemma arithProg_split_of_modEq {x s t : ℕ} (hts : t < s) (hxs_gt : s < x)
    (hx_mod : x ≡ t [MOD s]) :
    1 ≤ x / s ∧ s * (x / s) + t = x := by
  have hs_pos : 0 < s := by omega
  have hmod : x % s = t := by
    change x % s = t % s at hx_mod
    rwa [Nat.mod_eq_of_lt hts] at hx_mod
  refine ⟨(Nat.le_div_iff_mul_le hs_pos).mpr (by omega), ?_⟩
  rw [← hmod]
  exact Nat.div_add_mod x s

/-- For integers `m ≥ 1` and `s > t ≥ 0` with `gcd s t = 1`, both `S(m; s, t)` and
`R(m; s, t)` equal `Set.univ`. -/
theorem cyclotomicCoeffArithProgRange_and_recip_eq_univ {m s t : ℕ} (hm : 1 ≤ m) (hts : t < s)
    (hcop : s.Coprime t) :
    cyclotomicCoeffArithProgRange m s t = Set.univ ∧
      recipCyclotomicCoeffArithProgRange m s t = Set.univ := by
  have hs : 1 ≤ s := by omega
  obtain ⟨m', hm'1, hsq, hmu, hsub_a, hsub_c⟩ :=
    exists_squarefree_moebius_eq_one_subset (t := t) hm hs
  obtain ⟨q₃, q₄, hq₃, hq₄, hq₃m', hq₄m', hqlt, hmin₃, hmin₄⟩ :=
    exists_two_minPrime_of_moebius_eq_one hm'1 hsq hmu
  suffices hpair : ∀ z : ℤ,
      z ∈ cyclotomicCoeffArithProgRange m' s t ∧
        z ∈ recipCyclotomicCoeffArithProgRange m' s t by
    exact ⟨Set.eq_univ_iff_forall.mpr fun z ↦ hsub_a (hpair z).1,
      Set.eq_univ_iff_forall.mpr fun z ↦ hsub_c (hpair z).2⟩
  intro z
  set ℓ := z.natAbs + 1
  have hℓ : 1 ≤ ℓ := Nat.succ_pos _
  have hms : 1 ≤ m' * s := Nat.mul_pos (by omega) hs
  obtain ⟨N₀, hN₀⟩ :=
    exists_strictMono_primes_in_Ioo_modEq_one hms hℓ (by norm_num : (1 : ℝ) < 15 / 8)
  obtain ⟨n, hn⟩ :=
    exists_nat_gt (max N₀ (max (8 * (q₄ : ℝ)) (max (m' : ℝ) (s : ℝ))))
  have hn_N₀ : N₀ < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
  have hn_q₄ : 8 * (q₄ : ℝ) < (n : ℝ) :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hn
  have hn_m' : (m' : ℝ) < (n : ℝ) :=
    lt_of_le_of_lt (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hn
  have hn_s : (s : ℝ) < (n : ℝ) :=
    lt_of_le_of_lt (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hn
  obtain ⟨p, hp_mono, hp_prop⟩ := hN₀ n hn_N₀
  have hp_prime : ∀ j : Fin ℓ, (p j).Prime := fun j ↦ (hp_prop j).1
  have hp_mod_ms : ∀ j : Fin ℓ, p j ≡ 1 [MOD m' * s] := fun j ↦ (hp_prop j).2.2.2
  have hp_mod_m' : ∀ j : Fin ℓ, p j ≡ 1 [MOD m'] :=
    fun j ↦ (hp_mod_ms j).of_dvd (dvd_mul_right m' s)
  have hp_mod_s : ∀ j : Fin ℓ, p j ≡ 1 [MOD s] :=
    fun j ↦ (hp_mod_ms j).of_dvd (dvd_mul_left s m')
  have hn_lt_p₀ : n < p ⟨0, hℓ⟩ := by exact_mod_cast (hp_prop ⟨0, hℓ⟩).2.1
  have hm_lt : m' < p ⟨0, hℓ⟩ := lt_trans (by exact_mod_cast hn_m') hn_lt_p₀
  have hs_lt_p₀ : s < p ⟨0, hℓ⟩ := lt_trans (by exact_mod_cast hn_s) hn_lt_p₀
  have hlast_lt : p ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩ + q₄ < 2 * p ⟨0, hℓ⟩ := by
    have h1 : ((p ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩ : ℕ) : ℝ) < (15 / 8 : ℝ) * (n : ℝ) :=
      (hp_prop ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩).2.2.1
    have h2 : (n : ℝ) < (p ⟨0, hℓ⟩ : ℝ) := (hp_prop ⟨0, hℓ⟩).2.1
    exact_mod_cast (by linarith :
      (p ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩ : ℝ) + (q₄ : ℝ) < 2 * (p ⟨0, hℓ⟩ : ℝ))
  have hp_lt : ∀ j : Fin ℓ, p j < 2 * p ⟨0, hℓ⟩ := fun j ↦ by
    have hj_le : j ≤ ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩ := by
      change j.val ≤ ℓ - 1
      omega
    exact (hp_mono.monotone hj_le).trans_lt (by omega)
  obtain ⟨q₁, hq₁_gt, hq₁, hq₁_mod⟩ :=
    exists_prime_gt_and_modEq hs hcop.symm (2 * p ⟨0, hℓ⟩)
  obtain ⟨q₂, hq₁₂, hq₂, hq₂_mod⟩ :=
    exists_prime_gt_and_modEq hs (Nat.coprime_one_left s) q₁
  set m₁ := auxFactorNeg ℓ p q₁ q₂
  set mbar₁ := auxFactorPos ℓ p q₁ q₂
  have hm₁_gt_s : s < m₁ := by
    have h2p : 2 * p ⟨0, hℓ⟩ < m₁ := two_mul_lt_auxFactorNeg hℓ hp_prime hq₁_gt hq₁₂
    omega
  have hmbar₁_gt_s : s < mbar₁ := by
    have h2p : 2 * p ⟨0, hℓ⟩ < mbar₁ := two_mul_lt_auxFactorPos hℓ hp_prime hq₁_gt hq₁₂
    omega
  obtain ⟨hn₁, hm₁_eq⟩ :=
    arithProg_split_of_modEq hts hm₁_gt_s (auxFactorNeg_modEq hp_mod_s hq₁_mod hq₂_mod)
  obtain ⟨hn₂, hmbar₁_eq⟩ :=
    arithProg_split_of_modEq hts hmbar₁_gt_s (auxFactorPos_modEq hp_mod_s hq₁_mod hq₂_mod)
  rw [mem_cyclotomicCoeffArithProgRange_iff, mem_recipCyclotomicCoeffArithProgRange_iff]
  by_cases hz : 0 ≤ z
  · have hℓ_val : (ℓ : ℤ) - 1 = z := by
      have habs : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg hz
      dsimp [ℓ]
      omega
    refine ⟨⟨m₁ / s, hn₁, p ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩ + q₄, ?_⟩,
      ⟨mbar₁ / s, hn₂, p ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩ + q₄, ?_⟩⟩
    · rw [hm₁_eq, cyclotomicCoeff_mul_auxFactorNeg_last_add_sndMinPrime hm'1 hsq hmu hq₃ hq₄
        hq₃m' hq₄m' hqlt hmin₃ hmin₄ hℓ hp_mono hm_lt hp_prime hp_mod_m' hq₁_gt hq₁₂ hq₁ hq₂
        hlast_lt, hℓ_val]
    · rw [hmbar₁_eq, recipCyclotomicCoeff_mul_auxFactorPos_last_add_sndMinPrime hm'1 hsq hmu hq₃ hq₄
        hq₃m' hq₄m' hqlt hmin₃ hmin₄ hℓ hp_mono hm_lt hp_prime hp_mod_m' hq₁_gt hq₁₂ hq₁ hq₂
        hlast_lt, hℓ_val]
  · have hz_neg : z < 0 := not_le.mp hz
    have hℓ_val : 1 - (ℓ : ℤ) = z := by
      have habs : (z.natAbs : ℤ) = -z := Int.ofNat_natAbs_of_nonpos hz_neg.le
      dsimp [ℓ]
      omega
    refine ⟨⟨m₁ / s, hn₁, p ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩, ?_⟩,
      ⟨mbar₁ / s, hn₂, p ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩, ?_⟩⟩
    · rw [hm₁_eq, cyclotomicCoeff_mul_auxFactorNeg_last hm'1 hsq hmu hℓ hp_mono hm_lt hp_prime
        hp_lt hp_mod_m' hq₁_gt hq₁₂ hq₁ hq₂, hℓ_val]
    · rw [hmbar₁_eq, recipCyclotomicCoeff_mul_auxFactorPos_last hm'1 hsq hmu hℓ hp_mono hm_lt
        hp_prime hp_lt hp_mod_m' hq₁_gt hq₁₂ hq₁ hq₂, hℓ_val]

/-- For integers `m ≥ 1` and `s > t ≥ 0` with `gcd s t = 1`, `S(m; s, t) = Set.univ`. -/
theorem cyclotomicCoeffArithProgRange_eq_univ {m s t : ℕ} (hm : 1 ≤ m) (hts : t < s)
    (hcop : s.Coprime t) :
    cyclotomicCoeffArithProgRange m s t = Set.univ :=
  (cyclotomicCoeffArithProgRange_and_recip_eq_univ hm hts hcop).1

/-- For integers `m ≥ 1` and `s > t ≥ 0` with `gcd s t = 1`, `R(m; s, t) = Set.univ`. -/
theorem recipCyclotomicCoeffArithProgRange_eq_univ {m s t : ℕ} (hm : 1 ≤ m) (hts : t < s)
    (hcop : s.Coprime t) :
    recipCyclotomicCoeffArithProgRange m s t = Set.univ :=
  (cyclotomicCoeffArithProgRange_and_recip_eq_univ hm hts hcop).2

/-- For every integer `m ≥ 1`, `S(m) = Set.univ`. -/
theorem cyclotomicCoeffMulRange_eq_univ {m : ℕ} (hm : 1 ≤ m) :
    cyclotomicCoeffMulRange m = Set.univ := by
  have h :=
    cyclotomicCoeffArithProgRange_eq_univ (t := 0) hm zero_lt_one
      ((Nat.coprime_zero_right 1).mpr rfl)
  simpa [cyclotomicCoeffMulRange_def, cyclotomicCoeffArithProgRange_def] using h

/-- For every integer `m ≥ 1`, `R(m) = Set.univ`. -/
theorem recipCyclotomicCoeffMulRange_eq_univ {m : ℕ} (hm : 1 ≤ m) :
    recipCyclotomicCoeffMulRange m = Set.univ := by
  have h :=
    recipCyclotomicCoeffArithProgRange_eq_univ (t := 0) hm zero_lt_one
      ((Nat.coprime_zero_right 1).mpr rfl)
  simpa [recipCyclotomicCoeffMulRange_def, recipCyclotomicCoeffArithProgRange_def] using h

private lemma arithProg_eq_range_of_gcd_factor {F : ℕ → ℕ → ℤ} {s' t' : ℕ} (ht's' : t' < s') :
    let m := s'.gcd t'
    let s := s' / m
    let t := t' / m
    1 ≤ m ∧ t < s ∧ s.Coprime t ∧
      {z : ℤ | ∃ n : ℕ, 1 ≤ n ∧ ∃ k : ℕ, F (n * s' + t') k = z} =
        {z : ℤ | ∃ n : ℕ, 1 ≤ n ∧ ∃ k : ℕ, F (m * (s * n + t)) k = z} := by
  dsimp only
  set m := s'.gcd t'
  set s := s' / m
  set t := t' / m
  have hm_pos : 0 < m := Nat.gcd_pos_of_pos_left t' (by omega)
  have hms : m * s = s' := Nat.mul_div_cancel' (Nat.gcd_dvd_left s' t')
  have hmt : m * t = t' := Nat.mul_div_cancel' (Nat.gcd_dvd_right s' t')
  have hts : t < s := Nat.lt_of_mul_lt_mul_left (by rw [hms, hmt]; exact ht's')
  have hcop : s.Coprime t := Nat.coprime_div_gcd_div_gcd hm_pos
  refine ⟨hm_pos, hts, hcop, ?_⟩
  ext z
  simp only [Set.mem_ofPred_eq]
  constructor <;> rintro ⟨n, hn, k, hk⟩ <;> refine ⟨n, hn, k, ?_⟩
  · rwa [show m * (s * n + t) = n * s' + t' by rw [mul_add, hmt, ← hms]; ring]
  · rwa [show n * s' + t' = m * (s * n + t) by rw [mul_add, hmt, ← hms]; ring]

/-- Direct algebraic equivalence between the universal coprime scaled-progression statement
`S(m; s, t) = R(m; s, t) = Set.univ` and the universal non-coprime positive-parameter progression
statement `{a(n s + t, k) | n ≥ 1, k ≥ 0} = {c(n s + t, k) | n ≥ 1, k ≥ 0} = Set.univ`. -/
theorem cyclotomicCoeffArithProgRange_iff_posArithProg :
    (∀ m s t : ℕ, 1 ≤ m → t < s → s.Coprime t →
      cyclotomicCoeffArithProgRange m s t = Set.univ ∧
        recipCyclotomicCoeffArithProgRange m s t = Set.univ) ↔
    (∀ s t : ℕ, t < s →
      {z : ℤ | ∃ n : ℕ, 1 ≤ n ∧ ∃ k : ℕ, cyclotomicCoeff (n * s + t) k = z} = Set.univ ∧
        {z : ℤ | ∃ n : ℕ, 1 ≤ n ∧ ∃ k : ℕ, recipCyclotomicCoeff (n * s + t) k = z} =
          Set.univ) := by
  constructor
  · intro h1 s' t' ht's'
    obtain ⟨hm, hts, hcop, heq_a⟩ := arithProg_eq_range_of_gcd_factor (F := cyclotomicCoeff) ht's'
    obtain ⟨-, -, -, heq_c⟩ := arithProg_eq_range_of_gcd_factor (F := recipCyclotomicCoeff) ht's'
    obtain ⟨ha, hc⟩ := h1 (s'.gcd t') (s' / s'.gcd t') (t' / s'.gcd t') hm hts hcop
    rw [cyclotomicCoeffArithProgRange_def] at ha
    rw [recipCyclotomicCoeffArithProgRange_def] at hc
    exact ⟨heq_a.trans ha, heq_c.trans hc⟩
  · intro h2 m s t hm hts hcop
    have hmul : m * t < m * s := Nat.mul_lt_mul_of_pos_left hts hm
    obtain ⟨ha, hc⟩ := h2 (m * s) (m * t) hmul
    have hset_a :
        cyclotomicCoeffArithProgRange m s t =
          {z : ℤ | ∃ n : ℕ, 1 ≤ n ∧ ∃ k : ℕ, cyclotomicCoeff (n * (m * s) + m * t) k = z} := by
      ext z
      simp only [mem_cyclotomicCoeffArithProgRange_iff, Set.mem_ofPred_eq]
      constructor <;> rintro ⟨n, hn, k, hk⟩ <;> refine ⟨n, hn, k, ?_⟩
      · rwa [show n * (m * s) + m * t = m * (s * n + t) by ring]
      · rwa [show m * (s * n + t) = n * (m * s) + m * t by ring]
    have hset_c :
        recipCyclotomicCoeffArithProgRange m s t =
          {z : ℤ | ∃ n : ℕ, 1 ≤ n ∧ ∃ k : ℕ,
            recipCyclotomicCoeff (n * (m * s) + m * t) k = z} := by
      ext z
      simp only [mem_recipCyclotomicCoeffArithProgRange_iff, Set.mem_ofPred_eq]
      constructor <;> rintro ⟨n, hn, k, hk⟩ <;> refine ⟨n, hn, k, ?_⟩
      · rwa [show n * (m * s) + m * t = m * (s * n + t) by ring]
      · rwa [show m * (s * n + t) = n * (m * s) + m * t by ring]
    exact ⟨hset_a.trans ha, hset_c.trans hc⟩

/-- For any natural numbers `s > t`, every integer occurs as `cyclotomicCoeff (n * s + t) k`
with `1 ≤ n` and `k : ℕ`. -/
theorem cyclotomicCoeff_posArithProg_eq_univ {s t : ℕ} (hts : t < s) :
    {z : ℤ | ∃ n : ℕ, 1 ≤ n ∧ ∃ k : ℕ, cyclotomicCoeff (n * s + t) k = z} = Set.univ := by
  obtain ⟨hm, hts', hcop, heq⟩ := arithProg_eq_range_of_gcd_factor (F := cyclotomicCoeff) hts
  have h := cyclotomicCoeffArithProgRange_eq_univ hm hts' hcop
  rw [cyclotomicCoeffArithProgRange_def] at h
  exact heq.trans h

/-- For any natural numbers `s > t`, every integer occurs as `recipCyclotomicCoeff (n * s + t) k`
with `1 ≤ n` and `k : ℕ`. -/
theorem recipCyclotomicCoeff_posArithProg_eq_univ {s t : ℕ} (hts : t < s) :
    {z : ℤ | ∃ n : ℕ, 1 ≤ n ∧ ∃ k : ℕ, recipCyclotomicCoeff (n * s + t) k = z} = Set.univ := by
  obtain ⟨hm, hts', hcop, heq⟩ := arithProg_eq_range_of_gcd_factor (F := recipCyclotomicCoeff) hts
  have h := recipCyclotomicCoeffArithProgRange_eq_univ hm hts' hcop
  rw [recipCyclotomicCoeffArithProgRange_def] at h
  exact heq.trans h

/-- For any natural numbers `s > t`, `{a(n * s + t, k) | n, k : ℕ} = Set.univ`. -/
theorem cyclotomicCoeff_arithProg_eq_univ {s t : ℕ} (hts : t < s) :
    {z : ℤ | ∃ n k : ℕ, cyclotomicCoeff (n * s + t) k = z} = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun z ↦ ?_
  have hz : z ∈ {w : ℤ | ∃ n : ℕ, 1 ≤ n ∧ ∃ k : ℕ, cyclotomicCoeff (n * s + t) k = w} := by
    rw [cyclotomicCoeff_posArithProg_eq_univ hts]
    trivial
  obtain ⟨n, -, k, hk⟩ := hz
  exact ⟨n, k, hk⟩

/-- For any natural numbers `s > t`, `{c(n * s + t, k) | n, k : ℕ} = Set.univ`. -/
theorem recipCyclotomicCoeff_arithProg_eq_univ {s t : ℕ} (hts : t < s) :
    {z : ℤ | ∃ n k : ℕ, recipCyclotomicCoeff (n * s + t) k = z} = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun z ↦ ?_
  have hz :
      z ∈ {w : ℤ | ∃ n : ℕ, 1 ≤ n ∧ ∃ k : ℕ, recipCyclotomicCoeff (n * s + t) k = w} := by
    rw [recipCyclotomicCoeff_posArithProg_eq_univ hts]
    trivial
  obtain ⟨n, -, k, hk⟩ := hz
  exact ⟨n, k, hk⟩

/-- Combined statement for arbitrary natural numbers `s > t`: both
`{a(n * s + t, k) | n, k : ℕ}` and `{c(n * s + t, k) | n, k : ℕ}` equal `Set.univ`. -/
theorem cyclotomicCoeff_and_recip_arithProg_eq_univ {s t : ℕ} (hts : t < s) :
    {z : ℤ | ∃ n k : ℕ, cyclotomicCoeff (n * s + t) k = z} = Set.univ ∧
      {z : ℤ | ∃ n k : ℕ, recipCyclotomicCoeff (n * s + t) k = z} = Set.univ :=
  ⟨cyclotomicCoeff_arithProg_eq_univ hts, recipCyclotomicCoeff_arithProg_eq_univ hts⟩

/-- Integer-binder variant: for integers `s > t ≥ 0`, both
`{a(n * s.toNat + t.toNat, k) | n, k : ℕ}` and `{c(n * s.toNat + t.toNat, k) | n, k : ℕ}`
equal `Set.univ`. -/
theorem cyclotomicCoeff_intArithProg_eq_univ {s t : ℤ} (ht : 0 ≤ t) (hts : t < s) :
    {z : ℤ | ∃ n k : ℕ, cyclotomicCoeff (n * s.toNat + t.toNat) k = z} = Set.univ ∧
      {z : ℤ | ∃ n k : ℕ, recipCyclotomicCoeff (n * s.toNat + t.toNat) k = z} = Set.univ :=
  cyclotomicCoeff_and_recip_arithProg_eq_univ (by omega : t.toNat < s.toNat)

/-! ### Intended-domain non-vacuity checks -/

/-- Joint intended-domain non-vacuity check for `m = 6`, `s = 4`, `t = 3`: all hypotheses hold and
both `S(6; 4, 3)` and `R(6; 4, 3)` equal `Set.univ`. -/
theorem intendedDomain_witness_six_four_three :
    1 ≤ 6 ∧ 3 < 4 ∧ Nat.Coprime 4 3 ∧
      cyclotomicCoeffArithProgRange 6 4 3 = Set.univ ∧
      recipCyclotomicCoeffArithProgRange 6 4 3 = Set.univ :=
  ⟨by decide, by decide, by decide,
    cyclotomicCoeffArithProgRange_and_recip_eq_univ (by decide) (by decide) (by decide)⟩

/-- Non-coprime intended-domain witness for `s = 10`, `t = 6`: `gcd 10 6 ≠ 1`, yet both
`{a(10 n + 6, k) | n, k : ℕ}` and `{c(10 n + 6, k) | n, k : ℕ}` equal `Set.univ`. -/
theorem intendedDomain_witness_ten_six :
    6 < 10 ∧ ¬ Nat.Coprime 10 6 ∧
      {z : ℤ | ∃ n k : ℕ, cyclotomicCoeff (n * 10 + 6) k = z} = Set.univ ∧
      {z : ℤ | ∃ n k : ℕ, recipCyclotomicCoeff (n * 10 + 6) k = z} = Set.univ :=
  ⟨by decide, by decide, cyclotomicCoeff_and_recip_arithProg_eq_univ (by decide)⟩

end Papers.arxiv_0909_0995
