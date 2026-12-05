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

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Data.Set.Card
import Papers.arxiv_0905_3346.QuarticInsolvability
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Classification of Small Admissible Parameter Families ($n \le 16$ and $p \le 251$)

This module formalizes under standard Lean axioms the finite classifications of small admissible
parameter families for the positive-integer insolvable biquadratic Diophantine equation
$x^4 + 2 n x^2 y^2 + m y^4 = z^2$:

1. **Positive prime difference $m = n^2 - p > 0$ with $n \le 16$**: intrinsic predicate
   `Papers.«arxiv-0905.3346».IsPosSubPrimeExample`, direct derivation of insolvability in
   $(\mathbb{Z}^+)^3$ from `Papers.«arxiv-0905.3346».not_exists_pos_quartic_eq_sq`, and exact set
   equality and cardinality ($24$ triples) between
   `Papers.«arxiv-0905.3346».posSubPrimeExampleSet` and the explicit finite enumeration
   `Papers.«arxiv-0905.3346».posSubPrimeExamples24`.
2. **Negative prime difference $m = -N$ ($N = p - n^2 > 0$) with $p \le 251$**: intrinsic predicate
   `Papers.«arxiv-0905.3346».IsNegSubPrimeExample`, direct derivation of insolvability in
   $(\mathbb{Z}^+)^3$, verification of the Row 8 table discrepancy at $(79, 2, 73, -73)$ alongside
   the omitted tuple $(19, 4, 3, -3)$, and exact set equality and cardinality ($29$ tuples) between
   `Papers.«arxiv-0905.3346».negSubPrimeExampleSet` and
   `Papers.«arxiv-0905.3346».negSubPrimeExamples29`.

## Main declarations

- `Papers.«arxiv-0905.3346».IsPosSubPrimeExample`: admissible positive-difference prime parameter
  predicate $(n, p, m)$ with $m = n^2 - p > 0$ and $(n, p) \bmod (4, 8) \in \{(0, 3), (2, 7)\}$.
- `Papers.«arxiv-0905.3346».not_exists_pos_quartic_eq_sq_of_isPosSubPrimeExample`: insolvability
  of $x^4 + 2 n x^2 y^2 + m y^4 = z^2$ in $(\mathbb{Z}^+)^3$ for any `IsPosSubPrimeExample n p m`.
- `Papers.«arxiv-0905.3346».posSubPrimeExampleSet`,
  `Papers.«arxiv-0905.3346».posSubPrimeExamples24`: intrinsic bounded solution set ($n \le 16$)
  and explicit $24$-element `Finset`.
- `Papers.«arxiv-0905.3346».posSubPrimeExampleSet_eq`,
  `Papers.«arxiv-0905.3346».ncard_posSubPrimeExampleSet`: exact classification
  `posSubPrimeExampleSet = ↑posSubPrimeExamples24` and set cardinality $24$.
- `Papers.«arxiv-0905.3346».IsNegSubPrimeExample`: admissible negative-difference prime parameter
  predicate $(p, n, N, m)$ with $N = p - n^2 > 0$, $m = -N < 0$, and
  $(n, p) \bmod (4, 8) \in \{(0, 3), (2, 7)\}$.
- `Papers.«arxiv-0905.3346».not_exists_pos_quartic_eq_sq_of_isNegSubPrimeExample`: insolvability
  of $x^4 + 2 n x^2 y^2 + m y^4 = z^2$ in $(\mathbb{Z}^+)^3$ for any
  `IsNegSubPrimeExample p n N m`.
- `Papers.«arxiv-0905.3346».not_isNegSubPrimeExample_seventy_nine_two`,
  `Papers.«arxiv-0905.3346».mem_negSubPrimeExampleSet_nineteen_four`: verification that
  $(79, 2, 73, -73)$ is inadmissible ($79 - 2^2 = 75$ is composite) and that $(19, 4, 3, -3)$
  belongs to `negSubPrimeExampleSet`.
- `Papers.«arxiv-0905.3346».negSubPrimeExampleSet`,
  `Papers.«arxiv-0905.3346».negSubPrimeExamples29`: intrinsic bounded solution set ($p \le 251$)
  and explicit repaired $29$-element `Finset`.
- `Papers.«arxiv-0905.3346».negSubPrimeExampleSet_eq`,
  `Papers.«arxiv-0905.3346».ncard_negSubPrimeExampleSet`: exact classification
  `negSubPrimeExampleSet = ↑negSubPrimeExamples29` and set cardinality $29$.

## Source correspondence

Corresponds to Section 4 of `main.tex` (`arXiv:0905.3346v1`,
`main.tex:467-556`):
- Example family 4(i), positive prime $m = n^2 - p$ with $n \le 16$ (`main.tex:470-509`):
  `Papers.«arxiv-0905.3346».IsPosSubPrimeExample`,
  `Papers.«arxiv-0905.3346».isPosSubPrimeExample_def`,
  `Papers.«arxiv-0905.3346».isPosSubPrimeExample_iff`,
  `Papers.«arxiv-0905.3346».not_exists_pos_quartic_eq_sq_of_isPosSubPrimeExample`,
  `Papers.«arxiv-0905.3346».posSubPrimeExampleSet`,
  `Papers.«arxiv-0905.3346».posSubPrimeExampleSet_def`,
  `Papers.«arxiv-0905.3346».mem_posSubPrimeExampleSet_iff`,
  `Papers.«arxiv-0905.3346».posSubPrimeExamples24`,
  `Papers.«arxiv-0905.3346».posSubPrimeExamples24_def`,
  `Papers.«arxiv-0905.3346».card_posSubPrimeExamples24`,
  `Papers.«arxiv-0905.3346».posSubPrimeExampleSet_eq`,
  `Papers.«arxiv-0905.3346».finite_posSubPrimeExampleSet`,
  `Papers.«arxiv-0905.3346».ncard_posSubPrimeExampleSet`,
  `Papers.«arxiv-0905.3346».not_exists_pos_quartic_eq_sq_of_mem_posSubPrimeExampleSet`.
- Example family 4(ii), prime $N = p - n^2 > 0$, $m = -N$ with $p \le 251$ (`main.tex:511-556`):
  `Papers.«arxiv-0905.3346».IsNegSubPrimeExample`,
  `Papers.«arxiv-0905.3346».isNegSubPrimeExample_def`,
  `Papers.«arxiv-0905.3346».isNegSubPrimeExample_iff`,
  `Papers.«arxiv-0905.3346».not_exists_pos_quartic_eq_sq_of_isNegSubPrimeExample`,
  `Papers.«arxiv-0905.3346».negSubPrimeExampleSet`,
  `Papers.«arxiv-0905.3346».negSubPrimeExampleSet_def`,
  `Papers.«arxiv-0905.3346».mem_negSubPrimeExampleSet_iff`,
  `Papers.«arxiv-0905.3346».not_isNegSubPrimeExample_seventy_nine_two`,
  `Papers.«arxiv-0905.3346».mem_negSubPrimeExampleSet_nineteen_four`,
  `Papers.«arxiv-0905.3346».negSubPrimeExamples29`,
  `Papers.«arxiv-0905.3346».negSubPrimeExamples29_def`,
  `Papers.«arxiv-0905.3346».card_negSubPrimeExamples29`,
  `Papers.«arxiv-0905.3346».not_mem_negSubPrimeExamples29_seventy_nine_two`,
  `Papers.«arxiv-0905.3346».negSubPrimeExampleSet_eq`,
  `Papers.«arxiv-0905.3346».finite_negSubPrimeExampleSet`,
  `Papers.«arxiv-0905.3346».ncard_negSubPrimeExampleSet`,
  `Papers.«arxiv-0905.3346».not_exists_pos_quartic_eq_sq_of_mem_negSubPrimeExampleSet`.

## Formalization notes

- **Formalization note on Table 4(ii), Row 8 (`main.tex:511-556`, Row 8 at `main.tex:528`,
  `arXiv:0905.3346v1`)**: While the stated total of $29$ combinations for $p \le 251$ holds
  (`Papers.«arxiv-0905.3346».ncard_negSubPrimeExampleSet`), Row 8 of Table 4(ii) prints
  $(p, n, N, m) = (79, 2, 73, -73)$ (where $79 - 2^2 = 75 \neq 73$ is composite; see
  `Papers.«arxiv-0905.3346».not_isNegSubPrimeExample_seventy_nine_two`) and omits the valid
  combination $(p, n, N, m) = (19, 4, 3, -3)$
  (`Papers.«arxiv-0905.3346».mem_negSubPrimeExampleSet_nineteen_four`). Replacing Row 8 by
  $(19, 4, 3, -3)$ yields the exact $29$-element solution set
  (`Papers.«arxiv-0905.3346».negSubPrimeExampleSet_eq`).
-/

@[expose] public section

namespace Papers.arxiv_0905_3346

private lemma odd_of_quartic_cong {n p : ℤ}
    (hcong : (n ≡ 0 [ZMOD 4] ∧ p ≡ 3 [ZMOD 8]) ∨ (n ≡ 2 [ZMOD 4] ∧ p ≡ 7 [ZMOD 8])) :
    Odd p := by
  rcases hcong with ⟨-, hp8⟩ | ⟨-, hp8⟩ <;>
  · rw [Int.ModEq] at hp8
    exact Int.odd_iff.mpr (by omega)

private def smallPrimeTrial (k : ℤ) : Bool :=
  decide (2 ≤ k) &&
    (decide (k = 2) || decide (k % 2 ≠ 0)) &&
    (decide (k = 3) || decide (k % 3 ≠ 0)) &&
    (decide (k = 5) || decide (k % 5 ≠ 0)) &&
    (decide (k = 7) || decide (k % 7 ≠ 0)) &&
    (decide (k = 11) || decide (k % 11 ≠ 0)) &&
    (decide (k = 13) || decide (k % 13 ≠ 0))

private lemma eq_or_emod_ne_zero_of_prime {k : ℤ} (hk0 : 0 < k) (hk : Prime k)
    (q : ℕ) (hq : 1 < q) : k = q ∨ k % q ≠ 0 := by
  by_cases hmod : k % q = 0
  · left
    have hn : k.natAbs.Prime := Int.prime_iff_natAbs_prime.mp hk
    have hdvd : q ∣ k.natAbs := by
      apply Int.ofNat_dvd.mp
      rw [Int.natAbs_of_nonneg hk0.le]
      exact Int.dvd_of_emod_eq_zero hmod
    rcases hn.eq_one_or_self_of_dvd q hdvd with rfl | hq_eq <;> omega
  · exact Or.inr hmod

private lemma prime_iff_smallPrimeTrial_of_lt_289 {k : ℤ} (hk0 : 0 < k) (hk289 : k < 289) :
    Prime k ↔ smallPrimeTrial k = true := by
  simp only [smallPrimeTrial, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc]
  constructor
  · intro hk
    have hk2 : 2 ≤ k := by
      have := (Int.prime_iff_natAbs_prime.mp hk).two_le
      omega
    exact ⟨hk2,
      eq_or_emod_ne_zero_of_prime hk0 hk 2 (by omega),
      eq_or_emod_ne_zero_of_prime hk0 hk 3 (by omega),
      eq_or_emod_ne_zero_of_prime hk0 hk 5 (by omega),
      eq_or_emod_ne_zero_of_prime hk0 hk 7 (by omega),
      eq_or_emod_ne_zero_of_prime hk0 hk 11 (by omega),
      eq_or_emod_ne_zero_of_prime hk0 hk 13 (by omega)⟩
  · rintro ⟨hk2, h2, h3, h5, h7, h11, h13⟩
    rw [Int.prime_iff_natAbs_prime]
    by_contra hn_not
    let n : ℕ := k.natAbs
    have hn_eq : (n : ℤ) = k := Int.natAbs_of_nonneg hk0.le
    let q : ℕ := n.minFac
    have hq_prime : q.Prime := Nat.minFac_prime (by omega)
    have hq_dvd : q ∣ n := Nat.minFac_dvd n
    have hq_sq : q ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hn_not
    have hq_lt : q < 17 := by nlinarith
    have hq_two : 2 ≤ q := hq_prime.two_le
    have hq_lt_n : q < n := by nlinarith
    have hk_ne_q : k ≠ q := by omega
    have hk_mod_q : k % q = 0 := by
      rw [← hn_eq]
      exact Int.emod_eq_zero_of_dvd (Int.ofNat_dvd.mpr hq_dvd)
    have hsmall : ∀ i : Fin 17, (i : ℕ).Prime →
        (i : ℕ) = 2 ∨ (i : ℕ) = 3 ∨ (i : ℕ) = 5 ∨
        (i : ℕ) = 7 ∨ (i : ℕ) = 11 ∨ (i : ℕ) = 13 := by decide
    have hq_cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 :=
      hsmall ⟨q, hq_lt⟩ hq_prime
    rcases hq_cases with hq | hq | hq | hq | hq | hq <;>
    · rw [hq] at hk_ne_q hk_mod_q
      omega

/-! ### 1. Positive prime $m = n^2 - p$ with $n \le 16$ -/

/-- Admissible positive-difference parameter triple $(n, p, m) \in (\mathbb{Z}^+)^3$: both $p$ and
$m$ are prime in $\mathbb{Z}$, $m = n^2 - p$, and either
$(n \equiv 0 \pmod{4} \wedge p \equiv 3 \pmod{8})$ or
$(n \equiv 2 \pmod{4} \wedge p \equiv 7 \pmod{8})$. -/
def IsPosSubPrimeExample (n p m : ℤ) : Prop :=
  0 < n ∧ 0 < p ∧ 0 < m ∧ Prime p ∧ Prime m ∧ m = n ^ 2 - p ∧
    ((n ≡ 0 [ZMOD 4] ∧ p ≡ 3 [ZMOD 8]) ∨ (n ≡ 2 [ZMOD 4] ∧ p ≡ 7 [ZMOD 8]))

/-- Definitional unfolding of `Papers.«arxiv-0905.3346».IsPosSubPrimeExample`. -/
theorem isPosSubPrimeExample_def (n p m : ℤ) :
    IsPosSubPrimeExample n p m ↔
      0 < n ∧ 0 < p ∧ 0 < m ∧ Prime p ∧ Prime m ∧ m = n ^ 2 - p ∧
        ((n ≡ 0 [ZMOD 4] ∧ p ≡ 3 [ZMOD 8]) ∨ (n ≡ 2 [ZMOD 4] ∧ p ≡ 7 [ZMOD 8])) :=
  Iff.rfl

/-- Characterization of `Papers.«arxiv-0905.3346».IsPosSubPrimeExample` in terms of positivity,
primality, $m = n^2 - p$, and the joint modulo-$4$/modulo-$8$ congruence condition. -/
@[simp, grind =]
theorem isPosSubPrimeExample_iff {n p m : ℤ} :
    IsPosSubPrimeExample n p m ↔
      0 < n ∧ 0 < p ∧ 0 < m ∧ Prime p ∧ Prime m ∧ m = n ^ 2 - p ∧
        ((n ≡ 0 [ZMOD 4] ∧ p ≡ 3 [ZMOD 8]) ∨ (n ≡ 2 [ZMOD 4] ∧ p ≡ 7 [ZMOD 8])) :=
  Iff.rfl

/-- Every triple $(n, p, m)$ satisfying `Papers.«arxiv-0905.3346».IsPosSubPrimeExample` yields a
biquadratic Diophantine equation $x^4 + 2 n x^2 y^2 + m y^4 = z^2$ with no solution in
$(\mathbb{Z}^+)^3$. -/
theorem not_exists_pos_quartic_eq_sq_of_isPosSubPrimeExample {n p m : ℤ}
    (h : IsPosSubPrimeExample n p m) :
    ¬ ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      x ^ 4 + 2 * n * x ^ 2 * y ^ 2 + m * y ^ 4 = z ^ 2 := by
  obtain ⟨hn, hp_pos, hm_pos, hp, hm, hm_eq, hcong⟩ := h
  exact not_exists_pos_quartic_eq_sq hn hp_pos hp (odd_of_quartic_cong hcong) hcong
    (Or.inl ⟨hm_eq ▸ hm_pos, hm_eq, hm⟩)

/-- The set of all integer triples $(n, p, m)$ satisfying
`Papers.«arxiv-0905.3346».IsPosSubPrimeExample` with $n \le 16$. -/
def posSubPrimeExampleSet : Set (ℤ × ℤ × ℤ) :=
  { t | IsPosSubPrimeExample t.1 t.2.1 t.2.2 ∧ t.1 ≤ 16 }

/-- Definitional equality for `Papers.«arxiv-0905.3346».posSubPrimeExampleSet`. -/
theorem posSubPrimeExampleSet_def :
    posSubPrimeExampleSet = { t | IsPosSubPrimeExample t.1 t.2.1 t.2.2 ∧ t.1 ≤ 16 } :=
  rfl

/-- Membership criterion for `Papers.«arxiv-0905.3346».posSubPrimeExampleSet`. -/
@[simp, grind =]
theorem mem_posSubPrimeExampleSet_iff {t : ℤ × ℤ × ℤ} :
    t ∈ posSubPrimeExampleSet ↔ IsPosSubPrimeExample t.1 t.2.1 t.2.2 ∧ t.1 ≤ 16 :=
  Iff.rfl

/-- Explicit finite set of the $24$ admissible positive-difference triples $(n, p, m)$ with
$n \le 16$. -/
def posSubPrimeExamples24 : Finset (ℤ × ℤ × ℤ) :=
  {(4, 3, 13), (4, 11, 5), (6, 7, 29), (6, 23, 13), (6, 31, 5), (8, 3, 61), (8, 11, 53),
   (8, 59, 5), (10, 47, 53), (10, 71, 29), (12, 43, 101), (12, 83, 61), (12, 107, 37),
   (12, 131, 13), (12, 139, 5), (14, 23, 173), (14, 47, 149), (14, 167, 29), (14, 191, 5),
   (16, 59, 197), (16, 83, 173), (16, 107, 149), (16, 227, 29), (16, 251, 5)}

/-- Definitional unfolding of `Papers.«arxiv-0905.3346».posSubPrimeExamples24`. -/
theorem posSubPrimeExamples24_def :
    posSubPrimeExamples24 =
      {(4, 3, 13), (4, 11, 5), (6, 7, 29), (6, 23, 13), (6, 31, 5), (8, 3, 61), (8, 11, 53),
       (8, 59, 5), (10, 47, 53), (10, 71, 29), (12, 43, 101), (12, 83, 61), (12, 107, 37),
       (12, 131, 13), (12, 139, 5), (14, 23, 173), (14, 47, 149), (14, 167, 29), (14, 191, 5),
       (16, 59, 197), (16, 83, 173), (16, 107, 149), (16, 227, 29), (16, 251, 5)} :=
  rfl

/-- The explicit finite set `Papers.«arxiv-0905.3346».posSubPrimeExamples24` has cardinality $24$.
-/
@[simp]
theorem card_posSubPrimeExamples24 : posSubPrimeExamples24.card = 24 := by
  decide

private lemma mem_posSubPrimeExamples24_of_param (n₀ r₀ : ℤ)
    (hcheck : ∀ b : Fin 32,
      0 < n₀ ^ 2 - (8 * (b : ℤ) + r₀) →
      smallPrimeTrial (8 * (b : ℤ) + r₀) = true →
      smallPrimeTrial (n₀ ^ 2 - (8 * (b : ℤ) + r₀)) = true →
      (n₀, 8 * (b : ℤ) + r₀, n₀ ^ 2 - (8 * (b : ℤ) + r₀)) ∈ posSubPrimeExamples24)
    {n p m : ℤ} (hn : n = n₀) (hp0 : 0 < p) (hm0 : 0 < m)
    (hp : Prime p) (hm : Prime m) (hm_eq : m = n ^ 2 - p)
    (hpr : p ≡ r₀ [ZMOD 8]) (hr₀ : 0 ≤ r₀ ∧ r₀ < 8) (hn₀ : 0 < n₀ ∧ n₀ ≤ 16) :
    (n, p, m) ∈ posSubPrimeExamples24 := by
  subst hn hm_eq
  rw [Int.ModEq] at hpr
  have hp_lt : p < 256 := by nlinarith
  have hm_lt : n ^ 2 - p < 256 := by nlinarith
  have hp_tr : smallPrimeTrial p = true :=
    (prime_iff_smallPrimeTrial_of_lt_289 hp0 (by omega)).mp hp
  have hm_tr : smallPrimeTrial (n ^ 2 - p) = true :=
    (prime_iff_smallPrimeTrial_of_lt_289 hm0 (by omega)).mp hm
  let b : ℕ := (p / 8).natAbs
  have hb_lt : b < 32 := by omega
  have hp_eq : p = 8 * ((⟨b, hb_lt⟩ : Fin 32) : ℤ) + r₀ := by
    simp only [b]
    omega
  rw [hp_eq] at hm0 hp_tr hm_tr ⊢
  exact hcheck ⟨b, hb_lt⟩ hm0 hp_tr hm_tr

private lemma posSubPrimeExamples24_valid :
    ∀ t ∈ posSubPrimeExamples24, IsPosSubPrimeExample t.1 t.2.1 t.2.2 ∧ t.1 ≤ 16 := by
  have hdec : ∀ t ∈ posSubPrimeExamples24,
      0 < t.1 ∧ 0 < t.2.1 ∧ t.2.1 < 289 ∧ 0 < t.2.2 ∧ t.2.2 < 289 ∧
      smallPrimeTrial t.2.1 = true ∧ smallPrimeTrial t.2.2 = true ∧
      t.2.2 = t.1 ^ 2 - t.2.1 ∧
      ((t.1 ≡ 0 [ZMOD 4] ∧ t.2.1 ≡ 3 [ZMOD 8]) ∨
        (t.1 ≡ 2 [ZMOD 4] ∧ t.2.1 ≡ 7 [ZMOD 8])) ∧
      t.1 ≤ 16 := by decide
  intro t ht
  obtain ⟨hn0, hp0, hp289, hm0, hm289, hpt, hmt, hmeq, hcong, hn16⟩ := hdec t ht
  exact ⟨⟨hn0, hp0, hm0, (prime_iff_smallPrimeTrial_of_lt_289 hp0 hp289).mpr hpt,
    (prime_iff_smallPrimeTrial_of_lt_289 hm0 hm289).mpr hmt, hmeq, hcong⟩, hn16⟩

/-- Exact classification of positive-difference prime parameter triples with $n \le 16$:
`Papers.«arxiv-0905.3346».posSubPrimeExampleSet` coincides with
`Papers.«arxiv-0905.3346».posSubPrimeExamples24`. -/
theorem posSubPrimeExampleSet_eq :
    posSubPrimeExampleSet = (posSubPrimeExamples24 : Set (ℤ × ℤ × ℤ)) := by
  ext ⟨n, p, m⟩
  simp only [mem_posSubPrimeExampleSet_iff, Finset.mem_coe]
  constructor
  · rintro ⟨⟨hn0, hp0, hm0, hp, hm, hm_eq, hcong⟩, hn16⟩
    rcases hcong with ⟨hn4, hp8⟩ | ⟨hn4, hp8⟩
    · have hn_cases : n = 4 ∨ n = 8 ∨ n = 12 ∨ n = 16 := by rw [Int.ModEq] at hn4; omega
      rcases hn_cases with hn | hn | hn | hn
      · exact mem_posSubPrimeExamples24_of_param 4 3 (by decide)
          hn hp0 hm0 hp hm hm_eq hp8 (by omega) (by omega)
      · exact mem_posSubPrimeExamples24_of_param 8 3 (by decide)
          hn hp0 hm0 hp hm hm_eq hp8 (by omega) (by omega)
      · exact mem_posSubPrimeExamples24_of_param 12 3 (by decide)
          hn hp0 hm0 hp hm hm_eq hp8 (by omega) (by omega)
      · exact mem_posSubPrimeExamples24_of_param 16 3 (by decide)
          hn hp0 hm0 hp hm hm_eq hp8 (by omega) (by omega)
    · have hn_cases : n = 2 ∨ n = 6 ∨ n = 10 ∨ n = 14 := by rw [Int.ModEq] at hn4; omega
      rcases hn_cases with hn | hn | hn | hn
      · exact mem_posSubPrimeExamples24_of_param 2 7 (by decide)
          hn hp0 hm0 hp hm hm_eq hp8 (by omega) (by omega)
      · exact mem_posSubPrimeExamples24_of_param 6 7 (by decide)
          hn hp0 hm0 hp hm hm_eq hp8 (by omega) (by omega)
      · exact mem_posSubPrimeExamples24_of_param 10 7 (by decide)
          hn hp0 hm0 hp hm hm_eq hp8 (by omega) (by omega)
      · exact mem_posSubPrimeExamples24_of_param 14 7 (by decide)
          hn hp0 hm0 hp hm hm_eq hp8 (by omega) (by omega)
  · intro ht
    exact posSubPrimeExamples24_valid (n, p, m) ht

/-- The bounded solution set `Papers.«arxiv-0905.3346».posSubPrimeExampleSet` is finite. -/
theorem finite_posSubPrimeExampleSet : posSubPrimeExampleSet.Finite := by
  rw [posSubPrimeExampleSet_eq]
  exact posSubPrimeExamples24.finite_toSet

/-- There are exactly $24$ admissible positive-difference triples $(n, p, m)$ with $n \le 16$. -/
theorem ncard_posSubPrimeExampleSet : posSubPrimeExampleSet.ncard = 24 := by
  rw [posSubPrimeExampleSet_eq, Set.ncard_coe_finset, card_posSubPrimeExamples24]

/-- For every triple $t = (n, p, m) \in \mathrm{posSubPrimeExampleSet}$, the biquadratic equation
$x^4 + 2 n x^2 y^2 + m y^4 = z^2$ has no solution in $(\mathbb{Z}^+)^3$. -/
theorem not_exists_pos_quartic_eq_sq_of_mem_posSubPrimeExampleSet {t : ℤ × ℤ × ℤ}
    (ht : t ∈ posSubPrimeExampleSet) :
    ¬ ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      x ^ 4 + 2 * t.1 * x ^ 2 * y ^ 2 + t.2.2 * y ^ 4 = z ^ 2 :=
  not_exists_pos_quartic_eq_sq_of_isPosSubPrimeExample ht.1

/-! ### 2. Prime $N = p - n^2 > 0$, $m = -N$ with $p \le 251$ -/

/-- Admissible negative-difference parameter tuple $(p, n, N, m) \in \mathbb{Z}^4$: $n, p, N > 0$,
$m < 0$, both $p$ and $N$ are prime in $\mathbb{Z}$, $N = p - n^2$, $m = -N$, and either
$(n \equiv 0 \pmod{4} \wedge p \equiv 3 \pmod{8})$ or
$(n \equiv 2 \pmod{4} \wedge p \equiv 7 \pmod{8})$. -/
def IsNegSubPrimeExample (p n N m : ℤ) : Prop :=
  0 < n ∧ 0 < p ∧ 0 < N ∧ m < 0 ∧ Prime p ∧ Prime N ∧ N = p - n ^ 2 ∧ m = -N ∧
    ((n ≡ 0 [ZMOD 4] ∧ p ≡ 3 [ZMOD 8]) ∨ (n ≡ 2 [ZMOD 4] ∧ p ≡ 7 [ZMOD 8]))

/-- Definitional unfolding of `Papers.«arxiv-0905.3346».IsNegSubPrimeExample`. -/
theorem isNegSubPrimeExample_def (p n N m : ℤ) :
    IsNegSubPrimeExample p n N m ↔
      0 < n ∧ 0 < p ∧ 0 < N ∧ m < 0 ∧ Prime p ∧ Prime N ∧ N = p - n ^ 2 ∧ m = -N ∧
        ((n ≡ 0 [ZMOD 4] ∧ p ≡ 3 [ZMOD 8]) ∨ (n ≡ 2 [ZMOD 4] ∧ p ≡ 7 [ZMOD 8])) :=
  Iff.rfl

/-- Characterization of `Papers.«arxiv-0905.3346».IsNegSubPrimeExample` in terms of sign
conditions, primality of $p$ and $N$, $N = p - n^2$, $m = -N$, and the joint modulo-$4$/modulo-$8$
congruence condition. -/
@[simp, grind =]
theorem isNegSubPrimeExample_iff {p n N m : ℤ} :
    IsNegSubPrimeExample p n N m ↔
      0 < n ∧ 0 < p ∧ 0 < N ∧ m < 0 ∧ Prime p ∧ Prime N ∧ N = p - n ^ 2 ∧ m = -N ∧
        ((n ≡ 0 [ZMOD 4] ∧ p ≡ 3 [ZMOD 8]) ∨ (n ≡ 2 [ZMOD 4] ∧ p ≡ 7 [ZMOD 8])) :=
  Iff.rfl

/-- Every tuple $(p, n, N, m)$ satisfying `Papers.«arxiv-0905.3346».IsNegSubPrimeExample` yields a
biquadratic Diophantine equation $x^4 + 2 n x^2 y^2 + m y^4 = z^2$ with no solution in
$(\mathbb{Z}^+)^3$. -/
theorem not_exists_pos_quartic_eq_sq_of_isNegSubPrimeExample {p n N m : ℤ}
    (h : IsNegSubPrimeExample p n N m) :
    ¬ ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      x ^ 4 + 2 * n * x ^ 2 * y ^ 2 + m * y ^ 4 = z ^ 2 := by
  obtain ⟨hn, hp_pos, hN_pos, -, hp, hN, hN_eq, hm_eq, hcong⟩ := h
  exact not_exists_pos_quartic_eq_sq hn hp_pos hp (odd_of_quartic_cong hcong) hcong
    (Or.inr ⟨by omega, N, hN_pos, by omega, by omega, hN⟩)

/-- The set of all integer tuples $(p, n, N, m)$ satisfying
`Papers.«arxiv-0905.3346».IsNegSubPrimeExample` with $p \le 251$. -/
def negSubPrimeExampleSet : Set (ℤ × ℤ × ℤ × ℤ) :=
  { t | IsNegSubPrimeExample t.1 t.2.1 t.2.2.1 t.2.2.2 ∧ t.1 ≤ 251 }

/-- Definitional equality for `Papers.«arxiv-0905.3346».negSubPrimeExampleSet`. -/
theorem negSubPrimeExampleSet_def :
    negSubPrimeExampleSet =
      { t | IsNegSubPrimeExample t.1 t.2.1 t.2.2.1 t.2.2.2 ∧ t.1 ≤ 251 } :=
  rfl

/-- Membership criterion for `Papers.«arxiv-0905.3346».negSubPrimeExampleSet`. -/
@[simp, grind =]
theorem mem_negSubPrimeExampleSet_iff {t : ℤ × ℤ × ℤ × ℤ} :
    t ∈ negSubPrimeExampleSet ↔
      IsNegSubPrimeExample t.1 t.2.1 t.2.2.1 t.2.2.2 ∧ t.1 ≤ 251 :=
  Iff.rfl

/-- Disproof of $(p, n, N, m) = (79, 2, 73, -73)$: the tuple does not satisfy
`Papers.«arxiv-0905.3346».IsNegSubPrimeExample`, since $79 - 2^2 = 75 \neq 73$ and $75$ is not
prime in $\mathbb{Z}$. -/
theorem not_isNegSubPrimeExample_seventy_nine_two :
    ¬ IsNegSubPrimeExample 79 2 73 (-73) ∧
      (79 : ℤ) - 2 ^ 2 = 75 ∧
      ¬ Prime ((79 : ℤ) - 2 ^ 2) := by
  refine ⟨?_, by norm_num, by decide⟩
  rw [isNegSubPrimeExample_iff]
  omega

/-- The tuple $(p, n, N, m) = (19, 4, 3, -3)$ belongs to
`Papers.«arxiv-0905.3346».negSubPrimeExampleSet`. -/
theorem mem_negSubPrimeExampleSet_nineteen_four :
    ((19 : ℤ), (4 : ℤ), (3 : ℤ), (-3 : ℤ)) ∈ negSubPrimeExampleSet := by
  rw [mem_negSubPrimeExampleSet_iff, isNegSubPrimeExample_iff]
  exact ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide,
    by norm_num, by norm_num, Or.inl ⟨rfl, rfl⟩⟩, by norm_num⟩

/-- Explicit finite set of the $29$ admissible negative-difference tuples $(p, n, N, m)$ with
$p \le 251$. -/
def negSubPrimeExamples29 : Finset (ℤ × ℤ × ℤ × ℤ) :=
  {(7, 2, 3, -3), (19, 4, 3, -3), (23, 2, 19, -19), (47, 2, 43, -43), (47, 6, 11, -11),
   (59, 4, 43, -43), (67, 8, 3, -3), (71, 2, 67, -67), (79, 6, 43, -43), (83, 4, 67, -67),
   (83, 8, 19, -19), (103, 6, 67, -67), (103, 10, 3, -3), (107, 8, 43, -43), (131, 8, 67, -67),
   (163, 12, 19, -19), (167, 2, 163, -163), (167, 6, 131, -131), (167, 10, 67, -67),
   (179, 4, 163, -163), (199, 6, 163, -163), (199, 14, 3, -3), (211, 12, 67, -67),
   (227, 4, 211, -211), (227, 8, 163, -163), (227, 12, 83, -83), (239, 10, 139, -139),
   (239, 14, 43, -43), (251, 12, 107, -107)}

/-- Definitional unfolding of `Papers.«arxiv-0905.3346».negSubPrimeExamples29`. -/
theorem negSubPrimeExamples29_def :
    negSubPrimeExamples29 =
      {(7, 2, 3, -3), (19, 4, 3, -3), (23, 2, 19, -19), (47, 2, 43, -43), (47, 6, 11, -11),
       (59, 4, 43, -43), (67, 8, 3, -3), (71, 2, 67, -67), (79, 6, 43, -43), (83, 4, 67, -67),
       (83, 8, 19, -19), (103, 6, 67, -67), (103, 10, 3, -3), (107, 8, 43, -43),
       (131, 8, 67, -67), (163, 12, 19, -19), (167, 2, 163, -163), (167, 6, 131, -131),
       (167, 10, 67, -67), (179, 4, 163, -163), (199, 6, 163, -163), (199, 14, 3, -3),
       (211, 12, 67, -67), (227, 4, 211, -211), (227, 8, 163, -163), (227, 12, 83, -83),
       (239, 10, 139, -139), (239, 14, 43, -43), (251, 12, 107, -107)} :=
  rfl

/-- The explicit finite set `Papers.«arxiv-0905.3346».negSubPrimeExamples29` has cardinality $29$.
-/
@[simp]
theorem card_negSubPrimeExamples29 : negSubPrimeExamples29.card = 29 := by
  decide

/-- The tuple $(79, 2, 73, -73)$ does not belong to
`Papers.«arxiv-0905.3346».negSubPrimeExamples29`. -/
theorem not_mem_negSubPrimeExamples29_seventy_nine_two :
    ((79 : ℤ), (2 : ℤ), (73 : ℤ), (-73 : ℤ)) ∉ negSubPrimeExamples29 := by
  decide

private lemma mem_negSubPrimeExamples29_of_param (n₀ r₀ : ℤ)
    (hcheck : ∀ b : Fin 32,
      8 * (b : ℤ) + r₀ ≤ 251 →
      0 < 8 * (b : ℤ) + r₀ - n₀ ^ 2 →
      smallPrimeTrial (8 * (b : ℤ) + r₀) = true →
      smallPrimeTrial (8 * (b : ℤ) + r₀ - n₀ ^ 2) = true →
      (8 * (b : ℤ) + r₀, n₀, 8 * (b : ℤ) + r₀ - n₀ ^ 2,
        -(8 * (b : ℤ) + r₀ - n₀ ^ 2)) ∈ negSubPrimeExamples29)
    {p n N m : ℤ} (hn : n = n₀) (hp0 : 0 < p) (hp251 : p ≤ 251) (hN0 : 0 < N)
    (hp : Prime p) (hN : Prime N) (hN_eq : N = p - n ^ 2) (hm_eq : m = -N)
    (hpr : p ≡ r₀ [ZMOD 8]) (hr₀ : 0 ≤ r₀ ∧ r₀ < 8) :
    (p, n, N, m) ∈ negSubPrimeExamples29 := by
  subst hn hm_eq hN_eq
  rw [Int.ModEq] at hpr
  have hN_lt : p - n ^ 2 < 289 := by nlinarith
  have hp_tr : smallPrimeTrial p = true :=
    (prime_iff_smallPrimeTrial_of_lt_289 hp0 (by omega)).mp hp
  have hN_tr : smallPrimeTrial (p - n ^ 2) = true :=
    (prime_iff_smallPrimeTrial_of_lt_289 hN0 hN_lt).mp hN
  let b : ℕ := (p / 8).natAbs
  have hb_lt : b < 32 := by omega
  have hp_eq : p = 8 * ((⟨b, hb_lt⟩ : Fin 32) : ℤ) + r₀ := by
    simp only [b]
    omega
  rw [hp_eq] at hp251 hN0 hp_tr hN_tr ⊢
  exact hcheck ⟨b, hb_lt⟩ hp251 hN0 hp_tr hN_tr

private lemma negSubPrimeExamples29_valid :
    ∀ t ∈ negSubPrimeExamples29,
      IsNegSubPrimeExample t.1 t.2.1 t.2.2.1 t.2.2.2 ∧ t.1 ≤ 251 := by
  have hdec : ∀ t ∈ negSubPrimeExamples29,
      0 < t.2.1 ∧ 0 < t.1 ∧ t.1 ≤ 251 ∧ 0 < t.2.2.1 ∧ t.2.2.1 < 289 ∧ t.2.2.2 < 0 ∧
      smallPrimeTrial t.1 = true ∧ smallPrimeTrial t.2.2.1 = true ∧
      t.2.2.1 = t.1 - t.2.1 ^ 2 ∧ t.2.2.2 = -t.2.2.1 ∧
      ((t.2.1 ≡ 0 [ZMOD 4] ∧ t.1 ≡ 3 [ZMOD 8]) ∨
        (t.2.1 ≡ 2 [ZMOD 4] ∧ t.1 ≡ 7 [ZMOD 8])) := by decide
  intro t ht
  obtain ⟨hn0, hp0, hp251, hN0, hN289, hm0, hpt, hNt, hNeq, hmeq, hcong⟩ := hdec t ht
  exact ⟨⟨hn0, hp0, hN0, hm0,
    (prime_iff_smallPrimeTrial_of_lt_289 hp0 (by omega)).mpr hpt,
    (prime_iff_smallPrimeTrial_of_lt_289 hN0 hN289).mpr hNt,
    hNeq, hmeq, hcong⟩, hp251⟩

/-- Exact classification of negative-difference prime parameter tuples with $p \le 251$:
`Papers.«arxiv-0905.3346».negSubPrimeExampleSet` coincides with
`Papers.«arxiv-0905.3346».negSubPrimeExamples29`. -/
theorem negSubPrimeExampleSet_eq :
    negSubPrimeExampleSet = (negSubPrimeExamples29 : Set (ℤ × ℤ × ℤ × ℤ)) := by
  ext ⟨p, n, N, m⟩
  simp only [mem_negSubPrimeExampleSet_iff, Finset.mem_coe]
  constructor
  · rintro ⟨⟨hn0, hp0, hN0, -, hp, hN, hN_eq, hm_eq, hcong⟩, hp251⟩
    have hn15 : n ≤ 15 := by nlinarith
    rcases hcong with ⟨hn4, hp8⟩ | ⟨hn4, hp8⟩
    · have hn_cases : n = 4 ∨ n = 8 ∨ n = 12 := by rw [Int.ModEq] at hn4; omega
      rcases hn_cases with hn | hn | hn
      · exact mem_negSubPrimeExamples29_of_param 4 3 (by decide)
          hn hp0 hp251 hN0 hp hN hN_eq hm_eq hp8 (by omega)
      · exact mem_negSubPrimeExamples29_of_param 8 3 (by decide)
          hn hp0 hp251 hN0 hp hN hN_eq hm_eq hp8 (by omega)
      · exact mem_negSubPrimeExamples29_of_param 12 3 (by decide)
          hn hp0 hp251 hN0 hp hN hN_eq hm_eq hp8 (by omega)
    · have hn_cases : n = 2 ∨ n = 6 ∨ n = 10 ∨ n = 14 := by rw [Int.ModEq] at hn4; omega
      rcases hn_cases with hn | hn | hn | hn
      · exact mem_negSubPrimeExamples29_of_param 2 7 (by decide)
          hn hp0 hp251 hN0 hp hN hN_eq hm_eq hp8 (by omega)
      · exact mem_negSubPrimeExamples29_of_param 6 7 (by decide)
          hn hp0 hp251 hN0 hp hN hN_eq hm_eq hp8 (by omega)
      · exact mem_negSubPrimeExamples29_of_param 10 7 (by decide)
          hn hp0 hp251 hN0 hp hN hN_eq hm_eq hp8 (by omega)
      · exact mem_negSubPrimeExamples29_of_param 14 7 (by decide)
          hn hp0 hp251 hN0 hp hN hN_eq hm_eq hp8 (by omega)
  · intro ht
    exact negSubPrimeExamples29_valid (p, n, N, m) ht

/-- The bounded solution set `Papers.«arxiv-0905.3346».negSubPrimeExampleSet` is finite. -/
theorem finite_negSubPrimeExampleSet : negSubPrimeExampleSet.Finite := by
  rw [negSubPrimeExampleSet_eq]
  exact negSubPrimeExamples29.finite_toSet

/-- There are exactly $29$ admissible negative-difference tuples $(p, n, N, m)$ with $p \le 251$. -/
theorem ncard_negSubPrimeExampleSet : negSubPrimeExampleSet.ncard = 29 := by
  rw [negSubPrimeExampleSet_eq, Set.ncard_coe_finset, card_negSubPrimeExamples29]

/-- For every tuple $t = (p, n, N, m) \in \mathrm{negSubPrimeExampleSet}$, the biquadratic equation
$x^4 + 2 n x^2 y^2 + m y^4 = z^2$ has no solution in $(\mathbb{Z}^+)^3$. -/
theorem not_exists_pos_quartic_eq_sq_of_mem_negSubPrimeExampleSet {t : ℤ × ℤ × ℤ × ℤ}
    (ht : t ∈ negSubPrimeExampleSet) :
    ¬ ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      x ^ 4 + 2 * t.2.1 * x ^ 2 * y ^ 2 + t.2.2.2 * y ^ 4 = z ^ 2 :=
  not_exists_pos_quartic_eq_sq_of_isNegSubPrimeExample ht.1

end Papers.arxiv_0905_3346

end
