module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pingzhi Yuan, Juan Li, "On the
   transcendence of some infinite sums", arXiv:0909.2387, https://arxiv.org/abs/0909.2387, DOI:
   https://doi.org/10.1112/jlms/jdp029. Original paper copyright (c) 2009 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_0909_2387.Defs
public import PaperLib.NumberTheory.Transcendental.PeriodicSum.Okada
public import PaperLib.NumberTheory.Transcendental.PeriodicSum.SmoothDirichlet

import Mathlib.Algebra.BigOperators.Fin

/-!
# Coprimality Bounds, Shared Prime Divisors, and Large-GCD Exclusion

Coprimality bounds, shared-prime-divisor properties, congruence reductions on smooth partial
sums, exclusion of common divisors $d > 2$ in the two-coprime regime, and four-term linear
partial-fraction polynomial reconstruction, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_0909_2387.okada_and_saradhaTijdeman_of_generalRatSum_eq_zero`: transfers
  `generalRatSum P q r = 0` under cyclotomic irreducibility to both the Saradha–Tijdeman
  smooth-sum criterion and Okada's linear-algebraic criterion.
- `Papers.arxiv_0909_2387.prop3_1_exists_not_coprime`,
  `Papers.arxiv_0909_2387.prop3_1_coprimeCount_lt`,
  `Papers.arxiv_0909_2387.deg4_coprimeCount_le_three`: at least one denominator shift shares a
  prime factor with `q` ($\rho < m$, hence $\rho \le 3$ for four factors).
- `Papers.arxiv_0909_2387.exists_dvd_ne_of_generalRatSum_eq_zero`,
  `Papers.arxiv_0909_2387.exists_not_coprime_gcd_of_generalRatSum_eq_zero`,
  `Papers.arxiv_0909_2387.deg4_coprimeCount_ne_three`,
  `Papers.arxiv_0909_2387.deg4_coprimeCount_le_two`: every prime dividing $\gcd(r_i, q)$
  divides a second shift $r_j$, ruling out $\rho = 3$ for four factors and establishing
  $\rho \le 2$.
- `Papers.arxiv_0909_2387.exists_perm_fin4_of_coprimeCount_eq_two`,
  `Papers.arxiv_0909_2387.eq_r3_of_f_eq_f_r2`,
  `Papers.arxiv_0909_2387.prime_dvd_gcd_two_nonUnits`,
  `Papers.arxiv_0909_2387.f_eq_of_modEq_div`,
  `Papers.arxiv_0909_2387.exists_unit_modEq_div_ne_r2`,
  `Papers.arxiv_0909_2387.false_of_two_lt_gcd`: normal-form permutation, unit-coset invariance
  of `tijdemanPeriodicFun`, and elimination of all cases $\gcd(r_0, r_1, q) > 2$ when $\rho = 2$.
- `Papers.arxiv_0909_2387.exists_deg4NumPoly_of_linear_residues`,
  `Papers.arxiv_0909_2387.linear_coprimeCount_lt_four`: Lagrange reconstruction of a quadratic
  numerator polynomial `deg4NumPoly α β γ` from four nonzero mean-zero linear partial-fraction
  residues and the resulting strict coprimality bound $\rho < 4$.

## Source correspondence

- `arXiv:0909.2387`, Section 3, lines 374–418 (partial-fraction reduction and Proposition 3.1):
  `okada_and_saradhaTijdeman_of_generalRatSum_eq_zero`, `prop3_1_exists_not_coprime`,
  `prop3_1_coprimeCount_lt`, `deg4_coprimeCount_le_three`,
  `exists_deg4NumPoly_of_linear_residues`, `linear_coprimeCount_lt_four`.
- `arXiv:0909.2387`, Section 3, lines 433–450 (exclusion of $\rho = 3$ and shared prime
  divisors): `exists_dvd_ne_of_generalRatSum_eq_zero`,
  `exists_not_coprime_gcd_of_generalRatSum_eq_zero`, `deg4_coprimeCount_ne_three`,
  `deg4_coprimeCount_le_two`.
- `arXiv:0909.2387`, Section 3, Proposition 3.2, lines 474–512 and 676–698 (setup for $\rho = 2$
  and exclusion of $d > 2$, covering $\varphi(d) > 2$ as well as $d \in \{3, 4, 6\}$):
  `exists_perm_fin4_of_coprimeCount_eq_two`, `eq_r3_of_f_eq_f_r2`,
  `prime_dvd_gcd_two_nonUnits`, `f_eq_of_modEq_div`, `exists_unit_modEq_div_ne_r2`,
  `false_of_two_lt_gcd`.
-/

public section

namespace Papers.arxiv_0909_2387

open Polynomial PaperLib.NumberTheory

private noncomputable abbrev ratTijdemanFun {m : ℕ} (q : ℕ) (r : Fin m → ℕ)
    (P : Polynomial ℂ) : ℕ → ℂ :=
  tijdemanPeriodicFun q (fun i ↦ (r i : ℤ))
    (lagrangePartialFractionCoeff q (fun i ↦ (r i : ℤ)) P)

/-! ### Okada–Saradha–Tijdeman Transfer and Strict Coprimality Bounds -/

private lemma one_lt_of_generalRatSum_eq_zero {m q : ℕ} (hq : 0 < q) (hm : 1 ≤ m)
    {r : Fin m → ℕ} (hr : Function.Injective r) (hr_range : ∀ i, 1 ≤ r i ∧ r i ≤ q) :
    1 < q ∨ (q = 1 ∧ m = 1) := by
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hq) with h1lt | rfl
  · exact Or.inl h1lt
  · refine Or.inr ⟨rfl, le_antisymm ?_ hm⟩
    have hconst : ∀ i : Fin m, r i = 1 := fun i ↦ le_antisymm (hr_range i).2 (hr_range i).1
    have hsub : Subsingleton (Fin m) := ⟨fun a b ↦ hr ((hconst a).trans (hconst b).symm)⟩
    simpa using Fintype.card_le_one_iff_subsingleton.mpr hsub

private lemma generalRatSum_ne_zero_of_q_eq_one {m : ℕ} (hm : 1 ≤ m) {r : Fin m → ℕ}
    (hr : Function.Injective r) (hr_range : ∀ i, 1 ≤ r i ∧ r i ≤ 1) {P : Polynomial ℂ}
    (hP : P.degree + 1 < (m : WithBot ℕ))
    (hcop : IsCoprime P (∏ i : Fin m, (C ((1 : ℕ) : ℂ) * X + C (r i : ℂ)))) :
    generalRatSum P 1 r ≠ 0 := by
  have hm1 : m = 1 := by
    rcases one_lt_of_generalRatSum_eq_zero zero_lt_one hm hr hr_range with h | ⟨_, h⟩ <;> omega
  subst hm1
  rcases (polynomial_degree_add_one_lt_iff P 1).mp hP with rfl | ⟨h2, _⟩
  · have hunit := isCoprime_zero_left.mp hcop
    rw [Fin.prod_univ_one, Nat.cast_one, map_one, one_mul] at hunit
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hunit
    rw [Polynomial.natDegree_X_add_C] at hdeg
    exact absurd hdeg one_ne_zero
  · omega

private lemma tijdemanFun_mem_adjoin_coeff {m q : ℕ} (r : Fin m → ℕ) (P : Polynomial ℂ)
    {a : ℕ} (ha : a ∈ Finset.Icc 1 q) :
    ratTijdemanFun q r P a ∈ IntermediateField.adjoin ℚ (Set.range P.coeff) := by
  rcases Finset.mem_Icc.mp ha with ⟨ha1, haq⟩
  let idx : Fin q := ⟨a - 1, by omega⟩
  have hidx : idx.1 + 1 = a := by dsimp [idx]; omega
  rw [← hidx]
  exact adjoin_range_tijdemanPeriodicFun_le q r P
    (IntermediateField.subset_adjoin ℚ _ ⟨idx, rfl⟩)

/-- Transfers `generalRatSum P q r = 0` under polynomial coprimality and cyclotomic
irreducibility to both the Saradha–Tijdeman smooth-sum vanishing criterion and Okada's
linear-algebraic vanishing equations on the associated `tijdemanPeriodicFun`. -/
theorem okada_and_saradhaTijdeman_of_generalRatSum_eq_zero {m q : ℕ} (hq : 0 < q)
    (hm : 1 ≤ m) {r : Fin m → ℕ} (hr : Function.Injective r)
    (hr_range : ∀ i, 1 ≤ r i ∧ r i ≤ q) {P : Polynomial ℂ}
    (hP : P.degree + 1 < (m : WithBot ℕ)) (halg : ∀ k, IsAlgebraic ℚ (P.coeff k))
    (hcop : IsCoprime P (∏ i : Fin m, (C (q : ℂ) * X + C (r i : ℂ))))
    (hirr : Irreducible
      (Polynomial.cyclotomic q (IntermediateField.adjoin ℚ (Set.range P.coeff))))
    (hzero : generalRatSum P q r = 0) :
    let f := tijdemanPeriodicFun q (fun i ↦ (r i : ℤ))
      (lagrangePartialFractionCoeff q (fun i ↦ (r i : ℤ)) P)
    1 < q ∧ (∀ a ∈ okadaUnits q, okadaSmoothPartialSum q f a = 0) ∧
      (∀ a ∈ okadaUnits q, f a + ∑ x ∈ okadaProperDivisors q, f x * (okadaCoeff q x a : ℂ) +
        f q / (q.totient : ℂ) = 0) ∧
      (∀ p ∈ q.primeFactors, ∑ x ∈ okadaNonUnits q, f x * (okadaWeight q x p : ℂ) = 0) := by
  intro f
  have hq1 : 1 < q := by
    rcases one_lt_of_generalRatSum_eq_zero hq hm hr hr_range with h1 | ⟨rfl, rfl⟩
    · exact h1
    · exact absurd hzero (generalRatSum_ne_zero_of_q_eq_one le_rfl hr hr_range hP hcop)
  have hS : periodicHarmonicSum f = 0 := by
    rw [← generalRatSum_eq_periodicHarmonicSum hq hr hr_range hP]; exact hzero
  have hper : ∀ n, f (n + q) = f n := tijdemanPeriodicFun_add_period q _ _
  have hsum : ∑ x ∈ Finset.Icc 1 q, f x = 0 := sum_tijdemanPeriodicFun_Icc_nat_eq_zero hq hr hP
  have hfK : ∀ a ∈ Finset.Icc 1 q, f a ∈ IntermediateField.adjoin ℚ (Set.range P.coeff) :=
    fun _ ha ↦ tijdemanFun_mem_adjoin_coeff r P ha
  have hfal : ∀ a ∈ Finset.Icc 1 q, IsAlgebraic ℚ (f a) := fun a _ ↦
    isAlgebraic_tijdemanPeriodicFun q _ (isAlgebraic_lagrangePartialFractionCoeff halg) a
  obtain ⟨hst, hpr⟩ :=
    (periodicHarmonicSum_eq_zero_iff_saradhaTijdeman hq1 hper hsum hfK hfal hirr).mp hS
  obtain ⟨hok, _⟩ :=
    (periodicHarmonicSum_eq_zero_iff_okada hq1 hper hsum hfK hfal hirr).mp hS
  exact ⟨hq1, hst, hok, hpr⟩

/-- If `generalRatSum P q r = 0` for a reduced numerator polynomial `P` with algebraic
coefficients such that the `q`-th cyclotomic polynomial is irreducible over `ℚ(P.coeff)`, then
at least one denominator shift `r i` is not coprime to `q`. -/
theorem prop3_1_exists_not_coprime {m q : ℕ} (hq : 0 < q) (hm : 1 ≤ m) {r : Fin m → ℕ}
    (hr : Function.Injective r) (hr_range : ∀ i, 1 ≤ r i ∧ r i ≤ q) {P : Polynomial ℂ}
    (hP : P.degree + 1 < (m : WithBot ℕ)) (halg : ∀ k, IsAlgebraic ℚ (P.coeff k))
    (hcop : IsCoprime P (∏ i : Fin m, (C (q : ℂ) * X + C (r i : ℂ))))
    (hirr : Irreducible
      (Polynomial.cyclotomic q (IntermediateField.adjoin ℚ (Set.range P.coeff))))
    (hzero : generalRatSum P q r = 0) :
    ∃ i : Fin m, ¬ (r i).Coprime q := by
  by_contra hall; push Not at hall
  obtain ⟨hq1, _, hok, _⟩ :=
    okada_and_saradhaTijdeman_of_generalRatSum_eq_zero hq hm hr hr_range hP halg hcop hirr hzero
  set f := ratTijdemanFun q r P
  have hnonunit_zero : ∀ x ∈ okadaNonUnits q, f x = 0 := fun x hx ↦ by
    rcases mem_okadaNonUnits.mp hx with ⟨hx1, hxq, hxg⟩
    refine tijdemanPeriodicFun_nat_eq_zero_of_forall_ne hq hr_range _ hx1 hxq fun i hi ↦ ?_
    subst hi; exact hxg.ne' (hall i).gcd_eq_one
  have i₀ : Fin m := ⟨0, hm⟩
  have heq := hok (r i₀) (mem_okadaUnits.mpr ⟨(hr_range i₀).1, (hr_range i₀).2, hall i₀⟩)
  have hprop_zero : ∑ x ∈ okadaProperDivisors q, f x * (okadaCoeff q x (r i₀) : ℂ) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      rw [hnonunit_zero x (okadaNonUnits_eq_insert_self hq1 ▸ Finset.mem_insert_of_mem hx),
        zero_mul]
  have hfq_zero : f q = 0 :=
    hnonunit_zero q (okadaNonUnits_eq_insert_self hq1 ▸ Finset.mem_insert_self q _)
  change tijdemanPeriodicFun q (fun i ↦ (r i : ℤ))
      (lagrangePartialFractionCoeff q (fun i ↦ (r i : ℤ)) P) q = 0 at hfq_zero
  rw [hprop_zero, add_zero, hfq_zero, zero_div, add_zero] at heq
  exact tijdemanPeriodicFun_nat_apply_ne_zero_of_isCoprime hq hr hr_range hcop i₀ heq

/-- If `generalRatSum P q r = 0` under polynomial coprimality and cyclotomic irreducibility over
`ℚ(P.coeff)`, then strictly fewer than `m` entries of `r` are coprime to `q`. -/
theorem prop3_1_coprimeCount_lt {m q : ℕ} (hq : 0 < q) (hm : 1 ≤ m) {r : Fin m → ℕ}
    (hr : Function.Injective r) (hr_range : ∀ i, 1 ≤ r i ∧ r i ≤ q) {P : Polynomial ℂ}
    (hP : P.degree + 1 < (m : WithBot ℕ)) (halg : ∀ k, IsAlgebraic ℚ (P.coeff k))
    (hcop : IsCoprime P (∏ i : Fin m, (C (q : ℂ) * X + C (r i : ℂ))))
    (hirr : Irreducible
      (Polynomial.cyclotomic q (IntermediateField.adjoin ℚ (Set.range P.coeff))))
    (hzero : generalRatSum P q r = 0) :
    coprimeCount q r < m := by
  refine lt_of_le_of_ne (coprimeCount_le q r) fun heq ↦ ?_
  obtain ⟨i, hi⟩ := prop3_1_exists_not_coprime hq hm hr hr_range hP halg hcop hirr hzero
  exact hi ((coprimeCount_eq_card_iff q r).mp heq i)

/-- Every coefficient of `deg4NumPoly α β γ` is algebraic over `ℚ` whenever `α`, `β`, and `γ` are
algebraic over `ℚ`. -/
theorem isAlgebraic_deg4NumPoly_coeff {α β γ : ℂ}
    (hα : IsAlgebraic ℚ α) (hβ : IsAlgebraic ℚ β) (hγ : IsAlgebraic ℚ γ) (k : ℕ) :
    IsAlgebraic ℚ ((deg4NumPoly α β γ).coeff k) := by
  rcases lt_or_ge k 3 with hk | hk
  · interval_cases k <;> simpa using ‹_›
  · rw [deg4NumPoly_coeff_of_three_le α β γ hk]; exact isAlgebraic_zero

/-- If `deg4Series α β γ q s = 0` under polynomial coprimality and cyclotomic irreducibility over
`ℚ(α, β, γ)`, then at most three entries of `s` are coprime to `q`. -/
theorem deg4_coprimeCount_le_three {α β γ : ℂ} (hα : IsAlgebraic ℚ α) (hβ : IsAlgebraic ℚ β)
    (hγ : IsAlgebraic ℚ γ) {q : ℕ} (hq : 0 < q) {s : Fin 4 → ℕ} (hs : Function.Injective s)
    (hs_range : ∀ i, 1 ≤ s i ∧ s i ≤ q)
    (hcop : IsCoprime (deg4NumPoly α β γ) (∏ i : Fin 4, (C (q : ℂ) * X + C (s i : ℂ))))
    (hirr : Irreducible
      (Polynomial.cyclotomic q (IntermediateField.adjoin ℚ ({α, β, γ} : Set ℂ))))
    (hzero : deg4Series α β γ q s = 0) :
    coprimeCount q s ≤ 3 := by
  have hirr' : Irreducible (Polynomial.cyclotomic q
      (IntermediateField.adjoin ℚ (Set.range (deg4NumPoly α β γ).coeff))) := by
    rwa [adjoin_range_coeff_deg4NumPoly]
  have hlt := prop3_1_coprimeCount_lt hq (by norm_num) hs hs_range
    (deg4NumPoly_degree_add_one_lt α β γ) (isAlgebraic_deg4NumPoly_coeff hα hβ hγ)
    hcop hirr' (deg4Series_eq_generalRatSum α β γ q s ▸ hzero)
  omega

/-! ### Shared-Prime-Divisor Lemma and Exclusion of $\rho = 3$ -/

/-- If `generalRatSum P q r = 0` under polynomial coprimality and cyclotomic irreducibility over
`ℚ(P.coeff)` and a prime `p` divides both `r i` and `q`, then `p` also divides `r j` for some
index `j ≠ i`. -/
theorem exists_dvd_ne_of_generalRatSum_eq_zero {m q : ℕ} (hq : 0 < q) {r : Fin m → ℕ}
    (hr : Function.Injective r) (hr_range : ∀ i, 1 ≤ r i ∧ r i ≤ q) {P : Polynomial ℂ}
    (hP : P.degree + 1 < (m : WithBot ℕ)) (halg : ∀ k, IsAlgebraic ℚ (P.coeff k))
    (hcop : IsCoprime P (∏ i : Fin m, (C (q : ℂ) * X + C (r i : ℂ))))
    (hirr : Irreducible
      (Polynomial.cyclotomic q (IntermediateField.adjoin ℚ (Set.range P.coeff))))
    (hzero : generalRatSum P q r = 0) (i : Fin m) {p : ℕ} (hp : p.Prime)
    (hpri : p ∣ r i) (hpq : p ∣ q) :
    ∃ j : Fin m, j ≠ i ∧ p ∣ r j := by
  obtain ⟨_, _, _, hpr⟩ := okada_and_saradhaTijdeman_of_generalRatSum_eq_zero hq
    (Nat.succ_le_of_lt (Fin.pos i)) hr hr_range hP halg hcop hirr hzero
  set f := ratTijdemanFun q r P
  by_contra hnone; push Not at hnone
  have hp_mem : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpq, hq.ne'⟩
  have hri_non : r i ∈ okadaNonUnits q := mem_okadaNonUnits.mpr ⟨(hr_range i).1, (hr_range i).2,
    lt_of_lt_of_le hp.one_lt
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hq) (Nat.dvd_gcd hpri hpq))⟩
  have hsum_p := hpr p hp_mem
  have hother : ∀ x ∈ okadaNonUnits q, x ≠ r i → f x * (okadaWeight q x p : ℂ) = 0 :=
    fun x hx hne ↦ by
      rcases mem_okadaNonUnits.mp hx with ⟨hx1, hxq, _⟩
      by_cases hfx : f x = 0
      · rw [hfx, zero_mul]
      · obtain ⟨j, rfl⟩ := (tijdemanPeriodicFun_nat_ne_zero_iff_mem_range hq hr hr_range hcop
          hx1 hxq).mp hfx
        have hw0 : okadaWeight q (r j) p = 0 := le_antisymm
          (le_of_not_gt fun hpos ↦ hnone j (fun h ↦ hne (congrArg r h))
            ((okadaWeight_pos_iff (hr_range j).1 hp_mem).mp hpos))
          (okadaWeight_nonneg q (r j) p)
        rw [hw0, Rat.cast_zero, mul_zero]
  rw [Finset.sum_eq_single (r i) hother (fun hnot ↦ absurd hri_non hnot)] at hsum_p
  have hw_ne : (okadaWeight q (r i) p : ℂ) ≠ 0 := by
    exact_mod_cast ((okadaWeight_pos_iff (hr_range i).1 hp_mem).mpr hpri).ne'
  exact tijdemanPeriodicFun_nat_apply_ne_zero_of_isCoprime hq hr hr_range hcop i
    ((mul_eq_zero.mp hsum_p).resolve_right hw_ne)

/-- If `generalRatSum P q r = 0` under polynomial coprimality and cyclotomic irreducibility over
`ℚ(P.coeff)` and `r i` is not coprime to `q`, then some distinct shift `r j` (`j ≠ i`) satisfies
`¬ (Nat.gcd (r i) (r j)).Coprime q`. -/
theorem exists_not_coprime_gcd_of_generalRatSum_eq_zero {m q : ℕ} (hq : 0 < q) {r : Fin m → ℕ}
    (hr : Function.Injective r) (hr_range : ∀ i, 1 ≤ r i ∧ r i ≤ q) {P : Polynomial ℂ}
    (hP : P.degree + 1 < (m : WithBot ℕ)) (halg : ∀ k, IsAlgebraic ℚ (P.coeff k))
    (hcop : IsCoprime P (∏ i : Fin m, (C (q : ℂ) * X + C (r i : ℂ))))
    (hirr : Irreducible
      (Polynomial.cyclotomic q (IntermediateField.adjoin ℚ (Set.range P.coeff))))
    (hzero : generalRatSum P q r = 0) {i : Fin m} (hnc : ¬ (r i).Coprime q) :
    ∃ j : Fin m, j ≠ i ∧ ¬ (Nat.gcd (r i) (r j)).Coprime q := by
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hnc
  obtain ⟨j, hji, hprj⟩ := exists_dvd_ne_of_generalRatSum_eq_zero hq hr hr_range hP halg hcop
    hirr hzero i hp (hpdvd.trans (Nat.gcd_dvd_left _ _)) (hpdvd.trans (Nat.gcd_dvd_right _ _))
  refine ⟨j, hji, fun hcop_ij ↦ hp.not_dvd_one ?_⟩
  rw [← hcop_ij.gcd_eq_one]
  exact Nat.dvd_gcd (Nat.dvd_gcd (hpdvd.trans (Nat.gcd_dvd_left _ _)) hprj)
    (hpdvd.trans (Nat.gcd_dvd_right _ _))

/-- If `deg4Series α β γ q s = 0` under polynomial coprimality and cyclotomic irreducibility over
`ℚ(α, β, γ)`, then `coprimeCount q s ≠ 3`. -/
theorem deg4_coprimeCount_ne_three {α β γ : ℂ} (hα : IsAlgebraic ℚ α) (hβ : IsAlgebraic ℚ β)
    (hγ : IsAlgebraic ℚ γ) {q : ℕ} (hq : 0 < q) {s : Fin 4 → ℕ} (hs : Function.Injective s)
    (hs_range : ∀ i, 1 ≤ s i ∧ s i ≤ q)
    (hcop : IsCoprime (deg4NumPoly α β γ) (∏ i : Fin 4, (C (q : ℂ) * X + C (s i : ℂ))))
    (hirr : Irreducible
      (Polynomial.cyclotomic q (IntermediateField.adjoin ℚ ({α, β, γ} : Set ℂ))))
    (hzero : deg4Series α β γ q s = 0) :
    coprimeCount q s ≠ 3 := by
  classical
  intro h3
  have hirr' : Irreducible (Polynomial.cyclotomic q
      (IntermediateField.adjoin ℚ (Set.range (deg4NumPoly α β γ).coeff))) := by
    rwa [adjoin_range_coeff_deg4NumPoly]
  have hcard_compl : (Finset.univ.filter fun i : Fin 4 ↦ ¬ (s i).Coprime q).card = 1 := by
    have hadd := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 4))) (fun i : Fin 4 ↦ (s i).Coprime q)
    rw [← coprimeCount_def, h3, Finset.card_univ, Fintype.card_fin] at hadd; omega
  obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hcard_compl
  have hi_mem : i ∈ Finset.univ.filter (fun k : Fin 4 ↦ ¬ (s k).Coprime q) := by
    rw [hi_eq]; exact Finset.mem_singleton_self i
  have hnc : ¬ (s i).Coprime q := (Finset.mem_filter.mp hi_mem).2
  obtain ⟨j, hji, hnc_ij⟩ := exists_not_coprime_gcd_of_generalRatSum_eq_zero hq hs hs_range
    (deg4NumPoly_degree_add_one_lt α β γ) (isAlgebraic_deg4NumPoly_coeff hα hβ hγ) hcop hirr'
    (deg4Series_eq_generalRatSum α β γ q s ▸ hzero) hnc
  have hj_mem : j ∈ Finset.univ.filter (fun k : Fin 4 ↦ ¬ (s k).Coprime q) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun hjc ↦
      hnc_ij (Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right (s i) (s j)) hjc)⟩
  rw [hi_eq, Finset.mem_singleton] at hj_mem
  exact hji hj_mem

/-- If `deg4Series α β γ q s = 0` under polynomial coprimality and cyclotomic irreducibility over
`ℚ(α, β, γ)`, then at most two entries of `s` are coprime to `q`. -/
theorem deg4_coprimeCount_le_two {α β γ : ℂ} (hα : IsAlgebraic ℚ α) (hβ : IsAlgebraic ℚ β)
    (hγ : IsAlgebraic ℚ γ) {q : ℕ} (hq : 0 < q) {s : Fin 4 → ℕ} (hs : Function.Injective s)
    (hs_range : ∀ i, 1 ≤ s i ∧ s i ≤ q)
    (hcop : IsCoprime (deg4NumPoly α β γ) (∏ i : Fin 4, (C (q : ℂ) * X + C (s i : ℂ))))
    (hirr : Irreducible
      (Polynomial.cyclotomic q (IntermediateField.adjoin ℚ ({α, β, γ} : Set ℂ))))
    (hzero : deg4Series α β γ q s = 0) :
    coprimeCount q s ≤ 2 := by
  have hle := deg4_coprimeCount_le_three hα hβ hγ hq hs hs_range hcop hirr hzero
  have hne := deg4_coprimeCount_ne_three hα hβ hγ hq hs hs_range hcop hirr hzero
  omega

/-! ### Smooth-Sum Congruence Helpers and Exclusion of $\gcd(r_0, r_1, q) > 2$ -/

/-- When `coprimeCount q s = 2` for `s : Fin 4 → ℕ` taking values in `{1, ..., q}`, there is a
permutation `σ` of `Fin 4` placing the two non-coprime entries in positions `0, 1` and the two
coprime entries in positions `2, 3`. -/
theorem exists_perm_fin4_of_coprimeCount_eq_two {q : ℕ} (hq : 0 < q) {s : Fin 4 → ℕ}
    (hs_range : ∀ i, 1 ≤ s i ∧ s i ≤ q) (hρ : coprimeCount q s = 2) :
    ∃ σ : Equiv.Perm (Fin 4),
      s (σ 0) ∈ okadaNonUnits q ∧ s (σ 1) ∈ okadaNonUnits q ∧
        s (σ 2) ∈ okadaUnits q ∧ s (σ 3) ∈ okadaUnits q := by
  classical
  let U : Finset (Fin 4) := Finset.univ.filter fun i : Fin 4 ↦ (s i).Coprime q
  let N : Finset (Fin 4) := Finset.univ.filter fun i : Fin 4 ↦ ¬ (s i).Coprime q
  have hU : U.card = 2 := by rw [← coprimeCount_def]; exact hρ
  have hN : N.card = 2 := by
    have hadd := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 4))) (fun i : Fin 4 ↦ (s i).Coprime q)
    change U.card + N.card = Fintype.card (Fin 4) at hadd
    rw [hU, Fintype.card_fin] at hadd; omega
  obtain ⟨i₀, i₁, _, hN_eq⟩ := Finset.card_eq_two.mp hN
  obtain ⟨i₂, i₃, _, hU_eq⟩ := Finset.card_eq_two.mp hU
  have hi₀_mem : i₀ ∈ N := by rw [hN_eq]; exact Finset.mem_insert_self i₀ {i₁}
  have hi₁_mem : i₁ ∈ N := by
    rw [hN_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self i₁)
  have hi₂_mem : i₂ ∈ U := by rw [hU_eq]; exact Finset.mem_insert_self i₂ {i₃}
  have hi₃_mem : i₃ ∈ U := by
    rw [hU_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self i₃)
  have hi₀ : ¬ (s i₀).Coprime q := (Finset.mem_filter.mp hi₀_mem).2
  have hi₁ : ¬ (s i₁).Coprime q := (Finset.mem_filter.mp hi₁_mem).2
  have hi₂ : (s i₂).Coprime q := (Finset.mem_filter.mp hi₂_mem).2
  have hi₃ : (s i₃).Coprime q := (Finset.mem_filter.mp hi₃_mem).2
  let τ : Fin 4 → Fin 4 := ![i₀, i₁, i₂, i₃]
  have hτ_inj : Function.Injective τ := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> dsimp [τ] at hab <;> subst_vars <;> tauto
  let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective τ
    ((Fintype.bijective_iff_injective_and_card τ).mpr ⟨hτ_inj, rfl⟩)
  have hnon : ∀ {x : ℕ}, 1 ≤ x → x ≤ q → ¬ x.Coprime q → x ∈ okadaNonUnits q :=
    fun {x} hx1 hxq hnc ↦ mem_okadaNonUnits.mpr ⟨hx1, hxq, by
      have : 0 < x.gcd q := Nat.gcd_pos_of_pos_right x hq
      have : x.gcd q ≠ 1 := hnc
      omega⟩
  exact ⟨σ, hnon (hs_range i₀).1 (hs_range i₀).2 hi₀,
    hnon (hs_range i₁).1 (hs_range i₁).2 hi₁,
    mem_okadaUnits.mpr ⟨(hs_range i₂).1, (hs_range i₂).2, hi₂⟩,
    mem_okadaUnits.mpr ⟨(hs_range i₃).1, (hs_range i₃).2, hi₃⟩⟩

private lemma okadaSmoothPartialSum_eq_add_sum_nonUnits {q : ℕ} (hq : 0 < q) {f : ℕ → ℂ}
    (hper : ∀ n, f (n + q) = f n) {a : ℕ} (ha : a ∈ okadaUnits q) :
    okadaSmoothPartialSum q f a =
      f a + ∑ x ∈ okadaNonUnits q, f x * (okadaCoeff q x a : ℂ) := by
  have h := okadaSmoothSeries_eq_add_sum_nonUnits hq hper ha (s := 1) (by norm_num)
  simpa only [okadaSmoothSeries_one, okadaSeriesFactor_one] using h

private lemma sum_okadaNonUnits_pair_mul {q : ℕ} (hq : 0 < q) {r : Fin 4 → ℕ}
    (hr : Function.Injective r) (hr_range : ∀ i, 1 ≤ r i ∧ r i ≤ q)
    (hr0 : r 0 ∈ okadaNonUnits q) (hr1 : r 1 ∈ okadaNonUnits q)
    (hr2 : r 2 ∈ okadaUnits q) (hr3 : r 3 ∈ okadaUnits q) (A : Fin 4 → ℂ) (w : ℕ → ℂ) :
    ∑ x ∈ okadaNonUnits q, tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) A x * w x =
      tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) A (r 0) * w (r 0) +
        tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) A (r 1) * w (r 1) := by
  have hpair : ({r 0, r 1} : Finset ℕ) ⊆ okadaNonUnits q := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact hr0
    · rw [Finset.mem_singleton.mp hx1]; exact hr1
  have hvan : ∀ x ∈ okadaNonUnits q, x ∉ ({r 0, r 1} : Finset ℕ) →
      tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) A x * w x = 0 := fun x hx hnot ↦ by
    rcases mem_okadaNonUnits.mp hx with ⟨hx1, hxq, _⟩
    have hnone : ∀ i : Fin 4, r i ≠ x := fun i hi ↦ by
      subst hi; fin_cases i
      · exact hnot (by simp)
      · exact hnot (by simp)
      · exact Finset.disjoint_left.mp (disjoint_okadaUnits_okadaNonUnits q) hr2 hx
      · exact Finset.disjoint_left.mp (disjoint_okadaUnits_okadaNonUnits q) hr3 hx
    rw [tijdemanPeriodicFun_nat_eq_zero_of_forall_ne hq hr_range A hx1 hxq hnone, zero_mul]
  rw [← Finset.sum_subset hpair hvan, Finset.sum_pair (fun h ↦ absurd (hr h) (by decide))]

/-- When `r 0` and `r 1` lie in `okadaNonUnits q` and `P` is coprime to the four-factor
denominator polynomial, any unit residue `a ∈ okadaUnits q` with `a ≠ r 2` whose periodic value
equals that at `r 2` must equal `r 3`. -/
theorem eq_r3_of_f_eq_f_r2 {q : ℕ} (hq : 0 < q) {r : Fin 4 → ℕ}
    (hr : Function.Injective r) (hr_range : ∀ i, 1 ≤ r i ∧ r i ≤ q)
    {P : Polynomial ℂ} (hcop : IsCoprime P (∏ i : Fin 4, (C (q : ℂ) * X + C (r i : ℂ))))
    (hr0 : r 0 ∈ okadaNonUnits q) (hr1 : r 1 ∈ okadaNonUnits q)
    {a : ℕ} (ha : a ∈ okadaUnits q) (ha_ne2 : a ≠ r 2)
    (hfa : tijdemanPeriodicFun q (fun i ↦ (r i : ℤ))
        (lagrangePartialFractionCoeff q (fun i ↦ (r i : ℤ)) P) a =
      tijdemanPeriodicFun q (fun i ↦ (r i : ℤ))
        (lagrangePartialFractionCoeff q (fun i ↦ (r i : ℤ)) P) (r 2)) :
    a = r 3 := by
  rcases mem_okadaUnits.mp ha with ⟨ha1, haq, _⟩
  have hne : ratTijdemanFun q r P a ≠ 0 := by
    rw [show ratTijdemanFun q r P a = ratTijdemanFun q r P (r 2) from hfa]
    exact tijdemanPeriodicFun_nat_apply_ne_zero_of_isCoprime hq hr hr_range hcop 2
  obtain ⟨i, hai⟩ :=
    (tijdemanPeriodicFun_nat_ne_zero_iff_mem_range hq hr hr_range hcop ha1 haq).mp hne
  fin_cases i
  · exact absurd (hai ▸ hr0) (Finset.disjoint_left.mp (disjoint_okadaUnits_okadaNonUnits q) ha)
  · exact absurd (hai ▸ hr1) (Finset.disjoint_left.mp (disjoint_okadaUnits_okadaNonUnits q) ha)
  · exact absurd hai.symm ha_ne2
  · exact hai.symm

private lemma okadaSmoothPartialSum_two_nonUnits {q : ℕ} (hq : 0 < q) {r : Fin 4 → ℕ}
    (hr : Function.Injective r) (hr_range : ∀ i, 1 ≤ r i ∧ r i ≤ q)
    (hr0 : r 0 ∈ okadaNonUnits q) (hr1 : r 1 ∈ okadaNonUnits q)
    (hr2 : r 2 ∈ okadaUnits q) (hr3 : r 3 ∈ okadaUnits q) {A : Fin 4 → ℂ}
    {a : ℕ} (ha : a ∈ okadaUnits q) :
    let f := tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) A
    okadaSmoothPartialSum q f a = f a +
      f (r 0) * (∑' m : {m : ℕ // m ∈ Nat.factoredNumbers q.primeFactors ∧
          ((a * m : ℕ) : ZMod q) = (r 0 : ZMod q)}, (m.1 : ℂ)⁻¹) +
      f (r 1) * (∑' m : {m : ℕ // m ∈ Nat.factoredNumbers q.primeFactors ∧
          ((a * m : ℕ) : ZMod q) = (r 1 : ZMod q)}, (m.1 : ℂ)⁻¹) := by
  intro f
  rw [okadaSmoothPartialSum_eq_add_sum_nonUnits hq (tijdemanPeriodicFun_add_period q _ _) ha,
    sum_okadaNonUnits_pair_mul hq hr hr_range hr0 hr1 hr2 hr3,
    tsum_factoredNumbers_zmod_eq_okadaCoeff hr0 ha,
    tsum_factoredNumbers_zmod_eq_okadaCoeff hr1 ha, add_assoc]

/-- When `r 2` and `r 3` lie in `okadaUnits q` and `generalRatSum P q r = 0` under polynomial
coprimality and cyclotomic irreducibility, every prime dividing `q` and either `r 0` or `r 1`
divides `Nat.gcd (Nat.gcd (r 0) (r 1)) q`. -/
theorem prime_dvd_gcd_two_nonUnits {q : ℕ} (hq : 0 < q) {r : Fin 4 → ℕ}
    (hr : Function.Injective r) (hr_range : ∀ i, 1 ≤ r i ∧ r i ≤ q) {P : Polynomial ℂ}
    (hP : P.degree + 1 < (4 : WithBot ℕ)) (halg : ∀ k, IsAlgebraic ℚ (P.coeff k))
    (hcop : IsCoprime P (∏ i : Fin 4, (C (q : ℂ) * X + C (r i : ℂ))))
    (hirr : Irreducible
      (Polynomial.cyclotomic q (IntermediateField.adjoin ℚ (Set.range P.coeff))))
    (hzero : generalRatSum P q r = 0)
    (hr2 : r 2 ∈ okadaUnits q) (hr3 : r 3 ∈ okadaUnits q)
    {i : Fin 4} (hi : i = 0 ∨ i = 1) {p : ℕ} (hp : p.Prime) (hpri : p ∣ r i) (hpq : p ∣ q) :
    p ∣ Nat.gcd (Nat.gcd (r 0) (r 1)) q := by
  obtain ⟨j, hji, hprj⟩ := exists_dvd_ne_of_generalRatSum_eq_zero hq hr hr_range hP halg hcop
    hirr hzero i hp hpri hpq
  have hj01 : j = 0 ∨ j = 1 := by
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd ((mem_okadaUnits.mp hr2).2.2.gcd_eq_one ▸ Nat.dvd_gcd hprj hpq) hp.not_dvd_one
    · exact absurd ((mem_okadaUnits.mp hr3).2.2.gcd_eq_one ▸ Nat.dvd_gcd hprj hpq) hp.not_dvd_one
  rcases hi with rfl | rfl <;> rcases hj01 with rfl | rfl
  · exact absurd rfl hji
  · exact Nat.dvd_gcd (Nat.dvd_gcd hpri hprj) hpq
  · exact Nat.dvd_gcd (Nat.dvd_gcd hprj hpri) hpq
  · exact absurd rfl hji

private lemma zmod_mul_eq_iff_of_modEq_div {q d a b x m : ℕ} (hdq : d ∣ q)
    (hd : d ∣ x) (ha : a.Coprime q) (hb : b.Coprime q) (hab : a ≡ b [MOD q / d]) :
    ((a * m : ℕ) : ZMod q) = (x : ZMod q) ↔ ((b * m : ℕ) : ZMod q) = (x : ZMod q) := by
  have hstep : ∀ {u v : ℕ}, u.Coprime q → u ≡ v [MOD q / d] →
      ((u * m : ℕ) : ZMod q) = (x : ZMod q) → ((v * m : ℕ) : ZMod q) = (x : ZMod q) :=
    fun {u v} hu huv hux ↦ by
      have hmod : u * m ≡ x [MOD q] := (ZMod.natCast_eq_natCast_iff _ _ q).mp hux
      obtain ⟨k, rfl⟩ := (Nat.Coprime.coprime_dvd_right hdq hu).symm.dvd_of_dvd_mul_left
        (((Nat.ModEq.of_dvd hdq hmod).dvd_iff dvd_rfl).mpr hd)
      have hmul : d * u ≡ d * v [MOD d * (q / d)] := Nat.ModEq.mul_left' d huv
      rw [Nat.mul_div_cancel' hdq] at hmul
      have hmul' : u * (d * k) ≡ v * (d * k) [MOD q] := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using hmul.mul_right k
      exact ((ZMod.natCast_eq_natCast_iff _ _ q).mpr hmul').symm.trans hux
  exact ⟨hstep ha hab, hstep hb hab.symm⟩

/-- If `d` divides `q`, `r 0`, and `r 1` while `r 2, r 3 ∈ okadaUnits q`, then any two unit
residues `a, b ∈ okadaUnits q` congruent modulo `q / d` with vanishing smooth partial sums have
equal `tijdemanPeriodicFun` values. -/
theorem f_eq_of_modEq_div {q d : ℕ} (hq : 0 < q) (hdq : d ∣ q) {r : Fin 4 → ℕ}
    (hr : Function.Injective r) (hr_range : ∀ i, 1 ≤ r i ∧ r i ≤ q)
    (hr0 : r 0 ∈ okadaNonUnits q) (hr1 : r 1 ∈ okadaNonUnits q)
    (hr2 : r 2 ∈ okadaUnits q) (hr3 : r 3 ∈ okadaUnits q)
    (hd0 : d ∣ r 0) (hd1 : d ∣ r 1) {A : Fin 4 → ℂ}
    {a b : ℕ} (ha : a ∈ okadaUnits q) (hb : b ∈ okadaUnits q) (hab : a ≡ b [MOD q / d])
    (hSa : okadaSmoothPartialSum q (tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) A) a = 0)
    (hSb : okadaSmoothPartialSum q (tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) A) b = 0) :
    tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) A a =
      tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) A b := by
  have ha_cop := (mem_okadaUnits.mp ha).2.2
  have hb_cop := (mem_okadaUnits.mp hb).2.2
  have htsum_eq : ∀ {x : ℕ}, d ∣ x →
      (∑' m : {m : ℕ // m ∈ Nat.factoredNumbers q.primeFactors ∧
          ((a * m : ℕ) : ZMod q) = (x : ZMod q)}, (m.1 : ℂ)⁻¹) =
      (∑' m : {m : ℕ // m ∈ Nat.factoredNumbers q.primeFactors ∧
          ((b * m : ℕ) : ZMod q) = (x : ZMod q)}, (m.1 : ℂ)⁻¹) := fun {x} hdx ↦ by
    let e : {m : ℕ // m ∈ Nat.factoredNumbers q.primeFactors ∧
        ((a * m : ℕ) : ZMod q) = (x : ZMod q)} ≃
        {m : ℕ // m ∈ Nat.factoredNumbers q.primeFactors ∧
          ((b * m : ℕ) : ZMod q) = (x : ZMod q)} :=
      { toFun := fun ⟨m, hm, hc⟩ ↦
          ⟨m, hm, (zmod_mul_eq_iff_of_modEq_div hdq hdx ha_cop hb_cop hab).mp hc⟩
        invFun := fun ⟨m, hm, hc⟩ ↦
          ⟨m, hm, (zmod_mul_eq_iff_of_modEq_div hdq hdx ha_cop hb_cop hab).mpr hc⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact (e.symm.tsum_eq (fun m ↦ (m.1 : ℂ)⁻¹)).symm
  have eq_a := okadaSmoothPartialSum_two_nonUnits hq hr hr_range hr0 hr1 hr2 hr3 (A := A) ha
  have eq_b := okadaSmoothPartialSum_two_nonUnits hq hr hr_range hr0 hr1 hr2 hr3 (A := A) hb
  dsimp only at eq_a eq_b
  rw [hSa] at eq_a
  rw [hSb, ← htsum_eq hd0, ← htsum_eq hd1] at eq_b
  linear_combination eq_b - eq_a

/-- Whenever `d ∣ q`, `r 2 ∈ okadaUnits q`, and `2 ≤ q.totient / (q / d).totient`, there exists a
unit residue `a ∈ okadaUnits q` distinct from `r 2` satisfying `a ≡ r 2 [MOD q / d]`. -/
theorem exists_unit_modEq_div_ne_r2 {q d : ℕ} (hq : 0 < q) (hdq : d ∣ q) {r : Fin 4 → ℕ}
    (hr2 : r 2 ∈ okadaUnits q) (hcard : 2 ≤ q.totient / (q / d).totient) :
    ∃ a ∈ okadaUnits q, a ≠ r 2 ∧ a ≡ r 2 [MOD q / d] := by
  have hqd_dvd : q / d ∣ q := Nat.div_dvd_of_dvd hdq
  let S : Finset ℕ := (Finset.Icc 1 q).filter fun a ↦ a.Coprime q ∧ a ≡ r 2 [MOD q / d]
  have hS : S.card = q.totient / (q / d).totient := card_filter_Icc_coprime_modEq hq hqd_dvd
    (Nat.Coprime.coprime_dvd_right hqd_dvd (mem_okadaUnits.mp hr2).2.2)
  obtain ⟨a, haS, ha_ne⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) (r 2)
  rcases Finset.mem_filter.mp haS with ⟨haIcc, ha_cop, ha_mod⟩
  rcases Finset.mem_Icc.mp haIcc with ⟨ha1, haq⟩
  exact ⟨a, mem_okadaUnits.mpr ⟨ha1, haq, ha_cop⟩, ha_ne, ha_mod⟩

private lemma false_of_three_le_totient_div {q d : ℕ} (hq : 0 < q) (hdq : d ∣ q)
    {r : Fin 4 → ℕ} (hr : Function.Injective r) (hr_range : ∀ i, 1 ≤ r i ∧ r i ≤ q)
    {P : Polynomial ℂ} (hcop : IsCoprime P (∏ i : Fin 4, (C (q : ℂ) * X + C (r i : ℂ))))
    (hr0 : r 0 ∈ okadaNonUnits q) (hr1 : r 1 ∈ okadaNonUnits q)
    (hr2 : r 2 ∈ okadaUnits q) (hr3 : r 3 ∈ okadaUnits q) (hd0 : d ∣ r 0) (hd1 : d ∣ r 1)
    (hst : ∀ a ∈ okadaUnits q, okadaSmoothPartialSum q (ratTijdemanFun q r P) a = 0)
    (hcard3 : 3 ≤ q.totient / (q / d).totient) : False := by
  have hqd_dvd : q / d ∣ q := Nat.div_dvd_of_dvd hdq
  let S : Finset ℕ := (Finset.Icc 1 q).filter fun a ↦ a.Coprime q ∧ a ≡ r 2 [MOD q / d]
  have hS : S.card = q.totient / (q / d).totient := card_filter_Icc_coprime_modEq hq hqd_dvd
    (Nat.Coprime.coprime_dvd_right hqd_dvd (mem_okadaUnits.mp hr2).2.2)
  have hnot_sub : ¬ S ⊆ ({r 2, r 3} : Finset ℕ) := fun hsub ↦ by
    have hle := Finset.card_le_card hsub
    have hcard23 : ({r 2, r 3} : Finset ℕ).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨a, haS, ha_not⟩ := Finset.not_subset.mp hnot_sub
  rcases Finset.mem_filter.mp haS with ⟨haIcc, ha_cop, ha_mod⟩
  rcases Finset.mem_Icc.mp haIcc with ⟨ha1, haq⟩
  have ha_u : a ∈ okadaUnits q := mem_okadaUnits.mpr ⟨ha1, haq, ha_cop⟩
  have ha_eq3 := eq_r3_of_f_eq_f_r2 hq hr hr_range hcop hr0 hr1 ha_u
    (fun h ↦ ha_not (by simp [h])) (f_eq_of_modEq_div hq hdq hr hr_range hr0 hr1 hr2 hr3
      hd0 hd1 ha_u hr2 ha_mod (hst a ha_u) (hst (r 2) hr2))
  exact ha_not (by simp [ha_eq3])

private lemma false_of_two_eq_totient_div_coprime {q d : ℕ} (hq : 0 < q) (hd2 : 2 < d)
    (hdq : d ∣ q) (hcop_dq : d.Coprime (q / d))
    {r : Fin 4 → ℕ} (hr : Function.Injective r) (hr_range : ∀ i, 1 ≤ r i ∧ r i ≤ q)
    {P : Polynomial ℂ} (hP : P.degree + 1 < (4 : WithBot ℕ))
    (hcop : IsCoprime P (∏ i : Fin 4, (C (q : ℂ) * X + C (r i : ℂ))))
    (hr0 : r 0 ∈ okadaNonUnits q) (hr1 : r 1 ∈ okadaNonUnits q)
    (hr2 : r 2 ∈ okadaUnits q) (hr3 : r 3 ∈ okadaUnits q)
    (hd_def : d = Nat.gcd (Nat.gcd (r 0) (r 1)) q)
    (hst : ∀ a ∈ okadaUnits q, okadaSmoothPartialSum q (ratTijdemanFun q r P) a = 0)
    (hpr : ∀ p ∈ q.primeFactors, ∑ x ∈ okadaNonUnits q,
      ratTijdemanFun q r P x * (okadaWeight q x p : ℂ) = 0)
    (hcard2 : 2 ≤ q.totient / (q / d).totient) : False := by
  let f := ratTijdemanFun q r P
  have hd0 : d ∣ r 0 := hd_def ▸ (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have hd1 : d ∣ r 1 := hd_def ▸ (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  obtain ⟨a, ha_u, ha_ne2, ha_mod⟩ := exists_unit_modEq_div_ne_r2 hq hdq hr2 hcard2
  have hfa_eq : f a = f (r 2) := f_eq_of_modEq_div hq hdq hr hr_range hr0 hr1 hr2 hr3 hd0 hd1
    ha_u hr2 ha_mod (hst a ha_u) (hst (r 2) hr2)
  have hf23 : f (r 3) = f (r 2) :=
    (eq_r3_of_f_eq_f_r2 hq hr hr_range hcop hr0 hr1 ha_u ha_ne2 hfa_eq) ▸ hfa_eq
  obtain ⟨p, hp_prime, hpd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
  have hpq : p ∣ q := hpd.trans hdq
  have hp_mem : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hpq, hq.ne'⟩
  have hp_not_qd : ¬ p ∣ q / d := fun hpqd ↦
    hp_prime.not_dvd_one (hcop_dq.gcd_eq_one ▸ Nat.dvd_gcd hpd hpqd)
  have hfac_q_eq_d : q.factorization p = d.factorization p := by
    conv_lhs => rw [← Nat.mul_div_cancel' hdq]
    rw [Nat.factorization_mul (by omega)
      (Nat.div_pos (Nat.le_of_dvd hq hdq) (by omega)).ne',
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hp_not_qd, add_zero]
  have hfull : ∀ {x : ℕ}, x ≠ 0 → d ∣ x → p ∈ okadaFullValPrimes q x := fun {x} hx0 hdx ↦
    mem_okadaFullValPrimes.mpr ⟨hp_prime, hpq, hq.ne',
      hfac_q_eq_d.le.trans ((Nat.factorization_le_iff_dvd (by omega) hx0).mpr hdx p)⟩
  have hw0 := okadaWeight_of_mem_fullValPrimes (hfull (by have := (hr_range 0).1; omega) hd0)
  have hw1 := okadaWeight_of_mem_fullValPrimes (hfull (by have := (hr_range 1).1; omega) hd1)
  have hw_ne : (okadaWeight q (r 0) p : ℂ) ≠ 0 := by
    exact_mod_cast ((okadaWeight_pos_iff (hr_range 0).1 hp_mem).mpr (hpd.trans hd0)).ne'
  have hsum_p := hpr p hp_mem
  rw [sum_okadaNonUnits_pair_mul hq hr hr_range hr0 hr1 hr2 hr3, hw1.trans hw0.symm, ← add_mul]
    at hsum_p
  have hf01 : f (r 0) + f (r 1) = 0 := (mul_eq_zero.mp hsum_p).resolve_right hw_ne
  have hsum4 := sum_tijdemanPeriodicFun_nat_eq_zero hq hr hr_range hP
  change ∑ j : Fin 4, f (r j) = 0 at hsum4
  rw [Fin.sum_univ_four, hf23] at hsum4
  exact tijdemanPeriodicFun_nat_apply_ne_zero_of_isCoprime hq hr hr_range hcop 2
    (by linear_combination (hsum4 - hf01) / 2 : f (r 2) = 0)

/-- Under the Saradha–Tijdeman smooth-sum and prime-weight vanishing equations for four shifts
with `r 0, r 1 ∈ okadaNonUnits q` and `r 2, r 3 ∈ okadaUnits q`, the common divisor
`d = Nat.gcd (Nat.gcd (r 0) (r 1)) q` cannot exceed `2`. -/
theorem false_of_two_lt_gcd {q d : ℕ} (hq : 0 < q) (hd2 : 2 < d)
    {r : Fin 4 → ℕ} (hr : Function.Injective r) (hr_range : ∀ i, 1 ≤ r i ∧ r i ≤ q)
    {P : Polynomial ℂ} (hP : P.degree + 1 < (4 : WithBot ℕ))
    (hcop : IsCoprime P (∏ i : Fin 4, (C (q : ℂ) * X + C (r i : ℂ))))
    (hr0 : r 0 ∈ okadaNonUnits q) (hr1 : r 1 ∈ okadaNonUnits q)
    (hr2 : r 2 ∈ okadaUnits q) (hr3 : r 3 ∈ okadaUnits q)
    (hd_def : d = Nat.gcd (Nat.gcd (r 0) (r 1)) q)
    (hst : ∀ a ∈ okadaUnits q,
      okadaSmoothPartialSum q
        (tijdemanPeriodicFun q (fun i ↦ (r i : ℤ))
          (lagrangePartialFractionCoeff q (fun i ↦ (r i : ℤ)) P)) a = 0)
    (hpr : ∀ p ∈ q.primeFactors,
      ∑ x ∈ okadaNonUnits q,
        tijdemanPeriodicFun q (fun i ↦ (r i : ℤ))
          (lagrangePartialFractionCoeff q (fun i ↦ (r i : ℤ)) P) x *
          (okadaWeight q x p : ℂ) = 0) : False := by
  have hdq : d ∣ q := hd_def ▸ Nat.gcd_dvd_right _ _
  have hd0 : d ∣ r 0 := hd_def ▸ (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have hd1 : d ∣ r 1 := hd_def ▸ (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have hqd_dvd : q / d ∣ q := Nat.div_dvd_of_dvd hdq
  have hd_eq : q / (q / d) = d := Nat.div_div_self hdq hq.ne'
  have hge_tot : d.totient ≤ q.totient / (q / d).totient := by
    have h := totient_div_ge_totient_div hqd_dvd; rwa [hd_eq] at h
  rcases lt_or_ge 2 d.totient with htot_gt | htot_le
  · exact false_of_three_le_totient_div hq hdq hr hr_range hcop hr0 hr1 hr2 hr3 hd0 hd1 hst
      (by omega)
  · have htot_gt1 : 1 < d.totient := by
      have : 0 < d.totient := Nat.totient_pos.mpr (by omega)
      have : d.totient ≠ 1 := fun h1 ↦ by
        rcases Nat.totient_eq_one_iff.mp h1 with rfl | rfl <;> omega
      omega
    by_cases hcop_dq : d.Coprime (q / d)
    · exact false_of_two_eq_totient_div_coprime hq hd2 hdq hcop_dq hr hr_range hP hcop
        hr0 hr1 hr2 hr3 hd_def hst hpr (by omega)
    · obtain ⟨p₀, hp₀, hp₀_g⟩ := Nat.exists_prime_and_dvd hcop_dq
      have hp₀_d : p₀ ∣ d := hp₀_g.trans (Nat.gcd_dvd_left _ _)
      have hp₀_qd : p₀ ∣ q / d := hp₀_g.trans (Nat.gcd_dvd_right _ _)
      have hqd_pos : 0 < q / d := Nat.div_pos (Nat.le_of_dvd hq hdq) (by omega)
      have hsdiff_sub : q.primeFactors \ (q / d).primeFactors ⊆ d.primeFactors.erase p₀ :=
        fun p hp ↦ by
          rcases Finset.mem_sdiff.mp hp with ⟨hp_q, hp_nqd⟩
          rcases Nat.mem_primeFactors.mp hp_q with ⟨hp_pr, hp_dvd_q, _⟩
          have hp_ne : p ≠ p₀ := fun heq ↦
            hp_nqd (Nat.mem_primeFactors.mpr ⟨heq ▸ hp₀, heq ▸ hp₀_qd, hqd_pos.ne'⟩)
          have hp_d : p ∣ d := by
            rw [← Nat.mul_div_cancel' hdq] at hp_dvd_q
            exact (hp_pr.dvd_mul.mp hp_dvd_q).resolve_right fun hqd_p ↦
              hp_nqd (Nat.mem_primeFactors.mpr ⟨hp_pr, hqd_p, hqd_pos.ne'⟩)
          exact Finset.mem_erase.mpr ⟨hp_ne, Nat.mem_primeFactors.mpr ⟨hp_pr, hp_d, by omega⟩⟩
      have hcast := cast_totient_div_eq_mul_prod hq hqd_dvd
      rw [hd_eq] at hcast
      have hprod_ge : ∏ p ∈ d.primeFactors.erase p₀, (1 - (p : ℚ)⁻¹) ≤
          ∏ p ∈ q.primeFactors \ (q / d).primeFactors, (1 - (p : ℚ)⁻¹) := by
        let Rest := (d.primeFactors.erase p₀) \ (q.primeFactors \ (q / d).primeFactors)
        rw [← Finset.union_sdiff_of_subset hsdiff_sub, Finset.prod_union Finset.disjoint_sdiff]
        have h1pos : (0 : ℚ) ≤ ∏ p ∈ q.primeFactors \ (q / d).primeFactors, (1 - (p : ℚ)⁻¹) :=
          Finset.prod_nonneg fun p hp ↦ by
            have hp2 : (2 : ℚ) ≤ (p : ℚ) := by
              exact_mod_cast (Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp hp).1).1.two_le
            have := inv_le_one_of_one_le₀ (by linarith : (1 : ℚ) ≤ (p : ℚ)); linarith
        have hRest_le1 : ∏ p ∈ Rest, (1 - (p : ℚ)⁻¹) ≤ 1 := by
          have hmem : ∀ p ∈ Rest, (0 : ℚ) ≤ 1 - (p : ℚ)⁻¹ ∧ 1 - (p : ℚ)⁻¹ ≤ 1 := fun p hp ↦ by
            have hp2 : (2 : ℚ) ≤ (p : ℚ) := by
              exact_mod_cast (Nat.mem_primeFactors.mp
                (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hp).1)).1.two_le
            have : (0 : ℚ) ≤ (p : ℚ)⁻¹ := by positivity
            have := inv_le_one_of_one_le₀ (by linarith : (1 : ℚ) ≤ (p : ℚ))
            exact ⟨by linarith, by linarith⟩
          exact Finset.cons_induction_on Rest (fun _ ↦ by simp)
            (fun a s _ ih hm ↦ by
              rw [Finset.prod_cons]
              have ha := hm a (Finset.mem_cons_self a s)
              have hs := ih fun p hp ↦ hm p (Finset.mem_cons_of_mem hp)
              nlinarith) hmem
        exact mul_le_of_le_one_right h1pos hRest_le1
      have hp₀_mem : p₀ ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp₀, hp₀_d, by omega⟩
      have hstrict : (d.totient : ℚ) < ((q.totient / (q / d).totient : ℕ) : ℚ) := by
        rw [Nat.totient_eq_mul_prod_factors d,
          ← Finset.mul_prod_erase d.primeFactors (fun p ↦ 1 - (p : ℚ)⁻¹) hp₀_mem,
          hcast, ← mul_assoc, mul_comm (d : ℚ) (1 - (p₀ : ℚ)⁻¹), mul_assoc]
        have hprod_pos : (0 : ℚ) < ∏ p ∈ d.primeFactors.erase p₀, (1 - (p : ℚ)⁻¹) :=
          Finset.prod_pos fun p hp ↦ by
            have hp2 : (2 : ℚ) ≤ (p : ℚ) := by
              exact_mod_cast (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase hp)).1.two_le
            have := inv_lt_one_of_one_lt₀ (by linarith : (1 : ℚ) < (p : ℚ)); linarith
        have hlt1 : (1 - (p₀ : ℚ)⁻¹) < 1 := by
          have : (0 : ℚ) < (p₀ : ℚ)⁻¹ := inv_pos.mpr (by exact_mod_cast hp₀.pos); linarith
        have hd_pos_rat : (0 : ℚ) < (d : ℚ) := by exact_mod_cast (lt_trans zero_lt_two hd2)
        exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hlt1 (mul_pos hd_pos_rat hprod_pos))
          (by rw [one_mul]; exact mul_le_mul_of_nonneg_left hprod_ge hd_pos_rat.le)
      have hstrict_nat : d.totient < q.totient / (q / d).totient := by exact_mod_cast hstrict
      exact false_of_three_le_totient_div hq hdq hr hr_range hcop hr0 hr1 hr2 hr3 hd0 hd1 hst
        (by omega)

/-! ### Four-Term Linear Partial-Fraction Polynomial Reconstruction -/

/-- Given four distinct shifts `r : Fin 4 → ℕ` in `{1, ..., q}` and four nonzero complex
residues `c : Fin 4 → ℂ` with `∑ i, c i = 0`, reconstructs quadratic coefficients `α, β, γ : ℂ`
whose `deg4NumPoly α β γ` has exact Lagrange residues `c`, is coprime to the four-factor
denominator polynomial, generates `ℚ(Set.range c)` over `ℚ`, inherits algebraicity from `c`, and
realizes `periodicHarmonicSum (tijdemanPeriodicFun q (fun j ↦ (r j : ℤ)) c)` as
`deg4Series α β γ q r`. -/
theorem exists_deg4NumPoly_of_linear_residues {q : ℕ} (hq : 0 < q) {r : Fin 4 → ℕ}
    (hr : Function.Injective r) (hr_range : ∀ i, 1 ≤ r i ∧ r i ≤ q) {c : Fin 4 → ℂ}
    (hc_ne : ∀ i, c i ≠ 0) (hc_sum : ∑ i : Fin 4, c i = 0) :
    ∃ α β γ : ℂ,
      (∀ i : Fin 4,
        lagrangePartialFractionCoeff q (fun j ↦ (r j : ℤ)) (deg4NumPoly α β γ) i = c i) ∧
      IsCoprime (deg4NumPoly α β γ) (∏ i : Fin 4, (C (q : ℂ) * X + C (r i : ℂ))) ∧
      IntermediateField.adjoin ℚ ({α, β, γ} : Set ℂ) =
        IntermediateField.adjoin ℚ (Set.range c) ∧
      ((∀ i, IsAlgebraic ℚ (c i)) →
        IsAlgebraic ℚ α ∧ IsAlgebraic ℚ β ∧ IsAlgebraic ℚ γ) ∧
      deg4Series α β γ q r =
        periodicHarmonicSum (tijdemanPeriodicFun q (fun j ↦ (r j : ℤ)) c) := by
  let sZ : Fin 4 → ℤ := fun j ↦ (r j : ℤ)
  have hrZ : Function.Injective sZ := fun _ _ hab ↦ hr (Int.ofNat.inj hab)
  let P : Polynomial ℂ :=
    ∑ i : Fin 4, C (c i) * ∏ j ∈ Finset.univ.erase i, (C (q : ℂ) * X + C (sZ j : ℂ))
  have hlin_deg : ∀ j : Fin 4, (C (q : ℂ) * X + C (sZ j : ℂ)).natDegree ≤ 1 := fun _ ↦
    Polynomial.natDegree_linear_le
  have hprod_deg : ∀ i : Fin 4,
      (∏ j ∈ Finset.univ.erase i, (C (q : ℂ) * X + C (sZ j : ℂ))).natDegree ≤ 3 := fun i ↦ by
    refine (Polynomial.natDegree_prod_le (Finset.univ.erase i) _).trans ?_
    refine (Finset.sum_le_sum fun j _ ↦ hlin_deg j).trans_eq ?_
    simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
  have hP_natDeg : P.natDegree ≤ 3 :=
    Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun i _ ↦
      (Polynomial.natDegree_C_mul_le _ _).trans (hprod_deg i)
  have hP_deg_lt : P.degree < (4 : WithBot ℕ) :=
    lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (lt_of_le_of_lt hP_natDeg (by norm_num)))
  have hc_eq : c = lagrangePartialFractionCoeff q sZ P :=
    eq_lagrangePartialFractionCoeff_of_eq_sum hq hrZ rfl
  have hcoeff3 : P.coeff 3 = 0 := by
    have h3 :=
      coeff_sub_one_eq_pow_mul_sum_lagrangePartialFractionCoeff (m := 4) hq hrZ hP_deg_lt
    dsimp only [Nat.reduceSub] at h3
    rw [h3, ← hc_eq, hc_sum, mul_zero]
  let α : ℂ := P.coeff 2
  let β : ℂ := P.coeff 1
  let γ : ℂ := P.coeff 0
  have hP_eq : deg4NumPoly α β γ = P := by
    ext k
    rcases lt_or_ge k 3 with hk | hk
    · interval_cases k
      · exact deg4NumPoly_coeff_zero α β γ
      · exact deg4NumPoly_coeff_one α β γ
      · exact deg4NumPoly_coeff_two α β γ
    · rw [deg4NumPoly_coeff_of_three_le α β γ hk]
      rcases eq_or_lt_of_le hk with rfl | hk4
      · exact hcoeff3.symm
      · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP_natDeg hk4)).symm
  have hlag_eq : lagrangePartialFractionCoeff q sZ (deg4NumPoly α β γ) = c := by
    rw [hP_eq, ← hc_eq]
  have hcop : IsCoprime (deg4NumPoly α β γ) (∏ i : Fin 4, (C (q : ℂ) * X + C (r i : ℂ))) := by
    have hcopZ :
        IsCoprime (deg4NumPoly α β γ) (∏ i : Fin 4, (C (q : ℂ) * X + C (sZ i : ℂ))) :=
      (isCoprime_prod_iff_forall_lagrangePartialFractionCoeff_ne_zero hq hrZ _).mpr
        (hlag_eq ▸ hc_ne)
    simpa only [sZ, Int.cast_natCast] using hcopZ
  have hadj : IntermediateField.adjoin ℚ ({α, β, γ} : Set ℂ) =
      IntermediateField.adjoin ℚ (Set.range c) := by
    rw [← adjoin_range_coeff_deg4NumPoly α β γ,
      ← adjoin_range_lagrangePartialFractionCoeff_nat_eq hq hr (deg4NumPoly_degree_lt α β γ),
      hlag_eq]
  have halg_imp : (∀ i, IsAlgebraic ℚ (c i)) →
      IsAlgebraic ℚ α ∧ IsAlgebraic ℚ β ∧ IsAlgebraic ℚ γ := fun hc_alg ↦ by
    have hcoeff_alg : ∀ k, IsAlgebraic ℚ (P.coeff k) := fun k ↦ by
      let Q₀ : Fin 4 → Polynomial ℚ :=
        fun i ↦ ∏ j ∈ Finset.univ.erase i, (C (q : ℚ) * X + C (r j : ℚ))
      have hP_map : P = ∑ i : Fin 4, C (c i) * (Q₀ i).map (algebraMap ℚ ℂ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Q₀, sZ, Polynomial.map_prod]
      rw [hP_map, Polynomial.finsetSum_coeff]
      refine Finset.sum_induction _ (fun z ↦ IsAlgebraic ℚ z)
        (fun _ _ hz₁ hz₂ ↦ hz₁.add hz₂) isAlgebraic_zero fun i _ ↦ ?_
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
      exact (hc_alg i).mul (isAlgebraic_algebraMap ((Q₀ i).coeff k))
    exact ⟨hcoeff_alg 2, hcoeff_alg 1, hcoeff_alg 0⟩
  have hser : deg4Series α β γ q r =
      periodicHarmonicSum (tijdemanPeriodicFun q (fun j ↦ (r j : ℤ)) c) := by
    rw [deg4Series_eq_periodicHarmonicSum α β γ hq hr hr_range, hlag_eq]
  exact ⟨α, β, γ, fun i ↦ congrFun hlag_eq i, hcop, hadj, halg_imp, hser⟩

/-- If four nonzero algebraic residues `c : Fin 4 → ℂ` with `∑ i, c i = 0` lie in an intermediate
field `K / ℚ` over which the `q`-th cyclotomic polynomial is irreducible, and the associated
four-node `periodicHarmonicSum` vanishes, then `coprimeCount q r < 4`. -/
theorem linear_coprimeCount_lt_four {q : ℕ} (hq : 0 < q) {r : Fin 4 → ℕ}
    (hr : Function.Injective r) (hr_range : ∀ i, 1 ≤ r i ∧ r i ≤ q) {c : Fin 4 → ℂ}
    (hc_ne : ∀ i, c i ≠ 0) (hc_sum : ∑ i : Fin 4, c i = 0)
    (hc_alg : ∀ i, IsAlgebraic ℚ (c i)) {K : IntermediateField ℚ ℂ}
    (hcK : ∀ i, c i ∈ K) (hirr : Irreducible (Polynomial.cyclotomic q K))
    (hzero : periodicHarmonicSum (tijdemanPeriodicFun q (fun j ↦ (r j : ℤ)) c) = 0) :
    coprimeCount q r < 4 := by
  obtain ⟨α, β, γ, _, hcop, hadj, halg_imp, hser⟩ :=
    exists_deg4NumPoly_of_linear_residues hq hr hr_range hc_ne hc_sum
  obtain ⟨hα, hβ, hγ⟩ := halg_imp hc_alg
  have hle : IntermediateField.adjoin ℚ ({α, β, γ} : Set ℂ) ≤ K := by
    rw [hadj]
    exact IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact hcK i)
  have hirr' : Irreducible (Polynomial.cyclotomic q
      (IntermediateField.adjoin ℚ (Set.range (deg4NumPoly α β γ).coeff))) := by
    rw [adjoin_range_coeff_deg4NumPoly]
    exact irreducible_cyclotomic_of_le hle hirr
  exact prop3_1_coprimeCount_lt hq (by norm_num) hr hr_range
    (deg4NumPoly_degree_add_one_lt α β γ) (isAlgebraic_deg4NumPoly_coeff hα hβ hγ)
    hcop hirr' (by rw [← deg4Series_eq_generalRatSum, hser, hzero])

end Papers.arxiv_0909_2387
