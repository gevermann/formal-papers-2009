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

public import Papers.arxiv_0909_2387.CoprimeBounds
public import Papers.arxiv_0909_2387.TwoAdicClaim
public import PaperLib.NumberTheory.Transcendental.PeriodicSum.PartialFraction
public import PaperLib.NumberTheory.Transcendental.PeriodicSum.Okada
public import PaperLib.NumberTheory.Transcendental.PeriodicSum.SmoothDirichlet

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic

/-!
# Classification of the Two-Coprime Case ($\rho = 2$)

Complete classification of vanishing degree-4 rational series with exactly two shifts coprime to
the modulus $q$ ($\rho = 2$) for Pingzhi Yuan and Juan Li's paper *On the transcendence of some
infinite sums*, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_0909_2387.prop3_2_case_two_exact_dvd`: when $2 \parallel q$, forces $q = 6$,
  $\mathrm{range}(r) = \{1, 2, 4, 5\}$, and the `deg4NumPoly 36 36 (-1)` family.
- `Papers.arxiv_0909_2387.prop3_2_case_q_eq_four`: when $q = 4$, forces the
  `deg4NumPoly 16 12 (-1)` family.
- `Papers.arxiv_0909_2387.prop3_2_case_four_dvd_gt_four`: excludes $4 \mid q$ with $4 < q$.
- `Papers.arxiv_0909_2387.prop3_2_of_eq_zero`,
  `Papers.arxiv_0909_2387.prop3_2_transcendental_iff`: vanishing characterization and
  transcendence dichotomy in the $\rho = 2$ regime.
- `Papers.arxiv_0909_2387.linear_two_coprime_exceptional`: four-term linear partial-fraction
  corollary classifying vanishing mean-zero harmonic sums with $\rho = 2$.

## Source correspondence

- `arXiv:0909.2387`, Section 3, Proposition 3.2 (lines 453–698): `prop3_2_case_two_exact_dvd`
  (lines 514–583), `prop3_2_case_q_eq_four` (lines 585–599), `prop3_2_case_four_dvd_gt_four`
  (lines 601–674), `prop3_2_of_eq_zero` and `prop3_2_transcendental_iff` (lines 453–471; the
  printed display at line 458 has a typographical `= 0` before asserting transcendence of $T$),
  and `linear_two_coprime_exceptional` (applied in Propositions 3.3 and 3.4).
-/

public section

namespace Papers.arxiv_0909_2387

open Polynomial PaperLib.NumberTheory

private noncomputable abbrev twoCoprimeFun {m : ℕ} (q : ℕ) (r : Fin m → ℕ)
    (P : Polynomial ℂ) : ℕ → ℂ :=
  tijdemanPeriodicFun q (fun i ↦ (r i : ℤ))
    (lagrangePartialFractionCoeff q (fun i ↦ (r i : ℤ)) P)

private lemma four_le_of_inj_Icc {q : ℕ} {r : Fin 4 → ℕ} (hr : Function.Injective r)
    (hr_range : ∀ i, 1 ≤ r i ∧ r i ≤ q) : 4 ≤ q := by
  have hcard := Finset.card_le_card (Finset.image_subset_iff.mpr fun i _ ↦
    Finset.mem_Icc.mpr (hr_range i) : Finset.image r Finset.univ ⊆ Finset.Icc 1 q)
  rw [Finset.card_image_of_injective _ hr, Finset.card_univ, Fintype.card_fin,
    Nat.card_Icc] at hcard; omega

private lemma isCoprime_prod_comp_perm {q m : ℕ} {P : Polynomial ℂ} {r : Fin m → ℕ}
    (σ : Equiv.Perm (Fin m))
    (hcop : IsCoprime P (∏ i : Fin m, (C (q : ℂ) * X + C (r i : ℂ)))) :
    IsCoprime P (∏ i : Fin m, (C (q : ℂ) * X + C ((r ∘ σ) i : ℂ))) := by
  simp only [Function.comp_apply]
  rwa [Equiv.prod_comp σ fun i : Fin m ↦ C (q : ℂ) * X + C (r i : ℂ)]

private lemma lagrangeCoeff_comp_perm {m : ℕ} (q : ℕ) {r : Fin m → ℕ} (P : Polynomial ℂ)
    (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    lagrangePartialFractionCoeff q (fun j ↦ (r (σ j) : ℤ)) P i =
      lagrangePartialFractionCoeff q (fun j ↦ (r j : ℤ)) P (σ i) := by
  rw [lagrangePartialFractionCoeff_def, lagrangePartialFractionCoeff_def]; congr 1
  refine Finset.prod_nbij (fun j ↦ σ j)
    (fun j hj ↦ Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp hj).1 (σ.injective h), Finset.mem_univ _⟩)
    (fun _ _ _ _ hab ↦ σ.injective hab)
    (fun k hk ↦ ⟨σ.symm k, Finset.mem_coe.mpr (Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp (Finset.mem_coe.mp hk)).1 (by rw [← σ.apply_symm_apply k, h]),
        Finset.mem_univ _⟩), σ.apply_symm_apply k⟩)
    (fun _ _ ↦ rfl)

private lemma twoCoprimeFun_comp_perm {m : ℕ} (q : ℕ) (r : Fin m → ℕ) (P : Polynomial ℂ)
    (σ : Equiv.Perm (Fin m)) : twoCoprimeFun q (r ∘ σ) P = twoCoprimeFun q r P := by
  ext n; simp only [twoCoprimeFun, tijdemanPeriodicFun_def, Function.comp_apply,
    lagrangeCoeff_comp_perm]
  exact Equiv.sum_comp σ fun j ↦ if (n : ℤ) % (q : ℤ) = (r j : ℤ) % (q : ℤ) then
    lagrangePartialFractionCoeff q (fun i ↦ (r i : ℤ)) P j else 0

private lemma range_fin4_of_pairs {r : Fin 4 → ℕ} {a b c d : ℕ}
    (h01 : (r 0 = a ∧ r 1 = b) ∨ (r 0 = b ∧ r 1 = a))
    (h23 : (r 2 = c ∧ r 3 = d) ∨ (r 2 = d ∧ r 3 = c)) : Set.range r = {c, a, b, d} := by
  ext z; constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      rcases h23 with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> simp [h0, h1, h2, h3]
  · intro hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases h23 with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;>
      rcases hz with rfl | rfl | rfl | rfl
    all_goals first | exact ⟨0, h0⟩ | exact ⟨1, h1⟩ | exact ⟨2, h2⟩ | exact ⟨3, h3⟩

private lemma factorization_two_eq_one {n : ℕ} (hn : n ≠ 0) (h2 : 2 ∣ n) (h4 : ¬ 4 ∣ n) :
    n.factorization 2 = 1 := by
  have := Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn h2
  have : n.factorization 2 < 2 := by
    by_contra hge2
    exact h4 ((Nat.prime_two.pow_dvd_iff_le_factorization (k := 2) hn).mpr (by omega))
  omega

private lemma mem_pair_units_of_f_ne_zero {q : ℕ} (hq : 0 < q) {r : Fin 4 → ℕ}
    (hr : Function.Injective r) (hr_range : ∀ i, 1 ≤ r i ∧ r i ≤ q) {P : Polynomial ℂ}
    (hcop : IsCoprime P (∏ i : Fin 4, (C (q : ℂ) * X + C (r i : ℂ))))
    (hr0 : r 0 ∈ okadaNonUnits q) (hr1 : r 1 ∈ okadaNonUnits q) {a : ℕ}
    (ha : a ∈ okadaUnits q) (hne : twoCoprimeFun q r P a ≠ 0) : a = r 2 ∨ a = r 3 := by
  obtain ⟨k, hk⟩ := (tijdemanPeriodicFun_nat_ne_zero_iff_mem_range hq hr hr_range hcop
    (mem_okadaUnits.mp ha).1 (mem_okadaUnits.mp ha).2.1).mp hne
  fin_cases k
  · exact absurd (hk ▸ hr0) (Finset.disjoint_left.mp (disjoint_okadaUnits_okadaNonUnits q) ha)
  · exact absurd (hk ▸ hr1) (Finset.disjoint_left.mp (disjoint_okadaUnits_okadaNonUnits q) ha)
  · exact Or.inl hk.symm
  · exact Or.inr hk.symm

/-! ### Case 1a: $2 \parallel q$ -/

private lemma oddTwoOrder_three : oddTwoOrder 3 (by decide) = 2 := by
  have := oddTwoOrder_pos (Q := 3) (by norm_num) (by decide)
  have hdvd : oddTwoOrder 3 (by decide) ∣ 2 :=
    (two_pow_modEq_one_iff_oddTwoOrder_dvd (by norm_num) (by decide) 2).mp (by decide)
  have hne1 : oddTwoOrder 3 (by decide) ≠ 1 := fun h1 ↦ by
    have hmod : 2 ^ 1 ≡ 1 [MOD 3] :=
      (two_pow_modEq_one_iff_oddTwoOrder_dvd (by norm_num) (by decide) 1).mpr (by rw [h1])
    revert hmod; decide
  have := Nat.le_of_dvd (by norm_num) hdvd; omega

private lemma oddTwoOrder_one : oddTwoOrder 1 (by decide) = 1 :=
  Nat.eq_one_of_dvd_one
    ((two_pow_modEq_one_iff_oddTwoOrder_dvd (by norm_num) (by decide) 1).mp (by decide))

private lemma factorization_four_two : (4 : ℕ).factorization 2 = 2 := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply,
    Nat.Prime.factorization_self Nat.prime_two, smul_eq_mul, mul_one]

private lemma two_le_of_modEq_ne {q a b k : ℕ} (hk : 1 ≤ k) (h : a * 2 ^ k ≡ b [MOD q])
    (hne : ¬ a * 2 ^ 1 ≡ b [MOD q]) : 2 ≤ k := by
  by_contra; have hk1 : k = 1 := by omega
  exact hne (hk1 ▸ h)

private lemma prop3_2_q6_ordered {α β γ : ℂ} {r : Fin 4 → ℕ}
    (hr : Function.Injective r) (hr_range : ∀ i, 1 ≤ r i ∧ r i ≤ 6)
    (hcop : IsCoprime (deg4NumPoly α β γ) (∏ i : Fin 4, (C ((6 : ℕ) : ℂ) * X + C (r i : ℂ))))
    (hr0 : r 0 ∈ okadaNonUnits 6) (hr1 : r 1 ∈ okadaNonUnits 6)
    (hr2 : r 2 ∈ okadaUnits 6) (hr3 : r 3 ∈ okadaUnits 6) (h0 : r 0 = 2) (h1 : r 1 = 4)
    (hf01 : twoCoprimeFun 6 r (deg4NumPoly α β γ) (r 0) +
      twoCoprimeFun 6 r (deg4NumPoly α β γ) (r 1) = 0)
    (hst : ∀ a ∈ okadaUnits 6,
      okadaSmoothPartialSum 6 (twoCoprimeFun 6 r (deg4NumPoly α β γ)) a = 0) :
    IsDeg4Exceptional α β γ 6 r := by
  set f := twoCoprimeFun 6 r (deg4NumPoly α β γ)
  have hu6 : ∀ {x}, x ∈ okadaUnits 6 → x = 1 ∨ x = 5 := fun {x} hx ↦ by
    rcases mem_okadaUnits.mp hx with ⟨hx1, hx6, hxc⟩; interval_cases x <;> simp_all [Nat.Coprime]
  have hrange : Set.range r = {1, 2, 4, 5} := range_fin4_of_pairs (Or.inl ⟨h0, h1⟩) (by
    have : r 2 ≠ r 3 := fun h ↦ absurd (hr h) (by decide)
    rcases hu6 hr2 with h2 | h2 <;> rcases hu6 hr3 with h3 | h3 <;> omega)
  have hp2_0 : ∀ p, p.Prime → p ∣ r 0 → p ∣ 6 → p = 2 := fun p hp hpr _ ↦
    (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (h0 ▸ hpr)
  have hp2_1 : ∀ p, p.Prime → p ∣ r 1 → p ∣ 6 → p = 2 := fun p hp hpr _ ↦
    (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (hp.dvd_of_dvd_pow (n := 2) (by simpa [h1] using hpr))
  have heq1 := okadaSmoothPartialSum_pair_pow_two (q := 6) (α := 1) (Q := 3) (a := 1)
    (by norm_num) le_rfl (by norm_num) (by decide) hr hr_range hr0 hr1 hr2 hr3
    (by rw [h0]) (by rw [h1]; decide) hp2_0 hp2_1 (mem_okadaUnits.mpr (by decide))
    (hst 1 (mem_okadaUnits.mpr (by decide))) (k₀ := 1) (k₁ := 2) (by rw [h0]; decide)
    (fun _ hk _ ↦ hk) (by rw [h1]; decide) fun _ hk h ↦ two_le_of_modEq_ne hk (h1 ▸ h) (by decide)
  have heq5 := okadaSmoothPartialSum_pair_pow_two (q := 6) (α := 1) (Q := 3) (a := 5)
    (by norm_num) le_rfl (by norm_num) (by decide) hr hr_range hr0 hr1 hr2 hr3
    (by rw [h0]) (by rw [h1]; decide) hp2_0 hp2_1 (mem_okadaUnits.mpr (by decide))
    (hst 5 (mem_okadaUnits.mpr (by decide))) (k₀ := 2) (k₁ := 1) (by rw [h0]; decide)
    (fun _ hk h ↦ two_le_of_modEq_ne hk (h0 ▸ h) (by decide))
    (by rw [h1]; decide) (fun _ hk _ ↦ hk)
  dsimp only at heq1 heq5
  rw [h0, h1, oddTwoOrder_three, Nat.Prime.factorization_self Nat.prime_two,
    factorization_four_two] at heq1 heq5
  have hf4 : f 4 = -f 2 := eq_neg_of_add_eq_zero_right (by simpa [f, h0, h1] using hf01)
  have hf1 : f 1 = -(1 / 3 : ℂ) * f 2 := by
    change f 1 + f 2 * _ + f 4 * _ = 0 at heq1; rw [hf4] at heq1; norm_num at heq1
    linear_combination heq1
  have hf5 : f 5 = (1 / 3 : ℂ) * f 2 := by
    change f 5 + f 2 * _ + f 4 * _ = 0 at heq5; rw [hf4] at heq5; norm_num at heq5
    linear_combination heq5
  set c : ℂ := (2 / 3 : ℂ) * f 2
  rw [isDeg4Exceptional_iff]
  refine Or.inr ⟨rfl, hrange, c, mul_ne_zero (by norm_num)
    (h0 ▸ tijdemanPeriodicFun_nat_apply_ne_zero_of_isCoprime (by norm_num) hr hr_range hcop 0),
    eq_C_mul_of_lagrangePartialFractionCoeff_eq (q := 6) (by norm_num) hr
      (deg4NumPoly_degree_lt α β γ) (deg4NumPoly_degree_lt 36 36 (-1)) fun i ↦ ?_⟩
  rw [← tijdemanPeriodicFun_nat_apply_eq (by norm_num) hr hr_range
      (lagrangePartialFractionCoeff 6 (fun j ↦ (r j : ℤ)) (deg4NumPoly α β γ)) i,
    lagrangeCoeff_q6_of_range hr hrange i]
  change f (r i) = c * _
  have hri : r i = 1 ∨ r i = 2 ∨ r i = 4 ∨ r i = 5 := by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
      (hrange ▸ ⟨i, rfl⟩ : r i ∈ ({1, 2, 4, 5} : Set ℕ))
  rcases hri with h | h | h | h <;> rw [h] <;> simp [c, hf1, hf4, hf5] <;> ring

/-- In the two-coprime normal form with `2 ∣ q`, `¬ 4 ∣ q`, and `2` the unique common prime factor
of `r 0`, `r 1`, and `q`, vanishing of the smooth partial sums and prime-weight relations forces
the exceptional `q = 6` family. -/
theorem prop3_2_case_two_exact_dvd {α β γ : ℂ} {q : ℕ} (hq : 0 < q) (hq2 : 2 ∣ q) (hq4 : ¬ 4 ∣ q)
    {r : Fin 4 → ℕ} (hr : Function.Injective r) (hr_range : ∀ i, 1 ≤ r i ∧ r i ≤ q)
    (hcop : IsCoprime (deg4NumPoly α β γ) (∏ i : Fin 4, (C (q : ℂ) * X + C (r i : ℂ))))
    (hr0 : r 0 ∈ okadaNonUnits q) (hr1 : r 1 ∈ okadaNonUnits q)
    (hr2 : r 2 ∈ okadaUnits q) (hr3 : r 3 ∈ okadaUnits q)
    (h2_r0 : 2 ∣ r 0) (h2_r1 : 2 ∣ r 1)
    (hp2_0 : ∀ p : ℕ, p.Prime → p ∣ r 0 → p ∣ q → p = 2)
    (hp2_1 : ∀ p : ℕ, p.Prime → p ∣ r 1 → p ∣ q → p = 2)
    (hst : ∀ a ∈ okadaUnits q,
      okadaSmoothPartialSum q
        (tijdemanPeriodicFun q (fun i ↦ (r i : ℤ))
          (lagrangePartialFractionCoeff q (fun i ↦ (r i : ℤ)) (deg4NumPoly α β γ))) a = 0)
    (hpr : ∀ p ∈ q.primeFactors,
      ∑ x ∈ okadaNonUnits q,
        tijdemanPeriodicFun q (fun i ↦ (r i : ℤ))
          (lagrangePartialFractionCoeff q (fun i ↦ (r i : ℤ)) (deg4NumPoly α β γ)) x *
          (okadaWeight q x p : ℂ) = 0) :
    IsDeg4Exceptional α β γ q r := by
  set f := twoCoprimeFun q r (deg4NumPoly α β γ)
  have hq_fac2 : q.factorization 2 = 1 := factorization_two_eq_one hq.ne' hq2 hq4
  have hw2 : ∀ {x}, x ≠ 0 → 2 ∣ x → okadaWeight q x 2 = 2 := fun {x} hx0 hx2 ↦ by
    rw [okadaWeight_of_mem_fullValPrimes (mem_okadaFullValPrimes.mpr ⟨Nat.prime_two, hq2, hq.ne',
      hq_fac2 ▸ Nat.Prime.factorization_pos_of_dvd Nat.prime_two hx0 hx2⟩), hq_fac2]; norm_num
  have hf01 : f (r 0) + f (r 1) = 0 := by
    have hp2 := hpr 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hq2, hq.ne'⟩)
    rw [sum_okadaNonUnits_pair_mul hq hr hr_range hr0 hr1 hr2 hr3,
      hw2 (by have := (hr_range 0).1; omega) h2_r0,
      hw2 (by have := (hr_range 1).1; omega) h2_r1] at hp2
    change f (r 0) * ((2 : ℚ) : ℂ) + f (r 1) * ((2 : ℚ) : ℂ) = 0 at hp2
    push_cast at hp2; linear_combination hp2 / 2
  let Q : ℕ := q / 2
  have hq_eq : q = 2 * Q := (Nat.mul_div_cancel' hq2).symm
  have hQ_pos : 0 < Q := Nat.div_pos (Nat.le_of_dvd hq hq2) (by norm_num)
  have hQ_odd : ¬ 2 ∣ Q := fun ⟨t, ht⟩ ↦ hq4 ⟨t, by rw [hq_eq, ht]; ring⟩
  have hr0_cop_Q : (r 0).Coprime Q := by
    by_contra hnc; obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hnc
    exact hQ_odd ((hp2_0 p hp (hpg.trans (Nat.gcd_dvd_left _ _))
      ((hpg.trans (Nat.gcd_dvd_right _ _)).trans (hq_eq ▸ dvd_mul_left Q 2))) ▸
      hpg.trans (Nat.gcd_dvd_right _ _))
  have : NeZero Q := ⟨hQ_pos.ne'⟩
  let u2 : (ZMod Q)ˣ := ZMod.unitOfCoprime 2 (Nat.prime_two.coprime_iff_not_dvd.mpr hQ_odd)
  let y : ℕ → ℕ := fun i ↦ (((u2⁻¹ ^ i : (ZMod Q)ˣ) : ZMod Q) * (r 0 : ZMod Q)).val
  let x : ℕ → ℕ := fun i ↦ if y i % 2 = 1 then y i else y i + Q
  have hx_modQ : ∀ i, 2 ^ i * x i ≡ r 0 [MOD Q] := fun i ↦ by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      show ((x i : ℕ) : ZMod Q) = (y i : ZMod Q) by dsimp only [x]; split_ifs <;> simp,
      ZMod.natCast_zmod_val, show (2 : ZMod Q) ^ i = ((u2 ^ i : (ZMod Q)ˣ) : ZMod Q) by
        rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Nat.cast_ofNat],
      ← mul_assoc, ← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow, Units.val_one, one_mul]
  have hx_copQ : ∀ i, (x i).Coprime Q := fun i ↦ by
    by_contra hnc; obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hnc
    have hpQ : p ∣ Q := hpg.trans (Nat.gcd_dvd_right _ _)
    have hpr0 : p ∣ r 0 := ((Nat.ModEq.of_dvd hpQ (hx_modQ i)).dvd_iff dvd_rfl).mp
      (dvd_mul_of_dvd_right (hpg.trans (Nat.gcd_dvd_left _ _)) (2 ^ i))
    exact hp.not_dvd_one (hr0_cop_Q.gcd_eq_one ▸ Nat.dvd_gcd hpr0 hpQ)
  have hx_units : ∀ i, x i ∈ okadaUnits q := fun i ↦ mem_okadaUnits.mpr
    ⟨by have : y i < Q := ZMod.val_lt _; dsimp only [x]; split_ifs <;> omega,
     by have : y i < Q := ZMod.val_lt _; dsimp only [x]; split_ifs <;> omega,
     hq_eq ▸ ((Nat.prime_two.coprime_iff_not_dvd.mpr (by
       have : Q % 2 = 1 := by omega
       dsimp only [x]; split_ifs <;> omega)).symm.mul_right (hx_copQ i))⟩
  let u₀ : ℕ := oddTwoOrder Q hQ_odd
  have hx_inj : Set.InjOn x (Finset.Icc 1 u₀ : Set ℕ) := fun i hi j hj hij ↦
    eq_of_modEq_Icc (Finset.mem_Icc.mp hi) (Finset.mem_Icc.mp hj)
      ((two_pow_modEq_two_pow_iff hQ_pos hQ_odd i j).mp
        (Nat.ModEq.cancel_right_of_coprime (hx_copQ i).symm
          ((hx_modQ i).trans (hij ▸ (hx_modQ j).symm))))
  have himg_sub : Finset.image x (Finset.Icc 1 u₀) ⊆ ({r 2, r 3} : Finset ℕ) := fun z hz ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hmodq : r 0 ≡ 2 ^ i * x i [MOD q] := by
      rw [hq_eq, ← Nat.modEq_and_modEq_iff_modEq_mul
        (Nat.prime_two.coprime_iff_not_dvd.mpr hQ_odd)]
      exact ⟨(Nat.modEq_zero_iff_dvd.mpr h2_r0).trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _)).symm,
        (hx_modQ i).symm⟩
    have hfx := prop3_2_claim_two_pow_mul_ne_zero hq hq2 hq4 hr hr_range hcop hr0 hr1 hr2 hr3
      h2_r0 h2_r1 hp2_0 hp2_1 hf01 (hx_units i) (hst (x i) (hx_units i)) hi1 hmodq
    rcases mem_pair_units_of_f_ne_zero hq hr hr_range hcop hr0 hr1 (hx_units i) hfx with h | h <;>
      simp [h]
  have hu₀_le : u₀ ≤ 2 := by
    have hcard := Finset.card_le_card himg_sub
    rw [Finset.card_image_of_injOn hx_inj, Nat.card_Icc] at hcard
    have : ({r 2, r 3} : Finset ℕ).card ≤ 2 := Finset.card_le_two; omega
  have hu₀_pos : 0 < u₀ := oddTwoOrder_pos hQ_pos hQ_odd
  have hQ2_le : 2 ≤ Q := by have := four_le_of_inj_Icc hr hr_range; omega
  have hu₀_eq2 : u₀ = 2 := by
    have hne1 : u₀ ≠ 1 := fun h1 ↦ by
      have hmod := (two_pow_modEq_one_iff_oddTwoOrder_dvd hQ_pos hQ_odd 1).mpr
        (by change u₀ ∣ 1; rw [h1])
      have := Nat.le_of_dvd one_pos
        (by simpa using (Nat.modEq_iff_dvd' (by norm_num : 1 ≤ 2)).mp hmod.symm : Q ∣ 1); omega
    omega
  have hq6 : q = 6 := by
    have hmod := (two_pow_modEq_one_iff_oddTwoOrder_dvd hQ_pos hQ_odd 2).mpr
      (by change u₀ ∣ 2; rw [hu₀_eq2])
    have := Nat.le_of_dvd (by norm_num)
      (by simpa using (Nat.modEq_iff_dvd' (by norm_num : 1 ≤ 4)).mp hmod.symm : Q ∣ 3)
    have : Q ≠ 2 := fun h2 ↦ hQ_odd (h2 ▸ dvd_rfl); omega
  subst hq6
  have hnon6 : ∀ {x}, 1 ≤ x → x ≤ 6 → 2 ∣ x →
      (∀ p, p.Prime → p ∣ x → p ∣ 6 → p = 2) → x = 2 ∨ x = 4 := fun {x} _ _ _ hpx ↦ by
    have : ¬ 3 ∣ x := fun h3x ↦ absurd (hpx 3 Nat.prime_three h3x (by decide)) (by decide); omega
  have h01 : (r 0 = 2 ∧ r 1 = 4) ∨ (r 0 = 4 ∧ r 1 = 2) := by
    have : r 0 ≠ r 1 := fun h ↦ absurd (hr h) (by decide)
    rcases hnon6 (hr_range 0).1 (hr_range 0).2 h2_r0 hp2_0 with h0 | h0 <;>
      rcases hnon6 (hr_range 1).1 (hr_range 1).2 h2_r1 hp2_1 with h1 | h1 <;> omega
  rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact prop3_2_q6_ordered hr hr_range hcop hr0 hr1 hr2 hr3 h0 h1 hf01 hst
  · let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    have hfun := twoCoprimeFun_comp_perm 6 r (deg4NumPoly α β γ) σ
    have hσ : σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 2 ∧ σ 3 = 3 := by decide
    rw [← isDeg4Exceptional_perm α β γ 6 r σ]
    exact prop3_2_q6_ordered (hr.comp σ.injective) (fun i ↦ hr_range (σ i))
      (isCoprime_prod_comp_perm σ hcop) (by simp [hσ.1, hr1]) (by simp [hσ.2.1, hr0])
      (by simp [hσ.2.2.1, hr2]) (by simp [hσ.2.2.2, hr3]) (by simp [hσ.1, h1])
      (by simp [hσ.2.1, h0])
      (by rw [hfun]; simp only [Function.comp_apply, hσ.1, hσ.2.1]; rw [add_comm]; exact hf01)
      (fun a ha ↦ by rw [hfun]; exact hst a ha)

/-! ### Case 1b: $q = 4$ -/

private lemma prop3_2_q4_ordered {α β γ : ℂ} {r : Fin 4 → ℕ}
    (hr : Function.Injective r) (hr_range : ∀ i, 1 ≤ r i ∧ r i ≤ 4)
    (hcop : IsCoprime (deg4NumPoly α β γ) (∏ i : Fin 4, (C ((4 : ℕ) : ℂ) * X + C (r i : ℂ))))
    (hr0 : r 0 ∈ okadaNonUnits 4) (hr1 : r 1 ∈ okadaNonUnits 4)
    (hr2 : r 2 ∈ okadaUnits 4) (hr3 : r 3 ∈ okadaUnits 4) (h0 : r 0 = 2) (h1 : r 1 = 4)
    (hst : ∀ a ∈ okadaUnits 4,
      okadaSmoothPartialSum 4 (twoCoprimeFun 4 r (deg4NumPoly α β γ)) a = 0)
    (hpr : ∀ p ∈ (4 : ℕ).primeFactors,
      ∑ x ∈ okadaNonUnits 4,
        twoCoprimeFun 4 r (deg4NumPoly α β γ) x * (okadaWeight 4 x p : ℂ) = 0) :
    IsDeg4Exceptional α β γ 4 r := by
  set f := twoCoprimeFun 4 r (deg4NumPoly α β γ)
  have hu4 : ∀ {x}, x ∈ okadaUnits 4 → x = 1 ∨ x = 3 := fun {x} hx ↦ by
    rcases mem_okadaUnits.mp hx with ⟨hx1, hx4, hxc⟩; interval_cases x <;> simp_all [Nat.Coprime]
  have hrange : Set.range r = {1, 2, 3, 4} := by
    rw [range_fin4_of_pairs (c := 1) (d := 3) (Or.inl ⟨h0, h1⟩) (by
      have : r 2 ≠ r 3 := fun h ↦ absurd (hr h) (by decide)
      rcases hu4 hr2 with h2 | h2 <;> rcases hu4 hr3 with h3 | h3 <;> omega)]
    ext z; simp; tauto
  have hfac2 : (2 : ℕ).factorization 2 = 1 := Nat.Prime.factorization_self Nat.prime_two
  have hf2 : f 2 = -3 * f 4 := by
    have hw2 : okadaWeight 4 2 2 = 1 := by
      rw [okadaWeight_of_notMem_fullValPrimes
        (by simp [mem_okadaFullValPrimes, factorization_four_two, hfac2]), hfac2]; norm_num
    have hw4 : okadaWeight 4 4 2 = 3 := by
      rw [okadaWeight_of_mem_fullValPrimes (mem_okadaFullValPrimes.mpr
        ⟨Nat.prime_two, by decide, by norm_num, le_rfl⟩), factorization_four_two]; norm_num
    have hp2 := hpr 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by decide, by norm_num⟩)
    rw [sum_okadaNonUnits_pair_mul (by norm_num) hr hr_range hr0 hr1 hr2 hr3, h0, h1, hw2,
      hw4] at hp2
    change f 2 * ((1 : ℚ) : ℂ) + f 4 * ((3 : ℚ) : ℂ) = 0 at hp2
    push_cast at hp2; linear_combination hp2
  have hp2_q4 : ∀ {x}, ∀ p, p.Prime → p ∣ x → p ∣ 4 → p = 2 := fun p hp _ hp4 ↦
    (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (hp.dvd_of_dvd_pow (n := 2) (by simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using hp4))
  have hfa : ∀ a, a = 1 ∨ a = 3 → f a = f 4 := fun a ha ↦ by
    have ha_u : a ∈ okadaUnits 4 := mem_okadaUnits.mpr (by rcases ha with rfl | rfl <;> decide)
    have heq := okadaSmoothPartialSum_pair_pow_two (q := 4) (α := 2) (Q := 1) (a := a)
      (by norm_num) (by norm_num) one_pos (by decide) hr hr_range hr0 hr1 hr2 hr3
      (by rw [h0]) (by rw [h1]; decide) hp2_q4 hp2_q4 ha_u (hst a ha_u) (k₀ := 1) (k₁ := 2)
      (by rw [h0]; rcases ha with rfl | rfl <;> decide) (fun _ hk _ ↦ hk)
      (by rw [h1]; rcases ha with rfl | rfl <;> decide) fun _ hk h ↦
        two_le_of_modEq_ne hk (h1 ▸ h) (by rcases ha with rfl | rfl <;> decide)
    dsimp only at heq; rw [h0, h1, oddTwoOrder_one, hfac2, factorization_four_two] at heq
    change f a + f 2 * _ + f 4 * _ = 0 at heq; rw [hf2] at heq; norm_num at heq
    linear_combination heq
  set c : ℂ := -2 * f 4
  rw [isDeg4Exceptional_iff]
  refine Or.inl ⟨rfl, hrange, c, mul_ne_zero (by norm_num)
    (h1 ▸ tijdemanPeriodicFun_nat_apply_ne_zero_of_isCoprime (by norm_num) hr hr_range hcop 1),
    eq_C_mul_of_lagrangePartialFractionCoeff_eq (q := 4) (by norm_num) hr
      (deg4NumPoly_degree_lt α β γ) (deg4NumPoly_degree_lt 16 12 (-1)) fun i ↦ ?_⟩
  rw [← tijdemanPeriodicFun_nat_apply_eq (by norm_num) hr hr_range
      (lagrangePartialFractionCoeff 4 (fun j ↦ (r j : ℤ)) (deg4NumPoly α β γ)) i,
    lagrangeCoeff_q4_of_range hr hrange i]
  change f (r i) = c * _
  have hri : r i = 1 ∨ r i = 2 ∨ r i = 3 ∨ r i = 4 := by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
      (hrange ▸ ⟨i, rfl⟩ : r i ∈ ({1, 2, 3, 4} : Set ℕ))
  rcases hri with h | h | h | h <;> rw [h] <;>
    simp [c, hf2, hfa 1 (Or.inl rfl), hfa 3 (Or.inr rfl)] <;> ring

/-- In the two-coprime normal form with `q = 4`, vanishing of the smooth partial sums and
prime-weight relations forces the exceptional `q = 4` family. -/
theorem prop3_2_case_q_eq_four {α β γ : ℂ} {r : Fin 4 → ℕ}
    (hr : Function.Injective r) (hr_range : ∀ i, 1 ≤ r i ∧ r i ≤ 4)
    (hcop : IsCoprime (deg4NumPoly α β γ) (∏ i : Fin 4, (C ((4 : ℕ) : ℂ) * X + C (r i : ℂ))))
    (hr0 : r 0 ∈ okadaNonUnits 4) (hr1 : r 1 ∈ okadaNonUnits 4)
    (hr2 : r 2 ∈ okadaUnits 4) (hr3 : r 3 ∈ okadaUnits 4)
    (hst : ∀ a ∈ okadaUnits 4,
      okadaSmoothPartialSum 4
        (tijdemanPeriodicFun 4 (fun i ↦ (r i : ℤ))
          (lagrangePartialFractionCoeff 4 (fun i ↦ (r i : ℤ)) (deg4NumPoly α β γ))) a = 0)
    (hpr : ∀ p ∈ (4 : ℕ).primeFactors,
      ∑ x ∈ okadaNonUnits 4,
        tijdemanPeriodicFun 4 (fun i ↦ (r i : ℤ))
          (lagrangePartialFractionCoeff 4 (fun i ↦ (r i : ℤ)) (deg4NumPoly α β γ)) x *
          (okadaWeight 4 x p : ℂ) = 0) :
    IsDeg4Exceptional α β γ 4 r := by
  have hnon4 : ∀ {x}, x ∈ okadaNonUnits 4 → x = 2 ∨ x = 4 := fun {x} hx ↦ by
    rcases mem_okadaNonUnits.mp hx with ⟨hx1, hx4, hxg⟩; interval_cases x <;> simp_all
  have h01 : (r 0 = 2 ∧ r 1 = 4) ∨ (r 0 = 4 ∧ r 1 = 2) := by
    have : r 0 ≠ r 1 := fun h ↦ absurd (hr h) (by decide)
    rcases hnon4 hr0 with h0 | h0 <;> rcases hnon4 hr1 with h1 | h1 <;> omega
  rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact prop3_2_q4_ordered hr hr_range hcop hr0 hr1 hr2 hr3 h0 h1 hst hpr
  · let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    have hfun := twoCoprimeFun_comp_perm 4 r (deg4NumPoly α β γ) σ
    have hσ : σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 2 ∧ σ 3 = 3 := by decide
    rw [← isDeg4Exceptional_perm α β γ 4 r σ]
    exact prop3_2_q4_ordered (hr.comp σ.injective) (fun i ↦ hr_range (σ i))
      (isCoprime_prod_comp_perm σ hcop) (by simp [hσ.1, hr1]) (by simp [hσ.2.1, hr0])
      (by simp [hσ.2.2.1, hr2]) (by simp [hσ.2.2.2, hr3]) (by simp [hσ.1, h1])
      (by simp [hσ.2.1, h0]) (fun a ha ↦ by rw [hfun]; exact hst a ha)
      (fun p hp ↦ by rw [hfun]; exact hpr p hp)

/-! ### Case 1c: $4 \mid q$ and $q > 4$ -/

private lemma exp_eq_factorization_of_modEq_pow_two {α c x k : ℕ} (hc_odd : ¬ 2 ∣ c)
    (hx_ne : x ≠ 0) (hlt : x.factorization 2 < α) (hmod : c * 2 ^ k ≡ x [MOD 2 ^ α]) :
    k = x.factorization 2 := by
  set l := x.factorization 2
  have hge : l ≤ k := (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp
    (((Nat.prime_two.coprime_iff_not_dvd.mpr hc_odd).pow_left l).dvd_of_dvd_mul_left
      (((hmod.of_dvd (Nat.pow_dvd_pow 2 hlt.le)).dvd_iff dvd_rfl).mpr (Nat.ordProj_dvd x 2)))
  have hlt1 : k < l + 1 := by
    by_contra hge1
    have := (Nat.prime_two.pow_dvd_iff_le_factorization hx_ne).mp
      (((hmod.of_dvd (Nat.pow_dvd_pow 2 hlt)).dvd_iff dvd_rfl).mp
        (dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (not_lt.mp hge1)) c)); omega
  omega

private lemma pow_two_sub_one_eq_one_of_dvd_pow_two {u : ℕ} (hu : 0 < u)
    (hdvd : 2 ^ u - 1 ∣ 2 ^ u) : 2 ^ u - 1 = 1 := by
  by_contra hne1; obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne1
  have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    (hp.dvd_of_dvd_pow (hpd.trans hdvd))
  have : 2 ∣ 2 ^ u := dvd_pow_self 2 hu.ne'
  have : 2 ∣ 2 ^ u - 1 := hp2 ▸ hpd
  have : 1 ≤ 2 ^ u := Nat.one_le_pow u 2 (by norm_num); omega

private lemma nat_eq_of_geom_relation {m l' u₀ : ℕ} (hl' : 1 ≤ l') (hu₀ : 0 < u₀)
    (hrel : -(m : ℂ) * (2 : ℂ)⁻¹ + ((2 : ℂ) ^ l')⁻¹ * (1 - ((2 : ℂ) ^ u₀)⁻¹)⁻¹ = 0) :
    m * 2 ^ (l' - 1) * (2 ^ u₀ - 1) = 2 ^ u₀ := by
  have h2u_ge2 : 2 ≤ 2 ^ u₀ := (pow_one 2).symm ▸ Nat.pow_le_pow_right (by norm_num) hu₀
  have hsub_ne : (2 : ℂ) ^ u₀ - 1 ≠ 0 := by
    have hne : ((2 ^ u₀ - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rwa [Nat.cast_sub (by omega : 1 ≤ 2 ^ u₀), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hne
  have hinv : (1 - ((2 : ℂ) ^ u₀)⁻¹)⁻¹ = (2 : ℂ) ^ u₀ / ((2 : ℂ) ^ u₀ - 1) := by
    field_simp [pow_ne_zero u₀ (by norm_num : (2 : ℂ) ≠ 0), hsub_ne]
  rw [hinv, show (2 : ℂ) ^ l' = 2 * (2 : ℂ) ^ (l' - 1) by
    rw [← pow_succ', Nat.sub_add_cancel hl']] at hrel
  have hcl : (m : ℂ) * (2 : ℂ) ^ (l' - 1) * ((2 : ℂ) ^ u₀ - 1) = (2 : ℂ) ^ u₀ := by
    field_simp [pow_ne_zero (l' - 1) (by norm_num : (2 : ℂ) ≠ 0), hsub_ne] at hrel
    linear_combination -hrel
  have hcast : ((m * 2 ^ (l' - 1) * (2 ^ u₀ - 1) : ℕ) : ℂ) = ((2 ^ u₀ : ℕ) : ℂ) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ 2 ^ u₀),
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]; exact hcl
  exact_mod_cast hcast

private lemma false_of_four_dvd_gt_four_aux {q : ℕ} (hq4 : 4 ∣ q) (hq_gt : 4 < q)
    {r : Fin 4 → ℕ} (hr : Function.Injective r) (hr_range : ∀ i, 1 ≤ r i ∧ r i ≤ q)
    {P : Polynomial ℂ} (hP : P.degree + 1 < (4 : WithBot ℕ))
    (hcop : IsCoprime P (∏ i : Fin 4, (C (q : ℂ) * X + C (r i : ℂ))))
    (hr0 : r 0 ∈ okadaNonUnits q) (hr1 : r 1 ∈ okadaNonUnits q)
    (hr2 : r 2 ∈ okadaUnits q) (hr3 : r 3 ∈ okadaUnits q)
    (hgcd : Nat.gcd (Nat.gcd (r 0) (r 1)) q = 2) (h4_r0 : ¬ 4 ∣ r 0)
    (hp2_0 : ∀ p : ℕ, p.Prime → p ∣ r 0 → p ∣ q → p = 2)
    (hp2_1 : ∀ p : ℕ, p.Prime → p ∣ r 1 → p ∣ q → p = 2)
    (hst : ∀ a ∈ okadaUnits q, okadaSmoothPartialSum q (twoCoprimeFun q r P) a = 0)
    (hpr : ∀ p ∈ q.primeFactors,
      ∑ x ∈ okadaNonUnits q, twoCoprimeFun q r P x * (okadaWeight q x p : ℂ) = 0) :
    False := by
  classical
  set f := twoCoprimeFun q r P
  have hq : 0 < q := by omega
  have hq2 : 2 ∣ q := dvd_trans (by decide) hq4
  have h2_r0 : 2 ∣ r 0 := hgcd ▸ (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have h2_r1 : 2 ∣ r 1 := hgcd ▸ (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have hr0_ne : r 0 ≠ 0 := by have := (hr_range 0).1; omega
  have hr1_ne : r 1 ≠ 0 := by have := (hr_range 1).1; omega
  set α₀ : ℕ := q.factorization 2
  have hα₀_ge : 2 ≤ α₀ := (Nat.prime_two.pow_dvd_iff_le_factorization (k := 2) hq.ne').mp hq4
  set Q : ℕ := q / 2 ^ α₀
  have hq_eq : q = 2 ^ α₀ * Q := (Nat.mul_div_cancel' (Nat.ordProj_dvd q 2)).symm
  have hQ_pos : 0 < Q := Nat.div_pos (Nat.le_of_dvd hq (Nat.ordProj_dvd q 2)) (by positivity)
  have hQ_odd : ¬ 2 ∣ Q := fun ⟨t, ht⟩ ↦ by
    have := (Nat.prime_two.pow_dvd_iff_le_factorization hq.ne').mp
      (⟨t, by rw [hq_eq, ht, pow_succ]; ring⟩ : 2 ^ (α₀ + 1) ∣ q); omega
  have hfac0 : (r 0).factorization 2 = 1 := factorization_two_eq_one hr0_ne h2_r0 h4_r0
  set R₁ : ℕ := r 0 / 2
  have hR1_mul : R₁ * 2 ^ 1 = r 0 := by rw [pow_one, mul_comm, Nat.mul_div_cancel' h2_r0]
  have hR1_odd : ¬ 2 ∣ R₁ := fun ⟨t, ht⟩ ↦ h4_r0 ⟨t, by rw [← hR1_mul, ht]; ring⟩
  have hR1_cop : R₁.Coprime q := by
    by_contra hnc; obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hnc
    exact hR1_odd ((hp2_0 p hp ((hpg.trans (Nat.gcd_dvd_left _ _)).trans
      ⟨2, by rw [← hR1_mul, pow_one]⟩) (hpg.trans (Nat.gcd_dvd_right _ _))) ▸
      hpg.trans (Nat.gcd_dvd_left _ _))
  have hR1_u : R₁ ∈ okadaUnits q := mem_okadaUnits.mpr ⟨by have := (hr_range 0).1; omega,
    by have := (hr_range 0).2; omega, hR1_cop⟩
  let a₁ : ℕ := if r 2 + q / 2 ≤ q then r 2 + q / 2 else r 2 - q / 2
  have ha₁_mod : a₁ ≡ r 2 [MOD q / 2] := by
    dsimp only [a₁]; split_ifs
    · simp [Nat.ModEq]
    · have hsum : (r 2 - q / 2) + q / 2 = r 2 := Nat.sub_add_cancel (by omega)
      simpa [Nat.ModEq, hsum] using (Nat.add_mod_right (r 2 - q / 2) (q / 2)).symm
  have ha₁_u : a₁ ∈ okadaUnits q := mem_okadaUnits.mpr
    ⟨by have := (hr_range 2).1; dsimp only [a₁]; split_ifs <;> omega,
     by have := (hr_range 2).2; dsimp only [a₁]; split_ifs <;> omega, by
      by_contra hnc; obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hnc
      have hpq : p ∣ q := hpg.trans (Nat.gcd_dvd_right _ _)
      have hp_qd : p ∣ q / 2 := by
        by_cases hp2 : p = 2
        · subst hp2; obtain ⟨t, ht⟩ := hq4; exact ⟨t, by omega⟩
        · exact (hp.dvd_mul.mp (by rwa [Nat.mul_div_cancel' hq2])).resolve_left fun h2 ↦
            hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
      exact hp.not_dvd_one ((mem_okadaUnits.mp hr2).2.2.gcd_eq_one ▸ Nat.dvd_gcd
        (((Nat.ModEq.of_dvd hp_qd ha₁_mod).dvd_iff dvd_rfl).mp
          (hpg.trans (Nat.gcd_dvd_left _ _))) hpq)⟩
  have hfa₁ := f_eq_of_modEq_div hq hq2 hr hr_range hr0 hr1 hr2 hr3 h2_r0 h2_r1 ha₁_u hr2 ha₁_mod
    (hst a₁ ha₁_u) (hst (r 2) hr2)
  have hf23 : f (r 3) = f (r 2) := (eq_r3_of_f_eq_f_r2 hq hr hr_range hcop hr0 hr1 ha₁_u
    (by dsimp only [a₁]; split_ifs <;> omega) hfa₁) ▸ hfa₁
  have hsum4 : f (r 0) + f (r 1) + 2 * f (r 2) = 0 := by
    have hs := sum_tijdemanPeriodicFun_nat_eq_zero hq hr hr_range hP
    change ∑ j : Fin 4, f (r j) = 0 at hs; rw [Fin.sum_univ_four, hf23] at hs; linear_combination hs
  have hfR1_cases : f R₁ = 0 ∨ f R₁ = f (r 2) := by
    by_cases h0 : f R₁ = 0
    · exact Or.inl h0
    · rcases mem_pair_units_of_f_ne_zero hq hr hr_range hcop hr0 hr1 hR1_u h0 with h | h
      · exact Or.inr (h ▸ rfl)
      · exact Or.inr (h ▸ hf23)
  have hdecomp := okadaSmoothPartialSum_two_nonUnits hq hr hr_range hr0 hr1 hr2 hr3
    (A := lagrangePartialFractionCoeff q (fun i ↦ (r i : ℤ)) P) hR1_u
  change okadaSmoothPartialSum q f R₁ = f R₁ + f (r 0) * _ + f (r 1) * _ at hdecomp
  have htsum0 := tsum_inv_pow_two_zmod_eq_of_least hq_eq (by omega) hQ_pos hQ_odd hR1_cop h2_r0
    hr0_ne hp2_0 (hR1_mul ▸ Nat.ModEq.refl _) (fun _ hk _ ↦ hk)
  rw [ite_eq_right_iff.mpr (fun _ ↦ by omega), pow_one] at htsum0
  rw [hst R₁ hR1_u, htsum0] at hdecomp
  have hf0_ne : f (r 0) ≠ 0 :=
    tijdemanPeriodicFun_nat_apply_ne_zero_of_isCoprime hq hr hr_range hcop 0
  have hf1_ne : f (r 1) ≠ 0 :=
    tijdemanPeriodicFun_nat_apply_ne_zero_of_isCoprime hq hr hr_range hcop 1
  by_cases hex1 : ∃ x : ℕ, 1 ≤ x ∧ R₁ * 2 ^ x ≡ r 1 [MOD q]
  · set l' := Nat.find hex1
    obtain ⟨hl'_pos, hsol1⟩ := Nat.find_spec hex1
    rw [tsum_inv_pow_two_zmod_eq_of_least hq_eq (by omega) hQ_pos hQ_odd hR1_cop h2_r1
      hr1_ne hp2_1 hsol1 (fun k hk hsk ↦ Nat.find_min' hex1 ⟨hk, hsk⟩)] at hdecomp
    set l : ℕ := (r 1).factorization 2
    have hl_pos : 1 ≤ l := Nat.Prime.factorization_pos_of_dvd Nat.prime_two hr1_ne h2_r1
    set u₀ : ℕ := oddTwoOrder Q hQ_odd
    have hu₀_pos : 0 < u₀ := oddTwoOrder_pos hQ_pos hQ_odd
    change 0 = f R₁ + f (r 0) * (2 : ℂ)⁻¹ + f (r 1) *
      (if α₀ ≤ l then ((2 : ℂ) ^ l')⁻¹ * (1 - ((2 : ℂ) ^ u₀)⁻¹)⁻¹ else ((2 : ℂ) ^ l')⁻¹)
      at hdecomp
    have hpr2 := hpr 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hq2, hq.ne'⟩)
    rw [sum_okadaNonUnits_pair_mul hq hr hr_range hr0 hr1 hr2 hr3,
      show okadaWeight q (r 0) 2 = 1 by
        rw [okadaWeight_of_notMem_fullValPrimes (fun hm ↦ by
          have := (mem_okadaFullValPrimes.mp hm).2.2.2; omega), hfac0]; norm_num] at hpr2
    change f (r 0) * ((1 : ℚ) : ℂ) + f (r 1) * (okadaWeight q (r 1) 2 : ℂ) = 0 at hpr2
    by_cases hle : α₀ ≤ l
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h)] at hdecomp
      have hl'_ge : α₀ ≤ l' := by
        have hiff := pow_two_congr_iff_of_two_mul_odd (k := l') hq_eq (by omega) hQ_pos hQ_odd
          hR1_cop hr1_ne hsol1
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h)] at hiff; exact (hiff.mp hsol1).1
      rw [show okadaWeight q (r 1) 2 = (α₀ : ℚ) + 1 by
        rw [okadaWeight_of_mem_fullValPrimes (mem_okadaFullValPrimes.mpr
          ⟨Nat.prime_two, hq2, hq.ne', hle⟩), show q.factorization 2 = α₀ from rfl]; norm_num]
        at hpr2
      push_cast at hpr2
      have h2u_ge2 : 2 ≤ 2 ^ u₀ := (pow_one 2).symm ▸ Nat.pow_le_pow_right (by norm_num) hu₀_pos
      rcases hfR1_cases with hfR1_0 | hfR1_2
      · rw [hfR1_0, zero_add] at hdecomp
        have heqN : (α₀ + 1) * 2 ^ (l' - 1) * (2 ^ u₀ - 1) = 2 ^ u₀ :=
          nat_eq_of_geom_relation hl'_pos hu₀_pos ((mul_eq_zero.mp (show f (r 1) * _ = 0 by
            push_cast; linear_combination -hdecomp - hpr2 * (2 : ℂ)⁻¹)).resolve_left hf1_ne)
        have hpow_ge2 : 2 ≤ 2 ^ (l' - 1) :=
          (pow_one 2).symm ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
        have := Nat.mul_le_mul_right (2 ^ u₀ - 1) (show 6 ≤ (α₀ + 1) * 2 ^ (l' - 1) by nlinarith)
        omega
      · rw [hfR1_2] at hdecomp
        have heqN : 1 * 2 ^ (l' - 1) * (2 ^ u₀ - 1) = 2 ^ u₀ :=
          nat_eq_of_geom_relation hl'_pos hu₀_pos ((mul_eq_zero.mp (show f (r 1) * _ = 0 by
            push_cast; linear_combination -hdecomp - hsum4 * (2 : ℂ)⁻¹)).resolve_left hf1_ne)
        rw [one_mul] at heqN
        have hsub1 := pow_two_sub_one_eq_one_of_dvd_pow_two hu₀_pos ⟨2 ^ (l' - 1), by linarith⟩
        have hu₀_1 : u₀ = 1 :=
          Nat.pow_right_injective (by norm_num) (by omega : 2 ^ u₀ = 2 ^ 1)
        have hQ1 : Q = 1 := Nat.eq_one_of_dvd_one (by
          have hmod := (two_pow_modEq_one_iff_oddTwoOrder_dvd hQ_pos hQ_odd 1).mpr
            (by change u₀ ∣ 1; rw [hu₀_1])
          simpa using (Nat.modEq_iff_dvd' (by norm_num : 1 ≤ 2)).mp hmod.symm)
        have hl'_2 : l' = 2 := by
          have := Nat.pow_right_injective (by norm_num)
            (by rw [hsub1, mul_one] at heqN; omega : 2 ^ (l' - 1) = 2 ^ 1); omega
        have hα₀_2 : α₀ = 2 := by omega
        rw [hα₀_2, hQ1] at hq_eq; omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hle)] at hdecomp
      have hl'_eq : l' = l := exp_eq_factorization_of_modEq_pow_two hR1_odd hr1_ne (not_le.mp hle)
        (hsol1.of_dvd (hq_eq ▸ dvd_mul_right (2 ^ α₀) Q))
      rw [show okadaWeight q (r 1) 2 = (l : ℚ) by
        rw [okadaWeight_of_notMem_fullValPrimes (fun hm ↦ by
          have := (mem_okadaFullValPrimes.mp hm).2.2.2; omega)]] at hpr2
      push_cast at hpr2; rw [hl'_eq] at hdecomp
      have hl_eq1 : l = 1 := by
        rcases hfR1_cases with hfR1_0 | hfR1_2
        · rw [hfR1_0, zero_add] at hdecomp
          have hrel : -(l : ℂ) * (2 : ℂ)⁻¹ + ((2 : ℂ) ^ l)⁻¹ = 0 := (mul_eq_zero.mp
            (show f (r 1) * _ = 0 by linear_combination -hdecomp - hpr2 * (2 : ℂ)⁻¹)).resolve_left
            hf1_ne
          rw [show (2 : ℂ) ^ l = 2 * (2 : ℂ) ^ (l - 1) by
            rw [← pow_succ', Nat.sub_add_cancel hl_pos]] at hrel
          have hcl : (l : ℂ) * (2 : ℂ) ^ (l - 1) = 1 := by
            field_simp [pow_ne_zero (l - 1) (by norm_num : (2 : ℂ) ≠ 0)] at hrel
            linear_combination -hrel
          have heqN : l * 2 ^ (l - 1) = 1 := by exact_mod_cast hcl
          exact Nat.eq_one_of_dvd_one ⟨2 ^ (l - 1), heqN.symm⟩
        · rw [hfR1_2] at hdecomp
          have hrel : -(2 : ℂ)⁻¹ + ((2 : ℂ) ^ l)⁻¹ = 0 := (mul_eq_zero.mp
            (show f (r 1) * _ = 0 by linear_combination -hdecomp - hsum4 * (2 : ℂ)⁻¹)).resolve_left
            hf1_ne
          have hpowC : (2 : ℂ) ^ l = (2 : ℂ) ^ 1 := by
            rw [pow_one]; exact inv_injective (by linear_combination hrel)
          exact Nat.pow_right_injective (by norm_num) (by exact_mod_cast hpowC : 2 ^ l = 2 ^ 1)
      exact absurd (hr (eq_of_modEq_Icc (hr_range 0) (hr_range 1)
        (by rw [← hR1_mul, ← hl_eq1, ← hl'_eq]; exact hsol1))) (by decide)
  · push Not at hex1
    rw [tsum_inv_pow_two_zmod_eq_zero_of_forall_not hq2 hR1_cop h2_r1 hp2_1 hex1, mul_zero,
      add_zero] at hdecomp
    rcases hfR1_cases with hfR1_0 | hfR1_2
    · rw [hfR1_0, zero_add] at hdecomp; exact hf0_ne (by linear_combination -2 * hdecomp)
    · rw [hfR1_2] at hdecomp; exact hf1_ne (by linear_combination hsum4 + 2 * hdecomp)

/-- In the two-coprime normal form with `4 ∣ q`, `4 < q`, and `gcd(r 0, r 1, q) = 2`, vanishing of
the smooth partial sums and prime-weight relations is impossible. -/
theorem prop3_2_case_four_dvd_gt_four {q : ℕ} (hq4 : 4 ∣ q) (hq_gt : 4 < q)
    {r : Fin 4 → ℕ} (hr : Function.Injective r) (hr_range : ∀ i, 1 ≤ r i ∧ r i ≤ q)
    {P : Polynomial ℂ} (hP : P.degree + 1 < (4 : WithBot ℕ))
    (hcop : IsCoprime P (∏ i : Fin 4, (C (q : ℂ) * X + C (r i : ℂ))))
    (hr0 : r 0 ∈ okadaNonUnits q) (hr1 : r 1 ∈ okadaNonUnits q)
    (hr2 : r 2 ∈ okadaUnits q) (hr3 : r 3 ∈ okadaUnits q)
    (hgcd : Nat.gcd (Nat.gcd (r 0) (r 1)) q = 2)
    (hp2_0 : ∀ p : ℕ, p.Prime → p ∣ r 0 → p ∣ q → p = 2)
    (hp2_1 : ∀ p : ℕ, p.Prime → p ∣ r 1 → p ∣ q → p = 2)
    (hst : ∀ a ∈ okadaUnits q,
      okadaSmoothPartialSum q
        (tijdemanPeriodicFun q (fun i ↦ (r i : ℤ))
          (lagrangePartialFractionCoeff q (fun i ↦ (r i : ℤ)) P)) a = 0)
    (hpr : ∀ p ∈ q.primeFactors,
      ∑ x ∈ okadaNonUnits q,
        tijdemanPeriodicFun q (fun i ↦ (r i : ℤ))
          (lagrangePartialFractionCoeff q (fun i ↦ (r i : ℤ)) P) x *
          (okadaWeight q x p : ℂ) = 0) :
    False := by
  by_cases h4_r0 : 4 ∣ r 0
  · have h4_r1 : ¬ 4 ∣ r 1 := fun h4_r1 ↦ by
      have h4g : 4 ∣ 2 := hgcd ▸ Nat.dvd_gcd (Nat.dvd_gcd h4_r0 h4_r1) hq4; revert h4g; decide
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    have hfun := twoCoprimeFun_comp_perm q r P σ
    have hσ : σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 2 ∧ σ 3 = 3 := by decide
    have hgcd' : Nat.gcd (Nat.gcd ((r ∘ σ) 0) ((r ∘ σ) 1)) q = 2 := by
      simp only [Function.comp_apply, hσ.1, hσ.2.1]; rw [Nat.gcd_comm (r 1) (r 0)]; exact hgcd
    exact false_of_four_dvd_gt_four_aux hq4 hq_gt (hr.comp σ.injective) (fun i ↦ hr_range (σ i))
      hP (isCoprime_prod_comp_perm σ hcop) (by simp [hσ.1, hr1]) (by simp [hσ.2.1, hr0])
      (by simp [hσ.2.2.1, hr2]) (by simp [hσ.2.2.2, hr3]) hgcd' (by simp [hσ.1, h4_r1])
      (by simp only [Function.comp_apply, hσ.1]; exact hp2_1)
      (by simp only [Function.comp_apply, hσ.2.1]; exact hp2_0)
      (fun a ha ↦ by rw [hfun]; exact hst a ha) (fun p hp ↦ by rw [hfun]; exact hpr p hp)
  · exact false_of_four_dvd_gt_four_aux hq4 hq_gt hr hr_range hP hcop hr0 hr1 hr2 hr3 hgcd
      h4_r0 hp2_0 hp2_1 hst hpr

/-! ### Full Two-Coprime Classification and Linear-Residue Corollary -/

/-- If a reduced degree-4 rational series with algebraic quadratic numerator, irreducible `q`-th
cyclotomic polynomial over `ℚ(α, β, γ)`, and exactly two shifts coprime to `q` vanishes, then it
belongs to one of the two exceptional families (`q = 4` or `q = 6`). -/
theorem prop3_2_of_eq_zero {α β γ : ℂ} (hα : IsAlgebraic ℚ α) (hβ : IsAlgebraic ℚ β)
    (hγ : IsAlgebraic ℚ γ) {q : ℕ} (hq : 0 < q) {s : Fin 4 → ℕ} (hs : Function.Injective s)
    (hs_range : ∀ i, 1 ≤ s i ∧ s i ≤ q)
    (hcop : IsCoprime (deg4NumPoly α β γ) (∏ i : Fin 4, (C (q : ℂ) * X + C (s i : ℂ))))
    (hirr : Irreducible
      (Polynomial.cyclotomic q (IntermediateField.adjoin ℚ ({α, β, γ} : Set ℂ))))
    (hρ : coprimeCount q s = 2) (hzero : deg4Series α β γ q s = 0) :
    IsDeg4Exceptional α β γ q s := by
  obtain ⟨σ, hr0, hr1, hr2, hr3⟩ := exists_perm_fin4_of_coprimeCount_eq_two hq hs_range hρ
  rw [← isDeg4Exceptional_perm α β γ q s σ]
  set r : Fin 4 → ℕ := s ∘ σ
  have hr : Function.Injective r := hs.comp σ.injective
  have hr_range : ∀ i, 1 ≤ r i ∧ r i ≤ q := fun i ↦ hs_range (σ i)
  have hcop_r := isCoprime_prod_comp_perm σ hcop
  have hirr' : Irreducible (Polynomial.cyclotomic q
      (IntermediateField.adjoin ℚ (Set.range (deg4NumPoly α β γ).coeff))) := by
    rwa [adjoin_range_coeff_deg4NumPoly]
  have hzero_r : generalRatSum (deg4NumPoly α β γ) q r = 0 := by
    rw [← deg4Series_eq_generalRatSum, deg4Series_perm, hzero]
  obtain ⟨_, hst, _, hpr⟩ := okada_and_saradhaTijdeman_of_generalRatSum_eq_zero hq (by norm_num)
    hr hr_range (deg4NumPoly_degree_add_one_lt α β γ) (isAlgebraic_deg4NumPoly_coeff hα hβ hγ)
    hcop_r hirr' hzero_r
  set d : ℕ := Nat.gcd (Nat.gcd (r 0) (r 1)) q
  have hd_gt1 : 1 < d := by
    have hnc0 : ¬ (r 0).Coprime q := fun hc ↦ by
      have := (mem_okadaNonUnits.mp hr0).2.2; have : (s (σ 0)).gcd q = 1 := hc.gcd_eq_one; omega
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hnc0
    exact lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hq)
      (prime_dvd_gcd_two_nonUnits hq hr hr_range (deg4NumPoly_degree_add_one_lt α β γ)
        (isAlgebraic_deg4NumPoly_coeff hα hβ hγ) hcop_r hirr' hzero_r hr2 hr3 (Or.inl rfl) hp
        (hpg.trans (Nat.gcd_dvd_left _ _)) (hpg.trans (Nat.gcd_dvd_right _ _))))
  have hd_le2 : d ≤ 2 := by
    by_contra hgt; exact false_of_two_lt_gcd hq (by omega) hr hr_range
      (deg4NumPoly_degree_add_one_lt α β γ) hcop_r hr0 hr1 hr2 hr3 rfl hst hpr
  have hd2 : d = 2 := by omega
  have hp2 : ∀ {i : Fin 4}, i = 0 ∨ i = 1 → ∀ p, p.Prime → p ∣ r i → p ∣ q → p = 2 :=
    fun hi p hp hpri hpq ↦ (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (hd2 ▸ prime_dvd_gcd_two_nonUnits hq hr hr_range (deg4NumPoly_degree_add_one_lt α β γ)
        (isAlgebraic_deg4NumPoly_coeff hα hβ hγ) hcop_r hirr' hzero_r hr2 hr3 hi hp hpri hpq)
  by_cases hq4 : 4 ∣ q
  · rcases eq_or_lt_of_le (Nat.le_of_dvd hq hq4) with rfl | hgt4
    · exact prop3_2_case_q_eq_four hr hr_range hcop_r hr0 hr1 hr2 hr3 hst hpr
    · exact False.elim (prop3_2_case_four_dvd_gt_four hq4 hgt4 hr hr_range
        (deg4NumPoly_degree_add_one_lt α β γ) hcop_r hr0 hr1 hr2 hr3 hd2
        (hp2 (Or.inl rfl)) (hp2 (Or.inr rfl)) hst hpr)
  · exact prop3_2_case_two_exact_dvd hq (hd2 ▸ Nat.gcd_dvd_right _ _) hq4 hr hr_range hcop_r
      hr0 hr1 hr2 hr3 (hd2 ▸ (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
      (hd2 ▸ (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
      (hp2 (Or.inl rfl)) (hp2 (Or.inr rfl)) hst hpr

/-- A reduced degree-4 rational series with algebraic quadratic numerator, irreducible `q`-th
cyclotomic polynomial over `ℚ(α, β, γ)`, and exactly two shifts coprime to `q` is transcendental
over `ℚ` if and only if it is not one of the two exceptional families (`q = 4` or `q = 6`). -/
theorem prop3_2_transcendental_iff {α β γ : ℂ} (hα : IsAlgebraic ℚ α) (hβ : IsAlgebraic ℚ β)
    (hγ : IsAlgebraic ℚ γ) {q : ℕ} (hq : 0 < q) {s : Fin 4 → ℕ} (hs : Function.Injective s)
    (hs_range : ∀ i, 1 ≤ s i ∧ s i ≤ q)
    (hcop : IsCoprime (deg4NumPoly α β γ) (∏ i : Fin 4, (C (q : ℂ) * X + C (s i : ℂ))))
    (hirr : Irreducible
      (Polynomial.cyclotomic q (IntermediateField.adjoin ℚ ({α, β, γ} : Set ℂ))))
    (hρ : coprimeCount q s = 2) :
    Transcendental ℚ (deg4Series α β γ q s) ↔ ¬ IsDeg4Exceptional α β γ q s := by
  refine ⟨fun htr hex ↦ ?_, fun hnex ↦ ?_⟩
  · rw [deg4Series_eq_zero_of_isDeg4Exceptional hex] at htr; exact htr isAlgebraic_zero
  · have hq1 : 1 < q := lt_of_lt_of_le (by norm_num) (four_le_of_inj_Icc hs hs_range)
    rw [deg4Series_eq_periodicHarmonicSum α β γ hq hs hs_range]
    rcases eq_zero_or_transcendental_periodicHarmonicSum hq1
      (tijdemanPeriodicFun_add_period q _ _)
      (sum_tijdemanPeriodicFun_Icc_nat_eq_zero hq hs (deg4NumPoly_degree_add_one_lt α β γ))
      (fun a _ ↦ isAlgebraic_tijdemanPeriodicFun q _
        (isAlgebraic_lagrangePartialFractionCoeff (isAlgebraic_deg4NumPoly_coeff hα hβ hγ)) a)
      with hzero | htr
    · exact absurd (prop3_2_of_eq_zero hα hβ hγ hq hs hs_range hcop hirr hρ
        (by rw [deg4Series_eq_periodicHarmonicSum α β γ hq hs hs_range]; exact hzero)) hnex
    · exact htr

/-- If a mean-zero four-node `periodicHarmonicSum` with nonzero algebraic residues in a field `K`
over which `Φ_q` is irreducible vanishes and has `coprimeCount q r = 2`, then `(q, r, c)` is a
nonzero scalar multiple of either the canonical `q = 4` or `q = 6` residue pattern. -/
theorem linear_two_coprime_exceptional {q : ℕ} (hq : 0 < q) {r : Fin 4 → ℕ}
    (hr : Function.Injective r) (hr_range : ∀ i, 1 ≤ r i ∧ r i ≤ q)
    (hρ : coprimeCount q r = 2) {c : Fin 4 → ℂ} (hc_ne : ∀ i, c i ≠ 0)
    (hc_sum : ∑ i : Fin 4, c i = 0) (hc_alg : ∀ i, IsAlgebraic ℚ (c i))
    {K : IntermediateField ℚ ℂ} (hcK : ∀ i, c i ∈ K)
    (hirr : Irreducible (Polynomial.cyclotomic q K))
    (hzero : periodicHarmonicSum (tijdemanPeriodicFun q (fun j ↦ (r j : ℤ)) c) = 0) :
    (q = 4 ∧ Set.range r = {1, 2, 3, 4} ∧ ∃ d : ℂ, d ≠ 0 ∧ ∀ i : Fin 4,
      c i = d * (if r i = 1 then -1 / 2 else if r i = 2 then 3 / 2 else -1 / 2)) ∨
    (q = 6 ∧ Set.range r = {1, 2, 4, 5} ∧ ∃ d : ℂ, d ≠ 0 ∧ ∀ i : Fin 4,
      c i = d * (if r i = 1 then -1 / 2 else if r i = 2 then 3 / 2 else
        if r i = 4 then -3 / 2 else 1 / 2)) := by
  obtain ⟨α, β, γ, hlag, hcop, hadj, halg_imp, hser⟩ :=
    exists_deg4NumPoly_of_linear_residues hq hr hr_range hc_ne hc_sum
  obtain ⟨hα, hβ, hγ⟩ := halg_imp hc_alg
  have hle : IntermediateField.adjoin ℚ ({α, β, γ} : Set ℂ) ≤ K := by
    rw [hadj]; exact IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact hcK i)
  have hex := prop3_2_of_eq_zero hα hβ hγ hq hr hr_range hcop
    (irreducible_cyclotomic_of_le hle hirr) hρ (hser.trans hzero)
  rcases (isDeg4Exceptional_iff α β γ q r).mp hex with
      ⟨rfl, hrange, d, hd, hpoly⟩ | ⟨rfl, hrange, d, hd, hpoly⟩
  · refine Or.inl ⟨rfl, hrange, d, hd, fun i ↦ ?_⟩
    rw [← hlag i, hpoly, lagrangePartialFractionCoeff_C_mul, lagrangeCoeff_q4_of_range hr hrange i]
  · refine Or.inr ⟨rfl, hrange, d, hd, fun i ↦ ?_⟩
    rw [← hlag i, hpoly, lagrangePartialFractionCoeff_C_mul, lagrangeCoeff_q6_of_range hr hrange i]

end Papers.arxiv_0909_2387
