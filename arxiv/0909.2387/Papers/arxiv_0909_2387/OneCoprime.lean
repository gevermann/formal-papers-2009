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

public import Papers.arxiv_0909_2387.TwoCoprime
public import Papers.arxiv_0909_2387.ShiftReduction

import Mathlib.Algebra.BigOperators.Fin

/-!
# Exclusion of the One-Coprime Case ($\rho = 1$)

Elimination of the case where exactly one of the four denominator shifts is coprime to the
modulus $q$ ($\rho = 1$) for Pingzhi Yuan and Juan Li's paper *On the transcendence of some
infinite sums*, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_0909_2387.prop3_3_coprimeCount_ne_one`: a vanishing reduced degree-4 rational
  series with algebraic quadratic numerator and irreducible `q`-th cyclotomic polynomial over
  `ℚ(α, β, γ)` cannot satisfy `coprimeCount q s = 1`.

## Source correspondence

- `arXiv:0909.2387`, Section 3, Proposition 3.3 (lines 702–782):
  `prop3_3_coprimeCount_ne_one`.
-/

public section

namespace Papers.arxiv_0909_2387

open Polynomial PaperLib.NumberTheory

private lemma exists_perm_fin4_of_coprimeCount_eq_one {q : ℕ} (hq : 0 < q) {s : Fin 4 → ℕ}
    (hs_range : ∀ i, 1 ≤ s i ∧ s i ≤ q) (hρ : coprimeCount q s = 1) :
    ∃ σ : Equiv.Perm (Fin 4),
      s (σ 0) ∈ okadaNonUnits q ∧ s (σ 1) ∈ okadaNonUnits q ∧
        s (σ 2) ∈ okadaNonUnits q ∧ s (σ 3) ∈ okadaUnits q := by
  classical
  let U : Finset (Fin 4) := Finset.univ.filter fun i : Fin 4 ↦ (s i).Coprime q
  let N : Finset (Fin 4) := Finset.univ.filter fun i : Fin 4 ↦ ¬ (s i).Coprime q
  have hU : U.card = 1 := by rw [← coprimeCount_def]; exact hρ
  have hN : N.card = 3 := by
    have hadd := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 4))) (fun i : Fin 4 ↦ (s i).Coprime q)
    change U.card + N.card = Fintype.card (Fin 4) at hadd
    rw [hU, Fintype.card_fin] at hadd; omega
  obtain ⟨i₀, i₁, i₂, _, _, _, hN_eq⟩ := Finset.card_eq_three.mp hN
  obtain ⟨i₃, hU_eq⟩ := Finset.card_eq_one.mp hU
  have hi₀_mem : i₀ ∈ N := by rw [hN_eq]; exact Finset.mem_insert_self i₀ {i₁, i₂}
  have hi₁_mem : i₁ ∈ N := by
    rw [hN_eq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self i₁ {i₂})
  have hi₂_mem : i₂ ∈ N := by
    rw [hN_eq]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self i₂))
  have hi₃_mem : i₃ ∈ U := by rw [hU_eq]; exact Finset.mem_singleton_self i₃
  have hi₀ : ¬ (s i₀).Coprime q := (Finset.mem_filter.mp hi₀_mem).2
  have hi₁ : ¬ (s i₁).Coprime q := (Finset.mem_filter.mp hi₁_mem).2
  have hi₂ : ¬ (s i₂).Coprime q := (Finset.mem_filter.mp hi₂_mem).2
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
    hnon (hs_range i₂).1 (hs_range i₂).2 hi₂,
    mem_okadaUnits.mpr ⟨(hs_range i₃).1, (hs_range i₃).2, hi₃⟩⟩

private lemma exists_perm_fin4_pair_to_zero_one {i j : Fin 3} (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin 4),
      σ 0 = i.castSucc ∧ σ 1 = j.castSucc ∧ σ 3 = 3 ∧ ∃ k : Fin 3, σ 2 = k.castSucc := by
  let k : Fin 3 := ⟨3 - i.1 - j.1, by omega⟩
  let τ : Fin 4 → Fin 4 := ![i.castSucc, j.castSucc, k.castSucc, 3]
  have hτ_inj : Function.Injective τ := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> dsimp [τ] at hab
    all_goals first
      | rfl
      | exact absurd (congrArg Fin.val hab) (by dsimp [k]; omega)
  let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective τ
    ((Fintype.bijective_iff_injective_and_card τ).mpr ⟨hτ_inj, rfl⟩)
  exact ⟨σ, rfl, rfl, rfl, k, rfl⟩

private lemma isCoprime_prod_comp_perm_one {q m : ℕ} {P : Polynomial ℂ} {r : Fin m → ℕ}
    (σ : Equiv.Perm (Fin m))
    (hcop : IsCoprime P (∏ i : Fin m, (C (q : ℂ) * X + C (r i : ℂ)))) :
    IsCoprime P (∏ i : Fin m, (C (q : ℂ) * X + C ((r ∘ σ) i : ℂ))) := by
  simp only [Function.comp_apply]
  rwa [Equiv.prod_comp σ fun i : Fin m ↦ C (q : ℂ) * X + C (r i : ℂ)]

private lemma two_mul_le_of_distinct_dvd {q d a b : ℕ} (ha1 : 1 ≤ a) (haq : a ≤ q)
    (hb1 : 1 ≤ b) (hbq : b ≤ q) (hab : a ≠ b) (hda : d ∣ a) (hdb : d ∣ b) : 2 * d ≤ q := by
  obtain ⟨m, rfl⟩ := hda
  obtain ⟨n, rfl⟩ := hdb
  have hm : 1 ≤ m := by
    by_contra hm0; have : m = 0 := by omega
    subst this; simp at ha1
  have hn : 1 ≤ n := by
    by_contra hn0; have : n = 0 := by omega
    subst this; simp at hb1
  have hmn : m ≠ n := fun h ↦ hab (congrArg (d * ·) h)
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have h2 : 2 ≤ n := by omega
    calc 2 * d = d * 2 := mul_comm 2 d
      _ ≤ d * n := Nat.mul_le_mul_left d h2
      _ ≤ q := hbq
  · have h2 : 2 ≤ m := by omega
    calc 2 * d = d * 2 := mul_comm 2 d
      _ ≤ d * m := Nat.mul_le_mul_left d h2
      _ ≤ q := haq

private lemma factorization_six_three : (6 : ℕ).factorization 3 = 1 := by
  have hge1 : 1 ≤ (6 : ℕ).factorization 3 :=
    (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_three (by norm_num)).mp (by decide)
  have hlt2 : ¬ 2 ≤ (6 : ℕ).factorization 3 := fun hle ↦ by
    have h9 : 3 ^ 2 ∣ 6 :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by norm_num)).mpr hle
    revert h9; decide
  omega

private lemma false_of_one_coprime_pair_totient_gt_one {q : ℕ} (hq : 0 < q) {r : Fin 4 → ℕ}
    (hr : Function.Injective r) (hr_range : ∀ i, 1 ≤ r i ∧ r i ≤ q) {P : Polynomial ℂ}
    (hP : P.degree + 1 < (4 : WithBot ℕ)) (halg : ∀ k, IsAlgebraic ℚ (P.coeff k))
    (hcop : IsCoprime P (∏ i : Fin 4, (C (q : ℂ) * X + C (r i : ℂ))))
    (hirr : Irreducible
      (Polynomial.cyclotomic q (IntermediateField.adjoin ℚ (Set.range P.coeff))))
    (hzero : generalRatSum P q r = 0)
    (hr0 : r 0 ∈ okadaNonUnits q) (hr1 : r 1 ∈ okadaNonUnits q)
    (hr2 : r 2 ∈ okadaNonUnits q) (hr3 : r 3 ∈ okadaUnits q)
    (htot : 1 < (Nat.gcd (Nat.gcd (r 0) (r 1)) q).totient) : False := by
  set d : ℕ := Nat.gcd (Nat.gcd (r 0) (r 1)) q
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ hq
  have hd2 : 2 < d := by
    by_contra hle
    have hd_cases : d = 1 ∨ d = 2 := by omega
    rcases hd_cases with h1 | h2
    · rw [h1, Nat.totient_one] at htot; omega
    · rw [h2, Nat.totient_two] at htot; omega
  have hdq : d ∣ q := Nat.gcd_dvd_right _ _
  have hd0 : d ∣ r 0 := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have hd1 : d ∣ r 1 := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have h2dq : 2 * d ≤ q := two_mul_le_of_distinct_dvd (hr_range 0).1 (hr_range 0).2
    (hr_range 1).1 (hr_range 1).2 (hr.ne (by decide)) hd0 hd1
  obtain ⟨hq1, _, _, hpr⟩ := okada_and_saradhaTijdeman_of_generalRatSum_eq_zero hq (by norm_num)
    hr hr_range hP halg hcop hirr hzero
  let A : Fin 4 → ℂ := lagrangePartialFractionCoeff q (fun i ↦ (r i : ℤ)) P
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range P.coeff)
  have hA_ne : ∀ i : Fin 4, A i ≠ 0 := fun i ↦ by
    rw [← tijdemanPeriodicFun_nat_apply_eq hq hr hr_range A i]
    exact tijdemanPeriodicFun_nat_apply_ne_zero_of_isCoprime hq hr hr_range hcop i
  have hA_sum : ∑ i : Fin 4, A i = 0 :=
    sum_lagrangePartialFractionCoeff_eq_zero hq (fun _ _ hab ↦ hr (Int.ofNat.inj hab)) hP
  have hA_alg : ∀ i : Fin 4, IsAlgebraic ℚ (A i) := isAlgebraic_lagrangePartialFractionCoeff halg
  have hA_K : ∀ i : Fin 4, A i ∈ K := lagrangePartialFractionCoeff_mem_adjoin_coeff q _ P
  have hS : periodicHarmonicSum (tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) A) = 0 := by
    rw [← generalRatSum_eq_periodicHarmonicSum hq hr hr_range hP]; exact hzero
  obtain ⟨k, hk_u, hk1, hk_mod⟩ := exists_unit_modEq_div_ne_one hq hdq htot
  have hk_cop : k.Coprime q := (mem_okadaUnits.mp hk_u).2.2
  have hfix0 : mulInvShift q k (r 0) = r 0 :=
    mulInvShift_eq_self_of_dvd hq hdq hd0 (Finset.mem_Icc.mpr (hr_range 0)) hk_cop hk_mod
  have hfix1 : mulInvShift q k (r 1) = r 1 :=
    mulInvShift_eq_self_of_dvd hq hdq hd1 (Finset.mem_Icc.mpr (hr_range 1)) hk_cop hk_mod
  have hmov3 : mulInvShift q k (r 3) ≠ r 3 :=
    mulInvShift_ne_self_of_coprime hq hdq
      (Nat.Coprime.coprime_dvd_right hdq (mem_okadaUnits.mp hr3).2.2) hk_u hk1 hk_mod
  by_cases hfix2 : mulInvShift q k (r 2) = r 2
  · exact false_of_three_fixed_one_moved hq1 hk_cop (fun i ↦ Finset.mem_Icc.mpr (hr_range i))
      hA_sum (hA_ne 3) hA_alg hA_K hirr hS hfix0 hfix1 hfix2 hmov3
  · have hdiff := periodicHarmonicSum_two_fixed_two_moved_shift_eq_zero hq1 hk_cop hA_sum
      hA_alg hA_K hirr hS hfix0 hfix1
    let r' : Fin 4 → ℕ := ![mulInvShift q k (r 2), r 2, mulInvShift q k (r 3), r 3]
    let c' : Fin 4 → ℂ := ![A 2, -A 2, A 3, -A 3]
    have hr'_range : ∀ i : Fin 4, 1 ≤ r' i ∧ r' i ≤ q := fun i ↦ by
      fin_cases i
      · exact Finset.mem_Icc.mp (mulInvShift_mem_Icc hq)
      · exact hr_range 2
      · exact Finset.mem_Icc.mp (mulInvShift_mem_Icc hq)
      · exact hr_range 3
    have hr2'_non : mulInvShift q k (r 2) ∈ okadaNonUnits q := mem_okadaNonUnits.mpr
      ⟨(hr'_range 0).1, (hr'_range 0).2, by
        rw [mulInvShift_gcd_eq hq hk_cop]
        exact (mem_okadaNonUnits.mp hr2).2.2⟩
    have hr3'_u : mulInvShift q k (r 3) ∈ okadaUnits q := mem_okadaUnits.mpr
      ⟨(hr'_range 2).1, (hr'_range 2).2, by
        rw [Nat.Coprime, mulInvShift_gcd_eq hq hk_cop]
        exact (mem_okadaUnits.mp hr3).2.2.gcd_eq_one⟩
    have hr'_inj : Function.Injective r' := fun i j hij ↦ by
      have hne_nu : ∀ {x y : ℕ}, x ∈ okadaNonUnits q → y ∈ okadaUnits q → x ≠ y :=
        fun hx hy hxy ↦ Finset.disjoint_left.mp (disjoint_okadaUnits_okadaNonUnits q) hy (hxy ▸ hx)
      fin_cases i <;> fin_cases j <;> dsimp [r'] at hij
      · rfl
      · exact absurd hij hfix2
      · exact absurd hij (hne_nu hr2'_non hr3'_u)
      · exact absurd hij (hne_nu hr2'_non hr3)
      · exact absurd hij.symm hfix2
      · rfl
      · exact absurd hij (hne_nu hr2 hr3'_u)
      · exact absurd hij (hne_nu hr2 hr3)
      · exact absurd hij.symm (hne_nu hr2'_non hr3'_u)
      · exact absurd hij.symm (hne_nu hr2 hr3'_u)
      · rfl
      · exact absurd hij hmov3
      · exact absurd hij.symm (hne_nu hr2'_non hr3)
      · exact absurd hij.symm (hne_nu hr2 hr3)
      · exact absurd hij.symm hmov3
      · rfl
    have hρ' : coprimeCount q r' = 2 := by
      have hfilt : (Finset.univ.filter fun i : Fin 4 ↦ (r' i).Coprime q) = {2, 3} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        fin_cases i <;> dsimp [r']
        · have hnc : ¬ (mulInvShift q k (r 2)).Coprime q := fun hc ↦ by
            have := (mem_okadaNonUnits.mp hr2'_non).2.2; rw [hc.gcd_eq_one] at this; omega
          simp [hnc]
        · have hnc : ¬ (r 2).Coprime q := fun hc ↦ by
            have := (mem_okadaNonUnits.mp hr2).2.2; rw [hc.gcd_eq_one] at this; omega
          simp [hnc]
        · simpa using (mem_okadaUnits.mp hr3'_u).2.2
        · simpa using (mem_okadaUnits.mp hr3).2.2
      rw [coprimeCount_def, hfilt]; decide
    have hc'_ne : ∀ i : Fin 4, c' i ≠ 0 := fun i ↦ by
      fin_cases i
      · exact hA_ne 2
      · exact neg_ne_zero.mpr (hA_ne 2)
      · exact hA_ne 3
      · exact neg_ne_zero.mpr (hA_ne 3)
    have hc'_sum : ∑ i : Fin 4, c' i = 0 := by
      simp only [Fin.sum_univ_four, c', Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; ring
    have hc'_alg : ∀ i : Fin 4, IsAlgebraic ℚ (c' i) := fun i ↦ by
      fin_cases i
      · exact hA_alg 2
      · exact (hA_alg 2).neg
      · exact hA_alg 3
      · exact (hA_alg 3).neg
    have hc'_K : ∀ i : Fin 4, c' i ∈ K := fun i ↦ by
      fin_cases i
      · exact hA_K 2
      · exact K.neg_mem (hA_K 2)
      · exact hA_K 3
      · exact K.neg_mem (hA_K 3)
    have hcast : (fun j : Fin 4 ↦ (r' j : ℤ)) =
        ![(mulInvShift q k (r 2) : ℤ), (r 2 : ℤ), (mulInvShift q k (r 3) : ℤ), (r 3 : ℤ)] := by
      ext j; fin_cases j <;> rfl
    rcases linear_two_coprime_exceptional hq hr'_inj hr'_range hρ' hc'_ne hc'_sum hc'_alg hc'_K
        hirr (by rwa [hcast]) with ⟨hq4, _, _, _, _⟩ | ⟨hq6, hrange', c₀, hc₀, hc'_eq⟩
    · omega
    · subst hq6
      have hd3 : d = 3 := by omega
      have h3_0 : 3 ∣ r 0 := by rwa [hd3] at hd0
      have h3_1 : 3 ∣ r 1 := by rwa [hd3] at hd1
      have hr2_mem : r 2 = 2 ∨ r 2 = 4 := by
        have hmem : r 2 ∈ ({1, 2, 4, 5} : Set ℕ) := hrange' ▸ ⟨1, rfl⟩
        have hgt : 1 < (r 2).gcd 6 := (mem_okadaNonUnits.mp hr2).2.2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        rcases hmem with h | h | h | h <;> rw [h] at hgt
        · exfalso; revert hgt; decide
        · exact Or.inl h
        · exact Or.inr h
        · exfalso; revert hgt; decide
      have hr3_mem : r 3 = 1 ∨ r 3 = 5 := by
        have hmem : r 3 ∈ ({1, 2, 4, 5} : Set ℕ) := hrange' ▸ ⟨3, rfl⟩
        have hcop3 : (r 3).Coprime 6 := (mem_okadaUnits.mp hr3).2.2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        rcases hmem with h | h | h | h <;> rw [h] at hcop3
        · exact Or.inl h
        · exfalso; revert hcop3; decide
        · exfalso; revert hcop3; decide
        · exact Or.inr h
      have h3_mem : 3 ∈ (6 : ℕ).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.prime_three, by decide, by norm_num⟩
      have hpr3 := hpr 3 h3_mem
      have hsub : ({r 0, r 1} : Finset ℕ) ⊆ okadaNonUnits 6 := fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact hr0
        · rw [Finset.mem_singleton.mp hx1]; exact hr1
      have hvan : ∀ x ∈ okadaNonUnits 6, x ∉ ({r 0, r 1} : Finset ℕ) →
          tijdemanPeriodicFun 6 (fun i ↦ (r i : ℤ)) A x * (okadaWeight 6 x 3 : ℂ) = 0 :=
        fun x hx hnot ↦ by
          by_cases hx2 : x = r 2
          · subst hx2
            have hn3 : ¬ 3 ∣ r 2 := by rcases hr2_mem with h | h <;> rw [h] <;> decide
            have hw0 : okadaWeight 6 (r 2) 3 = 0 := le_antisymm
              (le_of_not_gt fun hpos ↦ hn3 ((okadaWeight_pos_iff (hr_range 2).1 h3_mem).mp hpos))
              (okadaWeight_nonneg 6 (r 2) 3)
            rw [hw0, Rat.cast_zero, mul_zero]
          · rcases mem_okadaNonUnits.mp hx with ⟨hx1, hx6, _⟩
            have hnone : ∀ i : Fin 4, r i ≠ x := fun i hi ↦ by
              subst hi; fin_cases i
              · exact hnot (by simp)
              · exact hnot (by simp)
              · exact hx2 rfl
              · exact Finset.disjoint_left.mp (disjoint_okadaUnits_okadaNonUnits 6) hr3 hx
            rw [tijdemanPeriodicFun_nat_eq_zero_of_forall_ne (by norm_num) hr_range A hx1 hx6 hnone,
              zero_mul]
      have hfull : ∀ {x : ℕ}, 1 ≤ x → 3 ∣ x → 3 ∈ okadaFullValPrimes 6 x := fun {x} hx1 h3x ↦
        mem_okadaFullValPrimes.mpr ⟨Nat.prime_three, by decide, by norm_num,
          factorization_six_three ▸
            (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_three (by omega)).mp h3x⟩
      have hw0 := okadaWeight_of_mem_fullValPrimes (hfull (hr_range 0).1 h3_0)
      have hw1 := okadaWeight_of_mem_fullValPrimes (hfull (hr_range 1).1 h3_1)
      have hw_ne : (okadaWeight 6 (r 0) 3 : ℂ) ≠ 0 := by
        exact_mod_cast ((okadaWeight_pos_iff (hr_range 0).1 h3_mem).mpr h3_0).ne'
      rw [← Finset.sum_subset hsub hvan, Finset.sum_pair (hr.ne (by decide)),
        tijdemanPeriodicFun_nat_apply_eq (by norm_num) hr hr_range A 0,
        tijdemanPeriodicFun_nat_apply_eq (by norm_num) hr hr_range A 1,
        hw1.trans hw0.symm, ← add_mul] at hpr3
      have hA01 : A 0 + A 1 = 0 := (mul_eq_zero.mp hpr3).resolve_right hw_ne
      rw [Fin.sum_univ_four] at hA_sum
      have hA23 : A 2 + A 3 = 0 := by linear_combination hA_sum - hA01
      have hc1 : -A 2 = c₀ * (if r 2 = 1 then -1 / 2 else if r 2 = 2 then 3 / 2 else
          if r 2 = 4 then -3 / 2 else 1 / 2) := hc'_eq 1
      have hc3 : -A 3 = c₀ * (if r 3 = 1 then -1 / 2 else if r 3 = 2 then 3 / 2 else
          if r 3 = 4 then -3 / 2 else 1 / 2) := hc'_eq 3
      rcases hr2_mem with h2 | h2 <;> rcases hr3_mem with h3 | h3
      · simp only [h2, h3] at hc1 hc3; norm_num at hc1 hc3
        exact hc₀ (by linear_combination -(hc1 - hc3 + hA23))
      · simp only [h2, h3] at hc1 hc3; norm_num at hc1 hc3
        exact hc₀ (by linear_combination -(hc1 + hc3 + hA23) / 2)
      · simp only [h2, h3] at hc1 hc3; norm_num at hc1 hc3
        exact hc₀ (by linear_combination -(hc1 + hc3 - hA23) / 2)
      · simp only [h2, h3] at hc1 hc3; norm_num at hc1 hc3
        exact hc₀ (by linear_combination -(hc1 - hc3 - hA23))

/-- If a reduced degree-4 rational series with algebraic quadratic numerator and irreducible `q`-th
cyclotomic polynomial over `ℚ(α, β, γ)` vanishes, then it cannot have exactly one denominator
shift coprime to `q`. -/
theorem prop3_3_coprimeCount_ne_one {α β γ : ℂ} (hα : IsAlgebraic ℚ α) (hβ : IsAlgebraic ℚ β)
    (hγ : IsAlgebraic ℚ γ) {q : ℕ} (hq : 0 < q) {s : Fin 4 → ℕ} (hs : Function.Injective s)
    (hs_range : ∀ i, 1 ≤ s i ∧ s i ≤ q)
    (hcop : IsCoprime (deg4NumPoly α β γ) (∏ i : Fin 4, (C (q : ℂ) * X + C (s i : ℂ))))
    (hirr : Irreducible
      (Polynomial.cyclotomic q (IntermediateField.adjoin ℚ ({α, β, γ} : Set ℂ))))
    (hzero : deg4Series α β γ q s = 0) :
    coprimeCount q s ≠ 1 := by
  intro hρ
  obtain ⟨σ, hr0, hr1, hr2, hr3⟩ := exists_perm_fin4_of_coprimeCount_eq_one hq hs_range hρ
  set r : Fin 4 → ℕ := s ∘ σ
  have hr : Function.Injective r := hs.comp σ.injective
  have hr_range : ∀ i, 1 ≤ r i ∧ r i ≤ q := fun i ↦ hs_range (σ i)
  have hcop_r := isCoprime_prod_comp_perm_one σ hcop
  have hirr' : Irreducible (Polynomial.cyclotomic q
      (IntermediateField.adjoin ℚ (Set.range (deg4NumPoly α β γ).coeff))) := by
    rwa [adjoin_range_coeff_deg4NumPoly]
  have hzero_r : generalRatSum (deg4NumPoly α β γ) q r = 0 := by
    rw [← deg4Series_eq_generalRatSum, deg4Series_perm, hzero]
  by_cases hpair :
      ∃ i j : Fin 3, i ≠ j ∧ 1 < (Nat.gcd (Nat.gcd (r i.castSucc) (r j.castSucc)) q).totient
  · obtain ⟨i, j, hij, htot⟩ := hpair
    obtain ⟨τ, hτ0, hτ1, hτ3, k, hτ2⟩ := exists_perm_fin4_pair_to_zero_one hij
    have hnon_fin3 : ∀ t : Fin 3, r t.castSucc ∈ okadaNonUnits q := fun t ↦ by
      fin_cases t
      · exact hr0
      · exact hr1
      · exact hr2
    exact false_of_one_coprime_pair_totient_gt_one hq (hr.comp τ.injective)
      (fun l ↦ hr_range (τ l)) (deg4NumPoly_degree_add_one_lt α β γ)
      (isAlgebraic_deg4NumPoly_coeff hα hβ hγ) (isCoprime_prod_comp_perm_one τ hcop_r) hirr'
      (by rw [generalRatSum_perm]; exact hzero_r)
      (by simp only [Function.comp_apply, hτ0]; exact hnon_fin3 i)
      (by simp only [Function.comp_apply, hτ1]; exact hnon_fin3 j)
      (by simp only [Function.comp_apply, hτ2]; exact hnon_fin3 k)
      (by simp only [Function.comp_apply, hτ3]; exact hr3)
      (by simp only [Function.comp_apply, hτ0, hτ1]; exact htot)
  · push Not at hpair
    have heven : ∀ i : Fin 3, 2 ∣ r i.castSucc ∧ 2 ∣ q := fun i ↦ by
      have hri_non : r i.castSucc ∈ okadaNonUnits q := by
        fin_cases i
        · exact hr0
        · exact hr1
        · exact hr2
      have hnc : ¬ (r i.castSucc).Coprime q := fun hc ↦ by
        have := (mem_okadaNonUnits.mp hri_non).2.2; rw [hc.gcd_eq_one] at this; omega
      obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hnc
      have hpri : p ∣ r i.castSucc := hpg.trans (Nat.gcd_dvd_left _ _)
      have hpq : p ∣ q := hpg.trans (Nat.gcd_dvd_right _ _)
      obtain ⟨j, hji, hprj⟩ := exists_dvd_ne_of_generalRatSum_eq_zero hq hr hr_range
        (deg4NumPoly_degree_add_one_lt α β γ) (isAlgebraic_deg4NumPoly_coeff hα hβ hγ) hcop_r
        hirr' hzero_r i.castSucc hp hpri hpq
      have hj_ne3 : j ≠ 3 := fun hj3 ↦ by
        subst hj3
        exact hp.not_dvd_one ((mem_okadaUnits.mp hr3).2.2.gcd_eq_one ▸ Nat.dvd_gcd hprj hpq)
      let j' : Fin 3 := ⟨j.1, by omega⟩
      have hj'_cast : j'.castSucc = j := Fin.ext rfl
      have hij' : i ≠ j' := fun h ↦ hji (by rw [← hj'_cast, h])
      set d : ℕ := Nat.gcd (Nat.gcd (r i.castSucc) (r j'.castSucc)) q
      have hpd : p ∣ d := Nat.dvd_gcd (Nat.dvd_gcd hpri (hj'_cast ▸ hprj)) hpq
      have hdtot_pos : 0 < d.totient := Nat.totient_pos.mpr (Nat.gcd_pos_of_pos_right _ hq)
      have hdtot1 : d.totient = 1 := le_antisymm (hpair i j' hij') hdtot_pos
      have hd2 : d = 2 := by
        rcases Nat.totient_eq_one_iff.mp hdtot1 with h1 | h2
        · exact absurd (h1 ▸ hpd) hp.not_dvd_one
        · exact h2
      have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hd2 ▸ hpd)
      exact ⟨hp2 ▸ hpri, hp2 ▸ hpq⟩
    have h2_0 : 2 ∣ r 0 := (heven 0).1
    have h2_1 : 2 ∣ r 1 := (heven 1).1
    have h2_2 : 2 ∣ r 2 := (heven 2).1
    have hq2 : 2 ∣ q := (heven 0).2
    have hn2_3 : ¬ 2 ∣ r 3 := fun h2_3 ↦
      Nat.prime_two.not_dvd_one ((mem_okadaUnits.mp hr3).2.2.gcd_eq_one ▸ Nat.dvd_gcd h2_3 hq2)
    obtain ⟨hq1, _, _, hpr⟩ := okada_and_saradhaTijdeman_of_generalRatSum_eq_zero hq (by norm_num)
      hr hr_range (deg4NumPoly_degree_add_one_lt α β γ) (isAlgebraic_deg4NumPoly_coeff hα hβ hγ)
      hcop_r hirr' hzero_r
    let A : Fin 4 → ℂ := lagrangePartialFractionCoeff q (fun i ↦ (r i : ℤ)) (deg4NumPoly α β γ)
    have hA_ne3 : A 3 ≠ 0 := by
      rw [← tijdemanPeriodicFun_nat_apply_eq hq hr hr_range A 3]
      exact tijdemanPeriodicFun_nat_apply_ne_zero_of_isCoprime hq hr hr_range hcop_r 3
    have hA_sum : ∑ i : Fin 4, A i = 0 :=
      sum_lagrangePartialFractionCoeff_eq_zero hq (fun _ _ hab ↦ hr (Int.ofNat.inj hab))
        (deg4NumPoly_degree_add_one_lt α β γ)
    by_cases hq4 : 4 ∣ q
    · obtain ⟨hk_u, hk1, hk_mod⟩ := half_unit_mem_okadaUnits hq hq4
      have hk_cop : (1 + q / 2).Coprime q := (mem_okadaUnits.mp hk_u).2.2
      have hS : periodicHarmonicSum (tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) A) = 0 := by
        rw [← generalRatSum_eq_periodicHarmonicSum hq hr hr_range
          (deg4NumPoly_degree_add_one_lt α β γ)]
        exact hzero_r
      exact false_of_three_fixed_one_moved hq1 hk_cop (fun i ↦ Finset.mem_Icc.mpr (hr_range i))
        hA_sum hA_ne3
        (isAlgebraic_lagrangePartialFractionCoeff (isAlgebraic_deg4NumPoly_coeff hα hβ hγ))
        (lagrangePartialFractionCoeff_mem_adjoin_coeff q _ (deg4NumPoly α β γ)) hirr' hS
        (mulInvShift_eq_self_of_dvd hq hq2 h2_0 (Finset.mem_Icc.mpr (hr_range 0)) hk_cop hk_mod)
        (mulInvShift_eq_self_of_dvd hq hq2 h2_1 (Finset.mem_Icc.mpr (hr_range 1)) hk_cop hk_mod)
        (mulInvShift_eq_self_of_dvd hq hq2 h2_2 (Finset.mem_Icc.mpr (hr_range 2)) hk_cop hk_mod)
        (mulInvShift_ne_self_of_coprime hq hq2
          (Nat.Coprime.coprime_dvd_right hq2 (mem_okadaUnits.mp hr3).2.2) hk_u hk1 hk_mod)
    · exact false_of_two_exact_dvd_three_even hq hq2 hq4 hr hr_range h2_0 h2_1 h2_2 hn2_3
        hA_sum hA_ne3 (hpr 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hq2, hq.ne'⟩))

end Papers.arxiv_0909_2387
