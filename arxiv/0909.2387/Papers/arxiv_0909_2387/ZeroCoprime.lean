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
# Elimination of the Zero-Coprime Case ($\rho = 0$)

Elimination of the zero-coprime regime ($\rho = 0$) for reduced vanishing degree-4 rational
series with algebraic quadratic numerator, $\gcd(s_0, s_1, s_2, s_3, q) = 1$, and irreducible
$q$-th cyclotomic polynomial over $\mathbb{Q}(\alpha, \beta, \gamma)$, proved under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_0909_2387.prop3_4_coprimeCount_ne_zero`: a reduced vanishing degree-4 rational
  series with algebraic quadratic numerator, `(Finset.univ.gcd s).Coprime q`, and irreducible
  `q`-th cyclotomic polynomial over `ℚ(α, β, γ)` cannot satisfy `coprimeCount q s = 0`.

## Source correspondence

- `arXiv:0909.2387`, Section 3, Proposition 3.4 (lines 785–973):
  `prop3_4_coprimeCount_ne_zero` (Case 1, three shifts sharing a common factor with `q`, lines
  803–840; Case 2, pairwise triple-coprimality with `g₃₄ = 1` in Subcase 2(i), lines 870–905,
  and `g₃₄ > 1` in Subcase 2(ii), lines 908–972).
-/

public section

namespace Papers.arxiv_0909_2387

open Polynomial PaperLib.NumberTheory

/-! ### Private Helpers: Permutations, Scaling, and GCD Reductions -/

private lemma isCoprime_prod_comp_perm {q m : ℕ} {P : Polynomial ℂ} {r : Fin m → ℕ}
    (σ : Equiv.Perm (Fin m))
    (hcop : IsCoprime P (∏ i : Fin m, (C (q : ℂ) * X + C (r i : ℂ)))) :
    IsCoprime P (∏ i : Fin m, (C (q : ℂ) * X + C ((r ∘ σ) i : ℂ))) := by
  simp only [Function.comp_apply]
  rwa [Equiv.prod_comp σ fun i : Fin m ↦ C (q : ℂ) * X + C (r i : ℂ)]

private lemma gcd_finset_coprime_perm {m : ℕ} (r : Fin m → ℕ) (q : ℕ)
    (σ : Equiv.Perm (Fin m)) (hgcd : (Finset.univ.gcd r).Coprime q) :
    (Finset.univ.gcd (r ∘ σ)).Coprime q := by
  rw [gcd_finset_coprime_iff] at hgcd ⊢
  intro p hp hpq; obtain ⟨j, hj⟩ := hgcd p hp hpq; exact ⟨σ.symm j, by simpa using hj⟩

private lemma exists_perm_fin4_pair {i j : Fin 4} (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = i ∧ σ 1 = j := by
  let σ₁ : Equiv.Perm (Fin 4) := Equiv.swap 0 i
  let j' : Fin 4 := σ₁.symm j
  have hj'0 : j' ≠ 0 := fun h ↦ hij <| by simpa [j', σ₁] using (congrArg σ₁ h).symm
  let σ₂ : Equiv.Perm (Fin 4) := Equiv.swap 1 j'
  refine ⟨σ₂.trans σ₁, ?_, ?_⟩
  · change σ₁ (σ₂ 0) = i; rw [Equiv.swap_apply_of_ne_of_ne (by decide) hj'0.symm]; simp [σ₁]
  · change σ₁ (σ₂ 1) = j; simp [σ₂, j']

private lemma exists_fourth_fin4 (a b c : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ e : Fin 4, ∀ j : Fin 4, j ≠ e → j = a ∨ j = b ∨ j = c := by
  revert a b c hab hac hbc; decide

private lemma not_dvd_of_no_triple_prime {q : ℕ} {r : Fin 4 → ℕ}
    (hno : ∀ e : Fin 4, ∀ p : ℕ, p.Prime → p ∣ q → ∃ j : Fin 4, j ≠ e ∧ ¬ p ∣ r j)
    {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {p : ℕ} (hp : p.Prime) (hpq : p ∣ q) (hpa : p ∣ r a) (hpb : p ∣ r b) : ¬ p ∣ r c := by
  intro hpc
  obtain ⟨e, he⟩ := exists_fourth_fin4 a b c hab hac hbc
  obtain ⟨j, hje, hnj⟩ := hno e p hp hpq
  rcases he j hje with rfl | rfl | rfl <;> exact hnj ‹_›

private lemma coprime_of_no_triple_prime {q d : ℕ} {r : Fin 4 → ℕ}
    (hno : ∀ e : Fin 4, ∀ p : ℕ, p.Prime → p ∣ q → ∃ j : Fin 4, j ≠ e ∧ ¬ p ∣ r j)
    {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hda : d ∣ r a) (hdb : d ∣ r b) (hdq : d ∣ q) : (r c).Coprime d := by
  by_contra hnc; obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hnc
  have hpd : p ∣ d := hpg.trans (Nat.gcd_dvd_right _ _)
  exact not_dvd_of_no_triple_prime hno hab hac hbc hp (hpd.trans hdq)
    (hpd.trans hda) (hpd.trans hdb) (hpg.trans (Nat.gcd_dvd_left _ _))

private lemma totient_gt_one_of_two_lt {d : ℕ} (hd : 2 < d) : 1 < d.totient := by
  have hpos : 0 < d.totient := Nat.totient_pos.mpr (by omega)
  have hne1 : d.totient ≠ 1 := fun h1 ↦ by
    rcases Nat.totient_eq_one_iff.mp h1 with rfl | rfl <;> omega
  omega

private lemma mem_bot_ratCast (x : ℚ) : (x : ℂ) ∈ (⊥ : IntermediateField ℚ ℂ) := by
  simpa only [eq_ratCast] using (⊥ : IntermediateField ℚ ℂ).algebraMap_mem x

private lemma isAlgebraic_ratCast (x : ℚ) : IsAlgebraic ℚ (x : ℂ) := isAlgebraic_algebraMap x

private lemma weighted_vec_props {w : ℚ} (hw : 0 < w) :
    (∀ i : Fin 4, (![-(w : ℂ), (w : ℂ), 1, -1] : Fin 4 → ℂ) i ≠ 0) ∧
    (∑ i : Fin 4, (![-(w : ℂ), (w : ℂ), 1, -1] : Fin 4 → ℂ) i = 0) ∧
    (∀ i : Fin 4, IsAlgebraic ℚ ((![-(w : ℂ), (w : ℂ), 1, -1] : Fin 4 → ℂ) i)) ∧
    (∀ i : Fin 4, (![-(w : ℂ), (w : ℂ), 1, -1] : Fin 4 → ℂ) i ∈
      (⊥ : IntermediateField ℚ ℂ)) := by
  have hw_c : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  refine ⟨fun i ↦ by fin_cases i <;> simp [hw_c], by simp [Fin.sum_univ_four], fun i ↦ ?_,
    fun i ↦ ?_⟩
  · fin_cases i
    · exact (isAlgebraic_ratCast w).neg
    · exact isAlgebraic_ratCast w
    · simpa using isAlgebraic_ratCast 1
    · simpa using isAlgebraic_ratCast (-1)
  · fin_cases i
    · exact (⊥ : IntermediateField ℚ ℂ).neg_mem (mem_bot_ratCast w)
    · exact mem_bot_ratCast w
    · simp
    · simp

private lemma tijdemanPeriodicFun_const_mul {m : ℕ} (q : ℕ) (s : Fin m → ℤ)
    (c : ℂ) (A : Fin m → ℂ) :
    tijdemanPeriodicFun q s (fun i ↦ c * A i) = fun n ↦ c * tijdemanPeriodicFun q s A n := by
  ext n; simp only [tijdemanPeriodicFun_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

private lemma periodicHarmonicSum_scale_residues {m q : ℕ} (hq : 0 < q) (s : Fin m → ℤ)
    {c : ℂ} (hc : c ≠ 0) {A : Fin m → ℂ} (hAsum : ∑ i : Fin m, A i = 0)
    (hzero : periodicHarmonicSum (tijdemanPeriodicFun q s (fun i ↦ c * A i)) = 0) :
    periodicHarmonicSum (tijdemanPeriodicFun q s A) = 0 := by
  rw [tijdemanPeriodicFun_const_mul,
    periodicHarmonicSum_const_mul hq (tijdemanPeriodicFun_add_period q s A)
      (sum_tijdemanPeriodicFun_Icc_eq_zero hq s hAsum)] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left hc

private lemma periodicHarmonicSum_div_gcd_eq_zero {m q g : ℕ} (hg : 0 < g) (hgq : g ∣ q)
    (hq' : 0 < q / g) {r : Fin m → ℕ} (hgr : ∀ i, g ∣ r i) (A : Fin m → ℂ)
    (hA : ∑ i : Fin m, A i = 0)
    (hzero : periodicHarmonicSum (tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) A) = 0) :
    periodicHarmonicSum
      (tijdemanPeriodicFun (q / g) (fun i ↦ ((r i / g : ℕ) : ℤ)) A) = 0 := by
  rw [periodicHarmonicSum_tijdemanPeriodicFun_div_gcd hg hgq hq' hgr hA] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr hg.ne'))

private lemma tijdemanPeriodicFun_swap_pairs (q : ℕ) (a b c e : ℤ) (u v : ℂ) :
    tijdemanPeriodicFun q ![c, e, a, b] ![v, -v, u, -u] =
      tijdemanPeriodicFun q ![a, b, c, e] ![u, -u, v, -v] := by
  ext n; simp [tijdemanPeriodicFun_def, Fin.sum_univ_four]; ac_rfl

private lemma div_ne_div_of_dvd {g x y : ℕ} (hx : g ∣ x) (hy : g ∣ y) (hne : x ≠ y) :
    x / g ≠ y / g := fun hdiv ↦ hne <| by
  rw [← Nat.mul_div_cancel' hx, ← Nat.mul_div_cancel' hy, hdiv]

private lemma mem_okadaUnits_div_gcd {q g x : ℕ} (hq : 0 < q) (hx : x ∈ Finset.Icc 1 q)
    (hg : x.gcd q = g) : x / g ∈ okadaUnits (q / g) := by
  rcases Finset.mem_Icc.mp hx with ⟨hx1, hxq⟩
  have hg_pos : 0 < g := hg ▸ Nat.gcd_pos_of_pos_right x hq
  refine mem_okadaUnits.mpr ⟨Nat.div_pos (Nat.le_of_dvd hx1 (hg ▸ Nat.gcd_dvd_left x q)) hg_pos,
    Nat.div_le_div_right hxq, hg ▸ Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right x hq)⟩

private lemma gcd_coprime_of_gcd_gcd_eq_one {q x y : ℕ}
    (h1 : Nat.gcd (Nat.gcd x y) q = 1) : (x.gcd q).Coprime (y.gcd q) := by
  by_contra hnc; obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hnc
  exact hp.not_dvd_one (h1 ▸ Nat.dvd_gcd (Nat.dvd_gcd
    ((hpg.trans (Nat.gcd_dvd_left _ _)).trans (Nat.gcd_dvd_left _ _))
    ((hpg.trans (Nat.gcd_dvd_right _ _)).trans (Nat.gcd_dvd_left _ _)))
    ((hpg.trans (Nat.gcd_dvd_left _ _)).trans (Nat.gcd_dvd_right _ _)))

private lemma div_gcd_eq_of_gcd_eq {q g x y : ℕ} (hg : 0 < g) (hgq : g ∣ q)
    (hgx : g ∣ x) (hgy : g ∣ y) (heq : x.gcd q = y.gcd q) :
    (x / g).gcd (q / g) = (y / g).gcd (q / g) :=
  mul_left_cancel₀ hg.ne' <| by
    rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left, Nat.mul_div_cancel' hgx,
      Nat.mul_div_cancel' hgy, Nat.mul_div_cancel' hgq, heq]

private lemma deg4_lagrange_setup {α β γ : ℂ} (hα : IsAlgebraic ℚ α) (hβ : IsAlgebraic ℚ β)
    (hγ : IsAlgebraic ℚ γ) {q : ℕ} (hq : 0 < q) {r : Fin 4 → ℕ} (hr : Function.Injective r)
    (hr_range : ∀ i, 1 ≤ r i ∧ r i ≤ q)
    (hcop : IsCoprime (deg4NumPoly α β γ) (∏ i : Fin 4, (C (q : ℂ) * X + C (r i : ℂ))))
    (hirr : Irreducible
      (Polynomial.cyclotomic q (IntermediateField.adjoin ℚ ({α, β, γ} : Set ℂ))))
    (hzero : deg4Series α β γ q r = 0) :
    let A := lagrangePartialFractionCoeff q (fun i ↦ (r i : ℤ)) (deg4NumPoly α β γ)
    1 < q ∧ periodicHarmonicSum (tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) A) = 0 ∧
      ∑ i : Fin 4, A i = 0 ∧ (∀ i : Fin 4, A i ≠ 0) ∧ (∀ i : Fin 4, IsAlgebraic ℚ (A i)) ∧
      (∀ i : Fin 4, A i ∈ IntermediateField.adjoin ℚ ({α, β, γ} : Set ℂ)) ∧
      (∀ p ∈ q.primeFactors, ∑ x ∈ okadaNonUnits q,
        tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) A x * (okadaWeight q x p : ℂ) = 0) := by
  intro A
  have hirr' : Irreducible (Polynomial.cyclotomic q
      (IntermediateField.adjoin ℚ (Set.range (deg4NumPoly α β γ).coeff))) := by
    rwa [adjoin_range_coeff_deg4NumPoly]
  obtain ⟨hq1, _, _, hpr⟩ := okada_and_saradhaTijdeman_of_generalRatSum_eq_zero hq (by norm_num)
    hr hr_range (deg4NumPoly_degree_add_one_lt α β γ) (isAlgebraic_deg4NumPoly_coeff hα hβ hγ)
    hcop hirr' (by rw [← deg4Series_eq_generalRatSum]; exact hzero)
  refine ⟨hq1, by rw [← deg4Series_eq_periodicHarmonicSum α β γ hq hr hr_range]; exact hzero,
    by simpa only [tijdemanPeriodicFun_nat_apply_eq hq hr hr_range] using
      sum_tijdemanPeriodicFun_nat_eq_zero hq hr hr_range (deg4NumPoly_degree_add_one_lt α β γ),
    fun i ↦ by
      have hne := tijdemanPeriodicFun_nat_apply_ne_zero_of_isCoprime hq hr hr_range hcop i
      rwa [tijdemanPeriodicFun_nat_apply_eq hq hr hr_range] at hne,
    isAlgebraic_lagrangePartialFractionCoeff (isAlgebraic_deg4NumPoly_coeff hα hβ hγ),
    fun i ↦ by
      rw [← adjoin_range_coeff_deg4NumPoly α β γ]
      exact lagrangePartialFractionCoeff_mem_adjoin_coeff q _ _ i,
    hpr⟩

/-! ### Shared Two-Pair Shift Elimination (Subcases 2(i) and 2(ii.2)) -/

private lemma false_of_two_pair_coprime_gcd_gt_two {q a a' b b' : ℕ} (hq : 1 < q)
    (ha : a ∈ Finset.Icc 1 q) (ha' : a' ∈ Finset.Icc 1 q)
    (hb : b ∈ Finset.Icc 1 q) (hb' : b' ∈ Finset.Icc 1 q)
    (ha_gcd : a'.gcd q = a.gcd q) (hb_gcd : b'.gcd q = b.gcd q)
    (ha_gt2 : 2 < a.gcd q) (hcop_ab : (a.gcd q).Coprime (b.gcd q)) (hbb' : b ≠ b')
    {Aa Ab : ℂ} (hAb_ne : Ab ≠ 0) (hAa_alg : IsAlgebraic ℚ Aa) (hAb_alg : IsAlgebraic ℚ Ab)
    {K : IntermediateField ℚ ℂ} (hAaK : Aa ∈ K) (hAbK : Ab ∈ K)
    (hirr : Irreducible (Polynomial.cyclotomic q K))
    (hzero : periodicHarmonicSum
      (tijdemanPeriodicFun q ![(a : ℤ), (a' : ℤ), (b : ℤ), (b' : ℤ)]
        ![Aa, -Aa, Ab, -Ab]) = 0) : False := by
  have hq0 : 0 < q := by omega
  set d₃ : ℕ := a.gcd q
  have hd3_q : d₃ ∣ q := Nat.gcd_dvd_right a q
  have hcop_d3 : ∀ {x : ℕ}, x.gcd q = b.gcd q → x.Coprime d₃ := fun {x} hxg ↦ by
    by_contra hnc; obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hnc
    have hpd : p ∣ d₃ := hpg.trans (Nat.gcd_dvd_right _ _)
    exact hp.not_dvd_one (hcop_ab.gcd_eq_one ▸ Nat.dvd_gcd hpd
      (hxg ▸ Nat.dvd_gcd (hpg.trans (Nat.gcd_dvd_left _ _)) (hpd.trans hd3_q)))
  obtain ⟨m, hm_u, hm1, hm_mod⟩ :=
    exists_unit_modEq_div_ne_one hq0 hd3_q (totient_gt_one_of_two_lt ha_gt2)
  have hm_cop : m.Coprime q := (mem_okadaUnits.mp hm_u).2.2
  have hfix_a : mulInvShift q m a = a :=
    mulInvShift_eq_self_of_dvd hq0 hd3_q (Nat.gcd_dvd_left a q) ha hm_cop hm_mod
  have hfix_a' : mulInvShift q m a' = a' :=
    mulInvShift_eq_self_of_dvd hq0 hd3_q (ha_gcd ▸ Nat.gcd_dvd_left a' q) ha' hm_cop hm_mod
  set b'' : ℕ := mulInvShift q m b
  set b''' : ℕ := mulInvShift q m b'
  have hb''_ne : b'' ≠ b := mulInvShift_ne_self_of_coprime hq0 hd3_q (hcop_d3 rfl) hm_u hm1 hm_mod
  have hb'''_ne : b''' ≠ b' :=
    mulInvShift_ne_self_of_coprime hq0 hd3_q (hcop_d3 hb_gcd) hm_u hm1 hm_mod
  have hb''_ne_b''' : b'' ≠ b''' := fun h ↦ hbb' ((mulInvShift_eq_iff hq0 hm_cop hb hb').mp h)
  have hb''_gcd : b''.gcd q = b.gcd q := mulInvShift_gcd_eq hq0 hm_cop
  have hb'''_gcd : b'''.gcd q = b.gcd q := (mulInvShift_gcd_eq hq0 hm_cop).trans hb_gcd
  have hcast : (fun i : Fin 4 ↦ ((![a, a', b, b'] i : ℕ) : ℤ)) =
      ![(a : ℤ), (a' : ℤ), (b : ℤ), (b' : ℤ)] := by ext i; fin_cases i <;> rfl
  have hshift := periodicHarmonicSum_two_fixed_two_moved_eq_zero hq hm_cop
    (r := ![a, a', b, b']) (c := ![Aa, -Aa, Ab, -Ab]) (by simp [Fin.sum_univ_four])
    (fun i ↦ by fin_cases i <;> first | exact hAa_alg | exact hAa_alg.neg | exact hAb_alg |
      exact hAb_alg.neg)
    (fun i ↦ by fin_cases i <;> first | exact hAaK | exact K.neg_mem hAaK | exact hAbK |
      exact K.neg_mem hAbK)
    hirr (by rwa [hcast]) hfix_a hfix_a'
  have hres_eq :
      (![Ab, -Ab, -Ab, -(-Ab)] : Fin 4 → ℂ) = fun i ↦ Ab * (![1, -1, -1, 1] : Fin 4 → ℂ) i := by
    ext i; fin_cases i <;> simp
  have hpm1 : periodicHarmonicSum
      (tijdemanPeriodicFun q ![(b : ℤ), (b'' : ℤ), (b' : ℤ), (b''' : ℤ)] ![1, -1, -1, 1]) = 0 :=
    periodicHarmonicSum_scale_residues hq0 _ hAb_ne (by simp [Fin.sum_univ_four]) <| by
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hres_eq]
        using hshift
  set g : ℕ := b.gcd q
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right b hq0
  have hgq : g ∣ q := Nat.gcd_dvd_right b q
  have hq'_pos : 0 < q / g := Nat.div_pos (Nat.le_of_dvd hq0 hgq) hg_pos
  have hd3_dvd_q' : d₃ ∣ q / g := hcop_ab.dvd_of_dvd_mul_left (by rwa [Nat.mul_div_cancel' hgq])
  have hq'_gt1 : 1 < q / g :=
    lt_of_lt_of_le (by omega : 1 < d₃) (Nat.le_of_dvd hq'_pos hd3_dvd_q')
  have hgr : ∀ i : Fin 4, g ∣ ![b, b'', b', b'''] i := fun i ↦ by
    fin_cases i
    · exact Nat.gcd_dvd_left b q
    · exact hb''_gcd ▸ Nat.gcd_dvd_left b'' q
    · exact hb_gcd ▸ Nat.gcd_dvd_left b' q
    · exact hb'''_gcd ▸ Nat.gcd_dvd_left b''' q
  have hcast_b : (fun i : Fin 4 ↦ ((![b, b'', b', b'''] i : ℕ) : ℤ)) =
      ![(b : ℤ), (b'' : ℤ), (b' : ℤ), (b''' : ℤ)] := by ext i; fin_cases i <;> rfl
  have hdiv := periodicHarmonicSum_div_gcd_eq_zero hg_pos hgq hq'_pos hgr ![1, -1, -1, 1]
    (by simp [Fin.sum_univ_four]) (by rwa [hcast_b])
  have hcast_div : (fun i : Fin 4 ↦ ((![b, b'', b', b'''] i / g : ℕ) : ℤ)) =
      ![((b / g : ℕ) : ℤ), ((b'' / g : ℕ) : ℤ), ((b' / g : ℕ) : ℤ), ((b''' / g : ℕ) : ℤ)] := by
    ext i; fin_cases i <;> rfl
  rw [hcast_div] at hdiv
  exact periodicHarmonicSum_four_coprime_pm_one_ne_zero hq'_gt1
    (mem_okadaUnits_div_gcd hq0 hb rfl)
    (mem_okadaUnits_div_gcd hq0 (mulInvShift_mem_Icc hq0) hb''_gcd)
    (mem_okadaUnits_div_gcd hq0 hb' hb_gcd)
    (mem_okadaUnits_div_gcd hq0 (mulInvShift_mem_Icc hq0) hb'''_gcd)
    (div_ne_div_of_dvd (hgr 0) (hgr 1) hb''_ne.symm)
    (div_ne_div_of_dvd (hgr 0) (hgr 2) hbb')
    (div_ne_div_of_dvd (hgr 1) (hgr 3) hb''_ne_b''')
    (div_ne_div_of_dvd (hgr 2) (hgr 3) hb'''_ne.symm) hdiv

/-! ### Case 1: Three Shifts Share a Common Factor with `q` -/

private lemma prop3_4_case1 {α β γ : ℂ} (hα : IsAlgebraic ℚ α) (hβ : IsAlgebraic ℚ β)
    (hγ : IsAlgebraic ℚ γ) {q : ℕ} (hq : 0 < q) {r : Fin 4 → ℕ} (hr : Function.Injective r)
    (hr_range : ∀ i, 1 ≤ r i ∧ r i ≤ q) (hgcd : (Finset.univ.gcd r).Coprime q)
    (hcop : IsCoprime (deg4NumPoly α β γ) (∏ i : Fin 4, (C (q : ℂ) * X + C (r i : ℂ))))
    (hirr : Irreducible
      (Polynomial.cyclotomic q (IntermediateField.adjoin ℚ ({α, β, γ} : Set ℂ))))
    (hzero : deg4Series α β γ q r = 0)
    (hd1 : 1 < Nat.gcd (Nat.gcd (r 0) (r 1)) (Nat.gcd (r 2) q)) : False := by
  obtain ⟨hq1, hS0, hAsum, hAne, hAalg, hAK, hpr⟩ :=
    deg4_lagrange_setup hα hβ hγ hq hr hr_range hcop hirr hzero
  have hr_mem : ∀ i : Fin 4, r i ∈ Finset.Icc 1 q := fun i ↦ Finset.mem_Icc.mpr (hr_range i)
  set d : ℕ := Nat.gcd (Nat.gcd (r 0) (r 1)) (Nat.gcd (r 2) q)
  have hd0 : d ∣ r 0 := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have hd1' : d ∣ r 1 := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have hd2 : d ∣ r 2 := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  have hdq : d ∣ q := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  have hr3_cop : (r 3).Coprime d := by
    by_contra hnc; obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hnc
    have hpd : p ∣ d := hpg.trans (Nat.gcd_dvd_right _ _)
    obtain ⟨i, hi⟩ := (gcd_finset_coprime_iff r q).mp hgcd p hp (hpd.trans hdq)
    fin_cases i
    · exact hi (hpd.trans hd0)
    · exact hi (hpd.trans hd1')
    · exact hi (hpd.trans hd2)
    · exact hi (hpg.trans (Nat.gcd_dvd_left _ _))
  by_cases htot : 1 < d.totient
  · obtain ⟨k, hk_u, hk1, hk_mod⟩ := exists_unit_modEq_div_ne_one hq hdq htot
    have hk_cop : k.Coprime q := (mem_okadaUnits.mp hk_u).2.2
    exact false_of_three_fixed_one_moved hq1 hk_cop hr_mem hAsum (hAne 3) hAalg hAK hirr hS0
      (mulInvShift_eq_self_of_dvd hq hdq hd0 (hr_mem 0) hk_cop hk_mod)
      (mulInvShift_eq_self_of_dvd hq hdq hd1' (hr_mem 1) hk_cop hk_mod)
      (mulInvShift_eq_self_of_dvd hq hdq hd2 (hr_mem 2) hk_cop hk_mod)
      (mulInvShift_ne_self_of_coprime hq hdq hr3_cop hk_u hk1 hk_mod)
  · have hd_eq2 : d = 2 := by
      have hpos : 0 < d.totient := Nat.totient_pos.mpr (by omega)
      rcases Nat.totient_eq_one_iff.mp (by omega : d.totient = 1) with h | h <;> omega
    have hq2 : 2 ∣ q := hd_eq2 ▸ hdq
    have h2_0 : 2 ∣ r 0 := hd_eq2 ▸ hd0
    have h2_1 : 2 ∣ r 1 := hd_eq2 ▸ hd1'
    have h2_2 : 2 ∣ r 2 := hd_eq2 ▸ hd2
    have hr3_cop2 : (r 3).Coprime 2 := hd_eq2 ▸ hr3_cop
    by_cases hq4 : 4 ∣ q
    · obtain ⟨hk_u, hk1, hk_mod⟩ := half_unit_mem_okadaUnits hq hq4
      have hk_cop : (1 + q / 2).Coprime q := (mem_okadaUnits.mp hk_u).2.2
      exact false_of_three_fixed_one_moved hq1 hk_cop hr_mem hAsum (hAne 3) hAalg hAK hirr hS0
        (mulInvShift_eq_self_of_dvd hq hq2 h2_0 (hr_mem 0) hk_cop hk_mod)
        (mulInvShift_eq_self_of_dvd hq hq2 h2_1 (hr_mem 1) hk_cop hk_mod)
        (mulInvShift_eq_self_of_dvd hq hq2 h2_2 (hr_mem 2) hk_cop hk_mod)
        (mulInvShift_ne_self_of_coprime hq hq2 hr3_cop2 hk_u hk1 hk_mod)
    · have hn2_3 : ¬ 2 ∣ r 3 := fun h23 ↦
        Nat.prime_two.not_dvd_one (hr3_cop2.gcd_eq_one ▸ Nat.dvd_gcd h23 dvd_rfl)
      exact false_of_two_exact_dvd_three_even hq hq2 hq4 hr hr_range h2_0 h2_1 h2_2 hn2_3
        hAsum (hAne 3) (hpr 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hq2, hq.ne'⟩))

/-! ### Case 2: Every Triple of Shifts is Coprime to `q` -/

private lemma exists_pair_totient_gt_one {α β γ : ℂ} (hα : IsAlgebraic ℚ α) (hβ : IsAlgebraic ℚ β)
    (hγ : IsAlgebraic ℚ γ) {q : ℕ} (hq : 0 < q) {s : Fin 4 → ℕ} (hs : Function.Injective s)
    (hs_range : ∀ i, 1 ≤ s i ∧ s i ≤ q) (hgcd : (Finset.univ.gcd s).Coprime q)
    (hcop : IsCoprime (deg4NumPoly α β γ) (∏ i : Fin 4, (C (q : ℂ) * X + C (s i : ℂ))))
    (hirr : Irreducible
      (Polynomial.cyclotomic q (IntermediateField.adjoin ℚ ({α, β, γ} : Set ℂ))))
    (hzero : deg4Series α β γ q s = 0) (hρ : ∀ i : Fin 4, ¬ (s i).Coprime q) :
    ∃ i j : Fin 4, i ≠ j ∧ 1 < (Nat.gcd (Nat.gcd (s i) (s j)) q).totient := by
  by_contra hall; push Not at hall
  have hirr' : Irreducible (Polynomial.cyclotomic q
      (IntermediateField.adjoin ℚ (Set.range (deg4NumPoly α β γ).coeff))) := by
    rwa [adjoin_range_coeff_deg4NumPoly]
  have hzero_gen : generalRatSum (deg4NumPoly α β γ) q s = 0 := by
    rw [← deg4Series_eq_generalRatSum]; exact hzero
  have h2_all : ∀ i : Fin 4, 2 ∣ s i ∧ 2 ∣ q := fun i ↦ by
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd (hρ i)
    have hpsi : p ∣ s i := hpg.trans (Nat.gcd_dvd_left _ _)
    have hpq : p ∣ q := hpg.trans (Nat.gcd_dvd_right _ _)
    obtain ⟨j, hji, hpsj⟩ := exists_dvd_ne_of_generalRatSum_eq_zero hq hs hs_range
      (deg4NumPoly_degree_add_one_lt α β γ) (isAlgebraic_deg4NumPoly_coeff hα hβ hγ)
      hcop hirr' hzero_gen i hp hpsi hpq
    set d : ℕ := Nat.gcd (Nat.gcd (s i) (s j)) q
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ hq
    have hpd : p ∣ d := Nat.dvd_gcd (Nat.dvd_gcd hpsi hpsj) hpq
    have hle : d.totient ≤ 1 := hall i j hji.symm
    have hdtot1 : d.totient = 1 := by
      have hpos : 0 < d.totient := Nat.totient_pos.mpr hd_pos; omega
    have hd2 : d = 2 := by
      have hp_le : 2 ≤ d := le_trans hp.two_le (Nat.le_of_dvd hd_pos hpd)
      rcases Nat.totient_eq_one_iff.mp hdtot1 with h | h <;> omega
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hd2 ▸ hpd)
    exact ⟨hp2 ▸ hpsi, hp2 ▸ hpq⟩
  obtain ⟨i, hi⟩ := (gcd_finset_coprime_iff s q).mp hgcd 2 Nat.prime_two (h2_all 0).2
  exact hi (h2_all i).1

private lemma sum_nonUnits_pair_weight_eq_zero {q p : ℕ} (hq : 0 < q) {r : Fin 4 → ℕ}
    (hr : Function.Injective r) (hr_range : ∀ i, 1 ≤ r i ∧ r i ≤ q)
    (hp_mem : p ∈ q.primeFactors) {i₀ i₁ j₀ j₁ : Fin 4}
    (hperm : ∀ i : Fin 4, i = i₀ ∨ i = i₁ ∨ i = j₀ ∨ i = j₁) (hi_ne : i₀ ≠ i₁)
    (hp0 : p ∣ r i₀) (hp1 : p ∣ r i₁) (hnp0 : ¬ p ∣ r j₀) (hnp1 : ¬ p ∣ r j₁)
    {A : Fin 4 → ℂ}
    (hpr : ∑ x ∈ okadaNonUnits q,
      tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) A x * (okadaWeight q x p : ℂ) = 0) :
    A i₀ * (okadaWeight q (r i₀) p : ℂ) + A i₁ * (okadaWeight q (r i₁) p : ℂ) = 0 := by
  have hp : p.Prime := (Nat.mem_primeFactors.mp hp_mem).1
  have hpq : p ∣ q := (Nat.mem_primeFactors.mp hp_mem).2.1
  have hnon : ∀ {i : Fin 4}, p ∣ r i → r i ∈ okadaNonUnits q := fun {i} hpi ↦
    mem_okadaNonUnits.mpr ⟨(hr_range i).1, (hr_range i).2, lt_of_lt_of_le hp.one_lt
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hq) (Nat.dvd_gcd hpi hpq))⟩
  have hwt0 : ∀ {i : Fin 4}, ¬ p ∣ r i → okadaWeight q (r i) p = 0 := fun {i} hnpi ↦
    le_antisymm
      (le_of_not_gt fun hpos ↦ hnpi ((okadaWeight_pos_iff (hr_range i).1 hp_mem).mp hpos))
      (okadaWeight_nonneg q (r i) p)
  have hsub : ({r i₀, r i₁} : Finset ℕ) ⊆ okadaNonUnits q := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact hnon hp0
    · rw [Finset.mem_singleton.mp hx1]; exact hnon hp1
  have hvan : ∀ x ∈ okadaNonUnits q, x ∉ ({r i₀, r i₁} : Finset ℕ) →
      tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) A x * (okadaWeight q x p : ℂ) = 0 :=
    fun x hx hnot ↦ by
      by_cases hj0 : x = r j₀
      · subst hj0; rw [hwt0 hnp0, Rat.cast_zero, mul_zero]
      · by_cases hj1 : x = r j₁
        · subst hj1; rw [hwt0 hnp1, Rat.cast_zero, mul_zero]
        · rcases mem_okadaNonUnits.mp hx with ⟨hx1, hxq, _⟩
          have hnone : ∀ i : Fin 4, r i ≠ x := fun i hi ↦ by
            subst hi; rcases hperm i with rfl | rfl | rfl | rfl
            · exact hnot (by simp)
            · exact hnot (by simp)
            · exact hj0 rfl
            · exact hj1 rfl
          rw [tijdemanPeriodicFun_nat_eq_zero_of_forall_ne hq hr_range A hx1 hxq hnone, zero_mul]
  rw [← Finset.sum_subset hsub hvan, Finset.sum_pair (hr.ne hi_ne),
    tijdemanPeriodicFun_nat_apply_eq hq hr hr_range A i₀,
    tijdemanPeriodicFun_nat_apply_eq hq hr hr_range A i₁] at hpr
  exact hpr

private lemma prop3_4_subcase2ii1 {q g₃₄ d₁₂ a b c e : ℕ} (hq : 0 < q) (hg34_q : g₃₄ ∣ q)
    {r : Fin 4 → ℕ} (hr : Function.Injective r) (hr_range : ∀ i, 1 ≤ r i ∧ r i ≤ q)
    (hno : ∀ e : Fin 4, ∀ p : ℕ, p.Prime → p ∣ q → ∃ j : Fin 4, j ≠ e ∧ ¬ p ∣ r j)
    (hd12_0 : d₁₂ ∣ r 0) (hd12_1 : d₁₂ ∣ r 1) (hd12_q' : d₁₂ ∣ q / g₃₄) (hd12_gt2 : 2 < d₁₂)
    (hr2_cop : (r 2).Coprime d₁₂) (hr3_cop : (r 3).Coprime d₁₂)
    (hg34_r2 : g₃₄ ∣ r 2) (hg34_r3 : g₃₄ ∣ r 3) (ha_eq : a = r 2 / g₃₄) (hc_eq : c = r 3 / g₃₄)
    (hr'_inj : Function.Injective (![a, b, c, e] : Fin 4 → ℕ))
    (hr'_range : ∀ i : Fin 4, 1 ≤ ![a, b, c, e] i ∧ ![a, b, c, e] i ≤ q / g₃₄)
    (hb_gcd : b.gcd (q / g₃₄) = a.gcd (q / g₃₄)) (he_gcd : e.gcd (q / g₃₄) = c.gcd (q / g₃₄))
    (hnot_both : ¬ (a.Coprime (q / g₃₄) ∧ c.Coprime (q / g₃₄)))
    (heither : a.Coprime (q / g₃₄) ∨ c.Coprime (q / g₃₄))
    {A : Fin 4 → ℂ} (hAsum : ∑ i : Fin 4, A i = 0) (hA3 : A 3 ≠ 0)
    (hpr : ∀ p ∈ q.primeFactors,
      ∑ x ∈ okadaNonUnits q,
        tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) A x * (okadaWeight q x p : ℂ) = 0)
    {w : ℚ} (hw : 0 < w) (hA2_eq : A 2 = -(w : ℂ) * A 3)
    (hTq' : periodicHarmonicSum
      (tijdemanPeriodicFun (q / g₃₄) ![(a : ℤ), (b : ℤ), (c : ℤ), (e : ℤ)]
        ![-(w : ℂ), (w : ℂ), 1, -1]) = 0) : False := by
  classical
  set q' : ℕ := q / g₃₄
  have hq'_pos : 0 < q' := Nat.div_pos (Nat.le_of_dvd hq hg34_q) (Nat.pos_of_dvd_of_pos hg34_q hq)
  have hb_cop_iff : b.Coprime q' ↔ a.Coprime q' := by simp only [Nat.Coprime, hb_gcd]
  have he_cop_iff : e.Coprime q' ↔ c.Coprime q' := by simp only [Nat.Coprime, he_gcd]
  have hρ2 : coprimeCount q' ![a, b, c, e] = 2 := by
    rw [coprimeCount_def]
    rcases heither with ha_cop | hc_cop
    · have hc_nc : ¬ c.Coprime q' := fun hc ↦ hnot_both ⟨ha_cop, hc⟩
      have hfilt :
          (Finset.univ.filter fun i : Fin 4 ↦ (![a, b, c, e] i).Coprime q') = {0, 1} := by
        ext i; fin_cases i <;>
          simp [hb_cop_iff, he_cop_iff, eq_true ha_cop, eq_false hc_nc]
      rw [hfilt]; decide
    · have ha_nc : ¬ a.Coprime q' := fun ha ↦ hnot_both ⟨ha, hc_cop⟩
      have hfilt :
          (Finset.univ.filter fun i : Fin 4 ↦ (![a, b, c, e] i).Coprime q') = {2, 3} := by
        ext i; fin_cases i <;>
          simp [hb_cop_iff, he_cop_iff, eq_false ha_nc, eq_true hc_cop]
      rw [hfilt]; decide
  obtain ⟨hc_ne, hc_sum, hc_alg, hcK⟩ := weighted_vec_props hw
  have hcast : (fun i : Fin 4 ↦ ((![a, b, c, e] i : ℕ) : ℤ)) =
      ![(a : ℤ), (b : ℤ), (c : ℤ), (e : ℤ)] := by ext i; fin_cases i <;> rfl
  rcases linear_two_coprime_exceptional hq'_pos hr'_inj hr'_range hρ2 hc_ne hc_sum hc_alg hcK
      (cyclotomic_irreducible_bot hq'_pos) (by rwa [hcast]) with
      ⟨_, _, d, hd_ne, hcd⟩ | ⟨hq'6, hrange6, d, hd_ne, hcd⟩
  · set u2 : ℂ := if c = 1 then -1 / 2 else if c = 2 then 3 / 2 else -1 / 2
    set u3 : ℂ := if e = 1 then -1 / 2 else if e = 2 then 3 / 2 else -1 / 2
    have h2 : (1 : ℂ) = d * u2 := hcd 2
    have h3 : (-1 : ℂ) = d * u3 := hcd 3
    have hsum0 : u2 + u3 = 0 :=
      (mul_eq_zero.mp (show d * (u2 + u3) = 0 by linear_combination -h2 - h3)).resolve_left hd_ne
    have hu2 : u2 = -1 / 2 ∨ u2 = 3 / 2 := by dsimp only [u2]; split_ifs <;> simp
    have hu3 : u3 = -1 / 2 ∨ u3 = 3 / 2 := by dsimp only [u3]; split_ifs <;> simp
    rcases hu2 with h | h <;> rcases hu3 with h' | h' <;>
      rw [h, h'] at hsum0 <;> norm_num at hsum0
  · have ha_mem6 : a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 5 := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
        (hrange6 ▸ ⟨0, rfl⟩ : a ∈ ({1, 2, 4, 5} : Set ℕ))
    have hc_mem6 : c = 1 ∨ c = 2 ∨ c = 4 ∨ c = 5 := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
        (hrange6 ▸ ⟨2, rfl⟩ : c ∈ ({1, 2, 4, 5} : Set ℕ))
    have h2_ac : 2 ∣ a ∨ 2 ∣ c := by
      rw [hq'6] at hnot_both
      by_cases ha6 : a.Coprime 6
      · have hc_nc : ¬ c.Coprime 6 := fun hc ↦ hnot_both ⟨ha6, hc⟩
        rcases hc_mem6 with rfl | rfl | rfl | rfl <;> first | exact Or.inr (by decide) |
          exact absurd (by decide) hc_nc
      · rcases ha_mem6 with rfl | rfl | rfl | rfl <;> first | exact Or.inl (by decide) |
          exact absurd (by decide) ha6
    have hn2_d12 : ¬ 2 ∣ d₁₂ := fun h2d ↦ by
      rcases h2_ac with h2a | h2c
      · exact Nat.prime_two.not_dvd_one (hr2_cop.gcd_eq_one ▸ Nat.dvd_gcd
          (by rw [← Nat.mul_div_cancel' hg34_r2, ← ha_eq]; exact dvd_mul_of_dvd_right h2a g₃₄)
          h2d)
      · exact Nat.prime_two.not_dvd_one (hr3_cop.gcd_eq_one ▸ Nat.dvd_gcd
          (by rw [← Nat.mul_div_cancel' hg34_r3, ← hc_eq]; exact dvd_mul_of_dvd_right h2c g₃₄)
          h2d)
    have hd12_eq3 : d₁₂ = 3 := by
      rw [hq'6] at hd12_q'
      have hle : d₁₂ ≤ 6 := Nat.le_of_dvd (by norm_num) hd12_q'
      interval_cases d₁₂
      · rfl
      · exact absurd hd12_q' (by decide)
      · exact absurd hd12_q' (by decide)
      · exact absurd (by decide : 2 ∣ 6) hn2_d12
    have h3_r0 : 3 ∣ r 0 := hd12_eq3 ▸ hd12_0
    have h3_r1 : 3 ∣ r 1 := hd12_eq3 ▸ hd12_1
    have hq_eq : q = g₃₄ * 6 := by rw [← hq'6]; exact (Nat.mul_div_cancel' hg34_q).symm
    have h3_q : 3 ∣ q := ⟨g₃₄ * 2, by rw [hq_eq]; ring⟩
    have hn3_r2 : ¬ 3 ∣ r 2 := not_dvd_of_no_triple_prime hno (by decide) (by decide) (by decide)
      Nat.prime_three h3_q h3_r0 h3_r1
    have hn3_r3 : ¬ 3 ∣ r 3 := not_dvd_of_no_triple_prime hno (by decide) (by decide) (by decide)
      Nat.prime_three h3_q h3_r0 h3_r1
    have hn9_q : ¬ 9 ∣ q := fun ⟨t, ht⟩ ↦ hn3_r2 <|
      ((Nat.prime_three.dvd_mul.mp (⟨t, by omega⟩ : 3 ∣ 2 * g₃₄)).resolve_left (by decide)).trans
        hg34_r2
    have hq_fac3 : q.factorization 3 = 1 := by
      have hge1 := (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_three hq.ne').mp h3_q
      have hlt2 : ¬ 2 ≤ q.factorization 3 := fun hle ↦
        hn9_q ((Nat.Prime.pow_dvd_iff_le_factorization (k := 2) Nat.prime_three hq.ne').mpr hle)
      omega
    have hwt3 : ∀ {i : Fin 4}, 3 ∣ r i → okadaWeight q (r i) 3 = 3 / 2 := fun {i} h3i ↦ by
      rw [okadaWeight_of_mem_fullValPrimes (mem_okadaFullValPrimes.mpr ⟨Nat.prime_three, h3_q,
        hq.ne', hq_fac3 ▸ (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_three
          (by have := (hr_range i).1; omega)).mp h3i⟩), hq_fac3]; norm_num
    have hp3_mem : 3 ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3_q, hq.ne'⟩
    have hsum01 := sum_nonUnits_pair_weight_eq_zero hq hr hr_range hp3_mem
      (i₀ := 0) (i₁ := 1) (j₀ := 2) (j₁ := 3)
      (fun i ↦ by fin_cases i <;> simp) (by decide) h3_r0 h3_r1 hn3_r2 hn3_r3 (hpr 3 hp3_mem)
    rw [hwt3 h3_r0, hwt3 h3_r1] at hsum01
    have hA01 : A 0 + A 1 = 0 := by push_cast at hsum01; linear_combination hsum01 * (2 / 3 : ℂ)
    rw [Fin.sum_univ_four] at hAsum
    have hA23 : A 2 + A 3 = 0 := by linear_combination hAsum - hA01
    rw [hA2_eq] at hA23
    have hw_eq1 : -(w : ℂ) + 1 = 0 :=
      (mul_eq_zero.mp (show (-(w : ℂ) + 1) * A 3 = 0 by
        linear_combination hA23)).resolve_right hA3
    set u0 : ℂ :=
      if a = 1 then -1 / 2 else if a = 2 then 3 / 2 else if a = 4 then -3 / 2 else 1 / 2
    set u2 : ℂ :=
      if c = 1 then -1 / 2 else if c = 2 then 3 / 2 else if c = 4 then -3 / 2 else 1 / 2
    have h0 : -(w : ℂ) = d * u0 := by simpa [u0] using hcd 0
    have h2 : (1 : ℂ) = d * u2 := by simpa [u2] using hcd 2
    have hu_sum0 : u0 + u2 = 0 := (mul_eq_zero.mp (show d * (u0 + u2) = 0 by
      linear_combination -h0 - h2 + hw_eq1)).resolve_left hd_ne
    rw [hq'6] at heither hnot_both
    rcases ha_mem6 with rfl | rfl | rfl | rfl <;> rcases hc_mem6 with rfl | rfl | rfl | rfl
    all_goals dsimp only [u0, u2] at hu_sum0
    all_goals norm_num at hu_sum0
    all_goals first | exact hnot_both ⟨by decide, by decide⟩ | exact absurd heither (by decide)

private lemma prop3_4_case2_ordered {α β γ : ℂ} (hα : IsAlgebraic ℚ α) (hβ : IsAlgebraic ℚ β)
    (hγ : IsAlgebraic ℚ γ) {q : ℕ} (hq : 0 < q) {r : Fin 4 → ℕ} (hr : Function.Injective r)
    (hr_range : ∀ i, 1 ≤ r i ∧ r i ≤ q)
    (hcop : IsCoprime (deg4NumPoly α β γ) (∏ i : Fin 4, (C (q : ℂ) * X + C (r i : ℂ))))
    (hirr : Irreducible
      (Polynomial.cyclotomic q (IntermediateField.adjoin ℚ ({α, β, γ} : Set ℂ))))
    (hzero : deg4Series α β γ q r = 0) (hρ : ∀ i : Fin 4, ¬ (r i).Coprime q)
    (hno : ∀ e : Fin 4, ∀ p : ℕ, p.Prime → p ∣ q → ∃ j : Fin 4, j ≠ e ∧ ¬ p ∣ r j)
    (htot12 : 1 < (Nat.gcd (Nat.gcd (r 0) (r 1)) q).totient) : False := by
  let A : Fin 4 → ℂ := lagrangePartialFractionCoeff q (fun i ↦ (r i : ℤ)) (deg4NumPoly α β γ)
  obtain ⟨hq1, hS0, hAsum, hAne, hAalg, hAK, hpr⟩ :=
    deg4_lagrange_setup hα hβ hγ hq hr hr_range hcop hirr hzero
  have hr_mem : ∀ i : Fin 4, r i ∈ Finset.Icc 1 q := fun i ↦ Finset.mem_Icc.mpr (hr_range i)
  set d₁₂ : ℕ := Nat.gcd (Nat.gcd (r 0) (r 1)) q
  have hd12_0 : d₁₂ ∣ r 0 := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have hd12_1 : d₁₂ ∣ r 1 := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have hd12_q : d₁₂ ∣ q := Nat.gcd_dvd_right _ _
  have hd12_gt2 : 2 < d₁₂ := by
    have := Nat.gcd_pos_of_pos_right (Nat.gcd (r 0) (r 1)) hq
    by_contra hle; rcases (by omega : d₁₂ = 1 ∨ d₁₂ = 2) with h | h <;>
      rw [h] at htot12 <;> norm_num at htot12
  have hr2_cop : (r 2).Coprime d₁₂ :=
    coprime_of_no_triple_prime hno (by decide) (by decide) (by decide) hd12_0 hd12_1 hd12_q
  have hr3_cop : (r 3).Coprime d₁₂ :=
    coprime_of_no_triple_prime hno (by decide) (by decide) (by decide) hd12_0 hd12_1 hd12_q
  obtain ⟨k, hk_u, hk1, hk_mod⟩ := exists_unit_modEq_div_ne_one hq hd12_q htot12
  have hk_cop : k.Coprime q := (mem_okadaUnits.mp hk_u).2.2
  set r₂' : ℕ := mulInvShift q k (r 2)
  set r₃' : ℕ := mulInvShift q k (r 3)
  have hr2'_mem : r₂' ∈ Finset.Icc 1 q := mulInvShift_mem_Icc hq
  have hr3'_mem : r₃' ∈ Finset.Icc 1 q := mulInvShift_mem_Icc hq
  have hr2_ne : r₂' ≠ r 2 := mulInvShift_ne_self_of_coprime hq hd12_q hr2_cop hk_u hk1 hk_mod
  have hr3_ne : r₃' ≠ r 3 := mulInvShift_ne_self_of_coprime hq hd12_q hr3_cop hk_u hk1 hk_mod
  have hr2'_gcd : r₂'.gcd q = (r 2).gcd q := mulInvShift_gcd_eq hq hk_cop
  have hr3'_gcd : r₃'.gcd q = (r 3).gcd q := mulInvShift_gcd_eq hq hk_cop
  have hT' := periodicHarmonicSum_two_fixed_two_moved_eq_zero hq1 hk_cop hAsum hAalg hAK hirr hS0
    (mulInvShift_eq_self_of_dvd hq hd12_q hd12_0 (hr_mem 0) hk_cop hk_mod)
    (mulInvShift_eq_self_of_dvd hq hd12_q hd12_1 (hr_mem 1) hk_cop hk_mod)
  set g₃₄ : ℕ := Nat.gcd (Nat.gcd (r 2) (r 3)) q
  by_cases hg34_1 : g₃₄ = 1
  · have hcop23 : ((r 2).gcd q).Coprime ((r 3).gcd q) := gcd_coprime_of_gcd_gcd_eq_one hg34_1
    have hg2_gt1 : 1 < (r 2).gcd q := by
      have := Nat.gcd_pos_of_pos_right (r 2) hq; have : (r 2).gcd q ≠ 1 := hρ 2; omega
    have hg3_gt1 : 1 < (r 3).gcd q := by
      have := Nat.gcd_pos_of_pos_right (r 3) hq; have : (r 3).gcd q ≠ 1 := hρ 3; omega
    by_cases hg2_gt2 : 2 < (r 2).gcd q
    · exact false_of_two_pair_coprime_gcd_gt_two hq1 (hr_mem 2) hr2'_mem (hr_mem 3) hr3'_mem
        hr2'_gcd hr3'_gcd hg2_gt2 hcop23 hr3_ne.symm (hAne 3) (hAalg 2) (hAalg 3)
        (hAK 2) (hAK 3) hirr hT'
    · have hg3_gt2 : 2 < (r 3).gcd q := by
        by_contra hle; rw [(by omega : (r 2).gcd q = 2), (by omega : (r 3).gcd q = 2)] at hcop23
        exact absurd hcop23 (by decide)
      rw [← tijdemanPeriodicFun_swap_pairs] at hT'
      exact false_of_two_pair_coprime_gcd_gt_two hq1 (hr_mem 3) hr3'_mem (hr_mem 2) hr2'_mem
        hr3'_gcd hr2'_gcd hg3_gt2 hcop23.symm hr2_ne.symm (hAne 2) (hAalg 3) (hAalg 2)
        (hAK 3) (hAK 2) hirr hT'
  · have hg34_pos : 0 < g₃₄ := Nat.gcd_pos_of_pos_right _ hq
    obtain ⟨p, hp, hpg34⟩ := Nat.exists_prime_and_dvd hg34_1
    have hg34_r2 : g₃₄ ∣ r 2 := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
    have hg34_r3 : g₃₄ ∣ r 3 := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
    have hg34_q : g₃₄ ∣ q := Nat.gcd_dvd_right _ _
    have hp_r2 : p ∣ r 2 := hpg34.trans hg34_r2
    have hp_r3 : p ∣ r 3 := hpg34.trans hg34_r3
    have hp_q : p ∣ q := hpg34.trans hg34_q
    have hp_mem : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp_q, hq.ne'⟩
    have hsum23 := sum_nonUnits_pair_weight_eq_zero hq hr hr_range hp_mem
      (i₀ := 2) (i₁ := 3) (j₀ := 0) (j₁ := 1) (fun i ↦ by fin_cases i <;> simp) (by decide)
      hp_r2 hp_r3
      (not_dvd_of_no_triple_prime hno (by decide) (by decide) (by decide) hp hp_q hp_r2 hp_r3)
      (not_dvd_of_no_triple_prime hno (by decide) (by decide) (by decide) hp hp_q hp_r2 hp_r3)
      (hpr p hp_mem)
    set v : ℚ := okadaWeight q (r 2) p; set u : ℚ := okadaWeight q (r 3) p
    have hv_pos : 0 < v := (okadaWeight_pos_iff (hr_range 2).1 hp_mem).mpr hp_r2
    have hu_pos : 0 < u := (okadaWeight_pos_iff (hr_range 3).1 hp_mem).mpr hp_r3
    set w : ℚ := u / v; have hw_pos : 0 < w := div_pos hu_pos hv_pos
    have hA2_eq : A 2 = -(w : ℂ) * A 3 := by
      have hv_c : (v : ℂ) ≠ 0 := by exact_mod_cast hv_pos.ne'
      rw [show (w : ℂ) = (u : ℂ) / (v : ℂ) from Rat.cast_div u v]
      apply mul_right_cancel₀ hv_c; field_simp [hv_c]; linear_combination hsum23
    have hres_w : (![A 2, -A 2, A 3, -A 3] : Fin 4 → ℂ) =
        fun i ↦ A 3 * (![-(w : ℂ), (w : ℂ), 1, -1] : Fin 4 → ℂ) i := by
      ext i; fin_cases i <;> simp [hA2_eq] <;> ring
    have hTw : periodicHarmonicSum
        (tijdemanPeriodicFun q ![(r 2 : ℤ), (r₂' : ℤ), (r 3 : ℤ), (r₃' : ℤ)]
          ![-(w : ℂ), (w : ℂ), 1, -1]) = 0 :=
      periodicHarmonicSum_scale_residues hq _ (hAne 3) (by simp [Fin.sum_univ_four])
        (by rwa [← hres_w])
    have hg34_r2' : g₃₄ ∣ r₂' :=
      (Nat.dvd_gcd hg34_r2 hg34_q).trans (hr2'_gcd ▸ Nat.gcd_dvd_left r₂' q)
    have hg34_r3' : g₃₄ ∣ r₃' :=
      (Nat.dvd_gcd hg34_r3 hg34_q).trans (hr3'_gcd ▸ Nat.gcd_dvd_left r₃' q)
    set q' : ℕ := q / g₃₄
    have hq'_pos : 0 < q' := Nat.div_pos (Nat.le_of_dvd hq hg34_q) hg34_pos
    have hd12_q' : d₁₂ ∣ q' :=
      (Nat.Coprime.coprime_dvd_right hg34_r2 hr2_cop.symm).dvd_of_dvd_mul_left
        (by rwa [Nat.mul_div_cancel' hg34_q])
    have hq'_gt1 : 1 < q' := lt_of_lt_of_le (by omega : 1 < d₁₂) (Nat.le_of_dvd hq'_pos hd12_q')
    set a : ℕ := r 2 / g₃₄; set b : ℕ := r₂' / g₃₄
    set c : ℕ := r 3 / g₃₄; set e : ℕ := r₃' / g₃₄
    have hgr : ∀ i : Fin 4, g₃₄ ∣ ![r 2, r₂', r 3, r₃'] i := fun i ↦ by fin_cases i <;> assumption
    have hcast_r : (fun i : Fin 4 ↦ ((![r 2, r₂', r 3, r₃'] i : ℕ) : ℤ)) =
        ![(r 2 : ℤ), (r₂' : ℤ), (r 3 : ℤ), (r₃' : ℤ)] := by ext i; fin_cases i <;> rfl
    have hTq' := periodicHarmonicSum_div_gcd_eq_zero hg34_pos hg34_q hq'_pos hgr
      ![-(w : ℂ), (w : ℂ), 1, -1] (by simp [Fin.sum_univ_four]) (by rwa [hcast_r])
    have hcast_q' : (fun i : Fin 4 ↦ ((![r 2, r₂', r 3, r₃'] i / g₃₄ : ℕ) : ℤ)) =
        ![(a : ℤ), (b : ℤ), (c : ℤ), (e : ℤ)] := by ext i; fin_cases i <;> rfl
    rw [hcast_q'] at hTq'
    have hmem_div : ∀ {x : ℕ}, x ∈ Finset.Icc 1 q → g₃₄ ∣ x → x / g₃₄ ∈ Finset.Icc 1 q' :=
      fun {x} hx hgx ↦ Finset.mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hx).1 hgx) hg34_pos,
          Nat.div_le_div_right (Finset.mem_Icc.mp hx).2⟩
    have ha_mem := hmem_div (hr_mem 2) hg34_r2; have hb_mem := hmem_div hr2'_mem hg34_r2'
    have hc_mem := hmem_div (hr_mem 3) hg34_r3; have he_mem := hmem_div hr3'_mem hg34_r3'
    have hab : a ≠ b := div_ne_div_of_dvd hg34_r2 hg34_r2' hr2_ne.symm
    have hce : c ≠ e := div_ne_div_of_dvd hg34_r3 hg34_r3' hr3_ne.symm
    have hac : a ≠ c := div_ne_div_of_dvd hg34_r2 hg34_r3 (hr.ne (by decide))
    have hbe : b ≠ e := div_ne_div_of_dvd hg34_r2' hg34_r3' fun h ↦
      hr.ne (by decide : (2 : Fin 4) ≠ 3)
        ((mulInvShift_eq_iff hq hk_cop (hr_mem 2) (hr_mem 3)).mp h)
    have hr'_inj : Function.Injective (![a, b, c, e] : Fin 4 → ℕ) :=
      four_nodes_injective_of_weighted_eq_zero hq'_gt1 ha_mem hb_mem hc_mem he_mem
        hab hce hac hbe hw_pos hTq'
    have hr'_range : ∀ i : Fin 4, 1 ≤ ![a, b, c, e] i ∧ ![a, b, c, e] i ≤ q' := fun i ↦ by
      fin_cases i <;> exact Finset.mem_Icc.mp ‹_›
    have hb_gcd := div_gcd_eq_of_gcd_eq hg34_pos hg34_q hg34_r2' hg34_r2 hr2'_gcd
    have he_gcd := div_gcd_eq_of_gcd_eq hg34_pos hg34_q hg34_r3' hg34_r3 hr3'_gcd
    have hcop_ac : (a.gcd q').Coprime (c.gcd q') := gcd_coprime_of_gcd_gcd_eq_one <|
      mul_left_cancel₀ hg34_pos.ne' <| by
        rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left, Nat.mul_div_cancel' hg34_r2,
          Nat.mul_div_cancel' hg34_r3, Nat.mul_div_cancel' hg34_q, mul_one]
    obtain ⟨hc_ne, hc_sum, hc_alg, hcK⟩ := weighted_vec_props hw_pos
    have hcast' : (fun i : Fin 4 ↦ ((![a, b, c, e] i : ℕ) : ℤ)) =
        ![(a : ℤ), (b : ℤ), (c : ℤ), (e : ℤ)] := by ext i; fin_cases i <;> rfl
    have hlt4 := linear_coprimeCount_lt_four hq'_pos hr'_inj hr'_range hc_ne hc_sum hc_alg hcK
      (cyclotomic_irreducible_bot hq'_pos) (by rwa [hcast'])
    have hnot_both : ¬ (a.Coprime q' ∧ c.Coprime q') := fun ⟨ha_c, hc_c⟩ ↦ by
      have h4 : coprimeCount q' ![a, b, c, e] = 4 :=
        (coprimeCount_eq_card_iff q' ![a, b, c, e]).mpr fun i ↦ by
          fin_cases i
          · exact ha_c
          · change b.Coprime q'; rwa [Nat.Coprime, hb_gcd]
          · exact hc_c
          · change e.Coprime q'; rwa [Nat.Coprime, he_gcd]
      omega
    by_cases heither : a.Coprime q' ∨ c.Coprime q'
    · exact prop3_4_subcase2ii1 hq hg34_q hr hr_range hno hd12_0 hd12_1 hd12_q' hd12_gt2
        hr2_cop hr3_cop hg34_r2 hg34_r3 rfl rfl hr'_inj hr'_range hb_gcd he_gcd
        hnot_both heither hAsum (hAne 3) hpr hw_pos hA2_eq hTq'
    · push Not at heither
      have ha_gt1 : 1 < a.gcd q' := by
        have := Nat.gcd_pos_of_pos_right a hq'_pos; have : a.gcd q' ≠ 1 := heither.1; omega
      have hc_gt1 : 1 < c.gcd q' := by
        have := Nat.gcd_pos_of_pos_right c hq'_pos; have : c.gcd q' ≠ 1 := heither.2; omega
      have hTq'_neg : periodicHarmonicSum
          (tijdemanPeriodicFun q' ![(a : ℤ), (b : ℤ), (c : ℤ), (e : ℤ)]
            ![-(w : ℂ), -(-(w : ℂ)), 1, -1]) = 0 := by simpa only [neg_neg] using hTq'
      by_cases ha_gt2 : 2 < a.gcd q'
      · exact false_of_two_pair_coprime_gcd_gt_two hq'_gt1 ha_mem hb_mem hc_mem he_mem
          hb_gcd he_gcd ha_gt2 hcop_ac hce one_ne_zero (hc_alg 0) (hc_alg 2) (hcK 0) (hcK 2)
          (cyclotomic_irreducible_bot hq'_pos) hTq'_neg
      · have hc_gt2 : 2 < c.gcd q' := by
          by_contra hle; rw [(by omega : a.gcd q' = 2), (by omega : c.gcd q' = 2)] at hcop_ac
          exact absurd hcop_ac (by decide)
        rw [← tijdemanPeriodicFun_swap_pairs] at hTq'_neg
        exact false_of_two_pair_coprime_gcd_gt_two hq'_gt1 hc_mem he_mem ha_mem hb_mem
          he_gcd hb_gcd hc_gt2 hcop_ac.symm hab (hc_ne 0) (hc_alg 2) (hc_alg 0) (hcK 2) (hcK 0)
          (cyclotomic_irreducible_bot hq'_pos) hTq'_neg

/-! ### Main Theorem -/

/-- If a reduced degree-4 rational series with algebraic quadratic numerator,
`(Finset.univ.gcd s).Coprime q`, and irreducible `q`-th cyclotomic polynomial over `ℚ(α, β, γ)`
vanishes, then at least one denominator shift is coprime to `q` (`coprimeCount q s ≠ 0`). -/
theorem prop3_4_coprimeCount_ne_zero {α β γ : ℂ} (hα : IsAlgebraic ℚ α) (hβ : IsAlgebraic ℚ β)
    (hγ : IsAlgebraic ℚ γ) {q : ℕ} (hq : 0 < q) {s : Fin 4 → ℕ} (hs : Function.Injective s)
    (hs_range : ∀ i, 1 ≤ s i ∧ s i ≤ q) (hgcd : (Finset.univ.gcd s).Coprime q)
    (hcop : IsCoprime (deg4NumPoly α β γ) (∏ i : Fin 4, (C (q : ℂ) * X + C (s i : ℂ))))
    (hirr : Irreducible
      (Polynomial.cyclotomic q (IntermediateField.adjoin ℚ ({α, β, γ} : Set ℂ))))
    (hzero : deg4Series α β γ q s = 0) :
    coprimeCount q s ≠ 0 := by
  intro hρ0
  have hρ : ∀ i : Fin 4, ¬ (s i).Coprime q := (coprimeCount_eq_zero_iff q s).mp hρ0
  by_cases hcase1 : ∃ e : Fin 4, ∃ p : ℕ, p.Prime ∧ p ∣ q ∧ ∀ j : Fin 4, j ≠ e → p ∣ s j
  · obtain ⟨e, p, hp, hpq, hpdvd⟩ := hcase1
    let σ : Equiv.Perm (Fin 4) := Equiv.swap e 3
    have hσ_ne : ∀ i : Fin 4, i ≠ 3 → σ i ≠ e := fun i hi heq ↦ hi <| by
      simpa [σ] using congrArg σ heq
    have hd1 : 1 < Nat.gcd (Nat.gcd ((s ∘ σ) 0) ((s ∘ σ) 1)) (Nat.gcd ((s ∘ σ) 2) q) :=
      lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd
        (Nat.gcd_pos_of_pos_right _ (Nat.gcd_pos_of_pos_right _ hq))
        (Nat.dvd_gcd (Nat.dvd_gcd (hpdvd (σ 0) (hσ_ne 0 (by decide)))
          (hpdvd (σ 1) (hσ_ne 1 (by decide))))
          (Nat.dvd_gcd (hpdvd (σ 2) (hσ_ne 2 (by decide))) hpq)))
    exact prop3_4_case1 hα hβ hγ hq (hs.comp σ.injective) (fun i ↦ hs_range (σ i))
      (gcd_finset_coprime_perm s q σ hgcd) (isCoprime_prod_comp_perm σ hcop) hirr
      (by rw [deg4Series_perm]; exact hzero) hd1
  · push Not at hcase1
    obtain ⟨i, j, hij, htot⟩ := exists_pair_totient_gt_one hα hβ hγ hq hs hs_range hgcd
      hcop hirr hzero hρ
    obtain ⟨σ, hσ0, hσ1⟩ := exists_perm_fin4_pair hij
    have hno' : ∀ e : Fin 4, ∀ p : ℕ, p.Prime → p ∣ q →
        ∃ m : Fin 4, m ≠ e ∧ ¬ p ∣ (s ∘ σ) m := fun e p hp hpq ↦ by
      obtain ⟨m, hme, hnm⟩ := hcase1 (σ e) p hp hpq
      exact ⟨σ.symm m, fun h ↦ hme (by rw [← h, σ.apply_symm_apply]), by simpa using hnm⟩
    exact prop3_4_case2_ordered hα hβ hγ hq (hs.comp σ.injective) (fun k ↦ hs_range (σ k))
      (isCoprime_prod_comp_perm σ hcop) hirr (by rw [deg4Series_perm]; exact hzero)
      (fun k ↦ hρ (σ k)) hno' (by simpa only [Function.comp_apply, hσ0, hσ1] using htot)

end Papers.arxiv_0909_2387
