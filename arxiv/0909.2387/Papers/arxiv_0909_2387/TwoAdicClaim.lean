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
import Mathlib.GroupTheory.OrderOfElement

/-!
# Two-Adic Smooth Series, the Power-of-Two Claim, and Canonical Residues

Two-adic congruence characterizations, closed-form evaluations of `q`-smooth reciprocal series,
the nonvanishing power-of-two claim, and canonical Lagrange partial-fraction residue evaluations
for Pingzhi Yuan and Juan Li's paper *On the transcendence of some infinite sums*.

## Main declarations

- `Papers.arxiv_0909_2387.sum_okadaNonUnits_pair_mul`,
  `Papers.arxiv_0909_2387.okadaSmoothPartialSum_two_nonUnits`: reduction of non-unit sums and
  `okadaSmoothPartialSum` to two non-unit shifts.
- `Papers.arxiv_0909_2387.oddTwoOrder`,
  `Papers.arxiv_0909_2387.pow_two_congr_iff_of_two_mul_odd`,
  `Papers.arxiv_0909_2387.tsum_inv_pow_two_zmod_eq_of_least`,
  `Papers.arxiv_0909_2387.tsum_inv_pow_two_zmod_eq_zero_of_forall_not`: multiplicative order of
  `2` modulo the odd part of `q` and geometric-series evaluation of `q`-smooth reciprocal sums.
- `Papers.arxiv_0909_2387.prop3_2_claim_two_pow_mul_ne_zero`,
  `Papers.arxiv_0909_2387.okadaSmoothPartialSum_pair_pow_two`: the power-of-two nonvanishing
  claim under `2 ‖ q` and the two-non-unit linear relation from `okadaSmoothPartialSum`.
- `Papers.arxiv_0909_2387.eq_C_mul_of_lagrangePartialFractionCoeff_eq`,
  `Papers.arxiv_0909_2387.lagrangeCoeff_q6_of_range`,
  `Papers.arxiv_0909_2387.lagrangeCoeff_q4_of_range`: polynomial proportionality from Lagrange
  coefficients and explicit residue formulas for the `q = 6` and `q = 4` families.

## Source correspondence

- `arXiv:0909.2387`, Section 3, Claim (lines 526–551): `prop3_2_claim_two_pow_mul_ne_zero`,
  `pow_two_congr_iff_of_two_mul_odd`, `tsum_inv_pow_two_zmod_eq_of_least`, and
  `tsum_inv_pow_two_zmod_eq_zero_of_forall_not`.
- `arXiv:0909.2387`, Section 3, smooth-series linear systems and partial-fraction residue
  matching (lines 570–600 and 615–629): `okadaSmoothPartialSum_two_nonUnits`,
  `okadaSmoothPartialSum_pair_pow_two`, `eq_C_mul_of_lagrangePartialFractionCoeff_eq`,
  `lagrangeCoeff_q6_of_range`, and `lagrangeCoeff_q4_of_range`.
-/

public section

namespace Papers.arxiv_0909_2387

open Polynomial PaperLib.NumberTheory

/-! ### Two-Non-Unit Reduction of `okadaSmoothPartialSum` -/

private lemma okadaSmoothPartialSum_eq_add_sum_nonUnits {q : ℕ} (hq : 0 < q) {f : ℕ → ℂ}
    (hper : ∀ n, f (n + q) = f n) {a : ℕ} (ha : a ∈ okadaUnits q) :
    okadaSmoothPartialSum q f a =
      f a + ∑ x ∈ okadaNonUnits q, f x * (okadaCoeff q x a : ℂ) := by
  have h := okadaSmoothSeries_eq_add_sum_nonUnits hq hper ha (s := 1) (by norm_num)
  simpa only [okadaSmoothSeries_one, okadaSeriesFactor_one] using h

/-- For an injective 4-tuple `r` of shifts in `{1, ..., q}` whose first two entries lie in
`okadaNonUnits q` and whose last two entries lie in `okadaUnits q`, any weighted sum of
`tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) A` over `okadaNonUnits q` reduces to the pair of terms
at `r 0` and `r 1`. -/
theorem sum_okadaNonUnits_pair_mul {q : ℕ} (hq : 0 < q) {r : Fin 4 → ℕ}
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

/-- Decomposition of `okadaSmoothPartialSum q f a` at a unit residue `a ∈ okadaUnits q` when `r`
has two non-unit shifts `r 0, r 1 ∈ okadaNonUnits q` and two unit shifts
`r 2, r 3 ∈ okadaUnits q`, expressing the non-unit coefficients as `q`-smooth reciprocal series
in residue classes modulo `q`. -/
theorem okadaSmoothPartialSum_two_nonUnits {q : ℕ} (hq : 0 < q) {r : Fin 4 → ℕ}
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

/-! ### Two-Adic Order, Smooth Reciprocal Series, and the Power-of-Two Claim -/

/-- Two integers in `{1, ..., q}` that are congruent modulo `q` are equal. -/
theorem eq_of_modEq_Icc {q x y : ℕ} (hx : 1 ≤ x ∧ x ≤ q) (hy : 1 ≤ y ∧ y ≤ q)
    (hmod : x ≡ y [MOD q]) : x = y := by
  have hm : x % q = y % q := hmod
  rcases eq_or_lt_of_le hx.2 with hxq | hxlt <;>
    rcases eq_or_lt_of_le hy.2 with hyq | hylt
  · omega
  · rw [hxq, Nat.mod_self, Nat.mod_eq_of_lt hylt] at hm; omega
  · rw [hyq, Nat.mod_self, Nat.mod_eq_of_lt hxlt] at hm; omega
  · rwa [Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt hylt] at hm

/-- When `2 ∣ q`, `2 ∣ x`, and every prime dividing both `x` and `q` is `2`, any `q`-smooth `m`
with `c * m ≡ x [MOD q]` (`c` coprime to `q`) is a positive power of `2`. -/
private lemma exists_pos_pow_two_of_zmod_eq {q c x m : ℕ} (hq2 : 2 ∣ q) (hc : c.Coprime q)
    (hx2 : 2 ∣ x) (hp2 : ∀ p : ℕ, p.Prime → p ∣ x → p ∣ q → p = 2)
    (hm : m ∈ Nat.factoredNumbers q.primeFactors)
    (hcong : ((c * m : ℕ) : ZMod q) = (x : ZMod q)) :
    ∃ k : ℕ, 1 ≤ k ∧ m = 2 ^ k := by
  have hm0 : m ≠ 0 := Nat.ne_zero_of_mem_factoredNumbers hm
  have hmod : c * m ≡ x [MOD q] := (ZMod.natCast_eq_natCast_iff _ _ q).mp hcong
  have hsub : m.primeFactors ⊆ {2} := fun p hp ↦ by
    rcases Nat.mem_primeFactors.mp hp with ⟨hp_pr, hpm, _⟩
    have hpq : p ∣ q :=
      (Nat.mem_primeFactors.mp (Nat.primeFactors_subset_of_mem_factoredNumbers hm hp)).2.1
    exact Finset.mem_singleton.mpr (hp2 p hp_pr
      (((Nat.ModEq.of_dvd hpq hmod).dvd_iff dvd_rfl).mp (dvd_mul_of_dvd_right hpm c)) hpq)
  have hm_eq : m = 2 ^ m.factorization 2 := by
    refine Nat.dvd_antisymm ?_ (Nat.ordProj_dvd m 2)
    rw [← Nat.factorization_le_iff_dvd hm0 (by positivity)]
    intro p
    by_cases hp2_eq : p = 2
    · subst hp2_eq
      rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply,
        Nat.Prime.factorization_self Nat.prime_two, smul_eq_mul, mul_one]
    · have hp_not : p ∉ m.primeFactors :=
        fun hp_in ↦ hp2_eq (Finset.mem_singleton.mp (hsub hp_in))
      have hm_p0 : m.factorization p = 0 := by
        by_contra hne
        exact hp_not (Nat.mem_primeFactors.mpr
          ⟨Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hne),
            Nat.dvd_of_factorization_pos hne, hm0⟩)
      rw [hm_p0]; exact Nat.zero_le _
  refine ⟨m.factorization 2, ?_, hm_eq⟩
  by_contra hk0
  have hk_zero : m.factorization 2 = 0 := by omega
  rw [hk_zero, pow_zero] at hm_eq
  rw [hm_eq, mul_one] at hmod
  exact Nat.prime_two.not_dvd_one
    (hc.gcd_eq_one ▸ Nat.dvd_gcd (((Nat.ModEq.of_dvd hq2 hmod).dvd_iff dvd_rfl).mpr hx2) hq2)

/-- Multiplicative order of `2` in `(ZMod Q)ˣ` for an odd integer `Q`. -/
noncomputable def oddTwoOrder (Q : ℕ) (hQ : ¬ 2 ∣ Q) : ℕ :=
  orderOf (ZMod.unitOfCoprime 2 (Nat.prime_two.coprime_iff_not_dvd.mpr hQ))

/-- Definitional unfolding of `oddTwoOrder`. -/
theorem oddTwoOrder_def (Q : ℕ) (hQ : ¬ 2 ∣ Q) :
    oddTwoOrder Q hQ =
      orderOf (ZMod.unitOfCoprime 2 (Nat.prime_two.coprime_iff_not_dvd.mpr hQ)) := by rfl

/-- For a positive odd integer `Q`, the multiplicative order `oddTwoOrder Q hQ` is positive. -/
theorem oddTwoOrder_pos {Q : ℕ} (hQ_pos : 0 < Q) (hQ : ¬ 2 ∣ Q) :
    0 < oddTwoOrder Q hQ := by
  have : NeZero Q := ⟨hQ_pos.ne'⟩
  rw [oddTwoOrder_def]
  exact orderOf_pos (ZMod.unitOfCoprime 2 (Nat.prime_two.coprime_iff_not_dvd.mpr hQ))

/-- For a positive odd integer `Q`, `2 ^ t ≡ 1 [MOD Q]` holds if and only if `oddTwoOrder Q hQ`
divides `t`. -/
theorem two_pow_modEq_one_iff_oddTwoOrder_dvd {Q : ℕ} (hQ_pos : 0 < Q) (hQ : ¬ 2 ∣ Q)
    (t : ℕ) : 2 ^ t ≡ 1 [MOD Q] ↔ oddTwoOrder Q hQ ∣ t := by
  have : NeZero Q := ⟨hQ_pos.ne'⟩
  let u2 : (ZMod Q)ˣ := ZMod.unitOfCoprime 2 (Nat.prime_two.coprime_iff_not_dvd.mpr hQ)
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hu2 : ((u2 ^ t : (ZMod Q)ˣ) : ZMod Q) = (2 : ZMod Q) ^ t := by
    rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Nat.cast_ofNat]
  rw [← hu2, Units.val_eq_one, oddTwoOrder_def, orderOf_dvd_iff_pow_eq_one]

/-- For a positive odd integer `Q`, `2 ^ a ≡ 2 ^ b [MOD Q]` holds if and only if `a` and `b` are
congruent modulo `oddTwoOrder Q hQ`. -/
theorem two_pow_modEq_two_pow_iff {Q : ℕ} (hQ_pos : 0 < Q) (hQ : ¬ 2 ∣ Q) (a b : ℕ) :
    2 ^ a ≡ 2 ^ b [MOD Q] ↔ a ≡ b [MOD oddTwoOrder Q hQ] := by
  have hstep : ∀ {u v : ℕ}, u ≤ v → (2 ^ u ≡ 2 ^ v [MOD Q] ↔ u ≡ v [MOD oddTwoOrder Q hQ]) :=
    fun {u v} huv ↦ by
      have hcop : (2 ^ u).Coprime Q := (Nat.prime_two.coprime_iff_not_dvd.mpr hQ).pow_left u
      constructor
      · intro hmod
        have hd : 2 ^ (v - u) * 2 ^ u ≡ 1 * 2 ^ u [MOD Q] := by
          rw [← pow_add, Nat.sub_add_cancel huv, one_mul]; exact hmod.symm
        exact (Nat.modEq_iff_dvd' huv).mpr ((two_pow_modEq_one_iff_oddTwoOrder_dvd hQ_pos hQ _).mp
          (Nat.ModEq.cancel_right_of_coprime hcop.symm hd))
      · intro hmod
        have hm := ((two_pow_modEq_one_iff_oddTwoOrder_dvd hQ_pos hQ (v - u)).mpr
          ((Nat.modEq_iff_dvd' huv).mp hmod)).mul_right (2 ^ u)
        rw [← pow_add, Nat.sub_add_cancel huv, one_mul] at hm; exact hm.symm
  rcases le_total a b with hab | hba
  · exact hstep hab
  · exact ⟨fun h ↦ ((hstep hba).mp h.symm).symm, fun h ↦ ((hstep hba).mpr h.symm).symm⟩

/-- Given `q = 2 ^ α * Q` with `1 ≤ α`, `0 < Q` odd, `c` coprime to `q`, `x ≠ 0`, and a reference
solution `c * 2 ^ k₀ ≡ x [MOD q]`, an exponent `k` satisfies `c * 2 ^ k ≡ x [MOD q]` if and only
if either `α ≤ x.factorization 2`, `α ≤ k`, and `k ≡ k₀ [MOD oddTwoOrder Q hQ_odd]`, or
`x.factorization 2 < α` and `k = k₀`. -/
theorem pow_two_congr_iff_of_two_mul_odd {q α Q c x k₀ k : ℕ}
    (hq_eq : q = 2 ^ α * Q) (hα : 1 ≤ α) (hQ_pos : 0 < Q) (hQ_odd : ¬ 2 ∣ Q)
    (hc : c.Coprime q) (hx_ne : x ≠ 0) (hsol₀ : c * 2 ^ k₀ ≡ x [MOD q]) :
    (c * 2 ^ k ≡ x [MOD q]) ↔
      (if α ≤ x.factorization 2 then α ≤ k ∧ k ≡ k₀ [MOD oddTwoOrder Q hQ_odd] else k = k₀) := by
  have h2_cop_Q : (2 ^ α).Coprime Q := (Nat.prime_two.coprime_iff_not_dvd.mpr hQ_odd).pow_left α
  have hc_odd : ¬ 2 ∣ c := fun h2c ↦ Nat.prime_two.not_dvd_one
    (hc.gcd_eq_one ▸ Nat.dvd_gcd h2c (hq_eq ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) Q))
  have hc_cop_Q : c.Coprime Q := Nat.Coprime.coprime_dvd_right (hq_eq ▸ dvd_mul_left Q _) hc
  have hmod_iff : ∀ m : ℕ, c * 2 ^ m ≡ x [MOD q] ↔
      c * 2 ^ m ≡ x [MOD 2 ^ α] ∧ c * 2 ^ m ≡ x [MOD Q] := fun m ↦ by
    rw [hq_eq, ← Nat.modEq_and_modEq_iff_modEq_mul h2_cop_Q]
  obtain ⟨h2_k₀, hQ_k₀⟩ := (hmod_iff k₀).mp hsol₀
  by_cases hge : α ≤ x.factorization 2
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hge h]
    have h2α_x : 2 ^ α ∣ x := (Nat.prime_two.pow_dvd_iff_le_factorization hx_ne).mpr hge
    have hc_cop_2α : (2 ^ α).Coprime c :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr hc_odd).pow_left α
    refine ⟨fun hsol ↦ ?_, fun ⟨hk_ge, hk_mod⟩ ↦ ?_⟩
    · obtain ⟨h2_k, hQ_k⟩ := (hmod_iff k).mp hsol
      have hk_ge : α ≤ k := (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp
        (hc_cop_2α.dvd_of_dvd_mul_left ((h2_k.dvd_iff dvd_rfl).mpr h2α_x))
      exact ⟨hk_ge, (two_pow_modEq_two_pow_iff hQ_pos hQ_odd k k₀).mp
        (Nat.ModEq.cancel_left_of_coprime hc_cop_Q.symm (hQ_k.trans hQ_k₀.symm))⟩
    · rw [hmod_iff]
      have h2_k : c * 2 ^ k ≡ x [MOD 2 ^ α] :=
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 hk_ge) c)).trans
          (Nat.modEq_zero_iff_dvd.mpr h2α_x).symm
      exact ⟨h2_k, (((two_pow_modEq_two_pow_iff hQ_pos hQ_odd k k₀).mpr hk_mod).mul_left c).trans
        hQ_k₀⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hge]
    have hlt : x.factorization 2 < α := not_le.mp hge
    set l := x.factorization 2
    have hc_cop_2l : (2 ^ l).Coprime c :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr hc_odd).pow_left l
    have heq_l : ∀ {m : ℕ}, c * 2 ^ m ≡ x [MOD 2 ^ α] → m = l := fun {m} hm_mod ↦ by
      have hge_l : l ≤ m := (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp
        (hc_cop_2l.dvd_of_dvd_mul_left
          (((hm_mod.of_dvd (Nat.pow_dvd_pow 2 hlt.le)).dvd_iff dvd_rfl).mpr
            (Nat.ordProj_dvd x 2)))
      have hlt_l1 : m < l + 1 := by
        by_contra hge1
        have hd_x : 2 ^ (l + 1) ∣ x :=
          ((hm_mod.of_dvd (Nat.pow_dvd_pow 2 hlt)).dvd_iff dvd_rfl).mp
            (dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (not_lt.mp hge1)) c)
        have := (Nat.prime_two.pow_dvd_iff_le_factorization hx_ne).mp hd_x
        omega
      omega
    exact ⟨fun hsol ↦ (heq_l ((hmod_iff k).mp hsol).1).trans (heq_l h2_k₀).symm,
      fun hkk₀ ↦ hkk₀ ▸ hsol₀⟩

/-- Closed-form evaluation of the `q`-smooth reciprocal series over `m` with `c * m ≡ x [MOD q]`
when `q = 2 ^ α * Q` (`1 ≤ α`, `Q > 0` odd), `c` is coprime to `q`, `2 ∣ x` (`x ≠ 0`) with `2` the
unique common prime factor of `x` and `q`, and `k₀` is the least positive solution to
`c * 2 ^ k ≡ x [MOD q]`. -/
theorem tsum_inv_pow_two_zmod_eq_of_least {q α Q c x k₀ : ℕ}
    (hq_eq : q = 2 ^ α * Q) (hα : 1 ≤ α) (hQ_pos : 0 < Q) (hQ_odd : ¬ 2 ∣ Q)
    (hc : c.Coprime q) (hx2 : 2 ∣ x) (hx_ne : x ≠ 0)
    (hp2 : ∀ p : ℕ, p.Prime → p ∣ x → p ∣ q → p = 2)
    (hsol₀ : c * 2 ^ k₀ ≡ x [MOD q])
    (hmin₀ : ∀ k : ℕ, 1 ≤ k → c * 2 ^ k ≡ x [MOD q] → k₀ ≤ k) :
    (∑' m : {m : ℕ // m ∈ Nat.factoredNumbers q.primeFactors ∧
        ((c * m : ℕ) : ZMod q) = (x : ZMod q)}, (m.1 : ℂ)⁻¹) =
      if α ≤ x.factorization 2 then
        ((2 : ℂ) ^ k₀)⁻¹ * (1 - ((2 : ℂ) ^ oddTwoOrder Q hQ_odd)⁻¹)⁻¹
      else ((2 : ℂ) ^ k₀)⁻¹ := by
  have hq_pos : 0 < q := by rw [hq_eq]; positivity
  have hq2 : 2 ∣ q := hq_eq ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) Q
  have h2_mem : 2 ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hq2, hq_pos.ne'⟩
  have hpow2_mem : ∀ k : ℕ, 2 ^ k ∈ Nat.factoredNumbers q.primeFactors := fun k ↦
    Nat.mem_factoredNumbers_of_primeFactors_subset (by positivity) fun p hp ↦ by
      rcases Nat.mem_primeFactors.mp hp with ⟨hp_pr, hpk, _⟩
      exact ((Nat.prime_dvd_prime_iff_eq hp_pr Nat.prime_two).mp
        (hp_pr.dvd_of_dvd_pow hpk)) ▸ h2_mem
  let SubM := {m : ℕ // m ∈ Nat.factoredNumbers q.primeFactors ∧
    ((c * m : ℕ) : ZMod q) = (x : ZMod q)}
  by_cases hge : α ≤ x.factorization 2
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hge h]
    let u₀ := oddTwoOrder Q hQ_odd
    have hu₀_pos : 0 < u₀ := oddTwoOrder_pos hQ_pos hQ_odd
    have hk₀_ge : α ≤ k₀ := by
      have hiff := pow_two_congr_iff_of_two_mul_odd (k := k₀) hq_eq hα hQ_pos hQ_odd hc hx_ne
        hsol₀
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hge h] at hiff
      exact (hiff.mp hsol₀).1
    let e : ℕ ≃ SubM :=
      { toFun := fun t ↦ ⟨2 ^ (k₀ + t * u₀), hpow2_mem _, by
          rw [ZMod.natCast_eq_natCast_iff]
          have hiff := pow_two_congr_iff_of_two_mul_odd (k := k₀ + t * u₀)
            hq_eq hα hQ_pos hQ_odd hc hx_ne hsol₀
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hge h] at hiff
          refine hiff.mpr ⟨by omega, ?_⟩
          have hadd := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left u₀ t)).add_left k₀
          rwa [add_zero] at hadd⟩
        invFun := fun ⟨m, _, _⟩ ↦ (m.factorization 2 - k₀) / u₀
        left_inv := fun t ↦ by
          dsimp only
          rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, Nat.Prime.factorization_self
            Nat.prime_two, smul_eq_mul, mul_one, Nat.add_sub_cancel_left,
            Nat.mul_div_cancel _ hu₀_pos]
        right_inv := fun ⟨m, hm, hcong⟩ ↦ by
          obtain ⟨k, hk1, hmk⟩ := exists_pos_pow_two_of_zmod_eq hq2 hc hx2 hp2 hm hcong
          have hsol_k : c * 2 ^ k ≡ x [MOD q] :=
            (ZMod.natCast_eq_natCast_iff _ _ q).mp (hmk ▸ hcong)
          have hle_k : k₀ ≤ k := hmin₀ k hk1 hsol_k
          have hiff := pow_two_congr_iff_of_two_mul_odd (k := k) hq_eq hα hQ_pos hQ_odd hc hx_ne
            hsol₀
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hge h] at hiff
          have hu₀_dvd : u₀ ∣ k - k₀ := (Nat.modEq_iff_dvd' hle_k).mp (hiff.mp hsol_k).2.symm
          ext1; dsimp only
          rw [hmk, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply,
            Nat.Prime.factorization_self Nat.prime_two, smul_eq_mul, mul_one,
            Nat.div_mul_cancel hu₀_dvd, Nat.add_sub_of_le hle_k] }
    rw [← e.tsum_eq]
    have hterm : (fun t : ℕ ↦ ((e t).1 : ℂ)⁻¹) =
        fun t : ℕ ↦ ((2 : ℂ) ^ k₀)⁻¹ * (((2 : ℂ) ^ u₀)⁻¹) ^ t := by
      ext t
      change (((2 ^ (k₀ + t * u₀) : ℕ) : ℂ))⁻¹ = ((2 : ℂ) ^ k₀)⁻¹ * (((2 : ℂ) ^ u₀)⁻¹) ^ t
      rw [mul_comm t u₀, Nat.cast_pow, Nat.cast_ofNat, pow_add, pow_mul, mul_inv, inv_pow]
    rw [hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one]
    rw [norm_inv, norm_pow, Complex.norm_ofNat]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) hu₀_pos.ne')
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hge]
    let e : Unit ≃ SubM :=
      { toFun := fun _ ↦ ⟨2 ^ k₀, hpow2_mem k₀, (ZMod.natCast_eq_natCast_iff _ _ q).mpr hsol₀⟩
        invFun := fun _ ↦ ()
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨m, hm, hcong⟩ ↦ by
          obtain ⟨k, _, hmk⟩ := exists_pos_pow_two_of_zmod_eq hq2 hc hx2 hp2 hm hcong
          have hiff := pow_two_congr_iff_of_two_mul_odd (k := k) hq_eq hα hQ_pos hQ_odd hc hx_ne
            hsol₀
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hge] at hiff
          have hk_eq : k = k₀ := hiff.mp ((ZMod.natCast_eq_natCast_iff _ _ q).mp (hmk ▸ hcong))
          ext1; dsimp only; rw [hmk, hk_eq] }
    rw [← e.tsum_eq, tsum_fintype, Fintype.sum_unique]
    change (((2 ^ k₀ : ℕ) : ℂ))⁻¹ = ((2 : ℂ) ^ k₀)⁻¹
    rw [Nat.cast_pow, Nat.cast_ofNat]

/-- When `2 ∣ q`, `c` is coprime to `q`, `2 ∣ x` with `2` the unique common prime factor of `x`
and `q`, and no positive integer `k` satisfies `c * 2 ^ k ≡ x [MOD q]`, the `q`-smooth reciprocal
series over `c * m ≡ x [MOD q]` vanishes. -/
theorem tsum_inv_pow_two_zmod_eq_zero_of_forall_not {q c x : ℕ} (hq2 : 2 ∣ q)
    (hc : c.Coprime q) (hx2 : 2 ∣ x) (hp2 : ∀ p : ℕ, p.Prime → p ∣ x → p ∣ q → p = 2)
    (hnone : ∀ k : ℕ, 1 ≤ k → ¬ c * 2 ^ k ≡ x [MOD q]) :
    (∑' m : {m : ℕ // m ∈ Nat.factoredNumbers q.primeFactors ∧
        ((c * m : ℕ) : ZMod q) = (x : ZMod q)}, (m.1 : ℂ)⁻¹) = 0 := by
  have : IsEmpty {m : ℕ // m ∈ Nat.factoredNumbers q.primeFactors ∧
      ((c * m : ℕ) : ZMod q) = (x : ZMod q)} := ⟨fun ⟨m, hm, hcong⟩ ↦ by
    obtain ⟨k, hk1, hmk⟩ := exists_pos_pow_two_of_zmod_eq hq2 hc hx2 hp2 hm hcong
    exact hnone k hk1 ((ZMod.natCast_eq_natCast_iff _ _ q).mp (hmk ▸ hcong))⟩
  simp

/-- Under `2 ∣ q`, `¬ 4 ∣ q`, two even non-unit shifts `r 0, r 1 ∈ okadaNonUnits q` whose only
common prime factor with `q` is `2`, two unit shifts `r 2, r 3 ∈ okadaUnits q`, vanishing sum
`f (r 0) + f (r 1) = 0`, and `okadaSmoothPartialSum q f c = 0` at `c ∈ okadaUnits q`, if
`r 0 ≡ 2 ^ k * c [MOD q]` for some `k ≥ 1`, then `f c ≠ 0` for the associated Tijdeman periodic
function `f`. -/
theorem prop3_2_claim_two_pow_mul_ne_zero {q : ℕ} (hq : 0 < q) (hq2 : 2 ∣ q) (hq4 : ¬ 4 ∣ q)
    {r : Fin 4 → ℕ} (hr : Function.Injective r) (hr_range : ∀ i, 1 ≤ r i ∧ r i ≤ q)
    {P : Polynomial ℂ} (hcop : IsCoprime P (∏ i : Fin 4, (C (q : ℂ) * X + C (r i : ℂ))))
    (hr0 : r 0 ∈ okadaNonUnits q) (hr1 : r 1 ∈ okadaNonUnits q)
    (hr2 : r 2 ∈ okadaUnits q) (hr3 : r 3 ∈ okadaUnits q)
    (h2_r0 : 2 ∣ r 0) (h2_r1 : 2 ∣ r 1)
    (hp2_0 : ∀ p : ℕ, p.Prime → p ∣ r 0 → p ∣ q → p = 2)
    (hp2_1 : ∀ p : ℕ, p.Prime → p ∣ r 1 → p ∣ q → p = 2)
    (hf01 : tijdemanPeriodicFun q (fun i ↦ (r i : ℤ))
        (lagrangePartialFractionCoeff q (fun i ↦ (r i : ℤ)) P) (r 0) +
      tijdemanPeriodicFun q (fun i ↦ (r i : ℤ))
        (lagrangePartialFractionCoeff q (fun i ↦ (r i : ℤ)) P) (r 1) = 0)
    {c : ℕ} (hc : c ∈ okadaUnits q)
    (hSc : okadaSmoothPartialSum q
      (tijdemanPeriodicFun q (fun i ↦ (r i : ℤ))
        (lagrangePartialFractionCoeff q (fun i ↦ (r i : ℤ)) P)) c = 0)
    {k : ℕ} (hk : 1 ≤ k) (hcong_k : r 0 ≡ 2 ^ k * c [MOD q]) :
    tijdemanPeriodicFun q (fun i ↦ (r i : ℤ))
      (lagrangePartialFractionCoeff q (fun i ↦ (r i : ℤ)) P) c ≠ 0 := by
  classical
  set A := lagrangePartialFractionCoeff q (fun i ↦ (r i : ℤ)) P
  set f := tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) A
  intro hfc0
  let Q := q / 2
  have hq_eq : q = 2 ^ 1 * Q := by rw [pow_one, Nat.mul_div_cancel' hq2]
  have hQ_pos : 0 < Q := Nat.div_pos (Nat.le_of_dvd hq hq2) (by norm_num)
  have hQ_odd : ¬ 2 ∣ Q := fun ⟨t, ht⟩ ↦ hq4 ⟨t, by rw [hq_eq, pow_one, ht]; ring⟩
  have hc_cop : c.Coprime q := (mem_okadaUnits.mp hc).2.2
  have hex0 : ∃ m : ℕ, 1 ≤ m ∧ c * 2 ^ m ≡ r 0 [MOD q] :=
    ⟨k, hk, by simpa [mul_comm] using hcong_k.symm⟩
  set k₀ := Nat.find hex0
  obtain ⟨_, hsol₀⟩ := Nat.find_spec hex0
  have hr0_ne : r 0 ≠ 0 := by have := (hr_range 0).1; omega
  have hr1_ne : r 1 ≠ 0 := by have := (hr_range 1).1; omega
  have hge0 : 1 ≤ (r 0).factorization 2 :=
    Nat.Prime.factorization_pos_of_dvd Nat.prime_two hr0_ne h2_r0
  have htsum0 := tsum_inv_pow_two_zmod_eq_of_least hq_eq le_rfl hQ_pos hQ_odd hc_cop h2_r0
    hr0_ne hp2_0 hsol₀ (fun m hm hsm ↦ Nat.find_min' hex0 ⟨hm, hsm⟩)
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hge0 h] at htsum0
  have hdecomp := okadaSmoothPartialSum_two_nonUnits hq hr hr_range hr0 hr1 hr2 hr3 (A := A) hc
  change okadaSmoothPartialSum q f c = f c + f (r 0) * _ + f (r 1) * _ at hdecomp
  rw [hSc, hfc0, zero_add, htsum0] at hdecomp
  let u₀ := oddTwoOrder Q hQ_odd
  have hu₀_pos : 0 < u₀ := oddTwoOrder_pos hQ_pos hQ_odd
  have hgeom_ne : (1 - ((2 : ℂ) ^ u₀)⁻¹)⁻¹ ≠ 0 := inv_ne_zero fun hsub ↦ by
    have hpow1 : ((2 : ℂ) ^ u₀)⁻¹ = 1 := (sub_eq_zero.mp hsub).symm
    have hnorm : ‖((2 : ℂ) ^ u₀)⁻¹‖ < 1 := by
      rw [norm_inv, norm_pow, Complex.norm_ofNat]
      exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) hu₀_pos.ne')
    rw [hpow1, norm_one] at hnorm; exact lt_irrefl 1 hnorm
  have hf0_ne : f (r 0) ≠ 0 := tijdemanPeriodicFun_nat_apply_ne_zero_of_isCoprime hq hr hr_range
    hcop 0
  by_cases hex1 : ∃ m : ℕ, 1 ≤ m ∧ c * 2 ^ m ≡ r 1 [MOD q]
  · set l := Nat.find hex1
    obtain ⟨_, hsol₁⟩ := Nat.find_spec hex1
    have hge1 : 1 ≤ (r 1).factorization 2 :=
      Nat.Prime.factorization_pos_of_dvd Nat.prime_two hr1_ne h2_r1
    have htsum1 := tsum_inv_pow_two_zmod_eq_of_least hq_eq le_rfl hQ_pos hQ_odd hc_cop h2_r1
      hr1_ne hp2_1 hsol₁ (fun m hm hsm ↦ Nat.find_min' hex1 ⟨hm, hsm⟩)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hge1 h] at htsum1
    rw [htsum1, eq_neg_of_add_eq_zero_right hf01] at hdecomp
    have hprod0 : f (r 0) * (1 - ((2 : ℂ) ^ u₀)⁻¹)⁻¹ *
        (((2 : ℂ) ^ k₀)⁻¹ - ((2 : ℂ) ^ l)⁻¹) = 0 := by linear_combination -hdecomp
    have hdiff0 := (mul_eq_zero.mp hprod0).resolve_left (mul_ne_zero hf0_ne hgeom_ne)
    have hpow_eqN : 2 ^ k₀ = 2 ^ l := by
      exact_mod_cast (inv_injective (sub_eq_zero.mp hdiff0) : (2 : ℂ) ^ k₀ = (2 : ℂ) ^ l)
    have hsol₁' : c * 2 ^ k₀ ≡ r 1 [MOD q] :=
      Nat.pow_right_injective (by norm_num) hpow_eqN ▸ hsol₁
    exact absurd (hr (eq_of_modEq_Icc (hr_range 0) (hr_range 1) (hsol₀.symm.trans hsol₁')))
      (by decide)
  · push Not at hex1
    rw [tsum_inv_pow_two_zmod_eq_zero_of_forall_not hq2 hc_cop h2_r1 hp2_1 hex1, mul_zero,
      add_zero] at hdecomp
    exact mul_ne_zero hf0_ne (mul_ne_zero (inv_ne_zero (pow_ne_zero k₀ (by norm_num))) hgeom_ne)
      hdecomp.symm

/-- Explicit linear relation among `f a`, `f (r 0)`, and `f (r 1)` obtained from
`okadaSmoothPartialSum q f a = 0` when `q = 2 ^ α * Q` (`1 ≤ α`, `Q > 0` odd), `r 0, r 1` are even
non-units sharing only the prime `2` with `q`, `a ∈ okadaUnits q`, and `k₀, k₁` are the least
positive exponents solving `a * 2 ^ k ≡ r 0 [MOD q]` and `a * 2 ^ k ≡ r 1 [MOD q]`. -/
theorem okadaSmoothPartialSum_pair_pow_two {q α Q a : ℕ}
    (hq_eq : q = 2 ^ α * Q) (hα : 1 ≤ α) (hQ_pos : 0 < Q) (hQ_odd : ¬ 2 ∣ Q)
    {r : Fin 4 → ℕ} (hr : Function.Injective r) (hr_range : ∀ i, 1 ≤ r i ∧ r i ≤ q)
    (hr0 : r 0 ∈ okadaNonUnits q) (hr1 : r 1 ∈ okadaNonUnits q)
    (hr2 : r 2 ∈ okadaUnits q) (hr3 : r 3 ∈ okadaUnits q)
    (h2_r0 : 2 ∣ r 0) (h2_r1 : 2 ∣ r 1)
    (hp2_0 : ∀ p : ℕ, p.Prime → p ∣ r 0 → p ∣ q → p = 2)
    (hp2_1 : ∀ p : ℕ, p.Prime → p ∣ r 1 → p ∣ q → p = 2)
    {A : Fin 4 → ℂ} {k₀ k₁ : ℕ} (ha : a ∈ okadaUnits q)
    (hSa : okadaSmoothPartialSum q (tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) A) a = 0)
    (hsol₀ : a * 2 ^ k₀ ≡ r 0 [MOD q])
    (hmin₀ : ∀ k : ℕ, 1 ≤ k → a * 2 ^ k ≡ r 0 [MOD q] → k₀ ≤ k)
    (hsol₁ : a * 2 ^ k₁ ≡ r 1 [MOD q])
    (hmin₁ : ∀ k : ℕ, 1 ≤ k → a * 2 ^ k ≡ r 1 [MOD q] → k₁ ≤ k) :
    let f := tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) A
    let u₀ := oddTwoOrder Q hQ_odd
    f a +
      f (r 0) * (if α ≤ (r 0).factorization 2 then
        ((2 : ℂ) ^ k₀)⁻¹ * (1 - ((2 : ℂ) ^ u₀)⁻¹)⁻¹ else ((2 : ℂ) ^ k₀)⁻¹) +
      f (r 1) * (if α ≤ (r 1).factorization 2 then
        ((2 : ℂ) ^ k₁)⁻¹ * (1 - ((2 : ℂ) ^ u₀)⁻¹)⁻¹ else ((2 : ℂ) ^ k₁)⁻¹) = 0 := by
  intro f u₀
  have hq_pos : 0 < q := by rw [hq_eq]; positivity
  have ha_cop : a.Coprime q := (mem_okadaUnits.mp ha).2.2
  have ht0 := tsum_inv_pow_two_zmod_eq_of_least hq_eq hα hQ_pos hQ_odd ha_cop
    h2_r0 (by have := (hr_range 0).1; omega) hp2_0 hsol₀ hmin₀
  have ht1 := tsum_inv_pow_two_zmod_eq_of_least hq_eq hα hQ_pos hQ_odd ha_cop
    h2_r1 (by have := (hr_range 1).1; omega) hp2_1 hsol₁ hmin₁
  have hdec := okadaSmoothPartialSum_two_nonUnits hq_pos hr hr_range hr0 hr1 hr2 hr3 (A := A) ha
  change okadaSmoothPartialSum q f a = f a + f (r 0) * _ + f (r 1) * _ at hdec
  rw [hSa, ht0, ht1] at hdec
  exact hdec.symm

/-! ### Canonical Lagrange Partial-Fraction Residue Formulas -/

/-- Two polynomials `P, P₀ ∈ ℂ[X]` of degree strictly less than `4` whose Lagrange
partial-fraction coefficients at four injective shifts `(r j : ℤ)` (`0 < q`) satisfy
`A_i(P) = c * A_i(P₀)` are related by `P = C c * P₀`. -/
theorem eq_C_mul_of_lagrangePartialFractionCoeff_eq {q : ℕ} (hq : 0 < q)
    {r : Fin 4 → ℕ} (hr : Function.Injective r) {P P₀ : Polynomial ℂ}
    (hP : P.degree < (4 : WithBot ℕ)) (hP₀ : P₀.degree < (4 : WithBot ℕ)) {c : ℂ}
    (hc : ∀ i : Fin 4, lagrangePartialFractionCoeff q (fun j ↦ (r j : ℤ)) P i =
      c * lagrangePartialFractionCoeff q (fun j ↦ (r j : ℤ)) P₀ i) :
    P = C c * P₀ := by
  have hrZ : Function.Injective (fun j : Fin 4 ↦ (r j : ℤ)) :=
    fun _ _ hab ↦ hr (Int.ofNat.inj hab)
  have hdeg_c : (C c * P₀).degree < (4 : WithBot ℕ) := by
    calc (C c * P₀).degree ≤ (C c).degree + P₀.degree := Polynomial.degree_mul_le (C c) P₀
      _ ≤ 0 + P₀.degree := add_le_add_left Polynomial.degree_C_le _
      _ = P₀.degree := zero_add _
      _ < (4 : WithBot ℕ) := hP₀
  rw [eq_sum_C_lagrangePartialFractionCoeff_mul_prod hq hrZ hP,
    eq_sum_C_lagrangePartialFractionCoeff_mul_prod hq hrZ hdeg_c]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lagrangePartialFractionCoeff_C_mul, hc i]

private lemma prod_sub_of_range_fin4 {S : Finset ℕ} {r : Fin 4 → ℕ} (hr : Function.Injective r)
    (hrange : Set.range r = (S : Set ℕ)) (i : Fin 4) :
    ∏ j ∈ Finset.univ.erase i, ((r j : ℂ) - (r i : ℂ)) =
      ∏ y ∈ S.erase (r i), ((y : ℂ) - (r i : ℂ)) := by
  have himg : Finset.image r (Finset.univ.erase i) = S.erase (r i) := by
    rw [Finset.image_erase hr]
    have huniv : Finset.image r Finset.univ = S := by
      ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact Set.ext_iff.mp hrange z
    rw [huniv]
  rw [← himg, Finset.prod_image fun a _ b _ hab ↦ hr hab]

/-- Explicit Lagrange partial-fraction coefficients of `deg4NumPoly 36 36 (-1)` at modulus `q = 6`
for any injective shift tuple `r : Fin 4 → ℕ` with range `{1, 2, 4, 5}`. -/
theorem lagrangeCoeff_q6_of_range {r : Fin 4 → ℕ} (hr : Function.Injective r)
    (hrange : Set.range r = {1, 2, 4, 5}) (i : Fin 4) :
    lagrangePartialFractionCoeff 6 (fun j ↦ (r j : ℤ)) (deg4NumPoly 36 36 (-1)) i =
      if r i = 1 then -1 / 2 else if r i = 2 then 3 / 2 else if r i = 4 then -3 / 2
      else 1 / 2 := by
  have hrange' : Set.range r = (({1, 2, 4, 5} : Finset ℕ) : Set ℕ) := by
    simpa only [Finset.coe_insert, Finset.coe_singleton] using hrange
  rw [lagrangePartialFractionCoeff_def]
  simp only [Int.cast_natCast, deg4NumPoly_eval, prod_sub_of_range_fin4 hr hrange' i]
  have hri : r i = 1 ∨ r i = 2 ∨ r i = 4 ∨ r i = 5 := by
    have hm : r i ∈ ({1, 2, 4, 5} : Set ℕ) := hrange ▸ ⟨i, rfl⟩
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hm
  rcases hri with h | h | h | h <;> rw [h]
  · rw [show ({1, 2, 4, 5} : Finset ℕ).erase 1 = insert 2 (insert 4 {5}) by decide,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num
  · rw [show ({1, 2, 4, 5} : Finset ℕ).erase 2 = insert 1 (insert 4 {5}) by decide,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num
  · rw [show ({1, 2, 4, 5} : Finset ℕ).erase 4 = insert 1 (insert 2 {5}) by decide,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num
  · rw [show ({1, 2, 4, 5} : Finset ℕ).erase 5 = insert 1 (insert 2 {4}) by decide,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num

/-- Explicit Lagrange partial-fraction coefficients of `deg4NumPoly 16 12 (-1)` at modulus `q = 4`
for any injective shift tuple `r : Fin 4 → ℕ` with range `{1, 2, 3, 4}`. -/
theorem lagrangeCoeff_q4_of_range {r : Fin 4 → ℕ} (hr : Function.Injective r)
    (hrange : Set.range r = {1, 2, 3, 4}) (i : Fin 4) :
    lagrangePartialFractionCoeff 4 (fun j ↦ (r j : ℤ)) (deg4NumPoly 16 12 (-1)) i =
      if r i = 1 then -1 / 2 else if r i = 2 then 3 / 2 else -1 / 2 := by
  have hrange' : Set.range r = (({1, 2, 3, 4} : Finset ℕ) : Set ℕ) := by
    simpa only [Finset.coe_insert, Finset.coe_singleton] using hrange
  rw [lagrangePartialFractionCoeff_def]
  simp only [Int.cast_natCast, deg4NumPoly_eval, prod_sub_of_range_fin4 hr hrange' i]
  have hri : r i = 1 ∨ r i = 2 ∨ r i = 3 ∨ r i = 4 := by
    have hm : r i ∈ ({1, 2, 3, 4} : Set ℕ) := hrange ▸ ⟨i, rfl⟩
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hm
  rcases hri with h | h | h | h <;> rw [h]
  · rw [show ({1, 2, 3, 4} : Finset ℕ).erase 1 = insert 2 (insert 3 {4}) by decide,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num
  · rw [show ({1, 2, 3, 4} : Finset ℕ).erase 2 = insert 1 (insert 3 {4}) by decide,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num
  · rw [show ({1, 2, 3, 4} : Finset ℕ).erase 3 = insert 1 (insert 2 {4}) by decide,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num
  · rw [show ({1, 2, 3, 4} : Finset ℕ).erase 4 = insert 1 (insert 2 {3}) by decide,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num

end Papers.arxiv_0909_2387
