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
public import PaperLib.NumberTheory.Transcendental.PeriodicSum.RationalSeries
public import PaperLib.NumberTheory.Transcendental.PeriodicSum.Okada
public import PaperLib.NumberTheory.Transcendental.PeriodicSum.SmoothDirichlet

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Multiplicative Shift Reductions, Exact-2 Elimination, and Node-Collision Non-Vanishing

Shared multiplicative-shift machinery, exact power-of-two elimination, and four-node collision
and coprime non-vanishing lemmas used across the one-coprime and zero-coprime case analyses,
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_0909_2387.exists_unit_modEq_div_ne_one`,
  `Papers.arxiv_0909_2387.half_unit_mem_okadaUnits`: existence of nontrivial unit multipliers
  congruent to `1` modulo `q / d` (and explicitly `1 + q / 2` when `4 ∣ q`).
- `Papers.arxiv_0909_2387.mulInvShift` and its congruence, range, fixed-point, movement,
  greatest-common-divisor, and injectivity API.
- `Papers.arxiv_0909_2387.periodicHarmonicSum_shift_sub_eq_zero`,
  `Papers.arxiv_0909_2387.false_of_three_fixed_one_moved`,
  `Papers.arxiv_0909_2387.periodicHarmonicSum_two_fixed_two_moved_eq_zero`,
  `Papers.arxiv_0909_2387.periodicHarmonicSum_two_fixed_two_moved_shift_eq_zero`:
  multiplicative-shift subtraction reducing four-node vanishing periodic harmonic sums when two
  or three shifts are fixed modulo `q`.
- `Papers.arxiv_0909_2387.false_of_two_exact_dvd_three_even`: exclusion of three even shifts
  and one odd shift when `2 ‖ q`.
- `Papers.arxiv_0909_2387.cyclotomic_irreducible_bot`,
  `Papers.arxiv_0909_2387.four_nodes_injective_of_weighted_eq_zero`,
  `Papers.arxiv_0909_2387.periodicHarmonicSum_four_coprime_pm_one_ne_zero`: irreducibility of
  cyclotomic polynomials over `⊥ : IntermediateField ℚ ℂ`, elimination of node collisions in
  weighted four-term vanishing sums, and non-vanishing of four-coprime `±1` sums.

## Source correspondence

- `arXiv:0909.2387`, Section 2, Lemma 2.2 and Lemma 2.3 (multiplicative scaling and unit lifts
  in `{1, ..., q}`): `exists_unit_modEq_div_ne_one`, `half_unit_mem_okadaUnits`, `mulInvShift`,
  `periodicHarmonicSum_shift_sub_eq_zero`, `false_of_three_fixed_one_moved`,
  `periodicHarmonicSum_two_fixed_two_moved_eq_zero`.
- `arXiv:0909.2387`, Section 3, Propositions 3.3 and 3.4 (elimination of `2 ‖ q` with three even
  nodes, node-collision elimination, and four-coprime `±1` non-vanishing):
  `false_of_two_exact_dvd_three_even`, `four_nodes_injective_of_weighted_eq_zero`,
  `periodicHarmonicSum_four_coprime_pm_one_ne_zero`.
-/

public section

namespace Papers.arxiv_0909_2387

open Polynomial PaperLib.NumberTheory

/-! ### Unit Selection Lemmas -/

/-- Whenever `0 < q`, `d ∣ q`, and `1 < d.totient`, there exists a unit residue
`k ∈ okadaUnits q` distinct from `1` satisfying `k ≡ 1 [MOD q / d]`. -/
theorem exists_unit_modEq_div_ne_one {q d : ℕ} (hq : 0 < q) (hdq : d ∣ q)
    (htot : 1 < d.totient) :
    ∃ k ∈ okadaUnits q, k ≠ 1 ∧ k ≡ 1 [MOD q / d] := by
  have hqd : q / d ∣ q := Nat.div_dvd_of_dvd hdq
  let S : Finset ℕ := (Finset.Icc 1 q).filter fun k ↦ k.Coprime q ∧ k ≡ 1 [MOD q / d]
  have hS : S.card = q.totient / (q / d).totient :=
    card_filter_Icc_coprime_modEq hq hqd (Nat.coprime_one_left (q / d))
  have hge : d.totient ≤ q.totient / (q / d).totient := by
    have h := totient_div_ge_totient_div hqd
    rwa [Nat.div_div_self hdq hq.ne'] at h
  obtain ⟨k, hkS, hk1⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) 1
  rcases Finset.mem_filter.mp hkS with ⟨hkIcc, hk_cop, hk_mod⟩
  rcases Finset.mem_Icc.mp hkIcc with ⟨hk_lo, hk_hi⟩
  exact ⟨k, mem_okadaUnits.mpr ⟨hk_lo, hk_hi, hk_cop⟩, hk1, hk_mod⟩

/-- Whenever `0 < q` and `4 ∣ q`, the residue `1 + q / 2` lies in `okadaUnits q`, differs from
`1`, and satisfies `1 + q / 2 ≡ 1 [MOD q / 2]`. -/
theorem half_unit_mem_okadaUnits {q : ℕ} (hq : 0 < q) (hq4 : 4 ∣ q) :
    1 + q / 2 ∈ okadaUnits q ∧ 1 + q / 2 ≠ 1 ∧ 1 + q / 2 ≡ 1 [MOD q / 2] := by
  obtain ⟨m, rfl⟩ := hq4
  have hdiv : 4 * m / 2 = 2 * m := by omega
  rw [hdiv]
  have hcop2 : (1 + 2 * m).Coprime 2 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    omega
  have hcop_2m : (1 + 2 * m).Coprime (2 * m) := by
    simp
  have hcop_4m : (1 + 2 * m).Coprime (4 * m) := by
    simpa [show 2 * (2 * m) = 4 * m by ring] using hcop2.mul_right hcop_2m
  refine ⟨mem_okadaUnits.mpr ⟨by omega, by omega, hcop_4m⟩, by omega, ?_⟩
  change (1 + 2 * m) % (2 * m) = 1 % (2 * m)
  rw [Nat.add_mod_right]

/-! ### Canonical Inverse-Scaled Shift `mulInvShift` -/

/-- The canonical representative in `{1, ..., q}` of `k⁻¹ * r (mod q)`. -/
def mulInvShift (q k r : ℕ) : ℕ :=
  let v := ((k : ZMod q)⁻¹ * (r : ZMod q)).val
  if v = 0 then q else v

/-- Definitional unfolding of `mulInvShift`. -/
theorem mulInvShift_def (q k r : ℕ) :
    mulInvShift q k r =
      let v := ((k : ZMod q)⁻¹ * (r : ZMod q)).val
      if v = 0 then q else v := by rfl

private lemma eq_of_mem_Icc_of_modEq {q a b : ℕ} (ha : a ∈ Finset.Icc 1 q)
    (hb : b ∈ Finset.Icc 1 q) (hab : a ≡ b [MOD q]) : a = b := by
  rcases Finset.mem_Icc.mp ha with ⟨ha1, haq⟩
  rcases Finset.mem_Icc.mp hb with ⟨hb1, hbq⟩
  have hmod : a % q = b % q := hab
  rcases eq_or_lt_of_le haq with rfl | halt <;> rcases eq_or_lt_of_le hbq with rfl | hblt
  · rfl
  · rw [Nat.mod_self, Nat.mod_eq_of_lt hblt] at hmod; omega
  · rw [Nat.mod_eq_of_lt halt, Nat.mod_self] at hmod; omega
  · rwa [Nat.mod_eq_of_lt halt, Nat.mod_eq_of_lt hblt] at hmod

private lemma natCast_mulInvShift {q k r : ℕ} (hq : 0 < q) :
    (mulInvShift q k r : ZMod q) = (k : ZMod q)⁻¹ * (r : ZMod q) := by
  have : NeZero q := ⟨hq.ne'⟩
  rw [mulInvShift_def]
  dsimp only
  split_ifs with hv
  · rw [ZMod.natCast_self]
    have hval := ZMod.natCast_zmod_val ((k : ZMod q)⁻¹ * (r : ZMod q))
    rw [hv, Nat.cast_zero] at hval
    exact hval
  · exact ZMod.natCast_zmod_val _

private lemma mul_inv_zmod_of_coprime {q k : ℕ} (hq : 0 < q) (hk : k.Coprime q) :
    (k : ZMod q) * (k : ZMod q)⁻¹ = 1 := by
  have : NeZero q := ⟨hq.ne'⟩
  exact ZMod.mul_inv_of_unit (k : ZMod q) (ZMod.isUnit_iff_coprime k q |>.mpr hk)

/-- For `0 < q`, `mulInvShift q k r` lies in `Finset.Icc 1 q`. -/
theorem mulInvShift_mem_Icc {q k r : ℕ} (hq : 0 < q) :
    mulInvShift q k r ∈ Finset.Icc 1 q := by
  have : NeZero q := ⟨hq.ne'⟩
  rw [mulInvShift_def]
  dsimp only
  have hlt : ((k : ZMod q)⁻¹ * (r : ZMod q)).val < q := ZMod.val_lt _
  split_ifs with hv
  · exact Finset.mem_Icc.mpr ⟨hq, le_rfl⟩
  · exact Finset.mem_Icc.mpr ⟨by omega, le_of_lt hlt⟩

/-- When `0 < q` and `k.Coprime q`, `k * mulInvShift q k r ≡ r [MOD q]`. -/
theorem mul_mulInvShift_modEq {q k r : ℕ} (hq : 0 < q) (hk : k.Coprime q) :
    k * mulInvShift q k r ≡ r [MOD q] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  rw [Nat.cast_mul, natCast_mulInvShift hq, ← mul_assoc, mul_inv_zmod_of_coprime hq hk, one_mul]

/-- Integer congruence version of `mul_mulInvShift_modEq`. -/
theorem mul_mulInvShift_zmodEq {q k r : ℕ} (hq : 0 < q) (hk : k.Coprime q) :
    (k : ℤ) * (mulInvShift q k r : ℤ) ≡ (r : ℤ) [ZMOD (q : ℤ)] := by
  rw [← Nat.cast_mul]
  exact Int.natCast_modEq_iff.mpr (mul_mulInvShift_modEq hq hk)

/-- If `d ∣ q`, `d ∣ r`, `r ∈ Finset.Icc 1 q`, `k.Coprime q`, and `k ≡ 1 [MOD q / d]`, then
`mulInvShift q k r = r`. -/
theorem mulInvShift_eq_self_of_dvd {q d k r : ℕ} (hq : 0 < q) (hdq : d ∣ q) (hdr : d ∣ r)
    (hr : r ∈ Finset.Icc 1 q) (hk : k.Coprime q) (hk_mod : k ≡ 1 [MOD q / d]) :
    mulInvShift q k r = r := by
  have hdk : d * k ≡ d * 1 [MOD d * (q / d)] := Nat.ModEq.mul_left' d hk_mod
  rw [Nat.mul_div_cancel' hdq, mul_one] at hdk
  obtain ⟨t, rfl⟩ := hdr
  have hkr : k * (d * t) ≡ d * t [MOD q] := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hdk.mul_right t
  have hmod_mul : k * mulInvShift q k (d * t) ≡ k * (d * t) [MOD q] :=
    (mul_mulInvShift_modEq hq hk).trans hkr.symm
  have hmod : mulInvShift q k (d * t) ≡ d * t [MOD q] := by
    rw [← ZMod.natCast_eq_natCast_iff] at hmod_mul ⊢
    rw [Nat.cast_mul, Nat.cast_mul] at hmod_mul
    have hmul := congrArg ((k : ZMod q)⁻¹ * ·) hmod_mul
    have hinv : (k : ZMod q)⁻¹ * (k : ZMod q) = 1 := by
      rw [mul_comm]; exact mul_inv_zmod_of_coprime hq hk
    simpa [← mul_assoc, hinv] using hmul
  exact eq_of_mem_Icc_of_modEq (mulInvShift_mem_Icc hq) hr hmod

/-- If `d ∣ q`, `r.Coprime d`, and `k ∈ okadaUnits q` satisfies `k ≠ 1` and `k ≡ 1 [MOD q / d]`,
then `mulInvShift q k r ≠ r`. -/
theorem mulInvShift_ne_self_of_coprime {q d k r : ℕ} (hq : 0 < q) (hdq : d ∣ q)
    (hrd : r.Coprime d) (hk : k ∈ okadaUnits q) (hk1 : k ≠ 1) (hk_mod : k ≡ 1 [MOD q / d]) :
    mulInvShift q k r ≠ r := by
  intro hfix
  rcases mem_okadaUnits.mp hk with ⟨hk_lo, hk_hi, hk_cop⟩
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdq hq
  have hqd_pos : 0 < q / d := Nat.div_pos (Nat.le_of_dvd hq hdq) hd_pos
  have hqd_dvd : q / d ∣ k - 1 := (Nat.modEq_iff_dvd' hk_lo).mp hk_mod.symm
  obtain ⟨t, ht⟩ := hqd_dvd
  have hkr : k * r ≡ r [MOD q] := by
    have h := mul_mulInvShift_modEq (r := r) hq hk_cop
    rwa [hfix] at h
  have hq_dvd_sub : q ∣ k * r - r := (Nat.modEq_iff_dvd' (Nat.le_mul_of_pos_left r hk_lo)).mp
    hkr.symm
  have hsub_eq : k * r - r = (q / d) * (t * r) := by
    rw [show k * r - r = (k - 1) * r by rw [Nat.sub_mul, one_mul], ht, mul_assoc]
  rw [hsub_eq] at hq_dvd_sub
  have hqd_mul : (q / d) * d ∣ (q / d) * (t * r) := by
    rwa [Nat.div_mul_cancel hdq]
  have hd_dvd_tr : d ∣ t * r := (Nat.mul_dvd_mul_iff_left hqd_pos).mp hqd_mul
  have hd_dvd_t : d ∣ t := hrd.symm.dvd_of_dvd_mul_right hd_dvd_tr
  obtain ⟨u, rfl⟩ := hd_dvd_t
  have hq_dvd_k1 : q ∣ k - 1 := ⟨u, by rw [ht, ← mul_assoc, Nat.div_mul_cancel hdq]⟩
  have hk_sub_zero : k - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hq_dvd_k1 (by omega)
  omega

/-- `mulInvShift q k r` preserves `gcd` with `q` whenever `0 < q` and `k.Coprime q`. -/
theorem mulInvShift_gcd_eq {q k r : ℕ} (hq : 0 < q) (hk : k.Coprime q) :
    (mulInvShift q k r).gcd q = r.gcd q := by
  have hmod := (mul_mulInvShift_modEq (r := r) hq hk).gcd_eq
  rwa [hk.gcd_mul_left_cancel (mulInvShift q k r)] at hmod

/-- `mulInvShift q k` is injective on `Finset.Icc 1 q` whenever `0 < q` and `k.Coprime q`. -/
theorem mulInvShift_eq_iff {q k r₁ r₂ : ℕ} (hq : 0 < q) (hk : k.Coprime q)
    (hr₁ : r₁ ∈ Finset.Icc 1 q) (hr₂ : r₂ ∈ Finset.Icc 1 q) :
    mulInvShift q k r₁ = mulInvShift q k r₂ ↔ r₁ = r₂ := by
  refine ⟨fun heq ↦ ?_, fun heq ↦ congrArg (mulInvShift q k) heq⟩
  have hmod : r₁ ≡ r₂ [MOD q] :=
    ((mul_mulInvShift_modEq hq hk).symm.trans (by rw [heq])).trans (mul_mulInvShift_modEq hq hk)
  exact eq_of_mem_Icc_of_modEq hr₁ hr₂ hmod

/-! ### Multiplicative-Shift Subtraction -/

/-- Subtracting a vanishing Tijdeman periodic harmonic sum from its `mulInvShift q k` image still
yields a vanishing periodic harmonic sum. -/
theorem periodicHarmonicSum_shift_sub_eq_zero {q k m : ℕ} (hq : 1 < q) (hk : k.Coprime q)
    {r : Fin m → ℕ} {c : Fin m → ℂ} (hc_sum : ∑ i, c i = 0)
    (hc_alg : ∀ i, IsAlgebraic ℚ (c i)) {K : IntermediateField ℚ ℂ}
    (hcK : ∀ i, c i ∈ K) (hirr : Irreducible (Polynomial.cyclotomic q K))
    (hzero : periodicHarmonicSum (tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) c) = 0) :
    periodicHarmonicSum
      (fun n ↦ tijdemanPeriodicFun q (fun i ↦ (mulInvShift q k (r i) : ℤ)) c n -
        tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) c n) = 0 := by
  have hq0 : 0 < q := by omega
  let f : ℕ → ℂ := tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) c
  let g : ℕ → ℂ := tijdemanPeriodicFun q (fun i ↦ (mulInvShift q k (r i) : ℤ)) c
  have hper_f : ∀ n, f (n + q) = f n := tijdemanPeriodicFun_add_period q _ c
  have hper_g : ∀ n, g (n + q) = g n := tijdemanPeriodicFun_add_period q _ c
  have hsum_f : ∑ a ∈ Finset.Icc 1 q, f a = 0 := sum_tijdemanPeriodicFun_Icc_eq_zero hq0 _ hc_sum
  have hsum_g : ∑ a ∈ Finset.Icc 1 q, g a = 0 := sum_tijdemanPeriodicFun_Icc_eq_zero hq0 _ hc_sum
  have hfK : ∀ a ∈ Finset.Icc 1 q, f a ∈ K := fun a _ ↦ by
    rw [show f a = ∑ i : Fin m, if (a : ℤ) % (q : ℤ) = (r i : ℤ) % (q : ℤ) then c i else 0 from
      tijdemanPeriodicFun_def q _ c a]
    refine K.sum_mem fun i _ ↦ ?_
    split_ifs
    · exact hcK i
    · exact K.zero_mem
  have hfalg : ∀ a ∈ Finset.Icc 1 q, IsAlgebraic ℚ (f a) := fun a _ ↦
    isAlgebraic_tijdemanPeriodicFun q _ hc_alg a
  have hcomp : periodicHarmonicSum (fun n ↦ f (k * n)) = 0 :=
    periodicHarmonicSum_comp_mul_eq_zero hq hk hper_f hsum_f hfK hfalg hirr hzero
  have hg_zero : periodicHarmonicSum g = 0 := by
    rw [← periodicHarmonicSum_tijdemanPeriodicFun_comp_mul_eq hk
      (fun i ↦ mul_mulInvShift_zmodEq hq0 hk) c]
    exact hcomp
  rw [periodicHarmonicSum_sub hq0 hper_g hper_f hsum_g hsum_f, hg_zero, hzero, sub_self]

private def indMod (q n : ℕ) (s : ℤ) : ℂ :=
  if (n : ℤ) % (q : ℤ) = s % (q : ℤ) then 1 else 0

private lemma tijdemanPeriodicFun_eq_sum_indicator {m : ℕ} (q : ℕ) (s : Fin m → ℤ)
    (A : Fin m → ℂ) (n : ℕ) :
    tijdemanPeriodicFun q s A n = ∑ i : Fin m, A i * indMod q n (s i) := by
  rw [tijdemanPeriodicFun_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [indMod]
  by_cases h : (n : ℤ) % (q : ℤ) = s i % (q : ℤ) <;> simp [h]

/-- A four-node vanishing periodic harmonic sum with `c 3 ≠ 0` cannot admit a coprime multiplier
fixing the first three nodes while moving the fourth. -/
theorem false_of_three_fixed_one_moved {q k : ℕ} (hq : 1 < q) (hk : k.Coprime q)
    {r : Fin 4 → ℕ} (hr_mem : ∀ i, r i ∈ Finset.Icc 1 q)
    {c : Fin 4 → ℂ} (hc_sum : ∑ i, c i = 0) (hc3 : c 3 ≠ 0)
    (hc_alg : ∀ i, IsAlgebraic ℚ (c i)) {K : IntermediateField ℚ ℂ}
    (hcK : ∀ i, c i ∈ K) (hirr : Irreducible (Polynomial.cyclotomic q K))
    (hzero : periodicHarmonicSum (tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) c) = 0)
    (hfix0 : mulInvShift q k (r 0) = r 0) (hfix1 : mulInvShift q k (r 1) = r 1)
    (hfix2 : mulInvShift q k (r 2) = r 2) (hmov3 : mulInvShift q k (r 3) ≠ r 3) :
    False := by
  have hdiff := periodicHarmonicSum_shift_sub_eq_zero hq hk hc_sum hc_alg hcK hirr hzero
  have hpt : (fun n ↦ tijdemanPeriodicFun q (fun i ↦ (mulInvShift q k (r i) : ℤ)) c n -
      tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) c n) =
      tijdemanPeriodicFun q ![(mulInvShift q k (r 3) : ℤ), (r 3 : ℤ)] ![c 3, -c 3] := by
    ext n
    simp only [tijdemanPeriodicFun_eq_sum_indicator, Fin.sum_univ_four, Fin.sum_univ_two,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, hfix0, hfix1, hfix2]
    ring
  rw [hpt] at hdiff
  exact periodicHarmonicSum_two_point_ne_zero hq (mulInvShift_mem_Icc (by omega)) (hr_mem 3)
    hmov3 hc3 hdiff

/-- Shift-subtraction of a four-node vanishing periodic harmonic sum when `mulInvShift q k` fixes
`r 0` and `r 1`, ordered with the shifted nodes first. -/
theorem periodicHarmonicSum_two_fixed_two_moved_shift_eq_zero {q k : ℕ} (hq : 1 < q)
    (hk : k.Coprime q) {r : Fin 4 → ℕ} {c : Fin 4 → ℂ} (hc_sum : ∑ i, c i = 0)
    (hc_alg : ∀ i, IsAlgebraic ℚ (c i)) {K : IntermediateField ℚ ℂ}
    (hcK : ∀ i, c i ∈ K) (hirr : Irreducible (Polynomial.cyclotomic q K))
    (hzero : periodicHarmonicSum (tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) c) = 0)
    (hfix0 : mulInvShift q k (r 0) = r 0) (hfix1 : mulInvShift q k (r 1) = r 1) :
    periodicHarmonicSum
      (tijdemanPeriodicFun q
        ![(mulInvShift q k (r 2) : ℤ), (r 2 : ℤ), (mulInvShift q k (r 3) : ℤ), (r 3 : ℤ)]
        ![c 2, -c 2, c 3, -c 3]) = 0 := by
  have hdiff := periodicHarmonicSum_shift_sub_eq_zero hq hk hc_sum hc_alg hcK hirr hzero
  have hpt : (fun n ↦ tijdemanPeriodicFun q (fun i ↦ (mulInvShift q k (r i) : ℤ)) c n -
      tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) c n) =
      tijdemanPeriodicFun q
        ![(mulInvShift q k (r 2) : ℤ), (r 2 : ℤ), (mulInvShift q k (r 3) : ℤ), (r 3 : ℤ)]
        ![c 2, -c 2, c 3, -c 3] := by
    ext n
    simp only [tijdemanPeriodicFun_eq_sum_indicator, Fin.sum_univ_four, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hfix0, hfix1]
    ring
  rwa [hpt] at hdiff

/-- Shift-subtraction of a four-node vanishing periodic harmonic sum when `mulInvShift q k` fixes
`r 0` and `r 1`, ordered with the original nodes first. -/
theorem periodicHarmonicSum_two_fixed_two_moved_eq_zero {q k : ℕ} (hq : 1 < q)
    (hk : k.Coprime q) {r : Fin 4 → ℕ} {c : Fin 4 → ℂ} (hc_sum : ∑ i, c i = 0)
    (hc_alg : ∀ i, IsAlgebraic ℚ (c i)) {K : IntermediateField ℚ ℂ}
    (hcK : ∀ i, c i ∈ K) (hirr : Irreducible (Polynomial.cyclotomic q K))
    (hzero : periodicHarmonicSum (tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) c) = 0)
    (hfix0 : mulInvShift q k (r 0) = r 0) (hfix1 : mulInvShift q k (r 1) = r 1) :
    periodicHarmonicSum
      (tijdemanPeriodicFun q
        ![(r 2 : ℤ), (mulInvShift q k (r 2) : ℤ), (r 3 : ℤ), (mulInvShift q k (r 3) : ℤ)]
        ![c 2, -c 2, c 3, -c 3]) = 0 := by
  have hshift := periodicHarmonicSum_two_fixed_two_moved_shift_eq_zero hq hk hc_sum hc_alg hcK
    hirr hzero hfix0 hfix1
  have hq0 : 0 < q := by omega
  have hneg : periodicHarmonicSum
      (fun n ↦ -tijdemanPeriodicFun q
        ![(mulInvShift q k (r 2) : ℤ), (r 2 : ℤ), (mulInvShift q k (r 3) : ℤ), (r 3 : ℤ)]
        ![c 2, -c 2, c 3, -c 3] n) = 0 := by
    rw [periodicHarmonicSum_neg hq0 (tijdemanPeriodicFun_add_period q _ _)
      (sum_tijdemanPeriodicFun_Icc_eq_zero hq0 _ (by simp [Fin.sum_univ_four])), hshift, neg_zero]
  have hpt : (fun n ↦ -tijdemanPeriodicFun q
        ![(mulInvShift q k (r 2) : ℤ), (r 2 : ℤ), (mulInvShift q k (r 3) : ℤ), (r 3 : ℤ)]
        ![c 2, -c 2, c 3, -c 3] n) =
      tijdemanPeriodicFun q
        ![(r 2 : ℤ), (mulInvShift q k (r 2) : ℤ), (r 3 : ℤ), (mulInvShift q k (r 3) : ℤ)]
        ![c 2, -c 2, c 3, -c 3] := by
    ext n
    simp only [tijdemanPeriodicFun_eq_sum_indicator, Fin.sum_univ_four, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rwa [hpt] at hneg

/-! ### Exact Power-of-Two Three-Even Elimination -/

/-- When `2 ‖ q`, four distinct shifts in `{1, ..., q}` with three even and one odd cannot
satisfy both `∑ i, A i = 0` with `A 3 ≠ 0` and the prime-`2` Okada weight equation. -/
theorem false_of_two_exact_dvd_three_even {q : ℕ} (hq : 0 < q) (hq2 : 2 ∣ q) (hq4 : ¬ 4 ∣ q)
    {r : Fin 4 → ℕ} (hr : Function.Injective r) (hr_range : ∀ i, 1 ≤ r i ∧ r i ≤ q)
    (h2_0 : 2 ∣ r 0) (h2_1 : 2 ∣ r 1) (h2_2 : 2 ∣ r 2) (hn2_3 : ¬ 2 ∣ r 3)
    {A : Fin 4 → ℂ} (hAsum : ∑ i : Fin 4, A i = 0) (hA3 : A 3 ≠ 0)
    (hpr2 : ∑ x ∈ okadaNonUnits q,
      tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) A x * (okadaWeight q x 2 : ℂ) = 0) :
    False := by
  have h2_mem : 2 ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hq2, hq.ne'⟩
  have hq_fac2 : q.factorization 2 = 1 := by
    have hge1 : 1 ≤ q.factorization 2 :=
      (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hq.ne').mp hq2
    have hlt2 : ¬ 2 ≤ q.factorization 2 := fun hle ↦ hq4 <|
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hq.ne').mpr hle
    omega
  have hwt_even : ∀ {x : ℕ}, 1 ≤ x → 2 ∣ x → okadaWeight q x 2 = 2 := fun {x} hx1 hx2 ↦ by
    have hfull : 2 ∈ okadaFullValPrimes q x := mem_okadaFullValPrimes.mpr
      ⟨Nat.prime_two, hq2, hq.ne', hq_fac2 ▸
        (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by omega)).mp hx2⟩
    rw [okadaWeight_of_mem_fullValPrimes hfull, hq_fac2]
    norm_num
  have hwt_r3 : okadaWeight q (r 3) 2 = 0 := le_antisymm
    (le_of_not_gt fun hpos ↦ hn2_3 ((okadaWeight_pos_iff (hr_range 3).1 h2_mem).mp hpos))
    (okadaWeight_nonneg q (r 3) 2)
  have hnon_even : ∀ {i : Fin 4}, 2 ∣ r i → r i ∈ okadaNonUnits q := fun {i} h2i ↦
    mem_okadaNonUnits.mpr ⟨(hr_range i).1, (hr_range i).2,
      lt_of_lt_of_le Nat.prime_two.one_lt
        (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hq) (Nat.dvd_gcd h2i hq2))⟩
  have hsub : ({r 0, r 1, r 2} : Finset ℕ) ⊆ okadaNonUnits q := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hnon_even h2_0
    · rcases Finset.mem_insert.mp hx' with rfl | hx''
      · exact hnon_even h2_1
      · rw [Finset.mem_singleton.mp hx'']; exact hnon_even h2_2
  have hvan : ∀ x ∈ okadaNonUnits q, x ∉ ({r 0, r 1, r 2} : Finset ℕ) →
      tijdemanPeriodicFun q (fun i ↦ (r i : ℤ)) A x * (okadaWeight q x 2 : ℂ) = 0 :=
    fun x hx hnot ↦ by
      by_cases hx3 : x = r 3
      · subst hx3; rw [hwt_r3, Rat.cast_zero, mul_zero]
      · rcases mem_okadaNonUnits.mp hx with ⟨hx1, hxq, _⟩
        have hnone : ∀ i : Fin 4, r i ≠ x := fun i hi ↦ by
          subst hi; fin_cases i
          · exact hnot (by simp)
          · exact hnot (by simp)
          · exact hnot (by simp)
          · exact hx3 rfl
        rw [tijdemanPeriodicFun_nat_eq_zero_of_forall_ne hq hr_range A hx1 hxq hnone, zero_mul]
  rw [← Finset.sum_subset hsub hvan,
    Finset.sum_insert (by simp [hr.ne (by decide : (0 : Fin 4) ≠ 1),
      hr.ne (by decide : (0 : Fin 4) ≠ 2)]),
    Finset.sum_insert (by simp [hr.ne (by decide : (1 : Fin 4) ≠ 2)]),
    Finset.sum_singleton,
    tijdemanPeriodicFun_nat_apply_eq hq hr hr_range A 0,
    tijdemanPeriodicFun_nat_apply_eq hq hr hr_range A 1,
    tijdemanPeriodicFun_nat_apply_eq hq hr hr_range A 2,
    hwt_even (hr_range 0).1 h2_0, hwt_even (hr_range 1).1 h2_1, hwt_even (hr_range 2).1 h2_2]
    at hpr2
  rw [Fin.sum_univ_four] at hAsum
  push_cast at hpr2
  exact hA3 (by linear_combination hAsum - hpr2 / 2)

/-! ### Cyclotomic Irreducibility over `⊥`, Node Collisions, and Four-Coprime Non-Vanishing -/

/-- The `q`-th cyclotomic polynomial is irreducible over the bottom intermediate field
`⊥ : IntermediateField ℚ ℂ` for every `0 < q`. -/
theorem cyclotomic_irreducible_bot {q : ℕ} (hq : 0 < q) :
    Irreducible (Polynomial.cyclotomic q (⊥ : IntermediateField ℚ ℂ)) :=
  cyclotomic_irreducible_of_ringHom (IntermediateField.botEquiv ℚ ℂ).toRingHom
    (Polynomial.cyclotomic.irreducible_rat hq)

private lemma mem_bot_ratCast (x : ℚ) : (x : ℂ) ∈ (⊥ : IntermediateField ℚ ℂ) := by
  simpa only [eq_ratCast] using (⊥ : IntermediateField ℚ ℂ).algebraMap_mem x

private lemma isAlgebraic_ratCast (x : ℚ) : IsAlgebraic ℚ (x : ℂ) :=
  isAlgebraic_algebraMap x

/-- If a four-node periodic harmonic sum with rational weights `![-w, w, 1, -1]` (`0 < w`)
vanishes and `a ≠ b`, `c ≠ e`, `a ≠ c`, `b ≠ e`, then all four nodes `![a, b, c, e]` are
pairwise distinct. -/
theorem four_nodes_injective_of_weighted_eq_zero {q a b c e : ℕ} (hq : 1 < q)
    (ha : a ∈ Finset.Icc 1 q) (hb : b ∈ Finset.Icc 1 q)
    (hc : c ∈ Finset.Icc 1 q) (he : e ∈ Finset.Icc 1 q)
    (hab : a ≠ b) (hce : c ≠ e) (hac : a ≠ c) (hbe : b ≠ e)
    {w : ℚ} (hw : 0 < w)
    (hzero : periodicHarmonicSum
      (tijdemanPeriodicFun q ![(a : ℤ), (b : ℤ), (c : ℤ), (e : ℤ)]
        ![-(w : ℂ), (w : ℂ), 1, -1]) = 0) :
    Function.Injective (![a, b, c, e] : Fin 4 → ℕ) := by
  have hirr : Irreducible (Polynomial.cyclotomic q (⊥ : IntermediateField ℚ ℂ)) :=
    cyclotomic_irreducible_bot (by omega)
  have hw_pos_c : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have hw1_ne : ((w + 1 : ℚ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : w + 1 ≠ 0)
  have hneg_w1_ne : (-(w : ℂ) - 1) ≠ 0 := fun h ↦ hw1_ne (by push_cast; linear_combination -h)
  have hw1_c_ne : ((w : ℂ) + 1) ≠ 0 := by simpa using hw1_ne
  have hae : a ≠ e := by
    intro hae_eq
    subst hae_eq
    by_cases hbc : b = c
    · subst hbc
      have hpt : tijdemanPeriodicFun q ![(a : ℤ), (b : ℤ), (b : ℤ), (a : ℤ)]
            ![-(w : ℂ), (w : ℂ), 1, -1] =
          tijdemanPeriodicFun q ![(a : ℤ), (b : ℤ)] ![-(w : ℂ) - 1, -(-(w : ℂ) - 1)] := by
        ext n
        simp only [tijdemanPeriodicFun_eq_sum_indicator, Fin.sum_univ_four, Fin.sum_univ_two,
          Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      rw [hpt] at hzero
      exact periodicHarmonicSum_two_point_ne_zero hq ha hb hab hneg_w1_ne hzero
    · have hpt : tijdemanPeriodicFun q ![(a : ℤ), (b : ℤ), (c : ℤ), (a : ℤ)]
            ![-(w : ℂ), (w : ℂ), 1, -1] =
          tijdemanPeriodicFun q ![(a : ℤ), (b : ℤ), (c : ℤ)] ![-(w : ℂ) - 1, (w : ℂ), 1] := by
        ext n
        simp only [tijdemanPeriodicFun_eq_sum_indicator, Fin.sum_univ_four, Fin.sum_univ_three,
          Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      rw [hpt] at hzero
      have hr_mem : ∀ i : Fin 3, ![a, b, c] i ∈ Finset.Icc 1 q := fun i ↦ by
        fin_cases i <;> assumption
      have hr_inj : Function.Injective (![a, b, c] : Fin 3 → ℕ) := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all
      have hAne : ∀ i : Fin 3, ![-(w : ℂ) - 1, (w : ℂ), 1] i ≠ 0 := fun i ↦ by
        fin_cases i
        · exact hneg_w1_ne
        · exact hw_pos_c
        · exact one_ne_zero
      have hAsum : ∑ i : Fin 3, ![-(w : ℂ) - 1, (w : ℂ), 1] i = 0 := by
        simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]; ring
      have hAalg : ∀ i : Fin 3, IsAlgebraic ℚ (![-(w : ℂ) - 1, (w : ℂ), 1] i) := fun i ↦ by
        fin_cases i
        · simpa using isAlgebraic_ratCast (-w - 1)
        · exact isAlgebraic_ratCast w
        · simpa using isAlgebraic_ratCast 1
      have hAK : ∀ i : Fin 3,
          ![-(w : ℂ) - 1, (w : ℂ), 1] i ∈ (⊥ : IntermediateField ℚ ℂ) := fun i ↦ by
        fin_cases i
        · simpa using mem_bot_ratCast (-w - 1)
        · exact mem_bot_ratCast w
        · simp
      have hcast : (fun i : Fin 3 ↦ ((![a, b, c] i : ℕ) : ℤ)) = ![(a : ℤ), (b : ℤ), (c : ℤ)] := by
        ext i; fin_cases i <;> rfl
      exact periodicHarmonicSum_three_point_ne_zero_of_subfield hq hr_mem hr_inj hAne hAsum
        hAalg hAK hirr (by rwa [hcast])
  have hbc : b ≠ c := by
    intro hbc_eq
    subst hbc_eq
    have hpt : tijdemanPeriodicFun q ![(a : ℤ), (b : ℤ), (b : ℤ), (e : ℤ)]
          ![-(w : ℂ), (w : ℂ), 1, -1] =
        tijdemanPeriodicFun q ![(a : ℤ), (b : ℤ), (e : ℤ)] ![-(w : ℂ), (w : ℂ) + 1, -1] := by
      ext n
      simp only [tijdemanPeriodicFun_eq_sum_indicator, Fin.sum_univ_four, Fin.sum_univ_three,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [hpt] at hzero
    have hr_mem : ∀ i : Fin 3, ![a, b, e] i ∈ Finset.Icc 1 q := fun i ↦ by
      fin_cases i <;> assumption
    have hr_inj : Function.Injective (![a, b, e] : Fin 3 → ℕ) := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all
    have hAne : ∀ i : Fin 3, ![-(w : ℂ), (w : ℂ) + 1, -1] i ≠ 0 := fun i ↦ by
      fin_cases i
      · exact neg_ne_zero.mpr hw_pos_c
      · exact hw1_c_ne
      · exact neg_ne_zero.mpr one_ne_zero
    have hAsum : ∑ i : Fin 3, ![-(w : ℂ), (w : ℂ) + 1, -1] i = 0 := by
      simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; ring
    have hAalg : ∀ i : Fin 3, IsAlgebraic ℚ (![-(w : ℂ), (w : ℂ) + 1, -1] i) := fun i ↦ by
      fin_cases i
      · simpa using isAlgebraic_ratCast (-w)
      · simpa using isAlgebraic_ratCast (w + 1)
      · simpa using isAlgebraic_ratCast (-1)
    have hAK : ∀ i : Fin 3,
        ![-(w : ℂ), (w : ℂ) + 1, -1] i ∈ (⊥ : IntermediateField ℚ ℂ) := fun i ↦ by
      fin_cases i
      · exact (⊥ : IntermediateField ℚ ℂ).neg_mem (mem_bot_ratCast w)
      · exact (⊥ : IntermediateField ℚ ℂ).add_mem (mem_bot_ratCast w)
          (⊥ : IntermediateField ℚ ℂ).one_mem
      · simp
    have hcast : (fun i : Fin 3 ↦ ((![a, b, e] i : ℕ) : ℤ)) = ![(a : ℤ), (b : ℤ), (e : ℤ)] := by
      ext i; fin_cases i <;> rfl
    exact periodicHarmonicSum_three_point_ne_zero_of_subfield hq hr_mem hr_inj hAne hAsum
      hAalg hAK hirr (by rwa [hcast])
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- Four unit residues `a, b, c, e ∈ okadaUnits q` with `a ≠ b`, `a ≠ c`, `b ≠ e`, and `c ≠ e`
cannot produce a vanishing periodic harmonic sum with weights `![1, -1, -1, 1]`. -/
theorem periodicHarmonicSum_four_coprime_pm_one_ne_zero {q a b c e : ℕ} (hq : 1 < q)
    (ha : a ∈ okadaUnits q) (hb : b ∈ okadaUnits q)
    (hc : c ∈ okadaUnits q) (he : e ∈ okadaUnits q)
    (hab : a ≠ b) (hac : a ≠ c) (hbe : b ≠ e) (hce : c ≠ e) :
    periodicHarmonicSum
      (tijdemanPeriodicFun q ![(a : ℤ), (b : ℤ), (c : ℤ), (e : ℤ)] ![1, -1, -1, 1]) ≠ 0 := by
  intro hzero
  have hq0 : 0 < q := by omega
  have hmem : ∀ {x : ℕ}, x ∈ okadaUnits q → x ∈ Finset.Icc 1 q := fun hx ↦
    Finset.mem_Icc.mpr ⟨(mem_okadaUnits.mp hx).1, (mem_okadaUnits.mp hx).2.1⟩
  have hneg : periodicHarmonicSum
      (tijdemanPeriodicFun q ![(a : ℤ), (b : ℤ), (c : ℤ), (e : ℤ)]
        ![-((1 : ℚ) : ℂ), ((1 : ℚ) : ℂ), 1, -1]) = 0 := by
    have h1 : periodicHarmonicSum
        (fun n ↦ -tijdemanPeriodicFun q ![(a : ℤ), (b : ℤ), (c : ℤ), (e : ℤ)]
          ![1, -1, -1, 1] n) = 0 := by
      rw [periodicHarmonicSum_neg hq0 (tijdemanPeriodicFun_add_period q _ _)
        (sum_tijdemanPeriodicFun_Icc_eq_zero hq0 _ (by simp [Fin.sum_univ_four])),
        hzero, neg_zero]
    have hpt : (fun n ↦ -tijdemanPeriodicFun q ![(a : ℤ), (b : ℤ), (c : ℤ), (e : ℤ)]
          ![1, -1, -1, 1] n) =
        tijdemanPeriodicFun q ![(a : ℤ), (b : ℤ), (c : ℤ), (e : ℤ)]
          ![-((1 : ℚ) : ℂ), ((1 : ℚ) : ℂ), 1, -1] := by
      ext n
      simp only [tijdemanPeriodicFun_eq_sum_indicator, Fin.sum_univ_four, Fin.isValue, Rat.cast_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rwa [hpt] at h1
  have hinj : Function.Injective (![a, b, c, e] : Fin 4 → ℕ) :=
    four_nodes_injective_of_weighted_eq_zero hq (hmem ha) (hmem hb) (hmem hc) (hmem he)
      hab hce hac hbe zero_lt_one hneg
  have hr_range : ∀ i : Fin 4, 1 ≤ ![a, b, c, e] i ∧ ![a, b, c, e] i ≤ q := fun i ↦ by
    fin_cases i
    · exact ⟨(mem_okadaUnits.mp ha).1, (mem_okadaUnits.mp ha).2.1⟩
    · exact ⟨(mem_okadaUnits.mp hb).1, (mem_okadaUnits.mp hb).2.1⟩
    · exact ⟨(mem_okadaUnits.mp hc).1, (mem_okadaUnits.mp hc).2.1⟩
    · exact ⟨(mem_okadaUnits.mp he).1, (mem_okadaUnits.mp he).2.1⟩
  have hc_ne : ∀ i : Fin 4, (![1, -1, -1, 1] : Fin 4 → ℂ) i ≠ 0 := fun i ↦ by
    fin_cases i <;> norm_num
  have hc_sum : ∑ i : Fin 4, (![1, -1, -1, 1] : Fin 4 → ℂ) i = 0 := by
    simp [Fin.sum_univ_four]
  have hc_alg : ∀ i : Fin 4, IsAlgebraic ℚ ((![1, -1, -1, 1] : Fin 4 → ℂ) i) := fun i ↦ by
    fin_cases i
    · simpa using isAlgebraic_ratCast 1
    · simpa using isAlgebraic_ratCast (-1)
    · simpa using isAlgebraic_ratCast (-1)
    · simpa using isAlgebraic_ratCast 1
  have hcK : ∀ i : Fin 4,
      (![1, -1, -1, 1] : Fin 4 → ℂ) i ∈ (⊥ : IntermediateField ℚ ℂ) := fun i ↦ by
    fin_cases i <;> simp
  have hcast : (fun i : Fin 4 ↦ ((![a, b, c, e] i : ℕ) : ℤ)) =
      ![(a : ℤ), (b : ℤ), (c : ℤ), (e : ℤ)] := by
    ext i; fin_cases i <;> rfl
  have hlt := linear_coprimeCount_lt_four hq0 hinj hr_range hc_ne hc_sum hc_alg hcK
    (cyclotomic_irreducible_bot hq0) (by rwa [hcast])
  have h4 : coprimeCount q ![a, b, c, e] = 4 := (coprimeCount_eq_card_iff q ![a, b, c, e]).mpr <|
    fun i ↦ by
      fin_cases i
      · exact (mem_okadaUnits.mp ha).2.2
      · exact (mem_okadaUnits.mp hb).2.2
      · exact (mem_okadaUnits.mp hc).2.2
      · exact (mem_okadaUnits.mp he).2.2
  omega

end Papers.arxiv_0909_2387
