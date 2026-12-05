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

public import Papers.arxiv_0909_2387.OneCoprime
public import Papers.arxiv_0909_2387.ZeroCoprime
public import Papers.arxiv_0909_2387.Examples

import Mathlib.Algebra.BigOperators.Fin

/-!
# Main Theorem: Transcendence of Reduced Degree-Four Rational Series

Main result of Pingzhi Yuan and Juan Li, *On the transcendence of some infinite sums*
(`arXiv:0909.2387`), assembling Propositions 3.1–3.4 into the complete necessary and sufficient
criterion for the transcendence of reduced degree-four rational series, together with its
common-GCD reduction corollary and concrete intended-domain non-vacuity checks, all proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_0909_2387.theorem1_1_of_eq_zero`: vanishing reduced degree-4 series must belong
  to one of the two exceptional families (`q = 4` or `q = 6`).
- `Papers.arxiv_0909_2387.theorem1_1_transcendental_iff`: exact biconditional transcendence
  criterion (`Transcendental ℚ (deg4Series α β γ q s) ↔ ¬ IsDeg4Exceptional α β γ q s`).
- `Papers.arxiv_0909_2387.theorem1_1_transcendental_of_not_exceptional`: transcendence outside
  the two exceptional families.
- `Papers.arxiv_0909_2387.theorem1_1_general_gcd_transcendental_iff`: extension removing the
  assumption `gcd(s 0, s 1, s 2, s 3, q) = 1` by factoring out `g = gcd(Finset.univ.gcd s, q)`.
- `Papers.arxiv_0909_2387.theorem1_1_nonvacuous_transcendental_witness`,
  `Papers.arxiv_0909_2387.theorem1_1_nonvacuous_exceptional_q4_witness`,
  `Papers.arxiv_0909_2387.theorem1_1_nonvacuous_exceptional_q6_witness`: concrete joint
  satisfiability and non-vacuity checks on both transcendental and exceptional inputs.

## Source correspondence

- `arXiv:0909.2387`, Section 1, Theorem 1.1 (lines 193–209) and Section 3, Proof of Theorem 1.1
  (lines 976–977): `theorem1_1_of_eq_zero`, `theorem1_1_transcendental_iff`,
  `theorem1_1_transcendental_of_not_exceptional`.
- `arXiv:0909.2387`, Section 1, GCD reduction remark (lines 174–179):
  `theorem1_1_general_gcd_transcendental_iff`.

## Formalization notes

See `Papers/arxiv_0909_2387/README.md` (`## Formalization Notes`) for the omitted nonzero constant
factor and shift-order invariance in the displayed exceptional cases of Theorem 1.1 and
Proposition 3.2 (formalized via `IsDeg4Exceptional`, with compiling witness
`counterexample_scaled_q4_not_transcendental`).
-/

public section

namespace Papers.arxiv_0909_2387

open Polynomial PaperLib.NumberTheory

private lemma four_le_of_inj_Icc_main {q : ℕ} {s : Fin 4 → ℕ} (hs : Function.Injective s)
    (hs_range : ∀ i, 1 ≤ s i ∧ s i ≤ q) : 4 ≤ q := by
  have hsub : Finset.image s Finset.univ ⊆ Finset.Icc 1 q :=
    Finset.image_subset_iff.mpr fun i _ ↦ Finset.mem_Icc.mpr (hs_range i)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hs, Finset.card_univ, Fintype.card_fin, Nat.card_Icc]
    at hcard
  omega

/-- **Theorem 1.1 (vanishing form)** (`arXiv:0909.2387`, Section 1 and Section 3): if a reduced
degree-4 rational series with algebraic quadratic numerator, distinct shifts `s i ∈ {1, ..., q}`,
`gcd(s 0, s 1, s 2, s 3, q) = 1`, polynomial coprimality, and `Φ_q` irreducible over `ℚ(α, β, γ)`
vanishes, then `(α, β, γ, q, s)` belongs to one of the two exceptional families (`q = 4` or
`q = 6`). -/
theorem theorem1_1_of_eq_zero {α β γ : ℂ} (hα : IsAlgebraic ℚ α) (hβ : IsAlgebraic ℚ β)
    (hγ : IsAlgebraic ℚ γ) {q : ℕ} {s : Fin 4 → ℕ} (hs : Function.Injective s)
    (hs_range : ∀ i, 1 ≤ s i ∧ s i ≤ q) (hgcd : (Finset.univ.gcd s).Coprime q)
    (hcop : IsCoprime (deg4NumPoly α β γ) (∏ i : Fin 4, (C (q : ℂ) * X + C (s i : ℂ))))
    (hirr : Irreducible
      (Polynomial.cyclotomic q (IntermediateField.adjoin ℚ ({α, β, γ} : Set ℂ))))
    (hzero : deg4Series α β γ q s = 0) :
    IsDeg4Exceptional α β γ q s := by
  have hq : 0 < q := lt_of_lt_of_le (by norm_num) (four_le_of_inj_Icc_main hs hs_range)
  have hle2 := deg4_coprimeCount_le_two hα hβ hγ hq hs hs_range hcop hirr hzero
  have hne1 := prop3_3_coprimeCount_ne_one hα hβ hγ hq hs hs_range hcop hirr hzero
  have hne0 := prop3_4_coprimeCount_ne_zero hα hβ hγ hq hs hs_range hgcd hcop hirr hzero
  exact prop3_2_of_eq_zero hα hβ hγ hq hs hs_range hcop hirr (by omega) hzero

/-- **Theorem 1.1 (biconditional transcendence characterization)** (`arXiv:0909.2387`, Section 1):
for algebraic `α, β, γ ∈ ℂ`, distinct `s i ∈ {1, ..., q}` with `gcd(s 0, s 1, s 2, s 3, q) = 1`,
`deg4NumPoly α β γ` coprime to `∏ i, (q * X + s i)`, and `Φ_q` irreducible over `ℚ(α, β, γ)`,
the series `deg4Series α β γ q s` is transcendental over `ℚ` if and only if
`¬ IsDeg4Exceptional α β γ q s`. -/
theorem theorem1_1_transcendental_iff {α β γ : ℂ} (hα : IsAlgebraic ℚ α) (hβ : IsAlgebraic ℚ β)
    (hγ : IsAlgebraic ℚ γ) {q : ℕ} {s : Fin 4 → ℕ} (hs : Function.Injective s)
    (hs_range : ∀ i, 1 ≤ s i ∧ s i ≤ q) (hgcd : (Finset.univ.gcd s).Coprime q)
    (hcop : IsCoprime (deg4NumPoly α β γ) (∏ i : Fin 4, (C (q : ℂ) * X + C (s i : ℂ))))
    (hirr : Irreducible
      (Polynomial.cyclotomic q (IntermediateField.adjoin ℚ ({α, β, γ} : Set ℂ)))) :
    Transcendental ℚ (deg4Series α β γ q s) ↔ ¬ IsDeg4Exceptional α β γ q s := by
  have hq4 : 4 ≤ q := four_le_of_inj_Icc_main hs hs_range
  have hq : 0 < q := by omega
  have hq1 : 1 < q := by omega
  refine ⟨fun htr hex ↦ ?_, fun hnex ↦ ?_⟩
  · rw [deg4Series_eq_zero_of_isDeg4Exceptional hex] at htr
    exact htr isAlgebraic_zero
  · rw [deg4Series_eq_periodicHarmonicSum α β γ hq hs hs_range]
    rcases eq_zero_or_transcendental_periodicHarmonicSum hq1
      (tijdemanPeriodicFun_add_period q _ _)
      (sum_tijdemanPeriodicFun_Icc_nat_eq_zero hq hs (deg4NumPoly_degree_add_one_lt α β γ))
      (fun a _ ↦ isAlgebraic_tijdemanPeriodicFun q _
        (isAlgebraic_lagrangePartialFractionCoeff (isAlgebraic_deg4NumPoly_coeff hα hβ hγ)) a)
      with hzero | htr
    · exact absurd (theorem1_1_of_eq_zero hα hβ hγ hs hs_range hgcd hcop hirr
        (by rw [deg4Series_eq_periodicHarmonicSum α β γ hq hs hs_range]; exact hzero)) hnex
    · exact htr

/-- **Theorem 1.1 (transcendence outside the two exceptional families)** (`arXiv:0909.2387`,
Section 1). -/
theorem theorem1_1_transcendental_of_not_exceptional {α β γ : ℂ} (hα : IsAlgebraic ℚ α)
    (hβ : IsAlgebraic ℚ β) (hγ : IsAlgebraic ℚ γ) {q : ℕ} {s : Fin 4 → ℕ}
    (hs : Function.Injective s) (hs_range : ∀ i, 1 ≤ s i ∧ s i ≤ q)
    (hgcd : (Finset.univ.gcd s).Coprime q)
    (hcop : IsCoprime (deg4NumPoly α β γ) (∏ i : Fin 4, (C (q : ℂ) * X + C (s i : ℂ))))
    (hirr : Irreducible
      (Polynomial.cyclotomic q (IntermediateField.adjoin ℚ ({α, β, γ} : Set ℂ))))
    (hnex : ¬ IsDeg4Exceptional α β γ q s) :
    Transcendental ℚ (deg4Series α β γ q s) :=
  (theorem1_1_transcendental_iff hα hβ hγ hs hs_range hgcd hcop hirr).mpr hnex

private lemma transcendental_mul_rat_iff {r : ℚ} (hr : r ≠ 0) {z : ℂ} :
    Transcendental ℚ ((r : ℂ) * z) ↔ Transcendental ℚ z := by
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  constructor
  · intro htr halg
    exact htr ((isAlgebraic_algebraMap r).mul halg)
  · intro htr halg
    have hz : z = ((r⁻¹ : ℚ) : ℂ) * ((r : ℂ) * z) := by
      push_cast; rw [← mul_assoc, inv_mul_cancel₀ hrC, one_mul]
    exact htr (hz ▸ (isAlgebraic_algebraMap r⁻¹).mul halg)

/-- **Common-GCD extension of Theorem 1.1**: without assuming `gcd(s 0, s 1, s 2, s 3, q) = 1`,
factoring out `g = gcd(Finset.univ.gcd s, q)` reduces transcendence of `deg4Series α β γ q s` to
non-exceptionality of the reduced parameters `(q / g, fun i ↦ s i / g)`. -/
theorem theorem1_1_general_gcd_transcendental_iff {α β γ : ℂ} (hα : IsAlgebraic ℚ α)
    (hβ : IsAlgebraic ℚ β) (hγ : IsAlgebraic ℚ γ) {q : ℕ} {s : Fin 4 → ℕ}
    (hs : Function.Injective s) (hs_range : ∀ i, 1 ≤ s i ∧ s i ≤ q)
    (hcop : IsCoprime (deg4NumPoly α β γ) (∏ i : Fin 4, (C (q : ℂ) * X + C (s i : ℂ))))
    (hirr : Irreducible
      (Polynomial.cyclotomic q (IntermediateField.adjoin ℚ ({α, β, γ} : Set ℂ)))) :
    let g := Nat.gcd (Finset.univ.gcd s) q
    Transcendental ℚ (deg4Series α β γ q s) ↔
      ¬ IsDeg4Exceptional α β γ (q / g) (fun i ↦ s i / g) := by
  intro g
  have hq : 0 < q := lt_of_lt_of_le (by norm_num) (four_le_of_inj_Icc_main hs hs_range)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hq
  have hgq : g ∣ q := Nat.gcd_dvd_right _ _
  have hgs : ∀ i : Fin 4, g ∣ s i := fun i ↦
    (Nat.gcd_dvd_left _ _).trans (Finset.gcd_dvd (Finset.mem_univ i))
  have hq'_pos : 0 < q / g := Nat.div_pos (Nat.le_of_dvd hq hgq) hg_pos
  have hs'_inj : Function.Injective (fun i ↦ s i / g) := fun a b hab ↦ hs <| by
    dsimp only at hab; rw [← Nat.mul_div_cancel' (hgs a), ← Nat.mul_div_cancel' (hgs b), hab]
  have hs'_range : ∀ i, 1 ≤ s i / g ∧ s i / g ≤ q / g := fun i ↦
    ⟨Nat.div_pos (Nat.le_of_dvd (hs_range i).1 (hgs i)) hg_pos,
      Nat.div_le_div_right (hs_range i).2⟩
  have hgcd' : (Finset.univ.gcd (fun i : Fin 4 ↦ s i / g)).Coprime (q / g) :=
    gcd_div_common_gcd_coprime s hq
  have hprod_eq :
      (∏ i : Fin 4, (C (q : ℂ) * X + C (s i : ℂ))) =
        C ((g : ℂ) ^ 4) * ∏ i : Fin 4, (C ((q / g : ℕ) : ℂ) * X + C ((s i / g : ℕ) : ℂ)) := by
    rw [show C ((g : ℂ) ^ 4) = ∏ _i : Fin 4, C (g : ℂ) by simp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hq_eq : (q : ℂ) = (g : ℂ) * ((q / g : ℕ) : ℂ) := by
      exact_mod_cast (Nat.mul_div_cancel' hgq).symm
    have hs_eq : (s i : ℂ) = (g : ℂ) * ((s i / g : ℕ) : ℂ) := by
      exact_mod_cast (Nat.mul_div_cancel' (hgs i)).symm
    rw [hq_eq, hs_eq, map_mul, map_mul]; ring
  have hcop' : IsCoprime (deg4NumPoly α β γ)
      (∏ i : Fin 4, (C ((q / g : ℕ) : ℂ) * X + C ((s i / g : ℕ) : ℂ))) := by
    rw [hprod_eq] at hcop
    exact hcop.of_mul_right_right
  have hirr' : Irreducible
      (Polynomial.cyclotomic (q / g) (IntermediateField.adjoin ℚ ({α, β, γ} : Set ℂ))) :=
    cyclotomic_irreducible_of_dvd hq'_pos (Nat.div_dvd_of_dvd hgq) hirr
  rw [deg4Series_eq_generalRatSum, generalRatSum_div_common_gcd hgq hgs,
    ← deg4Series_eq_generalRatSum]
  have hr_ne : (((g : ℚ) ^ 4)⁻¹ : ℚ) ≠ 0 :=
    inv_ne_zero (pow_ne_zero 4 (by exact_mod_cast hg_pos.ne'))
  have hcast : (((((g : ℚ) ^ 4)⁻¹ : ℚ) : ℂ)) = ((g : ℂ) ^ 4)⁻¹ := by push_cast; rfl
  rw [← hcast, transcendental_mul_rat_iff hr_ne]
  exact theorem1_1_transcendental_iff hα hβ hγ hs'_inj hs'_range hgcd' hcop' hirr'

/-! ### Intended-Domain Non-Vacuity Witnesses -/

private lemma adjoin_eq_bot_of_mem_bot {a b c : ℂ}
    (ha : a ∈ (⊥ : IntermediateField ℚ ℂ)) (hb : b ∈ (⊥ : IntermediateField ℚ ℂ))
    (hc : c ∈ (⊥ : IntermediateField ℚ ℂ)) :
    IntermediateField.adjoin ℚ ({a, b, c} : Set ℂ) = ⊥ := by
  rw [eq_bot_iff, IntermediateField.adjoin_le_iff]
  intro x hx
  rcases hx with rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hc

private lemma irreducible_cyclotomic_of_mem_bot {q : ℕ} (hq : 0 < q) {a b c : ℂ}
    (ha : a ∈ (⊥ : IntermediateField ℚ ℂ)) (hb : b ∈ (⊥ : IntermediateField ℚ ℂ))
    (hc : c ∈ (⊥ : IntermediateField ℚ ℂ)) :
    Irreducible (Polynomial.cyclotomic q
      (IntermediateField.adjoin ℚ ({a, b, c} : Set ℂ))) := by
  rw [adjoin_eq_bot_of_mem_bot ha hb hc]
  exact cyclotomic_irreducible_bot hq

private lemma isCoprime_deg4_of_eval_ne_zero {q : ℕ} (hq : 0 < q) {s : Fin 4 → ℕ}
    (hs : Function.Injective s) {α β γ : ℂ}
    (heval : ∀ i : Fin 4, α * (-(s i : ℂ) / (q : ℂ)) ^ 2 + β * (-(s i : ℂ) / (q : ℂ)) + γ ≠ 0) :
    IsCoprime (deg4NumPoly α β γ) (∏ i : Fin 4, (C (q : ℂ) * X + C (s i : ℂ))) := by
  have hsZ : Function.Injective (fun i : Fin 4 ↦ (s i : ℤ)) := fun _ _ h ↦ hs (Int.ofNat.inj h)
  have hcopZ := (isCoprime_prod_iff_forall_lagrangePartialFractionCoeff_ne_zero hq hsZ
    (deg4NumPoly α β γ)).mpr fun i ↦ by
      rw [lagrangePartialFractionCoeff_def]
      refine div_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun j hj ↦ sub_ne_zero.mpr fun h ↦
        (Finset.mem_erase.mp hj).1 (hsZ (Int.cast_injective h)))
      simpa only [Int.cast_natCast, deg4NumPoly_eval] using heval i
  simpa only [Int.cast_natCast] using hcopZ

private lemma fin4_1234_inj : Function.Injective (![1, 2, 3, 4] : Fin 4 → ℕ) := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp_all

private lemma fin4_1245_inj : Function.Injective (![1, 2, 4, 5] : Fin 4 → ℕ) := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp_all

/-- Non-vacuity check on a genuine transcendental degree-4 series (`α = β = γ = 1`, `q = 4`,
`s = (1, 2, 3, 4)`): all hypotheses of Theorem 1.1 hold jointly, the parameters are not
exceptional, and the series is transcendental over `ℚ`. -/
theorem theorem1_1_nonvacuous_transcendental_witness :
    let s : Fin 4 → ℕ := ![1, 2, 3, 4]
    IsAlgebraic ℚ (1 : ℂ) ∧
      Function.Injective s ∧
      (∀ i, 1 ≤ s i ∧ s i ≤ 4) ∧
      (Finset.univ.gcd s).Coprime 4 ∧
      IsCoprime (deg4NumPoly 1 1 1) (∏ i : Fin 4, (C (4 : ℂ) * X + C (s i : ℂ))) ∧
      Irreducible (Polynomial.cyclotomic 4
        (IntermediateField.adjoin ℚ ({(1 : ℂ), 1, 1} : Set ℂ))) ∧
      ¬ IsDeg4Exceptional 1 1 1 4 s ∧
      Transcendental ℚ (deg4Series 1 1 1 4 s) := by
  intro s
  have h1 : IsAlgebraic ℚ (1 : ℂ) := isAlgebraic_one
  have hs_range : ∀ i, 1 ≤ s i ∧ s i ≤ 4 := fun i ↦ by fin_cases i <;> decide
  have hgcd : (Finset.univ.gcd s).Coprime 4 := by
    rw [gcd_finset_coprime_iff]; intro p hp _
    exact ⟨0, by dsimp [s]; exact hp.not_dvd_one⟩
  have hcop : IsCoprime (deg4NumPoly 1 1 1) (∏ i : Fin 4, (C (4 : ℂ) * X + C (s i : ℂ))) :=
    isCoprime_deg4_of_eval_ne_zero (by norm_num) fin4_1234_inj fun i ↦ by
      fin_cases i <;> dsimp [s] <;> norm_num
  have h1m : (1 : ℂ) ∈ (⊥ : IntermediateField ℚ ℂ) := (⊥ : IntermediateField ℚ ℂ).one_mem
  have hirr : Irreducible
      (Polynomial.cyclotomic 4 (IntermediateField.adjoin ℚ ({(1 : ℂ), 1, 1} : Set ℂ))) :=
    irreducible_cyclotomic_of_mem_bot (by norm_num : 0 < 4) h1m h1m h1m
  have hnex : ¬ IsDeg4Exceptional 1 1 1 4 s := by
    rw [isDeg4Exceptional_iff]
    rintro (⟨_, _, c, _, hc⟩ | ⟨h46, _⟩)
    · rw [deg4NumPoly_C_mul, deg4NumPoly_eq_iff] at hc
      rcases hc with ⟨h16, h12, _⟩
      have : (16 : ℂ) * c = 12 * c := by linear_combination h12 - h16
      have hc0 : c = 0 := by linear_combination this / 4
      rw [hc0, zero_mul] at h16; exact one_ne_zero h16
    · omega
  exact ⟨h1, fin4_1234_inj, hs_range, hgcd, hcop, hirr, hnex,
    theorem1_1_transcendental_of_not_exceptional h1 h1 h1 fin4_1234_inj hs_range hgcd hcop hirr
      hnex⟩

/-- Non-vacuity check on the canonical exceptional `q = 4` series (`arXiv:0909.2387`, eq. (2)):
all hypotheses of Theorem 1.1 hold jointly, `IsDeg4Exceptional` holds, and the series vanishes. -/
theorem theorem1_1_nonvacuous_exceptional_q4_witness :
    let s : Fin 4 → ℕ := ![1, 2, 3, 4]
    IsAlgebraic ℚ (16 : ℂ) ∧ IsAlgebraic ℚ (12 : ℂ) ∧ IsAlgebraic ℚ (-1 : ℂ) ∧
      Function.Injective s ∧ (∀ i, 1 ≤ s i ∧ s i ≤ 4) ∧ (Finset.univ.gcd s).Coprime 4 ∧
      IsCoprime (deg4NumPoly 16 12 (-1)) (∏ i : Fin 4, (C (4 : ℂ) * X + C (s i : ℂ))) ∧
      Irreducible (Polynomial.cyclotomic 4
        (IntermediateField.adjoin ℚ ({(16 : ℂ), 12, -1} : Set ℂ))) ∧
      IsDeg4Exceptional 16 12 (-1) 4 s ∧
      deg4Series 16 12 (-1) 4 s = 0 := by
  intro s
  have h16 : IsAlgebraic ℚ (16 : ℂ) := by simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) 16
  have h12 : IsAlgebraic ℚ (12 : ℂ) := by simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) 12
  have hm1 : IsAlgebraic ℚ (-1 : ℂ) := by simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (-1)
  have hs_range : ∀ i, 1 ≤ s i ∧ s i ≤ 4 := fun i ↦ by fin_cases i <;> decide
  have hgcd : (Finset.univ.gcd s).Coprime 4 := by
    rw [gcd_finset_coprime_iff]; intro p hp _
    exact ⟨0, by dsimp [s]; exact hp.not_dvd_one⟩
  have hcop : IsCoprime (deg4NumPoly 16 12 (-1)) (∏ i : Fin 4, (C (4 : ℂ) * X + C (s i : ℂ))) :=
    isCoprime_deg4_of_eval_ne_zero (by norm_num) fin4_1234_inj fun i ↦ by
      fin_cases i <;> dsimp [s] <;> norm_num
  have h16m : (16 : ℂ) ∈ (⊥ : IntermediateField ℚ ℂ) :=
    IntermediateField.mem_bot.mpr ⟨16, by norm_num⟩
  have h12m : (12 : ℂ) ∈ (⊥ : IntermediateField ℚ ℂ) :=
    IntermediateField.mem_bot.mpr ⟨12, by norm_num⟩
  have hm1m : (-1 : ℂ) ∈ (⊥ : IntermediateField ℚ ℂ) :=
    IntermediateField.mem_bot.mpr ⟨-1, by norm_num⟩
  have hirr : Irreducible (Polynomial.cyclotomic 4
      (IntermediateField.adjoin ℚ ({(16 : ℂ), 12, -1} : Set ℂ))) :=
    irreducible_cyclotomic_of_mem_bot (by norm_num : 0 < 4) h16m h12m hm1m
  have hex : IsDeg4Exceptional 16 12 (-1) 4 s :=
    (isDeg4Exceptional_iff 16 12 (-1) 4 s).mpr
      (Or.inl ⟨rfl, by ext x; simp [s]; tauto, 1, one_ne_zero, by simp⟩)
  exact ⟨h16, h12, hm1, fin4_1234_inj, hs_range, hgcd, hcop, hirr, hex,
    canonicalDeg4Q4Series_eq_zero⟩

/-- Non-vacuity check on the canonical exceptional `q = 6` series (`arXiv:0909.2387`, eq. (3)):
all hypotheses of Theorem 1.1 hold jointly, `IsDeg4Exceptional` holds, and the series vanishes. -/
theorem theorem1_1_nonvacuous_exceptional_q6_witness :
    let s : Fin 4 → ℕ := ![1, 2, 4, 5]
    IsAlgebraic ℚ (36 : ℂ) ∧ IsAlgebraic ℚ (-1 : ℂ) ∧
      Function.Injective s ∧ (∀ i, 1 ≤ s i ∧ s i ≤ 6) ∧ (Finset.univ.gcd s).Coprime 6 ∧
      IsCoprime (deg4NumPoly 36 36 (-1)) (∏ i : Fin 4, (C (6 : ℂ) * X + C (s i : ℂ))) ∧
      Irreducible (Polynomial.cyclotomic 6
        (IntermediateField.adjoin ℚ ({(36 : ℂ), 36, -1} : Set ℂ))) ∧
      IsDeg4Exceptional 36 36 (-1) 6 s ∧
      deg4Series 36 36 (-1) 6 s = 0 := by
  intro s
  have h36 : IsAlgebraic ℚ (36 : ℂ) := by simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) 36
  have hm1 : IsAlgebraic ℚ (-1 : ℂ) := by simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (-1)
  have hs_range : ∀ i, 1 ≤ s i ∧ s i ≤ 6 := fun i ↦ by fin_cases i <;> decide
  have hgcd : (Finset.univ.gcd s).Coprime 6 := by
    rw [gcd_finset_coprime_iff]; intro p hp _
    exact ⟨0, by dsimp [s]; exact hp.not_dvd_one⟩
  have hcop : IsCoprime (deg4NumPoly 36 36 (-1)) (∏ i : Fin 4, (C (6 : ℂ) * X + C (s i : ℂ))) :=
    isCoprime_deg4_of_eval_ne_zero (by norm_num) fin4_1245_inj fun i ↦ by
      fin_cases i <;> dsimp [s] <;> norm_num
  have h36m : (36 : ℂ) ∈ (⊥ : IntermediateField ℚ ℂ) :=
    IntermediateField.mem_bot.mpr ⟨36, by norm_num⟩
  have hm1m : (-1 : ℂ) ∈ (⊥ : IntermediateField ℚ ℂ) :=
    IntermediateField.mem_bot.mpr ⟨-1, by norm_num⟩
  have hirr : Irreducible (Polynomial.cyclotomic 6
      (IntermediateField.adjoin ℚ ({(36 : ℂ), 36, -1} : Set ℂ))) :=
    irreducible_cyclotomic_of_mem_bot (by norm_num : 0 < 6) h36m h36m hm1m
  have hex : IsDeg4Exceptional 36 36 (-1) 6 s :=
    (isDeg4Exceptional_iff 36 36 (-1) 6 s).mpr
      (Or.inr ⟨rfl, by ext x; simp [s]; tauto, 1, one_ne_zero, by simp⟩)
  exact ⟨h36, hm1, fin4_1245_inj, hs_range, hgcd, hcop, hirr, hex,
    canonicalDeg4Q6Series_eq_zero⟩

end Papers.arxiv_0909_2387
