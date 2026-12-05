module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shachar Lovett, "Unconditional Pseudorandom
   Generators for Low-Degree Polynomials", toc-v005a003, DOI:
   https://doi.org/10.4086/toc.2009.v005a003. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.toc_v005a003.CaseLargeFourier
public import Papers.toc_v005a003.CaseSmallFourier
public import Papers.toc_v005a003.SmallBiasGen
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorems (Theorem 3.1 and Theorem 1.1) and Non-Vacuity Witnesses

This module proves the headline theorems of Shachar Lovett,
"Unconditional Pseudorandom Generators for Low-Degree Polynomials"
(Theory of Computing, 2009, `doi:10.4086/toc.2009.v005a003`), together with
unconditional non-degenerate joint-hypothesis non-vacuity witnesses on concrete
finite fields and quadratic polynomials.

## Main results

* `Papers.«toc-v005a003».theorem_3_1`: the sum of `2ᵈ` independent copies of a small-bias
  generator with error `(ε / 10)^(4ᵈ)` is a PRG against degree-`d` polynomials with error `ε`
  (Theorem 3.1).
* `Papers.«toc-v005a003».theorem_1_1_sum_smallBias`: asymptotic small-bias sum version of
  Theorem 1.1 (`c = 9`).
* `Papers.«toc-v005a003».theorem_1_1_seed_length` and
  `Papers.«toc-v005a003».theorem_1_1_seed_length_logb2`: existence of a PRG against degree-`d`
  polynomials over any finite field `F` with seed length at most `2^(c d) * log(|F| n / ε)`
  (and `2^(c d) * log₂(|F| n / ε)`).
* `Papers.«toc-v005a003».theorem_1_1`: combined statement of Theorem 1.1 with a single global
  constant `c > 0`.
* `Papers.«toc-v005a003».nonvacuity_theorem_3_1`,
  `Papers.«toc-v005a003».nonvacuity_lemma_3_2`,
  `Papers.«toc-v005a003».nonvacuity_lemma_3_3`: unconditional non-degenerate joint-hypothesis
  witnesses on concrete finite fields and quadratic polynomials.
-/

public section

namespace Papers.toc_v005a003

open Finset Cslib.Probability.PMF
open scoped BigOperators

section MainTheorems

private theorem theorem_3_1_of_le_two {F : Type*} [Field F] [Fintype F] {e : AddChar F ℂ}
    (he : e ≠ 1) {r n : ℕ} {G : (Fin r → Bool) → (Fin n → F)} :
    ∀ (d : ℕ) {ε : ℝ}, 0 < ε → ε ≤ 2 →
      IsSmallBiasGen e G ((ε / 10) ^ (4 ^ d)) →
      IsPRGDeg e (sumCopiesGen G (2 ^ d)) d ε := by
  intro d
  induction d with
  | zero =>
    intro ε hε _ _
    rw [isPRGDeg_iff, isPseudorandomDeg_zero_iff]
    exact hε
  | succ d ih =>
    intro ε hε hε2 hG
    cases d with
    | zero =>
      rw [isPRGDeg_iff]
      have hG1 : IsSmallBiasGen e G ε := by
        refine hG.mono ?_
        have h10 : (ε / 10) ^ (4 ^ 1) = ε * (ε ^ 3 / 10000) := by ring
        rw [h10]
        have hsmall : ε ^ 3 / 10000 ≤ 1 := by
          have : ε ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ hε.le hε2 3
          linarith
        nlinarith
      rw [isSmallBiasGen_iff, isSmallBiasDist_iff_isPseudorandomDeg_one] at hG1
      have hdist :
          (uniformOfFintype (Fin (r * 2 ^ 1) → Bool)).map (sumCopiesGen G (2 ^ 1)) =
            addDist ((uniformOfFintype (Fin r → Bool)).map G)
              ((uniformOfFintype (Fin r → Bool)).map G) := by
        change (uniformOfFintype (Fin (r * (1 + 1)) → Bool)).map (sumCopiesGen G (1 + 1)) = _
        rw [map_sumCopiesGen_add, map_sumCopiesGen_one]
      rw [hdist]
      exact observation_3_4 hG1
    | succ d' =>
      set d₁ : ℕ := d' + 1
      set ε' : ℝ := 10 * (ε / 10) ^ 4
      have hε'_pos : 0 < ε' := by positivity
      have hε'_le2 : ε' ≤ 2 := by
        have hpow : (ε / 10) ^ 4 ≤ (2 / 10 : ℝ) ^ 4 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 4
        have : 10 * (2 / 10 : ℝ) ^ 4 ≤ 2 := by norm_num
        simp only [ε']
        linarith
      have hpow_eq : (ε' / 10) ^ (4 ^ d₁) = (ε / 10) ^ (4 ^ (d₁ + 1)) := by
        have hdiv : ε' / 10 = (ε / 10) ^ 4 := by simp only [ε']; ring
        rw [hdiv, ← pow_mul, ← pow_succ']
      have hG' : IsSmallBiasGen e G ((ε' / 10) ^ (4 ^ d₁)) := by
        rwa [hpow_eq]
      have hD' : IsPseudorandomDeg e
          ((uniformOfFintype (Fin (r * 2 ^ d₁) → Bool)).map (sumCopiesGen G (2 ^ d₁))) d₁ ε' := by
        simpa only [isPRGDeg_iff] using ih hε'_pos hε'_le2 hG'
      set D' := (uniformOfFintype (Fin (r * 2 ^ d₁) → Bool)).map (sumCopiesGen G (2 ^ d₁))
      have hdist :
          (uniformOfFintype (Fin (r * 2 ^ (d₁ + 1)) → Bool)).map (sumCopiesGen G (2 ^ (d₁ + 1))) =
            addDist D' D' := by
        have h2pow : 2 ^ (d₁ + 1) = 2 ^ d₁ + 2 ^ d₁ := by rw [pow_succ, mul_two]
        rw [h2pow, map_sumCopiesGen_add]
      rw [isPRGDeg_iff, hdist, isPseudorandomDeg_iff]
      intro p hp
      by_cases hsmall : ∀ α : Fin n → F, ‖polyFourierCoeff e p α‖ < ε ^ 2 / 10
      · have hε'_le400 : ε' ≤ ε ^ 4 / 400 := by
          have : ε' = ε ^ 4 / 1000 := by simp only [ε']; ring
          have hε4 : 0 ≤ ε ^ 4 := by positivity
          linarith
        have hD'400 : IsPseudorandomDeg e D' ((d₁ + 1) - 1) (ε ^ 4 / 400) := by
          simpa using hD'.mono hε'_le400
        exact lemma_3_2 he hε hp hsmall hD'400
      · push Not at hsmall
        obtain ⟨α, hα⟩ := hsmall
        have hε'_le10 : ε' ≤ ε ^ 3 / 10 := by
          have : ε' = ε ^ 4 / 1000 := by simp only [ε']; ring
          have hε3 : 0 < ε ^ 3 := by positivity
          nlinarith
        have hD'10 : IsPseudorandomDeg e D' ((d₁ + 1) - 1) (ε ^ 3 / 10) := by
          simpa using hD'.mono hε'_le10
        refine isPseudorandomAgainst_addDist_of_forall_shift fun y ↦ ?_
        have hpy_deg : (shiftPoly p y).totalDegree ≤ d₁ + 1 :=
          (totalDegree_shiftPoly_le p y).trans hp
        have hpy_large : ∃ β : Fin n → F, ε ^ 2 / 10 ≤ ‖polyFourierCoeff e (shiftPoly p y) β‖ :=
          ⟨α, by rwa [norm_polyFourierCoeff_shiftPoly]⟩
        exact lemma_3_3 hε (by omega : 2 ≤ d₁ + 1) hpy_deg hpy_large hD'10

/-- **Theorem 3.1**: Let `G : {0, 1}ʳ → Fⁿ` be a small-bias generator over `Fⁿ` with error
`(ε / 10)^(4ᵈ)` (`ε > 0`). Then the sum of `2ᵈ` independent copies of `G`,
`G'(x₁, ..., x_{2ᵈ}) = G(x₁) + ... + G(x_{2ᵈ})`, is a PRG against degree-`d` polynomials with
error `ε`. -/
theorem theorem_3_1 {F : Type*} [Field F] [Fintype F] {e : AddChar F ℂ} (he : e ≠ 1)
    {r n d : ℕ} {ε : ℝ} (hε : 0 < ε) {G : (Fin r → Bool) → (Fin n → F)}
    (hG : IsSmallBiasGen e G ((ε / 10) ^ (4 ^ d))) :
    IsPRGDeg e (sumCopiesGen G (2 ^ d)) d ε := by
  by_cases hε2 : ε ≤ 2
  · exact theorem_3_1_of_le_two he d hε hε2 hG
  · push Not at hε2
    rw [isPRGDeg_iff, isPseudorandomDeg_iff]
    intro p _
    rw [isPseudorandomAgainst_iff]
    have h1 : ‖pmfExpect
        ((uniformOfFintype (Fin (r * 2 ^ d) → Bool)).map (sumCopiesGen G (2 ^ d)))
        (fun x ↦ e (MvPolynomial.eval x p))‖ ≤ 1 :=
      norm_pmfExpect_le_of_le _ fun x ↦ (norm_addChar_eq_one e _).le
    have h2 : ‖pmfExpect (uniformOfFintype (Fin n → F))
        (fun x ↦ e (MvPolynomial.eval x p))‖ ≤ 1 :=
      norm_pmfExpect_le_of_le _ fun x ↦ (norm_addChar_eq_one e _).le
    calc ‖_ - _‖
        ≤ ‖pmfExpect
            ((uniformOfFintype (Fin (r * 2 ^ d) → Bool)).map (sumCopiesGen G (2 ^ d)))
            (fun x ↦ e (MvPolynomial.eval x p))‖ +
          ‖pmfExpect (uniformOfFintype (Fin n → F))
            (fun x ↦ e (MvPolynomial.eval x p))‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add h1 h2
      _ < ε := by linarith

/-- **Theorem 1.1 (Part 1 — small-bias sum with explicit constant `c = 9`)**: for `d ≥ 1` and
`0 < ε ≤ 1 / 2`, if `G` is a small-bias generator over `Fⁿ` with error `ε^(2^(9 d))`, then the
sum of `2ᵈ` independent copies of `G` is a PRG against degree-`d` polynomials with error `ε`. -/
theorem theorem_1_1_sum_smallBias {F : Type*} [Field F] [Fintype F] {e : AddChar F ℂ} (he : e ≠ 1)
    {r n d : ℕ} {ε : ℝ} (hd : 1 ≤ d) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    {G : (Fin r → Bool) → (Fin n → F)} (hG : IsSmallBiasGen e G (ε ^ (2 ^ (9 * d)))) :
    IsPRGDeg e (sumCopiesGen G (2 ^ d)) d ε := by
  refine theorem_3_1 he hε0 (hG.mono ?_)
  have h5 : ε ^ 5 ≤ ε / 10 := by
    have h4 : ε ^ 4 ≤ (1 / 2 : ℝ) ^ 4 := pow_le_pow_left₀ hε0.le hε1 4
    have h16 : (1 / 2 : ℝ) ^ 4 ≤ 1 / 10 := by norm_num
    nlinarith [show ε ^ 5 = ε * ε ^ 4 by ring]
  have hpow1 : ε ^ (5 * 4 ^ d) ≤ (ε / 10) ^ (4 ^ d) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) h5 (4 ^ d)
  have hexp : 5 * 4 ^ d ≤ 2 ^ (9 * d) := by
    have h4eq : 4 ^ d = 2 ^ (2 * d) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    have h7 : 5 ≤ 2 ^ (7 * d) := by
      calc 5 ≤ 2 ^ 7 := by norm_num
        _ = 2 ^ (7 * 1) := by norm_num
        _ ≤ 2 ^ (7 * d) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 7 hd)
    rw [h4eq]
    calc 5 * 2 ^ (2 * d) ≤ 2 ^ (7 * d) * 2 ^ (2 * d) := Nat.mul_le_mul_right _ h7
      _ = 2 ^ (7 * d + 2 * d) := (pow_add 2 _ _).symm
      _ = 2 ^ (9 * d) := by ring_nf
  have hpow2 : ε ^ (2 ^ (9 * d)) ≤ ε ^ (5 * 4 ^ d) :=
    pow_le_pow_of_le_one hε0.le (by linarith) hexp
  exact hpow2.trans hpow1

private theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]
      norm_num
    have hlt4 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpos : 0 ≤ Real.exp (1 / 2 : ℝ) := (Real.exp_pos _).le
    nlinarith
  calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
    _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) hexp

/-- **Theorem 1.1 (Part 2 — seed length in natural logarithm, `c = 9`)**: for every finite field
`F`, `n ≥ 1`, `d ≥ 1`, and `0 < ε ≤ 1 / 2`, there exists a PRG `G' : {0, 1}^R → Fⁿ` against
degree-`d` polynomials with error `ε` using `R ≤ 2^(9 d) * log(|F| n / ε)` random bits. -/
theorem theorem_1_1_seed_length {F : Type*} [Field F] [Fintype F] {e : AddChar F ℂ} (he : e ≠ 1)
    {n d : ℕ} {ε : ℝ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ (R : ℕ) (G' : (Fin R → Bool) → (Fin n → F)),
      (R : ℝ) ≤ (2 : ℝ) ^ (9 * d) * Real.log ((Fintype.card F : ℝ) * (n : ℝ) / ε) ∧
      IsPRGDeg e G' d ε := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq2 : 2 ≤ q := by
    have hcard : 2 ≤ Fintype.card F := Fintype.one_lt_card
    change (2 : ℝ) ≤ (Fintype.card F : ℝ)
    exact_mod_cast hcard
  have hq0 : 0 < q := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set δ : ℝ := (ε / 10) ^ (4 ^ d)
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
  obtain ⟨r, G, h2r_le, hG⟩ := exists_smallBiasGen he hn hδ0 hδ1
  refine ⟨r * 2 ^ d, sumCopiesGen G (2 ^ d), ?_, theorem_3_1 he hε0 hG⟩
  set L : ℝ := Real.log (q * (n : ℝ) / ε)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_q_ge : Real.log 2 ≤ Real.log q := Real.log_le_log (by norm_num) hq2
  have hlog_n_ge : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hlog_inv_ge : Real.log 2 ≤ Real.log (1 / ε) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε0]; linarith)
  have hL_eq : L = Real.log q + Real.log (n : ℝ) + Real.log (1 / ε) := by
    simp only [L]
    rw [Real.log_div (by positivity) hε0.ne', Real.log_mul hq0.ne' hn0.ne',
      Real.log_div one_ne_zero hε0.ne', Real.log_one, zero_sub]
    ring
  have hL_ge : 2 * Real.log 2 ≤ L := by linarith
  have hL_nonneg : 0 ≤ L := by linarith
  have hlog_lhs : (r : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ r) := by
    rw [Real.log_pow]
  have hlog_rhs :
      Real.log (90 * q ^ 2 * (n : ℝ) ^ 2 / δ ^ 3) =
        Real.log 90 + 2 * Real.log q + 2 * Real.log (n : ℝ) +
          3 * (4 ^ d : ℝ) * (Real.log 10 + Real.log (1 / ε)) := by
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    have hlogδ : Real.log δ = -((4 ^ d : ℝ) * (Real.log 10 + Real.log (1 / ε))) := by
      simp only [δ]
      rw [Real.log_pow, Real.log_div hε0.ne' (by norm_num),
        Real.log_div one_ne_zero hε0.ne', Real.log_one, zero_sub]
      push_cast
      ring
    rw [hlogδ]
    ring
  have hlog_ineq : (r : ℝ) * Real.log 2 ≤
      Real.log 90 + 2 * Real.log q + 2 * Real.log (n : ℝ) +
        3 * (4 ^ d : ℝ) * (Real.log 10 + Real.log (1 / ε)) := by
    rw [hlog_lhs, ← hlog_rhs]
    exact Real.log_le_log (by positivity) h2r_le
  have hlog90 : Real.log 90 ≤ 7 * Real.log 2 := by
    calc Real.log 90 ≤ Real.log ((2 : ℝ) ^ 7) := Real.log_le_log (by norm_num) (by norm_num)
      _ = 7 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have hlog10 : Real.log 10 ≤ 4 * Real.log 2 := by
    calc Real.log 10 ≤ Real.log ((2 : ℝ) ^ 4) := Real.log_le_log (by norm_num) (by norm_num)
      _ = 4 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have hlog10_inv : Real.log 10 + Real.log (1 / ε) ≤ 5 * L := by
    have h1 : Real.log (1 / ε) ≤ L := by linarith
    linarith
  have h4d_ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ d := by
    have : 1 ≤ 4 ^ d := Nat.one_le_pow d 4 (by norm_num)
    exact_mod_cast this
  have hr_log2 : (r : ℝ) * Real.log 2 ≤ 21 * (4 : ℝ) ^ d * L := by
    have h90_L : Real.log 90 ≤ 4 * L := by linarith
    have hqn_L : 2 * Real.log q + 2 * Real.log (n : ℝ) ≤ 2 * L := by linarith
    have hterm : 3 * (4 : ℝ) ^ d * (Real.log 10 + Real.log (1 / ε)) ≤ 15 * (4 : ℝ) ^ d * L := by
      have hpos : 0 ≤ 3 * (4 : ℝ) ^ d := by positivity
      calc 3 * (4 : ℝ) ^ d * (Real.log 10 + Real.log (1 / ε))
          ≤ 3 * (4 : ℝ) ^ d * (5 * L) := mul_le_mul_of_nonneg_left hlog10_inv hpos
        _ = 15 * (4 : ℝ) ^ d * L := by ring
    have h6 : 6 * L ≤ 6 * (4 : ℝ) ^ d * L := by nlinarith
    linarith
  have hr_le : (r : ℝ) ≤ 42 * (4 : ℝ) ^ d * L := by
    have hhalf := half_le_log_two
    have h1 : (r : ℝ) * (1 / 2 : ℝ) ≤ (r : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg r)
    linarith
  have h2pow : 42 * (4 : ℝ) ^ d * (2 : ℝ) ^ d ≤ (2 : ℝ) ^ (9 * d) := by
    have h8 : (4 : ℝ) ^ d * (2 : ℝ) ^ d = (2 : ℝ) ^ (3 * d) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
      congr 1
      ring
    have h64 : (42 : ℝ) ≤ (2 : ℝ) ^ (6 * d) := by
      have hnat : 64 ≤ 2 ^ (6 * d) := by
        calc 64 = 2 ^ (6 * 1) := by norm_num
          _ ≤ 2 ^ (6 * d) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 6 hd)
      have hR : (64 : ℝ) ≤ (2 : ℝ) ^ (6 * d) := by exact_mod_cast hnat
      linarith
    rw [mul_assoc, h8]
    calc 42 * (2 : ℝ) ^ (3 * d)
        ≤ (2 : ℝ) ^ (6 * d) * (2 : ℝ) ^ (3 * d) :=
          mul_le_mul_of_nonneg_right h64 (by positivity)
      _ = (2 : ℝ) ^ (6 * d + 3 * d) := (pow_add 2 _ _).symm
      _ = (2 : ℝ) ^ (9 * d) := by ring_nf
  push_cast
  calc (r : ℝ) * (2 : ℝ) ^ d
      ≤ (42 * (4 : ℝ) ^ d * L) * (2 : ℝ) ^ d :=
        mul_le_mul_of_nonneg_right hr_le (by positivity)
    _ = (42 * (4 : ℝ) ^ d * (2 : ℝ) ^ d) * L := by ring
    _ ≤ (2 : ℝ) ^ (9 * d) * L := mul_le_mul_of_nonneg_right h2pow hL_nonneg

/-- **Theorem 1.1 (Part 2 — base-2 logarithm form, `c = 9`)**: same seed-length bound expressed
using `Real.logb 2 (|F| n / ε)`. -/
theorem theorem_1_1_seed_length_logb2 {F : Type*} [Field F] [Fintype F] {e : AddChar F ℂ}
    (he : e ≠ 1) {n d : ℕ} {ε : ℝ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ (R : ℕ) (G' : (Fin R → Bool) → (Fin n → F)),
      (R : ℝ) ≤ (2 : ℝ) ^ (9 * d) * Real.logb 2 ((Fintype.card F : ℝ) * (n : ℝ) / ε) ∧
      IsPRGDeg e G' d ε := by
  obtain ⟨R, G', hR, hPRG⟩ := theorem_1_1_seed_length he hn hd hε0 hε1
  refine ⟨R, G', hR.trans ?_, hPRG⟩
  rw [Real.logb]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    calc Real.log 2 ≤ Real.log (Real.exp 1) :=
          Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
      _ = 1 := Real.log_exp 1
  have hL_nonneg : 0 ≤ Real.log ((Fintype.card F : ℝ) * (n : ℝ) / ε) := by
    refine Real.log_nonneg ?_
    have hq2 : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [le_div_iff₀ hε0]
    nlinarith
  have hdiv : Real.log ((Fintype.card F : ℝ) * (n : ℝ) / ε) ≤
      Real.log ((Fintype.card F : ℝ) * (n : ℝ) / ε) / Real.log 2 :=
    le_div_iff₀ hlog2_pos |>.mpr (mul_le_of_le_one_right hL_nonneg hlog2_le1)
  exact mul_le_mul_of_nonneg_left hdiv (by positivity)

/-- **Theorem 1.1**: There exists a global constant `c > 0` such that:
1. The sum of `2ᵈ` independent copies of any small-bias generator with error `ε^(2^(c d))` is a
   PRG against degree-`d` polynomials with error `ε` (for `d ≥ 1`, `0 < ε ≤ 1 / 2`).
2. For every finite field `F`, `n ≥ 1`, `d ≥ 1`, and `0 < ε ≤ 1 / 2`, there exists a PRG against
   degree-`d` polynomials over `Fⁿ` with error `ε` using at most `2^(c d) * log(|F| n / ε)` random
   seed bits. -/
theorem theorem_1_1.{u} :
    ∃ c : ℕ, 0 < c ∧
      (∀ {F : Type u} [Field F] [Fintype F] {e : AddChar F ℂ}, e ≠ 1 →
        ∀ {r n d : ℕ} {ε : ℝ}, 1 ≤ d → 0 < ε → ε ≤ 1 / 2 →
        ∀ {G : (Fin r → Bool) → (Fin n → F)},
          IsSmallBiasGen e G (ε ^ (2 ^ (c * d))) →
          IsPRGDeg e (sumCopiesGen G (2 ^ d)) d ε) ∧
      (∀ {F : Type u} [Field F] [Fintype F] {e : AddChar F ℂ}, e ≠ 1 →
        ∀ {n d : ℕ} {ε : ℝ}, 1 ≤ n → 1 ≤ d → 0 < ε → ε ≤ 1 / 2 →
          ∃ (R : ℕ) (G' : (Fin R → Bool) → (Fin n → F)),
            (R : ℝ) ≤ (2 : ℝ) ^ (c * d) * Real.log ((Fintype.card F : ℝ) * (n : ℝ) / ε) ∧
            IsPRGDeg e G' d ε) :=
  ⟨9, by norm_num,
    fun {_F} _ _ {_e} he {_r _n _d _ε} hd hε0 hε1 {_G} hG ↦
      theorem_1_1_sum_smallBias he hd hε0 hε1 hG,
    fun {_F} _ _ {_e} he {_n _d _ε} hn hd hε0 hε1 ↦
      theorem_1_1_seed_length he hn hd hε0 hε1⟩

end MainTheorems

section NonVacuityWitnesses

private noncomputable def zmodExpChar (p : ℕ) [NeZero p] : AddChar (ZMod p) ℂ where
  toFun x := Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (p : ℂ))
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by
    have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
    have hval : ((a + b).val : ℂ) =
        (a.val : ℂ) + (b.val : ℂ) - (p : ℂ) * (((a.val + b.val) / p : ℕ) : ℂ) := by
      have hnat : (a + b).val + p * ((a.val + b.val) / p) = a.val + b.val := by
        rw [ZMod.val_add, add_comm, Nat.div_add_mod]
      have hC : ((a + b).val : ℂ) + (p : ℂ) * (((a.val + b.val) / p : ℕ) : ℂ) =
          (a.val : ℂ) + (b.val : ℂ) := by exact_mod_cast hnat
      linear_combination hC
    have hexp :
        2 * Real.pi * Complex.I * ((a + b).val : ℂ) / (p : ℂ) =
          (2 * Real.pi * Complex.I * (a.val : ℂ) / (p : ℂ) +
            2 * Real.pi * Complex.I * (b.val : ℂ) / (p : ℂ)) -
          (((a.val + b.val) / p : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hval]
      field_simp [hp0]
    rw [hexp, Complex.exp_sub, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I,
      one_pow, div_one]

private theorem zmodExpChar_ne_one (p : ℕ) [NeZero p] (hp : 2 ≤ p) :
    zmodExpChar p ≠ 1 := by
  intro h
  have h1 := congrArg (fun φ : AddChar (ZMod p) ℂ ↦ φ 1) h
  change Complex.exp (2 * Real.pi * Complex.I * ((1 : ZMod p).val : ℂ) / (p : ℂ)) = 1 at h1
  have : Fact (1 < p) := ⟨by omega⟩
  rw [ZMod.val_one, Nat.cast_one, mul_one, Complex.exp_eq_one_iff] at h1
  obtain ⟨k, hk⟩ := h1
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hdiv : (1 : ℂ) / (p : ℂ) = (k : ℂ) := by
    have hk' : 2 * Real.pi * Complex.I * (1 / (p : ℂ)) = 2 * Real.pi * Complex.I * (k : ℂ) := by
      linear_combination hk
    exact mul_left_cancel₀ hpi hk'
  have hmul : (1 : ℂ) = (k : ℂ) * (p : ℂ) := by
    rwa [div_eq_iff hp0] at hdiv
  have hint : (1 : ℤ) = k * (p : ℤ) := by
    exact_mod_cast hmul
  have hdvd : (p : ℤ) ∣ 1 := ⟨k, by linarith⟩
  have hle : (p : ℤ) ≤ 1 := Int.le_of_dvd (by norm_num) hdvd
  omega

private theorem norm_polyFourierCoeff_mul_X0_X1 {F : Type*} [Field F] [Fintype F]
    {e : AddChar F ℂ} (he : e ≠ 1) (α : Fin 2 → F) :
    ‖polyFourierCoeff e (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) F) α‖ =
      (Fintype.card F : ℝ)⁻¹ := by
  classical
  let e2 : F × F ≃ (Fin 2 → F) :=
    { toFun := fun p i ↦ if i = 0 then p.1 else p.2
      invFun := fun x ↦ (x 0, x 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun x ↦ funext fun i ↦ by fin_cases i <;> rfl }
  rw [polyFourierCoeff_eq_pmfExpect, ← pmfExpect_uniformOfFintype_equiv e2,
    pmfExpect_uniformOfFintype, Fintype.sum_prod_type]
  have hterm : ∀ x₀ x₁ : F,
      e (MvPolynomial.eval (e2 (x₀, x₁)) (MvPolynomial.X 0 * MvPolynomial.X 1) -
          dotProduct α (e2 (x₀, x₁))) =
        e (-(α 0 * x₀)) * e (x₁ * (x₀ - α 1)) := by
    intro x₀ x₁
    rw [← AddChar.map_add_eq_mul]
    congr 1
    simp [e2, dotProduct, Fin.sum_univ_two]
    ring
  simp_rw [hterm, ← Finset.mul_sum, sum_addChar_mulShift he]
  have hsum :
      ∑ x₀ : F, e (-(α 0 * x₀)) * (if x₀ - α 1 = 0 then (Fintype.card F : ℂ) else 0) =
        e (-(α 0 * α 1)) * (Fintype.card F : ℂ) := by
    rw [Finset.sum_eq_single (α 1)]
    · simp
    · intro x₀ _ hne
      have hsub : x₀ - α 1 ≠ 0 := sub_ne_zero.mpr hne
      simp [hsub]
    · intro h; exact absurd (Finset.mem_univ (α 1)) h
  rw [hsum, Fintype.card_prod]
  have hq0 : (Fintype.card F : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := F)).ne'
  have hsimp :
      (((Fintype.card F * Fintype.card F : ℕ) : ℝ) : ℂ)⁻¹ *
          (e (-(α 0 * α 1)) * (Fintype.card F : ℂ)) =
        ((Fintype.card F : ℝ)⁻¹ : ℂ) * e (-(α 0 * α 1)) := by
    push_cast
    field_simp [hq0]
  rw [hsimp, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _),
    norm_addChar_eq_one, mul_one]

/-- Unconditional non-degenerate joint-hypothesis witness for Theorem 3.1: over a finite field
of size `3` (`n = 2`, `d = 2`, `ε = 1 / 2`), there exist a non-trivial character `e` and an
explicit small-bias generator `G` with error `(ε / 10)^(4^2)` whose `2^2`-fold sum is a PRG
against degree-`2` polynomials with error `1 / 2`. -/
theorem nonvacuity_theorem_3_1 :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F), Fintype.card F = 3 ∧
      ∃ (e : AddChar F ℂ) (r : ℕ) (G : (Fin r → Bool) → (Fin 2 → F)),
        e ≠ 1 ∧
        IsSmallBiasGen e G (((1 / 2 : ℝ) / 10) ^ (4 ^ 2)) ∧
        IsPRGDeg e (sumCopiesGen G (2 ^ 2)) 2 (1 / 2) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let e : AddChar (ZMod 3) ℂ := zmodExpChar 3
  have he : e ≠ 1 := zmodExpChar_ne_one 3 (by norm_num)
  obtain ⟨r, G, _, hG⟩ := exists_smallBiasGen he (n := 2) (by norm_num)
    (δ := ((1 / 2 : ℝ) / 10) ^ (4 ^ 2)) (by positivity) (by norm_num)
  exact ⟨ZMod 3, inferInstance, inferInstance, ZMod.card 3, e, r, G, he, hG,
    theorem_3_1 he (by norm_num) hG⟩

/-- Unconditional non-degenerate joint-hypothesis witness for Lemma 3.2: over a finite field
of size `41` (`n = 2`, `d = 2`, `ε = 1 / 2`), the quadratic polynomial `p(x₀, x₁) = x₀ * x₁`
has all Fourier coefficients strictly below `(1 / 2)² / 10 = 1 / 40` (each has modulus `1 / 41`),
and a bit-string small-bias generator output `D` satisfies the degree-`1` pseudorandomness
hypothesis. -/
theorem nonvacuity_lemma_3_2 :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F), Fintype.card F = 41 ∧
      ∃ (e : AddChar F ℂ) (p : MvPolynomial (Fin 2) F) (D : PMF (Fin 2 → F)),
        e ≠ 1 ∧ p.totalDegree = 2 ∧
        (∀ α : Fin 2 → F, ‖polyFourierCoeff e p α‖ < (1 / 2 : ℝ) ^ 2 / 10) ∧
        IsPseudorandomDeg e D (2 - 1) ((1 / 2 : ℝ) ^ 4 / 400) ∧
        IsPseudorandomAgainst e (addDist D D) p (1 / 2) := by
  have : Fact (Nat.Prime 41) := ⟨by decide⟩
  let e : AddChar (ZMod 41) ℂ := zmodExpChar 41
  have he : e ≠ 1 := zmodExpChar_ne_one 41 (by norm_num)
  let p : MvPolynomial (Fin 2) (ZMod 41) := MvPolynomial.X 0 * MvPolynomial.X 1
  have hp_deg : p.totalDegree = 2 := by
    have hmon : p =
        MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (1 : ZMod 41) := by
      simp [p, MvPolynomial.X]
    rw [hmon, MvPolynomial.totalDegree_monomial _ one_ne_zero,
      Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
  have hsmall : ∀ α : Fin 2 → ZMod 41, ‖polyFourierCoeff e p α‖ < (1 / 2 : ℝ) ^ 2 / 10 := by
    intro α
    rw [norm_polyFourierCoeff_mul_X0_X1 he α, ZMod.card]
    norm_num
  obtain ⟨r, G, _, hG⟩ := exists_smallBiasGen he (n := 2) (by norm_num)
    (δ := (1 / 2 : ℝ) ^ 4 / 400) (by positivity) (by norm_num)
  let D : PMF (Fin 2 → ZMod 41) := (uniformOfFintype (Fin r → Bool)).map G
  have hD : IsPseudorandomDeg e D (2 - 1) ((1 / 2 : ℝ) ^ 4 / 400) := by
    rw [isSmallBiasGen_iff, isSmallBiasDist_iff_isPseudorandomDeg_one] at hG
    exact hG
  exact ⟨ZMod 41, inferInstance, inferInstance, ZMod.card 41, e, p, D,
    he, hp_deg, hsmall, hD, lemma_3_2 he (by norm_num) hp_deg.le hsmall hD⟩

/-- Unconditional non-degenerate joint-hypothesis witness for Lemma 3.3: over a finite field
of size `3` (`n = 2`, `d = 2`, `ε = 1 / 2`), the quadratic polynomial `p(x₀, x₁) = x₀ * x₁`
has a Fourier coefficient of modulus `1 / 3 ≥ (1 / 2)² / 10 = 1 / 40`, and a bit-string
small-bias generator output `D` satisfies the degree-`1` pseudorandomness hypothesis. -/
theorem nonvacuity_lemma_3_3 :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F), Fintype.card F = 3 ∧
      ∃ (e : AddChar F ℂ) (p : MvPolynomial (Fin 2) F) (D : PMF (Fin 2 → F)),
        e ≠ 1 ∧ p.totalDegree = 2 ∧
        (∃ α : Fin 2 → F, (1 / 2 : ℝ) ^ 2 / 10 ≤ ‖polyFourierCoeff e p α‖) ∧
        IsPseudorandomDeg e D (2 - 1) ((1 / 2 : ℝ) ^ 3 / 10) ∧
        IsPseudorandomAgainst e D p (1 / 2) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let e : AddChar (ZMod 3) ℂ := zmodExpChar 3
  have he : e ≠ 1 := zmodExpChar_ne_one 3 (by norm_num)
  let p : MvPolynomial (Fin 2) (ZMod 3) := MvPolynomial.X 0 * MvPolynomial.X 1
  have hp_deg : p.totalDegree = 2 := by
    have hmon : p =
        MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (1 : ZMod 3) := by
      simp [p, MvPolynomial.X]
    rw [hmon, MvPolynomial.totalDegree_monomial _ one_ne_zero,
      Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
  have hlarge : ∃ α : Fin 2 → ZMod 3, (1 / 2 : ℝ) ^ 2 / 10 ≤ ‖polyFourierCoeff e p α‖ := by
    refine ⟨0, ?_⟩
    rw [norm_polyFourierCoeff_mul_X0_X1 he 0, ZMod.card]
    norm_num
  obtain ⟨r, G, _, hG⟩ := exists_smallBiasGen he (n := 2) (by norm_num)
    (δ := (1 / 2 : ℝ) ^ 3 / 10) (by positivity) (by norm_num)
  let D : PMF (Fin 2 → ZMod 3) := (uniformOfFintype (Fin r → Bool)).map G
  have hD : IsPseudorandomDeg e D (2 - 1) ((1 / 2 : ℝ) ^ 3 / 10) := by
    rw [isSmallBiasGen_iff, isSmallBiasDist_iff_isPseudorandomDeg_one] at hG
    exact hG
  exact ⟨ZMod 3, inferInstance, inferInstance, ZMod.card 3, e, p, D,
    he, hp_deg, hlarge, hD, lemma_3_3 (by norm_num) (by norm_num) hp_deg.le hlarge hD⟩

end NonVacuityWitnesses

end Papers.toc_v005a003
