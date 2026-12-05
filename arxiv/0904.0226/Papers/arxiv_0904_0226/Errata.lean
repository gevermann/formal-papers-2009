module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Wu, Nihar Jindal, "Coding versus ARQ
   in Fading Channels: How reliable should the PHY be?", arXiv:0904.0226v2 (submitted 2009-04-01,
   revised 2010-03-30), https://arxiv.org/abs/0904.0226. Original paper copyright (c) 2009-2010
   Peng Wu and Nihar Jindal, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0904_0226.NoisyFeedbackAndHARQ

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Compiling Counterexamples for Compiled Source Discrepancies (`arXiv:0904.0226v2`)

Constructs compiling counterexamples on the canonical Rayleigh block-fading carriers of
`ChannelModel.lean`, `IdealARQ.lean`, and `NoisyFeedbackAndHARQ.lean` for the two typographical
formula discrepancies in `draft_reliability_rev.tex`:

1. **Section III, Eq. (6)**: The paper prints
   $\varepsilon^\star(\snr, 1) = 1 - e^{(1 - \snr)/(\snr \cdot W(\snr))}$ with `1 - \snr` in the
   numerator instead of `W(\snr) - \snr`. For every $0 < \snr < 1$ (for example, $\snr = 1/2$),
   the printed formula is strictly negative (outside $[0, 1]$), and it disagrees with the true
   unique maximizer `optimalOutageProbOne snr` for every $\snr > 0$ with $\snr \neq e$.
2. **Section V, Theorem 1**: The theorem statement writes that the optimal initial rate with HARQ
   is upper bounded by $1/M$ times the optimal non-HARQ rate for diversity order $ML$, inverting
   the factor $M$ from its own proof (Eq. (32), which proves
   $R_{\mathrm{init}}^\star / M \le R_{\mathrm{non\text{-}HARQ}}^\star(\snr, ML)$,
   i.e. $R_{\mathrm{init}}^\star \le M \cdot R_{\mathrm{non\text{-}HARQ}}^\star(\snr, ML)$).
   At $\snr = 1048576$, $L = 1$, $M = 2$, optimal non-HARQ and HARQ rates unconditionally exist,
   and any optimal non-HARQ rate at diversity order $2$ satisfies
   $R_{\mathrm{non\text{-}HARQ}}^\star < 22$, whereas
   $\eta_{\mathrm{HARQ}}(1048576, 1, 2, 14) > 13$, so
   $\frac{1}{2} R_{\mathrm{non\text{-}HARQ}}^\star < 11 < 13 < R_{\mathrm{init}}^\star$, refuting
   $R_{\mathrm{init}}^\star \le \frac{1}{2} R_{\mathrm{non\text{-}HARQ}}^\star$.

## Main declarations

* `Papers.«arxiv-0904.0226».paperFormulaEq6`: the printed formula from Section III, Eq. (6).
* `Papers.«arxiv-0904.0226».erratum_eq6_neg_at_half` and
  `Papers.«arxiv-0904.0226».erratum_eq6_ne_optimalOutageProbOne`: counterexamples to Eq. (6).
* `Papers.«arxiv-0904.0226».erratum_theo1_counterexample`: unconditional counterexample (including
  existence of optimal rates) to the $1/M$ scaling factor in Theorem 1.

## Source correspondence

* `draft_reliability_rev.tex`:
  - Section III, Eq. (6) (lines 184–186): `paperFormulaEq6`, `erratum_eq6_neg_at_half`,
    `erratum_eq6_ne_optimalOutageProbOne`.
  - Section V, Theorem 1 (lines 758–761): `erratum_theo1_counterexample`.

## Formalization notes

See `Papers/arxiv-0904.0226/README.md` (section "Formalization Notes").
-/

@[expose] public section

noncomputable section

open Real Set

namespace Papers.arxiv_0904_0226

/-! ### Discrepancy 1: Section III, Eq. (6) (`1 - \snr` vs. `W_0(\snr) - \snr`) -/

/-- The printed formula $1 - \exp\bigl((1 - \snr)/(\snr \cdot W_0(\snr))\bigr)$ in Section III,
Eq. (6) of `draft_reliability_rev.tex`. -/
def paperFormulaEq6 (snr : ℝ) : ℝ :=
  1 - Real.exp ((1 - snr) / (snr * Real.lambertW snr))

/-- At $\snr = 1/2$, the printed formula in Eq. (6) evaluates to a strictly negative number and
therefore cannot be a valid packet error probability in $(0, 1)$. -/
theorem erratum_eq6_neg_at_half :
    paperFormulaEq6 (1 / 2) < 0 := by
  unfold paperFormulaEq6
  have hsnr : (0 : ℝ) < 1 / 2 := by norm_num
  have hw : 0 < Real.lambertW (1 / 2) := Real.lambertW_pos hsnr
  have hnum : (0 : ℝ) < 1 - 1 / 2 := by norm_num
  have hden : 0 < (1 / 2 : ℝ) * Real.lambertW (1 / 2) := mul_pos hsnr hw
  have hexp : 1 < Real.exp ((1 - 1 / 2) / ((1 / 2) * Real.lambertW (1 / 2))) :=
    Real.one_lt_exp_iff.2 (div_pos hnum hden)
  linarith

/-- For every $\snr > 0$ with $\snr \neq e$, the printed formula in Eq. (6) differs from the
true unique optimal outage probability `optimalOutageProbOne snr`. -/
theorem erratum_eq6_ne_optimalOutageProbOne {snr : ℝ} (hsnr : 0 < snr) (hne : snr ≠ Real.exp 1) :
    paperFormulaEq6 snr ≠ optimalOutageProbOne snr := by
  intro heq
  rw [paperFormulaEq6, optimalOutageProbOne_def] at heq
  have hexp_eq : (1 - snr) / (snr * Real.lambertW snr) =
      (Real.lambertW snr - snr) / (snr * Real.lambertW snr) :=
    Real.exp_injective (by linarith)
  have hw : 0 < Real.lambertW snr := Real.lambertW_pos hsnr
  have hden_ne : snr * Real.lambertW snr ≠ 0 := (mul_pos hsnr hw).ne'
  have hnum_eq : 1 - snr = Real.lambertW snr - snr :=
    (div_left_inj₀ hden_ne).1 hexp_eq
  have hw1 : Real.lambertW snr = 1 := by linarith
  have hsnr_e : snr = Real.exp 1 := by
    have hmul := Real.lambertW_mul_exp (x := snr) (by linarith [Real.exp_pos (-1)])
    rw [hw1, one_mul] at hmul
    exact hmul.symm
  exact hne hsnr_e

/-! ### Discrepancy 2: Section V, Theorem 1 (`1/M` vs. `M`) -/

private lemma harqGoodput_le_rate (snr : ℝ) (L : ℕ) {M : ℕ} (hM : 1 ≤ M)
    {R : ℝ} (hR : 0 ≤ R) :
    harqGoodput snr L M R ≤ R := by
  rw [harqGoodput_def]
  have hout0 : 0 ≤ harqPostOutageProb snr L M R := outageProb_nonneg _ _ _
  have hout1 : harqPostOutageProb snr L M R ≤ 1 := outageProb_le_one _ _ _
  have hT : 1 ≤ harqExpectedRounds snr L M R := (harqExpectedRounds_bounds snr L hM R).1
  calc R * (1 - harqPostOutageProb snr L M R) / harqExpectedRounds snr L M R
      ≤ R * (1 - harqPostOutageProb snr L M R) / 1 :=
        div_le_div_of_nonneg_left (mul_nonneg hR (by linarith)) zero_lt_one hT
    _ = R * (1 - harqPostOutageProb snr L M R) := div_one _
    _ ≤ R * 1 := mul_le_mul_of_nonneg_left (by linarith) hR
    _ = R := mul_one R

private lemma thirteen_lt_harqGoodput_counterexample :
    (13 : ℝ) < harqGoodput 1048576 1 2 14 := by
  rw [harqGoodput_def, harqPostOutageProb_def]
  have htwo : 2 * 1 = 2 := by norm_num
  have hdiv : (14 : ℝ) / (2 : ℕ) = 7 := by norm_num
  rw [htwo, hdiv]
  have hout2 := outageProb_two_le_erlangTwo (snr := 1048576) (R := 7) (by norm_num) (by norm_num)
  have h2pow : (2 : ℝ) ^ (2 * (7 : ℝ)) = 16384 := by norm_num
  rw [h2pow] at hout2
  have hexp_bound : (63 / 64 : ℝ) ≤ Real.exp (-(((16384 : ℝ) - 1) / 1048576)) := by
    have h1 := Real.add_one_le_exp (-(((16384 : ℝ) - 1) / 1048576))
    linarith
  have hsucc_ge :
      (63 / 64 : ℝ) ≤ 1 - outageProb 1048576 2 7 := by
    nlinarith [show (0 : ℝ) < 1 + ((16384 : ℝ) - 1) / 1048576 by norm_num]
  have hT_le : harqExpectedRounds 1048576 1 2 14 ≤ 65 / 64 := by
    rw [harqExpectedRounds_def]
    have hIcc : Finset.Icc 1 (2 - 1) = {1} := rfl
    rw [hIcc, Finset.sum_singleton, one_mul, Nat.cast_one, div_one]
    rw [outageProb_one_eq (by norm_num) (by norm_num)]
    have h2pow14 : (2 : ℝ) ^ (14 : ℝ) = 16384 := by norm_num
    rw [h2pow14]
    linarith
  have hT_pos : 0 < harqExpectedRounds 1048576 1 2 14 := by
    linarith [(harqExpectedRounds_bounds 1048576 1 (by norm_num : 1 ≤ 2) 14).1]
  calc (13 : ℝ) < (14 * (63 / 64)) / (65 / 64) := by norm_num
    _ ≤ (14 * (1 - outageProb 1048576 2 7)) / (65 / 64) :=
        div_le_div_of_nonneg_right (by linarith) (by norm_num)
    _ ≤ (14 * (1 - outageProb 1048576 2 7)) / harqExpectedRounds 1048576 1 2 14 :=
        div_le_div_of_nonneg_left (by linarith) hT_pos hT_le

private lemma rateGoodput_1048576_2_ten_gt :
    (6 : ℝ) < rateGoodput 1048576 2 10 := by
  rw [rateGoodput_def]
  have hout2 := outageProb_two_le_erlangTwo (snr := 1048576) (R := 10) (by norm_num) (by norm_num)
  have h2pow : (2 : ℝ) ^ (2 * (10 : ℝ)) = 1048576 := by norm_num
  rw [h2pow] at hout2
  have hexp_bound : (1 / 3 : ℝ) ≤ Real.exp (-(((1048576 : ℝ) - 1) / 1048576)) := by
    have harg : -(((1048576 : ℝ) - 1) / 1048576) = -((1048575 : ℝ) / 1048576) := by ring
    rw [harg, Real.exp_neg, ← one_div]
    have hexp_lt : Real.exp ((1048575 : ℝ) / 1048576) < 3 := by
      have hlt1 : Real.exp ((1048575 : ℝ) / 1048576) < Real.exp 1 :=
        Real.exp_lt_exp.2 (by norm_num)
      linarith [Real.exp_one_lt_d9]
    exact one_div_le_one_div_of_le (Real.exp_pos _) hexp_lt.le
  nlinarith [show (0 : ℝ) < 1 + ((1048576 : ℝ) - 1) / 1048576 by norm_num]

private lemma two_pow_ge_mul_64 {R : ℝ} (hR : 26 ≤ R) :
    33554432 * (R - 24) ≤ (2 : ℝ) ^ R := by
  have hsplit : (2 : ℝ) ^ R = (2 : ℝ) ^ (26 : ℝ) * (2 : ℝ) ^ (R - 26) := by
    rw [← Real.rpow_add zero_lt_two]
    ring_nf
  have h26 : (2 : ℝ) ^ (26 : ℝ) = 67108864 := by norm_num
  have hexp : (2 : ℝ) ^ (R - 26) = Real.exp ((R - 26) * Real.log 2) := by
    rw [Real.rpow_def_of_pos zero_lt_two, mul_comm]
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.add_one_le_exp (-Real.log 2)
    rw [Real.exp_neg, Real.exp_log zero_lt_two] at h
    linarith
  have hlin : 1 + (R - 26) / 2 ≤ (2 : ℝ) ^ (R - 26) := by
    rw [hexp]
    have h1 := Real.add_one_le_exp ((R - 26) * Real.log 2)
    have h2 : (R - 26) / 2 ≤ (R - 26) * Real.log 2 := by nlinarith
    linarith
  rw [hsplit, h26]
  nlinarith

/-- **Unconditional counterexample to the $1/M$ factor in Theorem 1 (Section V)**:
At $\snr = 1048576$, $L = 1$, $M = 2$, optimal non-HARQ ($M L = 2$) and HARQ ($L = 1, M = 2$)
rates unconditionally exist, and every pair of such optimal rates violates
`R_harq ≤ (1 / (2 : ℝ)) * R_nonharq` (in fact `(1 / (2 : ℝ)) * R_nonharq < 11 < 13 < R_harq`). -/
theorem erratum_theo1_counterexample :
    (∃ R_nonharq : ℝ, IsOptimalTxRate 1048576 2 R_nonharq) ∧
    (∃ R_harq : ℝ, IsOptimalHarqRate 1048576 1 2 R_harq) ∧
    ∀ R_nonharq R_harq : ℝ,
      IsOptimalTxRate 1048576 2 R_nonharq →
      IsOptimalHarqRate 1048576 1 2 R_harq →
      ¬ (R_harq ≤ (1 / (2 : ℝ)) * R_nonharq) := by
  refine ⟨exists_isOptimalTxRate (by norm_num) (by norm_num),
    exists_isOptimalHarqRate (by norm_num) (by norm_num) (by norm_num), ?_⟩
  intro R_nonharq R_harq hopt_nonharq hopt_harq hle
  have hR_nonharq_lt : R_nonharq < 22 := by
    by_contra! hge22
    have hgood_le : rateGoodput 1048576 2 R_nonharq ≤ 6 := by
      rw [rateGoodput_def]
      have hout := erlangTwo_le_outageProb_two (snr := 1048576) (R := R_nonharq)
        (by norm_num) (by linarith)
      set u : ℝ := 2 * ((2 : ℝ) ^ R_nonharq - 1) / 1048576
      have hneg : -2 * ((2 : ℝ) ^ R_nonharq - 1) / 1048576 = -u := by
        simp only [u]; ring
      rw [hneg] at hout
      change 1 - (1 + u) * Real.exp (-u) ≤ outageProb 1048576 2 R_nonharq at hout
      have h1 : 1 - outageProb 1048576 2 R_nonharq ≤ (1 + u) * Real.exp (-u) := by linarith
      have h2pow22 : (4194304 : ℝ) ≤ (2 : ℝ) ^ R_nonharq := by
        calc (4194304 : ℝ) = (2 : ℝ) ^ (22 : ℝ) := by norm_num
          _ ≤ (2 : ℝ) ^ R_nonharq := Real.rpow_le_rpow_of_exponent_le one_le_two hge22
      have hu_ge7 : 7 ≤ u := by
        have hnum : 7 * 1048576 ≤ 2 * ((2 : ℝ) ^ R_nonharq - 1) := by linarith
        calc (7 : ℝ) = (7 * 1048576) / 1048576 := by norm_num
          _ ≤ (2 * ((2 : ℝ) ^ R_nonharq - 1)) / 1048576 :=
              div_le_div_of_nonneg_right hnum (by norm_num)
      have hu_pos : 0 < u := by linarith
      have hexp_u : u ^ 4 / 256 ≤ Real.exp u := by
        have h1' : 1 + u / 4 ≤ Real.exp (u / 4) := by linarith [Real.add_one_le_exp (u / 4)]
        calc u ^ 4 / 256 = (u / 4) ^ 4 := by ring
          _ ≤ (1 + u / 4) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
          _ ≤ (Real.exp (u / 4)) ^ 4 := pow_le_pow_left₀ (by linarith) h1' 4
          _ = Real.exp (4 * (u / 4)) := (Real.exp_nat_mul _ 4).symm
          _ = Real.exp u := by ring_nf
      rcases lt_or_ge R_nonharq 26 with hlt26 | hge26
      · have hexp7 : (1000 : ℝ) ≤ Real.exp 7 := by
          have he1 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          calc (1000 : ℝ) ≤ (27 / 10 : ℝ) ^ 7 := by norm_num
            _ ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) he1 7
            _ = Real.exp ((7 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 7).symm
            _ = Real.exp 7 := by norm_num
        have hexp_split : Real.exp 7 * Real.exp (u - 7) = Real.exp u := by
          rw [← Real.exp_add]
          ring_nf
        have hlin_t : 1 + (u - 7) ≤ Real.exp (u - 7) := by linarith [Real.add_one_le_exp (u - 7)]
        have h3 : 26 * (1 + u) * Real.exp (-u) ≤ 6 := by
          rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos u)]
          nlinarith
        have h2 : R_nonharq * (1 - outageProb 1048576 2 R_nonharq) ≤
            26 * ((1 + u) * Real.exp (-u)) :=
          mul_le_mul hlt26.le h1 (by linarith [outageProb_le_one 1048576 2 R_nonharq])
            (by norm_num)
        have h4 : 26 * ((1 + u) * Real.exp (-u)) = 26 * (1 + u) * Real.exp (-u) := by ring
        linarith
      · have h2pow := two_pow_ge_mul_64 hge26
        have hu_ge : 15 ≤ u := by
          have hnum : 15 * 1048576 ≤ 2 * ((2 : ℝ) ^ R_nonharq - 1) := by nlinarith
          calc (15 : ℝ) = (15 * 1048576) / 1048576 := by norm_num
            _ ≤ (2 * ((2 : ℝ) ^ R_nonharq - 1)) / 1048576 :=
                div_le_div_of_nonneg_right hnum (by norm_num)
        have hu_pos : 0 < u := by linarith
        have hR_le_u : R_nonharq ≤ u := by
          have hnum : R_nonharq * 1048576 ≤ 2 * ((2 : ℝ) ^ R_nonharq - 1) := by nlinarith
          calc R_nonharq = (R_nonharq * 1048576) / 1048576 := by ring
            _ ≤ (2 * ((2 : ℝ) ^ R_nonharq - 1)) / 1048576 :=
                div_le_div_of_nonneg_right hnum (by norm_num)
        have h2 : R_nonharq * (1 - outageProb 1048576 2 R_nonharq) ≤
            u * ((1 + u) * Real.exp (-u)) :=
          mul_le_mul hR_le_u h1 (by linarith [outageProb_le_one 1048576 2 R_nonharq]) (by linarith)
        have h3 : u * (1 + u) * Real.exp (-u) ≤ 6 := by
          rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos u)]
          have hpoly_u :
              6 * u ^ 4 - 256 * (u * (1 + u)) =
                u * (u * (6 * u ^ 2 - 256) - 256) := by ring
          have hnonneg_rhs : 0 ≤ u * (u * (6 * u ^ 2 - 256) - 256) :=
            mul_nonneg hu_pos.le (by nlinarith)
          linarith
        have h4 : u * ((1 + u) * Real.exp (-u)) = u * (1 + u) * Real.exp (-u) := by ring
        linarith
    have h10 := hopt_nonharq.2 10 (by norm_num)
    linarith [rateGoodput_1048576_2_ten_gt]
  have hR_harq_lt : R_harq < 11 := by linarith
  have hharq_le : harqGoodput 1048576 1 2 R_harq ≤ 11 :=
    le_trans (harqGoodput_le_rate 1048576 1 (by norm_num) hopt_harq.1) hR_harq_lt.le
  have h14 := hopt_harq.2 14 (by norm_num)
  linarith [thirteen_lt_harqGoodput_counterexample]

end Papers.arxiv_0904_0226
