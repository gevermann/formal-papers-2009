# Coding versus ARQ in Fading Channels: How reliable should the PHY be? (`arXiv:0904.0226v2`)

Lean 4 formalization of Peng Wu and Nihar Jindal, *Coding versus ARQ in Fading Channels: How reliable should the PHY be?* (`arXiv:0904.0226v2`, submitted 2009-04-01, revised 2010-03-30).

## Formalization Notes

The notes below record two typographical formula discrepancies identified in the compiled LaTeX source (`draft_reliability_rev.tex`) of Peng Wu and Nihar Jindal, *Coding versus ARQ in Fading Channels: How reliable should the PHY be?* (`arXiv:0904.0226v2`), together with compiling Lean 4 counterexamples in [Errata.lean](Papers/arxiv_0904_0226/Errata.lean) and sharp amended statements in [IdealARQ.lean](Papers/arxiv_0904_0226/IdealARQ.lean) and [NoisyFeedbackAndHARQ.lean](Papers/arxiv_0904_0226/NoisyFeedbackAndHARQ.lean).

---

### 1. Section III, Eq. (6) (`draft_reliability_rev.tex`, lines 184–186): Numerator `1 - \snr` vs. `W_0(\snr) - \snr`

- **Source location**: `draft_reliability_rev.tex`, Section III, Eq. (6), lines 184–186 (`arXiv:0904.0226v2`).
- **Printed Statement**:
  $$\varepsilon^{\star}(\mathrm{SNR}, 1) = 1 - e^{(1 - \mathrm{SNR})/(\mathrm{SNR} \cdot W(\mathrm{SNR}))},$$
  where $W(\cdot)$ is the principal branch of the Lambert $W$ function.
- **Note**: Maximizing $\eta(\mathrm{SNR}, 1, \varepsilon) = R_\varepsilon(\mathrm{SNR}, 1)(1 - \varepsilon) = \log_2(1 - \mathrm{SNR} \ln(1 - \varepsilon))(1 - \varepsilon)$ over $\varepsilon \in (0, 1)$ yields the first-order optimality condition $\ln(1 - \mathrm{SNR} \ln s) = \frac{\mathrm{SNR}}{1 - \mathrm{SNR} \ln s}$, whose unique solution is $1 - \mathrm{SNR} \ln s = e^{W_0(\mathrm{SNR})} = \mathrm{SNR} / W_0(\mathrm{SNR})$, i.e. $\ln s = \frac{W_0(\mathrm{SNR}) - \mathrm{SNR}}{\mathrm{SNR} \cdot W_0(\mathrm{SNR})}$. The printed formula replaces $W_0(\mathrm{SNR}) - \mathrm{SNR}$ with $1 - \mathrm{SNR}$. Consequently, for every $0 < \mathrm{SNR} < 1$ the exponent $(1 - \mathrm{SNR})/(\mathrm{SNR} \cdot W_0(\mathrm{SNR}))$ is strictly positive, making the printed formula strictly negative (outside $[0, 1]$), and it differs from the true maximizer for every $\mathrm{SNR} > 0$ with $\mathrm{SNR} \neq e$.
- **Compiling Counterexamples (`Errata.lean`)**:
  - `erratum_eq6_neg_at_half`: proves `paperFormulaEq6 (1 / 2) < 0`.
  - `erratum_eq6_ne_optimalOutageProbOne`: proves `paperFormulaEq6 snr ≠ optimalOutageProbOne snr` for every `0 < snr` with `snr ≠ Real.exp 1`.
- **Amended Statement (`IdealARQ.lean`)**:
  - `optimalOutageProbOne snr = 1 - Real.exp ((Real.lambertW snr - snr) / (snr * Real.lambertW snr))`, with `optimalOutageProbOne_mem_Ioo_exp` showing $\varepsilon^\star(\mathrm{SNR}, 1) \in (0, 1 - e^{-1})$, `isOptimalOutageProb_optimalOutageProbOne` proving unique global optimality on $(0, 1)$ for all $\mathrm{SNR} > 0$, and `tendsto_optimalOutageProbOne_nhdsGT_zero` proving $\lim_{\mathrm{SNR} \to 0^+} \varepsilon^\star(\mathrm{SNR}, 1) = 1 - e^{-1}$.

---

### 2. Section V, Theorem 1 (`draft_reliability_rev.tex`, lines 758–761): Scaling Factor `1/M` vs. `M`

- **Source location**: `draft_reliability_rev.tex`, Section V, Theorem 1, lines 758–761 (`arXiv:0904.0226v2`).
- **Printed Statement**:
  > For any $\mathrm{SNR}, L$, and $M$, the optimal initial rate with HARQ is upper bounded by $1/M$ times the optimal transmitted rate for a non-HARQ system with diversity order $ML$.
- **Note**: In the proof immediately following Theorem 1 (Eq. (32) and line 771), the authors factor the HARQ goodput as
  $$\eta_{\mathrm{HARQ}}(\mathrm{SNR}, L, M, R_{\mathrm{init}}) = \eta_{\mathrm{non\text{-}HARQ}}(\mathrm{SNR}, ML, R_{\mathrm{init}}/M) \cdot \frac{M}{\mathbb{E}[\mathcal{T}]},$$
  and correctly deduce that the maximizer of $R_{\mathrm{init}}/M$ is at most $R_{\mathrm{non\text{-}HARQ}}^\star(\mathrm{SNR}, ML)$, which rearranges to $R_{\mathrm{init}}^\star \le M \cdot R_{\mathrm{non\text{-}HARQ}}^\star(\mathrm{SNR}, ML)$ rather than $\frac{1}{M} R_{\mathrm{non\text{-}HARQ}}^\star(\mathrm{SNR}, ML)$. Indeed, for $M \ge 2$ and high SNR, $R_{\mathrm{init}}^\star$ approaches $M \cdot R_{\mathrm{non\text{-}HARQ}}^\star(\mathrm{SNR}, ML)$ and strictly exceeds $\frac{1}{M} R_{\mathrm{non\text{-}HARQ}}^\star(\mathrm{SNR}, ML)$. Note also that for $M = 1$, $\mathbb{E}[\mathcal{T}] = 1$ identically and HARQ reverts to simple ARQ (`isOptimalHarqRate_one_iff`), while for $M \ge 2$, $\mathbb{E}[\mathcal{T}]$ is strictly increasing in $R_{\mathrm{init}}$ (`strictMonoOn_harqExpectedRounds`), yielding the bound for every pair of maximizers.
- **Compiling Counterexample (`Errata.lean`)**:
  - `erratum_theo1_counterexample`: unconditionally proves existence of optimal non-HARQ ($ML = 2$) and HARQ ($L = 1, M = 2$) rates on the canonical Rayleigh block-fading channel at $\mathrm{SNR} = 1048576$, and proves `¬ (R_harq ≤ (1 / 2) * R_nonharq)` for every such pair of optimal rates (specifically showing $\frac{1}{2} R_{\mathrm{non\text{-}HARQ}}^\star < 11 < 13 < R_{\mathrm{init}}^\star$).
- **Amended Statement (`NoisyFeedbackAndHARQ.lean`)**:
  - `theo1_harq_optimal_initial_rate_le_mul`: proves `R_harq ≤ (M : ℝ) * R_nonharq` directly from `0 < snr`, `1 ≤ L`, and `2 ≤ M` by proving strict monotonicity of `outageProb snr L` and `harqExpectedRounds snr L M` and strict positivity of optimal `rateGoodput`.
  - `theo1_harq_optimal_initial_rate_exists_le_mul`: unified statement covering all `1 ≤ M` (handling `M = 1` via `isOptimalHarqRate_one_iff` and `2 ≤ M` via `exists_isOptimalHarqRate` and `theo1_harq_optimal_initial_rate_le_mul`).

## Source & Attribution

- **Title**: *Coding versus ARQ in Fading Channels: How reliable should the PHY be?*
- **Author(s)**: Peng Wu, Nihar Jindal
- **Copyright**: Copyright © 2009–2010 Peng Wu, Nihar Jindal (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0904.0226 (`arXiv:0904.0226v2`, submitted 2009-04-01, revised 2010-03-30); arXiv cs.IT / math.IT
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All proofs in `Papers.arxiv_0904_0226` are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.
- **Analytical Scope & Open Conjecture**:
  - Sections II, III, III-A–B (Proposition 1, Remark 2, and Appendix A), IV-A–D, V (Theorem 1), and Appendix B are formalized on canonical probability measures (`ProbabilityTheory.expMeasure`, `ProbabilityTheory.geometricMeasure`, `TauCeti.Probability.laplaceMeasure`), Gaussian tail functions (`ProbabilityTheory.gaussianQ`, `ProbabilityTheory.millsRatio`), and the principal Lambert $W$ branch (`Real.lambertW`).
  - The high-SNR/large-$L$ central-limit heuristic justifying the Gaussian approximation (Eq. (10)) and numerical simulation plots (Figures 1–10) are descriptive/numerical parts of the paper rather than formal theorems; Proposition 1 (Eq. (15), Appendix A) is proved unconditionally for all $\kappa > 0$ on the Gaussian approximation objective $\eta_g$.
  - In Section V (lines 751–752), the authors state an open conjecture without proof that $R_{\mathrm{init}}^\star > R_{\mathrm{single}}^\star$ for all $\mathrm{SNR} > 0$, $L \ge 1$, and $M \ge 2$; this is formalized as a `Prop` predicate `HarqOptimalInitialRateConjecture` rather than asserted as a theorem.
  - Two typographical formula errors in the compiled source (Section III, Eq. (6) and Section V, Theorem 1) are amended in the main theorems and documented with compiling Lean counterexamples in `## Formalization Notes` and [Errata.lean](Papers/arxiv_0904_0226/Errata.lean).

## Module Overview

| Module | Source Section (`draft_reliability_rev.tex`) | Main Formalized Results |
|:--- |:--- |:--- |
| [ChannelModel.lean](Papers/arxiv_0904_0226/ChannelModel.lean) | Section II, Eqs. (1)–(2) | `rayleighBlockPowerLaw`, `blockMutualInfo`, `avgMutualInfo`, `outageProb`, `outageProb_one_eq`, `strictMonoOn_outageProb_one`, `strictMonoOn_outageProb`, `continuous_outageProb`, `one_sub_outageProb_le`, `erlangTwo_le_outageProb_two`, `outageProb_two_le_erlangTwo`, `inverseOutageRate`, `inverseOutageRate_one_eq` |
| [IdealARQ.lean](Papers/arxiv_0904_0226/IdealARQ.lean) | Section III, Eqs. (3)–(4), Definition 1 (Eq. (5)), Eq. (6) (repaired), Remark 1 (Eqs. (7a)–(7b)) | `arqSuccessParam`, `expectedArqRounds`, `expectedArqRounds_eq_inv`, `idealGoodput`, `rateGoodput`, `IsOptimalOutageProb`, `IsOptimalTxRate`, `rateGoodput_pos_of_isOptimalTxRate`, `exists_isOptimalTxRate`, `optimalOutageProbOne`, `optimalOutageProbOne_mem_Ioo_exp`, `isOptimalOutageProb_optimalOutageProbOne`, `tendsto_optimalOutageProbOne_nhdsGT_zero`, `csitOutageProb`, `csitGoodput` |
| [GaussianApprox.lean](Papers/arxiv_0904_0226/GaussianApprox.lean) | Sections III-A–B, Eqs. (8)–(14), Proposition 1 (Eq. (15)), Remark 2, Appendix A (Eqs. (33)–(36)) | `singleBlockMean`, `singleBlockVar`, `normalizedStdDev`, `normalizedStdDev_strictAnti_L`, `gaussianQInv`, `hasDerivAt_gaussianQInv`, `gaussianApproxGoodput`, `fixedPointDenom`, `fixedPointRHS`, `prop1_unique_fixedPoint`, `optGaussianOutageProb`, `prop1_global_maximizer`, `prop1_strictMono_kappa` |
| [FiniteBlockAndCRC.lean](Papers/arxiv_0904_0226/FiniteBlockAndCRC.lean) | Sections IV-A–C, Eqs. (16)–(18), Eqs. (20)–(21), Footnote 5 | `finiteBlockLaplaceLaw`, `finiteBlockInfo`, `finiteBlockOutageProb`, `condGaussianMean`, `condGaussianVar`, `finiteBlockGaussApproxOutage`, `crcGoodput`, `SatisfiesUndetectedErrorConstraint`, `optimalCrcBits`, `optimalCrcBits_feasible`, `optimalCrcBits_isMax`, `discardedProb`, `truncatedExpectedRounds`, `truncatedGoodput_eq_idealGoodput`, `delay_constrained_unimodal_max` |
| [NoisyFeedbackAndHARQ.lean](Papers/arxiv_0904_0226/NoisyFeedbackAndHARQ.lean) | Section IV-D (Eqs. (22)–(26)), Appendix B (Eq. (37)), Section V (Eqs. (28)–(32), Theorem 1 repaired, open conjecture) | `feedbackNu`, `feedbackErrorProb`, `feedbackErrorProb_one_le_inv`, `postArqLossProb`, `postArqLossProb_eq_one_sub`, `simplified_constraints_of_postArqLossProb_le`, `roundTermProb`, `sum_roundTermProb_eq_one`, `expectedRoundsNoisyFb`, `noisyFeedbackGoodput`, `harqPostOutageProb`, `harqExpectedRounds`, `strictMonoOn_harqExpectedRounds`, `harqGoodput`, `exists_isOptimalHarqRate`, `isOptimalHarqRate_one_iff`, `harqGoodput_factorization`, `theo1_harq_optimal_initial_rate_le_mul`, `theo1_harq_optimal_initial_rate_exists_le_mul`, `HarqOptimalInitialRateConjecture` |
| [Errata.lean](Papers/arxiv_0904_0226/Errata.lean) | Section III, Eq. (6) (lines 184–186) & Section V, Theorem 1 (lines 758–761) | `paperFormulaEq6`, `erratum_eq6_neg_at_half`, `erratum_eq6_ne_optimalOutageProbOne`, `erratum_theo1_counterexample` |
| [../arxiv-0904.0226.lean](Papers/arxiv_0904_0226/) | Root export module | Imports and re-exports all modules in `Papers.arxiv_0904_0226` |
