# Modulation Codes for Flash Memory Based on Load-Balancing Theory

- **Authors**: Fan Zhang, Henry D. Pfister
- **Source**: `arXiv:0910.2005v1` (https://arxiv.org/abs/0910.2005)
- **Namespace**: `Papers.arxiv_0910_2005`

## Overview and Scope

This directory contains a Lean 4 formalization of the mathematical definitions, constructions,
theorems, remarks, and conjecture of Fan Zhang and Henry D. Pfister, *Modulation Codes for Flash
Memory Based on Load-Balancing Theory* (`arXiv:0910.2005v1`).

All proved theorems and lemmas hold under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). Conjecture 1 (`thm:gamma2`) in Section IV-B of the paper is formalized as an
explicit `Prop` definition (`LoadBalancingEfficiencyConjecture`), while the affine-permutation
2-transitivity theorem, proof-sketch algebraic reductions, and asymptotic efficiency comparisons
(Remarks 8 and 9) are proved under standard Lean axioms. Section III's high-probability
capacity guarantee (Theorem 1) is proved both for the non-skip encoder (`selfRandEncode` in
`SelfRandomizedConcentration.lean`) and directly for the literal Step-1 skip-on-repeat encoder
(`selfRandEncodeSkip` in `SelfRandomizedSkipConcentration.lean`) across all input distributions.
Section V (*Simulation Results*) consists of numerical Monte Carlo curves (`total32`, `flm222`,
`gamma16`, `gamma1k`) together with the mathematical definition of the loss factor
$\eta \triangleq 1 - \frac{\mathbb{E}[R]}{n(q-1)}$, which is formalized in `Defs.lean` and
`SystemModel.lean`.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Papers.arxiv_0910_2005.LoadBalancingEfficiencyConjecture` (Conjecture 1, `thm:gamma2` in Section IV-B, defined as an explicit `Prop` without kernel axioms).

## Formalization Notes

During line-by-line formalization against `flashcodes.tex`
(`arXiv:0910.2005v1`), the following minor notational and algebraic discrepancies in the source
text were identified, witnessed in Lean under standard Lean axioms, and paired with sharp
repaired formulations:

1. **Section II-C ($N = 1$ vs. $N \gg 1$), single-variable-change cell count bound $n \ge kl - 1$ (`flashcodes.tex:315-329`, `arXiv:0910.2005v1`)**:
   `flashcodes.tex:328` states that single-cell unit-increment decodability requires
   $n \ge kl - 1$ when only one variable in $(v_1, \dots, v_k) \in \mathbb{Z}_l^k$ is allowed to
   change per rewrite, after counting $kl$ new values (`flashcodes.tex:316-317`). However, keeping
   the remaining $k - 1$ coordinates fixed and modifying at most one coordinate produces
   $1 + k(l - 1)$ distinct target tuples (`Papers.arxiv_0910_2005.card_hammingBallOne_eq`),
   since leaving the changed coordinate equal to its current value repeats the same tuple across
   all $k$ choices of coordinate. Thus decodability over the single-coordinate Hamming ball of
   radius $1$ implies the sharp bound $n \ge k(l - 1)$
   (`Papers.arxiv_0910_2005.le_numCells_of_singleCellIncrement_singleCoord`), whereas for
   $k = 2, l = 2$, $n = 2 < kl - 1 = 3$ cells already admit a valid single-cell unit-increment
   modulation code decoding every single-coordinate transition
   (`Papers.arxiv_0910_2005.exists_singleCoord_code_two_lt_mul_pred`). Whenever an arbitrary
   $kl$-element message subset must be supported from a state, $n \ge kl - 1$ holds as stated
   (`Papers.arxiv_0910_2005.le_numCells_of_singleCellIncrement_subset`).

2. **Theorem 2 (`thm:random_loading`), Case (iii) proof logarithm inequality and union-bound direction (`flashcodes.tex:541-547`, `arXiv:0910.2005v1`)**:
   With $c_5 = e c_3$, $A = c_5 n^{d_2 - 1} > 0$, and $B = c_2 \ln n > 0$, `flashcodes.tex:543`
   bounds $\ln A - \ln(A + B)$ above by $-B / A$ before multiplying by $A + B$. Since
   $\ln(1 + x) < x$ for $x = B / A > 0$, $\ln A - \ln(A + B) = -\ln(1 + B/A) > -B/A$ holds in
   the opposite direction (`Papers.arxiv_0910_2005.theorem2_part3_log_ineq_false`), and
   `flashcodes.tex:547` prints $\Pr\{\tilde{E}_k\} \le 1 - n / n^{c_2}$ with $\le$ in place of
   $\ge$ (`Papers.arxiv_0910_2005.theorem2_part3_union_bound_witness`). Using the concave bound
   $\ln(A / (A + B)) \le -B / (A + B)$ with denominator $A + B$ yields $(A + B)(\ln A - \ln(A +
   B)) \le -B = -c_2 \ln n$ directly, so the final tail bound and Theorem 2(iii)
   (`maxLoadTailBound_poly_le`, `one_sub_mul_maxLoadTailBound_poly_ge`,
   `theorem_random_loading_part3`, `tendsto_theorem_random_loading_part3`) hold as stated for all
   $n \ge 2$.

3. **Theorem 3 (`thm:gamma1`) and Remark 7 symbol reuse and $\theta = d(c) - 1$ threshold (`flashcodes.tex:574-603`, `arXiv:0910.2005v1`)**:
   - In the logarithmic regime (`flashcodes.tex:583-593`), $m = c n \ln n$ balls are thrown and the
     proof sets $\theta \triangleq d(c) - 1$ and $q - 1 = \theta \ln n$, yielding
     $\gamma = \frac{c}{\theta} k \ln l$ (in nats). However, the theorem summary
     (`flashcodes.tex:575-576`) writes "$q - 1 = c \ln n$" (reusing $c$ for $\theta$), and Remark 7
     (`flashcodes.tex:603`) writes $\frac{\theta}{c}$ (inverting $\frac{c}{\theta}$). Witnessed in
     `Papers.arxiv_0910_2005.logRegime_theta_ne_one`. Moreover, because Raab-Steger (1998)
     Theorem 1 concentrates the maximum bin load around $d(c) \ln n$ rather than $(d(c) - 1)\ln n$,
     at $c = 1$ ($d(1) = e$, $\theta = e - 1$) setting $q - 1 = \lfloor (e - 1)\ln n \rfloor$
     causes `selfRandEncode` to overflow $q$ before $m = \lfloor n \ln n \rfloor$ rewrites with
     probability $1 - o(1)$ (`Papers.arxiv_0910_2005.theorem_gamma1_literal_theta_overflow_witness`),
     and taking the literal summary formula $q - 1 = \lfloor c \ln n \rfloor$ likewise overflows
     before $\lfloor c n \ln n \rfloor$ rewrites with probability $1 - o(1)$ for every $c > 0$
     (`Papers.arxiv_0910_2005.theorem_gamma1_literal_c_overflow_witness`, since
     $c < d(c)$ via `div_raabStegerRoot_lt_one`).
     At the safe Raab-Steger upper-bound threshold $q - 1 = \lfloor d(c) \ln n \rfloor$, $m = c n \ln n$
     rewrites survive with probability $1 - o(1)$ and realized storage efficiency concentrates at
     $\frac{c}{d(c)} k \ln l$ (`theorem_gamma1_selfRand_logRegime`,
     `theorem_gamma1_selfRand_logRegime_twoSided`).
   - In the linear regime (`flashcodes.tex:595-598`), $m = c n$ balls are thrown and the proof
     sets $q - 1 = \frac{\ln n}{\ln((\ln n)/c)}$, whereas the theorem summary (`flashcodes.tex:575`)
     abbreviates this regime as "$q - 1 = c$". Witnessed in
     `Papers.arxiv_0910_2005.linearRegime_threshold_ne_ballRatio`, proved end-to-end on
     `selfRandEncode` above threshold at $(1 + \varepsilon)\frac{\ln n}{\ln((\ln n)/c)}$ in
     `theorem_gamma1_selfRand_linearRegime`, contrasted with sub-threshold overflow at
     $(1 - \varepsilon)\frac{\ln n}{\ln((\ln n)/c)}$ in
     `theorem_gamma1_selfRand_linearRegime_overflow`, and complemented by literal constant-$q$
     overflow before $\lfloor n / \ln^2 n \rfloor$ rewrites (driving realized storage efficiency
     to $0$ in probability) in `Papers.arxiv_0910_2005.theorem_gamma1_literal_constQ_tendsto_zero`.

4. **Section IV-B load-balancing coefficient moduli ($l^k - 1, l^k$ vs. $n - 1, n$) (`flashcodes.tex:651-652, 659-660, 685-686`, `arXiv:0910.2005v1`)**:
   With $n = l^{k+1}$ cells and $|H| = n$, the algorithm specification uses
   $a_t = h((r_t \bmod (l^k - 1)) + 1)$ and $b_t = h(r_t \bmod l^k)$, while `flashcodes.tex:685`
   asserts that over $m = n(n - 1)$ steps all pairs $(a, b) \in (H \setminus \{0\}) \times H$ occur
   equally often. Because $l^k - 1 < n - 1$ and $l^k < n$, the literal schedule omits $h(l^k)$ and
   visits at most $l^k(l^k - 1) < n(n - 1)$ pairs (at $l = 2, k = 1, n = 4$, at most $2$ of $12$
   pairs occur), witnessed in `loadBalCoeffA_ne_pow`, `loadBalCoeffPair_not_surjective`,
   `card_range_loadBalCoeffPair_lt`, `loadBalCoeffA_binary_one`,
   `loadBalCoeffPair_not_surjective_binary_one`, and `card_image_loadBalCoeffPair_binary_one_le`.
   Both the literal schedule (`isValidModulationCode_loadBal`) and the repaired full-period CRT
   schedule with moduli $n - 1$ and $n$ (`isValidModulationCode_loadBalFull`,
   `bijective_loadBalCoeffFullPair_cycle`) are formalized.

5. **Conjecture 1 (`thm:gamma2`), constant-$q$ notation vs. moderate-$q$ regime (`flashcodes.tex:679, 693-695`, `arXiv:0910.2005v1`)**:
   `flashcodes.tex:679` writes "If $q - 1 = c$, the storage efficiency $\gamma = \frac{c \ln 2}{\ln \ln n} k$
   with probability $1 - o(1)$", whereas the proof sketch (`flashcodes.tex:693-695`) takes $m = c n$
   writes and sets $q - 1 \approx \frac{\ln \ln n}{\ln 2}$. A constant $q - 1 = c$ cannot equal
   $\frac{\ln \ln n}{\ln 2} \to \infty$ (`conjecture1_const_q_ne_loglog_threshold`,
   `conjecture1_const_q_ne_loglog_sixteen`), and for $c = 1, q = 2, k = 1$ ($n = 4$) every trajectory
   satisfies $\gamma \le 1 < \frac{\ln 2}{\ln \ln 4}$ (`conjecture1_literal_constQ_false_at_one`).
   Accordingly, `LoadBalancingEfficiencyConjecture` formalizes the logarithmic regime
   $q - 1 = \lceil c \ln n \rceil$ and the proof sketch's moderate-$q$ capacity threshold
   $q - 1 = \lceil (1 + \varepsilon) \frac{\ln \ln n}{\ln 2} \rceil$ for $m = \lfloor c n \rfloor$
   rewrites.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section II-A (*System Description*) & Section V ($\eta$) | `Papers/arxiv-0910.2005/Defs.lean` | `CellState`, `zeroCellState`, `cellL1Norm`, `incrCell`, `IsWithinCapacity`, `IsValidModulationCode`, `validModulationCodes`, `stateTrajectory`, `generalStorageEfficiency`, `storageEfficiency`, `totalInfoUpperBound`, `cellMaxCharge`, `blockMaxCharge`, `cellStoppingTime`, `blockErasureTime`, `minOrderStatSurvival`, `minOrderStatCDF`, `minOrderStatPDF`, `expectedErasureTimeIntegral`, `IsSingleCellIncrementAt`, `lossFactor` |
| Section II-B (*Performance Metrics*) & Section II-C ($N = 1$ vs. $N \gg 1$) | `Papers/arxiv-0910.2005/SystemModel.lean` | `measureReal_orderStatistic_zero_le_eq`, `measureReal_lt_orderStatistic_zero_eq`, `integral_orderStatistic_zero_eq_expectedErasureTimeIntegral`, `integral_orderStatistic_one_eq`, `expectedRewrites_blockStoppingTime_eq`, `tendsto_integral_blockErasureTime_atTop`, `tendsto_expectedErasureTimeIntegral_atTop`, `shannonEntropyBits`, `shannonEntropyBits_uniform_eq`, `storageEfficiency_le_mul_logb_of_entropy`, `storageEfficiency_le_logb_mul_of_entropy`, `vectorEquivZMod`, `le_numCells_of_singleCellIncrement_arbitrary`, `le_numCells_of_singleCellIncrement_subset`, `le_numCells_of_singleCellIncrement_singleCoord`, `exists_singleCoord_code_two_lt_mul_pred` |
| Section III (*Self-randomized Modulation Codes*, coding & invariants) | `Papers/arxiv-0910.2005/SelfRandomizedCode.lean` | `weightedCellSum`, `weightedCellSum_eq_sum_Ico`, `triangularNum`, `selfRandDecode`, `selfRandWriteCell`, `selfRandEncode`, `selfRandEncodeSkip`, `isValidModulationCode_selfRand`, `isValidModulationCode_selfRandSkip`, `selfRandWriteTrace`, `measurePreserving_selfRandWriteTrace`, `stutterCompress`, `stateTrajectory_selfRandEncodeSkip_eq_compress`, `selfRandEncodeSkip_stationary`, `sum_shift_pmf_eq_one`, `cycleAvgWriteProb_eq_inv`, `diffPMF`, `sum_cycle_shift_pmf_eq_one` |
| Section III (Theorem 1 base encoder, Remarks 2, 4) | `Papers/arxiv-0910.2005/SelfRandomizedConcentration.lean` | `trajCellLoad`, `hasBoundedDifferences_trajCellLoad`, `measureReal_trajCellLoad_sub_integral_ge`, `integral_trajCellLoad_le`, `theorem_selfRand_highProb_rewrites`, `theorem_selfRand_withinCapacity_highProb`, `theorem_selfRand_eventually_poly_highProb`, `theorem_selfRand_stoppingTime_gt_highProb`, `tendsto_selfRand_ceil_rewrite_ratio_atTop_one`, `tendsto_selfRand_storageEfficiency_atTop`, `not_injective_zmod_to_fin_pred`, `not_uniform_fibers_zmod_to_fin_pred` |
| Section III (Theorem 1 literal Step-1 skip encoder `selfRandEncodeSkip`) | `Papers/arxiv-0910.2005/SelfRandomizedSkipConcentration.lean` | `theorem_selfRandSkip_eventually_poly_highProb`, `theorem_selfRandSkip_withinCapacity_tendsto_one` |
| Section IV-A (*Analysis for Moderately Large $q$*, Theorem 2 `thm:random_loading`, Remarks 6-7, Theorem 3 `thm:gamma1`) | `Papers/arxiv-0910.2005/RandomLoading.lean`, `RaabSteger.lean`, `RaabStegerLinear.lean`, `SelfRandomizedEfficiency.lean` | `BallsConfig`, `binLoad`, `maxBinLoad`, `uniformBallsProb`, `uniformBallsProb_eq_measurePi`, `uniformBallsProb_binLoadAtLeastEvent_le`, `theorem_random_loading_part1`, `theorem_random_loading_part2`, `theorem_random_loading_part3`, `tendsto_theorem_random_loading_part1`, `tendsto_theorem_random_loading_part2`, `tendsto_theorem_random_loading_part3`, `raabStegerFunc`, `existsUnique_raabStegerRoot`, `raabStegerRoot_lambertW_eq`, `theorem_raabSteger_logRegime`, `theorem_raabSteger_linearRegime`, `theorem_gamma1_logRegime_upper`, `theorem_gamma1_linearRegime`, `selfRandRewriteCount`, `selfRandRealizedEfficiencyNat`, `theorem_gamma1_selfRand_logRegime`, `theorem_gamma1_selfRand_logRegime_twoSided`, `theorem_gamma1_selfRand_linearRegime`, `theorem_gamma1_selfRand_linearRegime_overflow`, `theorem_gamma1_literal_theta_overflow_witness`, `theorem_gamma1_literal_c_overflow_witness`, `theorem_gamma1_literal_constQ_tendsto_zero`, `div_raabStegerRoot_lt_one` |
| Section IV-B (*Load-balancing Modulation Codes*, Conjecture 1 `thm:gamma2`, Remarks 8-9 `rem:If--is`) | `Papers/arxiv-0910.2005/LoadBalancingCode.lean`, `LoadBalancingAsymptotics.lean` | `zmodEquivGaloisField`, `loadBalDecode`, `loadBalEncode`, `loadBalEncodeSkip`, `isValidModulationCode_loadBal`, `affinePerm`, `affinePerm_bijective`, `existsUnique_affinePerm_pair`, `affinePermPairEval_bijective`, `loadBalCoeffPair_not_surjective`, `loadBalDecodeFull`, `loadBalEncodeFull`, `isValidModulationCode_loadBalFull`, `bijective_loadBalCoeffFullPair_cycle`, `loadBalRewriteCount`, `loadBalLiteralRewriteCount`, `LoadBalancingEfficiencyConjecture`, `conjecture1_literal_constQ_false_at_one`, `tendsto_gamma1_div_gamma2_atTop_zero`, `tendsto_gamma1_div_gamma2_pow_two_succ_atTop_zero`, `eventually_gamma1_lt_gamma2` |

## Source & Attribution

- **Title**: *Modulation Codes for Flash Memory Based on Load-Balancing Theory*
- **Author(s)**: Fan Zhang, Henry D. Pfister
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/0910.2005 (`arXiv:0910.2005v1`); arXiv cs.IT (2009)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
