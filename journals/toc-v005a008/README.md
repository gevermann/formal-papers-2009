# Parallel Repetition: Simplifications and the No-Signaling Case

Lean 4 formalization of Thomas Holenstein's *Parallel Repetition: Simplifications and the
No-Signaling Case* (Theory of Computing, 2009), establishing the Parallel Repetition Theorem for
two-prover one-round games, the rate improvement via exact fractional product covers, the
No-Signaling Parallel Repetition Theorem, the Markov-chain product-channel converse, and the
Fortnow / Feige–Lovász non-triviality counterexample, proved completely under standard Lean axioms.

## Source & Attribution

- **Title**: *Parallel Repetition: Simplifications and the No-Signaling Case*
- **Author(s)**: Thomas Holenstein
- **Copyright**: Copyright © Thomas Holenstein (retained under CC BY 3.0).
- **Source**: `toc-v005a008`; DOI: https://doi.org/10.4086/toc.2009.v005a008; Theory of Computing
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Upstream Reuse

Every numbered definition, lemma, claim, corollary, theorem, and appendix result in
`paper.md` is formalized under `namespace Papers.toc_v005a008` and
exported via `Papers/toc-v005a008.lean`.

Canonical upstream definitions and theorems from `Cslib` and `CslibFrontier` are reused directly:

- `Cslib.PCP.TwoProverGame`, `pow`, `winProb`, `value`, `winsOn`, `winProbOn`, and
  `winProb_shared_le_value` (`CslibFrontier.Computability.PCP.TwoProverGame`)
- `Cslib.PCP.TwoProverGame.value_pow_le`, `winProb_pow_le`, and `value_pow_le_of_value_le`
  (`CslibFrontier.Computability.PCP.ParallelRepetition`)
- `Cslib.Probability.CorrelatedSampling.IsEmbeddable`, `isEmbeddable_diag`,
  `isEmbeddable_bind_prod`, `isEmbeddable_map_fst_of_apply_eq_mul`, and `dist_filter_le_two_mul`
  (`CslibFrontier.Probability.CorrelatedSampling.Embeddability`)
- `Cslib.Probability.PMF.toOuterMeasure_toReal_le_two_rpow`, `sum_sum_mul_log_div_map_le`, and
  `sum_sq_dist_map_filter_le` (`CslibFrontier.Probability.ProductConditioning`)
- `Cslib.Probability.PMF.exists_coupling_toReal_eq_dist`
  (`CslibFrontier.Probability.StatisticalDistance.OptimalCoupling`)

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/toc-v005a008/Defs.lean` | Definitions 2.2–2.4, 5.1, 8.1, 9.1–9.2, Markov chains `IsMarkovChain`, and `fortnowGame` |
| `Papers/toc-v005a008/Preliminaries.lean` | Lemma 2.1, Eq. (2.5), Lemmas 4.1–4.2, support-restricted Corollary 4.3, Lemma 5.2, exact `3 ε₁ + 2 ε₂` Corollary 5.3, Lemma 5.4, Claims 6.1–6.3 |
| `Papers/toc-v005a008/ParallelRepetition.lean` | Lemmas 6.4–6.5 (exact constant `15` and base-2 logarithms), Lemma 7.1, Theorem 2.5 |
| `Papers/toc-v005a008/FractionalCover.lean` | Lemmas 8.3–8.4, Claim 8.5, Lemma 8.6, Theorem 8.2 (`α > 1` and `α = 1`), Lemma 10.1 |
| `Papers/toc-v005a008/NoSignaling.lean` | Lemmas 9.4–9.6, Theorem 9.3, Section 10.1 (`fortnowGame`), non-vacuity witnesses |
| `Papers/toc-v005a008.lean` | Top-level re-export module |

## Correspondence to Paper Results

| Source item | Lean declaration(s) |
| :--- | :--- |
| Lemma 2.1, (2.3)–(2.4) | `Papers.toc_v005a008.lemma_2_1_distinguisher`, `dist_eq_iSup_bool`, `lemma_2_1_coupling` |
| Definition 2.2 & Eq. (2.5) | `Papers.toc_v005a008.Game`, `gameValue`, `shared_randomness_le_value` |
| Definitions 2.3–2.4 | `Papers.toc_v005a008.parallelRep`, `queryAnswerDist` |
| Theorem 2.5 (Parallel Repetition Theorem) | `Papers.toc_v005a008.theorem_2_5`, `theorem_2_5_strategy`, `theorem_2_5_of_value_le` |
| Lemma 4.1, (4.1)–(4.2) | `Papers.toc_v005a008.lemma_4_1`, `lemma_4_1_sum` |
| Lemma 4.2 | `Papers.toc_v005a008.lemma_4_2`, `lemma_4_2_klDiv` |
| Corollary 4.3 | `Papers.toc_v005a008.sum_dist_filter_sideJoint_support_le`, `corollary_4_3` |
| Definition 5.1 & Lemma 5.2 | `Papers.toc_v005a008.IsEmbeddable`, `lemma_5_2` |
| Corollary 5.3 & Footnote 5 | `Papers.toc_v005a008.corollary_5_3`, `corollary_5_3_symm` |
| Lemma 5.4 | `Papers.toc_v005a008.IsMarkovChain`, `lemma_5_4` |
| Claims 6.1–6.3 | `Papers.toc_v005a008.claim_6_1`, `claim_6_2`, `claim_6_3` |
| Lemma 6.4 | `Papers.toc_v005a008.lemma_6_4`, `lemma_6_4_suffix` |
| Lemma 6.5 | `Papers.toc_v005a008.lemma_6_5`, `lemma_6_5_tuple` |
| Lemma 7.1 | `Papers.toc_v005a008.lemma_7_1` |
| Definition 8.1 | `Papers.toc_v005a008.ExactFractionalProductCover` |
| Theorem 8.2, (8.1)–(8.2) | `Papers.toc_v005a008.theorem_8_2_gt_one`, `theorem_8_2_eq_one` |
| Lemmas 8.3–8.4, Claim 8.5 | `Papers.toc_v005a008.lemma_8_3`, `lemma_8_4`, `claim_8_5` |
| Lemma 8.6 | `Papers.toc_v005a008.lemma_8_6` |
| Definitions 9.1–9.2 | `Papers.toc_v005a008.NoSignalingStrategy`, `IsNoSignalingPair`, `noSignalingValue` |
| Theorem 9.3 (No-Signaling Parallel Repetition) | `Papers.toc_v005a008.theorem_9_3` |
| Lemmas 9.4–9.6 | `Papers.toc_v005a008.lemma_9_4`, `lemma_9_5`, `lemma_9_6`, `lemma_9_6_tuple` |
| Section 10.1, Eq. (10.2) | `Papers.toc_v005a008.fortnowGame`, `fortnowGame_non_triviality` |
| Section 10.2, Lemma 10.1 | `Papers.toc_v005a008.lemma_10_1` |
| Non-vacuity witnesses | `Papers.toc_v005a008.nonvacuity_fortnowGame`, `nonvacuity_alpha_one` |

## Implementation Notes

- **Non-trivial answer alphabet in Theorem 2.5**: `theorem_2_5` carries the explicit
  hypothesis `2 ≤ Fintype.card A * Fintype.card B`, ensuring `log₂(|A| |B|) ≥ 1` so the
  exponent `n / log₂(|A| |B|)` is well-defined without dividing by zero (matching
  `Cslib.PCP.TwoProverGame.value_pow_le`).
- **Integer rounding in Lemmas 7.1 and 8.6**: The source proofs of Lemma 7.1 (Eq. (7.4)) and
  Lemma 8.6 treat the intermediate step counts `m* = n(1 - v)² / (13 c ℓ)` and
  `m = n(1 - v) / (5 c)` as real numbers rather than integers. Both statements hold verbatim
  for all natural numbers `n` as stated; our proofs account for the floor rounding explicitly
  using the induction ratios `b = 1 - (1 - v) / 3` (Lemma 7.1) and `b = 1 - (1 - v) / 4`
  (Lemma 8.6), combined with Bernoulli's inequality in the small-`n` regime.
- **No-signaling representation (Definition 9.1)**: `NoSignalingStrategy` represents a
  no-signaling strategy canonically as a conditional distribution `X → Y → PMF (A × B)` with
  input-independent marginals, and `NoSignalingStrategy.exists_pair` / `NoSignalingStrategy.ofPair`
  establish equivalence with randomized function pairs `(ρ, ha, hb)` satisfying
  `IsNoSignalingPair`.
