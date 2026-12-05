# Formalization of *Unconditional Pseudorandom Generators for Low-Degree Polynomials*

This package formalizes Shachar Lovett's paper *Unconditional Pseudorandom Generators for Low-Degree Polynomials* (*Theory of Computing*, Vol. 5, Article 3, 2009) in Lean 4 (`v4.36.0`) under `namespace Papers.toc_v005a003`.

## Overview

Over any finite field $F$ with a non-trivial additive character $e : F \to \mathbb{C}$, the paper proves that summing $2^d$ independent copies of a small-bias generator $G : \{0, 1\}^r \to F^n$ with error $(\varepsilon / 10)^{4^d}$ yields an unconditional pseudorandom generator against degree-$d$ polynomials $p \in F[x_1, \dots, x_n]$ with error $\varepsilon$ (Theorem 3.1). Combining this with an explicit finite-field small-bias generator yields an unconditional PRG against degree-$d$ polynomials over $F^n$ with seed length $O(2^{c d} \log(|F| n / \varepsilon))$ (Theorem 1.1).

The formalization is organized into six modules re-exported by [`Papers/toc-v005a003.lean`](Papers/toc_v005a003/):

- [`Defs.lean`](Papers/toc_v005a003/Defs.lean): Finite-PMF complex expectation `pmfExpect`, independent product/sum distributions (`prodDist`, `addDist`), `k`-fold independent generator sum `sumCopiesGen`, polynomial shifts `shiftPoly`, discrete derivations `derivationPoly` / `derivationFun` (Definition 4.1), pseudorandomness definitions (Definitions 2.1–2.3), finite-field Fourier coefficients (Definition 2.7), and small-bias distributions/generators (Definition 2.9).
- [`Prelims.lean`](Papers/toc_v005a003/Prelims.lean): Additive character orthogonality, Remark 2.5, Cauchy–Schwarz for expectations (Claim 2.6), Fourier orthonormality, Fourier inversion, Parseval's identity (Fact 2.8), character-to-statistical-distance bound (Lemma 2.4), translation-invariance closure under independent sums (Observation 3.4), and degree drop of discrete derivations (Observation 4.6).
- [`CaseSmallFourier.lean`](Papers/toc_v005a003/CaseSmallFourier.lean): Case I analysis for polynomials with all Fourier coefficients smaller than $\varepsilon^2 / 10$ — Lemma 4.2, Corollary 4.3, Lemma 4.4, Lemma 4.5, Lemma 4.7, and Lemma 3.2.
- [`CaseLargeFourier.lean`](Papers/toc_v005a003/CaseLargeFourier.lean): Case II analysis for polynomials with a Fourier coefficient of modulus at least $\varepsilon^2 / 10$ — Lemma 5.1, Lemma 5.2, Lemma 3.3, and the sharp degree-`1` boundary counterexample `lemma_3_3_counterexample_deg_one`.
- [`SmallBiasGen.lean`](Papers/toc_v005a003/SmallBiasGen.lean): Explicit self-contained construction of bit-string small-bias generators over arbitrary finite fields $F$ via extension fields `GaloisField` and the finite-field powering map $(x, y) \mapsto (\varphi(x^i y))_{i < n}$ plus modulo bit-rounding (`exists_smallBiasGen`).
- [`MainTheorem.lean`](Papers/toc_v005a003/MainTheorem.lean): Theorem 3.1, Theorem 1.1 (small-bias sum form, natural-log and base-2-log seed-length forms, and combined global-constant statement with $c = 9$), plus unconditional non-degenerate joint-hypothesis non-vacuity witnesses.

## Main Results

| Source Item | Lean Declaration (`Papers.toc_v005a003.*`) | Module |
| --- | --- | --- |
| Definition 2.1 | `IsPseudorandomAgainst` | `Defs.lean` |
| Definition 2.2 | `IsPseudorandomDeg` | `Defs.lean` |
| Definition 2.3 | `IsPRGDeg` | `Defs.lean` |
| Lemma 2.4 | `lemma_2_4` | `Prelims.lean` |
| Remark 2.5 | `remark_2_5` | `Prelims.lean` |
| Claim 2.6 | `claim_2_6` | `Prelims.lean` |
| Definition 2.7 | `hermitianInner`, `fourierCoeff`, `polyFourierCoeff` | `Defs.lean` |
| Fact 2.8 (Parseval) | `parseval`, `fact_2_8` | `Prelims.lean` |
| Definition 2.9 | `IsSmallBiasDist`, `IsSmallBiasGen` | `Defs.lean` |
| Theorem 1.1 | `theorem_1_1`, `theorem_1_1_sum_smallBias`, `theorem_1_1_seed_length`, `theorem_1_1_seed_length_logb2` | `MainTheorem.lean` |
| Theorem 3.1 | `theorem_3_1` | `MainTheorem.lean` |
| Lemma 3.2 | `lemma_3_2` | `CaseSmallFourier.lean` |
| Lemma 3.3 | `lemma_3_3` | `CaseLargeFourier.lean` |
| Observation 3.4 | `observation_3_4`, `isPseudorandomAgainst_addDist_of_forall_shift` | `Prelims.lean` |
| Definition 4.1 | `derivationPoly`, `derivationFun` | `Defs.lean` |
| Lemma 4.2 | `lemma_4_2` | `CaseSmallFourier.lean` |
| Corollary 4.3 | `corollary_4_3` | `CaseSmallFourier.lean` |
| Lemma 4.4 | `lemma_4_4` | `CaseSmallFourier.lean` |
| Lemma 4.5 | `lemma_4_5` | `CaseSmallFourier.lean` |
| Observation 4.6 | `observation_4_6` | `Prelims.lean` |
| Lemma 4.7 | `lemma_4_7` | `CaseSmallFourier.lean` |
| Lemma 5.1 | `lemma_5_1` | `CaseLargeFourier.lean` |
| Lemma 5.2 | `lemma_5_2` | `CaseLargeFourier.lean` |
| Finite-field small-bias PRG | `exists_smallBiasGen`, `isSmallBiasDist_fieldPoweringGen` | `SmallBiasGen.lean` |
| Non-vacuity witnesses | `nonvacuity_theorem_3_1`, `nonvacuity_lemma_3_2`, `nonvacuity_lemma_3_3` | `MainTheorem.lean` |
| Lemma 3.3 degree-1 witness | `lemma_3_3_counterexample_deg_one` | `CaseLargeFourier.lean` |

## Upstream Reuse

The formalization builds directly on:
- `Cslib.Probability.PMF` (`uniformOfFintype`, `uniformOfFintype_prod`, `uniformOfFintype_map_equiv`)
- `Cslib.Probability.StatisticalDistance` (total variation metric `dist` on `PMF`, `dist_eq`)
- `CslibFrontier.Probability.PMF.Map` (`map_apply_toReal`)
- `Mathlib.Algebra.Group.AddChar`, `Mathlib.Algebra.MvPolynomial.*`, and `Mathlib.FieldTheory.Finite.GaloisField`

## Formalization Notes

1. **Lemma 3.3 degree lower bound (`paper.md:174`, proof `paper.md:374`)**: The statement of Lemma 3.3 omits an explicit `d ≥ 2` condition, while the Section 5 proof relies on the linear approximation `ℓ(x + a)` having degree strictly less than `d`, which requires `2 ≤ d`. At `d = 1`, the claim fails: `Papers.toc_v005a003.lemma_3_3_counterexample_deg_one` verifies a concrete counterexample over `ZMod 2` (`n = 1`, `p(x) = x₀`, `D = PMF.pure 0`, `ε = 1/2`). Accordingly, `Papers.toc_v005a003.lemma_3_3` includes the sharp hypothesis `hd : 2 ≤ d`; Theorem 3.1 handles `d = 0` and `d = 1` directly before invoking Lemma 3.3 for `d ≥ 2`, so Theorem 3.1 holds for every `d : ℕ`.
2. **Theorem 1.1 source transcription and explicit domain (`paper.md:33`)**: The staged Markdown transcription drops a line in the statement of Theorem 1.1; the intended statement is unambiguously confirmed by the Abstract, Section 1 discussion, and Theorem 3.1. Because the asymptotic expressions $\varepsilon^{2^{c d}}$ and $2^{c d} \log(|F| n / \varepsilon)$ require non-degenerate parameters, `theorem_1_1` states the explicit domain `n ≥ 1`, `d ≥ 1`, and `0 < ε ≤ 1 / 2`, instantiated with the explicit constant `c = 9`.
3. **Theorem 3.1 inductive error parameter (`paper.md:181`)**: In the inductive step for `d ≥ 2`, the prose sets the intermediate error to `ε' = (ε / 10)^4`, for which `(ε' / 10)^(4^(d - 1))` would be slightly smaller than `(ε / 10)^(4^d)`. Choosing `ε' = 10 * (ε / 10)^4 = ε^4 / 1000` makes `(ε' / 10)^(4^(d - 1)) = (ε / 10)^(4^d)` hold identically while still satisfying `ε' ≤ min(ε^4 / 400, ε^3 / 10)` for all `0 < ε ≤ 2` (and `ε > 2` holds trivially since character expectations have modulus at most `1`), so Theorem 3.1 is proved verbatim as stated for all `d : ℕ` and `0 < ε`.
4. **Self-contained finite-field small-bias generator (`SmallBiasGen.lean`)**: Rather than axiomatizing a published finite-field small-bias generator, `exists_smallBiasGen` proves from first principles (using `GaloisField` extensions, a surjective `F`-linear functional, polynomial root counting, and modulo bit-rounding) that for any finite field `F`, `n ≥ 1`, and `0 < δ ≤ 1`, there exists a bit-string small-bias generator with `2^r ≤ 90 |F|^2 n^2 / δ^3`, keeping the entire formalization on standard Lean axioms alone.

## Source & Attribution

- **Title**: *Unconditional Pseudorandom Generators for Low-Degree Polynomials*
- **Author(s)**: Shachar Lovett
- **Copyright**: Copyright © Shachar Lovett (retained under CC BY 3.0).
- **Source**: `toc-v005a003`; DOI: https://doi.org/10.4086/toc.2009.v005a003; Theory of Computing
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
