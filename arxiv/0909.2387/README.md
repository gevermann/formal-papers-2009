# On the Transcendence of Some Infinite Sums (`arXiv:0909.2387`)

## Formalization Notes

Source: Pingzhi Yuan and Juan Li, *On the transcendence of some infinite sums*, `arXiv:0909.2387`
(Journal of the London Mathematical Society, DOI `10.1112/jlms/jdp029`).

### 1. Omitted Nonzero Scalar Factor and Shift Ordering in Theorem 1.1 and Proposition 3.2

- **Location**: `main.tex`, Section 1, Theorem 1.1 (lines 193–209),
  and Section 3, Proposition 3.2 (lines 453–471).
- **Note**: The displayed exceptional clauses of Theorem 1.1 (equations (2)–(3))
  and Proposition 3.2 list the single canonical numerators $16n^2 + 12n - 1$ (for $q = 4$,
  $(s_1, s_2, s_3, s_4) = (1, 2, 3, 4)$) and $36n^2 + 36n - 1$ (for $q = 6$,
  $(s_1, s_2, s_3, s_4) = (1, 2, 4, 5)$) without explicitly including an arbitrary nonzero constant
  factor $c \in \overline{\mathbb{Q}}^{\times}$ or arbitrary permutations of $(s_1, s_2, s_3, s_4)$.
  In the proof of Proposition 3.2 itself (`main.tex`, lines 581–583 and 596–599), the authors
  explicitly retain the nonzero scalar multiples $\frac{2}{3} f(r_1)$ and $f(r_2)$. Any nonzero
  rational multiple of either canonical numerator satisfies all hypotheses of Theorem 1.1 and
  Proposition 3.2 while still evaluating to $0$ (hence not transcendental).
  Additionally, the displayed hypothesis of Proposition 3.2 (`main.tex`, line 458) contains a
  typographical `$= 0$` on $T$ alongside a transcendence conclusion.
- **Counterexample**: Taking $(\alpha, \beta, \gamma) = (32, 24, -2) = 2 \cdot (16, 12, -1)$ with
  $q = 4$ and $s = (1, 2, 3, 4)$ satisfies all hypotheses of Theorem 1.1 and Proposition 3.2
  ($\alpha, \beta, \gamma \in \mathbb{Q} \subset \overline{\mathbb{Q}}$, distinct shifts in
  $\{1, 2, 3, 4\}$, $\gcd(1, 2, 3, 4, 4) = 1$,
  $\gcd(32x^2 + 24x - 2, (4x+1)(4x+2)(4x+3)(4x+4)) = 1$, $\Phi_4$ irreducible over $\mathbb{Q}$,
  and $\rho = 2$), yet $T = 0$ is not transcendental while $32x^2 + 24x - 2 \neq 16x^2 + 12x - 1$.
  This counterexample is formally verified in
  `Papers.arxiv_0909_2387.counterexample_scaled_q4_not_transcendental`
  (`Papers/arxiv_0909_2387/Examples.lean`).
- **Formalized sharp statement**: The predicate `Papers.arxiv_0909_2387.IsDeg4Exceptional`
  (`Papers/arxiv_0909_2387/Defs.lean`) characterizes the exact exceptional families up to
  permutation of $s$ and nonzero scalar multiplication of $\alpha x^2 + \beta x + \gamma$. Both
  the vanishing implication (`theorem1_1_of_eq_zero`, `prop3_2_of_eq_zero`) and the biconditional
  transcendence characterization (`theorem1_1_transcendental_iff`, `prop3_2_transcendental_iff`,
  with the typographical `$= 0$` omitted from the hypothesis) are proved unconditionally under
  standard Lean axioms.

## Source & Attribution

- **Title**: *On the transcendence of some infinite sums*
- **Author(s)**: Pingzhi Yuan, Juan Li
- **Copyright**: Copyright © 2009 Pingzhi Yuan, Juan Li (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0909.2387 (`arXiv:0909.2387`); DOI: https://doi.org/10.1112/jlms/jdp029; Journal of the London Mathematical Society
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors is implied.

## Overview

This formalization proves every mathematical result in Pingzhi Yuan and Juan Li's paper *On the transcendence of some infinite sums* (`arXiv:0909.2387`)—establishing necessary and sufficient conditions for the transcendence of convergent infinite sums

$$T = \sum_{n=0}^{\infty} \frac{\alpha n^2 + \beta n + \gamma}{(q n + s_1)(q n + s_2)(q n + s_3)(q n + s_4)}$$

with algebraic coefficients $\alpha, \beta, \gamma \in \overline{\mathbb{Q}}$, distinct positive integers $s_1, s_2, s_3, s_4 \le q$, $\gcd(\alpha x^2 + \beta x + \gamma, \prod_i (qx + s_i)) = 1$, $\gcd(s_1, s_2, s_3, s_4, q) = 1$, and $\Phi_q$ irreducible over $\mathbb{Q}(\alpha, \beta, \gamma)$: $T$ is transcendental over $\mathbb{Q}$ if and only if $(q, \{s_1, s_2, s_3, s_4\}, \alpha x^2 + \beta x + \gamma)$ is not a nonzero scalar multiple of either the $q = 4$ family $(16 x^2 + 12 x - 1, \{1, 2, 3, 4\})$ or the $q = 6$ family $(36 x^2 + 36 x - 1, \{1, 2, 4, 5\})$.

All paper modules and all supporting periodic-sum prerequisites in `PaperLib.NumberTheory.PeriodicSum.*` are proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

## Module Structure

### Supporting Reusable Theory (`PaperLib.NumberTheory.PeriodicSum.*`)

- `PaperLib.NumberTheory.PeriodicSum.FourierLog`: ordered periodic harmonic sums `NumberTheory.periodicHarmonicSum`, discrete Fourier inversion in terms of logarithms of algebraic numbers, and transcendence via Baker's theorem (`NumberTheory.eq_zero_or_transcendental_periodicHarmonicSum`).
- `PaperLib.NumberTheory.PeriodicSum.PartialFraction`: Lagrange partial-fraction coefficients, Tijdeman's periodic function and algebraic shift reduction, and the Adhikari–Saradha–Shorey–Tijdeman theorem (`NumberTheory.eq_zero_or_transcendental_tsum_div_of_isReducedRationalDenom`, `NumberTheory.exists_tijdeman_decomp_tsum_div_of_squarefree_splits`).
- `PaperLib.NumberTheory.PeriodicSum.SmoothDirichlet`: Ko–Sun counting of coprime arithmetic progressions (`NumberTheory.card_filter_coprime_add_mul_dvd`, `NumberTheory.totient_div_ge_totient_div`), Okada weights and coefficients, and analytic continuation of smooth Dirichlet factors.
- `PaperLib.NumberTheory.PeriodicSum.Okada`: Okada's vanishing criterion (`NumberTheory.periodicHarmonicSum_eq_zero_iff_okada_adjoin`), the Saradha–Tijdeman decomposition lemma (`NumberTheory.periodicHarmonicSum_eq_zero_iff_saradhaTijdeman_adjoin`), multiplicative scaling invariance (`NumberTheory.periodicHarmonicSum_comp_mul_eq_zero_adjoin`), and the Baker–Birch–Wirsing theorem.
- `PaperLib.NumberTheory.PeriodicSum.RationalSeries`: two-point and three-point non-vanishing, degree-two transcendence (`NumberTheory.transcendental_tsum_div_linear_mul_linear_iff`), and the Saradha–Tijdeman degree-three theorem (`NumberTheory.transcendental_tsum_degThree`, `NumberTheory.transcendental_tsum_degThree_iff`).

### Paper Formalization (`Papers.arxiv_0909_2387.*`)

- `Papers/arxiv_0909_2387.lean`: root umbrella importing all paper modules.
- `Papers/arxiv_0909_2387/Prelims.lean`: 1-to-1 recalls inside `Papers.arxiv_0909_2387` of the Section 1 and Section 2 cited theorems and numbered lemmas (`baker_birch_wirsing_ne_zero`, `baker_birch_wirsing_transcendental`, `deg2_transcendental_iff`, `theoremA_okada`, `lemma2_1_decomposition`, `lemma2_2_scaling`, `theoremB_adhikari_saradha_shorey_tijdeman`, `theoremC_saradha_tijdeman_deg3`, `theoremC_saradha_tijdeman_deg3_iff`, `lemma2_3_ko_sun`).
- `Papers/arxiv_0909_2387/Defs.lean`: `generalRatSum`, `deg4NumPoly`, `deg4Series`, `IsDeg4Exceptional`, `coprimeCount`, partial-fraction and field-equality bridges, common-GCD scaling, and elementary evaluations of the canonical $q = 4$ and $q = 6$ zero series.
- `Papers/arxiv_0909_2387/CoprimeBounds.lean`: Proposition 3.1 (`prop3_1_exists_not_coprime`, `prop3_1_coprimeCount_lt`), shared prime divisors (`exists_dvd_ne_of_generalRatSum_eq_zero`), exclusion of $\rho = 3$ (`deg4_coprimeCount_ne_three`, `deg4_coprimeCount_le_two`), exclusion of $\gcd(r_0, r_1, q) > 2$ (`false_of_two_lt_gcd`), and four-term linear residue reconstruction (`exists_deg4NumPoly_of_linear_residues`).
- `Papers/arxiv_0909_2387/TwoAdicClaim.lean`: $q$-smooth two-adic reciprocal series evaluations, the Section 3 power-of-two Claim (`prop3_2_claim_two_pow_mul_ne_zero`), and canonical Lagrange residue evaluations (`lagrangeCoeff_q4_of_range`, `lagrangeCoeff_q6_of_range`).
- `Papers/arxiv_0909_2387/TwoCoprime.lean`: Proposition 3.2 (`prop3_2_of_eq_zero`, `prop3_2_transcendental_iff`) covering $2 \parallel q$, $q = 4$, and $4 \mid q \land q > 4$, plus the linear-residue corollary (`linear_two_coprime_exceptional`).
- `Papers/arxiv_0909_2387/ShiftReduction.lean`: unit selection, inverse modular shifts (`mulInvShift`), multiplicative shift-subtraction, $2 \parallel q$ three-even elimination, and four-node collision/coprime lemmas.
- `Papers/arxiv_0909_2387/OneCoprime.lean`: Proposition 3.3 (`prop3_3_coprimeCount_ne_one`).
- `Papers/arxiv_0909_2387/ZeroCoprime.lean`: Proposition 3.4 (`prop3_4_coprimeCount_ne_zero`), covering Cases 1 and 2(i)–(ii).
- `Papers/arxiv_0909_2387/Examples.lean`: Section 1 examples (degree-3 positivity and transcendence, Lehmer's $\pi / 3$ evaluation and transcendence, Tijdeman's reduction identity) and the scalar-multiple counterexample (`counterexample_scaled_q4_not_transcendental`).
- `Papers/arxiv_0909_2387/Main.lean`: Theorem 1.1 (`theorem1_1_of_eq_zero`, `theorem1_1_transcendental_iff`, `theorem1_1_transcendental_of_not_exceptional`), the common-GCD extension (`theorem1_1_general_gcd_transcendental_iff`), and non-vacuity witnesses.

## Correspondence with Source Paper (`arXiv:0909.2387`)

| Source Result | Lean Declaration(s) |
|:--- |:--- |
| Section 1, Baker–Birch–Wirsing theorem | `Papers.arxiv_0909_2387.baker_birch_wirsing_ne_zero`, `baker_birch_wirsing_transcendental` |
| Section 1, degree-2 remark | `Papers.arxiv_0909_2387.deg2_transcendental_iff` |
| Section 1, $\sum \frac{1}{(3n+1)(3n+2)(3n+3)} > 0$ transcendental | `Papers.arxiv_0909_2387.example_deg3_pos`, `example_deg3_transcendental` |
| Section 1, Lehmer $\sum \frac{1}{(n+1)(2n+1)(4n+1)} = \frac{\pi}{3}$ | `Papers.arxiv_0909_2387.example_lehmer_eq_pi_div_three`, `example_lehmer_transcendental` |
| Section 1, Tijdeman reduction example | `Papers.arxiv_0909_2387.example_tijdeman_reduction_eq_sub_linear`, `example_tijdeman_reduction_eq_deg2` |
| Section 1, Theorem 1.1 & eqs. (2)–(3) | `Papers.arxiv_0909_2387.theorem1_1_transcendental_iff`, `theorem1_1_of_eq_zero`, `canonicalDeg4Q4Series_eq_zero`, `canonicalDeg4Q6Series_eq_zero` |
| Section 2, Theorem A (Okada) | `Papers.arxiv_0909_2387.theoremA_okada` |
| Section 2, Lemma 2.1 (Decomposition Lemma) | `Papers.arxiv_0909_2387.lemma2_1_decomposition` |
| Section 2, Lemma 2.2 (Scaling invariance) | `Papers.arxiv_0909_2387.lemma2_2_scaling` |
| Section 2, Theorem B (Adhikari–Saradha–Shorey–Tijdeman) | `Papers.arxiv_0909_2387.theoremB_adhikari_saradha_shorey_tijdeman` |
| Section 2, Theorem C (Saradha–Tijdeman degree 3) | `Papers.arxiv_0909_2387.theoremC_saradha_tijdeman_deg3`, `theoremC_saradha_tijdeman_deg3_iff` |
| Section 2, Lemma 2.3 (Ko–Sun) | `Papers.arxiv_0909_2387.lemma2_3_ko_sun` |
| Section 3, Proposition 3.1 | `Papers.arxiv_0909_2387.prop3_1_exists_not_coprime`, `prop3_1_coprimeCount_lt` |
| Section 3, exclusion of $\rho = 3$ | `Papers.arxiv_0909_2387.deg4_coprimeCount_ne_three`, `deg4_coprimeCount_le_two` |
| Section 3, Claim (within Proposition 3.2) | `Papers.arxiv_0909_2387.prop3_2_claim_two_pow_mul_ne_zero` |
| Section 3, Proposition 3.2 ($\rho = 2$) | `Papers.arxiv_0909_2387.prop3_2_of_eq_zero`, `prop3_2_transcendental_iff` |
| Section 3, Proposition 3.3 ($\rho = 1$) | `Papers.arxiv_0909_2387.prop3_3_coprimeCount_ne_one` |
| Section 3, Proposition 3.4 ($\rho = 0$) | `Papers.arxiv_0909_2387.prop3_4_coprimeCount_ne_zero` |
