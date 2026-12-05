# Formalization of `arXiv:0905.3346v1`: *A family of diophantine equations of the form $x^4 + 2nx^2y^2 + my^4 = z^2$ with no solutions in $(\mathbb{Z}^+)^3$*

## Formalization Notes

Theorem 1 (`main.tex`, Section 3, lines 85–109) and its proof hold as
stated. Two minor statement discrepancies in auxiliary and numerical sections of `arXiv:0905.3346v1`
are recorded below, together with machine-checked witnesses and sharp formulations.

### 1. Section 2, Equation (2) (`main.tex:63-77`, `arXiv:0905.3346v1`)

- **Source text**: For positive integer $\ell$, Equation `(2)` describes the solutions
  $(x, y, z) \in (\mathbb{Z}^+)^3$ of $x^2 + \ell y^2 = z^2$ satisfying $\gcd(x, y) = 1$ via
  $$x = \frac{d(\rho_1 k^2 - \rho_2 \lambda^2)}{2}, \quad y = d k \lambda, \quad z = \frac{d(\rho_1 k^2 + \rho_2 \lambda^2)}{2}$$
  with $d, k, \lambda, \rho_1, \rho_2 \in \mathbb{Z}^+$, $\gcd(k, \lambda) = 1$,
  $\rho_1 \rho_2 = \ell$, $d \in \{1, 2\}$, and $\rho_1 k^2 - \rho_2 \lambda^2 > 0$.
- **Note**: Every positive-integer solution with $\gcd(x, y) = 1$ admits parameters
  satisfying `(2)` (which is the only direction used in Section 3, at `(10a)` and
  `(12)`). For the converse direction, however, $d \in \{1, 2\}$ (even when $x, z \in
  \mathbb{Z}^+$) does not by itself force $\gcd(x, y) = 1$: coprimality of $x$ and $y$ is
  characterized pointwise by the exact parameter guard
  $d \cdot \gcd(\rho_1 k^2 - \rho_2 \lambda^2, 2 k \lambda) = 2$ (which at the solution-set level
  corresponds to Dickson's coprimality condition $\gcd(k, \rho_2) = \gcd(\lambda, \rho_1) = 1$ and
  matching parity selection between $d = 1$ and $d = 2$ [1, pp. 420–421]).
- **Lean counterexample**: `Papers.arxiv_0905_3346.exists_pos_sq_add_mul_sq_eq_sq_e2_params_gcd_ne_one` in
  `Papers/arxiv-0905.3346/AuxiliaryEquation.lean` verifies that for $\ell = 3$, $d = 2$, $k = 3$,
  $\lambda = 1$, $\rho_1 = 3$, and $\rho_2 = 1$, all conditions listed in `(2)` hold and the
  resulting values $(x, y, z) = (26, 6, 28)$ lie in $(\mathbb{Z}^+)^3$ with $26^2 + 3 \cdot 6^2 =
  28^2$, while $\gcd(26, 6) = 2 \neq 1$.
- **Sharp formulation**: `Papers/arxiv-0905.3346/AuxiliaryEquation.lean` proves both the exact
  necessity implication matching `(2)`
  (`Papers.arxiv_0905_3346.exists_coprime_aux_params_of_sq_add_mul_sq_eq_sq`) and the exact
  bidirectional characterization incorporating
  $d \cdot \gcd(\rho_1 k^2 - \rho_2 \lambda^2, 2 k \lambda) = 2$
  (`Papers.arxiv_0905_3346.sq_add_mul_sq_eq_sq_and_gcd_eq_one_iff`).

### 2. Section 4(ii), Row 8 of the $p \le 251$ Table (`main.tex:511-556`, line 528, `arXiv:0905.3346v1`)

- **Source text**: Section 4(ii) lists all integer combinations $(p, n, N, m)$ with $n, p, N > 0$,
  $m < 0$, $p$ and $N$ prime, $N = p - n^2$, $m = -N$, either $(n \equiv 0 \pmod{4} \wedge p
  \equiv 3 \pmod{8})$ or $(n \equiv 2 \pmod{4} \wedge p \equiv 7 \pmod{8})$, and $p \le 251$,
  stating that there are $29$ such combinations and displaying a $29$-row table whose Row 8
  (`main.tex:528`) is $(p, n, N, m) = (79, 2, 73, -73)$.
- **Note**: For $p = 79$ and $n = 2$, one has $p - n^2 = 79 - 4 = 75 \neq 73$, and
  $75 = 3 \times 25$ is composite, so Row 8 does not satisfy $N = p - n^2$ with $N$ prime. At the
  same time, the table omits the valid combination $(p, n, N, m) = (19, 4, 3, -3)$, where
  $19 \le 251$ is prime with $19 \equiv 3 \pmod{8}$, $4 \equiv 0 \pmod{4}$, and $N = 19 - 4^2 = 3$
  is prime. Because one invalid row is printed and one valid row is omitted, the stated total of
  $29$ combinations under $p \le 251$ remains exact.
- **Lean counterexample**: `Papers.arxiv_0905_3346.not_isNegSubPrimeExample_seventy_nine_two` and
  `Papers.arxiv_0905_3346.mem_negSubPrimeExampleSet_nineteen_four` in
  `Papers/arxiv-0905.3346/NumericalExamples.lean` verify that $(79, 2, 73, -73)$ fails the Section
  4(ii) predicate ($79 - 2^2 = 75$ is not prime) whereas $(19, 4, 3, -3)$ belongs to the intrinsic
  solution set `Papers.arxiv_0905_3346.negSubPrimeExampleSet`.
- **Sharp formulation**: `Papers.arxiv_0905_3346.negSubPrimeExampleSet_eq` and
  `Papers.arxiv_0905_3346.ncard_negSubPrimeExampleSet` in
  `Papers/arxiv-0905.3346/NumericalExamples.lean` prove that
  `Papers.arxiv_0905_3346.negSubPrimeExampleSet` has cardinality $29$ and equals the $28$ valid
  printed rows of Section 4(ii) together with $(19, 4, 3, -3)$
  (`Papers.arxiv_0905_3346.negSubPrimeExamples29`).

## Source & Attribution

- **Title**: *A family of diophantine equations of the form $x^4 + 2nx^2y^2 + my^4 = z^2$ with no solutions in $(\mathbb{Z}^+)^3$*
- **Author**: Konstantine Zelator (Department of Mathematics, The University of Toledo)
- **Source**: https://arxiv.org/abs/0905.3346 (`arXiv:0905.3346v1`, submitted 20 May 2009)
- **Copyright**: Copyright © 2009 Konstantine Zelator, retained under the Creative Commons Attribution 3.0 Unported license.
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications**: These Lean 4 modules (`Papers/arxiv-0905.3346.lean` and `Papers/arxiv-0905.3346/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from the source preprint. No endorsement by or affiliation with the original author or copyright holder is implied.

## Overview & Mathematical Scope

This directory formalizes Konstantine Zelator's paper `arXiv:0905.3346v1` in Lean 4. Every theorem in this directory is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom pillars and no unproven conjecture assumptions.

### Scope Summary

- **Sections 2, 3, and 4 (main content of the paper)**: Formalized in full.
  - **Section 2**: Positive-integer parametric formulas for $x^2 + \ell y^2 = z^2$ ($\ell > 0$), necessity of the $d \in \{1, 2\}$ parametrization (`(2)`) when $\gcd(x, y) = 1$, positive-integer witness showing that the converse of `(2)` also requires $d \cdot \gcd(\rho_1 k^2 - \rho_2 \lambda^2, 2 k \lambda) = 2$, and the exact bidirectional characterization for coprime solutions.
  - **Section 3**: **Theorem 1** (`Papers.arxiv_0905_3346.not_exists_pos_quartic_eq_sq` and `Papers.arxiv_0905_3346.not_exists_nat_pos_quartic_eq_sq`), proving that $x^4 + 2 n x^2 y^2 + m y^4 = z^2$ has no solution in $(\mathbb{Z}^+)^3$ whenever $n > 0$ and odd prime $p > 0$ satisfy $(n \equiv 0 \pmod{4} \wedge p \equiv 3 \pmod{8})$ or $(n \equiv 2 \pmod{4} \wedge p \equiv 7 \pmod{8})$ and either $m = n^2 - p > 0$ is prime or $N = -m = p - n^2 > 0$ is prime, together with all intermediate reduction, congruence, fourth-power factorization, and infinite-descent lemmas, concrete branch instances, and counterexample witnesses demonstrating sharpness of each hypothesis.
  - **Section 4**: Intrinsic set definitions and complete classifications of all $24$ parameter triples $(n, p, m)$ with $n \le 16$ (`Section 4(i)`) and all $29$ parameter tuples $(p, n, N, m)$ with $p \le 251$ (`Section 4(ii)`, documenting and repairing the single printed entry at Row 8 where $(79, 2, 73, -73)$ appears in place of $(19, 4, 3, -3)$), with insolvability of every family member deduced from Theorem 1.
- **Section 5 (Historical Commentary)**: All explicit algebraic, local-global, quadratic-reciprocity, and infinite-descent results stated in Section 5 are proved under standard Lean axioms:
  - The Hasse–Minkowski local-global principle for homogeneous degree-$2$ integer polynomials $F \in \mathbb{Z}[x_1, \ldots, x_n]$ (`Papers.arxiv_0905_3346.hasse_principle_homogeneous_deg_two`).
  - The Aitken–Lemmermeyer equivalence between $a x^4 + b x^2 y^2 + c y^4 = d z^2$ (`(13)`) and $a u^2 + b v^2 + c w^2 = d z^2,\ u w = v^2$ (`(14)`) globally over commutative rings (including $\mathbb{Z}$ and $\mathbb{R}$) and primitively modulo $p^k$ for $k \ge 2$ and for $k = 1$ when $p \nmid d$.
  - Global insolvability in $\mathbb{Z}^3 \setminus \{0\}$, real solvability in $\mathbb{R}^3 \setminus \{0\}$, prime-power $p$-primitive modular solvability modulo $p^k$ for all primes $p$ and exponents $k \ge 1$, and the resulting complete Hasse-principle counterexample theorems for the Aitken–Lemmermeyer family $x^4 - q y^4 = d z^2$, its associated quadric system $u^2 - q w^2 = d z^2,\ u w = v^2$, the Lind–Reichardt equation $x^4 - 17 y^4 = 2 z^2$, and the odd-divisor specialization $x^4 - 17 y^4 = 19 z^2$.
  - Wakulicz's elementary descent theorem that $x^4 + 9 x^2 y^2 + 27 y^4 = z^2$ has no solution in $(\mathbb{Z}^+)^3$, together with its corollary that $x^3 + y^3 = 2 z^3$ has no solution in $\mathbb{Z}^3$ with $x \neq y$ and $z \neq 0$.
  - Passing historical literature citations mentioned qualitatively in Section 5 without proofs in the paper — namely Selmer's cubic counterexample $3 x^3 + 4 y^3 + 5 z^3 = 0$ [3] and general survey references [1, 7, 8] — remain historical context outside the scope of this formalization.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella | `Papers/arxiv-0905.3346.lean` | Re-exports all modules for `arXiv:0905.3346v1` |
| Section 2 (`main.tex:49-82`) | `Papers/arxiv-0905.3346/AuxiliaryEquation.lean` | `Papers.arxiv_0905_3346.sq_add_mul_sq_eq_sq_pos_iff`, `Papers.arxiv_0905_3346.exists_coprime_aux_params_of_sq_add_mul_sq_eq_sq`, `Papers.arxiv_0905_3346.exists_coprime_aux_two_mul_of_sq_add_mul_sq_eq_sq`, `Papers.arxiv_0905_3346.exists_pos_sq_add_mul_sq_eq_sq_e2_params_gcd_ne_one`, `Papers.arxiv_0905_3346.sq_add_mul_sq_eq_sq_and_gcd_eq_one_iff`, `Papers.arxiv_0905_3346.eq_two_of_odd_mul_aux_two_mul`, `Papers.arxiv_0905_3346.exists_pos_sq_of_mul_eq_sq_of_gcd_eq_one`, `Papers.arxiv_0905_3346.exists_pos_fourth_of_mul_eq_fourth_of_gcd_eq_one` |
| Section 3 (`main.tex:83-465`) | `Papers/arxiv-0905.3346/QuarticInsolvability.lean` | `Papers.arxiv_0905_3346.not_exists_pos_quartic_eq_sq`, `Papers.arxiv_0905_3346.not_exists_nat_pos_quartic_eq_sq`, `Papers.arxiv_0905_3346.exists_coprime_pos_quartic_eq_sq_le`, `Papers.arxiv_0905_3346.odd_and_even_and_gcd_eq_one_of_coprime_quartic_eq_sq`, `Papers.arxiv_0905_3346.exists_fourth_power_split_of_coprime_quartic_eq_sq`, `Papers.arxiv_0905_3346.exists_lt_pos_quartic_eq_sq_of_pos_sub_prime`, `Papers.arxiv_0905_3346.exists_lt_pos_quartic_eq_sq_of_neg_sub_prime`, plus 4 concrete branch instances and 4 hypothesis-sharpness witnesses |
| Section 4 (`main.tex:467-556`) | `Papers/arxiv-0905.3346/NumericalExamples.lean` | `Papers.arxiv_0905_3346.IsPosSubPrimeExample`, `Papers.arxiv_0905_3346.posSubPrimeExampleSet_eq`, `Papers.arxiv_0905_3346.ncard_posSubPrimeExampleSet`, `Papers.arxiv_0905_3346.not_exists_pos_quartic_eq_sq_of_mem_posSubPrimeExampleSet`, `Papers.arxiv_0905_3346.IsNegSubPrimeExample`, `Papers.arxiv_0905_3346.not_isNegSubPrimeExample_seventy_nine_two`, `Papers.arxiv_0905_3346.mem_negSubPrimeExampleSet_nineteen_four`, `Papers.arxiv_0905_3346.negSubPrimeExampleSet_eq`, `Papers.arxiv_0905_3346.ncard_negSubPrimeExampleSet`, `Papers.arxiv_0905_3346.not_exists_pos_quartic_eq_sq_of_mem_negSubPrimeExampleSet` |
| Section 5 (`main.tex:596-647`) | `Papers/arxiv-0905.3346/QuarticCommentary.lean` | `Papers.arxiv_0905_3346.hasse_principle_homogeneous_deg_two`, `Papers.arxiv_0905_3346.exists_ne_zero_quartic_eq_sq_iff_quadric_system`, `Papers.arxiv_0905_3346.exists_prim_mod_pow_quartic_iff_quadric_system`, `Papers.arxiv_0905_3346.exists_prim_mod_quartic_iff_quadric_system_of_not_dvd`, `Papers.arxiv_0905_3346.not_exists_int_ne_zero_aitken_lemmermeyer`, `Papers.arxiv_0905_3346.not_exists_int_ne_zero_lind_reichardt`, `Papers.arxiv_0905_3346.exists_real_ne_zero_lind_reichardt` |
| Section 5 (`main.tex:635-650`) | `Papers/arxiv-0905.3346/QuarticLocalGlobal.lean` | `Papers.arxiv_0905_3346.exists_real_ne_zero_aitken_lemmermeyer`, `Papers.arxiv_0905_3346.exists_prim_mod_pow_aitken_lemmermeyer`, `Papers.arxiv_0905_3346.aitken_lemmermeyer_hasse_counterexample`, `Papers.arxiv_0905_3346.aitken_lemmermeyer_quadric_system_hasse_counterexample`, `Papers.arxiv_0905_3346.exists_prim_mod_pow_lind_reichardt`, `Papers.arxiv_0905_3346.lind_reichardt_hasse_counterexample`, `Papers.arxiv_0905_3346.aitken_lemmermeyer_seventeen_nineteen_hasse_counterexample` |
| Section 5 (`main.tex:657-662`) | `Papers/arxiv-0905.3346/WakuliczQuartic.lean` | `Papers.arxiv_0905_3346.not_exists_pos_wakulicz_quartic`, `Papers.arxiv_0905_3346.not_exists_nat_pos_wakulicz_quartic`, `Papers.arxiv_0905_3346.not_exists_pos_companion_quartic`, `Papers.arxiv_0905_3346.not_exists_int_cube_add_cube_eq_two_mul_cube`, `Papers.arxiv_0905_3346.exists_int_cube_add_cube_eq_two_mul_cube_diag`, `Papers.arxiv_0905_3346.exists_int_cube_add_cube_eq_two_mul_cube_zero` |

## Statement Notes

See `## Formalization Notes` for details on the converse coprimality condition in Section 2 `(2)` and the single swapped entry in the Section 4(ii) table (`(79, 2, 73, -73)` vs. `(19, 4, 3, -3)`).
