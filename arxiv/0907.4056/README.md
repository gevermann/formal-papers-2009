# Series Evaluation of a Quartic Integral (`arXiv:0907.4056v1`)

Lean 4 (`v4.36.0`) formalization of Moa Apagodu, *Series Evaluation of a Quartic Integral*
(`arXiv:0907.4056v1`). Every formalized theorem, definition, creative-telescoping identity,
differential equation, recurrence, and counterexample is proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero `megatheorem`s, and zero
open-conjecture hypotheses.

## Source & Attribution

- **Title**: *Series Evaluation of a Quartic Integral*
- **Author(s)**: Moa Apagodu (Department of Mathematics, Virginia Commonwealth University)
- **Source**: https://arxiv.org/abs/0907.4056 (formalized version: `arXiv:0907.4056v1`, 2009-07-23)
- **Copyright / Public-Domain Dedication**: Dedicated to the public domain by the author under the
  Creative Commons Public Domain Dedication and Certification; original authorship credited to
  Moa Apagodu (2009).
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification
  (https://creativecommons.org/licenses/publicdomain/; cf. CC0 1.0 Universal
  https://creativecommons.org/publicdomain/zero/1.0/ and
  https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Disclaimer of Warranties**: The source preprint and this adaptation are provided "as-is",
  without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_0907_4056/`, the
  umbrella module `Papers/arxiv_0907_4056.lean`, and this `README.md` are an AI-generated
  mathematical formalization adapted from `arXiv:0907.4056v1`. No endorsement by or affiliation
  with the original author is implied.

## Scope and Module Mapping

All declarations reside in `namespace Papers.arxiv_0907_4056` and are exported through the
umbrella module [`Papers/arxiv_0907_4056.lean`](Papers/arxiv_0907_4056/)
(`'Papers.arxiv_0907_4056'`).

- **Formalized results**: All four theorems of `arXiv:0907.4056v1` (Theorem 1 hypergeometric
  evaluation, Theorem 2 single-sum Maclaurin evaluation of Moll's quartic integral, Theorem 3
  one-parameter trinomial generalization, and Theorem 4 two-parameter trinomial generalization),
  sharp necessary and sufficient Lebesgue integrability conditions on `(0, ∞)`, sharp convergence
  disks with divergence proofs outside the open radius of convergence, the full Almkvist–Zeilberger
  creative-telescoping proofs (certificates, variable substitutions, differentiation under the
  integral sign, annihilating second-order differential equations, ODE-to-recurrence translation,
  two-step coefficient recurrences, direct integral initial conditions, recurrence uniqueness, and
  non-circular Almkvist–Zeilberger series closure), Moll's polynomial $P_m \in \mathbb{R}[X]$ of
  degree $m$, the `(Polypart)` factorization, Newton's binomial expansion of $(1 + a)^{m+1/2}$,
  the finite convolution formulas for $d_n(m) = [a^n] P_m(a)$, and the $n = 2$ specialization of
  the closing polynomial-part problem.
- **Open problem note**: The closing `Problem` (`main.tex`, lines 197–206) poses an open research
  question asking whether an analogous polynomial factorization exists for general $n$; it makes no
  general theorem claim beyond the $n = 2$ specialization on line 208, which is formalized in
  [`MollPolynomial.lean`](Papers/arxiv_0907_4056/MollPolynomial.lean).

| Module | Compiled `.tex` correspondence (`arXiv:0907.4056v1`) | Principal Lean declarations (`Papers.arxiv_0907_4056.*`) |
| :--- | :--- | :--- |
| [`Integrability.lean`](Papers/arxiv_0907_4056/Integrability.lean) | Integrands, Maclaurin coefficients, and existence domains for Theorems 1–4 (`main.tex`, lines 56–60, 81–86, 147–164, 186–195) | `quarticMaclaurinCoeff`, `trinomialMaclaurinCoeff`, `trinomialMaclaurinCoeff_two`, `quarticIntegrand`, `quarticIntegral`, `trinomialIntegrand`, `trinomialZIntegrand`, `trinomialIntegral`, `integrableOn_quartic_iff`, `integrableOn_trinomial_int_iff`, `integrableOn_trinomialZIntegrand_iff`, `integrableOn_paramTrinomial_iff` |
| [`SeriesEval.lean`](Papers/arxiv_0907_4056/SeriesEval.lean) | Theorems 2, 3, and 4 and sharp convergence disks (`main.tex`, lines 81–86, 147–156, 186–195) | `hasSum_quartic_integral`, `hasSum_quarticMaclaurinCoeff`, `quartic_integral_eq_tsum`, `hasSum_trinomial_integral`, `hasSum_trinomialMaclaurinCoeff`, `trinomial_integral_eq_tsum`, `trinomial_integral_nat_eq_tsum`, `hasSum_paramTrinomial_integral`, `paramTrinomial_integral_eq_tsum`, `paramTrinomial_integral_nat_eq_tsum`, `not_summable_quarticMaclaurinCoeff_of_one_lt`, `not_summable_trinomialMaclaurinCoeff_of_two_lt`, `not_summable_paramTrinomial_of_two_lt` |
| [`CreativeTelescoping.lean`](Papers/arxiv_0907_4056/CreativeTelescoping.lean) | Almkvist–Zeilberger certificates, `z = x^n` change of variables, creative telescoping identities, and two-step recurrences (`main.tex`, lines 96–120, 160–184) | `quarticAZCert`, `trinomialAZCert`, `trinomialAZCertZ`, `trinomialAZCert_two`, `trinomial_integral_eq_z_sub`, `quartic_creative_telescoping`, `trinomialZ_creative_telescoping`, `trinomial_creative_telescoping`, `quarticMaclaurinCoeff_recurrence`, `trinomialMaclaurinCoeff_recurrence` |
| [`AnnihilatingODE.lean`](Papers/arxiv_0907_4056/AnnihilatingODE.lean) | Differentiation under the integral sign, annihilating second-order ODEs, ODE-to-recurrence translation, direct initial conditions, uniqueness, and AZ series closure (`main.tex`, lines 108–120, 166–184) | `quarticIntegral_ode`, `trinomialIntegral_ode`, `quartic_ode_to_recurrence`, `trinomial_ode_to_recurrence`, `quarticMaclaurinCoeff_zero_eq_integral`, `quarticMaclaurinCoeff_one_eq_deriv`, `trinomialMaclaurinCoeff_zero_eq_integral`, `trinomialMaclaurinCoeff_one_eq_deriv`, `eq_quarticMaclaurinCoeff_of_recurrence`, `eq_trinomialMaclaurinCoeff_of_recurrence`, `hasSum_trinomial_integral_via_az`, `hasSum_quartic_integral_via_az` |
| [`HypergeometricEval.lean`](Papers/arxiv_0907_4056/HypergeometricEval.lean) | Theorem 1 and rising-factorial `${}_2F_1` evaluation (`main.tex`, lines 56–70) | `ordinaryHypergeometric_neg_nat_eq_sum`, `ascPochhammer_eval_neg_nat_add_half_ne_zero`, `quartic_integral_eq_hypergeometric`, `quarticIntegral_eq_hypergeometric` |
| [`MollPolynomial.lean`](Papers/arxiv_0907_4056/MollPolynomial.lean) | $P_m(a)$, `(Polypart)`, Newton's binomial expansion, $d_n(m)$, and $n = 2$ `Problem` specialization (`main.tex`, lines 73–77, 124–145, 197–208) | `mollPoly`, `eval_mollPoly`, `eval_mollPoly_neg_one`, `natDegree_mollPoly`, `mollPoly_zero`, `mollPoly_one`, `quarticIntegral_eq_mollPoly`, `eval_mollPoly_eq_tsum`, `hasSum_one_add_rpow_half`, `one_add_rpow_half_eq_tsum`, `coeff_mollPoly_eq_sum_antidiagonal`, `coeff_mollPoly_eq_sum_range`, `inv_closedForm_two_mul_trinomial_tsum_eq_eval_mollPoly`, `not_exists_poly_eq_literal_closedForm_mul_tsum_forall` |

## Formalization Notes

All four main theorems (Theorems 1–4), the `(Polypart)` factorization (`main.tex:129`), and the
finite convolution formulas for $d_n(m)$ (`main.tex:143–145`) in `arXiv:0907.4056v1` hold on their
natural domains of convergence. In four intermediate proof displays and the closing $n = 2$ remark
of `arXiv:0907.4056v1`, small typographical discrepancies appear in the printed formulas; each is
accompanied by a compiling counterexample and a repaired theorem proved under standard Lean axioms:

1. **Shifted recurrence index in the proof of Theorem 2 (`main.tex:117`, `arXiv:0907.4056v1`)**:
   The printed display writes
   `(-4l^2 + (-8m - 8)l - 4m - 3) a_l(m) + (4l^2 + 12l + 8) a_l(m)(l + 2) = 0`, writing the
   index shift `l + 2` as a multiplicative factor rather than `a_{l+2}(m)`.
   - Counterexample: `Papers.arxiv_0907_4056.quarticMaclaurinCoeff_literal_mul_ne_zero`
     ([`CreativeTelescoping.lean`](Papers/arxiv_0907_4056/CreativeTelescoping.lean)) verifies at `m = 0, l = 0` that the
     literal expression evaluates to `13 * a_0(0) > 0`.
   - Repaired statement: `Papers.arxiv_0907_4056.quarticMaclaurinCoeff_recurrence`
     ([`CreativeTelescoping.lean`](Papers/arxiv_0907_4056/CreativeTelescoping.lean)) proves the shifted two-step
     recurrence with `a_{l+2}(m)` for all `m, l : ℕ`.

2. **Linear coefficient after `z = x^n` in the proof of Theorem 3 (`main.tex:163`, `arXiv:0907.4056v1`)**:
   Substituting `z = x^n` into `(x^{2n} + n a x^n + 1)^{-(m+1)}` gives denominator factor
   `z^2 + n a z + 1`; the printed display carries over `2 a` from `n = 2`.
   - Counterexample: `Papers.arxiv_0907_4056.trinomial_integral_ne_literal_two_z_sub`
     ([`CreativeTelescoping.lean`](Papers/arxiv_0907_4056/CreativeTelescoping.lean)) proves at `n = 3, m = 0, a = 1/2`
     that the original integral differs strictly from the printed `2 a` integral.
   - Repaired statement: `Papers.arxiv_0907_4056.trinomial_integral_eq_z_sub`
     ([`CreativeTelescoping.lean`](Papers/arxiv_0907_4056/CreativeTelescoping.lean)) proves the change-of-variables
     identity with linear coefficient `n * a` for all `0 < n`, `m : ℕ`, and `-2 < n * a`.

3. **Leading `D_a^2` coefficient in the proof of Theorem 3 (`main.tex:169,181`, `arXiv:0907.4056v1`)**:
   For the unscaled `z`-integrand `(n (z^2 + b z + 1)^{m+1} z^{1 - 1/n})^{-1}` with certificate
   `R(z, b)` (`main.tex:175`), the second-order creative-telescoping term is `-n^2 (b^2 - 4) D_b^2`
   (rescaling under `b = n a` to `-(n^2 a^2 - 4) D_a^2`), whereas lines 169 and 181 print
   `-n^2 (a^2 - 1) D_a^2`.
   - Counterexamples: `Papers.arxiv_0907_4056.trinomialZ_creative_telescoping_literal_ne`
     ([`CreativeTelescoping.lean`](Papers/arxiv_0907_4056/CreativeTelescoping.lean)) and
     `Papers.arxiv_0907_4056.trinomialIntegral_literal_ode_ne_zero`
     ([`AnnihilatingODE.lean`](Papers/arxiv_0907_4056/AnnihilatingODE.lean)) verify at `n = 3, m = 0, b = a = 0, z = 1`
     that `-n^2 (a^2 - 1)` fails both the pointwise telescoping identity and the integrated ODE.
   - Repaired statements: `Papers.arxiv_0907_4056.trinomialZ_creative_telescoping`,
     `Papers.arxiv_0907_4056.trinomial_creative_telescoping`
     ([`CreativeTelescoping.lean`](Papers/arxiv_0907_4056/CreativeTelescoping.lean)), and
     `Papers.arxiv_0907_4056.trinomialIntegral_ode`
     ([`AnnihilatingODE.lean`](Papers/arxiv_0907_4056/AnnihilatingODE.lean)).

4. **Reciprocal prefactor in the `n = 2` specialization of the closing `Problem` (`main.tex:201–208`, `arXiv:0907.4056v1`)**:
   After writing `P_m^n(a) := closedForm(n, m, a) * (1/(2n) * ∑ ...)`, line 208 records
   `closedForm(2, m, a) = (π / 2) * (2(a + 1))^{-(m + 1/2)}`, which is the prefactor multiplying
   `P_m(a)` in Theorem 1 rather than its reciprocal `2 (2(a + 1))^{m + 1/2} / π` used in
   `(Polypart)` (`main.tex:129`).
   - Counterexamples: `Papers.arxiv_0907_4056.literal_closedForm_mul_tsum_zero_ne_eval_mollPoly`,
     `Papers.arxiv_0907_4056.not_exists_poly_eq_literal_closedForm_mul_tsum`, and
     `Papers.arxiv_0907_4056.not_exists_poly_eq_literal_closedForm_mul_tsum_forall`
     ([`MollPolynomial.lean`](Papers/arxiv_0907_4056/MollPolynomial.lean)) show at `n = 2` that the literal product neither
     equals `P_0(0) = 1` at `m = 0, a = 0` nor agrees on `|a| < 1` with any polynomial in
     `Polynomial ℝ` for any `m : ℕ`.
   - Repaired statement:
     `Papers.arxiv_0907_4056.inv_closedForm_two_mul_trinomial_tsum_eq_eval_mollPoly`
     ([`MollPolynomial.lean`](Papers/arxiv_0907_4056/MollPolynomial.lean)) proves that multiplying the `n = 2` series by
     `((π / 2) * (1 / (2 * (a + 1)) ^ (m + 1 / 2)))⁻¹` on `|a| < 1` recovers `(mollPoly m).eval a`
     for every `m : ℕ`.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_0907_4056'
```
