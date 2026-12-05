# Formalization of Gut and Stadtmüller (2009), *Cesàro summation for random fields*

Complete Lean 4 formalization of Allan Gut and Ulrich Stadtmüller, *Cesàro summation for random fields* (`arXiv:0904.0538v1`, April 3, 2009), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_0904_0538`.

## Scope and Results Formalized

Every definition, intermediate lemma, proposition, theorem, corollary, remark witness, and appendix equivalence in `main.tex` (`arXiv:0904.0538v1`) is formalized and verified with zero `sorry` placeholders and zero custom axioms:

- **Cesàro Weights and Means (`CesaroWeights.lean`, `CesaroMeans.lean`)**:
  - Cesàro binomial coefficients $A_n^\alpha$ (`cesaroCoeff`, via `DiscreteFractional.cesaroKernel`, Eq. `(1.1)`), asymptotic growth $A_n^\alpha \sim n^\alpha / \Gamma(\alpha + 1)$ (Eq. `(2.2)`), two-sided polynomial bounds for $\alpha > -1$, 1D and 2D Cesàro inversion identities, and truncated positive logarithm `cesaroLogPlus`.
  - One- and two-dimensional Cesàro means (`cesaroMean1D`, `cesaroMean2D`), `(C, α)` and `(C, α, β)` summability (`IsCesaroSummable1D`, `IsCesaroSummable2D`, Definition 1.1 and Eq. `(1.3)`), backward polynomial reindexing (Eq. `(2.1)`), and deterministic Toeplitz weighted-average limits (Eqs. `(2.4)`–`(2.5)`).
- **Symmetrization, Box Maximal Inequalities, and Multi-Index SLLN (`Symmetrization.lean`, `BoxMaximal.lean`, `DivisorBox.lean`, `MultiIndexMoments.lean`, `MultiIndexSLLN.lean`)**:
  - Product-space independent-copy symmetrization (`symmDiff`), Fubini moment transfer, almost-sure desymmetrization, and conditional Borel–Cantelli divergence.
  - Two-dimensional Lévy maximal inequality (`measureReal_maxBoxPartialSum_gt_le_four_mul`), $d$-dimensional Cairoli–Doob $L^2$ box maximal inequality (`integral_maxBoxPartialSum_sq_le`), and the degenerate convergence criterion.
  - Divisor-counting asymptotics, dyadic box tail bounds, and **Theorem 1.3**: the $d$-dimensional Kolmogorov–Marcinkiewicz–Zygmund strong law (`multiIndex_slln_ae_iff`, `multiIndex_slln_ae_const_mean_iff`) for $0 < r < 2$, together with the `(C, 1, 1)` equivalence at $d = 2, r = 1$ (`cesaroMean2D_one_one_tendsto_ae_iff`).
- **One-Parameter Cesàro Strong Law and Complete Convergence (`OneDimMoments.lean`, `OneDimComplete.lean`, `OneDimStrongLaw.lean`)**:
  - **Theorem 1.1**: almost-sure `(C, α)`-summability for i.i.d. random variables when $0 < \alpha \le 1$ (`cesaroMean1D_tendsto_ae_iff`, `ae_exists_cesaroMean1D_iff`, `exists_cesaroMean1D_tendsto_ae_iff`).
  - **Theorem 1.2** (Gut 1993, Theorem 2.1): complete convergence for `(C, α)` means when $0 < \alpha \le 1$ (`cesaroMean1D_complete_convergence_iff`, `ae_isCesaroSummable1D_of_complete_convergence`).
- **Two-Parameter Weak Law of Large Numbers (`WeakLawTrunc.lean`, `WeakLaw.lean`)**:
  - **Theorem 3.1** (Eqs. `(3.1)`–`(3.4)`, with proof truncation in Eq. `(3.5)`): Feller-type convergence in probability of `cesaroMean2D` centered at the weight-adjusted truncated mean `cesaroTruncMean2D` (`cesaroMean2D_sub_truncMean_tendsto_prob_zero`, `cesaroMean2D_tendsto_prob_zero_of_truncMean`).
  - **Corollary 3.1**: weak law for integrable i.i.d. fields (`cesaroMean2D_tendsto_prob_zero_of_integral_eq_zero`, `cesaroMean2D_tendsto_prob_of_integrable`).
  - **Corollary 3.2**: weak law for symmetric i.i.d. fields (`cesaroMean2D_tendsto_prob_zero_of_symm`).
- **Appendix Integral and Lattice Equivalences (`AppendixKernel.lean`, `AppendixIntegrals.lean`, `AppendixLattice.lean`, `AppendixMoments.lean`)**:
  - Asymptotic integral evaluations `(A.1)`–`(A.6)`, lattice-sum equivalence `(2.3)`, five-regime moment predicate `HasCompleteMoment2D`, and 2D Rosenthal series convergence bounds.
- **Two-Parameter Complete Convergence and Strong Law (`CompleteConvergence.lean`, `StrongLawMoments.lean`, `StrongLaw.lean`)**:
  - **Theorem 4.1**: full five-regime characterization of complete convergence for `(C, α, β)` means when $0 < \alpha \le \beta \le 1$ (`cesaroMean2D_complete_convergence_iff`, `ae_isCesaroSummable2D_of_complete_convergence`).
  - **Theorem 5.1**: full two-regime characterization (`HasStrongLawMoment2D`, tail-series equivalence `summable_tail_rpow_2D_iff_hasStrongLawMoment2D`, and `cesaroMean2D_tendsto_ae_iff`, `ae_exists_cesaroMean2D_iff`) of almost-sure `(C, α, β)`-summability when $0 < \alpha \le \beta \le 1$.
- **Remark 3.1 and Statement-Discrepancy Witnesses (`ErrataCounterexamples.lean`)**:
  - Infinite-mean symmetric Feller witness (`exists_infinite_mean_feller_weakLaw2D_witness`, Remark 3.1) and concrete counterexamples for every typographical/normalization discrepancy recorded in `## Formalization Notes`.

## Module Map

- `Papers/arxiv-0904.0538.lean`: root umbrella re-exporting all 20 modules.
- `Papers/arxiv-0904.0538/CesaroWeights.lean`: Cesàro coefficients, asymptotics, bounds, inversion identities, and `cesaroLogPlus`.
- `Papers/arxiv-0904.0538/CesaroMeans.lean`: 1D/2D Cesàro means, summability predicates, backward reindexing, and Toeplitz limits.
- `Papers/arxiv-0904.0538/Symmetrization.lean`: independent-copy symmetrization and desymmetrization lemmas.
- `Papers/arxiv-0904.0538/BoxMaximal.lean`: 2D Lévy maximal inequality, $d$-dimensional Cairoli–Doob $L^2$ box maximal inequality, and degenerate convergence.
- `Papers/arxiv-0904.0538/DivisorBox.lean`: divisor-counting asymptotics and multi-index dyadic box sums.
- `Papers/arxiv-0904.0538/WeakLawTrunc.lean`: weight-adjusted truncated means and $L^2$ bounds for Section 3.
- `Papers/arxiv-0904.0538/WeakLaw.lean`: Theorem 3.1, Corollary 3.1, and Corollary 3.2.
- `Papers/arxiv-0904.0538/MultiIndexMoments.lean`: multi-index moment conditions and dyadic tail series.
- `Papers/arxiv-0904.0538/MultiIndexSLLN.lean`: Theorem 1.3 ($d$-dimensional KMZ SLLN) and `(C, 1, 1)` equivalence.
- `Papers/arxiv-0904.0538/OneDimMoments.lean`: `HasCompleteMoment1D` and 1D series bounds.
- `Papers/arxiv-0904.0538/OneDimComplete.lean`: Theorem 1.2 (1D Cesàro complete convergence).
- `Papers/arxiv-0904.0538/OneDimStrongLaw.lean`: Theorem 1.1 (1D Cesàro strong law).
- `Papers/arxiv-0904.0538/AppendixKernel.lean`: appendix integral kernels and change-of-variables helpers.
- `Papers/arxiv-0904.0538/AppendixIntegrals.lean`: appendix asymptotic integral equivalences `(A.1)`–`(A.6)`.
- `Papers/arxiv-0904.0538/AppendixLattice.lean`: lattice-sum comparisons and `(2.3)` equivalence.
- `Papers/arxiv-0904.0538/AppendixMoments.lean`: `HasCompleteMoment2D` and 2D Rosenthal series bounds.
- `Papers/arxiv-0904.0538/CompleteConvergence.lean`: Theorem 4.1 (2D Cesàro complete convergence).
- `Papers/arxiv-0904.0538/StrongLawMoments.lean`: `HasStrongLawMoment2D`, tail-series equivalence, and antitone truncation array.
- `Papers/arxiv-0904.0538/StrongLaw.lean`: Theorem 5.1 (2D Cesàro strong law).
- `Papers/arxiv-0904.0538/ErrataCounterexamples.lean`: Remark 3.1 witness and counterexamples for `## Formalization Notes`.

## Formalization Notes

This section records mathematical statement discrepancies identified in `main.tex` (`arXiv:0904.0538v1`, Allan Gut and Ulrich Stadtmüller, *Cesàro summation for random fields*), together with the amended formulations formalized in `Papers/arxiv-0904.0538/` and compiling counterexamples in `Papers/arxiv-0904.0538/ErrataCounterexamples.lean`.

1. **Typographical weight index and summation range in Definition 1.1 (Eq. `(1.3)`, `main.tex` line 336)**:
   - **Compiled text**: Writes the $(C, \alpha, \beta)$ Cesàro mean of $\{x_{k,l}\}$ as $(A_m^\alpha A_n^\beta)^{-1} \sum_{m,n} \sum_{k,l=0}^{m,n} A_{n-k}^{\alpha-1} A_{n-l}^{\beta-1} x_{k,l}$ (via `\sumsumnull` and `\ankame`), including an extraneous outer $\sum_{m,n}$ and using $A_{n-k}^{\alpha-1}$ instead of $A_{m-k}^{\alpha-1}$.
   - **Formalization**: Uses $(A_m^\alpha A_n^\beta)^{-1} \sum_{k=0}^m \sum_{l=0}^n A_{m-k}^{\alpha-1} A_{n-l}^{\beta-1} x_{k,l}$ in `cesaroMean2D` and `IsCesaroSummable2D` (`Papers/arxiv-0904.0538/CesaroMeans.lean`), matching Eq. `(1.4)` (`main.tex` line 364), the backward reindexing identity in Eq. `(2.1)` (`main.tex` line 397), and all subsequent proofs.
   - **Counterexample**: `exists_const_array_ankame_weight_not_tendsto` (`ErrataCounterexamples.lean`) shows that for the constant unit array $x_{k,l} = 1$ at $\alpha = 1/2, \beta = 1$, replacing $A_{m-k}^{\alpha-1}$ with $A_{n-k}^{\alpha-1}$ fails to preserve the limit $1$ even along $m \le n$.

2. **Missing Cesàro normalization factor multiplying $\mu$ in Theorems 1.2 (`main.tex` line 316) and 4.1 (`main.tex` line 566)**:
   - **Compiled text**: Writes $P(|\sum_{k=0}^n A_{n-k}^{\alpha-1} X_k - \mu| > A_n^\alpha \varepsilon)$ in Theorem 1.2 (line 316) and $P(|\sum_{k=0}^m \sum_{l=0}^n A_{m-k}^{\alpha-1} A_{n-l}^{\beta-1} X_{k,l} - \mu| > A_m^\alpha A_n^\beta \varepsilon)$ in Theorem 4.1 (line 566), omitting the factor $A_n^\alpha$ (respectively $A_m^\alpha A_n^\beta$) multiplying $\mu$.
   - **Formalization**: Formalizes the normalized deviation $|cesaroMean1D\,\alpha\,X\,n - \mu| > \varepsilon$ (`cesaroMean1D_complete_convergence_iff` in `OneDimComplete.lean`) and $|cesaroMean2D\,\alpha\,\beta\,X\,m\,n - \mu| > \varepsilon$ (`cesaroMean2D_complete_convergence_iff` in `CompleteConvergence.lean`).
   - **Counterexamples**: `exists_iid_bounded_unnormalized_complete_series_not_summable_1D` and `exists_iid_bounded_unnormalized_complete_series_not_summable_2D` (`ErrataCounterexamples.lean`) show that for a bounded non-degenerate i.i.d. sequence/field with mean $\mu = 2$, subtracting $\mu$ without scaling by $A_n^\alpha$ (respectively $A_m^\alpha A_n^\beta$) yields a divergent tail-probability series for all $0 < \alpha \le 1$ (respectively $0 < \alpha, \beta \le 1$).

3. **Index-set sign and logarithmic exponent parenthesization in Theorem 1.3 (`main.tex` lines 344, 346, and 350)**:
   - **Compiled text**: Lines 344 and 346 print $\{X_{\mathbf{k}},\, \mathbf{k} \in \mathbb{Z}^d\}$ and $S_{\mathbf{n}} = \sum_{\mathbf{k} \le \mathbf{n}} X_{\mathbf{k}}$, $\mathbf{n} \in \mathbb{Z}^d$, omitting the subscript $+$ for the positive orthant $\mathbb{Z}_+^d$ (cf. `main.tex` line 329 and Smythe 1973; on $\mathbb{Z}^d$ with negative coordinates, $\{\mathbf{k} \in \mathbb{Z}^d : \mathbf{k} \le \mathbf{n}\}$ is infinite, so the partial sum is an infinite series rather than a finite rectangular box sum). Furthermore, lines 346 and 350 write $\mathbb{E}[|X|^r \log^+(|X|^{d-1})] < \infty$ (with the exponent $d - 1$ inside $\log^+$), whereas the classical multi-index Kolmogorov–Marcinkiewicz–Zygmund strong law (Smythe 1973; Gut 1978, 1983) requires $\mathbb{E}[|X|^r (\log^+ |X|)^{d-1}] < \infty$; for $d \ge 3$, $\log^+(|X|^{d-1}) = (d - 1) \log^+ |X|$ grows only linearly in $\log^+ |X|$.
   - **Formalization**: Formalizes the positive-orthant rectangular box sums on `Fin d → ℕ+` (`boxPartialSum`) and the outer-power moment condition $\mathbb{E}[|X|^r (\log^+ |X|)^{d-1}] < \infty$ in `multiIndex_slln_ae_iff` (`Papers/arxiv-0904.0538/MultiIndexSLLN.lean`).
   - **Counterexample**: `exists_iid_dim3_logPlus_pow_inside_not_slln` (`ErrataCounterexamples.lean`) constructs a symmetric i.i.d. random field on $\mathbb{Z}_+^3$ ($d = 3, r = 1$) satisfying $\mathbb{E}[|X_0| \log^+(|X_0|^2)] < \infty$ and $\mathbb{E}[X_0] = 0$ while $\mathbb{E}[|X_0| (\log^+ |X_0|)^2] = \infty$, so the rectangular strong law fails almost surely.

4. **Unweighted vs. weight-adjusted truncation threshold in Theorem 3.1 (`main.tex` line 437 vs. Eq. `(3.5)`, `main.tex` lines 482–483)**:
   - **Compiled text**: Theorem 3.1 (line 437) states the centering term as $(A_m^\alpha A_n^\beta)^{-1} \sum_{k=0}^m \sum_{l=0}^n A_{m-k}^{\alpha-1} A_{n-l}^{\beta-1} \mathbb{E}[X_{k,l} \mathbf{1}\{|X_{k,l}| \le A_m^\alpha A_n^\beta\}]$, whereas the proof (Eq. `(3.5)`, lines 482–483) truncates on the weight-adjusted event $k^{\alpha-1} l^{\beta-1} |X_{k,l}| \le m^\alpha n^\beta$ (corresponding under Eqs. `(2.1)` and `(2.3)` to $A_{m-k}^{\alpha-1} A_{n-l}^{\beta-1} |X_{k,l}| \le A_m^\alpha A_n^\beta$).
   - **Formalization**: Formalizes Theorem 3.1 with the weight-adjusted truncated mean `cesaroTruncMean2D` (`cesaroMean2D_sub_truncMean_tendsto_prob_zero` in `Papers/arxiv-0904.0538/WeakLaw.lean`), matching Eq. `(3.5)` and Remark 3.1.
   - **Counterexample**: `exists_iid_feller_unweighted_truncMean_not_tendsto_prob_zero` (`ErrataCounterexamples.lean`) constructs a non-degenerate i.i.d. random field satisfying the Feller tail condition $n P(|X_0| > n) \to 0$ for which the unweighted-centered difference `cesaroMean2D (1 / 2) (1 / 2) X m n - unweightedTruncMean2D (1 / 2) (1 / 2) P X₀ m n` fails to converge to $0$ in probability (while the weight-adjusted difference `cesaroMean2D (1 / 2) (1 / 2) X m n - cesaroTruncMean2D (1 / 2) (1 / 2) P X₀ m n` converges to $0$ in probability).

5. **Intermediate integral typos in Appendix Eq. `(A.4)` (`main.tex` lines 802, 815, 818, 821, 828)**:
   - **Compiled text**: In the evaluation of Eq. `(A.4)` under the substitution $x = z w, y = z$, `main.tex` contains four typographical slips:
     - Line 802 prints the outer weight on the left-hand side as $x^{\beta/(1-\beta)}$ instead of $w^{\beta/(1-\beta)}$.
     - Line 815 ($\alpha = \beta = 1/2$) prints the differential as $dx\,dy$ instead of $dy\,dx$ for the inner integral over $y \in [1, x]$.
     - Lines 818 ($\alpha < \beta = 1/2$) and 821 ($\alpha < 1/2 < \beta \le 1$) print the integrand factor $x y^{1/\alpha - 2}$ instead of $x y^{1/\alpha - 3}$, omitting the Jacobian factor $1/y$ from $dz\,dw = y^{-1}\,dy\,dx$ (while the simplified right-hand sides on lines 819 and 822 retain the correct exponent $x^{1/\alpha - 1}$).
     - Line 828 ($1/2 < \alpha \le \beta \le 1$) prints $\frac{1}{2} \int_1^\infty x \log x\, P(|X| > x)\,dx$ as the evaluation of $\int_1^\infty \int_1^x x y^{-1} P(|X| > x)\,dy\,dx$, whereas $\int_1^x x y^{-1}\,dy = x \log x$ without the $\frac{1}{2}$ factor (both expressions remain equivalent up to constant factor for convergence of the integral).
   - **Formalization**: Proves the exact change-of-variables identity (`integral_Icc_div_eq_integral_Icc_Icc`) and all seven exact inner `y`-integral identities (`integral_dreic_*`) in `Papers/arxiv-0904.0538/AppendixIntegrals.lean`.
   - **Witnesses**: `appendix_dreic_discrepancy_gt_half` and `appendix_dreic_discrepancy_lt_half` (`ErrataCounterexamples.lean`) verify the exact interval evaluations $\int_1^e e y^{-1}\,dy = e \ne \frac{1}{2} e \log e$ and $\int_1^2 2 y^{1/(1/4)-2}\,dy = \frac{14}{3} \ne 3 = \int_1^2 2 y^{1/(1/4)-3}\,dy$.

## Source & Attribution

- **Title**: *Cesàro summation for random fields*
- **Author(s)**: Allan Gut and Ulrich Stadtmüller
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/0904.0538v1 (`arXiv:0904.0538v1`, April 3, 2009); arXiv math.PR (2009)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion documentation are an AI-generated mathematical formalization adapted from the `arXiv:0904.0538v1` preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
