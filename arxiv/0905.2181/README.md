# Non-Bayesian Particle Filters (`arXiv:0905.2181v1`)

Lean 4 formalization of the mathematical models, sampling algorithms, posterior/bridge identities, and statistical estimators in Alexandre J. Chorin and Xuemin Tu, *"Non-Bayesian particle filters"* (`arXiv:0905.2181v1`, 2009-05-13 staged source `CT09regular.tex`).

All declarations in `namespace Papers.arxiv_0905_2181` are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.

## Formalization Notes

The notes below record typographical and algebraic discrepancies observed while formalizing the compiled LaTeX source (`CT09regular.tex`, text before `\end{document}`) of Alexandre J. Chorin and Xuemin Tu, *"Non-Bayesian particle filters"* (`arXiv:0905.2181v1`, 2009-05-13 staged source). Counterexamples for each item on canonical carriers and benchmark parameters are formalized in `Papers/arxiv-0905.2181/Errata.lean` under standard Lean axioms.

---

### 1. Transposed variance weights in fused Gaussian mean and omitted `1/2` factor in backward phase

* **Source location**: `CT09regular.tex` (`arXiv:0905.2181v1`), Section 4 (line 352) and Section 5 (lines 501–502).
* **Printed text**:
  $$\bar{a} = \frac{a_1 v_1 + a_2 v_2}{v_1 + v_2}, \qquad \bar{a}_x = \frac{a_1 v_1 + a_2 v_2}{v_1 + v_2}, \qquad \phi_x = \frac{(a_1 - a_2)^2}{v_1 + v_2}.$$
* **Note**: Completing the square on $\frac{(x - a_1)^2}{2 v_1} + \frac{(x - a_2)^2}{2 v_2}$ gives the precision-weighted mean $\frac{a_1 v_2 + a_2 v_1}{v_1 + v_2}$ (the two expressions agree in Section 2 where $V_1 = V_2 = \sigma/2$) and the mismatch phase $\frac{(a_1 - a_2)^2}{2(v_1 + v_2)}$ (matching Section 2 line 162 and Section 4 line 353, whereas Section 5 line 502 omits the factor $1/2$). Line 503 also writes $a_1 = 2 a^1, a_2 = X^{\text{tot}}$ as shorthand for $2 a_x^1$ and $dX^{\text{tot}}$.
* **Formalization & verified counterexamples**:
  * Amended definitions: `gaussianFusionMean`, `gaussianFusionPhase`, `backwardStageTwoMean`, and `backwardStageTwoPhase`.
  * Counterexamples in `Papers/arxiv-0905.2181/Errata.lean`: `errata_gaussian_fusion_mean_swapped_weights` (on the ship azimuth benchmark `shipBenchmarkX₀`, `shipBenchmarkY₀`, `shipBenchmarkSigma`, `shipBenchmarkS`, where $v_1 \ne v_2$) and `errata_backward_phase_missing_half` (for arbitrary $v_1, v_2 > 0$ and $a_1 \ne a_2$).

---

### 2. Coordinate transposition in $\eta_+$ and uncoupled bivariate forward factorization

* **Source location**: `CT09regular.tex` (`arXiv:0905.2181v1`), Section 4 (lines 302–307, 359, 367–368) and Section 5 (lines 487–493).
* **Printed text**:
  $$\eta_+^{j+1} = \frac{-f_y \, dY^{j+1} + f_x \, dX^{j+1}}{\sqrt{f_x^2 + f_y^2}},$$
  together with the diagonal bivariate Gaussian factorization in Eq. (8) (lines 302–307),
  $$\exp\!\left(-\frac{(dX^{n+1} - dX^n)^2}{2\sigma} - \frac{(dY^{n+1} - dY^n)^2}{2\sigma} - \frac{(f^{n+1} - b^{n+1})^2}{2s}\right)\exp(\phi) = \exp\!\left(-\frac{(dX^{n+1} - a_x)^2}{2 v_x} - \frac{(dY^{n+1} - a_y)^2}{2 v_y}\right),$$
  and independent univariate draws $dX^{j+1} = a_x + \sqrt{v_x}\,\xi_x$, $dY^{j+1} = a_y + \sqrt{v_y}\,\xi_y$ (lines 367–368).
* **Note**:
  1. Since $\eta^{j+1} = (f_x \, dX^{j+1} + f_y \, dY^{j+1})/\sqrt{f_x^2 + f_y^2}$, the orthogonal coordinate is $(-f_y \, dX^{j+1} + f_x \, dY^{j+1})/\sqrt{f_x^2 + f_y^2}$; the printed formula swaps $dX^{j+1}$ and $dY^{j+1}$, which is orthogonal to $\eta^{j+1}$ only when $|f_x| = |f_y|$.
  2. As Section 4 notes at lines 381–382 (*"after the iteration the variables $X_i^{n+1}, Y_i^{n+1}$ are no longer independent"*), inverting the rotation $Q$ maps the diagonal covariance $\mathrm{diag}(\bar{v}, \sigma)$ in $(\eta, \eta_+)$ coordinates to the correlated $2 \times 2$ covariance matrix $Q^\top \mathrm{diag}(\bar{v}, \sigma) Q$ with off-diagonal entry $c_{xy} = f_x f_y (\bar{v} - \sigma)/(f_x^2 + f_y^2)$. Whenever $f_x \ne 0$, $f_y \ne 0$, and $\bar{v} \ne \sigma$, the linearized quadratic form contains a nonzero mixed cross-term $f_x f_y / s$ and cannot factor as a diagonal sum in unrotated $(dX, dY)$ coordinates, whereas independent univariate draws $(\xi_x, \xi_y)$ have zero covariance.
* **Formalization & verified counterexamples**:
  * Amended definitions & theorems: `constraintRotation`, `etaOrthoCoord`, `forwardStepUpdate`, `forwardCovMatrix`, `forwardStep_hasLaw_multivariateGaussian`, and `shipBenchmark_forwardStep_correlated`.
  * Counterexamples in `Papers/arxiv-0905.2181/Errata.lean`: `errata_printed_etaOrthoCoord_not_orthogonal`, `errata_forward_no_diagonal_quadratic_form`, `errata_independent_draws_zero_cov`, and `errata_independent_gaussian_draws_zero_cov`.

---

### 3. Backward-step $y$-exponent typo, midpoint scaling, and unrotated backward quadratic coupling

* **Source location**: `CT09regular.tex` (`arXiv:0905.2181v1`), Section 5 (lines 453–462, 487–505).
* **Printed text**:
  $$\exp\!\left(-\frac{(dX^{\mathrm{new}} - dX^{\mathrm{tot}})^2}{2\sigma} - \frac{(dY^{\mathrm{new}} - dX^{\mathrm{tot}})^2}{2\sigma}\right)\exp(\phi) = \exp\!\left(-\frac{(dX^{\mathrm{new}} - \bar{a}_x)^2}{2 v_x^{\mathrm{new}}} - \frac{(dY^{\mathrm{new}} - \bar{a}_y)^2}{2 v_y^{\mathrm{new}}}\right),$$
  and at line 504: $dX^{j+1} = a_x^{\mathrm{new}} / 2 + \sqrt{v_x^{\mathrm{new}}}\,\xi_x$.
* **Note**:
  1. Lines 458–459 write $dX^{\mathrm{tot}}$ in place of $dY^{\mathrm{tot}}$ inside the $y$-coordinate factor.
  2. Line 448 defines the replacement step for $dX^n$ as $dX^{\mathrm{new}} / 2$, where $dX^{\mathrm{new}} = a_x^{\mathrm{new}} + \sqrt{v_x^{\mathrm{new}}}\,\xi_x$; hence $dX^{\mathrm{new}} / 2 = a_x^{\mathrm{new}} / 2 + (\sqrt{v_x^{\mathrm{new}}} / 2)\,\xi_x$, whereas line 504 omits the factor of $1/2$ on $\sqrt{v_x^{\mathrm{new}}}\,\xi_x$.
  3. Analogously to Section 4, the full three-factor linearized backward quadratic exponent in lines 453–462 has mixed second difference $f_x f_y / (4 s) \ne 0$ whenever $f_x \ne 0$, $f_y \ne 0$, and $s \ne 0$, and the Stage 1 inverse-rotated Cartesian covariance for $(dX^n, dY^n)$ has nonzero off-diagonal covariance $f_x f_y (v_{1,\eta} - 4\sigma) / (4(f_x^2 + f_y^2))$ on the ship azimuth benchmark. Consequently, the two-stage algorithm in lines 487–505 performs exact rotated fusion in Stage 1 followed by decoupled Cartesian marginal fusion in Stage 2 rather than diagonalizing the joint unrotated quadratic form.
* **Formalization & verified counterexamples**:
  * Amended definitions & theorems: `backwardStageOne_exponent_eq`, `backwardStageTwo_plane_exponent_eq`, `backwardNewTotalStep`, `backwardMidpointReplacement` / `backwardMidpointReplacement_eq`, `backwardIterStep_hasLaw_marginals`, and `backwardStep_fixedPoint_decoupled_eq`.
  * Counterexamples in `Papers/arxiv-0905.2181/Errata.lean`: `errata_backward_exponent_y_var_mismatch`, `errata_backward_midpoint_scaling`, `errata_backward_no_diagonal_quadratic_form`, and `errata_backward_stageOne_correlated`.

---

### 4. Dyadic sub-sum indexing and Section 3 initial-condition typography

* **Source location**: `CT09regular.tex` (`arXiv:0905.2181v1`), Section 2 (lines 148–149, 155) and Section 3 (line 248).
* **Printed text**:
  $$x^{N/2} = \sum_{1}^{N/2} (x^n - x^{n-1}) = N(A_1, V_1), \quad A_1 = \sum_{1}^{N/2} a_n, \qquad A_2 = X - \sum_{N/2+1}^{N-1} a_n,$$
  and in Section 3 (line 248): *"for $n \ge 0$, and with $x^0 = y^0$ given"* (followed at line 262 by $x_0 = 0.01, y_0 = 20$).
* **Note**: Since the $N$ path increments in Eq. (4) (line 177) use $a_0, a_1, \dots, a_{N-1}$, the first half consists of the $N/2$ indices $0, \dots, N/2 - 1$ ($A_1 = \sum_{n=0}^{N/2-1} a_n$) and the second half consists of $N/2, \dots, N - 1$ ($A_2 = X - \sum_{n=N/2}^{N-1} a_n$); the printed sums omit $a_0$ and include $a_{N/2}$ in $A_1$. In Section 3, "$x^0 = y^0$ given" is a typographical slip for "$x^0, y^0$ given", as $x_0 = 0.01 \ne 20 = y_0$.
* **Formalization & verified counterexamples**:
  * Amended definitions & theorems: `dyadicLeftHalf`, `dyadicRightHalf`, `chainlessPath`, `shipTrajectory`, `shipBenchmarkX₀`, and `shipBenchmarkY₀`.
  * Counterexamples in `Papers/arxiv-0905.2181/Errata.lean`: `errata_dyadic_sum_index_mismatch` (on $N = 4$) and `errata_ship_azimuth_initial_condition`.

---

### 5. Nonlinear path iteration convergence criterion $K T M < 1$ and state-dependent variance scaling

* **Source location**: `CT09regular.tex` (`arXiv:0905.2181v1`), Section 2 (lines 191–227).
* **Printed text**:
  *"One can readily see that the iteration converges if $KTM<1$, where $K$ is the Lipshitz constant of $f$, $T$ is the length of the interval on which one works (here $T=1$), and $M$ is the maximum norm of the vectors ${\bf x}^{j+1}-{\bf x}^j$."*
* **Note**:
  1. Multiplying $K T$ by the uniform step bound $M = \sup_{j \ge 0} \|\mathbf{x}^{j+1} - \mathbf{x}^j\|_\infty$ does not ensure convergence when $K T > 1$: even in the positive implicit-factor regime $1 - \delta f'(z) > 0$ with constant step norm $\|\mathbf{x}^{j+1} - \mathbf{x}^j\|_\infty = M > 0$ across all iterates $j \in \mathbb{N}$ satisfying $K T M < 1$, the iteration can oscillate in a non-convergent period-$2$ cycle around the fixed point.
  2. When $f' \ne 0$ varies with $x$ in the balanced implicit discretization $\sigma_n(x) = \sigma \delta / (1 - \delta f'(x))^2$, the dyadic midpoint update multiplies the standard normal draw $\xi_r$ by $\sqrt{\bar{v}(\mathbf{x})}$, so the Lipschitz modulus of the iteration operator depends linearly on $\|\xi\|_\infty$; no finite global Lipschitz or contraction constant holds uniformly over unbounded $\xi \in \mathbb{R}^{2^k - 1}$.
* **Formalization & verified counterexamples**:
  * Amended theorems in `Papers/arxiv-0905.2181/NonlinearPathIteration.lean`: `contractingWith_nonlinearPathIterate` and `existsUnique_fixedPoint_eulerDrift` (contraction under $K < 1$ on $[0, 1]$ for constant variance), together with `chainlessPath_sub_le`, `contractingWith_nonlinearPathIterate_var`, `existsUnique_fixedPoint_balancedImplicit_var`, and `existsUnique_fixedPoint_sinDrift_balancedImplicit` (contraction on bounded innovation draws $|\xi_r| \le R$ for state-dependent balanced implicit variance).
  * Counterexamples in `Papers/arxiv-0905.2181/Errata.lean`: `errata_ktm_lt_one_counterexample` (linear balanced implicit drift $f(z, t) = \frac{4}{3}z$ with $1 - \delta f'(z) = 1/3 > 0$, uniform step norm $\|T^{[n+1]}(x^{(0)}) - T^{[n]}(x^{(0)})\|_\infty = M = 1/4$ for all $n \in \mathbb{N}$, and $K T M = 1/3 < 1$ whose iterates oscillate period-$2$ without converging) and `errata_variable_variance_no_unbounded_xi_contraction` (nonlinear `sinDrift` with $K T = 1/4 < 1$ admitting no $\xi$-uniform Lipschitz or contraction bound across unbounded $\xi$).

---

### Additional Formalization Notes

* **Section 2 discrete step variance (`CT09regular.tex`, lines 134–141)**: The displayed density writes $Z^{-1}\exp(-\sum_0^N V^i)$ with upper limit $N$ and superscript $V^i$ while defining $V_i$ over the $N$ steps $n = 0, \dots, N - 1$; `chainlessPath` indexes steps over `Fin (2 ^ k)`.
* **Section 6 variance MLE standard deviation (`CT09regular.tex`, lines 521–523)**: For $160$ i.i.d. $\mathcal{N}(0, \sigma)$ variables (variance $\sigma$), the maximum-likelihood variance estimator $\hat{\sigma} = \frac{1}{160}\sum_{i=1}^{160} X_i^2$ has exact mean $\sigma$, exact variance $\sigma^2 / 80$, and exact standard deviation $\sqrt{1/80}\,\sigma \approx 0.111803\,\sigma$, rounded to two decimals as $0.11\,\sigma$ in the text (`integral_and_stdDev_sigmaMLE_160`).
* **Section 6 discriminant expectation (`CT09regular.tex`, lines 711–720)**: Under independent $\mathcal{N}(0, \sigma)$ second-difference innovations $dX^{j+1} - dX^j$ and $dY^{j+1} - dY^j$ ($2 \le j \le J$) with $\sigma > 0$ and $J \ge 2$, the discriminant $D$ has exact expectation $1$ (`integral_discriminant_of_iIndepFun_gaussianReal` and `integral_discriminant_forty`).

## Source & Attribution

- **Title**: *Non-Bayesian particle filters*
- **Author(s)**: Alexandre J. Chorin, Xuemin Tu
- **Copyright**: Copyright © 2009 Alexandre J. Chorin, Xuemin Tu (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0905.2181 (`arXiv:0905.2181v1`); arXiv math.NA (2009-05-13)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map (`Papers.arxiv_0905_2181`)

1. **`Papers/arxiv-0905.2181/StateSpaceAndGaussianFusion.lean`** (Sections 1, 2, 3, 4, 5):
   - Continuous-time filtered Brownian Itô SDE and discrete-time Gaussian observation model (`StateSpaceDiffusion`, `IsStateSpaceObservationRealization`, `obsDim_le_stateDim`, `obsNoiseCov_eq_diagonal`), observation residual law $\mathcal{N}(0, G G^\top)$ independent of the state, and single-step Boltzmann–Gibbs posterior disintegration `bayes_posterior_disintegration` (`stepPosteriorMeasure`).
   - Explicit filtered product-space probabilistic realization `exists_isStateSpaceObservationRealization_shipAzimuth` for the two-dimensional ship azimuth diffusion `shipAzimuthDiffusion`.
   - Exact one-dimensional conjugate Gaussian fusion calculus (`gaussianFusionVar`, `gaussianFusionMean`, `gaussianFusionPhase`, `gaussian_product_exponent_eq`, `exp_neg_gaussian_product`, `gaussianPDFReal_mul_eq`, `integral_exp_neg_gaussian_product`).

2. **`Papers/arxiv-0905.2181/ChainlessPathSampling.lean`** (Section 2):
   - Balanced implicit discretization of scalar diffusions (`balancedImplicitStep`, `balancedImplicitDrift`, `balancedImplicitVar`, `balancedImplicitAction`) using `deriv (fun z ↦ f z (n * δ)) xPrev`, together with explicit `HasDerivAt` specializations.
   - Depth-$k$ binary innovation tree `DyadicTree` (`dyadicTreeEquiv : DyadicTree k ≃ (Fin (2 ^ k - 1) → ℝ)`), recursive dyadic bridge sampler `chainlessPath`, exact variable-variance quadratic action telescoping `chainlessPath_action_eq`, exponential weight factorization `chainlessPath_exp_eq`, Jacobian telescoping `dyadicJacobianProduct_eq`, and normalized PDF identity `chainlessPath_pdf_eq`.

3. **`Papers/arxiv-0905.2181/NonlinearPathIteration.lean`** (Section 2):
   - Nonlinear fixed-point path iteration `nonlinearPathIterate` and coupled fixed-point action factorizations (`nonlinearPathIterate_fixedPoint_exp`, `nonlinearPathIterate_fixedPoint_balancedImplicit_exp`).
   - Variable-variance sup-norm perturbation bound `chainlessPath_sub_le`, Banach contraction `contractingWith_nonlinearPathIterate_var`, and unique fixed-point existence `existsUnique_fixedPoint_balancedImplicit_var` on bounded innovation draws $|\xi_r| \le R$, instantiated on the nonlinear four-step sine drift `existsUnique_fixedPoint_sinDrift_balancedImplicit`.
   - Constant-variance contraction `contractingWith_nonlinearPathIterate`, Euler-drift convergence `existsUnique_fixedPoint_eulerDrift` under $K < 1$, and constant-variance benchmark `existsUnique_fixedPoint_sinDrift`.

4. **`Papers/arxiv-0905.2181/ShipAzimuthProblem.lean`** (Sections 3–4):
   - Ship azimuth benchmark constants (`shipBenchmarkX₀`, `shipBenchmarkY₀`, `shipBenchmarkDX₁`, `shipBenchmarkDY₁`, `shipBenchmarkSigma`, `shipBenchmarkS`), planar azimuth map `azimuth` $\arctan(p_1 / p_0)$ with Fréchet derivative `hasFDerivAt_azimuth` and gradient norm identity `norm_sq_azimuthGrad`, recursive Markov trajectory `shipTrajectory`, noisy observation `shipObservation`, and joint product-space realization `exists_shipTrajectory_realization` / `exists_shipTrajectory_realization_benchmark`.

5. **`Papers/arxiv-0905.2181/ShipAzimuthAndForwardStep.lean`** (Section 4):
   - Proper planar constraint rotation `constraintRotation` / `constraintRotationEquiv`, rotated coordinates $(\eta, \eta_+)$ with zero covariance under independent equal-variance increments, linearized Gaussian fusion along $\eta$, exact linearized quadratic diagonalization `forwardStep_linearized_exponent_eq`, reference-Gaussian density identity `forwardStep_reference_density_eq`, nonlinear fixed-point posterior identities `forwardStep_fixedPoint_nonlinear_eq` / `forwardStep_fixedPoint_azimuth_eq`, correlated bivariate Gaussian law `forwardStep_hasLaw_multivariateGaussian`, and non-degenerate benchmark witnesses `shipBenchmark_forwardStep_correlated` and `exists_forwardStep_fixedPoint_azimuth_benchmark`.

6. **`Papers/arxiv-0905.2181/ResamplingAndBackwardStep.lean`** (Sections 4–5):
   - Normalization-factor weights `phaseWeights`, `phasePartition`, `normalizedPhaseWeights`, Kong effective sample size bounds $1 \le \mathrm{ESS} \le M$, inverse-CDF resampling map `resampleIndex` / `resampleParticles` with exact categorical pushforward law under `uniformMeasure 0 1`, unbiased resampling expectations, multi-step cumulative phase factorization, and adaptive cumulative-weight ratio trigger `phaseWeightRatio_exceeds_iff` (`maxMinPhaseWeightRatio`).
   - Two-step Markov bridge exponent decomposition `twoStepMarkov_exponent_eq`, Stage 1 rotated constraint Gaussian fusion `backwardStageOneParams` / `backwardStageOne_exponent_eq`, Stage 2 Cartesian marginal endpoint fusion `backwardStageTwoParams` / `backwardStageTwo_plane_exponent_eq`, midpoint replacement `backwardMidpointReplacement`, iteration decomposition `backwardIterStep_stage_decomp`, marginal Gaussian laws `backwardIterStep_hasLaw_marginals`, decoupled fixed-point identity `backwardStep_fixedPoint_decoupled_eq`, and benchmark fixed-point witnesses `exists_backwardStep_fixedPoint_shipAzimuth_zero` / `exists_backwardStep_fixedPoint_shipAzimuth_nonzero`.

7. **`Papers/arxiv-0905.2181/DiscriminantAndVarianceEstimation.lean`** (Section 6):
   - Orthogonal-freeze trajectory ensemble `orthogonalFreezeIncrement` / `orthogonalFreezeTrajectory` preserving linearized observation constraints along $u_n = \|g_n\|^{-1} g_n$.
   - Variance-ratio discriminant $D$ (`discriminant`, `discriminantVec`), telescoping numerator formula, deterministic bounds $0 \le D \le J - 1$, scale invariance, exact expectation $\mathbb{E}[D] = 1$ under i.i.d. $\mathcal{N}(0, \sigma)$ second-difference innovations for all $J \ge 2$ (`integral_discriminant_forty` at $J = 40$), and multi-run empirical mean $\bar{D}_L$ unbiasedness and $O(1/L)$ variance bound.
   - Maximum-likelihood variance estimator `sigmaMLE`, global Gaussian likelihood optimality `prod_gaussianPDFReal_le_sigmaMLE` (and strict uniqueness `prod_gaussianPDFReal_lt_sigmaMLE`), exact mean $\mathbb{E}[\hat{\sigma}] = \sigma$, exact variance $2\sigma^2 / n$, and $n = 160$ standard deviation $\sqrt{1/80}\,\sigma \in (0.11\,\sigma, 0.112\,\sigma)$.

8. **`Papers/arxiv-0905.2181/Errata.lean`** (Formalization notes verification):
   - Formal definitions of the printed expressions and verified Lean counterexamples for the five typographical and algebraic items documented in `## Formalization Notes`.

## Scope Notes

- In Section 2, Banach fixed-point convergence is proved globally across all innovations $\xi$ for constant-variance $K$-Lipschitz drift with $K < 1$ (`existsUnique_fixedPoint_eulerDrift`), and on bounded innovation draws $|\xi_r| \le R$ when balanced implicit variance depends on state (`existsUnique_fixedPoint_balancedImplicit_var`); see `## Formalization Notes` Item 5 for counterexamples showing why $K T M < 1$ and unbounded-$\xi$ global contraction fail.
- In Sections 4–5, the paper observes empirically that the short-step nonlinear iterations for $\arctan(y/x)$ converge in a few steps without stating an analytical contraction theorem; accordingly, `forwardStep_fixedPoint_nonlinear_eq`, `forwardStep_fixedPoint_azimuth_eq`, `backwardStep_fixedPoint_nonlinear_residual`, and `backwardStep_fixedPoint_decoupled_eq` prove the exact posterior and decoupled bridge identities conditionally on a fixed point of the iteration, paired with explicit non-degenerate benchmark fixed-point witnesses.
- Numerical Monte Carlo simulation tables in Section 6 (Tables I, IIa, IIb, III), the empirical one-standard-deviation trajectory acceptance procedure used to generate Table I, and Figure 1 (`pathn.eps`, an unbundled sample-trajectory sensitivity plot) report numerical experiment outputs rather than mathematical theorems; the underlying orthogonal-freeze trajectory construction, variance MLE moments, and discriminant $D$ unbiasedness and variance bounds from Section 6 are formalized in `DiscriminantAndVarianceEstimation.lean`.

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_0905_2181'
lake exe axioms --module 'Papers.arxiv_0905_2181'
```
