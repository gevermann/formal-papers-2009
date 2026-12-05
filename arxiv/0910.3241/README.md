# Formalization of arXiv:0910.3241 — *Interpolation and Iteration for Nonlinear Filters*

- **Paper**: Alexandre J. Chorin and Xuemin Tu, *Interpolation and Iteration for Nonlinear Filters* ([arXiv:0910.3241](https://arxiv.org/abs/0910.3241), `arXiv:0910.3241v1`)
- **Umbrella module**: `Papers/arxiv-0910.3241.lean` (`Papers.arxiv_0910_3241`)
- **Dependencies**: `Mathlib`, `TauCeti`, and reusable filtering, SDE, and Cholesky modules in `PaperLib`
- **Axioms**: Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`
- **Build**: `lake build`
- **Scope**: Formalizes the mathematical formulations, derivations, exact identities, resampling diversity bounds, and benchmark comparisons across Sections 1–7 of `arXiv:0910.3241v1`. Empirical particle-filter simulations on NASA SeaWiFS ocean-color data (190 points in Section 5, Figures 1–3, and the empirical SIR rows of Table 1) and the 1000-run Monte Carlo histogram (Section 6, Figure 4) depend on external experimental/simulation datasets not included in the source repository and are outside the formal scope; Section 7's informal optimality remark on weight variability is accompanied by the exact maximal effective sample size theorem `Papers.arxiv_0910_3241.effectiveSampleSize_snyderImplicit` ($\mathrm{ESS} = M$) for the Section 6 benchmark.

## Formalization Notes

The notes below record equation discrepancies, clarified regularity/normalization conventions, and
minor typographic slips encountered while formalizing Alexandre J. Chorin and Xuemin Tu,
*Interpolation and Iteration for Nonlinear Filters*
([arXiv:0910.3241](https://arxiv.org/abs/0910.3241), `arXiv:0910.3241v1`), together with
machine-checked Lean 4 counterexamples and repaired declarations. None of these affect the
underlying filtering algorithm or main mathematical conclusions of the paper.

---

### 1. Asymmetric forward-leg factor in Eq. (13) (Section 3)

- **Location**: `arXiv:0910.3241v1`, Section 3 ("Backward sampling"), Eq. (13)
  (`CT2arxiv.tex`, lines 391–400; specifically lines 394–395).
- **Note**: The forward transition leg from $X^{\mathrm{new}}$ to $X^{n+1}$ in the
  three-leg backward unnormalized density reads
  $$-\bigl(X^{n+1} - X^{\mathrm{new}} - F_n\bigr)^* (G_n^* G_n)^{-1}
    \bigl(X^{n+1} - X^n - F_n\bigr) / 2,$$
  leaving the pre-interpolation iterate $X^n$ in the right factor instead of $X^{\mathrm{new}}$.
  Whenever $X^{\mathrm{new}} \ne X^n$, the middle term is nonsymmetric bilinear rather than a
  nonnegative quadratic form, so the total exponent can become strictly positive (giving an
  unnormalized density greater than $1$).
  - For example, on $\mathbb{R}^2$ (`Fin 2`) with positive-definite covariances
    $G_{n-1}^* G_{n-1} = 100 I_2$, $G_n^* G_n = I_2$, $Q^* Q = 100 I_2$, zero drifts
    $F_{n-1} = F_n = 0$, $h = \mathrm{id}$, $X^{n-1} = 0$, $X^n = 0$, $X^{n+1} = (10, 0)^\top$,
    $b^n = 0$, and candidate $X^{\mathrm{new}} = (20, 0)^\top$, the literal exponent evaluates to
    $-400/200 - (-10)(10)/2 - 400/200 = +46 > 0$, so the literal density $\exp(46) > 1$, whereas
    the symmetric three-leg unnormalized density is bounded above by $1$ everywhere.
- **Lean counterexample**: `Papers.arxiv_0910_3241.exists_literal_new_eq_counterexample_fin_two` in
  `Papers/arxiv-0910.3241/BackwardSampling.lean` (comparing `Papers.arxiv_0910_3241.literalBackwardUnnormDensity`
  against `Papers.arxiv_0910_3241.backwardUnnormDensity`).
- **Repaired declarations** (`Papers/arxiv-0910.3241/BackwardSampling.lean`):
  - `Papers.arxiv_0910_3241.backwardPotential` and `Papers.arxiv_0910_3241.backwardUnnormDensity`: use the symmetric factor
    $(X^{n+1} - X^{\mathrm{new}} - F_n)$ on both sides of $(G_n^* G_n)^{-1}$.
  - `Papers.arxiv_0910_3241.backwardPotential_nonneg`, `Papers.arxiv_0910_3241.backwardUnnormDensity_le_exp_prior`,
    `Papers.arxiv_0910_3241.integrable_backwardUnnormDensity`, `Papers.arxiv_0910_3241.backwardNormConst_pos`,
    `Papers.arxiv_0910_3241.integral_backwardPosteriorDensity_eq_one`, and
    `Papers.arxiv_0910_3241.backward_quadForm_threeTerm_completion` verify nonnegativity, Gaussian domination,
    normalization, and exact three-term quadratic completion on the symmetric density.

---

### 2. Omitted minus signs in Eq. (24) (Section 4)

- **Location**: `arXiv:0910.3241v1`, Section 4 ("Sparse observations"), Eq. (24)
  (`CT2arxiv.tex`, lines 538–546; specifically lines 541–544).
- **Note**: When multiplying Eq. (23) (`CT2arxiv.tex`, lines 530–537) by $-1$ and
  exponentiating both sides, the minus signs on the three quadratic-form terms inside $\exp(\cdots)$
  on the right-hand side were omitted, writing
  $$\exp(-\xi_n^*\xi_n/2)\exp(-\xi_{n+1}^*\xi_{n+1}/2)\exp(-\Phi^n) = \exp\bigl(+V(X^n, X^{n+1})\bigr)$$
  rather than $\exp\bigl(-V(X^n, X^{n+1})\bigr)$. For any state with strictly positive potential
  $V(X^n, X^{n+1}) > 0$, the left-hand side is strictly less than $1$ while the literal right-hand
  side is strictly greater than $1$.
  - For example, on $\mathbb{R}^2$ (`Fin 2`) with $G_{n-1} = G_n = Q = H = I_2$, $h = \mathrm{id}$,
    zero drifts and observation ($X^{n-1} = F_{n-1} = F_n = b^{n+1} = 0$), and
    $X^n = X^{n+1} = (1, 0)^\top$, the potential satisfies $V(X^n, X^{n+1}) = 1$, giving
    `bmainLHS = exp(-1) < 1 < exp(1) = literalBmainRHS`.
- **Lean counterexample**: `Papers.arxiv_0910_3241.exists_bmain_literal_counterexample_fin_two` in
  `Papers/arxiv-0910.3241/SparseObservations.lean` (comparing `Papers.arxiv_0910_3241.bmainLHS` against
  `Papers.arxiv_0910_3241.literalBmainRHS`).
- **Repaired declarations** (`Papers/arxiv-0910.3241/SparseObservations.lean`):
  - `Papers.arxiv_0910_3241.repairedBmainRHS`: defines the negated right-hand exponent
    $\exp\bigl(-V(X^n, X^{n+1})\bigr)$.
  - `Papers.arxiv_0910_3241.twoStep_bmain_repaired`: establishes `bmainLHS = repairedBmainRHS` at every fixed
    point solving the sequential Cholesky equations.

---

### 3. Importance-weight constant-exponent slip in Section 2

- **Location**: `arXiv:0910.3241v1`, Section 2 ("Forward step"), `CT2arxiv.tex`, lines 298–303
  (specifically line 301).
- **Note**: After observing that the proposed sample $X^{n+1}(\xi)$ has pushforward density
  $(2\pi)^{-m/2} \exp(-\xi^* \xi / 2) / |J|$ while Eq. (11) gives
  $\exp(-\xi^* \xi / 2) \exp(-\Phi^{n+1}) = \exp(-V(X^{n+1}))$, line 301 writes the sampling weight
  as $W = (2\pi)^{-m/2} \exp(-\Phi^{n+1}) |J|$ and lines 302–303 immediately drop the common
  constant factor $(2\pi)^{-m/2}$ across all particles. Dividing the target unnormalized density
  $\exp(-V(X^{n+1}))$ by the proposal density $(2\pi)^{-m/2} \exp(-\xi^* \xi / 2) / |J|$ actually
  produces the factor $(2\pi)^{+m/2}$ rather than $(2\pi)^{-m/2}$; equivalently, keeping the
  unnormalized weight $W = \exp(-\Phi^{n+1}) |J|$ places the factor $(2\pi)^{-m/2}$ on the
  right-hand side of the expectation identity:
  $$\mathbb{E}_{\xi \sim \mathcal{N}(0, I_m)}\!\bigl[\exp(-\Phi^{n+1}) |J| \, \varphi(X^{n+1}(\xi))\bigr]
    = (2\pi)^{-m/2} \int \exp(-V(x)) \, \varphi(x) \, \mathrm{d}x.$$
  Because the prefactor is identical for every particle, it cancels identically in all
  self-normalized importance ratios and resampling weights.
- **Formalized declarations** (`Papers/arxiv-0910.3241/ForwardStep.lean`):
  - `Papers.arxiv_0910_3241.forward_integral_pushforward_stdGaussian_eq`: states the exact
    change-of-variables identity with $(2\pi)^{-m/2}$ on the right-hand side.
  - `Papers.arxiv_0910_3241.forward_integral_pushforward_stdGaussian_ratio_eq`: verifies that the
    constant prefactor cancels in the self-normalized posterior expectation ratio.

---

### 4. Uniform diffusion upper bound for joint two-step integrability in Eq. (14) (Section 4)

- **Location**: `arXiv:0910.3241v1`, Section 4 ("Sparse observations"), Eq. (14)
  (`CT2arxiv.tex`, lines 426–435).
- **Note**: Eq. (14) writes the joint two-step density $P_{n,n+1}(X^n, X^{n+1})$ without the
  state-dependent Gaussian normalization factor $|\det G_n(X^n)|^{-1}$ while allowing $G_n$ to
  depend on $X^n$. When integrating the written unnormalized density $\exp(-V(X^n, X^{n+1}))$ over
  $X^{n+1} \in \mathbb{R}^m$ for fixed $X^n$, the inner Gaussian integral scales proportionally to
  $|\det G_n(X^n)|$; if $G_n(X^n)$ grows rapidly as $\|X^n\| \to \infty$, the unnormalized expression
  in Eq. (14) need not be globally integrable over $\mathbb{R}^{2m}$. To establish joint Lebesgue
  integrability of the unnormalized density as written, the Lean theorems add a uniform upper
  quadratic-form bound `hGCurr_bdd` ($v^\top G_n(x)^\top G_n(x) v \le M \, (v^\top v)$ for a
  constant $M > 0$ independent of $x$), which holds automatically whenever $G_n$ is constant (see
  `integrable_twoStepUnnormDensityProd_constDiff`).
- **Formalized declarations** (`Papers/arxiv-0910.3241/SparseObservations.lean`,
  `Papers/arxiv-0910.3241/MultiStepGap.lean`):
  - `Papers.arxiv_0910_3241.integrable_twoStepUnnormDensityProd`,
    `Papers.arxiv_0910_3241.integrable_twoStepUnnormDensityVec`, and
    `Papers.arxiv_0910_3241.integral_twoStep_implicit_ratio_eq` carry the explicit hypothesis
    `hGCurr_bdd`; `Papers.arxiv_0910_3241.integrable_twoStepUnnormDensityProd_constDiff`
    discharges it directly in the constant-diffusion case.

---

### 5. Minor typographic notes

Routine typographic slips in `CT2arxiv.tex` (`arXiv:0910.3241v1`)
whose intended forms are unambiguous from surrounding equations and are resolved directly in the
formalization:

1. **Eqs. (10) (`CT2arxiv.tex`, line 264) and (23) (`CT2arxiv.tex`, line 535)**: omit the
   transpose superscript `^*` on the left observation factor `(h(X^{n+1}) - b^{n+1})` preceding
   `(Q^* Q)^{-1}` (present in Eqs. (4), (5), (11), (14), (15), and (24)).
2. **Section 3 quadratic completion prose (`CT2arxiv.tex`, lines 408–409)**: writes
   `(X_{j+1}-\bar{m}_j)\Sigma_j^{-1}((X_{j+1}-\bar{m}_j)/2` with an omitted transpose `^*` on the
   left factor and a doubled opening parenthesis before the right factor.
3. **Eqs. (19) (`CT2arxiv.tex`, line 475) and (20) (`CT2arxiv.tex`, line 501)**: write `H_{n+1}`
   and `z^{n+1}` for $H_j^{n+1}$ and $z_j^{n+1}$ (line 475), and `K_{jj}^{n+1}` for $K_j^{n+1}$
   (line 501).

## Source & Attribution

- **Title**: *Interpolation and Iteration for Nonlinear Filters*
- **Author(s)**: Alexandre J. Chorin and Xuemin Tu
- **Source**: [https://arxiv.org/abs/0910.3241](https://arxiv.org/abs/0910.3241) ([`arXiv:0910.3241v1`](https://arxiv.org/abs/0910.3241v1), 2009-10-16)
- **Copyright**: Copyright © 2009 Alexandre J. Chorin and Xuemin Tu (retained by the original authors under CC BY 3.0).
- **Source Paper License**: [Creative Commons Attribution 3.0 Unported (CC BY 3.0)](https://creativecommons.org/licenses/by/3.0/) ([legal code](https://creativecommons.org/licenses/by/3.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 3.0 without warranties and subject to its disclaimer of warranties and limitation of liability (Sections 5–6 of [CC BY 3.0](https://creativecommons.org/licenses/by/3.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-0910.3241.lean` and `Papers/arxiv-0910.3241/*.lean`) and accompanying `README.md` is a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, equations, and mathematical claims were translated into Lean 4 declarations with machine-checked proofs (with statement discrepancies recorded in `## Formalization Notes`). Original paper source files are not redistributed here. Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Overview

1. **Forward Implicit Filter Step (`ForwardStep.lean`, Sections 1–2)**:
   - Formalizes the discrete Euler difference approximation `Papers.arxiv_0910_3241.eulerFilterStep` and Gaussian observation model `Papers.arxiv_0910_3241.obsModel` together with their exact multivariate Gaussian transition/observation laws (`Papers.arxiv_0910_3241.hasLaw_eulerFilterStep`, `Papers.arxiv_0910_3241.hasLaw_eulerFilterStep_of_isStandardBrownianVec`, `Papers.arxiv_0910_3241.hasLaw_obsModel`).
   - Proves integrability and unit normalization of the posterior density $P_{n+1}$ (`Papers.arxiv_0910_3241.integrable_forwardUnnormDensity`, `Papers.arxiv_0910_3241.forwardNormConst_pos`, `Papers.arxiv_0910_3241.integral_forwardPosteriorDensity_eq_one`), the 1D argument-matching calibration `x = √v · ξ` (`Papers.arxiv_0910_3241.argumentMatching_1d_eq`, `Papers.arxiv_0910_3241.gaussianReal_map_sqrt_mul`), and the zero-`ξ` obstruction when `h(Xⁿ + Fₙ) ≠ bⁿ⁺¹` (`Papers.arxiv_0910_3241.no_args_solution_at_zero_of_ne`).
   - Establishes linearized Taylor expansion, quadratic-form completion `Papers.arxiv_0910_3241.iter_quadForm_completion`, lower-triangular positive-diagonal Cholesky solving `Papers.arxiv_0910_3241.iter_cholesky_solve`, limit identities (`Papers.arxiv_0910_3241.fixedPoint_potential_eq`, `Papers.arxiv_0910_3241.tendsto_linearizedObsShift_and_iterRemainder`), Bayes' factorization `Papers.arxiv_0910_3241.bayes_gaussian_product_eq`, implicit differentiation `Papers.arxiv_0910_3241.implicit_det_fderiv_eq`, importance-weight change of variables and unbiased inverse-CDF resampling (`Papers.arxiv_0910_3241.forward_integral_pushforward_stdGaussian_ratio_eq`, `Papers.arxiv_0910_3241.forward_resampling_unbiased`), diagonal sparsity (`Papers.arxiv_0910_3241.diagonalCholeskyFactor_spec`), and one-step Kalman coincidence for linear observations (`Papers.arxiv_0910_3241.linearObs_kalman_coincidence`).
2. **Backward Sampling (`BackwardSampling.lean`, Section 3)**:
   - Formalizes the three-leg backward interpolation density `Papers.arxiv_0910_3241.backwardUnnormDensity` combining prior leg, forward leg, and observation likelihood, proves prior Gaussian domination (`Papers.arxiv_0910_3241.backwardUnnormDensity_le_exp_prior`) and unit normalization (`Papers.arxiv_0910_3241.integral_backwardPosteriorDensity_eq_one`), and completes the three-term quadratic form via iterated Kalman updates (`Papers.arxiv_0910_3241.backward_quadForm_threeTerm_completion`, `Papers.arxiv_0910_3241.backward_cholesky_solve`, `Papers.arxiv_0910_3241.backward_fixedPoint_potential_eq`, `Papers.arxiv_0910_3241.backward_resampling_unbiased`).
   - Documents and disproves the asymmetric literal exponent in Eq. (13) via the `Fin 2` counterexample `Papers.arxiv_0910_3241.exists_literal_new_eq_counterexample_fin_two`.
3. **Sparse Observations & Multi-Step Gap Sampling (`SparseObservations.lean`, `MultiStepGap.lean`, Section 4)**:
   - Formalizes the joint two-step posterior on `(Xⁿ, Xⁿ⁺¹)` (`Papers.arxiv_0910_3241.twoStepUnnormDensityProd`, `Papers.arxiv_0910_3241.twoStepUnnormDensityVec`) and proves joint Lebesgue integrability under bounded state-dependent diffusion (`Papers.arxiv_0910_3241.integrable_twoStepUnnormDensityProd`, `Papers.arxiv_0910_3241.integrable_twoStepUnnormDensityVec`).
   - Proves sequential two-stage Gaussian completion (`Papers.arxiv_0910_3241.quadForm_twoStepNext_completion`, `Papers.arxiv_0910_3241.quadForm_twoStepCurr_completion`, `Papers.arxiv_0910_3241.quadForm_twoStepLinPotential_eq`), block lower-triangular Jacobian determinant factorization (`Papers.arxiv_0910_3241.det_seqBlockMatrix`, `Papers.arxiv_0910_3241.hasFDerivAt_seqCholeskyMap`), joint importance-sampling ratio identities (`Papers.arxiv_0910_3241.integral_twoStep_implicit_ratio_eq`, `Papers.arxiv_0910_3241.integral_twoStep_cholesky_linearObs_ratio_eq`), one-step collapse for linear observations (`Papers.arxiv_0910_3241.twoStepIterate_linear_const_oneStep`), and multi-step `r`-gap backward propagation (`Papers.arxiv_0910_3241.quadForm_rGap_collapse`).
   - Documents and disproves the missing minus signs on the right-hand exponent of Eq. (24) via `Papers.arxiv_0910_3241.exists_bmain_literal_counterexample_fin_two` alongside the amended identity `Papers.arxiv_0910_3241.twoStep_bmain_repaired`.
4. **Marine Ecosystem Model & Resampling Diversity (`MarineEcosystem.lean`, Section 5)**:
   - Formalizes the 4-state PZND differential system (`Papers.arxiv_0910_3241.pzndDrift`), exact total-biomass conservation (`Papers.arxiv_0910_3241.sum_pzndDrift_eq_zero`), smoothness off Michaelis–Menten poles (`Papers.arxiv_0910_3241.contDiffAt_pzndDrift`), AR(1) growth-rate dynamics and stationary variance `9 / 1900` (`Papers.arxiv_0910_3241.pzndDeltaVar_eq`, `Papers.arxiv_0910_3241.variance_pzndGrowthRate_stationary`), strict positivity preservation under the 1%-floored Euler step (`Papers.arxiv_0910_3241.pzndFlooredEulerStep_pos`), and the nonlinear SeaWiFS `log P` observation operator and Jacobian (`Papers.arxiv_0910_3241.seawifsObs_not_linear_at_pzndInit`, `Papers.arxiv_0910_3241.hasFDerivAt_seawifsObs`).
   - Proves the exact multinomial resampling distinct-particle expectation `∑ i, (1 - (1 - w i)^M)` (`Papers.arxiv_0910_3241.integral_distinctResampledCount_eq`), uniform-weight optimality by Jensen's inequality (`Papers.arxiv_0910_3241.distinctResampledCount_le_uniform`), strict diversity loss for `M ≥ 2` (`Papers.arxiv_0910_3241.uniform_resampling_diversity_loss_lt`), and Table 1 rational bounds (`Papers.arxiv_0910_3241.table1_uniform_hundred_bounds`, `Papers.arxiv_0910_3241.table1_uniform_ten_bounds`).
5. **High-Dimensional Degeneracy (`HighDimDegeneracy.lean`, Sections 6–7)**:
   - On the isotropic Snyder et al. benchmark ($X^n \sim \mathcal{N}(0, I_m)$, $b = X^n + W^n$), proves that the affine implicit map `Papers.arxiv_0910_3241.snyderImplicitMap` pushes standard Gaussian noise forward to the exact posterior $\mathcal{N}(\frac{1}{2} b, \frac{1}{2} I_m)$ in one step with constant weights and maximal effective sample size $\mathrm{ESS} = M$ (`Papers.arxiv_0910_3241.map_snyderImplicitMap_stdGaussian`, `Papers.arxiv_0910_3241.effectiveSampleSize_snyderImplicit`).
   - Derives closed-form SIR moments (`Papers.arxiv_0910_3241.integral_sirWeight_stdGaussian`, `Papers.arxiv_0910_3241.integral_sirWeight_sq_stdGaussian`), exact second-moment ratio $(4/3)^{m/2} \exp(\|b\|^2/6)$ (`Papers.arxiv_0910_3241.sirSecondMomentRatio_eq`), exponential divergence as $m \to \infty$ (`Papers.arxiv_0910_3241.tendsto_sirSecondMomentRatio`), maximum-weight bound `1 / ESS ≤ max_i w_i` (`Papers.arxiv_0910_3241.inv_effectiveSampleSize_le_sup'_weights`), and the $m = 100$ collapse bound `(4/3)^50 > 10^6` (`Papers.arxiv_0910_3241.sirSecondMomentRatio_dim_hundred`).
6. **Formalization Notes (`## Formalization Notes`)**:
   - Documents the asymmetric forward-leg factor in Eq. (13) and the omitted minus signs in Eq. (24) with machine-checked `Fin 2` counterexamples and amended statements, the Section 2 importance-weight constant-exponent slip, the uniform diffusion upper bound `hGCurr_bdd` for Eq. (14), and minor typographic index notes.

## Paper-to-Lean Correspondence

| Paper Reference (`arXiv:0910.3241v1`) | Primary Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1–2, Eqs. (1), (3) | `Papers/arxiv-0910.3241/ForwardStep.lean` | `Papers.arxiv_0910_3241.eulerFilterStep`, `Papers.arxiv_0910_3241.eulerFilterStep_diagonal_apply`, `Papers.arxiv_0910_3241.hasLaw_eulerFilterStep`, `Papers.arxiv_0910_3241.hasLaw_eulerFilterStep_of_isStandardBrownianVec` |
| Sec. 1, Eq. (2) | `Papers/arxiv-0910.3241/ForwardStep.lean` | `Papers.arxiv_0910_3241.obsModel`, `Papers.arxiv_0910_3241.hasLaw_obsModel` |
| Sec. 2, Eq. (4) | `Papers/arxiv-0910.3241/ForwardStep.lean` | `Papers.arxiv_0910_3241.priorQuadForm`, `Papers.arxiv_0910_3241.forwardPotential`, `Papers.arxiv_0910_3241.forwardPosteriorDensity`, `Papers.arxiv_0910_3241.integrable_forwardUnnormDensity`, `Papers.arxiv_0910_3241.integral_forwardPosteriorDensity_eq_one` |
| Sec. 2, Eq. (5) | `Papers/arxiv-0910.3241/ForwardStep.lean` | `Papers.arxiv_0910_3241.argumentMatching_1d_eq`, `Papers.arxiv_0910_3241.gaussianReal_map_sqrt_mul`, `Papers.arxiv_0910_3241.forwardPotential_pos_of_ne`, `Papers.arxiv_0910_3241.no_args_solution_at_zero_of_ne` |
| Sec. 2, Eqs. (6), (7) | `Papers/arxiv-0910.3241/ForwardStep.lean` | `Papers.arxiv_0910_3241.taylorLinearizedObs`, `Papers.arxiv_0910_3241.linearizedObsShift`, `Papers.arxiv_0910_3241.taylorLinearizedObs_sub_eq` |
| Sec. 2, Eq. (8) | `Papers/arxiv-0910.3241/ForwardStep.lean` | `Papers.arxiv_0910_3241.iterPosteriorCov`, `Papers.arxiv_0910_3241.iterPosteriorMean`, `Papers.arxiv_0910_3241.iterInnovCov`, `Papers.arxiv_0910_3241.iterRemainder`, `Papers.arxiv_0910_3241.iter_quadForm_completion` |
| Sec. 2, Eq. (9) | `Papers/arxiv-0910.3241/ForwardStep.lean` | `Papers.arxiv_0910_3241.exists_cholesky_lower_pos_diag`, `Papers.arxiv_0910_3241.exists_iterPosteriorCov_cholesky`, `Papers.arxiv_0910_3241.iter_cholesky_solve` |
| Sec. 2, Eqs. (10), (11) | `Papers/arxiv-0910.3241/ForwardStep.lean` | `Papers.arxiv_0910_3241.fixedPoint_potential_eq`, `Papers.arxiv_0910_3241.fixedPoint_unnormDensity_eq`, `Papers.arxiv_0910_3241.tendsto_linearizedObsShift_and_iterRemainder` |
| Sec. 2, Eq. (12) (Bayes), Jacobian, weights, resampling | `Papers/arxiv-0910.3241/ForwardStep.lean` | `Papers.arxiv_0910_3241.bayes_gaussian_product_eq`, `Papers.arxiv_0910_3241.implicit_det_fderiv_eq`, `Papers.arxiv_0910_3241.forward_integral_pushforward_stdGaussian_ratio_eq`, `Papers.arxiv_0910_3241.forward_resampling_unbiased`, `Papers.arxiv_0910_3241.prod_implicitWeight_eq_exp_neg_sum_log` |
| Sec. 2, Diagonal sparsity & Kalman collapse | `Papers/arxiv-0910.3241/ForwardStep.lean` | `Papers.arxiv_0910_3241.inv_iterPosteriorCov_diagonal`, `Papers.arxiv_0910_3241.diagonalCholeskyFactor_spec`, `Papers.arxiv_0910_3241.linearObs_iterate_eq`, `Papers.arxiv_0910_3241.linearObs_kalman_coincidence`, `Papers.arxiv_0910_3241.exists_forwardStep_coupled_fin_two_witness` |
| Sec. 3, Eq. (13) (and literal formalization note) | `Papers/arxiv-0910.3241/BackwardSampling.lean` | `Papers.arxiv_0910_3241.literalBackwardUnnormDensity`, `Papers.arxiv_0910_3241.backwardPotential`, `Papers.arxiv_0910_3241.backwardPosteriorDensity`, `Papers.arxiv_0910_3241.exists_literal_new_eq_counterexample_fin_two`, `Papers.arxiv_0910_3241.integral_backwardPosteriorDensity_eq_one` |
| Sec. 3, 3-leg iteration, Cholesky & resampling | `Papers/arxiv-0910.3241/BackwardSampling.lean` | `Papers.arxiv_0910_3241.backwardIterCov`, `Papers.arxiv_0910_3241.backwardIterMean`, `Papers.arxiv_0910_3241.backward_quadForm_threeTerm_completion`, `Papers.arxiv_0910_3241.backward_fixedPoint_potential_eq`, `Papers.arxiv_0910_3241.backward_resampling_unbiased`, `Papers.arxiv_0910_3241.exists_backwardSampling_coupled_fin_two_witness` |
| Sec. 4, Eqs. (14), (15) | `Papers/arxiv-0910.3241/SparseObservations.lean` | `Papers.arxiv_0910_3241.twoStepPotential`, `Papers.arxiv_0910_3241.twoStepUnnormDensity`, `Papers.arxiv_0910_3241.integrable_twoStepUnnormDensityProd`, `Papers.arxiv_0910_3241.integrable_twoStepUnnormDensityVec` |
| Sec. 4, Eqs. (16)–(21) | `Papers/arxiv-0910.3241/SparseObservations.lean` | `Papers.arxiv_0910_3241.linObsTarget`, `Papers.arxiv_0910_3241.twoStepCovNext`, `Papers.arxiv_0910_3241.twoStepCovCurr`, `Papers.arxiv_0910_3241.quadForm_twoStepNext_completion`, `Papers.arxiv_0910_3241.quadForm_twoStepCurr_completion`, `Papers.arxiv_0910_3241.quadForm_twoStepLinPotential_eq` |
| Sec. 4, Eqs. (22), (23) | `Papers/arxiv-0910.3241/SparseObservations.lean` | `Papers.arxiv_0910_3241.twoStep_simpler_solve`, `Papers.arxiv_0910_3241.seqBlockMatrix`, `Papers.arxiv_0910_3241.det_seqBlockMatrix`, `Papers.arxiv_0910_3241.hasFDerivAt_seqCholeskyMap`, `Papers.arxiv_0910_3241.twoStepWemiss_of_fixedPoint` |
| Sec. 4, Eq. (24) (and sign repair) | `Papers/arxiv-0910.3241/SparseObservations.lean` | `Papers.arxiv_0910_3241.bmainLHS`, `Papers.arxiv_0910_3241.literalBmainRHS`, `Papers.arxiv_0910_3241.repairedBmainRHS`, `Papers.arxiv_0910_3241.twoStep_bmain_repaired`, `Papers.arxiv_0910_3241.exists_bmain_literal_counterexample_fin_two` |
| Sec. 4, Weights, 1-step collapse, `r`-gap | `Papers/arxiv-0910.3241/MultiStepGap.lean` | `Papers.arxiv_0910_3241.integral_twoStep_cholesky_linearObs_ratio_eq`, `Papers.arxiv_0910_3241.twoStep_resampling_unbiased`, `Papers.arxiv_0910_3241.twoStepIterate_linear_const_oneStep`, `Papers.arxiv_0910_3241.quadForm_rGap_collapse`, `Papers.arxiv_0910_3241.exists_twoStep_coupled_fin_two_witness` |
| Sec. 5, Eq. (25), AR(1) growth rate | `Papers/arxiv-0910.3241/MarineEcosystem.lean` | `Papers.arxiv_0910_3241.pzndInit`, `Papers.arxiv_0910_3241.pzndDrift`, `Papers.arxiv_0910_3241.sum_pzndDrift_eq_zero`, `Papers.arxiv_0910_3241.contDiffAt_pzndDrift`, `Papers.arxiv_0910_3241.pzndDeltaVar_eq`, `Papers.arxiv_0910_3241.variance_pzndGrowthRate_stationary` |
| Sec. 5, SeaWiFS `log P` & 1%-floored Euler | `Papers/arxiv-0910.3241/MarineEcosystem.lean` | `Papers.arxiv_0910_3241.pzndFlooredEulerStep_pos`, `Papers.arxiv_0910_3241.pzndFlooredEulerStep_denominators_pos`, `Papers.arxiv_0910_3241.seawifsObs_not_linear_at_pzndInit`, `Papers.arxiv_0910_3241.hasFDerivAt_seawifsObs` |
| Sec. 5, Diversity remark & Table 1 | `Papers/arxiv-0910.3241/MarineEcosystem.lean` | `Papers.arxiv_0910_3241.distinctResampledCount`, `Papers.arxiv_0910_3241.integral_distinctResampledCount_eq`, `Papers.arxiv_0910_3241.distinctResampledCount_le_uniform`, `Papers.arxiv_0910_3241.uniform_resampling_diversity_loss_lt`, `Papers.arxiv_0910_3241.table1_uniform_hundred_bounds`, `Papers.arxiv_0910_3241.table1_uniform_ten_bounds` |
| Sec. 6–7, Snyder et al. implicit & SIR collapse | `Papers/arxiv-0910.3241/HighDimDegeneracy.lean` | `Papers.arxiv_0910_3241.snyderImplicitMap`, `Papers.arxiv_0910_3241.map_snyderImplicitMap_stdGaussian`, `Papers.arxiv_0910_3241.effectiveSampleSize_snyderImplicit`, `Papers.arxiv_0910_3241.sirSecondMomentRatio_eq`, `Papers.arxiv_0910_3241.tendsto_sirSecondMomentRatio`, `Papers.arxiv_0910_3241.inv_effectiveSampleSize_le_sup'_weights`, `Papers.arxiv_0910_3241.sirSecondMomentRatio_dim_hundred` |

## Module Structure

### Paper Modules (`Papers/arxiv-0910.3241/`)

- `Papers/arxiv-0910.3241.lean` — Umbrella module re-exporting all six paper modules.
- `Papers/arxiv-0910.3241/ForwardStep.lean` — Sections 1–2 forward SDE discretization, Gaussian observation model, posterior density, argument matching, Taylor linearization, quadratic completion, Cholesky solving, implicit differentiation, resampling, sparsity, and linear Kalman collapse.
- `Papers/arxiv-0910.3241/BackwardSampling.lean` — Section 3 three-leg backward interpolation, literal Eq. (13) counterexample, prior Gaussian domination, 3-leg completion, Cholesky sampling, and resampling.
- `Papers/arxiv-0910.3241/SparseObservations.lean` — Section 4 two-step joint posterior integrability, two-stage completion, sequential block-triangular Jacobian determinant, and Eq. (24) sign counterexample and repair.
- `Papers/arxiv-0910.3241/MultiStepGap.lean` — Section 4 joint importance weighting, inverse-CDF resampling, linear-observation one-step collapse, and multi-step `r`-gap induction.
- `Papers/arxiv-0910.3241/MarineEcosystem.lean` — Section 5 four-state PZND marine ecosystem model, biomass conservation, AR(1) growth-rate dynamics, floored Euler positivity, SeaWiFS Jacobian, and multinomial resampling diversity bounds.
- `Papers/arxiv-0910.3241/HighDimDegeneracy.lean` — Sections 6–7 isotropic Snyder et al. benchmark: one-step implicit optimality (`ESS = M`) vs. exponential SIR second-moment collapse.

### Supporting `PaperLib` Modules

- `PaperLib/Probability/Filtering/ImplicitSampling.lean` — Gaussian quadratic-form completion bridges, Woodbury/Kalman posterior identities, change-of-variables importance weighting under `stdGaussian`, and inverse-CDF resampling bounds.
- `PaperLib/Analysis/Matrix/Cholesky.lean` — Lower-triangular positive-diagonal Cholesky factorizations.
- `PaperLib/Probability/StochasticDifferentialEquation/EulerMaruyama.lean` — Coordinatewise Euler–Maruyama step API.
- `PaperLib/Probability/StochasticDifferentialEquation/AdditiveNoise/GaussianMoments.lean` — Standard multivariate Brownian increment laws.
