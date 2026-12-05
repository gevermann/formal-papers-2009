# Sparse NonGaussian Component Analysis (`arXiv:0904.0430v1`)

Lean 4 formalization of *Sparse NonGaussian Component Analysis* (`arXiv:0904.0430v1`) by Elmar Diederichs, Anatoli Juditsky, Vladimir Spokoiny, and Christof Schütte.

## Formalization Notes

The notes below record five mathematical discrepancies identified while formalizing Elmar Diederichs, Anatoli Juditsky, Vladimir Spokoiny, and Christof Schütte, *Sparse NonGaussian Component Analysis*, `arXiv:0904.0430v1` (`SNGCA-arxiv-01-04-09.tex`, 2009). For each item, the Lean formalization provides both a compiling counterexample on genuine carriers satisfying the paper's standing assumptions and a proof of the amended statement.

---

### 1. Scaling Denominator in Theorem 3, Claim 2 (Eq. (2.11))

- **Compiled source location (`arXiv:0904.0430v1`)**: `SNGCA-arxiv-01-04-09.tex`, Section 2.2, Theorem 3, Claim 2 (Eq. (2.11), lines 838–854) and Appendix B.2, Proof of Theorem 3 (lines 1745–1789).
- **Note**: Let `\mathscr{S} = \mathrm{conv}\{\pm \hat{\beta}_j\}_{j=1}^J \subseteq \mathbb{R}^d` and let `\mathscr{E}_1(B) \subseteq \mathscr{S} \subseteq \mathscr{E}_{\sqrt{d}}(B) = \sqrt{d}\,\mathscr{E}_1(B)` be a `\sqrt{d}`-rounding ellipsoid (`B \succ 0`). Under `\max_j \|\hat{\beta}_j - \beta_j\|_2 \le \varrho` with `\beta_j \in \mathcal{I}`, `\dim \mathcal{I} = m`, and `\lambda_m(\sum_{j=1}^J \mu_j \beta_j \beta_j^\top) \ge \lambda^* > 2\varrho^2` for convex weights `\mu_j \ge 0`, `\sum_j \mu_j = 1`, Eq. (2.11) states
  \[
    \lambda_m(B^{-1}) \ge \frac{\lambda^* - 2\varrho^2}{2\sqrt{d}}.
  \]
  In the Appendix B.2 proof (lines 1767–1789), the inscribed subspace ellipsoid `\mathscr{E}_1^f(S^+) \subseteq \mathscr{S}` with `S = \frac{1}{2}(\sum_j \mu_j \beta_j \beta_j^\top - 2\varrho^2 \Pi^*)` is contained in `\mathscr{E}_{\sqrt{d}}(B)`. Because the support function of `\mathscr{E}_{\sqrt{d}}(B)` is `\sqrt{d}\,(x^\top B^{-1} x)^{1/2}`, squaring the support-function inequality `(x^\top S x)^{1/2} \le \sqrt{d}\,(x^\top B^{-1} x)^{1/2}` multiplies `x^\top B^{-1} x` by `(\sqrt{d})^2 = d` rather than `\sqrt{d}`, giving the sharp lower bound `(\lambda^* - 2\varrho^2) / (2d)`.
- **Counterexample in Lean**: `Papers.arxiv_0904_0430.exists_counterexample_lambdam_sqrt_bound` (`Papers/arxiv-0904.0430/RoundingEllipsoid.lean`) constructs an explicit configuration in `\mathbb{R}^9` (`d = 9`, `m = 1`, `J = 9`, `\varrho = 1`, `\lambda^* = 100`) with an exact Fritz John `\sqrt{9}`-rounding ellipsoid `\mathscr{E}_1(B) \subseteq \mathscr{S} \subseteq \mathscr{E}_3(B)` satisfying every hypothesis of Theorem 3 Claims 1 and 2, for which `\lambda_1(B^{-1}) = 100 / 9 < 49 / 3 = (\lambda^* - 2\varrho^2) / (2\sqrt{9})`.
- **Amended statement and preservation of Claim 3**:
  - `Papers.arxiv_0904_0430.principalEigenvalue_inv_ge` proves the sharp bound `\lambda_m(B^{-1}) \ge (\lambda^* - 2\varrho^2) / (2d)` (and `principalEigenvalue_inv_ge_weighted` proves the general Courant–Fischer bound `\lambda_k(B^{-1}) \ge ((m - k + 1)\lambda^* - 2\varrho^2) / (2d)` for `1 \le k \le m`).
  - Notably, Theorem 3 Claim 3 (`SNGCA-arxiv-01-04-09.tex`, lines 855–862, `\|\hat{\Pi} - \Pi^*\|_2^2 \le 4\varrho^2 d\sqrt{d} / (\lambda^* - 2\varrho^2)`) remains valid verbatim as printed: `Papers.arxiv_0904_0430.frobenius_sq_topEigenProjector_sub_le` establishes Claim 3 unconditionally by combining `\lambda_k(B^{-1}) \ge (m - k + 1)(\lambda^* - 2\varrho^2) / (2d)` across `k = 1, \dots, m` with the harmonic bound `\sum_{r=1}^m r^{-1} \le \sqrt{d}` for `1 \le m < d` (`harmonicSum_le_sqrt`), alongside the dimension-refined bound `frobenius_sq_topEigenProjector_sub_le_four_mul_sq` (`4\varrho^2 (d - m) d / (\lambda^* - 2\varrho^2)`).

---

### 2. Uniform Sub-Exponential Envelope and `\lambda > 0` Range in Lemma 1 and Theorem 2

- **Compiled source location (`arXiv:0904.0430v1`)**: `SNGCA-arxiv-01-04-09.tex`, Section 2.2, Theorem 2 (lines 662–717) and Appendix B.1, Lemma 1 (lines 1463–1606) and Proof of Theorem 2 (lines 1623–1667).
- **Note**:
  1. *Uniform envelope vs. second-moment hypotheses*: The compiled statements of Theorem 2 and Lemma 1 assume continuous differentiability in `\omega \in \mathcal{B}_d` together with second-moment bounds `\mathrm{Var}[q(\omega, X)] \le q^*` and `\mathrm{Cov}[\nabla_\omega q(\omega, X)] \le q^* I` (and their counterparts for `X_j f(X, \omega)` and `\partial_{x_j} f(X, \omega)`). In the proof of Lemma 1 (lines 1530–1565), the log-moment-generating functions `g_0(\lambda; \omega)` and `g(\lambda; \omega, u)` are treated as analytic in a neighborhood of `\lambda = 0` with a uniform radius `\lambda_1^*(\mathfrak{n}_0) > 0`. However, finite variance and continuous differentiability under a valid NGCA density `\rho(x) = \phi_{0, \Sigma}(x) q(T x)` do not imply finiteness of exponential moments near `\lambda = 0`; a uniform boundedness or sub-exponential envelope on `q` and `\nabla_\omega q` is required for `g_0, g` to be finite and uniformly quadratic on `(0, \lambda_1^*]`.
  2. *Positivity of `\lambda` and explicit parameters in `\delta_N`*: In Lemma 1 (lines 1487, 1517–1524) and Theorem 2 (lines 708–715, 1660–1666), the range `\lambda \le \lambda_1^* N^{1/2}` omits strict positivity `\lambda > 0` (and the main-text statement of Theorem 2 omits the quantifiers `\mathfrak{n}_0 > 1` and `\lambda_1^* = \lambda_1^*(\mathfrak{n}_0) > 0` stated in Appendix B.1, line 1643). Allowing `\lambda < 0` makes `2 \lambda^{-1} [\mathfrak{z}(\lambda) + \log \varepsilon^{-1}]` negative (violating the tail bound of Lemma 1 whenever `\sup_\omega \zeta(\omega) \ge 0` with probability `> \varepsilon`) and sends the objective inside `\delta_N` to `-\infty` as `\lambda \to 0^-`.
- **Counterexamples in Lean**: In `Papers/arxiv-0904.0430/EmpiricalCounterexamples.lean`:
  - `Papers.arxiv_0904_0430.exists_heavyNGCA_not_integrable_exp` exhibits a `C^\infty` function `g` on `\mathbb{R}^2` under the non-Gaussian Model (A) measure `ngcaMeasure 1 modelAT modelAQ` (`isNGCADensity_modelA_fin2`) satisfying `g \in L^2(\mu)` and `\mathrm{Var}_\mu[g] \le 1` whose centered exponential moment `\mathbb{E}_\mu[\exp(\lambda (g(X) - \mathbb{E}_\mu[g(X)]))]` diverges for every `\lambda > 0`.
  - `Papers.arxiv_0904_0430.exists_bounded_unit_variance_mgf_gt` shows that even for bounded centered unit-variance laws, the sub-Gaussian quadratic MGF bound holds only up to a finite scale `\lambda_1^*` depending on the envelope bound `M`.
  - `Papers.arxiv_0904_0430.not_bddBelow_deltaN_unconstrained` and `Papers.arxiv_0904_0430.lemma1_tail_fails_of_neg_lam` show that permitting `\lambda < 0` makes the `\delta_N` infimum unbounded below and causes the Lemma 1 tail inequality not to hold.
- **Amended statements and unconditional test-family verification**:
  - `Papers.arxiv_0904_0430.log_mgf_empiricalZeta_le`, `log_mgf_sup_empiricalZetaDiff_le`, `prob_sup_empiricalZeta_ge_le` (`EmpiricalProcess.lean`), `prob_sup_infNorm_vecEmpiricalZeta_ge_le`, and `exists_event_norm_orthogonalProjection_empiricalBeta_le` (`EmpiricalProjection.lean`) prove Lemma 1 (retaining the exact dyadic chaining constant `\mathfrak{e}_d = 4 d \log 2`) and Theorem 2 with explicit uniform envelopes `|q| \le M`, `\|\nabla_\omega q\|_2 \le M`, explicit `\mathfrak{n}_0 > 1` and `bernsteinLambdaStar n₀ M > 0`, and restricted scale `0 < \lambda \le \lambda_1^* \sqrt{N}` in `deltaN`.
  - `Papers.arxiv_0904_0430.tanhTestFun_envelopes` and `asymmGaussTestFun_envelopes` prove unconditionally that both Gaussian-damped test families (Eqs. (2.5) and (2.6)) satisfy all uniform boundedness and `Var`/`Cov` envelope conditions for every `\alpha > 0` and every probability law, instantiated end-to-end on Model (A) in `modelA_tanhTestFun_empirical_bound`.

---

### 3. Sign of the `\ell_1` Split Constraint in Appendix C, Algorithm 5

- **Compiled source location (`arXiv:0904.0430v1`)**: `SNGCA-arxiv-01-04-09.tex`, Appendix C, Algorithm 5 (line 1957; cf. Section 2.2, Eq. (2.7) line 697 and Eq. (2.8) line 733).
- **Note**: In Algorithm 5, the second-order cone reformulation of the `\ell_1`-constrained convex projection problem `\min_{\|c\|_1 \le 1, \hat{\gamma}(c) = 0} \|\xi - \hat{\eta}(c)\|_2` splits `c = c^+ - c^-` with `0 \le c_l^+, c_l^-`, but prints the `\ell_1` budget constraint on line 1957 with a minus sign:
  \[
    \sum_{l=1}^L (c_l^+ - c_l^-) \le 1, \quad 0 \le c_l^+, c_l^- \quad \forall l.
  \]
  With a minus sign, increasing `c_l^-` decreases `\sum_{l=1}^L (c_l^+ - c_l^-)`, allowing arbitrarily large `\ell_1` norm `\|c^+ - c^-\|_1` outside `\mathscr{C}`. The standard `\ell_1` variable split requires a plus sign `\sum_{l=1}^L (c_l^+ + c_l^-) \le 1`.
- **Counterexample in Lean**: `Papers.arxiv_0904_0430.minus_split_not_mem_feasibleCoeffSet` (`Papers/arxiv-0904.0430/Algorithms.lean`) exhibits `c^+ = 0, c^- = 2` (`L = 1`), which satisfies `0 \le c_l^+, c_l^-` and `\sum_l (c_l^+ - c_l^-) = -2 \le 1` while `c^+ - c^- \notin feasibleCoeffSet`.
- **Formalized statement**: `Papers.arxiv_0904_0430.IsSOCPFeasible`, `isSOCPFeasible_posPart_negPart`, `IsSOCPFeasible.sub_mem_feasibleCoeffSet`, and `exists_socp_minimizer` (`Algorithms.lean`) use `\sum_{l=1}^L (c_l^+ + c_l^-) \le 1` and prove exact primal-SOCP equivalence with `feasibleCoeffSet`.

---

### 4. Normalized Monte-Carlo Direction Alignment Display in Appendix C

- **Compiled source location (`arXiv:0904.0430v1`)**: `SNGCA-arxiv-01-04-09.tex`, Appendix C, *Choice of parameters*, item `i)` (lines 1903–1909).
- **Note**: For independent coordinates `\omega_i \sim \mathcal{U}_{[-1, 1]}` (`i = 1, \dots, d`) normalized to unit length (`\tilde{\omega} = \omega / \|\omega\|_2`) and `e = (1, 0, \dots, 0)^\top`, line 1908 writes
  \[
    \mathbb{P}\bigl(|(\omega_1, \dots, \omega_d)^\top e| \ge 0.5\bigr) = (\sqrt{d})^{-1}.
  \]
  While the root-mean-square coordinate magnitude of a unit-normalized isotropic/coordinate-symmetric direction is `(\mathbb{E}[\tilde{\omega}_1^2])^{1/2} = (\sqrt{d})^{-1}`, at most `\lfloor \tau^{-2} \rfloor = 4` coordinates of any unit vector can have modulus `\ge \tau = 0.5`, so coordinate permutation symmetry forces `\mathbb{P}(|\tilde{\omega}_1| \ge 0.5) \le 4 / d` (strictly below `(\sqrt{d})^{-1}` for every `d \ge 17`).
- **Counterexample in Lean**: `Papers.arxiv_0904_0430.uniformCubeMeasure_prob_lt_inv_sqrt_of_d25` (`Papers/arxiv-0904.0430/EmpiricalCounterexamples.lean`) proves that under the exact product uniform measure `uniformCubeMeasure 25` (product of `TauCeti.Probability.uniformMeasure (-1) 1` across `25` coordinates, `\mathcal{U}_{[-1, 1]}^{25}`), `\mathbb{P}(|\langle \mathrm{normalizeDirection}(\omega), e_1\rangle| \ge 1/2) \le 4 / 25 < 1 / 5 = (\sqrt{25})^{-1}`.
- **Formalized statement**: `Papers.arxiv_0904_0430.prob_abs_normalizeDirection_coord_ge_le` (`Papers/arxiv-0904.0430/EmpiricalCounterexamples.lean`) proves `\mathbb{P}(|\langle \mathrm{normalizeDirection}(\omega), e_j\rangle| \ge \tau) \le (\tau^2 d)^{-1}` for all `d \ge 1` and `\tau > 0` under `uniformCubeMeasure d`, matching the linear `O(d)` direction budgets (`7d \le J \le 18d`, `6d \le L \le 16d`) specified in lines 1911–1912.

---

### 5. Step-Size Sign in Appendix C, Algorithm 2

- **Compiled source location (`arXiv:0904.0430v1`)**: `SNGCA-arxiv-01-04-09.tex`, Appendix C, Algorithm 2 (lines 1839–1848) and *Choice of parameters*, item `iii)` (line 1914).
- **Note**: In Algorithm 2, given `\delta_i^{k*} = \max_{1 \le j \le J} \langle \hat{\beta}_j, \hat{B}_i \hat{\beta}_j \rangle`, the printed parameter formulas set
  \[
    \nu_i = \delta_i^{k*} d^{-1}, \qquad t_i = \nu_i (\delta_i^{k*} d^{-1} - 1)^{-1},
  \]
  and iterate while `\delta_i^{k*} > C d` (with `C = 2` on line 1914), updating
  \[
    \hat{B}_{i+1} = (1 - t_i)^{-1}\bigl(\hat{B}_i - t_i (1 + \nu_i)^{-1} x_i x_i^\top\bigr), \qquad x_i = \hat{B}_i \hat{\beta}_{k*}.
  \]
  Whenever `\delta_i^{k*} > d` (which holds on every active iteration whenever `C \ge 1`), `\nu_i > 1`, so `t_i = \nu_i / (\nu_i - 1) > 1` and therefore `(1 - t_i)^{-1} < 0`. Since `x_i` spans at most a one-dimensional subspace of `\mathbb{R}^d`, for every `d \ge 2` any nonzero vector `y \perp x_i` satisfies
  \[
    y^\top \hat{B}_{i+1} y = (1 - t_i)^{-1} \, y^\top \hat{B}_i y < 0,
  \]
  violating positive definiteness of `\hat{B}_{i+1}`.
- **Counterexamples in Lean**:
  - `Papers.arxiv_0904_0430.not_posDef_mveeStepMatrix_of_alg2_step` (`Papers/arxiv-0904.0430/Algorithms.lean`) proves that for every `d \ge 2`, every positive-definite `B`, and every `\beta_*` with `\langle \beta_*, B \beta_* \rangle > d`, the printed formulas `\nu = \delta d^{-1}` and `t = \nu (\delta d^{-1} - 1)^{-1}` fail positive definiteness of `mveeStepMatrix B \beta_* t \nu`.
  - `Papers.arxiv_0904_0430.not_posDef_mveeStepMatrix_of_alg2_step_fin2` constructs an explicit two-dimensional witness (`d = 2`, `B = I`, `\beta_* = 3 e_0`, `\delta = 9 > 2d = 4`) satisfying the Algorithm 2 loop condition for `C = 2` where `\hat{B}_{i+1}` fails positive definiteness.
- **Formalized statement**: `Papers.arxiv_0904_0430.posDef_mveeStepMatrix` (`Papers/arxiv-0904.0430/Algorithms.lean`) establishes positive-definiteness preservation for `mveeStepMatrix B \beta_* t \nu` under `0 \le t < 1`, `-1 < \nu`, and `t (1 + \nu)^{-1} \langle \beta_*, B \beta_* \rangle < 1`, instantiated for every `d \ge 1` with `\nu = \delta d^{-1}` and `t = (2d)^{-1}` in `posDef_mveeStepMatrix_half_inv_dim`.

## Source & Attribution

- **Title**: *Sparse NonGaussian Component Analysis*
- **Author(s)**: Elmar Diederichs, Anatoli Juditsky (`Anatoli Juditski` in the TeX header), Vladimir Spokoiny, Christof Schütte (`Christof Schuette`)
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/0904.0430 (`arXiv:0904.0430v1`, `SNGCA-arxiv-01-04-09.tex`); arXiv math.ST (2009)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized declarations live inside `namespace Papers.arxiv_0904_0430` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiom pillars.

- **Formalized content**: Sections 2 and 3, Appendices A, B, and C, and the synthetic symmetric Gaussian-mixture density Model (A) from Section 4.1 (`0.5 \phi_{-3, 1} + 0.5 \phi_{3, 1}`), including:
  - the semi-parametric Non-Gaussian Component Analysis (NGCA) density model `\rho(x) = \phi_{0, \Sigma}(x) q(T x)` with target subspace `targetSubspace T = range(Tᵀ)` (`\mathcal{I}` in `\mathbb{R}^d` via the row-space convention matching `\nabla_x [q(T x)] = T^\top \nabla q(T x)`), orthogonal signal-noise decomposition on `\mathbb{R}^d`, and squared Frobenius projector estimation error `\|\hat{\Pi} - \Pi^*\|_F^2 = \mathrm{Tr}[(\hat{\Pi} - \Pi^*)^2]`;
  - multivariate integration by parts and population subspace approximation (Theorem 1 and Eq. (2.3)), linear test combinations, `\ell_1`-constrained convex projection (Eq. (2.8)), and the hyperbolic tangent (Eq. (2.5)) and asymmetric Gaussian-damped (Eq. (2.6)) test families;
  - scalar and `\ell_\infty`-vector empirical process concentration on `ProbabilityTheory.empiricalExpectation` and `ProbabilityTheory.empiricalProcessOfFintype` with dyadic chaining entropy `\mathfrak{e}_d = 4 d \log 2` (Appendix B.1, Lemma 1) and uniform high-probability orthogonal residual bounds over `\mathscr{C}` (Theorem 2), instantiated on the two-dimensional (`d = 2, m = 1`) symmetric Model (A) witness;
  - Fritz John `\sqrt{d}`-rounding ellipsoid existence for symmetric convex hulls and subspace recovery bounds via principal eigenspaces of `B^{-1}` (Theorem 3);
  - SNGCA algorithmic components: componentwise pre-normalization, exact second-order cone programming (SOCP) reformulation on `ProperCone.secondOrderCone` using `PosPart.posPart` (`c⁺`) and `NegPart.negPart` (`c⁻`), Nesterov's rank-one MVEE precision-matrix update with positive-definiteness preservation, D'Agostino–Pearson (using `ProbabilityTheory.sampleSkewness` / `sampleCentralMoment` / `sampleExcessKurtosis`), Stephens-modified Anderson–Darling (using `TauCeti.orderStatistic` and `ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)`), and Royston/Shapiro–Wilk (using `TauCeti.orderStatistic` and `ProbabilityTheory.sampleMean`) normality test statistics, principal-angle stopping criteria, structural adaptation, and Monte-Carlo direction alignment bounds under `TauCeti.Probability.uniformMeasure (-1) 1`.
- **Outside formal scope**: Section 4's empirical Monte-Carlo simulation runs (`100` simulation trials on `1000`-point synthetic samples in `d = 10` dimensions — whereas the formal Model (A) witness instantiates the symmetric mixture density in `d = 2, m = 1` with one non-Gaussian mixture coordinate and one Gaussian noise coordinate), numerical performance boxplots and tables comparing Projection Pursuit, NGCA, and SNGCA, and visualizations on the external 12-dimensional multiphase oil-flow dataset.

## Section-to-Module Mapping

| Source section (`SNGCA-arxiv-01-04-09.tex`) | Lean module | Key formalized content |
|:--- |:--- |:--- |
| §2.1 (Eq. (2.1)), §2.2 (Theorem 1, Eqs. (2.2)–(2.10)), §4.1 Model (A) | `Papers/arxiv-0904.0430/TargetSubspace.lean` | `ngcaDensity`, `targetSubspace` (`range Tᵀ`), `IsNGCADensity`, `ngcaMeasure`, `subspaceError`, Theorem 1 (`exists_mem_targetSubspace_norm_populationBeta_sub_le`), convex projection minimizer existence (`exists_isMinOn_convexProjection`), `tanhTestFun`, `asymmGaussTestFun`, 2D Model (A) witness (`isNGCADensity_modelA_fin2`, `modelA_tanhTestFun_subspace_bound`) |
| Appendix B.1 (Lemma 1, Eqs. (B.12)–(B.14)) | `Papers/arxiv-0904.0430/EmpiricalProcess.lean` | Scalar empirical process on `ProbabilityTheory.empiricalExpectation` and `ProbabilityTheory.empiricalProcessOfFintype` (`PaperLib.Probability.EmpiricalProcess.Basic`), Euclidean covariance matrix `TauCeti.covMatrix` (`TauCeti.Probability.Moments.Covariance`), Bennett–Bernstein cumulant bound (`log_mgf_empiricalZeta_le`), dyadic chaining supremum MGF bound with exact `\mathfrak{e}_d = 4 d \log 2` (`log_mgf_sup_empiricalZetaDiff_le`), scalar tail bound (`prob_sup_empiricalZeta_ge_le`) |
| §2.2 Theorem 2 & Appendix B.1 vector `\ell_\infty` extension | `Papers/arxiv-0904.0430/EmpiricalProjection.lean` | Vector `\ell_\infty` concentration (`prob_sup_infNorm_vecEmpiricalZeta_ge_le`), rate `\delta_N` (`deltaN`), Theorem 2 (`exists_event_norm_orthogonalProjection_empiricalBeta_le`), unconditional test-family envelopes (`tanhTestFun_envelopes`, `asymmGaussTestFun_envelopes`), 2D Model (A) empirical instantiation (`modelA_tanhTestFun_empirical_bound`) |
| §2.2 Theorem 2, Appendix B.1 Lemma 1, & Appendix C direction-alignment counterexamples | `Papers/arxiv-0904.0430/EmpiricalCounterexamples.lean` | Heavy-tailed smooth `L^2` function with divergent MGF under Model (A) (`exists_heavyNGCA_not_integrable_exp`), finite sub-Gaussian radius (`exists_bounded_unit_variance_mgf_gt`), `\lambda > 0` necessity (`not_bddBelow_deltaN_unconstrained`, `lemma1_tail_fails_of_neg_lam`), `U[-1, 1]^d` alignment bound (`prob_abs_normalizeDirection_coord_ge_le`) and `d = 25` counterexample (`uniformCubeMeasure_prob_lt_inv_sqrt_of_d25`) |
| §2.2 Theorem 3 (Eq. (2.11)) & Appendix B.2 | `Papers/arxiv-0904.0430/RoundingEllipsoid.lean` | Ellipsoids `quadEllipsoid`, Fritz John `\sqrt{d}`-rounding existence (`exists_isJohnRoundingEllipsoid_symmConvexHull`), Claim 1 (`inner_inv_le_sq_of_mem_orthogonal`), amended Claim 2 (`principalEigenvalue_inv_ge`) + `d = 9` counterexample (`exists_counterexample_lambdam_sqrt_bound`), verbatim Claim 3 (`frobenius_sq_topEigenProjector_sub_le`), non-vacuous witness (`exists_nonvacuous_theorem3_witness`) |
| §3.1–§3.6, Appendix A, Appendix C (Algorithms 1–5) | `Papers/arxiv-0904.0430/Algorithms.lean` | Pre-normalization (`componentwiseNormalize`), `ProperCone.secondOrderCone` + `PosPart.posPart` / `NegPart.negPart` SOCP equivalence (`IsSOCPFeasible`, `isSOCPFeasible_posPart_negPart`, `exists_socp_minimizer`, `minus_split_not_mem_feasibleCoeffSet`), Nesterov MVEE update (`mveeStepMatrix`, `posDef_mveeStepMatrix`, `not_posDef_mveeStepMatrix_of_alg2_step`), D'Agostino–Pearson / Anderson–Darling / Shapiro–Wilk statistics using `ProbabilityTheory.sampleMean` / `sampleStdDev` / `sampleSkewness` / `sampleCentralMoment` / `sampleExcessKurtosis`, `TauCeti.orderStatistic`, and `ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)` (`dagostinoPearsonStat`, `andersonDarlingStat_pos`, `andersonDarlingNormalityStat`, `shapiroWilkStat`), stopping rule & adaptation (`subspaceCosMax`, `meetsStoppingCriterion`, `adaptedDirection`) |
