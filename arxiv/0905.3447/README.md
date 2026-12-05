# Chance-Constrained Stochastic Model Predictive Control (`arXiv:0905.3447v1`)

Lean 4 formalization of *On convex problems in chance-constrained stochastic model predictive control* (`arXiv:0905.3447v1`).

## Formalization Notes

Discrepancies identified while formalizing Eugenio Cinquemani, Mayank Agarwal, Debasish Chatterjee, and John Lygeros, *On convex problems in chance-constrained stochastic model predictive control*, `arXiv:0905.3447v1` (2009-05-21; DOI `10.1016/j.automatica.2011.01.023`), based on the compiled source `ConvexSMPC.tex` (where `proposition`, `lemma`, `corollary`, `example`, and `remark` share a single counter).

### 1. Separated SOCP Convexity Requires `\alpha_i \le 1/2` (Section 3.2.1, Proposition 6)

- **Source location**: Section 3.2.1, Proposition 6, `ConvexSMPC.tex`, lines 792–814 (`arXiv:0905.3447v1`).
- **Note**: Proposition 6 assumes only `\alpha_i \in ]0, 1[` for each component constraint `i = 1, ..., r` (with `\sum_{i=1}^r \alpha_i = \alpha`) and asserts that the separated second-order cone problem with constraints
  $$h_{i,\theta} + \beta_i \|\bar{\Sigma}^{1/2} P_{i,\theta}\| \le 0, \qquad \beta_i = \sqrt{2}\,\mathrm{erf}^{-1}(1 - 2\alpha_i)$$
  is a convex conservative approximation of the chance-constrained problem.
  - The exact equivalence `\mathbb{P}(\eta_i(\bar{x}_\theta, \bar{u}_\theta) \le 0) \ge 1 - \alpha_i \iff h_{i,\theta} + \beta_i \|\bar{\Sigma}^{1/2} P_{i,\theta}\| \le 0` and the union-bound soundness implication hold for every `\alpha_i \in (0, 1)`.
  - However, convexity of the feasible set and constraint functions fails when `\alpha_i > 1/2`: since `1 - 2\alpha_i < 0`, the scale coefficient `\beta_i = \sqrt{2}\,\mathrm{erf}^{-1}(1 - 2\alpha_i)` is strictly negative, so subtracting `|\beta_i|\,\|\bar{\Sigma}^{1/2} P_{i,\theta}\|` from the affine term `h_{i,\theta}` produces a concave (rather than convex) function of `\theta` whose sublevel set `{ \theta \in \Theta \mid h_{i,\theta} + \beta_i \|\bar{\Sigma}^{1/2} P_{i,\theta}\| \le 0 }` need not be convex. (In small-risk MPC regimes where `\alpha \le 1/2`, every `\alpha_i \le \alpha \le 1/2`, so `\beta_i \ge 0` holds automatically.)
- **Lean counterexample**: `Papers.arxiv_0905_3447.not_convex_polytopicSepFeasibleSet_of_gt_half` in [`ChanceConstraints.lean`](Papers/arxiv_0905_3447/ChanceConstraints.lean) constructs an explicit two-stage causal system (`N = 2`, `n = 1`, `m = 1`, `r = 1`, `A = 1`, `B = 1`, `x_0 = 0`, positive-definite noise covariance `\bar{\Sigma} = I_2`, and `\alpha_1 = 3/4 \in (0, 1)`) satisfying every standing and local assumption of Proposition 6, in which causal policies `(G_1, d)` and `(-G_1, d)` both belong to `polytopicSepFeasibleSet` while their midpoint `(0, d)` violates the constraint.
- **Amended statement in Lean**: [`ChanceConstraints.lean`](Papers/arxiv_0905_3447/ChanceConstraints.lean) establishes:
  - `Papers.arxiv_0905_3447.polytopic_single_chanceConstraint_iff_socp` and `Papers.arxiv_0905_3447.chanceConstraint_polytopic_of_sepSOCP` in full source generality for all `\alpha_i \in (0, 1)`;
  - `Papers.arxiv_0905_3447.convex_polytopicSepFeasibleSet` and `Papers.arxiv_0905_3447.convexOn_expectedCost_polytopicSepFeasibleSet` under the amended hypothesis `\forall i, \alpha_i \le 1/2`.

## Source & Attribution

- **Title**: On convex problems in chance-constrained stochastic model predictive control
- **Authors / Creators**: Eugenio Cinquemani, Mayank Agarwal, Debasish Chatterjee, and John Lygeros
- **Source & Version**: [`https://arxiv.org/abs/0905.3447`](https://arxiv.org/abs/0905.3447) (`arXiv:0905.3447v1`, submitted 2009-05-21); journal DOI `10.1016/j.automatica.2011.01.023`
- **Copyright**: Copyright © 2009 the authors (retained under the Creative Commons license; no separate copyright string is embedded in the arXiv LaTeX source)
- **Source License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`), [`https://creativecommons.org/licenses/by/3.0/`](https://creativecommons.org/licenses/by/3.0/) (legal code: [`https://creativecommons.org/licenses/by/3.0/legalcode`](https://creativecommons.org/licenses/by/3.0/legalcode))
- **Disclaimer of Warranties**: The source work is licensed without warranties; see Section 5 (Disclaimer) of the CC BY 3.0 legal code at [`https://creativecommons.org/licenses/by/3.0/legalcode`](https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modification / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_0905_3447.lean`, the submodules under `Papers/arxiv_0905_3447/`, and `README.md`) is an AI-generated adaptation translated from the source preprint.
- **Non-Endorsement Notice**: No endorsement by the original authors or copyright holders is implied.

## Scope

- **Source file formalized**: `ConvexSMPC.tex` (`arXiv:0905.3447v1`, where `proposition`, `lemma`, `corollary`, `example`, and `remark` share a single counter, and `assumption` uses its own counter).
- **Mathematical coverage**:
  - **Sections 2–4**: Every formal mathematical definition, assumption, lemma, proposition, corollary, example, and remark in Sections 2–4 (Example 1, Remark 2, Assumptions 1–2, Propositions 3–8, Lemma 9, Propositions 10–12, Examples 13–14, Remark 15, Lemma 16, Proposition 17, Corollary 18, and the Goulart–Kerrigan–Maciejowski state/disturbance feedback bijection) is formalized in Lean.
  - **Section 5 (four-mass spring case study)**: The continuous-time ODE, zero-order-hold discretization (`h = 1`), horizon-5 LQG cost, backward Riccati dynamic programming solution and global LQR optimality bound, and Sections 5.1–5.2 polytopic and ellipsoidal chance/LMI problem formulations and soundness/convexity theorems are formalized in [`MassSpringExample.lean`](Papers/arxiv_0905_3447/MassSpringExample.lean) (corresponding to the system studied numerically via Matlab/`CVX` and 1,000-path Monte Carlo plots in Figures 1–5 of the preprint).
  - **Note**: One missing sign hypothesis (`αᵢ ≤ 1/2`) in Proposition 6 (`\label{prop:constrsep}`, Section 3.2.1) is documented in `## Formalization Notes` with a Lean counterexample and the sharp amended theorem.

## Module Structure

All declarations live in `namespace Papers.arxiv_0905_3447` and are re-exported by [`Papers/arxiv_0905_3447.lean`](Papers/arxiv_0905_3447/).

| Source Section / Label | Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2, Ex. 1, Sec. 2.1 (`\label{sec:if}`, Rem. 2, Eqs. (1)–(9)) | [`SystemModel.lean`](Papers/arxiv_0905_3447/SystemModel.lean) | `stateTrajectory`, `stackStateInitMat`, `stackControlMat`, `stackNoiseMat`, `blockDiagQuadraticCost`, `seqEllipsoidConstraintStage`, `seqEllipsoidConstraintTerminal`, `IsStrictlyBlockLowerTriangular`, `causalPolicySubspace`, `closedLoopControl`, `closedLoopState`, `closedLoopJoint` |
| Sec. 2.1 (`\label{sec:if}`, Goulart–Kerrigan–Maciejowski bijection) | [`FeedbackEquivalence.lean`](Papers/arxiv_0905_3447/FeedbackEquivalence.lean) | `IsCausalStateGain`, `causalStateFeedbackSubspace`, `stateToDisturbancePolicy`, `disturbanceToStatePolicy`, `goulartEquiv` |
| Sec. 2.2 (Prop. 3 `\label{thm:phietaconvex}`, `(iii')`, `(iii'')`, Assump. 1 `\label{a:convexobj}`, Prop. 4 `\label{proposition:CostConvexity}`) | [`CostConvexity.lean`](Papers/arxiv_0905_3447/CostConvexity.lean) | `erealExpectationPos`, `erealExpectationNeg`, `convexOn_integral_comp`, `convex_epigraph_erealExpectationPos_comp`, `convexOn_expectedCost_of_convex`, `convexOn_expectedQuadraticCost_of_posSemidef` |
| Sec. 3, Sec. 3.1 (Prop. 5 `\label{thm:convexopenloop}`), Sec. 3.2.1 (Assump. 2, Prop. 6 `\label{prop:constrsep}`), Sec. 3.2.2 (Prop. 7 `\label{prop:confellip}`) | [`ChanceConstraints.lean`](Papers/arxiv_0905_3447/ChanceConstraints.lean) | `openLoopChanceFeasibleSet`, `convex_openLoopChanceFeasibleSet`, `polytopicConstraint`, `polytopicSepScale`, `polytopicSepFeasibleSet`, `polytopic_single_chanceConstraint_iff_socp`, `chanceConstraint_polytopic_of_sepSOCP`, `convex_polytopicSepFeasibleSet`, `not_convex_polytopicSepFeasibleSet_of_gt_half`, `chiSqConfidenceRadius`, `chanceConstraint_polytopic_of_noiseEllipsoidSOCP` |
| Sec. 3.2.3 (Prop. 8 `\label{p:conc}`), Sec. 3.2.4 (Lemma 9 `\label{p:expcons}`, Prop. 10 `\label{proposition:GaussExp}`), Sec. 3.3 (Prop. 11 `\label{prop:ellipLMI}`) | [`ConcentrationAndExp.lean`](Papers/arxiv_0905_3447/ConcentrationAndExp.lean) | `gaussian_concentration_upper`, `gaussian_concentration_lower`, `polytopicSepScale_le_chiSqConfidenceRadius`, `expApproxPhi`, `one_sub_probReal_le_integral_expApproxPhi`, `polytopicExpApproxFeasibleSet`, `convex_polytopicExpApproxFeasibleSet`, `chanceConstraint_polytopic_of_expApprox`, `ellipsoidalConstraint`, `ellipConstraintLMI`, `ellipConstraintLMI_nonneg_iff_schur`, `convex_ellipLMIFeasibleSet`, `chanceConstraint_ellipsoidal_of_lmi` |
| Sec. 4, Sec. 4.1 (Prop. 12 `\label{thm:etaphiconditions}`, Exs. 13–14, Rem. 15), Sec. 4.2 (Lemma 16, Prop. 17, Cor. 18) | [`IntegratedChance.lean`](Papers/arxiv_0905_3447/IntegratedChance.lean) | `rampPenalty`, `iccConstraintSet`, `integral_rampPenalty_eq_integral_meas_lt`, `convex_iccConstraintSet`, `convexOn_expectedCost_iccConstraintSet`, `gaussianRampG`, `integral_rampPenalty_polytopic_eq`, `policyFlattenEquiv`, `iccFlatConstraint`, `iccFlatConstraintExt`, `casestudy_icc_equiv`, `hasGradientAt_iccFlatConstraint`, `hasFDerivAt_iccFlatConstraintGrad` |
| Sec. 5 (`\label{sec:num}`, ODE, ZOH, LQG/Riccati, Sec. 5.1–5.2 instantiations) | [`MassSpringExample.lean`](Papers/arxiv_0905_3447/MassSpringExample.lean) | `massSpringAc`, `massSpringBc`, `massSpringA`, `massSpringB`, `massSpringRiccati`, `massSpringLQRGain`, `massSpringLQRDisturbancePolicy`, `expectedCost_massSpring_ge_lqr`, `massSpring_sep_chanceConstraint`, `massSpring_ellipsoid_chanceConstraint`, `massSpringEllipMat`, `massSpringEllipConstraint_le_zero_iff`, `massSpring_ellipsoidal_chanceConstraint_of_lmi`, `convexOn_massSpring_ellipLMIFeasibleSet` |

## Routine Formalization Notes

These minor notational or domain conventions in `ConvexSMPC.tex` do not affect the truth of the main theorems and are handled directly in Lean:

1. **Proposition 11 (`\label{prop:ellipLMI}`, Section 3.3)**: The proof in `ConvexSMPC.tex` (lines 1241–1244) writes `+\xi_\theta^\top S_\theta` instead of `-\xi_\theta^\top S_\theta` in the expanded `2 × 2` Schur-complement matrix. The two symmetric block matrices are congruent via `diag(1, -I)` and therefore have identical positive-semidefiniteness cones (`Papers.arxiv_0905_3447.ellipConstraintLMI_nonneg_iff_schur` in `ConcentrationAndExp.lean`).
2. **Section 4.2 Eq. `\eqref{eq:casestudy}`**: The displayed equation writes the integrand without the outer `\mathbb{E}[\cdot]` symbol, which is restored in Proposition 17 immediately below; moreover, the Gaussian formula `\sigma g(\mu / \sigma)` requires `\sigma = \|v + L\bar{\theta}\| > 0`. Both the strict positive-norm equivalence (`casestudy_icc_equiv_of_ne_zero`) and the continuous extension assigning `\max(\mu, 0)` at `\sigma = 0` (`iccFlatConstraintExt`, `casestudy_icc_equiv`) are proved in `IntegratedChance.lean`.

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_0905_3447'
```
