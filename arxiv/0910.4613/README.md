# Fading Cognitive Multiple-Access Channels With Confidential Messages (`arXiv:0910.4613v1`)

## Formalization Notes

The notes below record verified statement adjustments, scope clarifications, and source-display
notes for `arXiv:0910.4613v1` (*Fading Cognitive Multiple-Access Channels With Confidential
Messages*, Ruoheng Liu, Yingbin Liang, and H. Vincent Poor), together with the corresponding
Lean 4 counterexample and unit-consistent repair in
`Papers/arxiv_0910_4613/FadingOptimization.lean`.

---

### 1. Corollary 2, Equations (30)–(36) (`MAC_fading_v11.tex`, lines 662–715): Fading Channel Gain Scaling in $[s_1(\underline{h}, \underline{g}) - \phi(\underline{h}, \underline{g})]^+$, Complex-Channel Factor in $s_2(\underline{h}, \underline{g})$, Zero-Gain Limit Branches, and Multiplier Conditions

- **Source location**: Section IV, Corollary 2, Equations (30)–(36)
  (`MAC_fading_v11.tex`, lines 662–715; in particular Equations (31), (35), and (36) at lines
  672–677 and 699–714) in `arXiv:0910.4613v1`.
- **Statement in `arXiv:0910.4613v1`**:
  For a fading realization $(\underline{h}, \underline{g}) \in \mathcal{A}$ (where
  $\lvert h_1\rvert^2 / \nu > \lvert g_1\rvert^2 / \mu$) satisfying the threshold condition (30),
  $$\frac{\lambda_1^2 \lvert h_2\rvert^2 \ln 2}{\lambda_1 \lvert h_2\rvert^2 + \lambda_2 \lvert h_1\rvert^2}
    < \frac{\gamma_1(\mu \lvert h_1\rvert^2 - \nu \lvert g_1\rvert^2) - \mu \lvert h_1\rvert^2}{\mu \nu},$$
  Equation (31) states the optimal common-message power allocations as
  $$a^\star(\underline{h}, \underline{g})
    = \frac{\lambda_2^2 \lvert h_1\rvert^2}{(\lambda_1 \lvert h_2\rvert^2 + \lambda_2 \lvert h_1\rvert^2)^2}
      \left[s_1(\underline{h}, \underline{g}) - \phi(\underline{h}, \underline{g})\right]^+, \qquad
    p_2^\star(\underline{h}, \underline{g})
    = \frac{\lambda_1^2 \lvert h_2\rvert^2}{(\lambda_1 \lvert h_2\rvert^2 + \lambda_2 \lvert h_1\rvert^2)^2}
      \left[s_1(\underline{h}, \underline{g}) - \phi(\underline{h}, \underline{g})\right]^+,$$
  and confidential-message power allocation $b^\star(\underline{h}, \underline{g}) = (\min[s_2(\underline{h}, \underline{g}), \phi(\underline{h}, \underline{g})])^+$, where Equation (35) defines
  $$s_1(\underline{h}, \underline{g})
    = \frac{\lambda_1 \lvert h_2\rvert^2 + \lambda_2 \lvert h_1\rvert^2}{\lambda_1 \lambda_2 \ln 2} - \nu,$$
  $$s_2(\underline{h}, \underline{g})
    = \frac{1}{2}\left[\sqrt{\left(\frac{\mu}{\lvert g_1\rvert^2} - \frac{\nu}{\lvert h_1\rvert^2}\right)
      \left(\frac{\mu}{\lvert g_1\rvert^2} - \frac{\nu}{\lvert h_1\rvert^2} + \frac{2\gamma_1}{\lambda_1 \ln 2}\right)}
      - \left(\frac{\mu}{\lvert g_1\rvert^2} + \frac{\nu}{\lvert h_1\rvert^2}\right)\right],$$
  and $\phi(\underline{h}, \underline{g})$ is the positive root of the intersection quadratic with
  effective noise variances $\tilde{\nu} = \nu / \lvert h_1\rvert^2$ and
  $\tilde{\mu} = \mu / \lvert g_1\rvert^2$ and
  $\omega(\underline{h}, \underline{g}) = (\ln 2)\frac{\lambda_1^2 \lvert h_2\rvert^2}{\lambda_1 \lvert h_2\rvert^2 + \lambda_2 \lvert h_1\rvert^2}$,
  with $(\lambda_1, \lambda_2)$ chosen to satisfy the inequality constraints
  $\mathbb{E}[a(\underline{h}, \underline{g}) + b(\underline{h}, \underline{g})] \le P_1$ and
  $\mathbb{E}[p_2(\underline{h}, \underline{g})] \le P_2$ in Equation (36).
- **Note**:
  1. **Fading-gain scaling in Equation (31)**: In Corollary 1 (Equation (28)), the instantaneous
     common-message rate on $(\underline{h}, \underline{g}) \in \mathcal{A}$ is
     $$\log_2\left(1 + \frac{\chi(\underline{h}, \underline{g})}{b(\underline{h}, \underline{g})\lvert h_1\rvert^2 + \nu}\right), \qquad
       \chi(\underline{h}, \underline{g}) = \left(\sqrt{a(\underline{h}, \underline{g})}\lvert h_1\rvert + \sqrt{p_2(\underline{h}, \underline{g})}\lvert h_2\rvert\right)^2.$$
     Under the KKT alignment $p_2^\star = (\lambda_1 \lvert h_2\rvert / (\lambda_2 \lvert h_1\rvert))^2 a^\star$,
     stationarity with respect to $a$ and $p_2$ requires that the total received power at the
     destination equal $s_1(\underline{h}, \underline{g}) + \nu$:
     $$b^\star(\underline{h}, \underline{g}) \lvert h_1\rvert^2 + \nu + \chi^\star(\underline{h}, \underline{g})
       = \frac{\lambda_1 \lvert h_2\rvert^2 + \lambda_2 \lvert h_1\rvert^2}{\lambda_1 \lambda_2 \ln 2}
       = s_1(\underline{h}, \underline{g}) + \nu,$$
     so $\chi^\star(\underline{h}, \underline{g}) = \left[s_1(\underline{h}, \underline{g}) - \lvert h_1\rvert^2 \phi(\underline{h}, \underline{g})\right]^+$.
     Because $\phi(\underline{h}, \underline{g})$ in Equation (35) is expressed in units of User 1
     transmit power $b$ (using normalized noise variances $\nu / \lvert h_1\rvert^2$ and
     $\mu / \lvert g_1\rvert^2$), whereas $s_1(\underline{h}, \underline{g})$ in Equation (35) is
     scaled by $\lvert h_1\rvert^2$ into units of received destination power (subtracting $\nu$
     rather than $\nu / \lvert h_1\rvert^2$), the difference
     $s_1(\underline{h}, \underline{g}) - \phi(\underline{h}, \underline{g})$ in Equation (31) omits
     the factor $\lvert h_1\rvert^2$ multiplying $\phi(\underline{h}, \underline{g})$ whenever
     $\lvert h_1\rvert^2 \ne 1$. (When $b^\star = 0$ in Equations (33) and (34), or when
     $\lvert h_1\rvert^2 = 1$, no discrepancy arises in $a^\star$ and $p_2^\star$.)
  2. **Complex-channel factor in $s_2(\underline{h}, \underline{g})$ (Equation (35))**: In passing
     from the real scalar Gaussian subchannel rate $\frac{1}{2}\log_2(\cdots)$ of Theorem 3 to the
     proper complex fading rate $\log_2(\cdots)$ of Corollary 1, the factor $2$ is removed from
     $2 \ln 2$ in $s_1(\underline{h}, \underline{g})$ and $\omega(\underline{h}, \underline{g})$ in
     Equation (35), whereas $s_2(\underline{h}, \underline{g})$ in Equation (35) retains the real
     Gaussian term $\frac{2\gamma_1}{\lambda_1 \ln 2}$ from Equation (21) rather than
     $\frac{4\gamma_1}{\lambda_1 \ln 2}$, which is the root of the complex-channel marginal secrecy
     gain derivative
     $\frac{\gamma_1}{\ln 2}\left(\frac{1}{\nu/\lvert h_1\rvert^2 + s} - \frac{1}{\mu/\lvert g_1\rvert^2 + s}\right) - \lambda_1 = 0$.
  3. **Zero-gain continuous-limit branches ($\lvert g_1\rvert = 0$ and $\lvert h_2\rvert = 0$)**:
     Equation (35) divides by $\lvert g_1\rvert^2$ and by $\omega(\underline{h}, \underline{g})$
     (which vanishes whenever $\lvert h_2\rvert^2 = 0$). So that per-state optimality holds across
     every fading realization (including zero-gain boundary states), `fadingOptAlloc` adds the
     corresponding continuous-limit branches: when $\lvert h_2\rvert^2 = 0$ and
     $\lvert g_1\rvert^2 > 0$, `fadingPhiEff` evaluates the $\omega \to 0^+$ limit
     $\gamma_1(\mu / \lvert g_1\rvert^2 - \nu / \lvert h_1\rvert^2) - \mu / \lvert g_1\rvert^2$;
     when $\lvert g_1\rvert^2 = 0$ (handled by an explicit `‖s.2.1‖ ^ 2 = 0` branch in
     `fadingOptAlloc`), it uses the $\lvert g_1\rvert^2 \to 0^+$ limit
     $s_{2,0} = \gamma_1 / (\lambda_1 \ln 2) - \nu / \lvert h_1\rvert^2$, setting
     $(a^\star, b^\star, p_2^\star) = (0, (s_{2,0})^+, 0)$ when $\lvert h_2\rvert^2 = 0$ and using
     $\phi_0 = (\gamma_1 - 1) / \omega(\underline{h}, \underline{g}) - \nu / \lvert h_1\rvert^2$
     when $\lvert h_2\rvert^2 > 0$.
  4. **Positive equality-matching multipliers and sufficiency direction**: In
     `fadingOptAlloc_maximizes_weightedSumRate`, we explicitly require strictly positive multipliers
     $0 < \lambda_1$ and $0 < \lambda_2$ (required by the denominators in Equations (30)–(35)) and
     complementary-slackness equalities
     $\mathbb{E}[a^\star(\underline{h}, \underline{g}) + b^\star(\underline{h}, \underline{g})] = P_1$
     and $\mathbb{E}[p_2^\star(\underline{h}, \underline{g})] = P_2$ (replacing the `≤` inequalities
     of Equation (36), since strict slackness with positive multipliers leaves unused power that
     would increase the objective). The theorem proves global optimality given such a positive
     equality-matching multiplier pair $(\lambda_1, \lambda_2)$, rather than multiplier existence
     for arbitrary power budgets $(P_1, P_2) > 0$.
- **Lean 4 counterexample & amended theorem**:
  - Both the literal paper formulas (`fadingS2Paper`, `fadingOptAllocPaper`) and the unit-consistent
    amended formulas (`fadingS2`, `fadingPhiEff`, `fadingOptAlloc`, with
    $[s_1(\underline{h}, \underline{g}) - \lvert h_1\rvert^2 \phi(\underline{h}, \underline{g})]^+$
    in Equation (31), $\frac{4\gamma_1}{\lambda_1 \ln 2}$ in $s_2(\underline{h}, \underline{g})$,
    and the zero-gain continuous-limit branches) are formalized in
    `Papers/arxiv_0910_4613/FadingOptimization.lean`.
  - `Papers.arxiv_0910_4613.fadingOptAllocPaper_suboptimal_counterexample` exhibits a concrete
    fading state $(\underline{h}, \underline{g}) \in \mathcal{A}$ with $\lvert h_1\rvert^2 = 4$,
    $\lvert h_2\rvert^2 = 4$, $\lvert g_1\rvert^2 = 1$, $\nu = 4$, $\mu = 4$, $\gamma_1 = 4$, and
    $\lambda_1 = \lambda_2 = 1 / \ln 2$ satisfying condition (30), on which the per-state Lagrangian
    of Corollary 1 at `fadingOptAlloc` is strictly larger than at `fadingOptAllocPaper`.
  - `Papers.arxiv_0910_4613.fadingOptAlloc_maximizes_stateLagrangian` and
    `Papers.arxiv_0910_4613.fadingOptAlloc_maximizes_weightedSumRate` prove that the repaired
    allocation `fadingOptAlloc` globally maximizes the per-state Lagrangian over all nonnegative
    power triples and achieves the boundary of the ergodic secrecy capacity region
    $\mathcal{C}_s^{[\mathrm{F}]}$ for arbitrary fading-state measures `μState`.

---

### 2. Theorem 4, Equations (16)–(22) and Appendix D (`MAC_fading_v11.tex`, lines 494–547 and 1417–1418): Positive Multipliers, Complementary-Slackness Equality, and Sufficiency Direction

- **Source location**: Section III.C, Theorem 4, Equations (16)–(22) (`MAC_fading_v11.tex`, lines
  494–544) and Appendix D (`MAC_fading_v11.tex`, lines 1417–1418) in `arXiv:0910.4613v1`.
- **Statement in `arXiv:0910.4613v1`**:
  Equation (22) chooses $(\lambda_1, \lambda_2)$ to satisfy the inequality constraints
  $\sum_{j=1}^L (a_j + b_j) \le P_1$ and $\sum_{j=1}^L p_{2,j} \le P_2$, while Appendix D (line
  1417) states $\lambda_1 \ge 0$ and $\lambda_2 \ge 0$.
- **Note**:
  1. **Strict multiplier positivity**: Because Equations (16)–(21) and the Appendix D KKT ratio
     $\beta = \lambda_1 / \lambda_2$ (Equation (85)) divide by $\lambda_1$, $\lambda_2$, and
     $\lambda_1 + \lambda_2$, both `theorem4_optimal_power_allocation` and
     `theorem4_optimal_power_allocation_unique` (`Papers/arxiv_0910_4613/PowerAllocation.lean`)
     require $0 < \lambda_1$ and $0 < \lambda_2$.
  2. **Complementary-slackness equality**: Under strictly positive multipliers, an allocation with
     strict slackness ($\sum_{j=1}^L (a_j^\star + b_j^\star) < P_1$ or
     $\sum_{j=1}^L p_{2,j}^\star < P_2$) leaves unused transmit power that can strictly increase the
     common-message rate, violating optimality. Both Lean theorems therefore require
     complementary-slackness equalities $\sum_{j=1}^L (a_j^\star + b_j^\star) = P_1$ and
     $\sum_{j=1}^L p_{2,j}^\star = P_2$ in place of the `≤` inequalities in Equation (22).
  3. **Sufficiency-given-multipliers direction**: The formalized theorems prove global optimality
     and strict uniqueness of `optPowerAlloc` over `gaussianPowerSet` given positive
     equality-matching multipliers $(\lambda_1, \lambda_2)$, rather than proving existence of such
     multipliers for arbitrary power budgets $(P_1, P_2) > 0$.

---

### 3. Theorem 3 and Corollary 1 (`MAC_fading_v11.tex`, lines 434–468, 615–653, and 1052–1178): Single-Letter Differential-Entropy Scope, Superposition Law, and Finite-State Independent-I/Q Converse

- **Source location**: Section III.B, Theorem 3, Equations (13)–(14) (`MAC_fading_v11.tex`, lines
  434–465); Appendix C, Equations (68)–(78) (`MAC_fading_v11.tex`, lines 1052–1178); and Section IV,
  Corollary 1, Equations (28)–(29) (`MAC_fading_v11.tex`, lines 615–653) in `arXiv:0910.4613v1`.
- **Note**:
  1. **Theorem 3 single-letter differential-entropy scope and coupled superposition law**: Mirroring
     Appendix C, `theorem3_parallel_gaussian_achievability` and `theorem3_parallel_gaussian_converse`
     (`Papers/arxiv_0910_4613/GaussianChannel.lean`) establish the single-letter
     differential-entropy achievability and conditional-EPI weighted-sum-rate converse under
     explicit square-integrability (`MemLp`) and integrable conditional differential-entropy
     regularity assumptions, without defining continuous-alphabet operational Gaussian block codes.
     In Appendix C (Equation (68), lines 1061–1064), the achievability input is written with
     $Q_j = \text{constant}$ and $X_{1,j} = \sqrt{\alpha_j p_{1,j} / p_{2,j}} X_{2,j} + X'_{1,j}$,
     which divides by $p_{2,j}$ when $p_{2,j} = 0$ and would leave $Q_j$ uncoupled from the common
     signal when $p_{2,j} = 0$. The formalization instead uses `gaussianSuperpositionQX₂` and
     `gaussianSuperpositionKernel` (`Papers/arxiv_0910_4613/GaussianConverse.lean`), with
     $Q_j \sim \mathcal{N}(0, 1)$, $X_{2,j} = \sqrt{p_{2,j}} Q_j$, and
     $X_{1,j} \mid (Q_j, X_{2,j}) \sim \mathcal{N}(\sqrt{a_j} Q_j, b_j)$, avoiding any $p_{2,j} = 0$
     singularity and achieving the exact Equation (13) rates uniformly for all
     $(a_j, b_j, p_{2,j}) \ge 0$.
  2. **Corollary 1 finite-state, independent-I/Q converse scope**: While
     `fadingSecrecyCapacityRegion` and `fadingPowerSet` (`Papers/arxiv_0910_4613/FadingChannel.lean`)
     are defined for arbitrary fading-state measures `μState` (including continuous Rayleigh fading
     `rayleighComplexFadingMeasure`, with full-region monotonicity in $\sigma_1, \sigma_2$ and
     antitonicity in $\sigma_3$), the Section IV Theorem 3 ↔ Corollary 1 achievability and converse
     bridge (`corollary1_finite_state_fading_achievability`,
     `corollary1_finite_state_fading_converse`, `corollary1_finite_state_fading_converse_symm` in
     `Papers/arxiv_0910_4613/FadingBridge.lean`) is proved for finite-state fading measures
     (`finiteFadingMeasure w s`) without continuous-alphabet ergodic operational block codes, and
     the converse models each complex fading state via two independent real I/Q coordinate inputs
     (`c : Fin 2`, allowing asymmetric I/Q power splits) rather than arbitrarily I/Q-correlated 2D
     complex inputs.

---

### 4. Section V, Equation (37) (`MAC_fading_v11.tex`, lines 758–762): Commented-Out Subtraction Sign in Asynchronous Secrecy-Rate Display

- **Source location**: Section V, Equation (37) (`MAC_fading_v11.tex`, lines 758–762) in
  `arXiv:0910.4613v1`.
- **Statement in `arXiv:0910.4613v1`**:
  Line 761 comments out `\quad \qquad -\left.`, leaving the printed display of the $R_1$
  inequality in Equation (37) without the minus sign between
  $\frac{1}{2}\log(1 + b_j/\nu_j)$ and $\frac{1}{2}\log(1 + b_j/\mu_j)$.
- **Note**:
  By contrast with Equation (13) (`MAC_fading_v11.tex`, lines 444–448), where the confidential-message
  rate bound is $\sum_{j \in \mathcal{A}} [\frac{1}{2}\log(1 + b_j/\nu_j) - \frac{1}{2}\log(1 + b_j/\mu_j)]$,
  asynchronous common-message transmission affects only the coherent-combining $R_0$ bound (removing
  the $2\sqrt{a_j p_{2,j}}$ cross-term in $R_0$), not the private confidential-message bound $R_1$.
  In `Papers/arxiv_0910_4613/GaussianChannel.lean`, `asyncGaussianSecrecyRegion` uses
  `totalConfRate ν μ p` (with the intended subtraction) so
  `asyncGaussianSecrecyRegion_subset_gaussianSecrecyCapacityRegion` holds cleanly as stated in
  Section V and Figure 3.

## Source & Attribution

- **Title**: *Fading Cognitive Multiple-Access Channels With Confidential Messages*
- **Author(s)**: Ruoheng Liu, Yingbin Liang, H. Vincent Poor
- **Copyright**: Copyright © 2009 Ruoheng Liu, Yingbin Liang, H. Vincent Poor (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0910.4613 (`arXiv:0910.4613v1`); arXiv cs.IT (2009)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope & Verification Summary

This package formalizes the theorems, corollaries, channel constructions, and appendix proofs of
Ruoheng Liu, Yingbin Liang, and H. Vincent Poor, *"Fading Cognitive Multiple-Access Channels With
Confidential Messages"* (`arXiv:0910.4613v1`), inside `namespace Papers.arxiv_0910_4613` solely
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external
megatheorems.

All six main results (Theorems 1–4 and Corollaries 1–2) are formalized: full operational block-code
characterizations for Theorems 1–2, the coupled 1D EPI single-letter differential-entropy converse
and Gaussian superposition achievability for Theorem 3, global optimality and strict uniqueness
given positive equality-matching multipliers for Theorem 4, finite-state Theorem 3 ↔ Corollary 1
asymmetric- and symmetric-I/Q converse and coherent complex Gaussian achievability alongside
arbitrary-measure ergodic region definitions and full-region Rayleigh monotonicity in
$\sigma_1, \sigma_2, \sigma_3$, and both the literal paper power-allocation expressions of
Corollary 2 (Equations (31) and (35)) and their unit-consistent amended forms with zero-gain limit
branches, concrete counterexample witness, and global optimality proofs (see
`## Formalization Notes`).

---

## Section-to-Module Mapping

| Paper Section | Content | Lean 4 Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section II.A–II.B & Appendix A | Discrete memoryless $L$-subchannel parallel CMAC-CM model (Eqs. 1–2), single-letter **Theorem 1** (Eq. 3), deterministic $Q_j = f_j(U_j)$ reduction, Appendix A single-letter embedding (Eqs. 38–41), and multi-letter converse building blocks (Fano's inequality, Csiszár's sum identity from Csiszár–Körner 1978 Lemma 7, chain rule, uniform time-sharing; Eqs. 42–55) | `Papers/arxiv_0910_4613/ParallelChannel.lean` | `parallelCMACChannel`, `secrecyLeakageRate`, `subchannelJointPMF`, `subchannelJointMeasure`, `parallelSecrecyCapacityRegion`, `parallelSecrecyCapacityRegionDetQ_eq`, `liangPoorParallelRegion`, `csiszar_sum_identity`, `converse_secrecy_rate_bound`, `converse_common_rate_step`, `converse_time_sharing_bound` |
| Section II.C & Appendix B | Conditionally degraded parallel CMAC-CM ($j \in \mathcal{A}$ vs. $j \in \bar{\mathcal{A}}$, Eqs. 4–6), single-letter **Theorem 2** (Eq. 7), Appendix B Markov chain conditional-independence lemmas (Eqs. 56–67), equality $\mathcal{C}_s^{[\mathrm{D}]} = \mathcal{C}_s^{[\mathrm{P}]}$, and non-degenerate `Bool` witness | `Papers/arxiv_0910_4613/DegradedChannel.lean` | `destChannel`, `user2Channel`, `IsCondDegradedUser2`, `IsCondDegradedDest`, `parallelCMACChannel_apply_of_condDegraded`, `degradedSecrecyCapacityRegion`, `degradedSecrecyCapacityRegion_eq_parallelSecrecyCapacityRegion`, `exists_bool_degraded_cmac_pos_rates` |
| Sections II.B–II.C | Two-stage Carathéodory cardinality reduction and closedness of the single-letter parallel and degraded secrecy capacity regions (standard Lean axioms) | `Papers/arxiv_0910_4613/ParallelClosure.lean` | `isClosed_parallelSecrecyCapacityRegion`, `isClosed_degradedSecrecyCapacityRegion` |
| Sections II.B–II.C & Appendices A–B | Operational block-code parallel CMAC-CM channel adapter and operational secrecy region, product-distribution embedding into `cmacSingleLetterRegion`, and Theorem 1 operational achievability via `InformationTheory.liangPoor_cmac_achievability` (standard Lean axioms) | `Papers/arxiv_0910_4613/ParallelOperational.lean` | `parallelCMACDiscreteChannel`, `parallelOperationalSecrecyRegion`, `isClosed_parallelOperationalSecrecyRegion`, `parallelSecrecyCapacityRegion_subset_cmacSingleLetterRegion`, `parallelSecrecyCapacityRegion_subset_operational`, `closure_parallelSecrecyCapacityRegion_subset_operational` |
| Sections II.B–II.C & Appendices A–B | Full multi-letter operational converse (standard Lean axioms), exact operational characterizations of **Theorem 1** and **Theorem 2**, and operational non-vacuity witness | `Papers/arxiv_0910_4613/ParallelOperationalConverse.lean` | `parallelOperationalSecrecyRegion_subset_parallelSecrecyCapacityRegion`, `parallelOperationalSecrecyRegion_eq_parallelSecrecyCapacityRegion`, `parallelOperationalSecrecyRegion_subset_degradedSecrecyCapacityRegion`, `parallelOperationalSecrecyRegion_eq_degradedSecrecyCapacityRegion`, `log_two_pair_mem_parallelOperational_witness` |
| Section III.B & Appendix C | Coupled `(μQX₂, κ₁)` joint/sum laws, conditional variance and conditional differential entropy, 1D Entropy Power Inequality converse bounds (Eqs. 76–77), and Gaussian superposition kernel API | `Papers/arxiv_0910_4613/GaussianConverse.lean` | `jointLaw`, `sumLaw`, `condVar`, `condDiffEntropy`, `condDiffEntropy_epi_bound`, `converse_fav_coupled_bound`, `converse_unfav_subchannel_bound`, `gaussianSuperpositionQX₂`, `gaussianSuperpositionKernel` |
| Section III.A–III.B, Appendix C & Section V | Parallel Gaussian CMAC-CM marginal output laws (Eq. 9), physically degraded same-marginals channel (Eqs. 11–12), power constraint set $\mathcal{P}$ (Eq. 14), **Theorem 3** (Eq. 13) coupled converse (Eqs. 69–78), Gaussian achievability (Eq. 68), and non-vacuity witness, plus Section V asynchronous rate region (Eq. 37) and $L = 10$ benchmark channel | `Papers/arxiv_0910_4613/GaussianChannel.lean` | `gaussianFavSet`, `gaussianUnfavSet`, `degraded_same_marginals`, `gaussianPowerSet`, `gaussianSecrecyCapacityRegion`, `theorem3_parallel_gaussian_converse`, `theorem3_parallel_gaussian_achievability`, `exists_theorem3_coupled_witness`, `asyncGaussianSecrecyRegion`, `benchmarkNu`, `benchmarkMu` |
| Section III.C & Appendix D | Boundary weighted sum-rate optimization problem (Eq. 15), **Theorem 4** (Eqs. 16–22) closed-form power allocation, Appendix D Lagrangian, KKT multiplier ratio reduction, integral representations (Eqs. 80–107), global optimality, strict uniqueness, and non-vacuity witness | `Papers/arxiv_0910_4613/PowerAllocation.lean` | `optBeta`, `optOmega`, `optS1`, `optS2`, `optPhi`, `optThreshold`, `optSubchannelAlloc`, `optPowerAlloc`, `theorem4_optimal_power_allocation`, `theorem4_optimal_power_allocation_unique`, `exists_theorem4_nonvacuous_witness` |
| Section IV & Section V | Complex fading CMAC-CM model (Eq. 23), favorable fading state set $\mathcal{A}$ (Eq. 27), average power constraint set $\mathcal{P}$ (Eq. 26), **Corollary 1** (Eqs. 28–29), coherent phase alignment and complex AWGN mutual-information identities, and Section V Rayleigh fading comparative statics & full-region ergodic monotonicity in $(\sigma_1, \sigma_2, \sigma_3)$ | `Papers/arxiv_0910_4613/FadingChannel.lean` | `FadingState`, `fadingDestOutputLaw`, `fadingEavesOutputLaw`, `fadingFavSet`, `fadingPowerSet`, `fadingChi`, `fadingInstSecrecyRate`, `fadingInstCommonRate`, `fadingSecrecyCapacityRegion`, `fadingAlignPhase`, `toReal_channelMutualInfo_coherent_superposition_eq`, `rayleighComplexFadingMeasure`, `rayleighComplexFading_capacityRegion_mono_sigma1`, `rayleighComplexFading_capacityRegion_mono_sigma2`, `rayleighComplexFading_capacityRegion_anti_sigma3` |
| Section IV | **Corollary 2** (Eqs. 30–36) literal and repaired power allocations, counterexample witness (see `## Formalization Notes`), global per-state Lagrangian and ergodic weighted sum-rate optimality, and concrete 2-state witness | `Papers/arxiv_0910_4613/FadingOptimization.lean` | `fadingS1`, `fadingOmega`, `fadingPhi`, `fadingPhiEff`, `fadingS2Paper`, `fadingS2`, `fadingOptAllocPaper`, `fadingOptAlloc`, `fadingOptAllocPaper_suboptimal_counterexample`, `fadingOptAlloc_maximizes_stateLagrangian`, `fadingOptAlloc_maximizes_weightedSumRate`, `exists_fadingOptAlloc_maximizes_weightedSumRate_witness` |
| Section IV | Finite-state fading measures, real I/Q coordinate reductions, and per-coordinate coupled converse bound ($\lvert g_1\rvert \ne 0$ and $\lvert g_1\rvert = 0$) | `Papers/arxiv_0910_4613/FadingConverse.lean` | `finiteFadingMeasure`, `fadingEffDestNoise`, `fadingEffEavesNoise`, `fadingCoordWeightedMI`, `fading_coord_converse_bound` |
| Section IV | Paired real I/Q coordinate combining bound via `fadingOptAlloc_maximizes_stateLagrangian` | `Papers/arxiv_0910_4613/FadingPairBound.lean` | `fading_pair_coord_bound` |
| Section IV | Finite-state **Theorem 3 ↔ Corollary 1** bridge: general asymmetric- and symmetric-I/Q coupled fading converse, coherent complex Gaussian achievability, and concrete 2-state witnesses | `Papers/arxiv_0910_4613/FadingBridge.lean` | `corollary1_finite_state_fading_converse`, `corollary1_finite_state_fading_converse_symm`, `corollary1_finite_state_fading_achievability`, `exists_corollary1_finite_state_witness`, `exists_corollary1_asymmetric_iq_witness` |

---

## Axioms

All declarations in `Papers.arxiv_0910_4613` depend solely on standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external megatheorems.
