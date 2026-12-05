# Quantitative Stability Estimate for an Optimization Problem Under Constraints (`arXiv:0903.2826v1`)

Lean 4 formalization of Hichem Hajaiej's paper on ball maximizers and quantitative $L^p$ stability
for constrained radially decreasing integral functionals, verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry` declarations.

## Formalization Notes

The notes below record one statement discrepancy and two intermediate proof-step notes identified
while formalizing Hichem Hajaiej, *Quantitative stability estimate for an optimization problem under
constraints* (`arXiv:0903.2826v1`, compiled source `main.tex`), along
with their compiling Lean 4 counterexamples in `Papers/arxiv_0903_2826/Errata.lean` and the
corresponding amended statements in `Papers/arxiv_0903_2826/MainTheorems.lean`.

### 1. Corollary 2 (Eq. (12), `main.tex` lines 183–191): Global vs. Local Radial Slope Condition

- **Compiled source statement (`arXiv:0903.2826v1`, `main.tex` lines 79, 183–186)**:
  Under the standing domain assumption $F : \mathbb{R}^+ \times \mathbb{R}^+ \to \mathbb{R}^+$
  ($\mathbb{R}^+ = [0, \infty)$) and the hypotheses of Theorem 1, Corollary 2
  assumes the existence of $\lambda > 0$ such that, whenever $0 < r_1 < r_2$,
  $$F(r_1, a) \ge F(r_2, a) + \lambda(r_2 - r_1).$$
- **Note**:
  No nonnegative real-valued function $F : [0, \infty) \times [0, \infty) \to [0, \infty)$ can
  satisfy $F(r_1, a) \ge F(r_2, a) + \lambda(r_2 - r_1)$ for all $0 < r_1 < r_2$ when $\lambda > 0$:
  fixing $r_1 = 1$ and evaluating at $r_2 = 1 + (F(1, a) + 1) / \lambda > 1$ yields
  $F(1, a) \ge F(r_2, a) + F(1, a) + 1 \ge F(1, a) + 1$, a contradiction. Thus the literal
  hypothesis conjunction of Corollary 2 is unsatisfiable.
- **Lean counterexamples (`Papers/arxiv_0903_2826/Errata.lean`)**:
  - `Papers.arxiv_0903_2826.not_exists_global_linear_decay_of_nonneg`
  - `Papers.arxiv_0903_2826.cor_quant_literal_hypotheses_inconsistent`
- **Amended statement (`Papers/arxiv_0903_2826/MainTheorems.lean`)**:
  Restricting the slope condition Eq. (12) to radii inside the level-set ball radius
  $R = (a^p |B(0, 1)|)^{-1/n}$ (i.e., $0 < r_1 < r_2 < R$, or $0 < r_1 < r_2 < R_1$ for any
  $R_1 \ge R$) makes the hypotheses jointly satisfiable on genuine radially decreasing integrands
  while preserving the exact conclusion Eq. (13) with an explicit dimensional constant
  $C(n, p, a) > 0$ depending only on $n$, $p$, and $a$:
  - `Papers.arxiv_0903_2826.hardyLittlewood_quantitative_stability`
  - `Papers.arxiv_0903_2826.hardyLittlewood_quantitative_stability_of_Ioo`
  - Concrete non-vacuity instantiations:
    `Papers.arxiv_0903_2826.expIntegrand_maximizer_and_stability` and
    `Papers.arxiv_0903_2826.nlsIntegrand_exp_maximizer_and_stability`.

### 2. Theorem 1, Step 2 (`main.tex` lines 151–155): Star-Shaped Set Volume Under $\int_{\mathbb{R}^n} u^p \le 1$

- **Compiled source step (`arXiv:0903.2826v1`, `main.tex` lines 84, 151–155)**:
  The constraint set $X$ is defined with the inequality $\int_{\mathbb{R}^n} u^p \le 1$, whereas
  Step 2 of the proof of Theorem 1 writes $|G| = \frac{1}{a^p}\int_{\mathbb{R}^n} u^p = |E|$ and
  deduces $|E \setminus G| = |G \setminus E|$.
- **Proof-step note**:
  When $u \in X$ has strict inequality $\int_{\mathbb{R}^n} u^p < 1$ (for instance $u = 0 \in X$
  with $F(r, s) = e^{-r} s^p$), one has $|G| = 0 < a^{-p} = |E|$ and
  $|E \setminus G| \neq |G \setminus E|$. In addition, for general $u \in X$ without a second-moment
  bound, $G \setminus E$ need not have finite quadratic moment for Brenier transport on
  $\mathbb{R}^n$. The statement of Theorem 1 itself remains valid without modification.
- **Lean counterexample & unconditional resolution**:
  - Counterexample to $|G| = |E|$ on $X$:
    `Papers.arxiv_0903_2826.starSet_volume_ne_levelSet_of_zero_mem`
    (`Papers/arxiv_0903_2826/Errata.lean`).
  - Brenier transport step when $|G| = |E|$ and $G \setminus E$ is bounded:
    `Papers.arxiv_0903_2826.exists_brenier_sdiff_transport`
    (`Papers/arxiv_0903_2826/MainTheorems.lean`).
  - Unconditional Step 2 proof for all $u \in X$:
    `Papers.arxiv_0903_2826.radialEnergyFunctional_rearrangement_le_maximizer`
    (`Papers/arxiv_0903_2826/MainTheorems.lean`).

### 3. Corollary 2, Step 2 (`main.tex` lines 239–255): Concavity Direction and Vanishing Inner-Ray Mass

- **Compiled source step (`arXiv:0903.2826v1`, `main.tex` lines 239–255)**:
  In Step 2 of Corollary 2, the proof bounds $r - (r^n - n \tau_2(\nu) / a^p)^{1/n}$ from below by
  $\frac{\tau_2(\nu)}{a^p}(r^n - n \tau_2(\nu) / a^p)^{(1/n) - 1}$, evaluates at $r = \kappa(\nu)$
  to obtain $\tau_2(\nu)^2 \tau_1(\nu)^{(1/n) - 1}$, and applies Cauchy–Schwarz to bound
  $\int_{S^{n-1}} \tau_2(\nu)\,d\sigma(\nu)$ in terms of
  $\sqrt{\int_{S^{n-1}} \tau_1(\nu)^{1 - (1/n)}\,d\sigma(\nu)}$.
- **Proof-step note**:
  For $n \ge 2$, $x \mapsto x^{1/n}$ is strictly concave on $(0, \infty)$, so its tangent slope at
  the left endpoint $r^n - n \tau_2 / a^p$ gives an upper bound rather than a lower bound; moreover,
  an admissible unit-mass annulus indicator in $X$ ($n = 2$, $a = 1$, $p = 1$) satisfies
  $\tau_1(\nu) = 0$ and $\tau_2(\nu) = (2\pi)^{-1} > 0$ on every ray, making
  $\int_{S^1} \tau_1(\nu)^{1 - 1/2}\,d\sigma(\nu) = 0$ while
  $\int_{S^1} \tau_2(\nu)\,d\sigma(\nu) = 1$.
- **Lean counterexamples & resolution**:
  - Pointwise concavity counterexample ($n = 2$, $r = 2$, $\tau_2 = 3/2$):
    `Papers.arxiv_0903_2826.cor_quant_step2_concavity_counterexample`
    (`Papers/arxiv_0903_2826/Errata.lean`).
  - Admissible unit-mass annulus witness in $L^1(\mathbb{R}^2)$:
    `Papers.arxiv_0903_2826.cor_quant_step2_ray_integral_counterexample`
    (`Papers/arxiv_0903_2826/Errata.lean`).
  - Direct ball-shell proof of the quantitative $L^p$ stability estimate avoiding this intermediate
    step: `Papers.arxiv_0903_2826.hardyLittlewood_quantitative_stability`
    (`Papers/arxiv_0903_2826/MainTheorems.lean`).

## Source & Attribution

- **Title**: *Quantitative stability estimate for an optimization problem under constraints*
  (listed on arXiv as *Quantitative Stability Estimate of the Hardy-Littlewood Functional Under
  Constraints*)
- **Author**: Hichem Hajaiej (`H. Hajaiej`)
- **Copyright**: Copyright © 2009 Hichem Hajaiej (retained under CC BY 3.0)
- **Source**: https://arxiv.org/abs/0903.2826 — formalized version `arXiv:0903.2826v1` (submitted
  2009-03-16; `arXiv math.OC`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`) —
  https://creativecommons.org/licenses/by/3.0/ (full legal code:
  https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: The original work is provided "as is", without warranties or
  conditions of any kind, as set forth in Sections 5–6 of CC BY 3.0
  (https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_0903_2826/` (and
  umbrella `Papers/arxiv_0903_2826.lean`), together with `README.md`, constitute an
  AI-generated formalization adapted from `arXiv:0903.2826v1` by translating its mathematical
  definitions, theorems, and proofs into Lean 4 (including a localized slope hypothesis repair for
  Corollary 2 documented in `## Formalization Notes`). No endorsement by or affiliation with the
  original author is implied.

## Mathematical Overview & Scope

Motivated by standing waves of the nonlinear Schrödinger equation with spatially inhomogeneous
optical refractive index (Eq. (1)), the paper considers integrands
$F : [0, \infty) \times [0, \infty) \to [0, \infty)$ satisfying:

- **`(H1)` (`Papers.arxiv_0903_2826.IsDecreasingCaratheodory`)**: $F(r, s) \ge 0$ for
  $r, s \ge 0$, $r \mapsto F(r, s)$ is non-increasing on $[0, \infty)$ for every $s \ge 0$, and
  $s \mapsto F(r, s)$ is continuous on $[0, \infty)$ for Lebesgue-a.e. $r \ge 0$.
- **`(H2)` (`Papers.arxiv_0903_2826.HasRadialDomination`)**: $F(r, s) \le \alpha(r)\beta(s)$ for
  a.e. $r \ge 0$ and all $s \ge 0$, where $\alpha \in L^1((0, \infty), r^{n-1}\,dr)$ and
  $\beta : \mathbb{R} \to [0, \infty)$ is locally bounded.

On the convex constraint set (`Papers.arxiv_0903_2826.radialConstraintSet`)
$$X = \left\{u \in L^p(\mathbb{R}^n) : 0 \le u \le a \text{ a.e.},\ \int_{\mathbb{R}^n} u^p \le 1\right\} \quad (n \ge 1,\ a > 0,\ p \ge 1),$$
the functional $\mathcal{F}(u) = \int_{\mathbb{R}^n} F(\|x\|, u(x))\,dx$
(`Papers.arxiv_0903_2826.radialEnergyFunctional`) is well-defined, finite, and nonnegative.

All compiled definitions, theorems, corollaries, mass-transportation steps, and motivating examples
in `arXiv:0903.2826v1` are formalized under standard Lean axioms (importing zero external
axiomatized pillars and assuming zero unproven conjectures):

1. **Theorem 1 — Existence and uniqueness of the centered ball maximizer**:
   Assuming $t > 0$ is such that $E = \{x \in \mathbb{R}^n : F(\|x\|, a) > t\}$ satisfies
   $a^p |E| = 1$, and $F(r, \lambda a) \le \lambda^p F(r, a)$ for a.e. $r \ge 0$ and all
   $\lambda \in [0, 1]$ (Eq. (2)), the indicator $w = a\,1_E$ belongs to $X$ and maximizes
   $\mathcal{F}$ on $X$ (`Papers.arxiv_0903_2826.radialLevelMaximizer_isMaxOn`). When
   $r \mapsto F(r, a)$ is strictly decreasing on $[0, \infty)$, $w = a\,1_E$ is the unique maximizer
   in $L^p(\mathbb{R}^n)$ (`Papers.arxiv_0903_2826.radialLevelMaximizer_unique_of_strictAntiOn`);
   in fact uniqueness holds even without strict monotonicity
   (`Papers.arxiv_0903_2826.radialLevelMaximizer_unique`).
2. **Corollary 2 — Quantitative $L^p$ stability**:
   In `arXiv:0903.2826v1`, Eq. (12) states $F(r_1, a) \ge F(r_2, a) + \lambda(r_2 - r_1)$
   for all $0 < r_1 < r_2$ ($\lambda > 0$), which cannot hold on $(0, \infty)$ for a nonnegative
   real-valued function $F \ge 0$ (see `## Formalization Notes`). Restricting $0 < r_1 < r_2 < R$,
   where $R = (a^p |B(0, 1)|)^{-1/n}$ is the radius of $E$, yields the quantitative stability bound
   (Eq. (13))
   $$\int_{\mathbb{R}^n} |u(x) - w(x)|^p\,dx \le C(n, p, a)\sqrt{\frac{\mathcal{F}(w) - \mathcal{F}(u)}{\lambda}}$$
   for every $u \in X$ with an explicit constant $C(n, p, a) > 0$ depending only on $n$, $p$, and
   $a$ (`Papers.arxiv_0903_2826.hardyLittlewood_quantitative_stability`,
   `Papers.arxiv_0903_2826.hardyLittlewood_quantitative_stability_of_Ioo`).
3. **Concrete instantiations**: Both Theorem 1 and the amended Corollary 2 are instantiated on
   $F(r, s) = e^{-r} s^p$ (`Papers.arxiv_0903_2826.expIntegrand_maximizer_and_stability`) and on
   the nonlinear Schrödinger optical refraction integrand $F(r, s) = e^{-r} s^2 + e^{-2r} s^d$
   ($d > 2$, $p = 2$; `Papers.arxiv_0903_2826.nlsIntegrand_exp_maximizer_and_stability`).

## Module Mapping

| Paper content (`main.tex`, `arXiv:0903.2826v1`) | Lean module | Key declarations (in `Papers.arxiv_0903_2826`) |
|:--- |:--- |:--- |
| Standing hypotheses `(H1)`, `(H2)`, convex set $X$, functional $\mathcal{F}$, Carathéodory measurability & integrability, Eq. (2), ball level set $E$ and $w = a\,1_E$ | `Papers/arxiv_0903_2826/Defs.lean` | `IsDecreasingCaratheodory`, `HasRadialDomination`, `radialConstraintSet`, `convex_radialConstraintSet`, `radialEnergyFunctional`, `aestronglyMeasurable_caratheodory_comp`, `integrable_of_mem_radialConstraintSet`, `radialLevelSet`, `radialLevelBallRadius`, `ball_subset_radialLevelSet_subset_closedBall`, `radialLevelMaximizer` |
| Proof of Theorem 1, Step 1: ray mass, star-shaped radius $\kappa(\nu)$ (Eq. (4)), star-shaped set $G$, auxiliary $v = a\,1_G$, 1D monotone ray transport $T_\nu$, Eq. (5), Eq. (6), Eq. (7), and ray-level equality | `Papers/arxiv_0903_2826/RadialTransport.lean` | `rayMass`, `starRadius`, `starSet`, `radialRearrangement`, `rayMonotoneMap`, `rayMonotoneMap_le_self`, `measurePreserving_rayMonotoneMap`, `lintegral_rayMonotoneMap_pushforward`, `radialEnergyFunctional_le_radialRearrangement`, `ae_eq_indicator_of_radialEnergyFunctional_eq_radialRearrangement` |
| Proof of Theorem 1, Step 2 (Eq. (8)–Eq. (11)), Theorem 1, amended Corollary 2 (Eq. (12)–Eq. (13)), and Eq. (1) examples | `Papers/arxiv_0903_2826/MainTheorems.lean` | `exists_brenier_sdiff_transport`, `radialEnergyFunctional_rearrangement_le_maximizer`, `radialLevelMaximizer_isMaxOn`, `radialLevelMaximizer_unique_of_strictAntiOn`, `radialLevelMaximizer_unique`, `radialStabilityConst`, `hardyLittlewood_quantitative_stability`, `expIntegrand_maximizer_and_stability`, `nlsIntegrand_exp_maximizer_and_stability` |
| Formal counterexamples for the Corollary 2 global slope discrepancy (Eq. (12)) and intermediate proof-step notes (Theorem 1 Step 2 and Corollary 2 Step 2 preceding Eq. (17)) | `Papers/arxiv_0903_2826/Errata.lean` | `not_exists_global_linear_decay_of_nonneg`, `cor_quant_literal_hypotheses_inconsistent`, `starSet_volume_ne_levelSet_of_zero_mem`, `cor_quant_step2_concavity_counterexample`, `cor_quant_step2_ray_integral_counterexample` |
