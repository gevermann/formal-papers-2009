# Maximum Entropy on Compact Groups (`arXiv:0901.0015`)

Formalization in Lean 4 of Peter Harremoës, *"Maximum Entropy on Compact Groups"*, from the
compiled LaTeX source `compgr6.tex` (staged
2009-03-29 revision; *Entropy* 2009, 11(2), 222–237).

## Source & Attribution

- **Title**: *Maximum Entropy on Compact Groups*
- **Author(s)**: Peter Harremoës
- **Copyright**: Copyright © 2009 Peter Harremoës (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0901.0015 (`arXiv:0901.0015`, staged 2009-03-29 revision); DOI: https://doi.org/10.3390/e11020222; Entropy 2009, 11(2), 222–237
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All declarations are isolated inside `namespace Papers.arxiv_0901_0015`
  and re-exported through [`Papers/arxiv_0901_0015.lean`](Papers/arxiv_0901_0015/).
- **Compiled source coverage**: Covers all mathematical definitions, examples, lemmas,
  propositions, theorems, and corollaries in Sections 1–6 of `compgr6.tex` (`L1-969`, stopping at
  `\end{document}`). Section 7 (*Discussion*, `compgr6.tex:970-1005`) consists of informal remarks
  with no mathematical definitions or theorems.
- **Statement clarifications & direct proofs**: Verified compiled-source discrepancies,
  counterexamples, and repaired statements are documented in
  [Formalization Notes](#formalization-notes). In particular, the cited external Markov chain lemma
  (Theorem 15, `compgr6.tex:688-694`) fails both literally and in typo-repaired form; all
  compact-group convergence results in Sections 5 and 6 (Theorem 17, Corollaries 18–21, Lemma 22,
  Proposition 23, Theorem 24, and Corollaries 25–26) are proved unconditionally under standard Lean
  axioms via `L²(U)` contraction, equicontinuity, Arzelà–Ascoli, and closed stabilizers without
  invoking Theorem 15.

## Section-to-Module Map

| Source section (`compgr6.tex`) | Lean module | Key formalized results |
| :--- | :--- | :--- |
| Sec. 2 (Example 3, Theorem 4, Lemma 5 / Eq. (1), Theorem 6; `L159-324`) | [`Distortion.lean`](Papers/arxiv_0901_0015/Distortion.lean) | `IsContinuousDistortion`, `IsRightInvariantDistortion`, `so2Distortion`, `topologicalSpace_eq_generateFrom_distortionBall`, `polishSpace_of_isContinuousDistortion`, `lemmaUnif_repaired`, `lemmaUnif_literal_counterexample`, `distortionOT`, `exists_distortionOT_triangle_substitute`, `isOpen_probabilityMeasure_iff_distortionOT`, `distortionOT_le_dMax_mul_half_tvDist` |
| Sec. 1 & 3 (Examples 1–2, Definition 7, Example 8 / Eq. (2), Theorem 9, Example 10, Eq. (3); `L107-120`, `L325-435`) | [`Haar.lean`](Papers/arxiv_0901_0015/Haar.lean) | `dieRotGroup` (`card_dieRotGroup = 24`, `eq_uniformFin6Measure_of_dieRotInvariant`), `so2EquivAddCircle`, `IsHaarProb`, `mconvPow`, `thm1_tfae`, `klDiv_subgroupHaarProbMeasure_of_finiteIndex` (Eq. (3)), `fourierProbMeasure`, `klDiv_fourierProbMeasure_eq`, `fourier_quad_integral_eq`, `toReal_klDiv_fourierProbMeasure_le`, `abs_toReal_klDiv_fourierProbMeasure_sub_le` |
| Sec. 4 (`L436-464`, `L574-575`) | [`RateDistortion.lean`](Papers/arxiv_0901_0015/RateDistortion.lean) | `rateDistortion`, `rateDistortionLe`, `rateDistortionConj`, `dCrit`, `rateDistortion_convex`, `rateDistortionLe_le_log_card`, `rateDistortion_dCrit_eq_zero`, `rateDistortion_le_log_card_of_le_dCrit` |
| Sec. 4 (`L471-511`, `L798`) | [`GibbsDistortion.lean`](Papers/arxiv_0901_0015/GibbsDistortion.lean) | `partitionFun`, `gibbsMeasure`, `gibbsDistortion`, `klDiv_gibbsMeasure_haarProbMeasure`, `hasDerivAt_partitionFun`, `hasDerivAt_gibbsDistortion`, `strictMono_gibbsDistortion`, `range_gibbsDistortion`, `distortionOT_gibbsMeasure_dirac_one_le` |
| Sec. 4 (Theorem 11, Eq. (4); `L458-526`) | [`RateDistortionComparison.lean`](Papers/arxiv_0901_0015/RateDistortionComparison.lean) | `rateDistortion_le_haarProbMeasure`, `rateDistortion_haarProbMeasure_le_add_klDiv` (Eq. (4)), `rateDistortion_haarProbMeasure_gibbsDistortion`, `rateDistortionConj_haarProbMeasure`, `rateDistortion_haarProbMeasure_eq_iSup` |
| Sec. 4 (Example 12, Theorem 13 / Eq. (8); `L441-443`, `L528-623`) | [`DistortionRate.lean`](Papers/arxiv_0901_0015/DistortionRate.lean) | `partitionFun_so2Distortion`, `gibbsDistortion_so2Distortion`, `toReal_rateDistortion_so2Distortion_gibbsDistortion`, `rateDistortion_so2Distortion_erratum_counterexample`, `strictAntiOn_rateDistortion_haarProbMeasure`, `convexOn_toReal_rateDistortion`, `distortionRate`, `distortionRate_haarProbMeasure_rateDistortion`, `distortionRate_inverse_bounds` (Theorem 13) |
| Sec. 5 (Theorem 15, Proposition 16; `L688-706`) | [`MainCounterexample.lean`](Papers/arxiv_0901_0015/MainCounterexample.lean) | `topsoe_identity`, `topsoe_identity_self`, `main_literal_disproof`, `shiftRegisterKernel`, `main_repaired_disproof`, `main_standing_hypotheses_nonvacuous` |
| Sec. 5 (Example 14; `L630-667`) | [`FourierConvolution.lean`](Papers/arxiv_0901_0015/FourierConvolution.lean) | `fourierDensity_conv_eq`, `fourierProbMeasure_mconv`, `mconvPow_fourierProbMeasure_eq_div_pow`, `abs_fourierCoeff_div_two_lt_one`, `tendsto_fourierDensity_mconvPow_one` |
| Sec. 5 Support (Theorem 17 infrastructure; `L711-750`) | [`ConvolutionOperators.lean`](Papers/arxiv_0901_0015/ConvolutionOperators.lean) | `HasNonCosetSupport`, `klDiv_mconv_haarProbMeasure_le_right`, `klDiv_mconv_haarProbMeasure_le_left`, `convStep`, `integral_sq_convStep_le`, `tendsto_integral_sq_convStep_zero_of_continuous` |
| Sec. 5 (Theorem 17, Corollaries 18–21; `L711-824`) | [`ConvolutionConvergence.lean`](Papers/arxiv_0901_0015/ConvolutionConvergence.lean) | `tendsto_klDiv_mconvPow_mconv_zero` (Theorem 17), `tendsto_klDiv_mconvPow_zero` (Corollary 18), `tendsto_toReal_rateDistortion_mconvPow_uniform` (Corollary 19), `distortionOT_mconv_left_le_gibbsDistortion`, `tendsto_distortionOT_mconvPow_haarProbMeasure` & `tendsto_mconvPow_haarProbMeasure` (Corollary 20), `tendsto_rateDistortion_mconvPow_haarProbMeasure` (Corollary 21) |
| Sec. 5 (Corollary 20 proof step; `L795-798`) | [`WeakConvergenceCounterexample.lean`](Papers/arxiv_0901_0015/WeakConvergenceCounterexample.lean) | `dweakkonv_right_mconv_counterexample` (non-abelian counterexample on `Equiv.Perm (Fin 3)` to right-hand Gibbs convolution inequality) |
| Sec. 6 (Lemma 22, Proposition 23, Theorem 24, Corollaries 25–26; `L826-968`) | [`RateOfConvergence.lean`](Papers/arxiv_0901_0015/RateOfConvergence.lean) | `klDiv_mconvPow_le_one_sub_pow_mul` (Lemma 22), `ofReal_log_two_le_klDiv_of_closedSubgroup`, `exists_pos_ae_le_rnDeriv_mconv_self_of_klDiv_lt_log_two` (Proposition 23), `exists_lt_one_klDiv_mconvPow_le` (Theorem 24), `exists_lt_one_tvDist_mconvPow_le` (Corollary 25, Kloss's theorem), `ae_tendsto_toReal_rnDeriv_mconvPow_one` (Corollary 26) |

## Canonical Shared Carriers

All results are stated directly on canonical shared types rather than bespoke duplicates:

- **Compact group Haar probability & `SO(n)`**: `MeasureTheory.Measure.haarProbMeasure`,
  `Matrix.SpecialOrthogonalGroup.{so2Rotation,haarProbMeasure,integral_haarProbMeasure_fin_two,stabilizerEmb}`,
  and `AddCircle.haarAddCircle`.
- **Measure convolution, tilting & divergence**: `MeasureTheory.Measure.{mconv,tilted,etvDist,tvDist}`,
  `InformationTheory.{klDiv,mutualInfo,channelMutualInfo,channelMutualInfo_add_klDiv_comp,chiSqDiv}`,
  `TauCeti.klDiv_smul_add_smul_le`, `TauCeti.etvDist_sq_le_two_mul_klDiv`, and
  `TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv`.
- **Optimal transport & Markov gluing**: `TauCeti.{IsCoupling,Coupling,transportCost,exists_isOptimalCoupling}`,
  `MeasureTheory.Measure.glue`, and `ProbabilityTheory.dobrushinCoupling`.
- **Topology & special functions**: `TopologicalSpace.{HasGDeltaDiagonal,secondCountableTopology_of_hasGDeltaDiagonal,metrizableSpace_of_hasGDeltaDiagonal}`,
  `ArzelaAscoli.isCompact_closure_range_of_equicontinuous`, and `Real.besselI`.

## Formalization Notes

All citations below refer to the compiled source
`compgr6.tex`
for Peter Harremoës, *"Maximum Entropy on Compact Groups"* (`arXiv:0901.0015`, staged 2009-03-29
revision; *Entropy* 2009, 11(2), 222–237).

---

### 1. Index Typo in Uniform Continuity Lemma (Lemma 5, Eq. (1), `compgr6.tex:225-234`)

- **Source statement**: For a compact set $C$ and continuous nonnegative distortion
  $d : C \times C \to \mathbb{R}$ vanishing iff $x = y$, Eq. (1) in Lemma 5 states:
  $$|d(x, y) - d(z, y)| \leq f_1(d(z, y)) \quad \text{for } x, y, z \in C,$$
  with $f_1$ continuous and $f_1(0) = 0$.
- **Statement discrepancy**: Setting $z = y$ in the right-hand side gives $f_1(d(y, y)) = f_1(0) = 0$,
  which forces $d(x, y) \leq 0$ for all $x, y \in C$. This fails whenever $C$ has at least two
  distinct points. (The proof at `compgr6.tex:241-254` likewise evaluates $d(z_\lambda, y_\lambda) \to 0$
  rather than $d(z_\lambda, x_\lambda) \to 0$.)
- **Counterexample**: [`lemmaUnif_literal_counterexample`](Papers/arxiv_0901_0015/Distortion.lean) refutes the literal
  inequality on `Bool` equipped with the continuous discrete distortion `boolDiscreteDistortion`
  (`isContinuousDistortion_boolDiscreteDistortion`).
- **Repaired theorem**: [`lemmaUnif_repaired`](Papers/arxiv_0901_0015/Distortion.lean) proves the sharp bound with $d(z, x)$
  on the right-hand side—specifically constructing a continuous, monotone increasing modulus
  $f_1 : \mathbb{R} \to \mathbb{R}$ with $f_1(0) = 0$ and $0 \leq f_1$ satisfying all four
  argument orders:
  $|d(x, y) - d(z, y)| \leq f_1(d(z, x))$, $|d(x, y) - d(z, y)| \leq f_1(d(x, z))$,
  $|d(x, y) - d(x, z)| \leq f_1(d(y, z))$, and $|d(x, y) - d(x, z)| \leq f_1(d(z, y))$.

---

### 2. Quadratic Approximation in Example 10 (`compgr6.tex:415-424`)

- **Source statement**: For a density $f(x) = 1 + \sum_{n=1}^{\infty} a_n \cos(n(x + \phi_n))$
  (Eq. (2)) on $SO(2)$, Example 10 writes:
  $$D(P) = \frac{1}{2\pi} \int_0^{2\pi} f(x) \log f(x)\, dx \approx \frac{1}{2\pi} \int_0^{2\pi} f(x)(f(x) - 1)\, dx = \frac{1}{2} \sum_{n=1}^{\infty} a_n^2.$$
- **Statement clarification**: Because $(1 + u) \log(1 + u) = u + \frac{1}{2} u^2 + O(u^3)$ near
  $u = 0$ whereas $(1 + u) u = u + u^2$, the integral
  $\frac{1}{2\pi} \int_0^{2\pi} f(x)(f(x) - 1)\, dx = \frac{1}{2} \sum_{n=1}^{\infty} a_n^2$ is the
  exact $\chi^2$-divergence upper bound on $D(P)$, while the second-order Taylor approximation for
  small Fourier perturbations carries coefficient $\frac{1}{4}$ rather than $\frac{1}{2}$ (a factor
  of $2$ smaller).
- **Formalized results**: Under standard absolute summability $\sum_{n=1}^{\infty} |a_n| < \infty$,
  [`klDiv_fourierProbMeasure_eq`](Papers/arxiv_0901_0015/Haar.lean) establishes the exact KL integral,
  [`fourier_quad_integral_eq`](Papers/arxiv_0901_0015/Haar.lean) proves the exact $L^2$ identity
  $\frac{1}{2\pi} \int_0^{2\pi} f(f - 1)\, dx = \frac{1}{2} \sum_{n=1}^{\infty} a_n^2$,
  [`toReal_klDiv_fourierProbMeasure_le`](Papers/arxiv_0901_0015/Haar.lean) proves the exact upper bound
  $D(P) \leq \frac{1}{2} \sum_{n=1}^{\infty} a_n^2$, and
  [`abs_toReal_klDiv_fourierProbMeasure_sub_le`](Papers/arxiv_0901_0015/Haar.lean) proves the sharp small-perturbation
  quadratic approximation
  $\bigl|D(P) - \frac{1}{4} \sum_{n=1}^{\infty} a_n^2\bigr| \leq 2 \bigl(\sum_{n=1}^{\infty} |a_n|\bigr)^3$
  whenever $\sum_{n=1}^{\infty} |a_n| \leq \frac{1}{2}$.

---

### 3. Finite-Covering Upper Bound Above $d_{\mathrm{crit}}$ (Section 4, `compgr6.tex:441-443`)

- **Source statement**: Section 4 defines the rate-distortion function $R_P(\delta)$ using the
  equality constraint $E[d(X, \hat{X})] = \delta$ (`compgr6.tex:486-487` and Figure 2).
  At `compgr6.tex:441-443`, the paper states that if $k$ distortion balls of radius $\delta > 0$
  cover the compact group $G$, then $R_P(\delta) \leq \log k$.
- **Statement discrepancy**: A finite covering by $k$ balls of radius $\delta$ produces a
  quantizer with expected distortion *at most* $\delta$, not necessarily *equal to* $\delta$. When
  $d$ is right-invariant and $\delta > d_{\mathrm{crit}}$, the equality-constrained curve
  $R_U(\delta)$ rises back toward $+\infty$ as $\delta \to d_{\max}$ (as illustrated in Figure 2 for
  $SO(2)$, where $d_{\mathrm{crit}} = 2$ and $d_{\max} = 4$), and can strictly exceed $\log k$.
- **Counterexample**: [`rateDistortion_so2Distortion_erratum_counterexample`](Papers/arxiv_0901_0015/DistortionRate.lean)
  exhibits $s = \{1, \mathrm{so2Rotation}(\pi)\}$ of cardinality $2$ on $SO(2)$ with the unit-circle
  chord distortion `so2Distortion` (`IsContinuousDistortion`, `IsRightInvariantDistortion`), showing
  every $g \in SO(2)$ satisfies $\min_{y \in s} \mathrm{so2Distortion}(g, y) < 3.9$, while
  $\log 2 < R_U(3.9)$ (using the $\beta = 5$ tangent lower bound to the convex biconjugate).
- **Repaired theorems**:
  - [`rateDistortionLe_le_log_card`](Papers/arxiv_0901_0015/RateDistortion.lean) proves $R_P^{\leq}(\delta) \leq \log k$
    for all $\delta > 0$ under the inequality constraint $E[d(X, \hat{X})] \leq \delta$.
  - [`rateDistortion_le_log_card_of_le_dCrit`](Papers/arxiv_0901_0015/RateDistortion.lean) proves the original
    equality-constrained bound $R_P(\delta) \leq \log k$ for all $0 < \delta \leq d_{\mathrm{crit}}$.

---

### 4. Rate Variable Notation in Theorem 13 (Eq. (8), `compgr6.tex:581-588`)

- **Source statement**: Section 4 introduces the distortion-rate function $R_P^{-1}$ as the inverse
  on $(0, d_{\mathrm{crit}}]$ of $R_P(\delta)$ (`compgr6.tex:576-578`). However, Eq. (8) in
  Theorem 13 (`compgr6.tex:584-588`) writes
  $R_U^{-1}(\delta) - f_2(d(P, U)) \leq R_P^{-1}(\delta) \leq R_U^{-1}(\delta)$ for
  $\delta \leq d_{\mathrm{crit}}$, conflating the rate argument of $R_P^{-1}$ with the distortion
  variable $\delta$.
- **Repaired theorems**: [`distortionRate_inverse_bounds`](Papers/arxiv_0901_0015/DistortionRate.lean) proves the full
  comparison sandwich for all rates $R \in [0, \infty]$, and
  [`distortionRate_inverse_bounds_le_dCrit`](Papers/arxiv_0901_0015/DistortionRate.lean) specializes to $R = R_U(\delta)$
  for $\delta \in (0, d_{\mathrm{crit}}]$.

---

### 5. External Markov Chain Lemma in Theorem 15 (`compgr6.tex:688-694`)

- **Source statement**: Let $\Phi$ be a transition operator on a state space $A$ with an invariant
  probability measure $Q_{\mathrm{in}}$. If $D(S \Vert Q) < \infty$, then there exists a probability
  measure $P^*$ such that $D(\Phi^n S \Vert \Phi^n Q) \to 0$ and $D(\Phi^n Q \Vert Q_{\mathrm{in}})$
  is constant (`compgr6.tex:688-694`). The proof of Theorem 17 (`compgr6.tex:718-749`) cites this
  external lemma.
- **Statement discrepancy**:
  1. In the literal wording, $P^*$ is existentially quantified while the two conclusions refer to the
     universally quantified distribution $Q$ without connecting $Q$ to $P^*$. Even for the identity
     kernel on `Bool` with $Q_{\mathrm{in}} = U_{\mathrm{Bool}}$ and $S = \delta_{\mathrm{false}}$,
     taking $Q = U_{\mathrm{Bool}}$ gives $D(\Phi^n S \Vert \Phi^n Q) = \log 2 \not\to 0$.
  2. Even after replacing $Q$ in the conclusions with $P^*$ and strengthening the finite-divergence
     hypothesis to $D(S \Vert Q_{\mathrm{in}}) < \infty$, the statement does not hold unconditionally
     on compact metric spaces. On the compact Hausdorff Polish Borel space
     $\mathrm{Bool} \times (\mathbb{N} \to \mathrm{Bool})$, the Markov kernel `shiftRegisterKernel`
     takes a state $(z, y)$, draws an independent fresh uniform head bit
     $z' \sim \mathrm{Unif}(\mathrm{Bool})$ and an independent $\mathrm{Bern}(1/4)$ noise bit
     $w$ (`bernQuarter`, equal to `true` with probability $1/4$ and `false` with probability $3/4$),
     and transitions to $(z', \mathrm{cons}(z \oplus w, y))$ (prepending the xor-perturbed bit
     $z \oplus w$ to the shifted tail $y$). Under this kernel, `shiftRegisterInvariant`
     ($\mathrm{Unif}(\mathrm{Bool}) \otimes \mathrm{Unif}(\mathrm{Bool})^{\otimes \mathbb{N}}$) is
     invariant, while for `shiftRegisterSource`
     ($\delta_{\mathrm{true}} \otimes \mathrm{Unif}(\mathrm{Bool})^{\otimes \mathbb{N}}$), data
     processing for the invariant tail observable `xorTail` forces any $P^*$ with
     $D(\Phi^n S \Vert \Phi^n P^*) \to 0$ to satisfy $P^* = S$, contradicting constancy of
     $D(\Phi^n P^* \Vert Q_{\mathrm{in}})$ since
     $D(\Phi S \Vert Q_{\mathrm{in}}) < D(S \Vert Q_{\mathrm{in}})$.
- **Counterexamples & standing-hypothesis check**:
  - [`main_literal_disproof`](Papers/arxiv_0901_0015/MainCounterexample.lean) (literal statement on `Bool`),
  - [`main_repaired_disproof`](Papers/arxiv_0901_0015/MainCounterexample.lean) (typo-repaired statement on
    `Bool × (ℕ → Bool)`), and
  - [`main_standing_hypotheses_nonvacuous`](Papers/arxiv_0901_0015/MainCounterexample.lean) (certifying that both
    counterexample systems satisfy all standing compactness, Polish, invariant-measure, and
    positive finite divergence assumptions).
- **Resolution in Sections 5 and 6**: Theorem 17 (`compgr6.tex:711-749`) and all subsequent
  convergence results (Corollaries 18, 19, 20, and 21, and all Section 6 convergence-rate results:
  Lemma 22, Proposition 23, Theorem 24, and Corollaries 25–26) are proved unconditionally under
  standard Lean axioms in [`ConvolutionOperators.lean`](Papers/arxiv_0901_0015/ConvolutionOperators.lean),
  [`ConvolutionConvergence.lean`](Papers/arxiv_0901_0015/ConvolutionConvergence.lean), and
  [`RateOfConvergence.lean`](Papers/arxiv_0901_0015/RateOfConvergence.lean) using `L²(U)` contraction, equicontinuity,
  Arzelà–Ascoli, and closed stabilizers, without invoking Theorem 15. (Note also that Corollary 21
  at `compgr6.tex:808-824` states $D(P \Vert U) < \infty$, which is not needed by its proof;
  [`tendsto_toReal_rateDistortion_mconvPow_haarProbMeasure`](Papers/arxiv_0901_0015/ConvolutionConvergence.lean)
  establishes pointwise convergence without assuming $D(P \Vert U) < \infty$.)

---

### 6. Right-Convolution Proof Step in Corollary 20 (`compgr6.tex:795-798`)

- **Source proof step**: In the proof of Corollary 20 (`compgr6.tex:774-806`), the paper convolves on
  the right by the Gibbs measure $P_\beta$ and writes
  $$|d(P^{*n}, U) - d(P^{*n} \ast P_\beta, U)| \leq f_2\bigl(d(P^{*n} \ast P_\beta, P^{*n})\bigr)
    \leq f_2\bigl(d(P_\beta, e)\bigr).$$
- **Proof discrepancy**: Under right-invariance $d(x \ast z, y \ast z) = d(x, y)$ on a non-abelian
  compact group, left convolution $P_\beta \ast Q$ couples $(x \ast y, y)$ (for $x \sim P_\beta$
  and $y \sim Q$) at cost $d(x \ast y, y) = d(x, e)$, giving expected cost
  $\int d(x, e)\, dP_\beta(x) = \delta(\beta) = d(P_\beta, \delta_e)$, so $d(P_\beta \ast Q, Q)
  \leq d(P_\beta, e)$. With $P_\beta$ on the right ($Q \ast P_\beta$), right-invariance fails to
  cancel $y \sim Q$ against $y \ast x$, and $d(Q \ast P_\beta, Q)$ can strictly exceed
  $d(P_\beta, e)$.
- **Counterexample**: [`dweakkonv_right_mconv_counterexample`](Papers/arxiv_0901_0015/WeakConvergenceCounterexample.lean)
  constructs a right-invariant continuous distortion $d$ on the non-abelian symmetric group
  $S_3 = \mathrm{Equiv.Perm}\,(\mathrm{Fin}\, 3)$, together with a non-coset-supported probability
  measure $P$ of finite KL divergence to Haar measure, such that for $\beta = -1$ and $n = 1$,
  $$d(P \ast P_{-1}, P) > d(P_{-1}, \delta_1).$$
- **Repaired step & theorem**: [`distortionOT_mconv_left_le_gibbsDistortion`](Papers/arxiv_0901_0015/ConvolutionConvergence.lean)
  proves the general left-convolution inequality
  `distortionOT d (gibbsMeasure d β ∗ₘ Q) Q ≤ gibbsDistortion d β` for every probability measure $Q$,
  and [`tendsto_distortionOT_mconvPow_haarProbMeasure`](Papers/arxiv_0901_0015/ConvolutionConvergence.lean) and
  [`tendsto_mconvPow_haarProbMeasure`](Papers/arxiv_0901_0015/ConvolutionConvergence.lean) establish Corollary 20
  unconditionally for all compact groups.

---

### 7. Closed Subgroups in `HasNonCosetSupport` (Theorem 17, `compgr6.tex:711-716`)

- **Convention clarification**: `HasNonCosetSupport` requires `P.support` not to lie in any left
  coset of a proper `ClosedSubgroup G` (matching the topological subgroup convention in Eq. (3) at
  `compgr6.tex:426-427` and avoiding vacuous failure on dense non-closed subgroups of compact
  connected groups such as $SO(2)$).

---

### 8. Condition Count in Theorem 9 (`compgr6.tex:371-390`)

- **Editorial clarification**: The prose of Theorem 9 introduces "the following four conditions" and
  then lists five bulleted equivalences (together with uniqueness of Haar probability measure);
  [`thm1_tfae`](Papers/arxiv_0901_0015/Haar.lean) establishes the full six-way equivalence of all five listed conditions
  with `U = Measure.haarProbMeasure G`.
