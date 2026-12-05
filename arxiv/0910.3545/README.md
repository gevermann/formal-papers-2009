# Random Walks on Networks: Cumulative Distribution of Cover Time

Lean 4 formalization of **Nikola Zlatanov** and **Ljupco Kocarev**, *Random walks on networks:
cumulative distribution of cover time*, `arXiv:0910.3545v1` (Phys. Rev. E 80, 041102 (2009),
DOI `10.1103/PhysRevE.80.041102`), verified under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s, zero external pillars, and all declarations
strictly inside `namespace Papers.arxiv_0910_3545`.

## Formalization Notes

The notes below record five localized statement discrepancies encountered when formalizing
`cov-time-final.tex` (`arXiv:0910.3545v1`, Nikola Zlatanov &
Ljupco Kocarev, *Random walks on networks: cumulative distribution of cover time*, Phys. Rev. E 80,
041102 (2009)), together with compiling Lean 4 counterexamples on genuine carriers under the paper's
standing assumptions and the corresponding amended theorems in `Papers.arxiv_0910_3545`.

### 1. Stationary Convergence Requires Non-Bipartiteness (`cov-time-final.tex:170`)

- **Source statement** (Section II, `cov-time-final.tex:156, 170`): For an arbitrary connected graph
  $G$ with $n$ nodes and $m$ edges, the text states that $m_{ij}^t \to d(j)/(2m)$ as $t \to \infty$.
- **Note**: For connected bipartite graphs, the simple random walk transition matrix $M$ has
  period $2$, so diagonal and parity-matched entries $(M^t)_{ij}$ oscillate rather than converging.
- **Counterexample**: [`stationaryLimit_bipartite_counterexample`](Papers/arxiv_0910_3545/HittingCommuteCover.lean) on
  $K_2 = \mathrm{completeGraph}\ (\mathrm{Fin}\ 2)$ (connected, $|V| = 2$, bipartite,
  $\pi(0) = 1/2$): $(M^{2k})_{00} = 1$, so $(M^t)_{00}$ does not converge to $1/2$.
- **Formalization**: [`tendsto_walkMatrix_pow_of_isAperiodic`](Papers/arxiv_0910_3545/HittingCommuteCover.lean) and
  [`tendsto_walkMatrix_pow_of_not_isBipartite`](Papers/arxiv_0910_3545/HittingCommuteCover.lean) add the missing
  aperiodicity / non-bipartiteness hypothesis (`¬ G.IsBipartite`).

### 2. Two-Copy Commute Matrix `C^t` Tracks `\kappa_{ij} + 1`, Not `\kappa_{ij} - 1` (`cov-time-final.tex:228, 348`)

- **Source statement** (Section II.B, `cov-time-final.tex:228`; Section II.D,
  `cov-time-final.tex:348`): The $(i, i+n)$ entry $c_{i, i+n}^t$ of $C^t$ (and $c_{15}^t$ for the
  four-node example) is described as the cumulative distribution function of $\kappa_{ij} - 1$
  (i.e., $\mathbb{P}_i(\kappa_{ij} - 1 \le t) = \mathbb{P}_i(\kappa_{ij} \le t + 1)$).
- **Note**: Because the modified Markov chain spends one extra step traversing the bridge
  edge $j \to j'$ between the original copy and the duplicated copy, reaching $i'$ from $i$ in at
  most $t$ transitions of $C$ corresponds to $\kappa_{ij} + 1 \le t$, i.e., $\kappa_{ij} \le t - 1$
  for $t \ge 1$ (and $0$ at $t = 0$).
- **Counterexamples**:
  - [`commuteBlockMatrix_cdf_sub_one_counterexample`](Papers/arxiv_0910_3545/HittingCommuteCover.lean) on $K_2$ at $t = 1$:
    $(C^1)_{0, 0+n} = 0$, whereas $\mathbb{P}_0(\kappa_{01} \le 1 + 1) = 1$.
  - [`diamondGraph_commuteBlockMatrix_t2_counterexample`](Papers/arxiv_0910_3545/FourNodeExample.lean) on `diamondGraph`
    at $t = 2$: $c_{15}^2 = 0$, whereas $\mathbb{P}_0(\kappa_{03} \le 2 + 1) \ge 1/6$.
- **Formalization**: [`commuteBlockMatrix_pow_inl_inr_eq_walkLaw`](Papers/arxiv_0910_3545/HittingCommuteCover.lean) and
  [`commuteBlockMatrix_pow_inl_inr_eq_walkLaw_add_one`](Papers/arxiv_0910_3545/HittingCommuteCover.lean) prove that
  `(commuteBlockMatrix (walkMatrix G) i j ^ t) (Sum.inl i) (Sum.inr i)` equals
  $\mathbb{P}_i(\kappa_{ij} + 1 \le t)$ for all $t \in \mathbb{N}$ (and `if t = 0 then 0 else P_i(\kappa_{ij} \le t - 1)`).

### 3. Cover-Time Inclusion–Exclusion Final Sign and Term Count (`cov-time-final.tex:254, 260-263, 270`)

- **Source statement** (Section II.C, Eq. (3), `cov-time-final.tex:254, 260-263, 270`): The dual
  inclusion–exclusion expansion of $\bigcap_{k=1, k \neq z}^n E_{x_k}^t$ writes the final term as
  $(-1)^{n-1} F_{x_1, x_2, \ldots, x_n}(t)$ over all $n$ nodes, and states the single-step sum of
  terms as $\sum_{j=1}^n \binom{n}{j} = 2^{n-1} - 1$.
- **Note**: Because the starting node $z$ is visited at $t = 0$ and excluded from the
  intersection, inclusion–exclusion is applied to the $n - 1$ events $\{E_y^t : y \in V \setminus \{z\}\}$.
  Hence the final subset is $V \setminus \{z\}$ with sign $(-1)^{n-2}$, and the total number of
  nonempty subsets is $\sum_{j=1}^{n-1} \binom{n-1}{j} = 2^{n-1} - 1$ (whereas
  $\sum_{j=1}^n \binom{n}{j} = 2^n - 1$).
- **Counterexamples**:
  - [`coverCdf_last_term_sign_counterexample`](Papers/arxiv_0910_3545/HittingCommuteCover.lean) on $K_2$ ($n = 2$, $z = 0$,
    $t = 1$): including the $(-1)^{2-1} F_{\{0,1\}}(1)$ term yields $F_{\{1\}}(1) - F_{\{0,1\}}(1) = 1 - 1 = 0$,
    whereas the cover CDF at $t = 1$ is $1$.
  - [`coverCdf_complexity_sum_counterexample`](Papers/arxiv_0910_3545/HittingCommuteCover.lean) at $n = 2$:
    $\sum_{j=1}^2 \binom{2}{j} = 3 \neq 1 = 2^{2-1} - 1$.
- **Formalization**: [`coverCdf_eq_dual_inclusion_exclusion`](Papers/arxiv_0910_3545/HittingCommuteCover.lean),
  [`coverCdf_eq_sum_powersetCard`](Papers/arxiv_0910_3545/HittingCommuteCover.lean), and
  [`coverCdf_complexity_card`](Papers/arxiv_0910_3545/HittingCommuteCover.lean) prove the exact $V \setminus \{z\}$
  alternating sum and exact $2^{n-1} - 1$ subset/binomial identities for all finite graphs with
  $|V| \ge 2$.

### 4. Complete-Graph Cover-Time PMF Exponent (`cov-time-final.tex:432`)

- **Source statement** (Section II.E.1, `cov-time-final.tex:432`): Differentiating / differencing the
  cover-time CDF of $K_n$, the paper displays the cover-time PMF as
  $$f_c(t) = \sum_{\gamma=1}^{n-1} (-1)^{\gamma-1} \frac{\Gamma(n-1)}{\Gamma(\gamma)\Gamma(n-\gamma)} \left(1 - \frac{\gamma}{n-1}\right)^t.$$
- **Note**: For $t \ge 1$, the first difference $F_{\mathrm{cover}}(t) - F_{\mathrm{cover}}(t - 1)$
  satisfies $(1 - x)^{t-1} - (1 - x)^t = x(1 - x)^{t-1}$, so the power on $(1 - \gamma/(n-1))$ is
  $t - 1$ rather than $t$ (and for $n \ge 2$ at $t = 0$, $f_c(0) = 0$).
- **Counterexample**: [`completeGraph_coverPmf_paper_counterexample`](Papers/arxiv_0910_3545/SpecialGraphs.lean) on
  $K_3 = \mathrm{completeGraph}\ (\mathrm{Fin}\ 3)$ at $t = 1$: the displayed formula with exponent
  $t = 1$ evaluates to $1/2$, whereas no walk on $3$ vertices can cover all $3$ vertices in $1$
  step, so the true cover-time PMF at $t = 1$ is $0$.
- **Formalization**: [`completeGraph_coverPmf_zero`](Papers/arxiv_0910_3545/SpecialGraphs.lean) and
  [`completeGraph_coverPmf_succ`](Papers/arxiv_0910_3545/SpecialGraphs.lean) prove the exact PMF for $n \ge 2$ at $t = 0$
  and $t \ge 1$ with exponent $t - 1$.

### 5. Exactness of the Adjacent-Chain Approximation Requires a Nested Chain (`cov-time-final.tex:658`)

- **Source statement** (Appendix, `cov-time-final.tex:657-658`): The prose states that
  Eq. (5) reduces to the exact probability when "all events are subset of just one event"
  and "when the events $E_i$ for $i = 1, \ldots, n-1$ are all subsets of the event $E_n$."
- **Note**: Having $E_i \subseteq E_n$ for all $i$ without a nested inclusion ordering
  ($E_j \subseteq E_i$ for all $i < j$, as on `pathGraph` starting at node $0$ in Eq. (6)
  at `cov-time-final.tex:519-524`, or symmetrically $E_i \subseteq E_j$ for all $i < j$) does not
  make `chainApproxProb` exact.
- **Counterexample**: [`chainApprox_subset_of_last_not_exact_counterexample`](Papers/arxiv_0910_3545/ApproxAndAppendix.lean)
  under the uniform probability measure on `Fin 4` with $E_0 = \{0,1,2\}$, $E_1 = \{0,1,3\}$,
  $E_2 = \{0,2,3\}$, $E_3 = \{0,1,2,3\}$: every $E_i \subseteq E_3$ and all event and intersection
  probabilities are positive, yet `chainApproxProb μ E = 1 / 3 ≠ 1 / 4 = μ.real (⋂ i, E i)`.
- **Formalization**: [`chainApproxProb_eq_of_nested_desc`](Papers/arxiv_0910_3545/ApproxAndAppendix.lean),
  [`chainApproxProb_eq_of_nested_desc_ae`](Papers/arxiv_0910_3545/ApproxAndAppendix.lean),
  [`chainApproxProb_eq_of_nested_asc`](Papers/arxiv_0910_3545/ApproxAndAppendix.lean), and
  [`chainApproxProb_eq_of_nested_asc_ae`](Papers/arxiv_0910_3545/ApproxAndAppendix.lean) establish exactness under
  full descending or ascending nested-chain hypotheses.

## Source & Attribution

- **Title**: *Random walks on networks: cumulative distribution of cover time*
- **Author(s)**: Nikola Zlatanov, Ljupco Kocarev
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication
  and Certification.
- **Source**: https://arxiv.org/abs/0910.3545 (`arXiv:0910.3545v1`);
  DOI: https://doi.org/10.1103/PhysRevE.80.041102; Phys. Rev. E 80, 041102 (2009)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification
  (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see
  https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion
  `README.md` files are an AI-generated mathematical formalization adapted from the
  source preprint. No endorsement by or affiliation with the original authors or copyright holders
  is implied.

## Mathematical Scope & Verification Status

- **Axioms**: All theorems compile under **standard Lean axioms** (`propext`, `Classical.choice`,
  `Quot.sound`) with no external axioms or open conjectures.
- **Analytical scope (Sections 1–3 and Appendix)**: Every mathematical definition, transition-matrix
  and absorbing-matrix construction, path-law theorem, limiting distribution, dual
  inclusion–exclusion identity, four-node closed-form computation, special-graph cover-time CDF/PMF
  (`K_n`, `C_n`, `P_n`), adjacent-chain approximation, Kessler–Schiff De Morgan derivation,
  exactness theorem, Appendix blowup witness, and five formalization discrepancies (`## Formalization Notes`)
  from `cov-time-final.tex` (v1) are completely formalized on canonical `SimpleGraph`, `Matrix`,
  `MeasureTheory.hittingAfter`, `MeasureTheory.coverTime`, `markovChainLaw`, `Matrix.IsUnichain`,
  `Matrix.IsAbsorbingBlock`, and `ProbabilityTheory.iIndepSet` carriers.
- **Empirical / numerical section (Section 4 and Figures 7–10)**: Section 4 (`cov-time-final.tex:574-597`)
  and Figures 7–10 (`path_sporedba_7.eps`, `anal_app_sim_cdf_8a`, `anal_app_sim_pdf_8b`,
  `line_20_nodes_9a.eps`, `line_200_nodes_9b.eps`, `cdf_complete_10a.eps`, `pdf_complete_10b.eps`)
  present Monte Carlo simulations and numerical plots for graphs up to `n = 1000` nodes; the
  authors explicitly note (`cov-time-final.tex:581`) that they do not establish analytical
  approximation error bounds in this paper. Consequently, Section 4 has no analytical claims
  outside the exact and approximate formulas already formalized in Sections 2–3.
- **Statement discrepancies**: Five localized statement discrepancies in `arXiv:0910.3545v1` are
  paired with compiling genuine-carrier counterexamples and amended theorems; see
  `## Formalization Notes`.

## Module Map

- [`Papers/arxiv-0910.3545.lean`](Papers/arxiv_0910_3545/): root export module re-exporting all
  five paper modules.
- [`Defs.lean`](Papers/arxiv_0910_3545/Defs.lean): simple random walk transition matrix (`walkMatrix`), coordinate path law
  (`walkLaw`), pathwise hitting/cover/commute times and events (`hittingTime`, `hittingEvent`,
  `coverEvent`, `commuteTime`), absorbing-state matrix (`absorbingMatrix`), `hittingCdfMatrix`,
  `hittingPmfMatrix`, and two-copy block matrix (`commuteBlockMatrix`), together with stochasticity,
  kernel-equivalence (`rowStochastic_walkMatrix_toKernel_eq`), and a.s. edge-following support
  (`walkLaw_ae_zero`, `walkLaw_ae_adj`, `matrix_pow_apply_eq_walkLaw`).
- [`HittingCommuteCover.lean`](Papers/arxiv_0910_3545/HittingCommuteCover.lean): Sections 2 and 2.1–2.3:
  - Stationary distribution (`stationaryDist`, `isProbDist_stationaryDist`,
    `isReversibleMeasure_stationaryDist_walkMatrix`, `isStationaryMeasure_stationaryDist_walkMatrix`),
    irreducibility and aperiodicity (`isIrreducible_walkMatrix_of_connected`,
    `isAperiodic_walkMatrix_of_not_isBipartite`), ergodic convergence
    (`tendsto_walkMatrix_pow_of_isAperiodic`, `tendsto_walkMatrix_pow_of_not_isBipartite`), and
    bipartite oscillation witness (`stationaryLimit_bipartite_counterexample`).
  - Absorbing-matrix hitting CDF/PMF identities (`hittingCdfMatrix_eq_walkLaw`,
    `hittingCdfMatrix_singleton_eq_walkLaw`, `hittingPmfMatrix_eq_walkLaw`,
    `hittingPmfMatrix_singleton_eq_walkLaw`, `tendsto_hittingCdfMatrix_one`).
  - Commute-time PMF convolution (`zeroRowMatrix_pow_eq_walkLaw`,
    `walkLaw_commuteTime_eq_convolution`, `walkLaw_commuteTime_eq_convolution_Icc`), two-copy block
    matrix CDF (`commuteBlockMatrix_pow_inl_inr_eq_walkLaw`,
    `commuteBlockMatrix_pow_inl_inr_eq_walkLaw_add_one`,
    `tendsto_commuteBlockMatrix_pow_inl_inr_one`), and `K_2` counterexample
    (`commuteBlockMatrix_cdf_sub_one_counterexample`).
  - Dual inclusion–exclusion cover-time CDF (`coverEvent_eq_ae_iInter_erase`,
    `coverCdf_eq_dual_inclusion_exclusion`, `coverCdf_eq_sum_powersetCard`,
    `coverCdf_complexity_card`) and `n = 2` sign/count counterexamples
    (`coverCdf_last_term_sign_counterexample`, `coverCdf_complexity_sum_counterexample`).
- [`FourNodeExample.lean`](Papers/arxiv_0910_3545/FourNodeExample.lean): Section 2.4 (`cov-time-final.tex:276-399`,
  Figures 1–4): `diamondGraph` on `Fin 4` (`connected_diamondGraph`, `not_isBipartite_diamondGraph`),
  explicit matrices `M`, `D_4`, `C`, `D_{4;2}` (`walkMatrix_diamondGraph_eq`,
  `absorbingMatrix_diamondGraph_three_eq`, `commuteBlockMatrix_diamondGraph_zero_three_eq`,
  `absorbingMatrix_diamondGraph_one_three_eq`), exact closed forms and limits (`m_{14}^t`,
  `d_{14}^t`, `c_{15}^t`, `\tilde{d}_{12}^t = \tilde{d}_{14}^t`, `F_{2,4}(t)`), and `t = 2`
  commute counterexample (`diamondGraph_commuteBlockMatrix_t2_counterexample`).
- [`SpecialGraphs.lean`](Papers/arxiv_0910_3545/SpecialGraphs.lean): Section 2.5 (`cov-time-final.tex:400-482`, Figures 5–6):
  graph-isomorphism invariance (`walkLaw_map_iso`, `walkLaw_coverEvent_iso`), complete graphs `K_n`
  (`completeGraph_hittingCdf_walkLaw`, `completeGraph_coverCdf`, `completeGraph_coverCdf_factorial`,
  `completeGraph_coverPmf_zero`, `completeGraph_coverPmf_succ`,
  `completeGraph_coverPmf_paper_counterexample`), cycle graphs `C_n`
  (`cycleGraph_coverEvent_indicator_euler`, `cycleGraph_coverCdf`,
  `cycleGraph_coverEvent_start_invariant`, `cycleGraph_coverCdf_any_start`), and path graphs `P_n`
  (`pathGraph_discrete_ivt`, `pathGraph_coverEvent_eq_ae`, `pathGraph_coverCdf`,
  `pathGraph_coverCdf_start_zero`, `pathGraph_coverCdf_start_last`).
- [`ApproxAndAppendix.lean`](Papers/arxiv_0910_3545/ApproxAndAppendix.lean): Section 3 and Appendix
  (`cov-time-final.tex:492-525, 603-659`): `pairIntersectionProb`, `chainApproxProb`,
  `kesslerSchiffUnionApprox`, `fullPairApproxProb`, Kessler–Schiff De Morgan derivation
  (`kesslerSchiff_deMorgan_derivation`), independence exactness (`chainApproxProb_eq_of_iIndepSet`,
  `fullPairApproxProb_eq_of_iIndepSet`), nested-chain exactness (`chainApproxProb_eq_of_nested_desc`,
  `chainApproxProb_eq_of_nested_asc` and a.e. variants), `P_n` endpoint exactness and middle-node
  prefix/suffix reductions (`pathGraph_hittingEvent_pos`, `pathGraph_hittingEvent_prefix_inter`,
  `pathGraph_hittingEvent_suffix_inter`, `pathGraph_chainApprox_start_zero_eq`,
  `pathGraph_chainApprox_nonstart_zero_eq`, `pathGraph_chainApprox_start_last_eq`,
  `pathGraph_chainApprox_nonstart_last_eq`), Appendix nested blowup formula and witness
  (`fullPairApproxProb_of_nested_desc`, `fullPairApproxProb_gt_one_witness`), `Fin 4`
  counterexample to the subset-of-last claim (`chainApprox_subset_of_last_not_exact_counterexample`),
  and joint non-vacuity checks across `diamondGraph`, `completeGraph (Fin 3)`, `cycleGraph 5`, and
  `pathGraph 4`.
