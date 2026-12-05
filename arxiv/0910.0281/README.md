# Hypergraphic LP Relaxations for Steiner Trees (`arXiv:0910.0281`)

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Deeparnab Chakrabarty, Jochen Koenemann, and David Pritchard, *"Hypergraphic LP Relaxations for Steiner Trees"* (`arXiv:0910.0281`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero megatheorems. All results in the paper — partition uncrossing and basic-solution sparsity (Section 2), equivalence of the hypergraphic LP relaxations `(P)`, `(P')`, `(S)`, `(D)` and equivalence with the bidirected cut relaxation `(B)` on quasibipartite instances (Section 3 & Appendix A), the $73/60$ integrality gap bound on uniformly quasibipartite instances (Section 4.1), the gainless MST theorem (Appendix B), and the $2\sqrt{2} - 1$ and $\sqrt{3}$ integrality gap bounds on general metric graphs (Section 4.2) — are proved in full under `namespace Papers.arxiv_0910_0281` and re-exported by [`Papers/arxiv-0910.0281.lean`](Papers/arxiv_0910_0281/). See `## Formalization Notes` below for a minor omitted nonnegativity hypothesis in the quoted hypergraph orientation theorem (`theorem:aloo`, `main.tex:2428-2436`) together with a compiling counterexample and sharp repair.

## Source & Attribution

- **Title**: *Hypergraphic LP Relaxations for Steiner Trees*
- **Author(s)**: Deeparnab Chakrabarty, Jochen Koenemann, David Pritchard
- **Copyright**: Copyright © 2009 Deeparnab Chakrabarty, Jochen Koenemann, David Pritchard (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0910.0281 (`arXiv:0910.0281`); arXiv:0910.0281
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv-0910.0281.lean`](Papers/arxiv_0910_0281/) | Top-level umbrella re-exporting all 13 submodules |
| [`Defs.lean`](Papers/arxiv_0910_0281/Defs.lean) | Partition ranks, `rankContrib`, `mergePartition`, `SteinerInstance`, `FullComponent`, `SteinerTree`, LPs `(P)`/`(P')`/`(S)`/`(D)`/`(B)` and duals, strong LP duality |
| [`TotalUnimodularity.lean`](Papers/arxiv_0910_0281/TotalUnimodularity.lean) | TU integrality, Ghouila–Houri (1962) characterization, Lemma `lemma:tu` (laminar lifting matrix TU) |
| [`PartitionUncrossing.lean`](Papers/arxiv_0910_0281/PartitionUncrossing.lean) | Section 2: `example:nonsubm`, `lemma:rc`, `lemma:pu`, `claim:talon`, Theorem `thm:1`, Corollary `corollary:structure` |
| [`Equivalence.lean`](Papers/arxiv_0910_0281/Equivalence.lean) | Sections 3.1–3.2: `claim:inter`, Theorems `theorem:p-pu-app`, `theorem:p-pu`, `theorem:spe` |
| [`BidirectedComparison.lean`](Papers/arxiv_0910_0281/BidirectedComparison.lean) | Lemma `lem:simple` (`OPT(B) ≤ OPT(D)`) and Lemma `lemma:3lps` (laminar optimal dual of `(D_D)`) |
| [`QuasibipartiteLifting.lean`](Papers/arxiv_0910_0281/QuasibipartiteLifting.lean) | Section 3.3: Lemma `lem:main-qb` (via `claim:primal` & `claim:dual`) and Theorem `theorem:lifting` (`OPT(B) = OPT(D)` on quasibipartite instances) |
| [`BasePolyhedron.lean`](Papers/arxiv_0910_0281/BasePolyhedron.lean) | Fujishige crossing-supermodular base polyhedron real feasibility |
| [`HypergraphOrientation.lean`](Papers/arxiv_0910_0281/HypergraphOrientation.lean) | Signed counterexample `not_fkk_signed`, Fujishige integrality, and sharp Theorem `theorem:aloo` (`fkk_orientation_iff`) |
| [`DirectedEquivalence.lean`](Papers/arxiv_0910_0281/DirectedEquivalence.lean) | Appendix A: Theorem `theorem:franky` (`OPT(P) = OPT(D)`), `all_hypergraphic_lps_eq`, `all_lps_eq_of_quasibipartite` |
| [`UniformlyQuasibipartite.lean`](Papers/arxiv_0910_0281/UniformlyQuasibipartite.lean) | Section 4.1: `RatioGreedy`, harmonic bound $H_5 - 1 + \dots \le 73/60$, Theorem `theorem:uniformly` (for `(P)` and `(B)`) |
| [`GainlessMST.lean`](Papers/arxiv_0910_0281/GainlessMST.lean) | Appendix B: Kruskal primal-dual (`exists_kruskal_dual`), Theorem `thm:locopt`, Contraction Lemma (`drop_le_drop_of_le`) |
| [`MetricLossBounds.lean`](Papers/arxiv_0910_0281/MetricLossBounds.lean) | Section 4.2 bounds: Euler-tour shortcutting (`mtst_le_two_optP`) and Karpinski–Zelikovsky loss bound (`fullCompLoss_le_half_cost`) |
| [`GeneralGapBounds.lean`](Papers/arxiv_0910_0281/GeneralGapBounds.lean) | Section 4.2 algorithms & theorems: `theorem:bound1828`, `claim:drop`, `claim:tf`, $\sqrt{3}$ gap (`theorem_sqrt3`), and non-degenerate witnesses |

## Paper-to-Lean 1:1 Coverage Map

All declarations live in `namespace Papers.arxiv_0910_0281`. Source line numbers refer to compiled `main.tex` (`arXiv:0910.0281`).

| Source item (`main.tex` lines) | Lean declaration(s) | Statement summary |
| :--- | :--- | :--- |
| Lemma `lem:simple` (L620–623) | `optB_le_optD` | $\mathrm{OPT}(\mathcal{B}) \le \mathrm{OPT}(\mathcal{D})$ for every Steiner tree instance |
| Definitions `definition:meet`, `definition:join`, `definition:merged` (L736–766, L909–918) | `Setoid` lattice (`⊓`, `⊔`), `mergePartition`, `part_meet_iff`, `inducesPartition_sup` | Partition refinement, meet, join, and merged partition $\pi[S]$ |
| Example `example:nonsubm` (L868–873) | `example_nonsubm` | Explicit 4-element counterexample showing $\mathrm{rc}^\pi_K$ is not submodular ($\mathrm{rc}^\pi_K + \mathrm{rc}^{\pi'}_K < \mathrm{rc}^{\pi \vee \pi'}_K + \mathrm{rc}^{\pi \wedge \pi'}_K$) |
| Theorem `thm:1` (L887–895) | `theorem_1` | Support of any basic feasible solution of `(P)` is uniquely determined by a maximal tight chain |
| Corollary `corollary:structure` (L902–904) | `corollary_structure` | Every basic feasible solution of `(P)` has at most $\lvert R \rvert - 1$ nonzero coordinates |
| Lemma `lemma:pu` / `eq:const` / `eq:coeff` (L956–968) | `partition_uncrossing_const`, `partition_uncrossing_coeff`, `rank_supermodular` | Partition uncrossing constant identity, coefficient inequality $\mathrm{rc}^{\pi \wedge \pi'}_K + \sum_i \mathrm{rc}^{\pi'[\pi_i]}_K \le r(\pi)\,\mathrm{rc}^{\pi'}_K + \mathrm{rc}^\pi_K$, and rank supermodularity |
| Lemma `lemma:rc` (L988–990) | `lemma_rc`, `rankContrib_eq_rank_sub_merge` | $r(K) = \mathrm{rc}^\pi_K + \sum_i r(K \cap \pi_i)$ and $\mathrm{rc}^\pi_K = r(\pi) - r(\pi[K])$ |
| Claim `claim:talon` & `eq:lincomb` (L1074–1082) | `claim_talon`, `eq_lincomb`, `ppty_quote`, `rowVec_mem_span_maximalTightChain` | Tight-row linear combination identity and spanning by a maximal tight chain |
| Theorem `theorem:p-pu` (L1143–1146, L1697–1700) | `optP'_eq_optP` | $\mathrm{OPT}(\mathcal{P}') = \mathrm{OPT}(\mathcal{P})$ for every Steiner tree instance |
| Theorem `theorem:p-pu-app` (L1155–1159) | `optP'_eq_optP_of_downClosed` | $\mathrm{OPT}(\mathcal{P}') = \mathrm{OPT}(\mathcal{P})$ for down-closed hypergraphs with non-decreasing costs |
| Claim `claim:inter` (L1177–1180) | `claim_inter` | Every $K$ in the support of a minimum-size optimal `(P)` solution has a tight partition separating any $r \in K$ |
| Theorem `theorem:spe` (L1205–1208, L1713–1716) | `isFeasibleP'_iff_isFeasibleS`, `optP'_eq_optS`, `SteinerInstance.optP'_eq_optS` | Feasible regions and optimal values of `(P')` and `(S)` coincide |
| Theorem `theorem:lifting` (L1241–1243, L1728–1731) | `optD_le_optB_of_quasibipartite`, `optB_eq_optD_of_quasibipartite` | $\mathrm{OPT}(\mathcal{B}) = \mathrm{OPT}(\mathcal{D})$ on quasibipartite Steiner tree instances |
| Lemma `lemma:3lps` (L1253–1255, L1740–1743) | `exists_opt_laminar_DD` | Existence of an optimal solution to `(D_D)` with laminar support |
| Lemma `lem:main-qb` (L1274–1278; with `claim:primal` L1374–1378 & `claim:dual` L1420–1422) | `exists_feasibleBD_of_laminar_DD` | Lifting a laminar feasible `(D_D)` solution to a feasible `(B_D)` solution of equal objective on quasibipartite instances |
| Lemma `lemma:tu` & Ghouila–Houri (L1481–1517) | `liftingDualMatrix_isTotallyUnimodular`, `isTotallyUnimodular_iff_ghouilaHouri` | Ghouila–Houri characterization and total unimodularity of the lifting dual constraint matrix |
| Theorem `theorem:uniformly` (L1843–1846) | `ratioGreedy`, `ratioGreedy_cost_le`, `theorem_uniformly`, `theorem_uniformly_bidirected` | `RatioGreedy` yields a Steiner tree of cost $\le \frac{73}{60}\mathrm{OPT}(\mathcal{P}) = \frac{73}{60}\mathrm{OPT}(\mathcal{B})$ on uniformly quasibipartite instances |
| Theorem `thm:locopt` (L1964–1967, L2482–2485) | `exists_kruskal_dual`, `optP_eq_mtst_of_gainless` | If $\mathrm{mtst}(G; c)$ is gainless, then $\mathrm{OPT}(\mathcal{P}) = \mathrm{mtst}(G; c)$ |
| Contraction Lemma (L2002) | `drop_le_drop_of_le` | Pointwise weight decrease never increases `drop d K` |
| Theorem `theorem:bound1828` (L1998–2046) | `mtst_le_two_optP`, `reducedOnePass`, `theorem_bound1828_of_order`, `theorem_bound1828` | Reduced One-Pass Heuristic yields a Steiner tree of cost $\le (2\sqrt{2}-1)\mathrm{OPT}(\mathcal{P})$ on metric instances |
| Karpinski–Zelikovsky loss bound (L2060–2070) | `SteinerInstance.IsLossForest`, `exists_min_lossForest`, `fullCompLoss_le_half_cost` | Every full component on a metric instance admits a loss forest of cost $\mathrm{loss}(K) \le C_K/2$ |
| Claim `claim:tf` (L2102–2121) | `claim_tf` | At termination of the Loss-Contracting Heuristic, $c(T_f) \le \frac{1+\alpha}{2}\mathrm{OPT}(\mathcal{P})$ |
| Claim `claim:drop` (L2123–2137) | `claim_drop` | Each loss contraction reduces terminal MST cost by at least $\mathrm{gain}_{T_i}(K_i; c) + \mathrm{loss}(K_i)$ |
| $\sqrt{3}$ Theorem (L2140–2157) | `reducedOnePassLoss`, `theorem_loss_alpha`, `theorem_sqrt3` | Loss-Contracting Heuristic ($\alpha = \sqrt{3}$) yields a Steiner tree of cost $\le \sqrt{3}\,\mathrm{OPT}(\mathcal{P})$ on metric instances |
| Theorem `theorem:franky` (L2419–2476; with Claim L2440–2442) | `optP_eq_optD`, `all_hypergraphic_lps_eq`, `all_lps_eq_of_quasibipartite` | $\mathrm{OPT}(\mathcal{P}) = \mathrm{OPT}(\mathcal{D})$ for every Steiner tree instance, unifying `(P)`, `(P')`, `(S)`, `(D)` (and `(B)` on quasibipartite instances) |
| Theorem `theorem:aloo` (L2428–2436) | `not_fkk_signed`, `fkk_orientation_iff` | Frank–Király–Király hypergraph orientation theorem (see `## Formalization Notes` for omitted $p \ge 0$ hypothesis) |
| Non-vacuity witnesses | `witness_uniformlyQuasibipartite`, `witness_gainless_metric` | Unconditional non-degenerate `Fin 4` instances (3 terminals, 1 Steiner vertex) jointly inhabiting the uniformly quasibipartite, complete metric, and gainless MST hypotheses |

## Formalization Notes

- **Omitted nonnegativity hypothesis in `theorem:aloo` (`main.tex:2428-2436`, `arXiv:0910.0281`)**: In Appendix A, `theorem:aloo` recalls the hypergraph orientation theorem of Frank, Király, and Király (*Combinatorica* 2003, [FKK03b]) for an integer-valued crossing supermodular set function $p : 2^R \to \mathbb{Z}$, stating that a hypergraph $H = (R, \mathcal{X})$ admits an orientation covering $p$ if and only if every partition $\pi$ of $R$ satisfies (a) $\sum_{K \in \mathcal{X}} \min\{1, \mathrm{rc}^\pi_K\} \ge \sum_{\pi_i \in \pi} p(\pi_i)$ and (b) $\sum_{K \in \mathcal{X}} \mathrm{rc}^\pi_K \ge \sum_{\pi_i \in \pi} p(R \setminus \pi_i)$, without explicitly stating that $p$ is nonnegative ($p \ge 0$). When $p$ is allowed to take negative values, the partition conditions (a) and (b) alone do not suffice: `Papers.arxiv_0910_0281.not_fkk_signed` in [`HypergraphOrientation.lean`](Papers/arxiv_0910_0281/HypergraphOrientation.lean) gives a concrete compiling counterexample under standard Lean axioms on $R = \mathrm{Fin}\,4$ with $\mathcal{X} = \varnothing$ and $p(\{0\}) = 1$, $p(\varnothing) = p(R) = 0$, and $p(U) = -1$ otherwise (which is crossing supermodular with actual crossing pair $\{0,1\}, \{1,2\}$ and satisfies (a) and (b) for every partition of $\mathrm{Fin}\,4$, yet admits no orientation covering $p$ since $p(\{0\}) = 1 > 0$). Restoring the standard nonnegativity hypothesis $\forall U,\; 0 \le p(U)$ yields the sharp theorem `Papers.arxiv_0910_0281.fkk_orientation_iff`. In the paper's proof of `theorem:franky` (`main.tex:2438`), $p(U) = M \ge 0$ when $r \in U \neq R$ and $p(U) = 0$ otherwise, so $p$ is manifestly nonnegative and `Papers.arxiv_0910_0281.optP_eq_optD` holds unconditionally as stated.
