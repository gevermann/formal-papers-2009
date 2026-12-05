# Pricing Strategies for Viral Marketing on Social Networks (`arXiv:0902.3485v1`)

This directory contains a complete, `sorry`-free Lean 4 formalization of David Arthur, Rajeev Motwani, Aneesh Sharma, and Ying Xu, *"Pricing strategies for viral marketing on Social Networks"* (`arXiv:0902.3485v1`), verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Pricing strategies for viral marketing on Social Networks*
- **Author(s)**: David Arthur, Rajeev Motwani, Aneesh Sharma, Ying Xu
- **Copyright**: Copyright © 2009 David Arthur, Rajeev Motwani, Aneesh Sharma, Ying Xu (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0902.3485v1 (`arXiv:0902.3485v1`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live under `namespace Papers.arxiv_0902_3485` and are exported via `Papers/arxiv_0902_3485.lean`.

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_0902_3485/Model.lean` | General buyer decision model (`BuyerModel`), adaptive and non-adaptive pricing strategies, cascade dynamics, cashback net profit, path segments (`IsPathSegment`), free reachability (`FreeReachable`), and model complexity (`HasModelComplexity`, `modelComplexity`). |
| `Papers/arxiv_0902_3485/PathSegment.lean` | Product uniform threshold measure lemmas and general two-endpoint structural analysis of cascades on path segments. |
| `Papers/arxiv_0902_3485/ICM.lean` | Independent Cascade Model (`icmBuyerModel`, `ICMCostFn`, `twoCouponCostFn`) and model-complexity bounds (Lemma 1 Parts 1–3) plus witness `icm_literal_div_step_impossible`. |
| `Papers/arxiv_0902_3485/LTM.lean` | Linear Threshold Model (`ltmBuyerModel`, `LTMInfluenceFn`) and model-complexity bound (Lemma 2) plus witness `ltm_literal_inverted_ratio_counterexample`. |
| `Papers/arxiv_0902_3485/KleitmanWest.lean` | Self-contained proof of the Kleitman–West theorem (Fact 1, `kleitman_west_min_deg_three`), `maxLeafNum`, and `IsTwoApproxMaxLeaf`. |
| `Papers/arxiv_0902_3485/MaxLeaf.lean` | Spanning-tree leaf lower bound in terms of degree-`≥ 3` vertices (Lemma 3, `maxLeafNum_ge_deg3_div_eight_add_one`). |
| `Papers/arxiv_0902_3485/GoodVertices.lean` | Good vertices (`goodVertices`), spanning-tree leaf lower bound in terms of good vertices (Lemma 4, `maxLeafNum_ge_good_div_25_add_one`), `2`-approximate max-leaf existence (`exists_twoApproxMaxLeaf`), and primitive-path decomposition (`exists_primitivePath_decomp`). |
| `Papers/arxiv_0902_3485/Percolation.lean` | Live-edge percolation characterization of `ICM` (`LiveReachable`, `mem_finalActive_icm_iff_liveReachable`), two-coupon rounding (`expectedRevenue_le_twoCouponStrategy`), and finite-support threshold integration. |
| `Papers/arxiv_0902_3485/ApproxAlg.lean` | `StrategyMaxLeaf` revenue lower bound (Lemma 5), adaptive revenue upper bound (Lemma 6), `600 * K`-competitiveness (Theorem 1), adaptivity gap upper bound (Corollary 1), cashback net-profit guarantee, and Lemma 6 edge-case witnesses. |
| `Papers/arxiv_0902_3485/AdaptivityGap.lean` | Explicit 6-vertex social network (`sixVertexGraph`) establishing the `17/16 = 1.0625` adaptivity-gap lower bound under the two-coupon `ICM` (`p = 1/2`). |
| `Papers/arxiv_0902_3485/FourLayerReduction.lean` | Four-layer reduction graph `fourLayerGraph`, structural characterization of optimal two-coupon strategies (Lemmas 7 and 8), exact optimal revenue formula (`fourLayer_optNonAdaptiveRevenue_eq`), and non-regular counterexample `lemma8_fails_nonregular_bounded_degree`. |
| `Papers/arxiv_0902_3485/FourRegularize.lean` | Degree-`≤ 4` bound on `3SAT-3` sparse independent-set graphs (`sparseIndependentSet_deg_le_four`) and exact polynomial-time `4`-regularization via two copies plus `K_{3,4} + (2,3)` gadgets (`FourRegularize.fourRegularize`). |
| `Papers/arxiv_0902_3485/Hardness.lean` | Graph-isomorphism invariance (`optNonAdaptiveRevenue_icm_eq_of_iso`), executable four-layer graph construction (`FourLayerCslib.fourLayerCslibGraph`), polynomial-time many-one reduction `threeSATThreeToTwoCoupon`, and NP-hardness of optimal two-coupon `ICM` pricing (Theorem 2, `twoCouponOptimalStrategy_npHard`). |

## Source-to-Lean Map

All source references point to `main.tex` of `arXiv:0902.3485v1`.

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Section 2 (`main.tex:274-383`): formal viral-marketing model, adaptive/non-adaptive strategies, cashback net profit, model complexity $K = L / ((1 - f) c q)$ | `BuyerModel`, `AdaptiveStrategy`, `NonAdaptiveStrategy`, `expectedRevenue`, `expectedNetProfit`, `optAdaptiveRevenue`, `optNonAdaptiveRevenue`, `IsPathSegment`, `HasModelComplexity`, `modelComplexity` |
| Definition 1 (`main.tex:399-408`): Independent Cascade Model `ICM(C)` | `ICMCostFn`, `icmBuyerModel`, `twoCouponCostFn` |
| Lemma 1 (`main.tex:410-422`): complexity of `ICM(C)` (bounded, Lipschitz, step function) | `icm_bounded_complexity`, `icm_lipschitz_complexity`, `icm_step_complexity` |
| Definition 2 (`main.tex:493-504`): Linear Threshold Model `LTM(B)` | `LTMInfluenceFn`, `ltmBuyerModel` |
| Lemma 2 (`main.tex:506-509`): complexity $O(1 / K)$ of `LTM(B)` | `ltm_hasModelComplexity` |
| `StrategyMaxLeaf` (`main.tex:548-565`) and Definition 3 (`main.tex:569-572`): good vertices | `strategyMaxLeafRealization`, `strategyMaxLeafWeight`, `strategyMaxLeafExpectedRevenue`, `goodVertices` |
| Fact 1 (`main.tex:585-589`): Kleitman–West theorem | `kleitman_west_min_deg_three` |
| Lemma 3 (`main.tex:594-598`): spanning tree with $\ge n_3 / 8 + 1$ leaves | `maxLeafNum_ge_deg3_div_eight_add_one` |
| Lemma 4 (`main.tex:667-670`): spanning tree with $\ge g / 25 + 1$ leaves | `maxLeafNum_ge_good_div_25_add_one`, `twoApproxMaxLeaf_leaves_ge` |
| Lemma 5 (`main.tex:714-718`): `StrategyMaxLeaf` revenue lower bound | `strategyMaxLeaf_expectedRevenue_ge` |
| Lemma 6 (`main.tex:754-758`): optimal adaptive revenue upper bound | `optAdaptiveRevenue_le` |
| Theorem 1 (`main.tex:778-782`): `StrategyMaxLeaf` is $O(K)$-competitive ($600 K$) | `strategyMaxLeaf_competitive` |
| Corollary 1 (`main.tex:790-793`): adaptivity gap is $O(K)$ ($\le 600 K$) | `adaptivityGap_le` |
| Cashback net-profit guarantee (`main.tex:795-800`) | `expectedNetProfit_ge_of_cashback`, `strategyMaxLeaf_cashback_competitive` |
| 6-vertex adaptivity-gap lower bound (`main.tex:804-812`): adaptive $17/8$ vs non-adaptive $2$ (factor $17/16 = 1.0625$) | `sixVertexGraph`, `sixVertexAdaptiveStrategy`, `sixVertexAdaptive_expectedRevenue`, `sixVertex_optNonAdaptiveRevenue_eq`, `adaptivityGap_six_vertex_example` |
| Four-layer reduction graph (`main.tex:1035-1065`) and Lemma 7 (`main.tex:1076-1079`) | `FourLayerVertex`, `fourLayerGraph`, `fourLayer_opt_v2_free_and_covered` |
| Lemma 8 (`main.tex:1108-1110`): optimal free subset of $V_1$ is a minimum vertex cover | `fourLayer_expectedRevenue_of_vertexCover_general`, `fourLayer_expectedRevenue_of_vertexCover`, `fourLayer_opt_isMinVertexCover`, `fourLayer_optNonAdaptiveRevenue_eq` |
| Theorem 2 (`main.tex:1138-1140`): NP-hardness of optimal two-coupon `ICM` pricing | `TwoCouponPricingInstance`, `encTwoCouponPricingInstance`, `TwoCouponOptimalStrategy`, `threeSATThreeToTwoCoupon`, `computableInPolyTime_threeSATThreeToTwoCoupon`, `threeSATThreeToTwoCoupon_mem_iff`, `twoCouponOptimalStrategy_npHard` |

## Upstream Reuse

The NP-hardness reduction in `FourRegularize.lean` and `Hardness.lean` directly builds on `CslibFrontier` polynomial-time complexity theory (`Cslib.Complexity.NPHard`, `Cslib.Complexity.ThreeSATThree_npHard`, `Cslib.Complexity.SAT.toSparseIndependentSet`, `Cslib.Complexity.IndependentSet.toVertexCover`, `Cslib.Complexity.Graph`, and `Turing.MultiTapeTM.ComputableInPolyTime`), and `Model.lean` reuses `Cslib.GameTheory.Network` types alongside `Mathlib` graph theory and measure theory.

## Formalization Notes

During formalization of `main.tex` (`arXiv:0902.3485v1`), four minor statement adjustments were needed so that every theorem holds without implicit caveats. Each adjustment is accompanied by a compiling witness under standard Lean axioms showing why the literal wording fails as written, together with the sharp formalization of the intended claim:

1. **Step-function condition in Lemma 1 Part 3 (`main.tex:417-420`, `arXiv:0902.3485v1`):** The source writes the $n$-step regularity condition on $[0, 1]$ as $C(x) = C(y)$ whenever $\lfloor x / n \rfloor = \lfloor y / n \rfloor$. Because $\lfloor x / n \rfloor = 0$ for every $x \in [0, 1]$ whenever $n \ge 2$, the literal condition forces $C$ to be constant on $[0, 1]$, contradicting $C(0) = 1$ and $C(1) = 0$ (witness: `Papers.arxiv_0902_3485.icm_literal_div_step_impossible`). The intended step condition $\lfloor n x \rfloor = \lfloor n y \rfloor$ is formalized in `Papers.arxiv_0902_3485.icm_step_complexity`.

2. **Acceptance inequality in the Linear Threshold Model (`main.tex:499-503`, `arXiv:0902.3485v1`):** Definition 2 handles free offers ($x = 0$) separately—a node always accepts when offered the product for free—and writes the purchase condition at positive price $x > 0$ as $B(x) \ge \alpha / \theta$, where $\alpha \in [0, 1]$ is the fraction of active neighbors and $\theta \sim U[0, 1]$ is the buyer threshold. With this inverted ratio, higher active-neighbor fraction $\alpha$ makes purchase *harder* rather than easier; in particular, for the valid influence function $B \equiv 1/2$ and full neighborhood adoption $\alpha = 1$, we have $1 / \theta \ge 1 > 1/2 = B(x)$ for all $\theta \in (0, 1]$, so the purchase probability at every positive price $x > 0$ is $0$ (witness: `Papers.arxiv_0902_3485.ltm_literal_inverted_ratio_counterexample`, showing `unitMeasure.real {θ | 0 < θ ∧ 1 / θ ≤ 1 / 2} = 0`), violating Condition 5 and Lemma 2. Formalizing the intended monotonicity condition $\theta \le \alpha B(x)$ for $x > 0$ (while retaining automatic acceptance at $x = 0$, matching the discussion at `main.tex:478-485`) restores Condition 5 and yields the explicit complexity bound `Papers.arxiv_0902_3485.ltm_hasModelComplexity` (using `sSup` over $x \in (0, 1]$ for $K = \sup_{x \in (0, 1]} x \cdot B(x)$ so continuity of $B$ is not needed).

3. **Edge cases in Lemma 6 (`main.tex:754-773`, `arXiv:0902.3485v1`):** The source states the optimal adaptive revenue upper bound as $O(L \cdot g)$ via the intermediate estimate $n_3 + (g - n_3) L$, which omits two boundary regimes:
   - On connected graphs with no degree-$\ge 3$ vertices (such as $K_2$ or cycles), $g = 0$ while optimal revenue can be strictly positive (witness: `Papers.arxiv_0902_3485.lemma6_literal_fails_zero_good`).
   - When $0 < L < 1$, the $n_3$ term can exceed any constant multiple of $L \cdot g$ (witness: `Papers.arxiv_0902_3485.lemma6_literal_fails_small_L`).
   Requiring $1 \le L$ in `HasModelComplexity` (satisfied automatically by `ICM` and `LTM`, where $L \ge 1$) and writing $\max(g, 1)$ in Lemmas 5 and 6 (`strategyMaxLeaf_expectedRevenue_ge`, `optAdaptiveRevenue_le`) resolves both edge cases cleanly and yields the unconditional explicit competitive ratio `600 * modelComplexity L f c q` in Theorem 1 (`strategyMaxLeaf_competitive`) and Corollary 1 (`adaptivityGap_le`) for every finite connected graph with $|V| \ge 2$.

4. **Regularity hypothesis in Appendix 6.1 / Lemma 8 (`main.tex:1014, 1020-1022, 1042, 1108-1132`, `arXiv:0902.3485v1`):** The proof of Lemma 8 (`main.tex:1042, 1126-1128`) assumes every vertex $v \in V_1$ has exact degree $d$ in $G'$, whereas the setup (`main.tex:1014, 1059`) states only bounded degree $d$. Without $d$-regularity, Lemma 8 does not hold: on an explicit 11-vertex graph of maximum degree $4$, a non-minimum vertex cover of size $4$ strictly outperforms the unique minimum vertex cover of size $3$ (witness: `Papers.arxiv_0902_3485.lemma8_fails_nonregular_bounded_degree`). We therefore prove Lemma 8 (`fourLayer_opt_isMinVertexCover` and `fourLayer_optNonAdaptiveRevenue_eq`) for $d$-regular graphs ($d \ge 1$) and compose the NP-hardness reduction for Theorem 2 (`twoCouponOptimalStrategy_npHard`) with an explicit polynomial-time $4$-regularization (`FourRegularize.fourRegularize`, using two copies of $H$ linked by `K_{3,4} + (2,3)` gadgets) starting from `ThreeSATThree`. Two minor typographical slips in Appendix 6.1—the swapped `< p` / `≥ p` branches in `main.tex:1020-1022` (compared to the prose at `main.tex:1029-1030`) and "minimized" for "maximized" at `main.tex:1131`—are likewise aligned with the intended definitions in `twoCouponCostFn` and `fourLayer_opt_isMinVertexCover`.
