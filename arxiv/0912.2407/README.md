# Formalization of *Gaussian Covariance faithful Markov Trees* (`arXiv:0912.2407v1`)

## Formalization Notes

All references below are to the compiled LaTeX source `main.tex` (`arXiv:0912.2407v1`, December 14, 2009).

### 1. Path Sign Exponent in Theorem 4 and Eqs. (11), (12), (14), and (16)

- **Source location**: Section 4, Theorem 4 (`main.tex:318-322`), Eq. (11) in the proof of Lemma 5(ii) (`main.tex:373`), Eq. (12) in Example 1 (`main.tex:435`), Eq. (14) (`main.tex:493`), and Eq. (16) (`main.tex:522`).
- **Note**: For a simple path $p = (u_0, \ldots, u_n)$ of edge length $|p| = n$, the displayed formulas write the sign factor as $(-1)^{|p|+1}$ (for example, `main.tex:493` writes $(-1)^{1+1}$ for a single edge $(u', v')$ of length $1$, and `main.tex:373`, `main.tex:435`, and `main.tex:522` carry the same exponent). In the cofactor expansion of a positive-definite matrix inverse, a path of $n = |p|$ edges permutes $n + 1$ vertices cyclically, contributing the cofactor sign $(-1)^n = (-1)^{|p|}$ rather than $(-1)^{|p|+1}$.
- **Counterexample**: Consider the $2 \times 2$ symmetric positive-definite matrix
  $$M = \begin{pmatrix} 1 & 1/2 \\ 1/2 & 1 \end{pmatrix}, \qquad M^{-1} = \begin{pmatrix} 4/3 & -2/3 \\ -2/3 & 4/3 \end{pmatrix}.$$
  The unique simple path $p$ from $0$ to $1$ in the support graph of $M$ has length $|p| = 1$, edge product $|M|_p = 1/2$, $|M \setminus p| = 1$, and $|M| = 3/4$. The true entry is $M^{-1}_{0,1} = -2/3 = (-1)^1 \cdot (1/2) \cdot \frac{1}{3/4}$, whereas $(-1)^{|p|+1} |M|_p \frac{|M \setminus p|}{|M|} = (-1)^2 \cdot \frac{2}{3} = +2/3 \neq -2/3$. (Similarly, for $u = v$, the trivial path has $|p| = 0$ and sign $(-1)^0 = +1$, giving $M^{-1}_{0,0} = 4/3$.)
- **Formalization**:
  - Counterexample: `Papers.arxiv_0912_2407.errata_kgraphs_sign_counterexample` (`Papers/arxiv_0912_2407/MainTheorem.lean`).
  - Amended statement: `Papers.arxiv_0912_2407.inv_apply_eq_sum_path` (`Papers/arxiv_0912_2407/PathInverse.lean`), using `(-1 : ℝ) ^ p.1.length`. The nonvanishing deductions in Theorem 3, Lemma 5(ii), and Example 1 are unaffected because $(-1)^{|p|} \neq 0$ for every path $p$.

### 2. Omitted Path Sign Factor in the First Unnumbered Remark (Section 4, Even Cycles)

- **Source location**: Section 4, first unnumbered Remark (`main.tex:385-389`).
- **Note**: For a covariance graph $G_0$ that is an even cycle ($|V| = 2k$) with strictly positive entries on all edges of $G_0$ (informally described in the remark as all entries of $\Sigma$ being positive), the first unnumbered Remark (`main.tex:387`) displays
  $$k_{uv} = \sigma_{|p_1|} \frac{|\Sigma \setminus p_1|}{|\Sigma|} + \sigma_{|p_2|} \frac{|\Sigma \setminus p_2|}{|\Sigma|}$$
  without the sign factors $(-1)^{|p_1|}$ and $(-1)^{|p_2|}$ (inheriting Theorem 4's sign convention and also conflating the parity of $k$ with the parity of path lengths between $u$ and $v$). Because both simple paths $p_1, p_2$ between distinct vertices $u$ and $v$ have lengths of the same parity ($|p_1| + |p_2| = 2k$, so $|p_1| \equiv |p_2| \pmod 2$), the two sign factors agree: $(-1)^{|p_1|} = (-1)^{|p_2|} = \pm 1$. Whenever $u$ and $v$ are connected by odd-length paths (for any $k \ge 2$, for instance adjacent vertices on $C_6$ with $k = 3$, $|p_1| = 1$, and $|p_2| = 5$, or on $C_4$ with $k = 2$, $|p_1| = 1$, and $|p_2| = 3$), both signs are $-1$, so $k_{uv} < 0$ rather than a positive sum.
- **Counterexample**: Let $S \in \mathbb{R}^{6 \times 6}$ be the symmetric positive-definite circulant covariance matrix of the $6$-cycle $C_6$ ($|V| = 2 \cdot 3$, $k = 3$ odd) with diagonal entries $S_{ii} = 1$, cycle-edge entries $S_{ij} = 1/4 > 0$, and $0$ elsewhere. Every entry of $S$ is nonnegative (and positive on all edges of $C_6$), yet $S^{-1}_{0,1} = -14/45 < 0$.
- **Formalization**:
  - Counterexample: `Papers.arxiv_0912_2407.errata_even_cycle_sign_counterexample` (`Papers/arxiv_0912_2407/MainTheorem.lean`).
  - Amended statement: `Papers.arxiv_0912_2407.even_cycle_supportGraph_inv_eq_top` (`Papers/arxiv_0912_2407/PathInverse.lean`), which retains the shared sign $(-1)^{|p_1|} = (-1)^{|p_2|} \neq 0$ and establishes that $k_{uv} \neq 0$ for all $u \neq v$ (for all connected graphs in which all simple paths between each pair of distinct vertices share the same length parity—in particular all connected bipartite graphs and all even cycles—with strictly positive edge covariances), so the concentration graph is complete.

## Source & Attribution

- **Title**: *Gaussian Covariance faithful Markov Trees*
- **Author(s)**: Dhafer Malouche, Bala Rajaratnam
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/0912.2407 (`arXiv:0912.2407v1`); arXiv math.PR (December 14, 2009)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization establishes in Lean 4, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), the mathematical results of Dhafer Malouche and Bala Rajaratnam, *"Gaussian Covariance faithful Markov Trees"* (`arXiv:0912.2407v1`, December 14, 2009).

Specifically, for any nondegenerate multivariate Gaussian random vector $\mathbf{X}_V \sim \mathcal{N}_{|V|}(\mu, \Sigma)$ ($\Sigma$ symmetric positive definite) whose covariance graph $G_0 = (V, E_0)$ is a tree—or, more generally, a forest (a union of tree connected components)—the distribution of $\mathbf{X}_V$ is covariance faithful to $G_0$ (Theorem 3): for every pairwise disjoint triple $(A, B, S)$ of vertex subsets,
$$S \text{ separates } A \text{ and } B \text{ in } G_0 \iff \mathbf{X}_A \perp\!\!\!\perp \mathbf{X}_B \mid \mathbf{X}_{V \setminus (A \cup B \cup S)}.$$

## Module Structure

- **`Papers/arxiv_0912_2407.lean`** — Root entry point re-exporting all formalization modules.
- **`Papers/arxiv_0912_2407/GraphPrelims.lean`** (Sections 2 & 4) — Simple paths, vertex separation (`IsVertexSeparator`, `IsMinimalVertexSeparator`, `SimpleGraph.Separates`), preservation of acyclicity and tree connected components under induced subgraphs (Lemma 1, `isTree_connectedComponent_induce_of_isAcyclic`), and minimal subpath extraction avoiding a non-separating vertex set (`exists_minimal_subpath_avoiding`).
- **`Papers/arxiv_0912_2407/PathInverse.lean`** (Section 4) — Support graphs of matrices (`supportGraph`), edge-product path weights (`pathWeight`), the Jones–West path-sum expansion of the adjugate and matrix inverse (Theorem 4, `adjugate_apply_eq_sum_path`, `inv_apply_eq_sum_path`), connected-component reachability and tree-clique duality between covariance and concentration graphs (Lemma 5, `adj_supportGraph_inv_of_isTree_connectedComponent`, `adj_supportGraph_of_isTree_connectedComponent`), and completeness of the concentration graph for even cycles with strictly positive edge covariances (first unnumbered Remark, Section 4, `main.tex:385-389`, `even_cycle_supportGraph_inv_eq_top`).
- **`Papers/arxiv_0912_2407/GaussianMarkov.lean`** (Sections 3 & 4) — Concentration and covariance graphs (Eqs. (1) and (2)), intersection, global Markov, and faithfulness properties (Eqs. (3)–(8)), complementation equivalence for covariance global Markov (Proposition 2, `isCovarianceGlobalMarkov_iff_alt`) and dual covariance faithfulness (Definition 6, `isCovarianceFaithful_iff_alt`), marginalization of covariance graphs (second unnumbered Remark, Section 4, `main.tex:538-539`, `covarianceGraph_restrictCoords_multivariateGaussian_eq`), Schur-complement and block-factorization characterizations of Gaussian conditional independence (Eqs. (13) and (15), `blockCondIndep_pair_multivariateGaussian_iff_submatrix_inv_eq_zero`, `blockCondIndep_multivariateGaussian_iff_forall_pair`), the covariance intersection property (Eq. (5), `satisfiesCovarianceIntersection_multivariateGaussian`), and the covariance global Markov property (Eq. (6), `isCovarianceGlobalMarkov_multivariateGaussian`).
- **`Papers/arxiv_0912_2407/MainTheorem.lean`** (Section 4) — Law-transfer bridge (`blockCondIndep_of_hasLaw_iff`, `isCovarianceFaithful_of_hasLaw_iff`), the main covariance-faithfulness theorem for multivariate Gaussians on forests and trees (Theorem 3, `isCovarianceFaithful_multivariateGaussian_of_isAcyclic`, `isCovarianceFaithful_multivariateGaussian_of_isTree`, and random-vector variants `isCovarianceFaithful_of_hasLaw_multivariateGaussian_of_isAcyclic`, `isCovarianceFaithful_of_hasLaw_multivariateGaussian_of_isTree`), the explicit 8-vertex covariance tree witness (Example 1, Figures 1 and 2, `exampleEightTree_isTree`, `exampleEightCov_posDef`, `exampleEight_not_blockCondIndep`), the 3-vertex path concentration-graph marginal witness (second unnumbered Remark, Section 4, `main.tex:538-539`, `remarkOne_concentration_induced_ne`), and compiling counterexamples for the two sign discrepancies documented in `## Formalization Notes`.

## Source Notes

Two sign discrepancies in intermediate path-sum display formulas (Theorem 4 together with Eqs. (11), (12), (14), and (16), and the first unnumbered Remark in Section 4 at `main.tex:385-389` of `arXiv:0912.2407v1`) are documented with amended statements and verified counterexamples in `## Formalization Notes`. Neither discrepancy affects the validity of Proposition 2, Theorem 3, Lemma 5, or Example 1.
