# Joint-Sparse Recovery from Multiple Measurements (`arXiv:0904.2051v1`)

## Source & Attribution

- **Title**: *Joint-sparse recovery from multiple measurements*
- **Author(s)**: Ewout van den Berg, Michael P. Friedlander
- **Copyright**: Copyright © 2009 Ewout van den Berg, Michael P. Friedlander (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0904.2051 (`arXiv:0904.2051v1`); DOI: https://doi.org/10.1109/TIT.2010.2043876; IEEE Transactions on Information Theory, 56(5):2516-2527, 2010
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization of Ewout van den Berg and Michael P. Friedlander, *Joint-sparse recovery from multiple measurements* (`arXiv:0904.2051v1`), together with a companion geometric module in [`PaperLib/Geometry/Convex/OrthantSubspaceIntersections.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Convex/OrthantSubspaceIntersections.lean) establishing Thomas M. Cover's combinatorial theorem on the maximum number $C(n, d)$ of orthant interiors intersected by a linear subspace in $\mathbb{R}^n$.

All theorems and proofs are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Module Map

| Module | Paper Section | Key Formalized Results |
| :--- | :--- | :--- |
| [`Papers/arxiv_0904_2051.lean`](Papers/arxiv_0904_2051/) | Umbrella | Public re-export of all seven paper modules |
| [`Papers/arxiv_0904_2051/Defs.lean`](Papers/arxiv_0904_2051/Defs.lean) | Sections 1–2 | Core definitions: `vecSupport`, `l1Seminorm`, `l2Seminorm`, `realSign`, `SameSignPattern`, `IsL0Minimizer`, `UniqueL0Recovery`, `IsL1Minimizer`, `UniqueL1Recovery`, `UniformL1RecoveryOn`, `crossPolytope`, `crossPolytopeFace`, `mappedCrossPolytope`, `recoverableSignPatterns`, `l1RecoveryProb`, `IsL1DualFeasible`, `IsL1KKTDual`, `SignedGeneralLinearPosition` |
| [`Papers/arxiv_0904_2051/Basic.lean`](Papers/arxiv_0904_2051/Basic.lean) | Sections 1–2 | MMV model $AX_0 = B$, spark & general linear position (`uniqueL0Recovery_of_spark`, `spark_eq_of_generalPosition`), cross-polytope characterization (`l1Ball_eq_crossPolytope`), sign-pattern invariance (`uniqueL1Recovery_iff_of_sameSignPattern`), recovery rate $P_{\ell_1}(A, \mathcal{I})$ (`l1RecoveryProbCard_eq_avg`), null-space condition (`uniformL1RecoveryOn_iff_nullSpace`), KKT & Fuchs strict dual certificate (`isL1Minimizer_iff_exists_kktDual`, `uniqueL1Recovery_of_strictDualCertificate`, `uniqueL1Recovery_iff_exists_kktDual_of_signedGeneralPosition`) |
| [`Papers/arxiv_0904_2051/SumOfRowNorms.lean`](Papers/arxiv_0904_2051/SumOfRowNorms.lean) | Section 3.1 | Sum-of-row-norms $\ell_{1,\|\cdot\|}$ (`sumOfRowNorms`), null-space characterization (`uniformRowNormRecoveryOn_iff_nullSpace`), counterexample to the literal all-nonzero-columns quantifier in Theorem 3.1 (`thm31_all_nonzero_cols_counterexample`), $\ell_{1,1}$ column-wise decomposition (`uniqueL11Recovery_iff_forall_col_uniqueL1Recovery`), Theorem 3.2 invariance of uniform recovery (`uniformRowNormRecoveryOn_iff_uniformL1RecoveryOn`, `uniformL11RecoveryOn_of_uniformRowNormRecoveryOn`) |
| [`Papers/arxiv_0904_2051/L12Optimality.lean`](Papers/arxiv_0904_2051/L12Optimality.lean) | Subsection 3.1.1 | $\ell_{1,2}$ mixed norm (`l12Norm`), Frobenius inner product & Lagrangian duality (`matrixInner`, `l12Lagrangian`), block row subdifferential (`l12RowSubdiff`), Theorem 3.3 KKT optimality (`isL12Minimizer_iff_exists_primalDualOptimal`) and strict dual-certificate sufficient conditions (`uniqueL12Recovery_of_suffCond`, `unique_isL12Minimizer_of_suffCond`) |
| [`Papers/arxiv_0904_2051/L12Counterexamples.lean`](Papers/arxiv_0904_2051/L12Counterexamples.lean) | Section 3.2 | Construction 1 diagonal & reduced counterexamples where $\ell_{1,1}$ succeeds while $\ell_{1,2}$ fails (`uniqueL11Recovery_and_not_isL12Minimizer_diagonal`, `uniqueL11Recovery_and_not_isL12Minimizer_reduced`, `exists_construction1_witness`), Construction 2 two-column family $X_0(\gamma) = [(1-\gamma)s, \gamma f]$ where $\ell_{1,2}$ succeeds while $\ell_{1,1}$ fails (`exists_pos_uniqueL12Recovery_and_not_uniqueL11Recovery`), Corollary 3.4 magnitude dependence (`exists_same_nonzeroRowFinset_and_signPattern_l12_sep`) |
| [`Papers/arxiv_0904_2051/BoostedL1.lean`](Papers/arxiv_0904_2051/BoostedL1.lean) | Section 4 | $\ell_{1,1}$ rate $P_{\ell_{1,1}}(A, \mathcal{I}, r) = [P_{\ell_1}(A, \mathcal{I})]^r$ (`l11RecoveryProb_eq_pow`), monotone degradation in $r$ (`l11RecoveryProb_anti_in_r`, `l11RecoveryProb_strictAnti_in_r`), restricted system $A_{\mathcal{I}} \bar{X} = B$ (`frobeniusResidual_eq_zero_iff_submatrixCols_mul_eq`, `eq_restrictRows_of_submatrixCols_mul_eq`), Boosted $\ell_1$ sequential loop & exactness (`BoostedL1LoopSucceeds`, `boostedL1_reconstructs_exact`, `boostedL1_recovers_of_col_uniqueL1Recovery`), Boosted $\ell_1$ rate $P_{\ell_1^B}(A, \mathcal{I}, r) = 1 - [1 - P_{\ell_1}(A, \mathcal{I})]^r$ (`boostedL1RecoveryProb_eq`) |
| [`Papers/arxiv_0904_2051/ReMBo.lean`](Papers/arxiv_0904_2051/ReMBo.lean) | Section 5 | ReMBo-$\ell_1$ algorithm & ideal spark threshold (`ReMBoSucceedsWithWeights`, `ReMBoSucceeds`, `ReMBoSucceedsSpark`, `rembo_reconstructs_exact_of_spark`), Boosted $\ell_1$ specialization (`rembo_coordWeights_iff_boostedL1Succeeds`), sign-pattern generation (`card_subspaceSignPatterns_le_maxOrthantIntersections`, `card_remboSignPatterns_le_maxOrthantIntersections`, `card_subspaceSignPatterns_eq_two_pow_of_surjective`), model $P_{\mathrm{subr}}(A, \mathcal{I}, r)$ (`remboModelProb`, `remboModelProb_nonneg`, `remboModelProb_le_one`, `remboModelProb_eq_of_le_card`), pigeonhole bounds (`exists_recoverable_of_card_gt_lost_faces`, `exists_recoverable_of_two_mul_card_gt_lost_faces`), Theorem 5.1 (`cover_orthant_theorem`), Corollary 5.2 (`cover_orthant_complement_symmetry`, `cover_orthant_halfspace_two_mul`), Corollary 5.3 counterexamples & repairs (`cor53_counterexample_low_dim`, `cor53_counterexample_rank_deficient`, `cor53_repaired_full_row_rank`, `cor53_repaired_generalPosition`, `cor53_repaired_hyperplane`), polar cone & external angle (`remboPolarCone`, `strictPolarCone_subset_interior_remboPolarCone`, `interior_remboPolarCone_eq_strictPolarCone`, `mem_strictOrthant_mulVec_iff_strictPolar`, `externalAngleFraction`), mutual coherence (`minColCoherence`, `maxColCoherence_eq_mutualCoherence`) |
| [`PaperLib/Geometry/Convex/OrthantSubspaceIntersections.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Convex/OrthantSubspaceIntersections.lean) | Section 5.1 | Paper-independent formalization of Cover's orthant-subspace intersection count $C(n, d)$, Pascal recurrence, complementary symmetry, and general-position / hyperplane criteria |

## Scope & Notes

- Every mathematical definition, lemma, proposition, theorem, and corollary in Sections 1–5 of `arXiv:0904.2051v1` is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Sections 3.3, 4.1, and 5.3 of the source preprint report Monte Carlo simulations (SDPT3/CVX recovery curves on random $20 \times 80$ Gaussian matrices) illustrating the theoretical recovery-rate formulas formalized in Sections 3–5.
- Three mathematical overstatements in the compiled source — the unsigned general-position uniqueness claim in Subsection 2.3 (`vdBergFriedlander09.tex:352–357`), the all-nonzero-columns quantifier in Theorem 3.1 (`vdBergFriedlander09.tex:376–388`), and the second disjunct of Corollary 5.3 (`vdBergFriedlander09.tex:1124–1129`) — are documented with explicit counterexamples and sharp repairs in [Formalization Notes](#formalization-notes), [`Basic.lean`](Papers/arxiv_0904_2051/Basic.lean), [`SumOfRowNorms.lean`](Papers/arxiv_0904_2051/SumOfRowNorms.lean), and [`ReMBo.lean`](Papers/arxiv_0904_2051/ReMBo.lean).

## Formalization Notes

Source: Ewout van den Berg and Michael P. Friedlander, *Joint-sparse recovery from multiple measurements*, `arXiv:0904.2051v1` (`vdBergFriedlander09.tex`).

### 1. Subsection 2.3 — General Position and KKT Uniqueness (`vdBergFriedlander09.tex:352–357`)

### Statement in Source
Subsection 2.3 states:
> When the columns of $A$ are in general position (i.e., no $k+1$ columns of $A$ span the same $k-1$ dimensional hyperplane for $k \leq n$) we can weaken this condition by noting that for such $A$, the solution of \eqref{Eq:L1} is always unique, thus making the existence of a $y$ that satisfies~\eqref{Eq:KKTNSC} for $x_0$ a necessary and sufficient condition for $\ell_1$ to recover $x_0$.

### Mathematical Issue
Standard linear general position (`Matrix.InGeneralLinearPosition`, meaning every $\min(m, n) \times \min(m, n)$ submatrix of $A \in \mathbb{R}^{m \times n}$ has nonzero determinant) does not imply that the $\ell_1$ minimization problem has a unique solution or that KKT dual feasibility suffices for unique recovery. For example, take $m = 2$, $n = 3$,
$$A = \begin{bmatrix} 1 & 0 & 1/2 \\ 0 & 1 & 1/2 \end{bmatrix}, \qquad x_0 = \begin{bmatrix} 1 \\ 1 \\ 0 \end{bmatrix}, \qquad y = \begin{bmatrix} 1 \\ 1 \end{bmatrix}.$$
Every $2 \times 2$ submatrix of $A$ is nonsingular (`Matrix.InGeneralLinearPosition`), and $y$ satisfies the KKT conditions $A^T y = (1, 1, 1)^T$ for $x_0$ (`IsL1KKTDual`), yet $x_1 = (0, 0, 2)^T$ also satisfies $A x_1 = (1, 1)^T = A x_0$ with $\|x_1\|_1 = 2 = \|x_0\|_1$. Uniqueness holds under *signed* general position (`SignedGeneralLinearPosition`), which additionally excludes any $m + 1$ columns $\pm a_j$ lying on a common affine hyperplane $\{v \mid v^T y = 1\}$.

### Formalized Counterexample and Sharp Repair
- **Counterexample**: `Papers.arxiv_0904_2051.not_uniqueL1Recovery_of_inGeneralLinearPosition_counterexample` in [`Basic.lean`](Papers/arxiv_0904_2051/Basic.lean) verifies `A.InGeneralLinearPosition`, `IsL1KKTDual A x₀ y`, and `¬UniqueL1Recovery A x₀`.
- **Repaired Theorem**: `Papers.arxiv_0904_2051.uniqueL1Recovery_iff_exists_kktDual_of_signedGeneralPosition` in [`Basic.lean`](Papers/arxiv_0904_2051/Basic.lean) proves that under `SignedGeneralLinearPosition A`, $x_0$ is uniquely recovered by $\ell_1$ minimization if and only if a KKT dual multiplier $y$ exists.

### 2. Theorem 3.1 (`vdBergFriedlander09.tex:376–388`)

### Statement in Source
Theorem 3.1 states:
> Let $A$ be an $m \times n$ matrix, $k$ be a positive integer, $\mathcal{I} \subseteq \{1, \ldots, n\}$ be a fixed index set, and $\|\cdot\|$ be any vector norm on $\mathbb{R}^k$. Then every $n \times k$ matrix $X$ with row support $\mathrm{Supp}_{\mathrm{row}}(X) \subseteq \mathcal{I}$ is uniquely recovered by $\ell_{1,\|\cdot\|}$ if and only if
> $$\sum_{j \in \mathcal{I}} \|Z^{j\rightarrow}\| < \sum_{j \in \mathcal{I}^c} \|Z^{j\rightarrow}\|$$
> for every $n \times k$ matrix $Z$ whose columns are nonzero vectors in $\ker(A)$.

### Mathematical Issue
While uniform recovery implies the strict inequality whenever all columns of $Z$ are nonzero vectors in $\ker(A)$ (`nullSpace_all_nonzero_cols_of_uniformRowNormRecoveryOn`), the converse fails when $k \ge 3$ and $\|\cdot\|$ is not separable across columns: a nonzero matrix $Z_0 \in \mathbb{R}^{n \times k} \setminus \{0\}$ with $AZ_0 = 0$ can have one or more zero columns while still violating the strict row-norm inequality.

Concretely, take $m = 4$, $n = 7$, $k = 4$, $\mathcal{I} = \{1, 2, 3\}$, the full-rank matrix
$$A = \begin{bmatrix} 3 & 3 & 3 & -4 & 0 & 0 & 0 \\ 3 & 3 & -3 & 0 & -4 & 0 & 0 \\ 3 & -3 & 3 & 0 & 0 & -4 & 0 \\ -3 & 3 & 3 & 0 & 0 & 0 & -4 \end{bmatrix} \in \mathbb{R}^{4 \times 7},$$
and the norm $\|v\| = \max(|v_1|, |v_2|, |v_3|) + |v_4|$ on $\mathbb{R}^4$. For every $Z \in \mathbb{R}^{7 \times 4}$ whose four columns are all nonzero elements of $\ker(A)$, the first three columns satisfy $\sum_{j \in \mathcal{I}} \max_{1 \le \ell \le 3} |Z_{j,\ell}| \le \sum_{j \in \mathcal{I}^c} \max_{1 \le \ell \le 3} |Z_{j,\ell}|$ while the fourth nonzero column satisfies $\sum_{j \in \mathcal{I}} |Z_{j,4}| < \sum_{j \in \mathcal{I}^c} |Z_{j,4}|$, so $\sum_{j \in \mathcal{I}} \|Z^{j\rightarrow}\| < \sum_{j \in \mathcal{I}^c} \|Z^{j\rightarrow}\|$ holds strictly. However, the nonzero matrix
$$Z_0 = \begin{bmatrix} 4 & 0 & 0 & 0 \\ 0 & 4 & 0 & 0 \\ 0 & 0 & 4 & 0 \\ 3 & 3 & 3 & 0 \\ 3 & 3 & -3 & 0 \\ 3 & -3 & 3 & 0 \\ -3 & 3 & 3 & 0 \end{bmatrix} \in \mathbb{R}^{7 \times 4} \setminus \{0\}$$
satisfies $AZ_0 = 0$ (with zero fourth column) and $\sum_{j \in \mathcal{I}} \|Z_0^{j\rightarrow}\| = 12 = \sum_{j \in \mathcal{I}^c} \|Z_0^{j\rightarrow}\|$, so uniform recovery on $\mathcal{I}$ fails.

### Formalized Counterexample and Sharp Repair
- **Counterexample**: `Papers.arxiv_0904_2051.thm31_all_nonzero_cols_counterexample` in [`SumOfRowNorms.lean`](Papers/arxiv_0904_2051/SumOfRowNorms.lean) constructs $(A, \mathcal{I}, \|\cdot\|)$ with $\mathrm{rank}(A) = 4$ and verifies both the strict inequality on all $Z \in \mathbb{R}^{7 \times 4}$ with all columns nonzero in $\ker(A)$ and the failure of `UniformRowNormRecoveryOn` via $Z_0$.
- **Repaired Theorem**: `Papers.arxiv_0904_2051.uniformRowNormRecoveryOn_iff_nullSpace` in [`SumOfRowNorms.lean`](Papers/arxiv_0904_2051/SumOfRowNorms.lean) establishes the exact characterization by quantifying over all nonzero matrices $Z \in \mathbb{R}^{n \times k} \setminus \{0\}$ with $AZ = 0$.

### 3. Corollary 5.3 (`vdBergFriedlander09.tex:1124–1129`)

### Statement in Source
Corollary 5.3 states:
> A hyperplane $\mathcal{H}$ in $\mathbb{R}^n$, defined as the range of $V = [v_1, v_2, \ldots, v_d]$, intersects the maximum number of orthants $C(n, d)$ whenever $\mathrm{rank}(V) = n$, or when $e_i \notin \mathrm{range}(V)$ for $i = 1, \ldots, n$.

### Mathematical Issue
As stated for arbitrary $d$ and $n$, the second disjunct ($e_i \notin \mathrm{range}(V)$ for all $i = 1, \ldots, n$) is not sufficient to guarantee that $\mathrm{range}(V)$ intersects $C(n, d)$ strict orthants:

1. **Subspaces of dimension $d < n - 1$**: Take $n = 4$, $d = 2$, and
   $$V = \begin{bmatrix} 1 & 0 \\ 1 & 0 \\ 0 & 1 \\ 0 & 1 \end{bmatrix} \in \mathbb{R}^{4 \times 2}.$$
   Here $\mathrm{rank}(V) = 2 = d$ and $e_i \notin \mathrm{range}(V)$ for every $i \in \{1, 2, 3, 4\}$ (since every vector in $\mathrm{range}(V)$ satisfies $x_1 = x_2$ and $x_3 = x_4$). However, $\mathrm{range}(V)$ intersects only $4$ strict orthants in $\mathbb{R}^4$, whereas $C(4, 2) = 2\bigl(\binom{3}{0} + \binom{3}{1}\bigr) = 8$.
2. **Rank-deficient $V$ ($\mathrm{rank}(V) < d$)**: Take $n = 3$, $d = 2$, and
   $$V = \begin{bmatrix} 1 & 2 \\ 1 & 2 \\ 0 & 0 \end{bmatrix} \in \mathbb{R}^{3 \times 2}.$$
   Here $e_i \notin \mathrm{range}(V)$ for $i = 1, 2, 3$, yet $\mathrm{range}(V)$ lies inside $\{x \in \mathbb{R}^3 \mid x_3 = 0\}$ and intersects $0 < 6 = C(3, 2)$ strict orthants.

### Formalized Counterexamples and Sharp Repairs
- **Counterexamples**:
  - `Papers.arxiv_0904_2051.cor53_counterexample_low_dim` in [`ReMBo.lean`](Papers/arxiv_0904_2051/ReMBo.lean) verifies the $4 \times 2$ counterexample ($\dim \mathrm{range}(V) = 2$, $e_i \notin \mathrm{range}(V)$ for all $i$, and at most $4 < 8 = C(4, 2)$ strict orthants intersected).
  - `Papers.arxiv_0904_2051.cor53_counterexample_rank_deficient` in [`ReMBo.lean`](Papers/arxiv_0904_2051/ReMBo.lean) verifies the $3 \times 2$ rank-1 counterexample ($e_i \notin \mathrm{range}(V)$ for all $i$, and $0 < 6 = C(3, 2)$ strict orthants intersected).
- **Repaired Theorems**:
  - **Full row rank $\mathrm{rank}(V) = n$**: `Papers.arxiv_0904_2051.cor53_repaired_full_row_rank` in [`ReMBo.lean`](Papers/arxiv_0904_2051/ReMBo.lean) verifies the first disjunct ($\mathrm{rank}(V) = n \implies n \le d$ and $\mathrm{range}(V)$ intersects all $2^n = C(n, d)$ strict orthants).
  - **General $1 \le d \le n$**: `Papers.arxiv_0904_2051.cor53_repaired_generalPosition` in [`ReMBo.lean`](Papers/arxiv_0904_2051/ReMBo.lean) (proved via `Geometry.orthantIntersectionCount_range_eq_max_of_matrixRowsInGeneralPosition` in [`PaperLib/Geometry/Convex/OrthantSubspaceIntersections.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Convex/OrthantSubspaceIntersections.lean)) establishes that $\mathrm{range}(V)$ attains the maximum $C(n, d)$ strict orthant intersections whenever all $d \times d$ row submatrices of $V$ are nonsingular.
  - **Hyperplane case $d = n - 1$ ($n \ge 2$)**: `Papers.arxiv_0904_2051.cor53_repaired_hyperplane` in [`ReMBo.lean`](Papers/arxiv_0904_2051/ReMBo.lean) (proved via `Geometry.orthantIntersectionCount_hyperplane_eq_max` in [`PaperLib/Geometry/Convex/OrthantSubspaceIntersections.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Convex/OrthantSubspaceIntersections.lean)) establishes that when $\dim \mathrm{range}(V) = n - 1$, $\mathrm{range}(V)$ attains the maximum $C(n, n - 1)$ strict orthant intersections whenever $e_i \notin \mathrm{range}(V)$ for all $i = 1, \ldots, n$.
