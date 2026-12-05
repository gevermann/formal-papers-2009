# The Triangle and the Open Triangle (`arXiv:0907.1959v1`)

Formalization in Lean 4 of Gady Kozma's paper *"The triangle and the open triangle"* (`arXiv:0907.1959v1`), proving that for homogeneous Bernoulli bond percolation on any countable connected vertex-transitive graph, the triangle condition implies the open triangle condition.

## Scope

- **Scope**: Formalizes every definition, lemma, and theorem of `arXiv:0907.1959v1` on `SimpleGraph V` over a countable vertex type `V` equipped with the homogeneous Bernoulli bond percolation measure `SimpleGraph.bondMeasure p` (`p : unitInterval`). Both the finite-cluster spectral decomposition ($B_n$, $S_n = \sqrt{B_n}$) and the infinite-cluster exterior tail bound are proved, so the main implication (`HasBondTriangle G p → HasOpenBondTriangle G p`) holds unconditionally for all $p \in [0, 1]$, together with the converse implication on connected locally finite countable graphs.

## Module Map

- [`Papers/arxiv_0907_1959.lean`](Papers/arxiv_0907_1959/): Root umbrella module re-exporting all submodules.
- [`Papers/arxiv_0907_1959/Defs.lean`](Papers/arxiv_0907_1959/Defs.lean): Two-point connectivity bounds, extended-real and real triangle diagram kernels $Q_{G, p}(v, w)$, closed bond triangle conditions `HasBondTriangleAt` and `HasBondTriangle`, vertex-transitivity invariance, and the $\ell^2(V)$ column vector `bondTwoPointL2`.
- [`Papers/arxiv_0907_1959/OpenTriangle.lean`](Papers/arxiv_0907_1959/OpenTriangle.lean): Closed graph-metric balls `closedBall`, open bond triangle conditions `HasOpenBondTriangleAt` and `HasOpenBondTriangle`, FKG neighbor comparison inequality, proof that the open triangle condition implies the closed triangle condition on connected locally finite countable graphs, and a sharpness counterexample on $K_{1, \infty}$.
- [`Papers/arxiv_0907_1959/AutomorphismL2.lean`](Papers/arxiv_0907_1959/AutomorphismL2.lean): Unitary operators `l2Isometry` on $\ell^2(V)$ induced by graph isomorphisms, basis/support actions, almost-orthogonality of distant translates (`exists_radius_abs_inner_l2Isometry_lt`), and a disconnected sharpness counterexample.
- [`Papers/arxiv_0907_1959/OperatorSqrt.lean`](Papers/arxiv_0907_1959/OperatorSqrt.lean): Bounded positive operator square root `posOpSqrt` on real Hilbert spaces constructed via Hilbert-space complexification and $C^*$-algebra continuous functional calculus (`CFC.sqrt`), uniqueness, and commutation with commuting operators.
- [`Papers/arxiv_0907_1959/ClusterOperator.lean`](Papers/arxiv_0907_1959/ClusterOperator.lean): Cluster-size restricted two-point kernels $B_n(v, w)$, exact cluster-size decomposition with infinite-cluster kernel $B_\infty(v, w)$, Schur's test boundedness of `clusterCardOp` on $\ell^2(V)$, Aizenman–Newman positivity, and automorphism commutation.
- [`Papers/arxiv_0907_1959/MainTheorem.lean`](Papers/arxiv_0907_1959/MainTheorem.lean): Positive square-root operators $S_n = \sqrt{B_n}$, quadratic-form decomposition, finite- and infinite-cluster exterior tail bounds, and Kozma's Main Theorem (`hasOpenBondTriangleAt_of_hasBondTriangleAt`, `hasOpenBondTriangle_of_hasBondTriangle`, and `hasBondTriangle_iff_hasOpenBondTriangle`).

## Main Declarations (`namespace Papers.arxiv_0907_1959`)

| Paper Reference (`main.tex`) | Lean Declaration(s) | Summary |
|:--- |:--- |:--- |
| Section 1, eq. (1) | `HasBondTriangleAt`, `HasBondTriangle`, `hasBondTriangle_iff_forall_of_isVertexTransitive` | Closed bond triangle condition $Q_{G, p}(v, v) < \infty$ and vertex-transitivity invariance |
| Section 1, lines 65–73 | `HasOpenBondTriangleAt`, `HasOpenBondTriangle`, `hasOpenBondTriangle_implies_hasBondTriangle` | Open bond triangle condition $\lim_{R \to \infty} \sup_{w \notin B(v, R)} Q_{G, p}(v, w) = 0$ and FKG implication to closed triangle condition |
| Section 2, Definition, eq. (4) | `l2Isometry`, `l2Isometry_single`, `support_l2Isometry` | Unitary representation of graph automorphisms on $\ell^2(V)$ |
| Section 2, Lemma, eq. (5) | `exists_radius_abs_inner_l2Isometry_lt` | Almost-orthogonality $\lvert\langle \Phi_\varphi f, f \rangle\rvert < \delta$ for automorphisms mapping $v$ outside $B(v, R)$ |
| Section 2, lines 194–223 | `bondTwoPointL2`, `clusterCardOp`, `isPositive_clusterCardOp`, `posOpSqrt`, `clusterCardSqrtOp` | $\ell^2(V)$ column vectors, bounded positive cluster-size operators $B_n$, and positive square roots $S_n = \sqrt{B_n}$ |
| Section 1, Theorem (lines 78–82) | `hasOpenBondTriangleAt_of_hasBondTriangleAt`, `hasOpenBondTriangle_of_hasBondTriangle`, `hasBondTriangle_iff_hasOpenBondTriangle` | Main theorem: on a countable connected vertex-transitive graph, the triangle condition implies the open triangle condition |

## Source & Attribution

- **Title**: *The triangle and the open triangle*
- **Author(s)**: Gady Kozma
- **Copyright**: Copyright © 2009 Gady Kozma (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0907.1959 (`arXiv:0907.1959v1`); arXiv math.PR (2009)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
