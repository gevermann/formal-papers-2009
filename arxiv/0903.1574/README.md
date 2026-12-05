# Fixed-Point Theorem for Integral-Type Contractions Depending on Another Function (`arXiv:0903.1574v1`)

Lean 4 formalization of S. Moradi, *"Fixed-Point Theorem For Mappings Satisfying a General Contractive Condition Of Integral Type Depended an Another Function"* (`arXiv:0903.1574v1`).

## Formalization Notes

All compiled theorem, remark, and example statements in `arXiv:0903.1574v1` hold as stated under the standard fixed-point convention that complete metric spaces are nonempty (`[Nonempty X]`). Below we record one intermediate proof-step discrepancy inside the proof of Theorem 2.1, together with a machine-checked counterexample to that intermediate claim and the direct argument used to establish Theorem 2.1 unconditionally.

### 1. Proof of Theorem 2.1 (`main.tex`, lines 182 and 309–310): Continuity of $S$

- **Source location**: `arXiv:0903.1574v1`, `main.tex`, Section 2, proof of Theorem 2.1, line 182 (*"From (4) $S$ is continuous..."*) and Step 4, lines 309–310 (*"Since $S$ is continuous and (28) is holds, $\lim_{k \to \infty} S^{n(k)+1}(x) = Sb$."*).
- **Note**: Unlike Branciari's contraction inequality (1), Inequality (4) involves the generalized Ćirić quantity
  $$m'(Tx, Ty) = \max\left\{ d(Tx, Ty),\; d(Tx, TSx),\; d(Ty, TSy),\; \frac{d(Tx, TSy) + d(Ty, TSx)}{2} \right\},$$
  whose self-displacement terms $d(Tx, TSx)$ and $d(Ty, TSy)$ remain bounded away from zero at a point of discontinuity of $S$. Consequently, the hypotheses of Theorem 2.1 (even with $T = \mathrm{id}$, $\varphi \equiv 1$, and $X = \mathbb{R}$) do not imply that $S$ is continuous.
- **Machine-checked counterexample on genuine carriers**: On the nonempty complete metric space $X = \mathbb{R}$, let $T = \mathrm{id}_{\mathbb{R}}$, $\varphi(t) = 1$, $k = 1/2 \in [0, 1)$, and define $S : \mathbb{R} \to \mathbb{R}$ (`kannanDiscontinuousMap`) by
  $$S(x) = \begin{cases} 0 & \text{if } x \le 2, \\ -\tfrac{1}{2} & \text{if } x > 2. \end{cases}$$
  In `Papers.arxiv_0903_1574.moradi_discontinuous_counterexample`, Lean verifies that $(X, k, S, T, \varphi)$ satisfies every standing and local hypothesis of Theorem 2.1 (including sequential convergence of $T$), while `¬ Continuous kannanDiscontinuousMap` holds because $\lim_{x \to 2^+} S(x) = -1/2 \neq 0 = S(2)$.
- **Unconditional proof of Theorem 2.1**: No continuity hypothesis on $S$ is needed for Theorem 2.1 (`moradi_fixedPoint_theorem`). For any convergent Picard sequence (or subsequence) on $\mathrm{range}(T)$ with $z_k \to z_*$ and $z_{k+1} \to z_*$, applying the integral contraction inequality directly to the pair $(z_k, z_*)$ and passing to the limit using the continuity of $u \mapsto \int_0^u \varphi(t)\,dt$ on $[0, \infty)$ yields $\int_0^{d(z_*, S_T z_*)} \varphi(t)\,dt \le k \int_0^{d(z_*, S_T z_*)} \varphi(t)\,dt$, whence $S_T z_* = z_*$ (`IsRhoadesIntegralContraction.dist_apply_eq_zero_of_tendsto_iterate`). Together with completeness of $\mathrm{range}(T)$ (`IsSubseqConvergentMap.completeSpace_range`), this establishes Theorem 2.1 in full generality as stated.

## Source & Attribution

- **Title**: *Fixed-Point Theorem For Mappings Satisfying a General Contractive Condition Of Integral Type Depended an Another Function*
- **Author**: S. Moradi (Faculty of Science, Department of Mathematics, Arak University, Arak, Iran)
- **Source Preprint**: `arXiv:0903.1574v1` (submitted 2009-03-09), https://arxiv.org/abs/0903.1574
- **Copyright**: Copyright © 2009 S. Moradi (retained under the source license)
- **Source License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`)
  - Deed: https://creativecommons.org/licenses/by/3.0/
  - Legal code: https://creativecommons.org/licenses/by/3.0/legalcode
- **Disclaimer of Warranties**: The source work is provided under CC BY 3.0 without warranties of any kind (see Sections 5–6 of the CC BY 3.0 legal code for the disclaimer of warranties and limitation of liability).
- **Adaptation Notice**: The Lean 4 formalization modules (`Papers/arxiv-0903.1574.lean` and `Papers/arxiv-0903.1574/*.lean`) and companion documentation (`README.md`) constitute an AI-generated mathematical formalization adapted and modified from the source preprint above.
- **Non-Endorsement**: Nothing in this formalization constitutes or implies endorsement by S. Moradi or any licensor.

## Scope

Every compiled definition, theorem, remark, and example in `arXiv:0903.1574v1` is formalized unconditionally in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`), with zero custom axioms, megatheorems, or conditional hypotheses. All paper declarations live inside `namespace Papers.arxiv_0903_1574`. Routine nonemptiness of the ambient complete metric space (`[Nonempty X]`) is made explicit in fixed-point existence statements.

## Mathematical Summary

Given a complete metric space $(X, d)$, a contraction factor $k \in [0, 1)$, a nonnegative locally Lebesgue-integrable kernel $\varphi : [0, \infty) \to [0, \infty)$ satisfying $\int_0^\varepsilon \varphi(t)\,dt > 0$ for every $\varepsilon > 0$ (`IsPositiveIntegralKernel`, proved equivalent to integrability on every compact subset of $[0, \infty)$), and an auxiliary self-mapping $T : X \to X$, Moradi studies mappings $S : X \to X$ satisfying

$$
\int_0^{d(TSx, TSy)} \varphi(t)\,dt \le k \int_0^{m'(Tx, Ty)} \varphi(t)\,dt \qquad \text{for all } x, y \in X,
$$

where

$$
m'(Tx, Ty) = \max\left\{ d(Tx, Ty),\; d(Tx, TSx),\; d(Ty, TSy),\; \frac{d(Tx, TSy) + d(Ty, TSx)}{2} \right\}.
$$

When $T$ is continuous, injective, and subsequentially convergent (`IsSubseqConvergentMap T`), the image $\mathrm{range}(T)$ is closed—hence complete—in $X$, and conjugating $S$ onto $\mathrm{range}(T)$ produces a Rhoades Ćirić-integral-type contraction (`IsRhoadesIntegralContraction`). Consequently, $S$ admits a unique fixed point $b \in X$; if $T$ is moreover sequentially convergent (`IsSeqConvergentMap T`), then $\lim_{n \to \infty} S^n x = b$ for every starting point $x \in X$.

## Section-to-Module Mapping

| Paper Location (`arXiv:0903.1574v1`) | Mathematical Content | Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 1, Theorem 1.1 (`main.tex`, lines 99–112) | Branciari's (2002) integral-type contraction fixed-point theorem | `PaperLib.Topology.FixedPoint.IntegralContraction`, `Papers.arxiv_0903_1574.MainTheorem` | `IsBranciariContraction`, `branciari_fixedPoint_theorem`, `isPositiveIntegralKernel_iff_integrableOn_isCompact` |
| Section 1, Theorem 1.2 (`main.tex`, lines 117–130) | Rhoades's (2003) Ćirić-integral-type fixed-point theorem | `PaperLib.Topology.FixedPoint.IntegralContraction`, `Papers.arxiv_0903_1574.MainTheorem` | `IsRhoadesIntegralContraction`, `rhoades_fixedPoint_theorem` |
| Section 1, Definition 1.3 (`main.tex`, lines 144–151) | Sequentially convergent and subsequentially convergent mappings | `Papers.arxiv_0903_1574.Defs` | `IsSeqConvergentMap`, `IsSubseqConvergentMap`, `IsSubseqConvergentMap.completeSpace_range`, `IsSeqConvergentMap.tendsto_of_tendsto_comp` |
| Section 2, Theorem 2.1 (`main.tex`, lines 163–319) | Main fixed-point and Picard-iteration convergence theorem for $T$-dependent integral contractions, together with Steps 1–4 orbit properties | `Papers.arxiv_0903_1574.Defs`, `Papers.arxiv_0903_1574.MainTheorem` | `depCiricMax`, `rangeConjMap`, `moradi_fixedPoint_theorem`, `moradi_existsUnique_fixedPt`, `moradiFixedPoint`, `tendsto_iterate_moradiFixedPoint`, `tendsto_dist_comp_iterate_succ`, `isBounded_range_comp_iterate`, `cauchySeq_comp_iterate` |
| Section 2, Remark 2.2 (`main.tex`, lines 320–328) | Reduction of Theorem 2.1 at $T = \mathrm{id}$ to Rhoades's Theorem 1.2 | `Papers.arxiv_0903_1574.MainTheorem` | `moradi_id_integral_ineq_iff`, `rhoades_of_moradi_id` |
| Section 2, Example 2.3 (`main.tex`, lines 332–347) | $S(x) = 4\sqrt{x}$ and $T(x) = \ln(e \cdot x)$ on $[1, \infty)$: unique fixed point $b = 16$, failure of Rhoades's condition at $(1, 4)$, and verification of Theorem 2.1 with $\varphi \equiv 1, k = 1/2$ | `Papers.arxiv_0903_1574.Example` | `moradiExampleS`, `moradiExampleFixedPt`, `not_isRhoadesIntegralContraction_moradiExampleS`, `moradiExampleT`, `moradiExample_integral_ineq`, `moradiExample_via_main_theorem`, `tendsto_iterate_moradiExampleS` |
