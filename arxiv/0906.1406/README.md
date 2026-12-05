# Formalization of `arXiv:0906.1406v1` — *The Drazin Inverse of Linear Combinations of Two Idempotents in Banach Algebras*

## Formalization Notes

The notes below record a typographical block-entry discrepancy encountered when formalizing Shifang
Zhang and Junde Wu, *The Drazin inverse of the linear combinations of two idempotents in the Banach
algebra* (`arXiv:0906.1406v1`, `main.tex`). All main theorems,
corollaries, and remarks of the paper hold without modification.

### 1. Example 2.7 (`main.tex`, lines 373–395, `arXiv:0906.1406v1`)

- **Compiled source statement**: For bounded operators $S, T \in B(\ell_2)$ satisfying $T S \ne 0$,
  Example 2.7 defines
  $$A = \begin{pmatrix} S & 0 \\ 0 & 0 \end{pmatrix} \in B(\ell_2 \oplus \ell_2), \qquad
    B = \begin{pmatrix} 0 & 0 \\ T & 0 \end{pmatrix} \in B(\ell_2 \oplus \ell_2),$$
  sets $H_2 = \ell_2 \oplus \ell_2$, writes on lines 381–383
  $$P = \begin{pmatrix} I & 0 \\ 0 & 0 \end{pmatrix} \in B(H_2 \oplus H_2), \qquad
    Q = \begin{pmatrix} I & A \\ B & 0 \end{pmatrix} \in B(H_2 \oplus H_2),$$
  notes $B A \ne 0$ and $(B A)^2 = A B = 0$ on line 385, and states $P^2 = P$, $Q^2 = Q$, and
  $P Q P = P$ on line 387.
- **Note**: For $Q_{\mathrm{printed}} = \begin{pmatrix} I & A \\ B & 0 \end{pmatrix}$, block
  multiplication gives
  $$Q_{\mathrm{printed}}^2 = \begin{pmatrix} I + A B & A \\ B & B A \end{pmatrix}
    = \begin{pmatrix} I & A \\ B & B A \end{pmatrix}.$$
  Whenever $T S \ne 0$, we have $B A = \begin{pmatrix} 0 & 0 \\ T S & 0 \end{pmatrix} \ne 0$, so
  the $(2, 2)$ block entry of $Q_{\mathrm{printed}}^2$ is nonzero whereas that of
  $Q_{\mathrm{printed}}$ is $0$, yielding $Q_{\mathrm{printed}}^2 \ne Q_{\mathrm{printed}}$.
- **Lean counterexample on the paper's Hilbert-space operator algebra**: Modeled on
  `ell2Quad →L[ℂ] ell2Quad` ($H_2 \oplus_2 H_2$ with $\ell_2 = \ell^2(\mathbb{N}, \mathbb{C})$) in
  `Papers/arxiv_0906_1406/OperatorModels.lean` (namespace `Papers.arxiv_0906_1406`):
  - `Papers.arxiv_0906_1406.ContinuousLinearMap.zeroCornerBlock_sq` and
    `Papers.arxiv_0906_1406.ContinuousLinearMap.not_isIdempotentElem_zeroCornerBlock`: for every
    `S T : ell2Space →L[ℂ] ell2Space` with `T * S ≠ 0`, `zeroCornerBlock S T` is not idempotent.
  - `Papers.arxiv_0906_1406.ContinuousLinearMap.mul_self_one_ne_zero_ell2Space` and
    `Papers.arxiv_0906_1406.ContinuousLinearMap.not_isIdempotentElem_zeroCornerBlock_one`:
    concrete specialization at $S = T = I_{\ell_2} \in B(\ell_2)$, satisfying
    $T S = I_{\ell_2} \ne 0$.
- **Amended operator and verified conclusions**: Replacing the $(2, 2)$ block entry $0$ by $B A$,
  $$Q = \begin{pmatrix} I & A \\ B & B A \end{pmatrix}$$
  (`Papers.arxiv_0906_1406.ContinuousLinearMap.nilpotentCornerBlock S T`), satisfies $Q^2 = Q$
  because $A B = 0$ and $(B A)^2 = 0$
  (`Papers.arxiv_0906_1406.ContinuousLinearMap.isIdempotentElem_nilpotentCornerBlock`), while
  preserving $P Q P = P$
  (`Papers.arxiv_0906_1406.ContinuousLinearMap.fstBlockProj_mul_nilpotentCornerBlock_mul_fstBlockProj`)
  and every formula and conclusion on lines 387–395 (`Papers/arxiv_0906_1406/GroupInverse.lean`:
  `Papers.arxiv_0906_1406.ContinuousLinearMap.drazinInverse_fstBlockProj_add_nilpotentCornerBlock`,
  `Papers.arxiv_0906_1406.ContinuousLinearMap.fstBlockProj_add_nilpotentCornerBlock_defect`,
  `Papers.arxiv_0906_1406.ContinuousLinearMap.drazinIndex_fstBlockProj_add_nilpotentCornerBlock`,
  and
  `Papers.arxiv_0906_1406.ContinuousLinearMap.not_isGroupInvertible_fstBlockProj_add_nilpotentCornerBlock`).

## Source & Attribution

- **Title**: *The Drazin inverse of the linear combinations of two idempotents in the Banach algebra* (arXiv metadata title: *The Drazin inverse of the linear combinations of two idempotents in the Banach algebras*)
- **Author(s)**: Shifang Zhang and Junde Wu
- **Copyright**: Copyright © 2009 Shifang Zhang and Junde Wu (retained under CC BY 3.0)
- **Source**: https://arxiv.org/abs/0906.1406 (`arXiv:0906.1406v1`, submitted 2009-06-07; published in *Linear Algebra and its Applications*, 436 (2012), 3132–3138; local TeX source in `main.tex`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`: https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided under CC BY 3.0 without warranties of any kind (see Sections 5–6 of https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_0906_1406.lean` and `Papers/arxiv_0906_1406/*.lean`) and accompanying `README.md` are an AI-generated formalization adapted from the source preprint; mathematical statements and proofs have been translated into Lean 4, and no endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Root umbrella & namespace**: `Papers/arxiv_0906_1406.lean` (all paper declarations live in `namespace Papers.arxiv_0906_1406`).
- **Coverage**: All theorems, corollaries, remarks, and operator-algebra examples in `arXiv:0906.1406v1` (Sections 1 and 2 of `main.tex`) are formalized with `0` `sorry`s.
- **Foundations**: Reuses `IsDrazinInverseOf`, `IsDrazinInvertible`, `IsGroupInvertible`, `drazinInverse`, and `drazinIndex` from `PaperLib.RingTheory.GeneralizedInverse.Drazin`, together with `Mathlib`'s complex Hilbert-space and $C^*$-algebra operator libraries (`lp (fun _ : ℕ ↦ ℂ) 2`, `WithLp 2`, `EuclideanSpace ℂ (Fin 5)`, and `ContinuousLinearMap`).

## Mathematical Overview

1. **Algebraic Preliminaries and Idempotent Difference Identities (`Preliminaries.lean`)**:
   - Establishes similarity invariance of idempotents, Drazin invertibility, group invertibility, `drazinInverse`, and `drazinIndex` under unit conjugation, as well as scalar-multiple invariance $(c x)^D = c^{-1} x^D$ and $\mathrm{ind}(c x) = \mathrm{ind}(x)$ for nonzero scalars $c$ over a field.
   - Proves the squared-absorption characterization of Drazin inverses, the unit-index criterion $\mathrm{ind}(x) = 0 \iff x^D x = 1$, the group-inverse equivalence $\mathrm{IsGroupInvertible}(x) \iff \mathrm{IsDrazinInvertible}(x) \wedge \mathrm{ind}(x) \le 1$, and exact criteria for $\mathrm{ind}(x) = 2$ and $\mathrm{ind}(x) = 3$.
   - Proves the universal two-idempotent cube identity $(P - Q)^3 = P - Q - (P Q P - Q P Q)$ in any unital ring and deduces Remark 2.6(1): $(P - Q)^D = P - Q \iff P Q P = Q P Q$.
2. **Drazin Inverses of Linear Combinations $a P + b Q$ (`LinearCombinations.lean`)**:
   - **Zero sandwich product ($P Q P = 0$, Theorem 2.1)**: proves group invertibility ($\mathrm{ind}(a P + b Q) \le 1$), the five-term closed-form Drazin inverse formula, and $\mathrm{ind}(a P + b Q) = 0 \iff P + Q + Q P Q = 1 + P Q + Q P$.
   - **Left-absorbing sandwich product ($P Q P = P$, Theorem 2.2 & Remark 2.3)**: proves Drazin invertibility, the piecewise closed-form formula across $a + b \ne 0$ ($\mathrm{ind}(a P + b Q) \le 2$) and $a + b = 0$ ($\mathrm{ind}(a P - a Q) \le 3$, $(a P - a Q)^D = a^{-1} Q (P - 1) Q$), and $\mathrm{ind}(a P - a Q) = 3 \iff P + Q P Q \ne P Q + Q P$.
   - **Commuting idempotents ($P Q = Q P$, Theorem 2.4) & right-absorbing product ($P Q P = Q$, Corollary 2.5)**: proves group invertibility, piecewise closed-form Drazin inverse formulas, and exact unit-index characterizations ($\mathrm{ind}(a P + b Q) = 0 \iff P + Q = 1 + P Q$ when $a + b \ne 0$, and $\mathrm{ind}(a P - a Q) = 0 \iff P + Q = 1 + 2 P Q$).
3. **Hilbert-Space Block Operators, Revised Group-Inverse Theorems, and Examples (`OperatorModels.lean`, `GroupInverse.lean`)**:
   - Builds a bounded $2 \times 2$ block-operator calculus `Papers.arxiv_0906_1406.ContinuousLinearMap.prodLpBlock` on `WithLp 2 (E × F)` and constructs infinite-dimensional bounded operators on $H_4 = (\ell_2 \oplus_2 \ell_2) \oplus_2 (\ell_2 \oplus_2 \ell_2)$ (`ell2Quad →L[ℂ] ell2Quad`) and $5 \times 5$ operators on $\mathbb{C}^5$ (`EuclideanSpace ℂ (Fin 5) →L[ℂ] EuclideanSpace ℂ (Fin 5)`).
   - Proves Theorems 3.2$'$ and 3.3$'$ characterizing group invertibility and Drazin inverses of $P \pm Q$ under $P Q P = P$ and $P Q P = P Q$ (together with a characteristic-$2$ sharpness witness on `ZMod 2`), verifies Examples 2.7 and 2.8, and instantiates non-degenerate infinite-dimensional Hilbert-space operator pairs for every remaining hypothesis regime.

## Source-to-Lean Correspondence

All paper declarations below live in `namespace Papers.arxiv_0906_1406`.

| Paper Item (`main.tex`, `arXiv:0906.1406v1`) | Lean Module | Key Declarations (in `Papers.arxiv_0906_1406`) |
|:--- |:--- |:--- |
| Sec. 1, Similarity & scalar laws (lines 48–69, 177) | `Preliminaries.lean` | `IsIdempotentElem.units_inv_mul_mul`, `drazinInverse_smul`, `drazinIndex_smul`, `drazinInverse_units_inv_mul_mul`, `drazinIndex_units_inv_mul_mul` |
| Sec. 2, Eq. (3) & unit-index criterion (lines 108–113, 179–181) | `Preliminaries.lean` | `isDrazinInverseOf_iff_sq_mul_and_pow_succ_mul`, `IsDrazinInvertible.drazinIndex_eq_zero_iff_drazinInverse_mul_self` |
| Sec. 2, Theorem 2.1 (lines 119–182) | `LinearCombinations.lean` | `IsIdempotentElem.isDrazinInvertible_smul_add_of_mul_self_eq_zero`, `IsIdempotentElem.drazinIndex_smul_add_le_one_of_mul_self_eq_zero`, `IsIdempotentElem.drazinInverse_smul_add_of_mul_self_eq_zero`, `IsIdempotentElem.drazinIndex_smul_add_eq_zero_iff_of_mul_self_eq_zero` |
| Sec. 2, Theorem 2.2 (lines 186–277) | `LinearCombinations.lean` | `IsIdempotentElem.isDrazinInvertible_smul_add_of_mul_self_eq_left`, `IsIdempotentElem.drazinInverse_smul_add_of_mul_self_eq_left`, `IsIdempotentElem.drazinIndex_smul_add_le_two_of_mul_self_eq_left`, `IsIdempotentElem.drazinIndex_smul_sub_le_three_of_mul_self_eq_left` |
| Sec. 2, Remark 2.3 (lines 281–284) | `LinearCombinations.lean` | `IsIdempotentElem.smul_sub_cube_mul_drazinInverse_of_mul_self_eq_left`, `IsIdempotentElem.smul_sub_sq_of_idempotent`, `IsIdempotentElem.drazinIndex_smul_sub_eq_three_iff_of_mul_self_eq_left` |
| Sec. 2, Theorem 2.4 (lines 288–334) | `LinearCombinations.lean` | `IsIdempotentElem.isDrazinInvertible_smul_add_of_commute`, `IsIdempotentElem.drazinIndex_smul_add_le_one_of_commute`, `IsIdempotentElem.drazinInverse_smul_add_of_commute`, `IsIdempotentElem.drazinIndex_smul_add_eq_zero_iff_of_commute_of_add_ne_zero`, `IsIdempotentElem.drazinIndex_smul_sub_eq_zero_iff_of_commute` |
| Sec. 2, Corollary 2.5 (lines 338–348) | `Preliminaries.lean`, `LinearCombinations.lean` | `IsIdempotentElem.mul_eq_right_and_left_of_mul_self_eq`, `IsIdempotentElem.isDrazinInvertible_smul_add_of_mul_self_eq_right`, `IsIdempotentElem.drazinIndex_smul_add_le_one_of_mul_self_eq_right`, `IsIdempotentElem.drazinInverse_smul_add_of_mul_self_eq_right` |
| Sec. 2, Remark 2.6(1) (lines 351–353) | `Preliminaries.lean` | `IsIdempotentElem.sub_cube_eq`, `IsIdempotentElem.drazinInverse_sub_eq_self_of_mul_self_eq_right`, `IsIdempotentElem.drazinInverse_sub_eq_self_iff` |
| Sec. 2, Eq. (8) group inverse criterion (lines 363–367) | `Preliminaries.lean` | `isGroupInvertible_iff_exists_aba`, `isGroupInvertible_iff_isDrazinInvertible_and_drazinIndex_le_one` |
| Sec. 2, Example 2.7 (lines 373–395) | `OperatorModels.lean`, `GroupInverse.lean` | `ContinuousLinearMap.not_isIdempotentElem_zeroCornerBlock`, `ContinuousLinearMap.nilpotentCornerBlock`, `ContinuousLinearMap.drazinInverse_fstBlockProj_add_nilpotentCornerBlock`, `ContinuousLinearMap.drazinIndex_fstBlockProj_add_nilpotentCornerBlock`, `ContinuousLinearMap.not_isGroupInvertible_fstBlockProj_add_nilpotentCornerBlock` |
| Sec. 2, Example 2.8 (lines 397–410) | `OperatorModels.lean`, `GroupInverse.lean` | `ContinuousLinearMap.fin5DiagTwoOp`, `ContinuousLinearMap.fin5SubabsorberOp`, `ContinuousLinearMap.drazinInverse_fin5DiagTwoOp_sub`, `ContinuousLinearMap.drazinIndex_fin5DiagTwoOp_sub`, `ContinuousLinearMap.not_isGroupInvertible_fin5DiagTwoOp_sub` |
| Sec. 2, Theorem 3.2$'$ (lines 420–437) | `LinearCombinations.lean`, `GroupInverse.lean` | `IsIdempotentElem.drazinInverse_add_of_mul_self_eq_left`, `IsIdempotentElem.drazinInverse_sub_of_mul_self_eq_left`, `IsIdempotentElem.isGroupInvertible_add_iff_of_mul_self_eq_left`, `IsIdempotentElem.isGroupInvertible_sub_iff_of_mul_self_eq_left` |
| Sec. 2, Theorem 3.3$'$ (lines 445–464) | `GroupInverse.lean` | `IsIdempotentElem.isGroupInvertible_add_of_mul_self_eq_mul`, `IsIdempotentElem.drazinInverse_add_of_mul_self_eq_mul`, `IsIdempotentElem.drazinInverse_sub_of_mul_self_eq_mul`, `IsIdempotentElem.drazinIndex_sub_le_two_of_mul_self_eq_mul`, `IsIdempotentElem.isGroupInvertible_sub_iff_of_mul_self_eq_mul` |

## Module Breakdown

| Module | Purpose |
|:--- |:--- |
| `Papers/arxiv_0906_1406/Preliminaries.lean` | Similarity/scalar Drazin laws, group-inverse & index criteria, Remark 2.6(1) |
| `Papers/arxiv_0906_1406/LinearCombinations.lean` | Theorems 2.1, 2.2, 2.4, Remark 2.3, and Corollary 2.5 |
| `Papers/arxiv_0906_1406/OperatorModels.lean` | `WithLp 2` block operators, $\ell_2$ & $\mathbb{C}^5$ operator models, Example 2.7 disproof & repair |
| `Papers/arxiv_0906_1406/GroupInverse.lean` | Theorems 3.2$'$ & 3.3$'$, Examples 2.7 & 2.8 Drazin/group-inverse results, Hilbert-space witnesses |
| `Papers/arxiv_0906_1406.lean` | Root paper umbrella |
