# Centers of Symmetric Cellular Algebras (`arXiv:0911.4576v1`)

Formalization in Lean 4 of Yanbo Li, *Centers of symmetric cellular algebras* (`arXiv:0911.4576v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, with no additional axioms or conjectures.

## Source & Attribution

- **Title**: *Centers of symmetric cellular algebras*
- **Author(s)**: Yanbo Li
- **Copyright**: Copyright © 2009 Yanbo Li (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0911.4576 (`arXiv:0911.4576v1`); arXiv math.RT (2009)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source Coverage**: All compiled definitions, lemmas, propositions, theorems, corollaries, remarks, and examples in `main.tex` (`arXiv:0911.4576v1`) are formalized:
  - Section 2 (Preliminaries): symmetric algebras, associative symmetric bilinear forms vs. symmetrizing traces (Definition 2.1), dual bases and structure constants (Lemma 2.2), Higman ideal (Proposition 2.3), change-of-trace dual basis formula (Proposition 2.4), cellular bases (Definition 2.5), cell modules (Definition 2.6), and Graham–Lehrer simple-module classification (Theorem 2.7).
  - Section 3 (Centers of symmetric cellular algebras): Lemma 3.1 (1)–(8), Theorems 3.2 (1)–(3) and 3.3 (1)–(3), Proposition 3.4, Example 1 (linear-quiver zigzag algebra $n \ge 2$), and Example 2 (truncated polynomial algebra $K[X]/(X^n)$ for $n \ge 1$).
  - Section 4 (Semisimple case): cell-module characters, Schur elements, Geck–Pfeiffer primitive central idempotents (Lemma 4.1), Proposition 4.2, basis remark, $Z(A) = A \cap Z(A_K)$, Corollary 4.3, and a joint $(\mathbb{Z}, \mathbb{Q}, M_2(\mathbb{Z}))$ instantiation.

## Formalization Notes

All references below are to `main.tex` in Yanbo Li, *Centers of symmetric cellular algebras* (`arXiv:0911.4576v1`). Both statement discrepancies occur in Section 3, Example 1 (the linear-quiver zigzag algebra $A = K(Q, \rho)$ for $n \ge 2$ over an arbitrary field $K$), and both are formally witnessed and repaired under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Dual cellular basis in Example 1 (`main.tex:534–543`, `arXiv:0911.4576v1`)**:
   - With the symmetrizing trace $\tau(e_k) = 1$, $\tau(\alpha_i \alpha_i') = \tau(\alpha_i' \alpha_i) = 1$, $\tau(\alpha_i) = \tau(\alpha_i') = 0$ (`main.tex:511–519`) and cellular basis blocks $e_1$; $\bigl(\begin{smallmatrix} \alpha_i \alpha_i' & \alpha_i \\ \alpha_i' & e_{i+1} \end{smallmatrix}\bigr)$ ($1 \le i \le n - 1$); $\alpha_{n-1}' \alpha_{n-1}$, the source writes $e_i$ in the $(1,1)$ entry of Block $i$ ($1 \le i \le n - 1$) and $e_n$ in Block $n$. Because $\tau(e_i) = 1 \ne 0$, biorthogonality fails: $\tau(C_{1,1}^0 D_{1,1}^{\text{paper},1}) = \tau(e_1^2) = 1 \ne 0$.
   - **Formal witnesses**: `Papers.arxiv_0911_4576.paperStatedDualBasis_violates_biorthogonality`, `Papers.arxiv_0911_4576.paperStatedDualBasis_not_dual_n_eq_two`, and `Papers.arxiv_0911_4576.paperStatedDualBasis_not_dual`. (`Papers.arxiv_0911_4576.paperStatedDualBasis_eq_zigzagTrace_dualBasis` verifies that the printed matrix is instead dual to the standard zigzag trace $\tau_0(e_i) = 0$, $\tau_0(\mathrm{vol}_i) = 1$.)
   - **Repair**: `Papers.arxiv_0911_4576.pathZigzagDualBasis_apply` establishes the exact dual basis by replacing $e_i$ with $e_i - \alpha_i \alpha_i'$ ($1 \le i \le n - 1$) and $e_n$ with $e_n - \alpha_{n-1}' \alpha_{n-1}$. With this correction, `pathCellCenterElem_zero`, `pathCellCenterElem_mid`, `pathCellCenterElem_last`, and `finrank_pathCellCenterSubmodule` ($\dim_K L(A) = n$) hold as stated. (Note also that the generator list at `main.tex:546–550` omits $x_{n-1} = \alpha_{n-1}\alpha_{n-1}' + \alpha_{n-1}'\alpha_{n-1}$, though its span still equals $L(A)$ and the $(n+1) \times n$ matrix at `main.tex:559–566` includes all $n + 1$ generators $x_0, \dots, x_n$.)

2. **Generating set of the Higman ideal $H(A)$ in Example 1 (`main.tex:550–556`, `arXiv:0911.4576v1`)**:
   - Evaluating $H(a) = \sum_b D_b a C_b$ yields $H(\alpha_i) = H(\alpha_i') = H(\mathrm{vol}_k) = 0$ (`pathHigmanLinearMap_arrow`, `pathHigmanLinearMap_volume`), while the $n$ idempotent images are $H(e_1) = 2\alpha_1\alpha_1' + \alpha_2\alpha_2'$, $H(e_k) = \alpha_{k-1}\alpha_{k-1}' + 2\alpha_k\alpha_k' + \alpha_{k+1}\alpha_{k+1}'$ ($2 \le k \le n - 2$), $H(e_{n-1}) = \alpha_{n-2}\alpha_{n-2}' + 2\alpha_{n-1}\alpha_{n-1}' + \alpha_{n-1}'\alpha_{n-1}$, and $H(e_n) = \alpha_{n-1}\alpha_{n-1}' + 2\alpha_{n-1}'\alpha_{n-1}$ (`pathHigmanLinearMap_idempotent`, `pathHigmanLinearMap_idempotent_zero`, `pathHigmanLinearMap_idempotent_mid`, `pathHigmanLinearMap_idempotent_last`).
   - At `main.tex:550–556`, $+\alpha_{n-1}' \alpha_{n-1}$ is omitted from $H(e_{n-1})$ and $H(e_n)$ is omitted altogether, so the listed set lies in the $(n - 1)$-dimensional span of $\{\alpha_1\alpha_1', \dots, \alpha_{n-1}\alpha_{n-1}'\}$ whereas $\dim_K H(A) = n$ whenever $\mathrm{char}(K) \nmid (n + 1)$.
   - **Formal witness**: `Papers.arxiv_0911_4576.paperStatedHigmanSpan_not_contains_higman` proves for every field $K$ and $n \ge 2$ that $H(e_{n-1})$ does not lie in that truncated $(n - 1)$-generator span.
   - **Repair**: Using the full $n \times n$ tridiagonal $(1, 2, 1)$ generator matrix (`det_pathHigmanTridiagonal`), `finrank_pathHigmanSubmodule_eq_iff_not_dvd`, `finrank_pathHigmanSubmodule_lt_iff_dvd`, `higmanIdeal_lt_cellCenterIdeal_iff`, and `higmanIdeal_eq_cellCenterIdeal_iff` all hold as stated in `main.tex:568–581`.

## Module Map

### Supporting `PaperLib` Modules

| Module | Mathematical Content |
| :--- | :--- |
| `PaperLib.Algebra.Cellular.SimpleClassification` | Base change of cellular bases, `Z(A) = A ∩ Z(A_K)` (`tmul_one_mem_center_iff`), Schur splitting and simple-module bijection (`simpleModuleIsoClassEquiv`), and semisimple cell-module classification |
| `PaperLib.RepresentationTheory.AlgebraRepresentation.SymmetrizingTrace` | Symmetrizing traces (`LinearMap.IsSymmetrizingTrace`), dual bases, trace-twist central unit, base change, and the Higman map and ideal (`higmanIdeal`) |
| `PaperLib.RepresentationTheory.AlgebraRepresentation.SchurElement` | Geck–Pfeiffer central character elements (`centralCharElem`), Schur elements (`schurElem`), and primitive central idempotents (`primitiveCentralIdempotent`) |

### Paper Modules (`Papers.arxiv_0911_4576`)

| File | Source Coverage (`main.tex`) | Key Declarations |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_0911_4576/Defs.lean) | Section 2 & 3 (lines 136–306, 480–484) | `isSymmetrizingTrace_flip_one_iff_isUnit_det`, `basis_mul_dualBasis_eq_sum`, `dualBasis_mul_basis_eq_sum`, `higmanLinearMap_mem_center`, `mem_higmanIdeal_iff_exists`, `higmanIdeal_eq_of_isSymmetrizingTrace`, `dualBasis_eq_sum_apply_mul`, `cellularStructConst`, `cellularDualBasis`, Lemma 3.1 (1)–(8), `cellCenterElem`, `cellCenterSubmodule`, `dualCellCenterElem`, `dualCellCenterSubmodule` |
| [`CenterIdeal.lean`](Papers/arxiv_0911_4576/CenterIdeal.lean) | Section 3, Theorems 3.2(1) & 3.3(1) (lines 307–424, 474–491) | `cellCenterIdeal`, `higmanIdeal_le_cellCenterIdeal`, `dualCellCenterIdeal`, `higmanIdeal_le_dualCellCenterIdeal` |
| [`CenterDimension.lean`](Papers/arxiv_0911_4576/CenterDimension.lean) | Section 2 Theorem 2.7 & Section 3, Theorems 3.2(2)–(3), 3.3(2)–(3), Prop 3.4 (lines 249–257, 425–491, 593–608) | `simpleModuleIsoClassEquiv_nonempty`, `isSchurSplit_simpleQuotient`, `cellCenterIdeal_eq_of_isSymmetrizingTrace`, `finrank_cellCenterSubmodule_ge`, `dualCellCenterIdeal_eq_of_isSymmetrizingTrace`, `finrank_dualCellCenterSubmodule_ge`, `cellCenterElem_mul_cellCenterElem_eq_zero_of_ne`, `dualCellCenterElem_mul_dualCellCenterElem_eq_zero_of_ne` |
| [`ZigzagQuiver.lean`](Papers/arxiv_0911_4576/ZigzagQuiver.lean) | Section 3, Example 1 quiver & relations (lines 494–510) | `pathGraph_noIsolated`, `pathFwdArrow`, `pathBwdArrow`, `pathVolume`, `path_length_three_eq_zero`, `zigzagAntiInvolution` |
| [`ZigzagCellular.lean`](Papers/arxiv_0911_4576/ZigzagCellular.lean) | Section 3, Example 1 cellular basis (lines 521–532) | `pathCellIdx`, `pathCellToZigzagIndex`, `pathCellularBasis` |
| [`ZigzagDualBasis.lean`](Papers/arxiv_0911_4576/ZigzagDualBasis.lean) | Section 3, Example 1 trace, dual basis, $L(A)$ (lines 511–566) | `pathZigzagTrace`, `isSymmetrizingTrace_pathZigzagTrace`, `pathZigzagDualBasis_apply`, `paperStatedDualBasis_not_dual`, `pathCellCenterSubmodule_eq_span_volume`, `finrank_pathCellCenterSubmodule`, `pathCellCenterMatrix` |
| [`ZigzagHigman.lean`](Papers/arxiv_0911_4576/ZigzagHigman.lean) | Section 3, Example 1 rank, $H(A)$, determinant, $H(A) \subsetneq L(A)$ (lines 550–581) | `rank_pathCellCenterMatrix`, `pathHigmanLinearMap_idempotent`, `paperStatedHigmanSpan_not_contains_higman`, `det_pathHigmanTridiagonal`, `finrank_pathHigmanSubmodule_eq_iff_not_dvd`, `higmanIdeal_lt_cellCenterIdeal_iff`, `higmanIdeal_eq_cellCenterIdeal_iff` |
| [`TruncatedPolyExample.lean`](Papers/arxiv_0911_4576/TruncatedPolyExample.lean) | Section 3, Example 2 $K[X]/(X^n)$ (lines 585–590) | `truncPolyAlgEquivAdjoinRoot`, `truncPolyCellularBasis`, `truncPolyTrace`, `truncPolyDualBasis_apply`, `truncPolyCellCenterBasis`, `finrank_truncPolyCellCenterSubmodule`, `finrank_center_sub_finrank_truncPolyCellCenterSubmodule` |
| [`Semisimple.lean`](Papers/arxiv_0911_4576/Semisimple.lean) | Section 4 (lines 621–701) | `sum_repTrace_mul_repTrace_dualBasis_eq_schurElem_mul_finrank`, `schurElem_ne_zero_iff_projective`, `geckPfeiffer_completeOrthogonalIdempotents`, `centralCharElem_cellModule_eq_cellCenterElem`, `completeOrthogonalIdempotents_cellCenterElem`, `setOf_isBlockIdempotent_eq_range_cellCenterElem`, `cellCenterElemBaseChangeBasis`, `includeRight_mem_center_iff`, `integrality_of_sum_smul_cellCenterElem_mem`, `semisimple_matrix_fin_two_int_witness` |
| [`../arxiv-0911.4576.lean`](Papers/arxiv_0911_4576/) | Umbrella re-export | Re-exports all nine `Papers.arxiv_0911_4576` modules |
