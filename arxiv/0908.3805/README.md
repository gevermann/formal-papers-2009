# A Noncommutative Version of the Fejér–Riesz Theorem (`arXiv:0908.3805v1`)

Lean 4 formalization of Yurii Savchuk and Konrad Schmüdgen, *"A noncommutative version of the Fejér-Riesz theorem"*, `arXiv:0908.3805v1` (*Proceedings of the American Mathematical Society* **138** (2010), no. 4, 1243–1248).

## Source & Attribution

- **Title**: *A noncommutative version of the Fejér-Riesz theorem*
- **Authors**: Yurii Savchuk and Konrad Schmüdgen
- **Copyright**: Copyright © 2009 Yurii Savchuk and Konrad Schmüdgen (retained under the Creative Commons Attribution 3.0 Unported License).
- **Source**: https://arxiv.org/abs/0908.3805 (`arXiv:0908.3805v1`, submitted August 26, 2009); published in *Proc. Amer. Math. Soc.* **138** (2010), no. 4, 1243–1248.
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`), https://creativecommons.org/licenses/by/3.0/ (full legal code: https://creativecommons.org/licenses/by/3.0/legalcode).
- **Disclaimer of Warranties**: The original work is provided "as is", without warranties or conditions of any kind, as set forth in Sections 5 and 6 of the CC BY 3.0 legal code (https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv-0908.3805.lean` and `Papers/arxiv-0908.3805/*.lean`) together with `README.md` constitute an AI-generated formalization adapted from `arXiv:0908.3805v1`, translating its definitions, lemmas, main theorem, and concluding remarks into machine-checked Lean 4 statements and proofs. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, theorems, examples, and operator-valued generalizations in Sections 1–3 of `arXiv:0908.3805v1` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms, open-conjecture assumptions, or imported megatheorems:

1. **Classical outer Fejér–Riesz theorem and Laurent representations (Section 1)**:
   the unit-circle Laurent polynomial $*$-algebra $\mathcal{P} = \mathbb{C}[z, z^{-1}]$, its faithful bilateral-shift $*$-representation $\pi$ on $\ell^2(\mathbb{Z})$, equivalence of unit-circle nonnegativity with operator positivity of $\pi(p)$ and $T_p$, and Szegő's existence and uniqueness theorem for the outer analytic factor $q(z) = \sum_{k=0}^d b_k z^k$ satisfying $p = \overline{q} q$, $q(z) \ne 0$ for $|z| < 1$, and $q(0) > 0$.
2. **Universal isometry $*$-algebra and noncommutative Fejér–Riesz theorem (Sections 1–2)**:
   the universal unital $*$-algebra $\mathcal{A} = \mathbb{C}\langle s, s^* \mid s^* s = 1 \rangle$, faithfulness of the unilateral-shift representation $\pi_0 : \mathcal{A} \to \mathcal{B}(\ell^2(\mathbb{N}_0))$, the Toeplitz-plus-finite-matrix decomposition $\mathcal{X} = \mathcal{T}_p + \mathcal{F}$ (Lemma 1), dense range of outer polynomial Toeplitz operators on $H^2(\mathbb{T})$ and $\ell^2(\mathbb{N}_0)$ (Lemma 2), the $2 \times 2$ singular block-operator range-projection inequality and Gram factorization (Lemma 3), and Theorem 1 establishing the equivalence of $x = y^* y$, positivity of $\pi(x)$ in all Hilbert-space $*$-representations, and positivity of $\pi_0(x)$ on $\ell^2(\mathbb{N}_0)$, together with a lower-triangular choice of $\pi_0(y)$.
3. **LU vs UL infinite-matrix phenomenon and operator-valued generalization (Section 3)**:
   - *Remark 1*: explicit verification on $\ell^2(\mathbb{N}_0)$ that row-by-row LU Cholesky factorization of $X = Y_1^* Y_1 \in \mathcal{X}$ yields an upper-triangular bounded operator $Y_2$ with $X = Y_2^* Y_2$ and $Y_2 \notin \mathcal{X}$, whereas UL Cholesky yields a lower-triangular factor $Y = \pi_0(y) \in \mathcal{X}$.
   - *Remark 2*: sharpening of finite sums of Hermitian squares in $\mathcal{X}$ to a single Hermitian square.
   - *Remark 3*: the operator-valued noncommutative Fejér–Riesz theorem on $\mathcal{K} = \bigoplus_{k=0}^\infty \mathcal{H}$ for an arbitrary complete complex Hilbert space $\mathcal{H}$ (without finite-dimensionality restrictions), proved via Rosenblum's operator Fejér–Riesz theorem (constructed from the Wold decomposition of pure isometries and polar decomposition) and finite operator-block UL Cholesky factorization.

## Section-to-Module Mapping

| Source section (`arXiv:0908.3805v1`) | Module(s) | Key Lean declarations |
|:--- |:--- |:--- |
| §1 Classical Fejér–Riesz & bilateral shift | `PaperLib.Analysis.FejerRiesz.LaurentToeplitz`, `PaperLib.Analysis.FejerRiesz.Scalar` | `LaurentPolynomial.scalarLaurentSeqRep`, `LaurentPolynomial.scalarLaurentSeqRep_injective`, `LaurentPolynomial.scalar_fejerRiesz_tfae`, `LaurentPolynomial.existsUnique_outer_fejerRiesz` |
| §1 Universal algebra $\mathcal{A}$, unilateral shift $S$, representation $\pi_0$ | `Papers.arxiv_0908_3805.IsometryAlgebra` | `Papers.arxiv_0908_3805.IsometryStarAlgebra`, `Papers.arxiv_0908_3805.isometryGen`, `Papers.arxiv_0908_3805.isometryStarAlgebraLiftEquiv`, `Papers.arxiv_0908_3805.unilateralShiftRep`, `Papers.arxiv_0908_3805.unilateralShiftRep_injective` |
| §1–2 Main Theorem (Theorem 1) | `Papers.arxiv_0908_3805.MainTheorem` | `Papers.arxiv_0908_3805.noncomm_fejerRiesz_tfae`, `Papers.arxiv_0908_3805.noncomm_fejerRiesz_full_tfae`, `Papers.arxiv_0908_3805.noncomm_fejerRiesz_selfAdjoint_tfae`, `Papers.arxiv_0908_3805.exists_isLowerTriangularSeqOp_star_mul_self_of_nonneg` |
| §2 Lemma 1 ($\mathcal{X} = \mathcal{T}_p + \mathcal{F}$) & Eq. (4)–(6) | `Papers.arxiv_0908_3805.ToeplitzDecomposition` | `Papers.arxiv_0908_3805.toeplitzShiftStarAlg_eq_laurentToeplitzOps_add_finiteMatrixOps`, `Papers.arxiv_0908_3805.mem_toeplitzShiftStarAlg_iff_matrixRep`, `Papers.arxiv_0908_3805.lpSplitEquiv` |
| §2 Lemma 2 (outer Toeplitz range density) | `PaperLib.Analysis.FejerRiesz.Scalar` | `LaurentPolynomial.range_toeplitz_toLaurent_eq`, `LaurentPolynomial.denseRange_toeplitz_of_eval_ne_zero`, `LaurentPolynomial.denseRange_scalarToeplitzSeqOp_of_eval_ne_zero` |
| §2 Lemma 3 ($2 \times 2$ block inequality & Eq. (2)) | `PaperLib.Analysis.FejerRiesz.BlockCholesky` | `ContinuousLinearMap.adjoint_comp_starProjection_range_le_of_blockOp_nonneg`, `ContinuousLinearMap.blockOp_eq_adjoint_comp_self_of_sub_eq`, `ContinuousLinearMap.starProjection_range_le_and_blockOp_factor_of_nonneg` |
| §3 Remark 1 (LU obstruction vs UL factor) | `Papers.arxiv_0908_3805.CholeskyExample` | `Papers.arxiv_0908_3805.remk1OpX`, `Papers.arxiv_0908_3805.remk1OpY2`, `Papers.arxiv_0908_3805.remk1OpY2_notMem_toeplitzShiftStarAlg`, `Papers.arxiv_0908_3805.remk1OpY`, `Papers.arxiv_0908_3805.remk1_cholesky_comparison` |
| §3 Remark 2 (single square vs finite sum) | `Papers.arxiv_0908_3805.MainTheorem` | `Papers.arxiv_0908_3805.mem_toeplitzShiftStarAlg_nonneg_tfae` |
| §3 Remark 3 (operator-valued theorem on $\bigoplus_{k=0}^\infty \mathcal{H}$) | `PaperLib.Analysis.FejerRiesz.Rosenblum`, `PaperLib.Analysis.FejerRiesz.BlockCholesky`, `Papers.arxiv_0908_3805.MainTheorem` | `LaurentPolynomial.exists_outer_operator_fejerRiesz`, `ContinuousLinearMap.pos_iff_exists_isLowerOpBlockTriangular_adjoint_comp_self`, `Papers.arxiv_0908_3805.exists_isLowerBlockTriangularSeqOp_star_mul_self_of_nonneg`, `Papers.arxiv_0908_3805.operator_noncomm_fejerRiesz_iff`, `Papers.arxiv_0908_3805.exists_infiniteDim_operator_fejerRiesz_witness` |
