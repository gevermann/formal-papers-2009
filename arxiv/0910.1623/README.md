# Modified Basis Pursuit Denoising (MODIFIED-BPDN) for Noisy Compressive Sensing with Partially Known Support

- **Authors**: Wei Lu, Namrata Vaswani
- **Version**: `arXiv:0910.1623v1` (8 Oct 2009)
- **Umbrella Module**: `Papers/arxiv_0910_1623.lean` (`namespace Papers.arxiv_0910_1623`)

## Formalization Notes

Two minor repairable mathematical discrepancies and one set of implicit domain-positivity / convexity parameter guards were recorded while formalizing `ModifiedBPDN.tex` (`arXiv:0910.1623v1`). All three are strictly local or reflect standard sparse-regime conventions and do not affect the validity of Lemma 1 (parts 1–3 bounds), Lemma 2, Theorem 1, or the BPDN specializations.

### 1. Subgradient $\ell_\infty$-Norm Equality in Lemma 1 (`ModifiedBPDN.tex:78`, `ModifiedBPDN.tex:253`)

- **Paper statement** (`ModifiedBPDN.tex:78`, repeated in Appendix A at line 253, `arXiv:0910.1623v1`): After characterizing $g \in \partial(\|b_{T^c}\|_1)|_{b = \tilde{b}}$, the paper states:
  > "Thus, $g_T = 0$ and $\|g_\Delta\|_\infty = 1$."
- **Note**: For a subgradient $g \in \partial(\|\tilde{b}_{T^c}\|_1)$, coordinates $j \in \Delta$ with $\tilde{b}_j = 0$ only satisfy $\|g_j\| \le 1$, not $\|g_j\| = 1$. Whenever $\tilde{b}_\Delta = 0$ (for example, when $y = 0$, or whenever $\gamma$ is sufficiently large that the $\ell_1$ penalty thresholds $\tilde{b}_\Delta$ to zero), the unique subgradient $g_\Delta$ solving the Lemma 1 block optimality equation satisfies $\|g_\Delta\|_\infty < 1$ (indeed $g_\Delta = 0$ when $y = 0$).
- **Formalized counterexample**: `Papers.arxiv_0910_1623.lemma1_subgrad_norm_eq_one_false_of_zero_unknown` in `Papers/arxiv_0910_1623/RestrictedMinimizer.lean` exhibits a concrete underdetermined $2 \times 3$ matrix over any `[RCLike 𝕜]` (`ℝ` or `ℂ`) with disjoint $T = \{0\}$, $\Delta = \{1\}$, full column rank on $T \cup \Delta$, $\gamma = 1 > 0$, and $y = 0$, for which $\tilde{b} = 0$ is the unique support-restricted minimizer and every $g \in \partial(\|\tilde{b}_{T^c}\|_1)$ satisfying the Lemma 1 block identity has $g_\Delta = 0$ and therefore $\|g_\Delta\|_\infty = 0 \neq 1$.
- **Formalization**: Unconditionally, every $g \in \partial(\|\tilde{b}_{T^c}\|_1)$ satisfies $\|g_\Delta\|_\infty \le 1$ (`Papers.arxiv_0910_1623.norm_vecSub_le_one_of_mem_subgradL1Compl`), and equality $\|g_\Delta\|_\infty = 1$ holds under the additional condition $\tilde{b}_\Delta \ne 0$ (`Papers.arxiv_0910_1623.norm_vecSub_eq_one_of_mem_subgradL1Compl`). The inequality $\|g_\Delta\|_\infty \le 1$ suffices for all downstream bounds in Lemma 1 (parts 2 and 3), Lemma 2, and Theorem 1.

### 2. Worked Numerical RIP Comparison in Section II-B (`ModifiedBPDN.tex:141`)

- **Paper statement** (`ModifiedBPDN.tex:141`, `arXiv:0910.1623v1`): Substituting $\delta_{|N|} = 0.5$, $\delta_{|\Delta|} = 0.1$, $\theta_{|T|, |\Delta|} = 0.2$, and $|\Delta| = \frac{1}{10}|N|$ into equations (10) and (13), the paper states:
  > "Then the bound for BPDN is $2\gamma_{BPDN} \sqrt{|N|} + 0.7\|w\|_2$ and the bound for modified-BPDN approximates to $1.3\gamma_{modBPDN} |\Delta| + 0.7\|w\|_2$."
- **Note**:
  1. The noise-term coefficient in equations (10) and (13) is $\frac{1}{\sqrt{1 - \delta_{|N|}}}$. At $\delta_{|N|} = 0.5$, this equals $\frac{1}{\sqrt{0.5}} = \sqrt{2} \approx 1.414$, rather than $0.7$ (which corresponds to $\sqrt{0.5} \approx 0.707$, the reciprocal of the true factor).
  2. In the Modified-BPDN signal-penalty term, equation (10) has $\sqrt{|\Delta|}$ rather than $|\Delta|$ (so the factor is $\approx 1.31 \gamma_{\mathrm{modBPDN}} \sqrt{|\Delta|}$ rather than $1.3 \gamma_{\mathrm{modBPDN}} |\Delta|$).
- **Formalized counterexample and repair**: `Papers.arxiv_0910_1623.section2b_noise_factor_erratum` in `Papers/arxiv_0910_1623/BpdnComparison.lean` proves $\frac{1}{\sqrt{1 - 0.5}} = \sqrt{2} > 1.41 > 0.7$, and `Papers.arxiv_0910_1623.section2b_numerical_comparison` proves the repaired comparison (BPDN leading factor $= 2$, Modified-BPDN RIP matrix factor $< 1.32$, and strict improvement of the $\sqrt{|\Delta|}$ Modified-BPDN signal-penalty term over the $\sqrt{|N|}$ BPDN term when $0 < \gamma_{\mathrm{modBPDN}} \le \gamma_{\mathrm{BPDN}}$).

### 3. Explicit RIP/ROC Domain-Positivity and Convexity Parameter Guards (`ModifiedBPDN.tex:49, 89, 125, 139`, equations (2), (10), (13))

- **Paper statement** (`ModifiedBPDN.tex:49, 89, 125, 139`, `arXiv:0910.1623v1`): The Modified-BPDN objective in equation (2) treats the regularization weight $\gamma$ as a nonnegative convex-penalty parameter without stating $\gamma \ge 0$ explicitly in Lemma 1, Lemma 2, or Theorem 1; similarly, the RIP/ROC $\ell_2$ bounds in Lemma 1 part 3 (line 89), Theorem 1 equation (10) (line 125), and standard BPDN equation (13) (line 139) divide by $1 - \delta_{|T|}$, $1 - \delta_{|\Delta|} - \theta_{|T|,|\Delta|}^2 / (1 - \delta_{|T|})$, and $\sqrt{1 - \delta_{|N_e|}}$ (or $\sqrt{1 - \delta_{|N|}}$) without explicitly stating the positivity inequalities ensuring invertibility and positive denominators.
- **Note**: In the intended sparse compressive sensing regime these denominators are positive and $\gamma \ge 0$. Formally, if $\delta_{|T|} \ge 1$, $\delta_{|N_e|} \ge 1$, or $1 - \delta_{|\Delta|} - \theta_{|T|,|\Delta|}^2 / (1 - \delta_{|T|}) \le 0$, the Gram or Schur-complement matrices need not be positive definite and the right-hand side can vanish or become negative (with Lean's totalized `1 / 0 = 0` making the literal inequality false when $\|\tilde{b} - c\|_2 > 0$). Likewise, if $\gamma < 0$, the term $\gamma \|b_{T^c}\|_1$ makes $L(b)$ nonconvex and unbounded below along off-support directions even when the ERC inequality holds formally.
- **Formalization**: `Papers.arxiv_0910_1623.lemma1_l2_rip_bound` explicitly assumes $\delta_{|T|} < 1$ and $0 < 1 - \delta_{|\Delta|} - \theta_{|T|,|\Delta|}^2 / (1 - \delta_{|T|})$; `Papers.arxiv_0910_1623.theorem1_part2_l2_rip_bound` additionally assumes $\delta_{|N_e|} < 1$ (and `Papers.arxiv_0910_1623.bpdn_l2_rip_bound` assumes $\delta_{|N|} < 1$); and all optimization and recovery theorems include the standing convexity guard $0 \le \gamma$. These explicit hypotheses clarify the domain of the paper's stated bounds without weakening any intended sparse-recovery claim.

## Source & Attribution

- **Title**: *Modified Basis Pursuit Denoising(MODIFIED-BPDN) for Noisy Compressive Sensing with Partially Known Support*
- **Author(s)**: Wei Lu, Namrata Vaswani
- **Copyright**: Copyright © 2009 Wei Lu, Namrata Vaswani (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0910.1623 (`arXiv:0910.1623v1`); arXiv cs.IT (2009)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, intermediate equations, lemmas, theorems, specializations, and
appendix proof steps of `arXiv:0910.1623v1` are formalized over arbitrary `[RCLike 𝕜]` (covering
both $\mathbb{R}$ and $\mathbb{C}$, faithfully matching the paper's conjugate transpose `'` and
$\mathrm{Re}\langle \cdot, \cdot \rangle$ inner-product expansions) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero `sorry`s. Two minor
repairable source discrepancies (in Lemma 1's subgradient-norm claim $\|g_\Delta\|_\infty = 1$ and
in the Section II-B worked numerical comparison) and the explicit RIP/ROC domain-positivity and
convexity parameter guards are formally documented in `## Formalization Notes`.

- **Shared `PaperLib` foundation**: `PaperLib.Statistics.HighDimensional.RestrictedOrthogonality`
  provides the unified `[RCLike 𝕜]` sparse-vector, Restricted Isometry Property
  (`Matrix.IsRCLikeRestrictedIsometry`, bridging real `Matrix.IsRestrictedIsometry` and complex
  `Matrix.IsComplexRestrictedIsometry`), and Candès–Tao restricted orthogonality property
  (`Matrix.IsRCLikeRestrictedOrthogonal`, bridging real `Matrix.IsRestrictedOrthogonal`), together
  with coercive inverse spectral bounds and Gram, pseudo-inverse, cross-Gram, and Schur-complement
  spectral norm bounds in terms of canonical `Matrix.l2OpNorm`.
- **Section I-A (Problem definition & notation)**: Partially known support decomposition
  $N = (T \cup \Delta) \setminus \Delta_e$ with $T \cap \Delta = \emptyset$ and
  $\Delta_e \subseteq T$, extended support $N_e = T \cup \Delta = N \cup \Delta_e$, linear noisy
  measurement model $y = A x + w$, coordinate subvectors $(b)_T$, column submatrices $A_T$,
  canonical Mathlib/PaperLib vector and matrix operator norms (`‖v‖` for $\ell_\infty$,
  `‖WithLp.toLp 2 v‖` for $\ell_2$, `‖WithLp.toLp 1 v‖` for $\ell_1$, `Matrix.Norms.Operator` for
  $\|A\|_\infty$, and `Matrix.l2OpNorm` for $\|A\|_2$), the $S$-restricted isometry constant
  $\delta_S$ (`Matrix.IsRCLikeRestrictedIsometry`), and the $(S, S')$-restricted orthogonality
  constant $\theta_{S, S'}$ (`Matrix.IsRCLikeRestrictedOrthogonal`).
- **Section II-A & II-B (Modified-BPDN, Lemma 1, Lemma 2, Theorem 1, and BPDN comparison)**:
  Modified-BPDN convex objective $L(b) = \frac{1}{2}\|y - A b\|_2^2 + \gamma \|b_{T^c}\|_1$
  (`modBpdnObj`), existence and uniqueness of the support-restricted minimizer $\tilde{b}$ on
  $N_e = T \cup \Delta$ when $A_{N_e}$ has full column rank
  (`existsUnique_isModBpdnSupportMin`, `restrictedModBpdnMin`), genie-aided least-squares estimator
  $c = [c_{N_e}^H \ \mathbf{0}_{N_e^c}^H]^H$ with $c_{N_e} = (A_{N_e}^H A_{N_e})^{-1} A_{N_e}^H y$
  (`genieLSOn`, `genieLS`) and its $\ell_\infty$ and $\ell_2$ error bounds
  $\|c - x\|_\infty \le \|(A_{N_e}^H A_{N_e})^{-1} A_{N_e}^H\|_\infty \|w\|_\infty$,
  $\|c - x\|_2 \le \|(A_{N_e}^H A_{N_e})^{-1} A_{N_e}^H\|_2 \|w\|_2 \le \|w\|_2 / \sqrt{1 - \delta_{|N_e|}}$,
  **Lemma 1** (parts 1, 2, 3a, 3b, plus the adjusted formulation and counterexample for $\|g_\Delta\|_\infty = 1$),
  **Lemma 2**, **Theorem 1** (parts 1 and 2, equations (7)–(10)), the standard BPDN specialization
  ($T = \emptyset$, $\Delta = N$, equations (11)–(13)), and the repaired Section II-B numerical RIP
  comparison (`section2b_noise_factor_erratum`, `section2b_numerical_comparison`).
- **Section III (Simulation Results — analytical definitions & limit cases)**: Critical
  regularization threshold
  $\gamma^* = \frac{\|A^H(y - A_{N_e} c_{N_e})\|_\infty}{1 - \max_{\omega \notin N_e}
  \|(A_\Delta^H M A_\Delta)^{-1} A_\Delta^H M A_\omega\|_1}$ (`criticalGamma`), its equivalence
  with condition (7) (`erc_cond_iff_criticalGamma_lt`), and the $|\Delta| = 0$ ($\Delta = \emptyset$)
  limit verifying that $\|\tilde{b} - c\|_\infty = 0$, the Lemma 1 bound is $0$, and the unique
  minimizer coincides with the genie-aided least-squares estimate on $N_e = T$
  (`eq_genieLS_of_isModBpdnSupportMin_empty_unknown`,
  `restrictedModBpdnMin_empty_unknown_eq_genieLS`). Empirical Monte Carlo sample-average plots
  (Figures 1 and 2) are numerical simulation summaries of the formalized computable bounds (6),
  (8), and (9).
- **Appendix A & B (Proofs of Lemma 1 and Lemma 2)**: Normal-equation orthogonality
  $A_{N_e}^H(y - A_{N_e} c_{N_e}) = 0$, reduced objective
  $F(b) = \frac{1}{2}\|A_{N_e} c_{N_e} - A_{N_e} b_{N_e}\|_2^2 + \gamma \|b_{T^c}\|_1$
  (`reducedSupportObj`), $2 \times 2$ block Hermitian Gram matrix inversion via the orthogonal
  projection complement $M = I - A_T (A_T^H A_T)^{-1} A_T^H$ and Schur complement
  $A_\Delta^H M A_\Delta$, real/complex subgradient characterization
  $c_{N_e} - \tilde{b}_{N_e} = \gamma (A_{N_e}^H A_{N_e})^{-1} g_{N_e}$, perturbation splitting
  $h = u + v$ with $\mathrm{supp}(u) \subseteq N_e$ and $\mathrm{supp}(v) \subseteq N_e^c$
  (equations (17)–(23) with $\mathrm{Re}\langle \cdot, \cdot \rangle$), direct and tight
  off-support optimality conditions (equations (24)–(27)), and concrete real ($3 \times 4$) and
  complex ($4 \times 5$ unit-column-norm RIP+ROC) underdetermined compressive sensing witnesses
  jointly satisfying all hypotheses of Lemma 1, Lemma 2, and Theorem 1.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section I-A & Appendix A: Unified real/complex RIP, restricted orthogonality & Schur bounds | `PaperLib/Statistics/HighDimensional/RestrictedOrthogonality.lean` | `Matrix.IsRCLikeSparseVec`, `Matrix.IsRCLikeRestrictedIsometry`, `Matrix.IsRCLikeRestrictedOrthogonal`, `Matrix.l2OpNorm_inv_le_of_coercive`, `Matrix.l2OpNorm_submatrix_conjTranspose_mul_le`, `Matrix.l2OpNorm_gram_inv_le_of_rip`, `Matrix.l2OpNorm_gram_inv_mul_conjTranspose_le_of_rip`, `Matrix.l2OpNorm_schur_inv_le_of_rip` |
| Section I-A: Partially known support & measurement model (eq. (1)) | `Papers/arxiv_0910_1623/Setup.lean` | `trueSupport`, `extendedSupport`, `IsValidSupportSplit`, `extendedSupport_eq_trueSupport_union`, `card_trueSupport_add_err`, `noisyMeasurement` |
| Section I-A: Subvectors, submatrices & canonical norm helpers | `Papers/arxiv_0910_1623/Setup.lean` | `vecSub`, `vecExtend`, `vecPairExtend`, `colSubmatrix`, `colVec`, `vecL1NormCompl`, `norm_toLp2_add_sq`, `norm_toLp2_sub_sq`, `norm_toLp2_mulVec_le_l2OpNorm` |
| Section I-A & Appendix A: Full column rank, $M$, Schur complement & RIP bounds | `Papers/arxiv_0910_1623/Setup.lean` | `HasFullColRank`, `gramSubmatrix`, `projComplMatrix`, `schurComplMatrix`, `blockInvTop`, `blockInvBot`, `gramSubmatrix_inv_mulVec_block`, `colSubmatrix_mulVec_blockInv`, `l2OpNorm_schurComplMatrix_inv_le`, `l2OpNorm_blockInvTop_le`, `hasFullColRank_union_of_rip_schur` |
| Section II-A & II-B: Modified-BPDN objective & support-restricted minimizer $\tilde{b}$ (eqs. (2)–(4)) | `Papers/arxiv_0910_1623/RestrictedMinimizer.lean` | `modBpdnObj`, `IsModBpdnGlobalMin`, `IsUniqueModBpdnGlobalMin`, `IsModBpdnSupportMin`, `IsUniqueModBpdnSupportMin`, `existsUnique_isModBpdnSupportMin`, `restrictedModBpdnMin` |
| Section II-B & Appendix A: Genie-aided least squares $c$ & $\|c - x\|$ bounds (eq. (5)) | `Papers/arxiv_0910_1623/RestrictedMinimizer.lean` | `genieLSOn`, `genieLS`, `colSubmatrix_conjTranspose_mulVec_sub_genieLS`, `reducedSupportObj`, `modBpdnObj_eq_reducedSupportObj_add`, `norm_genieLS_sub_le`, `norm_toLp2_genieLS_sub_le`, `norm_toLp2_genieLS_sub_le_of_rip` |
| Section II-B & Appendix A: Subgradient $\partial(\|b_{T^c}\|_1)$, Lemma 1 & formalization note (eqs. (6), (14)–(16)) | `Papers/arxiv_0910_1623/RestrictedMinimizer.lean` | `subgradL1Compl`, `isModBpdnSupportMin_iff_exists_subgrad_gram_eq`, `lemma1_unique_support_min_iff_block_subgrad`, `lemma1_subgrad_norm_eq_one_false_of_zero_unknown`, `lemma1_exists_subgrad_and_mulVec_sub_eq`, `lemma1_lInf_bound`, `lemma1_l2_computable_bound`, `lemma1_l2_rip_bound` |
| Appendix B: Perturbation splitting & local-to-global convexity (eqs. (17)–(24)) | `Papers/arxiv_0910_1623/GlobalRecovery.lean` | `onSupportPart`, `offSupportPart`, `vecL1NormCompl_add_of_support_split`, `norm_toLp2_residual_perturbation_split`, `modBpdnObj_perturbation_sub_eq`, `maxOffSupportCorr`, `modBpdnObj_perturbation_sub_ge`, `exists_delta_pos_modBpdnObj_add_gt_of_direct_cond`, `isUniqueModBpdnGlobalMin_of_direct_cond` |
| Section II-B & Appendix B: Lemma 2 & Theorem 1 (eqs. (7)–(10), (25)–(27)) | `Papers/arxiv_0910_1623/GlobalRecovery.lean` | `offSupportERCVec`, `maxOffSupportERC`, `dotProduct_star_sub_mulVec_colVec_eq`, `isUniqueModBpdnGlobalMin_of_tight_cond`, `maxOffSupportCorr_sub_genieLS_eq_norm`, `lemma2_unique_global_minimizer`, `theorem1_part1_unique_global_minimizer`, `theorem1_part2_lInf_bound`, `theorem1_part2_l2_computable_bound`, `theorem1_part2_l2_rip_bound`, `theorem1_modBpdn_recovery` |
| Section II-B & Section III: Standard BPDN ($T = \emptyset$), known support ($\Delta = \emptyset$), $\gamma^*$, formalization note & real/complex witnesses (eqs. (11)–(13)) | `Papers/arxiv_0910_1623/BpdnComparison.lean` | `bpdn_unique_global_minimizer`, `bpdn_lInf_bound`, `bpdn_l2_computable_bound`, `bpdn_l2_rip_bound`, `eq_genieLS_of_isModBpdnSupportMin_empty_unknown`, `restrictedModBpdnMin_empty_unknown_eq_genieLS`, `criticalGamma`, `erc_cond_iff_criticalGamma_lt`, `section2b_noise_factor_erratum`, `section2b_numerical_comparison`, `theorem1_intended_domain_nonvacuous`, `theorem1_rip_intended_domain_nonvacuous` |
