# Fredholm Perturbation of Spectra of $2 \times 2$ Upper Triangular Matrix (`arXiv:0906.5056v1`)

Lean 4 formalization of the perturbation characterizations for spectra of $2 \times 2$ upper triangular bounded operator matrices $M_C = \begin{pmatrix} A & C \\ 0 & B \end{pmatrix}$ over infinite-dimensional complex separable Hilbert spaces $H \oplus K$, across bounded ($B(K, H)$), invertible ($G(K, H)$), and Fredholm ($\Phi(K, H)$) off-diagonal perturbations $C$.

## Formalization Notes

Source formalized: Shifang Zhang, Huaijie Zhong, and Junde Wu, *Fredholm Perturbation of Spectra of $2 \times 2$ Upper Triangular Matrix*, `arXiv:0906.5056v1` (`main.tex`, compiled portion strictly preceding `\end{document}`).

None.

## Source & Attribution

- **Title**: *Fredholm Perturbation of Spectra of $2 \times 2$ Upper Triangular Matrix*
- **Authors**: Shifang Zhang, Huaijie Zhong, and Junde Wu
- **Copyright**: Copyright © 2009 the authors (retained under the Creative Commons Attribution 3.0 Unported license)
- **Source**: [https://arxiv.org/abs/0906.5056](https://arxiv.org/abs/0906.5056) (`arXiv:0906.5056v1`); published in *Acta Math. Sinica Chinese Series*, 2011 (54), 581–590
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`) — [https://creativecommons.org/licenses/by/3.0/](https://creativecommons.org/licenses/by/3.0/) ([legalcode](https://creativecommons.org/licenses/by/3.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adaptation are provided without warranties of any kind (see Sections 5–6 of CC BY 3.0, [https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv-0906.5056.lean`, `Papers/arxiv-0906.5056/*.lean`, and `README.md`) is an AI-generated adaptation derived from `arXiv:0906.5056v1`, translating the mathematical definitions, statements, and proofs into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.
- **Coverage**: All compiled mathematical statements in `main.tex` strictly preceding `\end{document}` (Lemmas 1–6 and Theorems 1–5) are formalized on genuine complex separable Hilbert spaces (`InnerProductSpace ℂ`, `CompleteSpace`, `SeparableSpace`, `¬ FiniteDimensional ℂ`), together with self-contained proofs of the underlying bounded-perturbation formulas (Equations (1)–(3)) and the dual upper semi-Fredholm ($\sigma_{\mathrm{SF}+}$) spectral identity. Text appearing after `\end{document}` in the source file is not part of the compiled paper and is excluded.
- **Reusable operator theory**: One-sided invertibility (`IsLeftInvertible`, `IsRightInvertible`), semi-Fredholm and semi-Weyl operator classes and spectra, unitary classification of separable Hilbert spaces, and the Hilbert-space non-compactness characterization live in `PaperLib.Analysis.Fredholm.SemiWeylSpectra`; $2 \times 2$ block operator matrices live in `PaperLib.Analysis.InnerProductSpace.BlockOperator`.

## Section-to-Module Mapping

All paper-specific declarations live in `namespace Papers.arxiv_0906_5056`.

| Source section / item | `main.tex` lines | Lean module | Main declarations |
|:--- |:--- |:--- |:--- |
| Section 1 (definitions & $M_C$) | 47–148 | `Preliminaries.lean`, `SemiWeylSpectra.lean` | `Papers.arxiv_0906_5056.upperTriangularOp`, `ContinuousLinearMap.IsLeftInvertible`, `ContinuousLinearMap.IsRightInvertible`, `ContinuousLinearMap.IsUpperSemiWeyl`, `ContinuousLinearMap.IsLowerSemiWeyl`, `ContinuousLinearMap.leftSpectrum`, `ContinuousLinearMap.rightSpectrum`, `ContinuousLinearMap.upperSemiFredholmSpectrum`, `ContinuousLinearMap.lowerSemiFredholmSpectrum`, `ContinuousLinearMap.upperSemiWeylSpectrum`, `ContinuousLinearMap.lowerSemiWeylSpectrum` |
| Section 2, Lemma 1 & Eq. (2) | 164–286 | `WeylEssentialSpectrum.lean` | `Papers.arxiv_0906_5056.exists_upperTriangularOp_isWeyl_tfae` |
| Section 2, Theorem 1 ($\sigma_w$) | 293–297 | `WeylEssentialSpectrum.lean` | `Papers.arxiv_0906_5056.iInter_weylSpectrum_upperTriangularOp` |
| Section 2, Lemma 2 & Eq. (3) | 301–325 | `WeylEssentialSpectrum.lean` | `Papers.arxiv_0906_5056.exists_upperTriangularOp_isFredholm_tfae` |
| Section 2, Theorem 2 ($\sigma_e$) | 331–334 | `WeylEssentialSpectrum.lean` | `Papers.arxiv_0906_5056.iInter_essentialSpectrum_upperTriangularOp` |
| Section 2, Lemma 3 & Eq. (1) | 344–361 | `WeylEssentialSpectrum.lean` | `Papers.arxiv_0906_5056.exists_upperTriangularOp_isInvertible_tfae` |
| Section 2, Theorem 3 ($\sigma$) | 369–372 | `WeylEssentialSpectrum.lean` | `Papers.arxiv_0906_5056.iInter_spectrum_upperTriangularOp` |
| Section 2, Lemma 4 | 381–404 | `Preliminaries.lean` | `Papers.arxiv_0906_5056.not_isSemiFredholm_upperTriangularOp_of_isCompactOperator` |
| Section 2, Lemma 5 | 407–441 | `SemiWeylPerturbation.lean` | `Papers.arxiv_0906_5056.nonCompact_upperTriangularOp_tfae_right` |
| Section 2, Lemma 6 | 448–455 | `SemiWeylPerturbation.lean` | `Papers.arxiv_0906_5056.nonCompact_upperTriangularOp_tfae_left` |
| Section 2, Theorem 4 ($\sigma_{\mathrm{SF}-}, \sigma_r, \sigma_{\mathrm{sw}}$) | 463–548 | `SemiWeylPerturbation.lean` | `Papers.arxiv_0906_5056.iInter_lowerSemiFredholmSpectrum_upperTriangularOp`, `Papers.arxiv_0906_5056.iInter_rightSpectrum_upperTriangularOp`, `Papers.arxiv_0906_5056.iInter_lowerSemiWeylSpectrum_upperTriangularOp` |
| Section 2, Theorem 5 ($\sigma_l, \sigma_{\mathrm{aw}}$) & dual $\sigma_{\mathrm{SF}+}$ | 554–557 | `SemiWeylPerturbation.lean` | `Papers.arxiv_0906_5056.iInter_leftSpectrum_upperTriangularOp`, `Papers.arxiv_0906_5056.iInter_upperSemiWeylSpectrum_upperTriangularOp`, `Papers.arxiv_0906_5056.iInter_upperSemiFredholmSpectrum_upperTriangularOp` |
