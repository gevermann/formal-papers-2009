# On Supremum of Bounded Quantum Observable (`arXiv:0904.3954v1`)

## Source & Attribution

- **Title**: *On supremum of bounded quantum observable*
- **Author(s)**: Liu Weihua, Wu Junde
- **Copyright**: Copyright © 2009 Liu Weihua, Wu Junde (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0904.3954 (`arXiv:0904.3954v1`); DOI: https://doi.org/10.1063/1.3204082; J. Math. Phys. 50, 083513,2009
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This Lean 4 formalization proves all mathematical definitions, lemmas, and theorems in Sections 1–3 of *On supremum of bounded quantum observable* (`arXiv:0904.3954v1`) unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). It is built on `Mathlib` bounded operators and orthogonal projections (`IsStarProjection`, `selfAdjoint (H →L[ℂ] H)`), `TauCeti` projection-valued measures (`TauCeti.ProjValMeasure`), and real spectral measures (`ContinuousLinearMap.realSpectralPVM`, `LinearPMap.realSpectralPVM`).

Formalized results include:

- **Section 1 (Preliminaries & Gudder's Logic Order)**: orthogonal projection lattice operations (`projInf`, `projSup`), range and null projections (`rangeProj`, `nullProj`), Gudder's logic order (`logicLE`), partial-order laws (`logicLE_refl`, `logicLE_trans`, `logicLE_antisymm`), Lemma 1.1 (`eq_mul_rangeProj_of_logicLE`), Lemma 1.2 (`starProjection_le_iff_logicLE`, `isGLB_projInf_logicLE`, `isLUB_projSup_logicLE`), Gudder's spectral characterization (`logicLE_iff_forall_realSpectralPVM_proj_le`), and Lemma 1.3 (`realSpectralPVM_singleton_zero`, `realSpectralPVM_compl_singleton_zero`, `rangeProj_add_nullProj`, `rangeProj_sup_rangeProj`).
- **Section 2 (Spectral Measure Lemmas)**: Lemma 2.1 (`realSpectralPVM_proj_of_logicLE`, `realSpectralPVM_proj_of_notMem_zero_of_logicLE`, `realSpectralPVM_singleton_zero`, `realSpectralPVM_proj_of_mem_zero_of_logicLE`), Lemma 2.2 (`realSpectralPVM_proj_mul_eq_zero_of_logicLE`), and Lemma 2.3 (`supProj`, `hasSum_supProj_of_pairwise_disjoint`, `supPVM`).
- **Section 3 (Main Theorems & Examples)**: Theorem 3.1 (`isLogicSup_supObservable`, `exists_isLogicSup_of_spectralDisjointOffZero`), Theorem 3.2 (`exists_isLogicSup_iff`, `eq_integral_truncIdSymbol_supPVM_of_isLogicSup`, `logicSup_iff_and_representation`), and concrete 2-dimensional examples on `EuclideanSpace ℂ (Fin 2)` witnessing both a nontrivial supremum and non-existence (`exists_nontrivial_logicSup_fin2`, `not_exists_logicSup_one_two_fin2`).

Remark 3.3 in Section 3 is an informal physical interpretation of Theorem 3.2 and introduces no additional mathematical statement.

## Module Structure

- `Papers/arxiv-0904.3954.lean`: root module importing all four sub-modules.
- `Papers/arxiv-0904.3954/Basic.lean`: orthogonal projection lattice (`projInf`, `projSup`), range and null projections (`rangeProj`, `nullProj`), Gudder's logic order (`logicLE`), Lemma 1.1, Lemma 1.2, and the operator identities of Lemma 1.3.
- `Papers/arxiv-0904.3954/SpectralDecomposition.lean`: truncated identity Borel symbol (`truncIdSymbol`), spectral identities of Lemma 1.3, Lemma 2.1 (`restrictedPVM`), Gudder's spectral characterization of `logicLE`, and Lemma 2.2.
- `Papers/arxiv-0904.3954/SupremumSpectralMeasure.lean`: off-zero spectral orthogonality (`SpectralDisjointOffZero`), piecewise projection construction (`supProj`), strong countable additivity and spectral measure packaging (`supPVM`, Lemma 2.3), and the generated observable `supObservable` with `realSpectralPVM_supObservable`.
- `Papers/arxiv-0904.3954/MainResults.lean`: logic supremum predicate (`IsLogicSup`), Theorems 3.1 and 3.2, and concrete 2-dimensional verification examples.
