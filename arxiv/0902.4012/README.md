# When Is the Diagonal Functor Frobenius? (`arXiv:0902.4012v2`)

Lean 4 (`v4.36.0`) formalization of Alexandru Chirvasitu, *When is the diagonal functor Frobenius?* (`arXiv:0902.4012v2`).

## Formalization Notes

All formalizable definitions, lemmas, propositions, theorems, and examples in
`main.tex` (`arXiv:0902.4012v2`) hold as stated. For formalization
clarity:
- In Remark 3.4 (line 941), the source explicitly treats the regular module $R$ as a non-zero
  small object of ${}_R\mathcal{M}$; in Lean, where `Ring R` also admits the trivial zero ring
  (`Subsingleton R`), the non-zero ring convention is expressed via `[Nontrivial R]` alongside
  unconditional `[Ring R]` characterizations (`Subsingleton R ∨ ...`) covering the zero ring as
  well.
- In Remark 1.3 (line 204) and Section 3 (line 790), the source assumes categories $I$ are
  non-empty after characterizing the empty category via zero objects; the main characterizations
  for `Type u` (Theorem 3.1) and `ModuleCat.{u} R` (Theorem 3.2) in fact hold for empty index
  categories `I` without an explicit `[Nonempty I]` hypothesis.

## Source & Attribution

- **Title**: *When is the diagonal functor Frobenius?*
- **Author**: Alexandru Chirvasitu
- **Copyright**: Copyright © 2009 Alexandru Chirvasitu, retained under the source paper license.
- **Source**: https://arxiv.org/abs/0902.4012v2 (`arXiv:0902.4012v2`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`), https://creativecommons.org/licenses/by/3.0/ (legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: The original paper is licensed without warranties of any kind; see Sections 5–6 of https://creativecommons.org/licenses/by/3.0/legalcode.
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-0902.4012.lean` and `Papers/arxiv-0902.4012/*.lean`) and companion documentation (`README.md`) constitute an AI-generated formalization adapted from the source preprint, translating its mathematical definitions, theorem statements, examples, and proofs into Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

- **Coverage**: All formalizable compiled definitions, remarks, lemmas, propositions, theorems, monoid corollaries, and examples across the Introduction and Sections 1–3 of `arXiv:0902.4012v2` are formalized over genuine categorical and algebraic carriers (`Type u`, `ModuleCat.{u} R` for arbitrary possibly non-commutative rings `R`, `SingleObj M`, `Discrete J`, `ConnectedComponents I`, and `TorsionModuleCat R` over discrete valuation rings `R`).
- **Expository remarks & open problems**: The source's explicitly unproved universal-algebra overview (Section 2, lines 315–331), unproved remark on general Noetherian local integral domains (Remark 3.6), and three open-ended research questions (Section 4, Problems 1–3) are informal exposition in the preprint and are not formalized as theorems.
- **Formalization notes**: Clarified conventions for `[Nontrivial R]` and empty index categories are documented above under `## Formalization Notes`.

## Section-to-Module Mapping

- **Umbrella module**: [`Papers/arxiv-0902.4012.lean`](Papers/arxiv_0902_4012/) (`'Papers.arxiv_0902_4012'`, paper declarations in `namespace Papers.arxiv_0902_4012`).

| Module | Source section (`arXiv:0902.4012v2`) | Key Lean declarations |
|:--- |:--- |:--- |
| `PaperLib/CategoryTheory/Adjunction/Frobenius.lean` | Section 1 (Definition 1.1, Remarks 1.2–1.3, Lemma 1.4) | `CategoryTheory.Functor.IsFrobenius`, `CategoryTheory.IsFrobeniusCategory`, `CategoryTheory.isFrobeniusCategory_iff_nonempty_lim_iso_colim`, `CategoryTheory.isFrobeniusCategory_of_isEmpty_iff_hasZeroObject`, `CategoryTheory.IsFrobeniusCategory.of_connectedComponents`, `CategoryTheory.IsFrobeniusCategory.discrete_connectedComponents`, `CategoryTheory.IsFrobeniusCategory.component_of_hasZeroObject`, `CategoryTheory.isFrobeniusCategory_iff_connectedComponents` |
| `PaperLib/CategoryTheory/Adjunction/FrobeniusShapes.lean` | Sections 2–3 (Remark 2.5, Lemmas 2.9–2.10, Proposition 3.3, Remark 3.4) | `CategoryTheory.isFrobeniusCategory_singleObj_withOne_punit`, `CategoryTheory.isFrobeniusCategory_singleObj_withOne_of_group`, `CategoryTheory.nonempty_hom_of_isFrobeniusCategory_of_exists_not_isInitial`, `CategoryTheory.IsCoproductSmall`, `CategoryTheory.isFrobeniusCategory_discrete_iff_finite`, `CategoryTheory.isCoproductSmall_moduleCat_self`, `CategoryTheory.isFrobeniusCategory_moduleCat_discrete_iff_finite` |
| [`Defs.lean`](Papers/arxiv_0902_4012/Defs.lean) | Section 2 (Definition 2.1, Remarks 2.2–2.3, Definition 2.6) | `MemFreeSubset`, `IsAdmissibleCategory`, `Adjunction.injective_unit_app_of_exists_nontrivial`, `Adjunction.isEmpty_iso_leftAdjoint_of_isEmpty_of_nonempty`, `Adjunction.mono_leftAdjoint_map_of_injective`, `instIsAdmissibleCategoryType`, `instIsAdmissibleCategoryModuleCat`, `IsLeftInvariantSystem`, `IsRightInvariantSystem`, `IsInvariantSystem`, `InvariantSystem`, `InvariantSystem.card` |
| [`Admissible.lean`](Papers/arxiv_0902_4012/Admissible.lean) | Section 2 (Lemma 2.4, Theorem 2.7) | `MemFreeSubset.subset_of_minimal_finite`, `IsAdmissibleCategory.nonempty_hom_of_isFrobeniusCategory`, `IsAdmissibleCategory.exists_isInvariantSystem_of_isFrobeniusCategory`, `IsAdmissibleCategory.nonempty_invariantSystem_of_isFrobeniusCategory` |
| [`EnvelopingGroupoid.lean`](Papers/arxiv_0902_4012/EnvelopingGroupoid.lean) | Section 2 (enveloping groupoid, Proposition 2.8) | `InvariantSystem.EndGroup`, `InvariantSystem.idem`, `InvariantSystem.EnvelopingGroupoid`, `InvariantSystem.toEnvelopingGroupoid`, `InvariantSystem.VertexGroup`, `InvariantSystem.singleObjEquivalence`, `InvariantSystem.isFrobeniusCategory_iff_singleObj_endGroup`, `InvariantSystem.isFrobeniusCategory_iff_envelopingGroupoid`, `InvariantSystem.isFrobeniusCategory_iff_singleObj_vertexGroup` |
| [`SetsAndModules.lean`](Papers/arxiv_0902_4012/SetsAndModules.lean) | Introduction & Section 3 (Theorems 3.1–3.2, Proposition 3.7) | `isFrobeniusCategory_type_discrete_iff`, `isFrobeniusCategory_type_singleObj_group_iff`, `isFrobeniusCategory_type_iff`, `isFrobeniusCategory_type_iff_exists_singleton`, `isFrobeniusCategory_type_singleObj_monoid_iff`, `isFrobeniusCategory_moduleCat_singleObj_group_iff`, `isFrobeniusCategory_moduleCat_iff`, `isFrobeniusCategory_moduleCat_singleObj_monoid_iff`, `isFrobeniusCategory_moduleCat_matrix_zmod3_withOne_zmod2`, `isFrobeniusCategory_moduleCat_zmod3_sum_example` |
| [`TorsionExample.lean`](Papers/arxiv_0902_4012/TorsionExample.lean) | Section 3 (Example 3.5) | `TorsionModuleCat`, `TorsionModuleCat.inclAdj`, `TorsionModuleCat.instAbelian`, `TorsionModuleCat.instHasLimits`, `TorsionModuleCat.instHasColimits`, `TorsionModuleCat.piIsoTorsionSubmodulePi`, `TorsionModuleCat.exists_not_isZero_and_isCoproductSmall`, `TorsionModuleCat.isFrobeniusCategory_discrete_iff_finite`, `TorsionModuleCat.isZero_of_projective_of_isCoproductSmall`, `TorsionModuleCat.isEmpty_equivalence_moduleCat` |

## Verification Commands

```bash
lake build --no-ansi -q PaperLib.CategoryTheory.Adjunction 'Papers.arxiv_0902_4012'
lake exe runLinter --no-build PaperLib.CategoryTheory.Adjunction.Frobenius PaperLib.CategoryTheory.Adjunction.FrobeniusShapes PaperLib.CategoryTheory.Adjunction 'Papers.arxiv_0902_4012'
lake exe module-system PaperLib Papers
lake exe axioms --module PaperLib.CategoryTheory.Adjunction
lake exe axioms --module 'Papers.arxiv_0902_4012'
```
