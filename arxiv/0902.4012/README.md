# When Is the Diagonal Functor Frobenius? (`arXiv:0902.4012v2`)

Lean 4 (`v4.36.0`) formalization of Alexandru Chirvasitu, *When is the diagonal functor Frobenius?* (`arXiv:0902.4012v2`).

## Formalization Notes

All formalizable definitions, lemmas, propositions, theorems, and examples in
`main.tex` (`arXiv:0902.4012v2`) hold as stated. For formalization clarity:
- `IsAdmissibleCategory` (`Papers/arxiv_0902_4012/Defs.lean`) directly encodes Definition 2.1(1)–(4)
  (TeX label `de:adm`, `main.tex:276-291`), including condition (4) (existence of a smallest finite
  supporting subset `Y ⊆ X` for every `t : U.obj (T.obj X)`).
  `MemFreeSubset.subset_of_minimal_finite` (`Papers/arxiv_0902_4012/Admissible.lean`) deduces
  minimality among all (not necessarily finite) supporting subsets `W ⊆ X`, and Lemma 2.4 (TeX
  label `le:strcon`, `main.tex:367-371`) is formalized as
  `IsAdmissibleCategory.nonempty_hom_of_isFrobeniusCategory`
  (`Papers/arxiv_0902_4012/Admissible.lean`).
- In Definition 2.1(3) (TeX label `de:adm`, `main.tex:285`), an admissible category must possess an
  object whose underlying set has at least two elements; accordingly
  `instIsAdmissibleCategoryModuleCat` carries `[Nontrivial R]` (over the zero ring `Subsingleton R`,
  every `R`-module is a singleton). Likewise, in Remark 3.4 (TeX label `re:smobj`,
  `main.tex:939-944`), Proposition 3.3 (TeX label `pr:Iov1`, `main.tex:907-911`), Proposition 3.7
  (TeX label `pr:Frobgr`, `main.tex:975-979`), and Theorem 3.2 (TeX label `th:R-Mod`,
  `main.tex:878-882`), the source explicitly treats the regular module `R` as a non-zero small
  object of ${}_R\mathcal{M}$; in Lean, where `Ring R` also admits the trivial zero ring
  (`Subsingleton R`), the non-zero ring convention is expressed via `[Nontrivial R]` alongside
  unconditional `[Ring R]` characterizations (`Subsingleton R ∨ ...`) covering the zero ring as
  well.
- In Remark 1.3 (`main.tex:202-206`) and Section 3 (TeX label `se:3`, `main.tex:790`), the source
  assumes categories $I$ are non-empty after characterizing the empty category via zero objects; the
  main characterizations for `Type u` (Theorem 3.1, TeX label `th:Set`, `main.tex:820-824`) and
  `ModuleCat.{u} R` (Theorem 3.2, TeX label `th:R-Mod`, `main.tex:878-882`) in fact hold for empty
  index categories `I` without an explicit `[Nonempty I]` hypothesis.

## Source & Attribution

- **Title**: *When is the diagonal functor Frobenius?*
- **Author**: Alexandru Chirvasitu
- **Copyright**: Copyright © 2009 Alexandru Chirvasitu, retained under the source paper license.
- **Source**: https://arxiv.org/abs/0902.4012v2 (`arXiv:0902.4012v2`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`), https://creativecommons.org/licenses/by/3.0/ (legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: The original paper is licensed without warranties of any kind; see Sections 5–6 of https://creativecommons.org/licenses/by/3.0/legalcode.
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_0902_4012/*.lean`) and companion documentation (`README.md`) constitute an AI-generated formalization adapted from the source preprint, translating its mathematical definitions, theorem statements, examples, and proofs into Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

- **Coverage**: All formalizable compiled definitions, remarks, lemmas, propositions, theorems, monoid corollaries, and examples across the Introduction and Sections 1–3 of `arXiv:0902.4012v2` are formalized over genuine categorical and algebraic carriers (`Type u`, `ModuleCat.{u} R` for arbitrary possibly non-commutative rings `R`, `SingleObj M`, `Discrete J`, `ConnectedComponents I`, and `TorsionModuleCat R` over discrete valuation rings `R`).
- **Expository remarks & open problems**: The source's explicitly unproved universal-algebra overview (Section 2, `main.tex:315-331`), unproved remark on general Noetherian local integral domains (Remark 3.6, TeX label `re:genex`, `main.tex:954-957`), and three open-ended research questions (Section 4, TeX label `se:4`, Problems 1–3, `main.tex:1056-1087`) are informal exposition in the preprint and are not formalized as theorems.
- **Formalization notes**: Clarified conventions for `IsAdmissibleCategory`, `[Nontrivial R]`, and empty index categories are documented above under `## Formalization Notes`.

## Section-to-Module Mapping

- **Modules**: [`Papers/arxiv_0902_4012/`](Papers/arxiv_0902_4012/) (`Papers_arxiv_0902_4012`, paper declarations in `namespace Papers.arxiv_0902_4012`).

| Source item & TeX label (`arXiv:0902.4012v2`) | Module | Key Lean declarations |
|:--- |:--- |:--- |
| Definition 1.1 (unlabeled, `main.tex:180-184`), Remarks 1.2–1.3 (`main.tex:187-206`) | `PaperLib/CategoryTheory/Adjunction/Frobenius.lean` | `CategoryTheory.Functor.IsFrobenius`, `CategoryTheory.IsFrobeniusCategory`, `CategoryTheory.isFrobeniusCategory_iff_nonempty_lim_iso_colim`, `CategoryTheory.isFrobeniusCategory_of_isEmpty_iff_hasZeroObject` |
| Lemma 1.4 (`le:discr_conn`, `main.tex:212-231`) | `PaperLib/CategoryTheory/Adjunction/Frobenius.lean` | `CategoryTheory.IsFrobeniusCategory.of_connectedComponents`, `CategoryTheory.IsFrobeniusCategory.discrete_connectedComponents`, `CategoryTheory.IsFrobeniusCategory.component_of_hasZeroObject`, `CategoryTheory.isFrobeniusCategory_iff_connectedComponents` |
| Definition 2.1 (`de:adm`, `main.tex:276-291`), Remarks 2.2–2.3 (`re:defrem1`, `re:defrem2`, `main.tex:299-310`), admissibility of `Set` & `_R M` (`main.tex:332`), Definition 2.6 (`de:inv`, `main.tex:430-438`) | [`Defs.lean`](Papers/arxiv_0902_4012/Defs.lean) | `Papers.arxiv_0902_4012.MemFreeSubset`, `Papers.arxiv_0902_4012.IsAdmissibleCategory`, `Papers.arxiv_0902_4012.Adjunction.injective_unit_app_of_exists_nontrivial`, `Papers.arxiv_0902_4012.Adjunction.isEmpty_iso_leftAdjoint_of_isEmpty_of_nonempty`, `Papers.arxiv_0902_4012.Adjunction.mono_leftAdjoint_map_of_injective`, `Papers.arxiv_0902_4012.instIsAdmissibleCategoryType`, `Papers.arxiv_0902_4012.instIsAdmissibleCategoryModuleCat`, `Papers.arxiv_0902_4012.IsLeftInvariantSystem`, `Papers.arxiv_0902_4012.IsRightInvariantSystem`, `Papers.arxiv_0902_4012.IsInvariantSystem`, `Papers.arxiv_0902_4012.InvariantSystem`, `Papers.arxiv_0902_4012.InvariantSystem.card` |
| Lemma 2.4 (`le:strcon`, `main.tex:367-371`), Remark 2.5 (`re:noninit`, `main.tex:401-405`), Theorem 2.7 (`th:Frob>inv`, `main.tex:470-474`) | [`Admissible.lean`](Papers/arxiv_0902_4012/Admissible.lean) | `Papers.arxiv_0902_4012.MemFreeSubset.subset_of_minimal_finite`, `Papers.arxiv_0902_4012.IsAdmissibleCategory.nonempty_hom_of_isFrobeniusCategory`, `Papers.arxiv_0902_4012.IsAdmissibleCategory.exists_isInvariantSystem_of_isFrobeniusCategory`, `Papers.arxiv_0902_4012.IsAdmissibleCategory.nonempty_invariantSystem_of_isFrobeniusCategory` |
| Enveloping groupoid (`main.tex:522-536`), Proposition 2.8 (`pr:cat<>grp`, `main.tex:550-554`) | [`EnvelopingGroupoid.lean`](Papers/arxiv_0902_4012/EnvelopingGroupoid.lean) | `Papers.arxiv_0902_4012.InvariantSystem.EndGroup`, `Papers.arxiv_0902_4012.InvariantSystem.idem`, `Papers.arxiv_0902_4012.InvariantSystem.EnvelopingGroupoid`, `Papers.arxiv_0902_4012.InvariantSystem.toEnvelopingGroupoid`, `Papers.arxiv_0902_4012.InvariantSystem.VertexGroup`, `Papers.arxiv_0902_4012.InvariantSystem.singleObjEquivalence`, `Papers.arxiv_0902_4012.InvariantSystem.isFrobeniusCategory_iff_singleObj_endGroup`, `Papers.arxiv_0902_4012.InvariantSystem.isFrobeniusCategory_iff_envelopingGroupoid`, `Papers.arxiv_0902_4012.InvariantSystem.isFrobeniusCategory_iff_singleObj_vertexGroup` |
| Remark 2.5 (`re:noninit`, `main.tex:401-405`), Lemma 2.9 (`le:mon2`, `main.tex:581-585`), Lemma 2.10 (`le:G>G+`, `main.tex:648-652`), Proposition 3.3 (`pr:Iov1`, `main.tex:907-911`), Remark 3.4 (`re:smobj`, `main.tex:939-944`) | `PaperLib/CategoryTheory/Adjunction/FrobeniusShapes.lean` | `CategoryTheory.nonempty_hom_of_isFrobeniusCategory_of_exists_not_isInitial`, `CategoryTheory.isFrobeniusCategory_singleObj_withOne_punit`, `CategoryTheory.isFrobeniusCategory_singleObj_withOne_of_group`, `CategoryTheory.IsCoproductSmall`, `CategoryTheory.isFrobeniusCategory_discrete_iff_finite`, `CategoryTheory.isCoproductSmall_moduleCat_self`, `CategoryTheory.isFrobeniusCategory_moduleCat_discrete_iff_finite` |
| Intro monoids (`main.tex:139`), Theorem 3.1 (`th:Set`, `main.tex:820-824`), Theorem 3.2 (`th:R-Mod`, `main.tex:878-882`), Proposition 3.3 (`pr:Iov1`, `main.tex:907-911`), Proposition 3.7 (`pr:Frobgr`, `main.tex:975-979`) | [`SetsAndModules.lean`](Papers/arxiv_0902_4012/SetsAndModules.lean) | `Papers.arxiv_0902_4012.isFrobeniusCategory_type_discrete_iff`, `Papers.arxiv_0902_4012.isFrobeniusCategory_type_singleObj_group_iff`, `Papers.arxiv_0902_4012.isFrobeniusCategory_type_iff`, `Papers.arxiv_0902_4012.isFrobeniusCategory_type_iff_exists_singleton`, `Papers.arxiv_0902_4012.isFrobeniusCategory_type_singleObj_monoid_iff`, `Papers.arxiv_0902_4012.isFrobeniusCategory_moduleCat_discrete_iff_or_subsingleton`, `Papers.arxiv_0902_4012.isFrobeniusCategory_moduleCat_singleObj_group_iff`, `Papers.arxiv_0902_4012.isFrobeniusCategory_moduleCat_iff`, `Papers.arxiv_0902_4012.isFrobeniusCategory_moduleCat_singleObj_monoid_iff`, `Papers.arxiv_0902_4012.isFrobeniusCategory_moduleCat_matrix_zmod3_withOne_zmod2`, `Papers.arxiv_0902_4012.isFrobeniusCategory_moduleCat_zmod3_sum_example` |
| Remark 3.4 (`re:smobj`, `main.tex:939-944`), Example 3.5 (`ex:1`, `main.tex:947-950`), Remark 3.6 (`re:genex`, `main.tex:954-957`) | [`TorsionExample.lean`](Papers/arxiv_0902_4012/TorsionExample.lean) | `Papers.arxiv_0902_4012.TorsionModuleCat`, `Papers.arxiv_0902_4012.TorsionModuleCat.inclAdj`, `Papers.arxiv_0902_4012.TorsionModuleCat.instAbelian`, `Papers.arxiv_0902_4012.TorsionModuleCat.instHasLimits`, `Papers.arxiv_0902_4012.TorsionModuleCat.instHasColimits`, `Papers.arxiv_0902_4012.TorsionModuleCat.piIsoTorsionSubmodulePi`, `Papers.arxiv_0902_4012.TorsionModuleCat.exists_not_isZero_and_isCoproductSmall`, `Papers.arxiv_0902_4012.TorsionModuleCat.isFrobeniusCategory_discrete_iff_finite`, `Papers.arxiv_0902_4012.TorsionModuleCat.isZero_of_projective_of_isCoproductSmall`, `Papers.arxiv_0902_4012.TorsionModuleCat.isEmpty_equivalence_moduleCat` |

## Verification Commands

```bash
lake build --no-ansi -q Papers_arxiv_0902_4012
lake exe runLinter --no-build Papers.arxiv_0902_4012.Defs Papers.arxiv_0902_4012.Admissible Papers.arxiv_0902_4012.EnvelopingGroupoid Papers.arxiv_0902_4012.SetsAndModules Papers.arxiv_0902_4012.TorsionExample
lake exe module-system Papers.arxiv_0902_4012.Defs Papers.arxiv_0902_4012.Admissible Papers.arxiv_0902_4012.EnvelopingGroupoid Papers.arxiv_0902_4012.SetsAndModules Papers.arxiv_0902_4012.TorsionExample
lake exe axioms --module Papers.arxiv_0902_4012.Defs --module Papers.arxiv_0902_4012.Admissible --module Papers.arxiv_0902_4012.EnvelopingGroupoid --module Papers.arxiv_0902_4012.SetsAndModules --module Papers.arxiv_0902_4012.TorsionExample
```
