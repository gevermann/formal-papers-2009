# Algorithms for Weighted Boolean Optimization (`arXiv:0903.0843`)

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, problem translations,
unsatisfiability-based optimization algorithms (`msu1`, `wmsu1`, `wbo`, `wboMaxSharing`),
correctness theorems (including **Theorem 1**), relaxation-variable sharing and maximum-matching
reduction, and all four worked examples from Sections 2–4 of *"Algorithms for Weighted Boolean
Optimization"* by Vasco Manquinho, Joao Marques-Silva, and Jordi Planes (`arXiv:0903.0843`).
Section 5 of the paper reports empirical solver benchmark tables and cactus plots, which are
experimental evaluations rather than mathematical claims.

All theorems are proved without `sorry` strictly under standard Lean axioms.

## Source & Attribution

- **Title**: *Algorithms for Weighted Boolean Optimization*
- **Author(s)**: Vasco Manquinho, Joao Marques-Silva, Jordi Planes
- **Copyright**: Copyright © 2009 Vasco Manquinho, Joao Marques-Silva, Jordi Planes (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0903.0843 (`arXiv:0903.0843`); arXiv:0903.0843
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_0903_0843.lean` | Root umbrella re-exporting all submodules |
| `Papers/arxiv_0903_0843/Defs.lean` | `WPMaxSAT`, `PBO`, `WBO`, heavy-weight encoding, objective normal form, PB cardinality and relaxation |
| `Papers/arxiv_0903_0843/Translations.lean` | Exact reductions among `WPMaxSAT`, `PBO`, and `WBO`, clause replication, and PBO upper-bound tightening |
| `Papers/arxiv_0903_0843/CoreSolver.lean` | `PBCoreOracle`, `CNFCoreOracle`, computable `decidePB`, `musPBOracle`, `musCNFOracle`, and `pboLinearSearch` |
| `Papers/arxiv_0903_0843/WMSU1.lean` | Algorithm 1 (`msu1`), Algorithm 2 (`wmsu1`), Theorem 1 (`wmsu1_correct`), and replica-collapse equivalence |
| `Papers/arxiv_0903_0843/WBO.lean` | Core-guided `wbo` / `wboWithStrategy` and dominant-literal relaxation-variable sharing |
| `Papers/arxiv_0903_0843/MatchingSharing.lean` | Sharing compatibility graph, `minRelaxVars_eq_sub_maxMatching`, Edmonds poly-time recall, and `wboMaxSharing` |
| `Papers/arxiv_0903_0843/Examples.lean` | Worked Examples 1–4 and unconditional intended-domain joint non-vacuity witnesses |

## Correspondence with the Source Paper

All Lean declarations reside in `namespace Papers.arxiv_0903_0843`. Line numbers refer to
`main.tex`.

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| §2.1 MaxSAT / Partial / Weighted / Weighted Partial MaxSAT (L143–171) | `WPMaxSAT`, `WPMaxSAT.ofMaxSAT`, `WPMaxSAT.ofPartialMaxSAT`, `WPMaxSAT.ofWeightedMaxSAT`, `WPMaxSAT.isOptimal_iff_max_satWeight`, `WPMaxSAT.toWeightedMaxSAT`, `WPMaxSAT.toWeightedMaxSAT_correct` |
| §2.2 PBO, normal-form objective reduction, linear search (L172–237) | `PBO`, `PBO.toVeriPBObjective`, `PBO.veriPBObjective_eq_nonneg_lhs_add_offset`, `PBO.withUpperBound`, `PBO.isOptimal_of_unsat_withUpperBound`, `pboLinearSearch`, `pboLinearSearch_correct` |
| §2.3 Weighted Partial MaxSAT to PBO (L249–260) | `wpMaxSATToPBO`, `wpMaxSATToPBO_feasible_iff`, `wpMaxSATToPBO_optVal_eq` |
| §2.3 Example 1 (`eq:wms_instance`, `eq:pbo_instance`, L262–285) | `example1WPMaxSAT`, `example1_optCost_eq_five`, `example1_pbo_optVal_eq_five` |
| §2.3 PBO to Weighted Partial MaxSAT (L287–302) | `pbToCNF`, `eval_pbToCNF_iff`, `eval_singleton_iff_clause_toPB`, `pboToWPMaxSAT`, `pboToWPMaxSAT_correct`, `pboToWPMaxSATWith`, `pboToWPMaxSATWith_optCost_eq` |
| §2.3 Example 2 (`eq:pbo_instance2`, `eq:wms_instance2`, L304–327) | `example2PBO`, `example2_optVal_eq_three`, `example2_translations_and_linearSearch` |
| §3 Algorithm 1 (`msu1`, Fu & Malik 2006) & `= 1` vs `≤ 1` note (L340–402) | `CardMode`, `msu1Step`, `msu1`, `msu1_correct` |
| §3 Soft-clause weight replication & `wmsu1` collapse (L404–416, L500–504) | `WPMaxSAT.replicateSoft`, `WPMaxSAT.replicateSoft_correct`, `wmsu1Step_collapses_replicas` |
| §3 Algorithm 2 (`wmsu1`) & **Theorem 1** (L420–515) | `wmsu1Step`, `wmsu1Step_invariant`, `wmsu1`, `wmsu1_correct`, `wmsu1Concrete`, `wmsu1Concrete_correct` |
| §3 Example 3 (`wmsu1` on Example 1, L480–498) | `example3Core`, `example3_wmsu1_spec` |
| §4 WBO definition & linear-size reductions (L517–547, L645–650) | `WBO`, `WBO.isOptimal_iff_max_satWeight`, `wpMaxSATToWBO`, `wpMaxSATToWBO_optCost_eq`, `pboToWBO`, `pboToWBO_correct`, `wboToPBO`, `wboToPBO_optVal_eq` |
| §4.1 Core-guided WBO algorithm & relaxation-variable sharing (L548–597) | `relaxPB`, `holds_relaxPB_iff`, `HasDominantLit`, `CanShareRelaxVar`, `not_both_unsat_of_canShareRelaxVar`, `ValidRelaxAssign`, `wboStepWithAssign_invariant`, `wboWithStrategy`, `wboWithStrategy_correct`, `wbo`, `wbo_correct`, `wboConcrete_correct` |
| §4.1 Example 4 (`eq:wbo_unsat_core`, `eq:wbo_unsat_core_relax`, L598–628) | `example4Core`, `example4Matching`, `example4Matching_valid`, `example4RelaxedStep`, `example4_sharing_and_relax_spec` |
| §4.1 Maximum-cardinality matching reduction & poly-time solvability (L630–640) | `sharingGraph`, `sharingCslibGraph`, `sharingGraphIso`, `PairwiseSharing`, `minRelaxVars_eq_sub_maxMatching`, `computableInPolyTime_maximumMatching_recall`, `maxMatchingStrategy`, `wboMaxSharing`, `wboMaxSharing_correct` |

## Upstream Carriers Reused

- **`CslibFrontier.Logics.Propositional.CNF`** (`Literal`, `Clause`, `CNF`, `CNF.eval`,
  `CNF.countUnsat`, `CNF.vars`) and **`CslibFrontier.Logics.Propositional.CNF.ExactlyOne`**
  (`CNF.exactlyOne`, `CNF.atMostOne`, `CNF.atLeastOne`).
- **`CslibFrontier.Logics.Propositional.PseudoBoolean`** (`PBConstr`, `PBConstr.Holds`,
  `PBConstr.lhs`, `PBConstr.termVal`, `Clause.toPB`), **`Reification`** (`PBConstr.vars`,
  `PBConstr.impl`, `PBConstr.holds_impl`), and **`Redundance`** (`VeriPB.Objective`,
  `VeriPB.Objective.eval`).
- **`Mathlib.Combinatorics.SimpleGraph.Matching`** (`SimpleGraph.Subgraph.IsMatching`) and
  **`CslibFrontier.Computability.Complexity.Problems.Graph.Matching.{Correctness,PolyTime}`**
  (`Cslib.Complexity.Graph`, `maximumMatching`, `maximumMatching_cardinality`,
  `computableInPolyTime_maximumMatching`).
