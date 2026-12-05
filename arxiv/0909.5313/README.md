# Formalization of *The Remote Point Problem, Small Bias Spaces, and Expanding Generator Sets*

Lean 4 (`v4.36.0`) formalization of all 18 compiled theorems, lemmas, and corollaries of Vikraman Arvind and Srikanth Srinivasan, *"The Remote Point Problem, Small Bias Spaces, and Expanding Generator Sets"* (`arXiv:0909.5313`). Every result—including the external complexity-theoretic and algebraic prerequisites invoked by the paper (Schreier–Sims permutation group algorithms, McKenzie–Cook parallel membership for bounded-orbit Abelian permutation groups via Berkowitz's algorithm and Mulmuley's rank reduction, logspace-uniform `NC^2`/`FNC^2` circuit simulations of `NL`/`L`/`FL`, and the Alon–Mansour–Naor small-bias construction)—is proved unconditionally under the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom or megatheorem axioms.

## Source & Attribution

- **Title**: *The Remote Point Problem, Small Bias Spaces, and Expanding Generator Sets*
- **Author(s)**: Vikraman Arvind, Srikanth Srinivasan
- **Copyright**: Copyright © 2009 Vikraman Arvind, Srikanth Srinivasan (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0909.5313 (`arXiv:0909.5313`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Small-`k` threshold in the arbitrary-dimension RPP theorems (`Arvind.tex:839-843`, `Arvind.tex:918-922`, `arXiv:0909.5313`):** The statements of `thm_arb_k_abelian` and `thm_arb_k` in `Arvind.tex` quantify over every constant `c > 0` and every `k ≤ n / 2` without stating a lower threshold on `k`. For small `k` relative to `c`, the target Hamming radius `c * n * log₂ k / k` can reach or exceed `n`, making no `x ∈ G ^ n` strictly that far from any subgroup `H ≤ G ^ n`. The public theorem `Papers.arxiv_0909_5313.not_rpp_small_k_counterexample` (`Papers/arxiv_0909_5313/AbelianRPP.lean`) proves this concretely over `G = Multiplicative (ZMod 2)` with `c = 2`, `k = 2`, and any `n ≥ 4` (where `2 * k ≤ n` holds and the radius equals `n`, yet `hammingDist x 1 ≤ n` for every `x`). Correspondingly, the proofs in `Arvind.tex` partition the coordinates into blocks of size `≥ 2k` and apply the constant-dimension RPP algorithm with constant `4c` on each block, which requires `2k ≥ N₀(4c, G)`. Both `Papers.arxiv_0909_5313.thm_arb_k_abelian` and `Papers.arxiv_0909_5313.thm_arb_k` therefore include the sharp asymptotic threshold `∃ K₀ : ℕ, ∀ n k, K₀ ≤ k → 2 * k ≤ n → ...`.

## Coverage of Compiled Results

All public declarations live under `namespace Papers.arxiv_0909_5313` and are exported by `Papers/arxiv_0909_5313.lean`.

| Source item (`Arvind.tex`) | Lean declaration (`Papers.arxiv_0909_5313`) | Module |
| :--- | :--- | :--- |
| Theorem `schreier-sims` (`L329–341`) | `schreier_sims` | `SchreierSims.lean` |
| Theorem `thm_Luks_algo` (`L362–365`) | `thm_Luks_algo` | `McKenzieCook.lean` |
| Lemma `corollary_gp_membership` (`L380–384`) | `corollary_gp_membership` | `ZModPrimePowNC2.lean` |
| Lemma `corollary_affine_xn` (`L390–395`) | `corollary_affine_xn` | `AffineSlice.lean` |
| Lemma `lemma_exp_walk` (`L444–449`) | `lemma_exp_walk` | `ExpanderSubgroups.lean` |
| Lemma `lemma_exp_set_subgps` (`L466–473`) | `lemma_exp_set_subgps` | `ExpanderSubgroups.lean` |
| Lemma `lemma_cover_subgroups` (`L533–544`) | `lemma_cover_subgroups` | `CoverSubgroupsLogSpace.lean` |
| Lemma `lemma_exp_hitting_set` (`L599–607`) | `lemma_exp_hitting_set` | `ExpanderSubgroups.lean` |
| Theorem `thm_AMN_construction` (`L658–664`) | `thm_AMN_construction` | `StepanovSmallBias.lean` |
| Lemma `corollary_gp_spaces` (`L696–701`) | `corollary_gp_spaces` | `StepanovSmallBias.lean` |
| Lemma `lemma_e_bias_exp` (`L788–792`) | `lemma_e_bias_exp` | `AbelianCayley.lean` |
| Lemma `corollary_exp_groups` (`L797–803`) | `corollary_exp_groups` | `StepanovSmallBias.lean` |
| Theorem `thm_rpp_abelian` (`L808–811`) | `thm_rpp_abelian` | `AbelianRPP.lean` |
| Theorem `thm_arb_k_abelian` (`L839–843`) | `thm_arb_k_abelian` | `AbelianRPP.lean` |
| Theorem `thm_rpp_non_abelian` (`L873–876`) | `thm_rpp_non_abelian` | `GeneralRPP.lean` |
| Theorem `thm_arb_k` (`L918–922`) | `thm_arb_k` | `GeneralRPP.lean` |
| Corollary `corollary_exp_hitting_set` (`L940–946`) | `corollary_exp_hitting_set` | `ExpanderSubgroups.lean` |
| Theorem `thm_exp_limits` (`L955–960`) | `thm_exp_limits` | `ExpanderLimits.lean` |

Unconditional non-degenerate intended-domain witnesses confirming joint satisfiability of the main theorem hypotheses are proved in `GeneralRPP.lean`:
- `witness_abelian_rpp_intended` (`G = Multiplicative (ZMod 2)`, nontrivial subgroup of dimension `≤ n / 2`)
- `witness_nonabelian_rpp_intended` (`G = Equiv.Perm (Fin 3)`, non-Abelian group of order `6`, nontrivial subgroup of dimension `≤ n / 2`)

## Module Organization

- **Core definitions & Cayley expanders:** `Defs.lean`, `AbelianCayley.lean`, `ExpanderSubgroups.lean`, `ExpanderLimits.lean`.
- **Logspace-uniform circuit complexity (`NC^k`, `FNC^k`, `NL ⊆ NC^2`, `FL ⊆ FNC^2`):** `UniformNC.lean`, `LogSpaceToNC2.lean`, `FLToFNC2.lean`, `UniformCircuitCombinators.lean`, `UniformCircuitTruthTable.lean`, `UniformCircuitTree.lean`.
- **Covering subgroups & small-bias spaces (Alon–Mansour–Naor):** `GroupEncodings.lean`, `CoverSubgroupsLogSpace.lean`, `FiniteFieldCode.lean`, `FiniteFieldLogSpace.lean`, `AMNSmallBias.lean`, `StepanovSmallBias.lean`.
- **Parallel linear algebra & McKenzie–Cook (`NC^2`):** `Berkowitz.lean`, `MulmuleyRank.lean`, `ParallelLinearAlgebra.lean`, `ZModGadgetsNC.lean`, `ZModMatrixNC2.lean`, `BerkowitzNC2.lean`, `MatrixInvRankNC2.lean`, `CramerPivotCore.lean`, `CramerPivotExtractNC2.lean`, `CramerKernelNC2.lean`, `ZModPowLinearNC2.lean`, `AbelianPermAlgebra.lean`, `ZModPrimePowNC2.lean`, `McKenzieCookOrbit.lean`, `McKenzieCookRank.lean`, `McKenzieCookRestr.lean`, `McKenzieCook.lean`.
- **Abelian RPP in `FNC^2`:** `AbelianRPPHelpers.lean`, `AbelianRPPStages.lean`, `AbelianRPPBlock.lean`, `AbelianRPP.lean`.
- **Schreier–Sims, affine slice counting, & general RPP in `P`:** `SchreierSimsCore.lean`, `SchreierSims.lean`, `AffineSlice.lean`, `GeneralRPP.lean`.
