# Formalization of `arXiv:0908.2707`

Lean 4 (`v4.36.0`) formalization of Edward A. Hirsch and Dmitry Itsykson, *"On optimal heuristic randomized semidecision procedures, with application to proof complexity"* (`arXiv:0908.2707`), proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external megatheorem axioms.

## Source & Attribution

- **Title**: *On optimal heuristic randomized semidecision procedures, with application to proof complexity*
- **Author(s)**: Edward A. Hirsch, Dmitry Itsykson
- **Copyright**: Copyright © 2009 Edward A. Hirsch, Dmitry Itsykson (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0908.2707 (`arXiv:0908.2707`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results

All declarations live in `namespace Papers.arxiv_0908_2707` and are exported through `Papers/arxiv-0908.2707.lean`, built on canonical `Mathlib`, `Cslib`, and `CslibFrontier` multi-tape Turing machine, probabilistic polynomial-time (`IsPPTOn`), and average-case ensemble (`Cslib.Complexity.Ensemble`, `PSamp`) carriers.

| Source Item (`hirsch.tex`) | Lean Declaration(s) | Module | Notes |
| :--- | :--- | :--- | :--- |
| Definition 2.1 (`hirsch.tex:355-359`) | `DistProvingProblem`, `IsRecursivelyEnumerable` | `Defs` | Uses `Cslib.Complexity.Ensemble` |
| Definition 2.2 (`hirsch.tex:379-397`) | `RandTM`, `DivergesOrAccepts`, `IsCorrectAutomatizer`, `IsAutomatizer` | `Defs` | Fair-coin `MultiTapePTM` |
| Remark 2.3 (`hirsch.tex:398-400`) | `enforce_divergeOrAccept_and_complete` | `Defs` | Interleaving with r.e. semidecider |
| Definition 2.4 (`hirsch.tex:404-414`) | `probTime`, `medianTime` | `Defs` | Probability-`p` and median time |
| Definitions 2.5–2.7 (`hirsch.tex:416-438`) | `Simulates`, `IsOptimalAutomatizer`, `IsPolyBoundedAutomatizer` | `Defs` | Exact polynomial simulation bounds |
| Proposition 2.8 (`hirsch.tex:441-450`) | `isPolyBounded_of_simulates`, `not_isPolyBounded_optimal_iff` | `Defs` | Parts 1 and 2 |
| Proposition 3.1 & Corollary 3.2 (`hirsch.tex:481-501`) | `chernoff_bounds_lower_lt`, `chernoff_bounds_upper_lt`, `chernoff_lower_lt`, `chernoff_upper_lt` | `Chernoff` | Generalizes Cor. 3.2 beyond `μ₁ ≤ 1` |
| Lemma 3.3 (`hirsch.tex:506-519`) | `lem_amplification` | `Amplification` | See Formalization Notes on Eq. `(1)` |
| Theorem 3.4 (`hirsch.tex:546-555`) | `thm_optimal_automatizer` | `OptimalAutomatizer` | Main theorem; universal round-robin + online certification |
| Lemma 3.5 (`hirsch.tex:601-613`) | `testProg`, `testRandTM`, `lem_test` | `Certification` | Strict Chernoff bounds for `Test` |
| Lemma 3.6 (`hirsch.tex:637-663`) | `certifyProg`, `certifyRandTM`, `lem_certify`, `isPPTOn_certifyProg` | `Certification` | Uses `d'` consistently with the algorithm and proof |
| Definitions 4.1–4.4 (`hirsch.tex:854-910`) | `IsHPSProof`, `shortestProofLen`, `IsHeuristicProofSystem`, `IsAutomatizableBy`, `IsAutomatizableHPS`, `HPSSimulates`, `IsPolyBoundedHPS` | `HeuristicProofSystems` | Heuristic proof systems and automatizability |
| Proposition 4.5 (`hirsch.tex:912-915`) | `hps_isPolyBounded_of_simulates` | `HeuristicProofSystems` | Simulation preserves polynomial boundedness |
| Proposition 4.6 (`hirsch.tex:942-949`) | `automatizer_of_automatizable_hps` | `AutomatizableHPS` | 1000-copy automatizer + 10000-trial verifier |
| Joint non-vacuity witness | `nonvacuity_distProvingProblem_optimal_and_hps` | `Nonvacuity` | Infinite `P.lang`, non-singleton `P.ens`, optimal `U`, and `(Pi, A)` |

## Formalization Notes

- **Lemma 3.3, Eq. (1) (`hirsch.tex:514-518`, `arXiv:0908.2707`)**: Equation `(1)` of Lemma 3.3 is stated literally as
  $$t_S^{(1 - e^{-m/64})}(x, d) \le \max_{d' \le q(d \cdot |x|)} p(t_W(x, d')),$$
  omitting the factor $|x| \cdot d$ inside $p(\cdots)$ that appears in Definition 2.5 (`hirsch.tex:422`) and is used in the proof of Theorem 3.4 (`hirsch.tex:824-840`). In `Papers/arxiv-0908.2707/AmplificationNote.lean`, we formalize this literal statement as `Papers.arxiv_0908_2707.LiteralStrongSim` and prove unconditionally under standard Lean axioms (`Papers.arxiv_0908_2707.literal_strongsim_implies_BPP_subset_P`) that `LiteralStrongSim` implies `BPP ⊆ P`: when $m(|x|, d)$ grows polynomially in $|x|$ and $d$ (for instance $m = 64 d$), dropping $|x| \cdot d$ forces $S$ to amplify error to $e^{-\Omega(d)}$ within time independent of $d$ whenever $t_W(x, d')$ is bounded independently of $d'$. Our formalization of Lemma 3.3 (`Papers.arxiv_0908_2707.lem_amplification` in `Amplification.lean`) establishes the intended bound with $p(t_W(x, d') \cdot |x| \cdot d)$, matching Definition 2.5 and sufficing directly for the proof of Theorem 3.4 (`Papers.arxiv_0908_2707.thm_optimal_automatizer`).

## Module Structure

- `Papers/arxiv-0908.2707.lean` — Root barrel exporting all 12 submodules.
- `Papers/arxiv-0908.2707/Chernoff.lean` — Strict multiplicative Chernoff bounds and parameter specializations.
- `Papers/arxiv-0908.2707/MachineTools.lean` — Polynomial-time `Nat.logStar`, linear-time tagged saved-coin replay (`replayTagOutput`, `replayHaltedAccept`), and unbounded semidecision-loop compilation (`exists_semidecision_machine`).
- `Papers/arxiv-0908.2707/Defs.lean` — Section 2 definitions, Remark 2.3, and Proposition 2.8.
- `Papers/arxiv-0908.2707/Certification.lean` — Stochastic dominance on Bernoulli products, `Test` (Lemma 3.5), `Certify` (Lemma 3.6), and PPT compilation.
- `Papers/arxiv-0908.2707/Amplification.lean` — Parallel-copy amplification (Lemma 3.3).
- `Papers/arxiv-0908.2707/AmplificationNote.lean` — Proof that `LiteralStrongSim` implies `BPP ⊆ P`.
- `Papers/arxiv-0908.2707/OptimalAutomatizerAux.lean` — Parameter schedule, exponential bounds, process acceptance, and conditional first-hit decompositions for Theorem 3.4.
- `Papers/arxiv-0908.2707/OptimalAutomatizerMachine.lean` — Universal round-robin automatizer construction with online certification (`exists_universal_automatizer`).
- `Papers/arxiv-0908.2707/OptimalAutomatizer.lean` — Soundness and optimality proof of Theorem 3.4 (`thm_optimal_automatizer`).
- `Papers/arxiv-0908.2707/HeuristicProofSystems.lean` — Section 4 definitions, Proposition 4.5, halting stability, and `10000`-trial threshold verifier.
- `Papers/arxiv-0908.2707/AutomatizableHPS.lean` — 1000-copy verified automatizer and Proposition 4.6 (`automatizer_of_automatizable_hps`).
- `Papers/arxiv-0908.2707/Nonvacuity.lean` — Unconditional joint non-vacuity witness on standard Lean axioms.
