# Decidability of the Interval Temporal Logic `ABBar` over the Natural Numbers

A complete Lean 4 formalization of *Decidability of the interval temporal logic ABBar over the natural numbers* by A. Montanari, G. Puppis, P. Sala, and G. Sciavicco (`arXiv:0912.3429`, STACS 2010, pp. 597–608). Every definition, lemma, proposition, and theorem of the compiled paper is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Decidability of the interval temporal logic ABBar over the natural numbers*
- **Author(s)**: A. Montanari, G. Puppis, P. Sala, G. Sciavicco
- **Copyright**: Copyright © 2009 A. Montanari, G. Puppis, P. Sala, G. Sciavicco (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0912.3429 (`arXiv:0912.3429`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

All ten definitions, lemmas, propositions, and theorems in `main.tex` are formalized inside `namespace Papers.arxiv_0912_3429`:

| Paper Item (`main.tex`) | Lean Declaration | Summary |
| :--- | :--- | :--- |
| Definition `def:compassstructure` (L638) | `CompassStructure` | Consistent and fulfilling `φ`-compass structure `𝒢 = (ℙ_N, ℒ)` of length `N ≤ ω` |
| Proposition `prop:compassstructure` (L658) | `CompassStructure.compassStructure_iff_satisfiable` | `φ` is satisfied by an interval structure iff featured by a `φ`-compass structure (plus finite/infinite specializations) |
| Lemma `lemma:entanglement` (L690) | `Atom.entanglement` | `F ⟶_A H` and `G ⟶_B H` imply `F ⟶_A G` |
| Lemma `lemma:contraction_finite` (L699) | `CompassStructure.contraction_finite` | If `0 < y₀ < y₁ < N` and `𝒮hading_𝒢(y₀) ⊆ 𝒮hading_𝒢(y₁)`, then `φ` is featured by a strictly shorter compass structure `N' < N` |
| Theorem `th:contraction_finite` (L845) | `small_model_finite`, `small_model_finite_size` | `φ` is finitely satisfiable iff featured by a compass structure of length `N ≤ 2 ^ (2 ^ (7 * |φ|))` |
| Definition `def:periodiccompassstructure` (L872) | `PeriodicWitness` | Periodic infinite compass structure with threshold `y₀`, period `per`, and binding `g : {0, …, y₀ + per - 1} → {0, …, y₀ - 1}` |
| Theorem `th:contraction_infinite` (L901) | `small_model_infinite`, `small_model_infinite_size` | `φ` is infinitely satisfiable iff featured by a periodic compass structure with `y₀ < 2 ^ (2 ^ (7 * |φ|))` and `per < 2 * |φ| * (2 ^ (2 ^ (7 * |φ|))) ^ 2` |
| Lemma `lemma:hardness` (L943) | `hardness_reduction`, `abbSat_expspaceHard` | Polynomial-time many-one reduction from `ExpCorridorTiling` to `ABBSat`, plus `EXPSPACE`-hardness of `ABBSat` |
| Lemma `lemma:completeness` (L963) | `completeness_nspace`, `abbSat_mem_expspace` | Nondeterministic `NSPACE(2 ^ (9 * n))` decision procedure for `ABBSat` and `ABBSat ∈ EXPSPACE` via Savitch's theorem |
| Theorem `th:complexity` (L972) | `abbSat_expspaceComplete` | `ABBSat` over prefixes of `ℕ` is `EXPSPACE`-complete (`PolyTimeComplete @EXPSPACE encFormula ABBSat`) |

## Module Overview

- `Papers/arxiv_0912_3429.lean`: root export module importing all fourteen submodules.
- `Papers/arxiv_0912_3429/Syntax.lean`: `ABB` formula syntax, interval structures over finite and infinite prefixes of `ℕ`, single-negation normalization, and metric interval formulas.
- `Papers/arxiv_0912_3429/Compass.lean`: closures `𝒞l(φ)` and `𝒞l⁺(φ)`, `φ`-atoms, `DepA`/`DepB`, `Atom.entanglement`, `CompassStructure`, and `CompassStructure.compassStructure_iff_satisfiable`.
- `Papers/arxiv_0912_3429/FiniteModel.lean`: row-shading contraction `CompassStructure.contraction_finite` and finite small-model bounds `small_model_finite` / `small_model_finite_size`.
- `Papers/arxiv_0912_3429/ShadingRun.lean`: functional row-by-row shading transitions `ShadingStep`, `LiveShadingRun`, `FiniteShadingRun`, `InfiniteShadingLasso`, and splicing.
- `Papers/arxiv_0912_3429/InfiniteModel.lean`: `PeriodicWitness`, periodic small-model bounds `small_model_infinite` / `small_model_infinite_size`, and exact lasso characterization of `SatisfiableInfinite`.
- `Papers/arxiv_0912_3429/Encoding.lean`: Polish binary formula encoding `encFormula`, `ABBSat`, and `TilingInstance` / `ExpCorridorTiling`.
- `Papers/arxiv_0912_3429/TilingGadget.lean`: polynomial-time exponential-corridor tiling gadget encoding deterministic multi-tape Turing machine runs (`TilingHardness.FixedPart`, `TilingHardness.buildInstance`).
- `Papers/arxiv_0912_3429/TilingHardness.lean`: first-principles proof of `expCorridorTiling_expspaceHard` directly from `Cslib.Complexity.EXPSPACE`.
- `Papers/arxiv_0912_3429/Hardness.lean`: `ABB` binary-counter and corridor-tiling gadgets, polynomial-time reduction `hardness_reduction` from `ExpCorridorTiling` to `ABBSat`, and `abbSat_expspaceHard`.
- `Papers/arxiv_0912_3429/ClosureTable.lean`: polynomial-time compilation of `ClosureTable` and bit-level atom encoding bijection (`encodeAtom` / `decodeAtom`).
- `Papers/arxiv_0912_3429/NspaceMachine.lean`: nondeterministic query machine `abbMachine`, linear-space transition certificates, `O(2 ^ (9 * n))` initialization, and reachable-state size bound.
- `Papers/arxiv_0912_3429/NspaceSoundness.lean`: bit-level predicate equivalences and step-preserved soundness invariant (`abbMachine_accepts_sound`).
- `Papers/arxiv_0912_3429/NspaceReplay.lean`: compositional macro-step replay lemmas for `abbMachine`.
- `Papers/arxiv_0912_3429/Membership.lean`: completeness (`abbMachine_accepts_complete`), `completeness_nspace`, `abbSat_mem_expspace`, `abbSat_expspaceComplete`, and non-degenerate intended-domain witnesses (`modalSampleFormula`, `infinityWitnessFormula`, `not_mem_abbSat_witness`, `sampleTilingInstance`).
