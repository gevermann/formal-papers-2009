# Relaxed Spanners for Directed Disk Graphs (`arXiv:0912.2815`)

Lean 4 formalization of David Peleg and Liam Roditty, *Relaxed spanners for directed disk graphs*
(`arXiv:0912.2815`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Relaxed spanners for directed disk graphs*
- **Author(s)**: David Peleg, Liam Roditty
- **Copyright**: Copyright © 2009 David Peleg, Liam Roditty (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0912.2815 (`arXiv:0912.2815`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

All results live in `namespace Papers.arxiv_0912_2815` and are exported via
`Papers/arxiv_0912_2815.lean`, building on Mathlib's `Digraph`, `MetricSpace`, and
`EuclideanSpace` along with `Cslib.Metric.card_le_of_separated_closedBall` from
`CslibFrontier.Foundations.Analysis.Normed.CoveringNumber`.

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_0912_2815.*`) | Summary |
| :--- | :--- | :--- |
| Section 2 (`main.tex:286-364`) | `BadExampleSpace`, `badRadius`, `badDiskGraph_edgeCount`, `badDiskGraph_only_spanner`, `badDiskGraph_delete_edge_dist_top` | Repaired `2n`-point metric space (`n ≥ 2`, `0 < ε < 1`) whose disk graph is complete bipartite `Y → X` with `n^2` edges and admits no proper spanner. |
| Theorem 1 (`main.tex:365-368`) | `badExample_hasDoublingDimLE` | `(X ∪ Y, δ)` has constant doubling dimension (`≤ 4`, uniform in `n` and `ε`). |
| Lemma 1 — Stretch (`main.tex:555-560`) | `diskSpanner_edge_stretch`, `diskSpanner_isSpanner`, `diskSpanner_isSpanner_alpha_eq_beta` | Algorithm `disk-spanner` (`diskSpanner`) returns a `(1 + ε)`-spanner of `I(V, E, r)` whenever `4 β (1 + ε) ≤ ε` (including `α = β < ε / 6` for `0 < ε ≤ 1 / 4`). |
| Lemma 2 — Packing Lemma (`\label{L-pack}`, `main.tex:622-626`) | `packing_lemma_euclidean`, `card_le_of_separated_closedBall_doubling` | `r`-separated subsets of a radius-`R` Euclidean closed ball in `ℝ^d` have cardinality `≤ (2R/r + 1)^d`; general doubling-dimension-`d` spaces satisfy `≤ (4R/r + 1)^d`. |
| Lemma 3 (`\label{L-level-size}`, `main.tex:632-636`) | `diskSpanner_stage_inDegree_le`, `diskSpanner_edgeCount_le` | Each vertex receives `≤ (4(1+α)/β + 5)^d = O(ε^{-d})` edges on stage `i`, giving `O((n / ε^d) log M)` total edges for dyadic levels (`α = 1`). |
| Lemma 4 (`\label{L-smaller}`, `main.tex:699-701`) | `relaxedDiskSpanner_edgeCount_le` | Sharp bound `|Ê| ≤ 16 n (γ + 1) (4(1+α)/β + 9)^d = O(n γ / ε^d)` for the pruned spanner `Ĥ` (`O((n / ε^d) log(1 / ε))` for `α = 1`, `β = Θ(ε)`). |
| Claim (`main.tex:761-762`) | `sequence_step_lower_bound` | For `0 ≤ β < 1/2` and a geometrically growing sequence `q_1, ..., q_t` with `δ(q_t, q_1) > β δ(p, q)`, `δ(q_t, q_{t-1}) ≥ (β / 2) δ(p, q)`. |
| Lemma 5 (`\label{L-Stretch1}`, `main.tex:736-740`) | `relaxedDiskSpanner_edge_stretch` | Every edge `(p, q)` of `H` (in particular every pruned edge) admits a directed walk in `Ĥ` of length at most `(1 + ε₂) δ(p, q)`. |
| Theorem 2 (`main.tex:879-886`) | `exists_relaxed_spanner`, `exists_relaxed_spanner_linear_in_n` | Sharp repaired existence theorem: for every finite doubling-dimension-`d` metric space, radius assignment `r`, and `0 < ε ≤ 1`, there exists a relaxed `(1 + ε)`-spanner of size `≤ 176 · 609^d · (n / ε^d) log₂(2 / ε)` (linear in `n`, independent of `M`, for fixed `ε`). |
| Lower bound for uniform `O(n / ε^d)` | `relaxed_spanner_omega_log_inv_eps`, `not_exists_uniform_relaxed_spanner_without_log` | Matching `Ω((n / ε^d) log(1 / ε))` lower bound on a `2^d`-ary parity-block ultrametric of exact doubling dimension `d ≥ 1`. |

## Module Structure

- `Papers/arxiv_0912_2815/Defs.lean`: doubling dimension (`HasDoublingDimLE`), directed disk
  graphs (`diskGraph`, `relaxedRadius`), directed walks and `ℝ≥0∞`-valued shortest path distance
  (`DigraphWalk`, `digraphDist`), spanner definitions (`IsSpanner`, `IsRelaxedSpanner`), Lemma 2
  (`packing_lemma_euclidean`), and the general doubling packing lemma.
- `Papers/arxiv_0912_2815/LowerBound.lean`: Section 2 counterexample to Equation (1), repaired
  `BadExampleSpace`, non-sparsifiability (`badDiskGraph_only_spanner`), and Theorem 1
  (`badExample_hasDoublingDimLE`).
- `Papers/arxiv_0912_2815/GeneralSpanner.lean`: Section 3.1 level grid, greedy pivots, Algorithm
  `disk-spanner`, Lemma 1, and Lemma 3.
- `Papers/arxiv_0912_2815/RelaxedSpanner.lean`: Section 3.2 pruning stage, Lemma 4, Claim,
  Lemma 5, and Theorem 2.
- `Papers/arxiv_0912_2815/RelaxedLowerBound.lean`: `2^d`-ary parity-block ultrametric matching
  lower bound `Ω((n / ε^d) log(1 / ε))` and joint non-vacuity witness
  (`headline_nonvacuity_witness`).
- `Papers/arxiv_0912_2815.lean`: top-level umbrella module re-exporting all five submodules.

## Formalization Notes

Three statement discrepancies in the compiled source `main.tex`
(`arXiv:0912.2815`) were identified during formalization; each is accompanied by a compiling
counterexample theorem under standard Lean axioms and a sharp repaired formalization:

1. **Triangle inequality for Equation (1) in Section 2 (`\label{eq:dist}`, `main.tex:336-347`)**:
   Setting `δ(y_i, x_j) = 2^{i-1} n`, `δ(y_i, y_{i-1}) = 2^{i-1} n + ε`, and
   `δ(y_i, y_j) = ∑_{k=j}^{i-1} δ(y_{k+1}, y_k)` for `0 < j < i` violates the triangle inequality
   at `(y_3, x_1, y_1)` for every `n ≥ 3` and `ε > 0`, since
   `δ(y_3, y_1) = 6n + 2ε > 5n = δ(y_3, x_1) + δ(x_1, y_1)` (proved in
   `Papers.arxiv_0912_2815.literalBadDist_violates_triangle`). Replacing `δ(y_i, y_j)` for
   `i ≠ j` by `2^{max(i,j)-1} n + ε` (`BadExampleSpace`, with `n ≥ 2` so `r(x_a) = 1 < n = δ(x_a, y_1)`)
   preserves all radii, all `δ(y_i, x_j)`, all adjacent distances `δ(y_i, y_{i-1})`, and
   Equation (2), yields a valid metric space of constant doubling dimension
   `≤ 4` (`badExample_hasDoublingDimLE`), and produces the exact same non-sparsifiable complete
   bipartite disk graph of size `n^2` (`badDiskGraph_only_spanner`).

2. **Parameter regime and stage-local invariants in Section 3.1 (Lemma 1 & Figure 2, `main.tex:523-612`)**:
   Lemma 1 states `α = β < ε / 6` for arbitrary `ε > 0`, but the proof inequality
   `1 + 4εβ + 4β + α ≤ 1 + ε` (`main.tex:602`) requires an upper bound on `ε` (for example
   `ε ≤ 1 / 4`; `Papers.arxiv_0912_2815.stretch_ineq_counterexample` verifies that `ε = 1`,
   `α = β = 1 / 7 < ε / 6` violates `main.tex:602`). Using the ordering property
   `δ(x̂, ŷ) ≤ δ(x, y)` directly in place of `δ(x̂, ŷ) ≤ M_i` decouples `α` from the stretch
   condition, giving `(1 + ε)` stretch for any `α > 0` whenever `4 β (1 + ε) ≤ ε`
   (`diskSpanner_isSpanner`), and recovering the paper's `O((n / ε^d) log M)` size bound with
   dyadic levels `α = 1` (`diskSpanner_edgeCount_le`; with `α = β = Θ(ε)`, the number of levels
   `⌊log_{1+α} M⌋ + 1` introduces an extra `1 / ε` factor). In Figure 2, finalizing the stage-`i`
   pivot set `P_i` before filtering stage-`i` edges and restricting the `r(y) ≥ M_{i+1}` check to
   stage-`i` edges with `r(y') ≥ M_{i+1}` ensures stationary `NN(·, P_i)` and `r(ŷ) ≥ M_{i+1}` as
   used in `main.tex:582` and `main.tex:640-644`.

3. **Logarithmic `log(1 / ε)` factor in Lemma 4 (`\label{L-smaller}`, `main.tex:699-730`) and Theorem 2 (`main.tex:879-886`)**:
   The proof of Lemma 4 bounds each vertex's surviving incoming edges by `O(γ / ε^d)`
   (`main.tex:728-729`), where `γ = log_{1+α}(1 / β) + 1` depends on `ε` (for `α = 1` and
   `β = Θ(ε)`, `γ = Θ(log(1 / ε))`, yielding `|Ê| = O((n / ε^d) log(1 / ε))`; note also that
   edges from `H'` can exceed `r(q_i)` by a factor `1 + ε`, accounted for by choosing
   `(1 + α)^{γ - 1} ≥ (1 + ε) / β`). The sharp repaired Theorem 2
   (`Papers.arxiv_0912_2815.exists_relaxed_spanner`) establishes
   `|Ê| ≤ 176 · 609^d · (n / ε^d) log₂(2 / ε)` for all `0 < ε ≤ 1` (and hence `O_{d, ε}(n)`
   independent of `M` for fixed `ε`, `exists_relaxed_spanner_linear_in_n`). Moreover, the
   `log(1 / ε)` factor cannot be removed uniformly in `ε`: on the `2^d`-ary parity-block
   ultrametric of exact doubling dimension `d ≥ 1` (`UltrametricLowerBound`), every relaxed
   `(1 + ε)`-spanner requires `Ω((n / ε^d) log(1 / ε))` edges
   (`Papers.arxiv_0912_2815.relaxed_spanner_omega_log_inv_eps`), refuting any bound of the form
   `C(d) · n / ε^d` uniform in `ε ∈ (0, 1/2]`
   (`Papers.arxiv_0912_2815.not_exists_uniform_relaxed_spanner_without_log`).
