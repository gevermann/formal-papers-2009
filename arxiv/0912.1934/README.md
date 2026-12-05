# Sponsored Search, Market Equilibria, and the Hungarian Method (`arXiv:0912.1934`)

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Paul Dütting, Monika Henzinger, and Ingmar Weber, *Sponsored Search, Market Equilibria, and the
Hungarian Method* (`arXiv:0912.1934v1`, STACS 2010, pp. 287–298).

## Scope

All sound definitions, lemmas, examples, and independent theorems in `main.tex` (`arXiv:0912.1934v1`)
are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
additional axioms:

- **Section 2–3**: Sponsored search markets with per-bidder-item reserve and maximum prices,
  feasibility, stability, relaxed stability, weakly relaxed stability, bidder optimality,
  Examples 1 and 2 (`main.tex:138–165`), and unconditional existence of bidder-optimal matchings
  for all finite markets (`main.tex:164`, `Papers.arxiv_0912_1934.Market.exists_bidderOptimal`).
- **Section 4–6**: First-choice and feasible first-choice graphs, the Hall characterization of
  fixed-price stability (`main.tex:326`), **Lemma 1** (`lem:smallest=optimal`), **Lemma 2**
  (`lem:overdemand`), **Lemma 3** (`lem:induction`), transition semantics of the Modified Hungarian
  Method, and bidder optimality of every terminating execution trace.
- **Refuted General-Reserve Complexity Claim & Sharp Per-Item-Reserve Repair**: The strongly
  polynomial `O(n k³ log k)` runtime claim in **Theorem 1** (`thm:feasibleandstable`,
  `main.tex:239–241`) and **Theorem 2** (`the:main`, `main.tex:322–324`) is refuted for general
  per-bidder-item reserve prices `r_{i,j}` by an explicit fixed-size (`n = 4, k = 5`) market family
  whose every terminating trace takes `Ω(M)` outer and inner iterations for arbitrarily large
  valuation/reserve parameter `M` (`Papers.arxiv_0912_1934.modifiedHM_refutes_nk3logk_bound`).
  Under **per-item reserve prices** (`r_{i,j} = r_j`) and the corrected `δ_out` formula
  (`DeltaMode.sharp`), termination, bidder optimality, and the exact Section 5 step and
  `O(n k³ log k)` heap-work bounds are proved in full
  (`Papers.arxiv_0912_1934.Market.modifiedHM_perItemReserves_bidderOptimal_and_complexity`).
- **Section 7–8**: Non-truthfulness of every bidder-optimal mechanism even under zero reserves and
  distinct per-bidder maximum prices (`main.tex:400`), and the exact equivalence between separable
  generalized linear utilities `v_{i,j} - c_i c_j p_j` (`c_i, c_j > 0`) and standard linear
  utilities (`main.tex:557–559`).

## Source & Attribution

- **Title**: *Sponsored Search, Market Equilibria, and the Hungarian Method*
- **Author(s)**: Paul Dütting, Monika Henzinger, Ingmar Weber
- **Publication**: `arXiv:0912.1934v1` (December 2009); proceedings version published in *STACS 2010*, pp. 287–298 (Nancy, France).
- **Copyright**: Copyright © 2009 Paul Dütting, Monika Henzinger, Ingmar Weber (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0912.1934 (`arXiv:0912.1934v1`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Theorem 1** (`thm:feasibleandstable`, `main.tex:239–241`, `arXiv:0912.1934`) — claimed
  `O(n k³ log k)` runtime bound of the Modified Hungarian Method for general per-bidder-item
  reserve prices `r_{i,j}`: refuted by
  `Papers.arxiv_0912_1934.modifiedHM_unmatched_without_maxPrice` (direct counterexample to the
  `main.tex:246` unmatching claim), `Papers.arxiv_0912_1934.modifiedHM_refutes_step_bounds`
  (`2 * M - 1 ≤ o ∧ 2 * M - 1 ≤ s` for every terminating trace on `pingPongMarket M`), and
  `Papers.arxiv_0912_1934.modifiedHM_refutes_nk3logk_bound` (exceeds `C * 4 * 5³ * log 5` for
  arbitrary `C : ℝ`), with standing-hypothesis and non-vacuity witnesses
  `Papers.arxiv_0912_1934.pingPongMarket_standing_hypotheses` and
  `Papers.arxiv_0912_1934.pingPongMarket_terminating_trace`; sharply repaired under per-item
  reserve prices (`Market.HasPerItemReserves`) in
  `Papers.arxiv_0912_1934.Market.modifiedHM_perItemReserves_bidderOptimal_and_complexity`
  (witnessed by `Papers.arxiv_0912_1934.perItemWitnessMarket_nonvacuous`).
- **Theorem 2** (`the:main`, `main.tex:322–324`, `arXiv:0912.1934`) — claimed `O(n k³ log k)` step
  bound of the Modified Hungarian Method for general per-bidder-item reserve prices `r_{i,j}`:
  refuted by `Papers.arxiv_0912_1934.modifiedHM_refutes_step_bounds` and
  `Papers.arxiv_0912_1934.modifiedHM_refutes_nk3logk_bound` (while bidder optimality of any
  terminating trace holds unconditionally in
  `Papers.arxiv_0912_1934.Market.hmTrace_terminating_bidderOptimal`, and both termination and
  `O(n k³ log k)` complexity hold under per-item reserves in
  `Papers.arxiv_0912_1934.Market.modifiedHM_perItemReserves_bidderOptimal_and_complexity`).

Downstream results not formalized (depend on refuted Theorem 1 / Theorem 2): None (Lemma 1–3,
unconditional existence of bidder-optimal matchings, Section 3 Examples 1–2, Section 7
non-truthfulness, and the Section 8 generalized linear utility reduction are independent of the
general-reserve runtime bound and are formalized in full).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_0912_1934.Defs` | Core `Market` structure, utility functions, feasibility, stability, relaxed/weakly relaxed stability, bidder optimality, first-choice graphs, reserve/max-price regimes, truthfulness |
| `Papers.arxiv_0912_1934.Motivation` | Section 3 Examples 1 and 2 (`main.tex:138–165`) |
| `Papers.arxiv_0912_1934.Existence` | Lemma 1 (`lem:smallest=optimal`), unconditional existence of bidder-optimal matchings (`main.tex:164`), Hall characterization (`main.tex:326`), Lemma 2 (`lem:overdemand`) and literal-definition counterexamples |
| `Papers.arxiv_0912_1934.ModifiedHM` | Modified Hungarian Method transition semantics (`HMInnerStep`, `HMOuterStep`, `HMTrace`), Lemma 3 (`lem:induction`), conditional bidder optimality on termination |
| `Papers.arxiv_0912_1934.PseudocodeCounterexamples` | Counterexamples to two omissions in the literal `δ_out` pseudocode formula (`main.tex:211`) |
| `Papers.arxiv_0912_1934.Refutations` | Disproof of the `O(n k³ log k)` complexity bound in Theorems 1 and 2 for general per-bidder-item reserve prices (`pingPongMarket`) |
| `Papers.arxiv_0912_1934.PerItemReserves` | Sharp repaired Theorems 1 and 2 under per-item reserve prices (`r_{i,j} = r_j`) and `DeltaMode.sharp`, including `o ≤ n * k`, `s ≤ 3 * n * k²`, and Section 5 heap work `≤ 17 * n * k³ * log k` |
| `Papers.arxiv_0912_1934.Truthfulness` | Section 7 non-truthfulness impossibility result (`main.tex:389–415`) |
| `Papers.arxiv_0912_1934.GeneralizedUtilities` | Section 8 reduction of separable generalized linear utilities (`main.tex:546–575`) |

## Correspondence with `arXiv:0912.1934`

| Source Item (`main.tex`) | Status | Lean Declaration(s) |
| :--- | :--- | :--- |
| Section 2 definitions (`main.tex:116–125`) | Formalized | `Market`, `Market.IsFeasible`, `Market.IsStable`, `Market.IsBidderOptimal`, `IsTruthfulOn`, `IsTruthful` |
| Section 3 Example 1 (`main.tex:138, 164`) | Formalized | `example1Market`, `example1_relaxedStable_not_stable`, `example1_no_bidderOptimal_relaxedStable`, `example1_bidderOptimal_stable` |
| Section 3 Example 2 (`main.tex:141, 165`) | Formalized (see Note 4) | `example2Market`, `example2_no_bidderOptimal_weaklyRelaxedStable`, `example2_bidderOptimal_stable` |
| Section 3 universal existence (`main.tex:164`) | Formalized | `Market.exists_bidderOptimal` |
| Section 4 Modified HM (`main.tex:170–225`) | Formalized (see Note 2) | `DeltaMode`, `Market.HMInnerStep`, `Market.HMOuterStep`, `Market.HMTrace`, `deltaOutLiteral_neg_counterexample`, `deltaOutPair_stall_counterexample` |
| Theorem 1 (`thm:feasibleandstable`, `main.tex:239–241`) | Refuted for general `r_{i,j}`; repaired for per-item `r_j` (see Note 1) | `modifiedHM_unmatched_without_maxPrice`, `modifiedHM_refutes_step_bounds`, `modifiedHM_refutes_nk3logk_bound`, `Market.modifiedHM_perItemReserves_bidderOptimal_and_complexity` |
| Theorem 2 (`the:main`, `main.tex:322–324`) | Refuted for general `r_{i,j}`; repaired for per-item `r_j` (see Note 1) | `Market.hmTrace_terminating_bidderOptimal`, `modifiedHM_refutes_nk3logk_bound`, `Market.modifiedHM_perItemReserves_bidderOptimal_and_complexity` |
| Section 6 Hall characterization (`main.tex:326`) | Repaired with counterexamples (see Note 3) | `Market.strictlyOverdemandedLiteral_empty_counterexample`, `Market.strictlyOverdemandedLiteral_dummy_counterexample`, `Market.exists_stable_at_prices_iff_no_strictlyOverdemanded` |
| Lemma 1 (`lem:smallest=optimal`, `main.tex:331–333`) | Formalized | `Market.isBidderOptimal_of_min_prices` |
| Lemma 2 (`lem:overdemand`, `main.tex:340–342`) | Repaired with counterexample (see Note 3) | `Market.overdemand_literal_dummy_counterexample`, `Market.overdemand_price_lower_bound`, `Market.overdemand_price_lower_bound_pair` |
| Lemma 3 (`lem:induction`, `main.tex:376–378`) | Formalized | `Market.hmTrace_price_le_stable` |
| Section 7 non-truthfulness (`main.tex:389–415`) | Formalized (see Note 5) | `truthfulnessTrueMarket`, `truthfulnessFalseMarket`, `no_bidderOptimal_mechanism_truthful` |
| Section 8 Theorem (`main.tex:557–559`) | Formalized (see Note 6) | `GeneralizedMarket`, `GeneralizedMarket.toLinearMarket`, `GeneralizedMarket.feasible_iff`, `GeneralizedMarket.stable_iff`, `GeneralizedMarket.bidderOptimal_iff`, `GeneralizedMarket.exists_bidderOptimal` |

## Formalization Notes

1. **General per-bidder-item reserves vs. per-item reserves in Theorems 1 and 2 (`main.tex:239–248`, `main.tex:322–324`, `arXiv:0912.1934`)**:
   In the proof of Theorem 1 (`main.tex:246`), the paper states that a matched bidder `i` can only
   become unmatched if the price of her matched item `j` reaches `m_{i,j}`, concluding at most
   `n * k` outer-loop executions and `O(n k³ log k)` total runtime. When reserve prices `r_{i,j}`
   depend on the bidder `i`, however, an inner price update raises `p_j` for all `j ∈ F_p(T)`,
   which includes items in `F_p(T) \ F̃_p(T)` that are currently matched to some bidder `i' ∉ T`
   with a lower reserve `r_{i',j} ≤ p_j < r_{i,j}`. Raising `p_j` lowers bidder `i'`'s utility for
   `j` while leaving her alternatives unchanged, removing `(i', j)` from `F̃_p` and unmatching `i'`
   even when all maximum prices are `∞`.
   - `Papers.arxiv_0912_1934.modifiedHM_unmatched_without_maxPrice` directly refutes the
     `main.tex:246` claim on `pingPongMarket 3` (all `m_{i,j} = ∞`).
   - On the 4-bidder, 5-item family `pingPongMarket M` (`M ≥ 2`, satisfying all standing
     assumptions via `pingPongMarket_standing_hypotheses` and admitting terminating traces via
     `pingPongMarket_terminating_trace`), two bidders repeatedly unmatch each other while prices
     climb by `+1` per cycle up to `M`, forcing `o ≥ 2 * M - 1` and `s ≥ 2 * M - 1` for every
     terminating trace (`modifiedHM_refutes_step_bounds`, `modifiedHM_refutes_nk3logk_bound`),
     regardless of bidder selection order, augmentation path choice, or `δ_out` mode.
   - Because `Market.exists_bidderOptimal` is proved directly via the lattice minimum of stable
     price vectors, unconditional existence of bidder-optimal matchings holds for all finite
     markets without relying on the Modified HM.
   - Under **per-item reserve prices** (`Market.HasPerItemReserves`, `r_{i,j} = r_j`) and
     `DeltaMode.sharp`, every item in `F_p(T)` matched to a bidder `i'` satisfies `r_j ≤ p_j` and
     thus belongs to `F̃_p(T)`, forcing `i' ∈ T` (`Market.perItemReserves_no_external_unmatch`).
     Consequently, unmatching occurs only upon reaching `m_{i,j}`
     (`Market.perItemReserves_unmatch_implies_maxPrice`), and all Section 5 and Section 6 claims
     hold sharply (`Market.modifiedHM_perItemReserves_bidderOptimal_and_complexity`: termination,
     bidder optimality, `o ≤ n * k`, at most `3 * n * k` special inner phases, `s ≤ 3 * n * k²`,
     and Section 5 heap work `hmHeapWorkCost ≤ 17 * n * k³ * Real.log k` for `k ≥ 2`; non-vacuity
     witnessed by `perItemWitnessMarket_nonvacuous`).

2. **Literal pseudocode formula for `δ_out` (`main.tex:211`, `arXiv:0912.1934`)**:
   Line 7 of the Modified HM pseudocode (`main.tex:211`) writes
   `δ_out := min_{i ∈ T, j ∉ F_p(i)} (u_i + p_j - v_{i,j})`. Two refinements are needed for this
   formula to match the intended semantics:
   - *Missing maximum-price guard `p_j < m_{i,j}`*: If an item `j` already satisfies `p_j ≥ m_{i,j}`
     and `v_{i,j} - p_j > u_i`, the literal formula includes `u_i + p_j - v_{i,j} < 0`.
     `Papers.arxiv_0912_1934.deltaOutLiteral_neg_counterexample` constructs a reachable strictly
     overdemanded state from `(∅, 0)` on `negDeltaMarket` where `deltaLiteral p T < 0`.
   - *Indexing `j ∉ F_p(i)` vs. `j ∉ F_p(T)`*: When `j ∈ F_p(T) \ F_p(i)` for some `i ∈ T`, both
     `p_j` and the prices of `F_p(i)` increase simultaneously by `δ`, so `j` cannot catch up to
     `F_p(i)` during the step. `Papers.arxiv_0912_1934.deltaOutPair_stall_counterexample` shows
     that on the zero-reserve, infinite-max-price family `stallMarket M` (`n = 3, k = 3`),
     `HMInnerSteps DeltaMode.pair` performs `2 * M + 1` consecutive non-special price updates while
     leaving `(μ, T, S, F_p(T))` completely unchanged, violating the progress claim at
     `main.tex:248`.
   - In `ModifiedHM.lean`, `DeltaMode.sharp` uses `j ∉ F_p(T)` with `p_j < m_{i,j}`, and
     `DeltaMode.pair` uses `j ∉ F_p(i)` with `p_j < m_{i,j}`. Both Lemma 3
     (`Market.hmTrace_price_le_stable`) and the general-reserve refutations hold under both modes,
     while the repaired per-item-reserve complexity theorem uses `DeltaMode.sharp`.

3. **Strict overdemand definition (`main.tex:326`) and Lemma 2 (`lem:overdemand`, `main.tex:340–342`, `arXiv:0912.1934`)**:
   The literal definition (`Market.IsStrictlyOverdemandedLiteral`) requires only
   `F̃_p(T) ⊆ S` and `∀ R ⊆ S, R ≠ ∅ → |F̃_p(R) ∩ T| > |R|`, without requiring `T ≠ ∅` or
   `j₀ ∉ S`. Under that literal definition:
   - `(T, S) = (∅, ∅)` is vacuously strictly overdemanded on every market
     (`Market.strictlyOverdemandedLiteral_empty_counterexample`).
   - Even with `T ≠ ∅`, taking `S = {j₀}` allows `|F̃_p({j₀}) ∩ T| = 2 > 1` while a stable
     matching exists because the dummy item `j₀` may be assigned to multiple bidders
     (`Market.strictlyOverdemandedLiteral_dummy_counterexample`). The same configuration refutes
     the literal statement of Lemma 2: `p' j₀ = 0 < p j₀ + δ` for `j₀ ∈ F_p(T)`
     (`Market.overdemand_literal_dummy_counterexample`).
   - Requiring `T.Nonempty` and `M.dummy ∉ S` (`Market.IsStrictlyOverdemanded`, which holds for
     every maximal alternating tree encountered in line 5 of the Modified HM via
     `Market.altTree_isStrictlyOverdemanded`) yields both the exact Hall equivalence
     (`Market.exists_stable_at_prices_iff_no_strictlyOverdemanded`) and Lemma 2
     (`Market.overdemand_price_lower_bound`, `Market.overdemand_price_lower_bound_pair`).

4. **Section 3 Example 2 maximum-price convention (`main.tex:141`, `arXiv:0912.1934`)**:
   Section 2 (`main.tex:122`) requires strict inequality `p_j < m_{i,j}` for feasible matches, under
   which neither `μ = {(1, 1)}` nor `μ = {(2, 1)}` is feasible at `p₁ = 5 = m_{1,1} = m_{2,1}`.
   Example 2 illustrates Aggarwal et al.'s relaxed convention allowing `p_j ≤ m_{i,j}`
   (`Market.IsWeaklyFeasible` and `Market.IsWeaklyRelaxedStable`), under which no bidder-optimal
   solution exists (`example2_no_bidderOptimal_weaklyRelaxedStable`), whereas under the paper's
   strict stability `μ = ∅` (all bidders matched to `j₀`) at `p₁ = 5` is bidder optimal
   (`example2_bidderOptimal_stable`).

5. **Section 7 prose phrasing (`main.tex:400`, `arXiv:0912.1934`)**:
   Condition (ii) in `main.tex:400` writes *"maximum prices depend only on the item, i.e., for all
   $i$ there exists a constant $m_i$ such that $m_{i,j} = m_i$ for all $j$"*. The mathematical
   equation defines per-bidder maximum prices (`Market.HasDistinctPerBidderMaxPrices`), matching
   the counterexample in Figure 3 / `main.tex:400–415` (`truthfulnessTrueMarket`,
   `truthfulnessFalseMarket`, `no_bidderOptimal_mechanism_truthful`).

6. **Section 8 positivity conditions (`main.tex:557–565`, `arXiv:0912.1934`)**:
   The statement of the Section 8 theorem (`main.tex:557–559`) omits the positivity hypotheses
   `c_i > 0` and `c_j > 0`, which are explicitly invoked in the proof (`main.tex:565`) to preserve
   inequalities under scaling and division. `GeneralizedMarket` carries `cBidder_pos` and
   `cItem_pos` as structure fields, witnessed on non-unit multipliers by
   `generalizedWitnessMarket_nonvacuous`.
