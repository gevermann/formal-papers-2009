# Formalization of `arXiv:0906.0123v1`: *A de Bruijn - Erdős theorem and metric spaces*

Standalone Lean 4 formalization of Ehsan Chiniforooshan and Vašek Chvátal's *A de Bruijn - Erdős
theorem and metric spaces* (`arXiv:0906.0123v1`). The paper gives lower bounds on the number of
distinct *lines* in a finite metric space, in the direction of Chen and Chvátal's conjecture that
a metric space on `n` points has at least `n` lines or a universal line.

The line `uv` of a metric space is the set of points `p` with `[puv]`, `p = u`, `[upv]`, `p = v` or
`[uvp]`, where `[abc]` means that `a, b, c` are distinct and `d(a, b) + d(b, c) = d(a, c)`
(Equation (1), `def.first`). Lines are defined more generally for a `3`-uniform hypergraph `H`,
given here by its edge predicate `E : X → X → X → Prop`, as `uv = {u, v} ∪ {w : {u, v, w} ∈ H}`.
The metric line is the hypergraph line of the betweenness hypergraph `metricE d`.

## Source & Attribution

- **Title**: *A de Bruijn - Erdős theorem and metric spaces*
- **Author(s)**: Ehsan Chiniforooshan, Vašek Chvátal
- **Copyright**: Copyright © 2009 Ehsan Chiniforooshan, Vašek Chvátal (retained under CC BY 3.0).
- **Source**: <https://arxiv.org/abs/0906.0123> (`arXiv:0906.0123v1`); published in *Discrete
  Mathematics & Theoretical Computer Science* Vol. 13 No. 1 (2011), 67–74
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0)
  (<https://creativecommons.org/licenses/by/3.0/>, legal code:
  <https://creativecommons.org/licenses/by/3.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of
  CC BY 3.0; see <https://creativecommons.org/licenses/by/3.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. They include a
  statement repair, which is documented below under Formalization Notes. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope

All main results of Sections 2–5 are formalized with the paper's explicit constants, including
Lemma 1 (`sparse`), Theorem 1 (`range`), Theorem 2 (`diam`), Corollary 1 (`graphs`, repaired for
`n ≥ 2`), Lemma 2 (`12triv`), and Theorem 3 (`4/3`, the asymptotic estimate
`(1 + o(1)) α n^{4/3} ≤ h(n) ≤ (1 + o(1)) β n^{4/3}` for the minimum number `h(n)` of lines over
all `1`-`2` metric spaces on `n` points, with `α = 2^{-7/3}` and `β = 3 · 2^{-5/3}`).

Conventions:

- Points form a `Fintype X`; `n` is `Fintype.card X`. A metric is a real function `d` with
  `d x y = 0 ↔ x = y`, symmetry and the triangle inequality (`IsMetric`). Every `MetricSpace`
  distance is such a metric (`isMetric_dist`).
- `numLines E` counts the distinct sets `line E u v` with `u ≠ v`.
- Theorem 1 is stated with any `δ > 0` below every nonzero distance and any `D` above every
  distance, with `ρ = D / δ`. Taking `δ` the least nonzero distance and `D` the largest distance
  gives the paper's statement.
- A graph metric is `fun a b ↦ (G.dist a b : ℝ)` for a connected `SimpleGraph` `G`, and the
  diameter is `G.diam`.
- For Theorem 3, `minOneTwoLines n` denotes `h(n)`, the smallest number of lines in a `1`-`2`
  metric space on `Fin n`.

## Main Results

| Source Result | Lean Declaration |
| :--- | :--- |
| Lines of a hypergraph; number of lines | `Papers.arxiv_0906_0123.line`, `Papers.arxiv_0906_0123.numLines` |
| Metric betweenness `[abc]` | `Papers.arxiv_0906_0123.Btw` |
| Lines of a metric space (Equation (1), `def.first`) | `Papers.arxiv_0906_0123.mline`, `Papers.arxiv_0906_0123.mem_mline` |
| Chen–Chvátal bound `#lines ≥ lg n` (Section 2) | `Papers.arxiv_0906_0123.card_le_two_pow_numLines` |
| Lemma 1 (`sparse`) | `Papers.arxiv_0906_0123.lemma_1` |
| Theorem 1 (`range`) | `Papers.arxiv_0906_0123.theorem_1` |
| Theorem 2 (`diam`) | `Papers.arxiv_0906_0123.theorem_2` |
| Theorem 2, metric core (geodesic of length `t`) | `Papers.arxiv_0906_0123.lines_ge_of_geodesic` |
| Corollary 1 (`graphs`), repaired for `n ≥ 2` | `Papers.arxiv_0906_0123.corollary_1` |
| Corollary 1, counterexample for `n = 1` | `Papers.arxiv_0906_0123.corollary_1_fails_n_one` |
| `1`-`2` metric spaces, twins (Section 5) | `Papers.arxiv_0906_0123.IsOneTwo`, `Papers.arxiv_0906_0123.IsTwin` |
| Lemma 2 (`12triv`) (i)–(vi) | `Papers.arxiv_0906_0123.lemma_2_i`, …, `Papers.arxiv_0906_0123.lemma_2_vi` |
| Minimum lines `h(n)` in a `1`-`2` metric space | `Papers.arxiv_0906_0123.minOneTwoLines` |
| Theorem 3 (`4/3`) | `Papers.arxiv_0906_0123.theorem_3` |

Non-vacuity witnesses for the theorems with custom predicates are in
`Papers/arxiv_0906_0123/NonVacuity.lean`.

## Formalization Notes

1. **Corollary 1 (`graphs`) needs `n ≥ 2`.** For `n = 1` the one-vertex graph is connected and
   defines no lines at all. So no line consists of all vertices, yet the number of lines is
   `0 < 2^{-8/7} · 1^{2/7}` (`corollary_1_fails_n_one`). The proof uses Theorem 1, which assumes
   `n ≥ 2`. We prove the corollary under `n ≥ 2` (`corollary_1`), which is the only repair needed.
2. **Typo in the proof of Theorem 2 (`diam`).** The inequality `d(u, v_{k+1}) > k - j` should read
   `d(u, v_k) > k - j`. The two distances are equal because `k ∈ S`, so the argument is not
   affected.
3. **Typo in the proof of Theorem 3 (`4/3`).** Case 1 cites part (iv) of Lemma 2 twice; the second
   citation (for distance-`2` pairs) should be to part (vi). Our proof in `OneTwoBound.lean` uses
   `lemma_2_iv` for distance-`1` pairs and `lemma_2_vi` for distance-`2` pairs.
4. **Lemma 1 (`sparse`) without symmetry.** The hypergraph is given by an arbitrary edge predicate
   `E`, and the `K^3_4` condition is stated for the ordered triples used in the proof. For a
   symmetric `E` (a genuine `3`-uniform hypergraph) this is exactly the paper's hypothesis.
5. **Theorem 2 (`diam`) via an abstract geodesic.** The counting argument is proved for any
   `ℕ`-valued metric that contains a geodesic `v₀, …, v_t` and has no universal line
   (`lines_ge_of_geodesic`). A connected graph of diameter `t` contains such a geodesic
   (`exists_geodesic`).
