# A Simple Havel–Hakimi Type Algorithm to Realize Graphical Degree Sequences of Directed Graphs

Lean 4 formalization of `arXiv:0905.4913v2` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms or imported
megatheorems, and zero unproven conjecture hypotheses.

## Formalization Notes

The notes below record three minor statement discrepancies encountered while formalizing
Péter L. Erdős, István Miklós, and Zoltán Toroczkai, *A simple Havel--Hakimi type algorithm to
realize graphical degree sequences of directed graphs*, `arXiv:0905.4913v2`
(`EMT-directedHH09v2.tex`), together with their Lean 4 counterexamples and amended statements.

---

### 1. Out-degree upper bound $d_n^+ \le n - 1$ in Theorem 2

- **Source location**: `EMT-directedHH09v2.tex` (`arXiv:0905.4913v2`), Section 3, Theorem 2
  (lines 118–132, equations (1)–(2)).
- **Note**: Theorem 2 states that for a bi-degree sequence $(d^+, d^-)$ on $n$
  vertices in normal order with $d_j^+ + d_j^- > 0$ ($j \in [1, n]$) and $d_n^+ > 0$, $(d^+, d^-)$
  is bi-graphical if and only if the reduced sequence $(\Delta^+, \Delta^-)$ defined for
  $k \in \{1, \dots, n\}$ by $\Delta_k^+ = d_k^+$ ($k \ne n$), $\Delta_n^+ = 0$, and
  $\Delta_k^- = d_k^- - 1$ ($k \le d_n^+$), $\Delta_k^- = d_k^-$ ($k > d_n^+$) — with $(0, 0)$
  pairs removed — is bi-graphical. When $d_n^+ = n$, equation (2) subtracts $1$ from
  every $d_k^-$ including $k = n$ itself (corresponding to a self-loop at $v_n$), so the reduced
  sequence can be bi-graphical over $\mathbb{Z}$ with nonnegative entries even though no loopless
  digraph on $n$ vertices can have out-degree $d_n^+ = n$.
- **Lean counterexample**: `Papers.arxiv_0905_4913.newHH_unbounded_counterexample_fin4`
  (`Papers/arxiv_0905_4913/BiGraphical.lean`) on $n = 4$ (`Fin 4`) with $d^+ = (0, 1, 2, 4)$ and
  $d^- = (3, 2, 1, 1)$: every vertex satisfies $d_j^+ + d_j^- > 0$, $\sum_j d_j^+ = \sum_j d_j^- = 7$,
  $(d^+, d^-)$ is in normal order with $d_4^+ = 4 > 0$, and $(\Delta^+, \Delta^-) = ((0, 1, 2, 0),
  (2, 1, 0, 0))$ after removing vertex $4$ is realized by the transitive $3$-tournament, yet
  $(d^+, d^-)$ is not bi-graphical.
- **Amended Lean theorems**: `Papers.arxiv_0905_4913.isBiGraphical_iff_newHH` (assuming
  `dOut (Fin.last n) ≤ n`) and `Papers.arxiv_0905_4913.isBiGraphical_iff_le_and_newHH`
  (unconditional equivalence conjoining `dOut (Fin.last n) ≤ n`).

---

### 2. Out-degree vs. in-degree superscript in the $F$-restricted cardinality condition

- **Source location**: `EMT-directedHH09v2.tex` (`arXiv:0905.4913v2`), Section 5
  (line 281; a similar superscript slip $d_n^-$ for $d_n^+$ appears in
  the prose summary on line 136).
- **Note**: Line 281 states that for a bi-degree sequence $(d^+, d^-)$ on $n$
  vertices with a forbidden out-neighbor set $F \subseteq V \setminus \{v_n\}$ for vertex $v_n$,
  $|F| + 1 + d_n^- \le n$ must hold for the existence of an $F$-restricted realization. Because
  $F$ restricts the out-neighbors of $v_n$ rather than its in-neighbors, the in-degree $d_n^-$ of
  $v_n$ can exceed $n - |F| - 1$ in valid $F$-restricted realizations; the necessary bound governs
  the out-degree $d_n^+$, namely $|F| + 1 + d_n^+ \le n$.
- **Lean counterexample**: `Papers.arxiv_0905_4913.fRestricted_inDegree_bound_counterexample_fin3`
  (`Papers/arxiv_0905_4913/Constrained.lean`) on $n = 3$ (`Fin 3`) with $F = \{1\}$,
  $d^+ = (1, 1, 1)$, and $d^- = (1, 0, 2)$: every vertex has positive total degree, $(d^+, d^-)$ is
  in $F$-normal order, and the loopless digraph with arcs $0 \to 2$, $1 \to 2$, $2 \to 0$ is an
  $F$-restricted realization, while $|F| + 1 + d_2^- = 1 + 1 + 2 = 4 > 3$.
- **Amended Lean theorem**:
  `Papers.arxiv_0905_4913.IsFRestrictedBiGraphical.card_add_one_add_dOut_last_le`.

---

### 3. Prerequisite bound $|F| + 1 + d_n^+ \le n$ in the $F$-restricted greedy equivalence

- **Source location**: `EMT-directedHH09v2.tex` (`arXiv:0905.4913v2`), Section 5
  (lines 300–303, immediately following Theorem 9).
- **Note**: Theorem 9 (lines 293–297) holds verbatim without
  extra hypotheses (`isBiGraphicalZ_reduced_firstVertices_of_isFRestrictedPON`), since existence of
  any $F$-restricted PON $A$ already implies $|F| + 1 + d_n^+ \le n$. Lines 300–303 then note that
  to check whether an $F$-restricted $(d^+, d^-)$ in $F$-normal order admits a realization, one
  needs only check whether the $F[d_n^+]$-reduced sequence $(d^+|_{F[d_n^+]}, d^-|_{F[d_n^+]})$ is
  bi-graphical. For the converse direction to hold, the prerequisite bound $|F| + 1 + d_n^+ \le n$
  must also be checked; otherwise the prefix $F[d_n^+]$ of the first $d_n^+$ vertices in $F$-normal
  order spills into $F$, allowing $(d^+|_{F[d_n^+]}, d^-|_{F[d_n^+]})$ to be bi-graphical even when
  no $F$-restricted realization exists.
- **Lean counterexample**:
  `Papers.arxiv_0905_4913.fRestricted_firstVertices_spillover_counterexample_fin4`
  (`Papers/arxiv_0905_4913/Constrained.lean`) on $n = 4$ (`Fin 4`) with $F = \{1, 2\}$,
  $d^+ = (1, 1, 1, 2)$, and $d^- = (2, 1, 0, 2)$: $F$ is nonempty, every vertex has positive total
  degree, $(d^+, d^-)$ is bi-graphical with $0 < d_3^+ = 2 \le 3$ and is in $F$-normal order, and
  the $F[2]$-reduced sequence is bi-graphical, yet no $F$-restricted realization exists.
- **Amended Lean theorems**:
  `Papers.arxiv_0905_4913.isFRestrictedBiGraphical_iff_firstVertices_of_le` (under
  `#F + 1 + dOut (Fin.last n) ≤ n + 1`),
  `Papers.arxiv_0905_4913.isFRestrictedBiGraphical_iff_firstVertices`, and
  `Papers.arxiv_0905_4913.isFRestrictedBiGraphical_iff_firstVertices_nonzeroActiveVerts`.

## Source & Attribution

- **Title**: *A simple Havel-Hakimi type algorithm to realize graphical degree sequences of directed graphs*
- **Author(s)**: Péter L. Erdős, István Miklós, Zoltán Toroczkai
- **Copyright**: Copyright © 2009 Péter L. Erdős, István Miklós, Zoltán Toroczkai (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0905.4913 (`arXiv:0905.4913v2`, `EMT-directedHH09v2.tex`); Electronic J. Combinatorics 17 (1) (2010), R66
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, lemmas, observations, remarks, figure
examples, and theorems across Sections 2–5 of `arXiv:0905.4913v2` inside
`namespace Papers.arxiv_0905_4913`, exported via `Papers/arxiv_0905_4913.lean`:

1. **Spanning $f$-factors and undirected Havel–Hakimi (Sections 2 and 3)**:
   characterization of spanning $f$-factors `IsFFactor H G f` on `SimpleGraph V`, equivalence with
   diagonal $(f, f)$-factors and complete-graph graphicality `SimpleGraph.IsGraphical`, elementary
   degree-preserving undirected two-edge swaps `IsUndirectedTwoSwap`, and Theorem 1
   (`isGraphical_iff_undirectedHHReduced`) allowing the pivot degree $d_1 > 0$ to bear no ordering
   constraint relative to $d_2 \ge \dots \ge d_n > 0$.
2. **Bi-graphical realizations, normal order, PONs, and directed Havel–Hakimi (Section 3)**:
   loopless digraph realizations `IsRealization` and `IsBiGraphical` on `Digraph V`, $\mathbb{Z}$-valued
   degree reductions `IsBiGraphicalZ` guarding formal $d_k^- - 1$ steps against $\mathbb{N}$-subtraction
   truncation, removal of $(0, 0)$ vertices (`isBiGraphicalZ_removeZero_iff` and
   `isBiGraphicalZ_nonzeroActiveVerts_iff`), normal order (`IsNormalOrder`,
   `exists_perm_fixing_last_isNormalOrder`), possible out-neighborhoods (`IsPON`) and the leftward
   coordinatewise order `IsToLeftOf` (equation (3), `IsToLeftOf.sdiff_orderIso_lt`), Definition 3
   $A$-reduced sequences (equations (4)–(5), `reducedOut`, `reducedIn`), directed two-edge and
   three-edge swaps (`IsTwoEdgeSwap`, `IsThreeEdgeSwap`, `IsDirectedEdgeSwap`), Lemma 4 (equations
   (6)–(7)) and Observation 5 single-element PON exchange
   (`exists_realization_swap_of_pon_exchange`, `isBiGraphicalZ_reduced_of_pon_exchange`), Lemma 6
   leftward PON shift (`exists_swap_chain_of_isToLeftOf`, `isBiGraphicalZ_reduced_of_isToLeftOf`),
   and Theorem 2 directed Havel–Hakimi (equations (1)–(2), `isBiGraphical_iff_newHH`,
   `isBiGraphical_iff_le_and_newHH`).
3. **Realization Markov chain connectivity and $2e$ swap bound (Section 4)**:
   the reversible simple graph `realizationSwapGraph dOut dIn` on realizations of $(d^+, d^-)$,
   the quantitative $(\maltese)$ bound `exists_directedEdgeSwap_chain_le_two_mul_sum` constructing
   duplicate-free directed swap chains of length at most $2 \sum_v d^+(v) = 2 |E(D_1)|$, Theorem 7
   (`exists_directedEdgeSwap_chain`, `connected_realizationSwapGraph`), Ryser's undirected
   two-edge swap connectivity theorem (`exists_undirectedTwoSwap_chain`,
   `connected_undirectedRealizationSwapGraph`), and the `Fin 3` directed $3$-cycle witness proving
   that directed two-edge swaps alone do not suffice (`not_exists_isTwoEdgeSwap_directedCycle3`,
   `isThreeEdgeSwap_directedCycle3`).
4. **Greedy DHH realizations, Figure 1 witness, and $F$-restricted BDS (Sections 3 and 5)**:
   recursive greedy directed Havel–Hakimi soundness and completeness (`IsDHHObtainable`,
   `IsDHHObtainable.isRealization`, `isBiGraphical_iff_exists_isDHHObtainable`), the $8$-vertex
   realization `nonDHHDigraph` of $d^+ = (2, 2, 2, 2, 2, 2, 0, 0)$,
   $d^- = (1, 1, 1, 1, 1, 1, 3, 3)$ that cannot be produced by DHH
   (`not_isDHHObtainable_nonDHHDigraph`), $F$-restricted realizations, $F$-normal order, and
   Definition 8 (`IsFRestrictedRealization`, `IsFRestrictedBiGraphical`, `IsFNormalOrder`,
   `exists_perm_fixing_last_isFNormalOrder`), and Theorem 9
   (`isBiGraphicalZ_reduced_firstVertices_of_isFRestrictedPON`,
   `isFRestrictedBiGraphical_iff_firstVertices`, `isFRestrictedBiGraphical_iff_firstVertices_of_le`).

Three minor statement discrepancies in `arXiv:0905.4913v2` (the upper bound $d_n^+ \le n - 1$ in
Theorem 2, the superscript $d_n^+$ vs. $d_n^-$ in the Section 5 cardinality bound, and the role of
$|F| + 1 + d_n^+ \le n$ in the converse of the Section 5 greedy test) are documented with
counterexamples and sharp amended theorems in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper section (`EMT-directedHH09v2.tex`) | Lean module | Key results |
|:--- |:--- |:--- |
| Section 2 & Section 3 (Theorem 1) | `Papers/arxiv_0905_4913/UndirectedHH.lean` | `IsFFactor`, `exists_isFFactor_top_iff_isGraphical`, `IsUndirectedTwoSwap`, `isGraphical_iff_undirectedHHReduced` |
| Section 3: BDS, normal order, PONs, equation (3), Definition 3 (equations (4)–(5)) | `Papers/arxiv_0905_4913/BiDegreeDefs.lean` | `IsRealization`, `IsBiGraphical`, `IsNormalOrder`, `IsPON`, `IsToLeftOf`, `reducedOut`, `reducedIn` |
| Section 3: Theorem 2 (equations (1)–(2)), Lemma 4 (equations (6)–(7)), Observation 5, Lemma 6 | `Papers/arxiv_0905_4913/BiGraphical.lean` | `IsTwoEdgeSwap`, `IsThreeEdgeSwap`, `IsDirectedEdgeSwap`, `isBiGraphicalZ_reduced_of_pon_exchange`, `isBiGraphicalZ_reduced_of_isToLeftOf`, `isBiGraphical_iff_newHH` |
| Section 4: Theorem 7, $(\maltese)$, Ryser remark | `Papers/arxiv_0905_4913/SwapChain.lean` | `realizationSwapGraph`, `exists_directedEdgeSwap_chain_le_two_mul_sum`, `exists_directedEdgeSwap_chain`, `connected_realizationSwapGraph`, `exists_undirectedTwoSwap_chain` |
| Section 3 greedy DHH & Section 5: Figure 1, Definition 8, Theorem 9 | `Papers/arxiv_0905_4913/Constrained.lean` | `IsDHHObtainable`, `isBiGraphical_iff_exists_isDHHObtainable`, `nonDHHDigraph`, `not_isDHHObtainable_nonDHHDigraph`, `IsFRestrictedBiGraphical`, `isBiGraphicalZ_reduced_firstVertices_of_isFRestrictedPON`, `isFRestrictedBiGraphical_iff_firstVertices` |
| Paper umbrella | `Papers/arxiv_0905_4913.lean` | Re-exports all five modules above |
