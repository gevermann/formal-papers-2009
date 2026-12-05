# On Weak Isometries of Preparata Codes

Lean 4 formalization of Ivan Yu. Mogilnykh, *"On weak isometries of Preparata codes"*
(`arXiv:0902.2316v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On weak isometries of Preparata codes*
- **Author(s)**: Ivan Yu. Mogilnykh
- **Copyright**: Copyright © 2009 Ivan Yu. Mogilnykh (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0902.2316 (`arXiv:0902.2316v1`); arXiv cs.IT (2009)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, theorems, and corollaries of
`arXiv:0902.2316v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero external megatheorems and zero unproved hypotheses:

1. **Section 1 — Binary codes, minimal distance graphs, weak isometries, and metrical rigidity**:
   - The binary Hamming space $E^n = (\mathrm{Fin}\ n \to \mathrm{ZMod}\ 2)$ (`BinaryWord n`),
     Hamming distance (`hammingDist`), Hamming weight (`hammingNorm`), and support
     (`TauCeti.wordSupport`).
   - Codes with parameters $(n, M, d)$ (`IsCodeWithParams`), reduced codes (`IsReducedCode`), and
     block designs carried by weight-$k$ subcollections of a code (`ContainsTDesign`).
   - Minimal distance graphs (`minDistGraph`) and $d$-adjacent codewords (`AreDAdjacent`).
   - Automorphisms of $E^n$ (`IsSpaceAutomorphism`, characterized both as distance-preserving
     bijections of $E^n$, as coordinate permutations composed with translations via
     `isSpaceAutomorphism_iff_exists_perm_add`, and via `TauCeti.hammingIsometry` via
     `isSpaceAutomorphism_iff_exists_hammingIsometry`), code equivalence (`AreEquivalentCodes`),
     code isometries (`IsCodeIsometry`, `AreIsometricCodes`), weak isometries (`IsWeakIsometry`,
     `AreWeaklyIsometricCodes`), and the equivalence between weak isometry and isomorphism of
     minimal distance graphs (`areWeaklyIsometricCodes_iff_nonempty_minDistGraph_iso`).
   - Metrical rigidity (`IsMetricallyRigid`), equivalence of isometric metrically rigid codes
     (`areEquivalentCodes_of_isMetricallyRigid`), and the Avgustinovich–Solov'eva metrical rigidity
     theorem (**Theorem 2**, `theorem2_isMetricallyRigid_of_containsTDesign`).
   - Maximal binary codes of length $n = 2^m$ ($m \ge 4$ even) with minimum distance $6$
     (`IsPreparataCode`, with cardinality $2^{n - 2m}$) and punctured Preparata codes of length
     $n = 2^m - 1$ ($m \ge 4$ even) obtained by puncturing a Preparata code at one coordinate
     (`IsPuncturedPreparataCode`, proved equivalent to maximal $(2^m - 1, 2^{n+1-2m}, 5)$ codes
     via `isPuncturedPreparataCode_iff_maximal`), constructed unconditionally for all even $m \ge 4$
     via the Baker–van Lint–Wilson finite-field construction over $\mathrm{GF}(2^{m-1})$
     (`exists_preparataCode_of_even`, `exists_puncturedPreparataCode_of_even`) and proved optimal
     via the Johnson sphere-packing bound (`card_le_puncturedPreparata_bound`,
     `card_le_preparata_bound`).

2. **Section 2 — Weak isometry of punctured Preparata codes**:
   - **Lemma 1** (`lemma1_puncturedPreparata_weightFive_isTDesign`,
     `lemma1_puncturedPreparata_containsTDesign`): the weight-$5$ codewords of any reduced
     punctured Preparata code $P^n$ form a $2$-$(n, 5, (n - 3) / 3)$-design.
   - **Corollary 1** (`corollary1_existsUnique_zero_coord`): for any reduced punctured Preparata
     code $P^n$ and any two distinct coordinates $r \ne s$, there exists a unique coordinate $t$
     such that all weight-$5$ codewords with ones in $r$ and $s$ have a zero in $t$.
   - **Lemma 2** (`lemma2_adjWeightShell_counts`): support-difference counts for codewords in the
     distance-$5$ weight shells $D_{i,i-1}(x)$, $D_{i,i-3}(x)$, and $D_{i,i-5}(x)$
     (`adjWeightShell`).
   - **Lemma 3** (`lemma3_disjoint_zero_and_one_coords`): disjointness of zero coordinates in
     $\mathrm{supp}(x) \setminus \{r, s\}$ and one-coordinates outside $\mathrm{supp}(x)$ for
     distinct codewords at distance $5$ from $x$ vanishing at $r, s \in \mathrm{supp}(x)$.
   - **Lemma 4** (`shellPairZero_card_bounds`, `lemma4_adjWeightShell_bounds`): zero-pair subshells
     (`shellPairZeroA`, `shellPairZeroB`, `shellPairZeroC`) and double-counting inequalities
     $(i - 3)\binom{i}{2} \le 3|D_{i,i-1}(x)| + 12|D_{i,i-3}(x)| + 30|D_{i,i-5}(x)| \le
     (i - 2)\binom{i}{2}$.
   - **Theorem 1** (`injective_of_isWeakIsometry_puncturedPreparata`,
     `bijective_of_isWeakIsometry_puncturedPreparata`,
     `even_hammingNorm_iff_of_isWeakIsometry_puncturedPreparata`,
     `hammingNorm_eq_of_isWeakIsometry_puncturedPreparata`,
     `isCodeIsometry_of_isWeakIsometry_puncturedPreparata`,
     `theorem1_minDistGraph_iso_iff_areIsometricCodes`): every weak isometry $J : P_1 \to P_2$
     between punctured Preparata codes is bijective and a code isometry, so their minimal distance
     graphs are isomorphic if and only if the codes are isometric.
   - **Corollary 2** (`corollary2_areEquivalentCodes_iff_minDistGraph_iso`): for $n \ge 2^{10} - 1$,
     two punctured Preparata codes of length $n$ are equivalent if and only if their minimal
     distance graphs are isomorphic.

3. **Section 3 — Weak isometry of Preparata codes**:
   - **Lemma 5** (`lemma5_preparata_weightSix_isTDesign`, `lemma5_preparata_containsTDesign`) and
     unique fourth zero coordinate (`existsUnique_zero_coord_preparata`): the weight-$6$ codewords
     of any reduced Preparata code $\overline{P^n}$ form a $3$-$(n, 6, (n - 4) / 3)$-design.
   - **Lemma 6** (`lemma6_adjWeightShell_counts`): support-difference counts for codewords in the
     distance-$6$ weight shells $D_{i,i-2}(x)$, $D_{i,i-4}(x)$, and $D_{i,i-6}(x)$.
   - **Lemma 7** (`lemma7_disjoint_zero_and_one_coords`): disjointness of zero coordinates in
     $\mathrm{supp}(x) \setminus \{r, s, k\}$ and one-coordinates outside $\mathrm{supp}(x)$ for
     distinct codewords at distance $6$ from $x$ vanishing at $r, s, k \in \mathrm{supp}(x)$.
   - **Lemma 8** (`lemma8_adjWeightShell_bounds`): double-counting inequalities
     $\binom{i}{3}(i - 4) \le 4|D_{i,i-2}(x)| + 20|D_{i,i-4}(x)| + 60|D_{i,i-6}(x)| \le
     \binom{i}{3}(i - 3)$.
   - **Theorem 3** (`injective_of_isWeakIsometry_preparata`,
     `bijective_of_isWeakIsometry_preparata`, `hammingNorm_eq_of_isWeakIsometry_preparata`,
     `isCodeIsometry_of_isWeakIsometry_preparata`,
     `theorem3_minDistGraph_iso_iff_areIsometricCodes`): every weak isometry $J : C_1 \to C_2$
     between Preparata codes is bijective and a code isometry, so their minimal distance graphs are
     isomorphic if and only if the codes are isometric.
   - **Corollary 3** (`corollary3_areEquivalentCodes_iff_minDistGraph_iso`): for $n \ge 2^{12}$,
     two Preparata codes of length $n$ are equivalent if and only if their minimal distance graphs
     are isomorphic.

## Formalization Notes

- **Corollary 2 (preceding prose, `main.tex` line 388)**: The connecting prose before Corollary 2
  refers back to Lemma 1's $2$-$(n, 5, (n - 3)/3)$-design with a harmless typographical
  back-reference $2$-$(n, 5, (n - 3)/4)$-design. The proof of Corollary 2 uses only Theorem 2
  with $k = 5$ and $n \ge 5^4$ (which holds for all $n \ge 2^{10} - 1$), and Lemma 1 is formalized
  with its exact parameter $(n - 3)/3$.
- **Implicit distinctness conventions (Corollary 1, Lemma 3, Lemma 7)**: Following standard
  combinatorial conventions for subsets of coordinates and pairs of codewords, the formal
  statements make explicit the pairwise distinctness of coordinates (`r ≠ s` in Corollary 1 and
  Lemma 3; `r ≠ s`, `r ≠ k`, `s ≠ k` in Lemma 7) and distinctness of codewords (`u ≠ v` in
  Lemmas 3 and 7).

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-0902.2316/Defs.lean` | Section 1 definitions (`BinaryWord`, codes, designs, `minDistGraph`, space automorphisms, equivalence, isometries, weak isometries, metrical rigidity) and Theorem 2 |
| `Papers/arxiv-0902.2316/JohnsonDesign.lean` | Johnson sphere-packing bounds and Semakov–Zinoviev–Zaitsev $2$-design and $3$-design theorems for minimum distance $5$ and $6$ |
| `Papers/arxiv-0902.2316/PreparataCode.lean` | Baker–van Lint–Wilson construction over $\mathrm{GF}(2^{m-1})$, `IsPreparataCode`, `IsPuncturedPreparataCode`, Lemma 1, and Lemma 5 |
| `Papers/arxiv-0902.2316/PuncturedShells.lean` | Section 2 (Part I): Corollary 1, `adjWeightShell`, `shellPairZeroA/B/C`, and Lemmas 2–4 |
| `Papers/arxiv-0902.2316/PuncturedPreparata.lean` | Section 2 (Part II): Constant-weight bounds, Theorem 1, Corollary 2, and non-vacuity witness at $n = 2^{10} - 1$ |
| `Papers/arxiv-0902.2316/ExtendedPreparata.lean` | Section 3: Lemmas 6–8, Theorem 3, Corollary 3, and non-vacuity witness at $n = 2^{12}$ |
| `Papers/arxiv-0902.2316.lean` | Top-level umbrella module re-exporting all modules of the formalization |
