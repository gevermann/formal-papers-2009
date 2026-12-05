# Formalization of arXiv:0904.4094 — *On the Upper Bounds of MDS Codes*

**Source Paper**: Jiansheng Yang and Yunying Zhang, *On the Upper Bounds of MDS Codes*
(`main.tex`, `arXiv:0904.4094v1`).  
**Umbrella Target**: `Papers.arxiv_0904_4094` (`Papers/arxiv-0904.4094.lean`).  
**Axiom Footprint**: Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound` only);
zero `sorry`, `admit`, `axiom`, or `native_decide`.

## Source & Attribution

- **Title**: *On the Upper Bounds of MDS Codes*
- **Author(s)**: Jiansheng Yang and Yunying Zhang (Department of Mathematics, Shanghai University)
- **Source**: [https://arxiv.org/abs/0904.4094](https://arxiv.org/abs/0904.4094) (`arXiv:0904.4094v1`,
  2009-04-27)
- **Copyright**: Copyright © 2009 Jiansheng Yang and Yunying Zhang (retained by the original
  author(s) / copyright holder(s) under CC BY 3.0).
- **Source Paper License**: [Creative Commons Attribution 3.0 Unported (CC BY 3.0)](https://creativecommons.org/licenses/by/3.0/)
  ([legal code](https://creativecommons.org/licenses/by/3.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 3.0 subject to its
  disclaimer of warranties and limitation of liability (Sections 5–6 of
  [CC BY 3.0](https://creativecommons.org/licenses/by/3.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-0904.4094.lean` and
  `Papers/arxiv-0904.4094/**/*.lean`) and accompanying `README.md` files are an
  AI-generated formalization adapted from the source preprint: informal definitions, lemmas,
  theorems, and corollaries were translated into Lean 4 declarations with machine-checked proofs.
  Nothing in this formalization implies endorsement by, or affiliation with, the original authors
  or copyright holders.

## Scope & Highlights

This formalization covers every theorem and corollary proved in Section 2 of `arXiv:0904.4094v1`
together with Section 1's Theorem 1.3 (Wang's odd-$q$ bound), Theorem 1.4 (El-Khamy–McEliece
Partition Weight Enumerator for arbitrary nonlinear MDS codes containing `0`), and the MDS weight
distribution formula, built on the canonical nonlinear MDS coding-theory library in
`PaperLib.InformationTheory.Coding.NonlinearMDS`:

- **Section 1 (Preliminaries, PWE, and Theorem 1.3)**:
  - Nonlinear MDS codes (`InformationTheory.IsNonlinearMDSCode`), maximum MDS code length $M_q(k)$
    (`InformationTheory.maxMDSLength`), zero-word Hamming-isometry normalization
    (`InformationTheory.IsNonlinearMDSCode.exists_zero_mem_equiv`), classical length bound
    `M_q(k) ≤ q + k - 1` (`InformationTheory.maxMDSLength_le_add_sub_one`), exact support-count and
    MDS weight distribution on `Set.weightDistribution`
    (`InformationTheory.IsNonlinearMDSCode.int_weightDistribution_eq`), and the El-Khamy–McEliece
    Partition Weight Enumerator (`InformationTheory.IsNonlinearMDSCode.partitionWeightCount_mul_choose_eq`,
    `InformationTheory.IsNonlinearMDSCode.partitionWeightCount_minDist`).
  - **Theorem 1.3**: `Papers.arxiv_0904_4094.maxMDSLength_sub_one_le_add_one_of_odd` proves
    $M_q(q - 1) \le q + 1$ for every odd $q$.
  - *(Note: Theorems 1.1 and 1.2 in Section 1 are cited literature results of Bruen–Silverman and
    Alderson quoted for comparison and not proved in `main.tex` or used in Section 2.)*
- **Section 2 (New Upper Bounds for MDS Codes)**:
  - **Theorem 2.1**: `Papers.arxiv_0904_4094.maxMDSLength_sub_one_le_add_two_of_mod_six`
    ($q \equiv 4 \pmod 6 \implies M_q(q - 1) \le q + 2$).
  - **Theorem 2.2**: `Papers.arxiv_0904_4094.maxMDSLength_sub_two_le_add_of_even`
    ($q$ even, $l \ge 1$, $(l+2)! \nmid (q+l-1)\cdots(q+1)q(q-2) \implies M_q(q - 2) \le q + l$).
  - **Corollary 2.2.1**: `Papers.arxiv_0904_4094.maxMDSLength_sub_two_le_add_one_of_mod_six`
    ($q \equiv 4 \pmod 6 \implies M_q(q - 2) \le q + 1$).
  - **Corollary 2.2.2**: `Papers.arxiv_0904_4094.maxMDSLength_sub_two_le_add_three_of_mod_thirty`
    ($q \equiv 6 \text{ or } 26 \pmod{30} \implies M_q(q - 2) \le q + 3$).
  - **Corollary 2.2.3**: `Papers.arxiv_0904_4094.maxMDSLength_sub_two_le_add_five_of_mod_fortyTwo`
    ($q \equiv 8 \text{ or } 36 \pmod{42} \implies M_q(q - 2) \le q + 5$).
  - **Theorem 2.3**: `Papers.arxiv_0904_4094.maxMDSLength_le_add_sub_three_of_even`
    ($q$ even, $k \ge 4$, $(k-1)! \nmid (q+k-4)\cdots(q+1)q(q-2) \implies M_q(k) \le q + k - 3$).
  - **Corollary 2.3.1**: `Papers.arxiv_0904_4094.maxMDSLength_le_add_sub_three_of_thirtySix_mul`
    ($q = 36(5s + 1)$, $k \in \{6, 7\} \implies M_q(k) \le q + k - 3$).

## Module Architecture

| Module | Contents & Source Correspondence |
|:--- |:--- |
| `PaperLib.InformationTheory.Coding.NonlinearMDS` | Canonical nonlinear MDS codes (`InformationTheory.IsNonlinearMDSCode`), `InformationTheory.maxMDSLength`, zero-word normalization, puncturing, `M_q(k) ≤ q + k - 1`, `Set.weightDistribution` formula, and Partition Weight Enumerator (`Theorem 1.4`). |
| `Papers.arxiv_0904_4094.Defs` | Two-block coordinate partitions (`twoPartPartition`), coordinatewise pair normalization (`exists_mds_normalize_pair_one`), pigeonhole and double-counting averaging (`exists_pair_nonzero_card_mul_sq_ge`, `exists_subset_card_mul_choose_ge`), disjoint-support packing bounds, and `fallingProduct` factorial identities. |
| `Papers.arxiv_0904_4094.PartitionWeightBounds` | Theorem 1.3, Theorem 2.1, Theorem 2.2, Corollaries 2.2.1–2.2.3, Theorem 2.3, Corollary 2.3.1, and intended-domain non-vacuity witnesses (`witness_maxMDSLength_three_two`, `witness_thm21_and_cor221_four`, `witness_reedSolomon_gf4`, `witness_corollaries_six_eight_thirtySix`). |
