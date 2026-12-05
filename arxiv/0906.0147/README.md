# Hahn Decomposition Theorem of Signed Lattice Measure

Lean 4 formalization of **Jun Tanaka**, *"Hahn Decomposition Theorem of Signed Lattice Measure"*, `arXiv:0906.0147v1` (`https://arxiv.org/abs/0906.0147`, `math.CA`, 2009), verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

**Paper**: Jun Tanaka, *Hahn Decomposition Theorem of Signed Lattice Measure*, `arXiv:0906.0147v1` (`https://arxiv.org/abs/0906.0147`, `math.CA`, 2009).

All counterexamples, repairs, and theorems cited below are proved in `namespace Papers.arxiv_0906_0147` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Typographical Variable Repetition in the Distributive Law `(L4)` (`main.tex:87-91`, `arXiv:0906.0147v1`)

- **Compiled source statement**: `main.tex:90` prints `(L4)` as
  $$x \vee (y \wedge z) = (x \vee y) \wedge (y \vee z) \quad \text{and} \quad x \wedge (y \vee z) = (x \wedge y) \vee (y \wedge z),$$
  writing $y$ instead of $x$ in the second parenthesized factor of both equations.
- **Analysis and Lean verification**: Setting $z = y$ in the printed identities gives $x \vee y = y$ and $x \wedge y = y$, so $x = y$ for all $x, y \in L$. Thus the verbatim printed equations hold if and only if $L$ is a subsingleton (`Papers.arxiv_0906_0147.isPrintedL4_iff_subsingleton`) and fail on every nontrivial lattice (`Papers.arxiv_0906_0147.not_isPrintedL4_of_nontrivial`).
- **Resolution**: `Papers.arxiv_0906_0147.IsDistributiveLaw` formalizes `(L4)` using standard lattice distributivity $x \vee (y \wedge z) = (x \vee y) \wedge (x \vee z)$ and $x \wedge (y \vee z) = (x \wedge y) \vee (x \wedge z)$ (`DistribLattice`, matching Birkhoff [1] and the finite-join distributivity step in `main.tex:217`).

---

### 2. Redundancy of Non-Contradiction `(L6)` Under `(L5)`, `(L7)`, and `(L8)` (`main.tex:48, 133`, `arXiv:0906.0147v1`)

- **Compiled source statement**: `main.tex:133` specifies the standing lattice hypothesis *"Throughout this paper, we will consider Lattices as complete Lattices which obey (L1)-(L8) except for (L6) the law of non-contradiction"*, motivated in `main.tex:48` by considering lattices that *"do not necessarily satisfy the law of non-contradiction"*.
- **Analysis and Lean verification**:
  1. In any bounded lattice, an antitone involution $c : L \to L$ (`(L7)` and `(L8)`) satisfies $c(\top) = \bot$ (`Papers.arxiv_0906_0147.map_top_eq_bot_of_antitone_involutive`) and the De Morgan identities (`Papers.arxiv_0906_0147.deMorgan_inf_of_antitone_involutive`, `Papers.arxiv_0906_0147.deMorgan_sup_of_antitone_involutive`). Combining this with excluded middle `(L5)` ($x \sqcup c(x) = \top$) gives $c(x \sqcap c(x)) = c(x) \sqcup c(c(x)) = c(x) \sqcup x = \top$, whence $x \sqcap c(x) = c(\top) = \bot$. Consequently, `(L6)` holds automatically in every bounded lattice obeying `(L5)`, `(L7)`, and `(L8)` (`Papers.arxiv_0906_0147.inf_compl_eq_bot_of_excludedMiddle_antitone_involutive`), and every standing lattice in `main.tex:133` is a complete Boolean algebra (`Papers.arxiv_0906_0147.completeBooleanAlgebraOfStandingAxioms`).
  2. Conversely, if involutivity `(L8)` is omitted so that `(L6)` can genuinely fail while retaining `(L1)`–`(L5)` and `(L7)` on a complete Heyting algebra (specifically `Set (Fin 2)` with the Sierpiński lattice $\sigma$-algebra $\{\emptyset, \{0\}, \mathrm{univ}\}$, where $\{0\} \cap c(\{0\}) = \{0\} \neq \emptyset$), both Lemma 2 and the Hahn Decomposition Theorem (Section 4) fail even for finite real-valued signed lattice measures (`Papers.arxiv_0906_0147.not_lemma2_and_not_hahn_decomposition_without_involutive`), whereas Lemma 1 continues to hold on any complete Heyting algebra when $+\infty$ is omitted (`Papers.arxiv_0906_0147.isPositiveLattice_iSup_of_frame`).
- **Resolution**: Every standing theorem in Sections 3–5 is formalized with the exact standing binders `(L4)`, `(L5)`, `(L7)`, and `(L8)` (omitting `(L6)` as a hypothesis in accordance with `main.tex:133`), under which Lemma 1, Lemma 2, the Hahn Decomposition Theorem, and the Section 5 set-lattice conclusion hold unconditionally.

---

### 3. Difference of Lattice Measures vs. Conditional Monotonicity in Definition 4 (`main.tex:178, 182-199`, `arXiv:0906.0147v1`)

- **Compiled source statement**: `main.tex:178` remarks that for two lattice measures $m_1, m_2$ (Definition 3) on $\sigma(\mathcal{L})$ with one finite, $m(E) = m_1(E) - m_2(E)$ is called a signed lattice measure. Definition 4 (`main.tex:182-199`) then defines a signed lattice measure using conditional monotonicity `(2)` (`main.tex:187-190`: $h \le g \Rightarrow \nu(h) \le \nu(g)$ whenever $\nu(h), \nu(g) \ge 0$, and $h \le g \Rightarrow \nu(g) \le \nu(h)$ whenever $\nu(h), \nu(g) \le 0$), which `main.tex:54` notes excludes classical signed measures; `main.tex:195` also writes $m$ for $\nu$ in clause `(4)`.
- **Analysis and Lean verification**:
  1. On $\mathcal{P}(\mathrm{Fin}\ 2)$, the finite lattice measures $m_1(E) = 2 \cdot \mathbf{1}_{0 \in E}$ and $m_2(E) = \mathbf{1}_{1 \in E}$ satisfy `IsLatticeMeasure`, yet $\nu = m_1 - m_2$ has $\nu(\{0\}) = 2 \ge 0$ and $\nu(\mathrm{univ}) = 1 \ge 0$ with $\{0\} \subseteq \mathrm{univ}$ and $\nu(\{0\}) > \nu(\mathrm{univ})$, violating clause `(2)` of Definition 4 (`Papers.arxiv_0906_0147.exists_isLatticeMeasure_sub_not_isSignedLatticeMeasure`).
  2. Furthermore, under `(L5)`, `(L7)`, and `(L8)`, any finite real-valued function satisfying `IsSignedLatticeMeasure` has constant sign across the entire lattice $\sigma$-algebra (`Papers.arxiv_0906_0147.isSignedLatticeMeasure_const_sign_of_ne_bot_ne_top`), whereas extended-real `IsSignedLatticeMeasure`s taking $-\infty$ or $+\infty$ can take both finite strictly positive values and infinite strictly negative values (`Papers.arxiv_0906_0147.exists_nontrivial_signedLatticeMeasure_fin2`).
- **Resolution**: Both `Papers.arxiv_0906_0147.IsSignedLatticeMeasure` (exact Definition 4 with clause `(2)`) and `Papers.arxiv_0906_0147.IsModularSignedLatticeMeasure` (clauses `(1)`, `(3)`, and `(4)` without clause `(2)`, which includes every difference $m_1 - m_2$ via `Papers.arxiv_0906_0147.IsLatticeMeasure.sub_isModularSignedLatticeMeasure`) are formalized, and Lemma 1, Lemma 2, the Hahn Decomposition Theorem, and the Section 5 conclusion are proved for both.

---

### 4. Proof Notation Notes in Lemma 2 (`main.tex:229-234`) and Section 4 (`main.tex:252`, `arXiv:0906.0147v1`)

- In the proof of Lemma 2 (`main.tex:229-234`), `main.tex:229` writes $E_k \le E \wedge \bigwedge_{j=1}^{k-1} E_j$ (omitting the complement superscript present earlier on the same line in $E \wedge \bigwedge_{j=1}^{k-1} E_j^C$), and `main.tex:232` sets $A = (\bigvee E_k)^C$ whereas `main.tex:234` evaluates $\nu(E \wedge A)$ so that the positive element bounded by $E$ is $E \wedge (\bigvee E_k)^C \le E$. This exhaustion construction is formalized in `Papers.arxiv_0906_0147.exists_positiveLattice_le_of_modular_pos_lt_top`.
- In Section 4 (`main.tex:252`), the display writes $\lambda = \lim \nu(A_i) = \nu(A) = 0$ with an extraneous trailing `$= 0$`, whereas `main.tex:254` immediately substitutes $\nu(A) = \lambda$. `Papers.arxiv_0906_0147.hahn_decomposition_of_modular_ne_top` proves $\nu(A) = \lambda$ directly.

## Source & Attribution

- **Title**: *Hahn Decomposition Theorem of Signed Lattice Measure*
- **Author(s)**: Jun Tanaka
- **Copyright**: Copyright © 2009 Jun Tanaka (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0906.0147 (`arXiv:0906.0147`); arXiv math.CA (2009)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope and Formalization Summary

This directory formalizes the definitions, remarks, lemmas, main Hahn decomposition theorem, and set-lattice specialization of `arXiv:0906.0147v1` in `namespace Papers.arxiv_0906_0147` under standard Lean axioms, together with counterexamples and repairs for three statement discrepancies documented in `## Formalization Notes`:

1. **Distributive law `(L4)` (`main.tex:87-91`)**: The printed equations repeat $y$ in place of $x$ in the second factor, which holds only on subsingleton lattices (`Papers.arxiv_0906_0147.isPrintedL4_iff_subsingleton`, `Papers.arxiv_0906_0147.not_isPrintedL4_of_nontrivial`). `Papers.arxiv_0906_0147.IsDistributiveLaw` uses standard lattice distributivity (`DistribLattice`).
2. **Standing lattice axioms (`main.tex:48, 133`)**: Although `main.tex:133` omits the law of non-contradiction `(L6)` ($x \wedge x^C = 0$) while retaining `(L1)`–`(L5)`, `(L7)`, and `(L8)`, excluded middle `(L5)`, antitonicity `(L7)`, and involutivity `(L8)` automatically entail `(L6)` in every bounded lattice (`Papers.arxiv_0906_0147.inf_compl_eq_bot_of_excludedMiddle_antitone_involutive`), upgrading any standing complete lattice to a complete Boolean algebra (`Papers.arxiv_0906_0147.completeBooleanAlgebraOfStandingAxioms`). If `(L8)` is dropped so `(L6)` genuinely fails on a complete Heyting algebra, Lemma 2 and the Hahn Decomposition Theorem fail even for finite real-valued signed lattice measures (`Papers.arxiv_0906_0147.not_lemma2_and_not_hahn_decomposition_without_involutive`), while Lemma 1 continues to hold on frames for $+\infty$-omitting signed lattice measures (`Papers.arxiv_0906_0147.isPositiveLattice_iSup_of_frame`).
3. **Signed lattice measures (`main.tex:178` vs. Definition 4, `main.tex:182-199`)**: Differences $m_1 - m_2$ of lattice measures (`main.tex:178`) need not satisfy the conditional monotonicity clause `(2)` of Definition 4 (`Papers.arxiv_0906_0147.exists_isLatticeMeasure_sub_not_isSignedLatticeMeasure`), and finite-valued `IsSignedLatticeMeasure`s under `(L5)`, `(L7)`, and `(L8)` have constant sign (`Papers.arxiv_0906_0147.isSignedLatticeMeasure_const_sign_of_ne_bot_ne_top`), whereas extended-real `IsSignedLatticeMeasure`s admit nontrivial mixed-sign examples (`Papers.arxiv_0906_0147.exists_nontrivial_signedLatticeMeasure_fin2`). All main results (Lemma 1, Lemma 2, the Lattice Hahn Decomposition Theorem, and the Section 5 set-lattice decomposition) are proved both for `IsSignedLatticeMeasure` (exact Definition 4) and for `IsModularSignedLatticeMeasure` (covering $m_1 - m_2$).

## Module Map

- `Papers/arxiv_0906_0147.lean`: Top-level umbrella module re-exporting all declarations.
- `Papers/arxiv_0906_0147/Defs.lean`: Lattice homomorphisms and isomorphisms, `(L4)` distributivity, `(L5)`–`(L8)` complementation and Boolean algebra upgrade, complete Heyting algebras (`Order.Frame`), `LatticeSigmaAlgebra` and `generateSigmaAlgebra`, `IsLatticeMeasure`, `IsSignedLatticeMeasure`, `IsModularSignedLatticeMeasure`, Remark 1, and `IsPositiveLattice` / `IsNegativeLattice`.
- `Papers/arxiv_0906_0147/HahnDecomposition.lean`: Lemma 1, Lemma 2, Lattice Hahn Decomposition (Section 4), Section 5 set-lattice conclusion, non-vacuity witnesses on `Set (Fin 2)`, and the Sierpiński subset $\sigma$-algebra counterexample without `(L8)`.
- `## Formalization Notes`: Detailed statement discrepancies and formalization notes.

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_0906_0147` |
|:--- |:--- |
| Section 2, lattice homomorphism & isomorphism (`main.tex:76-83`) | `orderIsoOfBijectiveLatticeHom`, `orderIsoOfBijectiveLatticeHom_apply` |
| Section 2, distributive law `(L4)` (`main.tex:85-92`) | `IsDistributiveLaw`, `IsDistributiveLaw.toDistribLattice`, `IsPrintedL4`, `isPrintedL4_iff_subsingleton`, `not_isPrintedL4_of_nontrivial` |
| Section 2, lattice complement `(L5)`–`(L8)` & power set (`main.tex:96-111, 127`) | `compl_unique_of_isDistributiveLaw`, `IsLatticeComplement`, `BooleanAlgebra.isLatticeComplement`, `powerSet_isLatticeComplement` |
| Section 2, Definition 1: complete Heyting algebra (`main.tex:112-122`) | `IsCompleteHeytingAlgebra`, `IsCompleteHeytingAlgebra.toFrame`, `isCompleteHeytingAlgebra_iff_exists_frame`, `isCompleteHeytingAlgebra_of_standingAxioms` |
| Section 3, standing lattice hypothesis (`main.tex:133`) | `inf_compl_eq_bot_of_excludedMiddle_antitone_involutive`, `completeBooleanAlgebraOfStandingAxioms` |
| Section 3, Definition 2: lattice $\sigma$-algebra & $\sigma(\mathcal{L})$ (`main.tex:138-149`) | `LatticeSigmaAlgebra`, `LatticeSigmaAlgebra.ofBotComplISup`, `generateSigmaAlgebra` |
| Section 3, Definition 3: lattice measure (`main.tex:151-164`) | `IsLatticeMeasure` |
| Section 3, difference $m_1 - m_2$ (`main.tex:178`) & Definition 4: signed lattice measure (`main.tex:182-199`) | `IsSignedLatticeMeasure`, `IsModularSignedLatticeMeasure`, `IsLatticeMeasure.sub_isModularSignedLatticeMeasure`, `exists_isLatticeMeasure_sub_not_isSignedLatticeMeasure`, `isSignedLatticeMeasure_const_sign_of_ne_bot_ne_top` |
| Section 3, Remark 1 (`main.tex:201-204`) | `isSignedLatticeMeasure_and_nonneg_iff_isLatticeMeasure`, `IsLatticeMeasure.toIsSignedLatticeMeasure` |
| Section 3, Definition 5: positive and negative lattice (`main.tex:206-210`) | `IsPositiveLattice`, `IsNegativeLattice` |
| Section 3, Lemma 1 (`main.tex:213-221`) | `isPositiveLattice_of_le`, `isPositiveLattice_sup_of_frame`, `isPositiveLattice_iSup_of_frame`, `isPositiveLattice_sublattice_and_iSup_of_modular`, `isPositiveLattice_sublattice_and_iSup` |
| Section 3, Lemma 2 (`main.tex:224-241`) | `isPositiveLattice_of_nonneg_of_lt_top`, `exists_positiveLattice_le_of_modular_pos_lt_top`, `exists_positiveLattice_le_of_pos_lt_top` |
| Section 4, Main Result: Lattice Hahn Decomposition (`main.tex:244-257`) | `hahn_decomposition_of_modular_ne_top`, `hahn_decomposition_of_modular`, `hahn_decomposition` |
| Section 5, Conclusion (`main.tex:260-262`) | `set_hahn_decomposition_of_modular`, `set_hahn_decomposition` |
| Non-vacuity & `(L8)` sharpness witnesses | `exists_nontrivial_signedLatticeMeasure_fin2`, `not_lemma2_and_not_hahn_decomposition_without_involutive` |
