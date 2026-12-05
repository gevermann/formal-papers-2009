# Formalization of *Two Fixed-Point Theorems For Special Mappings* (`arXiv:0903.1504`)

## Formalization Notes

The notes below record the mathematical discrepancies identified during formalization of A. Beiranvand,
S. Moradi, M. Omid, and H. Pazandeh, *Two Fixed-Point Theorems For Special Mappings*
(`arXiv:0903.1504`, preprint dated `2009-03-09`, source file `main.tex`).
Routine tacit standing assumptions (such as nonemptiness of ambient metric spaces in fixed-point
theorems) are made explicit silently in the Lean signatures and are not listed below.

---

### 1. Compactness and Sequential Convergence (Proposition 2.5, lines 193–198)

- **Compiled source statement** (`main.tex`, lines 193–198):
  > If $(X, d)$ be a compact metric space, then every function $T : X \to X$ is subsequentially
  > convergent and every continuous function $T : X \to X$ is sequentially convergent.
- **Note**: The first assertion (subsequential convergence of every self-map) holds on every
  compact metric space. However, the second assertion does not hold as stated without assuming that
  $T$ is injective (one-to-one): a continuous non-injective map can send a non-convergent sequence
  to a convergent (even constant) sequence.
- **Lean counterexample**: In `Papers/arxiv_0903_1504/ErrataWitnesses.lean`, on the nontrivial
  compact metric space $X = [0, 1] \subseteq \mathbb{R}$ (`Set.Icc (0 : ℝ) 1`), the constant map
  `Papers.arxiv_0903_1504.constZeroIcc` ($x \mapsto 0$) is continuous (`continuous_constZeroIcc`)
  yet fails to be sequentially convergent (`not_isSequentiallyConvergent_constZeroIcc`), as
  witnessed by the alternating sequence $0, 1, 0, 1, \dots$
  (`constZeroIcc_compact_nontrivial_counterexample`).
- **Formalization**: Assuming additionally that $T$ is injective yields the true statement
  `Papers.arxiv_0903_1504.isSequentiallyConvergent_of_compact_metric_of_injective` in
  `Papers/arxiv_0903_1504/MainTheorems.lean` (and `isSequentiallyConvergent_of_compact_continuous_injective`
  in `ErrataWitnesses.lean`), which suffices for the proof of Theorem 2.9 where $T$ is assumed
  continuous and one-to-one.

---

### 2. Claimed Separating Example Between $T$-Contractive and $T$-Contraction Mappings (Lines 274–277)

- **Compiled source statement** (`main.tex`, lines 274–277):
  > Obviously, every $T$-contraction function is $T$-contractive but the converse is not true.
  > For example if $X = [1, +\infty)$, $d(x, y) = |x - y|$, $Sx = \sqrt{x}$ and $Tx = x$ then $S$
  > is $T$-contractive but $S$ is not $T$-contraction.
- **Note**: While the general claim that $T$-contractive mappings strictly generalize
  $T$-contractions is true, the specific map $S(x) = \sqrt{x}$ with $T(x) = x$ on $X = [1, \infty)$
  **is** a $T$-contraction. Indeed, for all $x, y \ge 1$ we have $\sqrt{x} + \sqrt{y} \ge 2$, and
  therefore
  \[
  |T(Sx) - T(Sy)| = |\sqrt{x} - \sqrt{y}| = \frac{|x - y|}{\sqrt{x} + \sqrt{y}}
    \le \frac{1}{2}|x - y| = \frac{1}{2}|Tx - Ty|.
  \]
- **Lean counterexample**: In `Papers/arxiv_0903_1504/ErrataWitnesses.lean`,
  `Papers.arxiv_0903_1504.sqrtIciOne` ($x \mapsto \sqrt{x}$ on `Set.Ici (1 : ℝ)`) is proved to
  satisfy the strict-parameter $\mathrm{id}$-contraction condition with $k = 1/2 \in (0, 1)$
  (`isTContractionWith_half_id_sqrtIciOne`, `exists_strict_tContraction_id_sqrtIciOne`).
- **Formalization**: On the same space $X = [1, \infty)$ with $T = \mathrm{id}$, the self-map
  `Papers.arxiv_0903_1504.addInvIciOne` ($x \mapsto x + 1/x$) gives a genuine separating witness:
  it is $\mathrm{id}$-contractive (`isTContractive_id_addInvIciOne`) since
  $1 - (xy)^{-1} \in (0, 1)$ for distinct $x, y \ge 1$, yet fails to be an $\mathrm{id}$-contraction
  for any $k \in [0, 1)$ (`not_isTContraction_id_addInvIciOne`).

---

### 3. Iterates of $S(x) = 2\sqrt{x}$ on $[1, \infty)$ (Example 3.3, lines 383–384)

- **Compiled source statement** (`main.tex`, lines 379–391):
  > Let $X = [1, +\infty)$ with metric induced by $\mathbb{R}$: $d(x, y) = |x - y|$ ... We define
  > $T, S : X \to X$ by $Tx = \ln x + 1$ and $Sx = 2\sqrt{x}$. Obviously, for every
  > $n \in \mathbb{N}$, $S^n$ is not contraction.
- **Note**: The map $S$ itself ($n = 1$, and $S^0 = \mathrm{id}$) is indeed not a
  contraction on $[1, \infty)$, and $S$ is a $T$-contraction with unique fixed point $4$. However,
  the assertion for every $n \in \mathbb{N}$ does not hold starting at $n = 2$:
  $S^2(x) = 2\sqrt{2}\, x^{1/4}$ satisfies
  \[
  |S^2(x) - S^2(y)|
    = \frac{2\sqrt{2}}{u^3 + u^2 v + u v^2 + v^3}|x - y|
    \le \frac{\sqrt{2}}{2}|x - y|
  \]
  (where $u = x^{1/4} \ge 1$ and $v = y^{1/4} \ge 1$), so $S^2$ is a contraction with constant
  $\sqrt{2}/2 < 1$, and because $S$ is $1$-Lipschitz on $[1, \infty)$, every iterate $S^n$ with
  $n \ge 2$ is also a contraction with constant $\sqrt{2}/2$.
- **Lean counterexample**: In `Papers/arxiv_0903_1504/ErrataWitnesses.lean`,
  `Papers.arxiv_0903_1504.isContraction_iterate_two_twoSqrtIciOne` proves that
  `twoSqrtIciOne^[2]` is a contraction with factor $\sqrt{2}/2 \in (0, 1)$,
  `isContraction_iterate_ge_two_twoSqrtIciOne` proves that `twoSqrtIciOne^[n]` is a contraction for
  all $n \ge 2$, and `not_forall_not_contraction_iterate_twoSqrtIciOne` refutes the universal
  non-contraction claim.
- **Formalization**: Restricting to $n \le 1$ preserves the non-contraction property:
  `not_contraction_iterate_zero_twoSqrtIciOne` ($n = 0$) and `not_contraction_twoSqrtIciOne`
  ($n = 1$).

## Source & Attribution

- **Title**: Two Fixed-Point Theorems For Special Mappings
- **Authors**: A. Beiranvand, S. Moradi, M. Omid, and H. Pazandeh
- **Copyright**: Copyright © 2009 A. Beiranvand, S. Moradi, M. Omid, and H. Pazandeh (retained under
  the Creative Commons license below)
- **Source**: [https://arxiv.org/abs/0903.1504](https://arxiv.org/abs/0903.1504) (`arXiv:0903.1504`,
  `math.FA`, submitted `2009-03-09`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) —
  [https://creativecommons.org/licenses/by/3.0/](https://creativecommons.org/licenses/by/3.0/)
  (legalcode:
  [https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode))
- **Disclaimer of Warranties**: The source work and this formalization are provided without
  warranties of any kind, as set out in Sections 5 and 6 of CC BY 3.0
  ([https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_0903_1504.lean`,
  `Papers/arxiv_0903_1504/*.lean`, and `README.md`) is an AI-generated adaptation of the
  LaTeX preprint (`main.tex`), translating and formalizing its
  mathematical definitions, theorems, remarks, and examples into Lean 4.
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Scope

This formalization covers all definitions, fixed-point theorems, remarks, notes, and concrete
examples in the compiled preprint `main.tex` (`arXiv:0903.1504`, submitted `2009-03-09`).

- **Standing assumptions**: Nonemptiness (`[Nonempty X]`), left implicit in metric fixed-point
  statements in the preprint (Theorems 1.1, 1.2, 2.6, 2.9, and Remark 2.10), is stated explicitly as
  a typeclass argument.
- **Statement discrepancies**: Three mathematical discrepancies in the preprint are repaired and
  accompanied by compiling counterexamples on the paper's exact metric spaces in
  `## Formalization Notes`.

## Module & Paper Correspondence

| Source item (`main.tex`) | Lean module | Key declarations (`Papers.arxiv_0903_1504` / `PaperLib`) |
|:--- |:--- |:--- |
| Theorem 1.1 (Banach contraction principle) | `Defs.lean` | `banach_contraction_principle` |
| Theorem 1.2 (Edelstein fixed-point theorem) | `Defs.lean` | `edelstein_fixed_point_theorem` |
| Definition 2.1 & Note 1 ($T$-contraction) | `Defs.lean`, `TContraction.lean` | `IsTContraction`, `isTContraction_iff_strict`, `isTContraction_id_iff_contraction` |
| Example 2.2 ($Tx = 1/x + 1$, $Sx = 2x$ on $[1, \infty)$) | `Examples.lean` | `invAddOneIciOne`, `mulTwoIciOne`, `isTContractionWith_half_invAddOne_mulTwo`, `not_contraction_mulTwoIciOne` |
| Definitions 2.3 & 2.4 ((sub)sequential convergence) | `TContraction.lean` | `IsSequentiallyConvergent`, `IsSubsequentiallyConvergent` |
| Proposition 2.5 (compactness criteria; repaired) | `MainTheorems.lean`, `ErrataWitnesses.lean` | `isSubsequentiallyConvergent_of_compact_metric`, `isSequentiallyConvergent_of_compact_metric_of_injective`, `not_isSequentiallyConvergent_constZeroIcc` |
| Theorem 2.6 & Eqs. (2.0.1)–(2.0.2) | `MainTheorems.lean` | `tContraction_dist_le_add_div_one_sub`, `tContraction_dist_iterate_le`, `tContraction_fixedPoint_theorem` |
| Remark 2.7 (Banach from $T$-contraction) | `MainTheorems.lean` | `banach_contraction_of_tContraction_theorem` |
| Definition 2.8 & implication ($T$-contractive) | `Defs.lean`, `ErrataWitnesses.lean` | `IsTContractive`, `isTContractive_of_isTContraction`, `sqrtIciOne`, `addInvIciOne`, `not_isTContraction_id_addInvIciOne` |
| Theorem 2.9 & Step 1 (compact $T$-contractive) | `MainTheorems.lean` | `continuous_of_isTContractive_of_compactSpace`, `tContractive_fixedPoint_theorem`, `edelstein_of_tContractive_theorem` |
| Remark 2.10 (iterate replacements) | `MainTheorems.lean` | `tContraction_iterate_fixedPoint_theorem`, `tContractive_iterate_fixedPoint_theorem` |
| Example 3.1 ($Sx = x^2/\sqrt{2}$, $Tx = x^2$ on $[0, 1]$) | `Examples.lean` | `sqDivSqrtTwoIcc`, `sqIcc`, `not_contractive_sqDivSqrtTwoIcc`, `sqDivSqrtTwoIcc_unique_fixedPt`, `sqDivSqrtTwoIcc_fixedPt_eq_zero` |
| Example 3.2 ($Sx = \frac{1}{2}\sqrt{1-x^2}$, $Tx = x^2$ on $[0, 1]$) | `Examples.lean` | `halfSqrtOneSubSqIcc`, `not_contraction_halfSqrtOneSubSqIcc`, `halfSqrtOneSubSqIcc_unique_fixedPt`, `halfSqrtOneSubSqIcc_fixedPt_eq` |
| Example 3.3 ($Tx = \ln x + 1$, $Sx = 2\sqrt{x}$ on $[1, \infty)$) | `Examples.lean`, `ErrataWitnesses.lean` | `logAddOneIciOne`, `twoSqrtIciOne`, `twoSqrtIciOne_unique_fixedPt`, `twoSqrtIciOne_fixedPt_eq_four`, `isContraction_iterate_ge_two_twoSqrtIciOne` |
| Note 2 (non-injective $T$ on $\{0, 1/2, 1\}$) | `Examples.lean` | `threePtMapT`, `threePtMapS₁`, `threePtMapS₂`, `threePtMapS₁_two_distinct_fixedPts`, `not_exists_fixedPt_threePtMapS₂` |
| Example 3.4 ($Tx = e^{-x}$, $Sx = 2x + 1$ on $[0, \infty)$) | `Examples.lean` | `twoAddOneIciZero`, `expNegIciZero`, `isTContractionWith_expNeg_twoAddOne`, `not_isSubsequentiallyConvergent_expNegIciZero`, `not_exists_fixedPt_twoAddOneIciZero` |
