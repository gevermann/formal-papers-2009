# T-Zamfirescu and T-Weak Contraction Mappings on Cone Metric Spaces

Lean 4 formalization of `arXiv:0909.1255v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record three statement discrepancies encountered while formalizing José R. Morales and Edixon Rojas, *"T-Zamfirescu and T-weak contraction mappings on cone metric spaces"*, *Notas de Matemática* 5(1) (2009), 64–71 (`arXiv:0909.1255v1`, `main.tex`). Each item cites the compiled TeX location in `arXiv:0909.1255v1`, explains the mathematical discrepancy, points to a compiling counterexample on genuine cone metric carriers satisfying all standing assumptions of the paper, and identifies the amended Lean theorem.

---

### 1. Definition 2.3(d1): Strict Cone Inequality `$0 < d(x, y)$` vs. `$0 \le d(x, y)$`

- **Compiled source location (`arXiv:0909.1255v1`)**: Section 2, Definition 2.3, item `(d1)` (`main.tex:139-147`, specifically line `142`), read alongside Definition 2.1 (`main.tex:131`).
- **Note**: Definition 2.1 defines the strict order `$x < y$` with respect to a cone $P \subseteq E$ by `$x \le y$` and `$x \neq y$`. Definition 2.3(d1) then states:
  > *(d1) $0 < d(x, y)$ for all $x, y \in M$, and $d(x, y) = 0$ if and only if $x = y$.*

  For any $x \in M$ (where $M$ is nonempty by Definition 2.3), setting $y = x$ requires both $0 < d(x, x)$ (hence $d(x, x) \neq 0$) and $d(x, x) = 0$. Standard cone-metric nonnegativity requires non-strict $0 \le d(x, y)$ for all $x, y \in M$ (equivalently, $0 < d(x, y)$ whenever $x \neq y$).
- **Lean 4 counterexample and formalization**: `Papers.arxiv_0909_1255.not_exists_coneLt_zero_and_eq_zero_iff` in `Papers/arxiv-0909.1255/Defs.lean`.
- **Amended formalization**: `ConeMetric.IsConeMetric` (`PaperLib/Topology/ConeMetricSpace/Basic.lean`) uses $0 \le_P d(x, y)$ for all $x, y \in M$ together with $d(x, y) = 0 \iff x = y$, and `ConeMetric.IsConeMetric.coneLt_of_ne` recovers $0 <_P d(x, y)$ whenever $x \neq y$.

---

### 2. Theorems 3.2(iv), 3.4(iv), and 3.5(iv): Subsequential Convergence of $T$ Needed for Fixed-Point Existence

- **Compiled source location (`arXiv:0909.1255v1`)**:
  - Section 3, Theorem 3.2, part `(iv)` (`main.tex:280-301`, line `296`) and its proof (`main.tex:354-359`);
  - Section 3, Theorem 3.4, part `(iv)` (`main.tex:412-435`, lines `427-430`);
  - Section 3, Theorem 3.5, part `(iv)` (`main.tex:458-485`, lines `477-480`).
- **Note**: In Theorems 3.2, 3.4, and 3.5, the hypothesis that $T : M \to M$ is subsequentially convergent is stated locally inside part `(iii)` (*"If $T$ is subsequentially convergent, then $(S^n x_0)$ has a convergent subsequence"*), whereas part `(iv)` states fixed-point existence (*"There is a [unique] $z_0 \in M$ such that $S z_0 = z_0$"*) without carrying forward subsequential convergence of $T$. In the proof of Theorem 3.2(iv) (`main.tex:354-358`), however, existence of $z_0$ explicitly uses the convergent subsequence $S^{n_k} x_0 \to z_0$ obtained in part `(iii)`.

  Without subsequential convergence of $T$, fixed-point existence fails even when all standing assumptions of Section 2 and all stated hypotheses of Theorems 3.2, 3.4, and 3.5 hold simultaneously: take $E = \mathbb{R}$, $P = [0, \infty)$ (closed nontrivial pointed convex cone with $\mathrm{Int}\,P = (0, \infty) \neq \emptyset$ and normal constant $K = 1$), $M = \mathbb{R}$ with the complete cone metric $d(x, y) = |x - y|$, $T(x) = e^{-x}$, and $S(x) = x + 1$. Both $T$ and $S$ are continuous, $T$ is injective, and
  $$d(TSx, TSy) = |e^{-(x+1)} - e^{-(y+1)}| = e^{-1}|e^{-x} - e^{-y}| = e^{-1} d(Tx, Ty),$$
  so $S$ is a $T$-Banach contraction with $a = e^{-1} \in (0, 1)$, hence also a $T$-Zamfirescu mapping, a $T$-weak contraction, and an operator satisfying the auxiliary $(\theta, L_1) = (e^{-1}, 0)$ condition of Theorem 3.5. Yet $S(x) = x + 1$ has no fixed point in $\mathbb{R}$ because $T(x) = e^{-x}$ is not subsequentially convergent ($T(n) = e^{-n} \to 0$ while $(n)_{n \in \mathbb{N}}$ has no convergent subsequence). Note that fixed-point uniqueness in Theorems 3.2(iv) and 3.5(iv) holds unconditionally without subsequential convergence of $T$, and part `(v)` assumes $T$ is sequentially convergent, which implies subsequential convergence of $T$.
- **Compiling counterexample**: `Papers.arxiv_0909_1255.counterexample_unconditional_fixedPt_existence` in `Papers/arxiv-0909.1255/Benchmarks.lean`.
- **Amended formalization**:
  - Unconditional uniqueness: `Papers.arxiv_0909_1255.IsTZamfirescu.eq_of_isFixedPt` and `Papers.arxiv_0909_1255.eq_of_isFixedPt_of_coneLe_add_left` in `Papers/arxiv-0909.1255/MainResults.lean`.
  - Fixed-point existence under `ConeMetric.IsConeSubsequentiallyConvergent P d T` (and full 5-part theorems): `Papers.arxiv_0909_1255.IsTZamfirescu.existsUnique_fixedPt`, `Papers.arxiv_0909_1255.tZamfirescu_fixedPoint_characteristics`, `Papers.arxiv_0909_1255.IsTWeakContraction.exists_fixedPt`, `Papers.arxiv_0909_1255.tWeakContraction_fixedPoint_characteristics`, `Papers.arxiv_0909_1255.existsUnique_fixedPt_of_isTWeakContraction_of_coneLe_add_left`, and `Papers.arxiv_0909_1255.tWeakContraction_unique_fixedPoint_characteristics` in `Papers/arxiv-0909.1255/MainResults.lean`.

---

### 3. Theorem 3.4(v): Dependence of the Picard Limit $z_0$ on the Initial Point $x_0$

- **Compiled source location (`arXiv:0909.1255v1`)**: Section 3, Theorem 3.4, part `(v)` (`main.tex:432-434`), read alongside Example 1 (`main.tex:442-454`).
- **Note**: Theorem 3.4(v) carries over the wording of Theorem 3.2(v) verbatim:
  > *(v) If $T$ is sequentially convergent, then for each $x_0 \in M$ the iterate sequence $(S^n x_0)$ converges to $z_0$.*

  Unlike Theorem 3.2 (and Theorem 3.5), where $S$ has a unique fixed point $z_0$, a continuous $T$-weak contraction in Theorem 3.4 can have multiple fixed points—as illustrated immediately afterwards by Example 1 (`main.tex:442-454`), where $M = [0, 1]$ with $T = S = \mathrm{id}$ has fixed-point set $F_S = [0, 1]$. Here $T = \mathrm{id}$ is sequentially convergent, and for each $x_0 \in [0, 1]$ the Picard sequence $S^n x_0 = x_0$ converges to the fixed point $z_0 = x_0$, so no single $x_0$-independent limit $z_0 \in [0, 1]$ exists (`x_0 = 0` converges to `0`, whereas `x_0 = 1` converges to `1`).
- **Compiling counterexample**: `Papers.arxiv_0909_1255.counterexample_uniform_limit_tWeakContraction` in `Papers/arxiv-0909.1255/Benchmarks.lean`.
- **Amended formalization**: `Papers.arxiv_0909_1255.IsTWeakContraction.exists_fixedPt_and_convergesTo_iterate` and part `(v)` of `Papers.arxiv_0909_1255.tWeakContraction_fixedPoint_characteristics` in `Papers/arxiv-0909.1255/MainResults.lean` establish that under sequential convergence of $T$, for every $x_0 \in M$ there exists a fixed point $z_0 \in M$ of $S$ such that $S^n x_0 \to z_0$.

## Source & Attribution

- **Title**: *T-Zamfirescu and T-weak contraction mappings on cone metric spaces*
- **Authors**: José R. Morales and Edixon Rojas (Department of Mathematics, Faculty of Science, University of Los Andes, Mérida, Venezuela)
- **Copyright**: Copyright © 2009 José R. Morales and Edixon Rojas, retained under the source license below.
- **Source**: [https://arxiv.org/abs/0909.1255](https://arxiv.org/abs/0909.1255) (`arXiv:0909.1255v1`, submitted 7 September 2009); published in *Notas de Matemática* 5(1) (2009), 64–71.
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`) — [https://creativecommons.org/licenses/by/3.0/](https://creativecommons.org/licenses/by/3.0/) (full legal code: [https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode)).
- **Disclaimer of Warranties**: The original paper is provided under CC BY 3.0 without warranties of any kind, as set forth in Sections 5 and 6 (Representations, Warranties and Disclaimer; Limitation on Liability) of [https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv-0909.1255/`, `Papers/arxiv-0909.1255.lean`, and the accompanying documentation file `README.md` are an AI-generated formalization adapted from `arXiv:0909.1255v1`, translating its definitions, propositions, theorems, examples, and proofs into machine-checked Lean 4 code and recording statement clarifications where needed. No endorsement by, or affiliation with, José R. Morales, Edixon Rojas, or *Notas de Matemática* is implied.

## Scope & Mathematical Overview

Morales and Rojas study self-mappings $S : M \to M$ on a complete cone metric space $(M, d)$ valued in an ordered real normed space $(E, P)$ relative to an auxiliary injective continuous self-mapping $T : M \to M$. Extending Zamfirescu's mixed contractive condition (combining Banach, Kannan, and Chatterjea alternatives) and Berinde's $(\delta, L)$-weak contractions to the $T$-relative cone metric setting, the paper establishes:

1. **Unified $\delta$-estimates and hierarchy inclusions** (Lemma 3.1, Remark 1, Definition 3.3, and Proposition 3.3): every $T$-Zamfirescu mapping satisfies both left and right $\delta$-estimates
   $$d(TSx, TSy) \le_P \delta \, d(Tx, Ty) + 2\delta \, d(Tx, TSx), \qquad d(TSx, TSy) \le_P \delta \, d(Tx, Ty) + 2\delta \, d(Tx, TSy)$$
   with $\delta = \max\{a, \frac{b}{1-b}, \frac{c}{1-c}\} \in [0, 1)$, and every $T$-Banach, $T$-Kannan, $T$-Chatterjea, and $T$-Zamfirescu mapping is a $T$-weak contraction. Notably, Definition 3.1(ii) writes $d(TSx, TSy) \le_P b(d(Tx, TSx) + d(y, TSy))$ with an untransformed $y$ in the second summand; iterating $\Phi(z) = TS^2 z$ and using closedness of the cone $P$ yields the symmetric $(TZ_2)$ bound $d(TSx, TSy) \le_P b(d(Tx, TSx) + d(Ty, TSy))$ unconditionally (`Papers.arxiv_0909_1255.IsTKContractionWith.coneLe_add_map`), so Proposition 3.3(ii) holds verbatim as written.
2. **Picard-iteration asymptotics and fixed-point theorems** (Theorems 3.2, 3.4, and 3.5, plus Example 1): step norm decay $d(TS^n x_0, TS^{n+1} x_0) \to 0$, $T$-orbit convergence $TS^n x_0 \to y_0$, subsequential Picard convergence when $T$ is subsequentially convergent, fixed-point existence (and uniqueness for $T$-Zamfirescu mappings and for $T$-weak contractions satisfying the auxiliary $(\theta, L_1)$ condition, the latter without requiring continuity of $S$), and full Picard convergence when $T$ is sequentially convergent, contrasted with the unit-interval identity $T$-weak contraction whose fixed-point set is all of $[0, 1]$.

All compiled statements in `arXiv:0909.1255v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external `megatheorem` axioms, and zero open-conjecture hypotheses. Three statement discrepancies in `arXiv:0909.1255v1` (the strict order symbol in Definition 2.3(d1), the implicit subsequential-convergence assumption on $T$ in part (iv) of Theorems 3.2, 3.4, and 3.5, and the $x_0$-dependence of the Picard limit in Theorem 3.4(v)) are documented in `## Formalization Notes` alongside compiling counterexamples and sharp amended theorems.

## Module Structure

All paper-specific declarations live inside `namespace Papers.arxiv_0909_1255`.

| Module | Contents & Source Correspondence (`arXiv:0909.1255v1`) |
|:--- |:--- |
| `PaperLib/Topology/ConeMetricSpace/` | Definitions 2.1–2.4, Lemma 2.1, and Definition 2.5: cones, normal cones and attained least normal constant `ConeMetric.normalConstant`, cone metric spaces, bidirectional Huang–Zhang norm characterizations of convergence and Cauchyness, joint sequential continuity of $d$, cone sequential continuity / subsequential convergence / sequential convergence of self-maps, and infinite-dimensional Banach space models on $C(K, \mathbb{R})$ and $\ell^2(\mathbb{N})$. |
| `Papers/arxiv-0909.1255/Defs.lean` | Definition 2.3(d1) note (`not_exists_coneLt_zero_and_eq_zero_iff`), Definition 3.1 (`IsTBContraction`, `IsTKContraction`, `IsTCContraction`, metric specializations, and `IsTKContractionWith.coneLe_add_map`), Definition 3.2 (`IsTZamfirescu`), Lemma 3.1 (`exists_coneLe_add_two_mul_left`), Remark 1 (`exists_coneLe_add_two_mul_right`), Definition 3.3 & dual equivalence (`IsTWeakContraction`, `isTWeakContractionWith_iff_dual`), and Proposition 3.3(i)–(iv). |
| `Papers/arxiv-0909.1255/MainResults.lean` | Shared Picard-orbit engine and continuity-free fixed-point extraction (`IsTWeakContraction.isFixedPt_of_subseq_convergesTo`), Theorem 3.2 (`tZamfirescu_fixedPoint_characteristics`), Theorem 3.4 (`tWeakContraction_fixedPoint_characteristics`), Example 1 (`isTWeakContractionWith_id_unitInterval`, `fixedPoints_id_unitInterval`, `infinite_fixedPoints_id_unitInterval`), and Theorem 3.5 (`tWeakContraction_unique_fixedPoint_characteristics`). |
| `Papers/arxiv-0909.1255/Benchmarks.lean` | Compiling counterexamples for the unmodified statements (`counterexample_unconditional_fixedPt_existence`, `counterexample_uniform_limit_tWeakContraction`) and infinite-dimensional Banach cone metric witnesses on $C([0, 1], \mathbb{R})$ (`infiniteDim_tZamfirescu_and_tWeak_witness`, `infiniteDim_discontinuous_tWeak_unique_witness`). |
| `Papers/arxiv-0909.1255.lean` | Top-level umbrella re-exporting `Defs`, `MainResults`, and `Benchmarks`. |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_0909_1255'
```
