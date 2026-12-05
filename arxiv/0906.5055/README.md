# Spectra of Upper-triangular Operator Matrix (`arXiv:0906.5055v1`)

Lean 4 formalization of Zhang Shifang, Zhong Huaijie, and Wu Junde, *"Spectra of Upper-triangular Operator Matrix"*, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement-level discrepancies found in the compiled LaTeX source `main.tex` (`arXiv:0906.5055v1`, submitted 2009-06-27) under the paper's standing assumption that $X$ and $Y$ are complex infinite-dimensional Banach spaces (`main.tex:64-65`). Each discrepancy is paired with a machine-checked counterexample on $\ell^2(\mathbb{N}, \mathbb{C})$ or $\ell^2(\mathbb{N} \times \mathbb{N}, \mathbb{C})$ and with the corresponding amended definition or theorem in `Papers.arxiv_0906_5055`.

---

### 1. Swapped Operator Classes in $\sigma_a(T)$ and $\sigma_{su}(T)$ (`main.tex:148-149`)

- **Source text (`main.tex:100-101, 148-149`)**: Lines 100–101 define $G_+(X)$ as bounded-below operators (injective with closed range) and $G_-(X)$ as surjective operators, whereas lines 148–149 write
  $$\sigma_a(T) = \{\lambda : T - \lambda I \notin G_-(X)\}, \qquad \sigma_{su}(T) = \{\lambda : T - \lambda I \notin G_+(X)\},$$
  interchanging $G_+$ and $G_-$ relative to standard usage and to the rest of the paper (e.g., Theorem 3.3, Theorem 3.4, and Example 5.1).
- **Lean counterexample**: `Papers.arxiv_0906_5055.approxPointSpec_lpRightShift_ne_defectSpec` (`Defs.lean`), showing on $\ell^2(\mathbb{N}, \mathbb{C})$ that for the unilateral right shift $V$, $0 \notin \sigma_a(V)$ (since $V$ is isometric, hence in $G_+$) while $0 \in \sigma_{su}(V)$ (since $V$ is not surjective, hence not in $G_-$), so the two sets do not coincide.
- **Resolution**: `Papers.arxiv_0906_5055.approxPointSpec` defines $\sigma_a(T)$ via $\neg\mathrm{IsBoundedBelowOp}(T - \lambda I)$ ($G_+$) and `Papers.arxiv_0906_5055.defectSpec` defines $\sigma_{su}(T)$ via $\neg\mathrm{Function.Surjective}(T - \lambda I)$ ($G_-$), matching `ContinuousLinearMap.approximatePointSpectrum` (`approxPointSpec_eq_approximatePointSpectrum`).

---

### 2. Typographical Inclusion $\sigma_l(T) \subseteq \sigma_r(T)$ in Chain (6) (`main.tex:190`)

- **Source text (`main.tex:189-190`)**: Inclusion chain (6) writes
  $$\partial(\sigma(T)) \subseteq \sigma_a(T) \cap \sigma_{su}(T) \subseteq \sigma_l(T) \subseteq \sigma_r(T) \subseteq \sigma(T),$$
  with $\subseteq$ in place of a comma between $\sigma_l(T)$ and $\sigma_r(T)$.
- **Lean counterexample**: `Papers.arxiv_0906_5055.not_forall_leftSpec_subset_rightSpec` (`Defs.lean`), proving on $\ell^2(\mathbb{N}, \mathbb{C})$ that $0 \in \sigma_l(S) \setminus \sigma_r(S)$ for the unilateral left shift $S$ and $0 \in \sigma_r(V) \setminus \sigma_l(V)$ for the unilateral right shift $V$, so neither $\sigma_l(T) \subseteq \sigma_r(T)$ nor $\sigma_r(T) \subseteq \sigma_l(T)$ holds in general.
- **Resolution**: Both valid branches $\sigma_a(T) \cap \sigma_{su}(T) \subseteq \sigma_l(T) \subseteq \sigma(T)$ and $\sigma_a(T) \cap \sigma_{su}(T) \subseteq \sigma_r(T) \subseteq \sigma(T)$ are formalized separately in `approxPointSpec_inter_defectSpec_subset_leftSpec`, `approxPointSpec_inter_defectSpec_subset_rightSpec`, `leftSpec_subset_spec`, and `rightSpec_subset_spec` (`Defs.lean`).

---

### 3. $S(A)$ Written for $S(A^*)$ in Introductory Equation (9) (`main.tex:336-338`)

- **Source text (`main.tex:336-338`)**: In Section 1, equation (9) is stated for $\sigma_* \in \{\sigma_K, \sigma_{K_3}, \sigma_{SF0}, \sigma_{lr}\}$ as
  $$\sigma_*(A) \cup \sigma_*(B) \cup S(A) \cup S(B) \cup S(B^*) = \sigma_*(M_C) \cup S(A) \cup S(B) \cup S(B^*),$$
  whereas Theorem 3.7 (`main.tex:854-855`) states this second identity with $S(A^*) \cup S(B) \cup S(B^*)$.
- **Lean counterexample**: `Papers.arxiv_0906_5055.intro_eq9_erratum_counterexample` (`ExamplesA.lean`), showing with the Hilbert-space operators of Example 5.1 on $\ell^2(\mathbb{N} \times \mathbb{N}, \mathbb{C}) \oplus \ell^2(\mathbb{N}, \mathbb{C})$ that $S(A) = S(B) = S(B^*) = \emptyset$ while $0 \in (\sigma_*(A) \cup \sigma_*(B)) \setminus \sigma_*(M_C)$ for all four spectra $\sigma_* \in \{\sigma_K, \sigma_{K_3}, \sigma_{SF0}, \sigma_{lr}\}$.
- **Resolution**: Theorem 3.7's $S(A^*) \cup S(B) \cup S(B^*)$ formulation (together with equation (8)'s $S(A) \cup S(A^*) \cup S(B)$ formulation) is proved unconditionally in `Papers.arxiv_0906_5055.theorem3_7_eq9` and `Papers.arxiv_0906_5055.theorem3_7_eq8` (`SpectraStructure.lean`).

---

### 4. Omitted Hypothesis $\lambda_0 \in \sigma(T)$ in Lemma 2.3 (`main.tex:424-430`)

- **Source text (`main.tex:424-430`)**: Lemma 2.3 states that if $T \in B(X)$ and $\mathrm{des}(T - \lambda_0) < \infty$, then (i) $T$ has the SVEP at $\lambda_0$, (ii) $\mathrm{asc}(T - \lambda_0) < \infty$, (iii) $\lambda_0$ is a pole of the resolvent, and (iv) $\lambda_0$ is an isolated point of $\sigma(T)$ are equivalent, omitting the hypothesis $\lambda_0 \in \sigma(T)$ needed for `(i)/(ii) → (iii)/(iv)`. When $\lambda_0 \in \rho(T)$ (i.e., $\lambda_0 \notin \sigma(T)$), $T - \lambda_0 I$ is invertible so $\mathrm{asc}(T - \lambda_0 I) = \mathrm{des}(T - \lambda_0 I) = 0$ and both (i) and (ii) hold, whereas both (iii) and (iv) fail: the resolvent $\mu \mapsto (\mu I - T)^{-1}$ is analytic at $\lambda_0$ (hence has non-negative meromorphic order, not a pole), and $\lambda_0 \notin \sigma(T)$ is not an isolated point of $\sigma(T)$.
- **Lean counterexample**: `Papers.arxiv_0906_5055.lemma2_3_erratum_counterexample` (`SVEPAndPoles.lean`), instantiated on $\ell^2(\mathbb{N}, \mathbb{C})$ at $T = 0$ and $\lambda_0 = 1 \in \rho(0)$, proving finite descent, SVEP at $1$, and finite ascent while $1 \notin \sigma(0)$ and the resolvent has non-negative meromorphic order at $1$ (so both (iii) and (iv) fail).
- **Resolution**: `Papers.arxiv_0906_5055.lemma2_3_i_iff_ii` and `lemma2_3_i_iff_ii_smul_sub` prove `(i) ↔ (ii)` unconditionally under finite descent (and `isDrazinInvertible_of_hasSVEPAt_of_hasFiniteDescent` derives Drazin invertibility from SVEP and finite descent), while `Papers.arxiv_0906_5055.lemma2_3_tfae` and `lemma2_3_hasSVEPAt_iff_isolated` prove the full four-way equivalence `(i) ↔ (ii) ↔ (iii) ↔ (iv)` under the added hypothesis $\lambda_0 \in \sigma(T)$.

---

### 5. Defect Localization in Theorems 4.3(iii) and 4.4(ii) (`main.tex:1103-1105, 1181-1183`)

- **Source text (`main.tex:1103-1105, 1181-1183`)**:
  - Theorem 4.3(iii) states that for $\sigma_* \in \{\sigma_{rw}, \sigma_{sw}\}$, the defect set $W = (\sigma_*(A) \cup \sigma_*(B)) \setminus \sigma_*(M_C)$ satisfies $W \subseteq (\sigma_*(A) \cup \sigma_*(B^*)) \setminus \sigma_{SF-}(B)$ and is contained in the union of all holes of $\sigma_*(B)$.
  - Theorem 4.4(ii) states that for $\sigma_* \in \{\sigma_{aw}, \sigma_{lw}\}$, $W \subseteq (\sigma_*(B) \cup \sigma_*(A^*)) \setminus \sigma_{SF+}(A)$ and $W$ is contained in the union of all holes of $\sigma_*(A)$.
  - Two adjustments are required: first, passing to the Banach transpose reverses the sign of the extended Fredholm index, so $\sigma_*(B^*)$ in Theorem 4.3(iii) must be the dual semi-Weyl spectrum ($\sigma_{lw}(B^*)$ for $\sigma_{rw}$ and $\sigma_{aw}(B^*)$ for $\sigma_{sw}$) and $\sigma_*(A^*)$ in Theorem 4.4(ii) must be the dual semi-Weyl spectrum ($\sigma_{sw}(A^*)$ for $\sigma_{aw}$ and $\sigma_{rw}(A^*)$ for $\sigma_{lw}$); second, a point $\lambda \in W$ can already belong to $\sigma_*(B)$ (in Theorem 4.3(iii)) or $\sigma_*(A)$ (in Theorem 4.4(ii)), so $W$ is contained in the polynomially convex hull $\eta(\sigma_*(B))$ (respectively $\eta(\sigma_*(A))$) rather than in $\mathrm{holes}(\sigma_*(B)) = \eta(\sigma_*(B)) \setminus \sigma_*(B)$ (respectively $\mathrm{holes}(\sigma_*(A))$).
- **Lean counterexamples** (on $\ell^2(\mathbb{N}, \mathbb{C})$, where $L$ denotes the unilateral left shift `InnerProductSpace.lpLeftShift ℂ ℂ`, of Fredholm index $+1$, and $R$ denotes the unilateral right shift `InnerProductSpace.lpRightShift ℂ ℂ`, of Fredholm index $-1$):
  - `Papers.arxiv_0906_5055.theorem4_3_iii_erratum_counterexample` (`FillingInHolesHulls.lean`): with $A = L^2$, $B = R$, and $C = 0$, $0 \in W_{\sigma_{rw}}(A, B, 0) \cap W_{\sigma_{sw}}(A, B, 0)$ (since $\mathrm{ind}(M_0) = 2 - 1 = 1 \ge 0$ while $\mathrm{ind}(B) = -1 < 0$), yet $0 \notin (\sigma_*(A) \cup \sigma_*(B^*)) \setminus \sigma_{SF-}(B)$ (since $\mathrm{ind}(A) = 2 \ge 0$ and $\mathrm{ind}(B^*) = 1 \ge 0$) and $0 \notin \mathrm{holes}(\sigma_*(B))$ (since $0 \in \sigma_*(B)$).
  - `Papers.arxiv_0906_5055.theorem4_4_ii_erratum_counterexample` (`FillingInHolesHulls.lean`): with $A = L$, $B = R^2$, and $C = 0$, $0 \in W_{\sigma_{aw}}(A, B, 0) \cap W_{\sigma_{lw}}(A, B, 0)$ (since $\mathrm{ind}(M_0) = 1 - 2 = -1 \le 0$ while $\mathrm{ind}(A) = 1 > 0$), yet $0 \notin (\sigma_*(B) \cup \sigma_*(A^*)) \setminus \sigma_{SF+}(A)$ (since $\mathrm{ind}(B) = -2 \le 0$ and $\mathrm{ind}(A^*) = -1 \le 0$) and $0 \notin \mathrm{holes}(\sigma_*(A))$ (since $0 \in \sigma_*(A)$).
- **Resolution**: `Papers.arxiv_0906_5055.theorem4_3_iii_repaired` and `Papers.arxiv_0906_5055.theorem4_4_ii_repaired` (`FillingInHolesHulls.lean`) prove `HasGeneralizedFillingInHole` unconditionally for all four semi-Weyl spectra together with the repaired dual-semi-Weyl and polynomially convex hull defect localizations.

---

### 6. Operator $S$ in Example 5.4(i) (`main.tex:1333-1344`)

- **Source text (`main.tex:1331-1344`)**: Example 5.4 defines $T, S \in B(\ell^2)$ by
  $$T\{x_1, x_2, x_3, \dots\} = \{0, x_1, x_2, \dots\}, \qquad S\{x_1, x_2, x_3, \dots\} = \{x_2, x_4, x_6, \dots\},$$
  sets $A = S$, $B = T^2$, $C = 0$ in Part (i), and claims $\sigma_{aw}(M_0) = \sigma_{lw}(M_0) = \{\lambda : |\lambda| = 1\}$. With the even-coordinate extraction operator $S$, $\ker S = \overline{\mathrm{span}}\{e_1, e_3, e_5, \dots\}$ is infinite-dimensional, so $M_0 = S \oplus T^2$ is not upper semi-Fredholm and $0 \in \sigma_{aw}(M_0) \cap \sigma_{lw}(M_0)$.
- **Lean counterexample**: `Papers.arxiv_0906_5055.example5_4_i_erratum_counterexample` (`ExamplesA2.lean`).
- **Resolution**: Replacing $S$ in Part (i) by the unilateral backward shift $\{x_1, x_2, x_3, \dots\} \mapsto \{x_2, x_3, x_4, \dots\}$ (`InnerProductSpace.lpLeftShift ℂ ℂ`, for which $\dim \ker S = 1$ and $\mathrm{ind}(M_0 - \lambda I) = 1 - 2 = -1 \le 0$ on $|\lambda| < 1$) yields all claimed spectral identities in `Papers.arxiv_0906_5055.example5_4_i_repaired` (`ExamplesA2.lean`). Part (ii) ($A = S^2$, $B = T$, $C = 0$) holds both for the literal `evenExtractShift` (`example5_4_ii`) and for `lpLeftShift` (`example5_4_ii_leftShift`).

## Source & Attribution

- **Title**: *Spectra of Upper-triangular Operator Matrix*
- **Author(s)**: Zhang Shifang, Zhong Huaijie, Wu Junde
- **Copyright**: Copyright © 2009 Zhang Shifang, Zhong Huaijie, Wu Junde (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0906.5055 (`arXiv:0906.5055v1`); Acta Math. Sinica Chinese Series, 2011 (54), 41-60
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

Given complex Banach spaces $X$ and $Y$, bounded operators $A \in B(X)$ and $B \in B(Y)$, and a corner operator $C \in B(Y, X)$, the $2 \times 2$ upper-triangular operator matrix

$$M_C = \begin{pmatrix} A & C \\ 0 & B \end{pmatrix} \in B(X \oplus Y)$$

satisfies $\sigma_*(M_C) \subseteq \sigma_*(A) \cup \sigma_*(B)$ for many operator spectra $\sigma_*$, while reverse inclusion can fail due to spectral "hole-filling" between $(A, B)$ and $C$. This formalization covers all five sections of `main.tex` (`arXiv:0906.5055v1`, submitted 2009-06-27):

1. **Operator classes, 32 spectra, SVEP defect sets, and duality (§1)**: All 27 operator classes, 32 spectra (plus $\sigma_p$ in §5), the single-valued extension defect set $S(T)$, inclusion chains (1)–(6), Banach-transpose (`ContinuousLinearMap.precomp`) dualities, and introductory equations (1)–(6) and (10)–(12).
2. **Block ascent/descent, Drazin, SVEP, and semi-Fredholm lemmas (§2)**: Lemmas 2.1–2.10 on powers of $M_C$, Drazin invertibility, SVEP and finite ascent/descent, semi-Fredholm/semi-Weyl/semi-Browder block inheritance, and Fredholm index additivity.
3. **Exact spectral decompositions via SVEP defect sets (§3)**: Theorems 3.1–3.7 establishing exact SVEP-defect spectral formulas across 20 spectra ($\sigma_D$, $\sigma_b$, $\sigma_{des}$, $\sigma_r$, $\sigma_{rb}$, $\sigma_{sb}$, $\sigma_{re}$, $\sigma_{SF-}$, $\sigma_l$, $\sigma_{lb}$, $\sigma_{ab}$, $\sigma_{le}$, $\sigma_{SF+}$, $\sigma_{lw}$, $\sigma_{sw}$, $\sigma_{rw}$, $\sigma_K$, $\sigma_{K_3}$, $\sigma_{SF0}$, $\sigma_{lr}$).
4. **Filling-in-hole properties and polynomially convex hulls (§4)**: Theorem 4.1, Proposition 4.2(i)–(iii), and Theorems 4.3–4.5 relating hole-filling, generalized hole-filling, and equality of polynomially convex hulls $\eta(\sigma_*(A) \cup \sigma_*(B)) = \eta(\sigma_*(M_C))$.
5. **Sharpness counterexamples on $\ell^2$ (§5)**: Examples 5.1–5.10 on infinite-dimensional complex Hilbert spaces $\ell^2(\mathbb{N}, \mathbb{C})$ and $\ell^2(\mathbb{N} \times \mathbb{N}, \mathbb{C})$.

## Module Map

| File | Description |
|:--- |:--- |
| `Papers/arxiv-0906.5055.lean` | Umbrella module re-exporting all 13 paper modules |
| `Papers/arxiv-0906.5055/Defs.lean` | $M_C$, 27 operator classes, 32 spectra, $S(T)$, conjugation invariance, chains (1)–(6), Banach-transpose dualities |
| `Papers/arxiv-0906.5055/DrazinAscentDescent.lean` | Iterated corners of $M_C^n$, Lemmas 2.1, 2.2, 2.4(iv), 2.5, 2.6(i)–(iv), 2.7(i)–(ii) |
| `Papers/arxiv-0906.5055/SVEPAndPoles.lean` | Lemmas 2.3, 2.9(i)–(ii), 2.10, and SVEP defect inclusions for $M_C$ and $M_C^*$ |
| `Papers/arxiv-0906.5055/SemiFredholmBlocks.lean` | Parametrix characterizations of $\Phi_l$/$\Phi_r$, Lemmas 2.4(i)–(iii), 2.7(v)–(xii), 2.8(i)–(iv) |
| `Papers/arxiv-0906.5055/SpectraStructure.lean` | Lemmas 2.4(v), 2.7(iii)–(iv), Intro Eqs. (1)–(6), and Theorems 3.1–3.7 |
| `Papers/arxiv-0906.5055/PolynomialHullAndHoles.lean` | $\eta(K)$ and `filledHull` equivalence, hole predicates, boundary inclusions, $\sigma_{lD}$/$\sigma_{rD}$ duality, Proposition 4.2 |
| `Papers/arxiv-0906.5055/FillingInHoles.lean` | Intro Eqs. (10)–(12) and Theorem 4.1 (`theorem4_1_i`, `theorem4_1_ii`, `theorem4_1_tfae`, `theorem4_1`) |
| `Papers/arxiv-0906.5055/FillingInHolesHulls.lean` | Theorems 4.3, 4.4, and 4.5 (with counterexamples and defect-localization repairs for 4.3(iii) and 4.4(ii)) |
| `Papers/arxiv-0906.5055/ExamplesHelpers.lean` | `L2`, `L2Prod`, Hilbert-space isometry/coisometry/quasinilpotent helpers, `lpInject`, even/odd shifts |
| `Papers/arxiv-0906.5055/ExamplesA.lean` | Examples 5.1, 5.2, 5.3 and the Intro Eq. (9) counterexample |
| `Papers/arxiv-0906.5055/ExamplesA2.lean` | Examples 5.4 (counterexample, repair, and part (ii)) and 5.5 |
| `Papers/arxiv-0906.5055/ExamplesB1.lean` | Examples 5.6(i)–(iii) and 5.7(i)–(v) |
| `Papers/arxiv-0906.5055/ExamplesB2.lean` | Point spectrum `pointSpec` and Examples 5.8, 5.9, and 5.10 |

General Banach-space local spectral theory used in this formalization (the single-valued extension property `ContinuousLinearMap.HasSVEPAt`, `ContinuousLinearMap.HasSVEP`, and `ContinuousLinearMap.svepDefectSet`, analytic cores, hyperranges, and SVEP ascent/descent consequences) is formalized in `PaperLib.Analysis.Fredholm.SingleValuedExtension`.

## Source-to-Lean Correspondence (`main.tex`)

All paper declarations below live in `namespace Papers.arxiv_0906_5055`.

### Section 1: Introduction, Spectra, Chains, and Literature Baselines

| Source item (`main.tex`) | Lean declaration(s) |
|:--- |:--- |
| $M_C = \begin{pmatrix} A & C \\ 0 & B \end{pmatrix}$ (`l. 28–31, 65–69, 285–292`) | `upperTriangularBlock`, `unipotentEquiv`, `upperTriangularBlock_factor`, `conj_precomp_upperTriangularBlock` |
| 27 operator classes (`l. 98–138, 202–206, 231–241`) | `IsBoundedBelowOp`, `IsLeftSemiFredholm`, `IsUpperSemiWeyl`, `IsLowerSemiWeyl`, `IsLeftSemiWeyl`, `IsRightSemiWeyl`, `IsUpperSemiBrowder`, `IsLowerSemiBrowder`, `IsLeftSemiBrowder`, `IsRightSemiBrowder`, `IsBFredholm`, `IsBWeyl`, `IsRightDrazin`, `IsLeftDrazin`, `IsSF0`, `IsOneSidedInvertible`, `IsSemiRegular` (plus upstream `IsUnit`, `Function.Surjective`, `HasLeftInverse`, `HasRightInverse`, `IsFredholm`, `IsUpperSemiFredholm`, `HasClosedFiniteCoker`, `IsLowerSemiFredholm`, `IsWeyl`, `IsBrowder`, `IsDrazinInvertible`, `HasFiniteAscent`, `HasFiniteDescent`) |
| 32 spectra & SVEP defect set $S(T)$ (`l. 146–169, 217–220, 249–256, 281–283`) | `spec`, `approxPointSpec`, `defectSpec`, `leftSpec`, `rightSpec`, `essentialSpec`, `upperSemiFredholmSpec`, `lowerSemiFredholmSpec`, `leftSemiFredholmSpec`, `rightSemiFredholmSpec`, `weylSpec`, `upperSemiWeylSpec`, `lowerSemiWeylSpec`, `leftSemiWeylSpec`, `rightSemiWeylSpec`, `browderSpec`, `upperSemiBrowderSpec`, `lowerSemiBrowderSpec`, `leftSemiBrowderSpec`, `rightSemiBrowderSpec`, `katoSpec`, `thirdKatoSpec`, `drazinSpec`, `ascentSpec`, `descentSpec`, `bFredholmSpec`, `bWeylSpec`, `rightDrazinSpec`, `leftDrazinSpec`, `sf0Spec`, `lrSpec`, `semiRegularSpec`, `svepSet` |
| Inclusion chains (1)–(6) (`l. 178–190`) | `katoSpec_subset_*`, `thirdKatoSpec_subset_*`, `frontier_essentialSpec_subset_katoSpec`, `frontier_weylSpec_subset_frontier_essentialSpec`, `frontier_spec_subset_approxPointSpec_inter_defectSpec`, `approxPointSpec_inter_defectSpec_subset_leftSpec`, `approxPointSpec_inter_defectSpec_subset_rightSpec`, `leftSpec_subset_spec`, `rightSpec_subset_spec` |
| Intro Equations (1)–(6) (`l. 298–316`) | `eq1_spec`, `eq2_essentialSpec`, `eq3_weylSpec`, `eq4_defectSpec`, `eq5_approxPointSpec`, `eq6_upperSemiWeylSpec` |
| Intro Equations (10)–(12) (`l. 342–385`) | `hasFillingInHole_spec`, `hasFillingInHole_essentialSpec`, `hasFillingInHole_weylSpec`, `hasFillingInHole_browderSpec`, `hasFillingInHole_drazinSpec`, `hasGeneralizedFillingInHole_approxPointSpec`, `hasGeneralizedFillingInHole_upperSemiFredholmSpec`, `hasGeneralizedFillingInHole_lowerSemiFredholmSpec`, `hasGeneralizedFillingInHole_upperSemiBrowderSpec`, `hasGeneralizedFillingInHole_lowerSemiBrowderSpec`, `hasConvexFillingInHole_semiRegularSpec` |

### Section 2: Preliminary Lemmas

| Source item (`main.tex`) | Lean declaration(s) |
|:--- |:--- |
| Lemma 2.1 (`l. 408–413`) | `lemma2_1_tfae`, `isDrazinInvertible_precomp_iff`, `drazinSpec_precomp` |
| Lemma 2.2 (`l. 416–420`) | `lemma2_2`, `lemma2_2_exists`, `hasFiniteDescent_upperTriangularBlock`, `hasFiniteAscent_upperTriangularBlock` |
| Lemma 2.3 (`l. 424–430`) | `lemma2_3_i_iff_ii`, `lemma2_3_i_iff_ii_smul_sub`, `isDrazinInvertible_of_hasSVEPAt_of_hasFiniteDescent`, `lemma2_3_tfae`, `lemma2_3_hasSVEPAt_iff_isolated`, `lemma2_3_erratum_counterexample` |
| Lemma 2.4(i)–(v) (`l. 432–439`) | `lemma2_4_i`, `lemma2_4_ii`, `lemma2_4_iii`, `lemma2_4_iv`, `lemma2_4_v` |
| Lemma 2.5 (`l. 441–444`) | `lemma2_5_ascent`, `lemma2_5_descent`, `ascent_left_le_upperTriangularBlock`, `descent_right_le_upperTriangularBlock` |
| Lemma 2.6(i)–(iv) (`l. 448–578`) | `lemma2_6_i`, `lemma2_6_ii`, `lemma2_6_iii`, `lemma2_6_iv` |
| Lemma 2.7(i)–(xii) [labeled `(i)`–`(vvii)` in TeX] (`l. 586–623`) | `lemma2_7_i`, `lemma2_7_ii`, `lemma2_7_iii`, `lemma2_7_iv`, `lemma2_7_v`, `lemma2_7_vi`, `lemma2_7_vii`, `lemma2_7_viii`, `lemma2_7_ix`, `lemma2_7_x`, `lemma2_7_xi`, `lemma2_7_xii` |
| Lemma 2.8(i)–(iv) (`l. 625–630`) | `lemma2_8_i`, `lemma2_8_ii`, `lemma2_8_iii`, `lemma2_8_iv` |
| Lemma 2.9(i)–(ii) (`l. 632–637`) | `lemma2_9_i`, `lemma2_9_i_sub`, `lemma2_9_ii`, `lemma2_9_ii_sub` |
| Lemma 2.10 (`l. 639–642`) | `lemma2_10`, `lemma2_10_sub`, `hasSVEPAt_of_nhds_not_hasEigenvalue_of_hasFiniteDescent` |

### Section 3: Main Spectral Decomposition Results

| Source item (`main.tex`) | Lean declaration(s) |
|:--- |:--- |
| Theorem 3.1 (`l. 658–659`) | `theorem3_1` ($\sigma_D(M_C) \cup (S(A^*) \cap S(B)) = \sigma_D(A) \cup \sigma_D(B)$) |
| Theorem 3.2 (`l. 689–690`) | `theorem3_2` ($\sigma_b(M_C) \cup (S(A^*) \cap S(B)) = \sigma_b(A) \cup \sigma_b(B)$) |
| Theorem 3.3 (`l. 718–722`) | `theorem3_3`, `theorem3_3_descentSpec`, `theorem3_3_rightSpec`, `theorem3_3_rightSemiBrowderSpec`, `theorem3_3_lowerSemiBrowderSpec`, `theorem3_3_rightSemiFredholmSpec`, `theorem3_3_lowerSemiFredholmSpec` |
| Theorem 3.4 (`l. 796–800`) | `theorem3_4`, `theorem3_4_leftSpec`, `theorem3_4_leftSemiBrowderSpec`, `theorem3_4_upperSemiBrowderSpec`, `theorem3_4_leftSemiFredholmSpec`, `theorem3_4_upperSemiFredholmSpec` |
| Theorem 3.5 (`l. 802–804`) | `theorem3_5` |
| Theorem 3.6 (`l. 846–848`) | `theorem3_6`, `theorem3_6_lowerSemiWeylSpec`, `theorem3_6_rightSemiWeylSpec` |
| Theorem 3.7 (`l. 850–855`) | `theorem3_7_eq8`, `theorem3_7_eq9`, `theorem3_7_katoSpec_eq8`, `theorem3_7_katoSpec_eq9`, `theorem3_7_thirdKatoSpec_eq8`, `theorem3_7_thirdKatoSpec_eq9`, `theorem3_7_sf0Spec_eq8`, `theorem3_7_sf0Spec_eq9`, `theorem3_7_lrSpec_eq8`, `theorem3_7_lrSpec_eq9` |

*(Open Question 3.8 at `main.tex:896` asks whether other spectra of $M_C$ admit equations of the form (1)–(9); Example 5.2 resolves the $\sigma_{asc}$ case negatively.)*

### Section 4: Filling-in-Hole Properties and Polynomially Convex Hulls

| Source item (`main.tex`) | Lean declaration(s) |
|:--- |:--- |
| Polynomially convex hull $\eta(K)$ & holes (`l. 344–347, 372–385, 906–911`) | `holes`, `IsUnionOfHoles`, `fillingDefect`, `HasFillingInHole`, `HasGeneralizedFillingInHole`, `HasConvexFillingInHole`, `polynomialHull_eq_filledHull` |
| Theorem 4.1 (`l. 918–942`) | `theorem4_1`, `theorem4_1_i`, `theorem4_1_ii`, `theorem4_1_tfae` |
| Proposition 4.2(i)–(iii) (`l. 1010–1071`) | `proposition4_2_i`, `proposition4_2_ii`, `proposition4_2_iii`, `frontier_spec_subset_semiRegularSpec`, `frontier_browderSpec_subset_katoSpec`, `frontier_drazinSpec_subset_descentSpec`, `leftDrazinSpec_eq_rightDrazinSpec_precomp` |
| Theorem 4.3 (`l. 1080–1105`) | `theorem4_3_i`, `theorem4_3_ii`, `theorem4_3_iii_erratum_counterexample`, `theorem4_3_iii_repaired` |
| Theorem 4.4 (`l. 1167–1183`) | `theorem4_4_i`, `theorem4_4_ii_erratum_counterexample`, `theorem4_4_ii_repaired` |
| Theorem 4.5 (`l. 1187–1191`) | `theorem4_5` |

*(Open Question 4.6 at `main.tex:1207` asks whether other spectra of $M_C$ have the filling-in-hole properties.)*

### Section 5: Counterexamples and Sharpness Results

| Source item (`main.tex`) | Lean declaration(s) |
|:--- |:--- |
| Example 5.1 (`l. 1232–1276`) | `example5_1_left`, `example5_1_right` (plus `intro_eq9_erratum_counterexample` for `l. 336–338`) |
| Example 5.2 (`l. 1283–1296`) | `example5_2` |
| Example 5.3 (`l. 1314–1322`) | `example5_3` |
| Example 5.4 (`l. 1330–1358`) | `example5_4_i_erratum_counterexample`, `example5_4_i_repaired`, `example5_4_ii`, `example5_4_ii_leftShift` |
| Example 5.5 (`l. 1369–1381`) | `example5_5` |
| Example 5.6(i)–(iii) (`l. 1390–1433`) | `example5_6_i` (`0 < n`), `example5_6_i_zero_dim_erratum` (`n = 0`), `example5_6_ii`, `example5_6_iii` |
| Example 5.7(i)–(v) (`l. 1441–1484`) | `example5_7_i`, `example5_7_ii`, `example5_7_iii`, `example5_7_iv`, `example5_7_v` |
| Hull inclusion chain (`l. 1488–1491`) | `acc_spec_subset_drazinSpec`, `spec_browder_drazin_acc_hull_chain` |
| Example 5.8 (`l. 1498–1512`) | `example5_8_A_spectra`, `example5_8_T_spectra`, `example5_8_T_hulls`, `example5_8` (`0 < n`) |
| Example 5.9 (`l. 1522–1531`) | `example5_9_rightDrazin`, `example5_9_leftDrazin` |
| Example 5.10 & Eq. (14) (`l. 1535–1581`) | `pointSpec`, `example5_10_i`, `example5_10_ii`, `example5_10_iii`, `example5_10` |

## Formalization Context

- **Tacit positive dimension (`0 < n`)**: Examples 5.6(i) and 5.8 let $X_n$ be an $n$-dimensional complex Hilbert space (`EuclideanSpace ℂ (Fin n)`) so that $0 \in \sigma(0_{X_n})$; in Lean, $\mathbb{N}$ includes $0$, where $X_0$ is trivial and $\sigma(0_{X_0}) = \emptyset$ (documented explicitly in `example5_6_i_zero_dim_erratum`), so `example5_6_i` and `example5_8` take `(hn : 0 < n)`.
- **Proof of Theorem 3.1 (`main.tex:664`)**: The source proof briefly writes $S(T) \subseteq \mathrm{int}(\sigma(T)) \subseteq \sigma_D(T)$; while $S(T) \subseteq \mathrm{int}(\sigma(T))$ need not hold at boundary points (`not_svepSet_lpLeftShift_subset_interior_spec`), $S(T) \subseteq \sigma_D(T)$ holds unconditionally on every complex Banach space (`svepSet_subset_drazinSpec`), so `theorem3_1` holds without change.
- **Compiled formalization notes**: Six compiled statement discrepancies in `main.tex` are documented with counterexamples and adjusted formulations in `## Formalization Notes`.
