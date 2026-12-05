# Poisson Structures Compatible with the Cluster Algebra Structure in Grassmannians (`arXiv:0909.0361v1`)

Lean 4 formalization of:

> Michael Gekhtman, Michael Shapiro, Alexander Stolin, and Alek Vainshtein,
> *Poisson structures compatible with the cluster algebra structure in Grassmannians*,
> `arXiv:0909.0361` (`arXiv:0909.0361v1`), *Lett. Math. Phys.* **100** (2012), 139–150 (`poisongrass2.tex`).

## Source & Attribution

- **Title**: *Poisson structures compatible with the cluster algebra structure in Grassmannians*
- **Author(s)**: Michael Gekhtman, Michael Shapiro, Alexander Stolin, Alek Vainshtein
- **Copyright**: Copyright © 2009 Michael Gekhtman, Michael Shapiro, Alexander Stolin, Alek Vainshtein (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0909.0361 (`arXiv:0909.0361`, `arXiv:0909.0361v1`); DOI: https://doi.org/10.1007/s11005-012-0547-8; Lett. Math. Phys., (2012) 100, 139--150
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, and theorems in `poisongrass2.tex` (Sections 1–4, based on `arXiv:0909.0361v1`) are formalized in `namespace Papers.arxiv_0909_0361` and verified strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no additional axioms.

The formalization is stated over canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`TauCeti.ExchangeMatrix`, `TauCeti.SpecialLinear.coordinateHopfAlgebra`, `LieAlgebra.SpecialLinear.sl`, `Grassmannian`, `Matrix.pluckerMinor`, `LinearMap.IsPoissonBracket`, `LinearMap.IsPoissonHopfAlgebra`, `MvPolynomial.polyBiderivation`, and localization/quotient/product Poisson structures) and works uniformly over any characteristic-zero field `K` (`Type u`, `[Field K]`, `[CharZero K]`), with algebraic coordinate constructions developed over arbitrary commutative rings where applicable.

Four statement discrepancies in the compiled preprint (coefficient ring $\mathbb{Z}$ vs. $K$ in log-canonical compatibility, $U V U^{-1}$ vs. $U V U^T$ in the frozen $\tau$-block, pure-toric compatible brackets missing from the unrestricted scalar-multiple wording when $2 \le k \le n - 2$, and the sign of Eq. (4.1) relative to Eq. (3.6)) are documented with compiling counterexamples and sharp repaired theorems in [Formalization Notes](#formalization-notes).

## Module Map

Root re-export module: [Papers/arxiv-0909.0361.lean](Papers/arxiv_0909_0361/) (`Papers.arxiv_0909_0361`).

| Module | Topic | Source Section |
| :--- | :--- | :--- |
| [ClusterLogCanonical.lean](Papers/arxiv_0909_0361/ClusterLogCanonical.lean) | Geometric-type seeds, mutations, ambient rational field, log-canonical compatibility | Section 2.1 |
| [ClusterPoisson.lean](Papers/arxiv_0909_0361/ClusterPoisson.lean) | $\tau$-clusters, matrix irreducibility, Theorem 2.1 | Section 2.1 |
| [ToricCompatibility.lean](Papers/arxiv_0909_0361/ToricCompatibility.lean) | Toric coactions, $\widetilde{B}C = 0$, Proposition 2.2 ($Z = Z_0 + U V U^T$), sharp classification | Section 2.2 |
| [ClassicalRMatrix.lean](Papers/arxiv_0909_0361/ClassicalRMatrix.lean) | Classical $R$-matrices, MCYBE, trace form, triangular decomposition, $R_0$ on $\mathfrak{sl}_n$ | Section 3 |
| [CartanRMatrix.lean](Papers/arxiv_0909_0361/CartanRMatrix.lean) | Zero-row-sum skew Cartan matrices $S$, $R_S = R_0 + S\pi_0$, MCYBE | Section 3 |
| [SklyaninBracket.lean](Papers/arxiv_0909_0361/SklyaninBracket.lean) | Left/right gradients, Sklyanin brackets (3.3)–(3.4), (3.6), (3.8), $\det X$ Casimir, Poisson-Hopf structure | Section 3 |
| [CartanTorusAction.lean](Papers/arxiv_0909_0361/CartanTorusAction.lean) | Cartan torus $\mathcal{H} \subseteq \mathrm{SL}_n$, bracket (3.9), Lemma 3.1 $(D_1, X, D_2) \mapsto D_1 X D_2$ | Section 3 |
| [GrassmannianSeedMinors.lean](Papers/arxiv_0909_0361/GrassmannianSeedMinors.lean) | Open cell $G_k^0(n)$, index sets $I_{ij}$, Plücker variables, contiguous solid boundary minors | Section 4.1–4.2 |
| [GrassmannianSeedField.lean](Papers/arxiv_0909_0361/GrassmannianSeedField.lean) | Laplace inversion recursion and birational cluster field equivalence $K(G_k(n)) \simeq_K K(\mathbf{x})$ | Section 4.2 |
| [GrassmannianGridQuiver.lean](Papers/arxiv_0909_0361/GrassmannianGridQuiver.lean) | Grid quiver $\Gamma(\widetilde{B})$, `TauCeti.ExchangeMatrix`, $\tau$-formulas (4.4), row rank & connectivity | Section 4.2 |
| [GrassmannianTorusInvariance.lean](Papers/arxiv_0909_0361/GrassmannianTorusInvariance.lean) | Torus weights $C$ and $C_{\mathrm{red}}$, $\widetilde{B}C = 0$, Lemma 4.2, full column rank $n - 1$ | Section 4.2 |
| [GrassmannianParabolic.lean](Papers/arxiv_0909_0361/GrassmannianParabolic.lean) | Parabolic subgroup $\mathcal{P}_k \le \mathrm{SL}_n$, $\mathcal{P}_k \backslash \mathrm{SL}_n \simeq G_k(n)$, Poisson ideal | Section 4.1 |
| [GrassmannianPluckerAtlas.lean](Papers/arxiv_0909_0361/GrassmannianPluckerAtlas.lean) | Plücker chart localizations, regular chart brackets, overlap gluing on $U_I \cap U_J$ | Section 4.1 |
| [GrassmannianClusterCompat.lean](Papers/arxiv_0909_0361/GrassmannianClusterCompat.lean) | Weak separation of $I_{ij}$, log-canonicity of $\{\cdot, \cdot\}_0^{Gr}$, $\widetilde{B}\Omega_0 = [-I \mid 0]$ | Section 4.1–4.2 |
| [GrassmannianHomogeneous.lean](Papers/arxiv_0909_0361/GrassmannianHomogeneous.lean) | Brackets $\{\cdot, \cdot\}_{c, S}^{Gr}$ and Proposition 4.1(i) ($(X, D) \mapsto XD$) | Section 4.1 |
| [GrassmannianChartAction.lean](Papers/arxiv_0909_0361/GrassmannianChartAction.lean) | Right $\mathrm{SL}_n$-action on all Plücker charts and Proposition 4.1(ii) | Section 4.1 |
| [GrassmannianFiveFactor.lean](Papers/arxiv_0909_0361/GrassmannianFiveFactor.lean) | Five-factor factorization $(X, D_1, D_2, A, D_3) \mapsto X D_1 D_2 A D_3$ | Section 4.1 |
| [GrassmannianDrinfeldUniqueness.lean](Papers/arxiv_0909_0361/GrassmannianDrinfeldUniqueness.lean) | Drinfeld uniqueness for Poisson homogeneous structures on $G_k(n)$ and Eq. (4.1) analysis | Section 4.1–4.2 |
| [GrassmannianToricBridge.lean](Papers/arxiv_0909_0361/GrassmannianToricBridge.lean) | Bridge from $\{\cdot, \cdot\}_{c, S}^{Gr}$ to `toricDeformedBracket` on `GrassmannianRatField` | Section 4.2 |
| [MainTheorem.lean](Papers/arxiv_0909_0361/MainTheorem.lean) | Theorems 4.3 and 1.1, boundary/general sharp versions, $G_2(4)$ joint witness and counterexample | Sections 1 & 4.2 |

## Source Correspondence

| Preprint Result (`poisongrass2.tex`) | Primary Lean Declarations (`Papers.arxiv_0909_0361`) |
| :--- | :--- |
| Section 2.1, $\tau$-cluster nondegeneracy (Eq. (2.1), `[GSV1, Lemma 1.1]`) | `tauExponentMatrix`, `tauCluster`, `det_tauExponentMatrix_default_ne_zero`, `exists_tauDiag_det_ne_zero` |
| Section 2.1, Theorem 2.1 | `isClusterCompatible_iff_tauSubmatrix_smul`, `isClusterCompatible_mapAlgEquiv_iff_tauSubmatrix_smul` |
| Section 2.2, toric extension (Eq. (2.2)) & `[GSV1, Lemma 2.3]` | `extendsToToricClusterAction_iff_mul_eq_zero`, `tauCluster_toricActCluster_row_eq_iff`, `kernel_extMatrixOfExchange_iff_exists_inv_submatrix_mul` |
| Section 2.2, Proposition 2.2 | `isPoissonAlgHom_toricCoactionPoly`, `isClusterCompatible_toricDeformedBracket`, `tauMatrix_toricDeformed_submatrix_frozen`, `isClusterCompatible_iff_exists_smul_add_toric`, `exists_smul_toricDeformedBracket_iff` |
| Section 3, Eq. (3.1) MCYBE, Eq. (3.5) $R_0$, & Eq. (3.7) $R_S = R_0 + S\pi_0$ | `IsScaledClassicalRMatrix`, `IsClassicalRMatrix`, `CartanSkewMatrix`, `bdTrivialRMatrix`, `scaledBdRMatrix`, `isClassicalRMatrix_bdTrivialRMatrix`, `isScaledClassicalRMatrix_scaledBdRMatrix` |
| Section 3, Eqs. (3.2)–(3.4), (3.6), (3.8), (3.9) | `sklyaninPolyBracket_eq_formula`, `slStdSklyaninBracket_entry`, `slSklyaninBracket_entry`, `isPoissonHopfAlgebra_slSklyaninBracket`, `cartanTorusBracket_diagCoord` |
| Section 3, Lemma 3.1 | `doubleTorusActionAlgHom`, `doubleTorusActionAlgHom_injective`, `isPoissonAlgHom_doubleTorusAction`, `isPoissonAlgHom_doubleTorusAction_one` |
| Section 4.1, $\mathcal{P}_k \backslash \mathrm{SL}_n \simeq G_k(n)$, Eq. (4.1), & Proposition 4.1(i)–(ii) | `parabolicQuotientEquivGrassmannian`, `isPoissonAlgHom_parabolicQuotient`, `isPoissonAlgHom_openCellTorusCoaction`, `eq_grassmannianScaledPolyBracket_of_isPoissonAlgHom`, `isPoissonAlgHom_chartActionAlgHom`, `fiveFactorPullback_eq_fiveFactorReduction` |
| Section 4.2, Eqs. (4.2)–(4.4), Figure 1, & `[GSV3, Theorem 5.4]` | `grassmannianClusterIndexSet`, `initClusterPoly_eq_sign_mul_solidBoundaryMinor`, `grassmannianClusterFieldEquiv`, `adjoin_initClusterPoly_eq_top`, `grassmannianTauCetiExchange`, `grassmannianTauRat_eq_ratio`, `grassmannianStdPolyBracket_initClusterPoly`, `grassmannianExchangeMatrix_mul_stdClusterOmega` |
| Section 4.2, Lemma 4.2 | `prod_grassmannianClusterIndexSet_eq`, `grassmannianTau_torusWeight_eq_zero`, `grassmannianTauEval_mul_diagonal`, `linearIndependent_cols_reducedTorusWeightMatrix` |
| Section 4.2, Theorem 4.3 & Section 1, Theorem 1.1 | `stdGrassmannianSeed`, `isPoissonHomogeneousRat_iff_eq`, `isClusterCompatible_stdGrassmannianSeed_iff`, `isClusterCompatible_grassmannianRatBracket`, `isClusterCompatible_iff_exists_poissonHomogeneous`, `isClusterCompatible_iff_exists_poissonHomogeneous_one_of_isEmpty`, `isClusterCompatible_iff_smul_grassmannianRatBracket`, `exists_nonzero_smul_poissonHomogeneous_one_iff`, `g24_joint_nonvacuity_witness` |

## Verification

Build the full paper target and check its axiom dependencies with:

```bash
lake build
lake exe axioms --module 'Papers.arxiv_0909_0361'
```

## Formalization Notes

These notes record four mathematical discrepancies identified during formalization of the compiled source (`poisongrass2.tex`, `arXiv:0909.0361v1`) under the paper's standing assumptions, together with compiling Lean counterexamples on canonical carriers and the sharp repaired statements proved in `Papers.arxiv_0909_0361`.

---

### 1. Ground-Field vs. Integer Entries in Log-Canonical Compatibility

- **Compiled source location**: `arXiv:0909.0361v1`, Section 2 (`poisongrass2.tex`, line 349).
- **Printed claim**: Defines a Poisson bracket on the ambient rational function field $\mathfrak{F}$ to be compatible with the cluster algebra $\mathcal{A}$ if $\{x_i, x_j\} = \omega_{ij} x_i x_j$ where $\omega_{ij} \in \mathbb{Z}$ for all extended clusters $\widetilde{\mathbf{x}}$.
- **Discrepancy**: Theorem 2.1 (line 380: proportionality by a scalar), Proposition 2.2 (lines 401–412: arbitrary skew-symmetric matrices $V$ and scalar multiples), and Section 4 (Eq. (4.1), line 631: $\pm \tfrac{1}{2}$ entries on $G_k(n)$) require $\omega_{ij}$ to belong to the ground field $K$ (consistent with `[GSV1, Def. 1.2]`), rather than $\mathbb{Z}$.
- **Counterexample (`ClusterLogCanonical.lean`)**: `Papers.arxiv_0909_0361.exists_halfInt_isClusterCompatible_notMem_intCast` exhibits a mutating rank-1 seed over $\mathbb{Q}$ (`n = 1` mutable, `m = 1` frozen, `b_{01} = 1`) and a cluster-compatible Poisson bracket `B` whose initial coefficient matrix has $\omega_{01} = \tfrac{1}{2} \notin \mathbb{Z}$.
- **Formalized statement**: `IsLogCanonicalOn` and `IsClusterCompatible` take $\Omega \in M_{I \times I}(K)$ over the ground field/ring $K$.

---

### 2. Frozen $\tau$-Block Formula Under Toric Deformation (`U V U^T` vs. `U V U⁻¹`)

- **Compiled source location**: `arXiv:0909.0361v1`, Section 2, Proof of Proposition 2.2 (`poisongrass2.tex`, line 436).
- **Printed claim**: After expressing $\Omega_V^\tau = B_\varkappa (\Omega^{\widetilde{\mathbf{x}}} + C V C^T) B_\varkappa^T$ with $C = B_\varkappa^{-1}([n+m], [n+1, n+m]) U$, the frozen $\tau$-block is written as $Z = Z_0 + U V U^{-1}$.
- **Discrepancy**: Congruence by $B_\varkappa$ multiplies on the right by $B_\varkappa^T$, giving $B_\varkappa C V C^T B_\varkappa^T = \binom{0}{U} V \binom{0}{U}^T$ and therefore $Z = Z_0 + U V U^T$. When $U$ is not orthogonal, $U V U^{-1}$ need not even be skew-symmetric or equal to $U V U^T$.
- **Counterexample (`ToricCompatibility.lean`)**: `Papers.arxiv_0909_0361.exists_toricBlock_inv_ne_transpose` constructs $2 \times 2$ matrices $Z_0, U, V$ over $\mathbb{Q}$ with $Z_0^T = -Z_0$, $V^T = -V$, and $\det U \in \mathbb{Q}^\times$ such that $(U V U^{-1})^T \ne -(U V U^{-1})$ and $Z_0 + U V U^{-1} \ne Z_0 + U V U^T$.
- **Formalized statement**: `tauMatrix_toricDeformed_submatrix_frozen` proves the exact congruence identity $Z = Z_0 + U V U^T$, which yields arbitrary skew-symmetric $Z$ by choosing $V = U^{-1}(Z - Z_0)(U^{-1})^T$.

---

### 3. Pure-Toric Compatible Brackets Excluded by the Unrestricted Scalar-Multiple Wording

- **Compiled source location**: `arXiv:0909.0361v1`, Section 1, Theorem 1.1 (`poisongrass2.tex`, lines 244–245); Section 2, Proposition 2.2 (lines 411–412 and 440–442); Section 4.2, Theorem 4.3 (lines 783–786).
- **Printed claim**: Every Poisson bracket compatible with $\mathcal{A}$ (resp. $\mathcal{A}_{G_k^0(n)}$) is stated without side condition to be a scalar multiple of $\{\cdot, \cdot\}_V^\mathcal{A}$ (resp. Poisson homogeneous with respect to $R_S = R_0 + S\pi_0$).
- **Discrepancy**: In Theorem 2.1, the proportionality constant $\lambda$ in $\Omega^\tau([n],[n+m]) = \lambda \widetilde{B}$ may vanish ($\lambda = 0$). Whenever there is at least one mutable variable ($n \ge 1$; for $G_k(n)$ this is $2 \le k \le n - 2$) and at least two frozen variables ($m \ge 2$; on $G_k(n)$, $n - 1 \ge 2$), choosing $\lambda = 0$ and a nonzero skew-symmetric frozen $\tau$-block $Z \ne 0$ gives a **nonzero** compatible pure-toric bracket with vanishing mutable $\tau$-block. Every nonzero scalar multiple $r \{\cdot, \cdot\}_V^\mathcal{A}$ (when $\Omega_0$ has mutable $\tau$-row $\lambda_0 \widetilde{B}$ with $\lambda_0 \ne 0$) or $r \{\cdot, \cdot\}_S^{Gr}$ has nonzero mutable $\tau$-block ($r \lambda_0 \widetilde{B} \ne 0$), while $r = 0$ gives the zero bracket. On $G_k(n)$, these omitted brackets correspond to $c = 0, S \ne 0$: they are Poisson homogeneous with respect to the degenerate $R$-matrix $S\pi_0$ rather than $R_S = R_0 + S\pi_0$. (In the boundary cases $k = 1$ or $k = n - 1$, where the mutable index set is empty, every compatible bracket already equals $\{\cdot, \cdot\}_S^{Gr}$ with $c = 1$.)
- **Counterexamples (`ToricCompatibility.lean`, `MainTheorem.lean`)**:
  - `Papers.arxiv_0909_0361.exists_compatible_not_smul_toricDeformedBracket` constructs a seed (`n = 1` mutable, `m = 2` frozen) satisfying all hypotheses of Theorem 2.1 / Proposition 2.2 together with a nonzero compatible bracket `B_pure` equal to no `c • toricDeformedBracket Ω₀ hΩ₀ C V hV`.
  - `Papers.arxiv_0909_0361.g24_pureToric_counterexample` constructs an explicit nonzero pure-toric Poisson bracket `B_pure` on `GrassmannianRatField K 2 4` ($G_2(4)$ over any characteristic-zero field `K`) compatible with `stdGrassmannianSeed` that equals no `c • grassmannianRatBracket S` and has no nonzero scalar multiple `r • B_pure` satisfying `IsPoissonHomogeneousRat _ 1 S`.
- **Formalized sharp statements**:
  - Cluster level (`ToricCompatibility.lean`): `isClusterCompatible_iff_exists_smul_add_toric` (complete parametrization $c \Omega_0 + C V C^T$ for $c \in K$), `exists_smul_toricDeformedBracket_iff` (scalar-multiple iff `B = 0` or nonzero mutable $\tau$-block), and `exists_smul_toricDeformedBracket_of_isEmpty`.
  - Grassmannian level (`MainTheorem.lean`): `isClusterCompatible_stdGrassmannianSeed_iff` and `isClusterCompatible_iff_exists_poissonHomogeneous` (complete equivalence with Poisson homogeneity wrt $c R_0 + S \pi_0$), `isClusterCompatible_iff_exists_poissonHomogeneous_one_of_isEmpty` ($k = 1$ or $k = n - 1$), `isClusterCompatible_iff_smul_grassmannianRatBracket`, and `exists_nonzero_smul_poissonHomogeneous_one_iff` ($2 \le k \le n - 2$).

---

### 4. Sign Convention Between Eq. (3.6) and Eq. (4.1)

- **Compiled source location**: `arXiv:0909.0361v1`, Section 4.1, Eq. (4.1) (`poisongrass2.tex`, lines 630–633) compared against Section 3, Eq. (3.6) (lines 530–533) and Eq. (3.8) (lines 554–559).
- **Printed claim**: Eq. (4.1) writes
  $$\{y_{ij}, y_{\alpha\beta}\}_0^{Gr} = \frac{\mathrm{sign}(\alpha - i) - \mathrm{sign}(\beta - j)}{2} y_{i\beta} y_{\alpha j},$$
  whereas Section 3 writes $\{x_{ij}, x_{i'j'}\}_{R_0} = \frac{1}{2}(\mathrm{sign}(i' - i) + \mathrm{sign}(j' - j)) x_{ij'} x_{i'j}$.
- **Discrepancy**: For the quotient $\mathcal{P}_k \backslash \mathrm{SL}_n$ parametrized by standard Plücker coordinates $[I_k \mid Y]$ ($y_{ij} = \Delta_{([k]\setminus\{i\})\cup\{j+k\}} / \Delta_{[k]}$) under the right $\mathrm{SL}_n$-action equipped with the Sklyanin bracket of Eq. (3.6) / Eq. (3.8), computing $\{\Delta_I, \Delta_J\}_{R_0}$ induces
  $$\{y_{ij}, y_{\alpha\beta}\}_0^{Gr} = \frac{\mathrm{sign}(\beta - j) - \mathrm{sign}(\alpha - i)}{2} y_{i\beta} y_{\alpha j},$$
  which is the negative of the expression printed in Eq. (4.1) (equivalently, the printed Eq. (4.1) corresponds to $-R_0$ rather than $+R_0$, whereas the $S$-deformation term in lines 669–677 already matches $+R_0 + S \pi_0$).
- **Counterexamples (`GrassmannianDrinfeldUniqueness.lean`)**: `Papers.arxiv_0909_0361.printedEq41Bracket` formalizes the literal formula printed in Eq. (4.1), `printedEq41Bracket_eq_neg` proves it equals `-grassmannianStdPolyBracket K k n`, and `not_isPoissonAlgHom_printedEq41_g13` (on $G_1(3)$ with $S = 0$) and `not_isPoissonAlgHom_printedEq41_g24` (on $G_2(4)$ for every $S$) prove that `printedEq41Bracket` fails to be Poisson homogeneous with respect to Eq. (3.6)/(3.8) under both `chartActionAlgHom` and `chartToSLCoord`.
- **Formalized statement**: `grassmannianStdPolyBracket`, `grassmannianScaledPolyBracket`, and `grassmannianChartBracket` use the quotient sign induced by Eqs. (3.6)–(3.8), verified by `isPoissonAlgHom_chartToSLCoord`, `isPoissonAlgHom_openCellTorusCoaction`, and `isPoissonAlgHom_chartActionAlgHom_std`.
