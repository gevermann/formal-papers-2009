# Erlangen Program at Large—2 1/2: Induced Representations and Hypercomplex Numbers

Lean 4 formalization of Vladimir V. Kisil's paper on $\mathrm{SL}_2(\mathbb{R})$ subgroup
geometries, geometric parabolic rotations and rebuilt dual-number linear algebra, hypercomplex
induced representations, and unified $\mathfrak{sl}_2$ ladder operators.

## Formalization Notes

The mathematical arguments of Vladimir V. Kisil, *Erlangen Program at Large—2 1/2: Induced
Representations and Hypercomplex Numbers* (`arXiv:0909.4464v6`, compiled from
`eph-wheel-mi.tex`, revision `1.56` of `2013-02-04`), hold cleanly
across Sections 1–9. During formalization on canonical `SL(2, ℝ)`, `ℍ`, `DualNumber ℝ`, and
`LieAlgebra.SpecialLinear.sl (Fin 2) R` carriers, six local sign, ideal-limit,
generator-normalization, and notation slips in displayed formulas were identified. Each item
below cites the exact compiled source location and numbering in `arXiv:0909.4464v6`, gives the
compiling counterexample on genuine carriers in `namespace Papers.arxiv_0909_4464`, and points to
the amended theorem proved under standard Lean axioms.

### 1. Section 5, Equation `(27)` (`eph-wheel-mi.tex`, lines 566–580)

- **Printed statement**:
  $$\frac{1}{2} \begin{pmatrix} 1 & -\mathrm{i} \\ -\mathrm{i} & 1 \end{pmatrix}
  \begin{pmatrix} \cos t & -\sin t \\ \sin t & \cos t \end{pmatrix}
  \begin{pmatrix} 1 & \mathrm{i} \\ \mathrm{i} & 1 \end{pmatrix}
  = \begin{pmatrix} e^{\mathrm{i} t} & 0 \\ 0 & e^{-\mathrm{i} t} \end{pmatrix}.$$
- **Note**: Section 2 defines the subgroup-$K$ element as
  $\mathrm{matK}(t) = \begin{pmatrix} \cos t & \sin t \\ -\sin t & \cos t \end{pmatrix}$, whereas
  Eq. `(27)` writes its transpose $\mathrm{matK}(-t)$ in the middle factor. Direct
  matrix multiplication on $\mathrm{matK}(-t)$ yields $\mathrm{diag}(e^{-\mathrm{i} t},
  e^{\mathrm{i} t})$, which differs from $\mathrm{diag}(e^{\mathrm{i} t}, e^{-\mathrm{i} t})$ at
  $t = \pi/2$.
- **Lean counterexample**: `Papers.arxiv_0909_4464.ellipticCayley_conj_printed` and
  `Papers.arxiv_0909_4464.exists_ellipticCayley_conj_printed_ne` (`ParabolicGeometry.lean`).
- **Formalized statement**: `Papers.arxiv_0909_4464.ellipticCayley_conj_matK` proves the stated
  right-hand side $\mathrm{diag}(e^{\mathrm{i} t}, e^{-\mathrm{i} t})$ for `matK t`.

### 2. Section 5, Example 5.2, Equation `(34)` (`eph-wheel-mi.tex`, lines 770–781)

- **Printed statement**: Under the lower-triangular $N'$-Cayley rotation, the ideal point
  $\varepsilon^{-1}$ maps to $\frac{1}{t} + \varepsilon\left(1 - \frac{1}{t^2}\right)$, described
  on lines 776–781 as obtained from the $N$-parabolic Möbius formula ($t + \varepsilon(t^2 - 1)$) via
  $t \mapsto t^{-1}$ and lying on the parabolic unit cycle $x^2 - y = 1$.
- **Note**: Substituting $t \mapsto t^{-1}$ into $t + \varepsilon(t^2 - 1)$ gives
  $\frac{1}{t} + \varepsilon\left(\frac{1}{t^2} - 1\right)$. With the printed sign
  $y = 1 - t^{-2}$ and $x = t^{-1}$, one has $x^2 - y = 2 t^{-2} - 1 \ne 1$ for $t \ne \pm 1$
  (e.g. $t = 1/2$).
- **Lean counterexample**: `Papers.arxiv_0909_4464.printed_parabolicMoebiusPrime_counterexample`
  (`ParabolicGeometry.lean`).
- **Formalized statement**: `Papers.arxiv_0909_4464.tendsto_parabolicRotNPrime_unitCycle` and
  `Papers.arxiv_0909_4464.parabolicUnitNPrime_unit_cycle` prove that the limit of
  `parabolicRotNPrime t` along $\frac{1}{y} + \varepsilon\left(\frac{1}{y^2} - 1\right)$ as
  $y \to 0$ ($y \ne 0$, $t \ne 0$) equals $\frac{1}{t} + \varepsilon\left(\frac{1}{t^2} - 1\right)$
  and satisfies $x^2 - y = 1$, unit $N'$-modulus, and $N'$-argument $t$.

### 3. Section 7, Proposition 7.3 ($N'$, `eph-wheel-mi.tex`, lines 1091–1098)

- **Printed statement**: *"($N'$) The zero vector is $(\infty, -1)$ and consequently the inverse of
  $(u, v)$ is $(u, -v - 2)$."*
- **Note**: Under the $N'$-modulus $|(u, v)|' = \frac{u^2}{v + 1}$, $(\infty, -1)$ corresponds to
  infinite modulus rather than zero modulus: for any family $z(t) = (u(t), v(t))$ with
  $|u(t)| \to +\infty$, $v(t) \to -1$, and $v(t) + 1 \ne 0$ eventually, $|z(t)|' =
  \frac{u(t)^2}{v(t) + 1}$ diverges in magnitude and $1 +_{N'} z(t)$ (where $1 = 1 + 0\varepsilon$)
  fails to converge to $1$. To represent the homogeneous polar zero $[0, 0]$ ($\arg' \to 0$ and
  $|\cdot|' \to 0$), $v(t) + 1$ must grow faster than $u(t)^2$, so $(u(t), v(t)) \to
  (\infty, +\infty)$ (for example $z(t) = (t, t^3 - 1)$ as $t \to +\infty$); the additive inverse
  formula $(u, -v - 2)$ itself holds unchanged.
- **Lean counterexample**: `Papers.arxiv_0909_4464.printed_parabolicZeroNPrime_disproof`
  (`ParabolicLinearAlgebra.lean`).
- **Formalized statement**: `Papers.arxiv_0909_4464.parabolicZeroNegNPrime_properties` proves that
  `parabolicNegNPrime w` $= (u, -v - 2)$ equals $(-1) \cdot_{N'} w$ and negates
  `toHomogPolarNPrime w`, while `parabolicIdealZeroNPrime t` $= (t, t^3 - 1)$ ($t \to +\infty$)
  satisfies $\arg' \to 0$, $|\cdot|' \to 0$, and $w +_{N'} z(t) \to w$.

### 4. Section 8, Example 8.1, Equations `(44)`–`(45)` (`eph-wheel-mi.tex`, lines 1371–1410)

- **Printed statement**: Substituting $\chi_k\begin{pmatrix} \cos t & \sin t \\ -\sin t & \cos t
  \end{pmatrix} = e^{-\mathrm{i} k t}$ and
  $r(g^{-1} * s(u, v)) = ((c u + d)^2 + (c v)^2)^{-1/2} \begin{pmatrix} c u + d & -c v \\ c v &
  c u + d \end{pmatrix}$ into Mackey's induced-representation formula ($[\rho_\chi(g) f](\omega) =
  \chi(r(g^{-1} * s(\omega))) f(g^{-1} \cdot \omega)$, line 414) is stated to give
  $$\rho_k(g) f(w) = \frac{|c w + d|^k}{(c w + d)^k} f\!\left(\frac{a w + b}{c w + d}\right).$$
- **Note**: Because the $(0, 1)$-entry of $r(g^{-1} * s(u, v))$ is $-c v$, writing
  $r(g^{-1} * s(u, v)) = \mathrm{matK}(t)$ has $\cos t - \mathrm{i} \sin t =
  \frac{c w + d}{|c w + d|}$, so evaluating $\chi_k(r(g^{-1} s(w))) = e^{-\mathrm{i} k t}$ directly
  yields $\frac{(c w + d)^k}{|c w + d|^k} = \left(\frac{|c w + d|}{c w + d}\right)^{-k}$, matching
  Eq. `(45)` with $-k$ in place of $k$ (or equivalently $\chi_k(r(g^{-1} s(w)))^{-1}$).
- **Lean counterexample**: `Papers.arxiv_0909_4464.charKHom_sl2RMapK_counterexample` ($k = 1$,
  $g = \mathrm{matK}(\pi/2) \in K$, $w = 2\mathrm{i} \in \mathbb{H}$;
  `InducedRepresentations.lean`).
- **Formalized statement**: `Papers.arxiv_0909_4464.coe_charKHom_sl2RMapK` and
  `Papers.arxiv_0909_4464.discreteIndRep_eq_charKHom_neg` prove the exact relation between
  `charKHom k`, `sl2RMapK`, and `discreteIndRep (-k)` for all $k \in \mathbb{Z}$, $g \in
  \mathrm{SL}_2(\mathbb{R})$, and $w \in \mathbb{H}$.

### 5. Section 8, Proposition 8.2 (`eph-wheel-mi.tex`, lines 1414–1428)

- **Printed statement**: On the upper half-plane $\mathbb{H}$, $f_k(w) = \frac{|w - \mathrm{i}|^k}
  {(w - \mathrm{i})^k}$ ($k \ge 2$) is an eigenvector of $\rho_k(h)$ (Eq. `(45)`) with
  eigenvalue $\chi_k(h)$ for all $h \in K$, and $\rho_k(s(z)) f_k(w)$ reproduces the Bergman kernel
  up to $\left|\frac{z - \mathrm{i}}{w - \mathrm{i}}\right|^k$.
- **Note**: Because $\mathrm{i} \in \mathbb{H}$, $w - \mathrm{i}$ vanishes inside the domain at
  $w = \mathrm{i}$ (giving diagonal zero at $w = z$ for $k \ge 1$), and at regular points such as
  $w = 2\mathrm{i} \in \mathbb{H}$ the printed function transforms under $h = \mathrm{matK}(t)$
  with phase $e^{\mathrm{i} k t} = \chi_{-k}(h)$ rather than $\chi_k(h) = e^{-\mathrm{i} k t}$.
  Using the conjugate factor $w + \mathrm{i}$ (which is nonvanishing on all of $\mathbb{H}$) gives
  $\rho_k(h) \tilde{f}_k = \chi_k(h) \tilde{f}_k$ and produces the holomorphic Bergman kernel
  $(w - \bar{z})^{-k}$ up to $|w - \bar{z}|^k$.
- **Lean counterexample**: `Papers.arxiv_0909_4464.discreteEigenPrinted_matK_counterexample`
  ($k = 3$, $t = \pi/2$, $w = 2\mathrm{i} \in \mathbb{H}$) and
  `Papers.arxiv_0909_4464.discreteIndRep_sl2Section_printed_diag_eq_zero`
  (`InducedRepresentations.lean`).
- **Formalized statement**: `Papers.arxiv_0909_4464.discreteIndRep_subgroupK_repaired`,
  `Papers.arxiv_0909_4464.discreteIndRep_sl2Section_repaired`,
  `Papers.arxiv_0909_4464.discreteIndRep_sl2Section_repaired_cauchy`, and
  `Papers.arxiv_0909_4464.differentiableOn_bergmanKernelFactor` prove the $K$-eigenvector law
  with eigenvalue $\chi_k(h)$ and the holomorphic Bergman / Cauchy coherent-state kernel formula on
  $\mathbb{H}$ for $\tilde{f}_k(w) = \frac{|w + \mathrm{i}|^k}{(w + \mathrm{i})^k}$.

### 6. Section 9, Example 9.3 & Proposition 9.5 (`eph-wheel-mi.tex`, lines 1676–1742)

- **Printed statements & notes**:
  1. *Example 9.3(2), line 1679*: writes the dual unit $\varepsilon$ ($\varepsilon^2 = 0$)
     instead of the split-complex unit $\epsilon$ ($\epsilon^2 = 1$) in the hyperbolic
     ladder operator $L_\pm^h = \pm \epsilon \tilde{A} + \tilde{Z}/2$ for eigenvalue
     $\lambda = \pm \epsilon$. Disproved over `DualNumber ℝ` in
     `Papers.arxiv_0909_4464.hyperbolic_dual_typo_disproof` and proved over
     `QuadraticAlgebra ℝ 1 0` in `lie_sl2GenB_hyperbolicSplitLadderPos` and
     `lie_sl2GenB_hyperbolicSplitLadderNeg` (`Sl2LadderSystems.lean`).
  2. *Example 9.3(3), lines 1685–1699*: line 1685 writes $X = -B + Z/2$ while the displayed linear
     system $b + 2 c = \lambda a$, $-a = \lambda b$, $\frac{a}{2} = \lambda c$ on lines 1689–1691
     and Proposition 9.5 on line 1721 correspond to $X = B - Z/2$ (disproved for $-B + Z/2$ at
     $(a, b, c, \lambda) = (\varepsilon, -1, 1/2, \varepsilon)$ in
     `Papers.arxiv_0909_4464.parabolic_negGen_sign_disproof`), and line 1699 prints
     $-\tilde{B} + \tilde{B}/2$ in place of $-\tilde{B} + \tilde{Z}/2$ in
     $L_\pm = \pm \varepsilon \tilde{A} - \tilde{B} + \tilde{Z}/2$ (disproved in
     `Papers.arxiv_0909_4464.parabolic_typo_B_half_disproof`). Amended in
     `parabolic_eigen_system_iff`, `lie_parabolic_parabolicLadderPos`, and
     `lie_parabolic_parabolicLadderNeg` (`Sl2LadderSystems.lean`).
  3. *Proposition 9.5, line 1721*: lists unnormalized $X = Z$ for the elliptic subgroup $K$. Since
     $\mathrm{ad}(Z)$ has eigenvalues $\pm 2\mathrm{i}$, no nonzero $L \in
     \mathfrak{sl}_2(\mathbb{C})$ satisfies $[Z, L] = \pm \mathrm{i} L$
     (`Papers.arxiv_0909_4464.no_unnormalized_elliptic_ladder`). Using the subgroup-$K$
     infinitesimal generator $X = \frac{1}{2} Z$ yields
     $[X, L_\pm] = \pm \mathrm{i} L_\pm$ and $[L_-, L_+] = 2\mathrm{i} X$ uniformly across all
     three geometries (`lie_caseGenX_unifiedLadderPos`, `lie_caseGenX_unifiedLadderNeg`,
     `lie_unifiedLadderNeg_unifiedLadderPos` in `LadderOperators.lean`).
  4. *Proposition 9.5, lines 1736–1737*: writes $Y = [A, X]$ and $X = [A, Y]$ for
     $L_\pm = \pm \iota \tilde{A} + \tilde{Y}$. Because $[X, \pm \iota A + Y] = \pm \iota [X, A] +
     [X, Y]$, the relation $[X, L_\pm] = \pm \iota L_\pm$ requires $Y = [X, A] = -[A, X]$ and
     $X = [Y, A] = -[A, Y]$ (`Papers.arxiv_0909_4464.lie_sl2GenA_sign_disproof` vs.
     `caseGenY_eq_lie_and_neg_lie` and `caseGenX_eq_lie_caseGenY_sl2GenA` in
     `LadderOperators.lean`).

## Source & Attribution

- **Title**: *Erlangen Program at Large-2.5: Induced Representations and Hypercomplex Numbers*
- **Author(s)**: Vladimir V. Kisil
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/0909.4464 (`arXiv:0909.4464v6`); DOI: https://doi.org/10.1007/s00006-012-0373-1; Adv. Appl. Clifford Algebras, 23(2013), no.2, pp.417-440
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, lemma, proposition, example, and theorem in Sections 1–9 of the
compiled source (`eph-wheel-mi.tex`, revision `1.56` of `2013-02-04`,
`arXiv:0909.4464v6`) is formalized inside `namespace Papers.arxiv_0909_4464` and verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No custom axioms, external
megatheorems, or unproved conjecture hypotheses are used.

Section 10 (*Conclusions*) consists of open research directions without formal claims, and the
optional Appendix (`parab-rotation.tex`) is a literate C++/GiNaC
program symbolically testing the parabolic and induced-representation identities that are proved in
full generality across Sections 3 and 5–8. Local sign, normalization, and notation slips in the
compiled source are documented with compiling counterexamples and sharp amended theorems in
`## Formalization Notes`.

## Mathematical Overview & Section-to-Module Mapping

All declarations live in `namespace Papers.arxiv_0909_4464` and state results directly on
canonical shared types (`SL(2, ℝ)`, `ℍ`, `ℂ`, `DualNumber ℝ`, `QuadraticAlgebra ℝ σ 0`,
`MeasureTheory.Measure`, and `LieAlgebra.SpecialLinear.sl (Fin 2) R`).

| Paper section | Lean module | Principal formalized results |
|:--- |:--- |:--- |
| Shared definitions (Secs. 2–9) | `Papers/arxiv_0909_4464/Defs.lean` | Subgroups $A, N, K, A', N' \le \mathrm{SL}_2(\mathbb{R})$, Mackey coset section `sectionRMap` and `mackeyIndRep`, `sl2Section`, `sl2BruteAct`, `hypercomplexMoebius` on `QuadraticAlgebra ℝ σ 0`, Cayley matrices, `cosp`/`sinp`, `parabolicRotN`/`parabolicRotNPrime`, parabolic moduli/arguments/products/additions, `HomogPolar`, `discreteIndRep`, `dualHalfPlaneMeasure`, `parabolic{Complex,Alg,Geom}IndRep`, and $\mathfrak{sl}_2$ generators `sl2Gen{A,B,Z}` |
| Sec. 2: $\mathrm{SL}_2(\mathbb{R})$ and its subgroups | `Papers/arxiv_0909_4464/Subgroups.lean` | Explicit and subgroup Iwasawa decompositions (`iwasawa_param_exists`, `iwasawa_param_unique`, `iwasawa_subgroup_existsUnique`), Lemma 2.2 traceless matrix squares and Taylor exponentials (`traceless_sq_eq_neg_det_smul`, `exp_smul_traceless_{neg_sq,zero,pos_sq}`), Proposition 2.1 classification of nontrivial continuous one-parameter subgroups up to $\mathrm{SL}_2(\mathbb{R})$-conjugacy (`oneParameterSubgroup_conj_classification`), pairwise non-conjugacy of $A, N, K$, and conjugacies $A \sim A'$ and $N \sim N'$ |
| Secs. 3–4: $\mathrm{SL}_2(\mathbb{R})$ actions & algebraic characters | `Papers/arxiv_0909_4464/HypercomplexActions.lean` | Section decomposition `existsUnique_section_decomp`, Mackey cocycle `sectionRMap_cocycle` and `mackeyIndRep_mul`, Propositions 3.1 & 3.2 coordinate and hypercomplex Möbius actions (`sl2Section_act_subgroup{K,NPrime,APrime}`, `{re,im}_hypercomplexMoebius`, `hypercomplexMoebius_mul`), and Proposition 4.1 correspondence table (`hypercomplex_generator_sq`, Euler formulas, moduli, `arctan`/`artanh` arguments, character group isomorphisms for $K, N, A'$, Galilean shear, and `dualNumber_polar_yaglom`) |
| Secs. 5, 6 & 7.1: Parabolic wheel, rebuilt products & tropical algebra | `Papers/arxiv_0909_4464/ParabolicGeometry.lean` | Cayley conjugations (`ellipticCayley_conj_matK`, `hyperbolicCayley_conj_matAPrime`, `parabolicCayley_conj_mat{N,NPrime}`), Example 5.2 geometric rotations, parabolic Pythagoras `sinp_sq_add_cosp`, ideal-point limit `tendsto_parabolicRotNPrime_unitCycle`, Proposition 6.4 (`parabolic{Mod,Arg}{N,NPrime}_rot`), Propositions 6.8 & 6.9 (`parabolicMul{N,NPrime}_unique`, commutativity, associativity, `parabolicMul{N,NPrime}_rot_conj`), scalar multiplication, and §7.1 tropical `min`/`max` distributivity and rotational invariance |
| Sec. 7.2: Homogeneous polar coordinates & exotic addition | `Papers/arxiv_0909_4464/ParabolicLinearAlgebra.lean` | Commutative $\mathbb{R}$-algebra structure on `HomogPolar` and isomorphism `homogPolarAlgEquivDual : HomogPolar ≃ₐ[ℝ] DualNumber ℝ`, intertwining of `parabolicRot{N,NPrime}` and `parabolicMul{N,NPrime}`, and Propositions 7.2 & 7.3 commutativity, associativity, product/scalar distributivity, rotational invariance, zero, and additive inverses for `parabolicAdd{N,NPrime}` |
| Sec. 8: Discrete-series & $N'$-induced representations | `Papers/arxiv_0909_4464/InducedRepresentations.lean` | Example 8.1 $K$-characters `charKHom`, `sl2RMapK`, `discreteIndRep_mul`, and `discreteIndRep_eq_charKHom_neg`; Proposition 8.2 nonsingular $K$-eigenvectors `discreteEigenRepaired` and holomorphic Bergman/Cauchy kernel identity `discreteIndRep_sl2Section_repaired`; $N'$-cocycles and composition/linearity laws for `parabolicComplexIndRep`, `parabolicAlgIndRep`, and `parabolicGeomIndRep` (including linearity over exotic parabolic addition and `HomogPolar`) |
| Sec. 8: Measure invariance & unitarity (Theorem 8.4) | `Papers/arxiv_0909_4464/ParabolicUnitarity.lean` | Global $\mathrm{SL}_2(\mathbb{R})$-invariance of $\frac{du\,dv}{v^2}$ (`measurePreserving_dualMoebiusInv` via Jacobian change of variables off the measure-zero pole line), Theorem 8.4 unconditional unitarity (`unitarity_parabolic{Complex,Alg,Geom}IndRep`), positive-definiteness (`complexHalfPlaneInner_self_eq_zero_iff`), and Krein-type null/negative witnesses (`algDualHalfPlaneInner_algNullBoxFn_null`, `geomDualHalfPlaneInner_indefinite_witnesses`) |
| Secs. 9.1–9.3: $\mathfrak{sl}_2$ weight shifts & eigenvalue systems | `Papers/arxiv_0909_4464/Sl2LadderSystems.lean` | Commutation relations of $\{A, B, Z\}$, basis `sl2Basis` and scalar extension `sl2Lift`, Lie-module weight shift `lieModule_ladder_shift`, and Example 9.3 complete adjoint eigenvalue systems for $K$, $A'$, and $N'$ over $\mathbb{R}$, $\mathbb{C}$, `QuadraticAlgebra ℝ 1 0`, and `DualNumber ℝ` |
| Sec. 9.4: Unified hypercomplex ladder operators (Prop. 9.5) | `Papers/arxiv_0909_4464/LadderOperators.lean` | Proposition 9.5 unified operators `unifiedLadder{Pos,Neg}` over `QuadraticAlgebra ℝ (caseSign c) 0`, brackets `lie_caseGenX_unifiedLadder{Pos,Neg}` and `lie_unifiedLadderNeg_unifiedLadderPos`, Killing orthogonality `killingForm_caseGenX_caseGenY`, and 1D uniqueness in $\mathrm{span}_{\mathbb{R}}\{B, Z\}$ (`killingForm_caseGenX_eq_zero_iff`, `eq_neg_one_smul_caseGenY_of_eq_lie`, `eq_neg_one_smul_caseGenY_of_caseGenX_eq_lie`) |
