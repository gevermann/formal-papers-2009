# Formalization of "Radicals of symmetric cellular algebras" (`arXiv:0911.3524v1`)

This directory contains a complete Lean 4 formalization of Yanbo Li's paper *Radicals of symmetric cellular algebras* (`arXiv:0911.3524v1`), built on canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib` (`LinearMap.IsSymmetricPerfTrace`, `Algebra.WeakCellularBasis`, `TauCeti.CellularBasis`, `Ring.jacobson`, `IsSemisimpleRing`, `TensorProduct`, and `FractionRing`).

All definitions, lemmas, propositions, theorems, corollaries, examples, and counterexamples are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms or external megatheorems. Two mathematical discrepancies in the compiled source are repaired and witnessed by explicit counterexamples documented in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Radicals of symmetric cellular algebras*
- **Author(s)**: Yanbo Li
- **Copyright**: Copyright © 2009 Yanbo Li (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0911.3524 (`arXiv:0911.3524v1`); arXiv math.RT (2009)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion README.md are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

Every compiled declaration and theorem from Sections 2–5 of `main.tex` (`arXiv:0911.3524v1`) is formalized in `namespace Papers.arxiv_0911_3524`:

- **Section 2 (Preliminaries)**: non-degenerate associative symmetric bilinear forms and symmetrizing traces (`Definition 2.1`), dual-basis multiplication by structure constants (`Lemma 2.2`), change-of-trace expansion (`Lemma 2.3`), Goodman's weakened cellular algebras (`Definition 2.4` and strict equivalence when `2 ∈ Rˣ` in `Remark 2.5`), sandwich congruence and symmetry of `Φ_λ` (`Lemma 2.6`), cell modules and `W(λ) ⊗_R i(W(λ)) ≃ₗ[R] span_R{C_{S,T}^λ}` (`Definition 2.7`, `Lemma 2.8`), simple quotient classification (`Theorem 2.9`), Graham–Lehrer semisimplicity criterion (`Theorem 2.10`), Gram-matrix determinant invariance, and `dim_K L_λ = rank G(λ)`.
- **Section 3 (Symmetric cellular algebras & dual cellular bases)**:
  - Dual-basis multiplication and vanishing identities (`Lemma 3.1` (1)–(8)), Step 2 cellular multiplication congruences, and conditional dual cellularity when `τ ∘ i = τ` (`Remark 3.3`, `main.tex:366-368`).
  - General ring analysis showing `γ := τ(i(D_{S,T}^μ) C_{S,T}^μ)` satisfies `γ^2 = 1` and `IsNilpotent (γ - 1)`, yielding full dual cellularity (`Lemma 3.2`) over every reduced commutative ring `R` (in particular all integral domains and fields used in Sections 4–5) and whenever `2 ∈ Rˣ`, alongside dual Gram matrix symmetry, double-dual recovery of `C` and `G(λ)`, and `W_D(λ) ⊗_R i(W_D(λ)) ≃ₗ[R] span_R{D_{S,T}^λ}` (`Lemma 3.8`).
  - Explicit rank-`3` counterexample over `(ZMod 2)[ε]/(ε²)` showing that Step 1 of `Lemma 3.2` fails over non-reduced rings when `τ ∘ i ≠ τ` (see [Formalization Notes](#formalization-notes)).
  - Dual four-fold product formula (`Lemma 3.4`), invariant cell scalars `k_{λ, τ}` (`Definition 3.5`), `G(λ) G'(λ) = k_{λ, τ} E` (`Lemma 3.6`), and `rad λ ≠ 0 → k_{λ, τ} = 0` over integral domains (`Corollary 3.7`).
- **Section 4 (Radicals of symmetric cellular algebras)**:
  - Cell product ideals `I^λ`, `I_D^λ` (`Lemma 4.1`), `I^Λ`, `I_D^Λ`, `I = I^Λ + I_D^Λ`, cell partitions `Λ₀`–`Λ₄`, and `(I^Λ)^2 = 0`.
  - Main theorem (`Theorem 4.2` (1)–(4)): `(I_D^Λ)^2 = 0`, `I^3 = 0`, `I ≤ rad A`, independence of `I` from the symmetrizing trace `τ`, `dim_K I ≥ ∑_{λ ∈ Λ₂} (n_λ + dim rad λ) dim L_λ + ∑_{λ ∈ Λ₄} n_λ^2`, and the `L_λ`-dimension vs `rad λ`-dimension inequality, plus `Corollaries 4.3 and 4.4` (`main.tex:634-660`).
  - Worked example `𝔽₃[S₃]` (`main.tex:662-702`): explicit cellular and dual bases, cell classification, disproof of the misprinted second product and corrected expansion, `dim I^Λ = 3 < 4`, and exact equality `I = rad(𝔽₃[S₃])` of dimension `4`.
- **Section 5 (Semisimplicity of symmetric cellular algebras)**:
  - Five-way equivalence for semisimplicity over a field (`Corollary 5.1`; assuming nonempty cell sets `M(λ)` as in item (4)).
  - Strict orthogonal cellular basis `{C_{S,S}^λ D_{S,T}^λ C_{T,T}^λ}` over `K ⊗_R A` when semisimple, including `FractionRing R ⊗_R A` and `A ⊗_R K` variants (`Corollary 5.2`, `main.tex:772-839`).

## Module Map

### Paper Modules (`Papers/arxiv-0911.3524/`)

- `Papers.arxiv_0911_3524` (`Papers/arxiv-0911.3524.lean`): public umbrella re-exporting all submodules below.
- `Papers.arxiv_0911_3524.Defs`: Section 2 preliminaries (`Definition 2.1`–`Theorem 2.10`) and dual-cell indexing.
- `Papers.arxiv_0911_3524.DualCellular`: Section 3 ring-general multiplication identities (`Lemma 3.1`), `Remark 3.3`, dual Gram matrices, four-fold product (`Lemma 3.4`), cell scalars `k_{λ, τ}` (`Definition 3.5`), `Lemma 3.6`, and `Corollary 3.7`.
- `Papers.arxiv_0911_3524.DualCellularRing`: Section 3 nilpotency analysis (`γ^2 = 1`, `IsNilpotent (γ - 1)`), repaired `Lemma 3.2` dual cellularity over reduced rings and when `2 ∈ Rˣ`, double-dual identities, and `Lemma 3.8`.
- `Papers.arxiv_0911_3524.Counterexample`: genuine-carrier counterexample over `DualNumber (ZMod 2)` refuting `Lemma 3.2` Step 1 without reducedness or `2 ∈ Rˣ`.
- `Papers.arxiv_0911_3524.RadicalIdeal`: ideals `I^λ`, `I_D^λ` (`Lemma 4.1`), `I^Λ`, `I_D^Λ`, `I`, cell partitions `Λ₀`–`Λ₄`, and `(I^Λ)^2 = 0`.
- `Papers.arxiv_0911_3524.RadicalTheorem`: `Theorem 4.2` (1)–(4) and `Corollaries 4.3 and 4.4`.
- `Papers.arxiv_0911_3524.SymmetricGroupThree`: complete formalization of the `𝔽₃[S₃]` example.
- `Papers.arxiv_0911_3524.Semisimplicity`: `Corollary 5.1` and the orthogonal strict cellular basis of `K ⊗_R A` (`Corollary 5.2`).

### Supporting Reusable Modules (`PaperLib/`)

- `PaperLib.Algebra.Algebra.DualBasis`: multiplication Gram matrices, `LinearMap.IsSymmetricPerfTrace`, ring-general dual-basis multiplication formulas, and the central-unit twist `τ(i(a)) = τ(za)`.
- `PaperLib.Algebra.Cellular.WeakBasis`: Goodman's weakened cellular basis `Algebra.WeakCellularBasis`, cell representations, symmetric Gram matrices, and symmetrization when `2 ∈ Rˣ`.
- `PaperLib.Algebra.Cellular.WeakCellModule`: cell modules `W(μ)` and `i(W(μ))`, tensor layer isomorphism, contravariant form `φ_μ`, radical `rad(φ_μ)`, and rank formula.
- `PaperLib.Algebra.Cellular.SimpleModule`: absolute simplicity `End_A(L_μ) ≃ₐ[K] K` and classification of simple modules `{L_μ | φ_μ ≠ 0}`.
- `PaperLib.Algebra.Cellular.Semisimple`: split Artin–Wedderburn quotient `A / J(A)`, Jacobson-radical dimension formula, and Graham–Lehrer semisimplicity equivalence.

## Formalization Notes

The formalization of Yanbo Li, *Radicals of symmetric cellular algebras* (`arXiv:0911.3524v1`, `main.tex`), identified two mathematical discrepancies in the compiled source, both of which are witnessed by explicit counterexamples and repaired under standard Lean axioms.

### 1. Lemma 3.2, Step 1 (`main.tex:332-344`, `arXiv:0911.3524v1`) — Dual anti-involution congruence over non-reduced rings

- **Compiled statement**: Over an arbitrary commutative ring $R$ with identity, if $A$ is a symmetric cellular algebra with Goodman cell datum $(\Lambda, M, C, i)$ and symmetrizing trace $\tau$, then the dual basis $D = \{D_{S, T}^\lambda\}$ is again a cellular basis of $A$ with respect to $\Lambda^{\mathrm{op}}$ and the same anti-involution $i$.
- **Discrepancy**: In Step 1 of the proof (`main.tex:342-343`), showing that $r_{U, V, \lambda} \neq 0$ implies $V = S$ and $U = T$ establishes only that
  $$i(D_{S, T}^\lambda) \equiv \gamma \, D_{T, S}^\lambda \pmod{A_D(> \lambda)}, \qquad \gamma := \tau\bigl(i(D_{S, T}^\lambda) C_{S, T}^\lambda\bigr),$$
  leaving $\gamma = 1$ unproved whenever $\tau \circ i \neq \tau$. Over a general commutative ring $R$, the scalar $\gamma$ satisfies $\gamma^2 = 1$ and $\gamma - 1 \in \mathrm{nil}(R)$ (`Papers.arxiv_0911_3524.trace_antiInvolution_dualCellElem_nilpotent_and_sq`), while $\gamma = 1$ need not hold when $R$ has nonzero nilpotent elements of order dividing $2$.
- **Counterexample (`Papers.arxiv_0911_3524.Counterexample`)**: Over the non-reduced commutative ring $R = \mathbb{F}_2[\varepsilon]/(\varepsilon^2)$ (`NonReducedCubicBase := DualNumber (ZMod 2)`), let $A = R[x]/(x^3 - \varepsilon x^2)$ (`NonReducedCubicAlg`) with basis $C^0 = x^2$, $C^1 = x$, $C^2 = 1$ on $\Lambda = \{0 < 1 < 2\}$, anti-involution $i(x) = x + x^2$, and symmetrizing trace $\tau(a_0 + a_1 x + a_2 x^2) = a_2$. All symmetric algebra and Goodman cellular hypotheses hold (`nonReducedCubicCellBasis`, `nonReducedCubicTrace_isSymmetricPerfTrace`, `nonReducedCubicCellBasis_isSymmetricAlgebra`), with $\tau(i(x)) = 1 \neq 0 = \tau(x)$ (`nonReducedCubicTrace_antiInvolution_gen_ne`). Yet at $\lambda = 1$, $D^1 = x + \varepsilon$, $i(D^1) - D^1 = x^2$ (`dualCellElem_one_antiInvolution_sub_eq`), whose $D^1$-coordinate equals $\varepsilon \neq 0$, so $i(D^1) - D^1 \notin A_D(> 1)$ (`dualCellElem_one_antiInvolution_sub_notMem_upperDualSpan`) and no Goodman cellular basis structure on $\Lambda^{\mathrm{op}}$ has basis $D$ and anti-involution $i$ (`not_exists_weakCellularBasis_dualCellBasis`).
- **Repairs and scope**:
  - Step 2 (left and right cellular multiplication congruences for $D$) holds unconditionally over every commutative ring `R` (`mul_dualCellElem_sub_sum_mem`, `dualCellElem_mul_sub_sum_mem`), as do `Lemma 3.1`, `Lemma 3.4`, and `Lemma 3.6`.
  - Full dual cellularity (`Lemma 3.2`) is proved under any of three sharp conditions: `[IsReduced R]` (`dualCellularBasis`, which covers every integral domain and field used in Sections 4–5), `IsUnit (2 : R)` (`dualCellularBasisOfIsUnitTwo`), or `∀ a, τ (i a).unop = τ a` (`dualCellularBasisOfInv`, matching `Remark 3.3` at `main.tex:366-368`). `Lemma 3.8` (`dualCellLayer_tensorEquiv`) inherits `[IsReduced R]` directly from `Lemma 3.2` (`dualCellularBasis`).

### 2. Example $\mathbb{Z}_3 S_3$, displayed product formula (`main.tex:693`, `arXiv:0911.3524v1`)

- **Compiled statement**: In the worked example $A = \mathbb{F}_3 S_3$ (`main.tex:662-702`), the second displayed product (`main.tex:693`) is written
  $$C_{1, 2}^{(2, 1)} D_{2, 1}^{(2, 1)} = 1 + s_1 - s_2 - s_1 s_2 s_1,$$
  followed at `main.tex:701` by $\dim_K I = 4$ and $I = \mathrm{rad}\, A$.
- **Discrepancy**: The printed term $-s_2$ at `main.tex:693` is a typographical omission of the factor $s_1$ in $s_2 s_1$:
  - `Papers.arxiv_0911_3524.z3s3_prod2_literal_ne` proves $C_{1, 2}^{(2, 1)} D_{2, 1}^{(2, 1)} \neq 1 + s_1 - s_2 - s_1 s_2 s_1$.
  - `Papers.arxiv_0911_3524.z3s3_prod2_literal_notMem_jacobson` proves that the printed expression $1 + s_1 - s_2 - s_1 s_2 s_1$ does not belong to $\mathrm{rad}(\mathbb{F}_3[S_3])$ (its sign-character image is $2 \neq 0$ in $\mathbb{F}_3$).
  - `Papers.arxiv_0911_3524.z3s3_prod2_eq` proves the exact product $C_{1, 2}^{(2, 1)} D_{2, 1}^{(2, 1)} = 1 + s_1 - s_2 s_1 - s_1 s_2 s_1$.
- **Additional formalization note on $I^\Lambda$ vs. $I$ (`main.tex:691-701`)**: With the corrected second product, the five displayed $C \cdot D$ elements satisfy $p_1 = p_2 + p_3 = p_4 + p_5$, so their $\mathbb{F}_3$-span equals $I^\Lambda = I^{(2,1)}$ of dimension $3 < 4$ (`z3s3_finrank_displayedProductsSpan`, `z3s3_displayedProductsSpan_eq_zeroScalarIdeal`, `z3s3_displayedProductsSpan_lt_jacobson`). Because $I = I^\Lambda + I_D^\Lambda$ also includes $I_D^{(2, 1)}$ (contributing the independent element $D_{1, 2}^{(2, 1)} C_{2, 1}^{(2, 1)} = 1 + s_1 - s_1 s_2 - s_1 s_2 s_1$, `z3s3_dualProd2_eq`), the true ideal $I$ has dimension $4$ and satisfies $I = \mathrm{rad}(\mathbb{F}_3[S_3])$ (`z3s3_finrank_radicalSubIdeal`, `z3s3_radicalSubIdeal_eq_jacobson`), confirming the paper's conclusion at `main.tex:701`.
