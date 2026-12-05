# A Fixed-Point Theorem For Mapping Satisfying a General Contractive Condition Of Integral Type Depended an Another Function (`arXiv:0903.1569v1`)

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of S. Moradi and A. Beiranvand, *"A Fixed-Point Theorem For Mapping Satisfying a General Contractive Condition Of Integral Type Depended an Another Function"* (`arXiv:0903.1569v1`, submitted `2009-03-09`).

## Formalization Notes

The following two statement-level discrepancies appear in the compiled LaTeX source (`main.tex`, `arXiv:0903.1569v1`) and are accompanied by compiling counterexamples and amended formulations in `Papers/arxiv-0903.1569/Examples.lean`.

### 1. Domain of nonnegativity of $\phi$ in Example 3.5 (`main.tex:417-420`)

- **Source statement**: In Example 3.5 (`main.tex:417-420`), the authors define $\phi : [0, +\infty) \to [0, +\infty)$ by
  $$\phi(t) = \begin{cases} t^{\frac{1}{t}-2}[1 - \log t] & t > 0, \\ 0 & t = 0, \end{cases}$$
  and state $\int_0^\tau \phi(t)\,dt = \tau^{1/\tau}$.
- **Note**: Because $1 - \log t < 0$ for all $t > e$, the raw formula $\phi_{\mathrm{raw}}(t) = t^{1/t - 2}(1 - \log t)$ takes strictly negative values for $t > e$ (for instance, at $t = 3 > e$, $\phi_{\mathrm{raw}}(3) = 3^{-5/3}(1 - \log 3) < 0$), so $\phi_{\mathrm{raw}}$ does not map $[0, +\infty)$ into $[0, +\infty)$ and $\int_0^\tau \phi_{\mathrm{raw}}(t)\,dt = \tau^{1/\tau}$ holds on $(0, e]$ (in particular on $(0, 1]$, where all distances in $X = \{1/n : n \ge 1\} \cup \{0\}$ lie).
- **Counterexample and formalization**:
  - `Papers.arxiv_0903_1569.example35RawPhi_three_neg` proves `example35RawPhi 3 < 0`.
  - `Papers.arxiv_0903_1569.example35Phi` defines $\phi(t) = \max(\phi_{\mathrm{raw}}(t), 0)$, which maps $[0, \infty)$ into $[0, \infty)$, agrees identically with $\phi_{\mathrm{raw}}$ on $[0, e] \supseteq [0, 1]$, satisfies `isPositiveIntegralKernel_example35Phi`, and satisfies $\int_0^\tau \phi(t)\,dt = \tau^{1/\tau}$ for all $0 < \tau \le e$ (`integral_example35Phi_eq_rpow_inv`).

### 2. Boundary parameter $k = 1$ in Example 3.4 (`main.tex:396-397`)

- **Source statement**: In Example 3.4 (`main.tex:392-401`), on $X = [1, +\infty)$, the authors define $T(x) = \ln x + 1$ and $f(x) = k\sqrt{x}$ for a fixed $k \ge 1$, and state: *"Obviously $f$ is not contraction, but $f$ is $T_{\int 1}$-contraction..."*.
- **Note**: For $k = 1$, $f(x) = \sqrt{x}$ satisfies $|f(x) - f(y)| = \frac{|x - y|}{\sqrt{x} + \sqrt{y}} \le \frac{1}{2}|x - y|$ for all $x, y \in [1, +\infty)$, so $f$ is in fact a Banach contraction with Lipschitz constant $\alpha = 1/2$ when $k = 1$; $f$ fails to be a contraction for $k \ge 2$ (where $\sup_{x \ne y} |f(x) - f(y)|/|x - y| = k/2 \ge 1$).
- **Counterexample and formalization**:
  - `Papers.arxiv_0903_1569.contractingWith_example34F_one` proves `ContractingWith (1 / 2) (example34F le_rfl)` at $k = 1$.
  - `Papers.arxiv_0903_1569.not_exists_contraction_example34F` proves that for every $k \ge 2$, there is no $\alpha \in (0, 1)$ for which $f(x) = k\sqrt{x}$ is an $\alpha$-contraction on $[1, +\infty)$, while `isTIntegralContractionWith_example34` and `example34_existsUnique_fixedPt` hold for all $k \ge 1$.

## Source & Attribution

- **Title**: *A Fixed-Point Theorem For Mapping Satisfying a General Contractive Condition Of Integral Type Depended an Another Function*
- **Author(s)**: S. Moradi, A. Beiranvand
- **Copyright**: Copyright © 2009 S. Moradi, A. Beiranvand (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0903.1569 (`arXiv:0903.1569v1`); arXiv math.FA (2009)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary & Scope

This formalization covers all definitions, theorems, remarks, and examples of `arXiv:0903.1569v1` under standard Lean axioms:

- **Section 1 (Preliminaries)**: Banach's contraction principle (Theorem 1.1), Edelstein's fixed-point theorem on compact metric spaces (Theorem 1.2), and Branciari's integral-type contraction theorem (Theorem 1.3), expressed on the canonical fixed-point carriers `IsSequentiallyConvergent`, `IsSubsequentiallyConvergent`, `IsPositiveIntegralKernel`, `IsBranciariContraction`, `IsEdelsteinContractive`, and `IsTContraction`.
- **Section 2 (Main Result)**: $T_{\int \phi}$-contractions (`IsTIntegralContractionWith` and `IsTIntegralContraction`, Definition 2.1), specialization equivalences when $T = \mathrm{id}$ and $\phi \equiv 1$ (Remark 2.2), Example 2.3 on $[1, \infty)$, and the full seven-step proof of Theorem 2.5 (integral comparison, automatic continuity of $f$, geometric decay of consecutive $T$-orbit integrals, boundedness and Cauchy property of $\{T f^n x\}$, existence and uniqueness of the fixed point, and convergence of Picard iterates when $T$ is sequentially convergent).
- **Section 3 (Consequences and Examples)**: Remarks 3.1 and 3.2 recovering Banach's and Branciari's theorems, Theorem 3.3 recovering the $T$-contraction fixed-point theorem of Beiranvand–Moradi–Omid–Pazandeh, Example 3.4 ($T(x) = \ln x + 1$, $f(x) = k\sqrt{x}$ on $[1, \infty)$), and Example 3.5 ($X = \{1/n : n \ge 1\} \cup \{0\}$), proving that $f$ fails Theorems 1.1, 1.2, 1.3, and 3.3 while satisfying Equation (2.13) with $\alpha = 1/2$ across Cases 1–5 and thus having a unique fixed point by Theorem 2.5.

Two minor statement-level edge cases in Examples 3.4 and 3.5 (at $k = 1$ in Example 3.4 and for $t > e$ in the kernel formula of Example 3.5) are documented with compiling counterexamples and amended formulations in `## Formalization Notes`.

## Module Map

| Source section | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1 & Definition 2.1, Remark 2.2 | `Papers/arxiv-0903.1569/Defs.lean` | `banach_contraction_principle`, `edelstein_fixed_point`, `branciari_fixed_point`, `IsTIntegralContractionWith`, `IsTIntegralContraction`, `isTIntegralContractionWith_id_const_one_iff`, `IsTIntegralContraction.isBranciariContraction_of_id` |
| Section 2 (Theorem 2.5) & Section 3 (Remarks 3.1–3.2, Theorem 3.3) | `Papers/arxiv-0903.1569/MainTheorem.lean` | `IsTIntegralContractionWith.lt_of_integral_le_mul`, `.continuous`, `.tendsto_dist_iterate_step`, `.isBounded_range_comp_iterate`, `.cauchySeq_comp_iterate`, `.exists_isFixedPt`, `.eq_of_isFixedPt`, `theorem_2_5`, `remark_3_1_banach`, `remark_3_2_branciari`, `theorem_3_3` |
| Examples 2.3, 3.4, and 3.5 (setup, kernel, non-reduction) | `Papers/arxiv-0903.1569/Examples.lean` | `isTIntegralContractionWith_example23`, `contractingWith_example34F_one`, `not_exists_contraction_example34F`, `example34_existsUnique_fixedPt`, `example35RawPhi_three_neg`, `integral_example35Phi_eq_rpow_inv`, `isPositiveIntegralKernel_example35Phi`, `not_isEdelsteinContractive_example35F`, `not_isBranciariContraction_example35F`, `not_isTContraction_example35` |
| Example 3.5 ($T$-properties, Cases 1–5, fixed-point conclusion) | `Papers/arxiv-0903.1569/Example35Contraction.lean` | `example35T_involutive`, `continuous_example35T`, `isSequentiallyConvergent_example35T`, `example35_case1`–`example35_case5`, `isTIntegralContractionWith_example35`, `example35_existsUnique_fixedPt` |
| Root export | `Papers/arxiv-0903.1569.lean` | Re-exports all modules in `Papers.arxiv_0903_1569` |
