# Computation and Dynamics: Classical and Quantum (`arXiv:0909.1594`)

Lean 4 (`v4.36.0`) formalization of Vladimir V. Kisil's paper *"Computation and Dynamics: Classical and Quantum"* (`arXiv:0909.1594`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Computation and Dynamics: Classical and Quantum*
- **Author(s)**: Vladimir V. Kisil
- **Copyright**: Copyright © 2009 Vladimir V. Kisil
- **Source**: https://arxiv.org/abs/0909.1594 (`arXiv:0909.1594`); DOI: https://doi.org/10.1063/1.3431506; in "Quantum Theory: Reconsideration of Foundations--5" (A.Yu. Khrennikov, ed.), AIP Conference Proceedings, v.1232, Amer. Inst. Phys., pp.306--312, 2010
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

- **`PaperLib.Computability.TuringMachine.DyadicEncoding`** (reusable library module): establishes the bijection `tapeToDyadicEquiv : Turing.Tape Bool ≃ { q : Dyadic // 0 ≤ q }` between binary Turing/Post machine tapes and nonnegative dyadic rationals, along with the exact dyadic arithmetic laws for head shifts (`q / 2`, `2 * q`), cell updates (`q + 1`, `q - 1`), and parity reading (`⌊q.toRat⌋ % 2 = 1`).
- **`PaperLib.Algebra.Polynomial.BinomialType`** (reusable library module): formalizes tokens (`IsToken`) and polynomial sequences of binomial type (`IsBinomialType`), proves their equivalence under `p_n(x) = n! q_n(x)`, derives the derivative recurrence and Rota's exponential generating function characterization `∑_n q_n(x) T^n = exp(x · ∑_k q_k'(0) T^k)`, proves the $N$-fold convolution identity, and verifies five classical families (power monomials, falling factorials, rising factorials, Abel polynomials, and binomial-type Laguerre polynomials).
- **`Papers.arxiv_0909_1594.Defs`**: defines classical Post machine instructions, programmes on $\mathbb{Z}_n = \{1, \dots, n\}$, tape-and-pointer states, phase space $\mathbb{D} \times \mathbb{Z}$, discrete Hamiltonian pairs $(\Delta_p H, \Delta_q H)$, Equation (1) (`hamiltonStep`), Tables 1–2, quantum propagators $K(q_2, t_2; q_1, t_1)$, unitary quantum evolutions, and discrete path amplitudes.
- **`Papers.arxiv_0909_1594.PostDynamics`** (Section 2): proves the Table 1 and Table 2 step correspondences, **Theorem 2.2** in single-step (`theorem_2_2_step`), finite-difference (`theorem_2_2_finite_differences`), multi-step trajectory (`theorem_2_2_iterate`), and decoded (`theorem_2_2_decode_iterate`) forms, the Table 2 Row 3 sign-discrepancy counterexample and repair, and a non-degenerate 4-step execution witness (`post_machine_nonvacuity`).
- **`Papers.arxiv_0909_1594.BinomialPropagator`** (Section 3): recalls the token/binomial-type equivalence and all five classical families, proves **Proposition 3.1** (`proposition_3_1`: unitary quantum evolutions evaluate their propagator simultaneously along all discrete paths) together with probability conservation (`QuantumEvolution.sum_normSq_propagator`) and a non-diagonal Pauli-X qubit witness (`quantumEvolution_nonvacuity`), and proves both the single-slice Fourier integral (`token_eq_fourier_integral`) and $N$-slice discrete phase-space path integral (`token_eq_discrete_path_integral`) for tokens with absolutely summable $q_k'(0)$.
- **`Papers.arxiv_0909_1594`**: top-level re-export module.

## Main Results

| Source item (`comput-dynamics.tex`) | Lean declaration(s) |
| :--- | :--- |
| Section 2, Table 1 (`tab:head`, L274–299) | `Papers.arxiv_0909_1594.tapeToDyadic_headAction_apply`, `PaperLib.Computability.tapeToDyadicEquiv` |
| Section 2, Table 2 (`tab:instruction`, L329–352) | `Papers.arxiv_0909_1594.flowAction_apply_eq_sub_deltaQ`, `table2_row3_literal_counterexample`, `table2_row3_repaired_step` |
| Section 2, Theorem 2.2 (L354–359) | `Papers.arxiv_0909_1594.theorem_2_2_step`, `theorem_2_2_finite_differences`, `theorem_2_2_iterate`, `theorem_2_2_decode_iterate` |
| Section 3, tokens & binomial type (L398–407) | `Papers.arxiv_0909_1594.real_token_iff_binomialType`, `classical_binomialType_families`, `PaperLib.Algebra.tokenGenFun_eq_subst_exp` |
| Section 3, Proposition 3.1 (L443–447) | `Papers.arxiv_0909_1594.proposition_3_1`, `propagator_eq_sum_paths`, `QuantumEvolution.sum_normSq_propagator` |
| Section 3, path computation formula (L450–457) | `Papers.arxiv_0909_1594.token_phase_space_integral`, `token_eq_fourier_integral`, `token_eq_discrete_path_integral` |

## Scope Notes

- **Table 1 write preconditions (`comput-dynamics.tex:286-290`)**: Table 1 specifies `Replace 0 by 1` (`+1`) and `Replace 1 by 0` (`-1`). As recorded in `HeadAction.validOn` and verified by `Papers.arxiv_0909_1594.table1_writeOne_requires_zero_head`, adding `1` without the precondition `head = false` causes binary carry propagation into higher cells; under the stated Post-machine preconditions, the arithmetic is exact.
- **Section 3 analytic convergence and discrete path integral (`comput-dynamics.tex:443-457`)**: Proposition 3.1 is formalized for unitary quantum evolutions on arbitrary finite configuration spaces `Q` (with discrete time-partition path summation), and the path computation formula for tokens is proved rigorously under the convergence condition `Summable (fun k ↦ |(Polynomial.derivative (q k)).eval 0|)` both as a single-slice Fourier integral on $[0, 2\pi]$ and as an $N$-slice discrete phase-space path integral over all paths $k_0 = 0, \dots, k_N = n$.
- **Section 4 remarks (`comput-dynamics.tex:465-552`)**: Example 4.1 (qualitative discussion of circuit assembly in Shor's algorithm and database preparation in Grover's algorithm) and Conjecture 4.2 (*"Golden rule" of quantum-classic information*) are informal conceptual remarks without formal mathematical statements or proofs in the compiled source, and are therefore not formalized as Lean theorems.

## Formalization Notes

1. **Table 2, Row 3 sign discrepancy (`comput-dynamics.tex:339-344`, `arXiv:0909.1594`)**: In Table 2 (`tab:instruction`), Equation (1) uses $\Delta_t p = -\Delta_q H$, so Row 1 (`Next Instruction`) sets $\Delta_q H = -1$ (giving $p_{t+1} = p_0 + 1$). In Row 3 (`If cell is 1 go to p₁`), the fall-through branch $[q_0] \neq 1 \bmod 2$ is printed with $\Delta_q H(q_0, p_0) = 1$ rather than $-1$. Under Equation (1), $+1$ yields $p_{t+1} = p_0 - 1$ (stepping backward, and leaving $\{1, \dots, n\}$ at $p_0 = 1$). We formalize this directly in `Papers.arxiv_0909_1594.table2_row3_literal_counterexample` and prove in `Papers.arxiv_0909_1594.table2_row3_repaired_step` that replacing `1` by `-1` restores the intended fall-through $p_{t+1} = p_0 + 1$ used in Theorem 2.2.
