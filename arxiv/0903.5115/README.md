# The Average Value Inequality in Sequential Effect Algebras (`arXiv:0903.5115v1`)

Lean 4 formalization of Shen Jun and Wu Junde's paper *The average value inequality in sequential
effect algebras*, proving both positive sufficient conditions for Gudder's average value inequality
and the explicit commutative sequential effect algebra counterexample refuting the inequality in
general.

## Formalization Notes

Notes on source statement discrepancies encountered while formalizing
`main.tex` (`arXiv:0903.5115v1`, preprint dated 2009-03-29).

### 1. Sign Discrepancy in `(SEA4)` Verification for `b_n ∘ (d_{i,k,m} ∘ d_{r,s,t})`

- **Source location**: `main.tex`, lines 468–470 (`arXiv:0903.5115v1`,
  2009-03-29), in the verification of axiom `(SEA4)` during the proof of Proposition 3.
- **Printed statement**:
  $$
    b_{n} \circ (d_{i,k,m} \circ d_{r,s,t})
    = d_{r,s,t} \circ (b_{n} \circ d_{i,k,m})
    = d_{i,k,m} \circ (b_{n} \circ d_{r,s,t})
    = d_{i+r,\, k+s,\, n+m-t-is-kr}.
  $$
- **Note**: From the defining rules `b_n ∘ d_{p,q,u} = d_{p,q,u+n}` (`main.tex:249`) and
  `d_{i,k,m} ∘ d_{r,s,t} = d_{i+r,k+s,m+t-is-kr}` (`main.tex:249–250`), all three nested products
  evaluate to `d_{i+r, k+s, n+m+t-is-kr}` with `+ t` in the third subscript rather than `- t`.
  In particular, the equality between the nested products and `d_{i+r,k+s,n+m-t-is-kr}` fails
  whenever `t ≠ 0`. This local typographic sign slip in one case of the verification does not
  affect the validity of Proposition 3 or Theorem 1.
- **Lean counterexample**: `Papers.arxiv_0903_5115.erratum_sea4_d_sign_counterexample` in
  `Papers/arxiv-0903.5115/Main.lean` proves on the paper's genuine sequential effect algebra
  `CounterexampleElem` (`E₀`) that at `n = 1`, `(i, k, m) = (1, 0, 0)`, and `(r, s, t) = (1, 0, 1)`,
  the nested product evaluates to `d_{2, 0, 2}`, which is distinct from `d_{2, 0, 0}` given by
  `n + m - t - is - kr = 0`.
- **Formalization**: `Papers.arxiv_0903_5115.erratum_sea4_d_sign_repaired` (via
  `Papers.arxiv_0903_5115.sprod_b_sprod_d_d` in
  `Papers/arxiv-0903.5115/Counterexample.lean`) proves the general corrected four-way equality
  with `+ t` for all `n ∈ ℕ⁺`, `i, k, r, s ∈ ℕ` (`i² + k² ≠ 0`, `r² + s² ≠ 0`), and `m, t ∈ ℤ`.

## Source & Attribution

- **Title**: *The average value inequality in sequential effect algebras*
- **Authors**: Shen Jun, Wu Junde
- **Copyright**: Copyright © 2009 Shen Jun, Wu Junde (retained under CC BY 3.0)
- **Source**: [https://arxiv.org/abs/0903.5115](https://arxiv.org/abs/0903.5115) (`arXiv:0903.5115v1`,
  preprint dated 2009-03-29; published in *Acta Math. Sinica English Series*, 2010(26), 831–836)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0),
  [https://creativecommons.org/licenses/by/3.0/](https://creativecommons.org/licenses/by/3.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode))
- **Disclaimer of Warranties**: The source work is provided without warranties of any kind under
  Sections 5–6 of the CC BY 3.0 license
  ([https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md`
  constitute an AI-generated formalization adapted from the source preprint, translating and
  formalizing the mathematical definitions, statements, and proofs in Lean 4. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: Every formalizable definition, proposition, counterexample construction,
  and theorem in `main.tex` (`arXiv:0903.5115v1`, 2009-03-29).
- **Foundational structures**: Uses the Foulis–Bennett `QuantumLogic.EffectAlgebra` and
  Gudder–Greechie `QuantumLogic.SequentialEffectAlgebra` typeclasses from
  `PaperLib.Algebra.EffectAlgebra.Defs` and `PaperLib.Algebra.EffectAlgebra.Sequential`
  together with unit-interval and direct-product models (`Set.Icc (0 : ℚ) 1`,
  `Bool × Set.Icc (0 : ℚ) 1`).

## Module Structure

- `Papers/arxiv-0903.5115.lean`: top-level entry module re-exporting all formalization modules in
  `namespace Papers.arxiv_0903_5115`.
- `Papers/arxiv-0903.5115/Propositions.lean`: formalizes `AverageValueInequality`, Propositions 1
  and 2 (`orth_sq_of_orth`, `prop_1`, `prop_1_of_orth`, `prop_2`,
  `averageValueInequality_of_isOrthoalgebra`), and non-degenerate joint satisfiability witnesses on
  `Set.Icc (0 : ℚ) 1` and `Bool × Set.Icc (0 : ℚ) 1`.
- `Papers/arxiv-0903.5115/Counterexample.lean`: constructs the carrier `CounterexampleElem` (`E₀`),
  its partial orthogonal sum `oadd`, orthosupplement `ocompl`, and sequential product `sprod`, and
  proves Proposition 3 (`instEffectAlgebraCounterexampleElem`,
  `instSequentialEffectAlgebraCounterexampleElem`, `isCommutative_counterexampleElem`,
  `isSharp_counterexample_iff`).
- `Papers/arxiv-0903.5115/Main.lean`: proves Theorem 1 (`thm_1_witness`,
  `not_averageValueInequality_counterexampleElem`, `thm_1`) refuting the average value inequality,
  plus the counterexample and amended identity for the verification sign discrepancy recorded in
  `## Formalization Notes`.
- `## Formalization Notes`: documents the single typographic sign discrepancy found
  during formalization.

## Source Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_0903_5115.*`) | Module |
|:--- |:--- |:--- |
| Gudder's 23rd problem (abstract, L56–60; L144–149) | `AverageValueInequality` | `Propositions.lean` |
| Proposition 1 (L160–185) | `orth_sq_of_orth`, `prop_1`, `prop_1_of_orth` | `Propositions.lean` |
| Proposition 2 (L190–197) | `prop_2`, `averageValueInequality_of_isOrthoalgebra` | `Propositions.lean` |
| Construction of `E₀`, `⊕`, `∘` (L206–252) | `CounterexampleElem`, `oadd`/`ocompl`/`sprod` API | `Counterexample.lean` |
| Proposition 3 (L254–487) | `instEffectAlgebraCounterexampleElem`, `instSequentialEffectAlgebraCounterexampleElem` | `Counterexample.lean` |
| Theorem 1 (L491–500) | `thm_1_witness`, `not_averageValueInequality_counterexampleElem`, `thm_1` | `Main.lean` |
| `(SEA4)` verification note (L468–470) | `erratum_sea4_d_sign_counterexample`, `erratum_sea4_d_sign_repaired` | `Main.lean` |
