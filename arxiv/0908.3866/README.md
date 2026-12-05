# Pythagorean Triangles with Repeated Digits — Different Bases (`arXiv:0908.3866v1`)

## Formalization Notes

All mathematical definitions, parametric formulas, theorems (Theorems 1–5), infinite parametric families ($F_1, F_2, S_1, S_2, U$), and corollaries in `main.tex` (`arXiv:0908.3866v1`) are mathematically sound and formalized as stated under standard Lean axioms.

### Minor Editorial Notes on Source Preprint (`arXiv:0908.3866v1`)

1. **Section cross-reference in Section 3 (`main.tex`, line 137)**: The summary prose states *"Of the five families presented in Section 5, three are families of triangles which are $T_1(k,b,d)$."* The five theorems appear in Section 5 (`main.tex`, lines 163–732), while the five infinite families $F_1, F_2, S_1, S_2, U$ are presented in Section 6 (`main.tex`, lines 735–845).
2. **Typographical label in proof of Theorem 4 (`main.tex`, line 566)**: The proof of Theorem 4 (which proves non-existence of Type 1 triangles $T_1(k,3,d)$) begins *"If a triangle $T_2(k,3,2)$ exists, it would be a Pythagorean triangle with the hypotenuse having length $d_{k,3}$..."*, where $T_2(k,3,2)$ is a typographical slip for $T_1(k,3,2)$ (as confirmed by the hypotenuse condition $d_{k,3}$ and equations `(11a)`–`(11b)`).

## Source & Attribution

- **Title**: *Pythagorean Triangles with Repeated Digits -- Different Bases*
- **Author(s)**: Habib Muzaffar, Konstantine Zelator
- **Copyright**: Copyright © 2009 Habib Muzaffar, Konstantine Zelator (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0908.3866 (`arXiv:0908.3866v1`); arXiv math.GM (2009)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, remarks, parametric formulas, main theorems (Theorems 1–5), infinite parametric families (`F₁`, `F₂`, `S₁`, `S₂`, `U`), and corollaries in `main.tex` (`arXiv:0908.3866v1`), proved unconditionally under standard Lean axioms.

## Module Overview

- [`Papers/arxiv-0908.3866/Defs.lean`](Papers/arxiv_0908_3866/Defs.lean):
  - `repdigit b d k`: the base-`b` repeated-digit integer $d_{k,b} = d(b^{k-1} + \dots + b + 1) = d \cdot \mathrm{repunit}(b, k)$ (Section 2, Notation).
  - `IsType1Triangle k b d` ($T_1(k,b,d)$) and `IsType2Triangle k b d` ($T_2(k,b,d)$): Type 1 and Type 2 repeated-digit Pythagorean triangles with $b \ge 3$, $2 \le d \le b - 1$, $k \ge 2$ (Section 2, Definition 2).
  - `zerger_triple_isType1Triangle`: verification that $(216, 630, 666)$ realizes $T_1(3, 10, 6)$ (Section 1).
  - `IsType1Triangle.not_coprime_sides`, `IsType2Triangle.not_coprime_sides`: non-primitivity of all $T_1(k,b,d)$ and $T_2(k,b,d)$ triangles (Section 1).
  - `pythagoreanTriple_ne_one`, `pythagoreanTriple_leg_ne`, `pythagoreanTriple_leg_unique`, `pythagoreanTriple_hyp_unique`: non-unit sides, non-isosceles property, and two-side determination of positive Pythagorean triples (Section 2, Remarks 1 & 2).
  - `pythagoreanTriple_pos_classification`: positive-integer parametric representation $(a, b, c) = (\delta(m^2 - n^2), \delta(2mn), \delta(m^2 + n^2))$ up to leg swap with $\delta \ge 1$, $m > n \ge 1$, $\gcd(m, n) = 1$, and $m + n \equiv 1 \pmod 2$ (Section 4, Equation (1)).
- [`Papers/arxiv-0908.3866/BaseFour.lean`](Papers/arxiv_0908_3866/BaseFour.lean):
  - `no_type2_base_four` (**Theorem 1**): no Type 2 triangle $T_2(k, 4, d)$ exists.
  - `type1_base_four_iff`, `type1_base_four_unique_sides` (**Theorem 2**): $T_1(2, 4, 3)$ with side lengths $(9, 12, 15)$ is the unique Type 1 triangle $T_1(k, 4, d)$.
- [`Papers/arxiv-0908.3866/BaseThreeAndSmallDigits.lean`](Papers/arxiv_0908_3866/BaseThreeAndSmallDigits.lean):
  - `no_type2_base_three` (**Theorem 3**): no Type 2 triangle $T_2(k, 3, d)$ exists.
  - `no_type1_base_three` (**Theorem 4**): no Type 1 triangle $T_1(k, 3, d)$ exists.
  - `no_type2_exp_two_digit_le_four` (**Theorem 5**): no Type 2 triangle $T_2(2, b, d)$ exists when $2 \le d \le 4$.
- [`Papers/arxiv-0908.3866/FamiliesAndCorollaries.lean`](Papers/arxiv_0908_3866/FamiliesAndCorollaries.lean):
  - `basic_principle`: $(r^2 - q^2)^2 + (2rq)^2 = (r^2 + q^2)^2$ (Section 6, Basic Principle).
  - `familyF1_isType2Triangle`, `familyF2_isType2Triangle`, `familyS1_isType1Triangle`, `familyS2_isType1Triangle`, `familyU_isType1Triangle`: the five infinite parametric families $F_1, F_2, S_1, S_2, U$ for $k = 2$, together with concrete non-vacuity witnesses (Section 6).
  - `exists_type1_exp_two_of_odd`, `exists_type1_exp_two_of_even`, `no_type1_exp_two_digit_two`, `no_type1_exp_two_digit_four`, `exists_type2_exp_two_of_odd`, `exists_type2_exp_two_of_even`: existence and non-existence corollaries for $k = 2$ (Section 7).
- [`Papers/arxiv-0908.3866.lean`](Papers/arxiv_0908_3866/Umbrella.lean):
  - Umbrella export and complete $k = 2$ digit characterizations `exists_type2_exp_two_iff` ($\exists b,\, T_2(2,b,d) \iff d \ge 5$) and `exists_type1_exp_two_iff` ($\exists b,\, T_1(2,b,d) \iff d = 3 \text{ or } d \ge 5$).
