module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shifang Zhang and Junde Wu,
   "The Drazin inverse of the linear combinations of two idempotents in the Banach algebra",
   arXiv:0906.1406 (v1), https://arxiv.org/abs/0906.1406. Original paper copyright (c) 2009 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_0906_1406.Preliminaries

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Drazin Inverses of Linear Combinations of Two Idempotents (`arXiv:0906.1406v1`)

This module formalizes the main closed-form Drazin-inverse formulas, Drazin-index bounds, and
exact unit-index and maximum-index criteria for linear combinations $a P + b Q$ of two idempotents
$P, Q$ with nonzero scalars $a, b$ from Section 2 of `arXiv:0906.1406v1` (Shifang Zhang and Junde
Wu, *The Drazin inverse of the linear combinations of two idempotents in the Banach algebra*):

1. **Zero sandwich product ($P Q P = 0$)**: $a P + b Q$ is group invertible ($\mathrm{ind}(a P +
   b Q) \le 1$) with explicit Drazin inverse
   $$\frac{1}{a} P + \frac{1}{b} Q - \left(\frac{1}{a} + \frac{1}{b}\right) P Q
     - \left(\frac{1}{a} + \frac{1}{b}\right) Q P + \left(\frac{1}{a} + \frac{2}{b}\right) Q P Q,$$
   and $\mathrm{ind}(a P + b Q) = 0 \iff P + Q + Q P Q = 1 + P Q + Q P$.
2. **Left-absorbing sandwich product ($P Q P = P$)**: $a P + b Q$ is Drazin invertible with
   piecewise closed-form Drazin inverse:
   - when $a + b \ne 0$, $\mathrm{ind}(a P + b Q) \le 2$,
     $$(a P + b Q)^d = \frac{a^2}{(a + b)^3} P + \frac{1}{b} Q
       + \frac{a b}{(a + b)^3} (P Q + Q P)
       + \left(\frac{b^2}{(a + b)^3} - \frac{1}{b}\right) Q P Q,$$
     and index-$1$ defect $(a P + b Q) - (a P + b Q)^2 (a P + b Q)^d =
     \frac{a b}{a + b}(P + Q P Q - P Q - Q P)$;
   - when $a + b = 0$ (and directly in any unital ring for $P - Q$), $\mathrm{ind}(a P - a Q) \le 3$
     with $(a P - a Q)^d = \frac{1}{a} Q (P - 1) Q$, and
     $\mathrm{ind}(a P - a Q) = 3 \iff P + Q P Q \ne P Q + Q P$.
3. **Commuting idempotents ($P Q = Q P$)**: $a P + b Q$ is group invertible ($\mathrm{ind}(a P +
   b Q) \le 1$) with $(a P + b Q)^d = \frac{1}{a} P + \frac{1}{b} Q + \left(\frac{1}{a + b} -
   \frac{1}{a} - \frac{1}{b}\right) P Q$ when $a + b \ne 0$ and $(a P + b Q)^d = \frac{1}{a}(P - Q)$
   when $a + b = 0$, together with exact unit-index criteria in both regimes.
4. **Right-absorbing sandwich product ($P Q P = Q$)**: deduced from the commuting case via
   $P Q = Q P = Q$, giving $\mathrm{ind}(a P + b Q) \le 1$ and $(a P + b Q)^d = \frac{1}{a} P +
   \left(\frac{1}{a + b} - \frac{1}{a}\right) Q$ for $a + b \ne 0$ and $\frac{1}{a}(P - Q)$ for
   $a + b = 0$.

All results hold under standard Lean axioms at clean `[Ring A]` and
`[Field 𝕜] [Ring A] [Algebra 𝕜 A]` generality, specializing directly to any unital complex or real
Banach algebra.

## Main declarations

All declarations in this module live in `namespace Papers.arxiv_0906_1406`.

* `IsIdempotentElem.isDrazinInverseOf_smul_add_of_mul_self_eq_zero`,
  `IsIdempotentElem.drazinInverse_smul_add_of_mul_self_eq_zero`,
  `IsIdempotentElem.drazinIndex_smul_add_eq_zero_iff_of_mul_self_eq_zero`: group invertibility,
  closed-form Drazin inverse, and unit-index criterion under $P Q P = 0$.
* `IsIdempotentElem.drazinInverse_sub_of_mul_self_eq_left`,
  `IsIdempotentElem.drazinIndex_sub_eq_three_iff_of_mul_self_eq_left`: unital-ring Drazin inverse
  and exact index-$3$ criterion for $P - Q$ under $P Q P = P$.
* `IsIdempotentElem.isDrazinInvertible_smul_add_of_mul_self_eq_left`,
  `IsIdempotentElem.drazinInverse_smul_add_of_mul_self_eq_left`,
  `IsIdempotentElem.smul_add_sub_sq_mul_drazinInverse_of_mul_self_eq_left`,
  `IsIdempotentElem.isGroupInvertible_smul_add_iff_of_mul_self_eq_left`,
  `IsIdempotentElem.drazinIndex_smul_sub_eq_three_iff_of_mul_self_eq_left`: piecewise Drazin
  inverse, index-$1$ defect, and exact index-$2$ / index-$3$ criteria under $P Q P = P$.
* `IsIdempotentElem.isGroupInvertible_smul_add_of_commute`,
  `IsIdempotentElem.drazinInverse_smul_add_of_commute`,
  `IsIdempotentElem.drazinIndex_smul_add_eq_zero_iff_of_commute_of_add_ne_zero`,
  `IsIdempotentElem.drazinIndex_smul_sub_eq_zero_iff_of_commute`: commuting idempotents.
* `IsIdempotentElem.isGroupInvertible_smul_add_of_mul_self_eq_right`,
  `IsIdempotentElem.drazinInverse_smul_add_of_mul_self_eq_right`: linear combinations under
  $P Q P = Q$.

## Source correspondence

* `main.tex` (`arXiv:0906.1406v1`):
  - Theorem 2.1, lines 119–182 ($P Q P = 0$):
    `IsIdempotentElem.isDrazinInverseOf_smul_add_of_mul_self_eq_zero`,
    `IsIdempotentElem.isGroupInvertible_smul_add_of_mul_self_eq_zero`,
    `IsIdempotentElem.isDrazinInvertible_smul_add_of_mul_self_eq_zero`,
    `IsIdempotentElem.drazinIndex_smul_add_le_one_of_mul_self_eq_zero`,
    `IsIdempotentElem.drazinInverse_smul_add_of_mul_self_eq_zero`,
    `IsIdempotentElem.drazinInverse_mul_smul_add_of_mul_self_eq_zero`,
    `IsIdempotentElem.drazinIndex_smul_add_eq_zero_iff_of_mul_self_eq_zero`.
  - Theorem 2.2, lines 186–277 ($P Q P = P$):
    `IsIdempotentElem.isDrazinInverseOf_sub_of_mul_self_eq_left`,
    `IsIdempotentElem.isDrazinInvertible_sub_of_mul_self_eq_left`,
    `IsIdempotentElem.drazinInverse_sub_of_mul_self_eq_left`,
    `IsIdempotentElem.drazinIndex_sub_le_three_of_mul_self_eq_left`,
    `IsIdempotentElem.sub_sq_mul_drazinInverse_sub_of_mul_self_eq_left`,
    `IsIdempotentElem.sub_cube_mul_drazinInverse_sub_of_mul_self_eq_left`,
    `IsIdempotentElem.sub_sub_sq_mul_drazinInverse_sub_of_mul_self_eq_left`,
    `IsIdempotentElem.isDrazinInverseOf_smul_add_of_mul_self_eq_left_of_add_ne_zero`,
    `IsIdempotentElem.drazinInverse_smul_add_of_mul_self_eq_left_of_add_ne_zero`,
    `IsIdempotentElem.drazinIndex_smul_add_le_two_of_mul_self_eq_left`,
    `IsIdempotentElem.smul_add_sub_sq_mul_drazinInverse_of_mul_self_eq_left`,
    `IsIdempotentElem.isGroupInvertible_smul_add_iff_of_mul_self_eq_left`,
    `IsIdempotentElem.drazinIndex_smul_add_eq_two_iff_of_mul_self_eq_left`,
    `IsIdempotentElem.isDrazinInverseOf_smul_sub_of_mul_self_eq_left`,
    `IsIdempotentElem.drazinInverse_smul_sub_of_mul_self_eq_left`,
    `IsIdempotentElem.drazinIndex_smul_sub_le_three_of_mul_self_eq_left`,
    `IsIdempotentElem.drazinInverse_smul_add_of_mul_self_eq_left_of_add_eq_zero`,
    `IsIdempotentElem.drazinIndex_smul_add_le_three_of_mul_self_eq_left_of_add_eq_zero`,
    `IsIdempotentElem.isDrazinInvertible_smul_add_of_mul_self_eq_left`,
    `IsIdempotentElem.drazinIndex_smul_add_le_three_of_mul_self_eq_left`,
    `IsIdempotentElem.drazinInverse_smul_add_of_mul_self_eq_left`.
  - Remark 2.3, lines 281–284 ($\mathrm{ind}(a P - a Q) = 3 \iff P + Q P Q \ne P Q + Q P$):
    `IsIdempotentElem.drazinIndex_sub_eq_three_iff_of_mul_self_eq_left`,
    `IsIdempotentElem.smul_sub_cube_mul_drazinInverse_of_mul_self_eq_left`,
    `IsIdempotentElem.smul_sub_sq_of_idempotent`,
    `IsIdempotentElem.drazinIndex_smul_sub_eq_three_iff_of_mul_self_eq_left`.
  - Theorem 2.4, lines 288–334 ($P Q = Q P$):
    `IsIdempotentElem.isDrazinInverseOf_smul_add_of_commute_of_add_ne_zero`,
    `IsIdempotentElem.isDrazinInverseOf_smul_sub_of_commute`,
    `IsIdempotentElem.isGroupInvertible_smul_add_of_commute`,
    `IsIdempotentElem.isDrazinInvertible_smul_add_of_commute`,
    `IsIdempotentElem.drazinIndex_smul_add_le_one_of_commute`,
    `IsIdempotentElem.drazinInverse_smul_add_of_commute_of_add_ne_zero`,
    `IsIdempotentElem.drazinInverse_smul_sub_of_commute`,
    `IsIdempotentElem.drazinInverse_smul_add_of_commute_of_add_eq_zero`,
    `IsIdempotentElem.drazinInverse_smul_add_of_commute`,
    `IsIdempotentElem.drazinInverse_mul_smul_add_of_commute_of_add_ne_zero`,
    `IsIdempotentElem.drazinIndex_smul_add_eq_zero_iff_of_commute_of_add_ne_zero`,
    `IsIdempotentElem.drazinInverse_mul_smul_sub_of_commute`,
    `IsIdempotentElem.drazinIndex_smul_sub_eq_zero_iff_of_commute`,
    `IsIdempotentElem.drazinIndex_smul_sub_eq_zero_iff_nsmul_of_commute`,
    `IsIdempotentElem.drazinIndex_smul_add_eq_zero_iff_of_commute_of_add_eq_zero`.
  - Corollary 2.5, lines 338–348 ($P Q P = Q$):
    `IsIdempotentElem.isGroupInvertible_smul_add_of_mul_self_eq_right`,
    `IsIdempotentElem.isDrazinInvertible_smul_add_of_mul_self_eq_right`,
    `IsIdempotentElem.drazinIndex_smul_add_le_one_of_mul_self_eq_right`,
    `IsIdempotentElem.drazinInverse_smul_add_of_mul_self_eq_right_of_add_ne_zero`,
    `IsIdempotentElem.drazinInverse_smul_sub_of_mul_self_eq_right`,
    `IsIdempotentElem.drazinInverse_smul_add_of_mul_self_eq_right_of_add_eq_zero`,
    `IsIdempotentElem.drazinInverse_smul_add_of_mul_self_eq_right`.
-/

public section

namespace Papers.arxiv_0906_1406

/-! ### Private five-generator and three-generator normal-form helpers -/

section NormalFormHelpers

variable {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A]

private def linComb5 (c₁ c₂ c₃ c₄ c₅ : 𝕜) (P Q : A) : A :=
  c₁ • P + c₂ • Q + c₃ • (P * Q) + c₄ • (Q * P) + c₅ • (Q * P * Q)

private lemma linComb5_congr {x₁ x₂ x₃ x₄ x₅ y₁ y₂ y₃ y₄ y₅ : 𝕜} (P Q : A)
    (h₁ : x₁ = y₁) (h₂ : x₂ = y₂) (h₃ : x₃ = y₃) (h₄ : x₄ = y₄) (h₅ : x₅ = y₅) :
    linComb5 x₁ x₂ x₃ x₄ x₅ P Q = linComb5 y₁ y₂ y₃ y₄ y₅ P Q := by
  subst h₁ h₂ h₃ h₄ h₅
  rfl

private lemma linComb5_mul_of_mul_self_eq_smul {r x₁ x₂ x₃ x₄ x₅ y₁ y₂ y₃ y₄ y₅ : 𝕜} {P Q : A}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQP : P * Q * P = r • P) :
    linComb5 x₁ x₂ x₃ x₄ x₅ P Q * linComb5 y₁ y₂ y₃ y₄ y₅ P Q =
      linComb5
        (x₁ * y₁ + r * (x₁ * y₄ + x₃ * y₁ + x₃ * y₄))
        (x₂ * y₂)
        (x₁ * y₂ + x₁ * y₃ + x₃ * y₂ + r * (x₁ * y₅ + x₃ * y₃ + x₃ * y₅))
        (x₂ * y₁ + x₂ * y₄ + x₄ * y₁ + r * (x₄ * y₄ + x₅ * y₁ + x₅ * y₄))
        (x₂ * y₃ + x₂ * y₅ + x₄ * y₂ + x₄ * y₃ + x₅ * y₂ +
          r * (x₄ * y₅ + x₅ * y₃ + x₅ * y₅))
        P Q := by
  have hPP : P * P = P := hP.eq
  have hQQ : Q * Q = Q := hQ.eq
  have hP_PQ : P * (P * Q) = P * Q := by rw [← mul_assoc, hPP]
  have hP_QP : P * (Q * P) = r • P := by rw [← mul_assoc, hPQP]
  have hP_QPQ : P * (Q * P * Q) = r • (P * Q) := by simp only [← mul_assoc, hPQP, smul_mul_assoc]
  have hQ_PQ : Q * (P * Q) = Q * P * Q := by simp only [mul_assoc]
  have hQ_QP : Q * (Q * P) = Q * P := by rw [← mul_assoc, hQQ]
  have hQ_QPQ : Q * (Q * P * Q) = Q * P * Q := by simp only [← mul_assoc, hQQ]
  have hPQ_Q : (P * Q) * Q = P * Q := by rw [mul_assoc, hQQ]
  have hPQ_PQ : (P * Q) * (P * Q) = r • (P * Q) := by simp only [← mul_assoc, hPQP, smul_mul_assoc]
  have hPQ_QP : (P * Q) * (Q * P) = r • P := by
    calc (P * Q) * (Q * P) = P * (Q * Q) * P := by simp only [mul_assoc]
      _ = r • P := by rw [hQQ, hPQP]
  have hPQ_QPQ : (P * Q) * (Q * P * Q) = r • (P * Q) := by
    calc (P * Q) * (Q * P * Q) = (P * (Q * Q) * P) * Q := by simp only [mul_assoc]
      _ = r • (P * Q) := by rw [hQQ, hPQP, smul_mul_assoc]
  have hQP_P : (Q * P) * P = Q * P := by rw [mul_assoc, hPP]
  have hQP_PQ : (Q * P) * (P * Q) = Q * P * Q := by
    calc (Q * P) * (P * Q) = Q * (P * P) * Q := by simp only [mul_assoc]
      _ = Q * P * Q := by rw [hPP]
  have hQP_QP : (Q * P) * (Q * P) = r • (Q * P) := by
    calc (Q * P) * (Q * P) = Q * (P * Q * P) := by simp only [mul_assoc]
      _ = r • (Q * P) := by rw [hPQP, mul_smul_comm]
  have hQP_QPQ : (Q * P) * (Q * P * Q) = r • (Q * P * Q) := by
    calc (Q * P) * (Q * P * Q) = Q * (P * Q * P) * Q := by simp only [mul_assoc]
      _ = r • (Q * P * Q) := by rw [hPQP, mul_smul_comm, smul_mul_assoc]
  have hQPQ_P : (Q * P * Q) * P = r • (Q * P) := by rw [mul_assoc, hQP_QP]
  have hQPQ_Q : (Q * P * Q) * Q = Q * P * Q := by rw [mul_assoc, hQQ]
  have hQPQ_PQ : (Q * P * Q) * (P * Q) = r • (Q * P * Q) := by
    rw [mul_assoc (Q * P) Q, hQ_PQ, hQP_QPQ]
  have hQPQ_QP : (Q * P * Q) * (Q * P) = r • (Q * P) := by
    rw [mul_assoc (Q * P), hQ_QP, hQP_QP]
  have hQPQ_QPQ : (Q * P * Q) * (Q * P * Q) = r • (Q * P * Q) := by
    rw [mul_assoc (Q * P), hQ_QPQ, hQP_QPQ]
  simp only [linComb5, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
    hPP, hQQ, hPQP, hP_PQ, hP_QP, hP_QPQ, hQ_PQ, hQ_QP, hQ_QPQ,
    hPQ_Q, hPQ_PQ, hPQ_QP, hPQ_QPQ, hQP_P, hQP_PQ, hQP_QP, hQP_QPQ,
    hQPQ_P, hQPQ_Q, hQPQ_PQ, hQPQ_QP, hQPQ_QPQ]
  module

private def linComb3 (c₁ c₂ c₃ : 𝕜) (P Q : A) : A :=
  c₁ • P + c₂ • Q + c₃ • (P * Q)

private lemma linComb3_congr {x₁ x₂ x₃ y₁ y₂ y₃ : 𝕜} (P Q : A)
    (h₁ : x₁ = y₁) (h₂ : x₂ = y₂) (h₃ : x₃ = y₃) :
    linComb3 x₁ x₂ x₃ P Q = linComb3 y₁ y₂ y₃ P Q := by
  subst h₁ h₂ h₃
  rfl

private lemma linComb3_mul_of_commute {x₁ x₂ x₃ y₁ y₂ y₃ : 𝕜} {P Q : A}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hcomm : Commute P Q) :
    linComb3 x₁ x₂ x₃ P Q * linComb3 y₁ y₂ y₃ P Q =
      linComb3 (x₁ * y₁) (x₂ * y₂)
        (x₁ * y₂ + x₂ * y₁ + x₁ * y₃ + x₂ * y₃ + x₃ * y₁ + x₃ * y₂ + x₃ * y₃) P Q := by
  have hPP : P * P = P := hP.eq
  have hQQ : Q * Q = Q := hQ.eq
  have hQP : Q * P = P * Q := hcomm.symm.eq
  have hP_PQ : P * (P * Q) = P * Q := by rw [← mul_assoc, hPP]
  have hQ_PQ : Q * (P * Q) = P * Q := by rw [← mul_assoc, hQP, mul_assoc, hQQ]
  have hPQ_P : (P * Q) * P = P * Q := by rw [mul_assoc, hQP, ← mul_assoc, hPP]
  have hPQ_Q : (P * Q) * Q = P * Q := by rw [mul_assoc, hQQ]
  have hPQ_PQ : (P * Q) * (P * Q) = P * Q := by rw [← mul_assoc, hPQ_P, hPQ_Q]
  simp only [linComb3, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    hPP, hQQ, hQP, hP_PQ, hQ_PQ, hPQ_P, hPQ_Q, hPQ_PQ]
  module

private lemma smul_add_eq_smul_sub_of_add_eq_zero {a b : 𝕜} (hab : a + b = 0) (P Q : A) :
    a • P + b • Q = a • P - a • Q := by
  rw [eq_neg_of_add_eq_zero_right hab, neg_smul, ← sub_eq_add_neg]

end NormalFormHelpers

/-! ### Linear combinations of idempotents with `P * Q * P = 0` -/

section MulSelfEqZero

variable {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A]

/-- For idempotents $P, Q$ in an algebra $A$ over a field $\mathbb{k}$ satisfying $P Q P = 0$ and
nonzero scalars $a, b \in \mathbb{k}$, the linear combination $a \cdot P + b \cdot Q$ has index-$1$
Drazin inverse
$\frac{1}{a} P + \frac{1}{b} Q - (\frac{1}{a} + \frac{1}{b}) P Q -
(\frac{1}{a} + \frac{1}{b}) Q P + (\frac{1}{a} + \frac{2}{b}) Q P Q$. -/
theorem IsIdempotentElem.isDrazinInverseOf_smul_add_of_mul_self_eq_zero {P Q : A} {a b : 𝕜}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQP : P * Q * P = 0)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    IsDrazinInverseOf (a • P + b • Q)
      ((1 / a) • P + (1 / b) • Q - (1 / a + 1 / b) • (P * Q) -
        (1 / a + 1 / b) • (Q * P) + (1 / a + 2 / b) • (Q * P * Q)) 1 := by
  have hr : P * Q * P = (0 : 𝕜) • P := by rw [zero_smul, hPQP]
  have hX : a • P + b • Q = linComb5 a b 0 0 0 P Q := by simp [linComb5]
  set M := (1 / a) • P + (1 / b) • Q - (1 / a + 1 / b) • (P * Q) -
      (1 / a + 1 / b) • (Q * P) + (1 / a + 2 / b) • (Q * P * Q)
  have hM : M = linComb5 (1 / a) (1 / b) (-(1 / a + 1 / b)) (-(1 / a + 1 / b))
      (1 / a + 2 / b) P Q := by simp [M, linComb5]; module
  have hXM : (a • P + b • Q) * M = linComb5 (1 : 𝕜) 1 (-1) (-1) 1 P Q := by
    rw [hX, hM, linComb5_mul_of_mul_self_eq_smul hP hQ hr]
    refine linComb5_congr P Q ?_ ?_ ?_ ?_ ?_ <;> field_simp <;> ring
  have hMX : M * (a • P + b • Q) = linComb5 (1 : 𝕜) 1 (-1) (-1) 1 P Q := by
    rw [hX, hM, linComb5_mul_of_mul_self_eq_smul hP hQ hr]
    refine linComb5_congr P Q ?_ ?_ ?_ ?_ ?_ <;> field_simp <;> ring
  rw [isDrazinInverseOf_iff_pow_succ_mul]
  refine ⟨hXM.trans hMX.symm, ?_, ?_⟩
  · rw [hMX, hM, linComb5_mul_of_mul_self_eq_smul hP hQ hr]
    refine linComb5_congr P Q ?_ ?_ ?_ ?_ ?_ <;> field_simp <;> ring
  · rw [pow_one, sq, mul_assoc, hXM, hX, linComb5_mul_of_mul_self_eq_smul hP hQ hr]
    refine linComb5_congr P Q ?_ ?_ ?_ ?_ ?_ <;> field_simp <;> ring

/-- For idempotents $P, Q$ in an algebra $A$ over a field $\mathbb{k}$ satisfying $P Q P = 0$ and
nonzero scalars $a, b \in \mathbb{k}$, $a \cdot P + b \cdot Q$ is group invertible. -/
theorem IsIdempotentElem.isGroupInvertible_smul_add_of_mul_self_eq_zero {P Q : A} {a b : 𝕜}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQP : P * Q * P = 0)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    IsGroupInvertible (a • P + b • Q) :=
  isGroupInvertible_iff.mpr
    ⟨_, IsIdempotentElem.isDrazinInverseOf_smul_add_of_mul_self_eq_zero hP hQ hPQP ha hb⟩

/-- For idempotents $P, Q$ in an algebra $A$ over a field $\mathbb{k}$ satisfying $P Q P = 0$ and
nonzero scalars $a, b \in \mathbb{k}$, $a \cdot P + b \cdot Q$ is Drazin invertible. -/
theorem IsIdempotentElem.isDrazinInvertible_smul_add_of_mul_self_eq_zero {P Q : A} {a b : 𝕜}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQP : P * Q * P = 0)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    IsDrazinInvertible (a • P + b • Q) :=
  (IsIdempotentElem.isGroupInvertible_smul_add_of_mul_self_eq_zero
    hP hQ hPQP ha hb).isDrazinInvertible

/-- For idempotents $P, Q$ in an algebra $A$ over a field $\mathbb{k}$ satisfying $P Q P = 0$ and
nonzero scalars $a, b \in \mathbb{k}$, $\mathrm{ind}(a \cdot P + b \cdot Q) \le 1$. -/
theorem IsIdempotentElem.drazinIndex_smul_add_le_one_of_mul_self_eq_zero {P Q : A} {a b : 𝕜}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQP : P * Q * P = 0)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    drazinIndex (a • P + b • Q) ≤ 1 :=
  (IsIdempotentElem.isDrazinInverseOf_smul_add_of_mul_self_eq_zero hP hQ hPQP ha hb).drazinIndex_le

/-- Closed-form Drazin inverse of $a \cdot P + b \cdot Q$ for idempotents $P, Q$ satisfying
$P Q P = 0$ and nonzero scalars $a, b \in \mathbb{k}$. -/
theorem IsIdempotentElem.drazinInverse_smul_add_of_mul_self_eq_zero {P Q : A} {a b : 𝕜}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQP : P * Q * P = 0)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    drazinInverse (a • P + b • Q) =
      (1 / a) • P + (1 / b) • Q - (1 / a + 1 / b) • (P * Q) -
        (1 / a + 1 / b) • (Q * P) + (1 / a + 2 / b) • (Q * P * Q) :=
  (IsIdempotentElem.isDrazinInverseOf_smul_add_of_mul_self_eq_zero
    hP hQ hPQP ha hb).eq_drazinInverse.symm

/-- For idempotents $P, Q$ in an algebra $A$ over a field $\mathbb{k}$ satisfying $P Q P = 0$ and
nonzero scalars $a, b \in \mathbb{k}$,
$(a \cdot P + b \cdot Q)^d (a \cdot P + b \cdot Q) = P + Q - P Q - Q P + Q P Q$. -/
theorem IsIdempotentElem.drazinInverse_mul_smul_add_of_mul_self_eq_zero {P Q : A} {a b : 𝕜}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQP : P * Q * P = 0)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    drazinInverse (a • P + b • Q) * (a • P + b • Q) =
      P + Q - P * Q - Q * P + Q * P * Q := by
  have hr : P * Q * P = (0 : 𝕜) • P := by rw [zero_smul, hPQP]
  have hX : a • P + b • Q = linComb5 a b 0 0 0 P Q := by simp [linComb5]
  rw [IsIdempotentElem.drazinInverse_smul_add_of_mul_self_eq_zero hP hQ hPQP ha hb]
  have hM : (1 / a) • P + (1 / b) • Q - (1 / a + 1 / b) • (P * Q) -
      (1 / a + 1 / b) • (Q * P) + (1 / a + 2 / b) • (Q * P * Q) =
      linComb5 (1 / a) (1 / b) (-(1 / a + 1 / b)) (-(1 / a + 1 / b)) (1 / a + 2 / b) P Q := by
    simp [linComb5]; module
  have hRHS : P + Q - P * Q - Q * P + Q * P * Q = linComb5 (1 : 𝕜) 1 (-1) (-1) 1 P Q := by
    simp [linComb5]; abel
  rw [hM, hX, hRHS, linComb5_mul_of_mul_self_eq_smul hP hQ hr]
  refine linComb5_congr P Q ?_ ?_ ?_ ?_ ?_ <;> field_simp <;> ring

/-- For idempotents $P, Q$ in an algebra $A$ over a field $\mathbb{k}$ satisfying $P Q P = 0$ and
nonzero scalars $a, b \in \mathbb{k}$, $\mathrm{ind}(a \cdot P + b \cdot Q) = 0$ if and only if
$P + Q + Q P Q = 1 + P Q + Q P$. -/
theorem IsIdempotentElem.drazinIndex_smul_add_eq_zero_iff_of_mul_self_eq_zero {P Q : A} {a b : 𝕜}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQP : P * Q * P = 0)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    drazinIndex (a • P + b • Q) = 0 ↔ P + Q + Q * P * Q = 1 + P * Q + Q * P := by
  have hd := IsIdempotentElem.isDrazinInvertible_smul_add_of_mul_self_eq_zero hP hQ hPQP ha hb
  rw [IsDrazinInvertible.drazinIndex_eq_zero_iff_drazinInverse_mul_self hd,
    IsIdempotentElem.drazinInverse_mul_smul_add_of_mul_self_eq_zero hP hQ hPQP ha hb]
  refine ⟨fun h ↦ by rw [← h]; abel, fun h ↦ ?_⟩
  calc P + Q - P * Q - Q * P + Q * P * Q
      = (P + Q + Q * P * Q) - P * Q - Q * P := by abel
    _ = (1 + P * Q + Q * P) - P * Q - Q * P := by rw [h]
    _ = 1 := by abel

end MulSelfEqZero

/-! ### Difference and linear combinations of idempotents with `P * Q * P = P` -/

section SubMulSelfEqLeft

variable {A : Type*} [Ring A]

private lemma sub_mul_q_sub_one_q_identities {P Q : A}
    (hQ : IsIdempotentElem Q) (hPQP : P * Q * P = P) :
    (P - Q) * (Q * (P - 1) * Q) = Q - Q * P * Q ∧
      (Q * (P - 1) * Q) * (P - Q) = Q - Q * P * Q ∧
      (P - Q) * (Q - Q * P * Q) = Q * P * Q - Q := by
  have hQQ : Q * Q = Q := hQ.eq
  have hPQPQ : P * Q * P * Q = P * Q := by rw [hPQP]
  have hQPQP : Q * P * Q * P = Q * P := by
    calc Q * P * Q * P = Q * (P * Q * P) := by simp only [mul_assoc]
      _ = Q * P := by rw [hPQP]
  have hM : Q * (P - 1) * Q = Q * P * Q - Q := by
    calc Q * (P - 1) * Q = Q * P * Q - Q * Q := by noncomm_ring
      _ = Q * P * Q - Q := by rw [hQQ]
  refine ⟨?_, ?_, ?_⟩
  · calc (P - Q) * (Q * (P - 1) * Q) = (P - Q) * (Q * P * Q - Q) := by rw [hM]
      _ = P * Q * P * Q - P * Q - (Q * Q) * P * Q + Q * Q := by noncomm_ring
      _ = Q - Q * P * Q := by rw [hPQPQ, hQQ]; abel
  · calc (Q * (P - 1) * Q) * (P - Q) = (Q * P * Q - Q) * (P - Q) := by rw [hM]
      _ = Q * P * Q * P - Q * P * (Q * Q) - Q * P + Q * Q := by noncomm_ring
      _ = Q - Q * P * Q := by rw [hQPQP, hQQ]; abel
  · calc (P - Q) * (Q - Q * P * Q)
        = P * Q - P * Q * P * Q - Q * Q + (Q * Q) * P * Q := by noncomm_ring
      _ = Q * P * Q - Q := by rw [hPQPQ, hQQ]; abel

/-- For idempotents $P, Q$ in a unital ring $A$ satisfying $P Q P = P$, the element
$Q (P - 1) Q$ is an index-$3$ Drazin inverse of $P - Q$. -/
theorem IsIdempotentElem.isDrazinInverseOf_sub_of_mul_self_eq_left {P Q : A}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQP : P * Q * P = P) :
    IsDrazinInverseOf (P - Q) (Q * (P - 1) * Q) 3 := by
  have ⟨hDM, hMD, hDE⟩ := sub_mul_q_sub_one_q_identities hQ hPQP
  have hQQ : Q * Q = Q := hQ.eq
  have hQPQPQ : Q * P * Q * P * Q = Q * P * Q := by
    calc Q * P * Q * P * Q = Q * (P * Q * P) * Q := by simp only [mul_assoc]
      _ = Q * P * Q := by rw [hPQP]
  have hM_eq : Q * (P - 1) * Q = Q * P * Q - Q := by
    calc Q * (P - 1) * Q = Q * P * Q - Q * Q := by noncomm_ring
      _ = Q * P * Q - Q := by rw [hQQ]
  rw [isDrazinInverseOf_iff_pow_succ_mul]
  refine ⟨hDM.trans hMD.symm, ?_, ?_⟩
  · calc (Q * (P - 1) * Q) * (P - Q) * (Q * (P - 1) * Q)
        = (Q - Q * P * Q) * (Q * P * Q - Q) := by rw [hMD, hM_eq]
      _ = (Q * Q) * P * Q - Q * Q - Q * P * (Q * Q) * P * Q + Q * P * (Q * Q) := by noncomm_ring
      _ = Q * P * Q - Q := by rw [hQQ, hQPQPQ]; abel
      _ = Q * (P - 1) * Q := hM_eq.symm
  · have h2 : (P - Q) ^ 2 * (Q * (P - 1) * Q) = Q * P * Q - Q := by
      rw [sq, mul_assoc, hDM, hDE]
    have h3 : (P - Q) ^ 3 * (Q * (P - 1) * Q) = Q - Q * P * Q := by
      calc (P - Q) ^ 3 * (Q * (P - 1) * Q) = (P - Q) * ((P - Q) ^ 2 * (Q * (P - 1) * Q)) := by
            rw [pow_succ', mul_assoc]
        _ = (P - Q) * (Q * P * Q - Q) := by rw [h2]
        _ = -((P - Q) * (Q - Q * P * Q)) := by noncomm_ring
        _ = Q - Q * P * Q := by rw [hDE]; abel
    have h4 : (P - Q) ^ 4 * (Q * (P - 1) * Q) = Q * P * Q - Q := by
      calc (P - Q) ^ 4 * (Q * (P - 1) * Q) = (P - Q) * ((P - Q) ^ 3 * (Q * (P - 1) * Q)) := by
            rw [pow_succ', mul_assoc]
        _ = Q * P * Q - Q := by rw [h3, hDE]
    rw [h4, IsIdempotentElem.sub_cube_eq hP hQ, hPQP]
    abel

/-- For idempotents $P, Q$ in a unital ring $A$ satisfying $P Q P = P$, the difference $P - Q$ is
Drazin invertible. -/
theorem IsIdempotentElem.isDrazinInvertible_sub_of_mul_self_eq_left {P Q : A}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQP : P * Q * P = P) :
    IsDrazinInvertible (P - Q) :=
  ⟨_, 3, IsIdempotentElem.isDrazinInverseOf_sub_of_mul_self_eq_left hP hQ hPQP⟩

/-- For idempotents $P, Q$ in a unital ring $A$ satisfying $P Q P = P$,
$(P - Q)^d = Q (P - 1) Q$. -/
theorem IsIdempotentElem.drazinInverse_sub_of_mul_self_eq_left {P Q : A}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQP : P * Q * P = P) :
    drazinInverse (P - Q) = Q * (P - 1) * Q :=
  (IsIdempotentElem.isDrazinInverseOf_sub_of_mul_self_eq_left hP hQ hPQP).eq_drazinInverse.symm

/-- For idempotents $P, Q$ in a unital ring $A$ satisfying $P Q P = P$,
$\mathrm{ind}(P - Q) \le 3$. -/
theorem IsIdempotentElem.drazinIndex_sub_le_three_of_mul_self_eq_left {P Q : A}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQP : P * Q * P = P) :
    drazinIndex (P - Q) ≤ 3 :=
  (IsIdempotentElem.isDrazinInverseOf_sub_of_mul_self_eq_left hP hQ hPQP).drazinIndex_le

/-- For idempotents $P, Q$ in a unital ring $A$ satisfying $P Q P = P$,
$(P - Q)^2 (P - Q)^d = Q P Q - Q$. -/
theorem IsIdempotentElem.sub_sq_mul_drazinInverse_sub_of_mul_self_eq_left {P Q : A}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQP : P * Q * P = P) :
    (P - Q) ^ 2 * drazinInverse (P - Q) = Q * P * Q - Q := by
  have ⟨hDM, _, hDE⟩ := sub_mul_q_sub_one_q_identities hQ hPQP
  rw [IsIdempotentElem.drazinInverse_sub_of_mul_self_eq_left hP hQ hPQP, sq, mul_assoc, hDM, hDE]

/-- For idempotents $P, Q$ in a unital ring $A$ satisfying $P Q P = P$,
$(P - Q)^3 (P - Q)^d = Q - Q P Q$. -/
theorem IsIdempotentElem.sub_cube_mul_drazinInverse_sub_of_mul_self_eq_left {P Q : A}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQP : P * Q * P = P) :
    (P - Q) ^ 3 * drazinInverse (P - Q) = Q - Q * P * Q := by
  have ⟨_, _, hDE⟩ := sub_mul_q_sub_one_q_identities hQ hPQP
  calc (P - Q) ^ 3 * drazinInverse (P - Q)
      = (P - Q) * ((P - Q) ^ 2 * drazinInverse (P - Q)) := by rw [pow_succ', mul_assoc]
    _ = (P - Q) * (Q * P * Q - Q) := by
          rw [IsIdempotentElem.sub_sq_mul_drazinInverse_sub_of_mul_self_eq_left hP hQ hPQP]
    _ = -((P - Q) * (Q - Q * P * Q)) := by noncomm_ring
    _ = Q - Q * P * Q := by rw [hDE]; abel

/-- For idempotents $P, Q$ in a unital ring $A$ satisfying $P Q P = P$,
$(P - Q) - (P - Q)^2 (P - Q)^d = P - Q P Q$. -/
theorem IsIdempotentElem.sub_sub_sq_mul_drazinInverse_sub_of_mul_self_eq_left {P Q : A}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQP : P * Q * P = P) :
    (P - Q) - (P - Q) ^ 2 * drazinInverse (P - Q) = P - Q * P * Q := by
  rw [IsIdempotentElem.sub_sq_mul_drazinInverse_sub_of_mul_self_eq_left hP hQ hPQP]
  abel

/-- For idempotents $P, Q$ in a unital ring $A$ satisfying $P Q P = P$,
$\mathrm{ind}(P - Q) = 3$ if and only if $P + Q P Q \ne P Q + Q P$. -/
theorem IsIdempotentElem.drazinIndex_sub_eq_three_iff_of_mul_self_eq_left {P Q : A}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQP : P * Q * P = P) :
    drazinIndex (P - Q) = 3 ↔ P + Q * P * Q ≠ P * Q + Q * P := by
  rw [IsDrazinInvertible.drazinIndex_eq_three_iff_of_le_three
      (IsIdempotentElem.isDrazinInvertible_sub_of_mul_self_eq_left hP hQ hPQP)
      (IsIdempotentElem.drazinIndex_sub_le_three_of_mul_self_eq_left hP hQ hPQP),
    IsIdempotentElem.sub_cube_mul_drazinInverse_sub_of_mul_self_eq_left hP hQ hPQP,
    IsIdempotentElem.sub_sq_eq hP hQ]
  refine not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc P + Q * P * Q
        = P * Q + Q * P + Q * P * Q + ((P - P * Q - Q * P + Q) - Q) := by abel
      _ = P * Q + Q * P + Q * P * Q + ((Q - Q * P * Q) - Q) := by rw [← h]
      _ = P * Q + Q * P := by abel
  · calc Q - Q * P * Q = (P * Q + Q * P) - (P + Q * P * Q) + P - P * Q - Q * P + Q := by abel
      _ = (P + Q * P * Q) - (P + Q * P * Q) + P - P * Q - Q * P + Q := by rw [h]
      _ = P - P * Q - Q * P + Q := by abel

end SubMulSelfEqLeft

section SmulSubSq

variable {𝕜 A : Type*} [CommSemiring 𝕜] [Ring A] [Algebra 𝕜 A]

/-- For any two idempotents $P, Q$ in an algebra $A$ over a commutative semiring $\mathbb{k}$ and
any scalar $a \in \mathbb{k}$, $(a \cdot P - a \cdot Q)^2 = a^2 \cdot (P - P Q - Q P + Q)$. -/
theorem IsIdempotentElem.smul_sub_sq_of_idempotent {P Q : A}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (a : 𝕜) :
    (a • P - a • Q) ^ 2 = (a ^ 2) • (P - P * Q - Q * P + Q) := by
  rw [← smul_sub, smul_pow, IsIdempotentElem.sub_sq_eq hP hQ]

end SmulSubSq

section MulSelfEqLeft

variable {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A]

/-- For idempotents $P, Q$ in an algebra $A$ over a field $\mathbb{k}$ satisfying $P Q P = P$ and
scalars $a, b \in \mathbb{k}$ with $b \ne 0$ and $a + b \ne 0$, the element
$\frac{a^2}{(a + b)^3} P + \frac{1}{b} Q + \frac{a b}{(a + b)^3}(P Q + Q P) +
(\frac{b^2}{(a + b)^3} - \frac{1}{b}) Q P Q$ is an index-$2$ Drazin inverse of
$a \cdot P + b \cdot Q$. -/
theorem IsIdempotentElem.isDrazinInverseOf_smul_add_of_mul_self_eq_left_of_add_ne_zero
    {P Q : A} {a b : 𝕜} (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q)
    (hPQP : P * Q * P = P) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    IsDrazinInverseOf (a • P + b • Q)
      ((a ^ 2 / (a + b) ^ 3) • P + (1 / b) • Q + (a * b / (a + b) ^ 3) • (P * Q + Q * P) +
        (b ^ 2 / (a + b) ^ 3 - 1 / b) • (Q * P * Q)) 2 := by
  have hr : P * Q * P = (1 : 𝕜) • P := by rw [one_smul, hPQP]
  have hX : a • P + b • Q = linComb5 a b 0 0 0 P Q := by simp [linComb5]
  set M := (a ^ 2 / (a + b) ^ 3) • P + (1 / b) • Q + (a * b / (a + b) ^ 3) • (P * Q + Q * P) +
      (b ^ 2 / (a + b) ^ 3 - 1 / b) • (Q * P * Q)
  have hM : M = linComb5 (a ^ 2 / (a + b) ^ 3) (1 / b) (a * b / (a + b) ^ 3)
      (a * b / (a + b) ^ 3) (b ^ 2 / (a + b) ^ 3 - 1 / b) P Q := by
    simp [M, linComb5]; module
  have hXM : (a • P + b • Q) * M = linComb5 (a ^ 2 / (a + b) ^ 2) 1 (a * b / (a + b) ^ 2)
      (a * b / (a + b) ^ 2) (b ^ 2 / (a + b) ^ 2 - 1) P Q := by
    rw [hX, hM, linComb5_mul_of_mul_self_eq_smul hP hQ hr]
    refine linComb5_congr P Q ?_ ?_ ?_ ?_ ?_ <;> field_simp <;> ring
  have hMX : M * (a • P + b • Q) = linComb5 (a ^ 2 / (a + b) ^ 2) 1 (a * b / (a + b) ^ 2)
      (a * b / (a + b) ^ 2) (b ^ 2 / (a + b) ^ 2 - 1) P Q := by
    rw [hX, hM, linComb5_mul_of_mul_self_eq_smul hP hQ hr]
    refine linComb5_congr P Q ?_ ?_ ?_ ?_ ?_ <;> field_simp <;> ring
  rw [isDrazinInverseOf_iff_pow_succ_mul]
  refine ⟨hXM.trans hMX.symm, ?_, ?_⟩
  · rw [hMX, hM, linComb5_mul_of_mul_self_eq_smul hP hQ hr]
    refine linComb5_congr P Q ?_ ?_ ?_ ?_ ?_ <;> field_simp <;> ring
  · have hX2 : (a • P + b • Q) ^ 2 = linComb5 (a ^ 2) (b ^ 2) (a * b) (a * b) 0 P Q := by
      rw [sq, hX, linComb5_mul_of_mul_self_eq_smul hP hQ hr]
      refine linComb5_congr P Q ?_ ?_ ?_ ?_ ?_ <;> ring
    rw [pow_succ, mul_assoc, hXM, hX2, linComb5_mul_of_mul_self_eq_smul hP hQ hr]
    refine linComb5_congr P Q ?_ ?_ ?_ ?_ ?_ <;> field_simp <;> ring

/-- Closed-form Drazin inverse of $a \cdot P + b \cdot Q$ for idempotents $P, Q$ satisfying
$P Q P = P$ and scalars $a, b \in \mathbb{k}$ with $b \ne 0$ and $a + b \ne 0$. -/
theorem IsIdempotentElem.drazinInverse_smul_add_of_mul_self_eq_left_of_add_ne_zero
    {P Q : A} {a b : 𝕜} (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q)
    (hPQP : P * Q * P = P) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    drazinInverse (a • P + b • Q) =
      (a ^ 2 / (a + b) ^ 3) • P + (1 / b) • Q + (a * b / (a + b) ^ 3) • (P * Q + Q * P) +
        (b ^ 2 / (a + b) ^ 3 - 1 / b) • (Q * P * Q) :=
  (IsIdempotentElem.isDrazinInverseOf_smul_add_of_mul_self_eq_left_of_add_ne_zero hP
    hQ hPQP hb hab).eq_drazinInverse.symm

/-- For idempotents $P, Q$ in an algebra $A$ over a field $\mathbb{k}$ satisfying $P Q P = P$ and
scalars $a, b \in \mathbb{k}$ with $b \ne 0$ and $a + b \ne 0$,
$\mathrm{ind}(a \cdot P + b \cdot Q) \le 2$. -/
theorem IsIdempotentElem.drazinIndex_smul_add_le_two_of_mul_self_eq_left
    {P Q : A} {a b : 𝕜} (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q)
    (hPQP : P * Q * P = P) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    drazinIndex (a • P + b • Q) ≤ 2 :=
  (IsIdempotentElem.isDrazinInverseOf_smul_add_of_mul_self_eq_left_of_add_ne_zero hP
    hQ hPQP hb hab).drazinIndex_le

/-- Index-$1$ defect identity for $a \cdot P + b \cdot Q$ when $P Q P = P$, $b \ne 0$, and
$a + b \ne 0$:
$(a \cdot P + b \cdot Q) - (a \cdot P + b \cdot Q)^2 (a \cdot P + b \cdot Q)^d =
\frac{a b}{a + b}(P + Q P Q - P Q - Q P)$. -/
theorem IsIdempotentElem.smul_add_sub_sq_mul_drazinInverse_of_mul_self_eq_left
    {P Q : A} {a b : 𝕜} (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q)
    (hPQP : P * Q * P = P) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    (a • P + b • Q) - (a • P + b • Q) ^ 2 * drazinInverse (a • P + b • Q) =
      (a * b / (a + b)) • (P + Q * P * Q - P * Q - Q * P) := by
  have hr : P * Q * P = (1 : 𝕜) • P := by rw [one_smul, hPQP]
  have hX : a • P + b • Q = linComb5 a b 0 0 0 P Q := by simp [linComb5]
  rw [IsIdempotentElem.drazinInverse_smul_add_of_mul_self_eq_left_of_add_ne_zero hP hQ hPQP hb hab]
  set M := (a ^ 2 / (a + b) ^ 3) • P + (1 / b) • Q + (a * b / (a + b) ^ 3) • (P * Q + Q * P) +
      (b ^ 2 / (a + b) ^ 3 - 1 / b) • (Q * P * Q)
  have hM : M = linComb5 (a ^ 2 / (a + b) ^ 3) (1 / b) (a * b / (a + b) ^ 3)
      (a * b / (a + b) ^ 3) (b ^ 2 / (a + b) ^ 3 - 1 / b) P Q := by
    simp [M, linComb5]; module
  have hX2 : (a • P + b • Q) ^ 2 = linComb5 (a ^ 2) (b ^ 2) (a * b) (a * b) 0 P Q := by
    rw [sq, hX, linComb5_mul_of_mul_self_eq_smul hP hQ hr]
    refine linComb5_congr P Q ?_ ?_ ?_ ?_ ?_ <;> ring
  have hX2M : (a • P + b • Q) ^ 2 * M = linComb5 (a ^ 2 / (a + b)) b
      (a * b / (a + b)) (a * b / (a + b)) (-a * b / (a + b)) P Q := by
    rw [hX2, hM, linComb5_mul_of_mul_self_eq_smul hP hQ hr]
    refine linComb5_congr P Q ?_ ?_ ?_ ?_ ?_ <;> field_simp <;> ring
  rw [hX2M]
  simp only [linComb5]
  have ha_sub : a - a ^ 2 / (a + b) = a * b / (a + b) := by field_simp; ring
  have hneg : -(-a * b / (a + b)) = a * b / (a + b) := by ring
  calc (a • P + b • Q) -
        ((a ^ 2 / (a + b)) • P + b • Q + (a * b / (a + b)) • (P * Q) +
          (a * b / (a + b)) • (Q * P) + (-a * b / (a + b)) • (Q * P * Q))
      = (a - a ^ 2 / (a + b)) • P + (-(-a * b / (a + b))) • (Q * P * Q) -
          (a * b / (a + b)) • (P * Q) - (a * b / (a + b)) • (Q * P) := by module
    _ = (a * b / (a + b)) • (P + Q * P * Q - P * Q - Q * P) := by
          rw [ha_sub, hneg]; module

/-- For idempotents $P, Q$ in an algebra $A$ over a field $\mathbb{k}$ satisfying $P Q P = P$ and
nonzero scalars $a, b \in \mathbb{k}$ with $a + b \ne 0$, $a \cdot P + b \cdot Q$ is group
invertible if and only if $P + Q P Q = P Q + Q P$. -/
theorem IsIdempotentElem.isGroupInvertible_smul_add_iff_of_mul_self_eq_left
    {P Q : A} {a b : 𝕜} (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q)
    (hPQP : P * Q * P = P) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    IsGroupInvertible (a • P + b • Q) ↔ P + Q * P * Q = P * Q + Q * P := by
  have hd : IsDrazinInvertible (a • P + b • Q) :=
    ⟨_, 2, IsIdempotentElem.isDrazinInverseOf_smul_add_of_mul_self_eq_left_of_add_ne_zero
      hP hQ hPQP hb hab⟩
  set c := a * b / (a + b)
  have hc : c ≠ 0 := div_ne_zero (mul_ne_zero ha hb) hab
  have hsmul_zero : c • (P + Q * P * Q - P * Q - Q * P) = 0 ↔
      P + Q * P * Q - P * Q - Q * P = 0 :=
    ⟨fun h ↦ by simpa only [inv_smul_smul₀ hc, smul_zero] using congrArg (c⁻¹ • ·) h,
      fun h ↦ by rw [h, smul_zero]⟩
  rw [IsDrazinInvertible.isGroupInvertible_iff_sq_mul_drazinInverse hd, eq_comm, ← sub_eq_zero,
    IsIdempotentElem.smul_add_sub_sq_mul_drazinInverse_of_mul_self_eq_left hP hQ hPQP hb hab,
    hsmul_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc P + Q * P * Q
        = (P + Q * P * Q - P * Q - Q * P) + P * Q + Q * P := by abel
      _ = 0 + P * Q + Q * P := by rw [h]
      _ = P * Q + Q * P := by abel
  · calc P + Q * P * Q - P * Q - Q * P
        = (P + Q * P * Q) - (P * Q + Q * P) := by abel
      _ = (P * Q + Q * P) - (P * Q + Q * P) := by rw [h]
      _ = 0 := sub_self _

/-- For idempotents $P, Q$ in an algebra $A$ over a field $\mathbb{k}$ satisfying $P Q P = P$ and
nonzero scalars $a, b \in \mathbb{k}$ with $a + b \ne 0$,
$\mathrm{ind}(a \cdot P + b \cdot Q) = 2$ if and only if $P + Q P Q \ne P Q + Q P$. -/
theorem IsIdempotentElem.drazinIndex_smul_add_eq_two_iff_of_mul_self_eq_left
    {P Q : A} {a b : 𝕜} (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q)
    (hPQP : P * Q * P = P) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    drazinIndex (a • P + b • Q) = 2 ↔ P + Q * P * Q ≠ P * Q + Q * P := by
  have hd : IsDrazinInvertible (a • P + b • Q) :=
    ⟨_, 2, IsIdempotentElem.isDrazinInverseOf_smul_add_of_mul_self_eq_left_of_add_ne_zero
      hP hQ hPQP hb hab⟩
  rw [IsDrazinInvertible.drazinIndex_eq_two_iff_of_le_two hd
      (IsIdempotentElem.drazinIndex_smul_add_le_two_of_mul_self_eq_left hP hQ hPQP hb hab),
    ne_eq, ← IsDrazinInvertible.isGroupInvertible_iff_sq_mul_drazinInverse hd,
    IsIdempotentElem.isGroupInvertible_smul_add_iff_of_mul_self_eq_left hP hQ hPQP ha hb hab]

/-- For idempotents $P, Q$ in an algebra $A$ over a field $\mathbb{k}$ satisfying $P Q P = P$ and
any nonzero scalar $a \in \mathbb{k}$, $\frac{1}{a} Q (P - 1) Q$ is an index-$3$ Drazin inverse of
$a \cdot P - a \cdot Q$. -/
theorem IsIdempotentElem.isDrazinInverseOf_smul_sub_of_mul_self_eq_left {P Q : A} {a : 𝕜}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQP : P * Q * P = P) (ha : a ≠ 0) :
    IsDrazinInverseOf (a • P - a • Q) ((1 / a) • (Q * (P - 1) * Q)) 3 := by
  rw [← smul_sub, one_div]
  exact IsDrazinInverseOf.smul
    (IsIdempotentElem.isDrazinInverseOf_sub_of_mul_self_eq_left hP hQ hPQP) ha

/-- For idempotents $P, Q$ in an algebra $A$ over a field $\mathbb{k}$ satisfying $P Q P = P$ and
any nonzero scalar $a \in \mathbb{k}$, $(a \cdot P - a \cdot Q)^d = \frac{1}{a} Q (P - 1) Q$. -/
theorem IsIdempotentElem.drazinInverse_smul_sub_of_mul_self_eq_left {P Q : A} {a : 𝕜}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQP : P * Q * P = P) (ha : a ≠ 0) :
    drazinInverse (a • P - a • Q) = (1 / a) • (Q * (P - 1) * Q) :=
  (IsIdempotentElem.isDrazinInverseOf_smul_sub_of_mul_self_eq_left
    hP hQ hPQP ha).eq_drazinInverse.symm

/-- For idempotents $P, Q$ in an algebra $A$ over a field $\mathbb{k}$ satisfying $P Q P = P$ and
any nonzero scalar $a \in \mathbb{k}$, $\mathrm{ind}(a \cdot P - a \cdot Q) \le 3$. -/
theorem IsIdempotentElem.drazinIndex_smul_sub_le_three_of_mul_self_eq_left {P Q : A} {a : 𝕜}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQP : P * Q * P = P) (ha : a ≠ 0) :
    drazinIndex (a • P - a • Q) ≤ 3 := by
  rw [← smul_sub, drazinIndex_smul ha]
  exact IsIdempotentElem.drazinIndex_sub_le_three_of_mul_self_eq_left hP hQ hPQP

/-- Closed-form Drazin inverse of $a \cdot P + b \cdot Q$ for idempotents $P, Q$ satisfying
$P Q P = P$ when $a \ne 0$ and $a + b = 0$. -/
theorem IsIdempotentElem.drazinInverse_smul_add_of_mul_self_eq_left_of_add_eq_zero
    {P Q : A} {a b : 𝕜} (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q)
    (hPQP : P * Q * P = P) (ha : a ≠ 0) (hab : a + b = 0) :
    drazinInverse (a • P + b • Q) = (1 / a) • (Q * (P - 1) * Q) := by
  rw [smul_add_eq_smul_sub_of_add_eq_zero hab,
    IsIdempotentElem.drazinInverse_smul_sub_of_mul_self_eq_left hP hQ hPQP ha]

/-- For idempotents $P, Q$ in an algebra $A$ over a field $\mathbb{k}$ satisfying $P Q P = P$ and
scalars $a, b \in \mathbb{k}$ with $a \ne 0$ and $a + b = 0$,
$\mathrm{ind}(a \cdot P + b \cdot Q) \le 3$. -/
theorem IsIdempotentElem.drazinIndex_smul_add_le_three_of_mul_self_eq_left_of_add_eq_zero
    {P Q : A} {a b : 𝕜} (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q)
    (hPQP : P * Q * P = P) (ha : a ≠ 0) (hab : a + b = 0) :
    drazinIndex (a • P + b • Q) ≤ 3 := by
  rw [smul_add_eq_smul_sub_of_add_eq_zero hab]
  exact IsIdempotentElem.drazinIndex_smul_sub_le_three_of_mul_self_eq_left hP hQ hPQP ha

/-- For idempotents $P, Q$ in an algebra $A$ over a field $\mathbb{k}$ satisfying $P Q P = P$ and
any nonzero scalars $a, b \in \mathbb{k}$, $a \cdot P + b \cdot Q$ is Drazin invertible. -/
theorem IsIdempotentElem.isDrazinInvertible_smul_add_of_mul_self_eq_left {P Q : A} {a b : 𝕜}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQP : P * Q * P = P)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    IsDrazinInvertible (a • P + b • Q) := by
  by_cases hab : a + b = 0
  · rw [smul_add_eq_smul_sub_of_add_eq_zero hab]
    exact ⟨_, 3, IsIdempotentElem.isDrazinInverseOf_smul_sub_of_mul_self_eq_left hP hQ hPQP ha⟩
  · exact ⟨_, 2,
      IsIdempotentElem.isDrazinInverseOf_smul_add_of_mul_self_eq_left_of_add_ne_zero
        hP hQ hPQP hb hab⟩

/-- For idempotents $P, Q$ in an algebra $A$ over a field $\mathbb{k}$ satisfying $P Q P = P$ and
any nonzero scalars $a, b \in \mathbb{k}$, $\mathrm{ind}(a \cdot P + b \cdot Q) \le 3$. -/
theorem IsIdempotentElem.drazinIndex_smul_add_le_three_of_mul_self_eq_left {P Q : A} {a b : 𝕜}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQP : P * Q * P = P)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    drazinIndex (a • P + b • Q) ≤ 3 := by
  by_cases hab : a + b = 0
  · exact IsIdempotentElem.drazinIndex_smul_add_le_three_of_mul_self_eq_left_of_add_eq_zero
      hP hQ hPQP ha hab
  · exact (IsIdempotentElem.drazinIndex_smul_add_le_two_of_mul_self_eq_left
      hP hQ hPQP hb hab).trans (by omega)

/-- Unified piecewise formula for the Drazin inverse of $a \cdot P + b \cdot Q$ for idempotents
$P, Q$ satisfying $P Q P = P$ and nonzero scalars $a, b \in \mathbb{k}$. -/
theorem IsIdempotentElem.drazinInverse_smul_add_of_mul_self_eq_left {P Q : A} {a b : 𝕜}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQP : P * Q * P = P)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    drazinInverse (a • P + b • Q) =
      (by classical exact
        if a + b ≠ 0 then
          (a ^ 2 / (a + b) ^ 3) • P + (1 / b) • Q + (a * b / (a + b) ^ 3) • (P * Q + Q * P) +
            (b ^ 2 / (a + b) ^ 3 - 1 / b) • (Q * P * Q)
        else
          (1 / a) • (Q * (P - 1) * Q)) := by
  by_cases hab : a + b = 0
  · simp [hab,
      IsIdempotentElem.drazinInverse_smul_add_of_mul_self_eq_left_of_add_eq_zero hP hQ hPQP ha hab]
  · simp [hab,
      IsIdempotentElem.drazinInverse_smul_add_of_mul_self_eq_left_of_add_ne_zero hP hQ hPQP hb hab]

/-- For idempotents $P, Q$ in an algebra $A$ over a field $\mathbb{k}$ satisfying $P Q P = P$ and
any nonzero scalar $a \in \mathbb{k}$,
$(a \cdot P - a \cdot Q)^3 (a \cdot P - a \cdot Q)^d = a^2 \cdot (Q - Q P Q)$. -/
theorem IsIdempotentElem.smul_sub_cube_mul_drazinInverse_of_mul_self_eq_left {P Q : A} {a : 𝕜}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQP : P * Q * P = P) (ha : a ≠ 0) :
    (a • P - a • Q) ^ 3 * drazinInverse (a • P - a • Q) = (a ^ 2) • (Q - Q * P * Q) := by
  have ha3 : a ^ 3 * a⁻¹ = a ^ 2 := by field_simp
  rw [← smul_sub, smul_pow, drazinInverse_smul ha, smul_mul_assoc, mul_smul_comm, smul_smul, ha3,
    IsIdempotentElem.sub_cube_mul_drazinInverse_sub_of_mul_self_eq_left hP hQ hPQP]

/-- For idempotents $P, Q$ in an algebra $A$ over a field $\mathbb{k}$ satisfying $P Q P = P$ and
any nonzero scalar $a \in \mathbb{k}$, $\mathrm{ind}(a \cdot P - a \cdot Q) = 3$ if and only if
$P + Q P Q \ne P Q + Q P$. -/
theorem IsIdempotentElem.drazinIndex_smul_sub_eq_three_iff_of_mul_self_eq_left {P Q : A} {a : 𝕜}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQP : P * Q * P = P) (ha : a ≠ 0) :
    drazinIndex (a • P - a • Q) = 3 ↔ P + Q * P * Q ≠ P * Q + Q * P := by
  rw [← smul_sub, drazinIndex_smul ha]
  exact IsIdempotentElem.drazinIndex_sub_eq_three_iff_of_mul_self_eq_left hP hQ hPQP

end MulSelfEqLeft

/-! ### Linear combinations of commuting idempotents (`Commute P Q`) -/

section CommuteIdempotents

variable {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A]

/-- For commuting idempotents $P, Q$ in an algebra $A$ over a field $\mathbb{k}$ and nonzero
scalars $a, b \in \mathbb{k}$ with $a + b \ne 0$, the element
$\frac{1}{a} P + \frac{1}{b} Q + (\frac{1}{a + b} - \frac{1}{a} - \frac{1}{b}) P Q$ is an
index-$1$ Drazin inverse of $a \cdot P + b \cdot Q$. -/
theorem IsIdempotentElem.isDrazinInverseOf_smul_add_of_commute_of_add_ne_zero
    {P Q : A} {a b : 𝕜} (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q)
    (hcomm : Commute P Q) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    IsDrazinInverseOf (a • P + b • Q)
      ((1 / a) • P + (1 / b) • Q + (1 / (a + b) - 1 / a - 1 / b) • (P * Q)) 1 := by
  have hX : a • P + b • Q = linComb3 a b 0 P Q := by simp [linComb3]
  set M := (1 / a) • P + (1 / b) • Q + (1 / (a + b) - 1 / a - 1 / b) • (P * Q)
  have hM : M = linComb3 (1 / a) (1 / b) (1 / (a + b) - 1 / a - 1 / b) P Q := rfl
  have hXM : (a • P + b • Q) * M = linComb3 (1 : 𝕜) 1 (-1) P Q := by
    rw [hX, hM, linComb3_mul_of_commute hP hQ hcomm]
    refine linComb3_congr P Q (by field_simp) (by field_simp) ?_
    field_simp; ring
  have hMX : M * (a • P + b • Q) = linComb3 (1 : 𝕜) 1 (-1) P Q := by
    rw [hX, hM, linComb3_mul_of_commute hP hQ hcomm]
    refine linComb3_congr P Q (by field_simp) (by field_simp) ?_
    field_simp; ring
  rw [isDrazinInverseOf_iff_pow_succ_mul]
  refine ⟨hXM.trans hMX.symm, ?_, ?_⟩
  · rw [hMX, hM, linComb3_mul_of_commute hP hQ hcomm]
    refine linComb3_congr P Q (by field_simp) (by field_simp) ?_
    field_simp; ring
  · rw [pow_one, sq, mul_assoc, hXM, hX, linComb3_mul_of_commute hP hQ hcomm]
    refine linComb3_congr P Q (by field_simp) (by field_simp) ?_
    field_simp; ring

/-- For commuting idempotents $P, Q$ in an algebra $A$ over a field $\mathbb{k}$ and any nonzero
scalar $a \in \mathbb{k}$, $\frac{1}{a}(P - Q)$ is an index-$1$ Drazin inverse of
$a \cdot P - a \cdot Q$. -/
theorem IsIdempotentElem.isDrazinInverseOf_smul_sub_of_commute {P Q : A} {a : 𝕜}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hcomm : Commute P Q) (ha : a ≠ 0) :
    IsDrazinInverseOf (a • P - a • Q) ((1 / a) • (P - Q)) 1 := by
  have hPQP_eq : P * Q * P = Q * P * Q := by
    calc P * Q * P = (P * P) * Q := by rw [mul_assoc, hcomm.symm.eq, ← mul_assoc]
      _ = P * Q := by rw [hP.eq]
      _ = P * (Q * Q) := by rw [hQ.eq]
      _ = (P * Q) * Q := by rw [← mul_assoc]
      _ = Q * P * Q := by rw [hcomm.eq]
  rw [← smul_sub, one_div]
  exact IsDrazinInverseOf.smul
    (IsIdempotentElem.isDrazinInverseOf_sub_self_of_mul_self_eq hP hQ hPQP_eq) ha

/-- For commuting idempotents $P, Q$ in an algebra $A$ over a field $\mathbb{k}$ and any nonzero
scalars $a, b \in \mathbb{k}$, $a \cdot P + b \cdot Q$ is group invertible. -/
theorem IsIdempotentElem.isGroupInvertible_smul_add_of_commute {P Q : A} {a b : 𝕜}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hcomm : Commute P Q)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    IsGroupInvertible (a • P + b • Q) := by
  by_cases hab : a + b = 0
  · rw [smul_add_eq_smul_sub_of_add_eq_zero hab]
    exact ⟨_, IsIdempotentElem.isDrazinInverseOf_smul_sub_of_commute hP hQ hcomm ha⟩
  · exact ⟨_,
      IsIdempotentElem.isDrazinInverseOf_smul_add_of_commute_of_add_ne_zero hP hQ hcomm ha hb hab⟩

/-- For commuting idempotents $P, Q$ in an algebra $A$ over a field $\mathbb{k}$ and any nonzero
scalars $a, b \in \mathbb{k}$, $a \cdot P + b \cdot Q$ is Drazin invertible. -/
theorem IsIdempotentElem.isDrazinInvertible_smul_add_of_commute {P Q : A} {a b : 𝕜}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hcomm : Commute P Q)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    IsDrazinInvertible (a • P + b • Q) :=
  (IsIdempotentElem.isGroupInvertible_smul_add_of_commute hP hQ hcomm ha hb).isDrazinInvertible

/-- For commuting idempotents $P, Q$ in an algebra $A$ over a field $\mathbb{k}$ and any nonzero
scalars $a, b \in \mathbb{k}$, $\mathrm{ind}(a \cdot P + b \cdot Q) \le 1$. -/
theorem IsIdempotentElem.drazinIndex_smul_add_le_one_of_commute {P Q : A} {a b : 𝕜}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hcomm : Commute P Q)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    drazinIndex (a • P + b • Q) ≤ 1 :=
  (isGroupInvertible_iff_isDrazinInvertible_and_drazinIndex_le_one.mp
    (IsIdempotentElem.isGroupInvertible_smul_add_of_commute hP hQ hcomm ha hb)).2

/-- Closed-form Drazin inverse of $a \cdot P + b \cdot Q$ for commuting idempotents $P, Q$ and
nonzero scalars $a, b \in \mathbb{k}$ with $a + b \ne 0$. -/
theorem IsIdempotentElem.drazinInverse_smul_add_of_commute_of_add_ne_zero
    {P Q : A} {a b : 𝕜} (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q)
    (hcomm : Commute P Q) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    drazinInverse (a • P + b • Q) =
      (1 / a) • P + (1 / b) • Q + (1 / (a + b) - 1 / a - 1 / b) • (P * Q) :=
  (IsIdempotentElem.isDrazinInverseOf_smul_add_of_commute_of_add_ne_zero hP
    hQ hcomm ha hb hab).eq_drazinInverse.symm

/-- For commuting idempotents $P, Q$ in an algebra $A$ over a field $\mathbb{k}$ and any nonzero
scalar $a \in \mathbb{k}$, $(a \cdot P - a \cdot Q)^d = \frac{1}{a}(P - Q)$. -/
theorem IsIdempotentElem.drazinInverse_smul_sub_of_commute {P Q : A} {a : 𝕜}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hcomm : Commute P Q) (ha : a ≠ 0) :
    drazinInverse (a • P - a • Q) = (1 / a) • (P - Q) :=
  (IsIdempotentElem.isDrazinInverseOf_smul_sub_of_commute hP hQ hcomm ha).eq_drazinInverse.symm

/-- Closed-form Drazin inverse of $a \cdot P + b \cdot Q$ for commuting idempotents $P, Q$ when
$a \ne 0$ and $a + b = 0$. -/
theorem IsIdempotentElem.drazinInverse_smul_add_of_commute_of_add_eq_zero
    {P Q : A} {a b : 𝕜} (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q)
    (hcomm : Commute P Q) (ha : a ≠ 0) (hab : a + b = 0) :
    drazinInverse (a • P + b • Q) = (1 / a) • (P - Q) := by
  rw [smul_add_eq_smul_sub_of_add_eq_zero hab,
    IsIdempotentElem.drazinInverse_smul_sub_of_commute hP hQ hcomm ha]

/-- Unified piecewise formula for the Drazin inverse of $a \cdot P + b \cdot Q$ for commuting
idempotents $P, Q$ and nonzero scalars $a, b \in \mathbb{k}$. -/
theorem IsIdempotentElem.drazinInverse_smul_add_of_commute {P Q : A} {a b : 𝕜}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hcomm : Commute P Q)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    drazinInverse (a • P + b • Q) =
      (by classical exact
        if a + b ≠ 0 then
          (1 / a) • P + (1 / b) • Q + (1 / (a + b) - 1 / a - 1 / b) • (P * Q)
        else
          (1 / a) • (P - Q)) := by
  by_cases hab : a + b = 0
  · simp [hab, IsIdempotentElem.drazinInverse_smul_add_of_commute_of_add_eq_zero hP hQ hcomm ha hab]
  · simp [hab,
      IsIdempotentElem.drazinInverse_smul_add_of_commute_of_add_ne_zero hP hQ hcomm ha hb hab]

/-- For commuting idempotents $P, Q$ and nonzero scalars $a, b \in \mathbb{k}$ with $a + b \ne 0$,
$(a \cdot P + b \cdot Q)^d (a \cdot P + b \cdot Q) = P + Q - P Q$. -/
theorem IsIdempotentElem.drazinInverse_mul_smul_add_of_commute_of_add_ne_zero
    {P Q : A} {a b : 𝕜} (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q)
    (hcomm : Commute P Q) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    drazinInverse (a • P + b • Q) * (a • P + b • Q) = P + Q - P * Q := by
  have hX : a • P + b • Q = linComb3 a b 0 P Q := by simp [linComb3]
  have hRHS : P + Q - P * Q = linComb3 (1 : 𝕜) 1 (-1) P Q := by simp [linComb3]; abel
  rw [IsIdempotentElem.drazinInverse_smul_add_of_commute_of_add_ne_zero hP hQ hcomm ha hb hab,
    hX, hRHS]
  change linComb3 (1 / a) (1 / b) (1 / (a + b) - 1 / a - 1 / b) P Q * linComb3 a b 0 P Q =
    linComb3 (1 : 𝕜) 1 (-1) P Q
  rw [linComb3_mul_of_commute hP hQ hcomm]
  refine linComb3_congr P Q (by field_simp) (by field_simp) ?_
  field_simp; ring

/-- For commuting idempotents $P, Q$ and nonzero scalars $a, b \in \mathbb{k}$ with $a + b \ne 0$,
$\mathrm{ind}(a \cdot P + b \cdot Q) = 0$ if and only if $P + Q = 1 + P Q$. -/
theorem IsIdempotentElem.drazinIndex_smul_add_eq_zero_iff_of_commute_of_add_ne_zero
    {P Q : A} {a b : 𝕜} (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q)
    (hcomm : Commute P Q) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    drazinIndex (a • P + b • Q) = 0 ↔ P + Q = 1 + P * Q := by
  have hd := IsIdempotentElem.isDrazinInvertible_smul_add_of_commute hP hQ hcomm ha hb
  rw [IsDrazinInvertible.drazinIndex_eq_zero_iff_drazinInverse_mul_self hd,
    IsIdempotentElem.drazinInverse_mul_smul_add_of_commute_of_add_ne_zero hP hQ hcomm ha hb hab,
    sub_eq_iff_eq_add]

/-- For commuting idempotents $P, Q$ and any nonzero scalar $a \in \mathbb{k}$,
$(a \cdot P - a \cdot Q)^d (a \cdot P - a \cdot Q) = P + Q - 2 (P Q)$. -/
theorem IsIdempotentElem.drazinInverse_mul_smul_sub_of_commute {P Q : A} {a : 𝕜}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hcomm : Commute P Q) (ha : a ≠ 0) :
    drazinInverse (a • P - a • Q) * (a • P - a • Q) = P + Q - 2 * (P * Q) := by
  rw [IsIdempotentElem.drazinInverse_smul_sub_of_commute hP hQ hcomm ha, ← smul_sub, one_div,
    smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ ha, one_smul, ← sq,
    IsIdempotentElem.sub_sq_eq hP hQ, hcomm.symm.eq, two_mul]
  abel

/-- For commuting idempotents $P, Q$ and any nonzero scalar $a \in \mathbb{k}$,
$\mathrm{ind}(a \cdot P - a \cdot Q) = 0$ if and only if $P + Q = 1 + 2 (P Q)$. -/
theorem IsIdempotentElem.drazinIndex_smul_sub_eq_zero_iff_of_commute {P Q : A} {a : 𝕜}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hcomm : Commute P Q) (ha : a ≠ 0) :
    drazinIndex (a • P - a • Q) = 0 ↔ P + Q = 1 + 2 * (P * Q) := by
  have hd : IsDrazinInvertible (a • P - a • Q) :=
    ⟨_, 1, IsIdempotentElem.isDrazinInverseOf_smul_sub_of_commute hP hQ hcomm ha⟩
  rw [IsDrazinInvertible.drazinIndex_eq_zero_iff_drazinInverse_mul_self hd,
    IsIdempotentElem.drazinInverse_mul_smul_sub_of_commute hP hQ hcomm ha, sub_eq_iff_eq_add]

/-- Scalar-multiple form of the unit-index criterion for $a \cdot P - a \cdot Q$ when $P$ and $Q$
are commuting idempotents and $a \ne 0$: $\mathrm{ind}(a \cdot P - a \cdot Q) = 0$ if and only if
$P + Q = 1 + 2 \cdot (P Q)$. -/
theorem IsIdempotentElem.drazinIndex_smul_sub_eq_zero_iff_nsmul_of_commute {P Q : A} {a : 𝕜}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hcomm : Commute P Q) (ha : a ≠ 0) :
    drazinIndex (a • P - a • Q) = 0 ↔ P + Q = 1 + 2 • (P * Q) := by
  rw [IsIdempotentElem.drazinIndex_smul_sub_eq_zero_iff_of_commute hP hQ hcomm ha,
    two_smul, two_mul]

/-- For commuting idempotents $P, Q$ and scalars $a, b \in \mathbb{k}$ with $a \ne 0$ and
$a + b = 0$, $\mathrm{ind}(a \cdot P + b \cdot Q) = 0$ if and only if $P + Q = 1 + 2 (P Q)$. -/
theorem IsIdempotentElem.drazinIndex_smul_add_eq_zero_iff_of_commute_of_add_eq_zero
    {P Q : A} {a b : 𝕜} (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q)
    (hcomm : Commute P Q) (ha : a ≠ 0) (hab : a + b = 0) :
    drazinIndex (a • P + b • Q) = 0 ↔ P + Q = 1 + 2 * (P * Q) := by
  rw [smul_add_eq_smul_sub_of_add_eq_zero hab,
    IsIdempotentElem.drazinIndex_smul_sub_eq_zero_iff_of_commute hP hQ hcomm ha]

end CommuteIdempotents

/-! ### Linear combinations of idempotents with `P * Q * P = Q` -/

section MulSelfEqRight

variable {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A]

/-- For idempotents $P, Q$ in an algebra $A$ over a field $\mathbb{k}$ satisfying $P Q P = Q$ and
any nonzero scalars $a, b \in \mathbb{k}$, $a \cdot P + b \cdot Q$ is group invertible. -/
theorem IsIdempotentElem.isGroupInvertible_smul_add_of_mul_self_eq_right {P Q : A} {a b : 𝕜}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQP : P * Q * P = Q)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    IsGroupInvertible (a • P + b • Q) := by
  have ⟨hPQ, hQP⟩ := IsIdempotentElem.mul_eq_right_and_left_of_mul_self_eq hP hPQP
  exact IsIdempotentElem.isGroupInvertible_smul_add_of_commute hP hQ (hPQ.trans hQP.symm) ha hb

/-- For idempotents $P, Q$ in an algebra $A$ over a field $\mathbb{k}$ satisfying $P Q P = Q$ and
any nonzero scalars $a, b \in \mathbb{k}$, $a \cdot P + b \cdot Q$ is Drazin invertible. -/
theorem IsIdempotentElem.isDrazinInvertible_smul_add_of_mul_self_eq_right {P Q : A} {a b : 𝕜}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQP : P * Q * P = Q)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    IsDrazinInvertible (a • P + b • Q) :=
  (IsIdempotentElem.isGroupInvertible_smul_add_of_mul_self_eq_right
    hP hQ hPQP ha hb).isDrazinInvertible

/-- For idempotents $P, Q$ in an algebra $A$ over a field $\mathbb{k}$ satisfying $P Q P = Q$ and
any nonzero scalars $a, b \in \mathbb{k}$, $\mathrm{ind}(a \cdot P + b \cdot Q) \le 1$. -/
theorem IsIdempotentElem.drazinIndex_smul_add_le_one_of_mul_self_eq_right {P Q : A} {a b : 𝕜}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQP : P * Q * P = Q)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    drazinIndex (a • P + b • Q) ≤ 1 :=
  (isGroupInvertible_iff_isDrazinInvertible_and_drazinIndex_le_one.mp
    (IsIdempotentElem.isGroupInvertible_smul_add_of_mul_self_eq_right hP hQ hPQP ha hb)).2

/-- Closed-form Drazin inverse of $a \cdot P + b \cdot Q$ for idempotents $P, Q$ satisfying
$P Q P = Q$ and nonzero scalars $a, b \in \mathbb{k}$ with $a + b \ne 0$:
$(a \cdot P + b \cdot Q)^d = \frac{1}{a} P + (\frac{1}{a + b} - \frac{1}{a}) Q$. -/
theorem IsIdempotentElem.drazinInverse_smul_add_of_mul_self_eq_right_of_add_ne_zero
    {P Q : A} {a b : 𝕜} (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q)
    (hPQP : P * Q * P = Q) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    drazinInverse (a • P + b • Q) = (1 / a) • P + (1 / (a + b) - 1 / a) • Q := by
  have ⟨hPQ, hQP⟩ := IsIdempotentElem.mul_eq_right_and_left_of_mul_self_eq hP hPQP
  rw [IsIdempotentElem.drazinInverse_smul_add_of_commute_of_add_ne_zero
    hP hQ (hPQ.trans hQP.symm) ha hb hab, hPQ]
  module

/-- For idempotents $P, Q$ in an algebra $A$ over a field $\mathbb{k}$ satisfying $P Q P = Q$ and
any nonzero scalar $a \in \mathbb{k}$, $(a \cdot P - a \cdot Q)^d = \frac{1}{a}(P - Q)$. -/
theorem IsIdempotentElem.drazinInverse_smul_sub_of_mul_self_eq_right {P Q : A} {a : 𝕜}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQP : P * Q * P = Q) (ha : a ≠ 0) :
    drazinInverse (a • P - a • Q) = (1 / a) • (P - Q) := by
  have ⟨hPQ, hQP⟩ := IsIdempotentElem.mul_eq_right_and_left_of_mul_self_eq hP hPQP
  exact IsIdempotentElem.drazinInverse_smul_sub_of_commute hP hQ (hPQ.trans hQP.symm) ha

/-- Closed-form Drazin inverse of $a \cdot P + b \cdot Q$ for idempotents $P, Q$ satisfying
$P Q P = Q$ when $a \ne 0$ and $a + b = 0$. -/
theorem IsIdempotentElem.drazinInverse_smul_add_of_mul_self_eq_right_of_add_eq_zero
    {P Q : A} {a b : 𝕜} (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q)
    (hPQP : P * Q * P = Q) (ha : a ≠ 0) (hab : a + b = 0) :
    drazinInverse (a • P + b • Q) = (1 / a) • (P - Q) := by
  rw [smul_add_eq_smul_sub_of_add_eq_zero hab,
    IsIdempotentElem.drazinInverse_smul_sub_of_mul_self_eq_right hP hQ hPQP ha]

/-- Unified piecewise formula for the Drazin inverse of $a \cdot P + b \cdot Q$ for idempotents
$P, Q$ satisfying $P Q P = Q$ and nonzero scalars $a, b \in \mathbb{k}$. -/
theorem IsIdempotentElem.drazinInverse_smul_add_of_mul_self_eq_right {P Q : A} {a b : 𝕜}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQP : P * Q * P = Q)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    drazinInverse (a • P + b • Q) =
      (by classical exact
        if a + b ≠ 0 then
          (1 / a) • P + (1 / (a + b) - 1 / a) • Q
        else
          (1 / a) • (P - Q)) := by
  by_cases hab : a + b = 0
  · simp [hab,
      IsIdempotentElem.drazinInverse_smul_add_of_mul_self_eq_right_of_add_eq_zero hP hQ hPQP ha hab]
  · simp [hab,
      IsIdempotentElem.drazinInverse_smul_add_of_mul_self_eq_right_of_add_ne_zero
        hP hQ hPQP ha hb hab]

end MulSelfEqRight

end Papers.arxiv_0906_1406
