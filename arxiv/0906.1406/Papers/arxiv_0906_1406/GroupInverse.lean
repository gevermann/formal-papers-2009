module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shifang Zhang and Junde Wu,
   "The Drazin inverse of the linear combinations of two idempotents in the Banach algebra",
   arXiv:0906.1406 (v1), https://arxiv.org/abs/0906.1406. Original paper copyright (c) 2009 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_0906_1406.LinearCombinations
public import Papers.arxiv_0906_1406.OperatorModels

/-!
# Group-Inverse Criteria, Revised Theorems, and Concrete Operator Models (`arXiv:0906.1406v1`)

This module formalizes the group-invertibility criteria, revised sum and difference theorems,
characteristic-$2$ sharpness witness, and concrete operator-algebra conclusions from Section 2
(after Remark 2.6) of `arXiv:0906.1406v1` (Shifang Zhang and Junde Wu, *The Drazin inverse of
the linear combinations of two idempotents in the Banach algebra*):

1. **Revised sum/difference theorem under $P Q P = P$ (Theorem 3.2$'$)**:
   - In any unital $\mathbb{k}$-algebra over a field $\mathbb{k}$ of characteristic $0$, $P + Q$
     is Drazin invertible with $\mathrm{ind}(P + Q) \le 2$,
     $$(P + Q)^d = \frac{1}{8} P + Q + \frac{1}{8}(P Q + Q P) - \frac{7}{8} Q P Q,$$
     $(P + Q) - (P + Q)^2 (P + Q)^d = \frac{1}{2}(P + Q P Q - P Q - Q P)$, and $P + Q$ is group
     invertible if and only if $P + Q P Q = P Q + Q P$ (equivalently,
     $\mathrm{ind}(P + Q) = 2 \iff P + Q P Q \ne P Q + Q P$).
   - In any unital ring $A$, $P - Q$ is group invertible if and only if $P = Q P Q$.
   - A characteristic-$2$ sharpness counterexample on `ZMod 2` confirms that the characteristic
     restriction ($2 \ne 0$) is indispensable for the $\frac{1}{8}$-formula.
2. **Revised sum/difference theorem under $P Q P = P Q$ (Theorem 3.3$'$)**:
   - Over a characteristic-$0$ field $\mathbb{k}$, $P + Q$ is group invertible ($\mathrm{ind}(P + Q)
     \le 1$) with $(P + Q)^d = P + Q - 2 Q P - \frac{3}{4} P Q + \frac{5}{4} Q P Q$.
   - In any unital ring $A$, $P - Q$ is Drazin invertible of index $\le 2$ with
     $(P - Q)^d = (P - Q)^2 (P - Q)^d = P - Q - P Q + Q P Q$, and $P - Q$ is group invertible if
     and only if $P Q = Q P Q$ (equivalently, $\mathrm{ind}(P - Q) = 2 \iff P Q \ne Q P Q$).
3. **Example 2.7 and Example 2.8 Drazin and group-inverse conclusions**:
   - On `ell2Quad →L[ℂ] ell2Quad`, `fstBlockProj` and `nilpotentCornerBlock S T` satisfy
     $\mathrm{ind}(P + Q) = 2$, $\neg \mathrm{IsGroupInvertible}(P + Q)$,
     $\mathrm{ind}(P - Q) = 3$, and $\neg \mathrm{IsGroupInvertible}(P - Q)$ whenever $T S \ne 0$
     (including the parameter-free specialization $S = T = 1$).
   - On $\mathbb{C}^5$ and $M_5(\mathbb{C})$, `fin5DiagTwoOp - fin5SubabsorberOp` (and
     `fin5DiagTwoIdempotent - fin5SubabsorberIdempotent`) has exact Drazin index $2$ and fails
     to be group invertible.
4. **Infinite-dimensional complex Banach-$*$ algebra witnesses**:
   Concrete bounded-operator instantiations on `ell2Pair →L[ℂ] ell2Pair` and
   `ell2Quad →L[ℂ] ell2Quad` jointly inhabiting every remaining theorem hypothesis bundle
   (Theorem 2.1 & Remark 2.6(1), Theorem 2.4, Corollary 2.5, and Theorem 3.3$'$).

## Main declarations

All declarations in this module live in `namespace Papers.arxiv_0906_1406`.

* `IsIdempotentElem.isDrazinInvertible_add_of_mul_self_eq_left`,
  `IsIdempotentElem.drazinIndex_add_le_two_of_mul_self_eq_left`,
  `IsIdempotentElem.drazinInverse_add_of_mul_self_eq_left`,
  `IsIdempotentElem.add_sub_sq_mul_drazinInverse_add_of_mul_self_eq_left`,
  `IsIdempotentElem.isGroupInvertible_add_iff_of_mul_self_eq_left`,
  `IsIdempotentElem.drazinIndex_add_eq_two_iff_of_mul_self_eq_left`,
  `IsIdempotentElem.isGroupInvertible_sub_iff_of_mul_self_eq_left`,
  `zmod2_drazinInverse_add_ne_formula`: revised sum/difference results under $P Q P = P$ and
  characteristic-$2$ sharpness.
* `IsIdempotentElem.isDrazinInverseOf_add_one_of_mul_self_eq_mul`,
  `IsIdempotentElem.isGroupInvertible_add_of_mul_self_eq_mul`,
  `IsIdempotentElem.drazinInverse_add_of_mul_self_eq_mul`,
  `IsIdempotentElem.isDrazinInverseOf_sub_two_of_mul_self_eq_mul`,
  `IsIdempotentElem.drazinInverse_sub_of_mul_self_eq_mul`,
  `IsIdempotentElem.sub_sq_mul_drazinInverse_sub_of_mul_self_eq_mul`,
  `IsIdempotentElem.isGroupInvertible_sub_iff_of_mul_self_eq_mul`,
  `IsIdempotentElem.drazinIndex_sub_eq_two_iff_of_mul_self_eq_mul`: revised sum/difference
  results under $P Q P = P Q$.
* `ContinuousLinearMap.drazinInverse_fstBlockProj_add_nilpotentCornerBlock`,
  `ContinuousLinearMap.drazinIndex_fstBlockProj_add_nilpotentCornerBlock`,
  `ContinuousLinearMap.not_isGroupInvertible_fstBlockProj_add_nilpotentCornerBlock`,
  `ContinuousLinearMap.drazinIndex_fstBlockProj_sub_nilpotentCornerBlock`,
  `ContinuousLinearMap.drazinIndex_fstBlockProj_add_nilpotentCornerBlock_one`,
  `ContinuousLinearMap.drazinIndex_fstBlockProj_sub_nilpotentCornerBlock_one`: Example 2.7
  operator conclusions on `ell2Quad`.
* `ContinuousLinearMap.drazinInverse_fin5DiagTwoOp_sub`,
  `ContinuousLinearMap.drazinIndex_fin5DiagTwoOp_sub`,
  `ContinuousLinearMap.not_isGroupInvertible_fin5DiagTwoOp_sub`,
  `Matrix.drazinInverse_fin5DiagTwoIdempotent_sub`,
  `Matrix.drazinIndex_fin5DiagTwoIdempotent_sub`: Example 2.8 conclusions on $B(\mathbb{C}^5)$
  and $M_5(\mathbb{C})$.
* `ContinuousLinearMap.drazinIndex_smul_sndBlockProj_add_upperShearProj`,
  `ContinuousLinearMap.drazinIndex_smul_fstPairProj_add_sndBlockProj`,
  `ContinuousLinearMap.drazinIndex_smul_fstBlockProj_add_prodLpBlock_fstPairProj`,
  `ContinuousLinearMap.isGroupInvertible_lowerShearProj_add_fstPairProj`,
  `ContinuousLinearMap.drazinIndex_lowerShearProj_sub_fstPairProj`: infinite-dimensional complex
  Banach-$*$ algebra witnesses.

## Source correspondence

* `main.tex` (`arXiv:0906.1406v1`):
  - Example 2.7, lines 387–395:
    `ContinuousLinearMap.isDrazinInvertible_fstBlockProj_add_nilpotentCornerBlock`,
    `ContinuousLinearMap.drazinInverse_fstBlockProj_add_nilpotentCornerBlock`,
    `ContinuousLinearMap.fstBlockProj_add_nilpotentCornerBlock_defect`,
    `ContinuousLinearMap.fstBlockProj_add_nilpotentCornerBlock_defect_ne_zero`,
    `ContinuousLinearMap.one_lt_drazinIndex_fstBlockProj_add_nilpotentCornerBlock`,
    `ContinuousLinearMap.drazinIndex_fstBlockProj_add_nilpotentCornerBlock`,
    `ContinuousLinearMap.not_isGroupInvertible_fstBlockProj_add_nilpotentCornerBlock`,
    `ContinuousLinearMap.drazinIndex_fstBlockProj_sub_nilpotentCornerBlock`,
    `ContinuousLinearMap.not_isGroupInvertible_fstBlockProj_sub_nilpotentCornerBlock`,
    `ContinuousLinearMap.drazinIndex_fstBlockProj_add_nilpotentCornerBlock_one`,
    `ContinuousLinearMap.not_isGroupInvertible_fstBlockProj_add_nilpotentCornerBlock_one`,
    `ContinuousLinearMap.drazinIndex_fstBlockProj_sub_nilpotentCornerBlock_one`.
  - Example 2.8, lines 404–410:
    `ContinuousLinearMap.drazinInverse_fin5DiagTwoOp_sub`,
    `ContinuousLinearMap.fin5DiagTwoOp_sub_sq_mul_drazinInverse`,
    `ContinuousLinearMap.fin5DiagTwoOp_sub_sq_mul_drazinInverse_ne`,
    `ContinuousLinearMap.one_lt_drazinIndex_fin5DiagTwoOp_sub`,
    `ContinuousLinearMap.drazinIndex_fin5DiagTwoOp_sub`,
    `ContinuousLinearMap.not_isGroupInvertible_fin5DiagTwoOp_sub`,
    `Matrix.drazinInverse_fin5DiagTwoIdempotent_sub`,
    `Matrix.fin5DiagTwoIdempotent_sub_sq_mul_drazinInverse`,
    `Matrix.fin5DiagTwoIdempotent_sub_sq_mul_drazinInverse_ne`,
    `Matrix.one_lt_drazinIndex_fin5DiagTwoIdempotent_sub`,
    `Matrix.drazinIndex_fin5DiagTwoIdempotent_sub`,
    `Matrix.not_isGroupInvertible_fin5DiagTwoIdempotent_sub`.
  - Theorem 3.2$'$, lines 420–437:
    `IsIdempotentElem.isDrazinInvertible_add_of_mul_self_eq_left`,
    `IsIdempotentElem.drazinIndex_add_le_two_of_mul_self_eq_left`,
    `IsIdempotentElem.drazinInverse_add_of_mul_self_eq_left`,
    `IsIdempotentElem.add_sub_sq_mul_drazinInverse_add_of_mul_self_eq_left`,
    `IsIdempotentElem.isGroupInvertible_add_iff_of_mul_self_eq_left`,
    `IsIdempotentElem.drazinIndex_add_eq_two_iff_of_mul_self_eq_left`,
    `IsIdempotentElem.isGroupInvertible_sub_iff_of_mul_self_eq_left`,
    `zmod2_drazinInverse_add_ne_formula`.
  - Theorem 3.3$'$, lines 445–464 (including Equation (9)):
    `IsIdempotentElem.isDrazinInverseOf_add_one_of_mul_self_eq_mul`,
    `IsIdempotentElem.isGroupInvertible_add_of_mul_self_eq_mul`,
    `IsIdempotentElem.isDrazinInvertible_add_of_mul_self_eq_mul`,
    `IsIdempotentElem.drazinIndex_add_le_one_of_mul_self_eq_mul`,
    `IsIdempotentElem.drazinInverse_add_of_mul_self_eq_mul`,
    `IsIdempotentElem.isDrazinInverseOf_sub_two_of_mul_self_eq_mul`,
    `IsIdempotentElem.isDrazinInvertible_sub_of_mul_self_eq_mul`,
    `IsIdempotentElem.drazinInverse_sub_of_mul_self_eq_mul`,
    `IsIdempotentElem.drazinIndex_sub_le_two_of_mul_self_eq_mul`,
    `IsIdempotentElem.sub_sq_mul_drazinInverse_sub_of_mul_self_eq_mul`,
    `IsIdempotentElem.isGroupInvertible_sub_iff_of_mul_self_eq_mul`,
    `IsIdempotentElem.drazinIndex_sub_eq_two_iff_of_mul_self_eq_mul`.
  - Theorem 2.1 & Remark 2.6(1) (lines 119–126, 351–353), Theorem 2.4 (lines 288–296),
    Corollary 2.5 (lines 341–348), and Theorem 3.3$'$ (lines 445–451) concrete infinite-dimensional
    complex Banach-$*$ algebra instantiations:
    `ContinuousLinearMap.not_commute_sndBlockProj_upperShearProj`,
    `ContinuousLinearMap.drazinIndex_smul_sndBlockProj_add_upperShearProj`,
    `ContinuousLinearMap.drazinInverse_sndBlockProj_sub_upperShearProj`,
    `ContinuousLinearMap.drazinIndex_smul_fstPairProj_add_sndBlockProj`,
    `ContinuousLinearMap.drazinIndex_smul_fstPairProj_sub_sndBlockProj`,
    `ContinuousLinearMap.drazinIndex_smul_fstBlockProj_add_prodLpBlock_fstPairProj`,
    `ContinuousLinearMap.isGroupInvertible_lowerShearProj_add_fstPairProj`,
    `ContinuousLinearMap.drazinIndex_lowerShearProj_sub_fstPairProj`.

## Formalization notes

* **Example 2.7 (`arXiv:0906.1406v1`, `main.tex` lines 382–387)**: On line 382, the block operator
  on $H_2 \oplus H_2$ is written as $Q = \begin{pmatrix} I & A \\ B & 0 \end{pmatrix}$ with zero
  $(2, 2)$ entry, where $A = \begin{pmatrix} S & 0 \\ 0 & 0 \end{pmatrix}$,
  $B = \begin{pmatrix} 0 & 0 \\ T & 0 \end{pmatrix}$, and $TS \ne 0$, and line 387 states
  $Q^2 = Q$. Because $AB = 0$ and $BA = \begin{pmatrix} 0 & 0 \\ TS & 0 \end{pmatrix} \ne 0$,
  squaring the literal operator produces $\begin{pmatrix} I & A \\ B & BA \end{pmatrix} \ne Q$
  (`Papers.arxiv_0906_1406.ContinuousLinearMap.not_isIdempotentElem_zeroCornerBlock`). Setting
  the $(2, 2)$ entry to $BA$
  (`Papers.arxiv_0906_1406.ContinuousLinearMap.nilpotentCornerBlock`) makes $Q^2 = Q$ via
  $(BA)^2 = 0$ and supports all Drazin-index and group-invertibility conclusions on lines 387–395.
-/

public section

namespace Papers.arxiv_0906_1406

/-! ### Sums and differences of idempotents with `P * Q * P = P` -/

section AddMulSelfEqLeft

variable {𝕜 A : Type*} [Field 𝕜] [CharZero 𝕜] [Ring A] [Algebra 𝕜 A]

private lemma add_ne_zero_one_one : (1 : 𝕜) + 1 ≠ 0 := by
  rw [one_add_one_eq_two]
  exact two_ne_zero

include 𝕜 in
/-- For idempotents $P, Q$ in a unital algebra $A$ over a characteristic-$0$ field $\mathbb{k}$
satisfying $P Q P = P$, the sum $P + Q$ is Drazin invertible. -/
theorem IsIdempotentElem.isDrazinInvertible_add_of_mul_self_eq_left {P Q : A}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQP : P * Q * P = P) :
    IsDrazinInvertible (P + Q) := by
  have hd := IsIdempotentElem.isDrazinInverseOf_smul_add_of_mul_self_eq_left_of_add_ne_zero hP
    (a := (1 : 𝕜)) (b := (1 : 𝕜)) hQ hPQP one_ne_zero add_ne_zero_one_one
  rw [one_smul, one_smul] at hd
  exact ⟨_, 2, hd⟩

include 𝕜 in
/-- For idempotents $P, Q$ in a unital algebra $A$ over a characteristic-$0$ field $\mathbb{k}$
satisfying $P Q P = P$, $\mathrm{ind}(P + Q) \le 2$. -/
theorem IsIdempotentElem.drazinIndex_add_le_two_of_mul_self_eq_left {P Q : A}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQP : P * Q * P = P) :
    drazinIndex (P + Q) ≤ 2 := by
  have hle := IsIdempotentElem.drazinIndex_smul_add_le_two_of_mul_self_eq_left hP
    (a := (1 : 𝕜)) (b := (1 : 𝕜)) hQ hPQP one_ne_zero add_ne_zero_one_one
  simpa only [one_smul] using hle

/-- Closed-form Drazin inverse of $P + Q$ for idempotents $P, Q$ in a unital algebra $A$ over a
characteristic-$0$ field $\mathbb{k}$ satisfying $P Q P = P$:
$(P + Q)^d = \frac{1}{8} P + Q + \frac{1}{8}(P Q + Q P) - \frac{7}{8} Q P Q$. -/
theorem IsIdempotentElem.drazinInverse_add_of_mul_self_eq_left {P Q : A}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQP : P * Q * P = P) :
    drazinInverse (P + Q) =
      (1 / 8 : 𝕜) • P + Q + (1 / 8 : 𝕜) • (P * Q + Q * P) - (7 / 8 : 𝕜) • (Q * P * Q) := by
  have h := IsIdempotentElem.drazinInverse_smul_add_of_mul_self_eq_left_of_add_ne_zero hP
    (a := (1 : 𝕜)) (b := (1 : 𝕜)) hQ hPQP one_ne_zero add_ne_zero_one_one
  have hc4 : (1 : 𝕜) ^ 2 / (1 + 1) ^ 3 - 1 / 1 = -(7 / 8) := by norm_num
  have hc1 : (1 : 𝕜) ^ 2 / (1 + 1) ^ 3 = 1 / 8 := by norm_num
  have hc2 : (1 : 𝕜) / 1 = 1 := by norm_num
  have hc3 : (1 : 𝕜) * 1 / (1 + 1) ^ 3 = 1 / 8 := by norm_num
  rw [one_smul, one_smul, hc4, hc1, hc2, hc3, one_smul, neg_smul, ← sub_eq_add_neg] at h
  exact h

/-- Index-$1$ defect identity for $P + Q$ when $P, Q$ are idempotents in a unital algebra $A$ over
a characteristic-$0$ field $\mathbb{k}$ satisfying $P Q P = P$:
$(P + Q) - (P + Q)^2 (P + Q)^d = \frac{1}{2}(P + Q P Q - P Q - Q P)$. -/
theorem IsIdempotentElem.add_sub_sq_mul_drazinInverse_add_of_mul_self_eq_left {P Q : A}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQP : P * Q * P = P) :
    (P + Q) - (P + Q) ^ 2 * drazinInverse (P + Q) =
      (1 / 2 : 𝕜) • (P + Q * P * Q - P * Q - Q * P) := by
  have h := IsIdempotentElem.smul_add_sub_sq_mul_drazinInverse_of_mul_self_eq_left hP
    (a := (1 : 𝕜)) (b := (1 : 𝕜)) hQ hPQP one_ne_zero add_ne_zero_one_one
  have hc : (1 : 𝕜) * 1 / (1 + 1) = 1 / 2 := by norm_num
  simpa only [one_smul, hc] using h

include 𝕜 in
/-- For idempotents $P, Q$ in a unital algebra $A$ over a characteristic-$0$ field $\mathbb{k}$
satisfying $P Q P = P$, $P + Q$ is group invertible if and only if
$P + Q P Q = P Q + Q P$. -/
theorem IsIdempotentElem.isGroupInvertible_add_iff_of_mul_self_eq_left {P Q : A}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQP : P * Q * P = P) :
    IsGroupInvertible (P + Q) ↔ P + Q * P * Q = P * Q + Q * P := by
  have h := IsIdempotentElem.isGroupInvertible_smul_add_iff_of_mul_self_eq_left hP
    (a := (1 : 𝕜)) (b := (1 : 𝕜)) hQ hPQP one_ne_zero one_ne_zero add_ne_zero_one_one
  simpa only [one_smul] using h

include 𝕜 in
/-- For idempotents $P, Q$ in a unital algebra $A$ over a characteristic-$0$ field $\mathbb{k}$
satisfying $P Q P = P$, $\mathrm{ind}(P + Q) = 2$ if and only if
$P + Q P Q \ne P Q + Q P$. -/
theorem IsIdempotentElem.drazinIndex_add_eq_two_iff_of_mul_self_eq_left {P Q : A}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQP : P * Q * P = P) :
    drazinIndex (P + Q) = 2 ↔ P + Q * P * Q ≠ P * Q + Q * P := by
  have h := IsIdempotentElem.drazinIndex_smul_add_eq_two_iff_of_mul_self_eq_left hP
    (a := (1 : 𝕜)) (b := (1 : 𝕜)) hQ hPQP one_ne_zero one_ne_zero add_ne_zero_one_one
  simpa only [one_smul] using h

end AddMulSelfEqLeft

section SubGroupInvMulSelfEqLeft

variable {A : Type*} [Ring A]

/-- For idempotents $P, Q$ in a unital ring $A$ satisfying $P Q P = P$, the difference $P - Q$ is
group invertible if and only if $P = Q P Q$. -/
theorem IsIdempotentElem.isGroupInvertible_sub_iff_of_mul_self_eq_left {P Q : A}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQP : P * Q * P = P) :
    IsGroupInvertible (P - Q) ↔ P = Q * P * Q := by
  have hd := IsIdempotentElem.isDrazinInvertible_sub_of_mul_self_eq_left hP hQ hPQP
  rw [IsDrazinInvertible.isGroupInvertible_iff_sq_mul_drazinInverse hd, eq_comm, ← sub_eq_zero,
    IsIdempotentElem.sub_sub_sq_mul_drazinInverse_sub_of_mul_self_eq_left hP hQ hPQP, sub_eq_zero]

end SubGroupInvMulSelfEqLeft

/-- Characteristic-$2$ sharpness witness on `ZMod 2`: taking $P = Q = 1$ in `ZMod 2` satisfies
$P^2 = P$, $Q^2 = Q$, and $P Q P = P$, yet $(P + Q)^d = 0 \ne 1$ while the $\frac{1}{8}$-formula
evaluates to $1$, showing that the characteristic assumption ($2 \ne 0$) cannot be omitted. -/
theorem zmod2_drazinInverse_add_ne_formula :
    ∃ P Q : ZMod 2, IsIdempotentElem P ∧ IsIdempotentElem Q ∧ P * Q * P = P ∧
      drazinInverse (P + Q) ≠
        (1 / 8 : ZMod 2) • P + Q + (1 / 8 : ZMod 2) • (P * Q + Q * P) -
          (7 / 8 : ZMod 2) • (Q * P * Q) := by
  refine ⟨1, 1, IsIdempotentElem.one, IsIdempotentElem.one, by decide, ?_⟩
  have h0 : (1 : ZMod 2) + 1 = 0 := by decide
  have h8 : (8 : ZMod 2) = 0 := by decide
  rw [h0, drazinInverse_zero, h8, div_zero]
  simp

/-! ### Sums and differences of idempotents with `P * Q * P = P * Q` -/

section MulSelfEqMulHelpers

variable {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A]

private def linComb5Mul (c₁ c₂ c₃ c₄ c₅ : 𝕜) (P Q : A) : A :=
  c₁ • P + c₂ • Q + c₃ • (P * Q) + c₄ • (Q * P) + c₅ • (Q * P * Q)

private lemma linComb5Mul_congr {x₁ x₂ x₃ x₄ x₅ y₁ y₂ y₃ y₄ y₅ : 𝕜} (P Q : A)
    (h₁ : x₁ = y₁) (h₂ : x₂ = y₂) (h₃ : x₃ = y₃) (h₄ : x₄ = y₄) (h₅ : x₅ = y₅) :
    linComb5Mul x₁ x₂ x₃ x₄ x₅ P Q = linComb5Mul y₁ y₂ y₃ y₄ y₅ P Q := by
  subst h₁ h₂ h₃ h₄ h₅
  rfl

private lemma linComb5Mul_mul_of_mul_self_eq_mul {x₁ x₂ x₃ x₄ x₅ y₁ y₂ y₃ y₄ y₅ : 𝕜} {P Q : A}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQP : P * Q * P = P * Q) :
    linComb5Mul x₁ x₂ x₃ x₄ x₅ P Q * linComb5Mul y₁ y₂ y₃ y₄ y₅ P Q =
      linComb5Mul
        (x₁ * y₁)
        (x₂ * y₂)
        (x₁ * (y₂ + y₃ + y₄ + y₅) + x₃ * (y₁ + y₂ + y₃ + y₄ + y₅))
        (x₂ * (y₁ + y₄) + x₄ * y₁)
        (x₂ * (y₃ + y₅) + x₄ * (y₂ + y₃ + y₄ + y₅) + x₅ * (y₁ + y₂ + y₃ + y₄ + y₅))
        P Q := by
  have hPP : P * P = P := hP.eq
  have hQQ : Q * Q = Q := hQ.eq
  have hP_PQ : P * (P * Q) = P * Q := by rw [← mul_assoc, hPP]
  have hP_QP : P * (Q * P) = P * Q := by rw [← mul_assoc, hPQP]
  have hP_QPQ : P * (Q * P * Q) = P * Q := by rw [← mul_assoc, ← mul_assoc, hPQP, mul_assoc, hQQ]
  have hQ_PQ : Q * (P * Q) = Q * P * Q := (mul_assoc Q P Q).symm
  have hQ_QP : Q * (Q * P) = Q * P := by rw [← mul_assoc, hQQ]
  have hQ_QPQ : Q * (Q * P * Q) = Q * P * Q := by simp only [← mul_assoc, hQQ]
  have hPQ_P : (P * Q) * P = P * Q := hPQP
  have hPQ_Q : (P * Q) * Q = P * Q := by rw [mul_assoc, hQQ]
  have hPQ_PQ : (P * Q) * (P * Q) = P * Q := by rw [← mul_assoc, hPQ_P, hPQ_Q]
  have hPQ_QP : (P * Q) * (Q * P) = P * Q := by
    calc (P * Q) * (Q * P) = P * (Q * Q) * P := by simp only [mul_assoc]
      _ = P * Q := by rw [hQQ, hPQP]
  have hPQ_QPQ : (P * Q) * (Q * P * Q) = P * Q := by
    calc (P * Q) * (Q * P * Q) = (P * (Q * Q) * P) * Q := by simp only [mul_assoc]
      _ = P * Q := by rw [hQQ, hPQP, mul_assoc, hQQ]
  have hQP_P : (Q * P) * P = Q * P := by rw [mul_assoc, hPP]
  have hQP_PQ : (Q * P) * (P * Q) = Q * P * Q := by
    calc (Q * P) * (P * Q) = Q * (P * P) * Q := by simp only [mul_assoc]
      _ = Q * P * Q := by rw [hPP]
  have hQP_QP : (Q * P) * (Q * P) = Q * P * Q := by
    calc (Q * P) * (Q * P) = Q * (P * Q * P) := by simp only [mul_assoc]
      _ = Q * P * Q := by rw [hPQP, mul_assoc]
  have hQP_QPQ : (Q * P) * (Q * P * Q) = Q * P * Q := by
    calc (Q * P) * (Q * P * Q) = Q * (P * Q * P) * Q := by simp only [mul_assoc]
      _ = Q * P * Q := by rw [hPQP, ← mul_assoc Q P Q, mul_assoc (Q * P) Q Q, hQQ]
  have hQPQ_P : (Q * P * Q) * P = Q * P * Q := by rw [mul_assoc, hQP_QP]
  have hQPQ_Q : (Q * P * Q) * Q = Q * P * Q := by rw [mul_assoc, hQQ]
  have hQPQ_PQ : (Q * P * Q) * (P * Q) = Q * P * Q := by
    rw [mul_assoc (Q * P) Q, hQ_PQ, hQP_QPQ]
  have hQPQ_QP : (Q * P * Q) * (Q * P) = Q * P * Q := by
    rw [mul_assoc (Q * P), hQ_QP, hQP_QP]
  have hQPQ_QPQ : (Q * P * Q) * (Q * P * Q) = Q * P * Q := by
    rw [mul_assoc (Q * P), hQ_QPQ, hQP_QPQ]
  simp only [linComb5Mul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    hPP, hQQ, hP_PQ, hP_QP, hP_QPQ, hQ_PQ, hQ_QP, hQ_QPQ,
    hPQ_P, hPQ_Q, hPQ_PQ, hPQ_QP, hPQ_QPQ, hQP_P, hQP_PQ, hQP_QP, hQP_QPQ,
    hQPQ_P, hQPQ_Q, hQPQ_PQ, hQPQ_QP, hQPQ_QPQ]
  module

private lemma two_smul_eq_cast_smul (x : A) : 2 • x = (2 : 𝕜) • x := by
  rw [two_smul, two_smul]

end MulSelfEqMulHelpers

section AddMulSelfEqMul

variable {𝕜 A : Type*} [Field 𝕜] [CharZero 𝕜] [Ring A] [Algebra 𝕜 A]

/-- For idempotents $P, Q$ in a unital algebra $A$ over a characteristic-$0$ field $\mathbb{k}$
satisfying $P Q P = P Q$, the element
$P + Q - 2 Q P - \frac{3}{4} P Q + \frac{5}{4} Q P Q$ is an index-$1$ Drazin inverse of
$P + Q$. -/
theorem IsIdempotentElem.isDrazinInverseOf_add_one_of_mul_self_eq_mul {P Q : A}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQP : P * Q * P = P * Q) :
    IsDrazinInverseOf (P + Q)
      (P + Q - 2 • (Q * P) - (3 / 4 : 𝕜) • (P * Q) + (5 / 4 : 𝕜) • (Q * P * Q)) 1 := by
  have hX : P + Q = linComb5Mul (1 : 𝕜) 1 0 0 0 P Q := by simp [linComb5Mul]
  set M := P + Q - 2 • (Q * P) - (3 / 4 : 𝕜) • (P * Q) + (5 / 4 : 𝕜) • (Q * P * Q)
  have hM : M = linComb5Mul (1 : 𝕜) 1 (-(3 / 4)) (-2) (5 / 4) P Q := by
    simp only [M, linComb5Mul, two_smul_eq_cast_smul (𝕜 := 𝕜)]
    module
  have hXM : (P + Q) * M = linComb5Mul (1 : 𝕜) 1 (-(1 / 2)) (-1) (1 / 2) P Q := by
    rw [hX, hM, linComb5Mul_mul_of_mul_self_eq_mul hP hQ hPQP]
    refine linComb5Mul_congr P Q ?_ ?_ ?_ ?_ ?_ <;> norm_num
  have hMX : M * (P + Q) = linComb5Mul (1 : 𝕜) 1 (-(1 / 2)) (-1) (1 / 2) P Q := by
    rw [hX, hM, linComb5Mul_mul_of_mul_self_eq_mul hP hQ hPQP]
    refine linComb5Mul_congr P Q ?_ ?_ ?_ ?_ ?_ <;> norm_num
  rw [isDrazinInverseOf_iff_pow_succ_mul]
  refine ⟨hXM.trans hMX.symm, ?_, ?_⟩
  · rw [hMX, hM, linComb5Mul_mul_of_mul_self_eq_mul hP hQ hPQP]
    refine linComb5Mul_congr P Q ?_ ?_ ?_ ?_ ?_ <;> norm_num
  · rw [pow_one, sq, mul_assoc, hXM, hX, linComb5Mul_mul_of_mul_self_eq_mul hP hQ hPQP]
    refine linComb5Mul_congr P Q ?_ ?_ ?_ ?_ ?_ <;> norm_num

include 𝕜 in
/-- For idempotents $P, Q$ in a unital algebra $A$ over a characteristic-$0$ field $\mathbb{k}$
satisfying $P Q P = P Q$, the sum $P + Q$ is group invertible. -/
theorem IsIdempotentElem.isGroupInvertible_add_of_mul_self_eq_mul {P Q : A}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQP : P * Q * P = P * Q) :
    IsGroupInvertible (P + Q) :=
  isGroupInvertible_iff.mpr
    ⟨_, IsIdempotentElem.isDrazinInverseOf_add_one_of_mul_self_eq_mul hP (𝕜 := 𝕜) hQ hPQP⟩

include 𝕜 in
/-- For idempotents $P, Q$ in a unital algebra $A$ over a characteristic-$0$ field $\mathbb{k}$
satisfying $P Q P = P Q$, the sum $P + Q$ is Drazin invertible. -/
theorem IsIdempotentElem.isDrazinInvertible_add_of_mul_self_eq_mul {P Q : A}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQP : P * Q * P = P * Q) :
    IsDrazinInvertible (P + Q) :=
  (IsIdempotentElem.isGroupInvertible_add_of_mul_self_eq_mul hP (𝕜 := 𝕜) hQ hPQP).isDrazinInvertible

include 𝕜 in
/-- For idempotents $P, Q$ in a unital algebra $A$ over a characteristic-$0$ field $\mathbb{k}$
satisfying $P Q P = P Q$, $\mathrm{ind}(P + Q) \le 1$. -/
theorem IsIdempotentElem.drazinIndex_add_le_one_of_mul_self_eq_mul {P Q : A}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQP : P * Q * P = P * Q) :
    drazinIndex (P + Q) ≤ 1 :=
  (IsIdempotentElem.isDrazinInverseOf_add_one_of_mul_self_eq_mul hP (𝕜 := 𝕜) hQ hPQP).drazinIndex_le

/-- Closed-form Drazin (group) inverse of $P + Q$ for idempotents $P, Q$ in a unital algebra $A$
over a characteristic-$0$ field $\mathbb{k}$ satisfying $P Q P = P Q$:
$(P + Q)^d = P + Q - 2 Q P - \frac{3}{4} P Q + \frac{5}{4} Q P Q$. -/
theorem IsIdempotentElem.drazinInverse_add_of_mul_self_eq_mul {P Q : A}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQP : P * Q * P = P * Q) :
    drazinInverse (P + Q) =
      P + Q - 2 • (Q * P) - (3 / 4 : 𝕜) • (P * Q) + (5 / 4 : 𝕜) • (Q * P * Q) :=
  (IsIdempotentElem.isDrazinInverseOf_add_one_of_mul_self_eq_mul
    hP (𝕜 := 𝕜) hQ hPQP).eq_drazinInverse.symm

end AddMulSelfEqMul

section SubMulSelfEqMul

variable {A : Type*} [Ring A]

private lemma sub_mul_sub_pq_add_qpq_identities {P Q : A}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQP : P * Q * P = P * Q) :
    (P - Q) * (P - Q - P * Q + Q * P * Q) = P - P * Q - Q * P + Q ∧
      (P - Q - P * Q + Q * P * Q) * (P - Q) = P - P * Q - Q * P + Q ∧
      (P - Q - P * Q + Q * P * Q) * (P - P * Q - Q * P + Q) = P - Q - P * Q + Q * P * Q ∧
      (P - Q) * (P - P * Q - Q * P + Q) = P - Q - P * Q + Q * P * Q := by
  have hPP : P * P = P := hP.eq
  have hQQ : Q * Q = Q := hQ.eq
  have hP_PQ : P * (P * Q) = P * Q := by rw [← mul_assoc, hPP]
  have hP_QP : P * (Q * P) = P * Q := by rw [← mul_assoc, hPQP]
  have hP_QPQ : P * (Q * P * Q) = P * Q := by rw [← mul_assoc, ← mul_assoc, hPQP, mul_assoc, hQQ]
  have hQ_PQ : Q * (P * Q) = Q * P * Q := (mul_assoc Q P Q).symm
  have hQ_QP : Q * (Q * P) = Q * P := by rw [← mul_assoc, hQQ]
  have hQ_QPQ : Q * (Q * P * Q) = Q * P * Q := by simp only [← mul_assoc, hQQ]
  have hPQ_P : P * Q * P = P * Q := hPQP
  have hPQ_Q : P * Q * Q = P * Q := by rw [mul_assoc, hQQ]
  have hPQ_PQ : (P * Q) * (P * Q) = P * Q := by rw [← mul_assoc, hPQP, hPQ_Q]
  have hPQ_QP : (P * Q) * (Q * P) = P * Q := by
    calc (P * Q) * (Q * P) = P * (Q * Q) * P := by simp only [mul_assoc]
      _ = P * Q := by rw [hQQ, hPQP]
  have hQP_P : (Q * P) * P = Q * P := by rw [mul_assoc, hPP]
  have hQP_PQ : (Q * P) * (P * Q) = Q * P * Q := by
    calc (Q * P) * (P * Q) = Q * (P * P) * Q := by simp only [mul_assoc]
      _ = Q * P * Q := by rw [hPP]
  have hQP_QP : (Q * P) * (Q * P) = Q * P * Q := by
    calc (Q * P) * (Q * P) = Q * (P * Q * P) := by simp only [mul_assoc]
      _ = Q * P * Q := by rw [hPQP, mul_assoc]
  have hQPQ_P : (Q * P * Q) * P = Q * P * Q := by rw [mul_assoc, hQP_QP]
  have hQPQ_Q : (Q * P * Q) * Q = Q * P * Q := by rw [mul_assoc, hQQ]
  have hQPQ_PQ : (Q * P * Q) * (P * Q) = Q * P * Q := by
    calc (Q * P * Q) * (P * Q) = (Q * P * Q * P) * Q := by simp only [mul_assoc]
      _ = Q * P * Q := by rw [hQPQ_P, mul_assoc, hQQ]
  have hQPQ_QP : (Q * P * Q) * (Q * P) = Q * P * Q := by
    calc (Q * P * Q) * (Q * P) = Q * P * (Q * Q) * P := by simp only [mul_assoc]
      _ = Q * P * Q := by rw [hQQ, hQPQ_P]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (P - Q) * (P - Q - P * Q + Q * P * Q)
        = P * P - P * Q - P * (P * Q) + P * (Q * P * Q) -
            (Q * P - Q * Q - Q * (P * Q) + Q * (Q * P * Q)) := by noncomm_ring
      _ = P - P * Q - Q * P + Q := by
            rw [hPP, hP_PQ, hP_QPQ, hQQ, hQ_PQ, hQ_QPQ]
            abel
  · calc (P - Q - P * Q + Q * P * Q) * (P - Q)
        = P * P - P * Q - (Q * P - Q * Q) - (P * Q * P - P * Q * Q) +
            ((Q * P * Q) * P - (Q * P * Q) * Q) := by noncomm_ring
      _ = P - P * Q - Q * P + Q := by
            rw [hPP, hQQ, hPQ_P, hPQ_Q, hQPQ_P, hQPQ_Q]
            abel
  · calc (P - Q - P * Q + Q * P * Q) * (P - P * Q - Q * P + Q)
        = (P * P - P * (P * Q) - P * (Q * P) + P * Q) -
            (Q * P - Q * (P * Q) - Q * (Q * P) + Q * Q) -
            (P * Q * P - (P * Q) * (P * Q) - (P * Q) * (Q * P) + P * Q * Q) +
            ((Q * P * Q) * P - (Q * P * Q) * (P * Q) - (Q * P * Q) * (Q * P) +
              (Q * P * Q) * Q) := by noncomm_ring
      _ = P - Q - P * Q + Q * P * Q := by
            rw [hPP, hP_PQ, hP_QP, hQ_PQ, hQ_QP, hQQ,
              hPQ_P, hPQ_PQ, hPQ_QP, hPQ_Q, hQPQ_P, hQPQ_PQ, hQPQ_QP, hQPQ_Q]
            abel
  · calc (P - Q) * (P - P * Q - Q * P + Q)
        = (P * P - P * (P * Q) - P * (Q * P) + P * Q) -
            (Q * P - Q * (P * Q) - Q * (Q * P) + Q * Q) := by noncomm_ring
      _ = P - Q - P * Q + Q * P * Q := by
            rw [hPP, hP_PQ, hP_QP, hQ_PQ, hQ_QP, hQQ]
            abel

/-- For idempotents $P, Q$ in a unital ring $A$ satisfying $P Q P = P Q$, the element
$P - Q - P Q + Q P Q$ is an index-$2$ Drazin inverse of $P - Q$. -/
theorem IsIdempotentElem.isDrazinInverseOf_sub_two_of_mul_self_eq_mul {P Q : A}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQP : P * Q * P = P * Q) :
    IsDrazinInverseOf (P - Q) (P - Q - P * Q + Q * P * Q) 2 := by
  have ⟨hDN, hND, hNDN, hDDN⟩ := sub_mul_sub_pq_add_qpq_identities hP hQ hPQP
  rw [isDrazinInverseOf_iff_pow_succ_mul]
  refine ⟨hDN.trans hND.symm, ?_, ?_⟩
  · rw [mul_assoc, hDN, hNDN]
  · calc (P - Q) ^ (2 + 1) * (P - Q - P * Q + Q * P * Q)
        = (P - Q) * ((P - Q) * ((P - Q) * (P - Q - P * Q + Q * P * Q))) := by
            rw [pow_succ', pow_succ', pow_one, mul_assoc, mul_assoc]
      _ = (P - Q) * (P - Q - P * Q + Q * P * Q) := by conv_lhs => rw [hDN, hDDN]
      _ = (P - Q) ^ 2 := by rw [hDN, IsIdempotentElem.sub_sq_eq hP hQ]

/-- For idempotents $P, Q$ in a unital ring $A$ satisfying $P Q P = P Q$, the difference $P - Q$
is Drazin invertible. -/
theorem IsIdempotentElem.isDrazinInvertible_sub_of_mul_self_eq_mul {P Q : A}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQP : P * Q * P = P * Q) :
    IsDrazinInvertible (P - Q) :=
  ⟨_, 2, IsIdempotentElem.isDrazinInverseOf_sub_two_of_mul_self_eq_mul hP hQ hPQP⟩

/-- For idempotents $P, Q$ in a unital ring $A$ satisfying $P Q P = P Q$,
$(P - Q)^d = P - Q - P Q + Q P Q$. -/
theorem IsIdempotentElem.drazinInverse_sub_of_mul_self_eq_mul {P Q : A}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQP : P * Q * P = P * Q) :
    drazinInverse (P - Q) = P - Q - P * Q + Q * P * Q :=
  (IsIdempotentElem.isDrazinInverseOf_sub_two_of_mul_self_eq_mul hP hQ hPQP).eq_drazinInverse.symm

/-- For idempotents $P, Q$ in a unital ring $A$ satisfying $P Q P = P Q$,
$\mathrm{ind}(P - Q) \le 2$. -/
theorem IsIdempotentElem.drazinIndex_sub_le_two_of_mul_self_eq_mul {P Q : A}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQP : P * Q * P = P * Q) :
    drazinIndex (P - Q) ≤ 2 :=
  (IsIdempotentElem.isDrazinInverseOf_sub_two_of_mul_self_eq_mul hP hQ hPQP).drazinIndex_le

/-- For idempotents $P, Q$ in a unital ring $A$ satisfying $P Q P = P Q$,
$(P - Q)^2 (P - Q)^d = P - Q - P Q + Q P Q$. -/
theorem IsIdempotentElem.sub_sq_mul_drazinInverse_sub_of_mul_self_eq_mul {P Q : A}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQP : P * Q * P = P * Q) :
    (P - Q) ^ 2 * drazinInverse (P - Q) = P - Q - P * Q + Q * P * Q := by
  have ⟨hDN, _, _, hDDN⟩ := sub_mul_sub_pq_add_qpq_identities hP hQ hPQP
  rw [IsIdempotentElem.drazinInverse_sub_of_mul_self_eq_mul hP hQ hPQP, sq, mul_assoc, hDN, hDDN]

/-- For idempotents $P, Q$ in a unital ring $A$ satisfying $P Q P = P Q$, $P - Q$ is group
invertible if and only if $P Q = Q P Q$. -/
theorem IsIdempotentElem.isGroupInvertible_sub_iff_of_mul_self_eq_mul {P Q : A}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQP : P * Q * P = P * Q) :
    IsGroupInvertible (P - Q) ↔ P * Q = Q * P * Q := by
  have hd := IsIdempotentElem.isDrazinInvertible_sub_of_mul_self_eq_mul hP hQ hPQP
  rw [IsDrazinInvertible.isGroupInvertible_iff_sq_mul_drazinInverse hd,
    IsIdempotentElem.sub_sq_mul_drazinInverse_sub_of_mul_self_eq_mul hP hQ hPQP]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' : Q * P * Q - P * Q = 0 := by
      calc Q * P * Q - P * Q = (P - Q - P * Q + Q * P * Q) - (P - Q) := by abel
        _ = 0 := sub_eq_zero.mpr h
    exact (sub_eq_zero.mp h').symm
  · rw [← h]
    abel

/-- For idempotents $P, Q$ in a unital ring $A$ satisfying $P Q P = P Q$,
$\mathrm{ind}(P - Q) = 2$ if and only if $P Q \ne Q P Q$. -/
theorem IsIdempotentElem.drazinIndex_sub_eq_two_iff_of_mul_self_eq_mul {P Q : A}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQP : P * Q * P = P * Q) :
    drazinIndex (P - Q) = 2 ↔ P * Q ≠ Q * P * Q := by
  have hd := IsIdempotentElem.isDrazinInvertible_sub_of_mul_self_eq_mul hP hQ hPQP
  rw [IsDrazinInvertible.drazinIndex_eq_two_iff_of_le_two hd
      (IsIdempotentElem.drazinIndex_sub_le_two_of_mul_self_eq_mul hP hQ hPQP),
    ne_eq, ← IsDrazinInvertible.isGroupInvertible_iff_sq_mul_drazinInverse hd,
    IsIdempotentElem.isGroupInvertible_sub_iff_of_mul_self_eq_mul hP hQ hPQP]

end SubMulSelfEqMul

/-! ### Drazin and group-inverse conclusions on $B(H_2 \oplus_2 H_2)$ -/

namespace ContinuousLinearMap

/-- On `ell2Quad`, the sum `fstBlockProj + nilpotentCornerBlock S T` is Drazin invertible. -/
theorem isDrazinInvertible_fstBlockProj_add_nilpotentCornerBlock
    (S T : ell2Space →L[ℂ] ell2Space) :
    IsDrazinInvertible (fstBlockProj + nilpotentCornerBlock S T) :=
  IsIdempotentElem.isDrazinInvertible_add_of_mul_self_eq_left isIdempotentElem_fstBlockProj (𝕜 := ℂ)
    (isIdempotentElem_nilpotentCornerBlock S T)
    (fstBlockProj_mul_nilpotentCornerBlock_mul_fstBlockProj S T)

/-- Closed-form Drazin inverse of `fstBlockProj + nilpotentCornerBlock S T` on `ell2Quad`. -/
theorem drazinInverse_fstBlockProj_add_nilpotentCornerBlock
    (S T : ell2Space →L[ℂ] ell2Space) :
    drazinInverse (fstBlockProj + nilpotentCornerBlock S T) =
      (1 / 8 : ℂ) • fstBlockProj + nilpotentCornerBlock S T +
        (1 / 8 : ℂ) •
          (fstBlockProj * nilpotentCornerBlock S T + nilpotentCornerBlock S T * fstBlockProj) -
        (7 / 8 : ℂ) •
          (nilpotentCornerBlock S T * fstBlockProj * nilpotentCornerBlock S T) :=
  IsIdempotentElem.drazinInverse_add_of_mul_self_eq_left isIdempotentElem_fstBlockProj
    (isIdempotentElem_nilpotentCornerBlock S T)
    (fstBlockProj_mul_nilpotentCornerBlock_mul_fstBlockProj S T)

/-- For `P = fstBlockProj` and `Q = nilpotentCornerBlock S T` on `ell2Quad`, the index-$1$ defect
$(P + Q) - (P + Q)^2 (P + Q)^d$ equals
$\frac{1}{2} \cdot \mathrm{prodLpBlock}(0, 0, 0, \mathrm{lowerLeftBlock}(T)$
$\mathrm{upperLeftBlock}(S))$. -/
theorem fstBlockProj_add_nilpotentCornerBlock_defect (S T : ell2Space →L[ℂ] ell2Space) :
    (fstBlockProj + nilpotentCornerBlock S T) -
        (fstBlockProj + nilpotentCornerBlock S T) ^ 2 *
          drazinInverse (fstBlockProj + nilpotentCornerBlock S T) =
      (1 / 2 : ℂ) • prodLpBlock 0 0 0 (lowerLeftBlock T * upperLeftBlock S) := by
  rw [IsIdempotentElem.add_sub_sq_mul_drazinInverse_add_of_mul_self_eq_left
      isIdempotentElem_fstBlockProj (𝕜 := ℂ) (isIdempotentElem_nilpotentCornerBlock S T)
      (fstBlockProj_mul_nilpotentCornerBlock_mul_fstBlockProj S T),
    sub_sub, fstBlockProj_add_qpq_sub_pq_add_qp]

/-- Whenever $T S \ne 0$, the index-$1$ defect of `fstBlockProj + nilpotentCornerBlock S T` is
nonzero. -/
theorem fstBlockProj_add_nilpotentCornerBlock_defect_ne_zero
    {S T : ell2Space →L[ℂ] ell2Space} (hTS : T * S ≠ 0) :
    (fstBlockProj + nilpotentCornerBlock S T) -
        (fstBlockProj + nilpotentCornerBlock S T) ^ 2 *
          drazinInverse (fstBlockProj + nilpotentCornerBlock S T) ≠ 0 := by
  rw [fstBlockProj_add_nilpotentCornerBlock_defect]
  simp [hTS]

/-- Whenever $T S \ne 0$, `fstBlockProj + nilpotentCornerBlock S T` has exact Drazin index $2$. -/
theorem drazinIndex_fstBlockProj_add_nilpotentCornerBlock
    {S T : ell2Space →L[ℂ] ell2Space} (hTS : T * S ≠ 0) :
    drazinIndex (fstBlockProj + nilpotentCornerBlock S T) = 2 :=
  (IsIdempotentElem.drazinIndex_add_eq_two_iff_of_mul_self_eq_left
    isIdempotentElem_fstBlockProj (𝕜 := ℂ)
    (isIdempotentElem_nilpotentCornerBlock S T)
    (fstBlockProj_mul_nilpotentCornerBlock_mul_fstBlockProj S T)).mpr
    (fstBlockProj_add_qpq_ne_pq_add_qp hTS)

/-- Whenever $T S \ne 0$, `1 < drazinIndex (fstBlockProj + nilpotentCornerBlock S T)`. -/
theorem one_lt_drazinIndex_fstBlockProj_add_nilpotentCornerBlock
    {S T : ell2Space →L[ℂ] ell2Space} (hTS : T * S ≠ 0) :
    1 < drazinIndex (fstBlockProj + nilpotentCornerBlock S T) := by
  rw [drazinIndex_fstBlockProj_add_nilpotentCornerBlock hTS]
  omega

/-- Whenever $T S \ne 0$, `fstBlockProj + nilpotentCornerBlock S T` is not group invertible. -/
theorem not_isGroupInvertible_fstBlockProj_add_nilpotentCornerBlock
    {S T : ell2Space →L[ℂ] ell2Space} (hTS : T * S ≠ 0) :
    ¬ IsGroupInvertible (fstBlockProj + nilpotentCornerBlock S T) :=
  mt (IsIdempotentElem.isGroupInvertible_add_iff_of_mul_self_eq_left
    isIdempotentElem_fstBlockProj (𝕜 := ℂ)
    (isIdempotentElem_nilpotentCornerBlock S T)
    (fstBlockProj_mul_nilpotentCornerBlock_mul_fstBlockProj S T)).mp
    (fstBlockProj_add_qpq_ne_pq_add_qp hTS)

/-- Whenever $T S \ne 0$, `fstBlockProj - nilpotentCornerBlock S T` has exact Drazin index $3$. -/
theorem drazinIndex_fstBlockProj_sub_nilpotentCornerBlock
    {S T : ell2Space →L[ℂ] ell2Space} (hTS : T * S ≠ 0) :
    drazinIndex (fstBlockProj - nilpotentCornerBlock S T) = 3 :=
  (IsIdempotentElem.drazinIndex_sub_eq_three_iff_of_mul_self_eq_left isIdempotentElem_fstBlockProj
    (isIdempotentElem_nilpotentCornerBlock S T)
    (fstBlockProj_mul_nilpotentCornerBlock_mul_fstBlockProj S T)).mpr
    (fstBlockProj_add_qpq_ne_pq_add_qp hTS)

/-- Whenever $T S \ne 0$, `fstBlockProj - nilpotentCornerBlock S T` is not group invertible. -/
theorem not_isGroupInvertible_fstBlockProj_sub_nilpotentCornerBlock
    {S T : ell2Space →L[ℂ] ell2Space} (hTS : T * S ≠ 0) :
    ¬ IsGroupInvertible (fstBlockProj - nilpotentCornerBlock S T) :=
  mt (IsIdempotentElem.isGroupInvertible_sub_iff_of_mul_self_eq_left isIdempotentElem_fstBlockProj
    (isIdempotentElem_nilpotentCornerBlock S T)
    (fstBlockProj_mul_nilpotentCornerBlock_mul_fstBlockProj S T)).mp
    (fstBlockProj_ne_qpq_nilpotentCornerBlock hTS)

/-- Concrete specialization at $S = T = 1$: `fstBlockProj + nilpotentCornerBlock 1 1` has exact
Drazin index $2$. -/
theorem drazinIndex_fstBlockProj_add_nilpotentCornerBlock_one :
    drazinIndex (fstBlockProj + nilpotentCornerBlock 1 1) = 2 :=
  drazinIndex_fstBlockProj_add_nilpotentCornerBlock mul_self_one_ne_zero_ell2Space

/-- Concrete specialization at $S = T = 1$: `fstBlockProj + nilpotentCornerBlock 1 1` is not group
invertible. -/
theorem not_isGroupInvertible_fstBlockProj_add_nilpotentCornerBlock_one :
    ¬ IsGroupInvertible (fstBlockProj + nilpotentCornerBlock 1 1) :=
  not_isGroupInvertible_fstBlockProj_add_nilpotentCornerBlock mul_self_one_ne_zero_ell2Space

/-- Concrete specialization at $S = T = 1$: `fstBlockProj - nilpotentCornerBlock 1 1` has exact
Drazin index $3$. -/
theorem drazinIndex_fstBlockProj_sub_nilpotentCornerBlock_one :
    drazinIndex (fstBlockProj - nilpotentCornerBlock 1 1) = 3 :=
  drazinIndex_fstBlockProj_sub_nilpotentCornerBlock mul_self_one_ne_zero_ell2Space

/-! ### Drazin and group-inverse conclusions on $B(\mathbb{C}^5)$ and $M_5(\mathbb{C})$ -/

/-- On $\mathbb{C}^5$, the Drazin inverse of `fin5DiagTwoOp - fin5SubabsorberOp` is
`fin5SubabsorberOp * (fin5DiagTwoOp - 1) * fin5SubabsorberOp`. -/
theorem drazinInverse_fin5DiagTwoOp_sub :
    drazinInverse (fin5DiagTwoOp - fin5SubabsorberOp) =
      fin5SubabsorberOp * (fin5DiagTwoOp - 1) * fin5SubabsorberOp :=
  IsIdempotentElem.drazinInverse_sub_of_mul_self_eq_left isIdempotentElem_fin5DiagTwoOp
    isIdempotentElem_fin5SubabsorberOp fin5DiagTwoOp_mul_fin5SubabsorberOp_mul_fin5DiagTwoOp

/-- On $\mathbb{C}^5$,
`(fin5DiagTwoOp - fin5SubabsorberOp) ^ 2 * drazinInverse (fin5DiagTwoOp - fin5SubabsorberOp)`
equals `fin5SubabsorberOp * fin5DiagTwoOp * fin5SubabsorberOp - fin5SubabsorberOp`. -/
theorem fin5DiagTwoOp_sub_sq_mul_drazinInverse :
    (fin5DiagTwoOp - fin5SubabsorberOp) ^ 2 * drazinInverse (fin5DiagTwoOp - fin5SubabsorberOp) =
      fin5SubabsorberOp * fin5DiagTwoOp * fin5SubabsorberOp - fin5SubabsorberOp :=
  IsIdempotentElem.sub_sq_mul_drazinInverse_sub_of_mul_self_eq_left isIdempotentElem_fin5DiagTwoOp
    isIdempotentElem_fin5SubabsorberOp fin5DiagTwoOp_mul_fin5SubabsorberOp_mul_fin5DiagTwoOp

/-- On $\mathbb{C}^5$,
`(fin5DiagTwoOp - fin5SubabsorberOp) ^ 2 * drazinInverse (fin5DiagTwoOp - fin5SubabsorberOp)`
is not equal to `fin5DiagTwoOp - fin5SubabsorberOp`. -/
theorem fin5DiagTwoOp_sub_sq_mul_drazinInverse_ne :
    (fin5DiagTwoOp - fin5SubabsorberOp) ^ 2 * drazinInverse (fin5DiagTwoOp - fin5SubabsorberOp) ≠
      fin5DiagTwoOp - fin5SubabsorberOp := by
  rw [fin5DiagTwoOp_sub_sq_mul_drazinInverse]
  exact fin5SubabsorberOp_qpq_sub_ne_sub

/-- On $\mathbb{C}^5$, `fin5DiagTwoOp - fin5SubabsorberOp` has exact Drazin index $2$. -/
theorem drazinIndex_fin5DiagTwoOp_sub :
    drazinIndex (fin5DiagTwoOp - fin5SubabsorberOp) = 2 := by
  have hPQP : fin5DiagTwoOp * fin5SubabsorberOp * fin5DiagTwoOp =
      fin5DiagTwoOp * fin5SubabsorberOp := by
    rw [fin5DiagTwoOp_mul_fin5SubabsorberOp, isIdempotentElem_fin5DiagTwoOp.eq]
  refine (IsIdempotentElem.drazinIndex_sub_eq_two_iff_of_mul_self_eq_mul
    isIdempotentElem_fin5DiagTwoOp isIdempotentElem_fin5SubabsorberOp hPQP).mpr ?_
  rw [fin5DiagTwoOp_mul_fin5SubabsorberOp]
  exact fin5DiagTwoOp_ne_qpq

/-- On $\mathbb{C}^5$, `1 < drazinIndex (fin5DiagTwoOp - fin5SubabsorberOp)`. -/
theorem one_lt_drazinIndex_fin5DiagTwoOp_sub :
    1 < drazinIndex (fin5DiagTwoOp - fin5SubabsorberOp) := by
  rw [drazinIndex_fin5DiagTwoOp_sub]
  omega

/-- On $\mathbb{C}^5$, `fin5DiagTwoOp - fin5SubabsorberOp` is not group invertible. -/
theorem not_isGroupInvertible_fin5DiagTwoOp_sub :
    ¬ IsGroupInvertible (fin5DiagTwoOp - fin5SubabsorberOp) :=
  mt (IsIdempotentElem.isGroupInvertible_sub_iff_of_mul_self_eq_left isIdempotentElem_fin5DiagTwoOp
    isIdempotentElem_fin5SubabsorberOp fin5DiagTwoOp_mul_fin5SubabsorberOp_mul_fin5DiagTwoOp).mp
    fin5DiagTwoOp_ne_qpq

end ContinuousLinearMap

namespace Matrix

/-- In $M_5(\mathbb{C})$, the Drazin inverse of
`fin5DiagTwoIdempotent - fin5SubabsorberIdempotent` is
`fin5SubabsorberIdempotent * (fin5DiagTwoIdempotent - 1) * fin5SubabsorberIdempotent`. -/
theorem drazinInverse_fin5DiagTwoIdempotent_sub :
    drazinInverse (fin5DiagTwoIdempotent - fin5SubabsorberIdempotent) =
      fin5SubabsorberIdempotent * (fin5DiagTwoIdempotent - 1) * fin5SubabsorberIdempotent :=
  IsIdempotentElem.drazinInverse_sub_of_mul_self_eq_left isIdempotentElem_fin5DiagTwoIdempotent
    isIdempotentElem_fin5SubabsorberIdempotent fin5DiagTwo_mul_fin5Subabsorber_mul_fin5DiagTwo

/-- In $M_5(\mathbb{C})$,
`(fin5DiagTwoIdempotent - fin5SubabsorberIdempotent) ^ 2 *`
`drazinInverse (fin5DiagTwoIdempotent - fin5SubabsorberIdempotent)` equals
`fin5SubabsorberIdempotent * fin5DiagTwoIdempotent * fin5SubabsorberIdempotent -`
`fin5SubabsorberIdempotent`. -/
theorem fin5DiagTwoIdempotent_sub_sq_mul_drazinInverse :
    (fin5DiagTwoIdempotent - fin5SubabsorberIdempotent) ^ 2 *
        drazinInverse (fin5DiagTwoIdempotent - fin5SubabsorberIdempotent) =
      fin5SubabsorberIdempotent * fin5DiagTwoIdempotent * fin5SubabsorberIdempotent -
        fin5SubabsorberIdempotent :=
  IsIdempotentElem.sub_sq_mul_drazinInverse_sub_of_mul_self_eq_left
    isIdempotentElem_fin5DiagTwoIdempotent isIdempotentElem_fin5SubabsorberIdempotent
    fin5DiagTwo_mul_fin5Subabsorber_mul_fin5DiagTwo

/-- In $M_5(\mathbb{C})$,
`(fin5DiagTwoIdempotent - fin5SubabsorberIdempotent) ^ 2 *`
`drazinInverse (fin5DiagTwoIdempotent - fin5SubabsorberIdempotent)` is not equal to
`fin5DiagTwoIdempotent - fin5SubabsorberIdempotent`. -/
theorem fin5DiagTwoIdempotent_sub_sq_mul_drazinInverse_ne :
    (fin5DiagTwoIdempotent - fin5SubabsorberIdempotent) ^ 2 *
        drazinInverse (fin5DiagTwoIdempotent - fin5SubabsorberIdempotent) ≠
      fin5DiagTwoIdempotent - fin5SubabsorberIdempotent := by
  rw [fin5DiagTwoIdempotent_sub_sq_mul_drazinInverse]
  exact fin5Subabsorber_qpq_sub_ne_sub

/-- In $M_5(\mathbb{C})$, `fin5DiagTwoIdempotent - fin5SubabsorberIdempotent` has exact Drazin
index $2$. -/
theorem drazinIndex_fin5DiagTwoIdempotent_sub :
    drazinIndex (fin5DiagTwoIdempotent - fin5SubabsorberIdempotent) = 2 := by
  have hPQP : fin5DiagTwoIdempotent * fin5SubabsorberIdempotent * fin5DiagTwoIdempotent =
      fin5DiagTwoIdempotent * fin5SubabsorberIdempotent := by
    rw [fin5DiagTwoIdempotent_mul_fin5SubabsorberIdempotent,
      isIdempotentElem_fin5DiagTwoIdempotent.eq]
  refine (IsIdempotentElem.drazinIndex_sub_eq_two_iff_of_mul_self_eq_mul
    isIdempotentElem_fin5DiagTwoIdempotent isIdempotentElem_fin5SubabsorberIdempotent hPQP).mpr ?_
  rw [fin5DiagTwoIdempotent_mul_fin5SubabsorberIdempotent]
  exact fin5DiagTwoIdempotent_ne_qpq

/-- In $M_5(\mathbb{C})$, `1 < drazinIndex (fin5DiagTwoIdempotent - fin5SubabsorberIdempotent)`. -/
theorem one_lt_drazinIndex_fin5DiagTwoIdempotent_sub :
    1 < drazinIndex (fin5DiagTwoIdempotent - fin5SubabsorberIdempotent) := by
  rw [drazinIndex_fin5DiagTwoIdempotent_sub]
  omega

/-- In $M_5(\mathbb{C})$, `fin5DiagTwoIdempotent - fin5SubabsorberIdempotent` is not group
invertible. -/
theorem not_isGroupInvertible_fin5DiagTwoIdempotent_sub :
    ¬ IsGroupInvertible (fin5DiagTwoIdempotent - fin5SubabsorberIdempotent) :=
  mt (IsIdempotentElem.isGroupInvertible_sub_iff_of_mul_self_eq_left
    isIdempotentElem_fin5DiagTwoIdempotent isIdempotentElem_fin5SubabsorberIdempotent
    fin5DiagTwo_mul_fin5Subabsorber_mul_fin5DiagTwo).mp
    fin5DiagTwoIdempotent_ne_qpq

end Matrix

/-! ### Infinite-dimensional complex Banach-$*$ algebra instantiations -/

namespace ContinuousLinearMap

/-- On `ell2Pair`, `sndBlockProj` and `upperShearProj` do not commute. -/
theorem not_commute_sndBlockProj_upperShearProj :
    ¬ Commute sndBlockProj upperShearProj := by
  intro hc
  apply upperShearProj_mul_sndBlockProj_ne_zero
  rw [← hc.eq, sndBlockProj_mul_upperShearProj]

/-- For nonzero `a b : ℂ`, `a • sndBlockProj + b • upperShearProj` on `ell2Pair` is group
invertible. -/
theorem isGroupInvertible_smul_sndBlockProj_add_upperShearProj {a b : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    IsGroupInvertible (a • sndBlockProj + b • upperShearProj) :=
  IsIdempotentElem.isGroupInvertible_smul_add_of_mul_self_eq_zero isIdempotentElem_sndBlockProj
    isIdempotentElem_upperShearProj sndBlockProj_mul_upperShearProj_mul_sndBlockProj ha hb

/-- For nonzero `a b : ℂ`, `drazinIndex (a • sndBlockProj + b • upperShearProj) = 0` on
`ell2Pair`. -/
theorem drazinIndex_smul_sndBlockProj_add_upperShearProj {a b : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    drazinIndex (a • sndBlockProj + b • upperShearProj) = 0 :=
  (IsIdempotentElem.drazinIndex_smul_add_eq_zero_iff_of_mul_self_eq_zero
    isIdempotentElem_sndBlockProj isIdempotentElem_upperShearProj
    sndBlockProj_mul_upperShearProj_mul_sndBlockProj ha hb).mpr
    sndBlockProj_add_upperShearProj_add_qpq

/-- On `ell2Pair`, `drazinInverse (sndBlockProj - upperShearProj) = sndBlockProj - upperShearProj`.
-/
theorem drazinInverse_sndBlockProj_sub_upperShearProj :
    drazinInverse (sndBlockProj - upperShearProj) = sndBlockProj - upperShearProj :=
  (IsIdempotentElem.drazinInverse_sub_eq_self_iff isIdempotentElem_sndBlockProj
    isIdempotentElem_upperShearProj).mpr
    (sndBlockProj_mul_upperShearProj_mul_sndBlockProj.trans
      upperShearProj_mul_sndBlockProj_mul_upperShearProj.symm)

/-- For nonzero `a b : ℂ` with `a + b ≠ 0`, `a • fstPairProj + b • sndBlockProj` on `ell2Pair`
has Drazin index `0`. -/
theorem drazinIndex_smul_fstPairProj_add_sndBlockProj {a b : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    drazinIndex (a • fstPairProj + b • sndBlockProj) = 0 := by
  refine (IsIdempotentElem.drazinIndex_smul_add_eq_zero_iff_of_commute_of_add_ne_zero
    isIdempotentElem_fstPairProj isIdempotentElem_sndBlockProj
    commute_fstPairProj_sndBlockProj ha hb hab).mpr ?_
  simp [fstPairProj_def, sndBlockProj_def]

/-- For nonzero `a : ℂ`, `a • fstPairProj - a • sndBlockProj` on `ell2Pair` has Drazin index
`0`. -/
theorem drazinIndex_smul_fstPairProj_sub_sndBlockProj {a : ℂ} (ha : a ≠ 0) :
    drazinIndex (a • fstPairProj - a • sndBlockProj) = 0 := by
  refine (IsIdempotentElem.drazinIndex_smul_sub_eq_zero_iff_of_commute isIdempotentElem_fstPairProj
    isIdempotentElem_sndBlockProj commute_fstPairProj_sndBlockProj ha).mpr ?_
  simp [fstPairProj_def, sndBlockProj_def]

/-- On `ell2Quad`, `prodLpBlock fstPairProj 0 0 0` is idempotent. -/
theorem isIdempotentElem_prodLpBlock_fstPairProj :
    IsIdempotentElem (prodLpBlock fstPairProj 0 0 0 : ell2Quad →L[ℂ] ell2Quad) := by
  rw [IsIdempotentElem, prodLpBlock_mul]
  simp [isIdempotentElem_fstPairProj.eq]

/-- On `ell2Quad`, `prodLpBlock fstPairProj 0 0 0` is nonzero. -/
theorem prodLpBlock_fstPairProj_ne_zero :
    (prodLpBlock fstPairProj 0 0 0 : ell2Quad →L[ℂ] ell2Quad) ≠ 0 := by
  simp [fstPairProj_ne_zero]

/-- On `ell2Quad`, `prodLpBlock fstPairProj 0 0 0` is distinct from `fstBlockProj`. -/
theorem prodLpBlock_fstPairProj_ne_fstBlockProj :
    (prodLpBlock fstPairProj 0 0 0 : ell2Quad →L[ℂ] ell2Quad) ≠ fstBlockProj := by
  rw [fstBlockProj_def, ne_eq, prodLpBlock_eq_iff]
  rintro ⟨h, -⟩
  exact fstPairProj_ne_one h

/-- On `ell2Quad`, `fstBlockProj` is distinct from `1`. -/
theorem fstBlockProj_ne_one : fstBlockProj ≠ 1 := by
  rw [fstBlockProj_def, ← prodLpBlock_one (𝕜 := ℂ) (E := ell2Pair) (F := ell2Pair),
    ne_eq, prodLpBlock_eq_iff]
  rintro ⟨-, -, -, h⟩
  exact one_ne_zero_ell2Pair h.symm

/-- On `ell2Quad`, `fstBlockProj * prodLpBlock fstPairProj 0 0 0 * fstBlockProj` equals
`prodLpBlock fstPairProj 0 0 0`. -/
theorem fstBlockProj_mul_prodLpBlock_fstPairProj_mul_fstBlockProj :
    fstBlockProj * (prodLpBlock fstPairProj 0 0 0 : ell2Quad →L[ℂ] ell2Quad) * fstBlockProj =
      prodLpBlock fstPairProj 0 0 0 := by
  simp [fstBlockProj_def]

/-- For nonzero `a b : ℂ`, `a • fstBlockProj + b • prodLpBlock fstPairProj 0 0 0` on `ell2Quad`
is Drazin invertible. -/
theorem isDrazinInvertible_smul_fstBlockProj_add_prodLpBlock_fstPairProj {a b : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    IsDrazinInvertible (a • fstBlockProj + b • prodLpBlock fstPairProj 0 0 0) :=
  IsIdempotentElem.isDrazinInvertible_smul_add_of_mul_self_eq_right isIdempotentElem_fstBlockProj
    isIdempotentElem_prodLpBlock_fstPairProj
    fstBlockProj_mul_prodLpBlock_fstPairProj_mul_fstBlockProj ha hb

/-- For any `a b : ℂ`, `a • fstBlockProj + b • prodLpBlock fstPairProj 0 0 0` on `ell2Quad` is
not a unit. -/
theorem not_isUnit_smul_fstBlockProj_add_prodLpBlock_fstPairProj (a b : ℂ) :
    ¬ IsUnit (a • fstBlockProj + b • prodLpBlock fstPairProj 0 0 0) := by
  intro hu
  rw [fstBlockProj_def, prodLpBlock_smul, prodLpBlock_smul, prodLpBlock_add] at hu
  simp only [smul_zero, add_zero] at hu
  rcases hu.exists_right_inv with ⟨v, hv⟩
  apply one_ne_zero_ell2Pair
  ext x : 1
  have hz := congrArg WithLp.snd (DFunLike.congr_fun hv (WithLp.toLp 2 (0, x)))
  simpa using hz.symm

/-- For nonzero `a b : ℂ`, `a • fstBlockProj + b • prodLpBlock fstPairProj 0 0 0` on `ell2Quad`
has exact Drazin index `1`. -/
theorem drazinIndex_smul_fstBlockProj_add_prodLpBlock_fstPairProj {a b : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    drazinIndex (a • fstBlockProj + b • prodLpBlock fstPairProj 0 0 0) = 1 := by
  have hd := isDrazinInvertible_smul_fstBlockProj_add_prodLpBlock_fstPairProj ha hb
  have hle := IsIdempotentElem.drazinIndex_smul_add_le_one_of_mul_self_eq_right
    isIdempotentElem_fstBlockProj isIdempotentElem_prodLpBlock_fstPairProj
    fstBlockProj_mul_prodLpBlock_fstPairProj_mul_fstBlockProj ha hb
  have hge := hd.one_le_drazinIndex_iff_not_isUnit.mpr
    (not_isUnit_smul_fstBlockProj_add_prodLpBlock_fstPairProj a b)
  omega

/-- On `ell2Pair`, `lowerShearProj + fstPairProj` is group invertible. -/
theorem isGroupInvertible_lowerShearProj_add_fstPairProj :
    IsGroupInvertible (lowerShearProj + fstPairProj) :=
  IsIdempotentElem.isGroupInvertible_add_of_mul_self_eq_mul isIdempotentElem_lowerShearProj (𝕜 := ℂ)
    isIdempotentElem_fstPairProj lowerShearProj_mul_fstPairProj_mul_lowerShearProj

/-- On `ell2Pair`, `lowerShearProj - fstPairProj` is not group invertible. -/
theorem not_isGroupInvertible_lowerShearProj_sub_fstPairProj :
    ¬ IsGroupInvertible (lowerShearProj - fstPairProj) :=
  mt (IsIdempotentElem.isGroupInvertible_sub_iff_of_mul_self_eq_mul isIdempotentElem_lowerShearProj
    isIdempotentElem_fstPairProj lowerShearProj_mul_fstPairProj_mul_lowerShearProj).mp
    lowerShearProj_mul_fstPairProj_ne_qpq

/-- On `ell2Pair`, `lowerShearProj - fstPairProj` has exact Drazin index `2`. -/
theorem drazinIndex_lowerShearProj_sub_fstPairProj :
    drazinIndex (lowerShearProj - fstPairProj) = 2 :=
  (IsIdempotentElem.drazinIndex_sub_eq_two_iff_of_mul_self_eq_mul isIdempotentElem_lowerShearProj
    isIdempotentElem_fstPairProj lowerShearProj_mul_fstPairProj_mul_lowerShearProj).mpr
    lowerShearProj_mul_fstPairProj_ne_qpq

end ContinuousLinearMap

end Papers.arxiv_0906_1406
