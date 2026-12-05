module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shifang Zhang and Junde Wu,
   "The Drazin inverse of the linear combinations of two idempotents in the Banach algebra",
   arXiv:0906.1406 (v1), https://arxiv.org/abs/0906.1406. Original paper copyright (c) 2009 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.RingTheory.GeneralizedInverse.Drazin

import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

/-!
# Algebraic Preliminaries and Idempotent Difference Identities (`arXiv:0906.1406v1`)

This module formalizes the introductory algebraic properties, Drazin-index criteria, and universal
two-idempotent difference identities from `arXiv:0906.1406v1` (Shifang Zhang and Junde Wu,
*The Drazin inverse of the linear combinations of two idempotents in the Banach algebra*):

1. **Similarity invariance of idempotents and Drazin inverses**: conjugation by a unit
   $u \in A^\times$ (or an `IsUnit` element $S \in A$) preserves idempotency, Drazin invertibility,
   group invertibility, the Drazin inverse, and the Drazin index.
2. **Nonzero scalar-multiple invariance**: in an algebra $A$ over a field $\mathbb{k}$, scaling by
   any $c \ne 0$ preserves Drazin and group invertibility, leaves `drazinIndex` invariant, and
   scales `drazinInverse` by $c^{-1}$.
3. **Left-squared absorption, unit-index, group-inverse, and low-index criteria**: equivalent
   characterizations of `IsDrazinInverseOf` via $m^2 a = m$ (and $a m^2 = m$), criteria for
   $\mathrm{ind}(x) = 0$ via $x^d x = 1$, equivalence of group invertibility with
   $\mathrm{ind}(x) \le 1$, and exact criteria for $\mathrm{ind}(x) = 2$ and $\mathrm{ind}(x) = 3$.
4. **Universal two-idempotent difference identities and self-Drazin characterization**: expansion of
   $(P - Q)^2$ and $(P - Q)^3$ for idempotents $P, Q$ in any unital ring $A$, together with the
   equivalence $(P - Q)^d = P - Q \iff P Q P = Q P Q$.

Because the Drazin inverse in `arXiv:0906.1406v1` is defined purely algebraically via commuting
outer-inverse power absorption, all results in this module hold under standard Lean axioms at
their natural algebraic generality (`Monoid`, `MonoidWithZero`, `Ring`, and `Algebra` over a
`Field`), which specializes directly to any unital Banach algebra via Mathlib typeclass inheritance.

## Main declarations

All declarations in this module live in `namespace Papers.arxiv_0906_1406`.

* `IsIdempotentElem.units_inv_mul_mul`, `IsIdempotentElem.units_mul_mul_inv`,
  `IsIdempotentElem.isUnit_inv_mul_mul`, `IsIdempotentElem.isUnit_mul_mul_inv`: similarity
  invariance of idempotents.
* `isDrazinInverseOf_smul_iff`, `IsDrazinInverseOf.smul`, `isDrazinInvertible_smul_iff`,
  `IsDrazinInvertible.smul`, `drazinInverse_smul`, `drazinIndex_smul`, `IsGroupInvertible.smul`,
  `isGroupInvertible_smul_iff`: nonzero scalar-multiple laws for Drazin and group inverses.
* `isDrazinInverseOf_units_inv_mul_mul_iff`, `isDrazinInvertible_units_inv_mul_mul_iff`,
  `drazinInverse_units_inv_mul_mul`, `drazinIndex_units_inv_mul_mul`,
  `isGroupInvertible_units_inv_mul_mul_iff`: similarity invariance of Drazin and group inverses.
* `isDrazinInverseOf_iff_sq_mul_and_pow_succ_mul`,
  `isDrazinInverseOf_iff_mul_sq_and_pow_succ_mul`,
  `IsDrazinInvertible.drazinIndex_eq_zero_iff_drazinInverse_mul_self`,
  `IsDrazinInvertible.drazinIndex_eq_zero_iff_mul_drazinInverse`: squared-absorption and index-zero
  criteria.
* `isDrazinInverseOf_one_iff`, `isGroupInvertible_iff_exists_aba`,
  `isGroupInvertible_iff_isDrazinInvertible_and_drazinIndex_le_one`,
  `IsDrazinInvertible.drazinIndex_le_iff_pow_succ_mul_drazinInverse`,
  `IsDrazinInvertible.drazinIndex_le_one_iff_sq_mul_drazinInverse`,
  `IsDrazinInvertible.isGroupInvertible_iff_sq_mul_drazinInverse`,
  `IsDrazinInvertible.drazinIndex_eq_two_of_le_two`,
  `IsDrazinInvertible.drazinIndex_eq_two_iff_of_le_two`,
  `IsDrazinInvertible.drazinIndex_le_two_iff_cube_mul_drazinInverse`,
  `IsDrazinInvertible.drazinIndex_eq_three_iff_of_le_three`: group-inverse and exact low-index
  criteria.
* `IsIdempotentElem.sub_sq_eq`, `IsIdempotentElem.sub_cube_eq`,
  `IsIdempotentElem.isDrazinInverseOf_sub_self_of_mul_self_eq`,
  `IsIdempotentElem.isGroupInvertible_sub_of_mul_self_eq`,
  `IsIdempotentElem.drazinInverse_sub_eq_self_iff`,
  `IsIdempotentElem.isDrazinInvertible_and_drazinInverse_sub_eq_self_iff`,
  `IsIdempotentElem.mul_eq_right_and_left_of_mul_self_eq`,
  `IsIdempotentElem.drazinInverse_sub_eq_self_of_mul_self_eq_right`: universal two-idempotent
  difference identities and Remark 2.6(1).

## Source correspondence

* `main.tex` (`arXiv:0906.1406v1`):
  - Section 1, lines 48–52 (similarity invariance of idempotents):
    `IsIdempotentElem.units_inv_mul_mul`, `IsIdempotentElem.units_mul_mul_inv`,
    `IsIdempotentElem.isUnit_inv_mul_mul`, `IsIdempotentElem.isUnit_mul_mul_inv`.
  - Section 1, lines 59–60 and Section 2, line 177 (nonzero scalar-multiple laws
    $(c x)^D = c^{-1} x^D$ and $\mathrm{ind}(c x) = \mathrm{ind}(x)$):
    `isDrazinInverseOf_smul_iff`, `IsDrazinInverseOf.smul`, `isDrazinInvertible_smul_iff`,
    `IsDrazinInvertible.smul`, `drazinInverse_smul`, `drazinIndex_smul`, `IsGroupInvertible.smul`,
    `isGroupInvertible_smul_iff`.
  - Section 1, lines 65–68 (similarity invariance of Drazin invertibility and $(S^{-1} T S)^D =
    S^{-1} T^D S$): `IsDrazinInverseOf.units_inv_mul_mul`,
    `isDrazinInverseOf_units_inv_mul_mul_iff`, `IsDrazinInvertible.units_inv_mul_mul`,
    `isDrazinInvertible_units_inv_mul_mul_iff`, `drazinInverse_units_inv_mul_mul`,
    `drazinIndex_units_inv_mul_mul`, `IsGroupInvertible.units_inv_mul_mul`,
    `isGroupInvertible_units_inv_mul_mul_iff`, `IsUnit.isDrazinInvertible_inv_mul_mul_iff`,
    `IsUnit.drazinInverse_inv_mul_mul`, `IsUnit.drazinIndex_inv_mul_mul`,
    `IsUnit.isGroupInvertible_inv_mul_mul_iff`.
  - Section 2, Equation (3), lines 108–113 (squared-absorption Drazin criterion) and line 265:
    `isDrazinInverseOf_iff_sq_mul_and_pow_succ_mul`,
    `isDrazinInverseOf_iff_mul_sq_and_pow_succ_mul`.
  - Section 2, lines 179–181 and 325 (unit index-zero criterion
    $\mathrm{ind}(x) = 0 \iff x^D x = I$):
    `IsDrazinInvertible.drazinIndex_eq_zero_iff_drazinInverse_mul_self`,
    `IsDrazinInvertible.drazinIndex_eq_zero_iff_mul_drazinInverse`.
  - Section 2, Equation (8), lines 363–367, plus lines 281–284, 390–395, 406–410, 461–464
    (group inverse characterization and exact index-$2$ / index-$3$ criteria):
    `isDrazinInverseOf_one_iff`, `isGroupInvertible_iff_exists_aba`,
    `isGroupInvertible_iff_isDrazinInvertible_and_drazinIndex_le_one`,
    `IsDrazinInvertible.drazinIndex_le_iff_pow_succ_mul_drazinInverse`,
    `IsDrazinInvertible.drazinIndex_le_one_iff_sq_mul_drazinInverse`,
    `IsDrazinInvertible.isGroupInvertible_iff_sq_mul_drazinInverse`,
    `IsDrazinInvertible.drazinIndex_eq_two_of_le_two`,
    `IsDrazinInvertible.drazinIndex_eq_two_iff_of_le_two`,
    `IsDrazinInvertible.drazinIndex_le_two_iff_cube_mul_drazinInverse`,
    `IsDrazinInvertible.drazinIndex_eq_three_iff_of_le_three`.
  - Section 2, line 338 and Remark 2.6(1), lines 351–353 ($(P - Q)^D = P - Q \iff P Q P = Q P Q$):
    `IsIdempotentElem.sub_sq_eq`, `IsIdempotentElem.sub_cube_eq`,
    `IsIdempotentElem.isDrazinInverseOf_sub_self_of_mul_self_eq`,
    `IsIdempotentElem.isGroupInvertible_sub_of_mul_self_eq`,
    `IsIdempotentElem.drazinInverse_sub_eq_self_iff`,
    `IsIdempotentElem.isDrazinInvertible_and_drazinInverse_sub_eq_self_iff`,
    `IsIdempotentElem.mul_eq_right_and_left_of_mul_self_eq`,
    `IsIdempotentElem.drazinInverse_sub_eq_self_of_mul_self_eq_right`.
-/

public section

namespace Papers.arxiv_0906_1406

/-! ### Similarity invariance of idempotents, Drazin inverses, and group inverses -/

section MonoidSimilarity

variable {A : Type*} [Monoid A]

private def unitsInvConjMulEquiv (u : Aˣ) : A ≃* A where
  toFun x := ↑u⁻¹ * x * (u : A)
  invFun x := (u : A) * x * ↑u⁻¹
  left_inv x := by simp [mul_assoc]
  right_inv x := by simp [mul_assoc]
  map_mul' x y := by
    calc ↑u⁻¹ * (x * y) * (u : A)
        = ↑u⁻¹ * x * ((u : A) * ↑u⁻¹) * y * (u : A) := by simp [mul_assoc]
      _ = (↑u⁻¹ * x * (u : A)) * (↑u⁻¹ * y * (u : A)) := by simp [mul_assoc]

/-- Conjugating an idempotent $P$ in a monoid $A$ by $u^{-1}$ on the left and $u$ on the right
produces an idempotent $u^{-1} P u$. -/
theorem IsIdempotentElem.units_inv_mul_mul {P : A} (hP : IsIdempotentElem P) (u : Aˣ) :
    IsIdempotentElem (↑u⁻¹ * P * (u : A)) :=
  hP.map (unitsInvConjMulEquiv u)

/-- Conjugating an idempotent $P$ in a monoid $A$ by $u$ on the left and $u^{-1}$ on the right
produces an idempotent $u P u^{-1}$. -/
theorem IsIdempotentElem.units_mul_mul_inv {P : A} (hP : IsIdempotentElem P) (u : Aˣ) :
    IsIdempotentElem ((u : A) * P * ↑u⁻¹) := by
  simpa using IsIdempotentElem.units_inv_mul_mul hP u⁻¹

/-- If $P$ is idempotent and $S$ is a unit in a monoid $A$, then $S^{-1} P S$ is idempotent. -/
theorem IsIdempotentElem.isUnit_inv_mul_mul {P S : A} (hP : IsIdempotentElem P) (hS : IsUnit S) :
    IsIdempotentElem (↑hS.unit⁻¹ * P * S) := by
  let u := hS.unit
  have hu : (u : A) = S := hS.unit_spec
  rw [show ↑hS.unit⁻¹ * P * S = ↑u⁻¹ * P * (u : A) by rw [hu]]
  exact IsIdempotentElem.units_inv_mul_mul hP u

/-- If $P$ is idempotent and $S$ is a unit in a monoid $A$, then $S P S^{-1}$ is idempotent. -/
theorem IsIdempotentElem.isUnit_mul_mul_inv {P S : A} (hP : IsIdempotentElem P) (hS : IsUnit S) :
    IsIdempotentElem (S * P * ↑hS.unit⁻¹) := by
  let u := hS.unit
  have hu : (u : A) = S := hS.unit_spec
  rw [show S * P * ↑hS.unit⁻¹ = (u : A) * P * ↑u⁻¹ by rw [hu]]
  exact IsIdempotentElem.units_mul_mul_inv hP u

/-- Conjugation by a unit $u \in A^\times$ preserves `IsDrazinInverseOf` of any index $k$. -/
theorem IsDrazinInverseOf.units_inv_mul_mul {x y : A} {k : ℕ}
    (h : IsDrazinInverseOf x y k) (u : Aˣ) :
    IsDrazinInverseOf (↑u⁻¹ * x * (u : A)) (↑u⁻¹ * y * (u : A)) k :=
  h.map (unitsInvConjMulEquiv u)

/-- Conjugation by $u \in A^\times$ preserves and reflects `IsDrazinInverseOf`. -/
theorem isDrazinInverseOf_units_inv_mul_mul_iff {u : Aˣ} {x y : A} {k : ℕ} :
    IsDrazinInverseOf (↑u⁻¹ * x * (u : A)) (↑u⁻¹ * y * (u : A)) k ↔ IsDrazinInverseOf x y k :=
  isDrazinInverseOf_map_iff_of_injective (unitsInvConjMulEquiv u).injective

/-- Conjugation by a unit $u \in A^\times$ preserves `IsDrazinInvertible`. -/
theorem IsDrazinInvertible.units_inv_mul_mul {x : A} (hx : IsDrazinInvertible x) (u : Aˣ) :
    IsDrazinInvertible (↑u⁻¹ * x * (u : A)) :=
  hx.map (unitsInvConjMulEquiv u)

/-- For any unit $u \in A^\times$ in a monoid $A$, $u^{-1} x u$ is Drazin invertible if and only if
$x$ is Drazin invertible. -/
theorem isDrazinInvertible_units_inv_mul_mul_iff {u : Aˣ} {x : A} :
    IsDrazinInvertible (↑u⁻¹ * x * (u : A)) ↔ IsDrazinInvertible x :=
  isDrazinInvertible_map_iff_of_bijective (unitsInvConjMulEquiv u).bijective

/-- Conjugation by a unit $u \in A^\times$ in a monoid $A$ preserves `drazinIndex`. -/
theorem drazinIndex_units_inv_mul_mul (u : Aˣ) (x : A) :
    drazinIndex (↑u⁻¹ * x * (u : A)) = drazinIndex x :=
  drazinIndex_map_of_bijective (unitsInvConjMulEquiv u).bijective x

/-- Conjugation by a unit $u \in A^\times$ preserves `IsGroupInvertible`. -/
theorem IsGroupInvertible.units_inv_mul_mul {x : A} (hx : IsGroupInvertible x) (u : Aˣ) :
    IsGroupInvertible (↑u⁻¹ * x * (u : A)) :=
  hx.map (unitsInvConjMulEquiv u)

/-- For any unit $u \in A^\times$ in a monoid $A$, $u^{-1} x u$ is group invertible if and only if
$x$ is group invertible. -/
theorem isGroupInvertible_units_inv_mul_mul_iff {u : Aˣ} {x : A} :
    IsGroupInvertible (↑u⁻¹ * x * (u : A)) ↔ IsGroupInvertible x :=
  ⟨fun h ↦ by simpa [mul_assoc] using IsGroupInvertible.units_inv_mul_mul h u⁻¹,
    fun h ↦ IsGroupInvertible.units_inv_mul_mul h u⟩

/-- For any `IsUnit` element $S \in A$, $S^{-1} x S$ is Drazin invertible if and only if $x$ is
Drazin invertible. -/
theorem IsUnit.isDrazinInvertible_inv_mul_mul_iff {S x : A} (hS : IsUnit S) :
    IsDrazinInvertible (↑hS.unit⁻¹ * x * S) ↔ IsDrazinInvertible x := by
  let u := hS.unit
  have hu : (u : A) = S := hS.unit_spec
  rw [show ↑hS.unit⁻¹ * x * S = ↑u⁻¹ * x * (u : A) by rw [hu]]
  exact isDrazinInvertible_units_inv_mul_mul_iff

/-- Conjugation by an `IsUnit` element $S \in A$ preserves `drazinIndex`. -/
theorem IsUnit.drazinIndex_inv_mul_mul {S : A} (hS : IsUnit S) (x : A) :
    drazinIndex (↑hS.unit⁻¹ * x * S) = drazinIndex x := by
  let u := hS.unit
  have hu : (u : A) = S := hS.unit_spec
  rw [show ↑hS.unit⁻¹ * x * S = ↑u⁻¹ * x * (u : A) by rw [hu]]
  exact drazinIndex_units_inv_mul_mul u x

/-- For any `IsUnit` element $S \in A$, $S^{-1} x S$ is group invertible if and only if $x$ is
group invertible. -/
theorem IsUnit.isGroupInvertible_inv_mul_mul_iff {S x : A} (hS : IsUnit S) :
    IsGroupInvertible (↑hS.unit⁻¹ * x * S) ↔ IsGroupInvertible x := by
  let u := hS.unit
  have hu : (u : A) = S := hS.unit_spec
  rw [show ↑hS.unit⁻¹ * x * S = ↑u⁻¹ * x * (u : A) by rw [hu]]
  exact isGroupInvertible_units_inv_mul_mul_iff

end MonoidSimilarity

section MonoidWithZeroSimilarity

variable {A : Type*} [MonoidWithZero A]

/-- In any monoid with zero $A$, conjugation by a unit $u \in A^\times$ commutes with
`drazinInverse`: $(u^{-1} x u)^d = u^{-1} x^d u$. -/
theorem drazinInverse_units_inv_mul_mul (u : Aˣ) (x : A) :
    drazinInverse (↑u⁻¹ * x * (u : A)) = ↑u⁻¹ * drazinInverse x * (u : A) := by
  by_cases hx : IsDrazinInvertible x
  · exact (IsDrazinInverseOf.units_inv_mul_mul
      hx.isDrazinInverseOf_drazinInverse u).eq_drazinInverse.symm
  · have hux : ¬ IsDrazinInvertible (↑u⁻¹ * x * (u : A)) :=
      mt isDrazinInvertible_units_inv_mul_mul_iff.mp hx
    rw [drazinInverse_eq_zero_of_not_isDrazinInvertible hux,
      drazinInverse_eq_zero_of_not_isDrazinInvertible hx, mul_zero, zero_mul]

/-- In any monoid with zero $A$, conjugation by an `IsUnit` element $S \in A$ commutes with
`drazinInverse`: $(S^{-1} x S)^d = S^{-1} x^d S$. -/
theorem IsUnit.drazinInverse_inv_mul_mul {S : A} (hS : IsUnit S) (x : A) :
    drazinInverse (↑hS.unit⁻¹ * x * S) = ↑hS.unit⁻¹ * drazinInverse x * S := by
  let u := hS.unit
  have hu : (u : A) = S := hS.unit_spec
  rw [show ↑hS.unit⁻¹ * x * S = ↑u⁻¹ * x * (u : A) by rw [hu],
    show ↑hS.unit⁻¹ * drazinInverse x * S = ↑u⁻¹ * drazinInverse x * (u : A) by rw [hu]]
  exact drazinInverse_units_inv_mul_mul u x

end MonoidWithZeroSimilarity

/-! ### Nonzero scalar-multiple laws for Drazin and group inverses -/

section ScalarMultiple

variable {𝕜 A : Type*} [Field 𝕜] [Semiring A] [Algebra 𝕜 A]

/-- In an algebra $A$ over a field $\mathbb{k}$, for any nonzero scalar $c \in \mathbb{k}$, $y$ is
an index-$k$ Drazin inverse of $c \cdot x$ if and only if $c \cdot y$ is an index-$k$ Drazin
inverse of $x$. -/
theorem isDrazinInverseOf_smul_iff {c : 𝕜} {x y : A} {k : ℕ} (hc : c ≠ 0) :
    IsDrazinInverseOf (c • x) y k ↔ IsDrazinInverseOf x (c • y) k := by
  rw [isDrazinInverseOf_iff, isDrazinInverseOf_iff]
  have hinj : Function.Injective (fun z : A ↦ c • z) :=
    fun u v huv ↦ by simpa [inv_smul_smul₀ hc] using congrArg (c⁻¹ • ·) huv
  have hpow_inj : Function.Injective (fun z : A ↦ c ^ k • z) := by
    have hck : c ^ k ≠ 0 := pow_ne_zero k hc
    exact fun u v huv ↦ by simpa [inv_smul_smul₀ hck] using congrArg ((c ^ k)⁻¹ • ·) huv
  refine ⟨fun ⟨hcomm, hyxy, hpow⟩ ↦ ⟨?_, ?_, ?_⟩, fun ⟨hcomm, hyxy, hpow⟩ ↦ ⟨?_, ?_, ?_⟩⟩
  · simpa only [Commute, SemiconjBy, smul_mul_assoc, mul_smul_comm] using hcomm
  · simpa only [smul_mul_assoc, mul_smul_comm] using congrArg (c • ·) hyxy
  · apply hpow_inj
    simpa only [smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm c (c ^ k)] using hpow
  · simpa only [Commute, SemiconjBy, smul_mul_assoc, mul_smul_comm] using hcomm
  · exact hinj (by simpa only [smul_mul_assoc, mul_smul_comm] using hyxy)
  · simpa only [smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (c ^ k) c] using
      congrArg (c ^ k • ·) hpow

/-- If $y$ is an index-$k$ Drazin inverse of $x$ in an algebra $A$ over a field $\mathbb{k}$ and
$c \ne 0$, then $c^{-1} \cdot y$ is an index-$k$ Drazin inverse of $c \cdot x$. -/
theorem IsDrazinInverseOf.smul {c : 𝕜} {x y : A} {k : ℕ}
    (h : IsDrazinInverseOf x y k) (hc : c ≠ 0) :
    IsDrazinInverseOf (c • x) (c⁻¹ • y) k := by
  rw [isDrazinInverseOf_smul_iff hc, smul_inv_smul₀ hc]
  exact h

/-- Scaling a Drazin-invertible element $x$ by a nonzero scalar $c \in \mathbb{k}$ preserves
`IsDrazinInvertible`. -/
theorem IsDrazinInvertible.smul {c : 𝕜} {x : A} (hx : IsDrazinInvertible x) (hc : c ≠ 0) :
    IsDrazinInvertible (c • x) := by
  rcases isDrazinInvertible_iff.mp hx with ⟨y, k, hy⟩
  exact isDrazinInvertible_iff.mpr ⟨c⁻¹ • y, k, IsDrazinInverseOf.smul hy hc⟩

/-- For any nonzero scalar $c \in \mathbb{k}$, $c \cdot x$ is Drazin invertible if and only if $x$
is Drazin invertible. -/
theorem isDrazinInvertible_smul_iff {c : 𝕜} {x : A} (hc : c ≠ 0) :
    IsDrazinInvertible (c • x) ↔ IsDrazinInvertible x :=
  ⟨fun h ↦ by simpa [inv_smul_smul₀ hc] using IsDrazinInvertible.smul h (inv_ne_zero hc),
    fun h ↦ IsDrazinInvertible.smul h hc⟩

/-- For any nonzero scalar $c \in \mathbb{k}$ and any $x \in A$,
$(c \cdot x)^d = c^{-1} \cdot x^d$. -/
theorem drazinInverse_smul {c : 𝕜} {x : A} (hc : c ≠ 0) :
    drazinInverse (c • x) = c⁻¹ • drazinInverse x := by
  by_cases hx : IsDrazinInvertible x
  · exact (IsDrazinInverseOf.smul hx.isDrazinInverseOf_drazinInverse hc).eq_drazinInverse.symm
  · have hcx : ¬ IsDrazinInvertible (c • x) := mt (isDrazinInvertible_smul_iff hc).mp hx
    rw [drazinInverse_eq_zero_of_not_isDrazinInvertible hcx,
      drazinInverse_eq_zero_of_not_isDrazinInvertible hx, smul_zero]

/-- For any nonzero scalar $c \in \mathbb{k}$ and any $x \in A$,
$\mathrm{ind}(c \cdot x) = \mathrm{ind}(x)$. -/
theorem drazinIndex_smul {c : 𝕜} {x : A} (hc : c ≠ 0) :
    drazinIndex (c • x) = drazinIndex x := by
  by_cases hx : IsDrazinInvertible x
  · have hcx : IsDrazinInvertible (c • x) := IsDrazinInvertible.smul hx hc
    refine le_antisymm
      (IsDrazinInverseOf.smul hx.isDrazinInverseOf_drazinInverse hc).drazinIndex_le ?_
    have hle :=
      (IsDrazinInverseOf.smul hcx.isDrazinInverseOf_drazinInverse
        (inv_ne_zero hc)).drazinIndex_le
    rwa [inv_smul_smul₀ hc] at hle
  · have hcx : ¬ IsDrazinInvertible (c • x) := mt (isDrazinInvertible_smul_iff hc).mp hx
    rw [drazinIndex_eq_zero_of_not_isDrazinInvertible hcx,
      drazinIndex_eq_zero_of_not_isDrazinInvertible hx]

/-- Scaling a group-invertible element $x$ by a nonzero scalar $c \in \mathbb{k}$ preserves
`IsGroupInvertible`. -/
theorem IsGroupInvertible.smul {c : 𝕜} {x : A} (hx : IsGroupInvertible x) (hc : c ≠ 0) :
    IsGroupInvertible (c • x) := by
  rcases isGroupInvertible_iff.mp hx with ⟨y, hy⟩
  exact isGroupInvertible_iff.mpr ⟨c⁻¹ • y, IsDrazinInverseOf.smul hy hc⟩

/-- For any nonzero scalar $c \in \mathbb{k}$, $c \cdot x$ is group invertible if and only if $x$
is group invertible. -/
theorem isGroupInvertible_smul_iff {c : 𝕜} {x : A} (hc : c ≠ 0) :
    IsGroupInvertible (c • x) ↔ IsGroupInvertible x :=
  ⟨fun h ↦ by simpa [inv_smul_smul₀ hc] using IsGroupInvertible.smul h (inv_ne_zero hc),
    fun h ↦ IsGroupInvertible.smul h hc⟩

end ScalarMultiple

/-! ### Squared-absorption, unit-index, group-inverse, and low-index criteria -/

section MonoidCriteria

variable {A : Type*} [Monoid A]

/-- Characterization of an index-$k$ Drazin inverse $m$ of $a$ in a monoid $A$ via commuting,
left-squared absorption $m^2 a = m$, and right power absorption $a^{k + 1} m = a^k$. -/
theorem isDrazinInverseOf_iff_sq_mul_and_pow_succ_mul {a m : A} {k : ℕ} :
    IsDrazinInverseOf a m k ↔ Commute a m ∧ m ^ 2 * a = m ∧ a ^ (k + 1) * m = a ^ k := by
  rw [isDrazinInverseOf_iff_pow_succ_mul]
  refine ⟨fun ⟨hc, hmam, hpow⟩ ↦ ⟨hc, ?_, hpow⟩, fun ⟨hc, hm2a, hpow⟩ ↦ ⟨hc, ?_, hpow⟩⟩
  · rw [sq, mul_assoc, ← hc.eq, ← mul_assoc, hmam]
  · rw [mul_assoc, hc.eq, ← mul_assoc, ← sq, hm2a]

/-- Characterization of an index-$k$ Drazin inverse $m$ of $a$ in a monoid $A$ via commuting,
right-squared absorption $a m^2 = m$, and right power absorption $a^{k + 1} m = a^k$. -/
theorem isDrazinInverseOf_iff_mul_sq_and_pow_succ_mul {a m : A} {k : ℕ} :
    IsDrazinInverseOf a m k ↔ Commute a m ∧ a * m ^ 2 = m ∧ a ^ (k + 1) * m = a ^ k := by
  rw [isDrazinInverseOf_iff_sq_mul_and_pow_succ_mul]
  exact ⟨fun ⟨hc, hm2a, hpow⟩ ↦ ⟨hc, (hc.pow_right 2).eq.trans hm2a, hpow⟩,
    fun ⟨hc, ham2, hpow⟩ ↦ ⟨hc, (hc.pow_right 2).symm.eq.trans ham2, hpow⟩⟩

/-- An element $b$ in a monoid $A$ is the group inverse (index-$1$ Drazin inverse) of $x$ if and
only if $b x b = b$, $x b = b x$, and $x b x = x$. -/
theorem isDrazinInverseOf_one_iff {x b : A} :
    IsDrazinInverseOf x b 1 ↔ b * x * b = b ∧ Commute x b ∧ x * b * x = x := by
  rw [isDrazinInverseOf_iff, pow_one]
  tauto

/-- An element $x$ in a monoid $A$ is group invertible if and only if there exists $b \in A$ such
that $b x b = b$, $x b = b x$, and $x b x = x$. -/
theorem isGroupInvertible_iff_exists_aba {x : A} :
    IsGroupInvertible x ↔ ∃ b : A, b * x * b = b ∧ Commute x b ∧ x * b * x = x := by
  simp_rw [isGroupInvertible_iff, isDrazinInverseOf_one_iff]

/-- An element $x$ in a monoid $A$ is group invertible if and only if $x$ is Drazin invertible and
$\mathrm{ind}(x) \le 1$. -/
theorem isGroupInvertible_iff_isDrazinInvertible_and_drazinIndex_le_one {x : A} :
    IsGroupInvertible x ↔ IsDrazinInvertible x ∧ drazinIndex x ≤ 1 := by
  refine ⟨fun hx ↦ ⟨hx.isDrazinInvertible, ?_⟩, fun ⟨hx, hle⟩ ↦ ?_⟩
  · rcases isGroupInvertible_iff.mp hx with ⟨b, hb⟩
    exact hb.drazinIndex_le
  · rcases hx.exists_isDrazinInverseOf_drazinIndex with ⟨b, hb⟩
    exact isGroupInvertible_iff.mpr ⟨b, hb.mono hle⟩

end MonoidCriteria

section MonoidZeroCriteria

variable {A : Type*} [Monoid A] [Zero A]

/-- For a Drazin-invertible element $x$ in a monoid equipped with $0$, $\mathrm{ind}(x) = 0$ if
and only if $x^d x = 1$. -/
theorem IsDrazinInvertible.drazinIndex_eq_zero_iff_drazinInverse_mul_self {x : A}
    (ha : IsDrazinInvertible x) :
    drazinIndex x = 0 ↔ drazinInverse x * x = 1 := by
  refine ⟨fun h0 ↦ ?_, fun hmul ↦ ?_⟩
  · have hd := h0 ▸ ha.isDrazinInverseOf_drazinInverse
    simpa using hd.pow_mul_self
  · have hc := ha.isDrazinInverseOf_drazinInverse.commute
    have hu : IsUnit x := ⟨⟨x, drazinInverse x, hc.eq.trans hmul, hmul⟩, rfl⟩
    exact hu.drazinIndex_eq_zero

/-- For a Drazin-invertible element $x$ in a monoid equipped with $0$, $\mathrm{ind}(x) = 0$ if
and only if $x x^d = 1$. -/
theorem IsDrazinInvertible.drazinIndex_eq_zero_iff_mul_drazinInverse {x : A}
    (ha : IsDrazinInvertible x) :
    drazinIndex x = 0 ↔ x * drazinInverse x = 1 := by
  rw [IsDrazinInvertible.drazinIndex_eq_zero_iff_drazinInverse_mul_self ha,
    ha.isDrazinInverseOf_drazinInverse.commute.eq]

/-- For a Drazin-invertible element $x$ in a monoid equipped with $0$ and any $k \in \mathbb{N}$,
$\mathrm{ind}(x) \le k$ if and only if $x^{k + 1} x^d = x^k$. -/
theorem IsDrazinInvertible.drazinIndex_le_iff_pow_succ_mul_drazinInverse {x : A} {k : ℕ}
    (ha : IsDrazinInvertible x) :
    drazinIndex x ≤ k ↔ x ^ (k + 1) * drazinInverse x = x ^ k := by
  rw [← ha.isDrazinInverseOf_iff_drazinIndex_le, isDrazinInverseOf_iff_pow_succ_mul]
  have hd := ha.isDrazinInverseOf_drazinInverse
  exact ⟨fun h ↦ h.2.2, fun hpow ↦ ⟨hd.commute, hd.mul_self, hpow⟩⟩

/-- For a Drazin-invertible element $x$ in a monoid equipped with $0$, $\mathrm{ind}(x) \le 1$ if
and only if $x^2 x^d = x$. -/
theorem IsDrazinInvertible.drazinIndex_le_one_iff_sq_mul_drazinInverse {x : A}
    (ha : IsDrazinInvertible x) :
    drazinIndex x ≤ 1 ↔ x ^ 2 * drazinInverse x = x := by
  simpa using IsDrazinInvertible.drazinIndex_le_iff_pow_succ_mul_drazinInverse ha (k := 1)

/-- A Drazin-invertible element $x$ in a monoid equipped with $0$ is group invertible if and only
if $x^2 x^d = x$. -/
theorem IsDrazinInvertible.isGroupInvertible_iff_sq_mul_drazinInverse {x : A}
    (ha : IsDrazinInvertible x) :
    IsGroupInvertible x ↔ x ^ 2 * drazinInverse x = x := by
  rw [isGroupInvertible_iff_isDrazinInvertible_and_drazinIndex_le_one,
    and_iff_right ha, IsDrazinInvertible.drazinIndex_le_one_iff_sq_mul_drazinInverse ha]

/-- If $x$ is Drazin invertible with $\mathrm{ind}(x) \le 2$ and $x^2 x^d \ne x$, then
$\mathrm{ind}(x) = 2$. -/
theorem IsDrazinInvertible.drazinIndex_eq_two_of_le_two {x : A}
    (ha : IsDrazinInvertible x) (hle : drazinIndex x ≤ 2)
    (hne : x ^ 2 * drazinInverse x ≠ x) :
    drazinIndex x = 2 := by
  have hnot : ¬ drazinIndex x ≤ 1 :=
    mt (IsDrazinInvertible.drazinIndex_le_one_iff_sq_mul_drazinInverse ha).mp hne
  omega

/-- If $x$ is Drazin invertible with $\mathrm{ind}(x) \le 2$, then $\mathrm{ind}(x) = 2$ if and
only if $x^2 x^d \ne x$. -/
theorem IsDrazinInvertible.drazinIndex_eq_two_iff_of_le_two {x : A}
    (ha : IsDrazinInvertible x) (hle : drazinIndex x ≤ 2) :
    drazinIndex x = 2 ↔ x ^ 2 * drazinInverse x ≠ x := by
  rw [ne_eq, ← IsDrazinInvertible.drazinIndex_le_one_iff_sq_mul_drazinInverse ha]
  omega

/-- For a Drazin-invertible element $x$ in a monoid equipped with $0$, $\mathrm{ind}(x) \le 2$ if
and only if $x^3 x^d = x^2$. -/
theorem IsDrazinInvertible.drazinIndex_le_two_iff_cube_mul_drazinInverse {x : A}
    (ha : IsDrazinInvertible x) :
    drazinIndex x ≤ 2 ↔ x ^ 3 * drazinInverse x = x ^ 2 :=
  IsDrazinInvertible.drazinIndex_le_iff_pow_succ_mul_drazinInverse ha (k := 2)

/-- If $x$ is Drazin invertible with $\mathrm{ind}(x) \le 3$, then $\mathrm{ind}(x) = 3$ if and
only if $x^3 x^d \ne x^2$. -/
theorem IsDrazinInvertible.drazinIndex_eq_three_iff_of_le_three {x : A}
    (ha : IsDrazinInvertible x) (hle : drazinIndex x ≤ 3) :
    drazinIndex x = 3 ↔ x ^ 3 * drazinInverse x ≠ x ^ 2 := by
  rw [ne_eq, ← IsDrazinInvertible.drazinIndex_le_two_iff_cube_mul_drazinInverse ha]
  omega

end MonoidZeroCriteria

/-! ### Universal two-idempotent difference identities and self-Drazin characterization -/

section IdempotentDifference

variable {A : Type*} [Ring A]

/-- For any two idempotents $P, Q$ in a unital ring $A$, $(P - Q)^2 = P - P Q - Q P + Q$. -/
theorem IsIdempotentElem.sub_sq_eq {P Q : A} (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) :
    (P - Q) ^ 2 = P - P * Q - Q * P + Q := by
  calc (P - Q) ^ 2 = P * P - P * Q - Q * P + Q * Q := by noncomm_ring
    _ = P - P * Q - Q * P + Q := by rw [hP.eq, hQ.eq]

/-- For any two idempotents $P, Q$ in a unital ring $A$,
$(P - Q)^3 = P - Q - (P Q P - Q P Q)$. -/
theorem IsIdempotentElem.sub_cube_eq {P Q : A} (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) :
    (P - Q) ^ 3 = P - Q - (P * Q * P - Q * P * Q) := by
  calc (P - Q) ^ 3 = (P - Q) ^ 2 * (P - Q) := pow_succ (P - Q) 2
    _ = (P - P * Q - Q * P + Q) * (P - Q) := by rw [IsIdempotentElem.sub_sq_eq hP hQ]
    _ = P * P - P * Q - P * Q * P + P * (Q * Q) - Q * (P * P) + Q * P * Q +
          Q * P - Q * Q := by noncomm_ring
    _ = P - Q - (P * Q * P - Q * P * Q) := by rw [hP.eq, hQ.eq]; abel

/-- For idempotents $P, Q$ in a unital ring $A$ satisfying $P Q P = Q P Q$, the difference $P - Q$
is its own Drazin inverse of index $1$. -/
theorem IsIdempotentElem.isDrazinInverseOf_sub_self_of_mul_self_eq {P Q : A}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (h : P * Q * P = Q * P * Q) :
    IsDrazinInverseOf (P - Q) (P - Q) 1 := by
  have hcube : (P - Q) ^ 3 = P - Q := by
    rw [IsIdempotentElem.sub_cube_eq hP hQ, h, sub_self, sub_zero]
  have hmul : (P - Q) * (P - Q) * (P - Q) = P - Q := by
    calc (P - Q) * (P - Q) * (P - Q) = (P - Q) ^ 3 := by noncomm_ring
      _ = P - Q := hcube
  exact isDrazinInverseOf_iff.mpr ⟨Commute.refl (P - Q), hmul, by simpa only [pow_one] using hmul⟩

/-- For idempotents $P, Q$ in a unital ring $A$ satisfying $P Q P = Q P Q$, the difference $P - Q$
is group invertible. -/
theorem IsIdempotentElem.isGroupInvertible_sub_of_mul_self_eq {P Q : A}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (h : P * Q * P = Q * P * Q) :
    IsGroupInvertible (P - Q) :=
  isGroupInvertible_iff.mpr
    ⟨P - Q, IsIdempotentElem.isDrazinInverseOf_sub_self_of_mul_self_eq hP hQ h⟩

/-- For any two idempotents $P, Q$ in a unital ring $A$, $(P - Q)^d = P - Q$ if and only if
$P Q P = Q P Q$. -/
theorem IsIdempotentElem.drazinInverse_sub_eq_self_iff {P Q : A}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) :
    drazinInverse (P - Q) = P - Q ↔ P * Q * P = Q * P * Q := by
  refine ⟨fun hd ↦ ?_,
    fun h ↦
      (IsIdempotentElem.isDrazinInverseOf_sub_self_of_mul_self_eq
        hP hQ h).eq_drazinInverse.symm⟩
  have hcube : (P - Q) ^ 3 = P - Q := by
    calc (P - Q) ^ 3 = (P - Q) * (P - Q) * (P - Q) := by noncomm_ring
      _ = drazinInverse (P - Q) * (P - Q) * drazinInverse (P - Q) := by rw [hd]
      _ = drazinInverse (P - Q) := drazinInverse_mul_self (P - Q)
      _ = P - Q := hd
  rw [IsIdempotentElem.sub_cube_eq hP hQ, sub_eq_self, sub_eq_zero] at hcube
  exact hcube

/-- For any two idempotents $P, Q$ in a unital ring $A$, $P - Q$ is Drazin invertible with Drazin
inverse $P - Q$ if and only if $P Q P = Q P Q$. -/
theorem IsIdempotentElem.isDrazinInvertible_and_drazinInverse_sub_eq_self_iff {P Q : A}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) :
    IsDrazinInvertible (P - Q) ∧ drazinInverse (P - Q) = P - Q ↔ P * Q * P = Q * P * Q :=
  ⟨fun h ↦ (IsIdempotentElem.drazinInverse_sub_eq_self_iff hP hQ).mp h.2,
    fun h ↦
      ⟨(IsIdempotentElem.isGroupInvertible_sub_of_mul_self_eq hP hQ h).isDrazinInvertible,
        (IsIdempotentElem.drazinInverse_sub_eq_self_iff hP hQ).mpr h⟩⟩

/-- For idempotents $P, Q$ in a unital ring $A$ satisfying $P Q P = Q$, the Drazin inverse of
$P - Q$ equals $P - Q$. -/
theorem IsIdempotentElem.drazinInverse_sub_eq_self_of_mul_self_eq_right {P Q : A}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (h : P * Q * P = Q) :
    drazinInverse (P - Q) = P - Q := by
  have hPQ : P * Q = Q := by
    calc P * Q = P * (P * Q * P) := by rw [h]
      _ = (P * P) * Q * P := by simp only [mul_assoc]
      _ = P * Q * P := by rw [hP.eq]
      _ = Q := h
  refine (IsIdempotentElem.drazinInverse_sub_eq_self_iff hP hQ).mpr ?_
  rw [h, mul_assoc, hPQ, hQ.eq]

end IdempotentDifference

/-- If $P$ is idempotent in a semigroup $S$ and $P Q P = Q$, then $P Q = Q$ and $Q P = Q$. -/
theorem IsIdempotentElem.mul_eq_right_and_left_of_mul_self_eq {S : Type*} [Semigroup S]
    {P Q : S} (hP : IsIdempotentElem P) (h : P * Q * P = Q) :
    P * Q = Q ∧ Q * P = Q := by
  refine ⟨?_, ?_⟩
  · calc P * Q = P * (P * Q * P) := by rw [h]
      _ = (P * P) * Q * P := by simp only [mul_assoc]
      _ = P * Q * P := by rw [hP.eq]
      _ = Q := h
  · calc Q * P = (P * Q * P) * P := by rw [h]
      _ = P * Q * (P * P) := by simp only [mul_assoc]
      _ = P * Q * P := by rw [hP.eq]
      _ = Q := h

end Papers.arxiv_0906_1406
