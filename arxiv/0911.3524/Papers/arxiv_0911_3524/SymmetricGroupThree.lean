module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanbo Li, "Radicals of symmetric cellular
   algebras", arXiv:0911.3524v1, https://arxiv.org/abs/0911.3524. Original paper copyright (c)
   2009 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_0911_3524.RadicalIdeal
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.Tactic.FinCases

/-!
# Example: The Group Algebra $\mathbb{Z}_3 S_3$

Formalizes the concrete worked example of the symmetric cellular algebra
`Z3S3 := MonoidAlgebra (ZMod 3) (Equiv.Perm (Fin 3))` at the end of Section 4 of Yanbo Li,
*Radicals of symmetric cellular algebras* (`arXiv:0911.3524v1`, `main.tex:662-702`), under standard
Lean axioms.

## Mathematical summary

* Over `ZMod 3`, `Equiv.Perm (Fin 3)` has adjacent transpositions `s1 := Equiv.swap 0 1`,
  `s2 := Equiv.swap 1 2`, and `6`-element basis `{1, s1, s2, s1*s2, s2*s1, s1*s2*s1}`
  (`z3s3PermBasis`).
* The inversion anti-automorphism `z3s3AntiInvolution` (`g ↦ g⁻¹`) and the `3`-cell strict
  Graham–Lehrer cellular basis `z3s3StrictCellularBasis` on `Λ = Fin 3` (`0 = (3)`, `1 = (2, 1)`,
  `2 = (1³)`) induce the Goodman cellular basis `z3s3CellBasis`.
* The identity-coefficient functional `z3s3Trace` is a symmetric perfect trace
  (`IsSymmetricPerfTrace` and `IsSymmetricAlgebraForm`), with dual cellular basis
  `dualCellElem z3s3CellBasis ...` matching all six formulas in `main.tex:678-686`.
* The cell classification yields `Λ₃ = {(3)}`, `Λ₂ = {(2, 1)}` (`G(1) = !![-1, -1; -1, -1]` of
  rank `1`), `Λ₁ = Λ₄ = {(1³)}`, and `Module.finrank (ZMod 3) (Ring.jacobson Z3S3) = 4`.
* For the five displayed products (`main.tex:691-699`), four match verbatim, whereas `main.tex:693`
  contains a literal typo: `C_{1,2}^{(2,1)} * D_{2,1}^{(2,1)}` equals
  `1 + s1 - s2*s1 - s1*s2*s1` rather than `1 + s1 - s2 - s1*s2*s1` (which does not lie in
  `Ring.jacobson Z3S3`). Moreover, the `ZMod 3`-span of the five corrected `C * D` products equals
  the `3`-dimensional ideal `I^Λ` (`zeroScalarIdeal`), whereas adding `I_D^Λ` (e.g., adjoining
  `D_{1,2}^{(2,1)} * C_{2,1}^{(2,1)}`) gives the `4`-dimensional radical
  `radicalSubIdeal z3s3CellBasis z3s3Trace_isSymmetricPerfTrace = Ring.jacobson Z3S3`.

## Source correspondence

* `main.tex` (`arXiv:0911.3524v1`, lines 662–702):
  * Basis `{1, s1, s2, s1*s2, s2*s1, s1*s2*s1}` (`main.tex:664-665`): `z3s3Perm`, `z3s3PermBasis`.
  * Cellular basis (`main.tex:666-676`): `z3s3StrictCellularBasis`, `z3s3CellBasis`.
  * Dual basis (`main.tex:676-686`): `z3s3Trace_isSymmetricPerfTrace`, `dualCellElem_z3s3_*`.
  * Cell classification and radical dimension (`main.tex:688-689`): `z3s3_lambdaThree_eq`,
    `z3s3_lambdaTwo_eq`, `z3s3_lambdaOne_eq`, `z3s3_lambdaFour_eq`, `z3s3_finrank_jacobson`.
  * Five displayed products and ideal `I = rad A` (`main.tex:691-701`):
    `z3s3_prod1_eq` through `z3s3_prod5_eq`, `z3s3_prod2_literal_ne`,
    `z3s3_prod2_literal_notMem_jacobson`, `z3s3_finrank_displayedProductsSpan`,
    `z3s3_displayedProductsSpan_eq_zeroScalarIdeal`, `z3s3_finrank_radicalSubIdeal`,
    `z3s3_radicalSubIdeal_eq_jacobson`.

## Formalization notes

* `main.tex:693`: the displayed product `C_{1,2}^{(2,1)} D_{2,1}^{(2,1)} = 1 + s1 - s2 - s1*s2*s1`
  is false (`z3s3_prod2_literal_ne`), and the printed right-hand side does not lie in
  `Ring.jacobson Z3S3` (`z3s3_prod2_literal_notMem_jacobson`); the exact product is
  `1 + s1 - s2*s1 - s1*s2*s1` (`z3s3_prod2_eq`). Furthermore, the `ZMod 3`-span of those five
  corrected `C * D` products alone equals `I^Λ` and has dimension `3`
  (`z3s3_finrank_displayedProductsSpan`), whereas `I = I^Λ + I_D^Λ` (`radicalSubIdeal`) has
  dimension `4` and equals `Ring.jacobson Z3S3` (`z3s3_finrank_radicalSubIdeal`,
  `z3s3_radicalSubIdeal_eq_jacobson`).
-/

public section

namespace Papers.arxiv_0911_3524

open Module Submodule Algebra
open scoped Matrix

section GroupAndBasis

/-- The symmetric group algebra `𝔽₃[S₃]` over `ZMod 3`. -/
abbrev Z3S3 : Type :=
  MonoidAlgebra (ZMod 3) (Equiv.Perm (Fin 3))

/-- The adjacent transposition `s₁ = (0 1)` in `S₃`. -/
def s1 : Equiv.Perm (Fin 3) :=
  Equiv.swap (0 : Fin 3) 1

/-- The adjacent transposition `s₂ = (1 2)` in `S₃`. -/
def s2 : Equiv.Perm (Fin 3) :=
  Equiv.swap (1 : Fin 3) 2

/-- The group algebra element corresponding to `g ∈ S₃`. -/
noncomputable def z3s3Of (g : Equiv.Perm (Fin 3)) : Z3S3 :=
  MonoidAlgebra.of (ZMod 3) (Equiv.Perm (Fin 3)) g

theorem z3s3Of_def (g : Equiv.Perm (Fin 3)) :
    z3s3Of g = MonoidAlgebra.of (ZMod 3) (Equiv.Perm (Fin 3)) g := by
  rfl

@[simp]
theorem z3s3Of_one : z3s3Of 1 = (1 : Z3S3) :=
  map_one (MonoidAlgebra.of (ZMod 3) (Equiv.Perm (Fin 3)))

@[simp]
theorem z3s3Of_mul (g h : Equiv.Perm (Fin 3)) :
    z3s3Of (g * h) = z3s3Of g * z3s3Of h :=
  map_mul (MonoidAlgebra.of (ZMod 3) (Equiv.Perm (Fin 3))) g h

/-- Standard listing `{1, s₁, s₂, s₁s₂, s₂s₁, s₁s₂s₁}` of `Equiv.Perm (Fin 3)`. -/
def z3s3Perm : Fin 6 → Equiv.Perm (Fin 3)
  | 0 => 1
  | 1 => s1
  | 2 => s2
  | 3 => s1 * s2
  | 4 => s2 * s1
  | 5 => s1 * s2 * s1

private theorem z3s3Perm_injective : Function.Injective z3s3Perm := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

private theorem z3s3Perm_surjective : Function.Surjective z3s3Perm := by
  intro g
  have hmem : ∀ x ∈ (Finset.univ : Finset (Equiv.Perm (Fin 3))),
      x ∈ Finset.image z3s3Perm Finset.univ := by decide
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hmem g (Finset.mem_univ g))
  exact ⟨i, hi⟩

/-- Bijection `Fin 6 ≃ Equiv.Perm (Fin 3)` sending `0..5` to `1, s₁, s₂, s₁s₂, s₂s₁, s₁s₂s₁`. -/
noncomputable def z3s3PermEquiv : Fin 6 ≃ Equiv.Perm (Fin 3) :=
  Equiv.ofBijective z3s3Perm ⟨z3s3Perm_injective, z3s3Perm_surjective⟩

@[simp]
theorem z3s3PermEquiv_apply (i : Fin 6) : z3s3PermEquiv i = z3s3Perm i := by
  rfl

/-- The `6`-element `ZMod 3`-basis `{1, s₁, s₂, s₁s₂, s₂s₁, s₁s₂s₁}` of `Z3S3`. -/
noncomputable def z3s3PermBasis : Basis (Fin 6) (ZMod 3) Z3S3 :=
  (MonoidAlgebra.basis (Equiv.Perm (Fin 3)) (ZMod 3)).reindex z3s3PermEquiv.symm

@[simp]
theorem z3s3PermBasis_apply (i : Fin 6) : z3s3PermBasis i = z3s3Of (z3s3Perm i) := by
  rw [z3s3PermBasis, Basis.reindex_apply, Equiv.symm_symm, z3s3PermEquiv_apply,
    MonoidAlgebra.basis_apply, z3s3Of_def, MonoidAlgebra.of_apply]

@[simp]
theorem z3s3PermBasis_repr_apply (x : Z3S3) (i : Fin 6) :
    z3s3PermBasis.repr x i = x.coeff (z3s3Perm i) := by
  rw [z3s3PermBasis, Basis.repr_reindex_apply, Equiv.symm_symm, z3s3PermEquiv_apply]; rfl

/-- Dimension `dim_{𝔽₃}(𝔽₃[S₃]) = 6`. -/
theorem z3s3_finrank : Module.finrank (ZMod 3) Z3S3 = 6 := by
  rw [Module.finrank_eq_card_basis z3s3PermBasis, Fintype.card_fin]

private def z3s3MulIdx : Fin 6 → Fin 6 → Fin 6
  | 0, j => j
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2 | 1, 4 => 5 | 1, 5 => 4
  | 2, 0 => 2 | 2, 1 => 4 | 2, 2 => 0 | 2, 3 => 5 | 2, 4 => 1 | 2, 5 => 3
  | 3, 0 => 3 | 3, 1 => 5 | 3, 2 => 1 | 3, 3 => 4 | 3, 4 => 0 | 3, 5 => 2
  | 4, 0 => 4 | 4, 1 => 2 | 4, 2 => 5 | 4, 3 => 0 | 4, 4 => 3 | 4, 5 => 1
  | 5, 0 => 5 | 5, 1 => 3 | 5, 2 => 4 | 5, 3 => 1 | 5, 4 => 2 | 5, 5 => 0

private def z3s3InvIdx : Fin 6 → Fin 6
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 3 | 5 => 5

private theorem z3s3Perm_z3s3MulIdx (i j : Fin 6) :
    z3s3Perm (z3s3MulIdx i j) = z3s3Perm i * z3s3Perm j := by
  fin_cases i <;> fin_cases j <;> decide

private theorem z3s3Perm_z3s3InvIdx (i : Fin 6) :
    z3s3Perm (z3s3InvIdx i) = (z3s3Perm i)⁻¹ := by
  fin_cases i <;> decide

private theorem z3s3PermBasis_mul (i j : Fin 6) :
    z3s3PermBasis i * z3s3PermBasis j = z3s3PermBasis (z3s3MulIdx i j) := by
  rw [z3s3PermBasis_apply, z3s3PermBasis_apply, z3s3PermBasis_apply, ← z3s3Of_mul,
    z3s3Perm_z3s3MulIdx]

private theorem z3s3_coord_mul (x y : Z3S3) (k : Fin 6) :
    z3s3PermBasis.repr (x * y) k =
      ∑ i : Fin 6, z3s3PermBasis.repr x i * z3s3PermBasis.repr y (z3s3MulIdx (z3s3InvIdx i) k) := by
  rw [z3s3PermBasis_repr_apply, MonoidAlgebra.coeff_mul_apply_left,
    Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
  rw [← Fintype.sum_equiv z3s3PermEquiv
    (fun i ↦ z3s3PermBasis.repr x i * z3s3PermBasis.repr y (z3s3MulIdx (z3s3InvIdx i) k))
    (fun h ↦ x.coeff h * y.coeff (h⁻¹ * z3s3Perm k)) fun i ↦ by
      rw [z3s3PermEquiv_apply, z3s3PermBasis_repr_apply, z3s3PermBasis_repr_apply,
        z3s3Perm_z3s3MulIdx, z3s3Perm_z3s3InvIdx]]

private def z3s3VecMul (v w : Fin 6 → ZMod 3) (k : Fin 6) : ZMod 3 :=
  ∑ i : Fin 6, v i * w (z3s3MulIdx (z3s3InvIdx i) k)

private theorem z3s3_coord_mul_eq_vecMul {x y : Z3S3} {v w : Fin 6 → ZMod 3}
    (hx : ∀ i, z3s3PermBasis.repr x i = v i) (hy : ∀ i, z3s3PermBasis.repr y i = w i)
    (k : Fin 6) : z3s3PermBasis.repr (x * y) k = z3s3VecMul v w k := by
  rw [z3s3_coord_mul]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hx i, hy _]

private theorem z3s3_ext_vec {x y : Z3S3} {v w : Fin 6 → ZMod 3}
    (hx : ∀ i, z3s3PermBasis.repr x i = v i) (hy : ∀ i, z3s3PermBasis.repr y i = w i)
    (h : v = w) : x = y :=
  z3s3PermBasis.ext_elem fun k ↦ by rw [hx k, hy k, h]

private theorem z3s3_coord_one (k : Fin 6) :
    z3s3PermBasis.repr (1 : Z3S3) k = if k = 0 then 1 else 0 := by
  rw [z3s3PermBasis_repr_apply, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  fin_cases k <;> decide

private theorem z3s3_coord_of (i k : Fin 6) :
    z3s3PermBasis.repr (z3s3Of (z3s3Perm i)) k = if k = i then 1 else 0 := by
  rw [← z3s3PermBasis_apply, Basis.repr_self, Finsupp.single_apply]
  simp [eq_comm]

private theorem z3s3_coord_basis (j i : Fin 6) :
    z3s3PermBasis.repr (z3s3PermBasis j) i = if i = j then 1 else 0 := by
  rw [Basis.repr_self, Finsupp.single_apply]
  simp [eq_comm]

private noncomputable def z3s3AntiHom : Z3S3 →ₐ[ZMod 3] Z3S3ᵐᵒᵖ :=
  MonoidAlgebra.lift (ZMod 3) Z3S3ᵐᵒᵖ (Equiv.Perm (Fin 3))
    { toFun := fun g ↦ MulOpposite.op (z3s3Of g⁻¹)
      map_one' := by simp
      map_mul' := fun g h ↦ by rw [mul_inv_rev, z3s3Of_mul, MulOpposite.op_mul] }

private theorem z3s3AntiHom_single (p : Equiv.Perm (Fin 3)) (r : ZMod 3) :
    z3s3AntiHom (MonoidAlgebra.single p r) = MulOpposite.op (MonoidAlgebra.single p⁻¹ r) := by
  dsimp [z3s3AntiHom]; rw [MonoidAlgebra.lift_single]
  change r • MulOpposite.op (z3s3Of p⁻¹) = MulOpposite.op (MonoidAlgebra.single p⁻¹ r)
  rw [← MulOpposite.op_smul, z3s3Of_def, MonoidAlgebra.of_apply, MonoidAlgebra.smul_single,
    smul_eq_mul, mul_one]

private theorem z3s3AntiHom_involutive (x : Z3S3) :
    (z3s3AntiHom (z3s3AntiHom x).unop).unop = x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ ha hb => rw [map_add, MulOpposite.unop_add, map_add, MulOpposite.unop_add, ha, hb]
  | single p _ =>
    rw [z3s3AntiHom_single, MulOpposite.unop_op, z3s3AntiHom_single, MulOpposite.unop_op, inv_inv]

/-- Canonical inversion `ZMod 3`-algebra anti-involution `g ↦ g⁻¹` on `Z3S3`. -/
noncomputable def z3s3AntiInvolution : Z3S3 ≃ₐ[ZMod 3] Z3S3ᵐᵒᵖ :=
  { toFun := z3s3AntiHom
    invFun := fun y ↦ (z3s3AntiHom y.unop).unop
    left_inv := z3s3AntiHom_involutive
    right_inv := fun y ↦ MulOpposite.unop_injective (z3s3AntiHom_involutive y.unop)
    map_mul' := z3s3AntiHom.map_mul
    map_add' := z3s3AntiHom.map_add
    commutes' := z3s3AntiHom.commutes }

@[simp]
theorem z3s3AntiInvolution_unop_of (g : Equiv.Perm (Fin 3)) :
    (z3s3AntiInvolution (z3s3Of g)).unop = z3s3Of g⁻¹ := by
  change (z3s3AntiHom (MonoidAlgebra.single g 1)).unop = MonoidAlgebra.single g⁻¹ 1
  rw [z3s3AntiHom_single, MulOpposite.unop_op]

@[simp]
theorem z3s3AntiInvolution_involutive (x : Z3S3) :
    (z3s3AntiInvolution (z3s3AntiInvolution x).unop).unop = x :=
  z3s3AntiHom_involutive x

private theorem z3s3_coeff_antiInvolution (x : Z3S3) (k : Fin 6) :
    z3s3PermBasis.repr (z3s3AntiInvolution x).unop k =
      z3s3PermBasis.repr x (z3s3InvIdx k) := by
  simp only [z3s3PermBasis_repr_apply]
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ ha hb =>
    simp only [map_add, MulOpposite.unop_add, MonoidAlgebra.coeff_add, Finsupp.coe_add,
      Pi.add_apply, ha, hb]
  | single p r =>
    change (z3s3AntiHom (MonoidAlgebra.single p r)).unop.coeff (z3s3Perm k) = _
    rw [z3s3AntiHom_single, MulOpposite.unop_op, MonoidAlgebra.coeff_single,
      MonoidAlgebra.coeff_single, z3s3Perm_z3s3InvIdx]
    simp [Finsupp.single_apply, inv_eq_iff_eq_inv]

end GroupAndBasis

section CellularBasisConstruction

/-- Cell sizes for the cellular poset `Λ = Fin 3` (`0 = (3)`, `1 = (2, 1)`, `2 = (1³)`):
`|M(0)| = 1`, `|M(1)| = 2`, `|M(2)| = 1`. -/
abbrev z3s3CellSize : Fin 3 → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 1

private def z3s3CellIndexEquiv :
    (Σ μ : Fin 3, Fin (z3s3CellSize μ) × Fin (z3s3CellSize μ)) ≃ Fin 6 where
  toFun
    | ⟨0, _, _⟩ => 0 | ⟨1, 0, 0⟩ => 1 | ⟨1, 0, 1⟩ => 2
    | ⟨1, 1, 0⟩ => 3 | ⟨1, 1, 1⟩ => 4 | ⟨2, _, _⟩ => 5
  invFun
    | 0 => ⟨0, 0, 0⟩ | 1 => ⟨1, 0, 0⟩ | 2 => ⟨1, 0, 1⟩
    | 3 => ⟨1, 1, 0⟩ | 4 => ⟨1, 1, 1⟩ | 5 => ⟨2, 0, 0⟩
  left_inv p := by rcases p with ⟨μ, s, t⟩; fin_cases μ <;> fin_cases s <;> fin_cases t <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def z3s3CellVec : Fin 6 → Fin 6 → ZMod 3
  | 0 => ![1, 1, 1, 1, 1, 1]
  | 1 => ![1, 1, 0, 0, 0, 0]
  | 2 => ![0, 0, 1, 1, 0, 0]
  | 3 => ![0, 0, 1, 0, 1, 0]
  | 4 => ![1, 0, 0, 0, 0, 1]
  | 5 => ![1, 0, 0, 0, 0, 0]

private def z3s3DualVec : Fin 6 → Fin 6 → ZMod 3
  | 0 => ![0, 0, 2, 1, 1, 0]
  | 1 => ![0, 1, 1, 2, 2, 0]
  | 2 => ![0, 0, 1, 0, 2, 0]
  | 3 => ![0, 0, 1, 2, 0, 0]
  | 4 => ![0, 0, 1, 2, 2, 1]
  | 5 => ![1, 2, 2, 1, 1, 2]

private def z3s3CellMat : Matrix (Fin 6) (Fin 6) (ZMod 3) :=
  Matrix.of fun i j ↦ z3s3CellVec j i

private def z3s3CellInvMat : Matrix (Fin 6) (Fin 6) (ZMod 3) :=
  Matrix.of fun i j ↦ z3s3DualVec i j

private theorem z3s3CellMat_mul_inv : z3s3CellMat * z3s3CellInvMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private theorem z3s3CellInvMat_mul : z3s3CellInvMat * z3s3CellMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private noncomputable def z3s3CellChangeEquiv : Z3S3 ≃ₗ[ZMod 3] Z3S3 :=
  LinearEquiv.ofLinearMap
    (Matrix.toLin z3s3PermBasis z3s3PermBasis z3s3CellMat)
    (Matrix.toLin z3s3PermBasis z3s3PermBasis z3s3CellInvMat)
    (by
      rw [← Matrix.toLin_mul z3s3PermBasis z3s3PermBasis z3s3PermBasis,
        z3s3CellMat_mul_inv, Matrix.toLin_one])
    (by
      rw [← Matrix.toLin_mul z3s3PermBasis z3s3PermBasis z3s3PermBasis,
        z3s3CellInvMat_mul, Matrix.toLin_one])

private noncomputable def z3s3RawCellBasis :
    Basis (Σ μ : Fin 3, Fin (z3s3CellSize μ) × Fin (z3s3CellSize μ)) (ZMod 3) Z3S3 :=
  (z3s3PermBasis.map z3s3CellChangeEquiv).reindex z3s3CellIndexEquiv.symm

private theorem z3s3RawCellBasis_coord
    (p : Σ μ : Fin 3, Fin (z3s3CellSize μ) × Fin (z3s3CellSize μ)) (k : Fin 6) :
    z3s3PermBasis.repr (z3s3RawCellBasis p) k = z3s3CellVec (z3s3CellIndexEquiv p) k := by
  rw [z3s3RawCellBasis, Basis.reindex_apply, Equiv.symm_symm, Basis.map_apply]
  change z3s3PermBasis.repr
    ((Matrix.toLin z3s3PermBasis z3s3PermBasis z3s3CellMat)
      (z3s3PermBasis (z3s3CellIndexEquiv p))) k = _
  rw [Matrix.toLin_apply, map_sum, Finset.sum_apply']
  simp [-z3s3PermBasis_repr_apply, z3s3_coord_of, Matrix.mulVec, dotProduct, z3s3CellMat]

private theorem z3s3RawCellBasis_repr_apply (x : Z3S3)
    (p : Σ μ : Fin 3, Fin (z3s3CellSize μ) × Fin (z3s3CellSize μ)) :
    z3s3RawCellBasis.repr x p =
      ∑ j : Fin 6, z3s3DualVec (z3s3CellIndexEquiv p) j * z3s3PermBasis.repr x j := by
  have h1 : z3s3RawCellBasis.repr x p =
      z3s3PermBasis.repr (z3s3CellChangeEquiv.symm x) (z3s3CellIndexEquiv p) := by
    rw [z3s3RawCellBasis, Basis.repr_reindex_apply, Equiv.symm_symm, Basis.map_repr]; rfl
  rw [h1]
  change z3s3PermBasis.repr ((Matrix.toLin z3s3PermBasis z3s3PermBasis z3s3CellInvMat) x)
    (z3s3CellIndexEquiv p) = _
  rw [Matrix.toLin_apply, map_sum, Finset.sum_apply']
  simp [-z3s3PermBasis_repr_apply, z3s3_coord_of, Matrix.mulVec, dotProduct, z3s3CellInvMat]

private noncomputable def z3s3SgnHom : Z3S3 →ₐ[ZMod 3] ZMod 3 :=
  MonoidAlgebra.lift (ZMod 3) (ZMod 3) (Equiv.Perm (Fin 3))
    { toFun := fun g ↦ ((Equiv.Perm.sign g : ℤ) : ZMod 3)
      map_one' := by simp
      map_mul' := fun g h ↦ by simp [Equiv.Perm.sign_mul] }

private def z3s3SgnVec : Fin 6 → ZMod 3 := ![1, 2, 2, 1, 1, 2]

private theorem z3s3SgnHom_apply (x : Z3S3) :
    z3s3SgnHom x = ∑ i : Fin 6, z3s3SgnVec i * z3s3PermBasis.repr x i := by
  conv_lhs => rw [← z3s3PermBasis.sum_repr x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm, z3s3PermBasis_apply, z3s3Of_def, MonoidAlgebra.of_apply]
  dsimp [z3s3SgnHom]; rw [MonoidAlgebra.lift_single, one_smul]
  congr 1
  change ((Equiv.Perm.sign (z3s3Perm i) : ℤ) : ZMod 3) = z3s3SgnVec i
  fin_cases i <;> decide

private noncomputable def z3s3AugHom : Z3S3 →ₐ[ZMod 3] ZMod 3 :=
  MonoidAlgebra.lift (ZMod 3) (ZMod 3) (Equiv.Perm (Fin 3)) 1

private theorem z3s3AugHom_apply (x : Z3S3) :
    z3s3AugHom x = ∑ i : Fin 6, z3s3PermBasis.repr x i := by
  conv_lhs => rw [← z3s3PermBasis.sum_repr x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [map_smul, smul_eq_mul, z3s3PermBasis_apply, z3s3Of_def, MonoidAlgebra.of_apply,
    z3s3AugHom, MonoidAlgebra.lift_single, MonoidHom.one_apply, mul_one]

private def z3s3CellActionMat' (k : Fin 6) (u s : Fin 2) : ZMod 3 :=
  match u, s, k with
  | 0, 0, 0 => 1 | 0, 0, 1 => 1 | 0, 0, 2 => 0 | 0, 0, 3 => 2 | 0, 0, 4 => 0 | 0, 0, 5 => 2
  | 0, 1, 0 => 0 | 0, 1, 1 => 2 | 0, 1, 2 => 1 | 0, 1, 3 => 1 | 0, 1, 4 => 2 | 0, 1, 5 => 0
  | 1, 0, 0 => 0 | 1, 0, 1 => 0 | 1, 0, 2 => 1 | 1, 0, 3 => 2 | 1, 0, 4 => 1 | 1, 0, 5 => 2
  | 1, 1, 0 => 1 | 1, 1, 1 => 2 | 1, 1, 2 => 0 | 1, 1, 3 => 0 | 1, 1, 4 => 2 | 1, 1, 5 => 1

private def z3s3Cell1Rem (j : Fin 6) (s : Fin 2) : ZMod 3 :=
  match s with
  | 0 => if j = 3 ∨ j = 5 then 1 else 0
  | 1 => if j = 1 ∨ j = 4 then 1 else 0

private theorem z3s3RawCellBasis_mul_cell0 (j : Fin 6) :
    z3s3PermBasis j * z3s3RawCellBasis ⟨0, 0, 0⟩ = z3s3RawCellBasis ⟨0, 0, 0⟩ := by
  apply z3s3_ext_vec (z3s3_coord_mul_eq_vecMul (z3s3_coord_basis j)
    (z3s3RawCellBasis_coord ⟨0, 0, 0⟩)) (z3s3RawCellBasis_coord ⟨0, 0, 0⟩)
  ext k; fin_cases j <;> fin_cases k <;> decide

private theorem z3s3PermBasis_mul_cell1 (j : Fin 6) (s t : Fin 2) :
    z3s3PermBasis j * z3s3RawCellBasis ⟨1, s, t⟩ =
      ∑ u : Fin 2, z3s3CellActionMat' j u s • z3s3RawCellBasis ⟨1, u, t⟩ +
        z3s3Cell1Rem j s • z3s3RawCellBasis ⟨0, 0, 0⟩ := by
  refine z3s3_ext_vec (z3s3_coord_mul_eq_vecMul (z3s3_coord_basis j)
    (z3s3RawCellBasis_coord ⟨1, s, t⟩))
    (fun k ↦ by
      simp only [map_add, map_sum, map_smul, Finsupp.coe_add, Finset.sum_apply',
        Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, z3s3RawCellBasis_coord]; rfl)
    ?_
  ext k
  fin_cases s <;> fin_cases t <;> fin_cases j <;> fin_cases k <;> decide

private theorem z3s3RawCellBasis_mul_cell2_coord (j : Fin 6) :
    z3s3RawCellBasis.repr
        (z3s3PermBasis j * z3s3RawCellBasis ⟨2, 0, 0⟩ - z3s3SgnVec j • z3s3RawCellBasis ⟨2, 0, 0⟩)
        ⟨2, 0, 0⟩ = 0 := by
  rw [map_sub, Finsupp.sub_apply, map_smul, Finsupp.smul_apply, Basis.repr_self,
    Finsupp.single_eq_same, smul_eq_mul, mul_one, z3s3RawCellBasis_repr_apply]
  simp only [z3s3_coord_mul_eq_vecMul (z3s3_coord_basis j) (z3s3RawCellBasis_coord ⟨2, 0, 0⟩)]
  fin_cases j <;> decide

private theorem z3s3RawCellBasis_mul_of_mem_lower (a : Z3S3) (μ : Fin 3)
    (s : Fin (z3s3CellSize μ)) :
    ∃ r : Fin (z3s3CellSize μ) → ZMod 3, ∀ t : Fin (z3s3CellSize μ),
      a * z3s3RawCellBasis ⟨μ, s, t⟩ -
          ∑ u : Fin (z3s3CellSize μ), r u • z3s3RawCellBasis ⟨μ, u, t⟩ ∈
        span (ZMod 3) (z3s3RawCellBasis '' {i | i.1 < μ}) := by
  have hsplit : μ = 0 ∨ μ = 1 ∨ μ = 2 := by fin_cases μ <;> simp
  rcases hsplit with rfl | rfl | rfl
  · obtain rfl : s = 0 := Subsingleton.elim _ _
    refine ⟨fun _ ↦ z3s3AugHom a, fun t ↦ ?_⟩
    obtain rfl : t = 0 := Subsingleton.elim _ _
    have h0 : a * z3s3RawCellBasis ⟨0, 0, 0⟩ -
        ∑ u : Fin (z3s3CellSize 0), z3s3AugHom a • z3s3RawCellBasis ⟨0, u, 0⟩ = 0 := by
      rw [Fintype.sum_unique, Fin.default_eq_zero]
      conv_lhs =>
        arg 1; arg 1; rw [← z3s3PermBasis.sum_repr a]
      rw [Finset.sum_mul, z3s3AugHom_apply, Finset.sum_smul]
      refine sub_eq_zero.mpr (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [smul_mul_assoc, z3s3RawCellBasis_mul_cell0]
    rw [h0]
    exact zero_mem _
  · refine ⟨fun u ↦ ∑ j : Fin 6, z3s3PermBasis.repr a j * z3s3CellActionMat' j u s, fun t ↦ ?_⟩
    have hdiff : a * z3s3RawCellBasis ⟨1, s, t⟩ -
        ∑ u : Fin 2, (∑ j : Fin 6, z3s3PermBasis.repr a j * z3s3CellActionMat' j u s) •
          z3s3RawCellBasis ⟨1, u, t⟩ =
        (∑ j : Fin 6, z3s3PermBasis.repr a j * z3s3Cell1Rem j s) • z3s3RawCellBasis ⟨0, 0, 0⟩ := by
      conv_lhs => arg 1; arg 1; rw [← z3s3PermBasis.sum_repr a]
      rw [Finset.sum_mul]
      have hsum : (∑ i : Fin 6, (z3s3PermBasis.repr a i • z3s3PermBasis i) *
          z3s3RawCellBasis ⟨1, s, t⟩) =
          ∑ i : Fin 6, z3s3PermBasis.repr a i •
            (∑ u : Fin 2, z3s3CellActionMat' i u s • z3s3RawCellBasis ⟨1, u, t⟩ +
              z3s3Cell1Rem i s • z3s3RawCellBasis ⟨0, 0, 0⟩) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_mul_assoc, z3s3PermBasis_mul_cell1]
      rw [hsum]
      simp_rw [smul_add]
      rw [Finset.sum_add_distrib]
      simp_rw [Finset.smul_sum, smul_smul, Finset.sum_smul]
      conv_lhs =>
        arg 1; arg 1
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      abel
    rw [hdiff]
    exact smul_mem _ _ (subset_span ⟨⟨0, 0, 0⟩, by decide, rfl⟩)
  · obtain rfl : s = 0 := Subsingleton.elim _ _
    refine ⟨fun _ ↦ z3s3SgnHom a, fun t ↦ ?_⟩
    obtain rfl : t = 0 := Subsingleton.elim _ _
    rw [Fintype.sum_unique, Fin.default_eq_zero, z3s3RawCellBasis.mem_span_image]
    rintro ⟨ν, u, v⟩ hi
    by_contra hlt
    have hν : ν = 0 ∨ ν = 1 ∨ ν = 2 := by fin_cases ν <;> simp
    rcases hν with rfl | rfl | rfl
    · exact absurd (by decide : (0 : Fin 3) < 2) hlt
    · exact absurd (by decide : (1 : Fin 3) < 2) hlt
    · obtain rfl : u = 0 := Subsingleton.elim _ _
      obtain rfl : v = 0 := Subsingleton.elim _ _
      have hcoord : z3s3RawCellBasis.repr
          (a * z3s3RawCellBasis ⟨2, 0, 0⟩ - z3s3SgnHom a • z3s3RawCellBasis ⟨2, 0, 0⟩)
          ⟨2, 0, 0⟩ = 0 := by
        have hsub : a * z3s3RawCellBasis ⟨2, 0, 0⟩ -
            z3s3SgnHom a • z3s3RawCellBasis ⟨2, 0, 0⟩ =
            ∑ j : Fin 6, z3s3PermBasis.repr a j •
              (z3s3PermBasis j * z3s3RawCellBasis ⟨2, 0, 0⟩ -
                z3s3SgnVec j • z3s3RawCellBasis ⟨2, 0, 0⟩) := by
          conv_lhs =>
            arg 1; arg 1; rw [← z3s3PermBasis.sum_repr a]
          rw [z3s3SgnHom_apply, Finset.sum_mul, Finset.sum_smul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_mul_assoc, mul_comm (z3s3SgnVec j), mul_smul, ← smul_sub]
        rw [hsub, map_sum, Finset.sum_apply']
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [map_smul, Finsupp.smul_apply, z3s3RawCellBasis_mul_cell2_coord, smul_zero]
      exact Finsupp.mem_support_iff.mp hi hcoord

/-- Strict Graham–Lehrer `TauCeti.CellularBasis` of `Z3S3` over `Λ = Fin 3` (`0 = (3)`,
`1 = (2, 1)`, `2 = (1³)`). -/
noncomputable def z3s3StrictCellularBasis :
    TauCeti.CellularBasis (ZMod 3) Z3S3 (fun μ : Fin 3 ↦ Fin (z3s3CellSize μ)) where
  basis := z3s3RawCellBasis
  antiInvolution := z3s3AntiInvolution
  unop_antiInvolution_basis μ s t := by
    apply z3s3PermBasis.ext_elem; intro k
    rw [z3s3_coeff_antiInvolution, z3s3RawCellBasis_coord, z3s3RawCellBasis_coord]
    fin_cases μ <;> fin_cases s <;> fin_cases t <;> fin_cases k <;> decide
  exists_mul_basis := z3s3RawCellBasis_mul_of_mem_lower

/-- Weakened (Goodman) cellular basis `z3s3CellBasis` of `Z3S3` induced by
`z3s3StrictCellularBasis`. -/
noncomputable def z3s3CellBasis :
    Algebra.WeakCellularBasis (ZMod 3) Z3S3 (fun μ : Fin 3 ↦ Fin (z3s3CellSize μ)) :=
  Algebra.WeakCellularBasis.ofCellularBasis z3s3StrictCellularBasis

@[simp]
theorem z3s3CellBasis_basis : z3s3CellBasis.basis = z3s3StrictCellularBasis.basis :=
  Algebra.WeakCellularBasis.ofCellularBasis_basis z3s3StrictCellularBasis

private theorem z3s3CellBasis_basis_raw : z3s3CellBasis.basis = z3s3RawCellBasis :=
  z3s3CellBasis_basis

@[simp]
theorem z3s3CellBasis_antiInvolution : z3s3CellBasis.antiInvolution = z3s3AntiInvolution :=
  Algebra.WeakCellularBasis.ofCellularBasis_antiInvolution z3s3StrictCellularBasis

private theorem z3s3_cell_eq_of_vec
    (p : Σ μ : Fin 3, Fin (z3s3CellSize μ) × Fin (z3s3CellSize μ)) {x : Z3S3}
    {v : Fin 6 → ZMod 3} (hx : ∀ k, z3s3PermBasis.repr x k = v k)
    (hv : z3s3CellVec (z3s3CellIndexEquiv p) = v) :
    z3s3CellBasis.basis p = x := by
  rw [z3s3CellBasis_basis_raw]
  exact z3s3_ext_vec (z3s3RawCellBasis_coord p) hx hv

/-- `C_{1,1}^{(3)} = 1 + s₁ + s₂ + s₁s₂ + s₂s₁ + s₁s₂s₁`. -/
theorem z3s3CellBasis_3 :
    z3s3CellBasis.basis ⟨0, 0, 0⟩ =
      1 + z3s3Of s1 + z3s3Of s2 + z3s3Of (s1 * s2) + z3s3Of (s2 * s1) +
        z3s3Of (s1 * s2 * s1) :=
  z3s3_cell_eq_of_vec ⟨0, 0, 0⟩ (fun k ↦ by
    change z3s3PermBasis.repr (1 + z3s3Of (z3s3Perm 1) + z3s3Of (z3s3Perm 2) +
      z3s3Of (z3s3Perm 3) + z3s3Of (z3s3Perm 4) + z3s3Of (z3s3Perm 5)) k = _
    simp [-z3s3PermBasis_repr_apply, z3s3_coord_one, z3s3_coord_of]; rfl)
    (by ext k; fin_cases k <;> decide)

/-- `C_{1,1}^{(2,1)} = 1 + s₁`. -/
theorem z3s3CellBasis_21_00 : z3s3CellBasis.basis ⟨1, 0, 0⟩ = 1 + z3s3Of s1 :=
  z3s3_cell_eq_of_vec ⟨1, 0, 0⟩ (fun k ↦ by
    change z3s3PermBasis.repr (1 + z3s3Of (z3s3Perm 1)) k = _
    simp [-z3s3PermBasis_repr_apply, z3s3_coord_one, z3s3_coord_of]; rfl)
    (by ext k; fin_cases k <;> decide)

/-- `C_{1,2}^{(2,1)} = s₂ + s₁s₂`. -/
theorem z3s3CellBasis_21_01 : z3s3CellBasis.basis ⟨1, 0, 1⟩ = z3s3Of s2 + z3s3Of (s1 * s2) :=
  z3s3_cell_eq_of_vec ⟨1, 0, 1⟩ (fun k ↦ by
    change z3s3PermBasis.repr (z3s3Of (z3s3Perm 2) + z3s3Of (z3s3Perm 3)) k = _
    simp [-z3s3PermBasis_repr_apply, z3s3_coord_of]; rfl)
    (by ext k; fin_cases k <;> decide)

/-- `C_{2,1}^{(2,1)} = s₂ + s₂s₁`. -/
theorem z3s3CellBasis_21_10 : z3s3CellBasis.basis ⟨1, 1, 0⟩ = z3s3Of s2 + z3s3Of (s2 * s1) :=
  z3s3_cell_eq_of_vec ⟨1, 1, 0⟩ (fun k ↦ by
    change z3s3PermBasis.repr (z3s3Of (z3s3Perm 2) + z3s3Of (z3s3Perm 4)) k = _
    simp [-z3s3PermBasis_repr_apply, z3s3_coord_of]; rfl)
    (by ext k; fin_cases k <;> decide)

/-- `C_{2,2}^{(2,1)} = 1 + s₁s₂s₁`. -/
theorem z3s3CellBasis_21_11 : z3s3CellBasis.basis ⟨1, 1, 1⟩ = 1 + z3s3Of (s1 * s2 * s1) :=
  z3s3_cell_eq_of_vec ⟨1, 1, 1⟩ (fun k ↦ by
    change z3s3PermBasis.repr (1 + z3s3Of (z3s3Perm 5)) k = _
    simp [-z3s3PermBasis_repr_apply, z3s3_coord_one, z3s3_coord_of]; rfl)
    (by ext k; fin_cases k <;> decide)

/-- `C_{1,1}^{(1³)} = 1`. -/
theorem z3s3CellBasis_111 : z3s3CellBasis.basis ⟨2, 0, 0⟩ = 1 :=
  z3s3_cell_eq_of_vec ⟨2, 0, 0⟩ (fun k ↦ by
    simp [-z3s3PermBasis_repr_apply, z3s3_coord_one]; rfl)
    (by ext k; fin_cases k <;> decide)

end CellularBasisConstruction

section SymmetrizingTraceAndDualBasis

/-- The canonical symmetrizing trace `τ : Z3S3 →ₗ[ZMod 3] ZMod 3` extracting the coefficient of
the identity permutation `1 ∈ S₃`. -/
noncomputable def z3s3Trace : Z3S3 →ₗ[ZMod 3] ZMod 3 :=
  z3s3PermBasis.coord 0

@[simp]
theorem z3s3Trace_apply (x : Z3S3) : z3s3Trace x = z3s3PermBasis.repr x 0 := by
  rfl

private theorem z3s3Trace_mul_comm (x y : Z3S3) : z3s3Trace (x * y) = z3s3Trace (y * x) := by
  simp only [z3s3Trace_apply, z3s3_coord_mul, Fin.sum_univ_six, z3s3InvIdx, z3s3MulIdx]
  ring

/-- The identity-coefficient functional `z3s3Trace` is a symmetric perfect trace on `Z3S3`. -/
theorem z3s3Trace_isSymmetricPerfTrace : z3s3Trace.IsSymmetricPerfTrace := by
  rw [LinearMap.isSymmetricPerfTrace_iff_isUnit_det z3s3Trace z3s3PermBasis]
  refine ⟨?_, z3s3Trace_mul_comm⟩
  have hinv : z3s3Trace.mulGramMatrix z3s3PermBasis *
      z3s3Trace.mulGramMatrix z3s3PermBasis = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [LinearMap.mulGramMatrix_apply, z3s3Trace_apply, z3s3PermBasis_mul,
      Basis.repr_self, Finsupp.single_apply]
    fin_cases i <;> fin_cases j <;> decide
  exact isUnit_iff_exists_inv.mpr ⟨(z3s3Trace.mulGramMatrix z3s3PermBasis).det, by
    rw [← Matrix.det_mul, hinv, Matrix.det_one]⟩

/-- The multiplication bilinear form of `z3s3Trace` makes `Z3S3` a symmetric algebra on
`z3s3CellBasis.basis`. -/
theorem z3s3Trace_isSymmetricAlgebraForm :
    IsSymmetricAlgebraForm z3s3Trace.mulBilinForm z3s3CellBasis.basis := by
  rw [isSymmetricAlgebraForm_iff, symmetrizingTrace_mulBilinForm]
  exact ⟨z3s3Trace_isSymmetricPerfTrace, rfl⟩

/-- `Z3S3` is a symmetric `ZMod 3`-algebra on `z3s3CellBasis.basis`. -/
theorem z3s3CellBasis_isSymmetricAlgebra :
    IsSymmetricAlgebraOnBasis z3s3CellBasis.basis :=
  (isSymmetricAlgebraOnBasis_iff z3s3CellBasis.basis).mpr
    ⟨z3s3Trace.mulBilinForm, z3s3Trace_isSymmetricAlgebraForm⟩

private noncomputable def z3s3DualCandidate :
    (Σ μ : Fin 3, Fin (z3s3CellSize μ) × Fin (z3s3CellSize μ)) → Z3S3
  | p => ∑ k : Fin 6, z3s3DualVec (z3s3CellIndexEquiv p) k • z3s3PermBasis k

private theorem z3s3DualCandidate_coord
    (p : Σ μ : Fin 3, Fin (z3s3CellSize μ) × Fin (z3s3CellSize μ)) (k : Fin 6) :
    z3s3PermBasis.repr (z3s3DualCandidate p) k = z3s3DualVec (z3s3CellIndexEquiv p) k := by
  simp [-z3s3PermBasis_repr_apply, z3s3DualCandidate, z3s3_coord_of]

private theorem z3s3Trace_dualCandidate_mul_basis
    (i j : Σ μ : Fin 3, Fin (z3s3CellSize μ) × Fin (z3s3CellSize μ)) :
    z3s3Trace (z3s3DualCandidate ⟨j.1, j.2.2, j.2.1⟩ * z3s3CellBasis.basis i) =
      if i = j then 1 else 0 := by
  rw [z3s3Trace_apply, z3s3CellBasis_basis_raw,
    z3s3_coord_mul_eq_vecMul (z3s3DualCandidate_coord _) (z3s3RawCellBasis_coord i)]
  rcases i with ⟨μ, s, t⟩; rcases j with ⟨ν, u, v⟩
  fin_cases μ <;> fin_cases s <;> fin_cases t <;> fin_cases ν <;> fin_cases u <;> fin_cases v <;>
    decide

private theorem z3s3_dualCellElem_eq (μ : Fin 3) (u v : Fin (z3s3CellSize μ)) :
    dualCellElem z3s3CellBasis z3s3Trace_isSymmetricPerfTrace μ u v =
      z3s3DualCandidate ⟨μ, u, v⟩ := by
  rw [dualCellElem_def]
  exact (eq_symmDualBasis_of_forall_apply_mul z3s3CellBasis.basis
    z3s3Trace_isSymmetricPerfTrace z3s3Trace_dualCandidate_mul_basis ⟨μ, v, u⟩).symm

private theorem z3s3_dual_eq_of_vec (μ : Fin 3) (u v : Fin (z3s3CellSize μ)) {x : Z3S3}
    {w : Fin 6 → ZMod 3} (hx : ∀ k, z3s3PermBasis.repr x k = w k)
    (hw : z3s3DualVec (z3s3CellIndexEquiv ⟨μ, u, v⟩) = w) :
    dualCellElem z3s3CellBasis z3s3Trace_isSymmetricPerfTrace μ u v = x := by
  rw [z3s3_dualCellElem_eq]
  exact z3s3_ext_vec (z3s3DualCandidate_coord _) hx hw

/-- `D_{1,1}^{(3)} = -s₂ + s₁s₂ + s₂s₁`. -/
theorem dualCellElem_z3s3_3 :
    dualCellElem z3s3CellBasis z3s3Trace_isSymmetricPerfTrace 0 0 0 =
      -z3s3Of s2 + z3s3Of (s1 * s2) + z3s3Of (s2 * s1) :=
  z3s3_dual_eq_of_vec 0 0 0 (fun k ↦ by
    change z3s3PermBasis.repr (-z3s3Of (z3s3Perm 2) + z3s3Of (z3s3Perm 3) +
      z3s3Of (z3s3Perm 4)) k = _
    simp [-z3s3PermBasis_repr_apply, z3s3_coord_of]; rfl)
    (by ext k; fin_cases k <;> decide)

/-- `D_{1,1}^{(2,1)} = s₁ + s₂ - s₁s₂ - s₂s₁`. -/
theorem dualCellElem_z3s3_21_00 :
    dualCellElem z3s3CellBasis z3s3Trace_isSymmetricPerfTrace 1 0 0 =
      z3s3Of s1 + z3s3Of s2 - z3s3Of (s1 * s2) - z3s3Of (s2 * s1) :=
  z3s3_dual_eq_of_vec 1 0 0 (fun k ↦ by
    change z3s3PermBasis.repr (z3s3Of (z3s3Perm 1) + z3s3Of (z3s3Perm 2) -
      z3s3Of (z3s3Perm 3) - z3s3Of (z3s3Perm 4)) k = _
    simp [-z3s3PermBasis_repr_apply, z3s3_coord_of]; rfl)
    (by ext k; fin_cases k <;> decide)

/-- `D_{1,2}^{(2,1)} = s₂ - s₂s₁`. -/
theorem dualCellElem_z3s3_21_01 :
    dualCellElem z3s3CellBasis z3s3Trace_isSymmetricPerfTrace 1 0 1 =
      z3s3Of s2 - z3s3Of (s2 * s1) :=
  z3s3_dual_eq_of_vec 1 0 1 (fun k ↦ by
    change z3s3PermBasis.repr (z3s3Of (z3s3Perm 2) - z3s3Of (z3s3Perm 4)) k = _
    simp [-z3s3PermBasis_repr_apply, z3s3_coord_of]; rfl)
    (by ext k; fin_cases k <;> decide)

/-- `D_{2,1}^{(2,1)} = s₂ - s₁s₂`. -/
theorem dualCellElem_z3s3_21_10 :
    dualCellElem z3s3CellBasis z3s3Trace_isSymmetricPerfTrace 1 1 0 =
      z3s3Of s2 - z3s3Of (s1 * s2) :=
  z3s3_dual_eq_of_vec 1 1 0 (fun k ↦ by
    change z3s3PermBasis.repr (z3s3Of (z3s3Perm 2) - z3s3Of (z3s3Perm 3)) k = _
    simp [-z3s3PermBasis_repr_apply, z3s3_coord_of]; rfl)
    (by ext k; fin_cases k <;> decide)

/-- `D_{2,2}^{(2,1)} = s₂ - s₁s₂ - s₂s₁ + s₁s₂s₁`. -/
theorem dualCellElem_z3s3_21_11 :
    dualCellElem z3s3CellBasis z3s3Trace_isSymmetricPerfTrace 1 1 1 =
      z3s3Of s2 - z3s3Of (s1 * s2) - z3s3Of (s2 * s1) + z3s3Of (s1 * s2 * s1) :=
  z3s3_dual_eq_of_vec 1 1 1 (fun k ↦ by
    change z3s3PermBasis.repr (z3s3Of (z3s3Perm 2) - z3s3Of (z3s3Perm 3) -
      z3s3Of (z3s3Perm 4) + z3s3Of (z3s3Perm 5)) k = _
    simp [-z3s3PermBasis_repr_apply, z3s3_coord_of]; rfl)
    (by ext k; fin_cases k <;> decide)

/-- `D_{1,1}^{(1³)} = 1 - s₁ - s₂ + s₁s₂ + s₂s₁ - s₁s₂s₁`. -/
theorem dualCellElem_z3s3_111 :
    dualCellElem z3s3CellBasis z3s3Trace_isSymmetricPerfTrace 2 0 0 =
      1 - z3s3Of s1 - z3s3Of s2 + z3s3Of (s1 * s2) + z3s3Of (s2 * s1) -
        z3s3Of (s1 * s2 * s1) :=
  z3s3_dual_eq_of_vec 2 0 0 (fun k ↦ by
    change z3s3PermBasis.repr (1 - z3s3Of (z3s3Perm 1) - z3s3Of (z3s3Perm 2) +
      z3s3Of (z3s3Perm 3) + z3s3Of (z3s3Perm 4) - z3s3Of (z3s3Perm 5)) k = _
    simp [-z3s3PermBasis_repr_apply, z3s3_coord_one, z3s3_coord_of]; rfl)
    (by ext k; fin_cases k <;> decide)

end SymmetrizingTraceAndDualBasis

section CellClassification

/-- Cell `(3)` Gram matrix `G(0) = (0)`. -/
theorem z3s3_gramMatrix_0 : z3s3CellBasis.gramMatrix 0 = 0 := by
  ext t u
  obtain rfl : t = 0 := Subsingleton.elim _ _; obtain rfl : u = 0 := Subsingleton.elim _ _
  rw [Algebra.WeakCellularBasis.gramMatrix_apply, Algebra.WeakCellularBasis.cellRep_apply,
    z3s3CellBasis_basis]
  change z3s3RawCellBasis.repr (z3s3RawCellBasis ⟨0, 0, 0⟩ * z3s3RawCellBasis ⟨0, 0, 0⟩)
    ⟨0, 0, 0⟩ = 0
  rw [z3s3RawCellBasis_repr_apply]
  simp only [z3s3_coord_mul_eq_vecMul (z3s3RawCellBasis_coord _) (z3s3RawCellBasis_coord _)]
  decide

/-- Cell `(2, 1)` Gram matrix `G(1) = !![-1, -1; -1, -1]`. -/
theorem z3s3_gramMatrix_1 :
    z3s3CellBasis.gramMatrix 1 = !![(-1 : ZMod 3), -1; -1, -1] := by
  ext t u
  rw [Algebra.WeakCellularBasis.gramMatrix_apply, Algebra.WeakCellularBasis.cellRep_apply,
    z3s3CellBasis_basis]
  change z3s3RawCellBasis.repr (z3s3RawCellBasis ⟨1, t, t⟩ * z3s3RawCellBasis ⟨1, u, u⟩)
    ⟨1, t, u⟩ = _
  rw [z3s3RawCellBasis_repr_apply]
  simp only [z3s3_coord_mul_eq_vecMul (z3s3RawCellBasis_coord _) (z3s3RawCellBasis_coord _)]
  fin_cases t <;> fin_cases u <;> decide

/-- Cell `(1³)` Gram matrix `G(2) = (1)`. -/
theorem z3s3_gramMatrix_2 : z3s3CellBasis.gramMatrix 2 = 1 := by
  ext t u
  obtain rfl : t = 0 := Subsingleton.elim _ _; obtain rfl : u = 0 := Subsingleton.elim _ _
  rw [Algebra.WeakCellularBasis.gramMatrix_apply, Algebra.WeakCellularBasis.cellRep_apply,
    z3s3CellBasis_basis]
  change z3s3RawCellBasis.repr (z3s3RawCellBasis ⟨2, 0, 0⟩ * z3s3RawCellBasis ⟨2, 0, 0⟩)
    ⟨2, 0, 0⟩ = 1
  rw [z3s3RawCellBasis_repr_apply]
  simp only [z3s3_coord_mul_eq_vecMul (z3s3RawCellBasis_coord _) (z3s3RawCellBasis_coord _)]
  decide

theorem z3s3_cellForm_0_eq_zero : z3s3CellBasis.cellForm 0 = 0 :=
  (z3s3CellBasis.cellForm_eq_zero_iff_gramMatrix_eq_zero 0).mpr z3s3_gramMatrix_0

theorem z3s3_cellForm_1_ne_zero : z3s3CellBasis.cellForm 1 ≠ 0 := by
  intro h0
  have hG := congrFun (congrFun
    ((z3s3CellBasis.cellForm_eq_zero_iff_gramMatrix_eq_zero 1).mp h0) 0) 0
  rw [z3s3_gramMatrix_1] at hG; exact absurd hG (by decide)

theorem z3s3_cellForm_2_ne_zero : z3s3CellBasis.cellForm 2 ≠ 0 := by
  intro h0
  have hG := congrFun (congrFun
    ((z3s3CellBasis.cellForm_eq_zero_iff_gramMatrix_eq_zero 2).mp h0) 0) 0
  rw [z3s3_gramMatrix_2] at hG; exact absurd hG (by decide)

theorem z3s3_cellRadical_1_ne_bot : z3s3CellBasis.cellRadical 1 ≠ ⊥ := by
  intro hbot
  have hdet := (z3s3CellBasis.cellRadical_eq_bot_iff_isUnit_det_gramMatrix 1).mp hbot
  have h0 : (!![(-1 : ZMod 3), -1; -1, -1]).det = 0 := by decide
  rw [z3s3_gramMatrix_1, h0] at hdet
  exact not_isUnit_zero hdet

theorem z3s3_cellRadical_2_eq_bot : z3s3CellBasis.cellRadical 2 = ⊥ := by
  rw [z3s3CellBasis.cellRadical_eq_bot_iff_isUnit_det_gramMatrix, z3s3_gramMatrix_2, Matrix.det_one]
  exact isUnit_one

theorem z3s3_finrank_simpleQuotient_1 :
    Module.finrank (ZMod 3) (z3s3CellBasis.SimpleQuotient 1) = 1 := by
  have hsum := z3s3CellBasis.finrank_cellRadical_add_finrank_simpleQuotient 1
  rw [Fintype.card_fin] at hsum
  have hpos_q : 0 < Module.finrank (ZMod 3) (z3s3CellBasis.SimpleQuotient 1) := by
    by_contra h0
    have hz : Module.finrank (ZMod 3) (z3s3CellBasis.SimpleQuotient 1) = 0 := by omega
    have hsub : Subsingleton (z3s3CellBasis.SimpleQuotient 1) :=
      Module.finrank_zero_iff.mp hz
    have hradA : z3s3CellBasis.cellRadical 1 = ⊤ :=
      (Submodule.Quotient.subsingleton_iff (p := z3s3CellBasis.cellRadical 1)).mp hsub
    exact z3s3_cellForm_1_ne_zero ((z3s3CellBasis.cellRadical_eq_top_iff 1).mp hradA)
  have hpos_r : 0 < Module.finrank (ZMod 3) ((z3s3CellBasis.cellRadical 1).restrictScalars
      (ZMod 3)) := by
    by_contra h0
    have hz : Module.finrank (ZMod 3) ((z3s3CellBasis.cellRadical 1).restrictScalars (ZMod 3)) =
        0 := by omega
    have hbot : (z3s3CellBasis.cellRadical 1).restrictScalars (ZMod 3) = ⊥ :=
      (Submodule.finrank_eq_zero (R := ZMod 3)).mp hz
    exact z3s3_cellRadical_1_ne_bot ((Submodule.restrictScalars_eq_bot_iff (ZMod 3) Z3S3 _).mp hbot)
  change _ + _ = 2 at hsum; omega

theorem z3s3_finrank_simpleQuotient_2 :
    Module.finrank (ZMod 3) (z3s3CellBasis.SimpleQuotient 2) = 1 := by
  have hsum := z3s3CellBasis.finrank_cellRadical_add_finrank_simpleQuotient 2
  have hbot : (z3s3CellBasis.cellRadical 2).restrictScalars (ZMod 3) = ⊥ := by
    rw [z3s3_cellRadical_2_eq_bot]; rfl
  rw [hbot, finrank_bot, zero_add, Fintype.card_fin] at hsum; exact hsum

/-- Classification of cell index sets: `Λ₃ = {(3)}`, `Λ₂ = {(2, 1)}`, `Λ₁ = {(1³)}`. -/
theorem z3s3_lambdaThree_eq : lambdaThree z3s3CellBasis = {0} := by
  ext μ; rw [mem_lambdaThree, Finset.mem_singleton]
  fin_cases μ <;> simp [z3s3_cellForm_0_eq_zero, z3s3_cellForm_1_ne_zero, z3s3_cellForm_2_ne_zero]

theorem z3s3_lambdaTwo_eq : lambdaTwo z3s3CellBasis = {1} := by
  ext μ; rw [mem_lambdaTwo, Finset.mem_singleton]
  fin_cases μ <;> simp [z3s3_cellForm_0_eq_zero, z3s3_cellForm_1_ne_zero,
    z3s3_cellForm_2_ne_zero, z3s3_cellRadical_1_ne_bot, z3s3_cellRadical_2_eq_bot]

theorem z3s3_lambdaOne_eq : lambdaOne z3s3CellBasis = {2} := by
  ext μ; rw [mem_lambdaOne, Finset.mem_singleton]
  have h0_ne : z3s3CellBasis.cellRadical 0 ≠ ⊥ := by
    rw [(z3s3CellBasis.cellRadical_eq_top_iff 0).mpr z3s3_cellForm_0_eq_zero]
    intro h
    have h00 : z3s3CellBasis.cellBasis 0 0 ∈ (⊥ : Submodule Z3S3 (z3s3CellBasis.CellModule 0)) := by
      rw [← h]; exact Submodule.mem_top
    have hz : z3s3CellBasis.cellBasis 0 0 = 0 := h00
    exact (z3s3CellBasis.cellBasis 0).ne_zero 0 hz
  fin_cases μ <;> simp [h0_ne, z3s3_cellRadical_1_ne_bot, z3s3_cellRadical_2_eq_bot]

private theorem z3s3_dualGramMatrix_entry (μ : Fin 3) (t u : Fin (z3s3CellSize μ)) :
    dualGramMatrix z3s3CellBasis z3s3Trace_isSymmetricPerfTrace μ t u =
      z3s3PermBasis.repr
        (z3s3DualCandidate ⟨μ, t, t⟩ * z3s3DualCandidate ⟨μ, u, u⟩ * z3s3RawCellBasis ⟨μ, u, t⟩)
        0 := by
  rw [dualGramMatrix_apply, dualCellBasis_repr_apply, z3s3_dualCellElem_eq, z3s3_dualCellElem_eq,
    z3s3CellBasis_basis_raw, z3s3Trace_apply]

/-- Dual Gram matrix at `(3)`: `G'(0) = 1`. -/
theorem z3s3_dualGramMatrix_0 :
    dualGramMatrix z3s3CellBasis z3s3Trace_isSymmetricPerfTrace 0 = 1 := by
  ext t u
  obtain rfl : t = 0 := Subsingleton.elim _ _; obtain rfl : u = 0 := Subsingleton.elim _ _
  rw [z3s3_dualGramMatrix_entry]
  rw [z3s3_coord_mul_eq_vecMul
    (z3s3_coord_mul_eq_vecMul (z3s3DualCandidate_coord _) (z3s3DualCandidate_coord _))
    (z3s3RawCellBasis_coord _)]
  decide

/-- Dual Gram matrix at `(2, 1)`: `G'(1) = !![2, 1; 1, 2]`. -/
theorem z3s3_dualGramMatrix_1 :
    dualGramMatrix z3s3CellBasis z3s3Trace_isSymmetricPerfTrace 1 = !![(2 : ZMod 3), 1; 1, 2] := by
  ext t u
  rw [z3s3_dualGramMatrix_entry]
  rw [z3s3_coord_mul_eq_vecMul
    (z3s3_coord_mul_eq_vecMul (z3s3DualCandidate_coord _) (z3s3DualCandidate_coord _))
    (z3s3RawCellBasis_coord _)]
  fin_cases t <;> fin_cases u <;> decide

/-- Dual Gram matrix at `(1³)`: `G'(2) = 0`. -/
theorem z3s3_dualGramMatrix_2 :
    dualGramMatrix z3s3CellBasis z3s3Trace_isSymmetricPerfTrace 2 = 0 := by
  ext t u
  obtain rfl : t = 0 := Subsingleton.elim _ _; obtain rfl : u = 0 := Subsingleton.elim _ _
  rw [z3s3_dualGramMatrix_entry]
  rw [z3s3_coord_mul_eq_vecMul
    (z3s3_coord_mul_eq_vecMul (z3s3DualCandidate_coord _) (z3s3DualCandidate_coord _))
    (z3s3RawCellBasis_coord _)]
  decide

/-- All three cell scalars `k_{μ, τ}` vanish (`k_{(3)} = k_{(2,1)} = k_{(1³)} = 0`). -/
theorem z3s3_cellScalar_eq_zero (μ : Fin 3) :
    cellScalar z3s3CellBasis z3s3Trace_isSymmetricPerfTrace μ = 0 := by
  have hsplit : μ = 0 ∨ μ = 1 ∨ μ = 2 := by fin_cases μ <;> simp
  rcases hsplit with rfl | rfl | rfl
  · rw [cellScalar_eq_sum z3s3CellBasis z3s3Trace_isSymmetricPerfTrace 0,
      Fintype.sum_unique, z3s3_gramMatrix_0]
    simp
  · rw [cellScalar_eq_sum z3s3CellBasis z3s3Trace_isSymmetricPerfTrace 0,
      Fin.sum_univ_two, z3s3_gramMatrix_1, z3s3_dualGramMatrix_1]
    decide
  · rw [cellScalar_eq_sum z3s3CellBasis z3s3Trace_isSymmetricPerfTrace 0,
      Fintype.sum_unique, z3s3_dualGramMatrix_2]
    simp

theorem z3s3_lambdaFour_eq :
    lambdaFour z3s3CellBasis z3s3Trace_isSymmetricPerfTrace = {2} := by
  ext μ; rw [mem_lambdaFour, Finset.mem_singleton]
  have hmem : μ ∈ lambdaOne z3s3CellBasis ↔ μ = 2 := by
    rw [z3s3_lambdaOne_eq, Finset.mem_singleton]
  rw [mem_lambdaOne] at hmem
  exact ⟨fun h ↦ hmem.mp h.1, fun h ↦ ⟨hmem.mpr h, z3s3_cellScalar_eq_zero μ⟩⟩

/-- Radical dimension `dim_{𝔽₃} rad(𝔽₃[S₃]) = 4`. -/
theorem z3s3_finrank_jacobson :
    Module.finrank (ZMod 3) (Ring.jacobson Z3S3) = 4 := by
  have _ : DecidablePred fun μ : Fin 3 ↦ z3s3CellBasis.cellForm μ ≠ 0 := Classical.decPred _
  rw [z3s3CellBasis.finrank_jacobson_eq_finrank_sub_sum_sq, z3s3_finrank,
    Finset.sum_filter, Fin.sum_univ_three]
  simp [z3s3_cellForm_0_eq_zero, z3s3_cellForm_1_ne_zero, z3s3_cellForm_2_ne_zero,
    z3s3_finrank_simpleQuotient_1, z3s3_finrank_simpleQuotient_2]

end CellClassification

section DisplayedProductsAndJacobson

private theorem z3s3_cell_mul_dual_eq {μ : Fin 3} {s t u v : Fin (z3s3CellSize μ)} {x : Z3S3}
    {w : Fin 6 → ZMod 3} (hx : ∀ k, z3s3PermBasis.repr x k = w k)
    (hdec : z3s3VecMul (z3s3CellVec (z3s3CellIndexEquiv ⟨μ, s, t⟩))
      (z3s3DualVec (z3s3CellIndexEquiv ⟨μ, u, v⟩)) = w) :
    z3s3CellBasis.basis ⟨μ, s, t⟩ *
        dualCellElem z3s3CellBasis z3s3Trace_isSymmetricPerfTrace μ u v = x := by
  rw [z3s3_dualCellElem_eq, z3s3CellBasis_basis_raw]
  exact z3s3_ext_vec
    (z3s3_coord_mul_eq_vecMul (z3s3RawCellBasis_coord _) (z3s3DualCandidate_coord _)) hx hdec

/-- Explicit cell-dual product in `𝔽₃[S₃]`:
`C_{1,1}^{(3)} * D_{1,1}^{(3)} = 1 + s₁ + s₂ + s₁s₂ + s₂s₁ + s₁s₂s₁`. -/
theorem z3s3_prod1_eq :
    z3s3CellBasis.basis ⟨0, 0, 0⟩ *
        dualCellElem z3s3CellBasis z3s3Trace_isSymmetricPerfTrace 0 0 0 =
      1 + z3s3Of s1 + z3s3Of s2 + z3s3Of (s1 * s2) + z3s3Of (s2 * s1) +
        z3s3Of (s1 * s2 * s1) :=
  z3s3_cell_mul_dual_eq (fun k ↦ by
    change z3s3PermBasis.repr (1 + z3s3Of (z3s3Perm 1) + z3s3Of (z3s3Perm 2) +
      z3s3Of (z3s3Perm 3) + z3s3Of (z3s3Perm 4) + z3s3Of (z3s3Perm 5)) k = _
    simp [-z3s3PermBasis_repr_apply, z3s3_coord_one, z3s3_coord_of]; rfl)
    (by ext k; fin_cases k <;> decide)

/-- Explicit cell-dual product in `𝔽₃[S₃]`:
`C_{1,2}^{(2,1)} * D_{2,1}^{(2,1)} = 1 + s₁ - s₂s₁ - s₁s₂s₁`. -/
theorem z3s3_prod2_eq :
    z3s3CellBasis.basis ⟨1, 0, 1⟩ *
        dualCellElem z3s3CellBasis z3s3Trace_isSymmetricPerfTrace 1 1 0 =
      1 + z3s3Of s1 - z3s3Of (s2 * s1) - z3s3Of (s1 * s2 * s1) :=
  z3s3_cell_mul_dual_eq (fun k ↦ by
    change z3s3PermBasis.repr (1 + z3s3Of (z3s3Perm 1) - z3s3Of (z3s3Perm 4) -
      z3s3Of (z3s3Perm 5)) k = _
    simp [-z3s3PermBasis_repr_apply, z3s3_coord_one, z3s3_coord_of]; rfl)
    (by ext k; fin_cases k <;> decide)

/-- The product `C_{1,2}^{(2,1)} * D_{2,1}^{(2,1)}` in `𝔽₃[S₃]` is not equal to
`1 + s₁ - s₂ - s₁s₂s₁`. -/
theorem z3s3_prod2_literal_ne :
    z3s3CellBasis.basis ⟨1, 0, 1⟩ *
        dualCellElem z3s3CellBasis z3s3Trace_isSymmetricPerfTrace 1 1 0 ≠
      1 + z3s3Of s1 - z3s3Of s2 - z3s3Of (s1 * s2 * s1) := by
  rw [z3s3_prod2_eq]; intro h
  have h2 := congrArg (fun x ↦ z3s3PermBasis.repr x 2) h
  change z3s3PermBasis.repr (1 + z3s3Of (z3s3Perm 1) - z3s3Of (z3s3Perm 4) -
      z3s3Of (z3s3Perm 5)) 2 = z3s3PermBasis.repr (1 + z3s3Of (z3s3Perm 1) - z3s3Of (z3s3Perm 2) -
      z3s3Of (z3s3Perm 5)) 2 at h2
  simp only [map_sub, map_add, Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
    z3s3_coord_one, z3s3_coord_of] at h2
  exact absurd h2 (by decide)

/-- Explicit cell-dual product in `𝔽₃[S₃]`:
`C_{1,2}^{(2,1)} * D_{2,2}^{(2,1)} = s₂ + s₁s₂ - s₂s₁ - s₁s₂s₁`. -/
theorem z3s3_prod3_eq :
    z3s3CellBasis.basis ⟨1, 0, 1⟩ *
        dualCellElem z3s3CellBasis z3s3Trace_isSymmetricPerfTrace 1 1 1 =
      z3s3Of s2 + z3s3Of (s1 * s2) - z3s3Of (s2 * s1) - z3s3Of (s1 * s2 * s1) :=
  z3s3_cell_mul_dual_eq (fun k ↦ by
    change z3s3PermBasis.repr (z3s3Of (z3s3Perm 2) + z3s3Of (z3s3Perm 3) -
      z3s3Of (z3s3Perm 4) - z3s3Of (z3s3Perm 5)) k = _
    simp [-z3s3PermBasis_repr_apply, z3s3_coord_of]; rfl)
    (by ext k; fin_cases k <;> decide)

/-- Explicit cell-dual product in `𝔽₃[S₃]`:
`C_{2,1}^{(2,1)} * D_{1,2}^{(2,1)} = 1 - s₁ - s₁s₂ + s₁s₂s₁`. -/
theorem z3s3_prod4_eq :
    z3s3CellBasis.basis ⟨1, 1, 0⟩ *
        dualCellElem z3s3CellBasis z3s3Trace_isSymmetricPerfTrace 1 0 1 =
      1 - z3s3Of s1 - z3s3Of (s1 * s2) + z3s3Of (s1 * s2 * s1) :=
  z3s3_cell_mul_dual_eq (fun k ↦ by
    change z3s3PermBasis.repr (1 - z3s3Of (z3s3Perm 1) - z3s3Of (z3s3Perm 3) +
      z3s3Of (z3s3Perm 5)) k = _
    simp [-z3s3PermBasis_repr_apply, z3s3_coord_one, z3s3_coord_of]; rfl)
    (by ext k; fin_cases k <;> decide)

/-- Explicit cell-dual product in `𝔽₃[S₃]`:
`C_{2,1}^{(2,1)} * D_{1,1}^{(2,1)} = s₂ + s₂s₁ - s₁ - s₁s₂`. -/
theorem z3s3_prod5_eq :
    z3s3CellBasis.basis ⟨1, 1, 0⟩ *
        dualCellElem z3s3CellBasis z3s3Trace_isSymmetricPerfTrace 1 0 0 =
      z3s3Of s2 + z3s3Of (s2 * s1) - z3s3Of s1 - z3s3Of (s1 * s2) :=
  z3s3_cell_mul_dual_eq (fun k ↦ by
    change z3s3PermBasis.repr (z3s3Of (z3s3Perm 2) + z3s3Of (z3s3Perm 4) -
      z3s3Of (z3s3Perm 1) - z3s3Of (z3s3Perm 3)) k = _
    simp [-z3s3PermBasis_repr_apply, z3s3_coord_of]; rfl)
    (by ext k; fin_cases k <;> decide)

/-- Dual-left companion product from `I_D^{(2,1)}`:
`D_{1,2}^{(2,1)} * C_{2,1}^{(2,1)} = 1 + s₁ - s₁s₂ - s₁s₂s₁`. -/
theorem z3s3_dualProd2_eq :
    dualCellElem z3s3CellBasis z3s3Trace_isSymmetricPerfTrace 1 0 1 *
        z3s3CellBasis.basis ⟨1, 1, 0⟩ =
      1 + z3s3Of s1 - z3s3Of (s1 * s2) - z3s3Of (s1 * s2 * s1) := by
  rw [z3s3_dualCellElem_eq, z3s3CellBasis_basis_raw]
  exact z3s3_ext_vec
    (z3s3_coord_mul_eq_vecMul (z3s3DualCandidate_coord _) (z3s3RawCellBasis_coord _))
    (fun k ↦ by
      change z3s3PermBasis.repr (1 + z3s3Of (z3s3Perm 1) - z3s3Of (z3s3Perm 3) -
        z3s3Of (z3s3Perm 5)) k = _
      simp [-z3s3PermBasis_repr_apply, z3s3_coord_one, z3s3_coord_of]; rfl)
    (by ext k; fin_cases k <;> decide)

private theorem z3s3_cube_eq_zero_of_hom {w : Z3S3}
    (ha : z3s3AugHom w = 0) (hs : z3s3SgnHom w = 0) : w ^ 3 = 0 := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  have hw034 : z3s3PermBasis.repr w 0 + z3s3PermBasis.repr w 3 + z3s3PermBasis.repr w 4 = 0 := by
    rw [z3s3AugHom_apply, Fin.sum_univ_six] at ha
    rw [z3s3SgnHom_apply, Fin.sum_univ_six] at hs
    change (1 : ZMod 3) * z3s3PermBasis.repr w 0 + 2 * z3s3PermBasis.repr w 1 +
      2 * z3s3PermBasis.repr w 2 + 1 * z3s3PermBasis.repr w 3 +
      1 * z3s3PermBasis.repr w 4 + 2 * z3s3PermBasis.repr w 5 = 0 at hs
    have h2 : (2 : ZMod 3) * (z3s3PermBasis.repr w 0 + z3s3PermBasis.repr w 3 +
        z3s3PermBasis.repr w 4) = 0 := by
      linear_combination ha + hs - (z3s3PermBasis.repr w 1 + z3s3PermBasis.repr w 2 +
        z3s3PermBasis.repr w 5) * h3
    exact (mul_eq_zero.mp h2).resolve_left (by decide)
  have hw125 : z3s3PermBasis.repr w 1 + z3s3PermBasis.repr w 2 + z3s3PermBasis.repr w 5 = 0 := by
    rw [z3s3AugHom_apply, Fin.sum_univ_six] at ha
    linear_combination ha - hw034
  have hw4 : z3s3PermBasis.repr w 4 = -z3s3PermBasis.repr w 0 - z3s3PermBasis.repr w 3 :=
    eq_sub_iff_add_eq.mpr <| by linear_combination hw034
  have hw5 : z3s3PermBasis.repr w 5 = -z3s3PermBasis.repr w 1 - z3s3PermBasis.repr w 2 :=
    eq_sub_iff_add_eq.mpr <| by linear_combination hw125
  have hww03 : z3s3PermBasis.repr (w * w) 0 = z3s3PermBasis.repr (w * w) 3 := by
    rw [← sub_eq_zero, z3s3_coord_mul, z3s3_coord_mul, Fin.sum_univ_six, Fin.sum_univ_six]
    simp only [z3s3InvIdx, z3s3MulIdx, hw4, hw5]
    linear_combination (z3s3PermBasis.repr w 1 ^ 2 + z3s3PermBasis.repr w 1 *
      z3s3PermBasis.repr w 2 + z3s3PermBasis.repr w 2 ^ 2 - 2 * z3s3PermBasis.repr w 0 *
      z3s3PermBasis.repr w 3 - z3s3PermBasis.repr w 3 ^ 2) * h3
  have hww04 : z3s3PermBasis.repr (w * w) 0 = z3s3PermBasis.repr (w * w) 4 := by
    rw [← sub_eq_zero, z3s3_coord_mul, z3s3_coord_mul, Fin.sum_univ_six, Fin.sum_univ_six]
    simp only [z3s3InvIdx, z3s3MulIdx, hw4, hw5]
    linear_combination (z3s3PermBasis.repr w 0 ^ 2 + z3s3PermBasis.repr w 1 ^ 2 +
      z3s3PermBasis.repr w 1 * z3s3PermBasis.repr w 2 + z3s3PermBasis.repr w 2 ^ 2 -
      z3s3PermBasis.repr w 3 ^ 2) * h3
  have hww12 : z3s3PermBasis.repr (w * w) 1 = z3s3PermBasis.repr (w * w) 2 := by
    rw [← sub_eq_zero, z3s3_coord_mul, z3s3_coord_mul, Fin.sum_univ_six, Fin.sum_univ_six]
    simp only [z3s3InvIdx, z3s3MulIdx, hw4, hw5]
    linear_combination (z3s3PermBasis.repr w 0 * z3s3PermBasis.repr w 1 -
      z3s3PermBasis.repr w 0 * z3s3PermBasis.repr w 2) * h3
  have hww15 : z3s3PermBasis.repr (w * w) 1 = z3s3PermBasis.repr (w * w) 5 := by
    rw [← sub_eq_zero, z3s3_coord_mul, z3s3_coord_mul, Fin.sum_univ_six, Fin.sum_univ_six]
    simp only [z3s3InvIdx, z3s3MulIdx, hw4, hw5]
    linear_combination (2 * z3s3PermBasis.repr w 0 * z3s3PermBasis.repr w 1 +
      z3s3PermBasis.repr w 0 * z3s3PermBasis.repr w 2) * h3
  rw [pow_three]
  apply z3s3PermBasis.ext_elem; intro k
  rw [z3s3_coord_mul, Fin.sum_univ_six, LinearEquiv.map_zero, Finsupp.coe_zero, Pi.zero_apply]
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [z3s3InvIdx, z3s3MulIdx, hw4, hw5];
      rw [← hww03, ← hww04, ← hww12, ← hww15]; ring)

private theorem z3s3_mem_rad_iff_hom (x : Z3S3) :
    x ∈ Ring.jacobson Z3S3 ↔ z3s3AugHom x = 0 ∧ z3s3SgnHom x = 0 := by
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  constructor
  · intro hx
    have hkill (φ : Z3S3 →ₐ[ZMod 3] ZMod 3) : φ x = 0 := by
      by_contra hnz
      obtain ⟨z, hz⟩ := hx (algebraMap (ZMod 3) Z3S3 (-(φ x)⁻¹))
      rw [Ideal.mem_bot] at hz
      have hφ := congrArg φ hz
      rw [map_sub, map_add, map_mul, map_mul, AlgHom.commutes, map_one, map_zero] at hφ
      change φ z * -(φ x)⁻¹ * φ x + φ z - 1 = 0 at hφ
      rw [mul_neg, neg_mul, mul_assoc, inv_mul_cancel₀ hnz, mul_one] at hφ
      have h1 : (-1 : ZMod 3) = 0 := by linear_combination hφ
      exact absurd h1 (by decide)
    exact ⟨hkill z3s3AugHom, hkill z3s3SgnHom⟩
  · rintro ⟨haug, hsgn⟩ y
    refine ⟨1 - y * x + (y * x) ^ 2, ?_⟩
    rw [Ideal.mem_bot]
    have hcube := z3s3_cube_eq_zero_of_hom (w := y * x) (by rw [map_mul, haug, mul_zero])
      (by rw [map_mul, hsgn, mul_zero])
    calc (1 - y * x + (y * x) ^ 2) * y * x + (1 - y * x + (y * x) ^ 2) - 1
        = (1 - y * x + (y * x) ^ 2) * (y * x) + (1 - y * x + (y * x) ^ 2) - 1 := by
          simp only [mul_assoc]
      _ = (y * x) ^ 3 := by noncomm_ring
      _ = 0 := hcube

/-- The group-algebra element `1 + s₁ - s₂ - s₁s₂s₁` does not belong to `Ring.jacobson Z3S3`. -/
theorem z3s3_prod2_literal_notMem_jacobson :
    (1 + z3s3Of s1 - z3s3Of s2 - z3s3Of (s1 * s2 * s1)) ∉ Ring.jacobson Z3S3 := by
  rw [z3s3_mem_rad_iff_hom]; rintro ⟨_, hsgn⟩
  rw [z3s3SgnHom_apply, Fin.sum_univ_six,
    show s1 * s2 * s1 = z3s3Perm 5 from rfl,
    show s1 = z3s3Perm 1 from rfl, show s2 = z3s3Perm 2 from rfl] at hsgn
  have hcoord : ∀ k, z3s3PermBasis.repr
      (1 + z3s3Of (z3s3Perm 1) - z3s3Of (z3s3Perm 2) - z3s3Of (z3s3Perm 5)) k =
      (if k = 0 then 1 else 0) + (if k = 1 then 1 else 0) - (if k = 2 then 1 else 0) -
        (if k = 5 then 1 else 0) := fun k ↦ by
    simp only [map_sub, map_add, Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
      z3s3_coord_one, z3s3_coord_of]
  simp only [hcoord] at hsgn
  exact absurd hsgn (by decide)

/-- The `ZMod 3`-linear span of the five explicit `C * D` cell-dual products in `𝔽₃[S₃]`. -/
noncomputable def z3s3DisplayedProductsSpan : Submodule (ZMod 3) Z3S3 :=
  span (ZMod 3)
    ({ z3s3CellBasis.basis ⟨0, 0, 0⟩ *
          dualCellElem z3s3CellBasis z3s3Trace_isSymmetricPerfTrace 0 0 0,
       z3s3CellBasis.basis ⟨1, 0, 1⟩ *
          dualCellElem z3s3CellBasis z3s3Trace_isSymmetricPerfTrace 1 1 0,
       z3s3CellBasis.basis ⟨1, 0, 1⟩ *
          dualCellElem z3s3CellBasis z3s3Trace_isSymmetricPerfTrace 1 1 1,
       z3s3CellBasis.basis ⟨1, 1, 0⟩ *
          dualCellElem z3s3CellBasis z3s3Trace_isSymmetricPerfTrace 1 0 1,
       z3s3CellBasis.basis ⟨1, 1, 0⟩ *
          dualCellElem z3s3CellBasis z3s3Trace_isSymmetricPerfTrace 1 0 0 } : Set Z3S3)

theorem z3s3_prod1_eq_prod2_add_prod3 :
    z3s3CellBasis.basis ⟨0, 0, 0⟩ *
        dualCellElem z3s3CellBasis z3s3Trace_isSymmetricPerfTrace 0 0 0 =
      z3s3CellBasis.basis ⟨1, 0, 1⟩ *
          dualCellElem z3s3CellBasis z3s3Trace_isSymmetricPerfTrace 1 1 0 +
        z3s3CellBasis.basis ⟨1, 0, 1⟩ *
          dualCellElem z3s3CellBasis z3s3Trace_isSymmetricPerfTrace 1 1 1 := by
  rw [z3s3_prod1_eq, z3s3_prod2_eq, z3s3_prod3_eq]
  apply z3s3PermBasis.ext_elem; intro k
  rw [show s1 * s2 * s1 = z3s3Perm 5 from rfl, show s1 * s2 = z3s3Perm 3 from rfl,
    show s2 * s1 = z3s3Perm 4 from rfl, show s1 = z3s3Perm 1 from rfl,
    show s2 = z3s3Perm 2 from rfl]
  simp only [map_add, map_sub, Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply,
    z3s3_coord_one, z3s3_coord_of]
  revert k; decide

theorem z3s3_prod1_eq_prod4_add_prod5 :
    z3s3CellBasis.basis ⟨0, 0, 0⟩ *
        dualCellElem z3s3CellBasis z3s3Trace_isSymmetricPerfTrace 0 0 0 =
      z3s3CellBasis.basis ⟨1, 1, 0⟩ *
          dualCellElem z3s3CellBasis z3s3Trace_isSymmetricPerfTrace 1 0 1 +
        z3s3CellBasis.basis ⟨1, 1, 0⟩ *
          dualCellElem z3s3CellBasis z3s3Trace_isSymmetricPerfTrace 1 0 0 := by
  rw [z3s3_prod1_eq, z3s3_prod4_eq, z3s3_prod5_eq]
  apply z3s3PermBasis.ext_elem; intro k
  rw [show s1 * s2 * s1 = z3s3Perm 5 from rfl, show s1 * s2 = z3s3Perm 3 from rfl,
    show s2 * s1 = z3s3Perm 4 from rfl, show s1 = z3s3Perm 1 from rfl,
    show s2 = z3s3Perm 2 from rfl]
  simp only [map_add, map_sub, Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply,
    z3s3_coord_one, z3s3_coord_of]
  revert k; decide

private noncomputable def z3s3RadVec (i : Fin 4) : Z3S3 :=
  match i with
  | 0 => z3s3CellBasis.basis ⟨1, 0, 1⟩ *
      dualCellElem z3s3CellBasis z3s3Trace_isSymmetricPerfTrace 1 1 0
  | 1 => z3s3CellBasis.basis ⟨1, 0, 1⟩ *
      dualCellElem z3s3CellBasis z3s3Trace_isSymmetricPerfTrace 1 1 1
  | 2 => z3s3CellBasis.basis ⟨1, 1, 0⟩ *
      dualCellElem z3s3CellBasis z3s3Trace_isSymmetricPerfTrace 1 0 1
  | 3 => dualCellElem z3s3CellBasis z3s3Trace_isSymmetricPerfTrace 1 0 1 *
      z3s3CellBasis.basis ⟨1, 1, 0⟩

private theorem z3s3RadVec_coord (i : Fin 4) (k : Fin 6) :
    z3s3PermBasis.repr (z3s3RadVec i) k =
      match i with
      | 0 => (![1, 1, 0, 0, 2, 2] : Fin 6 → ZMod 3) k
      | 1 => (![0, 0, 1, 1, 2, 2] : Fin 6 → ZMod 3) k
      | 2 => (![1, 2, 0, 2, 0, 1] : Fin 6 → ZMod 3) k
      | 3 => (![1, 1, 0, 2, 0, 2] : Fin 6 → ZMod 3) k := by
  fin_cases i
  · dsimp [z3s3RadVec]; rw [z3s3_prod2_eq]
    change z3s3PermBasis.repr (1 + z3s3Of (z3s3Perm 1) - z3s3Of (z3s3Perm 4) -
      z3s3Of (z3s3Perm 5)) k = _
    simp only [map_sub, map_add, Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
      z3s3_coord_one, z3s3_coord_of]
    fin_cases k <;> decide
  · dsimp [z3s3RadVec]; rw [z3s3_prod3_eq]
    change z3s3PermBasis.repr (z3s3Of (z3s3Perm 2) + z3s3Of (z3s3Perm 3) -
      z3s3Of (z3s3Perm 4) - z3s3Of (z3s3Perm 5)) k = _
    simp only [map_sub, map_add, Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
      z3s3_coord_of]
    fin_cases k <;> decide
  · dsimp [z3s3RadVec]; rw [z3s3_prod4_eq]
    change z3s3PermBasis.repr (1 - z3s3Of (z3s3Perm 1) - z3s3Of (z3s3Perm 3) +
      z3s3Of (z3s3Perm 5)) k = _
    simp only [map_sub, map_add, Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
      z3s3_coord_one, z3s3_coord_of]
    fin_cases k <;> decide
  · dsimp [z3s3RadVec]; rw [z3s3_dualProd2_eq]
    change z3s3PermBasis.repr (1 + z3s3Of (z3s3Perm 1) - z3s3Of (z3s3Perm 3) -
      z3s3Of (z3s3Perm 5)) k = _
    simp only [map_sub, map_add, Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
      z3s3_coord_one, z3s3_coord_of]
    fin_cases k <;> decide

private theorem z3s3RadVec_linearIndependent : LinearIndependent (ZMod 3) z3s3RadVec := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hk (k : Fin 6) : ∑ i : Fin 4, g i * z3s3PermBasis.repr (z3s3RadVec i) k = 0 := by
    have := congrArg (fun x ↦ z3s3PermBasis.repr x k) hg
    simpa [map_sum, map_smul, smul_eq_mul] using this
  have h1 := hk 1; have h2 := hk 2; have h3 := hk 3; have h4 := hk 4
  simp only [Fin.sum_univ_four, z3s3RadVec_coord] at h1 h2 h3 h4
  change g 0 * 1 + g 1 * 0 + g 2 * 2 + g 3 * 1 = 0 at h1
  change g 0 * 0 + g 1 * 1 + g 2 * 0 + g 3 * 0 = 0 at h2
  change g 0 * 0 + g 1 * 1 + g 2 * 2 + g 3 * 2 = 0 at h3
  change g 0 * 2 + g 1 * 2 + g 2 * 0 + g 3 * 0 = 0 at h4
  have hg1 : g 1 = 0 := by linear_combination h2
  have h2ne : (2 : ZMod 3) ≠ 0 := by decide
  have hg0 : g 0 = 0 :=
    (mul_eq_zero.mp (by linear_combination h4 - 2 * hg1 : 2 * g 0 = 0)).resolve_left h2ne
  have h3z : (3 : ZMod 3) = 0 := by decide
  have hg2 : g 2 = 0 := by
    have h4g2 : (4 : ZMod 3) * g 2 = 0 := by
      linear_combination h1 + h3 - hg0 - hg1 - g 3 * h3z
    exact (mul_eq_zero.mp h4g2).resolve_left (by decide)
  have hg3 : g 3 = 0 := by linear_combination h1 - hg0 - 2 * hg2
  intro i; fin_cases i <;> assumption

private theorem z3s3_displayed_eq_span_rad012 :
    z3s3DisplayedProductsSpan =
      span (ZMod 3) (Set.range fun i : Fin 3 ↦ z3s3RadVec i.castSucc) := by
  apply le_antisymm
  · refine span_le.mpr ?_
    have hp2 : z3s3RadVec 0 ∈
        span (ZMod 3) (Set.range fun i : Fin 3 ↦ z3s3RadVec i.castSucc) := subset_span ⟨0, rfl⟩
    have hp3 : z3s3RadVec 1 ∈
        span (ZMod 3) (Set.range fun i : Fin 3 ↦ z3s3RadVec i.castSucc) := subset_span ⟨1, rfl⟩
    have hp4 : z3s3RadVec 2 ∈
        span (ZMod 3) (Set.range fun i : Fin 3 ↦ z3s3RadVec i.castSucc) := subset_span ⟨2, rfl⟩
    rintro _ (rfl | rfl | rfl | rfl | rfl)
    · rw [z3s3_prod1_eq_prod2_add_prod3]; exact add_mem hp2 hp3
    · exact hp2
    · exact hp3
    · exact hp4
    · have hp5 :
          z3s3CellBasis.basis ⟨1, 1, 0⟩ *
              dualCellElem z3s3CellBasis z3s3Trace_isSymmetricPerfTrace 1 0 0 =
            z3s3RadVec 0 + z3s3RadVec 1 - z3s3RadVec 2 := by
        have h := z3s3_prod1_eq_prod4_add_prod5
        rw [z3s3_prod1_eq_prod2_add_prod3] at h
        change _ = z3s3RadVec 0 + z3s3RadVec 1 - z3s3RadVec 2
        exact eq_sub_iff_add_eq'.mpr h.symm
      rw [hp5]; exact sub_mem (add_mem hp2 hp3) hp4
  · refine span_le.mpr ?_
    rintro _ ⟨i, rfl⟩; fin_cases i <;> exact subset_span (by simp [z3s3RadVec])

/-- The `ZMod 3`-linear span of the five corrected displayed `C * D` products has dimension `3`
(not `4`, since `p₁ = p₂ + p₃ = p₄ + p₅`). -/
theorem z3s3_finrank_displayedProductsSpan :
    Module.finrank (ZMod 3) z3s3DisplayedProductsSpan = 3 := by
  rw [z3s3_displayed_eq_span_rad012]
  change Module.finrank (ZMod 3)
    (span (ZMod 3) (Set.range (z3s3RadVec ∘ Fin.castSucc))) = 3
  rw [finrank_span_eq_card
    (z3s3RadVec_linearIndependent.comp Fin.castSucc (Fin.castSucc_injective 3)),
    Fintype.card_fin]

private theorem z3s3_basis_mul_dual_cell2_eq :
    z3s3CellBasis.basis ⟨2, 0, 0⟩ *
        dualCellElem z3s3CellBasis z3s3Trace_isSymmetricPerfTrace 2 0 0 =
      -(z3s3RadVec 1) + z3s3RadVec 2 := by
  rw [z3s3_dualCellElem_eq, z3s3CellBasis_basis_raw]
  exact z3s3_ext_vec
    (z3s3_coord_mul_eq_vecMul (z3s3RawCellBasis_coord _) (z3s3DualCandidate_coord _))
    (fun k ↦ by
      rw [map_add, map_neg, Finsupp.coe_add, Finsupp.coe_neg, Pi.add_apply, Pi.neg_apply,
        z3s3RadVec_coord, z3s3RadVec_coord])
    (by ext k; fin_cases k <;> decide)

private theorem z3s3_perm_mul_radVec_mem (g : Fin 6) (i : Fin 3) :
    z3s3PermBasis g * z3s3RadVec i.castSucc ∈
      span (ZMod 3) (Set.range fun j : Fin 3 ↦ z3s3RadVec j.castSucc) := by
  have hr0 : z3s3RadVec 0 ∈
      span (ZMod 3) (Set.range fun j : Fin 3 ↦ z3s3RadVec j.castSucc) := subset_span ⟨0, rfl⟩
  have hr1 : z3s3RadVec 1 ∈
      span (ZMod 3) (Set.range fun j : Fin 3 ↦ z3s3RadVec j.castSucc) := subset_span ⟨1, rfl⟩
  have hr2 : z3s3RadVec 2 ∈
      span (ZMod 3) (Set.range fun j : Fin 3 ↦ z3s3RadVec j.castSucc) := subset_span ⟨2, rfl⟩
  let y := z3s3PermBasis g * z3s3RadVec i.castSucc
  let c0 : ZMod 3 := -z3s3PermBasis.repr y 4 - z3s3PermBasis.repr y 2
  let c1 : ZMod 3 := z3s3PermBasis.repr y 2
  let c2 : ZMod 3 := -z3s3PermBasis.repr y 4 - z3s3PermBasis.repr y 2 - z3s3PermBasis.repr y 1
  have hy : y = c0 • z3s3RadVec 0 + c1 • z3s3RadVec 1 + c2 • z3s3RadVec 2 := by
    apply z3s3PermBasis.ext_elem; intro k
    simp only [y, c0, c1, c2, map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul,
      z3s3_coord_mul_eq_vecMul (z3s3_coord_basis g) (z3s3RadVec_coord _), z3s3RadVec_coord]
    fin_cases i <;> fin_cases g <;> fin_cases k <;> decide
  change y ∈ _
  rw [hy]
  exact add_mem (add_mem (smul_mem _ c0 hr0) (smul_mem _ c1 hr1)) (smul_mem _ c2 hr2)

/-- The `ZMod 3`-span of the five corrected `C * D` products equals `I^Λ = I^{(2,1)}`
(`zeroScalarIdeal`). -/
theorem z3s3_displayedProductsSpan_eq_zeroScalarIdeal :
    z3s3DisplayedProductsSpan =
      (zeroScalarIdeal z3s3CellBasis z3s3Trace_isSymmetricPerfTrace).restrictScalars (ZMod 3) := by
  apply le_antisymm
  · rw [z3s3_displayed_eq_span_rad012, span_le]
    rintro _ ⟨i, rfl⟩
    change z3s3RadVec i.castSucc ∈ zeroScalarIdeal z3s3CellBasis z3s3Trace_isSymmetricPerfTrace
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl
    · exact cellProdIdeal_le_zeroScalarIdeal _ _ (z3s3_cellScalar_eq_zero 1)
        (basis_mul_dualCellElem_mem_cellProdIdeal _ _ 1 0 1 0)
    · exact cellProdIdeal_le_zeroScalarIdeal _ _ (z3s3_cellScalar_eq_zero 1)
        (basis_mul_dualCellElem_mem_cellProdIdeal _ _ 1 0 1 1)
    · exact cellProdIdeal_le_zeroScalarIdeal _ _ (z3s3_cellScalar_eq_zero 1)
        (basis_mul_dualCellElem_mem_cellProdIdeal _ _ 1 1 0 1)
  · intro x hx
    rw [Submodule.restrictScalars_mem] at hx
    let J : Ideal Z3S3 :=
      { carrier := z3s3DisplayedProductsSpan
        add_mem' := z3s3DisplayedProductsSpan.add_mem
        zero_mem' := z3s3DisplayedProductsSpan.zero_mem
        smul_mem' := fun a y hy ↦ by
          change a * y ∈ z3s3DisplayedProductsSpan
          change y ∈ z3s3DisplayedProductsSpan at hy
          rw [z3s3_displayed_eq_span_rad012] at hy ⊢
          rw [show a * y = (∑ g : Fin 6, z3s3PermBasis.repr a g • z3s3PermBasis g) * y by
              rw [z3s3PermBasis.sum_repr],
            Finset.sum_mul]
          refine sum_mem fun g _ ↦ ?_
          rw [smul_mul_assoc]; refine smul_mem _ _ ?_
          induction hy using Submodule.span_induction with
          | mem _ hm => obtain ⟨i, rfl⟩ := hm; exact z3s3_perm_mul_radVec_mem g i
          | zero => rw [mul_zero]; exact zero_mem _
          | add _ _ _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
          | smul r _ _ h1 => rw [mul_smul_comm]; exact smul_mem _ r h1 }
    have hle : zeroScalarIdeal z3s3CellBasis z3s3Trace_isSymmetricPerfTrace ≤ J := by
      rw [zeroScalarIdeal_le_iff]; intro lam _
      rw [cellProdIdeal_le_iff]; intro s v u
      have hlam : lam = 0 ∨ lam = 1 ∨ lam = 2 := by fin_cases lam <;> simp
      rcases hlam with rfl | rfl | rfl
      · obtain rfl : s = 0 := Subsingleton.elim _ _; obtain rfl : v = 0 := Subsingleton.elim _ _
        obtain rfl : u = 0 := Subsingleton.elim _ _
        exact subset_span (by simp)
      · change _ ∈ z3s3DisplayedProductsSpan
        rw [basis_mul_dualCellElem_indep z3s3CellBasis z3s3Trace_isSymmetricPerfTrace 1 s v
          (if s = 0 then 1 else 0) u]
        fin_cases s <;> fin_cases u <;> exact subset_span (by simp)
      · obtain rfl : s = 0 := Subsingleton.elim _ _; obtain rfl : v = 0 := Subsingleton.elim _ _
        obtain rfl : u = 0 := Subsingleton.elim _ _
        change _ ∈ z3s3DisplayedProductsSpan
        rw [z3s3_basis_mul_dual_cell2_eq, z3s3_displayed_eq_span_rad012]
        exact add_mem (neg_mem (subset_span ⟨1, rfl⟩)) (subset_span ⟨2, rfl⟩)
    exact hle hx

/-- Strictly proper containment `I^Λ < rad(𝔽₃[S₃])` (`dim I^Λ = 3 < 4 = dim rad(𝔽₃[S₃])`). -/
theorem z3s3_displayedProductsSpan_lt_jacobson :
    z3s3DisplayedProductsSpan < (Ring.jacobson Z3S3).restrictScalars (ZMod 3) := by
  rw [lt_iff_le_and_ne]
  refine ⟨?_, fun heq ↦ ?_⟩
  · rw [z3s3_displayedProductsSpan_eq_zeroScalarIdeal]
    exact zeroScalarIdeal_le_jacobson z3s3CellBasis z3s3Trace_isSymmetricPerfTrace
  · have hdim := congrArg (fun S : Submodule (ZMod 3) Z3S3 ↦ Module.finrank (ZMod 3) S) heq
    rw [z3s3_finrank_displayedProductsSpan] at hdim
    change 3 = Module.finrank (ZMod 3) (Ring.jacobson Z3S3) at hdim
    rw [z3s3_finrank_jacobson] at hdim; omega

private theorem z3s3_aug_sgn_mul_eq_zero (μ : Fin 3) (a b c d : Fin (z3s3CellSize μ)) :
    z3s3AugHom (z3s3CellBasis.basis ⟨μ, a, b⟩) *
        z3s3AugHom (dualCellElem z3s3CellBasis z3s3Trace_isSymmetricPerfTrace μ c d) = 0 ∧
      z3s3SgnHom (z3s3CellBasis.basis ⟨μ, a, b⟩) *
        z3s3SgnHom (dualCellElem z3s3CellBasis z3s3Trace_isSymmetricPerfTrace μ c d) = 0 := by
  rw [z3s3CellBasis_basis_raw, z3s3_dualCellElem_eq, z3s3AugHom_apply, z3s3AugHom_apply,
    z3s3SgnHom_apply, z3s3SgnHom_apply, Fin.sum_univ_six, Fin.sum_univ_six, Fin.sum_univ_six,
    Fin.sum_univ_six]
  simp only [z3s3RawCellBasis_coord, z3s3DualCandidate_coord]
  have hsplit : μ = 0 ∨ μ = 1 ∨ μ = 2 := by fin_cases μ <;> simp
  rcases hsplit with rfl | rfl | rfl <;> (revert a b c d; decide)

private theorem z3s3_span_radVec_eq_jacobson :
    span (ZMod 3) (Set.range z3s3RadVec) = (Ring.jacobson Z3S3).restrictScalars (ZMod 3) := by
  have hle : span (ZMod 3) (Set.range z3s3RadVec) ≤
      (Ring.jacobson Z3S3).restrictScalars (ZMod 3) := by
    refine span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    change z3s3RadVec i ∈ Ring.jacobson Z3S3
    rw [z3s3_mem_rad_iff_hom, z3s3AugHom_apply, z3s3SgnHom_apply,
      Fin.sum_univ_six, Fin.sum_univ_six]
    simp only [z3s3RadVec_coord]
    fin_cases i <;> constructor <;> decide
  have hdim : Module.finrank (ZMod 3) (span (ZMod 3) (Set.range z3s3RadVec)) =
      Module.finrank (ZMod 3) ((Ring.jacobson Z3S3).restrictScalars (ZMod 3)) := by
    rw [finrank_span_eq_card z3s3RadVec_linearIndependent, Fintype.card_fin]
    exact z3s3_finrank_jacobson.symm
  exact Submodule.eq_of_le_of_finrank_eq hle hdim

/-- Exact radical equality `I = rad(𝔽₃[S₃])`, where `I = I^Λ + I_D^Λ` is
`radicalSubIdeal z3s3CellBasis z3s3Trace_isSymmetricPerfTrace`. -/
theorem z3s3_radicalSubIdeal_eq_jacobson :
    radicalSubIdeal z3s3CellBasis z3s3Trace_isSymmetricPerfTrace = Ring.jacobson Z3S3 := by
  apply le_antisymm
  · rw [radicalSubIdeal_def, sup_le_iff, zeroScalarIdeal_le_iff, dualZeroScalarIdeal_le_iff]
    refine ⟨fun lam _ ↦ (cellProdIdeal_le_iff _ _ _ _).mpr fun s v u ↦ ?_,
      fun lam _ ↦ (dualCellProdIdeal_le_iff _ _ _ _).mpr fun u v s ↦ ?_⟩
    · rw [z3s3_mem_rad_iff_hom, map_mul, map_mul]
      exact z3s3_aug_sgn_mul_eq_zero lam s v v u
    · rw [z3s3_mem_rad_iff_hom, map_mul, map_mul, mul_comm (z3s3AugHom _),
        mul_comm (z3s3SgnHom _)]
      exact z3s3_aug_sgn_mul_eq_zero lam v s u v
  · intro x hx
    have hx' : x ∈ (Ring.jacobson Z3S3).restrictScalars (ZMod 3) := hx
    rw [← z3s3_span_radVec_eq_jacobson] at hx'
    have hle : span (ZMod 3) (Set.range z3s3RadVec) ≤
        (radicalSubIdeal z3s3CellBasis
          z3s3Trace_isSymmetricPerfTrace).restrictScalars (ZMod 3) := by
      refine span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      change z3s3RadVec i ∈ radicalSubIdeal z3s3CellBasis z3s3Trace_isSymmetricPerfTrace
      rw [radicalSubIdeal_def]
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
      rcases hi with rfl | rfl | rfl | rfl
      · exact Ideal.mem_sup_left <| cellProdIdeal_le_zeroScalarIdeal _ _
          (z3s3_cellScalar_eq_zero 1) (basis_mul_dualCellElem_mem_cellProdIdeal _ _ 1 0 1 0)
      · exact Ideal.mem_sup_left <| cellProdIdeal_le_zeroScalarIdeal _ _
          (z3s3_cellScalar_eq_zero 1) (basis_mul_dualCellElem_mem_cellProdIdeal _ _ 1 0 1 1)
      · exact Ideal.mem_sup_left <| cellProdIdeal_le_zeroScalarIdeal _ _
          (z3s3_cellScalar_eq_zero 1) (basis_mul_dualCellElem_mem_cellProdIdeal _ _ 1 1 0 1)
      · exact Ideal.mem_sup_right <| dualCellProdIdeal_le_dualZeroScalarIdeal _ _
          (z3s3_cellScalar_eq_zero 1) (dualCellElem_mul_basis_mem_dualCellProdIdeal _ _ 1 0 1 0)
    exact hle hx'

/-- The radical subideal `I = I^Λ + I_D^Λ` of `𝔽₃[S₃]` has `𝔽₃`-dimension `4`. -/
theorem z3s3_finrank_radicalSubIdeal :
    Module.finrank (ZMod 3) (radicalSubIdeal z3s3CellBasis z3s3Trace_isSymmetricPerfTrace) = 4 := by
  rw [z3s3_radicalSubIdeal_eq_jacobson, z3s3_finrank_jacobson]

/-- Adjoining `D_{1,2}^{(2,1)} * C_{2,1}^{(2,1)}` from `I_D^{(2,1)}` to the five corrected `C * D`
products spans the full `4`-dimensional radical `Ring.jacobson Z3S3`. -/
theorem z3s3_displayedWithDualSpan_eq_jacobson :
    z3s3DisplayedProductsSpan ⊔
        span (ZMod 3)
          { dualCellElem z3s3CellBasis z3s3Trace_isSymmetricPerfTrace 1 0 1 *
              z3s3CellBasis.basis ⟨1, 1, 0⟩ } =
      (Ring.jacobson Z3S3).restrictScalars (ZMod 3) := by
  rw [z3s3_displayed_eq_span_rad012, ← Submodule.span_union, ← z3s3_span_radVec_eq_jacobson]
  refine le_antisymm (span_le.mpr ?_) (span_le.mpr ?_)
  · rintro _ (⟨i, rfl⟩ | rfl)
    · exact subset_span ⟨i.castSucc, rfl⟩
    · exact subset_span ⟨3, rfl⟩
  · rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact subset_span (Or.inl ⟨0, rfl⟩)
    · exact subset_span (Or.inl ⟨1, rfl⟩)
    · exact subset_span (Or.inl ⟨2, rfl⟩)
    · exact subset_span (Or.inr rfl)

theorem z3s3_finrank_displayedWithDualSpan :
    Module.finrank (ZMod 3)
      (↥(z3s3DisplayedProductsSpan ⊔
        span (ZMod 3)
          { dualCellElem z3s3CellBasis z3s3Trace_isSymmetricPerfTrace 1 0 1 *
              z3s3CellBasis.basis ⟨1, 1, 0⟩ })) = 4 := by
  rw [z3s3_displayedWithDualSpan_eq_jacobson]; exact z3s3_finrank_jacobson

end DisplayedProductsAndJacobson

end Papers.arxiv_0911_3524
