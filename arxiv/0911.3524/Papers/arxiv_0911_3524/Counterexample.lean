module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanbo Li, "Radicals of symmetric cellular
   algebras", arXiv:0911.3524v1, https://arxiv.org/abs/0911.3524. Original paper copyright (c)
   2009 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_0911_3524.Defs
public import TauCeti.Algebra.DualNumber.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Counterexample to Dual Cellular Basis Anti-Involution Congruence over Non-Reduced Rings

Over an arbitrary commutative ring `R`, a symmetric Goodman cellular `R`-algebra `(A, C, i, τ)`
need not have its transposed dual basis `D = {D_{S, T}^λ}` form a Goodman cellular basis on the
opposite poset `Λᵒᵈ` with respect to the same anti-involution `i`. Specifically, when `R` contains
non-zero nilpotent elements and `τ ∘ i ≠ τ`, the diagonal scalar `r_{T, S, λ}` in
`i(D_{S, T}^λ) ≡ r_{T, S, λ} • D_{T, S}^λ (mod A_D(> λ))` can be a non-trivial involutive unit
(`r_{T, S, λ}² = 1` with `r_{T, S, λ} ≠ 1`), violating the anti-involution congruence
`i(D_{S, T}^λ) - D_{T, S}^λ ∈ A_D(> λ)`.

This module constructs an explicit rank-`3` commutative symmetric Goodman cellular algebra over the
characteristic-`2` dual-number ring `NonReducedCubicBase := DualNumber (ZMod 2)` (`𝔽₂[ε]/(ε²)`),
realized as the monic cubic quotient `NonReducedCubicAlg := AdjoinRoot (X³ - ε X²)`, and proves
under standard Lean axioms that all symmetric and Goodman cellular hypotheses hold for `(C, i, τ)`
whereas `(D, i)` fails the dual anti-involution congruence at cell `1 : Fin 3`.

## Main declarations

* `Papers.«arxiv-0911.3524».NonReducedCubicBase`,
  `Papers.«arxiv-0911.3524».nonReducedCubicPoly`,
  `Papers.«arxiv-0911.3524».NonReducedCubicAlg`,
  `Papers.«arxiv-0911.3524».nonReducedCubicGen`: the base ring `𝔽₂[ε]/(ε²)`, monic cubic polynomial
  `X³ - ε X²`, quotient algebra `R[X]/(X³ - ε X²)`, and adjoined generator `x`.
* `Papers.«arxiv-0911.3524».nonReducedCubicPowerBasis`,
  `Papers.«arxiv-0911.3524».nonReducedCubicAntiInvolution`,
  `Papers.«arxiv-0911.3524».nonReducedCubicCellBasis`: the rank-`3` power basis `{1, x, x²}`,
  involutive anti-automorphism `x ↦ x + x²`, and Goodman cellular basis `C^0 = x²`, `C^1 = x`,
  `C^2 = 1` on `Λ = Fin 3`.
* `Papers.«arxiv-0911.3524».nonReducedCubicTrace`,
  `Papers.«arxiv-0911.3524».nonReducedCubicTrace_isSymmetricPerfTrace`,
  `Papers.«arxiv-0911.3524».nonReducedCubicTrace_isSymmetricAlgebraForm`,
  `Papers.«arxiv-0911.3524».nonReducedCubicCellBasis_isSymmetricAlgebra`: the `x²`-coordinate
  symmetrizing trace `τ` and verification of the symmetric algebra axioms.
* `Papers.«arxiv-0911.3524».dualCellElem_nonReducedCubic_zero`,
  `Papers.«arxiv-0911.3524».dualCellElem_nonReducedCubic_one`,
  `Papers.«arxiv-0911.3524».dualCellElem_nonReducedCubic_two`: explicit computation of the dual
  basis elements `D^0 = 1`, `D^1 = x + ε`, and `D^2 = x² + ε x`.
* `Papers.«arxiv-0911.3524».dualCellElem_one_antiInvolution_sub_notMem_upperDualSpan`,
  `Papers.«arxiv-0911.3524».not_exists_weakCellularBasis_dualCellBasis`: disproof of the dual
  anti-involution congruence `i(D^1) - D^1 ∈ A_D(> 1)` and non-existence of any Goodman cellular
  basis structure on `Λᵒᵈ` with underlying basis `D` and anti-involution `i`.

## Source correspondence

* `main.tex` (`arXiv:0911.3524v1`, Section 3):
  * Lemma 3.2 (`main.tex:332-364`, Step 1 `main.tex:342-344`): genuine-carrier
    counterexample over `[CommRing R]` when `τ ∘ i ≠ τ` (see
    `Papers/arxiv-0911.3524/README.md`, `## Formalization Notes`).
  * Remark 3.3 (`main.tex:366-368`): `nonReducedCubicTrace_antiInvolution_gen_ne` witnesses
    `τ(i(x)) ≠ τ(x)` on the generator `x`.
-/

public section

namespace Papers.arxiv_0911_3524

open Module Submodule Algebra Polynomial

section CubicAlgebra

/-- The non-reduced commutative ring `𝔽₂[ε]/(ε²)` (`DualNumber (ZMod 2)`) of characteristic `2`. -/
abbrev NonReducedCubicBase : Type :=
  DualNumber (ZMod 2)

private theorem nonReducedCubicBase_two_eq_zero : (2 : NonReducedCubicBase) = 0 := by
  ext <;> decide

/-- The monic cubic polynomial `X³ - ε X²` over `DualNumber (ZMod 2)`. -/
noncomputable abbrev nonReducedCubicPoly : Polynomial NonReducedCubicBase :=
  Polynomial.X ^ 3 - Polynomial.C (DualNumber.eps : NonReducedCubicBase) * Polynomial.X ^ 2

/-- The rank-`3` commutative `NonReducedCubicBase`-algebra `R[X]/(X³ - ε X²)`. -/
abbrev NonReducedCubicAlg : Type :=
  AdjoinRoot nonReducedCubicPoly

/-- The distinguished generator `x = X mod (X³ - ε X²)` of `NonReducedCubicAlg`. -/
noncomputable def nonReducedCubicGen : NonReducedCubicAlg :=
  AdjoinRoot.root nonReducedCubicPoly

theorem nonReducedCubicGen_def :
    nonReducedCubicGen = AdjoinRoot.root nonReducedCubicPoly := by
  rfl

private theorem nonReducedCubicAlg_two_eq_zero : (2 : NonReducedCubicAlg) = 0 := by
  rw [← map_ofNat (algebraMap NonReducedCubicBase NonReducedCubicAlg) 2,
    nonReducedCubicBase_two_eq_zero, map_zero]

private theorem nonReducedCubicAlg_add_self (a : NonReducedCubicAlg) : a + a = 0 := by
  rw [← two_mul, nonReducedCubicAlg_two_eq_zero, zero_mul]

private theorem degree_eps_mul_X_sq_lt :
    (Polynomial.C (DualNumber.eps : NonReducedCubicBase) * Polynomial.X ^ 2).degree <
      (Polynomial.X ^ 3 : Polynomial NonReducedCubicBase).degree := by
  calc
    (Polynomial.C (DualNumber.eps : NonReducedCubicBase) * Polynomial.X ^ 2).degree ≤
        (Polynomial.C (DualNumber.eps : NonReducedCubicBase)).degree +
          (Polynomial.X ^ 2 : Polynomial NonReducedCubicBase).degree :=
      Polynomial.degree_mul_le _ _
    _ ≤ 0 + 2 := by
      gcongr
      · exact Polynomial.degree_C_le
      · exact Polynomial.degree_X_pow_le 2
    _ < 3 := by decide
    _ = (Polynomial.X ^ 3 : Polynomial NonReducedCubicBase).degree :=
      (Polynomial.degree_X_pow 3).symm

/-- The cubic polynomial `X³ - ε X²` over `NonReducedCubicBase` is monic. -/
theorem nonReducedCubicPoly_monic : nonReducedCubicPoly.Monic :=
  (Polynomial.monic_X_pow 3).sub_of_left degree_eps_mul_X_sq_lt

/-- The cubic polynomial `X³ - ε X²` over `NonReducedCubicBase` has degree `3`. -/
theorem nonReducedCubicPoly_natDegree : nonReducedCubicPoly.natDegree = 3 := by
  have hdeg : nonReducedCubicPoly.degree = (3 : ℕ) := by
    rw [Polynomial.degree_sub_eq_left_of_degree_lt degree_eps_mul_X_sq_lt,
      Polynomial.degree_X_pow 3]
  exact Polynomial.natDegree_eq_of_degree_eq_some hdeg

/-- Defining cubic relation `x³ = ε • x²` in `NonReducedCubicAlg`. -/
theorem nonReducedCubicGen_pow_three :
    nonReducedCubicGen ^ 3 = (DualNumber.eps : NonReducedCubicBase) • nonReducedCubicGen ^ 2 := by
  have hroot := AdjoinRoot.eval₂_root nonReducedCubicPoly
  simp only [nonReducedCubicPoly, eval₂_sub, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C] at hroot
  rw [nonReducedCubicGen_def, Algebra.smul_def, AdjoinRoot.algebraMap_eq]
  exact sub_eq_zero.mp hroot

/-- Nilpotence relation `x⁴ = 0` in `NonReducedCubicAlg`. -/
theorem nonReducedCubicGen_pow_four : nonReducedCubicGen ^ 4 = 0 := by
  calc
    nonReducedCubicGen ^ 4 = nonReducedCubicGen ^ 3 * nonReducedCubicGen := by ring
    _ = ((DualNumber.eps : NonReducedCubicBase) • nonReducedCubicGen ^ 2) *
          nonReducedCubicGen := by rw [nonReducedCubicGen_pow_three]
    _ = (DualNumber.eps : NonReducedCubicBase) • nonReducedCubicGen ^ 3 := by
      rw [smul_mul_assoc]
      have hcb : nonReducedCubicGen ^ 2 * nonReducedCubicGen = nonReducedCubicGen ^ 3 := by ring
      rw [hcb]
    _ = ((DualNumber.eps : NonReducedCubicBase) * DualNumber.eps) • nonReducedCubicGen ^ 2 := by
      rw [nonReducedCubicGen_pow_three, smul_smul]
    _ = 0 := by rw [DualNumber.eps_mul_eps, zero_smul]

end CubicAlgebra

section CellularStructure

/-- The canonical `Fin 3`-indexed power basis `{1, x, x²}` of `NonReducedCubicAlg`. -/
noncomputable def nonReducedCubicPowerBasis :
    Basis (Fin 3) NonReducedCubicBase NonReducedCubicAlg :=
  (AdjoinRoot.powerBasis' nonReducedCubicPoly_monic).basis.reindex
    (finCongr (by rw [AdjoinRoot.powerBasis'_dim, nonReducedCubicPoly_natDegree]))

theorem nonReducedCubicPowerBasis_def :
    nonReducedCubicPowerBasis =
      (AdjoinRoot.powerBasis' nonReducedCubicPoly_monic).basis.reindex
        (finCongr (by rw [AdjoinRoot.powerBasis'_dim, nonReducedCubicPoly_natDegree])) := by
  rfl

@[simp]
theorem nonReducedCubicPowerBasis_apply (i : Fin 3) :
    nonReducedCubicPowerBasis i = nonReducedCubicGen ^ (i : ℕ) := by
  rw [nonReducedCubicPowerBasis_def, Basis.reindex_apply,
    (AdjoinRoot.powerBasis' nonReducedCubicPoly_monic).basis_eq_pow]
  simp [nonReducedCubicGen_def]

theorem nonReducedCubicPowerBasis_zero : nonReducedCubicPowerBasis 0 = 1 := by
  simp

theorem nonReducedCubicPowerBasis_one : nonReducedCubicPowerBasis 1 = nonReducedCubicGen := by
  simp

theorem nonReducedCubicPowerBasis_two : nonReducedCubicPowerBasis 2 = nonReducedCubicGen ^ 2 := by
  simp

private def revCellIndexEquiv : Fin 3 ≃ (Σ _ : Fin 3, Unit × Unit) where
  toFun k := ⟨Fin.rev k, (), ()⟩
  invFun p := Fin.rev p.1
  left_inv k := Fin.rev_rev k
  right_inv p := by
    rcases p with ⟨μ, ⟨⟩, ⟨⟩⟩
    simp [Fin.rev_rev]

private theorem gen_add_sq_pow_two :
    (nonReducedCubicGen + nonReducedCubicGen ^ 2) ^ 2 = nonReducedCubicGen ^ 2 := by
  calc
    (nonReducedCubicGen + nonReducedCubicGen ^ 2) ^ 2 =
        nonReducedCubicGen ^ 2 + (nonReducedCubicGen ^ 3 + nonReducedCubicGen ^ 3) +
          nonReducedCubicGen ^ 4 := by ring
    _ = nonReducedCubicGen ^ 2 := by
      rw [nonReducedCubicAlg_add_self, nonReducedCubicGen_pow_four, add_zero, add_zero]

private theorem eval₂_gen_add_sq_eq_zero :
    nonReducedCubicPoly.eval₂ (Algebra.ofId NonReducedCubicBase NonReducedCubicAlg)
      (nonReducedCubicGen + nonReducedCubicGen ^ 2) = 0 := by
  simp only [nonReducedCubicPoly, eval₂_sub, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C]
  have hcube :
      (nonReducedCubicGen + nonReducedCubicGen ^ 2) ^ 3 =
        algebraMap NonReducedCubicBase NonReducedCubicAlg DualNumber.eps *
          (nonReducedCubicGen + nonReducedCubicGen ^ 2) ^ 2 := by
    calc
      (nonReducedCubicGen + nonReducedCubicGen ^ 2) ^ 3 =
          (nonReducedCubicGen + nonReducedCubicGen ^ 2) ^ 2 *
            (nonReducedCubicGen + nonReducedCubicGen ^ 2) := by ring
      _ = nonReducedCubicGen ^ 2 * (nonReducedCubicGen + nonReducedCubicGen ^ 2) := by
        rw [gen_add_sq_pow_two]
      _ = nonReducedCubicGen ^ 3 + nonReducedCubicGen ^ 4 := by ring
      _ = (DualNumber.eps : NonReducedCubicBase) • nonReducedCubicGen ^ 2 := by
        rw [nonReducedCubicGen_pow_four, add_zero, nonReducedCubicGen_pow_three]
      _ = algebraMap NonReducedCubicBase NonReducedCubicAlg DualNumber.eps *
            (nonReducedCubicGen + nonReducedCubicGen ^ 2) ^ 2 := by
        rw [gen_add_sq_pow_two, Algebra.smul_def]
  exact sub_eq_zero.mpr hcube

private noncomputable def nonReducedCubicInvHom :
    NonReducedCubicAlg →ₐ[NonReducedCubicBase] NonReducedCubicAlg :=
  AdjoinRoot.liftAlgHom nonReducedCubicPoly (Algebra.ofId NonReducedCubicBase NonReducedCubicAlg)
    (nonReducedCubicGen + nonReducedCubicGen ^ 2) eval₂_gen_add_sq_eq_zero

private theorem nonReducedCubicInvHom_gen :
    nonReducedCubicInvHom nonReducedCubicGen = nonReducedCubicGen + nonReducedCubicGen ^ 2 := by
  rw [nonReducedCubicGen_def]
  exact AdjoinRoot.liftAlgHom_root nonReducedCubicPoly _ _ eval₂_gen_add_sq_eq_zero

private theorem nonReducedCubicInvHom_involutive (a : NonReducedCubicAlg) :
    nonReducedCubicInvHom (nonReducedCubicInvHom a) = a := by
  have hcomp : nonReducedCubicInvHom.comp nonReducedCubicInvHom =
      AlgHom.id NonReducedCubicBase NonReducedCubicAlg := by
    apply AdjoinRoot.algHom_ext
    change nonReducedCubicInvHom (nonReducedCubicInvHom nonReducedCubicGen) = nonReducedCubicGen
    rw [nonReducedCubicInvHom_gen, map_add, map_pow, nonReducedCubicInvHom_gen, gen_add_sq_pow_two,
      add_assoc, nonReducedCubicAlg_add_self, add_zero]
  exact AlgHom.congr_fun hcomp a

/-- The `NonReducedCubicBase`-algebra anti-involution on `NonReducedCubicAlg` sending `x` to
`x + x²`. -/
noncomputable def nonReducedCubicAntiInvolution :
    NonReducedCubicAlg ≃ₐ[NonReducedCubicBase] NonReducedCubicAlgᵐᵒᵖ where
  toFun a := MulOpposite.op (nonReducedCubicInvHom a)
  invFun b := nonReducedCubicInvHom b.unop
  left_inv a := nonReducedCubicInvHom_involutive a
  right_inv b := MulOpposite.unop_injective (nonReducedCubicInvHom_involutive b.unop)
  map_mul' a b := by
    rw [map_mul, mul_comm (nonReducedCubicInvHom a), MulOpposite.op_mul]
  map_add' a b := by
    rw [map_add, MulOpposite.op_add]
  commutes' r := by
    change MulOpposite.op (nonReducedCubicInvHom (algebraMap _ _ r)) = _
    rw [AlgHom.commutes]
    rfl

@[simp]
theorem nonReducedCubicAntiInvolution_involutive (a : NonReducedCubicAlg) :
    (nonReducedCubicAntiInvolution (nonReducedCubicAntiInvolution a).unop).unop = a :=
  nonReducedCubicInvHom_involutive a

@[simp]
theorem nonReducedCubicAntiInvolution_unop_gen :
    (nonReducedCubicAntiInvolution nonReducedCubicGen).unop =
      nonReducedCubicGen + nonReducedCubicGen ^ 2 :=
  nonReducedCubicInvHom_gen

theorem nonReducedCubicAntiInvolution_unop_gen_sq :
    (nonReducedCubicAntiInvolution (nonReducedCubicGen ^ 2)).unop = nonReducedCubicGen ^ 2 := by
  have h : (nonReducedCubicAntiInvolution (nonReducedCubicGen ^ 2)).unop =
      (nonReducedCubicGen + nonReducedCubicGen ^ 2) ^ 2 := by
    change nonReducedCubicInvHom (nonReducedCubicGen ^ 2) = _
    rw [map_pow, nonReducedCubicInvHom_gen]
  rw [h, gen_add_sq_pow_two]

theorem nonReducedCubicAntiInvolution_unop_one :
    (nonReducedCubicAntiInvolution 1).unop = 1 := by
  change nonReducedCubicInvHom 1 = 1
  exact map_one nonReducedCubicInvHom

private noncomputable def nonReducedCubicRawBasis :
    Basis (Σ _ : Fin 3, Unit × Unit) NonReducedCubicBase NonReducedCubicAlg :=
  nonReducedCubicPowerBasis.reindex revCellIndexEquiv

private theorem nonReducedCubicRawBasis_zero :
    nonReducedCubicRawBasis ⟨0, (), ()⟩ = nonReducedCubicGen ^ 2 := by
  rw [nonReducedCubicRawBasis, Basis.reindex_apply]
  exact nonReducedCubicPowerBasis_two

private theorem nonReducedCubicRawBasis_one :
    nonReducedCubicRawBasis ⟨1, (), ()⟩ = nonReducedCubicGen := by
  rw [nonReducedCubicRawBasis, Basis.reindex_apply]
  exact nonReducedCubicPowerBasis_one

private theorem nonReducedCubicRawBasis_two :
    nonReducedCubicRawBasis ⟨2, (), ()⟩ = 1 := by
  rw [nonReducedCubicRawBasis, Basis.reindex_apply]
  exact nonReducedCubicPowerBasis_zero

private theorem nonReducedCubic_sum_repr (a : NonReducedCubicAlg) :
    a = nonReducedCubicPowerBasis.repr a 0 • 1 +
      nonReducedCubicPowerBasis.repr a 1 • nonReducedCubicGen +
      nonReducedCubicPowerBasis.repr a 2 • nonReducedCubicGen ^ 2 := by
  conv_lhs => rw [← nonReducedCubicPowerBasis.sum_repr a]
  rw [Fin.sum_univ_three, nonReducedCubicPowerBasis_zero, nonReducedCubicPowerBasis_one,
    nonReducedCubicPowerBasis_two]

/-- The Goodman cellular basis `C^0 = x²`, `C^1 = x`, `C^2 = 1` of `NonReducedCubicAlg` on the
3-element chain `Fin 3` with singleton index sets `M(μ) = Unit`. -/
noncomputable def nonReducedCubicCellBasis :
    WeakCellularBasis NonReducedCubicBase NonReducedCubicAlg (fun _ : Fin 3 ↦ Unit) where
  basis := nonReducedCubicRawBasis
  antiInvolution := nonReducedCubicAntiInvolution
  antiInvolution_involutive := nonReducedCubicAntiInvolution_involutive
  unop_antiInvolution_basis_sub_mem μ s t := by
    cases s; cases t
    fin_cases μ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [nonReducedCubicRawBasis_zero, nonReducedCubicAntiInvolution_unop_gen_sq, sub_self]
      exact zero_mem _
    · rw [nonReducedCubicRawBasis_one, nonReducedCubicAntiInvolution_unop_gen,
        add_sub_cancel_left, ← nonReducedCubicRawBasis_zero]
      exact subset_span ⟨⟨0, (), ()⟩, by decide, rfl⟩
    · rw [nonReducedCubicRawBasis_two, nonReducedCubicAntiInvolution_unop_one, sub_self]
      exact zero_mem _
  exists_mul_basis a μ s := by
    cases s
    let c₀ := nonReducedCubicPowerBasis.repr a 0
    let c₁ := nonReducedCubicPowerBasis.repr a 1
    let c₂ := nonReducedCubicPowerBasis.repr a 2
    have ha : a = c₀ • 1 + c₁ • nonReducedCubicGen + c₂ • nonReducedCubicGen ^ 2 :=
      nonReducedCubic_sum_repr a
    fin_cases μ <;> dsimp only
    · refine ⟨fun _ ↦ c₀ + c₁ * DualNumber.eps, fun t ↦ ?_⟩
      cases t
      rw [Fintype.sum_unique]
      change a * nonReducedCubicRawBasis ⟨0, (), ()⟩ -
          (c₀ + c₁ * DualNumber.eps) • nonReducedCubicRawBasis ⟨0, (), ()⟩ ∈ _
      rw [nonReducedCubicRawBasis_zero]
      have hmul :
          a * nonReducedCubicGen ^ 2 =
            (c₀ + c₁ * DualNumber.eps) • nonReducedCubicGen ^ 2 := by
        calc
          a * nonReducedCubicGen ^ 2 =
              (c₀ • 1 + c₁ • nonReducedCubicGen + c₂ • nonReducedCubicGen ^ 2) *
                nonReducedCubicGen ^ 2 := by rw [← ha]
          _ = c₀ • nonReducedCubicGen ^ 2 + c₁ • nonReducedCubicGen ^ 3 +
                c₂ • nonReducedCubicGen ^ 4 := by
            simp only [add_mul, smul_mul_assoc, one_mul]
            have h3 : nonReducedCubicGen * nonReducedCubicGen ^ 2 = nonReducedCubicGen ^ 3 := by
              ring
            have h4 : nonReducedCubicGen ^ 2 * nonReducedCubicGen ^ 2 = nonReducedCubicGen ^ 4 := by
              ring
            rw [h3, h4]
          _ = (c₀ + c₁ * DualNumber.eps) • nonReducedCubicGen ^ 2 := by
            rw [nonReducedCubicGen_pow_three, nonReducedCubicGen_pow_four, smul_zero, add_zero,
              smul_smul, ← add_smul]
      rw [hmul, sub_self]
      exact zero_mem _
    · refine ⟨fun _ ↦ c₀, fun t ↦ ?_⟩
      cases t
      rw [Fintype.sum_unique]
      change a * nonReducedCubicRawBasis ⟨1, (), ()⟩ - c₀ • nonReducedCubicRawBasis ⟨1, (), ()⟩ ∈ _
      rw [nonReducedCubicRawBasis_one]
      have hmul :
          a * nonReducedCubicGen - c₀ • nonReducedCubicGen =
            (c₁ + c₂ * DualNumber.eps) • nonReducedCubicRawBasis ⟨0, (), ()⟩ := by
        rw [nonReducedCubicRawBasis_zero]
        calc
          a * nonReducedCubicGen - c₀ • nonReducedCubicGen =
              (c₀ • 1 + c₁ • nonReducedCubicGen + c₂ • nonReducedCubicGen ^ 2) *
                nonReducedCubicGen - c₀ • nonReducedCubicGen := by rw [← ha]
          _ = c₁ • nonReducedCubicGen ^ 2 + c₂ • nonReducedCubicGen ^ 3 := by
            simp only [add_mul, smul_mul_assoc, one_mul]
            have hsq : nonReducedCubicGen * nonReducedCubicGen = nonReducedCubicGen ^ 2 := by ring
            have hcb : nonReducedCubicGen ^ 2 * nonReducedCubicGen = nonReducedCubicGen ^ 3 := by
              ring
            rw [hsq, hcb]
            abel
          _ = (c₁ + c₂ * DualNumber.eps) • nonReducedCubicGen ^ 2 := by
            rw [nonReducedCubicGen_pow_three, smul_smul, ← add_smul]
      rw [hmul]
      exact smul_mem _ _ (subset_span ⟨⟨0, (), ()⟩, by decide, rfl⟩)
    · refine ⟨fun _ ↦ c₀, fun t ↦ ?_⟩
      cases t
      rw [Fintype.sum_unique]
      change a * nonReducedCubicRawBasis ⟨2, (), ()⟩ - c₀ • nonReducedCubicRawBasis ⟨2, (), ()⟩ ∈ _
      rw [nonReducedCubicRawBasis_two, mul_one]
      have hdiff :
          a - c₀ • (1 : NonReducedCubicAlg) =
            c₁ • nonReducedCubicRawBasis ⟨1, (), ()⟩ +
              c₂ • nonReducedCubicRawBasis ⟨0, (), ()⟩ := by
        rw [nonReducedCubicRawBasis_one, nonReducedCubicRawBasis_zero]
        conv_lhs => rw [ha]
        abel
      rw [hdiff]
      exact add_mem (smul_mem _ _ (subset_span ⟨⟨1, (), ()⟩, by decide, rfl⟩))
        (smul_mem _ _ (subset_span ⟨⟨0, (), ()⟩, by decide, rfl⟩))

@[simp]
theorem nonReducedCubicCellBasis_antiInvolution :
    nonReducedCubicCellBasis.antiInvolution = nonReducedCubicAntiInvolution := by
  rfl

@[simp]
theorem nonReducedCubicCellBasis_basis_zero :
    nonReducedCubicCellBasis.basis ⟨0, (), ()⟩ = nonReducedCubicGen ^ 2 :=
  nonReducedCubicRawBasis_zero

@[simp]
theorem nonReducedCubicCellBasis_basis_one :
    nonReducedCubicCellBasis.basis ⟨1, (), ()⟩ = nonReducedCubicGen :=
  nonReducedCubicRawBasis_one

@[simp]
theorem nonReducedCubicCellBasis_basis_two :
    nonReducedCubicCellBasis.basis ⟨2, (), ()⟩ = 1 :=
  nonReducedCubicRawBasis_two

end CellularStructure

section SymmetrizingTrace

/-- The `x²`-coordinate linear functional `τ : NonReducedCubicAlg →ₗ[R] R` sending `C^0 = x² ↦ 1`,
`C^1 = x ↦ 0`, and `C^2 = 1 ↦ 0`. -/
noncomputable def nonReducedCubicTrace :
    NonReducedCubicAlg →ₗ[NonReducedCubicBase] NonReducedCubicBase :=
  nonReducedCubicCellBasis.basis.coord ⟨0, (), ()⟩

theorem nonReducedCubicTrace_def :
    nonReducedCubicTrace = nonReducedCubicCellBasis.basis.coord ⟨0, (), ()⟩ := by
  rfl

@[simp]
theorem nonReducedCubicTrace_one : nonReducedCubicTrace 1 = 0 := by
  rw [nonReducedCubicTrace_def, ← nonReducedCubicCellBasis_basis_two, Basis.coord_apply,
    Basis.repr_self, Finsupp.single_eq_of_ne (by decide)]

@[simp]
theorem nonReducedCubicTrace_gen : nonReducedCubicTrace nonReducedCubicGen = 0 := by
  rw [nonReducedCubicTrace_def, ← nonReducedCubicCellBasis_basis_one, Basis.coord_apply,
    Basis.repr_self, Finsupp.single_eq_of_ne (by decide)]

@[simp]
theorem nonReducedCubicTrace_gen_sq : nonReducedCubicTrace (nonReducedCubicGen ^ 2) = 1 := by
  rw [nonReducedCubicTrace_def, ← nonReducedCubicCellBasis_basis_zero, Basis.coord_apply,
    Basis.repr_self, Finsupp.single_eq_same]

@[simp]
theorem nonReducedCubicTrace_gen_cube :
    nonReducedCubicTrace (nonReducedCubicGen ^ 3) = DualNumber.eps := by
  rw [nonReducedCubicGen_pow_three, map_smul, nonReducedCubicTrace_gen_sq, smul_eq_mul, mul_one]

@[simp]
theorem nonReducedCubicTrace_gen_pow_four : nonReducedCubicTrace (nonReducedCubicGen ^ 4) = 0 := by
  rw [nonReducedCubicGen_pow_four, map_zero]

/-- On the generator `x`, the symmetrizing trace `τ` is not invariant under the cellular
anti-involution `i`: `τ(i(x)) = 1 ≠ 0 = τ(x)`. -/
theorem nonReducedCubicTrace_antiInvolution_gen_ne :
    nonReducedCubicTrace (nonReducedCubicCellBasis.antiInvolution nonReducedCubicGen).unop ≠
      nonReducedCubicTrace nonReducedCubicGen := by
  rw [nonReducedCubicCellBasis_antiInvolution, nonReducedCubicAntiInvolution_unop_gen, map_add,
    nonReducedCubicTrace_gen, nonReducedCubicTrace_gen_sq, zero_add]
  exact one_ne_zero

/-- The functional `nonReducedCubicTrace` is a symmetric perfect trace on `NonReducedCubicAlg`. -/
theorem nonReducedCubicTrace_isSymmetricPerfTrace :
    nonReducedCubicTrace.IsSymmetricPerfTrace := by
  rw [LinearMap.isSymmetricPerfTrace_iff_isUnit_det nonReducedCubicTrace nonReducedCubicPowerBasis]
  refine ⟨?_, fun a b ↦ by rw [mul_comm]⟩
  have hdet : (nonReducedCubicTrace.mulGramMatrix nonReducedCubicPowerBasis).det = -1 := by
    rw [Matrix.det_fin_three]
    simp only [LinearMap.mulGramMatrix_apply, nonReducedCubicPowerBasis_zero,
      nonReducedCubicPowerBasis_one, nonReducedCubicPowerBasis_two]
    have h12 : nonReducedCubicGen * nonReducedCubicGen ^ 2 = nonReducedCubicGen ^ 3 := by ring
    have h21 : nonReducedCubicGen ^ 2 * nonReducedCubicGen = nonReducedCubicGen ^ 3 := by ring
    have h11 : nonReducedCubicGen * nonReducedCubicGen = nonReducedCubicGen ^ 2 := by ring
    have h22 : nonReducedCubicGen ^ 2 * nonReducedCubicGen ^ 2 = nonReducedCubicGen ^ 4 := by ring
    rw [one_mul, one_mul, one_mul, mul_one, mul_one, h11, h12, h21, h22,
      nonReducedCubicTrace_one, nonReducedCubicTrace_gen, nonReducedCubicTrace_gen_sq,
      nonReducedCubicTrace_gen_cube, nonReducedCubicTrace_gen_pow_four]
    ring
  rw [hdet]
  exact isUnit_one.neg

/-- The associative multiplication bilinear form `(a, b) ↦ τ(a * b)` makes `NonReducedCubicAlg` a
symmetric algebra with respect to `nonReducedCubicCellBasis.basis`. -/
theorem nonReducedCubicTrace_isSymmetricAlgebraForm :
    IsSymmetricAlgebraForm nonReducedCubicTrace.mulBilinForm nonReducedCubicCellBasis.basis := by
  rw [isSymmetricAlgebraForm_iff, symmetrizingTrace_mulBilinForm]
  exact ⟨nonReducedCubicTrace_isSymmetricPerfTrace, rfl⟩

/-- `NonReducedCubicAlg` is a symmetric `NonReducedCubicBase`-algebra on
`nonReducedCubicCellBasis.basis`. -/
theorem nonReducedCubicCellBasis_isSymmetricAlgebra :
    IsSymmetricAlgebraOnBasis nonReducedCubicCellBasis.basis :=
  (isSymmetricAlgebraOnBasis_iff nonReducedCubicCellBasis.basis).mpr
    ⟨nonReducedCubicTrace.mulBilinForm, nonReducedCubicTrace_isSymmetricAlgebraForm⟩

end SymmetrizingTrace

section DualBasisDisproof

private noncomputable def nonReducedCubicDualCandidate :
    (Σ _ : Fin 3, Unit × Unit) → NonReducedCubicAlg
  | ⟨0, (), ()⟩ => 1
  | ⟨1, (), ()⟩ =>
      nonReducedCubicGen + algebraMap NonReducedCubicBase NonReducedCubicAlg DualNumber.eps
  | ⟨2, (), ()⟩ =>
      nonReducedCubicGen ^ 2 + (DualNumber.eps : NonReducedCubicBase) • nonReducedCubicGen

private theorem nonReducedCubicTrace_candidate_mul_basis (i j : Σ _ : Fin 3, Unit × Unit) :
    nonReducedCubicTrace (nonReducedCubicDualCandidate j * nonReducedCubicCellBasis.basis i) =
      if i = j then 1 else 0 := by
  rcases i with ⟨ν, ⟨⟩, ⟨⟩⟩
  rcases j with ⟨μ, ⟨⟩, ⟨⟩⟩
  fin_cases ν <;> fin_cases μ <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, nonReducedCubicDualCandidate, ite_true]
  · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide), nonReducedCubicCellBasis_basis_zero,
      add_mul, ← Algebra.smul_def]
    have hcb : nonReducedCubicGen * nonReducedCubicGen ^ 2 = nonReducedCubicGen ^ 3 := by ring
    rw [hcb, nonReducedCubicGen_pow_three, nonReducedCubicAlg_add_self, map_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide), nonReducedCubicCellBasis_basis_zero,
      add_mul, smul_mul_assoc]
    have h4 : nonReducedCubicGen ^ 2 * nonReducedCubicGen ^ 2 = nonReducedCubicGen ^ 4 := by ring
    have h3 : nonReducedCubicGen * nonReducedCubicGen ^ 2 = nonReducedCubicGen ^ 3 := by ring
    rw [h4, h3, nonReducedCubicGen_pow_four, zero_add, nonReducedCubicGen_pow_three, smul_smul,
      DualNumber.eps_mul_eps, zero_smul, map_zero]
  · simp
  · rw [nonReducedCubicCellBasis_basis_one, add_mul, ← Algebra.smul_def]
    have hsq : nonReducedCubicGen * nonReducedCubicGen = nonReducedCubicGen ^ 2 := by ring
    rw [hsq, map_add, nonReducedCubicTrace_gen_sq, map_smul, nonReducedCubicTrace_gen, smul_zero,
      add_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide), nonReducedCubicCellBasis_basis_one,
      add_mul, smul_mul_assoc]
    have h3 : nonReducedCubicGen ^ 2 * nonReducedCubicGen = nonReducedCubicGen ^ 3 := by ring
    have h2 : nonReducedCubicGen * nonReducedCubicGen = nonReducedCubicGen ^ 2 := by ring
    rw [h3, h2, nonReducedCubicGen_pow_three, nonReducedCubicAlg_add_self, map_zero]
  · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide), nonReducedCubicCellBasis_basis_two,
      mul_one, Algebra.algebraMap_eq_smul_one, map_add, nonReducedCubicTrace_gen, map_smul,
      nonReducedCubicTrace_one, smul_zero, add_zero]
  · rw [nonReducedCubicCellBasis_basis_two, mul_one, map_add, nonReducedCubicTrace_gen_sq,
      map_smul, nonReducedCubicTrace_gen, smul_zero, add_zero]

/-- Explicit formula `D_{(), ()}^0 = 1` for the cell-`0` dual basis vector. -/
theorem dualCellElem_nonReducedCubic_zero :
    dualCellElem nonReducedCubicCellBasis nonReducedCubicTrace_isSymmetricPerfTrace 0 () () =
      1 := by
  rw [dualCellElem_def]
  exact (eq_symmDualBasis_of_forall_apply_mul nonReducedCubicCellBasis.basis
    nonReducedCubicTrace_isSymmetricPerfTrace nonReducedCubicTrace_candidate_mul_basis
    ⟨0, (), ()⟩).symm

/-- Explicit formula `D_{(), ()}^1 = x + ε` for the cell-`1` dual basis vector. -/
theorem dualCellElem_nonReducedCubic_one :
    dualCellElem nonReducedCubicCellBasis nonReducedCubicTrace_isSymmetricPerfTrace 1 () () =
      nonReducedCubicGen + algebraMap NonReducedCubicBase NonReducedCubicAlg DualNumber.eps := by
  rw [dualCellElem_def]
  exact (eq_symmDualBasis_of_forall_apply_mul nonReducedCubicCellBasis.basis
    nonReducedCubicTrace_isSymmetricPerfTrace nonReducedCubicTrace_candidate_mul_basis
    ⟨1, (), ()⟩).symm

/-- Explicit formula `D_{(), ()}^2 = x² + ε • x` for the cell-`2` dual basis vector. -/
theorem dualCellElem_nonReducedCubic_two :
    dualCellElem nonReducedCubicCellBasis nonReducedCubicTrace_isSymmetricPerfTrace 2 () () =
      nonReducedCubicGen ^ 2 + (DualNumber.eps : NonReducedCubicBase) • nonReducedCubicGen := by
  rw [dualCellElem_def]
  exact (eq_symmDualBasis_of_forall_apply_mul nonReducedCubicCellBasis.basis
    nonReducedCubicTrace_isSymmetricPerfTrace nonReducedCubicTrace_candidate_mul_basis
    ⟨2, (), ()⟩).symm

/-- At cell `1`, the anti-involution difference `i(D^1) - D^1` equals `x²`. -/
theorem dualCellElem_one_antiInvolution_sub_eq :
    (nonReducedCubicCellBasis.antiInvolution
        (dualCellElem nonReducedCubicCellBasis nonReducedCubicTrace_isSymmetricPerfTrace
          1 () ())).unop -
      dualCellElem nonReducedCubicCellBasis nonReducedCubicTrace_isSymmetricPerfTrace 1 () () =
      nonReducedCubicGen ^ 2 := by
  rw [dualCellElem_nonReducedCubic_one, nonReducedCubicCellBasis_antiInvolution]
  have hmap :
      (nonReducedCubicAntiInvolution
          (nonReducedCubicGen +
            algebraMap NonReducedCubicBase NonReducedCubicAlg DualNumber.eps)).unop =
        (nonReducedCubicGen + nonReducedCubicGen ^ 2) +
          algebraMap NonReducedCubicBase NonReducedCubicAlg DualNumber.eps := by
    change nonReducedCubicInvHom _ = _
    rw [map_add, nonReducedCubicInvHom_gen, AlgHom.commutes]
  rw [hmap]
  ring

/-- Counterexample to the dual anti-involution congruence: at cell `1 : Fin 3`,
`i(D_{(), ()}^1) - D_{(), ()}^1` does not lie in the strict upward dual span `A_D(> 1)`, because
its `D_{(), ()}^1`-coordinate equals `ε ≠ 0`. -/
theorem dualCellElem_one_antiInvolution_sub_notMem_upperDualSpan :
    (nonReducedCubicCellBasis.antiInvolution
        (dualCellElem nonReducedCubicCellBasis nonReducedCubicTrace_isSymmetricPerfTrace
          1 () ())).unop -
      dualCellElem nonReducedCubicCellBasis nonReducedCubicTrace_isSymmetricPerfTrace 1 () () ∉
      upperDualSpan nonReducedCubicCellBasis nonReducedCubicTrace_isSymmetricPerfTrace 1 := by
  rw [dualCellElem_one_antiInvolution_sub_eq, mem_upperDualSpan_iff]
  intro hmem
  have hcoord := hmem 1 () () (lt_irrefl 1)
  rw [dualCellBasis_repr_apply, nonReducedCubicCellBasis_basis_one] at hcoord
  have hcb : nonReducedCubicGen ^ 2 * nonReducedCubicGen = nonReducedCubicGen ^ 3 := by ring
  rw [hcb, nonReducedCubicTrace_gen_cube] at hcoord
  exact DualNumber.eps_ne_zero hcoord

/-- No Goodman cellular basis structure on the opposite poset `(Fin 3)ᵒᵈ` can have underlying
basis `dualCellBasis nonReducedCubicCellBasis nonReducedCubicTrace_isSymmetricPerfTrace` and
anti-involution `nonReducedCubicCellBasis.antiInvolution`. -/
theorem not_exists_weakCellularBasis_dualCellBasis :
    ¬ ∃ d : WeakCellularBasis NonReducedCubicBase NonReducedCubicAlg (fun _ : (Fin 3)ᵒᵈ ↦ Unit),
        d.basis =
          dualCellBasis nonReducedCubicCellBasis nonReducedCubicTrace_isSymmetricPerfTrace ∧
        d.antiInvolution = nonReducedCubicCellBasis.antiInvolution := by
  rintro ⟨d, hb, hi⟩
  have hmem := d.unop_antiInvolution_basis_sub_mem (OrderDual.toDual (1 : Fin 3)) () ()
  rw [hb, hi, dualCellBasis_apply, ← upperDualSpan_def] at hmem
  exact dualCellElem_one_antiInvolution_sub_notMem_upperDualSpan hmem

end DualBasisDisproof

end Papers.arxiv_0911_3524
