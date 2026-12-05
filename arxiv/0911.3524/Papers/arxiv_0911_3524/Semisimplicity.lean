module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanbo Li, "Radicals of symmetric cellular
   algebras", arXiv:0911.3524v1, https://arxiv.org/abs/0911.3524. Original paper copyright (c)
   2009 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.TensorProduct.Basic
public import Papers.arxiv_0911_3524.DualCellularRing
public import Papers.arxiv_0911_3524.RadicalIdeal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Semisimplicity Criteria and Orthogonal Cellular Bases

Formalizes Section 5 (`main.tex:705-839`) of Yanbo Li, *Radicals of symmetric cellular algebras*
(`arXiv:0911.3524v1`), proved under standard Lean axioms on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers (`Algebra.WeakCellularBasis`, `TauCeti.CellularBasis`,
`LinearMap.IsSymmetricPerfTrace`, `IsSemisimpleRing`, `TensorProduct`, `FractionRing`).

## Main declarations

* `Papers.«arxiv-0911.3524».baseChangeWeakCellularBasis`,
  `Papers.«arxiv-0911.3524».baseChangeTrace`,
  `Papers.«arxiv-0911.3524».isSymmetricPerfTrace_baseChangeTrace`,
  `Papers.«arxiv-0911.3524».dualCellElem_baseChangeWeakCellularBasis`: scalar base change of
  weakened cellular bases, symmetrizing traces, and dual cellular elements to `S ⊗[R] A`.
* `Papers.«arxiv-0911.3524».cellScalar_ne_zero_of_isSemisimpleRing`,
  `Papers.«arxiv-0911.3524».isSemisimpleRing_of_forall_cellScalar_ne_zero`,
  `Papers.«arxiv-0911.3524».semisimpleLeftDualBasis`,
  `Papers.«arxiv-0911.3524».symmetric_cellular_semisimple_tfae`: the five equivalent
  characterizations of semisimplicity for a finite-dimensional symmetric cellular algebra
  (Corollary 5.1).
* `Papers.«arxiv-0911.3524».orthoCellElem`, `Papers.«arxiv-0911.3524».orthoCellElem_eq_sum`,
  `Papers.«arxiv-0911.3524».unop_antiInvolution_orthoCellElem`,
  `Papers.«arxiv-0911.3524».mul_orthoCellElem`,
  `Papers.«arxiv-0911.3524».orthoCellElem_mul_eq_zero_of_ne`,
  `Papers.«arxiv-0911.3524».orthoCellularBasis`,
  `Papers.«arxiv-0911.3524».orthoCellularBasis_fractionRing`,
  `Papers.«arxiv-0911.3524».orthoCellularBasis_of_tensorRight`: the orthogonal strict
  Graham–Lehrer cellular basis `{C_{S, S}^λ D_{S, T}^λ C_{T, T}^λ}` of `K ⊗[R] A` when `K ⊗[R] A`
  (equivalently `A ⊗[R] K`) is semisimple (Corollary 5.2).

## Source correspondence

* `main.tex` (`arXiv:0911.3524v1`, Section 5, lines 705–839):
  * Corollary 5.1 (`main.tex:711-770`): `cellScalar_ne_zero_of_isSemisimpleRing`,
    `isSemisimpleRing_of_forall_cellScalar_ne_zero`, `semisimpleLeftDualBasis`, and
    `symmetric_cellular_semisimple_tfae`
  * Corollary 5.2 (`main.tex:772-839`): `orthoCellElem`, `orthoCellElem_eq_sum`,
    `unop_antiInvolution_orthoCellElem`, `mul_orthoCellElem`, `orthoCellularBasis`,
    `orthoCellElem_mul_eq_zero_of_ne`, `orthoCellularBasis_of_tensorRight`, and
    `orthoCellularBasis_fractionRing`
-/

public section

namespace Papers.arxiv_0911_3524

open Module Submodule TensorProduct Algebra
open scoped Matrix

section BaseChange

variable {R A Λ : Type*} [CommRing R] [Ring A] [Algebra R A] [PartialOrder Λ]
  {M : Λ → Type*} [∀ μ, Fintype (M μ)]

private noncomputable def baseChangeAntiInvolutionHom (c : WeakCellularBasis R A M)
    (S : Type*) [CommRing S] [Algebra R S] : (S ⊗[R] A) →ₐ[S] (S ⊗[R] A)ᵐᵒᵖ :=
  let aToOp : A →ₐ[R] (S ⊗[R] A)ᵐᵒᵖ :=
    { toFun := fun a ↦ MulOpposite.op ((1 : S) ⊗ₜ[R] (c.antiInvolution a).unop)
      map_one' := by simp; rfl
      map_mul' := fun x y ↦ MulOpposite.unop_injective <| by
        change (1 : S) ⊗ₜ[R] _ = ((1 : S) ⊗ₜ[R] _) * ((1 : S) ⊗ₜ[R] _)
        rw [map_mul, MulOpposite.unop_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp [tmul_add]
      commutes' := fun r ↦ MulOpposite.unop_injective <| by
        change (1 : S) ⊗ₜ[R] (c.antiInvolution (algebraMap R A r)).unop =
          MulOpposite.unop (algebraMap R (S ⊗[R] A)ᵐᵒᵖ r)
        rw [AlgEquiv.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op,
          Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          TensorProduct.tmul_smul, TensorProduct.smul_tmul']; rfl }
  aToOp.liftEquiv R S A (S ⊗[R] A)ᵐᵒᵖ

private theorem baseChangeAntiInvolutionHom_tmul (c : WeakCellularBasis R A M)
    (S : Type*) [CommRing S] [Algebra R S] (s : S) (a : A) :
    (baseChangeAntiInvolutionHom c S (s ⊗ₜ[R] a)).unop = s ⊗ₜ[R] (c.antiInvolution a).unop := by
  change (s • ((1 : S) ⊗ₜ[R] (c.antiInvolution a).unop)) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

private theorem baseChangeAntiInvolutionHom_involutive (c : WeakCellularBasis R A M)
    (S : Type*) [CommRing S] [Algebra R S] (x : S ⊗[R] A) :
    (baseChangeAntiInvolutionHom c S (baseChangeAntiInvolutionHom c S x).unop).unop = x := by
  induction x using TensorProduct.inductionOn with
  | tmul s a =>
    rw [baseChangeAntiInvolutionHom_tmul, baseChangeAntiInvolutionHom_tmul,
      c.antiInvolution_involutive]
  | add _ _ hx hy => simp only [map_add, MulOpposite.unop_add, hx, hy]

private noncomputable def baseChangeAntiInvolution (c : WeakCellularBasis R A M)
    (S : Type*) [CommRing S] [Algebra R S] : (S ⊗[R] A) ≃ₐ[S] (S ⊗[R] A)ᵐᵒᵖ :=
  AlgEquiv.ofAlgHom (baseChangeAntiInvolutionHom c S)
    { toFun := fun q ↦ (baseChangeAntiInvolutionHom c S q.unop).unop
      map_one' := by simp
      map_mul' := fun _ _ ↦ by simp
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp
      commutes' := fun s ↦ by
        change (baseChangeAntiInvolutionHom c S (algebraMap S (S ⊗[R] A) s)).unop =
          algebraMap S (S ⊗[R] A) s
        rw [AlgHom.commutes]; rfl }
    (AlgHom.ext fun q ↦ MulOpposite.unop_injective
      (baseChangeAntiInvolutionHom_involutive c S q.unop))
    (AlgHom.ext (baseChangeAntiInvolutionHom_involutive c S))

private theorem lowerSpan_tmul_mem (c : WeakCellularBasis R A M) (S : Type*) [CommRing S]
    [Algebra R S] {ν : Λ} {x : A} (hx : x ∈ c.lowerSpan ν) :
    (1 : S) ⊗ₜ[R] x ∈ span S ((c.basis.baseChange S) '' {i | i.1 < ν}) := by
  rw [c.lowerSpan_def] at hx
  induction hx using Submodule.span_induction with
  | mem _ hy => obtain ⟨j, hj, rfl⟩ := hy; exact subset_span ⟨j, hj, c.basis.baseChange_apply S j⟩
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [tmul_add]; exact add_mem h₁ h₂
  | smul r y _ h₁ => rw [tmul_smul, ← IsScalarTower.algebraMap_smul S]; exact smul_mem _ _ h₁

/-- Base change `S ⊗[R] A` of a weakened cellular basis `c` over `R` to any commutative
`R`-algebra `S`. -/
noncomputable def baseChangeWeakCellularBasis (c : WeakCellularBasis R A M) (S : Type*)
    [CommRing S] [Algebra R S] : WeakCellularBasis S (S ⊗[R] A) M where
  basis := c.basis.baseChange S
  antiInvolution := baseChangeAntiInvolution c S
  antiInvolution_involutive := baseChangeAntiInvolutionHom_involutive c S
  unop_antiInvolution_basis_sub_mem ν s t := by
    change (baseChangeAntiInvolutionHom c S ((c.basis.baseChange S) ⟨ν, s, t⟩)).unop -
      (c.basis.baseChange S) ⟨ν, t, s⟩ ∈ _
    rw [c.basis.baseChange_apply S, c.basis.baseChange_apply S, baseChangeAntiInvolutionHom_tmul,
      ← tmul_sub]
    exact lowerSpan_tmul_mem c S (c.unop_antiInvolution_basis_sub_mem_lowerSpan ν s t)
  exists_mul_basis x ν s := by
    classical
    induction x using TensorProduct.inductionOn with
    | tmul k a =>
      refine ⟨fun u ↦ k * algebraMap R S (c.cellRep ν a u s), fun t ↦ ?_⟩
      have hmem := Submodule.smul_mem (span S ((c.basis.baseChange S) '' {i | i.1 < ν})) k
        (lowerSpan_tmul_mem c S (c.mul_basis_sub_sum_mem a ν s t))
      convert hmem using 1
      simp only [tmul_sub, TensorProduct.tmul_sum, smul_sub, Finset.smul_sum]
      congr 1
      · rw [c.basis.baseChange_apply S, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      · refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [c.basis.baseChange_apply S, tmul_smul, ← IsScalarTower.algebraMap_smul (R := R) S,
          smul_smul]
    | add _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨r₁, hr₁⟩; rcases ih₂ with ⟨r₂, hr₂⟩
      refine ⟨fun u ↦ r₁ u + r₂ u, fun t ↦ ?_⟩
      convert add_mem (hr₁ t) (hr₂ t) using 1
      simp only [add_mul, add_smul, Finset.sum_add_distrib]; abel

theorem baseChangeWeakCellularBasis_basis (c : WeakCellularBasis R A M) (S : Type*) [CommRing S]
    [Algebra R S] : (baseChangeWeakCellularBasis c S).basis = c.basis.baseChange S := by rfl

@[simp]
theorem baseChangeWeakCellularBasis_basis_apply (c : WeakCellularBasis R A M) (S : Type*)
    [CommRing S] [Algebra R S] (i : Σ μ, M μ × M μ) :
    (baseChangeWeakCellularBasis c S).basis i = (1 : S) ⊗ₜ[R] c.basis i :=
  c.basis.baseChange_apply S i

@[simp]
theorem baseChangeWeakCellularBasis_unop_antiInvolution_tmul (c : WeakCellularBasis R A M)
    (S : Type*) [CommRing S] [Algebra R S] (s : S) (a : A) :
    ((baseChangeWeakCellularBasis c S).antiInvolution (s ⊗ₜ[R] a)).unop =
      s ⊗ₜ[R] (c.antiInvolution a).unop :=
  baseChangeAntiInvolutionHom_tmul c S s a

@[simp]
theorem baseChangeWeakCellularBasis_cellRep_tmul [∀ μ, DecidableEq (M μ)]
    (c : WeakCellularBasis R A M) (S : Type*) [CommRing S] [Algebra R S] (μ : Λ) (s : S)
    (a : A) (u v : M μ) :
    (baseChangeWeakCellularBasis c S).cellRep μ (s ⊗ₜ[R] a) u v =
      s * algebraMap R S (c.cellRep μ a u v) := by
  rw [WeakCellularBasis.cellRep_apply, baseChangeWeakCellularBasis_basis_apply,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, baseChangeWeakCellularBasis_basis,
    c.basis.baseChange_repr_tmul S, ← WeakCellularBasis.cellRep_apply, Algebra.smul_def, mul_comm]

@[simp]
theorem baseChangeWeakCellularBasis_gramMatrix_apply [∀ μ, DecidableEq (M μ)]
    (c : WeakCellularBasis R A M) (S : Type*) [CommRing S] [Algebra R S] (μ : Λ)
    (t u : M μ) :
    (baseChangeWeakCellularBasis c S).gramMatrix μ t u = algebraMap R S (c.gramMatrix μ t u) := by
  rw [WeakCellularBasis.gramMatrix_apply, baseChangeWeakCellularBasis_basis_apply,
    baseChangeWeakCellularBasis_cellRep_tmul, one_mul, WeakCellularBasis.gramMatrix_apply]

theorem baseChangeWeakCellularBasis_gramMatrix [∀ μ, DecidableEq (M μ)]
    (c : WeakCellularBasis R A M) (S : Type*) [CommRing S] [Algebra R S] (μ : Λ) :
    (baseChangeWeakCellularBasis c S).gramMatrix μ = (algebraMap R S).mapMatrix (c.gramMatrix μ) :=
  Matrix.ext fun t u ↦ baseChangeWeakCellularBasis_gramMatrix_apply c S μ t u

/-- Scalar base change `S ⊗[R] A →ₗ[S] S` of an `R`-linear trace `τ : A →ₗ[R] R`. -/
noncomputable def baseChangeTrace (τ : A →ₗ[R] R) (S : Type*) [CommRing S] [Algebra R S] :
    (S ⊗[R] A) →ₗ[S] S :=
  ((Algebra.linearMap R S).comp τ).liftBaseChange S

theorem baseChangeTrace_def (τ : A →ₗ[R] R) (S : Type*) [CommRing S] [Algebra R S] :
    baseChangeTrace τ S = ((Algebra.linearMap R S).comp τ).liftBaseChange S := by rfl

@[simp]
theorem baseChangeTrace_tmul (τ : A →ₗ[R] R) (S : Type*) [CommRing S] [Algebra R S]
    (s : S) (a : A) : baseChangeTrace τ S (s ⊗ₜ[R] a) = s * algebraMap R S (τ a) := by rfl

omit [PartialOrder Λ] in
/-- Base change preserves the symmetric perfect trace property for finite free `R`-algebras. -/
theorem isSymmetricPerfTrace_baseChangeTrace {ι : Type*} [Finite ι]
    (b : Basis ι R A) {τ : A →ₗ[R] R} (hτ : τ.IsSymmetricPerfTrace) (S : Type*) [CommRing S]
    [Algebra R S] : (baseChangeTrace τ S).IsSymmetricPerfTrace := by
  classical
  cases nonempty_fintype ι
  rw [LinearMap.isSymmetricPerfTrace_iff_isUnit_det _ (b.baseChange S)]
  refine ⟨?_, fun x y ↦ ?_⟩
  · have hmat : (baseChangeTrace τ S).mulGramMatrix (b.baseChange S) =
        (algebraMap R S).mapMatrix (τ.mulGramMatrix b) := by
      ext i j
      rw [LinearMap.mulGramMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
        LinearMap.mulGramMatrix_apply, b.baseChange_apply S i, b.baseChange_apply S j,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, baseChangeTrace_tmul, one_mul]
    rw [hmat, ← RingHom.map_det]
    exact (algebraMap R S).isUnit_map
      ((LinearMap.isUnit_det_mulGramMatrix_iff_isPerfPair τ b).mpr hτ.isPerfPair)
  · induction x using TensorProduct.inductionOn with
    | tmul s₁ a₁ =>
      induction y using TensorProduct.inductionOn with
      | tmul s₂ a₂ =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          baseChangeTrace_tmul, baseChangeTrace_tmul, hτ.apply_mul_comm a₁ a₂, mul_comm s₁ s₂]
      | add _ _ hy₁ hy₂ => rw [mul_add, add_mul, map_add, map_add, hy₁, hy₂]
    | add _ _ hx₁ hx₂ => rw [add_mul, mul_add, map_add, map_add, hx₁, hx₂]

@[simp]
theorem dualCellElem_baseChangeWeakCellularBasis [Fintype Λ] [DecidableEq Λ]
    [∀ μ, DecidableEq (M μ)] (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (S : Type*) [CommRing S] [Algebra R S] (lam : Λ)
    (s t : M lam) :
    dualCellElem (baseChangeWeakCellularBasis c S)
        (isSymmetricPerfTrace_baseChangeTrace c.basis hτ S) lam s t =
      (1 : S) ⊗ₜ[R] dualCellElem c hτ lam s t := by
  rw [dualCellElem_def, dualCellElem_def, baseChangeWeakCellularBasis_basis]; symm
  refine eq_symmDualBasis_of_forall_apply_mul (c.basis.baseChange S)
    (isSymmetricPerfTrace_baseChangeTrace c.basis hτ S)
    (d := fun q ↦ (1 : S) ⊗ₜ[R] symmDualBasis c.basis hτ q) (fun i j ↦ ?_) ⟨lam, t, s⟩
  rw [c.basis.baseChange_apply S, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    baseChangeTrace_tmul, one_mul, apply_symmDualBasis_mul_basis]
  split_ifs <;> simp

@[simp]
theorem dualGramMatrix_baseChangeWeakCellularBasis [Fintype Λ] [DecidableEq Λ]
    [∀ μ, DecidableEq (M μ)] (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (S : Type*) [CommRing S] [Algebra R S] (lam : Λ) :
    dualGramMatrix (baseChangeWeakCellularBasis c S)
        (isSymmetricPerfTrace_baseChangeTrace c.basis hτ S) lam =
      (algebraMap R S).mapMatrix (dualGramMatrix c hτ lam) := by
  ext t u
  rw [dualGramMatrix_apply, dualCellElem_baseChangeWeakCellularBasis,
    dualCellElem_baseChangeWeakCellularBasis, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    dualCellBasis_repr_apply, baseChangeWeakCellularBasis_basis_apply,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, baseChangeTrace_tmul, one_mul,
    RingHom.mapMatrix_apply, Matrix.map_apply, dualGramMatrix_apply, dualCellBasis_repr_apply]

@[simp]
theorem cellScalar_baseChangeWeakCellularBasis [Fintype Λ] [DecidableEq Λ]
    [∀ μ, DecidableEq (M μ)] (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (S : Type*) [CommRing S] [Algebra R S] (lam : Λ) :
    cellScalar (baseChangeWeakCellularBasis c S)
        (isSymmetricPerfTrace_baseChangeTrace c.basis hτ S) lam =
      algebraMap R S (cellScalar c hτ lam) := by
  by_cases hne : Nonempty (M lam)
  · obtain ⟨v⟩ := hne
    rw [cellScalar_eq_sum _ _ v, cellScalar_eq_sum _ _ v, map_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [map_mul, baseChangeWeakCellularBasis_gramMatrix_apply,
        dualGramMatrix_baseChangeWeakCellularBasis]; rfl
  · rw [cellScalar_def, cellScalar_def, dite_eq_right hne, dite_eq_right hne, map_zero]

end BaseChange

section SemisimplicityCriteria

variable {R A Λ : Type*} [CommRing R] [Ring A] [Algebra R A] [PartialOrder Λ] [Fintype Λ]
  [DecidableEq Λ] {M : Λ → Type*} [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)]

/-- Scaled matrix-unit multiplication between distinct cells:
`(C_{s₁, t}^λ * D_{t, s₂}^λ) * (C_{u₁, v}^μ * D_{v, u₂}^μ) = 0` whenever `λ ≠ μ`. -/
theorem basis_mul_dualCellElem_mul_basis_mul_dualCellElem_eq_zero_of_ne
    (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R} (hτ : τ.IsSymmetricPerfTrace) {lam μ : Λ}
    (hne : lam ≠ μ) (s₁ t s₂ : M lam) (u₁ v u₂ : M μ) :
    (c.basis ⟨lam, s₁, t⟩ * dualCellElem c hτ lam t s₂) *
      (c.basis ⟨μ, u₁, v⟩ * dualCellElem c hτ μ v u₂) = 0 := by
  by_cases h1 : lam ≤ μ
  · have hmem1 : c.basis ⟨μ, u₁, v⟩ * dualCellElem c hτ μ v u₂ ∈ geDualSpan c hτ μ :=
      cellProdIdeal_le_geDualSpan c hτ μ (basis_mul_dualCellElem_mem_cellProdIdeal c hτ μ u₁ v u₂)
    have hmem2 := geDualSpan_le_upperDualSpan_of_lt c hτ (lt_of_le_of_ne h1 hne)
      (mul_mem_geDualSpan c hτ (dualCellElem c hτ lam t s₂) hmem1)
    rw [mul_assoc]; exact basis_mul_eq_zero_of_mem_upperDualSpan c hτ s₁ t hmem2
  · rw [mul_assoc (c.basis ⟨lam, s₁, t⟩), ← mul_assoc (dualCellElem c hτ lam t s₂),
      dualCellElem_mul_basis_eq_zero_of_not_le c hτ t s₂ u₁ v h1, zero_mul, mul_zero]

/-- Same-cell scaled matrix-unit multiplication:
`(C_{s₁, t}^λ * D_{t, s₂}^λ) * (C_{u₁, v}^λ * D_{v, u₂}^λ)` equals
`k_{λ, τ} • (C_{s₁, t}^λ * D_{t, u₂}^λ)` if `s₂ = u₁` and `0` otherwise. -/
theorem basis_mul_dualCellElem_mul_basis_mul_dualCellElem_same_cell
    (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R} (hτ : τ.IsSymmetricPerfTrace) (lam : Λ)
    (s₁ t s₂ u₁ v u₂ : M lam) :
    (c.basis ⟨lam, s₁, t⟩ * dualCellElem c hτ lam t s₂) *
        (c.basis ⟨lam, u₁, v⟩ * dualCellElem c hτ lam v u₂) =
      if s₂ = u₁ then cellScalar c hτ lam • (c.basis ⟨lam, s₁, t⟩ * dualCellElem c hτ lam t u₂)
      else 0 := by
  by_cases hs : s₂ = u₁
  · subst hs; rw [ite_eq_left rfl, ← mul_assoc,
      basis_mul_dualCellElem_mul_basis_mul_dualCellElem, ← cellScalar_eq_sum c hτ v]
  · rw [ite_eq_right hs, mul_assoc (c.basis ⟨lam, s₁, t⟩),
      ← mul_assoc (dualCellElem c hτ lam t s₂), dualCellElem_mul_basis_eq_zero_of_ne c hτ hs,
      zero_mul, mul_zero]

/-- Squaring relation `(C_{s, t}^λ * D_{t, s}^λ)^2 = k_{λ, τ} • (C_{s, t}^λ * D_{t, s}^λ)` over any
commutative ring `R`. -/
theorem basis_mul_dualCellElem_sq (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (lam : Λ) (s t : M lam) :
    (c.basis ⟨lam, s, t⟩ * dualCellElem c hτ lam t s) ^ 2 =
      cellScalar c hτ lam • (c.basis ⟨lam, s, t⟩ * dualCellElem c hτ lam t s) := by
  rw [sq, basis_mul_dualCellElem_mul_basis_mul_dualCellElem_same_cell, ite_eq_left rfl]

end SemisimplicityCriteria

section FieldSemisimplicity

variable {K A Λ : Type*} [Field K] [Ring A] [Algebra K A] [PartialOrder Λ] [Fintype Λ]
  [DecidableEq Λ] {M : Λ → Type*} [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)]

/-- If `A` is semisimple, then `k_{λ, τ} ≠ 0` for every nonempty cell `λ`. -/
theorem cellScalar_ne_zero_of_isSemisimpleRing (c : WeakCellularBasis K A M) {τ : A →ₗ[K] K}
    (hτ : τ.IsSymmetricPerfTrace) (hss : IsSemisimpleRing A) {lam : Λ}
    (hne : Nonempty (M lam)) : cellScalar c hτ lam ≠ 0 := by
  intro hk0
  have hle := cellProdIdeal_le_jacobson_of_cellScalar_eq_zero c hτ hk0
  rw [IsSemisimpleRing.jacobson_eq_bot A, le_bot_iff] at hle
  exact cellProdIdeal_ne_bot_of_nonempty c hτ hne hle

/-- If `k_{λ, τ} ≠ 0` for every nonempty cell `λ`, then `A` is semisimple. -/
theorem isSemisimpleRing_of_forall_cellScalar_ne_zero (c : WeakCellularBasis K A M) {τ : A →ₗ[K] K}
    (hτ : τ.IsSymmetricPerfTrace)
    (hk : ∀ lam : Λ, Nonempty (M lam) → cellScalar c hτ lam ≠ 0) : IsSemisimpleRing A := by
  rw [c.isSemisimpleRing_iff_forall_cellRadical_eq_bot]; intro lam
  by_cases hne : Nonempty (M lam)
  · by_contra hrad; exact hk lam hne (cellScalar_eq_zero_of_cellRadical_ne_bot c hτ hrad)
  · rw [not_nonempty_iff] at hne; rw [Submodule.eq_bot_iff]
    exact fun x _ ↦ (c.cellModuleEquiv lam).injective (funext fun s ↦ hne.elim s)

/-- Equivalence `(C_{s, t}^λ * D_{t, s}^λ)^2 ≠ 0 ↔ k_{λ, τ} ≠ 0` over a field `K`. -/
theorem basis_mul_dualCellElem_sq_ne_zero_iff (c : WeakCellularBasis K A M) {τ : A →ₗ[K] K}
    (hτ : τ.IsSymmetricPerfTrace) (lam : Λ) (s t : M lam) :
    (c.basis ⟨lam, s, t⟩ * dualCellElem c hτ lam t s) ^ 2 ≠ 0 ↔ cellScalar c hτ lam ≠ 0 := by
  rw [basis_mul_dualCellElem_sq, ne_eq, smul_eq_zero,
    or_iff_left (basis_mul_dualCellElem_ne_zero c hτ s t)]

private theorem semisimpleLeftDual_linearIndependent (c : WeakCellularBasis K A M)
    {τ : A →ₗ[K] K} (hτ : τ.IsSymmetricPerfTrace)
    (hk : ∀ lam : Λ, Nonempty (M lam) → cellScalar c hτ lam ≠ 0) :
    LinearIndependent K
      (fun p : Σ lam : Λ, M lam × M lam ↦
        c.basis ⟨p.1, p.2.1, p.2.2⟩ * dualCellElem c hτ p.1 p.2.2 p.2.2) := by
  rw [Fintype.linearIndependent_iff]; intro f hsum ⟨lam, y, x⟩
  have hmul : (c.basis ⟨lam, x, x⟩ * dualCellElem c hτ lam x y) *
      (∑ p : Σ μ : Λ, M μ × M μ,
        f p • (c.basis ⟨p.1, p.2.1, p.2.2⟩ * dualCellElem c hτ p.1 p.2.2 p.2.2)) = 0 := by
    rw [hsum, mul_zero]
  rw [Finset.mul_sum, Fintype.sum_sigma, Finset.sum_eq_single lam] at hmul
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single y] at hmul
    · have hτ0 := congr_arg τ hmul
      rw [map_sum, Finset.sum_eq_single x] at hτ0
      · rw [Algebra.mul_smul_comm, basis_mul_dualCellElem_mul_basis_mul_dualCellElem_same_cell,
          ite_eq_left rfl, smul_comm, map_smul, map_smul, apply_basis_mul_dualCellElem_same,
          ite_eq_left ⟨rfl, rfl⟩, smul_eq_mul, smul_eq_mul, mul_one, map_zero] at hτ0
        exact (mul_eq_zero.mp hτ0).resolve_left (hk lam ⟨x⟩)
      · intro t _ htx
        rw [Algebra.mul_smul_comm, basis_mul_dualCellElem_mul_basis_mul_dualCellElem_same_cell,
          ite_eq_left rfl, smul_comm, map_smul, map_smul, apply_basis_mul_dualCellElem_same,
          ite_eq_right (fun h ↦ htx h.1.symm), smul_zero, smul_zero]
      · exact fun hx ↦ absurd (Finset.mem_univ x) hx
    · intro s _ hsy; exact Finset.sum_eq_zero fun t _ ↦ by
        rw [Algebra.mul_smul_comm, basis_mul_dualCellElem_mul_basis_mul_dualCellElem_same_cell,
          ite_eq_right hsy.symm, smul_zero]
    · exact fun hy ↦ absurd (Finset.mem_univ y) hy
  · intro μ _ hμ; exact Finset.sum_eq_zero fun p _ ↦ by
      rw [Algebra.mul_smul_comm,
        basis_mul_dualCellElem_mul_basis_mul_dualCellElem_eq_zero_of_ne c hτ hμ.symm, smul_zero]
  · exact fun hlam ↦ absurd (Finset.mem_univ lam) hlam

/-- When `k_{λ, τ} ≠ 0` for every nonempty cell `λ`, the family `{C_{S, T}^λ D_{T, T}^λ}` forms
a `K`-basis of `A`. -/
noncomputable def semisimpleLeftDualBasis (c : WeakCellularBasis K A M) {τ : A →ₗ[K] K}
    (hτ : τ.IsSymmetricPerfTrace)
    (hk : ∀ lam : Λ, Nonempty (M lam) → cellScalar c hτ lam ≠ 0) :
    Basis (Σ lam : Λ, M lam × M lam) K A :=
  let v : (Σ lam : Λ, M lam × M lam) → A :=
    fun p ↦ c.basis ⟨p.1, p.2.1, p.2.2⟩ * dualCellElem c hτ p.1 p.2.2 p.2.2
  have hli := semisimpleLeftDual_linearIndependent c hτ hk
  have : FiniteDimensional K A := Module.Finite.of_basis c.basis
  have hsp : ⊤ ≤ Submodule.span K (Set.range v) :=
    (Submodule.eq_top_of_finrank_eq
      ((finrank_span_eq_card hli).trans (Module.finrank_eq_card_basis c.basis).symm)).ge
  Module.Basis.mk hli hsp

@[simp]
theorem semisimpleLeftDualBasis_apply (c : WeakCellularBasis K A M) {τ : A →ₗ[K] K}
    (hτ : τ.IsSymmetricPerfTrace)
    (hk : ∀ lam : Λ, Nonempty (M lam) → cellScalar c hτ lam ≠ 0)
    (lam : Λ) (s t : M lam) :
    semisimpleLeftDualBasis c hτ hk ⟨lam, s, t⟩ =
      c.basis ⟨lam, s, t⟩ * dualCellElem c hτ lam t t := by
  rw [semisimpleLeftDualBasis, Module.Basis.mk_apply]

private theorem cellScalar_ne_zero_of_span_eq_top (c : WeakCellularBasis K A M) {τ : A →ₗ[K] K}
    (hτ : τ.IsSymmetricPerfTrace)
    (hspan : Submodule.span K (Set.range (fun p : Σ lam : Λ, M lam × M lam ↦
      c.basis ⟨p.1, p.2.1, p.2.2⟩ * dualCellElem c hτ p.1 p.2.2 p.2.2)) = ⊤)
    {lam : Λ} (hne : Nonempty (M lam)) : cellScalar c hτ lam ≠ 0 := by
  obtain ⟨v⟩ := hne
  have h1 : (1 : A) ∈ Submodule.span K (Set.range (fun p : Σ lam : Λ, M lam × M lam ↦
      c.basis ⟨p.1, p.2.1, p.2.2⟩ * dualCellElem c hτ p.1 p.2.2 p.2.2)) := by rw [hspan]; trivial
  rw [mem_span_range_iff_exists_fun] at h1
  obtain ⟨f, hf⟩ := h1
  have hmul : c.basis ⟨lam, v, v⟩ * dualCellElem c hτ lam v v =
      (∑ p : Σ μ : Λ, M μ × M μ,
        f p • (c.basis ⟨p.1, p.2.1, p.2.2⟩ * dualCellElem c hτ p.1 p.2.2 p.2.2)) *
        (c.basis ⟨lam, v, v⟩ * dualCellElem c hτ lam v v) := by rw [hf, one_mul]
  rw [Finset.sum_mul, Fintype.sum_sigma, Finset.sum_eq_single lam] at hmul
  · rw [Fintype.sum_prod_type] at hmul
    have hτ1 := congr_arg τ hmul
    rw [apply_basis_mul_dualCellElem_same, ite_eq_left ⟨rfl, rfl⟩, map_sum,
      Finset.sum_eq_single v] at hτ1
    · rw [map_sum, Finset.sum_eq_single v] at hτ1
      · rw [Algebra.smul_mul_assoc, basis_mul_dualCellElem_mul_basis_mul_dualCellElem_same_cell,
          ite_eq_left rfl, smul_comm, map_smul, map_smul, apply_basis_mul_dualCellElem_same,
          ite_eq_left ⟨rfl, rfl⟩, smul_eq_mul, smul_eq_mul, mul_one] at hτ1
        intro hk0; rw [hk0, zero_mul] at hτ1; exact one_ne_zero hτ1
      · intro t _ htv; rw [Algebra.smul_mul_assoc,
          basis_mul_dualCellElem_mul_basis_mul_dualCellElem_same_cell, ite_eq_right htv, smul_zero,
          map_zero]
      · exact fun hv ↦ absurd (Finset.mem_univ v) hv
    · intro s _ hsv
      rw [map_sum]
      exact Finset.sum_eq_zero fun t _ ↦ by
        rw [Algebra.smul_mul_assoc, basis_mul_dualCellElem_mul_basis_mul_dualCellElem_same_cell]
        split_ifs with htv
        · subst htv; rw [smul_comm, map_smul, map_smul, apply_basis_mul_dualCellElem_same,
            ite_eq_right (fun h ↦ hsv h.1), smul_zero, smul_zero]
        · rw [smul_zero, map_zero]
    · exact fun hv ↦ absurd (Finset.mem_univ v) hv
  · intro μ _ hμ; exact Finset.sum_eq_zero fun p _ ↦ by
      rw [Algebra.smul_mul_assoc,
        basis_mul_dualCellElem_mul_basis_mul_dualCellElem_eq_zero_of_ne c hτ hμ, smul_zero]
  · exact fun hlam ↦ absurd (Finset.mem_univ lam) hlam

/-- Equivalent conditions for a finite-dimensional symmetric cellular algebra over a field `K` to
be semisimple. -/
theorem symmetric_cellular_semisimple_tfae (c : WeakCellularBasis K A M) {τ : A →ₗ[K] K}
    (hτ : τ.IsSymmetricPerfTrace) [∀ μ, Nonempty (M μ)] :
    List.TFAE
      [ IsSemisimpleRing A,
        ∀ lam : Λ, cellScalar c hτ lam ≠ 0,
        LinearIndependent K
            (fun p : Σ lam : Λ, M lam × M lam ↦
              c.basis ⟨p.1, p.2.1, p.2.2⟩ * dualCellElem c hτ p.1 p.2.2 p.2.2) ∧
          Submodule.span K (Set.range (fun p : Σ lam : Λ, M lam × M lam ↦
            c.basis ⟨p.1, p.2.1, p.2.2⟩ * dualCellElem c hτ p.1 p.2.2 p.2.2)) = ⊤,
        ∀ lam : Λ, ∃ s t : M lam,
          (c.basis ⟨lam, s, t⟩ * dualCellElem c hτ lam t s) ^ 2 ≠ 0,
        ∀ lam : Λ, ∀ s t : M lam,
          (c.basis ⟨lam, s, t⟩ * dualCellElem c hτ lam t s) ^ 2 ≠ 0 ] := by
  tfae_have 1 → 2 := fun hss lam ↦ cellScalar_ne_zero_of_isSemisimpleRing c hτ hss inferInstance
  tfae_have 2 → 1 := fun hk ↦ isSemisimpleRing_of_forall_cellScalar_ne_zero c hτ fun lam _ ↦ hk lam
  tfae_have 2 → 3 := fun hk ↦ by
    let b := semisimpleLeftDualBasis c hτ fun lam _ ↦ hk lam
    have hEq : (fun p : Σ lam : Λ, M lam × M lam ↦ b p) =
        (fun p : Σ lam : Λ, M lam × M lam ↦
          c.basis ⟨p.1, p.2.1, p.2.2⟩ * dualCellElem c hτ p.1 p.2.2 p.2.2) :=
      funext fun ⟨lam, s, t⟩ ↦ semisimpleLeftDualBasis_apply c hτ _ lam s t
    rw [← hEq]; exact ⟨b.linearIndependent, b.span_eq⟩
  tfae_have 3 → 2 := fun ⟨_, hspan⟩ lam ↦ cellScalar_ne_zero_of_span_eq_top c hτ hspan inferInstance
  tfae_have 2 → 5 := fun hk lam s t ↦
    (basis_mul_dualCellElem_sq_ne_zero_iff c hτ lam s t).mpr (hk lam)
  tfae_have 5 → 4 := fun h lam ↦
    ⟨Classical.arbitrary (M lam), Classical.arbitrary (M lam), h lam _ _⟩
  tfae_have 4 → 2 := fun h lam ↦ by
    obtain ⟨s, t, hst⟩ := h lam; exact (basis_mul_dualCellElem_sq_ne_zero_iff c hτ lam s t).mp hst
  tfae_finish

end FieldSemisimplicity

section OrthogonalCellularBasis

variable {R A Λ : Type*} [CommRing R] [Ring A] [Algebra R A] [PartialOrder Λ] [Fintype Λ]
  [DecidableEq Λ] {M : Λ → Type*} [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)]

/-- Expansion `C_{s, s}^λ * D_{s, t}^λ * C_{t, t}^λ = ∑ x, Φ(x, t) • (C_{s, x}^λ * D_{x, x}^λ)`
over any commutative ring `R`. -/
theorem basis_mul_dualCellElem_mul_basis_eq_sum (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (lam : Λ) (s t : M lam) :
    c.basis ⟨lam, s, s⟩ * dualCellElem c hτ lam s t * c.basis ⟨lam, t, t⟩ =
      ∑ x : M lam, c.gramMatrix lam x t • (c.basis ⟨lam, s, x⟩ * dualCellElem c hτ lam x x) := by
  rw [mul_assoc (c.basis ⟨lam, s, s⟩), dualCellElem_mul_basis, Finset.mul_sum,
    Finset.sum_eq_single lam]
  · rw [Finset.mul_sum, Finset.sum_eq_single s]
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [mul_smul_comm, structConst_def, c.repr_mul_basis, ite_eq_left rfl, c.cellRep_basis,
        ite_eq_left rfl, c.gramMatrix_symm lam t x, basis_mul_dualCellElem_indep c hτ lam s s x x]
    · intro y _ hys; rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun x _ ↦ by
        rw [mul_smul_comm, basis_mul_dualCellElem_eq_zero_of_ne c hτ hys.symm, smul_zero]
    · exact fun hs ↦ absurd (Finset.mem_univ s) hs
  · intro eps _ heps; rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun x _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun y _ ↦ by
        by_cases hle : eps ≤ lam
        · have hnotle : ¬ lam ≤ eps := not_le_of_gt (lt_of_le_of_ne hle heps)
          have hmem := c.mul_mem_upperSpan (c.basis ⟨lam, t, t⟩)
            (c.basis_mem_upperSpan_self eps y x)
          rw [structConst_def, c.mem_upperSpan_iff.mp hmem ⟨lam, t, s⟩ hnotle, zero_smul, mul_zero]
        · rw [mul_smul_comm, basis_mul_dualCellElem_eq_zero_of_not_le c hτ s s x y hle, smul_zero]
  · exact fun hlam ↦ absurd (Finset.mem_univ lam) hlam

/-- Orthogonal cell element `ℰ_{s, t}^λ = C_{s, s}^λ D_{s, t}^λ C_{t, t}^λ` in `K ⊗[R] A`. -/
noncomputable def orthoCellElem (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (K : Type*) [CommRing K] [Algebra R K]
    (lam : Λ) (s t : M lam) : K ⊗[R] A :=
  ((1 : K) ⊗ₜ[R] c.basis ⟨lam, s, s⟩) * ((1 : K) ⊗ₜ[R] dualCellElem c hτ lam s t) *
    ((1 : K) ⊗ₜ[R] c.basis ⟨lam, t, t⟩)

theorem orthoCellElem_def (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (K : Type*) [CommRing K] [Algebra R K]
    (lam : Λ) (s t : M lam) :
    orthoCellElem c hτ K lam s t =
      ((1 : K) ⊗ₜ[R] c.basis ⟨lam, s, s⟩) * ((1 : K) ⊗ₜ[R] dualCellElem c hτ lam s t) *
        ((1 : K) ⊗ₜ[R] c.basis ⟨lam, t, t⟩) := by rfl

theorem orthoCellElem_eq_tmul (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (K : Type*) [CommRing K] [Algebra R K]
    (lam : Λ) (s t : M lam) :
    orthoCellElem c hτ K lam s t =
      (1 : K) ⊗ₜ[R] (c.basis ⟨lam, s, s⟩ * dualCellElem c hτ lam s t * c.basis ⟨lam, t, t⟩) := by
  rw [orthoCellElem_def, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, one_mul]

theorem orthoCellElem_eq_baseChange (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (K : Type*) [CommRing K] [Algebra R K]
    (lam : Λ) (s t : M lam) :
    orthoCellElem c hτ K lam s t =
      (baseChangeWeakCellularBasis c K).basis ⟨lam, s, s⟩ *
        dualCellElem (baseChangeWeakCellularBasis c K)
          (isSymmetricPerfTrace_baseChangeTrace c.basis hτ K) lam s t *
        (baseChangeWeakCellularBasis c K).basis ⟨lam, t, t⟩ := by
  rw [orthoCellElem_def, baseChangeWeakCellularBasis_basis_apply,
    baseChangeWeakCellularBasis_basis_apply, dualCellElem_baseChangeWeakCellularBasis]

/-- Gram-matrix expansion of `orthoCellElem` in terms of the left-dual basis elements
`C_{s, x}^λ D_{x, x}^λ` of `K ⊗[R] A`. -/
theorem orthoCellElem_eq_sum (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (K : Type*) [CommRing K] [Algebra R K]
    (lam : Λ) (s t : M lam) :
    orthoCellElem c hτ K lam s t =
      ∑ x : M lam, algebraMap R K (c.gramMatrix lam x t) •
        ((baseChangeWeakCellularBasis c K).basis ⟨lam, s, x⟩ *
          dualCellElem (baseChangeWeakCellularBasis c K)
            (isSymmetricPerfTrace_baseChangeTrace c.basis hτ K) lam x x) := by
  rw [orthoCellElem_eq_baseChange]
  exact (basis_mul_dualCellElem_mul_basis_eq_sum (baseChangeWeakCellularBasis c K)
    (isSymmetricPerfTrace_baseChangeTrace c.basis hτ K) lam s t).trans
    (Finset.sum_congr rfl fun x _ ↦ by rw [baseChangeWeakCellularBasis_gramMatrix_apply])

/-- Strict anti-involution symmetry `i_K(ℰ_{s, t}^λ) = ℰ_{t, s}^λ` over any reduced commutative
`R`-algebra `K` (in particular over any field `K`). -/
theorem unop_antiInvolution_orthoCellElem (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (K : Type*) [CommRing K] [IsReduced K] [Algebra R K]
    (lam : Λ) (s t : M lam) :
    ((baseChangeWeakCellularBasis c K).antiInvolution (orthoCellElem c hτ K lam s t)).unop =
      orthoCellElem c hτ K lam t s := by
  let cK := baseChangeWeakCellularBasis c K
  let hτK := isSymmetricPerfTrace_baseChangeTrace c.basis hτ K
  have hs := cK.unop_antiInvolution_basis_sub_mem_lowerSpan lam s s
  have ht := cK.unop_antiInvolution_basis_sub_mem_lowerSpan lam t t
  have hd : (cK.antiInvolution (dualCellElem cK hτK lam s t)).unop -
      dualCellElem cK hτK lam t s ∈ upperDualSpan cK hτK lam := by
    have h := (dualCellularBasis cK hτK).unop_antiInvolution_basis_sub_mem_lowerSpan
      (OrderDual.toDual lam) s t
    rwa [dualCellularBasis_lowerSpan, dualCellularBasis_antiInvolution, dualCellularBasis_basis,
      dualCellBasis_apply, dualCellBasis_apply] at h
  have h1 : (cK.antiInvolution (cK.basis ⟨lam, t, t⟩)).unop *
      (cK.antiInvolution (dualCellElem cK hτK lam s t)).unop =
      cK.basis ⟨lam, t, t⟩ * (cK.antiInvolution (dualCellElem cK hτK lam s t)).unop := by
    have hkill := dualCellElem_mul_eq_zero_of_mem_lowerSpan cK hτK
      (cK.unop_antiInvolution_mem_lowerSpan ht) s t
    have hi := congr_arg (fun x ↦ (cK.antiInvolution x).unop) hkill
    simp only [map_mul, MulOpposite.unop_mul,
      WeakCellularBasis.unop_antiInvolution_unop_antiInvolution, map_zero,
      MulOpposite.unop_zero] at hi
    rw [← sub_eq_zero, ← sub_mul]; exact hi
  have h2 : cK.basis ⟨lam, t, t⟩ * (cK.antiInvolution (dualCellElem cK hτK lam s t)).unop =
      cK.basis ⟨lam, t, t⟩ * dualCellElem cK hτK lam t s := by
    rw [← sub_eq_zero, ← mul_sub]; exact basis_mul_eq_zero_of_mem_upperDualSpan cK hτK t t hd
  have h3 : dualCellElem cK hτK lam t s * (cK.antiInvolution (cK.basis ⟨lam, s, s⟩)).unop =
      dualCellElem cK hτK lam t s * cK.basis ⟨lam, s, s⟩ := by
    rw [← sub_eq_zero, ← mul_sub]; exact dualCellElem_mul_eq_zero_of_mem_lowerSpan cK hτK hs t s
  rw [orthoCellElem_eq_baseChange, orthoCellElem_eq_baseChange]
  change (cK.antiInvolution
    (cK.basis ⟨lam, s, s⟩ * dualCellElem cK hτK lam s t * cK.basis ⟨lam, t, t⟩)).unop =
    cK.basis ⟨lam, t, t⟩ * dualCellElem cK hτK lam t s * cK.basis ⟨lam, s, s⟩
  simp only [map_mul, MulOpposite.unop_mul]
  rw [← mul_assoc (cK.antiInvolution (cK.basis ⟨lam, t, t⟩)).unop, h1, h2, mul_assoc, h3,
    ← mul_assoc]

/-- Exact left cellular multiplication identity `a * ℰ_{s, t}^λ = ∑ x, r_a(x, s) • ℰ_{x, t}^λ`
in `K ⊗[R] A`. -/
theorem mul_orthoCellElem (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (K : Type*) [CommRing K] [Algebra R K]
    (a : K ⊗[R] A) (lam : Λ) (s t : M lam) :
    a * orthoCellElem c hτ K lam s t =
      ∑ x : M lam, (baseChangeWeakCellularBasis c K).cellRep lam a x s •
        orthoCellElem c hτ K lam x t := by
  let cK := baseChangeWeakCellularBasis c K
  let hτK := isSymmetricPerfTrace_baseChangeTrace c.basis hτ K
  have hkill := mul_dualCellElem_eq_zero_of_mem_lowerSpan cK hτK
    (cK.mul_basis_sub_sum_mem a lam s s) s t
  rw [sub_mul, sub_eq_zero, Finset.sum_mul] at hkill
  rw [orthoCellElem_eq_baseChange]
  change a * (cK.basis ⟨lam, s, s⟩ * dualCellElem cK hτK lam s t * cK.basis ⟨lam, t, t⟩) = _
  rw [← mul_assoc, ← mul_assoc, hkill, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [smul_mul_assoc, smul_mul_assoc, basis_mul_dualCellElem_indep cK hτK lam x s x t,
      orthoCellElem_eq_baseChange]

/-- Block orthogonality between distinct cells: `ℰ_{s, t}^λ * ℰ_{u, v}^μ = 0` whenever
`λ ≠ μ`. -/
theorem orthoCellElem_mul_eq_zero_of_ne (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (K : Type*) [CommRing K] [Algebra R K] {lam μ : Λ}
    (hne : lam ≠ μ) (s t : M lam) (u v : M μ) :
    orthoCellElem c hτ K lam s t * orthoCellElem c hτ K μ u v = 0 := by
  rw [orthoCellElem_eq_tmul, orthoCellElem_eq_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  suffices h0 : (c.basis ⟨lam, s, s⟩ * dualCellElem c hτ lam s t * c.basis ⟨lam, t, t⟩) *
      (c.basis ⟨μ, u, u⟩ * dualCellElem c hτ μ u v * c.basis ⟨μ, v, v⟩) = 0 by
    rw [h0, TensorProduct.tmul_zero]
  have hmid : c.basis ⟨lam, t, t⟩ * c.basis ⟨μ, u, u⟩ =
      ∑ p : Σ eps : Λ, M eps × M eps,
        c.basis.repr (c.basis ⟨lam, t, t⟩ * c.basis ⟨μ, u, u⟩) p • c.basis p :=
    (c.basis.sum_repr _).symm
  calc (c.basis ⟨lam, s, s⟩ * dualCellElem c hτ lam s t * c.basis ⟨lam, t, t⟩) *
        (c.basis ⟨μ, u, u⟩ * dualCellElem c hτ μ u v * c.basis ⟨μ, v, v⟩)
      = c.basis ⟨lam, s, s⟩ *
          (dualCellElem c hτ lam s t * (c.basis ⟨lam, t, t⟩ * c.basis ⟨μ, u, u⟩) *
            dualCellElem c hτ μ u v) * c.basis ⟨μ, v, v⟩ := by simp only [mul_assoc]
    _ = 0 := by
        rw [hmid, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_eq_zero fun ⟨eps, x, y⟩ _ ↦ ?_
        by_cases h1 : eps ≤ lam
        · by_cases h2 : eps ≤ μ
          · have hnot : ¬ lam ≤ eps ∨ ¬ μ ≤ eps := by
              by_contra hall; push Not at hall
              exact hne ((le_antisymm h1 hall.1).symm.trans (le_antisymm h2 hall.2))
            rcases hnot with hnot1 | hnot2
            · rw [mul_smul_comm, dualCellElem_mul_basis_eq_zero_of_not_le c hτ s t x y hnot1,
                smul_zero, zero_mul, mul_zero, zero_mul]
            · rw [mul_assoc (dualCellElem c hτ lam s t), smul_mul_assoc,
                basis_mul_dualCellElem_eq_zero_of_not_le c hτ x y u v hnot2]
              simp only [smul_zero, mul_zero, zero_mul]
          · have hmem := c.mul_mem_upperSpan (c.basis ⟨lam, t, t⟩)
              (c.basis_mem_upperSpan_self μ u u)
            rw [c.mem_upperSpan_iff.mp hmem ⟨eps, x, y⟩ h2, zero_smul, mul_zero, zero_mul,
              mul_zero, zero_mul]
        · have hmem := c.mem_upperSpan_mul (c.basis ⟨μ, u, u⟩) (c.basis_mem_upperSpan_self lam t t)
          rw [c.mem_upperSpan_iff.mp hmem ⟨eps, x, y⟩ h1, zero_smul, mul_zero, zero_mul,
            mul_zero, zero_mul]

section SemisimpleFieldTensor

variable (K : Type*) [Field K] [Algebra R K] [IsSemisimpleRing (K ⊗[R] A)]

theorem orthoCellElem_linearIndependent (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) :
    LinearIndependent K
      (fun p : Σ lam : Λ, M lam × M lam ↦ orthoCellElem c hτ K p.1 p.2.1 p.2.2) := by
  let cK := baseChangeWeakCellularBasis c K
  let hτK := isSymmetricPerfTrace_baseChangeTrace c.basis hτ K
  let hk : ∀ lam : Λ, Nonempty (M lam) → cellScalar cK hτK lam ≠ 0 :=
    fun lam hne ↦ cellScalar_ne_zero_of_isSemisimpleRing cK hτK inferInstance hne
  let b' := semisimpleLeftDualBasis cK hτK hk
  rw [Fintype.linearIndependent_iff]; intro f hsum ⟨lam, s, t⟩
  have hdet : IsUnit (cK.gramMatrix lam).det :=
    (cK.isSemisimpleRing_iff_forall_isUnit_det_gramMatrix).mp inferInstance lam
  have hterm (μ : Λ) (u v : M μ) (x : M lam) :
      b'.repr (orthoCellElem c hτ K μ u v) ⟨lam, s, x⟩ =
        if h : μ = lam then
          if h ▸ u = s then cK.gramMatrix lam x (h ▸ v) else 0
        else 0 := by
    rw [orthoCellElem_eq_sum]
    simp only [map_sum, map_smul, Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul]
    have hb' (y : M μ) : b'.repr ((baseChangeWeakCellularBasis c K).basis ⟨μ, u, y⟩ *
        dualCellElem (baseChangeWeakCellularBasis c K)
          (isSymmetricPerfTrace_baseChangeTrace c.basis hτ K) μ y y) ⟨lam, s, x⟩ =
        if (⟨μ, u, y⟩ : Σ ν, M ν × M ν) = ⟨lam, s, x⟩ then 1 else 0 := by
      have h1 : (baseChangeWeakCellularBasis c K).basis ⟨μ, u, y⟩ *
          dualCellElem (baseChangeWeakCellularBasis c K)
            (isSymmetricPerfTrace_baseChangeTrace c.basis hτ K) μ y y = b' ⟨μ, u, y⟩ :=
        (semisimpleLeftDualBasis_apply cK hτK hk μ u y).symm
      rw [h1, Basis.repr_self, Finsupp.single_apply]
    simp_rw [hb']
    by_cases hμ : μ = lam
    · subst hμ
      by_cases hus : u = s
      · subst hus
        simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, dite_true]
        rw [← baseChangeWeakCellularBasis_gramMatrix_apply]
      · simp [hus]
    · simp [hμ]
  have hvec : (cK.gramMatrix lam) *ᵥ (fun u : M lam ↦ f ⟨lam, s, u⟩) = 0 := by
    ext x
    have hr := congr_arg (fun z ↦ b'.repr z ⟨lam, s, x⟩) hsum
    rw [map_sum, Finset.sum_apply'] at hr
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, hterm, map_zero,
      Finsupp.zero_apply] at hr
    rw [Fintype.sum_sigma, Finset.sum_eq_single lam] at hr
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single s] at hr
      · simpa [Matrix.mulVec, dotProduct, mul_comm] using hr
      · intro s' _ hs'; exact Finset.sum_eq_zero fun u _ ↦ by
          rw [dite_eq_left rfl, ite_eq_right hs', mul_zero]
      · exact fun hs ↦ absurd (Finset.mem_univ s) hs
    · intro μ _ hμ; exact Finset.sum_eq_zero fun p _ ↦ by rw [dite_eq_right hμ, mul_zero]
    · exact fun hlam ↦ absurd (Finset.mem_univ lam) hlam
  have hinv := congr_arg ((cK.gramMatrix lam)⁻¹ *ᵥ ·) hvec
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hinv
  exact congr_fun hinv t

/-- `K`-basis `{ℰ_{s, t}^λ}` of `K ⊗[R] A` when `K ⊗[R] A` is semisimple. -/
noncomputable def orthoCellBasis (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) :
    Basis (Σ lam : Λ, M lam × M lam) K (K ⊗[R] A) :=
  let v : (Σ lam : Λ, M lam × M lam) → (K ⊗[R] A) :=
    fun p ↦ orthoCellElem c hτ K p.1 p.2.1 p.2.2
  have hli := orthoCellElem_linearIndependent K c hτ
  let bK := (baseChangeWeakCellularBasis c K).basis
  have : FiniteDimensional K (K ⊗[R] A) := Module.Finite.of_basis bK
  have hsp : ⊤ ≤ Submodule.span K (Set.range v) :=
    (Submodule.eq_top_of_finrank_eq
      ((finrank_span_eq_card hli).trans (Module.finrank_eq_card_basis bK).symm)).ge
  Module.Basis.mk hli hsp

@[simp]
theorem orthoCellBasis_apply (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (lam : Λ) (s t : M lam) :
    orthoCellBasis K c hτ ⟨lam, s, t⟩ = orthoCellElem c hτ K lam s t := by
  rw [orthoCellBasis, Module.Basis.mk_apply]

/-- Strict Graham–Lehrer orthogonal cellular basis `{ℰ_{s, t}^λ}` of `K ⊗[R] A` when
`K ⊗[R] A` is semisimple. -/
noncomputable def orthoCellularBasis (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) :
    TauCeti.CellularBasis K (K ⊗[R] A) M where
  basis := orthoCellBasis K c hτ
  antiInvolution := (baseChangeWeakCellularBasis c K).antiInvolution
  unop_antiInvolution_basis lam s t := by
    rw [orthoCellBasis_apply, orthoCellBasis_apply, unop_antiInvolution_orthoCellElem]
  exists_mul_basis a lam s :=
    ⟨fun x ↦ (baseChangeWeakCellularBasis c K).cellRep lam a x s, fun t ↦ by
      simp only [orthoCellBasis_apply]; rw [mul_orthoCellElem, sub_self]; exact zero_mem _⟩

@[simp]
theorem orthoCellularBasis_basis_apply (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (lam : Λ) (s t : M lam) :
    (orthoCellularBasis K c hτ).basis ⟨lam, s, t⟩ = orthoCellElem c hτ K lam s t :=
  orthoCellBasis_apply K c hτ lam s t

@[simp]
theorem orthoCellularBasis_antiInvolution (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) :
    (orthoCellularBasis K c hτ).antiInvolution =
      (baseChangeWeakCellularBasis c K).antiInvolution := by rfl

@[simp]
theorem orthoCellularBasis_cellRep (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (lam : Λ) :
    (orthoCellularBasis K c hτ).cellRep lam = (baseChangeWeakCellularBasis c K).cellRep lam := by
  refine AlgHom.ext fun a ↦ Matrix.ext fun u s ↦ ?_
  rw [TauCeti.CellularBasis.cellRep_apply, orthoCellularBasis_basis_apply, mul_orthoCellElem]
  have hsum : ∑ x : M lam, (baseChangeWeakCellularBasis c K).cellRep lam a x s •
      orthoCellElem c hτ K lam x s =
      ∑ x : M lam, (baseChangeWeakCellularBasis c K).cellRep lam a x s •
        (orthoCellularBasis K c hτ).basis ⟨lam, x, s⟩ :=
    Finset.sum_congr rfl fun x _ ↦ by rw [orthoCellularBasis_basis_apply]
  rw [hsum, map_sum, Finset.sum_apply']
  simp only [map_smul, Basis.repr_self, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply,
    Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq, and_true, true_and, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

@[simp]
theorem orthoCellularBasis_gramMatrix (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (lam : Λ) :
    (orthoCellularBasis K c hτ).gramMatrix lam =
      cellScalar (baseChangeWeakCellularBasis c K)
          (isSymmetricPerfTrace_baseChangeTrace c.basis hτ K) lam •
        (baseChangeWeakCellularBasis c K).gramMatrix lam := by
  ext t u
  let cK := baseChangeWeakCellularBasis c K
  let hτK := isSymmetricPerfTrace_baseChangeTrace c.basis hτ K
  have hgram := TauCeti.CellularBasis.basis_mul_basis_sub_mem
    (orthoCellularBasis K c hτ) lam t t u u
  have hkill := dualCellElem_mul_eq_zero_of_mem_lowerSpan cK hτK
    (cK.basis_mul_basis_sub_mem lam t t u u) t t
  rw [mul_sub, sub_eq_zero, mul_smul_comm] at hkill
  have hprod : (orthoCellularBasis K c hτ).basis ⟨lam, t, t⟩ *
      (orthoCellularBasis K c hτ).basis ⟨lam, u, u⟩ =
      (cK.gramMatrix lam t u * cellScalar cK hτK lam) •
        (orthoCellularBasis K c hτ).basis ⟨lam, t, u⟩ := by
    rw [orthoCellularBasis_basis_apply, orthoCellElem_eq_baseChange,
      orthoCellularBasis_basis_apply, orthoCellElem_eq_baseChange,
      orthoCellularBasis_basis_apply, orthoCellElem_eq_baseChange]
    calc (cK.basis ⟨lam, t, t⟩ * dualCellElem cK hτK lam t t * cK.basis ⟨lam, t, t⟩) *
          (cK.basis ⟨lam, u, u⟩ * dualCellElem cK hτK lam u u * cK.basis ⟨lam, u, u⟩)
        = (cK.basis ⟨lam, t, t⟩ * (dualCellElem cK hτK lam t t *
            (cK.basis ⟨lam, t, t⟩ * cK.basis ⟨lam, u, u⟩)) *
            dualCellElem cK hτK lam u u) * cK.basis ⟨lam, u, u⟩ := by simp only [mul_assoc]
      _ = cK.gramMatrix lam t u •
            ((cK.basis ⟨lam, t, t⟩ * dualCellElem cK hτK lam t t * cK.basis ⟨lam, t, u⟩ *
              dualCellElem cK hτK lam u u) * cK.basis ⟨lam, u, u⟩) := by
          rw [hkill]; simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
      _ = (cK.gramMatrix lam t u * cellScalar cK hτK lam) •
            (cK.basis ⟨lam, t, t⟩ * dualCellElem cK hτK lam t u * cK.basis ⟨lam, u, u⟩) := by
          rw [basis_mul_dualCellElem_mul_basis_mul_dualCellElem, ← cellScalar_eq_sum cK hτK u,
            smul_mul_assoc, smul_smul]
  rw [hprod, ← sub_smul] at hgram
  have hcoeff := (orthoCellularBasis K c hτ).mem_lowerSpan_iff.mp hgram ⟨lam, t, u⟩ (lt_irrefl lam)
  rw [map_smul, Basis.repr_self, Finsupp.smul_single, Finsupp.single_eq_same, smul_eq_mul,
    mul_one, sub_eq_zero] at hcoeff
  rw [← hcoeff, Matrix.smul_apply, smul_eq_mul, mul_comm]

/-- Weakened cellular basis view of `orthoCellularBasis K c hτ`. -/
noncomputable def orthoWeakCellularBasis (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) : WeakCellularBasis K (K ⊗[R] A) M :=
  WeakCellularBasis.ofCellularBasis (orthoCellularBasis K c hτ)

end SemisimpleFieldTensor

section TensorRightAndFractionRing

/-- Semisimplicity equivalence between `K ⊗[R] A` and `A ⊗[R] K`. -/
theorem isSemisimpleRing_tensorLeft_iff_tensorRight (K : Type*) [CommRing K] [Algebra R K] :
    IsSemisimpleRing (K ⊗[R] A) ↔ IsSemisimpleRing (A ⊗[R] K) :=
  ⟨fun _ ↦ (Algebra.TensorProduct.comm R K A).toRingEquiv.isSemisimpleRing,
   fun _ ↦ (Algebra.TensorProduct.comm R K A).symm.toRingEquiv.isSemisimpleRing⟩

/-- Orthogonal strict cellular basis on `K ⊗[R] A` assuming semisimplicity of `A ⊗[R] K`. -/
noncomputable def orthoCellularBasis_of_tensorRight (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (K : Type*) [Field K] [Algebra R K]
    [IsSemisimpleRing (A ⊗[R] K)] :
    TauCeti.CellularBasis K (K ⊗[R] A) M :=
  let : IsSemisimpleRing (K ⊗[R] A) :=
    (isSemisimpleRing_tensorLeft_iff_tensorRight K).mpr inferInstance
  orthoCellularBasis K c hτ

/-- Orthogonal strict cellular basis over `FractionRing R` for an integral domain `R` when
`FractionRing R ⊗[R] A` is semisimple. -/
noncomputable def orthoCellularBasis_fractionRing [IsDomain R] (c : WeakCellularBasis R A M)
    {τ : A →ₗ[R] R} (hτ : τ.IsSymmetricPerfTrace)
    [IsSemisimpleRing (FractionRing R ⊗[R] A)] :
    TauCeti.CellularBasis (FractionRing R) (FractionRing R ⊗[R] A) M :=
  orthoCellularBasis (FractionRing R) c hτ

end TensorRightAndFractionRing

end OrthogonalCellularBasis

end Papers.arxiv_0911_3524
