module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanbo Li, "Centers of symmetric cellular
   algebras", arXiv:0911.4576 (v1), https://arxiv.org/abs/0911.4576. Original paper copyright (c)
   2009 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_0911_4576.CenterDimension
public import PaperLib.RepresentationTheory.AlgebraRepresentation.SchurElement
public import Mathlib.RingTheory.Localization.FractionRing

import TauCeti.Algebra.Cellular.Matrix
import TauCeti.Algebra.Algebra.Frobenius.Matrix

/-!
# Semisimple Symmetric Cellular Algebras (Section 4)

Formalization of Section 4 of Yanbo Li, *Centers of symmetric cellular algebras*
(`arXiv:0911.4576v1`):

1. **Cell-module characters and Geck–Pfeiffer central character elements**: the character
   $\chi_{W(\mu)}(a) = \sum_{S \in M(\mu)} \rho_\mu(a)_{S, S}$, its cellular structure-constant
   expansion, and the identification $z_{W(\mu)} = x_\mu$
   (`centralCharElem_cellModule_eq_cellCenterElem`).
2. **Scalar extension to $K = \mathrm{Frac}(R)$, Proposition 4.2 (`\label{propc3}`), and
   Corollary 4.3**: preservation of $x_\mu$ under base change, Schur splitting of $A_K$,
   completeness and primitivity of $\{c_{W(\mu)}^{-1} (1 \otimes x_\mu) \mid \mu \in \Lambda\}$
   in $Z(A_K)$, the $K$-basis $\{1 \otimes x_\mu\}$ of $Z(A_K)$, faithful center intersection
   `includeRight_mem_center_iff`, and the integrality criterion
   $a_\mu c_{W(\mu)} |M(\mu)| \in R$ whenever $\sum_\nu a_\nu (1 \otimes x_\nu) \in 1 \otimes A$.
3. **Joint intended-domain witness**: complete instantiation on
   $(R, K, A) = (\mathbb{Z}, \mathbb{Q}, M_2(\mathbb{Z}))$.

## Main declarations

* `Papers.«arxiv-0911.4576».repTrace_cellModule_eq_sum_cellRep`,
  `Papers.«arxiv-0911.4576».repTrace_cellModule_basis_eq_sum_cellularStructConst`,
  `Papers.«arxiv-0911.4576».centralCharElem_cellModule_eq_cellCenterElem`.
* `Papers.«arxiv-0911.4576».cellCenterElem_baseChange`,
  `Papers.«arxiv-0911.4576».includeRight_cellCenterElem_mem_center`,
  `Papers.«arxiv-0911.4576».isSchurSplit_baseChange`.
* `Papers.«arxiv-0911.4576».sum_repTrace_mul_repTrace_dualBasis_eq_schurElem_mul_finrank`,
  `Papers.«arxiv-0911.4576».schurElem_ne_zero_iff_projective`,
  `Papers.«arxiv-0911.4576».geckPfeiffer_completeOrthogonalIdempotents`.
* `Papers.«arxiv-0911.4576».schurElem_cellModule_baseChange_ne_zero`,
  `Papers.«arxiv-0911.4576».inv_schurElem_smul_cellCenterElem_eq_primitiveCentralIdempotent`,
  `Papers.«arxiv-0911.4576».completeOrthogonalIdempotents_cellCenterElem`,
  `Papers.«arxiv-0911.4576».setOf_isBlockIdempotent_eq_range_cellCenterElem`,
  `Papers.«arxiv-0911.4576».injective_inv_schurElem_smul_cellCenterElem`,
  `Papers.«arxiv-0911.4576».cellCenterElemBaseChangeBasis`.
* `Papers.«arxiv-0911.4576».includeRight_mem_center_iff`,
  `Papers.«arxiv-0911.4576».cellCenterElem_baseChange_sq`,
  `Papers.«arxiv-0911.4576».integrality_of_sum_smul_cellCenterElem_mem`.
* `Papers.«arxiv-0911.4576».isSymmetrizingTrace_traceLinearMap_fin_two_int`,
  `Papers.«arxiv-0911.4576».isSemisimpleRing_rat_tensor_matrix_fin_two_int`,
  `Papers.«arxiv-0911.4576».semisimple_matrix_fin_two_int_witness`.

## Source correspondence

* `main.tex` (`arXiv:0911.4576v1`):
  * Section 4, representation trace (lines 621–633): reused from
    `PaperLib.RepresentationTheory.AlgebraRepresentation.RepresentationTrace`.
  * Section 4, Schur elements, character-sum formula, and projectivity criterion (lines
    634–641): `sum_repTrace_mul_repTrace_dualBasis_eq_schurElem_mul_finrank`,
    `schurElem_ne_zero_iff_projective` (recalled from
    `PaperLib.RepresentationTheory.AlgebraRepresentation.SchurElement`).
  * Section 4, Lemma 4.1 (`\label{lamgp}`, lines 642–648):
    `geckPfeiffer_completeOrthogonalIdempotents`.
  * Section 4, Proposition 4.2 (`\label{propc3}`, lines 650–681):
    `repTrace_cellModule_eq_sum_cellRep`,
    `repTrace_cellModule_basis_eq_sum_cellularStructConst`,
    `centralCharElem_cellModule_eq_cellCenterElem`, `cellCenterElem_baseChange`,
    `includeRight_cellCenterElem_mem_center`, `isSchurSplit_baseChange`,
    `schurElem_cellModule_baseChange_ne_zero`,
    `inv_schurElem_smul_cellCenterElem_eq_primitiveCentralIdempotent`,
    `completeOrthogonalIdempotents_cellCenterElem`,
    `setOf_isBlockIdempotent_eq_range_cellCenterElem`,
    `injective_inv_schurElem_smul_cellCenterElem`.
  * Section 4, Remark (lines 682–684): `cellCenterElemBaseChangeBasis`,
    `coe_cellCenterElemBaseChangeBasis_apply`.
  * Section 4, center intersection and Corollary 4.3 (lines 687–701):
    `includeRight_mem_center_iff`, `cellCenterElem_baseChange_sq`,
    `integrality_of_sum_smul_cellCenterElem_mem`.
-/

public section

namespace Papers.arxiv_0911_4576

open Module TauCeti
open scoped TensorProduct

/-! ### 1. Cell-Module Characters and Geck–Pfeiffer Central Character Identity -/

section CellModuleCharacter

variable {R A Λ : Type*} [CommRing R] [Ring A] [Algebra R A] [Preorder Λ]
  {M : Λ → Type*} [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)]

/-- Character formula for a cell module (`main.tex` lines 670–671):
$\chi_{W(\mu)}(a) = \sum_{S \in M(\mu)} \rho_\mu(a)_{S, S}$. -/
theorem repTrace_cellModule_eq_sum_cellRep (c : CellularBasis R A M) (μ : Λ) (a : A) :
    Algebra.repTrace R A (c.CellModule μ) a = ∑ S : M μ, c.cellRep μ a S S := by
  rw [Algebra.repTrace_apply, LinearMap.trace_eq_matrix_trace R (c.cellBasis μ), Matrix.trace]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Algebra.lsmul_apply, c.cellBasis_repr_apply,
    c.cellModuleEquiv_smul, c.cellModuleEquiv_cellBasis, Matrix.mulVec_single, MulOpposite.op_one,
    one_smul, Matrix.col_apply]

/-- Structure-constant formula for the character of $W(\mu)$ on cellular basis vectors
(`main.tex` lines 671–672): for any $T \in M(\mu)$,
$\chi_{W(\mu)}(C_{U,V}^\nu) = \sum_{S \in M(\mu)} r_{(U,V,\nu),(S,T,\mu),(S,T,\mu)}$. -/
theorem repTrace_cellModule_basis_eq_sum_cellularStructConst (c : CellularBasis R A M)
    (ν μ : Λ) (U V : M ν) (T : M μ) :
    Algebra.repTrace R A (c.CellModule μ) (c.basis ⟨ν, U, V⟩) =
      ∑ S : M μ, cellularStructConst c ν U V μ S T μ S T := by
  rw [repTrace_cellModule_eq_sum_cellRep]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [cellularStructConst_same_right, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- Identification of the Geck–Pfeiffer central character element $z_{W(\mu)}$ with the cellular
central element $x_\mu$ (`main.tex` lines 673–680). -/
theorem centralCharElem_cellModule_eq_cellCenterElem [Fintype Λ] (c : CellularBasis R A M)
    {τ : A →ₗ[R] R} (hτ : τ.IsSymmetrizingTrace) (μ : Λ) :
    hτ.centralCharElem c.basis (c.CellModule μ) = cellCenterElem c hτ μ := by
  by_cases hM : Nonempty (M μ)
  · obtain ⟨T⟩ := hM
    rw [hτ.centralCharElem_def, Fintype.sum_sigma, cellCenterElem_eq_sum c hτ μ T]
    simp_rw [Fintype.sum_prod_type, ← cellularDualBasis_def,
      repTrace_cellModule_basis_eq_sum_cellularStructConst c _ μ _ _ T, Finset.sum_smul]
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun S _ ↦
      (basis_mul_cellularDualBasis_eq_sum c hτ μ S T μ S T).symm
  · have hEmpty : IsEmpty (M μ) := not_nonempty_iff.mp hM
    have : Subsingleton (c.CellModule μ) :=
      Function.Injective.subsingleton (c.cellModuleEquiv μ).injective
    rw [hτ.centralCharElem_def, Algebra.repTrace_subsingleton, cellCenterElem_eq_zero_of_isEmpty]
    simp

end CellModuleCharacter

/-! ### 2. Scalar Extension, Proposition 4.2 (`\label{propc3}`), and Corollary 4.3 -/

section BaseChangeGeneral

variable {R K A Λ : Type*} [CommRing R] [Ring A] [Algebra R A] [CommRing K] [Algebra R K]
  [Preorder Λ] [Fintype Λ] {M : Λ → Type*} [∀ μ, Fintype (M μ)]

/-- Scalar extension of $x_\mu$ agrees with $1 \otimes x_\mu$ in $K \otimes_R A$. -/
theorem cellCenterElem_baseChange (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) (μ : Λ) :
    cellCenterElem (c.baseChange K) (hτ.baseChange K c.basis) μ =
      (1 : K) ⊗ₜ[R] cellCenterElem c hτ μ := by
  classical
  by_cases hM : Nonempty (M μ)
  · obtain ⟨T⟩ := hM
    rw [cellCenterElem_eq_sum (c.baseChange K) (hτ.baseChange K c.basis) μ T,
      cellCenterElem_eq_sum c hτ μ T, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [c.baseChange_basis_apply, cellularDualBasis_def, c.baseChange_basis,
      hτ.baseChange_dualBasis K c.basis ⟨μ, S, T⟩, ← cellularDualBasis_def,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  · have : IsEmpty (M μ) := not_nonempty_iff.mp hM
    simp

/-- For every $\mu \in \Lambda$, $1 \otimes x_\mu$ lies in the center $Z(K \otimes_R A)$. -/
theorem includeRight_cellCenterElem_mem_center (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) (μ : Λ) :
    (1 : K) ⊗ₜ[R] cellCenterElem c hτ μ ∈ Subalgebra.center K (K ⊗[R] A) := by
  rw [← cellCenterElem_baseChange c hτ μ]
  exact cellCenterElem_mem_center (c.baseChange K) (hτ.baseChange K c.basis) μ

end BaseChangeGeneral

section FractionRingCenter

variable {R K A Λ : Type*} [CommRing R] [Ring A] [Algebra R A]
  [Field K] [Algebra R K] [IsFractionRing R K] [Preorder Λ]
  {M : Λ → Type*} [∀ μ, Fintype (M μ)]

/-- When $K = \mathrm{Frac}(R)$, $Z(A) = A \cap Z(A_K)$ inside $A_K = K \otimes_R A$
(`main.tex` line 687). -/
theorem includeRight_mem_center_iff (c : CellularBasis R A M) (a : A) :
    (1 : K) ⊗ₜ[R] a ∈ Subalgebra.center K (K ⊗[R] A) ↔ a ∈ Subalgebra.center R A :=
  c.tmul_one_mem_center_iff (IsFractionRing.injective R K)

end FractionRingCenter

section BaseChangeSchurSplit

variable {R K A Λ : Type*} [CommRing R] [Ring A] [Algebra R A] [Field K] [Algebra R K]
  [PartialOrder Λ] [Finite Λ] {M : Λ → Type*} [∀ μ, Fintype (M μ)]

/-- Over any field $K$, the scalar extension $A_K = K \otimes_R A$ is Schur-split. -/
theorem isSchurSplit_baseChange (c : CellularBasis R A M) :
    Algebra.IsSchurSplit K (K ⊗[R] A) :=
  (c.baseChange K).isSchurSplit_of_finite

end BaseChangeSchurSplit

section SemisimpleFinite

variable {R K A Λ : Type*} [CommRing R] [Ring A] [Algebra R A] [Field K] [Algebra R K]
  [PartialOrder Λ] [Finite Λ] {M : Λ → Type*} [∀ μ, Fintype (M μ)]
  [∀ μ, DecidableEq (M μ)] [IsSemisimpleRing (K ⊗[R] A)]

private lemma pairwise_isEmpty_cellModule_linearEquiv [∀ μ, Nonempty (M μ)]
    (c : CellularBasis R A M) :
    Pairwise fun ν μ : Λ ↦
      IsEmpty ((c.baseChange K).CellModule ν ≃ₗ[K ⊗[R] A] (c.baseChange K).CellModule μ) :=
  fun _ _ hne ↦
    ⟨fun e ↦ hne ((c.baseChange K).nonempty_cellModule_linearEquiv_iff_of_isSemisimpleRing.mp ⟨e⟩)⟩

private lemma exists_cellModule_linearEquiv_of_isSimple (c : CellularBasis R A M)
    (I : Submodule (K ⊗[R] A) (K ⊗[R] A)) (_ : IsSimpleModule (K ⊗[R] A) I) :
    ∃ μ : Λ, Nonempty (I ≃ₗ[K ⊗[R] A] (c.baseChange K).CellModule μ) := by
  obtain ⟨μ, hμ, _⟩ :=
    (c.baseChange K).existsUnique_nonempty_cellModule_linearEquiv_of_isSemisimpleRing I
  exact ⟨μ, hμ⟩

end SemisimpleFinite

section Lemma41

/-- Schur element character-sum formula (`main.tex` lines 634–639, `\cite{GP}`): for a
finite-dimensional split simple $A$-module $V$ over a symmetric $K$-algebra $(A, \tau)$,
$\sum_i \chi_V(b_i)\chi_V(D_i) = c_V \dim_K V$. -/
theorem sum_repTrace_mul_repTrace_dualBasis_eq_schurElem_mul_finrank {ι : Type*} [Fintype ι]
    {K A : Type*} [Field K] [Ring A] [Algebra K A] {τ : A →ₗ[K] K} (hτ : τ.IsSymmetrizingTrace)
    (b : Module.Basis ι K A) {V : Type*} [AddCommGroup V] [Module K V] [Module A V]
    [IsScalarTower K A V] [FiniteDimensional K V] (hV : Module.IsSchurSplit K A V) :
    ∑ i : ι, Algebra.repTrace K A V (b i) * Algebra.repTrace K A V (hτ.dualBasis b i) =
      hτ.schurElem b hV * (Module.finrank K V : K) :=
  hτ.sum_repTrace_mul_repTrace_dualBasis_eq_schurElem_mul_finrank b hV

/-- Projectivity criterion for the Schur element (`main.tex` lines 639–641, `\cite{GP}`): for a
finite-dimensional split simple $A$-module $V$ over a symmetric $K$-algebra $(A, \tau)$,
$c_V \ne 0$ if and only if $V$ is projective as an $A$-module. -/
theorem schurElem_ne_zero_iff_projective {ι : Type*} [Fintype ι] {K A : Type*} [Field K]
    [Ring A] [Algebra K A] {τ : A →ₗ[K] K} (hτ : τ.IsSymmetrizingTrace)
    (b : Module.Basis ι K A) {V : Type*} [AddCommGroup V] [Module K V] [Module A V]
    [IsScalarTower K A V] [FiniteDimensional K V] (hV : Module.IsSchurSplit K A V) :
    hτ.schurElem b hV ≠ 0 ↔ Module.Projective A V :=
  hτ.schurElem_ne_zero_iff_projective b hV

/-- **Lemma 4.1 (`\label{lamgp}`, `\cite{GP}` 7.2.7)**: For a complete family of pairwise
non-isomorphic Schur-split simple modules $\{V_j\}$ of a semisimple symmetric $K$-algebra $A$,
the scaled central character elements $\{c_{V_j}^{-1} \sum_i \chi_{V_j}(b_i) D_i\}$ form a
complete set of orthogonal primitive central idempotents of $A$. -/
theorem geckPfeiffer_completeOrthogonalIdempotents {ι κ : Type*} [Fintype ι] [Fintype κ]
    {K A : Type*} [Field K] [Ring A] [Algebra K A] [IsSemisimpleRing A]
    {τ : A →ₗ[K] K} (hτ : τ.IsSymmetrizingTrace) (b : Module.Basis ι K A) {V : κ → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)] [∀ j, Module A (V j)]
    [∀ j, IsScalarTower K A (V j)] (hVj : ∀ j : κ, Module.IsSchurSplit K A (V j))
    (hPairwise : Pairwise fun i j : κ ↦ IsEmpty (V i ≃ₗ[A] V j))
    (hCover : ∀ (I : Submodule A A), IsSimpleModule A I → ∃ j : κ, Nonempty (I ≃ₗ[A] V j)) :
    CompleteOrthogonalIdempotents (fun j : κ ↦ hτ.primitiveCentralIdempotent b (hVj j)) ∧
      {x : A | Ring.IsBlockIdempotent x} =
        Set.range (fun j : κ ↦ hτ.primitiveCentralIdempotent b (hVj j)) :=
  ⟨hτ.completeOrthogonalIdempotents_primitiveCentralIdempotent b hVj hPairwise hCover,
    hτ.setOf_isBlockIdempotent_eq_range_primitiveCentralIdempotent b hVj hPairwise hCover⟩

end Lemma41

section SemisimpleCase

variable {R K A Λ : Type*} [CommRing R] [Ring A] [Algebra R A] [Field K] [Algebra R K]
  [PartialOrder Λ] [Fintype Λ] {M : Λ → Type*} [∀ μ, Fintype (M μ)]
  [∀ μ, DecidableEq (M μ)] [IsSemisimpleRing (K ⊗[R] A)] [∀ μ, Nonempty (M μ)]

/-- In the semisimple case, every cell module $W_K(\mu)$ over $A_K$ has nonzero Schur element
$c_{W_K(\mu)} \ne 0$. -/
theorem schurElem_cellModule_baseChange_ne_zero (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) (μ : Λ) :
    (hτ.baseChange K c.basis).schurElem (c.baseChange K).basis
      ((c.baseChange K).isSchurSplit_cellModule_of_isSemisimpleRing μ) ≠ 0 :=
  (hτ.baseChange K c.basis).schurElem_ne_zero_of_isSemisimpleRing (c.baseChange K).basis
    ((c.baseChange K).isSchurSplit_cellModule_of_isSemisimpleRing μ)

/-- Identification of $c_{W_K(\mu)}^{-1} (1 \otimes x_\mu)$ with the Geck–Pfeiffer primitive
central idempotent attached to $W_K(\mu)$. -/
theorem inv_schurElem_smul_cellCenterElem_eq_primitiveCentralIdempotent
    (c : CellularBasis R A M) {τ : A →ₗ[R] R} (hτ : τ.IsSymmetrizingTrace) (μ : Λ) :
    ((hτ.baseChange K c.basis).schurElem (c.baseChange K).basis
      ((c.baseChange K).isSchurSplit_cellModule_of_isSemisimpleRing μ))⁻¹ •
        ((1 : K) ⊗ₜ[R] cellCenterElem c hτ μ) =
      (hτ.baseChange K c.basis).primitiveCentralIdempotent (c.baseChange K).basis
        ((c.baseChange K).isSchurSplit_cellModule_of_isSemisimpleRing μ) := by
  rw [← cellCenterElem_baseChange c hτ μ,
    ← centralCharElem_cellModule_eq_cellCenterElem (c.baseChange K) (hτ.baseChange K c.basis) μ,
    LinearMap.IsSymmetrizingTrace.primitiveCentralIdempotent_def]

/-- **Proposition 4.2 (`\label{propc3}`)**: If $A_K$ is semisimple, then
$\{c_{W_K(\mu)}^{-1} (1 \otimes x_\mu) \mid \mu \in \Lambda\}$ is a complete system of orthogonal
idempotents in $A_K$. -/
theorem completeOrthogonalIdempotents_cellCenterElem (c : CellularBasis R A M)
    {τ : A →ₗ[R] R} (hτ : τ.IsSymmetrizingTrace) :
    CompleteOrthogonalIdempotents fun μ : Λ ↦
      ((hτ.baseChange K c.basis).schurElem (c.baseChange K).basis
        ((c.baseChange K).isSchurSplit_cellModule_of_isSemisimpleRing μ))⁻¹ •
          ((1 : K) ⊗ₜ[R] cellCenterElem c hτ μ) := by
  simp_rw [inv_schurElem_smul_cellCenterElem_eq_primitiveCentralIdempotent]
  exact (hτ.baseChange K c.basis).completeOrthogonalIdempotents_primitiveCentralIdempotent
    (c.baseChange K).basis
    (fun μ ↦ (c.baseChange K).isSchurSplit_cellModule_of_isSemisimpleRing μ)
    (pairwise_isEmpty_cellModule_linearEquiv c)
    (exists_cellModule_linearEquiv_of_isSimple c)

/-- **Proposition 4.2 (`\label{propc3}`, block idempotents)**: If $A_K$ is semisimple, the set of
all central idempotents primitive in $Z(A_K)$ equals
$\{c_{W_K(\mu)}^{-1} (1 \otimes x_\mu) \mid \mu \in \Lambda\}$. -/
theorem setOf_isBlockIdempotent_eq_range_cellCenterElem (c : CellularBasis R A M)
    {τ : A →ₗ[R] R} (hτ : τ.IsSymmetrizingTrace) :
    {x : K ⊗[R] A | Ring.IsBlockIdempotent x} = Set.range fun μ : Λ ↦
      ((hτ.baseChange K c.basis).schurElem (c.baseChange K).basis
        ((c.baseChange K).isSchurSplit_cellModule_of_isSemisimpleRing μ))⁻¹ •
          ((1 : K) ⊗ₜ[R] cellCenterElem c hτ μ) := by
  simp_rw [inv_schurElem_smul_cellCenterElem_eq_primitiveCentralIdempotent]
  exact (hτ.baseChange K c.basis).setOf_isBlockIdempotent_eq_range_primitiveCentralIdempotent
    (c.baseChange K).basis
    (fun μ ↦ (c.baseChange K).isSchurSplit_cellModule_of_isSemisimpleRing μ)
    (pairwise_isEmpty_cellModule_linearEquiv c)
    (exists_cellModule_linearEquiv_of_isSimple c)

/-- Distinct cells $\mu \ne \nu$ produce distinct primitive central idempotents
$c_{W_K(\mu)}^{-1} (1 \otimes x_\mu)$. -/
theorem injective_inv_schurElem_smul_cellCenterElem (c : CellularBasis R A M)
    {τ : A →ₗ[R] R} (hτ : τ.IsSymmetrizingTrace) :
    Function.Injective fun μ : Λ ↦
      ((hτ.baseChange K c.basis).schurElem (c.baseChange K).basis
        ((c.baseChange K).isSchurSplit_cellModule_of_isSemisimpleRing μ))⁻¹ •
          ((1 : K) ⊗ₜ[R] cellCenterElem c hτ μ) := by
  intro μ ν heq
  by_contra hne
  have hcomp := completeOrthogonalIdempotents_cellCenterElem (K := K) c hτ
  have hidem := (hcomp.idem μ).eq
  have hortho := hcomp.ortho hne
  dsimp only at heq hortho
  rw [← heq, hidem, inv_schurElem_smul_cellCenterElem_eq_primitiveCentralIdempotent] at hortho
  exact (hτ.baseChange K c.basis).primitiveCentralIdempotent_ne_zero (c.baseChange K).basis
    ((c.baseChange K).isSchurSplit_cellModule_of_isSemisimpleRing μ) hortho

/-- **Remark (`main.tex` lines 682–684)**: When $A_K$ is semisimple, $\{1 \otimes x_\mu \mid \mu
\in \Lambda\}$ forms a $K$-basis of the center $Z(A_K)$. -/
noncomputable def cellCenterElemBaseChangeBasis (c : CellularBasis R A M)
    {τ : A →ₗ[R] R} (hτ : τ.IsSymmetrizingTrace) :
    Module.Basis Λ K (Subalgebra.center K (K ⊗[R] A)) :=
  (hτ.baseChange K c.basis).centralCharElemBasis (c.baseChange K).basis
    (fun μ ↦ (c.baseChange K).isSchurSplit_cellModule_of_isSemisimpleRing μ)
    (pairwise_isEmpty_cellModule_linearEquiv c)
    (exists_cellModule_linearEquiv_of_isSimple c)

/-- Coercion of `cellCenterElemBaseChangeBasis` to $A_K = K \otimes_R A$ equals
$1 \otimes x_\mu$. -/
@[simp]
theorem coe_cellCenterElemBaseChangeBasis_apply (c : CellularBasis R A M)
    {τ : A →ₗ[R] R} (hτ : τ.IsSymmetrizingTrace) (μ : Λ) :
    (cellCenterElemBaseChangeBasis (K := K) c hτ μ : K ⊗[R] A) =
      (1 : K) ⊗ₜ[R] cellCenterElem c hτ μ := by
  rw [cellCenterElemBaseChangeBasis,
    LinearMap.IsSymmetrizingTrace.coe_centralCharElemBasis_apply,
    centralCharElem_cellModule_eq_cellCenterElem, cellCenterElem_baseChange]

/-- Idempotent scaling equation for $1 \otimes x_\mu$ (`main.tex` line 697):
$(1 \otimes x_\mu)^2 = c_{W_K(\mu)} (1 \otimes x_\mu)$. -/
theorem cellCenterElem_baseChange_sq (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) (μ : Λ) :
    ((1 : K) ⊗ₜ[R] cellCenterElem c hτ μ) * ((1 : K) ⊗ₜ[R] cellCenterElem c hτ μ) =
      ((hτ.baseChange K c.basis).schurElem (c.baseChange K).basis
        ((c.baseChange K).isSchurSplit_cellModule_of_isSemisimpleRing μ)) •
          ((1 : K) ⊗ₜ[R] cellCenterElem c hτ μ) := by
  set hτK := hτ.baseChange K c.basis
  set cK := c.baseChange K
  set s := hτK.schurElem cK.basis (cK.isSchurSplit_cellModule_of_isSemisimpleRing μ)
  set x := (1 : K) ⊗ₜ[R] cellCenterElem c hτ μ
  have hs : s ≠ 0 := schurElem_cellModule_baseChange_ne_zero (K := K) c hτ μ
  have hidem : (s⁻¹ • x) * (s⁻¹ • x) = s⁻¹ • x := by
    rw [inv_schurElem_smul_cellCenterElem_eq_primitiveCentralIdempotent]
    exact (hτK.isIdempotentElem_primitiveCentralIdempotent cK.basis
      (cK.isSchurSplit_cellModule_of_isSemisimpleRing μ)).eq
  calc
    x * x = (s * s) • ((s⁻¹ * s⁻¹) • (x * x)) := by
      rw [smul_smul, show (s * s) * (s⁻¹ * s⁻¹) = 1 from by field_simp, one_smul]
    _ = (s * s) • ((s⁻¹ • x) * (s⁻¹ • x)) := by
      rw [smul_mul_smul_comm]
    _ = (s * s) • (s⁻¹ • x) := by rw [hidem]
    _ = s • x := by
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ hs, mul_one]

/-- **Corollary 4.3 (`main.tex` lines 690–701)**: If $a_0 \in A$ has expansion
$1 \otimes a_0 = \sum_{\nu \in \Lambda} a_\nu (1 \otimes x_\nu)$ in $A_K$ with $a_\nu \in K$,
then for every $\mu \in \Lambda$, $a_\mu c_{W_K(\mu)} |M(\mu)|$ lies in the image of $R$ in
$K$. -/
theorem integrality_of_sum_smul_cellCenterElem_mem (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) (a_coeff : Λ → K) (a₀ : A)
    (ha : (1 : K) ⊗ₜ[R] a₀ = ∑ ν : Λ, a_coeff ν • ((1 : K) ⊗ₜ[R] cellCenterElem c hτ ν))
    (μ : Λ) :
    a_coeff μ *
      ((hτ.baseChange K c.basis).schurElem (c.baseChange K).basis
        ((c.baseChange K).isSchurSplit_cellModule_of_isSemisimpleRing μ)) *
      (Fintype.card (M μ) : K) ∈ Set.range (algebraMap R K) := by
  have hmul := congrArg (· * ((1 : K) ⊗ₜ[R] cellCenterElem c hτ μ)) ha
  have hL : ((1 : K) ⊗ₜ[R] a₀) * ((1 : K) ⊗ₜ[R] cellCenterElem c hτ μ) =
      (1 : K) ⊗ₜ[R] (a₀ * cellCenterElem c hτ μ) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have hR : (∑ ν : Λ, a_coeff ν • ((1 : K) ⊗ₜ[R] cellCenterElem c hτ ν)) *
      ((1 : K) ⊗ₜ[R] cellCenterElem c hτ μ) =
      (a_coeff μ * ((hτ.baseChange K c.basis).schurElem (c.baseChange K).basis
        ((c.baseChange K).isSchurSplit_cellModule_of_isSemisimpleRing μ))) •
          ((1 : K) ⊗ₜ[R] cellCenterElem c hτ μ) := by
    rw [Finset.sum_mul, Finset.sum_eq_single μ]
    · rw [smul_mul_assoc, cellCenterElem_baseChange_sq, smul_smul]
    · intro ν _ hνμ
      rw [smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        cellCenterElem_mul_cellCenterElem_eq_zero_of_ne c hτ hνμ, TensorProduct.tmul_zero,
        smul_zero]
    · intro hμ
      exact absurd (Finset.mem_univ μ) hμ
  rw [hL, hR] at hmul
  have hτmul := congrArg (Module.Dual.baseChange K τ) hmul
  rw [Module.Dual.baseChange_apply_tmul, Algebra.smul_def, mul_one, map_smul, smul_eq_mul,
    Module.Dual.baseChange_apply_tmul, Algebra.smul_def, mul_one, apply_trace_cellCenterElem,
    map_natCast] at hτmul
  exact ⟨τ (a₀ * cellCenterElem c hτ μ), hτmul⟩

end SemisimpleCase

/-! ### 3. Joint Non-Vacuity Witness on $(R, K, A) = (\mathbb{Z}, \mathbb{Q}, M_2(\mathbb{Z}))$ -/

section Witness

/-- Over $\mathbb{Z}$, the matrix trace `Matrix.traceLinearMap (Fin 2) ℤ ℤ` is a symmetrizing
trace on $M_2(\mathbb{Z})$. -/
theorem isSymmetrizingTrace_traceLinearMap_fin_two_int :
    (Matrix.traceLinearMap (Fin 2) ℤ ℤ).IsSymmetrizingTrace := by
  let τ : Matrix (Fin 2) (Fin 2) ℤ →ₗ[ℤ] ℤ := Matrix.traceLinearMap (Fin 2) ℤ ℤ
  have hcomm : ∀ a b : Matrix (Fin 2) (Fin 2) ℤ, τ (a * b) = τ (b * a) :=
    (Matrix.isSymmetricFrobeniusFunctional_traceLinearMap (Fin 2) (k := ℤ)).apply_mul_comm
  let e : Matrix (Fin 2) (Fin 2) ℤ ≃ₗ[ℤ] Module.Dual ℤ (Matrix (Fin 2) (Fin 2) ℤ) :=
    { toFun := (LinearMap.mul ℤ (Matrix (Fin 2) (Fin 2) ℤ)).compr₂ τ
      invFun := fun f ↦ Matrix.of fun i j ↦ f (Matrix.single j i 1)
      left_inv := fun X ↦ by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [τ, Matrix.traceLinearMap_apply, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply,
            Matrix.single_apply]
      right_inv := fun f ↦ LinearMap.ext fun Y ↦ by
        have hY : Y = ∑ i : Fin 2, ∑ j : Fin 2, Y i j • Matrix.single i j (1 : ℤ) := by
          ext r s
          fin_cases r <;> fin_cases s <;>
            simp [Fin.sum_univ_two, Matrix.add_apply]
        conv_lhs => rw [hY]
        conv_rhs => rw [hY]
        simp only [map_sum, map_smul, LinearMap.compr₂_apply, LinearMap.mul_apply', smul_eq_mul]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1
        fin_cases i <;> fin_cases j <;>
          simp [τ, Matrix.traceLinearMap_apply, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply,
            Matrix.single_apply]
      map_add' := map_add _
      map_smul' := map_smul _ }
  have hflip : ((LinearMap.mul ℤ (Matrix (Fin 2) (Fin 2) ℤ)).compr₂ τ).flip = e.toLinearMap := by
    ext a b
    exact hcomm b a
  exact LinearMap.isSymmetrizingTrace_iff.mpr ⟨hcomm, ⟨e.bijective, hflip ▸ e.bijective⟩⟩

private noncomputable def ratTensorMatrixFinTwoEquiv :
    ℚ ⊗[ℤ] Matrix (Fin 2) (Fin 2) ℤ ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
  let g : Matrix (Fin 2) (Fin 2) ℤ →ₐ[ℤ] Matrix (Fin 2) (Fin 2) ℚ :=
    { toFun := fun M ↦ M.map (algebraMap ℤ ℚ)
      map_one' := by ext i j; simp [Matrix.one_apply]
      map_mul' := fun A B ↦ by ext i j; simp [Matrix.mul_apply]
      map_zero' := by ext i j; simp
      map_add' := fun A B ↦ by ext i j; simp
      commutes' := fun r ↦ by
        ext i j
        simp only [Matrix.map_apply, Matrix.algebraMap_matrix_apply]
        split_ifs <;> simp }
  let fwd : ℚ ⊗[ℤ] Matrix (Fin 2) (Fin 2) ℤ →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
    Algebra.TensorProduct.lift (Algebra.ofId ℚ (Matrix (Fin 2) (Fin 2) ℚ)) g
      fun s _ ↦ by simpa only [Algebra.ofId_apply] using Algebra.commute_algebraMap_left s _
  { fwd with
    invFun := fun M ↦ ∑ i : Fin 2, ∑ j : Fin 2, M i j ⊗ₜ[ℤ] Matrix.single i j (1 : ℤ)
    left_inv := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul q M =>
        have hfwd : fwd (q ⊗ₜ[ℤ] M) = q • M.map (algebraMap ℤ ℚ) := by
          dsimp only [fwd]
          rw [Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply,
            Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
          rfl
        change (∑ i : Fin 2, ∑ j : Fin 2, (fwd (q ⊗ₜ[ℤ] M) i j) ⊗ₜ[ℤ]
          Matrix.single i j (1 : ℤ)) = q ⊗ₜ[ℤ] M
        rw [hfwd]
        have hM : M = ∑ i : Fin 2, ∑ j : Fin 2, M i j • Matrix.single i j (1 : ℤ) := by
          ext r s
          fin_cases r <;> fin_cases s <;>
            simp [Fin.sum_univ_two, Matrix.add_apply]
        have hqM : ∀ i j : Fin 2,
            ((q • M.map (algebraMap ℤ ℚ)) i j) ⊗ₜ[ℤ] Matrix.single i j (1 : ℤ) =
              q ⊗ₜ[ℤ] (M i j • Matrix.single i j (1 : ℤ)) := fun i j ↦ by
          rw [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, mul_comm,
            show algebraMap ℤ ℚ (M i j) = (M i j : ℚ) from rfl, ← zsmul_eq_mul,
            TensorProduct.smul_tmul]
        simp_rw [hqM, ← TensorProduct.tmul_sum, ← hM]
      | add x y hx hy =>
        change (∑ i : Fin 2, ∑ j : Fin 2, (fwd (x + y) i j) ⊗ₜ[ℤ]
          Matrix.single i j (1 : ℤ)) = x + y
        rw [map_add]
        simp only [Matrix.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
        exact congrArg₂ (· + ·) hx hy
    right_inv := fun M ↦ by
      change fwd (∑ i : Fin 2, ∑ j : Fin 2, M i j ⊗ₜ[ℤ] Matrix.single i j (1 : ℤ)) = M
      simp only [map_sum]
      ext r s
      fin_cases r <;> fin_cases s <;>
        simp [fwd, g, Fin.sum_univ_two, Algebra.algebraMap_eq_smul_one, Matrix.add_apply] }

/-- Over $\mathbb{Q}$, the scalar extension $\mathbb{Q} \otimes_{\mathbb{Z}} M_2(\mathbb{Z})$ is
semisimple. -/
theorem isSemisimpleRing_rat_tensor_matrix_fin_two_int :
    IsSemisimpleRing (ℚ ⊗[ℤ] Matrix (Fin 2) (Fin 2) ℤ) :=
  ratTensorMatrixFinTwoEquiv.symm.toRingEquiv.isSemisimpleRing

/-- Joint non-vacuity witness instantiating Proposition 4.2, the central-element basis, and
Corollary 4.3 simultaneously on $(R, K, A) = (\mathbb{Z}, \mathbb{Q}, M_2(\mathbb{Z}))$. -/
theorem semisimple_matrix_fin_two_int_witness :
    let c := TauCeti.CellularBasis.matrix ℤ (Fin 2)
    let hτ := isSymmetrizingTrace_traceLinearMap_fin_two_int
    let _ : IsSemisimpleRing (ℚ ⊗[ℤ] Matrix (Fin 2) (Fin 2) ℤ) :=
      isSemisimpleRing_rat_tensor_matrix_fin_two_int
    let schur := fun μ : Unit ↦
      (hτ.baseChange ℚ c.basis).schurElem (c.baseChange ℚ).basis
        ((c.baseChange ℚ).isSchurSplit_cellModule_of_isSemisimpleRing μ)
    Nontrivial (Matrix (Fin 2) (Fin 2) ℤ) ∧
      CompleteOrthogonalIdempotents
        (fun μ : Unit ↦ (schur μ)⁻¹ • ((1 : ℚ) ⊗ₜ[ℤ] cellCenterElem c hτ μ)) ∧
      {x : ℚ ⊗[ℤ] Matrix (Fin 2) (Fin 2) ℤ | Ring.IsBlockIdempotent x} =
        Set.range (fun μ : Unit ↦ (schur μ)⁻¹ • ((1 : ℚ) ⊗ₜ[ℤ] cellCenterElem c hτ μ)) ∧
      ((cellCenterElemBaseChangeBasis (K := ℚ) c hτ () : ℚ ⊗[ℤ] Matrix (Fin 2) (Fin 2) ℤ) =
        (1 : ℚ) ⊗ₜ[ℤ] cellCenterElem c hτ ()) ∧
      ((1 : ℚ) * schur () * (Fintype.card (Fin 2) : ℚ) ∈ Set.range (algebraMap ℤ ℚ)) := by
  let c := TauCeti.CellularBasis.matrix ℤ (Fin 2)
  let hτ := isSymmetrizingTrace_traceLinearMap_fin_two_int
  let _ : IsSemisimpleRing (ℚ ⊗[ℤ] Matrix (Fin 2) (Fin 2) ℤ) :=
    isSemisimpleRing_rat_tensor_matrix_fin_two_int
  have hx : cellCenterElem c hτ () = (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    rw [cellCenterElem_eq_sum c hτ () 0]
    have hdual : ∀ s : Fin 2, cellularDualBasis c hτ ⟨(), s, 0⟩ = Matrix.single 0 s 1 := fun s ↦ by
      rw [cellularDualBasis_def]
      refine (congrFun (hτ.eq_dualBasis_of_apply_mul c.basis
        (D := fun ⟨(), p, q⟩ ↦ Matrix.single q p (1 : ℤ)) fun ⟨(), u, v⟩ ⟨(), p, q⟩ ↦ ?_)
        ⟨(), s, 0⟩).symm
      rw [TauCeti.CellularBasis.matrix_basis]
      fin_cases u <;> fin_cases v <;> fin_cases p <;> fin_cases q <;>
        simp [Matrix.traceLinearMap_apply, Matrix.trace]
    have hterm : ∀ s : Fin 2,
        c.basis ⟨(), s, 0⟩ * cellularDualBasis c hτ ⟨(), s, 0⟩ =
          Matrix.single s 0 (1 : ℤ) * Matrix.single 0 s 1 := fun s ↦ by
      rw [TauCeti.CellularBasis.matrix_basis, hdual s]
    simp_rw [hterm]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_two]
  have ha : (1 : ℚ) ⊗ₜ[ℤ] (1 : Matrix (Fin 2) (Fin 2) ℤ) =
      ∑ ν : Unit, (1 : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] cellCenterElem c hτ ν) := by
    rw [Fintype.sum_unique, one_smul, hx]
  exact ⟨inferInstance,
    completeOrthogonalIdempotents_cellCenterElem (K := ℚ) c hτ,
    setOf_isBlockIdempotent_eq_range_cellCenterElem (K := ℚ) c hτ,
    coe_cellCenterElemBaseChangeBasis_apply (K := ℚ) c hτ (),
    integrality_of_sum_smul_cellCenterElem_mem (K := ℚ) c hτ (fun _ ↦ 1) 1 ha ()⟩

end Witness

end Papers.arxiv_0911_4576
