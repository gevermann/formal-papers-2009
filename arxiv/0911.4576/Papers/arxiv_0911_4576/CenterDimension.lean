module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanbo Li, "Centers of symmetric cellular
   algebras", arXiv:0911.4576 (v1), https://arxiv.org/abs/0911.4576. Original paper copyright (c)
   2009 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_0911_4576.CenterIdeal
public import PaperLib.Algebra.Cellular.SimpleClassification

/-!
# Trace Independence, Dimension Lower Bounds, and Orthogonality of $x_\lambda$

Formalization of Section 3 (Theorems 3.2(2)–(3), Theorems 3.3(2)–(3), and Proposition 3.4) of
Yanbo Li, *Centers of symmetric cellular algebras* (`arXiv:0911.4576v1`):

1. **Theorem 3.2(2) and Theorem 3.3(2)**: $L(A)$ and $L(A)'$ are independent of the choice of
   symmetrizing trace $\tau$.
2. **Theorem 3.2(3) and Theorem 3.3(3)**: Over a field $K$ and a finite cell poset $\Lambda$,
   the generators $\{x_\mu \mid \Phi_\mu \ne 0\}$ and $\{x_\mu' \mid \Phi_\mu \ne 0\}$ are
   $K$-linearly independent, so $\dim_K L(A)$ and $\dim_K L(A)'$ are at least the number of
   isomorphism classes of simple $A$-modules.
3. **Proposition 3.4**: $x_\lambda x_\mu = 0$ and $x_\lambda' x_\mu' = 0$ whenever
   $\lambda \ne \mu$.

## Main declarations

* `Papers.«arxiv-0911.4576».cellCenterSubmodule_eq_of_isSymmetrizingTrace`,
  `Papers.«arxiv-0911.4576».cellCenterIdeal_eq_of_isSymmetrizingTrace`: Theorem 3.2(2).
* `Papers.«arxiv-0911.4576».linearIndependent_cellCenterElem_nonzero_cellForm`,
  `Papers.«arxiv-0911.4576».finrank_cellCenterSubmodule_ge`: Theorem 3.2(3).
* `Papers.«arxiv-0911.4576».dualCellCenterSubmodule_eq_of_isSymmetrizingTrace`,
  `Papers.«arxiv-0911.4576».dualCellCenterIdeal_eq_of_isSymmetrizingTrace`: Theorem 3.3(2).
* `Papers.«arxiv-0911.4576».linearIndependent_dualCellCenterElem_nonzero_cellForm`,
  `Papers.«arxiv-0911.4576».finrank_dualCellCenterSubmodule_ge`: Theorem 3.3(3).
* `Papers.«arxiv-0911.4576».cellCenterElem_mul_cellCenterElem_eq_zero_of_ne`,
  `Papers.«arxiv-0911.4576».dualCellCenterElem_mul_dualCellCenterElem_eq_zero_of_ne`:
  Proposition 3.4.

## Source correspondence

* `main.tex` (`arXiv:0911.4576v1`):
  * Section 3, Theorem 3.2(2) (lines 425–450): `cellCenterElem_eq_smul_of_isSymmetrizingTrace`,
    `cellCenterSubmodule_eq_of_isSymmetrizingTrace`.
  * Section 3, Theorem 3.2(3) (lines 452–473):
    `linearIndependent_cellCenterElem_nonzero_cellForm`, `finrank_cellCenterSubmodule_ge`.
  * Section 3, Theorem 3.3(2)–(3) (lines 474–491):
    `dualCellCenterSubmodule_eq_of_isSymmetrizingTrace`,
    `linearIndependent_dualCellCenterElem_nonzero_cellForm`, `finrank_dualCellCenterSubmodule_ge`.
  * Section 3, Proposition 3.4 (lines 593–608):
    `cellCenterElem_mul_cellCenterElem_eq_zero_of_ne`,
    `dualCellCenterElem_mul_dualCellCenterElem_eq_zero_of_ne`.
-/

public section

namespace Papers.arxiv_0911_4576

open Module Submodule TauCeti

/-! ### 1. Independence of Symmetrizing Trace (Theorem 3.2(2) and Theorem 3.3(2)) -/

section TraceIndependence

variable {R A Λ : Type*} [CommRing R] [Ring A] [Algebra R A] [Preorder Λ] [Fintype Λ]
  {M : Λ → Type*} [∀ μ, Fintype (M μ)]

/-- Under a change of symmetrizing trace $\tau \mapsto \tau'$, the generator $x_\mu(\tau')$ scales
by $\tau(C_{S,T}^\mu d_{S,T}^\mu)$ (independent of $S \in M(\mu)$). -/
theorem cellCenterElem_eq_smul_of_isSymmetrizingTrace (c : CellularBasis R A M)
    {τ τ' : A →ₗ[R] R} (hτ : τ.IsSymmetrizingTrace) (hτ' : τ'.IsSymmetrizingTrace)
    (μ : Λ) (S T : M μ) :
    cellCenterElem c hτ' μ =
      τ (c.basis ⟨μ, S, T⟩ * cellularDualBasis c hτ' ⟨μ, S, T⟩) • cellCenterElem c hτ μ := by
  classical
  let z : A := (((hτ.twistCenterUnit hτ')⁻¹ : (Subalgebra.center R A)ˣ) : A)
  have hz_mem : z ∈ Subalgebra.center R A :=
    ((hτ.twistCenterUnit hτ')⁻¹ : (Subalgebra.center R A)ˣ).1.2
  have hd : ∀ X : M μ, cellularDualBasis c hτ' ⟨μ, X, T⟩ =
      z * cellularDualBasis c hτ ⟨μ, X, T⟩ := fun X ↦ by
    rw [cellularDualBasis_def, cellularDualBasis_def]
    exact hτ.dualBasis_eq_inv_twistCenterUnit_mul hτ' c.basis ⟨μ, X, T⟩
  have hτ_eq : τ (c.basis ⟨μ, S, T⟩ * cellularDualBasis c hτ' ⟨μ, S, T⟩) =
      c.cellRep μ (c.antiInvolution z).unop T T := by
    rw [hd S, cellularDualBasis_def, ← mul_assoc, hτ.apply_mul_dualBasis,
      repr_basis_mul_apply_self]
  rw [hτ_eq, ← center_mul_cellCenterElem_eq_smul c hτ hz_mem μ T,
    cellCenterElem_eq_sum c hτ' μ T, cellCenterElem_eq_sum c hτ μ T, Finset.mul_sum]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rw [hd X, ← mul_assoc, Subalgebra.mem_center_iff.mp hz_mem (c.basis ⟨μ, X, T⟩), mul_assoc]

/-- **Theorem 3.2(2)**: The cellular central submodule $L(A)$ is independent of the choice of
symmetrizing trace $\tau$. -/
theorem cellCenterSubmodule_eq_of_isSymmetrizingTrace (c : CellularBasis R A M)
    {τ τ' : A →ₗ[R] R} (hτ : τ.IsSymmetrizingTrace) (hτ' : τ'.IsSymmetrizingTrace) :
    cellCenterSubmodule c hτ = cellCenterSubmodule c hτ' := by
  have hle : ∀ {σ σ' : A →ₗ[R] R} (hσ : σ.IsSymmetrizingTrace) (hσ' : σ'.IsSymmetrizingTrace),
      cellCenterSubmodule c hσ' ≤ cellCenterSubmodule c hσ := fun hσ hσ' ↦ by
    rw [cellCenterSubmodule_def, Submodule.span_le]
    rintro x ⟨μ, rfl⟩
    by_cases hM : Nonempty (M μ)
    · obtain ⟨S⟩ := hM
      rw [cellCenterElem_eq_smul_of_isSymmetrizingTrace c hσ hσ' μ S S]
      exact Submodule.smul_mem _ _ (cellCenterElem_mem_cellCenterSubmodule c hσ μ)
    · have : IsEmpty (M μ) := not_nonempty_iff.mp hM
      simp [zero_mem]
  exact le_antisymm (hle hτ' hτ) (hle hτ hτ')

/-- The cellular central ideal $L(A) \trianglelefteq Z(A)$ is independent of the choice of
symmetrizing trace $\tau$. -/
theorem cellCenterIdeal_eq_of_isSymmetrizingTrace (c : CellularBasis R A M)
    {τ τ' : A →ₗ[R] R} (hτ : τ.IsSymmetrizingTrace) (hτ' : τ'.IsSymmetrizingTrace) :
    cellCenterIdeal c hτ = cellCenterIdeal c hτ' := by
  ext z
  simp [cellCenterSubmodule_eq_of_isSymmetrizingTrace c hτ hτ']

/-- Under a change of symmetrizing trace $\tau \mapsto \tau'$, the dual generator $x_\mu'(\tau')$
scales by $\tau(d_{S,T}^\mu C_{S,T}^\mu)$ (independent of $T \in M(\mu)$). -/
theorem dualCellCenterElem_eq_smul_of_isSymmetrizingTrace (c : CellularBasis R A M)
    {τ τ' : A →ₗ[R] R} (hτ : τ.IsSymmetrizingTrace) (hτ' : τ'.IsSymmetrizingTrace)
    (μ : Λ) (S T : M μ) :
    dualCellCenterElem c hτ' μ =
      τ (cellularDualBasis c hτ' ⟨μ, S, T⟩ * c.basis ⟨μ, S, T⟩) • dualCellCenterElem c hτ μ := by
  classical
  let z : A := (((hτ.twistCenterUnit hτ')⁻¹ : (Subalgebra.center R A)ˣ) : A)
  have hz_mem : z ∈ Subalgebra.center R A :=
    ((hτ.twistCenterUnit hτ')⁻¹ : (Subalgebra.center R A)ˣ).1.2
  have hd : ∀ Y : M μ, cellularDualBasis c hτ' ⟨μ, S, Y⟩ =
      z * cellularDualBasis c hτ ⟨μ, S, Y⟩ := fun Y ↦ by
    rw [cellularDualBasis_def, cellularDualBasis_def]
    exact hτ.dualBasis_eq_inv_twistCenterUnit_mul hτ' c.basis ⟨μ, S, Y⟩
  have hτ_eq : τ (cellularDualBasis c hτ' ⟨μ, S, T⟩ * c.basis ⟨μ, S, T⟩) =
      c.cellRep μ z S S := by
    rw [hd T, cellularDualBasis_def,
      (Subalgebra.mem_center_iff.mp hz_mem (hτ.dualBasis c.basis ⟨μ, S, T⟩)).symm, mul_assoc,
      hτ.apply_dualBasis_mul, c.repr_mul_basis, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  rw [hτ_eq, ← center_mul_dualCellCenterElem_eq_smul c hτ hz_mem μ S,
    dualCellCenterElem_eq_sum c hτ' μ S, dualCellCenterElem_eq_sum c hτ μ S, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Y _ ↦ ?_
  rw [hd Y, mul_assoc]

/-- **Theorem 3.3(2)**: The dual-order cellular central submodule $L(A)'$ is independent of the
choice of symmetrizing trace $\tau$. -/
theorem dualCellCenterSubmodule_eq_of_isSymmetrizingTrace (c : CellularBasis R A M)
    {τ τ' : A →ₗ[R] R} (hτ : τ.IsSymmetrizingTrace) (hτ' : τ'.IsSymmetrizingTrace) :
    dualCellCenterSubmodule c hτ = dualCellCenterSubmodule c hτ' := by
  have hle : ∀ {σ σ' : A →ₗ[R] R} (hσ : σ.IsSymmetrizingTrace) (hσ' : σ'.IsSymmetrizingTrace),
      dualCellCenterSubmodule c hσ' ≤ dualCellCenterSubmodule c hσ := fun hσ hσ' ↦ by
    rw [dualCellCenterSubmodule_def, Submodule.span_le]
    rintro x ⟨μ, rfl⟩
    by_cases hM : Nonempty (M μ)
    · obtain ⟨S⟩ := hM
      rw [dualCellCenterElem_eq_smul_of_isSymmetrizingTrace c hσ hσ' μ S S]
      exact Submodule.smul_mem _ _ (dualCellCenterElem_mem_dualCellCenterSubmodule c hσ μ)
    · have : IsEmpty (M μ) := not_nonempty_iff.mp hM
      simp [zero_mem]
  exact le_antisymm (hle hτ' hτ) (hle hτ hτ')

/-- The dual-order cellular central ideal $L(A)' \trianglelefteq Z(A)$ is independent of the
choice of symmetrizing trace $\tau$. -/
theorem dualCellCenterIdeal_eq_of_isSymmetrizingTrace (c : CellularBasis R A M)
    {τ τ' : A →ₗ[R] R} (hτ : τ.IsSymmetrizingTrace) (hτ' : τ'.IsSymmetrizingTrace) :
    dualCellCenterIdeal c hτ = dualCellCenterIdeal c hτ' := by
  ext z
  simp [dualCellCenterSubmodule_eq_of_isSymmetrizingTrace c hτ hτ']

end TraceIndependence

/-! ### 2. Linear Independence and Dimension Bound (Theorem 3.2(3) and Theorem 3.3(3)) -/

section DualCoordinates

variable {R A Λ : Type*} [CommRing R] [Ring A] [Algebra R A] [Preorder Λ] [Fintype Λ]
  {M : Λ → Type*} [∀ μ, Fintype (M μ)]

/-- The $D_{S,T}^\mu$-coordinate of $x_\mu$ equals $\Phi_\mu(C_S, C_T)$. -/
theorem cellularDualBasis_repr_cellCenterElem_self [∀ μ, DecidableEq (M μ)]
    (c : CellularBasis R A M) {τ : A →ₗ[R] R} (hτ : τ.IsSymmetrizingTrace)
    (μ : Λ) (S T : M μ) :
    (cellularDualBasis c hτ).repr (cellCenterElem c hτ μ) ⟨μ, S, T⟩ = c.gramMatrix μ S T := by
  rw [cellCenterElem_eq_sum c hτ μ T, map_sum, Finset.sum_apply', Finset.sum_eq_single S]
  · rw [cellularDualBasis_repr_apply, mul_assoc, hτ.apply_mul_comm (c.basis ⟨μ, S, T⟩),
      mul_assoc, cellularDualBasis_def, hτ.apply_dualBasis_mul, ← cellularStructConst_def,
      cellularStructConst_diag, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h),
      (c.isSymm_gramMatrix μ).apply T S]
  · intro U _ hUS
    rw [cellularDualBasis_repr_apply, mul_assoc, hτ.apply_mul_comm (c.basis ⟨μ, U, T⟩),
      mul_assoc, cellularDualBasis_def, hτ.apply_dualBasis_mul, ← cellularStructConst_def,
      cellularStructConst_diag]
    simp [hUS]
  · intro hS; exact absurd (Finset.mem_univ S) hS

/-- If $\nu \not\le \mu$, then the $D_{S,T}^\mu$-coordinate of $x_\nu$ is $0$. -/
theorem cellularDualBasis_repr_cellCenterElem_eq_zero_of_not_le
    (c : CellularBasis R A M) {τ : A →ₗ[R] R} (hτ : τ.IsSymmetrizingTrace)
    {ν μ : Λ} (h : ¬ ν ≤ μ) (S T : M μ) :
    (cellularDualBasis c hτ).repr (cellCenterElem c hτ ν) ⟨μ, S, T⟩ = 0 := by
  by_cases hM : Nonempty (M ν)
  · obtain ⟨V⟩ := hM
    rw [cellCenterElem_eq_sum c hτ ν V, map_sum, Finset.sum_apply']
    refine Finset.sum_eq_zero fun U _ ↦ ?_
    rw [cellularDualBasis_repr_apply, mul_assoc,
      cellularDualBasis_mul_basis_eq_zero_of_not_le c hτ S T U V h, mul_zero, map_zero]
  · have : IsEmpty (M ν) := not_nonempty_iff.mp hM
    simp

/-- The $D_{S,T}^\mu$-coordinate of $x_\mu'$ equals $\Phi_\mu(C_S, C_T)$. -/
theorem cellularDualBasis_repr_dualCellCenterElem_self [∀ μ, DecidableEq (M μ)]
    (c : CellularBasis R A M) {τ : A →ₗ[R] R} (hτ : τ.IsSymmetrizingTrace)
    (μ : Λ) (S T : M μ) :
    (cellularDualBasis c hτ).repr (dualCellCenterElem c hτ μ) ⟨μ, S, T⟩ = c.gramMatrix μ S T := by
  rw [dualCellCenterElem_eq_sum c hτ μ S, map_sum, Finset.sum_apply', Finset.sum_eq_single T]
  · rw [cellularDualBasis_repr_apply, mul_assoc, cellularDualBasis_def, hτ.apply_dualBasis_mul,
      ← cellularStructConst_def, cellularStructConst_diag,
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h), (c.isSymm_gramMatrix μ).apply T S]
  · intro V _ hVT
    rw [cellularDualBasis_repr_apply, mul_assoc, cellularDualBasis_def, hτ.apply_dualBasis_mul,
      ← cellularStructConst_def, cellularStructConst_diag]
    simp [hVT]
  · intro hT; exact absurd (Finset.mem_univ T) hT

/-- If $\nu \not\le \mu$, then the $D_{S,T}^\mu$-coordinate of $x_\nu'$ is $0$. -/
theorem cellularDualBasis_repr_dualCellCenterElem_eq_zero_of_not_le
    (c : CellularBasis R A M) {τ : A →ₗ[R] R} (hτ : τ.IsSymmetrizingTrace)
    {ν μ : Λ} (h : ¬ ν ≤ μ) (S T : M μ) :
    (cellularDualBasis c hτ).repr (dualCellCenterElem c hτ ν) ⟨μ, S, T⟩ = 0 := by
  by_cases hM : Nonempty (M ν)
  · obtain ⟨U⟩ := hM
    rw [dualCellCenterElem_eq_sum c hτ ν U, map_sum, Finset.sum_apply']
    refine Finset.sum_eq_zero fun V _ ↦ ?_
    rw [cellularDualBasis_repr_apply, mul_assoc, hτ.apply_mul_comm, mul_assoc,
      basis_mul_cellularDualBasis_eq_zero_of_not_le c hτ S T U V h, mul_zero, map_zero]
  · have : IsEmpty (M ν) := not_nonempty_iff.mp hM
    simp

end DualCoordinates

section DimensionLowerBound

variable {K A Λ : Type*} [Field K] [Ring A] [Algebra K A] [PartialOrder Λ] [Fintype Λ]
  {M : Λ → Type*} [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)]

private lemma linearIndependent_of_dual_triangular
    (c : CellularBasis K A M) {τ : A →ₗ[K] K} (hτ : τ.IsSymmetrizingTrace)
    (v : Λ → A)
    (hself : ∀ μ (S T : M μ), (cellularDualBasis c hτ).repr (v μ) ⟨μ, S, T⟩ = c.gramMatrix μ S T)
    (hvanish : ∀ {ν μ : Λ}, ¬ ν ≤ μ →
      ∀ (S T : M μ), (cellularDualBasis c hτ).repr (v ν) ⟨μ, S, T⟩ = 0) :
    LinearIndependent K (fun μ : {μ : Λ // c.cellForm μ ≠ 0} ↦ v μ.1) := by
  let _ : Fintype {μ : Λ // c.cellForm μ ≠ 0} := Fintype.ofFinite _
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra! hne
  let P : Set Λ := {μ : Λ | ∃ h : c.cellForm μ ≠ 0, g ⟨μ, h⟩ ≠ 0}
  have hP_nonempty : P.Nonempty := by
    obtain ⟨⟨μ, hμ⟩, hneμ⟩ := hne
    exact ⟨μ, hμ, hneμ⟩
  obtain ⟨μ, hμP⟩ := P.toFinite.exists_minimal hP_nonempty
  obtain ⟨hμ_form, hμ_ne⟩ := hμP.prop
  have hg_mat : c.gramMatrix μ ≠ 0 := mt (c.cellForm_eq_zero_iff_gramMatrix_eq_zero μ).mpr hμ_form
  obtain ⟨S, T, hST⟩ : ∃ S T : M μ, c.gramMatrix μ S T ≠ 0 := by
    by_contra! hall
    exact hg_mat (Matrix.ext hall)
  have hcoeff := congrArg (fun z ↦ (cellularDualBasis c hτ).repr z ⟨μ, S, T⟩) hg
  rw [map_zero, Finsupp.zero_apply, map_sum, Finset.sum_apply',
    Finset.sum_eq_single ⟨μ, hμ_form⟩] at hcoeff
  · rw [map_smul, Finsupp.smul_apply, smul_eq_mul, hself μ S T] at hcoeff
    exact mul_ne_zero hμ_ne hST hcoeff
  · intro ν _ hνμ
    by_cases hgν : g ν = 0
    · rw [hgν, zero_smul, map_zero, Finsupp.zero_apply]
    · have hnot : ¬ ν.1 ≤ μ := fun hle ↦
        hνμ (Subtype.ext (hμP.eq_of_le ⟨ν.2, hgν⟩ hle))
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, hvanish hnot S T, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ (⟨μ, hμ_form⟩ : {μ : Λ // c.cellForm μ ≠ 0})) hmem

/-- **Theorem 3.2(3) (linear independence)**: Over a field $K$ and a finite cell poset $\Lambda$,
the elements $\{x_\mu \mid \Phi_\mu \ne 0\}$ are $K$-linearly independent. -/
theorem linearIndependent_cellCenterElem_nonzero_cellForm
    (c : CellularBasis K A M) {τ : A →ₗ[K] K} (hτ : τ.IsSymmetrizingTrace) :
    LinearIndependent K (fun μ : {μ : Λ // c.cellForm μ ≠ 0} ↦ cellCenterElem c hτ μ.1) :=
  linearIndependent_of_dual_triangular c hτ (cellCenterElem c hτ)
    (cellularDualBasis_repr_cellCenterElem_self c hτ)
    (cellularDualBasis_repr_cellCenterElem_eq_zero_of_not_le c hτ)

/-- **Theorem 3.3(3) (linear independence)**: Over a field $K$ and a finite cell poset $\Lambda$,
the elements $\{x_\mu' \mid \Phi_\mu \ne 0\}$ are $K$-linearly independent. -/
theorem linearIndependent_dualCellCenterElem_nonzero_cellForm
    (c : CellularBasis K A M) {τ : A →ₗ[K] K} (hτ : τ.IsSymmetrizingTrace) :
    LinearIndependent K (fun μ : {μ : Λ // c.cellForm μ ≠ 0} ↦ dualCellCenterElem c hτ μ.1) :=
  linearIndependent_of_dual_triangular c hτ (dualCellCenterElem c hτ)
    (cellularDualBasis_repr_dualCellCenterElem_self c hτ)
    (cellularDualBasis_repr_dualCellCenterElem_eq_zero_of_not_le c hτ)

end DimensionLowerBound

section DimensionLowerBoundFinrank

section SimpleClassification

variable {K A Λ : Type*} [Field K] [Ring A] [Algebra K A] [PartialOrder Λ]
  {M : Λ → Type*} [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)]

/-- **Theorem 2.7 (`\cite{GL}`)**: Over a field $K$ and a finite cell poset $\Lambda$,
$\Lambda_0 = \{\mu \in \Lambda \mid \Phi_\mu \ne 0\}$ parameterizes the isomorphism classes of
simple $A$-modules via $L_\mu = W(\mu) / \mathrm{rad}(\mu)$. -/
theorem simpleModuleIsoClassEquiv_nonempty [Finite Λ] (c : CellularBasis K A M) :
    Nonempty ({μ : Λ // c.cellForm μ ≠ 0} ≃ Ring.SimpleModuleIsoClass A) :=
  ⟨c.simpleModuleIsoClassEquiv⟩

/-- **Theorem 2.7 (`\cite{GL}`)**: Every simple quotient $L_\mu = W(\mu) / \mathrm{rad}(\mu)$ with
$\Phi_\mu \ne 0$ is Schur-split (absolutely simple). -/
theorem isSchurSplit_simpleQuotient (c : CellularBasis K A M) {μ : Λ} (hμ : c.cellForm μ ≠ 0) :
    Module.IsSchurSplit K A (c.CellModule μ ⧸ c.cellRadical μ) :=
  c.isSchurSplit_quotient_cellRadical hμ

end SimpleClassification

section ExplicitIsoClass

universe u v

/-- **Theorem 2.7 (`\cite{GL}`, explicit correspondence)**: `simpleModuleIsoClassEquiv` sends
each $\mu \in \Lambda_0$ to the isomorphism class of $L_\mu = W(\mu) / \mathrm{rad}(\mu)$. -/
theorem simpleModuleIsoClassEquiv_mk_simpleQuotient {K : Type u} {A : Type (max u v)} {Λ : Type*}
    [Field K] [Ring A] [Algebra K A] [PartialOrder Λ] [Finite Λ]
    {M : Λ → Type v} [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)]
    (c : CellularBasis K A M) {μ : Λ} (hμ : c.cellForm μ ≠ 0) :
    c.simpleModuleIsoClassEquiv ⟨μ, hμ⟩ =
      @Ring.SimpleModuleIsoClass.mk A _ (c.CellModule μ ⧸ c.cellRadical μ) _ _
        ((c.isSimpleModule_cellModule_quotient_iff μ).mpr hμ) := by
  have : IsSimpleModule A (c.CellModule μ ⧸ c.cellRadical μ) :=
    (c.isSimpleModule_cellModule_quotient_iff μ).mpr hμ
  exact (c.simpleModuleIsoClassEquiv_eq_mk_iff ⟨μ, hμ⟩
    (c.CellModule μ ⧸ c.cellRadical μ)).mpr ⟨LinearEquiv.refl A _⟩

end ExplicitIsoClass

section SimpleQuotientClassification

variable {K A Λ : Type*} [Field K] [Ring A] [Algebra K A] [PartialOrder Λ] [Finite Λ]
  {M : Λ → Type*} [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)]

/-- **Theorem 2.7 (`\cite{GL}`, full classification)**: Over a field $K$ and a finite cell poset
$\Lambda$, $\{L_\mu = W(\mu) / \mathrm{rad}(\mu) \mid \mu \in \Lambda,\, \Phi_\mu \ne 0\}$ is a
complete set of pairwise non-isomorphic absolutely simple (Schur-split) $A$-modules. -/
theorem simpleQuotient_classification (c : CellularBasis K A M)
    (S : Type*) [AddCommGroup S] [Module A S] [IsSimpleModule A S] :
    (∀ μ : Λ, c.cellForm μ ≠ 0 →
      IsSimpleModule A (c.CellModule μ ⧸ c.cellRadical μ) ∧
        Module.IsSchurSplit K A (c.CellModule μ ⧸ c.cellRadical μ)) ∧
    (∀ ν μ : Λ, c.cellForm ν ≠ 0 → c.cellForm μ ≠ 0 →
      (Nonempty ((c.CellModule ν ⧸ c.cellRadical ν) ≃ₗ[A]
        (c.CellModule μ ⧸ c.cellRadical μ)) ↔ ν = μ)) ∧
    (∃! μ : Λ, c.cellForm μ ≠ 0 ∧
      Nonempty (S ≃ₗ[A] (c.CellModule μ ⧸ c.cellRadical μ))) :=
  ⟨fun μ hμ ↦ ⟨(c.isSimpleModule_cellModule_quotient_iff μ).mpr hμ,
     c.isSchurSplit_quotient_cellRadical hμ⟩,
   fun _ _ hν hμ ↦ c.nonempty_quotient_cellRadical_linearEquiv_iff hν hμ,
   c.existsUnique_cellForm_ne_zero_and_nonempty_linearEquiv_of_isSimpleModule S⟩

end SimpleQuotientClassification

variable {K A Λ : Type*} [Field K] [Ring A] [Algebra K A] [PartialOrder Λ] [Fintype Λ]
  {M : Λ → Type*} [∀ μ, Fintype (M μ)]

/-- **Theorem 3.2(3)**: Over a field $K$ and a finite cell poset $\Lambda$,
$\dim_K L(A)$ is at least the number of isomorphism classes of simple $A$-modules. -/
theorem finrank_cellCenterSubmodule_ge (c : CellularBasis K A M) {τ : A →ₗ[K] K}
    (hτ : τ.IsSymmetrizingTrace) :
    Nat.card (Ring.SimpleModuleIsoClass A) ≤ Module.finrank K (cellCenterSubmodule c hτ) := by
  classical
  have _ : FiniteDimensional K A := Module.Finite.of_basis c.basis
  let _ : Fintype {μ : Λ // c.cellForm μ ≠ 0} := Fintype.ofFinite _
  let v : {μ : Λ // c.cellForm μ ≠ 0} → cellCenterSubmodule c hτ :=
    fun μ ↦ ⟨cellCenterElem c hτ μ.1, cellCenterElem_mem_cellCenterSubmodule c hτ μ.1⟩
  have hli : LinearIndependent K v :=
    LinearIndependent.of_comp (cellCenterSubmodule c hτ).subtype
      (linearIndependent_cellCenterElem_nonzero_cellForm c hτ)
  rw [c.natCard_simpleModuleIsoClass_eq, Nat.card_eq_fintype_card]
  exact hli.fintype_card_le_finrank

/-- **Theorem 3.3(3)**: Over a field $K$ and a finite cell poset $\Lambda$,
$\dim_K L(A)'$ is at least the number of isomorphism classes of simple $A$-modules. -/
theorem finrank_dualCellCenterSubmodule_ge (c : CellularBasis K A M) {τ : A →ₗ[K] K}
    (hτ : τ.IsSymmetrizingTrace) :
    Nat.card (Ring.SimpleModuleIsoClass A) ≤ Module.finrank K (dualCellCenterSubmodule c hτ) := by
  classical
  have _ : FiniteDimensional K A := Module.Finite.of_basis c.basis
  let _ : Fintype {μ : Λ // c.cellForm μ ≠ 0} := Fintype.ofFinite _
  let v : {μ : Λ // c.cellForm μ ≠ 0} → dualCellCenterSubmodule c hτ :=
    fun μ ↦ ⟨dualCellCenterElem c hτ μ.1, dualCellCenterElem_mem_dualCellCenterSubmodule c hτ μ.1⟩
  have hli : LinearIndependent K v :=
    LinearIndependent.of_comp (dualCellCenterSubmodule c hτ).subtype
      (linearIndependent_dualCellCenterElem_nonzero_cellForm c hτ)
  rw [c.natCard_simpleModuleIsoClass_eq, Nat.card_eq_fintype_card]
  exact hli.fintype_card_le_finrank

end DimensionLowerBoundFinrank

/-! ### 3. Orthogonality of Cellular Central Elements (Proposition 3.4) -/

section Orthogonality

variable {R A Λ : Type*} [CommRing R] [Ring A] [Algebra R A] [Fintype Λ]
  {M : Λ → Type*} [∀ μ, Fintype (M μ)]

/-- Preorder half of Proposition 3.4: if $\mu \not\le \nu$, then $x_\mu x_\nu = 0$. -/
theorem cellCenterElem_mul_cellCenterElem_eq_zero_of_not_le [Preorder Λ]
    (c : CellularBasis R A M) {τ : A →ₗ[R] R} (hτ : τ.IsSymmetrizingTrace)
    {μ ν : Λ} (h : ¬ μ ≤ ν) :
    cellCenterElem c hτ μ * cellCenterElem c hτ ν = 0 := by
  by_cases hM : Nonempty (M μ)
  · obtain ⟨T⟩ := hM
    by_cases hN : Nonempty (M ν)
    · obtain ⟨V⟩ := hN
      rw [cellCenterElem_eq_sum c hτ μ T, cellCenterElem_eq_sum c hτ ν V, Finset.sum_mul_sum]
      refine Finset.sum_eq_zero fun S _ ↦ Finset.sum_eq_zero fun U _ ↦ ?_
      rw [mul_assoc, ← mul_assoc (cellularDualBasis c hτ ⟨μ, S, T⟩),
        cellularDualBasis_mul_basis_eq_zero_of_not_le c hτ U V S T h, zero_mul, mul_zero]
    · have : IsEmpty (M ν) := not_nonempty_iff.mp hN
      simp
  · have : IsEmpty (M μ) := not_nonempty_iff.mp hM
    simp

/-- **Proposition 3.4**: Over a cell poset $\Lambda$, $x_\mu x_\nu = 0$ whenever $\mu \ne \nu$. -/
theorem cellCenterElem_mul_cellCenterElem_eq_zero_of_ne [PartialOrder Λ]
    (c : CellularBasis R A M) {τ : A →ₗ[R] R} (hτ : τ.IsSymmetrizingTrace)
    {μ ν : Λ} (h : μ ≠ ν) :
    cellCenterElem c hτ μ * cellCenterElem c hτ ν = 0 := by
  by_cases hle : μ ≤ ν
  · have hnot : ¬ ν ≤ μ := fun hge ↦ h (le_antisymm hle hge)
    rw [cellCenterElem_mul_comm c hτ μ]
    exact cellCenterElem_mul_cellCenterElem_eq_zero_of_not_le c hτ hnot
  · exact cellCenterElem_mul_cellCenterElem_eq_zero_of_not_le c hτ hle

/-- Dual-order preorder half of Proposition 3.4: if $\nu \not\le \mu$, then $x_\mu' x_\nu' = 0$. -/
theorem dualCellCenterElem_mul_dualCellCenterElem_eq_zero_of_not_le [Preorder Λ]
    (c : CellularBasis R A M) {τ : A →ₗ[R] R} (hτ : τ.IsSymmetrizingTrace)
    {μ ν : Λ} (h : ¬ ν ≤ μ) :
    dualCellCenterElem c hτ μ * dualCellCenterElem c hτ ν = 0 := by
  by_cases hM : Nonempty (M μ)
  · obtain ⟨S⟩ := hM
    by_cases hN : Nonempty (M ν)
    · obtain ⟨U⟩ := hN
      rw [dualCellCenterElem_eq_sum c hτ μ S, dualCellCenterElem_eq_sum c hτ ν U,
        Finset.sum_mul_sum]
      refine Finset.sum_eq_zero fun T _ ↦ Finset.sum_eq_zero fun V _ ↦ ?_
      rw [mul_assoc, ← mul_assoc (c.basis ⟨μ, S, T⟩),
        basis_mul_cellularDualBasis_eq_zero_of_not_le c hτ S T U V h, zero_mul, mul_zero]
    · have : IsEmpty (M ν) := not_nonempty_iff.mp hN
      simp
  · have : IsEmpty (M μ) := not_nonempty_iff.mp hM
    simp

/-- Dual-order Proposition 3.4: over a cell poset $\Lambda$, $x_\mu' x_\nu' = 0$ whenever
$\mu \ne \nu$. -/
theorem dualCellCenterElem_mul_dualCellCenterElem_eq_zero_of_ne [PartialOrder Λ]
    (c : CellularBasis R A M) {τ : A →ₗ[R] R} (hτ : τ.IsSymmetrizingTrace)
    {μ ν : Λ} (h : μ ≠ ν) :
    dualCellCenterElem c hτ μ * dualCellCenterElem c hτ ν = 0 := by
  by_cases hle : ν ≤ μ
  · have hnot : ¬ μ ≤ ν := fun hge ↦ h (le_antisymm hge hle)
    rw [dualCellCenterElem_mul_comm c hτ μ]
    exact dualCellCenterElem_mul_dualCellCenterElem_eq_zero_of_not_le c hτ hnot
  · exact dualCellCenterElem_mul_dualCellCenterElem_eq_zero_of_not_le c hτ hle

end Orthogonality

end Papers.arxiv_0911_4576
