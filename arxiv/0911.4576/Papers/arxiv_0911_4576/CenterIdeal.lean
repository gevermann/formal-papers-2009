module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanbo Li, "Centers of symmetric cellular
   algebras", arXiv:0911.4576 (v1), https://arxiv.org/abs/0911.4576. Original paper copyright (c)
   2009 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_0911_4576.Defs

/-!
# The Cellular Central Ideals $L(A)$ and $L(A)'$

Formalization of Section 3 (Theorem 3.2(1) and Theorem 3.3(1)) of Yanbo Li, *Centers of symmetric
cellular algebras* (`arXiv:0911.4576v1`):

* **Theorem 3.2(1) and Theorem 3.3(1)**: The cellular central spans $L(A)$ and $L(A)'$ lie in
  the center $Z(A)$, form ideals of $Z(A)$ containing the Higman ideal $H(A)$, and satisfy the
  explicit cell-level Higman transfer identities.

## Main declarations

* `Papers.«arxiv-0911.4576».cellCenterElem_mem_center`,
  `Papers.«arxiv-0911.4576».cellCenterSubmodule_le_center`,
  `Papers.«arxiv-0911.4576».cellCenterIdeal`,
  `Papers.«arxiv-0911.4576».higmanIdeal_le_cellCenterIdeal`: Theorem 3.2(1).
* `Papers.«arxiv-0911.4576».dualCellCenterElem_mem_center`,
  `Papers.«arxiv-0911.4576».dualCellCenterIdeal`,
  `Papers.«arxiv-0911.4576».higmanIdeal_le_dualCellCenterIdeal`: Theorem 3.3(1).

## Source correspondence

* `main.tex` (`arXiv:0911.4576v1`):
  * Section 3, Theorem 3.2(1) (lines 307–424): `higmanLinearMap_basis_eq_sum`,
    `higmanIdeal_le_cellCenterIdeal`, `cellCenterElem_mem_center`, `cellCenterIdeal`.
  * Section 3, Theorem 3.3(1) (lines 474–491): `dualCellCenterIdeal`,
    `higmanIdeal_le_dualCellCenterIdeal`, `dualCellCenterElem_mem_center`.
-/

public section

namespace Papers.arxiv_0911_4576

open Module Submodule TauCeti

/-! ### 1. Higman-Sum Expansions and Central Ideals (Theorem 3.2(1) and Theorem 3.3(1)) -/

section CenterAndHigman

variable {R A Λ : Type*} [CommRing R] [Ring A] [Algebra R A] [Preorder Λ]
  {M : Λ → Type*} [∀ μ, Fintype (M μ)]

private lemma basis_mul_apply_eq_sum_add_mem_lowerSpan [∀ μ, DecidableEq (M μ)]
    (c : CellularBasis R A M) (a : A) (μ : Λ) (S T : M μ) :
    ∃ w ∈ c.lowerSpan μ,
      c.basis ⟨μ, S, T⟩ * a =
        (∑ Y : M μ, c.cellRep μ (c.antiInvolution a).unop Y T • c.basis ⟨μ, S, Y⟩) + w :=
  ⟨c.basis ⟨μ, S, T⟩ * a -
      ∑ Y : M μ, c.cellRep μ (c.antiInvolution a).unop Y T • c.basis ⟨μ, S, Y⟩,
    c.basis_mul_sub_sum_mem a μ S T, by abel⟩

private lemma apply_mul_basis_eq_sum_add_mem_lowerSpan [∀ μ, DecidableEq (M μ)]
    (c : CellularBasis R A M) (a : A) (μ : Λ) (S T : M μ) :
    ∃ w ∈ c.lowerSpan μ,
      a * c.basis ⟨μ, S, T⟩ =
        (∑ X : M μ, c.cellRep μ a X S • c.basis ⟨μ, X, T⟩) + w :=
  ⟨a * c.basis ⟨μ, S, T⟩ - ∑ X : M μ, c.cellRep μ a X S • c.basis ⟨μ, X, T⟩,
    c.mul_basis_sub_sum_mem a μ S T, by abel⟩

/-- The diagonal-left $(S, T)$-coordinate of $C_{S,Y}^\mu a$ equals the cell representation
coefficient $\rho_\mu(a^*)(T, Y)$. -/
theorem repr_basis_mul_apply_self [∀ μ, DecidableEq (M μ)]
    (c : CellularBasis R A M) (a : A) (μ : Λ) (S Y T : M μ) :
    c.basis.repr (c.basis ⟨μ, S, Y⟩ * a) ⟨μ, S, T⟩ =
      c.cellRep μ (c.antiInvolution a).unop T Y := by
  classical
  obtain ⟨w, hw, heq⟩ := basis_mul_apply_eq_sum_add_mem_lowerSpan c a μ S Y
  have hw0 : c.basis.repr w ⟨μ, S, T⟩ = 0 := c.mem_lowerSpan_iff.mp hw ⟨μ, S, T⟩ (lt_irrefl μ)
  rw [heq, map_add, Finsupp.add_apply, hw0, add_zero, map_sum, Finset.sum_apply',
    Finset.sum_eq_single T]
  · simp [smul_eq_mul]
  · intro V _ hVT
    have hne : (⟨μ, S, V⟩ : Σ ν, M ν × M ν) ≠ ⟨μ, S, T⟩ :=
      fun hEq ↦ hVT (Prod.mk.inj (eq_of_heq (Sigma.mk.inj hEq).2)).2
    simp [hne]
  · intro hT; exact absurd (Finset.mem_univ T) hT

variable [Fintype Λ]

private lemma mem_lowerSpan_mul_cellularDualBasis_eq_zero (c : CellularBasis R A M)
    {τ : A →ₗ[R] R} (hτ : τ.IsSymmetrizingTrace) {μ : Λ} {w : A} (hw : w ∈ c.lowerSpan μ)
    (S T : M μ) : w * cellularDualBasis c hτ ⟨μ, S, T⟩ = 0 := by
  rw [c.lowerSpan_def] at hw
  induction hw using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨⟨ε, X, Y⟩, hε : ε < μ, rfl⟩ := hx
    exact basis_mul_cellularDualBasis_eq_zero_of_not_le c hτ X Y S T (not_le_of_gt hε)
  | zero => exact zero_mul _
  | add _ _ _ _ hx hy => rw [add_mul, hx, hy, add_zero]
  | smul r _ _ hx => rw [smul_mul_assoc, hx, smul_zero]

private lemma cellularDualBasis_mul_mem_lowerSpan_eq_zero (c : CellularBasis R A M)
    {τ : A →ₗ[R] R} (hτ : τ.IsSymmetrizingTrace) {μ : Λ} (S T : M μ) {w : A}
    (hw : w ∈ c.lowerSpan μ) : cellularDualBasis c hτ ⟨μ, S, T⟩ * w = 0 := by
  rw [c.lowerSpan_def] at hw
  induction hw using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨⟨ε, X, Y⟩, hε : ε < μ, rfl⟩ := hx
    exact cellularDualBasis_mul_basis_eq_zero_of_not_le c hτ X Y S T (not_le_of_gt hε)
  | zero => exact mul_zero _
  | add _ _ _ _ hx hy => rw [mul_add, hx, hy, add_zero]
  | smul r _ _ hx => rw [mul_smul_comm, hx, smul_zero]

/-- Cell-level contraction of $C_{S,T}^\mu a D_{S,T}^\mu$: by $(C3')$ and Lemma 3.1(5),(7), only
the $Y = T$ term survives. -/
theorem basis_mul_apply_mul_cellularDualBasis [∀ μ, DecidableEq (M μ)]
    (c : CellularBasis R A M) {τ : A →ₗ[R] R} (hτ : τ.IsSymmetrizingTrace)
    (a : A) (μ : Λ) (S T : M μ) :
    c.basis ⟨μ, S, T⟩ * a * cellularDualBasis c hτ ⟨μ, S, T⟩ =
      c.cellRep μ (c.antiInvolution a).unop T T •
        (c.basis ⟨μ, S, T⟩ * cellularDualBasis c hτ ⟨μ, S, T⟩) := by
  obtain ⟨w, hw, heq⟩ := basis_mul_apply_eq_sum_add_mem_lowerSpan c a μ S T
  rw [heq, add_mul, mem_lowerSpan_mul_cellularDualBasis_eq_zero c hτ hw S T, add_zero,
    Finset.sum_mul]
  simp_rw [smul_mul_assoc]
  refine Finset.sum_eq_single T (fun Y _ hYT ↦ ?_) (fun hT ↦ absurd (Finset.mem_univ T) hT)
  rw [basis_mul_cellularDualBasis_eq_zero_of_ne c hτ μ S Y S T hYT, smul_zero]

/-- Summing $C_{S,T}^\mu a D_{S,T}^\mu$ over $S \in M(\mu)$ gives a scalar multiple of
$x_\mu$. -/
theorem sum_basis_mul_apply_mul_cellularDualBasis [∀ μ, DecidableEq (M μ)]
    (c : CellularBasis R A M) {τ : A →ₗ[R] R} (hτ : τ.IsSymmetrizingTrace)
    (a : A) (μ : Λ) (T : M μ) :
    ∑ S : M μ, c.basis ⟨μ, S, T⟩ * a * cellularDualBasis c hτ ⟨μ, S, T⟩ =
      c.cellRep μ (c.antiInvolution a).unop T T • cellCenterElem c hτ μ := by
  rw [cellCenterElem_eq_sum c hτ μ T, Finset.smul_sum]
  exact Finset.sum_congr rfl fun S _ ↦ basis_mul_apply_mul_cellularDualBasis c hτ a μ S T

/-- Summing $C_{S,T}^\mu a D_{S,T}^\mu$ over both $S, T \in M(\mu)$ gives
$\mathrm{tr}(\rho_\mu(a^*)) x_\mu$. -/
theorem sum_sum_basis_mul_apply_mul_cellularDualBasis [∀ μ, DecidableEq (M μ)]
    (c : CellularBasis R A M) {τ : A →ₗ[R] R} (hτ : τ.IsSymmetrizingTrace)
    (a : A) (μ : Λ) :
    ∑ S : M μ, ∑ T : M μ, c.basis ⟨μ, S, T⟩ * a * cellularDualBasis c hτ ⟨μ, S, T⟩ =
      Matrix.trace (c.cellRep μ (c.antiInvolution a).unop) • cellCenterElem c hτ μ := by
  rw [Finset.sum_comm]
  simp_rw [sum_basis_mul_apply_mul_cellularDualBasis c hτ a μ]
  rw [← Finset.sum_smul]
  rfl

/-- Vanishing of the $\nu \not\le \mu$ block in the Higman sum on $C_{U,V}^\mu$
(`l_{\lam \nleq \mu} = 0`). -/
theorem sum_basis_mul_basis_mul_cellularDualBasis_of_not_le (c : CellularBasis R A M)
    {τ : A →ₗ[R] R} (hτ : τ.IsSymmetrizingTrace) {ν μ : Λ} (h : ¬ ν ≤ μ) (U V : M μ) :
    ∑ S : M ν, ∑ T : M ν,
      c.basis ⟨ν, S, T⟩ * c.basis ⟨μ, U, V⟩ * cellularDualBasis c hτ ⟨ν, S, T⟩ = 0 := by
  refine Finset.sum_eq_zero fun S _ ↦ Finset.sum_eq_zero fun T _ ↦ ?_
  rw [mul_assoc, basis_mul_cellularDualBasis_eq_zero_of_not_le c hτ U V S T h, mul_zero]

/-- Diagonal cell block $\nu = \mu$ in the Higman sum on $C_{U,V}^\mu$
(`l_{\lam = \mu} = \Phi_\mu(C_U, C_V) x_\mu`). -/
theorem sum_basis_mul_basis_mul_cellularDualBasis_self [∀ μ, DecidableEq (M μ)]
    (c : CellularBasis R A M) {τ : A →ₗ[R] R} (hτ : τ.IsSymmetrizingTrace)
    (μ : Λ) (U V : M μ) :
    ∑ S : M μ, ∑ T : M μ,
      c.basis ⟨μ, S, T⟩ * c.basis ⟨μ, U, V⟩ * cellularDualBasis c hτ ⟨μ, S, T⟩ =
        c.gramMatrix μ U V • cellCenterElem c hτ μ := by
  rw [sum_sum_basis_mul_apply_mul_cellularDualBasis]
  congr 1
  rw [c.unop_antiInvolution_basis, Matrix.trace]
  have hdiag : ∀ T : M μ, Matrix.diag (c.cellRep μ (c.basis ⟨μ, V, U⟩)) T =
      if T = V then c.gramMatrix μ U T else 0 := fun T ↦ c.cellRep_basis μ V U T T
  simp_rw [hdiag]
  simp

/-- Structure-constant expression for the $\nu$-block of the Higman sum on $C_{U,V}^\mu$
(covering $l_{\lam < \mu}$ in Theorem 3.2(1)). -/
theorem sum_basis_mul_basis_mul_cellularDualBasis_eq_sum_cellularStructConst
    (c : CellularBasis R A M) {τ : A →ₗ[R] R} (hτ : τ.IsSymmetrizingTrace)
    (ν μ : Λ) (S₀ : M ν) (U V : M μ) :
    ∑ S : M ν, ∑ T : M ν,
      c.basis ⟨ν, S, T⟩ * c.basis ⟨μ, U, V⟩ * cellularDualBasis c hτ ⟨ν, S, T⟩ =
        (∑ T : M ν, cellularStructConst c ν S₀ T μ U V ν S₀ T) • cellCenterElem c hτ ν := by
  classical
  rw [sum_sum_basis_mul_apply_mul_cellularDualBasis]
  congr 1
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [cellularStructConst_same_left, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    Matrix.diag_apply]

/-- Explicit cell expansion of the Higman linear map in terms of $\{x_\nu\}$:
$\sum_i C_i a D_i = \sum_{\nu \in \Lambda} \mathrm{tr}(\rho_\nu(a^*)) x_\nu$. -/
theorem higmanLinearMap_basis_eq_sum [∀ μ, DecidableEq (M μ)] (c : CellularBasis R A M)
    {τ : A →ₗ[R] R} (hτ : τ.IsSymmetrizingTrace) (a : A) :
    hτ.higmanLinearMap c.basis a =
      ∑ ν : Λ, Matrix.trace (c.cellRep ν (c.antiInvolution a).unop) • cellCenterElem c hτ ν := by
  rw [hτ.higmanLinearMap_eq_sum_swap c.basis a, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [Fintype.sum_prod_type]
  simp_rw [← cellularDualBasis_def]
  exact sum_sum_basis_mul_apply_mul_cellularDualBasis c hτ a ν

/-- Every value of the Higman linear map lies in $L(A)$. -/
theorem higmanLinearMap_basis_mem_cellCenterSubmodule (c : CellularBasis R A M)
    {τ : A →ₗ[R] R} (hτ : τ.IsSymmetrizingTrace) (a : A) :
    hτ.higmanLinearMap c.basis a ∈ cellCenterSubmodule c hτ := by
  classical
  rw [higmanLinearMap_basis_eq_sum c hτ a]
  exact Submodule.sum_mem _ fun ν _ ↦
    Submodule.smul_mem _ _ (cellCenterElem_mem_cellCenterSubmodule c hτ ν)

/-- Centrality of $x_\mu$ (Theorem 3.2(1)): $x_\mu a = a x_\mu$ for all $a \in A$. -/
theorem cellCenterElem_mul_comm (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) (μ : Λ) (a : A) :
    cellCenterElem c hτ μ * a = a * cellCenterElem c hτ μ := by
  classical
  by_cases hM : Nonempty (M μ)
  · obtain ⟨T⟩ := hM
    rw [cellCenterElem_eq_sum c hτ μ T, Finset.sum_mul, Finset.mul_sum]
    have hL : ∀ S : M μ,
        (c.basis ⟨μ, S, T⟩ * cellularDualBasis c hτ ⟨μ, S, T⟩) * a =
          ∑ X : M μ, c.cellRep μ a S X •
            (c.basis ⟨μ, S, T⟩ * cellularDualBasis c hτ ⟨μ, X, T⟩) := fun S ↦ by
      have hexp : cellularDualBasis c hτ ⟨μ, S, T⟩ * a =
          ∑ ε : Λ, ∑ X : M ε, ∑ Y : M ε,
            c.basis.repr (a * c.basis ⟨ε, X, Y⟩) ⟨μ, S, T⟩ •
              cellularDualBasis c hτ ⟨ε, X, Y⟩ := by
        conv_lhs => rw [← hτ.sum_apply_mul_dualBasis c.basis (cellularDualBasis c hτ ⟨μ, S, T⟩ * a)]
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun ε _ ↦ ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun X _ ↦ Finset.sum_congr rfl fun Y _ ↦ ?_
        rw [cellularDualBasis_def, mul_assoc, hτ.apply_dualBasis_mul]
      rw [mul_assoc, hexp, Finset.mul_sum, Finset.sum_eq_single μ]
      · simp_rw [Finset.mul_sum, mul_smul_comm]
        refine Finset.sum_congr rfl fun X _ ↦ ?_
        rw [Finset.sum_eq_single T]
        · rw [c.repr_mul_basis, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        · intro Y _ hYT
          rw [c.repr_mul_basis, ite_eq_right_iff.mpr (fun h ↦ absurd h hYT.symm), zero_smul]
        · intro hT; exact absurd (Finset.mem_univ T) hT
      · intro ε _ hεμ
        simp_rw [Finset.mul_sum, mul_smul_comm]
        refine Finset.sum_eq_zero fun X _ ↦ Finset.sum_eq_zero fun Y _ ↦ ?_
        by_cases hlt : μ < ε
        · rw [basis_mul_cellularDualBasis_eq_zero_of_not_le c hτ S T X Y (not_le_of_gt hlt),
            smul_zero]
        · obtain ⟨w, hw, heq⟩ := apply_mul_basis_eq_sum_add_mem_lowerSpan c a ε X Y
          have hw0 : c.basis.repr w ⟨μ, S, T⟩ = 0 := c.mem_lowerSpan_iff.mp hw ⟨μ, S, T⟩ hlt
          have hsum0 : c.basis.repr (∑ U : M ε, c.cellRep ε a U X • c.basis ⟨ε, U, Y⟩)
              ⟨μ, S, T⟩ = 0 := by
            rw [map_sum, Finset.sum_apply']
            refine Finset.sum_eq_zero fun U _ ↦ ?_
            have hne : (⟨ε, U, Y⟩ : Σ ν, M ν × M ν) ≠ ⟨μ, S, T⟩ :=
              fun hEq ↦ hεμ (congrArg Sigma.fst hEq)
            simp [hne]
          rw [heq, map_add, Finsupp.add_apply, hsum0, hw0, add_zero, zero_smul]
      · intro hμ; exact absurd (Finset.mem_univ μ) hμ
    have hR : ∀ S : M μ,
        a * (c.basis ⟨μ, S, T⟩ * cellularDualBasis c hτ ⟨μ, S, T⟩) =
          ∑ X : M μ, c.cellRep μ a X S •
            (c.basis ⟨μ, X, T⟩ * cellularDualBasis c hτ ⟨μ, S, T⟩) := fun S ↦ by
      obtain ⟨w, hw, heq⟩ := apply_mul_basis_eq_sum_add_mem_lowerSpan c a μ S T
      rw [← mul_assoc, heq, add_mul, mem_lowerSpan_mul_cellularDualBasis_eq_zero c hτ hw S T,
        add_zero, Finset.sum_mul]
      simp_rw [smul_mul_assoc]
    simp_rw [hL, hR]
    exact Finset.sum_comm
  · have : IsEmpty (M μ) := not_nonempty_iff.mp hM
    simp

/-- Every generator $x_\mu$ lies in the center $Z(A)$ (Theorem 3.2(1)). -/
theorem cellCenterElem_mem_center (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) (μ : Λ) :
    cellCenterElem c hτ μ ∈ Subalgebra.center R A :=
  Subalgebra.mem_center_iff.mpr fun a ↦ (cellCenterElem_mul_comm c hτ μ a).symm

/-- $L(A) \subseteq Z(A)$ as $R$-submodules (Theorem 3.2(1)). -/
theorem cellCenterSubmodule_le_center (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) :
    cellCenterSubmodule c hτ ≤ (Subalgebra.center R A).toSubmodule := by
  rw [cellCenterSubmodule_def, Submodule.span_le]
  rintro x ⟨μ, rfl⟩
  exact cellCenterElem_mem_center c hτ μ

/-- Multiplication of $x_\mu$ by a central element $z \in Z(A)$ remains in $R \cdot x_\mu$. -/
theorem center_mul_cellCenterElem_eq_smul [∀ μ, DecidableEq (M μ)]
    (c : CellularBasis R A M) {τ : A →ₗ[R] R} (hτ : τ.IsSymmetrizingTrace)
    {z : A} (hz : z ∈ Subalgebra.center R A) (μ : Λ) (T : M μ) :
    z * cellCenterElem c hτ μ =
      c.cellRep μ (c.antiInvolution z).unop T T • cellCenterElem c hτ μ := by
  rw [← sum_basis_mul_apply_mul_cellularDualBasis c hτ z μ T, cellCenterElem_eq_sum c hτ μ T,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← mul_assoc, Subalgebra.mem_center_iff.mp hz (c.basis ⟨μ, S, T⟩)]

/-- Multiplication of $x_\mu$ by a central element $z \in Z(A)$ lies in $L(A)$. -/
theorem center_mul_cellCenterElem_mem (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) {z : A} (hz : z ∈ Subalgebra.center R A) (μ : Λ) :
    z * cellCenterElem c hτ μ ∈ cellCenterSubmodule c hτ := by
  classical
  by_cases hM : Nonempty (M μ)
  · obtain ⟨T⟩ := hM
    rw [center_mul_cellCenterElem_eq_smul c hτ hz μ T]
    exact Submodule.smul_mem _ _ (cellCenterElem_mem_cellCenterSubmodule c hτ μ)
  · have : IsEmpty (M μ) := not_nonempty_iff.mp hM
    simp [zero_mem]

/-- $L(A)$ is closed under multiplication by $Z(A)$. -/
theorem center_mul_mem_cellCenterSubmodule (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) {z : A} (hz : z ∈ Subalgebra.center R A) {x : A}
    (hx : x ∈ cellCenterSubmodule c hτ) : z * x ∈ cellCenterSubmodule c hτ := by
  rw [cellCenterSubmodule_def] at hx
  induction hx using Submodule.span_induction with
  | mem _ hy =>
    obtain ⟨μ, rfl⟩ := hy
    exact center_mul_cellCenterElem_mem c hτ hz μ
  | zero => rw [mul_zero]; exact zero_mem _
  | add _ _ _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul r _ _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx

/-- The ideal $L(A)$ inside $Z(A)$ (Theorem 3.2(1)). -/
noncomputable def cellCenterIdeal (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) : Ideal (Subalgebra.center R A) where
  carrier := {z : Subalgebra.center R A | (z : A) ∈ cellCenterSubmodule c hτ}
  add_mem' ha hb := add_mem ha hb
  zero_mem' := zero_mem _
  smul_mem' a _ hz := center_mul_mem_cellCenterSubmodule c hτ a.2 hz

theorem cellCenterIdeal_def (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) :
    (cellCenterIdeal c hτ : Set (Subalgebra.center R A)) =
      {z : Subalgebra.center R A | (z : A) ∈ cellCenterSubmodule c hτ} := (rfl)

@[simp, grind =]
theorem mem_cellCenterIdeal_iff (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) (z : Subalgebra.center R A) :
    z ∈ cellCenterIdeal c hτ ↔ (z : A) ∈ cellCenterSubmodule c hτ := Iff.rfl

/-- Mapping `cellCenterIdeal` back into $A$ recovers `cellCenterSubmodule`. -/
theorem map_val_cellCenterIdeal (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) :
    ((cellCenterIdeal c hτ).restrictScalars R).map (Subalgebra.center R A).val.toLinearMap =
      cellCenterSubmodule c hτ := by
  refine le_antisymm (fun _ ⟨z, hz, hzx⟩ ↦ hzx ▸ (mem_cellCenterIdeal_iff c hτ z).mp hz) ?_
  exact fun x hx ↦ ⟨⟨x, cellCenterSubmodule_le_center c hτ hx⟩, hx, rfl⟩

/-- **Theorem 3.2(1)**: The cellular central ideal $L(A)$ of $Z(A)$ contains the Higman ideal
$H(A)$. -/
theorem higmanIdeal_le_cellCenterIdeal (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) :
    hτ.higmanIdeal c.basis ≤ cellCenterIdeal c hτ := by
  intro z hz
  rw [hτ.mem_higmanIdeal_iff] at hz
  obtain ⟨a, ha⟩ := hz
  rw [mem_cellCenterIdeal_iff, ← ha, ← hτ.higmanLinearMap_apply c.basis a]
  exact higmanLinearMap_basis_mem_cellCenterSubmodule c hτ a

/-! Dual-order identities for $x_\mu'$ and $L(A)'$ (Theorem 3.3(1)) -/

/-- Dual cell-level contraction of $D_{S,T}^\mu a C_{S,T}^\mu$. -/
theorem cellularDualBasis_mul_apply_mul_basis [∀ μ, DecidableEq (M μ)]
    (c : CellularBasis R A M) {τ : A →ₗ[R] R} (hτ : τ.IsSymmetrizingTrace)
    (a : A) (μ : Λ) (S T : M μ) :
    cellularDualBasis c hτ ⟨μ, S, T⟩ * a * c.basis ⟨μ, S, T⟩ =
      c.cellRep μ a S S • (cellularDualBasis c hτ ⟨μ, S, T⟩ * c.basis ⟨μ, S, T⟩) := by
  obtain ⟨w, hw, heq⟩ := apply_mul_basis_eq_sum_add_mem_lowerSpan c a μ S T
  rw [mul_assoc, heq, mul_add, cellularDualBasis_mul_mem_lowerSpan_eq_zero c hτ S T hw, add_zero,
    Finset.mul_sum]
  simp_rw [mul_smul_comm]
  refine Finset.sum_eq_single S (fun U _ hUS ↦ ?_) (fun hS ↦ absurd (Finset.mem_univ S) hS)
  rw [cellularDualBasis_mul_basis_eq_zero_of_ne c hτ μ U T S T hUS.symm, smul_zero]

/-- Summing $D_{S,T}^\mu a C_{S,T}^\mu$ over $T \in M(\mu)$ gives a scalar multiple of $x_\mu'$. -/
theorem sum_cellularDualBasis_mul_apply_mul_basis [∀ μ, DecidableEq (M μ)]
    (c : CellularBasis R A M) {τ : A →ₗ[R] R} (hτ : τ.IsSymmetrizingTrace)
    (a : A) (μ : Λ) (S : M μ) :
    ∑ T : M μ, cellularDualBasis c hτ ⟨μ, S, T⟩ * a * c.basis ⟨μ, S, T⟩ =
      c.cellRep μ a S S • dualCellCenterElem c hτ μ := by
  rw [dualCellCenterElem_eq_sum c hτ μ S, Finset.smul_sum]
  exact Finset.sum_congr rfl fun T _ ↦ cellularDualBasis_mul_apply_mul_basis c hτ a μ S T

/-- Summing $D_{S,T}^\mu a C_{S,T}^\mu$ over both $S, T \in M(\mu)$ gives
$\mathrm{tr}(\rho_\mu(a)) x_\mu'$. -/
theorem sum_sum_cellularDualBasis_mul_apply_mul_basis [∀ μ, DecidableEq (M μ)]
    (c : CellularBasis R A M) {τ : A →ₗ[R] R} (hτ : τ.IsSymmetrizingTrace)
    (a : A) (μ : Λ) :
    ∑ S : M μ, ∑ T : M μ, cellularDualBasis c hτ ⟨μ, S, T⟩ * a * c.basis ⟨μ, S, T⟩ =
      Matrix.trace (c.cellRep μ a) • dualCellCenterElem c hτ μ := by
  simp_rw [sum_cellularDualBasis_mul_apply_mul_basis c hτ a μ]
  rw [← Finset.sum_smul]
  rfl

/-- Explicit dual-order cell expansion of the Higman linear map in terms of $\{x_\nu'\}$:
$\sum_i D_i a C_i = \sum_{\nu \in \Lambda} \mathrm{tr}(\rho_\nu(a)) x_\nu'$. -/
theorem higmanLinearMap_basis_eq_sum_dual [∀ μ, DecidableEq (M μ)]
    (c : CellularBasis R A M) {τ : A →ₗ[R] R} (hτ : τ.IsSymmetrizingTrace) (a : A) :
    hτ.higmanLinearMap c.basis a =
      ∑ ν : Λ, Matrix.trace (c.cellRep ν a) • dualCellCenterElem c hτ ν := by
  rw [hτ.higmanLinearMap_apply, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [Fintype.sum_prod_type]
  simp_rw [← cellularDualBasis_def]
  exact sum_sum_cellularDualBasis_mul_apply_mul_basis c hτ a ν

/-- Every value of the Higman linear map lies in $L(A)'$. -/
theorem higmanLinearMap_basis_mem_dualCellCenterSubmodule (c : CellularBasis R A M)
    {τ : A →ₗ[R] R} (hτ : τ.IsSymmetrizingTrace) (a : A) :
    hτ.higmanLinearMap c.basis a ∈ dualCellCenterSubmodule c hτ := by
  classical
  rw [higmanLinearMap_basis_eq_sum_dual c hτ a]
  exact Submodule.sum_mem _ fun ν _ ↦
    Submodule.smul_mem _ _ (dualCellCenterElem_mem_dualCellCenterSubmodule c hτ ν)

/-- Centrality of $x_\mu'$ (Theorem 3.3(1)): $x_\mu' a = a x_\mu'$ for all $a \in A$. -/
theorem dualCellCenterElem_mul_comm (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) (μ : Λ) (a : A) :
    dualCellCenterElem c hτ μ * a = a * dualCellCenterElem c hτ μ := by
  classical
  by_cases hM : Nonempty (M μ)
  · obtain ⟨S⟩ := hM
    rw [dualCellCenterElem_eq_sum c hτ μ S, Finset.sum_mul, Finset.mul_sum]
    have hL : ∀ T : M μ,
        (cellularDualBasis c hτ ⟨μ, S, T⟩ * c.basis ⟨μ, S, T⟩) * a =
          ∑ Y : M μ, c.cellRep μ (c.antiInvolution a).unop Y T •
            (cellularDualBasis c hτ ⟨μ, S, T⟩ * c.basis ⟨μ, S, Y⟩) := fun T ↦ by
      obtain ⟨w, hw, heq⟩ := basis_mul_apply_eq_sum_add_mem_lowerSpan c a μ S T
      rw [mul_assoc, heq, mul_add, cellularDualBasis_mul_mem_lowerSpan_eq_zero c hτ S T hw,
        add_zero, Finset.mul_sum]
      simp_rw [mul_smul_comm]
    have hR : ∀ T : M μ,
        a * (cellularDualBasis c hτ ⟨μ, S, T⟩ * c.basis ⟨μ, S, T⟩) =
          ∑ Y : M μ, c.cellRep μ (c.antiInvolution a).unop T Y •
            (cellularDualBasis c hτ ⟨μ, S, Y⟩ * c.basis ⟨μ, S, T⟩) := fun T ↦ by
      have hexp : a * cellularDualBasis c hτ ⟨μ, S, T⟩ =
          ∑ ε : Λ, ∑ X : M ε, ∑ Y : M ε,
            c.basis.repr (c.basis ⟨ε, X, Y⟩ * a) ⟨μ, S, T⟩ •
              cellularDualBasis c hτ ⟨ε, X, Y⟩ := by
        conv_lhs =>
          rw [← hτ.sum_apply_self_mul_dualBasis c.basis (a * cellularDualBasis c hτ ⟨μ, S, T⟩)]
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun ε _ ↦ ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun X _ ↦ Finset.sum_congr rfl fun Y _ ↦ ?_
        rw [cellularDualBasis_def, ← mul_assoc, hτ.apply_mul_dualBasis]
      rw [← mul_assoc, hexp, Finset.sum_mul, Finset.sum_eq_single μ]
      · simp_rw [Finset.sum_mul, smul_mul_assoc]
        rw [Finset.sum_eq_single S]
        · exact Finset.sum_congr rfl fun Y _ ↦ by
            rw [repr_basis_mul_apply_self c a μ S Y T]
        · intro X _ hXS
          refine Finset.sum_eq_zero fun Y _ ↦ ?_
          obtain ⟨w, hw, heq⟩ := basis_mul_apply_eq_sum_add_mem_lowerSpan c a μ X Y
          have hw0 : c.basis.repr w ⟨μ, S, T⟩ = 0 :=
            c.mem_lowerSpan_iff.mp hw ⟨μ, S, T⟩ (lt_irrefl μ)
          have hsum0 : c.basis.repr (∑ V : M μ,
              c.cellRep μ (c.antiInvolution a).unop V Y • c.basis ⟨μ, X, V⟩) ⟨μ, S, T⟩ = 0 := by
            rw [map_sum, Finset.sum_apply']
            refine Finset.sum_eq_zero fun V _ ↦ ?_
            have hne : (⟨μ, X, V⟩ : Σ ν, M ν × M ν) ≠ ⟨μ, S, T⟩ :=
              fun hEq ↦ hXS (Prod.mk.inj (eq_of_heq (Sigma.mk.inj hEq).2)).1
            simp [hne]
          rw [heq, map_add, Finsupp.add_apply, hsum0, hw0, add_zero, zero_smul]
        · intro hS; exact absurd (Finset.mem_univ S) hS
      · intro ε _ hεμ
        simp_rw [Finset.sum_mul, smul_mul_assoc]
        refine Finset.sum_eq_zero fun X _ ↦ Finset.sum_eq_zero fun Y _ ↦ ?_
        by_cases hlt : μ < ε
        · rw [cellularDualBasis_mul_basis_eq_zero_of_not_le c hτ S T X Y (not_le_of_gt hlt),
            smul_zero]
        · obtain ⟨w, hw, heq⟩ := basis_mul_apply_eq_sum_add_mem_lowerSpan c a ε X Y
          have hw0 : c.basis.repr w ⟨μ, S, T⟩ = 0 := c.mem_lowerSpan_iff.mp hw ⟨μ, S, T⟩ hlt
          have hsum0 : c.basis.repr (∑ V : M ε,
              c.cellRep ε (c.antiInvolution a).unop V Y • c.basis ⟨ε, X, V⟩) ⟨μ, S, T⟩ = 0 := by
            rw [map_sum, Finset.sum_apply']
            refine Finset.sum_eq_zero fun V _ ↦ ?_
            have hne : (⟨ε, X, V⟩ : Σ ν, M ν × M ν) ≠ ⟨μ, S, T⟩ :=
              fun hEq ↦ hεμ (congrArg Sigma.fst hEq)
            simp [hne]
          rw [heq, map_add, Finsupp.add_apply, hsum0, hw0, add_zero, zero_smul]
      · intro hμ; exact absurd (Finset.mem_univ μ) hμ
    simp_rw [hL, hR]
    exact Finset.sum_comm
  · have : IsEmpty (M μ) := not_nonempty_iff.mp hM
    simp

/-- Every generator $x_\mu'$ lies in the center $Z(A)$ (Theorem 3.3(1)). -/
theorem dualCellCenterElem_mem_center (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) (μ : Λ) :
    dualCellCenterElem c hτ μ ∈ Subalgebra.center R A :=
  Subalgebra.mem_center_iff.mpr fun a ↦ (dualCellCenterElem_mul_comm c hτ μ a).symm

/-- $L(A)' \subseteq Z(A)$ as $R$-submodules (Theorem 3.3(1)). -/
theorem dualCellCenterSubmodule_le_center (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) :
    dualCellCenterSubmodule c hτ ≤ (Subalgebra.center R A).toSubmodule := by
  rw [dualCellCenterSubmodule_def, Submodule.span_le]
  rintro x ⟨μ, rfl⟩
  exact dualCellCenterElem_mem_center c hτ μ

/-- Multiplication of $x_\mu'$ by a central element $z \in Z(A)$ remains in $R \cdot x_\mu'$. -/
theorem center_mul_dualCellCenterElem_eq_smul [∀ μ, DecidableEq (M μ)]
    (c : CellularBasis R A M) {τ : A →ₗ[R] R} (hτ : τ.IsSymmetrizingTrace)
    {z : A} (hz : z ∈ Subalgebra.center R A) (μ : Λ) (S : M μ) :
    z * dualCellCenterElem c hτ μ = c.cellRep μ z S S • dualCellCenterElem c hτ μ := by
  rw [← sum_cellularDualBasis_mul_apply_mul_basis c hτ z μ S,
    dualCellCenterElem_eq_sum c hτ μ S, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [← mul_assoc, Subalgebra.mem_center_iff.mp hz (cellularDualBasis c hτ ⟨μ, S, T⟩)]

/-- Multiplication of $x_\mu'$ by a central element $z \in Z(A)$ lies in $L(A)'$. -/
theorem center_mul_dualCellCenterElem_mem (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) {z : A} (hz : z ∈ Subalgebra.center R A) (μ : Λ) :
    z * dualCellCenterElem c hτ μ ∈ dualCellCenterSubmodule c hτ := by
  classical
  by_cases hM : Nonempty (M μ)
  · obtain ⟨S⟩ := hM
    rw [center_mul_dualCellCenterElem_eq_smul c hτ hz μ S]
    exact Submodule.smul_mem _ _ (dualCellCenterElem_mem_dualCellCenterSubmodule c hτ μ)
  · have : IsEmpty (M μ) := not_nonempty_iff.mp hM
    simp [zero_mem]

/-- $L(A)'$ is closed under multiplication by $Z(A)$. -/
theorem center_mul_mem_dualCellCenterSubmodule (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) {z : A} (hz : z ∈ Subalgebra.center R A) {x : A}
    (hx : x ∈ dualCellCenterSubmodule c hτ) : z * x ∈ dualCellCenterSubmodule c hτ := by
  rw [dualCellCenterSubmodule_def] at hx
  induction hx using Submodule.span_induction with
  | mem _ hy =>
    obtain ⟨μ, rfl⟩ := hy
    exact center_mul_dualCellCenterElem_mem c hτ hz μ
  | zero => rw [mul_zero]; exact zero_mem _
  | add _ _ _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul r _ _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx

/-- The dual-order ideal $L(A)'$ inside $Z(A)$ (Theorem 3.3(1)). -/
noncomputable def dualCellCenterIdeal (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) : Ideal (Subalgebra.center R A) where
  carrier := {z : Subalgebra.center R A | (z : A) ∈ dualCellCenterSubmodule c hτ}
  add_mem' ha hb := add_mem ha hb
  zero_mem' := zero_mem _
  smul_mem' a _ hz := center_mul_mem_dualCellCenterSubmodule c hτ a.2 hz

theorem dualCellCenterIdeal_def (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) :
    (dualCellCenterIdeal c hτ : Set (Subalgebra.center R A)) =
      {z : Subalgebra.center R A | (z : A) ∈ dualCellCenterSubmodule c hτ} := (rfl)

@[simp, grind =]
theorem mem_dualCellCenterIdeal_iff (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) (z : Subalgebra.center R A) :
    z ∈ dualCellCenterIdeal c hτ ↔ (z : A) ∈ dualCellCenterSubmodule c hτ := Iff.rfl

/-- Mapping `dualCellCenterIdeal` back into $A$ recovers `dualCellCenterSubmodule`. -/
theorem map_val_dualCellCenterIdeal (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) :
    ((dualCellCenterIdeal c hτ).restrictScalars R).map (Subalgebra.center R A).val.toLinearMap =
      dualCellCenterSubmodule c hτ := by
  refine le_antisymm (fun _ ⟨z, hz, hzx⟩ ↦ hzx ▸ (mem_dualCellCenterIdeal_iff c hτ z).mp hz) ?_
  exact fun x hx ↦ ⟨⟨x, dualCellCenterSubmodule_le_center c hτ hx⟩, hx, rfl⟩

/-- **Theorem 3.3(1)**: The dual-order cellular central ideal $L(A)'$ of $Z(A)$ contains the
Higman ideal $H(A)$. -/
theorem higmanIdeal_le_dualCellCenterIdeal (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) :
    hτ.higmanIdeal c.basis ≤ dualCellCenterIdeal c hτ := by
  intro z hz
  rw [hτ.mem_higmanIdeal_iff] at hz
  obtain ⟨a, ha⟩ := hz
  rw [mem_dualCellCenterIdeal_iff, ← ha, ← hτ.higmanLinearMap_apply c.basis a]
  exact higmanLinearMap_basis_mem_dualCellCenterSubmodule c hτ a

end CenterAndHigman

end Papers.arxiv_0911_4576
