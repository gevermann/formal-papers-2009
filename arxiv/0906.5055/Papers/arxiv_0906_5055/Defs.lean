module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhang Shifang, Zhong Huaijie, Wu Junde,
   "Spectra of Upper-triangular Operator Matrix", arXiv:0906.5055,
   https://arxiv.org/abs/0906.5055. Original paper copyright (c) 2009 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fredholm.EssentialSpectrum
public import PaperLib.Analysis.Fredholm.SingleValuedExtension
public import PaperLib.Analysis.GeneralizedFrame.Shift
public import PaperLib.Analysis.Spectral.GeneralizedDrazin.Basic
public import PaperLib.RingTheory.GeneralizedInverse.Drazin
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import TauCeti.Analysis.Normed.Module.Dual.Adjoint
public import TauCeti.Analysis.Normed.Module.Dual.Spectrum
public import TauCeti.Analysis.Normed.Operator.ApproximatePointSpectrum

import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import TauCeti.Analysis.Fredholm.ClosedRange
import TauCeti.Analysis.Normed.Module.Dual.Functoriality
import TauCeti.Analysis.Normed.Module.Dual.Quotient

/-!
# Upper-Triangular Operator Matrices, Operator Classes, and Spectral Families

Core definitions, operator classes, all 32 operator spectra together with the single-valued
extension defect set, similarity invariance, spectral and boundary inclusion chains, source-errata
shift counterexamples, and Banach-transpose (`ContinuousLinearMap.precomp`) spectral dualities for
$2 \times 2$ upper-triangular operator matrices
$$M_C = \begin{pmatrix} A & C \\ 0 & B \end{pmatrix} \in \mathcal{B}(X \oplus Y),$$
formalized under standard Lean axioms.

## Source correspondence (`main.tex` §1)

* Block operator matrix $M_C$, unipotent factorization, and swapped dual identification
  (`main.tex:28-31, 66-69, 285-293`): `upperTriangularBlock`, `unipotentEquiv`,
  `upperTriangularBlock_factor`, `prodSwapDualEquiv`, `conj_precomp_upperTriangularBlock`.
* Operator classes $G, G_+, G_-, G_l, G_r$, $\Phi, \Phi_+, \Phi_-, \Phi_l, \Phi_r$,
  $\Phi_0, \Phi_+^-, \Phi_-^+, \Phi_{lw}, \Phi_{rw}$,
  $\Phi_b, \Phi_{ab}, \Phi_{sb}, \Phi_{lb}, \Phi_{rb}$, and
  $BF, BW, R_4, R_9, SF_0, M, D$ (`main.tex:98-138, 202-206, 231-241`).
* All 32 spectra $\sigma_*(T)$ and the SVEP failure locus $S(T)$
  (`main.tex:146-169, 217-220, 249-256, 281-283`), canonical upstream bridges, and continuous
  linear equivalence invariance.
* Spectral inclusion chains (1)–(6) (`main.tex:178-190`), counterexamples on
  `InnerProductSpace.lpRightShift ℂ ℂ` and `InnerProductSpace.lpLeftShift ℂ ℂ` for the swapped
  $G_-$ / $G_+$ typo in `main.tex:148-149` and the false inclusion $\sigma_l(T) \subseteq
  \sigma_r(T)$ in `main.tex:190`, and Banach transpose spectral dualities.
-/

namespace Papers.arxiv_0906_5055

open ContinuousLinearMap Set Submodule Module.End Filter
open scoped Topology ENNReal InnerProductSpace

public noncomputable section

/-! ### 1. Block Upper-Triangular Operator Matrix and Dual Swap (`main.tex:28-31, 285-293`) -/

section BlockMatrix

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- The $2 \times 2$ upper-triangular block operator
$M_C = \begin{pmatrix} A & C \\ 0 & B \end{pmatrix}$ on $X \times Y$. -/
def upperTriangularBlock (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    (X × Y) →L[ℂ] (X × Y) :=
  (A.comp (fst ℂ X Y) + C.comp (snd ℂ X Y)).prod (B.comp (snd ℂ X Y))
theorem upperTriangularBlock_def (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    upperTriangularBlock A B C =
      (A.comp (fst ℂ X Y) + C.comp (snd ℂ X Y)).prod (B.comp (snd ℂ X Y)) := (rfl)
@[simp, grind =] theorem upperTriangularBlock_apply (A : X →L[ℂ] X) (B : Y →L[ℂ] Y)
    (C : Y →L[ℂ] X) (p : X × Y) :
    upperTriangularBlock A B C p = (A p.1 + C p.2, B p.2) := (rfl)
theorem upperTriangularBlock_fst (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) (p : X × Y) :
    (upperTriangularBlock A B C p).1 = A p.1 + C p.2 := (rfl)
theorem upperTriangularBlock_snd (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) (p : X × Y) :
    (upperTriangularBlock A B C p).2 = B p.2 := (rfl)
theorem upperTriangularBlock_inl (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) (x : X) :
    upperTriangularBlock A B C (x, 0) = (A x, 0) := by simp
theorem upperTriangularBlock_inr (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) (y : Y) :
    upperTriangularBlock A B C (0, y) = (C y, B y) := by simp
@[simp] theorem upperTriangularBlock_zero_corner (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) :
    upperTriangularBlock A B 0 = A.prodMap B := ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp
theorem upperTriangularBlock_id_id_zero :
    upperTriangularBlock (ContinuousLinearMap.id ℂ X) (ContinuousLinearMap.id ℂ Y) 0 =
      ContinuousLinearMap.id ℂ (X × Y) := ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp
theorem upperTriangularBlock_comp (A₁ A₂ : X →L[ℂ] X) (B₁ B₂ : Y →L[ℂ] Y) (C₁ C₂ : Y →L[ℂ] X) :
    (upperTriangularBlock A₁ B₁ C₁).comp (upperTriangularBlock A₂ B₂ C₂) =
      upperTriangularBlock (A₁.comp A₂) (B₁.comp B₂) (A₁.comp C₂ + C₁.comp B₂) :=
  ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp [add_assoc]
theorem upperTriangularBlock_mul (A₁ A₂ : X →L[ℂ] X) (B₁ B₂ : Y →L[ℂ] Y) (C₁ C₂ : Y →L[ℂ] X) :
    upperTriangularBlock A₁ B₁ C₁ * upperTriangularBlock A₂ B₂ C₂ =
      upperTriangularBlock (A₁ * A₂) (B₁ * B₂) (A₁.comp C₂ + C₁.comp B₂) :=
  upperTriangularBlock_comp A₁ A₂ B₁ B₂ C₁ C₂
theorem upperTriangularBlock_sub_smul_id (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X)
    (μ : ℂ) :
    upperTriangularBlock A B C - μ • ContinuousLinearMap.id ℂ (X × Y) =
      upperTriangularBlock (A - μ • ContinuousLinearMap.id ℂ X)
        (B - μ • ContinuousLinearMap.id ℂ Y) C :=
  ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp [sub_eq_add_neg, add_right_comm]
theorem smul_id_sub_upperTriangularBlock (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X)
    (μ : ℂ) :
    μ • ContinuousLinearMap.id ℂ (X × Y) - upperTriangularBlock A B C =
      upperTriangularBlock (μ • ContinuousLinearMap.id ℂ X - A)
        (μ • ContinuousLinearMap.id ℂ Y - B) (-C) :=
  ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by ext <;> simp; abel

/-- The unipotent upper-triangular continuous linear equivalence
$\begin{pmatrix} I & C \\ 0 & I \end{pmatrix}$ on $X \times Y$. -/
def unipotentEquiv (C : Y →L[ℂ] X) : (X × Y) ≃L[ℂ] (X × Y) :=
  ContinuousLinearEquiv.equivOfInverse
    (upperTriangularBlock (ContinuousLinearMap.id ℂ X) (ContinuousLinearMap.id ℂ Y) C)
    (upperTriangularBlock (ContinuousLinearMap.id ℂ X) (ContinuousLinearMap.id ℂ Y) (-C))
    (fun ⟨_, _⟩ ↦ by simp) (fun ⟨_, _⟩ ↦ by simp)
theorem unipotentEquiv_def (C : Y →L[ℂ] X) :
    unipotentEquiv C = ContinuousLinearEquiv.equivOfInverse
      (upperTriangularBlock (ContinuousLinearMap.id ℂ X) (ContinuousLinearMap.id ℂ Y) C)
      (upperTriangularBlock (ContinuousLinearMap.id ℂ X) (ContinuousLinearMap.id ℂ Y) (-C))
      (fun ⟨_, _⟩ ↦ by simp) (fun ⟨_, _⟩ ↦ by simp) := (rfl)
@[simp, grind =] theorem unipotentEquiv_apply (C : Y →L[ℂ] X) (p : X × Y) :
    unipotentEquiv C p = (p.1 + C p.2, p.2) := (rfl)
theorem coe_unipotentEquiv (C : Y →L[ℂ] X) :
    (unipotentEquiv C : (X × Y) →L[ℂ] (X × Y)) =
      upperTriangularBlock (ContinuousLinearMap.id ℂ X) (ContinuousLinearMap.id ℂ Y) C := (rfl)
@[simp] theorem unipotentEquiv_symm (C : Y →L[ℂ] X) :
    (unipotentEquiv C).symm = unipotentEquiv (-C) := by ext ⟨_, _⟩ <;> simp [unipotentEquiv]

/-- Canonical three-factor decomposition
$M_C = (I \oplus B) \begin{pmatrix} I & C \\ 0 & I \end{pmatrix} (A \oplus I)$. -/
theorem upperTriangularBlock_factor (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    upperTriangularBlock A B C = ((ContinuousLinearMap.id ℂ X).prodMap B).comp
      ((unipotentEquiv C : (X × Y) →L[ℂ] (X × Y)).comp
        (A.prodMap (ContinuousLinearMap.id ℂ Y))) :=
  ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp

end BlockMatrix

/-- Swapped dual continuous linear equivalence $(X \times Y)^* \simeq Y^* \times X^*$,
$\varphi \mapsto (\varphi \circ \mathrm{inr}, \varphi \circ \mathrm{inl})$. -/
def prodSwapDualEquiv (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] :
    StrongDual ℂ (X × Y) ≃L[ℂ] StrongDual ℂ Y × StrongDual ℂ X :=
  ContinuousLinearEquiv.equivOfInverse ((precomp ℂ (inr ℂ X Y)).prod (precomp ℂ (inl ℂ X Y)))
    ((precomp ℂ (fst ℂ X Y)).comp (snd ℂ (StrongDual ℂ Y) (StrongDual ℂ X)) +
      (precomp ℂ (snd ℂ X Y)).comp (fst ℂ (StrongDual ℂ Y) (StrongDual ℂ X)))
    (fun φ ↦ ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ by
      change φ (x, 0) + φ (0, y) = φ (x, y); rw [← map_add]; simp)
    (fun ⟨ψ, χ⟩ ↦ Prod.ext
      (ContinuousLinearMap.ext fun y ↦ by change χ 0 + ψ y = ψ y; simp)
      (ContinuousLinearMap.ext fun x ↦ by change χ x + ψ 0 = χ x; simp))

section ProdSwapDual

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

theorem prodSwapDualEquiv_def :
    (prodSwapDualEquiv X Y : StrongDual ℂ (X × Y) →L[ℂ] StrongDual ℂ Y × StrongDual ℂ X) =
      (precomp ℂ (inr ℂ X Y)).prod (precomp ℂ (inl ℂ X Y)) := (rfl)
@[simp, grind =] theorem prodSwapDualEquiv_apply (φ : StrongDual ℂ (X × Y)) :
    prodSwapDualEquiv X Y φ = (φ.comp (inr ℂ X Y), φ.comp (inl ℂ X Y)) := (rfl)
@[simp, grind =] theorem prodSwapDualEquiv_symm_apply
    (p : StrongDual ℂ Y × StrongDual ℂ X) (xy : X × Y) :
    (prodSwapDualEquiv X Y).symm p xy = p.2 xy.1 + p.1 xy.2 := (rfl)
/-- Conjugating $M_C^*$ by `prodSwapDualEquiv X Y` yields
$\begin{pmatrix} B^* & C^* \\ 0 & A^* \end{pmatrix}$ on $Y^* \times X^*$. -/
theorem conj_precomp_upperTriangularBlock (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    (prodSwapDualEquiv X Y).conjContinuousAlgEquiv (precomp ℂ (upperTriangularBlock A B C)) =
      upperTriangularBlock (precomp ℂ B) (precomp ℂ A) (precomp ℂ C) :=
  ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ Prod.ext
    (ContinuousLinearMap.ext fun _ ↦ by
      simp [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply, add_comm])
    (ContinuousLinearMap.ext fun _ ↦ by simp [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply])

end ProdSwapDual

/-! ### 2. Operator Classes (`main.tex:98-138, 202-206, 231-241`) -/

section OperatorClasses

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Bounded-below operator class $G_+(X, Y)$: injective with closed range. -/
def IsBoundedBelowOp (T : X →L[ℂ] Y) : Prop :=
  Function.Injective T ∧ IsClosed (T.range : Set Y)
theorem isBoundedBelowOp_def (T : X →L[ℂ] Y) :
    IsBoundedBelowOp T = (Function.Injective T ∧ IsClosed (T.range : Set Y)) := (rfl)
@[simp, grind =] theorem isBoundedBelowOp_iff {T : X →L[ℂ] Y} :
    IsBoundedBelowOp T ↔ Function.Injective T ∧ IsClosed (T.range : Set Y) := Iff.rfl
theorem isBoundedBelowOp_iff_exists_pos_norm_le [CompleteSpace X] [CompleteSpace Y]
    {T : X →L[ℂ] Y} :
    IsBoundedBelowOp T ↔ ∃ c : ℝ, 0 < c ∧ ∀ x : X, c * ‖x‖ ≤ ‖T x‖ := by
  rw [isBoundedBelowOp_iff]; constructor
  · rintro ⟨hinj, hclosed⟩; let _ : CompleteSpace T.range := hclosed.completeSpace_coe
    let e : X ≃L[ℂ] T.range := ContinuousLinearEquiv.ofBijective T.rangeRestrict
      (LinearMap.ker_eq_bot.mpr fun x y hxy ↦ hinj (congrArg Subtype.val hxy))
      (LinearMap.range_eq_top.mpr T.surjective_rangeRestrict)
    set M := max ‖(e.symm : T.range →L[ℂ] X)‖ 1
    have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨M⁻¹, inv_pos.mpr hM, fun x ↦ (inv_mul_le_iff₀ hM).mpr ?_⟩
    calc ‖x‖ = ‖e.symm (e x)‖ := by rw [e.symm_apply_apply]
      _ ≤ ‖(e.symm : T.range →L[ℂ] X)‖ * ‖e x‖ := e.symm.toContinuousLinearMap.le_opNorm (e x)
      _ ≤ M * ‖T x‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg (T x))
  · rintro ⟨c, hc, hbound⟩
    have hanti : AntilipschitzWith (Real.toNNReal c⁻¹) T :=
      AntilipschitzWith.of_le_mul_dist fun x y ↦ by
        rw [dist_eq_norm, dist_eq_norm, ← map_sub, Real.coe_toNNReal _ (inv_nonneg.mpr hc.le)]
        exact (le_inv_mul_iff₀ hc).mpr (hbound (x - y))
    refine ⟨hanti.injective, ?_⟩; rw [LinearMap.coe_range (T : X →ₗ[ℂ] Y)]
    exact hanti.isClosed_range T.uniformContinuous
theorem isUnit_iff_bijective [CompleteSpace X] {T : X →L[ℂ] X} :
    IsUnit T ↔ Function.Bijective T := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hbij ↦ ?_⟩
  · subst hu
    have h1 : (↑u⁻¹ : X →L[ℂ] X).comp (↑u : X →L[ℂ] X) = ContinuousLinearMap.id ℂ X := by
      rw [← ContinuousLinearMap.mul_def, Units.inv_mul, ContinuousLinearMap.one_def]
    have h2 : (↑u : X →L[ℂ] X).comp (↑u⁻¹ : X →L[ℂ] X) = ContinuousLinearMap.id ℂ X := by
      rw [← ContinuousLinearMap.mul_def, Units.mul_inv, ContinuousLinearMap.one_def]
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨(↑u⁻¹ : X →L[ℂ] X) y, DFunLike.congr_fun h2 y⟩⟩
    exact (DFunLike.congr_fun h1 x).symm.trans
      ((congrArg (↑u⁻¹ : X →L[ℂ] X) hxy).trans (DFunLike.congr_fun h1 y))
  · obtain ⟨e, he⟩ := T.isInvertible_iff_bijective.mpr hbij
    exact ⟨⟨(e : X →L[ℂ] X), (e.symm : X →L[ℂ] X),
      ContinuousLinearMap.ext e.right_inv, ContinuousLinearMap.ext e.left_inv⟩, he⟩

/-- Left semi-Fredholm operator class $\Phi_l(X, Y)$: closed complemented range and
finite-dimensional kernel. -/
def IsLeftSemiFredholm (T : X →L[ℂ] Y) : Prop :=
  T.range.ClosedComplemented ∧ FiniteDimensional ℂ T.ker
theorem isLeftSemiFredholm_def (T : X →L[ℂ] Y) :
    IsLeftSemiFredholm T = (T.range.ClosedComplemented ∧ FiniteDimensional ℂ T.ker) := (rfl)
@[simp, grind =] theorem isLeftSemiFredholm_iff {T : X →L[ℂ] Y} :
    IsLeftSemiFredholm T ↔ T.range.ClosedComplemented ∧ FiniteDimensional ℂ T.ker := Iff.rfl
theorem isLeftSemiFredholm_iff_isUpperSemiFredholm_and_closedComplemented_range
    [CompleteSpace X] [CompleteSpace Y] {T : X →L[ℂ] Y} :
    IsLeftSemiFredholm T ↔ T.IsUpperSemiFredholm ∧ T.range.ClosedComplemented := by
  rw [isLeftSemiFredholm_iff, isUpperSemiFredholm_iff_isClosed_range_and_finite_ker]
  exact ⟨fun ⟨hc, hk⟩ ↦ ⟨⟨hc.isClosed, hk⟩, hc⟩, fun ⟨⟨_, hk⟩, hc⟩ ↦ ⟨hc, hk⟩⟩
theorem isLowerSemiFredholm_iff_closedComplemented_ker_and_cofg_range
    [CompleteSpace X] [CompleteSpace Y] {T : X →L[ℂ] Y} :
    T.IsLowerSemiFredholm ↔ T.ker.ClosedComplemented ∧ T.range.CoFG := by
  refine ⟨fun h ↦ ⟨h.closedComplemented_ker, h.finite_coker⟩, fun ⟨hker, hcoker⟩ ↦ ?_⟩
  have hc : T.HasClosedFiniteCoker := .of_cofg_range T hcoker
  exact ⟨hc.isStrictMap, hc.isClosed_range, hc.finite_coker, hker⟩

/-- Upper semi-Weyl operator class $\Phi_+^-(X, Y)$. -/
def IsUpperSemiWeyl (T : X →L[ℂ] Y) : Prop := T.IsUpperSemiFredholm ∧ T.extendedIndex ≤ 0
theorem isUpperSemiWeyl_def (T : X →L[ℂ] Y) :
    IsUpperSemiWeyl T = (T.IsUpperSemiFredholm ∧ T.extendedIndex ≤ 0) := (rfl)
@[simp, grind =] theorem isUpperSemiWeyl_iff {T : X →L[ℂ] Y} :
    IsUpperSemiWeyl T ↔ T.IsUpperSemiFredholm ∧ T.extendedIndex ≤ 0 := Iff.rfl
/-- Lower semi-Weyl operator class $\Phi_-^+(X, Y)$. -/
def IsLowerSemiWeyl (T : X →L[ℂ] Y) : Prop := T.HasClosedFiniteCoker ∧ 0 ≤ T.extendedIndex
theorem isLowerSemiWeyl_def (T : X →L[ℂ] Y) :
    IsLowerSemiWeyl T = (T.HasClosedFiniteCoker ∧ 0 ≤ T.extendedIndex) := (rfl)
@[simp, grind =] theorem isLowerSemiWeyl_iff {T : X →L[ℂ] Y} :
    IsLowerSemiWeyl T ↔ T.HasClosedFiniteCoker ∧ 0 ≤ T.extendedIndex := Iff.rfl
/-- Left semi-Weyl operator class $\Phi_{lw}(X, Y)$. -/
def IsLeftSemiWeyl (T : X →L[ℂ] Y) : Prop := IsLeftSemiFredholm T ∧ T.extendedIndex ≤ 0
theorem isLeftSemiWeyl_def (T : X →L[ℂ] Y) :
    IsLeftSemiWeyl T = (IsLeftSemiFredholm T ∧ T.extendedIndex ≤ 0) := (rfl)
@[simp, grind =] theorem isLeftSemiWeyl_iff {T : X →L[ℂ] Y} :
    IsLeftSemiWeyl T ↔ IsLeftSemiFredholm T ∧ T.extendedIndex ≤ 0 := Iff.rfl
/-- Right semi-Weyl operator class $\Phi_{rw}(X, Y)$. -/
def IsRightSemiWeyl (T : X →L[ℂ] Y) : Prop := T.IsLowerSemiFredholm ∧ 0 ≤ T.extendedIndex
theorem isRightSemiWeyl_def (T : X →L[ℂ] Y) :
    IsRightSemiWeyl T = (T.IsLowerSemiFredholm ∧ 0 ≤ T.extendedIndex) := (rfl)
@[simp, grind =] theorem isRightSemiWeyl_iff {T : X →L[ℂ] Y} :
    IsRightSemiWeyl T ↔ T.IsLowerSemiFredholm ∧ 0 ≤ T.extendedIndex := Iff.rfl

/-- Upper semi-Browder operator class $\Phi_{ab}(X)$. -/
def IsUpperSemiBrowder (T : X →L[ℂ] X) : Prop :=
  T.IsUpperSemiFredholm ∧ Module.End.HasFiniteAscent T.toLinearMap
theorem isUpperSemiBrowder_def (T : X →L[ℂ] X) :
    IsUpperSemiBrowder T = (T.IsUpperSemiFredholm ∧ HasFiniteAscent T.toLinearMap) := (rfl)
@[simp, grind =] theorem isUpperSemiBrowder_iff {T : X →L[ℂ] X} :
    IsUpperSemiBrowder T ↔ T.IsUpperSemiFredholm ∧ HasFiniteAscent T.toLinearMap := Iff.rfl
/-- Lower semi-Browder operator class $\Phi_{sb}(X)$. -/
def IsLowerSemiBrowder (T : X →L[ℂ] X) : Prop :=
  T.HasClosedFiniteCoker ∧ Module.End.HasFiniteDescent T.toLinearMap
theorem isLowerSemiBrowder_def (T : X →L[ℂ] X) :
    IsLowerSemiBrowder T = (T.HasClosedFiniteCoker ∧ HasFiniteDescent T.toLinearMap) := (rfl)
@[simp, grind =] theorem isLowerSemiBrowder_iff {T : X →L[ℂ] X} :
    IsLowerSemiBrowder T ↔ T.HasClosedFiniteCoker ∧ HasFiniteDescent T.toLinearMap := Iff.rfl
/-- Left semi-Browder operator class $\Phi_{lb}(X)$. -/
def IsLeftSemiBrowder (T : X →L[ℂ] X) : Prop :=
  IsLeftSemiFredholm T ∧ Module.End.HasFiniteAscent T.toLinearMap
theorem isLeftSemiBrowder_def (T : X →L[ℂ] X) :
    IsLeftSemiBrowder T = (IsLeftSemiFredholm T ∧ HasFiniteAscent T.toLinearMap) := (rfl)
@[simp, grind =] theorem isLeftSemiBrowder_iff {T : X →L[ℂ] X} :
    IsLeftSemiBrowder T ↔ IsLeftSemiFredholm T ∧ HasFiniteAscent T.toLinearMap := Iff.rfl
/-- Right semi-Browder operator class $\Phi_{rb}(X)$. -/
def IsRightSemiBrowder (T : X →L[ℂ] X) : Prop :=
  T.IsLowerSemiFredholm ∧ Module.End.HasFiniteDescent T.toLinearMap
theorem isRightSemiBrowder_def (T : X →L[ℂ] X) :
    IsRightSemiBrowder T = (T.IsLowerSemiFredholm ∧ HasFiniteDescent T.toLinearMap) := (rfl)
@[simp, grind =] theorem isRightSemiBrowder_iff {T : X →L[ℂ] X} :
    IsRightSemiBrowder T ↔ T.IsLowerSemiFredholm ∧ HasFiniteDescent T.toLinearMap := Iff.rfl

/-- B-Fredholm operator class $BF(X)$: topological direct sum $T = T_1 \oplus T_2$ with $T_1$
Fredholm and $T_2$ nilpotent. -/
def IsBFredholm (T : X →L[ℂ] X) : Prop :=
  ∃ M N : Submodule ℂ X, M.IsTopCompl N ∧
    ∃ (hM : ∀ x ∈ M, T x ∈ M) (hN : ∀ x ∈ N, T x ∈ N),
      (T.restrict hM).IsFredholm ∧ IsNilpotent (T.restrict hN)
theorem isBFredholm_def (T : X →L[ℂ] X) :
    IsBFredholm T = (∃ M N : Submodule ℂ X, M.IsTopCompl N ∧
      ∃ (hM : ∀ x ∈ M, T x ∈ M) (hN : ∀ x ∈ N, T x ∈ N),
        (T.restrict hM).IsFredholm ∧ IsNilpotent (T.restrict hN)) := (rfl)
@[simp, grind =] theorem isBFredholm_iff {T : X →L[ℂ] X} :
    IsBFredholm T ↔ ∃ M N : Submodule ℂ X, M.IsTopCompl N ∧
      ∃ (hM : ∀ x ∈ M, T x ∈ M) (hN : ∀ x ∈ N, T x ∈ N),
        (T.restrict hM).IsFredholm ∧ IsNilpotent (T.restrict hN) := Iff.rfl
/-- B-Weyl operator class $BW(X)$: topological direct sum $T = T_1 \oplus T_2$ with $T_1$ Weyl
and $T_2$ nilpotent. -/
def IsBWeyl (T : X →L[ℂ] X) : Prop :=
  ∃ M N : Submodule ℂ X, M.IsTopCompl N ∧
    ∃ (hM : ∀ x ∈ M, T x ∈ M) (hN : ∀ x ∈ N, T x ∈ N),
      (T.restrict hM).IsWeyl ∧ IsNilpotent (T.restrict hN)
theorem isBWeyl_def (T : X →L[ℂ] X) :
    IsBWeyl T = (∃ M N : Submodule ℂ X, M.IsTopCompl N ∧
      ∃ (hM : ∀ x ∈ M, T x ∈ M) (hN : ∀ x ∈ N, T x ∈ N),
        (T.restrict hM).IsWeyl ∧ IsNilpotent (T.restrict hN)) := (rfl)
@[simp, grind =] theorem isBWeyl_iff {T : X →L[ℂ] X} :
    IsBWeyl T ↔ ∃ M N : Submodule ℂ X, M.IsTopCompl N ∧
      ∃ (hM : ∀ x ∈ M, T x ∈ M) (hN : ∀ x ∈ N, T x ∈ N),
        (T.restrict hM).IsWeyl ∧ IsNilpotent (T.restrict hN) := Iff.rfl

/-- Right Drazin operator class $R_4(X)$: finite descent $d = \mathrm{des}(T)$ and closed
$R(T^d)$. -/
def IsRightDrazin (T : X →L[ℂ] X) : Prop :=
  Module.End.HasFiniteDescent T.toLinearMap ∧
    IsClosed ((LinearMap.range ((T.toLinearMap : Module.End ℂ X) ^
      (Module.End.descent T.toLinearMap).toNat) : Submodule ℂ X) : Set X)
theorem isRightDrazin_def (T : X →L[ℂ] X) :
    IsRightDrazin T = (HasFiniteDescent T.toLinearMap ∧ IsClosed ((LinearMap.range
      ((T.toLinearMap : Module.End ℂ X) ^ (descent T.toLinearMap).toNat) : Submodule ℂ X) :
        Set X)) := (rfl)
@[simp, grind =] theorem isRightDrazin_iff {T : X →L[ℂ] X} :
    IsRightDrazin T ↔ HasFiniteDescent T.toLinearMap ∧ IsClosed ((LinearMap.range
      ((T.toLinearMap : Module.End ℂ X) ^ (descent T.toLinearMap).toNat) : Submodule ℂ X) :
        Set X) := Iff.rfl
/-- Left Drazin operator class $R_9(X)$: finite ascent $a = \mathrm{asc}(T)$ and closed
$R(T^{a+1})$. -/
def IsLeftDrazin (T : X →L[ℂ] X) : Prop :=
  Module.End.HasFiniteAscent T.toLinearMap ∧
    IsClosed ((LinearMap.range ((T.toLinearMap : Module.End ℂ X) ^
      ((Module.End.ascent T.toLinearMap).toNat + 1)) : Submodule ℂ X) : Set X)
theorem isLeftDrazin_def (T : X →L[ℂ] X) :
    IsLeftDrazin T = (HasFiniteAscent T.toLinearMap ∧ IsClosed ((LinearMap.range
      ((T.toLinearMap : Module.End ℂ X) ^ ((ascent T.toLinearMap).toNat + 1)) : Submodule ℂ X) :
        Set X)) := (rfl)
@[simp, grind =] theorem isLeftDrazin_iff {T : X →L[ℂ] X} :
    IsLeftDrazin T ↔ HasFiniteAscent T.toLinearMap ∧ IsClosed ((LinearMap.range
      ((T.toLinearMap : Module.End ℂ X) ^ ((ascent T.toLinearMap).toNat + 1)) : Submodule ℂ X) :
        Set X) := Iff.rfl

/-- Operator class $SF_0(X, Y)$: semi-Fredholm with $\alpha(T) = 0$ or $\beta(T) = 0$. -/
def IsSF0 (T : X →L[ℂ] Y) : Prop :=
  (T.IsUpperSemiFredholm ∨ T.HasClosedFiniteCoker) ∧ (T.ker = ⊥ ∨ T.range = ⊤)
theorem isSF0_def (T : X →L[ℂ] Y) :
    IsSF0 T =
      ((T.IsUpperSemiFredholm ∨ T.HasClosedFiniteCoker) ∧ (T.ker = ⊥ ∨ T.range = ⊤)) := (rfl)
@[simp, grind =] theorem isSF0_iff {T : X →L[ℂ] Y} :
    IsSF0 T ↔ (T.IsUpperSemiFredholm ∨ T.HasClosedFiniteCoker) ∧ (T.ker = ⊥ ∨ T.range = ⊤) :=
  Iff.rfl
theorem isSF0_iff_nullity_or_deficiency {T : X →L[ℂ] Y} :
    IsSF0 T ↔
      (T.IsUpperSemiFredholm ∨ T.HasClosedFiniteCoker) ∧ (T.nullity = 0 ∨ T.deficiency = 0) := by
  rw [isSF0_iff, nullity_eq_zero_iff, deficiency_eq_zero_iff]
/-- Operator class $M(X, Y)$: left or right invertible. -/
def IsOneSidedInvertible (T : X →L[ℂ] Y) : Prop := T.HasLeftInverse ∨ T.HasRightInverse
theorem isOneSidedInvertible_def (T : X →L[ℂ] Y) :
    IsOneSidedInvertible T = (T.HasLeftInverse ∨ T.HasRightInverse) := (rfl)
@[simp, grind =] theorem isOneSidedInvertible_iff {T : X →L[ℂ] Y} :
    IsOneSidedInvertible T ↔ T.HasLeftInverse ∨ T.HasRightInverse := Iff.rfl
/-- Semi-regular operator class $D(X)$: closed range and $\ker T \subseteq \bigcap_{n=1}^\infty
R(T^n)$. -/
def IsSemiRegular (T : X →L[ℂ] X) : Prop :=
  IsClosed (T.range : Set X) ∧
    T.ker ≤ ⨅ n : ℕ, LinearMap.range ((T.toLinearMap : Module.End ℂ X) ^ (n + 1))
theorem isSemiRegular_def (T : X →L[ℂ] X) :
    IsSemiRegular T = (IsClosed (T.range : Set X) ∧
      T.ker ≤ ⨅ n : ℕ, LinearMap.range ((T.toLinearMap : Module.End ℂ X) ^ (n + 1))) := (rfl)
@[simp, grind =] theorem isSemiRegular_iff {T : X →L[ℂ] X} :
    IsSemiRegular T ↔ IsClosed (T.range : Set X) ∧
      T.ker ≤ ⨅ n : ℕ, LinearMap.range ((T.toLinearMap : Module.End ℂ X) ^ (n + 1)) := Iff.rfl
theorem isSemiRegular_iff_hyperrange {T : X →L[ℂ] X} :
    IsSemiRegular T ↔ IsClosed (T.range : Set X) ∧ T.ker ≤ T.hyperrange := by
  rw [isSemiRegular_iff, hyperrange_def]
  refine and_congr_right' ⟨fun h x hx ↦ (Submodule.mem_iInf _).mpr fun n ↦ ?_,
    fun h x hx ↦ (Submodule.mem_iInf _).mpr fun n ↦ (Submodule.mem_iInf _).mp (h hx) (n + 1)⟩
  rcases n with _ | n
  · simp
  · exact (Submodule.mem_iInf _).mp (h hx) n

end OperatorClasses

/-! ### 3. All 32 Operator Spectra and the SVEP Defect Set
(`main.tex:146-169, 217-220, 249-256, 281-283`) -/

section Spectra

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The spectrum $\sigma(T)$. -/
def spec (T : X →L[ℂ] X) : Set ℂ := {μ : ℂ | ¬ IsUnit (T - μ • ContinuousLinearMap.id ℂ X)}
theorem spec_def (T : X →L[ℂ] X) :
    spec T = {μ : ℂ | ¬ IsUnit (T - μ • ContinuousLinearMap.id ℂ X)} := (rfl)
@[simp, grind =] theorem mem_spec_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ spec T ↔ ¬ IsUnit (T - μ • ContinuousLinearMap.id ℂ X) := Iff.rfl
/-- The approximate point spectrum $\sigma_a(T)$. -/
def approxPointSpec (T : X →L[ℂ] X) : Set ℂ :=
  {μ : ℂ | ¬ IsBoundedBelowOp (T - μ • ContinuousLinearMap.id ℂ X)}
theorem approxPointSpec_def (T : X →L[ℂ] X) :
    approxPointSpec T = {μ : ℂ | ¬ IsBoundedBelowOp (T - μ • ContinuousLinearMap.id ℂ X)} := (rfl)
@[simp, grind =] theorem mem_approxPointSpec_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ approxPointSpec T ↔ ¬ IsBoundedBelowOp (T - μ • ContinuousLinearMap.id ℂ X) := Iff.rfl
/-- The defect (surjectivity) spectrum $\sigma_{su}(T)$. -/
def defectSpec (T : X →L[ℂ] X) : Set ℂ :=
  {μ : ℂ | ¬ Function.Surjective (T - μ • ContinuousLinearMap.id ℂ X)}
theorem defectSpec_def (T : X →L[ℂ] X) :
    defectSpec T = {μ : ℂ | ¬ Function.Surjective (T - μ • ContinuousLinearMap.id ℂ X)} := (rfl)
@[simp, grind =] theorem mem_defectSpec_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ defectSpec T ↔ ¬ Function.Surjective (T - μ • ContinuousLinearMap.id ℂ X) := Iff.rfl
/-- The left spectrum $\sigma_l(T)$. -/
def leftSpec (T : X →L[ℂ] X) : Set ℂ :=
  {μ : ℂ | ¬ (T - μ • ContinuousLinearMap.id ℂ X).HasLeftInverse}
theorem leftSpec_def (T : X →L[ℂ] X) :
    leftSpec T = {μ : ℂ | ¬ (T - μ • ContinuousLinearMap.id ℂ X).HasLeftInverse} := (rfl)
@[simp, grind =] theorem mem_leftSpec_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ leftSpec T ↔ ¬ (T - μ • ContinuousLinearMap.id ℂ X).HasLeftInverse := Iff.rfl
/-- The right spectrum $\sigma_r(T)$. -/
def rightSpec (T : X →L[ℂ] X) : Set ℂ :=
  {μ : ℂ | ¬ (T - μ • ContinuousLinearMap.id ℂ X).HasRightInverse}
theorem rightSpec_def (T : X →L[ℂ] X) :
    rightSpec T = {μ : ℂ | ¬ (T - μ • ContinuousLinearMap.id ℂ X).HasRightInverse} := (rfl)
@[simp, grind =] theorem mem_rightSpec_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ rightSpec T ↔ ¬ (T - μ • ContinuousLinearMap.id ℂ X).HasRightInverse := Iff.rfl

/-- The Fredholm essential spectrum $\sigma_e(T)$. -/
def essentialSpec (T : X →L[ℂ] X) : Set ℂ :=
  {μ : ℂ | ¬ (T - μ • ContinuousLinearMap.id ℂ X).IsFredholm}
theorem essentialSpec_def (T : X →L[ℂ] X) :
    essentialSpec T = {μ : ℂ | ¬ (T - μ • ContinuousLinearMap.id ℂ X).IsFredholm} := (rfl)
@[simp, grind =] theorem mem_essentialSpec_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ essentialSpec T ↔ ¬ (T - μ • ContinuousLinearMap.id ℂ X).IsFredholm := Iff.rfl
/-- The upper semi-Fredholm spectrum $\sigma_{SF+}(T)$. -/
def upperSemiFredholmSpec (T : X →L[ℂ] X) : Set ℂ :=
  {μ : ℂ | ¬ (T - μ • ContinuousLinearMap.id ℂ X).IsUpperSemiFredholm}
theorem upperSemiFredholmSpec_def (T : X →L[ℂ] X) :
    upperSemiFredholmSpec T =
      {μ : ℂ | ¬ (T - μ • ContinuousLinearMap.id ℂ X).IsUpperSemiFredholm} := (rfl)
@[simp, grind =] theorem mem_upperSemiFredholmSpec_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ upperSemiFredholmSpec T ↔
      ¬ (T - μ • ContinuousLinearMap.id ℂ X).IsUpperSemiFredholm := Iff.rfl
/-- The lower semi-Fredholm spectrum $\sigma_{SF-}(T)$. -/
def lowerSemiFredholmSpec (T : X →L[ℂ] X) : Set ℂ :=
  {μ : ℂ | ¬ (T - μ • ContinuousLinearMap.id ℂ X).HasClosedFiniteCoker}
theorem lowerSemiFredholmSpec_def (T : X →L[ℂ] X) :
    lowerSemiFredholmSpec T =
      {μ : ℂ | ¬ (T - μ • ContinuousLinearMap.id ℂ X).HasClosedFiniteCoker} := (rfl)
@[simp, grind =] theorem mem_lowerSemiFredholmSpec_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ lowerSemiFredholmSpec T ↔
      ¬ (T - μ • ContinuousLinearMap.id ℂ X).HasClosedFiniteCoker := Iff.rfl
/-- The left semi-Fredholm spectrum $\sigma_{le}(T)$. -/
def leftSemiFredholmSpec (T : X →L[ℂ] X) : Set ℂ :=
  {μ : ℂ | ¬ IsLeftSemiFredholm (T - μ • ContinuousLinearMap.id ℂ X)}
theorem leftSemiFredholmSpec_def (T : X →L[ℂ] X) :
    leftSemiFredholmSpec T =
      {μ : ℂ | ¬ IsLeftSemiFredholm (T - μ • ContinuousLinearMap.id ℂ X)} := (rfl)
@[simp, grind =] theorem mem_leftSemiFredholmSpec_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ leftSemiFredholmSpec T ↔
      ¬ IsLeftSemiFredholm (T - μ • ContinuousLinearMap.id ℂ X) := Iff.rfl
/-- The right semi-Fredholm spectrum $\sigma_{re}(T)$. -/
def rightSemiFredholmSpec (T : X →L[ℂ] X) : Set ℂ :=
  {μ : ℂ | ¬ (T - μ • ContinuousLinearMap.id ℂ X).IsLowerSemiFredholm}
theorem rightSemiFredholmSpec_def (T : X →L[ℂ] X) :
    rightSemiFredholmSpec T =
      {μ : ℂ | ¬ (T - μ • ContinuousLinearMap.id ℂ X).IsLowerSemiFredholm} := (rfl)
@[simp, grind =] theorem mem_rightSemiFredholmSpec_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ rightSemiFredholmSpec T ↔
      ¬ (T - μ • ContinuousLinearMap.id ℂ X).IsLowerSemiFredholm := Iff.rfl

/-- The Weyl spectrum $\sigma_w(T)$. -/
def weylSpec (T : X →L[ℂ] X) : Set ℂ := {μ : ℂ | ¬ (T - μ • ContinuousLinearMap.id ℂ X).IsWeyl}
theorem weylSpec_def (T : X →L[ℂ] X) :
    weylSpec T = {μ : ℂ | ¬ (T - μ • ContinuousLinearMap.id ℂ X).IsWeyl} := (rfl)
@[simp, grind =] theorem mem_weylSpec_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ weylSpec T ↔ ¬ (T - μ • ContinuousLinearMap.id ℂ X).IsWeyl := Iff.rfl
/-- The upper semi-Weyl spectrum $\sigma_{aw}(T)$. -/
def upperSemiWeylSpec (T : X →L[ℂ] X) : Set ℂ :=
  {μ : ℂ | ¬ IsUpperSemiWeyl (T - μ • ContinuousLinearMap.id ℂ X)}
theorem upperSemiWeylSpec_def (T : X →L[ℂ] X) :
    upperSemiWeylSpec T =
      {μ : ℂ | ¬ IsUpperSemiWeyl (T - μ • ContinuousLinearMap.id ℂ X)} := (rfl)
@[simp, grind =] theorem mem_upperSemiWeylSpec_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ upperSemiWeylSpec T ↔ ¬ IsUpperSemiWeyl (T - μ • ContinuousLinearMap.id ℂ X) := Iff.rfl
/-- The lower semi-Weyl spectrum $\sigma_{sw}(T)$. -/
def lowerSemiWeylSpec (T : X →L[ℂ] X) : Set ℂ :=
  {μ : ℂ | ¬ IsLowerSemiWeyl (T - μ • ContinuousLinearMap.id ℂ X)}
theorem lowerSemiWeylSpec_def (T : X →L[ℂ] X) :
    lowerSemiWeylSpec T =
      {μ : ℂ | ¬ IsLowerSemiWeyl (T - μ • ContinuousLinearMap.id ℂ X)} := (rfl)
@[simp, grind =] theorem mem_lowerSemiWeylSpec_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ lowerSemiWeylSpec T ↔ ¬ IsLowerSemiWeyl (T - μ • ContinuousLinearMap.id ℂ X) := Iff.rfl
/-- The left semi-Weyl spectrum $\sigma_{lw}(T)$. -/
def leftSemiWeylSpec (T : X →L[ℂ] X) : Set ℂ :=
  {μ : ℂ | ¬ IsLeftSemiWeyl (T - μ • ContinuousLinearMap.id ℂ X)}
theorem leftSemiWeylSpec_def (T : X →L[ℂ] X) :
    leftSemiWeylSpec T = {μ : ℂ | ¬ IsLeftSemiWeyl (T - μ • ContinuousLinearMap.id ℂ X)} := (rfl)
@[simp, grind =] theorem mem_leftSemiWeylSpec_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ leftSemiWeylSpec T ↔ ¬ IsLeftSemiWeyl (T - μ • ContinuousLinearMap.id ℂ X) := Iff.rfl
/-- The right semi-Weyl spectrum $\sigma_{rw}(T)$. -/
def rightSemiWeylSpec (T : X →L[ℂ] X) : Set ℂ :=
  {μ : ℂ | ¬ IsRightSemiWeyl (T - μ • ContinuousLinearMap.id ℂ X)}
theorem rightSemiWeylSpec_def (T : X →L[ℂ] X) :
    rightSemiWeylSpec T =
      {μ : ℂ | ¬ IsRightSemiWeyl (T - μ • ContinuousLinearMap.id ℂ X)} := (rfl)
@[simp, grind =] theorem mem_rightSemiWeylSpec_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ rightSemiWeylSpec T ↔ ¬ IsRightSemiWeyl (T - μ • ContinuousLinearMap.id ℂ X) := Iff.rfl

/-- The Browder spectrum $\sigma_b(T)$. -/
def browderSpec (T : X →L[ℂ] X) : Set ℂ :=
  {μ : ℂ | ¬ (T - μ • ContinuousLinearMap.id ℂ X).IsBrowder}
theorem browderSpec_def (T : X →L[ℂ] X) :
    browderSpec T = {μ : ℂ | ¬ (T - μ • ContinuousLinearMap.id ℂ X).IsBrowder} := (rfl)
@[simp, grind =] theorem mem_browderSpec_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ browderSpec T ↔ ¬ (T - μ • ContinuousLinearMap.id ℂ X).IsBrowder := Iff.rfl
/-- The upper semi-Browder spectrum $\sigma_{ab}(T)$. -/
def upperSemiBrowderSpec (T : X →L[ℂ] X) : Set ℂ :=
  {μ : ℂ | ¬ IsUpperSemiBrowder (T - μ • ContinuousLinearMap.id ℂ X)}
theorem upperSemiBrowderSpec_def (T : X →L[ℂ] X) :
    upperSemiBrowderSpec T =
      {μ : ℂ | ¬ IsUpperSemiBrowder (T - μ • ContinuousLinearMap.id ℂ X)} := (rfl)
@[simp, grind =] theorem mem_upperSemiBrowderSpec_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ upperSemiBrowderSpec T ↔
      ¬ IsUpperSemiBrowder (T - μ • ContinuousLinearMap.id ℂ X) := Iff.rfl
/-- The lower semi-Browder spectrum $\sigma_{sb}(T)$. -/
def lowerSemiBrowderSpec (T : X →L[ℂ] X) : Set ℂ :=
  {μ : ℂ | ¬ IsLowerSemiBrowder (T - μ • ContinuousLinearMap.id ℂ X)}
theorem lowerSemiBrowderSpec_def (T : X →L[ℂ] X) :
    lowerSemiBrowderSpec T =
      {μ : ℂ | ¬ IsLowerSemiBrowder (T - μ • ContinuousLinearMap.id ℂ X)} := (rfl)
@[simp, grind =] theorem mem_lowerSemiBrowderSpec_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ lowerSemiBrowderSpec T ↔
      ¬ IsLowerSemiBrowder (T - μ • ContinuousLinearMap.id ℂ X) := Iff.rfl
/-- The left semi-Browder spectrum $\sigma_{lb}(T)$. -/
def leftSemiBrowderSpec (T : X →L[ℂ] X) : Set ℂ :=
  {μ : ℂ | ¬ IsLeftSemiBrowder (T - μ • ContinuousLinearMap.id ℂ X)}
theorem leftSemiBrowderSpec_def (T : X →L[ℂ] X) :
    leftSemiBrowderSpec T =
      {μ : ℂ | ¬ IsLeftSemiBrowder (T - μ • ContinuousLinearMap.id ℂ X)} := (rfl)
@[simp, grind =] theorem mem_leftSemiBrowderSpec_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ leftSemiBrowderSpec T ↔
      ¬ IsLeftSemiBrowder (T - μ • ContinuousLinearMap.id ℂ X) := Iff.rfl
/-- The right semi-Browder spectrum $\sigma_{rb}(T)$. -/
def rightSemiBrowderSpec (T : X →L[ℂ] X) : Set ℂ :=
  {μ : ℂ | ¬ IsRightSemiBrowder (T - μ • ContinuousLinearMap.id ℂ X)}
theorem rightSemiBrowderSpec_def (T : X →L[ℂ] X) :
    rightSemiBrowderSpec T =
      {μ : ℂ | ¬ IsRightSemiBrowder (T - μ • ContinuousLinearMap.id ℂ X)} := (rfl)
@[simp, grind =] theorem mem_rightSemiBrowderSpec_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ rightSemiBrowderSpec T ↔
      ¬ IsRightSemiBrowder (T - μ • ContinuousLinearMap.id ℂ X) := Iff.rfl

/-- The Kato spectrum $\sigma_K(T)$. -/
def katoSpec (T : X →L[ℂ] X) : Set ℂ :=
  {μ : ℂ | ¬ ((T - μ • ContinuousLinearMap.id ℂ X).IsUpperSemiFredholm ∨
    (T - μ • ContinuousLinearMap.id ℂ X).HasClosedFiniteCoker)}
theorem katoSpec_def (T : X →L[ℂ] X) :
    katoSpec T = {μ : ℂ | ¬ ((T - μ • ContinuousLinearMap.id ℂ X).IsUpperSemiFredholm ∨
      (T - μ • ContinuousLinearMap.id ℂ X).HasClosedFiniteCoker)} := (rfl)
@[simp, grind =] theorem mem_katoSpec_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ katoSpec T ↔ ¬ ((T - μ • ContinuousLinearMap.id ℂ X).IsUpperSemiFredholm ∨
      (T - μ • ContinuousLinearMap.id ℂ X).HasClosedFiniteCoker) := Iff.rfl
/-- The third Kato spectrum $\sigma_{K_3}(T)$. -/
def thirdKatoSpec (T : X →L[ℂ] X) : Set ℂ :=
  {μ : ℂ | ¬ (IsLeftSemiFredholm (T - μ • ContinuousLinearMap.id ℂ X) ∨
    (T - μ • ContinuousLinearMap.id ℂ X).IsLowerSemiFredholm)}
theorem thirdKatoSpec_def (T : X →L[ℂ] X) :
    thirdKatoSpec T = {μ : ℂ | ¬ (IsLeftSemiFredholm (T - μ • ContinuousLinearMap.id ℂ X) ∨
      (T - μ • ContinuousLinearMap.id ℂ X).IsLowerSemiFredholm)} := (rfl)
@[simp, grind =] theorem mem_thirdKatoSpec_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ thirdKatoSpec T ↔ ¬ (IsLeftSemiFredholm (T - μ • ContinuousLinearMap.id ℂ X) ∨
      (T - μ • ContinuousLinearMap.id ℂ X).IsLowerSemiFredholm) := Iff.rfl
/-- The Drazin spectrum $\sigma_D(T)$. -/
def drazinSpec (T : X →L[ℂ] X) : Set ℂ :=
  {μ : ℂ | ¬ IsDrazinInvertible (T - μ • ContinuousLinearMap.id ℂ X)}
theorem drazinSpec_def (T : X →L[ℂ] X) :
    drazinSpec T = {μ : ℂ | ¬ IsDrazinInvertible (T - μ • ContinuousLinearMap.id ℂ X)} := (rfl)
@[simp, grind =] theorem mem_drazinSpec_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ drazinSpec T ↔ ¬ IsDrazinInvertible (T - μ • ContinuousLinearMap.id ℂ X) := Iff.rfl
/-- The ascent spectrum $\sigma_{asc}(T)$. -/
def ascentSpec (T : X →L[ℂ] X) : Set ℂ :=
  {μ : ℂ | ¬ Module.End.HasFiniteAscent (T - μ • ContinuousLinearMap.id ℂ X).toLinearMap}
theorem ascentSpec_def (T : X →L[ℂ] X) :
    ascentSpec T =
      {μ : ℂ | ¬ HasFiniteAscent (T - μ • ContinuousLinearMap.id ℂ X).toLinearMap} := (rfl)
@[simp, grind =] theorem mem_ascentSpec_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ ascentSpec T ↔
      ¬ HasFiniteAscent (T - μ • ContinuousLinearMap.id ℂ X).toLinearMap := Iff.rfl
theorem mem_ascentSpec_iff_ascent_eq_top {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ ascentSpec T ↔ ascent (T - μ • ContinuousLinearMap.id ℂ X).toLinearMap = ⊤ :=
  (ascent_eq_top_iff _).symm
/-- The descent spectrum $\sigma_{des}(T)$. -/
def descentSpec (T : X →L[ℂ] X) : Set ℂ :=
  {μ : ℂ | ¬ Module.End.HasFiniteDescent (T - μ • ContinuousLinearMap.id ℂ X).toLinearMap}
theorem descentSpec_def (T : X →L[ℂ] X) :
    descentSpec T =
      {μ : ℂ | ¬ HasFiniteDescent (T - μ • ContinuousLinearMap.id ℂ X).toLinearMap} := (rfl)
@[simp, grind =] theorem mem_descentSpec_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ descentSpec T ↔
      ¬ HasFiniteDescent (T - μ • ContinuousLinearMap.id ℂ X).toLinearMap := Iff.rfl
theorem mem_descentSpec_iff_descent_eq_top {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ descentSpec T ↔ descent (T - μ • ContinuousLinearMap.id ℂ X).toLinearMap = ⊤ :=
  (descent_eq_top_iff _).symm

/-- The B-Fredholm spectrum $\sigma_{BF}(T)$. -/
def bFredholmSpec (T : X →L[ℂ] X) : Set ℂ :=
  {μ : ℂ | ¬ IsBFredholm (T - μ • ContinuousLinearMap.id ℂ X)}
theorem bFredholmSpec_def (T : X →L[ℂ] X) :
    bFredholmSpec T = {μ : ℂ | ¬ IsBFredholm (T - μ • ContinuousLinearMap.id ℂ X)} := (rfl)
@[simp, grind =] theorem mem_bFredholmSpec_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ bFredholmSpec T ↔ ¬ IsBFredholm (T - μ • ContinuousLinearMap.id ℂ X) := Iff.rfl
/-- The B-Weyl spectrum $\sigma_{BW}(T)$. -/
def bWeylSpec (T : X →L[ℂ] X) : Set ℂ :=
  {μ : ℂ | ¬ IsBWeyl (T - μ • ContinuousLinearMap.id ℂ X)}
theorem bWeylSpec_def (T : X →L[ℂ] X) :
    bWeylSpec T = {μ : ℂ | ¬ IsBWeyl (T - μ • ContinuousLinearMap.id ℂ X)} := (rfl)
@[simp, grind =] theorem mem_bWeylSpec_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ bWeylSpec T ↔ ¬ IsBWeyl (T - μ • ContinuousLinearMap.id ℂ X) := Iff.rfl
/-- The right Drazin spectrum $\sigma_{rD}(T)$. -/
def rightDrazinSpec (T : X →L[ℂ] X) : Set ℂ :=
  {μ : ℂ | ¬ IsRightDrazin (T - μ • ContinuousLinearMap.id ℂ X)}
theorem rightDrazinSpec_def (T : X →L[ℂ] X) :
    rightDrazinSpec T = {μ : ℂ | ¬ IsRightDrazin (T - μ • ContinuousLinearMap.id ℂ X)} := (rfl)
@[simp, grind =] theorem mem_rightDrazinSpec_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ rightDrazinSpec T ↔ ¬ IsRightDrazin (T - μ • ContinuousLinearMap.id ℂ X) := Iff.rfl
/-- The left Drazin spectrum $\sigma_{lD}(T)$. -/
def leftDrazinSpec (T : X →L[ℂ] X) : Set ℂ :=
  {μ : ℂ | ¬ IsLeftDrazin (T - μ • ContinuousLinearMap.id ℂ X)}
theorem leftDrazinSpec_def (T : X →L[ℂ] X) :
    leftDrazinSpec T = {μ : ℂ | ¬ IsLeftDrazin (T - μ • ContinuousLinearMap.id ℂ X)} := (rfl)
@[simp, grind =] theorem mem_leftDrazinSpec_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ leftDrazinSpec T ↔ ¬ IsLeftDrazin (T - μ • ContinuousLinearMap.id ℂ X) := Iff.rfl
/-- The spectrum $\sigma_{SF_0}(T)$. -/
def sf0Spec (T : X →L[ℂ] X) : Set ℂ := {μ : ℂ | ¬ IsSF0 (T - μ • ContinuousLinearMap.id ℂ X)}
theorem sf0Spec_def (T : X →L[ℂ] X) :
    sf0Spec T = {μ : ℂ | ¬ IsSF0 (T - μ • ContinuousLinearMap.id ℂ X)} := (rfl)
@[simp, grind =] theorem mem_sf0Spec_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ sf0Spec T ↔ ¬ IsSF0 (T - μ • ContinuousLinearMap.id ℂ X) := Iff.rfl
/-- The one-sided spectrum $\sigma_{lr}(T)$. -/
def lrSpec (T : X →L[ℂ] X) : Set ℂ :=
  {μ : ℂ | ¬ IsOneSidedInvertible (T - μ • ContinuousLinearMap.id ℂ X)}
theorem lrSpec_def (T : X →L[ℂ] X) :
    lrSpec T = {μ : ℂ | ¬ IsOneSidedInvertible (T - μ • ContinuousLinearMap.id ℂ X)} := (rfl)
@[simp, grind =] theorem mem_lrSpec_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ lrSpec T ↔ ¬ IsOneSidedInvertible (T - μ • ContinuousLinearMap.id ℂ X) := Iff.rfl
/-- The semi-regular spectrum $\sigma_{se}(T)$. -/
def semiRegularSpec (T : X →L[ℂ] X) : Set ℂ :=
  {μ : ℂ | ¬ IsSemiRegular (T - μ • ContinuousLinearMap.id ℂ X)}
theorem semiRegularSpec_def (T : X →L[ℂ] X) :
    semiRegularSpec T = {μ : ℂ | ¬ IsSemiRegular (T - μ • ContinuousLinearMap.id ℂ X)} := (rfl)
@[simp, grind =] theorem mem_semiRegularSpec_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ semiRegularSpec T ↔ ¬ IsSemiRegular (T - μ • ContinuousLinearMap.id ℂ X) := Iff.rfl
/-- The single-valued extension defect set $S(T)$. -/
def svepSet (T : X →L[ℂ] X) : Set ℂ := T.svepDefectSet
theorem svepSet_def (T : X →L[ℂ] X) : svepSet T = T.svepDefectSet := (rfl)
@[simp, grind =] theorem mem_svepSet_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ svepSet T ↔ ¬ T.HasSVEPAt μ := by rw [svepSet_def, mem_svepDefectSet_iff]

/-! #### Bridges to Canonical Upstream Spectra and Union/Intersection Identities -/

theorem spec_eq_spectrum (T : X →L[ℂ] X) : spec T = spectrum ℂ T := by
  ext μ; rw [mem_spec_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
    ContinuousLinearMap.one_def, ← neg_sub, IsUnit.neg_iff]
theorem approxPointSpec_eq_approximatePointSpectrum [CompleteSpace X] (T : X →L[ℂ] X) :
  approxPointSpec T = T.approximatePointSpectrum := by
  ext μ; rw [mem_approxPointSpec_iff, isBoundedBelowOp_iff_exists_pos_norm_le]
  have h := T.notMem_approximatePointSpectrum_iff μ; simp only [sub_apply, smul_apply, id_apply]
  exact ⟨fun hn ↦ by by_contra hmem; exact hn (h.mp hmem), fun hmem hn ↦ (h.mpr hn) hmem⟩
theorem essentialSpec_eq_essentialSpectrum (T : X →L[ℂ] X) :
    essentialSpec T = essentialSpectrum ℂ T := by ext μ; simp [ContinuousLinearMap.one_def]
theorem weylSpec_eq_weylSpectrum (T : X →L[ℂ] X) :
    weylSpec T = weylSpectrum ℂ T := by ext μ; simp [ContinuousLinearMap.one_def]
theorem browderSpec_eq_browderSpectrum (T : X →L[ℂ] X) :
    browderSpec T = browderSpectrum ℂ T := by ext μ; simp [ContinuousLinearMap.one_def]
theorem drazinSpec_eq_drazinSpectrum (T : X →L[ℂ] X) :
    drazinSpec T = drazinSpectrum ℂ T := by
  ext μ; rw [mem_drazinSpec_iff, drazinSpectrum_def, Set.mem_ofPred_eq,
    Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.one_def]
theorem svepSet_eq_svepDefectSet (T : X →L[ℂ] X) : svepSet T = T.svepDefectSet := (rfl)
theorem katoSpec_eq_inter (T : X →L[ℂ] X) :
    katoSpec T = upperSemiFredholmSpec T ∩ lowerSemiFredholmSpec T := by ext μ; simp [not_or]
theorem thirdKatoSpec_eq_inter (T : X →L[ℂ] X) :
    thirdKatoSpec T = leftSemiFredholmSpec T ∩ rightSemiFredholmSpec T := by ext μ; simp [not_or]
theorem lrSpec_eq_inter (T : X →L[ℂ] X) :
    lrSpec T = leftSpec T ∩ rightSpec T := by ext μ; simp [not_or]
theorem essentialSpec_eq_union (T : X →L[ℂ] X) :
    essentialSpec T = upperSemiFredholmSpec T ∪ lowerSemiFredholmSpec T := by
  ext μ; simp only [mem_essentialSpec_iff, mem_union, mem_upperSemiFredholmSpec_iff,
    mem_lowerSemiFredholmSpec_iff, isFredholm_iff_isUpperSemiFredholm_and_hasClosedFiniteCoker]
  tauto
theorem drazinSpec_eq_union [CompleteSpace X] (T : X →L[ℂ] X) :
    drazinSpec T = ascentSpec T ∪ descentSpec T := by
  ext μ; rw [mem_drazinSpec_iff, mem_union, mem_ascentSpec_iff, mem_descentSpec_iff,
    ContinuousLinearMap.isDrazinInvertible_iff_hasFiniteAscent_and_hasFiniteDescent]; tauto
theorem spec_eq_approxPointSpec_union_defectSpec [CompleteSpace X] (T : X →L[ℂ] X) :
    spec T = approxPointSpec T ∪ defectSpec T := by
  ext μ; simp only [mem_spec_iff, mem_union, mem_approxPointSpec_iff, mem_defectSpec_iff,
    isUnit_iff_bijective, Function.Bijective, isBoundedBelowOp_iff]
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases hsurj : Function.Surjective (T - μ • ContinuousLinearMap.id ℂ X)
    · exact Or.inl fun ⟨hinj, _⟩ ↦ h ⟨hinj, hsurj⟩
    · exact Or.inr hsurj
  · rintro (h | h) ⟨hinj, hsurj⟩
    · exact h ⟨hinj, by rw [LinearMap.range_eq_top.mpr hsurj]; exact isClosed_univ⟩
    · exact h hsurj

end Spectra

/-! ### 4. Conjugation Invariance under Continuous Linear Equivalences -/

section ConjugationInvariance

universe u v

variable {X : Type u} {Y : Type v} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

private lemma ker_conjContinuousAlgEquiv (e : X ≃L[ℂ] Y) (A : X →L[ℂ] X) :
    (e.conjContinuousAlgEquiv A).ker = A.ker.map (e : X →ₗ[ℂ] Y) := by
  ext y; rw [LinearMap.mem_ker, Submodule.mem_map]
  change e (A (e.symm y)) = 0 ↔ ∃ x, A x = 0 ∧ e x = y
  rw [map_eq_zero_iff e e.injective]
  exact ⟨fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩,
    fun ⟨x, hx, hxy⟩ ↦ hxy ▸ by simpa using hx⟩
private lemma range_conjContinuousAlgEquiv (e : X ≃L[ℂ] Y) (A : X →L[ℂ] X) :
    (e.conjContinuousAlgEquiv A).range = A.range.map (e : X →ₗ[ℂ] Y) := by
  ext y; rw [LinearMap.mem_range, Submodule.mem_map]
  change (∃ z, e (A (e.symm z)) = y) ↔ ∃ w, (∃ x, A x = w) ∧ e w = y
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨A (e.symm z), ⟨e.symm z, rfl⟩, hz⟩,
    fun ⟨_, ⟨x, rfl⟩, hy⟩ ↦ ⟨e x, by simpa using hy⟩⟩
private lemma isTopCompl_map_equiv (e : X ≃L[ℂ] Y) {p q : Submodule ℂ X} (hpq : p.IsTopCompl q) :
    (p.map (e : X →ₗ[ℂ] Y)).IsTopCompl (q.map (e : X →ₗ[ℂ] Y)) := by
  let P : Y →L[ℂ] Y := e.conjContinuousAlgEquiv (p.projectionL q hpq)
  have hP : IsIdempotentElem P := by
    change P * P = P; rw [← map_mul, (Submodule.isIdempotentElem_projectionL hpq).eq]
  have hr : P.range = p.map (e : X →ₗ[ℂ] Y) :=
    (range_conjContinuousAlgEquiv e _).trans (by rw [Submodule.range_projectionL hpq])
  have hk : P.ker = q.map (e : X →ₗ[ℂ] Y) :=
    (ker_conjContinuousAlgEquiv e _).trans (by rw [Submodule.ker_projectionL hpq])
  rw [← hr, ← hk]; exact hP.isTopCompl
private lemma closedComplemented_map_equiv (e : X ≃L[ℂ] Y) {p : Submodule ℂ X}
    (hp : p.ClosedComplemented) : (p.map (e : X →ₗ[ℂ] Y)).ClosedComplemented :=
  let ⟨_, hpq⟩ := hp.exists_isTopCompl; (isTopCompl_map_equiv e hpq).closedComplemented
private lemma isClosed_map_equiv (e : X ≃L[ℂ] Y) {p : Submodule ℂ X} (hp : IsClosed (p : Set X)) :
    IsClosed ((p.map (e : X →ₗ[ℂ] Y) : Submodule ℂ Y) : Set Y) :=
  e.toHomeomorph.isClosed_image.mpr hp
private lemma cofg_map_equiv (e : X ≃L[ℂ] Y) {p : Submodule ℂ X} (hp : p.CoFG) :
    (p.map (e : X →ₗ[ℂ] Y)).CoFG := by
  have : Module.Finite ℂ (X ⧸ p) := hp
  refine Module.Finite.of_surjective
    (p.mapQ (p.map (e : X →ₗ[ℂ] Y)) (e : X →ₗ[ℂ] Y) (Submodule.le_comap_map _ _)) fun q ↦ ?_
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact ⟨Submodule.Quotient.mk (e.symm y), by simp⟩

private lemma isStrictMap_conjContinuousAlgEquiv (e : X ≃L[ℂ] Y) {A : X →L[ℂ] X}
    (hA : Topology.IsStrictMap A) : Topology.IsStrictMap (e.conjContinuousAlgEquiv A) := by
  rw [Topology.isStrictMap_iff_isQuotientMap_rangeFactorization] at hA ⊢
  have hp1 : ∀ z : Set.range A, e z.1 ∈ Set.range (e.conjContinuousAlgEquiv A) :=
    fun ⟨_, x, hx⟩ ↦ ⟨e x, by simp [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply, hx]⟩
  have hp2 : ∀ w : Set.range (e.conjContinuousAlgEquiv A), e.symm w.1 ∈ Set.range A :=
    fun ⟨_, y, hy⟩ ↦ ⟨e.symm y, by
      simpa [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply] using congrArg e.symm hy⟩
  let r : Set.range A ≃ₜ Set.range (e.conjContinuousAlgEquiv A) :=
    { toFun := fun z ↦ ⟨e z.1, hp1 z⟩, invFun := fun w ↦ ⟨e.symm w.1, hp2 w⟩
      left_inv := fun z ↦ Subtype.ext (e.symm_apply_apply z.1)
      right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.1)
      continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk hp1
      continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk hp2 }
  have hcomp : Set.rangeFactorization (e.conjContinuousAlgEquiv A) =
      r ∘ Set.rangeFactorization A ∘ e.symm.toHomeomorph := funext fun _ ↦ Subtype.ext rfl
  rw [hcomp]; exact r.isQuotientMap.comp (hA.comp e.symm.toHomeomorph.isQuotientMap)

private lemma extendedIndex_conjContinuousAlgEquiv (e : X ≃L[ℂ] Y) (A : X →L[ℂ] X) :
    (e.conjContinuousAlgEquiv A).extendedIndex = A.extendedIndex := by
  classical
  let eKer : A.ker ≃ₗ[ℂ] (e.conjContinuousAlgEquiv A).ker :=
    (Submodule.equivMapOfInjective (e : X →ₗ[ℂ] Y) e.injective A.ker).trans
      (LinearEquiv.ofEq _ _ (ker_conjContinuousAlgEquiv e A).symm)
  let eCoker : (X ⧸ A.range) ≃ₗ[ℂ] (Y ⧸ (e.conjContinuousAlgEquiv A).range) :=
    (Submodule.Quotient.equiv A.range (A.range.map (e : X →ₗ[ℂ] Y)) e.toLinearEquiv rfl).trans
      (Submodule.quotEquivOfEq _ _ (range_conjContinuousAlgEquiv e A).symm)
  have hk_iff : FiniteDimensional ℂ (e.conjContinuousAlgEquiv A).ker ↔
      FiniteDimensional ℂ A.ker := ⟨fun _ ↦ .equiv eKer.symm, fun _ ↦ .equiv eKer⟩
  have hc_iff : (e.conjContinuousAlgEquiv A).range.CoFG ↔ A.range.CoFG :=
    ⟨fun _ ↦ .equiv eCoker.symm, fun _ ↦ .equiv eCoker⟩
  by_cases hk : FiniteDimensional ℂ A.ker <;> by_cases hc : A.range.CoFG
  · rw [extendedIndex_of_finite_ker_coker (hk_iff.mpr hk) (hc_iff.mpr hc),
      extendedIndex_of_finite_ker_coker hk hc]; congr 2
    rw [index_def, index_def, LinearMap.index_eq_toNat_nullity_sub_toNat_deficiency,
      LinearMap.index_eq_toNat_nullity_sub_toNat_deficiency, LinearMap.toNat_nullity_eq_finrank,
      LinearMap.toNat_nullity_eq_finrank, LinearMap.toNat_deficiency_eq_finrank,
      LinearMap.toNat_deficiency_eq_finrank, eKer.finrank_eq, eCoker.finrank_eq]
  · rw [(extendedIndex_eq_bot_iff _).mpr ⟨hk_iff.mpr hk, mt hc_iff.mp hc⟩,
      (extendedIndex_eq_bot_iff _).mpr ⟨hk, hc⟩]
  · rw [(extendedIndex_eq_top_iff _).mpr ⟨mt hk_iff.mp hk, hc_iff.mpr hc⟩,
      (extendedIndex_eq_top_iff _).mpr ⟨hk, hc⟩]
  · simp [extendedIndex_def, hk, hc, mt hk_iff.mp hk, mt hc_iff.mp hc]

private lemma shift_conjContinuousAlgEquiv (e : X ≃L[ℂ] Y) (T : X →L[ℂ] X) (μ : ℂ) :
    e.conjContinuousAlgEquiv T - μ • ContinuousLinearMap.id ℂ Y =
      e.conjContinuousAlgEquiv (T - μ • ContinuousLinearMap.id ℂ X) := by
  ext y; simp [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply]

private lemma spec_conj_eq_of {PX : (X →L[ℂ] X) → Prop} {PY : (Y →L[ℂ] Y) → Prop}
    (e : X ≃L[ℂ] Y) (T : X →L[ℂ] X)
    (h1 : ∀ A : X →L[ℂ] X, PX A → PY (e.conjContinuousAlgEquiv A))
    (h2 : ∀ B : Y →L[ℂ] Y, PY B → PX (e.symm.conjContinuousAlgEquiv B)) :
    {μ : ℂ | ¬ PY (e.conjContinuousAlgEquiv T - μ • ContinuousLinearMap.id ℂ Y)} =
      {μ : ℂ | ¬ PX (T - μ • ContinuousLinearMap.id ℂ X)} := by
  ext μ; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, shift_conjContinuousAlgEquiv, not_iff_not]
  refine ⟨fun h ↦ ?_, h1 _⟩
  have hcomp : e.symm.conjContinuousAlgEquiv
      (e.conjContinuousAlgEquiv (T - μ • ContinuousLinearMap.id ℂ X)) =
      T - μ • ContinuousLinearMap.id ℂ X := by
    ext x; simp [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply]
  rw [← hcomp]; exact h2 _ h

private lemma isUpperSemiFredholm_conj_imp {Z W : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (e : Z ≃L[ℂ] W) (A : Z →L[ℂ] Z)
    (hA : A.IsUpperSemiFredholm) : (e.conjContinuousAlgEquiv A).IsUpperSemiFredholm := by
  have := hA.finite_ker
  refine ⟨isStrictMap_conjContinuousAlgEquiv e hA.isStrictMap, ?_, ?_, ?_⟩
  · rw [range_conjContinuousAlgEquiv]; exact isClosed_map_equiv e hA.isClosed_range
  · rw [ker_conjContinuousAlgEquiv]; exact Module.Finite.map A.ker (e : Z →ₗ[ℂ] W)
  · rw [ker_conjContinuousAlgEquiv]
    exact closedComplemented_map_equiv e hA.closedComplemented_ker
private lemma hasClosedFiniteCoker_conj_imp {Z W : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (e : Z ≃L[ℂ] W) (A : Z →L[ℂ] Z)
    (hA : A.HasClosedFiniteCoker) : (e.conjContinuousAlgEquiv A).HasClosedFiniteCoker := by
  refine ⟨isStrictMap_conjContinuousAlgEquiv e hA.isStrictMap, ?_, ?_⟩
  · rw [range_conjContinuousAlgEquiv]; exact isClosed_map_equiv e hA.isClosed_range
  · rw [range_conjContinuousAlgEquiv]; exact cofg_map_equiv e hA.finite_coker
private lemma isLowerSemiFredholm_conj_imp {Z W : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (e : Z ≃L[ℂ] W) (A : Z →L[ℂ] Z)
    (hA : A.IsLowerSemiFredholm) : (e.conjContinuousAlgEquiv A).IsLowerSemiFredholm := by
  have hc := hasClosedFiniteCoker_conj_imp e A hA.hasClosedFiniteCoker
  refine ⟨hc.isStrictMap, hc.isClosed_range, hc.finite_coker, ?_⟩
  rw [ker_conjContinuousAlgEquiv]; exact closedComplemented_map_equiv e hA.closedComplemented_ker
private lemma isLeftSemiFredholm_conj_imp {Z W : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (e : Z ≃L[ℂ] W) (A : Z →L[ℂ] Z)
    (hA : IsLeftSemiFredholm A) : IsLeftSemiFredholm (e.conjContinuousAlgEquiv A) := by
  have := hA.2; refine ⟨?_, ?_⟩
  · rw [range_conjContinuousAlgEquiv]; exact closedComplemented_map_equiv e hA.1
  · rw [ker_conjContinuousAlgEquiv]; exact Module.Finite.map A.ker (e : Z →ₗ[ℂ] W)
private lemma hasFiniteAscent_conj_imp {Z W : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (e : Z ≃L[ℂ] W) (A : Z →L[ℂ] Z)
    (hA : HasFiniteAscent A.toLinearMap) :
    HasFiniteAscent (e.conjContinuousAlgEquiv A).toLinearMap := by
  rw [← ascent_lt_top_iff]; change ascent (e.toLinearEquiv.conj A.toLinearMap) < ⊤
  rw [ascent_conj]; exact (ascent_lt_top_iff _).mpr hA
private lemma hasFiniteDescent_conj_imp {Z W : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (e : Z ≃L[ℂ] W) (A : Z →L[ℂ] Z)
    (hA : HasFiniteDescent A.toLinearMap) :
    HasFiniteDescent (e.conjContinuousAlgEquiv A).toLinearMap := by
  rw [← descent_lt_top_iff]; change descent (e.toLinearEquiv.conj A.toLinearMap) < ⊤
  rw [descent_conj]; exact (descent_lt_top_iff _).mpr hA

theorem spec_conjContinuousAlgEquiv (e : X ≃L[ℂ] Y) (T : X →L[ℂ] X) :
    spec (e.conjContinuousAlgEquiv T) = spec T :=
  spec_conj_eq_of (PX := IsUnit) (PY := IsUnit) e T (fun _ h ↦ h.map _) (fun _ h ↦ h.map _)
theorem approxPointSpec_conjContinuousAlgEquiv (e : X ≃L[ℂ] Y) (T : X →L[ℂ] X) :
    approxPointSpec (e.conjContinuousAlgEquiv T) = approxPointSpec T :=
  spec_conj_eq_of (PX := IsBoundedBelowOp) (PY := IsBoundedBelowOp) e T
    (fun _ ⟨hi, hc⟩ ↦ ⟨e.injective.comp (hi.comp e.symm.injective),
      by rw [range_conjContinuousAlgEquiv]; exact isClosed_map_equiv e hc⟩)
    (fun _ ⟨hi, hc⟩ ↦ ⟨e.symm.injective.comp (hi.comp e.injective),
      by rw [range_conjContinuousAlgEquiv]; exact isClosed_map_equiv e.symm hc⟩)
theorem defectSpec_conjContinuousAlgEquiv (e : X ≃L[ℂ] Y) (T : X →L[ℂ] X) :
    defectSpec (e.conjContinuousAlgEquiv T) = defectSpec T :=
  spec_conj_eq_of (PX := fun A ↦ Function.Surjective A) (PY := fun B ↦ Function.Surjective B) e T
    (fun _ hs ↦ e.surjective.comp (hs.comp e.symm.surjective))
    (fun _ hs ↦ e.symm.surjective.comp (hs.comp e.surjective))
theorem leftSpec_conjContinuousAlgEquiv (e : X ≃L[ℂ] Y) (T : X →L[ℂ] X) :
    leftSpec (e.conjContinuousAlgEquiv T) = leftSpec T :=
  spec_conj_eq_of (PX := ContinuousLinearMap.HasLeftInverse)
    (PY := ContinuousLinearMap.HasLeftInverse) e T
    (fun _ h ↦ h.comp_continuousLinearEquivalence.continuousLinearEquivalence_comp)
    (fun _ h ↦ h.comp_continuousLinearEquivalence.continuousLinearEquivalence_comp)
theorem rightSpec_conjContinuousAlgEquiv (e : X ≃L[ℂ] Y) (T : X →L[ℂ] X) :
    rightSpec (e.conjContinuousAlgEquiv T) = rightSpec T :=
  spec_conj_eq_of (PX := ContinuousLinearMap.HasRightInverse)
    (PY := ContinuousLinearMap.HasRightInverse) e T
    (fun _ h ↦ h.comp_continuousLinearEquivalence.continuousLinearEquivalence_comp)
    (fun _ h ↦ h.comp_continuousLinearEquivalence.continuousLinearEquivalence_comp)
theorem essentialSpec_conjContinuousAlgEquiv (e : X ≃L[ℂ] Y) (T : X →L[ℂ] X) :
    essentialSpec (e.conjContinuousAlgEquiv T) = essentialSpec T :=
  spec_conj_eq_of (PX := IsFredholm) (PY := IsFredholm) e T
    (fun _ h ↦ isFredholm_equiv_comp.mpr (isFredholm_comp_equiv.mpr h))
    (fun _ h ↦ isFredholm_equiv_comp.mpr (isFredholm_comp_equiv.mpr h))
theorem upperSemiFredholmSpec_conjContinuousAlgEquiv (e : X ≃L[ℂ] Y) (T : X →L[ℂ] X) :
    upperSemiFredholmSpec (e.conjContinuousAlgEquiv T) = upperSemiFredholmSpec T :=
  spec_conj_eq_of e T (isUpperSemiFredholm_conj_imp e) (isUpperSemiFredholm_conj_imp e.symm)
theorem lowerSemiFredholmSpec_conjContinuousAlgEquiv (e : X ≃L[ℂ] Y) (T : X →L[ℂ] X) :
    lowerSemiFredholmSpec (e.conjContinuousAlgEquiv T) = lowerSemiFredholmSpec T :=
  spec_conj_eq_of e T (hasClosedFiniteCoker_conj_imp e) (hasClosedFiniteCoker_conj_imp e.symm)
theorem leftSemiFredholmSpec_conjContinuousAlgEquiv (e : X ≃L[ℂ] Y) (T : X →L[ℂ] X) :
    leftSemiFredholmSpec (e.conjContinuousAlgEquiv T) = leftSemiFredholmSpec T :=
  spec_conj_eq_of e T (isLeftSemiFredholm_conj_imp e) (isLeftSemiFredholm_conj_imp e.symm)
theorem rightSemiFredholmSpec_conjContinuousAlgEquiv (e : X ≃L[ℂ] Y) (T : X →L[ℂ] X) :
    rightSemiFredholmSpec (e.conjContinuousAlgEquiv T) = rightSemiFredholmSpec T :=
  spec_conj_eq_of e T (isLowerSemiFredholm_conj_imp e) (isLowerSemiFredholm_conj_imp e.symm)
theorem weylSpec_conjContinuousAlgEquiv (e : X ≃L[ℂ] Y) (T : X →L[ℂ] X) :
    weylSpec (e.conjContinuousAlgEquiv T) = weylSpec T :=
  spec_conj_eq_of (PX := IsWeyl) (PY := IsWeyl) e T
    (fun _ h ↦ (h.comp_equiv e.symm).equiv_comp e)
    (fun _ h ↦ (h.comp_equiv e).equiv_comp e.symm)
theorem upperSemiWeylSpec_conjContinuousAlgEquiv (e : X ≃L[ℂ] Y) (T : X →L[ℂ] X) :
    upperSemiWeylSpec (e.conjContinuousAlgEquiv T) = upperSemiWeylSpec T :=
  spec_conj_eq_of (PX := IsUpperSemiWeyl) (PY := IsUpperSemiWeyl) e T
    (fun A ⟨hu, hi⟩ ↦ ⟨isUpperSemiFredholm_conj_imp e A hu,
      (extendedIndex_conjContinuousAlgEquiv e A).trans_le hi⟩)
    (fun B ⟨hu, hi⟩ ↦ ⟨isUpperSemiFredholm_conj_imp e.symm B hu,
      (extendedIndex_conjContinuousAlgEquiv e.symm B).trans_le hi⟩)
theorem lowerSemiWeylSpec_conjContinuousAlgEquiv (e : X ≃L[ℂ] Y) (T : X →L[ℂ] X) :
    lowerSemiWeylSpec (e.conjContinuousAlgEquiv T) = lowerSemiWeylSpec T :=
  spec_conj_eq_of (PX := IsLowerSemiWeyl) (PY := IsLowerSemiWeyl) e T
    (fun A ⟨hl, hi⟩ ↦ ⟨hasClosedFiniteCoker_conj_imp e A hl,
      hi.trans_eq (extendedIndex_conjContinuousAlgEquiv e A).symm⟩)
    (fun B ⟨hl, hi⟩ ↦ ⟨hasClosedFiniteCoker_conj_imp e.symm B hl,
      hi.trans_eq (extendedIndex_conjContinuousAlgEquiv e.symm B).symm⟩)
theorem leftSemiWeylSpec_conjContinuousAlgEquiv (e : X ≃L[ℂ] Y) (T : X →L[ℂ] X) :
    leftSemiWeylSpec (e.conjContinuousAlgEquiv T) = leftSemiWeylSpec T :=
  spec_conj_eq_of (PX := IsLeftSemiWeyl) (PY := IsLeftSemiWeyl) e T
    (fun A ⟨hl, hi⟩ ↦ ⟨isLeftSemiFredholm_conj_imp e A hl,
      (extendedIndex_conjContinuousAlgEquiv e A).trans_le hi⟩)
    (fun B ⟨hl, hi⟩ ↦ ⟨isLeftSemiFredholm_conj_imp e.symm B hl,
      (extendedIndex_conjContinuousAlgEquiv e.symm B).trans_le hi⟩)
theorem rightSemiWeylSpec_conjContinuousAlgEquiv (e : X ≃L[ℂ] Y) (T : X →L[ℂ] X) :
    rightSemiWeylSpec (e.conjContinuousAlgEquiv T) = rightSemiWeylSpec T :=
  spec_conj_eq_of (PX := IsRightSemiWeyl) (PY := IsRightSemiWeyl) e T
    (fun A ⟨hr, hi⟩ ↦ ⟨isLowerSemiFredholm_conj_imp e A hr,
      hi.trans_eq (extendedIndex_conjContinuousAlgEquiv e A).symm⟩)
    (fun B ⟨hr, hi⟩ ↦ ⟨isLowerSemiFredholm_conj_imp e.symm B hr,
      hi.trans_eq (extendedIndex_conjContinuousAlgEquiv e.symm B).symm⟩)
theorem browderSpec_conjContinuousAlgEquiv (e : X ≃L[ℂ] Y) (T : X →L[ℂ] X) :
    browderSpec (e.conjContinuousAlgEquiv T) = browderSpec T :=
  spec_conj_eq_of (PX := IsBrowder) (PY := IsBrowder) e T
    (fun A h ↦ isBrowder_iff.mpr ⟨isFredholm_equiv_comp.mpr
      (isFredholm_comp_equiv.mpr h.isFredholm), hasFiniteAscent_conj_imp e A h.hasFiniteAscent,
      hasFiniteDescent_conj_imp e A h.hasFiniteDescent⟩)
    (fun B h ↦ isBrowder_iff.mpr ⟨isFredholm_equiv_comp.mpr
      (isFredholm_comp_equiv.mpr h.isFredholm),
      hasFiniteAscent_conj_imp e.symm B h.hasFiniteAscent,
      hasFiniteDescent_conj_imp e.symm B h.hasFiniteDescent⟩)
theorem upperSemiBrowderSpec_conjContinuousAlgEquiv (e : X ≃L[ℂ] Y) (T : X →L[ℂ] X) :
    upperSemiBrowderSpec (e.conjContinuousAlgEquiv T) = upperSemiBrowderSpec T :=
  spec_conj_eq_of (PX := IsUpperSemiBrowder) (PY := IsUpperSemiBrowder) e T
    (fun A ⟨hu, ha⟩ ↦ ⟨isUpperSemiFredholm_conj_imp e A hu, hasFiniteAscent_conj_imp e A ha⟩)
    (fun B ⟨hu, ha⟩ ↦ ⟨isUpperSemiFredholm_conj_imp e.symm B hu,
      hasFiniteAscent_conj_imp e.symm B ha⟩)
theorem lowerSemiBrowderSpec_conjContinuousAlgEquiv (e : X ≃L[ℂ] Y) (T : X →L[ℂ] X) :
    lowerSemiBrowderSpec (e.conjContinuousAlgEquiv T) = lowerSemiBrowderSpec T :=
  spec_conj_eq_of (PX := IsLowerSemiBrowder) (PY := IsLowerSemiBrowder) e T
    (fun A ⟨hl, hd⟩ ↦ ⟨hasClosedFiniteCoker_conj_imp e A hl, hasFiniteDescent_conj_imp e A hd⟩)
    (fun B ⟨hl, hd⟩ ↦ ⟨hasClosedFiniteCoker_conj_imp e.symm B hl,
      hasFiniteDescent_conj_imp e.symm B hd⟩)
theorem leftSemiBrowderSpec_conjContinuousAlgEquiv (e : X ≃L[ℂ] Y) (T : X →L[ℂ] X) :
    leftSemiBrowderSpec (e.conjContinuousAlgEquiv T) = leftSemiBrowderSpec T :=
  spec_conj_eq_of (PX := IsLeftSemiBrowder) (PY := IsLeftSemiBrowder) e T
    (fun A ⟨hl, ha⟩ ↦ ⟨isLeftSemiFredholm_conj_imp e A hl, hasFiniteAscent_conj_imp e A ha⟩)
    (fun B ⟨hl, ha⟩ ↦ ⟨isLeftSemiFredholm_conj_imp e.symm B hl,
      hasFiniteAscent_conj_imp e.symm B ha⟩)
theorem rightSemiBrowderSpec_conjContinuousAlgEquiv (e : X ≃L[ℂ] Y) (T : X →L[ℂ] X) :
    rightSemiBrowderSpec (e.conjContinuousAlgEquiv T) = rightSemiBrowderSpec T :=
  spec_conj_eq_of (PX := IsRightSemiBrowder) (PY := IsRightSemiBrowder) e T
    (fun A ⟨hr, hd⟩ ↦ ⟨isLowerSemiFredholm_conj_imp e A hr, hasFiniteDescent_conj_imp e A hd⟩)
    (fun B ⟨hr, hd⟩ ↦ ⟨isLowerSemiFredholm_conj_imp e.symm B hr,
      hasFiniteDescent_conj_imp e.symm B hd⟩)
theorem katoSpec_conjContinuousAlgEquiv (e : X ≃L[ℂ] Y) (T : X →L[ℂ] X) :
    katoSpec (e.conjContinuousAlgEquiv T) = katoSpec T := by
  rw [katoSpec_eq_inter, katoSpec_eq_inter, upperSemiFredholmSpec_conjContinuousAlgEquiv,
    lowerSemiFredholmSpec_conjContinuousAlgEquiv]
theorem thirdKatoSpec_conjContinuousAlgEquiv (e : X ≃L[ℂ] Y) (T : X →L[ℂ] X) :
    thirdKatoSpec (e.conjContinuousAlgEquiv T) = thirdKatoSpec T := by
  rw [thirdKatoSpec_eq_inter, thirdKatoSpec_eq_inter, leftSemiFredholmSpec_conjContinuousAlgEquiv,
    rightSemiFredholmSpec_conjContinuousAlgEquiv]
theorem drazinSpec_conjContinuousAlgEquiv (e : X ≃L[ℂ] Y) (T : X →L[ℂ] X) :
    drazinSpec (e.conjContinuousAlgEquiv T) = drazinSpec T :=
  spec_conj_eq_of (PX := IsDrazinInvertible) (PY := IsDrazinInvertible) e T
    (fun _ ⟨x, k, h⟩ ↦ ⟨e.conjContinuousAlgEquiv x, k, h.map e.conjContinuousAlgEquiv⟩)
    (fun _ ⟨x, k, h⟩ ↦ ⟨e.symm.conjContinuousAlgEquiv x, k, h.map e.symm.conjContinuousAlgEquiv⟩)
theorem ascentSpec_conjContinuousAlgEquiv (e : X ≃L[ℂ] Y) (T : X →L[ℂ] X) :
    ascentSpec (e.conjContinuousAlgEquiv T) = ascentSpec T :=
  spec_conj_eq_of (PX := fun A ↦ HasFiniteAscent A.toLinearMap)
    (PY := fun B ↦ HasFiniteAscent B.toLinearMap) e T
    (hasFiniteAscent_conj_imp e) (hasFiniteAscent_conj_imp e.symm)
theorem descentSpec_conjContinuousAlgEquiv (e : X ≃L[ℂ] Y) (T : X →L[ℂ] X) :
    descentSpec (e.conjContinuousAlgEquiv T) = descentSpec T :=
  spec_conj_eq_of (PX := fun A ↦ HasFiniteDescent A.toLinearMap)
    (PY := fun B ↦ HasFiniteDescent B.toLinearMap) e T
    (hasFiniteDescent_conj_imp e) (hasFiniteDescent_conj_imp e.symm)
theorem svepSet_conjContinuousAlgEquiv (e : X ≃L[ℂ] Y) (T : X →L[ℂ] X) :
    svepSet (e.conjContinuousAlgEquiv T) = svepSet T := by
  ext μ; rw [mem_svepSet_iff, mem_svepSet_iff, hasSVEPAt_conjContinuousAlgEquiv_iff]

end ConjugationInvariance

/-! ### 5. Spectral Inclusion Chains (1)–(6), Closedness, and Errata Counterexamples
(`main.tex:148-149, 178-190`) -/

section SpectralInclusions

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma extendedIndex_le_zero_of_finite_ker_of_hasFiniteAscent {A : X →L[ℂ] X}
    (hker : FiniteDimensional ℂ A.ker) (hasc : HasFiniteAscent A.toLinearMap) :
    A.extendedIndex ≤ 0 := by
  classical
  by_cases hcoker : A.range.CoFG
  · rw [extendedIndex_of_finite_ker_coker hker hcoker]
    have hf : LinearMap.IsFredholmLinearMap A.toLinearMap := ⟨hker, hcoker⟩
    have hidx : A.index ≤ 0 := by
      rw [index_def]
      exact hf.index_le_zero_iff.mpr (LinearMap.nullity_le_deficiency_of_hasFiniteAscent hasc)
    exact_mod_cast hidx
  · rw [(extendedIndex_eq_bot_iff A).mpr ⟨hker, hcoker⟩]; exact bot_le
private lemma zero_le_extendedIndex_of_cofg_range_of_hasFiniteDescent {A : X →L[ℂ] X}
    (hcoker : A.range.CoFG) (hdsc : HasFiniteDescent A.toLinearMap) :
    0 ≤ A.extendedIndex := by
  classical
  by_cases hker : FiniteDimensional ℂ A.ker
  · rw [extendedIndex_of_finite_ker_coker hker hcoker]
    have hf : LinearMap.IsFredholmLinearMap A.toLinearMap := ⟨hker, hcoker⟩
    have hidx : 0 ≤ A.index := by
      rw [index_def]
      exact hf.zero_le_index_iff.mpr (LinearMap.deficiency_le_nullity_of_hasFiniteDescent hdsc)
    exact_mod_cast hidx
  · rw [(extendedIndex_eq_top_iff A).mpr ⟨hker, hcoker⟩]; exact le_top

/-! #### Chains (1)–(4) (`main.tex:178-185`) -/

theorem katoSpec_subset_upperSemiFredholmSpec (T : X →L[ℂ] X) :
    katoSpec T ⊆ upperSemiFredholmSpec T := fun _ h hu ↦ h (Or.inl hu)
theorem upperSemiFredholmSpec_subset_upperSemiWeylSpec (T : X →L[ℂ] X) :
    upperSemiFredholmSpec T ⊆ upperSemiWeylSpec T := fun _ h huw ↦ h huw.1
theorem upperSemiWeylSpec_subset_upperSemiBrowderSpec (T : X →L[ℂ] X) :
    upperSemiWeylSpec T ⊆ upperSemiBrowderSpec T := fun _ h ⟨hu, hasc⟩ ↦
  h ⟨hu, extendedIndex_le_zero_of_finite_ker_of_hasFiniteAscent hu.finite_ker hasc⟩
theorem upperSemiBrowderSpec_subset_browderSpec (T : X →L[ℂ] X) :
    upperSemiBrowderSpec T ⊆ browderSpec T := fun _ h hb ↦
  h ⟨hb.isFredholm.isUpperSemiFredholm, hb.hasFiniteAscent⟩
theorem katoSpec_subset_lowerSemiFredholmSpec (T : X →L[ℂ] X) :
    katoSpec T ⊆ lowerSemiFredholmSpec T := fun _ h hl ↦ h (Or.inr hl)
theorem lowerSemiFredholmSpec_subset_lowerSemiWeylSpec (T : X →L[ℂ] X) :
    lowerSemiFredholmSpec T ⊆ lowerSemiWeylSpec T := fun _ h hlw ↦ h hlw.1
theorem lowerSemiWeylSpec_subset_lowerSemiBrowderSpec (T : X →L[ℂ] X) :
    lowerSemiWeylSpec T ⊆ lowerSemiBrowderSpec T := fun _ h ⟨hl, hdsc⟩ ↦
  h ⟨hl, zero_le_extendedIndex_of_cofg_range_of_hasFiniteDescent hl.finite_coker hdsc⟩
theorem lowerSemiBrowderSpec_subset_browderSpec (T : X →L[ℂ] X) :
    lowerSemiBrowderSpec T ⊆ browderSpec T := fun _ h hb ↦
  h ⟨hb.isFredholm.hasClosedFiniteCoker, hb.hasFiniteDescent⟩
theorem thirdKatoSpec_subset_leftSemiFredholmSpec (T : X →L[ℂ] X) :
    thirdKatoSpec T ⊆ leftSemiFredholmSpec T := fun _ h hl ↦ h (Or.inl hl)
theorem leftSemiFredholmSpec_subset_leftSemiWeylSpec (T : X →L[ℂ] X) :
    leftSemiFredholmSpec T ⊆ leftSemiWeylSpec T := fun _ h hlw ↦ h hlw.1
theorem leftSemiWeylSpec_subset_leftSemiBrowderSpec (T : X →L[ℂ] X) :
    leftSemiWeylSpec T ⊆ leftSemiBrowderSpec T := fun _ h ⟨hl, hasc⟩ ↦
  h ⟨hl, extendedIndex_le_zero_of_finite_ker_of_hasFiniteAscent hl.2 hasc⟩
theorem leftSemiBrowderSpec_subset_browderSpec (T : X →L[ℂ] X) :
    leftSemiBrowderSpec T ⊆ browderSpec T := fun _ h hb ↦
  h ⟨⟨hb.isFredholm.closedComplemented_range, hb.isFredholm.finite_ker⟩, hb.hasFiniteAscent⟩
theorem thirdKatoSpec_subset_rightSemiFredholmSpec (T : X →L[ℂ] X) :
    thirdKatoSpec T ⊆ rightSemiFredholmSpec T := fun _ h hr ↦ h (Or.inr hr)
theorem rightSemiFredholmSpec_subset_rightSemiWeylSpec (T : X →L[ℂ] X) :
    rightSemiFredholmSpec T ⊆ rightSemiWeylSpec T := fun _ h hrw ↦ h hrw.1
theorem rightSemiWeylSpec_subset_rightSemiBrowderSpec (T : X →L[ℂ] X) :
    rightSemiWeylSpec T ⊆ rightSemiBrowderSpec T := fun _ h ⟨hr, hdsc⟩ ↦
  h ⟨hr, zero_le_extendedIndex_of_cofg_range_of_hasFiniteDescent hr.finite_coker hdsc⟩
theorem rightSemiBrowderSpec_subset_browderSpec (T : X →L[ℂ] X) :
    rightSemiBrowderSpec T ⊆ browderSpec T := fun _ h hb ↦
  h ⟨hb.isFredholm.isLowerSemiFredholm, hb.hasFiniteDescent⟩
theorem upperSemiFredholmSpec_subset_leftSemiFredholmSpec [CompleteSpace X] (T : X →L[ℂ] X) :
    upperSemiFredholmSpec T ⊆ leftSemiFredholmSpec T := fun _ h hl ↦
  h (isLeftSemiFredholm_iff_isUpperSemiFredholm_and_closedComplemented_range.mp hl).1
theorem lowerSemiFredholmSpec_subset_rightSemiFredholmSpec (T : X →L[ℂ] X) :
    lowerSemiFredholmSpec T ⊆ rightSemiFredholmSpec T := fun _ h hr ↦ h hr.hasClosedFiniteCoker
theorem katoSpec_subset_thirdKatoSpec [CompleteSpace X] (T : X →L[ℂ] X) :
    katoSpec T ⊆ thirdKatoSpec T := by
  rw [katoSpec_eq_inter, thirdKatoSpec_eq_inter]
  exact Set.inter_subset_inter (upperSemiFredholmSpec_subset_leftSemiFredholmSpec T)
    (lowerSemiFredholmSpec_subset_rightSemiFredholmSpec T)

/-! #### Chain (5) (`main.tex:186-188`) -/

theorem katoSpec_subset_essentialSpec (T : X →L[ℂ] X) :
    katoSpec T ⊆ essentialSpec T := fun _ h hf ↦ h (Or.inl hf.isUpperSemiFredholm)
theorem essentialSpec_subset_weylSpec (T : X →L[ℂ] X) :
    essentialSpec T ⊆ weylSpec T := fun _ h hw ↦ h hw.isFredholm
theorem weylSpec_subset_browderSpec (T : X →L[ℂ] X) :
    weylSpec T ⊆ browderSpec T := fun _ h hb ↦ h hb.isWeyl
theorem browderSpec_subset_spec (T : X →L[ℂ] X) :
    browderSpec T ⊆ spec T := fun _ h hu ↦ h hu.isBrowder
theorem drazinSpec_subset_browderSpec [CompleteSpace X] (T : X →L[ℂ] X) :
    drazinSpec T ⊆ browderSpec T := fun _ h hb ↦
  h (ContinuousLinearMap.isDrazinInvertible_iff_hasFiniteAscent_and_hasFiniteDescent.mpr
    ⟨hb.hasFiniteAscent, hb.hasFiniteDescent⟩)

/-- Chain (5), boundary part 3: $\partial(\sigma_e(T)) \subseteq \sigma_K(T)$ on a Banach
space. -/
theorem frontier_essentialSpec_subset_katoSpec [CompleteSpace X] (T : X →L[ℂ] X) :
    frontier (essentialSpec T) ⊆ katoSpec T := by
  intro μ ⟨hclos, hnotint⟩
  have hmem : μ ∈ essentialSpec T :=
    (essentialSpec_eq_essentialSpectrum T ▸ isClosed_essentialSpectrum T).closure_eq ▸ hclos
  by_contra hnotK; rw [mem_katoSpec_iff, not_not] at hnotK
  have hnorm (z : ℂ) : ‖(T - z • ContinuousLinearMap.id ℂ X) -
      (T - μ • ContinuousLinearMap.id ℂ X)‖ ≤ ‖z - μ‖ * ‖ContinuousLinearMap.id ℂ X‖ := by
    have hrw : (T - z • ContinuousLinearMap.id ℂ X) - (T - μ • ContinuousLinearMap.id ℂ X) =
        -(z - μ) • ContinuousLinearMap.id ℂ X :=
      ContinuousLinearMap.ext fun x ↦ by simp [sub_smul]
    rw [hrw, norm_smul, norm_neg]
  have hex_of {δ : ℝ} (hδ : 0 < δ)
      (hball : ∀ A : X →L[ℂ] X, ‖A - (T - μ • ContinuousLinearMap.id ℂ X)‖ < δ →
        A.extendedIndex = (T - μ • ContinuousLinearMap.id ℂ X).extendedIndex) :
      ∃ ε > 0, ∀ z ∈ Metric.ball μ ε,
        (T - z • ContinuousLinearMap.id ℂ X).extendedIndex =
          (T - μ • ContinuousLinearMap.id ℂ X).extendedIndex := by
    refine ⟨δ / (‖ContinuousLinearMap.id ℂ X‖ + 1), div_pos hδ (by positivity), fun z hz ↦ ?_⟩
    have hlt : ‖z - μ‖ * (‖ContinuousLinearMap.id ℂ X‖ + 1) < δ :=
      (lt_div_iff₀ (by positivity)).mp (by simpa [dist_eq_norm] using hz)
    exact hball _ ((hnorm z).trans_lt (by nlinarith [norm_nonneg (z - μ)]))
  obtain ⟨ε, hε, hidx⟩ : ∃ ε > 0, ∀ z ∈ Metric.ball μ ε,
      (T - z • ContinuousLinearMap.id ℂ X).extendedIndex =
        (T - μ • ContinuousLinearMap.id ℂ X).extendedIndex := by
    rcases hnotK with hu | hl
    · obtain ⟨δ, hδ, hball⟩ := hu.exists_pos_norm_sub_lt
      exact hex_of hδ fun A hA ↦ (hball A hA).2.2
    · obtain ⟨δ, hδ, hball⟩ := hl.exists_pos_norm_sub_lt
      exact hex_of hδ fun A hA ↦ (hball A hA).2.2
  have hbot_or_top : (T - μ • ContinuousLinearMap.id ℂ X).extendedIndex = ⊥ ∨
      (T - μ • ContinuousLinearMap.id ℂ X).extendedIndex = ⊤ := by
    rcases hnotK with hu | hl
    · exact Or.inl ((extendedIndex_eq_bot_iff _).mpr ⟨hu.finite_ker, fun hc ↦
        hmem ((isFredholm_iff_isUpperSemiFredholm_and_hasClosedFiniteCoker _).mpr
          ⟨hu, .of_cofg_range _ hc⟩)⟩)
    · exact Or.inr ((extendedIndex_eq_top_iff _).mpr ⟨fun hk ↦
        hmem ((isFredholm_iff_isUpperSemiFredholm_and_hasClosedFiniteCoker _).mpr
          ⟨.of_isClosed_range_of_finite_ker _ hl.isClosed_range hk, hl⟩), hl.finite_coker⟩)
  refine hnotint (mem_interior.mpr ⟨Metric.ball μ ε, fun z hz hf ↦ ?_, Metric.isOpen_ball,
    Metric.mem_ball_self hε⟩)
  have hz_idx := hidx z hz; rw [extendedIndex_of_isFredholm hf] at hz_idx
  rcases hbot_or_top with h | h <;> rw [h] at hz_idx <;> simp at hz_idx

/-- Chain (5), boundary part 2: $\partial(\sigma_w(T)) \subseteq \partial(\sigma_e(T))$ on a
Banach space. -/
theorem frontier_weylSpec_subset_frontier_essentialSpec [CompleteSpace X] (T : X →L[ℂ] X) :
    frontier (weylSpec T) ⊆ frontier (essentialSpec T) := by
  intro μ hμ
  have hclE : IsClosed (essentialSpec T) :=
    essentialSpec_eq_essentialSpectrum T ▸ isClosed_essentialSpectrum T
  have hclW : IsClosed (weylSpec T) :=
    weylSpec_eq_weylSpectrum T ▸ isClosed_weylSpectrum T
  refine ⟨?_, fun hint ↦ hμ.2 (interior_mono (essentialSpec_subset_weylSpec T) hint)⟩
  rw [hclE.closure_eq]; by_contra hnotE; rw [mem_essentialSpec_iff, not_not] at hnotE
  have hopen : IsOpen {z : ℂ | (T - z • ContinuousLinearMap.id ℂ X).IsFredholm ∧
      (T - z • ContinuousLinearMap.id ℂ X).index =
        (T - μ • ContinuousLinearMap.id ℂ X).index} :=
    (TauCeti.isOpen_setOf_isFredholm_index_eq _).preimage (by fun_prop)
  have hclos_compl : μ ∈ closure (weylSpec T)ᶜ :=
    (frontier_eq_closure_inter_closure.subset hμ).2
  obtain ⟨z, ⟨_, hzIdx⟩, hzW⟩ := mem_closure_iff.mp hclos_compl _ hopen ⟨hnotE, rfl⟩
  rw [mem_compl_iff, mem_weylSpec_iff, not_not, isWeyl_iff] at hzW
  exact (hclW.closure_eq ▸ hμ.1) (isWeyl_iff.mpr ⟨hnotE, hzIdx.symm.trans hzW.2⟩)

/-! #### Chain (6) (`main.tex:189-190`) and Errata Counterexamples (`main.tex:148-149, 190`) -/

theorem approxPointSpec_subset_leftSpec (T : X →L[ℂ] X) :
    approxPointSpec T ⊆ leftSpec T := fun _ h hl ↦ h ⟨hl.injective, hl.isClosed_range⟩
theorem defectSpec_subset_rightSpec (T : X →L[ℂ] X) :
    defectSpec T ⊆ rightSpec T := fun _ h hr ↦ h hr.surjective
theorem approxPointSpec_inter_defectSpec_subset_leftSpec (T : X →L[ℂ] X) :
    approxPointSpec T ∩ defectSpec T ⊆ leftSpec T :=
  Set.inter_subset_left.trans (approxPointSpec_subset_leftSpec T)
theorem approxPointSpec_inter_defectSpec_subset_rightSpec (T : X →L[ℂ] X) :
    approxPointSpec T ∩ defectSpec T ⊆ rightSpec T :=
  Set.inter_subset_right.trans (defectSpec_subset_rightSpec T)
theorem leftSpec_subset_spec (T : X →L[ℂ] X) : leftSpec T ⊆ spec T := fun _ h ⟨u, hu⟩ ↦
  h ⟨(↑u⁻¹ : X →L[ℂ] X), fun x ↦ by
    have h1 : ((↑u⁻¹ : X →L[ℂ] X) * (↑u : X →L[ℂ] X)) x = x := by rw [Units.inv_mul]; rfl
    rw [ContinuousLinearMap.mul_def, comp_apply, hu] at h1; exact h1⟩
theorem rightSpec_subset_spec (T : X →L[ℂ] X) : rightSpec T ⊆ spec T := fun _ h ⟨u, hu⟩ ↦
  h ⟨(↑u⁻¹ : X →L[ℂ] X), fun x ↦ by
    have h1 : ((↑u : X →L[ℂ] X) * (↑u⁻¹ : X →L[ℂ] X)) x = x := by rw [Units.mul_inv]; rfl
    rw [ContinuousLinearMap.mul_def, comp_apply, hu] at h1; exact h1⟩

/-- Disproof of the swapped $G_-$ / $G_+$ definitions in `main.tex:148-149` on the unilateral
right shift $V$. -/
theorem approxPointSpec_lpRightShift_ne_defectSpec :
    (0 : ℂ) ∉ approxPointSpec (InnerProductSpace.lpRightShift ℂ ℂ) ∧
      (0 : ℂ) ∈ defectSpec (InnerProductSpace.lpRightShift ℂ ℂ) ∧
      approxPointSpec (InnerProductSpace.lpRightShift ℂ ℂ) ≠
        defectSpec (InnerProductSpace.lpRightShift ℂ ℂ) := by
  have hl : (InnerProductSpace.lpRightShift ℂ ℂ -
      (0 : ℂ) • ContinuousLinearMap.id ℂ _).HasLeftInverse :=
    ⟨InnerProductSpace.lpLeftShift ℂ ℂ, fun c ↦ by
      simp [InnerProductSpace.lpLeftShift_lpRightShift (𝕜 := ℂ) (E := ℂ) c]⟩
  have hnot_a : (0 : ℂ) ∉ approxPointSpec (InnerProductSpace.lpRightShift ℂ ℂ) :=
    fun ha ↦ approxPointSpec_subset_leftSpec _ ha hl
  have hmem_su : (0 : ℂ) ∈ defectSpec (InnerProductSpace.lpRightShift ℂ ℂ) := by
    rw [mem_defectSpec_iff, zero_smul, sub_zero]
    exact InnerProductSpace.not_surjective_lpRightShift
  exact ⟨hnot_a, hmem_su, fun heq ↦ hnot_a (heq ▸ hmem_su)⟩

/-- Disproof of the false inclusion $\sigma_l(T) \subseteq \sigma_r(T)$ in `main.tex:190` and its
converse via the unilateral shifts $S$ and $V$. -/
theorem not_forall_leftSpec_subset_rightSpec :
    (0 : ℂ) ∈ leftSpec (InnerProductSpace.lpLeftShift ℂ ℂ) ∧
      (0 : ℂ) ∉ rightSpec (InnerProductSpace.lpLeftShift ℂ ℂ) ∧
      ¬ (leftSpec (InnerProductSpace.lpLeftShift ℂ ℂ) ⊆
        rightSpec (InnerProductSpace.lpLeftShift ℂ ℂ)) ∧
      (0 : ℂ) ∉ leftSpec (InnerProductSpace.lpRightShift ℂ ℂ) ∧
      (0 : ℂ) ∈ rightSpec (InnerProductSpace.lpRightShift ℂ ℂ) ∧
      ¬ (rightSpec (InnerProductSpace.lpRightShift ℂ ℂ) ⊆
        leftSpec (InnerProductSpace.lpRightShift ℂ ℂ)) := by
  have hmem_lS : (0 : ℂ) ∈ leftSpec (InnerProductSpace.lpLeftShift ℂ ℂ) := by
    rw [mem_leftSpec_iff, zero_smul, sub_zero]
    exact fun hl ↦ InnerProductSpace.not_injective_lpLeftShift hl.injective
  have hnot_rS : (0 : ℂ) ∉ rightSpec (InnerProductSpace.lpLeftShift ℂ ℂ) := by
    rw [mem_rightSpec_iff, not_not, zero_smul, sub_zero]
    exact ⟨InnerProductSpace.lpRightShift ℂ ℂ,
      InnerProductSpace.lpLeftShift_lpRightShift (𝕜 := ℂ) (E := ℂ)⟩
  have hnot_lV : (0 : ℂ) ∉ leftSpec (InnerProductSpace.lpRightShift ℂ ℂ) := by
    rw [mem_leftSpec_iff, not_not, zero_smul, sub_zero]
    exact ⟨InnerProductSpace.lpLeftShift ℂ ℂ,
      InnerProductSpace.lpLeftShift_lpRightShift (𝕜 := ℂ) (E := ℂ)⟩
  have hmem_rV : (0 : ℂ) ∈ rightSpec (InnerProductSpace.lpRightShift ℂ ℂ) :=
    defectSpec_subset_rightSpec _ approxPointSpec_lpRightShift_ne_defectSpec.2.1
  exact ⟨hmem_lS, hnot_rS, fun hsub ↦ hnot_rS (hsub hmem_lS),
    hnot_lV, hmem_rV, fun hsub ↦ hnot_lV (hsub hmem_rV)⟩

end SpectralInclusions

/-! ### 6. Banach Transpose (`precomp`) Spectral Dualities and Boundary of `spec` -/

section PrecompDualities

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

theorem isBoundedBelowOp_precomp_iff [CompleteSpace X] [CompleteSpace Y] (T : X →L[ℂ] Y) :
    IsBoundedBelowOp (precomp ℂ T : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X) ↔
      Function.Surjective T := by
  rw [isBoundedBelowOp_iff, isClosed_range_precomp_iff T]; constructor
  · rintro ⟨hinj, hclosed⟩; let _ : IsClosed (T.range : Set Y) := hclosed; intro y
    suffices hy : y ∈ T.range from hy
    rw [← Submodule.Quotient.mk_eq_zero]
    refine (SeparatingDual.eq_zero_iff_forall_dual_eq_zero (R := ℂ) _).mpr fun f ↦ ?_
    have hf0 : (T.range.quotientDualEquivAnnihilator f : StrongDual ℂ Y) = 0 := hinj (by
      have hk : (T.range.quotientDualEquivAnnihilator f : StrongDual ℂ Y) ∈
          (precomp ℂ T : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X).ker := by
        rw [T.ker_precomp_eq_orthogonalBilin_range]
        exact (T.range.quotientDualEquivAnnihilator f).2
      simpa using hk)
    have happ := T.range.quotientDualEquivAnnihilator_apply f y
    rw [hf0, zero_apply] at happ; exact happ.symm
  · intro hsurj
    refine ⟨fun φ ψ hφψ ↦ ContinuousLinearMap.ext fun y ↦ ?_,
      by rw [LinearMap.range_eq_top.mpr hsurj]; exact isClosed_univ⟩
    obtain ⟨x, rfl⟩ := hsurj y; exact DFunLike.congr_fun hφψ x

theorem surjective_precomp_iff [CompleteSpace X] [CompleteSpace Y] (T : X →L[ℂ] Y) :
    Function.Surjective (precomp ℂ T : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X) ↔
      IsBoundedBelowOp T := by
  rw [isBoundedBelowOp_iff]; constructor
  · intro hsurj
    have htop : (precomp ℂ T : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X).range = ⊤ :=
      LinearMap.range_eq_top.mpr hsurj
    refine ⟨LinearMap.ker_eq_bot.mp ?_,
      (isClosed_range_precomp_iff T).mp (by rw [htop]; exact isClosed_univ)⟩
    rw [T.ker_eq_orthogonalBilin_range_precomp, htop, eq_bot_iff]
    intro x hx; rw [Submodule.mem_bot]
    exact (SeparatingDual.eq_zero_iff_forall_dual_eq_zero (R := ℂ) x).mpr fun ψ ↦ hx ψ trivial
  · rintro ⟨hinj, hclosed⟩ φ
    suffices hmem : φ ∈ (precomp ℂ T : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X).range from hmem
    rw [T.range_precomp_eq_orthogonalBilin_ker hclosed]
    intro x hx; simp [hinj (hx.trans (map_zero T).symm)]

theorem hasRightInverse_precomp_of_hasLeftInverse {T : X →L[ℂ] Y} (hT : T.HasLeftInverse) :
    (precomp ℂ T : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X).HasRightInverse := by
  refine ⟨precomp ℂ hT.leftInverse, fun ψ ↦ ?_⟩
  have hcomp : hT.leftInverse.comp T = ContinuousLinearMap.id ℂ X :=
    ContinuousLinearMap.ext hT.leftInverse_leftInverse
  have h1 := DFunLike.congr_fun (precomp_comp (𝕜 := ℂ) T hT.leftInverse) ψ
  rw [hcomp, precomp_id] at h1; exact h1.symm
theorem hasLeftInverse_precomp_of_hasRightInverse {T : X →L[ℂ] Y} (hT : T.HasRightInverse) :
    (precomp ℂ T : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X).HasLeftInverse := by
  refine ⟨precomp ℂ hT.rightInverse, fun φ ↦ ?_⟩
  have hcomp : T.comp hT.rightInverse = ContinuousLinearMap.id ℂ Y :=
    ContinuousLinearMap.ext hT.rightInverse_rightInverse
  have h1 := DFunLike.congr_fun (precomp_comp (𝕜 := ℂ) hT.rightInverse T) φ
  rw [hcomp, precomp_id] at h1; exact h1.symm

theorem isLowerSemiFredholm_precomp_of_isLeftSemiFredholm [CompleteSpace X] [CompleteSpace Y]
    {T : X →L[ℂ] Y} (hT : IsLeftSemiFredholm T) :
    (precomp ℂ T : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X).IsLowerSemiFredholm := by
  have hc : (precomp ℂ T : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X).HasClosedFiniteCoker :=
    (HasClosedFiniteCoker.precomp_iff T).mpr
      (isLeftSemiFredholm_iff_isUpperSemiFredholm_and_closedComplemented_range.mp hT).1
  obtain ⟨q, hpq⟩ := hT.1.exists_isTopCompl
  let P : Y →L[ℂ] Y := T.range.projectionL q hpq
  let Q : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y :=
    ContinuousLinearMap.id ℂ (StrongDual ℂ Y) - precomp ℂ P
  have hQ_idem : IsIdempotentElem Q :=
    ContinuousLinearMap.ext fun φ ↦ ContinuousLinearMap.ext fun y ↦ by
      have hP' : P (P y) = P y :=
        DFunLike.congr_fun (Submodule.isIdempotentElem_projectionL hpq).eq y
      simp [Q, hP']
  have hker_eq : (precomp ℂ T : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X).ker = Q.range := by
    ext φ; constructor
    · intro hφ; refine ⟨φ, ContinuousLinearMap.ext fun y ↦ ?_⟩
      obtain ⟨x, hx⟩ : P y ∈ T.range := Submodule.range_projectionL hpq ▸ ⟨y, rfl⟩
      have hx' : T x = P y := hx; have h0 : φ (T x) = 0 := DFunLike.congr_fun hφ x
      change φ y - φ (P y) = φ y; rw [← hx', h0, sub_zero]
    · rintro ⟨ψ, rfl⟩; ext x
      have hTx : P (T x) = T x := (Submodule.projectionL_eq_self_iff hpq (T x)).mpr ⟨x, rfl⟩
      simp [Q, hTx]
  refine ⟨hc.isStrictMap, hc.isClosed_range, hc.finite_coker, ?_⟩
  rw [hker_eq]; exact hQ_idem.isTopCompl.closedComplemented

theorem isLeftSemiFredholm_precomp_of_isLowerSemiFredholm [CompleteSpace X] [CompleteSpace Y]
    {T : X →L[ℂ] Y} (hT : T.IsLowerSemiFredholm) :
    IsLeftSemiFredholm (precomp ℂ T : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X) := by
  have hu' : (precomp ℂ T : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X).IsUpperSemiFredholm :=
    (IsUpperSemiFredholm.precomp_iff T).mpr hT.hasClosedFiniteCoker
  obtain ⟨q, hpq⟩ := hT.closedComplemented_ker.exists_isTopCompl
  let P : X →L[ℂ] X := T.ker.projectionL q hpq
  let Q : StrongDual ℂ X →L[ℂ] StrongDual ℂ X :=
    ContinuousLinearMap.id ℂ (StrongDual ℂ X) - precomp ℂ P
  have hQ_idem : IsIdempotentElem Q :=
    ContinuousLinearMap.ext fun ψ ↦ ContinuousLinearMap.ext fun x ↦ by
      have hP' : P (P x) = P x :=
        DFunLike.congr_fun (Submodule.isIdempotentElem_projectionL hpq).eq x
      simp [Q, hP']
  have hran_eq : (precomp ℂ T : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X).range = Q.range := by
    rw [T.range_precomp_eq_orthogonalBilin_ker hT.isClosed_range]; ext ψ; constructor
    · intro hψ; refine ⟨ψ, ContinuousLinearMap.ext fun x ↦ ?_⟩
      have h0 : ψ (P x) = 0 := hψ (P x) (Submodule.range_projectionL hpq ▸ ⟨x, rfl⟩)
      simp [Q, h0]
    · rintro ⟨χ, rfl⟩ x hx
      have hPx : P x = x := (Submodule.projectionL_eq_self_iff hpq x).mpr hx
      change (Q χ) x = 0; simp [Q, hPx]
  refine ⟨?_, hu'.finite_ker⟩
  rw [hran_eq]; exact hQ_idem.isTopCompl.closedComplemented

theorem isUpperSemiWeyl_precomp_iff [CompleteSpace X] [CompleteSpace Y] (T : X →L[ℂ] Y) :
    IsUpperSemiWeyl (precomp ℂ T : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X) ↔ IsLowerSemiWeyl T := by
  rw [isUpperSemiWeyl_iff, isLowerSemiWeyl_iff, IsUpperSemiFredholm.precomp_iff]
  refine ⟨fun ⟨hc, hi⟩ ↦ ⟨hc, ?_⟩, fun ⟨hc, hi⟩ ↦ ⟨hc, ?_⟩⟩
  · rw [extendedIndex_precomp T hc.isClosed_range, EReal.neg_le_zero] at hi; exact hi
  · rw [extendedIndex_precomp T hc.isClosed_range, EReal.neg_le_zero]; exact hi
theorem isLowerSemiWeyl_precomp_iff [CompleteSpace X] [CompleteSpace Y] (T : X →L[ℂ] Y) :
    IsLowerSemiWeyl (precomp ℂ T : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X) ↔ IsUpperSemiWeyl T := by
  rw [isLowerSemiWeyl_iff, isUpperSemiWeyl_iff, HasClosedFiniteCoker.precomp_iff]
  have hneg {a : EReal} : 0 ≤ -a ↔ a ≤ 0 := by rw [← EReal.neg_le_neg_iff, neg_zero, neg_neg]
  refine ⟨fun ⟨hu, hi⟩ ↦ ⟨hu, ?_⟩, fun ⟨hu, hi⟩ ↦ ⟨hu, ?_⟩⟩
  · rw [extendedIndex_precomp T hu.isClosed_range, hneg] at hi; exact hi
  · rw [extendedIndex_precomp T hu.isClosed_range, hneg]; exact hi
theorem isSF0_precomp_iff [CompleteSpace X] [CompleteSpace Y] (T : X →L[ℂ] Y) :
    IsSF0 (precomp ℂ T : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X) ↔ IsSF0 T := by
  rw [isSF0_iff, isSF0_iff, IsUpperSemiFredholm.precomp_iff, HasClosedFiniteCoker.precomp_iff,
    or_comm (a := T.HasClosedFiniteCoker)]
  refine and_congr_right fun hsf ↦ ?_
  have hcl : IsClosed (T.range : Set Y) :=
    hsf.elim (fun hu ↦ hu.isClosed_range) (fun hc ↦ hc.isClosed_range)
  have hker' : (precomp ℂ T : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X).ker = ⊥ ↔ T.range = ⊤ := by
    rw [LinearMap.ker_eq_bot, LinearMap.range_eq_top]
    have h1 := isBoundedBelowOp_precomp_iff T; rw [isBoundedBelowOp_iff] at h1
    exact ⟨fun hi ↦ h1.mp ⟨hi, (isClosed_range_precomp_iff T).mpr hcl⟩, fun hs ↦ (h1.mpr hs).1⟩
  have hran' : (precomp ℂ T : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X).range = ⊤ ↔ T.ker = ⊥ := by
    rw [LinearMap.range_eq_top, LinearMap.ker_eq_bot]
    have h1 := surjective_precomp_iff T; rw [isBoundedBelowOp_iff] at h1
    exact ⟨fun hs ↦ (h1.mp hs).1, fun hi ↦ h1.mpr ⟨hi, hcl⟩⟩
  rw [hker', hran', or_comm]

theorem spec_precomp [CompleteSpace X] (T : X →L[ℂ] X) :
    spec (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) = spec T := by
  rw [spec_eq_spectrum, spec_eq_spectrum, spectrum_precomp]
theorem approxPointSpec_precomp [CompleteSpace X] (T : X →L[ℂ] X) :
    approxPointSpec (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) = defectSpec T := by
  ext μ; rw [mem_approxPointSpec_iff, mem_defectSpec_iff, ← precomp_sub_smul_id,
    isBoundedBelowOp_precomp_iff]
theorem defectSpec_precomp [CompleteSpace X] (T : X →L[ℂ] X) :
    defectSpec (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) = approxPointSpec T := by
  ext μ; rw [mem_defectSpec_iff, mem_approxPointSpec_iff, ← precomp_sub_smul_id,
    surjective_precomp_iff]
/-- Boundary inclusion $\partial(\sigma(T)) \subseteq \sigma_a(T) \cap \sigma_{su}(T)$ on a Banach
space (`main.tex:189`). -/
theorem frontier_spec_subset_approxPointSpec_inter_defectSpec [CompleteSpace X] (T : X →L[ℂ] X) :
    frontier (spec T) ⊆ approxPointSpec T ∩ defectSpec T := by
  refine Set.subset_inter ?_ ?_
  · rw [spec_eq_spectrum, approxPointSpec_eq_approximatePointSpectrum]
    exact T.frontier_spectrum_subset_approximatePointSpectrum
  · rw [← spec_precomp T, ← approxPointSpec_precomp T, spec_eq_spectrum,
      approxPointSpec_eq_approximatePointSpectrum]
    exact (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X)
      |>.frontier_spectrum_subset_approximatePointSpectrum
theorem essentialSpec_precomp [CompleteSpace X] (T : X →L[ℂ] X) :
    essentialSpec (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) = essentialSpec T := by
  ext μ; rw [mem_essentialSpec_iff, mem_essentialSpec_iff, ← precomp_sub_smul_id,
    IsFredholm.precomp_iff]
theorem upperSemiFredholmSpec_precomp [CompleteSpace X] (T : X →L[ℂ] X) :
    upperSemiFredholmSpec (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) =
      lowerSemiFredholmSpec T := by
  ext μ; rw [mem_upperSemiFredholmSpec_iff, mem_lowerSemiFredholmSpec_iff, ← precomp_sub_smul_id,
    IsUpperSemiFredholm.precomp_iff]
theorem lowerSemiFredholmSpec_precomp [CompleteSpace X] (T : X →L[ℂ] X) :
    lowerSemiFredholmSpec (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) =
      upperSemiFredholmSpec T := by
  ext μ; rw [mem_lowerSemiFredholmSpec_iff, mem_upperSemiFredholmSpec_iff, ← precomp_sub_smul_id,
    HasClosedFiniteCoker.precomp_iff]
theorem weylSpec_precomp [CompleteSpace X] (T : X →L[ℂ] X) :
    weylSpec (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) = weylSpec T := by
  ext μ; rw [mem_weylSpec_iff, mem_weylSpec_iff, ← precomp_sub_smul_id, IsWeyl.precomp_iff]
theorem upperSemiWeylSpec_precomp [CompleteSpace X] (T : X →L[ℂ] X) :
    upperSemiWeylSpec (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) =
      lowerSemiWeylSpec T := by
  ext μ; rw [mem_upperSemiWeylSpec_iff, mem_lowerSemiWeylSpec_iff, ← precomp_sub_smul_id,
    isUpperSemiWeyl_precomp_iff]
theorem lowerSemiWeylSpec_precomp [CompleteSpace X] (T : X →L[ℂ] X) :
    lowerSemiWeylSpec (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) =
      upperSemiWeylSpec T := by
  ext μ; rw [mem_lowerSemiWeylSpec_iff, mem_upperSemiWeylSpec_iff, ← precomp_sub_smul_id,
    isLowerSemiWeyl_precomp_iff]
theorem katoSpec_precomp [CompleteSpace X] (T : X →L[ℂ] X) :
    katoSpec (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) = katoSpec T := by
  rw [katoSpec_eq_inter, katoSpec_eq_inter, upperSemiFredholmSpec_precomp,
    lowerSemiFredholmSpec_precomp, Set.inter_comm]
theorem sf0Spec_precomp [CompleteSpace X] (T : X →L[ℂ] X) :
    sf0Spec (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) = sf0Spec T := by
  ext μ; rw [mem_sf0Spec_iff, mem_sf0Spec_iff, ← precomp_sub_smul_id, isSF0_precomp_iff]
theorem rightSpec_precomp_subset_leftSpec (T : X →L[ℂ] X) :
    rightSpec (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ⊆ leftSpec T :=
  fun _ h hl ↦ h (by
    rw [← precomp_sub_smul_id]; exact hasRightInverse_precomp_of_hasLeftInverse hl)
theorem leftSpec_precomp_subset_rightSpec (T : X →L[ℂ] X) :
    leftSpec (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ⊆ rightSpec T :=
  fun _ h hr ↦ h (by
    rw [← precomp_sub_smul_id]; exact hasLeftInverse_precomp_of_hasRightInverse hr)
theorem rightSemiFredholmSpec_precomp_subset_leftSemiFredholmSpec [CompleteSpace X]
    (T : X →L[ℂ] X) :
    rightSemiFredholmSpec (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ⊆
      leftSemiFredholmSpec T :=
  fun _ h hl ↦ h (by
    rw [← precomp_sub_smul_id]; exact isLowerSemiFredholm_precomp_of_isLeftSemiFredholm hl)
theorem leftSemiFredholmSpec_precomp_subset_rightSemiFredholmSpec [CompleteSpace X]
    (T : X →L[ℂ] X) :
    leftSemiFredholmSpec (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ⊆
      rightSemiFredholmSpec T :=
  fun _ h hr ↦ h (by
    rw [← precomp_sub_smul_id]; exact isLeftSemiFredholm_precomp_of_isLowerSemiFredholm hr)

end PrecompDualities

end

end Papers.arxiv_0906_5055
