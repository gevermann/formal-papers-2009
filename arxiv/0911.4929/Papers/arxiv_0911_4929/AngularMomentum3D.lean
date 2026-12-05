module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Rezaei Akbarieh, Hossein Motavalli,
   "The Klein-Gordon Equation for the Coulomb Potential in Non-commutative Space",
   arXiv:0911.4929 (v1), https://arxiv.org/abs/0911.4929. Public domain dedication under CC
   Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.MvPolynomial.FischerInner.Basic
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.SolidHarmonics
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_0911_4929.KleinGordonRadial
import PaperLib.Analysis.MvPolynomial.FischerInner.Orthogonal
import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Orthogonality
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Three-Dimensional Non-Commutative Commutators and Orbital Angular Momentum

Formalizes the remaining 3D non-commutative and orbital angular momentum derivations of
`arXiv:0911.4929v1` (`main.tex` lines 62-75, 109-128, 198-204,
and 221-225; Eqs. (1), (6), (7)):

- `Papers.«arxiv-0911.4929».ncThetaTensor`, `ncThetaTensor_antisymm`, `ncThetaTensor_self`,
  `sum_ncThetaTensor_mul`, `sub_half_sum_ncThetaTensor_mul`: antisymmetric 3D Levi-Civita
  non-commutativity tensor and cross-product contraction matching `boppShiftPos`.
- `Papers.«arxiv-0911.4929».boppCoordOp`, `boppMomOp`, `boppCoordOp_commutator`,
  `boppCoordOp_boppMomOp_commutator`, `boppMomOp_commutator`: Bopp-shift position/momentum
  operators and `[x̂_i, x̂_j] = i θ_{ij}`, `[x̂_i, p̂_j] = i δ_{ij}`, `[p̂_i, p̂_j] = 0`
  (`Eqs. (1), (6)`).
- `Papers.«arxiv-0911.4929».moyalStarFirstOrder`, `moyalStarFirstOrder_coord_commutator`:
  first-order Moyal star product and coordinate commutator (`main.tex:72-75`).
- `Papers.«arxiv-0911.4929».inner_boppShift_gradient_radial`: first-order radial Bopp-shift
  gradient expansion (`Eq. (7)`).
- `Papers.«arxiv-0911.4929».angMomZPoly`, `angMomZPoly_isHomogeneous`, `laplacian_angMomZPoly`,
  `angMomZPoly_mem_harmonicSubmodule`, `solidHarmonicY`, `solidHarmonicY_mem_harmonicSubmodule`,
  `solidHarmonicY_ne_zero`, `angMomZPoly_solidHarmonicY`,
  `fischerInner_solidHarmonicY_matrix_element`, `fischerInner_solidHarmonicY_self_ne_zero`,
  `integral_unitSphere3D_angMomZPoly_solidHarmonicY`: orbital angular momentum `L_z` on complex
  solid harmonics and both canonical `MvPolynomial.fischerInner` and unit-normalized `L²(S²)`
  selection rules.
- `Papers.«arxiv-0911.4929».finrank_harmonicSubmodule_three`: `2 * ℓ + 1` degeneracy dimension.

All proved results hold under standard Lean axioms.
-/

public section

namespace Papers.arxiv_0911_4929

open InnerProductSpace MvPolynomial
open scoped Gradient Topology

/-! ### 3D Non-Commutative Tensor & Bopp-Shift Commutators -/

/-- Antisymmetric three-dimensional Levi-Civita non-commutativity tensor `θ_{ij} = ∑_k ε_{ijk} θ_k`,
so `θ_{01} = θ_2` and `-(1 / 2) * ∑_j θ_{ij} p_j = (1 / 2) * (θ × p)_i`. -/
def ncThetaTensor (θ : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  match i, j with
  | 0, 1 => θ 2
  | 0, 2 => -θ 1
  | 1, 0 => -θ 2
  | 1, 2 => θ 0
  | 2, 0 => θ 1
  | 2, 1 => -θ 0
  | _, _ => 0

theorem ncThetaTensor_def :
    ncThetaTensor = fun (θ : Fin 3 → ℝ) (i j : Fin 3) ↦
      match i, j with
      | 0, 1 => θ 2
      | 0, 2 => -θ 1
      | 1, 0 => -θ 2
      | 1, 2 => θ 0
      | 2, 0 => θ 1
      | 2, 1 => -θ 0
      | _, _ => 0 := by
  rfl

@[simp]
theorem ncThetaTensor_apply (θ : Fin 3 → ℝ) (i j : Fin 3) :
    ncThetaTensor θ i j =
      match i, j with
      | 0, 1 => θ 2
      | 0, 2 => -θ 1
      | 1, 0 => -θ 2
      | 1, 2 => θ 0
      | 2, 0 => θ 1
      | 2, 1 => -θ 0
      | _, _ => 0 := by
  rfl

/-- Antisymmetry `θ_{ij} = -θ_{ji}` of `ncThetaTensor`. -/
theorem ncThetaTensor_antisymm (θ : Fin 3 → ℝ) (i j : Fin 3) :
    ncThetaTensor θ i j = -ncThetaTensor θ j i := by
  fin_cases i <;> fin_cases j <;> simp [ncThetaTensor]

/-- Diagonal vanishing `θ_{ii} = 0` of `ncThetaTensor`. -/
theorem ncThetaTensor_self (θ : Fin 3 → ℝ) (i : Fin 3) : ncThetaTensor θ i i = 0 := by
  fin_cases i <;> rfl

/-- Contraction of `ncThetaTensor θ` with a vector `p` equals `-(crossProduct θ p)`. -/
theorem sum_ncThetaTensor_mul (θ p : Fin 3 → ℝ) (i : Fin 3) :
    ∑ j : Fin 3, ncThetaTensor θ i j * p j = -(crossProduct θ p i) := by
  rw [Fin.sum_univ_three, cross_apply]
  fin_cases i <;> simp [ncThetaTensor] <;> ring

/-- Componentwise identification `r_i - (1 / 2) ∑_j θ_{ij} p_j = boppShiftPos θ r p i`
(`main.tex:120-121`). -/
theorem sub_half_sum_ncThetaTensor_mul (θ r p : Fin 3 → ℝ) (i : Fin 3) :
    r i - (1 / 2 : ℝ) * ∑ j : Fin 3, ncThetaTensor θ i j * p j = boppShiftPos θ r p i := by
  rw [sum_ncThetaTensor_mul, boppShiftPos_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Bopp-shifted coordinate operator `(x̂_i ψ)(x) = x_i ψ(x) + (i / 2) ∑_j θ_{ij} ∂_j ψ(x)`
(`main.tex:112, 120` with `p_j = -i ∂_j`, i.e. `x̂_i = x_i - (1 / 2) ∑_j θ_{ij} p_j`). -/
noncomputable def boppCoordOp (θ : Fin 3 → ℝ) (i : Fin 3)
    (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  (x i : ℂ) * ψ x +
    (Complex.I / 2) * ∑ j : Fin 3,
      (ncThetaTensor θ i j : ℂ) * fderiv ℝ ψ x (EuclideanSpace.single j 1)

theorem boppCoordOp_def :
    boppCoordOp = fun θ i (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) x ↦
      (x i : ℂ) * ψ x +
        (Complex.I / 2) * ∑ j : Fin 3,
          (ncThetaTensor θ i j : ℂ) * fderiv ℝ ψ x (EuclideanSpace.single j 1) := by
  rfl

@[simp]
theorem boppCoordOp_apply (θ : Fin 3 → ℝ) (i : Fin 3)
    (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    boppCoordOp θ i ψ x =
      (x i : ℂ) * ψ x +
        (Complex.I / 2) * ∑ j : Fin 3,
          (ncThetaTensor θ i j : ℂ) * fderiv ℝ ψ x (EuclideanSpace.single j 1) := by
  rfl

private noncomputable def coordCLM (j : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) j)

private lemma fderiv_coord_single (j k : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y j : ℂ)) x (EuclideanSpace.single k 1) =
      if k = j then 1 else 0 := by
  change fderiv ℝ (⇑(coordCLM j)) x (EuclideanSpace.single k 1) = _
  rw [ContinuousLinearMap.fderiv]
  have hval : coordCLM j (EuclideanSpace.single k 1) =
      ((EuclideanSpace.single k (1 : ℝ)) j : ℂ) := rfl
  rw [hval]
  simp only [PiLp.single_apply, eq_comm]
  split_ifs <;> simp

private lemma fderiv_boppCoordOp_apply (θ : Fin 3 → ℝ) (j k : Fin 3)
    {ψ : EuclideanSpace ℝ (Fin 3) → ℂ} {x : EuclideanSpace ℝ (Fin 3)}
    (hψ : ContDiffAt ℝ 2 ψ x) :
    fderiv ℝ (boppCoordOp θ j ψ) x (EuclideanSpace.single k 1) =
      (x j : ℂ) * fderiv ℝ ψ x (EuclideanSpace.single k 1) +
        (if k = j then (1 : ℂ) else 0) * ψ x +
        (Complex.I / 2) * ∑ l : Fin 3, (ncThetaTensor θ j l : ℂ) *
          fderiv ℝ (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single l 1)) x
            (EuclideanSpace.single k 1) := by
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun l ↦ EuclideanSpace.single l 1
  have hψ_diff : DifferentiableAt ℝ ψ x := hψ.differentiableAt (by decide)
  have hc_diff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y j : ℂ)) x :=
    (coordCLM j).differentiableAt
  have hmul_diff : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y j : ℂ) * ψ y) x := hc_diff.mul hψ_diff
  have hterm_diff : ∀ l : Fin 3, DifferentiableAt ℝ
      (fun y ↦ (ncThetaTensor θ j l : ℂ) * fderiv ℝ ψ y (e l)) x := fun l ↦
    ((hψ.hasFDerivAt_fderiv_apply (by simp) (e l)).differentiableAt).const_mul _
  have hsum_diff : DifferentiableAt ℝ
      (fun y ↦ ∑ l : Fin 3, (ncThetaTensor θ j l : ℂ) * fderiv ℝ ψ y (e l)) x :=
    DifferentiableAt.fun_sum fun l _ ↦ hterm_diff l
  have hfn_eq : boppCoordOp θ j ψ =
      (fun y ↦ (y j : ℂ) * ψ y) +
        fun y ↦ (Complex.I / 2) *
          ∑ l : Fin 3, (ncThetaTensor θ j l : ℂ) * fderiv ℝ ψ y (e l) := by ext y; rfl
  rw [hfn_eq, fderiv_add hmul_diff (hsum_diff.const_mul _), add_apply]
  have h1 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y j : ℂ) * ψ y) x (e k) =
      (x j : ℂ) * fderiv ℝ ψ x (e k) + (if k = j then (1 : ℂ) else 0) * ψ x := by
    change fderiv ℝ ((fun y : EuclideanSpace ℝ (Fin 3) ↦ (y j : ℂ)) * ψ) x (e k) = _
    rw [fderiv_mul hc_diff hψ_diff, add_apply, smul_apply, smul_apply,
      fderiv_coord_single, smul_eq_mul, smul_eq_mul, mul_comm (ψ x)]
  have h2 : fderiv ℝ (fun y ↦ (Complex.I / 2) *
        ∑ l : Fin 3, (ncThetaTensor θ j l : ℂ) * fderiv ℝ ψ y (e l)) x (e k) =
      (Complex.I / 2) * ∑ l : Fin 3, (ncThetaTensor θ j l : ℂ) *
        fderiv ℝ (fun y ↦ fderiv ℝ ψ y (e l)) x (e k) := by
    rw [fderiv_const_mul hsum_diff, smul_apply, smul_eq_mul,
      fderiv_fun_sum (fun l _ ↦ hterm_diff l), sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hdl := (hψ.hasFDerivAt_fderiv_apply (by simp) (e l)).differentiableAt
    rw [fderiv_const_mul hdl, smul_apply, smul_eq_mul]
  rw [h1, h2]

/-- Canonical non-commutative position commutator `[x̂_i, x̂_j] ψ = i θ_{ij} ψ` (`Eq. (1)`). -/
theorem boppCoordOp_commutator (θ : Fin 3 → ℝ) (i j : Fin 3)
    {ψ : EuclideanSpace ℝ (Fin 3) → ℂ} {x : EuclideanSpace ℝ (Fin 3)}
    (hψ : ContDiffAt ℝ 2 ψ x) :
    boppCoordOp θ i (boppCoordOp θ j ψ) x - boppCoordOp θ j (boppCoordOp θ i ψ) x =
      Complex.I * (ncThetaTensor θ i j : ℂ) * ψ x := by
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun l ↦ EuclideanSpace.single l 1
  have hcomm : ∀ k l : Fin 3,
      fderiv ℝ (fun y ↦ fderiv ℝ ψ y (e l)) x (e k) =
        fderiv ℝ (fun y ↦ fderiv ℝ ψ y (e k)) x (e l) :=
    fun k l ↦ TauCeti.fderiv_fderiv_apply_comm hψ (by simp) (e l) (e k)
  simp only [boppCoordOp_apply, fderiv_boppCoordOp_apply θ _ _ hψ, Fin.sum_univ_three]
  rw [hcomm 1 0, hcomm 2 0, hcomm 2 1]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Canonical momentum operator `(p̂_j ψ)(x) = -i ∂_j ψ(x)` (`Eqs. (1), (6)`). -/
noncomputable def boppMomOp (j : Fin 3)
    (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  (-Complex.I) * fderiv ℝ ψ x (EuclideanSpace.single j 1)

theorem boppMomOp_def :
    boppMomOp = fun j (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) x ↦
      (-Complex.I) * fderiv ℝ ψ x (EuclideanSpace.single j 1) := by
  rfl

@[simp]
theorem boppMomOp_apply (j : Fin 3)
    (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    boppMomOp j ψ x = (-Complex.I) * fderiv ℝ ψ x (EuclideanSpace.single j 1) := by
  rfl

private lemma fderiv_boppMomOp_apply (j k : Fin 3) {ψ : EuclideanSpace ℝ (Fin 3) → ℂ}
    {x : EuclideanSpace ℝ (Fin 3)} (hψ : ContDiffAt ℝ 2 ψ x) :
    fderiv ℝ (boppMomOp j ψ) x (EuclideanSpace.single k 1) =
      (-Complex.I) *
        fderiv ℝ (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single j 1)) x
          (EuclideanSpace.single k 1) := by
  have hd : DifferentiableAt ℝ
      (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single j 1)) x :=
    (hψ.hasFDerivAt_fderiv_apply (by simp) (EuclideanSpace.single j 1)).differentiableAt
  change fderiv ℝ (fun y ↦ (-Complex.I) * fderiv ℝ ψ y (EuclideanSpace.single j 1)) x
      (EuclideanSpace.single k 1) = _
  rw [fderiv_const_mul hd, smul_apply, smul_eq_mul]

/-- Canonical position-momentum commutator `[x̂_i, p̂_j] ψ = i δ_{ij} ψ` (`Eq. (1)`). -/
theorem boppCoordOp_boppMomOp_commutator (θ : Fin 3 → ℝ) (i j : Fin 3)
    {ψ : EuclideanSpace ℝ (Fin 3) → ℂ} {x : EuclideanSpace ℝ (Fin 3)}
    (hψ : ContDiffAt ℝ 2 ψ x) :
    boppCoordOp θ i (boppMomOp j ψ) x - boppMomOp j (boppCoordOp θ i ψ) x =
      Complex.I * (if i = j then (1 : ℂ) else 0) * ψ x := by
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun l ↦ EuclideanSpace.single l 1
  have hcomm : ∀ k l : Fin 3,
      fderiv ℝ (fun y ↦ fderiv ℝ ψ y (e l)) x (e k) =
        fderiv ℝ (fun y ↦ fderiv ℝ ψ y (e k)) x (e l) :=
    fun k l ↦ TauCeti.fderiv_fderiv_apply_comm hψ (by simp) (e l) (e k)
  simp only [boppCoordOp_apply, boppMomOp_apply, fderiv_boppMomOp_apply j _ hψ,
    fderiv_boppCoordOp_apply θ i j hψ, Fin.sum_univ_three]
  rw [hcomm 0 j, hcomm 1 j, hcomm 2 j]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Canonical momentum-momentum commutator `[p̂_i, p̂_j] ψ = 0` (`Eq. (1)`). -/
theorem boppMomOp_commutator (i j : Fin 3)
    {ψ : EuclideanSpace ℝ (Fin 3) → ℂ} {x : EuclideanSpace ℝ (Fin 3)}
    (hψ : ContDiffAt ℝ 2 ψ x) :
    boppMomOp i (boppMomOp j ψ) x - boppMomOp j (boppMomOp i ψ) x = 0 := by
  simp only [boppMomOp_apply, fderiv_boppMomOp_apply _ _ hψ]
  rw [TauCeti.fderiv_fderiv_apply_comm hψ (by simp)
    (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)]
  ring

/-- First-order Moyal star product `(f ⋆₁ g)(x) = f(x) g(x) + (i / 2) ∑_{j,k} θ_{jk} ∂_j f ∂_k g`
(`main.tex:72-75`). -/
noncomputable def moyalStarFirstOrder (θ : Fin 3 → ℝ)
    (f g : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  f x * g x +
    (Complex.I / 2) * ∑ j : Fin 3, ∑ k : Fin 3,
      (ncThetaTensor θ j k : ℂ) *
        fderiv ℝ f x (EuclideanSpace.single j 1) *
        fderiv ℝ g x (EuclideanSpace.single k 1)

theorem moyalStarFirstOrder_def :
    moyalStarFirstOrder = fun θ (f g : EuclideanSpace ℝ (Fin 3) → ℂ) x ↦
      f x * g x +
        (Complex.I / 2) * ∑ j : Fin 3, ∑ k : Fin 3,
          (ncThetaTensor θ j k : ℂ) *
            fderiv ℝ f x (EuclideanSpace.single j 1) *
            fderiv ℝ g x (EuclideanSpace.single k 1) := by
  rfl

@[simp]
theorem moyalStarFirstOrder_apply (θ : Fin 3 → ℝ)
    (f g : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    moyalStarFirstOrder θ f g x =
      f x * g x +
        (Complex.I / 2) * ∑ j : Fin 3, ∑ k : Fin 3,
          (ncThetaTensor θ j k : ℂ) *
            fderiv ℝ f x (EuclideanSpace.single j 1) *
            fderiv ℝ g x (EuclideanSpace.single k 1) := by
  rfl

/-- First-order Moyal star commutator of coordinate functions `[x_i, x_j]_{⋆₁} = i θ_{ij}`. -/
theorem moyalStarFirstOrder_coord_commutator (θ : Fin 3 → ℝ) (i j : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) :
    moyalStarFirstOrder θ (fun y ↦ (y i : ℂ)) (fun y ↦ (y j : ℂ)) x -
      moyalStarFirstOrder θ (fun y ↦ (y j : ℂ)) (fun y ↦ (y i : ℂ)) x =
      Complex.I * (ncThetaTensor θ i j : ℂ) := by
  simp only [moyalStarFirstOrder_apply, fderiv_coord_single, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- First-order Bopp-shift gradient identity for a radial potential `V ‖y‖` (`main.tex:121-125`). -/
theorem inner_boppShift_gradient_radial {V : ℝ → ℝ} {r p θ : EuclideanSpace ℝ (Fin 3)}
    (hr : r ≠ 0) (hV : DifferentiableAt ℝ V ‖r‖) :
    (1 / 2 : ℝ) *
        inner ℝ (WithLp.toLp 2 (crossProduct θ.ofLp p.ofLp))
          (∇ (fun y : EuclideanSpace ℝ (Fin 3) ↦ V ‖y‖) r) =
      -(θ.ofLp ⬝ᵥ angMom r.ofLp p.ofLp) / (2 * ‖r‖) * deriv V ‖r‖ := by
  have hnorm_grad : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) (‖r‖⁻¹ • r) r := by
    have hg := hasFDerivAt_iff_hasGradientAt.mp (TauCeti.hasFDerivAt_norm_of_ne hr)
    have heq : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm
        (‖r‖⁻¹ • innerSL ℝ r) = ‖r‖⁻¹ • r := by
      apply ext_inner_right ℝ
      intro v
      rw [InnerProductSpace.toDual_symm_apply, FunLike.coe_smul, Pi.smul_apply,
        innerSL_apply_apply, smul_eq_mul, real_inner_smul_left, real_inner_comm]
    rwa [heq] at hg
  have hcomp := hV.hasDerivAt.comp_hasGradientAt hnorm_grad
  have hgrad : ∇ (fun y : EuclideanSpace ℝ (Fin 3) ↦ V ‖y‖) r = (deriv V ‖r‖ / ‖r‖) • r := by
    change ∇ (V ∘ norm) r = _
    rw [hcomp.gradient, smul_smul, div_eq_mul_inv]
  rw [hgrad, inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial]
  rw [dotProduct_comm r.ofLp, dotProduct_crossProduct_self_right θ.ofLp r.ofLp p.ofLp]
  ring

/-! ### 3D Orbital Angular Momentum `L_z` on Complex Solid Harmonics & Selection Rule -/

/-- Polynomial z-component of orbital angular momentum `L_z = -i (X_0 ∂_1 - X_1 ∂_0)` on
`ℂ[X_0, X_1, X_2]`. -/
noncomputable def angMomZPoly : MvPolynomial (Fin 3) ℂ →ₗ[ℂ] MvPolynomial (Fin 3) ℂ :=
  (-Complex.I) •
    ((MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℂ) •
        MvPolynomial.pderiv (R := ℂ) (1 : Fin 3) -
      (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) ℂ) •
        MvPolynomial.pderiv (R := ℂ) (0 : Fin 3))

theorem angMomZPoly_def :
    angMomZPoly =
      (-Complex.I) •
        ((MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℂ) •
            MvPolynomial.pderiv (R := ℂ) (1 : Fin 3) -
          (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) ℂ) •
            MvPolynomial.pderiv (R := ℂ) (0 : Fin 3)) := by
  rfl

@[simp]
theorem angMomZPoly_apply (p : MvPolynomial (Fin 3) ℂ) :
    angMomZPoly p =
      (-Complex.I) • (MvPolynomial.X 0 * MvPolynomial.pderiv 1 p -
        MvPolynomial.X 1 * MvPolynomial.pderiv 0 p) := by
  rfl

/-- `angMomZPoly` preserves polynomial homogeneity of every degree `ℓ`. -/
theorem angMomZPoly_isHomogeneous {p : MvPolynomial (Fin 3) ℂ} {ℓ : ℕ}
    (hp : p.IsHomogeneous ℓ) : (angMomZPoly p).IsHomogeneous ℓ := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · have hp0 : p = MvPolynomial.C (p.coeff 0) := by
      ext d
      by_cases hd : d = 0
      · subst hd; simp
      · rw [MvPolynomial.coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hd]
        by_contra hc
        have h0 := hp hc
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
          Fin.sum_univ_three] at h0
        simp only [Pi.one_apply, smul_eq_mul, mul_one] at h0
        apply hd
        ext i
        fin_cases i <;> simp <;> omega
    rw [hp0, angMomZPoly_apply, MvPolynomial.pderiv_C, MvPolynomial.pderiv_C,
      mul_zero, mul_zero, sub_self, smul_zero]
    exact MvPolynomial.isHomogeneous_zero _ _ _
  · rw [angMomZPoly_apply]
    have h0 : (MvPolynomial.X (0 : Fin 3) * MvPolynomial.pderiv 1 p).IsHomogeneous ℓ := by
      have h := MvPolynomial.IsHomogeneous.mul
        (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 3)) (MvPolynomial.IsHomogeneous.pderiv hp (i := 1))
      rwa [show 1 + (ℓ - 1) = ℓ by omega] at h
    have h1 : (MvPolynomial.X (1 : Fin 3) * MvPolynomial.pderiv 0 p).IsHomogeneous ℓ := by
      have h := MvPolynomial.IsHomogeneous.mul
        (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 3)) (MvPolynomial.IsHomogeneous.pderiv hp (i := 0))
      rwa [show 1 + (ℓ - 1) = ℓ by omega] at h
    rw [Algebra.smul_def]
    have hm := (MvPolynomial.isHomogeneous_C (Fin 3) (-Complex.I)).mul (h0.sub h1)
    rwa [zero_add] at hm

private lemma laplacian_X_mul_pderiv (a b : Fin 3) (p : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial.laplacian (MvPolynomial.X a * MvPolynomial.pderiv b p) =
      2 * MvPolynomial.pderiv b (MvPolynomial.pderiv a p) +
        MvPolynomial.X a * MvPolynomial.pderiv b (MvPolynomial.laplacian p) := by
  rw [MvPolynomial.laplacian_apply, MvPolynomial.laplacian_apply,
    map_sum (MvPolynomial.pderiv b)]
  have hterm : ∀ i : Fin 3,
      MvPolynomial.pderiv i (MvPolynomial.pderiv i
          (MvPolynomial.X a * MvPolynomial.pderiv b p)) =
        2 * (Pi.single a (1 : MvPolynomial (Fin 3) ℂ) : Fin 3 → MvPolynomial (Fin 3) ℂ) i *
          MvPolynomial.pderiv b (MvPolynomial.pderiv i p) +
        MvPolynomial.X a * MvPolynomial.pderiv b (MvPolynomial.pderiv i (MvPolynomial.pderiv i p))
          := by
    intro i
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add,
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X]
    by_cases h : i = a
    · subst h
      simp [Pi.single_eq_same, MvPolynomial.pderiv_comm i b]
      ring
    · simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (Ne.symm h), MvPolynomial.pderiv_comm i b]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  rw [Fin.sum_univ_three]
  fin_cases a <;> simp

/-- `angMomZPoly` commutes with the polynomial Laplacian. -/
theorem laplacian_angMomZPoly (p : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial.laplacian (angMomZPoly p) = angMomZPoly (MvPolynomial.laplacian p) := by
  simp only [angMomZPoly_apply, map_smul, map_sub, laplacian_X_mul_pderiv]
  rw [MvPolynomial.pderiv_comm 1 0 p]
  ring

/-- `angMomZPoly` maps degree-`ℓ` harmonic polynomials into `harmonicSubmodule (Fin 3) ℂ ℓ`. -/
theorem angMomZPoly_mem_harmonicSubmodule {ℓ : ℕ} {p : MvPolynomial (Fin 3) ℂ}
    (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℂ ℓ) :
    angMomZPoly p ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℂ ℓ := by
  rw [MvPolynomial.mem_harmonicSubmodule_iff] at hp ⊢
  exact ⟨angMomZPoly_isHomogeneous hp.1, by rw [laplacian_angMomZPoly, hp.2, map_zero]⟩

/-- Explicit complex solid harmonic polynomial `r ^ ℓ Y_ℓ^m(θ, φ)` in `ℂ[X_0, X_1, X_2]` built from
`(X_0 ± i X_1) ^ |m|` and the homogenized associated Legendre polynomial. -/
noncomputable def solidHarmonicY (ℓ : ℕ) (m : ℤ) : MvPolynomial (Fin 3) ℂ :=
  SphericalHarmonic.solidHarmonicPoly3D ℓ m

theorem solidHarmonicY_def :
    solidHarmonicY = fun ℓ m ↦ SphericalHarmonic.solidHarmonicPoly3D ℓ m := by
  rfl

@[simp]
theorem solidHarmonicY_apply (ℓ : ℕ) (m : ℤ) :
    solidHarmonicY ℓ m = SphericalHarmonic.solidHarmonicPoly3D ℓ m := by
  rfl

/-- Every `solidHarmonicY ℓ m` is a degree-`ℓ` 3D harmonic polynomial. -/
theorem solidHarmonicY_mem_harmonicSubmodule (ℓ : ℕ) (m : ℤ) :
    solidHarmonicY ℓ m ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℂ ℓ :=
  SphericalHarmonic.solidHarmonicPoly3D_mem_complexHarmonicHomog3D ℓ m

private lemma iterate_derivative_legendre_leadingCoeff_ne_zero {ℓ k : ℕ} (hk : k ≤ ℓ) :
    ((Polynomial.derivative^[k]) (Polynomial.legendre ℓ)).coeff (ℓ - k) ≠ 0 := by
  induction k with
  | zero =>
      simp only [Function.iterate_zero, id_eq, Nat.sub_zero]
      rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
      · rw [Polynomial.legendre_zero]; simp
      · have hdeg : (Polynomial.legendre ℓ).natDegree = ℓ := Polynomial.natDegree_legendre ℓ
        have hne : Polynomial.legendre ℓ ≠ 0 := by
          intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega
        have hlc := Polynomial.leadingCoeff_ne_zero.mpr hne
        rw [Polynomial.leadingCoeff, hdeg] at hlc
        exact hlc
  | succ k ih =>
      have hk' : k ≤ ℓ := by omega
      rw [Function.iterate_succ_apply', Polynomial.coeff_derivative]
      have hidx : ℓ - (k + 1) + 1 = ℓ - k := by omega
      rw [hidx]
      have hcast : ((ℓ - (k + 1) : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      exact mul_ne_zero (ih hk') hcast

/-- Non-vanishing of `solidHarmonicY ℓ m` for `-ℓ ≤ m ≤ ℓ`. -/
theorem solidHarmonicY_ne_zero {ℓ : ℕ} {m : ℤ} (hm1 : -(ℓ : ℤ) ≤ m) (hm2 : m ≤ (ℓ : ℤ)) :
    solidHarmonicY ℓ m ≠ 0 := by
  have habs : |m| ≤ (ℓ : ℤ) := abs_le.mpr ⟨hm1, hm2⟩
  have hk : m.natAbs ≤ ℓ := by omega
  let pt : Fin 3 → ℂ := ![Complex.I, 0, 1]
  have heval_ne : MvPolynomial.eval pt (solidHarmonicY ℓ m) ≠ 0 := by
    rw [solidHarmonicY_apply, SphericalHarmonic.solidHarmonicPoly3D_def,
      ite_eq_left_iff.mpr fun h ↦ absurd habs h, map_mul, map_mul, map_pow,
      MvPolynomial.eval_C, MvPolynomial.eval_add, MvPolynomial.eval_mul,
      MvPolynomial.eval_C, MvPolynomial.eval_X, MvPolynomial.eval_X]
    have hnf : SphericalHarmonic.normFactor ℓ m ≠ 0 :=
      (SphericalHarmonic.normFactor_pos habs).ne'
    have hsign : (if 0 ≤ m then (-1 : ℝ) ^ m.natAbs
        else ((ℓ - m.natAbs).factorial : ℝ) / ((ℓ + m.natAbs).factorial : ℝ)) ≠ 0 := by
      split_ifs
      · exact pow_ne_zero _ (by norm_num)
      · positivity
    have hc : (((SphericalHarmonic.normFactor ℓ m *
        (if 0 ≤ m then (-1 : ℝ) ^ m.natAbs
          else ((ℓ - m.natAbs).factorial : ℝ) / ((ℓ + m.natAbs).factorial : ℝ)) : ℝ)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_ne_zero hnf hsign)
    have haz : (pt 0 + (if 0 ≤ m then Complex.I else -Complex.I) * pt 1) ^ m.natAbs ≠ 0 := by
      simp [pt, Complex.I_ne_zero]
    have hnormSq : MvPolynomial.eval pt (MvPolynomial.normSq (Fin 3) ℂ) = 0 := by
      rw [MvPolynomial.eval_normSq, Fin.sum_univ_three]
      simp [pt, Complex.I_sq]
    have hzonal : MvPolynomial.eval pt (SphericalHarmonic.solidZonal3D ℓ m.natAbs) =
        (((Polynomial.derivative^[m.natAbs]) (Polynomial.legendre ℓ)).coeff
          (ℓ - m.natAbs) : ℂ) := by
      rw [SphericalHarmonic.solidZonal3D_def, map_sum, Finset.sum_eq_single (ℓ - m.natAbs)]
      · simp [pt]
      · intro j hj _
        have hjle : j ≤ ℓ - m.natAbs := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        split_ifs with hev
        · have hpos : 0 < (ℓ - m.natAbs - j) / 2 := by omega
          simp [map_mul, map_pow, hnormSq, zero_pow hpos.ne']
        · simp
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
    have hlead : (((Polynomial.derivative^[m.natAbs]) (Polynomial.legendre ℓ)).coeff
        (ℓ - m.natAbs) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (iterate_derivative_legendre_leadingCoeff_ne_zero hk)
    rw [hzonal]
    exact mul_ne_zero (mul_ne_zero hc haz) hlead
  intro h0
  rw [h0, map_zero] at heval_ne
  exact heval_ne rfl

private lemma angMomZPoly_mul (p q : MvPolynomial (Fin 3) ℂ) :
    angMomZPoly (p * q) = angMomZPoly p * q + p * angMomZPoly q := by
  simp only [angMomZPoly_apply, MvPolynomial.pderiv_mul, Algebra.smul_def]
  ring

private lemma angMomZPoly_pow (p : MvPolynomial (Fin 3) ℂ) (n : ℕ) :
    angMomZPoly (p ^ n) = (n : ℂ) • (p ^ (n - 1) * angMomZPoly p) := by
  induction n with
  | zero => simp [angMomZPoly_apply]
  | succ n ih =>
      rw [pow_succ', angMomZPoly_mul, ih]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have hpow : p * p ^ (n - 1) = p ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn]
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
          Algebra.smul_def, map_add, map_one]
        calc
          angMomZPoly p * p ^ n +
              p * ((algebraMap ℂ (MvPolynomial (Fin 3) ℂ) n) * (p ^ (n - 1) * angMomZPoly p)) =
              angMomZPoly p * p ^ n +
                (algebraMap ℂ (MvPolynomial (Fin 3) ℂ) n) * ((p * p ^ (n -
                  1)) * angMomZPoly p) := by
            ring
          _ = ((algebraMap ℂ (MvPolynomial (Fin 3) ℂ) n) + 1) * (p ^ n * angMomZPoly p) := by
            rw [hpow]; ring

private lemma angMomZPoly_solidZonal3D (ℓ k : ℕ) :
    angMomZPoly (SphericalHarmonic.solidZonal3D ℓ k) = 0 := by
  have hC : ∀ c : ℂ, angMomZPoly (MvPolynomial.C c) = 0 := fun c ↦ by simp [angMomZPoly_apply]
  have hX2 : angMomZPoly (MvPolynomial.X (2 : Fin 3)) = 0 := by
    simp [angMomZPoly_apply, MvPolynomial.pderiv_X]
  have hns : angMomZPoly (MvPolynomial.normSq (Fin 3) ℂ) = 0 := by
    simp [angMomZPoly_apply, MvPolynomial.pderiv_normSq]; ring
  rw [SphericalHarmonic.solidZonal3D_def, map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  split_ifs with hev
  · rw [angMomZPoly_mul, angMomZPoly_mul, hC, zero_mul, zero_add,
      angMomZPoly_pow (MvPolynomial.X 2) j, hX2, mul_zero, smul_zero, mul_zero, zero_mul, zero_add,
      angMomZPoly_pow (MvPolynomial.normSq (Fin 3) ℂ), hns, mul_zero, smul_zero, mul_zero]
  · exact map_zero _

/-- Eigenvalue equation `L_z Y_ℓ^m = m Y_ℓ^m` (`main.tex:202-203`). -/
theorem angMomZPoly_solidHarmonicY {ℓ : ℕ} {m : ℤ}
    (hm1 : -(ℓ : ℤ) ≤ m) (hm2 : m ≤ (ℓ : ℤ)) :
    angMomZPoly (solidHarmonicY ℓ m) = (m : ℂ) • solidHarmonicY ℓ m := by
  have habs : |m| ≤ (ℓ : ℤ) := abs_le.mpr ⟨hm1, hm2⟩
  let s : ℂ := if 0 ≤ m then Complex.I else -Complex.I
  let z : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 0 + MvPolynomial.C s * MvPolynomial.X 1
  have hI : MvPolynomial.C Complex.I ^ 2 = (-1 : MvPolynomial (Fin 3) ℂ) := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have hz_eig : angMomZPoly z = (if 0 ≤ m then (1 : ℂ) else -1) • z := by
    simp only [z, angMomZPoly_apply, map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
      MvPolynomial.pderiv_X, Algebra.smul_def, ← MvPolynomial.C_eq_algebraMap, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    dsimp only [s]
    split_ifs
    · simp only [map_neg, map_one]
      linear_combination -MvPolynomial.X (0 : Fin 3) * hI
    · simp only [map_neg, map_one]
      linear_combination MvPolynomial.X (0 : Fin 3) * hI
  have hz_pow : angMomZPoly (z ^ m.natAbs) = (m : ℂ) • z ^ m.natAbs := by
    rw [angMomZPoly_pow, hz_eig]
    rcases Nat.eq_zero_or_pos m.natAbs with hk0 | hkpos
    · have hm0 : m = 0 := Int.natAbs_eq_zero.mp hk0
      simp [hm0]
    · have hpow : z ^ (m.natAbs - 1) * ((if 0 ≤ m then (1 : ℂ) else -1) • z) =
          (if 0 ≤ m then (1 : ℂ) else -1) • z ^ m.natAbs := by
        rw [mul_smul_comm, ← pow_succ, Nat.sub_add_cancel hkpos]
      rw [hpow, smul_smul]
      congr 1
      by_cases hm0 : 0 ≤ m
      · simp [hm0]
      · push Not at hm0
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hm0), ← Int.cast_natCast,
          Int.ofNat_natAbs_of_nonpos hm0.le]
        push_cast
        ring
  dsimp only [z, s] at hz_pow
  rw [solidHarmonicY_apply, SphericalHarmonic.solidHarmonicPoly3D_def,
    ite_eq_left_iff.mpr fun h ↦ absurd habs h, angMomZPoly_mul, angMomZPoly_mul,
    angMomZPoly_solidZonal3D, mul_zero, add_zero]
  have hC0 : ∀ c : ℂ, angMomZPoly (MvPolynomial.C c) = 0 := fun c ↦ by simp [angMomZPoly_apply]
  rw [hC0, zero_mul, zero_add, hz_pow, Algebra.smul_def, Algebra.smul_def]
  ring

private lemma fischerInner_angMomZPoly_left (p q : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial.fischerInner (angMomZPoly p) q = MvPolynomial.fischerInner p (angMomZPoly q) := by
  simp only [angMomZPoly_apply, MvPolynomial.fischerInner_smul_left,
    MvPolynomial.fischerInner_smul_right, MvPolynomial.fischerInner_sub_left,
    MvPolynomial.fischerInner_sub_right, MvPolynomial.fischerInner_X_mul_left,
    MvPolynomial.fischerInner_pderiv_left, star_neg, Complex.star_def, Complex.conj_I, neg_neg]
  ring

/-- Matrix-element selection rule `⟨Y_ℓ^m, L_z Y_ℓ^{m'}⟩_F = m δ_{m,m'} ⟨Y_ℓ^m, Y_ℓ^m⟩_F`
for the canonical Fischer inner product `MvPolynomial.fischerInner` (`main.tex:202-203`). -/
theorem fischerInner_solidHarmonicY_matrix_element {ℓ : ℕ} {m m' : ℤ}
    (hm1 : -(ℓ : ℤ) ≤ m) (hm2 : m ≤ (ℓ : ℤ))
    (hm1' : -(ℓ : ℤ) ≤ m') (hm2' : m' ≤ (ℓ : ℤ)) :
    MvPolynomial.fischerInner (solidHarmonicY ℓ m) (angMomZPoly (solidHarmonicY ℓ m')) =
      if m = m' then
        (m : ℂ) * MvPolynomial.fischerInner (solidHarmonicY ℓ m) (solidHarmonicY ℓ m)
      else 0 := by
  have h1 : MvPolynomial.fischerInner (solidHarmonicY ℓ m) (angMomZPoly (solidHarmonicY ℓ m')) =
      (m' : ℂ) * MvPolynomial.fischerInner (solidHarmonicY ℓ m) (solidHarmonicY ℓ m') := by
    rw [angMomZPoly_solidHarmonicY hm1' hm2', MvPolynomial.fischerInner_smul_right]
  have h2 : MvPolynomial.fischerInner (solidHarmonicY ℓ m) (angMomZPoly (solidHarmonicY ℓ m')) =
      (m : ℂ) * MvPolynomial.fischerInner (solidHarmonicY ℓ m) (solidHarmonicY ℓ m') := by
    rw [← fischerInner_angMomZPoly_left, angMomZPoly_solidHarmonicY hm1 hm2,
      MvPolynomial.fischerInner_smul_left]
    simp
  split_ifs with heq
  · subst heq; exact h1
  · have hdiff : ((m' : ℂ) - (m : ℂ)) *
        MvPolynomial.fischerInner (solidHarmonicY ℓ m) (solidHarmonicY ℓ m') = 0 := by
      calc
        ((m' : ℂ) - (m : ℂ)) *
            MvPolynomial.fischerInner (solidHarmonicY ℓ m) (solidHarmonicY ℓ m') =
            (m' : ℂ) * MvPolynomial.fischerInner (solidHarmonicY ℓ m) (solidHarmonicY ℓ m') -
              (m : ℂ) * MvPolynomial.fischerInner (solidHarmonicY ℓ m) (solidHarmonicY ℓ m') := by
          ring
        _ = MvPolynomial.fischerInner (solidHarmonicY ℓ m) (angMomZPoly (solidHarmonicY ℓ m')) -
              MvPolynomial.fischerInner (solidHarmonicY ℓ m)
                (angMomZPoly (solidHarmonicY ℓ m')) := by
          rw [← h1, ← h2]
        _ = 0 := sub_self _
    have hne : (m' : ℂ) - (m : ℂ) ≠ 0 := by
      rw [← Int.cast_sub]
      exact Int.cast_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm heq))
    have horth : MvPolynomial.fischerInner (solidHarmonicY ℓ m) (solidHarmonicY ℓ m') = 0 :=
      (mul_eq_zero.mp hdiff).resolve_left hne
    rw [h1, horth, mul_zero]

/-- Non-vanishing of the canonical Fischer self-inner product of `solidHarmonicY ℓ m`. -/
theorem fischerInner_solidHarmonicY_self_ne_zero {ℓ : ℕ} {m : ℤ}
    (hm1 : -(ℓ : ℤ) ≤ m) (hm2 : m ≤ (ℓ : ℤ)) :
    MvPolynomial.fischerInner (solidHarmonicY ℓ m) (solidHarmonicY ℓ m) ≠ 0 :=
  MvPolynomial.fischerInner_self_eq_zero_iff.not.mpr (solidHarmonicY_ne_zero hm1 hm2)

/-- Unit-normalized `L²(S²)` matrix-element selection rule
`⟨Y_ℓ^m, L_z Y_ℓ^{m'}⟩_{S²} = m δ_{m,m'}` (`main.tex:202-203`). -/
theorem integral_unitSphere3D_angMomZPoly_solidHarmonicY {ℓ : ℕ} {m m' : ℤ}
    (hm1 : -(ℓ : ℤ) ≤ m) (hm2 : m ≤ (ℓ : ℤ))
    (hm1' : -(ℓ : ℤ) ≤ m') (hm2' : m' ≤ (ℓ : ℤ)) :
    ∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        star (SphericalHarmonic.sphereEval3DC (solidHarmonicY ℓ m) ω) *
          SphericalHarmonic.sphereEval3DC (angMomZPoly (solidHarmonicY ℓ m')) ω
        ∂(MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      if m = m' then (m : ℂ) else 0 := by
  have habs : |m| ≤ (ℓ : ℤ) := abs_le.mpr ⟨hm1, hm2⟩
  have habs' : |m'| ≤ (ℓ : ℤ) := abs_le.mpr ⟨hm1', hm2'⟩
  have hcont : Continuous fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      star (SphericalHarmonic.sphereHarmonic3D ℓ m ω) *
        SphericalHarmonic.sphereHarmonic3D ℓ m' ω :=
    ((SphericalHarmonic.sphereHarmonic3D ℓ m).continuous.star).mul
      (SphericalHarmonic.sphereHarmonic3D ℓ m').continuous
  have hmul :
      ∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          star (SphericalHarmonic.sphereEval3DC (solidHarmonicY ℓ m) ω) *
            SphericalHarmonic.sphereEval3DC (angMomZPoly (solidHarmonicY ℓ m')) ω
          ∂(MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
        (m' : ℂ) *
          ∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            star (SphericalHarmonic.sphereHarmonic3D ℓ m ω) *
              SphericalHarmonic.sphereHarmonic3D ℓ m' ω
            ∂(MeasureTheory.volume :
              MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
    rw [angMomZPoly_solidHarmonicY hm1' hm2', map_smul, ← MeasureTheory.integral_const_mul]
    congr 1 with ω
    simp only [ContinuousMap.smul_apply, smul_eq_mul, solidHarmonicY_apply,
      SphericalHarmonic.sphereHarmonic3D_def]
    ring
  rw [hmul, SphericalHarmonic.integral_unitSphere3D
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have hint_eq :
      ∫ θ in (0 : ℝ)..Real.pi,
          (∫ φ in (0 : ℝ)..(2 * Real.pi),
            star (SphericalHarmonic.sphereHarmonic3D ℓ m (SphericalHarmonic.colatSpherePoint θ φ)) *
              SphericalHarmonic.sphereHarmonic3D ℓ m' (SphericalHarmonic.colatSpherePoint θ φ)) *
            (Real.sin θ : ℂ) =
        SphericalHarmonic.sphericalInner (SphericalHarmonic.sphericalHarmonic ℓ m')
          (SphericalHarmonic.sphericalHarmonic ℓ m) := by
    rw [SphericalHarmonic.sphericalInner_def]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    congr 1
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    rw [SphericalHarmonic.sphereHarmonic3D_colatSpherePoint ℓ m hθ φ,
      SphericalHarmonic.sphereHarmonic3D_colatSpherePoint ℓ m' hθ φ, mul_comm]
  rw [hint_eq, SphericalHarmonic.sphericalInner_sphericalHarmonic habs' habs]
  by_cases h : m = m'
  · subst h; simp
  · simp [h, Ne.symm h]

/-! ### `2 * ℓ + 1` Degeneracy Dimension -/

/-- Exact `(2 * ℓ + 1)`-dimensional degeneracy of degree-`ℓ` 3D harmonic polynomials over any
field of characteristic zero (`main.tex:221-225`). -/
theorem finrank_harmonicSubmodule_three (K : Type*) [Field K] [CharZero K] (ℓ : ℕ) :
    Module.finrank K (MvPolynomial.harmonicSubmodule (Fin 3) K ℓ) = 2 * ℓ + 1 := by
  rcases ℓ with _ | _ | e
  · rw [MvPolynomial.finrank_harmonicSubmodule_of_le_one (by decide)]
    simp [Nat.multichoose_eq]
  · rw [MvPolynomial.finrank_harmonicSubmodule_of_le_one (by decide)]
    simp [Nat.multichoose_eq]
  · rw [MvPolynomial.finrank_harmonicSubmodule_add_two]
    simp only [Fintype.card_fin, Nat.multichoose_eq]
    have hc1 : (3 + (e + 2) - 1).choose (e + 2) = (e + 4).choose 2 := by
      rw [show 3 + (e + 2) - 1 = e + 4 by omega, ← Nat.choose_symm (by omega : e + 2 ≤ e + 4)]
      congr 1; omega
    have hc2 : (3 + e - 1).choose e = (e + 2).choose 2 := by
      rw [show 3 + e - 1 = e + 2 by omega, ← Nat.choose_symm (by omega : e ≤ e + 2)]
      congr 1; omega
    rw [hc1, hc2, Nat.choose_two_right, Nat.choose_two_right,
      show e + 4 - 1 = e + 3 by omega, show e + 2 - 1 = e + 1 by omega]
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    have hd1 : 2 ∣ (e + 4) * (e + 3) := by
      rcases Nat.even_or_odd e with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact dvd_mul_of_dvd_left ⟨k + 2, by ring⟩ _
      · exact dvd_mul_of_dvd_right ⟨k + 2, by ring⟩ _
    have hd2 : 2 ∣ (e + 2) * (e + 1) := by
      rcases Nat.even_or_odd e with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact dvd_mul_of_dvd_left ⟨k + 1, by ring⟩ _
      · exact dvd_mul_of_dvd_right ⟨k + 1, by ring⟩ _
    rw [Nat.mul_sub_left_distrib, Nat.mul_div_cancel' hd1, Nat.mul_div_cancel' hd2]
    ring_nf
    generalize e ^ 2 = e2
    omega

end Papers.arxiv_0911_4929
