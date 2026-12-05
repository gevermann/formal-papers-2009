module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fucai Li, "Quasineutral limit of the electro-diffusion model arising in Electrohydrodynamics",
arXiv:0905.2893 (v1), https://arxiv.org/abs/0905.2893v1 (J. Differential Equations 246 (2009),
3620-3641). Original paper copyright (c) 2009 Fucai Li, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Analysis.Sobolev.TorusChannel

import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Spatial Vector Calculus, Sobolev Norms, and Elliptic Regularity on the 3D Unit Torus

This module builds smooth spatial vector calculus, classical `L²`, `H¹`, and `H²` Sobolev norms,
integration-by-parts identities, and elliptic regularity estimates on the flat 3-dimensional unit
torus `UnitAddTorus (Fin 3) = (ℝ / ℤ)³`, atop `PaperLib.Analysis.Sobolev.TorusChannel`.

## Main declarations

* **Smoothness and vector calculus**: `Papers.arxiv_0905_2893.IsSmoothTorus`,
  `Papers.arxiv_0905_2893.IsSmoothTorusVec`, `Papers.arxiv_0905_2893.vecDot`,
  `Papers.arxiv_0905_2893.vecSq`, `Papers.arxiv_0905_2893.torusGrad`,
  `Papers.arxiv_0905_2893.torusDiv`, `Papers.arxiv_0905_2893.torusLaplacian`,
  `Papers.arxiv_0905_2893.torusVecLaplacian`, `Papers.arxiv_0905_2893.torusAdvect`,
  `Papers.arxiv_0905_2893.torusPartDeriv_finsetSum`,
  `Papers.arxiv_0905_2893.torusPartDeriv_comm`.
* **Sobolev norms (`L²`, `H¹`, `H²`)**: `Papers.arxiv_0905_2893.torusL2Sq`,
  `Papers.arxiv_0905_2893.torusL2Norm`, `Papers.arxiv_0905_2893.torusVecL2Sq`,
  `Papers.arxiv_0905_2893.torusVecL2Norm`, `Papers.arxiv_0905_2893.torusH1Sq`,
  `Papers.arxiv_0905_2893.torusH1Norm`, `Papers.arxiv_0905_2893.torusH2Sq`,
  `Papers.arxiv_0905_2893.torusH2Norm`, `Papers.arxiv_0905_2893.torusVecH1Sq`,
  `Papers.arxiv_0905_2893.torusVecH1Norm`, `Papers.arxiv_0905_2893.torusVecH2Sq`,
  `Papers.arxiv_0905_2893.torusVecH2Norm`,
  `Papers.arxiv_0905_2893.torusVecL2Sq_le_torusVecH1Sq`,
  `Papers.arxiv_0905_2893.torusVecH1Sq_le_torusVecH2Sq`,
  `Papers.arxiv_0905_2893.torusL2Sq_laplacian_le_three_mul_torusH2Sq`,
  `Papers.arxiv_0905_2893.torusVecL2Sq_add_le`, `Papers.arxiv_0905_2893.torusVecL2Sq_sub_le`,
  `Papers.arxiv_0905_2893.torusVecL2Sq_const_mul`, `Papers.arxiv_0905_2893.torusVecL2Sq_neg`,
  `Papers.arxiv_0905_2893.torusVecH1Sq_add_le`, `Papers.arxiv_0905_2893.torusVecH1Sq_const_mul`,
  `Papers.arxiv_0905_2893.integral_mul_le_eps_add`,
  `Papers.arxiv_0905_2893.integral_vecDot_le_eps_add`.
* **Integration by parts and elliptic regularity**:
  `Papers.arxiv_0905_2893.integral_torusDiv_eq_zero`,
  `Papers.arxiv_0905_2893.integral_mul_torusDiv`,
  `Papers.arxiv_0905_2893.integral_mul_torusLaplacian`,
  `Papers.arxiv_0905_2893.integral_vecDot_torusAdvect_self_eq_zero`,
  `Papers.arxiv_0905_2893.torusHessSq_eq_laplacian_sq`,
  `Papers.arxiv_0905_2893.torusH2Sq_le_two_mul_l2_add_laplacian`,
  `Papers.arxiv_0905_2893.torusVecH2Sq_le_two_mul_l2_add_laplacian`,
  `Papers.arxiv_0905_2893.torusVecH1Sq_neg_grad_eq`,
  `Papers.arxiv_0905_2893.torusVecH2Sq_neg_grad_eq`,
  `Papers.arxiv_0905_2893.torusVecL2Sq_neg_grad_le_div_sq`,
  `Papers.arxiv_0905_2893.neg_grad_eq_zero_of_div_eq_zero`.

## Source correspondence

* `main.tex` (`arXiv:0905.2893v1`, eqs. (3.1)–(3.6)):
  `Papers.arxiv_0905_2893.torusH2Sq_le_two_mul_l2_add_laplacian`,
  `Papers.arxiv_0905_2893.torusVecH2Sq_le_two_mul_l2_add_laplacian`,
  `Papers.arxiv_0905_2893.torusVecH1Sq_neg_grad_eq`,
  `Papers.arxiv_0905_2893.torusVecH2Sq_neg_grad_eq`.

-/

public section

noncomputable section

open Filter MeasureTheory Set Topology TauCeti.UnitAddTorus
open scoped ContDiff Real

namespace Papers.arxiv_0905_2893

/-! ### Smoothness and Vector Calculus on `UnitAddTorus (Fin 3)` -/

section SmoothnessAndVecCalc

/-- A scalar function on the 3D unit torus is smooth if its `ℤ³`-periodic lift to `Fin 3 → ℝ` is
`C^∞`. -/
def IsSmoothTorus (f : UnitAddTorus (Fin 3) → ℝ) : Prop :=
  ContDiff ℝ ∞ (torusLift f)
theorem IsSmoothTorus_def (f : UnitAddTorus (Fin 3) → ℝ) :
    IsSmoothTorus f = ContDiff ℝ ∞ (torusLift f) := by rfl
@[simp, grind =]
theorem isSmoothTorus_iff (f : UnitAddTorus (Fin 3) → ℝ) :
    IsSmoothTorus f ↔ ContDiff ℝ ∞ (torusLift f) := by rfl

/-- A 3D vector field on the 3D unit torus is smooth if each coordinate component is smooth. -/
def IsSmoothTorusVec (F : UnitAddTorus (Fin 3) → Fin 3 → ℝ) : Prop :=
  ∀ j : Fin 3, IsSmoothTorus (fun x ↦ F x j)
theorem IsSmoothTorusVec_def (F : UnitAddTorus (Fin 3) → Fin 3 → ℝ) :
    IsSmoothTorusVec F = ∀ j : Fin 3, IsSmoothTorus (fun x ↦ F x j) := by rfl
@[simp, grind =]
theorem isSmoothTorusVec_iff (F : UnitAddTorus (Fin 3) → Fin 3 → ℝ) :
    IsSmoothTorusVec F ↔ ∀ j : Fin 3, IsSmoothTorus (fun x ↦ F x j) := by rfl

/-- Every smooth scalar function on the torus has a `C¹` lift. -/
theorem IsSmoothTorus.contDiff_one {f : UnitAddTorus (Fin 3) → ℝ} (hf : IsSmoothTorus f) :
    ContDiff ℝ 1 (torusLift f) :=
  hf.of_le (by simp)

/-- Constant functions on the 3D unit torus are smooth. -/
theorem isSmoothTorus_const (c : ℝ) : IsSmoothTorus (fun _ ↦ c) := by
  rw [isSmoothTorus_iff]
  have h : torusLift (fun _ : UnitAddTorus (Fin 3) ↦ c) = fun _ ↦ c :=
    funext fun y ↦ torusLift_apply _ y
  rw [h]
  exact contDiff_const

/-- The sum of two smooth torus functions is smooth. -/
theorem IsSmoothTorus.add {f g : UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothTorus f) (hg : IsSmoothTorus g) :
    IsSmoothTorus (fun x ↦ f x + g x) := by
  rw [isSmoothTorus_iff] at hf hg ⊢
  have h : torusLift (fun x ↦ f x + g x) = fun y ↦ torusLift f y + torusLift g y :=
    funext fun y ↦ by simp only [torusLift_apply]
  rw [h]; exact hf.add hg

/-- The difference of two smooth torus functions is smooth. -/
theorem IsSmoothTorus.sub {f g : UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothTorus f) (hg : IsSmoothTorus g) :
    IsSmoothTorus (fun x ↦ f x - g x) := by
  rw [isSmoothTorus_iff] at hf hg ⊢
  have h : torusLift (fun x ↦ f x - g x) = fun y ↦ torusLift f y - torusLift g y :=
    funext fun y ↦ by simp only [torusLift_apply]
  rw [h]; exact hf.sub hg

/-- The negation of a smooth torus function is smooth. -/
theorem IsSmoothTorus.neg {f : UnitAddTorus (Fin 3) → ℝ} (hf : IsSmoothTorus f) :
    IsSmoothTorus (fun x ↦ -f x) := by
  rw [isSmoothTorus_iff] at hf ⊢
  have h : torusLift (fun x ↦ -f x) = fun y ↦ -torusLift f y :=
    funext fun y ↦ by simp only [torusLift_apply]
  rw [h]; exact hf.neg

/-- The pointwise product of two smooth torus functions is smooth. -/
theorem IsSmoothTorus.mul {f g : UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothTorus f) (hg : IsSmoothTorus g) :
    IsSmoothTorus (fun x ↦ f x * g x) := by
  rw [isSmoothTorus_iff] at hf hg ⊢
  have h : torusLift (fun x ↦ f x * g x) = fun y ↦ torusLift f y * torusLift g y :=
    funext fun y ↦ by simp only [torusLift_apply]
  rw [h]; exact hf.mul hg

/-- Scalar multiplication preserves smoothness on the 3D unit torus. -/
theorem IsSmoothTorus.smul {f : UnitAddTorus (Fin 3) → ℝ} (c : ℝ) (hf : IsSmoothTorus f) :
    IsSmoothTorus (fun x ↦ c * f x) :=
  (isSmoothTorus_const c).mul hf

/-- Finite sums of smooth torus functions are smooth. -/
theorem isSmoothTorus_finsetSum {ι : Type*} (s : Finset ι)
    {f : ι → UnitAddTorus (Fin 3) → ℝ} (hf : ∀ i ∈ s, IsSmoothTorus (f i)) :
    IsSmoothTorus (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isSmoothTorus_const 0
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := funext fun x ↦ Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Coordinate partial derivatives preserve smoothness on the 3D unit torus. -/
theorem IsSmoothTorus.torusPartDeriv {f : UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothTorus f) (i : Fin 3) :
    IsSmoothTorus (TauCeti.UnitAddTorus.torusPartDeriv f i) := by
  rw [isSmoothTorus_iff]
  have heq : torusLift (TauCeti.UnitAddTorus.torusPartDeriv f i) =
      fun y ↦ fderiv ℝ (torusLift f) y (Pi.single i (1 : ℝ)) :=
    funext fun y ↦ by
      rw [torusLift_apply]
      exact torusPartDeriv_coe_eq_fderiv (hf.contDiff_one.differentiable one_ne_zero y)
  rw [heq]
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

/-- Smooth scalar functions on the 3D unit torus are continuous. -/
theorem continuous_of_isSmoothTorus {f : UnitAddTorus (Fin 3) → ℝ} (hf : IsSmoothTorus f) :
    Continuous f :=
  continuous_of_continuous_torusLift hf.continuous

/-- Smooth scalar functions on the 3D unit torus are integrable with respect to volume. -/
theorem integrable_of_isSmoothTorus {f : UnitAddTorus (Fin 3) → ℝ} (hf : IsSmoothTorus f) :
    Integrable f :=
  (continuous_of_isSmoothTorus hf).integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Smoothness closure for constant vector fields on the 3D unit torus. -/
theorem isSmoothTorusVec_const (c : Fin 3 → ℝ) : IsSmoothTorusVec (fun _ ↦ c) :=
  fun j ↦ isSmoothTorus_const (c j)

/-- Sum of smooth vector fields on the 3D unit torus is smooth. -/
theorem IsSmoothTorusVec.add {F G : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hF : IsSmoothTorusVec F) (hG : IsSmoothTorusVec G) :
    IsSmoothTorusVec (fun x j ↦ F x j + G x j) :=
  fun j ↦ (hF j).add (hG j)

/-- Difference of smooth vector fields on the 3D unit torus is smooth. -/
theorem IsSmoothTorusVec.sub {F G : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hF : IsSmoothTorusVec F) (hG : IsSmoothTorusVec G) :
    IsSmoothTorusVec (fun x j ↦ F x j - G x j) :=
  fun j ↦ (hF j).sub (hG j)

/-- Negation of a smooth vector field on the 3D unit torus is smooth. -/
theorem IsSmoothTorusVec.neg {F : UnitAddTorus (Fin 3) → Fin 3 → ℝ} (hF : IsSmoothTorusVec F) :
    IsSmoothTorusVec (fun x j ↦ -F x j) :=
  fun j ↦ (hF j).neg

/-- Scaling a smooth vector field by a smooth scalar preserves smoothness. -/
theorem IsSmoothTorusVec.scalar_mul {f : UnitAddTorus (Fin 3) → ℝ}
    {F : UnitAddTorus (Fin 3) → Fin 3 → ℝ} (hf : IsSmoothTorus f) (hF : IsSmoothTorusVec F) :
    IsSmoothTorusVec (fun x j ↦ f x * F x j) :=
  fun j ↦ hf.mul (hF j)

/-- Coordinate partial derivatives of a smooth vector field are smooth. -/
theorem IsSmoothTorusVec.torusPartDeriv {F : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hF : IsSmoothTorusVec F) (i : Fin 3) :
    IsSmoothTorusVec (fun x j ↦ TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ F y j) i x) :=
  fun j ↦ (hF j).torusPartDeriv i

/-- Euclidean dot product on `Fin 3 → ℝ`. -/
def vecDot (a b : Fin 3 → ℝ) : ℝ :=
  ∑ j : Fin 3, a j * b j
theorem vecDot_def (a b : Fin 3 → ℝ) :
    vecDot a b = ∑ j : Fin 3, a j * b j := by rfl
@[simp, grind =]
theorem vecDot_apply (a b : Fin 3 → ℝ) :
    vecDot a b = ∑ j : Fin 3, a j * b j := by rfl

/-- Squared Euclidean norm on `Fin 3 → ℝ`. -/
def vecSq (a : Fin 3 → ℝ) : ℝ :=
  ∑ j : Fin 3, (a j) ^ 2
theorem vecSq_def (a : Fin 3 → ℝ) :
    vecSq a = ∑ j : Fin 3, (a j) ^ 2 := by rfl
@[simp, grind =]
theorem vecSq_apply (a : Fin 3 → ℝ) :
    vecSq a = ∑ j : Fin 3, (a j) ^ 2 := by rfl

/-- Symmetry of the Euclidean dot product on `Fin 3 → ℝ`. -/
theorem vecDot_comm (a b : Fin 3 → ℝ) : vecDot a b = vecDot b a := by
  simp only [vecDot_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- The dot product of a vector with itself equals its squared Euclidean norm. -/
@[grind =]
theorem vecDot_self (a : Fin 3 → ℝ) : vecDot a a = vecSq a := by
  simp only [vecDot_apply, vecSq_apply, sq]

/-- The squared Euclidean norm of any vector in `Fin 3 → ℝ` is nonnegative. -/
theorem vecSq_nonneg (a : Fin 3 → ℝ) : 0 ≤ vecSq a :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Pointwise dot product of two smooth vector fields is smooth. -/
theorem IsSmoothTorusVec.vecDot {F G : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hF : IsSmoothTorusVec F) (hG : IsSmoothTorusVec G) :
    IsSmoothTorus (fun x ↦ vecDot (F x) (G x)) := by
  simp only [vecDot_apply]
  exact isSmoothTorus_finsetSum Finset.univ fun j _ ↦ (hF j).mul (hG j)

/-- Pointwise squared norm of a smooth vector field is smooth. -/
theorem IsSmoothTorusVec.vecSq {F : UnitAddTorus (Fin 3) → Fin 3 → ℝ} (hF : IsSmoothTorusVec F) :
    IsSmoothTorus (fun x ↦ vecSq (F x)) := by
  simpa only [← vecDot_self] using hF.vecDot hF

/-- Gradient of a scalar function on `UnitAddTorus (Fin 3)`. -/
def torusGrad (f : UnitAddTorus (Fin 3) → ℝ) (x : UnitAddTorus (Fin 3)) (j : Fin 3) : ℝ :=
  TauCeti.UnitAddTorus.torusPartDeriv f j x
theorem torusGrad_def (f : UnitAddTorus (Fin 3) → ℝ) :
    torusGrad f = fun x j ↦ TauCeti.UnitAddTorus.torusPartDeriv f j x := by rfl
@[simp, grind =]
theorem torusGrad_apply (f : UnitAddTorus (Fin 3) → ℝ) (x : UnitAddTorus (Fin 3)) (j : Fin 3) :
    torusGrad f x j = TauCeti.UnitAddTorus.torusPartDeriv f j x := by rfl

/-- Divergence of a 3D vector field on `UnitAddTorus (Fin 3)`. -/
def torusDiv (F : UnitAddTorus (Fin 3) → Fin 3 → ℝ) (x : UnitAddTorus (Fin 3)) : ℝ :=
  ∑ j : Fin 3, TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ F y j) j x
theorem torusDiv_def (F : UnitAddTorus (Fin 3) → Fin 3 → ℝ) :
    torusDiv F = fun x ↦ ∑ j : Fin 3, TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ F y j) j x := by
  rfl
@[simp, grind =]
theorem torusDiv_apply (F : UnitAddTorus (Fin 3) → Fin 3 → ℝ) (x : UnitAddTorus (Fin 3)) :
    torusDiv F x = ∑ j : Fin 3, TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ F y j) j x := by rfl

/-- Scalar Laplacian of a function on `UnitAddTorus (Fin 3)`. -/
def torusLaplacian (f : UnitAddTorus (Fin 3) → ℝ) (x : UnitAddTorus (Fin 3)) : ℝ :=
  ∑ j : Fin 3, TauCeti.UnitAddTorus.torusPartDeriv (TauCeti.UnitAddTorus.torusPartDeriv f j) j x
theorem torusLaplacian_def (f : UnitAddTorus (Fin 3) → ℝ) :
    torusLaplacian f = fun x ↦
      ∑ j : Fin 3, TauCeti.UnitAddTorus.torusPartDeriv
        (TauCeti.UnitAddTorus.torusPartDeriv f j) j x := by rfl
@[simp, grind =]
theorem torusLaplacian_apply (f : UnitAddTorus (Fin 3) → ℝ) (x : UnitAddTorus (Fin 3)) :
    torusLaplacian f x =
      ∑ j : Fin 3, TauCeti.UnitAddTorus.torusPartDeriv
        (TauCeti.UnitAddTorus.torusPartDeriv f j) j x := by rfl

/-- Componentwise Laplacian of a 3D vector field on `UnitAddTorus (Fin 3)`. -/
def torusVecLaplacian (F : UnitAddTorus (Fin 3) → Fin 3 → ℝ)
    (x : UnitAddTorus (Fin 3)) (k : Fin 3) : ℝ :=
  torusLaplacian (fun y ↦ F y k) x
theorem torusVecLaplacian_def (F : UnitAddTorus (Fin 3) → Fin 3 → ℝ) :
    torusVecLaplacian F = fun x k ↦ torusLaplacian (fun y ↦ F y k) x := by rfl
@[simp, grind =]
theorem torusVecLaplacian_apply (F : UnitAddTorus (Fin 3) → Fin 3 → ℝ)
    (x : UnitAddTorus (Fin 3)) (k : Fin 3) :
    torusVecLaplacian F x k = torusLaplacian (fun y ↦ F y k) x := by rfl

/-- Advection operator `(u · ∇) v` for 3D vector fields on `UnitAddTorus (Fin 3)`. -/
def torusAdvect (u v : UnitAddTorus (Fin 3) → Fin 3 → ℝ)
    (x : UnitAddTorus (Fin 3)) (k : Fin 3) : ℝ :=
  ∑ j : Fin 3, u x j * TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ v y k) j x
theorem torusAdvect_def (u v : UnitAddTorus (Fin 3) → Fin 3 → ℝ) :
    torusAdvect u v = fun x k ↦
      ∑ j : Fin 3, u x j * TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ v y k) j x := by rfl
@[simp, grind =]
theorem torusAdvect_apply (u v : UnitAddTorus (Fin 3) → Fin 3 → ℝ)
    (x : UnitAddTorus (Fin 3)) (k : Fin 3) :
    torusAdvect u v x k =
      ∑ j : Fin 3, u x j * TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ v y k) j x := by rfl

private lemma hasDerivAt_torus_single_of_smooth {f : UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothTorus f) (i : Fin 3) (x : UnitAddTorus (Fin 3)) :
    HasDerivAt (fun s : ℝ ↦ f (x + Pi.single i (s : UnitAddCircle)))
      (TauCeti.UnitAddTorus.torusPartDeriv f i x) 0 := by
  simpa only [QuotientAddGroup.mk_zero, Pi.single_zero, add_zero] using
    hasDerivAt_torus_single hf.contDiff_one i x 0

private lemma torusPartDeriv_const (c : ℝ) (i : Fin 3) (x : UnitAddTorus (Fin 3)) :
    TauCeti.UnitAddTorus.torusPartDeriv (fun _ ↦ c) i x = 0 := by
  rw [torusPartDeriv_apply]
  exact deriv_const 0 c

/-- Partial derivatives are additive on smooth torus functions. -/
theorem torusPartDeriv_add {f g : UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothTorus f) (hg : IsSmoothTorus g) (i : Fin 3) (x : UnitAddTorus (Fin 3)) :
    TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ f y + g y) i x =
      TauCeti.UnitAddTorus.torusPartDeriv f i x + TauCeti.UnitAddTorus.torusPartDeriv g i x := by
  rw [torusPartDeriv_apply]
  exact ((hasDerivAt_torus_single_of_smooth hf i x).add
    (hasDerivAt_torus_single_of_smooth hg i x)).deriv

/-- Partial derivatives preserve differences of smooth torus functions. -/
theorem torusPartDeriv_sub {f g : UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothTorus f) (hg : IsSmoothTorus g) (i : Fin 3) (x : UnitAddTorus (Fin 3)) :
    TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ f y - g y) i x =
      TauCeti.UnitAddTorus.torusPartDeriv f i x - TauCeti.UnitAddTorus.torusPartDeriv g i x := by
  rw [torusPartDeriv_apply]
  exact ((hasDerivAt_torus_single_of_smooth hf i x).sub
    (hasDerivAt_torus_single_of_smooth hg i x)).deriv

/-- Partial derivatives commute with negation on smooth torus functions. -/
theorem torusPartDeriv_neg {f : UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothTorus f) (i : Fin 3) (x : UnitAddTorus (Fin 3)) :
    TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ -f y) i x =
      -TauCeti.UnitAddTorus.torusPartDeriv f i x := by
  rw [torusPartDeriv_apply]
  exact (hasDerivAt_torus_single_of_smooth hf i x).neg.deriv

/-- Partial derivatives commute with constant scalar multiplication. -/
theorem torusPartDeriv_const_mul {f : UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothTorus f) (c : ℝ) (i : Fin 3) (x : UnitAddTorus (Fin 3)) :
    TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ c * f y) i x =
      c * TauCeti.UnitAddTorus.torusPartDeriv f i x := by
  rw [torusPartDeriv_apply]
  exact ((hasDerivAt_torus_single_of_smooth hf i x).const_mul c).deriv

/-- Gradient linearity under addition. -/
theorem torusGrad_add {f g : UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothTorus f) (hg : IsSmoothTorus g) (x : UnitAddTorus (Fin 3)) (j : Fin 3) :
    torusGrad (fun y ↦ f y + g y) x j = torusGrad f x j + torusGrad g x j :=
  torusPartDeriv_add hf hg j x

/-- Gradient linearity under subtraction. -/
theorem torusGrad_sub {f g : UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothTorus f) (hg : IsSmoothTorus g) (x : UnitAddTorus (Fin 3)) (j : Fin 3) :
    torusGrad (fun y ↦ f y - g y) x j = torusGrad f x j - torusGrad g x j :=
  torusPartDeriv_sub hf hg j x

/-- Gradient commutes with negation. -/
theorem torusGrad_neg {f : UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothTorus f) (x : UnitAddTorus (Fin 3)) (j : Fin 3) :
    torusGrad (fun y ↦ -f y) x j = -torusGrad f x j :=
  torusPartDeriv_neg hf j x

/-- Gradient commutes with constant scalar multiplication. -/
theorem torusGrad_const_mul {f : UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothTorus f) (c : ℝ) (x : UnitAddTorus (Fin 3)) (j : Fin 3) :
    torusGrad (fun y ↦ c * f y) x j = c * torusGrad f x j :=
  torusPartDeriv_const_mul hf c j x

/-- Divergence linearity under addition. -/
theorem torusDiv_add {F G : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hF : IsSmoothTorusVec F) (hG : IsSmoothTorusVec G) (x : UnitAddTorus (Fin 3)) :
    torusDiv (fun y j ↦ F y j + G y j) x = torusDiv F x + torusDiv G x := by
  simp only [torusDiv_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ torusPartDeriv_add (hF j) (hG j) j x

/-- Divergence linearity under subtraction. -/
theorem torusDiv_sub {F G : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hF : IsSmoothTorusVec F) (hG : IsSmoothTorusVec G) (x : UnitAddTorus (Fin 3)) :
    torusDiv (fun y j ↦ F y j - G y j) x = torusDiv F x - torusDiv G x := by
  simp only [torusDiv_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ torusPartDeriv_sub (hF j) (hG j) j x

/-- Divergence commutes with negation. -/
theorem torusDiv_neg {F : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hF : IsSmoothTorusVec F) (x : UnitAddTorus (Fin 3)) :
    torusDiv (fun y j ↦ -F y j) x = -torusDiv F x := by
  simp only [torusDiv_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ torusPartDeriv_neg (hF j) j x

/-- Divergence commutes with constant scalar multiplication. -/
theorem torusDiv_const_mul {F : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hF : IsSmoothTorusVec F) (c : ℝ) (x : UnitAddTorus (Fin 3)) :
    torusDiv (fun y j ↦ c * F y j) x = c * torusDiv F x := by
  simp only [torusDiv_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ torusPartDeriv_const_mul (hF j) c j x

/-- Product rule for the divergence of a scalar multiple of a vector field:
`div(f F) = f div(F) + ∇f · F`. -/
theorem torusDiv_scalar_mul {f : UnitAddTorus (Fin 3) → ℝ}
    {F : UnitAddTorus (Fin 3) → Fin 3 → ℝ} (hf : IsSmoothTorus f) (hF : IsSmoothTorusVec F)
    (x : UnitAddTorus (Fin 3)) :
    torusDiv (fun y j ↦ f y * F y j) x =
      f x * torusDiv F x + vecDot (torusGrad f x) (F x) := by
  simp only [torusDiv_apply, vecDot_apply, torusGrad_apply, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [torusPartDeriv_mul hf.contDiff_one (hF j).contDiff_one j x]
  ring

/-- The divergence of the gradient equals the Laplacian. -/
theorem torusDiv_torusGrad (f : UnitAddTorus (Fin 3) → ℝ) (x : UnitAddTorus (Fin 3)) :
    torusDiv (torusGrad f) x = torusLaplacian f x := by rfl

/-- Partial derivatives commute with finite sums of smooth torus functions. -/
theorem torusPartDeriv_finsetSum {ι : Type*} (s : Finset ι)
    {f : ι → UnitAddTorus (Fin 3) → ℝ} (hf : ∀ a ∈ s, IsSmoothTorus (f a))
    (i : Fin 3) (x : UnitAddTorus (Fin 3)) :
    TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ ∑ a ∈ s, f a y) i x =
      ∑ a ∈ s, TauCeti.UnitAddTorus.torusPartDeriv (f a) i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun y ↦ ∑ b ∈ insert a s, f b y) =
        fun y ↦ f a y + ∑ b ∈ s, f b y := funext fun y ↦ Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha,
      torusPartDeriv_add (hf a (Finset.mem_insert_self a s))
        (isSmoothTorus_finsetSum s fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)) i x,
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

/-- Laplacian linearity under addition. -/
theorem torusLaplacian_add {f g : UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothTorus f) (hg : IsSmoothTorus g) (x : UnitAddTorus (Fin 3)) :
    torusLaplacian (fun y ↦ f y + g y) x = torusLaplacian f x + torusLaplacian g x := by
  simp only [torusLaplacian_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ f y + g y) j =
      fun y ↦ TauCeti.UnitAddTorus.torusPartDeriv f j y +
        TauCeti.UnitAddTorus.torusPartDeriv g j y from
    funext fun y ↦ torusPartDeriv_add hf hg j y]
  exact torusPartDeriv_add (hf.torusPartDeriv j) (hg.torusPartDeriv j) j x

/-- Laplacian linearity under subtraction. -/
theorem torusLaplacian_sub {f g : UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothTorus f) (hg : IsSmoothTorus g) (x : UnitAddTorus (Fin 3)) :
    torusLaplacian (fun y ↦ f y - g y) x = torusLaplacian f x - torusLaplacian g x := by
  simp only [torusLaplacian_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ f y - g y) j =
      fun y ↦ TauCeti.UnitAddTorus.torusPartDeriv f j y -
        TauCeti.UnitAddTorus.torusPartDeriv g j y from
    funext fun y ↦ torusPartDeriv_sub hf hg j y]
  exact torusPartDeriv_sub (hf.torusPartDeriv j) (hg.torusPartDeriv j) j x

/-- Laplacian commutes with negation. -/
theorem torusLaplacian_neg {f : UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothTorus f) (x : UnitAddTorus (Fin 3)) :
    torusLaplacian (fun y ↦ -f y) x = -torusLaplacian f x := by
  simp only [torusLaplacian_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ -f y) j =
      fun y ↦ -TauCeti.UnitAddTorus.torusPartDeriv f j y from
    funext fun y ↦ torusPartDeriv_neg hf j y]
  exact torusPartDeriv_neg (hf.torusPartDeriv j) j x

/-- Laplacian commutes with constant scalar multiplication. -/
theorem torusLaplacian_const_mul {f : UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothTorus f) (c : ℝ) (x : UnitAddTorus (Fin 3)) :
    torusLaplacian (fun y ↦ c * f y) x = c * torusLaplacian f x := by
  simp only [torusLaplacian_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ c * f y) j =
      fun y ↦ c * TauCeti.UnitAddTorus.torusPartDeriv f j y from
    funext fun y ↦ torusPartDeriv_const_mul hf c j y]
  exact torusPartDeriv_const_mul (hf.torusPartDeriv j) c j x

/-- Smoothness preservation for the gradient. -/
theorem IsSmoothTorus.torusGrad {f : UnitAddTorus (Fin 3) → ℝ} (hf : IsSmoothTorus f) :
    IsSmoothTorusVec (torusGrad f) :=
  fun j ↦ hf.torusPartDeriv j

/-- Smoothness preservation for the scalar Laplacian. -/
theorem IsSmoothTorus.torusLaplacian {f : UnitAddTorus (Fin 3) → ℝ} (hf : IsSmoothTorus f) :
    IsSmoothTorus (torusLaplacian f) := by
  simp only [torusLaplacian_def]
  exact isSmoothTorus_finsetSum Finset.univ fun j _ ↦ (hf.torusPartDeriv j).torusPartDeriv j

/-- Smoothness preservation for the divergence. -/
theorem IsSmoothTorusVec.torusDiv {F : UnitAddTorus (Fin 3) → Fin 3 → ℝ} (hF : IsSmoothTorusVec F) :
    IsSmoothTorus (torusDiv F) := by
  simp only [torusDiv_def]
  exact isSmoothTorus_finsetSum Finset.univ fun j _ ↦ (hF j).torusPartDeriv j

/-- Smoothness preservation for the vector Laplacian. -/
theorem IsSmoothTorusVec.torusVecLaplacian {F : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hF : IsSmoothTorusVec F) :
    IsSmoothTorusVec (torusVecLaplacian F) :=
  fun k ↦ (hF k).torusLaplacian

/-- Smoothness preservation for the advection operator `(u · ∇) v`. -/
theorem IsSmoothTorusVec.torusAdvect {u v : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hu : IsSmoothTorusVec u) (hv : IsSmoothTorusVec v) :
    IsSmoothTorusVec (torusAdvect u v) :=
  fun k ↦ isSmoothTorus_finsetSum Finset.univ fun j _ ↦ (hu j).mul ((hv k).torusPartDeriv j)

/-- Schwarz symmetry of mixed second partial derivatives for smooth functions on
`UnitAddTorus (Fin 3)`. -/
theorem torusPartDeriv_comm {f : UnitAddTorus (Fin 3) → ℝ} (hf : IsSmoothTorus f)
    (i j : Fin 3) (x : UnitAddTorus (Fin 3)) :
    TauCeti.UnitAddTorus.torusPartDeriv (TauCeti.UnitAddTorus.torusPartDeriv f i) j x =
      TauCeti.UnitAddTorus.torusPartDeriv (TauCeti.UnitAddTorus.torusPartDeriv f j) i x := by
  obtain ⟨y, rfl⟩ := surjective_coe x
  have h1 : ∀ k : Fin 3, torusLift (TauCeti.UnitAddTorus.torusPartDeriv f k) =
      fun z ↦ fderiv ℝ (torusLift f) z (Pi.single k (1 : ℝ)) := fun k ↦
    funext fun z ↦ by
      rw [torusLift_apply]
      exact torusPartDeriv_coe_eq_fderiv (hf.contDiff_one.differentiable one_ne_zero z)
  have h2 : ∀ a b : Fin 3,
      TauCeti.UnitAddTorus.torusPartDeriv (TauCeti.UnitAddTorus.torusPartDeriv f a) b
        (fun l ↦ (y l : UnitAddCircle)) =
        fderiv ℝ (fderiv ℝ (torusLift f)) y (Pi.single b 1) (Pi.single a 1) := fun a b ↦ by
    have hdiff_a : DifferentiableAt ℝ
        (torusLift (TauCeti.UnitAddTorus.torusPartDeriv f a)) y :=
      (hf.torusPartDeriv a).contDiff_one.differentiable one_ne_zero y
    rw [torusPartDeriv_coe_eq_fderiv hdiff_a, h1 a]
    have hfd : DifferentiableAt ℝ (fderiv ℝ (torusLift f)) y :=
      (hf.fderiv_right (by simp)).differentiable one_ne_zero y
    have hcomp := (ContinuousLinearMap.apply ℝ ℝ (Pi.single a (1 : ℝ))).hasFDerivAt.comp y
      hfd.hasFDerivAt
    have hfun : (ContinuousLinearMap.apply ℝ ℝ (Pi.single a (1 : ℝ)) ∘ fderiv ℝ (torusLift f)) =
        fun z ↦ fderiv ℝ (torusLift f) z (Pi.single a (1 : ℝ)) := rfl
    rw [← hfun, hcomp.fderiv]
    rfl
  rw [h2 i j, h2 j i]
  exact ((hf.contDiffAt (x := y)).isSymmSndFDerivAt (by simp)).eq
    (Pi.single j (1 : ℝ)) (Pi.single i (1 : ℝ))

end SmoothnessAndVecCalc

/-! ### Classical `L²`, `H¹`, and `H²` Norms on `UnitAddTorus (Fin 3)` -/

section SobolevNorms

/-- Squared `L²` norm of a scalar function on `UnitAddTorus (Fin 3)`. -/
def torusL2Sq (f : UnitAddTorus (Fin 3) → ℝ) : ℝ :=
  ∫ x : UnitAddTorus (Fin 3), (f x) ^ 2
theorem torusL2Sq_def (f : UnitAddTorus (Fin 3) → ℝ) :
    torusL2Sq f = ∫ x : UnitAddTorus (Fin 3), (f x) ^ 2 := by rfl

/-- `L²` norm of a scalar function on `UnitAddTorus (Fin 3)`. -/
def torusL2Norm (f : UnitAddTorus (Fin 3) → ℝ) : ℝ :=
  Real.sqrt (torusL2Sq f)
theorem torusL2Norm_def (f : UnitAddTorus (Fin 3) → ℝ) :
    torusL2Norm f = Real.sqrt (torusL2Sq f) := by rfl

/-- Squared `L²` norm of a 3D vector field on `UnitAddTorus (Fin 3)`. -/
def torusVecL2Sq (F : UnitAddTorus (Fin 3) → Fin 3 → ℝ) : ℝ :=
  ∑ j : Fin 3, torusL2Sq (fun x ↦ F x j)
theorem torusVecL2Sq_def (F : UnitAddTorus (Fin 3) → Fin 3 → ℝ) :
    torusVecL2Sq F = ∑ j : Fin 3, torusL2Sq (fun x ↦ F x j) := by rfl

/-- `L²` norm of a 3D vector field on `UnitAddTorus (Fin 3)`. -/
def torusVecL2Norm (F : UnitAddTorus (Fin 3) → Fin 3 → ℝ) : ℝ :=
  Real.sqrt (torusVecL2Sq F)
theorem torusVecL2Norm_def (F : UnitAddTorus (Fin 3) → Fin 3 → ℝ) :
    torusVecL2Norm F = Real.sqrt (torusVecL2Sq F) := by rfl

/-- Squared `H¹` norm of a scalar function on `UnitAddTorus (Fin 3)`. -/
def torusH1Sq (f : UnitAddTorus (Fin 3) → ℝ) : ℝ :=
  torusL2Sq f + torusVecL2Sq (torusGrad f)
theorem torusH1Sq_def (f : UnitAddTorus (Fin 3) → ℝ) :
    torusH1Sq f = torusL2Sq f + torusVecL2Sq (torusGrad f) := by rfl

/-- `H¹` norm of a scalar function on `UnitAddTorus (Fin 3)`. -/
def torusH1Norm (f : UnitAddTorus (Fin 3) → ℝ) : ℝ :=
  Real.sqrt (torusH1Sq f)
theorem torusH1Norm_def (f : UnitAddTorus (Fin 3) → ℝ) :
    torusH1Norm f = Real.sqrt (torusH1Sq f) := by rfl

/-- Squared `H²` norm of a scalar function on `UnitAddTorus (Fin 3)`. -/
def torusH2Sq (f : UnitAddTorus (Fin 3) → ℝ) : ℝ :=
  torusH1Sq f +
    ∑ i : Fin 3, ∑ j : Fin 3,
      torusL2Sq (TauCeti.UnitAddTorus.torusPartDeriv (TauCeti.UnitAddTorus.torusPartDeriv f j) i)
theorem torusH2Sq_def (f : UnitAddTorus (Fin 3) → ℝ) :
    torusH2Sq f = torusH1Sq f +
      ∑ i : Fin 3, ∑ j : Fin 3,
        torusL2Sq
          (TauCeti.UnitAddTorus.torusPartDeriv
            (TauCeti.UnitAddTorus.torusPartDeriv f j) i) := by rfl

/-- `H²` norm of a scalar function on `UnitAddTorus (Fin 3)`. -/
def torusH2Norm (f : UnitAddTorus (Fin 3) → ℝ) : ℝ :=
  Real.sqrt (torusH2Sq f)
theorem torusH2Norm_def (f : UnitAddTorus (Fin 3) → ℝ) :
    torusH2Norm f = Real.sqrt (torusH2Sq f) := by rfl

/-- Squared `H¹` norm of a 3D vector field on `UnitAddTorus (Fin 3)`. -/
def torusVecH1Sq (F : UnitAddTorus (Fin 3) → Fin 3 → ℝ) : ℝ :=
  ∑ k : Fin 3, torusH1Sq (fun x ↦ F x k)
theorem torusVecH1Sq_def (F : UnitAddTorus (Fin 3) → Fin 3 → ℝ) :
    torusVecH1Sq F = ∑ k : Fin 3, torusH1Sq (fun x ↦ F x k) := by rfl

/-- `H¹` norm of a 3D vector field on `UnitAddTorus (Fin 3)`. -/
def torusVecH1Norm (F : UnitAddTorus (Fin 3) → Fin 3 → ℝ) : ℝ :=
  Real.sqrt (torusVecH1Sq F)
theorem torusVecH1Norm_def (F : UnitAddTorus (Fin 3) → Fin 3 → ℝ) :
    torusVecH1Norm F = Real.sqrt (torusVecH1Sq F) := by rfl

/-- Squared `H²` norm of a 3D vector field on `UnitAddTorus (Fin 3)`. -/
def torusVecH2Sq (F : UnitAddTorus (Fin 3) → Fin 3 → ℝ) : ℝ :=
  ∑ k : Fin 3, torusH2Sq (fun x ↦ F x k)
theorem torusVecH2Sq_def (F : UnitAddTorus (Fin 3) → Fin 3 → ℝ) :
    torusVecH2Sq F = ∑ k : Fin 3, torusH2Sq (fun x ↦ F x k) := by rfl

/-- `H²` norm of a 3D vector field on `UnitAddTorus (Fin 3)`. -/
def torusVecH2Norm (F : UnitAddTorus (Fin 3) → Fin 3 → ℝ) : ℝ :=
  Real.sqrt (torusVecH2Sq F)
theorem torusVecH2Norm_def (F : UnitAddTorus (Fin 3) → Fin 3 → ℝ) :
    torusVecH2Norm F = Real.sqrt (torusVecH2Sq F) := by rfl

/-- Nonnegativity of `torusL2Sq`. -/
theorem torusL2Sq_nonneg (f : UnitAddTorus (Fin 3) → ℝ) : 0 ≤ torusL2Sq f :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Nonnegativity of `torusL2Norm`. -/
theorem torusL2Norm_nonneg (f : UnitAddTorus (Fin 3) → ℝ) : 0 ≤ torusL2Norm f :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem torusL2Norm_sq (f : UnitAddTorus (Fin 3) → ℝ) : (torusL2Norm f) ^ 2 = torusL2Sq f :=
  Real.sq_sqrt (torusL2Sq_nonneg f)

/-- Nonnegativity of `torusVecL2Sq`. -/
theorem torusVecL2Sq_nonneg (F : UnitAddTorus (Fin 3) → Fin 3 → ℝ) : 0 ≤ torusVecL2Sq F :=
  Finset.sum_nonneg fun _ _ ↦ torusL2Sq_nonneg _

/-- Nonnegativity of `torusVecL2Norm`. -/
theorem torusVecL2Norm_nonneg (F : UnitAddTorus (Fin 3) → Fin 3 → ℝ) : 0 ≤ torusVecL2Norm F :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem torusVecL2Norm_sq (F : UnitAddTorus (Fin 3) → Fin 3 → ℝ) :
    (torusVecL2Norm F) ^ 2 = torusVecL2Sq F :=
  Real.sq_sqrt (torusVecL2Sq_nonneg F)

/-- Nonnegativity of `torusH1Sq`. -/
theorem torusH1Sq_nonneg (f : UnitAddTorus (Fin 3) → ℝ) : 0 ≤ torusH1Sq f :=
  add_nonneg (torusL2Sq_nonneg _) (torusVecL2Sq_nonneg _)

/-- Nonnegativity of `torusH1Norm`. -/
theorem torusH1Norm_nonneg (f : UnitAddTorus (Fin 3) → ℝ) : 0 ≤ torusH1Norm f :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem torusH1Norm_sq (f : UnitAddTorus (Fin 3) → ℝ) : (torusH1Norm f) ^ 2 = torusH1Sq f :=
  Real.sq_sqrt (torusH1Sq_nonneg f)

/-- Nonnegativity of `torusH2Sq`. -/
theorem torusH2Sq_nonneg (f : UnitAddTorus (Fin 3) → ℝ) : 0 ≤ torusH2Sq f :=
  add_nonneg (torusH1Sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ torusL2Sq_nonneg _)

/-- Nonnegativity of `torusH2Norm`. -/
theorem torusH2Norm_nonneg (f : UnitAddTorus (Fin 3) → ℝ) : 0 ≤ torusH2Norm f :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem torusH2Norm_sq (f : UnitAddTorus (Fin 3) → ℝ) : (torusH2Norm f) ^ 2 = torusH2Sq f :=
  Real.sq_sqrt (torusH2Sq_nonneg f)

/-- Nonnegativity of `torusVecH1Sq`. -/
theorem torusVecH1Sq_nonneg (F : UnitAddTorus (Fin 3) → Fin 3 → ℝ) : 0 ≤ torusVecH1Sq F :=
  Finset.sum_nonneg fun _ _ ↦ torusH1Sq_nonneg _

/-- Nonnegativity of `torusVecH1Norm`. -/
theorem torusVecH1Norm_nonneg (F : UnitAddTorus (Fin 3) → Fin 3 → ℝ) : 0 ≤ torusVecH1Norm F :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem torusVecH1Norm_sq (F : UnitAddTorus (Fin 3) → Fin 3 → ℝ) :
    (torusVecH1Norm F) ^ 2 = torusVecH1Sq F :=
  Real.sq_sqrt (torusVecH1Sq_nonneg F)

/-- Nonnegativity of `torusVecH2Sq`. -/
theorem torusVecH2Sq_nonneg (F : UnitAddTorus (Fin 3) → Fin 3 → ℝ) : 0 ≤ torusVecH2Sq F :=
  Finset.sum_nonneg fun _ _ ↦ torusH2Sq_nonneg _

/-- Nonnegativity of `torusVecH2Norm`. -/
theorem torusVecH2Norm_nonneg (F : UnitAddTorus (Fin 3) → Fin 3 → ℝ) : 0 ≤ torusVecH2Norm F :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem torusVecH2Norm_sq (F : UnitAddTorus (Fin 3) → Fin 3 → ℝ) :
    (torusVecH2Norm F) ^ 2 = torusVecH2Sq F :=
  Real.sq_sqrt (torusVecH2Sq_nonneg F)

/-- For a smooth vector field `F`, `torusVecL2Sq F` equals the integral of `vecSq (F x)`. -/
theorem torusVecL2Sq_eq_integral {F : UnitAddTorus (Fin 3) → Fin 3 → ℝ} (hF : IsSmoothTorusVec F) :
    torusVecL2Sq F = ∫ x : UnitAddTorus (Fin 3), vecSq (F x) := by
  simp only [torusVecL2Sq_def, torusL2Sq_def, vecSq_apply]
  exact (integral_finsetSum Finset.univ fun j _ ↦ by
    simpa only [sq] using integrable_of_isSmoothTorus ((hF j).mul (hF j))).symm

@[simp, grind =]
theorem torusL2Sq_zero : torusL2Sq (fun _ ↦ 0) = 0 := by simp [torusL2Sq_def]

@[simp, grind =]
theorem torusVecL2Sq_zero : torusVecL2Sq (fun _ _ ↦ 0) = 0 := by simp [torusVecL2Sq_def]

/-- `torusL2Sq` is bounded by `torusH1Sq`. -/
theorem torusL2Sq_le_torusH1Sq (f : UnitAddTorus (Fin 3) → ℝ) : torusL2Sq f ≤ torusH1Sq f :=
  le_add_of_nonneg_right (torusVecL2Sq_nonneg _)

/-- `torusH1Sq` is bounded by `torusH2Sq`. -/
theorem torusH1Sq_le_torusH2Sq (f : UnitAddTorus (Fin 3) → ℝ) : torusH1Sq f ≤ torusH2Sq f :=
  le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ torusL2Sq_nonneg _)

/-- `torusVecL2Sq` is bounded by `torusVecH1Sq`. -/
theorem torusVecL2Sq_le_torusVecH1Sq (F : UnitAddTorus (Fin 3) → Fin 3 → ℝ) :
    torusVecL2Sq F ≤ torusVecH1Sq F := by
  rw [torusVecL2Sq_def, torusVecH1Sq_def]
  exact Finset.sum_le_sum fun k _ ↦ torusL2Sq_le_torusH1Sq (fun x ↦ F x k)

/-- `torusVecH1Sq` is bounded by `torusVecH2Sq`. -/
theorem torusVecH1Sq_le_torusVecH2Sq (F : UnitAddTorus (Fin 3) → Fin 3 → ℝ) :
    torusVecH1Sq F ≤ torusVecH2Sq F := by
  rw [torusVecH1Sq_def, torusVecH2Sq_def]
  exact Finset.sum_le_sum fun k _ ↦ torusH1Sq_le_torusH2Sq (fun x ↦ F x k)

/-- `torusVecL2Sq (torusGrad f)` is bounded by `torusH1Sq f`. -/
theorem torusVecL2Sq_grad_le_torusH1Sq (f : UnitAddTorus (Fin 3) → ℝ) :
    torusVecL2Sq (torusGrad f) ≤ torusH1Sq f :=
  le_add_of_nonneg_left (torusL2Sq_nonneg _)

/-- `torusH1Sq (torusPartDeriv f j)` is bounded by `torusH2Sq f`. -/
theorem torusH1Sq_partDeriv_le_torusH2Sq (f : UnitAddTorus (Fin 3) → ℝ) (j : Fin 3) :
    torusH1Sq (TauCeti.UnitAddTorus.torusPartDeriv f j) ≤ torusH2Sq f := by
  rw [torusH1Sq_def, torusH2Sq_def, torusH1Sq_def, torusVecL2Sq_def, torusVecL2Sq_def]
  have h1 : torusL2Sq (TauCeti.UnitAddTorus.torusPartDeriv f j) ≤
      ∑ k : Fin 3, torusL2Sq (fun x ↦ torusGrad f x k) :=
    Finset.single_le_sum (f := fun k ↦ torusL2Sq (fun x ↦ torusGrad f x k))
      (fun k _ ↦ torusL2Sq_nonneg _) (Finset.mem_univ j)
  have h2 : ∑ i : Fin 3, torusL2Sq
        (fun x ↦ torusGrad (TauCeti.UnitAddTorus.torusPartDeriv f j) x i) ≤
      ∑ i : Fin 3, ∑ k : Fin 3, torusL2Sq
        (TauCeti.UnitAddTorus.torusPartDeriv (TauCeti.UnitAddTorus.torusPartDeriv f k) i) :=
    Finset.sum_le_sum fun i _ ↦
      Finset.single_le_sum (f := fun k ↦ torusL2Sq
        (TauCeti.UnitAddTorus.torusPartDeriv (TauCeti.UnitAddTorus.torusPartDeriv f k) i))
        (fun k _ ↦ torusL2Sq_nonneg _) (Finset.mem_univ j)
  have h0 : 0 ≤ torusL2Sq f := torusL2Sq_nonneg f
  linarith

private lemma sq_sum_fin_three_le (a : Fin 3 → ℝ) :
    (∑ j : Fin 3, a j) ^ 2 ≤ 3 * ∑ j : Fin 3, (a j) ^ 2 := by
  simp only [Fin.sum_univ_three]
  nlinarith [sq_nonneg (a 0 - a 1), sq_nonneg (a 0 - a 2), sq_nonneg (a 1 - a 2)]

/-- The squared `L²` norm of `torusDiv F` is at most `3 * torusVecH1Sq F`. -/
theorem torusL2Sq_div_le_three_mul_torusVecH1Sq {F : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hF : IsSmoothTorusVec F) :
    torusL2Sq (torusDiv F) ≤ 3 * torusVecH1Sq F := by
  have hint1 : Integrable (fun x ↦ (torusDiv F x) ^ 2) := by
    simpa only [sq] using integrable_of_isSmoothTorus (hF.torusDiv.mul hF.torusDiv)
  have hint_term : ∀ j : Fin 3,
      Integrable (fun x ↦ (TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ F y j) j x) ^ 2) :=
    fun j ↦ by
      simpa only [sq] using
        integrable_of_isSmoothTorus (((hF j).torusPartDeriv j).mul ((hF j).torusPartDeriv j))
  calc torusL2Sq (torusDiv F)
      ≤ ∫ x, 3 * ∑ j : Fin 3, (TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ F y j) j x) ^ 2 :=
        integral_mono hint1 ((integrable_finsetSum Finset.univ fun j _ ↦ hint_term j).const_mul 3)
          fun x ↦ sq_sum_fin_three_le _
    _ = 3 * ∑ j : Fin 3, torusL2Sq (TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ F y j) j) := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hint_term j]; rfl
    _ ≤ 3 * torusVecH1Sq F := by
        rw [torusVecH1Sq_def]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by norm_num)
        exact (Finset.single_le_sum (f := fun k ↦ torusL2Sq (fun x ↦ torusGrad (fun y ↦ F y j) x k))
          (fun k _ ↦ torusL2Sq_nonneg _) (Finset.mem_univ j)).trans
          (torusVecL2Sq_grad_le_torusH1Sq (fun y ↦ F y j))

/-- The squared `H¹` norm of `torusDiv F` is at most `3 * torusVecH2Sq F`. -/
theorem torusH1Sq_div_le_three_mul_torusVecH2Sq {F : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hF : IsSmoothTorusVec F) :
    torusH1Sq (torusDiv F) ≤ 3 * torusVecH2Sq F := by
  have h1 : torusL2Sq (torusDiv F) ≤ 3 * torusVecH1Sq F :=
    torusL2Sq_div_le_three_mul_torusVecH1Sq hF
  have hpart : ∀ i : Fin 3,
      torusL2Sq (TauCeti.UnitAddTorus.torusPartDeriv (torusDiv F) i) ≤
        3 * ∑ j : Fin 3, torusL2Sq
          (TauCeti.UnitAddTorus.torusPartDeriv
            (TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ F y j) j) i) := fun i ↦ by
    have hderiv : ∀ x : UnitAddTorus (Fin 3),
        TauCeti.UnitAddTorus.torusPartDeriv (torusDiv F) i x =
          ∑ j : Fin 3, TauCeti.UnitAddTorus.torusPartDeriv
            (TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ F y j) j) i x := fun x ↦
      torusPartDeriv_finsetSum Finset.univ (fun j _ ↦ (hF j).torusPartDeriv j) i x
    have hint1 : Integrable (fun x ↦ (TauCeti.UnitAddTorus.torusPartDeriv (torusDiv F) i x) ^ 2) :=
      by simpa only [sq] using
        integrable_of_isSmoothTorus ((hF.torusDiv.torusPartDeriv i).mul
          (hF.torusDiv.torusPartDeriv i))
    have hint_term : ∀ j : Fin 3, Integrable (fun x ↦
        (TauCeti.UnitAddTorus.torusPartDeriv
          (TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ F y j) j) i x) ^ 2) := fun j ↦ by
      simpa only [sq] using integrable_of_isSmoothTorus
        ((((hF j).torusPartDeriv j).torusPartDeriv i).mul
          (((hF j).torusPartDeriv j).torusPartDeriv i))
    calc torusL2Sq (TauCeti.UnitAddTorus.torusPartDeriv (torusDiv F) i)
        ≤ ∫ x, 3 * ∑ j : Fin 3, (TauCeti.UnitAddTorus.torusPartDeriv
            (TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ F y j) j) i x) ^ 2 :=
          integral_mono hint1
            ((integrable_finsetSum Finset.univ fun j _ ↦ hint_term j).const_mul 3)
            fun x ↦ by rw [hderiv x]; exact sq_sum_fin_three_le _
      _ = 3 * ∑ j : Fin 3, torusL2Sq (TauCeti.UnitAddTorus.torusPartDeriv
            (TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ F y j) j) i) := by
          rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hint_term j]; rfl
  rw [torusH1Sq_def, torusVecL2Sq_def]
  have h2 : ∑ i : Fin 3, torusL2Sq (fun x ↦ torusGrad (torusDiv F) x i) ≤
      3 * ∑ j : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3, torusL2Sq
        (TauCeti.UnitAddTorus.torusPartDeriv
          (TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ F y j) k) i) := by
    calc ∑ i : Fin 3, torusL2Sq (fun x ↦ torusGrad (torusDiv F) x i)
        ≤ ∑ i : Fin 3, 3 * ∑ j : Fin 3, torusL2Sq
            (TauCeti.UnitAddTorus.torusPartDeriv
              (TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ F y j) j) i) :=
          Finset.sum_le_sum fun i _ ↦ hpart i
      _ = 3 * ∑ j : Fin 3, ∑ i : Fin 3, torusL2Sq
            (TauCeti.UnitAddTorus.torusPartDeriv
              (TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ F y j) j) i) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ 3 * ∑ j : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3, torusL2Sq
            (TauCeti.UnitAddTorus.torusPartDeriv
              (TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ F y j) k) i) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
            Finset.sum_le_sum fun i _ ↦ ?_) (by norm_num)
          exact Finset.single_le_sum
            (f := fun k ↦ torusL2Sq
              (TauCeti.UnitAddTorus.torusPartDeriv
                (TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ F y j) k) i))
            (fun k _ ↦ torusL2Sq_nonneg _) (Finset.mem_univ j)
  have hvec : torusVecH2Sq F = torusVecH1Sq F +
      ∑ j : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3, torusL2Sq
        (TauCeti.UnitAddTorus.torusPartDeriv
          (TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ F y j) k) i) := by
    rw [torusVecH2Sq_def, torusVecH1Sq_def, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ torusH2Sq_def _
  linarith

/-- The squared `L²` norm of `torusLaplacian f` is at most `3 * torusH2Sq f`. -/
theorem torusL2Sq_laplacian_le_three_mul_torusH2Sq {f : UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothTorus f) :
    torusL2Sq (torusLaplacian f) ≤ 3 * torusH2Sq f := by
  have hdiv : torusL2Sq (torusLaplacian f) ≤ 3 * torusVecH1Sq (torusGrad f) :=
    torusL2Sq_div_le_three_mul_torusVecH1Sq hf.torusGrad
  have hgrad : torusVecH1Sq (torusGrad f) ≤ torusH2Sq f := by
    rw [torusVecH1Sq_def, torusH2Sq_def, torusH1Sq_def, torusVecL2Sq_def]
    simp_rw [torusH1Sq_def, torusVecL2Sq_def, torusGrad_apply]
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    linarith [torusL2Sq_nonneg f]
  linarith

/-- Triangle-squared inequality for `torusL2Sq` of a sum. -/
theorem torusL2Sq_add_le {f g : UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothTorus f) (hg : IsSmoothTorus g) :
    torusL2Sq (fun x ↦ f x + g x) ≤ 2 * torusL2Sq f + 2 * torusL2Sq g := by
  have hintL : Integrable (fun x ↦ (f x + g x) ^ 2) := by
    simpa only [sq] using integrable_of_isSmoothTorus ((hf.add hg).mul (hf.add hg))
  have hintf : Integrable (fun x ↦ (f x) ^ 2) := by
    simpa only [sq] using integrable_of_isSmoothTorus (hf.mul hf)
  have hintg : Integrable (fun x ↦ (g x) ^ 2) := by
    simpa only [sq] using integrable_of_isSmoothTorus (hg.mul hg)
  calc torusL2Sq (fun x ↦ f x + g x)
      ≤ ∫ x, (2 * (f x) ^ 2 + 2 * (g x) ^ 2) :=
        integral_mono hintL ((hintf.const_mul 2).add (hintg.const_mul 2))
          fun x ↦ by nlinarith [sq_nonneg (f x - g x)]
    _ = 2 * torusL2Sq f + 2 * torusL2Sq g := by
        rw [integral_add (hintf.const_mul 2) (hintg.const_mul 2),
          integral_const_mul, integral_const_mul]
        rfl

/-- Triangle-squared inequality for `torusL2Sq` of a difference. -/
theorem torusL2Sq_sub_le {f g : UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothTorus f) (hg : IsSmoothTorus g) :
    torusL2Sq (fun x ↦ f x - g x) ≤ 2 * torusL2Sq f + 2 * torusL2Sq g := by
  have hintL : Integrable (fun x ↦ (f x - g x) ^ 2) := by
    simpa only [sq] using integrable_of_isSmoothTorus ((hf.sub hg).mul (hf.sub hg))
  have hintf : Integrable (fun x ↦ (f x) ^ 2) := by
    simpa only [sq] using integrable_of_isSmoothTorus (hf.mul hf)
  have hintg : Integrable (fun x ↦ (g x) ^ 2) := by
    simpa only [sq] using integrable_of_isSmoothTorus (hg.mul hg)
  calc torusL2Sq (fun x ↦ f x - g x)
      ≤ ∫ x, (2 * (f x) ^ 2 + 2 * (g x) ^ 2) :=
        integral_mono hintL ((hintf.const_mul 2).add (hintg.const_mul 2))
          fun x ↦ by nlinarith [sq_nonneg (f x + g x)]
    _ = 2 * torusL2Sq f + 2 * torusL2Sq g := by
        rw [integral_add (hintf.const_mul 2) (hintg.const_mul 2),
          integral_const_mul, integral_const_mul]
        rfl

/-- Homogeneity of `torusL2Sq` under constant scalar multiplication. -/
theorem torusL2Sq_const_mul (c : ℝ) (f : UnitAddTorus (Fin 3) → ℝ) :
    torusL2Sq (fun x ↦ c * f x) = c ^ 2 * torusL2Sq f := by
  simp only [torusL2Sq_def, mul_pow, integral_const_mul]

/-- Invariance of `torusL2Sq` under negation. -/
theorem torusL2Sq_neg (f : UnitAddTorus (Fin 3) → ℝ) :
    torusL2Sq (fun x ↦ -f x) = torusL2Sq f := by simp only [torusL2Sq_def, neg_sq]

/-- Triangle-squared inequality for `torusVecL2Sq` of a sum. -/
theorem torusVecL2Sq_add_le {F G : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hF : IsSmoothTorusVec F) (hG : IsSmoothTorusVec G) :
    torusVecL2Sq (fun x j ↦ F x j + G x j) ≤ 2 * torusVecL2Sq F + 2 * torusVecL2Sq G := by
  rw [torusVecL2Sq_def, torusVecL2Sq_def, torusVecL2Sq_def, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦ torusL2Sq_add_le (hF j) (hG j)

/-- Triangle-squared inequality for `torusVecL2Sq` of a difference. -/
theorem torusVecL2Sq_sub_le {F G : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hF : IsSmoothTorusVec F) (hG : IsSmoothTorusVec G) :
    torusVecL2Sq (fun x j ↦ F x j - G x j) ≤ 2 * torusVecL2Sq F + 2 * torusVecL2Sq G := by
  rw [torusVecL2Sq_def, torusVecL2Sq_def, torusVecL2Sq_def, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦ torusL2Sq_sub_le (hF j) (hG j)

/-- Homogeneity of `torusVecL2Sq` under constant scalar multiplication. -/
theorem torusVecL2Sq_const_mul (c : ℝ) (F : UnitAddTorus (Fin 3) → Fin 3 → ℝ) :
    torusVecL2Sq (fun x j ↦ c * F x j) = c ^ 2 * torusVecL2Sq F := by
  rw [torusVecL2Sq_def, torusVecL2Sq_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ torusL2Sq_const_mul c (fun x ↦ F x j)

/-- Invariance of `torusVecL2Sq` under negation. -/
theorem torusVecL2Sq_neg (F : UnitAddTorus (Fin 3) → Fin 3 → ℝ) :
    torusVecL2Sq (fun x j ↦ -F x j) = torusVecL2Sq F := by
  rw [torusVecL2Sq_def, torusVecL2Sq_def]
  exact Finset.sum_congr rfl fun j _ ↦ torusL2Sq_neg (fun x ↦ F x j)

/-- Triangle-squared inequality for `torusH1Sq` of a sum. -/
theorem torusH1Sq_add_le {f g : UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothTorus f) (hg : IsSmoothTorus g) :
    torusH1Sq (fun x ↦ f x + g x) ≤ 2 * torusH1Sq f + 2 * torusH1Sq g := by
  rw [torusH1Sq_def, torusH1Sq_def, torusH1Sq_def, torusVecL2Sq_def, torusVecL2Sq_def,
    torusVecL2Sq_def]
  have h0 := torusL2Sq_add_le hf hg
  have h1 : ∑ j : Fin 3, torusL2Sq (fun x ↦ torusGrad (fun y ↦ f y + g y) x j) ≤
      2 * ∑ j : Fin 3, torusL2Sq (fun x ↦ torusGrad f x j) +
        2 * ∑ j : Fin 3, torusL2Sq (fun x ↦ torusGrad g x j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have heq : (fun x ↦ torusGrad (fun y ↦ f y + g y) x j) =
        fun x ↦ torusGrad f x j + torusGrad g x j :=
      funext fun x ↦ torusGrad_add hf hg x j
    rw [heq]
    exact torusL2Sq_add_le (hf.torusPartDeriv j) (hg.torusPartDeriv j)
  linarith

/-- Homogeneity of `torusH1Sq` under constant scalar multiplication. -/
theorem torusH1Sq_const_mul {f : UnitAddTorus (Fin 3) → ℝ} (hf : IsSmoothTorus f) (c : ℝ) :
    torusH1Sq (fun x ↦ c * f x) = c ^ 2 * torusH1Sq f := by
  rw [torusH1Sq_def, torusH1Sq_def, torusL2Sq_const_mul, torusVecL2Sq_def, torusVecL2Sq_def,
    mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heq : (fun x ↦ torusGrad (fun y ↦ c * f y) x j) = fun x ↦ c * torusGrad f x j :=
    funext fun x ↦ torusGrad_const_mul hf c x j
  rw [heq, torusL2Sq_const_mul]

/-- Triangle-squared inequality for `torusVecH1Sq` of a sum. -/
theorem torusVecH1Sq_add_le {F G : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hF : IsSmoothTorusVec F) (hG : IsSmoothTorusVec G) :
    torusVecH1Sq (fun x j ↦ F x j + G x j) ≤ 2 * torusVecH1Sq F + 2 * torusVecH1Sq G := by
  rw [torusVecH1Sq_def, torusVecH1Sq_def, torusVecH1Sq_def, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ ↦ torusH1Sq_add_le (hF k) (hG k)

/-- Homogeneity of `torusVecH1Sq` under constant scalar multiplication. -/
theorem torusVecH1Sq_const_mul {F : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hF : IsSmoothTorusVec F) (c : ℝ) :
    torusVecH1Sq (fun x j ↦ c * F x j) = c ^ 2 * torusVecH1Sq F := by
  rw [torusVecH1Sq_def, torusVecH1Sq_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ torusH1Sq_const_mul (hF k) c

/-- `L^∞`–`L²` product estimate on `UnitAddTorus (Fin 3)`. -/
theorem torusL2Sq_mul_le_sup_mul {f g : UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothTorus f) (hg : IsSmoothTorus g) {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    torusL2Sq (fun x ↦ f x * g x) ≤ M ^ 2 * torusL2Sq g := by
  have hint1 : Integrable (fun x ↦ (f x * g x) ^ 2) := by
    simpa only [sq] using integrable_of_isSmoothTorus ((hf.mul hg).mul (hf.mul hg))
  have hint2 : Integrable (fun x ↦ M ^ 2 * (g x) ^ 2) := by
    have hg2 : Integrable (fun x ↦ (g x) ^ 2) := by
      simpa only [sq] using integrable_of_isSmoothTorus (hg.mul hg)
    exact hg2.const_mul (M ^ 2)
  calc torusL2Sq (fun x ↦ f x * g x)
      ≤ ∫ x, M ^ 2 * (g x) ^ 2 := integral_mono hint1 hint2 fun x ↦ by
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2
    _ = M ^ 2 * torusL2Sq g := integral_const_mul _ _

/-- Young's inequality (Cauchy–Schwarz with parameter `ε > 0`) for scalar integrals on
`UnitAddTorus (Fin 3)`: `|∫ f * g| ≤ ε * torusL2Sq f + (1 / (4 * ε)) * torusL2Sq g`. -/
theorem integral_mul_le_eps_add {f g : UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothTorus f) (hg : IsSmoothTorus g) {ε : ℝ} (hε : 0 < ε) :
    |∫ x : UnitAddTorus (Fin 3), f x * g x| ≤
      ε * torusL2Sq f + (1 / (4 * ε)) * torusL2Sq g := by
  have hpt : ∀ x : UnitAddTorus (Fin 3),
      |f x * g x| ≤ ε * (f x) ^ 2 + (1 / (4 * ε)) * (g x) ^ 2 := fun x ↦ by
    have hsq : 0 ≤ (2 * ε * |f x| - |g x|) ^ 2 := sq_nonneg _
    have h4ε : 0 < 4 * ε := by positivity
    rw [abs_mul, ← sq_abs (f x), ← sq_abs (g x)]
    have hmul : 4 * ε * (|f x| * |g x|) ≤ 4 * ε * (ε * |f x| ^ 2 + 1 / (4 * ε) * |g x| ^ 2) := by
      have hdiv : 4 * ε * (1 / (4 * ε) * |g x| ^ 2) = |g x| ^ 2 := by field_simp
      nlinarith
    exact le_of_mul_le_mul_left hmul h4ε
  have hint1 : Integrable (fun x ↦ |f x * g x|) :=
    (integrable_of_isSmoothTorus (hf.mul hg)).abs
  have hintf : Integrable (fun x ↦ (f x) ^ 2) := by
    simpa only [sq] using integrable_of_isSmoothTorus (hf.mul hf)
  have hintg : Integrable (fun x ↦ (g x) ^ 2) := by
    simpa only [sq] using integrable_of_isSmoothTorus (hg.mul hg)
  calc |∫ x, f x * g x|
      ≤ ∫ x, |f x * g x| := abs_integral_le_integral_abs
    _ ≤ ∫ x, (ε * (f x) ^ 2 + (1 / (4 * ε)) * (g x) ^ 2) :=
        integral_mono hint1 ((hintf.const_mul ε).add (hintg.const_mul _)) hpt
    _ = ε * torusL2Sq f + (1 / (4 * ε)) * torusL2Sq g := by
        rw [integral_add (hintf.const_mul ε) (hintg.const_mul _),
          integral_const_mul, integral_const_mul]
        rfl

/-- Vector Young's inequality (Cauchy–Schwarz with parameter `ε > 0`) on `UnitAddTorus (Fin 3)`:
`|∫ vecDot (F x) (G x)| ≤ ε * torusVecL2Sq F + (1 / (4 * ε)) * torusVecL2Sq G`. -/
theorem integral_vecDot_le_eps_add {F G : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hF : IsSmoothTorusVec F) (hG : IsSmoothTorusVec G) {ε : ℝ} (hε : 0 < ε) :
    |∫ x : UnitAddTorus (Fin 3), vecDot (F x) (G x)| ≤
      ε * torusVecL2Sq F + (1 / (4 * ε)) * torusVecL2Sq G := by
  simp only [vecDot_apply]
  rw [integral_finsetSum Finset.univ fun j _ ↦ integrable_of_isSmoothTorus ((hF j).mul (hG j))]
  calc |∑ j : Fin 3, ∫ x, F x j * G x j|
      ≤ ∑ j : Fin 3, |∫ x, F x j * G x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin 3, (ε * torusL2Sq (fun x ↦ F x j) +
          (1 / (4 * ε)) * torusL2Sq (fun x ↦ G x j)) :=
        Finset.sum_le_sum fun j _ ↦ integral_mul_le_eps_add (hF j) (hG j) hε
    _ = ε * torusVecL2Sq F + (1 / (4 * ε)) * torusVecL2Sq G := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          torusVecL2Sq_def, torusVecL2Sq_def]

end SobolevNorms

/-! ### Integration by Parts and Elliptic Regularity -/

section IntegrationByPartsAndElliptic

/-- The integral of the divergence of any smooth 3D vector field on `UnitAddTorus (Fin 3)` is
zero. -/
theorem integral_torusDiv_eq_zero {F : UnitAddTorus (Fin 3) → Fin 3 → ℝ} (hF : IsSmoothTorusVec F) :
    ∫ x : UnitAddTorus (Fin 3), torusDiv F x = 0 := by
  simp only [torusDiv_apply]
  rw [integral_finsetSum Finset.univ fun j _ ↦
    integrable_of_isSmoothTorus ((hF j).torusPartDeriv j)]
  exact Finset.sum_eq_zero fun j _ ↦ integral_torusPartDeriv_eq_zero (hF j).contDiff_one j

/-- Integration by parts for divergence: `∫ f * div F = -∫ ∇f · F`. -/
theorem integral_mul_torusDiv {f : UnitAddTorus (Fin 3) → ℝ}
    {F : UnitAddTorus (Fin 3) → Fin 3 → ℝ} (hf : IsSmoothTorus f) (hF : IsSmoothTorusVec F) :
    ∫ x : UnitAddTorus (Fin 3), f x * torusDiv F x =
      -∫ x : UnitAddTorus (Fin 3), vecDot (torusGrad f x) (F x) := by
  have h0 := integral_torusDiv_eq_zero (hF.scalar_mul hf)
  have heq : (fun x ↦ torusDiv (fun y j ↦ f y * F y j) x) =
      fun x ↦ f x * torusDiv F x + vecDot (torusGrad f x) (F x) :=
    funext fun x ↦ torusDiv_scalar_mul hf hF x
  rw [heq, integral_add (integrable_of_isSmoothTorus (hf.mul hF.torusDiv))
    (integrable_of_isSmoothTorus (hf.torusGrad.vecDot hF))] at h0
  linarith

/-- Green's first identity on `UnitAddTorus (Fin 3)`: `∫ f * Δg = -∫ ∇f · ∇g`. -/
theorem integral_mul_torusLaplacian {f g : UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothTorus f) (hg : IsSmoothTorus g) :
    ∫ x : UnitAddTorus (Fin 3), f x * torusLaplacian g x =
      -∫ x : UnitAddTorus (Fin 3), vecDot (torusGrad f x) (torusGrad g x) :=
  integral_mul_torusDiv hf hg.torusGrad

/-- Dirichlet energy identity for scalars: `∫ f * (-Δf) = torusVecL2Sq (torusGrad f)`. -/
theorem integral_self_mul_neg_torusLaplacian {f : UnitAddTorus (Fin 3) → ℝ} (hf : IsSmoothTorus f) :
    ∫ x : UnitAddTorus (Fin 3), f x * (-torusLaplacian f x) = torusVecL2Sq (torusGrad f) := by
  have hneg : (fun x ↦ f x * (-torusLaplacian f x)) = fun x ↦ -(f x * torusLaplacian f x) :=
    funext fun x ↦ by ring
  rw [hneg, integral_neg, integral_mul_torusLaplacian hf hf, neg_neg,
    torusVecL2Sq_eq_integral hf.torusGrad]
  simp only [vecDot_self]

/-- Dirichlet energy identity for vector fields:
`∫ F · (-ΔF) = ∑ k, torusVecL2Sq (torusGrad (F · k))`. -/
theorem integral_vecDot_neg_torusVecLaplacian {F : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hF : IsSmoothTorusVec F) :
    ∫ x : UnitAddTorus (Fin 3), vecDot (F x) (fun k ↦ -torusVecLaplacian F x k) =
      ∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ F x k)) := by
  simp only [vecDot_apply, torusVecLaplacian_apply]
  rw [integral_finsetSum Finset.univ fun k _ ↦
    integrable_of_isSmoothTorus ((hF k).mul (hF k).torusLaplacian.neg)]
  exact Finset.sum_congr rfl fun k _ ↦ integral_self_mul_neg_torusLaplacian (hF k)

/-- Orthogonality of divergence-free vector fields and gradients on `UnitAddTorus (Fin 3)`. -/
theorem integral_vecDot_torusGrad_eq_zero_of_div_zero {u : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    {p : UnitAddTorus (Fin 3) → ℝ} (hu : IsSmoothTorusVec u) (hp : IsSmoothTorus p)
    (hdiv : ∀ x, torusDiv u x = 0) :
    ∫ x : UnitAddTorus (Fin 3), vecDot (u x) (torusGrad p x) = 0 := by
  have hcomm : (fun x ↦ vecDot (u x) (torusGrad p x)) = fun x ↦ vecDot (torusGrad p x) (u x) :=
    funext fun x ↦ vecDot_comm _ _
  have hmul : ∫ x, p x * torusDiv u x = 0 := by
    simp only [hdiv, mul_zero, integral_zero]
  rw [hcomm]
  have hibp := integral_mul_torusDiv hp hu
  linarith

/-- Orthogonality of a divergence-free vector field's Laplacian and any gradient field. -/
theorem integral_vecDot_torusGrad_laplacian_eq_zero_of_div_zero
    {u : UnitAddTorus (Fin 3) → Fin 3 → ℝ} {p : UnitAddTorus (Fin 3) → ℝ}
    (hu : IsSmoothTorusVec u) (hp : IsSmoothTorus p) (hdiv : ∀ x, torusDiv u x = 0) :
    ∫ x : UnitAddTorus (Fin 3), vecDot (torusVecLaplacian u x) (torusGrad p x) = 0 := by
  refine integral_vecDot_torusGrad_eq_zero_of_div_zero hu.torusVecLaplacian hp fun x ↦ ?_
  have hdiv_lap : torusDiv (torusVecLaplacian u) x = torusLaplacian (torusDiv u) x := by
    rw [torusDiv_apply, torusLaplacian_apply]
    simp_rw [torusVecLaplacian_apply, torusLaplacian_def]
    have hstep : ∀ j : Fin 3,
        TauCeti.UnitAddTorus.torusPartDeriv
            (fun y ↦ ∑ k : Fin 3, TauCeti.UnitAddTorus.torusPartDeriv
              (TauCeti.UnitAddTorus.torusPartDeriv (fun z ↦ u z j) k) k y) j x =
          ∑ k : Fin 3, TauCeti.UnitAddTorus.torusPartDeriv
            (TauCeti.UnitAddTorus.torusPartDeriv
              (TauCeti.UnitAddTorus.torusPartDeriv (fun z ↦ u z j) k) k) j x := fun j ↦
      torusPartDeriv_finsetSum Finset.univ
        (fun k _ ↦ ((hu j).torusPartDeriv k).torusPartDeriv k) j x
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 : TauCeti.UnitAddTorus.torusPartDeriv (torusDiv u) k =
        fun y ↦ ∑ j : Fin 3, TauCeti.UnitAddTorus.torusPartDeriv
          (TauCeti.UnitAddTorus.torusPartDeriv (fun z ↦ u z j) j) k y := funext fun y ↦ by
      rw [torusDiv_def]
      exact torusPartDeriv_finsetSum Finset.univ (fun j _ ↦ (hu j).torusPartDeriv j) k y
    rw [h1, torusPartDeriv_finsetSum Finset.univ
      (fun j _ ↦ ((hu j).torusPartDeriv j).torusPartDeriv k) k x]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [torusPartDeriv_comm ((hu j).torusPartDeriv k) k j x]
    have hinner : TauCeti.UnitAddTorus.torusPartDeriv
          (TauCeti.UnitAddTorus.torusPartDeriv (fun z ↦ u z j) k) j =
        TauCeti.UnitAddTorus.torusPartDeriv
          (TauCeti.UnitAddTorus.torusPartDeriv (fun z ↦ u z j) j) k :=
      funext fun y ↦ torusPartDeriv_comm (hu j) k j y
    rw [hinner]
  rw [hdiv_lap, show torusDiv u = fun _ ↦ 0 from funext hdiv]
  simp only [torusLaplacian_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [show TauCeti.UnitAddTorus.torusPartDeriv (fun _ ↦ (0 : ℝ)) j = fun _ ↦ 0 from
    funext fun y ↦ torusPartDeriv_const 0 j y, torusPartDeriv_const]

/-- Skew-symmetry of scalar advection by a divergence-free vector field:
`∫ (u · ∇f) g = -∫ f (u · ∇g)`. -/
theorem integral_advect_scalar_mul {u : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    {f g : UnitAddTorus (Fin 3) → ℝ} (hu : IsSmoothTorusVec u)
    (hf : IsSmoothTorus f) (hg : IsSmoothTorus g) (hdiv : ∀ x, torusDiv u x = 0) :
    ∫ x : UnitAddTorus (Fin 3), vecDot (u x) (torusGrad f x) * g x =
      -∫ x : UnitAddTorus (Fin 3), f x * vecDot (u x) (torusGrad g x) := by
  have h0 := integral_torusDiv_eq_zero (hu.scalar_mul (hf.mul hg))
  have hexp : ∀ x, torusDiv (fun y j ↦ (f y * g y) * u y j) x =
      vecDot (u x) (torusGrad f x) * g x + f x * vecDot (u x) (torusGrad g x) := fun x ↦ by
    rw [torusDiv_scalar_mul (hf.mul hg) hu x, hdiv x, mul_zero, zero_add]
    simp only [vecDot_apply, torusGrad_apply, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [torusPartDeriv_mul hf.contDiff_one hg.contDiff_one j x]
    ring
  have hfun : (fun x ↦ torusDiv (fun y j ↦ (f y * g y) * u y j) x) =
      fun x ↦ vecDot (u x) (torusGrad f x) * g x + f x * vecDot (u x) (torusGrad g x) :=
    funext hexp
  rw [hfun, integral_add (integrable_of_isSmoothTorus ((hu.vecDot hf.torusGrad).mul hg))
    (integrable_of_isSmoothTorus (hf.mul (hu.vecDot hg.torusGrad)))] at h0
  linarith

/-- Cancellation of self-advection for divergence-free `u`: `∫ ((u · ∇) v) · v = 0`. -/
theorem integral_vecDot_torusAdvect_self_eq_zero {u v : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hu : IsSmoothTorusVec u) (hv : IsSmoothTorusVec v) (hdiv : ∀ x, torusDiv u x = 0) :
    ∫ x : UnitAddTorus (Fin 3), vecDot (torusAdvect u v x) (v x) = 0 := by
  simp only [vecDot_apply]
  rw [integral_finsetSum Finset.univ fun k _ ↦
    integrable_of_isSmoothTorus (((hu.torusAdvect hv) k).mul (hv k))]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hterm := integral_advect_scalar_mul hu (hv k) (hv k) hdiv
  have hrewrite : (fun x ↦ vecDot (u x) (torusGrad (fun y ↦ v y k) x) * v x k) =
      fun x ↦ torusAdvect u v x k * v x k := by
    funext x; simp only [vecDot_apply, torusGrad_apply, torusAdvect_apply]
  have hrewrite2 : (fun x ↦ v x k * vecDot (u x) (torusGrad (fun y ↦ v y k) x)) =
      fun x ↦ torusAdvect u v x k * v x k :=
    funext fun x ↦ by simp only [vecDot_apply, torusGrad_apply, torusAdvect_apply, mul_comm]
  rw [hrewrite, hrewrite2] at hterm
  linarith

/-- Exact Hessian–Laplacian `L²` identity on `UnitAddTorus (Fin 3)`:
`∑ i, ∑ j, ‖∂_i ∂_j f‖²_{L²} = ‖Δf‖²_{L²}`. -/
theorem torusHessSq_eq_laplacian_sq {f : UnitAddTorus (Fin 3) → ℝ} (hf : IsSmoothTorus f) :
    ∑ i : Fin 3, ∑ j : Fin 3,
        torusL2Sq
          (TauCeti.UnitAddTorus.torusPartDeriv (TauCeti.UnitAddTorus.torusPartDeriv f j) i) =
      torusL2Sq (torusLaplacian f) := by
  have hcross : ∀ i j : Fin 3,
      ∫ x : UnitAddTorus (Fin 3),
          TauCeti.UnitAddTorus.torusPartDeriv (TauCeti.UnitAddTorus.torusPartDeriv f i) i x *
            TauCeti.UnitAddTorus.torusPartDeriv (TauCeti.UnitAddTorus.torusPartDeriv f j) j x =
        torusL2Sq
          (TauCeti.UnitAddTorus.torusPartDeriv (TauCeti.UnitAddTorus.torusPartDeriv f j) i) := by
    intro i j
    have h1 := integral_mul_torusPartDeriv
      ((hf.torusPartDeriv i).torusPartDeriv i).contDiff_one
      (hf.torusPartDeriv j).contDiff_one j
    have hcomm : TauCeti.UnitAddTorus.torusPartDeriv
          (TauCeti.UnitAddTorus.torusPartDeriv (TauCeti.UnitAddTorus.torusPartDeriv f i) i) j =
        TauCeti.UnitAddTorus.torusPartDeriv
          (TauCeti.UnitAddTorus.torusPartDeriv (TauCeti.UnitAddTorus.torusPartDeriv f j) i) i :=
      funext fun x ↦ by
        rw [torusPartDeriv_comm (hf.torusPartDeriv i) i j x]
        have hi : TauCeti.UnitAddTorus.torusPartDeriv (TauCeti.UnitAddTorus.torusPartDeriv f i) j =
            TauCeti.UnitAddTorus.torusPartDeriv (TauCeti.UnitAddTorus.torusPartDeriv f j) i :=
          funext fun y ↦ torusPartDeriv_comm hf i j y
        rw [hi]
    rw [hcomm] at h1
    have hmul_comm : (fun x ↦ TauCeti.UnitAddTorus.torusPartDeriv
          (TauCeti.UnitAddTorus.torusPartDeriv (TauCeti.UnitAddTorus.torusPartDeriv f j) i) i x *
          TauCeti.UnitAddTorus.torusPartDeriv f j x) =
        fun x ↦ TauCeti.UnitAddTorus.torusPartDeriv f j x *
          TauCeti.UnitAddTorus.torusPartDeriv
            (TauCeti.UnitAddTorus.torusPartDeriv
              (TauCeti.UnitAddTorus.torusPartDeriv f j) i) i x :=
      funext fun x ↦ mul_comm _ _
    have h3 := integral_mul_torusPartDeriv
      (hf.torusPartDeriv j).contDiff_one
      ((hf.torusPartDeriv j).torusPartDeriv i).contDiff_one i
    rw [h1, hmul_comm, h3, neg_neg, torusL2Sq_def]
    congr 1; funext x; ring
  have hexp : ∀ x : UnitAddTorus (Fin 3),
      (torusLaplacian f x) ^ 2 =
        ∑ i : Fin 3, ∑ j : Fin 3,
          TauCeti.UnitAddTorus.torusPartDeriv (TauCeti.UnitAddTorus.torusPartDeriv f i) i x *
            TauCeti.UnitAddTorus.torusPartDeriv (TauCeti.UnitAddTorus.torusPartDeriv f j) j x :=
    fun x ↦ by
      rw [torusLaplacian_apply, sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  rw [torusL2Sq_def]
  simp_rw [hexp]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_of_isSmoothTorus
        (((hf.torusPartDeriv i).torusPartDeriv i).mul ((hf.torusPartDeriv j).torusPartDeriv j))]
  symm
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦
    integrable_of_isSmoothTorus
      (((hf.torusPartDeriv i).torusPartDeriv i).mul ((hf.torusPartDeriv j).torusPartDeriv j))]
  exact Finset.sum_congr rfl fun j _ ↦ hcross i j

/-- Scalar `H²` elliptic regularity estimate on `UnitAddTorus (Fin 3)`:
`‖f‖²_{H²} ≤ 2 (‖f‖²_{L²} + ‖Δf‖²_{L²})`. -/
theorem torusH2Sq_le_two_mul_l2_add_laplacian {f : UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothTorus f) :
    torusH2Sq f ≤ 2 * (torusL2Sq f + torusL2Sq (torusLaplacian f)) := by
  have hgrad : torusVecL2Sq (torusGrad f) ≤
      (1 / 2 : ℝ) * torusL2Sq f + (1 / 2 : ℝ) * torusL2Sq (torusLaplacian f) := by
    have hdir := integral_self_mul_neg_torusLaplacian hf
    have hcs := integral_mul_le_eps_add hf hf.torusLaplacian.neg (ε := (1 / 2 : ℝ)) (by norm_num)
    have hle : torusVecL2Sq (torusGrad f) ≤ |∫ x, f x * (-torusLaplacian f x)| := by
      rw [hdir]; exact le_abs_self _
    have hneg : torusL2Sq (fun x ↦ -torusLaplacian f x) = torusL2Sq (torusLaplacian f) :=
      torusL2Sq_neg _
    rw [hneg] at hcs
    have h4 : (1 : ℝ) / (4 * (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    rw [h4] at hcs
    exact hle.trans hcs
  rw [torusH2Sq_def, torusH1Sq_def, torusHessSq_eq_laplacian_sq hf]
  have h0 : 0 ≤ torusL2Sq f := torusL2Sq_nonneg f
  have h1 : 0 ≤ torusL2Sq (torusLaplacian f) := torusL2Sq_nonneg _
  linarith

/-- Vector `H²` elliptic regularity estimate on `UnitAddTorus (Fin 3)`:
`‖F‖²_{H²} ≤ 2 (‖F‖²_{L²} + ‖ΔF‖²_{L²})`. -/
theorem torusVecH2Sq_le_two_mul_l2_add_laplacian {F : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hF : IsSmoothTorusVec F) :
    torusVecH2Sq F ≤ 2 * (torusVecL2Sq F + torusVecL2Sq (torusVecLaplacian F)) := by
  rw [torusVecH2Sq_def, torusVecL2Sq_def, torusVecL2Sq_def, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦ torusH2Sq_le_two_mul_l2_add_laplacian (hF k)

/-- Exact `H¹` div-curl identity for a gradient vector field `E = -∇φ`:
`‖E‖²_{H¹} = ‖E‖²_{L²} + ‖div E‖²_{L²}`. -/
theorem torusVecH1Sq_neg_grad_eq {φ : UnitAddTorus (Fin 3) → ℝ} (hφ : IsSmoothTorus φ) :
    torusVecH1Sq (fun x j ↦ -torusGrad φ x j) =
      torusVecL2Sq (fun x j ↦ -torusGrad φ x j) +
        torusL2Sq (torusDiv (fun x j ↦ -torusGrad φ x j)) := by
  have hdiv : torusDiv (fun x j ↦ -torusGrad φ x j) = fun x ↦ -torusLaplacian φ x :=
    funext fun x ↦ torusDiv_neg hφ.torusGrad x
  rw [hdiv, torusL2Sq_neg, ← torusHessSq_eq_laplacian_sq hφ]
  rw [torusVecH1Sq_def, torusVecL2Sq_def]
  simp_rw [torusH1Sq_def, torusVecL2Sq_def]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hneg : (fun x ↦ torusGrad (fun y ↦ -torusGrad φ y j) x i) =
      fun x ↦ -TauCeti.UnitAddTorus.torusPartDeriv (TauCeti.UnitAddTorus.torusPartDeriv φ j) i x :=
    funext fun x ↦ torusPartDeriv_neg (hφ.torusPartDeriv j) i x
  rw [hneg, torusL2Sq_neg]

/-- Exact `H²` div-curl identity for a gradient vector field `E = -∇φ`:
`‖E‖²_{H²} = ‖E‖²_{L²} + ‖div E‖²_{H¹}`. -/
theorem torusVecH2Sq_neg_grad_eq {φ : UnitAddTorus (Fin 3) → ℝ} (hφ : IsSmoothTorus φ) :
    torusVecH2Sq (fun x j ↦ -torusGrad φ x j) =
      torusVecL2Sq (fun x j ↦ -torusGrad φ x j) +
        torusH1Sq (torusDiv (fun x j ↦ -torusGrad φ x j)) := by
  have hdiv : torusDiv (fun x j ↦ -torusGrad φ x j) = fun x ↦ -torusLaplacian φ x :=
    funext fun x ↦ torusDiv_neg hφ.torusGrad x
  have hhess_part : ∀ k : Fin 3,
      ∑ i : Fin 3, ∑ j : Fin 3, torusL2Sq
        (TauCeti.UnitAddTorus.torusPartDeriv
          (TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ -torusGrad φ y k) j) i) =
        torusL2Sq (fun x ↦ torusGrad (torusDiv (fun y j ↦ -torusGrad φ y j)) x k) := fun k ↦ by
    have hEk : (fun y ↦ -torusGrad φ y k) =
        fun y ↦ -TauCeti.UnitAddTorus.torusPartDeriv φ k y := by simp only [torusGrad_apply]
    rw [hEk, torusHessSq_eq_laplacian_sq (hφ.torusPartDeriv k).neg]
    have hlap : torusLaplacian (fun y ↦ -TauCeti.UnitAddTorus.torusPartDeriv φ k y) =
        fun x ↦ torusGrad (torusDiv (fun y j ↦ -torusGrad φ y j)) x k := funext fun x ↦ by
      rw [hdiv, torusGrad_neg hφ.torusLaplacian x k, torusLaplacian_neg (hφ.torusPartDeriv k) x]
      congr 1
      rw [torusLaplacian_apply, torusGrad_apply, torusLaplacian_def,
        torusPartDeriv_finsetSum Finset.univ
          (fun j _ ↦ (hφ.torusPartDeriv j).torusPartDeriv j) k x]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [torusPartDeriv_comm (hφ.torusPartDeriv j) j k x]
      have hi : TauCeti.UnitAddTorus.torusPartDeriv (TauCeti.UnitAddTorus.torusPartDeriv φ j) k =
          TauCeti.UnitAddTorus.torusPartDeriv (TauCeti.UnitAddTorus.torusPartDeriv φ k) j :=
        funext fun y ↦ torusPartDeriv_comm hφ j k y
      rw [hi]
    rw [hlap]
  have h1 := torusVecH1Sq_neg_grad_eq hφ
  rw [torusVecH2Sq_def]
  simp_rw [torusH2Sq_def]
  rw [Finset.sum_add_distrib, ← torusVecH1Sq_def, h1, torusH1Sq_def, torusVecL2Sq_def, add_assoc]
  congr 2
  exact Finset.sum_congr rfl fun k _ ↦ hhess_part k

/-- Poincaré inequality for gradient fields `E = -∇φ` on `UnitAddTorus (Fin 3)`:
`‖E‖²_{L²} ≤ (2π)⁻² ‖div E‖²_{L²}`. -/
theorem torusVecL2Sq_neg_grad_le_div_sq {φ : UnitAddTorus (Fin 3) → ℝ} (hφ : IsSmoothTorus φ) :
    torusVecL2Sq (fun x j ↦ -torusGrad φ x j) ≤
      1 / (2 * Real.pi) ^ 2 * torusL2Sq (torusDiv (fun x j ↦ -torusGrad φ x j)) := by
  have hdiv : torusDiv (fun x j ↦ -torusGrad φ x j) = fun x ↦ -torusLaplacian φ x :=
    funext fun x ↦ torusDiv_neg hφ.torusGrad x
  rw [hdiv, torusL2Sq_neg]
  have hE_eq : torusVecL2Sq (fun x j ↦ -torusGrad φ x j) = torusVecL2Sq (torusGrad φ) := by
    simp only [torusVecL2Sq_def]
    exact Finset.sum_congr rfl fun j _ ↦ torusL2Sq_neg _
  rw [hE_eq]
  have hpw : ∀ j : Fin 3,
      torusL2Sq (fun x ↦ torusGrad φ x j) ≤
        1 / (2 * Real.pi) ^ 2 *
          ∑ i : Fin 3, torusL2Sq
            (TauCeti.UnitAddTorus.torusPartDeriv (TauCeti.UnitAddTorus.torusPartDeriv φ j) i) := by
    intro j
    have h0 := integral_sub_integral_sq_le_sum_torusPartDeriv_sq (hφ.torusPartDeriv j).contDiff_one
    rw [integral_torusPartDeriv_eq_zero hφ.contDiff_one j] at h0
    simp only [sub_zero] at h0
    rw [integral_finsetSum Finset.univ fun i _ ↦ by
      simpa only [sq] using integrable_of_isSmoothTorus
        (((hφ.torusPartDeriv j).torusPartDeriv i).mul ((hφ.torusPartDeriv j).torusPartDeriv i))]
      at h0
    simpa only [torusGrad_apply, torusL2Sq_def] using h0
  calc torusVecL2Sq (torusGrad φ)
      = ∑ j : Fin 3, torusL2Sq (fun x ↦ torusGrad φ x j) := by rfl
    _ ≤ ∑ j : Fin 3, 1 / (2 * Real.pi) ^ 2 *
          ∑ i : Fin 3, torusL2Sq
            (TauCeti.UnitAddTorus.torusPartDeriv (TauCeti.UnitAddTorus.torusPartDeriv φ j) i) :=
        Finset.sum_le_sum fun j _ ↦ hpw j
    _ = 1 / (2 * Real.pi) ^ 2 *
          ∑ i : Fin 3, ∑ j : Fin 3, torusL2Sq
            (TauCeti.UnitAddTorus.torusPartDeriv (TauCeti.UnitAddTorus.torusPartDeriv φ j) i) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ = 1 / (2 * Real.pi) ^ 2 * torusL2Sq (torusLaplacian φ) := by
        rw [torusHessSq_eq_laplacian_sq hφ]

/-- A smooth divergence-free gradient field `E = -∇φ` on `UnitAddTorus (Fin 3)` vanishes
identically. -/
theorem neg_grad_eq_zero_of_div_eq_zero {φ : UnitAddTorus (Fin 3) → ℝ} (hφ : IsSmoothTorus φ)
    (hdiv : ∀ x, torusDiv (fun y j ↦ -torusGrad φ y j) x = 0) :
    ∀ x j, -torusGrad φ x j = 0 := by
  have hL2_le := torusVecL2Sq_neg_grad_le_div_sq hφ
  have hdiv_zero : torusL2Sq (torusDiv (fun y j ↦ -torusGrad φ y j)) = 0 := by
    simp only [torusL2Sq_def, hdiv, sq, mul_zero, integral_zero]
  rw [hdiv_zero, mul_zero] at hL2_le
  have hsum_zero : torusVecL2Sq (fun y j ↦ -torusGrad φ y j) = 0 :=
    le_antisymm hL2_le (torusVecL2Sq_nonneg _)
  have hcomp_zero : ∀ j : Fin 3, torusL2Sq (fun y ↦ -torusGrad φ y j) = 0 := fun j ↦
    (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ torusL2Sq_nonneg _)).1 hsum_zero j
      (Finset.mem_univ j)
  intro x j
  have hcont : Continuous (fun y ↦ (-torusGrad φ y j) ^ 2) :=
    (continuous_of_isSmoothTorus (hφ.torusGrad.neg j)).pow 2
  have hint_sq : Integrable (fun y ↦ (-torusGrad φ y j) ^ 2) := by
    simpa only [sq] using
      integrable_of_isSmoothTorus ((hφ.torusGrad.neg j).mul (hφ.torusGrad.neg j))
  have hsq_zero : (-torusGrad φ x j) ^ 2 = 0 := by
    by_contra hne
    have hint_pos : 0 < ∫ y : UnitAddTorus (Fin 3), (-torusGrad φ y j) ^ 2 :=
      integral_pos_of_integrable_nonneg_ne_zero hcont hint_sq (fun _ ↦ sq_nonneg _) hne
    have hcz : ∫ y : UnitAddTorus (Fin 3), (-torusGrad φ y j) ^ 2 = 0 := by
      simpa only [torusL2Sq_def] using hcomp_zero j
    linarith
  exact sq_eq_zero_iff.1 hsq_zero

end IntegrationByPartsAndElliptic

end Papers.arxiv_0905_2893
