module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. N. Leznov, "To the question of the
   integration of Plebansky Equation", arXiv:0903.4440 (v1), https://arxiv.org/abs/0903.4440.
   Original paper copyright (c) 2009 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Coordinate Partial Derivatives and Mixed-Partial Calculus on $\mathbb{R}^n$

Defines coordinate partial derivatives `pderiv i f x = fderiv ℝ f x (Pi.single i 1)` on
`Fin n → ℝ`, specialized 4D Plebański coordinates $(y, z, \bar{y}, \bar{z})$ (`pderivY`,
`pderivZ`, `pderivYBar`, `pderivZBar`), and proves linearity, product/quotient/chain rules,
elementary transcendental derivative formulas (`exp`, `log`, `sqrt`, `rpow`), smoothness
propagation on open sets, and Schwarz symmetry of second and third mixed partial derivatives.

## Main declarations

* `Papers.«arxiv-0903.4440».pderiv`: $i$-th coordinate partial derivative on `Fin n → ℝ`.
* `Papers.«arxiv-0903.4440».pderivY`, `pderivZ`, `pderivYBar`, `pderivZBar`: partial derivatives
  with respect to the four independent coordinates $(y, z, \bar{y}, \bar{z})$ on `Fin 4 → ℝ`.
* `Papers.«arxiv-0903.4440».pderiv_comp`, `pderiv_comp_four`, `pderiv_comp_three`,
  `pderiv_comp_two`, `pderiv_comp_one`: multivariable chain rules in coordinate form.
* `Papers.«arxiv-0903.4440».pderiv_comm_on`, `pderiv_comm_three_left_on`,
  `pderiv_comm_three_right_on`: symmetry of second and third mixed partial derivatives for $C^2$
  and $C^3$ functions on open domains.
* `Papers.«arxiv-0903.4440».contDiffOn_pderiv_of_open`: $C^{k+1}$ functions on an open set have
  $C^k$ partial derivatives.

## Source correspondence

Foundational calculus infrastructure supporting Sections 1--9 of
`main.tex` (`arXiv:0903.4440v1`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_0903_4440

open scoped Topology ContDiff

/-! ### Low-dimensional coordinate constructors -/

/-- Construct a point in $\mathbb{R}^2$ from its two coordinates. -/
def coord2 (a b : ℝ) : Fin 2 → ℝ
  | 0 => a
  | 1 => b

@[simp] lemma coord2_zero (a b : ℝ) : coord2 a b 0 = a := rfl
@[simp] lemma coord2_one (a b : ℝ) : coord2 a b 1 = b := rfl

/-- Eta expansion for points in $\mathbb{R}^2$. -/
lemma coord2_eta (v : Fin 2 → ℝ) : coord2 (v 0) (v 1) = v := by
  ext i
  fin_cases i <;> rfl

/-- Construct a point in $\mathbb{R}^3$ from its three coordinates. -/
def coord3 (a b c : ℝ) : Fin 3 → ℝ
  | 0 => a
  | 1 => b
  | 2 => c

@[simp] lemma coord3_zero (a b c : ℝ) : coord3 a b c 0 = a := rfl
@[simp] lemma coord3_one (a b c : ℝ) : coord3 a b c 1 = b := rfl
@[simp] lemma coord3_two (a b c : ℝ) : coord3 a b c 2 = c := rfl

/-- Eta expansion for points in $\mathbb{R}^3$. -/
lemma coord3_eta (u : Fin 3 → ℝ) : coord3 (u 0) (u 1) (u 2) = u := by
  ext i
  fin_cases i <;> rfl

/-- Construct a `Fin 4 → ℝ` vector from four scalar coordinates. -/
def vec4 (a b c d : ℝ) : Fin 4 → ℝ := fun i ↦
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

@[simp] lemma vec4_zero (a b c d : ℝ) : vec4 a b c d 0 = a := rfl
@[simp] lemma vec4_one (a b c d : ℝ) : vec4 a b c d 1 = b := rfl
@[simp] lemma vec4_two (a b c d : ℝ) : vec4 a b c d 2 = c := rfl
@[simp] lemma vec4_three (a b c d : ℝ) : vec4 a b c d 3 = d := rfl

/-! ### Coordinate partial derivatives on `Fin n → ℝ` -/

/-- The `i`-th coordinate partial derivative $\partial_i f(x) = D f(x)(e_i)$ of a scalar function
`f : (Fin n → ℝ) → ℝ`. -/
noncomputable def pderiv {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ) : (Fin n → ℝ) → ℝ :=
  fun x ↦ fderiv ℝ f x (Pi.single i 1)

/-- Definitional unfolding of `pderiv`. -/
lemma pderiv_def {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ) :
    pderiv i f = fun x ↦ fderiv ℝ f x (Pi.single i 1) := rfl

/-- Pointwise evaluation of `pderiv`. -/
lemma pderiv_apply {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    pderiv i f x = fderiv ℝ f x (Pi.single i 1) := rfl

/-- Partial derivative with respect to $y$ (coordinate `0 : Fin 4`). -/
noncomputable def pderivY (f : (Fin 4 → ℝ) → ℝ) : (Fin 4 → ℝ) → ℝ := pderiv 0 f

/-- Partial derivative with respect to $z$ (coordinate `1 : Fin 4`). -/
noncomputable def pderivZ (f : (Fin 4 → ℝ) → ℝ) : (Fin 4 → ℝ) → ℝ := pderiv 1 f

/-- Partial derivative with respect to $\bar{y}$ (coordinate `2 : Fin 4`). -/
noncomputable def pderivYBar (f : (Fin 4 → ℝ) → ℝ) : (Fin 4 → ℝ) → ℝ := pderiv 2 f

/-- Partial derivative with respect to $\bar{z}$ (coordinate `3 : Fin 4`). -/
noncomputable def pderivZBar (f : (Fin 4 → ℝ) → ℝ) : (Fin 4 → ℝ) → ℝ := pderiv 3 f

@[simp] lemma pderivY_eq (f : (Fin 4 → ℝ) → ℝ) : pderivY f = pderiv 0 f := rfl
@[simp] lemma pderivZ_eq (f : (Fin 4 → ℝ) → ℝ) : pderivZ f = pderiv 1 f := rfl
@[simp] lemma pderivYBar_eq (f : (Fin 4 → ℝ) → ℝ) : pderivYBar f = pderiv 2 f := rfl
@[simp] lemma pderivZBar_eq (f : (Fin 4 → ℝ) → ℝ) : pderivZBar f = pderiv 3 f := rfl

/-! ### Congruence and basic algebraic rules -/

/-- Partial derivatives agree when functions agree on a neighborhood of `x`. -/
lemma pderiv_congr_of_eventuallyEq {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (h : f =ᶠ[𝓝 x] g) (i : Fin n) : pderiv i f x = pderiv i g x := by
  simp only [pderiv_apply, h.fderiv_eq]

/-- Partial derivatives agree on an open set `U` when functions agree pointwise on `U`. -/
lemma pderiv_congr_on {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (h : ∀ y ∈ U, f y = g y) {x : Fin n → ℝ} (hx : x ∈ U) (i : Fin n) :
    pderiv i f x = pderiv i g x :=
  pderiv_congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) h) i

/-- The partial derivative of a constant function is zero. -/
@[simp]
lemma pderiv_const {n : ℕ} (c : ℝ) (i : Fin n) (x : Fin n → ℝ) :
    pderiv i (fun _ ↦ c) x = 0 := by
  simp [pderiv_apply]

/-- The `i`-th partial derivative of the `j`-th coordinate projection is Kronecker delta
`δ_{ji}`. -/
@[simp]
lemma pderiv_proj {n : ℕ} (j i : Fin n) (x : Fin n → ℝ) :
    pderiv i (fun y : Fin n → ℝ ↦ y j) x = if j = i then 1 else 0 := by
  have hd : HasFDerivAt (fun y : Fin n → ℝ ↦ y j)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) x :=
    hasFDerivAt_apply j x
  simp [pderiv_apply, hd.fderiv, Pi.single_apply]

/-- Partial derivative of the sum of two differentiable functions. -/
lemma pderiv_add {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin n) :
    pderiv i (fun y ↦ f y + g y) x = pderiv i f x + pderiv i g x := by
  change fderiv ℝ (f + g) x (Pi.single i 1) = _
  simp [pderiv_apply, fderiv_add hf hg]

/-- Partial derivative of the difference of two differentiable functions. -/
lemma pderiv_sub {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin n) :
    pderiv i (fun y ↦ f y - g y) x = pderiv i f x - pderiv i g x := by
  change fderiv ℝ (f - g) x (Pi.single i 1) = _
  simp [pderiv_apply, fderiv_sub hf hg]

/-- Partial derivative of the negation of a function. -/
lemma pderiv_neg {n : ℕ} (f : (Fin n → ℝ) → ℝ) (i : Fin n) (x : Fin n → ℝ) :
    pderiv i (fun y ↦ -f y) x = -pderiv i f x := by
  change fderiv ℝ (-f) x (Pi.single i 1) = _
  simp [pderiv_apply, fderiv_neg]

/-- Partial derivative of a constant scalar multiple. -/
lemma pderiv_const_mul {n : ℕ} (c : ℝ) {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (i : Fin n) :
    pderiv i (fun y ↦ c * f y) x = c * pderiv i f x := by
  change fderiv ℝ (fun y ↦ c • f y) x (Pi.single i 1) = _
  simp [pderiv_apply, fderiv_const_mul hf]

/-- Partial derivative of a right scalar multiple. -/
lemma pderiv_mul_const {n : ℕ} (c : ℝ) {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (i : Fin n) :
    pderiv i (fun y ↦ f y * c) x = pderiv i f x * c := by
  simpa [mul_comm] using pderiv_const_mul c hf i

/-- Leibniz product rule for partial derivatives. -/
lemma pderiv_mul {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin n) :
    pderiv i (fun y ↦ f y * g y) x = f x * pderiv i g x + pderiv i f x * g x := by
  change fderiv ℝ (f * g) x (Pi.single i 1) = _
  rw [pderiv_apply, pderiv_apply, fderiv_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- Partial derivative of the square of a differentiable function. -/
lemma pderiv_sq {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (i : Fin n) :
    pderiv i (fun y ↦ f y ^ 2) x = 2 * f x * pderiv i f x := by
  have heq : (fun y ↦ f y ^ 2) = (fun y ↦ f y * f y) := funext fun y ↦ sq (f y)
  rw [heq, pderiv_mul hf hf]
  ring

/-- Partial derivative of the reciprocal of a nonvanishing differentiable function. -/
lemma pderiv_inv {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hx : f x ≠ 0) (i : Fin n) :
    pderiv i (fun y ↦ (f y)⁻¹) x = -(f x ^ 2)⁻¹ * pderiv i f x := by
  have hd : HasFDerivAt (fun y ↦ (f y)⁻¹) (-(f x ^ 2)⁻¹ • fderiv ℝ f x) x :=
    (hasDerivAt_inv hx).comp_hasFDerivAt x hf.hasFDerivAt
  rw [pderiv_apply, hd.fderiv, smul_apply, smul_eq_mul, pderiv_apply]

/-- Quotient rule for partial derivatives. -/
lemma pderiv_div {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hx : g x ≠ 0) (i : Fin n) :
    pderiv i (fun y ↦ f y / g y) x =
      (pderiv i f x * g x - f x * pderiv i g x) / (g x ^ 2) := by
  have heq : (fun y ↦ f y / g y) = (fun y ↦ f y * (g y)⁻¹) := funext fun y ↦ div_eq_mul_inv _ _
  have hginv : DifferentiableAt ℝ (fun y ↦ (g y)⁻¹) x := hg.inv hx
  rw [heq, pderiv_mul hf hginv, pderiv_inv hg hx]
  field_simp [hx]
  ring

/-! ### Elementary transcendental partial derivative rules -/

/-- Partial derivative of `Real.exp (f y)`. -/
lemma pderiv_exp {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (i : Fin n) :
    pderiv i (fun y ↦ Real.exp (f y)) x = Real.exp (f x) * pderiv i f x := by
  simp [pderiv_apply, fderiv_exp hf]

/-- Partial derivative of `Real.log (f y)` at a nonvanishing point. -/
lemma pderiv_log {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hx : f x ≠ 0) (i : Fin n) :
    pderiv i (fun y ↦ Real.log (f y)) x = pderiv i f x / f x := by
  have hd : HasFDerivAt (fun y ↦ Real.log (f y)) ((f x)⁻¹ • fderiv ℝ f x) x :=
    hf.hasFDerivAt.log hx
  simp [pderiv_apply, hd.fderiv, div_eq_inv_mul]

/-- Partial derivative of `Real.sqrt (f y)` at a nonvanishing point. -/
lemma pderiv_sqrt {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hx : f x ≠ 0) (i : Fin n) :
    pderiv i (fun y ↦ Real.sqrt (f y)) x = pderiv i f x / (2 * Real.sqrt (f x)) := by
  simp [pderiv_apply, fderiv_sqrt hf hx, div_eq_inv_mul]

/-- Partial derivative of `(f y) ^ p` for a real exponent `p` at a positive point. -/
lemma pderiv_rpow_const {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (p : ℝ)
    (hf : DifferentiableAt ℝ f x) (hx : 0 < f x) (i : Fin n) :
    pderiv i (fun y ↦ f y ^ p) x = p * f x ^ (p - 1) * pderiv i f x := by
  have hd : HasFDerivAt (fun y ↦ f y ^ p) ((p * f x ^ (p - 1)) • fderiv ℝ f x) x :=
    (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).comp_hasFDerivAt x hf.hasFDerivAt
  rw [pderiv_apply, hd.fderiv, smul_apply, smul_eq_mul, pderiv_apply]

/-! ### Chain rules in coordinate form -/

/-- General multivariable chain rule for `pderiv i (F ∘ g) x`. -/
lemma pderiv_comp {m n : ℕ} {F : (Fin n → ℝ) → ℝ} {g : (Fin m → ℝ) → (Fin n → ℝ)}
    {x : Fin m → ℝ} (hF : DifferentiableAt ℝ F (g x))
    (hg : ∀ j, DifferentiableAt ℝ (fun y ↦ g y j) x) (i : Fin m) :
    pderiv i (fun y ↦ F (g y)) x =
      ∑ j : Fin n, pderiv j F (g x) * pderiv i (fun y ↦ g y j) x := by
  have hgd : DifferentiableAt ℝ g x := differentiableAt_pi.mpr hg
  have hcomp : fderiv ℝ (F ∘ g) x = (fderiv ℝ F (g x)).comp (fderiv ℝ g x) :=
    fderiv_comp x hF hgd
  have hv : fderiv ℝ g x (Pi.single i 1) =
      ∑ j : Fin n, pderiv i (fun y ↦ g y j) x • Pi.single j 1 := by
    ext k
    have hk : fderiv ℝ (fun y ↦ g y k) x =
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).comp (fderiv ℝ g x) := by
      have hp : HasFDerivAt (fun z : Fin n → ℝ ↦ z k)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k) (g x) :=
        hasFDerivAt_apply k (g x)
      exact (hp.comp x hgd.hasFDerivAt).fderiv
    simp [pderiv_apply, hk, Pi.single_apply]
  change fderiv ℝ (F ∘ g) x (Pi.single i 1) = _
  rw [hcomp, ContinuousLinearMap.comp_apply, hv, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm, ← pderiv_apply]

/-- Chain rule specialized to a 4-variable outer function `F : (Fin 4 → ℝ) → ℝ`. -/
lemma pderiv_comp_four {m : ℕ} {F : (Fin 4 → ℝ) → ℝ} {g : (Fin m → ℝ) → (Fin 4 → ℝ)}
    {x : Fin m → ℝ} (hF : DifferentiableAt ℝ F (g x))
    (hg : ∀ j, DifferentiableAt ℝ (fun y ↦ g y j) x) (i : Fin m) :
    pderiv i (fun y ↦ F (g y)) x =
      pderiv 0 F (g x) * pderiv i (fun y ↦ g y 0) x +
      pderiv 1 F (g x) * pderiv i (fun y ↦ g y 1) x +
      pderiv 2 F (g x) * pderiv i (fun y ↦ g y 2) x +
      pderiv 3 F (g x) * pderiv i (fun y ↦ g y 3) x := by
  rw [pderiv_comp hF hg i, Fin.sum_univ_four]

/-- Chain rule specialized to a 3-variable outer function `F : (Fin 3 → ℝ) → ℝ`. -/
lemma pderiv_comp_three {m : ℕ} {F : (Fin 3 → ℝ) → ℝ} {g : (Fin m → ℝ) → (Fin 3 → ℝ)}
    {x : Fin m → ℝ} (hF : DifferentiableAt ℝ F (g x))
    (hg : ∀ j, DifferentiableAt ℝ (fun y ↦ g y j) x) (i : Fin m) :
    pderiv i (fun y ↦ F (g y)) x =
      pderiv 0 F (g x) * pderiv i (fun y ↦ g y 0) x +
      pderiv 1 F (g x) * pderiv i (fun y ↦ g y 1) x +
      pderiv 2 F (g x) * pderiv i (fun y ↦ g y 2) x := by
  rw [pderiv_comp hF hg i, Fin.sum_univ_three]

/-- Chain rule specialized to a 2-variable outer function `F : (Fin 2 → ℝ) → ℝ`. -/
lemma pderiv_comp_two {m : ℕ} {F : (Fin 2 → ℝ) → ℝ} {g : (Fin m → ℝ) → (Fin 2 → ℝ)}
    {x : Fin m → ℝ} (hF : DifferentiableAt ℝ F (g x))
    (hg : ∀ j, DifferentiableAt ℝ (fun y ↦ g y j) x) (i : Fin m) :
    pderiv i (fun y ↦ F (g y)) x =
      pderiv 0 F (g x) * pderiv i (fun y ↦ g y 0) x +
      pderiv 1 F (g x) * pderiv i (fun y ↦ g y 1) x := by
  rw [pderiv_comp hF hg i, Fin.sum_univ_two]

/-- Chain rule for a scalar outer function `F : ℝ → ℝ` composed with `g : (Fin m → ℝ) → ℝ`. -/
lemma pderiv_comp_one {m : ℕ} {F : ℝ → ℝ} {g : (Fin m → ℝ) → ℝ} {x : Fin m → ℝ}
    (hF : DifferentiableAt ℝ F (g x)) (hg : DifferentiableAt ℝ g x) (i : Fin m) :
    pderiv i (fun y ↦ F (g y)) x = deriv F (g x) * pderiv i g x := by
  have hd : HasFDerivAt (fun y ↦ F (g y)) (deriv F (g x) • fderiv ℝ g x) x :=
    hF.hasDerivAt.comp_hasFDerivAt x hg.hasFDerivAt
  simp [pderiv_apply, hd.fderiv]

/-! ### Smoothness propagation and Schwarz symmetry of mixed partials -/

/-- A $C^k$ function ($1 \le k$) on an open set `U` is differentiable at every point of `U`. -/
lemma differentiableAt_of_contDiffOn_open {n : ℕ} {k : ℕ∞ω} {f : (Fin n → ℝ) → ℝ}
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) (hk : 1 ≤ k) (hf : ContDiffOn ℝ k f U)
    {x : Fin n → ℝ} (hx : x ∈ U) : DifferentiableAt ℝ f x :=
  (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (ne_of_gt (lt_of_lt_of_le zero_lt_one hk))

/-- If `f` is $C^{k+1}$ on an open set `U`, then `pderiv i f` is $C^k$ on `U`. -/
lemma contDiffOn_pderiv_of_open {n : ℕ} {k : ℕ} {f : (Fin n → ℝ) → ℝ}
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) (hf : ContDiffOn ℝ (k + 1) f U) (i : Fin n) :
    ContDiffOn ℝ k (pderiv i f) U := by
  have hfd : ContDiffOn ℝ k (fderiv ℝ f) U := hf.fderiv_of_isOpen hU le_rfl
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).contDiff.comp_contDiffOn hfd

/-- If `f` is $C^2$ on an open set `U`, then `pderiv i f` is differentiable at every `x ∈ U`. -/
lemma differentiableAt_pderiv_of_contDiffOn_open {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    {x : Fin n → ℝ} (hx : x ∈ U) (i : Fin n) :
    DifferentiableAt ℝ (pderiv i f) x := by
  have h1 : ContDiffOn ℝ 1 (pderiv i f) U := by
    have hf' : ContDiffOn ℝ ((1 : ℕ) + 1) f U := by
      convert hf using 2
      norm_num
    exact contDiffOn_pderiv_of_open hU hf' i
  exact differentiableAt_of_contDiffOn_open hU le_rfl h1 hx

/-- Schwarz's theorem: second mixed partial derivatives commute at a $C^2$ point. -/
lemma pderiv_comm_at {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (i j : Fin n) :
    pderiv i (pderiv j f) x = pderiv j (pderiv i f) x := by
  have key (k l : Fin n) :
      pderiv k (pderiv l f) x = fderiv ℝ (fderiv ℝ f) x (Pi.single k 1) (Pi.single l 1) := by
    have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hf.fderiv_right le_rfl).differentiableAt one_ne_zero
    rw [pderiv_apply, pderiv_def l f, fderiv_clm_apply hfd (differentiableAt_const _)]
    simp
  rw [key i j, key j i]
  exact hf.isSymmSndFDerivAt (by simp) _ _

/-- Schwarz's theorem on an open set `U` for $C^2$ functions. -/
lemma pderiv_comm_on {n : ℕ} {f : (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) {x : Fin n → ℝ} (hx : x ∈ U) (i j : Fin n) :
    pderiv i (pderiv j f) x = pderiv j (pderiv i f) x :=
  pderiv_comm_at (hf.contDiffAt (hU.mem_nhds hx)) i j

/-- Third mixed partial derivatives of a $C^3$ function on an open set commute under adjacent
transpositions. -/
lemma pderiv_comm_three_left_on {n : ℕ} {f : (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 3 f U) {x : Fin n → ℝ} (hx : x ∈ U) (i j k : Fin n) :
    pderiv i (pderiv j (pderiv k f)) x = pderiv j (pderiv i (pderiv k f)) x := by
  have hk : ContDiffOn ℝ 2 (pderiv k f) U := by
    have hf' : ContDiffOn ℝ ((2 : ℕ) + 1) f U := by
      convert hf using 2
      norm_num
    exact contDiffOn_pderiv_of_open hU hf' k
  exact pderiv_comm_on hU hk hx i j

/-- Third mixed partial derivatives of a $C^3$ function on an open set commute under inner
transpositions. -/
lemma pderiv_comm_three_right_on {n : ℕ} {f : (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 3 f U) {x : Fin n → ℝ} (hx : x ∈ U) (i j k : Fin n) :
    pderiv i (pderiv j (pderiv k f)) x = pderiv i (pderiv k (pderiv j f)) x := by
  have hf2 : ContDiffOn ℝ 2 f U := hf.of_le (by norm_num)
  exact pderiv_congr_on hU (fun y hy ↦ pderiv_comm_on hU hf2 hy j k) hx i

/-- Partial derivative of `f y + c` for a constant `c`. -/
lemma pderiv_add_const {n : ℕ} (c : ℝ) {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (i : Fin n) :
    pderiv i (fun y ↦ f y + c) x = pderiv i f x := by
  rw [pderiv_add hf (differentiableAt_const c) i, pderiv_const, add_zero]

/-- Partial derivative of `f y - c` for a constant `c`. -/
lemma pderiv_sub_const {n : ℕ} (c : ℝ) {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (i : Fin n) :
    pderiv i (fun y ↦ f y - c) x = pderiv i f x := by
  rw [pderiv_sub hf (differentiableAt_const c) i, pderiv_const, sub_zero]

/-- Partial derivative of `c - f y` for a constant `c`. -/
lemma pderiv_const_sub {n : ℕ} (c : ℝ) {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (i : Fin n) :
    pderiv i (fun y ↦ c - f y) x = -pderiv i f x := by
  rw [pderiv_sub (differentiableAt_const c) hf i, pderiv_const, zero_sub]

/-- A $C^2$ function on an open set is differentiable at every point of the set. -/
lemma differentiableAt_of_contDiffOn_two {n : ℕ} {f : (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) {x : Fin n → ℝ} (hx : x ∈ U) :
    DifferentiableAt ℝ f x :=
  differentiableAt_of_contDiffOn_open hU (by norm_num) hf hx

/-- A $C^3$ function on an open set is differentiable at every point of the set. -/
lemma differentiableAt_of_contDiffOn_three {n : ℕ} {f : (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 3 f U) {x : Fin n → ℝ} (hx : x ∈ U) :
    DifferentiableAt ℝ f x :=
  differentiableAt_of_contDiffOn_open hU (by norm_num) hf hx

/-- A $C^3$ function on an open set has differentiable first partial derivatives. -/
lemma differentiableAt_pderiv_of_contDiffOn_three {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) (hf : ContDiffOn ℝ 3 f U) {x : Fin n → ℝ}
    (hx : x ∈ U) (i : Fin n) : DifferentiableAt ℝ (pderiv i f) x :=
  differentiableAt_pderiv_of_contDiffOn_open hU (hf.of_le (by norm_num)) hx i

/-- A $C^3$ function on an open set has differentiable second partial derivatives. -/
lemma differentiableAt_pderiv_pderiv_of_contDiffOn_three {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) (hf : ContDiffOn ℝ 3 f U) {x : Fin n → ℝ}
    (hx : x ∈ U) (i j : Fin n) : DifferentiableAt ℝ (pderiv i (pderiv j f)) x := by
  have hj : ContDiffOn ℝ 2 (pderiv j f) U := by
    have hf' : ContDiffOn ℝ ((2 : ℕ) + 1) f U := by
      convert hf using 2
      norm_num
    exact contDiffOn_pderiv_of_open hU hf' j
  exact differentiableAt_pderiv_of_contDiffOn_open hU hj hx i

end Papers.arxiv_0903_4440
