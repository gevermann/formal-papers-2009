module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre J. Chorin, Xuemin Tu,
   "Non-Bayesian particle filters", arXiv:0905.2181v1, https://arxiv.org/abs/0905.2181. Original
   paper copyright (c) 2009 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_0905_2181.StateSpaceAndGaussianFusion

/-!
# Balanced Implicit Discretization and Dyadic Chainless Path Sampling

This module formalizes the balanced implicit discretization, dyadic interpolatory (chainless)
bridge path construction, and exact Gaussian path-density factorization for scalar stochastic
differential equations from Section 2 of Chorin and Tu, *"Non-Bayesian particle filters"*
(`arXiv:0905.2181v1`, `CT09regular.tex`), in Lean with standard
axioms.

## Main declarations

* `Papers.«arxiv-0905.2181».balancedImplicitStep`,
  `Papers.«arxiv-0905.2181».balancedImplicitDrift`,
  `Papers.«arxiv-0905.2181».balancedImplicitVar`,
  `Papers.«arxiv-0905.2181».balancedImplicitAction`,
  `Papers.«arxiv-0905.2181».balancedImplicitAction_eq`,
  `Papers.«arxiv-0905.2181».balancedImplicitVar_pos`,
  `Papers.«arxiv-0905.2181».balancedImplicitStep_innovation_sq_div_eq`, and the
  `HasDerivAt`-coupled theorems
  `Papers.«arxiv-0905.2181».balancedImplicitStep_eq_of_hasDerivAt`,
  `Papers.«arxiv-0905.2181».balancedImplicitDrift_eq_of_hasDerivAt`,
  `Papers.«arxiv-0905.2181».balancedImplicitVar_eq_of_hasDerivAt`,
  `Papers.«arxiv-0905.2181».balancedImplicitVar_pos_of_hasDerivAt`,
  `Papers.«arxiv-0905.2181».balancedImplicitAction_eq_of_hasDerivAt`, and
  `Papers.«arxiv-0905.2181».balancedImplicitStep_innovation_sq_div_eq_of_hasDerivAt`:
  balanced implicit discretization of scalar diffusions with spatial derivative `deriv`,
  effective conditional increment mean and variance, and quadratic action equivalence.
* `Papers.«arxiv-0905.2181».DyadicTree`,
  `Papers.«arxiv-0905.2181».dyadicTreeEquiv`,
  `Papers.«arxiv-0905.2181».dyadicTreeSumSq`, and
  `Papers.«arxiv-0905.2181».dyadicTreeSumSq_eq_sum`: binary tree representation of $2^k - 1$
  standard normal innovation draws, its explicit equivalence with `Fin (2 ^ k - 1) → ℝ`, and
  sum-of-squares conservation.
* `Papers.«arxiv-0905.2181».dyadicInterpolatePath`,
  `Papers.«arxiv-0905.2181».chainlessPath`,
  `Papers.«arxiv-0905.2181».chainlessPath_zero`,
  `Papers.«arxiv-0905.2181».chainlessPath_last`,
  `Papers.«arxiv-0905.2181».chainlessPath_action_eq`,
  `Papers.«arxiv-0905.2181».chainlessPath_exp_eq`,
  `Papers.«arxiv-0905.2181».chainlessPath_exp_const_var`,
  `Papers.«arxiv-0905.2181».dyadicJacobianProduct`,
  `Papers.«arxiv-0905.2181».dyadicJacobianProduct_eq`, and
  `Papers.«arxiv-0905.2181».chainlessPath_pdf_eq`: recursive dyadic bridge construction, exact
  variable-variance quadratic action telescoping, exponential path-weight identity, Jacobian
  product telescoping, and normalized Gaussian density factorization.

## Source correspondence

* `CT09regular.tex` (compiled text before `\end{document}`,
  Section 2, lines 107–190 and 206–215):
  - Lines 111–141: `balancedImplicitStep`, `balancedImplicitDrift`, `balancedImplicitVar`,
    `balancedImplicitAction`, `balancedImplicitAction_eq`, `balancedImplicitVar_pos`,
    `balancedImplicitStep_innovation_sq_div_eq`, and their `_of_hasDerivAt` derivative-coupled
    counterparts.
  - Lines 144–190 and 206–215: `DyadicTree`, `dyadicTreeEquiv`, `dyadicTreeSumSq`,
    `dyadicInterpolatePath`, `chainlessPath`, `chainlessPath_action_eq`,
    `chainlessPath_exp_eq`, `chainlessPath_exp_const_var`, `dyadicJacobianProduct`,
    `dyadicJacobianProduct_eq`, and `chainlessPath_pdf_eq`.
  - Throughout Section 2, increment means and variances $(a_n, \sigma_n)_{n=0}^{2^k - 1}$ are
    indexed consistently over `Fin (2 ^ k)` with explicit time argument $n \delta$.
-/

@[expose] public section

open ProbabilityTheory Real Finset
open scoped NNReal

namespace Papers.arxiv_0905_2181

/-! ### 1. Balanced Implicit Discretization of Scalar SDEs -/

/-- One step of the balanced implicit discretization for a scalar diffusion
$dx = f(x, t)\,dt + \sqrt{\sigma}\,dw$ at grid time $t^n = n \delta$:
$x^{n+1} = x^n + f(x^n, t^n)\delta + (x^{n+1} - x^n) f'(x^n, t^n)\delta + W^{n+1}$ with
$f'(x^n, t^n) = \partial_x f(x^n, t^n)$. -/
noncomputable def balancedImplicitStep (f : ℝ → ℝ → ℝ) (δ : ℝ) (n : ℕ)
    (xPrev xNext w : ℝ) : ℝ :=
  xPrev + f xPrev (n * δ) * δ +
    (xNext - xPrev) * deriv (fun z ↦ f z (n * δ)) xPrev * δ + w

/-- Definitional unfolding of `balancedImplicitStep`. -/
lemma balancedImplicitStep_def (f : ℝ → ℝ → ℝ) (δ : ℝ) (n : ℕ) (xPrev xNext w : ℝ) :
    balancedImplicitStep f δ n xPrev xNext w =
      xPrev + f xPrev (n * δ) * δ +
        (xNext - xPrev) * deriv (fun z ↦ f z (n * δ)) xPrev * δ + w := rfl

/-- Evaluation of `balancedImplicitStep`. -/
@[simp, grind =]
lemma balancedImplicitStep_apply (f : ℝ → ℝ → ℝ) (δ : ℝ) (n : ℕ) (xPrev xNext w : ℝ) :
    balancedImplicitStep f δ n xPrev xNext w =
      xPrev + f xPrev (n * δ) * δ +
        (xNext - xPrev) * deriv (fun z ↦ f z (n * δ)) xPrev * δ + w := rfl

/-- Effective conditional increment mean
$a_n(x^n) = \frac{f(x^n, n\delta)\delta}{1 - \delta f'(x^n, n\delta)}$ of the balanced implicit
discretization, where $f'(x^n, n\delta) = \partial_x f(x^n, n\delta)$. -/
noncomputable def balancedImplicitDrift (f : ℝ → ℝ → ℝ) (δ : ℝ) (n : ℕ) (xPrev : ℝ) : ℝ :=
  (f xPrev (n * δ) * δ) / (1 - δ * deriv (fun z ↦ f z (n * δ)) xPrev)

/-- Definitional unfolding of `balancedImplicitDrift`. -/
lemma balancedImplicitDrift_def (f : ℝ → ℝ → ℝ) (δ : ℝ) (n : ℕ) (xPrev : ℝ) :
    balancedImplicitDrift f δ n xPrev =
      (f xPrev (n * δ) * δ) / (1 - δ * deriv (fun z ↦ f z (n * δ)) xPrev) := rfl

/-- Evaluation of `balancedImplicitDrift`. -/
@[simp, grind =]
lemma balancedImplicitDrift_apply (f : ℝ → ℝ → ℝ) (δ : ℝ) (n : ℕ) (xPrev : ℝ) :
    balancedImplicitDrift f δ n xPrev =
      (f xPrev (n * δ) * δ) / (1 - δ * deriv (fun z ↦ f z (n * δ)) xPrev) := rfl

/-- Effective conditional increment variance
$\sigma_n(x^n) = \frac{\sigma \delta}{(1 - \delta f'(x^n, n\delta))^2}$ of the balanced
implicit discretization, where $f'(x^n, n\delta) = \partial_x f(x^n, n\delta)$. -/
noncomputable def balancedImplicitVar (f : ℝ → ℝ → ℝ) (σ δ : ℝ) (n : ℕ) (xPrev : ℝ) : ℝ :=
  (σ * δ) / (1 - δ * deriv (fun z ↦ f z (n * δ)) xPrev) ^ 2

/-- Definitional unfolding of `balancedImplicitVar`. -/
lemma balancedImplicitVar_def (f : ℝ → ℝ → ℝ) (σ δ : ℝ) (n : ℕ) (xPrev : ℝ) :
    balancedImplicitVar f σ δ n xPrev =
      (σ * δ) / (1 - δ * deriv (fun z ↦ f z (n * δ)) xPrev) ^ 2 := rfl

/-- Evaluation of `balancedImplicitVar`. -/
@[simp, grind =]
lemma balancedImplicitVar_apply (f : ℝ → ℝ → ℝ) (σ δ : ℝ) (n : ℕ) (xPrev : ℝ) :
    balancedImplicitVar f σ δ n xPrev =
      (σ * δ) / (1 - δ * deriv (fun z ↦ f z (n * δ)) xPrev) ^ 2 := rfl

/-- Single-step quadratic action
$V_n(x^n, x^{n+1}) = \frac{((1 - \delta f'(x^n, n\delta))(x^{n+1} - x^n) -
f(x^n, n\delta)\delta)^2}{2\sigma\delta}$ of the balanced implicit discretization, where
$f'(x^n, n\delta) = \partial_x f(x^n, n\delta)$. -/
noncomputable def balancedImplicitAction (f : ℝ → ℝ → ℝ) (σ δ : ℝ) (n : ℕ)
    (xPrev xNext : ℝ) : ℝ :=
  ((1 - δ * deriv (fun z ↦ f z (n * δ)) xPrev) * (xNext - xPrev) - f xPrev (n * δ) * δ) ^ 2 /
    (2 * σ * δ)

/-- Definitional unfolding of `balancedImplicitAction`. -/
lemma balancedImplicitAction_def (f : ℝ → ℝ → ℝ) (σ δ : ℝ) (n : ℕ) (xPrev xNext : ℝ) :
    balancedImplicitAction f σ δ n xPrev xNext =
      ((1 - δ * deriv (fun z ↦ f z (n * δ)) xPrev) * (xNext - xPrev) -
        f xPrev (n * δ) * δ) ^ 2 / (2 * σ * δ) := rfl

/-- Evaluation of `balancedImplicitAction`. -/
@[simp, grind =]
lemma balancedImplicitAction_apply (f : ℝ → ℝ → ℝ) (σ δ : ℝ) (n : ℕ) (xPrev xNext : ℝ) :
    balancedImplicitAction f σ δ n xPrev xNext =
      ((1 - δ * deriv (fun z ↦ f z (n * δ)) xPrev) * (xNext - xPrev) -
        f xPrev (n * δ) * δ) ^ 2 / (2 * σ * δ) := rfl

/-- Equivalence between the implicit residual form and the conditional Gaussian increment form
of the balanced implicit step action whenever $1 - \delta f'(x^n, n\delta) \ne 0$,
$\sigma \ne 0$, and $\delta \ne 0$. -/
theorem balancedImplicitAction_eq (f : ℝ → ℝ → ℝ) (σ δ : ℝ) (n : ℕ)
    (xPrev xNext : ℝ) (h1 : 1 - δ * deriv (fun z ↦ f z (n * δ)) xPrev ≠ 0)
    (hσ : σ ≠ 0) (hδ : δ ≠ 0) :
    balancedImplicitAction f σ δ n xPrev xNext =
      (xNext - xPrev - balancedImplicitDrift f δ n xPrev) ^ 2 /
        (2 * balancedImplicitVar f σ δ n xPrev) := by
  rw [balancedImplicitAction_apply, balancedImplicitDrift_apply, balancedImplicitVar_apply]
  set u := 1 - δ * deriv (fun z ↦ f z (n * δ)) xPrev
  have hu : u ≠ 0 := h1
  field_simp

/-- Strict positivity of the effective balanced implicit increment variance whenever
$\sigma > 0$, $\delta > 0$, and $1 - \delta f'(x^n, n\delta) \ne 0$. -/
theorem balancedImplicitVar_pos (f : ℝ → ℝ → ℝ) {σ δ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ)
    (n : ℕ) (xPrev : ℝ) (h1 : 1 - δ * deriv (fun z ↦ f z (n * δ)) xPrev ≠ 0) :
    0 < balancedImplicitVar f σ δ n xPrev := by
  rw [balancedImplicitVar_apply]
  positivity

/-- Solving the balanced implicit step equation for the innovation `w` equates the normalized
innovation energy $w^2 / (2 \sigma \delta)$ with `balancedImplicitAction`. -/
theorem balancedImplicitStep_innovation_sq_div_eq (f : ℝ → ℝ → ℝ) (σ δ : ℝ) (n : ℕ)
    (xPrev xNext w : ℝ) (hx : xNext = balancedImplicitStep f δ n xPrev xNext w) :
    w ^ 2 / (2 * σ * δ) = balancedImplicitAction f σ δ n xPrev xNext := by
  rw [balancedImplicitStep_apply] at hx
  rw [balancedImplicitAction_apply]
  have hw :
      w = (1 - δ * deriv (fun z ↦ f z (n * δ)) xPrev) * (xNext - xPrev) -
        f xPrev (n * δ) * δ := by
    linarith
  rw [hw]

/-- Explicit-derivative form of `balancedImplicitStep` when `fx` gives the spatial derivative
of `f` at `(xPrev, n * δ)`. -/
theorem balancedImplicitStep_eq_of_hasDerivAt (f fx : ℝ → ℝ → ℝ) (δ : ℝ) (n : ℕ)
    (xPrev xNext w : ℝ)
    (hfx : HasDerivAt (fun z ↦ f z (n * δ)) (fx xPrev (n * δ)) xPrev) :
    balancedImplicitStep f δ n xPrev xNext w =
      xPrev + f xPrev (n * δ) * δ + (xNext - xPrev) * fx xPrev (n * δ) * δ + w := by
  rw [balancedImplicitStep_apply, hfx.deriv]

/-- Explicit-derivative form of `balancedImplicitDrift` when `fx` gives the spatial derivative
of `f` at `(xPrev, n * δ)`. -/
theorem balancedImplicitDrift_eq_of_hasDerivAt (f fx : ℝ → ℝ → ℝ) (δ : ℝ) (n : ℕ) (xPrev : ℝ)
    (hfx : HasDerivAt (fun z ↦ f z (n * δ)) (fx xPrev (n * δ)) xPrev) :
    balancedImplicitDrift f δ n xPrev =
      (f xPrev (n * δ) * δ) / (1 - δ * fx xPrev (n * δ)) := by
  rw [balancedImplicitDrift_apply, hfx.deriv]

/-- Explicit-derivative form of `balancedImplicitVar` when `fx` gives the spatial derivative
of `f` at `(xPrev, n * δ)`. -/
theorem balancedImplicitVar_eq_of_hasDerivAt (f fx : ℝ → ℝ → ℝ) (σ δ : ℝ) (n : ℕ) (xPrev : ℝ)
    (hfx : HasDerivAt (fun z ↦ f z (n * δ)) (fx xPrev (n * δ)) xPrev) :
    balancedImplicitVar f σ δ n xPrev =
      (σ * δ) / (1 - δ * fx xPrev (n * δ)) ^ 2 := by
  rw [balancedImplicitVar_apply, hfx.deriv]

/-- Strict positivity of `balancedImplicitVar` in terms of an explicit spatial derivative `fx`
satisfying `HasDerivAt (fun z ↦ f z (n * δ)) (fx xPrev (n * δ)) xPrev`. -/
theorem balancedImplicitVar_pos_of_hasDerivAt (f fx : ℝ → ℝ → ℝ) {σ δ : ℝ} (hσ : 0 < σ)
    (hδ : 0 < δ) (n : ℕ) (xPrev : ℝ)
    (hfx : HasDerivAt (fun z ↦ f z (n * δ)) (fx xPrev (n * δ)) xPrev)
    (h1 : 1 - δ * fx xPrev (n * δ) ≠ 0) :
    0 < balancedImplicitVar f σ δ n xPrev := by
  rw [balancedImplicitVar_apply, hfx.deriv]
  positivity

/-- Explicit-derivative form of `balancedImplicitAction` when `fx` gives the spatial derivative
of `f` at `(xPrev, n * δ)`. -/
theorem balancedImplicitAction_eq_of_hasDerivAt (f fx : ℝ → ℝ → ℝ) (σ δ : ℝ) (n : ℕ)
    (xPrev xNext : ℝ)
    (hfx : HasDerivAt (fun z ↦ f z (n * δ)) (fx xPrev (n * δ)) xPrev) :
    balancedImplicitAction f σ δ n xPrev xNext =
      ((1 - δ * fx xPrev (n * δ)) * (xNext - xPrev) - f xPrev (n * δ) * δ) ^ 2 /
        (2 * σ * δ) := by
  rw [balancedImplicitAction_apply, hfx.deriv]

/-- Solving the explicit-derivative balanced implicit step equation for the innovation `w`
equates $w^2 / (2 \sigma \delta)$ with `balancedImplicitAction`. -/
theorem balancedImplicitStep_innovation_sq_div_eq_of_hasDerivAt (f fx : ℝ → ℝ → ℝ)
    (σ δ : ℝ) (n : ℕ) (xPrev xNext w : ℝ)
    (hfx : HasDerivAt (fun z ↦ f z (n * δ)) (fx xPrev (n * δ)) xPrev)
    (hx : xNext = xPrev + f xPrev (n * δ) * δ + (xNext - xPrev) * fx xPrev (n * δ) * δ + w) :
    w ^ 2 / (2 * σ * δ) = balancedImplicitAction f σ δ n xPrev xNext := by
  rw [balancedImplicitAction_apply, hfx.deriv]
  have hw : w = (1 - δ * fx xPrev (n * δ)) * (xNext - xPrev) - f xPrev (n * δ) * δ := by
    linarith
  rw [hw]

/-! ### 2. Dyadic Tree of Standard Normal Draws and Equivalence -/

/-- Binary tree of depth `k` storing `2 ^ k - 1` scalar standard-normal innovation draws at
internal nodes for dyadic bridge interpolation. -/
inductive DyadicTree : ℕ → Type where
  /-- Empty tree at depth `0` (corresponding to `2 ^ 0 - 1 = 0` internal nodes). -/
  | leaf : DyadicTree 0
  /-- Internal node at depth `k + 1` storing root draw `ξ` and left/right depth-`k` subtrees. -/
  | node {k : ℕ} (ξ : ℝ) (left right : DyadicTree k) : DyadicTree (k + 1)

/-- Flattening of a depth-`k` dyadic tree into a vector in `Fin (2 ^ k - 1) → ℝ`. -/
noncomputable def dyadicTreeToVec : {k : ℕ} → DyadicTree k → Fin (2 ^ k - 1) → ℝ
  | 0, .leaf, i => i.elim0
  | k + 1, .node ξ tL tR, i =>
    if h0 : i.val = 0 then ξ
    else if hL : i.val < 2 ^ k then
      dyadicTreeToVec tL ⟨i.val - 1, by omega⟩
    else
      dyadicTreeToVec tR ⟨i.val - 2 ^ k, by
        have hlt : i.val < 2 ^ k + 2 ^ k - 1 := by simpa [Nat.pow_succ, mul_two] using i.isLt
        omega⟩

/-- Definitional equation for `dyadicTreeToVec` at `leaf`. -/
@[simp, grind =]
lemma dyadicTreeToVec_leaf (i : Fin (2 ^ 0 - 1)) :
    dyadicTreeToVec .leaf i = i.elim0 := rfl

/-- Definitional equation for `dyadicTreeToVec` at `node`. -/
@[simp, grind =]
lemma dyadicTreeToVec_node {k : ℕ} (ξ : ℝ) (tL tR : DyadicTree k)
    (i : Fin (2 ^ (k + 1) - 1)) :
    dyadicTreeToVec (.node ξ tL tR) i =
      if h0 : i.val = 0 then ξ
      else if hL : i.val < 2 ^ k then
        dyadicTreeToVec tL ⟨i.val - 1, by omega⟩
      else
        dyadicTreeToVec tR ⟨i.val - 2 ^ k, by
          have hlt : i.val < 2 ^ k + 2 ^ k - 1 := by
            simpa [Nat.pow_succ, mul_two] using i.isLt
          omega⟩ := rfl

/-- Reconstruction of a depth-`k` dyadic tree from a flat vector in `Fin (2 ^ k - 1) → ℝ`. -/
def dyadicTreeOfVec : (k : ℕ) → (Fin (2 ^ k - 1) → ℝ) → DyadicTree k
  | 0, _ => .leaf
  | k + 1, v =>
    .node (v ⟨0, by have := Nat.one_le_two_pow (n := k); omega⟩)
      (dyadicTreeOfVec k fun j ↦ v ⟨j.val + 1, by have := Nat.one_le_two_pow (n := k); omega⟩)
      (dyadicTreeOfVec k fun j ↦
        v ⟨j.val + 2 ^ k, by have := Nat.one_le_two_pow (n := k); rw [Nat.pow_succ]; omega⟩)

/-- Definitional equation for `dyadicTreeOfVec` at `0`. -/
@[simp, grind =]
lemma dyadicTreeOfVec_zero (v : Fin (2 ^ 0 - 1) → ℝ) : dyadicTreeOfVec 0 v = .leaf := rfl

/-- Definitional equation for `dyadicTreeOfVec` at `k + 1`. -/
@[simp, grind =]
lemma dyadicTreeOfVec_succ (k : ℕ) (v : Fin (2 ^ (k + 1) - 1) → ℝ) :
    dyadicTreeOfVec (k + 1) v =
      .node (v ⟨0, by have := Nat.one_le_two_pow (n := k); omega⟩)
        (dyadicTreeOfVec k fun j ↦ v ⟨j.val + 1, by have := Nat.one_le_two_pow (n := k); omega⟩)
        (dyadicTreeOfVec k fun j ↦
          v ⟨j.val + 2 ^ k, by have := Nat.one_le_two_pow (n := k); rw [Nat.pow_succ]; omega⟩) :=
  rfl

private lemma dyadicTreeOfVec_dyadicTreeToVec :
    ∀ {k : ℕ} (t : DyadicTree k), dyadicTreeOfVec k (dyadicTreeToVec t) = t
  | 0, .leaf => rfl
  | k + 1, .node ξ tL tR => by
    simp only [dyadicTreeOfVec_succ]
    have hroot :
        dyadicTreeToVec (.node ξ tL tR)
          ⟨0, by have := Nat.one_le_two_pow (n := k); omega⟩ = ξ := by
      simp [dyadicTreeToVec_node]
    have hL :
        (fun j : Fin (2 ^ k - 1) ↦
          dyadicTreeToVec (.node ξ tL tR)
            ⟨j.val + 1, by have := Nat.one_le_two_pow (n := k); omega⟩) =
          dyadicTreeToVec tL := by
      ext j
      have hj : j.val + 1 < 2 ^ k := by omega
      simp [dyadicTreeToVec_node, hj]
    have hR :
        (fun j : Fin (2 ^ k - 1) ↦
          dyadicTreeToVec (.node ξ tL tR)
            ⟨j.val + 2 ^ k, by
              have := Nat.one_le_two_pow (n := k); rw [Nat.pow_succ]; omega⟩) =
          dyadicTreeToVec tR := by
      ext j
      have hnot : ¬ (j.val + 2 ^ k < 2 ^ k) := by omega
      simp [dyadicTreeToVec_node, hnot]
    rw [hroot, hL, hR, dyadicTreeOfVec_dyadicTreeToVec tL, dyadicTreeOfVec_dyadicTreeToVec tR]

private lemma dyadicTreeToVec_dyadicTreeOfVec :
    ∀ (k : ℕ) (v : Fin (2 ^ k - 1) → ℝ), dyadicTreeToVec (dyadicTreeOfVec k v) = v
  | 0, v => by
    ext i
    exact i.elim0
  | k + 1, v => by
    ext i
    rw [dyadicTreeOfVec_succ, dyadicTreeToVec_node]
    split_ifs with h0 hL
    · congr 1
      exact Fin.ext h0.symm
    · rw [dyadicTreeToVec_dyadicTreeOfVec k]
      congr 1
      exact Fin.ext (by simp; omega)
    · rw [dyadicTreeToVec_dyadicTreeOfVec k]
      congr 1
      exact Fin.ext (by simp; omega)

/-- Explicit equivalence between depth-`k` dyadic trees of standard normal draws and flat vectors
in `Fin (2 ^ k - 1) → ℝ`. -/
noncomputable def dyadicTreeEquiv (k : ℕ) : DyadicTree k ≃ (Fin (2 ^ k - 1) → ℝ) where
  toFun := dyadicTreeToVec
  invFun := dyadicTreeOfVec k
  left_inv := by exact dyadicTreeOfVec_dyadicTreeToVec
  right_inv := by exact dyadicTreeToVec_dyadicTreeOfVec k

/-- Definitional unfolding of `dyadicTreeEquiv`. -/
lemma dyadicTreeEquiv_def (k : ℕ) :
    dyadicTreeEquiv k =
      { toFun := dyadicTreeToVec
        invFun := dyadicTreeOfVec k
        left_inv := (dyadicTreeEquiv k).left_inv
        right_inv := (dyadicTreeEquiv k).right_inv } := rfl

/-- Evaluation of `dyadicTreeEquiv` on a tree `t`. -/
@[simp, grind =]
lemma dyadicTreeEquiv_apply (k : ℕ) (t : DyadicTree k) (i : Fin (2 ^ k - 1)) :
    dyadicTreeEquiv k t i = dyadicTreeToVec t i := rfl

/-- Evaluation of `(dyadicTreeEquiv k).symm` on a vector `v`. -/
@[simp, grind =]
lemma dyadicTreeEquiv_symm_apply (k : ℕ) (v : Fin (2 ^ k - 1) → ℝ) :
    (dyadicTreeEquiv k).symm v = dyadicTreeOfVec k v := rfl

/-- Sum of squares of all standard normal draws stored in a depth-`k` dyadic tree. -/
def dyadicTreeSumSq : {k : ℕ} → DyadicTree k → ℝ
  | 0, .leaf => 0
  | _ + 1, .node ξ tL tR => ξ ^ 2 + dyadicTreeSumSq tL + dyadicTreeSumSq tR

/-- Value of `dyadicTreeSumSq` on `leaf`. -/
@[simp, grind =]
lemma dyadicTreeSumSq_leaf : dyadicTreeSumSq .leaf = 0 := rfl

/-- Value of `dyadicTreeSumSq` on `node`. -/
@[simp, grind =]
lemma dyadicTreeSumSq_node {k : ℕ} (ξ : ℝ) (tL tR : DyadicTree k) :
    dyadicTreeSumSq (.node ξ tL tR) = ξ ^ 2 + dyadicTreeSumSq tL + dyadicTreeSumSq tR := rfl

private lemma dyadicTree_node_idx0 {k : ℕ} (ξ : ℝ) (tL tR : DyadicTree k)
    (hEq : 2 ^ (k + 1) - 1 = 1 + ((2 ^ k - 1) + (2 ^ k - 1))) :
    dyadicTreeToVec (.node ξ tL tR)
      ((finCongr hEq).symm (Fin.castAdd ((2 ^ k - 1) + (2 ^ k - 1)) 0)) = ξ := by
  rw [dyadicTreeToVec_node]
  exact dite_eq_left rfl

private lemma dyadicTree_node_idxL {k : ℕ} (ξ : ℝ) (tL tR : DyadicTree k)
    (hEq : 2 ^ (k + 1) - 1 = 1 + ((2 ^ k - 1) + (2 ^ k - 1))) (a : Fin (2 ^ k - 1)) :
    dyadicTreeToVec (.node ξ tL tR)
      ((finCongr hEq).symm (Fin.natAdd 1 (Fin.castAdd (2 ^ k - 1) a))) =
      dyadicTreeToVec tL a := by
  have ha : 1 + a.val < 2 ^ k := by omega
  have hsub : 1 + a.val - 1 = a.val := by omega
  simp [dyadicTreeToVec_node, ha, hsub]

private lemma dyadicTree_node_idxR {k : ℕ} (ξ : ℝ) (tL tR : DyadicTree k)
    (hEq : 2 ^ (k + 1) - 1 = 1 + ((2 ^ k - 1) + (2 ^ k - 1))) (b : Fin (2 ^ k - 1)) :
    dyadicTreeToVec (.node ξ tL tR)
      ((finCongr hEq).symm (Fin.natAdd 1 (Fin.natAdd (2 ^ k - 1) b))) =
      dyadicTreeToVec tR b := by
  have hpow := Nat.one_le_two_pow (n := k)
  rw [dyadicTreeToVec_node]
  split_ifs with h0 hL
  · simp at h0
  · exfalso; simp at hL; omega
  · congr 1
    exact Fin.ext (by simp; omega)

/-- Decomposition of a sum over `Fin (2 ^ (k + 1) - 1)` along a `DyadicTree` node into root,
left-subtree, and right-subtree contributions. -/
theorem dyadicTree_sum_eq {k : ℕ} (g : ℝ → ℝ) (ξ : ℝ) (tL tR : DyadicTree k) :
    (∑ i : Fin (2 ^ (k + 1) - 1), g (dyadicTreeToVec (.node ξ tL tR) i)) =
      g ξ + (∑ i : Fin (2 ^ k - 1), g (dyadicTreeToVec tL i)) +
        (∑ i : Fin (2 ^ k - 1), g (dyadicTreeToVec tR i)) := by
  have hEq : 2 ^ (k + 1) - 1 = 1 + ((2 ^ k - 1) + (2 ^ k - 1)) := by
    have := Nat.one_le_two_pow (n := k); rw [Nat.pow_succ]; omega
  rw [← Fintype.sum_equiv (finCongr hEq).symm
      (fun j ↦ g (dyadicTreeToVec (.node ξ tL tR) ((finCongr hEq).symm j)))
      (fun i ↦ g (dyadicTreeToVec (.node ξ tL tR) i)) (fun _ ↦ rfl),
    Fin.sum_univ_add, Fin.sum_univ_one, Fin.sum_univ_add, dyadicTree_node_idx0 ξ tL tR hEq]
  simp only [dyadicTree_node_idxL ξ tL tR hEq, dyadicTree_node_idxR ξ tL tR hEq]
  ring

/-- Decomposition of a product over `Fin (2 ^ (k + 1) - 1)` along a `DyadicTree` node into
root, left-subtree, and right-subtree factors. -/
theorem dyadicTree_prod_eq {k : ℕ} (g : ℝ → ℝ) (ξ : ℝ) (tL tR : DyadicTree k) :
    (∏ i : Fin (2 ^ (k + 1) - 1), g (dyadicTreeToVec (.node ξ tL tR) i)) =
      g ξ * (∏ i : Fin (2 ^ k - 1), g (dyadicTreeToVec tL i)) *
        (∏ i : Fin (2 ^ k - 1), g (dyadicTreeToVec tR i)) := by
  have hEq : 2 ^ (k + 1) - 1 = 1 + ((2 ^ k - 1) + (2 ^ k - 1)) := by
    have := Nat.one_le_two_pow (n := k); rw [Nat.pow_succ]; omega
  rw [← Fintype.prod_equiv (finCongr hEq).symm
      (fun j ↦ g (dyadicTreeToVec (.node ξ tL tR) ((finCongr hEq).symm j)))
      (fun i ↦ g (dyadicTreeToVec (.node ξ tL tR) i)) (fun _ ↦ rfl),
    Fin.prod_univ_add, Fin.prod_univ_one, Fin.prod_univ_add, dyadicTree_node_idx0 ξ tL tR hEq]
  simp only [dyadicTree_node_idxL ξ tL tR hEq, dyadicTree_node_idxR ξ tL tR hEq]
  ring

/-- Equality between the recursive tree sum of squares `dyadicTreeSumSq t` and the flat vector
sum of squares over `Fin (2 ^ k - 1)`. -/
theorem dyadicTreeSumSq_eq_sum :
    ∀ {k : ℕ} (t : DyadicTree k),
      dyadicTreeSumSq t = ∑ i : Fin (2 ^ k - 1), (dyadicTreeEquiv k t i) ^ 2
  | 0, .leaf => by simp
  | k + 1, .node ξ tL tR => by
    have ihL := dyadicTreeSumSq_eq_sum tL
    have ihR := dyadicTreeSumSq_eq_sum tR
    simp only [dyadicTreeSumSq_node, dyadicTreeEquiv_apply] at ihL ihR ⊢
    rw [dyadicTree_sum_eq (fun x ↦ x ^ 2) ξ tL tR, ← ihL, ← ihR]

/-! ### 3. Dyadic Interpolatory Path Construction and Action / PDF Factorization -/

/-- Left half of a length-$2^{k+1}$ vector `u : Fin (2 ^ (k + 1)) → ℝ`. -/
def dyadicLeftHalf {k : ℕ} (u : Fin (2 ^ (k + 1)) → ℝ) (i : Fin (2 ^ k)) : ℝ :=
  u ⟨i.val, by have := Nat.two_pow_pos k; rw [Nat.pow_succ]; omega⟩

/-- Definitional unfolding of `dyadicLeftHalf`. -/
lemma dyadicLeftHalf_def {k : ℕ} (u : Fin (2 ^ (k + 1)) → ℝ) (i : Fin (2 ^ k)) :
    dyadicLeftHalf u i =
      u ⟨i.val, by have := Nat.two_pow_pos k; rw [Nat.pow_succ]; omega⟩ := rfl

/-- Evaluation of `dyadicLeftHalf`. -/
@[simp, grind =]
lemma dyadicLeftHalf_apply {k : ℕ} (u : Fin (2 ^ (k + 1)) → ℝ) (i : Fin (2 ^ k)) :
    dyadicLeftHalf u i =
      u ⟨i.val, by have := Nat.two_pow_pos k; rw [Nat.pow_succ]; omega⟩ := rfl

/-- Right half of a length-$2^{k+1}$ vector `u : Fin (2 ^ (k + 1)) → ℝ`. -/
def dyadicRightHalf {k : ℕ} (u : Fin (2 ^ (k + 1)) → ℝ) (i : Fin (2 ^ k)) : ℝ :=
  u ⟨2 ^ k + i.val, by rw [Nat.pow_succ]; omega⟩

/-- Definitional unfolding of `dyadicRightHalf`. -/
lemma dyadicRightHalf_def {k : ℕ} (u : Fin (2 ^ (k + 1)) → ℝ) (i : Fin (2 ^ k)) :
    dyadicRightHalf u i = u ⟨2 ^ k + i.val, by rw [Nat.pow_succ]; omega⟩ := rfl

/-- Evaluation of `dyadicRightHalf`. -/
@[simp, grind =]
lemma dyadicRightHalf_apply {k : ℕ} (u : Fin (2 ^ (k + 1)) → ℝ) (i : Fin (2 ^ k)) :
    dyadicRightHalf u i = u ⟨2 ^ k + i.val, by rw [Nat.pow_succ]; omega⟩ := rfl

/-- Decomposition of a sum over `Fin (2 ^ (k + 1))` into left and right dyadic halves. -/
theorem dyadicHalf_sum {k : ℕ} (u : Fin (2 ^ (k + 1)) → ℝ) :
    (∑ i : Fin (2 ^ (k + 1)), u i) =
      (∑ i : Fin (2 ^ k), dyadicLeftHalf u i) + (∑ i : Fin (2 ^ k), dyadicRightHalf u i) := by
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, mul_two]
  rw [← Fintype.sum_equiv (finCongr hpow).symm
      (fun j ↦ u ((finCongr hpow).symm j)) u (fun _ ↦ rfl), Fin.sum_univ_add]
  rfl

/-- Decomposition of a product over `Fin (2 ^ (k + 1))` into left and right dyadic halves. -/
theorem dyadicHalf_prod {k : ℕ} (u : Fin (2 ^ (k + 1)) → ℝ) :
    (∏ i : Fin (2 ^ (k + 1)), u i) =
      (∏ i : Fin (2 ^ k), dyadicLeftHalf u i) * (∏ i : Fin (2 ^ k), dyadicRightHalf u i) := by
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, mul_two]
  rw [← Fintype.prod_equiv (finCongr hpow).symm
      (fun j ↦ u ((finCongr hpow).symm j)) u (fun _ ↦ rfl), Fin.prod_univ_add]
  rfl

/-- Gluing of left and right subpaths `pL, pR : Fin (2 ^ k + 1) → ℝ` along the midpoint
index `2 ^ k` into a path on `Fin (2 ^ (k + 1) + 1)`. -/
def glueDyadicPath {k : ℕ} (pL pR : Fin (2 ^ k + 1) → ℝ)
    (j : Fin (2 ^ (k + 1) + 1)) : ℝ :=
  if h : j.val ≤ 2 ^ k then
    pL ⟨j.val, by omega⟩
  else
    pR ⟨j.val - 2 ^ k, by rw [Nat.pow_succ] at *; omega⟩

/-- Definitional unfolding of `glueDyadicPath`. -/
lemma glueDyadicPath_def {k : ℕ} (pL pR : Fin (2 ^ k + 1) → ℝ)
    (j : Fin (2 ^ (k + 1) + 1)) :
    glueDyadicPath pL pR j =
      if h : j.val ≤ 2 ^ k then
        pL ⟨j.val, by omega⟩
      else
        pR ⟨j.val - 2 ^ k, by rw [Nat.pow_succ] at *; omega⟩ := rfl

/-- Evaluation of `glueDyadicPath`. -/
@[simp, grind =]
lemma glueDyadicPath_apply {k : ℕ} (pL pR : Fin (2 ^ k + 1) → ℝ)
    (j : Fin (2 ^ (k + 1) + 1)) :
    glueDyadicPath pL pR j =
      if h : j.val ≤ 2 ^ k then
        pL ⟨j.val, by omega⟩
      else
        pR ⟨j.val - 2 ^ k, by rw [Nat.pow_succ] at *; omega⟩ := rfl

private lemma glueDyadicPath_increment_left {k : ℕ} (pL pR : Fin (2 ^ k + 1) → ℝ) :
    dyadicLeftHalf (fun i : Fin (2 ^ (k + 1)) ↦
        glueDyadicPath pL pR i.succ - glueDyadicPath pL pR i.castSucc) =
      fun j : Fin (2 ^ k) ↦ pL j.succ - pL j.castSucc := by
  ext j
  have hj0 : j.val ≤ 2 ^ k := by omega
  simp [dyadicLeftHalf_apply, glueDyadicPath_apply, hj0]
  rfl

private lemma glueDyadicPath_increment_right {k : ℕ} (pL pR : Fin (2 ^ k + 1) → ℝ)
    (hGlue : pL (Fin.last (2 ^ k)) = pR 0) :
    dyadicRightHalf (fun i : Fin (2 ^ (k + 1)) ↦
        glueDyadicPath pL pR i.succ - glueDyadicPath pL pR i.castSucc) =
      fun j : Fin (2 ^ k) ↦ pR j.succ - pR j.castSucc := by
  ext j
  simp only [dyadicRightHalf_apply, glueDyadicPath_apply, Fin.val_succ, Fin.val_castSucc]
  split_ifs with h1 h2
  · exfalso; omega
  · exfalso; omega
  · have hj0 : j.val = 0 := by omega
    have hsub1 : (⟨2 ^ k + j.val + 1 - 2 ^ k, by omega⟩ : Fin (2 ^ k + 1)) = j.succ := by
      ext; simp [hj0]
    have hlast : (⟨2 ^ k + j.val, by omega⟩ : Fin (2 ^ k + 1)) = Fin.last (2 ^ k) := by
      ext; simp [hj0]
    have hjcast : j.castSucc = 0 := by ext; simp [hj0]
    rw [hsub1, hlast, hjcast, hGlue]
  · have hsub1 : (⟨2 ^ k + j.val + 1 - 2 ^ k, by omega⟩ : Fin (2 ^ k + 1)) = j.succ := by
      ext; simp; omega
    have hsub0 : (⟨2 ^ k + j.val - 2 ^ k, by omega⟩ : Fin (2 ^ k + 1)) = j.castSucc := by
      ext; simp
    rw [hsub1, hsub0]

/-- Recursive dyadic bridge interpolation path on `Fin (2 ^ k + 1)` with fixed endpoints
`x₀` and `X`, increment means `a : Fin (2 ^ k) → ℝ`, increment variances `v : Fin (2 ^ k) → ℝ`,
and standard normal draw tree `t : DyadicTree k`. -/
noncomputable def dyadicInterpolatePath :
    (k : ℕ) → ℝ → ℝ → (Fin (2 ^ k) → ℝ) → (Fin (2 ^ k) → ℝ) →
      DyadicTree k → (Fin (2 ^ k + 1) → ℝ)
  | 0, x₀, X, _, _, .leaf => ![x₀, X]
  | k + 1, x₀, X, a, v, .node ξ₀ tL tR =>
    let aL := dyadicLeftHalf a
    let aR := dyadicRightHalf a
    let vL := dyadicLeftHalf v
    let vR := dyadicRightHalf v
    let VL := ∑ i, vL i
    let VR := ∑ i, vR i
    let AL := x₀ + ∑ i, aL i
    let AR := X - ∑ i, aR i
    let xMid := gaussianFusionMean AL VL AR VR + Real.sqrt (gaussianFusionVar VL VR) * ξ₀
    let pL := dyadicInterpolatePath k x₀ xMid aL vL tL
    let pR := dyadicInterpolatePath k xMid X aR vR tR
    glueDyadicPath pL pR

/-- Base case `k = 0` of `dyadicInterpolatePath`. -/
@[simp, grind =]
lemma dyadicInterpolatePath_zero (x₀ X : ℝ) (a v : Fin (2 ^ 0) → ℝ) :
    dyadicInterpolatePath 0 x₀ X a v .leaf = ![x₀, X] := rfl

/-- Recursive step `k + 1` of `dyadicInterpolatePath`. -/
@[simp, grind =]
lemma dyadicInterpolatePath_succ (k : ℕ) (x₀ X : ℝ)
    (a v : Fin (2 ^ (k + 1)) → ℝ) (ξ₀ : ℝ) (tL tR : DyadicTree k) :
    dyadicInterpolatePath (k + 1) x₀ X a v (.node ξ₀ tL tR) =
      let aL := dyadicLeftHalf a
      let aR := dyadicRightHalf a
      let vL := dyadicLeftHalf v
      let vR := dyadicRightHalf v
      let VL := ∑ i, vL i
      let VR := ∑ i, vR i
      let AL := x₀ + ∑ i, aL i
      let AR := X - ∑ i, aR i
      let xMid := gaussianFusionMean AL VL AR VR + Real.sqrt (gaussianFusionVar VL VR) * ξ₀
      glueDyadicPath
        (dyadicInterpolatePath k x₀ xMid aL vL tL)
        (dyadicInterpolatePath k xMid X aR vR tR) := rfl

private lemma dyadicInterpolatePath_zero_coord :
    ∀ {k : ℕ} (x₀ X : ℝ) (a v : Fin (2 ^ k) → ℝ) (t : DyadicTree k),
      dyadicInterpolatePath k x₀ X a v t 0 = x₀
  | 0, _, _, _, _, .leaf => rfl
  | k + 1, x₀, X, a, v, .node ξ₀ tL tR => by
    rw [dyadicInterpolatePath_succ]
    dsimp only
    rw [glueDyadicPath_apply]
    split_ifs with h0
    · exact dyadicInterpolatePath_zero_coord x₀ _ _ _ tL
    · exfalso; simp at h0

private lemma dyadicInterpolatePath_last_coord :
    ∀ {k : ℕ} (x₀ X : ℝ) (a v : Fin (2 ^ k) → ℝ) (t : DyadicTree k),
      dyadicInterpolatePath k x₀ X a v t (Fin.last (2 ^ k)) = X
  | 0, _, _, _, _, .leaf => rfl
  | k + 1, x₀, X, a, v, .node ξ₀ tL tR => by
    rw [dyadicInterpolatePath_succ]
    dsimp only
    rw [glueDyadicPath_apply]
    have hpow := Nat.two_pow_pos k
    split_ifs with hnot
    · exfalso; simp only [Fin.val_last, Nat.pow_succ] at hnot; omega
    · have hlast :
          (⟨(Fin.last (2 ^ (k + 1))).val - 2 ^ k,
            by simp only [Fin.val_last, Nat.pow_succ]; omega⟩ : Fin (2 ^ k + 1)) =
            Fin.last (2 ^ k) := by
        ext; simp only [Fin.val_last, Nat.pow_succ]; omega
      rw [hlast]
      exact dyadicInterpolatePath_last_coord _ X _ _ tR

/-- Flat-vector dyadic chainless path sampler mapping `ξ : Fin (2 ^ k - 1) → ℝ` to a discrete
path on `Fin (2 ^ k + 1)` with endpoints `x₀` and `X`. -/
noncomputable def chainlessPath (k : ℕ) (x₀ X : ℝ)
    (a v : Fin (2 ^ k) → ℝ) (ξ : Fin (2 ^ k - 1) → ℝ) : Fin (2 ^ k + 1) → ℝ :=
  dyadicInterpolatePath k x₀ X a v ((dyadicTreeEquiv k).symm ξ)

/-- Definitional unfolding of `chainlessPath`. -/
lemma chainlessPath_def (k : ℕ) (x₀ X : ℝ)
    (a v : Fin (2 ^ k) → ℝ) (ξ : Fin (2 ^ k - 1) → ℝ) :
    chainlessPath k x₀ X a v ξ =
      dyadicInterpolatePath k x₀ X a v ((dyadicTreeEquiv k).symm ξ) := rfl

/-- Evaluation of `chainlessPath`. -/
@[simp, grind =]
lemma chainlessPath_apply (k : ℕ) (x₀ X : ℝ)
    (a v : Fin (2 ^ k) → ℝ) (ξ : Fin (2 ^ k - 1) → ℝ) :
    chainlessPath k x₀ X a v ξ =
      dyadicInterpolatePath k x₀ X a v ((dyadicTreeEquiv k).symm ξ) := rfl

/-- Initial endpoint preservation: `chainlessPath k x₀ X a v ξ 0 = x₀`. -/
theorem chainlessPath_zero (k : ℕ) (x₀ X : ℝ)
    (a v : Fin (2 ^ k) → ℝ) (ξ : Fin (2 ^ k - 1) → ℝ) :
    chainlessPath k x₀ X a v ξ 0 = x₀ :=
  dyadicInterpolatePath_zero_coord x₀ X a v ((dyadicTreeEquiv k).symm ξ)

/-- Terminal endpoint preservation: `chainlessPath k x₀ X a v ξ (Fin.last (2 ^ k)) = X`. -/
theorem chainlessPath_last (k : ℕ) (x₀ X : ℝ)
    (a v : Fin (2 ^ k) → ℝ) (ξ : Fin (2 ^ k - 1) → ℝ) :
    chainlessPath k x₀ X a v ξ (Fin.last (2 ^ k)) = X :=
  dyadicInterpolatePath_last_coord x₀ X a v ((dyadicTreeEquiv k).symm ξ)

private lemma dyadicInterpolatePath_action_eq :
    ∀ {k : ℕ} (x₀ X : ℝ) (a v : Fin (2 ^ k) → ℝ),
      (∀ i : Fin (2 ^ k), 0 < v i) → ∀ (t : DyadicTree k),
      (1 / 2 : ℝ) * dyadicTreeSumSq t +
          (X - x₀ - ∑ i : Fin (2 ^ k), a i) ^ 2 / (2 * ∑ i : Fin (2 ^ k), v i) =
        ∑ i : Fin (2 ^ k),
          (dyadicInterpolatePath k x₀ X a v t i.succ -
            dyadicInterpolatePath k x₀ X a v t i.castSucc - a i) ^ 2 / (2 * v i)
  | 0, _, _, _, _, _, .leaf => by simp
  | k + 1, x₀, X, a, v, hv, .node ξ₀ tL tR => by
    rw [dyadicInterpolatePath_succ]
    dsimp only
    set aL := dyadicLeftHalf a
    set aR := dyadicRightHalf a
    set vL := dyadicLeftHalf v
    set vR := dyadicRightHalf v
    set VL := ∑ i, vL i
    set VR := ∑ i, vR i
    set AL := x₀ + ∑ i, aL i
    set AR := X - ∑ i, aR i
    set xMid := gaussianFusionMean AL VL AR VR + Real.sqrt (gaussianFusionVar VL VR) * ξ₀
    set pL := dyadicInterpolatePath k x₀ xMid aL vL tL
    set pR := dyadicInterpolatePath k xMid X aR vR tR
    have hvL : ∀ i : Fin (2 ^ k), 0 < vL i := fun i ↦ hv _
    have hvR : ∀ i : Fin (2 ^ k), 0 < vR i := fun i ↦ hv _
    have hVL : 0 < VL := Finset.sum_pos (fun i _ ↦ hvL i) Finset.univ_nonempty
    have hVR : 0 < VR := Finset.sum_pos (fun i _ ↦ hvR i) Finset.univ_nonempty
    have hvBar : 0 < gaussianFusionVar VL VR := gaussianFusionVar_pos hVL hVR
    have hGlue : pL (Fin.last (2 ^ k)) = pR 0 := by
      dsimp only [pL, pR]
      rw [dyadicInterpolatePath_last_coord, dyadicInterpolatePath_zero_coord]
    have hsplit :
        (∑ i : Fin (2 ^ (k + 1)),
          (glueDyadicPath pL pR i.succ - glueDyadicPath pL pR i.castSucc - a i) ^ 2 /
            (2 * v i)) =
          (∑ i : Fin (2 ^ k), (pL i.succ - pL i.castSucc - aL i) ^ 2 / (2 * vL i)) +
            (∑ i : Fin (2 ^ k), (pR i.succ - pR i.castSucc - aR i) ^ 2 / (2 * vR i)) := by
      rw [dyadicHalf_sum]
      congr 1
      · refine Fintype.sum_congr _ _ fun i ↦ ?_
        have hl := congr_fun (glueDyadicPath_increment_left pL pR) i
        change (dyadicLeftHalf (fun j : Fin (2 ^ (k + 1)) ↦
            glueDyadicPath pL pR j.succ - glueDyadicPath pL pR j.castSucc) i - aL i) ^ 2 /
            (2 * vL i) = _
        rw [hl]
      · refine Fintype.sum_congr _ _ fun i ↦ ?_
        have hr := congr_fun (glueDyadicPath_increment_right pL pR hGlue) i
        change (dyadicRightHalf (fun j : Fin (2 ^ (k + 1)) ↦
            glueDyadicPath pL pR j.succ - glueDyadicPath pL pR j.castSucc) i - aR i) ^ 2 /
            (2 * vR i) = _
        rw [hr]
    rw [hsplit, ← dyadicInterpolatePath_action_eq x₀ xMid aL vL hvL tL,
      ← dyadicInterpolatePath_action_eq xMid X aR vR hvR tR]
    have hL_sub : xMid - x₀ - ∑ i : Fin (2 ^ k), aL i = xMid - AL := by
      dsimp only [AL]; ring
    have hR_sub : (X - xMid - ∑ i : Fin (2 ^ k), aR i) ^ 2 = (xMid - AR) ^ 2 := by
      dsimp only [AR]; ring
    rw [hL_sub, hR_sub]
    have hquad := gaussian_product_exponent_eq xMid AL VL AR VR hVL.ne' hVR.ne' (by positivity)
    have hmid_sq :
        (xMid - gaussianFusionMean AL VL AR VR) ^ 2 / (2 * gaussianFusionVar VL VR) =
          (1 / 2 : ℝ) * ξ₀ ^ 2 := by
      have hdiff : xMid - gaussianFusionMean AL VL AR VR =
          Real.sqrt (gaussianFusionVar VL VR) * ξ₀ := by
        dsimp only [xMid]; ring
      rw [hdiff, mul_pow, Real.sq_sqrt hvBar.le]
      have hvne : gaussianFusionVar VL VR ≠ 0 := hvBar.ne'
      field_simp
    have hphase :
        gaussianFusionPhase AL VL AR VR =
          (X - x₀ - ∑ i : Fin (2 ^ (k + 1)), a i) ^ 2 / (2 * ∑ i : Fin (2 ^ (k + 1)), v i) := by
      rw [gaussianFusionPhase_apply, dyadicHalf_sum a, dyadicHalf_sum v]
      dsimp only [AL, AR, VL, VR, aL, aR, vL, vR]
      ring_nf
    rw [dyadicTreeSumSq_node]
    linarith

/-- Exact variable-variance quadratic action telescoping identity for `chainlessPath`:
the prior standard-normal energy plus the endpoint-mismatch action equals the sum of
step-by-step conditional Gaussian actions. -/
theorem chainlessPath_action_eq (k : ℕ) (x₀ X : ℝ) (a v : Fin (2 ^ k) → ℝ)
    (hv : ∀ i : Fin (2 ^ k), 0 < v i) (ξ : Fin (2 ^ k - 1) → ℝ) :
    (1 / 2 : ℝ) * (∑ r : Fin (2 ^ k - 1), ξ r ^ 2) +
        (X - x₀ - ∑ i : Fin (2 ^ k), a i) ^ 2 / (2 * ∑ i : Fin (2 ^ k), v i) =
      ∑ i : Fin (2 ^ k),
        (chainlessPath k x₀ X a v ξ i.succ -
          chainlessPath k x₀ X a v ξ i.castSucc - a i) ^ 2 / (2 * v i) := by
  have hsum :
      (∑ r : Fin (2 ^ k - 1), ξ r ^ 2) = dyadicTreeSumSq ((dyadicTreeEquiv k).symm ξ) := by
    rw [dyadicTreeSumSq_eq_sum]
    refine Fintype.sum_congr _ _ fun r ↦ ?_
    rw [(dyadicTreeEquiv k).apply_symm_apply ξ]
  rw [hsum, chainlessPath_apply]
  exact dyadicInterpolatePath_action_eq x₀ X a v hv ((dyadicTreeEquiv k).symm ξ)

/-- Exact exponential path-weight identity for `chainlessPath` with general increment means `a`
and positive increment variances `v`. -/
theorem chainlessPath_exp_eq (k : ℕ) (x₀ X : ℝ) (a v : Fin (2 ^ k) → ℝ)
    (hv : ∀ i : Fin (2 ^ k), 0 < v i) (ξ : Fin (2 ^ k - 1) → ℝ) :
    Real.exp (-(∑ r : Fin (2 ^ k - 1), ξ r ^ 2) / 2) *
        Real.exp (-(X - x₀ - ∑ i : Fin (2 ^ k), a i) ^ 2 / (2 * ∑ i : Fin (2 ^ k), v i)) =
      Real.exp (-∑ i : Fin (2 ^ k),
        (chainlessPath k x₀ X a v ξ i.succ -
          chainlessPath k x₀ X a v ξ i.castSucc - a i) ^ 2 / (2 * v i)) := by
  rw [← Real.exp_add]
  congr 1
  have hact := chainlessPath_action_eq k x₀ X a v hv ξ
  have hsum :
      (-∑ i : Fin (2 ^ k),
        (chainlessPath k x₀ X a v ξ i.succ -
          chainlessPath k x₀ X a v ξ i.castSucc - a i) ^ 2 / (2 * v i)) =
        -(∑ i : Fin (2 ^ k),
          (chainlessPath k x₀ X a v ξ i.succ -
            chainlessPath k x₀ X a v ξ i.castSucc - a i) ^ 2 / (2 * v i)) := by
    rw [← Finset.sum_neg_distrib]
  rw [hsum, ← hact]
  ring

/-- Exponential path-weight identity for `chainlessPath` starting at `x₀ = 0` with uniform
increment variance `σ / 2 ^ k` (`σ > 0`), matching the constant-diffusion bridge factorization. -/
theorem chainlessPath_exp_const_var (k : ℕ) (X : ℝ) (a : Fin (2 ^ k) → ℝ)
    {σ : ℝ} (hσ : 0 < σ) (ξ : Fin (2 ^ k - 1) → ℝ) :
    Real.exp (-(∑ r : Fin (2 ^ k - 1), ξ r ^ 2) / 2) *
        Real.exp (-(X - ∑ i : Fin (2 ^ k), a i) ^ 2 / (2 * σ)) =
      Real.exp (-∑ i : Fin (2 ^ k),
        (chainlessPath k 0 X a (fun _ ↦ σ / 2 ^ k) ξ i.succ -
          chainlessPath k 0 X a (fun _ ↦ σ / 2 ^ k) ξ i.castSucc - a i) ^ 2 /
          (2 * (σ / 2 ^ k))) := by
  have hv : ∀ _ : Fin (2 ^ k), 0 < σ / 2 ^ k := fun _ ↦ by positivity
  have hexp := chainlessPath_exp_eq k 0 X a (fun _ ↦ σ / 2 ^ k) hv ξ
  have hsum_v : (∑ _ : Fin (2 ^ k), σ / 2 ^ k) = σ := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hpow : (2 ^ k : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  have hsub : X - 0 - ∑ i : Fin (2 ^ k), a i = X - ∑ i : Fin (2 ^ k), a i := by ring
  rw [hsum_v, hsub] at hexp
  exact hexp

/-- Product of inverse conditional standard deviations $1 / \sqrt{\bar{v}}$ across all
$2^k - 1$ internal nodes of the dyadic bridge tree for increment variances `v`. -/
noncomputable def dyadicJacobianProduct : (k : ℕ) → (Fin (2 ^ k) → ℝ) → ℝ
  | 0, _ => 1
  | k + 1, v =>
    let vL := dyadicLeftHalf v
    let vR := dyadicRightHalf v
    (Real.sqrt (gaussianFusionVar (∑ i, vL i) (∑ i, vR i)))⁻¹ *
      dyadicJacobianProduct k vL * dyadicJacobianProduct k vR

/-- Base case `k = 0` of `dyadicJacobianProduct`. -/
@[simp, grind =]
lemma dyadicJacobianProduct_zero (v : Fin (2 ^ 0) → ℝ) :
    dyadicJacobianProduct 0 v = 1 := rfl

/-- Recursive step `k + 1` of `dyadicJacobianProduct`. -/
@[simp, grind =]
lemma dyadicJacobianProduct_succ (k : ℕ) (v : Fin (2 ^ (k + 1)) → ℝ) :
    dyadicJacobianProduct (k + 1) v =
      (Real.sqrt (gaussianFusionVar (∑ i, dyadicLeftHalf v i)
        (∑ i, dyadicRightHalf v i)))⁻¹ *
        dyadicJacobianProduct k (dyadicLeftHalf v) *
        dyadicJacobianProduct k (dyadicRightHalf v) := rfl

/-- Telescoping identity for the dyadic bridge Jacobian: the product of inverse conditional
standard deviations over all $2^k - 1$ internal nodes equals
$\sqrt{\sum_i v_i} / \prod_i \sqrt{v_i}$. -/
theorem dyadicJacobianProduct_eq :
    ∀ (k : ℕ) (v : Fin (2 ^ k) → ℝ), (∀ i : Fin (2 ^ k), 0 < v i) →
      dyadicJacobianProduct k v =
        Real.sqrt (∑ i : Fin (2 ^ k), v i) / ∏ i : Fin (2 ^ k), Real.sqrt (v i)
  | 0, v, hv => by
    simp only [Nat.pow_zero, dyadicJacobianProduct_zero]
    rw [Fin.sum_univ_one, Fin.prod_univ_one, div_self (Real.sqrt_pos.mpr (hv 0)).ne']
  | k + 1, v, hv => by
    rw [dyadicJacobianProduct_succ]
    set vL := dyadicLeftHalf v
    set vR := dyadicRightHalf v
    set VL := ∑ i, vL i
    set VR := ∑ i, vR i
    have hvL : ∀ i : Fin (2 ^ k), 0 < vL i := fun i ↦ hv _
    have hvR : ∀ i : Fin (2 ^ k), 0 < vR i := fun i ↦ hv _
    have hVL : 0 < VL := Finset.sum_pos (fun i _ ↦ hvL i) Finset.univ_nonempty
    have hVR : 0 < VR := Finset.sum_pos (fun i _ ↦ hvR i) Finset.univ_nonempty
    rw [dyadicJacobianProduct_eq k vL hvL, dyadicJacobianProduct_eq k vR hvR]
    have hsqrt_vbar :
        Real.sqrt (gaussianFusionVar VL VR) =
          (Real.sqrt VL * Real.sqrt VR) / Real.sqrt (VL + VR) := by
      rw [gaussianFusionVar_apply, Real.sqrt_div (by positivity), Real.sqrt_mul hVL.le]
    have hpL_ne : (∏ i : Fin (2 ^ k), Real.sqrt (vL i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ (Real.sqrt_pos.mpr (hvL i)).ne'
    have hpR_ne : (∏ i : Fin (2 ^ k), Real.sqrt (vR i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ (Real.sqrt_pos.mpr (hvR i)).ne'
    have hVL_ne : Real.sqrt VL ≠ 0 := (Real.sqrt_pos.mpr hVL).ne'
    have hVR_ne : Real.sqrt VR ≠ 0 := (Real.sqrt_pos.mpr hVR).ne'
    have hVLR_ne : Real.sqrt (VL + VR) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [hsqrt_vbar, dyadicHalf_sum v,
      dyadicHalf_prod (fun i : Fin (2 ^ (k + 1)) ↦ Real.sqrt (v i))]
    change ((Real.sqrt VL * Real.sqrt VR) / Real.sqrt (VL + VR))⁻¹ *
        (Real.sqrt VL / ∏ i : Fin (2 ^ k), Real.sqrt (vL i)) *
        (Real.sqrt VR / ∏ i : Fin (2 ^ k), Real.sqrt (vR i)) =
      Real.sqrt (VL + VR) /
        ((∏ i : Fin (2 ^ k), Real.sqrt (vL i)) * (∏ i : Fin (2 ^ k), Real.sqrt (vR i)))
    field_simp

private lemma gaussianPDFReal_std_mul_inv_sqrt (aBar : ℝ) {vBar : ℝ} (hvBar : 0 < vBar)
    (ξ₀ : ℝ) :
    ProbabilityTheory.gaussianPDFReal 0 1 ξ₀ * (Real.sqrt vBar)⁻¹ =
      ProbabilityTheory.gaussianPDFReal aBar vBar.toNNReal (aBar + Real.sqrt vBar * ξ₀) := by
  rw [ProbabilityTheory.gaussianPDFReal_def, ProbabilityTheory.gaussianPDFReal_def]
  rw [Real.coe_toNNReal vBar hvBar.le]
  simp only [NNReal.coe_one, mul_one, sub_zero, add_sub_cancel_left]
  have hsqrt :
      (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt vBar)⁻¹ =
        (Real.sqrt (2 * Real.pi * vBar))⁻¹ := by
    rw [← mul_inv, ← Real.sqrt_mul (by positivity)]
  have hexp :
      Real.exp (-ξ₀ ^ 2 / 2) =
        Real.exp (-(Real.sqrt vBar * ξ₀) ^ 2 / (2 * vBar)) := by
    congr 1
    rw [mul_pow, Real.sq_sqrt hvBar.le]
    have hvne : vBar ≠ 0 := hvBar.ne'
    field_simp
  rw [← hexp]
  calc
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-ξ₀ ^ 2 / 2) * (Real.sqrt vBar)⁻¹
      = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt vBar)⁻¹) * Real.exp (-ξ₀ ^ 2 / 2) := by ring
    _ = (Real.sqrt (2 * Real.pi * vBar))⁻¹ * Real.exp (-ξ₀ ^ 2 / 2) := by rw [hsqrt]

private lemma gaussianPDFReal_shift_mean (a b : ℝ) (v : ℝ≥0) (x : ℝ) :
    ProbabilityTheory.gaussianPDFReal a v (x - b) =
      ProbabilityTheory.gaussianPDFReal (b + a) v x := by
  rw [ProbabilityTheory.gaussianPDFReal_def, ProbabilityTheory.gaussianPDFReal_def]
  dsimp only
  have hsub : (x - b) - a = x - (b + a) := by ring
  rw [hsub]

private lemma gaussianPDFReal_sub_symm (a b : ℝ) (v : ℝ≥0) (x : ℝ) :
    ProbabilityTheory.gaussianPDFReal a v (b - x) =
      ProbabilityTheory.gaussianPDFReal (b - a) v x := by
  rw [ProbabilityTheory.gaussianPDFReal_def, ProbabilityTheory.gaussianPDFReal_def]
  dsimp only
  have hsq : ((b - x) - a) ^ 2 = (x - (b - a)) ^ 2 := by ring
  rw [hsq]

private lemma dyadicInterpolatePath_pdf_eq :
    ∀ {k : ℕ} (x₀ X : ℝ) (a v : Fin (2 ^ k) → ℝ),
      (∀ i : Fin (2 ^ k), 0 < v i) → ∀ (t : DyadicTree k),
      (∏ r : Fin (2 ^ k - 1), ProbabilityTheory.gaussianPDFReal 0 1 (dyadicTreeToVec t r)) *
          dyadicJacobianProduct k v =
        (∏ i : Fin (2 ^ k),
            ProbabilityTheory.gaussianPDFReal (a i) (v i).toNNReal
              (dyadicInterpolatePath k x₀ X a v t i.succ -
                dyadicInterpolatePath k x₀ X a v t i.castSucc)) /
          ProbabilityTheory.gaussianPDFReal (∑ i : Fin (2 ^ k), a i)
            (∑ i : Fin (2 ^ k), v i).toNNReal (X - x₀)
  | 0, x₀, X, a, v, hv, .leaf => by
    have h0 : 2 ^ 0 - 1 = 0 := rfl
    have h1 : 2 ^ 0 = 1 := rfl
    have hlhs :
        (∏ r : Fin (2 ^ 0 - 1),
          ProbabilityTheory.gaussianPDFReal 0 1 (dyadicTreeToVec .leaf r)) = 1 :=
      Finset.prod_eq_one fun r _ ↦ (finCongr h0 r).elim0
    have hrhs1 :
        (∏ i : Fin (2 ^ 0),
          ProbabilityTheory.gaussianPDFReal (a i) (v i).toNNReal
            (dyadicInterpolatePath 0 x₀ X a v .leaf i.succ -
              dyadicInterpolatePath 0 x₀ X a v .leaf i.castSucc)) =
          ProbabilityTheory.gaussianPDFReal (a 0) (v 0).toNNReal (X - x₀) := by
      rw [← Fintype.prod_equiv (finCongr h1).symm
        (fun j ↦ ProbabilityTheory.gaussianPDFReal (a ((finCongr h1).symm j))
          (v ((finCongr h1).symm j)).toNNReal
          (dyadicInterpolatePath 0 x₀ X a v .leaf ((finCongr h1).symm j).succ -
            dyadicInterpolatePath 0 x₀ X a v .leaf ((finCongr h1).symm j).castSucc))
        (fun i ↦ ProbabilityTheory.gaussianPDFReal (a i) (v i).toNNReal
          (dyadicInterpolatePath 0 x₀ X a v .leaf i.succ -
            dyadicInterpolatePath 0 x₀ X a v .leaf i.castSucc))
        (fun _ ↦ rfl), Fin.prod_univ_one]
      rfl
    have hrhs2 :
        (∑ i : Fin (2 ^ 0), a i) = a 0 ∧ (∑ i : Fin (2 ^ 0), v i) = v 0 := by
      constructor
      · rw [← Fintype.sum_equiv (finCongr h1).symm
          (fun j ↦ a ((finCongr h1).symm j)) a (fun _ ↦ rfl), Fin.sum_univ_one]; rfl
      · rw [← Fintype.sum_equiv (finCongr h1).symm
          (fun j ↦ v ((finCongr h1).symm j)) v (fun _ ↦ rfl), Fin.sum_univ_one]; rfl
    rw [dyadicJacobianProduct_zero, mul_one, hlhs, hrhs1, hrhs2.1, hrhs2.2]
    have hv0 : (v 0).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (hv 0)).ne'
    exact (div_self (ProbabilityTheory.gaussianPDFReal_pos (a 0) _ (X - x₀) hv0).ne').symm
  | k + 1, x₀, X, a, v, hv, .node ξ₀ tL tR => by
    rw [dyadicTree_prod_eq (ProbabilityTheory.gaussianPDFReal 0 1) ξ₀ tL tR,
      dyadicJacobianProduct_succ, dyadicInterpolatePath_succ]
    dsimp only
    set aL := dyadicLeftHalf a
    set aR := dyadicRightHalf a
    set vL := dyadicLeftHalf v
    set vR := dyadicRightHalf v
    set VL := ∑ i, vL i
    set VR := ∑ i, vR i
    set AL := x₀ + ∑ i, aL i
    set AR := X - ∑ i, aR i
    set vBar := gaussianFusionVar VL VR
    set aBar := gaussianFusionMean AL VL AR VR
    set xMid := aBar + Real.sqrt vBar * ξ₀
    set pL := dyadicInterpolatePath k x₀ xMid aL vL tL
    set pR := dyadicInterpolatePath k xMid X aR vR tR
    have hvL : ∀ i : Fin (2 ^ k), 0 < vL i := fun i ↦ hv _
    have hvR : ∀ i : Fin (2 ^ k), 0 < vR i := fun i ↦ hv _
    have hVL : 0 < VL := Finset.sum_pos (fun i _ ↦ hvL i) Finset.univ_nonempty
    have hVR : 0 < VR := Finset.sum_pos (fun i _ ↦ hvR i) Finset.univ_nonempty
    have hvBar : 0 < vBar := gaussianFusionVar_pos hVL hVR
    have hGlue : pL (Fin.last (2 ^ k)) = pR 0 := by
      dsimp only [pL, pR]
      rw [dyadicInterpolatePath_last_coord, dyadicInterpolatePath_zero_coord]
    have hsplit_prod :
        (∏ i : Fin (2 ^ (k + 1)),
          ProbabilityTheory.gaussianPDFReal (a i) (v i).toNNReal
            (glueDyadicPath pL pR i.succ - glueDyadicPath pL pR i.castSucc)) =
          (∏ i : Fin (2 ^ k),
            ProbabilityTheory.gaussianPDFReal (aL i) (vL i).toNNReal
              (pL i.succ - pL i.castSucc)) *
          (∏ i : Fin (2 ^ k),
            ProbabilityTheory.gaussianPDFReal (aR i) (vR i).toNNReal
              (pR i.succ - pR i.castSucc)) := by
      rw [dyadicHalf_prod]
      congr 1
      · refine Fintype.prod_congr _ _ fun i ↦ ?_
        have hl := congr_fun (glueDyadicPath_increment_left pL pR) i
        change ProbabilityTheory.gaussianPDFReal (aL i) (vL i).toNNReal
            (dyadicLeftHalf (fun j : Fin (2 ^ (k + 1)) ↦
              glueDyadicPath pL pR j.succ - glueDyadicPath pL pR j.castSucc) i) = _
        rw [hl]
      · refine Fintype.prod_congr _ _ fun i ↦ ?_
        have hr := congr_fun (glueDyadicPath_increment_right pL pR hGlue) i
        change ProbabilityTheory.gaussianPDFReal (aR i) (vR i).toNNReal
            (dyadicRightHalf (fun j : Fin (2 ^ (k + 1)) ↦
              glueDyadicPath pL pR j.succ - glueDyadicPath pL pR j.castSucc) i) = _
        rw [hr]
    have ihL := dyadicInterpolatePath_pdf_eq x₀ xMid aL vL hvL tL
    have ihR := dyadicInterpolatePath_pdf_eq xMid X aR vR hvR tR
    rw [gaussianPDFReal_shift_mean (∑ i, aL i) x₀ VL.toNNReal xMid] at ihL
    rw [gaussianPDFReal_sub_symm (∑ i, aR i) X VR.toNNReal xMid] at ihR
    have hmul := gaussianPDFReal_mul_eq AL (Real.toNNReal_pos.mpr hVL)
      AR (Real.toNNReal_pos.mpr hVR) xMid
    rw [Real.coe_toNNReal VL hVL.le, Real.coe_toNNReal VR hVR.le] at hmul
    have hdenAll :
        ProbabilityTheory.gaussianPDFReal AL (VL.toNNReal + VR.toNNReal) AR =
          ProbabilityTheory.gaussianPDFReal (∑ i : Fin (2 ^ (k + 1)), a i)
            (∑ i : Fin (2 ^ (k + 1)), v i).toNNReal (X - x₀) := by
      have hvar : VL.toNNReal + VR.toNNReal = (∑ i : Fin (2 ^ (k + 1)), v i).toNNReal := by
        rw [← Real.toNNReal_add hVL.le hVR.le, ← dyadicHalf_sum v]
      have harg : (AR - AL) ^ 2 = ((X - x₀) - ∑ i : Fin (2 ^ (k + 1)), a i) ^ 2 := by
        rw [dyadicHalf_sum a]
        dsimp only [AL, AR, aL, aR]
        ring
      rw [hvar, ProbabilityTheory.gaussianPDFReal_def, ProbabilityTheory.gaussianPDFReal_def]
      dsimp only
      rw [harg]
    have hmid_pdf := gaussianPDFReal_std_mul_inv_sqrt aBar hvBar ξ₀
    have hpL_ne : ProbabilityTheory.gaussianPDFReal AL VL.toNNReal xMid ≠ 0 :=
      (ProbabilityTheory.gaussianPDFReal_pos AL _ xMid (Real.toNNReal_pos.mpr hVL).ne').ne'
    have hpR_ne : ProbabilityTheory.gaussianPDFReal AR VR.toNNReal xMid ≠ 0 :=
      (ProbabilityTheory.gaussianPDFReal_pos AR _ xMid (Real.toNNReal_pos.mpr hVR).ne').ne'
    have hpAll_ne : ProbabilityTheory.gaussianPDFReal AL (VL.toNNReal + VR.toNNReal) AR ≠ 0 := by
      rw [← Real.toNNReal_add hVL.le hVR.le]
      exact (ProbabilityTheory.gaussianPDFReal_pos
        AL _ AR (Real.toNNReal_pos.mpr (by positivity)).ne').ne'
    rw [hsplit_prod, ← hdenAll]
    set qL := ∏ i : Fin (2 ^ k),
      ProbabilityTheory.gaussianPDFReal (aL i) (vL i).toNNReal (pL i.succ - pL i.castSucc)
    set qR := ∏ i : Fin (2 ^ k),
      ProbabilityTheory.gaussianPDFReal (aR i) (vR i).toNNReal (pR i.succ - pR i.castSucc)
    have hrearr :
        ProbabilityTheory.gaussianPDFReal 0 1 ξ₀ *
            (∏ r : Fin (2 ^ k - 1), ProbabilityTheory.gaussianPDFReal 0 1 (dyadicTreeToVec tL r)) *
            (∏ r : Fin (2 ^ k - 1), ProbabilityTheory.gaussianPDFReal 0 1 (dyadicTreeToVec tR r)) *
            ((Real.sqrt vBar)⁻¹ * dyadicJacobianProduct k vL * dyadicJacobianProduct k vR) =
          (ProbabilityTheory.gaussianPDFReal 0 1 ξ₀ * (Real.sqrt vBar)⁻¹) *
            ((∏ r : Fin (2 ^ k - 1),
              ProbabilityTheory.gaussianPDFReal 0 1 (dyadicTreeToVec tL r)) *
              dyadicJacobianProduct k vL) *
            ((∏ r : Fin (2 ^ k - 1),
              ProbabilityTheory.gaussianPDFReal 0 1 (dyadicTreeToVec tR r)) *
              dyadicJacobianProduct k vR) := by ring
    rw [hrearr, hmid_pdf, ihL, ihR, eq_div_iff hpAll_ne]
    change ProbabilityTheory.gaussianPDFReal aBar vBar.toNNReal xMid *
        (qL / ProbabilityTheory.gaussianPDFReal AL VL.toNNReal xMid) *
        (qR / ProbabilityTheory.gaussianPDFReal AR VR.toNNReal xMid) *
        ProbabilityTheory.gaussianPDFReal AL (VL.toNNReal + VR.toNNReal) AR = qL * qR
    have hassoc :
        ProbabilityTheory.gaussianPDFReal aBar vBar.toNNReal xMid *
            (qL / ProbabilityTheory.gaussianPDFReal AL VL.toNNReal xMid) *
            (qR / ProbabilityTheory.gaussianPDFReal AR VR.toNNReal xMid) *
            ProbabilityTheory.gaussianPDFReal AL (VL.toNNReal + VR.toNNReal) AR =
          (qL * qR) *
            ((ProbabilityTheory.gaussianPDFReal aBar vBar.toNNReal xMid *
              ProbabilityTheory.gaussianPDFReal AL (VL.toNNReal + VR.toNNReal) AR) /
              (ProbabilityTheory.gaussianPDFReal AL VL.toNNReal xMid *
                ProbabilityTheory.gaussianPDFReal AR VR.toNNReal xMid)) := by ring
    rw [hassoc, ← hmul, div_self (mul_ne_zero hpL_ne hpR_ne), mul_one]

/-- Exact normalized Gaussian density factorization for `chainlessPath`: the product of
standard normal densities of `ξ` times the dyadic Jacobian product equals the joint increment
Gaussian density divided by the marginal endpoint transition density. -/
theorem chainlessPath_pdf_eq (k : ℕ) (x₀ X : ℝ) (a v : Fin (2 ^ k) → ℝ)
    (hv : ∀ i : Fin (2 ^ k), 0 < v i) (ξ : Fin (2 ^ k - 1) → ℝ) :
    (∏ r : Fin (2 ^ k - 1), ProbabilityTheory.gaussianPDFReal 0 1 (ξ r)) *
        dyadicJacobianProduct k v =
      (∏ i : Fin (2 ^ k),
          ProbabilityTheory.gaussianPDFReal (a i) (v i).toNNReal
            (chainlessPath k x₀ X a v ξ i.succ -
              chainlessPath k x₀ X a v ξ i.castSucc)) /
        ProbabilityTheory.gaussianPDFReal (∑ i : Fin (2 ^ k), a i)
          (∑ i : Fin (2 ^ k), v i).toNNReal (X - x₀) := by
  have hprod :
      (∏ r : Fin (2 ^ k - 1), ProbabilityTheory.gaussianPDFReal 0 1 (ξ r)) =
        ∏ r : Fin (2 ^ k - 1),
          ProbabilityTheory.gaussianPDFReal 0 1 (dyadicTreeToVec ((dyadicTreeEquiv k).symm ξ) r) :=
    Fintype.prod_congr _ _ fun r ↦ by
      have hr : dyadicTreeToVec ((dyadicTreeEquiv k).symm ξ) r = ξ r :=
        congr_fun ((dyadicTreeEquiv k).apply_symm_apply ξ) r
      rw [hr]
  rw [hprod, chainlessPath_apply]
  exact dyadicInterpolatePath_pdf_eq x₀ X a v hv ((dyadicTreeEquiv k).symm ξ)

end Papers.arxiv_0905_2181
end
