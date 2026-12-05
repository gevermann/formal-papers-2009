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

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_0905_2181.ChainlessPathSampling

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Iterative Nonlinear Chainless Path Sampling and Banach Fixed-Point Convergence

Formalizes the nonlinear fixed-point path iteration, coupled exponential path-weight factorization
at fixed points, and Banach fixed-point contraction and convergence theorems (both constant
variance and state-dependent variable variance for balanced implicit discretizations) from
Section 2 of Chorin and Tu, *"Non-Bayesian particle filters"* (`arXiv:0905.2181v1`,
`CT09regular.tex`), under standard Lean axioms.

## Main declarations

* `nonlinearPathIterate`, `nonlinearPathIterate_fixedPoint_zero`,
  `nonlinearPathIterate_fixedPoint_last`, `nonlinearPathIterate_fixedPoint_exp`,
  `nonlinearPathIterate_fixedPoint_balancedImplicit_exp`, and
  `nonlinearPathIterate_fixedPoint_balancedImplicit_exp_of_hasDerivAt`.
* `chainlessPathBound`, `chainlessPath_norm_le`, `chainlessPath_sub_le`,
  `contractingWith_nonlinearPathIterate_var`, `existsUnique_fixedPoint_nonlinearPathIterate_var`,
  and `existsUnique_fixedPoint_balancedImplicit_var`.
* `chainlessPath_sub_le_of_const_var`, `contractingWith_nonlinearPathIterate`,
  `existsUnique_fixedPoint_nonlinearPathIterate`, `existsUnique_fixedPoint_eulerDrift`, `sinDrift`,
  `lipschitzWith_sinDrift`, `existsUnique_fixedPoint_sinDrift`, and
  `existsUnique_fixedPoint_sinDrift_balancedImplicit`.

## Source correspondence

* `CT09regular.tex` (Section 2, lines 191–233): iterative path
  sampling (Eq. (4) for $f' \ne 0$) and Lipschitz contraction of the path iteration.
-/

@[expose] public section

open ProbabilityTheory Real Finset
open scoped NNReal

namespace Papers.arxiv_0905_2181

/-! ### 1. Iterative Nonlinear Path Solver and Fixed-Point Action Factorization -/

/-- Single nonlinear fixed-point iteration step updating a discrete path `x` by re-evaluating
`aMap x` and `vMap x` along `x` and applying `chainlessPath` with fixed innovations `ξ`. -/
noncomputable def nonlinearPathIterate (k : ℕ) (x₀ X : ℝ)
    (aMap vMap : (Fin (2 ^ k + 1) → ℝ) → Fin (2 ^ k) → ℝ)
    (ξ : Fin (2 ^ k - 1) → ℝ) (x : Fin (2 ^ k + 1) → ℝ) : Fin (2 ^ k + 1) → ℝ :=
  chainlessPath k x₀ X (aMap x) (vMap x) ξ

/-- Definitional unfolding of `nonlinearPathIterate`. -/
lemma nonlinearPathIterate_def (k : ℕ) (x₀ X : ℝ)
    (aMap vMap : (Fin (2 ^ k + 1) → ℝ) → Fin (2 ^ k) → ℝ)
    (ξ : Fin (2 ^ k - 1) → ℝ) (x : Fin (2 ^ k + 1) → ℝ) :
    nonlinearPathIterate k x₀ X aMap vMap ξ x = chainlessPath k x₀ X (aMap x) (vMap x) ξ := rfl

/-- Evaluation of `nonlinearPathIterate`. -/
@[simp, grind =]
lemma nonlinearPathIterate_apply (k : ℕ) (x₀ X : ℝ)
    (aMap vMap : (Fin (2 ^ k + 1) → ℝ) → Fin (2 ^ k) → ℝ)
    (ξ : Fin (2 ^ k - 1) → ℝ) (x : Fin (2 ^ k + 1) → ℝ) :
    nonlinearPathIterate k x₀ X aMap vMap ξ x = chainlessPath k x₀ X (aMap x) (vMap x) ξ := rfl

/-- Any fixed point of `nonlinearPathIterate` satisfies the initial condition `x 0 = x₀`. -/
theorem nonlinearPathIterate_fixedPoint_zero (k : ℕ) (x₀ X : ℝ)
    (aMap vMap : (Fin (2 ^ k + 1) → ℝ) → Fin (2 ^ k) → ℝ) (ξ : Fin (2 ^ k - 1) → ℝ)
    {x : Fin (2 ^ k + 1) → ℝ} (hfix : nonlinearPathIterate k x₀ X aMap vMap ξ x = x) : x 0 = x₀ :=
  by rw [← hfix, nonlinearPathIterate_apply, chainlessPath_zero]

/-- Any fixed point of `nonlinearPathIterate` satisfies `x (Fin.last (2 ^ k)) = X`. -/
theorem nonlinearPathIterate_fixedPoint_last (k : ℕ) (x₀ X : ℝ)
    (aMap vMap : (Fin (2 ^ k + 1) → ℝ) → Fin (2 ^ k) → ℝ) (ξ : Fin (2 ^ k - 1) → ℝ)
    {x : Fin (2 ^ k + 1) → ℝ} (hfix : nonlinearPathIterate k x₀ X aMap vMap ξ x = x) :
    x (Fin.last (2 ^ k)) = X := by rw [← hfix, nonlinearPathIterate_apply, chainlessPath_last]

/-- Coupled exponential path-weight factorization at any fixed point of `nonlinearPathIterate`. -/
theorem nonlinearPathIterate_fixedPoint_exp (k : ℕ) (x₀ X : ℝ)
    (aMap vMap : (Fin (2 ^ k + 1) → ℝ) → Fin (2 ^ k) → ℝ) (ξ : Fin (2 ^ k - 1) → ℝ)
    {x : Fin (2 ^ k + 1) → ℝ} (hfix : nonlinearPathIterate k x₀ X aMap vMap ξ x = x)
    (hv : ∀ i : Fin (2 ^ k), 0 < vMap x i) :
    Real.exp (-(∑ r : Fin (2 ^ k - 1), ξ r ^ 2) / 2) *
        Real.exp (-(X - x₀ - ∑ i : Fin (2 ^ k), aMap x i) ^ 2 /
          (2 * ∑ i : Fin (2 ^ k), vMap x i)) =
      Real.exp (-∑ i : Fin (2 ^ k),
        (x i.succ - x i.castSucc - aMap x i) ^ 2 / (2 * vMap x i)) := by
  simpa only [← nonlinearPathIterate_apply, hfix] using
    chainlessPath_exp_eq k x₀ X (aMap x) (vMap x) hv ξ

/-- Balanced-implicit coupled path-action factorization at a fixed point of
`nonlinearPathIterate`. -/
theorem nonlinearPathIterate_fixedPoint_balancedImplicit_exp (k : ℕ) (x₀ X : ℝ)
    (f : ℝ → ℝ → ℝ) {σ δ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (ξ : Fin (2 ^ k - 1) → ℝ)
    {x : Fin (2 ^ k + 1) → ℝ}
    (hfix : nonlinearPathIterate k x₀ X
      (fun y i ↦ balancedImplicitDrift f δ i (y i.castSucc))
      (fun y i ↦ balancedImplicitVar f σ δ i (y i.castSucc)) ξ x = x)
    (h1 : ∀ i : Fin (2 ^ k), 1 - δ * deriv (fun z ↦ f z (i * δ)) (x i.castSucc) ≠ 0) :
    Real.exp (-(∑ r : Fin (2 ^ k - 1), ξ r ^ 2) / 2) *
        Real.exp (-(X - x₀ -
            ∑ i : Fin (2 ^ k), balancedImplicitDrift f δ i (x i.castSucc)) ^ 2 /
          (2 * ∑ i : Fin (2 ^ k), balancedImplicitVar f σ δ i (x i.castSucc))) =
      Real.exp (-∑ i : Fin (2 ^ k), balancedImplicitAction f σ δ i (x i.castSucc) (x i.succ)) := by
  have hv := fun i : Fin (2 ^ k) ↦ balancedImplicitVar_pos f hσ hδ i (x i.castSucc) (h1 i)
  rw [nonlinearPathIterate_fixedPoint_exp k x₀ X _ _ ξ hfix hv]
  congr 1; rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg Neg.neg
    (balancedImplicitAction_eq f σ δ i (x i.castSucc) (x i.succ) (h1 i) hσ.ne' hδ.ne').symm

/-- Explicit-derivative variant of `nonlinearPathIterate_fixedPoint_balancedImplicit_exp` when
`fx` supplies `HasDerivAt (fun z ↦ f z (i * δ))` along `x`. -/
theorem nonlinearPathIterate_fixedPoint_balancedImplicit_exp_of_hasDerivAt (k : ℕ) (x₀ X : ℝ)
    (f fx : ℝ → ℝ → ℝ) {σ δ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (ξ : Fin (2 ^ k - 1) → ℝ)
    {x : Fin (2 ^ k + 1) → ℝ}
    (hfix : nonlinearPathIterate k x₀ X
      (fun y i ↦ balancedImplicitDrift f δ i (y i.castSucc))
      (fun y i ↦ balancedImplicitVar f σ δ i (y i.castSucc)) ξ x = x)
    (hfx : ∀ i : Fin (2 ^ k),
      HasDerivAt (fun z ↦ f z (i * δ)) (fx (x i.castSucc) (i * δ)) (x i.castSucc))
    (h1 : ∀ i : Fin (2 ^ k), 1 - δ * fx (x i.castSucc) (i * δ) ≠ 0) :
    Real.exp (-(∑ r : Fin (2 ^ k - 1), ξ r ^ 2) / 2) *
        Real.exp (-(X - x₀ -
            ∑ i : Fin (2 ^ k), balancedImplicitDrift f δ i (x i.castSucc)) ^ 2 /
          (2 * ∑ i : Fin (2 ^ k), balancedImplicitVar f σ δ i (x i.castSucc))) =
      Real.exp (-∑ i : Fin (2 ^ k),
        ((1 - δ * fx (x i.castSucc) (i * δ)) * (x i.succ - x i.castSucc) -
          f (x i.castSucc) (i * δ) * δ) ^ 2 / (2 * σ * δ)) := by
  have h1' : ∀ i : Fin (2 ^ k), 1 - δ * deriv (fun z ↦ f z (i * δ)) (x i.castSucc) ≠ 0 :=
    fun i ↦ by rw [(hfx i).deriv]; exact h1 i
  rw [nonlinearPathIterate_fixedPoint_balancedImplicit_exp k x₀ X f hσ hδ ξ hfix h1']
  congr 1; rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg Neg.neg
    (balancedImplicitAction_eq_of_hasDerivAt f fx σ δ i (x i.castSucc) (x i.succ) (hfx i))

/-! ### 2. Variable-Variance Perturbation Bound and Banach Contraction -/

private lemma dyadicHalf_norm_le {k : ℕ} (a₁ a₂ : Fin (2 ^ (k + 1)) → ℝ) :
    ‖WithLp.toLp ⊤ (dyadicLeftHalf a₁ - dyadicLeftHalf a₂)‖ ≤ ‖WithLp.toLp ⊤ (a₁ - a₂)‖ ∧
      ‖WithLp.toLp ⊤ (dyadicRightHalf a₁ - dyadicRightHalf a₂)‖ ≤ ‖WithLp.toLp ⊤ (a₁ - a₂)‖ := by
  constructor <;> rw [PiLp.norm_eq_ciSup] <;> refine ciSup_le fun i ↦ ?_
  · simpa [dyadicLeftHalf_apply] using PiLp.norm_apply_le (WithLp.toLp ⊤ (a₁ - a₂))
      ⟨i.val, by have := Nat.two_pow_pos k; rw [Nat.pow_succ]; omega⟩
  · simpa [dyadicRightHalf_apply] using PiLp.norm_apply_le (WithLp.toLp ⊤ (a₁ - a₂))
      ⟨2 ^ k + i.val, by rw [Nat.pow_succ]; omega⟩

private lemma abs_sum_dyadicHalf_sub_le {k : ℕ} (u₁ u₂ : Fin (2 ^ k) → ℝ) {M : ℝ}
    (hM : ‖WithLp.toLp ⊤ (u₁ - u₂)‖ ≤ M) :
    |∑ i : Fin (2 ^ k), (u₁ i - u₂ i)| ≤ (2 ^ k : ℝ) * M :=
  (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ ↦
      (PiLp.norm_apply_le (WithLp.toLp ⊤ (u₁ - u₂)) i).trans hM).trans_eq (by simp))

/-- Explicit uniform node-amplitude bound for `chainlessPath` at dyadic depth `k` when
`|a i| ≤ aMax`, `v i ≤ vMax`, and `|ξ r| ≤ R`. -/
noncomputable def chainlessPathBound (k : ℕ) (x₀ X aMax vMax R : ℝ) : ℝ :=
  max |x₀| |X| + ((2 ^ k : ℝ) - 1) * aMax + ((2 ^ k : ℝ) - 1) * Real.sqrt (vMax / 2) * R

/-- Definitional unfolding of `chainlessPathBound`. -/
lemma chainlessPathBound_def (k : ℕ) (x₀ X aMax vMax R : ℝ) :
    chainlessPathBound k x₀ X aMax vMax R =
      max |x₀| |X| + ((2 ^ k : ℝ) - 1) * aMax +
        ((2 ^ k : ℝ) - 1) * Real.sqrt (vMax / 2) * R := rfl

/-- Evaluation of `chainlessPathBound`. -/
@[simp, grind =]
lemma chainlessPathBound_apply (k : ℕ) (x₀ X aMax vMax R : ℝ) :
    chainlessPathBound k x₀ X aMax vMax R =
      max |x₀| |X| + ((2 ^ k : ℝ) - 1) * aMax +
        ((2 ^ k : ℝ) - 1) * Real.sqrt (vMax / 2) * R := rfl

private def dyadicTreeBound : {k : ℕ} → DyadicTree k → ℝ → Prop
  | 0, .leaf, _ => True
  | _ + 1, .node ξ tL tR, R => |ξ| ≤ R ∧ dyadicTreeBound tL R ∧ dyadicTreeBound tR R

private lemma dyadicTreeBound_of_abs_le :
    ∀ {k : ℕ} {ξ : Fin (2 ^ k - 1) → ℝ} {R : ℝ},
      (∀ r : Fin (2 ^ k - 1), |ξ r| ≤ R) → dyadicTreeBound ((dyadicTreeEquiv k).symm ξ) R
  | 0, _, _, _ => trivial
  | k + 1, ξ, _, hξ => by
    rw [dyadicTreeEquiv_symm_apply, dyadicTreeOfVec_succ]; refine ⟨hξ _, ?_, ?_⟩
    · simpa only [dyadicTreeEquiv_symm_apply] using dyadicTreeBound_of_abs_le (k := k) fun j ↦
        hξ ⟨j.val + 1, by have := Nat.one_le_two_pow (n := k); omega⟩
    · simpa only [dyadicTreeEquiv_symm_apply] using dyadicTreeBound_of_abs_le (k := k) fun j ↦
        hξ ⟨j.val + 2 ^ k, by have := Nat.one_le_two_pow (n := k); rw [Nat.pow_succ]; omega⟩

private lemma abs_gaussianFusionMean_le {AL VL AR VR : ℝ} (hVL : 0 < VL) (hVR : 0 < VR) :
    |gaussianFusionMean AL VL AR VR| ≤ max |AL| |AR| := by
  rw [gaussianFusionMean_apply, abs_div, abs_of_pos (by positivity : 0 < VL + VR),
    div_le_iff₀ (by positivity)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hVR, abs_of_pos hVL]
  exact (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hVR.le)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hVL.le)).trans_eq (by ring)

private lemma gaussianFusionVar_le_half {VL VR M : ℝ} (hVL : 0 < VL) (hVR : 0 < VR)
    (hL : VL ≤ M) (hR : VR ≤ M) : gaussianFusionVar VL VR ≤ M / 2 := by
  rw [gaussianFusionVar_apply, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

private lemma half_le_gaussianFusionVar {VL VR m : ℝ} (hm : 0 < m)
    (hL : m ≤ VL) (hR : m ≤ VR) : m / 2 ≤ gaussianFusionVar VL VR := by
  rw [gaussianFusionVar_apply, div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith

private lemma sqrt_two_pow_le (k : ℕ) : Real.sqrt (2 ^ k : ℝ) ≤ (2 ^ k : ℝ) := by
  have h1 : (1 : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.one_le_two_pow (n := k)
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩

private lemma one_le_sqrt_two_pow (k : ℕ) : (1 : ℝ) ≤ Real.sqrt (2 ^ k : ℝ) :=
  Real.one_le_sqrt.mpr (by exact_mod_cast Nat.one_le_two_pow (n := k))

private lemma abs_dyadicMidpoint_le {k : ℕ} (x₀ X ξ₀ : ℝ) (a v : Fin (2 ^ (k + 1)) → ℝ)
    {aMax vMax R : ℝ} (ha : ∀ i, |a i| ≤ aMax) (hv : ∀ i, 0 < v i ∧ v i ≤ vMax)
    (hξ₀ : |ξ₀| ≤ R) :
    |gaussianFusionMean (x₀ + ∑ i, dyadicLeftHalf a i) (∑ i, dyadicLeftHalf v i)
        (X - ∑ i, dyadicRightHalf a i) (∑ i, dyadicRightHalf v i) +
        Real.sqrt (gaussianFusionVar (∑ i, dyadicLeftHalf v i) (∑ i, dyadicRightHalf v i)) * ξ₀| ≤
      max |x₀| |X| + (2 ^ k : ℝ) * aMax + (2 ^ k : ℝ) * Real.sqrt (vMax / 2) * R := by
  set VL := ∑ i, dyadicLeftHalf v i; set VR := ∑ i, dyadicRightHalf v i
  have hVL_pos : 0 < VL := Finset.sum_pos (fun _ _ ↦ (hv _).1) Finset.univ_nonempty
  have hVR_pos : 0 < VR := Finset.sum_pos (fun _ _ ↦ (hv _).1) Finset.univ_nonempty
  have hVL_le : VL ≤ (2 ^ k : ℝ) * vMax :=
    (Finset.sum_le_sum fun (i : Fin (2 ^ k)) _ ↦ (hv _).2).trans_eq (by simp)
  have hVR_le : VR ≤ (2 ^ k : ℝ) * vMax :=
    (Finset.sum_le_sum fun (i : Fin (2 ^ k)) _ ↦ (hv _).2).trans_eq (by simp)
  have hAL : |x₀ + ∑ i, dyadicLeftHalf a i| ≤ max |x₀| |X| + (2 ^ k : ℝ) * aMax :=
    (abs_add_le _ _).trans ((add_le_add (le_max_left |x₀| |X|)
      ((abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ ha _))).trans_eq (by simp))
  have hAR : |X - ∑ i, dyadicRightHalf a i| ≤ max |x₀| |X| + (2 ^ k : ℝ) * aMax := by
    rw [sub_eq_add_neg]; exact (abs_add_le _ _).trans ((add_le_add (le_max_right |x₀| |X|)
      ((abs_neg _).trans_le ((abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ ↦ ha _)))).trans_eq (by simp))
  have hmean := (abs_gaussianFusionMean_le hVL_pos hVR_pos).trans (max_le hAL hAR)
  have hvBar_le : gaussianFusionVar VL VR ≤ (2 ^ k : ℝ) * (vMax / 2) := by
    simpa [mul_div_assoc] using gaussianFusionVar_le_half hVL_pos hVR_pos hVL_le hVR_le
  have hvBar_sqrt := (Real.sqrt_le_sqrt hvBar_le).trans ((Real.sqrt_mul (by positivity) _).trans_le
    (mul_le_mul_of_nonneg_right (sqrt_two_pow_le k) (Real.sqrt_nonneg _)))
  have hnoise : |Real.sqrt (gaussianFusionVar VL VR) * ξ₀| ≤
      (2 ^ k : ℝ) * Real.sqrt (vMax / 2) * R := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul hvBar_sqrt hξ₀ (abs_nonneg _) (by positivity)
  exact (abs_add_le _ _).trans (add_le_add hmean hnoise)

private lemma abs_dyadicInterpolatePath_le {k : ℕ} (t : DyadicTree k) (x₀ X : ℝ)
    (a v : Fin (2 ^ k) → ℝ) {aMax vMax R : ℝ} (haMax : 0 ≤ aMax) (hR : 0 ≤ R)
    (ha : ∀ i, |a i| ≤ aMax) (hv : ∀ i, 0 < v i ∧ v i ≤ vMax)
    (ht : dyadicTreeBound t R) (m : Fin (2 ^ k + 1)) :
    |dyadicInterpolatePath k x₀ X a v t m| ≤ chainlessPathBound k x₀ X aMax vMax R := by
  induction t generalizing x₀ X with
  | leaf => rw [chainlessPathBound_apply]; fin_cases m <;> simp [dyadicInterpolatePath_zero]
  | @node k ξ₀ tL tR ihL ihR =>
    obtain ⟨hξ₀, htL, htR⟩ := ht; rw [dyadicInterpolatePath_succ]; dsimp only
    have hxMid := abs_dyadicMidpoint_le x₀ X ξ₀ a v ha hv hξ₀
    have hpow_succ : (2 ^ (k + 1) : ℝ) = (2 ^ k : ℝ) + (2 ^ k : ℝ) := by rw [pow_succ]; ring
    simp only [glueDyadicPath_apply]; split_ifs with hm
    · refine (ihL x₀ _ (dyadicLeftHalf a) (dyadicLeftHalf v) (fun _ ↦ ha _) (fun _ ↦ hv _) htL
        ⟨m.val, by omega⟩).trans ?_
      rw [chainlessPathBound_apply, chainlessPathBound_apply, hpow_succ]
      have hmax := max_le ((le_max_left |x₀| |X|).trans (le_add_of_nonneg_right (by positivity))
        |>.trans (le_add_of_nonneg_right (by positivity))) hxMid
      linarith
    · refine (ihR _ X (dyadicRightHalf a) (dyadicRightHalf v) (fun _ ↦ ha _) (fun _ ↦ hv _) htR
        ⟨m.val - 2 ^ k, by rw [Nat.pow_succ] at *; omega⟩).trans ?_
      rw [chainlessPathBound_apply, chainlessPathBound_apply, hpow_succ]
      have hmax := max_le hxMid ((le_max_right |x₀| |X|).trans
        (le_add_of_nonneg_right (by positivity)) |>.trans (le_add_of_nonneg_right (by positivity)))
      linarith

/-- Uniform sup-norm bound on `chainlessPath k x₀ X a v ξ` when `|a i| ≤ aMax`,
`0 < v i ≤ vMax`, and `|ξ r| ≤ R` (`0 ≤ R`). -/
theorem chainlessPath_norm_le (k : ℕ) (x₀ X : ℝ) (a v : Fin (2 ^ k) → ℝ)
    {aMax vMax R : ℝ} (hR : 0 ≤ R) (ha : ∀ i : Fin (2 ^ k), |a i| ≤ aMax)
    (hv : ∀ i : Fin (2 ^ k), 0 < v i ∧ v i ≤ vMax)
    {ξ : Fin (2 ^ k - 1) → ℝ} (hξ : ∀ r : Fin (2 ^ k - 1), |ξ r| ≤ R) :
    ‖WithLp.toLp ⊤ (chainlessPath k x₀ X a v ξ)‖ ≤ chainlessPathBound k x₀ X aMax vMax R := by
  have haMax : 0 ≤ aMax := (abs_nonneg _).trans (ha ⟨0, Nat.two_pow_pos k⟩)
  rw [PiLp.norm_eq_ciSup]
  exact ciSup_le fun m ↦ by
    simpa [chainlessPath_apply] using abs_dyadicInterpolatePath_le
      ((dyadicTreeEquiv k).symm ξ) x₀ X a v haMax hR ha hv (dyadicTreeBound_of_abs_le hξ) m

private lemma abs_gaussianFusionMean_sub_le {AL₁ VL₁ AR₁ VR₁ AL₂ VL₂ AR₂ VR₂ S dV m : ℝ}
    (hm : 0 < m) (hdV : 0 ≤ dV) (hVL₁ : m ≤ VL₁) (hVR₁ : m ≤ VR₁)
    (hVL₂ : 0 < VL₂) (hVR₂ : 0 < VR₂) (hAL : |AL₁ - AL₂| ≤ S) (hAR : |AR₁ - AR₂| ≤ S)
    (hVL : |VL₁ - VL₂| ≤ dV) (hVR : |VR₁ - VR₂| ≤ dV) :
    |gaussianFusionMean AL₁ VL₁ AR₁ VR₁ - gaussianFusionMean AL₂ VL₂ AR₂ VR₂| ≤
      S + (dV / (2 * m)) * |AL₂ - AR₂| := by
  have hVL₁_pos : 0 < VL₁ := hm.trans_le hVL₁; have hVR₁_pos : 0 < VR₁ := hm.trans_le hVR₁
  have hV₁_pos : 0 < VL₁ + VR₁ := by positivity
  have hV₂_pos : 0 < VL₂ + VR₂ := by positivity
  let w₁ := VR₁ / (VL₁ + VR₁); let w₂ := VR₂ / (VL₂ + VR₂)
  have hw₁_nn : 0 ≤ w₁ := div_nonneg hVR₁_pos.le hV₁_pos.le
  have h1w₁_nn : 0 ≤ 1 - w₁ := by
    rw [show 1 - w₁ = VL₁ / (VL₁ + VR₁) by dsimp only [w₁]; field_simp; ring]
    exact div_nonneg hVL₁_pos.le hV₁_pos.le
  have hconv : |w₁ * (AL₁ - AL₂) + (1 - w₁) * (AR₁ - AR₂)| ≤ S := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hw₁_nn, abs_of_nonneg h1w₁_nn]
    exact (add_le_add (mul_le_mul_of_nonneg_left hAL hw₁_nn)
      (mul_le_mul_of_nonneg_left hAR h1w₁_nn)).trans_eq (by ring)
  have hw_sub : |w₁ - w₂| ≤ dV / (2 * m) := by
    rw [show w₁ - w₂ = (VL₂ * (VR₁ - VR₂) - VR₂ * (VL₁ - VL₂)) / ((VL₁ + VR₁) * (VL₂ + VR₂)) by
      dsimp only [w₁, w₂]; field_simp; ring,
      abs_div, abs_of_pos (mul_pos hV₁_pos hV₂_pos),
      div_le_div_iff₀ (mul_pos hV₁_pos hV₂_pos) (by positivity)]
    have hnum : |VL₂ * (VR₁ - VR₂) - VR₂ * (VL₁ - VL₂)| ≤ (VL₂ + VR₂) * dV := by
      rw [sub_eq_add_neg]; refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_mul, abs_mul, abs_of_pos hVL₂, abs_of_pos hVR₂]
      exact (add_le_add (mul_le_mul_of_nonneg_left hVR hVL₂.le)
        (mul_le_mul_of_nonneg_left hVL hVR₂.le)).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_right hnum (by positivity)).trans
      ((mul_le_mul_of_nonneg_left (by linarith : 2 * m ≤ VL₁ + VR₁)
        (mul_nonneg hV₂_pos.le hdV)).trans_eq (by ring))
  rw [show gaussianFusionMean AL₁ VL₁ AR₁ VR₁ - gaussianFusionMean AL₂ VL₂ AR₂ VR₂ =
      (w₁ * (AL₁ - AL₂) + (1 - w₁) * (AR₁ - AR₂)) + (w₁ - w₂) * (AL₂ - AR₂) by
    dsimp only [w₁, w₂]; rw [gaussianFusionMean_apply, gaussianFusionMean_apply]; field_simp; ring]
  refine (abs_add_le _ _).trans (add_le_add hconv ?_)
  rw [abs_mul]; exact mul_le_mul_of_nonneg_right hw_sub (abs_nonneg _)

private lemma abs_sqrt_gaussianFusionVar_sub_le {VL₁ VR₁ VL₂ VR₂ m dV : ℝ}
    (hm : 0 < m) (hdV : 0 ≤ dV) (hVL₁ : m ≤ VL₁) (hVR₁ : m ≤ VR₁)
    (hVL₂ : m ≤ VL₂) (hVR₂ : m ≤ VR₂) (hVL : |VL₁ - VL₂| ≤ dV) (hVR : |VR₁ - VR₂| ≤ dV) :
    |Real.sqrt (gaussianFusionVar VL₁ VR₁) - Real.sqrt (gaussianFusionVar VL₂ VR₂)| ≤
      dV / Real.sqrt (2 * m) := by
  have hVL₁_pos : 0 < VL₁ := hm.trans_le hVL₁; have hVR₁_pos : 0 < VR₁ := hm.trans_le hVR₁
  have hVL₂_pos : 0 < VL₂ := hm.trans_le hVL₂; have hVR₂_pos : 0 < VR₂ := hm.trans_le hVR₂
  have hV₁_pos : 0 < VL₁ + VR₁ := by positivity
  have hV₂_pos : 0 < VL₂ + VR₂ := by positivity
  let vBar₁ := gaussianFusionVar VL₁ VR₁; let vBar₂ := gaussianFusionVar VL₂ VR₂
  have hvBar₁_pos : 0 < vBar₁ := gaussianFusionVar_pos hVL₁_pos hVR₁_pos
  have hvBar₂_pos : 0 < vBar₂ := gaussianFusionVar_pos hVL₂_pos hVR₂_pos
  have hvBar_diff : |vBar₁ - vBar₂| ≤ dV := by
    rw [show vBar₁ - vBar₂ = (VL₁ * VL₂ * (VR₁ - VR₂) + VR₁ * VR₂ * (VL₁ - VL₂)) /
        ((VL₁ + VR₁) * (VL₂ + VR₂)) by
      dsimp only [vBar₁, vBar₂]; rw [gaussianFusionVar_apply, gaussianFusionVar_apply]
      field_simp; ring,
      abs_div, abs_of_pos (mul_pos hV₁_pos hV₂_pos), div_le_iff₀ (mul_pos hV₁_pos hV₂_pos)]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (mul_pos hVL₁_pos hVL₂_pos),
      abs_mul, abs_of_pos (mul_pos hVR₁_pos hVR₂_pos)]
    calc VL₁ * VL₂ * |VR₁ - VR₂| + VR₁ * VR₂ * |VL₁ - VL₂|
        ≤ VL₁ * VL₂ * dV + VR₁ * VR₂ * dV := by gcongr
      _ = dV * (VL₁ * VL₂ + VR₁ * VR₂) := by ring
      _ ≤ dV * ((VL₁ + VR₁) * (VL₂ + VR₂)) := mul_le_mul_of_nonneg_left (by nlinarith) hdV
  have hsqrt_sum : Real.sqrt (2 * m) ≤ Real.sqrt vBar₁ + Real.sqrt vBar₂ := by
    have h2 : Real.sqrt (2 * m) = 2 * Real.sqrt (m / 2) := by
      refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
    linarith [h2, Real.sqrt_le_sqrt (half_le_gaussianFusionVar hm hVL₁ hVR₁),
      Real.sqrt_le_sqrt (half_le_gaussianFusionVar hm hVL₂ hVR₂)]
  rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
  have hprod : |Real.sqrt vBar₁ - Real.sqrt vBar₂| * (Real.sqrt vBar₁ + Real.sqrt vBar₂) =
      |vBar₁ - vBar₂| := by
    have hsq : (Real.sqrt vBar₁ - Real.sqrt vBar₂) * (Real.sqrt vBar₁ + Real.sqrt vBar₂) =
        vBar₁ - vBar₂ := by nlinarith [Real.sq_sqrt hvBar₁_pos.le, Real.sq_sqrt hvBar₂_pos.le]
    rw [← hsq, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  exact (mul_le_mul_of_nonneg_left hsqrt_sum (abs_nonneg _)).trans (hprod.trans_le hvBar_diff)

private lemma abs_dyadicInterpolatePath_sub_le {k : ℕ} (t : DyadicTree k)
    (x₀₁ x₀₂ X₁ X₂ : ℝ) (a₁ a₂ v₁ v₂ : Fin (2 ^ k) → ℝ)
    {aMax vMin vMax R B : ℝ} (hvMin : 0 < vMin) (hR : 0 ≤ R)
    (ha₁ : ∀ i : Fin (2 ^ k), |a₁ i| ≤ aMax) (ha₂ : ∀ i : Fin (2 ^ k), |a₂ i| ≤ aMax)
    (hv₁ : ∀ i : Fin (2 ^ k), vMin ≤ v₁ i ∧ v₁ i ≤ vMax)
    (hv₂ : ∀ i : Fin (2 ^ k), vMin ≤ v₂ i ∧ v₂ i ≤ vMax)
    (ht : dyadicTreeBound t R) (hB : chainlessPathBound k x₀₂ X₂ aMax vMax R ≤ B)
    (m : Fin (2 ^ k + 1)) :
    |dyadicInterpolatePath k x₀₁ X₁ a₁ v₁ t m - dyadicInterpolatePath k x₀₂ X₂ a₂ v₂ t m| ≤
      max |x₀₁ - x₀₂| |X₁ - X₂| + (2 ^ k : ℝ) * ‖WithLp.toLp ⊤ (a₁ - a₂)‖ +
        ((2 ^ k : ℝ) - 1) * ((B + aMax) / vMin + R / Real.sqrt (2 * vMin)) *
          ‖WithLp.toLp ⊤ (v₁ - v₂)‖ := by
  induction t generalizing x₀₁ x₀₂ X₁ X₂ with
  | leaf =>
    have hm : 0 ≤ (2 ^ 0 : ℝ) * ‖WithLp.toLp ⊤ (a₁ - a₂)‖ := by positivity
    fin_cases m <;> simp only [dyadicInterpolatePath_zero, Nat.pow_zero]
    · simpa using le_add_of_le_of_nonneg (le_max_left _ _) hm
    · simpa using le_add_of_le_of_nonneg (le_max_right _ _) hm
  | @node k ξ₀ tL tR ihL ihR =>
    obtain ⟨hξ₀, htL, htR⟩ := ht
    have haMax : 0 ≤ aMax := (abs_nonneg _).trans (ha₁ ⟨0, Nat.two_pow_pos (k + 1)⟩)
    have h2k_one : (1 : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.one_le_two_pow (n := k)
    have h2k1_one : (1 : ℝ) ≤ 2 ^ (k + 1) := by exact_mod_cast Nat.one_le_two_pow (n := k + 1)
    have hB_ge : max |x₀₂| |X₂| ≤ B := by
      rw [chainlessPathBound_apply] at hB
      have hnn : 0 ≤ ((2 ^ (k + 1) : ℝ) - 1) * aMax +
          ((2 ^ (k + 1) : ℝ) - 1) * Real.sqrt (vMax / 2) * R :=
        add_nonneg (mul_nonneg (by linarith) haMax)
          (mul_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) hR)
      linarith
    have hB_nonneg : 0 ≤ B := (le_trans (abs_nonneg _) (le_max_left _ _)).trans hB_ge
    rw [dyadicInterpolatePath_succ, dyadicInterpolatePath_succ]; dsimp only
    let aL₁ := dyadicLeftHalf a₁; let aL₂ := dyadicLeftHalf a₂
    let aR₁ := dyadicRightHalf a₁; let aR₂ := dyadicRightHalf a₂
    let vL₁ := dyadicLeftHalf v₁; let vL₂ := dyadicLeftHalf v₂
    let vR₁ := dyadicRightHalf v₁; let vR₂ := dyadicRightHalf v₂
    let VL₁ := ∑ i, vL₁ i; let VL₂ := ∑ i, vL₂ i; let VR₁ := ∑ i, vR₁ i; let VR₂ := ∑ i, vR₂ i
    let AL₁ := x₀₁ + ∑ i, aL₁ i; let AL₂ := x₀₂ + ∑ i, aL₂ i
    let AR₁ := X₁ - ∑ i, aR₁ i; let AR₂ := X₂ - ∑ i, aR₂ i
    let xMid₁ := gaussianFusionMean AL₁ VL₁ AR₁ VR₁ + Real.sqrt (gaussianFusionVar VL₁ VR₁) * ξ₀
    let xMid₂ := gaussianFusionMean AL₂ VL₂ AR₂ VR₂ + Real.sqrt (gaussianFusionVar VL₂ VR₂) * ξ₀
    let E := max |x₀₁ - x₀₂| |X₁ - X₂|
    let Ma := ‖WithLp.toLp ⊤ (a₁ - a₂)‖; let Mv := ‖WithLp.toLp ⊤ (v₁ - v₂)‖
    let C := (B + aMax) / vMin + R / Real.sqrt (2 * vMin)
    have hC_nonneg : 0 ≤ C := by dsimp only [C]; positivity
    obtain ⟨hMaL, hMaR⟩ := dyadicHalf_norm_le a₁ a₂
    obtain ⟨hMvL, hMvR⟩ := dyadicHalf_norm_le v₁ v₂
    have hv_sum {u : Fin (2 ^ k) → ℝ} (hu : ∀ i, vMin ≤ u i) : (2 ^ k : ℝ) * vMin ≤ ∑ i, u i :=
      (by simp : (2 ^ k : ℝ) * vMin = ∑ _ : Fin (2 ^ k), vMin).trans_le
        (Finset.sum_le_sum fun i _ ↦ hu i)
    have hVL₁_ge := hv_sum (u := vL₁) fun _ ↦ (hv₁ _).1
    have hVR₁_ge := hv_sum (u := vR₁) fun _ ↦ (hv₁ _).1
    have hVL₂_ge := hv_sum (u := vL₂) fun _ ↦ (hv₂ _).1
    have hVR₂_ge := hv_sum (u := vR₂) fun _ ↦ (hv₂ _).1
    have hAL_sub : |AL₁ - AL₂| ≤ E + (2 ^ k : ℝ) * Ma := by
      rw [show AL₁ - AL₂ = (x₀₁ - x₀₂) + ∑ i, (aL₁ i - aL₂ i) by
        dsimp only [AL₁, AL₂]; rw [Finset.sum_sub_distrib]; ring]
      exact (abs_add_le _ _).trans
        (add_le_add (le_max_left _ _) (abs_sum_dyadicHalf_sub_le aL₁ aL₂ hMaL))
    have hAR_sub : |AR₁ - AR₂| ≤ E + (2 ^ k : ℝ) * Ma := by
      rw [show AR₁ - AR₂ = (X₁ - X₂) + -∑ i, (aR₁ i - aR₂ i) by
        dsimp only [AR₁, AR₂]; rw [Finset.sum_sub_distrib]; ring]
      refine (abs_add_le _ _).trans ?_; rw [abs_neg]
      exact add_le_add (le_max_right _ _) (abs_sum_dyadicHalf_sub_le aR₁ aR₂ hMaR)
    have hVL_sub : |VL₁ - VL₂| ≤ (2 ^ k : ℝ) * Mv := by
      rw [show VL₁ - VL₂ = ∑ i, (vL₁ i - vL₂ i) from (Finset.sum_sub_distrib _ _).symm]
      exact abs_sum_dyadicHalf_sub_le vL₁ vL₂ hMvL
    have hVR_sub : |VR₁ - VR₂| ≤ (2 ^ k : ℝ) * Mv := by
      rw [show VR₁ - VR₂ = ∑ i, (vR₁ i - vR₂ i) from (Finset.sum_sub_distrib _ _).symm]
      exact abs_sum_dyadicHalf_sub_le vR₁ vR₂ hMvR
    have hgap₂ : |AL₂ - AR₂| ≤ (2 ^ k : ℝ) * (2 * (B + aMax)) := by
      rw [show AL₂ - AR₂ = (x₀₂ + -X₂) + ∑ i : Fin (2 ^ (k + 1)), a₂ i by
        dsimp only [AL₂, AR₂, aL₂, aR₂]; rw [dyadicHalf_sum a₂]; ring]
      have hsub : |x₀₂ + -X₂| ≤ 2 * B := (abs_add_le _ _).trans
        (by rw [abs_neg]; linarith [(le_max_left _ _).trans hB_ge, (le_max_right _ _).trans hB_ge])
      have hsuma : |∑ i : Fin (2 ^ (k + 1)), a₂ i| ≤ (2 ^ (k + 1) : ℝ) * aMax :=
        (abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ ha₂ i).trans_eq (by simp))
      have hpow : (2 ^ (k + 1) : ℝ) = 2 * (2 ^ k : ℝ) := by rw [pow_succ]; ring
      exact ((abs_add_le _ _).trans (add_le_add hsub hsuma)).trans
        (by rw [hpow]; nlinarith)
    have hm_pos : 0 < (2 ^ k : ℝ) * vMin := by positivity
    have hdV_nn : 0 ≤ (2 ^ k : ℝ) * Mv := mul_nonneg (by positivity) (norm_nonneg _)
    have hmean_sub : |gaussianFusionMean AL₁ VL₁ AR₁ VR₁ - gaussianFusionMean AL₂ VL₂ AR₂ VR₂| ≤
        E + (2 ^ k : ℝ) * Ma + (2 ^ k : ℝ) * ((B + aMax) / vMin) * Mv := by
      have hstep := abs_gaussianFusionMean_sub_le hm_pos hdV_nn hVL₁_ge hVR₁_ge
        (hm_pos.trans_le hVL₂_ge) (hm_pos.trans_le hVR₂_ge) hAL_sub hAR_sub hVL_sub hVR_sub
      have h2k_ne : (2 ^ k : ℝ) ≠ 0 := by positivity
      have hvMin_ne : vMin ≠ 0 := hvMin.ne'
      have hmul := (mul_le_mul_of_nonneg_left hgap₂
        (div_nonneg hdV_nn (by positivity : 0 ≤ 2 * ((2 ^ k : ℝ) * vMin)))).trans_eq
        (by field_simp : (((2 ^ k : ℝ) * Mv) / (2 * ((2 ^ k : ℝ) * vMin))) *
          ((2 ^ k : ℝ) * (2 * (B + aMax))) = (2 ^ k : ℝ) * ((B + aMax) / vMin) * Mv)
      linarith
    have hsqrt_sub :
        |(Real.sqrt (gaussianFusionVar VL₁ VR₁) - Real.sqrt (gaussianFusionVar VL₂ VR₂)) * ξ₀| ≤
          (2 ^ k : ℝ) * (R / Real.sqrt (2 * vMin)) * Mv := by
      have hstep := abs_sqrt_gaussianFusionVar_sub_le hm_pos hdV_nn
        hVL₁_ge hVR₁_ge hVL₂_ge hVR₂_ge hVL_sub hVR_sub
      have hden_le : Real.sqrt (2 * vMin) ≤ Real.sqrt (2 * ((2 ^ k : ℝ) * vMin)) := by
        calc Real.sqrt (2 * vMin) = 1 * Real.sqrt (2 * vMin) := (one_mul _).symm
          _ ≤ Real.sqrt (2 ^ k : ℝ) * Real.sqrt (2 * vMin) :=
              mul_le_mul_of_nonneg_right (one_le_sqrt_two_pow k) (Real.sqrt_nonneg _)
          _ = Real.sqrt (2 * ((2 ^ k : ℝ) * vMin)) := by
              rw [← Real.sqrt_mul (by positivity)]; ring_nf
      have hstep' := hstep.trans
        (div_le_div_of_nonneg_left hdV_nn (Real.sqrt_pos.mpr (by positivity)) hden_le)
      rw [abs_mul]
      exact (mul_le_mul hstep' hξ₀ (abs_nonneg _)
        (div_nonneg hdV_nn (Real.sqrt_nonneg _))).trans_eq (by ring)
    have hxMid_sub : |xMid₁ - xMid₂| ≤ E + (2 ^ k : ℝ) * Ma + (2 ^ k : ℝ) * C * Mv := by
      rw [show xMid₁ - xMid₂ =
          (gaussianFusionMean AL₁ VL₁ AR₁ VR₁ - gaussianFusionMean AL₂ VL₂ AR₂ VR₂) +
            (Real.sqrt (gaussianFusionVar VL₁ VR₁) - Real.sqrt (gaussianFusionVar VL₂ VR₂)) *
              ξ₀ by dsimp only [xMid₁, xMid₂]; ring]
      exact (abs_add_le _ _).trans ((add_le_add hmean_sub hsqrt_sub).trans_eq
        (by dsimp only [C]; ring))
    have hxMid₂_le := abs_dyadicMidpoint_le x₀₂ X₂ ξ₀ a₂ v₂ ha₂
      (fun i ↦ ⟨hvMin.trans_le (hv₂ i).1, (hv₂ i).2⟩) hξ₀
    have hpow_succ : (2 ^ (k + 1) : ℝ) = (2 ^ k : ℝ) + (2 ^ k : ℝ) := by rw [pow_succ]; ring
    have hBL : chainlessPathBound k x₀₂ xMid₂ aMax vMax R ≤ B := by
      rw [chainlessPathBound_apply]; rw [chainlessPathBound_apply, hpow_succ] at hB
      have hmax := max_le ((le_max_left |x₀₂| |X₂|).trans (le_add_of_nonneg_right (by positivity))
        |>.trans (le_add_of_nonneg_right (by positivity))) hxMid₂_le
      linarith
    have hBR : chainlessPathBound k xMid₂ X₂ aMax vMax R ≤ B := by
      rw [chainlessPathBound_apply]; rw [chainlessPathBound_apply, hpow_succ] at hB
      have hmax := max_le hxMid₂_le ((le_max_right |x₀₂| |X₂|).trans
        (le_add_of_nonneg_right (by positivity)) |>.trans (le_add_of_nonneg_right (by positivity)))
      linarith
    have hMaMv_nn : 0 ≤ (2 ^ k : ℝ) * Ma + (2 ^ k : ℝ) * C * Mv :=
      add_nonneg (mul_nonneg (by positivity) (norm_nonneg _))
        (mul_nonneg (mul_nonneg (by positivity) hC_nonneg) (norm_nonneg _))
    simp only [glueDyadicPath_apply]; split_ifs with hm
    · have hstepL := ihL x₀₁ x₀₂ xMid₁ xMid₂ aL₁ aL₂ vL₁ vL₂
        (fun _ ↦ ha₁ _) (fun _ ↦ ha₂ _) (fun _ ↦ hv₁ _) (fun _ ↦ hv₂ _) htL hBL ⟨m.val, by omega⟩
      exact hstepL.trans ((add_le_add (add_le_add
        (max_le (by linarith [le_max_left |x₀₁ - x₀₂| |X₁ - X₂|]) hxMid_sub)
        (mul_le_mul_of_nonneg_left hMaL (by positivity)))
        (mul_le_mul_of_nonneg_left hMvL (mul_nonneg (by linarith) hC_nonneg))).trans_eq
        (by rw [hpow_succ]; ring))
    · have hstepR := ihR xMid₁ xMid₂ X₁ X₂ aR₁ aR₂ vR₁ vR₂
        (fun _ ↦ ha₁ _) (fun _ ↦ ha₂ _) (fun _ ↦ hv₁ _) (fun _ ↦ hv₂ _) htR hBR
        ⟨m.val - 2 ^ k, by rw [Nat.pow_succ] at *; omega⟩
      exact hstepR.trans ((add_le_add (add_le_add
        (max_le hxMid_sub (by linarith [le_max_right |x₀₁ - x₀₂| |X₁ - X₂|]))
        (mul_le_mul_of_nonneg_left hMaR (by positivity)))
        (mul_le_mul_of_nonneg_left hMvR (mul_nonneg (by linarith) hC_nonneg))).trans_eq
        (by rw [hpow_succ]; ring))

/-- General variable-variance sup-norm perturbation bound for `chainlessPath` with respect to
both the increment drift vector `a` and the increment variance vector `v` on `|ξ r| ≤ R`. -/
theorem chainlessPath_sub_le (k : ℕ) (x₀ X : ℝ)
    (a₁ a₂ v₁ v₂ : PiLp ⊤ (fun _ : Fin (2 ^ k) ↦ ℝ))
    {aMax vMin vMax R : ℝ} (hvMin : 0 < vMin) (hR : 0 ≤ R)
    (ha₁ : ∀ i : Fin (2 ^ k), |a₁ i| ≤ aMax) (ha₂ : ∀ i : Fin (2 ^ k), |a₂ i| ≤ aMax)
    (hv₁ : ∀ i : Fin (2 ^ k), vMin ≤ v₁ i ∧ v₁ i ≤ vMax)
    (hv₂ : ∀ i : Fin (2 ^ k), vMin ≤ v₂ i ∧ v₂ i ≤ vMax)
    {ξ : Fin (2 ^ k - 1) → ℝ} (hξ : ∀ r : Fin (2 ^ k - 1), |ξ r| ≤ R) :
    ‖WithLp.toLp ⊤ (chainlessPath k x₀ X a₁ v₁ ξ) -
        WithLp.toLp ⊤ (chainlessPath k x₀ X a₂ v₂ ξ)‖ ≤
      (2 ^ k : ℝ) * ‖a₁ - a₂‖ + ((2 ^ k : ℝ) - 1) *
        ((chainlessPathBound k x₀ X aMax vMax R + aMax) / vMin +
          R / Real.sqrt (2 * vMin)) * ‖v₁ - v₂‖ := by
  rw [PiLp.norm_eq_ciSup]; refine ciSup_le fun m ↦ ?_
  simpa [chainlessPath_apply] using abs_dyadicInterpolatePath_sub_le
    ((dyadicTreeEquiv k).symm ξ) x₀ x₀ X X a₁ a₂ v₁ v₂
    hvMin hR ha₁ ha₂ hv₁ hv₂ (dyadicTreeBound_of_abs_le hξ) le_rfl m

/-- Variable-variance contraction theorem: if `(aMap, vMap)` have bounded range and sup-norm
Lipschitz constants `(La, Lv)` satisfying the coupled contraction inequality on `|ξ r| ≤ R`,
then `nonlinearPathIterate` is `ContractingWith` on `PiLp ⊤ (fun _ : Fin (2 ^ k + 1) ↦ ℝ)`. -/
theorem contractingWith_nonlinearPathIterate_var (k : ℕ) (x₀ X : ℝ)
    (aMap vMap : (Fin (2 ^ k + 1) → ℝ) → Fin (2 ^ k) → ℝ)
    {aMax vMin vMax R : ℝ} (hvMin : 0 < vMin) (hR : 0 ≤ R)
    (haBound : ∀ (x : Fin (2 ^ k + 1) → ℝ) (i : Fin (2 ^ k)), |aMap x i| ≤ aMax)
    (hvBound : ∀ (x : Fin (2 ^ k + 1) → ℝ) (i : Fin (2 ^ k)),
      vMin ≤ vMap x i ∧ vMap x i ≤ vMax) {La Lv : ℝ≥0}
    (haLip : LipschitzWith La
      (fun x : PiLp ⊤ (fun _ : Fin (2 ^ k + 1) ↦ ℝ) ↦ WithLp.toLp ⊤ (aMap x)))
    (hvLip : LipschitzWith Lv
      (fun x : PiLp ⊤ (fun _ : Fin (2 ^ k + 1) ↦ ℝ) ↦ WithLp.toLp ⊤ (vMap x)))
    {ξ : Fin (2 ^ k - 1) → ℝ} (hξ : ∀ r : Fin (2 ^ k - 1), |ξ r| ≤ R)
    (hLip : (2 ^ k : ℝ) * La + ((2 ^ k : ℝ) - 1) *
      ((chainlessPathBound k x₀ X aMax vMax R + aMax) / vMin +
        R / Real.sqrt (2 * vMin)) * Lv < 1) :
    ContractingWith
      ((2 ^ k : ℝ) * La + ((2 ^ k : ℝ) - 1) *
        ((chainlessPathBound k x₀ X aMax vMax R + aMax) / vMin +
          R / Real.sqrt (2 * vMin)) * Lv).toNNReal
      (fun x : PiLp ⊤ (fun _ : Fin (2 ^ k + 1) ↦ ℝ) ↦
        WithLp.toLp ⊤ (nonlinearPathIterate k x₀ X aMap vMap ξ x)) := by
  have haMax : 0 ≤ aMax := (abs_nonneg _).trans (haBound 0 ⟨0, Nat.two_pow_pos k⟩)
  have h2k_one : (1 : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.one_le_two_pow (n := k)
  have h2k_sub : 0 ≤ (2 ^ k : ℝ) - 1 := by linarith
  have hB_nonneg : 0 ≤ chainlessPathBound k x₀ X aMax vMax R := by
    rw [chainlessPathBound_apply]
    exact add_nonneg (add_nonneg (by positivity) (mul_nonneg h2k_sub haMax))
      (mul_nonneg (mul_nonneg h2k_sub (Real.sqrt_nonneg _)) hR)
  let C := (chainlessPathBound k x₀ X aMax vMax R + aMax) / vMin + R / Real.sqrt (2 * vMin)
  have hC_nonneg : 0 ≤ C := by dsimp only [C]; positivity
  let c := (2 ^ k : ℝ) * La + ((2 ^ k : ℝ) - 1) * C * Lv
  have hc_nonneg : 0 ≤ c :=
    add_nonneg (by positivity) (mul_nonneg (mul_nonneg h2k_sub hC_nonneg) Lv.coe_nonneg)
  refine ⟨by rw [← NNReal.coe_lt_one, Real.coe_toNNReal c hc_nonneg]; exact hLip,
    LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal c hc_nonneg]
  have hpath := chainlessPath_sub_le k x₀ X
    (WithLp.toLp ⊤ (aMap x)) (WithLp.toLp ⊤ (aMap y))
    (WithLp.toLp ⊤ (vMap x)) (WithLp.toLp ⊤ (vMap y))
    hvMin hR (haBound x) (haBound y) (hvBound x) (hvBound y) hξ
  have ha_dist : ‖WithLp.toLp ⊤ (aMap x) - WithLp.toLp ⊤ (aMap y)‖ ≤ La * ‖x - y‖ := by
    simpa only [dist_eq_norm] using haLip.dist_le_mul x y
  have hv_dist : ‖WithLp.toLp ⊤ (vMap x) - WithLp.toLp ⊤ (vMap y)‖ ≤ Lv * ‖x - y‖ := by
    simpa only [dist_eq_norm] using hvLip.dist_le_mul x y
  exact hpath.trans ((add_le_add (mul_le_mul_of_nonneg_left ha_dist (by positivity))
    (mul_le_mul_of_nonneg_left hv_dist (mul_nonneg h2k_sub hC_nonneg))).trans_eq
    (by dsimp only [c]; ring))

/-- Existence and uniqueness of a fixed-point path for `nonlinearPathIterate` in the general
variable-variance regime under bounded range and coupled Lipschitz contraction on `|ξ r| ≤ R`. -/
theorem existsUnique_fixedPoint_nonlinearPathIterate_var (k : ℕ) (x₀ X : ℝ)
    (aMap vMap : (Fin (2 ^ k + 1) → ℝ) → Fin (2 ^ k) → ℝ)
    {aMax vMin vMax R : ℝ} (hvMin : 0 < vMin) (hR : 0 ≤ R)
    (haBound : ∀ (x : Fin (2 ^ k + 1) → ℝ) (i : Fin (2 ^ k)), |aMap x i| ≤ aMax)
    (hvBound : ∀ (x : Fin (2 ^ k + 1) → ℝ) (i : Fin (2 ^ k)),
      vMin ≤ vMap x i ∧ vMap x i ≤ vMax) {La Lv : ℝ≥0}
    (haLip : LipschitzWith La
      (fun x : PiLp ⊤ (fun _ : Fin (2 ^ k + 1) ↦ ℝ) ↦ WithLp.toLp ⊤ (aMap x)))
    (hvLip : LipschitzWith Lv
      (fun x : PiLp ⊤ (fun _ : Fin (2 ^ k + 1) ↦ ℝ) ↦ WithLp.toLp ⊤ (vMap x)))
    {ξ : Fin (2 ^ k - 1) → ℝ} (hξ : ∀ r : Fin (2 ^ k - 1), |ξ r| ≤ R)
    (hLip : (2 ^ k : ℝ) * La + ((2 ^ k : ℝ) - 1) *
      ((chainlessPathBound k x₀ X aMax vMax R + aMax) / vMin +
        R / Real.sqrt (2 * vMin)) * Lv < 1) :
    ∃! x : Fin (2 ^ k + 1) → ℝ, nonlinearPathIterate k x₀ X aMap vMap ξ x = x := by
  let T : PiLp ⊤ (fun _ : Fin (2 ^ k + 1) ↦ ℝ) → PiLp ⊤ (fun _ : Fin (2 ^ k + 1) ↦ ℝ) :=
    fun x ↦ WithLp.toLp ⊤ (nonlinearPathIterate k x₀ X aMap vMap ξ x)
  have hT := contractingWith_nonlinearPathIterate_var k x₀ X aMap vMap
    hvMin hR haBound hvBound haLip hvLip hξ hLip
  refine ⟨WithLp.ofLp (hT.fixedPoint T), congr_arg WithLp.ofLp hT.fixedPoint_isFixedPt,
    fun y hy ↦ congr_arg WithLp.ofLp (hT.fixedPoint_unique (congr_arg (WithLp.toLp ⊤) hy))⟩

private lemma lipschitzWith_castSucc_map {k : ℕ} {L : ℝ≥0} (g : Fin (2 ^ k) → ℝ → ℝ)
    (hg : ∀ i : Fin (2 ^ k), LipschitzWith L (g i)) :
    LipschitzWith L (fun x : PiLp ⊤ (fun _ : Fin (2 ^ k + 1) ↦ ℝ) ↦
      WithLp.toLp ⊤ (fun i : Fin (2 ^ k) ↦ g i (x i.castSucc))) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, PiLp.norm_eq_ciSup]; refine ciSup_le fun i ↦ ?_
  have hi : |g i (x i.castSucc) - g i (y i.castSucc)| ≤ L * |x i.castSucc - y i.castSucc| := by
    simpa only [Real.dist_eq] using (hg i).dist_le_mul (x i.castSucc) (y i.castSucc)
  have hcoord : |x i.castSucc - y i.castSucc| ≤ ‖x - y‖ := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i.castSucc
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hcoord L.coe_nonneg)
  simpa only [PiLp.sub_apply, Real.norm_eq_abs] using hi

/-- Existence and uniqueness of a fixed-point path for `nonlinearPathIterate` with state-dependent
balanced implicit increments `balancedImplicitDrift f (1 / 2 ^ k)` and
`balancedImplicitVar f σ (1 / 2 ^ k)` (`σ > 0`, `δ = 1 / 2 ^ k`) under bounded Lipschitz `f` and
`deriv (f · t)` with `(1 / 2 ^ k) * dMax < 1` and coupled contraction on `|ξ r| ≤ R`. -/
theorem existsUnique_fixedPoint_balancedImplicit_var (k : ℕ) (x₀ X : ℝ)
    {σ : ℝ} (hσ : 0 < σ) (f : ℝ → ℝ → ℝ) {fMax dMax R : ℝ} {Kf Kd : ℝ≥0}
    (hfBound : ∀ x t : ℝ, |f x t| ≤ fMax) (hfLip : ∀ t : ℝ, LipschitzWith Kf (fun z ↦ f z t))
    (hdBound : ∀ x t : ℝ, |deriv (fun z ↦ f z t) x| ≤ dMax)
    (hdLip : ∀ t : ℝ, LipschitzWith Kd (fun z ↦ deriv (fun w ↦ f w t) z))
    (hdlt : (1 / 2 ^ k : ℝ) * dMax < 1) (hR : 0 ≤ R)
    {ξ : Fin (2 ^ k - 1) → ℝ} (hξ : ∀ r : Fin (2 ^ k - 1), |ξ r| ≤ R)
    (hLip :
      let δ := (1 / 2 ^ k : ℝ); let uMin := 1 - δ * dMax; let uMax := 1 + δ * dMax
      let aMax := fMax * δ / uMin; let vMin := σ * δ / uMax ^ 2; let vMax := σ * δ / uMin ^ 2
      let La := δ * (Kf * uMax + fMax * δ * Kd) / uMin ^ 2
      let Lv := 2 * σ * δ ^ 2 * uMax * Kd / uMin ^ 4
      (2 ^ k : ℝ) * La + ((2 ^ k : ℝ) - 1) *
        ((chainlessPathBound k x₀ X aMax vMax R + aMax) / vMin +
          R / Real.sqrt (2 * vMin)) * Lv < 1) :
    ∃! x : Fin (2 ^ k + 1) → ℝ,
      nonlinearPathIterate k x₀ X
        (fun y i ↦ balancedImplicitDrift f (1 / 2 ^ k) i (y i.castSucc))
        (fun y i ↦ balancedImplicitVar f σ (1 / 2 ^ k) i (y i.castSucc)) ξ x = x := by
  let δ : ℝ := 1 / 2 ^ k
  have hδ : 0 < δ := by positivity
  have hfMax : 0 ≤ fMax := (abs_nonneg _).trans (hfBound 0 0)
  have hdMax : 0 ≤ dMax := (abs_nonneg _).trans (hdBound 0 0)
  let uMin := 1 - δ * dMax; let uMax := 1 + δ * dMax
  have huMin : 0 < uMin := by dsimp only [uMin, δ]; linarith
  have huMax : 0 < uMax := by dsimp only [uMax]; positivity
  let aMax := fMax * δ / uMin; let vMin := σ * δ / uMax ^ 2; let vMax := σ * δ / uMin ^ 2
  let La := δ * (Kf * uMax + fMax * δ * Kd) / uMin ^ 2
  let Lv := 2 * σ * δ ^ 2 * uMax * Kd / uMin ^ 4
  have hLa_nn : 0 ≤ La := by dsimp only [La]; positivity
  have hLv_nn : 0 ≤ Lv := by dsimp only [Lv]; positivity
  let u : Fin (2 ^ k) → ℝ → ℝ := fun i z ↦ 1 - δ * deriv (fun w ↦ f w (i * δ)) z
  have hu_bounds : ∀ i z, uMin ≤ u i z ∧ u i z ≤ uMax := fun i z ↦ by
    have hd := abs_le.mp (hdBound z (i * δ))
    have h1 := mul_le_mul_of_nonneg_right hd.1 hδ.le
    have h2 := mul_le_mul_of_nonneg_right hd.2 hδ.le
    dsimp only [u, uMin, uMax]; constructor <;> linarith
  have hu_diff : ∀ i z₁ z₂, |u i z₁ - u i z₂| ≤ δ * Kd * |z₁ - z₂| := fun i z₁ z₂ ↦ by
    have hd : |deriv (fun w ↦ f w (i * δ)) z₁ - deriv (fun w ↦ f w (i * δ)) z₂| ≤
        Kd * |z₁ - z₂| := by
      simpa only [Real.dist_eq] using (hdLip (i * δ)).dist_le_mul z₁ z₂
    rw [show u i z₁ - u i z₂ = -(δ * (deriv (fun w ↦ f w (i * δ)) z₁ -
        deriv (fun w ↦ f w (i * δ)) z₂)) by dsimp only [u]; ring,
      abs_neg, abs_mul, abs_of_pos hδ]
    exact (mul_le_mul_of_nonneg_left hd hδ.le).trans_eq (by ring)
  have haBound : ∀ (x : Fin (2 ^ k + 1) → ℝ) (i : Fin (2 ^ k)),
      |balancedImplicitDrift f δ i (x i.castSucc)| ≤ aMax := fun x i ↦ by
    have hu_pos : 0 < u i (x i.castSucc) := huMin.trans_le (hu_bounds i _).1
    rw [balancedImplicitDrift_apply, abs_div, abs_mul, abs_of_pos hδ, abs_of_pos hu_pos]
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_right (hfBound _ _) hδ.le) huMin (hu_bounds i _).1
  have hvBound : ∀ (x : Fin (2 ^ k + 1) → ℝ) (i : Fin (2 ^ k)),
      vMin ≤ balancedImplicitVar f σ δ i (x i.castSucc) ∧
        balancedImplicitVar f σ δ i (x i.castSucc) ≤ vMax := fun x i ↦ by
    obtain ⟨h1, h2⟩ := hu_bounds i (x i.castSucc)
    have hu_pos : 0 < u i (x i.castSucc) := huMin.trans_le h1
    rw [balancedImplicitVar_apply]
    exact ⟨div_le_div₀ (by positivity) le_rfl (by positivity) (pow_le_pow_left₀ hu_pos.le h2 2),
      div_le_div₀ (by positivity) le_rfl (by positivity) (pow_le_pow_left₀ huMin.le h1 2)⟩
  have haLip : LipschitzWith La.toNNReal (fun x : PiLp ⊤ (fun _ : Fin (2 ^ k + 1) ↦ ℝ) ↦
      WithLp.toLp ⊤ (fun i : Fin (2 ^ k) ↦ balancedImplicitDrift f δ i (x i.castSucc))) := by
    refine lipschitzWith_castSucc_map (fun i z ↦ balancedImplicitDrift f δ i z) fun i ↦
      LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal La hLa_nn,
      balancedImplicitDrift_apply, balancedImplicitDrift_apply]
    change |f z₁ (i * δ) * δ / u i z₁ - f z₂ (i * δ) * δ / u i z₂| ≤ La * |z₁ - z₂|
    have hu1 : 0 < u i z₁ := huMin.trans_le (hu_bounds i z₁).1
    have hu2 : 0 < u i z₂ := huMin.trans_le (hu_bounds i z₂).1
    have h1_ne : u i z₁ ≠ 0 := hu1.ne'; have h2_ne : u i z₂ ≠ 0 := hu2.ne'
    have heq : f z₁ (i * δ) * δ / u i z₁ - f z₂ (i * δ) * δ / u i z₂ =
        δ * ((f z₁ (i * δ) - f z₂ (i * δ)) * u i z₂ -
          f z₂ (i * δ) * (u i z₁ - u i z₂)) / (u i z₁ * u i z₂) := by field_simp; ring
    rw [heq, abs_div, abs_mul, abs_of_pos hδ, abs_of_pos (mul_pos hu1 hu2)]
    have hfk : |f z₁ (i * δ) - f z₂ (i * δ)| ≤ Kf * |z₁ - z₂| := by
      simpa only [Real.dist_eq] using (hfLip (i * δ)).dist_le_mul z₁ z₂
    have hnum : |(f z₁ (i * δ) - f z₂ (i * δ)) * u i z₂ - f z₂ (i * δ) * (u i z₁ - u i z₂)| ≤
        (Kf * uMax + fMax * δ * Kd) * |z₁ - z₂| := by
      rw [sub_eq_add_neg]
      calc |(f z₁ (i * δ) - f z₂ (i * δ)) * u i z₂ + -(f z₂ (i * δ) * (u i z₁ - u i z₂))|
          ≤ |f z₁ (i * δ) - f z₂ (i * δ)| * u i z₂ + |f z₂ (i * δ)| * |u i z₁ - u i z₂| := by
            refine (abs_add_le _ _).trans ?_; rw [abs_neg, abs_mul, abs_mul, abs_of_pos hu2]
        _ ≤ (Kf * |z₁ - z₂|) * uMax + fMax * (δ * Kd * |z₁ - z₂|) :=
            add_le_add (mul_le_mul hfk (hu_bounds i z₂).2 hu2.le (by positivity))
              (mul_le_mul (hfBound z₂ (i * δ)) (hu_diff i z₁ z₂) (abs_nonneg _) hfMax)
        _ = (Kf * uMax + fMax * δ * Kd) * |z₁ - z₂| := by ring
    have hden : uMin ^ 2 ≤ u i z₁ * u i z₂ := by
      rw [sq]; exact mul_le_mul (hu_bounds i z₁).1 (hu_bounds i z₂).1 huMin.le hu1.le
    exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum hδ.le)
      (by positivity) hden).trans_eq (by dsimp only [La]; ring)
  have hvLip : LipschitzWith Lv.toNNReal (fun x : PiLp ⊤ (fun _ : Fin (2 ^ k + 1) ↦ ℝ) ↦
      WithLp.toLp ⊤ (fun i : Fin (2 ^ k) ↦ balancedImplicitVar f σ δ i (x i.castSucc))) := by
    refine lipschitzWith_castSucc_map (fun i z ↦ balancedImplicitVar f σ δ i z) fun i ↦
      LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal Lv hLv_nn,
      balancedImplicitVar_apply, balancedImplicitVar_apply]
    change |σ * δ / u i z₁ ^ 2 - σ * δ / u i z₂ ^ 2| ≤ Lv * |z₁ - z₂|
    have hu1 : 0 < u i z₁ := huMin.trans_le (hu_bounds i z₁).1
    have hu2 : 0 < u i z₂ := huMin.trans_le (hu_bounds i z₂).1
    have h1_ne : u i z₁ ≠ 0 := hu1.ne'; have h2_ne : u i z₂ ≠ 0 := hu2.ne'
    have heq : σ * δ / u i z₁ ^ 2 - σ * δ / u i z₂ ^ 2 =
        σ * δ * (u i z₁ + u i z₂) * (u i z₂ - u i z₁) / (u i z₁ * u i z₂) ^ 2 := by
      field_simp; ring
    rw [heq, abs_div, abs_mul, abs_mul, abs_of_pos (mul_pos hσ hδ),
      abs_of_pos (add_pos hu1 hu2), abs_sub_comm (u i z₂) (u i z₁),
      abs_of_pos (pow_pos (mul_pos hu1 hu2) 2)]
    have hsum : u i z₁ + u i z₂ ≤ 2 * uMax := by linarith [(hu_bounds i z₁).2, (hu_bounds i z₂).2]
    have hnum : σ * δ * (u i z₁ + u i z₂) * |u i z₁ - u i z₂| ≤
        2 * σ * δ ^ 2 * uMax * Kd * |z₁ - z₂| :=
      (mul_le_mul (mul_le_mul_of_nonneg_left hsum (by positivity))
        (hu_diff i z₁ z₂) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hden : uMin ^ 4 ≤ (u i z₁ * u i z₂) ^ 2 := by
      have hm : uMin ^ 2 ≤ u i z₁ * u i z₂ := by
        rw [sq]; exact mul_le_mul (hu_bounds i z₁).1 (hu_bounds i z₂).1 huMin.le hu1.le
      exact (by ring : uMin ^ 4 = (uMin ^ 2) ^ 2).trans_le (pow_le_pow_left₀ (by positivity) hm 2)
    exact (div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq
      (by dsimp only [Lv]; ring)
  refine existsUnique_fixedPoint_nonlinearPathIterate_var k x₀ X _ _
    (by dsimp only [vMin]; positivity) hR haBound hvBound haLip hvLip hξ ?_
  simpa only [Real.coe_toNNReal La hLa_nn, Real.coe_toNNReal Lv hLv_nn] using hLip

/-! ### 3. Constant-Variance Specialization and Euler-Drift Convergence -/

/-- Sup-norm Lipschitz bound with constant $2^k$ for `chainlessPath` with respect to the
increment drift vector `a` under uniform increment variances `v _ = σ / 2 ^ k` (`σ > 0`). -/
theorem chainlessPath_sub_le_of_const_var (k : ℕ) (x₀ X : ℝ)
    (a₁ a₂ : PiLp ⊤ (fun _ : Fin (2 ^ k) ↦ ℝ)) {σ : ℝ} (hσ : 0 < σ)
    (ξ : Fin (2 ^ k - 1) → ℝ) :
    ‖WithLp.toLp ⊤ (chainlessPath k x₀ X a₁ (fun _ ↦ σ / 2 ^ k) ξ) -
        WithLp.toLp ⊤ (chainlessPath k x₀ X a₂ (fun _ ↦ σ / 2 ^ k) ξ)‖ ≤
      (2 ^ k : ℝ) * ‖a₁ - a₂‖ := by
  let v : PiLp ⊤ (fun _ : Fin (2 ^ k) ↦ ℝ) := WithLp.toLp ⊤ (fun _ ↦ σ / 2 ^ k)
  have h := chainlessPath_sub_le k x₀ X a₁ a₂ v v (by positivity : 0 < σ / 2 ^ k)
    (norm_nonneg (WithLp.toLp ⊤ ξ))
    (fun i ↦ (PiLp.norm_apply_le a₁ i).trans (le_max_left _ _))
    (fun i ↦ (PiLp.norm_apply_le a₂ i).trans (le_max_right _ _))
    (fun _ ↦ ⟨le_rfl, le_rfl⟩) (fun _ ↦ ⟨le_rfl, le_rfl⟩)
    (fun r ↦ PiLp.norm_apply_le (WithLp.toLp ⊤ ξ) r)
  simpa [v] using h

/-- Under uniform increment variances `σ / 2 ^ k` (`σ > 0`), if `aMap` is `L`-Lipschitz in
the sup-norm with $2^k L < 1$, then `nonlinearPathIterate` induces a `ContractingWith` map on
`PiLp ⊤ (fun _ : Fin (2 ^ k + 1) ↦ ℝ)` with contraction factor $2^k L$. -/
theorem contractingWith_nonlinearPathIterate (k : ℕ) (x₀ X : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (aMap : (Fin (2 ^ k + 1) → ℝ) → Fin (2 ^ k) → ℝ) (ξ : Fin (2 ^ k - 1) → ℝ) {L : ℝ≥0}
    (ha : LipschitzWith L
      (fun x : PiLp ⊤ (fun _ : Fin (2 ^ k + 1) ↦ ℝ) ↦ WithLp.toLp ⊤ (aMap x)))
    (hL : (2 ^ k : ℝ) * L < 1) :
    ContractingWith ((2 ^ k : ℝ≥0) * L)
      (fun x : PiLp ⊤ (fun _ : Fin (2 ^ k + 1) ↦ ℝ) ↦
        WithLp.toLp ⊤ (nonlinearPathIterate k x₀ X aMap (fun _ _ ↦ σ / 2 ^ k) ξ x)) := by
  refine ⟨by rw [← NNReal.coe_lt_one]; push_cast; exact hL,
    LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have hpath := chainlessPath_sub_le_of_const_var k x₀ X
    (WithLp.toLp ⊤ (aMap x)) (WithLp.toLp ⊤ (aMap y)) hσ ξ
  have ha_dist : ‖WithLp.toLp ⊤ (aMap x) - WithLp.toLp ⊤ (aMap y)‖ ≤ L * ‖x - y‖ := by
    simpa only [dist_eq_norm] using ha.dist_le_mul x y
  exact hpath.trans ((mul_le_mul_of_nonneg_left ha_dist (by positivity)).trans_eq
    (by push_cast; ring))

/-- Existence and uniqueness of a fixed-point path for `nonlinearPathIterate` under uniform
increment variances `σ / 2 ^ k` (`σ > 0`) whenever `aMap` is `L`-Lipschitz in the sup-norm
with $2^k L < 1$. -/
theorem existsUnique_fixedPoint_nonlinearPathIterate (k : ℕ) (x₀ X : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (aMap : (Fin (2 ^ k + 1) → ℝ) → Fin (2 ^ k) → ℝ) (ξ : Fin (2 ^ k - 1) → ℝ) {L : ℝ≥0}
    (ha : LipschitzWith L
      (fun x : PiLp ⊤ (fun _ : Fin (2 ^ k + 1) ↦ ℝ) ↦ WithLp.toLp ⊤ (aMap x)))
    (hL : (2 ^ k : ℝ) * L < 1) :
    ∃! x : Fin (2 ^ k + 1) → ℝ,
      nonlinearPathIterate k x₀ X aMap (fun _ _ ↦ σ / 2 ^ k) ξ x = x := by
  let T : PiLp ⊤ (fun _ : Fin (2 ^ k + 1) ↦ ℝ) → PiLp ⊤ (fun _ : Fin (2 ^ k + 1) ↦ ℝ) :=
    fun x ↦ WithLp.toLp ⊤ (nonlinearPathIterate k x₀ X aMap (fun _ _ ↦ σ / 2 ^ k) ξ x)
  have hT := contractingWith_nonlinearPathIterate k x₀ X hσ aMap ξ ha hL
  refine ⟨WithLp.ofLp (hT.fixedPoint T), congr_arg WithLp.ofLp hT.fixedPoint_isFixedPt,
    fun y hy ↦ congr_arg WithLp.ofLp (hT.fixedPoint_unique (congr_arg (WithLp.toLp ⊤) hy))⟩

/-- Existence and uniqueness of a fixed-point path for Euler-discretized drift increments
$a_i(\mathbf{x}) = f(x^i, i \delta)\delta$ ($\delta = 1 / 2^k$) whenever $x \mapsto f(x, t)$ is
uniformly $K$-Lipschitz with $K < 1$. -/
theorem existsUnique_fixedPoint_eulerDrift (k : ℕ) (x₀ X : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (f : ℝ → ℝ → ℝ) {K : ℝ≥0} (hf : ∀ t : ℝ, LipschitzWith K (fun z ↦ f z t))
    (hK : (K : ℝ) < 1) (ξ : Fin (2 ^ k - 1) → ℝ) :
    ∃! x : Fin (2 ^ k + 1) → ℝ,
      nonlinearPathIterate k x₀ X
        (fun y i ↦ f (y i.castSucc) (i * (1 / 2 ^ k)) * (1 / 2 ^ k))
        (fun _ _ ↦ σ / 2 ^ k) ξ x = x := by
  let δ : ℝ := 1 / 2 ^ k; let δnn : ℝ≥0 := 1 / 2 ^ k
  have ha : LipschitzWith (K * δnn) (fun x : PiLp ⊤ (fun _ : Fin (2 ^ k + 1) ↦ ℝ) ↦
      WithLp.toLp ⊤ (fun i : Fin (2 ^ k) ↦ f (x i.castSucc) (i * δ) * δ)) := by
    refine lipschitzWith_castSucc_map (fun i z ↦ f z (i * δ) * δ) fun i ↦
      LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    simp only [Real.dist_eq, ← sub_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ δ)]
    have hfi : |f u (i * δ) - f v (i * δ)| ≤ K * |u - v| := by
      simpa only [Real.dist_eq] using (hf (i * δ)).dist_le_mul u v
    exact (mul_le_mul_of_nonneg_right hfi (by positivity)).trans_eq
      (by dsimp only [δnn, δ]; push_cast; ring)
  have hL : (2 ^ k : ℝ) * (K * δnn : ℝ≥0) < 1 := by
    have hpow : (2 ^ k : ℝ) ≠ 0 := by positivity
    have heq : (2 ^ k : ℝ) * (K * δnn : ℝ≥0) = (K : ℝ) := by
      dsimp only [δnn]; push_cast; field_simp
    rw [heq]; exact hK
  exact existsUnique_fixedPoint_nonlinearPathIterate k x₀ X hσ
    (fun y i ↦ f (y i.castSucc) (i * δ) * δ) ξ ha hL

/-! ### 4. Non-Degenerate Benchmarks: Four-Step Nonlinear Sine Drift -/

/-- Nonlinear bounded-slope drift $f(x) = \frac{1}{4} \sin x$ with global Lipschitz constant
$K = 1/4 < 1$ and genuinely state-dependent derivative $f'(x) = \frac{1}{4} \cos x$. -/
noncomputable def sinDrift (x : ℝ) : ℝ := (1 / 4 : ℝ) * Real.sin x

/-- Definitional unfolding of `sinDrift`. -/
lemma sinDrift_def (x : ℝ) : sinDrift x = (1 / 4 : ℝ) * Real.sin x := rfl

/-- Evaluation of `sinDrift`. -/
@[simp, grind =]
lemma sinDrift_apply (x : ℝ) : sinDrift x = (1 / 4 : ℝ) * Real.sin x := rfl

/-- Global Lipschitz bound `LipschitzWith (1 / 4) sinDrift`. -/
theorem lipschitzWith_sinDrift : LipschitzWith (1 / 4 : ℝ≥0) sinDrift := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [Real.dist_eq, sinDrift_apply, ← mul_sub, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / 4)]
  have hsin : |Real.sin x - Real.sin y| ≤ 1 * |x - y| := by
    simpa only [Real.dist_eq, NNReal.coe_one] using Real.lipschitzWith_sin.dist_le_mul x y
  push_cast; linarith

/-- Constant-variance Euler benchmark at dyadic depth `k = 2` ($N = 4$ steps, $\delta = 1/4$,
$\sigma = 1$) for $f(x, t) = \frac{1}{4}\sin x$: for every innovation draw `ξ`, the nonlinear
chainless path iteration admits a unique fixed-point path `x` satisfying `x 0 = 0`,
`x (Fin.last (2 ^ 2)) = 1`, and the exact coupled exponential path-weight identity. -/
theorem existsUnique_fixedPoint_sinDrift (ξ : Fin (2 ^ 2 - 1) → ℝ) :
    ∃! x : Fin (2 ^ 2 + 1) → ℝ,
      nonlinearPathIterate 2 0 1
        (fun y i ↦ sinDrift (y i.castSucc) * (1 / 2 ^ 2))
        (fun _ _ ↦ 1 / 2 ^ 2) ξ x = x ∧
      x 0 = 0 ∧ x (Fin.last (2 ^ 2)) = 1 ∧
      Real.exp (-(∑ r : Fin (2 ^ 2 - 1), ξ r ^ 2) / 2) *
          Real.exp (-(1 - ∑ i : Fin (2 ^ 2), sinDrift (x i.castSucc) * (1 / 2 ^ 2)) ^ 2 / 2) =
        Real.exp (-∑ i : Fin (2 ^ 2),
          (x i.succ - x i.castSucc - sinDrift (x i.castSucc) * (1 / 2 ^ 2)) ^ 2 /
            (2 * (1 / 2 ^ 2))) := by
  obtain ⟨x, hx, huniq⟩ := existsUnique_fixedPoint_eulerDrift 2 0 1 zero_lt_one
    (fun z _ ↦ sinDrift z) (fun _ ↦ lipschitzWith_sinDrift) (by norm_num) ξ
  refine ⟨x, ⟨hx, nonlinearPathIterate_fixedPoint_zero 2 0 1 _ _ ξ hx,
    nonlinearPathIterate_fixedPoint_last 2 0 1 _ _ ξ hx, ?_⟩, fun y hy ↦ huniq y hy.1⟩
  have hexp := nonlinearPathIterate_fixedPoint_exp 2 0 1
    (fun y i ↦ sinDrift (y i.castSucc) * (1 / 2 ^ 2))
    (fun _ _ ↦ 1 / 2 ^ 2) ξ hx (fun _ ↦ by norm_num)
  have hsum_v : (2 * ∑ _ : Fin (2 ^ 2), (1 / 2 ^ 2 : ℝ)) = 2 := by norm_num
  have hsub : (1 : ℝ) - 0 - ∑ i : Fin (2 ^ 2), sinDrift (x i.castSucc) * (1 / 2 ^ 2) =
      1 - ∑ i : Fin (2 ^ 2), sinDrift (x i.castSucc) * (1 / 2 ^ 2) := by ring
  rw [hsum_v, hsub] at hexp; exact hexp

/-- Variable-variance balanced implicit benchmark at dyadic depth `k = 2` ($N = 4$ steps,
$\delta = 1/4$, $\sigma = 1/64$, $x_0 = 0$, $X = 1/4$) for $f(x, t) = \frac{1}{4}\sin x$
(whose spatial derivative $f'(x) = \frac{1}{4}\cos x$ varies genuinely with $x$): for every
bounded innovation draw `|ξ r| ≤ 1`, the nonlinear chainless path iteration admits a unique
fixed-point path `x` satisfying `x 0 = 0`, `x (Fin.last (2 ^ 2)) = 1 / 4`, and the exact coupled
`balancedImplicitAction` exponential identity. -/
theorem existsUnique_fixedPoint_sinDrift_balancedImplicit
    {ξ : Fin (2 ^ 2 - 1) → ℝ} (hξ : ∀ r : Fin (2 ^ 2 - 1), |ξ r| ≤ 1) :
    ∃! x : Fin (2 ^ 2 + 1) → ℝ,
      nonlinearPathIterate 2 0 (1 / 4)
        (fun y i ↦ balancedImplicitDrift (fun z _ ↦ sinDrift z) (1 / 2 ^ 2) i (y i.castSucc))
        (fun y i ↦ balancedImplicitVar (fun z _ ↦ sinDrift z) (1 / 64) (1 / 2 ^ 2) i
          (y i.castSucc)) ξ x = x ∧
      x 0 = 0 ∧ x (Fin.last (2 ^ 2)) = 1 / 4 ∧
      Real.exp (-(∑ r : Fin (2 ^ 2 - 1), ξ r ^ 2) / 2) *
          Real.exp (-(1 / 4 - ∑ i : Fin (2 ^ 2),
              balancedImplicitDrift (fun z _ ↦ sinDrift z) (1 / 2 ^ 2) i (x i.castSucc)) ^ 2 /
            (2 * ∑ i : Fin (2 ^ 2),
              balancedImplicitVar (fun z _ ↦ sinDrift z) (1 / 64) (1 / 2 ^ 2) i
                (x i.castSucc))) =
        Real.exp (-∑ i : Fin (2 ^ 2),
          balancedImplicitAction (fun z _ ↦ sinDrift z) (1 / 64) (1 / 2 ^ 2) i
            (x i.castSucc) (x i.succ)) := by
  have hderiv : ∀ z : ℝ, deriv sinDrift z = (1 / 4 : ℝ) * Real.cos z := fun z ↦
    ((Real.hasDerivAt_sin z).const_mul (1 / 4 : ℝ)).deriv
  have hfBound : ∀ z _t : ℝ, |sinDrift z| ≤ 1 / 4 := fun z _ ↦ by
    rw [sinDrift_apply, abs_mul, abs_of_pos (by positivity)]; linarith [Real.abs_sin_le_one z]
  have hdBound : ∀ z _t : ℝ, |deriv sinDrift z| ≤ 1 / 4 := fun z _ ↦ by
    rw [hderiv z, abs_mul, abs_of_pos (by positivity)]; linarith [Real.abs_cos_le_one z]
  have hdLip : ∀ _t : ℝ, LipschitzWith (1 / 4 : ℝ≥0) (deriv sinDrift) := fun _ ↦ by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [Real.dist_eq, hderiv, ← mul_sub, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / 4)]
    have hcos : |Real.cos x - Real.cos y| ≤ 1 * |x - y| := by
      simpa only [Real.dist_eq, NNReal.coe_one] using Real.lipschitzWith_cos.dist_le_mul x y
    push_cast; linarith
  have hsqrt_max : Real.sqrt (((1 / 64 : ℝ) * (1 / 2 ^ 2) / (1 - (1 / 2 ^ 2) * (1 / 4)) ^ 2) /
      2) ≤ 1 / 20 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsqrt_min : (1 / 13 : ℝ) ≤
      Real.sqrt (2 * ((1 / 64 : ℝ) * (1 / 2 ^ 2) / (1 + (1 / 2 ^ 2) * (1 / 4)) ^ 2)) :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hinv_min : 1 / Real.sqrt (2 * ((1 / 64 : ℝ) * (1 / 2 ^ 2) /
      (1 + (1 / 2 ^ 2) * (1 / 4)) ^ 2)) ≤ 13 :=
    (div_le_div₀ zero_le_one le_rfl (by norm_num) hsqrt_min).trans_eq (by norm_num)
  obtain ⟨x, hx, huniq⟩ := existsUnique_fixedPoint_balancedImplicit_var 2 0 (1 / 4)
    (by norm_num : (0 : ℝ) < 1 / 64) (fun z _ ↦ sinDrift z)
    hfBound (fun _ ↦ lipschitzWith_sinDrift) hdBound hdLip (by norm_num) zero_le_one hξ
    (by dsimp only; rw [chainlessPathBound_apply]; push_cast; norm_num at hsqrt_max hinv_min ⊢
        linarith)
  refine ⟨x, ⟨hx, nonlinearPathIterate_fixedPoint_zero 2 0 (1 / 4) _ _ ξ hx,
    nonlinearPathIterate_fixedPoint_last 2 0 (1 / 4) _ _ ξ hx, ?_⟩, fun y hy ↦ huniq y hy.1⟩
  have h1 : ∀ i : Fin (2 ^ 2), 1 - (1 / 2 ^ 2 : ℝ) * deriv sinDrift (x i.castSucc) ≠ 0 :=
    fun i ↦ by linarith [(abs_le.mp (hdBound (x i.castSucc) 0)).2]
  have hexp := nonlinearPathIterate_fixedPoint_balancedImplicit_exp 2 0 (1 / 4)
    (fun z _ ↦ sinDrift z) (by norm_num : (0 : ℝ) < 1 / 64) (by norm_num : (0 : ℝ) < 1 / 2 ^ 2)
    ξ hx h1
  have hsub : (1 / 4 : ℝ) - 0 - ∑ i : Fin (2 ^ 2),
      balancedImplicitDrift (fun z _ ↦ sinDrift z) (1 / 2 ^ 2) i (x i.castSucc) =
      1 / 4 - ∑ i : Fin (2 ^ 2),
        balancedImplicitDrift (fun z _ ↦ sinDrift z) (1 / 2 ^ 2) i (x i.castSucc) := by ring
  rw [hsub] at hexp; exact hexp

end Papers.arxiv_0905_2181
end
