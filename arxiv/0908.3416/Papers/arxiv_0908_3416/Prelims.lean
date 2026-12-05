module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Motamed, Olof Runborg, "Taylor
   Expansion and Discretization Errors in Gaussian Beam Superposition", arXiv:0908.3416v2,
   https://arxiv.org/abs/0908.3416. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Topology.Homeomorph.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-!
# Analytical Preliminaries for Gaussian Beam Error Estimates

Whole-line analytical infrastructure used across the Gaussian beam Taylor expansion and
discretization error analysis:

1. Banach-valued Taylor remainder bounds on `ℝ`.
2. Global 1D $C^{p+1}$ diffeomorphism inversion `m = X⁻¹` with uniform $C_b^p$ derivative bounds.
3. First-order planar partial derivatives (`partialFst`, `partialSnd`), Schwarz–Clairaut symmetry,
   and curve/graph chain rules on `ℝ × ℝ`.
4. The exponential composition formula (`lemCompo`) for iterated derivatives of $\exp(g_\delta(z))$.
5. Complex Gaussian moment integrals $d_p(c_1)$ (explicit values for even/odd $p$, uniform bounds,
   and Gaussian tail decay bounds).

## Main declarations

* `Papers.«arxiv-0908.3416».taylorWithinEval_univ_eq_sum`,
  `Papers.«arxiv-0908.3416».norm_sub_taylorWithinEval_le`: Banach-valued Taylor expansion and
  remainder bound.
* `Papers.«arxiv-0908.3416».contDiffDiffeomorph_of_deriv_bounds`,
  `Papers.«arxiv-0908.3416».contDiff_contDiffDiffeomorph_of_deriv_bounds_symm`,
  `Papers.«arxiv-0908.3416».bounded_iteratedDeriv_deriv_symm`: global 1D inverse regularity.
* `Papers.«arxiv-0908.3416».partialFst`, `Papers.«arxiv-0908.3416».partialSnd`,
  `Papers.«arxiv-0908.3416».partialFst_partialSnd_eq_partialSnd_partialFst`,
  `Papers.«arxiv-0908.3416».hasDerivAt_comp_curve`,
  `Papers.«arxiv-0908.3416».hasDerivAt_comp_graph`: planar partial differentiation helpers.
* `Papers.«arxiv-0908.3416».lemCompo`,
  `Papers.«arxiv-0908.3416».norm_iteratedDeriv_cexp_le`: exponential composition lemma.
* `Papers.«arxiv-0908.3416».gaussianMoment`,
  `Papers.«arxiv-0908.3416».gaussianMoment_odd`,
  `Papers.«arxiv-0908.3416».gaussianMoment_even`,
  `Papers.«arxiv-0908.3416».norm_gaussianMoment_le`: complex Gaussian moments $d_p$.

## Source correspondence

* `gb_arXiv2.tex` (`arXiv:0908.3416v2`):
  * Lemma 1 (`\label{lemCompo}`, Eq. (25)): `lemCompo`, `norm_iteratedDeriv_cexp_le`.
  * Eq. (35) (`\label{d_p}`): `gaussianMoment`, `gaussianMoment_odd`, `gaussianMoment_even`,
    `norm_gaussianMoment_le`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_0908_3416

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Nat NNReal Real Topology

/-! ### 1. Banach-Valued Taylor Remainder on `ℝ` -/

section TaylorRemainder

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- Unfolding `taylorWithinEval f n univ x₀ x` as an explicit finite sum of iterated derivatives. -/
theorem taylorWithinEval_univ_eq_sum (f : ℝ → F) (n : ℕ) (x₀ x : ℝ) :
    taylorWithinEval f n univ x₀ x =
      ∑ k ∈ Finset.range (n + 1), ((k ! : ℝ)⁻¹ * (x - x₀) ^ k) • iteratedDeriv k f x₀ := by
  simp only [taylor_within_apply, iteratedDerivWithin_univ, mul_comm]

/-- Banach-valued Taylor remainder bound on `ℝ` using `taylor_integral_remainder`: if `f` is
`C^{n+1}` on `uIcc x₀ x` with `‖f^{(n+1)}(t)‖ ≤ M` there, then
`‖f x - taylorWithinEval f n univ x₀ x‖ ≤ M * |x - x₀| ^ (n + 1) / (n + 1)!`. -/
theorem norm_sub_taylorWithinEval_le {f : ℝ → F} {n : ℕ} {M x₀ x : ℝ}
    (hf : ∀ t ∈ uIcc x₀ x, ContDiffAt ℝ (n + 1) f t)
    (hM : ∀ t ∈ uIcc x₀ x, ‖iteratedDeriv (n + 1) f t‖ ≤ M) :
    ‖f x - taylorWithinEval f n univ x₀ x‖ ≤ M * |x - x₀| ^ (n + 1) / (n + 1)! := by
  rcases eq_or_ne x₀ x with rfl | hx
  · simp
  have hcont : ContDiffOn ℝ (n + 1 : ℕ) f (uIcc x₀ x) := fun t ht ↦ (hf t ht).contDiffWithinAt
  have htu : taylorWithinEval f n (uIcc x₀ x) x₀ x = taylorWithinEval f n univ x₀ x := by
    simp only [taylor_within_apply, iteratedDerivWithin_univ]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : (k : ℕ∞) ≤ ((n + 1 : ℕ) : ℕ∞) := by
      exact_mod_cast Nat.le_of_lt_succ (Nat.lt_succ_of_lt (Finset.mem_range.1 hk))
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx)
      ((hf x₀ left_mem_uIcc).of_le (by exact_mod_cast hk_le)) left_mem_uIcc]
  rw [← htu, taylor_integral_remainder hcont]
  have hudiff : UniqueDiffOn ℝ (uIcc x₀ x) := uniqueDiffOn_uIcc hx
  have hbound : ∀ t ∈ uIoc x₀ x,
      ‖((x - t) ^ n / (n ! : ℝ)) • iteratedDerivWithin (n + 1) f (uIcc x₀ x) t‖ ≤
        M / (n ! : ℝ) * |x - t| ^ n := by
    intro t ht
    have ht_icc : t ∈ uIcc x₀ x := uIoc_subset_uIcc ht
    have heq : iteratedDerivWithin (n + 1) f (uIcc x₀ x) t = iteratedDeriv (n + 1) f t :=
      iteratedDerivWithin_eq_iteratedDeriv hudiff (hf t ht_icc) ht_icc
    rw [heq, norm_smul, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
    have hn_pos : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    calc (|x - t| ^ n / (n ! : ℝ)) * ‖iteratedDeriv (n + 1) f t‖
        ≤ (|x - t| ^ n / (n ! : ℝ)) * M := by gcongr; exact hM t ht_icc
      _ = M / (n ! : ℝ) * |x - t| ^ n := by ring
  have hmono : ∀ t ∈ uIoc x₀ x,
      ‖((x - t) ^ n / (n ! : ℝ)) • iteratedDerivWithin (n + 1) f (uIcc x₀ x) t‖ ≤
        (M / (n ! : ℝ)) * |x - t| ^ n := hbound
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x₀ left_mem_uIcc)
  have hint_norm : IntervalIntegrable
      (fun t ↦ ‖((x - t) ^ n / (n ! : ℝ)) • iteratedDerivWithin (n + 1) f (uIcc x₀ x) t‖)
      volume x₀ x := by
    refine ContinuousOn.intervalIntegrable ?_
    have hcont_d : ContinuousOn (iteratedDerivWithin (n + 1) f (uIcc x₀ x)) (uIcc x₀ x) :=
      hcont.continuousOn_iteratedDerivWithin le_rfl hudiff
    exact ((((continuous_const.sub continuous_id).pow n).div_const _).continuousOn.smul
      hcont_d).norm
  rcases le_total x₀ x with hle | hle
  · have hint_rhs : IntervalIntegrable (fun t ↦ (M / (n ! : ℝ)) * (x - t) ^ n) volume x₀ x :=
      (Continuous.intervalIntegrable (by fun_prop) x₀ x)
    calc ‖∫ t in x₀..x, ((x - t) ^ n / (n ! : ℝ)) •
          iteratedDerivWithin (n + 1) f (uIcc x₀ x) t‖
        ≤ ∫ t in x₀..x,
            ‖((x - t) ^ n / (n ! : ℝ)) • iteratedDerivWithin (n + 1) f (uIcc x₀ x) t‖ :=
          intervalIntegral.norm_integral_le_integral_norm hle
      _ ≤ ∫ t in x₀..x, (M / (n ! : ℝ)) * (x - t) ^ n := by
          refine intervalIntegral.integral_mono_on hle hint_norm hint_rhs fun t ht ↦ ?_
          rcases eq_or_lt_of_le ht.1 with rfl | ht1
          · rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast,
              abs_of_nonneg (sub_nonneg.2 hle)]
            have hmem : x₀ ∈ uIcc x₀ x := left_mem_uIcc
            rw [iteratedDerivWithin_eq_iteratedDeriv hudiff (hf x₀ hmem) hmem]
            have : (0 : ℝ) ≤ (x - x₀) ^ n / (n ! : ℝ) := by positivity
            calc ((x - x₀) ^ n / (n ! : ℝ)) * ‖iteratedDeriv (n + 1) f x₀‖
                ≤ ((x - x₀) ^ n / (n ! : ℝ)) * M := by gcongr; exact hM x₀ hmem
              _ = (M / (n ! : ℝ)) * (x - x₀) ^ n := by ring
          · have ht_u : t ∈ uIoc x₀ x := by rw [uIoc_of_le hle]; exact ⟨ht1, ht.2⟩
            simpa only [abs_of_nonneg (sub_nonneg.2 ht.2)] using hmono t ht_u
      _ = (M / (n ! : ℝ)) * ∫ t in x₀..x, (x - t) ^ n := intervalIntegral.integral_const_mul _ _
      _ = (M / (n ! : ℝ)) * ((x - x₀) ^ (n + 1) / (n + 1 : ℝ)) := by
          congr 1
          have hcomp : ∫ t in x₀..x, (x - t) ^ n = ∫ u in (0 : ℝ)..(x - x₀), u ^ n := by
            simpa using intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ n) x (a := x₀) (b := x)
          rw [hcomp, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
      _ = M * |x - x₀| ^ (n + 1) / (n + 1)! := by
          rw [abs_of_nonneg (sub_nonneg.2 hle), Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
            Nat.cast_one]
          field_simp
  · have hint_rhs : IntervalIntegrable (fun t ↦ (M / (n ! : ℝ)) * (t - x) ^ n) volume x x₀ :=
      (Continuous.intervalIntegrable (by fun_prop) x x₀)
    have hint_norm' : IntervalIntegrable
        (fun t ↦ ‖((x - t) ^ n / (n ! : ℝ)) • iteratedDerivWithin (n + 1) f (uIcc x₀ x) t‖)
        volume x x₀ := hint_norm.symm
    calc ‖∫ t in x₀..x, ((x - t) ^ n / (n ! : ℝ)) •
          iteratedDerivWithin (n + 1) f (uIcc x₀ x) t‖
        = ‖∫ t in x..x₀, ((x - t) ^ n / (n ! : ℝ)) •
          iteratedDerivWithin (n + 1) f (uIcc x₀ x) t‖ := by
          rw [intervalIntegral.integral_symm x x₀, norm_neg]
      _ ≤ ∫ t in x..x₀,
            ‖((x - t) ^ n / (n ! : ℝ)) • iteratedDerivWithin (n + 1) f (uIcc x₀ x) t‖ :=
          intervalIntegral.norm_integral_le_integral_norm hle
      _ ≤ ∫ t in x..x₀, (M / (n ! : ℝ)) * (t - x) ^ n := by
          refine intervalIntegral.integral_mono_on hle hint_norm' hint_rhs fun t ht ↦ ?_
          rcases eq_or_lt_of_le ht.1 with rfl | ht1
          · rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast,
              sub_self, abs_zero]
            have hmem : x ∈ uIcc x₀ x := right_mem_uIcc
            rw [iteratedDerivWithin_eq_iteratedDeriv hudiff (hf x hmem) hmem]
            have : (0 : ℝ) ≤ (0 : ℝ) ^ n / (n ! : ℝ) := by positivity
            calc ((0 : ℝ) ^ n / (n ! : ℝ)) * ‖iteratedDeriv (n + 1) f x‖
                ≤ ((0 : ℝ) ^ n / (n ! : ℝ)) * M := by gcongr; exact hM x hmem
              _ = (M / (n ! : ℝ)) * (0 : ℝ) ^ n := by ring
          · have ht_u : t ∈ uIoc x₀ x := by rw [uIoc_of_ge hle]; exact ⟨ht1, ht.2⟩
            simpa only [abs_sub_comm x t, abs_of_nonneg (sub_nonneg.2 ht.1)] using hmono t ht_u
      _ = (M / (n ! : ℝ)) * ∫ t in x..x₀, (t - x) ^ n := intervalIntegral.integral_const_mul _ _
      _ = (M / (n ! : ℝ)) * ((x₀ - x) ^ (n + 1) / (n + 1 : ℝ)) := by
          congr 1
          have hcomp : ∫ t in x..x₀, (t - x) ^ n = ∫ u in (0 : ℝ)..(x₀ - x), u ^ n := by
            simpa using intervalIntegral.integral_comp_sub_right
              (fun u ↦ u ^ n) x (a := x) (b := x₀)
          rw [hcomp, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
      _ = M * |x - x₀| ^ (n + 1) / (n + 1)! := by
          rw [abs_sub_comm x x₀, abs_of_nonneg (sub_nonneg.2 hle), Nat.factorial_succ,
            Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          field_simp

end TaylorRemainder

/-! ### 2. Global 1D $C^{p+1}$ Inverse and $C_b^p$ Bounds -/

section GlobalInverse1D

private lemma contDiff_deriv_of_succ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {k : ℕ} (hf : ContDiff ℝ (k + 1 : ℕ) f) :
    ContDiff ℝ (k : ℕ) (deriv f) := by
  have hf' : ContDiff ℝ ((k : ℕ∞ω) + 1) f := by exact_mod_cast hf
  exact hf'.deriv'

/-- Existence of a global 1D `C^{p+1}` homeomorphism realizing `X : ℝ → ℝ` with a `C^{p+1}`
inverse under uniform positive derivative bounds `0 < c₀ ≤ X'(s) ≤ c₁`. -/
theorem exists_homeomorph_of_deriv_bounds {X : ℝ → ℝ} {p : ℕ} {c₀ c₁ : ℝ}
    (hc₀ : 0 < c₀) (hX : ContDiff ℝ (p + 1 : ℕ) X)
    (hderiv : ∀ s : ℝ, c₀ ≤ deriv X s ∧ deriv X s ≤ c₁) :
    ∃ e : ℝ ≃ₜ ℝ, ⇑e = X ∧ ContDiff ℝ (p + 1 : ℕ) e.symm := by
  let a : ℝ := (c₀ + c₁) / 2
  have hc01 : c₀ ≤ c₁ := (hderiv 0).1.trans (hderiv 0).2
  have ha : 0 < a := by dsimp only [a]; linarith
  let L : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun v ↦ a * v
      invFun := fun v ↦ a⁻¹ * v
      left_inv := fun v ↦ by simp [ha.ne']
      right_inv := fun v ↦ by simp [ha.ne']
      map_add' := fun x y ↦ mul_add a x y
      map_smul' := fun r x ↦ by simp only [smul_eq_mul, RingHom.id_apply]; ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let c_nn : ℝ≥0 := ⟨(c₁ - c₀) / 2, by linarith⟩
  have hX_diff : Differentiable ℝ X :=
    hX.differentiable (by exact_mod_cast Nat.succ_ne_zero p)
  have hg_lip : LipschitzWith c_nn (fun s ↦ X s - L s) := by
    refine lipschitzWith_of_nnNorm_fderiv_le (hX_diff.sub L.differentiable) fun s ↦ ?_
    have hsub : fderiv ℝ (fun t ↦ X t - L t) s = (deriv X s - a) • ContinuousLinearMap.id ℝ ℝ := by
      have hfd : fderiv ℝ (fun t ↦ X t - L t) s = fderiv ℝ X s - (L : ℝ →L[ℝ] ℝ) :=
        ((hX_diff s).hasFDerivAt.fun_sub L.hasFDerivAt).fderiv
      rw [hfd]
      ext
      simp [L, a]
    rw [← NNReal.coe_le_coe, coe_nnNorm, hsub, norm_smul, ContinuousLinearMap.norm_id, mul_one,
      Real.norm_eq_abs]
    have hs := hderiv s
    have hc_val : (c_nn : ℝ) = (c₁ - c₀) / 2 := rfl
    rw [hc_val]
    exact abs_le.2 ⟨by dsimp only [a]; linarith, by dsimp only [a]; linarith⟩
  have happrox : ApproximatesLinearOn X (L : ℝ →L[ℝ] ℝ) univ c_nn := by
    have hsub : X - ⇑(L : ℝ →L[ℝ] ℝ) = fun s ↦ X s - L s := rfl
    exact (hsub ▸ hg_lip.lipschitzOnWith (s := univ)).approximatesLinearOn
  have hL_symm : ‖(L.symm : ℝ →L[ℝ] ℝ)‖ = a⁻¹ := by
    have h1 : (L.symm : ℝ →L[ℝ] ℝ) = a⁻¹ • ContinuousLinearMap.id ℝ ℝ := by
      ext
      rfl
    rw [h1, norm_smul, ContinuousLinearMap.norm_id, Real.norm_of_nonneg (inv_nonneg.2 ha.le),
      mul_one]
  have hL_pos : (0 : ℝ≥0) < ‖(L.symm : ℝ →L[ℝ] ℝ)‖₊ := by
    rw [← NNReal.coe_pos, coe_nnNorm, hL_symm]
    exact inv_pos.mpr ha
  have hK_lt : c_nn < ‖(L.symm : ℝ →L[ℝ] ℝ)‖₊⁻¹ := by
    rw [NNReal.lt_inv_iff_mul_lt hL_pos.ne', ← NNReal.coe_lt_coe, NNReal.coe_mul, coe_nnNorm,
      hL_symm, NNReal.coe_one]
    change ((c₁ - c₀) / 2) * ((c₀ + c₁) / 2)⁻¹ < 1
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]
    linarith
  let e : ℝ ≃ₜ ℝ := happrox.toHomeomorph X (Or.inr hK_lt)
  have he_eq : ⇑e = X := rfl
  refine ⟨e, he_eq, ?_⟩
  rw [← contDiffOn_univ]
  have he_cd : ContDiffOn ℝ (p + 1 : ℕ) e.toOpenPartialHomeomorph univ := by
    change ContDiffOn ℝ (p + 1 : ℕ) X univ
    exact hX.contDiffOn
  have hinv : ∀ s ∈ (univ : Set ℝ), (fderiv ℝ e.toOpenPartialHomeomorph s).IsInvertible := by
    intro s _
    let D : ℝ ≃L[ℝ] ℝ :=
      ContinuousLinearEquiv.smulLeft (Units.mk0 (deriv X s) (hc₀.trans_le (hderiv s).1).ne')
    refine ⟨D, ?_⟩
    change (D : ℝ →L[ℝ] ℝ) = fderiv ℝ X s
    ext
    simp [D]
  simpa using e.toOpenPartialHomeomorph.contDiffOn_symm_of_isInvertible_fderiv he_cd hinv

/-- Construct a global 1D homeomorphism `ℝ ≃ₜ ℝ` whose forward map is `X` from uniform positive
derivative bounds `0 < c₀ ≤ X'(s) ≤ c₁` and `ContDiff ℝ (p + 1) X`. -/
def contDiffDiffeomorph_of_deriv_bounds {X : ℝ → ℝ} {p : ℕ} {c₀ c₁ : ℝ}
    (hc₀ : 0 < c₀) (hX : ContDiff ℝ (p + 1 : ℕ) X)
    (hderiv : ∀ s : ℝ, c₀ ≤ deriv X s ∧ deriv X s ≤ c₁) :
    ℝ ≃ₜ ℝ where
  toFun := X
  invFun := (exists_homeomorph_of_deriv_bounds hc₀ hX hderiv).choose.symm
  left_inv s := by
    have h : ∀ t, (exists_homeomorph_of_deriv_bounds hc₀ hX hderiv).choose t = X t :=
      congrFun (exists_homeomorph_of_deriv_bounds hc₀ hX hderiv).choose_spec.1
    rw [← h s]
    exact (exists_homeomorph_of_deriv_bounds hc₀ hX hderiv).choose.symm_apply_apply s
  right_inv x := by
    have h : ∀ t, (exists_homeomorph_of_deriv_bounds hc₀ hX hderiv).choose t = X t :=
      congrFun (exists_homeomorph_of_deriv_bounds hc₀ hX hderiv).choose_spec.1
    rw [← h]
    exact (exists_homeomorph_of_deriv_bounds hc₀ hX hderiv).choose.apply_symm_apply x
  continuous_toFun := hX.continuous
  continuous_invFun :=
    (exists_homeomorph_of_deriv_bounds hc₀ hX hderiv).choose.continuous_invFun

@[simp]
theorem coe_contDiffDiffeomorph_of_deriv_bounds {X : ℝ → ℝ} {p : ℕ} {c₀ c₁ : ℝ}
    (hc₀ : 0 < c₀) (hX : ContDiff ℝ (p + 1 : ℕ) X)
    (hderiv : ∀ s : ℝ, c₀ ≤ deriv X s ∧ deriv X s ≤ c₁) :
    ⇑(contDiffDiffeomorph_of_deriv_bounds hc₀ hX hderiv) = X := rfl

theorem contDiffDiffeomorph_of_deriv_bounds_apply {X : ℝ → ℝ} {p : ℕ} {c₀ c₁ : ℝ}
    (hc₀ : 0 < c₀) (hX : ContDiff ℝ (p + 1 : ℕ) X)
    (hderiv : ∀ s : ℝ, c₀ ≤ deriv X s ∧ deriv X s ≤ c₁) (s : ℝ) :
    contDiffDiffeomorph_of_deriv_bounds hc₀ hX hderiv s = X s := rfl

/-- The inverse of `contDiffDiffeomorph_of_deriv_bounds hc₀ hX hderiv` is globally of class
`C^{p+1}` on `ℝ`. -/
theorem contDiff_contDiffDiffeomorph_of_deriv_bounds_symm {X : ℝ → ℝ} {p : ℕ} {c₀ c₁ : ℝ}
    (hc₀ : 0 < c₀) (hX : ContDiff ℝ (p + 1 : ℕ) X)
    (hderiv : ∀ s : ℝ, c₀ ≤ deriv X s ∧ deriv X s ≤ c₁) :
    ContDiff ℝ (p + 1 : ℕ) (contDiffDiffeomorph_of_deriv_bounds hc₀ hX hderiv).symm :=
  (exists_homeomorph_of_deriv_bounds hc₀ hX hderiv).choose_spec.2

/-- For any global homeomorphism `e : ℝ ≃ₜ ℝ` that is differentiable together with its inverse,
`deriv e.symm x = (deriv e (e.symm x))⁻¹`. -/
theorem deriv_diffeomorph_symm (e : ℝ ≃ₜ ℝ) (he : Differentiable ℝ e)
    (hes : Differentiable ℝ e.symm) (x : ℝ) :
    deriv e.symm x = (deriv e (e.symm x))⁻¹ := by
  have he' : HasDerivAt e (deriv e (e.symm x)) (e.symm x) := (he (e.symm x)).hasDerivAt
  have hes' : HasDerivAt e.symm (deriv e.symm x) x := (hes x).hasDerivAt
  have hcomp : HasDerivAt (fun y ↦ e (e.symm y)) (deriv e (e.symm x) * deriv e.symm x) x :=
    he'.comp x hes'
  have hid : (fun y ↦ e (e.symm y)) = id := funext e.apply_symm_apply
  rw [hid] at hcomp
  have h1 : deriv e (e.symm x) * deriv e.symm x = 1 := hcomp.unique (hasDerivAt_id x)
  exact eq_inv_of_mul_eq_one_right h1

/-- Uniform derivative bounds on `X : ℝ → ℝ` from `1` to `p + 1` together with `0 < c₀ ≤ X' ≤ c₁`
yield uniform bounds on `iteratedDeriv k (deriv m)` for all `k ≤ p` (`m = X⁻¹`). -/
theorem bounded_iteratedDeriv_deriv_symm {X : ℝ → ℝ} {p : ℕ} {c₀ c₁ : ℝ}
    (e : ℝ ≃ₜ ℝ) (he : ⇑e = X) (hX_cd : ContDiff ℝ (p + 1 : ℕ) X)
    (hm_cd : ContDiff ℝ (p + 1 : ℕ) e.symm)
    (hc₀ : 0 < c₀) (hderiv : ∀ s : ℝ, c₀ ≤ deriv X s ∧ deriv X s ≤ c₁)
    (hX_bd : ∀ k : ℕ, 1 ≤ k → k ≤ p + 1 → ∃ B : ℝ, ∀ s : ℝ, |iteratedDeriv k X s| ≤ B) :
    ∀ k : ℕ, k ≤ p → ∃ B : ℝ, ∀ x : ℝ, |iteratedDeriv k (deriv e.symm) x| ≤ B := by
  have hm'_cd : ContDiff ℝ (p : ℕ) (deriv e.symm) := contDiff_deriv_of_succ hm_cd
  have hX'_cd : ContDiff ℝ (p : ℕ) (deriv X) := contDiff_deriv_of_succ hX_cd
  have he_diff : Differentiable ℝ e :=
    he ▸ hX_cd.differentiable (by exact_mod_cast Nat.succ_ne_zero p)
  have hm_diff : Differentiable ℝ e.symm :=
    hm_cd.differentiable (by exact_mod_cast Nat.succ_ne_zero p)
  have hm'_bd0 : ∀ x : ℝ, |deriv e.symm x| ≤ c₀⁻¹ := fun x ↦ by
    have h1 : deriv e.symm x = (deriv X (e.symm x))⁻¹ := by
      simpa only [he] using deriv_diffeomorph_symm e he_diff hm_diff x
    have hpos : c₀ ≤ deriv X (e.symm x) := (hderiv (e.symm x)).1
    rw [h1, abs_inv, abs_of_pos (hc₀.trans_le hpos)]
    exact inv_anti₀ hc₀ hpos
  -- Prove simultaneously by induction on `k ≤ p`:
  -- (1) for any `g` that is `C^k` with bounded derivatives `0..k`, `(g ∘ e.symm)^(k)` is bounded;
  -- (2) `(deriv e.symm)^(k)` is bounded.
  have hboth : ∀ k : ℕ, k ≤ p →
      (∀ (g : ℝ → ℝ), ContDiff ℝ k g →
        (∀ j ≤ k, ∃ Bg : ℝ, ∀ s : ℝ, |iteratedDeriv j g s| ≤ Bg) →
        ∃ B : ℝ, ∀ x : ℝ, |iteratedDeriv k (g ∘ e.symm) x| ≤ B) ∧
      (∃ B : ℝ, ∀ x : ℝ, |iteratedDeriv k (deriv e.symm) x| ≤ B) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hkp
      have hcomp_k : ∀ (g : ℝ → ℝ), ContDiff ℝ k g →
          (∀ j ≤ k, ∃ Bg : ℝ, ∀ s : ℝ, |iteratedDeriv j g s| ≤ Bg) →
          ∃ B : ℝ, ∀ x : ℝ, |iteratedDeriv k (g ∘ e.symm) x| ≤ B := by
        intro g hg hg_bd
        cases k with
        | zero =>
          obtain ⟨Bg, hBg⟩ := hg_bd 0 le_rfl
          exact ⟨Bg, fun x ↦ by simpa using hBg (e.symm x)⟩
        | succ k' =>
          have hg' : ContDiff ℝ (k' : ℕ) (deriv g) := contDiff_deriv_of_succ hg
          have hg'_bd : ∀ j ≤ k', ∃ Bg' : ℝ, ∀ s : ℝ, |iteratedDeriv j (deriv g) s| ≤ Bg' := by
            intro j hj
            obtain ⟨Bg', hBg'⟩ := hg_bd (j + 1) (Nat.succ_le_succ hj)
            refine ⟨Bg', fun s ↦ ?_⟩
            rw [← iteratedDeriv_succ']
            exact hBg' s
          -- Differentiate `g ∘ e.symm`: `deriv (g ∘ e.symm) = (deriv g ∘ e.symm) * deriv e.symm`.
          have hderiv_eq : deriv (g ∘ e.symm) = (deriv g ∘ e.symm) * deriv e.symm := by
            ext x
            exact deriv_comp x ((hg.differentiable (by exact_mod_cast Nat.succ_ne_zero k')) _)
              ((hm_cd.differentiable (by exact_mod_cast Nat.succ_ne_zero p)) _)
          -- By Leibniz rule of order `k'`, we need bounds on `(deriv g ∘ e.symm)^(j)` for `j ≤ k'`
          -- and `(deriv e.symm)^(j)` for `j ≤ k'`.
          have hsub_g : ∀ j ≤ k', ∃ Bj : ℝ,
              ∀ x : ℝ, |iteratedDeriv j (deriv g ∘ e.symm) x| ≤ Bj := by
            intro j hj
            exact (ih j (Nat.lt_succ_of_le hj) (by omega)).1 (deriv g)
              (hg'.of_le (by exact_mod_cast hj)) (fun l hl ↦ hg'_bd l (hl.trans hj))
          have hsub_m : ∀ j ≤ k', ∃ Bm : ℝ,
              ∀ x : ℝ, |iteratedDeriv j (deriv e.symm) x| ≤ Bm := by
            intro j hj
            exact (ih j (Nat.lt_succ_of_le hj) (by omega)).2
          choose Bg_fn hBg_fn using fun j : Fin (k' + 1) ↦ hsub_g j.1 (Nat.lt_succ_iff.1 j.2)
          choose Bm_fn hBm_fn using fun j : Fin (k' + 1) ↦ hsub_m j.1 (Nat.lt_succ_iff.1 j.2)
          refine ⟨∑ j : Fin (k' + 1), (k'.choose j.1 : ℝ) * max (Bg_fn j) 0 *
            max (Bm_fn ⟨k' - j.1, by omega⟩) 0, fun x ↦ ?_⟩
          rw [iteratedDeriv_succ', hderiv_eq]
          have hc1 : ContDiffAt ℝ (k' : ℕ) (deriv g ∘ e.symm) x :=
            (hg'.comp (hm_cd.of_le (by exact_mod_cast (by omega : k' ≤ p + 1)))).contDiffAt
          have hc2 : ContDiffAt ℝ (k' : ℕ) (deriv e.symm) x :=
            (hm'_cd.of_le (by exact_mod_cast (by omega : k' ≤ p))).contDiffAt
          rw [iteratedDeriv_mul (n := k') hc1 hc2]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hsum_le : ∑ j ∈ Finset.range (k' + 1),
              |(k'.choose j : ℝ) * iteratedDeriv j (deriv g ∘ e.symm) x *
                iteratedDeriv (k' - j) (deriv e.symm) x| ≤
              ∑ j ∈ Finset.range (k' + 1), if h : j < k' + 1 then (k'.choose j : ℝ) *
                max (Bg_fn ⟨j, h⟩) 0 * max (Bm_fn ⟨k' - j, by omega⟩) 0 else 0 := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjlt : j < k' + 1 := Finset.mem_range.1 hj
            simp only [hjlt, ↓reduceDIte, abs_mul, Nat.abs_cast]
            gcongr
            · exact (hBg_fn ⟨j, hjlt⟩ x).trans (le_max_left _ _)
            · exact (hBm_fn ⟨k' - j, by omega⟩ x).trans (le_max_left _ _)
          refine hsum_le.trans_eq ?_
          rw [← Fin.sum_univ_eq_sum_range (fun j ↦ if h : j < k' + 1 then (k'.choose j : ℝ) *
            max (Bg_fn ⟨j, h⟩) 0 * max (Bm_fn ⟨k' - j, by omega⟩) 0 else 0)]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [j.isLt, ↓reduceDIte]
      refine ⟨hcomp_k, ?_⟩
      cases k with
      | zero => exact ⟨c₀⁻¹, hm'_bd0⟩
      | succ k' =>
        -- Differentiate `deriv e.symm * (deriv X ∘ e.symm) = 1` `(k' + 1)` times!
        have hprod : deriv e.symm * (deriv X ∘ e.symm) = fun _ ↦ (1 : ℝ) := by
          ext x
          have h1 : deriv e.symm x = (deriv X (e.symm x))⁻¹ := by
            simpa only [he] using deriv_diffeomorph_symm e he_diff hm_diff x
          have hne : deriv X (e.symm x) ≠ 0 := (hc₀.trans_le (hderiv _).1).ne'
          simp [h1, hne]
        have hX'_bd : ∀ j ≤ k' + 1, ∃ Bx : ℝ, ∀ s : ℝ, |iteratedDeriv j (deriv X) s| ≤ Bx := by
          intro j hj
          obtain ⟨Bx, hBx⟩ := hX_bd (j + 1) (by omega) (by omega)
          exact ⟨Bx, fun s ↦ by rw [← iteratedDeriv_succ']; exact hBx s⟩
        have hsub_m : ∀ j ≤ k', ∃ Bm : ℝ,
            ∀ x : ℝ, |iteratedDeriv j (deriv e.symm) x| ≤ Bm := fun j hj ↦
          (ih j (Nat.lt_succ_of_le hj) (by omega)).2
        have hsub_comp : ∀ j ≤ k' + 1, ∃ Bc : ℝ,
            ∀ x : ℝ, |iteratedDeriv j (deriv X ∘ e.symm) x| ≤ Bc := by
          intro j hj
          rcases Nat.lt_or_eq_of_le hj with hj' | rfl
          · exact (ih j (Nat.lt_succ_of_le (Nat.lt_succ_iff.1 hj')) (by omega)).1 (deriv X)
              (hX'_cd.of_le (by exact_mod_cast (by omega : j ≤ p)))
              (fun l hl ↦ hX'_bd l (hl.trans hj))
          · exact hcomp_k (deriv X) (hX'_cd.of_le (by exact_mod_cast (by omega : k' + 1 ≤ p)))
              hX'_bd
        choose Bm_fn hBm_fn using fun j : Fin (k' + 1) ↦ hsub_m j.1 (Nat.lt_succ_iff.1 j.2)
        choose Bc_fn hBc_fn using fun j : Fin (k' + 2) ↦ hsub_comp j.1 (Nat.lt_succ_iff.1 j.2)
        let S : ℝ := ∑ j : Fin (k' + 1), ((k' + 1).choose j.1 : ℝ) *
          max (Bm_fn j) 0 * max (Bc_fn ⟨k' + 1 - j.1, by omega⟩) 0
        refine ⟨c₀⁻¹ * S, fun x ↦ ?_⟩
        have hc1 : ContDiffAt ℝ ((k' + 1 : ℕ) : ℕ∞) (deriv e.symm) x :=
          (hm'_cd.of_le (by exact_mod_cast hkp)).contDiffAt
        have hc2 : ContDiffAt ℝ ((k' + 1 : ℕ) : ℕ∞) (deriv X ∘ e.symm) x :=
          ((hX'_cd.of_le (by exact_mod_cast hkp)).comp
            (hm_cd.of_le (by exact_mod_cast (by omega : k' + 1 ≤ p + 1)))).contDiffAt
        have hzero : iteratedDeriv (k' + 1) (deriv e.symm * (deriv X ∘ e.symm)) x = 0 := by
          rw [hprod, iteratedDeriv_succ', deriv_const']
          simp
        rw [iteratedDeriv_mul (n := k' + 1) hc1 hc2, Finset.sum_range_succ, Nat.choose_self,
          Nat.cast_one, one_mul, Nat.sub_self, iteratedDeriv_zero, Function.comp_apply] at hzero
        have hmain : iteratedDeriv (k' + 1) (deriv e.symm) x * deriv X (e.symm x) =
            - ∑ j ∈ Finset.range (k' + 1), ((k' + 1).choose j : ℝ) *
              iteratedDeriv j (deriv e.symm) x *
              iteratedDeriv (k' + 1 - j) (deriv X ∘ e.symm) x :=
          eq_neg_of_add_eq_zero_right hzero
        have hsum_abs : |∑ j ∈ Finset.range (k' + 1), ((k' + 1).choose j : ℝ) *
            iteratedDeriv j (deriv e.symm) x *
            iteratedDeriv (k' + 1 - j) (deriv X ∘ e.symm) x| ≤ S := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hstep : ∑ j ∈ Finset.range (k' + 1), |((k' + 1).choose j : ℝ) *
              iteratedDeriv j (deriv e.symm) x *
              iteratedDeriv (k' + 1 - j) (deriv X ∘ e.symm) x| ≤
              ∑ j ∈ Finset.range (k' + 1), if h : j < k' + 1 then ((k' + 1).choose j : ℝ) *
                max (Bm_fn ⟨j, h⟩) 0 * max (Bc_fn ⟨k' + 1 - j, by omega⟩) 0 else 0 := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjlt : j < k' + 1 := Finset.mem_range.1 hj
            simp only [hjlt, ↓reduceDIte, abs_mul, Nat.abs_cast]
            gcongr
            · exact (hBm_fn ⟨j, hjlt⟩ x).trans (le_max_left _ _)
            · exact (hBc_fn ⟨k' + 1 - j, by omega⟩ x).trans (le_max_left _ _)
          refine hstep.trans_eq ?_
          dsimp only [S]
          rw [← Fin.sum_univ_eq_sum_range (fun j ↦ if h : j < k' + 1 then ((k' + 1).choose j : ℝ) *
            max (Bm_fn ⟨j, h⟩) 0 * max (Bc_fn ⟨k' + 1 - j, by omega⟩) 0 else 0)]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [j.isLt, ↓reduceDIte]
        have hpos : 0 < deriv X (e.symm x) := hc₀.trans_le (hderiv _).1
        have hmul : |iteratedDeriv (k' + 1) (deriv e.symm) x| * deriv X (e.symm x) ≤ S := by
          rw [← abs_of_pos hpos, ← abs_mul, hmain, abs_neg]
          exact hsum_abs
        calc |iteratedDeriv (k' + 1) (deriv e.symm) x|
            ≤ (deriv X (e.symm x))⁻¹ * S := by
              rw [le_inv_mul_iff₀ hpos, mul_comm]
              exact hmul
          _ ≤ c₀⁻¹ * S := by gcongr; exact (hderiv _).1
  exact fun k hk ↦ (hboth k hk).2

end GlobalInverse1D

/-! ### 3. Planar Partial Derivatives and Curve Chain Rules -/

section PlanarPartial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First-order partial derivative of `F : ℝ × ℝ → E` in the first coordinate at `p = (x, y)`. -/
def partialFst (F : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  deriv (fun x ↦ F (x, p.2)) p.1

/-- First-order partial derivative of `F : ℝ × ℝ → E` in the second coordinate at `p = (x, y)`. -/
def partialSnd (F : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  deriv (fun y ↦ F (p.1, y)) p.2

/-- Definitional unfolding of `partialFst`. -/
theorem partialFst_def (F : ℝ × ℝ → E) (p : ℝ × ℝ) :
    partialFst F p = deriv (fun x ↦ F (x, p.2)) p.1 := rfl

/-- Definitional unfolding of `partialSnd`. -/
theorem partialSnd_def (F : ℝ × ℝ → E) (p : ℝ × ℝ) :
    partialSnd F p = deriv (fun y ↦ F (p.1, y)) p.2 := rfl

/-- Open-set congruence for `partialFst`. -/
theorem partialFst_congrOn {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {F G : ℝ × ℝ → E}
    {p : ℝ × ℝ} (hp : p ∈ Ω) (h : EqOn F G Ω) :
    partialFst F p = partialFst G p := by
  have hmem : {x : ℝ | (x, p.2) ∈ Ω} ∈ 𝓝 p.1 :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hΩ.mem_nhds hp)
  exact (Filter.EventuallyEq.deriv_eq (by filter_upwards [hmem] with x hx; exact h hx))

/-- Open-set congruence for `partialSnd`. -/
theorem partialSnd_congrOn {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {F G : ℝ × ℝ → E}
    {p : ℝ × ℝ} (hp : p ∈ Ω) (h : EqOn F G Ω) :
    partialSnd F p = partialSnd G p := by
  have hmem : {y : ℝ | (p.1, y) ∈ Ω} ∈ 𝓝 p.2 :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hΩ.mem_nhds hp)
  exact (Filter.EventuallyEq.deriv_eq (by filter_upwards [hmem] with y hy; exact h hy))

/-- Horizontal slice derivative induced by a Fréchet derivative on `ℝ × ℝ`. -/
theorem hasDerivAt_fst_of_hasFDerivAt {F : ℝ × ℝ → E} {L : ℝ × ℝ →L[ℝ] E} {p : ℝ × ℝ}
    (hF : HasFDerivAt F L p) :
    HasDerivAt (fun x ↦ F (x, p.2)) (L (1, 0)) p.1 :=
  hF.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))

/-- Vertical slice derivative induced by a Fréchet derivative on `ℝ × ℝ`. -/
theorem hasDerivAt_snd_of_hasFDerivAt {F : ℝ × ℝ → E} {L : ℝ × ℝ →L[ℝ] E} {p : ℝ × ℝ}
    (hF : HasFDerivAt F L p) :
    HasDerivAt (fun y ↦ F (p.1, y)) (L (0, 1)) p.2 :=
  hF.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))

/-- First partial derivative from a Fréchet derivative on `ℝ × ℝ`. -/
theorem partialFst_eq_of_hasFDerivAt {F : ℝ × ℝ → E} {L : ℝ × ℝ →L[ℝ] E} {p : ℝ × ℝ}
    (hF : HasFDerivAt F L p) :
    partialFst F p = L (1, 0) :=
  (hasDerivAt_fst_of_hasFDerivAt hF).deriv

/-- Second partial derivative from a Fréchet derivative on `ℝ × ℝ`. -/
theorem partialSnd_eq_of_hasFDerivAt {F : ℝ × ℝ → E} {L : ℝ × ℝ →L[ℝ] E} {p : ℝ × ℝ}
    (hF : HasFDerivAt F L p) :
    partialSnd F p = L (0, 1) :=
  (hasDerivAt_snd_of_hasFDerivAt hF).deriv

/-- Horizontal slice differentiability of a `C^n` map (`1 ≤ n`) on an open planar domain. -/
theorem differentiableAt_fst_of_contDiffOn {n : WithTop ℕ∞} {Ω : Set (ℝ × ℝ)}
    {F : ℝ × ℝ → E} (hF : ContDiffOn ℝ n F Ω) (hΩ : IsOpen Ω) (hn : 1 ≤ n)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    DifferentiableAt ℝ (fun x ↦ F (x, p.2)) p.1 :=
  (hasDerivAt_fst_of_hasFDerivAt ((hF.contDiffAt (hΩ.mem_nhds hp)).differentiableAt
    (ne_of_gt (lt_of_lt_of_le zero_lt_one hn))).hasFDerivAt).differentiableAt

/-- Vertical slice differentiability of a `C^n` map (`1 ≤ n`) on an open planar domain. -/
theorem differentiableAt_snd_of_contDiffOn {n : WithTop ℕ∞} {Ω : Set (ℝ × ℝ)}
    {F : ℝ × ℝ → E} (hF : ContDiffOn ℝ n F Ω) (hΩ : IsOpen Ω) (hn : 1 ≤ n)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    DifferentiableAt ℝ (fun y ↦ F (p.1, y)) p.2 :=
  (hasDerivAt_snd_of_hasFDerivAt ((hF.contDiffAt (hΩ.mem_nhds hp)).differentiableAt
    (ne_of_gt (lt_of_lt_of_le zero_lt_one hn))).hasFDerivAt).differentiableAt

private lemma partialFst_eq_fderiv_of_contDiffOn {n : WithTop ℕ∞} {Ω : Set (ℝ × ℝ)}
    {F : ℝ × ℝ → E} (hF : ContDiffOn ℝ n F Ω) (hΩ : IsOpen Ω) (hn : 1 ≤ n)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialFst F p = fderiv ℝ F p (1, 0) :=
  partialFst_eq_of_hasFDerivAt ((hF.contDiffAt (hΩ.mem_nhds hp)).differentiableAt
    (ne_of_gt (lt_of_lt_of_le zero_lt_one hn))).hasFDerivAt

private lemma partialSnd_eq_fderiv_of_contDiffOn {n : WithTop ℕ∞} {Ω : Set (ℝ × ℝ)}
    {F : ℝ × ℝ → E} (hF : ContDiffOn ℝ n F Ω) (hΩ : IsOpen Ω) (hn : 1 ≤ n)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialSnd F p = fderiv ℝ F p (0, 1) :=
  partialSnd_eq_of_hasFDerivAt ((hF.contDiffAt (hΩ.mem_nhds hp)).differentiableAt
    (ne_of_gt (lt_of_lt_of_le zero_lt_one hn))).hasFDerivAt

/-- If `F : ℝ × ℝ → E` is `C^(n + 1)` on an open set `Ω`, then `partialFst F` is `C^n` on `Ω`. -/
theorem contDiffOn_partialFst {n : WithTop ℕ∞} {Ω : Set (ℝ × ℝ)}
    {F : ℝ × ℝ → E} (hF : ContDiffOn ℝ (n + 1) F Ω) (hΩ : IsOpen Ω) :
    ContDiffOn ℝ n (partialFst F) Ω := by
  have h1 : (1 : WithTop ℕ∞) ≤ n + 1 := le_add_of_nonneg_left zero_le
  exact ((hF.fderiv_of_isOpen hΩ le_rfl).clm_apply contDiffOn_const).congr fun p hp ↦
    partialFst_eq_fderiv_of_contDiffOn hF hΩ h1 hp

/-- If `F : ℝ × ℝ → E` is `C^(n + 1)` on an open set `Ω`, then `partialSnd F` is `C^n` on `Ω`. -/
theorem contDiffOn_partialSnd {n : WithTop ℕ∞} {Ω : Set (ℝ × ℝ)}
    {F : ℝ × ℝ → E} (hF : ContDiffOn ℝ (n + 1) F Ω) (hΩ : IsOpen Ω) :
    ContDiffOn ℝ n (partialSnd F) Ω := by
  have h1 : (1 : WithTop ℕ∞) ≤ n + 1 := le_add_of_nonneg_left zero_le
  exact ((hF.fderiv_of_isOpen hΩ le_rfl).clm_apply contDiffOn_const).congr fun p hp ↦
    partialSnd_eq_fderiv_of_contDiffOn hF hΩ h1 hp

/-- Schwarz–Clairaut mixed-partial symmetry on an open planar domain for a `C²` map. -/
theorem partialFst_partialSnd_eq_partialSnd_partialFst {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {F : ℝ × ℝ → E} (hF : ContDiffOn ℝ 2 F Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialFst (partialSnd F) p = partialSnd (partialFst F) p := by
  have h12 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have hfp : ContDiffAt ℝ 2 F p := hF.contDiffAt (hΩ.mem_nhds hp)
  have hsymm : IsSymmSndFDerivAt ℝ F p := hfp.isSymmSndFDerivAt (by simp)
  have hdf : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) p) p := by
    have hcd : ContDiffOn ℝ 1 (fderiv ℝ F) Ω := hF.fderiv_of_isOpen hΩ (by norm_num)
    exact ((hcd.contDiffAt (hΩ.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
  have hSnd_eq : EqOn (partialSnd F) (fun q ↦ fderiv ℝ F q (0, 1)) Ω := fun q hq ↦
    partialSnd_eq_fderiv_of_contDiffOn hF hΩ h12 hq
  have hFst_eq : EqOn (partialFst F) (fun q ↦ fderiv ℝ F q (1, 0)) Ω := fun q hq ↦
    partialFst_eq_fderiv_of_contDiffOn hF hΩ h12 hq
  have hL_snd := hdf.clm_apply (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) p)
  have hL_fst := hdf.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) p)
  rw [partialFst_congrOn hΩ hp hSnd_eq, partialSnd_congrOn hΩ hp hFst_eq,
    partialFst_eq_of_hasFDerivAt hL_snd, partialSnd_eq_of_hasFDerivAt hL_fst]
  simpa using hsymm.eq (1, 0) (0, 1)

/-- Chain rule along a planar curve `t ↦ (x t, y t)` for a `C¹` map `F : ℝ × ℝ → E` on an open
set `Ω`. -/
theorem hasDerivAt_comp_curve {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {F : ℝ × ℝ → E}
    (hF : ContDiffOn ℝ 1 F Ω) {x y : ℝ → ℝ} {x' y' t : ℝ}
    (hp : (x t, y t) ∈ Ω) (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s ↦ F (x s, y s))
      (x' • partialFst F (x t, y t) + y' • partialSnd F (x t, y t)) t := by
  have hfd := ((hF.contDiffAt (hΩ.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
  have hpart : HasFDerivAt F
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (partialFst F (x t, y t)) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (partialSnd F (x t, y t))) (x t, y t) := by
    convert hfd using 1
    ext <;> simp [partialFst_eq_of_hasFDerivAt hfd, partialSnd_eq_of_hasFDerivAt hfd]
  simpa [Function.comp_def] using hpart.comp_hasDerivAt t (hx.prodMk hy)

/-- Chain rule along a graph `t ↦ (t, y t)` for a `C¹` map `F : ℝ × ℝ → E` on an open set `Ω`. -/
theorem hasDerivAt_comp_graph {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {F : ℝ × ℝ → E}
    (hF : ContDiffOn ℝ 1 F Ω) {y : ℝ → ℝ} {y' z : ℝ}
    (hp : (z, y z) ∈ Ω) (hy : HasDerivAt y y' z) :
    HasDerivAt (fun t ↦ F (t, y t))
      (partialFst F (z, y z) + y' • partialSnd F (z, y z)) z := by
  simpa using hasDerivAt_comp_curve hΩ hF hp (hasDerivAt_id z) hy

/-- Scalar chain rule along a graph `t ↦ (t, y t)` for a `C¹` function `F : ℝ × ℝ → ℝ` on an
open set `Ω`. -/
theorem hasDerivAt_comp_graph_real {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F Ω) {y : ℝ → ℝ} {y' z : ℝ}
    (hp : (z, y z) ∈ Ω) (hy : HasDerivAt y y' z) :
    HasDerivAt (fun t ↦ F (t, y t))
      (partialFst F (z, y z) + partialSnd F (z, y z) * y') z := by
  simpa [smul_eq_mul, mul_comm] using hasDerivAt_comp_graph hΩ hF hp hy

end PlanarPartial

/-! ### 4. Exponential Composition Lemma (`lemCompo`) -/

section LemCompo

/-- Helper bound: `(1 + a^(q*k)) ≤ 2 * (1 + a^(q*(k + 1)))` for `a ≥ 0` and `q ≥ 0`. -/
private lemma one_add_rpow_le_two_mul_succ {a q : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) (k : ℕ) :
    1 + a ^ (q * (k : ℝ)) ≤ 2 * (1 + a ^ (q * ((k + 1 : ℕ) : ℝ))) := by
  have hk_nonneg : 0 ≤ a ^ (q * ((k + 1 : ℕ) : ℝ)) := Real.rpow_nonneg ha _
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have h1 : (0 : ℝ) ^ (q * (k : ℝ)) ≤ 1 := by
      by_cases h0 : q * (k : ℝ) = 0 <;> simp [h0]
    linarith
  · rcases le_total 1 a with ha1 | ha1
    · have hle : a ^ (q * (k : ℝ)) ≤ a ^ (q * ((k + 1 : ℕ) : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le ha1
        have : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
        exact mul_le_mul_of_nonneg_left this hq
      linarith
    · have hle1 : a ^ (q * (k : ℝ)) ≤ 1 := Real.rpow_le_one ha_pos.le ha1 (by positivity)
      linarith

/-- Helper bound: `(1 + a^(q*k)) * (1 + a^q) ≤ 2 * (1 + a^(q*(k + 1)))` for `a, q ≥ 0`. -/
private lemma one_add_rpow_mul_one_add_le {a q : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) (k : ℕ) :
    (1 + a ^ (q * (k : ℝ))) * (1 + a ^ q) ≤ 2 * (1 + a ^ (q * ((k + 1 : ℕ) : ℝ))) := by
  rcases eq_or_lt_of_le hq with rfl | hq_pos
  · simp; norm_num
  have hpow_mul : a ^ (q * ((k + 1 : ℕ) : ℝ)) = a ^ (q * (k : ℝ)) * a ^ q := by
    have hmul : q * ((k + 1 : ℕ) : ℝ) = q * (k : ℝ) + q := by push_cast; ring
    rw [hmul, Real.rpow_add' ha (by positivity)]
  rw [hpow_mul]
  have hnonneg : 0 ≤ (1 - a ^ (q * (k : ℝ))) * (1 - a ^ q) := by
    rcases le_total a 1 with ha1 | ha1
    · have h1 : a ^ (q * (k : ℝ)) ≤ 1 := Real.rpow_le_one ha ha1 (by positivity)
      have h2 : a ^ q ≤ 1 := Real.rpow_le_one ha ha1 hq_pos.le
      exact mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)
    · have h1 : 1 ≤ a ^ (q * (k : ℝ)) := Real.one_le_rpow ha1 (by positivity)
      have h2 : 1 ≤ a ^ q := Real.one_le_rpow ha1 hq_pos.le
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h1) (sub_nonpos.2 h2)
  nlinarith

/-- Recursive coefficient functions `h_{m,k}(z)` for `lemCompo`. -/
private def compExpCoeff {ι : Type*} (g : ι → ℝ → ℂ) (δ : ι) : ℕ → ℕ → ℝ → ℂ
  | 0, _ => fun _ ↦ 0
  | 1, m => if m = 1 then deriv (g δ) else fun _ ↦ 0
  | k + 1, m =>
    if m = 1 then deriv (compExpCoeff g δ k 1)
    else if m ≤ k then deriv (compExpCoeff g δ k m) + deriv (g δ) * compExpCoeff g δ k (m - 1)
    else if m = k + 1 then deriv (g δ) * compExpCoeff g δ k k
    else fun _ ↦ 0

private lemma compExpCoeff_succ_one {ι : Type*} (g : ι → ℝ → ℂ) (δ : ι) (k : ℕ)
    (hk : 1 ≤ k) :
    compExpCoeff g δ (k + 1) 1 = deriv (compExpCoeff g δ k 1) := by
  cases k with
  | zero => omega
  | succ k' => simp [compExpCoeff]

private lemma compExpCoeff_succ_mid {ι : Type*} (g : ι → ℝ → ℂ) (δ : ι) (k m : ℕ)
    (hk : 1 ≤ k) (hm1 : 1 < m) (hmk : m ≤ k) :
    compExpCoeff g δ (k + 1) m =
      deriv (compExpCoeff g δ k m) + deriv (g δ) * compExpCoeff g δ k (m - 1) := by
  cases k with
  | zero => omega
  | succ k' =>
    have hm_ne : m ≠ 1 := hm1.ne'
    simp [compExpCoeff, hm_ne, hmk]

private lemma compExpCoeff_succ_top {ι : Type*} (g : ι → ℝ → ℂ) (δ : ι) (k : ℕ)
    (hk : 1 ≤ k) :
    compExpCoeff g δ (k + 1) (k + 1) = deriv (g δ) * compExpCoeff g δ k k := by
  cases k with
  | zero => omega
  | succ k' =>
    have h2 : ¬ (k' + 2 ≤ k' + 1) := by omega
    simp [compExpCoeff, h2]

private lemma contDiff_compExpCoeff {ι : Type*} (g : ι → ℝ → ℂ) (δ : ι) {p : ℕ}
    (hg : ContDiff ℝ p (g δ)) :
    ∀ k m : ℕ, 1 ≤ k → k ≤ p → 1 ≤ m → m ≤ k →
      ContDiff ℝ (p - k : ℕ) (compExpCoeff g δ k m) := by
  intro k
  induction k with
  | zero => intro _ hk; omega
  | succ k ih =>
    intro m _ hkp hm1 hmk
    cases k with
    | zero =>
      have hm_eq : m = 1 := by omega
      subst hm_eq
      change ContDiff ℝ (p - 1 : ℕ) (if (1 : ℕ) = 1 then deriv (g δ) else fun _ ↦ 0)
      simp only [↓reduceIte]
      exact contDiff_deriv_of_succ (hg.of_le (by exact_mod_cast (by omega : (p - 1) + 1 ≤ p)))
    | succ k' =>
      have hderiv_g : ContDiff ℝ (p - (k' + 2) : ℕ) (deriv (g δ)) :=
        contDiff_deriv_of_succ (hg.of_le (by exact_mod_cast (by omega : p - (k' + 2) + 1 ≤ p)))
      have h_prev_deriv : ∀ j : ℕ, 1 ≤ j → j ≤ k' + 1 →
          ContDiff ℝ (p - (k' + 2) : ℕ) (deriv (compExpCoeff g δ (k' + 1) j)) := by
        intro j hj1 hjk
        have hc := ih j (by omega) (by omega) hj1 hjk
        have hsub : p - (k' + 1) = (p - (k' + 2)) + 1 := by omega
        rw [hsub] at hc
        exact contDiff_deriv_of_succ hc
      rcases eq_or_lt_of_le hm1 with rfl | hm_gt
      · rw [compExpCoeff_succ_one g δ (k' + 1) (by omega)]
        exact h_prev_deriv 1 le_rfl (by omega)
      · rcases lt_or_eq_of_le hmk with hlt | rfl
        · have hm_le : m ≤ k' + 1 := Nat.lt_succ_iff.1 hlt
          rw [compExpCoeff_succ_mid g δ (k' + 1) m (by omega) hm_gt hm_le]
          have h1 := h_prev_deriv m hm_gt.le hm_le
          have h2 : ContDiff ℝ (p - (k' + 2) : ℕ) (compExpCoeff g δ (k' + 1) (m - 1)) :=
            (ih (m - 1) (by omega) (by omega) (by omega) (by omega)).of_le
              (by exact_mod_cast (by omega : p - (k' + 2) ≤ p - (k' + 1)))
          exact h1.add (hderiv_g.mul h2)
        · rw [compExpCoeff_succ_top g δ (k' + 1) (by omega)]
          have h2 : ContDiff ℝ (p - (k' + 2) : ℕ) (compExpCoeff g δ (k' + 1) (k' + 1)) :=
            (ih (k' + 1) (by omega) (by omega) (by omega) le_rfl).of_le
              (by exact_mod_cast (by omega : p - (k' + 2) ≤ p - (k' + 1)))
          exact hderiv_g.mul h2

/-- **Lemma `lemCompo` (`\label{lemCompo}`, Eq. (17)–(19))**: If `g δ ∈ C^p(ℝ; ℂ)` with
`‖g^{(k)}_δ(z)‖ ≤ C k * (1 + |z|^q)` for `1 ≤ k ≤ p`, then there exist `h_{m,k} ∈ C^{p-k}(ℝ; ℂ)`
and constants `C_{m,k}` independent of `z` and `δ` satisfying
`(d^k / dz^k) exp(g_δ(z)) = exp(g_δ(z)) * ∑_{m=1}^k h_{m,k}(z)` and
`‖h_{m,k}^{(n)}(z)‖ ≤ C_{m,k} * (1 + |z|^{q*k})` for all `0 ≤ n ≤ p - k`. -/
theorem lemCompo {ι : Type*} (g : ι → ℝ → ℂ) {p : ℕ} {q : ℝ} {C : ℕ → ℝ}
    (hdiff : ∀ δ : ι, ContDiff ℝ p (g δ))
    (hq : 0 ≤ q)
    (hbound : ∀ (δ : ι) (k : ℕ) (z : ℝ), 1 ≤ k → k ≤ p →
      ‖iteratedDeriv k (g δ) z‖ ≤ C k * (1 + |z| ^ q)) :
    ∃ (h : ι → ℕ → ℕ → ℝ → ℂ) (Cmk : ℕ → ℕ → ℝ),
      (∀ δ k m, 1 ≤ k → k ≤ p → 1 ≤ m → m ≤ k → ContDiff ℝ (p - k : ℕ) (h δ m k)) ∧
      (∀ δ k z, 1 ≤ k → k ≤ p →
        iteratedDeriv k (fun z ↦ Complex.exp (g δ z)) z =
          Complex.exp (g δ z) * ∑ m ∈ Finset.Icc 1 k, h δ m k z) ∧
      (∀ δ k m n z, 1 ≤ k → k ≤ p → 1 ≤ m → m ≤ k → n ≤ p - k →
        ‖iteratedDeriv n (h δ m k) z‖ ≤ Cmk m k * (1 + |z| ^ (q * (k : ℝ)))) := by
  let h : ι → ℕ → ℕ → ℝ → ℂ := fun δ m k ↦ compExpCoeff g δ k m
  have hreg : ∀ δ k m, 1 ≤ k → k ≤ p → 1 ≤ m → m ≤ k →
      ContDiff ℝ (p - k : ℕ) (h δ m k) :=
    fun δ k m hk1 hkp hm1 hmk ↦ contDiff_compExpCoeff g δ (hdiff δ) k m hk1 hkp hm1 hmk
  have hderiv_id : ∀ δ k z, 1 ≤ k → k ≤ p →
      iteratedDeriv k (fun z ↦ Complex.exp (g δ z)) z =
        Complex.exp (g δ z) * ∑ m ∈ Finset.Icc 1 k, h δ m k z := by
    intro δ k
    induction k with
    | zero => intro z hk; omega
    | succ k ih =>
      intro z _ hkp
      cases k with
      | zero =>
        rw [iteratedDeriv_one]
        have hg1 : DifferentiableAt ℝ (g δ) z :=
          ((hdiff δ).differentiable (by exact_mod_cast (by omega : p ≠ 0))) z
        rw [deriv_cexp hg1]
        simp [h, compExpCoeff]
      | succ k' =>
        have hstep := fun w ↦ ih w (by omega) (by omega)
        rw [iteratedDeriv_succ, funext hstep]
        have hcd_exp : ContDiff ℝ 1 (fun w ↦ Complex.exp (g δ w)) :=
          Complex.contDiff_exp.comp ((hdiff δ).of_le (by exact_mod_cast (by omega : 1 ≤ p)))
        have hcd_sum : ContDiff ℝ 1 (fun w ↦ ∑ m ∈ Finset.Icc 1 (k' + 1), h δ m (k' + 1) w) := by
          refine ContDiff.sum fun m hm ↦ ?_
          rw [Finset.mem_Icc] at hm
          exact (hreg δ (k' + 1) m (by omega) (by omega) hm.1 hm.2).of_le
            (by exact_mod_cast (by omega : 1 ≤ p - (k' + 1)))
        have hd1 : DifferentiableAt ℝ (fun w ↦ Complex.exp (g δ w)) z :=
          (hcd_exp.differentiable one_ne_zero) z
        have hd2 : DifferentiableAt ℝ (fun w ↦ ∑ m ∈ Finset.Icc 1 (k' + 1), h δ m (k' + 1) w) z :=
          (hcd_sum.differentiable one_ne_zero) z
        have hg_diff : DifferentiableAt ℝ (g δ) z :=
          ((hdiff δ).differentiable (by exact_mod_cast (by omega : p ≠ 0))) z
        rw [deriv_fun_mul hd1 hd2, deriv_cexp hg_diff]
        have hdsum : deriv (fun w ↦ ∑ m ∈ Finset.Icc 1 (k' + 1), h δ m (k' + 1) w) z =
            ∑ m ∈ Finset.Icc 1 (k' + 1), deriv (h δ m (k' + 1)) z :=
          (HasDerivAt.fun_sum fun m hm ↦ by
            rw [Finset.mem_Icc] at hm
            exact (((hreg δ (k' + 1) m (by omega) (by omega) hm.1 hm.2).differentiable
              (by exact_mod_cast (by omega : p - (k' + 1) ≠ 0))) z).hasDerivAt).deriv
        rw [hdsum]
        have hsum_split :
            (∑ m ∈ Finset.Icc 1 (k' + 1), deriv (h δ m (k' + 1)) z) +
              deriv (g δ) z * (∑ m ∈ Finset.Icc 1 (k' + 1), h δ m (k' + 1) z) =
              ∑ m ∈ Finset.Icc 1 (k' + 2), h δ m (k' + 2) z := by
          rw [Finset.mul_sum]
          have hL1 : ∑ m ∈ Finset.Icc 1 (k' + 1), deriv (h δ m (k' + 1)) z =
              deriv (h δ 1 (k' + 1)) z +
                ∑ m ∈ Finset.Icc 2 (k' + 1), deriv (h δ m (k' + 1)) z := by
            have h1_icc : Finset.Icc 1 (k' + 1) = insert 1 (Finset.Icc 2 (k' + 1)) := by
              ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [h1_icc, Finset.sum_insert (by simp)]
          have hL2 : ∑ m ∈ Finset.Icc 1 (k' + 1), deriv (g δ) z * h δ m (k' + 1) z =
              (∑ m ∈ Finset.Icc 2 (k' + 1), deriv (g δ) z * h δ (m - 1) (k' + 1) z) +
                deriv (g δ) z * h δ (k' + 1) (k' + 1) z := by
            have hshift : ∑ m ∈ Finset.Icc 2 (k' + 2), deriv (g δ) z * h δ (m - 1) (k' + 1) z =
                ∑ m ∈ Finset.Icc 1 (k' + 1), deriv (g δ) z * h δ m (k' + 1) z := by
              refine Finset.sum_bij (fun m _ ↦ m - 1)
                (fun m hm ↦ by simp only [Finset.mem_Icc] at hm ⊢; omega)
                (fun m₁ hm₁ m₂ hm₂ heq ↦ by
                  simp only [Finset.mem_Icc] at hm₁ hm₂; omega)
                (fun b hb ↦ ⟨b + 1, by simp only [Finset.mem_Icc] at hb ⊢; omega, by simp⟩)
                (fun _ _ ↦ rfl)
            have h2_icc : Finset.Icc 2 (k' + 2) = insert (k' + 2) (Finset.Icc 2 (k' + 1)) := by
              ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [← hshift, h2_icc, Finset.sum_insert (by simp), add_comm]
            simp
          have hR : ∑ m ∈ Finset.Icc 1 (k' + 2), h δ m (k' + 2) z =
              h δ 1 (k' + 2) z + (∑ m ∈ Finset.Icc 2 (k' + 1), h δ m (k' + 2) z) +
                h δ (k' + 2) (k' + 2) z := by
            have h1 : Finset.Icc 1 (k' + 2) =
                insert 1 (insert (k' + 2) (Finset.Icc 2 (k' + 1))) := by
              ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
            ring
          rw [hR]
          have h1eq : h δ 1 (k' + 2) z = deriv (h δ 1 (k' + 1)) z :=
            congrFun (compExpCoeff_succ_one g δ (k' + 1) (by omega)) z
          have htop : h δ (k' + 2) (k' + 2) z = deriv (g δ) z * h δ (k' + 1) (k' + 1) z :=
            congrFun (compExpCoeff_succ_top g δ (k' + 1) (by omega)) z
          have hmid : ∑ m ∈ Finset.Icc 2 (k' + 1), h δ m (k' + 2) z =
              ∑ m ∈ Finset.Icc 2 (k' + 1),
                (deriv (h δ m (k' + 1)) z + deriv (g δ) z * h δ (m - 1) (k' + 1) z) := by
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            rw [Finset.mem_Icc] at hm
            exact congrFun (compExpCoeff_succ_mid g δ (k' + 1) m (by omega) hm.1 hm.2) z
          rw [h1eq, htop, hmid, Finset.sum_add_distrib, hL1, hL2]
          ring
        rw [← hsum_split]
        ring
  -- Now construct constants `Cmk m k` independent of `z` and `δ` by induction on `k`.
  let Cmax : ℝ := ∑ j ∈ Finset.Icc 1 p, max (C j) 0
  have hCmax_nonneg : 0 ≤ Cmax := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hg_all : ∀ (δ : ι) (r : ℕ) (z : ℝ), 1 ≤ r → r ≤ p →
      ‖iteratedDeriv r (g δ) z‖ ≤ Cmax * (1 + |z| ^ q) := by
    intro δ r z hr1 hrp
    refine (hbound δ r z hr1 hrp).trans ?_
    have hle : C r ≤ Cmax := (le_max_left _ _).trans
      (Finset.single_le_sum (fun j _ ↦ le_max_right (C j) 0)
        (Finset.mem_Icc.2 ⟨hr1, hrp⟩))
    gcongr
  have hrec : ∀ k : ℕ, 1 ≤ k → k ≤ p → ∃ Ck : ℕ → ℝ, ∀ m : ℕ, 1 ≤ m → m ≤ k →
      ∀ (δ : ι) (n : ℕ) (z : ℝ), n ≤ p - k →
        ‖iteratedDeriv n (h δ m k) z‖ ≤ Ck m * (1 + |z| ^ (q * (k : ℝ))) := by
    intro k
    induction k with
    | zero => intro hk; omega
    | succ k ih =>
      intro hk1 hkp
      cases k with
      | zero =>
        refine ⟨fun _ ↦ Cmax, fun m hm1 hmk δ n z hnp ↦ ?_⟩
        have hm_eq : m = 1 := by omega
        subst hm_eq
        have hheq : h δ 1 1 = deriv (g δ) := by simp [h, compExpCoeff]
        rw [hheq, ← iteratedDeriv_succ']
        simpa using hg_all δ (n + 1) z (by omega) (by omega)
      | succ k' =>
        obtain ⟨Ck', hCk'⟩ := ih (by omega) (by omega)
        let M : ℝ := ∑ m ∈ Finset.Icc 1 (k' + 1), max (Ck' m) 0
        have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
        let nextC : ℝ := 2 * M + 2 ^ p * (Cmax * M) * 2
        refine ⟨fun _ ↦ nextC, fun m hm1 hmk δ n z hnp ↦ ?_⟩
        have h12 : (1 + |z| ^ (q * ((k' + 1 : ℕ) : ℝ))) * (1 + |z| ^ q) ≤
            2 * (1 + |z| ^ (q * ((k' + 2 : ℕ) : ℝ))) :=
          one_add_rpow_mul_one_add_le (abs_nonneg z) hq (k' + 1)
        have h1p_le : (1 + |z| ^ (q * ((k' + 1 : ℕ) : ℝ))) ≤
            2 * (1 + |z| ^ (q * ((k' + 2 : ℕ) : ℝ))) :=
          one_add_rpow_le_two_mul_succ (abs_nonneg z) hq (k' + 1)
        have hterm1 : ∀ m0, 1 ≤ m0 → m0 ≤ k' + 1 →
            ‖iteratedDeriv n (deriv (h δ m0 (k' + 1))) z‖ ≤
              (2 * M) * (1 + |z| ^ (q * ((k' + 2 : ℕ) : ℝ))) := by
          intro m0 hm01 hm0k
          rw [← iteratedDeriv_succ']
          have hle1 := hCk' m0 hm01 hm0k δ (n + 1) z (by omega)
          have hM_m0 : Ck' m0 ≤ M := (le_max_left _ _).trans
            (Finset.single_le_sum (fun j _ ↦ le_max_right _ _)
              (Finset.mem_Icc.2 ⟨hm01, hm0k⟩))
          calc ‖iteratedDeriv (n + 1) (h δ m0 (k' + 1)) z‖
              ≤ Ck' m0 * (1 + |z| ^ (q * ((k' + 1 : ℕ) : ℝ))) := hle1
            _ ≤ M * (1 + |z| ^ (q * ((k' + 1 : ℕ) : ℝ))) := by gcongr
            _ ≤ M * (2 * (1 + |z| ^ (q * ((k' + 2 : ℕ) : ℝ)))) := by gcongr
            _ = (2 * M) * (1 + |z| ^ (q * ((k' + 2 : ℕ) : ℝ))) := by ring
        have hterm2 : ∀ m0, 1 ≤ m0 → m0 ≤ k' + 1 →
            ‖iteratedDeriv n (deriv (g δ) * h δ m0 (k' + 1)) z‖ ≤
              (2 ^ p * (Cmax * M) * 2) * (1 + |z| ^ (q * ((k' + 2 : ℕ) : ℝ))) := by
          intro m0 hm01 hm0k
          have hc1 : ContDiffAt ℝ (n : ℕ) (deriv (g δ)) z :=
            ((contDiff_deriv_of_succ ((hdiff δ).of_le
              (by exact_mod_cast (by omega : p - 1 + 1 ≤ p)))).of_le
              (by exact_mod_cast (by omega : n ≤ p - 1))).contDiffAt
          have hc2 : ContDiffAt ℝ (n : ℕ) (h δ m0 (k' + 1)) z :=
            ((hreg δ (k' + 1) m0 (by omega) (by omega) hm01 hm0k).of_le
              (by exact_mod_cast (by omega : n ≤ p - (k' + 1)))).contDiffAt
          rw [iteratedDeriv_mul (n := n) hc1 hc2]
          refine (norm_sum_le _ _).trans ?_
          have hM_m0 : Ck' m0 ≤ M := (le_max_left _ _).trans
            (Finset.single_le_sum (fun j _ ↦ le_max_right _ _)
              (Finset.mem_Icc.2 ⟨hm01, hm0k⟩))
          have hsum : ∑ j ∈ Finset.range (n + 1),
              ‖((n.choose j : ℂ) * iteratedDeriv j (deriv (g δ)) z *
                iteratedDeriv (n - j) (h δ m0 (k' + 1)) z)‖ ≤
              ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
                (Cmax * M * (2 * (1 + |z| ^ (q * ((k' + 2 : ℕ) : ℝ))))) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj_le : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
            rw [norm_mul, norm_mul, Complex.norm_natCast, mul_assoc]
            have hd1 : ‖iteratedDeriv j (deriv (g δ)) z‖ ≤ Cmax * (1 + |z| ^ q) := by
              rw [← iteratedDeriv_succ']
              exact hg_all δ (j + 1) z (by omega) (by omega)
            have hd2 : ‖iteratedDeriv (n - j) (h δ m0 (k' + 1)) z‖ ≤
                M * (1 + |z| ^ (q * ((k' + 1 : ℕ) : ℝ))) :=
              (hCk' m0 hm01 hm0k δ (n - j) z (by omega)).trans (by gcongr)
            have hprod : ‖iteratedDeriv j (deriv (g δ)) z‖ *
                ‖iteratedDeriv (n - j) (h δ m0 (k' + 1)) z‖ ≤
                Cmax * M * ((1 + |z| ^ (q * ((k' + 1 : ℕ) : ℝ))) * (1 + |z| ^ q)) := by
              calc ‖iteratedDeriv j (deriv (g δ)) z‖ *
                    ‖iteratedDeriv (n - j) (h δ m0 (k' + 1)) z‖
                  ≤ (Cmax * (1 + |z| ^ q)) * (M * (1 + |z| ^ (q * ((k' + 1 : ℕ) : ℝ)))) :=
                    mul_le_mul hd1 hd2 (norm_nonneg _) (by positivity)
                _ = Cmax * M * ((1 + |z| ^ (q * ((k' + 1 : ℕ) : ℝ))) * (1 + |z| ^ q)) := by
                    ring
            have hprod2 : ‖iteratedDeriv j (deriv (g δ)) z‖ *
                ‖iteratedDeriv (n - j) (h δ m0 (k' + 1)) z‖ ≤
                Cmax * M * (2 * (1 + |z| ^ (q * ((k' + 2 : ℕ) : ℝ)))) :=
              hprod.trans (mul_le_mul_of_nonneg_left h12 (by positivity))
            exact mul_le_mul_of_nonneg_left hprod2 (Nat.cast_nonneg _)
          refine hsum.trans ?_
          rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow,
            Nat.cast_ofNat]
          have h2np : (2 : ℝ) ^ n ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) (by omega)
          calc (2 : ℝ) ^ n * (Cmax * M * (2 * (1 + |z| ^ (q * ((k' + 2 : ℕ) : ℝ)))))
              ≤ (2 : ℝ) ^ p * (Cmax * M * (2 * (1 + |z| ^ (q * ((k' + 2 : ℕ) : ℝ))))) := by
                gcongr
            _ = (2 ^ p * (Cmax * M) * 2) * (1 + |z| ^ (q * ((k' + 2 : ℕ) : ℝ))) := by ring
        have hr_nonneg : 0 ≤ 1 + |z| ^ (q * ((k' + 2 : ℕ) : ℝ)) := by positivity
        rcases eq_or_lt_of_le hm1 with rfl | hm_gt
        · dsimp only [h]
          rw [compExpCoeff_succ_one g δ (k' + 1) (by omega)]
          refine (hterm1 1 le_rfl (by omega)).trans ?_
          dsimp only [nextC]
          have : 0 ≤ 2 ^ p * (Cmax * M) * 2 * (1 + |z| ^ (q * ((k' + 2 : ℕ) : ℝ))) := by
            positivity
          linarith
        · rcases lt_or_eq_of_le hmk with hlt | rfl
          · have hm_le : m ≤ k' + 1 := Nat.lt_succ_iff.1 hlt
            dsimp only [h]
            rw [compExpCoeff_succ_mid g δ (k' + 1) m (by omega) hm_gt hm_le]
            have hc1 : ContDiffAt ℝ (n : ℕ) (deriv (h δ m (k' + 1))) z := by
              have hsub : ContDiff ℝ (n + 1 : ℕ) (h δ m (k' + 1)) :=
                (hreg δ (k' + 1) m (by omega) (by omega) hm_gt.le hm_le).of_le
                  (by exact_mod_cast (by omega : n + 1 ≤ p - (k' + 1)))
              exact (contDiff_deriv_of_succ hsub).contDiffAt
            have hc2 : ContDiffAt ℝ (n : ℕ) (deriv (g δ) * h δ (m - 1) (k' + 1)) z := by
              have ha : ContDiffAt ℝ (n : ℕ) (deriv (g δ)) z :=
                ((contDiff_deriv_of_succ ((hdiff δ).of_le
                  (by exact_mod_cast (by omega : p - 1 + 1 ≤ p)))).of_le
                  (by exact_mod_cast (by omega : n ≤ p - 1))).contDiffAt
              have hb : ContDiffAt ℝ (n : ℕ) (h δ (m - 1) (k' + 1)) z :=
                ((hreg δ (k' + 1) (m - 1) (by omega) (by omega) (by omega)
                  (by omega)).of_le
                  (by exact_mod_cast (by omega : n ≤ p - (k' + 1)))).contDiffAt
              exact ha.mul hb
            rw [iteratedDeriv_add hc1 hc2]
            refine (norm_add_le _ _).trans ?_
            calc ‖iteratedDeriv n (deriv (h δ m (k' + 1))) z‖ +
                  ‖iteratedDeriv n (deriv (g δ) * h δ (m - 1) (k' + 1)) z‖
                ≤ (2 * M) * (1 + |z| ^ (q * ((k' + 2 : ℕ) : ℝ))) +
                    (2 ^ p * (Cmax * M) * 2) * (1 + |z| ^ (q * ((k' + 2 : ℕ) : ℝ))) :=
                  add_le_add (hterm1 m hm_gt.le hm_le) (hterm2 (m - 1) (by omega) (by omega))
              _ = nextC * (1 + |z| ^ (q * ((k' + 2 : ℕ) : ℝ))) := by simp only [nextC]; ring
          · dsimp only [h]
            rw [compExpCoeff_succ_top g δ (k' + 1) (by omega)]
            refine (hterm2 (k' + 1) (by omega) le_rfl).trans ?_
            dsimp only [nextC]
            have : 0 ≤ 2 * M * (1 + |z| ^ (q * ((k' + 2 : ℕ) : ℝ))) := by positivity
            linarith
  choose Ck hCk using fun k : Fin (p + 1) ↦
    if hk : 1 ≤ k.1 then hrec k.1 hk (Nat.lt_succ_iff.1 k.2) else ⟨fun _ ↦ 0, by intro; omega⟩
  refine ⟨h, fun m k ↦ if hk : k ≤ p then Ck ⟨k, Nat.lt_succ_of_le hk⟩ m else 0, hreg, hderiv_id,
    fun δ k m n z hk1 hkp hm1 hmk hnp ↦ ?_⟩
  simp only [hkp, ↓reduceDIte]
  exact hCk ⟨k, Nat.lt_succ_of_le hkp⟩ m hm1 hmk δ n z hnp

/-- Derivative bound for `exp (g δ z)` from `lemCompo` when `‖g^{(r)}_δ(z)‖ ≤ C r * (1 + |z|^q)`. -/
theorem norm_iteratedDeriv_cexp_le {ι : Type*} (g : ι → ℝ → ℂ) {p : ℕ} {q : ℝ} {C : ℕ → ℝ}
    (hdiff : ∀ δ : ι, ContDiff ℝ p (g δ)) (hq : 0 ≤ q)
    (hbound : ∀ (δ : ι) (k : ℕ) (z : ℝ), 1 ≤ k → k ≤ p →
      ‖iteratedDeriv k (g δ) z‖ ≤ C k * (1 + |z| ^ q)) :
    ∃ K : ℕ → ℝ, ∀ (δ : ι) (k : ℕ) (z : ℝ), 1 ≤ k → k ≤ p →
      ‖iteratedDeriv k (fun w ↦ Complex.exp (g δ w)) z‖ ≤
        K k * ‖Complex.exp (g δ z)‖ * (1 + |z| ^ (q * (k : ℝ))) := by
  obtain ⟨h, Cmk, _, hid, hbd⟩ := lemCompo g hdiff hq hbound
  refine ⟨fun k ↦ ∑ m ∈ Finset.Icc 1 k, max (Cmk m k) 0, fun δ k z hk1 hkp ↦ ?_⟩
  rw [hid δ k z hk1 hkp, norm_mul]
  have hsum : ‖∑ m ∈ Finset.Icc 1 k, h δ m k z‖ ≤
      (∑ m ∈ Finset.Icc 1 k, max (Cmk m k) 0) * (1 + |z| ^ (q * (k : ℝ))) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    have hb := hbd δ k m 0 z hk1 hkp hm.1 hm.2 (Nat.zero_le _)
    rw [iteratedDeriv_zero] at hb
    refine hb.trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  calc ‖Complex.exp (g δ z)‖ * ‖∑ m ∈ Finset.Icc 1 k, h δ m k z‖
      ≤ ‖Complex.exp (g δ z)‖ *
          ((∑ m ∈ Finset.Icc 1 k, max (Cmk m k) 0) * (1 + |z| ^ (q * (k : ℝ)))) :=
        mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
    _ = (∑ m ∈ Finset.Icc 1 k, max (Cmk m k) 0) * ‖Complex.exp (g δ z)‖ *
          (1 + |z| ^ (q * (k : ℝ))) := by ring

end LemCompo

/-! ### 4. Complex Gaussian Moment Integrals (`d_p`) and Tail Bounds -/

section GaussianMoments

/-- Complex Gaussian moment integral `d_p(c₁) = ∫_{-∞}^∞ z^p exp(i c₁ z^2 - z^2 / 2) dz`
from `\label{d_p}` in `gb_arXiv2.tex`. -/
def gaussianMoment (p : ℕ) (c₁ : ℝ) : ℂ :=
  ∫ z : ℝ, (z : ℂ) ^ p *
    Complex.exp (Complex.I * (c₁ : ℂ) * (z : ℂ) ^ 2 - (z : ℂ) ^ 2 / 2)

/-- Definitional unfolding of `gaussianMoment`. -/
theorem gaussianMoment_def (p : ℕ) (c₁ : ℝ) :
    gaussianMoment p c₁ =
      ∫ z : ℝ, (z : ℂ) ^ p *
        Complex.exp (Complex.I * (c₁ : ℂ) * (z : ℂ) ^ 2 - (z : ℂ) ^ 2 / 2) := rfl

private lemma c1_sub_half_re_pos (c₁ : ℝ) :
    0 < ((1 - 2 * Complex.I * (c₁ : ℂ)) / 2).re := by
  have hre : ((1 - 2 * Complex.I * (c₁ : ℂ)) / 2).re = 1 / 2 := by
    simp [Complex.div_ofNat]
  rw [hre]
  norm_num

private lemma exp_c1_eq_neg_mul (c₁ : ℝ) (z : ℝ) :
    Complex.exp (Complex.I * (c₁ : ℂ) * (z : ℂ) ^ 2 - (z : ℂ) ^ 2 / 2) =
      Complex.exp (-((1 - 2 * Complex.I * (c₁ : ℂ)) / 2) * (z : ℂ) ^ 2) := by
  congr 1
  ring

/-- Integrability of `|z|^m * exp(-a * z^2)` on `ℝ` for `a > 0`. -/
theorem integrable_abs_pow_mul_exp_neg_sq (m : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun z : ℝ ↦ |z| ^ m * Real.exp (-a * z ^ 2)) := by
  have hm_gt : (-1 : ℝ) < (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hIoi : IntegrableOn (fun z : ℝ ↦ |z| ^ m * Real.exp (-a * z ^ 2)) (Ioi 0) := by
    refine (integrableOn_rpow_mul_exp_neg_mul_sq ha hm_gt).congr_fun
      (fun z hz ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [Real.rpow_natCast, abs_of_nonneg (le_of_lt hz)]
  have hIio : IntegrableOn (fun z : ℝ ↦ |z| ^ m * Real.exp (-a * z ^ 2)) (Iio 0) := by
    rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
    simpa [Function.comp_def, neg_preimage, neg_Iio, neg_zero] using hIoi
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  exact ⟨hIio, hIoi⟩

/-- Integrability of `(z : ℂ)^p * exp(-b * z^2)` on `ℝ` when `0 < b.re`. -/
theorem integrable_zpow_mul_cexp_gaussian (p : ℕ) {b : ℂ} (hb : 0 < b.re) :
    Integrable (fun z : ℝ ↦ (z : ℂ) ^ p * Complex.exp (-b * (z : ℂ) ^ 2)) := by
  refine Integrable.mono' (integrable_abs_pow_mul_exp_neg_sq p hb) (by fun_prop) ?_
  filter_upwards with z
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_cexp_neg_mul_sq]

/-- Integrability of the integrand defining `gaussianMoment p c₁`. -/
theorem integrable_zpow_mul_cexp_c1 (p : ℕ) (c₁ : ℝ) :
    Integrable (fun z : ℝ ↦ (z : ℂ) ^ p *
      Complex.exp (Complex.I * (c₁ : ℂ) * (z : ℂ) ^ 2 - (z : ℂ) ^ 2 / 2)) := by
  simpa only [exp_c1_eq_neg_mul] using
    integrable_zpow_mul_cexp_gaussian p (c1_sub_half_re_pos c₁)

/-- Odd-order complex Gaussian moments `d_{2k+1}(c₁)` vanish identically. -/
theorem gaussianMoment_odd (k : ℕ) (c₁ : ℝ) : gaussianMoment (2 * k + 1) c₁ = 0 := by
  let f : ℝ → ℂ := fun z ↦ (z : ℂ) ^ (2 * k + 1) *
    Complex.exp (Complex.I * (c₁ : ℂ) * (z : ℂ) ^ 2 - (z : ℂ) ^ 2 / 2)
  change ∫ z : ℝ, f z = 0
  have hneg : ∫ z : ℝ, f (-z) = ∫ z : ℝ, f z := integral_neg_eq_self f volume
  have hfneg : (fun z : ℝ ↦ f (-z)) = fun z : ℝ ↦ -f z := by
    ext z
    simp [f, pow_succ]
  rw [hfneg, MeasureTheory.integral_neg] at hneg
  have hsum : (∫ z : ℝ, f z) + ∫ z : ℝ, f z = 0 := by linear_combination -hneg
  exact add_self_eq_zero.mp hsum

/-- Zeroth complex Gaussian moment `d₀(c₁) = (2π)^{1/2} (1 - 2 i c₁)^{-1/2}`. -/
theorem gaussianMoment_zero (c₁ : ℝ) :
    gaussianMoment 0 c₁ =
      (2 * π : ℂ) ^ (1 / 2 : ℂ) * (1 - 2 * Complex.I * (c₁ : ℂ)) ^ (-(1 / 2 : ℂ)) := by
  let w : ℂ := 1 - 2 * Complex.I * (c₁ : ℂ)
  let b : ℂ := w / 2
  have hb_re : 0 < b.re := c1_sub_half_re_pos c₁
  have hw_re : 0 < w.re := by simp [w]
  have hw_ne : w ≠ 0 := by intro h; rw [h] at hw_re; simp at hw_re
  have hw_arg : w.arg ≠ π := by
    have hlt := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hw_re)
    linarith [abs_lt.1 hlt, Real.pi_pos]
  have h0 : gaussianMoment 0 c₁ = (π / b) ^ (1 / 2 : ℂ) := by
    rw [gaussianMoment_def]
    simpa [b, w, exp_c1_eq_neg_mul] using integral_gaussian_complex hb_re
  have hpb : (π : ℂ) / b = ((2 * π : ℝ) : ℂ) * w⁻¹ := by
    simp only [b, Complex.ofReal_mul, Complex.ofReal_ofNat]
    field_simp
  have hpow : (((2 * π : ℝ) : ℂ) * w⁻¹) ^ (1 / 2 : ℂ) =
      ((2 * π : ℝ) : ℂ) ^ (1 / 2 : ℂ) * (w⁻¹) ^ (1 / 2 : ℂ) := by
    have h2pi_ne : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
    have hmul_ne : ((2 * π : ℝ) : ℂ) * w⁻¹ ≠ 0 := mul_ne_zero h2pi_ne (inv_ne_zero hw_ne)
    rw [Complex.cpow_def_of_ne_zero hmul_ne, Complex.cpow_def_of_ne_zero h2pi_ne,
      Complex.cpow_def_of_ne_zero (inv_ne_zero hw_ne),
      Complex.log_ofReal_mul (by positivity : (0 : ℝ) < 2 * π) (inv_ne_zero hw_ne),
      add_mul, Complex.exp_add, Complex.ofReal_log (by positivity)]
  rw [h0, hpb, hpow, Complex.inv_cpow w (1 / 2 : ℂ) hw_arg, Complex.cpow_neg w (1 / 2 : ℂ)]
  simp

/-- Integration-by-parts recurrence `d_{p+2}(c₁) = ((p + 1) / (1 - 2 i c₁)) * d_p(c₁)`. -/
theorem gaussianMoment_add_two (p : ℕ) (c₁ : ℝ) :
    gaussianMoment (p + 2) c₁ =
      ((p + 1 : ℂ) / (1 - 2 * Complex.I * (c₁ : ℂ))) * gaussianMoment p c₁ := by
  let w : ℂ := 1 - 2 * Complex.I * (c₁ : ℂ)
  let b : ℂ := w / 2
  have hb_re : 0 < b.re := c1_sub_half_re_pos c₁
  have hw_re : 0 < w.re := by simp [w]
  have hw_ne : w ≠ 0 := by intro h; rw [h] at hw_re; simp at hw_re
  let f : ℝ → ℂ := fun z ↦ (z : ℂ) ^ (p + 1) * Complex.exp (-b * (z : ℂ) ^ 2)
  let f' : ℝ → ℂ := fun z ↦
    ((p + 1 : ℂ) * (z : ℂ) ^ p - w * (z : ℂ) ^ (p + 2)) * Complex.exp (-b * (z : ℂ) ^ 2)
  have hderiv : ∀ z : ℝ, HasDerivAt f (f' z) z := by
    intro z
    have hz : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) (1 : ℂ) z := Complex.ofRealCLM.hasDerivAt
    have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (p + 1))
        ((p + 1 : ℂ) * (z : ℂ) ^ p * 1) z := by
      simpa using hz.fun_pow (p + 1)
    have h2 : HasDerivAt (fun x : ℝ ↦ Complex.exp (-b * (x : ℂ) ^ 2))
        ((-2 * b * (z : ℂ)) * Complex.exp (-b * (z : ℂ) ^ 2)) z := by
      have hsq : HasDerivAt (fun x : ℝ ↦ -b * (x : ℂ) ^ 2) (-2 * b * (z : ℂ)) z := by
        convert (hz.fun_pow 2).const_mul (-b) using 1
        simp
        ring
      simpa [mul_comm] using hsq.cexp
    convert h1.mul h2 using 1
    simp only [f']
    have h2bw : 2 * b = w := by dsimp only [b]; ring
    rw [← h2bw]
    ring
  have hf : Integrable f := integrable_zpow_mul_cexp_gaussian (p + 1) hb_re
  have hf' : Integrable f' := by
    have hEq : f' = fun z : ℝ ↦
        (p + 1 : ℂ) • ((z : ℂ) ^ p * Complex.exp (-b * (z : ℂ) ^ 2)) -
          w • ((z : ℂ) ^ (p + 2) * Complex.exp (-b * (z : ℂ) ^ 2)) := by
      ext z
      simp only [f', smul_eq_mul]
      ring
    rw [hEq]
    exact ((integrable_zpow_mul_cexp_gaussian p hb_re).smul (p + 1 : ℂ)).sub
      ((integrable_zpow_mul_cexp_gaussian (p + 2) hb_re).smul w)
  have hint0 : ∫ z : ℝ, f' z = 0 := integral_eq_zero_of_hasDerivAt_of_integrable hderiv hf' hf
  have hint_split : ∫ z : ℝ, f' z =
      (p + 1 : ℂ) * gaussianMoment p c₁ - w * gaussianMoment (p + 2) c₁ := by
    have hA : Integrable (fun z : ℝ ↦
        (p + 1 : ℂ) * ((z : ℂ) ^ p * Complex.exp (-b * (z : ℂ) ^ 2))) :=
      (integrable_zpow_mul_cexp_gaussian p hb_re).const_mul _
    have hB : Integrable (fun z : ℝ ↦
        w * ((z : ℂ) ^ (p + 2) * Complex.exp (-b * (z : ℂ) ^ 2))) :=
      (integrable_zpow_mul_cexp_gaussian (p + 2) hb_re).const_mul _
    have hEq : f' = fun z : ℝ ↦
        (p + 1 : ℂ) * ((z : ℂ) ^ p * Complex.exp (-b * (z : ℂ) ^ 2)) -
          w * ((z : ℂ) ^ (p + 2) * Complex.exp (-b * (z : ℂ) ^ 2)) := by
      ext z; simp only [f']; ring
    rw [hEq, integral_sub hA hB, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul]
    simp only [gaussianMoment_def, exp_c1_eq_neg_mul, b, w]
  rw [hint0] at hint_split
  have heq : w * gaussianMoment (p + 2) c₁ = (p + 1 : ℂ) * gaussianMoment p c₁ := by
    linear_combination hint_split
  calc gaussianMoment (p + 2) c₁
      = w⁻¹ * (w * gaussianMoment (p + 2) c₁) := by rw [inv_mul_cancel_left₀ hw_ne]
    _ = w⁻¹ * ((p + 1 : ℂ) * gaussianMoment p c₁) := by rw [heq]
    _ = ((p + 1 : ℂ) / w) * gaussianMoment p c₁ := by ring

/-- Explicit formula for even-order Gaussian moments (`\label{d_p}`):
`d_{2k}(c₁) = (2k - 1)‼ * (2π)^{1/2} * (1 - 2 i c₁)^{-(2k + 1)/2}`. -/
theorem gaussianMoment_even (k : ℕ) (c₁ : ℝ) :
    gaussianMoment (2 * k) c₁ =
      ((2 * k - 1 : ℕ)‼ : ℂ) * (2 * π : ℂ) ^ (1 / 2 : ℂ) *
        (1 - 2 * Complex.I * (c₁ : ℂ)) ^ (-(((2 * k + 1 : ℕ) : ℂ) / 2)) := by
  let w : ℂ := 1 - 2 * Complex.I * (c₁ : ℂ)
  have hw_re : 0 < w.re := by simp [w]
  have hw_ne : w ≠ 0 := by intro h; rw [h] at hw_re; simp at hw_re
  induction k with
  | zero =>
    simpa [w] using gaussianMoment_zero c₁
  | succ k ih =>
    have h2k : 2 * (k + 1) = 2 * k + 2 := by ring
    rw [h2k, gaussianMoment_add_two (2 * k) c₁, ih]
    have hsub : 2 * k + 2 - 1 = 2 * k + 1 := by omega
    rw [hsub, Nat.doubleFactorial_add_one (2 * k)]
    have hexp : -(((2 * k + 2 + 1 : ℕ) : ℂ) / 2) =
        (-1 : ℂ) + (-(((2 * k + 1 : ℕ) : ℂ) / 2)) := by
      push_cast; ring
    rw [show (1 - 2 * Complex.I * (c₁ : ℂ)) = w from rfl, hexp, Complex.cpow_add _ _ hw_ne,
      Complex.cpow_neg_one]
    push_cast
    ring

/-- Uniform bound on even Gaussian moments `d_{2k}(c₁)`, independent of `c₁`. -/
theorem norm_gaussianMoment_even_le (k : ℕ) (c₁ : ℝ) :
    ‖gaussianMoment (2 * k) c₁‖ ≤ ((2 * k - 1 : ℕ)‼ : ℝ) * √(2 * π) := by
  rw [gaussianMoment_even]
  let w : ℂ := 1 - 2 * Complex.I * (c₁ : ℂ)
  have hw_ge : 1 ≤ ‖w‖ := by
    have hre : (1 : ℝ) = w.re := by simp [w]
    exact hre ▸ Complex.re_le_norm w
  have hnorm_2pi : ‖(2 * π : ℂ) ^ (1 / 2 : ℂ)‖ = √(2 * π) := by
    have h := Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0 : ℝ) < 2 * π) (1 / 2 : ℂ)
    have hr : ((1 / 2 : ℂ)).re = (1 / 2 : ℝ) := by norm_num
    rw [hr, ← Real.sqrt_eq_rpow] at h
    simpa using h
  have hnorm_w : ‖w ^ (-(((2 * k + 1 : ℕ) : ℂ) / 2))‖ ≤ 1 := by
    have hexp : (-(((2 * k + 1 : ℕ) : ℂ) / 2)) =
        ((-(((2 * k + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hexp, Complex.norm_cpow_real]
    exact Real.rpow_le_one_of_one_le_of_nonpos hw_ge (neg_nonpos.2 (by positivity))
  rw [norm_mul, norm_mul, Complex.norm_natCast, hnorm_2pi]
  calc ((2 * k - 1 : ℕ)‼ : ℝ) * √(2 * π) * ‖w ^ (-(((2 * k + 1 : ℕ) : ℂ) / 2))‖
      ≤ ((2 * k - 1 : ℕ)‼ : ℝ) * √(2 * π) * 1 := by gcongr
    _ = ((2 * k - 1 : ℕ)‼ : ℝ) * √(2 * π) := mul_one _

/-- Uniform bound on `d_p(c₁)` for every order `p : ℕ`, independent of `c₁`. -/
theorem norm_gaussianMoment_le (p : ℕ) (c₁ : ℝ) :
    ‖gaussianMoment p c₁‖ ≤ ((p - 1 : ℕ)‼ : ℝ) * √(2 * π) := by
  rcases Nat.even_or_odd p with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2k : k + k = 2 * k := by ring
    rw [h2k]
    exact norm_gaussianMoment_even_le k c₁
  · rw [gaussianMoment_odd, norm_zero]
    positivity

/-- Tail integral decay for Gaussian-weighted polynomial bounds:
`∫_{|z| ≥ R} |z|^m exp(-a z^2) dz ≤ exp(-a R^2 / 2) * ∫ |z|^m exp(-(a/2) z^2) dz`. -/
theorem setIntegral_abs_pow_mul_exp_neg_sq_ge_le (m : ℕ) {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R) :
    ∫ z in {z : ℝ | R ≤ |z|}, |z| ^ m * Real.exp (-a * z ^ 2) ≤
      Real.exp (-a * R ^ 2 / 2) * ∫ z : ℝ, |z| ^ m * Real.exp (-(a / 2) * z ^ 2) := by
  let g : ℝ → ℝ := fun z ↦
    Real.exp (-a * R ^ 2 / 2) * (|z| ^ m * Real.exp (-(a / 2) * z ^ 2))
  have hg_int : Integrable g :=
    (integrable_abs_pow_mul_exp_neg_sq m (by positivity : 0 < a / 2)).const_mul _
  have hf_int : Integrable (fun z : ℝ ↦ |z| ^ m * Real.exp (-a * z ^ 2)) :=
    integrable_abs_pow_mul_exp_neg_sq m ha
  have hmono : ∫ z in {z : ℝ | R ≤ |z|}, |z| ^ m * Real.exp (-a * z ^ 2) ≤
      ∫ z in {z : ℝ | R ≤ |z|}, g z := by
    refine setIntegral_mono_on hf_int.integrableOn hg_int.integrableOn
      (measurableSet_le measurable_const continuous_abs.measurable) fun z hz ↦ ?_
    have hzR : R ^ 2 ≤ z ^ 2 := by
      have : R ^ 2 ≤ |z| ^ 2 := pow_le_pow_left₀ hR hz 2
      simpa [sq_abs] using this
    have hexp : Real.exp (-a * z ^ 2) ≤
        Real.exp (-a * R ^ 2 / 2) * Real.exp (-(a / 2) * z ^ 2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hmul := mul_le_mul_of_nonneg_left hexp (pow_nonneg (abs_nonneg z) m)
    linarith [hmul]
  have hnonneg : ∀ z : ℝ, 0 ≤ g z := fun z ↦ by positivity
  have hsub : ∫ z in {z : ℝ | R ≤ |z|}, g z ≤ ∫ z : ℝ, g z :=
    setIntegral_le_integral hg_int (Eventually.of_forall hnonneg)
  calc ∫ z in {z : ℝ | R ≤ |z|}, |z| ^ m * Real.exp (-a * z ^ 2)
      ≤ ∫ z in {z : ℝ | R ≤ |z|}, g z := hmono
    _ ≤ ∫ z : ℝ, g z := hsub
    _ = Real.exp (-a * R ^ 2 / 2) * ∫ z : ℝ, |z| ^ m * Real.exp (-(a / 2) * z ^ 2) :=
        MeasureTheory.integral_const_mul _ _

/-- Polynomial upper bound `exp(-a R^2) ≤ N! / (a^N R^{2N})` for `a > 0`, `R > 0`. -/
theorem real_exp_neg_mul_sq_le_pow_inv (N : ℕ) {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    Real.exp (-a * R ^ 2) ≤ (N ! : ℝ) / (a ^ N * R ^ (2 * N)) := by
  have hx : 0 < a * R ^ 2 := by positivity
  have hle : (a * R ^ 2) ^ N / (N ! : ℝ) ≤ Real.exp (a * R ^ 2) :=
    Real.pow_div_factorial_le_exp (a * R ^ 2) hx.le N
  have hpow : (a * R ^ 2) ^ N = a ^ N * R ^ (2 * N) := by
    rw [mul_pow, ← pow_mul]
  rw [hpow] at hle
  rw [show -a * R ^ 2 = -(a * R ^ 2) by ring, Real.exp_neg]
  have hpos : 0 < a ^ N * R ^ (2 * N) := by positivity
  have hfac : (0 : ℝ) < (N ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  calc (Real.exp (a * R ^ 2))⁻¹
      ≤ ((a ^ N * R ^ (2 * N)) / (N ! : ℝ))⁻¹ :=
        inv_anti₀ (div_pos hpos hfac) hle
    _ = (N ! : ℝ) / (a ^ N * R ^ (2 * N)) := inv_div _ _

end GaussianMoments

end Papers.arxiv_0908_3416
