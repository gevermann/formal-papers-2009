module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Motamed, Olof Runborg, "Taylor
   Expansion and Discretization Errors in Gaussian Beam Superposition", arXiv:0908.3416v2,
   https://arxiv.org/abs/0908.3416. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_0908_3416.Prelims
public import Papers.arxiv_0908_3416.Setup
public import Papers.arxiv_0908_3416.TaylorBounds
public import Papers.arxiv_0908_3416.TaylorDefs
public import Papers.arxiv_0908_3416.TaylorResiduals

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Leading-Order Taylor Integral Reduction (`est1`)

Formalization of the truncated change-of-variables reduction (`\label{OR:eq:est1}`) in
Section 4.1 of Motamed and Runborg (2010), plus shared helper bounds used in the whole-line
extension and asymptotic analysis.

## Main declarations

* `Papers.«arxiv-0908.3416».beamWidth_le_eta_max`: uniform upper bound
  `η(x) ≤ (c₂ c₀φ)^{-1/2}` when `ω ≥ c₂ > 0` and `c₀φ ≤ Im φ_{xx}(x, m(x))`.
* `Papers.«arxiv-0908.3416».est1`: leading-order reduction of `barTaylorError` on the cutoff
  domain `|z| ≤ α / η(x)` via `s = m(x + η z)` and the residual estimates of `aux_k0`.

## Source correspondence

* `gb_arXiv2.tex` (`arXiv:0908.3416v2`, §4.1, Eq. (33)): `est1`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_0908_3416

open Filter MeasureTheory Set Real Complex
open scoped Nat Real Topology

/-- Uniform upper bound `beamWidth ϕ m ω x ≤ (c₂ * c₀φ) ^ (-(1/2))` from `c₂ ≤ ω` and
`c₀φ ≤ imPhiXX ϕ m x`. -/
theorem beamWidth_le_eta_max {ϕ : ℝ × ℝ → ℂ} {m : ℝ → ℝ} {c₂ c₀φ ω x : ℝ}
    (hc2 : 0 < c₂) (hc0 : 0 < c₀φ) (hω : c₂ ≤ ω) (him : c₀φ ≤ imPhiXX ϕ m x) :
    beamWidth ϕ m ω x ≤ (c₂ * c₀φ) ^ (-(1 / 2 : ℝ)) := by
  rw [beamWidth_def]
  have hlo : c₂ * c₀φ ≤ ω * imPhiXX ϕ m x :=
    mul_le_mul hω him hc0.le (hc2.le.trans hω)
  calc (Real.sqrt (ω * imPhiXX ϕ m x))⁻¹
      ≤ (Real.sqrt (c₂ * c₀φ))⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hc2 hc0)) (Real.sqrt_le_sqrt hlo)
    _ = (c₂ * c₀φ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (mul_nonneg hc2.le hc0.le)]

/-- Constant `1 + k! / (1/28)^k` absorbing `|z|^k` into `exp (z^2 / 28)`. -/
def absK28 (k : ℕ) : ℝ := 1 + (k ! : ℝ) / (1 / 28 : ℝ) ^ k

/-- Non-negativity of `absK28`. -/
theorem absK28_nonneg (k : ℕ) : 0 ≤ absK28 k := by
  dsimp only [absK28]; positivity

/-- Polynomial absorption `|z|^k ≤ absK28 k * exp ((1/28) z^2)`. -/
theorem abs_pow_le_absK28 (k : ℕ) (z : ℝ) :
    |z| ^ k ≤ absK28 k * Real.exp ((1 / 28 : ℝ) * z ^ 2) := by
  simpa [absK28] using abs_pow_le_mul_exp_sq k (by norm_num : (0 : ℝ) < 1 / 28) z

/-- Continuity of finite sums of continuous functions indexed by `Finset.range N`. -/
theorem continuous_range_sum {E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [ContinuousAdd E] (N : ℕ) (f : ℕ → ℝ → E) (hf : ∀ j < N, Continuous (f j)) :
    Continuous (fun x ↦ ∑ j ∈ Finset.range N, f j x) := by
  induction N with
  | zero => simpa using continuous_const
  | succ N ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)).add (hf N (Nat.lt_succ_self N))

/-- Continuity of `s ↦ ATildeTerm Ak X qa x s` under `ContDiff` regularity. -/
theorem continuous_ATildeTerm {Ak : ℝ × ℝ → ℂ} {X : ℝ → ℝ} {n qa : ℕ}
    (hAk_cd : ContDiff ℝ (n : ℕ) Ak) (hqa : qa ≤ n) (hX : Continuous X) (x : ℝ) :
    Continuous (fun s ↦ ATildeTerm Ak X qa x s) := by
  simp_rw [ATildeTerm_def]
  refine continuous_range_sum (qa + 1) _ fun j hj ↦ ?_
  have hj_le : j + 0 ≤ n := by omega
  have hcd := (contDiff_iteratedDeriv_fst_slice hAk_cd hj_le).continuous
  exact (hcd.comp (hX.prodMk continuous_id)).mul
    (((Complex.continuous_ofReal.comp (continuous_const.sub hX)).pow j).div_const _)

/-- Continuity of `s ↦ phiTilde ϕ X q x s` under `ContDiff` regularity. -/
theorem continuous_phiTilde {ϕ : ℝ × ℝ → ℂ} {X : ℝ → ℝ} {n q : ℕ}
    (hϕ_cd : ContDiff ℝ (n : ℕ) ϕ) (hq : q + 2 ≤ n) (hX : Continuous X) (x : ℝ) :
    Continuous (fun s ↦ phiTilde ϕ X q x s) := by
  simp_rw [phiTilde_def]
  refine continuous_range_sum (q + 3) _ fun j hj ↦ ?_
  have hj_le : j + 0 ≤ n := by omega
  have hcd := (contDiff_iteratedDeriv_fst_slice hϕ_cd hj_le).continuous
  exact (hcd.comp (hX.prodMk continuous_id)).mul
    (((Complex.continuous_ofReal.comp (continuous_const.sub hX)).pow j).div_const _)

section Est1

private lemma contDiff_deriv_of_succ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {k : ℕ} (hf : ContDiff ℝ (k + 1 : ℕ) f) :
    ContDiff ℝ (k : ℕ) (deriv f) := by
  have hf' : ContDiff ℝ ((k : WithTop ℕ∞) + 1) f := by exact_mod_cast hf
  exact hf'.deriv'

private lemma exp_add_le_neg14 {a b z : ℝ} (h : a + b ≤ -(1 / 14 : ℝ)) :
    Real.exp (a * z ^ 2) * Real.exp (b * z ^ 2) ≤ Real.exp (-(1 / 14 : ℝ) * z ^ 2) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg z)

private lemma exp_add3_le_neg14 {a b c z : ℝ} (h : a + b + c ≤ -(1 / 14 : ℝ)) :
    Real.exp (a * z ^ 2) * Real.exp (b * z ^ 2) * Real.exp (c * z ^ 2) ≤
      Real.exp (-(1 / 14 : ℝ) * z ^ 2) := by
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  rw [← add_mul, ← add_mul]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg z)

private lemma norm_prod3_sub_prod3_le {a₁ a₂ a₃ b₁ b₂ b₃ : ℂ} :
    ‖a₁ * a₂ * a₃ - b₁ * b₂ * b₃‖ ≤
      ‖a₁ - b₁‖ * ‖a₂‖ * ‖a₃‖ + ‖b₁‖ * ‖a₂ - b₂‖ * ‖a₃‖ +
        ‖b₁‖ * ‖b₂‖ * ‖a₃ - b₃‖ := by
  have heq : a₁ * a₂ * a₃ - b₁ * b₂ * b₃ =
      (a₁ - b₁) * a₂ * a₃ + b₁ * (a₂ - b₂) * a₃ + b₁ * b₂ * (a₃ - b₃) := by ring
  rw [heq]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · simp
  · simp
  · simp

private lemma norm_prod4_sub_prod4_le {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℂ} :
    ‖a₁ * a₂ * a₃ * a₄ - b₁ * b₂ * b₃ * b₄‖ ≤
      ‖a₁ - b₁‖ * ‖a₂‖ * ‖a₃‖ * ‖a₄‖ + ‖b₁‖ * ‖a₂ - b₂‖ * ‖a₃‖ * ‖a₄‖ +
        ‖b₁‖ * ‖b₂‖ * ‖a₃ - b₃‖ * ‖a₄‖ + ‖b₁‖ * ‖b₂‖ * ‖b₃‖ * ‖a₄ - b₄‖ := by
  have heq : a₁ * a₂ * a₃ * a₄ - b₁ * b₂ * b₃ * b₄ =
      (a₁ - b₁) * a₂ * a₃ * a₄ + b₁ * (a₂ - b₂) * a₃ * a₄ +
        b₁ * b₂ * (a₃ - b₃) * a₄ + b₁ * b₂ * b₃ * (a₄ - b₄) := by ring
  rw [heq]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
  · simp
  · simp
  · simp
  · simp

private lemma abs_cutoff_sub_one_le {α Mcut : ℝ} {cutoff : ℝ → ℝ}
    (hA5 : AssumpA5 α cutoff) (hcut : ∀ t : ℝ, |cutoff t| ≤ Mcut) (hMcut : 0 ≤ Mcut) (t : ℝ) :
    |cutoff t - 1| ≤ (Mcut + 1) * (4 / α ^ 2) * t ^ 2 := by
  have hα : 0 < α := hA5.1
  by_cases ht : |t| ≤ α / 2
  · rw [hA5.2.2.1 t ht, sub_self, abs_zero]
    positivity
  · have hlt : α / 2 < |t| := not_le.mp ht
    have hsq : α ^ 2 / 4 < t ^ 2 := by
      have h1 : (α / 2) ^ 2 < |t| ^ 2 := pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
      rw [sq_abs] at h1
      linarith
    have hone : 1 ≤ (4 / α ^ 2) * t ^ 2 := by
      have hα2 : 0 < α ^ 2 := sq_pos_of_pos hα
      rw [mul_comm, mul_div_assoc', one_le_div hα2]
      linarith
    calc |cutoff t - 1| ≤ |cutoff t| + |1| := abs_sub _ _
      _ ≤ Mcut + 1 := add_le_add (hcut t) (by norm_num)
      _ ≤ (Mcut + 1) * ((4 / α ^ 2) * t ^ 2) := le_mul_of_one_le_right (by positivity) hone
      _ = (Mcut + 1) * (4 / α ^ 2) * t ^ 2 := by ring

private lemma abs_deriv_m_sub_mApprox_le {ϕ : ℝ × ℝ → ℂ} {m : ℝ → ℝ}
    (hm_cd : ContDiff ℝ (3 : ℕ) m) {Mm3 : ℝ} (hBm3 : ∀ t : ℝ, |iteratedDeriv 3 m t| ≤ Mm3)
    (ω x z : ℝ) :
    let η : ℝ := beamWidth ϕ m ω x
    |deriv m (x + η * z) - mApprox ϕ m ω x z| ≤ (Mm3 / 2) * η ^ 2 * z ^ 2 := by
  intro η
  have hm'_cd : ContDiff ℝ (2 : ℕ) (deriv m) := contDiff_deriv_of_succ hm_cd
  have hrem := norm_sub_taylorWithinEval_le (f := deriv m) (n := 1) (M := Mm3)
    (x₀ := x) (x := x + η * z) (fun t _ ↦ hm'_cd.contDiffAt) fun t _ ↦ by
      rw [Real.norm_eq_abs, ← iteratedDeriv_succ' (n := 2)]
      exact hBm3 t
  rw [taylorWithinEval_univ_eq_sum] at hrem
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_sub_cancel_left,
    pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, mul_one,
    one_mul, smul_eq_mul, iteratedDeriv_zero, iteratedDeriv_one, Real.norm_eq_abs] at hrem
  have hmapp : deriv m x + (η * z) * deriv (deriv m) x = mApprox ϕ m ω x z := by
    rw [mApprox_def]
  rw [hmapp] at hrem
  have hfac : ((1 + 1 : ℕ)! : ℝ) = 2 := by norm_num
  rw [hfac, show |η * z| ^ (1 + 1) = η ^ 2 * z ^ 2 by rw [sq_abs]; ring] at hrem
  exact hrem.trans_eq (by ring)

private lemma norm_Ak_sub_AApprox_le {Ak ϕ : ℝ × ℝ → ℂ} {m : ℝ → ℝ}
    (hAk_cd : ContDiff ℝ (2 : ℕ) Ak) (hm_cd : ContDiff ℝ (2 : ℕ) m)
    {MAd2 : ℝ} (hBAd2 : ∀ x t : ℝ, ‖iteratedDeriv 2 (fun u ↦ Ak (x, m (x + u))) t‖ ≤ MAd2)
    (ω x z : ℝ) :
    let η : ℝ := beamWidth ϕ m ω x
    ‖Ak (x, m (x + η * z)) - AApprox Ak ϕ m ω x z‖ ≤ (MAd2 / 2) * η ^ 2 * z ^ 2 := by
  intro η
  let f : ℝ → ℂ := fun t ↦ Ak (x, m (x + t))
  have hf_cd : ContDiff ℝ (2 : ℕ) f :=
    hAk_cd.comp (contDiff_const.prodMk (hm_cd.comp (contDiff_const.add contDiff_id)))
  have hrem := norm_sub_taylorWithinEval_le (f := f) (n := 1) (M := MAd2)
    (x₀ := 0) (x := η * z) (fun t _ ↦ hf_cd.contDiffAt) fun t _ ↦ hBAd2 x t
  rw [taylorWithinEval_univ_eq_sum] at hrem
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, sub_zero, pow_zero,
    pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, mul_one, one_mul,
    Complex.real_smul, iteratedDeriv_zero, iteratedDeriv_one] at hrem
  have hb1 : deriv f 0 = bTilde Ak m 1 x := by
    rw [bTilde_def, iteratedDeriv_one]
    simp [f]
  have happ : ((1 : ℝ) : ℂ) * f 0 + ((η * z : ℝ) : ℂ) * deriv f 0 = AApprox Ak ϕ m ω x z := by
    rw [AApprox_def, hb1]
    simp only [f, add_zero, Complex.ofReal_one, one_mul, Complex.ofReal_mul]
    ring
  rw [happ] at hrem
  have hfac : ((1 + 1 : ℕ)! : ℝ) = 2 := by norm_num
  rw [hfac, show |η * z| ^ (1 + 1) = η ^ 2 * z ^ 2 by rw [sq_abs]; ring] at hrem
  exact hrem.trans_eq (by ring)

private lemma est1_integrand1_bound
    {qa : ℕ} {η z Mcut K_cut K_m Caux Cphi Mm1 M_C cDA_abs absK2 absKqa3 : ℝ}
    {cut DA expPhi dm DApp CApp m_app : ℂ}
    (hη : 0 < η) (hMcut : 0 ≤ Mcut) (hK_cut : 0 ≤ K_cut) (hK_m : 0 ≤ K_m)
    (hCaux : 0 ≤ Caux) (hCphi : 0 ≤ Cphi) (hMm1 : 0 ≤ Mm1) (hM_C : 0 ≤ M_C)
    (hcDA : 0 ≤ cDA_abs) (habs2 : 0 ≤ absK2) (habsqa3 : 0 ≤ absKqa3)
    (hcut_norm : ‖cut‖ ≤ Mcut)
    (hcut_diff : ‖cut - 1‖ ≤ K_cut * η ^ 2 * z ^ 2)
    (hdm_norm : ‖dm‖ ≤ Mm1)
    (hdm_diff : ‖dm - m_app‖ ≤ K_m * η ^ 2 * z ^ 2)
    (hDA_diff : ‖DA - (η : ℂ) ^ (qa + 1) * DApp‖ ≤ η ^ (qa + 3) * Caux * |z| ^ (qa + 3))
    (hDApp_bd : ‖DApp‖ ≤ cDA_abs * Real.exp ((1 / 28 : ℝ) * z ^ 2))
    (hexp_diff : ‖expPhi - CApp‖ ≤ Caux * η ^ 2 * Real.exp (-z ^ 2 / 4))
    (hexp_bd : ‖expPhi‖ ≤ Cphi * Real.exp (-z ^ 2 / 4))
    (hCApp_bd : ‖CApp‖ ≤ M_C * Real.exp (-z ^ 2 / 2 + (1 / 28 : ℝ) * z ^ 2))
    (hz2 : z ^ 2 ≤ absK2 * Real.exp ((1 / 28 : ℝ) * z ^ 2))
    (hzqa3 : |z| ^ (qa + 3) ≤ absKqa3 * Real.exp ((1 / 28 : ℝ) * z ^ 2)) :
    ‖(cut * DA) * expPhi * dm - ((η : ℂ) ^ (qa + 1) * DApp) * CApp * m_app‖ ≤
      ((Mcut * Caux * absKqa3 + K_cut * cDA_abs * absK2) * Cphi * Mm1 +
        cDA_abs * Caux * Mm1 + cDA_abs * M_C * K_m * absK2) *
        η ^ (qa + 3) * Real.exp (-(1 / 14 : ℝ) * z ^ 2) := by
  have ha1_diff : ‖cut * DA - (η : ℂ) ^ (qa + 1) * DApp‖ ≤
      (Mcut * Caux * absKqa3 + K_cut * cDA_abs * absK2) * η ^ (qa + 3) *
        Real.exp ((1 / 14 : ℝ) * z ^ 2) := by
    have hsplit : cut * DA - (η : ℂ) ^ (qa + 1) * DApp =
        cut * (DA - (η : ℂ) ^ (qa + 1) * DApp) +
          (cut - 1) * ((η : ℂ) ^ (qa + 1) * DApp) := by ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
    have hexp1 : Real.exp ((1 / 28 : ℝ) * z ^ 2) ≤ Real.exp ((1 / 14 : ℝ) * z ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg z])
    have hexp2 : Real.exp ((1 / 28 : ℝ) * z ^ 2) * Real.exp ((1 / 28 : ℝ) * z ^ 2) =
        Real.exp ((1 / 14 : ℝ) * z ^ 2) := by rw [← Real.exp_add]; congr 1; ring
    have ht1 : ‖cut‖ * ‖DA - (η : ℂ) ^ (qa + 1) * DApp‖ ≤
        Mcut * Caux * absKqa3 * η ^ (qa + 3) * Real.exp ((1 / 14 : ℝ) * z ^ 2) := by
      calc ‖cut‖ * ‖DA - (η : ℂ) ^ (qa + 1) * DApp‖
          ≤ Mcut * (η ^ (qa + 3) * Caux * |z| ^ (qa + 3)) :=
            mul_le_mul hcut_norm hDA_diff (norm_nonneg _) hMcut
        _ ≤ Mcut * (η ^ (qa + 3) * Caux * (absKqa3 * Real.exp ((1 / 28 : ℝ) * z ^ 2))) := by
            gcongr
        _ ≤ Mcut * (η ^ (qa + 3) * Caux * (absKqa3 * Real.exp ((1 / 14 : ℝ) * z ^ 2))) := by
            gcongr
        _ = Mcut * Caux * absKqa3 * η ^ (qa + 3) * Real.exp ((1 / 14 : ℝ) * z ^ 2) := by ring
    have ht2 : ‖cut - 1‖ * (η ^ (qa + 1) * ‖DApp‖) ≤
        K_cut * cDA_abs * absK2 * η ^ (qa + 3) * Real.exp ((1 / 14 : ℝ) * z ^ 2) := by
      calc ‖cut - 1‖ * (η ^ (qa + 1) * ‖DApp‖)
          ≤ (K_cut * η ^ 2 * z ^ 2) *
              (η ^ (qa + 1) * (cDA_abs * Real.exp ((1 / 28 : ℝ) * z ^ 2))) := by gcongr
        _ = K_cut * cDA_abs * z ^ 2 * η ^ (qa + 3) * Real.exp ((1 / 28 : ℝ) * z ^ 2) := by ring
        _ ≤ K_cut * cDA_abs * (absK2 * Real.exp ((1 / 28 : ℝ) * z ^ 2)) * η ^ (qa + 3) *
              Real.exp ((1 / 28 : ℝ) * z ^ 2) := by gcongr
        _ = K_cut * cDA_abs * absK2 * η ^ (qa + 3) *
              (Real.exp ((1 / 28 : ℝ) * z ^ 2) * Real.exp ((1 / 28 : ℝ) * z ^ 2)) := by ring
        _ = K_cut * cDA_abs * absK2 * η ^ (qa + 3) * Real.exp ((1 / 14 : ℝ) * z ^ 2) := by
            rw [hexp2]
    exact (add_le_add ht1 ht2).trans_eq (by ring)
  have hb1_bd : ‖(η : ℂ) ^ (qa + 1) * DApp‖ ≤
      cDA_abs * η ^ (qa + 1) * Real.exp ((1 / 28 : ℝ) * z ^ 2) := by
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
    calc η ^ (qa + 1) * ‖DApp‖
        ≤ η ^ (qa + 1) * (cDA_abs * Real.exp ((1 / 28 : ℝ) * z ^ 2)) := by gcongr
      _ = cDA_abs * η ^ (qa + 1) * Real.exp ((1 / 28 : ℝ) * z ^ 2) := by ring
  have hterm1 : ‖cut * DA - (η : ℂ) ^ (qa + 1) * DApp‖ * ‖expPhi‖ * ‖dm‖ ≤
      (Mcut * Caux * absKqa3 + K_cut * cDA_abs * absK2) * Cphi * Mm1 *
        η ^ (qa + 3) * Real.exp (-(1 / 14 : ℝ) * z ^ 2) := by
    have hexp_le : Real.exp ((1 / 14 : ℝ) * z ^ 2) * Real.exp (-z ^ 2 / 4) ≤
        Real.exp (-(1 / 14 : ℝ) * z ^ 2) := by
      rw [show -z ^ 2 / 4 = (-(1 / 4 : ℝ)) * z ^ 2 by ring]
      exact exp_add_le_neg14 (by norm_num)
    calc ‖cut * DA - (η : ℂ) ^ (qa + 1) * DApp‖ * ‖expPhi‖ * ‖dm‖
        ≤ ((Mcut * Caux * absKqa3 + K_cut * cDA_abs * absK2) * η ^ (qa + 3) *
            Real.exp ((1 / 14 : ℝ) * z ^ 2)) * (Cphi * Real.exp (-z ^ 2 / 4)) * Mm1 := by gcongr
      _ = (Mcut * Caux * absKqa3 + K_cut * cDA_abs * absK2) * Cphi * Mm1 *
            η ^ (qa + 3) * (Real.exp ((1 / 14 : ℝ) * z ^ 2) * Real.exp (-z ^ 2 / 4)) := by ring
      _ ≤ (Mcut * Caux * absKqa3 + K_cut * cDA_abs * absK2) * Cphi * Mm1 *
            η ^ (qa + 3) * Real.exp (-(1 / 14 : ℝ) * z ^ 2) := by gcongr
  have hterm2 : ‖(η : ℂ) ^ (qa + 1) * DApp‖ * ‖expPhi - CApp‖ * ‖dm‖ ≤
      cDA_abs * Caux * Mm1 * η ^ (qa + 3) * Real.exp (-(1 / 14 : ℝ) * z ^ 2) := by
    have hexp_le : Real.exp ((1 / 28 : ℝ) * z ^ 2) * Real.exp (-z ^ 2 / 4) ≤
        Real.exp (-(1 / 14 : ℝ) * z ^ 2) := by
      rw [show -z ^ 2 / 4 = (-(1 / 4 : ℝ)) * z ^ 2 by ring]
      exact exp_add_le_neg14 (by norm_num)
    calc ‖(η : ℂ) ^ (qa + 1) * DApp‖ * ‖expPhi - CApp‖ * ‖dm‖
        ≤ (cDA_abs * η ^ (qa + 1) * Real.exp ((1 / 28 : ℝ) * z ^ 2)) *
            (Caux * η ^ 2 * Real.exp (-z ^ 2 / 4)) * Mm1 := by gcongr
      _ = cDA_abs * Caux * Mm1 * η ^ (qa + 3) *
            (Real.exp ((1 / 28 : ℝ) * z ^ 2) * Real.exp (-z ^ 2 / 4)) := by ring
      _ ≤ cDA_abs * Caux * Mm1 * η ^ (qa + 3) * Real.exp (-(1 / 14 : ℝ) * z ^ 2) := by gcongr
  have hterm3 : ‖(η : ℂ) ^ (qa + 1) * DApp‖ * ‖CApp‖ * ‖dm - m_app‖ ≤
      cDA_abs * M_C * K_m * absK2 * η ^ (qa + 3) * Real.exp (-(1 / 14 : ℝ) * z ^ 2) := by
    have hexp_le : Real.exp ((1 / 28 : ℝ) * z ^ 2) *
          Real.exp (-z ^ 2 / 2 + (1 / 28 : ℝ) * z ^ 2) * Real.exp ((1 / 28 : ℝ) * z ^ 2) ≤
        Real.exp (-(1 / 14 : ℝ) * z ^ 2) := by
      rw [show -z ^ 2 / 2 + (1 / 28 : ℝ) * z ^ 2 = (-(13 / 28 : ℝ)) * z ^ 2 by ring]
      exact exp_add3_le_neg14 (by norm_num)
    calc ‖(η : ℂ) ^ (qa + 1) * DApp‖ * ‖CApp‖ * ‖dm - m_app‖
        ≤ (cDA_abs * η ^ (qa + 1) * Real.exp ((1 / 28 : ℝ) * z ^ 2)) *
            (M_C * Real.exp (-z ^ 2 / 2 + (1 / 28 : ℝ) * z ^ 2)) * (K_m * η ^ 2 * z ^ 2) := by
          gcongr
      _ ≤ (cDA_abs * η ^ (qa + 1) * Real.exp ((1 / 28 : ℝ) * z ^ 2)) *
            (M_C * Real.exp (-z ^ 2 / 2 + (1 / 28 : ℝ) * z ^ 2)) *
            (K_m * η ^ 2 * (absK2 * Real.exp ((1 / 28 : ℝ) * z ^ 2))) := by gcongr
      _ = cDA_abs * M_C * K_m * absK2 * η ^ (qa + 3) *
            (Real.exp ((1 / 28 : ℝ) * z ^ 2) *
              Real.exp (-z ^ 2 / 2 + (1 / 28 : ℝ) * z ^ 2) *
              Real.exp ((1 / 28 : ℝ) * z ^ 2)) := by ring
      _ ≤ cDA_abs * M_C * K_m * absK2 * η ^ (qa + 3) * Real.exp (-(1 / 14 : ℝ) * z ^ 2) := by
          gcongr
  exact (norm_prod3_sub_prod3_le.trans (add_le_add (add_le_add hterm1 hterm2) hterm3)).trans_eq
    (by ring)

private lemma est1_integrand2_bound
    {q qa : ℕ} (hqa : qa ≤ q)
    {η η_max z Mcut K_cut K_A K_m Caux Cphi Mm1 M_A M_C cB_abs absK2 : ℝ}
    {cut AkVal expB expPhi dm AApp BApp CApp m_app : ℂ}
    (hη : 0 < η) (hη_le : η ≤ η_max)
    (hMcut : 0 ≤ Mcut) (hK_cut : 0 ≤ K_cut) (hK_A : 0 ≤ K_A) (hK_m : 0 ≤ K_m)
    (hCaux : 0 ≤ Caux) (hCphi : 0 ≤ Cphi) (hMm1 : 0 ≤ Mm1)
    (hMA : 0 ≤ M_A) (hMC : 0 ≤ M_C) (hcB : 0 ≤ cB_abs) (habs2 : 0 ≤ absK2)
    (hcut_norm : ‖cut‖ ≤ Mcut)
    (hcut_diff : ‖cut - 1‖ ≤ K_cut * η ^ 2 * z ^ 2)
    (hA_diff : ‖AkVal - AApp‖ ≤ K_A * η ^ 2 * z ^ 2)
    (hAApprox_bd : ‖AApp‖ ≤ M_A)
    (hB_diff : ‖expB - (η : ℂ) ^ (q + 1) * BApp‖ ≤ η ^ (q + 3) * Caux * Real.exp (z ^ 2 / 7))
    (hBApp_bd : ‖BApp‖ ≤ cB_abs * Real.exp ((1 / 28 : ℝ) * z ^ 2))
    (hexp_diff : ‖expPhi - CApp‖ ≤ Caux * η ^ 2 * Real.exp (-z ^ 2 / 4))
    (hexp_bd : ‖expPhi‖ ≤ Cphi * Real.exp (-z ^ 2 / 4))
    (hCApp_bd : ‖CApp‖ ≤ M_C * Real.exp (-z ^ 2 / 2 + (1 / 28 : ℝ) * z ^ 2))
    (hdm_norm : ‖dm‖ ≤ Mm1)
    (hdm_diff : ‖dm - m_app‖ ≤ K_m * η ^ 2 * z ^ 2)
    (hz2 : z ^ 2 ≤ absK2 * Real.exp ((1 / 28 : ℝ) * z ^ 2)) :
    ‖(cut * AkVal) * expB * expPhi * dm - AApp * ((η : ℂ) ^ (q + 1) * BApp) * CApp * m_app‖ ≤
      η_max ^ (q - qa) *
        ((Mcut * K_A + K_cut * M_A) * absK2 * (cB_abs + Caux * η_max ^ 2) * Cphi * Mm1 +
          M_A * Caux * Cphi * Mm1 +
          M_A * cB_abs * Caux * Mm1 +
          M_A * cB_abs * M_C * K_m * absK2) *
        η ^ (qa + 3) * Real.exp (-(1 / 14 : ℝ) * z ^ 2) := by
  have hη_max : 0 ≤ η_max := hη.le.trans hη_le
  have hη_q_le : η ^ (q + 3) ≤ η_max ^ (q - qa) * η ^ (qa + 3) := by
    rw [show q + 3 = (q - qa) + (qa + 3) by omega, pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hη.le hη_le _) (by positivity)
  have ha1_diff : ‖cut * AkVal - AApp‖ ≤
      (Mcut * K_A + K_cut * M_A) * absK2 * η ^ 2 * Real.exp ((1 / 28 : ℝ) * z ^ 2) := by
    have hsplit : cut * AkVal - AApp = cut * (AkVal - AApp) + (cut - 1) * AApp := by ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    calc ‖cut‖ * ‖AkVal - AApp‖ + ‖cut - 1‖ * ‖AApp‖
        ≤ Mcut * (K_A * η ^ 2 * z ^ 2) + (K_cut * η ^ 2 * z ^ 2) * M_A :=
          add_le_add (mul_le_mul hcut_norm hA_diff (norm_nonneg _) hMcut)
            (mul_le_mul hcut_diff hAApprox_bd (norm_nonneg _) (by positivity))
      _ = (Mcut * K_A + K_cut * M_A) * η ^ 2 * z ^ 2 := by ring
      _ ≤ (Mcut * K_A + K_cut * M_A) * η ^ 2 * (absK2 * Real.exp ((1 / 28 : ℝ) * z ^ 2)) := by
          gcongr
      _ = (Mcut * K_A + K_cut * M_A) * absK2 * η ^ 2 * Real.exp ((1 / 28 : ℝ) * z ^ 2) := by ring
  have hb2_bd : ‖(η : ℂ) ^ (q + 1) * BApp‖ ≤
      cB_abs * η ^ (q + 1) * Real.exp ((1 / 28 : ℝ) * z ^ 2) := by
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
    calc η ^ (q + 1) * ‖BApp‖
        ≤ η ^ (q + 1) * (cB_abs * Real.exp ((1 / 28 : ℝ) * z ^ 2)) := by gcongr
      _ = cB_abs * η ^ (q + 1) * Real.exp ((1 / 28 : ℝ) * z ^ 2) := by ring
  have ha2_bd : ‖expB‖ ≤ (cB_abs + Caux * η_max ^ 2) * η ^ (q + 1) * Real.exp (z ^ 2 / 7) := by
    have hsplit : expB = (η : ℂ) ^ (q + 1) * BApp + (expB - (η : ℂ) ^ (q + 1) * BApp) := by ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have hexp_le : Real.exp ((1 / 28 : ℝ) * z ^ 2) ≤ Real.exp (z ^ 2 / 7) :=
      Real.exp_le_exp.mpr (by rw [show z ^ 2 / 7 = (1 / 7 : ℝ) * z ^ 2 by ring]; gcongr; norm_num)
    have hpow_le : η ^ (q + 3) ≤ η_max ^ 2 * η ^ (q + 1) := by
      rw [show q + 3 = 2 + (q + 1) by omega, pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hη.le hη_le 2) (by positivity)
    calc ‖(η : ℂ) ^ (q + 1) * BApp‖ + ‖expB - (η : ℂ) ^ (q + 1) * BApp‖
        ≤ cB_abs * η ^ (q + 1) * Real.exp ((1 / 28 : ℝ) * z ^ 2) +
            η ^ (q + 3) * Caux * Real.exp (z ^ 2 / 7) := add_le_add hb2_bd hB_diff
      _ ≤ cB_abs * η ^ (q + 1) * Real.exp (z ^ 2 / 7) +
            (η_max ^ 2 * η ^ (q + 1)) * Caux * Real.exp (z ^ 2 / 7) := by gcongr
      _ = (cB_abs + Caux * η_max ^ 2) * η ^ (q + 1) * Real.exp (z ^ 2 / 7) := by ring
  have hterm1 : ‖cut * AkVal - AApp‖ * ‖expB‖ * ‖expPhi‖ * ‖dm‖ ≤
      η_max ^ (q - qa) *
        ((Mcut * K_A + K_cut * M_A) * absK2 * (cB_abs + Caux * η_max ^ 2) * Cphi * Mm1) *
        η ^ (qa + 3) * Real.exp (-(1 / 14 : ℝ) * z ^ 2) := by
    have hexp_le : Real.exp ((1 / 28 : ℝ) * z ^ 2) * Real.exp (z ^ 2 / 7) *
          Real.exp (-z ^ 2 / 4) ≤ Real.exp (-(1 / 14 : ℝ) * z ^ 2) := by
      rw [show z ^ 2 / 7 = (1 / 7 : ℝ) * z ^ 2 by ring,
        show -z ^ 2 / 4 = (-(1 / 4 : ℝ)) * z ^ 2 by ring]
      exact exp_add3_le_neg14 (by norm_num)
    calc ‖cut * AkVal - AApp‖ * ‖expB‖ * ‖expPhi‖ * ‖dm‖
        ≤ ((Mcut * K_A + K_cut * M_A) * absK2 * η ^ 2 * Real.exp ((1 / 28 : ℝ) * z ^ 2)) *
            ((cB_abs + Caux * η_max ^ 2) * η ^ (q + 1) * Real.exp (z ^ 2 / 7)) *
            (Cphi * Real.exp (-z ^ 2 / 4)) * Mm1 := by gcongr
      _ = ((Mcut * K_A + K_cut * M_A) * absK2 * (cB_abs + Caux * η_max ^ 2) * Cphi * Mm1) *
            η ^ (q + 3) * (Real.exp ((1 / 28 : ℝ) * z ^ 2) * Real.exp (z ^ 2 / 7) *
              Real.exp (-z ^ 2 / 4)) := by ring
      _ ≤ ((Mcut * K_A + K_cut * M_A) * absK2 * (cB_abs + Caux * η_max ^ 2) * Cphi * Mm1) *
            (η_max ^ (q - qa) * η ^ (qa + 3)) * Real.exp (-(1 / 14 : ℝ) * z ^ 2) := by gcongr
      _ = η_max ^ (q - qa) *
            ((Mcut * K_A + K_cut * M_A) * absK2 * (cB_abs + Caux * η_max ^ 2) * Cphi * Mm1) *
            η ^ (qa + 3) * Real.exp (-(1 / 14 : ℝ) * z ^ 2) := by ring
  have hterm2 : ‖AApp‖ * ‖expB - (η : ℂ) ^ (q + 1) * BApp‖ * ‖expPhi‖ * ‖dm‖ ≤
      η_max ^ (q - qa) * (M_A * Caux * Cphi * Mm1) *
        η ^ (qa + 3) * Real.exp (-(1 / 14 : ℝ) * z ^ 2) := by
    have hexp_le : Real.exp (z ^ 2 / 7) * Real.exp (-z ^ 2 / 4) ≤
        Real.exp (-(1 / 14 : ℝ) * z ^ 2) := by
      rw [show z ^ 2 / 7 = (1 / 7 : ℝ) * z ^ 2 by ring,
        show -z ^ 2 / 4 = (-(1 / 4 : ℝ)) * z ^ 2 by ring]
      exact exp_add_le_neg14 (by norm_num)
    calc ‖AApp‖ * ‖expB - (η : ℂ) ^ (q + 1) * BApp‖ * ‖expPhi‖ * ‖dm‖
        ≤ M_A * (η ^ (q + 3) * Caux * Real.exp (z ^ 2 / 7)) *
            (Cphi * Real.exp (-z ^ 2 / 4)) * Mm1 := by gcongr
      _ = (M_A * Caux * Cphi * Mm1) * η ^ (q + 3) *
            (Real.exp (z ^ 2 / 7) * Real.exp (-z ^ 2 / 4)) := by ring
      _ ≤ (M_A * Caux * Cphi * Mm1) * (η_max ^ (q - qa) * η ^ (qa + 3)) *
            Real.exp (-(1 / 14 : ℝ) * z ^ 2) := by gcongr
      _ = η_max ^ (q - qa) * (M_A * Caux * Cphi * Mm1) *
            η ^ (qa + 3) * Real.exp (-(1 / 14 : ℝ) * z ^ 2) := by ring
  have hterm3 : ‖AApp‖ * ‖(η : ℂ) ^ (q + 1) * BApp‖ * ‖expPhi - CApp‖ * ‖dm‖ ≤
      η_max ^ (q - qa) * (M_A * cB_abs * Caux * Mm1) *
        η ^ (qa + 3) * Real.exp (-(1 / 14 : ℝ) * z ^ 2) := by
    have hexp_le : Real.exp ((1 / 28 : ℝ) * z ^ 2) * Real.exp (-z ^ 2 / 4) ≤
        Real.exp (-(1 / 14 : ℝ) * z ^ 2) := by
      rw [show -z ^ 2 / 4 = (-(1 / 4 : ℝ)) * z ^ 2 by ring]
      exact exp_add_le_neg14 (by norm_num)
    calc ‖AApp‖ * ‖(η : ℂ) ^ (q + 1) * BApp‖ * ‖expPhi - CApp‖ * ‖dm‖
        ≤ M_A * (cB_abs * η ^ (q + 1) * Real.exp ((1 / 28 : ℝ) * z ^ 2)) *
            (Caux * η ^ 2 * Real.exp (-z ^ 2 / 4)) * Mm1 := by gcongr
      _ = (M_A * cB_abs * Caux * Mm1) * η ^ (q + 3) *
            (Real.exp ((1 / 28 : ℝ) * z ^ 2) * Real.exp (-z ^ 2 / 4)) := by ring
      _ ≤ (M_A * cB_abs * Caux * Mm1) * (η_max ^ (q - qa) * η ^ (qa + 3)) *
            Real.exp (-(1 / 14 : ℝ) * z ^ 2) := by gcongr
      _ = η_max ^ (q - qa) * (M_A * cB_abs * Caux * Mm1) *
            η ^ (qa + 3) * Real.exp (-(1 / 14 : ℝ) * z ^ 2) := by ring
  have hterm4 : ‖AApp‖ * ‖(η : ℂ) ^ (q + 1) * BApp‖ * ‖CApp‖ * ‖dm - m_app‖ ≤
      η_max ^ (q - qa) * (M_A * cB_abs * M_C * K_m * absK2) *
        η ^ (qa + 3) * Real.exp (-(1 / 14 : ℝ) * z ^ 2) := by
    have hexp_le : Real.exp ((1 / 28 : ℝ) * z ^ 2) *
          Real.exp (-z ^ 2 / 2 + (1 / 28 : ℝ) * z ^ 2) * Real.exp ((1 / 28 : ℝ) * z ^ 2) ≤
        Real.exp (-(1 / 14 : ℝ) * z ^ 2) := by
      rw [show -z ^ 2 / 2 + (1 / 28 : ℝ) * z ^ 2 = (-(13 / 28 : ℝ)) * z ^ 2 by ring]
      exact exp_add3_le_neg14 (by norm_num)
    calc ‖AApp‖ * ‖(η : ℂ) ^ (q + 1) * BApp‖ * ‖CApp‖ * ‖dm - m_app‖
        ≤ M_A * (cB_abs * η ^ (q + 1) * Real.exp ((1 / 28 : ℝ) * z ^ 2)) *
            (M_C * Real.exp (-z ^ 2 / 2 + (1 / 28 : ℝ) * z ^ 2)) * (K_m * η ^ 2 * z ^ 2) := by
          gcongr
      _ ≤ M_A * (cB_abs * η ^ (q + 1) * Real.exp ((1 / 28 : ℝ) * z ^ 2)) *
            (M_C * Real.exp (-z ^ 2 / 2 + (1 / 28 : ℝ) * z ^ 2)) *
            (K_m * η ^ 2 * (absK2 * Real.exp ((1 / 28 : ℝ) * z ^ 2))) := by gcongr
      _ = (M_A * cB_abs * M_C * K_m * absK2) * η ^ (q + 3) *
            (Real.exp ((1 / 28 : ℝ) * z ^ 2) *
              Real.exp (-z ^ 2 / 2 + (1 / 28 : ℝ) * z ^ 2) *
              Real.exp ((1 / 28 : ℝ) * z ^ 2)) := by ring
      _ ≤ (M_A * cB_abs * M_C * K_m * absK2) * (η_max ^ (q - qa) * η ^ (qa + 3)) *
            Real.exp (-(1 / 14 : ℝ) * z ^ 2) := by gcongr
      _ = η_max ^ (q - qa) * (M_A * cB_abs * M_C * K_m * absK2) *
            η ^ (qa + 3) * Real.exp (-(1 / 14 : ℝ) * z ^ 2) := by ring
  exact (norm_prod4_sub_prod4_le.trans
    (add_le_add (add_le_add (add_le_add hterm1 hterm2) hterm3) hterm4)).trans_eq (by ring)

/-- Leading-order reduction of `barTaylorError` via the change of variables `s = m(x + η z)`
and the residual bounds of `aux_k0`. -/
theorem est1 {Ak ϕ : ℝ × ℝ → ℂ} {X : ℝ → ℝ} {p q qa : ℕ}
    {pbar C_A2 c₀X c₁X c₀φ c₁φ c₂ : ℝ}
    (hqa : qa ≤ q) (hp : 2 ≤ p)
    (hAk_cd : ContDiff ℝ (p + qa + 2 : ℕ) Ak)
    (hAk_bd : ∀ j ≤ p + qa + 2, ∃ B : ℝ, ∀ z : ℝ × ℝ, ‖iteratedFDeriv ℝ j Ak z‖ ≤ B)
    (hϕ_cd : ContDiff ℝ (p + q + 4 : ℕ) ϕ)
    (hX_cd : ContDiff ℝ (p + 1 : ℕ) X)
    (hX_bd : ∀ j : ℕ, 1 ≤ j → j ≤ p + 1 → ∃ B : ℝ, ∀ s : ℝ, |iteratedDeriv j X s| ≤ B)
    (hA2 : AssumpA2 ϕ X p q pbar C_A2)
    (hA3 : AssumpA3 X c₀X c₁X)
    (hA4 : AssumpA4 ϕ X c₀φ c₁φ)
    (hCR : IsCentralRayPhase ϕ X)
    (hc2 : 0 < c₂) :
    let m : ℝ → ℝ := (contDiffDiffeomorph_of_deriv_bounds hA3.1 hX_cd hA3.2).symm
    ∃ α₀ > 0, ∀ (α : ℝ) (cutoff : ℝ → ℝ), 0 < α → α ≤ α₀ → AssumpA5 α cutoff →
      ∃ C > 0, ∀ ω x : ℝ, c₂ ≤ ω →
        let η : ℝ := beamWidth ϕ m ω x
        ‖barTaylorError Ak ϕ X cutoff q qa ω x -
            (Real.sqrt ω : ℂ) * (η : ℂ) * (η : ℂ) ^ (qa + 1) *
              (∫ z in {z : ℝ | |z| ≤ α / η},
                DApproxA Ak ϕ m qa ω x z * CApprox ϕ m q ω x z * (mApprox ϕ m ω x z : ℂ)) -
            (Real.sqrt ω : ℂ) * (η : ℂ) * (η : ℂ) ^ (q + 1) *
              (∫ z in {z : ℝ | |z| ≤ α / η},
                AApprox Ak ϕ m ω x z * BApprox ϕ m q ω x z * CApprox ϕ m q ω x z *
                  (mApprox ϕ m ω x z : ℂ))‖ ≤
          C * Real.sqrt ω * η * η ^ (qa + 3) := by
  intro m
  let e := contDiffDiffeomorph_of_deriv_bounds hA3.1 hX_cd hA3.2
  have hc1X_pos : 0 < c₁X := hA3.1.trans_le ((hA3.2 0).1.trans (hA3.2 0).2)
  obtain ⟨hm_cd, hm_inv, hm_deriv, hm_bd⟩ := bounded_iteratedDeriv_inv_symm hA3 hX_cd hX_bd
  obtain ⟨α1, hα1_pos, Caux, hCaux_pos, haux⟩ :=
    aux_k0 hp hAk_cd hAk_bd hϕ_cd hX_cd hX_bd hA2 hA3 hA4 hCR hc2
  obtain ⟨α2, hα2_pos, Cphi, hCphi_pos, hphi_exp⟩ :=
    norm_cexp_phiTilde_le_exp_neg_quarter hp hϕ_cd hX_cd hX_bd hA2 hA3 hA4 hCR hc2
  refine ⟨min α1 α2, lt_min hα1_pos hα2_pos, fun α cutoff hα hα_le hA5 ↦ ?_⟩
  obtain ⟨BA0, hBA0⟩ := hAk_bd 0 (Nat.zero_le _)
  obtain ⟨BA1, hBA1⟩ := hAk_bd 1 (by omega)
  obtain ⟨BA2, hBA2⟩ := hAk_bd 2 (by omega)
  obtain ⟨Bb1, hBb1⟩ := bounded_bTilde hAk_cd hAk_bd hm_cd hm_bd 1 (by omega) (by omega)
  obtain ⟨Ba1, hBa1⟩ := bounded_coeffA1 (m := m) (by omega : qa + 1 ≤ p + qa + 2) hAk_cd hAk_bd
  obtain ⟨Ba2, hBa2⟩ := bounded_coeffA2 (by omega : qa + 2 ≤ p + qa + 2) (by omega : 1 ≤ p + 1)
    hAk_cd hAk_bd hm_cd hm_bd
  obtain ⟨B1, hB1⟩ := bounded_coeffB1 hϕ_cd hA2 hA4 hm_inv
  obtain ⟨B2, hB2⟩ := bounded_coeffB2 (by omega : 1 ≤ p + 1) hϕ_cd hA2 hA4 hm_inv hm_cd hm_bd
  obtain ⟨Bc2, hBc2⟩ := bounded_coeffC2 hp (by omega : 3 ≤ p + 1) hϕ_cd hA2 hA4 hm_inv hm_cd hm_bd
  obtain ⟨Bm1, hBm1⟩ := hm_bd 1 le_rfl (by omega)
  obtain ⟨Bm3, hBm3⟩ := hm_bd 3 (by norm_num) (by omega)
  let CA_max := max (max BA0 0) (max (max BA1 0) (max BA2 0))
  obtain ⟨BAd2, hBAd2⟩ := bounded_iteratedDeriv_snd_shift (C := CA_max)
    (hAk_cd.of_le (by exact_mod_cast (by omega : 2 ≤ p + qa + 2)))
    (hm_cd.of_le (by exact_mod_cast (by omega : 2 ≤ p + 1)))
    (fun i hi x z ↦ by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · exact (hBA0 (x, m (x + z))).trans ((le_max_left _ _).trans (le_max_left _ _))
      · exact (hBA1 (x, m (x + z))).trans
          ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
      · exact (hBA2 (x, m (x + z))).trans
          ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
    (fun i hi1 hij ↦ hm_bd i hi1 (hij.trans (by omega))) 2 le_rfl
  let MA0 := max BA0 0; let Mb1 := max Bb1 0; let Ma1 := max Ba1 0; let Ma2 := max Ba2 0
  let MB1 := max B1 0; let MB2 := max B2 0; let Mc2 := max Bc2 0
  let Mm1 := max Bm1 0; let Mm3 := max Bm3 0
  let MAd2 := max BAd2 0
  have hcut_bd : ∃ Mcut : ℝ, 1 ≤ Mcut ∧ ∀ t : ℝ, |cutoff t| ≤ Mcut := by
    obtain ⟨M, hM⟩ := IsCompact.bddAbove_image isCompact_Icc (f := fun t ↦ |cutoff t|)
      hA5.2.1.continuous.abs.continuousOn
    refine ⟨max M 1, le_max_right _ _, fun t ↦ ?_⟩
    by_cases ht : |t| ≤ α
    · exact (hM ⟨t, abs_le.mp ht, rfl⟩).trans (le_max_left _ _)
    · rw [hA5.2.2.2 t (not_le.mp ht), abs_zero]
      exact zero_le_one.trans (le_max_right _ _)
  obtain ⟨Mcut, hMcut1, hcut_le⟩ := hcut_bd
  let η_max : ℝ := (c₂ * c₀φ) ^ (-(1 / 2 : ℝ))
  have hη_max_pos : 0 < η_max := Real.rpow_pos_of_pos (mul_pos hc2 hA4.1) _
  let K_cut : ℝ := (Mcut + 1) * (4 / α ^ 2)
  let K_m : ℝ := Mm3 / 2
  let K_A : ℝ := MAd2 / 2
  let IG : ℝ := ∫ z : ℝ, Real.exp (-(1 / 14 : ℝ) * z ^ 2)
  have hIG_pos : 0 < IG := by
    dsimp only [IG]
    rw [integral_gaussian (1 / 14 : ℝ)]
    positivity
  let M_A : ℝ := MA0 + α * Mb1
  let M_C : ℝ := 1 + Mc2 * α * absK28 2
  let cDA_abs : ℝ := Ma1 * absK28 (qa + 1) + η_max * Ma2 * absK28 (qa + 2)
  let cB_abs : ℝ := MB1 * absK28 (q + 3) + η_max * MB2 * absK28 (q + 4) +
    η_max * ((1 / 2) * MB1 ^ 2) * absK28 (2 * q + 6)
  have hcDA_nn : 0 ≤ cDA_abs := by
    dsimp only [cDA_abs]
    have h1 := absK28_nonneg (qa + 1); have h2 := absK28_nonneg (qa + 2); positivity
  have hcB_nn : 0 ≤ cB_abs := by
    dsimp only [cB_abs]
    have h1 := absK28_nonneg (q + 3); have h2 := absK28_nonneg (q + 4)
    have h3 := absK28_nonneg (2 * q + 6); positivity
  have hMC_nn : 0 ≤ M_C := by
    dsimp only [M_C]; have h1 := absK28_nonneg 2; positivity
  let E1_bound : ℝ :=
    (Mcut * Caux * absK28 (qa + 3) + K_cut * cDA_abs * absK28 2) * Cphi * Mm1 +
    cDA_abs * Caux * Mm1 +
    cDA_abs * M_C * K_m * absK28 2
  let E2_bound : ℝ :=
    η_max ^ (q - qa) *
      ((Mcut * K_A + K_cut * M_A) * absK28 2 * (cB_abs + Caux * η_max ^ 2) * Cphi * Mm1 +
        M_A * Caux * Cphi * Mm1 +
        M_A * cB_abs * Caux * Mm1 +
        M_A * cB_abs * M_C * K_m * absK28 2)
  have hE1_nn : 0 ≤ E1_bound := by
    dsimp only [E1_bound]
    have h1 := absK28_nonneg (qa + 3); have h2 := absK28_nonneg 2
    positivity
  have hE2_nn : 0 ≤ E2_bound := by
    have hMcut_nn : 0 ≤ Mcut := by linarith
    dsimp only [E2_bound, M_A, K_A, K_cut, K_m, MA0, Mb1, Mm1, Mm3, MAd2]
    have h1 := absK28_nonneg 2
    positivity
  let C : ℝ := (E1_bound + E2_bound) * IG + 1
  have hC_pos : 0 < C := by
    dsimp only [C]; linarith [mul_nonneg (add_nonneg hE1_nn hE2_nn) hIG_pos.le]
  refine ⟨C, hC_pos, fun ω x hω ↦ ?_⟩
  have hω_pos : 0 < ω := hc2.trans_le hω
  have him_bounds := hA4.imPhiXX_bounds hm_inv x
  have him_pos : 0 < imPhiXX ϕ m x := hA4.1.trans_le him_bounds.1
  let η : ℝ := beamWidth ϕ m ω x
  have hη_pos : 0 < η := beamWidth_pos hω_pos him_pos
  have hη_abs : |beamWidth ϕ m ω x| = η := abs_of_pos hη_pos
  have hη_le : η ≤ η_max := beamWidth_le_eta_max hc2 hA4.1 hω him_bounds.1
  let S_z : Set ℝ := {z : ℝ | |z| ≤ α / η}
  have hSz_eq : S_z = Icc (-(α / η)) (α / η) := by ext z; simp [S_z, abs_le]
  have hSz_meas : MeasurableSet S_z := by rw [hSz_eq]; exact measurableSet_Icc
  let S_s : Set ℝ := {s : ℝ | |X s - x| ≤ α}
  let ψ : ℝ → ℝ := fun z ↦ m (x + η * z)
  have hψ_img : ψ '' S_z = S_s := by
    ext s
    constructor
    · rintro ⟨z, hz, rfl⟩
      change |X (m (x + η * z)) - x| ≤ α
      rw [hm_inv, add_sub_cancel_left, abs_mul, abs_of_pos hη_pos]
      exact (mul_le_mul_of_nonneg_left hz hη_pos.le).trans_eq (mul_div_cancel₀ α hη_pos.ne')
    · intro hs
      refine ⟨(X s - x) / η, ?_, ?_⟩
      · change |(X s - x) / η| ≤ α / η
        rw [abs_div, abs_of_pos hη_pos]
        exact div_le_div_of_nonneg_right hs hη_pos.le
      · dsimp only [ψ]
        rw [mul_div_cancel₀ _ hη_pos.ne', add_sub_cancel]
        exact e.symm_apply_apply s
  have hψ_inj : InjOn ψ S_z := fun z₁ _ z₂ _ h ↦ by
    have h1 := congrArg X h
    rw [hm_inv, hm_inv] at h1
    exact mul_left_cancel₀ hη_pos.ne' (add_left_cancel h1)
  have hψ_deriv : ∀ z ∈ S_z, HasDerivWithinAt ψ (η * deriv m (x + η * z)) S_z z := fun z _ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ x + η * t) η z := by
      simpa using (hasDerivAt_const z x).fun_add ((hasDerivAt_id z).const_mul η)
    have hm_d : HasDerivAt m (deriv m (x + η * z)) (x + η * z) :=
      ((hm_cd.differentiable (by exact_mod_cast (by omega : p + 1 ≠ 0)))
        (x + η * z)).hasDerivAt
    simpa [ψ, Function.comp_def, mul_comm] using (hm_d.comp z hlin).hasDerivWithinAt
  let g : ℝ → ℂ := fun s ↦ (cutoff (X s - x) : ℂ) *
    (Ak (x, s) * Complex.exp (Complex.I * (ω : ℂ) * ϕ (x, s)) -
      ATildeTerm Ak X qa x s * Complex.exp (Complex.I * (ω : ℂ) * phiTilde ϕ X q x s))
  have hg_zero : ∀ s ∉ S_s, g s = 0 := fun s hs ↦ by
    have hlt : α < |X s - x| := not_le.mp hs
    simp [g, hA5.2.2.2 _ hlt]
  have hcov : ∫ s : ℝ, g s =
      (η : ℂ) * ∫ z in S_z, ((deriv m (x + η * z) : ℝ) : ℂ) * g (m (x + η * z)) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hg_zero, ← hψ_img,
      integral_image_eq_integral_abs_deriv_smul hSz_meas hψ_deriv hψ_inj g,
      ← integral_const_mul]
    refine setIntegral_congr_fun hSz_meas fun z _ ↦ ?_
    have hdm_pos : 0 < deriv m (x + η * z) :=
      (inv_pos.mpr hc1X_pos).trans_le (hm_deriv (x + η * z)).1
    rw [abs_of_pos (mul_pos hη_pos hdm_pos), Complex.real_smul]
    push_cast
    dsimp only [ψ]
    ring
  let D_A_val : ℝ → ℂ := fun z ↦ Ak (x, m (x + η * z)) - ATildeTerm Ak X qa x (m (x + η * z))
  let expIDphi : ℝ → ℂ := fun z ↦
    Complex.exp (Complex.I * (ω : ℂ) * (ϕ (x, m (x + η * z)) - phiTilde ϕ X q x (m (x + η * z))))
  let expPhiTilde : ℝ → ℂ := fun z ↦
    Complex.exp (Complex.I * (ω : ℂ) * phiTilde ϕ X q x (m (x + η * z)))
  let I1_exact : ℝ → ℂ := fun z ↦
    ((cutoff (η * z) : ℂ) * D_A_val z) * expPhiTilde z * ((deriv m (x + η * z) : ℝ) : ℂ)
  let I2_exact : ℝ → ℂ := fun z ↦
    ((cutoff (η * z) : ℂ) * Ak (x, m (x + η * z))) * (expIDphi z - 1) * expPhiTilde z *
      ((deriv m (x + η * z) : ℝ) : ℂ)
  let I1_approx : ℝ → ℂ := fun z ↦
    ((η : ℂ) ^ (qa + 1) * DApproxA Ak ϕ m qa ω x z) * CApprox ϕ m q ω x z *
      (mApprox ϕ m ω x z : ℂ)
  let I2_approx : ℝ → ℂ := fun z ↦
    AApprox Ak ϕ m ω x z * ((η : ℂ) ^ (q + 1) * BApprox ϕ m q ω x z) * CApprox ϕ m q ω x z *
      (mApprox ϕ m ω x z : ℂ)
  have hsplit_int : ∀ z : ℝ,
      ((deriv m (x + η * z) : ℝ) : ℂ) * g (m (x + η * z)) = I1_exact z + I2_exact z := by
    intro z
    have hX_eq : X (m (x + η * z)) - x = η * z := by rw [hm_inv]; ring
    have hexp_mul : expIDphi z * expPhiTilde z =
        Complex.exp (Complex.I * (ω : ℂ) * ϕ (x, m (x + η * z))) := by
      dsimp only [expIDphi, expPhiTilde]
      rw [← Complex.exp_add]
      congr 1; ring
    dsimp only [g, I1_exact, I2_exact, D_A_val]
    rw [hX_eq]
    linear_combination ((cutoff (η * z) : ℂ) * Ak (x, m (x + η * z)) *
      ((deriv m (x + η * z) : ℝ) : ℂ)) * hexp_mul.symm
  have hm_cont : Continuous m := hm_cd.continuous
  have hm'_cont : Continuous (deriv m) :=
    (contDiff_deriv_of_succ (hm_cd.of_le (by exact_mod_cast (by omega : 2 ≤ p + 1)))).continuous
  have hpsi_cont : Continuous (fun z : ℝ ↦ m (x + η * z)) :=
    hm_cont.comp (continuous_const.add (continuous_const.mul continuous_id))
  have hcut_cont : Continuous (fun z : ℝ ↦ (cutoff (η * z) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (hA5.2.1.continuous.comp (continuous_const.mul continuous_id))
  have hAk_cont : Continuous (fun z : ℝ ↦ Ak (x, m (x + η * z))) :=
    hAk_cd.continuous.comp (continuous_const.prodMk hpsi_cont)
  have hphi_cont : Continuous (fun z : ℝ ↦ ϕ (x, m (x + η * z))) :=
    hϕ_cd.continuous.comp (continuous_const.prodMk hpsi_cont)
  have hAT_cont : Continuous (fun z : ℝ ↦ ATildeTerm Ak X qa x (m (x + η * z))) :=
    (continuous_ATildeTerm hAk_cd (by omega) hX_cd.continuous x).comp hpsi_cont
  have hPT_cont : Continuous (fun z : ℝ ↦ phiTilde ϕ X q x (m (x + η * z))) :=
    (continuous_phiTilde hϕ_cd (by omega) hX_cd.continuous x).comp hpsi_cont
  have hI1e_cont : Continuous I1_exact := by
    refine (((hcut_cont.mul (hAk_cont.sub hAT_cont)).mul ?_).mul ?_)
    · exact Complex.continuous_exp.comp (continuous_const.mul hPT_cont)
    · exact Complex.continuous_ofReal.comp (hm'_cont.comp (continuous_const.add
        (continuous_const.mul continuous_id)))
  have hI2e_cont : Continuous I2_exact := by
    refine ((((hcut_cont.mul hAk_cont).mul ?_).mul ?_).mul ?_)
    · exact (Complex.continuous_exp.comp (continuous_const.mul (hphi_cont.sub hPT_cont))).sub
        continuous_const
    · exact Complex.continuous_exp.comp (continuous_const.mul hPT_cont)
    · exact Complex.continuous_ofReal.comp (hm'_cont.comp (continuous_const.add
        (continuous_const.mul continuous_id)))
  have hCapp_cont : Continuous (CApprox ϕ m q ω x) := by
    change Continuous (fun z : ℝ ↦ CApprox ϕ m q ω x z)
    simp_rw [CApprox_def]
    refine (Complex.continuous_exp.comp ?_).mul ?_
    · exact ((continuous_const.add ((continuous_const.mul
        ((Complex.continuous_ofReal.comp continuous_id).pow 2)).mul continuous_const)).sub
        (((Complex.continuous_ofReal.comp continuous_id).pow 2).div_const 2))
    · exact continuous_const.add (continuous_const.mul
        ((Complex.continuous_ofReal.comp continuous_id).pow 3))
  have hmapp_cont : Continuous (fun z : ℝ ↦ (mApprox ϕ m ω x z : ℂ)) := by
    simp_rw [mApprox_def]
    exact Complex.continuous_ofReal.comp
      (continuous_const.add ((continuous_const.mul continuous_id).mul continuous_const))
  have hI1a_cont : Continuous I1_approx := by
    refine ((continuous_const.mul ?_).mul hCapp_cont).mul hmapp_cont
    change Continuous (fun z : ℝ ↦ DApproxA Ak ϕ m qa ω x z)
    simp_rw [DApproxA_def]
    exact (((Complex.continuous_ofReal.comp continuous_id).pow (qa + 1)).mul continuous_const).add
      ((continuous_const.mul
        ((Complex.continuous_ofReal.comp continuous_id).pow (qa + 2))).mul continuous_const)
  have hI2a_cont : Continuous I2_approx := by
    have hAapp_cont : Continuous (fun z : ℝ ↦ AApprox Ak ϕ m ω x z) := by
      simp_rw [AApprox_def]
      exact continuous_const.add ((continuous_const.mul (Complex.continuous_ofReal.comp
        continuous_id)).mul continuous_const)
    have hBapp_cont : Continuous (fun z : ℝ ↦ BApprox ϕ m q ω x z) := by
      simp_rw [BApprox_def]
      exact (continuous_const.mul
        ((Complex.continuous_ofReal.comp continuous_id).pow (q + 3))).add
        (continuous_const.mul ((continuous_const.mul
          ((Complex.continuous_ofReal.comp continuous_id).pow (q + 4))).add
          ((continuous_const.mul ((Complex.continuous_ofReal.comp continuous_id).pow
            (2 * q + 6))).div_const 2)))
    exact ((hAapp_cont.mul (continuous_const.mul hBapp_cont)).mul hCapp_cont).mul hmapp_cont
  have hI1e_int : IntegrableOn I1_exact S_z := by rw [hSz_eq]; exact hI1e_cont.integrableOn_Icc
  have hI2e_int : IntegrableOn I2_exact S_z := by rw [hSz_eq]; exact hI2e_cont.integrableOn_Icc
  have hI1a_int : IntegrableOn I1_approx S_z := by rw [hSz_eq]; exact hI1a_cont.integrableOn_Icc
  have hI2a_int : IntegrableOn I2_approx S_z := by rw [hSz_eq]; exact hI2a_cont.integrableOn_Icc
  have hbar_eq : barTaylorError Ak ϕ X cutoff q qa ω x -
      (Real.sqrt ω : ℂ) * (η : ℂ) * (η : ℂ) ^ (qa + 1) *
        (∫ z in S_z,
          DApproxA Ak ϕ m qa ω x z * CApprox ϕ m q ω x z * (mApprox ϕ m ω x z : ℂ)) -
      (Real.sqrt ω : ℂ) * (η : ℂ) * (η : ℂ) ^ (q + 1) *
        (∫ z in S_z,
          AApprox Ak ϕ m ω x z * BApprox ϕ m q ω x z * CApprox ϕ m q ω x z *
            (mApprox ϕ m ω x z : ℂ)) =
      (Real.sqrt ω : ℂ) * (η : ℂ) *
        ∫ z in S_z, (I1_exact z - I1_approx z) + (I2_exact z - I2_approx z) := by
    have heq_exact : ∫ z in S_z, ((deriv m (x + η * z) : ℝ) : ℂ) * g (m (x + η * z)) =
        (∫ z in S_z, I1_exact z) + ∫ z in S_z, I2_exact z := by
      rw [← integral_add hI1e_int hI2e_int]
      exact setIntegral_congr_fun hSz_meas fun z _ ↦ hsplit_int z
    have hpull1 : (η : ℂ) ^ (qa + 1) *
        (∫ z in S_z, DApproxA Ak ϕ m qa ω x z * CApprox ϕ m q ω x z * (mApprox ϕ m ω x z : ℂ)) =
        ∫ z in S_z, I1_approx z := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hSz_meas fun z _ ↦ ?_
      dsimp only [I1_approx]; ring
    have hpull2 : (η : ℂ) ^ (q + 1) *
        (∫ z in S_z, AApprox Ak ϕ m ω x z * BApprox ϕ m q ω x z * CApprox ϕ m q ω x z *
          (mApprox ϕ m ω x z : ℂ)) =
        ∫ z in S_z, I2_approx z := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hSz_meas fun z _ ↦ ?_
      dsimp only [I2_approx]; ring
    have hbar_int : barTaylorError Ak ϕ X cutoff q qa ω x = (Real.sqrt ω : ℂ) * ∫ s : ℝ, g s :=
      barTaylorError_def Ak ϕ X cutoff q qa ω x
    have h_sub1 : ∫ z in S_z, (I1_exact z - I1_approx z) =
        (∫ z in S_z, I1_exact z) - ∫ z in S_z, I1_approx z :=
      integral_sub hI1e_int hI1a_int
    have h_sub2 : ∫ z in S_z, (I2_exact z - I2_approx z) =
        (∫ z in S_z, I2_exact z) - ∫ z in S_z, I2_approx z :=
      integral_sub hI2e_int hI2a_int
    have h_add : ∫ z in S_z, (I1_exact z - I1_approx z) + (I2_exact z - I2_approx z) =
        (∫ z in S_z, I1_exact z - I1_approx z) + ∫ z in S_z, I2_exact z - I2_approx z :=
      integral_add (hI1e_int.sub hI1a_int) (hI2e_int.sub hI2a_int)
    rw [hbar_int, hcov, heq_exact,
      mul_assoc ((Real.sqrt ω : ℂ) * (η : ℂ)) ((η : ℂ) ^ (qa + 1)), hpull1,
      mul_assoc ((Real.sqrt ω : ℂ) * (η : ℂ)) ((η : ℂ) ^ (q + 1)), hpull2,
      h_add, h_sub1, h_sub2]
    ring
  have hpointwise : ∀ z ∈ S_z,
      ‖(I1_exact z - I1_approx z) + (I2_exact z - I2_approx z)‖ ≤
        (E1_bound + E2_bound) * η ^ (qa + 3) * Real.exp (-(1 / 14 : ℝ) * z ^ 2) := by
    intro z hz
    have hηz_le : η * |z| ≤ α :=
      (mul_le_mul_of_nonneg_left hz hη_pos.le).trans_eq (mul_div_cancel₀ α hη_pos.ne')
    have haux_z := haux α hα (hα_le.trans (min_le_left _ _)) ω x z hω hz
    have hphi_z := hphi_exp α hα (hα_le.trans (min_le_right _ _)) ω x z hω hz
    have hcut_norm : ‖(cutoff (η * z) : ℂ)‖ ≤ Mcut := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hcut_le (η * z)
    have hcut_diff : ‖(cutoff (η * z) : ℂ) - 1‖ ≤ K_cut * η ^ 2 * z ^ 2 := by
      have h1 : (cutoff (η * z) : ℂ) - 1 = ((cutoff (η * z) - 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [h1, Complex.norm_real, Real.norm_eq_abs]
      exact (abs_cutoff_sub_one_le hA5 hcut_le (by positivity) (η * z)).trans_eq (by
        simp only [K_cut]; ring)
    have hm1_bd : ‖((deriv m (x + η * z) : ℝ) : ℂ)‖ ≤ Mm1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, ← iteratedDeriv_one]
      exact (hBm1 (x + η * z)).trans (le_max_left _ _)
    have hm_diff : ‖((deriv m (x + η * z) : ℝ) : ℂ) - (mApprox ϕ m ω x z : ℂ)‖ ≤
        K_m * η ^ 2 * z ^ 2 := by
      have h1 : ((deriv m (x + η * z) : ℝ) : ℂ) - (mApprox ϕ m ω x z : ℂ) =
          ((deriv m (x + η * z) - mApprox ϕ m ω x z : ℝ) : ℂ) := by push_cast; rfl
      rw [h1, Complex.norm_real, Real.norm_eq_abs]
      exact abs_deriv_m_sub_mApprox_le (hm_cd.of_le (by exact_mod_cast (by omega : 3 ≤ p + 1)))
        (fun t ↦ (hBm3 t).trans (le_max_left _ _)) ω x z
    have hA_diff : ‖Ak (x, m (x + η * z)) - AApprox Ak ϕ m ω x z‖ ≤ K_A * η ^ 2 * z ^ 2 :=
      norm_Ak_sub_AApprox_le (hAk_cd.of_le (by exact_mod_cast (by omega : 2 ≤ p + qa + 2)))
        (hm_cd.of_le (by exact_mod_cast (by omega : 2 ≤ p + 1)))
        (fun u t ↦ (hBAd2 u t).trans (le_max_left _ _)) ω x z
    have hAApprox_bd : ‖AApprox Ak ϕ m ω x z‖ ≤ M_A := by
      rw [AApprox_def]
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, hη_abs]
      have ha0 : ‖Ak (x, m x)‖ ≤ MA0 := by
        have := hBA0 (x, m x)
        rw [norm_iteratedFDeriv_zero] at this
        exact this.trans (le_max_left _ _)
      have hb1 : ‖bTilde Ak m 1 x‖ ≤ Mb1 := (hBb1 x).trans (le_max_left _ _)
      calc ‖Ak (x, m x)‖ + η * |z| * ‖bTilde Ak m 1 x‖
          ≤ MA0 + α * Mb1 := add_le_add ha0 (mul_le_mul hηz_le hb1 (norm_nonneg _) (by positivity))
        _ = M_A := rfl
    have hDApprox_bd : ‖DApproxA Ak ϕ m qa ω x z‖ ≤ cDA_abs * Real.exp ((1 / 28 : ℝ) * z ^ 2) := by
      rw [DApproxA_def]
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, hη_abs]
      have ha1 : ‖coeffA1 Ak m qa x‖ ≤ Ma1 := (hBa1 x).trans (le_max_left _ _)
      have ha2 : ‖coeffA2 Ak m qa x‖ ≤ Ma2 := (hBa2 x).trans (le_max_left _ _)
      have hzp1 : |z| ^ (qa + 1) ≤ absK28 (qa + 1) * Real.exp ((1 / 28 : ℝ) * z ^ 2) :=
        abs_pow_le_absK28 (qa + 1) z
      have hzp2 : |z| ^ (qa + 2) ≤ absK28 (qa + 2) * Real.exp ((1 / 28 : ℝ) * z ^ 2) :=
        abs_pow_le_absK28 (qa + 2) z
      have hk1 := absK28_nonneg (qa + 1)
      have hk2 := absK28_nonneg (qa + 2)
      calc |z| ^ (qa + 1) * ‖coeffA1 Ak m qa x‖ + η * |z| ^ (qa + 2) * ‖coeffA2 Ak m qa x‖
          ≤ (absK28 (qa + 1) * Real.exp ((1 / 28 : ℝ) * z ^ 2)) * Ma1 +
              η_max * (absK28 (qa + 2) * Real.exp ((1 / 28 : ℝ) * z ^ 2)) * Ma2 :=
            add_le_add (mul_le_mul hzp1 ha1 (norm_nonneg _) (by positivity))
              (mul_le_mul (mul_le_mul hη_le hzp2 (by positivity) hη_max_pos.le) ha2
                (norm_nonneg _) (by positivity))
        _ = cDA_abs * Real.exp ((1 / 28 : ℝ) * z ^ 2) := by simp only [cDA_abs]; ring
    have hBApprox_bd : ‖BApprox ϕ m q ω x z‖ ≤ cB_abs * Real.exp ((1 / 28 : ℝ) * z ^ 2) := by
      rw [BApprox_def]
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, hη_abs]
      have hb1 : ‖coeffB1 ϕ m q x‖ ≤ MB1 := (hB1 x).trans (le_max_left _ _)
      have hb2 : ‖coeffB2 ϕ m q x‖ ≤ MB2 := (hB2 x).trans (le_max_left _ _)
      have hsig : ‖sigmaIndicator q‖ ≤ 1 := by rw [sigmaIndicator_def]; split_ifs <;> norm_num
      have hzp3 := abs_pow_le_absK28 (q + 3) z
      have hzp4 := abs_pow_le_absK28 (q + 4) z
      have hzp6 := abs_pow_le_absK28 (2 * q + 6) z
      have hk3 := absK28_nonneg (q + 3)
      have hk4 := absK28_nonneg (q + 4)
      have hk6 := absK28_nonneg (2 * q + 6)
      have ht1 : ‖coeffB1 ϕ m q x‖ * |z| ^ (q + 3) ≤
          MB1 * absK28 (q + 3) * Real.exp ((1 / 28 : ℝ) * z ^ 2) :=
        (mul_le_mul hb1 hzp3 (by positivity) (by positivity)).trans_eq (by ring)
      have ht2 : ‖coeffB2 ϕ m q x * (z : ℂ) ^ (q + 4)‖ ≤
          MB2 * absK28 (q + 4) * Real.exp ((1 / 28 : ℝ) * z ^ 2) := by
        simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul hb2 hzp4 (by positivity) (by positivity)).trans_eq (by ring)
      have ht3 : ‖sigmaIndicator q * coeffB1 ϕ m q x ^ 2 * (z : ℂ) ^ (2 * q + 6) / 2‖ ≤
          (1 / 2) * MB1 ^ 2 * absK28 (2 * q + 6) * Real.exp ((1 / 28 : ℝ) * z ^ 2) := by
        simp only [norm_div, Complex.norm_ofNat, norm_mul, norm_pow,
          Complex.norm_real, Real.norm_eq_abs]
        have h1 : ‖sigmaIndicator q‖ * ‖coeffB1 ϕ m q x‖ ^ 2 * |z| ^ (2 * q + 6) / 2 ≤
            1 * MB1 ^ 2 * (absK28 (2 * q + 6) * Real.exp ((1 / 28 : ℝ) * z ^ 2)) / 2 := by
          gcongr
        exact h1.trans_eq (by ring)
      have hadd23 := (norm_add_le _ _).trans (add_le_add ht2 ht3)
      calc ‖coeffB1 ϕ m q x‖ * |z| ^ (q + 3) + η * ‖_‖
          ≤ MB1 * absK28 (q + 3) * Real.exp ((1 / 28 : ℝ) * z ^ 2) +
              η_max * (MB2 * absK28 (q + 4) * Real.exp ((1 / 28 : ℝ) * z ^ 2) +
                (1 / 2) * MB1 ^ 2 * absK28 (2 * q + 6) * Real.exp ((1 / 28 : ℝ) * z ^ 2)) :=
            add_le_add ht1 (mul_le_mul hη_le hadd23 (norm_nonneg _) hη_max_pos.le)
        _ = cB_abs * Real.exp ((1 / 28 : ℝ) * z ^ 2) := by simp only [cB_abs]; ring
    have hCApprox_bd : ‖CApprox ϕ m q ω x z‖ ≤
        M_C * Real.exp (-z ^ 2 / 2 + (1 / 28 : ℝ) * z ^ 2) := by
      rw [CApprox_def, norm_mul, Complex.norm_exp]
      have him0 : (ϕ (x, m x)).im = 0 := by have hcr := (hCR (m x)).1; rwa [hm_inv x] at hcr
      have hz2_re : ((z : ℂ) ^ 2).re = z ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
      have hz2_im : ((z : ℂ) ^ 2).im = 0 := by rw [← Complex.ofReal_pow, Complex.ofReal_im]
      have hre : (Complex.I * (ω : ℂ) * ϕ (x, m x) +
          Complex.I * (z : ℂ) ^ 2 * (coeffC1 ϕ m x : ℂ) - (z : ℂ) ^ 2 / 2).re = -z ^ 2 / 2 := by
        simp [Complex.add_re, Complex.sub_re, Complex.mul_re, hz2_re, hz2_im, him0]; ring
      rw [hre]
      have hzp2 : z ^ 2 ≤ absK28 2 * Real.exp ((1 / 28 : ℝ) * z ^ 2) := by
        simpa [sq_abs] using abs_pow_le_absK28 2 z
      have hexp1 : 1 ≤ Real.exp ((1 / 28 : ℝ) * z ^ 2) := Real.one_le_exp (by positivity)
      have hpoly : ‖1 + coeffC2 ϕ m q x * (η : ℂ) * (z : ℂ) ^ 3‖ ≤
          M_C * Real.exp ((1 / 28 : ℝ) * z ^ 2) := by
        refine (norm_add_le _ _).trans ?_
        simp only [norm_one, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hη_pos]
        have hc2_bd : ‖coeffC2 ϕ m q x‖ ≤ Mc2 := (hBc2 x).trans (le_max_left _ _)
        have hk2 := absK28_nonneg 2
        calc 1 + ‖coeffC2 ϕ m q x‖ * η * |z| ^ 3
            = 1 + ‖coeffC2 ϕ m q x‖ * (η * |z|) * z ^ 2 := by
              rw [show (3 : ℕ) = 1 + 2 by rfl, pow_add, pow_one, sq_abs]; ring
          _ ≤ 1 * Real.exp ((1 / 28 : ℝ) * z ^ 2) +
                Mc2 * α * (absK28 2 * Real.exp ((1 / 28 : ℝ) * z ^ 2)) := by
              gcongr
              · simpa using hexp1
          _ = M_C * Real.exp ((1 / 28 : ℝ) * z ^ 2) := by simp only [M_C]; ring
      calc Real.exp (-z ^ 2 / 2) * ‖1 + coeffC2 ϕ m q x * (η : ℂ) * (z : ℂ) ^ 3‖
          ≤ Real.exp (-z ^ 2 / 2) * (M_C * Real.exp ((1 / 28 : ℝ) * z ^ 2)) := by gcongr
        _ = M_C * (Real.exp (-z ^ 2 / 2) * Real.exp ((1 / 28 : ℝ) * z ^ 2)) := by ring
        _ = M_C * Real.exp (-z ^ 2 / 2 + (1 / 28 : ℝ) * z ^ 2) := by rw [← Real.exp_add]
    have hz2_absK2 : z ^ 2 ≤ absK28 2 * Real.exp ((1 / 28 : ℝ) * z ^ 2) := by
      simpa [sq_abs] using abs_pow_le_absK28 2 z
    have hzqa3 := abs_pow_le_absK28 (qa + 3) z
    have hDA_diff : ‖D_A_val z - (η : ℂ) ^ (qa + 1) * DApproxA Ak ϕ m qa ω x z‖ ≤
        η ^ (qa + 3) * Caux * |z| ^ (qa + 3) := by
      have hne : (η : ℂ) ^ (qa + 3) ≠ 0 :=
        pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hη_pos.ne')
      have heq : D_A_val z - (η : ℂ) ^ (qa + 1) * DApproxA Ak ϕ m qa ω x z =
          (η : ℂ) ^ (qa + 3) * residA Ak ϕ X m qa ω x z := by
        rw [residA_def]
        dsimp only [D_A_val, η]
        rw [mul_div_cancel₀ _ hne]
      rw [heq, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη_pos]
      calc η ^ (qa + 3) * ‖residA Ak ϕ X m qa ω x z‖
          ≤ η ^ (qa + 3) * (Caux * |z| ^ (qa + 3)) := by gcongr; exact haux_z.1
        _ = η ^ (qa + 3) * Caux * |z| ^ (qa + 3) := by ring
    have hexpB_diff : ‖(expIDphi z - 1) - (η : ℂ) ^ (q + 1) * BApprox ϕ m q ω x z‖ ≤
        η ^ (q + 3) * Caux * Real.exp (z ^ 2 / 7) := by
      have hne : (η : ℂ) ^ (q + 3) ≠ 0 :=
        pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hη_pos.ne')
      have heq : (expIDphi z - 1) - (η : ℂ) ^ (q + 1) * BApprox ϕ m q ω x z =
          (η : ℂ) ^ (q + 3) * residB ϕ X m q ω x z := by
        rw [residB_def]
        dsimp only [expIDphi, η]
        rw [mul_div_cancel₀ _ hne]
      rw [heq, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη_pos]
      calc η ^ (q + 3) * ‖residB ϕ X m q ω x z‖
          ≤ η ^ (q + 3) * (Caux * Real.exp (z ^ 2 / 7)) := by gcongr; exact haux_z.2.1
        _ = η ^ (q + 3) * Caux * Real.exp (z ^ 2 / 7) := by ring
    have hexpC_diff : ‖expPhiTilde z - CApprox ϕ m q ω x z‖ ≤
        Caux * η ^ 2 * Real.exp (-z ^ 2 / 4) := by
      have hne : (η : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hη_pos.ne')
      have heq : expPhiTilde z - CApprox ϕ m q ω x z =
          (η : ℂ) ^ 2 * residC ϕ X m q ω x z := by
        rw [residC_def]
        dsimp only [expPhiTilde, η]
        rw [mul_div_cancel₀ _ hne]
      rw [heq, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη_pos]
      calc η ^ 2 * ‖residC ϕ X m q ω x z‖
          ≤ η ^ 2 * (Caux * Real.exp (-z ^ 2 / 4)) := by gcongr; exact haux_z.2.2
        _ = Caux * η ^ 2 * Real.exp (-z ^ 2 / 4) := by ring
    have hI1_bd : ‖I1_exact z - I1_approx z‖ ≤
        E1_bound * η ^ (qa + 3) * Real.exp (-(1 / 14 : ℝ) * z ^ 2) :=
      est1_integrand1_bound (qa := qa) hη_pos (by positivity) (by positivity)
        (by positivity) hCaux_pos.le hCphi_pos.le (by positivity) hMC_nn hcDA_nn
        (absK28_nonneg 2) (absK28_nonneg (qa + 3)) hcut_norm hcut_diff hm1_bd hm_diff hDA_diff
        hDApprox_bd hexpC_diff hphi_z hCApprox_bd hz2_absK2 hzqa3
    have hI2_bd : ‖I2_exact z - I2_approx z‖ ≤
        E2_bound * η ^ (qa + 3) * Real.exp (-(1 / 14 : ℝ) * z ^ 2) :=
      est1_integrand2_bound hqa hη_pos hη_le (by positivity) (by positivity)
        (by positivity) (by positivity) hCaux_pos.le hCphi_pos.le (by positivity) (by positivity)
        hMC_nn hcB_nn (absK28_nonneg 2) hcut_norm hcut_diff hA_diff hAApprox_bd
        hexpB_diff hBApprox_bd hexpC_diff hphi_z hCApprox_bd hm1_bd hm_diff hz2_absK2
    refine (norm_add_le _ _).trans ((add_le_add hI1_bd hI2_bd).trans_eq ?_)
    rw [← add_mul, ← add_mul]
  have hint_diff : IntegrableOn (fun z ↦ (I1_exact z - I1_approx z) + (I2_exact z - I2_approx z))
      S_z := (hI1e_int.sub hI1a_int).add (hI2e_int.sub hI2a_int)
  have hG_int : Integrable (fun z : ℝ ↦
      (E1_bound + E2_bound) * η ^ (qa + 3) * Real.exp (-(1 / 14 : ℝ) * z ^ 2)) := by
    have h0 := integrable_abs_pow_mul_exp_neg_sq 0 (by norm_num : (0 : ℝ) < 1 / 14)
    simpa using h0.const_mul ((E1_bound + E2_bound) * η ^ (qa + 3))
  have hint_norm_bd : ‖∫ z in S_z, (I1_exact z - I1_approx z) + (I2_exact z - I2_approx z)‖ ≤
      C * η ^ (qa + 3) := by
    calc ‖∫ z in S_z, (I1_exact z - I1_approx z) + (I2_exact z - I2_approx z)‖
        ≤ ∫ z in S_z, ‖(I1_exact z - I1_approx z) + (I2_exact z - I2_approx z)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ z in S_z, (E1_bound + E2_bound) * η ^ (qa + 3) * Real.exp (-(1 / 14 : ℝ) * z ^ 2) :=
          setIntegral_mono_on hint_diff.norm hG_int.integrableOn hSz_meas hpointwise
      _ ≤ ∫ z : ℝ, (E1_bound + E2_bound) * η ^ (qa + 3) * Real.exp (-(1 / 14 : ℝ) * z ^ 2) :=
          setIntegral_le_integral hG_int (Eventually.of_forall fun z ↦ by positivity)
      _ = (E1_bound + E2_bound) * η ^ (qa + 3) * IG := MeasureTheory.integral_const_mul _ _
      _ ≤ C * η ^ (qa + 3) := by
          have hC_le : (E1_bound + E2_bound) * IG ≤ C := by simp only [C]; linarith
          calc (E1_bound + E2_bound) * η ^ (qa + 3) * IG
              = ((E1_bound + E2_bound) * IG) * η ^ (qa + 3) := by ring
            _ ≤ C * η ^ (qa + 3) := by gcongr
  dsimp only
  change ‖barTaylorError Ak ϕ X cutoff q qa ω x -
      (Real.sqrt ω : ℂ) * (η : ℂ) * (η : ℂ) ^ (qa + 1) *
        (∫ z in S_z, DApproxA Ak ϕ m qa ω x z * CApprox ϕ m q ω x z * (mApprox ϕ m ω x z : ℂ)) -
      (Real.sqrt ω : ℂ) * (η : ℂ) * (η : ℂ) ^ (q + 1) *
        (∫ z in S_z, AApprox Ak ϕ m ω x z * BApprox ϕ m q ω x z * CApprox ϕ m q ω x z *
          (mApprox ϕ m ω x z : ℂ))‖ ≤ C * Real.sqrt ω * η * η ^ (qa + 3)
  rw [hbar_eq, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg ω), abs_of_pos hη_pos]
  calc Real.sqrt ω * η * ‖∫ z in S_z, (I1_exact z - I1_approx z) + (I2_exact z - I2_approx z)‖
      ≤ Real.sqrt ω * η * (C * η ^ (qa + 3)) := by gcongr
    _ = C * Real.sqrt ω * η * η ^ (qa + 3) := by ring

end Est1

end Papers.arxiv_0908_3416
