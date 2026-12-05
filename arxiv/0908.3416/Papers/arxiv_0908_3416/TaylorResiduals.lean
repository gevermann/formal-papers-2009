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

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Taylor Expansion Residual Estimates (`aux_k0`)

Uniform polynomial and Gaussian residual estimates for `residA`, `residB`, `residC`, and the
Gaussian decay bound on $\exp(i \omega \tilde{\phi}_q(x, m(x + \eta z)))$ in Section 4.1 of
Motamed and Runborg (2010).

## Main declarations

* `Papers.«arxiv-0908.3416».abs_pow_le_mul_exp_sq`: elementary absorption of $|z|^m$ into
  $\exp(c z^2)$.
* `Papers.«arxiv-0908.3416».aux_k0`: uniform polynomial and Gaussian bounds on the scaled residuals
  `residA`, `residB`, and `residC` on $|z| \le \alpha / \eta$.
* `Papers.«arxiv-0908.3416».norm_cexp_phiTilde_le_exp_neg_quarter`: uniform Gaussian decay of
  $\exp(i \omega \tilde{\phi}_q(x, m(x + \eta z)))$ on $|z| \le \alpha / \eta$.

## Source correspondence

* `gb_arXiv2.tex` (`arXiv:0908.3416v2`, §4.1):
  * Lemma 2 (`\label{aux_k0}`): `aux_k0`.
  * Eq. (43): `norm_cexp_phiTilde_le_exp_neg_quarter`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_0908_3416

open Filter MeasureTheory Set Real Complex
open scoped Nat Real Topology

private lemma contDiff_deriv_of_succ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {k : ℕ} (hf : ContDiff ℝ (k + 1 : ℕ) f) :
    ContDiff ℝ (k : ℕ) (deriv f) := by
  have hf' : ContDiff ℝ ((k : WithTop ℕ∞) + 1) f := by exact_mod_cast hf
  exact hf'.deriv'

private lemma contDiff_iteratedDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n k r : ℕ} {f : ℝ → F} (hf : ContDiff ℝ (n : ℕ) f) (hkr : k + r ≤ n) :
    ContDiff ℝ (r : ℕ) (iteratedDeriv k f) := by
  induction k generalizing r with
  | zero => simpa [iteratedDeriv_zero] using hf.of_le (by exact_mod_cast (by omega : r ≤ n))
  | succ k ih =>
    have heq : iteratedDeriv (k + 1) f = deriv (iteratedDeriv k f) := by
      ext u; rw [iteratedDeriv_succ]
    rw [heq]
    exact contDiff_deriv_of_succ (ih (by omega))

/-- Polynomial absorption into a Gaussian exponential: for `c > 0`,
`|z|^m ≤ (1 + m! / c^m) exp(c z^2)`. -/
theorem abs_pow_le_mul_exp_sq (m : ℕ) {c : ℝ} (hc : 0 < c) (z : ℝ) :
    |z| ^ m ≤ (1 + (m ! : ℝ) / c ^ m) * Real.exp (c * z ^ 2) := by
  have hexp_ge_one : 1 ≤ Real.exp (c * z ^ 2) := Real.one_le_exp (by positivity)
  have hpow_le : |z| ^ (2 * m) ≤ ((m ! : ℝ) / c ^ m) * Real.exp (c * z ^ 2) := by
    have h1 : (c * z ^ 2) ^ m / (m ! : ℝ) ≤ Real.exp (c * z ^ 2) :=
      Real.pow_div_factorial_le_exp (c * z ^ 2) (by positivity) m
    have h2 : c ^ m * |z| ^ (2 * m) ≤ (m ! : ℝ) * Real.exp (c * z ^ 2) := by
      calc c ^ m * |z| ^ (2 * m)
          = c ^ m * (|z| ^ 2) ^ m := by rw [pow_mul]
        _ = (c * z ^ 2) ^ m := by rw [sq_abs, ← mul_pow]
        _ ≤ (m ! : ℝ) * Real.exp (c * z ^ 2) :=
            (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp h1 |>.trans_eq
              (mul_comm _ _)
    rw [div_mul_eq_mul_div, le_div_iff₀' (pow_pos hc m)]
    simpa [mul_comm, mul_assoc] using h2
  have hzm : |z| ^ m ≤ 1 + |z| ^ (2 * m) := by
    by_cases hz : |z| ≤ 1
    · exact (pow_le_one₀ (abs_nonneg z) hz).trans (le_add_of_nonneg_right (by positivity))
    · have hz1 : 1 ≤ |z| := (not_le.mp hz).le
      exact (pow_le_pow_right₀ hz1 (by omega)).trans (le_add_of_nonneg_left zero_le_one)
  calc |z| ^ m ≤ 1 + |z| ^ (2 * m) := hzm
    _ ≤ 1 * Real.exp (c * z ^ 2) + ((m ! : ℝ) / c ^ m) * Real.exp (c * z ^ 2) :=
        add_le_add (by simpa using hexp_ge_one) hpow_le
    _ = (1 + (m ! : ℝ) / c ^ m) * Real.exp (c * z ^ 2) := by ring

private lemma iteratedDeriv_cexp_const_mul (w : ℂ) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun s : ℝ ↦ Complex.exp ((s : ℂ) * w)) t =
      w ^ n * Complex.exp ((t : ℂ) * w) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, funext ih]
    have hd : HasDerivAt (fun s : ℝ ↦ w ^ n * Complex.exp ((s : ℂ) * w))
        (w ^ n * (Complex.exp ((t : ℂ) * w) * w)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * w) (1 * w) t :=
        Complex.ofRealCLM.hasDerivAt.mul_const w
      simpa [one_mul] using (hlin.cexp).const_mul (w ^ n)
    rw [hd.deriv]
    ring

private lemma norm_cexp_taylor_rem_le (n : ℕ) (w : ℂ) :
    ‖Complex.exp w -
        taylorWithinEval (fun s : ℝ ↦ Complex.exp ((s : ℂ) * w)) n Set.univ 0 1‖ ≤
      ‖w‖ ^ (n + 1) * Real.exp ‖w‖ / (n + 1)! := by
  let f : ℝ → ℂ := fun t ↦ Complex.exp ((t : ℂ) * w)
  have hf : ContDiff ℝ (n + 1 : ℕ) f :=
    Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)
  have hbd : ∀ t ∈ uIcc (0 : ℝ) 1,
      ‖iteratedDeriv (n + 1) f t‖ ≤ ‖w‖ ^ (n + 1) * Real.exp ‖w‖ := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    rw [iteratedDeriv_cexp_const_mul, norm_mul, norm_pow, Complex.norm_exp]
    have hre : ((t : ℂ) * w).re ≤ ‖w‖ := by
      calc ((t : ℂ) * w).re ≤ ‖(t : ℂ) * w‖ := Complex.re_le_norm _
        _ = |t| * ‖w‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ = t * ‖w‖ := by rw [abs_of_nonneg ht.1]
        _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
        _ = ‖w‖ := one_mul _
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (by positivity)
  have hrem := norm_sub_taylorWithinEval_le (f := f) (n := n) (x₀ := 0) (x := 1)
    (fun t _ ↦ hf.contDiffAt) hbd
  simpa [f] using hrem

private lemma norm_cexp_sub_one_sub_le (w : ℂ) :
    ‖Complex.exp w - 1 - w‖ ≤ ‖w‖ ^ 2 * Real.exp ‖w‖ / 2 := by
  have hrem := norm_cexp_taylor_rem_le 1 w
  rw [taylorWithinEval_univ_eq_sum] at hrem
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, sub_zero, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, mul_one, one_smul,
    iteratedDeriv_cexp_const_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hrem
  have hfac : ((1 + 1 : ℕ)! : ℝ) = 2 := by norm_num
  rw [hfac] at hrem
  simpa [sub_sub] using hrem

private lemma norm_cexp_sub_quadratic_le (w : ℂ) :
    ‖Complex.exp w - 1 - w - w ^ 2 / 2‖ ≤ ‖w‖ ^ 3 * Real.exp ‖w‖ / 6 := by
  have hrem := norm_cexp_taylor_rem_le 2 w
  rw [taylorWithinEval_univ_eq_sum] at hrem
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, sub_zero, pow_zero, pow_one,
    one_pow, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
    Nat.cast_ofNat, mul_one, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_ofNat, iteratedDeriv_cexp_const_mul, Complex.ofReal_zero,
    zero_mul, Complex.exp_zero] at hrem
  have hfac : ((2 + 1 : ℕ)! : ℝ) = 6 := by norm_num
  rw [hfac] at hrem
  convert hrem using 2
  norm_num
  ring

private lemma norm_sub_taylorWithinEval_fst_slice_le {n N : ℕ} {F : ℝ × ℝ → ℂ}
    (hF : ContDiff ℝ (n : ℕ) F) (hN : N + 1 ≤ n)
    {M : ℝ} (x y₀ h : ℝ)
    (hM : ∀ u ∈ uIcc (x + h) x, ‖iteratedFDeriv ℝ (N + 1) F (u, y₀)‖ ≤ M) :
    ‖F (x, y₀) - taylorWithinEval (fun u ↦ F (u, y₀)) N Set.univ (x + h) x‖ ≤
      M * |h| ^ (N + 1) / (N + 1)! := by
  have hcd_slice : ContDiff ℝ (n : ℕ) (fun u ↦ F (u, y₀)) :=
    hF.comp (contDiff_id.prodMk contDiff_const)
  have hbound : ∀ u ∈ uIcc (x + h) x, ‖iteratedDeriv (N + 1) (fun v ↦ F (v, y₀)) u‖ ≤ M :=
    fun u hu ↦ (norm_iteratedDeriv_fst_slice_le hF hN u y₀).trans (hM u hu)
  have hrem := norm_sub_taylorWithinEval_le (f := fun u ↦ F (u, y₀)) (n := N)
    (fun u _ ↦ (hcd_slice.of_le (by exact_mod_cast hN)).contDiffAt) hbound
  simpa [show x - (x + h) = -h by ring, abs_neg] using hrem

private lemma taylorWithinEval_fst_slice_step (F : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (k : ℕ) (x h : ℝ) :
    taylorWithinEval (fun u ↦ F (u, m (x + h))) (k + 1) Set.univ (x + h) x -
      taylorWithinEval (fun u ↦ F (u, m (x + h))) k Set.univ (x + h) x =
      (h : ℂ) ^ (k + 1) *
        (((-1 : ℂ) ^ (k + 1) / (Nat.factorial (k + 1) : ℂ)) *
          iteratedDeriv (k + 1) (fun u ↦ F (u, m (x + h))) (x + h)) := by
  rw [taylorWithinEval_univ_eq_sum, taylorWithinEval_univ_eq_sum, Finset.sum_range_succ,
    add_sub_cancel_left]
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_pow, Complex.ofReal_sub]
  push_cast
  rw [show (x : ℂ) - ((x : ℂ) + (h : ℂ)) = -(h : ℂ) by ring, neg_pow]
  ring

private lemma taylor_fst_slice_two_order_expansion {n N : ℕ} (F : ℝ × ℝ → ℂ) (m : ℝ → ℝ)
    (hF : ContDiff ℝ (n : ℕ) F) (hN : N + 3 ≤ n)
    (c1 c2 : ℝ → ℂ)
    (hc1_eq : ∀ u : ℝ, c1 u =
      ((-1 : ℂ) ^ (N + 1) / (Nat.factorial (N + 1) : ℂ)) *
        iteratedDeriv (N + 1) (fun v ↦ F (v, m u)) u)
    (hc2_eq : ∀ u : ℝ, c2 u =
      ((-1 : ℂ) ^ (N + 2) / (Nat.factorial (N + 2) : ℂ)) *
        iteratedDeriv (N + 2) (fun v ↦ F (v, m u)) u)
    (hc1_cd : ContDiff ℝ (2 : ℕ) c1) (hc2_cd : ContDiff ℝ (1 : ℕ) c2)
    (M3 B1 B2 : ℝ) (hB1 : ∀ u : ℝ, ‖iteratedDeriv 2 c1 u‖ ≤ B1)
    (hB2 : ∀ u : ℝ, ‖iteratedDeriv 1 c2 u‖ ≤ B2)
    (x h : ℝ) (hM3 : ∀ u ∈ uIcc (x + h) x, ‖iteratedFDeriv ℝ (N + 3) F (u, m (x + h))‖ ≤ M3) :
    ‖F (x, m (x + h)) -
        taylorWithinEval (fun u ↦ F (u, m (x + h))) N Set.univ (x + h) x -
        ((h : ℂ) ^ (N + 1) * c1 x + (h : ℂ) ^ (N + 2) * (c2 x + deriv c1 x))‖ ≤
      (M3 / ((N + 3)! : ℝ) + B1 / 2 + B2) * |h| ^ (N + 3) := by
  have hrem := norm_sub_taylorWithinEval_fst_slice_le hF hN x (m (x + h)) h hM3
  have hstep1 := taylorWithinEval_fst_slice_step F m N x h
  have hstep2 := taylorWithinEval_fst_slice_step F m (N + 1) x h
  rw [← hc1_eq (x + h)] at hstep1
  rw [← hc2_eq (x + h)] at hstep2
  change taylorWithinEval (fun u ↦ F (u, m (x + h))) (N + 2) Set.univ (x + h) x -
      taylorWithinEval (fun u ↦ F (u, m (x + h))) (N + 1) Set.univ (x + h) x =
    (h : ℂ) ^ (N + 2) * c2 (x + h) at hstep2
  have hc1_rem : ‖c1 (x + h) - (c1 x + (h : ℂ) * deriv c1 x)‖ ≤ B1 * |h| ^ 2 / 2 := by
    have ht := norm_sub_taylorWithinEval_le (f := c1) (n := 1) (x₀ := x) (x := x + h)
      (fun t _ ↦ hc1_cd.contDiffAt) (fun t _ ↦ hB1 t)
    rw [taylorWithinEval_univ_eq_sum] at ht
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_sub_cancel_left,
      pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, mul_one,
      Complex.real_smul, iteratedDeriv_zero, iteratedDeriv_one] at ht
    simpa [Nat.factorial_two, add_sub_cancel_left] using ht
  have hc2_rem : ‖c2 (x + h) - c2 x‖ ≤ B2 * |h| := by
    have ht := norm_sub_taylorWithinEval_le (f := c2) (n := 0) (x₀ := x) (x := x + h)
      (fun t _ ↦ hc2_cd.contDiffAt) (fun t _ ↦ hB2 t)
    rw [taylorWithinEval_univ_eq_sum] at ht
    simpa [add_sub_cancel_left] using ht
  have hsplit : F (x, m (x + h)) -
      taylorWithinEval (fun u ↦ F (u, m (x + h))) N Set.univ (x + h) x -
      ((h : ℂ) ^ (N + 1) * c1 x + (h : ℂ) ^ (N + 2) * (c2 x + deriv c1 x)) =
      (F (x, m (x + h)) -
        taylorWithinEval (fun u ↦ F (u, m (x + h))) (N + 2) Set.univ (x + h) x) +
      (h : ℂ) ^ (N + 1) * (c1 (x + h) - (c1 x + (h : ℂ) * deriv c1 x)) +
      (h : ℂ) ^ (N + 2) * (c2 (x + h) - c2 x) := by
    linear_combination hstep1 + hstep2
  rw [hsplit]
  have ht1 : ‖(h : ℂ) ^ (N + 1) * (c1 (x + h) - (c1 x + (h : ℂ) * deriv c1 x))‖ ≤
      (B1 / 2) * |h| ^ (N + 3) := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    calc |h| ^ (N + 1) * ‖c1 (x + h) - (c1 x + (h : ℂ) * deriv c1 x)‖
        ≤ |h| ^ (N + 1) * (B1 * |h| ^ 2 / 2) := mul_le_mul_of_nonneg_left hc1_rem (by positivity)
      _ = (B1 / 2) * |h| ^ (N + 3) := by ring
  have ht2 : ‖(h : ℂ) ^ (N + 2) * (c2 (x + h) - c2 x)‖ ≤ B2 * |h| ^ (N + 3) := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    calc |h| ^ (N + 2) * ‖c2 (x + h) - c2 x‖
        ≤ |h| ^ (N + 2) * (B2 * |h|) := mul_le_mul_of_nonneg_left hc2_rem (by positivity)
      _ = B2 * |h| ^ (N + 3) := by ring
  calc ‖(F (x, m (x + h)) -
          taylorWithinEval (fun u ↦ F (u, m (x + h))) (N + 2) Set.univ (x + h) x) +
        (h : ℂ) ^ (N + 1) * (c1 (x + h) - (c1 x + (h : ℂ) * deriv c1 x)) +
        (h : ℂ) ^ (N + 2) * (c2 (x + h) - c2 x)‖
      ≤ ‖F (x, m (x + h)) -
          taylorWithinEval (fun u ↦ F (u, m (x + h))) (N + 2) Set.univ (x + h) x‖ +
        ‖(h : ℂ) ^ (N + 1) * (c1 (x + h) - (c1 x + (h : ℂ) * deriv c1 x))‖ +
        ‖(h : ℂ) ^ (N + 2) * (c2 (x + h) - c2 x)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ M3 * |h| ^ (N + 3) / (N + 3)! + (B1 / 2) * |h| ^ (N + 3) + B2 * |h| ^ (N + 3) :=
          add_le_add (add_le_add hrem ht1) ht2
    _ = (M3 / ((N + 3)! : ℝ) + B1 / 2 + B2) * |h| ^ (N + 3) := by ring

private lemma phiTilde_eq_taylorWithinEval_m (ϕ : ℝ × ℝ → ℂ) {X m : ℝ → ℝ}
    (hm_inv : ∀ u : ℝ, X (m u) = u) (q : ℕ) (x h : ℝ) :
    phiTilde ϕ X q x (m (x + h)) =
      taylorWithinEval (fun u ↦ ϕ (u, m (x + h))) (q + 2) Set.univ (x + h) x := by
  have h1 := phiTilde_eq_taylorWithinEval ϕ X q x (m (x + h))
  rw [hm_inv (x + h)] at h1
  exact h1

private lemma norm_iteratedDeriv_snd_slice_le {n : ℕ} {F : ℝ × ℝ → ℂ}
    (hF : ContDiff ℝ (n : ℕ) F) {j : ℕ} (hj : j ≤ n) (x y : ℝ) :
    ‖iteratedDeriv j (fun v ↦ F (x, v)) y‖ ≤ ‖iteratedFDeriv ℝ j F (x, y)‖ := by
  let swapE : ℝ × ℝ ≃ₗᵢ[ℝ] ℝ × ℝ :=
    { toLinearEquiv := LinearEquiv.prodComm ℝ ℝ ℝ
      norm_map' := fun p ↦ by simp [Prod.norm_def, max_comm] }
  let F' : ℝ × ℝ → ℂ := F ∘ swapE
  have hF' : ContDiff ℝ (n : ℕ) F' := hF.comp swapE.contDiff
  have hslice : (fun v ↦ F (x, v)) = fun v ↦ F' (v, x) := rfl
  rw [hslice]
  refine (norm_iteratedDeriv_fst_slice_le hF' hj y x).trans ?_
  rw [swapE.norm_iteratedFDeriv_comp_right F (y, x)]
  rfl

private lemma abs_le_of_mem_uIcc_zero {s t : ℝ} (hs : s ∈ uIcc (0 : ℝ) t) : |s| ≤ |t| := by
  rw [mem_uIcc] at hs
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;>
    constructor <;> linarith [le_abs_self t, neg_abs_le t]

private lemma norm_iteratedFDeriv_phi_uIcc_le {ϕ : ℝ × ℝ → ℂ} {X m : ℝ → ℝ} {p q : ℕ}
    {pbar C_A2 : ℝ} (hA2 : AssumpA2 ϕ X p q pbar C_A2) (hm_inv : ∀ u : ℝ, X (m u) = u)
    {x h : ℝ} (hh1 : |h| ≤ 1) {j : ℕ} (hj : j ≤ p + q + 4) {u : ℝ} (hu : u ∈ uIcc (x + h) x) :
    ‖iteratedFDeriv ℝ j ϕ (u, m (x + h))‖ ≤ 2 * C_A2 := by
  have hu_abs : |u - (x + h)| ≤ |h| := by
    have hu' : u - (x + h) ∈ uIcc (0 : ℝ) (-h) := by
      rw [mem_uIcc] at hu ⊢
      rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
    simpa [abs_neg] using abs_le_of_mem_uIcc_zero hu'
  have hpow : |u - (x + h)| ^ pbar ≤ 1 :=
    Real.rpow_le_one (abs_nonneg _) (hu_abs.trans hh1) hA2.1
  have ha2 := hA2.2.2 j hj u (m (x + h))
  rw [hm_inv (x + h)] at ha2
  exact ha2.trans (by nlinarith [hA2.2.1])

private lemma norm_phi_snd_shift_sub_taylor3_le {ϕ : ℝ × ℝ → ℂ} {X m : ℝ → ℝ} {p q : ℕ}
    {pbar C_A2 : ℝ}
    (hp : 2 ≤ p)
    (hϕ_cd : ContDiff ℝ (p + q + 4 : ℕ) ϕ)
    (hA2 : AssumpA2 ϕ X p q pbar C_A2)
    (hm_inv : ∀ u : ℝ, X (m u) = u)
    (hm_cd : ContDiff ℝ (p + 1 : ℕ) m)
    (hm_bd : ∀ j : ℕ, 1 ≤ j → j ≤ p + 1 → ∃ B : ℝ, ∀ x : ℝ, |iteratedDeriv j m x| ≤ B)
    (hCR : IsCentralRayPhase ϕ X) {α₀ : ℝ} (hα₀ : 0 < α₀) :
    ∃ C > 0, ∀ x h : ℝ, |h| ≤ α₀ →
      ‖ϕ (x, m (x + h)) - ϕ (x, m x) - (h : ℂ) ^ 2 * rTilde ϕ m 2 x -
          (h : ℂ) ^ 3 * rTilde ϕ m 3 x‖ ≤ C * |h| ^ 4 := by
  obtain ⟨Bm1, hBm1⟩ := hm_bd 1 le_rfl (by omega)
  obtain ⟨Bm2, hBm2⟩ := hm_bd 2 (by norm_num) (by omega)
  obtain ⟨Bm3, hBm3⟩ := hm_bd 3 (by norm_num) (by omega)
  let D1 := max Bm1 0; let D2 := max Bm2 0; let D3 := max Bm3 0
  let M : ℝ := C_A2 * (1 + α₀ ^ pbar)
  have hM_nonneg : 0 ≤ M := by have := hA2.2.1; positivity
  let L1 : ℝ := D3 * D1 * M
  let L2 : ℝ := 3 * ((D2 ^ 2 + D1 * D3) * M + D1 ^ 2 * D2 * M)
  let L3 : ℝ := 3 * D1 ^ 2 * D2 * M + D1 ^ 4 * M
  let K : ℝ := (L1 + L2 + L3) / 6 + 1
  refine ⟨K, by positivity, fun x h hh ↦ ?_⟩
  let ψ : ℝ → ℂ := fun y ↦ ϕ (x, y)
  have hψ_cd : ContDiff ℝ (p + q + 4 : ℕ) ψ := hϕ_cd.comp (contDiff_const.prodMk contDiff_id)
  have hm3 : ContDiff ℝ (3 : ℕ) m := hm_cd.of_le (by exact_mod_cast (by omega : 3 ≤ p + 1))
  have hm2 : ContDiff ℝ (2 : ℕ) m := hm_cd.of_le (by exact_mod_cast (by omega : 2 ≤ p + 1))
  have hm1 : ContDiff ℝ (1 : ℕ) m := hm_cd.of_le (by exact_mod_cast (by omega : 1 ≤ p + 1))
  have hψ4 : ContDiff ℝ (4 : ℕ) ψ := hψ_cd.of_le (by exact_mod_cast (by omega : 4 ≤ p + q + 4))
  have hψ_bd : ∀ k ≤ 4, ∀ t : ℝ, |t| ≤ α₀ → ‖iteratedDeriv k ψ (m (x + t))‖ ≤ M := by
    intro k hk t ht
    refine (norm_iteratedDeriv_snd_slice_le hϕ_cd (by omega) x (m (x + t))).trans ?_
    have ha2 := hA2.2.2 k (by omega) x (m (x + t))
    rw [hm_inv (x + t)] at ha2
    have hpow : |x - (x + t)| ^ pbar ≤ α₀ ^ pbar := by
      rw [show x - (x + t) = -t by ring, abs_neg]
      exact Real.rpow_le_rpow (abs_nonneg t) ht hA2.1
    exact ha2.trans (mul_le_mul_of_nonneg_left (add_le_add_right hpow 1) hA2.2.1.le)
  have hdm1 : ∀ t : ℝ, ‖(deriv m (x + t) : ℝ)‖ ≤ D1 := fun t ↦ by
    rw [Real.norm_eq_abs, ← iteratedDeriv_one]
    exact (hBm1 (x + t)).trans (le_max_left _ _)
  have hdm2 : ∀ t : ℝ, ‖(iteratedDeriv 2 m (x + t) : ℝ)‖ ≤ D2 := fun t ↦ by
    rw [Real.norm_eq_abs]
    exact (hBm2 (x + t)).trans (le_max_left _ _)
  have hdm3 : ∀ t : ℝ, ‖(iteratedDeriv 3 m (x + t) : ℝ)‖ ≤ D3 := fun t ↦ by
    rw [Real.norm_eq_abs]
    exact (hBm3 (x + t)).trans (le_max_left _ _)
  have hd_shift : ∀ (f : ℝ → ℝ) (hf : ContDiff ℝ (1 : ℕ) f) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ ((f (x + s) : ℝ) : ℂ)) ((deriv f (x + t) : ℝ) : ℂ) t := by
    intro f hf t
    have hf1 := ((hf.differentiable one_ne_zero) (x + t)).hasDerivAt
    have hadd : HasDerivAt (fun s : ℝ ↦ x + s) 1 t := by
      simpa using (hasDerivAt_const t x).fun_add (hasDerivAt_id t)
    simpa [Function.comp_def] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hf1.comp t hadd)
  have hd_ψ : ∀ (k : ℕ) (hk : k + 1 ≤ 4) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ iteratedDeriv k ψ (m (x + s)))
        (((deriv m (x + t) : ℝ) : ℂ) * iteratedDeriv (k + 1) ψ (m (x + t))) t := by
    intro k hk t
    have hψk : ContDiff ℝ (1 : ℕ) (iteratedDeriv k ψ) := contDiff_iteratedDeriv hψ4 (by omega)
    have hψ_d : HasDerivAt (iteratedDeriv k ψ) (iteratedDeriv (k + 1) ψ (m (x + t)))
        (m (x + t)) := by
      rw [iteratedDeriv_succ]
      exact ((hψk.differentiable one_ne_zero) (m (x + t))).hasDerivAt
    have hm_d := ((hm1.differentiable one_ne_zero) (x + t)).hasDerivAt
    have hadd : HasDerivAt (fun s : ℝ ↦ x + s) 1 t := by
      simpa using (hasDerivAt_const t x).fun_add (hasDerivAt_id t)
    simpa [Function.comp_def, Complex.real_smul] using hψ_d.scomp t (hm_d.comp t hadd)
  let g0 : ℝ → ℂ := fun t ↦ ψ (m (x + t))
  let g1 : ℝ → ℂ := fun t ↦ ((deriv m (x + t) : ℝ) : ℂ) * iteratedDeriv 1 ψ (m (x + t))
  let g2 : ℝ → ℂ := fun t ↦
    ((iteratedDeriv 2 m (x + t) : ℝ) : ℂ) * iteratedDeriv 1 ψ (m (x + t)) +
      ((deriv m (x + t) ^ 2 : ℝ) : ℂ) * iteratedDeriv 2 ψ (m (x + t))
  let t1 : ℝ → ℂ := fun t ↦
    ((iteratedDeriv 3 m (x + t) : ℝ) : ℂ) * iteratedDeriv 1 ψ (m (x + t))
  let t2 : ℝ → ℂ := fun t ↦
    (3 : ℂ) * ((deriv m (x + t) * iteratedDeriv 2 m (x + t) : ℝ) : ℂ) *
      iteratedDeriv 2 ψ (m (x + t))
  let t3 : ℝ → ℂ := fun t ↦
    ((deriv m (x + t) ^ 3 : ℝ) : ℂ) * iteratedDeriv 3 ψ (m (x + t))
  let g3 : ℝ → ℂ := fun t ↦ t1 t + t2 t + t3 t
  have hg01 : ∀ t : ℝ, HasDerivAt g0 (g1 t) t := fun t ↦ by
    simpa [g0, g1, iteratedDeriv_zero] using hd_ψ 0 (by omega) t
  have hg12 : ∀ t : ℝ, HasDerivAt g1 (g2 t) t := fun t ↦ by
    have hdm' : ContDiff ℝ (1 : ℕ) (deriv m) := contDiff_deriv_of_succ hm2
    have hA := hd_shift (deriv m) hdm' t
    have hB := hd_ψ 1 (by omega) t
    have hmul := hA.fun_mul hB
    convert hmul using 1
    simp only [g2, show deriv (deriv m) (x + t) = iteratedDeriv 2 m (x + t) by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]]
    push_cast
    ring
  have hg23 : ∀ t : ℝ, HasDerivAt g2 (g3 t) t := fun t ↦ by
    have hm'' : ContDiff ℝ (1 : ℕ) (iteratedDeriv 2 m) := contDiff_iteratedDeriv hm3 (by omega)
    have hdm' : ContDiff ℝ (1 : ℕ) (deriv m) := contDiff_deriv_of_succ hm2
    have hA1 := hd_shift (iteratedDeriv 2 m) hm'' t
    have hB1 := hd_ψ 1 (by omega) t
    have hA2_real := ((hdm'.differentiable one_ne_zero) (x + t)).hasDerivAt
    have hadd : HasDerivAt (fun s : ℝ ↦ x + s) 1 t := by
      simpa using (hasDerivAt_const t x).fun_add (hasDerivAt_id t)
    have hA2 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t ((hA2_real.comp t hadd).fun_pow 2)
    have hB2 := hd_ψ 2 (by omega) t
    have hsum := (hA1.fun_mul hB1).fun_add (hA2.fun_mul hB2)
    have hd2_eq : deriv (deriv m) (x + t) = iteratedDeriv 2 m (x + t) := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    have hd3_eq : deriv (iteratedDeriv 2 m) (x + t) = iteratedDeriv 3 m (x + t) := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ (n := 2)]
    refine ((hA1.fun_mul hB1).fun_add (hA2.fun_mul hB2)).congr_deriv ?_
    simp only [g3, t1, t2, t3, Function.comp_def, Complex.ofRealCLM_apply, hd2_eq, hd3_eq]
    push_cast
    ring
  have hg0_cd3 : ContDiff ℝ (3 : ℕ) g0 := by
    have hm_sh : ContDiff ℝ (3 : ℕ) (fun t ↦ m (x + t)) :=
      hm3.comp (contDiff_const.add contDiff_id)
    exact (hψ4.of_le (by norm_num)).comp hm_sh
  have hg0_deriv1 : deriv g0 = g1 := funext fun t ↦ (hg01 t).deriv
  have hg0_deriv2 : iteratedDeriv 2 g0 = g2 := by
    ext t
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hg0_deriv1]
    exact (hg12 t).deriv
  have hg0_deriv3 : iteratedDeriv 3 g0 = g3 := by
    ext t
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hg0_deriv2]
    exact (hg23 t).deriv
  have hψ1_zero : iteratedDeriv 1 ψ (m x) = 0 := by
    rw [iteratedDeriv_one]
    change partialSnd ϕ (x, m x) = 0
    simpa [hm_inv x] using (hCR (m x)).2.2
  have hm_sh3 : ContDiff ℝ (3 : ℕ) (fun t ↦ m (x + t)) :=
    hm3.comp (contDiff_const.add contDiff_id)
  have hm_sh1 : ContDiff ℝ (1 : ℕ) (fun t ↦ m (x + t)) := hm_sh3.of_le (by norm_num)
  have ht1_bd : ∀ t : ℝ, |t| ≤ α₀ → ‖t1 t - t1 0‖ ≤ L1 * |t| := fun t ht ↦ by
    have hψ1_zero' : deriv ψ (m x) = 0 := by rwa [iteratedDeriv_one] at hψ1_zero
    have ht1_0 : t1 0 = 0 := by simp [t1, hψ1_zero']
    rw [ht1_0, sub_zero]
    have hψ1_rem : ‖iteratedDeriv 1 ψ (m (x + t))‖ ≤ D1 * M * |t| := by
      have hcd_ψ1 : ContDiff ℝ (1 : ℕ) (fun s : ℝ ↦ iteratedDeriv 1 ψ (m (x + s))) :=
        (contDiff_iteratedDeriv hψ4 (by omega : 1 + 1 ≤ 4)).comp hm_sh1
      have hrem := norm_sub_taylorWithinEval_le (f := fun s : ℝ ↦ iteratedDeriv 1 ψ (m (x + s)))
        (n := 0) (M := D1 * M) (x₀ := 0) (x := t) (fun s _ ↦ hcd_ψ1.contDiffAt) (fun s hs ↦ by
          rw [Nat.zero_add, iteratedDeriv_one, (hd_ψ 1 (by omega) s).deriv, norm_mul,
            Complex.norm_real]
          have hs_abs : |s| ≤ α₀ := (abs_le_of_mem_uIcc_zero hs).trans ht
          exact mul_le_mul (hdm1 s) (hψ_bd 2 (by omega) s hs_abs) (norm_nonneg _) (by positivity))
      rw [taylorWithinEval_univ_eq_sum] at hrem
      simp only [zero_add, Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one,
        inv_one, mul_one, one_smul, iteratedDeriv_zero, add_zero, sub_zero, hψ1_zero,
        Nat.factorial_one, div_one] at hrem
      rw [pow_one] at hrem
      exact hrem
    rw [norm_mul, Complex.norm_real]
    calc ‖iteratedDeriv 3 m (x + t)‖ * ‖iteratedDeriv 1 ψ (m (x + t))‖
        ≤ D3 * (D1 * M * |t|) := mul_le_mul (hdm3 t) hψ1_rem (norm_nonneg _) (by positivity)
      _ = L1 * |t| := by simp only [L1]; ring
  have ht2_bd : ∀ t : ℝ, |t| ≤ α₀ → ‖t2 t - t2 0‖ ≤ L2 * |t| := fun t ht ↦ by
    have hcd_t2 : ContDiff ℝ (1 : ℕ) t2 := by
      have hd1 : ContDiff ℝ (1 : ℕ) (fun s ↦ deriv m (x + s)) :=
        (contDiff_deriv_of_succ hm2).comp (contDiff_const.add contDiff_id)
      have hd2 : ContDiff ℝ (1 : ℕ) (fun s ↦ iteratedDeriv 2 m (x + s)) :=
        (contDiff_iteratedDeriv hm3 (by omega : 2 + 1 ≤ 3)).comp (contDiff_const.add contDiff_id)
      have hψ2 : ContDiff ℝ (1 : ℕ) (fun s ↦ iteratedDeriv 2 ψ (m (x + s))) :=
        (contDiff_iteratedDeriv hψ4 (by omega : 2 + 1 ≤ 4)).comp hm_sh1
      exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hd1.mul hd2))).mul hψ2
    have hrem := norm_sub_taylorWithinEval_le (f := t2) (n := 0) (M := L2) (x₀ := 0) (x := t)
      (fun s _ ↦ hcd_t2.contDiffAt) (fun s hs ↦ by
        have hs_abs : |s| ≤ α₀ := (abs_le_of_mem_uIcc_zero hs).trans ht
        have hd1 := hd_shift (deriv m) (contDiff_deriv_of_succ hm2) s
        have hm'' : ContDiff ℝ (1 : ℕ) (iteratedDeriv 2 m) :=
          contDiff_iteratedDeriv hm3 (by omega)
        have hd2 := hd_shift (iteratedDeriv 2 m) hm'' s
        have hB := hd_ψ 2 (by omega) s
        have hd2_eq : deriv (deriv m) (x + s) = iteratedDeriv 2 m (x + s) := by
          rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
        have hd3_eq : deriv (iteratedDeriv 2 m) (x + s) = iteratedDeriv 3 m (x + s) := by
          rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ (n := 2)]
        have hp := (hd1.fun_mul hd2).const_mul (3 : ℂ)
        have hprod : HasDerivAt (fun u ↦ (3 : ℂ) *
            ((deriv m (x + u) * iteratedDeriv 2 m (x + u) : ℝ) : ℂ))
            ((3 : ℂ) * (((iteratedDeriv 2 m (x + s) : ℝ) : ℂ) *
                ((iteratedDeriv 2 m (x + s) : ℝ) : ℂ) +
              ((deriv m (x + s) : ℝ) : ℂ) * ((iteratedDeriv 3 m (x + s) : ℝ) : ℂ))) s := by
          convert hp using 1
          · ext u; push_cast; rfl
          · rw [hd2_eq, hd3_eq]
        rw [Nat.zero_add, iteratedDeriv_one, (hprod.fun_mul hB).deriv]
        refine (norm_add_le _ _).trans ?_
        have h1 : ‖(3 : ℂ) * (((iteratedDeriv 2 m (x + s) : ℝ) : ℂ) *
              ((iteratedDeriv 2 m (x + s) : ℝ) : ℂ) +
            ((deriv m (x + s) : ℝ) : ℂ) * ((iteratedDeriv 3 m (x + s) : ℝ) : ℂ)) *
            iteratedDeriv 2 ψ (m (x + s))‖ ≤ 3 * (D2 ^ 2 + D1 * D3) * M := by
          rw [norm_mul, norm_mul, Complex.norm_ofNat]
          refine mul_le_mul (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_))
            (by norm_num)) (hψ_bd 2 (by omega) s hs_abs) (norm_nonneg _) (by positivity)
          · rw [norm_mul, Complex.norm_real]
            exact (mul_le_mul (hdm2 s) (hdm2 s) (norm_nonneg _) (by positivity)).trans_eq (by ring)
          · rw [norm_mul, Complex.norm_real, Complex.norm_real]
            exact mul_le_mul (hdm1 s) (hdm3 s) (norm_nonneg _) (by positivity)
        have h2 : ‖(3 : ℂ) * ((deriv m (x + s) * iteratedDeriv 2 m (x + s) : ℝ) : ℂ) *
            (((deriv m (x + s) : ℝ) : ℂ) * iteratedDeriv 3 ψ (m (x + s)))‖ ≤
            3 * D1 ^ 2 * D2 * M := by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Complex.norm_real, Real.norm_eq_abs, abs_mul]
          have hd1_a : |deriv m (x + s)| ≤ D1 := by simpa [Real.norm_eq_abs] using hdm1 s
          have hd2_a : |iteratedDeriv 2 m (x + s)| ≤ D2 := by
            simpa [Real.norm_eq_abs] using hdm2 s
          have h3_ψ := hψ_bd 3 (by omega) s hs_abs
          have h12 : 3 * (|deriv m (x + s)| * |iteratedDeriv 2 m (x + s)|) *
              (‖deriv m (x + s)‖ * ‖iteratedDeriv 3 ψ (m (x + s))‖) ≤
              3 * (D1 * D2) * (D1 * M) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul hd1_a hd2_a (abs_nonneg _)
              (by positivity)) (by norm_num)) (mul_le_mul (hdm1 s) h3_ψ (norm_nonneg _)
              (by positivity)) (by positivity) (by positivity)
          exact h12.trans_eq (by ring)
        calc ‖_‖ + ‖_‖ ≤ 3 * (D2 ^ 2 + D1 * D3) * M + 3 * D1 ^ 2 * D2 * M := add_le_add h1 h2
          _ = L2 := by simp only [L2]; ring)
    rw [taylorWithinEval_univ_eq_sum] at hrem
    simpa using hrem
  have ht3_bd : ∀ t : ℝ, |t| ≤ α₀ → ‖t3 t - t3 0‖ ≤ L3 * |t| := fun t ht ↦ by
    have hcd_t3 : ContDiff ℝ (1 : ℕ) t3 := by
      have hd1 : ContDiff ℝ (1 : ℕ) (fun s ↦ deriv m (x + s)) :=
        (contDiff_deriv_of_succ hm2).comp (contDiff_const.add contDiff_id)
      have hψ3 : ContDiff ℝ (1 : ℕ) (fun s ↦ iteratedDeriv 3 ψ (m (x + s))) :=
        (contDiff_iteratedDeriv hψ4 (by omega : 3 + 1 ≤ 4)).comp hm_sh1
      exact (Complex.ofRealCLM.contDiff.comp (hd1.pow 3)).mul hψ3
    have hrem := norm_sub_taylorWithinEval_le (f := t3) (n := 0) (M := L3) (x₀ := 0) (x := t)
      (fun s _ ↦ hcd_t3.contDiffAt) (fun s hs ↦ by
        have hs_abs : |s| ≤ α₀ := (abs_le_of_mem_uIcc_zero hs).trans ht
        have hdm' : ContDiff ℝ (1 : ℕ) (deriv m) := contDiff_deriv_of_succ hm2
        have hA2_real := ((hdm'.differentiable one_ne_zero) (x + s)).hasDerivAt
        have hadd : HasDerivAt (fun u : ℝ ↦ x + u) 1 s := by
          simpa using (hasDerivAt_const s x).fun_add (hasDerivAt_id s)
        have hA := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s
          ((hA2_real.comp s hadd).fun_pow 3)
        have hB := hd_ψ 3 (by omega) s
        have hmul := hA.fun_mul hB
        dsimp only [t3]
        rw [Nat.zero_add, iteratedDeriv_one]
        change ‖deriv (fun i ↦ (Complex.ofRealCLM ∘ fun j ↦ (deriv m ∘ HAdd.hAdd x) j ^ 3) i *
            iteratedDeriv 3 ψ (m (x + i))) s‖ ≤ L3
        rw [hmul.deriv]
        have hd2_eq : deriv (deriv m) (x + s) = iteratedDeriv 2 m (x + s) := by
          rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
        rw [hd2_eq]
        refine (norm_add_le _ _).trans ?_
        have h1 : ‖Complex.ofRealCLM ((3 : ℝ) * (deriv m ∘ HAdd.hAdd x) s ^ (3 - 1) *
            (iteratedDeriv 2 m (x + s) * 1)) * iteratedDeriv 3 ψ (m (x + s))‖ ≤
            3 * D1 ^ 2 * D2 * M := by
          simp only [Complex.ofRealCLM_apply, Function.comp_def, mul_one,
            show (3 - 1 : ℕ) = 2 by rfl]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
            abs_pow, show |(3 : ℝ)| = 3 by norm_num]
          have hd1_a : |deriv m (x + s)| ≤ D1 := by simpa [Real.norm_eq_abs] using hdm1 s
          have hd2_a : |iteratedDeriv 2 m (x + s)| ≤ D2 := by
            simpa [Real.norm_eq_abs] using hdm2 s
          have h3_ψ := hψ_bd 3 (by omega) s hs_abs
          exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
            hd1_a 2) (by norm_num)) hd2_a (abs_nonneg _) (by positivity)) h3_ψ (norm_nonneg _)
            (by positivity)
        have h2 : ‖(Complex.ofRealCLM ∘ fun i ↦ (deriv m ∘ HAdd.hAdd x) i ^ 3) s *
            (((deriv m (x + s) : ℝ) : ℂ) * iteratedDeriv 4 ψ (m (x + s)))‖ ≤ D1 ^ 4 * M := by
          simp only [Function.comp_def, Complex.ofRealCLM_apply]
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, abs_pow]
          have hd1_a : |deriv m (x + s)| ≤ D1 := by simpa [Real.norm_eq_abs] using hdm1 s
          have h4_ψ := hψ_bd 4 (by omega) s hs_abs
          exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hd1_a 3) (mul_le_mul (hdm1 s) h4_ψ
            (norm_nonneg _) (by positivity)) (by positivity) (by positivity)).trans_eq (by ring)
        exact (add_le_add h1 h2).trans_eq rfl)
    rw [taylorWithinEval_univ_eq_sum] at hrem
    simpa using hrem
  let poly : ℝ → ℂ := fun t ↦ ϕ (x, m x) + (t : ℂ) ^ 2 * rTilde ϕ m 2 x +
    (t : ℂ) ^ 3 * rTilde ϕ m 3 x
  let H : ℝ → ℂ := fun t ↦ g0 t - poly t
  have hp_cd : ContDiff ℝ (3 : ℕ) poly :=
    (contDiff_const.add ((Complex.ofRealCLM.contDiff.pow 2).mul contDiff_const)).add
      ((Complex.ofRealCLM.contDiff.pow 3).mul contDiff_const)
  have hH_cd3 : ContDiff ℝ (3 : ℕ) H := hg0_cd3.sub hp_cd
  have hpoly_d1 : deriv poly = fun t : ℝ ↦ 2 * (t : ℂ) * rTilde ϕ m 2 x +
      3 * (t : ℂ) ^ 2 * rTilde ϕ m 3 x := by
    ext t
    have hof : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have h1 : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ 2 * rTilde ϕ m 2 x)
        (2 * (t : ℂ) * rTilde ϕ m 2 x) t := by
      simpa [mul_assoc] using (hof.fun_pow 2).mul_const (rTilde ϕ m 2 x)
    have h2 : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ 3 * rTilde ϕ m 3 x)
        (3 * (t : ℂ) ^ 2 * rTilde ϕ m 3 x) t := by
      simpa [mul_assoc] using (hof.fun_pow 3).mul_const (rTilde ϕ m 3 x)
    exact ((((hasDerivAt_const t (ϕ (x, m x))).fun_add h1).fun_add h2).deriv).trans (by ring)
  have hpoly_d2 : iteratedDeriv 2 poly = fun t : ℝ ↦ 2 * rTilde ϕ m 2 x +
      6 * (t : ℂ) * rTilde ϕ m 3 x := by
    ext t
    have hsuc : iteratedDeriv 2 poly t = deriv (iteratedDeriv 1 poly) t :=
      congrFun (iteratedDeriv_succ (n := 1) (f := poly)) t
    rw [hsuc, iteratedDeriv_one, hpoly_d1]
    have hof : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have h1 := (hof.const_mul 2).mul_const (rTilde ϕ m 2 x)
    have h2 := ((hof.fun_pow 2).const_mul 3).mul_const (rTilde ϕ m 3 x)
    exact (h1.fun_add h2).deriv.trans (by simp only [Nat.cast_ofNat, mul_one]; ring)
  have hH_t0 : taylorWithinEval H 2 Set.univ 0 h = 0 := by
    rw [taylorWithinEval_univ_eq_sum]
    have hH0 : H 0 = 0 := by simp [H, g0, ψ, poly]
    have hH1 : deriv H 0 = 0 := by
      have hψ1_zero' : deriv ψ (m x) = 0 := by rwa [iteratedDeriv_one] at hψ1_zero
      have hg0_d : HasDerivAt g0 0 0 := by simpa [g1, hψ1_zero'] using hg01 0
      have hp_d : HasDerivAt poly 0 0 := by
        have hof : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
        have h1 := (hof.fun_pow 2).mul_const (rTilde ϕ m 2 x)
        have h2 := (hof.fun_pow 3).mul_const (rTilde ϕ m 3 x)
        simpa using (((hasDerivAt_const 0 (ϕ (x, m x))).fun_add h1).fun_add h2)
      exact (hg0_d.sub hp_d).deriv.trans (sub_zero 0)
    have hH2 : iteratedDeriv 2 H 0 = 0 := by
      rw [show H = g0 - poly from rfl, iteratedDeriv_sub (hg0_cd3.contDiffAt.of_le (by norm_num))
        (hp_cd.contDiffAt.of_le (by norm_num))]
      have hpoly2_0 : iteratedDeriv 2 poly 0 = 2 * rTilde ϕ m 2 x := by simp [hpoly_d2]
      have hg2_0 : iteratedDeriv 2 g0 0 = 2 * rTilde ϕ m 2 x := by
        rw [rTilde_def, show ((2 : ℕ)! : ℂ) = 2 by norm_num]
        change iteratedDeriv 2 g0 0 = 2 * ((1 / 2) * iteratedDeriv 2 g0 0)
        ring
      rw [hg2_0, hpoly2_0, sub_self]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_zero,
      iteratedDeriv_one, hH0, hH1, hH2, smul_zero, add_zero]
  have hH_d3 : ∀ t : ℝ, iteratedDeriv 3 H t = g3 t - g3 0 := by
    intro t
    rw [show H = g0 - poly from rfl, iteratedDeriv_sub (hg0_cd3.contDiffAt.of_le le_rfl)
      (hp_cd.contDiffAt.of_le le_rfl), hg0_deriv3]
    have hpoly3 : iteratedDeriv 3 poly t = 6 * rTilde ϕ m 3 x := by
      have hsuc : iteratedDeriv 3 poly t = deriv (iteratedDeriv 2 poly) t :=
        congrFun (iteratedDeriv_succ (n := 2) (f := poly)) t
      rw [hsuc, hpoly_d2]
      have hof : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have h2 := (hof.const_mul 6).mul_const (rTilde ϕ m 3 x)
      simpa using ((hasDerivAt_const t (2 * rTilde ϕ m 2 x)).fun_add h2).deriv
    have hg3_0 : g3 0 = 6 * rTilde ϕ m 3 x := by
      rw [← hg0_deriv3, rTilde_def, show ((3 : ℕ)! : ℂ) = 6 by norm_num]
      change iteratedDeriv 3 g0 0 = 6 * ((1 / 6) * iteratedDeriv 3 g0 0)
      ring
    rw [hpoly3, hg3_0]
  have hrem := norm_sub_taylorWithinEval_le (f := H) (n := 2) (x₀ := 0) (x := h)
    (fun t _ ↦ hH_cd3.contDiffAt) (M := (L1 + L2 + L3) * |h|) (fun t ht ↦ by
      have ht_abs : |t| ≤ α₀ := (abs_le_of_mem_uIcc_zero ht).trans hh
      have h_t_le : |t| ≤ |h| := abs_le_of_mem_uIcc_zero ht
      rw [Nat.add_comm 2 1, Nat.add_comm 1 2, hH_d3 t]
      have hsplit : g3 t - g3 0 = (t1 t - t1 0) + (t2 t - t2 0) + (t3 t - t3 0) := by
        simp only [g3]; ring
      rw [hsplit]
      calc ‖(t1 t - t1 0) + (t2 t - t2 0) + (t3 t - t3 0)‖
          ≤ ‖t1 t - t1 0‖ + ‖t2 t - t2 0‖ + ‖t3 t - t3 0‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ L1 * |t| + L2 * |t| + L3 * |t| :=
            add_le_add (add_le_add (ht1_bd t ht_abs) (ht2_bd t ht_abs)) (ht3_bd t ht_abs)
        _ = (L1 + L2 + L3) * |t| := by ring
        _ ≤ (L1 + L2 + L3) * |h| := mul_le_mul_of_nonneg_left h_t_le (by positivity))
  rw [hH_t0, sub_zero] at hrem
  have hfac : ((2 + 1 : ℕ)! : ℝ) = 6 := by norm_num
  rw [hfac, sub_zero] at hrem
  have hH_eq : H h = ϕ (x, m (x + h)) - ϕ (x, m x) - (h : ℂ) ^ 2 * rTilde ϕ m 2 x -
      (h : ℂ) ^ 3 * rTilde ϕ m 3 x := by
    simp only [H, g0, ψ, poly]; ring
  rw [← hH_eq]
  calc ‖H h‖ ≤ (L1 + L2 + L3) * |h| * |h| ^ (2 + 1) / 6 := hrem
    _ = ((L1 + L2 + L3) / 6) * |h| ^ 4 := by ring
    _ ≤ K * |h| ^ 4 := mul_le_mul_of_nonneg_right (by simp [K]) (by positivity)

private lemma beamWidth_le_eta_max {ϕ : ℝ × ℝ → ℂ} {m : ℝ → ℝ} {c₂ c₀φ ω x : ℝ}
    (hc2 : 0 < c₂) (hc0 : 0 < c₀φ) (hω : c₂ ≤ ω) (him : c₀φ ≤ imPhiXX ϕ m x) :
    beamWidth ϕ m ω x ≤ (c₂ * c₀φ) ^ (-(1 / 2 : ℝ)) := by
  rw [beamWidth_def]
  have hlo : c₂ * c₀φ ≤ ω * imPhiXX ϕ m x :=
    mul_le_mul hω him hc0.le (hc2.trans_le hω).le
  calc (Real.sqrt (ω * imPhiXX ϕ m x))⁻¹
      ≤ (Real.sqrt (c₂ * c₀φ))⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hc2 hc0)) (Real.sqrt_le_sqrt hlo)
    _ = (c₂ * c₀φ) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (mul_pos hc2 hc0).le]

private lemma norm_cexp_quad_phase {ϕ : ℝ × ℝ → ℂ} {X m : ℝ → ℝ}
    (hm_inv : ∀ u : ℝ, X (m u) = u) (hCR : IsCentralRayPhase ϕ X) (ω x z : ℝ) :
    ‖Complex.exp (Complex.I * (ω : ℂ) * ϕ (x, m x) +
        Complex.I * (z : ℂ) ^ 2 * (coeffC1 ϕ m x : ℂ) - (z : ℂ) ^ 2 / 2)‖ =
      Real.exp (-z ^ 2 / 2) := by
  rw [Complex.norm_exp]
  have him0 : (ϕ (x, m x)).im = 0 := by have hcr := (hCR (m x)).1; rwa [hm_inv x] at hcr
  have hz2_re : ((z : ℂ) ^ 2).re = z ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hz2_im : ((z : ℂ) ^ 2).im = 0 := by rw [← Complex.ofReal_pow, Complex.ofReal_im]
  have hre : (Complex.I * (ω : ℂ) * ϕ (x, m x) +
      Complex.I * (z : ℂ) ^ 2 * (coeffC1 ϕ m x : ℂ) - (z : ℂ) ^ 2 / 2).re = -z ^ 2 / 2 := by
    simp [Complex.add_re, Complex.sub_re, Complex.mul_re, hz2_re, hz2_im, him0]
    ring
  rw [hre]

private lemma residA_bound {Ak ϕ : ℝ × ℝ → ℂ} {X : ℝ → ℝ} {p qa : ℕ}
    {c₀X c₁X : ℝ}
    (hp : 2 ≤ p)
    (hAk_cd : ContDiff ℝ (p + qa + 2 : ℕ) Ak)
    (hAk_bd : ∀ j ≤ p + qa + 2, ∃ B : ℝ, ∀ z : ℝ × ℝ, ‖iteratedFDeriv ℝ j Ak z‖ ≤ B)
    (hX_cd : ContDiff ℝ (p + 1 : ℕ) X)
    (hX_bd : ∀ j : ℕ, 1 ≤ j → j ≤ p + 1 → ∃ B : ℝ, ∀ s : ℝ, |iteratedDeriv j X s| ≤ B)
    (hA3 : AssumpA3 X c₀X c₁X) :
    let m : ℝ → ℝ := (contDiffDiffeomorph_of_deriv_bounds hA3.1 hX_cd hA3.2).symm
    ∃ C > 0, ∀ ω x z : ℝ, 0 < beamWidth ϕ m ω x →
      ‖residA Ak ϕ X m qa ω x z‖ ≤ C * |z| ^ (qa + 3) := by
  intro m
  obtain ⟨hm_cd, hm_inv, _, hm_bd⟩ := bounded_iteratedDeriv_inv_symm hA3 hX_cd hX_bd
  obtain ⟨B3, hB3⟩ := hAk_bd (qa + 3) (by omega)
  have ha := bounded_iteratedDeriv_aTilde hAk_cd hAk_bd hm_cd hm_bd
  obtain ⟨Ba1_cd, Ba1_d2, hBa1_d2⟩ := ha (qa + 1) 2 (by omega) (by omega)
  obtain ⟨Ba2_cd, Ba2_d1, hBa2_d1⟩ := ha (qa + 2) 1 (by omega) (by omega)
  let M3 := max B3 0; let B1 := max Ba1_d2 0; let B2 := max Ba2_d1 0
  let C : ℝ := M3 / ((qa + 3)! : ℝ) + B1 / 2 + B2 + 1
  refine ⟨C, by positivity, fun ω x z hη ↦ ?_⟩
  let η : ℝ := beamWidth ϕ m ω x
  let h : ℝ := η * z
  have hexp := taylor_fst_slice_two_order_expansion Ak m hAk_cd (by omega : qa + 3 ≤ p + qa + 2)
    (aTilde Ak m (qa + 1)) (aTilde Ak m (qa + 2))
    (fun _ ↦ rfl) (fun _ ↦ rfl) Ba1_cd Ba2_cd M3 B1 B2
    (fun u ↦ (hBa1_d2 u).trans (le_max_left _ _))
    (fun u ↦ (hBa2_d1 u).trans (le_max_left _ _))
    x h (fun u _ ↦ (hB3 (u, m (x + h))).trans (le_max_left _ _))
  have hAT : ATildeTerm Ak X qa x (m (x + h)) =
      taylorWithinEval (fun u ↦ Ak (u, m (x + h))) qa Set.univ (x + h) x := by
    rw [ATildeTerm_eq_taylorWithinEval Ak X qa x (m (x + h)), hm_inv (x + h)]
  have hterm : (h : ℂ) ^ (qa + 1) * aTilde Ak m (qa + 1) x +
      (h : ℂ) ^ (qa + 2) * (aTilde Ak m (qa + 2) x + deriv (aTilde Ak m (qa + 1)) x) =
      (η : ℂ) ^ (qa + 1) * DApproxA Ak ϕ m qa ω x z := by
    rw [DApproxA_def, coeffA1_def, coeffA2_def]
    have hh : (h : ℂ) = (η : ℂ) * (z : ℂ) := by push_cast [h]; rfl
    rw [hh]
    ring
  rw [← hAT, hterm] at hexp
  have hC1 : M3 / ((qa + 3)! : ℝ) + B1 / 2 + B2 ≤ C := by simp [C]
  have hnum : ‖(Ak (x, m (x + h)) - ATildeTerm Ak X qa x (m (x + h))) -
      (η : ℂ) ^ (qa + 1) * DApproxA Ak ϕ m qa ω x z‖ ≤ C * |h| ^ (qa + 3) :=
    hexp.trans (mul_le_mul_of_nonneg_right hC1 (by positivity))
  have hη_abs : |η| = η := abs_of_pos hη
  rw [residA_def, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  change ‖Ak (x, m (x + h)) - ATildeTerm Ak X qa x (m (x + h)) -
      (η : ℂ) ^ (qa + 1) * DApproxA Ak ϕ m qa ω x z‖ / |η| ^ (qa + 3) ≤ C * |z| ^ (qa + 3)
  rw [hη_abs]
  have hpow_h : |h| ^ (qa + 3) = η ^ (qa + 3) * |z| ^ (qa + 3) := by
    simp only [h, abs_mul, hη_abs, mul_pow]
  rw [hpow_h] at hnum
  have hη_pow : (0 : ℝ) < η ^ (qa + 3) := pow_pos hη _
  rw [div_le_iff₀ hη_pow]
  exact hnum.trans_eq (by ring)

private lemma residB_bound {ϕ : ℝ × ℝ → ℂ} {X : ℝ → ℝ} {p q : ℕ}
    {pbar C_A2 c₀X c₁X c₀φ c₁φ c₂ : ℝ}
    (hp : 2 ≤ p)
    (hϕ_cd : ContDiff ℝ (p + q + 4 : ℕ) ϕ)
    (hX_cd : ContDiff ℝ (p + 1 : ℕ) X)
    (hX_bd : ∀ j : ℕ, 1 ≤ j → j ≤ p + 1 → ∃ B : ℝ, ∀ s : ℝ, |iteratedDeriv j X s| ≤ B)
    (hA2 : AssumpA2 ϕ X p q pbar C_A2)
    (hA3 : AssumpA3 X c₀X c₁X)
    (hA4 : AssumpA4 ϕ X c₀φ c₁φ)
    (hc2 : 0 < c₂) :
    let m : ℝ → ℝ := (contDiffDiffeomorph_of_deriv_bounds hA3.1 hX_cd hA3.2).symm
    ∃ α₀ > 0, ∃ C > 0, ∀ α : ℝ, 0 < α → α ≤ α₀ →
      ∀ ω x z : ℝ, c₂ ≤ ω → |z| ≤ α / beamWidth ϕ m ω x →
        ‖residB ϕ X m q ω x z‖ ≤ C * Real.exp (z ^ 2 / 7) := by
  intro m
  obtain ⟨hm_cd, hm_inv, _, hm_bd⟩ := bounded_iteratedDeriv_inv_symm hA3 hX_cd hX_bd
  have hp_bd := bounded_iteratedDeriv_pTilde hϕ_cd hA2 hm_inv hm_cd hm_bd
  obtain ⟨Bp3_cd, Bp3_d2, hBp3_d2⟩ := hp_bd (q + 3) 2 (by omega) (by omega)
  obtain ⟨Bp4_cd, Bp4_d1, hBp4_d1⟩ := hp_bd (q + 4) 1 (by omega) (by omega)
  obtain ⟨Bb1, hBb1⟩ := bounded_coeffB1 hϕ_cd hA2 hA4 hm_inv
  obtain ⟨Bb2, hBb2⟩ := bounded_coeffB2 (by omega : 1 ≤ p + 1) hϕ_cd hA2 hA4 hm_inv hm_cd hm_bd
  have hCA2_pos : 0 < C_A2 := hA2.2.1
  have hc0_pos : 0 < c₀φ := hA4.1
  let M_phi : ℝ := 2 * C_A2
  have hM_phi_pos : 0 < M_phi := by positivity
  let C1 : ℝ := M_phi / (((q + 3)! : ℝ) * c₀φ)
  have hC1_pos : 0 < C1 := by positivity
  let α₀ : ℝ := min 1 ((1 / 8) / C1)
  have hα₀_pos : 0 < α₀ := lt_min zero_lt_one (div_pos (by norm_num) hC1_pos)
  have hα₀_le1 : α₀ ≤ 1 := min_le_left _ _
  let B1 := max Bp3_d2 0; let B2 := max Bp4_d1 0
  let C_phi2 : ℝ := M_phi / ((q + 5)! : ℝ) + B1 / 2 + B2
  let MB1 := max Bb1 0; let MB2 := max Bb2 0
  let η_max : ℝ := (c₂ * c₀φ) ^ (-(1 / 2 : ℝ))
  have hη_max_pos : 0 < η_max := Real.rpow_pos_of_pos (mul_pos hc2 hc0_pos) _
  let C_lin : ℝ := C_phi2 / c₀φ
  have hC_lin_nn : 0 ≤ C_lin := by positivity
  let C_sq : ℝ := if q = 0 then (MB2 + C_lin * α₀) * (C1 + MB1) / 2
    else (1 / 2) * C1 ^ 2 * η_max ^ (q - 1)
  have hC_sq_nn' : 0 ≤ C_sq := by dsimp only [C_sq]; split_ifs <;> positivity
  let C_exp : ℝ := (1 / 6) * C1 ^ 3 * η_max ^ (2 * q)
  have hC_exp_nn : 0 ≤ C_exp := by positivity
  let absK (m : ℕ) : ℝ := 1 + (m ! : ℝ) / (1 / 56 : ℝ) ^ m
  let C : ℝ := C_exp * absK (3 * q + 9) + C_lin * absK (q + 5) +
    C_sq * (absK (2 * q + 6) + absK 7) + 1
  refine ⟨α₀, hα₀_pos, C, by positivity, fun α hα hα_le ω x z hω hz ↦ ?_⟩
  have hω_pos : 0 < ω := hc2.trans_le hω
  have him_bounds := hA4.imPhiXX_bounds hm_inv x
  have him_pos : 0 < imPhiXX ϕ m x := hc0_pos.trans_le him_bounds.1
  let η : ℝ := beamWidth ϕ m ω x
  have hη_pos : 0 < η := beamWidth_pos hω_pos him_pos
  have hη_sq_mul : ω * η ^ 2 = (imPhiXX ϕ m x)⁻¹ :=
    eq_inv_of_mul_eq_one_left (mul_beamWidth_sq_mul_imPhiXX hω_pos him_pos)
  have hη_sq_le : ω * η ^ 2 ≤ c₀φ⁻¹ := by
    rw [hη_sq_mul]; exact inv_anti₀ hc0_pos him_bounds.1
  have hη_le_max : η ≤ η_max := beamWidth_le_eta_max hc2 hc0_pos hω him_bounds.1
  let h : ℝ := η * z
  have hh_le_α₀ : |h| ≤ α₀ := by
    rw [abs_mul, abs_of_pos hη_pos]
    exact ((mul_le_mul_of_nonneg_left hz hη_pos.le).trans_eq (mul_div_cancel₀ α hη_pos.ne')).trans
      hα_le
  have hh_le1 : |h| ≤ 1 := hh_le_α₀.trans hα₀_le1
  let Dphi : ℂ := ϕ (x, m (x + h)) - phiTilde ϕ X q x (m (x + h))
  have hphiT : phiTilde ϕ X q x (m (x + h)) =
      taylorWithinEval (fun u ↦ ϕ (u, m (x + h))) (q + 2) Set.univ (x + h) x :=
    phiTilde_eq_taylorWithinEval_m ϕ hm_inv q x h
  have hDphi_1 : ‖Dphi‖ ≤ M_phi * |h| ^ (q + 3) / ((q + 3)! : ℝ) := by
    dsimp only [Dphi]
    rw [hphiT]
    exact norm_sub_taylorWithinEval_fst_slice_le hϕ_cd (by omega) x (m (x + h)) h
      (fun u hu ↦ norm_iteratedFDeriv_phi_uIcc_le hA2 hm_inv hh_le1 (by omega) hu)
  let w : ℂ := Complex.I * (ω : ℂ) * Dphi
  have hw_norm1 : ‖w‖ ≤ C1 * η ^ (q + 1) * |z| ^ (q + 3) := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hω_pos]
    have hpow_h : |h| ^ (q + 3) = η ^ (q + 3) * |z| ^ (q + 3) := by
      simp only [h, abs_mul, abs_of_pos hη_pos, mul_pow]
    calc ω * ‖Dphi‖ ≤ ω * (M_phi * (η ^ (q + 3) * |z| ^ (q + 3)) / ((q + 3)! : ℝ)) := by
          gcongr; rwa [← hpow_h]
      _ = (ω * η ^ 2) * (M_phi / ((q + 3)! : ℝ)) * η ^ (q + 1) * |z| ^ (q + 3) := by
          rw [show q + 3 = 2 + (q + 1) by omega, pow_add]; ring
      _ ≤ c₀φ⁻¹ * (M_phi / ((q + 3)! : ℝ)) * η ^ (q + 1) * |z| ^ (q + 3) := by gcongr
      _ = C1 * η ^ (q + 1) * |z| ^ (q + 3) := by simp only [C1]; ring
  have hw_norm_z2 : ‖w‖ ≤ z ^ 2 / 8 := by
    have hpow : η ^ (q + 1) * |z| ^ (q + 3) = |h| ^ (q + 1) * z ^ 2 := by
      rw [show q + 3 = (q + 1) + 2 by omega, pow_add, ← sq_abs]
      simp only [h, abs_mul, abs_of_pos hη_pos, mul_pow]; ring
    have hα_pow : |h| ^ (q + 1) ≤ α₀ :=
      (pow_le_of_le_one (abs_nonneg h) hh_le1 (by omega : q + 1 ≠ 0)).trans hh_le_α₀
    have hC1_α : C1 * α₀ ≤ 1 / 8 := by
      have : α₀ ≤ (1 / 8) / C1 := min_le_right _ _
      exact (mul_le_mul_of_nonneg_left this hC1_pos.le).trans_eq (mul_div_cancel₀ _ hC1_pos.ne')
    calc ‖w‖ ≤ C1 * (η ^ (q + 1) * |z| ^ (q + 3)) := by simpa [mul_assoc] using hw_norm1
      _ = C1 * |h| ^ (q + 1) * z ^ 2 := by rw [hpow]; ring
      _ ≤ C1 * α₀ * z ^ 2 := by gcongr
      _ ≤ (1 / 8) * z ^ 2 := by gcongr
      _ = z ^ 2 / 8 := by ring
  have hexp_rem : ‖Complex.exp w - 1 - w - w ^ 2 / 2‖ ≤
      C_exp * η ^ (q + 3) * |z| ^ (3 * q + 9) * Real.exp (z ^ 2 / 8) := by
    have hq_rem := norm_cexp_sub_quadratic_le w
    have hpow3 : ‖w‖ ^ 3 ≤ C1 ^ 3 * η ^ (3 * q + 3) * |z| ^ (3 * q + 9) := by
      calc ‖w‖ ^ 3 ≤ (C1 * η ^ (q + 1) * |z| ^ (q + 3)) ^ 3 :=
            pow_le_pow_left₀ (norm_nonneg _) hw_norm1 3
        _ = C1 ^ 3 * η ^ (3 * q + 3) * |z| ^ (3 * q + 9) := by ring
    have hη_exp : η ^ (3 * q + 3) ≤ η_max ^ (2 * q) * η ^ (q + 3) := by
      rw [show 3 * q + 3 = 2 * q + (q + 3) by omega, pow_add]
      gcongr
    calc ‖Complex.exp w - 1 - w - w ^ 2 / 2‖
        ≤ ‖w‖ ^ 3 * Real.exp ‖w‖ / 6 := hq_rem
      _ ≤ (C1 ^ 3 * η ^ (3 * q + 3) * |z| ^ (3 * q + 9)) * Real.exp (z ^ 2 / 8) / 6 := by gcongr
      _ ≤ (C1 ^ 3 * (η_max ^ (2 * q) * η ^ (q + 3)) * |z| ^ (3 * q + 9)) *
            Real.exp (z ^ 2 / 8) / 6 := by gcongr
      _ = C_exp * η ^ (q + 3) * |z| ^ (3 * q + 9) * Real.exp (z ^ 2 / 8) := by
          simp only [C_exp]; ring
  have hDphi_2 := taylor_fst_slice_two_order_expansion ϕ m hϕ_cd
    (by omega : (q + 2) + 3 ≤ p + q + 4)
    (pTilde ϕ m (q + 3)) (pTilde ϕ m (q + 4))
    (fun _ ↦ rfl) (fun _ ↦ rfl) Bp3_cd Bp4_cd M_phi B1 B2
    (fun u ↦ (hBp3_d2 u).trans (le_max_left _ _))
    (fun u ↦ (hBp4_d1 u).trans (le_max_left _ _))
    x h (fun u hu ↦ norm_iteratedFDeriv_phi_uIcc_le hA2 hm_inv hh_le1 (by omega) hu)
  rw [← hphiT] at hDphi_2
  have hω_im_eq : (Complex.I * (ω : ℂ)) * ((η : ℂ) ^ 2) =
      Complex.I / (imPhiXX ϕ m x : ℂ) := by
    have h1c : (ω : ℂ) * (η : ℂ) ^ 2 = ((imPhiXX ϕ m x : ℝ) : ℂ)⁻¹ := by
      exact_mod_cast hη_sq_mul
    calc (Complex.I * (ω : ℂ)) * (η : ℂ) ^ 2 = Complex.I * ((ω : ℂ) * (η : ℂ) ^ 2) := by ring
      _ = Complex.I * ((imPhiXX ϕ m x : ℝ) : ℂ)⁻¹ := by rw [h1c]
      _ = Complex.I / (imPhiXX ϕ m x : ℂ) := by rw [div_eq_mul_inv]
  have hw_lin_eq : (Complex.I * (ω : ℂ)) *
      ((h : ℂ) ^ (q + 3) * pTilde ϕ m (q + 3) x +
        (h : ℂ) ^ (q + 4) * (pTilde ϕ m (q + 4) x + deriv (pTilde ϕ m (q + 3)) x)) =
      (η : ℂ) ^ (q + 1) * (coeffB1 ϕ m q x * (z : ℂ) ^ (q + 3)) +
        (η : ℂ) ^ (q + 2) * (coeffB2 ϕ m q x * (z : ℂ) ^ (q + 4)) := by
    have hh : (h : ℂ) = (η : ℂ) * (z : ℂ) := by push_cast [h]; rfl
    rw [hh, coeffB1_def, coeffB2_def]
    calc (Complex.I * (ω : ℂ)) * (((η : ℂ) * (z : ℂ)) ^ (q + 3) * pTilde ϕ m (q + 3) x +
          ((η : ℂ) * (z : ℂ)) ^ (q + 4) *
            (pTilde ϕ m (q + 4) x + deriv (pTilde ϕ m (q + 3)) x))
        = ((Complex.I * (ω : ℂ)) * (η : ℂ) ^ 2) *
            ((η : ℂ) ^ (q + 1) * pTilde ϕ m (q + 3) x * (z : ℂ) ^ (q + 3) +
              (η : ℂ) ^ (q + 2) * (pTilde ϕ m (q + 4) x + deriv (pTilde ϕ m (q + 3)) x) *
                (z : ℂ) ^ (q + 4)) := by
            rw [show q + 3 = 2 + (q + 1) by omega, show q + 4 = 2 + (q + 2) by omega]; ring
      _ = (Complex.I / (imPhiXX ϕ m x : ℂ)) * _ := by rw [hω_im_eq]
      _ = _ := by ring
  have hw_lin_bd : ‖w - (η : ℂ) ^ (q + 1) * (coeffB1 ϕ m q x * (z : ℂ) ^ (q + 3)) -
      (η : ℂ) ^ (q + 2) * (coeffB2 ϕ m q x * (z : ℂ) ^ (q + 4))‖ ≤
      C_lin * η ^ (q + 3) * |z| ^ (q + 5) := by
    have heq : w - (η : ℂ) ^ (q + 1) * (coeffB1 ϕ m q x * (z : ℂ) ^ (q + 3)) -
        (η : ℂ) ^ (q + 2) * (coeffB2 ϕ m q x * (z : ℂ) ^ (q + 4)) =
        (Complex.I * (ω : ℂ)) * (Dphi - ((h : ℂ) ^ (q + 3) * pTilde ϕ m (q + 3) x +
          (h : ℂ) ^ (q + 4) * (pTilde ϕ m (q + 4) x + deriv (pTilde ϕ m (q + 3)) x))) := by
      dsimp only [w]
      linear_combination hw_lin_eq
    rw [heq, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hω_pos]
    have hpow_h : |h| ^ (q + 5) = η ^ (q + 5) * |z| ^ (q + 5) := by
      simp only [h, abs_mul, abs_of_pos hη_pos, mul_pow]
    calc ω * ‖Dphi - ((h : ℂ) ^ (q + 3) * pTilde ϕ m (q + 3) x +
          (h : ℂ) ^ (q + 4) * (pTilde ϕ m (q + 4) x + deriv (pTilde ϕ m (q + 3)) x))‖
        ≤ ω * (C_phi2 * |h| ^ (q + 5)) := mul_le_mul_of_nonneg_left hDphi_2 hω_pos.le
      _ = (ω * η ^ 2) * C_phi2 * η ^ (q + 3) * |z| ^ (q + 5) := by
          rw [hpow_h, show q + 5 = 2 + (q + 3) by omega, pow_add]; ring
      _ ≤ c₀φ⁻¹ * C_phi2 * η ^ (q + 3) * |z| ^ (q + 5) := by gcongr
      _ = C_lin * η ^ (q + 3) * |z| ^ (q + 5) := by simp only [C_lin]; ring
  have hw_sq_bd : ‖w ^ 2 / 2 - (η : ℂ) ^ (q + 2) *
      (sigmaIndicator q * coeffB1 ϕ m q x ^ 2 * (z : ℂ) ^ (2 * q + 6) / 2)‖ ≤
      C_sq * η ^ (q + 3) * (|z| ^ (2 * q + 6) + |z| ^ 7) := by
    by_cases hq0 : q = 0
    · subst hq0
      have hsig : sigmaIndicator 0 = 1 := by simp [sigmaIndicator_def]
      have hdiff_eq : w ^ 2 / 2 - (η : ℂ) ^ (0 + 2) *
          (sigmaIndicator 0 * coeffB1 ϕ m 0 x ^ 2 * (z : ℂ) ^ (2 * 0 + 6) / 2) =
          (w - (η : ℂ) * (coeffB1 ϕ m 0 x * (z : ℂ) ^ 3)) *
            (w + (η : ℂ) * (coeffB1 ϕ m 0 x * (z : ℂ) ^ 3)) / 2 := by
        rw [hsig]; ring
      have hminus : ‖w - (η : ℂ) * (coeffB1 ϕ m 0 x * (z : ℂ) ^ 3)‖ ≤
          (MB2 + C_lin * α₀) * η ^ 2 * |z| ^ 4 := by
        have htri : w - (η : ℂ) * (coeffB1 ϕ m 0 x * (z : ℂ) ^ 3) =
            (w - (η : ℂ) ^ 1 * (coeffB1 ϕ m 0 x * (z : ℂ) ^ 3) -
              (η : ℂ) ^ 2 * (coeffB2 ϕ m 0 x * (z : ℂ) ^ 4)) +
            (η : ℂ) ^ 2 * (coeffB2 ϕ m 0 x * (z : ℂ) ^ 4) := by ring
        rw [htri]
        refine (norm_add_le _ _).trans ?_
        have h1 : ‖w - (η : ℂ) ^ 1 * (coeffB1 ϕ m 0 x * (z : ℂ) ^ 3) -
            (η : ℂ) ^ 2 * (coeffB2 ϕ m 0 x * (z : ℂ) ^ 4)‖ ≤ C_lin * α₀ * η ^ 2 * |z| ^ 4 := by
          have h0 := hw_lin_bd
          simp only [zero_add] at h0
          calc ‖_‖ ≤ C_lin * η ^ 3 * |z| ^ 5 := h0
            _ = C_lin * (η * |z|) * η ^ 2 * |z| ^ 4 := by ring
            _ ≤ C_lin * α₀ * η ^ 2 * |z| ^ 4 := by
                have hηz : η * |z| ≤ α₀ := by simpa [h, abs_mul, abs_of_pos hη_pos] using hh_le_α₀
                gcongr
        have h2 : ‖(η : ℂ) ^ 2 * (coeffB2 ϕ m 0 x * (z : ℂ) ^ 4)‖ ≤ MB2 * η ^ 2 * |z| ^ 4 := by
          rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hη_pos]
          have hb := (hBb2 x).trans (le_max_left Bb2 0)
          calc η ^ 2 * (‖coeffB2 ϕ m 0 x‖ * |z| ^ 4) ≤ η ^ 2 * (MB2 * |z| ^ 4) := by gcongr
            _ = MB2 * η ^ 2 * |z| ^ 4 := by ring
        linarith
      have hplus : ‖w + (η : ℂ) * (coeffB1 ϕ m 0 x * (z : ℂ) ^ 3)‖ ≤
          (C1 + MB1) * η * |z| ^ 3 := by
        refine (norm_add_le _ _).trans ?_
        have h1 : ‖w‖ ≤ C1 * η * |z| ^ 3 := by simpa using hw_norm1
        have h2 : ‖(η : ℂ) * (coeffB1 ϕ m 0 x * (z : ℂ) ^ 3)‖ ≤ MB1 * η * |z| ^ 3 := by
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_pos hη_pos]
          have hb := (hBb1 x).trans (le_max_left Bb1 0)
          calc η * (‖coeffB1 ϕ m 0 x‖ * |z| ^ 3) ≤ η * (MB1 * |z| ^ 3) := by gcongr
            _ = MB1 * η * |z| ^ 3 := by ring
        linarith
      rw [hdiff_eq, norm_div, Complex.norm_ofNat, norm_mul]
      calc ‖w - _‖ * ‖w + _‖ / 2
          ≤ ((MB2 + C_lin * α₀) * η ^ 2 * |z| ^ 4) * ((C1 + MB1) * η * |z| ^ 3) / 2 := by
            gcongr
        _ = ((MB2 + C_lin * α₀) * (C1 + MB1) / 2) * η ^ 3 * |z| ^ 7 := by ring
        _ ≤ C_sq * η ^ 3 * (|z| ^ 6 + |z| ^ 7) := by
            simp only [C_sq, ↓reduceIte]
            have hle : |z| ^ 7 ≤ |z| ^ 6 + |z| ^ 7 := le_add_of_nonneg_left (by positivity)
            gcongr
    · have hsig : sigmaIndicator q = 0 := by simp [sigmaIndicator_def, hq0]
      rw [hsig, zero_mul, zero_mul, zero_div, mul_zero, sub_zero, norm_div, Complex.norm_ofNat,
        norm_pow]
      have hpow2 : ‖w‖ ^ 2 ≤ C1 ^ 2 * η ^ (2 * q + 2) * |z| ^ (2 * q + 6) := by
        calc ‖w‖ ^ 2 ≤ (C1 * η ^ (q + 1) * |z| ^ (q + 3)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hw_norm1 2
          _ = C1 ^ 2 * η ^ (2 * q + 2) * |z| ^ (2 * q + 6) := by ring
      have hη_exp : η ^ (2 * q + 2) ≤ η_max ^ (q - 1) * η ^ (q + 3) := by
        rw [show 2 * q + 2 = (q - 1) + (q + 3) by omega, pow_add]
        gcongr
      calc ‖w‖ ^ 2 / 2
          ≤ (C1 ^ 2 * η ^ (2 * q + 2) * |z| ^ (2 * q + 6)) / 2 := by gcongr
        _ ≤ (C1 ^ 2 * (η_max ^ (q - 1) * η ^ (q + 3)) * |z| ^ (2 * q + 6)) / 2 := by gcongr
        _ = ((1 / 2) * C1 ^ 2 * η_max ^ (q - 1)) * η ^ (q + 3) * |z| ^ (2 * q + 6) := by ring
        _ ≤ C_sq * η ^ (q + 3) * (|z| ^ (2 * q + 6) + |z| ^ 7) := by
            simp only [C_sq, hq0, ↓reduceIte]
            have hle : |z| ^ (2 * q + 6) ≤ |z| ^ (2 * q + 6) + |z| ^ 7 :=
              le_add_of_nonneg_right (by positivity)
            gcongr
  have hresid_eq : Complex.exp w - 1 - (η : ℂ) ^ (q + 1) * BApprox ϕ m q ω x z =
      (Complex.exp w - 1 - w - w ^ 2 / 2) +
        (w - (η : ℂ) ^ (q + 1) * (coeffB1 ϕ m q x * (z : ℂ) ^ (q + 3)) -
          (η : ℂ) ^ (q + 2) * (coeffB2 ϕ m q x * (z : ℂ) ^ (q + 4))) +
        (w ^ 2 / 2 - (η : ℂ) ^ (q + 2) *
          (sigmaIndicator q * coeffB1 ϕ m q x ^ 2 * (z : ℂ) ^ (2 * q + 6) / 2)) := by
    rw [BApprox_def]; ring
  rw [residB_def]
  change ‖(Complex.exp w - 1 - (η : ℂ) ^ (q + 1) * BApprox ϕ m q ω x z) / (η : ℂ) ^ (q + 3)‖ ≤ _
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη_pos, hresid_eq]
  have hnum_le : ‖(Complex.exp w - 1 - w - w ^ 2 / 2) +
      (w - (η : ℂ) ^ (q + 1) * (coeffB1 ϕ m q x * (z : ℂ) ^ (q + 3)) -
        (η : ℂ) ^ (q + 2) * (coeffB2 ϕ m q x * (z : ℂ) ^ (q + 4))) +
      (w ^ 2 / 2 - (η : ℂ) ^ (q + 2) *
        (sigmaIndicator q * coeffB1 ϕ m q x ^ 2 * (z : ℂ) ^ (2 * q + 6) / 2))‖ ≤
      η ^ (q + 3) * (C * Real.exp (z ^ 2 / 7)) := by
    have ha1 : |z| ^ (3 * q + 9) * Real.exp (z ^ 2 / 8) ≤
        absK (3 * q + 9) * Real.exp (z ^ 2 / 7) := by
      have h := abs_pow_le_mul_exp_sq (3 * q + 9) (by norm_num : (0 : ℝ) < 1 / 56) z
      calc |z| ^ (3 * q + 9) * Real.exp (z ^ 2 / 8)
          ≤ (absK (3 * q + 9) * Real.exp ((1 / 56) * z ^ 2)) * Real.exp (z ^ 2 / 8) := by gcongr
        _ = absK (3 * q + 9) * (Real.exp ((1 / 56) * z ^ 2) * Real.exp (z ^ 2 / 8)) := by ring
        _ = absK (3 * q + 9) * Real.exp (z ^ 2 / 7) := by rw [← Real.exp_add]; congr 2; ring
    have ha2 : |z| ^ (q + 5) ≤ absK (q + 5) * Real.exp (z ^ 2 / 7) := by
      have h := abs_pow_le_mul_exp_sq (q + 5) (by norm_num : (0 : ℝ) < 1 / 56) z
      have hexp_le : Real.exp ((1 / 56) * z ^ 2) ≤ Real.exp (z ^ 2 / 7) :=
        Real.exp_le_exp.mpr (by linarith [sq_nonneg z])
      exact h.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
    have ha3 : |z| ^ (2 * q + 6) + |z| ^ 7 ≤
        (absK (2 * q + 6) + absK 7) * Real.exp (z ^ 2 / 7) := by
      have h1 := abs_pow_le_mul_exp_sq (2 * q + 6) (by norm_num : (0 : ℝ) < 1 / 56) z
      have h2 := abs_pow_le_mul_exp_sq 7 (by norm_num : (0 : ℝ) < 1 / 56) z
      have hexp_le : Real.exp ((1 / 56) * z ^ 2) ≤ Real.exp (z ^ 2 / 7) :=
        Real.exp_le_exp.mpr (by linarith [sq_nonneg z])
      calc |z| ^ (2 * q + 6) + |z| ^ 7
          ≤ absK (2 * q + 6) * Real.exp ((1 / 56) * z ^ 2) +
              absK 7 * Real.exp ((1 / 56) * z ^ 2) := add_le_add h1 h2
        _ ≤ absK (2 * q + 6) * Real.exp (z ^ 2 / 7) + absK 7 * Real.exp (z ^ 2 / 7) := by gcongr
        _ = (absK (2 * q + 6) + absK 7) * Real.exp (z ^ 2 / 7) := by ring
    have hC_sq_nn : 0 ≤ C_sq := by dsimp only [C_sq]; split_ifs <;> positivity
    have hexp_rem' : ‖Complex.exp w - 1 - w - w ^ 2 / 2‖ ≤
        C_exp * η ^ (q + 3) * (|z| ^ (3 * q + 9) * Real.exp (z ^ 2 / 8)) := by
      simpa [mul_assoc] using hexp_rem
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    calc ‖Complex.exp w - 1 - w - w ^ 2 / 2‖ +
          ‖w - (η : ℂ) ^ (q + 1) * (coeffB1 ϕ m q x * (z : ℂ) ^ (q + 3)) -
            (η : ℂ) ^ (q + 2) * (coeffB2 ϕ m q x * (z : ℂ) ^ (q + 4))‖ +
          ‖w ^ 2 / 2 - (η : ℂ) ^ (q + 2) *
            (sigmaIndicator q * coeffB1 ϕ m q x ^ 2 * (z : ℂ) ^ (2 * q + 6) / 2)‖
        ≤ C_exp * η ^ (q + 3) * (|z| ^ (3 * q + 9) * Real.exp (z ^ 2 / 8)) +
            C_lin * η ^ (q + 3) * |z| ^ (q + 5) +
            C_sq * η ^ (q + 3) * (|z| ^ (2 * q + 6) + |z| ^ 7) :=
          add_le_add (add_le_add hexp_rem' hw_lin_bd) hw_sq_bd
      _ ≤ C_exp * η ^ (q + 3) * (absK (3 * q + 9) * Real.exp (z ^ 2 / 7)) +
            C_lin * η ^ (q + 3) * (absK (q + 5) * Real.exp (z ^ 2 / 7)) +
            C_sq * η ^ (q + 3) * ((absK (2 * q + 6) + absK 7) * Real.exp (z ^ 2 / 7)) :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha1 (by positivity))
            (mul_le_mul_of_nonneg_left ha2 (by positivity)))
            (mul_le_mul_of_nonneg_left ha3 (by positivity))
      _ ≤ η ^ (q + 3) * (C * Real.exp (z ^ 2 / 7)) := by
          have hexp_nn : 0 ≤ Real.exp (z ^ 2 / 7) := (Real.exp_pos _).le
          have hC_le : C_exp * absK (3 * q + 9) + C_lin * absK (q + 5) +
              C_sq * (absK (2 * q + 6) + absK 7) ≤ C := by simp only [C]; linarith
          calc _ = η ^ (q + 3) * ((C_exp * absK (3 * q + 9) + C_lin * absK (q + 5) +
                  C_sq * (absK (2 * q + 6) + absK 7)) * Real.exp (z ^ 2 / 7)) := by ring
            _ ≤ η ^ (q + 3) * (C * Real.exp (z ^ 2 / 7)) := by gcongr
  exact div_le_of_le_mul₀ (pow_nonneg hη_pos.le _) (by positivity)
    (by simpa [mul_comm] using hnum_le)

private lemma residC_bound {ϕ : ℝ × ℝ → ℂ} {X : ℝ → ℝ} {p q : ℕ}
    {pbar C_A2 c₀X c₁X c₀φ c₁φ : ℝ}
    (hp : 2 ≤ p)
    (hϕ_cd : ContDiff ℝ (p + q + 4 : ℕ) ϕ)
    (hX_cd : ContDiff ℝ (p + 1 : ℕ) X)
    (hX_bd : ∀ j : ℕ, 1 ≤ j → j ≤ p + 1 → ∃ B : ℝ, ∀ s : ℝ, |iteratedDeriv j X s| ≤ B)
    (hA2 : AssumpA2 ϕ X p q pbar C_A2)
    (hA3 : AssumpA3 X c₀X c₁X)
    (hA4 : AssumpA4 ϕ X c₀φ c₁φ)
    (hCR : IsCentralRayPhase ϕ X) :
    let m : ℝ → ℝ := (contDiffDiffeomorph_of_deriv_bounds hA3.1 hX_cd hA3.2).symm
    ∃ α₀ > 0, ∃ C > 0, ∀ α : ℝ, 0 < α → α ≤ α₀ →
      ∀ ω x z : ℝ, 0 < ω → |z| ≤ α / beamWidth ϕ m ω x →
        ‖residC ϕ X m q ω x z‖ ≤ C * Real.exp (-z ^ 2 / 4) := by
  intro m
  obtain ⟨hm_cd, hm_inv, _, hm_bd⟩ := bounded_iteratedDeriv_inv_symm hA3 hX_cd hX_bd
  obtain ⟨K_g, hK_g_pos, hK_g⟩ :=
    norm_phi_snd_shift_sub_taylor3_le hp hϕ_cd hA2 hm_inv hm_cd hm_bd hCR zero_lt_one
  have hp_bd := bounded_iteratedDeriv_pTilde hϕ_cd hA2 hm_inv hm_cd hm_bd
  obtain ⟨Bp3_cd, Bp3_d1, hBp3_d1⟩ := hp_bd 3 1 (by omega) (by omega)
  obtain ⟨_, Bp3_d0, hBp3_d0⟩ := hp_bd 3 0 (by omega) (Nat.zero_le _)
  rw [iteratedDeriv_zero] at hBp3_d0
  obtain ⟨Br3, hBr3⟩ := bounded_rTilde hϕ_cd hA2 hm_inv hm_cd hm_bd 3 (by omega) (by omega)
  let M_phi : ℝ := 2 * C_A2
  have hM_nn : 0 ≤ M_phi := by have := hA2.2.1; positivity
  let C_D3 : ℝ := if q = 0 then M_phi / 24 + max Bp3_d1 0
    else M_phi / ((q + 3)! : ℝ)
  have hC_D3_nn : 0 ≤ C_D3 := by dsimp only [C_D3]; split_ifs <;> positivity
  let C_v4 : ℝ := K_g + C_D3
  have hC_v4_nn : 0 ≤ C_v4 := add_nonneg hK_g_pos.le hC_D3_nn
  let C_v3 : ℝ := C_v4 + max Br3 0 + max Bp3_d0 0 + 1
  have hC_v3_pos : 0 < C_v3 := by positivity
  have hc0_pos : 0 < c₀φ := hA4.1
  let α₀ : ℝ := min 1 ((1 / 8) * c₀φ / C_v3)
  have hα₀_pos : 0 < α₀ := lt_min zero_lt_one (div_pos (mul_pos (by norm_num) hA4.1) hC_v3_pos)
  have hα₀_le1 : α₀ ≤ 1 := min_le_left _ _
  let absK4 := 1 + ((4 : ℕ)! : ℝ) / (1 / 8 : ℝ) ^ 4
  let absK6 := 1 + ((6 : ℕ)! : ℝ) / (1 / 8 : ℝ) ^ 6
  let C : ℝ := (C_v4 / c₀φ) * absK4 + (1 / 2) * (C_v3 / c₀φ) ^ 2 * absK6 + 1
  refine ⟨α₀, hα₀_pos, C, by positivity, fun α hα hα_le ω x z hω hz ↦ ?_⟩
  have him_bounds := hA4.imPhiXX_bounds hm_inv x
  have him_pos : 0 < imPhiXX ϕ m x := hA4.1.trans_le him_bounds.1
  let η : ℝ := beamWidth ϕ m ω x
  have hη_pos : 0 < η := beamWidth_pos hω him_pos
  have hη_sq_mul : ω * η ^ 2 = (imPhiXX ϕ m x)⁻¹ :=
    eq_inv_of_mul_eq_one_left (mul_beamWidth_sq_mul_imPhiXX hω him_pos)
  have hη_sq_le : ω * η ^ 2 ≤ c₀φ⁻¹ := by
    rw [hη_sq_mul]; exact inv_anti₀ hA4.1 him_bounds.1
  let h : ℝ := η * z
  have hh_le_α₀ : |h| ≤ α₀ := by
    rw [abs_mul, abs_of_pos hη_pos]
    exact ((mul_le_mul_of_nonneg_left hz hη_pos.le).trans_eq (mul_div_cancel₀ α hη_pos.ne')).trans
      hα_le
  have hh_le1 : |h| ≤ 1 := hh_le_α₀.trans hα₀_le1
  let v : ℂ := phiTilde ϕ X q x (m (x + h)) - ϕ (x, m x) - (h : ℂ) ^ 2 * rTilde ϕ m 2 x
  have hphiT : phiTilde ϕ X q x (m (x + h)) =
      taylorWithinEval (fun u ↦ ϕ (u, m (x + h))) (q + 2) Set.univ (x + h) x :=
    phiTilde_eq_taylorWithinEval_m ϕ hm_inv q x h
  have hDphi_3 : ‖(ϕ (x, m (x + h)) - phiTilde ϕ X q x (m (x + h))) -
      sigmaIndicator q * (h : ℂ) ^ 3 * pTilde ϕ m 3 x‖ ≤ C_D3 * |h| ^ 4 := by
    rw [hphiT]
    by_cases hq0 : q = 0
    · subst hq0
      have hsig : sigmaIndicator 0 = 1 := by simp [sigmaIndicator_def]
      have hstep := taylorWithinEval_fst_slice_step ϕ m 2 x h
      change taylorWithinEval (fun u ↦ ϕ (u, m (x + h))) 3 Set.univ (x + h) x -
          taylorWithinEval (fun u ↦ ϕ (u, m (x + h))) 2 Set.univ (x + h) x =
        (h : ℂ) ^ 3 * pTilde ϕ m 3 (x + h) at hstep
      have hp3_rem : ‖pTilde ϕ m 3 (x + h) - pTilde ϕ m 3 x‖ ≤ max Bp3_d1 0 * |h| := by
        have ht := norm_sub_taylorWithinEval_le (f := pTilde ϕ m 3) (n := 0)
          (M := max Bp3_d1 0) (x₀ := x) (x := x + h) (fun t _ ↦ Bp3_cd.contDiffAt)
          (fun t _ ↦ (hBp3_d1 t).trans (le_max_left _ _))
        rw [taylorWithinEval_univ_eq_sum] at ht
        simpa [add_sub_cancel_left] using ht
      have hrem3 := norm_sub_taylorWithinEval_fst_slice_le hϕ_cd (by omega : 3 + 1 ≤ p + 0 + 4)
        x (m (x + h)) h (fun u hu ↦ norm_iteratedFDeriv_phi_uIcc_le hA2 hm_inv hh_le1 (by omega) hu)
      have hsplit : ϕ (x, m (x + h)) -
          taylorWithinEval (fun u ↦ ϕ (u, m (x + h))) (0 + 2) Set.univ (x + h) x -
          sigmaIndicator 0 * (h : ℂ) ^ 3 * pTilde ϕ m 3 x =
          (ϕ (x, m (x + h)) -
            taylorWithinEval (fun u ↦ ϕ (u, m (x + h))) 3 Set.univ (x + h) x) +
          (h : ℂ) ^ 3 * (pTilde ϕ m 3 (x + h) - pTilde ϕ m 3 x) := by
        rw [hsig, zero_add]; linear_combination hstep
      rw [hsplit]
      refine (norm_add_le _ _).trans ?_
      have hfac4 : ((3 + 1 : ℕ)! : ℝ) = 24 := by norm_num
      rw [hfac4] at hrem3
      have ht2 : ‖(h : ℂ) ^ 3 * (pTilde ϕ m 3 (x + h) - pTilde ϕ m 3 x)‖ ≤
          max Bp3_d1 0 * |h| ^ 4 := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        calc |h| ^ 3 * ‖pTilde ϕ m 3 (x + h) - pTilde ϕ m 3 x‖
            ≤ |h| ^ 3 * (max Bp3_d1 0 * |h|) := mul_le_mul_of_nonneg_left hp3_rem (by positivity)
          _ = max Bp3_d1 0 * |h| ^ 4 := by ring
      exact (add_le_add hrem3 ht2).trans_eq (by simp only [C_D3, M_phi, ↓reduceIte]; ring)
    · have hsig : sigmaIndicator q = 0 := by simp [sigmaIndicator_def, hq0]
      rw [hsig, zero_mul, zero_mul, sub_zero]
      have hrem := norm_sub_taylorWithinEval_fst_slice_le hϕ_cd (by omega : q + 3 ≤ p + q + 4)
        x (m (x + h)) h
        (fun u hu ↦ norm_iteratedFDeriv_phi_uIcc_le hA2 hm_inv hh_le1 (by omega) hu)
      have hpow_le : |h| ^ (q + 3) ≤ |h| ^ 4 := by
        rw [show q + 3 = 4 + (q - 1) by omega, pow_add]
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg h) hh_le1)
      have hM_nn : 0 ≤ M_phi / ((q + 3)! : ℝ) := by positivity
      calc ‖ϕ (x, m (x + h)) -
            taylorWithinEval (fun u ↦ ϕ (u, m (x + h))) (q + 2) Set.univ (x + h) x‖
          ≤ M_phi * |h| ^ (q + 3) / ((q + 3)! : ℝ) := hrem
        _ = (M_phi / ((q + 3)! : ℝ)) * |h| ^ (q + 3) := by ring
        _ ≤ C_D3 * |h| ^ 4 := by
            simp only [C_D3, hq0, ↓reduceIte]
            exact mul_le_mul_of_nonneg_left hpow_le hM_nn
  have hv_rem4 : ‖v - (h : ℂ) ^ 3 * (rTilde ϕ m 3 x - sigmaIndicator q * pTilde ϕ m 3 x)‖ ≤
      C_v4 * |h| ^ 4 := by
    have hsplit : v - (h : ℂ) ^ 3 * (rTilde ϕ m 3 x - sigmaIndicator q * pTilde ϕ m 3 x) =
        (ϕ (x, m (x + h)) - ϕ (x, m x) - (h : ℂ) ^ 2 * rTilde ϕ m 2 x -
          (h : ℂ) ^ 3 * rTilde ϕ m 3 x) -
        ((ϕ (x, m (x + h)) - phiTilde ϕ X q x (m (x + h))) -
          sigmaIndicator q * (h : ℂ) ^ 3 * pTilde ϕ m 3 x) := by
      dsimp only [v]; ring
    rw [hsplit]
    exact (norm_sub_le _ _).trans (by
      simpa [C_v4, add_mul] using add_le_add (hK_g x h hh_le1) hDphi_3)
  have hv_norm3 : ‖v‖ ≤ C_v3 * |h| ^ 3 := by
    have hsplit : v =
        (v - (h : ℂ) ^ 3 * (rTilde ϕ m 3 x - sigmaIndicator q * pTilde ϕ m 3 x)) +
        (h : ℂ) ^ 3 * (rTilde ϕ m 3 x - sigmaIndicator q * pTilde ϕ m 3 x) := by ring
    rw [hsplit]
    have ht1 : ‖v - (h : ℂ) ^ 3 * (rTilde ϕ m 3 x - sigmaIndicator q * pTilde ϕ m 3 x)‖ ≤
        C_v4 * |h| ^ 3 := by
      refine hv_rem4.trans ?_
      calc C_v4 * |h| ^ 4 = C_v4 * |h| ^ 3 * |h| := by ring
        _ ≤ C_v4 * |h| ^ 3 * 1 := mul_le_mul_of_nonneg_left hh_le1 (by positivity)
        _ = C_v4 * |h| ^ 3 := mul_one _
    have ht2 : ‖(h : ℂ) ^ 3 * (rTilde ϕ m 3 x - sigmaIndicator q * pTilde ϕ m 3 x)‖ ≤
        (max Br3 0 + max Bp3_d0 0) * |h| ^ 3 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      have hsig : ‖sigmaIndicator q‖ ≤ 1 := by rw [sigmaIndicator_def]; split_ifs <;> norm_num
      have hdiff : ‖rTilde ϕ m 3 x - sigmaIndicator q * pTilde ϕ m 3 x‖ ≤
          max Br3 0 + max Bp3_d0 0 := by
        refine (norm_sub_le _ _).trans (add_le_add ((hBr3 x).trans (le_max_left _ _)) ?_)
        rw [norm_mul]
        calc ‖sigmaIndicator q‖ * ‖pTilde ϕ m 3 x‖
            ≤ 1 * max Bp3_d0 0 :=
              mul_le_mul hsig ((hBp3_d0 x).trans (le_max_left _ _)) (norm_nonneg _) zero_le_one
          _ = max Bp3_d0 0 := one_mul _
      calc |h| ^ 3 * ‖rTilde ϕ m 3 x - sigmaIndicator q * pTilde ϕ m 3 x‖
          ≤ |h| ^ 3 * (max Br3 0 + max Bp3_d0 0) :=
            mul_le_mul_of_nonneg_left hdiff (by positivity)
        _ = (max Br3 0 + max Bp3_d0 0) * |h| ^ 3 := by ring
    calc ‖_‖ ≤ ‖v - _‖ + ‖_‖ := norm_add_le _ _
      _ ≤ C_v4 * |h| ^ 3 + (max Br3 0 + max Bp3_d0 0) * |h| ^ 3 := add_le_add ht1 ht2
      _ = (C_v4 + max Br3 0 + max Bp3_d0 0) * |h| ^ 3 := by ring
      _ ≤ C_v3 * |h| ^ 3 :=
          mul_le_mul_of_nonneg_right (by simp only [C_v3]; linarith) (by positivity)
  let wv : ℂ := Complex.I * (ω : ℂ) * v
  have hwv_norm : ‖wv‖ ≤ (C_v3 / c₀φ) * η * |z| ^ 3 := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hω]
    have hpow_h : |h| ^ 3 = η ^ 3 * |z| ^ 3 := by simp only [h, abs_mul, abs_of_pos hη_pos, mul_pow]
    calc ω * ‖v‖ ≤ ω * (C_v3 * |h| ^ 3) := mul_le_mul_of_nonneg_left hv_norm3 hω.le
      _ = (ω * η ^ 2) * C_v3 * η * |z| ^ 3 := by rw [hpow_h]; ring
      _ ≤ c₀φ⁻¹ * C_v3 * η * |z| ^ 3 := by gcongr
      _ = (C_v3 / c₀φ) * η * |z| ^ 3 := by ring
  have hwv_z2 : ‖wv‖ ≤ z ^ 2 / 8 := by
    have hα : (C_v3 / c₀φ) * α₀ ≤ 1 / 8 := by
      have h1 : α₀ ≤ (1 / 8) * c₀φ / C_v3 := min_le_right _ _
      calc (C_v3 / c₀φ) * α₀ ≤ (C_v3 / c₀φ) * ((1 / 8) * c₀φ / C_v3) := by gcongr
        _ = 1 / 8 := by have := hc0_pos.ne'; field_simp
    calc ‖wv‖ ≤ (C_v3 / c₀φ) * η * |z| ^ 3 := hwv_norm
      _ = (C_v3 / c₀φ) * |h| * z ^ 2 := by
          rw [show (3 : ℕ) = 1 + 2 by rfl, pow_add, pow_one, sq_abs]
          simp only [h, abs_mul, abs_of_pos hη_pos]; ring
      _ ≤ (C_v3 / c₀φ) * α₀ * z ^ 2 := by gcongr
      _ ≤ (1 / 8) * z ^ 2 := by gcongr
      _ = z ^ 2 / 8 := by ring
  have hr2_eq : Complex.I * (ω : ℂ) * ((h : ℂ) ^ 2 * rTilde ϕ m 2 x) =
      Complex.I * (z : ℂ) ^ 2 * (coeffC1 ϕ m x : ℂ) - (z : ℂ) ^ 2 / 2 := by
    have him2 := rTilde_two_im_eq (hϕ_cd.of_le (by exact_mod_cast (by omega : 2 ≤ p + q + 4)))
      (hm_cd.of_le (by exact_mod_cast (by omega : 2 ≤ p + 1))) hm_inv hCR x
    have hr2_split : rTilde ϕ m 2 x =
        ((rTilde ϕ m 2 x).re : ℂ) + Complex.I * ((imPhiXX ϕ m x / 2 : ℝ) : ℂ) := by
      rw [← him2, mul_comm Complex.I _]; exact (Complex.re_add_im (rTilde ϕ m 2 x)).symm
    have hmul_c : (ω : ℂ) * (η : ℂ) ^ 2 = ((imPhiXX ϕ m x : ℝ) : ℂ)⁻¹ := by
      exact_mod_cast hη_sq_mul
    have him_ne : ((imPhiXX ϕ m x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr him_pos.ne'
    have hh : (h : ℂ) = (η : ℂ) * (z : ℂ) := by push_cast [h]; rfl
    calc Complex.I * (ω : ℂ) * ((h : ℂ) ^ 2 * rTilde ϕ m 2 x)
        = Complex.I * ((ω : ℂ) * (η : ℂ) ^ 2) * (z : ℂ) ^ 2 *
            (((rTilde ϕ m 2 x).re : ℂ) + Complex.I * ((imPhiXX ϕ m x : ℂ) / 2)) := by
          conv_lhs => rw [hh, hr2_split]
          push_cast; ring
      _ = Complex.I * (z : ℂ) ^ 2 * (coeffC1 ϕ m x : ℂ) - (z : ℂ) ^ 2 / 2 := by
          rw [hmul_c, coeffC1_def]; push_cast
          have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
          field_simp [him_ne]; linear_combination ((z : ℂ) ^ 2 * (imPhiXX ϕ m x : ℂ)) * hI2
  have hc2_eq : Complex.I * (ω : ℂ) * ((h : ℂ) ^ 3 *
      (rTilde ϕ m 3 x - sigmaIndicator q * pTilde ϕ m 3 x)) =
      coeffC2 ϕ m q x * (η : ℂ) * (z : ℂ) ^ 3 := by
    have hmul_c : (ω : ℂ) * (η : ℂ) ^ 2 = ((imPhiXX ϕ m x : ℝ) : ℂ)⁻¹ := by
      exact_mod_cast hη_sq_mul
    have hh : (h : ℂ) = (η : ℂ) * (z : ℂ) := by push_cast [h]; rfl
    rw [hh, coeffC2_def]
    calc Complex.I * (ω : ℂ) * (((η : ℂ) * (z : ℂ)) ^ 3 *
          (rTilde ϕ m 3 x - sigmaIndicator q * pTilde ϕ m 3 x))
        = Complex.I * ((ω : ℂ) * (η : ℂ) ^ 2) * (η : ℂ) * (z : ℂ) ^ 3 *
            (rTilde ϕ m 3 x - sigmaIndicator q * pTilde ϕ m 3 x) := by ring
      _ = _ := by rw [hmul_c, div_eq_mul_inv]; ring
  have hresid_factor : Complex.exp (Complex.I * (ω : ℂ) * phiTilde ϕ X q x (m (x + h))) -
      CApprox ϕ m q ω x z =
      Complex.exp (Complex.I * (ω : ℂ) * ϕ (x, m x) +
          Complex.I * (z : ℂ) ^ 2 * (coeffC1 ϕ m x : ℂ) - (z : ℂ) ^ 2 / 2) *
        (Complex.exp wv - 1 - coeffC2 ϕ m q x * (η : ℂ) * (z : ℂ) ^ 3) := by
    have hφt : Complex.I * (ω : ℂ) * phiTilde ϕ X q x (m (x + h)) =
        (Complex.I * (ω : ℂ) * ϕ (x, m x) +
          Complex.I * (z : ℂ) ^ 2 * (coeffC1 ϕ m x : ℂ) - (z : ℂ) ^ 2 / 2) + wv := by
      have hv_sum : phiTilde ϕ X q x (m (x + h)) =
          ϕ (x, m x) + (h : ℂ) ^ 2 * rTilde ϕ m 2 x + v := by dsimp only [v]; ring
      rw [hv_sum, mul_add, mul_add, hr2_eq]
      dsimp only [wv]; ring
    rw [hφt, Complex.exp_add, CApprox_def]
    ring
  have hwv_diff : ‖wv - coeffC2 ϕ m q x * (η : ℂ) * (z : ℂ) ^ 3‖ ≤
      (C_v4 / c₀φ) * η ^ 2 * |z| ^ 4 := by
    rw [← hc2_eq]
    have heq : wv - Complex.I * (ω : ℂ) * ((h : ℂ) ^ 3 *
        (rTilde ϕ m 3 x - sigmaIndicator q * pTilde ϕ m 3 x)) =
        (Complex.I * (ω : ℂ)) * (v - (h : ℂ) ^ 3 *
          (rTilde ϕ m 3 x - sigmaIndicator q * pTilde ϕ m 3 x)) := by dsimp only [wv]; ring
    rw [heq, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hω]
    have hpow_h : |h| ^ 4 = η ^ 4 * |z| ^ 4 := by simp only [h, abs_mul, abs_of_pos hη_pos, mul_pow]
    calc ω * ‖v - _‖ ≤ ω * (C_v4 * |h| ^ 4) := mul_le_mul_of_nonneg_left hv_rem4 hω.le
      _ = (ω * η ^ 2) * C_v4 * η ^ 2 * |z| ^ 4 := by rw [hpow_h]; ring
      _ ≤ c₀φ⁻¹ * C_v4 * η ^ 2 * |z| ^ 4 := by gcongr
      _ = (C_v4 / c₀φ) * η ^ 2 * |z| ^ 4 := by ring
  have hwv_exp_diff : ‖Complex.exp wv - 1 - coeffC2 ϕ m q x * (η : ℂ) * (z : ℂ) ^ 3‖ ≤
      η ^ 2 * (C * Real.exp (z ^ 2 / 4)) := by
    have hsplit : Complex.exp wv - 1 - coeffC2 ϕ m q x * (η : ℂ) * (z : ℂ) ^ 3 =
        (Complex.exp wv - 1 - wv) + (wv - coeffC2 ϕ m q x * (η : ℂ) * (z : ℂ) ^ 3) := by ring
    rw [hsplit]
    have hexp2 := norm_cexp_sub_one_sub_le wv
    have hpow2 : ‖wv‖ ^ 2 ≤ (C_v3 / c₀φ) ^ 2 * η ^ 2 * |z| ^ 6 := by
      calc ‖wv‖ ^ 2 ≤ ((C_v3 / c₀φ) * η * |z| ^ 3) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hwv_norm 2
        _ = (C_v3 / c₀φ) ^ 2 * η ^ 2 * |z| ^ 6 := by ring
    have ha4 : |z| ^ 4 ≤ absK4 * Real.exp (z ^ 2 / 4) := by
      have h1 := abs_pow_le_mul_exp_sq 4 (by norm_num : (0 : ℝ) < 1 / 8) z
      have he : Real.exp ((1 / 8) * z ^ 2) ≤ Real.exp (z ^ 2 / 4) :=
        Real.exp_le_exp.mpr (by linarith [sq_nonneg z])
      exact h1.trans (mul_le_mul_of_nonneg_left he (by positivity))
    have ha6 : |z| ^ 6 * Real.exp (z ^ 2 / 8) ≤ absK6 * Real.exp (z ^ 2 / 4) := by
      have h1 := abs_pow_le_mul_exp_sq 6 (by norm_num : (0 : ℝ) < 1 / 8) z
      calc |z| ^ 6 * Real.exp (z ^ 2 / 8)
          ≤ (absK6 * Real.exp ((1 / 8) * z ^ 2)) * Real.exp (z ^ 2 / 8) := by gcongr
        _ = absK6 * Real.exp (z ^ 2 / 4) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hq_2 : ‖Complex.exp wv - 1 - wv‖ ≤
        (1 / 2) * (C_v3 / c₀φ) ^ 2 * η ^ 2 * (absK6 * Real.exp (z ^ 2 / 4)) := by
      calc ‖Complex.exp wv - 1 - wv‖ ≤ ‖wv‖ ^ 2 * Real.exp ‖wv‖ / 2 := hexp2
        _ ≤ ((C_v3 / c₀φ) ^ 2 * η ^ 2 * |z| ^ 6) * Real.exp (z ^ 2 / 8) / 2 := by gcongr
        _ = (1 / 2) * (C_v3 / c₀φ) ^ 2 * η ^ 2 * (|z| ^ 6 * Real.exp (z ^ 2 / 8)) := by ring
        _ ≤ (1 / 2) * (C_v3 / c₀φ) ^ 2 * η ^ 2 * (absK6 * Real.exp (z ^ 2 / 4)) := by gcongr
    have hq_1 : ‖wv - coeffC2 ϕ m q x * (η : ℂ) * (z : ℂ) ^ 3‖ ≤
        (C_v4 / c₀φ) * η ^ 2 * (absK4 * Real.exp (z ^ 2 / 4)) :=
      hwv_diff.trans (mul_le_mul_of_nonneg_left ha4 (by positivity))
    refine (norm_add_le _ _).trans ?_
    calc ‖Complex.exp wv - 1 - wv‖ + ‖wv - coeffC2 ϕ m q x * (η : ℂ) * (z : ℂ) ^ 3‖
        ≤ (1 / 2) * (C_v3 / c₀φ) ^ 2 * η ^ 2 * (absK6 * Real.exp (z ^ 2 / 4)) +
            (C_v4 / c₀φ) * η ^ 2 * (absK4 * Real.exp (z ^ 2 / 4)) := add_le_add hq_2 hq_1
      _ ≤ η ^ 2 * (C * Real.exp (z ^ 2 / 4)) := by
          have hC_le : (C_v4 / c₀φ) * absK4 + (1 / 2) * (C_v3 / c₀φ) ^ 2 * absK6 ≤ C := by
            simp only [C]; linarith
          have he : 0 ≤ Real.exp (z ^ 2 / 4) := (Real.exp_pos _).le
          calc _ = η ^ 2 * (((C_v4 / c₀φ) * absK4 + (1 / 2) * (C_v3 / c₀φ) ^ 2 * absK6) *
                  Real.exp (z ^ 2 / 4)) := by ring
            _ ≤ η ^ 2 * (C * Real.exp (z ^ 2 / 4)) := by gcongr
  rw [residC_def]
  change ‖(Complex.exp (Complex.I * (ω : ℂ) * phiTilde ϕ X q x (m (x + h))) -
      CApprox ϕ m q ω x z) / (η : ℂ) ^ 2‖ ≤ _
  rw [hresid_factor, norm_div, norm_mul, norm_cexp_quad_phase hm_inv hCR ω x z, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη_pos]
  calc Real.exp (-z ^ 2 / 2) * ‖Complex.exp wv - 1 - coeffC2 ϕ m q x * (η : ℂ) * (z : ℂ) ^ 3‖ /
        η ^ 2
      ≤ Real.exp (-z ^ 2 / 2) * (η ^ 2 * (C * Real.exp (z ^ 2 / 4))) / η ^ 2 := by gcongr
    _ = C * (Real.exp (-z ^ 2 / 2) * Real.exp (z ^ 2 / 4)) := by
        have hne : η ^ 2 ≠ 0 := (pow_pos hη_pos 2).ne'
        field_simp [hne]
    _ = C * Real.exp (-z ^ 2 / 4) := by rw [← Real.exp_add]; congr 2; ring

/-- **Residual lemma (`\label{aux_k0}`)**: under `(A1)`–`(A4)`, for small enough `α₀ > 0` and
every `0 < α ≤ α₀`, `c₂ ≤ ω`, and `|z| ≤ α / η(x)`, the scaled residuals satisfy
`‖R_A‖ ≤ C |z|^{q_a + 3}`, `‖R_B‖ ≤ C exp(z^2 / 7)`, and `‖R_C‖ ≤ C exp(-z^2 / 4)`. -/
theorem aux_k0 {Ak ϕ : ℝ × ℝ → ℂ} {X : ℝ → ℝ} {p q qa : ℕ}
    {pbar C_A2 c₀X c₁X c₀φ c₁φ c₂ : ℝ}
    (hp : 2 ≤ p)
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
    ∃ α₀ > 0, ∃ C > 0, ∀ α : ℝ, 0 < α → α ≤ α₀ →
      ∀ ω x z : ℝ, c₂ ≤ ω → |z| ≤ α / beamWidth ϕ m ω x →
        ‖residA Ak ϕ X m qa ω x z‖ ≤ C * |z| ^ (qa + 3) ∧
          ‖residB ϕ X m q ω x z‖ ≤ C * Real.exp (z ^ 2 / 7) ∧
          ‖residC ϕ X m q ω x z‖ ≤ C * Real.exp (-z ^ 2 / 4) := by
  intro m
  obtain ⟨CA, hCA_pos, hRA⟩ := residA_bound (ϕ := ϕ) hp hAk_cd hAk_bd hX_cd hX_bd hA3
  obtain ⟨αB, hαB_pos, CB, hCB_pos, hRB⟩ := residB_bound hp hϕ_cd hX_cd hX_bd hA2 hA3 hA4 hc2
  obtain ⟨αC, hαC_pos, CC, hCC_pos, hRC⟩ := residC_bound hp hϕ_cd hX_cd hX_bd hA2 hA3 hA4 hCR
  let e := contDiffDiffeomorph_of_deriv_bounds hA3.1 hX_cd hA3.2
  refine ⟨min αB αC, lt_min hαB_pos hαC_pos, max CA (max CB CC),
    lt_of_lt_of_le hCA_pos (le_max_left _ _), fun α hα hα_le ω x z hω hz ↦ ?_⟩
  have hω_pos : 0 < ω := hc2.trans_le hω
  have him_pos : 0 < imPhiXX ϕ m x := hA4.1.trans_le (hA4.imPhiXX_bounds e.apply_symm_apply x).1
  have hη_pos : 0 < beamWidth ϕ m ω x := beamWidth_pos hω_pos him_pos
  refine ⟨(hRA ω x z hη_pos).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    (hRB α hα (hα_le.trans (min_le_left _ _)) ω x z hω hz).trans
      (mul_le_mul_of_nonneg_right ((le_max_left CB CC).trans (le_max_right _ _))
        (Real.exp_pos _).le),
    (hRC α hα (hα_le.trans (min_le_right _ _)) ω x z hω_pos hz).trans
      (mul_le_mul_of_nonneg_right ((le_max_right CB CC).trans (le_max_right _ _))
        (Real.exp_pos _).le)⟩

/-- Gaussian decay of `exp (i ω φ̃_q(x, m(x + η z)))` on `|z| ≤ α / η(x)` for small `α`. -/
theorem norm_cexp_phiTilde_le_exp_neg_quarter {ϕ : ℝ × ℝ → ℂ} {X : ℝ → ℝ} {p q : ℕ}
    {pbar C_A2 c₀X c₁X c₀φ c₁φ c₂ : ℝ}
    (hp : 2 ≤ p)
    (hϕ_cd : ContDiff ℝ (p + q + 4 : ℕ) ϕ)
    (hX_cd : ContDiff ℝ (p + 1 : ℕ) X)
    (hX_bd : ∀ j : ℕ, 1 ≤ j → j ≤ p + 1 → ∃ B : ℝ, ∀ s : ℝ, |iteratedDeriv j X s| ≤ B)
    (hA2 : AssumpA2 ϕ X p q pbar C_A2)
    (hA3 : AssumpA3 X c₀X c₁X)
    (hA4 : AssumpA4 ϕ X c₀φ c₁φ)
    (hCR : IsCentralRayPhase ϕ X)
    (hc2 : 0 < c₂) :
    let m : ℝ → ℝ := (contDiffDiffeomorph_of_deriv_bounds hA3.1 hX_cd hA3.2).symm
    ∃ α₀ > 0, ∃ C > 0, ∀ α : ℝ, 0 < α → α ≤ α₀ →
      ∀ ω x z : ℝ, c₂ ≤ ω → |z| ≤ α / beamWidth ϕ m ω x →
        ‖Complex.exp (Complex.I * (ω : ℂ) *
          phiTilde ϕ X q x (m (x + beamWidth ϕ m ω x * z)))‖ ≤
            C * Real.exp (-z ^ 2 / 4) := by
  intro m
  obtain ⟨hm_cd, hm_inv, _, hm_bd⟩ := bounded_iteratedDeriv_inv_symm hA3 hX_cd hX_bd
  obtain ⟨α₀, hα₀_pos, CC, hCC_pos, hRC⟩ :=
    residC_bound hp hϕ_cd hX_cd hX_bd hA2 hA3 hA4 hCR
  obtain ⟨Bc2, hBc2⟩ := bounded_coeffC2 hp (by omega : 3 ≤ p + 1) hϕ_cd hA2 hA4 hm_inv hm_cd hm_bd
  let η_max : ℝ := (c₂ * c₀φ) ^ (-(1 / 2 : ℝ))
  let absK2 := 1 + ((2 : ℕ)! : ℝ) / (1 / 4 : ℝ) ^ 2
  let C : ℝ := (1 + max Bc2 0 * α₀ * absK2) + η_max ^ 2 * CC
  refine ⟨α₀, hα₀_pos, C, by positivity, fun α hα hα_le ω x z hω hz ↦ ?_⟩
  have hω_pos : 0 < ω := hc2.trans_le hω
  have him_bounds := hA4.imPhiXX_bounds hm_inv x
  have him_pos : 0 < imPhiXX ϕ m x := hA4.1.trans_le him_bounds.1
  let η : ℝ := beamWidth ϕ m ω x
  have hη_pos : 0 < η := beamWidth_pos hω_pos him_pos
  have hη_le : η ≤ η_max := beamWidth_le_eta_max hc2 hA4.1 hω him_bounds.1
  have hexp_eq : Complex.exp (Complex.I * (ω : ℂ) * phiTilde ϕ X q x (m (x + η * z))) =
      CApprox ϕ m q ω x z + (η : ℂ) ^ 2 * residC ϕ X m q ω x z := by
    have hne : (η : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hη_pos.ne')
    rw [residC_def]
    change _ = CApprox ϕ m q ω x z + (η : ℂ) ^ 2 *
      ((Complex.exp (Complex.I * (ω : ℂ) * phiTilde ϕ X q x (m (x + η * z))) -
        CApprox ϕ m q ω x z) / (η : ℂ) ^ 2)
    rw [mul_div_cancel₀ _ hne]; ring
  have hCApprox : ‖CApprox ϕ m q ω x z‖ ≤ (1 + max Bc2 0 * α₀ * absK2) * Real.exp (-z ^ 2 / 4) := by
    rw [CApprox_def, norm_mul, norm_cexp_quad_phase hm_inv hCR ω x z]
    have hηz : η * |z| ≤ α₀ :=
      ((mul_le_mul_of_nonneg_left hz hη_pos.le).trans_eq (mul_div_cancel₀ α hη_pos.ne')).trans
        hα_le
    have hpoly : ‖1 + coeffC2 ϕ m q x * (η : ℂ) * (z : ℂ) ^ 3‖ ≤
        1 + max Bc2 0 * α₀ * (absK2 * Real.exp (z ^ 2 / 4)) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hη_pos]
      have hz2 := abs_pow_le_mul_exp_sq 2 (by norm_num : (0 : ℝ) < 1 / 4) z
      have hz2' : |z| ^ 2 ≤ absK2 * Real.exp (z ^ 2 / 4) := by
        refine hz2.trans_eq ?_
        dsimp only [absK2]; rw [show (1 / 4 : ℝ) * z ^ 2 = z ^ 2 / 4 by ring]
      have hc2_le : ‖coeffC2 ϕ m q x‖ ≤ max Bc2 0 := (hBc2 x).trans (le_max_left _ _)
      calc 1 + ‖coeffC2 ϕ m q x‖ * η * |z| ^ 3
          = 1 + ‖coeffC2 ϕ m q x‖ * (η * |z|) * |z| ^ 2 := by
            rw [show (3 : ℕ) = 1 + 2 by rfl, pow_add, pow_one]; ring
        _ ≤ 1 + max Bc2 0 * (η * |z|) * |z| ^ 2 := by gcongr
        _ ≤ 1 + max Bc2 0 * α₀ * (absK2 * Real.exp (z ^ 2 / 4)) := by gcongr
    have hexp_ge1 : 1 ≤ Real.exp (z ^ 2 / 4) := Real.one_le_exp (by positivity)
    have hpoly' : ‖1 + coeffC2 ϕ m q x * (η : ℂ) * (z : ℂ) ^ 3‖ ≤
        Real.exp (z ^ 2 / 4) + max Bc2 0 * α₀ * (absK2 * Real.exp (z ^ 2 / 4)) :=
      hpoly.trans (add_le_add hexp_ge1 le_rfl)
    calc Real.exp (-z ^ 2 / 2) * ‖1 + coeffC2 ϕ m q x * (η : ℂ) * (z : ℂ) ^ 3‖
        ≤ Real.exp (-z ^ 2 / 2) * (Real.exp (z ^ 2 / 4) +
            max Bc2 0 * α₀ * (absK2 * Real.exp (z ^ 2 / 4))) :=
          mul_le_mul_of_nonneg_left hpoly' (Real.exp_pos _).le
      _ = (1 + max Bc2 0 * α₀ * absK2) * (Real.exp (-z ^ 2 / 2) * Real.exp (z ^ 2 / 4)) := by ring
      _ = (1 + max Bc2 0 * α₀ * absK2) * Real.exp (-z ^ 2 / 4) := by
          rw [← Real.exp_add]; congr 2; ring
  have hRC_bd : ‖(η : ℂ) ^ 2 * residC ϕ X m q ω x z‖ ≤
      η_max ^ 2 * CC * Real.exp (-z ^ 2 / 4) := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη_pos]
    calc η ^ 2 * ‖residC ϕ X m q ω x z‖
        ≤ η_max ^ 2 * (CC * Real.exp (-z ^ 2 / 4)) := by
          gcongr; exact hRC α hα hα_le ω x z hω_pos hz
      _ = η_max ^ 2 * CC * Real.exp (-z ^ 2 / 4) := by ring
  rw [hexp_eq]
  refine (norm_add_le _ _).trans ?_
  calc ‖CApprox ϕ m q ω x z‖ + ‖(η : ℂ) ^ 2 * residC ϕ X m q ω x z‖
      ≤ (1 + max Bc2 0 * α₀ * absK2) * Real.exp (-z ^ 2 / 4) +
          η_max ^ 2 * CC * Real.exp (-z ^ 2 / 4) := add_le_add hCApprox hRC_bd
    _ = C * Real.exp (-z ^ 2 / 4) := by simp only [C]; ring

end Papers.arxiv_0908_3416
